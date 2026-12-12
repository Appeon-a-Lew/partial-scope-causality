import Causality.TCTheta222AndFigure8ClosedLobes
import Causality.TCFieldEquivPointJoinAndSaturatedNoGo

/-!
# Module #139: Sharp `d = 2 → 3` Phase Transition on `Θ(2,2,2,2,2)`, One-Source Uniform Cutoff 3, Four-Arm Integer-Lattice Failure, Five-Site `√(-1)` Field Gap & Higher `2^r`-Root Family, and Mixed `Θ(2,2,2)` / Non-Rectangular `C₃ ∨ C₄` Partial Closures
(`TCSharpDimJumpAndFieldSqrtNegOne`)

Formalizes Round 15 (`15b-sharp-five.md`, `15b-theta4.md`, `15b-mixed.md`, `15b-figure-eight.md`,
`15c-field.md`) with zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, and
zero `Analysis` imports:

1. **Part 1 — First Sharp `d = 2 → 3` Phase Transition & One-Source Uniform Cutoff 3:**
   - `theta5JumpPrem`: 7 connected exact-boundary premises on `thetaMArmInc 5` (`Θ(2,2,2,2,2)`).
   - `theta5Jump_insideLattice`: `1_univ` lies in the integer row lattice of `theta5JumpPrem`.
   - `theta5Jump_dim_le_two`: over ANY field `K`, whenever `Fintype.card (Dom (4, true)) ≤ 2`
     (with arbitrary singular/rectangular dimensions on all other 9 wires), agreement on
     `theta5JumpPrem` forces equal full targets (in particular `theta5Jump_not_twinLE_two`).
   - `theta5Jump_twin_three`: explicit `0/1` separating twin at `d = 3` over ANY field `K`
     (in particular `ℚ`, `ℝ`, `ℂ`), with full targets `1 ≠ 0`.
   - `oneSource_tallGrid_entails_iff`, `oneSource_thetaM_cutoff_three`, and
     `oneSource_thetaM_sharp_ge_five`: exact tall-grid characterization and sharp uniform cutoff `3`
     for all single-source families on `thetaMArmInc m` (`m ≥ 5`).

2. **Part 2 — Integer-Lattice Failure at 4 Arms (`Θ(2,2,2,2)`):**
   - `theta4CounterPrem`: 6 connected exact-boundary premises on `thetaMArmInc 4`.
   - `theta4_insideLattice` & `theta4_not_twinLE_one`: `1_univ` is in the integer row lattice,
     ruling out any `d = 1` separating twin over ANY field `K` (in particular `ℝ`, `ℂ`).
   - `theta4_twin_two`: explicit `0/1` separating twin at `d = 2` over ANY field `K` (in particular
     `ℚ`, `ℝ`, `ℂ`), with full targets `1 ≠ 0`.

3. **Part 3 — Five-Site `√(-1)` Real-vs-Complex Field Gap, `ℚ(i)` Odd-Power Injectivity, & Higher `2^r`-Root Family:**
   - `commonLeg_entails_iff_chars`: general single-leg unit-character entailment criterion.
   - `gauss5Inc`, `gauss5Prem`: 5-site 1-leg exact-boundary hypergraph.
   - `gauss5_entailsK_iff_no_sqrt_neg_one`: for every field `K` with `(2 : K) ≠ 0`,
     `HyperTNEntailsK K gauss5Inc (exactPremSet gauss5Inc gauss5Prem) ↔ ¬ ∃ i : K, i ^ 2 = -1`.
   - `gauss5_entails_real`, `gauss5_twin_complex_dim1`, `gauss5_not_entails_complex`.
   - `GaussianRat` (`ℚ(i)`), `gauss5_twin_gaussianRat_dim1`, and `gaussianRat_odd_pow_injective`
     (every odd-power map `z ↦ z ^ (2 * k + 1)` is injective on `ℚ(i)`).
   - `powTwoInc`, `powTwoPrem`, `powTwoCommonLeg_entails_iff`, and
     `powTwoCommonLeg_entails_iff_exactOrder`: higher `2^r`-root-order family (`r ≥ 2`).

4. **Part 4 — Weighted Cycle Engine (`C₃`/`C₄`), Mixed `Θ(2,2,2)` & Non-Rectangular `C₃ ∨ C₄` Partial Closures + Sharp Witnesses:**
   - Pure-algebra / `sSup` real & complex cube roots (zero `Analysis`) and `2 × 2` weighted-root
     matrices for `g = 2, 3`.
   - Weighted cycle engine over arbitrary fields: Fitting decomposition, zero-winding weight-1
     theorem, unit-winding trace-ratio theorem, short-cycle gcd bound (`g ∈ {2, 3}`, unique
     non-unit component), and spanning-forest integration.
   - Mixed `Θ(2,2,2)` scalar / proportional rank-1 arm `d = 2` reduction
     (`mixedTheta_scalarArm_cutoff_two`, `mixedTheta_propRankOneArm_cutoff_two`) and sharp witness
     (`mixedThetaSharp_not_twinLE_one`, `mixedThetaSharp_twin_two`, targets `4 ≠ 16`).
   - Non-rectangular `C₃ ∨ C₄` scalar-lobe / open-path block decomposition `d = 2` reduction
     (`figure8_scalarLobe1_cutoff_two`, `figure8_scalarLobe2_cutoff_two`,
     `figure8_openLobe_tagSlice`, `figure8_openLobe_dim1Blocks_cutoff_two`) and sharp witness
     (`c3c4Nonrect_not_closedLobe`, `c3c4Nonrect_not_twinLE_one`, `c3c4Nonrect_twin_two`,
     targets `4 ≠ 16`).
-/

set_option autoImplicit false

namespace Causality
namespace TCSharpDimJumpAndFieldSqrtNegOne

open scoped BigOperators Matrix
open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCForestDecidabilityAndBlockTransfer
open Causality.TCCycleDichotomyAndNestedMarkov
open Causality.TCTheta222AndFigure8ClosedLobes
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCFieldEquivPointJoinAndSaturatedNoGo
open Causality.TCAffRelLiftAndDiamondSpan

/-! ==========================================================================
## Part 0 — Shared Exact-Boundary, Ring-Hom, Lattice, & Axis-Slice Preliminaries
========================================================================== -/

section SharedPrelims

private lemma dom_cast_trans {α : Type} {Dom : α → Type} {a b c : α}
    (h1 : a = b) (h2 : b = c) (x : Dom a) :
    h2 ▸ (h1 ▸ x) = (h1.trans h2) ▸ x := by
  subst h1; subst h2; rfl

private lemma dom_cast_self {α : Type} {Dom : α → Type} {a : α}
    (h : a = a) (x : Dom a) :
    h ▸ x = x := rfl

/-- Pushforward of `TwinLE` along any field homomorphism `φ : k →+* K`. -/
lemma twinLE_of_ringHom {k K : Type} [Field k] [Field K] (φ : k →+* K)
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {P : Finset (Finset E)} {d : ℕ}
    (h : TwinLE k inc P d) : TwinLE K inc P d := by
  rcases h with ⟨Dom, hFin, hDec, hCard, T₁, T₂, hPrem, hSep⟩
  refine ⟨Dom, hFin, hDec, hCard, fun e y => φ (T₁ e y), fun e y => φ (T₂ e y), ?_, ?_⟩
  · intro A hA
    funext x
    rw [← map_evalSubTNK φ, ← map_evalSubTNK φ, hPrem A hA]
  · intro hEq
    apply hSep
    funext x
    apply φ.injective
    have hx := congrFun hEq x
    unfold evalFullTNK at hx ⊢
    rwa [← map_evalSubTNK φ, ← map_evalSubTNK φ] at hx

/-- Any rational separating twin of dimension `≤ d` lifts to any characteristic-zero field `K`. -/
lemma twinLE_of_rat {K : Type} [Field K] [CharZero K]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {P : Finset (Finset E)} {d : ℕ}
    (h : TwinLE ℚ inc P d) : TwinLE K inc P d :=
  twinLE_of_ringHom (Rat.castHom K) h

/-- Monotonicity of `TwinLE` in the wire dimension bound `d`. -/
lemma twinLE_mono {K : Type} [Field K]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {P : Finset (Finset E)} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (h : TwinLE K inc P d₁) : TwinLE K inc P d₂ := by
  rcases h with ⟨Dom, hFin, hDec, hCard, T₁, T₂, hPrem, hSep⟩
  exact ⟨Dom, hFin, hDec, fun l => (hCard l).trans hd, T₁, T₂, hPrem, hSep⟩

/-- If any active leg `l ∈ Finset.univ.biUnion inc` has an empty domain, then `evalFullTNK` is `0`. -/
lemma evalFullTNK_eq_zero_of_isEmpty_dom {K : Type} [Field K]
    {E L : Type} [Fintype E] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, HNTensorK K Dom (inc e))
    {l₀ : L} (hl₀ : l₀ ∈ (Finset.univ : Finset E).biUnion inc) (hEmp : IsEmpty (Dom l₀))
    (x : LegAssign Dom ∅) :
    evalFullTNK inc T ∅ x = 0 := by
  unfold evalFullTNK evalSubTNK
  have hW : IsEmpty (LegAssign Dom ((Finset.univ : Finset E).biUnion inc \ ∅)) :=
    ⟨fun w => hEmp.false (w ⟨l₀, Finset.mem_sdiff.mpr ⟨hl₀, Finset.notMem_empty l₀⟩⟩)⟩
  have : IsEmpty (LegAssign Dom ((Finset.univ : Finset E).biUnion inc \ ∅)) := hW
  exact Fintype.sum_empty _

/-- Membership of the all-ones target indicator `1_univ` in the integer row lattice of `P`. -/
def InIntRowLattice {E : Type} [DecidableEq E] (P : Finset (Finset E)) : Prop :=
  ∃ c : Finset E → ℤ, ∀ e : E, (∑ A ∈ P, if e ∈ A then c A else 0) = 1

/-- Over ANY field `K`, integer row-lattice membership implies scalar (1-dimensional) entailment. -/
lemma scalar_entails_of_intRowLattice {K : Type} [Field K]
    {E : Type} [Fintype E] [DecidableEq E] {P : Finset (Finset E)}
    (hLat : InIntRowLattice P) (a b : E → K)
    (hPrem : ∀ A ∈ P, (∏ e ∈ A, a e) = ∏ e ∈ A, b e) :
    (∏ e : E, a e) = ∏ e : E, b e := by
  rcases hLat with ⟨c, hc⟩
  have hCov : ∀ e : E, ∃ A ∈ P, e ∈ A := by
    intro e
    by_contra hNone
    push Not at hNone
    have hSum0 : (∑ A ∈ P, if e ∈ A then c A else 0) = 0 := by
      apply Finset.sum_eq_zero; intro A hA
      simp only [hNone A hA, ↓reduceIte]
    have h1 := hc e
    omega
  by_cases ha0 : (∏ e : E, a e) = 0
  · by_cases hb0 : (∏ e : E, b e) = 0
    · exact ha0.trans hb0.symm
    · exfalso
      have hbNe : ∀ e : E, b e ≠ 0 := fun e he =>
        hb0 (Finset.prod_eq_zero (Finset.mem_univ e) he)
      rcases Finset.prod_eq_zero_iff.mp ha0 with ⟨e₀, _, hae₀⟩
      rcases hCov e₀ with ⟨A, hAP, he₀A⟩
      have hA0 : (∏ e ∈ A, a e) = 0 := Finset.prod_eq_zero he₀A hae₀
      rw [hPrem A hAP] at hA0
      rcases Finset.prod_eq_zero_iff.mp hA0 with ⟨e₁, _, hbe₁⟩
      exact hbNe e₁ hbe₁
  · have haNe : ∀ e : E, a e ≠ 0 := fun e he =>
      ha0 (Finset.prod_eq_zero (Finset.mem_univ e) he)
    have hbNe : ∀ e : E, b e ≠ 0 := by
      intro e he
      rcases hCov e with ⟨A, hAP, heA⟩
      have hB0 : (∏ e' ∈ A, b e') = 0 := Finset.prod_eq_zero heA he
      rw [← hPrem A hAP] at hB0
      rcases Finset.prod_eq_zero_iff.mp hB0 with ⟨e₁, _, hae₁⟩
      exact haNe e₁ hae₁
    have hb0 : (∏ e : E, b e) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e _ => hbNe e
    let r : E → K := fun e => a e / b e
    have hrNe : ∀ e : E, r e ≠ 0 := fun e => div_ne_zero (haNe e) (hbNe e)
    have hrA : ∀ A ∈ P, (∏ e ∈ A, r e) = 1 := by
      intro A hA
      change (∏ e ∈ A, a e / b e) = 1
      rw [Finset.prod_div_distrib, hPrem A hA, div_self]
      exact Finset.prod_ne_zero_iff.mpr fun e _ => hbNe e
    have hzpowSum : ∀ (x : K), x ≠ 0 → ∀ (s : Finset (Finset E)) (f : Finset E → ℤ),
        x ^ (∑ A ∈ s, f A) = ∏ A ∈ s, x ^ (f A) := by
      intro x hx s f
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hx, ih]
    have hrFull : (∏ e : E, r e) = 1 := by
      calc (∏ e : E, r e)
          = ∏ e : E, (r e) ^ (∑ A ∈ P, if e ∈ A then c A else 0) := by
              apply Finset.prod_congr rfl; intro e _
              rw [hc e, zpow_one]
        _ = ∏ e : E, ∏ A ∈ P, (r e) ^ (if e ∈ A then c A else 0) := by
              apply Finset.prod_congr rfl; intro e _
              exact hzpowSum (r e) (hrNe e) P _
        _ = ∏ A ∈ P, ∏ e : E, (r e) ^ (if e ∈ A then c A else 0) := Finset.prod_comm
        _ = ∏ A ∈ P, (∏ e ∈ A, r e) ^ (c A) := by
              apply Finset.prod_congr rfl; intro A _
              have hFilt : (∏ e : E, (r e) ^ (if e ∈ A then c A else 0)) =
                  ∏ e ∈ Finset.univ.filter (fun e : E => e ∈ A), (r e) ^ (c A) := by
                rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : E => e ∈ A)]
                have hOut : (∏ e ∈ Finset.univ.filter (fun e : E => ¬ e ∈ A),
                    (r e) ^ (if e ∈ A then c A else 0)) = 1 := by
                  apply Finset.prod_eq_one; intro e he
                  have hna : e ∉ A := (Finset.mem_filter.mp he).2
                  simp only [hna, ↓reduceIte, zpow_zero]
                rw [hOut, mul_one]
                apply Finset.prod_congr rfl; intro e he
                have ha : e ∈ A := (Finset.mem_filter.mp he).2
                simp only [ha, ↓reduceIte]
              have hEqA : Finset.univ.filter (fun e : E => e ∈ A) = A := by
                ext e; simp
              rw [hFilt, hEqA, ← Finset.prod_zpow]
        _ = ∏ A ∈ P, (1 : K) ^ (c A) := by
              apply Finset.prod_congr rfl; intro A hA; rw [hrA A hA]
        _ = 1 := by simp
    have hDiv : (∏ e : E, a e) / (∏ e : E, b e) = 1 := by
      rw [← Finset.prod_div_distrib]; exact hrFull
    exact (div_eq_one_iff_eq hb0).mp hDiv

/-- Over ANY field `K`, integer row-lattice membership rules out every `d ≤ 1` separating twin
(assuming every leg belongs to some site). -/
lemma not_twinLE_one_of_intRowLattice {K : Type} [Field K]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {P : Finset (Finset E)}
    (hAct : ∀ l : L, l ∈ (Finset.univ : Finset E).biUnion inc)
    (hLat : InIntRowLattice P) :
    ¬ TwinLE K inc P 1 := by
  rintro ⟨Dom, _, _, hDim, T₁, T₂, hP, hSep⟩
  by_cases hEmp : ∃ l : L, IsEmpty (Dom l)
  · rcases hEmp with ⟨l₀, hl₀⟩
    apply hSep; funext x
    rw [evalFullTNK_eq_zero_of_isEmpty_dom inc T₁ (hAct l₀) hl₀ x,
        evalFullTNK_eq_zero_of_isEmpty_dom inc T₂ (hAct l₀) hl₀ x]
  · push Not at hEmp
    have hSub : ∀ l : L, Subsingleton (Dom l) := fun l =>
      Fintype.card_le_one_iff_subsingleton.mp (hDim l)
    let pt : ∀ l : L, Dom l := fun l => (hEmp l).some
    have hEval1 : ∀ (T : ∀ e : E, HNTensorK K Dom (inc e)) (A : Finset E) (O : Finset L),
        evalSubTNK inc T A O (fun l => pt l.1) = ∏ e ∈ A, T e (fun l => pt l.1) := by
      intro T A O
      unfold evalSubTNK
      rw [Fintype.sum_eq_single (fun l : ↥(A.biUnion inc \ O) => pt l.1)]
      · rw [← Finset.prod_coe_sort A]
        exact Finset.prod_congr rfl fun e _ =>
          congrArg (T e.1) (funext fun l => (hSub l.1).elim _ _)
      · intro w hne; exfalso; apply hne; funext l; exact (hSub l.1).elim _ _
    let a : E → K := fun e => T₁ e (fun l => pt l.1)
    let b : E → K := fun e => T₂ e (fun l => pt l.1)
    have hPrem : ∀ A ∈ P, (∏ e ∈ A, a e) = ∏ e ∈ A, b e := by
      intro A hA
      have h := congrFun (hP A hA) (fun l => pt l.1)
      rwa [hEval1 T₁ A _, hEval1 T₂ A _] at h
    have hFull := scalar_entails_of_intRowLattice hLat a b hPrem
    apply hSep; funext x
    have hx : x = fun l : ↥(∅ : Finset L) => pt l.1 := funext fun l => nomatch l.2
    rw [hx]
    unfold evalFullTNK
    rw [hEval1 T₁ Finset.univ ∅, hEval1 T₂ Finset.univ ∅]
    exact hFull

/-- **Axis-Slice Pure-Tensor Span Lemma (`axisSlice_pureTensor_span`):**
Given finite index types `R i` (`i ∈ S`) and subspaces `V i ≤ (R i → K)`, if a multi-indexed
tensor `Z : (∀ i : ↥S, R i.1) → K` has every axis-`i` slice inside `V i`, then `Z` lies in the
`K`-span of pure tensors `fun y => ∏ i : ↥S, w i (y i)` with `∀ i, w i ∈ V i`. -/
lemma axisSlice_pureTensor_span {K ι : Type} [Field K] [DecidableEq ι]
    {R : ι → Type} [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
    (V : ∀ i : ι, Submodule K (R i → K)) :
    ∀ (S : Finset ι) (Z : (∀ i : ↥S, R i.1) → K),
      (∀ (i : ↥S) (y : ∀ j : ↥S, R j.1),
        (fun r : R i.1 => Z (Function.update y i r)) ∈ V i.1) →
      Z ∈ Submodule.span K
        { f : (∀ i : ↥S, R i.1) → K |
            ∃ w : ∀ i : ↥S, R i.1 → K, (∀ i, w i ∈ V i.1) ∧ f = fun y => ∏ i : ↥S, w i (y i) } := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro Z _
    let u : (∀ i : ↥(∅ : Finset ι), R i.1) := fun i => False.elim (Finset.notMem_empty i.1 i.2)
    have hZ : Z = Z u • (fun y => ∏ i : ↥(∅ : Finset ι), (0 : R i.1 → K) (y i)) := by
      funext y
      have hy : y = u := funext fun i => False.elim (Finset.notMem_empty i.1 i.2)
      rw [hy]
      simp
    rw [hZ]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨fun _ => 0, fun i => False.elim (Finset.notMem_empty i.1 i.2), rfl⟩
  | @insert a S' ha ih =>
    intro Z hSlice
    -- Choose a basis of `V a` and extend coordinate functionals to `R a → K` via a complement.
    let b := Module.finBasis K (V a)
    obtain ⟨W, hVW⟩ := Submodule.exists_isCompl (V a)
    let πV : (R a → K) →ₗ[K] V a := (V a).projectionOnto W hVW
    let coord (k : Fin (Module.finrank K (V a))) : (R a → K) →ₗ[K] K :=
      (b.coord k).comp πV
    have hExpand : ∀ v ∈ V a, v = ∑ k : Fin (Module.finrank K (V a)), coord k v • (b k).1 := by
      intro v hv
      have hπ : πV v = ⟨v, hv⟩ := Submodule.projectionOnto_apply_left hVW ⟨v, hv⟩
      have hRep := (b.sum_repr ⟨v, hv⟩).symm
      have hVal := congrArg Subtype.val hRep
      simpa only [Submodule.coe_sum, SetLike.val_smul, coord, LinearMap.comp_apply,
        Module.Basis.coord_apply, hπ] using hVal
    -- Helper to combine an `a`-value and an `S'`-assignment into an `insert a S'`-assignment.
    let join (r : R a) (y' : ∀ i : ↥S', R i.1) : ∀ i : ↥(insert a S'), R i.1 := fun i =>
      if h : i.1 = a then h.symm ▸ r
      else y' ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
    have hJoin_update_a : ∀ (r₀ r : R a) (y' : ∀ i : ↥S', R i.1),
        Function.update (join r₀ y') ⟨a, Finset.mem_insert_self a S'⟩ r = join r y' := by
      intro r₀ r y'; funext i
      by_cases hi : i.1 = a
      · have hEq : i = ⟨a, Finset.mem_insert_self a S'⟩ := Subtype.ext hi
        subst hEq
        simp [join]
      · have hNe : i ≠ ⟨a, Finset.mem_insert_self a S'⟩ := fun h => hi (congrArg Subtype.val h)
        simp [Function.update, hNe, join, hi]
    have hJoin_update_S' : ∀ (r : R a) (y' : ∀ i : ↥S', R i.1) (j : ↥S') (s : R j.1),
        Function.update (join r y') ⟨j.1, Finset.mem_insert_of_mem j.2⟩ s =
          join r (Function.update y' j s) := by
      intro r y' j s; funext i
      by_cases hi : i.1 = a
      · have hNe : i ≠ ⟨j.1, Finset.mem_insert_of_mem j.2⟩ := fun h => by
          have : a = j.1 := hi.symm.trans (congrArg Subtype.val h)
          exact ha (this ▸ j.2)
        simp [Function.update, hNe, join, hi]
      · by_cases hij : i.1 = j.1
        · have hEq : i = ⟨j.1, Finset.mem_insert_of_mem j.2⟩ := Subtype.ext hij
          subst hEq
          simp [join, hi]
        · have hNe1 : i ≠ ⟨j.1, Finset.mem_insert_of_mem j.2⟩ := fun h => hij (congrArg Subtype.val h)
          have hNe2 : (⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hi⟩ : ↥S') ≠ j :=
            fun h => hij (congrArg Subtype.val h)
          simp [Function.update, hNe1, hNe2, join, hi]
    -- Define the `k`-th coefficient tensor `C k : (∀ i : ↥S', R i.1) → K`.
    let C (k : Fin (Module.finrank K (V a))) (y' : ∀ i : ↥S', R i.1) : K :=
      coord k (fun r : R a => Z (join r y'))
    -- Show each `C k` has every `S'`-axis slice in `V j`.
    have hCSlice : ∀ (k : Fin (Module.finrank K (V a))) (j : ↥S') (y' : ∀ i : ↥S', R i.1),
        (fun s : R j.1 => C k (Function.update y' j s)) ∈ V j.1 := by
      intro k j y'
      -- Expand `coord k` on the standard basis `Pi.single r 1` of `R a → K`.
      have hLin : ∀ (f : R a → K), coord k f = ∑ r : R a, f r * coord k (Pi.single r 1) := by
        intro f
        have hf : f = ∑ r : R a, f r • Pi.single r (1 : K) := by
          funext x; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hf]
        rw [map_sum]
        apply Finset.sum_congr rfl; intro r _
        rw [map_smul, smul_eq_mul]
      have hEq : (fun s : R j.1 => C k (Function.update y' j s)) =
          ∑ r : R a, coord k (Pi.single r 1) •
            (fun s : R j.1 => Z (Function.update (join r y') ⟨j.1, Finset.mem_insert_of_mem j.2⟩ s)) := by
        funext s
        dsimp only [C]
        rw [hLin]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        simp_rw [hJoin_update_S']
        apply Finset.sum_congr rfl; intro r _; ring
      rw [hEq]
      apply Submodule.sum_mem; intro r _
      apply Submodule.smul_mem
      exact hSlice ⟨j.1, Finset.mem_insert_of_mem j.2⟩ (join r y')
    -- Express `Z` as `∑ k, (b k).1 (y a) * C k (y|_{S'})`.
    have hZDecomp : Z = ∑ k : Fin (Module.finrank K (V a)),
        (fun y : ∀ i : ↥(insert a S'), R i.1 =>
          (b k).1 (y ⟨a, Finset.mem_insert_self a S'⟩) *
            C k (fun i : ↥S' => y ⟨i.1, Finset.mem_insert_of_mem i.2⟩)) := by
      funext y
      let y' : ∀ i : ↥S', R i.1 := fun i => y ⟨i.1, Finset.mem_insert_of_mem i.2⟩
      let r₀ : R a := y ⟨a, Finset.mem_insert_self a S'⟩
      have hy : join r₀ y' = y := by
        funext i
        by_cases hi : i.1 = a
        · have hEq : i = ⟨a, Finset.mem_insert_self a S'⟩ := Subtype.ext hi
          subst hEq; simp [join, r₀]
        · simp [join, hi, y']
      have hMem : (fun r : R a => Z (join r y')) ∈ V a := by
        have hs := hSlice ⟨a, Finset.mem_insert_self a S'⟩ (join r₀ y')
        have hEqf : (fun r : R a => Z (Function.update (join r₀ y') ⟨a, Finset.mem_insert_self a S'⟩ r)) =
            (fun r : R a => Z (join r y')) := by
          funext r; rw [hJoin_update_a r₀ r y']
        rwa [hEqf] at hs
      have hExp := congrFun (hExpand _ hMem) r₀
      rw [hy] at hExp
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hExp ⊢
      rw [hExp]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [hZDecomp]
    apply Submodule.sum_mem; intro k _
    -- Lift `C k ∈ span (pure tensors on S')` to `span (pure tensors on insert a S')` via linear map!
    let liftMap : ((∀ i : ↥S', R i.1) → K) →ₗ[K] ((∀ i : ↥(insert a S'), R i.1) → K) :=
      { toFun := fun g y => (b k).1 (y ⟨a, Finset.mem_insert_self a S'⟩) *
            g (fun i : ↥S' => y ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        map_add' := fun g₁ g₂ => by funext y; simp [mul_add]
        map_smul' := fun c g => by funext y; simp; ring }
    change liftMap (C k) ∈ _
    have hCk := ih (C k) (hCSlice k)
    have hImg : liftMap (C k) ∈ Submodule.map liftMap
        (Submodule.span K
          { f : (∀ i : ↥S', R i.1) → K |
              ∃ w : ∀ i : ↥S', R i.1 → K, (∀ i, w i ∈ V i.1) ∧ f = fun y => ∏ i : ↥S', w i (y i) }) :=
      Submodule.mem_map_of_mem hCk
    rw [Submodule.map_span] at hImg
    refine Submodule.span_mono ?_ hImg
    rintro _ ⟨f, ⟨w, hwV, rfl⟩, rfl⟩
    refine ⟨fun i => if h : i.1 = a then h.symm ▸ (b k).1
        else w ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩, ?_, ?_⟩
    · intro i
      by_cases hi : i.1 = a
      · rcases i with ⟨x, hx⟩; dsimp only at hi; subst hi; simp only [↓reduceDIte]; exact (b k).2
      · simp only [hi, ↓reduceDIte]; exact hwV ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hi⟩
    · funext y
      dsimp only [liftMap, LinearMap.coe_mk, AddHom.coe_mk]
      let aSub : ↥(insert a S') := ⟨a, Finset.mem_insert_self a S'⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ aSub)]
      have hHead : (if h : aSub.1 = a then h.symm ▸ (b k).1
          else w ⟨aSub.1, (Finset.mem_insert.mp aSub.2).resolve_left h⟩) (y aSub) =
          (b k).1 (y aSub) := by simp [aSub]
      rw [hHead]
      congr 1
      let eSub : ↥S' ≃ ↥(Finset.univ.erase aSub) :=
        { toFun := fun i => ⟨⟨i.1, Finset.mem_insert_of_mem i.2⟩,
              Finset.mem_erase.mpr ⟨fun h => by
                have hia : i.1 = a := congrArg Subtype.val h
                exact ha (hia ▸ i.2), Finset.mem_univ _⟩⟩
          invFun := fun i => ⟨i.1.1, (Finset.mem_insert.mp i.1.2).resolve_left
              (fun h => (Finset.mem_erase.mp i.2).1 (Subtype.ext h))⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Finset.prod_coe_sort (Finset.univ.erase aSub), ← Equiv.prod_comp eSub]
      apply Finset.prod_congr rfl; intro i _
      have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
      dsimp only [eSub, Equiv.coe_fn_mk]
      simp [hne]

end SharedPrelims

/-! ==========================================================================
## Part 1 — First Sharp `d = 2 → 3` Phase Transition (`15b-sharp-five.md`) &
##          One-Source Uniform Cutoff 3 on `Θ(2,...,2)` (`15b-theta4.md`)
========================================================================== -/

section Part1SharpFiveAndOneSource

/-- Source-hub scope with arm mask `U : Finset (Fin m)` on `thetaMArmInc m`. -/
def sourceScope {m : ℕ} (U : Finset (Fin m)) : Finset (Fin (m + 2)) :=
  insert 0 (U.image mArmSite)

/-- Sink-hub scope with arm mask `M : Finset (Fin m)` on `thetaMArmInc m`. -/
def sinkScope {m : ℕ} (M : Finset (Fin m)) : Finset (Fin (m + 2)) :=
  insert 1 (M.image mArmSite)

/-- Single-source exact-boundary premise family on `thetaMArmInc m` with source mask `U`
and sink masks `Sinks`. -/
def oneSourcePrem {m : ℕ} (U : Finset (Fin m)) (Sinks : Finset (Finset (Fin m))) :
    Finset (Finset (Fin (m + 2))) :=
  insert (sourceScope U) (Sinks.image sinkScope)

lemma mem_thetaMArmInc_zero (m : ℕ) (l : Fin m × Bool) :
    l ∈ thetaMArmInc m 0 ↔ l.2 = false := by
  unfold thetaMArmInc
  simp only [Fin.val_zero, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩; rw [← hi]
  · intro h; exact ⟨l.1, Prod.ext rfl h.symm⟩

private lemma fin_val_one_add_two (m : ℕ) : (1 : Fin (m + 2)).val = 1 := by
  rw [Fin.val_one' (m + 2), Nat.mod_eq_of_lt (by omega)]

lemma mem_thetaMArmInc_one (m : ℕ) (l : Fin m × Bool) :
    l ∈ thetaMArmInc m 1 ↔ l.2 = true := by
  unfold thetaMArmInc
  simp only [fin_val_one_add_two, Nat.one_ne_zero, ↓reduceDIte, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨i, hi⟩; rw [← hi]
  · intro h; exact ⟨l.1, Prod.ext rfl h.symm⟩

lemma mem_thetaMArmInc_arm {m : ℕ} (i : Fin m) (l : Fin m × Bool) :
    l ∈ thetaMArmInc m (mArmSite i) ↔ l.1 = i := by
  unfold thetaMArmInc mArmSite
  have h0 : ¬ (i.val + 2 = 0) := by omega
  have h1 : ¬ (i.val + 2 = 1) := by omega
  simp only [h0, h1, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton]
  have hi : (⟨i.val + 2 - 2, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
  rw [hi]
  rcases l with ⟨j, b⟩
  cases b <;> simp

lemma thetaMArmInc_active (m : ℕ) (l : Fin m × Bool) :
    l ∈ (Finset.univ : Finset (Fin (m + 2))).biUnion (thetaMArmInc m) := by
  refine Finset.mem_biUnion.mpr ?_
  cases h : l.2
  · exact ⟨0, Finset.mem_univ _, (mem_thetaMArmInc_zero m l).mpr h⟩
  · exact ⟨1, Finset.mem_univ _, (mem_thetaMArmInc_one m l).mpr h⟩

lemma mArmSite_ne_zero {m : ℕ} (i : Fin m) : mArmSite i ≠ (0 : Fin (m + 2)) := by
  intro h; have := congrArg Fin.val h; dsimp only [mArmSite] at this; rw [Fin.val_zero] at this; omega

lemma mArmSite_ne_one {m : ℕ} (i : Fin m) : mArmSite i ≠ (1 : Fin (m + 2)) := by
  intro h
  have := congrArg Fin.val h
  have h1 : (1 : Fin (m + 2)).val = 1 := fin_val_one_add_two m
  dsimp only [mArmSite] at this; omega

lemma mArmSite_injective {m : ℕ} : Function.Injective (@mArmSite m) := by
  intro i j h
  have := congrArg Fin.val h
  dsimp only [mArmSite] at this
  exact Fin.ext (by omega)

lemma thetaMArm_site_cases {m : ℕ} (e : Fin (m + 2)) :
    e = 0 ∨ e = 1 ∨ ∃ i : Fin m, e = mArmSite i := by
  by_cases h0 : e.val = 0
  · exact Or.inl (Fin.ext h0)
  · by_cases h1 : e.val = 1
    · exact Or.inr (Or.inl (Fin.ext (h1.trans (fin_val_one_add_two m).symm)))
    · exact Or.inr (Or.inr ⟨⟨e.val - 2, by omega⟩, Fin.ext (by dsimp [mArmSite]; omega)⟩)

lemma mem_boundaryLegs_sourceScope {m : ℕ} (U : Finset (Fin m)) (l : Fin m × Bool) :
    l ∈ boundaryLegs (thetaMArmInc m) (sourceScope U) ↔ l.2 = decide (l.1 ∈ U) := by
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, sourceScope,
    Finset.mem_insert, Finset.mem_image]
  rcases l with ⟨i, b⟩
  cases b
  · -- `l = (i, false)`: touched by `0` (in `sourceScope U`) and `mArmSite i`.
    -- In boundary iff `mArmSite i ∉ sourceScope U`, i.e., `i ∉ U`.
    have hDec : (false = decide (i ∈ U)) ↔ i ∉ U := by by_cases h : i ∈ U <;> simp [h]
    rw [hDec]
    constructor
    · rintro ⟨_, e, heOut, hle⟩ hiU
      rcases thetaMArm_site_cases e with rfl | rfl | ⟨j, rfl⟩
      · exact heOut (Or.inl rfl)
      · have := (mem_thetaMArmInc_one m (i, false)).mp hle; cases this
      · have hji : i = j := (mem_thetaMArmInc_arm j (i, false)).mp hle
        exact heOut (Or.inr ⟨i, hiU, hji ▸ rfl⟩)
    · intro hiNotU
      refine ⟨⟨0, Or.inl rfl, (mem_thetaMArmInc_zero m (i, false)).mpr rfl⟩,
              ⟨mArmSite i, ?_, (mem_thetaMArmInc_arm i (i, false)).mpr rfl⟩⟩
      rintro (h0 | ⟨j, hjU, hEq⟩)
      · exact mArmSite_ne_zero i h0
      · exact hiNotU (mArmSite_injective hEq ▸ hjU)
  · -- `l = (i, true)`: touched by `1` (not in `sourceScope U`) and `mArmSite i`.
    -- In boundary iff `mArmSite i ∈ sourceScope U`, i.e., `i ∈ U`.
    have hDec : (true = decide (i ∈ U)) ↔ i ∈ U := by by_cases h : i ∈ U <;> simp [h]
    rw [hDec]
    constructor
    · rintro ⟨⟨e, heIn, hle⟩, _⟩
      rcases heIn with rfl | ⟨j, hjU, rfl⟩
      · have := (mem_thetaMArmInc_zero m (i, true)).mp hle; cases this
      · have hji : i = j := (mem_thetaMArmInc_arm j (i, true)).mp hle
        exact hji ▸ hjU
    · intro hiU
      refine ⟨⟨mArmSite i, Or.inr ⟨i, hiU, rfl⟩, (mem_thetaMArmInc_arm i (i, true)).mpr rfl⟩,
              ⟨1, ?_, (mem_thetaMArmInc_one m (i, true)).mpr rfl⟩⟩
      rintro (h10 | ⟨j, _, hEq⟩)
      · have := congrArg Fin.val h10; rw [Fin.val_zero] at this
        have h1 : (1 : Fin (m + 2)).val = 1 := fin_val_one_add_two m; omega
      · exact mArmSite_ne_one j hEq

lemma mem_boundaryLegs_sinkScope {m : ℕ} (M : Finset (Fin m)) (l : Fin m × Bool) :
    l ∈ boundaryLegs (thetaMArmInc m) (sinkScope M) ↔ l.2 = decide (l.1 ∉ M) := by
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, sinkScope,
    Finset.mem_insert, Finset.mem_image]
  rcases l with ⟨i, b⟩
  cases b
  · -- `l = (i, false)`: touched by `0` (not in `sinkScope M`) and `mArmSite i`.
    -- In boundary iff `i ∈ M`.
    have hDec : (false = decide (i ∉ M)) ↔ i ∈ M := by by_cases h : i ∈ M <;> simp [h]
    rw [hDec]
    constructor
    · rintro ⟨⟨e, heIn, hle⟩, _⟩
      rcases heIn with rfl | ⟨j, hjM, rfl⟩
      · have := (mem_thetaMArmInc_one m (i, false)).mp hle; cases this
      · have hji : i = j := (mem_thetaMArmInc_arm j (i, false)).mp hle
        exact hji ▸ hjM
    · intro hiM
      refine ⟨⟨mArmSite i, Or.inr ⟨i, hiM, rfl⟩, (mem_thetaMArmInc_arm i (i, false)).mpr rfl⟩,
              ⟨0, ?_, (mem_thetaMArmInc_zero m (i, false)).mpr rfl⟩⟩
      rintro (h01 | ⟨j, _, hEq⟩)
      · have := congrArg Fin.val h01; rw [Fin.val_zero] at this
        have h1 : (1 : Fin (m + 2)).val = 1 := fin_val_one_add_two m; omega
      · exact mArmSite_ne_zero j hEq
  · -- `l = (i, true)`: touched by `1` (in `sinkScope M`) and `mArmSite i`.
    -- In boundary iff `i ∉ M`.
    have hDec : (true = decide (i ∉ M)) ↔ i ∉ M := by by_cases h : i ∈ M <;> simp [h]
    rw [hDec]
    constructor
    · rintro ⟨_, e, heOut, hle⟩ hiM
      rcases thetaMArm_site_cases e with rfl | rfl | ⟨j, rfl⟩
      · have := (mem_thetaMArmInc_zero m (i, true)).mp hle; cases this
      · exact heOut (Or.inl rfl)
      · have hji : i = j := (mem_thetaMArmInc_arm j (i, true)).mp hle
        exact heOut (Or.inr ⟨i, hiM, hji ▸ rfl⟩)
    · intro hiNotM
      refine ⟨⟨1, Or.inl rfl, (mem_thetaMArmInc_one m (i, true)).mpr rfl⟩,
              ⟨mArmSite i, ?_, (mem_thetaMArmInc_arm i (i, true)).mpr rfl⟩⟩
      rintro (h1 | ⟨j, hjM, hEq⟩)
      · exact mArmSite_ne_one i h1
      · exact hiNotM (mArmSite_injective hEq ▸ hjM)

/-- Extract the source hub tensor on `thetaMArmInc m`. -/
def thetaSrc {K : Type} [Field K] {m : ℕ} {Dom : Fin m × Bool → Type}
    (T : ∀ e : Fin (m + 2), HNTensorK K Dom (thetaMArmInc m e))
    (x : ∀ i : Fin m, Dom (i, false)) : K :=
  T 0 (fun l =>
    have h : (l.1.1, false) = l.1 := Prod.ext rfl ((mem_thetaMArmInc_zero m l.1).mp l.2).symm
    h ▸ x l.1.1)

/-- Extract the sink hub tensor on `thetaMArmInc m`. -/
def thetaSnk {K : Type} [Field K] {m : ℕ} {Dom : Fin m × Bool → Type}
    (T : ∀ e : Fin (m + 2), HNTensorK K Dom (thetaMArmInc m e))
    (y : ∀ i : Fin m, Dom (i, true)) : K :=
  T 1 (fun l =>
    have h : (l.1.1, true) = l.1 := Prod.ext rfl ((mem_thetaMArmInc_one m l.1).mp l.2).symm
    h ▸ y l.1.1)

/-- Extract the arm `i` midpoint matrix on `thetaMArmInc m`. -/
def thetaArm {K : Type} [Field K] {m : ℕ} {Dom : Fin m × Bool → Type}
    (T : ∀ e : Fin (m + 2), HNTensorK K Dom (thetaMArmInc m e))
    (i : Fin m) (a : Dom (i, false)) (b : Dom (i, true)) : K :=
  T (mArmSite i) (fun l =>
    have hi : i = l.1.1 := ((mem_thetaMArmInc_arm i l.1).mp l.2).symm
    match h : l.1.2 with
    | false =>
      have hEq : (i, false) = l.1 := Prod.ext hi h.symm
      hEq ▸ a
    | true =>
      have hEq : (i, true) = l.1 := Prod.ext hi h.symm
      hEq ▸ b)

/-- Build a tensor family on `thetaMArmInc m` from `(h, k, A)`. -/
def mkThetaTN {K : Type} [Field K] {m : ℕ} {Dom : Fin m × Bool → Type}
    (src : (∀ i : Fin m, Dom (i, false)) → K)
    (snk : (∀ i : Fin m, Dom (i, true)) → K)
    (arm : ∀ i : Fin m, Dom (i, false) → Dom (i, true) → K) :
    ∀ e : Fin (m + 2), HNTensorK K Dom (thetaMArmInc m e) := fun e x =>
  if h0 : e.val = 0 then
    src (fun i => x ⟨(i, false), by
      have he : e = 0 := Fin.ext h0
      rw [he]; exact (mem_thetaMArmInc_zero m _).mpr rfl⟩)
  else if h1 : e.val = 1 then
    snk (fun i => x ⟨(i, true), by
      have he : e = 1 := Fin.ext (h1.trans (fin_val_one_add_two m).symm)
      rw [he]; exact (mem_thetaMArmInc_one m _).mpr rfl⟩)
  else
    let i : Fin m := ⟨e.val - 2, by have := e.isLt; omega⟩
    have he : e = mArmSite i := Fin.ext (by dsimp [mArmSite, i]; omega)
    arm i
      (x ⟨(i, false), by rw [he]; exact (mem_thetaMArmInc_arm i _).mpr rfl⟩)
      (x ⟨(i, true), by rw [he]; exact (mem_thetaMArmInc_arm i _).mpr rfl⟩)

lemma thetaSrc_mkThetaTN {K : Type} [Field K] {m : ℕ} {Dom : Fin m × Bool → Type}
    (src : (∀ i : Fin m, Dom (i, false)) → K)
    (snk : (∀ i : Fin m, Dom (i, true)) → K)
    (arm : ∀ i : Fin m, Dom (i, false) → Dom (i, true) → K)
    (x : ∀ i : Fin m, Dom (i, false)) :
    thetaSrc (mkThetaTN src snk arm) x = src x := by
  unfold thetaSrc mkThetaTN
  simp only [Fin.val_zero, ↓reduceDIte]

lemma thetaSnk_mkThetaTN {K : Type} [Field K] {m : ℕ} {Dom : Fin m × Bool → Type}
    (src : (∀ i : Fin m, Dom (i, false)) → K)
    (snk : (∀ i : Fin m, Dom (i, true)) → K)
    (arm : ∀ i : Fin m, Dom (i, false) → Dom (i, true) → K)
    (y : ∀ i : Fin m, Dom (i, true)) :
    thetaSnk (mkThetaTN src snk arm) y = snk y := by
  unfold thetaSnk mkThetaTN
  simp only [fin_val_one_add_two, Nat.one_ne_zero, ↓reduceDIte]

lemma thetaArm_mkThetaTN {K : Type} [Field K] {m : ℕ} {Dom : Fin m × Bool → Type}
    (src : (∀ i : Fin m, Dom (i, false)) → K)
    (snk : (∀ i : Fin m, Dom (i, true)) → K)
    (arm : ∀ i : Fin m, Dom (i, false) → Dom (i, true) → K)
    (i : Fin m) (a : Dom (i, false)) (b : Dom (i, true)) :
    thetaArm (mkThetaTN src snk arm) i a b = arm i a b := by
  unfold thetaArm mkThetaTN mArmSite
  have h0 : ¬ (i.val + 2 = 0) := by omega
  have h1 : ¬ (i.val + 2 = 1) := by omega
  simp only [h0, h1, ↓reduceDIte]
  have hi : (⟨i.val + 2 - 2, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
  generalize_proofs _ _ _ _ _
  cases hi
  rfl

/-- Explicit contraction formula for `evalFullTNK` on `thetaMArmInc m`. -/
lemma evalFullTNK_thetaMArm {K : Type} [Field K] {m : ℕ}
    {Dom : Fin m × Bool → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin (m + 2), HNTensorK K Dom (thetaMArmInc m e)) :
    evalFullTNK (thetaMArmInc m) T ∅ emptyLegAssign =
      ∑ x : (∀ i : Fin m, Dom (i, false)), ∑ y : (∀ i : Fin m, Dom (i, true)),
        thetaSrc T x * thetaSnk T y * ∏ i : Fin m, thetaArm T i (x i) (y i) := by
  unfold evalFullTNK evalSubTNK
  let eW : ((∀ i : Fin m, Dom (i, false)) × (∀ i : Fin m, Dom (i, true))) ≃
      LegAssign Dom ((Finset.univ : Finset (Fin (m + 2))).biUnion (thetaMArmInc m) \ ∅) :=
    { toFun := fun xy l =>
        match h : l.1.2 with
        | false =>
          have hEq : (l.1.1, false) = l.1 := Prod.ext rfl h.symm
          hEq ▸ xy.1 l.1.1
        | true =>
          have hEq : (l.1.1, true) = l.1 := Prod.ext rfl h.symm
          hEq ▸ xy.2 l.1.1
      invFun := fun w =>
        (fun i => w ⟨(i, false), Finset.mem_sdiff.mpr ⟨thetaMArmInc_active m _, Finset.notMem_empty _⟩⟩,
         fun i => w ⟨(i, true), Finset.mem_sdiff.mpr ⟨thetaMArmInc_active m _, Finset.notMem_empty _⟩⟩)
      left_inv := fun ⟨x, y⟩ => by ext i <;> rfl
      right_inv := fun w => by
        funext ⟨⟨i, b⟩, hb⟩
        cases b <;> rfl }
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  let eE : (Unit ⊕ Unit ⊕ Fin m) ≃ ↥(Finset.univ : Finset (Fin (m + 2))) :=
    { toFun := fun s => match s with
        | Sum.inl () => ⟨0, Finset.mem_univ _⟩
        | Sum.inr (Sum.inl ()) => ⟨1, Finset.mem_univ _⟩
        | Sum.inr (Sum.inr i) => ⟨mArmSite i, Finset.mem_univ _⟩
      invFun := fun e =>
        if _h0 : e.1.val = 0 then Sum.inl ()
        else if _h1 : e.1.val = 1 then Sum.inr (Sum.inl ())
        else Sum.inr (Sum.inr ⟨e.1.val - 2, by have := e.1.isLt; omega⟩)
      left_inv := fun s => by
        rcases s with ⟨⟩ | ⟨⟨⟩ | i⟩
        · simp
        · simp
        · have h1 : ¬ (i.val + 2 = 1) := by omega
          simp [mArmSite, h1]
      right_inv := fun ⟨e, _⟩ => by
        rcases thetaMArm_site_cases e with rfl | rfl | ⟨i, rfl⟩
        · simp
        · simp
        · have h1 : ¬ (i.val + 2 = 1) := by omega
          apply Subtype.ext; apply Fin.ext
          simp [mArmSite, h1] }
  rw [← Equiv.prod_comp eE, Fintype.prod_sum_type, Fintype.prod_sum_type,
      Fintype.prod_unique, Fintype.prod_unique, ← mul_assoc]
  congr 1
  · congr 1
    · unfold thetaSrc; apply congrArg (T 0); funext ⟨⟨i, b⟩, hb⟩
      have hb' : b = false := (mem_thetaMArmInc_zero m (i, b)).mp hb
      subst hb'; simp [eW, eE]
    · unfold thetaSnk; apply congrArg (T 1); funext ⟨⟨i, b⟩, hb⟩
      have hb' : b = true := (mem_thetaMArmInc_one m (i, b)).mp hb
      subst hb'; simp [eW, eE]
  · apply Finset.prod_congr rfl; intro i _
    unfold thetaArm; apply congrArg (T (mArmSite i)); funext ⟨⟨j, b⟩, hb⟩
    have hji : j = i := (mem_thetaMArmInc_arm i (j, b)).mp hb
    subst hji; cases b <;> simp [eW, eE]

/-- Explicit contraction formula for `sourceScope U` on `thetaMArmInc m`. -/
lemma evalSubTNK_thetaMArm_sourceScope {K : Type} [Field K] {m : ℕ}
    {Dom : Fin m × Bool → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin (m + 2), HNTensorK K Dom (thetaMArmInc m e))
    (U : Finset (Fin m))
    (b : LegAssign Dom (boundaryLegs (thetaMArmInc m) (sourceScope U))) :
    evalSubTNK (thetaMArmInc m) T (sourceScope U)
        (boundaryLegs (thetaMArmInc m) (sourceScope U)) b =
      ∑ w : (∀ i : ↥U, Dom (i.1, false)),
        thetaSrc T (fun i =>
          if h : i ∈ U then w ⟨i, h⟩
          else b ⟨(i, false), (mem_boundaryLegs_sourceScope U (i, false)).mpr (by simp [h])⟩) *
        ∏ i : ↥U, thetaArm T i.1 (w i)
          (b ⟨(i.1, true), (mem_boundaryLegs_sourceScope U (i.1, true)).mpr (by simp [i.2])⟩) := by
  unfold evalSubTNK
  let IntSet := (sourceScope U).biUnion (thetaMArmInc m) \
      boundaryLegs (thetaMArmInc m) (sourceScope U)
  have hMemInt : ∀ l : Fin m × Bool, l ∈ IntSet ↔ l.1 ∈ U ∧ l.2 = false := by
    intro ⟨i, c⟩
    simp only [IntSet, Finset.mem_sdiff, Finset.mem_biUnion, mem_boundaryLegs_sourceScope]
    cases c
    · by_cases hi : i ∈ U
      · simp only [hi, decide_true, Bool.false_eq_true, not_false_eq_true, and_true, iff_true]
        exact ⟨0, Finset.mem_insert_self _ _, (mem_thetaMArmInc_zero m _).mpr rfl⟩
      · simp [hi]
    · by_cases hi : i ∈ U
      · simp [hi]
      · simp only [hi, decide_false, Bool.true_eq_false, not_false_eq_true, and_true, and_false,
          iff_false, not_exists, not_and]
        intro e he hle
        rcases Finset.mem_insert.mp he with rfl | heImg
        · exact absurd ((mem_thetaMArmInc_zero m _).mp hle) (by simp)
        · rcases Finset.mem_image.mp heImg with ⟨j, hjU, rfl⟩
          have hji : i = j := (mem_thetaMArmInc_arm j _).mp hle
          exact hi (hji.symm ▸ hjU)
  let eW : (∀ i : ↥U, Dom (i.1, false)) ≃ LegAssign Dom IntSet :=
    { toFun := fun w l =>
        have h := (hMemInt l.1).mp l.2
        have hEq : (l.1.1, false) = l.1 := Prod.ext rfl h.2.symm
        hEq ▸ w ⟨l.1.1, h.1⟩
      invFun := fun w i => w ⟨(i.1, false), (hMemInt (i.1, false)).mpr ⟨i.2, rfl⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun w => by
        funext ⟨⟨i, c⟩, hc⟩
        have h := (hMemInt (i, c)).mp hc
        dsimp only at h
        cases h.2; rfl }
  rw [← Equiv.sum_comp eW]
  apply Finset.sum_congr rfl; intro w _
  let eE : (Unit ⊕ ↥U) ≃ ↥(sourceScope U) :=
    { toFun := fun s => match s with
        | Sum.inl () => ⟨0, Finset.mem_insert_self _ _⟩
        | Sum.inr i => ⟨mArmSite i.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem mArmSite i.2)⟩
      invFun := fun e =>
        if h0 : e.1 = 0 then Sum.inl ()
        else
          let hImg := (Finset.mem_insert.mp e.2).resolve_left h0
          Sum.inr ⟨⟨e.1.val - 2, by
            rcases Finset.mem_image.mp hImg with ⟨j, _, hj⟩
            rw [← hj]; dsimp [mArmSite]; omega⟩, by
            rcases Finset.mem_image.mp hImg with ⟨j, hj, hje⟩
            have hEq : (⟨e.1.val - 2, by rw [← hje]; dsimp [mArmSite]; omega⟩ : Fin m) = j := by
              have hv : e.1.val = j.val + 2 := congrArg Fin.val hje.symm
              apply Fin.ext; dsimp; omega
            exact hEq.symm ▸ hj⟩
      left_inv := fun s => by
        rcases s with ⟨⟩ | ⟨i, hi⟩
        · simp
        · simp [mArmSite]
      right_inv := fun ⟨e, he⟩ => by
        by_cases h0 : e = 0
        · subst h0; simp
        · simp only [h0, ↓reduceDIte]
          rcases Finset.mem_image.mp ((Finset.mem_insert.mp he).resolve_left h0) with ⟨j, _, rfl⟩
          apply Subtype.ext; apply Fin.ext; simp [mArmSite] }
  rw [← Equiv.prod_comp eE, Fintype.prod_sum_type, Fintype.prod_unique]
  congr 1
  · unfold thetaSrc; apply congrArg (T 0); funext ⟨⟨i, c⟩, hc⟩
    have hc' : c = false := (mem_thetaMArmInc_zero m (i, c)).mp hc
    subst hc'
    by_cases hi : i ∈ U
    · have hNB : (i, false) ∉ boundaryLegs (thetaMArmInc m) (sourceScope U) := by
        rw [mem_boundaryLegs_sourceScope]; simp [hi]
      simp [eE, eW, hi, hNB]
    · have hB : (i, false) ∈ boundaryLegs (thetaMArmInc m) (sourceScope U) := by
        rw [mem_boundaryLegs_sourceScope]; simp [hi]
      simp [eE, hi, hB]
  · apply Finset.prod_congr rfl; intro i _
    unfold thetaArm; apply congrArg (T (mArmSite i.1)); funext ⟨⟨j, c⟩, hc⟩
    have hji : j = i.1 := (mem_thetaMArmInc_arm i.1 (j, c)).mp hc
    subst hji
    cases c
    · have hNB : (i.1, false) ∉ boundaryLegs (thetaMArmInc m) (sourceScope U) := by
        rw [mem_boundaryLegs_sourceScope]; simp [i.2]
      simp [eE, eW, hNB]
    · have hB : (i.1, true) ∈ boundaryLegs (thetaMArmInc m) (sourceScope U) := by
        rw [mem_boundaryLegs_sourceScope]; simp [i.2]
      simp [eE, hB]

/-- Explicit contraction formula for `sinkScope M` on `thetaMArmInc m`. -/
lemma evalSubTNK_thetaMArm_sinkScope {K : Type} [Field K] {m : ℕ}
    {Dom : Fin m × Bool → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin (m + 2), HNTensorK K Dom (thetaMArmInc m e))
    (M : Finset (Fin m))
    (b : LegAssign Dom (boundaryLegs (thetaMArmInc m) (sinkScope M))) :
    evalSubTNK (thetaMArmInc m) T (sinkScope M)
        (boundaryLegs (thetaMArmInc m) (sinkScope M)) b =
      ∑ w : (∀ i : ↥M, Dom (i.1, true)),
        thetaSnk T (fun i =>
          if h : i ∈ M then w ⟨i, h⟩
          else b ⟨(i, true), (mem_boundaryLegs_sinkScope M (i, true)).mpr (by simp [h])⟩) *
        ∏ i : ↥M, thetaArm T i.1
          (b ⟨(i.1, false), (mem_boundaryLegs_sinkScope M (i.1, false)).mpr (by simp [i.2])⟩)
          (w i) := by
  unfold evalSubTNK
  let IntSet := (sinkScope M).biUnion (thetaMArmInc m) \
      boundaryLegs (thetaMArmInc m) (sinkScope M)
  have hMemInt : ∀ l : Fin m × Bool, l ∈ IntSet ↔ l.1 ∈ M ∧ l.2 = true := by
    intro ⟨i, c⟩
    simp only [IntSet, Finset.mem_sdiff, Finset.mem_biUnion, mem_boundaryLegs_sinkScope]
    cases c
    · by_cases hi : i ∈ M
      · simp [hi]
      · simp only [hi, not_false_eq_true, decide_true, Bool.false_eq_true, and_true, and_false,
          iff_false, not_exists, not_and]
        intro e he hle
        rcases Finset.mem_insert.mp he with rfl | heImg
        · exact absurd ((mem_thetaMArmInc_one m _).mp hle) (by simp)
        · rcases Finset.mem_image.mp heImg with ⟨j, hjM, rfl⟩
          have hji : i = j := (mem_thetaMArmInc_arm j _).mp hle
          exact hi (hji.symm ▸ hjM)
    · by_cases hi : i ∈ M
      · simp only [hi, not_true_eq_false, decide_false, Bool.true_eq_false, not_false_eq_true,
          and_true, iff_true]
        exact ⟨1, Finset.mem_insert_self _ _, (mem_thetaMArmInc_one m _).mpr rfl⟩
      · simp [hi]
  let eW : (∀ i : ↥M, Dom (i.1, true)) ≃ LegAssign Dom IntSet :=
    { toFun := fun w l =>
        have h := (hMemInt l.1).mp l.2
        have hEq : (l.1.1, true) = l.1 := Prod.ext rfl h.2.symm
        hEq ▸ w ⟨l.1.1, h.1⟩
      invFun := fun w i => w ⟨(i.1, true), (hMemInt (i.1, true)).mpr ⟨i.2, rfl⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun w => by
        funext ⟨⟨i, c⟩, hc⟩
        have h := (hMemInt (i, c)).mp hc
        dsimp only at h
        cases h.2; rfl }
  rw [← Equiv.sum_comp eW]
  apply Finset.sum_congr rfl; intro w _
  let eE : (Unit ⊕ ↥M) ≃ ↥(sinkScope M) :=
    { toFun := fun s => match s with
        | Sum.inl () => ⟨1, Finset.mem_insert_self _ _⟩
        | Sum.inr i => ⟨mArmSite i.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem mArmSite i.2)⟩
      invFun := fun e =>
        if h1 : e.1 = 1 then Sum.inl ()
        else
          let hImg := (Finset.mem_insert.mp e.2).resolve_left h1
          Sum.inr ⟨⟨e.1.val - 2, by
            rcases Finset.mem_image.mp hImg with ⟨j, _, hj⟩
            rw [← hj]; dsimp [mArmSite]; omega⟩, by
            rcases Finset.mem_image.mp hImg with ⟨j, hj, hje⟩
            have hEq : (⟨e.1.val - 2, by rw [← hje]; dsimp [mArmSite]; omega⟩ : Fin m) = j := by
              have hv : e.1.val = j.val + 2 := congrArg Fin.val hje.symm
              apply Fin.ext; dsimp; omega
            exact hEq.symm ▸ hj⟩
      left_inv := fun s => by
        rcases s with ⟨⟩ | ⟨i, hi⟩
        · simp
        · simp [mArmSite]
      right_inv := fun ⟨e, he⟩ => by
        by_cases h1 : e = 1
        · subst h1; simp
        · simp only [h1, ↓reduceDIte]
          rcases Finset.mem_image.mp ((Finset.mem_insert.mp he).resolve_left h1) with ⟨j, _, rfl⟩
          apply Subtype.ext; apply Fin.ext; simp [mArmSite] }
  rw [← Equiv.prod_comp eE, Fintype.prod_sum_type, Fintype.prod_unique]
  congr 1
  · unfold thetaSnk; apply congrArg (T 1); funext ⟨⟨i, c⟩, hc⟩
    have hc' : c = true := (mem_thetaMArmInc_one m (i, c)).mp hc
    subst hc'
    by_cases hi : i ∈ M
    · have hNB : (i, true) ∉ boundaryLegs (thetaMArmInc m) (sinkScope M) := by
        rw [mem_boundaryLegs_sinkScope]; simp [hi]
      simp [eE, eW, hi, hNB]
    · have hB : (i, true) ∈ boundaryLegs (thetaMArmInc m) (sinkScope M) := by
        rw [mem_boundaryLegs_sinkScope]; simp [hi]
      simp [eE, hi, hB]
  · apply Finset.prod_congr rfl; intro i _
    unfold thetaArm; apply congrArg (T (mArmSite i.1)); funext ⟨⟨j, c⟩, hc⟩
    have hji : j = i.1 := (mem_thetaMArmInc_arm i.1 (j, c)).mp hc
    subst hji
    cases c
    · have hB : (i.1, false) ∈ boundaryLegs (thetaMArmInc m) (sinkScope M) := by
        rw [mem_boundaryLegs_sinkScope]; simp [i.2]
      simp [eE, hB]
    · have hNB : (i.1, true) ∉ boundaryLegs (thetaMArmInc m) (sinkScope M) := by
        rw [mem_boundaryLegs_sinkScope]; simp [i.2]
      simp [eE, eW, hNB]

/-- Build a boundary assignment for `sinkScope M` from arbitrary `x : ∀ i, Dom (i, false)` and
`y : ∀ i, Dom (i, true)`. -/
def sinkBdryOf {m : ℕ} {Dom : Fin m × Bool → Type} (M : Finset (Fin m))
    (x : ∀ i : Fin m, Dom (i, false)) (y : ∀ i : Fin m, Dom (i, true)) :
    LegAssign Dom (boundaryLegs (thetaMArmInc m) (sinkScope M)) := fun l =>
  have h := (mem_boundaryLegs_sinkScope M l.1).mp l.2
  if hm : l.1.1 ∈ M then
    have hEq : (l.1.1, false) = l.1 := Prod.ext rfl (by simpa [hm] using h.symm)
    hEq ▸ x l.1.1
  else
    have hEq : (l.1.1, true) = l.1 := Prod.ext rfl (by simpa [hm] using h.symm)
    hEq ▸ y l.1.1

/-- Build a boundary assignment for `sourceScope U` from arbitrary `x : ∀ i, Dom (i, false)` and
`y : ∀ i, Dom (i, true)`. -/
def sourceBdryOf {m : ℕ} {Dom : Fin m × Bool → Type} (U : Finset (Fin m))
    (x : ∀ i : Fin m, Dom (i, false)) (y : ∀ i : Fin m, Dom (i, true)) :
    LegAssign Dom (boundaryLegs (thetaMArmInc m) (sourceScope U)) := fun l =>
  have h := (mem_boundaryLegs_sourceScope U l.1).mp l.2
  if hu : l.1.1 ∈ U then
    have hEq : (l.1.1, true) = l.1 := Prod.ext rfl (by simpa [hu] using h.symm)
    hEq ▸ y l.1.1
  else
    have hEq : (l.1.1, false) = l.1 := Prod.ext rfl (by simpa [hu] using h.symm)
    hEq ▸ x l.1.1

lemma evalSubTNK_sourceScope_sourceBdryOf {K : Type} [Field K] {m : ℕ}
    {Dom : Fin m × Bool → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin (m + 2), HNTensorK K Dom (thetaMArmInc m e))
    (U : Finset (Fin m))
    (x : ∀ i : Fin m, Dom (i, false)) (y : ∀ i : Fin m, Dom (i, true)) :
    evalSubTNK (thetaMArmInc m) T (sourceScope U)
        (boundaryLegs (thetaMArmInc m) (sourceScope U)) (sourceBdryOf U x y) =
      ∑ w : (∀ i : ↥U, Dom (i.1, false)),
        thetaSrc T (fun i => if h : i ∈ U then w ⟨i, h⟩ else x i) *
        ∏ i : ↥U, thetaArm T i.1 (w i) (y i.1) := by
  rw [evalSubTNK_thetaMArm_sourceScope]
  apply Finset.sum_congr rfl; intro w _
  congr 1
  · apply congrArg (thetaSrc T); funext i
    by_cases hi : i ∈ U
    · simp [hi]
    · simp [hi, sourceBdryOf]
  · apply Finset.prod_congr rfl; intro i _
    simp [sourceBdryOf, i.2]

lemma evalSubTNK_sinkScope_sinkBdryOf {K : Type} [Field K] {m : ℕ}
    {Dom : Fin m × Bool → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin (m + 2), HNTensorK K Dom (thetaMArmInc m e))
    (M : Finset (Fin m))
    (x : ∀ i : Fin m, Dom (i, false)) (y : ∀ i : Fin m, Dom (i, true)) :
    evalSubTNK (thetaMArmInc m) T (sinkScope M)
        (boundaryLegs (thetaMArmInc m) (sinkScope M)) (sinkBdryOf M x y) =
      ∑ w : (∀ i : ↥M, Dom (i.1, true)),
        thetaSnk T (fun i => if h : i ∈ M then w ⟨i, h⟩ else y i) *
        ∏ i : ↥M, thetaArm T i.1 (x i.1) (w i) := by
  rw [evalSubTNK_thetaMArm_sinkScope]
  apply Finset.sum_congr rfl; intro w _
  congr 1
  · apply congrArg (thetaSnk T); funext i
    by_cases hi : i ∈ M
    · simp [hi]
    · simp [hi, sinkBdryOf]
  · apply Finset.prod_congr rfl; intro i _
    simp [sinkBdryOf, i.2]

/-! ### 1a. The 5-Arm Sharp `d = 2 → 3` Phase Transition (`15b-sharp-five.md`) -/

/-- The 6 sink arm masks of the 5-arm phase-transition family (arms `0=a, 1=b, 2=c, 3=e, 4=d`):
codes `28 = ced`, `26 = bed`, `25 = aed`, `8 = e`, `7 = abc`, `23 = abcd`. -/
def theta5JumpSinks : Finset (Finset (Fin 5)) :=
  {{2, 3, 4}, {1, 3, 4}, {0, 3, 4}, {3}, {0, 1, 2}, {0, 1, 2, 4}}

/-- The 7 connected exact-boundary premises of the 5-arm phase-transition family on
`thetaMArmInc 5` (`Θ(2,2,2,2,2)`): single source mask `{4}` (`d`) and the 6 sink masks. -/
def theta5JumpPrem : Finset (Finset (Fin 7)) :=
  oneSourcePrem {4} theta5JumpSinks

/-- `1_univ` belongs to the integer row lattice of `theta5JumpPrem` with integer coefficients
`(1, 1, 1, 1, -2, 3, -3)`. -/
theorem theta5Jump_insideLattice : InIntRowLattice theta5JumpPrem := by
  let c : Finset (Fin 7) → ℤ := fun A =>
    if A = sourceScope {4} then 1
    else if A = sinkScope {2, 3, 4} then 1
    else if A = sinkScope {1, 3, 4} then 1
    else if A = sinkScope {0, 3, 4} then 1
    else if A = sinkScope {3} then -2
    else if A = sinkScope {0, 1, 2} then 3
    else if A = sinkScope {0, 1, 2, 4} then -3
    else 0
  refine ⟨c, fun e => ?_⟩
  fin_cases e <;> decide

/-- Core 3-coordinate subspace obstruction: if `H ≤ (Fin 3 → K)` has `finrank K H ≤ 2` and
contains `(s,s,s)`, `p₁`, `p₂`, `(t,t,t)` linked by three shift steps, then `s = t`!
Works over EVERY field `K` (arbitrary characteristic). -/
lemma shift_chain_three_eq_of_finrank_le_two {K : Type} [Field K]
    (H : Submodule K (Fin 3 → K)) (hDim : Module.finrank K H ≤ 2)
    (p₀ p₁ p₂ p₃ : Fin 3 → K)
    (hp₀ : p₀ ∈ H) (hp₁ : p₁ ∈ H) (hp₂ : p₂ ∈ H) (hp₃ : p₃ ∈ H)
    (s t : K)
    (h0 : p₀ 0 = s ∧ p₀ 1 = s ∧ p₀ 2 = s)
    (h3 : p₃ 0 = t ∧ p₃ 1 = t ∧ p₃ 2 = t)
    (hs01 : p₀ 0 = p₁ 1 ∧ p₀ 1 = p₁ 2)
    (hs12 : p₁ 0 = p₂ 1 ∧ p₁ 1 = p₂ 2)
    (hs23 : p₂ 0 = p₃ 1 ∧ p₂ 1 = p₃ 2) :
    s = t := by
  by_contra hne
  have hts : t - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  -- The four triples are literally `(s,s,s), (t,s,s), (t,t,s), (t,t,t)`, so their
  -- successive differences span all of `Fin 3 → K`!
  have he0 : Pi.single (0 : Fin 3) (1 : K) ∈ H := by
    have hEq : Pi.single (0 : Fin 3) (1 : K) = (t - s)⁻¹ • (p₁ - p₀) := by
      funext i; fin_cases i
      · simp [hs12.1, hs23.2, h3.2.2, h0.1, inv_mul_cancel₀ hts]
      · simp [← hs01.1, h0.1, h0.2.1]
      · simp [← hs01.2, h0.2.1, h0.2.2]
    rw [hEq]; exact H.smul_mem _ (H.sub_mem hp₁ hp₀)
  have he1 : Pi.single (1 : Fin 3) (1 : K) ∈ H := by
    have hEq : Pi.single (1 : Fin 3) (1 : K) = (t - s)⁻¹ • (p₂ - p₁) := by
      funext i; fin_cases i
      · simp [hs23.1, h3.2.1, hs12.1, hs23.2, h3.2.2]
      · simp [hs23.2, h3.2.2, ← hs01.1, h0.1, inv_mul_cancel₀ hts]
      · simp [← hs12.2, ← hs01.1, ← hs01.2, h0.1, h0.2.1]
    rw [hEq]; exact H.smul_mem _ (H.sub_mem hp₂ hp₁)
  have he2 : Pi.single (2 : Fin 3) (1 : K) ∈ H := by
    have hEq : Pi.single (2 : Fin 3) (1 : K) = (t - s)⁻¹ • (p₃ - p₂) := by
      funext i; fin_cases i
      · simp [h3.1, hs23.1, h3.2.1]
      · simp [h3.2.1, hs23.2, h3.2.2]
      · simp [h3.2.2, ← hs12.2, ← hs01.1, h0.1, inv_mul_cancel₀ hts]
    rw [hEq]; exact H.smul_mem _ (H.sub_mem hp₃ hp₂)
  have hTop : H = ⊤ := by
    rw [eq_top_iff]; intro v _
    have hv : v = v 0 • Pi.single (0 : Fin 3) (1 : K) +
        v 1 • Pi.single (1 : Fin 3) (1 : K) +
        v 2 • Pi.single (2 : Fin 3) (1 : K) := by
      funext i; fin_cases i <;> simp
    rw [hv]
    exact H.add_mem (H.add_mem (H.smul_mem _ he0) (H.smul_mem _ he1)) (H.smul_mem _ he2)
  have hRk : Module.finrank K H = 3 := by
    rw [hTop, finrank_top, Module.finrank_fin_fun]
  omega

/-- Helper to combine a 4-tuple on base arms `{0,1,2,3}` with a value on arm `4`. -/
private def snoc5 {α : Fin 5 → Type} (u : ∀ i : Fin 4, α i.castSucc) (v : α 4) :
    ∀ i : Fin 5, α i := fun i =>
  if h : i.val < 4 then u ⟨i.val, h⟩
  else
    have h4 : (4 : Fin 5) = i := Fin.ext (by omega)
    h4 ▸ v

private lemma snoc5_castSucc {α : Fin 5 → Type} (u : ∀ i : Fin 4, α i.castSucc) (v : α 4)
    (i : Fin 4) : snoc5 u v i.castSucc = u i := by
  simp [snoc5, i.isLt]

private lemma snoc5_four {α : Fin 5 → Type} (u : ∀ i : Fin 4, α i.castSucc) (v : α 4) :
    snoc5 u v 4 = v := by
  simp [snoc5]

private def snoc5Equiv {α : Fin 5 → Type} :
    ((∀ i : Fin 4, α i.castSucc) × α 4) ≃ (∀ i : Fin 5, α i) where
  toFun p := snoc5 p.1 p.2
  invFun f := (fun i => f i.castSucc, f 4)
  left_inv := fun ⟨u, v⟩ => Prod.ext (funext fun i => snoc5_castSucc u v i) (snoc5_four u v)
  right_inv f := funext fun i => by
    by_cases h : i.val < 4
    · have hi : i = (⟨i.val, h⟩ : Fin 4).castSucc := Fin.ext rfl
      dsimp only
      rw [hi, snoc5_castSucc]
    · have h4 : i = 4 := Fin.ext (by omega)
      dsimp only
      subst h4; exact snoc5_four _ _

private lemma prod_univ_five_snoc {K : Type} [CommMonoid K] (f : Fin 5 → K) :
    (∏ i : Fin 5, f i) = (∏ i : Fin 4, f i.castSucc) * f 4 :=
  Fin.prod_univ_castSucc f

/-- **HEADLINE THEOREM 1A (`theta5Jump_dim_le_two`):**
On the 5-arm separate-hub theta `Θ(2,2,2,2,2)` (`thetaMArmInc 5`) with the 7 connected
exact-boundary premises `theta5JumpPrem`, over **ANY** field `K` (in particular `ℝ` and `ℂ`),
whenever the distinguished arm's output wire `(4, true)` has dimension `≤ 2` (with completely
unrestricted singular/rectangular dimensions on all other 9 wires!), every pair of models agreeing
on all 7 premises has identical full targets! -/
theorem theta5Jump_dim_le_two (K : Type) [Field K]
    (Dom : Fin 5 × Bool → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (hDim4 : Fintype.card (Dom (4, true)) ≤ 2)
    (T₀ T₁ : ∀ e : Fin 7, HNTensorK K Dom (thetaMArmInc 5 e))
    (hPrem : ∀ A ∈ theta5JumpPrem,
      evalSubTNK (thetaMArmInc 5) T₀ A (boundaryLegs (thetaMArmInc 5) A) =
      evalSubTNK (thetaMArmInc 5) T₁ A (boundaryLegs (thetaMArmInc 5) A)) :
    evalFullTNK (thetaMArmInc 5) T₀ ∅ = evalFullTNK (thetaMArmInc 5) T₁ ∅ := by
  funext x₀_emp
  have hx₀ : x₀_emp = emptyLegAssign := funext fun l => nomatch l.2
  rw [hx₀]
  by_cases hEmp : ∃ l : Fin 5 × Bool, IsEmpty (Dom l)
  · rcases hEmp with ⟨l₀, hl₀⟩
    rw [evalFullTNK_eq_zero_of_isEmpty_dom _ T₀ (thetaMArmInc_active 5 l₀) hl₀,
        evalFullTNK_eq_zero_of_isEmpty_dom _ T₁ (thetaMArmInc_active 5 l₀) hl₀]
  push Not at hEmp
  -- Express both full targets as sums over base-arm input tuples `xBase : ∀ i : Fin 4, Dom (i, false)`.
  let partTarget (T : ∀ e : Fin 7, HNTensorK K Dom (thetaMArmInc 5 e))
      (xBase : ∀ i : Fin 4, Dom (i.castSucc, false)) : K :=
    ∑ y4 : Dom (4, true),
      (∑ yBase : (∀ i : Fin 4, Dom (i.castSucc, true)),
        thetaSnk T (snoc5 yBase y4) * ∏ i : Fin 4, thetaArm T i.castSucc (xBase i) (yBase i)) *
      (∑ x4 : Dom (4, false), thetaSrc T (snoc5 xBase x4) * thetaArm T 4 x4 y4)
  have hFullEq : ∀ (T : ∀ e : Fin 7, HNTensorK K Dom (thetaMArmInc 5 e)),
      evalFullTNK (thetaMArmInc 5) T ∅ emptyLegAssign =
        ∑ xBase : (∀ i : Fin 4, Dom (i.castSucc, false)), partTarget T xBase := by
    intro T
    rw [evalFullTNK_thetaMArm]
    rw [← Equiv.sum_comp (snoc5Equiv (α := fun i => Dom (i, false))), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro xBase _
    dsimp only [partTarget]
    simp_rw [← Equiv.sum_comp (snoc5Equiv (α := fun i => Dom (i, true))), Fintype.sum_prod_type]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    conv_rhs => arg 2; ext yBase; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x4 _
    apply Finset.sum_congr rfl; intro yBase _
    apply Finset.sum_congr rfl; intro y4 _
    rw [prod_univ_five_snoc]
    simp only [snoc5Equiv, Equiv.coe_fn_mk, snoc5_castSucc, snoc5_four]
    ring
  rw [hFullEq T₀, hFullEq T₁]
  apply Finset.sum_congr rfl; intro xBase _
  -- Fix `xBase` and run the 3-coordinate subspace argument on `Dom (4, true)`!
  let v₀ : Dom (4, false) → K := fun x4 => thetaSrc T₀ (snoc5 xBase x4)
  let v₁ : Dom (4, false) → K := fun x4 => thetaSrc T₁ (snoc5 xBase x4)
  let w : Dom (4, true) → K := fun y4 => ∑ x4 : Dom (4, false), v₀ x4 * thetaArm T₀ 4 x4 y4
  have hw₁ : ∀ y4 : Dom (4, true),
      w y4 = ∑ x4 : Dom (4, false), v₁ x4 * thetaArm T₁ 4 x4 y4 := by
    intro y4
    have hSrc := congrFun (hPrem (sourceScope {4}) (Finset.mem_insert_self _ _))
      (sourceBdryOf {4} (snoc5 xBase (hEmp (4, false)).some)
        (snoc5 (fun i => (hEmp (i.castSucc, true)).some) y4))
    rw [evalSubTNK_sourceScope_sourceBdryOf, evalSubTNK_sourceScope_sourceBdryOf] at hSrc
    let e4 : Dom (4, false) ≃ (∀ i : ↥({4} : Finset (Fin 5)), Dom (i.1, false)) :=
      { toFun := fun a i => (Finset.mem_singleton.mp i.2).symm ▸ a
        invFun := fun f => f ⟨4, Finset.mem_singleton_self 4⟩
        left_inv := fun _ => rfl
        right_inv := fun f => funext fun ⟨j, hj⟩ => by
          have hj4 : j = 4 := Finset.mem_singleton.mp hj
          subst hj4; rfl }
    rw [← Equiv.sum_comp e4, ← Equiv.sum_comp e4] at hSrc
    have hSimpl : ∀ (T : ∀ e : Fin 7, HNTensorK K Dom (thetaMArmInc 5 e)) (x4 : Dom (4, false)),
        thetaSrc T (fun i => if h : i ∈ ({4} : Finset (Fin 5)) then e4 x4 ⟨i, h⟩
          else snoc5 (α := fun k => Dom (k, false)) xBase (hEmp (4, false)).some i) *
        (∏ i : ↥({4} : Finset (Fin 5)),
          thetaArm T i.1 (e4 x4 i)
            (snoc5 (α := fun j => Dom (j, true)) (fun j => (hEmp (j.castSucc, true)).some) y4 i.1)) =
        thetaSrc T (snoc5 xBase x4) * thetaArm T 4 x4 y4 := by
      intro T x4
      congr 1
      · apply congrArg (thetaSrc T); funext i
        by_cases h4 : i = 4
        · subst h4; simp [e4, snoc5_four]
        · have hi4 : i.val < 4 := by omega
          have hnm : i ∉ ({4} : Finset (Fin 5)) := by simpa using h4
          simp only [hnm, ↓reduceDIte, snoc5, hi4]
      · rw [Fintype.prod_unique (ι := ↥({4} : Finset (Fin 5)))]
        have hDef : (default : ↥({4} : Finset (Fin 5))) = ⟨4, Finset.mem_singleton_self 4⟩ :=
          Subtype.ext (Finset.mem_singleton.mp (default : ↥({4} : Finset (Fin 5))).2)
        rw [hDef]; simp [e4, snoc5_four]
    simp_rw [hSimpl] at hSrc
    exact hSrc
  let r : Dom (4, true) → K := fun y4 => ∑ x4 : Dom (4, false), v₁ x4 * thetaArm T₀ 4 x4 y4
  let l : Dom (4, true) → K := fun y4 => ∑ x4 : Dom (4, false), v₀ x4 * thetaArm T₁ 4 x4 y4
  let u₀ : ∀ i : Fin 4, Dom (i.castSucc, true) → K := fun i y => thetaArm T₀ i.castSucc (xBase i) y
  let u₁ : ∀ i : Fin 4, Dom (i.castSucc, true) → K := fun i y => thetaArm T₁ i.castSucc (xBase i) y
  let cov0 (P : Finset (Fin 4)) : Dom (4, true) → K := fun y4 =>
    ∑ yBase : (∀ i : Fin 4, Dom (i.castSucc, true)),
      thetaSnk T₀ (snoc5 yBase y4) * ∏ i : Fin 4, if i ∈ P then u₁ i (yBase i) else u₀ i (yBase i)
  let cov1 (Q : Finset (Fin 4)) : Dom (4, true) → K := fun y4 =>
    ∑ yBase : (∀ i : Fin 4, Dom (i.castSucc, true)),
      thetaSnk T₁ (snoc5 yBase y4) * ∏ i : Fin 4, if i ∈ Q then u₀ i (yBase i) else u₁ i (yBase i)
  let Φ : (Dom (4, true) → K) →ₗ[K] (Fin 3 → K) :=
    { toFun := fun y => ![∑ y4, y y4 * r y4, ∑ y4, y y4 * w y4, ∑ y4, y y4 * l y4]
      map_add' := fun a b => by
        funext j; fin_cases j <;> simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        funext j; fin_cases j <;> simp [mul_assoc, ← Finset.mul_sum] }
  let H : Submodule K (Fin 3 → K) := LinearMap.range Φ
  have hHDim : Module.finrank K H ≤ 2 := by
    have h1 := LinearMap.finrank_range_le Φ
    rw [Module.finrank_fintype_fun_eq_card] at h1
    exact h1.trans hDim4
  -- Helper: from a sink mask `(B, f)` with `M = (univ \ B).image castSucc ∪ (if f then {4} else ∅)`
  -- and any disjoint partition `P ∪ Q = B`:
  -- (i) if `f = false`, `cov0 P = cov1 Q`;
  -- (ii) if `f = true`, `∀ x4, ∑ y4, cov0 P y4 * A_4^0 x4 y4 = ∑ y4, cov1 Q y4 * A_4^1 x4 y4`.
  let maskOf (B : Finset (Fin 4)) (f : Bool) : Finset (Fin 5) :=
    (Finset.univ \ B).image Fin.castSucc ∪ (if f then {4} else ∅)
  have hMask_castSucc : ∀ (B : Finset (Fin 4)) (f : Bool) (i : Fin 4),
      i.castSucc ∈ maskOf B f ↔ i ∉ B := by
    intro B f i
    simp only [maskOf, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ,
      true_and]
    constructor
    · rintro (⟨j, hj, hji⟩ | hf)
      · exact Fin.castSucc_injective 4 hji ▸ hj
      · cases f
        · simp at hf
        · simp only [↓reduceIte, Finset.mem_singleton] at hf
          have hv : i.val = 4 := congrArg Fin.val hf; omega
    · intro hi; exact Or.inl ⟨i, hi, rfl⟩
  have hMask_four : ∀ (B : Finset (Fin 4)) (f : Bool), (4 : Fin 5) ∈ maskOf B f ↔ f = true := by
    intro B f
    simp only [maskOf, Finset.mem_union, Finset.mem_image]
    cases f
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty, or_false, iff_false]
      rintro ⟨j, _, hj⟩
      have hv : j.val = 4 := congrArg Fin.val hj; omega
    · simp
  -- Core contraction identity for any sink mask `(B, false)`.
  have hEdge0 : ∀ (B P Q : Finset (Fin 4)),
      maskOf B false ∈ theta5JumpSinks →
      (∀ i : Fin 4, i ∈ B → (i ∈ P ↔ i ∉ Q)) →
      P ⊆ B → Q ⊆ B →
      Φ (cov0 P) = Φ (cov1 Q) := by
    intro B P Q hM hPart hPB hQB
    apply congrArg Φ; funext y4
    let M := maskOf B false
    have hMPrem : sinkScope M ∈ theta5JumpPrem :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem sinkScope hM)
    -- Contract the sink premise against `u₁` on `P` and `u₀` on `Q` (all open base legs `B`)!
    have hSumEq :
        (∑ yOpen : (∀ i : ↥B, Dom (i.1.castSucc, true)),
          evalSubTNK (thetaMArmInc 5) T₀ (sinkScope M)
            (boundaryLegs (thetaMArmInc 5) (sinkScope M))
            (sinkBdryOf M (snoc5 xBase (hEmp (4, false)).some)
              (snoc5 (fun i => if h : i ∈ B then yOpen ⟨i, h⟩ else (hEmp (i.castSucc, true)).some) y4)) *
          ∏ i : ↥B, if i.1 ∈ P then u₁ i.1 (yOpen i) else u₀ i.1 (yOpen i)) =
        (∑ yOpen : (∀ i : ↥B, Dom (i.1.castSucc, true)),
          evalSubTNK (thetaMArmInc 5) T₁ (sinkScope M)
            (boundaryLegs (thetaMArmInc 5) (sinkScope M))
            (sinkBdryOf M (snoc5 xBase (hEmp (4, false)).some)
              (snoc5 (fun i => if h : i ∈ B then yOpen ⟨i, h⟩ else (hEmp (i.castSucc, true)).some) y4)) *
          ∏ i : ↥B, if i.1 ∈ P then u₁ i.1 (yOpen i) else u₀ i.1 (yOpen i)) := by
      apply Finset.sum_congr rfl; intro yOpen _
      rw [hPrem (sinkScope M) hMPrem]
    -- Show each side equals `cov0 P y4` / `cov1 Q y4` by combining `yOpen` (on `B`) and `w` (on `M = B^c`).
    let eSplit : ((∀ i : ↥B, Dom (i.1.castSucc, true)) × (∀ i : ↥M, Dom (i.1, true))) ≃
        (∀ i : Fin 4, Dom (i.castSucc, true)) :=
      { toFun := fun ⟨yOpen, wM⟩ i =>
          if h : i ∈ B then yOpen ⟨i, h⟩
          else wM ⟨i.castSucc, (hMask_castSucc B false i).mpr h⟩
        invFun := fun yBase =>
          (fun i => yBase i.1,
           fun j =>
             have hj4 : j.1.val < 4 := by
               by_contra hge
               have h4 : j.1 = 4 := Fin.ext (by omega)
               have := (hMask_four B false).mp (h4 ▸ j.2)
               cases this
             have hEq : ((⟨j.1.val, hj4⟩ : Fin 4).castSucc, true) = (j.1, true) :=
               Prod.ext (Fin.ext rfl) rfl
             hEq ▸ yBase ⟨j.1.val, hj4⟩)
        left_inv := fun ⟨yOpen, wM⟩ => by
          apply Prod.ext
          · funext ⟨i, hi⟩; simp [hi]
          · funext ⟨j, hj⟩
            have hj4 : j.val < 4 := by
              by_contra hge
              have h4 : j = 4 := Fin.ext (by omega)
              have := (hMask_four B false).mp (h4 ▸ hj)
              cases this
            have hjNotB : (⟨j.val, hj4⟩ : Fin 4) ∉ B :=
              (hMask_castSucc B false ⟨j.val, hj4⟩).mp (by convert hj; exact Fin.ext rfl)
            have hEqJ : (⟨j.val, hj4⟩ : Fin 4).castSucc = j := Fin.ext rfl
            simp only [hjNotB, ↓reduceDIte]
            cases hEqJ; rfl
        right_inv := fun yBase => by
          funext i
          by_cases hi : i ∈ B
          · simp [hi]
          · simp [hi] }
    have hEvalSide : ∀ (b : Bool),
        (∑ yOpen : (∀ i : ↥B, Dom (i.1.castSucc, true)),
          evalSubTNK (thetaMArmInc 5) (if b then T₁ else T₀) (sinkScope M)
            (boundaryLegs (thetaMArmInc 5) (sinkScope M))
            (sinkBdryOf M (snoc5 xBase (hEmp (4, false)).some)
              (snoc5 (fun i => if h : i ∈ B then yOpen ⟨i, h⟩ else (hEmp (i.castSucc, true)).some) y4)) *
          ∏ i : ↥B, if i.1 ∈ P then u₁ i.1 (yOpen i) else u₀ i.1 (yOpen i)) =
        (if b then cov1 Q y4 else cov0 P y4) := by
      intro b
      simp_rw [evalSubTNK_sinkScope_sinkBdryOf, Finset.sum_mul]
      rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eSplit.symm]
      cases b
      · -- world 0 (`cov0 P y4`)
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply Finset.sum_congr rfl; intro yBase _
        have hSnk : (fun i : Fin 5 =>
            if h : i ∈ M then (eSplit.symm yBase).2 ⟨i, h⟩
            else snoc5 (α := fun k => Dom (k, true))
              (fun j => if h : j ∈ B then (eSplit.symm yBase).1 ⟨j, h⟩
                else (hEmp (j.castSucc, true)).some) y4 i) = snoc5 yBase y4 := by
          funext i
          by_cases h4 : i = 4
          · subst h4
            have hN4 : (4 : Fin 5) ∉ M := by rw [hMask_four]; decide
            simp [hN4, snoc5_four]
          · have hi4 : i.val < 4 := by omega
            have hiEq : (⟨i.val, hi4⟩ : Fin 4).castSucc = i := Fin.ext rfl
            by_cases hjB : (⟨i.val, hi4⟩ : Fin 4) ∈ B
            · have hNM : i ∉ M := by rw [← hiEq, hMask_castSucc]; exact not_not.mpr hjB
              simp only [hNM, ↓reduceDIte, snoc5, hi4, hjB, eSplit, Equiv.coe_fn_symm_mk]
            · have hInM : i ∈ M := by rw [← hiEq]; exact (hMask_castSucc B false _).mpr hjB
              simp only [hInM, ↓reduceDIte, snoc5, hi4, eSplit, Equiv.coe_fn_symm_mk]
        rw [hSnk, mul_assoc]
        congr 1
        -- Combine product over `M` (which is `B^c`) and product over `B` into product over `Fin 4`!
        let eM : ↥(Finset.univ \ B) ≃ ↥M :=
          { toFun := fun i => ⟨i.1.castSucc, (hMask_castSucc B false i.1).mpr (Finset.mem_sdiff.mp i.2).2⟩
            invFun := fun j =>
              have hj4 : j.1.val < 4 := by
                by_contra hge
                have h4 : j.1 = 4 := Fin.ext (by omega)
                exact absurd ((hMask_four B false).mp (h4 ▸ j.2)) (by decide)
              ⟨⟨j.1.val, hj4⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                (hMask_castSucc B false ⟨j.1.val, hj4⟩).mp (by convert j.2; exact Fin.ext rfl)⟩⟩
            left_inv := fun ⟨i, _⟩ => Subtype.ext (Fin.ext rfl)
            right_inv := fun ⟨j, _⟩ => Subtype.ext (Fin.ext rfl) }
        rw [← Equiv.prod_comp eM]
        -- Use `Finset.prod_sdiff` to recombine `Finset.univ \ B` and `B`!
        calc (∏ i : ↥(Finset.univ \ B),
                thetaArm T₀ (eM i).1 (snoc5 (α := fun k => Dom (k, false)) xBase (hEmp (4, false)).some (eM i).1)
                  ((eSplit.symm yBase).2 (eM i))) *
              (∏ i : ↥B, if i.1 ∈ P then u₁ i.1 ((eSplit.symm yBase).1 i)
                else u₀ i.1 ((eSplit.symm yBase).1 i))
            = (∏ i ∈ Finset.univ \ B, if i ∈ P then u₁ i (yBase i) else u₀ i (yBase i)) *
              (∏ i ∈ B, if i ∈ P then u₁ i (yBase i) else u₀ i (yBase i)) := by
                congr 1
                · rw [← Finset.prod_coe_sort (Finset.univ \ B)]
                  apply Finset.prod_congr rfl; intro i _
                  have hiNP : i.1 ∉ P := fun h => (Finset.mem_sdiff.mp i.2).2 (hPB h)
                  simp [eM, eSplit, snoc5_castSucc, hiNP, u₀]
                · rw [← Finset.prod_coe_sort B]
                  apply Finset.prod_congr rfl; intro i _; simp [eSplit]
          _ = ∏ i : Fin 4, if i ∈ P then u₁ i (yBase i) else u₀ i (yBase i) :=
                Finset.prod_sdiff (Finset.subset_univ B)
      · -- world 1 (`cov1 Q y4`)
        simp only [↓reduceIte]
        apply Finset.sum_congr rfl; intro yBase _
        have hSnk : (fun i : Fin 5 =>
            if h : i ∈ M then (eSplit.symm yBase).2 ⟨i, h⟩
            else snoc5 (α := fun k => Dom (k, true))
              (fun j => if h : j ∈ B then (eSplit.symm yBase).1 ⟨j, h⟩
                else (hEmp (j.castSucc, true)).some) y4 i) = snoc5 yBase y4 := by
          funext i
          by_cases h4 : i = 4
          · subst h4
            have hN4 : (4 : Fin 5) ∉ M := by rw [hMask_four]; decide
            simp [hN4, snoc5_four]
          · have hi4 : i.val < 4 := by omega
            have hiEq : (⟨i.val, hi4⟩ : Fin 4).castSucc = i := Fin.ext rfl
            by_cases hjB : (⟨i.val, hi4⟩ : Fin 4) ∈ B
            · have hNM : i ∉ M := by rw [← hiEq, hMask_castSucc]; exact not_not.mpr hjB
              simp only [hNM, ↓reduceDIte, snoc5, hi4, hjB, eSplit, Equiv.coe_fn_symm_mk]
            · have hInM : i ∈ M := by rw [← hiEq]; exact (hMask_castSucc B false _).mpr hjB
              simp only [hInM, ↓reduceDIte, snoc5, hi4, eSplit, Equiv.coe_fn_symm_mk]
        rw [hSnk, mul_assoc]
        congr 1
        let eM : ↥(Finset.univ \ B) ≃ ↥M :=
          { toFun := fun i => ⟨i.1.castSucc, (hMask_castSucc B false i.1).mpr (Finset.mem_sdiff.mp i.2).2⟩
            invFun := fun j =>
              have hj4 : j.1.val < 4 := by
                by_contra hge
                have h4 : j.1 = 4 := Fin.ext (by omega)
                exact absurd ((hMask_four B false).mp (h4 ▸ j.2)) (by decide)
              ⟨⟨j.1.val, hj4⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                (hMask_castSucc B false ⟨j.1.val, hj4⟩).mp (by convert j.2; exact Fin.ext rfl)⟩⟩
            left_inv := fun ⟨i, _⟩ => Subtype.ext (Fin.ext rfl)
            right_inv := fun ⟨j, _⟩ => Subtype.ext (Fin.ext rfl) }
        rw [← Equiv.prod_comp eM]
        calc (∏ i : ↥(Finset.univ \ B),
                thetaArm T₁ (eM i).1 (snoc5 (α := fun k => Dom (k, false)) xBase (hEmp (4, false)).some (eM i).1)
                  ((eSplit.symm yBase).2 (eM i))) *
              (∏ i : ↥B, if i.1 ∈ P then u₁ i.1 ((eSplit.symm yBase).1 i)
                else u₀ i.1 ((eSplit.symm yBase).1 i))
            = (∏ i ∈ Finset.univ \ B, if i ∈ Q then u₀ i (yBase i) else u₁ i (yBase i)) *
              (∏ i ∈ B, if i ∈ Q then u₀ i (yBase i) else u₁ i (yBase i)) := by
                congr 1
                · rw [← Finset.prod_coe_sort (Finset.univ \ B)]
                  apply Finset.prod_congr rfl; intro i _
                  have hiNQ : i.1 ∉ Q := fun h => (Finset.mem_sdiff.mp i.2).2 (hQB h)
                  simp [eM, eSplit, snoc5_castSucc, hiNQ, u₁]
                · rw [← Finset.prod_coe_sort B]
                  apply Finset.prod_congr rfl; intro i _
                  have hPQ := hPart i.1 i.2
                  by_cases hiQ : i.1 ∈ Q
                  · have hiNP : i.1 ∉ P := fun h => (hPQ.mp h) hiQ
                    simp [eSplit, hiQ, hiNP]
                  · have hiP : i.1 ∈ P := hPQ.mpr hiQ
                    simp [eSplit, hiQ, hiP]
          _ = ∏ i : Fin 4, if i ∈ Q then u₀ i (yBase i) else u₁ i (yBase i) :=
                Finset.prod_sdiff (Finset.subset_univ B)
    have h0 := hEvalSide false
    have h1 := hEvalSide true
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    simp only [↓reduceIte] at h1
    rw [← h0, ← h1]; exact hSumEq
  -- Core contraction identity for any flagged sink mask `(B, true)`.
  have hEdge1 : ∀ (B P Q : Finset (Fin 4)),
      maskOf B true ∈ theta5JumpSinks →
      (∀ i : Fin 4, i ∈ B → (i ∈ P ↔ i ∉ Q)) →
      P ⊆ B → Q ⊆ B →
      Φ (cov0 P) 0 = Φ (cov1 Q) 1 ∧ Φ (cov0 P) 1 = Φ (cov1 Q) 2 := by
    intro B P Q hM hPart hPB hQB
    let M := maskOf B true
    have hMPrem : sinkScope M ∈ theta5JumpPrem :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem sinkScope hM)
    have hCovEq : ∀ x4 : Dom (4, false),
        (∑ y4 : Dom (4, true), cov0 P y4 * thetaArm T₀ 4 x4 y4) =
        (∑ y4 : Dom (4, true), cov1 Q y4 * thetaArm T₁ 4 x4 y4) := by
      intro x4
      have hSumEq :
          (∑ yOpen : (∀ i : ↥B, Dom (i.1.castSucc, true)),
            evalSubTNK (thetaMArmInc 5) T₀ (sinkScope M)
              (boundaryLegs (thetaMArmInc 5) (sinkScope M))
              (sinkBdryOf M (snoc5 xBase x4)
                (snoc5 (fun i => if h : i ∈ B then yOpen ⟨i, h⟩ else (hEmp (i.castSucc, true)).some)
                  (hEmp (4, true)).some)) *
            ∏ i : ↥B, if i.1 ∈ P then u₁ i.1 (yOpen i) else u₀ i.1 (yOpen i)) =
          (∑ yOpen : (∀ i : ↥B, Dom (i.1.castSucc, true)),
            evalSubTNK (thetaMArmInc 5) T₁ (sinkScope M)
              (boundaryLegs (thetaMArmInc 5) (sinkScope M))
              (sinkBdryOf M (snoc5 xBase x4)
                (snoc5 (fun i => if h : i ∈ B then yOpen ⟨i, h⟩ else (hEmp (i.castSucc, true)).some)
                  (hEmp (4, true)).some)) *
            ∏ i : ↥B, if i.1 ∈ P then u₁ i.1 (yOpen i) else u₀ i.1 (yOpen i)) := by
        apply Finset.sum_congr rfl; intro yOpen _
        rw [hPrem (sinkScope M) hMPrem]
      let eSplit : ((∀ i : ↥B, Dom (i.1.castSucc, true)) × (∀ i : ↥M, Dom (i.1, true))) ≃
          ((∀ i : Fin 4, Dom (i.castSucc, true)) × Dom (4, true)) :=
        { toFun := fun ⟨yOpen, wM⟩ =>
            (fun i => if h : i ∈ B then yOpen ⟨i, h⟩
              else wM ⟨i.castSucc, (hMask_castSucc B true i).mpr h⟩,
             wM ⟨4, (hMask_four B true).mpr rfl⟩)
          invFun := fun ⟨yBase, y4⟩ =>
            (fun i => yBase i.1,
             fun j =>
               if hj4 : j.1.val < 4 then
                 have hEq : ((⟨j.1.val, hj4⟩ : Fin 4).castSucc, true) = (j.1, true) :=
                   Prod.ext (Fin.ext rfl) rfl
                 hEq ▸ yBase ⟨j.1.val, hj4⟩
               else
                 have h4 : ((4 : Fin 5), true) = (j.1, true) :=
                   Prod.ext (Fin.ext (show (4 : Fin 5).val = j.1.val by change 4 = j.1.val; omega)) rfl
                 h4 ▸ y4)
          left_inv := fun ⟨yOpen, wM⟩ => by
            apply Prod.ext
            · funext ⟨i, hi⟩; simp [hi]
            · funext ⟨j, hj⟩
              by_cases hj4 : j.val < 4
              · have hjNotB : (⟨j.val, hj4⟩ : Fin 4) ∉ B :=
                  (hMask_castSucc B true ⟨j.val, hj4⟩).mp (by convert hj; exact Fin.ext rfl)
                have hEqJ : (⟨j.val, hj4⟩ : Fin 4).castSucc = j := Fin.ext rfl
                simp only [hj4, ↓reduceDIte, hjNotB]
                cases hEqJ; rfl
              · have h4v : (4 : Fin 5).val = 4 := rfl
                have h4 : (4 : Fin 5) = j := Fin.ext (by omega)
                simp only [hj4, ↓reduceDIte]
                cases h4; rfl
          right_inv := fun ⟨yBase, y4⟩ => by
            apply Prod.ext
            · funext i
              by_cases hi : i ∈ B
              · simp [hi]
              · simp [hi, i.isLt]
            · simp }
      have hEvalSide : ∀ (b : Bool),
          (∑ yOpen : (∀ i : ↥B, Dom (i.1.castSucc, true)),
            evalSubTNK (thetaMArmInc 5) (if b then T₁ else T₀) (sinkScope M)
              (boundaryLegs (thetaMArmInc 5) (sinkScope M))
              (sinkBdryOf M (snoc5 xBase x4)
                (snoc5 (fun i => if h : i ∈ B then yOpen ⟨i, h⟩ else (hEmp (i.castSucc, true)).some)
                  (hEmp (4, true)).some)) *
            ∏ i : ↥B, if i.1 ∈ P then u₁ i.1 (yOpen i) else u₀ i.1 (yOpen i)) =
          (∑ y4 : Dom (4, true),
            (if b then cov1 Q y4 else cov0 P y4) * thetaArm (if b then T₁ else T₀) 4 x4 y4) := by
        intro b
        simp_rw [evalSubTNK_sinkScope_sinkBdryOf, Finset.sum_mul]
        rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type,
            Finset.sum_comm]
        let eM : (↥(Finset.univ \ B) ⊕ Unit) ≃ ↥M :=
          { toFun := fun s => match s with
              | Sum.inl i => ⟨i.1.castSucc, (hMask_castSucc B true i.1).mpr (Finset.mem_sdiff.mp i.2).2⟩
              | Sum.inr () => ⟨4, (hMask_four B true).mpr rfl⟩
            invFun := fun j =>
              if hj4 : j.1.val < 4 then
                Sum.inl ⟨⟨j.1.val, hj4⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                  (hMask_castSucc B true ⟨j.1.val, hj4⟩).mp (by convert j.2; exact Fin.ext rfl)⟩⟩
              else Sum.inr ()
            left_inv := fun s => by
              rcases s with ⟨i, hi⟩ | ⟨⟩
              · simp [i.isLt]
              · simp
            right_inv := fun ⟨j, hj⟩ => by
              by_cases hj4 : j.val < 4
              · simp only [hj4, ↓reduceDIte]; apply Subtype.ext; apply Fin.ext; rfl
              · simp only [hj4, ↓reduceDIte]; apply Subtype.ext; apply Fin.ext
                change 4 = j.val; omega }
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          apply Finset.sum_congr rfl; intro y4 _
          simp only [cov0, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro yBase _
          have hSnk : (fun i : Fin 5 =>
              if h : i ∈ M then (eSplit.symm (yBase, y4)).2 ⟨i, h⟩
              else snoc5 (α := fun k => Dom (k, true))
                (fun j => if h : j ∈ B then (eSplit.symm (yBase, y4)).1 ⟨j, h⟩
                  else (hEmp (j.castSucc, true)).some) (hEmp (4, true)).some i) = snoc5 yBase y4 := by
            funext i
            by_cases h4 : i = 4
            · subst h4
              have hIn4 : (4 : Fin 5) ∈ M := (hMask_four B true).mpr rfl
              simp [hIn4, snoc5_four, eSplit]
            · have hi4 : i.val < 4 := by omega
              have hiEq : (⟨i.val, hi4⟩ : Fin 4).castSucc = i := Fin.ext rfl
              by_cases hjB : (⟨i.val, hi4⟩ : Fin 4) ∈ B
              · have hNM : i ∉ M := by rw [← hiEq, hMask_castSucc]; exact not_not.mpr hjB
                simp only [hNM, ↓reduceDIte, snoc5, hi4, hjB, eSplit, Equiv.coe_fn_symm_mk]
              · have hInM : i ∈ M := by rw [← hiEq]; exact (hMask_castSucc B true _).mpr hjB
                simp only [hInM, ↓reduceDIte, snoc5, hi4, eSplit, Equiv.coe_fn_symm_mk]
          rw [hSnk, ← Equiv.prod_comp eM, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit)]
          have hA4 : thetaArm T₀ (eM (Sum.inr ())).1
              (snoc5 (α := fun k => Dom (k, false)) xBase x4 (eM (Sum.inr ())).1)
              ((eSplit.symm (yBase, y4)).2 (eM (Sum.inr ()))) = thetaArm T₀ 4 x4 y4 := by
            simp [eM, eSplit, snoc5_four]
          rw [hA4]
          have hBaseProd :
              (∏ i : ↥(Finset.univ \ B),
                thetaArm T₀ (eM (Sum.inl i)).1
                  (snoc5 (α := fun k => Dom (k, false)) xBase x4 (eM (Sum.inl i)).1)
                  ((eSplit.symm (yBase, y4)).2 (eM (Sum.inl i)))) *
              (∏ i : ↥B, if i.1 ∈ P then u₁ i.1 ((eSplit.symm (yBase, y4)).1 i)
                else u₀ i.1 ((eSplit.symm (yBase, y4)).1 i)) =
              ∏ i : Fin 4, if i ∈ P then u₁ i (yBase i) else u₀ i (yBase i) := by
            calc _ = (∏ i ∈ Finset.univ \ B, if i ∈ P then u₁ i (yBase i) else u₀ i (yBase i)) *
                     (∏ i ∈ B, if i ∈ P then u₁ i (yBase i) else u₀ i (yBase i)) := by
                      congr 1
                      · rw [← Finset.prod_coe_sort (Finset.univ \ B)]
                        apply Finset.prod_congr rfl; intro i _
                        have hiNP : i.1 ∉ P := fun h => (Finset.mem_sdiff.mp i.2).2 (hPB h)
                        simp [eM, eSplit, snoc5_castSucc, hiNP, u₀, i.1.isLt]
                      · rw [← Finset.prod_coe_sort B]
                        apply Finset.prod_congr rfl; intro i _; simp [eSplit]
              _ = ∏ i : Fin 4, if i ∈ P then u₁ i (yBase i) else u₀ i (yBase i) :=
                    Finset.prod_sdiff (Finset.subset_univ B)
          rw [← hBaseProd]; ring
        · simp only [↓reduceIte]
          apply Finset.sum_congr rfl; intro y4 _
          simp only [cov1, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro yBase _
          have hSnk : (fun i : Fin 5 =>
              if h : i ∈ M then (eSplit.symm (yBase, y4)).2 ⟨i, h⟩
              else snoc5 (α := fun k => Dom (k, true))
                (fun j => if h : j ∈ B then (eSplit.symm (yBase, y4)).1 ⟨j, h⟩
                  else (hEmp (j.castSucc, true)).some) (hEmp (4, true)).some i) = snoc5 yBase y4 := by
            funext i
            by_cases h4 : i = 4
            · subst h4
              have hIn4 : (4 : Fin 5) ∈ M := (hMask_four B true).mpr rfl
              simp [hIn4, snoc5_four, eSplit]
            · have hi4 : i.val < 4 := by omega
              have hiEq : (⟨i.val, hi4⟩ : Fin 4).castSucc = i := Fin.ext rfl
              by_cases hjB : (⟨i.val, hi4⟩ : Fin 4) ∈ B
              · have hNM : i ∉ M := by rw [← hiEq, hMask_castSucc]; exact not_not.mpr hjB
                simp only [hNM, ↓reduceDIte, snoc5, hi4, hjB, eSplit, Equiv.coe_fn_symm_mk]
              · have hInM : i ∈ M := by rw [← hiEq]; exact (hMask_castSucc B true _).mpr hjB
                simp only [hInM, ↓reduceDIte, snoc5, hi4, eSplit, Equiv.coe_fn_symm_mk]
          rw [hSnk, ← Equiv.prod_comp eM, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit)]
          have hA4 : thetaArm T₁ (eM (Sum.inr ())).1
              (snoc5 (α := fun k => Dom (k, false)) xBase x4 (eM (Sum.inr ())).1)
              ((eSplit.symm (yBase, y4)).2 (eM (Sum.inr ()))) = thetaArm T₁ 4 x4 y4 := by
            simp [eM, eSplit, snoc5_four]
          rw [hA4]
          have hBaseProd :
              (∏ i : ↥(Finset.univ \ B),
                thetaArm T₁ (eM (Sum.inl i)).1
                  (snoc5 (α := fun k => Dom (k, false)) xBase x4 (eM (Sum.inl i)).1)
                  ((eSplit.symm (yBase, y4)).2 (eM (Sum.inl i)))) *
              (∏ i : ↥B, if i.1 ∈ P then u₁ i.1 ((eSplit.symm (yBase, y4)).1 i)
                else u₀ i.1 ((eSplit.symm (yBase, y4)).1 i)) =
              ∏ i : Fin 4, if i ∈ Q then u₀ i (yBase i) else u₁ i (yBase i) := by
            calc _ = (∏ i ∈ Finset.univ \ B, if i ∈ Q then u₀ i (yBase i) else u₁ i (yBase i)) *
                     (∏ i ∈ B, if i ∈ Q then u₀ i (yBase i) else u₁ i (yBase i)) := by
                      congr 1
                      · rw [← Finset.prod_coe_sort (Finset.univ \ B)]
                        apply Finset.prod_congr rfl; intro i _
                        have hiNQ : i.1 ∉ Q := fun h => (Finset.mem_sdiff.mp i.2).2 (hQB h)
                        simp [eM, eSplit, snoc5_castSucc, hiNQ, u₁, i.1.isLt]
                      · rw [← Finset.prod_coe_sort B]
                        apply Finset.prod_congr rfl; intro i _
                        have hPQ := hPart i.1 i.2
                        by_cases hiQ : i.1 ∈ Q
                        · have hiNP : i.1 ∉ P := fun h => (hPQ.mp h) hiQ
                          simp [eSplit, hiQ, hiNP]
                        · have hiP : i.1 ∈ P := hPQ.mpr hiQ
                          simp [eSplit, hiQ, hiP]
              _ = ∏ i : Fin 4, if i ∈ Q then u₀ i (yBase i) else u₁ i (yBase i) :=
                    Finset.prod_sdiff (Finset.subset_univ B)
          rw [← hBaseProd]; ring
      have h0 := hEvalSide false
      have h1 := hEvalSide true
      simp only [Bool.false_eq_true, ↓reduceIte] at h0
      simp only [↓reduceIte] at h1
      rw [← h0, ← h1]; exact hSumEq
    -- Test `hCovEq` against `v₁` (gives `0 = 1`) and `v₀` (gives `1 = 2`)!
    constructor
    · change (∑ y4, cov0 P y4 * r y4) = ∑ y4, cov1 Q y4 * w y4
      simp_rw [r, hw₁, Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x4 _
      have h := congrArg (fun z => v₁ x4 * z) (hCovEq x4)
      simp only [Finset.mul_sum] at h
      convert h using 1 <;> (apply Finset.sum_congr rfl; intro y4 _; ring)
    · change (∑ y4, cov0 P y4 * w y4) = ∑ y4, cov1 Q y4 * l y4
      simp_rw [w, l, Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x4 _
      have h := congrArg (fun z => v₀ x4 * z) (hCovEq x4)
      simp only [Finset.mul_sum] at h
      convert h using 1 <;> (apply Finset.sum_congr rfl; intro y4 _; ring)
  -- Apply the 6 sink masks along the explicit 5-step path!
  have hE0_L : Φ (cov0 ∅) = Φ (cov1 {3}) :=
    hEdge0 {3} ∅ {3} (by decide) (by decide) (by decide) (by decide)
  have hE1_L : Φ (cov0 ∅) 0 = Φ (cov1 {3}) 1 ∧ Φ (cov0 ∅) 1 = Φ (cov1 {3}) 2 :=
    hEdge1 {3} ∅ {3} (by decide) (by decide) (by decide) (by decide)
  have hE0_R : Φ (cov0 {3}) = Φ (cov1 ∅) :=
    hEdge0 {3} {3} ∅ (by decide) (by decide) (by decide) (by decide)
  have hE1_R : Φ (cov0 {3}) 0 = Φ (cov1 ∅) 1 ∧ Φ (cov0 {3}) 1 = Φ (cov1 ∅) 2 :=
    hEdge1 {3} {3} ∅ (by decide) (by decide) (by decide) (by decide)
  have hStep1 : Φ (cov0 ∅) 0 = Φ (cov1 {0, 1}) 1 ∧ Φ (cov0 ∅) 1 = Φ (cov1 {0, 1}) 2 :=
    hEdge1 {0, 1} ∅ {0, 1} (by decide) (by decide) (by decide) (by decide)
  have hStep2 : Φ (cov0 {2}) = Φ (cov1 {0, 1}) :=
    hEdge0 {0, 1, 2} {2} {0, 1} (by decide) (by decide) (by decide) (by decide)
  have hStep3 : Φ (cov0 {2}) 0 = Φ (cov1 {0}) 1 ∧ Φ (cov0 {2}) 1 = Φ (cov1 {0}) 2 :=
    hEdge1 {0, 2} {2} {0} (by decide) (by decide) (by decide) (by decide)
  have hStep4 : Φ (cov0 {1, 2}) = Φ (cov1 {0}) :=
    hEdge0 {0, 1, 2} {1, 2} {0} (by decide) (by decide) (by decide) (by decide)
  have hStep5 : Φ (cov0 {1, 2}) 0 = Φ (cov1 ∅) 1 ∧ Φ (cov0 {1, 2}) 1 = Φ (cov1 ∅) 2 :=
    hEdge1 {1, 2} {1, 2} ∅ (by decide) (by decide) (by decide) (by decide)
  -- Deduce `Φ (cov0 ∅) 1 = Φ (cov1 ∅) 1` via `shift_chain_three_eq_of_finrank_le_two`!
  let s := Φ (cov0 ∅) 1
  let t := Φ (cov1 ∅) 1
  have hConst0 : Φ (cov0 ∅) 0 = s ∧ Φ (cov0 ∅) 1 = s ∧ Φ (cov0 ∅) 2 = s := by
    rw [← hE0_L] at hE1_L
    exact ⟨hE1_L.1, rfl, hE1_L.2.symm⟩
  have hConst1 : Φ (cov1 ∅) 0 = t ∧ Φ (cov1 ∅) 1 = t ∧ Φ (cov1 ∅) 2 = t := by
    rw [hE0_R] at hE1_R
    exact ⟨hE1_R.1, rfl, hE1_R.2.symm⟩
  have hst : s = t := shift_chain_three_eq_of_finrank_le_two H hHDim
    (Φ (cov0 ∅)) (Φ (cov0 {2})) (Φ (cov0 {1, 2})) (Φ (cov1 ∅))
    ⟨cov0 ∅, rfl⟩ ⟨cov0 {2}, rfl⟩ ⟨cov0 {1, 2}, rfl⟩ ⟨cov1 ∅, rfl⟩
    s t hConst0 hConst1
    (by rw [hStep2]; exact hStep1)
    (by rw [hStep4]; exact hStep3)
    hStep5
  -- Finally identify `partTarget T₀ xBase = s` and `partTarget T₁ xBase = t`.
  have hp0 : partTarget T₀ xBase = s := by
    dsimp only [partTarget, s, Φ, cov0, w, v₀, u₀, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Finset.notMem_empty, ↓reduceIte]
  have hp1 : partTarget T₁ xBase = t := by
    dsimp only [partTarget, t, Φ, cov1, u₁, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Finset.notMem_empty, ↓reduceIte]
    apply Finset.sum_congr rfl; intro y4 _
    rw [hw₁ y4]
  rw [hp0, hp1, hst]

/-- Corollary: `theta5JumpPrem` has NO separating twin of wire dimension `≤ 2` over ANY field `K`. -/
theorem theta5Jump_not_twinLE_two (K : Type) [Field K] :
    ¬ TwinLE K (thetaMArmInc 5) theta5JumpPrem 2 := by
  rintro ⟨Dom, _, _, hDim, T₀, T₁, hPrem, hSep⟩
  exact hSep (theta5Jump_dim_le_two K Dom (hDim (4, true)) T₀ T₁ hPrem)

/-- Boolean sink support for the explicit `d = 3` separating twin on `theta5JumpPrem`,
indexed by base 4-bit mask `m` and arm-4 position `j`. -/
private def theta5JumpSnkBoolMJ (world : Bool) (m j : ℕ) : Bool :=
  match world with
  | false =>
    (j == 0 && m == 0) ||
    (j == 1 && (m == 0 || m == 1 || m == 2 || m == 4)) ||
    (j == 2 && (m == 0 || m == 1 || m == 2 || m == 3 || m == 4 || m == 5 || m == 6))
  | true =>
    (j == 0 && (m == 7 || m == 8)) ||
    (j == 1 && (m == 7 || m == 8 || m == 9 || m == 10 || m == 12)) ||
    (j == 2 && (m == 7 || m == 8 || m == 9 || m == 10 || m == 11 || m == 12 || m == 13 || m == 14))

private def theta5JumpSnkBool (world : Bool) (y : ∀ i : Fin 5, Fin (if i = 4 then 3 else 2)) :
    Bool :=
  theta5JumpSnkBoolMJ world
    ((y 0).val + 2 * (y 1).val + 4 * (y 2).val + 8 * (y 3).val) (y 4).val

/-- **HEADLINE THEOREM 1B (`theta5Jump_twin_three`):**
Explicit `0/1` separating twin of wire dimension `≤ 3` on `theta5JumpPrem` over **ANY** field `K`
(in particular `ℚ`, `ℝ`, `ℂ`), with all 61 boundary cells matching and exact full targets `1 ≠ 0`! -/
theorem theta5Jump_twin_three (K : Type) [Field K] :
    TwinLE K (thetaMArmInc 5) theta5JumpPrem 3 := by
  let Dom : Fin 5 × Bool → Type := fun l =>
    Fin (if l.2 then (if l.1 = 4 then 3 else 2) else (if l.1 = 4 then 2 else 1))
  have hDim : ∀ l : Fin 5 × Bool, Fintype.card (Dom l) ≤ 3 := by
    intro ⟨i, b⟩; fin_cases i <;> cases b <;> simp [Dom]
  let src0 : (∀ i : Fin 5, Dom (i, false)) → K := fun x => if (x 4).val = 1 then 1 else 0
  let src1 : (∀ i : Fin 5, Dom (i, false)) → K := fun x => if (x 4).val = 0 then 1 else 0
  let snk0 : (∀ i : Fin 5, Dom (i, true)) → K := fun y => if theta5JumpSnkBool false y then 1 else 0
  let snk1 : (∀ i : Fin 5, Dom (i, true)) → K := fun y => if theta5JumpSnkBool true y then 1 else 0
  let arm0 : ∀ i : Fin 5, Dom (i, false) → Dom (i, true) → K := fun _ a b =>
    if b.val = a.val then 1 else 0
  let arm1 : ∀ i : Fin 5, Dom (i, false) → Dom (i, true) → K := fun _ a b =>
    if b.val = a.val + 1 then 1 else 0
  let T₀ := mkThetaTN src0 snk0 arm0
  let T₁ := mkThetaTN src1 snk1 arm1
  refine ⟨Dom, inferInstance, inferInstance, hDim, T₀, T₁, ?_, ?_⟩
  · intro A hA
    simp only [theta5JumpPrem, oneSourcePrem, Finset.mem_insert, Finset.mem_image] at hA
    rcases hA with rfl | ⟨M, hM, rfl⟩
    · -- Source scope `{4}`: 3 boundary cells.
      funext b
      rw [evalSubTNK_thetaMArm_sourceScope, evalSubTNK_thetaMArm_sourceScope]
      let e4 : Fin 2 ≃ (∀ i : ↥({4} : Finset (Fin 5)), Dom (i.1, false)) :=
        { toFun := fun a i => (Finset.mem_singleton.mp i.2).symm ▸ a
          invFun := fun f => f ⟨4, Finset.mem_singleton_self 4⟩
          left_inv := fun _ => rfl
          right_inv := fun f => funext fun ⟨j, hj⟩ => by
            have h4 : j = 4 := Finset.mem_singleton.mp hj; subst h4; rfl }
      rw [← Equiv.sum_comp e4, ← Equiv.sum_comp e4, Fin.sum_univ_two, Fin.sum_univ_two]
      have hSimp : ∀ (s : (∀ i : Fin 5, Dom (i, false)) → K)
          (ar : ∀ i : Fin 5, Dom (i, false) → Dom (i, true) → K) (k : Fin 2),
          thetaSrc (mkThetaTN s snk0 ar) (fun i =>
              if h : i ∈ ({4} : Finset (Fin 5)) then e4 k ⟨i, h⟩
              else b ⟨(i, false), (mem_boundaryLegs_sourceScope {4} (i, false)).mpr (by simp [h])⟩) *
            (∏ i : ↥({4} : Finset (Fin 5)), thetaArm (mkThetaTN s snk0 ar) i.1 (e4 k i)
              (b ⟨(i.1, true), (mem_boundaryLegs_sourceScope {4} (i.1, true)).mpr (by simp [i.2])⟩)) =
          s (fun i => if h : i ∈ ({4} : Finset (Fin 5)) then e4 k ⟨i, h⟩
              else b ⟨(i, false), (mem_boundaryLegs_sourceScope {4} (i, false)).mpr (by simp [h])⟩) *
            ar 4 k (b ⟨(4, true), (mem_boundaryLegs_sourceScope {4} (4, true)).mpr (by simp)⟩) := by
        intro s ar k
        rw [thetaSrc_mkThetaTN, Fintype.prod_unique (ι := ↥({4} : Finset (Fin 5)))]
        have hDef : (default : ↥({4} : Finset (Fin 5))) = ⟨4, Finset.mem_singleton_self 4⟩ :=
          Subtype.ext (Finset.mem_singleton.mp (default : ↥({4} : Finset (Fin 5))).2)
        rw [hDef, thetaArm_mkThetaTN]; rfl
      -- Same simplification for `T₁` with `snk1`:
      have hSimp1 : ∀ (k : Fin 2),
          thetaSrc T₁ (fun i =>
              if h : i ∈ ({4} : Finset (Fin 5)) then e4 k ⟨i, h⟩
              else b ⟨(i, false), (mem_boundaryLegs_sourceScope {4} (i, false)).mpr (by simp [h])⟩) *
            (∏ i : ↥({4} : Finset (Fin 5)), thetaArm T₁ i.1 (e4 k i)
              (b ⟨(i.1, true), (mem_boundaryLegs_sourceScope {4} (i.1, true)).mpr (by simp [i.2])⟩)) =
          src1 (fun i => if h : i ∈ ({4} : Finset (Fin 5)) then e4 k ⟨i, h⟩
              else b ⟨(i, false), (mem_boundaryLegs_sourceScope {4} (i, false)).mpr (by simp [h])⟩) *
            arm1 4 k (b ⟨(4, true), (mem_boundaryLegs_sourceScope {4} (4, true)).mpr (by simp)⟩) := by
        intro k
        rw [thetaSrc_mkThetaTN, Fintype.prod_unique (ι := ↥({4} : Finset (Fin 5)))]
        have hDef : (default : ↥({4} : Finset (Fin 5))) = ⟨4, Finset.mem_singleton_self 4⟩ :=
          Subtype.ext (Finset.mem_singleton.mp (default : ↥({4} : Finset (Fin 5))).2)
        rw [hDef, thetaArm_mkThetaTN]; rfl
      rw [hSimp src0 arm0 0, hSimp src0 arm0 1, hSimp1 0, hSimp1 1]
      dsimp only [src0, src1, arm0, arm1, e4]
      generalize b ⟨(4, true), (mem_boundaryLegs_sourceScope {4} (4, true)).mpr (by simp)⟩ = y4
      fin_cases y4 <;> simp
    · -- Sink scopes `M ∈ theta5JumpSinks`: each arm in `M` uniquely pins `w i`!
      funext b
      rw [evalSubTNK_thetaMArm_sinkScope, evalSubTNK_thetaMArm_sinkScope]
      let p0 : ∀ i : Fin 5, Dom (i, true) := fun i =>
        if h : i ∈ M then
          ⟨(b ⟨(i, false), (mem_boundaryLegs_sinkScope M (i, false)).mpr (by simp [h])⟩).val, by
            have hlt := (b ⟨(i, false), (mem_boundaryLegs_sinkScope M (i, false)).mpr (by simp [h])⟩).isLt
            fin_cases i <;> simp at hlt ⊢ <;> omega⟩
        else b ⟨(i, true), (mem_boundaryLegs_sinkScope M (i, true)).mpr (by simp [h])⟩
      let p1 : ∀ i : Fin 5, Dom (i, true) := fun i =>
        if h : i ∈ M then
          ⟨(b ⟨(i, false), (mem_boundaryLegs_sinkScope M (i, false)).mpr (by simp [h])⟩).val + 1, by
            have hlt := (b ⟨(i, false), (mem_boundaryLegs_sinkScope M (i, false)).mpr (by simp [h])⟩).isLt
            fin_cases i <;> simp at hlt ⊢ <;> omega⟩
        else b ⟨(i, true), (mem_boundaryLegs_sinkScope M (i, true)).mpr (by simp [h])⟩
      have hEval0 : (∑ w : (∀ i : ↥M, Dom (i.1, true)),
          thetaSnk T₀ (fun i => if h : i ∈ M then w ⟨i, h⟩
            else b ⟨(i, true), (mem_boundaryLegs_sinkScope M (i, true)).mpr (by simp [h])⟩) *
          ∏ i : ↥M, thetaArm T₀ i.1
            (b ⟨(i.1, false), (mem_boundaryLegs_sinkScope M (i.1, false)).mpr (by simp [i.2])⟩) (w i)) =
          snk0 p0 := by
        rw [Finset.sum_eq_single (fun i : ↥M => p0 i.1)]
        · have hEqP : (fun i : Fin 5 => if h : i ∈ M then p0 i
              else b ⟨(i, true), (mem_boundaryLegs_sinkScope M (i, true)).mpr (by simp [h])⟩) = p0 := by
            funext i; by_cases hi : i ∈ M <;> simp [hi, p0]
          rw [thetaSnk_mkThetaTN, hEqP]
          have hProd1 : (∏ i : ↥M, thetaArm T₀ i.1
              (b ⟨(i.1, false), (mem_boundaryLegs_sinkScope M (i.1, false)).mpr (by simp [i.2])⟩)
              (p0 i.1)) = 1 := by
            apply Finset.prod_eq_one; intro i _
            rw [thetaArm_mkThetaTN]; simp [arm0, p0, i.2]
          rw [hProd1, mul_one]
        · intro w _ hne
          have hEx : ∃ i : ↥M, w i ≠ p0 i.1 := by
            by_contra hall; push Not at hall; exact hne (funext hall)
          rcases hEx with ⟨i₀, hi₀⟩
          have hZero : thetaArm T₀ i₀.1
              (b ⟨(i₀.1, false), (mem_boundaryLegs_sinkScope M (i₀.1, false)).mpr (by simp [i₀.2])⟩)
              (w i₀) = 0 := by
            rw [thetaArm_mkThetaTN]; simp only [arm0, ite_eq_right_iff, one_ne_zero, imp_false]
            intro hVal; apply hi₀; apply Fin.ext
            simp only [p0, i₀.2, ↓reduceDIte]; exact hVal
          rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hZero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hEval1 : (∑ w : (∀ i : ↥M, Dom (i.1, true)),
          thetaSnk T₁ (fun i => if h : i ∈ M then w ⟨i, h⟩
            else b ⟨(i, true), (mem_boundaryLegs_sinkScope M (i, true)).mpr (by simp [h])⟩) *
          ∏ i : ↥M, thetaArm T₁ i.1
            (b ⟨(i.1, false), (mem_boundaryLegs_sinkScope M (i.1, false)).mpr (by simp [i.2])⟩) (w i)) =
          snk1 p1 := by
        rw [Finset.sum_eq_single (fun i : ↥M => p1 i.1)]
        · have hEqP : (fun i : Fin 5 => if h : i ∈ M then p1 i
              else b ⟨(i, true), (mem_boundaryLegs_sinkScope M (i, true)).mpr (by simp [h])⟩) = p1 := by
            funext i; by_cases hi : i ∈ M <;> simp [hi, p1]
          rw [thetaSnk_mkThetaTN, hEqP]
          have hProd1 : (∏ i : ↥M, thetaArm T₁ i.1
              (b ⟨(i.1, false), (mem_boundaryLegs_sinkScope M (i.1, false)).mpr (by simp [i.2])⟩)
              (p1 i.1)) = 1 := by
            apply Finset.prod_eq_one; intro i _
            rw [thetaArm_mkThetaTN]; simp [arm1, p1, i.2]
          rw [hProd1, mul_one]
        · intro w _ hne
          have hEx : ∃ i : ↥M, w i ≠ p1 i.1 := by
            by_contra hall; push Not at hall; exact hne (funext hall)
          rcases hEx with ⟨i₀, hi₀⟩
          have hZero : thetaArm T₁ i₀.1
              (b ⟨(i₀.1, false), (mem_boundaryLegs_sinkScope M (i₀.1, false)).mpr (by simp [i₀.2])⟩)
              (w i₀) = 0 := by
            rw [thetaArm_mkThetaTN]; simp only [arm1, ite_eq_right_iff, one_ne_zero, imp_false]
            intro hVal; apply hi₀; apply Fin.ext
            simp only [p1, i₀.2, ↓reduceDIte]; exact hVal
          rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hZero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hEval0, hEval1]
      dsimp only [snk0, snk1]
      have hBool : theta5JumpSnkBool false p0 = theta5JumpSnkBool true p1 := by
        have hRel : ∀ i : Fin 5, (p1 i).val = (p0 i).val + if i ∈ M then 1 else 0 := by
          intro i; by_cases hi : i ∈ M <;> simp [p0, p1, hi]
        have hLt : ∀ i : Fin 5, i ∈ M → (p0 i).val + 1 < if i = 4 then 3 else 2 := by
          intro i hi; have hlt := (p1 i).isLt; have hr := hRel i
          simp only [hi, ↓reduceIte] at hr; simp only [Dom, ↓reduceIte] at hlt; omega
        dsimp only [theta5JumpSnkBool]
        rw [hRel 0, hRel 1, hRel 2, hRel 3, hRel 4]
        have hCheck : ∀ M' ∈ theta5JumpSinks,
            ∀ (a b c e : Fin 2) (j : Fin 3),
              ((0 : Fin 5) ∈ M' → a.val = 0) →
              ((1 : Fin 5) ∈ M' → b.val = 0) →
              ((2 : Fin 5) ∈ M' → c.val = 0) →
              ((3 : Fin 5) ∈ M' → e.val = 0) →
              ((4 : Fin 5) ∈ M' → j.val < 2) →
              theta5JumpSnkBoolMJ false (a.val + 2 * b.val + 4 * c.val + 8 * e.val) j.val =
                theta5JumpSnkBoolMJ true
                  ((a.val + if (0 : Fin 5) ∈ M' then 1 else 0) +
                   2 * (b.val + if (1 : Fin 5) ∈ M' then 1 else 0) +
                   4 * (c.val + if (2 : Fin 5) ∈ M' then 1 else 0) +
                   8 * (e.val + if (3 : Fin 5) ∈ M' then 1 else 0))
                  (j.val + if (4 : Fin 5) ∈ M' then 1 else 0) := by
          decide
        exact hCheck M hM (p0 0) (p0 1) (p0 2) (p0 3) (p0 4)
          (fun h => by have := hLt 0 h; simp at this; omega)
          (fun h => by have := hLt 1 h; simp at this; omega)
          (fun h => by have := hLt 2 h; simp at this; omega)
          (fun h => by have := hLt 3 h; simp at this; omega)
          (fun h => by have := hLt 4 h; simp at this; omega)
      rw [hBool]
  · -- Full targets: world 0 gives `1`, world 1 gives `0`, and `1 ≠ 0`!
    intro hEq
    have hVal := congrFun hEq emptyLegAssign
    rw [evalFullTNK_thetaMArm, evalFullTNK_thetaMArm] at hVal
    let x0Star : ∀ i : Fin 5, Dom (i, false) := fun i =>
      if h : i = 4 then h ▸ (1 : Fin 2) else ⟨0, by simp [h]⟩
    let y0Star : ∀ i : Fin 5, Dom (i, true) := fun i =>
      if h : i = 4 then h ▸ (1 : Fin 3) else ⟨0, by simp [h]⟩
    have hT0 : (∑ x : (∀ i : Fin 5, Dom (i, false)), ∑ y : (∀ i : Fin 5, Dom (i, true)),
        thetaSrc T₀ x * thetaSnk T₀ y * ∏ i : Fin 5, thetaArm T₀ i (x i) (y i)) = 1 := by
      rw [Finset.sum_eq_single x0Star]
      · rw [Finset.sum_eq_single y0Star]
        · rw [thetaSrc_mkThetaTN, thetaSnk_mkThetaTN]
          have hS : src0 x0Star = 1 := by simp [src0, x0Star]
          have hK : snk0 y0Star = 1 := by
            have hb : theta5JumpSnkBool false y0Star = true := by decide
            simp [snk0, hb]
          have hA : (∏ i : Fin 5, thetaArm T₀ i (x0Star i) (y0Star i)) = 1 := by
            apply Finset.prod_eq_one; intro i _
            rw [thetaArm_mkThetaTN]; fin_cases i <;> simp [arm0, x0Star, y0Star]
          rw [hS, hK, hA, mul_one, mul_one]
        · intro y _ hne
          have hEx : ∃ i : Fin 5, (y i).val ≠ (x0Star i).val := by
            by_contra hall; push Not at hall
            apply hne; funext i; apply Fin.ext
            rw [hall i]; fin_cases i <;> simp [x0Star, y0Star]
          rcases hEx with ⟨i₀, hi₀⟩
          have hZ : thetaArm T₀ i₀ (x0Star i₀) (y i₀) = 0 := by
            rw [thetaArm_mkThetaTN]; simp [arm0, hi₀]
          rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hZ, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hne
        apply Finset.sum_eq_zero; intro y _
        have hx4 : (x 4).val ≠ 1 := by
          intro h1; apply hne; funext i
          by_cases h4 : i = 4
          · subst h4; apply Fin.ext; simpa [x0Star] using h1
          · apply Fin.ext; fin_cases i <;> simp_all [x0Star]
        rw [thetaSrc_mkThetaTN]; simp only [src0, hx4, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    let x1Star : ∀ i : Fin 5, Dom (i, false) := fun i => ⟨0, by fin_cases i <;> decide⟩
    let y1Star : ∀ i : Fin 5, Dom (i, true) := fun i => ⟨1, by fin_cases i <;> decide⟩
    have hT1 : (∑ x : (∀ i : Fin 5, Dom (i, false)), ∑ y : (∀ i : Fin 5, Dom (i, true)),
        thetaSrc T₁ x * thetaSnk T₁ y * ∏ i : Fin 5, thetaArm T₁ i (x i) (y i)) = 0 := by
      rw [Finset.sum_eq_single x1Star]
      · rw [Finset.sum_eq_single y1Star]
        · rw [thetaSrc_mkThetaTN, thetaSnk_mkThetaTN]
          have hK : snk1 y1Star = 0 := by
            have hb : theta5JumpSnkBool true y1Star = false := by decide
            simp [snk1, hb]
          rw [hK, mul_zero, zero_mul]
        · intro y _ hne
          have hEx : ∃ i : Fin 5, (y i).val ≠ (x1Star i).val + 1 := by
            by_contra hall; push Not at hall
            apply hne; funext i; apply Fin.ext
            exact hall i
          rcases hEx with ⟨i₀, hi₀⟩
          have hZ : thetaArm T₁ i₀ (x1Star i₀) (y i₀) = 0 := by
            rw [thetaArm_mkThetaTN]; simp [arm1, hi₀]
          rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hZ, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hne
        apply Finset.sum_eq_zero; intro y _
        have hx4 : (x 4).val ≠ 0 := by
          intro h0; apply hne; funext i
          by_cases h4 : i = 4
          · subst h4; apply Fin.ext; simpa [x1Star] using h0
          · apply Fin.ext; fin_cases i <;> simp_all [x1Star]
        rw [thetaSrc_mkThetaTN]; simp only [src1, hx4, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hT0, hT1] at hVal
    exact one_ne_zero hVal

/-- Combined sharp `d = 2 → 3` phase transition summary over ANY field `K` (including `ℝ` and `ℂ`). -/
theorem theta5Jump_sharp (K : Type) [Field K] :
    ¬ TwinLE K (thetaMArmInc 5) theta5JumpPrem 2 ∧
    TwinLE K (thetaMArmInc 5) theta5JumpPrem 3 :=
  ⟨theta5Jump_not_twinLE_two K, theta5Jump_twin_three K⟩

/-! ### 1b. Exact Tall-Grid Test & Sharp Uniform Cutoff 3 for All Single-Source Families -/

/-- Canonical tall grid for a single source mask `U : Finset (Fin m)`:
length `3` on axes `i ∈ U` and length `2` on axes `i ∉ U`. -/
abbrev TallGrid {m : ℕ} (U : Finset (Fin m)) : Type :=
  ∀ i : Fin m, Fin (if i ∈ U then 3 else 2)

/-- Symmetric adjacency relation on `Bool × TallGrid U` induced by sink masks `Sinks`. -/
def tallSinkAdj {m : ℕ} (U : Finset (Fin m)) (Sinks : Finset (Finset (Fin m)))
    (a b : Bool × TallGrid U) : Prop :=
  (a.1 = false ∧ b.1 = true ∧ ∃ M ∈ Sinks, ∀ i : Fin m, (b.2 i).val = (a.2 i).val + if i ∈ M then 1 else 0) ∨
  (a.1 = true ∧ b.1 = false ∧ ∃ M ∈ Sinks, ∀ i : Fin m, (a.2 i).val = (b.2 i).val + if i ∈ M then 1 else 0)

/-- The two target vertices in `Bool × TallGrid U`:
position `1` in both worlds on `U`, and position `0`/`1` off `U`. -/
def tallTarget {m : ℕ} (U : Finset (Fin m)) (world : Bool) : Bool × TallGrid U :=
  (world, fun i =>
    match world with
    | false => ⟨if i ∈ U then 1 else 0, by by_cases h : i ∈ U <;> simp [h]⟩
    | true => ⟨1, by by_cases h : i ∈ U <;> simp [h]⟩)

/-- **HEADLINE THEOREM 1C (`oneSource_tallGrid_entails_iff`):**
For ANY field `K`, ANY arm count `m`, ANY single source mask `U`, and ANY sink family `Sinks`,
exact-boundary entailment on `thetaMArmInc m` holds in all finite dimensions iff the two target
vertices are connected in the finite bipartite tall-grid graph `tallSinkAdj U Sinks`. -/
theorem oneSource_tallGrid_entails_iff (K : Type) [Field K] {m : ℕ}
    (U : Finset (Fin m)) (Sinks : Finset (Finset (Fin m))) :
    HyperTNEntailsK K (thetaMArmInc m) (exactPremSet (thetaMArmInc m) (oneSourcePrem U Sinks)) ↔
      Relation.ReflTransGen (tallSinkAdj U Sinks) (tallTarget U false) (tallTarget U true) := by
  constructor
  · -- `(→)` Contrapositive: if disconnected, build an explicit `0/1` twin of dimension `≤ 3`!
    intro hEnt
    by_contra hNotReach
    let Dom : Fin m × Bool → Type := fun l =>
      Fin (if l.2 then (if l.1 ∈ U then 3 else 2) else (if l.1 ∈ U then 2 else 1))
    let src0 : (∀ i : Fin m, Dom (i, false)) → K := fun x =>
      if ∀ i : Fin m, (x i).val = if i ∈ U then 1 else 0 then 1 else 0
    let src1 : (∀ i : Fin m, Dom (i, false)) → K := fun x =>
      if ∀ i : Fin m, (x i).val = 0 then 1 else 0
    classical
    let snk0 : (∀ i : Fin m, Dom (i, true)) → K := fun y =>
      if Relation.ReflTransGen (tallSinkAdj U Sinks) (tallTarget U false) (false, y) then 1 else 0
    let snk1 : (∀ i : Fin m, Dom (i, true)) → K := fun y =>
      if Relation.ReflTransGen (tallSinkAdj U Sinks) (tallTarget U false) (true, y) then 1 else 0
    let arm0 : ∀ i : Fin m, Dom (i, false) → Dom (i, true) → K := fun _ a b =>
      if b.val = a.val then 1 else 0
    let arm1 : ∀ i : Fin m, Dom (i, false) → Dom (i, true) → K := fun _ a b =>
      if b.val = a.val + 1 then 1 else 0
    let T₀ := mkThetaTN src0 snk0 arm0
    let T₁ := mkThetaTN src1 snk1 arm1
    have hPrem : ∀ A ∈ oneSourcePrem U Sinks,
        evalSubTNK (thetaMArmInc m) T₀ A (boundaryLegs (thetaMArmInc m) A) =
        evalSubTNK (thetaMArmInc m) T₁ A (boundaryLegs (thetaMArmInc m) A) := by
      intro A hA
      simp only [oneSourcePrem, Finset.mem_insert, Finset.mem_image] at hA
      rcases hA with rfl | ⟨M, hM, rfl⟩
      · -- Source scope `U`
        funext b
        rw [evalSubTNK_thetaMArm_sourceScope, evalSubTNK_thetaMArm_sourceScope]
        let w0Star : ∀ i : ↥U, Dom (i.1, false) := fun i => ⟨1, by simp [i.2]⟩
        let w1Star : ∀ i : ↥U, Dom (i.1, false) := fun i => ⟨0, by simp [i.2]⟩
        have hSide0 : (∑ w : (∀ i : ↥U, Dom (i.1, false)),
            thetaSrc T₀ (fun i => if h : i ∈ U then w ⟨i, h⟩
              else b ⟨(i, false), (mem_boundaryLegs_sourceScope U (i, false)).mpr (by simp [h])⟩) *
            ∏ i : ↥U, thetaArm T₀ i.1 (w i)
              (b ⟨(i.1, true), (mem_boundaryLegs_sourceScope U (i.1, true)).mpr (by simp [i.2])⟩)) =
            if ∀ i : ↥U, (b ⟨(i.1, true), (mem_boundaryLegs_sourceScope U (i.1, true)).mpr (by simp [i.2])⟩).val = 1
            then 1 else 0 := by
          rw [Finset.sum_eq_single w0Star]
          · rw [thetaSrc_mkThetaTN]
            have hSrc1 : src0 (fun i => if h : i ∈ U then w0Star ⟨i, h⟩
                else b ⟨(i, false), (mem_boundaryLegs_sourceScope U (i, false)).mpr (by simp [h])⟩) = 1 := by
              simp only [src0, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
              intro i
              by_cases hi : i ∈ U
              · simp [hi, w0Star]
              · simp only [hi, ↓reduceDIte, ↓reduceIte]
                have hlt := (b ⟨(i, false), (mem_boundaryLegs_sourceScope U (i, false)).mpr (by simp [hi])⟩).isLt
                simp only [Dom, Bool.false_eq_true, hi, ↓reduceIte] at hlt; omega
            rw [hSrc1, one_mul]
            split_ifs with hall
            · apply Finset.prod_eq_one; intro i _
              rw [thetaArm_mkThetaTN]; simp [arm0, w0Star, hall i]
            · push Not at hall; rcases hall with ⟨i₀, hi₀⟩
              apply Finset.prod_eq_zero (Finset.mem_univ i₀)
              rw [thetaArm_mkThetaTN]; simp [arm0, w0Star, hi₀]
          · intro w _ hne
            have hSrc0 : thetaSrc T₀ (fun i => if h : i ∈ U then w ⟨i, h⟩
                else b ⟨(i, false), (mem_boundaryLegs_sourceScope U (i, false)).mpr (by simp [h])⟩) = 0 := by
              rw [thetaSrc_mkThetaTN]; simp only [src0, ite_eq_right_iff, one_ne_zero, imp_false]
              intro hall; apply hne; funext ⟨i, hi⟩; apply Fin.ext
              have := hall i; simpa [hi, w0Star] using this
            rw [hSrc0, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hSide1 : (∑ w : (∀ i : ↥U, Dom (i.1, false)),
            thetaSrc T₁ (fun i => if h : i ∈ U then w ⟨i, h⟩
              else b ⟨(i, false), (mem_boundaryLegs_sourceScope U (i, false)).mpr (by simp [h])⟩) *
            ∏ i : ↥U, thetaArm T₁ i.1 (w i)
              (b ⟨(i.1, true), (mem_boundaryLegs_sourceScope U (i.1, true)).mpr (by simp [i.2])⟩)) =
            if ∀ i : ↥U, (b ⟨(i.1, true), (mem_boundaryLegs_sourceScope U (i.1, true)).mpr (by simp [i.2])⟩).val = 1
            then 1 else 0 := by
          rw [Finset.sum_eq_single w1Star]
          · rw [thetaSrc_mkThetaTN]
            have hSrc1 : src1 (fun i => if h : i ∈ U then w1Star ⟨i, h⟩
                else b ⟨(i, false), (mem_boundaryLegs_sourceScope U (i, false)).mpr (by simp [h])⟩) = 1 := by
              simp only [src1, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
              intro i
              by_cases hi : i ∈ U
              · simp [hi, w1Star]
              · simp only [hi, ↓reduceDIte]
                have hlt := (b ⟨(i, false), (mem_boundaryLegs_sourceScope U (i, false)).mpr (by simp [hi])⟩).isLt
                simp only [Dom, Bool.false_eq_true, hi, ↓reduceIte] at hlt; omega
            rw [hSrc1, one_mul]
            split_ifs with hall
            · apply Finset.prod_eq_one; intro i _
              rw [thetaArm_mkThetaTN]; simp [arm1, w1Star, hall i]
            · push Not at hall; rcases hall with ⟨i₀, hi₀⟩
              apply Finset.prod_eq_zero (Finset.mem_univ i₀)
              rw [thetaArm_mkThetaTN]; simp [arm1, w1Star, hi₀]
          · intro w _ hne
            have hSrc0 : thetaSrc T₁ (fun i => if h : i ∈ U then w ⟨i, h⟩
                else b ⟨(i, false), (mem_boundaryLegs_sourceScope U (i, false)).mpr (by simp [h])⟩) = 0 := by
              rw [thetaSrc_mkThetaTN]; simp only [src1, ite_eq_right_iff, one_ne_zero, imp_false]
              intro hall; apply hne; funext ⟨i, hi⟩; apply Fin.ext
              have := hall i; simpa [hi, w1Star] using this
            rw [hSrc0, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hSide0, hSide1]
      · -- Sink scope `M ∈ Sinks`
        funext b
        rw [evalSubTNK_thetaMArm_sinkScope, evalSubTNK_thetaMArm_sinkScope]
        let p0 : TallGrid U := fun i =>
          if h : i ∈ M then
            ⟨(b ⟨(i, false), (mem_boundaryLegs_sinkScope M (i, false)).mpr (by simp [h])⟩).val, by
              have hlt := (b ⟨(i, false), (mem_boundaryLegs_sinkScope M (i, false)).mpr (by simp [h])⟩).isLt
              by_cases hu : i ∈ U <;> simp only [Dom, Bool.false_eq_true, hu, ↓reduceIte] at hlt ⊢ <;> omega⟩
          else b ⟨(i, true), (mem_boundaryLegs_sinkScope M (i, true)).mpr (by simp [h])⟩
        let p1 : TallGrid U := fun i =>
          if h : i ∈ M then
            ⟨(b ⟨(i, false), (mem_boundaryLegs_sinkScope M (i, false)).mpr (by simp [h])⟩).val + 1, by
              have hlt := (b ⟨(i, false), (mem_boundaryLegs_sinkScope M (i, false)).mpr (by simp [h])⟩).isLt
              by_cases hu : i ∈ U <;> simp only [Dom, Bool.false_eq_true, hu, ↓reduceIte] at hlt ⊢ <;> omega⟩
          else b ⟨(i, true), (mem_boundaryLegs_sinkScope M (i, true)).mpr (by simp [h])⟩
        let w0 : ∀ i : ↥M, Dom (i.1, true) := fun i => p0 i.1
        let w1 : ∀ i : ↥M, Dom (i.1, true) := fun i => p1 i.1
        have hEval0 : (∑ w : (∀ i : ↥M, Dom (i.1, true)),
            thetaSnk T₀ (fun i => if h : i ∈ M then w ⟨i, h⟩
              else b ⟨(i, true), (mem_boundaryLegs_sinkScope M (i, true)).mpr (by simp [h])⟩) *
            ∏ i : ↥M, thetaArm T₀ i.1
              (b ⟨(i.1, false), (mem_boundaryLegs_sinkScope M (i.1, false)).mpr (by simp [i.2])⟩) (w i)) =
            snk0 p0 := by
          rw [Finset.sum_eq_single w0]
          · have hEqP : (fun i : Fin m => if h : i ∈ M then w0 ⟨i, h⟩
                else b ⟨(i, true), (mem_boundaryLegs_sinkScope M (i, true)).mpr (by simp [h])⟩) = p0 := by
              funext i; by_cases hi : i ∈ M <;> simp [hi, w0, p0]
            rw [thetaSnk_mkThetaTN, hEqP]
            have hProd1 : (∏ i : ↥M, thetaArm T₀ i.1
                (b ⟨(i.1, false), (mem_boundaryLegs_sinkScope M (i.1, false)).mpr (by simp [i.2])⟩)
                (w0 i)) = 1 := by
              apply Finset.prod_eq_one; intro i _
              rw [thetaArm_mkThetaTN]; simp [arm0, w0, p0]
            rw [hProd1, mul_one]
          · intro w _ hne
            have hEx : ∃ i : ↥M, w i ≠ w0 i := by
              by_contra hall; push Not at hall; exact hne (funext hall)
            rcases hEx with ⟨i₀, hi₀⟩
            have hZero : thetaArm T₀ i₀.1
                (b ⟨(i₀.1, false), (mem_boundaryLegs_sinkScope M (i₀.1, false)).mpr (by simp [i₀.2])⟩)
                (w i₀) = 0 := by
              rw [thetaArm_mkThetaTN]; simp only [arm0, ite_eq_right_iff, one_ne_zero, imp_false]
              intro hVal; apply hi₀; apply Fin.ext
              simp only [w0, p0, i₀.2, ↓reduceDIte]; exact hVal
            rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hZero, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hEval1 : (∑ w : (∀ i : ↥M, Dom (i.1, true)),
            thetaSnk T₁ (fun i => if h : i ∈ M then w ⟨i, h⟩
              else b ⟨(i, true), (mem_boundaryLegs_sinkScope M (i, true)).mpr (by simp [h])⟩) *
            ∏ i : ↥M, thetaArm T₁ i.1
              (b ⟨(i.1, false), (mem_boundaryLegs_sinkScope M (i.1, false)).mpr (by simp [i.2])⟩) (w i)) =
            snk1 p1 := by
          rw [Finset.sum_eq_single w1]
          · have hEqP : (fun i : Fin m => if h : i ∈ M then w1 ⟨i, h⟩
                else b ⟨(i, true), (mem_boundaryLegs_sinkScope M (i, true)).mpr (by simp [h])⟩) = p1 := by
              funext i; by_cases hi : i ∈ M <;> simp [hi, w1, p1]
            rw [thetaSnk_mkThetaTN, hEqP]
            have hProd1 : (∏ i : ↥M, thetaArm T₁ i.1
                (b ⟨(i.1, false), (mem_boundaryLegs_sinkScope M (i.1, false)).mpr (by simp [i.2])⟩)
                (w1 i)) = 1 := by
              apply Finset.prod_eq_one; intro i _
              rw [thetaArm_mkThetaTN]; simp [arm1, w1, p1]
            rw [hProd1, mul_one]
          · intro w _ hne
            have hEx : ∃ i : ↥M, w i ≠ w1 i := by
              by_contra hall; push Not at hall; exact hne (funext hall)
            rcases hEx with ⟨i₀, hi₀⟩
            have hZero : thetaArm T₁ i₀.1
                (b ⟨(i₀.1, false), (mem_boundaryLegs_sinkScope M (i₀.1, false)).mpr (by simp [i₀.2])⟩)
                (w i₀) = 0 := by
              rw [thetaArm_mkThetaTN]; simp only [arm1, ite_eq_right_iff, one_ne_zero, imp_false]
              intro hVal; apply hi₀; apply Fin.ext
              simp only [w1, p1, i₀.2, ↓reduceDIte]; exact hVal
            rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hZero, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hEval0, hEval1]
        have hAdj : tallSinkAdj U Sinks (false, p0) (true, p1) :=
          Or.inl ⟨rfl, rfl, M, hM, fun i => by by_cases hi : i ∈ M <;> simp [p0, p1, hi]⟩
        have hAdjRev : tallSinkAdj U Sinks (true, p1) (false, p0) :=
          Or.inr ⟨rfl, rfl, M, hM, fun i => by by_cases hi : i ∈ M <;> simp [p0, p1, hi]⟩
        have hIff : Relation.ReflTransGen (tallSinkAdj U Sinks) (tallTarget U false) (false, p0) ↔
            Relation.ReflTransGen (tallSinkAdj U Sinks) (tallTarget U false) (true, p1) :=
          ⟨fun h => h.tail hAdj, fun h => h.tail hAdjRev⟩
        simp only [snk0, snk1, hIff]
    have hFullEq := congrFun ((hyperTNEntailsK_exactPremSet_iff K _ _).mp hEnt Dom T₀ T₁ hPrem)
      emptyLegAssign
    rw [evalFullTNK_thetaMArm, evalFullTNK_thetaMArm] at hFullEq
    let x0Star : ∀ i : Fin m, Dom (i, false) := fun i =>
      ⟨if i ∈ U then 1 else 0, by by_cases h : i ∈ U <;> simp [h]⟩
    let x1Star : ∀ i : Fin m, Dom (i, false) := fun i =>
      ⟨0, by by_cases h : i ∈ U <;> simp [h]⟩
    let y0Star : ∀ i : Fin m, Dom (i, true) := (tallTarget U false).2
    let y1Star : ∀ i : Fin m, Dom (i, true) := (tallTarget U true).2
    have hT0 : (∑ x : (∀ i : Fin m, Dom (i, false)), ∑ y : (∀ i : Fin m, Dom (i, true)),
        thetaSrc T₀ x * thetaSnk T₀ y * ∏ i : Fin m, thetaArm T₀ i (x i) (y i)) = 1 := by
      rw [Finset.sum_eq_single x0Star]
      · rw [Finset.sum_eq_single y0Star]
        · rw [thetaSrc_mkThetaTN, thetaSnk_mkThetaTN]
          have hS : src0 x0Star = 1 := by simp [src0, x0Star]
          have hK : snk0 y0Star = 1 := by
            simp only [snk0, y0Star, tallTarget]; simp [Relation.ReflTransGen.refl]
          have hA : (∏ i : Fin m, thetaArm T₀ i (x0Star i) (y0Star i)) = 1 := by
            apply Finset.prod_eq_one; intro i _
            rw [thetaArm_mkThetaTN]; simp [arm0, x0Star, y0Star, tallTarget]
          rw [hS, hK, hA, mul_one, mul_one]
        · intro y _ hne
          have hEx : ∃ i : Fin m, (y i).val ≠ (x0Star i).val := by
            by_contra hall; push Not at hall; apply hne; funext i; apply Fin.ext
            simpa [x0Star, y0Star, tallTarget] using hall i
          rcases hEx with ⟨i₀, hi₀⟩
          have hZ : thetaArm T₀ i₀ (x0Star i₀) (y i₀) = 0 := by
            rw [thetaArm_mkThetaTN]; simp [arm0, hi₀]
          rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hZ, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hne
        apply Finset.sum_eq_zero; intro y _
        have hS : thetaSrc T₀ x = 0 := by
          rw [thetaSrc_mkThetaTN]; simp only [src0, ite_eq_right_iff, one_ne_zero, imp_false]
          intro hall; apply hne; funext i; apply Fin.ext; exact hall i
        rw [hS, zero_mul, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hT1 : (∑ x : (∀ i : Fin m, Dom (i, false)), ∑ y : (∀ i : Fin m, Dom (i, true)),
        thetaSrc T₁ x * thetaSnk T₁ y * ∏ i : Fin m, thetaArm T₁ i (x i) (y i)) = 0 := by
      rw [Finset.sum_eq_single x1Star]
      · rw [Finset.sum_eq_single y1Star]
        · rw [thetaSrc_mkThetaTN, thetaSnk_mkThetaTN]
          have hK : snk1 y1Star = 0 := by
            simp only [snk1, y1Star, tallTarget] at hNotReach ⊢
            simp [hNotReach]
          rw [hK, mul_zero, zero_mul]
        · intro y _ hne
          have hEx : ∃ i : Fin m, (y i).val ≠ (x1Star i).val + 1 := by
            by_contra hall; push Not at hall; apply hne; funext i; apply Fin.ext
            simpa [x1Star, y1Star, tallTarget] using hall i
          rcases hEx with ⟨i₀, hi₀⟩
          have hZ : thetaArm T₁ i₀ (x1Star i₀) (y i₀) = 0 := by
            rw [thetaArm_mkThetaTN]; simp [arm1, hi₀]
          rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hZ, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hne
        apply Finset.sum_eq_zero; intro y _
        have hS : thetaSrc T₁ x = 0 := by
          rw [thetaSrc_mkThetaTN]; simp only [src1, ite_eq_right_iff, one_ne_zero, imp_false]
          intro hall; apply hne; funext i; apply Fin.ext; exact hall i
        rw [hS, zero_mul, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hT0, hT1] at hFullEq
    exact one_ne_zero hFullEq
  · -- `(←)` If reachable, prove entailment in ALL finite dimensions via `axisSlice_pureTensor_span`!
    classical
    intro hReach
    rw [hyperTNEntailsK_exactPremSet_iff]
    intro Dom _ _ T₀ T₁ hPrem
    funext xEmp
    have hxEmp : xEmp = emptyLegAssign := funext fun l => nomatch l.2
    rw [hxEmp]
    by_cases hEmp : ∃ l : Fin m × Bool, IsEmpty (Dom l)
    · rcases hEmp with ⟨l₀, hl₀⟩
      rw [evalFullTNK_eq_zero_of_isEmpty_dom _ T₀ (thetaMArmInc_active m l₀) hl₀,
          evalFullTNK_eq_zero_of_isEmpty_dom _ T₁ (thetaMArmInc_active m l₀) hl₀]
    push Not at hEmp
    -- Decompose full contractions by summing over `xOut : ∀ i : ↥(univ \ U), Dom (i.1, false)`
    -- and pairing the common partially-contracted source `Z xOut` against `F₀ xOut`, `F₁ xOut`!
    let splitIn : ((∀ i : ↥(Finset.univ \ U), Dom (i.1, false)) × (∀ i : ↥U, Dom (i.1, false))) ≃
        (∀ i : Fin m, Dom (i, false)) :=
      { toFun := fun ⟨xOut, xIn⟩ i =>
          if h : i ∈ U then xIn ⟨i, h⟩
          else xOut ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩
        invFun := fun x => (fun i => x i.1, fun i => x i.1)
        left_inv := fun ⟨xOut, xIn⟩ => Prod.ext
          (funext fun ⟨i, hi⟩ => by simp [(Finset.mem_sdiff.mp hi).2])
          (funext fun ⟨i, hi⟩ => by simp [hi])
        right_inv := fun x => funext fun i => by by_cases h : i ∈ U <;> simp [h] }
    let splitOut : ((∀ i : ↥(Finset.univ \ U), Dom (i.1, true)) × (∀ i : ↥U, Dom (i.1, true))) ≃
        (∀ i : Fin m, Dom (i, true)) :=
      { toFun := fun ⟨yOut, yIn⟩ i =>
          if h : i ∈ U then yIn ⟨i, h⟩
          else yOut ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩
        invFun := fun y => (fun i => y i.1, fun i => y i.1)
        left_inv := fun ⟨yOut, yIn⟩ => Prod.ext
          (funext fun ⟨i, hi⟩ => by simp [(Finset.mem_sdiff.mp hi).2])
          (funext fun ⟨i, hi⟩ => by simp [hi])
        right_inv := fun y => funext fun i => by by_cases h : i ∈ U <;> simp [h] }
    let Zof (T : ∀ e : Fin (m + 2), HNTensorK K Dom (thetaMArmInc m e))
        (xOut : ∀ i : ↥(Finset.univ \ U), Dom (i.1, false))
        (yIn : ∀ i : ↥U, Dom (i.1, true)) : K :=
      ∑ xIn : (∀ i : ↥U, Dom (i.1, false)),
        thetaSrc T (splitIn (xOut, xIn)) * ∏ i : ↥U, thetaArm T i.1 (xIn i) (yIn i)
    let Fof (T : ∀ e : Fin (m + 2), HNTensorK K Dom (thetaMArmInc m e))
        (xOut : ∀ i : ↥(Finset.univ \ U), Dom (i.1, false))
        (yIn : ∀ i : ↥U, Dom (i.1, true)) : K :=
      ∑ yOut : (∀ i : ↥(Finset.univ \ U), Dom (i.1, true)),
        thetaSnk T (splitOut (yOut, yIn)) *
          ∏ i : ↥(Finset.univ \ U), thetaArm T i.1 (xOut i) (yOut i)
    have hFullDecomp : ∀ (T : ∀ e : Fin (m + 2), HNTensorK K Dom (thetaMArmInc m e)),
        evalFullTNK (thetaMArmInc m) T ∅ emptyLegAssign =
          ∑ xOut : (∀ i : ↥(Finset.univ \ U), Dom (i.1, false)),
            ∑ yIn : (∀ i : ↥U, Dom (i.1, true)), Zof T xOut yIn * Fof T xOut yIn := by
      intro T
      rw [evalFullTNK_thetaMArm]
      rw [← Equiv.sum_comp splitIn, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro xOut _
      simp_rw [← Equiv.sum_comp splitOut, Fintype.sum_prod_type]
      dsimp only [Zof, Fof]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      conv_rhs => arg 2; ext xIn; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro xIn _
      apply Finset.sum_congr rfl; intro yOut _
      apply Finset.sum_congr rfl; intro yIn _
      have hProd : (∏ i : Fin m, thetaArm T i (splitIn (xOut, xIn) i) (splitOut (yOut, yIn) i)) =
          (∏ i : ↥(Finset.univ \ U), thetaArm T i.1 (xOut i) (yOut i)) *
          (∏ i : ↥U, thetaArm T i.1 (xIn i) (yIn i)) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ U)]
        congr 1
        · rw [← Finset.prod_coe_sort (Finset.univ \ U)]
          apply Finset.prod_congr rfl; intro i _
          have hi : i.1 ∉ U := (Finset.mem_sdiff.mp i.2).2
          simp [splitIn, splitOut, hi]
        · rw [← Finset.prod_coe_sort U]
          apply Finset.prod_congr rfl; intro i _
          simp [splitIn, splitOut, i.2]
      rw [hProd]; ring
    rw [hFullDecomp T₀, hFullDecomp T₁]
    apply Finset.sum_congr rfl; intro xOut _
    -- Source premise gives `Zof T₀ xOut = Zof T₁ xOut`!
    have hZeq : Zof T₀ xOut = Zof T₁ xOut := by
      funext yIn
      have hSrc := congrFun (hPrem (sourceScope U) (Finset.mem_insert_self _ _))
        (sourceBdryOf U
          (splitIn (xOut, fun i => (hEmp (i.1, false)).some))
          (splitOut (fun i => (hEmp (i.1, true)).some, yIn)))
      rw [evalSubTNK_sourceScope_sourceBdryOf, evalSubTNK_sourceScope_sourceBdryOf] at hSrc
      have hL : ∀ (T : ∀ e : Fin (m + 2), HNTensorK K Dom (thetaMArmInc m e)),
          (∑ w : (∀ i : ↥U, Dom (i.1, false)),
            thetaSrc T (fun i => if h : i ∈ U then w ⟨i, h⟩
              else splitIn (xOut, fun j => (hEmp (j.1, false)).some) i) *
            ∏ i : ↥U, thetaArm T i.1 (w i)
              (splitOut (fun j => (hEmp (j.1, true)).some, yIn) i.1)) = Zof T xOut yIn := by
        intro T
        apply Finset.sum_congr rfl; intro w _
        congr 1
        · apply congrArg (thetaSrc T); funext i
          by_cases hi : i ∈ U <;> simp [hi, splitIn]
        · apply Finset.prod_congr rfl; intro i _
          simp [splitOut, i.2]
      rw [hL T₀, hL T₁] at hSrc; exact hSrc
    -- Arm image linear maps and intersection subspaces `V i = im(A_i^0) ⊓ im(A_i^1)`.
    let armLin (T : ∀ e : Fin (m + 2), HNTensorK K Dom (thetaMArmInc m e)) (i : Fin m) :
        (Dom (i, false) → K) →ₗ[K] (Dom (i, true) → K) :=
      { toFun := fun v y => ∑ a : Dom (i, false), v a * thetaArm T i a y
        map_add' := fun v₁ v₂ => by funext y; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c v => by funext y; simp [mul_assoc, ← Finset.mul_sum] }
    let V : ∀ i : Fin m, Submodule K (Dom (i, true) → K) :=
      fun i => LinearMap.range (armLin T₀ i) ⊓ LinearMap.range (armLin T₁ i)
    -- Every `i`-slice of `Zof T₀ xOut` lies in `V i`.
    have hSliceInRange : ∀ (T : ∀ e : Fin (m + 2), HNTensorK K Dom (thetaMArmInc m e))
        (i : ↥U) (yIn : ∀ j : ↥U, Dom (j.1, true)),
        (fun r : Dom (i.1, true) => Zof T xOut (Function.update yIn i r)) ∈
          LinearMap.range (armLin T i.1) := by
      intro T i yIn
      refine ⟨fun a : Dom (i.1, false) =>
        ∑ xIn : (∀ j : ↥U, Dom (j.1, false)),
          if xIn i = a then
            thetaSrc T (splitIn (xOut, xIn)) *
              ∏ j ∈ Finset.univ.erase i, thetaArm T j.1 (xIn j) (yIn j)
          else 0, ?_⟩
      funext r
      dsimp only [armLin, LinearMap.coe_mk, AddHom.coe_mk, Zof]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro xIn _
      rw [Finset.sum_eq_single (xIn i)]
      · simp only [↓reduceIte]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hUpd : (∏ j ∈ Finset.univ.erase i, thetaArm T j.1 (xIn j) (Function.update yIn i r j)) =
            ∏ j ∈ Finset.univ.erase i, thetaArm T j.1 (xIn j) (yIn j) := by
          apply Finset.prod_congr rfl; intro j hj
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
        rw [hUpd, Function.update_self]; ring
      · intro a _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hZSlice : ∀ (i : ↥U) (yIn : ∀ j : ↥U, Dom (j.1, true)),
        (fun r : Dom (i.1, true) => Zof T₀ xOut (Function.update yIn i r)) ∈ V i.1 := by
      intro i yIn
      refine ⟨hSliceInRange T₀ i yIn, ?_⟩
      rw [hZeq]; exact hSliceInRange T₁ i yIn
    -- By `axisSlice_pureTensor_span`, it suffices to prove `∑ yIn, (∏ i, w i (yIn i)) * (F₀ - F₁) = 0`
    -- for every pure tensor `w` with `∀ i : ↥U, w i ∈ V i.1`!
    let Δ : ((∀ i : ↥U, Dom (i.1, true)) → K) →ₗ[K] K :=
      { toFun := fun g => ∑ yIn : (∀ i : ↥U, Dom (i.1, true)), g yIn * (Fof T₀ xOut yIn - Fof T₁ xOut yIn)
        map_add' := fun g₁ g₂ => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c g => by simp [mul_assoc, ← Finset.mul_sum] }
    have hDeltaZero : Δ (Zof T₀ xOut) = 0 := by
      have hMem := axisSlice_pureTensor_span (R := fun i => Dom (i, true)) V U (Zof T₀ xOut) hZSlice
      refine Submodule.span_induction ?_ (map_zero Δ) (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
        (fun c x _ hx => by rw [map_smul, hx, smul_zero]) hMem
      rintro _ ⟨w, hwV, rfl⟩
      -- Pick preimages `v₀ i, v₁ i` with `armLin T₀ i (v₀ i) = w i = armLin T₁ i (v₁ i)`!
      have hv0Ex : ∀ i : ↥U, ∃ v : Dom (i.1, false) → K, armLin T₀ i.1 v = w i :=
        fun i => (hwV i).1
      have hv1Ex : ∀ i : ↥U, ∃ v : Dom (i.1, false) → K, armLin T₁ i.1 v = w i :=
        fun i => (hwV i).2
      let v₀ : ∀ i : ↥U, Dom (i.1, false) → K := fun i => Classical.choose (hv0Ex i)
      let v₁ : ∀ i : ↥U, Dom (i.1, false) → K := fun i => Classical.choose (hv1Ex i)
      have hv0 : ∀ i : ↥U, armLin T₀ i.1 (v₀ i) = w i := fun i => Classical.choose_spec (hv0Ex i)
      have hv1 : ∀ i : ↥U, armLin T₁ i.1 (v₁ i) = w i := fun i => Classical.choose_spec (hv1Ex i)
      -- Define the canonical intertwining test vectors `g i` (on `L_i`) and `f i` (on `R_i`)!
      let g : ∀ (i : Fin m), Fin (if i ∈ U then 2 else 1) → (Dom (i, false) → K) := fun i t =>
        if h : i ∈ U then
          if t.val = 0 then v₁ ⟨i, h⟩ else v₀ ⟨i, h⟩
        else Pi.single (xOut ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) 1
      let f : ∀ (i : Fin m), Fin (if i ∈ U then 3 else 2) → (Dom (i, true) → K) := fun i s =>
        if h : i ∈ U then
          if s.val = 0 then armLin T₀ i (v₁ ⟨i, h⟩)
          else if s.val = 1 then w ⟨i, h⟩
          else armLin T₁ i (v₀ ⟨i, h⟩)
        else
          if s.val = 0 then armLin T₀ i (Pi.single (xOut ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) 1)
          else armLin T₁ i (Pi.single (xOut ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) 1)
      -- Intertwining identities: `A_i^0 (g i t) = f i t` and `A_i^1 (g i t) = f i (t + 1)`!
      have hInt0 : ∀ (i : Fin m) (t : Fin (if i ∈ U then 2 else 1))
          (s : Fin (if i ∈ U then 3 else 2)), s.val = t.val →
          armLin T₀ i (g i t) = f i s := by
        intro i t s hst
        by_cases hi : i ∈ U
        · have ht : t.val < 2 := by have hlt := t.isLt; simp only [hi, ↓reduceIte] at hlt; exact hlt
          by_cases ht0 : t.val = 0
          · have hs0 : s.val = 0 := hst.trans ht0
            simp only [g, f, hi, ht0, hs0, ↓reduceDIte, ↓reduceIte]
          · have ht1 : t.val = 1 := by omega
            have hs1 : s.val = 1 := by omega
            simp only [g, f, hi, ht0, hs1, Nat.one_ne_zero, ↓reduceDIte, ↓reduceIte, hv0 ⟨i, hi⟩]
        · have ht0 : t.val = 0 := by have hlt := t.isLt; simp only [hi, ↓reduceIte] at hlt; omega
          have hs0 : s.val = 0 := hst.trans ht0
          simp only [g, f, hi, hs0, ↓reduceDIte, ↓reduceIte]
      have hInt1 : ∀ (i : Fin m) (t : Fin (if i ∈ U then 2 else 1))
          (s : Fin (if i ∈ U then 3 else 2)), s.val = t.val + 1 →
          armLin T₁ i (g i t) = f i s := by
        intro i t s hst
        by_cases hi : i ∈ U
        · have ht : t.val < 2 := by have hlt := t.isLt; simp only [hi, ↓reduceIte] at hlt; exact hlt
          by_cases ht0 : t.val = 0
          · have hs1 : s.val = 1 := by omega
            simp only [g, f, hi, ht0, hs1, Nat.one_ne_zero, ↓reduceDIte, ↓reduceIte, hv1 ⟨i, hi⟩]
          · have ht1 : t.val = 1 := by omega
            have hs0 : ¬ s.val = 0 := by omega
            have hs1 : ¬ s.val = 1 := by omega
            simp only [g, f, hi, ht0, hs0, hs1, ↓reduceDIte, ↓reduceIte]
        · have ht0 : t.val = 0 := by have hlt := t.isLt; simp only [hi, ↓reduceIte] at hlt; omega
          have hs0 : ¬ s.val = 0 := by omega
          simp only [g, f, hi, hs0, ↓reduceDIte, ↓reduceIte]
      -- Pullback value on `Bool × TallGrid U`:
      let val : (Bool × TallGrid U) → K := fun ⟨b, p⟩ =>
        ∑ y : (∀ i : Fin m, Dom (i, true)),
          thetaSnk (if b then T₁ else T₀) y * ∏ i : Fin m, f i (p i) (y i)
      -- Every edge of `tallSinkAdj U Sinks` preserves `val`!
      have hValEdge : ∀ {a b : Bool × TallGrid U}, tallSinkAdj U Sinks a b → val a = val b := by
        have hDir : ∀ (p q : TallGrid U) (M : Finset (Fin m)), M ∈ Sinks →
            (∀ i : Fin m, (q i).val = (p i).val + if i ∈ M then 1 else 0) →
            val (false, p) = val (true, q) := by
          intro p q M hM hpq
          have hMPrem : sinkScope M ∈ oneSourcePrem U Sinks :=
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem sinkScope hM)
          -- For `i ∈ M`, `(p i).val < if i ∈ U then 2 else 1` because `(q i).val = (p i).val + 1`!
          have hpLt : ∀ i : ↥M, (p i.1).val < if i.1 ∈ U then 2 else 1 := by
            intro i
            have hq := (q i.1).isLt
            have hrel := hpq i.1
            simp only [i.2, ↓reduceIte] at hrel
            by_cases hu : i.1 ∈ U <;> simp only [hu, ↓reduceIte] at hq ⊢ <;> omega
          let tM : ∀ i : ↥M, Fin (if i.1 ∈ U then 2 else 1) := fun i => ⟨(p i.1).val, hpLt i⟩
          -- Contract the sink premise `sinkScope M` against `g i (tM i)` on `M` and `f i (p i)` on `M^c`!
          have hSumEq :
              (∑ xM : (∀ i : ↥M, Dom (i.1, false)), ∑ yC : (∀ i : ↥(Finset.univ \ M), Dom (i.1, true)),
                evalSubTNK (thetaMArmInc m) T₀ (sinkScope M)
                  (boundaryLegs (thetaMArmInc m) (sinkScope M))
                  (sinkBdryOf M
                    (fun i => if h : i ∈ M then xM ⟨i, h⟩ else (hEmp (i, false)).some)
                    (fun i => if h : i ∈ M then (hEmp (i, true)).some
                      else yC ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩)) *
                (∏ i : ↥M, g i.1 (tM i) (xM i)) *
                (∏ i : ↥(Finset.univ \ M), f i.1 (p i.1) (yC i))) =
              (∑ xM : (∀ i : ↥M, Dom (i.1, false)), ∑ yC : (∀ i : ↥(Finset.univ \ M), Dom (i.1, true)),
                evalSubTNK (thetaMArmInc m) T₁ (sinkScope M)
                  (boundaryLegs (thetaMArmInc m) (sinkScope M))
                  (sinkBdryOf M
                    (fun i => if h : i ∈ M then xM ⟨i, h⟩ else (hEmp (i, false)).some)
                    (fun i => if h : i ∈ M then (hEmp (i, true)).some
                      else yC ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩)) *
                (∏ i : ↥M, g i.1 (tM i) (xM i)) *
                (∏ i : ↥(Finset.univ \ M), f i.1 (p i.1) (yC i))) := by
            apply Finset.sum_congr rfl; intro xM _
            apply Finset.sum_congr rfl; intro yC _
            rw [hPrem (sinkScope M) hMPrem]
          let eSplitM : ((∀ i : ↥(Finset.univ \ M), Dom (i.1, true)) × (∀ i : ↥M, Dom (i.1, true))) ≃
              (∀ i : Fin m, Dom (i, true)) :=
            { toFun := fun ⟨yC, wM⟩ i =>
                if h : i ∈ M then wM ⟨i, h⟩
                else yC ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩
              invFun := fun y => (fun i => y i.1, fun i => y i.1)
              left_inv := fun ⟨yC, wM⟩ => Prod.ext
                (funext fun ⟨i, hi⟩ => by simp [(Finset.mem_sdiff.mp hi).2])
                (funext fun ⟨i, hi⟩ => by simp [hi])
              right_inv := fun y => funext fun i => by by_cases h : i ∈ M <;> simp [h] }
          have hEvalSide : ∀ (b : Bool),
              (∑ xM : (∀ i : ↥M, Dom (i.1, false)), ∑ yC : (∀ i : ↥(Finset.univ \ M), Dom (i.1, true)),
                evalSubTNK (thetaMArmInc m) (if b then T₁ else T₀) (sinkScope M)
                  (boundaryLegs (thetaMArmInc m) (sinkScope M))
                  (sinkBdryOf M
                    (fun i => if h : i ∈ M then xM ⟨i, h⟩ else (hEmp (i, false)).some)
                    (fun i => if h : i ∈ M then (hEmp (i, true)).some
                      else yC ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩)) *
                (∏ i : ↥M, g i.1 (tM i) (xM i)) *
                (∏ i : ↥(Finset.univ \ M), f i.1 (p i.1) (yC i))) =
              val (b, if b then q else p) := by
            intro b
            simp_rw [evalSubTNK_sinkScope_sinkBdryOf]
            dsimp only [val]
            rw [← Equiv.sum_comp eSplitM, Fintype.sum_prod_type]
            -- Pull sums over `xM` inside the product over `M` using `Fintype.prod_sum`!
            calc (∑ xM : (∀ i : ↥M, Dom (i.1, false)), ∑ yC : (∀ i : ↥(Finset.univ \ M), Dom (i.1, true)),
                  (∑ wM : (∀ i : ↥M, Dom (i.1, true)),
                    thetaSnk (if b then T₁ else T₀) (fun i => if h : i ∈ M then wM ⟨i, h⟩
                      else if h2 : i ∈ M then (hEmp (i, true)).some
                      else yC ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h2⟩⟩) *
                    ∏ i : ↥M, thetaArm (if b then T₁ else T₀) i.1
                      (if h : i.1 ∈ M then xM ⟨i.1, h⟩ else (hEmp (i.1, false)).some) (wM i)) *
                  (∏ i : ↥M, g i.1 (tM i) (xM i)) *
                  (∏ i : ↥(Finset.univ \ M), f i.1 (p i.1) (yC i)))
                = ∑ yC : (∀ i : ↥(Finset.univ \ M), Dom (i.1, true)),
                    ∑ wM : (∀ i : ↥M, Dom (i.1, true)),
                      thetaSnk (if b then T₁ else T₀) (eSplitM (yC, wM)) *
                      (∏ i : ↥(Finset.univ \ M), f i.1 (p i.1) (yC i)) *
                      (∑ xM : (∀ i : ↥M, Dom (i.1, false)),
                        ∏ i : ↥M, g i.1 (tM i) (xM i) *
                          thetaArm (if b then T₁ else T₀) i.1 (xM i) (wM i)) := by
                  rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl; intro yC _
                  simp_rw [Finset.sum_mul]
                  rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl; intro wM _
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl; intro xM _
                  have hSnkEq : (fun i : Fin m => if h : i ∈ M then wM ⟨i, h⟩
                      else if h2 : i ∈ M then (hEmp (i, true)).some
                      else yC ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h2⟩⟩) = eSplitM (yC, wM) := by
                    funext i; by_cases hi : i ∈ M <;> simp [hi, eSplitM]
                  rw [hSnkEq]
                  have hArmEq : (∏ i : ↥M, thetaArm (if b then T₁ else T₀) i.1
                      (if h : i.1 ∈ M then xM ⟨i.1, h⟩ else (hEmp (i.1, false)).some) (wM i)) =
                      ∏ i : ↥M, thetaArm (if b then T₁ else T₀) i.1 (xM i) (wM i) := by
                    apply Finset.prod_congr rfl; intro i _; simp [i.2]
                  rw [hArmEq, Finset.prod_mul_distrib]; ring
              _ = ∑ yC : (∀ i : ↥(Finset.univ \ M), Dom (i.1, true)),
                    ∑ wM : (∀ i : ↥M, Dom (i.1, true)),
                      thetaSnk (if b then T₁ else T₀) (eSplitM (yC, wM)) *
                      ∏ i : Fin m, f i ((if b then q else p) i) (eSplitM (yC, wM) i) := by
                  apply Finset.sum_congr rfl; intro yC _
                  apply Finset.sum_congr rfl; intro wM _
                  rw [mul_assoc]; congr 1
                  rw [← Fintype.prod_sum (fun (i : ↥M) (a : Dom (i.1, false)) =>
                      g i.1 (tM i) a * thetaArm (if b then T₁ else T₀) i.1 a (wM i))]
                  have hMFac : (∏ i : ↥M, ∑ a : Dom (i.1, false),
                      g i.1 (tM i) a * thetaArm (if b then T₁ else T₀) i.1 a (wM i)) =
                      ∏ i : ↥M, f i.1 ((if b then q else p) i.1) (wM i) := by
                    apply Finset.prod_congr rfl; intro i _
                    cases b
                    · exact congrFun (hInt0 i.1 (tM i) (p i.1) rfl) (wM i)
                    · exact congrFun (hInt1 i.1 (tM i) (q i.1) (by simpa [i.2] using hpq i.1)) (wM i)
                  rw [hMFac]
                  have hCFac : (∏ i : ↥(Finset.univ \ M), f i.1 (p i.1) (yC i)) =
                      ∏ i : ↥(Finset.univ \ M), f i.1 ((if b then q else p) i.1) (yC i) := by
                    apply Finset.prod_congr rfl; intro i _
                    cases b
                    · rfl
                    · have hEqPQ : p i.1 = q i.1 := by
                        apply Fin.ext
                        have h := hpq i.1
                        have hni : i.1 ∉ M := (Finset.mem_sdiff.mp i.2).2
                        simp only [hni, ↓reduceIte, add_zero] at h; exact h.symm
                      rw [hEqPQ]; simp only [↓reduceIte]
                  rw [hCFac]
                  calc (∏ i : ↥(Finset.univ \ M), f i.1 ((if b then q else p) i.1) (yC i)) *
                        (∏ i : ↥M, f i.1 ((if b then q else p) i.1) (wM i))
                      = (∏ i ∈ Finset.univ \ M, f i ((if b then q else p) i) (eSplitM (yC, wM) i)) *
                        (∏ i ∈ M, f i ((if b then q else p) i) (eSplitM (yC, wM) i)) := by
                          congr 1
                          · rw [← Finset.prod_coe_sort (Finset.univ \ M)]
                            apply Finset.prod_congr rfl; intro i _
                            have hni : i.1 ∉ M := (Finset.mem_sdiff.mp i.2).2
                            simp [eSplitM, hni]
                          · rw [← Finset.prod_coe_sort M]
                            apply Finset.prod_congr rfl; intro i _
                            simp [eSplitM, i.2]
                    _ = ∏ i : Fin m, f i ((if b then q else p) i) (eSplitM (yC, wM) i) :=
                        Finset.prod_sdiff (Finset.subset_univ M)
          -- Wait: rewrite `yC i` and `wM i` to `eSplitM (yC, wM) i` cleanly!
          have h0 := hEvalSide false
          have h1 := hEvalSide true
          simp only [Bool.false_eq_true, ↓reduceIte] at h0
          simp only [↓reduceIte] at h1
          rw [← h0, ← h1]; exact hSumEq
        rintro ⟨b1, p1⟩ ⟨b2, p2⟩ (⟨h1, h2, M, hM, hpq⟩ | ⟨h1, h2, M, hM, hpq⟩)
        · subst h1; subst h2; exact hDir p1 p2 M hM hpq
        · subst h1; subst h2; exact (hDir p2 p1 M hM hpq).symm
      -- Induct along `hReach` to get `val (tallTarget U false) = val (tallTarget U true)`!
      have hValEq : val (tallTarget U false) = val (tallTarget U true) := by
        have hGen : ∀ {x y : Bool × TallGrid U},
            Relation.ReflTransGen (tallSinkAdj U Sinks) x y → val x = val y := by
          intro x y hxy
          induction hxy with
          | refl => rfl
          | tail _ hStep ih => exact ih.trans (hValEdge hStep)
        exact hGen hReach
      -- Identify `val (tallTarget U false)` and `val (tallTarget U true)` with `∑ yIn, (∏ i, w i (yIn i)) * Fof`!
      have hTargetEval : ∀ (b : Bool),
          val (tallTarget U b) =
            ∑ yIn : (∀ i : ↥U, Dom (i.1, true)),
              (∏ i : ↥U, w i (yIn i)) * Fof (if b then T₁ else T₀) xOut yIn := by
        intro b
        dsimp only [val, Fof]
        rw [← Equiv.sum_comp splitOut, Fintype.sum_prod_type, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro yIn _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro yOut _
        have hProd : (∏ i : Fin m, f i ((tallTarget U b).2 i) (splitOut (yOut, yIn) i)) =
            (∏ i : ↥(Finset.univ \ U), thetaArm (if b then T₁ else T₀) i.1 (xOut i) (yOut i)) *
            (∏ i : ↥U, w i (yIn i)) := by
          rw [← Finset.prod_sdiff (Finset.subset_univ U)]
          congr 1
          · rw [← Finset.prod_coe_sort (Finset.univ \ U)]
            apply Finset.prod_congr rfl; intro i _
            have hni : i.1 ∉ U := (Finset.mem_sdiff.mp i.2).2
            cases b
            · simp [f, tallTarget, splitOut, hni, armLin, Pi.single_apply]
            · simp [f, tallTarget, splitOut, hni, armLin, Pi.single_apply]
          · rw [← Finset.prod_coe_sort U]
            apply Finset.prod_congr rfl; intro i _
            cases b
            · simp [f, tallTarget, splitOut, i.2]
            · simp [f, tallTarget, splitOut, i.2]
        change thetaSnk (if b = true then T₁ else T₀) (splitOut (yOut, yIn)) *
            (∏ i : Fin m, f i ((tallTarget U b).2 i) (splitOut (yOut, yIn) i)) =
          (∏ i : ↥U, w i (yIn i)) *
            (thetaSnk (if b = true then T₁ else T₀) (splitOut (yOut, yIn)) *
              ∏ i : ↥(Finset.univ \ U), thetaArm (if b = true then T₁ else T₀) i.1 (xOut i) (yOut i))
        rw [hProd]; ring
      dsimp only [Δ, LinearMap.coe_mk, AddHom.coe_mk]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hT0 := hTargetEval false
      simp only [Bool.false_eq_true, ↓reduceIte] at hT0
      have hT1 := hTargetEval true
      simp only [↓reduceIte] at hT1
      rw [sub_eq_zero, ← hT0, ← hT1]
      exact hValEq
    -- From `Δ (Zof T₀ xOut) = 0` and `Zof T₀ xOut = Zof T₁ xOut`, the inner sums agree!
    dsimp only [Δ, LinearMap.coe_mk, AddHom.coe_mk] at hDeltaZero
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hDeltaZero
    rw [← hZeq]
    exact sub_eq_zero.mp hDeltaZero

/-- **HEADLINE THEOREM 1D (`oneSource_thetaM_cutoff_three`):**
For ANY field `K`, ANY arm count `m`, ANY single source mask `U`, and ANY sink family `Sinks`,
failure of entailment is equivalent to having a `d ≤ 3` separating twin (`TwinLE K ... 3`). -/
theorem oneSource_thetaM_cutoff_three (K : Type) [Field K] {m : ℕ}
    (U : Finset (Fin m)) (Sinks : Finset (Finset (Fin m))) :
    ¬ HyperTNEntailsK K (thetaMArmInc m) (exactPremSet (thetaMArmInc m) (oneSourcePrem U Sinks)) ↔
      TwinLE K (thetaMArmInc m) (oneSourcePrem U Sinks) 3 := by
  constructor
  · intro hNotEnt
    have hNotReach : ¬ Relation.ReflTransGen (tallSinkAdj U Sinks)
        (tallTarget U false) (tallTarget U true) :=
      fun hR => hNotEnt ((oneSource_tallGrid_entails_iff K U Sinks).mpr hR)
    -- The exact same tall-grid witness used in `oneSource_tallGrid_entails_iff` has card `≤ 3`!
    let Dom : Fin m × Bool → Type := fun l =>
      Fin (if l.2 then (if l.1 ∈ U then 3 else 2) else (if l.1 ∈ U then 2 else 1))
    have hDim : ∀ l : Fin m × Bool, Fintype.card (Dom l) ≤ 3 := by
      intro ⟨i, b⟩; cases b <;> by_cases h : i ∈ U <;> simp [Dom, h]
    let src0 : (∀ i : Fin m, Dom (i, false)) → K := fun x =>
      if ∀ i : Fin m, (x i).val = if i ∈ U then 1 else 0 then 1 else 0
    let src1 : (∀ i : Fin m, Dom (i, false)) → K := fun x =>
      if ∀ i : Fin m, (x i).val = 0 then 1 else 0
    classical
    let snk0 : (∀ i : Fin m, Dom (i, true)) → K := fun y =>
      if Relation.ReflTransGen (tallSinkAdj U Sinks) (tallTarget U false) (false, y) then 1 else 0
    let snk1 : (∀ i : Fin m, Dom (i, true)) → K := fun y =>
      if Relation.ReflTransGen (tallSinkAdj U Sinks) (tallTarget U false) (true, y) then 1 else 0
    let arm0 : ∀ i : Fin m, Dom (i, false) → Dom (i, true) → K := fun _ a b =>
      if b.val = a.val then 1 else 0
    let arm1 : ∀ i : Fin m, Dom (i, false) → Dom (i, true) → K := fun _ a b =>
      if b.val = a.val + 1 then 1 else 0
    let T₀ := mkThetaTN src0 snk0 arm0
    let T₁ := mkThetaTN src1 snk1 arm1
    refine ⟨Dom, inferInstance, inferInstance, hDim, T₀, T₁, ?_, ?_⟩
    · intro A hA
      simp only [oneSourcePrem, Finset.mem_insert, Finset.mem_image] at hA
      rcases hA with rfl | ⟨M, hM, rfl⟩
      · funext b
        rw [evalSubTNK_thetaMArm_sourceScope, evalSubTNK_thetaMArm_sourceScope]
        let w0Star : ∀ i : ↥U, Dom (i.1, false) := fun i => ⟨1, by simp [i.2]⟩
        let w1Star : ∀ i : ↥U, Dom (i.1, false) := fun i => ⟨0, by simp [i.2]⟩
        have hSide0 : (∑ w : (∀ i : ↥U, Dom (i.1, false)),
            thetaSrc T₀ (fun i => if h : i ∈ U then w ⟨i, h⟩
              else b ⟨(i, false), (mem_boundaryLegs_sourceScope U (i, false)).mpr (by simp [h])⟩) *
            ∏ i : ↥U, thetaArm T₀ i.1 (w i)
              (b ⟨(i.1, true), (mem_boundaryLegs_sourceScope U (i.1, true)).mpr (by simp [i.2])⟩)) =
            if ∀ i : ↥U, (b ⟨(i.1, true), (mem_boundaryLegs_sourceScope U (i.1, true)).mpr (by simp [i.2])⟩).val = 1
            then 1 else 0 := by
          rw [Finset.sum_eq_single w0Star]
          · rw [thetaSrc_mkThetaTN]
            have hSrc1 : src0 (fun i => if h : i ∈ U then w0Star ⟨i, h⟩
                else b ⟨(i, false), (mem_boundaryLegs_sourceScope U (i, false)).mpr (by simp [h])⟩) = 1 := by
              simp only [src0, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
              intro i
              by_cases hi : i ∈ U
              · simp [hi, w0Star]
              · simp only [hi, ↓reduceDIte, ↓reduceIte]
                have hlt := (b ⟨(i, false), (mem_boundaryLegs_sourceScope U (i, false)).mpr (by simp [hi])⟩).isLt
                simp only [Dom, Bool.false_eq_true, hi, ↓reduceIte] at hlt; omega
            rw [hSrc1, one_mul]
            split_ifs with hall
            · apply Finset.prod_eq_one; intro i _
              rw [thetaArm_mkThetaTN]; simp [arm0, w0Star, hall i]
            · push Not at hall; rcases hall with ⟨i₀, hi₀⟩
              apply Finset.prod_eq_zero (Finset.mem_univ i₀)
              rw [thetaArm_mkThetaTN]; simp [arm0, w0Star, hi₀]
          · intro w _ hne
            have hSrc0 : thetaSrc T₀ (fun i => if h : i ∈ U then w ⟨i, h⟩
                else b ⟨(i, false), (mem_boundaryLegs_sourceScope U (i, false)).mpr (by simp [h])⟩) = 0 := by
              rw [thetaSrc_mkThetaTN]; simp only [src0, ite_eq_right_iff, one_ne_zero, imp_false]
              intro hall; apply hne; funext ⟨i, hi⟩; apply Fin.ext
              have := hall i; simpa [hi, w0Star] using this
            rw [hSrc0, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hSide1 : (∑ w : (∀ i : ↥U, Dom (i.1, false)),
            thetaSrc T₁ (fun i => if h : i ∈ U then w ⟨i, h⟩
              else b ⟨(i, false), (mem_boundaryLegs_sourceScope U (i, false)).mpr (by simp [h])⟩) *
            ∏ i : ↥U, thetaArm T₁ i.1 (w i)
              (b ⟨(i.1, true), (mem_boundaryLegs_sourceScope U (i.1, true)).mpr (by simp [i.2])⟩)) =
            if ∀ i : ↥U, (b ⟨(i.1, true), (mem_boundaryLegs_sourceScope U (i.1, true)).mpr (by simp [i.2])⟩).val = 1
            then 1 else 0 := by
          rw [Finset.sum_eq_single w1Star]
          · rw [thetaSrc_mkThetaTN]
            have hSrc1 : src1 (fun i => if h : i ∈ U then w1Star ⟨i, h⟩
                else b ⟨(i, false), (mem_boundaryLegs_sourceScope U (i, false)).mpr (by simp [h])⟩) = 1 := by
              simp only [src1, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
              intro i
              by_cases hi : i ∈ U
              · simp [hi, w1Star]
              · simp only [hi, ↓reduceDIte]
                have hlt := (b ⟨(i, false), (mem_boundaryLegs_sourceScope U (i, false)).mpr (by simp [hi])⟩).isLt
                simp only [Dom, Bool.false_eq_true, hi, ↓reduceIte] at hlt; omega
            rw [hSrc1, one_mul]
            split_ifs with hall
            · apply Finset.prod_eq_one; intro i _
              rw [thetaArm_mkThetaTN]; simp [arm1, w1Star, hall i]
            · push Not at hall; rcases hall with ⟨i₀, hi₀⟩
              apply Finset.prod_eq_zero (Finset.mem_univ i₀)
              rw [thetaArm_mkThetaTN]; simp [arm1, w1Star, hi₀]
          · intro w _ hne
            have hSrc0 : thetaSrc T₁ (fun i => if h : i ∈ U then w ⟨i, h⟩
                else b ⟨(i, false), (mem_boundaryLegs_sourceScope U (i, false)).mpr (by simp [h])⟩) = 0 := by
              rw [thetaSrc_mkThetaTN]; simp only [src1, ite_eq_right_iff, one_ne_zero, imp_false]
              intro hall; apply hne; funext ⟨i, hi⟩; apply Fin.ext
              have := hall i; simpa [hi, w1Star] using this
            rw [hSrc0, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hSide0, hSide1]
      · funext b
        rw [evalSubTNK_thetaMArm_sinkScope, evalSubTNK_thetaMArm_sinkScope]
        let p0 : TallGrid U := fun i =>
          if h : i ∈ M then
            ⟨(b ⟨(i, false), (mem_boundaryLegs_sinkScope M (i, false)).mpr (by simp [h])⟩).val, by
              have hlt := (b ⟨(i, false), (mem_boundaryLegs_sinkScope M (i, false)).mpr (by simp [h])⟩).isLt
              by_cases hu : i ∈ U <;> simp only [Dom, Bool.false_eq_true, hu, ↓reduceIte] at hlt ⊢ <;> omega⟩
          else b ⟨(i, true), (mem_boundaryLegs_sinkScope M (i, true)).mpr (by simp [h])⟩
        let p1 : TallGrid U := fun i =>
          if h : i ∈ M then
            ⟨(b ⟨(i, false), (mem_boundaryLegs_sinkScope M (i, false)).mpr (by simp [h])⟩).val + 1, by
              have hlt := (b ⟨(i, false), (mem_boundaryLegs_sinkScope M (i, false)).mpr (by simp [h])⟩).isLt
              by_cases hu : i ∈ U <;> simp only [Dom, Bool.false_eq_true, hu, ↓reduceIte] at hlt ⊢ <;> omega⟩
          else b ⟨(i, true), (mem_boundaryLegs_sinkScope M (i, true)).mpr (by simp [h])⟩
        let w0 : ∀ i : ↥M, Dom (i.1, true) := fun i => p0 i.1
        let w1 : ∀ i : ↥M, Dom (i.1, true) := fun i => p1 i.1
        have hEval0 : (∑ w : (∀ i : ↥M, Dom (i.1, true)),
            thetaSnk T₀ (fun i => if h : i ∈ M then w ⟨i, h⟩
              else b ⟨(i, true), (mem_boundaryLegs_sinkScope M (i, true)).mpr (by simp [h])⟩) *
            ∏ i : ↥M, thetaArm T₀ i.1
              (b ⟨(i.1, false), (mem_boundaryLegs_sinkScope M (i.1, false)).mpr (by simp [i.2])⟩) (w i)) =
            snk0 p0 := by
          rw [Finset.sum_eq_single w0]
          · have hEqP : (fun i : Fin m => if h : i ∈ M then w0 ⟨i, h⟩
                else b ⟨(i, true), (mem_boundaryLegs_sinkScope M (i, true)).mpr (by simp [h])⟩) = p0 := by
              funext i; by_cases hi : i ∈ M <;> simp [hi, w0, p0]
            rw [thetaSnk_mkThetaTN, hEqP]
            have hProd1 : (∏ i : ↥M, thetaArm T₀ i.1
                (b ⟨(i.1, false), (mem_boundaryLegs_sinkScope M (i.1, false)).mpr (by simp [i.2])⟩)
                (w0 i)) = 1 := by
              apply Finset.prod_eq_one; intro i _
              rw [thetaArm_mkThetaTN]; simp [arm0, w0, p0]
            rw [hProd1, mul_one]
          · intro w _ hne
            have hEx : ∃ i : ↥M, w i ≠ w0 i := by
              by_contra hall; push Not at hall; exact hne (funext hall)
            rcases hEx with ⟨i₀, hi₀⟩
            have hZero : thetaArm T₀ i₀.1
                (b ⟨(i₀.1, false), (mem_boundaryLegs_sinkScope M (i₀.1, false)).mpr (by simp [i₀.2])⟩)
                (w i₀) = 0 := by
              rw [thetaArm_mkThetaTN]; simp only [arm0, ite_eq_right_iff, one_ne_zero, imp_false]
              intro hVal; apply hi₀; apply Fin.ext
              simp only [w0, p0, i₀.2, ↓reduceDIte]; exact hVal
            rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hZero, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hEval1 : (∑ w : (∀ i : ↥M, Dom (i.1, true)),
            thetaSnk T₁ (fun i => if h : i ∈ M then w ⟨i, h⟩
              else b ⟨(i, true), (mem_boundaryLegs_sinkScope M (i, true)).mpr (by simp [h])⟩) *
            ∏ i : ↥M, thetaArm T₁ i.1
              (b ⟨(i.1, false), (mem_boundaryLegs_sinkScope M (i.1, false)).mpr (by simp [i.2])⟩) (w i)) =
            snk1 p1 := by
          rw [Finset.sum_eq_single w1]
          · have hEqP : (fun i : Fin m => if h : i ∈ M then w1 ⟨i, h⟩
                else b ⟨(i, true), (mem_boundaryLegs_sinkScope M (i, true)).mpr (by simp [h])⟩) = p1 := by
              funext i; by_cases hi : i ∈ M <;> simp [hi, w1, p1]
            rw [thetaSnk_mkThetaTN, hEqP]
            have hProd1 : (∏ i : ↥M, thetaArm T₁ i.1
                (b ⟨(i.1, false), (mem_boundaryLegs_sinkScope M (i.1, false)).mpr (by simp [i.2])⟩)
                (w1 i)) = 1 := by
              apply Finset.prod_eq_one; intro i _
              rw [thetaArm_mkThetaTN]; simp [arm1, w1, p1]
            rw [hProd1, mul_one]
          · intro w _ hne
            have hEx : ∃ i : ↥M, w i ≠ w1 i := by
              by_contra hall; push Not at hall; exact hne (funext hall)
            rcases hEx with ⟨i₀, hi₀⟩
            have hZero : thetaArm T₁ i₀.1
                (b ⟨(i₀.1, false), (mem_boundaryLegs_sinkScope M (i₀.1, false)).mpr (by simp [i₀.2])⟩)
                (w i₀) = 0 := by
              rw [thetaArm_mkThetaTN]; simp only [arm1, ite_eq_right_iff, one_ne_zero, imp_false]
              intro hVal; apply hi₀; apply Fin.ext
              simp only [w1, p1, i₀.2, ↓reduceDIte]; exact hVal
            rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hZero, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hEval0, hEval1]
        have hAdj : tallSinkAdj U Sinks (false, p0) (true, p1) :=
          Or.inl ⟨rfl, rfl, M, hM, fun i => by by_cases hi : i ∈ M <;> simp [p0, p1, hi]⟩
        have hAdjRev : tallSinkAdj U Sinks (true, p1) (false, p0) :=
          Or.inr ⟨rfl, rfl, M, hM, fun i => by by_cases hi : i ∈ M <;> simp [p0, p1, hi]⟩
        have hIff : Relation.ReflTransGen (tallSinkAdj U Sinks) (tallTarget U false) (false, p0) ↔
            Relation.ReflTransGen (tallSinkAdj U Sinks) (tallTarget U false) (true, p1) :=
          ⟨fun h => h.tail hAdj, fun h => h.tail hAdjRev⟩
        simp only [snk0, snk1, hIff]
    · intro hFullEq
      have hVal := congrFun hFullEq emptyLegAssign
      rw [evalFullTNK_thetaMArm, evalFullTNK_thetaMArm] at hVal
      let x0Star : ∀ i : Fin m, Dom (i, false) := fun i =>
        ⟨if i ∈ U then 1 else 0, by by_cases h : i ∈ U <;> simp [h]⟩
      let x1Star : ∀ i : Fin m, Dom (i, false) := fun i =>
        ⟨0, by by_cases h : i ∈ U <;> simp [h]⟩
      let y0Star : ∀ i : Fin m, Dom (i, true) := (tallTarget U false).2
      let y1Star : ∀ i : Fin m, Dom (i, true) := (tallTarget U true).2
      have hT0 : (∑ x : (∀ i : Fin m, Dom (i, false)), ∑ y : (∀ i : Fin m, Dom (i, true)),
          thetaSrc T₀ x * thetaSnk T₀ y * ∏ i : Fin m, thetaArm T₀ i (x i) (y i)) = 1 := by
        rw [Finset.sum_eq_single x0Star]
        · rw [Finset.sum_eq_single y0Star]
          · rw [thetaSrc_mkThetaTN, thetaSnk_mkThetaTN]
            have hS : src0 x0Star = 1 := by simp [src0, x0Star]
            have hK : snk0 y0Star = 1 := by
              simp only [snk0, y0Star, tallTarget]; simp [Relation.ReflTransGen.refl]
            have hA : (∏ i : Fin m, thetaArm T₀ i (x0Star i) (y0Star i)) = 1 := by
              apply Finset.prod_eq_one; intro i _
              rw [thetaArm_mkThetaTN]; simp [arm0, x0Star, y0Star, tallTarget]
            rw [hS, hK, hA, mul_one, mul_one]
          · intro y _ hne
            have hEx : ∃ i : Fin m, (y i).val ≠ (x0Star i).val := by
              by_contra hall; push Not at hall; apply hne; funext i; apply Fin.ext
              simpa [x0Star, y0Star, tallTarget] using hall i
            rcases hEx with ⟨i₀, hi₀⟩
            have hZ : thetaArm T₀ i₀ (x0Star i₀) (y i₀) = 0 := by
              rw [thetaArm_mkThetaTN]; simp [arm0, hi₀]
            rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hZ, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x _ hne
          apply Finset.sum_eq_zero; intro y _
          have hS : thetaSrc T₀ x = 0 := by
            rw [thetaSrc_mkThetaTN]; simp only [src0, ite_eq_right_iff, one_ne_zero, imp_false]
            intro hall; apply hne; funext i; apply Fin.ext; exact hall i
          rw [hS, zero_mul, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hT1 : (∑ x : (∀ i : Fin m, Dom (i, false)), ∑ y : (∀ i : Fin m, Dom (i, true)),
          thetaSrc T₁ x * thetaSnk T₁ y * ∏ i : Fin m, thetaArm T₁ i (x i) (y i)) = 0 := by
        rw [Finset.sum_eq_single x1Star]
        · rw [Finset.sum_eq_single y1Star]
          · rw [thetaSrc_mkThetaTN, thetaSnk_mkThetaTN]
            have hK : snk1 y1Star = 0 := by
              simp only [snk1, y1Star, tallTarget] at hNotReach ⊢
              simp [hNotReach]
            rw [hK, mul_zero, zero_mul]
          · intro y _ hne
            have hEx : ∃ i : Fin m, (y i).val ≠ (x1Star i).val + 1 := by
              by_contra hall; push Not at hall; apply hne; funext i; apply Fin.ext
              simpa [x1Star, y1Star, tallTarget] using hall i
            rcases hEx with ⟨i₀, hi₀⟩
            have hZ : thetaArm T₁ i₀ (x1Star i₀) (y i₀) = 0 := by
              rw [thetaArm_mkThetaTN]; simp [arm1, hi₀]
            rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hZ, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x _ hne
          apply Finset.sum_eq_zero; intro y _
          have hS : thetaSrc T₁ x = 0 := by
            rw [thetaSrc_mkThetaTN]; simp only [src1, ite_eq_right_iff, one_ne_zero, imp_false]
            intro hall; apply hne; funext i; apply Fin.ext; exact hall i
          rw [hS, zero_mul, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hT0, hT1] at hVal
      exact one_ne_zero hVal
  · exact TwinLE.not_hyperTNEntailsK

/-- **HEADLINE THEOREM 1E (`oneSource_thetaM_sharp_ge_five`):**
For EVERY field `K` and EVERY arm count `m ≥ 5`, the uniform cutoff `3` for single-source
families on `thetaMArmInc m` is SHARP: there exists a single-source family `(U, Sinks)` on
`thetaMArmInc m` with NO separating twin of dimension `≤ 2` yet an explicit separating twin
of dimension `3`! -/
theorem oneSource_thetaM_sharp_ge_five (K : Type) [Field K] {m : ℕ} (hm : 5 ≤ m) :
    ∃ (U : Finset (Fin m)) (Sinks : Finset (Finset (Fin m))),
      ¬ TwinLE K (thetaMArmInc m) (oneSourcePrem U Sinks) 2 ∧
      TwinLE K (thetaMArmInc m) (oneSourcePrem U Sinks) 3 := by
  let emb : Fin 5 ↪ Fin m :=
    ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)⟩
  have hemb : ∀ i : Fin 5, (emb i).val = i.val := fun _ => rfl
  let extra : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => 5 ≤ i.val)
  let U : Finset (Fin m) := {emb 4}
  let Sinks : Finset (Finset (Fin m)) := theta5JumpSinks.image (fun M => M.map emb ∪ extra)
  refine ⟨U, Sinks, ?_, ?_⟩
  · -- Lower bound: fix any input `xExtra` on arms `i ≥ 5`, contract extra arms into the sink,
    -- and apply `theta5Jump_dim_le_two`!
    rintro ⟨Dom, _, _, hDim, T₀, T₁, hPrem, hSep⟩
    apply hSep; funext xEmp
    have hxEmp : xEmp = emptyLegAssign := funext fun l => nomatch l.2
    rw [hxEmp]
    by_cases hEmp : ∃ l : Fin m × Bool, IsEmpty (Dom l)
    · rcases hEmp with ⟨l₀, hl₀⟩
      rw [evalFullTNK_eq_zero_of_isEmpty_dom _ T₀ (thetaMArmInc_active m l₀) hl₀,
          evalFullTNK_eq_zero_of_isEmpty_dom _ T₁ (thetaMArmInc_active m l₀) hl₀]
    push Not at hEmp
    let eArm : (Fin 5 ⊕ ↥extra) ≃ Fin m :=
      { toFun := fun s => match s with
          | Sum.inl i => emb i
          | Sum.inr j => j.1
        invFun := fun i =>
          if h : i.val < 5 then Sum.inl ⟨i.val, h⟩
          else Sum.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩⟩
        left_inv := fun s => by
          rcases s with i | ⟨j, hj⟩
          · simp [hemb]
          · have hge : ¬ (j.val < 5) := by have := (Finset.mem_filter.mp hj).2; omega
            simp [hge]
        right_inv := fun i => by
          by_cases h : i.val < 5
          · simp only [h, ↓reduceDIte]; exact Fin.ext rfl
          · simp only [h, ↓reduceDIte] }
    let Dom5 : Fin 5 × Bool → Type := fun l => Dom (emb l.1, l.2)
    let combineL (x5 : ∀ i : Fin 5, Dom5 (i, false)) (xE : ∀ j : ↥extra, Dom (j.1, false)) :
        ∀ i : Fin m, Dom (i, false) := fun i =>
      if h : i.val < 5 then
        have hEq : (emb ⟨i.val, h⟩, false) = (i, false) := Prod.ext (Fin.ext rfl) rfl
        hEq ▸ x5 ⟨i.val, h⟩
      else xE ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩⟩
    let combineR (y5 : ∀ i : Fin 5, Dom5 (i, true)) (yE : ∀ j : ↥extra, Dom (j.1, true)) :
        ∀ i : Fin m, Dom (i, true) := fun i =>
      if h : i.val < 5 then
        have hEq : (emb ⟨i.val, h⟩, true) = (i, true) := Prod.ext (Fin.ext rfl) rfl
        hEq ▸ y5 ⟨i.val, h⟩
      else yE ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩⟩
    -- For each fixed `xE`, build a 5-arm model `T5 xE` whose full contraction is the `xE`-slice!
    let T5 (T : ∀ e : Fin (m + 2), HNTensorK K Dom (thetaMArmInc m e))
        (xE : ∀ j : ↥extra, Dom (j.1, false)) :
        ∀ e : Fin 7, HNTensorK K Dom5 (thetaMArmInc 5 e) :=
      mkThetaTN
        (fun x5 => thetaSrc T (combineL x5 xE))
        (fun y5 => ∑ yE : (∀ j : ↥extra, Dom (j.1, true)),
          thetaSnk T (combineR y5 yE) * ∏ j : ↥extra, thetaArm T j.1 (xE j) (yE j))
        (fun i a b => thetaArm T (emb i) a b)
    have hFullSlice : ∀ (T : ∀ e : Fin (m + 2), HNTensorK K Dom (thetaMArmInc m e)),
        evalFullTNK (thetaMArmInc m) T ∅ emptyLegAssign =
          ∑ xE : (∀ j : ↥extra, Dom (j.1, false)),
            evalFullTNK (thetaMArmInc 5) (T5 T xE) ∅ emptyLegAssign := by
      intro T
      rw [evalFullTNK_thetaMArm]
      let eIn : ((∀ i : Fin 5, Dom5 (i, false)) × (∀ j : ↥extra, Dom (j.1, false))) ≃
          (∀ i : Fin m, Dom (i, false)) :=
        { toFun := fun p => combineL p.1 p.2
          invFun := fun x => (fun i => x (emb i), fun j => x j.1)
          left_inv := fun ⟨x5, xE⟩ => Prod.ext
            (funext fun i => by simp only [combineL, hemb, Fin.is_lt, ↓reduceDIte]; rfl)
            (funext fun ⟨j, hj⟩ => by
              have hge : ¬ (j.val < 5) := by have := (Finset.mem_filter.mp hj).2; omega
              simp [combineL, hge])
          right_inv := fun x => funext fun i => by
            by_cases h : i.val < 5
            · have hEq : emb ⟨i.val, h⟩ = i := Fin.ext rfl
              simp only [combineL, h, ↓reduceDIte]; cases hEq; rfl
            · simp [combineL, h] }
      let eOut : ((∀ i : Fin 5, Dom5 (i, true)) × (∀ j : ↥extra, Dom (j.1, true))) ≃
          (∀ i : Fin m, Dom (i, true)) :=
        { toFun := fun p => combineR p.1 p.2
          invFun := fun y => (fun i => y (emb i), fun j => y j.1)
          left_inv := fun ⟨y5, yE⟩ => Prod.ext
            (funext fun i => by simp only [combineR, hemb, Fin.is_lt, ↓reduceDIte]; rfl)
            (funext fun ⟨j, hj⟩ => by
              have hge : ¬ (j.val < 5) := by have := (Finset.mem_filter.mp hj).2; omega
              simp [combineR, hge])
          right_inv := fun y => funext fun i => by
            by_cases h : i.val < 5
            · have hEq : emb ⟨i.val, h⟩ = i := Fin.ext rfl
              simp only [combineR, h, ↓reduceDIte]; cases hEq; rfl
            · simp [combineR, h] }
      rw [← Equiv.sum_comp eIn, Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro xE _
      rw [evalFullTNK_thetaMArm]
      apply Finset.sum_congr rfl; intro x5 _
      rw [← Equiv.sum_comp eOut, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro y5 _
      dsimp only [T5]
      rw [thetaSrc_mkThetaTN, thetaSnk_mkThetaTN]
      simp_rw [thetaArm_mkThetaTN, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro yE _
      have hProd : (∏ i : Fin m, thetaArm T i (combineL x5 xE i) (combineR y5 yE i)) =
          (∏ i : Fin 5, thetaArm T (emb i) (x5 i) (y5 i)) *
          (∏ j : ↥extra, thetaArm T j.1 (xE j) (yE j)) := by
        rw [← Equiv.prod_comp eArm, Fintype.prod_sum_type]
        apply congrArg₂ (· * ·)
        · apply Finset.prod_congr rfl; intro i _
          dsimp only [eArm, Equiv.coe_fn_mk]
          simp only [combineL, combineR, hemb, Fin.is_lt, ↓reduceDIte]; rfl
        · apply Finset.prod_congr rfl; intro ⟨j, hj⟩ _
          have hge : ¬ (j.val < 5) := by have := (Finset.mem_filter.mp hj).2; omega
          simp [eArm, combineL, combineR, hge]
      dsimp only [eIn, eOut, Equiv.coe_fn_mk]
      rw [hProd]; ring
    rw [hFullSlice T₀, hFullSlice T₁]
    apply Finset.sum_congr rfl; intro xE _
    -- Apply `theta5Jump_dim_le_two` to `T5 T₀ xE` and `T5 T₁ xE`!
    have hEq5 := congrFun (theta5Jump_dim_le_two K Dom5 (hDim (emb 4, true)) (T5 T₀ xE) (T5 T₁ xE) ?_)
      emptyLegAssign
    · exact hEq5
    · intro A hA
      simp only [theta5JumpPrem, oneSourcePrem, Finset.mem_insert, Finset.mem_image] at hA
      rcases hA with rfl | ⟨M, hM, rfl⟩
      · funext b
        have hSrc := congrFun (hPrem (sourceScope U) (Finset.mem_insert_self _ _))
          (sourceBdryOf U
            (combineL (fun i => if h : i = 4 then h.symm ▸ (hEmp (emb 4, false)).some
              else b ⟨(i, false), (mem_boundaryLegs_sourceScope {4} (i, false)).mpr (by simp [h])⟩) xE)
            (combineR (fun i => if h : i = 4 then
              h.symm ▸ b ⟨(4, true), (mem_boundaryLegs_sourceScope {4} (4, true)).mpr (by simp)⟩
              else (hEmp (emb i, true)).some) (fun j => (hEmp (j.1, true)).some)))
        rw [evalSubTNK_thetaMArm_sourceScope, evalSubTNK_thetaMArm_sourceScope]
        rw [evalSubTNK_sourceScope_sourceBdryOf, evalSubTNK_sourceScope_sourceBdryOf] at hSrc
        let e4 : ↥({4} : Finset (Fin 5)) ≃ ↥U :=
          { toFun := fun i => ⟨emb i.1, by simp [U, Finset.mem_singleton.mp i.2]⟩
            invFun := fun i => ⟨4, Finset.mem_singleton_self 4⟩
            left_inv := fun ⟨i, hi⟩ => Subtype.ext (Finset.mem_singleton.mp hi).symm
            right_inv := fun ⟨i, hi⟩ => Subtype.ext (Finset.mem_singleton.mp hi).symm }
        let eW : (∀ i : ↥({4} : Finset (Fin 5)), Dom5 (i.1, false)) ≃
            (∀ j : ↥U, Dom (j.1, false)) :=
          { toFun := fun w j => (Finset.mem_singleton.mp j.2).symm ▸ w ⟨4, Finset.mem_singleton_self 4⟩
            invFun := fun w i => (Finset.mem_singleton.mp i.2).symm ▸ w ⟨emb 4, Finset.mem_singleton_self _⟩
            left_inv := fun w => funext fun ⟨i, hi⟩ => by
              have h4 : i = 4 := Finset.mem_singleton.mp hi; subst h4; rfl
            right_inv := fun w => funext fun ⟨j, hj⟩ => by
              have h4 : j = emb 4 := Finset.mem_singleton.mp hj; subst h4; rfl }
        rw [← Equiv.sum_comp eW, ← Equiv.sum_comp eW] at hSrc
        have hMatch : ∀ (T : ∀ e : Fin (m + 2), HNTensorK K Dom (thetaMArmInc m e))
            (w : ∀ i : ↥({4} : Finset (Fin 5)), Dom5 (i.1, false)),
            thetaSrc (T5 T xE) (fun i => if h : i ∈ ({4} : Finset (Fin 5)) then w ⟨i, h⟩
              else b ⟨(i, false), (mem_boundaryLegs_sourceScope {4} (i, false)).mpr (by simp [h])⟩) *
            (∏ i : ↥({4} : Finset (Fin 5)), thetaArm (T5 T xE) i.1 (w i)
              (b ⟨(i.1, true), (mem_boundaryLegs_sourceScope {4} (i.1, true)).mpr (by simp [i.2])⟩)) =
            thetaSrc T (fun i => if h : i ∈ U then eW w ⟨i, h⟩
              else combineL (fun j => if hj : j = 4 then hj.symm ▸ (hEmp (emb 4, false)).some
                else b ⟨(j, false), (mem_boundaryLegs_sourceScope {4} (j, false)).mpr (by simp [hj])⟩) xE i) *
            (∏ i : ↥U, thetaArm T i.1 (eW w i)
              (combineR (fun j => if hj : j = 4 then
                hj.symm ▸ b ⟨(4, true), (mem_boundaryLegs_sourceScope {4} (4, true)).mpr (by simp)⟩
                else (hEmp (emb j, true)).some) (fun j => (hEmp (j.1, true)).some) i.1)) := by
          intro T w
          rw [thetaSrc_mkThetaTN]
          apply congrArg₂ (· * ·)
          · apply congrArg (thetaSrc T); funext i
            by_cases hi4 : i = emb 4
            · subst hi4
              have hInU : emb 4 ∈ U := Finset.mem_singleton_self _
              have h4lt : (emb 4).val < 5 := by rw [hemb]; decide
              simp only [combineL, h4lt, hInU, ↓reduceDIte, eW, Equiv.coe_fn_mk]
              have hEq4 : (⟨(emb 4).val, h4lt⟩ : Fin 5) = 4 := Fin.ext rfl
              simp only [hEq4, Finset.mem_singleton_self, ↓reduceDIte]; rfl
            · have hNU : i ∉ U := fun h => hi4 (Finset.mem_singleton.mp h)
              by_cases hi : i.val < 5
              · have hj4 : (⟨i.val, hi⟩ : Fin 5) ≠ 4 := fun h =>
                  hi4 (Fin.ext ((congrArg (Fin.val : Fin 5 → ℕ) h).trans (hemb 4).symm))
                simp only [combineL, hi, hNU, hj4, Finset.mem_singleton, ↓reduceDIte]
              · simp only [combineL, hi, hNU, ↓reduceDIte]
          · rw [← Equiv.prod_comp e4]
            apply Finset.prod_congr rfl; intro ⟨i, hi⟩ _
            have h4 : i = 4 := Finset.mem_singleton.mp hi; subst h4
            rw [thetaArm_mkThetaTN]
            have h4lt : (emb 4).val < 5 := by rw [hemb]; decide
            have hEq4 : (⟨(emb 4).val, h4lt⟩ : Fin 5) = 4 := Fin.ext rfl
            dsimp only [e4, eW, Equiv.coe_fn_mk, combineR]
            simp only [h4lt, hEq4, ↓reduceDIte]
            congr 1
        simp_rw [hMatch]
        exact hSrc
      · -- Sink scope `M ∈ theta5JumpSinks`, lifted to `M' := M.map emb ∪ extra ∈ Sinks`!
        funext b
        let M' : Finset (Fin m) := M.map emb ∪ extra
        have hM' : M' ∈ Sinks := Finset.mem_image_of_mem _ hM
        have hSnk := congrFun (hPrem (sinkScope M')
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem sinkScope hM')))
          (sinkBdryOf M'
            (combineL (fun i => if h : i ∈ M then
              b ⟨(i, false), (mem_boundaryLegs_sinkScope M (i, false)).mpr (by simp [h])⟩
              else (hEmp (emb i, false)).some) xE)
            (combineR (fun i => if h : i ∈ M then (hEmp (emb i, true)).some
              else b ⟨(i, true), (mem_boundaryLegs_sinkScope M (i, true)).mpr (by simp [h])⟩)
              (fun j => (hEmp (j.1, true)).some)))
        rw [evalSubTNK_thetaMArm_sinkScope, evalSubTNK_thetaMArm_sinkScope]
        rw [evalSubTNK_sinkScope_sinkBdryOf, evalSubTNK_sinkScope_sinkBdryOf] at hSnk
        let eM' : (↥M ⊕ ↥extra) ≃ ↥M' :=
          { toFun := fun s => match s with
              | Sum.inl i => ⟨emb i.1, Finset.mem_union_left _ (Finset.mem_map_of_mem emb i.2)⟩
              | Sum.inr j => ⟨j.1, Finset.mem_union_right _ j.2⟩
            invFun := fun i =>
              if h : i.1.val < 5 then
                Sum.inl ⟨⟨i.1.val, h⟩, by
                  rcases Finset.mem_union.mp i.2 with hm' | he'
                  · rcases Finset.mem_map.mp hm' with ⟨j, hj, hje⟩
                    have : (⟨i.1.val, h⟩ : Fin 5) = j := Fin.ext (congrArg (Fin.val : Fin m → ℕ) hje.symm)
                    exact this.symm ▸ hj
                  · have := (Finset.mem_filter.mp he').2; omega⟩
              else Sum.inr ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
            left_inv := fun s => by
              rcases s with ⟨i, hi⟩ | ⟨j, hj⟩
              · simp [hemb]
              · have hge : ¬ (j.val < 5) := by have := (Finset.mem_filter.mp hj).2; omega
                simp [hge]
            right_inv := fun ⟨i, hi⟩ => by
              by_cases h : i.val < 5
              · simp only [h, ↓reduceDIte]; apply Subtype.ext; apply Fin.ext; rfl
              · simp only [h, ↓reduceDIte] }
        let eWM : ((∀ i : ↥M, Dom5 (i.1, true)) × (∀ j : ↥extra, Dom (j.1, true))) ≃
            (∀ i : ↥M', Dom (i.1, true)) :=
          { toFun := fun ⟨w5, wE⟩ i =>
              if h : i.1.val < 5 then
                have hEq : (emb ⟨i.1.val, h⟩, true) = (i.1, true) := Prod.ext (Fin.ext rfl) rfl
                hEq ▸ w5 ⟨⟨i.1.val, h⟩, by
                  rcases Finset.mem_union.mp i.2 with hm' | he'
                  · rcases Finset.mem_map.mp hm' with ⟨j, hj, hje⟩
                    have : (⟨i.1.val, h⟩ : Fin 5) = j := Fin.ext (congrArg (Fin.val : Fin m → ℕ) hje.symm)
                    exact this.symm ▸ hj
                  · have := (Finset.mem_filter.mp he').2; omega⟩
              else wE ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
            invFun := fun w =>
              (fun i => w ⟨emb i.1, Finset.mem_union_left _ (Finset.mem_map_of_mem emb i.2)⟩,
               fun j => w ⟨j.1, Finset.mem_union_right _ j.2⟩)
            left_inv := fun ⟨w5, wE⟩ => Prod.ext
              (funext fun ⟨i, hi⟩ => by simp only [hemb, Fin.is_lt, ↓reduceDIte]; rfl)
              (funext fun ⟨j, hj⟩ => by
                have hge : ¬ (j.val < 5) := by have := (Finset.mem_filter.mp hj).2; omega
                simp [hge])
            right_inv := fun w => funext fun ⟨i, hi⟩ => by
              by_cases h : i.val < 5
              · have hEq : emb ⟨i.val, h⟩ = i := Fin.ext rfl
                simp only [h, ↓reduceDIte]
                cases hEq; rfl
              · simp [h] }
        have hMatch : ∀ (T : ∀ e : Fin (m + 2), HNTensorK K Dom (thetaMArmInc m e)),
            (∑ w5 : (∀ i : ↥M, Dom5 (i.1, true)),
              thetaSnk (T5 T xE) (fun i => if h : i ∈ M then w5 ⟨i, h⟩
                else b ⟨(i, true), (mem_boundaryLegs_sinkScope M (i, true)).mpr (by simp [h])⟩) *
              ∏ i : ↥M, thetaArm (T5 T xE) i.1
                (b ⟨(i.1, false), (mem_boundaryLegs_sinkScope M (i.1, false)).mpr (by simp [i.2])⟩) (w5 i)) =
            (∑ wM : (∀ i : ↥M', Dom (i.1, true)),
              thetaSnk T (fun i => if h : i ∈ M' then wM ⟨i, h⟩
                else combineR (fun j => if hj : j ∈ M then (hEmp (emb j, true)).some
                  else b ⟨(j, true), (mem_boundaryLegs_sinkScope M (j, true)).mpr (by simp [hj])⟩)
                  (fun j => (hEmp (j.1, true)).some) i) *
              ∏ i : ↥M', thetaArm T i.1
                (combineL (fun j => if hj : j ∈ M then
                  b ⟨(j, false), (mem_boundaryLegs_sinkScope M (j, false)).mpr (by simp [hj])⟩
                  else (hEmp (emb j, false)).some) xE i.1) (wM i)) := by
          intro T
          rw [← Equiv.sum_comp eWM, Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro w5 _
          rw [thetaSnk_mkThetaTN, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro wE _
          have hSnkEq : combineR (fun i => if h : i ∈ M then w5 ⟨i, h⟩
              else b ⟨(i, true), (mem_boundaryLegs_sinkScope M (i, true)).mpr (by simp [h])⟩) wE =
              fun i => if h : i ∈ M' then eWM (w5, wE) ⟨i, h⟩
              else combineR (fun j => if hj : j ∈ M then (hEmp (emb j, true)).some
                else b ⟨(j, true), (mem_boundaryLegs_sinkScope M (j, true)).mpr (by simp [hj])⟩)
                (fun j => (hEmp (j.1, true)).some) i := by
            funext i
            by_cases hi : i.val < 5
            · by_cases hjM : (⟨i.val, hi⟩ : Fin 5) ∈ M
              · have hInM' : i ∈ M' := Finset.mem_union_left _
                  (Finset.mem_map.mpr ⟨⟨i.val, hi⟩, hjM, Fin.ext rfl⟩)
                simp only [combineR, hi, hjM, hInM', ↓reduceDIte, eWM, Equiv.coe_fn_mk]
              · have hNotM' : i ∉ M' := by
                  intro h; rcases Finset.mem_union.mp h with hm' | he'
                  · rcases Finset.mem_map.mp hm' with ⟨k, hk, hke⟩
                    have hkEq : (⟨i.val, hi⟩ : Fin 5) = k :=
                      Fin.ext (congrArg (Fin.val : Fin m → ℕ) hke.symm)
                    exact hjM (hkEq.symm ▸ hk)
                  · have := (Finset.mem_filter.mp he').2; omega
                simp only [combineR, hi, hjM, hNotM', ↓reduceDIte]
            · have hInE : i ∈ extra := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
              have hInM' : i ∈ M' := Finset.mem_union_right _ hInE
              simp only [combineR, hi, hInM', ↓reduceDIte, eWM, Equiv.coe_fn_mk]
          rw [hSnkEq, ← Equiv.prod_comp eM', Fintype.prod_sum_type]
          have hP5 : (∏ i : ↥M, thetaArm (T5 T xE) i.1
              (b ⟨(i.1, false), (mem_boundaryLegs_sinkScope M (i.1, false)).mpr (by simp [i.2])⟩) (w5 i)) =
              ∏ i : ↥M, thetaArm T (eM' (Sum.inl i)).1
                (combineL (fun j => if hj : j ∈ M then
                  b ⟨(j, false), (mem_boundaryLegs_sinkScope M (j, false)).mpr (by simp [hj])⟩
                  else (hEmp (emb j, false)).some) xE (eM' (Sum.inl i)).1)
                (eWM (w5, wE) (eM' (Sum.inl i))) := by
            apply Finset.prod_congr rfl; intro i _
            rw [thetaArm_mkThetaTN]
            dsimp only [eM', eWM, Equiv.coe_fn_mk, combineL]
            simp only [hemb, i.1.isLt, Fin.eta, i.2, ↓reduceDIte]; rfl
          have hPE : (∏ j : ↥extra, thetaArm T j.1 (xE j) (wE j)) =
              ∏ j : ↥extra, thetaArm T (eM' (Sum.inr j)).1
                (combineL (fun k => if hk : k ∈ M then
                  b ⟨(k, false), (mem_boundaryLegs_sinkScope M (k, false)).mpr (by simp [hk])⟩
                  else (hEmp (emb k, false)).some) xE (eM' (Sum.inr j)).1)
                (eWM (w5, wE) (eM' (Sum.inr j))) := by
            apply Finset.prod_congr rfl; intro ⟨j, hj⟩ _
            have hge : ¬ (j.val < 5) := by have := (Finset.mem_filter.mp hj).2; omega
            simp [eM', combineL, hge, eWM]
          rw [hP5, hPE]; ring
        rw [hMatch T₀, hMatch T₁]
        exact hSnk
  · -- Upper bound (`TwinLE K (thetaMArmInc m) (oneSourcePrem U Sinks) 3`):
    -- By `oneSource_thetaM_cutoff_three` and `oneSource_tallGrid_entails_iff`, it suffices to show
    -- `tallTarget U false` cannot reach `tallTarget U true` in the tall-grid graph `tallSinkAdj U Sinks`.
    rw [← oneSource_thetaM_cutoff_three, oneSource_tallGrid_entails_iff]
    intro hReach
    have hMemU : ∀ i : Fin 5, emb i ∈ U ↔ i = 4 := fun i => by
      simp [U, emb.injective.eq_iff]
    let proj (p : TallGrid U) : ∀ i : Fin 5, Fin (if i = 4 then 3 else 2) := fun i =>
      ⟨(p (emb i)).val, by
        have hlt := (p (emb i)).isLt
        by_cases h4 : i = 4
        · have hu : emb i ∈ U := (hMemU i).mpr h4
          simp only [hu, ↓reduceIte] at hlt; simp only [h4, ↓reduceIte]; exact hlt
        · have hu : emb i ∉ U := mt (hMemU i).mp h4
          simp only [hu, ↓reduceIte] at hlt; simp only [h4, ↓reduceIte]; exact hlt⟩
    let inv (v : Bool × TallGrid U) : Bool := theta5JumpSnkBool v.1 (proj v.2)
    have hEdge : ∀ {a b : Bool × TallGrid U}, tallSinkAdj U Sinks a b → inv a = inv b := by
      have hDir : ∀ (p q : TallGrid U) (M' : Finset (Fin m)), M' ∈ Sinks →
          (∀ i : Fin m, (q i).val = (p i).val + if i ∈ M' then 1 else 0) →
          inv (false, p) = inv (true, q) := by
        intro p q M' hM' hpq
        rcases Finset.mem_image.mp hM' with ⟨M, hM, rfl⟩
        have hMemM : ∀ i : Fin 5, emb i ∈ M.map emb ∪ extra ↔ i ∈ M := by
          intro i
          simp only [Finset.mem_union, Finset.mem_map, extra, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro (⟨j, hj, hje⟩ | hge)
            · exact emb.injective hje ▸ hj
            · rw [hemb] at hge; omega
          · intro hi; exact Or.inl ⟨i, hi, rfl⟩
        have hRel : ∀ i : Fin 5, (proj q i).val = (proj p i).val + if i ∈ M then 1 else 0 := by
          intro i
          dsimp only [proj]
          rw [hpq (emb i)]; simp only [hMemM i]
        have hLt : ∀ i : Fin 5, i ∈ M → (proj p i).val + 1 < if i = 4 then 3 else 2 := by
          intro i hi
          have hlt := (proj q i).isLt
          have hr := hRel i
          simp only [hi, ↓reduceIte] at hr
          omega
        dsimp only [inv, theta5JumpSnkBool]
        rw [hRel 0, hRel 1, hRel 2, hRel 3, hRel 4]
        have hCheck : ∀ M0 ∈ theta5JumpSinks,
            ∀ (a b c e : Fin 2) (j : Fin 3),
              ((0 : Fin 5) ∈ M0 → a.val = 0) →
              ((1 : Fin 5) ∈ M0 → b.val = 0) →
              ((2 : Fin 5) ∈ M0 → c.val = 0) →
              ((3 : Fin 5) ∈ M0 → e.val = 0) →
              ((4 : Fin 5) ∈ M0 → j.val < 2) →
              theta5JumpSnkBoolMJ false (a.val + 2 * b.val + 4 * c.val + 8 * e.val) j.val =
                theta5JumpSnkBoolMJ true
                  ((a.val + if (0 : Fin 5) ∈ M0 then 1 else 0) +
                   2 * (b.val + if (1 : Fin 5) ∈ M0 then 1 else 0) +
                   4 * (c.val + if (2 : Fin 5) ∈ M0 then 1 else 0) +
                   8 * (e.val + if (3 : Fin 5) ∈ M0 then 1 else 0))
                  (j.val + if (4 : Fin 5) ∈ M0 then 1 else 0) := by
          decide
        exact hCheck M hM (proj p 0) (proj p 1) (proj p 2) (proj p 3) (proj p 4)
          (fun h => by have := hLt 0 h; simp only [show (0 : Fin 5) ≠ 4 by decide, ↓reduceIte] at this; omega)
          (fun h => by have := hLt 1 h; simp only [show (1 : Fin 5) ≠ 4 by decide, ↓reduceIte] at this; omega)
          (fun h => by have := hLt 2 h; simp only [show (2 : Fin 5) ≠ 4 by decide, ↓reduceIte] at this; omega)
          (fun h => by have := hLt 3 h; simp only [show (3 : Fin 5) ≠ 4 by decide, ↓reduceIte] at this; omega)
          (fun h => by have := hLt 4 h; simp only [↓reduceIte] at this; omega)
      rintro ⟨b1, p1⟩ ⟨b2, p2⟩ (⟨h1, h2, M', hM', hpq⟩ | ⟨h1, h2, M', hM', hpq⟩)
      · subst h1; subst h2; exact hDir p1 p2 M' hM' hpq
      · subst h1; subst h2; exact (hDir p2 p1 M' hM' hpq).symm
    have hInvEq : inv (tallTarget U false) = inv (tallTarget U true) := by
      have hGen : ∀ {x y : Bool × TallGrid U},
          Relation.ReflTransGen (tallSinkAdj U Sinks) x y → inv x = inv y := by
        intro x y hxy
        induction hxy with
        | refl => rfl
        | tail _ hStep ih => exact ih.trans (hEdge hStep)
      exact hGen hReach
    have hInv0 : inv (tallTarget U false) = true := by
      have hP0 : proj (tallTarget U false).2 =
          fun i : Fin 5 => ⟨if i = 4 then 1 else 0, by by_cases h : i = 4 <;> simp [h]⟩ := by
        funext i; apply Fin.ext
        by_cases h4 : i = 4
        · subst h4; simp [proj, tallTarget, U]
        · have hu : emb i ∉ U := mt (hMemU i).mp h4
          simp [proj, tallTarget, h4, hu]
      dsimp only [inv]
      rw [hP0]
      change theta5JumpSnkBool false (fun i : Fin 5 => ⟨if i = 4 then 1 else 0, by by_cases h : i = 4 <;> simp [h]⟩) = true
      decide
    have hInv1 : inv (tallTarget U true) = false := by
      have hP1 : proj (tallTarget U true).2 =
          fun i : Fin 5 => ⟨1, by by_cases h : i = 4 <;> simp [h]⟩ := by
        funext i; apply Fin.ext; simp [proj, tallTarget]
      dsimp only [inv]
      rw [hP1]
      change theta5JumpSnkBool true (fun i : Fin 5 => ⟨1, by by_cases h : i = 4 <;> simp [h]⟩) = false
      decide
    rw [hInv0, hInv1] at hInvEq
    exact Bool.noConfusion hInvEq

end Part1SharpFiveAndOneSource

/-! ==========================================================================
## Part 2 — Integer-Lattice Failure at 4 Arms (`15b-theta4.md`)
========================================================================== -/

section Part2Theta4LatticeFailure

/-- The 5 sink masks of the 4-arm integer-lattice counterexample (bits `0=a, 1=b, 2=c, 3=d`):
codes `14 = bcd`, `13 = acd`, `11 = abd`, `6 = bc`, `1 = a`. -/
def theta4CounterSinks : Finset (Finset (Fin 4)) :=
  {{1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {1, 2}, {0}}

/-- The 6 connected exact-boundary premises on `thetaMArmInc 4` (`Θ(2,2,2,2)`):
source singleton `{0}` and the 5 sink scopes. -/
def theta4CounterPrem : Finset (Finset (Fin 6)) :=
  oneSourcePrem ∅ theta4CounterSinks

/-- **HEADLINE THEOREM 2A (`theta4_insideLattice`):**
`1_univ` belongs to the integer row lattice of `theta4CounterPrem`:
`r_h - r_{bcd} + r_{acd} + r_{abd} + r_{bc} - r_a = (1, 1, 1, 1, 1, 1)`. -/
theorem theta4_insideLattice : InIntRowLattice theta4CounterPrem := by
  let c : Finset (Fin 6) → ℤ := fun A =>
    if A = sourceScope ∅ then 1
    else if A = sinkScope {1, 2, 3} then -1
    else if A = sinkScope {0, 2, 3} then 1
    else if A = sinkScope {0, 1, 3} then 1
    else if A = sinkScope {1, 2} then 1
    else if A = sinkScope {0} then -1
    else 0
  refine ⟨c, fun e => ?_⟩
  fin_cases e <;> decide

/-- **HEADLINE THEOREM 2B (`theta4_not_twinLE_one`):**
Over **EVERY** field `K` (in particular `ℝ` and `ℂ`), `theta4CounterPrem` admits NO `d ≤ 1`
separating twin! -/
theorem theta4_not_twinLE_one (K : Type) [Field K] :
    ¬ TwinLE K (thetaMArmInc 4) theta4CounterPrem 1 :=
  not_twinLE_one_of_intRowLattice (thetaMArmInc_active 4) theta4_insideLattice

/-- Boolean sink supports for the explicit `d = 2` separating twin on `theta4CounterPrem`:
`Y₀ = {0, 8, 10, 12}` and `Y₁ = {1, 6, 9, 11, 13, 14}`. -/
private def theta4SnkBool (world : Bool) (y : ∀ _ : Fin 4, Fin 2) : Bool :=
  let m : ℕ := (y 0).val + 2 * (y 1).val + 4 * (y 2).val + 8 * (y 3).val
  match world with
  | false => m == 0 || m == 8 || m == 10 || m == 12
  | true => m == 1 || m == 6 || m == 9 || m == 11 || m == 13 || m == 14

/-- **HEADLINE THEOREM 2C (`theta4_twin_two`):**
Explicit `0/1` separating twin of wire dimension `≤ 2` on `theta4CounterPrem` over **ANY**
field `K` (in particular `ℚ`, `ℝ`, `ℂ`), with full targets `1 ≠ 0`! -/
theorem theta4_twin_two (K : Type) [Field K] :
    TwinLE K (thetaMArmInc 4) theta4CounterPrem 2 := by
  let Dom : Fin 4 × Bool → Type := fun l => Fin (if l.2 then 2 else 1)
  have hDim : ∀ l : Fin 4 × Bool, Fintype.card (Dom l) ≤ 2 := by
    intro ⟨_, b⟩; cases b <;> simp [Dom]
  let src : (∀ i : Fin 4, Dom (i, false)) → K := fun _ => 1
  let snk0 : (∀ i : Fin 4, Dom (i, true)) → K := fun y => if theta4SnkBool false y then 1 else 0
  let snk1 : (∀ i : Fin 4, Dom (i, true)) → K := fun y => if theta4SnkBool true y then 1 else 0
  let arm0 : ∀ i : Fin 4, Dom (i, false) → Dom (i, true) → K := fun _ _ b => if b.val = 0 then 1 else 0
  let arm1 : ∀ i : Fin 4, Dom (i, false) → Dom (i, true) → K := fun _ _ b => if b.val = 1 then 1 else 0
  let T₀ := mkThetaTN src snk0 arm0
  let T₁ := mkThetaTN src snk1 arm1
  refine ⟨Dom, inferInstance, inferInstance, hDim, T₀, T₁, ?_, ?_⟩
  · intro A hA
    simp only [theta4CounterPrem, oneSourcePrem, Finset.mem_insert, Finset.mem_image] at hA
    rcases hA with rfl | ⟨M, hM, rfl⟩
    · -- Source singleton `{0}`: both equal `1`.
      funext b
      rw [evalSubTNK_thetaMArm_sourceScope, evalSubTNK_thetaMArm_sourceScope]
      simp
      dsimp only [T₀, T₁]
      rw [thetaSrc_mkThetaTN, thetaSrc_mkThetaTN]
    · -- Sink scope `M ∈ theta4CounterSinks`.
      funext b
      rw [evalSubTNK_thetaMArm_sinkScope, evalSubTNK_thetaMArm_sinkScope]
      let p0 : ∀ i : Fin 4, Fin 2 := fun i =>
        if h : i ∈ M then 0
        else b ⟨(i, true), (mem_boundaryLegs_sinkScope M (i, true)).mpr (by simp [h])⟩
      let p1 : ∀ i : Fin 4, Fin 2 := fun i =>
        if h : i ∈ M then 1
        else b ⟨(i, true), (mem_boundaryLegs_sinkScope M (i, true)).mpr (by simp [h])⟩
      have hEval0 : (∑ w : (∀ i : ↥M, Dom (i.1, true)),
          thetaSnk T₀ (fun i => if h : i ∈ M then w ⟨i, h⟩
            else b ⟨(i, true), (mem_boundaryLegs_sinkScope M (i, true)).mpr (by simp [h])⟩) *
          ∏ i : ↥M, thetaArm T₀ i.1
            (b ⟨(i.1, false), (mem_boundaryLegs_sinkScope M (i.1, false)).mpr (by simp [i.2])⟩) (w i)) =
          snk0 p0 := by
        rw [Finset.sum_eq_single (fun i : ↥M => (0 : Dom (i.1, true)))]
        · have hEqP : (fun i : Fin 4 => if h : i ∈ M then (0 : Fin 2)
              else b ⟨(i, true), (mem_boundaryLegs_sinkScope M (i, true)).mpr (by simp [h])⟩) = p0 := by
            funext i; by_cases hi : i ∈ M <;> simp [hi, p0]
          rw [thetaSnk_mkThetaTN, hEqP]
          have hP1 : (∏ i : ↥M, thetaArm T₀ i.1
              (b ⟨(i.1, false), (mem_boundaryLegs_sinkScope M (i.1, false)).mpr (by simp [i.2])⟩) 0) = 1 := by
            apply Finset.prod_eq_one; intro i _; rw [thetaArm_mkThetaTN]; simp [arm0]
          rw [hP1, mul_one]
        · intro w _ hne
          have hEx : ∃ i : ↥M, (w i).val ≠ 0 := by
            by_contra hall; push Not at hall; apply hne; funext i; exact Fin.ext (hall i)
          rcases hEx with ⟨i₀, hi₀⟩
          have hZ : thetaArm T₀ i₀.1
              (b ⟨(i₀.1, false), (mem_boundaryLegs_sinkScope M (i₀.1, false)).mpr (by simp [i₀.2])⟩) (w i₀) = 0 := by
            rw [thetaArm_mkThetaTN]; simp only [arm0, hi₀, ↓reduceIte]
          rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hZ, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hEval1 : (∑ w : (∀ i : ↥M, Dom (i.1, true)),
          thetaSnk T₁ (fun i => if h : i ∈ M then w ⟨i, h⟩
            else b ⟨(i, true), (mem_boundaryLegs_sinkScope M (i, true)).mpr (by simp [h])⟩) *
          ∏ i : ↥M, thetaArm T₁ i.1
            (b ⟨(i.1, false), (mem_boundaryLegs_sinkScope M (i.1, false)).mpr (by simp [i.2])⟩) (w i)) =
          snk1 p1 := by
        rw [Finset.sum_eq_single (fun i : ↥M => (1 : Dom (i.1, true)))]
        · have hEqP : (fun i : Fin 4 => if h : i ∈ M then (1 : Fin 2)
              else b ⟨(i, true), (mem_boundaryLegs_sinkScope M (i, true)).mpr (by simp [h])⟩) = p1 := by
            funext i; by_cases hi : i ∈ M <;> simp [hi, p1]
          rw [thetaSnk_mkThetaTN, hEqP]
          have hP1 : (∏ i : ↥M, thetaArm T₁ i.1
              (b ⟨(i.1, false), (mem_boundaryLegs_sinkScope M (i.1, false)).mpr (by simp [i.2])⟩) 1) = 1 := by
            apply Finset.prod_eq_one; intro i _; rw [thetaArm_mkThetaTN]; simp [arm1]
          rw [hP1, mul_one]
        · intro w _ hne
          have hEx : ∃ i : ↥M, (w i).val ≠ 1 := by
            by_contra hall; push Not at hall; apply hne; funext i; exact Fin.ext (hall i)
          rcases hEx with ⟨i₀, hi₀⟩
          have hZ : thetaArm T₁ i₀.1
              (b ⟨(i₀.1, false), (mem_boundaryLegs_sinkScope M (i₀.1, false)).mpr (by simp [i₀.2])⟩) (w i₀) = 0 := by
            rw [thetaArm_mkThetaTN]; simp only [arm1, hi₀, ↓reduceIte]
          rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hZ, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hEval0, hEval1]
      dsimp only [snk0, snk1]
      have hRel : ∀ i : Fin 4, (p1 i).val = (p0 i).val + if i ∈ M then 1 else 0 := by
        intro i; by_cases hi : i ∈ M <;> simp [p0, p1, hi]
      have hLt : ∀ i : Fin 4, i ∈ M → (p0 i).val = 0 := by
        intro i hi; simp [p0, hi]
      have hCheck : ∀ M' ∈ theta4CounterSinks,
          ∀ (q0 : Fin 4 → Fin 2), (∀ i : Fin 4, i ∈ M' → (q0 i).val = 0) →
            theta4SnkBool false q0 =
              theta4SnkBool true (fun i => if i ∈ M' then 1 else q0 i) := by
        decide
      have hp1Eq : p1 = fun i => if i ∈ M then 1 else p0 i := by
        funext i; apply Fin.ext
        by_cases hi : i ∈ M
        · simp [p1, hi]
        · simpa [hi] using hRel i
      rw [hp1Eq, hCheck M hM p0 hLt]
  · intro hEq
    have hVal := congrFun hEq emptyLegAssign
    rw [evalFullTNK_thetaMArm, evalFullTNK_thetaMArm] at hVal
    have hT0 : (∑ x : (∀ i : Fin 4, Dom (i, false)), ∑ y : (∀ i : Fin 4, Dom (i, true)),
        thetaSrc T₀ x * thetaSnk T₀ y * ∏ i : Fin 4, thetaArm T₀ i (x i) (y i)) = 1 := by
      rw [Finset.sum_eq_single (fun i : Fin 4 => (0 : Dom (i, false)))]
      · rw [Finset.sum_eq_single (fun i : Fin 4 => (0 : Dom (i, true)))]
        · rw [thetaSrc_mkThetaTN, thetaSnk_mkThetaTN]
          have hK : snk0 (fun _ => 0) = 1 := by
            have hb : theta4SnkBool false (fun _ => 0) = true := by decide
            simp [snk0, hb]
          have hA : (∏ i : Fin 4, thetaArm T₀ i 0 0) = 1 := by
            apply Finset.prod_eq_one; intro i _; rw [thetaArm_mkThetaTN]; simp [arm0]
          simp [src, hK, hA]
        · intro y _ hne
          have hEx : ∃ i : Fin 4, (y i).val ≠ 0 := by
            by_contra hall; push Not at hall; apply hne; funext i; exact Fin.ext (hall i)
          rcases hEx with ⟨i₀, hi₀⟩
          have hZ : thetaArm T₀ i₀ 0 (y i₀) = 0 := by
            rw [thetaArm_mkThetaTN]; simp only [arm0, hi₀, ↓reduceIte]
          rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hZ, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hne; exfalso; apply hne; funext i
        exact Fin.ext (by have hlt := (x i).isLt; change (x i).val < 1 at hlt; change (x i).val = 0; omega)
      · intro h; exact absurd (Finset.mem_univ _) h
    have hT1 : (∑ x : (∀ i : Fin 4, Dom (i, false)), ∑ y : (∀ i : Fin 4, Dom (i, true)),
        thetaSrc T₁ x * thetaSnk T₁ y * ∏ i : Fin 4, thetaArm T₁ i (x i) (y i)) = 0 := by
      rw [Finset.sum_eq_single (fun i : Fin 4 => (0 : Dom (i, false)))]
      · rw [Finset.sum_eq_single (fun i : Fin 4 => (1 : Dom (i, true)))]
        · rw [thetaSrc_mkThetaTN, thetaSnk_mkThetaTN]
          have hK : snk1 (fun _ => 1) = 0 := by
            have hb : theta4SnkBool true (fun _ => 1) = false := by decide
            simp [snk1, hb]
          simp [src, hK]
        · intro y _ hne
          have hEx : ∃ i : Fin 4, (y i).val ≠ 1 := by
            by_contra hall; push Not at hall; apply hne; funext i; exact Fin.ext (hall i)
          rcases hEx with ⟨i₀, hi₀⟩
          have hZ : thetaArm T₁ i₀ 0 (y i₀) = 0 := by
            rw [thetaArm_mkThetaTN]; simp only [arm1, hi₀, ↓reduceIte]
          rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hZ, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hne; exfalso; apply hne; funext i
        exact Fin.ext (by have hlt := (x i).isLt; change (x i).val < 1 at hlt; change (x i).val = 0; omega)
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hT0, hT1] at hVal
    exact one_ne_zero hVal

/-- Combined sharp 4-arm integer-lattice failure summary over ANY field `K` (including `ℚ`, `ℝ`, `ℂ`). -/
theorem theta4_lattice_failure_sharp (K : Type) [Field K] :
    InIntRowLattice theta4CounterPrem ∧
    ¬ TwinLE K (thetaMArmInc 4) theta4CounterPrem 1 ∧
    TwinLE K (thetaMArmInc 4) theta4CounterPrem 2 :=
  ⟨theta4_insideLattice, theta4_not_twinLE_one K, theta4_twin_two K⟩

end Part2Theta4LatticeFailure

/-! ==========================================================================
## Part 3 — Five-Site `√(-1)` Real-vs-Complex Field Gap, `ℚ(i)` Odd-Power
##          Injectivity, & Higher `2^r`-Root Family (`15c-field.md`)
========================================================================== -/

section Part3FieldGapAndRootOrders

/-- General single-leg hypergraph incidence on any finite site type `E`. -/
def singleLegIncN {E : Type} : E → Finset Unit := fun _ => {()}

lemma boundaryLegs_singleLegN_eq {E : Type} [Fintype E] [DecidableEq E]
    {A : Finset E} (hNE : A.Nonempty) (hProp : A ≠ Finset.univ) :
    boundaryLegs (singleLegIncN (E := E)) A = {()} := by
  ext u; rcases u with ⟨⟩
  have hEx : (∃ e, e ∈ A) ∧ ∃ e, e ∉ A := by
    refine ⟨hNE, ?_⟩
    by_contra hall; push Not at hall
    exact hProp (Finset.eq_univ_iff_forall.mpr hall)
  simp [boundaryLegs, singleLegIncN, hEx]

lemma mem_boundaryLegs_singleLegN {E : Type} [Fintype E] [DecidableEq E]
    {A : Finset E} (hNE : A.Nonempty) (hProp : A ≠ Finset.univ) :
    () ∈ boundaryLegs (singleLegIncN (E := E)) A := by
  rw [boundaryLegs_singleLegN_eq hNE hProp]
  exact Finset.mem_singleton_self ()

lemma evalSubTNK_singleLegN_proper {K E : Type} [Field K] [Fintype E] [DecidableEq E]
    {Dom : Unit → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : E, HNTensorK K Dom (singleLegIncN e))
    {A : Finset E} (hNE : A.Nonempty) (hProp : A ≠ Finset.univ)
    (x : LegAssign Dom (boundaryLegs (singleLegIncN (E := E)) A)) :
    evalSubTNK (singleLegIncN (E := E)) T A (boundaryLegs (singleLegIncN (E := E)) A) x =
      ∏ e ∈ A, T e (fun _ => x ⟨(), mem_boundaryLegs_singleLegN hNE hProp⟩) := by
  have hB : boundaryLegs (singleLegIncN (E := E)) A = {()} := boundaryLegs_singleLegN_eq hNE hProp
  have hEmp : A.biUnion (singleLegIncN (E := E)) \ boundaryLegs (singleLegIncN (E := E)) A = ∅ := by
    ext u; rcases u with ⟨⟩; simp [hB]
  unfold evalSubTNK
  have hUniq : ∀ w : LegAssign Dom (A.biUnion (singleLegIncN (E := E)) \
      boundaryLegs (singleLegIncN (E := E)) A),
      w = fun l => False.elim (Finset.notMem_empty l.1 (hEmp ▸ l.2)) := fun w =>
    funext fun l => False.elim (Finset.notMem_empty l.1 (hEmp ▸ l.2))
  rw [Finset.sum_eq_single (fun l => False.elim (Finset.notMem_empty l.1 (hEmp ▸ l.2)))]
  · rw [← Finset.prod_coe_sort A]
    apply Finset.prod_congr rfl; intro e _
    apply congrArg (T e.1); funext ⟨u, _⟩
    cases u
    have hMem : () ∈ boundaryLegs (singleLegIncN (E := E)) A := mem_boundaryLegs_singleLegN hNE hProp
    simp only [hMem, ↓reduceDIte]
  · intro w _ hne; exact absurd (hUniq w) hne
  · intro h; exact absurd (Finset.mem_univ _) h

lemma evalFullTNK_singleLegN {K E : Type} [Field K] [Fintype E] [Nonempty E]
    {Dom : Unit → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : E, HNTensorK K Dom (singleLegIncN e)) :
    evalFullTNK (singleLegIncN (E := E)) T ∅ emptyLegAssign =
      ∑ u : Dom (), ∏ e : E, T e (fun _ => u) := by
  unfold evalFullTNK evalSubTNK
  have hU : (Finset.univ : Finset E).biUnion (singleLegIncN (E := E)) \ ∅ = {()} := by
    ext x; rcases x with ⟨⟩
    simp [singleLegIncN]
  let eW : Dom () ≃ LegAssign Dom ((Finset.univ : Finset E).biUnion (singleLegIncN (E := E)) \ ∅) :=
    { toFun := fun u _ => u
      invFun := fun w => w ⟨(), hU.symm ▸ Finset.mem_singleton_self ()⟩
      left_inv := fun _ => rfl
      right_inv := fun w => funext fun ⟨x, _⟩ => by cases x; rfl }
  let eU : E ≃ ↥(Finset.univ : Finset E) :=
    ⟨fun e => ⟨e, Finset.mem_univ e⟩, fun e => e.1, fun _ => rfl, fun _ => rfl⟩
  rw [← Equiv.sum_comp eW]
  apply Finset.sum_congr rfl; intro u _
  rw [← Equiv.prod_comp eU]
  apply Finset.prod_congr rfl; intro e _
  apply congrArg (T e); funext ⟨x, _⟩
  cases x; simp only [Finset.notMem_empty, ↓reduceDIte, eW, eU, Equiv.coe_fn_mk]

private lemma units_val_prod {K ι : Type*} [CommMonoid K] [DecidableEq ι]
    (s : Finset ι) (f : ι → Kˣ) :
    ((∏ i ∈ s, f i : Kˣ) : K) = ∏ i ∈ s, (f i : K) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Units.val_mul, ih]

/-- **General One-Leg Character Criterion (`commonLeg_entails_iff_chars`):**
For any nonempty finite site set `E` sharing one leg and any proper nonempty covering premise
family `P`, exact-boundary entailment over a field `K` holds in ALL finite dimensions iff every
unit assignment `r : E → Kˣ` with unit premise products has unit full product! -/
theorem commonLeg_entails_iff_chars (K : Type) [Field K]
    {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    (P : Finset (Finset E))
    (hProp : ∀ A ∈ P, A.Nonempty ∧ A ≠ Finset.univ)
    (hCov : ∀ e : E, ∃ A ∈ P, e ∈ A) :
    HyperTNEntailsK K (singleLegIncN (E := E)) (exactPremSet (singleLegIncN (E := E)) P) ↔
      ∀ r : E → Kˣ, (∀ A ∈ P, (∏ e ∈ A, r e) = 1) → (∏ e : E, r e) = 1 := by
  rw [hyperTNEntailsK_exactPremSet_iff]
  constructor
  · intro hEnt r hr
    let T₁ : ∀ e : E, HNTensorK K (fun _ : Unit => PUnit) (singleLegIncN e) := fun _ _ => 1
    let T₂ : ∀ e : E, HNTensorK K (fun _ : Unit => PUnit) (singleLegIncN e) := fun e _ => (r e : K)
    have hPrem : ∀ A ∈ P,
        evalSubTNK (singleLegIncN (E := E)) T₁ A (boundaryLegs (singleLegIncN (E := E)) A) =
        evalSubTNK (singleLegIncN (E := E)) T₂ A (boundaryLegs (singleLegIncN (E := E)) A) := by
      intro A hA; funext x
      rw [evalSubTNK_singleLegN_proper T₁ (hProp A hA).1 (hProp A hA).2,
          evalSubTNK_singleLegN_proper T₂ (hProp A hA).1 (hProp A hA).2]
      dsimp only [T₁, T₂]
      rw [Finset.prod_const_one, ← units_val_prod, hr A hA, Units.val_one]
    have hFull := congrFun (hEnt (fun _ => PUnit) T₁ T₂ hPrem) emptyLegAssign
    rw [evalFullTNK_singleLegN, evalFullTNK_singleLegN] at hFull
    simp only [Fintype.sum_unique, T₁, T₂, Finset.prod_const_one, ← units_val_prod] at hFull
    exact Units.ext hFull.symm
  · intro hChar Dom _ _ T₁ T₂ hPrem
    funext xEmp
    have hxEmp : xEmp = emptyLegAssign := funext fun l => nomatch l.2
    rw [hxEmp, evalFullTNK_singleLegN, evalFullTNK_singleLegN]
    apply Finset.sum_congr rfl; intro u _
    have hPtPrem : ∀ A ∈ P, (∏ e ∈ A, T₁ e (fun _ => u)) = ∏ e ∈ A, T₂ e (fun _ => u) := by
      intro A hA
      have hEq := congrFun (hPrem A hA) (fun _ => u)
      rwa [evalSubTNK_singleLegN_proper T₁ (hProp A hA).1 (hProp A hA).2,
           evalSubTNK_singleLegN_proper T₂ (hProp A hA).1 (hProp A hA).2] at hEq
    by_cases h1 : (∏ e : E, T₁ e (fun _ => u)) = 0
    · by_cases h2 : (∏ e : E, T₂ e (fun _ => u)) = 0
      · exact h1.trans h2.symm
      · exfalso
        have h2Ne : ∀ e : E, T₂ e (fun _ => u) ≠ 0 := fun e he =>
          h2 (Finset.prod_eq_zero (Finset.mem_univ e) he)
        rcases Finset.prod_eq_zero_iff.mp h1 with ⟨e₀, _, he₀⟩
        rcases hCov e₀ with ⟨A, hAP, he₀A⟩
        have hA0 : (∏ e ∈ A, T₁ e (fun _ => u)) = 0 := Finset.prod_eq_zero he₀A he₀
        rw [hPtPrem A hAP] at hA0
        rcases Finset.prod_eq_zero_iff.mp hA0 with ⟨e₁, _, he₁⟩
        exact h2Ne e₁ he₁
    · have h1Ne : ∀ e : E, T₁ e (fun _ => u) ≠ 0 := fun e he =>
        h1 (Finset.prod_eq_zero (Finset.mem_univ e) he)
      have h2Ne : ∀ e : E, T₂ e (fun _ => u) ≠ 0 := by
        intro e he
        rcases hCov e with ⟨A, hAP, heA⟩
        have hA0 : (∏ e' ∈ A, T₂ e' (fun _ => u)) = 0 := Finset.prod_eq_zero heA he
        rw [← hPtPrem A hAP] at hA0
        rcases Finset.prod_eq_zero_iff.mp hA0 with ⟨e₁, _, he₁⟩
        exact h1Ne e₁ he₁
      let r : E → Kˣ := fun e => Units.mk0 (T₁ e (fun _ => u)) (h1Ne e) /
        Units.mk0 (T₂ e (fun _ => u)) (h2Ne e)
      have hrVal : ∀ e : E, (r e : K) = T₁ e (fun _ => u) / T₂ e (fun _ => u) := fun e => by
        simp [r, div_eq_mul_inv]
      have hrPrem : ∀ A ∈ P, (∏ e ∈ A, r e) = 1 := by
        intro A hA
        apply Units.ext
        rw [units_val_prod, Units.val_one]
        simp_rw [hrVal]
        rw [Finset.prod_div_distrib, hPtPrem A hA, div_self]
        exact Finset.prod_ne_zero_iff.mpr fun e _ => h2Ne e
      have hrFull := congrArg Units.val (hChar r hrPrem)
      rw [units_val_prod, Units.val_one] at hrFull
      simp_rw [hrVal] at hrFull
      rw [Finset.prod_div_distrib] at hrFull
      exact (div_eq_one_iff_eq (Finset.prod_ne_zero_iff.mpr fun e _ => h2Ne e)).mp hrFull

/-! ### 3a. Five-Site `√(-1)` Exact-Boundary Network (`15c-field.md`) -/

/-- Five-site single-leg hypergraph incidence. -/
def gauss5Inc : Fin 5 → Finset Unit := singleLegIncN

/-- The five exact-boundary scopes `{235, 145, 135, 125, 1234}` (0-indexed: `{1,2,4}`, `{0,3,4}`,
`{0,2,4}`, `{0,1,4}`, `{0,1,2,3}`). -/
def gauss5Prem : Finset (Finset (Fin 5)) :=
  {{1, 2, 4}, {0, 3, 4}, {0, 2, 4}, {0, 1, 4}, {0, 1, 2, 3}}

lemma gauss5Prem_prop : ∀ A ∈ gauss5Prem, A.Nonempty ∧ A ≠ Finset.univ := by
  intro A hA
  simp only [gauss5Prem, Finset.mem_insert, Finset.mem_singleton] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

lemma gauss5Prem_cov : ∀ e : Fin 5, ∃ A ∈ gauss5Prem, e ∈ A := by
  intro e; fin_cases e
  · exact ⟨{0, 1, 4}, by decide, by decide⟩
  · exact ⟨{0, 1, 4}, by decide, by decide⟩
  · exact ⟨{0, 2, 4}, by decide, by decide⟩
  · exact ⟨{0, 3, 4}, by decide, by decide⟩
  · exact ⟨{0, 1, 4}, by decide, by decide⟩

/-- Explicit `d = 1` separating twin over ANY field `K` with `i ^ 2 = -1` and `(2 : K) ≠ 0`,
achieving full targets `1 ≠ -1`. -/
lemma gauss5_twin_dim1_of_sqrt_neg_one (K : Type) [Field K] (h2 : (2 : K) ≠ 0)
    (i : K) (hi : i ^ 2 = -1) :
    TwinLE K gauss5Inc gauss5Prem 1 := by
  let Dom : Unit → Type := fun _ => PUnit
  let T₁ : ∀ e : Fin 5, HNTensorK K Dom (singleLegIncN e) := fun _ _ => 1
  let T₂ : ∀ e : Fin 5, HNTensorK K Dom (singleLegIncN e) := fun e _ =>
    if e = 4 then -1 else i
  refine ⟨Dom, inferInstance, inferInstance, fun _ => by simp [Dom], T₁, T₂, ?_, ?_⟩
  · intro A hA; funext x
    unfold gauss5Inc at x ⊢
    rw [evalSubTNK_singleLegN_proper T₁ (gauss5Prem_prop A hA).1 (gauss5Prem_prop A hA).2,
        evalSubTNK_singleLegN_proper T₂ (gauss5Prem_prop A hA).1 (gauss5Prem_prop A hA).2]
    simp only [gauss5Prem, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl
    · rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide),
          Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
      simp only [T₁, T₂, show (1 : Fin 5) ≠ 4 by decide, show (2 : Fin 5) ≠ 4 by decide, ↓reduceIte]
      linear_combination hi
    · rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide),
          Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
      simp only [T₁, T₂, show (0 : Fin 5) ≠ 4 by decide, show (3 : Fin 5) ≠ 4 by decide, ↓reduceIte]
      linear_combination hi
    · rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide),
          Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
      simp only [T₁, T₂, show (0 : Fin 5) ≠ 4 by decide, show (2 : Fin 5) ≠ 4 by decide, ↓reduceIte]
      linear_combination hi
    · rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide),
          Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
      simp only [T₁, T₂, show (0 : Fin 5) ≠ 4 by decide, show (1 : Fin 5) ≠ 4 by decide, ↓reduceIte]
      linear_combination hi
    · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_pair (by decide),
          Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
      simp only [T₁, T₂, show (0 : Fin 5) ≠ 4 by decide, show (1 : Fin 5) ≠ 4 by decide,
        show (2 : Fin 5) ≠ 4 by decide, show (3 : Fin 5) ≠ 4 by decide, ↓reduceIte]
      linear_combination -(i ^ 2 - 1) * hi
  · intro hEq
    have hVal := congrFun hEq emptyLegAssign
    unfold gauss5Inc at hVal
    rw [evalFullTNK_singleLegN, evalFullTNK_singleLegN] at hVal
    simp only [Fintype.sum_unique, Fin.prod_univ_five, T₁, T₂,
      show (0 : Fin 5) ≠ 4 by decide, show (1 : Fin 5) ≠ 4 by decide,
      show (2 : Fin 5) ≠ 4 by decide, show (3 : Fin 5) ≠ 4 by decide, ↓reduceIte] at hVal
    have hM1 : (1 : K) = -1 := by linear_combination hVal - (i ^ 2 - 1) * hi
    apply h2
    linear_combination hM1

/-- **HEADLINE THEOREM 3A (`gauss5_entailsK_iff_no_sqrt_neg_one`):**
For EVERY field `K` with `(2 : K) ≠ 0`, exact-boundary entailment on `(gauss5Inc, gauss5Prem)`
holds in all finite dimensions iff `K` contains NO square root of `-1`! -/
theorem gauss5_entailsK_iff_no_sqrt_neg_one (K : Type) [Field K] (h2 : (2 : K) ≠ 0) :
    HyperTNEntailsK K gauss5Inc (exactPremSet gauss5Inc gauss5Prem) ↔ ¬ ∃ i : K, i ^ 2 = -1 := by
  constructor
  · rintro hEnt ⟨i, hi⟩
    exact (gauss5_twin_dim1_of_sqrt_neg_one K h2 i hi).not_hyperTNEntailsK hEnt
  · intro hNoI
    unfold gauss5Inc
    rw [commonLeg_entails_iff_chars K gauss5Prem gauss5Prem_prop gauss5Prem_cov]
    intro r hr
    have h235 : r 1 * r 2 * r 4 = 1 := by
      have h := hr {1, 2, 4} (by decide)
      rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)] at h
      simpa [mul_assoc] using h
    have h145 : r 0 * r 3 * r 4 = 1 := by
      have h := hr {0, 3, 4} (by decide)
      rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)] at h
      simpa [mul_assoc] using h
    have h135 : r 0 * r 2 * r 4 = 1 := by
      have h := hr {0, 2, 4} (by decide)
      rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)] at h
      simpa [mul_assoc] using h
    have h125 : r 0 * r 1 * r 4 = 1 := by
      have h := hr {0, 1, 4} (by decide)
      rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)] at h
      simpa [mul_assoc] using h
    have h1234 : r 0 * r 1 * r 2 * r 3 = 1 := by
      have h := hr {0, 1, 2, 3} (by decide)
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
          Finset.prod_pair (by decide)] at h
      simpa [mul_assoc] using h
    have hr12 : r 1 = r 2 := by
      have h : r 0 * r 1 * r 4 = r 0 * r 2 * r 4 := h125.trans h135.symm
      exact mul_left_cancel (mul_right_cancel h)
    have hr23 : r 2 = r 3 := by
      have h : r 0 * r 2 * r 4 = r 0 * r 3 * r 4 := h135.trans h145.symm
      exact mul_left_cancel (mul_right_cancel h)
    have hr01 : r 0 = r 1 := by
      have h : r 0 * (r 2 * r 4) = r 1 * (r 2 * r 4) := by
        rw [← mul_assoc, h135, ← mul_assoc, h235]
      exact mul_right_cancel h
    let a : K := (r 0 : K)
    have ha4 : a ^ 4 = 1 := by
      have hVal := congrArg Units.val h1234
      rw [← hr23, ← hr12, ← hr01] at hVal
      simp only [Units.val_mul, Units.val_one] at hVal
      linear_combination hVal
    have ha2 : a ^ 2 = 1 := by
      have hFac : (a ^ 2 - 1) * (a ^ 2 + 1) = 0 := by linear_combination ha4
      rcases mul_eq_zero.mp hFac with hSub | hAdd
      · exact sub_eq_zero.mp hSub
      · exfalso; exact hNoI ⟨a, eq_neg_of_add_eq_zero_left hAdd⟩
    have hr4Val : (r 4 : K) = 1 := by
      have hVal := congrArg Units.val h125
      rw [← hr01] at hVal
      simp only [Units.val_mul, Units.val_one] at hVal
      calc (r 4 : K) = 1 * (r 4 : K) := (one_mul _).symm
        _ = a ^ 2 * (r 4 : K) := by rw [ha2]
        _ = 1 := by linear_combination hVal
    apply Units.ext
    rw [Fin.prod_univ_five]
    simp only [Units.val_mul, Units.val_one, ← hr23, ← hr12, ← hr01, hr4Val]
    linear_combination ha4

/-- **HEADLINE THEOREM 3B (`gauss5_entails_real`):**
The 5-site 1-leg network entails over `ℝ` in EVERY finite dimension! -/
theorem gauss5_entails_real :
    HyperTNEntailsK ℝ gauss5Inc (exactPremSet gauss5Inc gauss5Prem) := by
  rw [gauss5_entailsK_iff_no_sqrt_neg_one ℝ (by norm_num)]
  rintro ⟨x, hx⟩
  nlinarith [sq_nonneg x]

/-- Complex dimension-1 separating twin on `(gauss5Inc, gauss5Prem)` (targets `1 ≠ -1`). -/
theorem gauss5_twin_complex_dim1 : TwinLE ℂ gauss5Inc gauss5Prem 1 :=
  gauss5_twin_dim1_of_sqrt_neg_one ℂ (by norm_num) Complex.I Complex.I_sq

/-- Non-entailment of `(gauss5Inc, gauss5Prem)` over `ℂ`. -/
theorem gauss5_not_entails_complex :
    ¬ HyperTNEntailsK ℂ gauss5Inc (exactPremSet gauss5Inc gauss5Prem) :=
  gauss5_twin_complex_dim1.not_hyperTNEntailsK

/-! ### 3b. Gaussian Rationals `ℚ(i)` & Injectivity of All Odd-Power Maps -/

/-- The field of Gaussian rationals `ℚ(i)`. -/
@[ext]
structure GaussianRat where
  re : ℚ
  im : ℚ
  deriving DecidableEq

namespace GaussianRat

def normSq (z : GaussianRat) : ℚ := z.re ^ 2 + z.im ^ 2

def conj (z : GaussianRat) : GaussianRat := ⟨z.re, -z.im⟩

def I : GaussianRat := ⟨0, 1⟩

instance : Zero GaussianRat := ⟨⟨0, 0⟩⟩
instance : One GaussianRat := ⟨⟨1, 0⟩⟩
instance : Add GaussianRat := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg GaussianRat := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub GaussianRat := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Mul GaussianRat := ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
instance : Inv GaussianRat := ⟨fun a => ⟨a.re / a.normSq, -a.im / a.normSq⟩⟩
instance : NatCast GaussianRat := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast GaussianRat := ⟨fun n => ⟨n, 0⟩⟩
instance : RatCast GaussianRat := ⟨fun q => ⟨q, 0⟩⟩

@[simp] lemma zero_re : (0 : GaussianRat).re = 0 := rfl
@[simp] lemma zero_im : (0 : GaussianRat).im = 0 := rfl
@[simp] lemma one_re : (1 : GaussianRat).re = 1 := rfl
@[simp] lemma one_im : (1 : GaussianRat).im = 0 := rfl
@[simp] lemma add_re (a b : GaussianRat) : (a + b).re = a.re + b.re := rfl
@[simp] lemma add_im (a b : GaussianRat) : (a + b).im = a.im + b.im := rfl
@[simp] lemma neg_re (a : GaussianRat) : (-a).re = -a.re := rfl
@[simp] lemma neg_im (a : GaussianRat) : (-a).im = -a.im := rfl
@[simp] lemma sub_re (a b : GaussianRat) : (a - b).re = a.re - b.re := rfl
@[simp] lemma sub_im (a b : GaussianRat) : (a - b).im = a.im - b.im := rfl
@[simp] lemma mul_re (a b : GaussianRat) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] lemma mul_im (a b : GaussianRat) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] lemma inv_re (a : GaussianRat) : a⁻¹.re = a.re / a.normSq := rfl
@[simp] lemma inv_im (a : GaussianRat) : a⁻¹.im = -a.im / a.normSq := rfl
@[simp] lemma natCast_re (n : ℕ) : (n : GaussianRat).re = n := rfl
@[simp] lemma natCast_im (n : ℕ) : (n : GaussianRat).im = 0 := rfl
@[simp] lemma intCast_re (n : ℤ) : (n : GaussianRat).re = n := rfl
@[simp] lemma intCast_im (n : ℤ) : (n : GaussianRat).im = 0 := rfl
@[simp] lemma ratCast_re (q : ℚ) : (q : GaussianRat).re = q := rfl
@[simp] lemma ratCast_im (q : ℚ) : (q : GaussianRat).im = 0 := rfl

lemma normSq_nonneg (z : GaussianRat) : 0 ≤ z.normSq := by
  unfold normSq; nlinarith [sq_nonneg z.re, sq_nonneg z.im]

lemma normSq_eq_zero_iff (z : GaussianRat) : z.normSq = 0 ↔ z = 0 := by
  constructor
  · intro h
    unfold normSq at h
    have hre : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    have him : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    ext <;> simp [hre, him]
  · rintro rfl; simp [normSq]

lemma normSq_mul (a b : GaussianRat) : (a * b).normSq = a.normSq * b.normSq := by
  unfold normSq; simp only [mul_re, mul_im]; ring

instance : CommRing GaussianRat where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp

instance : Div GaussianRat := ⟨fun a b => a * b⁻¹⟩
@[simp] lemma div_def (a b : GaussianRat) : a / b = a * b⁻¹ := rfl

instance : Field GaussianRat where
  exists_pair_ne := ⟨0, 1, by intro h; have := congrArg GaussianRat.re h; norm_num at this⟩
  mul_inv_cancel a ha := by
    have hns : a.normSq ≠ 0 := mt (normSq_eq_zero_iff a).mp ha
    ext
    · simp only [mul_re, inv_re, inv_im, one_re]
      unfold normSq at hns ⊢; field_simp [hns]; ring
    · simp only [mul_im, inv_re, inv_im, one_im]
      unfold normSq at hns ⊢; field_simp [hns]; ring
  inv_zero := by ext <;> simp [normSq]
  qsmul := (Rat.cast · * ·)
  nnqsmul q x := ((q.num : GaussianRat) / (q.den : GaussianRat)) * x
  nnqsmul_def _ _ := rfl
  ratCast_def q := by
    ext
    · simp only [ratCast_re, div_def, mul_re, intCast_re, intCast_im, inv_re, inv_im,
        natCast_re, natCast_im, normSq]
      have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt q.den_pos)
      have hq := Rat.num_div_den q
      field_simp [hd] at hq ⊢
      nlinarith
    · simp only [ratCast_im, div_def, mul_im, intCast_re, intCast_im, inv_re, inv_im,
        natCast_re, natCast_im, normSq]
      ring

instance : CharZero GaussianRat where
  cast_injective m n h := by
    have hre := congrArg GaussianRat.re h
    simp only [natCast_re] at hre
    exact Nat.cast_injective hre

lemma I_sq : I ^ 2 = -1 := by
  rw [sq]; ext <;> simp [I]

lemma normSq_pow (z : GaussianRat) (n : ℕ) : (z ^ n).normSq = z.normSq ^ n := by
  induction n with
  | zero => simp [normSq]
  | succ n ih => rw [pow_succ, pow_succ, normSq_mul, ih]

lemma conj_add (a b : GaussianRat) : (a + b).conj = a.conj + b.conj := by
  ext <;> simp [conj]; ring

lemma conj_mul (a b : GaussianRat) : (a * b).conj = a.conj * b.conj := by
  ext <;> simp [conj]; ring

lemma conj_pow (z : GaussianRat) (n : ℕ) : (z ^ n).conj = z.conj ^ n := by
  induction n with
  | zero => ext <;> simp [conj]
  | succ n ih => rw [pow_succ, pow_succ, conj_mul, ih]

lemma add_conj (z : GaussianRat) : z + z.conj = ⟨2 * z.re, 0⟩ := by
  ext <;> simp [conj]; ring

lemma mul_conj (z : GaussianRat) : z * z.conj = ⟨z.normSq, 0⟩ := by
  ext <;> simp [conj, normSq] <;> ring

end GaussianRat

/-- **HEADLINE THEOREM 3C (`gauss5_twin_gaussianRat_dim1`):**
The 5-site 1-leg network separates at dimension 1 over the Gaussian rationals `ℚ(i)`
(with exact targets `1 ≠ -1`)! -/
theorem gauss5_twin_gaussianRat_dim1 : TwinLE GaussianRat gauss5Inc gauss5Prem 1 :=
  gauss5_twin_dim1_of_sqrt_neg_one GaussianRat (by norm_num) GaussianRat.I GaussianRat.I_sq

/-- Non-entailment of `(gauss5Inc, gauss5Prem)` over `ℚ(i)`. -/
theorem gauss5_not_entails_gaussianRat :
    ¬ HyperTNEntailsK GaussianRat gauss5Inc (exactPremSet gauss5Inc gauss5Prem) :=
  gauss5_twin_gaussianRat_dim1.not_hyperTNEntailsK

/-- Monic Chebyshev polynomials `P_0 = 2`, `P_1 = X`, `P_{n+2} = X * P_{n+1} - P_n` in `ℤ[X]`. -/
private noncomputable def chebPoly : ℕ → Polynomial ℤ
  | 0 => Polynomial.C 2
  | 1 => Polynomial.X
  | n + 2 => Polynomial.X * chebPoly (n + 1) - chebPoly n

private lemma chebPoly_natDegree_and_monic :
    ∀ n : ℕ, (chebPoly n).natDegree = n ∧ (1 ≤ n → (chebPoly n).Monic) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact ⟨by simp [chebPoly], fun h => by omega⟩
    | 1 => exact ⟨by simp [chebPoly], fun _ => by simp [chebPoly]⟩
    | n + 2 =>
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      have hM1 : (chebPoly (n + 1)).Monic := h1.2 (by omega)
      have hXM : (Polynomial.X * chebPoly (n + 1)).Monic := Polynomial.monic_X.mul hM1
      have hXdeg : (Polynomial.X * chebPoly (n + 1)).natDegree = n + 2 := by
        rw [Polynomial.natDegree_mul (Polynomial.X_ne_zero) hM1.ne_zero,
            Polynomial.natDegree_X, h1.1]; omega
      have hLt : (chebPoly n).natDegree < (Polynomial.X * chebPoly (n + 1)).natDegree := by
        rw [h0.1, hXdeg]; omega
      have hDeg : (chebPoly (n + 2)).natDegree = n + 2 := by
        dsimp only [chebPoly]
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hLt, hXdeg]
      have hMon : (chebPoly (n + 2)).Monic := by
        dsimp only [chebPoly]
        rw [Polynomial.Monic, Polynomial.leadingCoeff_sub_of_degree_lt
            (Polynomial.degree_lt_degree hLt)]
        exact hXM.leadingCoeff
      exact ⟨hDeg, fun _ => hMon⟩

/-- Elementary rational root lemma: any rational root of a monic integer polynomial is an integer. -/
private lemma rat_den_eq_one_of_monic_int_root (P : Polynomial ℤ) (hMon : P.Monic) (q : ℚ)
    (hRoot : Polynomial.eval q (P.map (Int.castRingHom ℚ)) = 0) : q.den = 1 := by
  let d := P.natDegree
  have hEval : (∑ i ∈ Finset.range (d + 1), (P.coeff i : ℚ) * q ^ i) = 0 := by
    rw [← hRoot, Polynomial.eval_eq_sum_range' (n := d + 1)]
    · apply Finset.sum_congr rfl; intro i _
      simp [Polynomial.coeff_map]
    · exact Nat.lt_succ_of_le Polynomial.natDegree_map_le
  have hDenNe : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt q.den_pos)
  have hClearQ : (∑ i ∈ Finset.range (d + 1),
      ((P.coeff i * q.num ^ i * (q.den : ℤ) ^ (d - i) : ℤ) : ℚ)) = 0 := by
    have hMul : (q.den : ℚ) ^ d * (∑ i ∈ Finset.range (d + 1), (P.coeff i : ℚ) * q ^ i) = 0 := by
      rw [hEval, mul_zero]
    rw [Finset.mul_sum] at hMul
    rw [← hMul]
    apply Finset.sum_congr rfl; intro i hi
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hqPow : q ^ i = (q.num : ℚ) ^ i / (q.den : ℚ) ^ i := by
      rw [← div_pow, Rat.num_div_den]
    push_cast
    rw [hqPow]
    have hpow : (q.den : ℚ) ^ d = (q.den : ℚ) ^ i * (q.den : ℚ) ^ (d - i) := by
      rw [← pow_add, Nat.add_sub_of_le hid]
    rw [hpow]
    field_simp [hDenNe]
  have hClearZ : (∑ i ∈ Finset.range (d + 1),
      P.coeff i * q.num ^ i * (q.den : ℤ) ^ (d - i)) = 0 := by
    exact_mod_cast hClearQ
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hClearZ
  have hCoeffD : P.coeff d = 1 := hMon.leadingCoeff
  rw [hCoeffD, one_mul] at hClearZ
  have hNumEq : q.num ^ d = -(∑ i ∈ Finset.range d, P.coeff i * q.num ^ i * (q.den : ℤ) ^ (d - i)) :=
    eq_neg_of_add_eq_zero_right hClearZ
  have hDvdZ : (q.den : ℤ) ∣ q.num ^ d := by
    rw [hNumEq]
    apply dvd_neg.mpr
    apply Finset.dvd_sum; intro i hi
    have hid : i < d := Finset.mem_range.mp hi
    have hsub : d - i = (d - i - 1) + 1 := by omega
    rw [hsub, pow_succ]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hDvdNat : q.den ∣ q.num.natAbs ^ d := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hDvdZ
    simpa [Int.natAbs_pow] using h1
  have hCop : Nat.Coprime (q.num.natAbs ^ d) q.den := q.reduced.pow_left d
  have hDvd1 : q.den ∣ 1 := by
    have h := Nat.dvd_gcd hDvdNat dvd_rfl
    rwa [hCop.gcd_eq_one] at h
  exact Nat.eq_one_of_dvd_one hDvd1

/-- `3` is not a square in `ℚ`. -/
private lemma rat_sq_ne_three (q : ℚ) : q ^ 2 ≠ 3 := by
  intro h
  have hDenNe : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt q.den_pos)
  have hEqQ : ((q.num ^ 2 : ℤ) : ℚ) = ((3 * (q.den : ℤ) ^ 2 : ℤ) : ℚ) := by
    have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hq, div_pow] at h
    push_cast
    field_simp [hDenNe] at h
    linarith
  have hEqZ : q.num ^ 2 = 3 * (q.den : ℤ) ^ 2 := by exact_mod_cast hEqQ
  have hEqN : q.num.natAbs ^ 2 = 3 * q.den ^ 2 := by
    have := congrArg Int.natAbs hEqZ
    simpa [Int.natAbs_pow, Int.natAbs_mul] using this
  have h3Num2 : 3 ∣ q.num.natAbs ^ 2 := ⟨q.den ^ 2, hEqN⟩
  have h3Num : 3 ∣ q.num.natAbs := Nat.Prime.dvd_of_dvd_pow (by decide) h3Num2
  rcases h3Num with ⟨k, hk⟩
  have hEq2 : 3 * (3 * k ^ 2) = 3 * q.den ^ 2 := by
    have : (3 * k) ^ 2 = 3 * q.den ^ 2 := hk ▸ hEqN
    linarith
  have h3Den2 : 3 ∣ q.den ^ 2 := ⟨k ^ 2, by omega⟩
  have h3Den : 3 ∣ q.den := Nat.Prime.dvd_of_dvd_pow (by decide) h3Den2
  have h3Gcd : 3 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ⟨k, hk⟩ h3Den
  rw [q.reduced.gcd_eq_one] at h3Gcd
  omega

/-- **HEADLINE THEOREM 3D (`gaussianRat_odd_pow_injective`):**
Every odd-power map `z ↦ z ^ (2 * k + 1)` is injective on `ℚ(i)` (`GaussianRat`) — proving that
odd-power injectivity alone does NOT imply `gauss5` entailment! -/
theorem gaussianRat_odd_pow_injective (k : ℕ) :
    Function.Injective (fun z : GaussianRat => z ^ (2 * k + 1)) := by
  intro x y hxy
  dsimp only at hxy
  by_cases hy : y = 0
  · subst hy
    rw [zero_pow (by omega)] at hxy
    exact eq_zero_of_pow_eq_zero hxy
  · let z : GaussianRat := x / y
    have hzPow : z ^ (2 * k + 1) = 1 := by
      dsimp only [z]; rw [div_pow, hxy, div_self (pow_ne_zero _ hy)]
    have hzNorm : z.normSq = 1 := by
      have hnp : z.normSq ^ (2 * k + 1) = 1 := by
        rw [← GaussianRat.normSq_pow, hzPow]; simp [GaussianRat.normSq]
      have hnn : 0 ≤ z.normSq := z.normSq_nonneg
      rcases lt_trichotomy z.normSq 1 with hlt | heq | hgt
      · exfalso
        have hlt1 : z.normSq ^ (2 * k + 1) < 1 := by
          have : z.normSq ^ (2 * k + 1) ≤ z.normSq ^ 1 :=
            pow_le_pow_of_le_one hnn (le_of_lt hlt) (by omega)
          linarith
        linarith
      · exact heq
      · exfalso
        have hgt1 : 1 < z.normSq ^ (2 * k + 1) := one_lt_pow₀ hgt (by omega)
        linarith
    -- Show `Polynomial.eval (2 * z.re) ((chebPoly n).map (Int.castRingHom ℚ)) = (z^n + conj z^n).re`.
    have hChebEval : ∀ n : ℕ,
        Polynomial.eval (2 * z.re) ((chebPoly n).map (Int.castRingHom ℚ)) =
          (z ^ n + z.conj ^ n).re := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        match n with
        | 0 => simp [chebPoly]; norm_num
        | 1 => simp [chebPoly, GaussianRat.conj]; ring
        | n + 2 =>
          have h1 := ih (n + 1) (by omega)
          have h0 := ih n (by omega)
          dsimp only [chebPoly]
          rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
              Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, h1, h0]
          have hRec : z ^ (n + 2) + z.conj ^ (n + 2) =
              (z + z.conj) * (z ^ (n + 1) + z.conj ^ (n + 1)) -
              (z * z.conj) * (z ^ n + z.conj ^ n) := by ring
          rw [hRec, GaussianRat.add_conj, GaussianRat.mul_conj, hzNorm]
          simp
    -- At `n = 2 * k + 1`, `2 * z.re` is a root of the monic integer polynomial `chebPoly (2k+1) - 2`!
    let Q : Polynomial ℤ := chebPoly (2 * k + 1) - Polynomial.C 2
    have hQMon : Q.Monic := by
      have hM := (chebPoly_natDegree_and_monic (2 * k + 1)).2 (by omega)
      have hDeg := (chebPoly_natDegree_and_monic (2 * k + 1)).1
      have hLt : (Polynomial.C (2 : ℤ)).natDegree < (chebPoly (2 * k + 1)).natDegree := by
        rw [Polynomial.natDegree_C, hDeg]; omega
      rw [Polynomial.Monic, Polynomial.leadingCoeff_sub_of_degree_lt (Polynomial.degree_lt_degree hLt)]
      exact hM.leadingCoeff
    have hQRoot : Polynomial.eval (2 * z.re) (Q.map (Int.castRingHom ℚ)) = 0 := by
      dsimp only [Q]
      rw [Polynomial.map_sub, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_C,
          hChebEval (2 * k + 1), ← GaussianRat.conj_pow, hzPow]
      simp [GaussianRat.conj]; norm_num
    have hDen1 : (2 * z.re).den = 1 := rat_den_eq_one_of_monic_int_root Q hQMon (2 * z.re) hQRoot
    let m : ℤ := (2 * z.re).num
    have hmEq : (m : ℚ) = 2 * z.re := by
      have h := Rat.num_div_den (2 * z.re)
      rw [hDen1] at h
      simpa [m] using h
    -- Since `z.re ^ 2 + z.im ^ 2 = 1`, we have `m ^ 2 ≤ 4`, so `m ∈ {-2, -1, 0, 1, 2}`!
    have hmSq : m ^ 2 ≤ 4 := by
      have hq : ((m ^ 2 : ℤ) : ℚ) ≤ 4 := by
        push_cast; rw [hmEq]
        unfold GaussianRat.normSq at hzNorm
        nlinarith [sq_nonneg z.im]
      exact_mod_cast hq
    have hmCases : m = -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2 := by
      have hle : -2 ≤ m ∧ m ≤ 2 := ⟨by nlinarith, by nlinarith⟩
      omega
    have hz1 : z = 1 := by
      rcases hmCases with hm | hm | hm | hm | hm
      · -- `m = -2`: `z = -1`, contradicting `z^(2k+1) = 1`.
        exfalso
        have hre : z.re = -1 := by rw [hm] at hmEq; norm_num at hmEq; linarith
        have him : z.im = 0 := by unfold GaussianRat.normSq at hzNorm; nlinarith
        have hzm1 : z = -1 := by ext <;> simp [hre, him]
        rw [hzm1, Odd.neg_one_pow ⟨k, rfl⟩] at hzPow
        have := congrArg GaussianRat.re hzPow; norm_num at this
      · -- `m = -1`: `(2 * z.im)^2 = 3`, contradicting `rat_sq_ne_three`.
        exfalso
        have hre : z.re = -1 / 2 := by rw [hm] at hmEq; norm_num at hmEq; linarith
        have hsq : (2 * z.im) ^ 2 = 3 := by unfold GaussianRat.normSq at hzNorm; nlinarith
        exact rat_sq_ne_three (2 * z.im) hsq
      · -- `m = 0`: `z = ±I`, contradicting `z^(2k+1) = 1`.
        exfalso
        have hre : z.re = 0 := by rw [hm] at hmEq; norm_num at hmEq; linarith
        have him2 : z.im ^ 2 = 1 := by unfold GaussianRat.normSq at hzNorm; nlinarith
        have hsq : z ^ 2 = -1 := by
          rw [sq]; ext
          · simp [hre]; nlinarith
          · simp [hre]
        have hodd : z ^ (2 * k + 1) = ((-1 : GaussianRat) ^ k) * z := by
          rw [pow_succ', pow_mul, hsq]; ring
        rw [hodd] at hzPow
        have hRe0 := congrArg GaussianRat.re hzPow
        have hPowIm : (((-1 : GaussianRat) ^ k) * z).re = 0 := by
          rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · rw [Even.neg_one_pow ⟨j, rfl⟩, one_mul, hre]
          · rw [Odd.neg_one_pow ⟨j, rfl⟩, neg_one_mul, GaussianRat.neg_re, hre, neg_zero]
        rw [hPowIm] at hRe0; norm_num at hRe0
      · -- `m = 1`: `(2 * z.im)^2 = 3`, contradicting `rat_sq_ne_three`.
        exfalso
        have hre : z.re = 1 / 2 := by rw [hm] at hmEq; norm_num at hmEq; linarith
        have hsq : (2 * z.im) ^ 2 = 3 := by unfold GaussianRat.normSq at hzNorm; nlinarith
        exact rat_sq_ne_three (2 * z.im) hsq
      · -- `m = 2`: `z = 1`!
        have hre : z.re = 1 := by rw [hm] at hmEq; norm_num at hmEq; linarith
        have him : z.im = 0 := by unfold GaussianRat.normSq at hzNorm; nlinarith
        ext <;> simp [hre, him]
    exact (div_eq_one_iff_eq hy).mp hz1

/-! ### 3c. Higher `2^r`-Root-Order Family (`15c-field.md`) -/

/-- Site type of the `2^r`-root-order family: `2^r` ordinary sites and `2^(r-2)` additional sites. -/
abbrev PowTwoSite (r : ℕ) : Type := Fin (2 ^ r) ⊕ Fin (2 ^ (r - 2))

/-- Single-leg incidence for the `2^r`-root-order family. -/
def powTwoInc (r : ℕ) : PowTwoSite r → Finset Unit := singleLegIncN

/-- Exact-boundary premise family for `r ≥ 2`:
1. The set of all `2^r` ordinary sites;
2. Every triple `{inl i, inl j, inr 0}` with distinct ordinary sites `i ≠ j`;
3. Every triple `{inl 0, inl 1, inr s}` for each additional site `s`. -/
def powTwoPrem (r : ℕ) (hr : 2 ≤ r) : Finset (Finset (PowTwoSite r)) :=
  let ordAll : Finset (PowTwoSite r) := Finset.univ.image Sum.inl
  let add0 : Fin (2 ^ (r - 2)) := ⟨0, Nat.two_pow_pos _⟩
  let ord0 : Fin (2 ^ r) := ⟨0, Nat.two_pow_pos _⟩
  let ord1 : Fin (2 ^ r) := ⟨1, by have : 4 ≤ 2 ^ r := le_trans (by decide) (Nat.pow_le_pow_right (by omega) hr); omega⟩
  let pairTriples : Finset (Finset (PowTwoSite r)) :=
    ((Finset.univ : Finset (Fin (2 ^ r) × Fin (2 ^ r))).filter (fun p => p.1 ≠ p.2)).image
      (fun p => {Sum.inl p.1, Sum.inl p.2, Sum.inr add0})
  let addTriples : Finset (Finset (PowTwoSite r)) :=
    (Finset.univ : Finset (Fin (2 ^ (r - 2)))).image
      (fun s => {Sum.inl ord0, Sum.inl ord1, Sum.inr s})
  insert ordAll (pairTriples ∪ addTriples)

lemma powTwoPrem_prop (r : ℕ) (hr : 2 ≤ r) :
    ∀ A ∈ powTwoPrem r hr, A.Nonempty ∧ A ≠ Finset.univ := by
  have h2r : 4 ≤ 2 ^ r := le_trans (by decide) (Nat.pow_le_pow_right (by omega) hr)
  intro A hA
  simp only [powTwoPrem, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and] at hA
  rcases hA with rfl | ⟨⟨i, j⟩, _, rfl⟩ | ⟨s, rfl⟩
  · refine ⟨⟨Sum.inl ⟨0, Nat.two_pow_pos _⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, ?_⟩
    intro hU
    have hMem : Sum.inr ⟨0, Nat.two_pow_pos _⟩ ∈ (Finset.univ.image Sum.inl : Finset (PowTwoSite r)) := by
      rw [hU]; exact Finset.mem_univ _
    rcases Finset.mem_image.mp hMem with ⟨_, _, hEq⟩
    cases hEq
  · refine ⟨⟨Sum.inl i, Finset.mem_insert_self _ _⟩, ?_⟩
    intro hU
    -- Pick a third ordinary site distinct from `i, j` (exists since `2^r ≥ 4`).
    have hCard : ({i, j} : Finset (Fin (2 ^ r))).card ≤ 2 := Finset.card_le_two
    have hNe : ({i, j} : Finset (Fin (2 ^ r))) ≠ Finset.univ := by
      intro h; have := congrArg Finset.card h; rw [Finset.card_univ, Fintype.card_fin] at this; omega
    have hEx : ∃ k : Fin (2 ^ r), k ∉ ({i, j} : Finset (Fin (2 ^ r))) := by
      by_contra hall; push Not at hall; exact hNe (Finset.eq_univ_iff_forall.mpr hall)
    rcases hEx with ⟨k, hk⟩
    have hkIn : Sum.inl k ∈ ({Sum.inl i, Sum.inl j, Sum.inr ⟨0, Nat.two_pow_pos _⟩} : Finset (PowTwoSite r)) := by
      rw [hU]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at hkIn
    exact hk (by simp [hkIn])
  · refine ⟨⟨Sum.inr s, by simp⟩, ?_⟩
    intro hU
    let ord2 : Fin (2 ^ r) := ⟨2, by omega⟩
    have hIn : Sum.inl ord2 ∈ ({Sum.inl ⟨0, Nat.two_pow_pos _⟩, Sum.inl ⟨1, by omega⟩, Sum.inr s} : Finset (PowTwoSite r)) := by
      rw [hU]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at hIn
    rcases hIn with h0 | h1
    · have := congrArg Fin.val h0; dsimp [ord2] at this; omega
    · have := congrArg Fin.val h1; dsimp [ord2] at this; omega

lemma powTwoPrem_cov (r : ℕ) (hr : 2 ≤ r) :
    ∀ e : PowTwoSite r, ∃ A ∈ powTwoPrem r hr, e ∈ A := by
  intro e
  rcases e with i | s
  · exact ⟨Finset.univ.image Sum.inl, Finset.mem_insert_self _ _, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  · refine ⟨{Sum.inl ⟨0, Nat.two_pow_pos _⟩, Sum.inl ⟨1, by
        have : 4 ≤ 2 ^ r := le_trans (by decide) (Nat.pow_le_pow_right (by omega) hr); omega⟩, Sum.inr s}, ?_, by simp⟩
    simp only [powTwoPrem, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr ⟨s, rfl⟩)

/-- **HEADLINE THEOREM 3E (`powTwoCommonLeg_entails_iff`):**
For EVERY field `K` and EVERY `r ≥ 2`, exact-boundary entailment on `(powTwoInc r, powTwoPrem r hr)`
holds in all finite dimensions iff `K` contains NO element `a` with `a ^ (2 ^ r) = 1` and
`a ^ (2 ^ (r - 1)) ≠ 1`! -/
theorem powTwoCommonLeg_entails_iff (K : Type) [Field K] (r : ℕ) (hr : 2 ≤ r) :
    HyperTNEntailsK K (powTwoInc r) (exactPremSet (powTwoInc r) (powTwoPrem r hr)) ↔
      ¬ ∃ a : K, a ^ (2 ^ r) = 1 ∧ a ^ (2 ^ (r - 1)) ≠ 1 := by
  have h2r : 4 ≤ 2 ^ r := le_trans (by decide) (Nat.pow_le_pow_right (by omega) hr)
  have hHalf : 2 * 2 ^ (r - 2) = 2 ^ (r - 1) := by
    rw [← pow_succ']; congr 1; omega
  have : Nonempty (PowTwoSite r) := ⟨Sum.inl ⟨0, Nat.two_pow_pos _⟩⟩
  unfold powTwoInc
  rw [commonLeg_entails_iff_chars K (powTwoPrem r hr) (powTwoPrem_prop r hr) (powTwoPrem_cov r hr)]
  constructor
  · rintro hChar ⟨a, haN, haHalf⟩
    have haNe : a ≠ 0 := by intro h0; rw [h0, zero_pow (Nat.two_pow_pos r).ne'] at haN; exact zero_ne_one haN
    let au : Kˣ := Units.mk0 a haNe
    let rv : PowTwoSite r → Kˣ := fun e => match e with
      | Sum.inl _ => au
      | Sum.inr _ => (au ^ 2)⁻¹
    have hrvPrem : ∀ A ∈ powTwoPrem r hr, (∏ e ∈ A, rv e) = 1 := by
      intro A hA
      simp only [powTwoPrem, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and] at hA
      rcases hA with rfl | ⟨⟨i, j⟩, hij, rfl⟩ | ⟨s, rfl⟩
      · rw [Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj h)]
        simp only [rv, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact Units.ext (by simpa [au] using haN)
      · have h12 : (Sum.inl i : PowTwoSite r) ≠ Sum.inl j := fun h => hij (Sum.inl.inj h)
        have h23 : (Sum.inl j : PowTwoSite r) ≠ Sum.inr ⟨0, Nat.two_pow_pos _⟩ := by simp
        rw [Finset.prod_insert (by simp [h12]), Finset.prod_pair h23]
        simp only [rv, ← mul_assoc, ← sq, mul_inv_cancel]
      · have h1s : (Sum.inl (⟨1, by omega⟩ : Fin (2 ^ r)) : PowTwoSite r) ≠ Sum.inr s := by simp
        rw [Finset.prod_insert (by simp), Finset.prod_pair h1s]
        simp only [rv, ← mul_assoc, ← sq, mul_inv_cancel]
    have hFull := hChar rv hrvPrem
    rw [Fintype.prod_sum_type] at hFull
    simp only [rv, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hFull
    have hAuN : au ^ (2 ^ r) = 1 := Units.ext (by simpa [au] using haN)
    rw [hAuN, one_mul, inv_pow, ← pow_mul, hHalf, inv_eq_one] at hFull
    exact haHalf (by simpa [au] using congrArg Units.val hFull)
  · intro hNoRoot rv hrv
    let add0 : Fin (2 ^ (r - 2)) := ⟨0, Nat.two_pow_pos _⟩
    let ord0 : Fin (2 ^ r) := ⟨0, Nat.two_pow_pos _⟩
    let ord1 : Fin (2 ^ r) := ⟨1, by omega⟩
    let ord2 : Fin (2 ^ r) := ⟨2, by omega⟩
    have hPair : ∀ i j : Fin (2 ^ r), i ≠ j →
        rv (Sum.inl i) * rv (Sum.inl j) * rv (Sum.inr add0) = 1 := by
      intro i j hij
      have hMem : ({Sum.inl i, Sum.inl j, Sum.inr add0} : Finset (PowTwoSite r)) ∈ powTwoPrem r hr := by
        simp only [powTwoPrem, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr (Or.inl ⟨(i, j), hij, rfl⟩)
      have h := hrv _ hMem
      have h12 : (Sum.inl i : PowTwoSite r) ≠ Sum.inl j := fun h' => hij (Sum.inl.inj h')
      rw [Finset.prod_insert (by simp [h12]), Finset.prod_pair (by simp)] at h
      simpa [mul_assoc] using h
    have hAdd : ∀ s : Fin (2 ^ (r - 2)),
        rv (Sum.inl ord0) * rv (Sum.inl ord1) * rv (Sum.inr s) = 1 := by
      intro s
      have hMem : ({Sum.inl ord0, Sum.inl ord1, Sum.inr s} : Finset (PowTwoSite r)) ∈ powTwoPrem r hr := by
        simp only [powTwoPrem, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and]
        exact Or.inr (Or.inr ⟨s, rfl⟩)
      have h := hrv _ hMem
      have h01 : (Sum.inl ord0 : PowTwoSite r) ≠ Sum.inl ord1 := by
        intro h'; have := congrArg Fin.val (Sum.inl.inj h'); dsimp [ord0, ord1] at this; omega
      rw [Finset.prod_insert (by simp [h01]), Finset.prod_pair (by simp)] at h
      simpa [mul_assoc] using h
    have h01ne : ord0 ≠ ord1 := by intro h; have := congrArg Fin.val h; dsimp [ord0, ord1] at this; omega
    have h02ne : ord0 ≠ ord2 := by intro h; have := congrArg Fin.val h; dsimp [ord0, ord2] at this; omega
    have h12ne : ord1 ≠ ord2 := by intro h; have := congrArg Fin.val h; dsimp [ord1, ord2] at this; omega
    have hOrdEq01 : rv (Sum.inl ord0) = rv (Sum.inl ord1) := by
      have h1 := hPair ord0 ord2 h02ne
      have h2 := hPair ord1 ord2 h12ne
      have hEq : rv (Sum.inl ord0) * (rv (Sum.inl ord2) * rv (Sum.inr add0)) =
          rv (Sum.inl ord1) * (rv (Sum.inl ord2) * rv (Sum.inr add0)) := by
        rw [← mul_assoc, h1, ← mul_assoc, h2]
      exact mul_right_cancel hEq
    have hOrdAll : ∀ i : Fin (2 ^ r), rv (Sum.inl i) = rv (Sum.inl ord0) := by
      intro i
      by_cases hi0 : i = ord0
      · rw [hi0]
      · have h1 := hPair ord0 i (Ne.symm hi0)
        have h2 := hPair ord0 ord1 h01ne
        have hEq : rv (Sum.inl ord0) * rv (Sum.inl i) * rv (Sum.inr add0) =
            rv (Sum.inl ord0) * rv (Sum.inl ord1) * rv (Sum.inr add0) := h1.trans h2.symm
        exact (mul_left_cancel (mul_right_cancel hEq)).trans hOrdEq01.symm
    let a : Kˣ := rv (Sum.inl ord0)
    have hAddAll : ∀ s : Fin (2 ^ (r - 2)), rv (Sum.inr s) = (a ^ 2)⁻¹ := by
      intro s
      have h := hAdd s
      rw [hOrdEq01.symm] at h
      have hSq : a ^ 2 * rv (Sum.inr s) = 1 := by simpa [a, sq] using h
      exact eq_inv_of_mul_eq_one_right hSq
    have haN : a ^ (2 ^ r) = 1 := by
      have h := hrv (Finset.univ.image Sum.inl) (Finset.mem_insert_self _ _)
      rw [Finset.prod_image (fun _ _ _ _ h' => Sum.inl.inj h')] at h
      simp_rw [hOrdAll] at h
      simpa [a, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
    have haHalf : (a : K) ^ (2 ^ (r - 1)) = 1 := by
      by_contra hne
      exact hNoRoot ⟨(a : K), by simpa using congrArg Units.val haN, hne⟩
    rw [Fintype.prod_sum_type]
    simp_rw [hOrdAll, hAddAll]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    change a ^ (2 ^ r) * ((a ^ 2)⁻¹) ^ (2 ^ (r - 2)) = 1
    rw [haN, one_mul, inv_pow, ← pow_mul, hHalf, inv_eq_one]
    exact Units.ext (by simpa using haHalf)

/-- `a` has exact multiplicative order `n` in `K`: `a ^ n = 1` and `a ^ d ≠ 1` for all `0 < d < n`. -/
def HasExactMultOrder {K : Type} [Field K] (a : K) (n : ℕ) : Prop :=
  a ^ n = 1 ∧ ∀ d : ℕ, 0 < d → d < n → a ^ d ≠ 1

/-- Equivalent exact-order formulation of `powTwoCommonLeg_entails_iff`: entailment holds iff `K`
contains NO element of exact multiplicative order `2 ^ r`! -/
theorem powTwoCommonLeg_entails_iff_exactOrder (K : Type) [Field K] (r : ℕ) (hr : 2 ≤ r) :
    HyperTNEntailsK K (powTwoInc r) (exactPremSet (powTwoInc r) (powTwoPrem r hr)) ↔
      ¬ ∃ a : K, HasExactMultOrder a (2 ^ r) := by
  rw [powTwoCommonLeg_entails_iff K r hr]
  apply not_congr
  constructor
  · rintro ⟨a, haN, haHalf⟩
    refine ⟨a, haN, fun d hdPos hdLt had => ?_⟩
    have haNe : a ≠ 0 := by
      intro h0; rw [h0, zero_pow (Nat.two_pow_pos r).ne'] at haN; exact zero_ne_one haN
    -- Let `g := Nat.gcd d (2 ^ r)`: by Bézout, `a ^ g = 1`; and since `g ∣ 2 ^ r` and `g < 2 ^ r`,
    -- `g ∣ 2 ^ (r - 1)`, forcing `a ^ (2 ^ (r - 1)) = 1`, contradiction!
    have hGcdPow : a ^ (Nat.gcd d (2 ^ r)) = 1 := by
      have hBez := Nat.gcd_eq_gcd_ab d (2 ^ r)
      have hZpow : a ^ ((Nat.gcd d (2 ^ r) : ℕ) : ℤ) = 1 := by
        rw [hBez, zpow_add₀ haNe, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, had, haN,
            one_zpow, one_zpow, mul_one]
      simpa [zpow_natCast] using hZpow
    have hDvd2Pow : ∀ (m g : ℕ), g ∣ 2 ^ m → g < 2 ^ m → g ∣ 2 ^ (m - 1) := by
      intro m; induction m with
      | zero => intro g hd hlt; have hg0 : g = 0 := by simp at hlt; omega
                rw [hg0] at hd; simp at hd
      | succ m ihm =>
        intro g hd hlt
        simp only [Nat.add_sub_cancel]
        by_cases hg1 : g = 1
        · rw [hg1]; exact one_dvd _
        · have h2g : 2 ∣ g := by
            have hOdd : ¬ 2 ∣ g → Nat.Coprime g (2 ^ (m + 1)) := by
              intro hnd
              have hC2 : Nat.Coprime g 2 := by
                have hle : Nat.gcd g 2 ≤ 2 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right g 2)
                have hgt0 : 0 < Nat.gcd g 2 := Nat.pos_of_ne_zero (by
                  intro h0; have h0d : 0 ∣ 2 := h0 ▸ Nat.gcd_dvd_right g 2; simp at h0d)
                by_cases h2 : Nat.gcd g 2 = 2
                · exfalso; exact hnd (h2 ▸ Nat.gcd_dvd_left g 2)
                · exact show Nat.gcd g 2 = 1 by omega
              exact hC2.pow_right (m + 1)
            by_contra hnd
            have hCop := hOdd hnd
            have h1 : g ∣ 1 := by
              have h := Nat.dvd_gcd dvd_rfl hd
              rwa [hCop.gcd_eq_one] at h
            exact hg1 (Nat.eq_one_of_dvd_one h1)
          rcases h2g with ⟨g', rfl⟩
          have hd' : g' ∣ 2 ^ m := by
            rcases hd with ⟨c, hc⟩
            rw [pow_succ'] at hc
            exact ⟨c, by linarith⟩
          by_cases hEq : g' = 2 ^ m
          · exfalso; rw [pow_succ'] at hlt; omega
          · have hlt' : g' < 2 ^ m := lt_of_le_of_ne (Nat.le_of_dvd (Nat.two_pow_pos m) hd') hEq
            cases m with
            | zero =>
              rw [pow_zero] at hlt'
              have hg0 : g' = 0 := by omega
              subst hg0; simp at hd
            | succ m' =>
              have hsub := ihm g' hd' hlt'
              rw [pow_succ']
              exact mul_dvd_mul_left 2 (by simpa using hsub)
    have hgLt : Nat.gcd d (2 ^ r) < 2 ^ r := lt_of_le_of_lt (Nat.le_of_dvd hdPos (Nat.gcd_dvd_left d _)) hdLt
    have hgDvd : Nat.gcd d (2 ^ r) ∣ 2 ^ (r - 1) := hDvd2Pow r _ (Nat.gcd_dvd_right d _) hgLt
    rcases hgDvd with ⟨c, hc⟩
    apply haHalf
    rw [hc, pow_mul, hGcdPow, one_pow]
  · rintro ⟨a, haN, haMin⟩
    refine ⟨a, haN, haMin (2 ^ (r - 1)) (Nat.two_pow_pos _) (Nat.pow_lt_pow_right (by omega) (by omega))⟩

end Part3FieldGapAndRootOrders

/-! ==========================================================================
## Part 4 — Weighted Cycle Engine (`C₃`/`C₄`), Mixed `Θ(2,2,2)` &
##          Non-Rectangular `C₃ ∨ C₄` Partial Closures + Sharp Witnesses
========================================================================== -/

section Part4aCubicRootsAndDim2Matrices

/-- Every depressed real cubic `t ^ 3 + p * t + q = 0` has a real root (proved via `sSup`,
with zero `Analysis` or `Topology` imports!). -/
lemma exists_real_cubic_root (p q : ℝ) : ∃ t : ℝ, t ^ 3 + p * t + q = 0 := by
  let f : ℝ → ℝ := fun t => t ^ 3 + p * t + q
  let S : Set ℝ := { t : ℝ | f t ≤ 0 }
  let B : ℝ := 1 + |p| + |q|
  have hB_ge1 : 1 ≤ B := by dsimp [B]; linarith [abs_nonneg p, abs_nonneg q]
  have hNE : S.Nonempty := by
    refine ⟨-B, ?_⟩
    change (-B) ^ 3 + p * (-B) + q ≤ 0
    have hp : -p * B ≤ |p| * B := by
      have : -p ≤ |p| := neg_le_abs p
      nlinarith
    have hq : q ≤ |q| := le_abs_self q
    have hB2 : B ^ 2 ≥ B := by nlinarith
    have hB3 : B ^ 3 ≥ (1 + |p| + |q|) * B := by nlinarith
    nlinarith [abs_nonneg p, abs_nonneg q]
  have hBdd : BddAbove S := by
    refine ⟨B, fun t ht => ?_⟩
    by_contra hgt
    push Not at hgt
    have ht1 : 1 < t := lt_of_le_of_lt hB_ge1 hgt
    have hp : -(|p| * t) ≤ p * t := by
      have : -|p| ≤ p := neg_abs_le p
      nlinarith
    have hq : -|q| ≤ q := neg_abs_le q
    have ht3 : t ^ 3 > (1 + |p| + |q|) * t := by
      have h1 : t ^ 2 > t := by nlinarith
      have h2 : t ^ 2 > B := by linarith
      nlinarith
    have hpos : 0 < f t := by
      dsimp only [f]
      nlinarith [abs_nonneg p, abs_nonneg q]
    exact not_lt_of_ge ht hpos
  let t₀ : ℝ := sSup S
  let M : ℝ := 3 * t₀ ^ 2 + 3 * |t₀| + 2 + |p|
  have hM_pos : 0 < M := by dsimp [M]; nlinarith [sq_nonneg t₀, abs_nonneg t₀, abs_nonneg p]
  have hLip : ∀ δ : ℝ, |δ| ≤ 1 → |f (t₀ + δ) - f t₀| ≤ M * |δ| := by
    intro δ hδ
    have hEq : f (t₀ + δ) - f t₀ = δ * (3 * t₀ ^ 2 + 3 * t₀ * δ + δ ^ 2 + p) := by
      dsimp only [f]; ring
    rw [hEq, abs_mul]
    have hBnd : |3 * t₀ ^ 2 + 3 * t₀ * δ + δ ^ 2 + p| ≤ M := by
      have h1 : |3 * t₀ * δ| ≤ 3 * |t₀| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
        nlinarith [abs_nonneg t₀]
      have h2 : δ ^ 2 ≤ 1 := by
        have := abs_le.mp hδ; nlinarith
      have h3 : |3 * t₀ ^ 2 + 3 * t₀ * δ + δ ^ 2 + p| ≤
          |3 * t₀ ^ 2| + |3 * t₀ * δ| + |δ ^ 2| + |p| := by
        calc _ ≤ |3 * t₀ ^ 2 + 3 * t₀ * δ + δ ^ 2| + |p| := abs_add_le _ _
          _ ≤ |3 * t₀ ^ 2 + 3 * t₀ * δ| + |δ ^ 2| + |p| := by linarith [abs_add_le (3 * t₀ ^ 2 + 3 * t₀ * δ) (δ ^ 2)]
          _ ≤ |3 * t₀ ^ 2| + |3 * t₀ * δ| + |δ ^ 2| + |p| := by linarith [abs_add_le (3 * t₀ ^ 2) (3 * t₀ * δ)]
      rw [abs_of_nonneg (by positivity : 0 ≤ 3 * t₀ ^ 2),
          abs_of_nonneg (sq_nonneg δ)] at h3
      dsimp only [M]; linarith
    calc |δ| * |3 * t₀ ^ 2 + 3 * t₀ * δ + δ ^ 2 + p| ≤ |δ| * M :=
          mul_le_mul_of_nonneg_left hBnd (abs_nonneg δ)
      _ = M * |δ| := mul_comm _ _
  refine ⟨t₀, ?_⟩
  rcases lt_trichotomy (f t₀) 0 with hlt | heq | hgt
  · exfalso
    let ε : ℝ := min 1 ((-f t₀) / (2 * M))
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (neg_pos.mpr hlt) (by positivity))
    have hε_le1 : |ε| ≤ 1 := by rw [abs_of_pos hε_pos]; exact min_le_left _ _
    have hε_leM : M * ε ≤ (-f t₀) / 2 := by
      have h1 : ε ≤ (-f t₀) / (2 * M) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hM_pos)
      have hMne : M ≠ 0 := ne_of_gt hM_pos
      have h3 : M * ((-f t₀) / (2 * M)) = (-f t₀) / 2 := by field_simp [hMne]
      linarith
    have hft : f (t₀ + ε) ≤ 0 := by
      have hL := hLip ε hε_le1
      rw [abs_of_pos hε_pos] at hL
      have := (abs_le.mp hL).2
      linarith
    have hLe := le_csSup hBdd hft
    linarith
  · exact heq
  · exfalso
    let ε : ℝ := min 1 ((f t₀) / (2 * M))
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hgt (by positivity))
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have hε_leM : M * ε ≤ (f t₀) / 2 := by
      have h1 : ε ≤ (f t₀) / (2 * M) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hM_pos)
      have hMne : M ≠ 0 := ne_of_gt hM_pos
      have h3 : M * ((f t₀) / (2 * M)) = (f t₀) / 2 := by field_simp [hMne]
      linarith
    have hUb : t₀ - ε ∈ upperBounds S := by
      intro t ht
      have htLe : t ≤ t₀ := le_csSup hBdd ht
      by_contra hgt'
      push Not at hgt'
      let δ := t - t₀
      have hδAbs : |δ| ≤ ε := by
        rw [abs_le]; constructor <;> dsimp [δ] <;> linarith
      have hL := hLip δ (hδAbs.trans hε_le1)
      have hSub : f (t₀ + δ) = f t := by congr 1; dsimp [δ]; ring
      rw [hSub] at hL
      have := (abs_le.mp hL).1
      have hMul : M * |δ| ≤ M * ε := mul_le_mul_of_nonneg_left hδAbs (le_of_lt hM_pos)
      have hpos : 0 < f t := by linarith
      exact not_lt_of_ge ht hpos
    have hSupLe : t₀ ≤ t₀ - ε := csSup_le hNE hUb
    linarith

/-- Every real number has a real cube root (zero `Analysis` imports). -/
lemma exists_real_cbrt (y : ℝ) : ∃ c : ℝ, c ^ 3 = y := by
  rcases exists_real_cubic_root 0 (-y) with ⟨c, hc⟩
  exact ⟨c, by linarith⟩

/-- Every complex number has a complex cube root (zero `Analysis` imports). -/
lemma exists_complex_cbrt (γ : ℂ) : ∃ c : ℂ, c ^ 3 = γ := by
  by_cases h0 : γ = 0
  · exact ⟨0, by simp [h0]⟩
  · have hNormPos : 0 < γ.re ^ 2 + γ.im ^ 2 := by
      by_contra hle; push Not at hle
      have hre : γ.re = 0 := by nlinarith [sq_nonneg γ.re, sq_nonneg γ.im]
      have him : γ.im = 0 := by nlinarith [sq_nonneg γ.re, sq_nonneg γ.im]
      exact h0 (Complex.ext hre him)
    let r : ℝ := Real.sqrt (γ.re ^ 2 + γ.im ^ 2)
    have hrPos : 0 < r := Real.sqrt_pos.mpr hNormPos
    have hrSq : r ^ 2 = γ.re ^ 2 + γ.im ^ 2 := Real.sq_sqrt (le_of_lt hNormPos)
    rcases exists_real_cbrt r with ⟨ρ, hρ⟩
    let u : ℝ := γ.re / r
    let v : ℝ := γ.im / r
    have huv : u ^ 2 + v ^ 2 = 1 := by
      dsimp only [u, v]
      have hrNe : r ≠ 0 := ne_of_gt hrPos
      field_simp [hrNe]
      linarith [hrSq]
    have huBnd : -1 ≤ u ∧ u ≤ 1 := ⟨by nlinarith [sq_nonneg v], by nlinarith [sq_nonneg v]⟩
    rcases exists_real_cubic_root (-3 / 4) (-u / 4) with ⟨t, ht⟩
    have htEq : 4 * t ^ 3 - 3 * t = u := by linarith
    have htSq : t ^ 2 ≤ 1 := by
      by_contra hgt; push Not at hgt
      rcases lt_or_gt_of_ne (show t ≠ 0 by nlinarith) with hneg | hpos
      · have : t < -1 := by nlinarith
        have : 4 * t ^ 3 - 3 * t < -1 := by nlinarith
        linarith
      · have : 1 < t := by nlinarith
        have : 1 < 4 * t ^ 3 - 3 * t := by nlinarith
        linarith
    let s₀ : ℝ := Real.sqrt (1 - t ^ 2)
    have hs₀Sq : s₀ ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by linarith)
    have hVsq : ((3 * t ^ 2 - s₀ ^ 2) * s₀) ^ 2 = v ^ 2 := by
      calc ((3 * t ^ 2 - s₀ ^ 2) * s₀) ^ 2
          = (3 * t ^ 2 - (1 - t ^ 2)) ^ 2 * (1 - t ^ 2) := by
            rw [mul_pow, hs₀Sq]
        _ = 1 - (4 * t ^ 3 - 3 * t) ^ 2 := by ring
        _ = 1 - u ^ 2 := by rw [htEq]
        _ = v ^ 2 := by linarith
    have hsChoice : ∃ s : ℝ, s ^ 2 = 1 - t ^ 2 ∧ (3 * t ^ 2 - s ^ 2) * s = v := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hVsq with hpos | hneg
      · exact ⟨s₀, hs₀Sq, hpos⟩
      · refine ⟨-s₀, by nlinarith [hs₀Sq], ?_⟩
        calc (3 * t ^ 2 - (-s₀) ^ 2) * (-s₀) = -((3 * t ^ 2 - s₀ ^ 2) * s₀) := by ring
          _ = v := by linarith
    rcases hsChoice with ⟨s, hsSq, hsV⟩
    refine ⟨⟨ρ * t, ρ * s⟩, ?_⟩
    have hRe : ((⟨ρ * t, ρ * s⟩ : ℂ) ^ 3).re = γ.re := by
      have hExpand : (⟨ρ * t, ρ * s⟩ : ℂ) ^ 3 =
          ⟨ρ ^ 3 * (t ^ 3 - 3 * t * s ^ 2), ρ ^ 3 * (3 * t ^ 2 * s - s ^ 3)⟩ := by
        rw [pow_succ, pow_two]; apply Complex.ext <;> simp <;> ring
      rw [hExpand]; dsimp only
      have h1 : t ^ 3 - 3 * t * s ^ 2 = u := by rw [hsSq]; linarith
      rw [hρ, h1]; dsimp only [u]; field_simp [ne_of_gt hrPos]
    have hIm : ((⟨ρ * t, ρ * s⟩ : ℂ) ^ 3).im = γ.im := by
      have hExpand : (⟨ρ * t, ρ * s⟩ : ℂ) ^ 3 =
          ⟨ρ ^ 3 * (t ^ 3 - 3 * t * s ^ 2), ρ ^ 3 * (3 * t ^ 2 * s - s ^ 3)⟩ := by
        rw [pow_succ, pow_two]; apply Complex.ext <;> simp <;> ring
      rw [hExpand]; dsimp only
      have h2 : 3 * t ^ 2 * s - s ^ 3 = v := by linear_combination hsV
      rw [hρ, h2]; dsimp only [v]; field_simp [ne_of_gt hrPos]
    exact Complex.ext hRe hIm

/-- Fields supporting cube-root construction (`2 ≠ 0`, `3 ≠ 0`, and existence of cube roots):
satisfied by both `ℝ` and `ℂ` with ZERO `Analysis` imports! -/
class HasCubeRoots23 (K : Type) [Field K] : Prop where
  two_ne_zero : (2 : K) ≠ 0
  three_ne_zero : (3 : K) ≠ 0
  exists_cbrt : ∀ γ : K, ∃ c : K, c ^ 3 = γ

instance : HasCubeRoots23 ℝ where
  two_ne_zero := by norm_num
  three_ne_zero := by norm_num
  exists_cbrt := exists_real_cbrt

instance : HasCubeRoots23 ℂ where
  two_ne_zero := by norm_num
  three_ne_zero := by norm_num
  exists_cbrt := exists_complex_cbrt

/-- Explicit `2 × 2` commuting invertible matrices `M, N` over ANY field `K` with `2 ≠ 0`
satisfying `tr M = tr N ≠ 0` and `M ^ 2 = γ • N ^ 2` for any `γ : Kˣ`, `γ ≠ 1`! -/
lemma exists_dim2_root_matrices_g2 {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    (γ : Kˣ) (hγ : γ ≠ 1) :
    ∃ M N : (Matrix (Fin 2) (Fin 2) K)ˣ,
      M * N = N * M ∧
      (M : Matrix (Fin 2) (Fin 2) K).trace = (N : Matrix (Fin 2) (Fin 2) K).trace ∧
      (N : Matrix (Fin 2) (Fin 2) K).trace ≠ 0 ∧
      (M ^ 2 : Matrix (Fin 2) (Fin 2) K) = (γ : K) • (N ^ 2 : Matrix (Fin 2) (Fin 2) K) := by
  let g : K := γ
  have hg0 : g ≠ 0 := γ.ne_zero
  have hg1 : g ≠ 1 := fun h => hγ (Units.ext h)
  let Mmat : Matrix (Fin 2) (Fin 2) K := !![g, g ^ 2; g, g]
  let Nmat : Matrix (Fin 2) (Fin 2) K := !![g, g; 1, g]
  have hDetN : Nmat.det ≠ 0 := by
    rw [Matrix.det_fin_two]; simp only [Nmat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hfac : g * g - g * 1 = g * (g - 1) := by ring
    rw [hfac]; exact mul_ne_zero hg0 (sub_ne_zero.mpr hg1)
  have hDetM : Mmat.det ≠ 0 := by
    rw [Matrix.det_fin_two]; simp only [Mmat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hfac : g * g - g ^ 2 * g = -(g ^ 2 * (g - 1)) := by ring
    rw [hfac]; exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hg0) (sub_ne_zero.mpr hg1))
  let M : (Matrix (Fin 2) (Fin 2) K)ˣ := Matrix.nonsingInvUnit Mmat (isUnit_iff_ne_zero.mpr hDetM)
  let N : (Matrix (Fin 2) (Fin 2) K)ˣ := Matrix.nonsingInvUnit Nmat (isUnit_iff_ne_zero.mpr hDetN)
  refine ⟨M, N, ?_, ?_, ?_, ?_⟩
  · apply Units.ext
    change Mmat * Nmat = Nmat * Mmat
    ext i j; fin_cases i <;> fin_cases j <;> simp [Mmat, Nmat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · change Mmat.trace = Nmat.trace
    simp [Mmat, Nmat, Matrix.trace, Fin.sum_univ_two]
  · change Nmat.trace ≠ 0
    simp only [Nmat, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have : g + g = 2 * g := by ring
    rw [this]; exact mul_ne_zero h2 hg0
  · change Mmat ^ 2 = g • Nmat ^ 2
    rw [sq, sq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Mmat, Nmat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Explicit `2 × 2` commuting invertible matrices `M, N` over ANY field `K` with `HasCubeRoots23 K`
satisfying `tr M = tr N ≠ 0` and `M ^ 3 = γ • N ^ 3` for any `γ : Kˣ`, `γ ≠ 1`! -/
lemma exists_dim2_root_matrices_g3 {K : Type} [Field K] [HasCubeRoots23 K]
    (γ : Kˣ) (hγ : γ ≠ 1) :
    ∃ M N : (Matrix (Fin 2) (Fin 2) K)ˣ,
      M * N = N * M ∧
      (M : Matrix (Fin 2) (Fin 2) K).trace = (N : Matrix (Fin 2) (Fin 2) K).trace ∧
      (N : Matrix (Fin 2) (Fin 2) K).trace ≠ 0 ∧
      (M ^ 3 : Matrix (Fin 2) (Fin 2) K) = (γ : K) • (N ^ 3 : Matrix (Fin 2) (Fin 2) K) := by
  rcases HasCubeRoots23.exists_cbrt (γ : K) with ⟨c, hc⟩
  have hc0 : c ≠ 0 := by intro h; rw [h, zero_pow (by decide)] at hc; exact γ.ne_zero hc.symm
  have hc3Ne1 : c ^ 3 ≠ 1 := by rw [hc]; exact fun h => hγ (Units.ext h)
  have h1cc : 1 + c + c ^ 2 ≠ 0 := by
    intro h; apply hc3Ne1
    have : c ^ 3 - 1 = (c - 1) * (1 + c + c ^ 2) := by ring
    rw [h, mul_zero] at this; exact sub_eq_zero.mp this
  let R : Matrix (Fin 2) (Fin 2) K := !![0, -c ^ 2; 1, -c]
  let Nmat : Matrix (Fin 2) (Fin 2) K := (c - c ^ 2) • (1 : Matrix (Fin 2) (Fin 2) K) + (2 + c) • R
  let Mmat : Matrix (Fin 2) (Fin 2) K := R * Nmat
  have hDetR : R.det ≠ 0 := by
    rw [Matrix.det_fin_two]; simp only [R, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have : 0 * -c - -c ^ 2 * 1 = c ^ 2 := by ring
    rw [this]; exact pow_ne_zero 2 hc0
  have hDetN : Nmat.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [Nmat, R, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
    have hfac : ((c - c ^ 2) * 1 + (2 + c) * 0) * ((c - c ^ 2) * 1 + (2 + c) * -c) -
        ((c - c ^ 2) * 0 + (2 + c) * -c ^ 2) * ((c - c ^ 2) * 0 + (2 + c) * 1) =
        3 * c ^ 2 * (1 + c + c ^ 2) := by ring
    rw [hfac]
    exact mul_ne_zero (mul_ne_zero HasCubeRoots23.three_ne_zero (pow_ne_zero 2 hc0)) h1cc
  have hDetM : Mmat.det ≠ 0 := by
    dsimp only [Mmat]; rw [Matrix.det_mul]; exact mul_ne_zero hDetR hDetN
  let M : (Matrix (Fin 2) (Fin 2) K)ˣ := Matrix.nonsingInvUnit Mmat (isUnit_iff_ne_zero.mpr hDetM)
  let N : (Matrix (Fin 2) (Fin 2) K)ˣ := Matrix.nonsingInvUnit Nmat (isUnit_iff_ne_zero.mpr hDetN)
  have hRN : R * Nmat = Nmat * R := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Nmat, R, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hR3 : R ^ 3 = (γ : K) • (1 : Matrix (Fin 2) (Fin 2) K) := by
    rw [pow_succ, pow_two, ← hc]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  refine ⟨M, N, ?_, ?_, ?_, ?_⟩
  · apply Units.ext; change (R * Nmat) * Nmat = Nmat * (R * Nmat)
    rw [← Matrix.mul_assoc, hRN, Matrix.mul_assoc]
  · change Mmat.trace = Nmat.trace
    simp only [Mmat, Nmat, R, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
    ring
  · change Nmat.trace ≠ 0
    simp only [Nmat, R, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte]
    have htr : (c - c ^ 2) * 1 + (2 + c) * 0 + ((c - c ^ 2) * 1 + (2 + c) * -c) =
        -(3 * c ^ 2) := by ring
    rw [htr]; exact neg_ne_zero.mpr (mul_ne_zero HasCubeRoots23.three_ne_zero (pow_ne_zero 2 hc0))
  · change Mmat ^ 3 = (γ : K) • Nmat ^ 3
    have hCommPow : (R * Nmat) ^ 3 = R ^ 3 * Nmat ^ 3 := by
      calc (R * Nmat) ^ 3 = R * Nmat * (R * Nmat) * (R * Nmat) := by rw [pow_succ, pow_two]
        _ = R * (Nmat * R) * (Nmat * R) * Nmat := by simp only [Matrix.mul_assoc]
        _ = R * (R * Nmat) * (R * Nmat) * Nmat := by rw [hRN]
        _ = R * R * (Nmat * R) * Nmat * Nmat := by simp only [Matrix.mul_assoc]
        _ = R * R * (R * Nmat) * Nmat * Nmat := by rw [hRN]
        _ = R ^ 3 * Nmat ^ 3 := by
            rw [pow_succ R 2, pow_two R, pow_succ Nmat 2, pow_two Nmat]
            simp only [Matrix.mul_assoc]
    rw [show Mmat = R * Nmat from rfl, hCommPow, hR3, smul_mul_assoc, Matrix.one_mul]

/-- Explicit `2 × 2` invertible matrix `M` with `M ^ g = 1` and `tr M ≠ 2` for `g = 2, 3`
(for the non-full-projection `g > 1` case). -/
lemma exists_dim2_torsion_matrix {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {g : ℕ} (hg : g = 2 ∨ g = 3) :
    ∃ M : (Matrix (Fin 2) (Fin 2) K)ˣ,
      (M ^ g : Matrix (Fin 2) (Fin 2) K) = 1 ∧
      (M : Matrix (Fin 2) (Fin 2) K).trace ≠ (1 : Matrix (Fin 2) (Fin 2) K).trace := by
  rcases hg with rfl | rfl
  · let Mmat : Matrix (Fin 2) (Fin 2) K := !![1, 0; 0, -1]
    have hDet : Mmat.det ≠ 0 := by
      rw [Matrix.det_fin_two]; simp [Mmat]
    let M : (Matrix (Fin 2) (Fin 2) K)ˣ := Matrix.nonsingInvUnit Mmat (isUnit_iff_ne_zero.mpr hDet)
    refine ⟨M, ?_, ?_⟩
    · change Mmat ^ 2 = 1; rw [sq]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Mmat, Matrix.mul_apply, Fin.sum_univ_two]
    · change Mmat.trace ≠ (1 : Matrix (Fin 2) (Fin 2) K).trace
      simp only [Mmat, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.one_apply_eq]
      intro h; apply h2; linear_combination -h
  · let Mmat : Matrix (Fin 2) (Fin 2) K := !![0, -1; 1, -1]
    have hDet : Mmat.det ≠ 0 := by
      rw [Matrix.det_fin_two]; simp [Mmat]
    let M : (Matrix (Fin 2) (Fin 2) K)ˣ := Matrix.nonsingInvUnit Mmat (isUnit_iff_ne_zero.mpr hDet)
    refine ⟨M, ?_, ?_⟩
    · change Mmat ^ 3 = 1; rw [pow_succ, pow_two]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Mmat, Matrix.mul_apply, Fin.sum_univ_two]
    · change Mmat.trace ≠ (1 : Matrix (Fin 2) (Fin 2) K).trace
      simp only [Mmat, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.one_apply_eq]
      intro h; apply h3; linear_combination -h

end Part4aCubicRootsAndDim2Matrices

/-! ### 4b. Weighted Cycle Engine on `C_L` (`L ∈ {3, 4}`) Over Arbitrary Fields -/

section Part4bWeightedCycleEngine

/-- Polymorphic basis trace of an endomorphism `f : V →ₗ[K] V` over any field `K`. -/
private noncomputable def basisTraceK {K ι V : Type*} [Field K] [Fintype ι] [AddCommGroup V] [Module K V]
    (b : Module.Basis ι K V) (f : V →ₗ[K] V) : K :=
  ∑ i : ι, b.repr (f (b i)) i

private lemma basisTraceK_smul {K ι V : Type*} [Field K] [Fintype ι] [AddCommGroup V] [Module K V]
    (b : Module.Basis ι K V) (c : K) (f : V →ₗ[K] V) :
    basisTraceK b (c • f) = c * basisTraceK b f := by
  unfold basisTraceK
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  simp [map_smul]

private lemma basisTraceK_comp_comm {K ι₁ ι₂ V₁ V₂ : Type*} [Field K] [Fintype ι₁] [Fintype ι₂]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    (b₁ : Module.Basis ι₁ K V₁) (b₂ : Module.Basis ι₂ K V₂)
    (f : V₁ →ₗ[K] V₂) (g : V₂ →ₗ[K] V₁) :
    basisTraceK b₁ (g.comp f) = basisTraceK b₂ (f.comp g) := by
  unfold basisTraceK
  have hL : ∀ i : ι₁, b₁.repr ((g.comp f) (b₁ i)) i =
      ∑ j : ι₂, b₂.repr (f (b₁ i)) j * b₁.repr (g (b₂ j)) i := by
    intro i
    have hExp : f (b₁ i) = ∑ j : ι₂, b₂.repr (f (b₁ i)) j • b₂ j := (b₂.sum_repr _).symm
    simp only [LinearMap.comp_apply]
    conv_lhs => rw [hExp]
    rw [map_sum, map_sum, Finset.sum_apply']
    apply Finset.sum_congr rfl; intro j _
    rw [map_smul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hR : ∀ j : ι₂, b₂.repr ((f.comp g) (b₂ j)) j =
      ∑ i : ι₁, b₁.repr (g (b₂ j)) i * b₂.repr (f (b₁ i)) j := by
    intro j
    have hExp : g (b₂ j) = ∑ i : ι₁, b₁.repr (g (b₂ j)) i • b₁ i := (b₁.sum_repr _).symm
    simp only [LinearMap.comp_apply]
    conv_lhs => rw [hExp]
    rw [map_sum, map_sum, Finset.sum_apply']
    apply Finset.sum_congr rfl; intro i _
    rw [map_smul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [hL, hR]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _
  ring

private lemma basisTraceK_conj {K ι₁ ι₂ V₁ V₂ : Type*} [Field K] [Fintype ι₁] [Fintype ι₂]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    (b₁ : Module.Basis ι₁ K V₁) (b₂ : Module.Basis ι₂ K V₂)
    (e : V₁ ≃ₗ[K] V₂) (f : V₁ →ₗ[K] V₁) (g : V₂ →ₗ[K] V₂)
    (hconj : ∀ x : V₁, e (f x) = g (e x)) :
    basisTraceK b₁ f = basisTraceK b₂ g := by
  have h1 : f = (e.symm.toLinearMap.comp g).comp e.toLinearMap := by
    ext x; simp [← hconj x]
  have h2 : g = e.toLinearMap.comp (e.symm.toLinearMap.comp g) := by
    ext y; simp
  rw [h1, basisTraceK_comp_comm b₁ b₂ e.toLinearMap (e.symm.toLinearMap.comp g), ← h2]

private lemma isCompl_proj_addK {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {U N : Submodule K V} (hUN : IsCompl U N) (x : V) :
    (U.projectionOnto N hUN x).val + (N.projectionOnto U hUN.symm x).val = x := by
  have hx : x ∈ U ⊔ N := by rw [hUN.codisjoint.eq_top]; trivial
  rcases Submodule.mem_sup.mp hx with ⟨u, hu, n, hn, rfl⟩
  rw [map_add, map_add, Submodule.projectionOnto_apply_left hUN ⟨u, hu⟩,
    Submodule.projectionOnto_apply_right hUN ⟨n, hn⟩,
    Submodule.projectionOnto_apply_right hUN.symm ⟨u, hu⟩,
    Submodule.projectionOnto_apply_left hUN.symm ⟨n, hn⟩]
  simp

private lemma basisTraceK_add_of_isCompl {K ι V : Type*} [Field K] [Fintype ι]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (b : Module.Basis ι K V) {U N : Submodule K V} (hUN : IsCompl U N)
    (f : V →ₗ[K] V) (hU : ∀ u ∈ U, f u ∈ U) :
    let fU : U →ₗ[K] U := f.restrict (fun u hu => hU u hu)
    let πN : V →ₗ[K] N := N.projectionOnto U hUN.symm
    let fN : N →ₗ[K] N := πN.comp (f.comp N.subtype)
    basisTraceK b f =
      basisTraceK (Module.finBasis K U) fU + basisTraceK (Module.finBasis K N) fN := by
  intro fU πN fN
  let e : (U × N) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl U N hUN
  let bU := Module.finBasis K U
  let bN := Module.finBasis K N
  let bProd := bU.prod bN
  let bV := bProd.map e
  have hind : basisTraceK b f = basisTraceK bV f := by
    simpa using basisTraceK_comp_comm b bV f LinearMap.id
  rw [hind]
  unfold basisTraceK
  rw [Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl; intro i _
    have hmap : e (bProd (Sum.inl i)) = (bU i).val := by simp [bProd, e]
    have hfu : f (bV (Sum.inl i)) = e (fU (bU i), 0) := by simp [bV, hmap, e, fU]
    rw [hfu]
    have hrep : bV.repr (e (fU (bU i), 0)) = bProd.repr (fU (bU i), 0) := by simp [bV]
    rw [hrep]; simp only [bProd, Module.Basis.prod_repr_inl]; rfl
  · apply Finset.sum_congr rfl; intro j _
    have hmap : e (bProd (Sum.inr j)) = (bN j).val := by simp [bProd, e]
    let πU : V →ₗ[K] U := U.projectionOnto N hUN
    have hdecomp : f (bN j).val = (πU (f (bN j).val)).val + (πN (f (bN j).val)).val :=
      (isCompl_proj_addK hUN (f (bN j).val)).symm
    have hfe : f (bV (Sum.inr j)) = e (πU (f (bN j).val), fN (bN j)) := by
      change f (e (bProd (Sum.inr j))) = (πU (f (bN j).val)).val + (fN (bN j)).val
      rw [hmap]; exact hdecomp
    rw [hfe]
    have hrep : bV.repr (e (πU (f (bN j).val), fN (bN j))) =
        bProd.repr (πU (f (bN j).val), fN (bN j)) := by simp [bV]
    rw [hrep]; simp only [bProd, Module.Basis.prod_repr_inr]; rfl

private lemma end_pow_succ_applyK {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : V →ₗ[K] V) (m : ℕ) (x : V) : (f ^ (m + 1)) x = f ((f ^ m) x) := by rw [pow_succ']; rfl

private lemma end_pow_succ_apply_rightK {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : V →ₗ[K] V) (m : ℕ) (x : V) : (f ^ (m + 1)) x = (f ^ m) (f x) := by rw [pow_succ]; rfl

private lemma basisTraceK_nilpotent_eq_zero {K : Type*} [Field K] :
    ∀ (d : ℕ) {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
      (_ : Module.finrank K V = d) (f : V →ₗ[K] V) (k : ℕ) (_ : f ^ k = 0),
      basisTraceK (Module.finBasis K V) f = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ _ hd f k hk
    by_cases h0 : d = 0
    · unfold basisTraceK
      apply Finset.sum_eq_zero; intro i _; exact absurd i.2 (by omega)
    · have hK_ne : LinearMap.ker f ≠ ⊥ := by
        intro hbot
        have hnz : ∃ x : V, x ≠ 0 := by
          by_contra hall; push Not at hall
          have hsub : Subsingleton V := ⟨fun a b => by rw [hall a, hall b]⟩
          have : Module.finrank K V = 0 := Module.finrank_zero_of_subsingleton
          omega
        rcases hnz with ⟨x, hx⟩
        have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hbot
        have hpow_nz : ∀ m : ℕ, (f ^ m) x ≠ 0 := by
          intro m; induction m with
          | zero => simpa using hx
          | succ m ihm =>
            intro h0'; apply ihm; rw [end_pow_succ_applyK] at h0'; exact hinj (by simpa using h0')
        exact hpow_nz k (by rw [hk]; rfl)
      have hK_pos : 0 < Module.finrank K (LinearMap.ker f) := by
        by_contra hle
        exact hK_ne (Submodule.finrank_eq_zero.mp (by omega))
      rcases Submodule.exists_isCompl (LinearMap.ker f) with ⟨T, hKT⟩
      have hUinv : ∀ u ∈ LinearMap.ker f, f u ∈ LinearMap.ker f := by
        intro u hu; rw [LinearMap.mem_ker] at hu ⊢; rw [hu, map_zero]
      rw [basisTraceK_add_of_isCompl (Module.finBasis K V) hKT f hUinv]
      have htrK : basisTraceK (Module.finBasis K (LinearMap.ker f))
          (f.restrict (fun u hu => hUinv u hu)) = 0 := by
        unfold basisTraceK
        apply Finset.sum_eq_zero; intro i _
        have hi : f (Module.finBasis K (LinearMap.ker f) i).val = 0 :=
          (Module.finBasis K (LinearMap.ker f) i).2
        have hzero : (f.restrict (fun u hu => hUinv u hu)) (Module.finBasis K (LinearMap.ker f) i) = 0 :=
          Subtype.ext hi
        rw [hzero, map_zero]; rfl
      let πT : V →ₗ[K] T := T.projectionOnto (LinearMap.ker f) hKT.symm
      let fT : T →ₗ[K] T := πT.comp (f.comp T.subtype)
      have hcomm : ∀ x : V, fT (πT x) = πT (f x) := by
        intro x
        let πK : V →ₗ[K] LinearMap.ker f := (LinearMap.ker f).projectionOnto T hKT
        have hx : x = (πK x).val + (πT x).val := (isCompl_proj_addK hKT x).symm
        have hfx : f x = f (πT x).val := by conv_lhs => rw [hx]; rw [map_add, (πK x).2, zero_add]
        simp [fT, hfx]
      have hpow : ∀ m : ℕ, ∀ x : V, (fT ^ m) (πT x) = πT ((f ^ m) x) := by
        intro m; induction m with
        | zero => intro x; rfl
        | succ m ihm => intro x; rw [end_pow_succ_applyK, end_pow_succ_applyK, ihm, hcomm]
      have hfTk : fT ^ k = 0 := by
        apply LinearMap.ext; intro t
        have ht : πT t.val = t := Submodule.projectionOnto_apply_left hKT.symm t
        rw [← ht, hpow k t.val, hk]; simp
      have hTlt : Module.finrank K T < d := by
        have hadd := Submodule.finrank_add_eq_of_isCompl hKT; omega
      rw [htrK, ih (Module.finrank K T) hTlt rfl fT k hfTk, add_zero]

private lemma fitting_isComplK {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (f : V →ₗ[K] V) {N : ℕ} (hN : Module.finrank K V ≤ N) :
    IsCompl (LinearMap.range (f ^ N)) (LinearMap.ker (f ^ N)) := by
  have hmono : ∀ m : ℕ, LinearMap.ker (f ^ m) ≤ LinearMap.ker (f ^ (m + 1)) := by
    intro m x hx; rw [LinearMap.mem_ker] at hx ⊢; rw [end_pow_succ_applyK, hx, map_zero]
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
            rw [← end_pow_succ_apply_rightK]; congr 1
          rw [this, hx]
        rw [ihr] at hfx
        have hx1 : x ∈ LinearMap.ker (f ^ (m + 1)) := by
          rw [LinearMap.mem_ker, end_pow_succ_apply_rightK]; exact hfx
        rwa [← hm] at hx1
      · intro x hx
        have h1 : x ∈ LinearMap.ker (f ^ (m + r)) := ihr.symm ▸ hx
        exact hmono (m + r) h1
  have hEqStab : LinearMap.ker (f ^ N) = LinearMap.ker (f ^ (2 * N)) := by
    by_cases hEx : ∃ m < N, LinearMap.ker (f ^ m) = LinearMap.ker (f ^ (m + 1))
    · rcases hEx with ⟨m, hmLt, hmEq⟩
      have h1 : LinearMap.ker (f ^ N) = LinearMap.ker (f ^ m) := by
        rw [show N = m + (N - m) by omega]; exact hstab m hmEq (N - m)
      have h2 : LinearMap.ker (f ^ (2 * N)) = LinearMap.ker (f ^ m) := by
        rw [show 2 * N = m + (2 * N - m) by omega]; exact hstab m hmEq (2 * N - m)
      exact h1.trans h2.symm
    · push Not at hEx
      have hGrow : ∀ m ≤ N, m ≤ Module.finrank K (LinearMap.ker (f ^ m)) := by
        intro m; induction m with
        | zero => intro _; omega
        | succ m ihm =>
          intro hle
          have hlt : LinearMap.ker (f ^ m) < LinearMap.ker (f ^ (m + 1)) :=
            lt_of_le_of_ne (hmono m) (hEx m (by omega))
          have hfl := Submodule.finrank_lt_finrank_of_lt hlt
          have := ihm (by omega); omega
      have hTop : LinearMap.ker (f ^ N) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have h1 := hGrow N le_rfl
        have h2 := Submodule.finrank_le (LinearMap.ker (f ^ N))
        omega
      apply le_antisymm
      · intro x hx
        rw [LinearMap.mem_ker] at hx ⊢
        rw [show 2 * N = N + N by omega, pow_add, mul_apply_eq_comp, hx, map_zero]
      · intro x _; rw [hTop]; trivial
  have hDisj : Disjoint (LinearMap.range (f ^ N)) (LinearMap.ker (f ^ N)) := by
    rw [Submodule.disjoint_def]
    rintro x ⟨y, rfl⟩ hxKer
    have hy2 : y ∈ LinearMap.ker (f ^ (2 * N)) := by
      rw [LinearMap.mem_ker, show 2 * N = N + N by omega, pow_add, mul_apply_eq_comp]
      exact hxKer
    rw [← hEqStab] at hy2
    exact hy2
  have hCodisj : Codisjoint (LinearMap.range (f ^ N)) (LinearMap.ker (f ^ N)) := by
    rw [codisjoint_iff]
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (f ^ N)) (LinearMap.ker (f ^ N))
    have h2 := LinearMap.finrank_range_add_finrank_ker (f ^ N)
    have hInf : LinearMap.range (f ^ N) ⊓ LinearMap.ker (f ^ N) = ⊥ := disjoint_iff.mp hDisj
    rw [hInf, finrank_bot, add_zero] at h1
    omega
  exact ⟨hDisj, hCodisj⟩

private lemma basisTraceK_eq_stable {K ι V : Type*} [Field K] [Fintype ι]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (b : Module.Basis ι K V) (f : V →ₗ[K] V) {N : ℕ} (hN : Module.finrank K V ≤ N) :
    have hInv : ∀ u ∈ LinearMap.range (f ^ N), f u ∈ LinearMap.range (f ^ N) := by
      rintro _ ⟨y, rfl⟩; exact ⟨f y, by rw [← end_pow_succ_applyK, end_pow_succ_apply_rightK]⟩
    basisTraceK b f =
      basisTraceK (Module.finBasis K (LinearMap.range (f ^ N))) (f.restrict (fun u hu => hInv u hu)) := by
  intro hInv
  have hUN := fitting_isComplK f hN
  rw [basisTraceK_add_of_isCompl b hUN f hInv]
  have hNilInv : ∀ u ∈ LinearMap.ker (f ^ N), f u ∈ LinearMap.ker (f ^ N) := by
    intro u hu; rw [LinearMap.mem_ker] at hu ⊢
    rw [← end_pow_succ_apply_rightK, end_pow_succ_applyK, hu, map_zero]
  let πN := (LinearMap.ker (f ^ N)).projectionOnto (LinearMap.range (f ^ N)) hUN.symm
  let fN : LinearMap.ker (f ^ N) →ₗ[K] LinearMap.ker (f ^ N) := πN.comp (f.comp (LinearMap.ker (f ^ N)).subtype)
  have hfN_eq : ∀ u : LinearMap.ker (f ^ N), (fN u).val = f u.val := by
    intro u
    have hu : f u.val ∈ LinearMap.ker (f ^ N) := hNilInv u.val u.2
    have hproj : πN (f u.val) = ⟨f u.val, hu⟩ :=
      Submodule.projectionOnto_apply_left hUN.symm ⟨f u.val, hu⟩
    exact congrArg Subtype.val hproj
  have hfN_pow : ∀ m : ℕ, ∀ u : LinearMap.ker (f ^ N), ((fN ^ m) u).val = (f ^ m) u.val := by
    intro m; induction m with
    | zero => intro u; rfl
    | succ m ihm =>
      intro u; rw [end_pow_succ_applyK, hfN_eq, ihm, ← end_pow_succ_applyK]
  have hfN_nil : fN ^ N = 0 := by
    apply LinearMap.ext; intro u; apply Subtype.ext
    rw [hfN_pow N u]; exact u.2
  rw [basisTraceK_nilpotent_eq_zero (Module.finrank K (LinearMap.ker (f ^ N))) rfl fN N hfN_nil, add_zero]

/-! #### Cycle Linear Maps and Contraction Identities Over Any Field `K` -/

private def domLinEquivK {K L : Type} [Field K] {Dom : L → Type}
    {a b : L} (h : a = b) : (Dom a → K) ≃ₗ[K] (Dom b → K) where
  toFun v y := v (h.symm ▸ y)
  invFun w x := w (h ▸ x)
  left_inv v := by subst h; rfl
  right_inv w := by subst h; rfl
  map_add' _ _ := by subst h; rfl
  map_smul' _ _ := by subst h; rfl

private lemma domLinEquivK_apply {K L : Type} [Field K] {Dom : L → Type}
    {a b : L} (h : a = b) (v : Dom a → K) (y : Dom b) :
    domLinEquivK h v y = v (h.symm ▸ y) := rfl

private lemma domLinEquivK_cast_symm {K L : Type} [Field K] {Dom : L → Type}
    {a b : L} (h : a = b) (v : Dom b → K) :
    domLinEquivK h (h ▸ v) = v := by
  subst h; rfl

private lemma dom_cast_comp {α : Type} {Dom : α → Type} {a b c : α}
    (h1 : a = b) (h2 : b = c) (h3 : a = c) (x : Dom a) :
    h2 ▸ (h1 ▸ x) = h3 ▸ x := by
  subst h1; subst h2; rfl

private lemma dom_cast_comp3 {α : Type} {Dom : α → Type} {a b c d : α}
    (h1 : a = b) (h2 : b = c) (h3 : c = d) (h4 : a = d) (x : Dom a) :
    h3 ▸ (h2 ▸ (h1 ▸ x)) = h4 ▸ x := by
  subst h1; subst h2; subst h3; rfl

private lemma evalSubTNK_empty_eq_one {K E L : Type} [Field K] [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L]
    (inc : E → Finset L) {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : E, HNTensorK K Dom (inc e)) {A : Finset E} (hA : A = ∅)
    (O : Finset L) (x : LegAssign Dom O) :
    evalSubTNK inc T A O x = 1 := by
  subst hA
  have hEmp : (∅ : Finset E).biUnion inc \ O = ∅ := by simp
  unfold evalSubTNK
  rw [Finset.sum_eq_single (fun l => False.elim (Finset.notMem_empty l.1 (hEmp ▸ l.2)))]
  · simp
  · intro w _ hne; exact absurd (funext fun l => False.elim (Finset.notMem_empty l.1 (hEmp ▸ l.2))) hne
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma cast_equivCast_symm {α β : Type} (h : α = β) (y : β) :
    h.mp ((Equiv.cast h).symm y) = y := by
  subst h; rfl

private lemma eqMp_equivCast_apply {α β : Type} (h : α = β) (h' : β = α) (x : α) :
    h'.mp ((Equiv.cast h) x) = x := by
  subst h; rfl

private lemma evalSubTNK_univ_empty_eq_full {K E L : Type} [Field K] [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L]
    (inc : E → Finset L) {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : E, HNTensorK K Dom (inc e)) (f : LegAssign Dom ∅) :
    evalSubTNK inc T Finset.univ ∅ f = evalFullTNK inc T ∅ emptyLegAssign :=
  congrArg (evalSubTNK inc T Finset.univ ∅) (funext fun l => nomatch l.2)

private def cycleSiteMapK {K : Type} [Field K] {L : ℕ} [NeZero L] (_hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e)) (i : Fin L) :
    (Dom i → K) →ₗ[K] (Dom (i + 1) → K) where
  toFun v y := ∑ x : Dom i,
    T i (fun l =>
      if h : l.1 = i then h.symm ▸ x
      else
        have h1 : i + 1 = l.1 := ((by simpa [cycleInc] using l.2 : l.1 = i ∨ l.1 = i + 1).resolve_left h).symm
        h1 ▸ y) * v x
  map_add' v₁ v₂ := by funext y; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext y; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _; ring

private def cycleArcMapK {K : Type} [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e)) (u : Fin L) :
    (k : ℕ) → (Dom u → K) →ₗ[K] (Dom (u + finNat L k) → K)
  | 0 => (domLinEquivK (by rw [finNat_zero, add_zero])).toLinearMap
  | k + 1 =>
    (domLinEquivK (by rw [finNat_add, finNat_one, add_assoc])).toLinearMap.comp
      ((cycleSiteMapK hL T (u + finNat L k)).comp (cycleArcMapK hL T u k))

private lemma cycleArcMapK_zero_apply {K : Type} [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e)) (u : Fin L)
    (v : Dom u → K) (a : Dom (u + finNat L 0)) :
    cycleArcMapK hL T u 0 v a = v ((by rw [finNat_zero, add_zero] : u + finNat L 0 = u) ▸ a) := rfl

private lemma cycleArcMapK_congr_len {K : Type} [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e)) (u : Fin L) {n m : ℕ} (hnm : n = m)
    (v : Dom u → K) :
    cycleArcMapK hL T u n v =
      domLinEquivK (congrArg (fun t => u + finNat L t) hnm.symm) (cycleArcMapK hL T u m v) := by
  subst hnm; ext c; rfl

private def cycleMonodromyK {K : Type} [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e)) (u : Fin L) :
    (Dom u → K) →ₗ[K] (Dom u → K) :=
  (domLinEquivK (by rw [finNat_self, add_zero])).toLinearMap.comp (cycleArcMapK hL T u L)

private lemma cycleArcMapK_add {K : Type} [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e)) (u : Fin L) (a b : ℕ) :
    cycleArcMapK hL T u (a + b) =
      (domLinEquivK (by rw [finNat_add, add_assoc])).toLinearMap.comp
        ((cycleArcMapK hL T (u + finNat L a) b).comp (cycleArcMapK hL T u a)) := by
  induction b with
  | zero =>
    apply LinearMap.ext; intro v; funext y
    simp only [Nat.add_zero, cycleArcMapK, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      domLinEquivK_apply, dom_cast_trans]
  | succ b ih =>
    change cycleArcMapK hL T u ((a + b) + 1) = _
    conv_lhs => rw [cycleArcMapK]
    rw [ih]
    conv_rhs => rw [cycleArcMapK]
    apply LinearMap.ext; intro v; funext y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, domLinEquivK_apply]
    have hIdx : u + finNat L (a + b) = u + finNat L a + finNat L b := by
      rw [finNat_add, add_assoc]
    have hStep : ∀ (p q : Fin L) (hpq : p = q) (w : Dom p → K) (z : Dom (q + 1)),
        cycleSiteMapK hL T p w (congrArg (· + 1) hpq.symm ▸ z) =
          cycleSiteMapK hL T q (domLinEquivK hpq w) z := by
      intro p q hpq; subst hpq; intro w z; rfl
    have hEq1 : (by rw [finNat_add L (a + b) 1, finNat_one, add_assoc] : u + finNat L (a + b) + 1 = u + finNat L (a + b + 1)).symm ▸ y =
        congrArg (· + 1) hIdx.symm ▸
          ((by rw [finNat_add L b 1, finNat_one, add_assoc] : u + finNat L a + finNat L b + 1 = u + finNat L a + finNat L (b + 1)).symm ▸
            ((by rw [finNat_add L a (b + 1), add_assoc] : u + finNat L a + finNat L (b + 1) = u + finNat L (a + (b + 1))).symm ▸ y)) := by
      simp only [dom_cast_trans]
    rw [hEq1, hStep _ _ hIdx]
    refine congrArg (fun w => cycleSiteMapK hL T (u + finNat L a + finNat L b) w _) ?_
    funext x; simp only [domLinEquivK_apply]
    exact congrArg _ (dom_cast_comp (Dom := Dom) _ _ rfl x)

private lemma cycleSiteMapK_comm_monodromy {K : Type} [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e)) (u : Fin L) :
    (cycleSiteMapK hL T u).comp (cycleMonodromyK hL T u) =
      (cycleMonodromyK hL T (u + 1)).comp (cycleSiteMapK hL T u) := by
  have h1 : cycleArcMapK hL T u (L + 1) =
      (domLinEquivK (by rw [finNat_add, finNat_one, finNat_self, zero_add])).toLinearMap.comp
        ((cycleSiteMapK hL T u).comp (cycleMonodromyK hL T u)) := by
    rw [cycleArcMapK, cycleMonodromyK]
    apply LinearMap.ext; intro v; funext y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, domLinEquivK_apply]
    have hL0 : u + finNat L L = u := by rw [finNat_self, add_zero]
    have hStep : ∀ (p q : Fin L) (hpq : p = q) (w : Dom p → K) (z : Dom (q + 1)),
        cycleSiteMapK hL T p w (congrArg (· + 1) hpq.symm ▸ z) =
          cycleSiteMapK hL T q (domLinEquivK hpq w) z := by
      intro p q hpq; subst hpq; intro w z; rfl
    have hEqY : (by rw [finNat_add, finNat_one, add_assoc] : u + finNat L L + 1 = u + finNat L (L + 1)).symm ▸ y =
        congrArg (· + 1) hL0.symm ▸
          ((by rw [finNat_add, finNat_one, finNat_self, zero_add] : u + 1 = u + finNat L (L + 1)).symm ▸ y) :=
      (dom_cast_comp _ _ _ y).symm
    rw [hEqY, hStep _ _ hL0]
  have h2 : cycleArcMapK hL T u (1 + L) =
      (domLinEquivK (by rw [finNat_add, finNat_one, finNat_self, add_zero])).toLinearMap.comp
        ((cycleMonodromyK hL T (u + 1)).comp (cycleSiteMapK hL T u)) := by
    rw [cycleArcMapK_add, cycleMonodromyK]
    apply LinearMap.ext; intro v; funext y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, domLinEquivK_apply,
      cycleArcMapK]
    have h1u : u + finNat L 1 = u + 1 := by rw [finNat_one]
    have hEqArc : ∀ (p q : Fin L) (hpq : p = q) (w : Dom p → K) (z : Dom (q + finNat L L)),
        cycleArcMapK hL T p L w (congrArg (· + finNat L L) hpq.symm ▸ z) =
          cycleArcMapK hL T q L (domLinEquivK hpq w) z := by
      intro p q hpq; subst hpq; intro w z; rfl
    have hEqW : domLinEquivK h1u
        (domLinEquivK (by rw [finNat_zero, add_zero, finNat_one] : u + finNat L 0 + 1 = u + finNat L 1)
          (cycleSiteMapK hL T (u + finNat L 0)
            (domLinEquivK (by rw [finNat_zero, add_zero] : u = u + finNat L 0) v))) =
        cycleSiteMapK hL T u v := by
      have h0 : u + finNat L 0 = u := by rw [finNat_zero, add_zero]
      funext z; rw [domLinEquivK_apply, domLinEquivK_apply]
      have hStep : ∀ (p q : Fin L) (hpq : p = q) (w : Dom p → K) (a : Dom (q + 1)),
          cycleSiteMapK hL T p w (congrArg (· + 1) hpq.symm ▸ a) =
            cycleSiteMapK hL T q (domLinEquivK hpq w) a := by
        intro p q hpq; subst hpq; intro w a; rfl
      have hEqZ : (by rw [finNat_zero, add_zero, finNat_one] : u + finNat L 0 + 1 = u + finNat L 1).symm ▸
          (h1u.symm ▸ z) = congrArg (· + 1) h0.symm ▸ z :=
        dom_cast_comp h1u.symm _ _ z
      rw [hEqZ, hStep _ _ h0]
      refine congrArg (fun w => cycleSiteMapK hL T u w z) ?_
      funext a; simp only [domLinEquivK_apply]
      exact congrArg v (dom_cast_comp _ _ rfl a)
    have hEqY : (by rw [finNat_add, add_assoc] : u + finNat L 1 + finNat L L = u + finNat L (1 + L)).symm ▸ y =
        congrArg (· + finNat L L) h1u.symm ▸
          ((by rw [finNat_self, add_zero] : u + 1 + finNat L L = u + 1).symm ▸
            ((by rw [finNat_add, finNat_one, finNat_self, add_zero] : u + 1 = u + finNat L (1 + L)).symm ▸ y)) := by
      simp only [dom_cast_trans]; rfl
    rw [hEqY, hEqArc _ _ h1u, hEqW]
  have h12 : cycleArcMapK hL T u (L + 1) =
      (domLinEquivK (by rw [add_comm L 1])).toLinearMap.comp (cycleArcMapK hL T u (1 + L)) := by
    have hc : L + 1 = 1 + L := add_comm L 1
    have : ∀ (n m : ℕ) (hnm : n = m),
        cycleArcMapK hL T u n =
          (domLinEquivK (congrArg (fun t => u + finNat L t) hnm.symm)).toLinearMap.comp
            (cycleArcMapK hL T u m) := by
      intro n m hnm; subst hnm; apply LinearMap.ext; intro v; funext y; rfl
    exact this (L + 1) (1 + L) hc
  apply LinearMap.ext; intro v; funext y
  have hy := congrFun (congrArg (fun f => f v) h12)
    ((by rw [finNat_add, finNat_one, finNat_self, zero_add] : u + 1 = u + finNat L (L + 1)) ▸ y)
  rw [h1, h2] at hy
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, domLinEquivK_apply] at hy
  rw [dom_cast_comp _ _ rfl y, dom_cast_comp3 _ _ _ rfl y] at hy
  exact hy

private lemma cycleArcMapK_comm_monodromy {K : Type} [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e)) (u : Fin L) (k : ℕ) :
    (cycleArcMapK hL T u k).comp (cycleMonodromyK hL T u) =
      (cycleMonodromyK hL T (u + finNat L k)).comp (cycleArcMapK hL T u k) := by
  induction k with
  | zero =>
    have h0 : u + finNat L 0 = u := by rw [finNat_zero, add_zero]
    apply LinearMap.ext; intro v; funext y
    simp only [cycleArcMapK, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      domLinEquivK_apply]
    have hEq : ∀ (p q : Fin L) (hpq : p = q) (w : Dom p → K) (z : Dom q),
        cycleMonodromyK hL T p w (hpq.symm ▸ z) = cycleMonodromyK hL T q (domLinEquivK hpq w) z := by
      intro p q hpq; subst hpq; intro w z; rfl
    exact hEq u (u + finNat L 0) h0.symm v y
  | succ k ih =>
    rw [cycleArcMapK, LinearMap.comp_assoc, LinearMap.comp_assoc, ih]
    have hs := cycleSiteMapK_comm_monodromy hL T (u + finNat L k)
    have hEq1 : u + finNat L k + 1 = u + finNat L (k + 1) := by rw [finNat_add, finNat_one, add_assoc]
    have hM : (domLinEquivK hEq1).toLinearMap.comp (cycleMonodromyK hL T (u + finNat L k + 1)) =
        (cycleMonodromyK hL T (u + finNat L (k + 1))).comp (domLinEquivK hEq1).toLinearMap := by
      apply LinearMap.ext; intro v; funext y
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, domLinEquivK_apply]
      have hEq : ∀ (p q : Fin L) (hpq : p = q) (w : Dom p → K) (z : Dom q),
          cycleMonodromyK hL T p w (hpq.symm ▸ z) = cycleMonodromyK hL T q (domLinEquivK hpq w) z := by
        intro p q hpq; subst hpq; intro w z; rfl
      exact hEq _ _ hEq1 v y
    calc (domLinEquivK hEq1).toLinearMap.comp
            ((cycleSiteMapK hL T (u + finNat L k)).comp
              ((cycleMonodromyK hL T (u + finNat L k)).comp (cycleArcMapK hL T u k)))
        = (domLinEquivK hEq1).toLinearMap.comp
            (((cycleSiteMapK hL T (u + finNat L k)).comp (cycleMonodromyK hL T (u + finNat L k))).comp
              (cycleArcMapK hL T u k)) := rfl
      _ = (domLinEquivK hEq1).toLinearMap.comp
            (((cycleMonodromyK hL T (u + finNat L k + 1)).comp (cycleSiteMapK hL T (u + finNat L k))).comp
              (cycleArcMapK hL T u k)) := by rw [hs]
      _ = (((domLinEquivK hEq1).toLinearMap.comp (cycleMonodromyK hL T (u + finNat L k + 1))).comp
              (cycleSiteMapK hL T (u + finNat L k))).comp (cycleArcMapK hL T u k) := rfl
      _ = (((cycleMonodromyK hL T (u + finNat L (k + 1))).comp (domLinEquivK hEq1).toLinearMap).comp
              (cycleSiteMapK hL T (u + finNat L k))).comp (cycleArcMapK hL T u k) := by rw [hM]
      _ = _ := rfl

private lemma cycleArcMapK_pow_monodromy {K : Type} [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e)) (u : Fin L) (k N : ℕ) :
    (cycleArcMapK hL T u k).comp ((cycleMonodromyK hL T u) ^ N) =
      ((cycleMonodromyK hL T (u + finNat L k)) ^ N).comp (cycleArcMapK hL T u k) := by
  induction N with
  | zero => apply LinearMap.ext; intro v; rfl
  | succ N ih =>
    rw [pow_succ', pow_succ']
    calc (cycleArcMapK hL T u k).comp (cycleMonodromyK hL T u * cycleMonodromyK hL T u ^ N)
        = ((cycleArcMapK hL T u k).comp (cycleMonodromyK hL T u)).comp (cycleMonodromyK hL T u ^ N) := rfl
      _ = ((cycleMonodromyK hL T (u + finNat L k)).comp (cycleArcMapK hL T u k)).comp
            (cycleMonodromyK hL T u ^ N) := by rw [cycleArcMapK_comm_monodromy]
      _ = (cycleMonodromyK hL T (u + finNat L k)).comp
            ((cycleArcMapK hL T u k).comp (cycleMonodromyK hL T u ^ N)) := rfl
      _ = (cycleMonodromyK hL T (u + finNat L k)).comp
            ((cycleMonodromyK hL T (u + finNat L k) ^ N).comp (cycleArcMapK hL T u k)) := by rw [ih]
      _ = (cycleMonodromyK hL T (u + finNat L k) * cycleMonodromyK hL T (u + finNat L k) ^ N).comp
            (cycleArcMapK hL T u k) := rfl

/-- Contraction of an `OpenArc L` on `cycleInc L` equals the matrix entry of `cycleArcMapK`. -/
private lemma evalSubTNK_openArc_eq_arcMapK {K : Type} [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e)) (a : OpenArc L)
    (x : Dom a.start) (y : Dom a.arcEnd) :
    cycleArcMapK hL T a.start a.len (Pi.single x 1) y =
      evalSubTNK (cycleInc L) T a.arcFactors a.arcBoundary (fun l =>
        if h : l.1 = a.start then h.symm ▸ x
        else
          have hEnd : a.arcEnd = l.1 :=
            ((by simpa [OpenArc.arcBoundary] using l.2 : l.1 = a.start ∨ l.1 = a.arcEnd).resolve_left h).symm
          hEnd ▸ y) := by
  -- Induction on `len` (`1 ≤ len < L`), matching `TCCycleDichotomyAndNestedMarkov`.
  rcases a with ⟨u, len, hpos, hlt⟩
  induction len with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      -- Single site `u`, boundary `{u, u + 1}`, no internal legs!
      have hFac : ({u, u + 1} : Finset (Fin L)) = cycleInc L u := rfl
      have hBdry : (OpenArc.mk u 1 hpos hlt).arcBoundary = {u, u + 1} := by
        simp [OpenArc.arcBoundary, OpenArc.arcEnd, finNat_one]
      have hFacs : (OpenArc.mk u 1 hpos hlt).arcFactors = {u} := by
        simp [OpenArc.arcFactors, finNat_zero]
      have hEmp : (OpenArc.mk u 1 hpos hlt).arcFactors.biUnion (cycleInc L) \
          (OpenArc.mk u 1 hpos hlt).arcBoundary = ∅ := by
        rw [hFacs, hBdry, Finset.singleton_biUnion, ← hFac, Finset.sdiff_self]
      unfold evalSubTNK
      have hUniq : ∀ w : LegAssign Dom ((OpenArc.mk u 1 hpos hlt).arcFactors.biUnion (cycleInc L) \
          (OpenArc.mk u 1 hpos hlt).arcBoundary),
          w = fun l => False.elim (Finset.notMem_empty l.1 (hEmp ▸ l.2)) := fun w =>
        funext fun l => False.elim (Finset.notMem_empty l.1 (hEmp ▸ l.2))
      rw [Finset.sum_eq_single (fun l => False.elim (Finset.notMem_empty l.1 (hEmp ▸ l.2)))]
      · -- LHS: `cycleArcMapK hL T u 1 (Pi.single x 1) y`
        have hLHS : cycleArcMapK hL T u 1 (Pi.single x 1) y =
            T u (fun l =>
              if h : l.1 = u then h.symm ▸ x
              else
                have h1 : u + finNat L 1 = l.1 :=
                  ((by simpa [cycleInc, finNat_one] using l.2 : l.1 = u ∨ l.1 = u + finNat L 1).resolve_left h).symm
                h1 ▸ y) := by
          simp only [cycleArcMapK, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            domLinEquivK_apply, cycleSiteMapK, LinearMap.coe_mk, AddHom.coe_mk]
          have h0 : u + finNat L 0 = u := by rw [finNat_zero, add_zero]
          rw [Finset.sum_eq_single (h0.symm ▸ x)]
          · simp only [dom_cast_trans, Pi.single_eq_same, mul_one]
            have hT : ∀ (p q : Fin L) (hpq : p = q) (f : LegAssign Dom (cycleInc L p))
                (g : LegAssign Dom (cycleInc L q)),
                (∀ l : Fin L, (hp : l ∈ cycleInc L p) → (hq : l ∈ cycleInc L q) →
                  f ⟨l, hp⟩ = g ⟨l, hq⟩) → T p f = T q g := by
              intro p q hpq; subst hpq; intro f g hfg
              congr 1; funext ⟨l, hl⟩; exact hfg l hl hl
            apply hT (u + finNat L 0) u h0
            intro l hp hq
            by_cases hlu : l = u
            · subst l
              simp only [h0, ↓reduceDIte]
            · have hlu' : l ≠ u + finNat L 0 := by rwa [h0]
              simp only [hlu, hlu', ↓reduceDIte]
          · intro x' _ hne
            have hne' : (by rw [finNat_zero, add_zero] : u = u + finNat L 0).symm ▸ x' ≠ x := by
              intro hEq; apply hne
              exact (dom_cast_comp (by rw [finNat_zero, add_zero] : u = u + finNat L 0).symm h0.symm rfl x').symm.trans
                (congrArg (fun t : Dom u => h0.symm ▸ t) hEq)
            simp only [Pi.single_apply, hne', ↓reduceIte, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hLHS]
        have hCard1 : ((OpenArc.mk u 1 hpos hlt).arcFactors) = {u} := hFacs
        let e1 : Unit ≃ ↥(OpenArc.mk u 1 hpos hlt).arcFactors :=
          { toFun := fun _ => ⟨u, hCard1.symm ▸ Finset.mem_singleton_self u⟩
            invFun := fun _ => ()
            left_inv := fun _ => rfl
            right_inv := fun ⟨e, he⟩ => Subtype.ext (Finset.mem_singleton.mp (hCard1 ▸ he)).symm }
        rw [← Equiv.prod_comp e1, Fintype.prod_unique]
        apply congrArg (T u); funext ⟨l, hl⟩
        have hlB : l ∈ (OpenArc.mk u 1 hpos hlt).arcBoundary := by rw [hBdry]; exact hl
        simp only [hlB, ↓reduceDIte]
      · intro w _ hne; exact absurd (hUniq w) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    · -- Inductive step `len = k + 1` with `k ≥ 1`: split off last site `eLast = u + finNat L k`!
      have hkPos : 1 ≤ k := by omega
      have hkLt : k < L := by omega
      let aPrev : OpenArc L := ⟨u, k, hkPos, hkLt⟩
      let aCur : OpenArc L := ⟨u, k + 1, hpos, hlt⟩
      let eLast : Fin L := u + finNat L k
      have hStep : cycleArcMapK hL T u (k + 1) (Pi.single x 1) y =
          ∑ z : Dom eLast,
            T eLast (fun l =>
              if h : l.1 = eLast then h.symm ▸ z
              else
                have h1 : aCur.arcEnd = l.1 :=
                  ((by simpa [cycleInc, eLast, aCur, OpenArc.arcEnd, finNat_add, finNat_one,
                      add_assoc] using l.2 : l.1 = eLast ∨ l.1 = aCur.arcEnd).resolve_left h).symm
                h1 ▸ y) *
            cycleArcMapK hL T u k (Pi.single x 1) z := by
        simp only [cycleArcMapK, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          domLinEquivK_apply, cycleSiteMapK, LinearMap.coe_mk, AddHom.coe_mk]
        apply Finset.sum_congr rfl; intro z _
        congr 1; apply congrArg (T eLast); funext ⟨l, hl⟩
        dsimp only [eLast]
        by_cases hle : l = u + finNat L k
        · subst l; simp only [↓reduceDIte, dom_cast_self]
        · simp only [hle, ↓reduceDIte]
          exact dom_cast_comp _ _ _ y
      rw [hStep]
      simp_rw [ih hkPos hkLt]
      -- Combine the sum over `z : Dom eLast` and `wPrev` into the sum over `wCur` on `aCur`!
      have hFacCur : aCur.arcFactors = insert eLast aPrev.arcFactors := by
        ext e; simp only [aCur, aPrev, OpenArc.arcFactors, Finset.mem_image, Finset.mem_range,
          Finset.mem_insert, eLast]
        constructor
        · rintro ⟨t, ht, rfl⟩
          by_cases htk : t = k
          · exact Or.inl (htk ▸ rfl)
          · exact Or.inr ⟨t, by omega, rfl⟩
        · rintro (rfl | ⟨t, ht, rfl⟩)
          · exact ⟨k, by omega, rfl⟩
          · exact ⟨t, by omega, rfl⟩
      have heLastNotPrev : eLast ∉ aPrev.arcFactors := by
        simp only [aPrev, OpenArc.arcFactors, Finset.mem_image, Finset.mem_range, eLast, not_exists,
          not_and]
        intro t ht hEq
        have h0 : finNat L t = finNat L k := add_left_cancel hEq
        have hVal := congrArg Fin.val h0
        simp only [finNat, Fin.val_ofNat, Nat.mod_eq_of_lt (lt_trans ht hkLt), Nat.mod_eq_of_lt hkLt] at hVal
        omega
      have heLastNeStart : eLast ≠ u := by
        intro hEq
        have h0 : finNat L k = 0 := by simpa [eLast] using hEq
        have hVal := congrArg Fin.val h0
        simp only [finNat, Fin.val_ofNat, Nat.mod_eq_of_lt hkLt, Fin.val_zero] at hVal
        omega
      have heLastNeEnd : eLast ≠ aCur.arcEnd := by
        intro hEq
        have h1 : finNat L 1 = 0 := by
          have : eLast + finNat L 1 = eLast + 0 := by
            simpa [aCur, OpenArc.arcEnd, eLast, finNat_add, add_assoc] using hEq.symm
          exact add_left_cancel this
        have hVal := congrArg Fin.val h1
        simp only [finNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 1 < L), Fin.val_zero] at hVal
        omega
      have hIntCur : aCur.arcFactors.biUnion (cycleInc L) \ aCur.arcBoundary =
          insert eLast (aPrev.arcFactors.biUnion (cycleInc L) \ aPrev.arcBoundary) := by
        ext l
        simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert, OpenArc.arcBoundary,
          Finset.mem_singleton, aCur, aPrev, OpenArc.arcEnd]
        constructor
        · rintro ⟨⟨e, he, hle⟩, hlNotB⟩
          push Not at hlNotB
          by_cases hleLast : l = eLast
          · exact Or.inl hleLast
          · right
            have hePrev : e ∈ aPrev.arcFactors := by
              rw [hFacCur] at he
              rcases Finset.mem_insert.mp he with rfl | hIn
              · exfalso
                simp only [cycleInc] at hle
                rcases Finset.mem_insert.mp hle with h1 | h2
                · exact hleLast h1
                · have h2' : l = u + finNat L (k + 1) := by
                    simpa [eLast, finNat_add, finNat_one, add_assoc] using Finset.mem_singleton.mp h2
                  exact hlNotB.2 h2'
              · exact hIn
            exact ⟨⟨e, hePrev, hle⟩, fun h => by rcases h with rfl | rfl; exact hlNotB.1 rfl; exact hleLast rfl⟩
        · rintro (rfl | ⟨⟨e, he, hle⟩, hlNotB⟩)
          · refine ⟨⟨eLast, hFacCur.symm ▸ Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩, ?_⟩
            rintro (h1 | h2)
            · exact heLastNeStart h1
            · exact heLastNeEnd h2
          · refine ⟨⟨e, hFacCur.symm ▸ Finset.mem_insert_of_mem he, hle⟩, ?_⟩
            push Not at hlNotB
            rintro (rfl | hEnd)
            · exact hlNotB.1 rfl
            · -- If `l = u + finNat L (k + 1)` and `l ∈ cycleInc L e` for `e = u + finNat L t` (`t < k`):
              -- then `t = k + 1` or `t + 1 = k + 1` mod `L`, impossible since `t < k` and `k + 1 < L`!
              rcases Finset.mem_image.mp he with ⟨t, ht, rfl⟩
              have htLt : t < k := Finset.mem_range.mp ht
              simp only [cycleInc, Finset.mem_insert, Finset.mem_singleton] at hle
              rcases hle with h1 | h2
              · have h0 : finNat L (k + 1) = finNat L t := add_left_cancel (hEnd.symm.trans h1)
                have hv := congrArg Fin.val h0
                simp only [finNat, Fin.val_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (lt_trans htLt hkLt)] at hv
                omega
              · have h2' : u + finNat L (k + 1) = u + finNat L (t + 1) := by
                  simpa [finNat_add, finNat_one, add_assoc] using hEnd.symm.trans h2
                have h0 : finNat L (k + 1) = finNat L (t + 1) := add_left_cancel h2'
                have hv := congrArg Fin.val h0
                simp only [finNat, Fin.val_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : t + 1 < L)] at hv
                omega
      have heLastNotIntPrev : eLast ∉ aPrev.arcFactors.biUnion (cycleInc L) \ aPrev.arcBoundary := by
        simp [OpenArc.arcBoundary, aPrev, OpenArc.arcEnd, eLast]
      let eW : (Dom eLast × LegAssign Dom (aPrev.arcFactors.biUnion (cycleInc L) \ aPrev.arcBoundary)) ≃
          LegAssign Dom (aCur.arcFactors.biUnion (cycleInc L) \ aCur.arcBoundary) :=
        { toFun := fun ⟨z, wPrev⟩ l =>
            if h : l.1 = eLast then h ▸ z
            else wPrev ⟨l.1, (Finset.mem_insert.mp (hIntCur ▸ l.2)).resolve_left h⟩
          invFun := fun wCur =>
            (wCur ⟨eLast, hIntCur.symm ▸ Finset.mem_insert_self _ _⟩,
             fun l => wCur ⟨l.1, hIntCur.symm ▸ Finset.mem_insert_of_mem l.2⟩)
          left_inv := fun ⟨z, wPrev⟩ => Prod.ext (by simp)
            (funext fun ⟨l, hl⟩ => by
              have hne : l ≠ eLast := fun h => heLastNotIntPrev (h ▸ hl)
              simp [hne])
          right_inv := fun wCur => funext fun ⟨l, hl⟩ => by
            by_cases h : l = eLast
            · subst h; simp
            · simp [h] }
      unfold evalSubTNK
      simp_rw [Finset.mul_sum]
      rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eW]
      apply Finset.sum_congr rfl; intro ⟨z, wPrev⟩ _
      let eFac : (Unit ⊕ ↥aPrev.arcFactors) ≃ ↥aCur.arcFactors :=
        { toFun := fun s => match s with
            | Sum.inl () => ⟨eLast, hFacCur.symm ▸ Finset.mem_insert_self _ _⟩
            | Sum.inr e => ⟨e.1, hFacCur.symm ▸ Finset.mem_insert_of_mem e.2⟩
          invFun := fun e =>
            if h : e.1 = eLast then Sum.inl ()
            else Sum.inr ⟨e.1, (Finset.mem_insert.mp (hFacCur ▸ e.2)).resolve_left h⟩
          left_inv := fun s => by
            rcases s with ⟨⟩ | ⟨e, he⟩
            · simp
            · have hne : e ≠ eLast := fun h => heLastNotPrev (h ▸ he)
              simp [hne]
          right_inv := fun ⟨e, he⟩ => by
            by_cases h : e = eLast
            · subst h; simp
            · simp [h] }
      rw [← Equiv.prod_comp eFac, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit)]
      congr 1
      · apply congrArg (T eLast); funext ⟨l, hl⟩
        by_cases hle : l = eLast
        · subst l
          have hNB : eLast ∉ (OpenArc.mk u (k + 1) hpos hlt).arcBoundary := by
            simp [OpenArc.arcBoundary, heLastNeStart, heLastNeEnd, aCur]
          simp [eFac, eW, hNB]
        · have hlEnd : l = aCur.arcEnd := by
            have := (by simpa [cycleInc, eLast, aCur, OpenArc.arcEnd, finNat_add, finNat_one,
              add_assoc] using hl : l = eLast ∨ l = aCur.arcEnd).resolve_left hle
            exact this
          have hB : l ∈ (OpenArc.mk u (k + 1) hpos hlt).arcBoundary := by simp [OpenArc.arcBoundary, hlEnd, aCur]
          have hneU : l ≠ u := by
            intro hU; rw [hU] at hlEnd
            have h0 : finNat L (k + 1) = 0 := by simpa [aCur, OpenArc.arcEnd] using hlEnd.symm
            have hv := congrArg Fin.val h0
            simp only [finNat, Fin.val_ofNat, Nat.mod_eq_of_lt hlt, Fin.val_zero] at hv; omega
          simp [eFac, hle, hB, hneU]
      · apply Finset.prod_congr rfl; intro ⟨e, he⟩ _
        apply congrArg (T e); funext ⟨l, hl⟩
        by_cases hlu : l = u
        · subst l
          have hB1 : u ∈ (OpenArc.mk u k hkPos hkLt).arcBoundary := by simp [OpenArc.arcBoundary]
          have hB2 : u ∈ (OpenArc.mk u (k + 1) hpos hlt).arcBoundary := by simp [OpenArc.arcBoundary]
          simp [hB1, hB2]
        · by_cases hleLast : l = eLast
          · subst l
            have hB1 : eLast ∈ (OpenArc.mk u k hkPos hkLt).arcBoundary := by simp [OpenArc.arcBoundary, OpenArc.arcEnd, eLast]
            have hNB2 : eLast ∉ (OpenArc.mk u (k + 1) hpos hlt).arcBoundary := by simp [OpenArc.arcBoundary, heLastNeStart, heLastNeEnd, aCur]
            simp [eFac, eW, hB1, hNB2, hlu, dom_cast_self]
          · have hNB1 : l ∉ (OpenArc.mk u k hkPos hkLt).arcBoundary := by
              simp [OpenArc.arcBoundary, OpenArc.arcEnd, hlu, hleLast, eLast]
            have hNB2 : l ∉ (OpenArc.mk u (k + 1) hpos hlt).arcBoundary := by
              simp only [OpenArc.arcBoundary, OpenArc.arcEnd, Finset.mem_insert,
                Finset.mem_singleton, not_or]
              refine ⟨hlu, fun hEnd => ?_⟩
              rcases Finset.mem_image.mp he with ⟨t, ht, rfl⟩
              have htLt : t < k := Finset.mem_range.mp ht
              simp only [cycleInc, Finset.mem_insert, Finset.mem_singleton] at hl
              rcases hl with h1 | h2
              · have h0 : finNat L (k + 1) = finNat L t := add_left_cancel (hEnd.symm.trans h1)
                have hv := congrArg Fin.val h0
                simp only [finNat, Fin.val_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (lt_trans htLt hkLt)] at hv
                omega
              · have h2' : u + finNat L (k + 1) = u + finNat L (t + 1) := by
                  simpa [finNat_add, finNat_one, add_assoc] using hEnd.symm.trans h2
                have h0 : finNat L (k + 1) = finNat L (t + 1) := add_left_cancel h2'
                have hv := congrArg Fin.val h0
                simp only [finNat, Fin.val_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : t + 1 < L)] at hv
                omega
            simp [eFac, eW, hNB1, hNB2, hleLast]

/-- Full contraction on `cycleInc L` (`2 ≤ L`) equals `basisTraceK` of `cycleMonodromyK` at any cut `u`! -/
private lemma evalFullTNK_cycle_eq_trace_monodromyK {K : Type} [Field K] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {Dom : Fin L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e)) (u : Fin L) :
    evalFullTNK (cycleInc L) T ∅ emptyLegAssign =
      basisTraceK (Pi.basisFun K (Dom u)) (cycleMonodromyK hL T u) := by
  have hLm1_pos : 1 ≤ L - 1 := by omega
  have hLm1_lt : L - 1 < L := by omega
  let aLast : OpenArc L := ⟨u, L - 1, hLm1_pos, hLm1_lt⟩
  let eLast : Fin L := u + finNat L (L - 1)
  have heLast1 : eLast + 1 = u := by
    calc eLast + 1 = u + finNat L (L - 1 + 1) := by simp [eLast, finNat_add, finNat_one, add_assoc]
      _ = u + finNat L L := by rw [show L - 1 + 1 = L by omega]
      _ = u := by rw [finNat_self, add_zero]
  have heLastNeU : eLast ≠ u := by
    intro hEq
    have h0 : finNat L (L - 1) = 0 := by simpa [eLast] using hEq
    have hv := congrArg Fin.val h0
    simp only [finNat, Fin.val_ofNat, Nat.mod_eq_of_lt hLm1_lt, Fin.val_zero] at hv; omega
  have hTrace : basisTraceK (Pi.basisFun K (Dom u)) (cycleMonodromyK hL T u) =
      ∑ x : Dom u, ∑ z : Dom eLast,
        T eLast (fun l =>
          if h : l.1 = eLast then h.symm ▸ z
          else
            have hU : u = l.1 :=
              (((by simpa [cycleInc] using l.2 : l.1 = eLast ∨ l.1 = eLast + 1).resolve_left h).trans heLast1).symm
            hU ▸ x) *
        cycleArcMapK hL T u (L - 1) (Pi.single x 1) z := by
    unfold basisTraceK
    apply Finset.sum_congr rfl; intro x _
    simp only [Pi.basisFun_repr, Pi.basisFun_apply]
    have hLsucc : L = (L - 1) + 1 := by omega
    have hArcEq : ∀ (n m : ℕ) (hnm : n = m) (v : Dom u → K) (y : Dom (u + finNat L m)),
        cycleArcMapK hL T u n v (congrArg (fun t => u + finNat L t) hnm.symm ▸ y) =
          cycleArcMapK hL T u m v y := by
      intro n m hnm; subst hnm; intro v y; rfl
    have hMono : cycleMonodromyK hL T u (Pi.single x 1) x =
        cycleArcMapK hL T u ((L - 1) + 1) (Pi.single x 1)
          ((by rw [← hLsucc, finNat_self, add_zero] : u + finNat L ((L - 1) + 1) = u).symm ▸ x) := by
      unfold cycleMonodromyK
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, domLinEquivK_apply]
      have h1 := hArcEq L ((L - 1) + 1) hLsucc (Pi.single x 1)
        ((by rw [← hLsucc, finNat_self, add_zero] : u + finNat L ((L - 1) + 1) = u).symm ▸ x)
      rw [← h1]; simp only [dom_cast_trans]
    rw [hMono]
    simp only [cycleArcMapK, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      domLinEquivK_apply, cycleSiteMapK, LinearMap.coe_mk, AddHom.coe_mk]
    apply Finset.sum_congr rfl; intro z _
    congr 1; apply congrArg (T eLast); funext ⟨l, hl⟩
    dsimp only [eLast]
    by_cases hle : l = u + finNat L (L - 1)
    · subst l; simp only [↓reduceDIte, dom_cast_self]
    · simp only [hle, ↓reduceDIte]
      exact dom_cast_comp3 _ _ _ _ x
  have hTrace2 :
      (∑ x : Dom u, ∑ z : Dom eLast,
        T eLast (fun l =>
          if h : l.1 = eLast then h.symm ▸ z
          else
            have hU : u = l.1 :=
              (((by simpa [cycleInc] using l.2 : l.1 = eLast ∨ l.1 = eLast + 1).resolve_left h).trans heLast1).symm
            hU ▸ x) *
        cycleArcMapK hL T u (L - 1) (Pi.single x 1) z) =
      ∑ x : Dom u, ∑ z : Dom eLast,
        T eLast (fun l =>
          if h : l.1 = eLast then h.symm ▸ z
          else
            have hU : u = l.1 :=
              (((by simpa [cycleInc] using l.2 : l.1 = eLast ∨ l.1 = eLast + 1).resolve_left h).trans heLast1).symm
            hU ▸ x) *
        evalSubTNK (cycleInc L) T aLast.arcFactors aLast.arcBoundary (fun l =>
          if h : l.1 = aLast.start then h.symm ▸ x
          else
            have hEnd : aLast.arcEnd = l.1 :=
              ((by simpa [OpenArc.arcBoundary] using l.2 : l.1 = aLast.start ∨ l.1 = aLast.arcEnd).resolve_left h).symm
            hEnd ▸ z) := by
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro z _
    congr 1; exact evalSubTNK_openArc_eq_arcMapK hL T aLast x z
  rw [hTrace, hTrace2]
  -- Match LHS `evalFullTNK` by splitting off `eLast` from `Finset.univ` and `{u, eLast}` from all legs!
  have hFacFull : (Finset.univ : Finset (Fin L)) = insert eLast aLast.arcFactors := by
    ext e
    simp only [Finset.mem_univ, Finset.mem_insert, true_iff, aLast, OpenArc.arcFactors,
      Finset.mem_image, Finset.mem_range, eLast]
    by_cases h : e = u + finNat L (L - 1)
    · exact Or.inl h
    · right
      let t := (e - u).val
      have ht : t < L - 1 := by
        have hlt := (e - u).isLt
        by_contra hge
        have hEq : t = L - 1 := by omega
        apply h
        have : e - u = finNat L (L - 1) := by
          apply Fin.ext; dsimp [finNat]; rw [Nat.mod_eq_of_lt hLm1_lt]; exact hEq
        exact eq_add_of_sub_eq' this |>.symm |>.symm
      refine ⟨t, ht, ?_⟩
      have : finNat L t = e - u := by
        apply Fin.ext; dsimp [finNat]; rw [Nat.mod_eq_of_lt (by omega)]
      rw [this, add_sub_cancel]
  have heLastNotLast : eLast ∉ aLast.arcFactors := by
    simp only [aLast, OpenArc.arcFactors, Finset.mem_image, Finset.mem_range, eLast, not_exists, not_and]
    intro t ht hEq
    have h0 : finNat L t = finNat L (L - 1) := add_left_cancel hEq
    have hv := congrArg Fin.val h0
    simp only [finNat, Fin.val_ofNat, Nat.mod_eq_of_lt (lt_trans ht hLm1_lt), Nat.mod_eq_of_lt hLm1_lt] at hv; omega
  have hLegsFull : (Finset.univ : Finset (Fin L)).biUnion (cycleInc L) \ ∅ = Finset.univ := by
    ext l; simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.notMem_empty, not_false_eq_true, and_true, iff_true]
    exact ⟨l, Finset.mem_insert_self _ _⟩
  have hIntLast : aLast.arcFactors.biUnion (cycleInc L) \ aLast.arcBoundary =
      (Finset.univ : Finset (Fin L)) \ {u, eLast} := by
    ext l
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and,
      OpenArc.arcBoundary, aLast, OpenArc.arcEnd, Finset.mem_insert, Finset.mem_singleton, eLast]
    constructor
    · exact fun h => h.2
    · intro hNot
      refine ⟨?_, hNot⟩
      push Not at hNot
      have hlIn : l ∈ aLast.arcFactors := by
        have := (Finset.mem_insert.mp (hFacFull ▸ Finset.mem_univ l)).resolve_left hNot.2
        exact this
      exact ⟨l, hlIn, Finset.mem_insert_self _ _⟩
  let eW : ((Dom u × Dom eLast) ×
      LegAssign Dom (aLast.arcFactors.biUnion (cycleInc L) \ aLast.arcBoundary)) ≃
      LegAssign Dom ((Finset.univ : Finset (Fin L)).biUnion (cycleInc L) \ ∅) :=
    { toFun := fun ⟨⟨x, z⟩, w⟩ l =>
        if h1 : l.1 = u then h1 ▸ x
        else if h2 : l.1 = eLast then h2 ▸ z
        else w ⟨l.1, hIntLast.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h1, h2]⟩⟩
      invFun := fun w =>
        ((w ⟨u, hLegsFull.symm ▸ Finset.mem_univ _⟩,
          w ⟨eLast, hLegsFull.symm ▸ Finset.mem_univ _⟩),
         fun l => w ⟨l.1, hLegsFull.symm ▸ Finset.mem_univ _⟩)
      left_inv := fun ⟨⟨x, z⟩, w⟩ => Prod.ext
        (Prod.ext (by simp) (by simp [heLastNeU]))
        (funext fun ⟨l, hl⟩ => by
          have hNot := (Finset.mem_sdiff.mp (hIntLast ▸ hl)).2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hNot
          simp [hNot.1, hNot.2])
      right_inv := fun w => funext fun ⟨l, _⟩ => by
        by_cases h1 : l = u
        · subst h1; simp
        · by_cases h2 : l = eLast
          · subst h2; simp [h1]
          · simp [h1, h2] }
  let eFac : (Unit ⊕ ↥aLast.arcFactors) ≃ ↥(Finset.univ : Finset (Fin L)) :=
    { toFun := fun s => match s with
        | Sum.inl () => ⟨eLast, Finset.mem_univ _⟩
        | Sum.inr e => ⟨e.1, Finset.mem_univ _⟩
      invFun := fun e =>
        if h : e.1 = eLast then Sum.inl ()
        else Sum.inr ⟨e.1, (Finset.mem_insert.mp (hFacFull ▸ Finset.mem_univ e.1)).resolve_left h⟩
      left_inv := fun s => by
        rcases s with ⟨⟩ | ⟨e, he⟩
        · simp
        · have hne : e ≠ eLast := fun h => heLastNotLast (h ▸ he)
          simp [hne]
      right_inv := fun ⟨e, _⟩ => by
        by_cases h : e = eLast
        · subst h; simp
        · simp [h] }
  unfold evalFullTNK evalSubTNK
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Equiv.sum_comp eW]
  apply Finset.sum_congr rfl; intro ⟨⟨x, z⟩, w⟩ _
  rw [← Equiv.prod_comp eFac, Fintype.prod_sum_type, Fintype.prod_unique]
  congr 1
  · apply congrArg (T eLast); funext ⟨l, hl⟩
    dsimp only [eFac, Equiv.coe_fn_mk] at hl ⊢
    by_cases hle : l = eLast
    · subst l; simp [eW, heLastNeU]
    · have hlu : l = u :=
        ((by simpa [cycleInc] using hl : l = eLast ∨ l = eLast + 1).resolve_left hle).trans heLast1
      subst l; simp [eW, hle]
  · apply Finset.prod_congr rfl; intro ⟨e, he⟩ _
    apply congrArg (T e); funext ⟨l, hl⟩
    dsimp only [eFac, Equiv.coe_fn_mk] at hl ⊢
    by_cases hlu : l = u
    · subst l
      have hB : u ∈ aLast.arcBoundary := by simp [OpenArc.arcBoundary, aLast]
      simp [eW, aLast, hB]
    · by_cases hle : l = eLast
      · subst l
        have hB : eLast ∈ aLast.arcBoundary := by simp [OpenArc.arcBoundary, aLast, OpenArc.arcEnd, eLast]
        simp [eW, aLast, hB, hlu, dom_cast_self]
      · have hNB : l ∉ aLast.arcBoundary := by
          simp [OpenArc.arcBoundary, aLast, OpenArc.arcEnd, hlu, hle, eLast]
        simp [eW, hNB, hlu, hle]

/-! #### Weighted Arcs, Signed Walks, Winding, and the Two Necessity Tests -/

/-- A weighted forward proper arc on `C_L`. -/
structure WeightedArc (L : ℕ) [NeZero L] (K : Type) [Field K] where
  arc : OpenArc L
  weight : Kˣ

/-- Two cycle tensor networks `(T₀, T₁)` satisfy a list of weighted arcs when each arc map in
world 0 equals the weighted arc map in world 1. -/
def SatisfiesWeightedArcs {K : Type} [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e))
    (arcs : List (WeightedArc L K)) : Prop :=
  ∀ e ∈ arcs, cycleArcMapK hL T₀ e.arc.start e.arc.len =
    (e.weight : K) • cycleArcMapK hL T₁ e.arc.start e.arc.len

/-- A signed edge step `(e, dir)` where `true` traverses `e` forward and `false` backward. -/
abbrev SignedStep (L : ℕ) [NeZero L] (K : Type) [Field K] := WeightedArc L K × Bool

private def stepSrc {L : ℕ} [NeZero L] {K : Type} [Field K] (s : SignedStep L K) : Fin L :=
  if s.2 then s.1.arc.start else s.1.arc.arcEnd

private def stepDst {L : ℕ} [NeZero L] {K : Type} [Field K] (s : SignedStep L K) : Fin L :=
  if s.2 then s.1.arc.arcEnd else s.1.arc.start

private def stepDelta {L : ℕ} [NeZero L] {K : Type} [Field K] (s : SignedStep L K) : ℤ :=
  if s.2 then (s.1.arc.len : ℤ) else -(s.1.arc.len : ℤ)

private def stepWeight {L : ℕ} [NeZero L] {K : Type} [Field K] (s : SignedStep L K) : Kˣ :=
  if s.2 then s.1.weight else s.1.weight⁻¹

private def arcSeam {L : ℕ} [NeZero L] (a : OpenArc L) : ℤ :=
  if L ≤ a.start.val + a.len then 1 else 0

private def stepSeam {L : ℕ} [NeZero L] {K : Type} [Field K] (s : SignedStep L K) : ℤ :=
  if s.2 then arcSeam s.1.arc else -arcSeam s.1.arc

private lemma arcSeam_identity {L : ℕ} [NeZero L] (a : OpenArc L) :
    (a.len : ℤ) = (a.arcEnd.val : ℤ) - (a.start.val : ℤ) + (L : ℤ) * arcSeam a := by
  have hEnd : a.arcEnd.val = (a.start.val + a.len) % L := by
    change (a.start + finNat L a.len).val = _
    simp only [Fin.val_add, finNat, Fin.val_ofNat, Nat.mod_eq_of_lt a.hlen_lt]
  have hs := a.start.isLt
  have hl := a.hlen_lt
  by_cases hwrap : L ≤ a.start.val + a.len
  · have hmod : (a.start.val + a.len) % L = a.start.val + a.len - L := by
      have : a.start.val + a.len - L < L := by omega
      rw [← Nat.mod_eq_of_lt this]
      have hEq : a.start.val + a.len = (a.start.val + a.len - L) + L := by omega
      conv_lhs => rw [hEq, Nat.add_mod_right]
    simp only [arcSeam, hwrap, ↓reduceIte, hEnd, hmod]
    omega
  · have hmod : (a.start.val + a.len) % L = a.start.val + a.len := Nat.mod_eq_of_lt (by omega)
    simp only [arcSeam, hwrap, ↓reduceIte, hEnd, hmod]
    omega

private lemma stepSeam_identity {L : ℕ} [NeZero L] {K : Type} [Field K] (s : SignedStep L K) :
    stepDelta s = (stepDst s).val - (stepSrc s).val + (L : ℤ) * stepSeam s := by
  rcases s with ⟨e, b⟩
  cases b
  · simp only [stepDelta, stepDst, stepSrc, stepSeam, Bool.false_eq_true, ↓reduceIte]
    linarith [arcSeam_identity e.arc]
  · simp only [stepDelta, stepDst, stepSrc, stepSeam, ↓reduceIte]
    exact arcSeam_identity e.arc

/-- Validity of a signed walk from `u` to `v` using edges from `arcs`. -/
private inductive ValidWalk {L : ℕ} [NeZero L] {K : Type} [Field K]
    (arcs : List (WeightedArc L K)) : Fin L → Fin L → List (SignedStep L K) → Prop
  | nil (u : Fin L) : ValidWalk arcs u u []
  | cons {u v w : Fin L} {s : SignedStep L K} {rest : List (SignedStep L K)}
      (hs : s.1 ∈ arcs) (hsrc : stepSrc s = u) (hdst : stepDst s = v)
      (hrest : ValidWalk arcs v w rest) : ValidWalk arcs u w (s :: rest)

private def walkHeight {L : ℕ} [NeZero L] {K : Type} [Field K] : List (SignedStep L K) → ℤ
  | [] => 0
  | s :: rest => stepDelta s + walkHeight rest

private def walkWeight {L : ℕ} [NeZero L] {K : Type} [Field K] : List (SignedStep L K) → Kˣ
  | [] => 1
  | s :: rest => stepWeight s * walkWeight rest

private def walkSeam {L : ℕ} [NeZero L] {K : Type} [Field K] : List (SignedStep L K) → ℤ
  | [] => 0
  | s :: rest => stepSeam s + walkSeam rest

private def walkReverse {L : ℕ} [NeZero L] {K : Type} [Field K] :
    List (SignedStep L K) → List (SignedStep L K)
  | [] => []
  | s :: rest => walkReverse rest ++ [(s.1, !s.2)]

private lemma walkHeight_append {L : ℕ} [NeZero L] {K : Type} [Field K]
    (W₁ W₂ : List (SignedStep L K)) :
    walkHeight (W₁ ++ W₂) = walkHeight W₁ + walkHeight W₂ := by
  induction W₁ with
  | nil => simp [walkHeight]
  | cons s rest ih => simp [walkHeight, ih, add_assoc]

private lemma walkWeight_append {L : ℕ} [NeZero L] {K : Type} [Field K]
    (W₁ W₂ : List (SignedStep L K)) :
    walkWeight (W₁ ++ W₂) = walkWeight W₁ * walkWeight W₂ := by
  induction W₁ with
  | nil => simp [walkWeight]
  | cons s rest ih => simp [walkWeight, ih, mul_assoc]

private lemma walkSeam_append {L : ℕ} [NeZero L] {K : Type} [Field K]
    (W₁ W₂ : List (SignedStep L K)) :
    walkSeam (W₁ ++ W₂) = walkSeam W₁ + walkSeam W₂ := by
  induction W₁ with
  | nil => simp [walkSeam]
  | cons s rest ih => simp [walkSeam, ih, add_assoc]

private lemma validWalk_append {L : ℕ} [NeZero L] {K : Type} [Field K]
    {arcs : List (WeightedArc L K)} {u v w : Fin L} {W₁ W₂ : List (SignedStep L K)}
    (h1 : ValidWalk arcs u v W₁) (h2 : ValidWalk arcs v w W₂) :
    ValidWalk arcs u w (W₁ ++ W₂) := by
  induction h1 with
  | nil => exact h2
  | cons hs hsrc hdst _ ih => exact ValidWalk.cons hs hsrc hdst (ih h2)

private lemma validWalk_reverse {L : ℕ} [NeZero L] {K : Type} [Field K]
    {arcs : List (WeightedArc L K)} {u v : Fin L} {W : List (SignedStep L K)}
    (h : ValidWalk arcs u v W) : ValidWalk arcs v u (walkReverse W) := by
  induction h with
  | nil u => exact ValidWalk.nil u
  | @cons _ _ _ s _ hs hsrc hdst _ ih =>
    refine validWalk_append ih (ValidWalk.cons hs ?_ ?_ (ValidWalk.nil _))
    · rcases s with ⟨e, b⟩; cases b <;> simpa [stepSrc, stepDst] using hdst
    · rcases s with ⟨e, b⟩; cases b <;> simpa [stepSrc, stepDst] using hsrc

private lemma walkHeight_reverse {L : ℕ} [NeZero L] {K : Type} [Field K]
    (W : List (SignedStep L K)) : walkHeight (walkReverse W) = -walkHeight W := by
  induction W with
  | nil => simp [walkReverse, walkHeight]
  | cons s rest ih =>
    rcases s with ⟨e, b⟩
    rw [walkReverse, walkHeight_append, ih]
    cases b <;> simp [walkHeight, stepDelta]

private lemma walkWeight_reverse {L : ℕ} [NeZero L] {K : Type} [Field K]
    (W : List (SignedStep L K)) : walkWeight (walkReverse W) = (walkWeight W)⁻¹ := by
  induction W with
  | nil => simp [walkReverse, walkWeight]
  | cons s rest ih =>
    rcases s with ⟨e, b⟩
    rw [walkReverse, walkWeight_append, ih, walkWeight, walkWeight, walkWeight, mul_one, mul_inv_rev]
    cases b <;> simp [stepWeight, mul_comm]

private lemma walkSeam_reverse {L : ℕ} [NeZero L] {K : Type} [Field K]
    (W : List (SignedStep L K)) : walkSeam (walkReverse W) = -walkSeam W := by
  induction W with
  | nil => simp [walkReverse, walkSeam]
  | cons s rest ih =>
    rcases s with ⟨e, b⟩
    rw [walkReverse, walkSeam_append, ih]
    cases b <;> simp [walkSeam, stepSeam]

private lemma validWalk_height_eq_seam {L : ℕ} [NeZero L] {K : Type} [Field K]
    {arcs : List (WeightedArc L K)} {u v : Fin L} {W : List (SignedStep L K)}
    (h : ValidWalk arcs u v W) :
    walkHeight W = (v.val : ℤ) - (u.val : ℤ) + (L : ℤ) * walkSeam W := by
  induction h with
  | nil u => simp [walkHeight, walkSeam]
  | cons _ hsrc hdst _ ih =>
    simp only [walkHeight, walkSeam, mul_add]
    have hs := stepSeam_identity ‹SignedStep L K›
    rw [hsrc, hdst] at hs
    linarith

private lemma validWalk_closed_height {L : ℕ} [NeZero L] {K : Type} [Field K]
    {arcs : List (WeightedArc L K)} {u : Fin L} {W : List (SignedStep L K)}
    (h : ValidWalk arcs u u W) :
    walkHeight W = (L : ℤ) * walkSeam W := by
  have := validWalk_height_eq_seam h; linarith

/-- Stable-space transport along a cycle: for `N ≥ ∑ l, card (Dom l)`, every forward arc
induces a linear equivalence `stableIsoK` between `range ((monodromyK u)^N)` and
`range ((monodromyK (u + k))^N)`! -/
private lemma cycleArcMapK_stable_bijective {K : Type} [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e))
    {N : ℕ} (hN : ∀ i : Fin L, Fintype.card (Dom i) ≤ N) (u : Fin L) (k : ℕ) :
    let S := fun i : Fin L => LinearMap.range ((cycleMonodromyK hL T i) ^ N)
    (∀ x ∈ S u, cycleArcMapK hL T u k x ∈ S (u + finNat L k)) ∧
    Function.Bijective
      (LinearMap.codRestrict (S (u + finNat L k))
        ((cycleArcMapK hL T u k).comp (S u).subtype)
        (fun x => by
          have hx : x.1 ∈ LinearMap.range ((cycleMonodromyK hL T u) ^ N) := x.2
          rcases hx with ⟨y, hy⟩
          refine ⟨cycleArcMapK hL T u k y, ?_⟩
          have hc := congrFun (congrArg DFunLike.coe (cycleArcMapK_pow_monodromy hL T u k N)) y
          simpa [hy] using hc.symm)) := by
  intro S
  have hMap : ∀ (v : Fin L) (m : ℕ), ∀ x ∈ S v, cycleArcMapK hL T v m x ∈ S (v + finNat L m) := by
    intro v m x ⟨y, hy⟩
    refine ⟨cycleArcMapK hL T v m y, ?_⟩
    have hc := congrFun (congrArg DFunLike.coe (cycleArcMapK_pow_monodromy hL T v m N)) y
    simpa [hy] using hc.symm
  -- First show `monodromyK` is bijective on `S v` (by Fitting decomposition!).
  have hMonoBij : ∀ v : Fin L,
      Function.Bijective ((cycleMonodromyK hL T v).restrict (p := S v) (q := S v) (fun x hx => by
        have hx' : x ∈ LinearMap.range ((cycleMonodromyK hL T v) ^ N) := hx
        rcases hx' with ⟨y, rfl⟩
        exact ⟨cycleMonodromyK hL T v y, by rw [← end_pow_succ_applyK, end_pow_succ_apply_rightK]⟩)) := by
    intro v
    have hFit := fitting_isComplK (N := N) (cycleMonodromyK hL T v) (by rw [Module.finrank_fintype_fun_eq_card]; exact hN v)
    have hInj : Function.Injective ((cycleMonodromyK hL T v).restrict (p := S v) (q := S v) (fun x hx => by
        have hx' : x ∈ LinearMap.range ((cycleMonodromyK hL T v) ^ N) := hx
        rcases hx' with ⟨y, rfl⟩
        exact ⟨cycleMonodromyK hL T v y, by rw [← end_pow_succ_applyK, end_pow_succ_apply_rightK]⟩)) := by
      rw [injective_iff_map_eq_zero]
      intro ⟨x, hx⟩ h0
      have hx0 : cycleMonodromyK hL T v x = 0 := congrArg Subtype.val h0
      have hInKer : x ∈ LinearMap.ker ((cycleMonodromyK hL T v) ^ N) := by
        cases N with
        | zero =>
          have hcard0 : Fintype.card (Dom v) = 0 := by have := hN v; omega
          rw [LinearMap.mem_ker]; funext a
          exact False.elim ((Fintype.card_eq_zero_iff.mp hcard0).false a)
        | succ m =>
          rw [LinearMap.mem_ker, end_pow_succ_apply_rightK, hx0, map_zero]
      apply Subtype.ext
      exact Submodule.disjoint_def.mp hFit.disjoint x hx hInKer
    exact ⟨hInj, LinearMap.surjective_of_injective hInj⟩
  -- For a single step `k = 1`, its composition with `L - 1` steps equals `monodromyK` on `S`,
  -- hence `cycleSiteMapK` is bijective on `S`, and by induction so is `cycleArcMapK u k`!
  have hStepBij : ∀ v : Fin L,
      Function.Bijective
        (LinearMap.codRestrict (S (v + finNat L 1))
          ((cycleArcMapK hL T v 1).comp (S v).subtype)
          (fun x => hMap v 1 x.1 x.2)) := by
    intro v
    let f1 : S v →ₗ[K] S (v + finNat L 1) :=
      LinearMap.codRestrict (S (v + finNat L 1)) ((cycleArcMapK hL T v 1).comp (S v).subtype)
        (fun x => hMap v 1 x.1 x.2)
    let fRest : S (v + finNat L 1) →ₗ[K] S (v + finNat L 1 + finNat L (L - 1)) :=
      LinearMap.codRestrict _ ((cycleArcMapK hL T (v + finNat L 1) (L - 1)).comp (S _).subtype)
        (fun x => hMap (v + finNat L 1) (L - 1) x.1 x.2)
    have hEqEnd : v + finNat L 1 + finNat L (L - 1) = v := by
      rw [add_assoc, ← finNat_add, show 1 + (L - 1) = L by omega, finNat_self, add_zero]
    have hInj1 : Function.Injective f1 := by
      intro x y hxy
      have hComp : ∀ z : S v,
          domLinEquivK hEqEnd (fRest (f1 z)).1 = (cycleMonodromyK hL T v) z.1 := by
        intro z
        have h1L : 1 + (L - 1) = L := by omega
        have hAdd := congrFun (congrArg DFunLike.coe (cycleArcMapK_add hL T v 1 (L - 1))) z.1
        ext a
        change cycleArcMapK hL T (v + finNat L 1) (L - 1) (cycleArcMapK hL T v 1 z.1) (hEqEnd.symm ▸ a) =
          cycleArcMapK hL T v L z.1 ((by rw [finNat_self, add_zero] : v + finNat L L = v).symm ▸ a)
        have hArcEq : ∀ (n m : ℕ) (hnm : n = m) (w : Dom v → K) (b : Dom (v + finNat L m)),
            cycleArcMapK hL T v n w (congrArg (fun t => v + finNat L t) hnm.symm ▸ b) =
              cycleArcMapK hL T v m w b := by
          intro n m hnm; subst hnm; intro w b; rfl
        have hA := congrFun hAdd ((by rw [h1L, finNat_self, add_zero] : v + finNat L (1 + (L - 1)) = v).symm ▸ a)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, domLinEquivK_apply] at hA
        rw [← hArcEq (1 + (L - 1)) L h1L z.1]
        convert hA.symm using 2 <;> simp only [dom_cast_trans]
      have hEqM : (cycleMonodromyK hL T v) x.1 = (cycleMonodromyK hL T v) y.1 := by
        rw [← hComp x, ← hComp y, hxy]
      exact (hMonoBij v).1 (Subtype.ext hEqM)
    -- Similarly `f1` at every cut is injective, so `finrank (S v) ≤ finrank (S (v + 1))` around the cycle,
    -- forcing all `finrank (S v)` equal, hence `f1` is also surjective!
    have hLeAll : ∀ w : Fin L, Module.finrank K (S w) ≤ Module.finrank K (S (w + 1)) := by
      intro w
      -- Repeat injectivity argument at `w`!
      let fw : S w →ₗ[K] S (w + finNat L 1) :=
        LinearMap.codRestrict _ ((cycleArcMapK hL T w 1).comp (S w).subtype) (fun x => hMap w 1 x.1 x.2)
      let fwR : S (w + finNat L 1) →ₗ[K] S (w + finNat L 1 + finNat L (L - 1)) :=
        LinearMap.codRestrict _ ((cycleArcMapK hL T (w + finNat L 1) (L - 1)).comp (S _).subtype)
          (fun x => hMap (w + finNat L 1) (L - 1) x.1 x.2)
      have hEqW : w + finNat L 1 + finNat L (L - 1) = w := by
        rw [add_assoc, ← finNat_add, show 1 + (L - 1) = L by omega, finNat_self, add_zero]
      have hInjw : Function.Injective fw := by
        intro x y hxy
        have hComp : ∀ z : S w,
            domLinEquivK hEqW (fwR (fw z)).1 = (cycleMonodromyK hL T w) z.1 := by
          intro z
          have h1L : 1 + (L - 1) = L := by omega
          have hAdd := congrFun (congrArg DFunLike.coe (cycleArcMapK_add hL T w 1 (L - 1))) z.1
          ext a
          change cycleArcMapK hL T (w + finNat L 1) (L - 1) (cycleArcMapK hL T w 1 z.1) (hEqW.symm ▸ a) =
            cycleArcMapK hL T w L z.1 ((by rw [finNat_self, add_zero] : w + finNat L L = w).symm ▸ a)
          have hArcEq : ∀ (n m : ℕ) (hnm : n = m) (u0 : Dom w → K) (b : Dom (w + finNat L m)),
              cycleArcMapK hL T w n u0 (congrArg (fun t => w + finNat L t) hnm.symm ▸ b) =
                cycleArcMapK hL T w m u0 b := by
            intro n m hnm; subst hnm; intro u0 b; rfl
          have hA := congrFun hAdd ((by rw [h1L, finNat_self, add_zero] : w + finNat L (1 + (L - 1)) = w).symm ▸ a)
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, domLinEquivK_apply] at hA
          rw [← hArcEq (1 + (L - 1)) L h1L z.1]
          convert hA.symm using 2 <;> simp only [dom_cast_trans]
        have hEqM : (cycleMonodromyK hL T w) x.1 = (cycleMonodromyK hL T w) y.1 := by
          rw [← hComp x, ← hComp y, hxy]
        exact (hMonoBij w).1 (Subtype.ext hEqM)
      have hRk := LinearMap.finrank_le_finrank_of_injective hInjw
      rw [finNat_one] at hRk; exact hRk
    have hLeSteps : ∀ (m : ℕ) (w : Fin L), Module.finrank K (S w) ≤ Module.finrank K (S (w + finNat L m)) := by
      intro m; induction m with
      | zero => intro w; rw [finNat_zero, add_zero]
      | succ m ihm =>
        intro w
        calc Module.finrank K (S w) ≤ Module.finrank K (S (w + finNat L m)) := ihm w
          _ ≤ Module.finrank K (S (w + finNat L m + 1)) := hLeAll _
          _ = Module.finrank K (S (w + finNat L (m + 1))) := by rw [finNat_add, finNat_one, add_assoc]
    have hRkEq : Module.finrank K (S v) = Module.finrank K (S (v + finNat L 1)) := by
      apply le_antisymm
      · exact LinearMap.finrank_le_finrank_of_injective hInj1
      · have hBack := hLeSteps (L - 1) (v + finNat L 1)
        rwa [hEqEnd] at hBack
    exact ⟨hInj1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hRkEq).mp hInj1⟩
  refine ⟨hMap u k, ?_⟩
  induction k with
  | zero =>
    constructor
    · intro x y hxy
      apply Subtype.ext; ext a
      have h0 : u + finNat L 0 = u := by rw [finNat_zero, add_zero]
      have h := congrFun (congrArg Subtype.val hxy) (h0.symm ▸ a)
      simp only [LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.coe_subtype,
        cycleArcMapK, LinearEquiv.coe_toLinearMap, domLinEquivK_apply] at h
      have ha : (by rw [finNat_zero, add_zero] : u = u + finNat L 0).symm ▸ (h0.symm ▸ a) = a :=
        dom_cast_comp (Dom := Dom) _ _ rfl a
      rwa [ha] at h
    · intro ⟨y, hy⟩
      have h0 : u + finNat L 0 = u := by rw [finNat_zero, add_zero]
      let x := domLinEquivK h0 y
      have hx : x ∈ S u := by
        rcases hy with ⟨z, hz⟩
        refine ⟨domLinEquivK h0 z, ?_⟩
        ext a; simp only [x, domLinEquivK_apply]
        have hEq : ∀ (p q : Fin L) (hpq : p = q) (w : Dom p → K) (b : Dom q),
            ((cycleMonodromyK hL T p) ^ N) w (hpq.symm ▸ b) =
              ((cycleMonodromyK hL T q) ^ N) (domLinEquivK hpq w) b := by
          intro p q hpq; subst hpq; intro w b; rfl
        rw [← hEq (u + finNat L 0) u h0 z a, hz]
      refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
      ext a
      change cycleArcMapK hL T u 0 x a = y a
      rw [cycleArcMapK_zero_apply]; dsimp only [x]; rw [domLinEquivK_apply]
      exact congrArg y (dom_cast_comp _ _ rfl a)
  | succ k ih =>
    -- Factor `cycleArcMapK u (k + 1)` as `step 1` after `cycleArcMapK u k`!
    have hAdd := cycleArcMapK_add hL T u k 1
    have hBij1 := hStepBij (u + finNat L k)
    have hE : u + finNat L k + finNat L 1 = u + finNat L (k + 1) := by rw [finNat_add, add_assoc]
    let eEq : S (u + finNat L k + finNat L 1) ≃ₗ[K] S (u + finNat L (k + 1)) :=
      { toFun := fun z => ⟨domLinEquivK hE z.1, by
          rcases z.2 with ⟨w, hw⟩
          refine ⟨domLinEquivK hE w, ?_⟩
          ext a; simp only [domLinEquivK_apply]
          have hEq : ∀ (p q : Fin L) (hpq : p = q) (v0 : Dom p → K) (b : Dom q),
              ((cycleMonodromyK hL T p) ^ N) v0 (hpq.symm ▸ b) =
                ((cycleMonodromyK hL T q) ^ N) (domLinEquivK hpq v0) b := by
            intro p q hpq; subst hpq; intro v0 b; rfl
          rw [← hEq _ _ hE w a, hw]⟩
        invFun := fun z => ⟨domLinEquivK hE.symm z.1, by
          rcases z.2 with ⟨w, hw⟩
          refine ⟨domLinEquivK hE.symm w, ?_⟩
          ext a; simp only [domLinEquivK_apply]
          have hEq : ∀ (p q : Fin L) (hpq : p = q) (v0 : Dom p → K) (b : Dom q),
              ((cycleMonodromyK hL T p) ^ N) v0 (hpq.symm ▸ b) =
                ((cycleMonodromyK hL T q) ^ N) (domLinEquivK hpq v0) b := by
            intro p q hpq; subst hpq; intro v0 b; rfl
          rw [← hEq _ _ hE.symm w a, hw]⟩
        left_inv := fun z => Subtype.ext (by
          ext a; change domLinEquivK hE.symm (domLinEquivK hE z.1) a = z.1 a
          rw [domLinEquivK_apply, domLinEquivK_apply]
          exact congrArg z.1 (dom_cast_comp (Dom := Dom) hE hE.symm rfl a))
        right_inv := fun z => Subtype.ext (by
          ext a; change domLinEquivK hE (domLinEquivK hE.symm z.1) a = z.1 a
          rw [domLinEquivK_apply, domLinEquivK_apply]
          exact congrArg z.1 (dom_cast_comp (Dom := Dom) hE.symm hE rfl a))
        map_add' := fun x y => Subtype.ext (map_add (domLinEquivK hE) x.1 y.1)
        map_smul' := fun c x => Subtype.ext (map_smul (domLinEquivK hE) c x.1) }
    have hCompEq :
        (LinearMap.codRestrict (S (u + finNat L (k + 1)))
          ((cycleArcMapK hL T u (k + 1)).comp (S u).subtype)
          (fun x => hMap u (k + 1) x.1 x.2)) =
        eEq.toLinearMap.comp
          ((LinearMap.codRestrict (S (u + finNat L k + finNat L 1))
            ((cycleArcMapK hL T (u + finNat L k) 1).comp (S (u + finNat L k)).subtype)
            (fun x => hMap (u + finNat L k) 1 x.1 x.2)).comp
          (LinearMap.codRestrict (S (u + finNat L k))
            ((cycleArcMapK hL T u k).comp (S u).subtype)
            (fun x => hMap u k x.1 x.2))) := by
      ext x a
      have h := congrFun (congrArg DFunLike.coe hAdd) x.1
      change cycleArcMapK hL T u (k + 1) x.1 a =
        domLinEquivK hE (cycleArcMapK hL T (u + finNat L k) 1 (cycleArcMapK hL T u k x.1)) a
      exact congrFun h a
    rw [hCompEq]
    exact eEq.bijective.comp (hBij1.comp ih)

/-- **NECESSITY TEST 1 (`weightedCycle_zeroWinding_weight_one`):**
If `(T₀, T₁)` satisfies `arcs` on `C_L` (`L ≥ 2`) and `evalFullTNK (cycleInc L) T₀ ∅ ≠ 0`,
then EVERY zero-winding closed walk `W` has `walkWeight W = 1`! -/
theorem weightedCycle_zeroWinding_weight_one {K : Type} [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e))
    (arcs : List (WeightedArc L K))
    (hSat : SatisfiesWeightedArcs hL T₀ T₁ arcs)
    (hTr0 : evalFullTNK (cycleInc L) T₀ ∅ emptyLegAssign ≠ 0)
    {u : Fin L} {W : List (SignedStep L K)}
    (hW : ValidWalk arcs u u W) (hZero : walkHeight W = 0) :
    walkWeight W = 1 := by
  let N : ℕ := ∑ i : Fin L, Fintype.card (Dom i)
  have hN : ∀ i : Fin L, Fintype.card (Dom i) ≤ N := fun i =>
    Finset.single_le_sum (f := fun j => Fintype.card (Dom j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let S := fun i : Fin L => LinearMap.range ((cycleMonodromyK hL T₀ i) ^ N)
  -- Helper: canonical linear equivalence `arcIso u k : S u ≃ₗ[K] S (u + finNat L k)`.
  let arcIso (v : Fin L) (k : ℕ) : S v ≃ₗ[K] S (v + finNat L k) :=
    LinearEquiv.ofBijective
      (LinearMap.codRestrict (S (v + finNat L k)) ((cycleArcMapK hL T₀ v k).comp (S v).subtype)
        (fun x => (cycleArcMapK_stable_bijective hL T₀ hN v k).1 x.1 x.2))
      (cycleArcMapK_stable_bijective hL T₀ hN v k).2
  -- Step 1: Rotate the closed walk `W` so it starts at a cut `uMax` achieving maximum prefix height!
  -- Rather than rotating `W`, we can equivalently take `Hmax : ℤ` = max prefix height along `W`,
  -- and transport a nonzero vector from `S u` at height `0` up to `Hmax`!
  -- Wait: rotating `W` to start at the peak makes `d_start = d_end = 0` so `P₁(0) = id` directly!
  have hMaxSplit : ∀ (W' : List (SignedStep L K)) (v : Fin L),
      ValidWalk arcs v v W' → walkHeight W' = 0 →
      ∃ (uP : Fin L) (W₁ W₂ : List (SignedStep L K)),
        W' = W₁ ++ W₂ ∧
        ValidWalk arcs v uP W₁ ∧ ValidWalk arcs uP v W₂ ∧
        (∀ (P₁ P₂ : List (SignedStep L K)), W₂ ++ W₁ = P₁ ++ P₂ → walkHeight P₁ ≤ 0) := by
    -- Find a split `W' = W₁ ++ W₂` maximizing `walkHeight W₁`!
    intro W' v hW' hZ'
    -- Pick a split maximizing `walkHeight (W'.take k)`!
    have hMaxEx : ∃ k ≤ W'.length, ∀ j ≤ W'.length, walkHeight (W'.take j) ≤ walkHeight (W'.take k) := by
      have hFin : (Finset.range (W'.length + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      obtain ⟨k, hkMem, hkMax⟩ := Finset.exists_max_image (Finset.range (W'.length + 1))
        (fun j => walkHeight (W'.take j)) hFin
      exact ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hkMem),
        fun j hj => hkMax j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))⟩
    rcases hMaxEx with ⟨k, hkLe, hkMax⟩
    have hSplitValid : ∀ (A B : List (SignedStep L K)) (a b : Fin L),
        ValidWalk arcs a b (A ++ B) → ∃ c : Fin L, ValidWalk arcs a c A ∧ ValidWalk arcs c b B := by
      intro A; induction A with
      | nil => intro B a b hAB; exact ⟨a, ValidWalk.nil a, hAB⟩
      | cons s rest ih =>
        intro B a b hAB
        cases hAB with
        | cons hs hsrc hdst hrest =>
          rcases ih B _ b hrest with ⟨c, h1, h2⟩
          exact ⟨c, ValidWalk.cons hs hsrc hdst h1, h2⟩
    have hEqTake : W' = W'.take k ++ W'.drop k := (List.take_append_drop k W').symm
    rcases hSplitValid (W'.take k) (W'.drop k) v v (hEqTake ▸ hW') with ⟨uP, hW1, hW2⟩
    refine ⟨uP, W'.take k, W'.drop k, hEqTake, hW1, hW2, ?_⟩
    intro P₁ P₂ hRot
    -- Every prefix `P₁` of `W'.drop k ++ W'.take k` is either a prefix of `W'.drop k`
    -- or `W'.drop k ++ (prefix of W'.take k)`!
    have hLenP1 : P₁.length ≤ (W'.drop k).length ∨ (W'.drop k).length < P₁.length := le_or_gt _ _
    rcases hLenP1 with hLe | hGt
    · have hP1 : P₁ = (W'.drop k).take P₁.length := by
        have := congrArg (List.take P₁.length) hRot
        rw [List.take_left, List.take_append_of_le_length hLe] at this
        exact this.symm
      have hTake : W'.take (k + P₁.length) = W'.take k ++ (W'.drop k).take P₁.length := by
        rw [← List.take_append_drop k (W'.take (k + P₁.length))]
        congr 1
        · rw [List.take_take, Nat.min_eq_left (Nat.le_add_right k _)]
        · rw [List.drop_take]
          congr 1; omega
      have hBound : k + P₁.length ≤ W'.length := by
        have hDropLen : (W'.drop k).length = W'.length - k := List.length_drop
        omega
      have hMax := hkMax (k + P₁.length) hBound
      rw [hTake, walkHeight_append, ← hP1] at hMax
      linarith
    · let r := P₁.length - (W'.drop k).length
      have hP1 : P₁ = W'.drop k ++ (W'.take k).take r := by
        have := congrArg (List.take P₁.length) hRot
        rw [List.take_left, List.take_append] at this
        have hDrop : (W'.drop k).take P₁.length = W'.drop k :=
          List.take_of_length_le (le_of_lt hGt)
        rw [hDrop] at this
        exact this.symm
      have hTakeR : (W'.take k).take r = W'.take (min r k) := by
        rw [List.take_take]
      have hMax := hkMax (min r k) (le_trans (Nat.min_le_right r k) hkLe)
      have hSum0 : walkHeight (W'.take k) + walkHeight (W'.drop k) = 0 := by
        rw [← walkHeight_append, ← hEqTake]; exact hZ'
      rw [hP1, walkHeight_append, hTakeR]
      linarith
  rcases hMaxSplit W u hW hZero with ⟨uP, W₁, W₂, hWsplit, hW1, hW2, hPeak⟩
  let Wrot := W₂ ++ W₁
  have hWrotValid : ValidWalk arcs uP uP Wrot := validWalk_append hW2 hW1
  have hWrotZero : walkHeight Wrot = 0 := by
    dsimp only [Wrot]; rw [walkHeight_append, add_comm, ← walkHeight_append, ← hWsplit]; exact hZero
  have hWrotWeight : walkWeight Wrot = walkWeight W := by
    dsimp only [Wrot]; rw [walkWeight_append, mul_comm, ← walkWeight_append, ← hWsplit]
  -- Pick a nonzero vector `x₀ ∈ S uP` (since `tr(monodromyK T₀ uP) = evalFullTNK T₀ ≠ 0`!).
  have hSNonzero : ∃ x₀ : S uP, x₀.1 ≠ 0 := by
    by_contra hall; push Not at hall
    apply hTr0
    rw [evalFullTNK_cycle_eq_trace_monodromyK hL T₀ uP,
        basisTraceK_eq_stable (N := N) (Pi.basisFun K (Dom uP)) (cycleMonodromyK hL T₀ uP)
          (by rw [Module.finrank_fintype_fun_eq_card]; exact hN uP)]
    unfold basisTraceK
    apply Finset.sum_eq_zero; intro i _
    have h0 : (Module.finBasis K (S uP) i) = 0 := Subtype.ext (hall _)
    rw [h0, map_zero, map_zero]; rfl
  rcases hSNonzero with ⟨x₀, hx₀⟩
  -- For any `d : ℕ`, define the unique stable vector `lift d ∈ S (uP - finNat L d)` that maps
  -- to `x₀` under `cycleArcMapK T₀ (uP - finNat L d) d`!
  -- Actually even simpler: define `lift (v : Fin L) (d : ℕ) (hv : v + finNat L d = uP) : S v`!
  -- Check: along any prefix `P` of `Wrot` ending at `v` with height `h ≤ 0`, let `d := (-h).toNat : ℕ`!
  -- Then `v + finNat L d = uP` AND `P₁(v, d) (lift v d hv) = (walkWeight P) • x₀`!!
  have hStepShift : ∀ (v : Fin L) (d : ℕ) (hv : v + finNat L d = uP),
      ∃ x : S v,
        domLinEquivK hv (cycleArcMapK hL T₀ v d x.1) = x₀.1 := by
    intro v d hv
    let xTgt : S (v + finNat L d) := ⟨domLinEquivK hv.symm x₀.1, by
      rcases x₀.2 with ⟨y, hy⟩
      refine ⟨domLinEquivK hv.symm y, ?_⟩
      ext a; simp only [domLinEquivK_apply]
      have hEq : ∀ (p q : Fin L) (hpq : p = q) (w : Dom p → K) (b : Dom q),
          ((cycleMonodromyK hL T₀ p) ^ N) w (hpq.symm ▸ b) =
            ((cycleMonodromyK hL T₀ q) ^ N) (domLinEquivK hpq w) b := by
        intro p q hpq; subst hpq; intro w b; rfl
      rw [← hEq uP (v + finNat L d) hv.symm y a, hy]⟩
    let x := (arcIso v d).symm xTgt
    refine ⟨x, ?_⟩
    have hApp : cycleArcMapK hL T₀ v d x.1 = domLinEquivK hv.symm x₀.1 :=
      congrArg Subtype.val ((arcIso v d).apply_symm_apply xTgt)
    rw [hApp]; ext a; rw [domLinEquivK_apply, domLinEquivK_apply]
    exact congrArg x₀.1 (dom_cast_comp hv.symm hv rfl a)
  -- Induction along prefixes of `Wrot` maintaining:
  -- at prefix `P` from `uP` to `v` with `walkHeight P = -(d : ℤ)` and `hv : v + finNat L d = uP`,
  -- for any `x : S v` with `domLinEquivK hv (cycleArcMapK T₀ v d x.1) = x₀.1`, we have:
  -- `domLinEquivK hv (cycleArcMapK T₁ v d x.1) = (walkWeight P : K) • x₀.1`!
  have hInv : ∀ (P R : List (SignedStep L K)) (v : Fin L),
      Wrot = P ++ R →
      ValidWalk arcs uP v P →
      ∀ (d : ℕ) (hd : walkHeight P = -(d : ℤ)) (hv : v + finNat L d = uP) (x : S v),
        domLinEquivK hv (cycleArcMapK hL T₀ v d x.1) = x₀.1 →
        domLinEquivK hv (cycleArcMapK hL T₁ v d x.1) = (walkWeight P : K) • x₀.1 := by
    intro P
    induction P using List.reverseRecOn with
    | nil =>
      intro R v _ hP d hd hv x hx
      cases hP
      have hd0 : d = 0 := by simp [walkHeight] at hd; omega
      subst hd0
      have hxEq : x.1 = x₀.1 := by
        ext a
        have h := congrFun hx a
        rw [domLinEquivK_apply, cycleArcMapK_zero_apply] at h
        exact (congrArg x.1 (dom_cast_comp _ _ rfl a)).symm.trans h
      ext a
      rw [domLinEquivK_apply, cycleArcMapK_zero_apply, walkWeight, Units.val_one, one_smul, hxEq]
      exact congrArg x₀.1 (dom_cast_comp _ _ rfl a)
    | append_singleton P s ih =>
      intro R v hWrot hPs d hd hv x hx
      -- Split `ValidWalk arcs uP v (P ++ [s])` into `ValidWalk arcs uP vPrev P` and step `s`!
      have hSplitLast : ∀ (A : List (SignedStep L K)) (a b : Fin L),
          ValidWalk arcs a b (A ++ [s]) →
          ∃ c : Fin L, ValidWalk arcs a c A ∧ s.1 ∈ arcs ∧ stepSrc s = c ∧ stepDst s = b := by
        intro A; induction A with
        | nil =>
          intro a b hA
          cases hA with
          | cons hs hsrc hdst hrest =>
            cases hrest; exact ⟨a, ValidWalk.nil a, hs, hsrc, hdst⟩
        | cons t rest iht =>
          intro a b hA
          cases hA with
          | cons ht htsrc htdst hrest =>
            rcases iht _ b hrest with ⟨c, h1, h2⟩
            exact ⟨c, ValidWalk.cons ht htsrc htdst h1, h2⟩
      rcases hSplitLast P uP v hPs with ⟨vPrev, hP, hsIn, hSrc, hDst⟩
      have hPHeightLe : walkHeight P ≤ 0 := hPeak P (s :: R) (by simpa [List.append_assoc] using hWrot)
      let dPrev : ℕ := (-walkHeight P).toNat
      have hdPrev : walkHeight P = -(dPrev : ℤ) := by dsimp [dPrev]; omega
      have hvPrev : vPrev + finNat L dPrev = uP := by
        have hSeam := validWalk_height_eq_seam hP
        have hMod : (vPrev.val + dPrev) % L = uP.val := by
          have hEqZ : ((vPrev.val + dPrev : ℕ) : ℤ) = (uP.val : ℤ) + (L : ℤ) * (-walkSeam P) := by
            push_cast; linarith
          have hModZ : ((vPrev.val + dPrev : ℕ) : ℤ) % (L : ℤ) = (uP.val : ℤ) % (L : ℤ) := by
            rw [hEqZ, Int.add_mul_emod_self_left]
          have hModN : (vPrev.val + dPrev) % L = uP.val % L := by exact_mod_cast hModZ
          rwa [Nat.mod_eq_of_lt uP.isLt] at hModN
        apply Fin.ext
        simpa [Fin.val_add, finNat, Nat.add_mod_mod] using hMod
      rcases hStepShift vPrev dPrev hvPrev with ⟨xPrev, hxPrev⟩
      have hIH := ih (s :: R) vPrev (by simpa [List.append_assoc] using hWrot) hP dPrev hdPrev hvPrev xPrev hxPrev
      -- Compare `x` and `xPrev` across step `s = (e, dir)`!
      have hHeightStep : walkHeight P + stepDelta s = -(d : ℤ) := by
        simpa [walkHeight_append, walkHeight] using hd
      have hWeightStep : walkWeight (P ++ [s]) = walkWeight P * stepWeight s := by
        simp [walkWeight_append, walkWeight]
      rcases s with ⟨e, dir⟩
      cases dir
      · -- Backward step `e : v → vPrev` of length `e.arc.len`: `d = dPrev + e.arc.len`!
        simp only [stepSrc, stepDst, stepDelta, stepWeight, Bool.false_eq_true, ↓reduceIte] at hSrc hDst hHeightStep hWeightStep
        have hdEq : d = e.arc.len + dPrev := by omega
        have hStepEnd : v + finNat L e.arc.len = vPrev := by rw [← hDst]; exact hSrc
        -- `cycleArcMapK T₀ v e.arc.len x = xPrev` (since both map to `x₀` under `cycleArcMapK T₀ vPrev dPrev`!).
        have hMapX : domLinEquivK hStepEnd (cycleArcMapK hL T₀ v e.arc.len x.1) = xPrev.1 := by
          have h1 : domLinEquivK hvPrev (cycleArcMapK hL T₀ vPrev dPrev
              (domLinEquivK hStepEnd (cycleArcMapK hL T₀ v e.arc.len x.1))) = x₀.1 := by
            rw [← hx]
            have hAdd := congrFun (congrArg DFunLike.coe (cycleArcMapK_add hL T₀ v e.arc.len dPrev)) x.1
            ext a
            have hEqD : cycleArcMapK hL T₀ v (e.arc.len + dPrev) x.1 =
                domLinEquivK (congrArg (fun t => v + finNat L t) hdEq)
                  (cycleArcMapK hL T₀ v d x.1) :=
              cycleArcMapK_congr_len hL T₀ v hdEq.symm x.1
            have hEqA : ∀ (p q : Fin L) (hpq : p = q) (w : Dom p → K) (b : Dom (q + finNat L dPrev)),
                cycleArcMapK hL T₀ p dPrev w (congrArg (· + finNat L dPrev) hpq.symm ▸ b) =
                  cycleArcMapK hL T₀ q dPrev (domLinEquivK hpq w) b := by
              intro p q hpq; subst hpq; intro w b; rfl
            have hA := congrFun hAdd ((by rw [← hdEq]; exact hv : v + finNat L (e.arc.len + dPrev) = uP).symm ▸ a)
            simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, domLinEquivK_apply] at hA ⊢
            rw [← hEqA (v + finNat L e.arc.len) vPrev hStepEnd]
            rw [hEqD] at hA
            simpa [domLinEquivK_apply, dom_cast_trans, dom_cast_self] using hA.symm
          have hInS : domLinEquivK hStepEnd (cycleArcMapK hL T₀ v e.arc.len x.1) ∈ S vPrev := by
            have hMem := (cycleArcMapK_stable_bijective hL T₀ hN v e.arc.len).1 x.1 x.2
            rcases hMem with ⟨y, hy⟩
            refine ⟨domLinEquivK hStepEnd y, ?_⟩
            ext a; simp only [domLinEquivK_apply]
            have hEq : ∀ (p q : Fin L) (hpq : p = q) (w : Dom p → K) (b : Dom q),
                ((cycleMonodromyK hL T₀ p) ^ N) w (hpq.symm ▸ b) =
                  ((cycleMonodromyK hL T₀ q) ^ N) (domLinEquivK hpq w) b := by
              intro p q hpq; subst hpq; intro w b; rfl
            rw [← hEq _ _ hStepEnd y a, hy]
          have hEqIso : arcIso vPrev dPrev ⟨domLinEquivK hStepEnd (cycleArcMapK hL T₀ v e.arc.len x.1), hInS⟩ =
              arcIso vPrev dPrev xPrev := by
            apply Subtype.ext
            exact (domLinEquivK hvPrev).injective (h1.trans hxPrev.symm)
          exact congrArg Subtype.val ((arcIso vPrev dPrev).injective hEqIso)
        -- Now compute `cycleArcMapK T₁ v d x.1`:
        -- `A_e^1(x) = e.weight⁻¹ • A_e^0(x) = e.weight⁻¹ • xPrev`!
        have hSatE := hSat e hsIn
        have hArc1 : domLinEquivK hStepEnd (cycleArcMapK hL T₁ v e.arc.len x.1) =
            ((e.weight⁻¹ : Kˣ) : K) • xPrev.1 := by
          rw [← hMapX]
          have hE0 := congrFun (congrArg DFunLike.coe hSatE) (hDst ▸ x.1)
          have hEqStart : ∀ (p q : Fin L) (hpq : p = q) (T : ∀ i : Fin L, HNTensorK K Dom (cycleInc L i))
              (w : Dom p → K) (b : Dom (q + finNat L e.arc.len)),
              cycleArcMapK hL T p e.arc.len w (congrArg (· + finNat L e.arc.len) hpq.symm ▸ b) =
                cycleArcMapK hL T q e.arc.len (domLinEquivK hpq w) b := by
            intro p q hpq; subst hpq; intro T w b; rfl
          have hRel : cycleArcMapK hL T₀ v e.arc.len x.1 =
              (e.weight : K) • cycleArcMapK hL T₁ v e.arc.len x.1 := by
            ext b
            have hb := congrFun hE0 (congrArg (· + finNat L e.arc.len) hDst.symm ▸ b)
            simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at hb ⊢
            rw [hEqStart e.arc.start v hDst T₀, hEqStart e.arc.start v hDst T₁] at hb
            have hDomX : domLinEquivK hDst (hDst ▸ x.1) = x.1 := domLinEquivK_cast_symm hDst x.1
            rw [hDomX] at hb; exact hb
          rw [hRel, map_smul, smul_smul, Units.val_inv_eq_inv_val, inv_mul_cancel₀ e.weight.ne_zero, one_smul]
        -- Apply `cycleArcMapK T₁ vPrev dPrev` to `hArc1` and use `hIH`!
        have hAdd1 := congrFun (congrArg DFunLike.coe (cycleArcMapK_add hL T₁ v e.arc.len dPrev)) x.1
        have hStep1 : domLinEquivK hv (cycleArcMapK hL T₁ v d x.1) =
            domLinEquivK hvPrev (cycleArcMapK hL T₁ vPrev dPrev
              (domLinEquivK hStepEnd (cycleArcMapK hL T₁ v e.arc.len x.1))) := by
          ext a
          have hEqD : cycleArcMapK hL T₁ v (e.arc.len + dPrev) x.1 =
              domLinEquivK (congrArg (fun t => v + finNat L t) hdEq)
                (cycleArcMapK hL T₁ v d x.1) :=
            cycleArcMapK_congr_len hL T₁ v hdEq.symm x.1
          have hEqA : ∀ (p q : Fin L) (hpq : p = q) (w : Dom p → K) (b : Dom (q + finNat L dPrev)),
              cycleArcMapK hL T₁ p dPrev w (congrArg (· + finNat L dPrev) hpq.symm ▸ b) =
                cycleArcMapK hL T₁ q dPrev (domLinEquivK hpq w) b := by
            intro p q hpq; subst hpq; intro w b; rfl
          have hA := congrFun hAdd1 ((by rw [← hdEq]; exact hv : v + finNat L (e.arc.len + dPrev) = uP).symm ▸ a)
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, domLinEquivK_apply] at hA ⊢
          rw [← hEqA (v + finNat L e.arc.len) vPrev hStepEnd]
          rw [hEqD] at hA
          simpa [domLinEquivK_apply, dom_cast_trans, dom_cast_self] using hA
        rw [hStep1, hArc1, map_smul, map_smul, hIH, smul_smul, hWeightStep, Units.val_mul, mul_comm]
      · -- Forward step `e : vPrev → v` of length `e.arc.len`: `dPrev = e.arc.len + d`!
        simp only [stepSrc, stepDst, stepDelta, stepWeight, ↓reduceIte] at hSrc hDst hHeightStep hWeightStep
        have hdPrevEq : dPrev = e.arc.len + d := by omega
        have hStepEnd : vPrev + finNat L e.arc.len = v := by rw [← hSrc]; exact hDst
        -- `cycleArcMapK T₀ vPrev e.arc.len xPrev = x`!
        have hMapX : domLinEquivK hStepEnd (cycleArcMapK hL T₀ vPrev e.arc.len xPrev.1) = x.1 := by
          have h1 : domLinEquivK hv (cycleArcMapK hL T₀ v d
              (domLinEquivK hStepEnd (cycleArcMapK hL T₀ vPrev e.arc.len xPrev.1))) = x₀.1 := by
            rw [← hxPrev]
            have hAdd := congrFun (congrArg DFunLike.coe (cycleArcMapK_add hL T₀ vPrev e.arc.len d)) xPrev.1
            ext a
            have hEqD : cycleArcMapK hL T₀ vPrev (e.arc.len + d) xPrev.1 =
                domLinEquivK (congrArg (fun t => vPrev + finNat L t) hdPrevEq)
                  (cycleArcMapK hL T₀ vPrev dPrev xPrev.1) :=
              cycleArcMapK_congr_len hL T₀ vPrev hdPrevEq.symm xPrev.1
            have hEqA : ∀ (p q : Fin L) (hpq : p = q) (w : Dom p → K) (b : Dom (q + finNat L d)),
                cycleArcMapK hL T₀ p d w (congrArg (· + finNat L d) hpq.symm ▸ b) =
                  cycleArcMapK hL T₀ q d (domLinEquivK hpq w) b := by
              intro p q hpq; subst hpq; intro w b; rfl
            have hA := congrFun hAdd ((by rw [← hdPrevEq]; exact hvPrev : vPrev + finNat L (e.arc.len + d) = uP).symm ▸ a)
            simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, domLinEquivK_apply] at hA ⊢
            rw [← hEqA (vPrev + finNat L e.arc.len) v hStepEnd]
            rw [hEqD] at hA
            simpa [domLinEquivK_apply, dom_cast_trans, dom_cast_self] using hA.symm
          have hInS : domLinEquivK hStepEnd (cycleArcMapK hL T₀ vPrev e.arc.len xPrev.1) ∈ S v := by
            have hMem := (cycleArcMapK_stable_bijective hL T₀ hN vPrev e.arc.len).1 xPrev.1 xPrev.2
            rcases hMem with ⟨y, hy⟩
            refine ⟨domLinEquivK hStepEnd y, ?_⟩
            ext a; simp only [domLinEquivK_apply]
            have hEq : ∀ (p q : Fin L) (hpq : p = q) (w : Dom p → K) (b : Dom q),
                ((cycleMonodromyK hL T₀ p) ^ N) w (hpq.symm ▸ b) =
                  ((cycleMonodromyK hL T₀ q) ^ N) (domLinEquivK hpq w) b := by
              intro p q hpq; subst hpq; intro w b; rfl
            rw [← hEq _ _ hStepEnd y a, hy]
          have hEqIso : arcIso v d ⟨domLinEquivK hStepEnd (cycleArcMapK hL T₀ vPrev e.arc.len xPrev.1), hInS⟩ =
              arcIso v d x := by
            apply Subtype.ext
            exact (domLinEquivK hv).injective (h1.trans hx.symm)
          exact congrArg Subtype.val ((arcIso v d).injective hEqIso)
        -- `x = e.weight • A_e^1(xPrev)`!
        have hSatE := hSat e hsIn
        have hArc1 : x.1 = (e.weight : K) • domLinEquivK hStepEnd (cycleArcMapK hL T₁ vPrev e.arc.len xPrev.1) := by
          rw [← hMapX]
          have hE0 := congrFun (congrArg DFunLike.coe hSatE) (hSrc ▸ xPrev.1)
          have hEqStart : ∀ (p q : Fin L) (hpq : p = q) (T : ∀ i : Fin L, HNTensorK K Dom (cycleInc L i))
              (w : Dom p → K) (b : Dom (q + finNat L e.arc.len)),
              cycleArcMapK hL T p e.arc.len w (congrArg (· + finNat L e.arc.len) hpq.symm ▸ b) =
                cycleArcMapK hL T q e.arc.len (domLinEquivK hpq w) b := by
            intro p q hpq; subst hpq; intro T w b; rfl
          have hRel : cycleArcMapK hL T₀ vPrev e.arc.len xPrev.1 =
              (e.weight : K) • cycleArcMapK hL T₁ vPrev e.arc.len xPrev.1 := by
            ext b
            have hb := congrFun hE0 (congrArg (· + finNat L e.arc.len) hSrc.symm ▸ b)
            simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at hb ⊢
            rw [hEqStart e.arc.start vPrev hSrc T₀, hEqStart e.arc.start vPrev hSrc T₁] at hb
            have hDomX : domLinEquivK hSrc (hSrc ▸ xPrev.1) = xPrev.1 := domLinEquivK_cast_symm hSrc xPrev.1
            rw [hDomX] at hb; exact hb
          rw [hRel, map_smul]
        have hAdd1 := congrFun (congrArg DFunLike.coe (cycleArcMapK_add hL T₁ vPrev e.arc.len d)) xPrev.1
        have hStep1 : domLinEquivK hv (cycleArcMapK hL T₁ v d
            (domLinEquivK hStepEnd (cycleArcMapK hL T₁ vPrev e.arc.len xPrev.1))) =
            domLinEquivK hvPrev (cycleArcMapK hL T₁ vPrev dPrev xPrev.1) := by
          ext a
          have hEqD : cycleArcMapK hL T₁ vPrev (e.arc.len + d) xPrev.1 =
              domLinEquivK (congrArg (fun t => vPrev + finNat L t) hdPrevEq)
                (cycleArcMapK hL T₁ vPrev dPrev xPrev.1) :=
            cycleArcMapK_congr_len hL T₁ vPrev hdPrevEq.symm xPrev.1
          have hEqA : ∀ (p q : Fin L) (hpq : p = q) (w : Dom p → K) (b : Dom (q + finNat L d)),
              cycleArcMapK hL T₁ p d w (congrArg (· + finNat L d) hpq.symm ▸ b) =
                cycleArcMapK hL T₁ q d (domLinEquivK hpq w) b := by
            intro p q hpq; subst hpq; intro w b; rfl
          have hA := congrFun hAdd1 ((by rw [← hdPrevEq]; exact hvPrev : vPrev + finNat L (e.arc.len + d) = uP).symm ▸ a)
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, domLinEquivK_apply] at hA ⊢
          rw [← hEqA (vPrev + finNat L e.arc.len) v hStepEnd]
          rw [hEqD] at hA
          simpa [domLinEquivK_apply, dom_cast_trans, dom_cast_self] using hA.symm
        rw [hArc1, map_smul, map_smul, hStep1, hIH, smul_smul, hWeightStep, Units.val_mul, mul_comm]
  -- Apply `hInv` to the entire walk `P = Wrot, R = [], d = 0, x = x₀`!
  have hEnd := hInv Wrot [] uP (by simp) hWrotValid 0 (by simpa using hWrotZero)
    (by simp [finNat_zero]) x₀ (by
      ext a; rw [domLinEquivK_apply, cycleArcMapK_zero_apply]
      exact congrArg x₀.1 (dom_cast_comp _ _ rfl a))
  have hLHS : domLinEquivK (by simp [finNat_zero] : uP + finNat L 0 = uP)
      (cycleArcMapK hL T₁ uP 0 x₀.1) = x₀.1 := by
    ext a; rw [domLinEquivK_apply, cycleArcMapK_zero_apply]
    exact congrArg x₀.1 (dom_cast_comp _ _ rfl a)
  rw [hLHS] at hEnd
  have hEqScalar : (walkWeight Wrot : K) = 1 := by
    have hSub : ((walkWeight Wrot : K) - 1) • x₀.1 = 0 := by
      rw [sub_smul, one_smul, ← hEnd, sub_self]
    rcases smul_eq_zero.mp hSub with hSc | hVec
    · exact sub_eq_zero.mp hSc
    · exact absurd hVec hx₀
  rw [← hWrotWeight]
  exact Units.ext hEqScalar

/-- Stable-space isomorphism induced by `cycleArcMapK` along `k` steps from cut `v`. -/
private noncomputable def stableArcIso {K : Type} [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {N : ℕ} (hN : ∀ i : Fin L, Fintype.card (Dom i) ≤ N)
    (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e)) (v : Fin L) (k : ℕ) :
    LinearMap.range ((cycleMonodromyK hL T v) ^ N) ≃ₗ[K]
      LinearMap.range ((cycleMonodromyK hL T (v + finNat L k)) ^ N) :=
  LinearEquiv.ofBijective
    (LinearMap.codRestrict (LinearMap.range ((cycleMonodromyK hL T (v + finNat L k)) ^ N))
      ((cycleArcMapK hL T v k).comp (LinearMap.range ((cycleMonodromyK hL T v) ^ N)).subtype)
      (fun x => (cycleArcMapK_stable_bijective hL T hN v k).1 x.1 x.2))
    (cycleArcMapK_stable_bijective hL T hN v k).2

/-- Stable-space transport isomorphism along a cut equality `p = q`. -/
private def stableEqIso {K : Type} [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (N : ℕ) (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e)) {p q : Fin L} (hpq : p = q) :
    LinearMap.range ((cycleMonodromyK hL T p) ^ N) ≃ₗ[K]
      LinearMap.range ((cycleMonodromyK hL T q) ^ N) where
  toFun x := ⟨domLinEquivK hpq x.1, by subst hpq; exact x.2⟩
  invFun x := ⟨domLinEquivK hpq.symm x.1, by subst hpq; exact x.2⟩
  left_inv x := Subtype.ext (by subst hpq; rfl)
  right_inv x := Subtype.ext (by subst hpq; rfl)
  map_add' _ _ := Subtype.ext (by subst hpq; rfl)
  map_smul' _ _ := Subtype.ext (by subst hpq; rfl)

/-- Stable-space transport along any valid walk `W'`, defined by recursion on the list `W'`. -/
private noncomputable def walkTransportAux {K : Type} [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {N : ℕ} (hN : ∀ i : Fin L, Fintype.card (Dom i) ≤ N)
    (arcs : List (WeightedArc L K))
    (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e)) :
    ∀ (W' : List (SignedStep L K)) {v₁ v₂ : Fin L},
      ValidWalk arcs v₁ v₂ W' →
      LinearMap.range ((cycleMonodromyK hL T v₁) ^ N) ≃ₗ[K]
        LinearMap.range ((cycleMonodromyK hL T v₂) ^ N)
  | [], _, _, hW' =>
    stableEqIso hL N T (by cases hW'; rfl)
  | s :: rest, v₁, v₂, hW' =>
    have hSrc : stepSrc s = v₁ := by cases hW' with | cons _ hsrc _ _ => exact hsrc
    have hRest : ValidWalk arcs (stepDst s) v₂ rest := by
      cases hW' with | cons _ _ hdst hrest => exact hdst ▸ hrest
    let ih := walkTransportAux hL hN arcs T rest hRest
    match s, hSrc, ih with
    | (e, false), hSrc, ih =>
      ((stableEqIso hL N T hSrc.symm).trans (stableArcIso hL hN T e.arc.start e.arc.len).symm).trans ih
    | (e, true), hSrc, ih =>
      ((stableEqIso hL N T hSrc.symm).trans (stableArcIso hL hN T e.arc.start e.arc.len)).trans ih

private lemma walkTransportAux_nil {K : Type} [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {N : ℕ} (hN : ∀ i : Fin L, Fintype.card (Dom i) ≤ N)
    (arcs : List (WeightedArc L K)) (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e))
    {v : Fin L} (hW' : ValidWalk arcs v v [])
    (x : LinearMap.range ((cycleMonodromyK hL T v) ^ N)) :
    walkTransportAux hL hN arcs T [] hW' x = x := Subtype.ext rfl

private lemma walkTransportAux_cons_false {K : Type} [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {N : ℕ} (hN : ∀ i : Fin L, Fintype.card (Dom i) ≤ N)
    (arcs : List (WeightedArc L K)) (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e))
    {v₁ v₃ : Fin L} {e : WeightedArc L K} {rest : List (SignedStep L K)}
    (hs : (e, false).1 ∈ arcs) (hSrc : e.arc.arcEnd = v₁)
    (hrest : ValidWalk arcs e.arc.start v₃ rest)
    (x : LinearMap.range ((cycleMonodromyK hL T v₁) ^ N)) :
    walkTransportAux hL hN arcs T ((e, false) :: rest) (ValidWalk.cons hs hSrc rfl hrest) x =
      walkTransportAux hL hN arcs T rest hrest
        ((stableArcIso hL hN T e.arc.start e.arc.len).symm
          (stableEqIso hL N T hSrc.symm x)) := rfl

private lemma walkTransportAux_cons_true {K : Type} [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {N : ℕ} (hN : ∀ i : Fin L, Fintype.card (Dom i) ≤ N)
    (arcs : List (WeightedArc L K)) (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e))
    {v₁ v₃ : Fin L} {e : WeightedArc L K} {rest : List (SignedStep L K)}
    (hs : (e, true).1 ∈ arcs) (hSrc : e.arc.start = v₁)
    (hrest : ValidWalk arcs e.arc.arcEnd v₃ rest)
    (x : LinearMap.range ((cycleMonodromyK hL T v₁) ^ N)) :
    walkTransportAux hL hN arcs T ((e, true) :: rest) (ValidWalk.cons hs hSrc rfl hrest) x =
      walkTransportAux hL hN arcs T rest hrest
        (stableArcIso hL hN T e.arc.start e.arc.len
          (stableEqIso hL N T hSrc.symm x)) := rfl

set_option maxHeartbeats 400000 in
/-- **NECESSITY TEST 2 (`weightedCycle_unitWinding_traceRatio`):**
If `(T₀, T₁)` satisfies `arcs` on `C_L` (`L ≥ 2`), and `W` is a closed walk at `u` of winding `1`
(`walkHeight W = L`), then `evalFullTNK (cycleInc L) T₀ ∅ = (walkWeight W) * evalFullTNK (cycleInc L) T₁ ∅`! -/
theorem weightedCycle_unitWinding_traceRatio {K : Type} [Field K] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e))
    (arcs : List (WeightedArc L K))
    (hSat : SatisfiesWeightedArcs hL T₀ T₁ arcs)
    {u : Fin L} {W : List (SignedStep L K)}
    (hW : ValidWalk arcs u u W) (hWind1 : walkHeight W = (L : ℤ)) :
    evalFullTNK (cycleInc L) T₀ ∅ emptyLegAssign =
      (walkWeight W : K) * evalFullTNK (cycleInc L) T₁ ∅ emptyLegAssign := by
  let N : ℕ := ∑ i : Fin L, Fintype.card (Dom i)
  have hN : ∀ i : Fin L, Fintype.card (Dom i) ≤ N := fun i =>
    Finset.single_le_sum (f := fun j => Fintype.card (Dom j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  -- Helper: injectivity of `π₁ : S₀ u →ₗ[K] S₁ u` (projection onto world-1 stable space along world-1 nilspace)
  -- proved generically for any `(A, B, arcsAB)` satisfying `arcsAB` with a positive-winding closed walk!
  have hProjInj : ∀ (A B : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e))
      (arcsAB : List (WeightedArc L K)),
      SatisfiesWeightedArcs hL A B arcsAB →
      ∀ (Wpos : List (SignedStep L K)),
        ValidWalk arcsAB u u Wpos → 0 < walkHeight Wpos →
        let SA := fun i : Fin L => LinearMap.range ((cycleMonodromyK hL A i) ^ N)
        let SB := fun i : Fin L => LinearMap.range ((cycleMonodromyK hL B i) ^ N)
        let NB := fun i : Fin L => LinearMap.ker ((cycleMonodromyK hL B i) ^ N)
        let hFitB := fun i : Fin L => fitting_isComplK (N := N) (cycleMonodromyK hL B i)
          (by rw [Module.finrank_fintype_fun_eq_card]; exact hN i)
        let ψ := fun i : Fin L => ((SB i).projectionOnto (NB i) (hFitB i)).comp (SA i).subtype
        Function.Injective (ψ u) := by
    intro A B arcsAB hSatAB Wpos hWpos hPos SA SB NB hFitB ψ
    let arcIsoA (v : Fin L) (k : ℕ) : SA v ≃ₗ[K] SA (v + finNat L k) :=
      LinearEquiv.ofBijective
        (LinearMap.codRestrict (SA (v + finNat L k)) ((cycleArcMapK hL A v k).comp (SA v).subtype)
          (fun x => (cycleArcMapK_stable_bijective hL A hN v k).1 x.1 x.2))
        (cycleArcMapK_stable_bijective hL A hN v k).2
    -- Note `x ∈ ker (ψ v)` iff `x.1 ∈ NB v`!
    have hMemKer : ∀ (v : Fin L) (x : SA v), ψ v x = 0 ↔ x.1 ∈ NB v := by
      intro v x
      constructor
      · intro h0
        have hSum := isCompl_proj_addK (hFitB v) x.1
        have hVal0 : ((SB v).projectionOnto (NB v) (hFitB v) x.1).val = 0 := congrArg Subtype.val h0
        rw [hVal0, zero_add] at hSum
        rw [← hSum]; exact ((NB v).projectionOnto (SB v) (hFitB v).symm x.1).2
      · intro hNB
        exact Submodule.projectionOnto_apply_right (hFitB v) ⟨x.1, hNB⟩
    -- Forward-killing predicate: every `x ∈ NB v` is killed by `cycleArcMapK B v (L * N)`.
    have hKillExists : ∀ (v : Fin L) (x : SA v), ψ v x = 0 →
        ∃ m : ℕ, cycleArcMapK hL B v m x.1 = 0 := by
      intro v x hx
      have hNB : x.1 ∈ NB v := (hMemKer v x).mp hx
      refine ⟨L * N, ?_⟩
      -- Show `cycleArcMapK B v (L * m)` equals `(monodromyK B v) ^ m` up to `domLinEquivK`!
      have hPowArc : ∀ (m : ℕ),
          domLinEquivK (by
            have : finNat L (L * m) = 0 := by
              apply Fin.ext; dsimp [finNat]; rw [Nat.mul_mod_right]
            rw [this, add_zero] : v + finNat L (L * m) = v) (cycleArcMapK hL B v (L * m) x.1) =
          ((cycleMonodromyK hL B v) ^ m) x.1 := by
        intro m; induction m with
        | zero =>
          ext a
          rw [pow_zero, one_apply_eq_self, domLinEquivK_apply,
            cycleArcMapK_congr_len hL B v (Nat.mul_zero L) x.1, domLinEquivK_apply,
            cycleArcMapK_zero_apply]
          simp only [dom_cast_trans]
        | succ m ihm =>
          rw [end_pow_succ_applyK, ← ihm]
          have hMul : L * (m + 1) = L * m + L := by ring
          have hAdd := congrFun (congrArg DFunLike.coe (cycleArcMapK_add hL B v (L * m) L)) x.1
          ext a
          have hZ : v + finNat L (L * m) = v := by
            have : finNat L (L * m) = 0 := by apply Fin.ext; dsimp [finNat]; rw [Nat.mul_mod_right]
            rw [this, add_zero]
          have hEqA : ∀ (p q : Fin L) (hpq : p = q) (w : Dom p → K) (b : Dom (q + finNat L L)),
              cycleArcMapK hL B p L w (congrArg (· + finNat L L) hpq.symm ▸ b) =
                cycleArcMapK hL B q L (domLinEquivK hpq w) b := by
            intro p q hpq; subst hpq; intro w b; rfl
          have hZ1 : v + finNat L (L * m + L) = v := by
            rw [← hMul]
            have : finNat L (L * (m + 1)) = 0 := by apply Fin.ext; dsimp [finNat]; rw [Nat.mul_mod_right]
            rw [this, add_zero]
          have hA := congrFun hAdd (hZ1.symm ▸ a)
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, domLinEquivK_apply,
            cycleMonodromyK] at hA ⊢
          rw [← hEqA (v + finNat L (L * m)) v hZ]
          have hEqM : cycleArcMapK hL B v (L * m + L) x.1 =
              domLinEquivK (congrArg (fun t => v + finNat L t) hMul)
                (cycleArcMapK hL B v (L * (m + 1)) x.1) :=
            cycleArcMapK_congr_len hL B v hMul.symm x.1
          rw [hEqM] at hA
          simpa [domLinEquivK_apply, dom_cast_trans, dom_cast_self] using hA
      have h0 : ((cycleMonodromyK hL B v) ^ N) x.1 = 0 := hNB
      rw [← hPowArc N] at h0
      ext a
      have hZN : v + finNat L (L * N) = v := by
        have : finNat L (L * N) = 0 := by apply Fin.ext; dsimp [finNat]; rw [Nat.mul_mod_right]
        rw [this, add_zero]
      have ha := congrFun h0 (hZN ▸ a)
      simpa [domLinEquivK_apply, dom_cast_trans, dom_cast_self] using ha
    -- Along any walk `W'` from `v₁` to `v₂`, transporting `x ∈ ker (ψ v₁)` along `W'` via `arcIsoA`
    -- stays in `ker (ψ v₂)`, stays nonzero if `x ≠ 0`, and shifts the killing length by `-walkHeight W'`!
    have hWalkKill : ∀ {v₁ v₂ : Fin L} {W' : List (SignedStep L K)},
        ValidWalk arcsAB v₁ v₂ W' →
        ∀ (x : SA v₁), ψ v₁ x = 0 → x.1 ≠ 0 →
        ∃ (y : SA v₂), ψ v₂ y = 0 ∧ y.1 ≠ 0 ∧
          ∀ (m : ℕ), (cycleArcMapK hL B v₂ m y.1 = 0 ↔
            ∃ (k : ℕ), (k : ℤ) = (m : ℤ) + walkHeight W' ∧ cycleArcMapK hL B v₁ k x.1 = 0) := by
      intro v₁ v₂ W' hW'
      induction hW' with
      | nil v =>
        intro x hx hne
        refine ⟨x, hx, hne, fun m => ?_⟩
        simp only [walkHeight, add_zero, Int.ofNat_inj]
        exact ⟨fun h => ⟨m, rfl, h⟩, fun ⟨k, hk, h⟩ => hk ▸ h⟩
      | @cons v₁ v₂ v₃ s rest hsIn hSrc hDst hrest ih =>
        intro x hx hne
        -- Transport `x` across single step `s = (e, dir)` to `x' : SA v₂`!
        rcases s with ⟨e, dir⟩
        have hSatE := hSatAB e hsIn
        have hStepOne : ∃ (x' : SA v₂), ψ v₂ x' = 0 ∧ x'.1 ≠ 0 ∧
            ∀ (m : ℕ), (cycleArcMapK hL B v₂ m x'.1 = 0 ↔
              ∃ (k : ℕ), (k : ℤ) = (m : ℤ) + stepDelta (e, dir) ∧ cycleArcMapK hL B v₁ k x.1 = 0) := by
          cases dir
          · -- Backward step `e : v₂ → v₁` (`stepDelta = -e.arc.len`):
            simp only [stepSrc, stepDst, stepDelta, Bool.false_eq_true, ↓reduceIte] at hSrc hDst ⊢
            have hStepEnd : v₂ + finNat L e.arc.len = v₁ := by rw [← hDst]; exact hSrc
            let xS : SA (v₂ + finNat L e.arc.len) := ⟨domLinEquivK hStepEnd.symm x.1, by
              rcases x.2 with ⟨z, hz⟩
              refine ⟨domLinEquivK hStepEnd.symm z, ?_⟩
              ext a; simp only [domLinEquivK_apply]
              have hEq : ∀ (p q : Fin L) (hpq : p = q) (w : Dom p → K) (b : Dom q),
                  ((cycleMonodromyK hL A p) ^ N) w (hpq.symm ▸ b) =
                    ((cycleMonodromyK hL A q) ^ N) (domLinEquivK hpq w) b := by
                intro p q hpq; subst hpq; intro w b; rfl
              rw [← hEq _ _ hStepEnd.symm z a, hz]⟩
            let x' : SA v₂ := (arcIsoA v₂ e.arc.len).symm xS
            have hx'Map : domLinEquivK hStepEnd (cycleArcMapK hL A v₂ e.arc.len x'.1) = x.1 := by
              have hApp : cycleArcMapK hL A v₂ e.arc.len x'.1 = domLinEquivK hStepEnd.symm x.1 :=
                congrArg Subtype.val ((arcIsoA v₂ e.arc.len).apply_symm_apply xS)
              rw [hApp]; ext a; rw [domLinEquivK_apply, domLinEquivK_apply]
              exact congrArg x.1 (dom_cast_comp hStepEnd.symm hStepEnd rfl a)
            have hx'Ne : x'.1 ≠ 0 := by
              intro h0; apply hne; rw [← hx'Map, h0, map_zero, map_zero]
            have hx'B : domLinEquivK hStepEnd (cycleArcMapK hL B v₂ e.arc.len x'.1) =
                ((e.weight⁻¹ : Kˣ) : K) • x.1 := by
              rw [← hx'Map]
              have hEqStart : ∀ (p q : Fin L) (hpq : p = q) (T : ∀ i : Fin L, HNTensorK K Dom (cycleInc L i))
                  (w : Dom p → K) (b : Dom (q + finNat L e.arc.len)),
                  cycleArcMapK hL T p e.arc.len w (congrArg (· + finNat L e.arc.len) hpq.symm ▸ b) =
                    cycleArcMapK hL T q e.arc.len (domLinEquivK hpq w) b := by
                intro p q hpq; subst hpq; intro T w b; rfl
              have hRel : cycleArcMapK hL A v₂ e.arc.len x'.1 =
                  (e.weight : K) • cycleArcMapK hL B v₂ e.arc.len x'.1 := by
                ext b
                have hb := congrFun (congrFun (congrArg DFunLike.coe hSatE) (hDst ▸ x'.1))
                  (congrArg (· + finNat L e.arc.len) hDst.symm ▸ b)
                simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at hb ⊢
                rw [hEqStart e.arc.start v₂ hDst A, hEqStart e.arc.start v₂ hDst B] at hb
                have hDomX : domLinEquivK hDst (hDst ▸ x'.1) = x'.1 := domLinEquivK_cast_symm hDst x'.1
                rw [hDomX] at hb; exact hb
              rw [hRel, map_smul, smul_smul, Units.val_inv_eq_inv_val, inv_mul_cancel₀ e.weight.ne_zero, one_smul]
            -- First show `x' ∈ ker (ψ v₂)` (because `A_e^B(x') = w⁻¹ x ∈ NB v₁`, and `A_e^B` is injective on `SB`!):
            have hx'Ker : ψ v₂ x' = 0 := by
              rw [hMemKer]
              -- `cycleArcMapK B v₂ e.arc.len` maps `x'` into `NB` since `x ∈ NB v₁`, hence `ψ v₂ x' = 0`!
              have hMapNB : cycleArcMapK hL B v₂ e.arc.len x'.1 ∈ NB (v₂ + finNat L e.arc.len) := by
                have hxNB : x.1 ∈ NB v₁ := (hMemKer v₁ x).mp hx
                rw [LinearMap.mem_ker]
                have hEq : ∀ (p q : Fin L) (hpq : p = q) (w : Dom p → K) (b : Dom q),
                    ((cycleMonodromyK hL B p) ^ N) w (hpq.symm ▸ b) =
                      ((cycleMonodromyK hL B q) ^ N) (domLinEquivK hpq w) b := by
                  intro p q hpq; subst hpq; intro w b; rfl
                ext a
                have h1 := hEq (v₂ + finNat L e.arc.len) v₁ hStepEnd (cycleArcMapK hL B v₂ e.arc.len x'.1) (hStepEnd ▸ a)
                rw [hx'B, map_smul, hxNB, smul_zero] at h1
                simpa [dom_cast_trans, dom_cast_self] using h1
              -- Since `cycleArcMapK B v₂ e.arc.len` intertwines `(monodromyK B)^N`,
              -- `(monodromyK B v₂)^N x'` maps to `0` under `cycleArcMapK B v₂ e.arc.len`!
              -- Wait: `(monodromyK B v₂)^N x' ∈ SB v₂`, and `cycleArcMapK B` is INJECTIVE on `SB v₂`!
              have hSZero : cycleArcMapK hL B v₂ e.arc.len (((cycleMonodromyK hL B v₂) ^ N) x'.1) = 0 := by
                have hc := congrFun (congrArg DFunLike.coe (cycleArcMapK_pow_monodromy hL B v₂ e.arc.len N)) x'.1
                simpa using hc.trans hMapNB
              have hBijB := (cycleArcMapK_stable_bijective hL B hN v₂ e.arc.len).2.1
              have hInSB : ((cycleMonodromyK hL B v₂) ^ N) x'.1 ∈ SB v₂ := ⟨x'.1, rfl⟩
              have h0 := hBijB (a₁ := ⟨_, hInSB⟩) (a₂ := 0) (Subtype.ext (by simpa using hSZero))
              exact congrArg Subtype.val h0
            refine ⟨x', hx'Ker, hx'Ne, fun m => ?_⟩
            by_cases hlt : m < e.arc.len
            · -- If `m < e.arc.len`, then `cycleArcMapK B v₂ m x' ≠ 0` (since composing further to `e.arc.len` gives `w⁻¹ x ≠ 0`!),
              -- and no `k : ℕ` has `k = m - e.arc.len < 0`!
              constructor
              · intro hm0
                exfalso
                have hSub : e.arc.len = m + (e.arc.len - m) := by omega
                have hAdd := congrFun (congrArg DFunLike.coe (cycleArcMapK_add hL B v₂ m (e.arc.len - m))) x'.1
                simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hAdd
                rw [hm0, map_zero, map_zero] at hAdd
                have hZeroE : cycleArcMapK hL B v₂ e.arc.len x'.1 = 0 := by
                  rw [cycleArcMapK_congr_len hL B v₂ hSub x'.1, hAdd, map_zero]
                rw [hZeroE, map_zero] at hx'B
                have : x.1 = 0 := by
                  have h := congrArg (fun v => (e.weight : K) • v) hx'B.symm
                  simpa [smul_smul, Units.val_inv_eq_inv_val, mul_inv_cancel₀ e.weight.ne_zero] using h
                exact hne this
              · rintro ⟨k, hk, _⟩; omega
            · -- `m ≥ e.arc.len`: let `k := m - e.arc.len`!
              have hAdd : m = e.arc.len + (m - e.arc.len) := by omega
              have hStepAdd : ∀ (z : Dom (v₂ + finNat L m)),
                  cycleArcMapK hL B v₂ m x'.1 z =
                    ((e.weight⁻¹ : Kˣ) : K) * cycleArcMapK hL B v₁ (m - e.arc.len) x.1
                      ((by rw [← hStepEnd, add_assoc, ← finNat_add, ← hAdd] : v₁ + finNat L (m - e.arc.len) = v₂ + finNat L m).symm ▸ z) := by
                intro z
                have hA := congrFun (congrArg DFunLike.coe (cycleArcMapK_add hL B v₂ e.arc.len (m - e.arc.len))) x'.1
                have hEqM : cycleArcMapK hL B v₂ (e.arc.len + (m - e.arc.len)) x'.1 =
                    domLinEquivK (congrArg (fun t => v₂ + finNat L t) hAdd)
                      (cycleArcMapK hL B v₂ m x'.1) :=
                  cycleArcMapK_congr_len hL B v₂ hAdd.symm x'.1
                have hEqA : ∀ (p q : Fin L) (hpq : p = q) (w : Dom p → K) (b : Dom (q + finNat L (m - e.arc.len))),
                    cycleArcMapK hL B p (m - e.arc.len) w (congrArg (· + finNat L (m - e.arc.len)) hpq.symm ▸ b) =
                      cycleArcMapK hL B q (m - e.arc.len) (domLinEquivK hpq w) b := by
                  intro p q hpq; subst hpq; intro w b; rfl
                have hz := congrFun hA (congrArg (fun t => v₂ + finNat L t) hAdd ▸ z)
                rw [hEqM] at hz
                simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, domLinEquivK_apply] at hz
                have hZCast : (by rw [finNat_add, add_assoc] : v₂ + finNat L e.arc.len + finNat L (m - e.arc.len) = v₂ + finNat L (e.arc.len + (m - e.arc.len))).symm ▸
                    (congrArg (fun t => v₂ + finNat L t) hAdd ▸ z) =
                    congrArg (· + finNat L (m - e.arc.len)) hStepEnd.symm ▸
                      ((by rw [← hStepEnd, add_assoc, ← finNat_add, ← hAdd] : v₁ + finNat L (m - e.arc.len) = v₂ + finNat L m).symm ▸ z) := by
                  simp only [dom_cast_trans]
                rw [hZCast, hEqA (v₂ + finNat L e.arc.len) v₁ hStepEnd, hx'B, map_smul, Pi.smul_apply, smul_eq_mul] at hz
                have hZL : (congrArg (fun t => v₂ + finNat L t) hAdd).symm ▸ (congrArg (fun t => v₂ + finNat L t) hAdd ▸ z) = z :=
                  dom_cast_comp _ _ rfl z
                rw [hZL] at hz; exact hz
              constructor
              · intro hm0
                refine ⟨m - e.arc.len, by omega, ?_⟩
                ext b
                have hz := hStepAdd ((by rw [← hStepEnd, add_assoc, ← finNat_add, ← hAdd] : v₁ + finNat L (m - e.arc.len) = v₂ + finNat L m).symm ▸ b)
                rw [hm0] at hz
                have h0 : ((e.weight⁻¹ : Kˣ) : K) * cycleArcMapK hL B v₁ (m - e.arc.len) x.1 b = 0 := by
                  simpa [dom_cast_trans, dom_cast_self] using hz.symm
                exact (mul_eq_zero.mp h0).resolve_left (e.weight⁻¹).ne_zero
              · rintro ⟨k, hk, hk0⟩
                have hkEq : k = m - e.arc.len := by omega
                subst hkEq
                ext z; rw [hStepAdd z, hk0]; simp
          · -- Forward step `e : v₁ → v₂` (`stepDelta = +e.arc.len`):
            simp only [stepSrc, stepDst, stepDelta, ↓reduceIte] at hSrc hDst ⊢
            have hStepEnd : v₁ + finNat L e.arc.len = v₂ := by rw [← hSrc]; exact hDst
            let x' : SA v₂ := ⟨domLinEquivK hStepEnd (cycleArcMapK hL A v₁ e.arc.len x.1), by
              have hMem := (cycleArcMapK_stable_bijective hL A hN v₁ e.arc.len).1 x.1 x.2
              rcases hMem with ⟨y, hy⟩
              refine ⟨domLinEquivK hStepEnd y, ?_⟩
              ext a; simp only [domLinEquivK_apply]
              have hEq : ∀ (p q : Fin L) (hpq : p = q) (w : Dom p → K) (b : Dom q),
                  ((cycleMonodromyK hL A p) ^ N) w (hpq.symm ▸ b) =
                    ((cycleMonodromyK hL A q) ^ N) (domLinEquivK hpq w) b := by
                intro p q hpq; subst hpq; intro w b; rfl
              rw [← hEq _ _ hStepEnd y a, hy]⟩
            have hx'Ne : x'.1 ≠ 0 := by
              intro h0; apply hne
              have hEq0 : arcIsoA v₁ e.arc.len x = 0 := by
                apply Subtype.ext
                change cycleArcMapK hL A v₁ e.arc.len x.1 = 0
                exact (domLinEquivK hStepEnd).injective (h0.trans (map_zero _).symm)
              exact congrArg Subtype.val ((arcIsoA v₁ e.arc.len).injective (hEq0.trans (map_zero _).symm))
            have hx'B : x'.1 = (e.weight : K) • domLinEquivK hStepEnd (cycleArcMapK hL B v₁ e.arc.len x.1) := by
              have hEqStart : ∀ (p q : Fin L) (hpq : p = q) (T : ∀ i : Fin L, HNTensorK K Dom (cycleInc L i))
                  (w : Dom p → K) (b : Dom (q + finNat L e.arc.len)),
                  cycleArcMapK hL T p e.arc.len w (congrArg (· + finNat L e.arc.len) hpq.symm ▸ b) =
                    cycleArcMapK hL T q e.arc.len (domLinEquivK hpq w) b := by
                intro p q hpq; subst hpq; intro T w b; rfl
              have hRel : cycleArcMapK hL A v₁ e.arc.len x.1 =
                  (e.weight : K) • cycleArcMapK hL B v₁ e.arc.len x.1 := by
                ext b
                have hb := congrFun (congrFun (congrArg DFunLike.coe hSatE) (hSrc ▸ x.1))
                  (congrArg (· + finNat L e.arc.len) hSrc.symm ▸ b)
                simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at hb ⊢
                rw [hEqStart e.arc.start v₁ hSrc A, hEqStart e.arc.start v₁ hSrc B] at hb
                have hDomX : domLinEquivK hSrc (hSrc ▸ x.1) = x.1 := domLinEquivK_cast_symm hSrc x.1
                rw [hDomX] at hb; exact hb
              change domLinEquivK hStepEnd (cycleArcMapK hL A v₁ e.arc.len x.1) = _
              rw [hRel, map_smul]
            have hx'Ker : ψ v₂ x' = 0 := by
              rw [hMemKer]
              have hxNB : x.1 ∈ NB v₁ := (hMemKer v₁ x).mp hx
              rw [hx'B]
              apply Submodule.smul_mem
              rw [LinearMap.mem_ker]
              have hEq : ∀ (p q : Fin L) (hpq : p = q) (w : Dom p → K) (b : Dom q),
                  ((cycleMonodromyK hL B p) ^ N) w (hpq.symm ▸ b) =
                    ((cycleMonodromyK hL B q) ^ N) (domLinEquivK hpq w) b := by
                intro p q hpq; subst hpq; intro w b; rfl
              ext a
              rw [← hEq (v₁ + finNat L e.arc.len) v₂ hStepEnd]
              have hc := congrFun (congrArg DFunLike.coe (cycleArcMapK_pow_monodromy hL B v₁ e.arc.len N)) x.1
              have h0 : ((cycleMonodromyK hL B (v₁ + finNat L e.arc.len)) ^ N)
                  (cycleArcMapK hL B v₁ e.arc.len x.1) = 0 := by
                simp only [LinearMap.comp_apply] at hc
                rw [LinearMap.mem_ker.mp hxNB, map_zero] at hc; exact hc.symm
              rw [h0]; rfl
            refine ⟨x', hx'Ker, hx'Ne, fun m => ?_⟩
            have hStepAdd : ∀ (z : Dom (v₂ + finNat L m)),
                cycleArcMapK hL B v₂ m x'.1 z =
                  (e.weight : K) * cycleArcMapK hL B v₁ (e.arc.len + m) x.1
                    ((by rw [finNat_add, ← add_assoc, hStepEnd] : v₁ + finNat L (e.arc.len + m) = v₂ + finNat L m).symm ▸ z) := by
              intro z
              rw [hx'B, map_smul, Pi.smul_apply, smul_eq_mul]
              congr 1
              have hA := congrFun (congrArg DFunLike.coe (cycleArcMapK_add hL B v₁ e.arc.len m)) x.1
              have hEqA : ∀ (p q : Fin L) (hpq : p = q) (w : Dom p → K) (b : Dom (q + finNat L m)),
                  cycleArcMapK hL B p m w (congrArg (· + finNat L m) hpq.symm ▸ b) =
                    cycleArcMapK hL B q m (domLinEquivK hpq w) b := by
                intro p q hpq; subst hpq; intro w b; rfl
              have hz := congrFun hA ((by rw [finNat_add, ← add_assoc, hStepEnd] : v₁ + finNat L (e.arc.len + m) = v₂ + finNat L m).symm ▸ z)
              simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, domLinEquivK_apply] at hz
              rw [← hEqA (v₁ + finNat L e.arc.len) v₂ hStepEnd]
              convert hz.symm using 2
              simp only [dom_cast_trans]
            constructor
            · intro hm0
              refine ⟨e.arc.len + m, by omega, ?_⟩
              ext b
              have hz := hStepAdd ((by rw [finNat_add, ← add_assoc, hStepEnd] : v₁ + finNat L (e.arc.len + m) = v₂ + finNat L m) ▸ b)
              rw [hm0] at hz
              have h0 : (e.weight : K) * cycleArcMapK hL B v₁ (e.arc.len + m) x.1 b = 0 := by
                simpa [dom_cast_trans, dom_cast_self] using hz.symm
              exact (mul_eq_zero.mp h0).resolve_left e.weight.ne_zero
            · rintro ⟨k, hk, hk0⟩
              have hkEq : k = e.arc.len + m := by omega
              subst hkEq
              ext z; rw [hStepAdd z, hk0]; simp
        rcases hStepOne with ⟨x', hx'Ker, hx'Ne, hx'Kill⟩
        rcases ih x' hx'Ker hx'Ne with ⟨y, hyKer, hyNe, hyKill⟩
        refine ⟨y, hyKer, hyNe, fun m => ?_⟩
        rw [hyKill m]
        constructor
        · rintro ⟨k', hk', hk'0⟩
          rcases (hx'Kill k').mp hk'0 with ⟨k, hk, hk0⟩
          exact ⟨k, by simp only [walkHeight]; linarith, hk0⟩
        · rintro ⟨k, hk, hk0⟩
          by_cases hk'Pos : 0 ≤ (m : ℤ) + walkHeight rest
          · let k' : ℕ := ((m : ℤ) + walkHeight rest).toNat
            have hk'Eq : (k' : ℤ) = (m : ℤ) + walkHeight rest := by dsimp [k']; omega
            refine ⟨k', hk'Eq, (hx'Kill k').mpr ⟨k, ?_, hk0⟩⟩
            simp only [walkHeight] at hk; linarith
          · exfalso
            -- If `m + walkHeight rest < 0`, pick a big enough `m'`? Wait: actually `k' < 0` can't happen
            -- when `hk0` holds? Wait: if `k = 0`, `m + walkHeight rest` COULD be `< 0` while `m + walkHeight (s :: rest) = k ≥ 0`!
            -- WAIT: In that case `stepDelta s > 0` (`dir = true`), so `k < stepDelta s`, which means
            -- `cycleArcMapK B v₁ k x = 0` for `k < e.arc.len`, contradicting `cycleArcMapK B v₁ e.arc.len x = w⁻¹ x' ≠ 0`!
            have hKlt : (k : ℤ) < stepDelta (e, dir) := by simp only [walkHeight] at hk; linarith
            cases dir
            · simp only [stepDelta, Bool.false_eq_true, ↓reduceIte] at hKlt; omega
            · simp only [stepDelta, ↓reduceIte] at hKlt
              have hkLtLen : k < e.arc.len := by omega
              have hAdd : e.arc.len = k + (e.arc.len - k) := by omega
              have hA := congrFun (congrArg DFunLike.coe (cycleArcMapK_add hL B v₁ k (e.arc.len - k))) x.1
              simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hA
              rw [hk0, map_zero, map_zero] at hA
              have hZeroE : cycleArcMapK hL B v₁ e.arc.len x.1 = 0 := by
                rw [cycleArcMapK_congr_len hL B v₁ hAdd x.1, hA, map_zero]
              -- Then `cycleArcMapK B v₂ 0 x' = x' = 0` by `hx'Kill 0`!
              have hx'0 : cycleArcMapK hL B v₂ 0 x'.1 = 0 :=
                (hx'Kill 0).mpr ⟨e.arc.len, by simp [stepDelta], hZeroE⟩
              apply hx'Ne; ext a
              have h0 := congrFun hx'0 ((by rw [finNat_zero, add_zero] : v₂ + finNat L 0 = v₂).symm ▸ a)
              rw [cycleArcMapK_zero_apply] at h0
              exact (congrArg x'.1 (dom_cast_comp _ _ rfl a)).symm.trans h0
    -- Now prove `Function.Injective (ψ u)` by contradiction using the minimal killing length!
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hne
    have hxNe : x.1 ≠ 0 := fun h0 => hne (Subtype.ext h0)
    -- Strong induction on killing length `m` of `x`!
    have hNoKill : ∀ (m : ℕ) (y : SA u), ψ u y = 0 → y.1 ≠ 0 → cycleArcMapK hL B u m y.1 ≠ 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ihm =>
        intro y hy hyNe hKillM
        -- Walk backwards along `Wpos`? No, walk FORWARD along `Wpos`!
        -- `hWalkKill hWpos y hy hyNe` gives `y'` with `cycleArcMapK B u m' y' = 0` where `m' + walkHeight Wpos = m`!
        rcases hWalkKill hWpos y hy hyNe with ⟨y', hy', hy'Ne, hy'Kill⟩
        have hMge : (walkHeight Wpos) ≤ (m : ℤ) := by
          -- If `m < walkHeight Wpos`, iterate `Wpos`? No, wait: `m` can't be `< walkHeight Wpos`?!
          -- Check! If `m < walkHeight Wpos`, does `y'` get killed at `m' = 0`?
          -- Wait: for `m' = 0`, `cycleArcMapK B u 0 y' = 0 ↔ cycleArcMapK B u (walkHeight Wpos) y = 0`!
          -- Since `cycleArcMapK B u m y = 0` and `m ≤ walkHeight Wpos`, `cycleArcMapK B u (walkHeight Wpos) y = 0` TOO!
          -- So `cycleArcMapK B u 0 y' = 0`, contradicting `y' ≠ 0`!!
          by_contra hlt; push Not at hlt
          let kW : ℕ := (walkHeight Wpos).toNat
          have hkW : (kW : ℤ) = walkHeight Wpos := by dsimp [kW]; omega
          have hMk : m ≤ kW := by omega
          have hAdd : kW = m + (kW - m) := by omega
          have hA := congrFun (congrArg DFunLike.coe (cycleArcMapK_add hL B u m (kW - m))) y.1
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hA
          rw [hKillM, map_zero, map_zero] at hA
          have hKillW : cycleArcMapK hL B u kW y.1 = 0 := by
            rw [cycleArcMapK_congr_len hL B u hAdd y.1, hA, map_zero]
          have hy'0 : cycleArcMapK hL B u 0 y'.1 = 0 := (hy'Kill 0).mpr ⟨kW, by simp [hkW], hKillW⟩
          apply hy'Ne; ext a
          have h0 := congrFun hy'0 ((by rw [finNat_zero, add_zero] : u + finNat L 0 = u).symm ▸ a)
          rw [cycleArcMapK_zero_apply] at h0
          exact (congrArg y'.1 (dom_cast_comp _ _ rfl a)).symm.trans h0
        let m' : ℕ := ((m : ℤ) - walkHeight Wpos).toNat
        have hm'Lt : m' < m := by dsimp [m']; omega
        have hm'Eq : (m : ℤ) = (m' : ℤ) + walkHeight Wpos := by dsimp [m']; omega
        have hKillM' : cycleArcMapK hL B u m' y'.1 = 0 := (hy'Kill m').mpr ⟨m, hm'Eq, hKillM⟩
        exact ihm m' hm'Lt y' hy' hy'Ne hKillM'
    rcases hKillExists u x hx with ⟨m, hm⟩
    exact hNoKill m x hx hxNe hm
  -- Apply `hProjInj` in BOTH directions (`T₀ → T₁` with `W`, and `T₁ → T₀` with inverse weights and `W`)!
  let S0 := fun i : Fin L => LinearMap.range ((cycleMonodromyK hL T₀ i) ^ N)
  let S1 := fun i : Fin L => LinearMap.range ((cycleMonodromyK hL T₁ i) ^ N)
  let N0 := fun i : Fin L => LinearMap.ker ((cycleMonodromyK hL T₀ i) ^ N)
  let N1 := fun i : Fin L => LinearMap.ker ((cycleMonodromyK hL T₁ i) ^ N)
  let hFit0 := fun i : Fin L => fitting_isComplK (N := N) (cycleMonodromyK hL T₀ i)
    (by rw [Module.finrank_fintype_fun_eq_card]; exact hN i)
  let hFit1 := fun i : Fin L => fitting_isComplK (N := N) (cycleMonodromyK hL T₁ i)
    (by rw [Module.finrank_fintype_fun_eq_card]; exact hN i)
  let ψ01 : ∀ i : Fin L, S0 i →ₗ[K] S1 i := fun i =>
    ((S1 i).projectionOnto (N1 i) (hFit1 i)).comp (S0 i).subtype
  have hInj01 : Function.Injective (ψ01 u) :=
    hProjInj T₀ T₁ arcs hSat W hW (by rw [hWind1]; positivity)
  let arcsRev : List (WeightedArc L K) := arcs.map (fun e => ⟨e.arc, e.weight⁻¹⟩)
  have hSatRev : SatisfiesWeightedArcs hL T₁ T₀ arcsRev := by
    intro e' he'
    rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
    have h := hSat e he
    rw [h, smul_smul, Units.val_inv_eq_inv_val, inv_mul_cancel₀ e.weight.ne_zero, one_smul]
  let Wrev : List (SignedStep L K) := W.map (fun s => (⟨s.1.arc, s.1.weight⁻¹⟩, s.2))
  have hWrevValid : ValidWalk arcsRev u u Wrev := by
    have hMap : ∀ {v₁ v₂ : Fin L} {W' : List (SignedStep L K)},
        ValidWalk arcs v₁ v₂ W' →
        ValidWalk arcsRev v₁ v₂ (W'.map (fun s => (⟨s.1.arc, s.1.weight⁻¹⟩, s.2))) := by
      intro v₁ v₂ W' hW'
      induction hW' with
      | nil v => exact ValidWalk.nil v
      | cons hs hsrc hdst _ ih =>
        exact ValidWalk.cons (List.mem_map.mpr ⟨_, hs, rfl⟩)
          (by rcases ‹SignedStep L K› with ⟨e, b⟩; cases b <;> exact hsrc)
          (by rcases ‹SignedStep L K› with ⟨e, b⟩; cases b <;> exact hdst) ih
    exact hMap hW
  have hWrevHeight : walkHeight Wrev = (L : ℤ) := by
    have hEq : ∀ W' : List (SignedStep L K),
        walkHeight (W'.map (fun s => (⟨s.1.arc, s.1.weight⁻¹⟩, s.2))) = walkHeight W' := by
      intro W'; induction W' with
      | nil => rfl
      | cons s rest ih =>
        rcases s with ⟨e, b⟩; cases b <;> simp [walkHeight, stepDelta, ih]
    rw [hEq, hWind1]
  have hInj10 : Function.Injective (((S0 u).projectionOnto (N0 u) (hFit0 u)).comp (S1 u).subtype) :=
    hProjInj T₁ T₀ arcsRev hSatRev Wrev hWrevValid (by rw [hWrevHeight]; positivity)
  have hRkEq : Module.finrank K (S0 u) = Module.finrank K (S1 u) :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hInj01)
      (LinearMap.finrank_le_finrank_of_injective hInj10)
  let eIso : S0 u ≃ₗ[K] S1 u := LinearEquiv.ofBijective (ψ01 u)
    ⟨hInj01, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hRkEq).mp hInj01⟩
  -- Now show `eIso` intertwines `M₀|_{S0 u}` and `(walkWeight W) • M₁|_{S1 u}`!
  -- Define stable-space transport along any walk `W'` via `arcIso` in BOTH worlds `T₀` and `T₁`,
  -- and observe that `ψ01` intertwines every step by `stepWeight s`!
  let arcIso0 (v : Fin L) (k : ℕ) : S0 v ≃ₗ[K] S0 (v + finNat L k) :=
    stableArcIso hL hN T₀ v k
  let arcIso1 (v : Fin L) (k : ℕ) : S1 v ≃ₗ[K] S1 (v + finNat L k) :=
    stableArcIso hL hN T₁ v k
  -- Helper: `ψ01` commutes with every forward arc `e ∈ arcs` up to `e.weight`!
  have hPsiArc : ∀ (e : WeightedArc L K), e ∈ arcs →
      ∀ (x : S0 e.arc.start),
        ψ01 e.arc.arcEnd (arcIso0 e.arc.start e.arc.len x) =
          (e.weight : K) • arcIso1 e.arc.start e.arc.len (ψ01 e.arc.start x) := by
    intro e he x
    have hDecomp := isCompl_proj_addK (hFit1 e.arc.start) x.1
    have hAppB : cycleArcMapK hL T₁ e.arc.start e.arc.len x.1 =
        (arcIso1 e.arc.start e.arc.len (ψ01 e.arc.start x)).1 +
        cycleArcMapK hL T₁ e.arc.start e.arc.len
          (((N1 e.arc.start).projectionOnto (S1 e.arc.start) (hFit1 e.arc.start).symm) x.1).1 := by
      conv_lhs => rw [← hDecomp]
      rw [map_add]; rfl
    have hNilMap : cycleArcMapK hL T₁ e.arc.start e.arc.len
        (((N1 e.arc.start).projectionOnto (S1 e.arc.start) (hFit1 e.arc.start).symm) x.1).1 ∈
        N1 e.arc.arcEnd := by
      rw [LinearMap.mem_ker]
      have hc := congrFun (congrArg DFunLike.coe
        (cycleArcMapK_pow_monodromy hL T₁ e.arc.start e.arc.len N))
        (((N1 e.arc.start).projectionOnto (S1 e.arc.start) (hFit1 e.arc.start).symm) x.1).1
      simp only [LinearMap.comp_apply] at hc
      have h0 : ((cycleMonodromyK hL T₁ e.arc.start) ^ N)
          (((N1 e.arc.start).projectionOnto (S1 e.arc.start) (hFit1 e.arc.start).symm) x.1).1 = 0 :=
        (((N1 e.arc.start).projectionOnto (S1 e.arc.start) (hFit1 e.arc.start).symm) x.1).2
      rw [h0, map_zero] at hc; exact hc.symm
    have hSatE := congrFun (congrArg DFunLike.coe (hSat e he)) x.1
    change (S1 e.arc.arcEnd).projectionOnto (N1 e.arc.arcEnd) (hFit1 e.arc.arcEnd)
        (cycleArcMapK hL T₀ e.arc.start e.arc.len x.1) = _
    rw [hSatE, LinearMap.smul_apply, map_smul, hAppB, map_add,
        Submodule.projectionOnto_apply_left (hFit1 e.arc.arcEnd) (arcIso1 e.arc.start e.arc.len (ψ01 e.arc.start x)),
        Submodule.projectionOnto_apply_right (hFit1 e.arc.arcEnd) ⟨_, hNilMap⟩, add_zero]
  -- Stable-space transport along any valid walk `W'`:
  let walkTransport (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e))
      {v₁ v₂ : Fin L} {W' : List (SignedStep L K)} (hW' : ValidWalk arcs v₁ v₂ W') :
      LinearMap.range ((cycleMonodromyK hL T v₁) ^ N) ≃ₗ[K]
        LinearMap.range ((cycleMonodromyK hL T v₂) ^ N) :=
    walkTransportAux hL hN arcs T W' hW'
  -- Helper 1: `ψ01` intertwines `walkTransport T₀ hW'` and `walkTransport T₁ hW'` by `walkWeight W'`!
  have hPsiWalk : ∀ {v₁ v₂ : Fin L} {W' : List (SignedStep L K)} (hW' : ValidWalk arcs v₁ v₂ W')
      (x : S0 v₁),
      ψ01 v₂ (walkTransport T₀ hW' x) = (walkWeight W' : K) • walkTransport T₁ hW' (ψ01 v₁ x) := by
    intro v₁ v₂ W' hW'
    induction hW' with
    | nil v =>
      intro x
      dsimp only [walkTransport]
      rw [walkTransportAux_nil, walkTransportAux_nil, walkWeight, Units.val_one, one_smul]
    | @cons v₁ v₂ v₃ s rest hsIn hSrc hDst hrest ih =>
      subst hDst
      intro x
      rcases s with ⟨e, dir⟩
      have hEqPsi : ∀ {p q : Fin L} (hpq : p = q) (z : S0 p),
          ψ01 q (stableEqIso hL N T₀ hpq z) = stableEqIso hL N T₁ hpq (ψ01 p z) := by
        intro p q hpq; subst hpq; intro z; rfl
      cases dir
      · dsimp only [walkTransport] at ih ⊢
        have hSrc' : e.arc.arcEnd = v₁ := hSrc
        rw [walkTransportAux_cons_false hL hN arcs T₀ hsIn hSrc' hrest x,
            walkTransportAux_cons_false hL hN arcs T₁ hsIn hSrc' hrest (ψ01 v₁ x)]
        refine (ih ((stableArcIso hL hN T₀ e.arc.start e.arc.len).symm (stableEqIso hL N T₀ hSrc'.symm x))).trans ?_
        rw [walkWeight, stepWeight]
        simp only [Bool.false_eq_true, ↓reduceIte, Units.val_mul]
        rw [mul_comm, ← smul_smul]
        congr 1
        rw [← map_smul]
        congr 1
        have hBack : ∀ y : S0 e.arc.arcEnd,
            ψ01 e.arc.start ((stableArcIso hL hN T₀ e.arc.start e.arc.len).symm y) =
              ((e.weight⁻¹ : Kˣ) : K) • (stableArcIso hL hN T₁ e.arc.start e.arc.len).symm (ψ01 e.arc.arcEnd y) := by
          intro y
          apply (stableArcIso hL hN T₁ e.arc.start e.arc.len).injective
          rw [map_smul, LinearEquiv.apply_symm_apply]
          have hFwd := hPsiArc e hsIn ((stableArcIso hL hN T₀ e.arc.start e.arc.len).symm y)
          change ψ01 e.arc.arcEnd (stableArcIso hL hN T₀ e.arc.start e.arc.len
            ((stableArcIso hL hN T₀ e.arc.start e.arc.len).symm y)) = _ at hFwd
          rw [LinearEquiv.apply_symm_apply] at hFwd
          have hMul := congrArg (fun z => ((e.weight⁻¹ : Kˣ) : K) • z) hFwd
          simpa [arcIso1, smul_smul, Units.val_inv_eq_inv_val, inv_mul_cancel₀ e.weight.ne_zero] using hMul.symm
        have hB := hBack (stableEqIso hL N T₀ hSrc'.symm x)
        rw [hEqPsi hSrc'.symm x] at hB
        exact hB
      · dsimp only [walkTransport] at ih ⊢
        have hSrc' : e.arc.start = v₁ := hSrc
        rw [walkTransportAux_cons_true hL hN arcs T₀ hsIn hSrc' hrest x,
            walkTransportAux_cons_true hL hN arcs T₁ hsIn hSrc' hrest (ψ01 v₁ x)]
        refine (ih ((stableArcIso hL hN T₀ e.arc.start e.arc.len) (stableEqIso hL N T₀ hSrc'.symm x))).trans ?_
        rw [walkWeight, stepWeight]
        simp only [↓reduceIte, Units.val_mul]
        rw [mul_comm, ← smul_smul]
        congr 1
        rw [← map_smul]
        congr 1
        have hF := hPsiArc e hsIn (stableEqIso hL N T₀ hSrc'.symm x)
        rw [hEqPsi hSrc'.symm x] at hF
        exact hF
  -- Helper 2: In ANY single model `T`, along ANY closed walk `W` of height `L`,
  -- `(walkTransport T hW x).1 = cycleMonodromyK T u x.1`!
  have hTransportMono : ∀ (T : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e))
      (x : LinearMap.range ((cycleMonodromyK hL T u) ^ N)),
      (walkTransport T hW x).1 = cycleMonodromyK hL T u x.1 := by
    intro T x
    let ST := fun i : Fin L => LinearMap.range ((cycleMonodromyK hL T i) ^ N)
    let isoT : ∀ (v : Fin L) (k : ℕ), ST v ≃ₗ[K] ST (v + finNat L k) := fun v k =>
      stableArcIso hL hN T v k
    have hCover : ∀ {v₁ v₂ : Fin L} {W' : List (SignedStep L K)} (hW' : ValidWalk arcs v₁ v₂ W')
        (v₀ : Fin L) (d₁ d₂ : ℕ) (hdLarge : W'.length * L ≤ d₁)
        (hd : (d₂ : ℤ) = (d₁ : ℤ) + walkHeight W')
        (h1 : v₀ + finNat L d₁ = v₁) (h2 : v₀ + finNat L d₂ = v₂)
        (z : ST v₀),
        (walkTransport T hW' ⟨domLinEquivK h1 (cycleArcMapK hL T v₀ d₁ z.1), by
          rcases (cycleArcMapK_stable_bijective hL T hN v₀ d₁).1 z.1 z.2 with ⟨w, hw⟩
          refine ⟨domLinEquivK h1 w, ?_⟩; ext a; simp only [domLinEquivK_apply]
          have hEq : ∀ (p q : Fin L) (hpq : p = q) (u0 : Dom p → K) (b : Dom q),
              ((cycleMonodromyK hL T p) ^ N) u0 (hpq.symm ▸ b) =
                ((cycleMonodromyK hL T q) ^ N) (domLinEquivK hpq u0) b := by
            intro p q hpq; subst hpq; intro u0 b; rfl
          rw [← hEq _ _ h1 w a, hw]⟩).1 =
        domLinEquivK h2 (cycleArcMapK hL T v₀ d₂ z.1) := by
      intro v₁ v₂ W' hW'
      induction hW' with
      | nil v =>
        intro v₀ d₁ d₂ _ hd h1 h2 z
        have hdEq : d₂ = d₁ := by simp [walkHeight] at hd; omega
        subst hdEq
        dsimp only [walkTransport]
        rw [walkTransportAux_nil]
      | @cons v₁ v₂ v₃ s rest hsIn hSrc hDst hrest ih =>
        subst hDst
        intro v₀ d₁ d₂ hdLarge hd h1 h2 z
        rcases s with ⟨e, dir⟩
        have heLt : e.arc.len < L := e.arc.hlen_lt
        have hLenCons : (rest.length + 1) * L ≤ d₁ := by simpa [List.length_cons] using hdLarge
        have hMidNonneg : 0 ≤ (d₁ : ℤ) + stepDelta (e, dir) := by
          cases dir <;> simp only [stepDelta, ↓reduceIte, Bool.false_eq_true] <;> nlinarith
        let dMid : ℕ := ((d₁ : ℤ) + stepDelta (e, dir)).toNat
        have hdMidEq : (dMid : ℤ) = (d₁ : ℤ) + stepDelta (e, dir) := by dsimp [dMid]; omega
        have hdMidLarge : rest.length * L ≤ dMid := by
          cases dir <;> simp only [stepDelta, ↓reduceIte, Bool.false_eq_true] at hdMidEq <;> nlinarith
        have hMidV : v₀ + finNat L dMid = stepDst (e, dir) := by
          cases dir
          · simp only [stepSrc, stepDst, stepDelta, Bool.false_eq_true, ↓reduceIte] at hSrc hdMidEq ⊢
            have hSum : dMid + e.arc.len = d₁ := by omega
            have hEq : v₀ + finNat L dMid + finNat L e.arc.len = e.arc.start + finNat L e.arc.len := by
              rw [add_assoc, ← finNat_add, hSum, h1, ← hSrc, OpenArc.arcEnd]
            exact add_right_cancel hEq
          · simp only [stepSrc, stepDst, stepDelta, ↓reduceIte] at hSrc hdMidEq ⊢
            have hSum : dMid = d₁ + e.arc.len := by omega
            rw [hSum, finNat_add, ← add_assoc, h1, ← hSrc, OpenArc.arcEnd]
        have hStepEq :
            (let xIn : ST v₁ := ⟨domLinEquivK h1 (cycleArcMapK hL T v₀ d₁ z.1), by
              rcases (cycleArcMapK_stable_bijective hL T hN v₀ d₁).1 z.1 z.2 with ⟨w, hw⟩
              refine ⟨domLinEquivK h1 w, ?_⟩; ext a; simp only [domLinEquivK_apply]
              have hEq : ∀ (p q : Fin L) (hpq : p = q) (u0 : Dom p → K) (b : Dom q),
                  ((cycleMonodromyK hL T p) ^ N) u0 (hpq.symm ▸ b) =
                    ((cycleMonodromyK hL T q) ^ N) (domLinEquivK hpq u0) b := by
                intro p q hpq; subst hpq; intro u0 b; rfl
              rw [← hEq _ _ h1 w a, hw]⟩
            let xMid : ST (stepDst (e, dir)) := ⟨domLinEquivK hMidV (cycleArcMapK hL T v₀ dMid z.1), by
              rcases (cycleArcMapK_stable_bijective hL T hN v₀ dMid).1 z.1 z.2 with ⟨w, hw⟩
              refine ⟨domLinEquivK hMidV w, ?_⟩; ext a; simp only [domLinEquivK_apply]
              have hEq : ∀ (p q : Fin L) (hpq : p = q) (u0 : Dom p → K) (b : Dom q),
                  ((cycleMonodromyK hL T p) ^ N) u0 (hpq.symm ▸ b) =
                    ((cycleMonodromyK hL T q) ^ N) (domLinEquivK hpq u0) b := by
                intro p q hpq; subst hpq; intro u0 b; rfl
              rw [← hEq _ _ hMidV w a, hw]⟩
            walkTransport T (ValidWalk.cons hsIn hSrc rfl hrest) xIn =
              walkTransport T hrest xMid) := by
          intro xIn xMid
          cases dir
          · simp only [stepSrc, stepDelta, Bool.false_eq_true, ↓reduceIte] at hSrc hdMidEq
            have hSum : d₁ = dMid + e.arc.len := by omega
            have hMidV' : v₀ + finNat L dMid = e.arc.start := hMidV
            dsimp only [walkTransport]
            rw [walkTransportAux_cons_false hL hN arcs T hsIn hSrc hrest xIn]
            congr 1
            apply (stableArcIso hL hN T e.arc.start e.arc.len).injective
            rw [LinearEquiv.apply_symm_apply]
            apply Subtype.ext; ext b
            have hAdd := congrFun (congrArg DFunLike.coe (cycleArcMapK_add hL T v₀ dMid e.arc.len)) z.1
            have hEqD : cycleArcMapK hL T v₀ (dMid + e.arc.len) z.1 =
                domLinEquivK (congrArg (fun t => v₀ + finNat L t) hSum)
                  (cycleArcMapK hL T v₀ d₁ z.1) :=
              cycleArcMapK_congr_len hL T v₀ hSum.symm z.1
            have hEqA : ∀ (p q : Fin L) (hpq : p = q) (w : Dom p → K) (c : Dom (q + finNat L e.arc.len)),
                cycleArcMapK hL T p e.arc.len w (congrArg (· + finNat L e.arc.len) hpq.symm ▸ c) =
                  cycleArcMapK hL T q e.arc.len (domLinEquivK hpq w) c := by
              intro p q hpq; subst hpq; intro w c; rfl
            have hb := congrFun hAdd ((by rw [← hSum, h1]; exact hSrc.symm : v₀ + finNat L (dMid + e.arc.len) = e.arc.arcEnd).symm ▸ b)
            rw [hEqD] at hb
            change domLinEquivK hSrc.symm (domLinEquivK h1 (cycleArcMapK hL T v₀ d₁ z.1)) b =
              cycleArcMapK hL T e.arc.start e.arc.len
                (domLinEquivK hMidV' (cycleArcMapK hL T v₀ dMid z.1)) b
            simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, domLinEquivK_apply] at hb ⊢
            rw [← hEqA (v₀ + finNat L dMid) e.arc.start hMidV']
            have hL1 : h1.symm ▸ (hSrc ▸ b) = (congrArg (fun t => v₀ + finNat L t) hSum).symm ▸
                ((by rw [← hSum, h1]; exact hSrc.symm : v₀ + finNat L (dMid + e.arc.len) = e.arc.arcEnd).symm ▸ b) := by
              simp only [dom_cast_trans]
            have hR1 : (by rw [finNat_add, add_assoc] : v₀ + finNat L dMid + finNat L e.arc.len = v₀ + finNat L (dMid + e.arc.len)).symm ▸
                ((by rw [← hSum, h1]; exact hSrc.symm : v₀ + finNat L (dMid + e.arc.len) = e.arc.arcEnd).symm ▸ b) =
                congrArg (· + finNat L e.arc.len) hMidV'.symm ▸ b :=
              dom_cast_comp (Dom := Dom) _ _ _ b
            exact (congrArg (cycleArcMapK hL T v₀ d₁ z.1) hL1).trans
              (hb.trans (congrArg (cycleArcMapK hL T (v₀ + finNat L dMid) e.arc.len (cycleArcMapK hL T v₀ dMid z.1)) hR1))
          · simp only [stepSrc, stepDelta, ↓reduceIte] at hSrc hdMidEq
            have hSum : dMid = d₁ + e.arc.len := by omega
            have hMidV' : v₀ + finNat L dMid = e.arc.arcEnd := hMidV
            dsimp only [walkTransport]
            rw [walkTransportAux_cons_true hL hN arcs T hsIn hSrc hrest xIn]
            congr 1
            apply Subtype.ext; ext a
            have hAdd := congrFun (congrArg DFunLike.coe (cycleArcMapK_add hL T v₀ d₁ e.arc.len)) z.1
            have hEqD : cycleArcMapK hL T v₀ (d₁ + e.arc.len) z.1 =
                domLinEquivK (congrArg (fun t => v₀ + finNat L t) hSum)
                  (cycleArcMapK hL T v₀ dMid z.1) :=
              cycleArcMapK_congr_len hL T v₀ hSum.symm z.1
            have hEqA : ∀ (p q : Fin L) (hpq : p = q) (w : Dom p → K) (c : Dom (q + finNat L e.arc.len)),
                cycleArcMapK hL T p e.arc.len w (congrArg (· + finNat L e.arc.len) hpq.symm ▸ c) =
                  cycleArcMapK hL T q e.arc.len (domLinEquivK hpq w) c := by
              intro p q hpq; subst hpq; intro w c; rfl
            have h1ToStart : v₀ + finNat L d₁ = e.arc.start := h1.trans hSrc.symm
            have ha := congrFun hAdd ((by rw [← hSum]; exact hMidV' : v₀ + finNat L (d₁ + e.arc.len) = e.arc.arcEnd).symm ▸ a)
            rw [hEqD] at ha
            change cycleArcMapK hL T e.arc.start e.arc.len
                (domLinEquivK hSrc.symm (domLinEquivK h1 (cycleArcMapK hL T v₀ d₁ z.1))) a =
              domLinEquivK hMidV' (cycleArcMapK hL T v₀ dMid z.1) a
            simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, domLinEquivK_apply] at ha ⊢
            have hCompDom : domLinEquivK hSrc.symm (domLinEquivK h1 (cycleArcMapK hL T v₀ d₁ z.1)) =
                domLinEquivK h1ToStart (cycleArcMapK hL T v₀ d₁ z.1) := by
              ext c; simp only [domLinEquivK_apply]
              exact congrArg (cycleArcMapK hL T v₀ d₁ z.1) (dom_cast_comp (Dom := Dom) _ _ _ c)
            rw [hCompDom, ← hEqA (v₀ + finNat L d₁) e.arc.start h1ToStart]
            convert ha.symm using 2 <;> simp only [dom_cast_trans]
        rw [congrArg Subtype.val hStepEq]
        exact ih v₀ dMid d₂ hdMidLarge (by simp only [walkHeight] at hd; linarith) hMidV h2 z
    -- Choose `d₁ = W.length * L` and `d₂ = W.length * L + L`; since `isoT u (W.length * L)` is
    -- surjective onto `ST u`, pick `z` with `domLinEquivK _ (cycleArcMapK T u (W.length * L) z) = x`!
    have hZeroMod : ∀ k : ℕ, u + finNat L (k * L) = u := by
      intro k
      have h0 : finNat L (k * L) = 0 := by apply Fin.ext; dsimp [finNat]; rw [Nat.mul_mod_left]
      rw [h0, add_zero]
    let d₁ : ℕ := W.length * L
    let d₂ : ℕ := (W.length + 1) * L
    have hd₂ : (d₂ : ℤ) = (d₁ : ℤ) + walkHeight W := by
      dsimp [d₁, d₂]; rw [hWind1]; ring
    have h1 : u + finNat L d₁ = u := hZeroMod W.length
    have h2 : u + finNat L d₂ = u := hZeroMod (W.length + 1)
    let xL : ST (u + finNat L d₁) := ⟨domLinEquivK h1.symm x.1, by
      rcases x.2 with ⟨w, hw⟩; refine ⟨domLinEquivK h1.symm w, ?_⟩
      ext a; simp only [domLinEquivK_apply]
      have hEq : ∀ (p q : Fin L) (hpq : p = q) (u0 : Dom p → K) (b : Dom q),
          ((cycleMonodromyK hL T p) ^ N) u0 (hpq.symm ▸ b) =
            ((cycleMonodromyK hL T q) ^ N) (domLinEquivK hpq u0) b := by
        intro p q hpq; subst hpq; intro u0 b; rfl
      rw [← hEq _ _ h1.symm w a, hw]⟩
    rcases (isoT u d₁).surjective xL with ⟨z, hz⟩
    have hzEq : domLinEquivK h1 (cycleArcMapK hL T u d₁ z.1) = x.1 := by
      have hApp : cycleArcMapK hL T u d₁ z.1 = domLinEquivK h1.symm x.1 := congrArg Subtype.val hz
      rw [hApp]; ext a; rw [domLinEquivK_apply, domLinEquivK_apply]
      exact congrArg x.1 (dom_cast_comp h1.symm h1 rfl a)
    have hCov := hCover hW u d₁ d₂ le_rfl hd₂ h1 h2 z
    have hInEq : (⟨domLinEquivK h1 (cycleArcMapK hL T u d₁ z.1), by
        rcases (cycleArcMapK_stable_bijective hL T hN u d₁).1 z.1 z.2 with ⟨w, hw⟩
        refine ⟨domLinEquivK h1 w, ?_⟩; ext a; simp only [domLinEquivK_apply]
        have hEq : ∀ (p q : Fin L) (hpq : p = q) (u0 : Dom p → K) (b : Dom q),
            ((cycleMonodromyK hL T p) ^ N) u0 (hpq.symm ▸ b) =
              ((cycleMonodromyK hL T q) ^ N) (domLinEquivK hpq u0) b := by
          intro p q hpq; subst hpq; intro u0 b; rfl
        rw [← hEq _ _ h1 w a, hw]⟩ : ST u) = x := Subtype.ext hzEq
    rw [hInEq] at hCov
    rw [hCov, ← hzEq]
    -- Show `domLinEquivK h2 (cycleArcMapK T u ((W.length + 1) * L) z) = cycleMonodromyK T u (domLinEquivK h1 (cycleArcMapK T u (W.length * L) z))`!
    have hAddL : d₂ = d₁ + L := by dsimp [d₁, d₂]; ring
    have hAdd := congrFun (congrArg DFunLike.coe (cycleArcMapK_add hL T u d₁ L)) z.1
    ext a
    have hEqD : cycleArcMapK hL T u (d₁ + L) z.1 =
        domLinEquivK (congrArg (fun t => u + finNat L t) hAddL)
          (cycleArcMapK hL T u d₂ z.1) :=
      cycleArcMapK_congr_len hL T u hAddL.symm z.1
    have hEqA : ∀ (p q : Fin L) (hpq : p = q) (w : Dom p → K) (c : Dom (q + finNat L L)),
        cycleArcMapK hL T p L w (congrArg (· + finNat L L) hpq.symm ▸ c) =
          cycleArcMapK hL T q L (domLinEquivK hpq w) c := by
      intro p q hpq; subst hpq; intro w c; rfl
    have ha := congrFun hAdd ((by rw [← hAddL]; exact h2 : u + finNat L (d₁ + L) = u).symm ▸ a)
    rw [hEqD] at ha
    simp only [cycleMonodromyK, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      domLinEquivK_apply] at ha ⊢
    rw [← hEqA (u + finNat L d₁) u h1]
    exact (congrArg (cycleArcMapK hL T u d₂ z.1)
        (eq_of_heq ((eqRec_heq _ a).trans ((eqRec_heq _ _).trans (eqRec_heq _ a)).symm))).trans
      (ha.trans (congrArg (cycleArcMapK hL T (u + finNat L d₁) L (cycleArcMapK hL T u d₁ z.1))
        (eq_of_heq (((eqRec_heq _ _).trans (eqRec_heq _ a)).trans ((eqRec_heq _ _).trans (eqRec_heq _ a)).symm))))
  -- Combine `hPsiWalk` and `hTransportMono`, and take `basisTraceK` on both sides!
  rw [evalFullTNK_cycle_eq_trace_monodromyK hL T₀ u,
      evalFullTNK_cycle_eq_trace_monodromyK hL T₁ u,
      basisTraceK_eq_stable (N := N) (Pi.basisFun K (Dom u)) (cycleMonodromyK hL T₀ u)
        (by rw [Module.finrank_fintype_fun_eq_card]; exact hN u),
      basisTraceK_eq_stable (N := N) (Pi.basisFun K (Dom u)) (cycleMonodromyK hL T₁ u)
        (by rw [Module.finrank_fintype_fun_eq_card]; exact hN u)]
  have hConj : ∀ x : S0 u,
      eIso (((cycleMonodromyK hL T₀ u).restrict (p := S0 u) (q := S0 u) (by
          rintro _ ⟨y, rfl⟩; exact ⟨cycleMonodromyK hL T₀ u y, by rw [← end_pow_succ_applyK, end_pow_succ_apply_rightK]⟩)) x) =
        ((walkWeight W : K) • ((cycleMonodromyK hL T₁ u).restrict (p := S1 u) (q := S1 u) (by
          rintro _ ⟨y, rfl⟩; exact ⟨cycleMonodromyK hL T₁ u y, by rw [← end_pow_succ_applyK, end_pow_succ_apply_rightK]⟩))) (eIso x) := by
    intro x
    have h1 := hPsiWalk hW x
    have hM0 : walkTransport T₀ hW x =
        ((cycleMonodromyK hL T₀ u).restrict (p := S0 u) (q := S0 u) (by
          rintro _ ⟨y, rfl⟩; exact ⟨cycleMonodromyK hL T₀ u y, by rw [← end_pow_succ_applyK, end_pow_succ_apply_rightK]⟩)) x :=
      Subtype.ext (hTransportMono T₀ x)
    have hM1 : walkTransport T₁ hW (ψ01 u x) =
        ((cycleMonodromyK hL T₁ u).restrict (p := S1 u) (q := S1 u) (by
          rintro _ ⟨y, rfl⟩; exact ⟨cycleMonodromyK hL T₁ u y, by rw [← end_pow_succ_applyK, end_pow_succ_apply_rightK]⟩)) (ψ01 u x) :=
      Subtype.ext (hTransportMono T₁ (ψ01 u x))
    rw [hM0, hM1] at h1
    exact h1
  exact (basisTraceK_conj (Module.finBasis K (S0 u)) (Module.finBasis K (S1 u)) eIso _ _ hConj).trans
    (basisTraceK_smul _ _ _)

end Part4bWeightedCycleEngine

section Part4bShortCycleAndIntegrate

/-- Two cuts `u, v : Fin L` are in the same component of `arcs` iff there is a valid walk between them. -/
private def InSameComp {L : ℕ} [NeZero L] {K : Type} [Field K]
    (arcs : List (WeightedArc L K)) (u v : Fin L) : Prop :=
  ∃ W : List (SignedStep L K), ValidWalk arcs u v W

private lemma inSameComp_refl {L : ℕ} [NeZero L] {K : Type} [Field K]
    (arcs : List (WeightedArc L K)) (u : Fin L) : InSameComp arcs u u :=
  ⟨[], ValidWalk.nil u⟩

private lemma inSameComp_symm {L : ℕ} [NeZero L] {K : Type} [Field K]
    {arcs : List (WeightedArc L K)} {u v : Fin L} (h : InSameComp arcs u v) :
    InSameComp arcs v u := by
  rcases h with ⟨W, hW⟩
  exact ⟨walkReverse W, validWalk_reverse hW⟩

private lemma inSameComp_trans {L : ℕ} [NeZero L] {K : Type} [Field K]
    {arcs : List (WeightedArc L K)} {u v w : Fin L}
    (h1 : InSameComp arcs u v) (h2 : InSameComp arcs v w) : InSameComp arcs u w := by
  rcases h1 with ⟨W₁, hW₁⟩; rcases h2 with ⟨W₂, hW₂⟩
  exact ⟨W₁ ++ W₂, validWalk_append hW₁ hW₂⟩

/-- Winding subgroup at cut `u`: integers `k` realized as `walkSeam W` for some closed walk `W` at `u`. -/
private def windSet {L : ℕ} [NeZero L] {K : Type} [Field K]
    (arcs : List (WeightedArc L K)) (u : Fin L) : Set ℤ :=
  { k : ℤ | ∃ W : List (SignedStep L K), ValidWalk arcs u u W ∧ walkSeam W = k }

private lemma windSet_zero {L : ℕ} [NeZero L] {K : Type} [Field K]
    (arcs : List (WeightedArc L K)) (u : Fin L) : (0 : ℤ) ∈ windSet arcs u :=
  ⟨[], ValidWalk.nil u, rfl⟩

private lemma windSet_add {L : ℕ} [NeZero L] {K : Type} [Field K]
    {arcs : List (WeightedArc L K)} {u : Fin L} {a b : ℤ}
    (ha : a ∈ windSet arcs u) (hb : b ∈ windSet arcs u) : a + b ∈ windSet arcs u := by
  rcases ha with ⟨W₁, hW₁, rfl⟩; rcases hb with ⟨W₂, hW₂, rfl⟩
  exact ⟨W₁ ++ W₂, validWalk_append hW₁ hW₂, walkSeam_append W₁ W₂⟩

private lemma windSet_neg {L : ℕ} [NeZero L] {K : Type} [Field K]
    {arcs : List (WeightedArc L K)} {u : Fin L} {a : ℤ}
    (ha : a ∈ windSet arcs u) : -a ∈ windSet arcs u := by
  rcases ha with ⟨W, hW, rfl⟩
  exact ⟨walkReverse W, validWalk_reverse hW, walkSeam_reverse W⟩

private lemma windSet_eq_of_sameComp {L : ℕ} [NeZero L] {K : Type} [Field K]
    {arcs : List (WeightedArc L K)} {u v : Fin L} (h : InSameComp arcs u v) :
    windSet arcs u = windSet arcs v := by
  have hOne : ∀ {a b : Fin L}, InSameComp arcs a b → windSet arcs b ⊆ windSet arcs a := by
    rintro a b ⟨P, hP⟩ k ⟨W, hW, rfl⟩
    refine ⟨P ++ W ++ walkReverse P,
      validWalk_append (validWalk_append hP hW) (validWalk_reverse hP), ?_⟩
    rw [walkSeam_append, walkSeam_append, walkSeam_reverse]; ring
  exact Set.Subset.antisymm (hOne (inSameComp_symm h)) (hOne h)

/-- Winding gcd of cut `u`'s component: `0` if all closed walks have winding `0`, else the smallest
positive winding in `windSet arcs u`. -/
private noncomputable def windingGcd {L : ℕ} [NeZero L] {K : Type} [Field K]
    (arcs : List (WeightedArc L K)) (u : Fin L) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, 0 < k ∧ (k : ℤ) ∈ windSet arcs u then Nat.find h else 0

private lemma windingGcd_mem {L : ℕ} [NeZero L] {K : Type} [Field K]
    (arcs : List (WeightedArc L K)) (u : Fin L) :
    (windingGcd arcs u : ℤ) ∈ windSet arcs u := by
  classical
  unfold windingGcd
  split_ifs with h
  · exact (Nat.find_spec h).2
  · exact windSet_zero arcs u

private lemma windingGcd_dvd {L : ℕ} [NeZero L] {K : Type} [Field K]
    (arcs : List (WeightedArc L K)) (u : Fin L) {k : ℤ} (hk : k ∈ windSet arcs u) :
    (windingGcd arcs u : ℤ) ∣ k := by
  classical
  unfold windingGcd
  split_ifs with h
  · let g := Nat.find h
    have hgPos : 0 < g := (Nat.find_spec h).1
    have hgMem : (g : ℤ) ∈ windSet arcs u := (Nat.find_spec h).2
    -- Every integer multiple of `g` is in `windSet arcs u`!
    have hZmul : ∀ q : ℤ, q * (g : ℤ) ∈ windSet arcs u := by
      intro q
      induction q using Int.induction_on with
      | zero => simpa using windSet_zero arcs u
      | succ n ih =>
        have hEq : ((n : ℤ) + 1) * (g : ℤ) = (n : ℤ) * (g : ℤ) + (g : ℤ) := by ring
        rw [hEq]; exact windSet_add ih hgMem
      | pred n ih =>
        have hEq : (-(n : ℤ) - 1) * (g : ℤ) = (-(n : ℤ)) * (g : ℤ) + -(g : ℤ) := by ring
        rw [hEq]; exact windSet_add ih (windSet_neg hgMem)
    let r := k % (g : ℤ)
    have hrMem : r ∈ windSet arcs u := by
      have hEq : r = k + -(k / (g : ℤ) * (g : ℤ)) := by
        have hdm := Int.emod_add_mul_ediv k (g : ℤ)
        dsimp [r]; linarith
      rw [hEq]; exact windSet_add hk (windSet_neg (hZmul (k / (g : ℤ))))
    have hrNonneg : 0 ≤ r := Int.emod_nonneg k (by omega)
    have hrLt : r < (g : ℤ) := Int.emod_lt_of_pos k (by omega)
    have hrZero : r = 0 := by
      by_contra hne
      have hrPos : 0 < r.toNat := by omega
      have hEq : (r.toNat : ℤ) = r := by omega
      have hMin := Nat.find_min h (m := r.toNat) (by omega)
      exact hMin ⟨hrPos, hEq.symm ▸ hrMem⟩
    exact Int.dvd_of_emod_eq_zero hrZero
  · push Not at h
    have hk0 : k = 0 := by
      by_contra hne
      have hPos : 0 < k.natAbs := Int.natAbs_pos.mpr hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hNeg := windSet_neg hk
        have hEq : (k.natAbs : ℤ) = -k := by omega
        exact h k.natAbs hPos (hEq.symm ▸ hNeg)
      · have hEq : (k.natAbs : ℤ) = k := by omega
        exact h k.natAbs hPos (hEq.symm ▸ hk)
    rw [hk0]; exact dvd_zero _

private lemma windingGcd_eq_of_sameComp {L : ℕ} [NeZero L] {K : Type} [Field K]
    {arcs : List (WeightedArc L K)} {u v : Fin L} (h : InSameComp arcs u v) :
    windingGcd arcs u = windingGcd arcs v := by
  classical
  unfold windingGcd
  simp only [windSet_eq_of_sameComp h]

open Classical in
/-- **Short-Cycle Winding-GCD Bound (`shortCycle_windingGcd_bound`):**
For ANY `L ≥ 2`, if `windingGcd arcs u > 0`, then `windingGcd arcs u < compCard ≤ L`!
In particular, for `L ≤ 4`:
1. If `windingGcd arcs u ≥ 2`, then `compCard ≥ 3`, EVERY vertex outside `u`'s component has
   `windingGcd = 0`, AND `windingGcd arcs u = 2 ∨ windingGcd arcs u = 3`!
2. If some component has `windingGcd = 1`, then NO component has `windingGcd ≥ 2`! -/
private lemma shortCycle_windingGcd_lt_compCard {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {K : Type} [Field K] (arcs : List (WeightedArc L K)) (u : Fin L)
    (hPos : 0 < windingGcd arcs u) :
    let comp : Finset (Fin L) := Finset.univ.filter (fun v => InSameComp arcs u v)
    windingGcd arcs u < comp.card := by
  intro comp
  -- Existence of a closed walk in `comp` with nonzero `walkSeam`:
  have hEx : ∃ n : ℕ, ∃ (v : Fin L) (W : List (SignedStep L K)),
      InSameComp arcs u v ∧ ValidWalk arcs v v W ∧ W.length = n ∧ walkSeam W ≠ 0 := by
    rcases windingGcd_mem arcs u with ⟨W, hW, hSeam⟩
    exact ⟨W.length, u, W, inSameComp_refl arcs u, hW, rfl, by rw [hSeam]; omega⟩
  let s := Nat.find hEx
  rcases Nat.find_spec hEx with ⟨v, W, hvComp, hW, hLen, hSeamNe⟩
  have hsPos : 0 < s := by
    by_contra h0
    have hLen0 : W.length = 0 := by omega
    have hNil : W = [] := List.eq_nil_of_length_eq_zero hLen0
    subst hNil; exact hSeamNe rfl
  -- Helper: prefix endpoints of a valid walk.
  have hPrefixEnd : ∀ (A B : List (SignedStep L K)) (a b : Fin L),
      ValidWalk arcs a b (A ++ B) → ∃ c : Fin L, ValidWalk arcs a c A ∧ ValidWalk arcs c b B := by
    intro A; induction A with
    | nil => intro B a b hAB; exact ⟨a, ValidWalk.nil a, hAB⟩
    | cons st rest ih =>
      intro B a b hAB
      cases hAB with
      | cons hs hsrc hdst hrest =>
        rcases ih B _ b hrest with ⟨c, h1, h2⟩
        exact ⟨c, ValidWalk.cons hs hsrc hdst h1, h2⟩
  -- Define `vAt i` for `i : Fin s`: the starting vertex of the `i`-th step of `W` (after `W.take i`).
  have hTakeSplit : ∀ i : Fin s, ∃ c : Fin L,
      ValidWalk arcs v c (W.take i.val) ∧ ValidWalk arcs c v (W.drop i.val) := fun i =>
    hPrefixEnd (W.take i.val) (W.drop i.val) v v (by rw [List.take_append_drop]; exact hW)
  let vAt : Fin s → Fin L := fun i => Classical.choose (hTakeSplit i)
  have hvAtSpec : ∀ i : Fin s,
      ValidWalk arcs v (vAt i) (W.take i.val) ∧ ValidWalk arcs (vAt i) v (W.drop i.val) :=
    fun i => Classical.choose_spec (hTakeSplit i)
  -- `vAt` maps into `comp` and is INJECTIVE (otherwise we split off a strictly shorter nonzero-winding closed walk)!
  have hvAtMem : ∀ i : Fin s, vAt i ∈ comp := fun i =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, inSameComp_trans hvComp ⟨W.take i.val, (hvAtSpec i).1⟩⟩
  have hvAtInj : Function.Injective vAt := by
    intro i j hij
    by_contra hne
    -- WLOG `i.val < j.val`!
    have hCase : ∀ a b : Fin s, a.val < b.val → vAt a = vAt b → False := by
      intro a b hab hEq
      -- Split `W = P ++ M ++ Q` where `P = W.take a`, `M = (W.drop a).take (b - a)`, `Q = W.drop b`!
      let P := W.take a.val
      let M := (W.drop a.val).take (b.val - a.val)
      let Q := W.drop b.val
      have hDropA : W.drop a.val = M ++ Q := by
        dsimp only [M, Q]
        have h1 := (List.take_append_drop (b.val - a.val) (W.drop a.val)).symm
        rw [List.drop_drop, show a.val + (b.val - a.val) = b.val by omega] at h1
        exact h1
      have hFull : W = P ++ (M ++ Q) := by rw [← hDropA, List.take_append_drop]
      have hValidP : ValidWalk arcs v (vAt a) P := (hvAtSpec a).1
      have hValidMQ : ValidWalk arcs (vAt a) v (M ++ Q) := hDropA ▸ (hvAtSpec a).2
      rcases hPrefixEnd M Q (vAt a) v hValidMQ with ⟨c, hValidM, hValidQ⟩
      -- Note `c = vAt b` because `P ++ M = W.take b`!
      have hPM : P ++ M = W.take b.val := by
        have hLenPM : (P ++ M).length = b.val := by
          have hP : P.length = a.val := List.length_take_of_le (by omega)
          have hM : M.length = b.val - a.val := by
            dsimp [M]; rw [List.length_take, List.length_drop]; omega
          rw [List.length_append, hP, hM]; omega
        have hEqW : W = (P ++ M) ++ Q := by simpa [List.append_assoc] using hFull
        have hT := congrArg (List.take b.val) hEqW
        rw [List.take_append_of_le_length (le_of_eq hLenPM.symm), List.take_of_length_le (le_of_eq hLenPM)] at hT
        exact hT.symm
      have hcEq : c = vAt b := by
        -- Endpoints of `ValidWalk` are unique given `start` and walk list!
        have hUniqEnd : ∀ (A : List (SignedStep L K)) (x y₁ y₂ : Fin L),
            ValidWalk arcs x y₁ A → ValidWalk arcs x y₂ A → y₁ = y₂ := by
          intro A; induction A with
          | nil => intro x y₁ y₂ h1 h2; cases h1; cases h2; rfl
          | cons st rest ih =>
            intro x y₁ y₂ h1 h2
            cases h1 with
            | cons _ _ hd1 hr1 =>
              cases h2 with
              | cons _ _ hd2 hr2 =>
                exact ih _ y₁ y₂ hr1 (hd1.symm.trans hd2 ▸ hr2)
        exact hUniqEnd (W.take b.val) v c (vAt b)
          (hPM ▸ validWalk_append hValidP hValidM) (hvAtSpec b).1
      rw [hcEq, ← hEq] at hValidM hValidQ
      -- Both `M` (closed at `vAt a`) and `P ++ Q` (closed at `v`) are strictly shorter than `s`!
      have hLenM : M.length < s := by
        dsimp [M]; rw [List.length_take, List.length_drop]; omega
      have hLenPQ : (P ++ Q).length < s := by
        have hP : P.length = a.val := List.length_take_of_le (by omega)
        have hQ : Q.length = s - b.val := by dsimp [Q]; rw [List.length_drop, hLen]
        rw [List.length_append, hP, hQ]; omega
      have hSeamSum : walkSeam W = walkSeam M + walkSeam (P ++ Q) := by
        rw [hFull, walkSeam_append, walkSeam_append, walkSeam_append]; ring
      have hM0 : walkSeam M = 0 := by
        by_contra hneM
        exact Nat.find_min hEx hLenM ⟨vAt a, M, inSameComp_trans hvComp ⟨P, hValidP⟩, hValidM, rfl, hneM⟩
      have hPQ0 : walkSeam (P ++ Q) = 0 := by
        by_contra hnePQ
        exact Nat.find_min hEx hLenPQ ⟨v, P ++ Q, hvComp, validWalk_append hValidP hValidQ, rfl, hnePQ⟩
      exact hSeamNe (by rw [hSeamSum, hM0, hPQ0, add_zero])
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hCase i j hlt hij
    · exact hCase j i hgt hij.symm
  -- Therefore `s ≤ comp.card`!
  have hsLeCard : s ≤ comp.card := by
    have hSub : (Finset.univ.image vAt) ⊆ comp := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hvAtMem i
    calc s = Fintype.card (Fin s) := (Fintype.card_fin s).symm
      _ = (Finset.univ.image vAt).card := by rw [Finset.card_image_of_injective _ hvAtInj, Finset.card_univ]
      _ ≤ comp.card := Finset.card_le_card hSub
  -- Bound `|walkHeight W| ≤ (L - 1) * s`, hence `|walkSeam W| < s`!
  have hHeightBnd : ∀ Q : List (SignedStep L K), |walkHeight Q| ≤ ((L - 1 : ℕ) : ℤ) * (Q.length : ℤ) := by
    intro Q; induction Q with
    | nil => simp [walkHeight]
    | cons st rest ih =>
      rcases st with ⟨e, dir⟩
      have hl : e.arc.len ≤ L - 1 := by have := e.arc.hlen_lt; omega
      have hStepBnd : |stepDelta (e, dir)| ≤ ((L - 1 : ℕ) : ℤ) := by
        cases dir
        · simp only [stepDelta, Bool.false_eq_true, ↓reduceIte, abs_neg, Nat.abs_cast]
          exact_mod_cast hl
        · simp only [stepDelta, ↓reduceIte, Nat.abs_cast]
          exact_mod_cast hl
      calc |walkHeight ((e, dir) :: rest)|
          = |stepDelta (e, dir) + walkHeight rest| := rfl
        _ ≤ |stepDelta (e, dir)| + |walkHeight rest| := abs_add_le _ _
        _ ≤ ((L - 1 : ℕ) : ℤ) + ((L - 1 : ℕ) : ℤ) * (rest.length : ℤ) := by linarith
        _ = ((L - 1 : ℕ) : ℤ) * (((e, dir) :: rest).length : ℤ) := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring
  have hClosed := validWalk_closed_height hW
  have hAbsSeam : |walkSeam W| < (s : ℤ) := by
    have h1 := hHeightBnd W
    rw [hClosed, hLen, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ L)] at h1
    have hL1 : ((L - 1 : ℕ) : ℤ) = (L : ℤ) - 1 := by omega
    rw [hL1] at h1
    nlinarith
  -- Since `walkSeam W ∈ windSet arcs v = windSet arcs u`, `windingGcd arcs u ∣ walkSeam W`,
  -- so `windingGcd arcs u ≤ |walkSeam W| < s ≤ comp.card`!
  have hMemU : walkSeam W ∈ windSet arcs u := by
    rw [windSet_eq_of_sameComp hvComp]; exact ⟨W, hW, rfl⟩
  have hDvd : (windingGcd arcs u : ℤ) ∣ walkSeam W := windingGcd_dvd arcs u hMemU
  have hGcdLe : (windingGcd arcs u : ℤ) ≤ |walkSeam W| := by
    have hNat : windingGcd arcs u ∣ (walkSeam W).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hDvd; simpa using this
    have hLeN : windingGcd arcs u ≤ (walkSeam W).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hSeamNe) hNat
    have hAbs : ((walkSeam W).natAbs : ℤ) = |walkSeam W| := Int.natCast_natAbs _
    linarith [show (windingGcd arcs u : ℤ) ≤ ((walkSeam W).natAbs : ℤ) from Int.ofNat_le.mpr hLeN]
  omega

/-- Consequence of `shortCycle_windingGcd_lt_compCard` for `L ≤ 4`:
if `windingGcd arcs u ≥ 2`, then `windingGcd arcs u ∈ {2, 3}` and EVERY cut `v` outside `u`'s
component has `windingGcd arcs v = 0`! -/
private lemma shortCycle_gt_one_unique_and_two_or_three {L : ℕ} [NeZero L] (hL2 : 2 ≤ L)
    (hL4 : L ≤ 4) {K : Type} [Field K] (arcs : List (WeightedArc L K)) (u : Fin L)
    (hGe2 : 2 ≤ windingGcd arcs u) :
    (windingGcd arcs u = 2 ∨ windingGcd arcs u = 3) ∧
    (∀ v : Fin L, ¬ InSameComp arcs u v → windingGcd arcs v = 0) := by
  classical
  have hLt := shortCycle_windingGcd_lt_compCard hL2 arcs u (by omega)
  have hCardLe : (Finset.univ.filter (fun w => InSameComp arcs u w)).card ≤ L := by
    calc _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = L := by rw [Finset.card_univ, Fintype.card_fin]
  constructor
  · omega
  · intro v hNotComp
    by_contra hNe0
    have hvPos : 0 < windingGcd arcs v := by omega
    have hvLt := shortCycle_windingGcd_lt_compCard hL2 arcs v hvPos
    have hDisj : Disjoint (Finset.univ.filter (fun w => InSameComp arcs u w))
        (Finset.univ.filter (fun w => InSameComp arcs v w)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact hNotComp (inSameComp_trans (Finset.mem_filter.mp hw1).2
        (inSameComp_symm (Finset.mem_filter.mp hw2).2))
    have hUnionLe : (Finset.univ.filter (fun w => InSameComp arcs u w) ∪
        Finset.univ.filter (fun w => InSameComp arcs v w)).card ≤ L := by
      calc _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = L := by rw [Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_union_of_disjoint hDisj] at hUnionLe
    omega

/-! #### Spanning-Forest Integration on `C_L` -/

/-- Build a cycle tensor network on `cycleInc L` (`2 ≤ L`) from site matrices `S : Fin L → Matrix (Fin d) (Fin d) K`. -/
private def mkCycleMatTN {K : Type} [Field K] {L d : ℕ} [NeZero L]
    (S : Fin L → Matrix (Fin d) (Fin d) K) :
    ∀ e : Fin L, HNTensorK K (fun _ => Fin d) (cycleInc L e) := fun e x =>
  S e (x ⟨e + 1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
      (x ⟨e, Finset.mem_insert_self _ _⟩)

private def arcMatProd {K : Type} [Field K] {L d : ℕ} [NeZero L]
    (S : Fin L → Matrix (Fin d) (Fin d) K) (u : Fin L) : ℕ → Matrix (Fin d) (Fin d) K
  | 0 => 1
  | k + 1 => S (u + finNat L k) * arcMatProd S u k

private lemma cycleArcMapK_mkCycleMatTN {K : Type} [Field K] {L d : ℕ} [NeZero L] (hL : 2 ≤ L)
    (S : Fin L → Matrix (Fin d) (Fin d) K) (u : Fin L) (k : ℕ) :
    cycleArcMapK hL (mkCycleMatTN S) u k = Matrix.toLin' (arcMatProd S u k) := by
  have hNeSucc : ∀ i : Fin L, i + 1 ≠ i := by
    intro i h
    have h1 : (1 : Fin L) = 0 := by
      have : i + 1 = i + 0 := by simpa [add_zero] using h
      exact add_left_cancel this
    have hv := congrArg Fin.val h1
    have h1v : (1 : Fin L).val = 1 % L := rfl
    rw [Nat.mod_eq_of_lt (by omega)] at h1v
    rw [h1v, Fin.val_zero] at hv
    omega
  have hCastConst : ∀ {a b : Fin L} (h : a = b) (z : Fin d),
      (h ▸ z : (fun _ : Fin L => Fin d) b) = z := by
    intro a b h z; subst h; rfl
  induction k with
  | zero =>
    apply LinearMap.ext; intro v; funext y
    simp only [cycleArcMapK, arcMatProd, LinearEquiv.coe_toLinearMap, domLinEquivK_apply,
      Matrix.toLin'_one, LinearMap.id_apply, hCastConst]
  | succ k ih =>
    rw [cycleArcMapK, ih, arcMatProd, Matrix.toLin'_mul]
    apply LinearMap.ext; intro v; funext y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, domLinEquivK_apply,
      cycleSiteMapK, LinearMap.coe_mk, AddHom.coe_mk, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl; intro x _
    congr 1
    simp only [mkCycleMatTN, ↓reduceDIte, hNeSucc, hCastConst]

private lemma evalFullTNK_mkCycleMatTN {K : Type} [Field K] {L d : ℕ} [NeZero L] (hL : 2 ≤ L)
    (S : Fin L → Matrix (Fin d) (Fin d) K) :
    evalFullTNK (cycleInc L) (mkCycleMatTN S) ∅ emptyLegAssign = (arcMatProd S 0 L).trace := by
  rw [evalFullTNK_cycle_eq_trace_monodromyK hL (mkCycleMatTN S) 0]
  unfold basisTraceK cycleMonodromyK
  rw [cycleArcMapK_mkCycleMatTN hL S 0 L]
  unfold Matrix.trace Matrix.diag
  apply Finset.sum_congr rfl; intro i _
  simp [Pi.basisFun_repr, Pi.basisFun_apply, domLinEquivK_apply, Matrix.toLin'_apply]

/-- **Spanning-Forest Integration (`weightedCycle_integrate`):**
Given `L ≥ 2`, commuting invertible `d × d` matrices `M, N`, and `arcs : List (WeightedArc L K)`
such that every closed walk `W` satisfies `M ^ (walkSeam W) = (walkWeight W) • N ^ (walkSeam W)`,
there exist `d`-dimensional cycle tensors `T₀', T₁'` satisfying ALL `arcs` with full targets
`M.trace` and `N.trace`! -/
private theorem weightedCycle_integrate {K : Type} [Field K] {L d : ℕ} [NeZero L] (hL : 2 ≤ L)
    (M N : (Matrix (Fin d) (Fin d) K)ˣ) (hComm : M * N = N * M)
    (arcs : List (WeightedArc L K))
    (hLoop : ∀ (u : Fin L) (W : List (SignedStep L K)), ValidWalk arcs u u W →
      ((M ^ (walkSeam W) : (Matrix (Fin d) (Fin d) K)ˣ) : Matrix (Fin d) (Fin d) K) =
        (walkWeight W : K) • ((N ^ (walkSeam W) : (Matrix (Fin d) (Fin d) K)ˣ) : Matrix (Fin d) (Fin d) K)) :
    ∃ T₀ T₁ : ∀ e : Fin L, HNTensorK K (fun _ => Fin d) (cycleInc L e),
      SatisfiesWeightedArcs hL T₀ T₁ arcs ∧
      evalFullTNK (cycleInc L) T₀ ∅ emptyLegAssign = (M : Matrix (Fin d) (Fin d) K).trace ∧
      evalFullTNK (cycleInc L) T₁ ∅ emptyLegAssign = (N : Matrix (Fin d) (Fin d) K).trace := by
  classical
  -- Choose canonical root `root u = min { v | InSameComp arcs u v }` and a walk `walkTo u` from `root u` to `u`.
  let compOf (u : Fin L) : Finset (Fin L) := Finset.univ.filter (fun v => InSameComp arcs u v)
  have hCompNE (u : Fin L) : (compOf u).Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, inSameComp_refl arcs u⟩⟩
  let root (u : Fin L) : Fin L := (compOf u).min' (hCompNE u)
  have hRootSame : ∀ {u v : Fin L}, InSameComp arcs u v → root u = root v := by
    intro u v huv
    have hEq : compOf u = compOf v := by
      ext w; simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => inSameComp_trans (inSameComp_symm huv) h, fun h => inSameComp_trans huv h⟩
    simp only [root, hEq]
  have hRootComp (u : Fin L) : InSameComp arcs (root u) u :=
    inSameComp_symm (Finset.mem_filter.mp ((compOf u).min'_mem (hCompNE u))).2
  let walkTo (u : Fin L) : List (SignedStep L K) := Classical.choose (hRootComp u)
  have hWalkTo (u : Fin L) : ValidWalk arcs (root u) u (walkTo u) := Classical.choose_spec (hRootComp u)
  -- Commutativity of arbitrary integer powers of `M` and `N`:
  have hCommZ : ∀ (a b : ℤ), M ^ a * N ^ b = N ^ b * M ^ a := by
    have hCommInv : ∀ (X Y : (Matrix (Fin d) (Fin d) K)ˣ), X * Y = Y * X → X * Y⁻¹ = Y⁻¹ * X := by
      intro X Y hXY
      calc X * Y⁻¹ = Y⁻¹ * (Y * X) * Y⁻¹ := by rw [← mul_assoc, inv_mul_cancel, one_mul]
        _ = Y⁻¹ * (X * Y) * Y⁻¹ := by rw [hXY]
        _ = Y⁻¹ * X := by rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
    have hCommPowR : ∀ (X Y : (Matrix (Fin d) (Fin d) K)ˣ), X * Y = Y * X → ∀ b : ℤ, X * Y ^ b = Y ^ b * X := by
      intro X Y hXY b
      induction b using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [zpow_add, zpow_one, ← mul_assoc, ih, mul_assoc, hXY, ← mul_assoc]
      | pred n ih =>
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, ← mul_assoc, ih, mul_assoc, hCommInv X Y hXY, ← mul_assoc]
    intro a b
    have hMb : M * N ^ b = N ^ b * M := hCommPowR M N hComm b
    exact (hCommPowR (N ^ b) M hMb.symm a).symm
  -- Scalar-matrix unit embedding `c ↦ c • 1`:
  let scU (c : Kˣ) : (Matrix (Fin d) (Fin d) K)ˣ :=
    ⟨(c : K) • 1, ((c⁻¹ : Kˣ) : K) • 1,
     by rw [smul_mul_smul_comm, mul_one, Units.val_inv_eq_inv_val, mul_inv_cancel₀ c.ne_zero, one_smul],
     by rw [smul_mul_smul_comm, mul_one, Units.val_inv_eq_inv_val, inv_mul_cancel₀ c.ne_zero, one_smul]⟩
  have hScMul (c : Kˣ) (A : Matrix (Fin d) (Fin d) K) :
      (scU c : Matrix (Fin d) (Fin d) K) * A = (c : K) • A := by
    change ((c : K) • (1 : Matrix (Fin d) (Fin d) K)) * A = _; rw [smul_mul_assoc, Matrix.one_mul]
  have hScComm (c : Kˣ) (U : (Matrix (Fin d) (Fin d) K)ˣ) : scU c * U = U * scU c := by
    apply Units.ext
    change ((c : K) • (1 : Matrix (Fin d) (Fin d) K)) * (U : Matrix (Fin d) (Fin d) K) =
      (U : Matrix (Fin d) (Fin d) K) * ((c : K) • (1 : Matrix (Fin d) (Fin d) K))
    rw [smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one]
  -- Define gauge matrices `Q u = scU (walkWeight (walkTo u)) * N ^ (walkSeam (walkTo u)) * M ^ (-(walkSeam (walkTo u)))`!
  let Q (u : Fin L) : (Matrix (Fin d) (Fin d) K)ˣ :=
    scU (walkWeight (walkTo u)) * N ^ (walkSeam (walkTo u)) * M ^ (-(walkSeam (walkTo u)))
  let S₁ (i : Fin L) : Matrix (Fin d) (Fin d) K :=
    if i.val = L - 1 then (N : Matrix (Fin d) (Fin d) K) else 1
  let S₀ (i : Fin L) : Matrix (Fin d) (Fin d) K :=
    (Q (i + 1)).val *
    (if i.val = L - 1 then (M : Matrix (Fin d) (Fin d) K) else 1) *
    ((Q i)⁻¹).val
  -- Helper: compute `arcMatProd S₁ u k` and `arcMatProd S₀ u k` for `k ≤ L`!
  have hProd1 : ∀ (u : Fin L) (k : ℕ), k ≤ L →
      arcMatProd S₁ u k =
        if L ≤ u.val + k then (N : Matrix (Fin d) (Fin d) K) else 1 := by
    intro u k
    induction k with
    | zero =>
      intro _; have hlt : ¬ L ≤ u.val := by have := u.isLt; omega
      simp [arcMatProd, hlt]
    | succ k ih =>
      intro hk
      rw [arcMatProd, ih (by omega)]
      have hVal : (u + finNat L k).val = (u.val + k) % L := by
        simp [Fin.val_add, finNat, Nat.mod_eq_of_lt (by omega : k < L)]
      have hu := u.isLt
      by_cases hPast : L ≤ u.val + k
      · have hNe : (u + finNat L k).val ≠ L - 1 := by
          rw [hVal]
          have hSub : (u.val + k) % L = u.val + k - L := by
            have hlt : u.val + k - L < L := by omega
            conv_lhs => rw [show u.val + k = (u.val + k - L) + L by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt hlt
          rw [hSub]; omega
        simp [S₁, hPast, show L ≤ u.val + (k + 1) by omega, hNe]
      · by_cases hHit : u.val + k = L - 1
        · have hEq : (u + finNat L k).val = L - 1 := by
            rw [hVal, Nat.mod_eq_of_lt (by omega)]; exact hHit
          simp [S₁, hPast, hEq, show L ≤ u.val + (k + 1) by omega]
        · have hNe : (u + finNat L k).val ≠ L - 1 := by
            rw [hVal, Nat.mod_eq_of_lt (by omega)]; exact hHit
          simp [S₁, hPast, hNe, show ¬ L ≤ u.val + (k + 1) by omega]
  have hProd0 : ∀ (u : Fin L) (k : ℕ), k ≤ L →
      arcMatProd S₀ u k =
        (Q (u + finNat L k)).val *
        (if L ≤ u.val + k then (M : Matrix (Fin d) (Fin d) K) else 1) *
        ((Q u)⁻¹).val := by
    intro u k
    induction k with
    | zero =>
      intro _; have hlt : ¬ L ≤ u.val := by have := u.isLt; omega
      simp only [arcMatProd, finNat_zero, add_zero, hlt, ↓reduceIte, Matrix.mul_one]
      exact (Units.mul_inv (Q u)).symm
    | succ k ih =>
      intro hk
      rw [arcMatProd, ih (by omega)]
      have hStepIdx : u + finNat L k + 1 = u + finNat L (k + 1) := by
        rw [finNat_add, finNat_one, add_assoc]
      have hCancel : S₀ (u + finNat L k) *
          ((Q (u + finNat L k)).val *
            (if L ≤ u.val + k then (M : Matrix (Fin d) (Fin d) K) else 1) *
            ((Q u)⁻¹).val) =
          (Q (u + finNat L (k + 1))).val *
          ((if (u + finNat L k).val = L - 1 then (M : Matrix (Fin d) (Fin d) K) else 1) *
            (if L ≤ u.val + k then (M : Matrix (Fin d) (Fin d) K) else 1)) *
          ((Q u)⁻¹).val := by
        dsimp only [S₀]
        rw [hStepIdx]
        have hInv : ((Q (u + finNat L k))⁻¹).val * (Q (u + finNat L k)).val = 1 :=
          Units.inv_mul (Q (u + finNat L k))
        calc _ = (Q (u + finNat L (k + 1))).val *
              (if (u + finNat L k).val = L - 1 then (M : Matrix _ _ _) else 1) *
              (((Q (u + finNat L k))⁻¹).val * (Q (u + finNat L k)).val) *
              (if L ≤ u.val + k then (M : Matrix _ _ _) else 1) * ((Q u)⁻¹).val := by
                simp only [Matrix.mul_assoc]
          _ = _ := by rw [hInv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hCancel]
      have hVal : (u + finNat L k).val = (u.val + k) % L := by
        simp [Fin.val_add, finNat, Nat.mod_eq_of_lt (by omega : k < L)]
      have hu := u.isLt
      by_cases hPast : L ≤ u.val + k
      · have hNe : (u + finNat L k).val ≠ L - 1 := by
          rw [hVal]
          have hSub : (u.val + k) % L = u.val + k - L := by
            have hlt : u.val + k - L < L := by omega
            conv_lhs => rw [show u.val + k = (u.val + k - L) + L by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt hlt
          rw [hSub]; omega
        simp [hPast, hNe, show L ≤ u.val + (k + 1) by omega]
      · by_cases hHit : u.val + k = L - 1
        · have hEq : (u + finNat L k).val = L - 1 := by
            rw [hVal, Nat.mod_eq_of_lt (by omega)]; exact hHit
          simp [hPast, hEq, show L ≤ u.val + (k + 1) by omega]
        · have hNe : (u + finNat L k).val ≠ L - 1 := by
            rw [hVal, Nat.mod_eq_of_lt (by omega)]; exact hHit
          simp [hPast, hNe, show ¬ L ≤ u.val + (k + 1) by omega]
  refine ⟨mkCycleMatTN S₀, mkCycleMatTN S₁, ?_, ?_, ?_⟩
  · -- Verify every weighted arc `e ∈ arcs`!
    intro e he
    rw [cycleArcMapK_mkCycleMatTN hL S₀, cycleArcMapK_mkCycleMatTN hL S₁, ← map_smul]
    congr 1
    rw [hProd0 e.arc.start e.arc.len (le_of_lt e.arc.hlen_lt),
        hProd1 e.arc.start e.arc.len (le_of_lt e.arc.hlen_lt)]
    let u := e.arc.start
    let v := e.arc.arcEnd
    have huv : InSameComp arcs u v :=
      ⟨[(e, true)], ValidWalk.cons he rfl rfl (ValidWalk.nil v)⟩
    have hRootEq : root u = root v := hRootSame huv
    -- Closed walk `Wloop = walkTo u ++ [(e, true)] ++ walkReverse (walkTo v)` at `root u`!
    let Wloop := walkTo u ++ [(e, true)] ++ walkReverse (walkTo v)
    have hWloop : ValidWalk arcs (root u) (root u) Wloop :=
      validWalk_append (validWalk_append (hWalkTo u) (ValidWalk.cons he rfl rfl (ValidWalk.nil v)))
        (hRootEq ▸ validWalk_reverse (hWalkTo v))
    have hSeamLoop : walkSeam Wloop = walkSeam (walkTo u) + arcSeam e.arc - walkSeam (walkTo v) := by
      dsimp only [Wloop]; rw [walkSeam_append, walkSeam_append, walkSeam_reverse, walkSeam, walkSeam]
      simp only [stepSeam, ↓reduceIte]; ring
    have hWeightLoop : walkWeight Wloop = walkWeight (walkTo u) * e.weight * (walkWeight (walkTo v))⁻¹ := by
      dsimp only [Wloop]; rw [walkWeight_append, walkWeight_append, walkWeight_reverse, walkWeight, walkWeight]
      simp only [stepWeight, ↓reduceIte, mul_one]
    have hLoopU : M ^ (walkSeam Wloop) = scU (walkWeight Wloop) * N ^ (walkSeam Wloop) := by
      apply Units.ext
      rw [Units.val_mul, hScMul]
      exact hLoop (root u) Wloop hWloop
    -- Compute `Q v * M ^ (arcSeam e.arc) * (Q u)⁻¹ = scU e.weight * N ^ (arcSeam e.arc)` in the unit group!
    have hScMulU : ∀ a b : Kˣ, scU (a * b) = scU a * scU b := fun a b => by
      apply Units.ext; change ((a * b : Kˣ) : K) • 1 = ((a : K) • 1) * ((b : K) • 1)
      rw [smul_mul_smul_comm, mul_one, Units.val_mul]
    have hScInvU : ∀ a : Kˣ, (scU a)⁻¹ = scU a⁻¹ := fun a => by
      apply inv_eq_of_mul_eq_one_right
      rw [← hScMulU, mul_inv_cancel]; apply Units.ext; simp [scU]
    have hUnitEq : Q v * M ^ (arcSeam e.arc) * (Q u)⁻¹ = scU e.weight * N ^ (arcSeam e.arc) := by
      let su := walkSeam (walkTo u)
      let sv := walkSeam (walkTo v)
      let se := arcSeam e.arc
      let wu := walkWeight (walkTo u)
      let wv := walkWeight (walkTo v)
      have hL1 : M ^ (su + se - sv) = scU (wu * e.weight * wv⁻¹) * N ^ (su + se - sv) := by
        simpa [hSeamLoop, hWeightLoop, su, sv, se, wu, wv] using hLoopU
      -- Expand `Q v * M ^ se * (Q u)⁻¹` using commutativity of `scU`, `M ^ _`, `N ^ _`!
      have hQinv : (Q u)⁻¹ = M ^ su * N ^ (-su) * scU wu⁻¹ := by
        dsimp only [Q]
        rw [mul_inv_rev, mul_inv_rev, zpow_neg, inv_inv, ← zpow_neg, hScInvU]
        simp only [mul_assoc]
        rfl
      calc Q v * M ^ se * (Q u)⁻¹
          = (scU wv * N ^ sv * M ^ (-sv)) * M ^ se * (M ^ su * N ^ (-su) * scU wu⁻¹) := by
            rw [hQinv]
        _ = (scU wv * scU wu⁻¹) * (N ^ sv * N ^ (-su)) * (M ^ (-sv) * M ^ se * M ^ su) := by
            -- Pull scalars to front and `N`-powers before `M`-powers using `hScComm` and `hCommZ`!
            calc (scU wv * N ^ sv * M ^ (-sv)) * M ^ se * (M ^ su * N ^ (-su) * scU wu⁻¹)
                = scU wv * N ^ sv * (M ^ (-sv) * M ^ se * M ^ su) * N ^ (-su) * scU wu⁻¹ := by
                  simp only [mul_assoc]
              _ = scU wv * N ^ sv * (M ^ (-sv + se + su) * N ^ (-su)) * scU wu⁻¹ := by
                  simp only [zpow_add, mul_assoc]
              _ = scU wv * N ^ sv * (N ^ (-su) * M ^ (-sv + se + su)) * scU wu⁻¹ := by
                  rw [hCommZ]
              _ = scU wv * (N ^ sv * N ^ (-su)) * (M ^ (-sv + se + su) * scU wu⁻¹) := by
                  simp only [mul_assoc]
              _ = scU wv * (N ^ sv * N ^ (-su)) * (scU wu⁻¹ * M ^ (-sv + se + su)) := by
                  rw [← hScComm wu⁻¹]
              _ = scU wv * ((N ^ sv * N ^ (-su)) * scU wu⁻¹) * M ^ (-sv + se + su) := by
                  simp only [mul_assoc]
              _ = scU wv * (scU wu⁻¹ * (N ^ sv * N ^ (-su))) * M ^ (-sv + se + su) := by
                  rw [← hScComm wu⁻¹]
              _ = (scU wv * scU wu⁻¹) * (N ^ sv * N ^ (-su)) * (M ^ (-sv) * M ^ se * M ^ su) := by
                  simp only [zpow_add, mul_assoc]
        _ = scU (wv * wu⁻¹) * N ^ (sv - su) * M ^ (su + se - sv) := by
            rw [← hScMulU, ← zpow_add, ← zpow_add, ← zpow_add,
                show sv + -su = sv - su by ring,
                show -sv + se + su = su + se - sv by ring]
        _ = scU (wv * wu⁻¹) * N ^ (sv - su) * (scU (wu * e.weight * wv⁻¹) * N ^ (su + se - sv)) := by
            rw [hL1]
        _ = (scU (wv * wu⁻¹) * scU (wu * e.weight * wv⁻¹)) * (N ^ (sv - su) * N ^ (su + se - sv)) := by
            calc _ = scU (wv * wu⁻¹) * (N ^ (sv - su) * scU (wu * e.weight * wv⁻¹)) * N ^ (su + se - sv) := by
                    simp only [mul_assoc]
              _ = scU (wv * wu⁻¹) * (scU (wu * e.weight * wv⁻¹) * N ^ (sv - su)) * N ^ (su + se - sv) := by
                    rw [← hScComm (wu * e.weight * wv⁻¹)]
              _ = _ := by simp only [mul_assoc]
        _ = scU e.weight * N ^ se := by
            rw [← hScMulU, ← zpow_add,
                show sv - su + (su + se - sv) = se by ring,
                show wv * wu⁻¹ * (wu * e.weight * wv⁻¹) = e.weight by
                  calc wv * wu⁻¹ * (wu * e.weight * wv⁻¹)
                      = wv * (wu⁻¹ * wu) * e.weight * wv⁻¹ := by simp only [mul_assoc]
                    _ = wv * e.weight * wv⁻¹ := by rw [inv_mul_cancel, mul_one]
                    _ = e.weight * (wv * wv⁻¹) := by rw [mul_comm wv e.weight, mul_assoc]
                    _ = e.weight := by rw [mul_inv_cancel, mul_one]]
    have hValEq := congrArg Units.val hUnitEq
    rw [Units.val_mul (Q v * M ^ arcSeam e.arc) (Q u)⁻¹,
        Units.val_mul (Q v) (M ^ arcSeam e.arc),
        Units.val_mul (scU e.weight) (N ^ arcSeam e.arc), hScMul] at hValEq
    -- Match `if L ≤ u.val + e.arc.len then M else 1` with `(M ^ (arcSeam e.arc))`!
    by_cases hWrap : L ≤ u.val + e.arc.len
    · have hSeam1 : arcSeam e.arc = 1 := by simp [arcSeam, hWrap, u]
      rw [hSeam1, zpow_one, zpow_one] at hValEq
      simpa [hWrap, u, v, OpenArc.arcEnd] using hValEq
    · have hSeam0 : arcSeam e.arc = 0 := by simp [arcSeam, hWrap, u]
      rw [hSeam0, zpow_zero, zpow_zero, Units.val_one] at hValEq
      simpa [hWrap, u, v, OpenArc.arcEnd] using hValEq
  · -- World-0 full trace = `M.trace`!
    rw [evalFullTNK_mkCycleMatTN hL S₀, hProd0 0 L le_rfl]
    simp only [Fin.val_zero, zero_add, le_refl, ↓reduceIte, finNat_self, add_zero]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  · -- World-1 full trace = `N.trace`!
    rw [evalFullTNK_mkCycleMatTN hL S₁, hProd1 0 L le_rfl]
    simp only [Fin.val_zero, zero_add, le_refl, ↓reduceIte]

/-- **MASTER WEIGHTED-CYCLE EQUAL-TRACE THEOREM (`weightedCycle_equalTrace_dim2`):**
For `3 ≤ L ≤ 4` and any field `K` with `HasCubeRoots23 K` (in particular `ℝ` and `ℂ`), if a cycle
pair `(T₀, T₁)` on `C_L` satisfies `arcs` and has equal nonzero full trace, then there exist
`d ∈ {1, 2}` and `d`-dimensional cycle tensors `T₀', T₁'` satisfying ALL `arcs` with equal
nonzero full trace! -/
private theorem weightedCycle_equalTrace_dim2 {K : Type} [Field K] [HasCubeRoots23 K]
    {L : ℕ} [NeZero L] (hL3 : 3 ≤ L) (hL4 : L ≤ 4)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e))
    (arcs : List (WeightedArc L K))
    (hSat : SatisfiesWeightedArcs (by omega : 2 ≤ L) T₀ T₁ arcs)
    (hTrEq : evalFullTNK (cycleInc L) T₀ ∅ emptyLegAssign =
             evalFullTNK (cycleInc L) T₁ ∅ emptyLegAssign)
    (hTrNe : evalFullTNK (cycleInc L) T₀ ∅ emptyLegAssign ≠ 0) :
    ∃ (d : ℕ) (_ : d ≤ 2)
      (T₀' T₁' : ∀ e : Fin L, HNTensorK K (fun _ => Fin d) (cycleInc L e)),
      SatisfiesWeightedArcs (by omega : 2 ≤ L) T₀' T₁' arcs ∧
      evalFullTNK (cycleInc L) T₀' ∅ emptyLegAssign =
        evalFullTNK (cycleInc L) T₁' ∅ emptyLegAssign ∧
      evalFullTNK (cycleInc L) T₀' ∅ emptyLegAssign ≠ 0 := by
  have hL2 : 2 ≤ L := by omega
  -- Helper: from Test 1, any two closed walks in the same component with the SAME `walkSeam` have equal `walkWeight`!
  have hWeightDet : ∀ (u : Fin L) (W₁ W₂ : List (SignedStep L K)),
      ValidWalk arcs u u W₁ → ValidWalk arcs u u W₂ → walkSeam W₁ = walkSeam W₂ →
      walkWeight W₁ = walkWeight W₂ := by
    intro u W₁ W₂ hW₁ hW₂ hS
    have hLoop : ValidWalk arcs u u (W₁ ++ walkReverse W₂) :=
      validWalk_append hW₁ (validWalk_reverse hW₂)
    have hZ : walkHeight (W₁ ++ walkReverse W₂) = 0 := by
      rw [validWalk_closed_height hLoop, walkSeam_append, walkSeam_reverse, hS]; ring
    have h1 := weightedCycle_zeroWinding_weight_one hL2 T₀ T₁ arcs hSat hTrNe hLoop hZ
    rw [walkWeight_append, walkWeight_reverse] at h1
    exact eq_of_mul_inv_eq_one h1
  -- And on any walk `W` with `walkSeam W = 1`, Test 2 gives `walkWeight W = 1`!
  have hWind1One : ∀ (u : Fin L) (W : List (SignedStep L K)),
      ValidWalk arcs u u W → walkSeam W = 1 → walkWeight W = 1 := by
    intro u W hW hS
    have hH : walkHeight W = (L : ℤ) := by rw [validWalk_closed_height hW, hS, mul_one]
    have hTr := weightedCycle_unitWinding_traceRatio hL2 T₀ T₁ arcs hSat hW hH
    rw [hTrEq] at hTr
    have hTr1Ne : evalFullTNK (cycleInc L) T₁ ∅ emptyLegAssign ≠ 0 := hTrEq ▸ hTrNe
    have hEq1 : (walkWeight W : K) = 1 := by
      apply mul_right_cancel₀ hTr1Ne
      rw [one_mul]; exact hTr.symm
    exact Units.ext hEq1
  -- Case split: is there ANY cut `u` with `2 ≤ windingGcd arcs u`?
  by_cases hExGt1 : ∃ u : Fin L, 2 ≤ windingGcd arcs u
  · rcases hExGt1 with ⟨u₀, hu₀⟩
    rcases shortCycle_gt_one_unique_and_two_or_three hL2 hL4 arcs u₀ hu₀ with ⟨hg23, hOther0⟩
    -- Pick a generator closed walk `Wg` at `u₀` with `walkSeam Wg = windingGcd arcs u₀`!
    rcases windingGcd_mem arcs u₀ with ⟨Wg, hWg, hWgSeam⟩
    let γ : Kˣ := walkWeight Wg
    let g : ℕ := windingGcd arcs u₀
    -- Show that for EVERY closed walk `W` at ANY cut `v`:
    -- if `InSameComp arcs u₀ v`, then `walkSeam W = q * g` and `walkWeight W = γ ^ q`;
    -- otherwise `walkSeam W = 0` and `walkWeight W = 1`!
    have hLoopChar : ∀ (v : Fin L) (W : List (SignedStep L K)), ValidWalk arcs v v W →
        ∃ q : ℤ, walkSeam W = q * (g : ℤ) ∧ walkWeight W = γ ^ q := by
      intro v W hW
      by_cases hSame : InSameComp arcs u₀ v
      · rcases hSame with ⟨P, hP⟩
        let W' := P ++ W ++ walkReverse P
        have hW' : ValidWalk arcs u₀ u₀ W' :=
          validWalk_append (validWalk_append hP hW) (validWalk_reverse hP)
        have hSeamEq : walkSeam W' = walkSeam W := by
          dsimp [W']; rw [walkSeam_append, walkSeam_append, walkSeam_reverse]; ring
        have hWeightEq : walkWeight W' = walkWeight W := by
          dsimp [W']; rw [walkWeight_append, walkWeight_append, walkWeight_reverse]
          rw [mul_assoc, mul_comm (walkWeight W), ← mul_assoc, mul_inv_cancel, one_mul]
        have hDvd : (g : ℤ) ∣ walkSeam W' := windingGcd_dvd arcs u₀ ⟨W', hW', rfl⟩
        rcases hDvd with ⟨q, hq⟩
        -- Build a closed walk at `u₀` with seam `q * g` and weight `γ ^ q` by repeating `Wg`!
        have hRep : ∀ n : ℕ, ∃ Wn : List (SignedStep L K),
            ValidWalk arcs u₀ u₀ Wn ∧ walkSeam Wn = (n : ℤ) * (g : ℤ) ∧ walkWeight Wn = γ ^ n := by
          intro n; induction n with
          | zero => exact ⟨[], ValidWalk.nil u₀, by simp [walkSeam], by simp [walkWeight]⟩
          | succ n ihn =>
            rcases ihn with ⟨Wn, hWn, hSn, hWeightn⟩
            refine ⟨Wn ++ Wg, validWalk_append hWn hWg, ?_, ?_⟩
            · rw [walkSeam_append, hSn, hWgSeam]; push_cast; ring
            · rw [walkWeight_append, hWeightn, pow_succ]
        have hRepZ : ∀ z : ℤ, ∃ Wz : List (SignedStep L K),
            ValidWalk arcs u₀ u₀ Wz ∧ walkSeam Wz = z * (g : ℤ) ∧ walkWeight Wz = γ ^ z := by
          intro z
          cases z with
          | ofNat n =>
            rcases hRep n with ⟨Wn, hWn, hSn, hWeightn⟩
            exact ⟨Wn, hWn, hSn, by simpa using hWeightn⟩
          | negSucc n =>
            rcases hRep (n + 1) with ⟨Wn, hWn, hSn, hWeightn⟩
            refine ⟨walkReverse Wn, validWalk_reverse hWn, ?_, ?_⟩
            · rw [walkSeam_reverse, hSn]; simp [Int.negSucc_eq]; ring
            · rw [walkWeight_reverse, hWeightn]; simp [zpow_negSucc]
        rcases hRepZ q with ⟨Wq, hWq, hSq, hWeightq⟩
        have hWMatch : walkWeight W' = γ ^ q :=
          (hWeightDet u₀ W' Wq hW' hWq (by rw [hq, hSq, mul_comm])).trans hWeightq
        exact ⟨q, by rw [← hSeamEq, hq, mul_comm], hWeightEq.symm.trans hWMatch⟩
      · have hv0 : windingGcd arcs v = 0 := hOther0 v hSame
        have hDvd := windingGcd_dvd arcs v ⟨W, hW, rfl⟩
        rw [hv0] at hDvd
        have hS0 : walkSeam W = 0 := zero_dvd_iff.mp hDvd
        have hH0 : walkHeight W = 0 := by rw [validWalk_closed_height hW, hS0, mul_zero]
        have hW1 := weightedCycle_zeroWinding_weight_one hL2 T₀ T₁ arcs hSat hTrNe hW hH0
        exact ⟨0, by simp [hS0], by simp [hW1]⟩
    -- Subcase `γ = 1` → `d = 1` (`M = N = 1`)!
    by_cases hγ1 : γ = 1
    · rcases weightedCycle_integrate (d := 1) hL2 1 1 rfl arcs (fun v W hW => by
          rcases hLoopChar v W hW with ⟨q, _, hWq⟩
          simp [hWq, hγ1]) with
        ⟨T₀', T₁', hSat', hT0', hT1'⟩
      refine ⟨1, by omega, T₀', T₁', hSat', hT0'.trans hT1'.symm, ?_⟩
      rw [hT0']; simp [Matrix.trace]
    · -- Subcase `γ ≠ 1`: use `exists_dim2_root_matrices_g2` or `exists_dim2_root_matrices_g3`!
      have hMatEx : ∃ M N : (Matrix (Fin 2) (Fin 2) K)ˣ,
          M * N = N * M ∧
          (M : Matrix (Fin 2) (Fin 2) K).trace = (N : Matrix (Fin 2) (Fin 2) K).trace ∧
          (N : Matrix (Fin 2) (Fin 2) K).trace ≠ 0 ∧
          (M ^ g : Matrix (Fin 2) (Fin 2) K) = (γ : K) • (N ^ g : Matrix (Fin 2) (Fin 2) K) := by
        rcases hg23 with hg2 | hg3
        · simpa [g, hg2] using exists_dim2_root_matrices_g2 HasCubeRoots23.two_ne_zero γ hγ1
        · simpa [g, hg3] using exists_dim2_root_matrices_g3 γ hγ1
      rcases hMatEx with ⟨M, N, hComm, hTrMN, hTrNNe, hPowG⟩
      -- Lift `M^g = γ • N^g` to `M^(q*g) = γ^q • N^(q*g)` for all `q : ℤ`!
      let scU (c : Kˣ) : (Matrix (Fin 2) (Fin 2) K)ˣ :=
        ⟨(c : K) • 1, ((c⁻¹ : Kˣ) : K) • 1,
         by rw [smul_mul_smul_comm, mul_one, Units.val_inv_eq_inv_val, mul_inv_cancel₀ c.ne_zero, one_smul],
         by rw [smul_mul_smul_comm, mul_one, Units.val_inv_eq_inv_val, inv_mul_cancel₀ c.ne_zero, one_smul]⟩
      have hScPow : ∀ (q : ℤ), (scU γ) ^ q = scU (γ ^ q) := by
        intro q
        have hHom : ∀ a b : Kˣ, scU (a * b) = scU a * scU b := fun a b => by
          apply Units.ext; change ((a * b : Kˣ) : K) • 1 = ((a : K) • 1) * ((b : K) • 1)
          rw [smul_mul_smul_comm, mul_one, Units.val_mul]
        let f : Kˣ →* (Matrix (Fin 2) (Fin 2) K)ˣ :=
          ⟨⟨scU, by apply Units.ext; simp [scU]⟩, hHom⟩
        exact (map_zpow f γ q).symm
      have hUnitG : M ^ (g : ℤ) = scU γ * N ^ (g : ℤ) := by
        apply Units.ext
        rw [zpow_natCast, zpow_natCast, Units.val_mul]
        change (M ^ g : Matrix (Fin 2) (Fin 2) K) = ((γ : K) • 1) * (N ^ g : Matrix (Fin 2) (Fin 2) K)
        rw [smul_mul_assoc, Matrix.one_mul]; exact hPowG
      have hScCommN : scU γ * N ^ (g : ℤ) = N ^ (g : ℤ) * scU γ := by
        apply Units.ext
        change ((γ : K) • 1) * _ = _ * ((γ : K) • 1)
        rw [smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one]
      have hMulZpow : ∀ (X Y : (Matrix (Fin 2) (Fin 2) K)ˣ), X * Y = Y * X →
          ∀ z : ℤ, (X * Y) ^ z = X ^ z * Y ^ z := by
        intro X Y hXY z
        have hCommInv : ∀ (A B : (Matrix (Fin 2) (Fin 2) K)ˣ), A * B = B * A → A * B⁻¹ = B⁻¹ * A := by
          intro A B hAB
          calc A * B⁻¹ = B⁻¹ * (B * A) * B⁻¹ := by rw [← mul_assoc, inv_mul_cancel, one_mul]
            _ = B⁻¹ * (A * B) * B⁻¹ := by rw [hAB]
            _ = B⁻¹ * A := by rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
        have hCommPow : ∀ (A B : (Matrix (Fin 2) (Fin 2) K)ˣ), A * B = B * A → ∀ k : ℤ, A * B ^ k = B ^ k * A := by
          intro A B hAB k; induction k using Int.induction_on with
          | zero => simp
          | succ n ih => rw [zpow_add, zpow_one, ← mul_assoc, ih, mul_assoc, hAB, ← mul_assoc]
          | pred n ih => rw [sub_eq_add_neg, zpow_add, zpow_neg_one, ← mul_assoc, ih, mul_assoc, hCommInv A B hAB, ← mul_assoc]
        induction z using Int.induction_on with
        | zero => simp
        | succ n ih =>
          rw [zpow_add, zpow_one, ih, zpow_add, zpow_one, zpow_add, zpow_one]
          calc X ^ (n : ℤ) * Y ^ (n : ℤ) * (X * Y)
              = X ^ (n : ℤ) * (Y ^ (n : ℤ) * X) * Y := by simp only [mul_assoc]
            _ = X ^ (n : ℤ) * (X * Y ^ (n : ℤ)) * Y := by rw [(hCommPow X Y hXY n).symm]
            _ = X ^ (n : ℤ) * X * (Y ^ (n : ℤ) * Y) := by simp only [mul_assoc]
        | pred n ih =>
          rw [sub_eq_add_neg, zpow_add, zpow_neg_one, ih, zpow_add, zpow_neg_one, zpow_add, zpow_neg_one, mul_inv_rev]
          have hInvComm : X⁻¹ * Y⁻¹ = Y⁻¹ * X⁻¹ := by
            have := hCommInv X⁻¹ Y (hCommInv Y X hXY.symm).symm; exact this
          have hYXi : Y ^ (-(n : ℤ)) * X⁻¹ = X⁻¹ * Y ^ (-(n : ℤ)) :=
            (hCommPow X⁻¹ Y (hCommInv Y X hXY.symm).symm (-(n : ℤ))).symm
          calc X ^ (-(n : ℤ)) * Y ^ (-(n : ℤ)) * (Y⁻¹ * X⁻¹)
              = X ^ (-(n : ℤ)) * Y ^ (-(n : ℤ)) * (X⁻¹ * Y⁻¹) := by rw [hInvComm]
            _ = X ^ (-(n : ℤ)) * (Y ^ (-(n : ℤ)) * X⁻¹) * Y⁻¹ := by simp only [mul_assoc]
            _ = X ^ (-(n : ℤ)) * (X⁻¹ * Y ^ (-(n : ℤ))) * Y⁻¹ := by rw [hYXi]
            _ = X ^ (-(n : ℤ)) * X⁻¹ * (Y ^ (-(n : ℤ)) * Y⁻¹) := by simp only [mul_assoc]
      have hLoopMN : ∀ (v : Fin L) (W : List (SignedStep L K)), ValidWalk arcs v v W →
          ((M ^ (walkSeam W) : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) =
            (walkWeight W : K) • ((N ^ (walkSeam W) : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) := by
        intro v W hW
        rcases hLoopChar v W hW with ⟨q, hSq, hWq⟩
        rw [hSq, hWq, mul_comm q (g : ℤ), zpow_mul, zpow_mul, hUnitG,
            hMulZpow _ _ hScCommN q, hScPow q, Units.val_mul]
        change (((γ ^ q : Kˣ) : K) • 1) * _ = _
        rw [smul_mul_assoc, Matrix.one_mul]
      rcases weightedCycle_integrate hL2 M N hComm arcs hLoopMN with ⟨T₀', T₁', hSat', hT0', hT1'⟩
      exact ⟨2, le_rfl, T₀', T₁', hSat', by rw [hT0', hT1', hTrMN], by rw [hT0', hTrMN]; exact hTrNNe⟩
  · -- No cut has `windingGcd ≥ 2`: every cut has `windingGcd ∈ {0, 1}`, so EVERY closed walk has weight `1`!
    push Not at hExGt1
    have hAllOne : ∀ (v : Fin L) (W : List (SignedStep L K)), ValidWalk arcs v v W →
        walkWeight W = 1 := by
      intro v W hW
      have hvLe1 : windingGcd arcs v ≤ 1 := Nat.lt_succ_iff.mp (hExGt1 v)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hvLe1 with hv0 | hv1
      · have hDvd := windingGcd_dvd arcs v ⟨W, hW, rfl⟩
        rw [hv0] at hDvd
        have hS0 : walkSeam W = 0 := zero_dvd_iff.mp hDvd
        have hH0 : walkHeight W = 0 := by rw [validWalk_closed_height hW, hS0, mul_zero]
        exact weightedCycle_zeroWinding_weight_one hL2 T₀ T₁ arcs hSat hTrNe hW hH0
      · -- `windingGcd arcs v = 1`: pick a winding-1 walk `W1` at `v` (weight `1` by Test 2!),
        -- repeat it `walkSeam W` times to get a walk with weight `1`, compare via `hWeightDet`!
        rcases windingGcd_mem arcs v with ⟨W1, hW1, hS1⟩
        rw [hv1] at hS1
        have hW1One : walkWeight W1 = 1 := hWind1One v W1 hW1 (by simpa using hS1)
        have hRep : ∀ n : ℕ, ∃ Wn : List (SignedStep L K),
            ValidWalk arcs v v Wn ∧ walkSeam Wn = (n : ℤ) ∧ walkWeight Wn = 1 := by
          intro n; induction n with
          | zero => exact ⟨[], ValidWalk.nil v, rfl, rfl⟩
          | succ n ihn =>
            rcases ihn with ⟨Wn, hWn, hSn, hWeightn⟩
            refine ⟨Wn ++ W1, validWalk_append hWn hW1, ?_, ?_⟩
            · rw [walkSeam_append, hSn, hS1]; push_cast; ring
            · rw [walkWeight_append, hWeightn, hW1One, mul_one]
        have hRepZ : ∀ z : ℤ, ∃ Wz : List (SignedStep L K),
            ValidWalk arcs v v Wz ∧ walkSeam Wz = z ∧ walkWeight Wz = 1 := by
          intro z; cases z with
          | ofNat n => exact hRep n
          | negSucc n =>
            rcases hRep (n + 1) with ⟨Wn, hWn, hSn, hWeightn⟩
            refine ⟨walkReverse Wn, validWalk_reverse hWn, ?_, ?_⟩
            · rw [walkSeam_reverse, hSn]; simp [Int.negSucc_eq]
            · rw [walkWeight_reverse, hWeightn, inv_one]
        rcases hRepZ (walkSeam W) with ⟨Wz, hWz, hSz, hWeightz⟩
        exact (hWeightDet v W Wz hW hWz hSz.symm).trans hWeightz
    rcases weightedCycle_integrate (d := 1) hL2 1 1 rfl arcs (fun v W hW => by
        simp [hAllOne v W hW]) with
      ⟨T₀', T₁', hSat', hT0', hT1'⟩
    refine ⟨1, by omega, T₀', T₁', hSat', hT0'.trans hT1'.symm, ?_⟩
    rw [hT0']; simp [Matrix.trace]

/-- **MASTER WEIGHTED-CYCLE FREE-TRACE THEOREM (`weightedCycle_freeTrace_dim2`):**
For `3 ≤ L ≤ 4` and any field `K` with `2 ≠ 0` and `3 ≠ 0`:
Suppose `(T₀, T₁)` on `C_L` satisfies `arcs` and `evalFullTNK T₀ ≠ r * evalFullTNK T₁` for some `r : Kˣ`.
Then EITHER:
- (a) There exist `d ≤ 2` and `d`-dimensional cycle tensors `T₀', T₁'` satisfying ALL `arcs`
  with ALL WEIGHTS SET TO `1` (`e ↦ ⟨e.arc, 1⟩`), and `evalFullTNK T₀' ≠ evalFullTNK T₁'`; OR
- (b) There exist `1`-dimensional cycle tensors `T₀', T₁'` satisfying ALL `arcs` with their
  ORIGINAL weights, and `evalFullTNK T₀' ≠ r * evalFullTNK T₁'`! -/
private theorem weightedCycle_freeTrace_dim2 {K : Type} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {L : ℕ} [NeZero L] (hL3 : 3 ≤ L) (hL4 : L ≤ 4)
    {Dom : Fin L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e : Fin L, HNTensorK K Dom (cycleInc L e))
    (arcs : List (WeightedArc L K))
    (hSat : SatisfiesWeightedArcs (by omega : 2 ≤ L) T₀ T₁ arcs)
    (r : Kˣ)
    (hSep : evalFullTNK (cycleInc L) T₀ ∅ emptyLegAssign ≠
            (r : K) * evalFullTNK (cycleInc L) T₁ ∅ emptyLegAssign) :
    (∃ (d : ℕ) (_ : d ≤ 2)
        (T₀' T₁' : ∀ e : Fin L, HNTensorK K (fun _ => Fin d) (cycleInc L e)),
        SatisfiesWeightedArcs (by omega : 2 ≤ L) T₀' T₁' (arcs.map (fun e => ⟨e.arc, 1⟩)) ∧
        evalFullTNK (cycleInc L) T₀' ∅ emptyLegAssign ≠
          evalFullTNK (cycleInc L) T₁' ∅ emptyLegAssign) ∨
    (∃ (T₀' T₁' : ∀ e : Fin L, HNTensorK K (fun _ => Fin 1) (cycleInc L e)),
        SatisfiesWeightedArcs (by omega : 2 ≤ L) T₀' T₁' arcs ∧
        evalFullTNK (cycleInc L) T₀' ∅ emptyLegAssign ≠
          (r : K) * evalFullTNK (cycleInc L) T₁' ∅ emptyLegAssign) := by
  have hL2 : 2 ≤ L := by omega
  let arcs1 : List (WeightedArc L K) := arcs.map (fun e => ⟨e.arc, 1⟩)
  -- Check whether ANY cut `u` has `windingGcd arcs u = 1`!
  by_cases hEx1 : ∃ u : Fin L, windingGcd arcs u = 1
  · -- Case (b): Some component has `windingGcd = 1`!
    -- Then NO component can have `windingGcd ≥ 2` (by `shortCycle_gt_one_unique_and_two_or_three`),
    -- and every `windingGcd = 1` walk gives `t₀ = u * t₁` for the SAME ratio `u : Kˣ` with `u ≠ r`!
    right
    rcases hEx1 with ⟨u₀, hu₀⟩
    rcases windingGcd_mem arcs u₀ with ⟨W₀, hW₀, hS₀⟩
    rw [hu₀] at hS₀
    have hH₀ : walkHeight W₀ = (L : ℤ) := by rw [validWalk_closed_height hW₀, hS₀]; simp
    have hRatio0 := weightedCycle_unitWinding_traceRatio hL2 T₀ T₁ arcs hSat hW₀ hH₀
    let uVal : Kˣ := walkWeight W₀
    have hTr1Ne : evalFullTNK (cycleInc L) T₁ ∅ emptyLegAssign ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hRatio0 hSep; exact hSep hRatio0
    have hTr0Ne : evalFullTNK (cycleInc L) T₀ ∅ emptyLegAssign ≠ 0 := by
      rw [hRatio0]; exact mul_ne_zero uVal.ne_zero hTr1Ne
    have huNeR : (uVal : K) ≠ (r : K) := by
      intro hEq; apply hSep; rw [hRatio0, hEq]
    -- Show EVERY closed walk `W` at ANY cut `v` has `walkWeight W = uVal ^ (walkSeam W)`!
    have hWeightDet : ∀ (v : Fin L) (W₁ W₂ : List (SignedStep L K)),
        ValidWalk arcs v v W₁ → ValidWalk arcs v v W₂ → walkSeam W₁ = walkSeam W₂ →
        walkWeight W₁ = walkWeight W₂ := by
      intro v W₁ W₂ hW₁ hW₂ hS
      have hLoop := validWalk_append hW₁ (validWalk_reverse hW₂)
      have hZ : walkHeight (W₁ ++ walkReverse W₂) = 0 := by
        rw [validWalk_closed_height hLoop, walkSeam_append, walkSeam_reverse, hS]; ring
      have h1 := weightedCycle_zeroWinding_weight_one hL2 T₀ T₁ arcs hSat hTr0Ne hLoop hZ
      rw [walkWeight_append, walkWeight_reverse] at h1
      exact eq_of_mul_inv_eq_one h1
    have hAllLoop : ∀ (v : Fin L) (W : List (SignedStep L K)), ValidWalk arcs v v W →
        walkWeight W = uVal ^ (walkSeam W) := by
      intro v W hW
      have hvLe1 : windingGcd arcs v ≤ 1 := by
        by_contra hgt; push Not at hgt
        rcases shortCycle_gt_one_unique_and_two_or_three hL2 hL4 arcs v hgt with ⟨_, hOther0⟩
        by_cases hSame : InSameComp arcs v u₀
        · have hEq := windingGcd_eq_of_sameComp hSame; omega
        · have := hOther0 u₀ hSame; omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hvLe1 with hv0 | hv1
      · have hDvd := windingGcd_dvd arcs v ⟨W, hW, rfl⟩
        rw [hv0] at hDvd
        have hS0 : walkSeam W = 0 := zero_dvd_iff.mp hDvd
        have hH0 : walkHeight W = 0 := by rw [validWalk_closed_height hW, hS0, mul_zero]
        rw [hS0, zpow_zero]
        exact weightedCycle_zeroWinding_weight_one hL2 T₀ T₁ arcs hSat hTr0Ne hW hH0
      · rcases windingGcd_mem arcs v with ⟨W1, hW1, hS1⟩
        rw [hv1] at hS1
        have hH1 : walkHeight W1 = (L : ℤ) := by rw [validWalk_closed_height hW1, hS1]; simp
        have hRat1 := weightedCycle_unitWinding_traceRatio hL2 T₀ T₁ arcs hSat hW1 hH1
        have hW1Eq : walkWeight W1 = uVal := by
          apply Units.ext
          apply mul_right_cancel₀ hTr1Ne
          exact hRat1.symm.trans hRatio0
        have hRep : ∀ n : ℕ, ∃ Wn : List (SignedStep L K),
            ValidWalk arcs v v Wn ∧ walkSeam Wn = (n : ℤ) ∧ walkWeight Wn = uVal ^ n := by
          intro n; induction n with
          | zero => exact ⟨[], ValidWalk.nil v, rfl, (pow_zero uVal).symm⟩
          | succ n ihn =>
            rcases ihn with ⟨Wn, hWn, hSn, hWeightn⟩
            refine ⟨Wn ++ W1, validWalk_append hWn hW1, ?_, ?_⟩
            · rw [walkSeam_append, hSn, hS1]; push_cast; ring
            · rw [walkWeight_append, hWeightn, hW1Eq, pow_succ]
        have hRepZ : ∀ z : ℤ, ∃ Wz : List (SignedStep L K),
            ValidWalk arcs v v Wz ∧ walkSeam Wz = z ∧ walkWeight Wz = uVal ^ z := by
          intro z; cases z with
          | ofNat n => rcases hRep n with ⟨Wn, hWn, hSn, hWeightn⟩; exact ⟨Wn, hWn, hSn, by simpa using hWeightn⟩
          | negSucc n =>
            rcases hRep (n + 1) with ⟨Wn, hWn, hSn, hWeightn⟩
            refine ⟨walkReverse Wn, validWalk_reverse hWn, ?_, ?_⟩
            · rw [walkSeam_reverse, hSn]; simp [Int.negSucc_eq]
            · rw [walkWeight_reverse, hWeightn]; simp [zpow_negSucc]
        rcases hRepZ (walkSeam W) with ⟨Wz, hWz, hSz, hWeightz⟩
        exact (hWeightDet v W Wz hW hWz hSz.symm).trans hWeightz
    -- Integrate with `1 × 1` matrices `M = uVal, N = 1`!
    let Mu : (Matrix (Fin 1) (Fin 1) K)ˣ :=
      ⟨(uVal : K) • 1, ((uVal⁻¹ : Kˣ) : K) • 1,
       by rw [smul_mul_smul_comm, mul_one, Units.val_inv_eq_inv_val, mul_inv_cancel₀ uVal.ne_zero, one_smul],
       by rw [smul_mul_smul_comm, mul_one, Units.val_inv_eq_inv_val, inv_mul_cancel₀ uVal.ne_zero, one_smul]⟩
    have hMuZpow : ∀ z : ℤ, ((Mu ^ z : (Matrix (Fin 1) (Fin 1) K)ˣ) : Matrix (Fin 1) (Fin 1) K) =
        ((uVal ^ z : Kˣ) : K) • (1 : Matrix (Fin 1) (Fin 1) K) := by
      intro z
      let f : Kˣ →* (Matrix (Fin 1) (Fin 1) K)ˣ :=
        ⟨⟨fun c => ⟨(c : K) • 1, ((c⁻¹ : Kˣ) : K) • 1,
          by rw [smul_mul_smul_comm, mul_one, Units.val_inv_eq_inv_val, mul_inv_cancel₀ c.ne_zero, one_smul],
          by rw [smul_mul_smul_comm, mul_one, Units.val_inv_eq_inv_val, inv_mul_cancel₀ c.ne_zero, one_smul]⟩,
          by apply Units.ext; simp⟩,
         fun a b => by apply Units.ext; change ((a * b : Kˣ) : K) • 1 = ((a : K) • 1) * ((b : K) • 1); rw [smul_mul_smul_comm, mul_one, Units.val_mul]⟩
      have hz := congrArg Units.val (map_zpow f uVal z)
      exact hz.symm
    rcases weightedCycle_integrate (d := 1) hL2 Mu 1 (by simp) arcs (fun v W hW => by
        rw [hMuZpow, hAllLoop v W hW, one_zpow, Units.val_one]) with ⟨T₀', T₁', hSat', hT0', hT1'⟩
    refine ⟨T₀', T₁', hSat', ?_⟩
    rw [hT0', hT1']
    change (((uVal : K) • (1 : Matrix (Fin 1) (Fin 1) K)).trace) ≠
      (r : K) * (1 : Matrix (Fin 1) (Fin 1) K).trace
    simpa [Matrix.trace] using huNeR
  · -- Case (a): NO cut has `windingGcd = 1`! Set all weights to `1` (`arcs1`)!
    left
    push Not at hEx1
    -- Helper: every closed walk in `arcs1` lifts to a closed walk in `arcs` with the EXACT same `walkSeam`!
    have hWalkLift : ∀ {v₁ v₂ : Fin L} {W1 : List (SignedStep L K)},
        ValidWalk arcs1 v₁ v₂ W1 →
        ∃ W : List (SignedStep L K), ValidWalk arcs v₁ v₂ W ∧ walkSeam W = walkSeam W1 := by
      intro v₁ v₂ W1 hW1
      induction hW1 with
      | nil v => exact ⟨[], ValidWalk.nil v, rfl⟩
      | @cons _ _ _ s _ hs hsrc hdst _ ih =>
        rcases s with ⟨e1, dir⟩
        rcases List.mem_map.mp hs with ⟨e, he, hEq⟩
        subst hEq
        rcases ih with ⟨W, hW, hS⟩
        refine ⟨(e, dir) :: W, ValidWalk.cons he ?_ ?_ hW, ?_⟩
        · cases dir <;> exact hsrc
        · cases dir <;> exact hdst
        · cases dir <;> simp [walkSeam, stepSeam, hS]
    have hAllWeight1 : ∀ {v₁ v₂ : Fin L} {W1 : List (SignedStep L K)},
        ValidWalk arcs1 v₁ v₂ W1 → walkWeight W1 = 1 := by
      intro v₁ v₂ W1 hW1
      induction hW1 with
      | nil _ => rfl
      | @cons _ _ _ s _ hs _ _ _ ih =>
        rcases s with ⟨e1, dir⟩
        rcases List.mem_map.mp hs with ⟨e, _, hEq⟩
        subst hEq
        cases dir <;> simp [walkWeight, stepWeight, ih]
    by_cases hExGt1 : ∃ u : Fin L, 2 ≤ windingGcd arcs u
    · rcases hExGt1 with ⟨u₀, hu₀⟩
      rcases shortCycle_gt_one_unique_and_two_or_three hL2 hL4 arcs u₀ hu₀ with ⟨hg23, hOther0⟩
      let g := windingGcd arcs u₀
      rcases exists_dim2_torsion_matrix h2 h3 hg23 with ⟨M, hMg, hTrNe⟩
      have hMgU : M ^ (g : ℤ) = 1 := by
        apply Units.ext; rw [zpow_natCast]; exact hMg
      rcases weightedCycle_integrate (d := 2) hL2 M 1 (by simp) arcs1 (fun v W1 hW1 => by
          rw [hAllWeight1 hW1, one_zpow, Units.val_one, one_smul]
          rcases hWalkLift hW1 with ⟨W, hW, hS⟩
          rw [← hS]
          by_cases hSame : InSameComp arcs u₀ v
          · have hDvd : (g : ℤ) ∣ walkSeam W := by
              rw [show g = windingGcd arcs v from windingGcd_eq_of_sameComp hSame]
              exact windingGcd_dvd arcs v ⟨W, hW, rfl⟩
            rcases hDvd with ⟨q, hq⟩
            rw [hq, zpow_mul, hMgU, one_zpow]
          · have hv0 : windingGcd arcs v = 0 := hOther0 v hSame
            have hDvd := windingGcd_dvd arcs v ⟨W, hW, rfl⟩
            rw [hv0] at hDvd
            have hS0 : walkSeam W = 0 := zero_dvd_iff.mp hDvd
            rw [hS0, zpow_zero]) with ⟨T₀', T₁', hSat', hT0', hT1'⟩
      exact ⟨2, le_rfl, T₀', T₁', hSat', by rw [hT0', hT1']; exact hTrNe⟩
    · -- ALL cuts have `windingGcd = 0`: every closed walk has `walkSeam = 0`! Use `d = 1` with `M = 2, N = 1`!
      push Not at hExGt1
      let u2 : Kˣ := Units.mk0 (2 : K) h2
      let M2 : (Matrix (Fin 1) (Fin 1) K)ˣ :=
        ⟨(2 : K) • 1, ((u2⁻¹ : Kˣ) : K) • 1,
         by rw [smul_mul_smul_comm, mul_one, Units.val_inv_eq_inv_val]; simp [u2, mul_inv_cancel₀ h2],
         by rw [smul_mul_smul_comm, mul_one, Units.val_inv_eq_inv_val]; simp [u2, inv_mul_cancel₀ h2]⟩
      rcases weightedCycle_integrate (d := 1) hL2 M2 1 (by simp) arcs1 (fun v W1 hW1 => by
          rw [hAllWeight1 hW1, Units.val_one, one_smul]
          rcases hWalkLift hW1 with ⟨W, hW, hS⟩
          have hv0 : windingGcd arcs v = 0 := by
            have h1 := hEx1 v; have h2' := hExGt1 v; omega
          have hDvd := windingGcd_dvd arcs v ⟨W, hW, rfl⟩
          rw [hv0] at hDvd
          have hS0 : walkSeam W1 = 0 := hS.symm.trans (zero_dvd_iff.mp hDvd)
          rw [hS0, zpow_zero, zpow_zero]) with ⟨T₀', T₁', hSat', hT0', hT1'⟩
      refine ⟨1, by omega, T₀', T₁', hSat', ?_⟩
      rw [hT0', hT1']
      change ((2 : K) • (1 : Matrix (Fin 1) (Fin 1) K)).trace ≠ (1 : Matrix (Fin 1) (Fin 1) K).trace
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]
      intro h; have : (1 : K) = 0 := by linear_combination h
      exact one_ne_zero this

end Part4bShortCycleAndIntegrate

/-! ### 4c. Mixed `Θ(2,2,2)` Scalar / Proportional Rank-1 Arm `d = 2` Reduction & Sharp Witness (`15b-mixed.md`) -/

section Part4cMixedTheta222

/-- Site embedding of the complementary 4-cycle `H-a-K-b` (`0,1,2,3`) into `theta222Inc` (`0,2,1,3`). -/
private def c4ToTheta : Fin 4 → Fin 5
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 3

/-- Leg embedding of the complementary 4-cycle (`0,1,2,3`) into `theta222Inc` (`1,0,3,4`). -/
private def c4LegToTheta : Fin 4 → Fin 6
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 4

private def pullThetaToC4 (A : Finset (Fin 5)) : Finset (Fin 4) :=
  Finset.univ.filter (fun i : Fin 4 => c4ToTheta i ∈ A)

private lemma mem_c4_inc_iff (i l : Fin 4) :
    l ∈ cycleInc 4 i ↔ c4LegToTheta l ∈ theta222Inc (c4ToTheta i) := by
  fin_cases i <;> fin_cases l <;> decide

private lemma c4LegToTheta_ne_c (l : Fin 4) : c4LegToTheta l ≠ 2 ∧ c4LegToTheta l ≠ 5 := by
  fin_cases l <;> decide

private def thetaLegToC4 : Fin 6 → Fin 4
  | 0 => 1 | 1 => 0 | 3 => 2 | 4 => 3 | _ => 0

@[simp] private lemma thetaLegToC4_0 : thetaLegToC4 0 = 1 := rfl
@[simp] private lemma thetaLegToC4_1 : thetaLegToC4 1 = 0 := rfl
@[simp] private lemma thetaLegToC4_3 : thetaLegToC4 3 = 2 := rfl
@[simp] private lemma thetaLegToC4_4 : thetaLegToC4 4 = 3 := rfl

private lemma c4LegToTheta_thetaLegToC4 (l : Fin 6) (h2 : l ≠ 2) (h5 : l ≠ 5) :
    c4LegToTheta (thetaLegToC4 l) = l := by
  fin_cases l <;> simp_all [c4LegToTheta]

private def thetaSiteToC4 : Fin 5 → Fin 4
  | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | _ => 0

@[simp] private lemma thetaSiteToC4_0 : thetaSiteToC4 0 = 0 := rfl
@[simp] private lemma thetaSiteToC4_1 : thetaSiteToC4 1 = 2 := rfl
@[simp] private lemma thetaSiteToC4_2 : thetaSiteToC4 2 = 1 := rfl
@[simp] private lemma thetaSiteToC4_3 : thetaSiteToC4 3 = 3 := rfl

private lemma c4ToTheta_thetaSiteToC4 (e : Fin 5) (h4 : e ≠ 4) :
    c4ToTheta (thetaSiteToC4 e) = e := by
  fin_cases e <;> simp_all [c4ToTheta]

private lemma theta222Inc_4_eq_5 (l : Fin 6) (hl : l ∈ theta222Inc 4) (h2 : l ≠ 2) : l = 5 := by
  fin_cases l <;> simp_all [theta222Inc]

private lemma c4LegToTheta_mem_theta222Inc_exists (l : Fin 4) (e : Fin 5)
    (he : c4LegToTheta l ∈ theta222Inc e) : ∃ i : Fin 4, c4ToTheta i = e := by
  revert l e he; decide

private lemma theta222_active (l : Fin 6) :
    l ∈ (Finset.univ : Finset (Fin 5)).biUnion theta222Inc := by
  fin_cases l <;> decide

/-- Existence of a separating twin on `theta222Inc` where arm `c` (wires `2` and `5`) is scalar
(`card = 1`). -/
def HasScalarArmTwin (K : Type) [Field K] (P : Finset (Finset (Fin 5))) : Prop :=
  ∃ (Dom : Fin 6 → Type) (_ : ∀ l, Fintype (Dom l)) (_ : ∀ l, DecidableEq (Dom l)),
    Fintype.card (Dom 2) = 1 ∧ Fintype.card (Dom 5) = 1 ∧
    ∃ (T₀ T₁ : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)),
      (∀ A ∈ P, evalSubTNK theta222Inc T₀ A (boundaryLegs theta222Inc A) =
        evalSubTNK theta222Inc T₁ A (boundaryLegs theta222Inc A)) ∧
      evalFullTNK theta222Inc T₀ ∅ ≠ evalFullTNK theta222Inc T₁ ∅

/-- Existence of a separating twin on `theta222Inc` where arm `c` (`site 4`, legs `{2, 5}`) has
proportional rank-1 matrices `T₀ 4 (x, y) = f x * g y` and `T₁ 4 (x, y) = λ * (f x * g y)`. -/
def HasPropRankOneArmTwin (K : Type) [Field K] (P : Finset (Finset (Fin 5))) : Prop :=
  ∃ (Dom : Fin 6 → Type) (_ : ∀ l, Fintype (Dom l)) (_ : ∀ l, DecidableEq (Dom l))
    (T₀ T₁ : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e))
    (f : Dom 2 → K) (g : Dom 5 → K) (c₀ c₁ : K),
    (∀ x : LegAssign Dom (theta222Inc 4),
      T₀ 4 x = c₀ * (f (x ⟨2, by decide⟩) * g (x ⟨5, by decide⟩)) ∧
      T₁ 4 x = c₁ * (f (x ⟨2, by decide⟩) * g (x ⟨5, by decide⟩))) ∧
    (∀ A ∈ P, evalSubTNK theta222Inc T₀ A (boundaryLegs theta222Inc A) =
      evalSubTNK theta222Inc T₁ A (boundaryLegs theta222Inc A)) ∧
    evalFullTNK theta222Inc T₀ ∅ ≠ evalFullTNK theta222Inc T₁ ∅

/-- Project a scalar-arm `theta222Inc` tensor onto `cycleInc 4`. -/
private def projThetaToC4 {K : Type} [Field K] {Dom : Fin 6 → Type}
    (p2 : Dom 2) (p5 : Dom 5)
    (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)) :
    ∀ i : Fin 4, HNTensorK K (fun l => Dom (c4LegToTheta l)) (cycleInc 4 i) := fun i x =>
  T (c4ToTheta i) (fun l =>
    if h2 : l.1 = 2 then h2.symm ▸ p2
    else if h5 : l.1 = 5 then h5.symm ▸ p5
    else
      let l4 : Fin 4 := thetaLegToC4 l.1
      have hEq : c4LegToTheta l4 = l.1 := c4LegToTheta_thetaLegToC4 l.1 h2 h5
      have hMem : l4 ∈ cycleInc 4 i := (mem_c4_inc_iff i l4).mpr (hEq.symm ▸ l.2)
      hEq ▸ x ⟨l4, hMem⟩)

/-- Lift a `cycleInc 4` tensor and a scalar `c : K` to a `theta222Inc` tensor with `PUnit` on legs `2, 5`. -/
private def liftC4ToTheta {K : Type} [Field K] {d : ℕ}
    (T : ∀ i : Fin 4, HNTensorK K (fun _ => Fin d) (cycleInc 4 i)) (c : K) :
    ∀ e : Fin 5, HNTensorK K (fun l : Fin 6 => if l = 2 ∨ l = 5 then PUnit else Fin d) (theta222Inc e) :=
  fun e x =>
    if h4 : e = 4 then c
    else
      let i4 : Fin 4 := thetaSiteToC4 e
      have hEqE : c4ToTheta i4 = e := c4ToTheta_thetaSiteToC4 e h4
      T i4 (fun l =>
        have hNotC : ¬ (c4LegToTheta l.1 = 2 ∨ c4LegToTheta l.1 = 5) := by
          have := c4LegToTheta_ne_c l.1; tauto
        have hMem : c4LegToTheta l.1 ∈ theta222Inc e := hEqE ▸ (mem_c4_inc_iff i4 l.1).mp l.2
        by simpa only [hNotC, ↓reduceIte] using x ⟨c4LegToTheta l.1, hMem⟩)

private lemma projThetaToC4_liftC4ToTheta {K : Type} [Field K] {d : ℕ}
    (C : ∀ i : Fin 4, HNTensorK K (fun _ => Fin d) (cycleInc 4 i)) (c : K) (i : Fin 4) :
    let Dom' : Fin 6 → Type := fun l => if l = 2 ∨ l = 5 then PUnit else Fin d
    projThetaToC4 (Dom := Dom') PUnit.unit PUnit.unit (liftC4ToTheta C c) i =
      fun x => C i (fun l => by
        have hnc : ¬ (c4LegToTheta l.1 = 2 ∨ c4LegToTheta l.1 = 5) :=
          fun h => h.elim (c4LegToTheta_ne_c l.1).1 (c4LegToTheta_ne_c l.1).2
        simpa only [Dom', hnc, ↓reduceIte] using x l) := by
  intro Dom'; funext x
  fin_cases i
  · dsimp only [projThetaToC4, liftC4ToTheta, c4ToTheta]
    simp only [show (0 : Fin 5) ≠ 4 by decide, ↓reduceDIte]
    apply congrArg (C 0); funext ⟨l, hl⟩; fin_cases l <;> simp [c4LegToTheta]
  · dsimp only [projThetaToC4, liftC4ToTheta, c4ToTheta]
    simp only [show (2 : Fin 5) ≠ 4 by decide, ↓reduceDIte]
    apply congrArg (C 1); funext ⟨l, hl⟩; fin_cases l <;> simp [c4LegToTheta]
  · dsimp only [projThetaToC4, liftC4ToTheta, c4ToTheta]
    simp only [show (1 : Fin 5) ≠ 4 by decide, ↓reduceDIte]
    apply congrArg (C 2); funext ⟨l, hl⟩; fin_cases l <;> simp [c4LegToTheta]
  · dsimp only [projThetaToC4, liftC4ToTheta, c4ToTheta]
    simp only [show (3 : Fin 5) ≠ 4 by decide, ↓reduceDIte]
    apply congrArg (C 3); funext ⟨l, hl⟩; fin_cases l <;> simp [c4LegToTheta]

/-- Fundamental contraction identity for scalar-arm `theta222Inc`: every sub-contraction
factors as `(if 4 ∈ A then cVal else 1) * evalSubTNK (cycleInc 4) (projThetaToC4 T) (pullThetaToC4 A)`! -/
private lemma evalSubTNK_theta222_scalarArm {K : Type} [Field K]
    {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (hSub2 : Subsingleton (Dom 2)) (hSub5 : Subsingleton (Dom 5))
    (p2 : Dom 2) (p5 : Dom 5)
    (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e))
    (A : Finset (Fin 5))
    (x : LegAssign Dom (boundaryLegs theta222Inc A)) :
    let A' := pullThetaToC4 A
    let x' : LegAssign (fun l => Dom (c4LegToTheta l)) (boundaryLegs (cycleInc 4) A') := fun l =>
      x ⟨c4LegToTheta l.1, by
        have hl := l.2
        simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        rcases hl with ⟨⟨i, hiA, hli⟩, ⟨j, hjNotA, hlj⟩⟩
        refine ⟨⟨c4ToTheta i, (Finset.mem_filter.mp hiA).2, (mem_c4_inc_iff i l.1).mp hli⟩,
                ⟨c4ToTheta j, fun hIn => hjNotA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIn⟩),
                 (mem_c4_inc_iff j l.1).mp hlj⟩⟩⟩
    evalSubTNK theta222Inc T A (boundaryLegs theta222Inc A) x =
      (if (4 : Fin 5) ∈ A then
        T 4 (fun l => if h2 : l.1 = 2 then h2.symm ▸ p2 else (theta222Inc_4_eq_5 l.1 l.2 h2).symm ▸ p5)
      else 1) *
      evalSubTNK (cycleInc 4) (projThetaToC4 p2 p5 T) A' (boundaryLegs (cycleInc 4) A') x' := by
  intro A' x'
  have hBdryC4 : ∀ l : Fin 4, c4LegToTheta l ∈ boundaryLegs theta222Inc A ↔ l ∈ boundaryLegs (cycleInc 4) A' := by
    intro l
    simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, A', pullThetaToC4]
    constructor
    · rintro ⟨⟨e1, he1, hl1⟩, ⟨e2, he2, hl2⟩⟩
      rcases c4LegToTheta_mem_theta222Inc_exists l e1 hl1 with ⟨i1, rfl⟩
      rcases c4LegToTheta_mem_theta222Inc_exists l e2 hl2 with ⟨i2, rfl⟩
      exact ⟨⟨i1, he1, (mem_c4_inc_iff i1 l).mpr hl1⟩, ⟨i2, he2, (mem_c4_inc_iff i2 l).mpr hl2⟩⟩
    · rintro ⟨⟨i1, hi1, hl1⟩, ⟨i2, hi2, hl2⟩⟩
      exact ⟨⟨c4ToTheta i1, hi1, (mem_c4_inc_iff i1 l).mp hl1⟩,
             ⟨c4ToTheta i2, hi2, (mem_c4_inc_iff i2 l).mp hl2⟩⟩
  have hIntC4 : ∀ l : Fin 4, c4LegToTheta l ∈ A.biUnion theta222Inc \ boundaryLegs theta222Inc A ↔
      l ∈ A'.biUnion (cycleInc 4) \ boundaryLegs (cycleInc 4) A' := by
    intro l
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, hBdryC4, A', pullThetaToC4,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨e, he, hl⟩, hNB⟩
      rcases c4LegToTheta_mem_theta222Inc_exists l e hl with ⟨i, rfl⟩
      exact ⟨⟨i, he, (mem_c4_inc_iff i l).mpr hl⟩, hNB⟩
    · rintro ⟨⟨i, hi, hl⟩, hNB⟩
      exact ⟨⟨c4ToTheta i, hi, (mem_c4_inc_iff i l).mp hl⟩, hNB⟩
  let eW : LegAssign (fun l => Dom (c4LegToTheta l)) (A'.biUnion (cycleInc 4) \ boundaryLegs (cycleInc 4) A') ≃
      LegAssign Dom (A.biUnion theta222Inc \ boundaryLegs theta222Inc A) :=
    { toFun := fun w l =>
        if h2 : l.1 = 2 then h2.symm ▸ p2
        else if h5 : l.1 = 5 then h5.symm ▸ p5
        else
          let l4 : Fin 4 := thetaLegToC4 l.1
          have hEq : c4LegToTheta l4 = l.1 := c4LegToTheta_thetaLegToC4 l.1 h2 h5
          hEq ▸ w ⟨l4, (hIntC4 l4).mp (hEq.symm ▸ l.2)⟩
      invFun := fun w l => w ⟨c4LegToTheta l.1, (hIntC4 l.1).mpr l.2⟩
      left_inv := fun w => funext fun ⟨l, hl⟩ => by
        fin_cases l <;> rfl
      right_inv := fun w => funext fun ⟨l, hl⟩ => by
        fin_cases l
        · rfl
        · rfl
        · exact hSub2.elim _ _
        · rfl
        · rfl
        · exact hSub5.elim _ _ }
  unfold evalSubTNK
  rw [← Equiv.sum_comp eW, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro w _
  -- Split `∏ e : ↥A` into optional `4 ∈ A` and `∏ i : ↥A'`!
  by_cases h4A : (4 : Fin 5) ∈ A
  · simp only [h4A, ↓reduceIte]
    let eFac : (Unit ⊕ ↥A') ≃ ↥A :=
      { toFun := fun s => match s with
          | Sum.inl () => ⟨4, h4A⟩
          | Sum.inr i => ⟨c4ToTheta i.1, (Finset.mem_filter.mp i.2).2⟩
        invFun := fun e =>
          if h4 : e.1 = 4 then Sum.inl ()
          else
            let i4 : Fin 4 := thetaSiteToC4 e.1
            have hEq : c4ToTheta i4 = e.1 := c4ToTheta_thetaSiteToC4 e.1 h4
            Sum.inr ⟨i4, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.symm ▸ e.2⟩⟩
        left_inv := fun s => by
          rcases s with ⟨⟩ | ⟨i, _⟩
          · simp
          · fin_cases i <;> simp [c4ToTheta]
        right_inv := fun ⟨e, _⟩ => by fin_cases e <;> simp [c4ToTheta] }
    rw [← Equiv.prod_comp eFac, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit)]
    congr 1
    · apply congrArg (T 4); funext ⟨l, hl⟩
      dsimp only [eFac, Equiv.coe_fn_mk] at hl ⊢
      fin_cases l
      · simp [theta222Inc] at hl
      · simp [theta222Inc] at hl
      · exact hSub2.elim _ _
      · simp [theta222Inc] at hl
      · simp [theta222Inc] at hl
      · exact hSub5.elim _ _
    · apply Finset.prod_congr rfl; intro ⟨i, hi⟩ _
      dsimp only [eFac, projThetaToC4, Equiv.coe_fn_mk]
      apply congrArg (T (c4ToTheta i)); funext ⟨l, hl⟩
      fin_cases l
      · by_cases hB : (0 : Fin 6) ∈ boundaryLegs theta222Inc A
        · have hB' : (1 : Fin 4) ∈ boundaryLegs (cycleInc 4) A' := (hBdryC4 1).mp hB
          simp [hB, hB', x', c4LegToTheta]
        · have hB' : (1 : Fin 4) ∉ boundaryLegs (cycleInc 4) A' := fun h => hB ((hBdryC4 1).mpr h)
          simp [hB, hB']; rfl
      · by_cases hB : (1 : Fin 6) ∈ boundaryLegs theta222Inc A
        · have hB' : (0 : Fin 4) ∈ boundaryLegs (cycleInc 4) A' := (hBdryC4 0).mp hB
          simp [hB, hB', x', c4LegToTheta]
        · have hB' : (0 : Fin 4) ∉ boundaryLegs (cycleInc 4) A' := fun h => hB ((hBdryC4 0).mpr h)
          simp [hB, hB']; rfl
      · exact hSub2.elim _ _
      · by_cases hB : (3 : Fin 6) ∈ boundaryLegs theta222Inc A
        · have hB' : (2 : Fin 4) ∈ boundaryLegs (cycleInc 4) A' := (hBdryC4 2).mp hB
          simp [hB, hB', x', c4LegToTheta]
        · have hB' : (2 : Fin 4) ∉ boundaryLegs (cycleInc 4) A' := fun h => hB ((hBdryC4 2).mpr h)
          simp [hB, hB']; rfl
      · by_cases hB : (4 : Fin 6) ∈ boundaryLegs theta222Inc A
        · have hB' : (3 : Fin 4) ∈ boundaryLegs (cycleInc 4) A' := (hBdryC4 3).mp hB
          simp [hB, hB', x', c4LegToTheta]
        · have hB' : (3 : Fin 4) ∉ boundaryLegs (cycleInc 4) A' := fun h => hB ((hBdryC4 3).mpr h)
          simp [hB, hB']; rfl
      · exact hSub5.elim _ _
  · simp only [h4A, ↓reduceIte, one_mul]
    let eFac : ↥A' ≃ ↥A :=
      { toFun := fun i => ⟨c4ToTheta i.1, (Finset.mem_filter.mp i.2).2⟩
        invFun := fun e =>
          have hne : e.1 ≠ 4 := fun h => h4A (h ▸ e.2)
          let i4 : Fin 4 := thetaSiteToC4 e.1
          have hEq : c4ToTheta i4 = e.1 := c4ToTheta_thetaSiteToC4 e.1 hne
          ⟨i4, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.symm ▸ e.2⟩⟩
        left_inv := fun ⟨i, _⟩ => by fin_cases i <;> simp [c4ToTheta]
        right_inv := fun ⟨e, he⟩ => by
          have hne : e ≠ 4 := fun h => h4A (h ▸ he)
          fin_cases e <;> simp_all [c4ToTheta] }
    rw [← Equiv.prod_comp eFac]
    apply Finset.prod_congr rfl; intro ⟨i, hi⟩ _
    dsimp only [eFac, projThetaToC4, Equiv.coe_fn_mk]
    apply congrArg (T (c4ToTheta i)); funext ⟨l, hl⟩
    fin_cases l
    · by_cases hB : (0 : Fin 6) ∈ boundaryLegs theta222Inc A
      · have hB' : (1 : Fin 4) ∈ boundaryLegs (cycleInc 4) A' := (hBdryC4 1).mp hB
        simp [hB, hB', x', c4LegToTheta]
      · have hB' : (1 : Fin 4) ∉ boundaryLegs (cycleInc 4) A' := fun h => hB ((hBdryC4 1).mpr h)
        simp [hB, hB']; rfl
    · by_cases hB : (1 : Fin 6) ∈ boundaryLegs theta222Inc A
      · have hB' : (0 : Fin 4) ∈ boundaryLegs (cycleInc 4) A' := (hBdryC4 0).mp hB
        simp [hB, hB', x', c4LegToTheta]
      · have hB' : (0 : Fin 4) ∉ boundaryLegs (cycleInc 4) A' := fun h => hB ((hBdryC4 0).mpr h)
        simp [hB, hB']; rfl
    · exact hSub2.elim _ _
    · by_cases hB : (3 : Fin 6) ∈ boundaryLegs theta222Inc A
      · have hB' : (2 : Fin 4) ∈ boundaryLegs (cycleInc 4) A' := (hBdryC4 2).mp hB
        simp [hB, hB', x', c4LegToTheta]
      · have hB' : (2 : Fin 4) ∉ boundaryLegs (cycleInc 4) A' := fun h => hB ((hBdryC4 2).mpr h)
        simp [hB, hB']; rfl
    · by_cases hB : (4 : Fin 6) ∈ boundaryLegs theta222Inc A
      · have hB' : (3 : Fin 4) ∈ boundaryLegs (cycleInc 4) A' := (hBdryC4 3).mp hB
        simp [hB, hB', x', c4LegToTheta]
      · have hB' : (3 : Fin 4) ∉ boundaryLegs (cycleInc 4) A' := fun h => hB ((hBdryC4 3).mpr h)
        simp [hB, hB']; rfl
    · exact hSub5.elim _ _

set_option maxHeartbeats 400000 in
private lemma theta222_liftBack_of_c4 (K : Type) [Field K]
    (P : Finset (Finset (Fin 5)))
    (hConn : ∀ A ∈ P, IsFactorConn theta222Inc A)
    (hProp : ∀ A ∈ P, A ≠ Finset.univ)
    (hClassify : ∀ A ∈ P,
      pullThetaToC4 A = ∅ ∨
      pullThetaToC4 A = Finset.univ ∨
      pullThetaToC4 A = {0, 2} ∨
      ∃ a : OpenArc 4, pullThetaToC4 A = a.arcFactors ∧
        boundaryLegs (cycleInc 4) (pullThetaToC4 A) = a.arcBoundary)
    (d : ℕ) (hd : d ≤ 2) (c1' : Kˣ)
    (C₀' C₁' : ∀ i : Fin 4, HNTensorK K (fun _ => Fin d) (cycleInc 4 i))
    (hC4Arcs : ∀ A ∈ P, ∀ (a : OpenArc 4), pullThetaToC4 A = a.arcFactors →
      cycleArcMapK (by omega : 2 ≤ 4) C₀' a.start a.len =
        ((if (4 : Fin 5) ∈ A then c1' else 1 : Kˣ) : K) • cycleArcMapK (by omega : 2 ≤ 4) C₁' a.start a.len)
    (hC4Empty : ({4} : Finset (Fin 5)) ∈ P → c1' = 1)
    (hC4Full : ({0, 1, 2, 3} : Finset (Fin 5)) ∈ P →
      evalFullTNK (cycleInc 4) C₀' ∅ emptyLegAssign = evalFullTNK (cycleInc 4) C₁' ∅ emptyLegAssign)
    (hC4HK : ({0, 1, 4} : Finset (Fin 5)) ∈ P →
      ∃ u v : Kˣ, u * v = c1' ∧
        cycleArcMapK (by omega : 2 ≤ 4) C₀' 0 1 = (u : K) • cycleArcMapK (by omega : 2 ≤ 4) C₁' 0 1 ∧
        cycleArcMapK (by omega : 2 ≤ 4) C₀' 2 1 = (v : K) • cycleArcMapK (by omega : 2 ≤ 4) C₁' 2 1)
    (hC4Sep : evalFullTNK (cycleInc 4) C₀' ∅ emptyLegAssign ≠
      (c1' : K) * evalFullTNK (cycleInc 4) C₁' ∅ emptyLegAssign) :
    TwinLE K theta222Inc P 2 := by
  let Dom' : Fin 6 → Type := fun l => if l = 2 ∨ l = 5 then PUnit else Fin d
  let hFinDom' : ∀ l : Fin 6, Fintype (Dom' l) := fun l => by
    dsimp only [Dom']; split_ifs <;> infer_instance
  let hDecDom' : ∀ l : Fin 6, DecidableEq (Dom' l) := fun l => by
    dsimp only [Dom']; split_ifs <;> infer_instance
  have hDim' : ∀ l : Fin 6, Fintype.card (Dom' l) ≤ 2 := by
    intro l; by_cases h : l = 2 ∨ l = 5
    · rw [Fintype.card_congr (Equiv.cast (show Dom' l = PUnit by simp only [Dom', h, ↓reduceIte])), Fintype.card_punit]; omega
    · rw [Fintype.card_congr (Equiv.cast (show Dom' l = Fin d by simp only [Dom', h, ↓reduceIte])), Fintype.card_fin]; exact hd
  let T₀' := liftC4ToTheta C₀' 1
  let T₁' := liftC4ToTheta C₁' (c1' : K)
  have hProjEq : ∀ (C : ∀ i : Fin 4, HNTensorK K (fun _ => Fin d) (cycleInc 4 i)) (c : K) (i : Fin 4),
      projThetaToC4 (Dom := Dom') PUnit.unit PUnit.unit (liftC4ToTheta C c) i =
        fun x => C i (fun l => by
          have hnc : ¬ (c4LegToTheta l.1 = 2 ∨ c4LegToTheta l.1 = 5) :=
            fun h => h.elim (c4LegToTheta_ne_c l.1).1 (c4LegToTheta_ne_c l.1).2
          simpa only [Dom', hnc, ↓reduceIte] using x l) :=
    fun C c i => projThetaToC4_liftC4ToTheta C c i
  have hEvalLift : ∀ (C : ∀ i : Fin 4, HNTensorK K (fun _ => Fin d) (cycleInc 4 i)) (c : K)
      (A' : Finset (Fin 4)) (O' : Finset (Fin 4))
      (x : LegAssign (fun l => Dom' (c4LegToTheta l)) O'),
      evalSubTNK (cycleInc 4) (projThetaToC4 (Dom := Dom') PUnit.unit PUnit.unit (liftC4ToTheta C c)) A' O' x =
        evalSubTNK (cycleInc 4) C A' O' (fun l => by
          have hnc : ¬ (c4LegToTheta l.1 = 2 ∨ c4LegToTheta l.1 = 5) :=
            fun h => h.elim (c4LegToTheta_ne_c l.1).1 (c4LegToTheta_ne_c l.1).2
          simpa only [Dom', hnc, ↓reduceIte] using x l) := by
    intro C c A' O' x
    let eD : ∀ l : Fin 4, Dom' (c4LegToTheta l) ≃ Fin d := fun l =>
      Equiv.cast (by
        have hnc : ¬ (c4LegToTheta l = 2 ∨ c4LegToTheta l = 5) :=
          fun h => h.elim (c4LegToTheta_ne_c l).1 (c4LegToTheta_ne_c l).2
        simp only [Dom', hnc, ↓reduceIte])
    let eW : LegAssign (fun _ => Fin d) (A'.biUnion (cycleInc 4) \ O') ≃
        LegAssign (fun l => Dom' (c4LegToTheta l)) (A'.biUnion (cycleInc 4) \ O') :=
      Equiv.piCongrRight (fun l => (eD l.1).symm)
    unfold evalSubTNK
    rw [← Equiv.sum_comp eW]
    apply Finset.sum_congr rfl; intro w _
    apply Finset.prod_congr rfl; intro ⟨i, _⟩ _
    rw [hProjEq C c i]
    apply congrArg (C i); funext ⟨l, hl⟩
    by_cases hO : l ∈ O'
    · simp [hO]
    · simp only [hO, ↓reduceDIte, eW, Equiv.piCongrRight_apply]
      dsimp only [eD, id_eq]
      exact cast_equivCast_symm _ _
  have hSub2' : Subsingleton (Dom' 2) := by simp only [Dom', true_or, ↓reduceIte]; infer_instance
  have hSub5' : Subsingleton (Dom' 5) := by simp only [Dom', or_true, ↓reduceIte]; infer_instance
  refine ⟨Dom', hFinDom', hDecDom', hDim', T₀', T₁', ?_, ?_⟩
  · intro A hA; funext x
    rw [evalSubTNK_theta222_scalarArm hSub2' hSub5' PUnit.unit PUnit.unit T₀' A x,
        evalSubTNK_theta222_scalarArm hSub2' hSub5' PUnit.unit PUnit.unit T₁' A x,
        hEvalLift C₀' 1, hEvalLift C₁' (c1' : K)]
    have hC0Val : ∀ y, T₀' 4 y = 1 := fun _ => by simp [T₀', liftC4ToTheta]
    have hC1Val : ∀ y, T₁' 4 y = (c1' : K) := fun _ => by simp [T₁', liftC4ToTheta]
    rw [hC0Val, hC1Val]
    have hPullMem : ∀ i : Fin 4, i ∈ pullThetaToC4 A ↔ c4ToTheta i ∈ A := fun i => by
      simp only [pullThetaToC4, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hClassify A hA with hEmp | hUniv | hHK | ⟨a, hFac, hBdry⟩
    · have h0Out : (0 : Fin 5) ∉ A := by intro h; have := (hPullMem 0).mpr h; rw [hEmp] at this; exact Finset.notMem_empty _ this
      have h1Out : (1 : Fin 5) ∉ A := by intro h; have := (hPullMem 2).mpr h; rw [hEmp] at this; exact Finset.notMem_empty _ this
      have h2Out : (2 : Fin 5) ∉ A := by intro h; have := (hPullMem 1).mpr h; rw [hEmp] at this; exact Finset.notMem_empty _ this
      have h3Out : (3 : Fin 5) ∉ A := by intro h; have := (hPullMem 3).mpr h; rw [hEmp] at this; exact Finset.notMem_empty _ this
      have h4In : (4 : Fin 5) ∈ A := by
        rcases (hConn A hA).1 with ⟨e₀, he₀⟩
        fin_cases e₀
        · exact absurd he₀ h0Out
        · exact absurd he₀ h1Out
        · exact absurd he₀ h2Out
        · exact absurd he₀ h3Out
        · exact he₀
      have hA4 : A = {4} := by
        ext e; fin_cases e
        · exact ⟨fun h => absurd h h0Out, fun h => absurd h (by decide)⟩
        · exact ⟨fun h => absurd h h1Out, fun h => absurd h (by decide)⟩
        · exact ⟨fun h => absurd h h2Out, fun h => absurd h (by decide)⟩
        · exact ⟨fun h => absurd h h3Out, fun h => absurd h (by decide)⟩
        · exact ⟨fun _ => by decide, fun _ => h4In⟩
      have hc1eq := hC4Empty (hA4 ▸ hA)
      rw [hc1eq, Units.val_one]
      rw [evalSubTNK_empty_eq_one (cycleInc 4) C₀' hEmp,
          evalSubTNK_empty_eq_one (cycleInc 4) C₁' hEmp]
    · have h0In : (0 : Fin 5) ∈ A := (hPullMem 0).mp (hUniv.symm ▸ Finset.mem_univ (0 : Fin 4))
      have h1In : (1 : Fin 5) ∈ A := (hPullMem 2).mp (hUniv.symm ▸ Finset.mem_univ (2 : Fin 4))
      have h2In : (2 : Fin 5) ∈ A := (hPullMem 1).mp (hUniv.symm ▸ Finset.mem_univ (1 : Fin 4))
      have h3In : (3 : Fin 5) ∈ A := (hPullMem 3).mp (hUniv.symm ▸ Finset.mem_univ (3 : Fin 4))
      have hA4Out : (4 : Fin 5) ∉ A := by
        intro h4; apply hProp A hA; ext e; fin_cases e
        · exact ⟨fun _ => Finset.mem_univ _, fun _ => h0In⟩
        · exact ⟨fun _ => Finset.mem_univ _, fun _ => h1In⟩
        · exact ⟨fun _ => Finset.mem_univ _, fun _ => h2In⟩
        · exact ⟨fun _ => Finset.mem_univ _, fun _ => h3In⟩
        · exact ⟨fun _ => Finset.mem_univ _, fun _ => h4⟩
      have hA0123 : A = {0, 1, 2, 3} := by
        ext e; fin_cases e
        · exact ⟨fun _ => by decide, fun _ => h0In⟩
        · exact ⟨fun _ => by decide, fun _ => h1In⟩
        · exact ⟨fun _ => by decide, fun _ => h2In⟩
        · exact ⟨fun _ => by decide, fun _ => h3In⟩
        · exact ⟨fun h => absurd h hA4Out, fun h => absurd h (by decide)⟩
      simp only [hA4Out, ↓reduceIte, one_mul]
      rw [evalSubTNK_congr_set (cycleInc 4) C₀' hUniv (by rw [hUniv, boundaryLegs_univ]),
          evalSubTNK_congr_set (cycleInc 4) C₁' hUniv (by rw [hUniv, boundaryLegs_univ]),
          evalSubTNK_univ_empty_eq_full (cycleInc 4) C₀',
          evalSubTNK_univ_empty_eq_full (cycleInc 4) C₁']
      exact hC4Full (hA0123 ▸ hA)
    · have h0In : (0 : Fin 5) ∈ A := (hPullMem 0).mp (hHK.symm ▸ (by decide : (0 : Fin 4) ∈ ({0, 2} : Finset (Fin 4))))
      have h1In : (1 : Fin 5) ∈ A := (hPullMem 2).mp (hHK.symm ▸ (by decide : (2 : Fin 4) ∈ ({0, 2} : Finset (Fin 4))))
      have h2Out : (2 : Fin 5) ∉ A := by intro h; have : (1 : Fin 4) ∈ ({0, 2} : Finset (Fin 4)) := hHK ▸ (hPullMem 1).mpr h; revert this; decide
      have h3Out : (3 : Fin 5) ∉ A := by intro h; have : (3 : Fin 4) ∈ ({0, 2} : Finset (Fin 4)) := hHK ▸ (hPullMem 3).mpr h; revert this; decide
      have hA4In : (4 : Fin 5) ∈ A := by
        by_contra h4Out
        have hStay : ∀ v : Fin 5, Relation.ReflTransGen (fun p q => p ∈ A ∧ q ∈ A ∧ FactorAdj theta222Inc p q) 0 v → v = 0 := by
          intro v hp; induction hp with
          | refl => rfl
          | @tail p q _ hpq ihp =>
            subst ihp; rcases hpq.2.2 with ⟨l, hl⟩
            have hl0 := (Finset.mem_inter.mp hl).1; have hlq := (Finset.mem_inter.mp hl).2; have hqA := hpq.2.1
            have hq : q = 0 ∨ q = 2 ∨ q = 3 ∨ q = 4 :=
              (show ∀ (q : Fin 5) (l : Fin 6), l ∈ theta222Inc 0 → l ∈ theta222Inc q → q = 0 ∨ q = 2 ∨ q = 3 ∨ q = 4 by decide) q l hl0 hlq
            rcases hq with rfl | rfl | rfl | rfl
            · rfl
            · exact absurd hqA h2Out
            · exact absurd hqA h3Out
            · exact absurd hqA h4Out
        exact absurd (hStay 1 ((hConn A hA).2 0 h0In 1 h1In)) (by decide)
      have hAHK : A = {0, 1, 4} := by
        ext e; fin_cases e
        · exact ⟨fun _ => by decide, fun _ => h0In⟩
        · exact ⟨fun _ => by decide, fun _ => h1In⟩
        · exact ⟨fun h => absurd h h2Out, fun h => absurd h (by decide)⟩
        · exact ⟨fun h => absurd h h3Out, fun h => absurd h (by decide)⟩
        · exact ⟨fun _ => by decide, fun _ => hA4In⟩
      rcases hC4HK (hAHK ▸ hA) with ⟨u, v, huv, h0Eq, h2Eq⟩
      simp only [hA4In, ↓reduceIte, one_mul]
      have hBdry02 : boundaryLegs (cycleInc 4) {0, 2} = Finset.univ := by decide
      have hBdryA : boundaryLegs (cycleInc 4) (pullThetaToC4 A) = Finset.univ := by rw [hHK, hBdry02]
      rw [evalSubTNK_congr_set (cycleInc 4) C₀' hHK hBdryA,
          evalSubTNK_congr_set (cycleInc 4) C₁' hHK hBdryA]
      have hEvalPair' : ∀ (C : ∀ i : Fin 4, HNTensorK K (fun _ => Fin d) (cycleInc 4 i))
          (yAssign : LegAssign (fun _ => Fin d) Finset.univ),
          evalSubTNK (cycleInc 4) C {0, 2} Finset.univ yAssign =
            cycleArcMapK (by omega : 2 ≤ 4) C 0 1 (Pi.single (yAssign ⟨0, Finset.mem_univ _⟩) 1) (yAssign ⟨1, Finset.mem_univ _⟩) *
            cycleArcMapK (by omega : 2 ≤ 4) C 2 1 (Pi.single (yAssign ⟨2, Finset.mem_univ _⟩) 1) (yAssign ⟨3, Finset.mem_univ _⟩) := by
        intro C yAssign
        have hEmp : ({0, 2} : Finset (Fin 4)).biUnion (cycleInc 4) \ Finset.univ = ∅ := by decide
        unfold evalSubTNK
        rw [Finset.sum_eq_single (fun l => False.elim (Finset.notMem_empty l.1 (hEmp ▸ l.2)))]
        · let e2 : Fin 2 ≃ ↥({0, 2} : Finset (Fin 4)) :=
            ⟨fun k => if k = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩,
             fun i => if i.1 = 0 then 0 else 1,
             fun k => by fin_cases k <;> decide,
             fun ⟨i, hi⟩ => Subtype.ext (by revert i hi; decide)⟩
          rw [← Equiv.prod_comp e2, Fin.prod_univ_two]
          congr 1
          · rw [evalSubTNK_openArc_eq_arcMapK (by omega : 2 ≤ 4) C ⟨0, 1, by decide, by decide⟩]
            have hEmp0 : (OpenArc.mk (0 : Fin 4) 1 (by decide) (by decide)).arcFactors.biUnion (cycleInc 4) \
                (OpenArc.mk (0 : Fin 4) 1 (by decide) (by decide)).arcBoundary = ∅ := by decide
            unfold evalSubTNK
            rw [Finset.sum_eq_single (fun l => False.elim (Finset.notMem_empty l.1 (hEmp0 ▸ l.2)))]
            · let e1 : Unit ≃ ↥(OpenArc.mk (0 : Fin 4) 1 (by decide) (by decide)).arcFactors :=
                ⟨fun _ => ⟨0, by decide⟩, fun _ => (), fun _ => rfl,
                 fun ⟨i, hi⟩ => Subtype.ext (by revert i hi; decide)⟩
              rw [← Equiv.prod_comp e1, Fintype.prod_unique (ι := Unit)]
              dsimp only [e2, e1, Equiv.coe_fn_mk]
              apply congrArg (C 0); funext ⟨l, hl⟩
              have hl01 : l = 0 ∨ l = 1 := by revert l hl; decide
              rcases hl01 with rfl | rfl
              · have hMem0 : (0 : Fin 4) ∈ (OpenArc.mk (0 : Fin 4) 1 (by decide) (by decide)).arcBoundary := by decide
                simp [hMem0]
              · have hMem1 : (1 : Fin 4) ∈ (OpenArc.mk (0 : Fin 4) 1 (by decide) (by decide)).arcBoundary := by decide
                have hNe10 : (1 : Fin 4) ≠ 0 := by decide
                simp [hMem1, hNe10]
            · intro w _ hne; exact absurd (funext fun l => False.elim (Finset.notMem_empty l.1 (hEmp0 ▸ l.2))) hne
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [evalSubTNK_openArc_eq_arcMapK (by omega : 2 ≤ 4) C ⟨2, 1, by decide, by decide⟩]
            have hEmp2 : (OpenArc.mk (2 : Fin 4) 1 (by decide) (by decide)).arcFactors.biUnion (cycleInc 4) \
                (OpenArc.mk (2 : Fin 4) 1 (by decide) (by decide)).arcBoundary = ∅ := by decide
            unfold evalSubTNK
            rw [Finset.sum_eq_single (fun l => False.elim (Finset.notMem_empty l.1 (hEmp2 ▸ l.2)))]
            · let e1 : Unit ≃ ↥(OpenArc.mk (2 : Fin 4) 1 (by decide) (by decide)).arcFactors :=
                ⟨fun _ => ⟨2, by decide⟩, fun _ => (), fun _ => rfl,
                 fun ⟨i, hi⟩ => Subtype.ext (by revert i hi; decide)⟩
              rw [← Equiv.prod_comp e1, Fintype.prod_unique (ι := Unit)]
              dsimp only [e2, e1, Equiv.coe_fn_mk]
              apply congrArg (C 2); funext ⟨l, hl⟩
              have hl23 : l = 2 ∨ l = 3 := by revert l hl; decide
              rcases hl23 with rfl | rfl
              · have hMem2 : (2 : Fin 4) ∈ (OpenArc.mk (2 : Fin 4) 1 (by decide) (by decide)).arcBoundary := by decide
                simp [hMem2]
              · have hMem3 : (3 : Fin 4) ∈ (OpenArc.mk (2 : Fin 4) 1 (by decide) (by decide)).arcBoundary := by decide
                have hNe32 : (3 : Fin 4) ≠ 2 := by decide
                simp [hMem3, hNe32]
            · intro w _ hne; exact absurd (funext fun l => False.elim (Finset.notMem_empty l.1 (hEmp2 ▸ l.2))) hne
            · intro h; exact absurd (Finset.mem_univ _) h
        · intro w _ hne; exact absurd (funext fun l => False.elim (Finset.notMem_empty l.1 (hEmp ▸ l.2))) hne
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hEvalPair' C₀', hEvalPair' C₁', h0Eq, h2Eq]
      simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
      have huvVal : (u : K) * (v : K) = (c1' : K) := by rw [← Units.val_mul, huv]
      rw [← huvVal]; ring
    · -- Proper open arc `a`!
      rw [evalSubTNK_congr_set (cycleInc 4) C₀' hFac hBdry,
          evalSubTNK_congr_set (cycleInc 4) C₁' hFac hBdry]
      have hBdryEq : ∀ (C : ∀ i : Fin 4, HNTensorK K (fun _ => Fin d) (cycleInc 4 i))
          (yB : LegAssign (fun _ => Fin d) a.arcBoundary),
          evalSubTNK (cycleInc 4) C a.arcFactors a.arcBoundary yB =
            cycleArcMapK (by omega : 2 ≤ 4) C a.start a.len
              (Pi.single (yB ⟨a.start, by simp [OpenArc.arcBoundary]⟩) 1)
              (yB ⟨a.arcEnd, by simp [OpenArc.arcBoundary]⟩) := by
        intro C yB
        rw [evalSubTNK_openArc_eq_arcMapK (by omega : 2 ≤ 4) C a]
        congr 1; funext ⟨l, hl⟩
        by_cases hs : l = a.start
        · subst hs; simp
        · have he : l = a.arcEnd := (by simpa [OpenArc.arcBoundary] using hl : l = a.start ∨ l = a.arcEnd).resolve_left hs
          subst he; simp [hs]
      rw [hBdryEq C₀', hBdryEq C₁', hC4Arcs A hA a hFac]
      by_cases h4 : (4 : Fin 5) ∈ A <;> simp [h4]
  · -- Full targets differ!
    intro hEq
    have hVal := congrFun hEq emptyLegAssign
    have hLiftFull : ∀ (C : ∀ i : Fin 4, HNTensorK K (fun _ => Fin d) (cycleInc 4 i)) (c : K),
        evalFullTNK theta222Inc (liftC4ToTheta C c) ∅ emptyLegAssign =
          c * evalFullTNK (cycleInc 4) C ∅ emptyLegAssign := by
      intro C c
      have hE := evalSubTNK_theta222_scalarArm hSub2' hSub5' PUnit.unit PUnit.unit (liftC4ToTheta C c) Finset.univ
        (fun l => False.elim (Finset.notMem_empty l.1 (boundaryLegs_univ theta222Inc ▸ l.2)))
      have hPullU : pullThetaToC4 Finset.univ = Finset.univ := by ext i; simp [pullThetaToC4]
      have hL : evalFullTNK theta222Inc (liftC4ToTheta C c) ∅ emptyLegAssign =
          evalSubTNK theta222Inc (liftC4ToTheta C c) Finset.univ (boundaryLegs theta222Inc Finset.univ)
            (fun l => False.elim (Finset.notMem_empty l.1 (boundaryLegs_univ theta222Inc ▸ l.2))) := by
        unfold evalFullTNK
        exact evalSubTNK_congr_set theta222Inc _ rfl (boundaryLegs_univ theta222Inc).symm _
      rw [hL, hE, hEvalLift C c]
      simp only [Finset.mem_univ, ↓reduceIte, liftC4ToTheta, ↓reduceDIte]
      apply congrArg (c * ·)
      unfold evalFullTNK
      exact (evalSubTNK_congr_set (cycleInc 4) C hPullU (by rw [hPullU, boundaryLegs_univ]) _).trans
        (congrArg (evalSubTNK (cycleInc 4) C Finset.univ ∅) (funext fun l => nomatch l.2))
    rw [hLiftFull C₀' 1, hLiftFull C₁' (c1' : K), one_mul] at hVal
    exact hC4Sep hVal

set_option maxHeartbeats 400000 in
/-- **HEADLINE THEOREM 4A (`mixedTheta_scalarArm_cutoff_two`):**
On `Θ(2,2,2)` (`theta222Inc`), over any field `K` with `HasCubeRoots23 K` (in particular BOTH
`ℝ` and `ℂ`), for ANY proper connected exact-boundary premise family `P` (including families
observing the complementary 4-cycle `{H, a, K, b}` and/or `{H, K, c}`!), every scalar-arm
separating twin compresses to a separating twin of maximum wire dimension `≤ 2` (`TwinLE K theta222Inc P 2`)! -/
theorem mixedTheta_scalarArm_cutoff_two (K : Type) [Field K] [HasCubeRoots23 K]
    (P : Finset (Finset (Fin 5)))
    (hConn : ∀ A ∈ P, IsFactorConn theta222Inc A)
    (hProp : ∀ A ∈ P, A ≠ Finset.univ)
    (hTwin : HasScalarArmTwin K P) :
    TwinLE K theta222Inc P 2 := by
  classical
  -- Step 1: If any site `e₀ : Fin 5` is uncovered by `P`, immediate `d = 1 ≤ 2` twin!
  by_cases hUncov : ∃ e₀ : Fin 5, ∀ A ∈ P, e₀ ∉ A
  · rcases hUncov with ⟨e₀, he₀⟩
    refine twinLE_mono (by omega : 1 ≤ 2) ⟨fun _ => PUnit, inferInstance, inferInstance,
      fun _ => by simp, fun _ _ => 1, fun e _ => if e = e₀ then 0 else 1, ?_, ?_⟩
    · intro A hA; funext x
      rw [evalSubTNK_dim1, evalSubTNK_dim1]
      apply Finset.prod_congr rfl; intro e he
      have hne : e ≠ e₀ := fun h => he₀ A hA (h ▸ he)
      simp [hne]
    · intro hEq
      have hVal := congrFun hEq emptyLegAssign
      unfold evalFullTNK at hVal
      rw [evalSubTNK_dim1, evalSubTNK_dim1] at hVal
      simp only [Finset.prod_const_one] at hVal
      have h0 : (∏ e : Fin 5, if e = e₀ then (0 : K) else 1) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp)
      rw [h0] at hVal; exact one_ne_zero hVal
  push Not at hUncov
  rcases hTwin with ⟨Dom, _, _, hCard2, hCard5, T₀, T₁, hPrem, hSep⟩
  have hSub2 : Subsingleton (Dom 2) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hSub5 : Subsingleton (Dom 5) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hNE2 : Nonempty (Dom 2) := Fintype.card_pos_iff.mp (by omega)
  have hNE5 : Nonempty (Dom 5) := Fintype.card_pos_iff.mp (by omega)
  let p2 : Dom 2 := hNE2.some
  let p5 : Dom 5 := hNE5.some
  let c0 : K := T₀ 4 (fun l => if h2 : l.1 = 2 then h2.symm ▸ p2 else (theta222Inc_4_eq_5 l.1 l.2 h2).symm ▸ p5)
  let c1 : K := T₁ 4 (fun l => if h2 : l.1 = 2 then h2.symm ▸ p2 else (theta222Inc_4_eq_5 l.1 l.2 h2).symm ▸ p5)
  let C₀ := projThetaToC4 p2 p5 T₀
  let C₁ := projThetaToC4 p2 p5 T₁
  -- Full target factors as `c_j * evalFullTNK (cycleInc 4) C_j`!
  have hFullFactor : ∀ (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)),
      evalFullTNK theta222Inc T ∅ emptyLegAssign =
        T 4 (fun l => if h2 : l.1 = 2 then h2.symm ▸ p2 else (theta222Inc_4_eq_5 l.1 l.2 h2).symm ▸ p5) *
        evalFullTNK (cycleInc 4) (projThetaToC4 p2 p5 T) ∅ emptyLegAssign := by
    intro T
    have hEq := evalSubTNK_theta222_scalarArm hSub2 hSub5 p2 p5 T Finset.univ
      (fun l => False.elim (Finset.notMem_empty l.1 (boundaryLegs_univ theta222Inc ▸ l.2)))
    have hPullU : pullThetaToC4 Finset.univ = Finset.univ := by ext i; simp [pullThetaToC4]
    have hL : evalFullTNK theta222Inc T ∅ emptyLegAssign =
        evalSubTNK theta222Inc T Finset.univ (boundaryLegs theta222Inc Finset.univ)
          (fun l => False.elim (Finset.notMem_empty l.1 (boundaryLegs_univ theta222Inc ▸ l.2))) := by
      unfold evalFullTNK
      exact evalSubTNK_congr_set theta222Inc T rfl (boundaryLegs_univ theta222Inc).symm _
    have hR : evalFullTNK (cycleInc 4) (projThetaToC4 p2 p5 T) ∅ emptyLegAssign =
        evalSubTNK (cycleInc 4) (projThetaToC4 p2 p5 T) (pullThetaToC4 Finset.univ)
          (boundaryLegs (cycleInc 4) (pullThetaToC4 Finset.univ))
          (fun l => False.elim (Finset.notMem_empty l.1 ((by rw [hPullU, boundaryLegs_univ] :
            boundaryLegs (cycleInc 4) (pullThetaToC4 Finset.univ) = ∅) ▸ l.2))) := by
      unfold evalFullTNK
      exact (evalSubTNK_congr_set (cycleInc 4) (projThetaToC4 p2 p5 T) hPullU.symm
        (by rw [hPullU, boundaryLegs_univ]) emptyLegAssign).trans
        (congrArg (evalSubTNK (cycleInc 4) (projThetaToC4 p2 p5 T) (pullThetaToC4 Finset.univ)
          (boundaryLegs (cycleInc 4) (pullThetaToC4 Finset.univ)))
          (funext fun l => False.elim (Finset.notMem_empty l.1 ((by rw [hPullU, boundaryLegs_univ] :
            boundaryLegs (cycleInc 4) (pullThetaToC4 Finset.univ) = ∅) ▸ l.2))))
    rw [hL, hR]; simpa using hEq
  have hFullSep : c0 * evalFullTNK (cycleInc 4) C₀ ∅ emptyLegAssign ≠
      c1 * evalFullTNK (cycleInc 4) C₁ ∅ emptyLegAssign := by
    intro h; apply hSep; funext x
    have hx : x = emptyLegAssign := funext fun l => nomatch l.2
    rw [hx, hFullFactor T₀, hFullFactor T₁]; exact h
  -- Both `c0` and `c1` must be nonzero (by coverage of site `4` + `evalFullTNK_eq_of_monoFlip`!).
  have hc0Ne : c0 ≠ 0 := by
    intro hc0
    rcases hUncov 4 with ⟨A, hAP, h4A⟩
    -- Since `c0 = 0`, `evalSubTNK T₀ A = 0`, hence `evalSubTNK T₁ A = 0`!
    have hA0 : evalSubTNK theta222Inc T₀ A (boundaryLegs theta222Inc A) = 0 := by
      funext x; rw [evalSubTNK_theta222_scalarArm hSub2 hSub5 p2 p5 T₀ A x]
      simp only [h4A, ↓reduceIte]; exact mul_eq_zero_of_left hc0 _
    have hA1 : evalSubTNK theta222Inc T₁ A (boundaryLegs theta222Inc A) = 0 :=
      (hPrem A hAP).symm.trans hA0
    -- Replacing `T₁` on `A` by `0` preserves `evalFullTNK T₁` (by `evalFullTNK_eq_of_monoFlip`), giving `0`!
    let Tzero : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e) := fun _ _ => 0
    have hAZ : evalSubTNK theta222Inc Tzero A (boundaryLegs theta222Inc A) = 0 := by
      funext x; unfold evalSubTNK; apply Finset.sum_eq_zero; intro w _
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨4, h4A⟩) rfl
    have hT1Zero : evalFullTNK theta222Inc T₁ ∅ =
        evalFullTNK theta222Inc (fun e => if e ∈ A then Tzero e else T₁ e) ∅ :=
      evalFullTNK_eq_of_monoFlip theta222Inc A (boundaryLegs theta222Inc A) Finset.Subset.rfl
        (boundaryLegs_subset_biUnion theta222Inc A) T₁ Tzero T₁
        (fun e => if e ∈ A then Tzero e else T₁ e) (hA1.trans hAZ.symm)
        (fun _ _ => rfl) (fun e he => by simp [he]) (fun e he => by simp [he])
    have hFull1Zero : evalFullTNK theta222Inc T₁ ∅ emptyLegAssign = 0 := by
      rw [hT1Zero]; unfold evalFullTNK evalSubTNK
      apply Finset.sum_eq_zero; intro w _
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨4, Finset.mem_univ 4⟩) (by simp [h4A, Tzero])
    rw [hFullFactor T₁] at hFull1Zero
    rw [hc0, zero_mul, hFull1Zero] at hFullSep
    exact hFullSep rfl
  have hc1Ne : c1 ≠ 0 := by
    intro hc1
    rcases hUncov 4 with ⟨A, hAP, h4A⟩
    have hA1 : evalSubTNK theta222Inc T₁ A (boundaryLegs theta222Inc A) = 0 := by
      funext x; rw [evalSubTNK_theta222_scalarArm hSub2 hSub5 p2 p5 T₁ A x]
      simp only [h4A, ↓reduceIte]; exact mul_eq_zero_of_left hc1 _
    have hA0 : evalSubTNK theta222Inc T₀ A (boundaryLegs theta222Inc A) = 0 :=
      (hPrem A hAP).trans hA1
    let Tzero : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e) := fun _ _ => 0
    have hAZ : evalSubTNK theta222Inc Tzero A (boundaryLegs theta222Inc A) = 0 := by
      funext x; unfold evalSubTNK; apply Finset.sum_eq_zero; intro w _
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨4, h4A⟩) rfl
    have hT0Zero : evalFullTNK theta222Inc T₀ ∅ =
        evalFullTNK theta222Inc (fun e => if e ∈ A then Tzero e else T₀ e) ∅ :=
      evalFullTNK_eq_of_monoFlip theta222Inc A (boundaryLegs theta222Inc A) Finset.Subset.rfl
        (boundaryLegs_subset_biUnion theta222Inc A) T₀ Tzero T₀
        (fun e => if e ∈ A then Tzero e else T₀ e) (hA0.trans hAZ.symm)
        (fun _ _ => rfl) (fun e he => by simp [he]) (fun e he => by simp [he])
    have hFull0Zero : evalFullTNK theta222Inc T₀ ∅ emptyLegAssign = 0 := by
      rw [hT0Zero]; unfold evalFullTNK evalSubTNK
      apply Finset.sum_eq_zero; intro w _
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨4, Finset.mem_univ 4⟩) (by simp [h4A, Tzero])
    rw [hFullFactor T₀] at hFull0Zero
    rw [hc1, zero_mul, hFull0Zero] at hFullSep
    exact hFullSep rfl
  -- Normalize scalar ratio `lam := c1 / c0 : Kˣ`!
  let lam : Kˣ := Units.mk0 c1 hc1Ne / Units.mk0 c0 hc0Ne
  have hSepLam : evalFullTNK (cycleInc 4) C₀ ∅ emptyLegAssign ≠
      (lam : K) * evalFullTNK (cycleInc 4) C₁ ∅ emptyLegAssign := by
    intro hEq; apply hFullSep
    have : (lam : K) = c1 / c0 := by simp [lam, div_eq_mul_inv]
    rw [this] at hEq
    field_simp [hc0Ne] at hEq; linear_combination hEq
  -- Classify every `A ∈ P` by `A' := pullThetaToC4 A`:
  -- Every `A ∈ P` satisfies: either `A' = ∅` (`A = {4}`), `A' = univ` (`A = {0,1,2,3}`),
  -- `A' = {0, 2}` (`A = {0,1,4}`), or `∃ a : OpenArc 4, A' = a.arcFactors`!
  have hClassify : ∀ A ∈ P,
      pullThetaToC4 A = ∅ ∨
      pullThetaToC4 A = Finset.univ ∨
      pullThetaToC4 A = {0, 2} ∨
      ∃ a : OpenArc 4, pullThetaToC4 A = a.arcFactors ∧
        boundaryLegs (cycleInc 4) (pullThetaToC4 A) = a.arcBoundary := by
    intro A hA
    by_cases hE : pullThetaToC4 A = ∅
    · exact Or.inl hE
    by_cases hU : pullThetaToC4 A = Finset.univ
    · exact Or.inr (Or.inl hU)
    by_cases hHK : pullThetaToC4 A = {0, 2}
    · exact Or.inr (Or.inr (Or.inl hHK))
    -- Otherwise `pullThetaToC4 A` is connected in `cycleInc 4`!
    -- Wait: check ALL 16 subsets of `Fin 4`: the ONLY disconnected nonempty subsets of `C₄` are `{0, 2}` and `{1, 3}`!
    -- And `pullThetaToC4 A = {1, 3}` means `A ⊆ {2, 3, 4}` with `2, 3 ∈ A`, which CANNOT be connected in `theta222Inc`!
    right; right; right
    have hNot13 : pullThetaToC4 A ≠ {1, 3} := by
      intro h13
      have h2In : (2 : Fin 5) ∈ A := by
        have : (1 : Fin 4) ∈ pullThetaToC4 A := by rw [h13]; decide
        exact (Finset.mem_filter.mp this).2
      have h3In : (3 : Fin 5) ∈ A := by
        have : (3 : Fin 4) ∈ pullThetaToC4 A := by rw [h13]; decide
        exact (Finset.mem_filter.mp this).2
      have h0Out : (0 : Fin 5) ∉ A := by
        intro h0; have : (0 : Fin 4) ∈ pullThetaToC4 A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
        rw [h13] at this; revert this; decide
      have h1Out : (1 : Fin 5) ∉ A := by
        intro h1; have : (2 : Fin 4) ∈ pullThetaToC4 A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
        rw [h13] at this; revert this; decide
      -- Any path in `A` from `2` to `3` must stay in `{2, 3, 4}`, but `2` is only adjacent to `{0, 1}`!
      have hPath := (hConn A hA).2 2 h2In 3 h3In
      have hStay : ∀ v : Fin 5,
          Relation.ReflTransGen (fun p q => p ∈ A ∧ q ∈ A ∧ FactorAdj theta222Inc p q) 2 v →
          v = 2 := by
        intro v hp; induction hp with
        | refl => rfl
        | @tail p q _ hpq ihp =>
          subst ihp
          rcases hpq.2.2 with ⟨l, hl⟩
          have hl2 := (Finset.mem_inter.mp hl).1
          have hlq := (Finset.mem_inter.mp hl).2
          have hqA := hpq.2.1
          fin_cases q <;> fin_cases l <;> simp_all [theta222Inc]
      exact absurd (hStay 3 hPath) (by decide)
    -- Every nonempty proper subset of `Fin 4` other than `{0, 2}` and `{1, 3}` is an `OpenArc 4`!
    have hConn4 : IsFactorConn (cycleInc 4) (pullThetaToC4 A) := by
      have hAll4 : ∀ S : Finset (Fin 4), S ≠ ∅ → S ≠ Finset.univ → S ≠ {0, 2} → S ≠ {1, 3} →
          ∃ a : OpenArc 4, S = a.arcFactors := by
        intro S h1 h2 h3 h4
        -- Check the 12 open arcs of `C₄` by finite enumeration on `S : Finset (Fin 4)`!
        have hCases : S ∈ ({ {0}, {1}, {2}, {3}, {0,1}, {1,2}, {2,3}, {3,0},
            {0,1,2}, {1,2,3}, {2,3,0}, {3,0,1} } : Finset (Finset (Fin 4))) := by
          revert h1 h2 h3 h4; revert S; decide
        simp only [Finset.mem_insert, Finset.mem_singleton] at hCases
        rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨⟨0, 1, by decide, by decide⟩, by decide⟩
        · exact ⟨⟨1, 1, by decide, by decide⟩, by decide⟩
        · exact ⟨⟨2, 1, by decide, by decide⟩, by decide⟩
        · exact ⟨⟨3, 1, by decide, by decide⟩, by decide⟩
        · exact ⟨⟨0, 2, by decide, by decide⟩, by decide⟩
        · exact ⟨⟨1, 2, by decide, by decide⟩, by decide⟩
        · exact ⟨⟨2, 2, by decide, by decide⟩, by decide⟩
        · exact ⟨⟨3, 2, by decide, by decide⟩, by decide⟩
        · exact ⟨⟨0, 3, by decide, by decide⟩, by decide⟩
        · exact ⟨⟨1, 3, by decide, by decide⟩, by decide⟩
        · exact ⟨⟨2, 3, by decide, by decide⟩, by decide⟩
        · exact ⟨⟨3, 3, by decide, by decide⟩, by decide⟩
      rcases hAll4 (pullThetaToC4 A) hE hU hHK hNot13 with ⟨a, ha⟩
      -- Every `OpenArc 4` is factor-connected on `cycleInc 4`!
      rw [ha]
      have hAdjStep : ∀ i : Fin 4, FactorAdj (cycleInc 4) i (i + 1) := fun i =>
        ⟨i + 1, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          Finset.mem_insert_self _ _⟩⟩
      refine ⟨⟨a.start, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr a.hlen_pos, by simp [finNat_zero]⟩⟩, ?_⟩
      have hReachStart : ∀ t : ℕ, t < a.len →
          Relation.ReflTransGen (fun p q => p ∈ a.arcFactors ∧ q ∈ a.arcFactors ∧ FactorAdj (cycleInc 4) p q)
            a.start (a.start + finNat 4 t) ∧
          Relation.ReflTransGen (fun p q => p ∈ a.arcFactors ∧ q ∈ a.arcFactors ∧ FactorAdj (cycleInc 4) p q)
            (a.start + finNat 4 t) a.start := by
        intro t; induction t with
        | zero => intro _; rw [finNat_zero, add_zero]; exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
        | succ t iht =>
          intro ht
          rcases iht (by omega) with ⟨hF, hB⟩
          have hm1 : a.start + finNat 4 t ∈ a.arcFactors :=
            Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩
          have hm2 : a.start + finNat 4 (t + 1) ∈ a.arcFactors :=
            Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr ht, rfl⟩
          have hStep : a.start + finNat 4 t + 1 = a.start + finNat 4 (t + 1) := by
            rw [finNat_add, finNat_one, add_assoc]
          exact ⟨hF.tail ⟨hm1, hm2, hStep ▸ hAdjStep _⟩,
                 Relation.ReflTransGen.head ⟨hm2, hm1, factorAdj_symm _ (hStep ▸ hAdjStep _)⟩ hB⟩
      intro u hu v hv
      rcases Finset.mem_image.mp hu with ⟨tu, htu, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨tv, htv, rfl⟩
      exact (hReachStart tu (Finset.mem_range.mp htu)).2.trans
        (hReachStart tv (Finset.mem_range.mp htv)).1
    exact cycle_connected_proper_eq_openArc (by omega : 3 ≤ 4) hConn4 hU
  -- Handle the special `{0, 1, 4}` (`HKc`, `A' = {0, 2}`) premise: factor `H₀ ⊗ K₀ = lam • (H₁ ⊗ K₁)` into
  -- two singleton arcs `(0, 1, u)` and `(2, 3, v)` with `u * v = lam`!
  have hHKFactor : ({0, 1, 4} : Finset (Fin 5)) ∈ P →
      ∃ u v : Kˣ, u * v = lam ∧
        cycleArcMapK (by omega : 2 ≤ 4) C₀ 0 1 = (u : K) • cycleArcMapK (by omega : 2 ≤ 4) C₁ 0 1 ∧
        cycleArcMapK (by omega : 2 ≤ 4) C₀ 2 1 = (v : K) • cycleArcMapK (by omega : 2 ≤ 4) C₁ 2 1 := by
    intro hHKin
    -- Evaluate `hPrem {0, 1, 4}`: `evalSubTNK C₀ {0, 2} = lam • evalSubTNK C₁ {0, 2}`!
    have hTensEq : ∀ (x0 : Dom (c4LegToTheta 0)) (x1 : Dom (c4LegToTheta 1))
        (x2 : Dom (c4LegToTheta 2)) (x3 : Dom (c4LegToTheta 3)),
        cycleArcMapK (by omega : 2 ≤ 4) C₀ 0 1 (Pi.single x0 1) x1 *
        cycleArcMapK (by omega : 2 ≤ 4) C₀ 2 1 (Pi.single x2 1) x3 =
        (lam : K) * (cycleArcMapK (by omega : 2 ≤ 4) C₁ 0 1 (Pi.single x0 1) x1 *
        cycleArcMapK (by omega : 2 ≤ 4) C₁ 2 1 (Pi.single x2 1) x3) := by
      intro x0 x1 x2 x3
      let b : LegAssign Dom (boundaryLegs theta222Inc {0, 1, 4}) := fun l =>
        match l.1 with
        | 0 => x1 | 1 => x0 | 3 => x2 | 4 => x3
        | 2 => p2 | 5 => p5
      have hEq := congrFun (hPrem {0, 1, 4} hHKin) b
      rw [evalSubTNK_theta222_scalarArm hSub2 hSub5 p2 p5 T₀ {0, 1, 4} b,
          evalSubTNK_theta222_scalarArm hSub2 hSub5 p2 p5 T₁ {0, 1, 4} b] at hEq
      have hPull : pullThetaToC4 {0, 1, 4} = {0, 2} := by decide
      have hEvalPair : ∀ (C : ∀ i : Fin 4, HNTensorK K (fun l => Dom (c4LegToTheta l)) (cycleInc 4 i)),
          evalSubTNK (cycleInc 4) C (pullThetaToC4 {0, 1, 4}) (boundaryLegs (cycleInc 4) (pullThetaToC4 {0, 1, 4}))
            (fun l => b ⟨c4LegToTheta l.1, by
              have hl := l.2; simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
              rcases hl with ⟨⟨i, hiA, hli⟩, ⟨j, hjNotA, hlj⟩⟩
              exact ⟨⟨c4ToTheta i, (Finset.mem_filter.mp hiA).2, (mem_c4_inc_iff i l.1).mp hli⟩,
                     ⟨c4ToTheta j, fun hIn => hjNotA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIn⟩),
                      (mem_c4_inc_iff j l.1).mp hlj⟩⟩⟩) =
          cycleArcMapK (by omega : 2 ≤ 4) C 0 1 (Pi.single x0 1) x1 *
          cycleArcMapK (by omega : 2 ≤ 4) C 2 1 (Pi.single x2 1) x3 := by
        intro C
        have hEmp : (pullThetaToC4 {0, 1, 4}).biUnion (cycleInc 4) \
            boundaryLegs (cycleInc 4) (pullThetaToC4 {0, 1, 4}) = ∅ := by decide
        unfold evalSubTNK
        have hUniq : ∀ w : LegAssign (fun l => Dom (c4LegToTheta l))
            ((pullThetaToC4 {0, 1, 4}).biUnion (cycleInc 4) \ boundaryLegs (cycleInc 4) (pullThetaToC4 {0, 1, 4})),
            w = fun l => False.elim (Finset.notMem_empty l.1 (hEmp ▸ l.2)) := fun w =>
          funext fun l => False.elim (Finset.notMem_empty l.1 (hEmp ▸ l.2))
        rw [Finset.sum_eq_single (fun l => False.elim (Finset.notMem_empty l.1 (hEmp ▸ l.2)))]
        · let e2 : Fin 2 ≃ ↥(pullThetaToC4 {0, 1, 4}) :=
            { toFun := fun k => if k = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩
              invFun := fun i => if i.1 = 0 then 0 else 1
              left_inv := fun k => by fin_cases k <;> decide
              right_inv := fun ⟨i, hi⟩ => Subtype.ext (by revert i hi; decide) }
          rw [← Equiv.prod_comp e2, Fin.prod_univ_two]
          congr 1
          · rw [evalSubTNK_openArc_eq_arcMapK (by omega : 2 ≤ 4) C ⟨0, 1, by decide, by decide⟩ x0 x1]
            have hEmp0 : (OpenArc.mk (0 : Fin 4) 1 (by decide) (by decide)).arcFactors.biUnion (cycleInc 4) \
                (OpenArc.mk (0 : Fin 4) 1 (by decide) (by decide)).arcBoundary = ∅ := by decide
            unfold evalSubTNK
            rw [Finset.sum_eq_single (fun l => False.elim (Finset.notMem_empty l.1 (hEmp0 ▸ l.2)))]
            · let e1 : Unit ≃ ↥(OpenArc.mk (0 : Fin 4) 1 (by decide) (by decide)).arcFactors :=
                ⟨fun _ => ⟨0, by decide⟩, fun _ => (), fun _ => rfl,
                 fun ⟨i, hi⟩ => Subtype.ext (by revert i hi; decide)⟩
              rw [← Equiv.prod_comp e1, Fintype.prod_unique (ι := Unit)]
              dsimp only [e2, e1, Equiv.coe_fn_mk]
              apply congrArg (C 0); funext ⟨l, hl⟩
              fin_cases l
              · simp [show (0 : Fin 4) ∈ boundaryLegs (cycleInc 4) (pullThetaToC4 {0, 1, 4}) by decide, b, c4LegToTheta, OpenArc.arcBoundary, OpenArc.arcEnd, finNat]; rfl
              · simp [show (1 : Fin 4) ∈ boundaryLegs (cycleInc 4) (pullThetaToC4 {0, 1, 4}) by decide, b, c4LegToTheta, OpenArc.arcBoundary, OpenArc.arcEnd, finNat]; rfl
              · exfalso; revert hl; decide
              · exfalso; revert hl; decide
            · intro w _ hne; exact absurd (funext fun l => False.elim (Finset.notMem_empty l.1 (hEmp0 ▸ l.2))) hne
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [evalSubTNK_openArc_eq_arcMapK (by omega : 2 ≤ 4) C ⟨2, 1, by decide, by decide⟩ x2 x3]
            have hEmp2 : (OpenArc.mk (2 : Fin 4) 1 (by decide) (by decide)).arcFactors.biUnion (cycleInc 4) \
                (OpenArc.mk (2 : Fin 4) 1 (by decide) (by decide)).arcBoundary = ∅ := by decide
            unfold evalSubTNK
            rw [Finset.sum_eq_single (fun l => False.elim (Finset.notMem_empty l.1 (hEmp2 ▸ l.2)))]
            · let e1 : Unit ≃ ↥(OpenArc.mk (2 : Fin 4) 1 (by decide) (by decide)).arcFactors :=
                ⟨fun _ => ⟨2, by decide⟩, fun _ => (), fun _ => rfl,
                 fun ⟨i, hi⟩ => Subtype.ext (by revert i hi; decide)⟩
              rw [← Equiv.prod_comp e1, Fintype.prod_unique (ι := Unit)]
              dsimp only [e2, e1, Equiv.coe_fn_mk]
              apply congrArg (C 2); funext ⟨l, hl⟩
              fin_cases l
              · exfalso; revert hl; decide
              · exfalso; revert hl; decide
              · simp [show (2 : Fin 4) ∈ boundaryLegs (cycleInc 4) (pullThetaToC4 {0, 1, 4}) by decide, b, c4LegToTheta, OpenArc.arcBoundary, OpenArc.arcEnd, finNat]; rfl
              · simp [show (3 : Fin 4) ∈ boundaryLegs (cycleInc 4) (pullThetaToC4 {0, 1, 4}) by decide, b, c4LegToTheta, OpenArc.arcBoundary, OpenArc.arcEnd, finNat]; rfl
            · intro w _ hne; exact absurd (funext fun l => False.elim (Finset.notMem_empty l.1 (hEmp2 ▸ l.2))) hne
            · intro h; exact absurd (Finset.mem_univ _) h
        · intro w _ hne; exact absurd (hUniq w) hne
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [show (4 : Fin 5) ∈ ({0, 1, 4} : Finset (Fin 5)) by decide, ↓reduceIte] at hEq
      rw [hEvalPair C₀, hEvalPair C₁] at hEq
      have : (lam : K) = c1 / c0 := by simp [lam, div_eq_mul_inv]
      rw [this]; field_simp [hc0Ne]; linear_combination hEq
    -- Since `evalFullTNK C₀ ≠ lam * evalFullTNK C₁`, at least one of `evalFullTNK C₀` or `evalFullTNK C₁` is nonzero!
    -- Therefore BOTH `H` and `K` are nonzero on that side!
    have hExNonzero : ∃ x0 x1 x2 x3,
        cycleArcMapK (by omega : 2 ≤ 4) C₀ 0 1 (Pi.single x0 1) x1 ≠ 0 ∧
        cycleArcMapK (by omega : 2 ≤ 4) C₀ 2 1 (Pi.single x2 1) x3 ≠ 0 ∧
        cycleArcMapK (by omega : 2 ≤ 4) C₁ 0 1 (Pi.single x0 1) x1 ≠ 0 ∧
        cycleArcMapK (by omega : 2 ≤ 4) C₁ 2 1 (Pi.single x2 1) x3 ≠ 0 := by
      have hNonzeroSite : ∀ (C : ∀ i : Fin 4, HNTensorK K (fun l => Dom (c4LegToTheta l)) (cycleInc 4 i)),
          evalFullTNK (cycleInc 4) C ∅ emptyLegAssign ≠ 0 →
          (∃ x0 x1, cycleArcMapK (by omega : 2 ≤ 4) C 0 1 (Pi.single x0 1) x1 ≠ 0) ∧
          (∃ x2 x3, cycleArcMapK (by omega : 2 ≤ 4) C 2 1 (Pi.single x2 1) x3 ≠ 0) := by
        intro C hCne
        constructor
        · by_contra hall; push Not at hall
          apply hCne
          rw [evalFullTNK_cycle_eq_trace_monodromyK (by omega : 2 ≤ 4) C 0]
          unfold basisTraceK cycleMonodromyK
          apply Finset.sum_eq_zero; intro x _
          have hStep := congrFun (congrArg DFunLike.coe (cycleArcMapK_add (by omega : 2 ≤ 4) C 0 1 3)) (Pi.single x 1)
          have h0 : cycleArcMapK (by omega : 2 ≤ 4) C 0 1 (Pi.single x 1) = 0 := funext fun y => hall x y
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hStep
          rw [h0, map_zero, map_zero] at hStep
          simp only [Pi.basisFun_repr, Pi.basisFun_apply, LinearMap.comp_apply,
            LinearEquiv.coe_toLinearMap, domLinEquivK_apply]
          have h4 := congrFun hStep ((by decide : (0 : Fin 4) + finNat 4 4 = 0).symm ▸ x)
          simpa using h4
        · by_contra hall; push Not at hall
          apply hCne
          rw [evalFullTNK_cycle_eq_trace_monodromyK (by omega : 2 ≤ 4) C 2]
          unfold basisTraceK cycleMonodromyK
          apply Finset.sum_eq_zero; intro x _
          have hStep := congrFun (congrArg DFunLike.coe (cycleArcMapK_add (by omega : 2 ≤ 4) C 2 1 3)) (Pi.single x 1)
          have h0 : cycleArcMapK (by omega : 2 ≤ 4) C 2 1 (Pi.single x 1) = 0 := funext fun y => hall x y
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hStep
          rw [h0, map_zero, map_zero] at hStep
          simp only [Pi.basisFun_repr, Pi.basisFun_apply, LinearMap.comp_apply,
            LinearEquiv.coe_toLinearMap, domLinEquivK_apply]
          have h4 := congrFun hStep ((by decide : (2 : Fin 4) + finNat 4 4 = 2).symm ▸ x)
          simpa using h4
      by_cases h0ne : evalFullTNK (cycleInc 4) C₀ ∅ emptyLegAssign ≠ 0
      · rcases (hNonzeroSite C₀ h0ne).1 with ⟨x0, x1, hH0⟩
        rcases (hNonzeroSite C₀ h0ne).2 with ⟨x2, x3, hK0⟩
        have hEq := hTensEq x0 x1 x2 x3
        have hProdNe : (lam : K) * (cycleArcMapK (by omega : 2 ≤ 4) C₁ 0 1 (Pi.single x0 1) x1 *
            cycleArcMapK (by omega : 2 ≤ 4) C₁ 2 1 (Pi.single x2 1) x3) ≠ 0 := by
          rw [← hEq]; exact mul_ne_zero hH0 hK0
        have hH1 : cycleArcMapK (by omega : 2 ≤ 4) C₁ 0 1 (Pi.single x0 1) x1 ≠ 0 :=
          fun h => hProdNe (by rw [h, zero_mul, mul_zero])
        have hK1 : cycleArcMapK (by omega : 2 ≤ 4) C₁ 2 1 (Pi.single x2 1) x3 ≠ 0 :=
          fun h => hProdNe (by rw [h, mul_zero, mul_zero])
        exact ⟨x0, x1, x2, x3, hH0, hK0, hH1, hK1⟩
      · push Not at h0ne
        have h1ne : evalFullTNK (cycleInc 4) C₁ ∅ emptyLegAssign ≠ 0 := by
          intro h1; apply hSepLam; rw [h0ne, h1, mul_zero]
        rcases (hNonzeroSite C₁ h1ne).1 with ⟨x0, x1, hH1⟩
        rcases (hNonzeroSite C₁ h1ne).2 with ⟨x2, x3, hK1⟩
        have hEq := hTensEq x0 x1 x2 x3
        have hProdNe : cycleArcMapK (by omega : 2 ≤ 4) C₀ 0 1 (Pi.single x0 1) x1 *
            cycleArcMapK (by omega : 2 ≤ 4) C₀ 2 1 (Pi.single x2 1) x3 ≠ 0 := by
          rw [hEq]; exact mul_ne_zero lam.ne_zero (mul_ne_zero hH1 hK1)
        have hH0 : cycleArcMapK (by omega : 2 ≤ 4) C₀ 0 1 (Pi.single x0 1) x1 ≠ 0 :=
          fun h => hProdNe (by rw [h, zero_mul])
        have hK0 : cycleArcMapK (by omega : 2 ≤ 4) C₀ 2 1 (Pi.single x2 1) x3 ≠ 0 :=
          fun h => hProdNe (by rw [h, mul_zero])
        exact ⟨x0, x1, x2, x3, hH0, hK0, hH1, hK1⟩
    rcases hExNonzero with ⟨x0, x1, x2, x3, hH0, hK0, hH1, hK1⟩
    let u : Kˣ := Units.mk0 _ hH0 / Units.mk0 _ hH1
    let v : Kˣ := Units.mk0 _ hK0 / Units.mk0 _ hK1
    have huv : u * v = lam := by
      apply Units.ext
      have hEq := hTensEq x0 x1 x2 x3
      have huVal : (u : K) = cycleArcMapK (by omega : 2 ≤ 4) C₀ 0 1 (Pi.single x0 1) x1 /
          cycleArcMapK (by omega : 2 ≤ 4) C₁ 0 1 (Pi.single x0 1) x1 := by simp [u, div_eq_mul_inv]
      have hvVal : (v : K) = cycleArcMapK (by omega : 2 ≤ 4) C₀ 2 1 (Pi.single x2 1) x3 /
          cycleArcMapK (by omega : 2 ≤ 4) C₁ 2 1 (Pi.single x2 1) x3 := by simp [v, div_eq_mul_inv]
      rw [Units.val_mul, huVal, hvVal]
      field_simp [hH1, hK1]; linear_combination hEq
    refine ⟨u, v, huv, ?_, ?_⟩
    · apply LinearMap.ext; intro w; ext y
      have hw : w = ∑ a, w a • Pi.single a (1 : K) := by ext b; simp [Finset.sum_apply, Pi.single_apply]
      rw [hw, map_sum, LinearMap.smul_apply, map_sum, Finset.sum_apply, Pi.smul_apply, Finset.sum_apply,
          Finset.smul_sum]
      apply Finset.sum_congr rfl; intro a _
      rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have hEq := hTensEq a y x2 x3
      have hEntry : cycleArcMapK (by omega : 2 ≤ 4) C₀ 0 1 (Pi.single a 1) y =
          (u : K) * cycleArcMapK (by omega : 2 ≤ 4) C₁ 0 1 (Pi.single a 1) y := by
        have hProd : (lam : K) * cycleArcMapK (by omega : 2 ≤ 4) C₁ 2 1 (Pi.single x2 1) x3 =
            (u : K) * cycleArcMapK (by omega : 2 ≤ 4) C₀ 2 1 (Pi.single x2 1) x3 := by
          have hvVal : (v : K) = cycleArcMapK (by omega : 2 ≤ 4) C₀ 2 1 (Pi.single x2 1) x3 /
              cycleArcMapK (by omega : 2 ≤ 4) C₁ 2 1 (Pi.single x2 1) x3 := by simp [v, div_eq_mul_inv]
          have hmul : (u : K) * (v : K) = (lam : K) := by rw [← Units.val_mul, huv]
          rw [← hmul, hvVal]; field_simp [hK1]
        apply mul_right_cancel₀ hK0
        rw [hEq, mul_comm (cycleArcMapK _ C₁ 0 1 _ _), ← mul_assoc, hProd]; ring
      rw [hEntry]; ring
    · apply LinearMap.ext; intro w; ext y
      have hw : w = ∑ a, w a • Pi.single a (1 : K) := by ext b; simp [Finset.sum_apply, Pi.single_apply]
      rw [hw, map_sum, LinearMap.smul_apply, map_sum, Finset.sum_apply, Pi.smul_apply, Finset.sum_apply,
          Finset.smul_sum]
      apply Finset.sum_congr rfl; intro a _
      rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have hEq := hTensEq x0 x1 a y
      have hEntry : cycleArcMapK (by omega : 2 ≤ 4) C₀ 2 1 (Pi.single a 1) y =
          (v : K) * cycleArcMapK (by omega : 2 ≤ 4) C₁ 2 1 (Pi.single a 1) y := by
        have hProd : (lam : K) * cycleArcMapK (by omega : 2 ≤ 4) C₁ 0 1 (Pi.single x0 1) x1 =
            (v : K) * cycleArcMapK (by omega : 2 ≤ 4) C₀ 0 1 (Pi.single x0 1) x1 := by
          have huVal : (u : K) = cycleArcMapK (by omega : 2 ≤ 4) C₀ 0 1 (Pi.single x0 1) x1 /
              cycleArcMapK (by omega : 2 ≤ 4) C₁ 0 1 (Pi.single x0 1) x1 := by simp [u, div_eq_mul_inv]
          have hmul : (u : K) * (v : K) = (lam : K) := by rw [← Units.val_mul, huv]
          rw [← hmul, huVal]; field_simp [hH1]
        apply mul_left_cancel₀ hH0
        rw [hEq, ← mul_assoc, hProd]; ring
      rw [hEntry]; ring
  -- Collect the list of weighted arcs from `P` (including optional `u, v` from `{0, 1, 4}`)!
  let hkArcs : List (WeightedArc 4 K) :=
    if h : ({0, 1, 4} : Finset (Fin 5)) ∈ P then
      let u := Classical.choose (hHKFactor h)
      let v := Classical.choose (Classical.choose_spec (hHKFactor h))
      [⟨⟨0, 1, by omega, by omega⟩, u⟩, ⟨⟨2, 1, by omega, by omega⟩, v⟩]
    else []
  let properArcs : List (WeightedArc 4 K) :=
    P.toList.filterMap fun A =>
      if hA : A ∈ P then
        if hArc : ∃ a : OpenArc 4, pullThetaToC4 A = a.arcFactors ∧
            boundaryLegs (cycleInc 4) (pullThetaToC4 A) = a.arcBoundary then
          some ⟨Classical.choose hArc, if (4 : Fin 5) ∈ A then lam else 1⟩
        else none
      else none
  let arcs : List (WeightedArc 4 K) := hkArcs ++ properArcs
  have hSatArcs : SatisfiesWeightedArcs (by omega : 2 ≤ 4) C₀ C₁ arcs := by
    intro e he
    rcases List.mem_append.mp he with hHK | hPropA
    · dsimp only [hkArcs] at hHK
      split_ifs at hHK with hIn
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hHK
        have hSpec := Classical.choose_spec (Classical.choose_spec (hHKFactor hIn))
        rcases hHK with rfl | rfl
        · exact hSpec.2.1
        · exact hSpec.2.2
      · simp at hHK
    · dsimp only [properArcs] at hPropA
      rcases List.mem_filterMap.mp hPropA with ⟨A, _, hEqSome⟩
      by_cases hA : A ∈ P
      · simp only [hA, ↓reduceDIte] at hEqSome
        by_cases hArc : ∃ a : OpenArc 4, pullThetaToC4 A = a.arcFactors ∧
            boundaryLegs (cycleInc 4) (pullThetaToC4 A) = a.arcBoundary
        · simp only [hArc, ↓reduceDIte] at hEqSome
          have heEq := Option.some.inj hEqSome
          subst heEq
          rcases Classical.choose_spec hArc with ⟨hFac, hBdry⟩
          let a := Classical.choose hArc
          -- Verify `cycleArcMapK C₀ a = (if 4 ∈ A then lam else 1) • cycleArcMapK C₁ a` on standard basis!
          apply LinearMap.ext; intro w; ext y
          have hw : w = ∑ x, w x • Pi.single x (1 : K) := by ext b; simp [Finset.sum_apply, Pi.single_apply]
          rw [hw, map_sum, LinearMap.smul_apply, map_sum, Finset.sum_apply, Pi.smul_apply, Finset.sum_apply,
              Finset.smul_sum]
          apply Finset.sum_congr rfl; intro x _
          rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          -- Evaluate `hPrem A hA` at a boundary assignment matching `(x, y)` on `a.arcBoundary`!
          let bC4 : LegAssign (fun l => Dom (c4LegToTheta l)) (boundaryLegs (cycleInc 4) (pullThetaToC4 A)) := fun l =>
            if hs : l.1 = a.start then hs.symm ▸ x
            else
              have hMemA : l.1 ∈ a.arcBoundary := hBdry ▸ l.2
              have he : a.arcEnd = l.1 :=
                ((by simpa [OpenArc.arcBoundary] using hMemA : l.1 = a.start ∨ l.1 = a.arcEnd).resolve_left hs).symm
              he ▸ y
          let bTh : LegAssign Dom (boundaryLegs theta222Inc A) := fun l =>
            if h2 : l.1 = 2 then h2.symm ▸ p2
            else if h5 : l.1 = 5 then h5.symm ▸ p5
            else
              let l4 : Fin 4 := thetaLegToC4 l.1
              have hEqL : c4LegToTheta l4 = l.1 := c4LegToTheta_thetaLegToC4 l.1 h2 h5
              have hMemB : l4 ∈ boundaryLegs (cycleInc 4) (pullThetaToC4 A) := by
                have hl := hEqL.symm ▸ l.2
                simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, pullThetaToC4] at hl ⊢
                rcases hl with ⟨⟨e1, he1, hl1⟩, ⟨e2, he2, hl2⟩⟩
                rcases c4LegToTheta_mem_theta222Inc_exists l4 e1 hl1 with ⟨i1, rfl⟩
                rcases c4LegToTheta_mem_theta222Inc_exists l4 e2 hl2 with ⟨i2, rfl⟩
                exact ⟨⟨i1, he1, (mem_c4_inc_iff i1 l4).mpr hl1⟩, ⟨i2, he2, (mem_c4_inc_iff i2 l4).mpr hl2⟩⟩
              hEqL ▸ bC4 ⟨l4, hMemB⟩
          have hEq := congrFun (hPrem A hA) bTh
          rw [evalSubTNK_theta222_scalarArm hSub2 hSub5 p2 p5 T₀ A bTh,
              evalSubTNK_theta222_scalarArm hSub2 hSub5 p2 p5 T₁ A bTh] at hEq
          have hEvalC : ∀ (C : ∀ i : Fin 4, HNTensorK K (fun l => Dom (c4LegToTheta l)) (cycleInc 4 i)),
              evalSubTNK (cycleInc 4) C (pullThetaToC4 A) (boundaryLegs (cycleInc 4) (pullThetaToC4 A))
                (fun l => bTh ⟨c4LegToTheta l.1, by
                  have hl := l.2; simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
                  rcases hl with ⟨⟨i, hiA, hli⟩, ⟨j, hjNotA, hlj⟩⟩
                  exact ⟨⟨c4ToTheta i, (Finset.mem_filter.mp hiA).2, (mem_c4_inc_iff i l.1).mp hli⟩,
                         ⟨c4ToTheta j, fun hIn => hjNotA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIn⟩),
                          (mem_c4_inc_iff j l.1).mp hlj⟩⟩⟩) =
              cycleArcMapK (by omega : 2 ≤ 4) C a.start a.len (Pi.single x 1) y := by
            intro C
            rw [evalSubTNK_openArc_eq_arcMapK (by omega : 2 ≤ 4) C a x y]
            rw [evalSubTNK_congr_set (cycleInc 4) C hFac hBdry]
            congr 1; funext ⟨l, hl⟩
            have h2 : c4LegToTheta l ≠ 2 := (c4LegToTheta_ne_c l).1
            have h5 : c4LegToTheta l ≠ 5 := (c4LegToTheta_ne_c l).2
            have hBack : thetaLegToC4 (c4LegToTheta l) = l := by fin_cases l <;> rfl
            dsimp only [castLeg, bTh]
            simp only [h2, h5, ↓reduceDIte]
            have hDep : ∀ {p q : Fin 4} (hpq : p = q) (hEq : c4LegToTheta p = c4LegToTheta q)
                (hp : p ∈ boundaryLegs (cycleInc 4) (pullThetaToC4 A))
                (hq : q ∈ boundaryLegs (cycleInc 4) (pullThetaToC4 A)),
                (hEq ▸ (bC4 ⟨p, hp⟩ : Dom (c4LegToTheta p)) : Dom (c4LegToTheta q)) = bC4 ⟨q, hq⟩ := by
              intro p q hpq; subst hpq; intro hEq hp hq; rfl
            exact hDep hBack _ _ (hBdry.symm ▸ hl)
          rw [hEvalC C₀, hEvalC C₁] at hEq
          have hEntry : cycleArcMapK (by omega : 2 ≤ 4) C₀ a.start a.len (Pi.single x 1) y =
              ((if (4 : Fin 5) ∈ A then lam else 1 : Kˣ) : K) *
                cycleArcMapK (by omega : 2 ≤ 4) C₁ a.start a.len (Pi.single x 1) y := by
            by_cases h4 : (4 : Fin 5) ∈ A
            · simp only [h4, ↓reduceIte] at hEq ⊢
              have : (lam : K) = c1 / c0 := by simp [lam, div_eq_mul_inv]
              rw [this]; field_simp [hc0Ne]; linear_combination hEq
            · simp only [h4, ↓reduceIte, one_mul, Units.val_one] at hEq ⊢; exact hEq
          dsimp only [a] at hEntry
          rw [hEntry]; ring
        · simp only [hArc, ↓reduceDIte] at hEqSome; cases hEqSome
      · simp only [hA, ↓reduceDIte] at hEqSome; cases hEqSome
  -- Fast uniqueness of `OpenArc 4` from `arcFactors`:
  have hOpenArc4Uniq : ∀ (a₁ a₂ : OpenArc 4), a₁.arcFactors = a₂.arcFactors → a₁ = a₂ := by
    rintro ⟨s1, l1, hp1, hl1⟩ ⟨s2, l2, hp2, hl2⟩ hEq
    have hCard : ∀ a : OpenArc 4, a.arcFactors.card = a.len := by
      intro a
      rw [OpenArc.arcFactors, Finset.card_image_of_injOn, Finset.card_range]
      intro t1 ht1 t2 ht2 h
      have hv := congrArg Fin.val (add_left_cancel h)
      simp only [finNat, Fin.val_ofNat, Nat.mod_eq_of_lt (lt_trans (Finset.mem_range.mp ht1) a.hlen_lt),
        Nat.mod_eq_of_lt (lt_trans (Finset.mem_range.mp ht2) a.hlen_lt)] at hv
      exact hv
    have hlEq : l1 = l2 := by
      have h1 := hCard ⟨s1, l1, hp1, hl1⟩; have h2 := hCard ⟨s2, l2, hp2, hl2⟩
      have h3 := congrArg Finset.card hEq; dsimp only at h1 h2; omega
    subst hlEq
    have hsEq : s1 = s2 := by
      have hNotPrev : ∀ (s : Fin 4) (l : ℕ) (hp : 1 ≤ l) (hl : l < 4),
          s - 1 ∉ (OpenArc.mk s l hp hl).arcFactors := by
        intro s l _ hl hIn
        rcases Finset.mem_image.mp hIn with ⟨t, ht, hEq⟩
        have h1 : finNat 4 (t + 1) = 0 := by
          have : s + finNat 4 t + 1 = s := by rw [hEq, sub_add_cancel]
          have : s + finNat 4 (t + 1) = s + 0 := by simpa [finNat_add, finNat_one, add_assoc] using this
          exact add_left_cancel this
        have hv := congrArg Fin.val h1
        have htLt : t + 1 ≤ l := Nat.succ_le_of_lt (Finset.mem_range.mp ht)
        simp only [finNat, Fin.val_ofNat, Nat.mod_eq_of_lt (lt_of_le_of_lt htLt hl), Fin.val_zero] at hv
        omega
      have hs1In2 : s1 ∈ (OpenArc.mk s2 l1 hp1 hl1).arcFactors := by
        rw [← hEq]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp1, by simp [finNat_zero]⟩
      rcases Finset.mem_image.mp hs1In2 with ⟨t, ht, htEq⟩
      by_cases ht0 : t = 0
      · subst ht0; simpa [finNat_zero] using htEq.symm
      · exfalso
        have hPrevIn2 : s1 - 1 ∈ (OpenArc.mk s2 l1 hp1 hl1).arcFactors := by
          refine Finset.mem_image.mpr ⟨t - 1, Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega), ?_⟩
          rw [← htEq]
          have ht1 : t = (t - 1) + 1 := by omega
          conv_rhs => rw [ht1, finNat_add, finNat_one, ← add_assoc, add_sub_cancel_right]
        rw [← hEq] at hPrevIn2
        exact hNotPrev s1 l1 hp1 hl1 hPrevIn2
    subst hsEq; rfl
  have hNot02 : ∀ b : OpenArc 4, b.arcFactors ≠ {0, 2} := by
    intro b hEq
    have hStart : b.start ∈ ({0, 2} : Finset (Fin 4)) := by
      rw [← hEq]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr b.hlen_pos, by simp [finNat_zero]⟩
    by_cases hLen1 : b.len = 1
    · have hcard := congrArg Finset.card hEq
      have hle : b.arcFactors.card ≤ 1 := Finset.card_image_le.trans (by simp [hLen1])
      have h2 : ({0, 2} : Finset (Fin 4)).card = 2 := by decide
      omega
    · have h1Lt : 1 < b.len := by have := b.hlen_pos; omega
      have hNext : b.start + 1 ∈ ({0, 2} : Finset (Fin 4)) := by
        rw [← hEq]; exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr h1Lt, by simp [finNat_one]⟩
      have hS : b.start = 0 ∨ b.start = 2 := by simpa using hStart
      rcases hS with h0 | h2
      · rw [h0] at hNext; revert hNext; decide
      · rw [h2] at hNext; revert hNext; decide
  have hArcMem : ∀ A ∈ P, ∀ a : OpenArc 4, pullThetaToC4 A = a.arcFactors →
      ⟨a, if (4 : Fin 5) ∈ A then lam else 1⟩ ∈ arcs := by
    intro A hA a hFac
    have hBdry : boundaryLegs (cycleInc 4) (pullThetaToC4 A) = a.arcBoundary := by
      rcases hClassify A hA with hE | hU | hHK | ⟨a', hF', hB'⟩
      · exfalso; rw [hE] at hFac
        have : a.start ∈ a.arcFactors := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr a.hlen_pos, by simp [finNat_zero]⟩
        rw [← hFac] at this; exact Finset.notMem_empty _ this
      · exfalso; rw [hU] at hFac
        have hcard := congrArg Finset.card hFac
        have hle : a.arcFactors.card ≤ a.len := Finset.card_image_le.trans (by simp)
        rw [Finset.card_univ, Fintype.card_fin] at hcard; have := a.hlen_lt; omega
      · exfalso; exact hNot02 a (hFac.symm.trans hHK)
      · have haEq : a = a' := hOpenArc4Uniq a a' (hFac.symm.trans hF')
        subst haEq; exact hB'
    have hEx : ∃ a' : OpenArc 4, pullThetaToC4 A = a'.arcFactors ∧
        boundaryLegs (cycleInc 4) (pullThetaToC4 A) = a'.arcBoundary := ⟨a, hFac, hBdry⟩
    have hEqA : Classical.choose hEx = a := hOpenArc4Uniq _ a ((Classical.choose_spec hEx).1.symm.trans hFac)
    apply List.mem_append_right; dsimp only [properArcs]
    refine List.mem_filterMap.mpr ⟨A, Finset.mem_toList.mpr hA, ?_⟩
    simp only [hA, hEx, ↓reduceDIte, hEqA]
  -- NOW DISPATCH TO THE TWO CASES OF THE WEIGHTED CYCLE ENGINE!
  by_cases hFullIn : ({0, 1, 2, 3} : Finset (Fin 5)) ∈ P
  · -- Case 1: Complementary 4-cycle `{0, 1, 2, 3} ∈ P` (`t₀ = t₁ ≠ 0`, `lam ≠ 1`)!
    have hTrEq : evalFullTNK (cycleInc 4) C₀ ∅ emptyLegAssign =
        evalFullTNK (cycleInc 4) C₁ ∅ emptyLegAssign := by
      have hBdry0123Eq5 : ∀ l : Fin 6, l ∈ boundaryLegs theta222Inc {0, 1, 2, 3} → l ≠ 2 → l = 5 := by decide
      have hEq := congrFun (hPrem {0, 1, 2, 3} hFullIn)
        (fun l => if h2 : l.1 = 2 then h2.symm ▸ p2 else (hBdry0123Eq5 l.1 l.2 h2).symm ▸ p5)
      rw [evalSubTNK_theta222_scalarArm hSub2 hSub5 p2 p5 T₀ {0, 1, 2, 3},
          evalSubTNK_theta222_scalarArm hSub2 hSub5 p2 p5 T₁ {0, 1, 2, 3}] at hEq
      have hPull : pullThetaToC4 {0, 1, 2, 3} = Finset.univ := by decide
      have hNot4 : (4 : Fin 5) ∉ ({0, 1, 2, 3} : Finset (Fin 5)) := by decide
      simp only [hNot4, ↓reduceIte, one_mul] at hEq
      rw [evalSubTNK_congr_set (cycleInc 4) C₀ hPull (by rw [hPull, boundaryLegs_univ]),
          evalSubTNK_congr_set (cycleInc 4) C₁ hPull (by rw [hPull, boundaryLegs_univ]),
          evalSubTNK_univ_empty_eq_full (cycleInc 4) C₀,
          evalSubTNK_univ_empty_eq_full (cycleInc 4) C₁] at hEq
      exact hEq
    have hTrNe : evalFullTNK (cycleInc 4) C₀ ∅ emptyLegAssign ≠ 0 := by
      intro h0; apply hSepLam; rw [h0, ← hTrEq, h0, mul_zero]
    have hLamNe1 : (lam : K) ≠ 1 := by
      intro h1; apply hSepLam; rw [h1, one_mul, hTrEq]
    have hNoSing4 : ({4} : Finset (Fin 5)) ∉ P := by
      intro h4In
      have hBdry4Eq5 : ∀ l : Fin 6, l ∈ boundaryLegs theta222Inc {4} → l ≠ 2 → l = 5 := by decide
      have hEq := congrFun (hPrem {4} h4In)
        (fun l => if h2 : l.1 = 2 then h2.symm ▸ p2 else (hBdry4Eq5 l.1 l.2 h2).symm ▸ p5)
      rw [evalSubTNK_theta222_scalarArm hSub2 hSub5 p2 p5 T₀ {4},
          evalSubTNK_theta222_scalarArm hSub2 hSub5 p2 p5 T₁ {4}] at hEq
      have hPull : pullThetaToC4 {4} = ∅ := by decide
      simp only [Finset.mem_singleton_self, ↓reduceIte] at hEq
      rw [evalSubTNK_empty_eq_one (cycleInc 4) C₀ hPull,
          evalSubTNK_empty_eq_one (cycleInc 4) C₁ hPull, mul_one, mul_one] at hEq
      have hC01 : c0 = c1 := hEq
      exact hLamNe1 (by
        have hLamVal : (lam : K) = c1 / c0 := by simp [lam, div_eq_mul_inv]
        rw [hLamVal, ← hC01, div_self hc0Ne])
    rcases weightedCycle_equalTrace_dim2 (by omega : 3 ≤ 4) le_rfl C₀ C₁ arcs hSatArcs hTrEq hTrNe with
      ⟨d, hd, C₀', C₁', hSat', hTrEq', hTrNe'⟩
    refine theta222_liftBack_of_c4 K P hConn hProp hClassify d hd lam C₀' C₁'
      (fun A hA a hFac => hSat' _ (hArcMem A hA a hFac))
      (fun h => absurd h hNoSing4) (fun _ => hTrEq') ?_ ?_
    · intro hHKin
      have hSpec := Classical.choose_spec (Classical.choose_spec (hHKFactor hHKin))
      let u := Classical.choose (hHKFactor hHKin)
      let v := Classical.choose (Classical.choose_spec (hHKFactor hHKin))
      refine ⟨u, v, hSpec.1, ?_, ?_⟩
      · exact hSat' ⟨⟨0, 1, by omega, by omega⟩, u⟩
          (List.mem_append_left _ (by simp [hkArcs, hHKin, u]))
      · exact hSat' ⟨⟨2, 1, by omega, by omega⟩, v⟩
          (List.mem_append_left _ (by simp [hkArcs, hHKin, v]))
    · intro hEq; apply hLamNe1
      apply mul_right_cancel₀ (hTrEq' ▸ hTrNe')
      rw [one_mul]; exact hEq.symm.trans hTrEq'
  · -- Case 2: `{0, 1, 2, 3} ∉ P` (free trace)!
    rcases weightedCycle_freeTrace_dim2 HasCubeRoots23.two_ne_zero HasCubeRoots23.three_ne_zero
        (by omega : 3 ≤ 4) le_rfl C₀ C₁ arcs hSatArcs lam hSepLam with
      ⟨d, hd, C₀', C₁', hSat1', hSep1'⟩ | ⟨C₀', C₁', hSat', hSep'⟩
    · -- Subcase 2a: all weights set to `1`, `c1' = 1`, `evalFullTNK C₀' ≠ evalFullTNK C₁'`!
      refine theta222_liftBack_of_c4 K P hConn hProp hClassify d hd 1 C₀' C₁'
        (fun A hA a hFac => by simpa using hSat1' ⟨a, 1⟩ (List.mem_map.mpr ⟨_, hArcMem A hA a hFac, rfl⟩))
        (fun _ => rfl) (fun h => absurd h hFullIn) ?_ (by simpa using hSep1')
      · intro hHKin
        refine ⟨1, 1, mul_one 1, ?_, ?_⟩
        · exact hSat1' ⟨⟨0, 1, by omega, by omega⟩, 1⟩
            (List.mem_map.mpr ⟨⟨⟨0, 1, by omega, by omega⟩, Classical.choose (hHKFactor hHKin)⟩,
              List.mem_append_left _ (by simp [hkArcs, hHKin]), rfl⟩)
        · exact hSat1' ⟨⟨2, 1, by omega, by omega⟩, 1⟩
            (List.mem_map.mpr ⟨⟨⟨2, 1, by omega, by omega⟩, Classical.choose (Classical.choose_spec (hHKFactor hHKin))⟩,
              List.mem_append_left _ (by simp [hkArcs, hHKin]), rfl⟩)
    · -- Subcase 2b: `d = 1 ≤ 2`, original weights and `lam`!
      have hSing4 : ({4} : Finset (Fin 5)) ∈ P → lam = 1 := by
        intro h4In
        have hBdry4Eq5 : ∀ l : Fin 6, l ∈ boundaryLegs theta222Inc {4} → l ≠ 2 → l = 5 := by decide
        have hEq := congrFun (hPrem {4} h4In)
          (fun l => if h2 : l.1 = 2 then h2.symm ▸ p2 else (hBdry4Eq5 l.1 l.2 h2).symm ▸ p5)
        rw [evalSubTNK_theta222_scalarArm hSub2 hSub5 p2 p5 T₀ {4},
            evalSubTNK_theta222_scalarArm hSub2 hSub5 p2 p5 T₁ {4}] at hEq
        have hPull : pullThetaToC4 {4} = ∅ := by decide
        simp only [Finset.mem_singleton_self, ↓reduceIte] at hEq
        rw [evalSubTNK_empty_eq_one (cycleInc 4) C₀ hPull,
            evalSubTNK_empty_eq_one (cycleInc 4) C₁ hPull, mul_one, mul_one] at hEq
        have hC01 : c0 = c1 := hEq
        exact Units.ext (by
          have hLamVal : (lam : K) = c1 / c0 := by simp [lam, div_eq_mul_inv]
          rw [Units.val_one, hLamVal, ← hC01, div_self hc0Ne])
      refine theta222_liftBack_of_c4 K P hConn hProp hClassify 1 (by omega) lam C₀' C₁'
        (fun A hA a hFac => hSat' _ (hArcMem A hA a hFac))
        hSing4 (fun h => absurd h hFullIn) ?_ hSep'
      · intro hHKin
        have hSpec := Classical.choose_spec (Classical.choose_spec (hHKFactor hHKin))
        let u := Classical.choose (hHKFactor hHKin)
        let v := Classical.choose (Classical.choose_spec (hHKFactor hHKin))
        refine ⟨u, v, hSpec.1, ?_, ?_⟩
        · exact hSat' ⟨⟨0, 1, by omega, by omega⟩, u⟩
            (List.mem_append_left _ (by simp [hkArcs, hHKin, u]))
        · exact hSat' ⟨⟨2, 1, by omega, by omega⟩, v⟩
            (List.mem_append_left _ (by simp [hkArcs, hHKin, v]))

set_option maxHeartbeats 600000 in
/-- **Proportional Rank-1 Arm Reduction (`mixedTheta_propRankOneArm_cutoff_two`):**
On `Θ(2,2,2)` (`theta222Inc`), any separating twin whose arm `c` (`site 4`) has proportional
rank-1 matrices compresses to a scalar-arm separating twin, and hence to `TwinLE K theta222Inc P 2`
over any field `K` with `HasCubeRoots23 K` (in particular `ℝ` and `ℂ`)! -/
theorem mixedTheta_propRankOneArm_cutoff_two (K : Type) [Field K] [HasCubeRoots23 K]
    (P : Finset (Finset (Fin 5)))
    (hConn : ∀ A ∈ P, IsFactorConn theta222Inc A)
    (hProp : ∀ A ∈ P, A ≠ Finset.univ)
    (hTwin : HasPropRankOneArmTwin K P) :
    TwinLE K theta222Inc P 2 := by
  apply mixedTheta_scalarArm_cutoff_two K P hConn hProp
  rcases hTwin with ⟨Dom, _, _, T₀, T₁, f, g, c₀, c₁, hRank1, hPrem, hSep⟩
  -- Compress wires `2` and `5` to `PUnit` by contracting `H` (`0`) with `f` on wire `2` and
  -- `K` (`1`) with `g` on wire `5`, setting site `4` to scalars `c₀, c₁`!
  let Dom' : Fin 6 → Type := fun l => if l = 2 ∨ l = 5 then PUnit else Dom l
  let hFinDom' : ∀ l : Fin 6, Fintype (Dom' l) := fun l => by
    dsimp only [Dom']; split_ifs <;> infer_instance
  let hDecDom' : ∀ l : Fin 6, DecidableEq (Dom' l) := fun l => by
    dsimp only [Dom']; split_ifs <;> infer_instance
  let compress (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)) (c : K) :
      ∀ e : Fin 5, HNTensorK K Dom' (theta222Inc e) := fun e x =>
    match e with
    | 0 => ∑ u : Dom 2, f u * T 0 (fun l =>
        if h2 : l.1 = 2 then h2.symm ▸ u
        else
          have hnc : ¬ (l.1 = 2 ∨ l.1 = 5) := by rcases l with ⟨lv, hlv⟩; revert lv hlv h2; decide
          by simpa only [Dom', hnc, ↓reduceIte] using x l)
    | 1 => ∑ v : Dom 5, g v * T 1 (fun l =>
        if h5 : l.1 = 5 then h5.symm ▸ v
        else
          have hnc : ¬ (l.1 = 2 ∨ l.1 = 5) := by rcases l with ⟨lv, hlv⟩; revert lv hlv h5; decide
          by simpa only [Dom', hnc, ↓reduceIte] using x l)
    | 2 => T 2 (fun l =>
        have hnc : ¬ (l.1 = 2 ∨ l.1 = 5) := by rcases l with ⟨lv, hlv⟩; revert lv hlv; decide
        by simpa only [Dom', hnc, ↓reduceIte] using x l)
    | 3 => T 3 (fun l =>
        have hnc : ¬ (l.1 = 2 ∨ l.1 = 5) := by rcases l with ⟨lv, hlv⟩; revert lv hlv; decide
        by simpa only [Dom', hnc, ↓reduceIte] using x l)
    | 4 => c
  -- First note `f ≠ 0` and `g ≠ 0` (otherwise `T₀ 4 = T₁ 4 = 0`, so both full targets vanish!).
  have hfEx : ∃ u₀ : Dom 2, f u₀ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hSep; funext xEmp
    have hZero : ∀ (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)) (c : K),
        (∀ y : LegAssign Dom (theta222Inc 4), T 4 y = c * (f (y ⟨2, by decide⟩) * g (y ⟨5, by decide⟩))) →
        evalFullTNK theta222Inc T ∅ xEmp = 0 := by
      intro T c hT; unfold evalFullTNK evalSubTNK
      apply Finset.sum_eq_zero; intro w _
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨4, Finset.mem_univ 4⟩ : ↥(Finset.univ : Finset (Fin 5))))
      rw [hT, hall, zero_mul, mul_zero]
    rw [hZero T₀ c₀ (fun y => (hRank1 y).1), hZero T₁ c₁ (fun y => (hRank1 y).2)]
  have hgEx : ∃ v₀ : Dom 5, g v₀ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hSep; funext xEmp
    have hZero : ∀ (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)) (c : K),
        (∀ y : LegAssign Dom (theta222Inc 4), T 4 y = c * (f (y ⟨2, by decide⟩) * g (y ⟨5, by decide⟩))) →
        evalFullTNK theta222Inc T ∅ xEmp = 0 := by
      intro T c hT; unfold evalFullTNK evalSubTNK
      apply Finset.sum_eq_zero; intro w _
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨4, Finset.mem_univ 4⟩ : ↥(Finset.univ : Finset (Fin 5))))
      rw [hT, hall, mul_zero, mul_zero]
    rw [hZero T₀ c₀ (fun y => (hRank1 y).1), hZero T₁ c₁ (fun y => (hRank1 y).2)]
  rcases hfEx with ⟨u₀, hu₀⟩
  rcases hgEx with ⟨v₀, hv₀⟩
  -- Key identity: for EVERY scope `A` and boundary `x` on `Dom'`, `evalSubTNK (compress T c) A x`
  -- is a fixed linear functional of `evalSubTNK T A` (independent of `T, c`)!
  let liftBdry (A : Finset (Fin 5)) (x : LegAssign Dom' (boundaryLegs theta222Inc A))
      (u : Dom 2) (v : Dom 5) : LegAssign Dom (boundaryLegs theta222Inc A) := fun l =>
    if h2 : l.1 = 2 then h2.symm ▸ u
    else if h5 : l.1 = 5 then h5.symm ▸ v
    else
      have hnc : ¬ (l.1 = 2 ∨ l.1 = 5) := fun h => h.elim h2 h5
      by simpa only [Dom', hnc, ↓reduceIte] using x l
  let linEval (A : Finset (Fin 5)) (F : LegAssign Dom (boundaryLegs theta222Inc A) → K)
      (x : LegAssign Dom' (boundaryLegs theta222Inc A)) : K :=
    if (2 : Fin 6) ∈ boundaryLegs theta222Inc A then
      if (5 : Fin 6) ∈ boundaryLegs theta222Inc A then
        if (0 : Fin 5) ∈ A then
          if (1 : Fin 5) ∈ A then ∑ u : Dom 2, ∑ v : Dom 5, f u * g v * F (liftBdry A x u v)
          else (g v₀)⁻¹ * ∑ u : Dom 2, f u * F (liftBdry A x u v₀)
        else
          if (1 : Fin 5) ∈ A then (f u₀)⁻¹ * ∑ v : Dom 5, g v * F (liftBdry A x u₀ v)
          else (f u₀)⁻¹ * (g v₀)⁻¹ * F (liftBdry A x u₀ v₀)
      else
        if (0 : Fin 5) ∈ A then ∑ u : Dom 2, f u * F (liftBdry A x u v₀)
        else (f u₀)⁻¹ * F (liftBdry A x u₀ v₀)
    else
      if (5 : Fin 6) ∈ boundaryLegs theta222Inc A then
        if (1 : Fin 5) ∈ A then ∑ v : Dom 5, g v * F (liftBdry A x u₀ v)
        else (g v₀)⁻¹ * F (liftBdry A x u₀ v₀)
      else F (liftBdry A x u₀ v₀)
  have hSubCompress : ∀ (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)) (c : K),
      (∀ y : LegAssign Dom (theta222Inc 4), T 4 y = c * (f (y ⟨2, by decide⟩) * g (y ⟨5, by decide⟩))) →
      ∀ (A : Finset (Fin 5)) (x : LegAssign Dom' (boundaryLegs theta222Inc A)),
        evalSubTNK theta222Inc (compress T c) A (boundaryLegs theta222Inc A) x =
          linEval A (evalSubTNK theta222Inc T A (boundaryLegs theta222Inc A)) x := by
    intro T c hT A x
    -- Notice: leg `2` is in `boundaryLegs` iff `(0 ∈ A) ≠ (4 ∈ A)`, and internal iff `0 ∈ A ∧ 4 ∈ A`;
    -- leg `5` is in `boundaryLegs` iff `(1 ∈ A) ≠ (4 ∈ A)`, and internal iff `1 ∈ A ∧ 4 ∈ A`!
    have hInc2 : ∀ e : Fin 5, (2 : Fin 6) ∈ theta222Inc e → e = 0 ∨ e = 4 := by decide
    have hInc5 : ∀ e : Fin 5, (5 : Fin 6) ∈ theta222Inc e → e = 1 ∨ e = 4 := by decide
    have hNot5Of0 : ∀ l : Fin 6, l ∈ theta222Inc 0 → l ≠ 5 := by decide
    have hNot2Of1 : ∀ l : Fin 6, l ∈ theta222Inc 1 → l ≠ 2 := by decide
    have hNotCOf2 : ∀ l : Fin 6, l ∈ theta222Inc 2 → l ≠ 2 ∧ l ≠ 5 := by decide
    have hNotCOf3 : ∀ l : Fin 6, l ∈ theta222Inc 3 → l ≠ 2 ∧ l ≠ 5 := by decide
    have h2B : (2 : Fin 6) ∈ boundaryLegs theta222Inc A ↔ ((0 : Fin 5) ∈ A ↔ (4 : Fin 5) ∉ A) := by
      simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨e1, he1, h1⟩, ⟨e2, he2, h2⟩⟩
        have h1c : e1 = 0 ∨ e1 = 4 := hInc2 e1 h1
        have h2c : e2 = 0 ∨ e2 = 4 := hInc2 e2 h2
        rcases h1c with rfl | rfl <;> rcases h2c with rfl | rfl
        · exact absurd he1 he2
        · exact iff_of_true he1 he2
        · exact iff_of_false he2 (not_not.mpr he1)
        · exact absurd he1 he2
      · intro h
        by_cases h0 : (0 : Fin 5) ∈ A
        · exact ⟨⟨0, h0, by decide⟩, ⟨4, h.mp h0, by decide⟩⟩
        · exact ⟨⟨4, not_not.mp (mt h.mpr h0), by decide⟩, ⟨0, h0, by decide⟩⟩
    have h5B : (5 : Fin 6) ∈ boundaryLegs theta222Inc A ↔ ((1 : Fin 5) ∈ A ↔ (4 : Fin 5) ∉ A) := by
      simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨e1, he1, h1⟩, ⟨e2, he2, h2⟩⟩
        have h1c : e1 = 1 ∨ e1 = 4 := hInc5 e1 h1
        have h2c : e2 = 1 ∨ e2 = 4 := hInc5 e2 h2
        rcases h1c with rfl | rfl <;> rcases h2c with rfl | rfl
        · exact absurd he1 he2
        · exact iff_of_true he1 he2
        · exact iff_of_false he2 (not_not.mpr he1)
        · exact absurd he1 he2
      · intro h
        by_cases h1 : (1 : Fin 5) ∈ A
        · exact ⟨⟨1, h1, by decide⟩, ⟨4, h.mp h1, by decide⟩⟩
        · exact ⟨⟨4, not_not.mp (mt h.mpr h1), by decide⟩, ⟨1, h1, by decide⟩⟩
    have h2I : (2 : Fin 6) ∈ A.biUnion theta222Inc \ boundaryLegs theta222Inc A ↔
        (0 : Fin 5) ∈ A ∧ (4 : Fin 5) ∈ A := by
      simp only [Finset.mem_sdiff, Finset.mem_biUnion, h2B]
      constructor
      · rintro ⟨⟨e, he, h2e⟩, hNB⟩
        have hec : e = 0 ∨ e = 4 := hInc2 e h2e
        rcases hec with rfl | rfl
        · exact ⟨he, by_contra fun h4 => hNB (iff_of_true he h4)⟩
        · exact ⟨by_contra fun h0 => hNB (iff_of_false h0 (not_not.mpr he)), he⟩
      · rintro ⟨h0, h4⟩; exact ⟨⟨0, h0, by decide⟩, fun h => h.mp h0 h4⟩
    have h5I : (5 : Fin 6) ∈ A.biUnion theta222Inc \ boundaryLegs theta222Inc A ↔
        (1 : Fin 5) ∈ A ∧ (4 : Fin 5) ∈ A := by
      simp only [Finset.mem_sdiff, Finset.mem_biUnion, h5B]
      constructor
      · rintro ⟨⟨e, he, h5e⟩, hNB⟩
        have hec : e = 1 ∨ e = 4 := hInc5 e h5e
        rcases hec with rfl | rfl
        · exact ⟨he, by_contra fun h4 => hNB (iff_of_true he h4)⟩
        · exact ⟨by_contra fun h1 => hNB (iff_of_false h1 (not_not.mpr he)), he⟩
      · rintro ⟨h1, h4⟩; exact ⟨⟨1, h1, by decide⟩, fun h => h.mp h1 h4⟩
    -- Separate the internal legs `IntSet` into `IntNonC` (non-{2,5}) and optional `2, 5`!
    let IntSet := A.biUnion theta222Inc \ boundaryLegs theta222Inc A
    let IntNonC := IntSet.filter (fun l => ¬ (l = 2 ∨ l = 5))
    let eInt' : LegAssign Dom' IntNonC ≃ LegAssign Dom' IntSet :=
      { toFun := fun w l =>
          if hc : l.1 = 2 ∨ l.1 = 5 then by simp only [Dom', hc, ↓reduceIte]; exact PUnit.unit
          else w ⟨l.1, Finset.mem_filter.mpr ⟨l.2, hc⟩⟩
        invFun := fun w l => w ⟨l.1, (Finset.mem_filter.mp l.2).1⟩
        left_inv := fun w => funext fun ⟨l, hl⟩ => by simp [(Finset.mem_filter.mp hl).2]
        right_inv := fun w => funext fun ⟨l, hl⟩ => by
          by_cases hc : l = 2 ∨ l = 5
          · simp only [hc, ↓reduceDIte]
            have : Subsingleton (Dom' l) := by simp only [Dom', hc, ↓reduceIte]; infer_instance
            exact Subsingleton.elim _ _
          · simp [hc] }
    let hFinU2 : Fintype (if (2 : Fin 6) ∈ IntSet then Dom 2 else PUnit) := by
      split_ifs <;> infer_instance
    let hFinV5 : Fintype (if (5 : Fin 6) ∈ IntSet then Dom 5 else PUnit) := by
      split_ifs <;> infer_instance
    let eInt : (LegAssign Dom' IntNonC ×
        (if (2 : Fin 6) ∈ IntSet then Dom 2 else PUnit) ×
        (if (5 : Fin 6) ∈ IntSet then Dom 5 else PUnit)) ≃ LegAssign Dom IntSet :=
      { toFun := fun ⟨w, uI, vI⟩ l =>
          if h2 : l.1 = 2 then h2.symm ▸ (by simpa only [h2 ▸ l.2, ↓reduceIte] using uI)
          else if h5 : l.1 = 5 then h5.symm ▸ (by simpa only [h5 ▸ l.2, ↓reduceIte] using vI)
          else
            have hnc : ¬ (l.1 = 2 ∨ l.1 = 5) := fun h => h.elim h2 h5
            by simpa only [Dom', hnc, ↓reduceIte] using w ⟨l.1, Finset.mem_filter.mpr ⟨l.2, hnc⟩⟩
        invFun := fun w =>
          (fun l =>
            have hnc := (Finset.mem_filter.mp l.2).2
            by simpa only [Dom', hnc, ↓reduceIte] using w ⟨l.1, (Finset.mem_filter.mp l.2).1⟩,
           if h2 : (2 : Fin 6) ∈ IntSet then by simpa only [h2, ↓reduceIte] using w ⟨2, h2⟩
           else by simp only [h2, ↓reduceIte]; exact PUnit.unit,
           if h5 : (5 : Fin 6) ∈ IntSet then by simpa only [h5, ↓reduceIte] using w ⟨5, h5⟩
           else by simp only [h5, ↓reduceIte]; exact PUnit.unit)
        left_inv := fun ⟨w, uI, vI⟩ => by
          refine Prod.ext (funext fun ⟨l, hl⟩ => ?_) (Prod.ext ?_ ?_)
          · have hnc := (Finset.mem_filter.mp hl).2
            have h2 : l ≠ 2 := fun h => hnc (Or.inl h)
            have h5 : l ≠ 5 := fun h => hnc (Or.inr h)
            simp [h2, h5]
          · by_cases h2 : (2 : Fin 6) ∈ IntSet
            · simp [h2]
            · simp only [h2, ↓reduceDIte]
              have : Subsingleton (if (2 : Fin 6) ∈ IntSet then Dom 2 else PUnit) := by simp only [h2, ↓reduceIte]; infer_instance
              exact Subsingleton.elim _ _
          · by_cases h5 : (5 : Fin 6) ∈ IntSet
            · simp [h5]
            · simp only [h5, ↓reduceDIte]
              have : Subsingleton (if (5 : Fin 6) ∈ IntSet then Dom 5 else PUnit) := by simp only [h5, ↓reduceIte]; infer_instance
              exact Subsingleton.elim _ _
        right_inv := fun w => funext fun ⟨l, hl⟩ => by
          by_cases h2 : l = 2
          · subst h2; simp [hl]
          · by_cases h5 : l = 5
            · subst h5; simp [hl]
            · simp [h2, h5] }
    -- Unfold both sides via `eInt'` and `eInt` and compare termwise for each fixed `w : LegAssign Dom' IntNonC`!
    -- For each `w`, the remaining factors over `e ∈ A` depend on `u : Dom 2` ONLY through sites `0, 4` and on
    -- `v : Dom 5` ONLY through sites `1, 4`!
    have hTerm : ∀ w : LegAssign Dom' IntNonC,
        (∏ e : ↥A, compress T c e.1 (fun l =>
          if h : l.1 ∈ boundaryLegs theta222Inc A then x ⟨l.1, h⟩
          else eInt' w ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, h⟩⟩)) =
        linEval A (fun b =>
          ∑ uI : (if (2 : Fin 6) ∈ IntSet then Dom 2 else PUnit),
          ∑ vI : (if (5 : Fin 6) ∈ IntSet then Dom 5 else PUnit),
            ∏ e : ↥A, T e.1 (fun l =>
              if h : l.1 ∈ boundaryLegs theta222Inc A then b ⟨l.1, h⟩
              else eInt (w, uI, vI) ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, h⟩⟩)) x := by
      intro w
      -- Helper to split a product over `↥A` into `{0, 1, 4}` and the rest `{2, 3}`!
      have hProdSplit : ∀ (φ : ∀ e : Fin 5, e ∈ A → K),
          (∏ e : ↥A, φ e.1 e.2) =
            (if h0 : (0 : Fin 5) ∈ A then φ 0 h0 else 1) *
            (if h1 : (1 : Fin 5) ∈ A then φ 1 h1 else 1) *
            (if h4 : (4 : Fin 5) ∈ A then φ 4 h4 else 1) *
            (if h2 : (2 : Fin 5) ∈ A then φ 2 h2 else 1) *
            (if h3 : (3 : Fin 5) ∈ A then φ 3 h3 else 1) := by
        intro φ
        have hAll : (∏ e : ↥A, φ e.1 e.2) = ∏ e : Fin 5, if h : e ∈ A then φ e h else 1 := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : Fin 5 => e ∈ A)]
          have hOut : (∏ e ∈ Finset.univ.filter (fun e : Fin 5 => ¬ e ∈ A), if h : e ∈ A then φ e h else 1) = 1 := by
            apply Finset.prod_eq_one; intro e he; simp [(Finset.mem_filter.mp he).2]
          rw [hOut, mul_one]
          have hFilt : Finset.univ.filter (fun e : Fin 5 => e ∈ A) = A := by ext e; simp
          rw [hFilt, ← Finset.prod_coe_sort A]
          apply Finset.prod_congr rfl; intro e _; simp [e.2]
        rw [hAll, Fin.prod_univ_five]; ring
      -- For fixed `w`, define the values at sites `0, 1, 2, 3` (depending only on `u` at `0`, `v` at `1`, neither at `2, 3`)!
      let val0 (h0 : (0 : Fin 5) ∈ A) (u : Dom 2) : K :=
        T 0 (fun l =>
          if h2l : l.1 = 2 then h2l.symm ▸ u
          else
            have hnc : ¬ (l.1 = 2 ∨ l.1 = 5) := fun h => h.elim h2l (hNot5Of0 l.1 l.2)
            if hB : l.1 ∈ boundaryLegs theta222Inc A then by simpa only [Dom', hnc, ↓reduceIte] using x ⟨l.1, hB⟩
            else by
              have hIn : l.1 ∈ IntNonC := Finset.mem_filter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨0, h0, l.2⟩, hB⟩, hnc⟩
              simpa only [Dom', hnc, ↓reduceIte] using w ⟨l.1, hIn⟩)
      let val1 (h1 : (1 : Fin 5) ∈ A) (v : Dom 5) : K :=
        T 1 (fun l =>
          if h5l : l.1 = 5 then h5l.symm ▸ v
          else
            have hnc : ¬ (l.1 = 2 ∨ l.1 = 5) := fun h => h.elim (hNot2Of1 l.1 l.2) h5l
            if hB : l.1 ∈ boundaryLegs theta222Inc A then by simpa only [Dom', hnc, ↓reduceIte] using x ⟨l.1, hB⟩
            else by
              have hIn : l.1 ∈ IntNonC := Finset.mem_filter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨1, h1, l.2⟩, hB⟩, hnc⟩
              simpa only [Dom', hnc, ↓reduceIte] using w ⟨l.1, hIn⟩)
      let val2 (h2 : (2 : Fin 5) ∈ A) : K :=
        compress T c 2 (fun l =>
          if hB : l.1 ∈ boundaryLegs theta222Inc A then x ⟨l.1, hB⟩
          else eInt' w ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨2, h2, l.2⟩, hB⟩⟩)
      let val3 (h3 : (3 : Fin 5) ∈ A) : K :=
        compress T c 3 (fun l =>
          if hB : l.1 ∈ boundaryLegs theta222Inc A then x ⟨l.1, hB⟩
          else eInt' w ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨3, h3, l.2⟩, hB⟩⟩)
      let R : K := (if h2 : (2 : Fin 5) ∈ A then val2 h2 else 1) * (if h3 : (3 : Fin 5) ∈ A then val3 h3 else 1)
      -- Match LHS factors with `val0, val1, c, R`!
      have hLHS : (∏ e : ↥A, compress T c e.1 (fun l =>
          if h : l.1 ∈ boundaryLegs theta222Inc A then x ⟨l.1, h⟩
          else eInt' w ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, h⟩⟩)) =
          (if h0 : (0 : Fin 5) ∈ A then ∑ u : Dom 2, f u * val0 h0 u else 1) *
          (if h1 : (1 : Fin 5) ∈ A then ∑ v : Dom 5, g v * val1 h1 v else 1) *
          (if (4 : Fin 5) ∈ A then c else 1) * R := by
        rw [hProdSplit (fun e he => compress T c e (fun l =>
          if h : l.1 ∈ boundaryLegs theta222Inc A then x ⟨l.1, h⟩
          else eInt' w ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, he, l.2⟩, h⟩⟩))]
        simp only [R, ← mul_assoc]
        congr 1; congr 1; congr 1; congr 1
        · by_cases h0 : (0 : Fin 5) ∈ A
          · simp only [h0, ↓reduceDIte, compress, val0]; apply Finset.sum_congr rfl; intro u _; congr 1
            apply congrArg (T 0); funext ⟨l, hl⟩
            by_cases h2l : l = 2
            · simp only [h2l, ↓reduceDIte]
            · have h5l : l ≠ 5 := hNot5Of0 l hl
              by_cases hB : l ∈ boundaryLegs theta222Inc A
              · simp only [h2l, hB, ↓reduceDIte]
              · simp only [h2l, h5l, hB, or_self, ↓reduceDIte, eInt', Equiv.coe_fn_mk]
          · simp [h0]
        · by_cases h1 : (1 : Fin 5) ∈ A
          · simp only [h1, ↓reduceDIte, compress, val1]; apply Finset.sum_congr rfl; intro v _; congr 1
            apply congrArg (T 1); funext ⟨l, hl⟩
            by_cases h5l : l = 5
            · simp only [h5l, ↓reduceDIte]
            · have h2l : l ≠ 2 := hNot2Of1 l hl
              by_cases hB : l ∈ boundaryLegs theta222Inc A
              · simp only [h5l, hB, ↓reduceDIte]
              · simp only [h2l, h5l, hB, or_self, ↓reduceDIte, eInt', Equiv.coe_fn_mk]
          · simp [h1]
      -- Match inner product of RHS for any `(uB, vB, uI, vI)`!
      have hRHSProd : ∀ (uB : Dom 2) (vB : Dom 5)
          (uI : if (2 : Fin 6) ∈ IntSet then Dom 2 else PUnit)
          (vI : if (5 : Fin 6) ∈ IntSet then Dom 5 else PUnit),
          (∏ e : ↥A, T e.1 (fun l =>
            if h : l.1 ∈ boundaryLegs theta222Inc A then liftBdry A x uB vB ⟨l.1, h⟩
            else eInt (w, uI, vI) ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, h⟩⟩)) =
          (if h0 : (0 : Fin 5) ∈ A then
            val0 h0 (if h2i : (2 : Fin 6) ∈ IntSet then by simpa only [h2i, ↓reduceIte] using uI else uB) else 1) *
          (if h1 : (1 : Fin 5) ∈ A then
            val1 h1 (if h5i : (5 : Fin 6) ∈ IntSet then by simpa only [h5i, ↓reduceIte] using vI else vB) else 1) *
          (if (4 : Fin 5) ∈ A then
            c * (f (if h2i : (2 : Fin 6) ∈ IntSet then by simpa only [h2i, ↓reduceIte] using uI else uB) *
                 g (if h5i : (5 : Fin 6) ∈ IntSet then by simpa only [h5i, ↓reduceIte] using vI else vB)) else 1) * R := by
        intro uB vB uI vI
        rw [hProdSplit (fun e he => T e (fun l =>
          if h : l.1 ∈ boundaryLegs theta222Inc A then liftBdry A x uB vB ⟨l.1, h⟩
          else eInt (w, uI, vI) ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, he, l.2⟩, h⟩⟩))]
        simp only [R, ← mul_assoc]
        congr 1
        · congr 1
          · congr 1
            · congr 1
              · by_cases h0 : (0 : Fin 5) ∈ A
                · simp only [h0, ↓reduceDIte, val0]
                  apply congrArg (T 0); funext ⟨l, hl⟩
                  by_cases h2l : l = 2
                  · subst h2l
                    by_cases hB : (2 : Fin 6) ∈ boundaryLegs theta222Inc A
                    · have hNI : (2 : Fin 6) ∉ IntSet := fun hi => (Finset.mem_sdiff.mp hi).2 hB
                      simp [hB, hNI, liftBdry]
                    · have hI : (2 : Fin 6) ∈ IntSet := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨0, h0, by decide⟩, hB⟩
                      simp [hB, hI, eInt]
                  · have h5l : l ≠ 5 := hNot5Of0 l hl
                    by_cases hB : l ∈ boundaryLegs theta222Inc A
                    · simp only [hB, h2l, h5l, ↓reduceDIte, liftBdry]
                    · simp only [hB, h2l, h5l, ↓reduceDIte, eInt, Equiv.coe_fn_mk]
                · simp [h0]
              · by_cases h1 : (1 : Fin 5) ∈ A
                · simp only [h1, ↓reduceDIte, val1]
                  apply congrArg (T 1); funext ⟨l, hl⟩
                  by_cases h5l : l = 5
                  · subst h5l
                    by_cases hB : (5 : Fin 6) ∈ boundaryLegs theta222Inc A
                    · have hNI : (5 : Fin 6) ∉ IntSet := fun hi => (Finset.mem_sdiff.mp hi).2 hB
                      simp [hB, hNI, liftBdry]
                    · have hI : (5 : Fin 6) ∈ IntSet := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨1, h1, by decide⟩, hB⟩
                      simp [hB, hI, eInt]
                  · have h2l : l ≠ 2 := hNot2Of1 l hl
                    by_cases hB : l ∈ boundaryLegs theta222Inc A
                    · simp only [hB, h2l, h5l, ↓reduceDIte, liftBdry]
                    · simp only [hB, h2l, h5l, ↓reduceDIte, eInt, Equiv.coe_fn_mk]
                · simp [h1]
            · by_cases h4 : (4 : Fin 5) ∈ A
              · simp only [h4, ↓reduceDIte, ↓reduceIte]; rw [hT, ← mul_assoc]
                refine congrArg₂ (· * ·) (congrArg (c * ·) (congrArg f ?_)) (congrArg g ?_)
                · by_cases hB : (2 : Fin 6) ∈ boundaryLegs theta222Inc A
                  · have hNI : (2 : Fin 6) ∉ IntSet := fun hi => (Finset.mem_sdiff.mp hi).2 hB
                    simp only [hB, hNI, ↓reduceDIte, liftBdry]
                  · have hI : (2 : Fin 6) ∈ IntSet := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨4, h4, by decide⟩, hB⟩
                    simp only [hB, hI, ↓reduceDIte, eInt, Equiv.coe_fn_mk]
                · by_cases hB : (5 : Fin 6) ∈ boundaryLegs theta222Inc A
                  · have hNI : (5 : Fin 6) ∉ IntSet := fun hi => (Finset.mem_sdiff.mp hi).2 hB
                    simp only [hB, hNI, show (5 : Fin 6) ≠ 2 by decide, ↓reduceDIte, liftBdry]
                  · have hI : (5 : Fin 6) ∈ IntSet := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨4, h4, by decide⟩, hB⟩
                    simp only [hB, hI, show (5 : Fin 6) ≠ 2 by decide, ↓reduceDIte, eInt, Equiv.coe_fn_mk]
              · simp [h4]
          · by_cases h2 : (2 : Fin 5) ∈ A
            · simp only [h2, ↓reduceDIte, val2, compress]
              apply congrArg (T 2); funext ⟨l, hl⟩
              have h2l : l ≠ 2 := (hNotCOf2 l hl).1
              have h5l : l ≠ 5 := (hNotCOf2 l hl).2
              by_cases hB : l ∈ boundaryLegs theta222Inc A
              · simp only [hB, h2l, h5l, ↓reduceDIte, liftBdry]
              · simp only [hB, h2l, h5l, or_self, ↓reduceDIte, eInt, eInt', Equiv.coe_fn_mk]
            · simp [h2]
        · by_cases h3 : (3 : Fin 5) ∈ A
          · simp only [h3, ↓reduceDIte, val3, compress]
            apply congrArg (T 3); funext ⟨l, hl⟩
            have h2l : l ≠ 2 := (hNotCOf3 l hl).1
            have h5l : l ≠ 5 := (hNotCOf3 l hl).2
            by_cases hB : l ∈ boundaryLegs theta222Inc A
            · simp only [hB, h2l, h5l, ↓reduceDIte, liftBdry]
            · simp only [hB, h2l, h5l, or_self, ↓reduceDIte, eInt, eInt', Equiv.coe_fn_mk]
          · simp [h3]
      -- Dispatch the 8 cases of `(0 ∈ A, 1 ∈ A, 4 ∈ A)`!
      rw [hLHS]
      by_cases h0 : (0 : Fin 5) ∈ A <;> by_cases h1 : (1 : Fin 5) ∈ A <;> by_cases h4 : (4 : Fin 5) ∈ A
      · -- `(T, T, T)`: `2 ∈ Int, 5 ∈ Int, 2 ∉ B, 5 ∉ B`
        have h2b : (2 : Fin 6) ∉ boundaryLegs theta222Inc A := mt h2B.mp (fun h => h.mp h0 h4)
        have h5b : (5 : Fin 6) ∉ boundaryLegs theta222Inc A := mt h5B.mp (fun h => h.mp h1 h4)
        have h2i : (2 : Fin 6) ∈ IntSet := h2I.mpr ⟨h0, h4⟩
        have h5i : (5 : Fin 6) ∈ IntSet := h5I.mpr ⟨h1, h4⟩
        simp only [linEval, h2b, h5b, ↓reduceIte, hRHSProd, h0, h1, h4, h2i, h5i, ↓reduceDIte]
        have hEqS : (∑ uI : (if (2 : Fin 6) ∈ IntSet then Dom 2 else PUnit),
            ∑ vI : (if (5 : Fin 6) ∈ IntSet then Dom 5 else PUnit),
              val0 h0 (by simpa only [h2i, ↓reduceIte] using uI) *
              val1 h1 (by simpa only [h5i, ↓reduceIte] using vI) *
              (c * (f (by simpa only [h2i, ↓reduceIte] using uI) *
                    g (by simpa only [h5i, ↓reduceIte] using vI))) * R) =
            ∑ u : Dom 2, ∑ v : Dom 5, val0 h0 u * val1 h1 v * (c * (f u * g v)) * R := by
          let e2 : Dom 2 ≃ (if (2 : Fin 6) ∈ IntSet then Dom 2 else PUnit) := Equiv.cast (by simp [h2i])
          let e5 : Dom 5 ≃ (if (5 : Fin 6) ∈ IntSet then Dom 5 else PUnit) := Equiv.cast (by simp [h5i])
          rw [← Equiv.sum_comp e2]; apply Finset.sum_congr rfl; intro u _
          rw [← Equiv.sum_comp e5]; apply Finset.sum_congr rfl; intro v _
          simp [e2, e5]
        rw [hEqS]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro u _
        simp_rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro v _; ring
      · -- `(T, T, F)`: `2 ∈ B, 5 ∈ B, 2 ∉ Int, 5 ∉ Int`
        have h2b : (2 : Fin 6) ∈ boundaryLegs theta222Inc A := h2B.mpr (iff_of_true h0 h4)
        have h5b : (5 : Fin 6) ∈ boundaryLegs theta222Inc A := h5B.mpr (iff_of_true h1 h4)
        have h2i : (2 : Fin 6) ∉ IntSet := mt h2I.mp (fun h => h4 h.2)
        have h5i : (5 : Fin 6) ∉ IntSet := mt h5I.mp (fun h => h4 h.2)
        simp only [linEval, h2b, h5b, h0, h1, h4, h2i, h5i, ↓reduceIte, ↓reduceDIte, hRHSProd,
          mul_one]
        let e2 : PUnit ≃ (if (2 : Fin 6) ∈ IntSet then Dom 2 else PUnit) := Equiv.cast (by simp [h2i])
        let e5 : PUnit ≃ (if (5 : Fin 6) ∈ IntSet then Dom 5 else PUnit) := Equiv.cast (by simp [h5i])
        simp_rw [← Equiv.sum_comp e2, Fintype.sum_unique (ι := PUnit),
          ← Equiv.sum_comp e5, Fintype.sum_unique (ι := PUnit)]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro u _
        simp_rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro v _; ring
      · -- `(T, F, T)`: `2 ∈ Int, 5 ∈ B, 2 ∉ B, 5 ∉ Int`
        have h2b : (2 : Fin 6) ∉ boundaryLegs theta222Inc A := mt h2B.mp (fun h => h.mp h0 h4)
        have h5b : (5 : Fin 6) ∈ boundaryLegs theta222Inc A := h5B.mpr (iff_of_false h1 (not_not.mpr h4))
        have h2i : (2 : Fin 6) ∈ IntSet := h2I.mpr ⟨h0, h4⟩
        have h5i : (5 : Fin 6) ∉ IntSet := mt h5I.mp (fun h => h1 h.1)
        simp only [linEval, h2b, h5b, h0, h1, h4, h2i, h5i, ↓reduceIte, ↓reduceDIte, hRHSProd, mul_one]
        let e2 : Dom 2 ≃ (if (2 : Fin 6) ∈ IntSet then Dom 2 else PUnit) := Equiv.cast (by simp [h2i])
        let e5 : PUnit ≃ (if (5 : Fin 6) ∈ IntSet then Dom 5 else PUnit) := Equiv.cast (by simp [h5i])
        rw [← Equiv.sum_comp e2, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro u _
        rw [← Equiv.sum_comp e5, Fintype.sum_unique (ι := PUnit)]
        simp only [e2, eqMp_equivCast_apply]
        field_simp [hv₀]
      · -- `(T, F, F)`: `2 ∈ B, 5 ∉ B, 2 ∉ Int, 5 ∉ Int`
        have h2b : (2 : Fin 6) ∈ boundaryLegs theta222Inc A := h2B.mpr (iff_of_true h0 h4)
        have h5b : (5 : Fin 6) ∉ boundaryLegs theta222Inc A := mt h5B.mp (fun h => h1 (h.mpr h4))
        have h2i : (2 : Fin 6) ∉ IntSet := mt h2I.mp (fun h => h4 h.2)
        have h5i : (5 : Fin 6) ∉ IntSet := mt h5I.mp (fun h => h4 h.2)
        simp only [linEval, h2b, h5b, h0, h1, h4, h2i, ↓reduceIte, ↓reduceDIte, hRHSProd, mul_one]
        let e2 : PUnit ≃ (if (2 : Fin 6) ∈ IntSet then Dom 2 else PUnit) := Equiv.cast (by simp [h2i])
        let e5 : PUnit ≃ (if (5 : Fin 6) ∈ IntSet then Dom 5 else PUnit) := Equiv.cast (by simp [h5i])
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro u _
        rw [← Equiv.sum_comp e2, Fintype.sum_unique (ι := PUnit), ← Equiv.sum_comp e5, Fintype.sum_unique (ι := PUnit)]; ring
      · -- `(F, T, T)`: `2 ∈ B, 5 ∈ Int, 5 ∉ B, 2 ∉ Int`
        have h2b : (2 : Fin 6) ∈ boundaryLegs theta222Inc A := h2B.mpr (iff_of_false h0 (not_not.mpr h4))
        have h5b : (5 : Fin 6) ∉ boundaryLegs theta222Inc A := mt h5B.mp (fun h => h.mp h1 h4)
        have h2i : (2 : Fin 6) ∉ IntSet := mt h2I.mp (fun h => h0 h.1)
        have h5i : (5 : Fin 6) ∈ IntSet := h5I.mpr ⟨h1, h4⟩
        simp only [linEval, h2b, h5b, h0, h1, h4, h2i, h5i, ↓reduceIte, ↓reduceDIte, hRHSProd, one_mul]
        let e2 : PUnit ≃ (if (2 : Fin 6) ∈ IntSet then Dom 2 else PUnit) := Equiv.cast (by simp [h2i])
        let e5 : Dom 5 ≃ (if (5 : Fin 6) ∈ IntSet then Dom 5 else PUnit) := Equiv.cast (by simp [h5i])
        rw [← Equiv.sum_comp e2, Fintype.sum_unique (ι := PUnit), ← Equiv.sum_comp e5,
            Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro v _
        simp only [e5, eqMp_equivCast_apply]
        field_simp [hu₀]
      · -- `(F, T, F)`: `2 ∉ B, 5 ∈ B, 2 ∉ Int, 5 ∉ Int`
        have h2b : (2 : Fin 6) ∉ boundaryLegs theta222Inc A := mt h2B.mp (fun h => h0 (h.mpr h4))
        have h5b : (5 : Fin 6) ∈ boundaryLegs theta222Inc A := h5B.mpr (iff_of_true h1 h4)
        have h2i : (2 : Fin 6) ∉ IntSet := mt h2I.mp (fun h => h4 h.2)
        have h5i : (5 : Fin 6) ∉ IntSet := mt h5I.mp (fun h => h4 h.2)
        simp only [linEval, h2b, h5b, h0, h1, h4, h5i, ↓reduceIte, ↓reduceDIte, hRHSProd, one_mul, mul_one]
        let e2 : PUnit ≃ (if (2 : Fin 6) ∈ IntSet then Dom 2 else PUnit) := Equiv.cast (by simp [h2i])
        let e5 : PUnit ≃ (if (5 : Fin 6) ∈ IntSet then Dom 5 else PUnit) := Equiv.cast (by simp [h5i])
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro v _
        rw [← Equiv.sum_comp e2, Fintype.sum_unique (ι := PUnit), ← Equiv.sum_comp e5, Fintype.sum_unique (ι := PUnit)]; ring
      · -- `(F, F, T)`: `2 ∈ B, 5 ∈ B, 2 ∉ Int, 5 ∉ Int`
        have h2b : (2 : Fin 6) ∈ boundaryLegs theta222Inc A := h2B.mpr (iff_of_false h0 (not_not.mpr h4))
        have h5b : (5 : Fin 6) ∈ boundaryLegs theta222Inc A := h5B.mpr (iff_of_false h1 (not_not.mpr h4))
        have h2i : (2 : Fin 6) ∉ IntSet := mt h2I.mp (fun h => h0 h.1)
        have h5i : (5 : Fin 6) ∉ IntSet := mt h5I.mp (fun h => h1 h.1)
        simp only [linEval, h2b, h5b, h0, h1, h4, h2i, h5i, ↓reduceIte, ↓reduceDIte, hRHSProd, one_mul]
        let e2 : PUnit ≃ (if (2 : Fin 6) ∈ IntSet then Dom 2 else PUnit) := Equiv.cast (by simp [h2i])
        let e5 : PUnit ≃ (if (5 : Fin 6) ∈ IntSet then Dom 5 else PUnit) := Equiv.cast (by simp [h5i])
        rw [← Equiv.sum_comp e2, Fintype.sum_unique (ι := PUnit), ← Equiv.sum_comp e5, Fintype.sum_unique (ι := PUnit)]
        field_simp [hu₀, hv₀]
      · -- `(F, F, F)`: `2 ∉ B, 5 ∉ B, 2 ∉ Int, 5 ∉ Int`
        have h2b : (2 : Fin 6) ∉ boundaryLegs theta222Inc A := mt h2B.mp (fun h => h0 (h.mpr h4))
        have h5b : (5 : Fin 6) ∉ boundaryLegs theta222Inc A := mt h5B.mp (fun h => h1 (h.mpr h4))
        have h2i : (2 : Fin 6) ∉ IntSet := mt h2I.mp (fun h => h4 h.2)
        have h5i : (5 : Fin 6) ∉ IntSet := mt h5I.mp (fun h => h4 h.2)
        simp only [linEval, h2b, h5b, h0, h1, h4, ↓reduceIte, ↓reduceDIte, hRHSProd, one_mul]
        let e2 : PUnit ≃ (if (2 : Fin 6) ∈ IntSet then Dom 2 else PUnit) := Equiv.cast (by simp [h2i])
        let e5 : PUnit ≃ (if (5 : Fin 6) ∈ IntSet then Dom 5 else PUnit) := Equiv.cast (by simp [h5i])
        rw [← Equiv.sum_comp e2, Fintype.sum_unique (ι := PUnit), ← Equiv.sum_comp e5, Fintype.sum_unique (ι := PUnit)]
    -- Sum `hTerm w` over `w : LegAssign Dom' IntNonC` and commute `linEval A` with `∑ w`!
    have hLinSum : ∀ (Φ : LegAssign Dom' IntNonC → LegAssign Dom (boundaryLegs theta222Inc A) → K),
        (∑ w : LegAssign Dom' IntNonC, linEval A (Φ w) x) =
          linEval A (fun b => ∑ w : LegAssign Dom' IntNonC, Φ w b) x := by
      intro Φ
      unfold linEval
      split_ifs
      · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro u _
        rw [Finset.sum_comm]
      · rw [← Finset.mul_sum]; congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      · rw [← Finset.mul_sum]; congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      · rw [← Finset.mul_sum]
      · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      · rw [← Finset.mul_sum]
      · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      · rw [← Finset.mul_sum]
      · rfl
    let Φ : LegAssign Dom' IntNonC → LegAssign Dom (boundaryLegs theta222Inc A) → K := fun w b =>
      ∑ uI : (if (2 : Fin 6) ∈ IntSet then Dom 2 else PUnit),
      ∑ vI : (if (5 : Fin 6) ∈ IntSet then Dom 5 else PUnit),
        ∏ e : ↥A, T e.1 (fun l =>
          if h : l.1 ∈ boundaryLegs theta222Inc A then b ⟨l.1, h⟩
          else eInt (w, uI, vI) ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, h⟩⟩)
    have hPhiEq : (fun b => ∑ w : LegAssign Dom' IntNonC, Φ w b) =
        evalSubTNK theta222Inc T A (boundaryLegs theta222Inc A) := by
      funext b
      dsimp only [Φ]; unfold evalSubTNK
      rw [← Equiv.sum_comp eInt, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro w _
      rw [Fintype.sum_prod_type]
    calc evalSubTNK theta222Inc (compress T c) A (boundaryLegs theta222Inc A) x
        = ∑ w : LegAssign Dom' IntNonC,
            ∏ e : ↥A, compress T c e.1 (fun l =>
              if h : l.1 ∈ boundaryLegs theta222Inc A then x ⟨l.1, h⟩
              else eInt' w ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, h⟩⟩) := by
          unfold evalSubTNK; rw [← Equiv.sum_comp eInt']
      _ = ∑ w : LegAssign Dom' IntNonC, linEval A (Φ w) x :=
          Finset.sum_congr rfl fun w _ => hTerm w
      _ = linEval A (fun b => ∑ w : LegAssign Dom' IntNonC, Φ w b) x :=
          hLinSum Φ
      _ = linEval A (evalSubTNK theta222Inc T A (boundaryLegs theta222Inc A)) x := by
          rw [hPhiEq]
  refine ⟨Dom', hFinDom', hDecDom',
    by rw [Fintype.card_congr (Equiv.cast (show Dom' 2 = PUnit by simp [Dom'])), Fintype.card_punit],
    by rw [Fintype.card_congr (Equiv.cast (show Dom' 5 = PUnit by simp [Dom'])), Fintype.card_punit],
    compress T₀ c₀, compress T₁ c₁, ?_, ?_⟩
  · intro A hA; funext x
    rw [hSubCompress T₀ c₀ (fun y => (hRank1 y).1) A x,
        hSubCompress T₁ c₁ (fun y => (hRank1 y).2) A x, hPrem A hA]
  · intro hEq; apply hSep; funext xEmp
    have hxEmp : xEmp = emptyLegAssign := funext fun l => nomatch l.2
    rw [hxEmp]
    have hVal := congrFun hEq emptyLegAssign
    have hFullEq : ∀ (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)) (c : K),
        (∀ y : LegAssign Dom (theta222Inc 4), T 4 y = c * (f (y ⟨2, by decide⟩) * g (y ⟨5, by decide⟩))) →
        evalFullTNK theta222Inc (compress T c) ∅ emptyLegAssign = evalFullTNK theta222Inc T ∅ emptyLegAssign := by
      intro T c hT
      have hU := hSubCompress T c hT Finset.univ
        (fun l => False.elim (Finset.notMem_empty l.1 (boundaryLegs_univ theta222Inc ▸ l.2)))
      have hB2 : (2 : Fin 6) ∉ boundaryLegs theta222Inc Finset.univ := by rw [boundaryLegs_univ]; simp
      have hB5 : (5 : Fin 6) ∉ boundaryLegs theta222Inc Finset.univ := by rw [boundaryLegs_univ]; simp
      simp only [linEval, hB2, hB5, ↓reduceIte] at hU
      unfold evalFullTNK
      have hCastEq : castLeg (boundaryLegs_univ theta222Inc).symm (emptyLegAssign (Dom := Dom')) =
          (fun l => False.elim (Finset.notMem_empty l.1 (boundaryLegs_univ theta222Inc ▸ l.2))) :=
        funext fun l => False.elim (Finset.notMem_empty l.1 (boundaryLegs_univ theta222Inc ▸ l.2))
      rw [evalSubTNK_congr_set theta222Inc (compress T c) rfl (boundaryLegs_univ theta222Inc).symm,
          hCastEq, hU, evalSubTNK_congr_set theta222Inc T rfl (boundaryLegs_univ theta222Inc)]
      congr 1; funext l; exact nomatch l.2
    rw [hFullEq T₀ c₀ (fun y => (hRank1 y).1), hFullEq T₁ c₁ (fun y => (hRank1 y).2)] at hVal
    exact hVal

/-! #### Sharp Disjoint-Mask Mixed `Θ(2,2,2)` Witness (`15b-mixed.md`, `verify_mixed.py`) -/

/-- The 5 connected exact-boundary scopes `{HKac, HKab, HKb, Hab, Kb}` on `theta222Inc`. -/
def mixedThetaSharpPrem : Finset (Finset (Fin 5)) :=
  {{0, 1, 2, 4}, {0, 1, 2, 3}, {0, 1, 3}, {0, 2, 3}, {1, 3}}

/-- `1_univ` belongs to the integer row lattice of `mixedThetaSharpPrem`:
`HKac - HKab + Hab + Kb = (1, 1, 1, 1, 1)`. -/
theorem mixedThetaSharp_insideLattice : InIntRowLattice mixedThetaSharpPrem := by
  let c : Finset (Fin 5) → ℤ := fun A =>
    if A = {0, 1, 2, 4} then 1
    else if A = {0, 1, 2, 3} then -1
    else if A = {0, 2, 3} then 1
    else if A = {1, 3} then 1
    else 0
  refine ⟨c, fun e => ?_⟩
  fin_cases e <;> decide

/-- Over **EVERY** field `K` (in particular `ℝ` and `ℂ`), `mixedThetaSharpPrem` has NO
dimension-1 separating twin! -/
theorem mixedThetaSharp_not_twinLE_one (K : Type) [Field K] :
    ¬ TwinLE K theta222Inc mixedThetaSharpPrem 1 :=
  not_twinLE_one_of_intRowLattice theta222_active mixedThetaSharp_insideLattice

set_option maxHeartbeats 400000 in
/-- **HEADLINE THEOREM 4B (`mixedThetaSharp_twin_two`):**
Explicit `d = 2` separating twin on `mixedThetaSharpPrem` over ANY field `K` with `2 ≠ 0` and
`3 ≠ 0` (in particular `ℚ`, `ℝ`, `ℂ`), with all 17 boundary cells matching and exact full targets
`4 ≠ 16`! -/
theorem mixedThetaSharp_twin_two (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    TwinLE K theta222Inc mixedThetaSharpPrem 2 := by
  let Dom : Fin 6 → Type := fun l => if l = 2 ∨ l = 5 then PUnit else Fin 2
  let hFinDom : ∀ l : Fin 6, Fintype (Dom l) := fun l => by
    dsimp only [Dom]; split_ifs <;> infer_instance
  let hDecDom : ∀ l : Fin 6, DecidableEq (Dom l) := fun l => by
    dsimp only [Dom]; split_ifs <;> infer_instance
  have hDim : ∀ l : Fin 6, Fintype.card (Dom l) ≤ 2 := by
    intro l; by_cases h : l = 2 ∨ l = 5
    · rw [Fintype.card_congr (Equiv.cast (show Dom l = PUnit by simp only [Dom, h, ↓reduceIte])), Fintype.card_punit]; omega
    · rw [Fintype.card_congr (Equiv.cast (show Dom l = Fin 2 by simp only [Dom, h, ↓reduceIte])), Fintype.card_fin]
  let diag2 (d0 d1 : K) : Matrix (Fin 2) (Fin 2) K := !![d0, 0; 0, d1]
  let S₀ : Fin 4 → Matrix (Fin 2) (Fin 2) K
    | 0 => diag2 3 1
    | 1 => diag2 2 (-2)
    | 2 => diag2 2 (-2)
    | 3 => diag2 (1 / 2) (-1 / 2)
  let S₁ : Fin 4 → Matrix (Fin 2) (Fin 2) K
    | 0 => diag2 3 1
    | 1 => 1
    | 2 => 1
    | 3 => 1
  let C₀ := mkCycleMatTN S₀
  let C₁ := mkCycleMatTN S₁
  let T₀ := liftC4ToTheta C₀ (1 : K)
  let T₁ := liftC4ToTheta C₁ (4 : K)
  have hSub2 : Subsingleton (Dom 2) := by simp only [Dom, true_or, ↓reduceIte]; infer_instance
  have hSub5 : Subsingleton (Dom 5) := by simp only [Dom, or_true, ↓reduceIte]; infer_instance
  have hProjEq : ∀ (C : ∀ i : Fin 4, HNTensorK K (fun _ => Fin 2) (cycleInc 4 i)) (c : K) (i : Fin 4),
      projThetaToC4 (Dom := Dom) PUnit.unit PUnit.unit (liftC4ToTheta C c) i =
        fun x => C i (fun l => by
          have hnc : ¬ (c4LegToTheta l.1 = 2 ∨ c4LegToTheta l.1 = 5) :=
            fun h => h.elim (c4LegToTheta_ne_c l.1).1 (c4LegToTheta_ne_c l.1).2
          simpa only [Dom, hnc, ↓reduceIte] using x l) := by
    intro C c i; funext x
    fin_cases i <;>
      (dsimp only [projThetaToC4, liftC4ToTheta, c4ToTheta]
       simp only [show (0 : Fin 5) ≠ 4 by decide, show (1 : Fin 5) ≠ 4 by decide,
         show (2 : Fin 5) ≠ 4 by decide, show (3 : Fin 5) ≠ 4 by decide, ↓reduceDIte]
       apply congrArg (C _); funext ⟨l, hl⟩; fin_cases l <;> simp [c4LegToTheta])
  have hEvalLift : ∀ (C : ∀ i : Fin 4, HNTensorK K (fun _ => Fin 2) (cycleInc 4 i)) (c : K)
      (A' : Finset (Fin 4)) (O' : Finset (Fin 4))
      (x : LegAssign (fun l => Dom (c4LegToTheta l)) O'),
      evalSubTNK (cycleInc 4) (projThetaToC4 (Dom := Dom) PUnit.unit PUnit.unit (liftC4ToTheta C c)) A' O' x =
        evalSubTNK (cycleInc 4) C A' O' (fun l => by
          have hnc : ¬ (c4LegToTheta l.1 = 2 ∨ c4LegToTheta l.1 = 5) :=
            fun h => h.elim (c4LegToTheta_ne_c l.1).1 (c4LegToTheta_ne_c l.1).2
          simpa only [Dom, hnc, ↓reduceIte] using x l) := by
    intro C c A' O' x
    let eD : ∀ l : Fin 4, Dom (c4LegToTheta l) ≃ Fin 2 := fun l =>
      Equiv.cast (by
        have hnc : ¬ (c4LegToTheta l = 2 ∨ c4LegToTheta l = 5) :=
          fun h => h.elim (c4LegToTheta_ne_c l).1 (c4LegToTheta_ne_c l).2
        simp only [Dom, hnc, ↓reduceIte])
    let eW : LegAssign (fun _ => Fin 2) (A'.biUnion (cycleInc 4) \ O') ≃
        LegAssign (fun l => Dom (c4LegToTheta l)) (A'.biUnion (cycleInc 4) \ O') :=
      Equiv.piCongrRight (fun l => (eD l.1).symm)
    unfold evalSubTNK
    rw [← Equiv.sum_comp eW]
    apply Finset.sum_congr rfl; intro w _
    apply Finset.prod_congr rfl; intro ⟨i, _⟩ _
    rw [hProjEq C c i]
    apply congrArg (C i); funext ⟨l, hl⟩
    by_cases hO : l ∈ O'
    · simp [hO]
    · simp only [hO, ↓reduceDIte, eW, Equiv.piCongrRight_apply]
      dsimp only [eD, id_eq]
      exact cast_equivCast_symm _ _
  -- Check the 4 open-arc matrix identities and full trace identity directly!
  have hfn0 : finNat 4 0 = (0 : Fin 4) := rfl
  have hfn1 : finNat 4 1 = (1 : Fin 4) := rfl
  have hfn2 : finNat 4 2 = (2 : Fin 4) := rfl
  have hfn3 : finNat 4 3 = (3 : Fin 4) := rfl
  have h21 : (2 : Fin 4) + (1 : Fin 4) = 3 := rfl
  have h22 : (2 : Fin 4) + (2 : Fin 4) = 0 := rfl
  have h31 : (3 : Fin 4) + (1 : Fin 4) = 0 := rfl
  have h32 : (3 : Fin 4) + (2 : Fin 4) = 1 := rfl
  have hArcHKac : arcMatProd S₀ 0 3 = (4 : K) • arcMatProd S₁ 0 3 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [arcMatProd, hfn0, hfn1, hfn2, S₀, S₁, diag2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hArcHKb : arcMatProd S₀ 2 3 = arcMatProd S₁ 2 3 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [arcMatProd, hfn0, hfn1, hfn2, h21, h22, S₀, S₁, diag2, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [h2]
  have hArcHab : arcMatProd S₀ 3 3 = arcMatProd S₁ 3 3 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [arcMatProd, hfn0, hfn1, hfn2, h31, h32, S₀, S₁, diag2, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [h2]
  have hArcKb : arcMatProd S₀ 2 2 = arcMatProd S₁ 2 2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [arcMatProd, hfn0, hfn1, h21, S₀, S₁, diag2, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [h2]
  have hTr0 : evalFullTNK (cycleInc 4) C₀ ∅ emptyLegAssign = (4 : K) := by
    rw [evalFullTNK_mkCycleMatTN (by omega : 2 ≤ 4) S₀]
    simp [arcMatProd, hfn0, hfn1, hfn2, hfn3, S₀, diag2, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_two]
    field_simp [h2]; ring
  have hTr1 : evalFullTNK (cycleInc 4) C₁ ∅ emptyLegAssign = (4 : K) := by
    rw [evalFullTNK_mkCycleMatTN (by omega : 2 ≤ 4) S₁]
    simp [arcMatProd, hfn0, hfn1, hfn2, hfn3, S₁, diag2, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_two]
    ring
  refine ⟨Dom, hFinDom, hDecDom, hDim, T₀, T₁, ?_, ?_⟩
  · intro A hA; funext x
    rw [evalSubTNK_theta222_scalarArm hSub2 hSub5 PUnit.unit PUnit.unit T₀ A x,
        evalSubTNK_theta222_scalarArm hSub2 hSub5 PUnit.unit PUnit.unit T₁ A x,
        hEvalLift C₀ 1, hEvalLift C₁ 4]
    have hC0Val : ∀ y, T₀ 4 y = 1 := fun _ => by simp [T₀, liftC4ToTheta]
    have hC1Val : ∀ y, T₁ 4 y = 4 := fun _ => by simp [T₁, liftC4ToTheta]
    rw [hC0Val, hC1Val]
    -- Helper to reduce any open-arc contraction to `arcMatProd`:
    have hArcEval : ∀ (S : Fin 4 → Matrix (Fin 2) (Fin 2) K) (a : OpenArc 4)
        (hFac : pullThetaToC4 A = a.arcFactors)
        (hBdry : boundaryLegs (cycleInc 4) (pullThetaToC4 A) = a.arcBoundary)
        (y : LegAssign (fun _ => Fin 2) (boundaryLegs (cycleInc 4) (pullThetaToC4 A))),
        evalSubTNK (cycleInc 4) (mkCycleMatTN S) (pullThetaToC4 A)
            (boundaryLegs (cycleInc 4) (pullThetaToC4 A)) y =
          (arcMatProd S a.start a.len)
            (y ⟨a.arcEnd, hBdry.symm ▸ by simp [OpenArc.arcBoundary]⟩)
            (y ⟨a.start, hBdry.symm ▸ by simp [OpenArc.arcBoundary]⟩) := by
      intro S a hFac hBdry y
      rw [evalSubTNK_congr_set (cycleInc 4) (mkCycleMatTN S) hFac hBdry]
      have hSub : evalSubTNK (cycleInc 4) (mkCycleMatTN S) a.arcFactors a.arcBoundary
          (castLeg hBdry y) =
          cycleArcMapK (by omega : 2 ≤ 4) (mkCycleMatTN S) a.start a.len
            (Pi.single (y ⟨a.start, hBdry.symm ▸ by simp [OpenArc.arcBoundary]⟩) 1)
            (y ⟨a.arcEnd, hBdry.symm ▸ by simp [OpenArc.arcBoundary]⟩) := by
        rw [evalSubTNK_openArc_eq_arcMapK (by omega : 2 ≤ 4) (mkCycleMatTN S) a]
        congr 1; funext ⟨l, hl⟩
        by_cases hs : l = a.start
        · subst hs; simp [castLeg]
        · have he : l = a.arcEnd := (by simpa [OpenArc.arcBoundary] using hl : l = a.start ∨ l = a.arcEnd).resolve_left hs
          subst he; simp [castLeg, hs]
      rw [hSub, cycleArcMapK_mkCycleMatTN (by omega : 2 ≤ 4) S]
      simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hArcEq : ∀ (a : OpenArc 4)
        (hFac : pullThetaToC4 A = a.arcFactors)
        (hBdry : boundaryLegs (cycleInc 4) (pullThetaToC4 A) = a.arcBoundary)
        (c : K) (hMat : arcMatProd S₀ a.start a.len = c • arcMatProd S₁ a.start a.len)
        (y : LegAssign (fun _ => Fin 2) (boundaryLegs (cycleInc 4) (pullThetaToC4 A))),
        evalSubTNK (cycleInc 4) C₀ (pullThetaToC4 A) (boundaryLegs (cycleInc 4) (pullThetaToC4 A)) y =
          c * evalSubTNK (cycleInc 4) C₁ (pullThetaToC4 A) (boundaryLegs (cycleInc 4) (pullThetaToC4 A)) y := by
      intro a hFac hBdry c hMat y
      rw [hArcEval S₀ a hFac hBdry y, hArcEval S₁ a hFac hBdry y, hMat, Matrix.smul_apply, smul_eq_mul]
    have hArcEq1 : ∀ (a : OpenArc 4)
        (hFac : pullThetaToC4 A = a.arcFactors)
        (hBdry : boundaryLegs (cycleInc 4) (pullThetaToC4 A) = a.arcBoundary)
        (hMat : arcMatProd S₀ a.start a.len = arcMatProd S₁ a.start a.len)
        (y : LegAssign (fun _ => Fin 2) (boundaryLegs (cycleInc 4) (pullThetaToC4 A))),
        evalSubTNK (cycleInc 4) C₀ (pullThetaToC4 A) (boundaryLegs (cycleInc 4) (pullThetaToC4 A)) y =
          evalSubTNK (cycleInc 4) C₁ (pullThetaToC4 A) (boundaryLegs (cycleInc 4) (pullThetaToC4 A)) y := by
      intro a hFac hBdry hMat y
      rw [hArcEval S₀ a hFac hBdry y, hArcEval S₁ a hFac hBdry y, hMat]
    simp only [mixedThetaSharpPrem, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl
    · -- `HKac = {0, 1, 2, 4}`: open arc `0 → 3` (len 3), weight `4`!
      simp only [show (4 : Fin 5) ∈ ({0, 1, 2, 4} : Finset (Fin 5)) by decide, ↓reduceIte, one_mul]
      have hFac : pullThetaToC4 ({0, 1, 2, 4} : Finset (Fin 5)) =
          (OpenArc.mk (0 : Fin 4) 3 (by decide) (by decide)).arcFactors := by decide
      exact hArcEq ⟨0, 3, by decide, by decide⟩ hFac (by rw [hFac]; decide) 4 hArcHKac _
    · -- `HKab = {0, 1, 2, 3}`: full 4-cycle trace (`4 = 4`)!
      simp only [show (4 : Fin 5) ∉ ({0, 1, 2, 3} : Finset (Fin 5)) by decide, ↓reduceIte, one_mul]
      have hPull : pullThetaToC4 ({0, 1, 2, 3} : Finset (Fin 5)) = Finset.univ := by decide
      have hBdry : boundaryLegs (cycleInc 4) (pullThetaToC4 ({0, 1, 2, 3} : Finset (Fin 5))) = ∅ := by
        rw [hPull, boundaryLegs_univ]
      rw [evalSubTNK_congr_set (cycleInc 4) C₀ hPull hBdry,
          evalSubTNK_congr_set (cycleInc 4) C₁ hPull hBdry,
          evalSubTNK_univ_empty_eq_full (cycleInc 4) C₀,
          evalSubTNK_univ_empty_eq_full (cycleInc 4) C₁]
      exact hTr0.trans hTr1.symm
    · -- `HKb = {0, 1, 3}`: open arc `2 → 1` (len 3)!
      simp only [show (4 : Fin 5) ∉ ({0, 1, 3} : Finset (Fin 5)) by decide, ↓reduceIte, one_mul]
      have hFac : pullThetaToC4 ({0, 1, 3} : Finset (Fin 5)) =
          (OpenArc.mk (2 : Fin 4) 3 (by decide) (by decide)).arcFactors := by decide
      exact hArcEq1 ⟨2, 3, by decide, by decide⟩ hFac (by rw [hFac]; decide) hArcHKb _
    · -- `Hab = {0, 2, 3}`: open arc `3 → 2` (len 3)!
      simp only [show (4 : Fin 5) ∉ ({0, 2, 3} : Finset (Fin 5)) by decide, ↓reduceIte, one_mul]
      have hFac : pullThetaToC4 ({0, 2, 3} : Finset (Fin 5)) =
          (OpenArc.mk (3 : Fin 4) 3 (by decide) (by decide)).arcFactors := by decide
      exact hArcEq1 ⟨3, 3, by decide, by decide⟩ hFac (by rw [hFac]; decide) hArcHab _
    · -- `Kb = {1, 3}`: open arc `2 → 0` (len 2)!
      simp only [show (4 : Fin 5) ∉ ({1, 3} : Finset (Fin 5)) by decide, ↓reduceIte, one_mul]
      have hFac : pullThetaToC4 ({1, 3} : Finset (Fin 5)) =
          (OpenArc.mk (2 : Fin 4) 2 (by decide) (by decide)).arcFactors := by decide
      exact hArcEq1 ⟨2, 2, by decide, by decide⟩ hFac (by rw [hFac]; decide) hArcKb _
  · -- Full targets: `4 ≠ 16`!
    intro hEq
    have hVal := congrFun hEq emptyLegAssign
    have hLiftFull : ∀ (C : ∀ i : Fin 4, HNTensorK K (fun _ => Fin 2) (cycleInc 4 i)) (c : K),
        evalFullTNK theta222Inc (liftC4ToTheta C c) ∅ emptyLegAssign =
          c * evalFullTNK (cycleInc 4) C ∅ emptyLegAssign := by
      intro C c
      have hE := evalSubTNK_theta222_scalarArm hSub2 hSub5 PUnit.unit PUnit.unit (liftC4ToTheta C c) Finset.univ
        (fun l => False.elim (Finset.notMem_empty l.1 (boundaryLegs_univ theta222Inc ▸ l.2)))
      have hPullU : pullThetaToC4 Finset.univ = Finset.univ := by ext i; simp [pullThetaToC4]
      have hL : evalFullTNK theta222Inc (liftC4ToTheta C c) ∅ emptyLegAssign =
          evalSubTNK theta222Inc (liftC4ToTheta C c) Finset.univ (boundaryLegs theta222Inc Finset.univ)
            (fun l => False.elim (Finset.notMem_empty l.1 (boundaryLegs_univ theta222Inc ▸ l.2))) := by
        unfold evalFullTNK
        exact evalSubTNK_congr_set theta222Inc _ rfl (boundaryLegs_univ theta222Inc).symm _
      rw [hL, hE, hEvalLift C c]
      simp only [Finset.mem_univ, ↓reduceIte, liftC4ToTheta, ↓reduceDIte]
      apply congrArg (c * ·)
      unfold evalFullTNK
      exact (evalSubTNK_congr_set (cycleInc 4) C hPullU (by rw [hPullU, boundaryLegs_univ]) _).trans
        (congrArg (evalSubTNK (cycleInc 4) C Finset.univ ∅) (funext fun l => nomatch l.2))
    rw [hLiftFull C₀ 1, hLiftFull C₁ 4, hTr0, hTr1] at hVal
    have h12 : (12 : K) = 0 := by linear_combination -hVal
    have hMul : (2 : K) * (2 : K) * (3 : K) = 0 := by linear_combination h12
    exact mul_ne_zero (mul_ne_zero h2 h2) h3 hMul

end Part4cMixedTheta222

/-! ### 4d. Non-Rectangular `C₃ ∨ C₄` Scalar-Lobe / Open-Path Block Decomposition `d = 2`
###       Reduction & Sharp Witness (`15b-figure-eight.md`) -/

section Part4dNonRectangularFigureEight

/-- Existence of a separating twin on `figure8Inc m n` where every wire of lobe 1 is scalar (`card = 1`). -/
def HasScalarLobe1Twin (K : Type) [Field K] (m n : ℕ) [NeZero m] [NeZero n]
    (P : Finset (Finset (Fig8Site m n))) : Prop :=
  ∃ (Dom : Fig8Leg m n → Type) (_ : ∀ l, Fintype (Dom l)) (_ : ∀ l, DecidableEq (Dom l)),
    (∀ l : Fin m, Fintype.card (Dom (Sum.inl l)) = 1) ∧
    ∃ (T₀ T₁ : ∀ e : Fig8Site m n, HNTensorK K Dom (figure8Inc m n e)),
      (∀ A ∈ P, evalSubTNK (figure8Inc m n) T₀ A (boundaryLegs (figure8Inc m n) A) =
        evalSubTNK (figure8Inc m n) T₁ A (boundaryLegs (figure8Inc m n) A)) ∧
      evalFullTNK (figure8Inc m n) T₀ ∅ ≠ evalFullTNK (figure8Inc m n) T₁ ∅

/-- Existence of a separating twin on `figure8Inc m n` where every wire of lobe 2 is scalar (`card = 1`). -/
def HasScalarLobe2Twin (K : Type) [Field K] (m n : ℕ) [NeZero m] [NeZero n]
    (P : Finset (Finset (Fig8Site m n))) : Prop :=
  ∃ (Dom : Fig8Leg m n → Type) (_ : ∀ l, Fintype (Dom l)) (_ : ∀ l, DecidableEq (Dom l)),
    (∀ l : Fin n, Fintype.card (Dom (Sum.inr l)) = 1) ∧
    ∃ (T₀ T₁ : ∀ e : Fig8Site m n, HNTensorK K Dom (figure8Inc m n e)),
      (∀ A ∈ P, evalSubTNK (figure8Inc m n) T₀ A (boundaryLegs (figure8Inc m n) A) =
        evalSubTNK (figure8Inc m n) T₁ A (boundaryLegs (figure8Inc m n) A)) ∧
      evalFullTNK (figure8Inc m n) T₀ ∅ ≠ evalFullTNK (figure8Inc m n) T₁ ∅

private lemma figure8Inc_active (m n : ℕ) [NeZero m] [NeZero n] (l : Fig8Leg m n) :
    l ∈ (Finset.univ : Finset (Fig8Site m n)).biUnion (figure8Inc m n) := by
  refine Finset.mem_biUnion.mpr ?_
  rcases l with i | j
  · exact ⟨fig8Emb1 i, Finset.mem_univ _, (sum_inl_mem_figure8Inc _ i).mpr ⟨i, rfl, Finset.mem_insert_self _ _⟩⟩
  · exact ⟨fig8Emb2 j, Finset.mem_univ _, (sum_inr_mem_figure8Inc _ j).mpr ⟨j, rfl, Finset.mem_insert_self _ _⟩⟩

/-- Project a scalar-lobe-1 figure-eight tensor onto lobe 2 (`cycleInc n`). -/
private def projFig8ToLobe2 {K : Type} [Field K] {m n : ℕ} [NeZero m] [NeZero n]
    {Dom : Fig8Leg m n → Type} (p1 : ∀ l : Fin m, Dom (Sum.inl l))
    (T : ∀ e : Fig8Site m n, HNTensorK K Dom (figure8Inc m n e)) :
    ∀ j : Fin n, HNTensorK K (fun l => Dom (Sum.inr l)) (cycleInc n j) := fun j x =>
  T (fig8Emb2 j) (fun l =>
    match hl : l.1 with
    | Sum.inl i => p1 i
    | Sum.inr k =>
      have hk : k ∈ cycleInc n j := by
        rcases (sum_inr_mem_figure8Inc (fig8Emb2 j) k).mp (hl ▸ l.2) with ⟨j', hj', hkj'⟩
        exact fig8Emb2_injective hj' ▸ hkj'
      x ⟨k, hk⟩)

/-- Product of all non-hub lobe-1 scalar site values inside `A`. -/
private def lobe1ScalarProd {K : Type} [Field K] {m n : ℕ} [NeZero m] [NeZero n]
    {Dom : Fig8Leg m n → Type} (p1 : ∀ l : Fin m, Dom (Sum.inl l))
    (T : ∀ e : Fig8Site m n, HNTensorK K Dom (figure8Inc m n e))
    (A : Finset (Fig8Site m n)) : K :=
  ∏ i ∈ Finset.univ.filter (fun i : {i : Fin m // i ≠ 0} => (some (Sum.inl i) : Fig8Site m n) ∈ A),
    T (some (Sum.inl i)) (fun l =>
      match hl : l.1 with
      | Sum.inl k => p1 k
      | Sum.inr k => False.elim (by
          rcases (sum_inr_mem_figure8Inc (some (Sum.inl i)) k).mp (hl ▸ l.2) with ⟨j, hj, _⟩
          by_cases h0 : j = 0 <;> simp [fig8Emb2, h0] at hj))

/-- Domain family with `PUnit` on lobe 1 and `Fin d` on lobe 2 (reducible via `Sum.rec`). -/
private abbrev Fig8Lobe2Dom (m n d : ℕ) (l : Fig8Leg m n) : Type :=
  Sum.rec (fun _ => PUnit) (fun _ => Fin d) l

private instance instFintypeFig8Lobe2Dom (m n d : ℕ) (l : Fig8Leg m n) :
    Fintype (Fig8Lobe2Dom m n d l) :=
  match l with
  | Sum.inl _ => inferInstance
  | Sum.inr _ => inferInstance

private instance instDecidableEqFig8Lobe2Dom (m n d : ℕ) (l : Fig8Leg m n) :
    DecidableEq (Fig8Lobe2Dom m n d l) :=
  match l with
  | Sum.inl _ => inferInstance
  | Sum.inr _ => inferInstance

/-- Lift a `cycleInc n` tensor and lobe-1 non-hub scalar values `s` to `figure8Inc m n`. -/
private def liftLobe2ToFig8 {K : Type} [Field K] {m n d : ℕ} [NeZero m] [NeZero n]
    (C : ∀ j : Fin n, HNTensorK K (fun _ => Fin d) (cycleInc n j))
    (s : {i : Fin m // i ≠ 0} → K) :
    ∀ e : Fig8Site m n,
      HNTensorK K (Fig8Lobe2Dom m n d) (figure8Inc m n e) := fun e x =>
  match e with
  | none => C 0 (fun l => x ⟨Sum.inr l.1, (sum_inr_mem_figure8Inc none l.1).mpr ⟨0, by simp [fig8Emb2], l.2⟩⟩)
  | some (Sum.inl i) => s i
  | some (Sum.inr j) => C j.1 (fun l => x ⟨Sum.inr l.1,
      (sum_inr_mem_figure8Inc (some (Sum.inr j)) l.1).mpr ⟨j.1, by simp [fig8Emb2, j.2], l.2⟩⟩)

private lemma projFig8ToLobe2_liftLobe2ToFig8 {K : Type} [Field K] {m n d : ℕ} [NeZero m] [NeZero n]
    (C : ∀ j : Fin n, HNTensorK K (fun _ => Fin d) (cycleInc n j))
    (s : {i : Fin m // i ≠ 0} → K) :
    projFig8ToLobe2 (Dom := Fig8Lobe2Dom m n d) (fun _ => PUnit.unit) (liftLobe2ToFig8 (m := m) C s) = C := by
  funext j x
  by_cases hj : j = 0
  · subst hj; dsimp only [projFig8ToLobe2, liftLobe2ToFig8]; simp [fig8Emb2]
  · have hEq : fig8Emb2 (m := m) j = some (Sum.inr ⟨j, hj⟩) := by simp [fig8Emb2, hj]
    have hAux : ∀ (e : Fig8Site m n) (he : e = some (Sum.inr ⟨j, hj⟩))
        (y : LegAssign (Fig8Lobe2Dom m n d) (figure8Inc m n e)),
        (∀ (k : Fin n) (hk : Sum.inr k ∈ figure8Inc m n e) (hk' : k ∈ cycleInc n j),
          y ⟨Sum.inr k, hk⟩ = x ⟨k, hk'⟩) →
        liftLobe2ToFig8 (m := m) C s e y = C j x := by
      intro e he; subst he; intro y hy
      dsimp only [liftLobe2ToFig8]
      apply congrArg (C j); funext ⟨k, hk⟩
      exact hy k _ hk
    exact hAux (fig8Emb2 j) hEq _ (fun k hk hk' => rfl)

/-- Fundamental contraction identity for scalar-lobe-1 `figure8Inc m n`: every sub-contraction
factors as `lobe1ScalarProd T A * evalSubTNK (cycleInc n) (projFig8ToLobe2 T) (fig8Pull2 A)`! -/
private lemma evalSubTNK_fig8_scalarLobe1 {K : Type} [Field K] {m n : ℕ} [NeZero m] [NeZero n]
    {Dom : Fig8Leg m n → Type} [∀ l, Fintype (Dom l)]
    (hSub1 : ∀ l : Fin m, Subsingleton (Dom (Sum.inl l)))
    (p1 : ∀ l : Fin m, Dom (Sum.inl l))
    (T : ∀ e : Fig8Site m n, HNTensorK K Dom (figure8Inc m n e))
    (A : Finset (Fig8Site m n))
    (x : LegAssign Dom (boundaryLegs (figure8Inc m n) A)) :
    let A' := fig8Pull2 A
    let x' : LegAssign (fun l => Dom (Sum.inr l)) (boundaryLegs (cycleInc n) A') := fun l =>
      x ⟨Sum.inr l.1, by
        have hl := l.2
        simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        rcases hl with ⟨⟨j1, hj1, hl1⟩, ⟨j2, hj2, hl2⟩⟩
        exact ⟨⟨fig8Emb2 j1, (Finset.mem_filter.mp hj1).2, (sum_inr_mem_figure8Inc _ _).mpr ⟨j1, rfl, hl1⟩⟩,
               ⟨fig8Emb2 j2, fun hIn => hj2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIn⟩),
                (sum_inr_mem_figure8Inc _ _).mpr ⟨j2, rfl, hl2⟩⟩⟩⟩
    evalSubTNK (figure8Inc m n) T A (boundaryLegs (figure8Inc m n) A) x =
      lobe1ScalarProd p1 T A *
      evalSubTNK (cycleInc n) (projFig8ToLobe2 p1 T) A' (boundaryLegs (cycleInc n) A') x' := by
  intro A' x'
  have hBdry2 : ∀ l : Fin n, Sum.inr l ∈ boundaryLegs (figure8Inc m n) A ↔ l ∈ boundaryLegs (cycleInc n) A' := by
    intro l
    have hMemFilt : ∀ {α : Type} {s : Finset α} {p : α → Prop} (inst : DecidablePred p) {a : α},
        a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a := fun _ => Finset.mem_filter
    rw [boundaryLegs, boundaryLegs, hMemFilt, hMemFilt]
    simp only [Finset.mem_univ, true_and, A', fig8Pull2, Finset.mem_filter]
    constructor
    · rintro ⟨⟨e1, he1, hl1⟩, ⟨e2, he2, hl2⟩⟩
      rcases (sum_inr_mem_figure8Inc e1 l).mp hl1 with ⟨j1, rfl, h1⟩
      rcases (sum_inr_mem_figure8Inc e2 l).mp hl2 with ⟨j2, rfl, h2⟩
      exact ⟨⟨j1, he1, h1⟩, ⟨j2, he2, h2⟩⟩
    · rintro ⟨⟨j1, hj1, h1⟩, ⟨j2, hj2, h2⟩⟩
      exact ⟨⟨fig8Emb2 j1, hj1, (sum_inr_mem_figure8Inc _ _).mpr ⟨j1, rfl, h1⟩⟩,
             ⟨fig8Emb2 j2, hj2, (sum_inr_mem_figure8Inc _ _).mpr ⟨j2, rfl, h2⟩⟩⟩
  have hInt2 : ∀ l : Fin n, Sum.inr l ∈ A.biUnion (figure8Inc m n) \ boundaryLegs (figure8Inc m n) A ↔
      l ∈ A'.biUnion (cycleInc n) \ boundaryLegs (cycleInc n) A' := by
    intro l
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, hBdry2, A', fig8Pull2, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨e, he, hl⟩, hNB⟩
      rcases (sum_inr_mem_figure8Inc e l).mp hl with ⟨j, rfl, hj⟩
      exact ⟨⟨j, he, hj⟩, hNB⟩
    · rintro ⟨⟨j, hj, hl⟩, hNB⟩
      exact ⟨⟨fig8Emb2 j, hj, (sum_inr_mem_figure8Inc _ _).mpr ⟨j, rfl, hl⟩⟩, hNB⟩
  let eW : LegAssign (fun l => Dom (Sum.inr l)) (A'.biUnion (cycleInc n) \ boundaryLegs (cycleInc n) A') ≃
      LegAssign Dom (A.biUnion (figure8Inc m n) \ boundaryLegs (figure8Inc m n) A) :=
    { toFun := fun w l =>
        match hl : l.1 with
        | Sum.inl i => p1 i
        | Sum.inr k => w ⟨k, (hInt2 k).mp (hl ▸ l.2)⟩
      invFun := fun w l => w ⟨Sum.inr l.1, (hInt2 l.1).mpr l.2⟩
      left_inv := fun _ => funext fun _ => rfl
      right_inv := fun w => funext fun ⟨l, hl⟩ => by
        rcases l with i | k
        · exact (hSub1 i).elim _ _
        · rfl }
  let S1 := Finset.univ.filter (fun i : {i : Fin m // i ≠ 0} => (some (Sum.inl i) : Fig8Site m n) ∈ A)
  let eFac : (↥S1 ⊕ ↥A') ≃ ↥A :=
    { toFun := fun s => match s with
        | Sum.inl i => ⟨some (Sum.inl i.1), (Finset.mem_filter.mp i.2).2⟩
        | Sum.inr j => ⟨fig8Emb2 j.1, (Finset.mem_filter.mp j.2).2⟩
      invFun := fun e =>
        match he : e.1 with
        | none => Sum.inr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [fig8Emb2, he] using e.2⟩⟩
        | some (Sum.inl i) => Sum.inl ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ e.2⟩⟩
        | some (Sum.inr j) => Sum.inr ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [fig8Emb2, j.2, he] using e.2⟩⟩
      left_inv := fun s => by
        rcases s with ⟨i, hi⟩ | ⟨j, hj⟩
        · rfl
        · by_cases hj0 : j = 0
          · subst hj0; simp [fig8Emb2]
          · have hAux : ∀ (e : ↥A), e.1 = some (Sum.inr ⟨j, hj0⟩) →
                (match he : e.1 with
                | none => Sum.inr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [fig8Emb2, he] using e.2⟩⟩
                | some (Sum.inl i) => Sum.inl ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ e.2⟩⟩
                | some (Sum.inr j') => Sum.inr ⟨j'.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [fig8Emb2, j'.2, he] using e.2⟩⟩) =
                (Sum.inr ⟨j, hj⟩ : ↥S1 ⊕ ↥A') := by
              rintro ⟨e, heA⟩ hEq; dsimp only at hEq; subst hEq; rfl
            exact hAux ⟨fig8Emb2 j, (Finset.mem_filter.mp hj).2⟩ (by simp [fig8Emb2, hj0])
      right_inv := fun ⟨e, he⟩ => by
        cases e with
        | none => simp [fig8Emb2]
        | some s =>
          cases s with
          | inl i => rfl
          | inr j => simp [fig8Emb2, j.2] }
  unfold evalSubTNK
  rw [← Equiv.sum_comp eW, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro w _
  rw [← Equiv.prod_comp eFac, Fintype.prod_sum_type]
  congr 1
  · unfold lobe1ScalarProd
    rw [← Finset.prod_coe_sort S1]
    apply Finset.prod_congr rfl; intro ⟨i, hi⟩ _
    dsimp only [eFac, Equiv.coe_fn_mk]
    apply congrArg (T (some (Sum.inl i))); funext ⟨l, hl⟩
    rcases l with k | k
    · exact (hSub1 k).elim _ _
    · exfalso
      rcases (sum_inr_mem_figure8Inc (some (Sum.inl i)) k).mp hl with ⟨j, hj, _⟩
      by_cases h0 : j = 0 <;> simp [fig8Emb2, h0] at hj
  · apply Finset.prod_congr rfl; intro ⟨j, hj⟩ _
    dsimp only [eFac, projFig8ToLobe2, Equiv.coe_fn_mk]
    apply congrArg (T (fig8Emb2 j)); funext ⟨l, hl⟩
    rcases l with k | k
    · exact (hSub1 k).elim _ _
    · by_cases hB : Sum.inr k ∈ boundaryLegs (figure8Inc m n) A
      · have hB' : k ∈ boundaryLegs (cycleInc n) A' := (hBdry2 k).mp hB
        simp [hB, hB', x']
      · have hB' : k ∉ boundaryLegs (cycleInc n) A' := fun h => hB ((hBdry2 k).mpr h)
        simp [hB, hB', eW]

/-- Every factor-connected subset `A` of `figure8Inc m n` with `(fig8Pull2 A).Nonempty`
projects to a factor-connected subset `fig8Pull2 A` of `cycleInc n`! -/
private lemma fig8Pull2_isFactorConn {m n : ℕ} [NeZero m] [NeZero n]
    {A : Finset (Fig8Site m n)} (hConn : IsFactorConn (figure8Inc m n) A)
    (hNE : (fig8Pull2 A).Nonempty) :
    IsFactorConn (cycleInc n) (fig8Pull2 A) := by
  refine ⟨hNE, ?_⟩
  let retract2 : Fig8Site m n → Fin n
    | none => 0
    | some (Sum.inl _) => 0
    | some (Sum.inr j) => j.1
  have hRetEmb : ∀ j : Fin n, retract2 (fig8Emb2 j) = j := by
    intro j; by_cases hj : j = 0 <;> simp [fig8Emb2, retract2, hj]
  -- Check: if `none ∉ A`, then `A` contains NO `some (Sum.inl _)` sites!
  have hNoLobe1IfNoHub : (none : Fig8Site m n) ∉ A → ∀ e ∈ A, ∀ i : {i : Fin m // i ≠ 0}, e ≠ some (Sum.inl i) := by
    intro hNoHub e he i hEq
    subst hEq
    rcases hNE with ⟨j₀, hj₀⟩
    have hj₀In : fig8Emb2 j₀ ∈ A := (Finset.mem_filter.mp hj₀).2
    have hPath := hConn.2 (some (Sum.inl i)) he (fig8Emb2 j₀) hj₀In
    have hStay : ∀ v : Fig8Site m n,
        Relation.ReflTransGen (fun p q => p ∈ A ∧ q ∈ A ∧ FactorAdj (figure8Inc m n) p q) (some (Sum.inl i)) v →
        ∃ k : {k : Fin m // k ≠ 0}, v = some (Sum.inl k) := by
      intro v hp; induction hp with
      | refl => exact ⟨i, rfl⟩
      | @tail p q _ hpq ihp =>
        rcases ihp with ⟨k, rfl⟩
        rcases hpq.2.2 with ⟨l, hl⟩
        have hlp := (Finset.mem_inter.mp hl).1
        have hlq := (Finset.mem_inter.mp hl).2
        rcases l with l1 | l2
        · cases q with
          | none => exact absurd hpq.2.1 hNoHub
          | some s =>
            cases s with
            | inl k' => exact ⟨k', rfl⟩
            | inr j' =>
              rcases (sum_inl_mem_figure8Inc (some (Sum.inr j')) l1).mp hlq with ⟨a, ha, _⟩
              by_cases h0 : a = 0 <;> simp [fig8Emb1, h0] at ha
        · rcases (sum_inr_mem_figure8Inc (some (Sum.inl k)) l2).mp hlp with ⟨b, hb, _⟩
          by_cases h0 : b = 0 <;> simp [fig8Emb2, h0] at hb
    rcases hStay (fig8Emb2 j₀) hPath with ⟨k, hk⟩
    by_cases h0 : j₀ = 0 <;> simp [fig8Emb2, h0] at hk
  have hRetMem : ∀ e ∈ A, retract2 e ∈ fig8Pull2 A := by
    intro e he
    cases e with
    | none => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [retract2, fig8Emb2] using he⟩
    | some s =>
      cases s with
      | inl i =>
        by_cases hHub : (none : Fig8Site m n) ∈ A
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [retract2, fig8Emb2] using hHub⟩
        · exact absurd rfl (hNoLobe1IfNoHub hHub _ he i)
      | inr j => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [retract2, fig8Emb2, j.2] using he⟩
  intro u hu v hv
  have hMain : ∀ y : Fig8Site m n,
      Relation.ReflTransGen (fun p q => p ∈ A ∧ q ∈ A ∧ FactorAdj (figure8Inc m n) p q) (fig8Emb2 u) y →
      Relation.ReflTransGen (fun p q => p ∈ fig8Pull2 A ∧ q ∈ fig8Pull2 A ∧ FactorAdj (cycleInc n) p q)
        (retract2 (fig8Emb2 u)) (retract2 y) := by
    intro y hPath
    induction hPath with
    | refl => exact Relation.ReflTransGen.refl
    | @tail p q _ hpq ih =>
      by_cases hEq : retract2 p = retract2 q
      · rwa [← hEq]
      · refine ih.tail ⟨hRetMem p hpq.1, hRetMem q hpq.2.1, ?_⟩
        rcases hpq.2.2 with ⟨l, hl⟩
        have hlp := (Finset.mem_inter.mp hl).1
        have hlq := (Finset.mem_inter.mp hl).2
        rcases l with l1 | l2
        · exfalso
          have hp0 : retract2 p = 0 := by
            rcases (sum_inl_mem_figure8Inc p l1).mp hlp with ⟨a, rfl, _⟩
            unfold fig8Emb1; split_ifs <;> rfl
          have hq0 : retract2 q = 0 := by
            rcases (sum_inl_mem_figure8Inc q l1).mp hlq with ⟨a, rfl, _⟩
            unfold fig8Emb1; split_ifs <;> rfl
          exact hEq (hp0.trans hq0.symm)
        · rcases (sum_inr_mem_figure8Inc p l2).mp hlp with ⟨jp, rfl, hjp⟩
          rcases (sum_inr_mem_figure8Inc q l2).mp hlq with ⟨jq, rfl, hjq⟩
          rw [hRetEmb jp, hRetEmb jq]
          exact ⟨l2, Finset.mem_inter.mpr ⟨hjp, hjq⟩⟩
  have hRes := hMain (fig8Emb2 v) (hConn.2 (fig8Emb2 u) (Finset.mem_filter.mp hu).2 (fig8Emb2 v) (Finset.mem_filter.mp hv).2)
  rwa [hRetEmb u, hRetEmb v] at hRes

/-- **HEADLINE THEOREM 4C (`figure8_scalarLobe1_cutoff_two`):**
On `C_m ∨ C_n` (`m ≥ 3`, `n ∈ {3, 4}`), over any field `K` with `HasCubeRoots23 K` (in particular
BOTH `ℝ` and `ℂ`), for ANY connected exact-boundary premise family `P` (including non-rectangular
families and premises closing the other lobe!), every lobe-1 scalar separating twin compresses to
`TwinLE K (figure8Inc m n) P 2`! -/
theorem figure8_scalarLobe1_cutoff_two (K : Type) [Field K] [HasCubeRoots23 K]
    {m n : ℕ} [NeZero m] [NeZero n] (_hm : 3 ≤ m) (hn3 : 3 ≤ n) (hn4 : n ≤ 4)
    (P : Finset (Finset (Fig8Site m n)))
    (hConn : ∀ A ∈ P, IsFactorConn (figure8Inc m n) A)
    (hTwin : HasScalarLobe1Twin K m n P) :
    TwinLE K (figure8Inc m n) P 2 := by
  classical
  -- Step 1: If any site is uncovered, immediate `d = 1 ≤ 2` twin!
  by_cases hUncov : ∃ e₀ : Fig8Site m n, ∀ A ∈ P, e₀ ∉ A
  · rcases hUncov with ⟨e₀, he₀⟩
    refine twinLE_mono (by omega : 1 ≤ 2) ⟨fun _ => PUnit, inferInstance, inferInstance,
      fun _ => by simp, fun _ _ => 1, fun e _ => if e = e₀ then 0 else 1, ?_, ?_⟩
    · intro A hA; funext x
      rw [evalSubTNK_dim1, evalSubTNK_dim1]
      apply Finset.prod_congr rfl; intro e he
      have hne : e ≠ e₀ := fun h => he₀ A hA (h ▸ he)
      simp [hne]
    · intro hEq
      have hVal := congrFun hEq emptyLegAssign
      unfold evalFullTNK at hVal
      rw [evalSubTNK_dim1, evalSubTNK_dim1] at hVal
      simp only [Finset.prod_const_one] at hVal
      have h0 : (∏ e : Fig8Site m n, if e = e₀ then (0 : K) else 1) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp)
      rw [h0] at hVal; exact one_ne_zero hVal
  push Not at hUncov
  rcases hTwin with ⟨Dom, _, _, hCard1, T₀, T₁, hPrem, hSep⟩
  have hSub1 : ∀ l : Fin m, Subsingleton (Dom (Sum.inl l)) := fun l =>
    Fintype.card_le_one_iff_subsingleton.mp (by have := hCard1 l; omega)
  let p1 : ∀ l : Fin m, Dom (Sum.inl l) := fun l => (Fintype.card_pos_iff.mp (by have := hCard1 l; omega)).some
  let C₀ := projFig8ToLobe2 p1 T₀
  let C₁ := projFig8ToLobe2 p1 T₁
  -- Full target factorization:
  have hFullFactor : ∀ (T : ∀ e : Fig8Site m n, HNTensorK K Dom (figure8Inc m n e)),
      evalFullTNK (figure8Inc m n) T ∅ emptyLegAssign =
        lobe1ScalarProd p1 T Finset.univ * evalFullTNK (cycleInc n) (projFig8ToLobe2 p1 T) ∅ emptyLegAssign := by
    intro T
    have hE := evalSubTNK_fig8_scalarLobe1 hSub1 p1 T Finset.univ
      (fun l => False.elim (Finset.notMem_empty l.1 (boundaryLegs_univ (figure8Inc m n) ▸ l.2)))
    have hPullU : fig8Pull2 (m := m) (n := n) Finset.univ = Finset.univ := by ext j; simp [fig8Pull2]
    have hL : evalFullTNK (figure8Inc m n) T ∅ emptyLegAssign =
        evalSubTNK (figure8Inc m n) T Finset.univ (boundaryLegs (figure8Inc m n) Finset.univ)
          (fun l => False.elim (Finset.notMem_empty l.1 (boundaryLegs_univ (figure8Inc m n) ▸ l.2))) := by
      unfold evalFullTNK
      exact evalSubTNK_congr_set (figure8Inc m n) T rfl (boundaryLegs_univ _).symm _
    have hR : evalFullTNK (cycleInc n) (projFig8ToLobe2 p1 T) ∅ emptyLegAssign =
        evalSubTNK (cycleInc n) (projFig8ToLobe2 p1 T) (fig8Pull2 (m := m) Finset.univ)
          (boundaryLegs (cycleInc n) (fig8Pull2 (m := m) Finset.univ))
          (fun l => False.elim (Finset.notMem_empty l.1 ((by rw [hPullU, boundaryLegs_univ] :
            boundaryLegs (cycleInc n) (fig8Pull2 (m := m) Finset.univ) = ∅) ▸ l.2))) := by
      unfold evalFullTNK
      exact (evalSubTNK_congr_set (cycleInc n) (projFig8ToLobe2 p1 T) hPullU.symm
        (by rw [hPullU, boundaryLegs_univ]) emptyLegAssign).trans
        (congrArg (evalSubTNK (cycleInc n) (projFig8ToLobe2 p1 T) (fig8Pull2 (m := m) Finset.univ)
          (boundaryLegs (cycleInc n) (fig8Pull2 (m := m) Finset.univ)))
          (funext fun l => False.elim (Finset.notMem_empty l.1 ((by rw [hPullU, boundaryLegs_univ] :
            boundaryLegs (cycleInc n) (fig8Pull2 (m := m) Finset.univ) = ∅) ▸ l.2))))
    rw [hL, hR]
    exact hE.trans (congrArg (lobe1ScalarProd p1 T Finset.univ * ·)
      (congrArg (evalSubTNK (cycleInc n) (projFig8ToLobe2 p1 T) (fig8Pull2 (m := m) Finset.univ)
        (boundaryLegs (cycleInc n) (fig8Pull2 (m := m) Finset.univ)))
        (funext fun l => False.elim (Finset.notMem_empty l.1 ((by rw [hPullU, boundaryLegs_univ] :
          boundaryLegs (cycleInc n) (fig8Pull2 (m := m) Finset.univ) = ∅) ▸ l.2)))))
  -- Non-hub lobe-1 scalars `s₀ i, s₁ i` are ALL nonzero (by coverage + `evalFullTNK_eq_of_monoFlip`)!
  let sOf (T : ∀ e : Fig8Site m n, HNTensorK K Dom (figure8Inc m n e)) (i : {i : Fin m // i ≠ 0}) : K :=
    T (some (Sum.inl i)) (fun l =>
      match hl : l.1 with
      | Sum.inl k => p1 k
      | Sum.inr k => False.elim (by
          rcases (sum_inr_mem_figure8Inc (some (Sum.inl i)) k).mp (hl ▸ l.2) with ⟨j, hj, _⟩
          by_cases h0 : j = 0 <;> simp [fig8Emb2, h0] at hj))
  have hsNeZero : ∀ (i : {i : Fin m // i ≠ 0}), sOf T₀ i ≠ 0 ∧ sOf T₁ i ≠ 0 := by
    intro i
    rcases hUncov (some (Sum.inl i)) with ⟨A, hAP, hiA⟩
    have hKill : ∀ (Ta Tb : ∀ e : Fig8Site m n, HNTensorK K Dom (figure8Inc m n e)),
        evalSubTNK (figure8Inc m n) Ta A (boundaryLegs (figure8Inc m n) A) =
        evalSubTNK (figure8Inc m n) Tb A (boundaryLegs (figure8Inc m n) A) →
        sOf Ta i = 0 →
        evalFullTNK (figure8Inc m n) Ta ∅ emptyLegAssign = 0 ∧
        evalFullTNK (figure8Inc m n) Tb ∅ emptyLegAssign = 0 := by
      intro Ta Tb hEqA ha0
      have hZeroProd : ∀ B : Finset (Fig8Site m n), some (Sum.inl i) ∈ B → lobe1ScalarProd p1 Ta B = 0 := by
        intro B hB; unfold lobe1ScalarProd
        exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩) ha0
      have hTaFull0 : evalFullTNK (figure8Inc m n) Ta ∅ emptyLegAssign = 0 := by
        rw [hFullFactor Ta, hZeroProd Finset.univ (Finset.mem_univ _), zero_mul]
      have hTaA0 : evalSubTNK (figure8Inc m n) Ta A (boundaryLegs (figure8Inc m n) A) = 0 := by
        funext x; rw [evalSubTNK_fig8_scalarLobe1 hSub1 p1 Ta A x, hZeroProd A hiA, zero_mul]; rfl
      have hTbA0 : evalSubTNK (figure8Inc m n) Tb A (boundaryLegs (figure8Inc m n) A) = 0 :=
        hEqA.symm.trans hTaA0
      let Tzero : ∀ e : Fig8Site m n, HNTensorK K Dom (figure8Inc m n e) := fun _ _ => 0
      have hAZ : evalSubTNK (figure8Inc m n) Tzero A (boundaryLegs (figure8Inc m n) A) = 0 := by
        funext x; unfold evalSubTNK; apply Finset.sum_eq_zero; intro w _
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨some (Sum.inl i), hiA⟩) rfl
      have hFlip := evalFullTNK_eq_of_monoFlip (figure8Inc m n) A (boundaryLegs (figure8Inc m n) A)
        Finset.Subset.rfl (boundaryLegs_subset_biUnion _ A) Tb Tzero Tb
        (fun e => if e ∈ A then Tzero e else Tb e) (hTbA0.trans hAZ.symm)
        (fun _ _ => rfl) (fun e he => by simp [he]) (fun e he => by simp [he])
      have hTbFull0 : evalFullTNK (figure8Inc m n) Tb ∅ emptyLegAssign = 0 := by
        rw [congrFun hFlip emptyLegAssign]; unfold evalFullTNK evalSubTNK
        apply Finset.sum_eq_zero; intro w _
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨some (Sum.inl i), Finset.mem_univ _⟩) (by simp [hiA, Tzero])
      exact ⟨hTaFull0, hTbFull0⟩
    constructor
    · intro h0
      have ⟨h1, h2⟩ := hKill T₀ T₁ (hPrem A hAP) h0
      apply hSep; funext x; have hx : x = emptyLegAssign := funext fun l => nomatch l.2
      rw [hx, h1, h2]
    · intro h0
      have ⟨h2, h1⟩ := hKill T₁ T₀ (hPrem A hAP).symm h0
      apply hSep; funext x; have hx : x = emptyLegAssign := funext fun l => nomatch l.2
      rw [hx, h1, h2]
  -- Unit ratios `r_i := s₁ i / s₀ i : Kˣ`, subset weight `wOf A : Kˣ`, and total ratio `rTot : Kˣ`!
  let rSite (i : {i : Fin m // i ≠ 0}) : Kˣ :=
    Units.mk0 (sOf T₁ i) (hsNeZero i).2 / Units.mk0 (sOf T₀ i) (hsNeZero i).1
  let wOf (A : Finset (Fig8Site m n)) : Kˣ :=
    ∏ i ∈ Finset.univ.filter (fun i : {i : Fin m // i ≠ 0} => (some (Sum.inl i) : Fig8Site m n) ∈ A), rSite i
  let rTot : Kˣ := wOf Finset.univ
  have hRatioProd : ∀ A : Finset (Fig8Site m n),
      lobe1ScalarProd p1 T₁ A = (wOf A : K) * lobe1ScalarProd p1 T₀ A := by
    intro A
    unfold lobe1ScalarProd wOf
    rw [units_val_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro i _
    have hrVal : (rSite i : K) = sOf T₁ i / sOf T₀ i := by simp [rSite, div_eq_mul_inv]
    rw [hrVal]
    change sOf T₁ i = sOf T₁ i / sOf T₀ i * sOf T₀ i
    field_simp [(hsNeZero i).1]
  have hProd0Ne : ∀ A : Finset (Fig8Site m n), lobe1ScalarProd p1 T₀ A ≠ 0 := fun A =>
    Finset.prod_ne_zero_iff.mpr fun i _ => (hsNeZero i).1
  have hSepR : evalFullTNK (cycleInc n) C₀ ∅ emptyLegAssign ≠
      (rTot : K) * evalFullTNK (cycleInc n) C₁ ∅ emptyLegAssign := by
    intro hEq; apply hSep; funext x
    have hx : x = emptyLegAssign := funext fun l => nomatch l.2
    rw [hx, hFullFactor T₀, hFullFactor T₁, hRatioProd Finset.univ, hEq]
    ring
  -- Helper: lift any `d ≤ 2` `cycleInc n` pair `(C₀', C₁')` with lobe-1 scalar ratios `s' : {i // i ≠ 0} → Kˣ`
  -- back to `TwinLE K (figure8Inc m n) P 2`!
  have hLiftBack : ∀ (d : ℕ) (hd : d ≤ 2) (s' : {i : Fin m // i ≠ 0} → Kˣ)
      (C₀' C₁' : ∀ j : Fin n, HNTensorK K (fun _ => Fin d) (cycleInc n j)),
      let w' := fun A : Finset (Fig8Site m n) =>
        ∏ i ∈ Finset.univ.filter (fun i : {i : Fin m // i ≠ 0} => (some (Sum.inl i) : Fig8Site m n) ∈ A), s' i
      (∀ A ∈ P, fig8Pull2 A = ∅ → w' A = 1) →
      (∀ A ∈ P, fig8Pull2 A = Finset.univ →
        evalFullTNK (cycleInc n) C₀' ∅ emptyLegAssign = (w' A : K) * evalFullTNK (cycleInc n) C₁' ∅ emptyLegAssign) →
      (∀ A ∈ P, ∀ (a : OpenArc n), fig8Pull2 A = a.arcFactors →
        cycleArcMapK (by omega : 2 ≤ n) C₀' a.start a.len =
          (w' A : K) • cycleArcMapK (by omega : 2 ≤ n) C₁' a.start a.len) →
      evalFullTNK (cycleInc n) C₀' ∅ emptyLegAssign ≠
        (w' Finset.univ : K) * evalFullTNK (cycleInc n) C₁' ∅ emptyLegAssign →
      TwinLE K (figure8Inc m n) P 2 := by
    intro d hd s' C₀' C₁' w' hEmp' hFull' hArc' hSep'
    have hDim' : ∀ l : Fig8Leg m n, Fintype.card (Fig8Lobe2Dom m n d l) ≤ 2 := by
      intro l; rcases l with i | j
      · change Fintype.card PUnit ≤ 2; simp
      · change Fintype.card (Fin d) ≤ 2; simpa using hd
    let T₀' := liftLobe2ToFig8 (m := m) C₀' (fun _ => (1 : K))
    let T₁' := liftLobe2ToFig8 (m := m) C₁' (fun i => (s' i : K))
    have hSub1' : ∀ l : Fin m, Subsingleton (Fig8Lobe2Dom m n d (Sum.inl l)) := fun _ => inferInstance
    have hLobeProd0 : ∀ A : Finset (Fig8Site m n),
        lobe1ScalarProd (Dom := Fig8Lobe2Dom m n d) (fun _ => PUnit.unit) T₀' A = 1 := fun A => by
      unfold lobe1ScalarProd; apply Finset.prod_eq_one; intro i _; rfl
    have hLobeProd1 : ∀ A : Finset (Fig8Site m n),
        lobe1ScalarProd (Dom := Fig8Lobe2Dom m n d) (fun _ => PUnit.unit) T₁' A = (w' A : K) := fun A => by
      unfold lobe1ScalarProd; rw [units_val_prod]; rfl
    refine ⟨Fig8Lobe2Dom m n d, inferInstance, inferInstance, hDim', T₀', T₁', ?_, ?_⟩
    · intro A hA; funext x
      rw [evalSubTNK_fig8_scalarLobe1 hSub1' (fun _ => PUnit.unit) T₀' A x,
          evalSubTNK_fig8_scalarLobe1 hSub1' (fun _ => PUnit.unit) T₁' A x,
          projFig8ToLobe2_liftLobe2ToFig8, projFig8ToLobe2_liftLobe2ToFig8, hLobeProd0 A, hLobeProd1 A, one_mul]
      by_cases hE : fig8Pull2 A = ∅
      · rw [hEmp' A hA hE, Units.val_one, one_mul,
            evalSubTNK_empty_eq_one (cycleInc n) C₀' hE,
            evalSubTNK_empty_eq_one (cycleInc n) C₁' hE]
      · by_cases hU : fig8Pull2 A = Finset.univ
        · rw [evalSubTNK_congr_set (cycleInc n) C₀' hU (by rw [hU, boundaryLegs_univ]),
              evalSubTNK_congr_set (cycleInc n) C₁' hU (by rw [hU, boundaryLegs_univ]),
              evalSubTNK_univ_empty_eq_full (cycleInc n) C₀',
              evalSubTNK_univ_empty_eq_full (cycleInc n) C₁']
          exact hFull' A hA hU
        · have hNE : (fig8Pull2 A).Nonempty := Finset.nonempty_iff_ne_empty.mpr hE
          have hConn2 := fig8Pull2_isFactorConn (hConn A hA) hNE
          rcases cycle_connected_proper_eq_openArc hn3 hConn2 hU with ⟨a, hFac, hBdry⟩
          rw [evalSubTNK_congr_set (cycleInc n) C₀' hFac hBdry,
              evalSubTNK_congr_set (cycleInc n) C₁' hFac hBdry]
          generalize (castLeg hBdry _) = yB
          have hSub : ∀ C : ∀ j : Fin n, HNTensorK K (fun _ => Fin d) (cycleInc n j),
              evalSubTNK (cycleInc n) C a.arcFactors a.arcBoundary yB =
                cycleArcMapK (by omega : 2 ≤ n) C a.start a.len
                  (Pi.single (yB ⟨a.start, by simp [OpenArc.arcBoundary]⟩) 1)
                  (yB ⟨a.arcEnd, by simp [OpenArc.arcBoundary]⟩) := by
            intro C; rw [evalSubTNK_openArc_eq_arcMapK (by omega : 2 ≤ n) C a]
            congr 1; funext ⟨l, hl⟩
            by_cases hs : l = a.start
            · subst hs; simp
            · have he : l = a.arcEnd := (by simpa [OpenArc.arcBoundary] using hl : l = a.start ∨ l = a.arcEnd).resolve_left hs
              subst he; simp [hs]
          rw [hSub C₀', hSub C₁', hArc' A hA a hFac]
          simp
    · intro hEq
      have hVal := congrFun hEq emptyLegAssign
      have hLiftFull : ∀ (C : ∀ j : Fin n, HNTensorK K (fun _ => Fin d) (cycleInc n j))
          (s : {i : Fin m // i ≠ 0} → K),
          evalFullTNK (figure8Inc m n) (liftLobe2ToFig8 (m := m) C s) ∅ emptyLegAssign =
            lobe1ScalarProd (Dom := Fig8Lobe2Dom m n d) (fun _ => PUnit.unit) (liftLobe2ToFig8 (m := m) C s) Finset.univ *
            evalFullTNK (cycleInc n) C ∅ emptyLegAssign := by
        intro C s
        have hE := evalSubTNK_fig8_scalarLobe1 hSub1' (fun _ => PUnit.unit) (liftLobe2ToFig8 (m := m) C s) Finset.univ
          (fun l => False.elim (Finset.notMem_empty l.1 (boundaryLegs_univ (figure8Inc m n) ▸ l.2)))
        have hPullU : fig8Pull2 (m := m) (n := n) Finset.univ = Finset.univ := by ext j; simp [fig8Pull2]
        have hL : evalFullTNK (figure8Inc m n) (liftLobe2ToFig8 (m := m) C s) ∅ emptyLegAssign =
            evalSubTNK (figure8Inc m n) (liftLobe2ToFig8 (m := m) C s) Finset.univ (boundaryLegs (figure8Inc m n) Finset.univ)
              (fun l => False.elim (Finset.notMem_empty l.1 (boundaryLegs_univ (figure8Inc m n) ▸ l.2))) := by
          unfold evalFullTNK
          exact evalSubTNK_congr_set (figure8Inc m n) _ rfl (boundaryLegs_univ _).symm _
        rw [hL, hE, projFig8ToLobe2_liftLobe2ToFig8]
        apply congrArg (lobe1ScalarProd (Dom := Fig8Lobe2Dom m n d) (fun _ => PUnit.unit) (liftLobe2ToFig8 (m := m) C s) Finset.univ * ·)
        unfold evalFullTNK
        exact (evalSubTNK_congr_set (cycleInc n) C hPullU (by rw [hPullU, boundaryLegs_univ]) _).trans
          (congrArg (evalSubTNK (cycleInc n) C Finset.univ ∅) (funext fun l => nomatch l.2))
      rw [hLiftFull C₀', hLiftFull C₁', hLobeProd0 Finset.univ, hLobeProd1 Finset.univ, one_mul] at hVal
      exact hSep' hVal
  -- Collect the list of weighted open arcs on `C_n` from `P`!
  have hEmptyPrem : ∀ A ∈ P, fig8Pull2 A = ∅ → wOf A = 1 := by
    intro A hA hE
    have hEq := congrFun (hPrem A hA) (fun l =>
      match hl : l.1 with
      | Sum.inl k => p1 k
      | Sum.inr k => False.elim (by
          rcases (Finset.mem_filter.mp l.2).2.1 with ⟨e, heA, hle⟩
          rcases (sum_inr_mem_figure8Inc e k).mp (hl ▸ hle) with ⟨j, rfl, _⟩
          have : j ∈ fig8Pull2 A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heA⟩
          rw [hE] at this; exact Finset.notMem_empty j this))
    rw [evalSubTNK_fig8_scalarLobe1 hSub1 p1 T₀ A, evalSubTNK_fig8_scalarLobe1 hSub1 p1 T₁ A] at hEq
    rw [evalSubTNK_empty_eq_one (cycleInc n) _ hE, evalSubTNK_empty_eq_one (cycleInc n) _ hE,
        mul_one, mul_one, hRatioProd A] at hEq
    exact Units.ext (mul_right_cancel₀ (hProd0Ne A) (by rw [Units.val_one, one_mul]; exact hEq.symm))
  have hFullPrem : ∀ A ∈ P, fig8Pull2 A = Finset.univ →
      evalFullTNK (cycleInc n) C₀ ∅ emptyLegAssign =
        (wOf A : K) * evalFullTNK (cycleInc n) C₁ ∅ emptyLegAssign := by
    intro A hA hU
    have hEq := congrFun (hPrem A hA) (fun l =>
      match hl : l.1 with
      | Sum.inl k => p1 k
      | Sum.inr k => False.elim (by
          rcases (Finset.mem_filter.mp l.2).2.2 with ⟨e, heOut, hle⟩
          rcases (sum_inr_mem_figure8Inc e k).mp (hl ▸ hle) with ⟨j, rfl, _⟩
          have hj : j ∈ fig8Pull2 A := by rw [hU]; exact Finset.mem_univ j
          exact heOut (Finset.mem_filter.mp hj).2))
    rw [evalSubTNK_fig8_scalarLobe1 hSub1 p1 T₀ A, evalSubTNK_fig8_scalarLobe1 hSub1 p1 T₁ A,
        hRatioProd A] at hEq
    have hEvalU : ∀ (C : ∀ j : Fin n, HNTensorK K (fun l => Dom (Sum.inr l)) (cycleInc n j))
        (y : LegAssign (fun l => Dom (Sum.inr l)) (boundaryLegs (cycleInc n) (fig8Pull2 A))),
        evalSubTNK (cycleInc n) C (fig8Pull2 A) (boundaryLegs (cycleInc n) (fig8Pull2 A)) y =
          evalFullTNK (cycleInc n) C ∅ emptyLegAssign := by
      intro C y; unfold evalFullTNK
      exact (evalSubTNK_congr_set (cycleInc n) C hU (by rw [hU, boundaryLegs_univ]) y).trans
        (congrArg (evalSubTNK (cycleInc n) C Finset.univ ∅) (funext fun l => nomatch l.2))
    rw [hEvalU C₀, hEvalU C₁] at hEq
    apply mul_left_cancel₀ (hProd0Ne A)
    linear_combination hEq
  have hArcPrem : ∀ A ∈ P, ∀ (a : OpenArc n),
      fig8Pull2 A = a.arcFactors → boundaryLegs (cycleInc n) (fig8Pull2 A) = a.arcBoundary →
      cycleArcMapK (by omega : 2 ≤ n) C₀ a.start a.len =
        (wOf A : K) • cycleArcMapK (by omega : 2 ≤ n) C₁ a.start a.len := by
    intro A hA a hFac hBdry
    apply LinearMap.ext; intro v; ext y
    have hv : v = ∑ x, v x • Pi.single x (1 : K) := by ext b; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, LinearMap.smul_apply, map_sum, Finset.sum_apply, Pi.smul_apply, Finset.sum_apply,
        Finset.smul_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    let bF : LegAssign Dom (boundaryLegs (figure8Inc m n) A) := fun l =>
      match hl : l.1 with
      | Sum.inl k => p1 k
      | Sum.inr k =>
        have hkB : k ∈ a.arcBoundary := by
          rw [← hBdry]
          have h2 := hl ▸ l.2
          simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, fig8Pull2] at h2 ⊢
          rcases h2 with ⟨⟨e1, he1, hl1⟩, ⟨e2, he2, hl2⟩⟩
          rcases (sum_inr_mem_figure8Inc e1 k).mp hl1 with ⟨j1, rfl, h1⟩
          rcases (sum_inr_mem_figure8Inc e2 k).mp hl2 with ⟨j2, rfl, h2⟩
          exact ⟨⟨j1, he1, h1⟩, ⟨j2, he2, h2⟩⟩
        if hs : k = a.start then hs ▸ x
        else
          have he : a.arcEnd = k := ((by simpa [OpenArc.arcBoundary] using hkB : k = a.start ∨ k = a.arcEnd).resolve_left hs).symm
          he ▸ y
    have hEq := congrFun (hPrem A hA) bF
    rw [evalSubTNK_fig8_scalarLobe1 hSub1 p1 T₀ A bF, evalSubTNK_fig8_scalarLobe1 hSub1 p1 T₁ A bF,
        hRatioProd A] at hEq
    have hEvalC : ∀ C : ∀ j : Fin n, HNTensorK K (fun l => Dom (Sum.inr l)) (cycleInc n j),
        evalSubTNK (cycleInc n) C (fig8Pull2 A) (boundaryLegs (cycleInc n) (fig8Pull2 A))
          (fun l => bF ⟨Sum.inr l.1, by
            have hl := l.2; simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
            rcases hl with ⟨⟨j1, hj1, hl1⟩, ⟨j2, hj2, hl2⟩⟩
            exact ⟨⟨fig8Emb2 j1, (Finset.mem_filter.mp hj1).2, (sum_inr_mem_figure8Inc _ _).mpr ⟨j1, rfl, hl1⟩⟩,
                   ⟨fig8Emb2 j2, fun hIn => hj2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIn⟩),
                    (sum_inr_mem_figure8Inc _ _).mpr ⟨j2, rfl, hl2⟩⟩⟩⟩) =
        cycleArcMapK (by omega : 2 ≤ n) C a.start a.len (Pi.single x 1) y := by
      intro C
      rw [evalSubTNK_openArc_eq_arcMapK (by omega : 2 ≤ n) C a x y,
          evalSubTNK_congr_set (cycleInc n) C hFac hBdry]
      congr 1
    rw [hEvalC C₀, hEvalC C₁] at hEq
    have hEntry : cycleArcMapK (by omega : 2 ≤ n) C₀ a.start a.len (Pi.single x 1) y =
        (wOf A : K) * cycleArcMapK (by omega : 2 ≤ n) C₁ a.start a.len (Pi.single x 1) y := by
      apply mul_left_cancel₀ (hProd0Ne A); linear_combination hEq
    rw [hEntry]; ring
  -- Helper: uniqueness of `OpenArc n` with given `arcFactors` (`3 ≤ n`)!
  have hOpenArcUniq : ∀ (a₁ a₂ : OpenArc n), a₁.arcFactors = a₂.arcFactors → a₁ = a₂ := by
    rintro ⟨s1, l1, hp1, hl1⟩ ⟨s2, l2, hp2, hl2⟩ hEq
    have hCard : ∀ a : OpenArc n, a.arcFactors.card = a.len := by
      intro a
      rw [OpenArc.arcFactors, Finset.card_image_of_injOn, Finset.card_range]
      intro t1 ht1 t2 ht2 h
      have h0 : finNat n t1 = finNat n t2 := add_left_cancel h
      have hv := congrArg Fin.val h0
      simp only [finNat, Fin.val_ofNat, Nat.mod_eq_of_lt (lt_trans (Finset.mem_range.mp ht1) a.hlen_lt),
        Nat.mod_eq_of_lt (lt_trans (Finset.mem_range.mp ht2) a.hlen_lt)] at hv
      exact hv
    have hlEq : l1 = l2 := by
      have h1 := hCard ⟨s1, l1, hp1, hl1⟩
      have h2 := hCard ⟨s2, l2, hp2, hl2⟩
      have h3 := congrArg Finset.card hEq
      dsimp only at h1 h2; omega
    subst hlEq
    have hsEq : s1 = s2 := by
      -- `s1` is the UNIQUE element `x ∈ a₁.arcFactors` with `x - 1 ∉ a₁.arcFactors`!
      have hNotPrev : ∀ (s : Fin n) (l : ℕ) (hp : 1 ≤ l) (hl : l < n),
          s - 1 ∉ (OpenArc.mk s l hp hl).arcFactors := by
        intro s l _ hl hIn
        rcases Finset.mem_image.mp hIn with ⟨t, ht, hEq⟩
        have h1 : finNat n (t + 1) = 0 := by
          have : s + finNat n t + 1 = s := by rw [hEq, sub_add_cancel]
          have : s + finNat n (t + 1) = s + 0 := by simpa [finNat_add, finNat_one, add_assoc] using this
          exact add_left_cancel this
        have hv := congrArg Fin.val h1
        have htLt : t + 1 ≤ l := Nat.succ_le_of_lt (Finset.mem_range.mp ht)
        simp only [finNat, Fin.val_ofNat, Nat.mod_eq_of_lt (lt_of_le_of_lt htLt hl), Fin.val_zero] at hv
        omega
      have hs1In2 : s1 ∈ (OpenArc.mk s2 l1 hp1 hl1).arcFactors := by
        rw [← hEq]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp1, by simp [finNat_zero]⟩
      rcases Finset.mem_image.mp hs1In2 with ⟨t, ht, htEq⟩
      by_cases ht0 : t = 0
      · subst ht0; simpa [finNat_zero] using htEq.symm
      · exfalso
        have hPrevIn2 : s1 - 1 ∈ (OpenArc.mk s2 l1 hp1 hl1).arcFactors := by
          refine Finset.mem_image.mpr ⟨t - 1, Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega), ?_⟩
          rw [← htEq]
          have ht1 : t = (t - 1) + 1 := by omega
          conv_rhs => rw [ht1, finNat_add, finNat_one, ← add_assoc, add_sub_cancel_right]
        rw [← hEq] at hPrevIn2
        exact hNotPrev s1 l1 hp1 hl1 hPrevIn2
    subst hsEq; rfl
  -- Now dispatch Case 1 (full lobe-2 projection present) vs Case 2 (no full lobe-2 projection)!
  by_cases hHasFull : ∃ A₀ ∈ P, fig8Pull2 A₀ = Finset.univ
  · rcases hHasFull with ⟨A₀, hA₀P, hA₀U⟩
    let u : Kˣ := wOf A₀
    have hTrU := hFullPrem A₀ hA₀P hA₀U
    have hTr1Ne : evalFullTNK (cycleInc n) C₁ ∅ emptyLegAssign ≠ 0 := by
      intro h0; apply hSepR; rw [hTrU, h0, mul_zero, mul_zero]
    have hTr0Ne : evalFullTNK (cycleInc n) C₀ ∅ emptyLegAssign ≠ 0 := by
      rw [hTrU]; exact mul_ne_zero u.ne_zero hTr1Ne
    have huNeR : (u : K) ≠ (rTot : K) := by
      intro hEq; apply hSepR; rw [hTrU, hEq]
    -- Scale site `0` of `C₀` by `u⁻¹` to obtain equal nonzero traces!
    let C₀s := scaleSite (0 : Fin n) ((u⁻¹ : Kˣ) : K) C₀
    have hTrS : evalFullTNK (cycleInc n) C₀s ∅ emptyLegAssign =
        evalFullTNK (cycleInc n) C₁ ∅ emptyLegAssign := by
      unfold evalFullTNK; rw [evalSubTNK_scaleSite]
      simp only [Finset.mem_univ, ↓reduceIte]
      change ((u⁻¹ : Kˣ) : K) * evalFullTNK (cycleInc n) C₀ ∅ emptyLegAssign = _
      rw [hTrU, ← mul_assoc, Units.val_inv_eq_inv_val, inv_mul_cancel₀ u.ne_zero, one_mul]; rfl
    have hArcScale : ∀ (C : ∀ j : Fin n, HNTensorK K (fun l => Dom (Sum.inr l)) (cycleInc n j))
        (c : K) (a : OpenArc n),
        cycleArcMapK (by omega : 2 ≤ n) (scaleSite (0 : Fin n) c C) a.start a.len =
          (if (0 : Fin n) ∈ a.arcFactors then c else 1) • cycleArcMapK (by omega : 2 ≤ n) C a.start a.len := by
      intro C c a
      apply LinearMap.ext; intro v; ext y
      have hv : v = ∑ x, v x • Pi.single x (1 : K) := by ext b; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum, LinearMap.smul_apply, map_sum, Finset.sum_apply, Pi.smul_apply, Finset.sum_apply,
          Finset.smul_sum]
      apply Finset.sum_congr rfl; intro x _
      rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      rw [evalSubTNK_openArc_eq_arcMapK (by omega : 2 ≤ n),
          evalSubTNK_openArc_eq_arcMapK (by omega : 2 ≤ n), evalSubTNK_scaleSite]
      ring
    have hArcScaleD : ∀ (d : ℕ) (C : ∀ j : Fin n, HNTensorK K (fun _ => Fin d) (cycleInc n j))
        (c : K) (a : OpenArc n),
        cycleArcMapK (by omega : 2 ≤ n) (scaleSite (0 : Fin n) c C) a.start a.len =
          (if (0 : Fin n) ∈ a.arcFactors then c else 1) • cycleArcMapK (by omega : 2 ≤ n) C a.start a.len := by
      intro d C c a
      apply LinearMap.ext; intro v; ext y
      have hv : v = ∑ x, v x • Pi.single x (1 : K) := by ext b; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum, LinearMap.smul_apply, map_sum, Finset.sum_apply, Pi.smul_apply, Finset.sum_apply,
          Finset.smul_sum]
      apply Finset.sum_congr rfl; intro x _
      rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      rw [evalSubTNK_openArc_eq_arcMapK (by omega : 2 ≤ n),
          evalSubTNK_openArc_eq_arcMapK (by omega : 2 ≤ n), evalSubTNK_scaleSite]
      ring
    -- Build shifted weighted arcs `arcsS` for `(C₀s, C₁)`!
    let arcsS : List (WeightedArc n K) :=
      P.toList.filterMap fun A =>
        if hA : A ∈ P then
          if hArc : ∃ a : OpenArc n, fig8Pull2 A = a.arcFactors ∧
              boundaryLegs (cycleInc n) (fig8Pull2 A) = a.arcBoundary then
            let a := Classical.choose hArc
            some ⟨a, if (0 : Fin n) ∈ a.arcFactors then u⁻¹ * wOf A else wOf A⟩
          else none
        else none
    have hSatS : SatisfiesWeightedArcs (by omega : 2 ≤ n) C₀s C₁ arcsS := by
      intro e he
      rcases List.mem_filterMap.mp he with ⟨A, _, hSome⟩
      split_ifs at hSome with hA hArc
      have hEq := Option.some.inj hSome
      subst hEq
      let a := Classical.choose hArc
      rcases Classical.choose_spec hArc with ⟨hFac, hBdry⟩
      rw [hArcScale C₀ _ a, hArcPrem A hA a hFac hBdry, smul_smul]
      dsimp only [a]
      by_cases h0 : (0 : Fin n) ∈ (Classical.choose hArc).arcFactors <;> simp [h0, Units.val_mul]
    rcases weightedCycle_equalTrace_dim2 hn3 hn4 C₀s C₁ arcsS hSatS hTrS (hTrS.symm ▸ hTr1Ne) with
      ⟨d, hd, C₀s', C₁', hSat', hTrEq', hTrNe'⟩
    -- Unscale site `0` back by `u`!
    let C₀' := scaleSite (0 : Fin n) (u : K) C₀s'
    have hTr0' : evalFullTNK (cycleInc n) C₀' ∅ emptyLegAssign =
        (u : K) * evalFullTNK (cycleInc n) C₁' ∅ emptyLegAssign := by
      unfold evalFullTNK; rw [evalSubTNK_scaleSite]
      simp only [Finset.mem_univ, ↓reduceIte]
      exact congrArg ((u : K) * ·) hTrEq'
    refine hLiftBack d hd rSite C₀' C₁' hEmptyPrem ?_ ?_ ?_
    · intro A hA hU
      have hwEq : (wOf A : K) = (u : K) := by
        have h1 := hFullPrem A hA hU
        apply mul_right_cancel₀ hTr1Ne; exact h1.symm.trans hTrU
      rw [hTr0', hwEq]
    · intro A hA a hFac
      have hNE : (fig8Pull2 A).Nonempty := by
        rw [hFac]; exact ⟨a.start, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr a.hlen_pos, by simp [finNat_zero]⟩⟩
      have hProp2 : fig8Pull2 A ≠ Finset.univ := by
        rw [hFac]; intro hU
        have hcard := congrArg Finset.card hU
        rw [Finset.card_univ, Fintype.card_fin] at hcard
        have hle : a.arcFactors.card ≤ a.len := Finset.card_image_le.trans (by simp)
        have := a.hlen_lt; omega
      rcases cycle_connected_proper_eq_openArc hn3 (fig8Pull2_isFactorConn (hConn A hA) hNE) hProp2 with
        ⟨a', hFac', hBdry'⟩
      have haEq : a = a' := hOpenArcUniq a a' (hFac.symm.trans hFac')
      subst haEq
      have hEx : ∃ b : OpenArc n, fig8Pull2 A = b.arcFactors ∧
          boundaryLegs (cycleInc n) (fig8Pull2 A) = b.arcBoundary := ⟨a, hFac, hBdry'⟩
      have hChoose : Classical.choose hEx = a := hOpenArcUniq _ a ((Classical.choose_spec hEx).1.symm.trans hFac)
      have hMem : ⟨a, if (0 : Fin n) ∈ a.arcFactors then u⁻¹ * wOf A else wOf A⟩ ∈ arcsS := by
        refine List.mem_filterMap.mpr ⟨A, Finset.mem_toList.mpr hA, ?_⟩
        simp only [hA, hEx, ↓reduceDIte, hChoose]
      rw [hArcScaleD d C₀s' (u : K) a, hSat' _ hMem, smul_smul]
      by_cases h0 : (0 : Fin n) ∈ a.arcFactors
      · simp only [h0, ↓reduceIte, Units.val_mul, ← mul_assoc, Units.val_inv_eq_inv_val,
          mul_inv_cancel₀ u.ne_zero, one_mul]; rfl
      · simp only [h0, ↓reduceIte, one_mul]; rfl
    · rw [hTr0']; intro hEq; apply huNeR
      exact mul_right_cancel₀ (hTrEq' ▸ hTrNe') hEq
  · -- Case 2: NO `A ∈ P` has `fig8Pull2 A = Finset.univ`!
    push Not at hHasFull
    let arcs : List (WeightedArc n K) :=
      P.toList.filterMap fun A =>
        if hA : A ∈ P then
          if hArc : ∃ a : OpenArc n, fig8Pull2 A = a.arcFactors ∧
              boundaryLegs (cycleInc n) (fig8Pull2 A) = a.arcBoundary then
            some ⟨Classical.choose hArc, wOf A⟩
          else none
        else none
    have hSat : SatisfiesWeightedArcs (by omega : 2 ≤ n) C₀ C₁ arcs := by
      intro e he
      rcases List.mem_filterMap.mp he with ⟨A, _, hSome⟩
      split_ifs at hSome with hA hArc
      have hEq := Option.some.inj hSome; subst hEq
      rcases Classical.choose_spec hArc with ⟨hFac, hBdry⟩
      exact hArcPrem A hA _ hFac hBdry
    rcases weightedCycle_freeTrace_dim2 HasCubeRoots23.two_ne_zero HasCubeRoots23.three_ne_zero
        hn3 hn4 C₀ C₁ arcs hSat rTot hSepR with
      ⟨d, hd, C₀', C₁', hSat1', hSep1'⟩ | ⟨C₀', C₁', hSat', hSep'⟩
    · -- Subcase 2a: all lobe-1 scalars set to `1`!
      refine hLiftBack d hd (fun _ => 1) C₀' C₁' (fun _ _ _ => by simp)
        (fun A hA hU => absurd hU (hHasFull A hA)) ?_ (by simpa using hSep1')
      intro A hA a hFac
      have hNE : (fig8Pull2 A).Nonempty := by
        rw [hFac]; exact ⟨a.start, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr a.hlen_pos, by simp [finNat_zero]⟩⟩
      rcases cycle_connected_proper_eq_openArc hn3 (fig8Pull2_isFactorConn (hConn A hA) hNE)
          (hHasFull A hA) with ⟨a', hFac', hBdry'⟩
      have haEq : a = a' := hOpenArcUniq a a' (hFac.symm.trans hFac')
      subst haEq
      have hEx : ∃ b : OpenArc n, fig8Pull2 A = b.arcFactors ∧
          boundaryLegs (cycleInc n) (fig8Pull2 A) = b.arcBoundary := ⟨a, hFac, hBdry'⟩
      have hChoose : Classical.choose hEx = a := hOpenArcUniq _ a ((Classical.choose_spec hEx).1.symm.trans hFac)
      have hMem : (⟨a, 1⟩ : WeightedArc n K) ∈ arcs.map (fun e => (⟨e.arc, 1⟩ : WeightedArc n K)) := by
        refine List.mem_map.mpr ⟨⟨a, wOf A⟩, ?_, rfl⟩
        refine List.mem_filterMap.mpr ⟨A, Finset.mem_toList.mpr hA, ?_⟩
        simp only [hA, hEx, ↓reduceDIte, hChoose]
      simpa using hSat1' ⟨a, 1⟩ hMem
    · -- Subcase 2b: `d = 1 ≤ 2`, original lobe-1 ratios `rSite`!
      refine hLiftBack 1 (by omega) rSite C₀' C₁' hEmptyPrem
        (fun A hA hU => absurd hU (hHasFull A hA)) ?_ hSep'
      intro A hA a hFac
      have hNE : (fig8Pull2 A).Nonempty := by
        rw [hFac]; exact ⟨a.start, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr a.hlen_pos, by simp [finNat_zero]⟩⟩
      rcases cycle_connected_proper_eq_openArc hn3 (fig8Pull2_isFactorConn (hConn A hA) hNE)
          (hHasFull A hA) with ⟨a', hFac', hBdry'⟩
      have haEq : a = a' := hOpenArcUniq a a' (hFac.symm.trans hFac')
      subst haEq
      have hEx : ∃ b : OpenArc n, fig8Pull2 A = b.arcFactors ∧
          boundaryLegs (cycleInc n) (fig8Pull2 A) = b.arcBoundary := ⟨a, hFac, hBdry'⟩
      have hChoose : Classical.choose hEx = a := hOpenArcUniq _ a ((Classical.choose_spec hEx).1.symm.trans hFac)
      have hMem : ⟨a, wOf A⟩ ∈ arcs := by
        refine List.mem_filterMap.mpr ⟨A, Finset.mem_toList.mpr hA, ?_⟩
        simp only [hA, hEx, ↓reduceDIte, hChoose]
      exact hSat' _ hMem

/-- Symmetry: lobe-2 scalar separating twins on `C_m ∨ C_n` (`m ∈ {3, 4}`, `n ≥ 3`) also compress
to `TwinLE K (figure8Inc m n) P 2`! -/
theorem figure8_scalarLobe2_cutoff_two (K : Type) [Field K] [HasCubeRoots23 K]
    {m n : ℕ} [NeZero m] [NeZero n] (hm3 : 3 ≤ m) (hm4 : m ≤ 4) (hn3 : 3 ≤ n)
    (P : Finset (Finset (Fig8Site m n)))
    (hConn : ∀ A ∈ P, IsFactorConn (figure8Inc m n) A)
    (hTwin : HasScalarLobe2Twin K m n P) :
    TwinLE K (figure8Inc m n) P 2 := by
  let eE : Fig8Site m n ≃ Fig8Site n m :=
    { toFun := fun e => match e with
        | none => none
        | some (Sum.inl i) => some (Sum.inr i)
        | some (Sum.inr j) => some (Sum.inl j)
      invFun := fun e => match e with
        | none => none
        | some (Sum.inl j) => some (Sum.inr j)
        | some (Sum.inr i) => some (Sum.inl i)
      left_inv := fun e => by rcases e with _ | (i | j) <;> rfl
      right_inv := fun e => by rcases e with _ | (j | i) <;> rfl }
  let eL : Fig8Leg m n ≃ Fig8Leg n m := Equiv.sumComm (Fin m) (Fin n)
  have hInc : ∀ e : Fig8Site m n, (figure8Inc m n e).map eL.toEmbedding = figure8Inc n m (eE e) := by
    intro e; ext l; rcases e with _ | (i | j) <;> rcases l with l1 | l2 <;>
      simp [figure8Inc, eE, eL]
  let P' : Finset (Finset (Fig8Site n m)) := P.image (fun A => A.map eE.toEmbedding)
  have hConn' : ∀ B ∈ P', IsFactorConn (figure8Inc n m) B := by
    intro B hB
    rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
    rcases hConn A hA with ⟨⟨a₀, ha₀⟩, hPath⟩
    refine ⟨⟨eE a₀, Finset.mem_map_of_mem eE.toEmbedding ha₀⟩, ?_⟩
    intro u hu v hv
    rcases Finset.mem_map.mp hu with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hv with ⟨b, hb, rfl⟩
    have hp := hPath a ha b hb
    clear hv hb
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | @tail p q _ hpq ih =>
      refine ih.tail ⟨Finset.mem_map_of_mem _ hpq.1, Finset.mem_map_of_mem _ hpq.2.1, ?_⟩
      rcases hpq.2.2 with ⟨l, hl⟩
      refine ⟨eL l, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · dsimp only [Equiv.toEmbedding_apply]; rw [← hInc p]; exact Finset.mem_map_of_mem _ (Finset.mem_inter.mp hl).1
      · dsimp only [Equiv.toEmbedding_apply]; rw [← hInc q]; exact Finset.mem_map_of_mem _ (Finset.mem_inter.mp hl).2
  -- Transport `HasScalarLobe2Twin` along `(eE, eL)` to `HasScalarLobe1Twin` on `figure8Inc n m`!
  have hTwin1 : HasScalarLobe1Twin K n m P' := by
    rcases hTwin with ⟨Dom, _, _, hCard2, T₀, T₁, hPrem, hSep⟩
    let Dom' : Fig8Leg n m → Type := fun l => Dom (eL.symm l)
    have hMem : ∀ (e : Fig8Site m n) (l : Fig8Leg n m), l ∈ figure8Inc n m (eE e) ↔ eL.symm l ∈ figure8Inc m n e := by
      intro e l; rw [← hInc e, Finset.mem_map]
      exact ⟨fun ⟨a, ha, h⟩ => by simpa [← h] using ha, fun h => ⟨eL.symm l, h, eL.apply_symm_apply l⟩⟩
    let mapT (T : ∀ e : Fig8Site m n, HNTensorK K Dom (figure8Inc m n e)) :
        ∀ e : Fig8Site n m, HNTensorK K Dom' (figure8Inc n m e) := fun e x =>
      T (eE.symm e) (fun l =>
        have hIn : eL l.1 ∈ figure8Inc n m e := by
          have := (hMem (eE.symm e) (eL l.1)).mpr (by simp)
          simpa using this
        (eL.symm_apply_apply l.1) ▸ x ⟨eL l.1, hIn⟩)
    -- Reuse the exact invariance of `evalSubTNK` under `(eE, eL)`!
    have hBdryEq : ∀ (A : Finset (Fig8Site m n)) (l : Fig8Leg n m),
        l ∈ boundaryLegs (figure8Inc n m) (A.map eE.toEmbedding) ↔ eL.symm l ∈ boundaryLegs (figure8Inc m n) A := by
      intro A l
      simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · rintro ⟨⟨_, ⟨a, ha, rfl⟩, hla⟩, ⟨e2, he2Out, hle2⟩⟩
        refine ⟨⟨a, ha, (hMem a l).mp hla⟩, ⟨eE.symm e2, fun hIn => he2Out ⟨eE.symm e2, hIn, eE.apply_symm_apply e2⟩,
          (hMem (eE.symm e2) l).mp (by simpa using hle2)⟩⟩
      · rintro ⟨⟨a, ha, hla⟩, ⟨b, hbOut, hlb⟩⟩
        refine ⟨⟨eE a, ⟨a, ha, rfl⟩, (hMem a l).mpr hla⟩,
                ⟨eE b, fun ⟨c, hc, hce⟩ => hbOut (eE.injective hce ▸ hc), (hMem b l).mpr hlb⟩⟩
    have hEvalEq : ∀ (T : ∀ e : Fig8Site m n, HNTensorK K Dom (figure8Inc m n e))
        (A : Finset (Fig8Site m n)) (x : LegAssign Dom' (boundaryLegs (figure8Inc n m) (A.map eE.toEmbedding))),
        evalSubTNK (figure8Inc n m) (mapT T) (A.map eE.toEmbedding)
          (boundaryLegs (figure8Inc n m) (A.map eE.toEmbedding)) x =
        evalSubTNK (figure8Inc m n) T A (boundaryLegs (figure8Inc m n) A)
          (fun l => (eL.symm_apply_apply l.1) ▸ x ⟨eL l.1, (hBdryEq A (eL l.1)).mpr (by simp)⟩) := by
      intro T A x
      have hIntEq : ∀ l : Fig8Leg n m,
          l ∈ (A.map eE.toEmbedding).biUnion (figure8Inc n m) \ boundaryLegs (figure8Inc n m) (A.map eE.toEmbedding) ↔
          eL.symm l ∈ A.biUnion (figure8Inc m n) \ boundaryLegs (figure8Inc m n) A := by
        intro l; simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_map, hBdryEq]
        constructor
        · rintro ⟨⟨_, ⟨a, ha, rfl⟩, hla⟩, hNB⟩; exact ⟨⟨a, ha, (hMem a l).mp hla⟩, hNB⟩
        · rintro ⟨⟨a, ha, hla⟩, hNB⟩; exact ⟨⟨eE a, ⟨a, ha, rfl⟩, (hMem a l).mpr hla⟩, hNB⟩
      let eW : LegAssign Dom (A.biUnion (figure8Inc m n) \ boundaryLegs (figure8Inc m n) A) ≃
          LegAssign Dom' ((A.map eE.toEmbedding).biUnion (figure8Inc n m) \ boundaryLegs (figure8Inc n m) (A.map eE.toEmbedding)) :=
        { toFun := fun w l => w ⟨eL.symm l.1, (hIntEq l.1).mp l.2⟩
          invFun := fun w l => (eL.symm_apply_apply l.1) ▸ w ⟨eL l.1, (hIntEq (eL l.1)).mpr (by simp)⟩
          left_inv := fun w => funext fun ⟨l, hl⟩ => by
            have hDep : ∀ {p q : Fig8Leg m n} (hpq : p = q)
                (hp : p ∈ A.biUnion (figure8Inc m n) \ boundaryLegs (figure8Inc m n) A)
                (hq : q ∈ A.biUnion (figure8Inc m n) \ boundaryLegs (figure8Inc m n) A),
                @Eq.ndrec (Fig8Leg m n) p Dom (w ⟨p, hp⟩) q hpq = w ⟨q, hq⟩ := by
              intro p q hpq; subst hpq; intro hp hq; rfl
            exact hDep (eL.symm_apply_apply l) _ hl
          right_inv := fun w => funext fun ⟨l, hl⟩ => by
            have hDep : ∀ {a b : Fig8Leg n m} (hab : a = b)
                (ha : a ∈ (A.map eE.toEmbedding).biUnion (figure8Inc n m) \ boundaryLegs (figure8Inc n m) (A.map eE.toEmbedding))
                (hb : b ∈ (A.map eE.toEmbedding).biUnion (figure8Inc n m) \ boundaryLegs (figure8Inc n m) (A.map eE.toEmbedding)),
                @Eq.ndrec (Fig8Leg m n) (eL.symm a) Dom (w ⟨a, ha⟩) (eL.symm b) (congrArg eL.symm hab) = w ⟨b, hb⟩ := by
              intro a b hab; subst hab; intro ha hb; rfl
            exact hDep (eL.apply_symm_apply l) _ hl }
      let eF : ↥A ≃ ↥(A.map eE.toEmbedding) :=
        ⟨fun a => ⟨eE a.1, Finset.mem_map_of_mem _ a.2⟩,
         fun b => ⟨eE.symm b.1, by rcases Finset.mem_map.mp b.2 with ⟨a, ha, h⟩; simpa [← h] using ha⟩,
         fun ⟨a, _⟩ => Subtype.ext (eE.symm_apply_apply a),
         fun ⟨b, _⟩ => Subtype.ext (eE.apply_symm_apply b)⟩
      unfold evalSubTNK
      rw [← Equiv.sum_comp eW]
      apply Finset.sum_congr rfl; intro w _
      rw [← Equiv.prod_comp eF]
      apply Finset.prod_congr rfl; intro ⟨a, ha⟩ _
      dsimp only [eF, mapT, Equiv.coe_fn_mk]
      have hEa : eE.symm (eE a) = a := eE.symm_apply_apply a
      have hTcongr : ∀ (p q : Fig8Site m n) (hpq : p = q)
          (f : LegAssign Dom (figure8Inc m n p)) (g : LegAssign Dom (figure8Inc m n q)),
          (∀ l : Fig8Leg m n, (hp : l ∈ figure8Inc m n p) → (hq : l ∈ figure8Inc m n q) →
            f ⟨l, hp⟩ = g ⟨l, hq⟩) → T p f = T q g := by
        intro p q hpq; subst hpq; intro f g hfg; congr 1; funext ⟨l, hl⟩; exact hfg l hl hl
      apply hTcongr (eE.symm (eE a)) a hEa
      intro l hp hq
      by_cases hB : l ∈ boundaryLegs (figure8Inc m n) A
      · have hB' : eL l ∈ boundaryLegs (figure8Inc n m) (A.map eE.toEmbedding) :=
          (hBdryEq A (eL l)).mpr (by simpa using hB)
        simp only [hB, hB', ↓reduceDIte]
      · have hB' : eL l ∉ boundaryLegs (figure8Inc n m) (A.map eE.toEmbedding) :=
          fun h => hB (by simpa using (hBdryEq A (eL l)).mp h)
        simp only [hB, hB', ↓reduceDIte, eW, Equiv.coe_fn_mk]
        have hDep : ∀ {p q : Fig8Leg m n} (hpq : p = q)
            (hp : p ∈ A.biUnion (figure8Inc m n) \ boundaryLegs (figure8Inc m n) A)
            (hq : q ∈ A.biUnion (figure8Inc m n) \ boundaryLegs (figure8Inc m n) A),
            @Eq.ndrec (Fig8Leg m n) p Dom (w ⟨p, hp⟩) q hpq = w ⟨q, hq⟩ := by
          intro p q hpq; subst hpq; intro hp hq; rfl
        exact hDep (eL.symm_apply_apply l) _ _
    refine ⟨Dom', inferInstance, inferInstance, fun l => hCard2 l, mapT T₀, mapT T₁, ?_, ?_⟩
    · intro B hB; rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
      funext x; rw [hEvalEq T₀ A x, hEvalEq T₁ A x, hPrem A hA]
    · intro hEq; apply hSep; funext xEmp
      have hU : (Finset.univ : Finset (Fig8Site m n)).map eE.toEmbedding = Finset.univ := by
        ext b; simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
        exact ⟨eE.symm b, eE.apply_symm_apply b⟩
      have hVal := congrFun hEq emptyLegAssign
      have hLiftF : ∀ T : ∀ e : Fig8Site m n, HNTensorK K Dom (figure8Inc m n e),
          evalFullTNK (figure8Inc n m) (mapT T) ∅ emptyLegAssign = evalFullTNK (figure8Inc m n) T ∅ xEmp := by
        intro T; unfold evalFullTNK
        have hBdryMap : boundaryLegs (figure8Inc n m) ((Finset.univ : Finset (Fig8Site m n)).map eE.toEmbedding) = ∅ := by
          rw [hU, boundaryLegs_univ]
        have h1 := hEvalEq T Finset.univ (fun l => False.elim (Finset.notMem_empty l.1 (hBdryMap ▸ l.2)))
        calc evalSubTNK (figure8Inc n m) (mapT T) Finset.univ ∅ emptyLegAssign
            = evalSubTNK (figure8Inc n m) (mapT T) ((Finset.univ : Finset (Fig8Site m n)).map eE.toEmbedding)
                (boundaryLegs (figure8Inc n m) ((Finset.univ : Finset (Fig8Site m n)).map eE.toEmbedding))
                (fun l => False.elim (Finset.notMem_empty l.1 (hBdryMap ▸ l.2))) :=
              (evalSubTNK_congr_set (figure8Inc n m) (mapT T) hU.symm hBdryMap.symm emptyLegAssign).trans
                (congrArg (evalSubTNK (figure8Inc n m) (mapT T) _ _)
                  (funext fun l => False.elim (Finset.notMem_empty l.1 (hBdryMap ▸ l.2))))
          _ = evalSubTNK (figure8Inc m n) T Finset.univ (boundaryLegs (figure8Inc m n) Finset.univ) _ := h1
          _ = evalSubTNK (figure8Inc m n) T Finset.univ ∅ xEmp :=
              (evalSubTNK_congr_set (figure8Inc m n) T rfl (boundaryLegs_univ _) _).trans
                (congrArg (evalSubTNK (figure8Inc m n) T Finset.univ ∅) (funext fun l => nomatch l.2))
      rw [hLiftF T₀, hLiftF T₁] at hVal; exact hVal
  have hDim2' := figure8_scalarLobe1_cutoff_two K hn3 hm3 hm4 P' hConn' hTwin1
  refine twinLE_of_graphIso eE.symm eL.symm (fun e => ?_) ?_ hDim2'
  · ext l; rcases e with _ | (j | i) <;> rcases l with l1 | l2 <;>
      simp [figure8Inc, eE, eL]
  · ext A; simp only [P', Finset.mem_image]
    constructor
    · intro hA; refine ⟨A.map eE.toEmbedding, ⟨A, hA, rfl⟩, ?_⟩
      ext e; simp
    · rintro ⟨B, ⟨C, hC, rfl⟩, rfl⟩
      have hEq : (C.map eE.toEmbedding).map eE.symm.toEmbedding = C := by ext e; simp
      rwa [hEq]

/-! #### Open-Path Block Decomposition / Tag-Slice Theorem (`15b-figure-eight.md`) -/

/-- Cut hypothesis: every hub premise omits at least one non-hub site of lobe 1. -/
def EveryHubInputCutsLobe1 (m n : ℕ) [NeZero m] [NeZero n]
    (P : Finset (Finset (Fig8Site m n))) : Prop :=
  ∀ A ∈ P, (none : Fig8Site m n) ∈ A → ¬ fig8Lobe1 m n ⊆ A

/-- Tagged lobe-1 domain: `Tag × Block l` on lobe-1 wires `Sum.inl l`, `Dom2 l` on lobe-2 wires. -/
def TaggedLobe1Dom {m n : ℕ} (Tag : Type) (Block : Fin m → Type) (Dom2 : Fin n → Type) :
    Fig8Leg m n → Type
  | Sum.inl l => Tag × Block l
  | Sum.inr l => Dom2 l

instance instFintypeTaggedLobe1Dom {m n : ℕ} {Tag : Type} [Fintype Tag]
    {Block : Fin m → Type} [∀ l, Fintype (Block l)]
    {Dom2 : Fin n → Type} [∀ l, Fintype (Dom2 l)] :
    ∀ l : Fig8Leg m n, Fintype (TaggedLobe1Dom Tag Block Dom2 l)
  | Sum.inl _ => inferInstanceAs (Fintype (Tag × _))
  | Sum.inr _ => inferInstanceAs (Fintype (Dom2 _))

instance instDecidableEqTaggedLobe1Dom {m n : ℕ} {Tag : Type} [DecidableEq Tag]
    {Block : Fin m → Type} [∀ l, DecidableEq (Block l)]
    {Dom2 : Fin n → Type} [∀ l, DecidableEq (Dom2 l)] :
    ∀ l : Fig8Leg m n, DecidableEq (TaggedLobe1Dom Tag Block Dom2 l)
  | Sum.inl _ => inferInstanceAs (DecidableEq (Tag × _))
  | Sum.inr _ => inferInstanceAs (DecidableEq (Dom2 _))

/-- A tensor network on `TaggedLobe1Dom` preserves tags along the non-hub path of lobe 1 if every
non-hub lobe-1 site vanishes whenever its two incident lobe-1 wires carry distinct tags. -/
def HasTaggedLobe1 {K : Type} [Field K] {m n : ℕ} [NeZero m] [NeZero n]
    {Tag : Type} {Block : Fin m → Type} {Dom2 : Fin n → Type}
    (T : ∀ e : Fig8Site m n, HNTensorK K (TaggedLobe1Dom Tag Block Dom2) (figure8Inc m n e)) : Prop :=
  ∀ (i : {i : Fin m // i ≠ 0})
    (x : LegAssign (TaggedLobe1Dom Tag Block Dom2) (figure8Inc m n (some (Sum.inl i)))),
    (x ⟨Sum.inl i.1, (sum_inl_mem_figure8Inc _ _).mpr ⟨i.1, by simp [fig8Emb1, i.2], Finset.mem_insert_self _ _⟩⟩).1 ≠
    (x ⟨Sum.inl (i.1 + 1), (sum_inl_mem_figure8Inc _ _).mpr ⟨i.1, by simp [fig8Emb1, i.2], Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩).1 →
    T (some (Sum.inl i)) x = 0

/-- Sliced domain at a fixed tag `t : Tag`: `Block l` on lobe 1, `Dom2 l` on lobe 2. -/
def SlicedLobe1Dom {m n : ℕ} (Block : Fin m → Type) (Dom2 : Fin n → Type) :
    Fig8Leg m n → Type
  | Sum.inl l => Block l
  | Sum.inr l => Dom2 l

instance instFintypeSlicedLobe1Dom {m n : ℕ}
    {Block : Fin m → Type} [∀ l, Fintype (Block l)]
    {Dom2 : Fin n → Type} [∀ l, Fintype (Dom2 l)] :
    ∀ l : Fig8Leg m n, Fintype (SlicedLobe1Dom Block Dom2 l)
  | Sum.inl _ => inferInstanceAs (Fintype (Block _))
  | Sum.inr _ => inferInstanceAs (Fintype (Dom2 _))

instance instDecidableEqSlicedLobe1Dom {m n : ℕ}
    {Block : Fin m → Type} [∀ l, DecidableEq (Block l)]
    {Dom2 : Fin n → Type} [∀ l, DecidableEq (Dom2 l)] :
    ∀ l : Fig8Leg m n, DecidableEq (SlicedLobe1Dom Block Dom2 l)
  | Sum.inl _ => inferInstanceAs (DecidableEq (Block _))
  | Sum.inr _ => inferInstanceAs (DecidableEq (Dom2 _))

/-- Slice a tagged-lobe-1 tensor network to a single tag `t : Tag`. -/
def sliceLobe1 {K : Type} [Field K] {m n : ℕ} [NeZero m] [NeZero n]
    {Tag : Type} {Block : Fin m → Type} {Dom2 : Fin n → Type} (t : Tag)
    (T : ∀ e : Fig8Site m n, HNTensorK K (TaggedLobe1Dom Tag Block Dom2) (figure8Inc m n e)) :
    ∀ e : Fig8Site m n, HNTensorK K (SlicedLobe1Dom Block Dom2) (figure8Inc m n e) := fun e x =>
  T e (fun l =>
    match hl : l.1 with
    | Sum.inl k => (t, x ⟨Sum.inl k, hl ▸ l.2⟩)
    | Sum.inr k => x ⟨Sum.inr k, hl ▸ l.2⟩)

/-- **HEADLINE THEOREM 4D (`figure8_openLobe_tagSlice`):**
On `C_m ∨ C_n` (`m ≥ 2`), if `(T₀, T₁)` is a separating twin whose lobe-1 non-hub path preserves a
common finite tag set `Tag`, and every hub premise cuts lobe 1 (`EveryHubInputCutsLobe1`), then
there exists a single tag `t : Tag` whose sliced pair `(sliceLobe1 t T₀, sliceLobe1 t T₁)` is
still a separating twin! -/
theorem figure8_openLobe_tagSlice {K : Type} [Field K] {m n : ℕ} [NeZero m] [NeZero n] (hm : 2 ≤ m)
    {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    {Block : Fin m → Type} [∀ l, Fintype (Block l)] [∀ l, DecidableEq (Block l)]
    {Dom2 : Fin n → Type} [∀ l, Fintype (Dom2 l)] [∀ l, DecidableEq (Dom2 l)]
    {P : Finset (Finset (Fig8Site m n))}
    (hCut : EveryHubInputCutsLobe1 m n P)
    (T₀ T₁ : ∀ e : Fig8Site m n, HNTensorK K (TaggedLobe1Dom Tag Block Dom2) (figure8Inc m n e))
    (hTag0 : HasTaggedLobe1 T₀) (hTag1 : HasTaggedLobe1 T₁)
    (hPrem : ∀ A ∈ P, evalSubTNK (figure8Inc m n) T₀ A (boundaryLegs (figure8Inc m n) A) =
      evalSubTNK (figure8Inc m n) T₁ A (boundaryLegs (figure8Inc m n) A))
    (hSep : evalFullTNK (figure8Inc m n) T₀ ∅ ≠ evalFullTNK (figure8Inc m n) T₁ ∅) :
    ∃ t : Tag,
      (∀ A ∈ P, evalSubTNK (figure8Inc m n) (sliceLobe1 t T₀) A (boundaryLegs (figure8Inc m n) A) =
        evalSubTNK (figure8Inc m n) (sliceLobe1 t T₁) A (boundaryLegs (figure8Inc m n) A)) ∧
      evalFullTNK (figure8Inc m n) (sliceLobe1 t T₀) ∅ ≠
        evalFullTNK (figure8Inc m n) (sliceLobe1 t T₁) ∅ := by
  classical
  -- Part 1: Full contraction splits as the sum over `t : Tag` of the sliced full contractions!
  have hFullSum : ∀ (T : ∀ e : Fig8Site m n, HNTensorK K (TaggedLobe1Dom Tag Block Dom2) (figure8Inc m n e)),
      HasTaggedLobe1 T →
      evalFullTNK (figure8Inc m n) T ∅ emptyLegAssign =
        ∑ t : Tag, evalFullTNK (figure8Inc m n) (sliceLobe1 t T) ∅ emptyLegAssign := by
    intro T hTag
    have hAllLegs : (Finset.univ : Finset (Fig8Site m n)).biUnion (figure8Inc m n) \ ∅ = Finset.univ := by
      ext l; simp [figure8Inc_active m n l]
    -- Partition `w : LegAssign (TaggedLobe1Dom ...) univ` into `(tags : Fin m → Tag, blocks : LegAssign (SlicedLobe1Dom ...) univ)`.
    let eFull : ((Fin m → Tag) × LegAssign (SlicedLobe1Dom Block Dom2)
        ((Finset.univ : Finset (Fig8Site m n)).biUnion (figure8Inc m n) \ ∅)) ≃
        LegAssign (TaggedLobe1Dom Tag Block Dom2)
          ((Finset.univ : Finset (Fig8Site m n)).biUnion (figure8Inc m n) \ ∅) :=
      { toFun := fun ⟨tags, w⟩ l =>
          match hl : l.1 with
          | Sum.inl k => (tags k, w ⟨Sum.inl k, hl ▸ l.2⟩)
          | Sum.inr k => w ⟨Sum.inr k, hl ▸ l.2⟩
        invFun := fun w =>
          (fun k => (w ⟨Sum.inl k, hAllLegs.symm ▸ Finset.mem_univ _⟩).1,
           fun l => match hl : l.1 with
             | Sum.inl k => (w ⟨Sum.inl k, hl ▸ l.2⟩).2
             | Sum.inr k => w ⟨Sum.inr k, hl ▸ l.2⟩)
        left_inv := fun ⟨tags, w⟩ => Prod.ext (funext fun k => rfl)
          (funext fun ⟨l, hl⟩ => by rcases l with k | k <;> rfl)
        right_inv := fun w => funext fun ⟨l, hl⟩ => by rcases l with k | k <;> rfl }
    unfold evalFullTNK evalSubTNK
    rw [← Equiv.sum_comp eFull, Fintype.sum_prod_type]
    -- Any non-constant `tags : Fin m → Tag` gives `0` because the non-hub path `1, 2, ..., m - 1`
    -- forces `tags 1 = tags 2 = ... = tags (m - 1) = tags 0`!
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun t : Tag => fun _ : Fin m => t)))]
    · rw [Finset.sum_image (fun t1 _ t2 _ h => congrFun h 0)]
      apply Finset.sum_congr rfl; intro t _
      apply Finset.sum_congr rfl; intro w _
      apply Finset.prod_congr rfl; intro ⟨e, _⟩ _
      dsimp only [sliceLobe1, eFull, Equiv.coe_fn_mk]
      apply congrArg (T e); funext ⟨l, hl⟩
      rcases l with k | k <;> (simp; rfl)
    · intro tags _ hNotConst
      apply Finset.sum_eq_zero; intro w _
      -- Since `tags` is not constant, there exists `k : Fin m` with `k ≠ 0` and `tags k ≠ tags (k + 1)`!
      have hJump : ∃ i : {i : Fin m // i ≠ 0}, tags i.1 ≠ tags (i.1 + 1) := by
        by_contra hall; push Not at hall
        apply hNotConst
        refine Finset.mem_image.mpr ⟨tags 1, Finset.mem_univ _, ?_⟩
        -- Show `∀ r : ℕ, 1 ≤ r → r ≤ m → tags (finNat m r) = tags 1` by induction!
        have hChain : ∀ r : ℕ, 1 ≤ r → r ≤ m → tags (finNat m r) = tags 1 := by
          intro r; induction r with
          | zero => intro h; omega
          | succ r ihr =>
            intro _ hle
            by_cases hr0 : r = 0
            · subst hr0; simp [finNat_one]
            · have hrPos : 1 ≤ r := by omega
              have hrLt : r < m := by omega
              have hNe0 : finNat m r ≠ 0 := by
                intro h0; have hv := congrArg Fin.val h0
                simp only [finNat, Fin.val_ofNat, Nat.mod_eq_of_lt hrLt, Fin.val_zero] at hv; omega
              have hStep := hall ⟨finNat m r, hNe0⟩
              have hAdd : finNat m r + 1 = finNat m (r + 1) := by rw [← finNat_one, ← finNat_add]
              rw [hAdd] at hStep
              exact hStep.symm.trans (ihr hrPos (by omega))
        funext k
        by_cases hk0 : k = 0
        · subst hk0
          have h := hChain m (by omega) le_rfl
          rw [finNat_self] at h; exact h.symm
        · have hkPos : 1 ≤ k.val := by
            by_contra h0; apply hk0; exact Fin.ext (by rw [Fin.val_zero]; omega)
          have h := hChain k.val hkPos (le_of_lt k.isLt)
          have hkEq : finNat m k.val = k := by
            apply Fin.ext; simp [finNat]
          rw [hkEq] at h; exact h.symm
      rcases hJump with ⟨i, hiJump⟩
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨some (Sum.inl i), Finset.mem_univ _⟩ : ↥(Finset.univ : Finset (Fig8Site m n))))
      apply hTag i
      simpa [eFull] using hiJump
  -- Part 2: For every `A ∈ P` and every `t : Tag`, `evalSubTNK (sliceLobe1 t T) A x = evalSubTNK T A (tagBdry t x)`!
  have hPremSlice : ∀ (T : ∀ e : Fig8Site m n, HNTensorK K (TaggedLobe1Dom Tag Block Dom2) (figure8Inc m n e)),
      HasTaggedLobe1 T →
      ∀ (A : Finset (Fig8Site m n)), A ∈ P → ∀ (t : Tag)
        (x : LegAssign (SlicedLobe1Dom Block Dom2) (boundaryLegs (figure8Inc m n) A)),
        evalSubTNK (figure8Inc m n) (sliceLobe1 t T) A (boundaryLegs (figure8Inc m n) A) x =
        evalSubTNK (figure8Inc m n) T A (boundaryLegs (figure8Inc m n) A) (fun l =>
          match hl : l.1 with
          | Sum.inl k => (t, x ⟨Sum.inl k, hl ▸ l.2⟩)
          | Sum.inr k => x ⟨Sum.inr k, hl ▸ l.2⟩) := by
    intro T hTag A hA t x
    let IntSet := A.biUnion (figure8Inc m n) \ boundaryLegs (figure8Inc m n) A
    let IntL1 := Finset.univ.filter (fun k : Fin m => Sum.inl k ∈ IntSet)
    let tagBdry : LegAssign (TaggedLobe1Dom Tag Block Dom2) (boundaryLegs (figure8Inc m n) A) := fun l =>
      match hl : l.1 with
      | Sum.inl k => (t, x ⟨Sum.inl k, hl ▸ l.2⟩)
      | Sum.inr k => x ⟨Sum.inr k, hl ▸ l.2⟩
    let eInt : ((↥IntL1 → Tag) × LegAssign (SlicedLobe1Dom Block Dom2) IntSet) ≃
        LegAssign (TaggedLobe1Dom Tag Block Dom2) IntSet :=
      { toFun := fun ⟨tags, w⟩ l =>
          match hl : l.1 with
          | Sum.inl k => (tags ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl ▸ l.2⟩⟩, w ⟨Sum.inl k, hl ▸ l.2⟩)
          | Sum.inr k => w ⟨Sum.inr k, hl ▸ l.2⟩
        invFun := fun w =>
          (fun k => (w ⟨Sum.inl k.1, (Finset.mem_filter.mp k.2).2⟩).1,
           fun l => match hl : l.1 with
             | Sum.inl k => (w ⟨Sum.inl k, hl ▸ l.2⟩).2
             | Sum.inr k => w ⟨Sum.inr k, hl ▸ l.2⟩)
        left_inv := fun ⟨tags, w⟩ => Prod.ext (funext fun ⟨k, _⟩ => rfl)
          (funext fun ⟨l, _⟩ => by rcases l with k | k <;> rfl)
        right_inv := fun w => funext fun ⟨l, _⟩ => by rcases l with k | k <;> rfl }
    unfold evalSubTNK
    rw [← Equiv.sum_comp eInt, Fintype.sum_prod_type]
    -- Show that ONLY `tags = fun _ => t` can yield a nonzero product!
    rw [Finset.sum_eq_single (fun _ : ↥IntL1 => t)]
    · apply Finset.sum_congr rfl; intro w _
      apply Finset.prod_congr rfl; intro ⟨e, _⟩ _
      dsimp only [sliceLobe1, tagBdry, eInt, Equiv.coe_fn_mk]
      apply congrArg (T e); funext ⟨l, hl⟩
      rcases l with k | k
      · by_cases hB : Sum.inl k ∈ boundaryLegs (figure8Inc m n) A <;> (simp [hB]; rfl)
      · by_cases hB : Sum.inr k ∈ boundaryLegs (figure8Inc m n) A <;> (simp [hB]; rfl)
    · intro tags _ hne
      apply Finset.sum_eq_zero; intro w _
      -- Define `fullTag k`: `tags k` if `Sum.inl k ∈ IntSet`, else `t`!
      let fullTag : Fin m → Tag := fun k =>
        if hk : Sum.inl k ∈ IntSet then tags ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩ else t
      -- If some non-hub site `i ∈ A` has `fullTag i.1 ≠ fullTag (i.1 + 1)`, the product vanishes by `hTag`!
      by_cases hBad : ∃ i : {i : Fin m // i ≠ 0}, (some (Sum.inl i) : Fig8Site m n) ∈ A ∧ fullTag i.1 ≠ fullTag (i.1 + 1)
      · rcases hBad with ⟨i, hiA, hiDiff⟩
        apply Finset.prod_eq_zero (Finset.mem_univ ⟨some (Sum.inl i), hiA⟩)
        apply hTag i
        have hTagAt : ∀ (k : Fin m) (hk : Sum.inl k ∈ figure8Inc m n (some (Sum.inl i))),
            ((if h : Sum.inl k ∈ boundaryLegs (figure8Inc m n) A then tagBdry ⟨Sum.inl k, h⟩
              else eInt (tags, w) ⟨Sum.inl k, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨_, hiA, hk⟩, h⟩⟩) :
              Tag × Block k).1 = fullTag k := by
          intro k hk
          by_cases hB : Sum.inl k ∈ boundaryLegs (figure8Inc m n) A
          · have hNI : Sum.inl k ∉ IntSet := fun hi => (Finset.mem_sdiff.mp hi).2 hB
            simp [hB, hNI, tagBdry, fullTag]
          · have hI : Sum.inl k ∈ IntSet := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨_, hiA, hk⟩, hB⟩
            simp [hB, hI, eInt, fullTag]
        have hki : Sum.inl i.1 ∈ figure8Inc m n (some (Sum.inl i)) :=
          (sum_inl_mem_figure8Inc _ _).mpr ⟨i.1, by simp [fig8Emb1, i.2], Finset.mem_insert_self _ _⟩
        have hki1 : Sum.inl (i.1 + 1) ∈ figure8Inc m n (some (Sum.inl i)) :=
          (sum_inl_mem_figure8Inc _ _).mpr ⟨i.1, by simp [fig8Emb1, i.2], by simp [cycleInc]⟩
        exact ne_of_eq_of_ne (hTagAt i.1 hki) (ne_of_ne_of_eq hiDiff (hTagAt (i.1 + 1) hki1).symm)
      · -- Otherwise every non-hub site `i ∈ A` preserves `fullTag`!
        -- Show this forces `∀ k ∈ IntL1, tags k = t`, contradicting `hne`!
        push Not at hBad
        exfalso; apply hne; funext ⟨k, hk⟩
        have hkInt : Sum.inl k ∈ IntSet := (Finset.mem_filter.mp hk).2
        -- Notice: if `Sum.inl l ∈ IntSet`, then BOTH sites incident to `Sum.inl l` are in `A`:
        -- namely `fig8Emb1 l ∈ A` and `fig8Emb1 (l - 1) ∈ A`!
        have hBothIn : ∀ l : Fin m, Sum.inl l ∈ IntSet →
            fig8Emb1 (n := n) l ∈ A ∧ fig8Emb1 (n := n) (l - 1) ∈ A := by
          intro l hl
          have hNotB := (Finset.mem_sdiff.mp hl).2
          rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hl).1 with ⟨e₀, he₀A, hle₀⟩
          have hAllIn : ∀ e : Fig8Site m n, Sum.inl l ∈ figure8Inc m n e → e ∈ A := by
            intro e hle; by_contra hOut
            exact hNotB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e₀, he₀A, hle₀⟩, ⟨e, hOut, hle⟩⟩)
          exact ⟨hAllIn _ ((sum_inl_mem_figure8Inc _ _).mpr ⟨l, rfl, Finset.mem_insert_self _ _⟩),
                 hAllIn _ ((sum_inl_mem_figure8Inc _ _).mpr ⟨l - 1, rfl, by simp [cycleInc]⟩)⟩
        -- Because `EveryHubInputCutsLobe1`, there is some `i₀ : Fin m` with `fig8Emb1 i₀ ∉ A`!
        have hMiss : ∃ i₀ : Fin m, fig8Emb1 (n := n) i₀ ∉ A := by
          by_cases hHub : (none : Fig8Site m n) ∈ A
          · have hNotSub := hCut A hA hHub
            rw [Finset.not_subset] at hNotSub
            rcases hNotSub with ⟨e, heL1, heNotA⟩
            rcases Finset.mem_image.mp heL1 with ⟨i₀, _, rfl⟩
            exact ⟨i₀, heNotA⟩
          · exact ⟨0, by simpa [fig8Emb1] using hHub⟩
        rcases hMiss with ⟨i₀, hi₀Out⟩
        -- Clean forward & backward inductions on `ℕ` showing `fullTag l = t`:
        have hFwd : ∀ (r : ℕ) (l : Fin m), l.val + r = i₀.val → l.val ≠ 0 → fullTag l = t := by
          intro r; induction r with
          | zero =>
            intro l hEq _
            have hlEq : l = i₀ := Fin.ext (by omega)
            have hNotInt : Sum.inl l ∉ IntSet := fun hIn => hi₀Out (hlEq ▸ (hBothIn l hIn).1)
            simp [fullTag, hNotInt]
          | succ r ih =>
            intro l hEq hl0
            by_cases hlInt : Sum.inl l ∈ IntSet
            · have hlNe0 : l ≠ 0 := fun h0 => hl0 (congrArg Fin.val h0)
              have hlInA : (some (Sum.inl ⟨l, hlNe0⟩) : Fig8Site m n) ∈ A := by
                have h := (hBothIn l hlInt).1; simpa [fig8Emb1, hlNe0] using h
              have hStep := hBad ⟨l, hlNe0⟩ hlInA
              have hNextVal : (l + 1).val = l.val + 1 := by
                have hlt : l.val + 1 < m := by have := i₀.isLt; omega
                have h1v : (1 : Fin m).val = 1 := by
                  rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
                simp only [Fin.val_add, h1v, Nat.mod_eq_of_lt hlt]
              exact hStep.trans (ih (l + 1) (by omega) (by omega))
            · simp [fullTag, hlInt]
        have hBwd : ∀ (r : ℕ) (l : Fin m), i₀.val + 1 + r = l.val → fullTag l = t := by
          intro r; induction r with
          | zero =>
            intro l hEq
            have hPrevEq : l - 1 = i₀ := by
              have hAdd : i₀ + 1 = l := by
                apply Fin.ext
                have h1v : (1 : Fin m).val = 1 := by
                  rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
                have hlt : i₀.val + 1 < m := by have := l.isLt; omega
                simp only [Fin.val_add, h1v, Nat.mod_eq_of_lt hlt]; omega
              rw [← hAdd, add_sub_cancel_right]
            have hNotInt : Sum.inl l ∉ IntSet := fun hIn => hi₀Out (hPrevEq ▸ (hBothIn l hIn).2)
            simp [fullTag, hNotInt]
          | succ r ih =>
            intro l hEq
            by_cases hlInt : Sum.inl l ∈ IntSet
            · have hPrevVal : (l - 1).val = l.val - 1 := by
                have h1v : (1 : Fin m).val = 1 := by
                  rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
                have hAdd : (⟨l.val - 1, by have := l.isLt; omega⟩ : Fin m) + 1 = l := by
                  apply Fin.ext; simp only [Fin.val_add, h1v]
                  rw [Nat.mod_eq_of_lt (by have := l.isLt; omega)]; omega
                have hEqP : l - 1 = ⟨l.val - 1, by have := l.isLt; omega⟩ := by
                  conv_lhs => rw [← hAdd]
                  exact add_sub_cancel_right _ _
                rw [hEqP]
              have hpNe0 : l - 1 ≠ 0 := fun h0 => by
                have := congrArg Fin.val h0; rw [hPrevVal, Fin.val_zero] at this; omega
              have hpInA : (some (Sum.inl ⟨l - 1, hpNe0⟩) : Fig8Site m n) ∈ A := by
                have h := (hBothIn l hlInt).2; simpa [fig8Emb1, hpNe0] using h
              have hStep := hBad ⟨l - 1, hpNe0⟩ hpInA
              rw [sub_add_cancel] at hStep
              exact hStep.symm.trans (ih (l - 1) (by omega))
            · simp [fullTag, hlInt]
        have hFullK : fullTag k = t := by
          by_cases hk0 : k.val = 0
          · have hkEq0 : k = 0 := Fin.ext hk0
            subst hkEq0
            have hPrevVal : ((0 : Fin m) - 1).val = m - 1 := by
              have h1v : (1 : Fin m).val = 1 := by
                rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
              have hAdd : (⟨m - 1, by omega⟩ : Fin m) + 1 = 0 := by
                apply Fin.ext; simp only [Fin.val_add, h1v, Fin.val_zero]
                rw [show m - 1 + 1 = m by omega, Nat.mod_self]
              have hEqP : (0 : Fin m) - 1 = ⟨m - 1, by omega⟩ := by
                rw [← hAdd, add_sub_cancel_right]
              rw [hEqP]
            have hpNe0 : (0 : Fin m) - 1 ≠ 0 := fun h0 => by
              have := congrArg Fin.val h0; rw [hPrevVal, Fin.val_zero] at this; omega
            have hpInA : (some (Sum.inl ⟨(0 : Fin m) - 1, hpNe0⟩) : Fig8Site m n) ∈ A := by
              rw [← show fig8Emb1 (n := n) ((0 : Fin m) - 1) = some (Sum.inl ⟨(0 : Fin m) - 1, hpNe0⟩) by
                simp only [fig8Emb1, hpNe0, ↓reduceDIte]]
              exact (hBothIn 0 hkInt).2
            have hStep := hBad ⟨(0 : Fin m) - 1, hpNe0⟩ hpInA
            rw [sub_add_cancel] at hStep
            have hi₀NePrev : i₀ ≠ (0 : Fin m) - 1 := fun h => hi₀Out (h ▸ (hBothIn 0 hkInt).2)
            have hi₀Lt : i₀.val < m - 1 := by
              have hlt := i₀.isLt
              by_contra hge; apply hi₀NePrev; apply Fin.ext; rw [hPrevVal]; omega
            exact hStep.symm.trans (hBwd ((m - 1) - (i₀.val + 1)) ((0 : Fin m) - 1) (by rw [hPrevVal]; omega))
          · by_cases hle : k.val ≤ i₀.val
            · exact hFwd (i₀.val - k.val) k (by omega) hk0
            · exact hBwd (k.val - (i₀.val + 1)) k (by omega)
        simpa [fullTag, hkInt] using hFullK
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Combine Parts 1 and 2: some `t : Tag` must separate!
  by_contra hall
  push Not at hall
  apply hSep; funext xEmp
  have hxEmp : xEmp = emptyLegAssign := funext fun l => nomatch l.2
  rw [hxEmp, hFullSum T₀ hTag0, hFullSum T₁ hTag1]
  apply Finset.sum_congr rfl; intro t _
  have hPremT : ∀ A ∈ P,
      evalSubTNK (figure8Inc m n) (sliceLobe1 t T₀) A (boundaryLegs (figure8Inc m n) A) =
      evalSubTNK (figure8Inc m n) (sliceLobe1 t T₁) A (boundaryLegs (figure8Inc m n) A) := by
    intro A hA; funext x
    rw [hPremSlice T₀ hTag0 A hA t x, hPremSlice T₁ hTag1 A hA t x, hPrem A hA]
  exact congrFun (hall t hPremT) emptyLegAssign

/-- Corollary (`figure8_openLobe_dim1Blocks_cutoff_two`):
When every block on the tagged lobe-1 path has dimension `1` (`Block _ = PUnit`), any separating
twin with `EveryHubInputCutsLobe1` compresses to `TwinLE K (figure8Inc m n) P 2` (for `m ≥ 3`,
`n ∈ {3, 4}`, and any field `K` with `HasCubeRoots23 K`, in particular `ℝ` and `ℂ`)! -/
theorem figure8_openLobe_dim1Blocks_cutoff_two (K : Type) [Field K] [HasCubeRoots23 K]
    {m n : ℕ} [NeZero m] [NeZero n] (hm3 : 3 ≤ m) (hn3 : 3 ≤ n) (hn4 : n ≤ 4)
    {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    {Dom2 : Fin n → Type} [∀ l, Fintype (Dom2 l)] [∀ l, DecidableEq (Dom2 l)]
    (P : Finset (Finset (Fig8Site m n)))
    (hConn : ∀ A ∈ P, IsFactorConn (figure8Inc m n) A)
    (hCut : EveryHubInputCutsLobe1 m n P)
    (T₀ T₁ : ∀ e : Fig8Site m n, HNTensorK K (TaggedLobe1Dom Tag (fun _ => PUnit) Dom2) (figure8Inc m n e))
    (hTag0 : HasTaggedLobe1 T₀) (hTag1 : HasTaggedLobe1 T₁)
    (hPrem : ∀ A ∈ P, evalSubTNK (figure8Inc m n) T₀ A (boundaryLegs (figure8Inc m n) A) =
      evalSubTNK (figure8Inc m n) T₁ A (boundaryLegs (figure8Inc m n) A))
    (hSep : evalFullTNK (figure8Inc m n) T₀ ∅ ≠ evalFullTNK (figure8Inc m n) T₁ ∅) :
    TwinLE K (figure8Inc m n) P 2 := by
  rcases figure8_openLobe_tagSlice (by omega : 2 ≤ m) hCut T₀ T₁ hTag0 hTag1 hPrem hSep with
    ⟨t, hPremT, hSepT⟩
  apply figure8_scalarLobe1_cutoff_two K hm3 hn3 hn4 P hConn
  refine ⟨SlicedLobe1Dom (fun _ => PUnit) Dom2,
    inferInstance,
    inferInstance,
    fun _ => by dsimp only [SlicedLobe1Dom]; exact Fintype.card_unique, sliceLobe1 t T₀, sliceLobe1 t T₁, hPremT, hSepT⟩

/-! #### Sharp Non-Rectangular `C₃ ∨ C₄` Witness (`15b-figure-eight.md`, `verify_wedge.py`) -/

private def w8h : Fig8Site 3 4 := none
private def w8x : Fig8Site 3 4 := some (Sum.inl ⟨1, by decide⟩)
private def w8y : Fig8Site 3 4 := some (Sum.inl ⟨2, by decide⟩)
private def w8a : Fig8Site 3 4 := some (Sum.inr ⟨1, by decide⟩)
private def w8b : Fig8Site 3 4 := some (Sum.inr ⟨2, by decide⟩)
private def w8c : Fig8Site 3 4 := some (Sum.inr ⟨3, by decide⟩)

/-- The 6 connected non-rectangular exact-boundary scopes `{habx, habc, hbc, hac, bc, hacy}`
on `C₃ ∨ C₄` (`figure8Inc 3 4`). -/
def c3c4NonrectPrem : Finset (Finset (Fig8Site 3 4)) :=
  {{w8h, w8a, w8b, w8x}, {w8h, w8a, w8b, w8c}, {w8h, w8b, w8c},
   {w8h, w8a, w8c}, {w8b, w8c}, {w8h, w8a, w8c, w8y}}

/-- `c3c4NonrectPrem` is genuinely non-rectangular (`{h, a, b, x}` closes neither lobe). -/
theorem c3c4Nonrect_not_closedLobe : ¬ EveryHubInputClosesLobe 3 4 c3c4NonrectPrem := by
  intro hCl
  have h := hCl {w8h, w8a, w8b, w8x} (by decide) (by decide)
  rcases h with h1 | h2
  · have : w8y ∈ ({w8h, w8a, w8b, w8x} : Finset (Fig8Site 3 4)) := h1 (by decide)
    revert this; decide
  · have : w8c ∈ ({w8h, w8a, w8b, w8x} : Finset (Fig8Site 3 4)) := h2 (by decide)
    revert this; decide

/-- `1_univ` belongs to the integer row lattice of `c3c4NonrectPrem`:
`habx + hacy - habc + bc = (1, 1, 1, 1, 1, 1)`. -/
theorem c3c4Nonrect_insideLattice : InIntRowLattice c3c4NonrectPrem := by
  let c : Finset (Fig8Site 3 4) → ℤ := fun A =>
    if A = {w8h, w8a, w8b, w8x} then 1
    else if A = {w8h, w8a, w8c, w8y} then 1
    else if A = {w8h, w8a, w8b, w8c} then -1
    else if A = {w8b, w8c} then 1
    else 0
  refine ⟨c, fun e => ?_⟩
  rcases e with _ | (⟨i, hi⟩ | ⟨j, hj⟩)
  · decide
  · fin_cases i
    · exact absurd rfl hi
    · change (∑ A ∈ c3c4NonrectPrem, if w8x ∈ A then c A else 0) = 1; decide
    · change (∑ A ∈ c3c4NonrectPrem, if w8y ∈ A then c A else 0) = 1; decide
  · fin_cases j
    · exact absurd rfl hj
    · change (∑ A ∈ c3c4NonrectPrem, if w8a ∈ A then c A else 0) = 1; decide
    · change (∑ A ∈ c3c4NonrectPrem, if w8b ∈ A then c A else 0) = 1; decide
    · change (∑ A ∈ c3c4NonrectPrem, if w8c ∈ A then c A else 0) = 1; decide

/-- Over **EVERY** field `K` (in particular `ℝ` and `ℂ`), `c3c4NonrectPrem` has NO
dimension-1 separating twin! -/
theorem c3c4Nonrect_not_twinLE_one (K : Type) [Field K] :
    ¬ TwinLE K (figure8Inc 3 4) c3c4NonrectPrem 1 :=
  not_twinLE_one_of_intRowLattice (figure8Inc_active 3 4) c3c4Nonrect_insideLattice

set_option maxHeartbeats 400000 in
/-- **HEADLINE THEOREM 4E (`c3c4Nonrect_twin_two`):**
Explicit `d = 2` separating twin on `c3c4NonrectPrem` (`C₃ ∨ C₄`) over ANY field `K` with
`2 ≠ 0` and `3 ≠ 0` (in particular `ℚ`, `ℝ`, `ℂ`), with all 21 boundary cells matching and exact
full targets `4 ≠ 16`! -/
theorem c3c4Nonrect_twin_two (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    TwinLE K (figure8Inc 3 4) c3c4NonrectPrem 2 := by
  have hDim : ∀ l : Fig8Leg 3 4, Fintype.card (Fig8Lobe2Dom 3 4 2 l) ≤ 2 := by
    intro l; rcases l with i | j
    · change Fintype.card PUnit ≤ 2; simp
    · change Fintype.card (Fin 2) ≤ 2; simp
  let diag2 (d0 d1 : K) : Matrix (Fin 2) (Fin 2) K := !![d0, 0; 0, d1]
  let S₀ : Fin 4 → Matrix (Fin 2) (Fin 2) K
    | 0 => diag2 3 1
    | 1 => diag2 2 (-2)
    | 2 => diag2 2 (-2)
    | 3 => diag2 (1 / 2) (-1 / 2)
  let S₁ : Fin 4 → Matrix (Fin 2) (Fin 2) K
    | 0 => diag2 3 1
    | 1 => 1
    | 2 => 1
    | 3 => 1
  let C₀ := mkCycleMatTN S₀
  let C₁ := mkCycleMatTN S₁
  let s0 : {i : Fin 3 // i ≠ 0} → K := fun _ => 1
  let s1 : {i : Fin 3 // i ≠ 0} → K := fun i => if i.1 = 1 then 4 else 1
  let T₀ := liftLobe2ToFig8 (m := 3) C₀ s0
  let T₁ := liftLobe2ToFig8 (m := 3) C₁ s1
  have hSub1 : ∀ l : Fin 3, Subsingleton (Fig8Lobe2Dom 3 4 2 (Sum.inl l)) := fun _ => inferInstance
  -- Check the 4 open-arc matrix identities and full trace `4 = 4`!
  have hfn0 : finNat 4 0 = (0 : Fin 4) := rfl
  have hfn1 : finNat 4 1 = (1 : Fin 4) := rfl
  have hfn2 : finNat 4 2 = (2 : Fin 4) := rfl
  have hfn3 : finNat 4 3 = (3 : Fin 4) := rfl
  have h21 : (2 : Fin 4) + (1 : Fin 4) = 3 := rfl
  have h22 : (2 : Fin 4) + (2 : Fin 4) = 0 := rfl
  have h31 : (3 : Fin 4) + (1 : Fin 4) = 0 := rfl
  have h32 : (3 : Fin 4) + (2 : Fin 4) = 1 := rfl
  have hArcHab : arcMatProd S₀ 0 3 = (4 : K) • arcMatProd S₁ 0 3 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [arcMatProd, hfn0, hfn1, hfn2, S₀, S₁, diag2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hArcHbc : arcMatProd S₀ 2 3 = arcMatProd S₁ 2 3 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [arcMatProd, hfn0, hfn1, hfn2, h21, h22, S₀, S₁, diag2, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [h2]
  have hArcHac : arcMatProd S₀ 3 3 = arcMatProd S₁ 3 3 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [arcMatProd, hfn0, hfn1, hfn2, h31, h32, S₀, S₁, diag2, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [h2]
  have hArcBc : arcMatProd S₀ 2 2 = arcMatProd S₁ 2 2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [arcMatProd, hfn0, hfn1, h21, S₀, S₁, diag2, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [h2]
  have hTr0 : evalFullTNK (cycleInc 4) C₀ ∅ emptyLegAssign = (4 : K) := by
    rw [evalFullTNK_mkCycleMatTN (by omega : 2 ≤ 4) S₀]
    simp [arcMatProd, hfn0, hfn1, hfn2, hfn3, S₀, diag2, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_two]
    field_simp [h2]; ring
  have hTr1 : evalFullTNK (cycleInc 4) C₁ ∅ emptyLegAssign = (4 : K) := by
    rw [evalFullTNK_mkCycleMatTN (by omega : 2 ≤ 4) S₁]
    simp [arcMatProd, hfn0, hfn1, hfn2, hfn3, S₁, diag2, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_two]
    ring
  refine ⟨Fig8Lobe2Dom 3 4 2, inferInstance, inferInstance, hDim, T₀, T₁, ?_, ?_⟩
  · intro A hA; funext x
    rw [evalSubTNK_fig8_scalarLobe1 hSub1 (fun _ => PUnit.unit) T₀ A x,
        evalSubTNK_fig8_scalarLobe1 hSub1 (fun _ => PUnit.unit) T₁ A x,
        projFig8ToLobe2_liftLobe2ToFig8, projFig8ToLobe2_liftLobe2ToFig8]
    have hArcEval : ∀ (S : Fin 4 → Matrix (Fin 2) (Fin 2) K) (a : OpenArc 4)
        (hFac : fig8Pull2 A = a.arcFactors)
        (hBdry : boundaryLegs (cycleInc 4) (fig8Pull2 A) = a.arcBoundary)
        (y : LegAssign (fun _ => Fin 2) (boundaryLegs (cycleInc 4) (fig8Pull2 A))),
        evalSubTNK (cycleInc 4) (mkCycleMatTN S) (fig8Pull2 A)
            (boundaryLegs (cycleInc 4) (fig8Pull2 A)) y =
          (arcMatProd S a.start a.len)
            (y ⟨a.arcEnd, hBdry.symm ▸ by simp [OpenArc.arcBoundary]⟩)
            (y ⟨a.start, hBdry.symm ▸ by simp [OpenArc.arcBoundary]⟩) := by
      intro S a hFac hBdry y
      rw [evalSubTNK_congr_set (cycleInc 4) (mkCycleMatTN S) hFac hBdry]
      have hSub : evalSubTNK (cycleInc 4) (mkCycleMatTN S) a.arcFactors a.arcBoundary
          (castLeg hBdry y) =
          cycleArcMapK (by omega : 2 ≤ 4) (mkCycleMatTN S) a.start a.len
            (Pi.single (y ⟨a.start, hBdry.symm ▸ by simp [OpenArc.arcBoundary]⟩) 1)
            (y ⟨a.arcEnd, hBdry.symm ▸ by simp [OpenArc.arcBoundary]⟩) := by
        rw [evalSubTNK_openArc_eq_arcMapK (by omega : 2 ≤ 4) (mkCycleMatTN S) a]
        congr 1; funext ⟨l, hl⟩
        by_cases hs : l = a.start
        · subst hs; simp [castLeg]
        · have he : l = a.arcEnd := (by simpa [OpenArc.arcBoundary] using hl : l = a.start ∨ l = a.arcEnd).resolve_left hs
          subst he; simp [castLeg, hs]
      rw [hSub, cycleArcMapK_mkCycleMatTN (by omega : 2 ≤ 4) S]
      simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hArcEq : ∀ (a : OpenArc 4)
        (hFac : fig8Pull2 A = a.arcFactors)
        (hBdry : boundaryLegs (cycleInc 4) (fig8Pull2 A) = a.arcBoundary)
        (c : K) (hMat : arcMatProd S₀ a.start a.len = c • arcMatProd S₁ a.start a.len)
        (y : LegAssign (fun _ => Fin 2) (boundaryLegs (cycleInc 4) (fig8Pull2 A))),
        evalSubTNK (cycleInc 4) C₀ (fig8Pull2 A) (boundaryLegs (cycleInc 4) (fig8Pull2 A)) y =
          c * evalSubTNK (cycleInc 4) C₁ (fig8Pull2 A) (boundaryLegs (cycleInc 4) (fig8Pull2 A)) y := by
      intro a hFac hBdry c hMat y
      rw [hArcEval S₀ a hFac hBdry y, hArcEval S₁ a hFac hBdry y, hMat, Matrix.smul_apply, smul_eq_mul]
    have hArcEq1 : ∀ (a : OpenArc 4)
        (hFac : fig8Pull2 A = a.arcFactors)
        (hBdry : boundaryLegs (cycleInc 4) (fig8Pull2 A) = a.arcBoundary)
        (hMat : arcMatProd S₀ a.start a.len = arcMatProd S₁ a.start a.len)
        (y : LegAssign (fun _ => Fin 2) (boundaryLegs (cycleInc 4) (fig8Pull2 A))),
        evalSubTNK (cycleInc 4) C₀ (fig8Pull2 A) (boundaryLegs (cycleInc 4) (fig8Pull2 A)) y =
          evalSubTNK (cycleInc 4) C₁ (fig8Pull2 A) (boundaryLegs (cycleInc 4) (fig8Pull2 A)) y := by
      intro a hFac hBdry hMat y
      rw [hArcEval S₀ a hFac hBdry y, hArcEval S₁ a hFac hBdry y, hMat]
    have hLobe0 : lobe1ScalarProd (Dom := Fig8Lobe2Dom 3 4 2) (fun _ => PUnit.unit) T₀ A = 1 := by
      unfold lobe1ScalarProd; apply Finset.prod_eq_one; intro i _; rfl
    rw [hLobe0, one_mul]
    simp only [c3c4NonrectPrem, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl
    · -- `habx`: open arc `0 → 3` (len 3), `lobe1ScalarProd T₁ = 4`!
      have hL1 : lobe1ScalarProd (Dom := Fig8Lobe2Dom 3 4 2) (fun _ => PUnit.unit) T₁ {w8h, w8a, w8b, w8x} = 4 := by
        unfold lobe1ScalarProd
        have hF : Finset.univ.filter (fun i : {i : Fin 3 // i ≠ 0} =>
            (some (Sum.inl i) : Fig8Site 3 4) ∈ ({w8h, w8a, w8b, w8x} : Finset (Fig8Site 3 4))) =
            {⟨1, by decide⟩} := by decide
        rw [hF, Finset.prod_singleton]; rfl
      have hFac : fig8Pull2 ({w8h, w8a, w8b, w8x} : Finset (Fig8Site 3 4)) =
          (OpenArc.mk (0 : Fin 4) 3 (by decide) (by decide)).arcFactors := by decide
      rw [hL1]; exact hArcEq ⟨0, 3, by decide, by decide⟩ hFac (by rw [hFac]; decide) 4 hArcHab _
    · -- `habc`: full `C₄` trace (`4 = 4`), `lobe1ScalarProd T₁ = 1`!
      have hL1 : lobe1ScalarProd (Dom := Fig8Lobe2Dom 3 4 2) (fun _ => PUnit.unit) T₁ {w8h, w8a, w8b, w8c} = 1 := by
        unfold lobe1ScalarProd
        have hF : Finset.univ.filter (fun i : {i : Fin 3 // i ≠ 0} =>
            (some (Sum.inl i) : Fig8Site 3 4) ∈ ({w8h, w8a, w8b, w8c} : Finset (Fig8Site 3 4))) = ∅ := by decide
        rw [hF, Finset.prod_empty]
      have hPullHabc : fig8Pull2 ({w8h, w8a, w8b, w8c} : Finset (Fig8Site 3 4)) = Finset.univ := by decide
      have hBdryHabc : boundaryLegs (cycleInc 4) (fig8Pull2 ({w8h, w8a, w8b, w8c} : Finset (Fig8Site 3 4))) = ∅ := by
        rw [hPullHabc, boundaryLegs_univ]
      rw [hL1, one_mul,
          evalSubTNK_congr_set (cycleInc 4) C₀ hPullHabc hBdryHabc,
          evalSubTNK_congr_set (cycleInc 4) C₁ hPullHabc hBdryHabc,
          evalSubTNK_univ_empty_eq_full (cycleInc 4) C₀,
          evalSubTNK_univ_empty_eq_full (cycleInc 4) C₁]
      exact hTr0.trans hTr1.symm
    · -- `hbc`: open arc `2 → 1` (len 3), `lobe1ScalarProd T₁ = 1`!
      have hL1 : lobe1ScalarProd (Dom := Fig8Lobe2Dom 3 4 2) (fun _ => PUnit.unit) T₁ {w8h, w8b, w8c} = 1 := by
        unfold lobe1ScalarProd
        have hF : Finset.univ.filter (fun i : {i : Fin 3 // i ≠ 0} =>
            (some (Sum.inl i) : Fig8Site 3 4) ∈ ({w8h, w8b, w8c} : Finset (Fig8Site 3 4))) = ∅ := by decide
        rw [hF, Finset.prod_empty]
      have hFac : fig8Pull2 ({w8h, w8b, w8c} : Finset (Fig8Site 3 4)) =
          (OpenArc.mk (2 : Fin 4) 3 (by decide) (by decide)).arcFactors := by decide
      rw [hL1, one_mul]; exact hArcEq1 ⟨2, 3, by decide, by decide⟩ hFac (by rw [hFac]; decide) hArcHbc _
    · -- `hac`: open arc `3 → 2` (len 3), `lobe1ScalarProd T₁ = 1`!
      have hL1 : lobe1ScalarProd (Dom := Fig8Lobe2Dom 3 4 2) (fun _ => PUnit.unit) T₁ {w8h, w8a, w8c} = 1 := by
        unfold lobe1ScalarProd
        have hF : Finset.univ.filter (fun i : {i : Fin 3 // i ≠ 0} =>
            (some (Sum.inl i) : Fig8Site 3 4) ∈ ({w8h, w8a, w8c} : Finset (Fig8Site 3 4))) = ∅ := by decide
        rw [hF, Finset.prod_empty]
      have hFac : fig8Pull2 ({w8h, w8a, w8c} : Finset (Fig8Site 3 4)) =
          (OpenArc.mk (3 : Fin 4) 3 (by decide) (by decide)).arcFactors := by decide
      rw [hL1, one_mul]; exact hArcEq1 ⟨3, 3, by decide, by decide⟩ hFac (by rw [hFac]; decide) hArcHac _
    · -- `bc`: open arc `2 → 0` (len 2), `lobe1ScalarProd T₁ = 1`!
      have hL1 : lobe1ScalarProd (Dom := Fig8Lobe2Dom 3 4 2) (fun _ => PUnit.unit) T₁ {w8b, w8c} = 1 := by
        unfold lobe1ScalarProd
        have hF : Finset.univ.filter (fun i : {i : Fin 3 // i ≠ 0} =>
            (some (Sum.inl i) : Fig8Site 3 4) ∈ ({w8b, w8c} : Finset (Fig8Site 3 4))) = ∅ := by decide
        rw [hF, Finset.prod_empty]
      have hFac : fig8Pull2 ({w8b, w8c} : Finset (Fig8Site 3 4)) =
          (OpenArc.mk (2 : Fin 4) 2 (by decide) (by decide)).arcFactors := by decide
      rw [hL1, one_mul]; exact hArcEq1 ⟨2, 2, by decide, by decide⟩ hFac (by rw [hFac]; decide) hArcBc _
    · -- `hacy`: open arc `3 → 2` (len 3), `lobe1ScalarProd T₁ = 1` (since `y = 1` in both worlds)!
      have hL1 : lobe1ScalarProd (Dom := Fig8Lobe2Dom 3 4 2) (fun _ => PUnit.unit) T₁ {w8h, w8a, w8c, w8y} = 1 := by
        unfold lobe1ScalarProd
        have hF : Finset.univ.filter (fun i : {i : Fin 3 // i ≠ 0} =>
            (some (Sum.inl i) : Fig8Site 3 4) ∈ ({w8h, w8a, w8c, w8y} : Finset (Fig8Site 3 4))) =
            {⟨2, by decide⟩} := by decide
        rw [hF, Finset.prod_singleton]; rfl
      have hFac : fig8Pull2 ({w8h, w8a, w8c, w8y} : Finset (Fig8Site 3 4)) =
          (OpenArc.mk (3 : Fin 4) 3 (by decide) (by decide)).arcFactors := by decide
      rw [hL1, one_mul]; exact hArcEq1 ⟨3, 3, by decide, by decide⟩ hFac (by rw [hFac]; decide) hArcHac _
  · -- Full targets: `4 ≠ 16`!
    intro hEq
    have hVal := congrFun hEq emptyLegAssign
    have hLiftFull : ∀ (C : ∀ j : Fin 4, HNTensorK K (fun _ => Fin 2) (cycleInc 4 j))
        (s : {i : Fin 3 // i ≠ 0} → K),
        evalFullTNK (figure8Inc 3 4) (liftLobe2ToFig8 (m := 3) C s) ∅ emptyLegAssign =
          lobe1ScalarProd (Dom := Fig8Lobe2Dom 3 4 2) (fun _ => PUnit.unit) (liftLobe2ToFig8 (m := 3) C s) Finset.univ *
          evalFullTNK (cycleInc 4) C ∅ emptyLegAssign := by
      intro C s
      have hE := evalSubTNK_fig8_scalarLobe1 hSub1 (fun _ => PUnit.unit) (liftLobe2ToFig8 (m := 3) C s) Finset.univ
        (fun l => False.elim (Finset.notMem_empty l.1 (boundaryLegs_univ (figure8Inc 3 4) ▸ l.2)))
      have hPullU : fig8Pull2 (m := 3) (n := 4) Finset.univ = Finset.univ := by ext j; simp [fig8Pull2]
      have hL : evalFullTNK (figure8Inc 3 4) (liftLobe2ToFig8 (m := 3) C s) ∅ emptyLegAssign =
          evalSubTNK (figure8Inc 3 4) (liftLobe2ToFig8 (m := 3) C s) Finset.univ (boundaryLegs (figure8Inc 3 4) Finset.univ)
            (fun l => False.elim (Finset.notMem_empty l.1 (boundaryLegs_univ (figure8Inc 3 4) ▸ l.2))) := by
        unfold evalFullTNK
        exact evalSubTNK_congr_set (figure8Inc 3 4) _ rfl (boundaryLegs_univ _).symm _
      rw [hL, hE, projFig8ToLobe2_liftLobe2ToFig8]
      apply congrArg (lobe1ScalarProd (Dom := Fig8Lobe2Dom 3 4 2) (fun _ => PUnit.unit) (liftLobe2ToFig8 (m := 3) C s) Finset.univ * ·)
      unfold evalFullTNK
      exact (evalSubTNK_congr_set (cycleInc 4) C hPullU (by rw [hPullU, boundaryLegs_univ]) _).trans
        (congrArg (evalSubTNK (cycleInc 4) C Finset.univ ∅) (funext fun l => nomatch l.2))
    have hP0 : lobe1ScalarProd (Dom := Fig8Lobe2Dom 3 4 2) (fun _ => PUnit.unit) T₀ Finset.univ = 1 := by
      unfold lobe1ScalarProd; apply Finset.prod_eq_one; intro i _; rfl
    have hP1 : lobe1ScalarProd (Dom := Fig8Lobe2Dom 3 4 2) (fun _ => PUnit.unit) T₁ Finset.univ = 4 := by
      unfold lobe1ScalarProd
      have hF : Finset.univ.filter (fun i : {i : Fin 3 // i ≠ 0} =>
          (some (Sum.inl i) : Fig8Site 3 4) ∈ (Finset.univ : Finset (Fig8Site 3 4))) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
      rw [hF, Finset.prod_pair (by decide)]
      change (4 : K) * 1 = 4; ring
    rw [hLiftFull C₀ s0, hLiftFull C₁ s1, hP0, hP1, hTr0, hTr1] at hVal
    have h12 : (12 : K) = 0 := by linear_combination -hVal
    have hMul : (2 : K) * (2 : K) * (3 : K) = 0 := by linear_combination h12
    exact mul_ne_zero (mul_ne_zero h2 h2) h3 hMul

end Part4dNonRectangularFigureEight

end TCSharpDimJumpAndFieldSqrtNegOne
end Causality
