import Causality.TCGoal2AClosureAndSingletonSep
import Causality.TCRealificationAndAffRel
import Causality.TCPartialDepolAndDoubleTriangle

/-!
# Module #126: Double-Triangle Sharp `d = 2` Closure, Common-Mask Walsh Obstruction,
# Fully-Reported DAG Gap B Closure, and Regular-at-Zero Decoder No-Go

This module formalizes all four Round 10 breakthroughs across Goals 2A and 2B with zero
`sorry`, zero custom axioms, and zero `Analysis` imports:

1. **Part 1 (`section DoubleTriangleSquareZero`) — Sharp Double-Triangle Closure (`d = 2`):**
   - `matrix_trace_eq_zero_of_sq_eq_zero`: over ANY field `K` (arbitrary characteristic),
     `N * N = 0 → N.trace = 0`.
   - `dt_orbit2_entails_allDimK`, `dt_orbit2_hyperTNEntails`, `dt_orbit1_entails_allDimK`,
     `dt_orbit1_hyperTNEntails`: 6-line square-zero nilpotency proof closing the final two
     6-premise double-triangle orbits `(3,6,13,23,27,29)` and `(3,6,13,23,24,29)` over EVERY
     field `K` and ALL finite dimensions (unobserved hub, cross-lobe premises, zero feedback
     cuts), completing the sharp all-family double-triangle cutoff `d = 2` (paired with
     Module #123's dim-2 witness `(3,6,7,29)` and the closed exact census).

2. **Part 2 (`section WalshCommonMaskObstruction`) — Common-Mask Walsh Fourier-Projection Obstruction:**
   - `walsh_characters_distinct`, `commonMask_fourier_reconstruction`,
     `commonMask_obs_eq_implies_interventional_eq`: in ANY common-mask Walsh lift (including
     `#76`'s `universalEdgeBitLiftSpec`), observed Walsh characters are pairwise orthogonal, so
     observational agreement reconstructs EVERY interventional query via Fourier projection.
   - `walshObsGraph`, `walshObs_not_PGIdentifiableOn`, `walshObs_not_PGIdentifiable`,
     `walshObs_commonMask_forces_target_eq`: concrete 4-node proper partial-premise witness
     (`B → A, Y → A, A → L; B ↔ Y ↔ A`, premises `{P(B,Y,A), P(A | do(B))}`, target
     `P(A | do(Y))`) with strictly positive binary SEM twins (`3/8 ≠ 5/8`) where every
     common-mask Walsh lift forces lifted target equality from `P(B,Y,A)` alone.
   - `pruneQualGraph`, `pruneQual_not_carrierValid`: 3-node Markovian pruning qualification
     (`H → Y, H → A, Y → A` is already ancestral-pruned for `A | do(Y)` yet fails `CarrierValid`).

3. **Part 3 (`section DAGFullyReportedGapB`) — Goal 2A Gap B Closure for Fully-Reported DAG Targets:**
   - `DAGFullyReportedCovered`, `dag_fullyReported_PGIdentifiableOn_iff` (fixed domain `|D_v| ≥ 2`),
     `dag_fullyReported_allDomain_equiv`: complete 5-way equivalence
     `TCIdentifies ↔ GeneralTNGenInvIdentifies ↔ CrossScopeIdentifiable ↔ PGIdentifiable ↔ DAGFullyReportedCovered`
     for every Markovian DAG `G`, disjoint premise family `𝒟`, and fully-reported target
     `X_T = univ \ Y_T`.

4. **Part 4 (`section RegularAtZeroDecoderNoGo`) — Regular-at-Zero Polynomial Involution-Decoder No-Go:**
   - `hyperTN_scale_preserves_twin`: uniform scaling `c • T` (`c ≠ 0`) preserves every
     `HyperTNEntails` separating twin arbitrarily close to `0`.
   - `real_idempotent_trace_eq_finrank`, `real_idempotent_eq_zero_iff_trace_eq_zero`,
     `poly_involution_trace_const`, `poly_involution_ne_one_at_zero_iff`: purely algebraic
     (zero `Analysis` imports) proof that any polynomial matrix involution `J(c)² = I`
     (`∀ c ≠ 0`) has constant idempotent trace across all `c ∈ ℝ` and satisfies
     `J(0) ≠ I ↔ J(1) ≠ I`.
-/

namespace Causality.TCDoubleTriangleCutoffAndWalshObstruction

section DoubleTriangleSquareZero

open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCPartialDepolAndDoubleTriangle
open scoped BigOperators

/-! ### 1. Square-Zero Matrix Trace Vanishing Over Arbitrary Fields -/

/-- **Square-Zero Trace Vanishing (`matrix_trace_eq_zero_of_sq_eq_zero`):**
Over **ANY** field `K` (arbitrary characteristic!) and any finite index type `m`
(in particular `Fin n`), if `N : Matrix m m K` satisfies `N * N = 0`, then `N.trace = 0`. -/
theorem matrix_trace_eq_zero_of_sq_eq_zero {K : Type*} [Field K]
    {m : Type*} [Fintype m] [DecidableEq m]
    (N : Matrix m m K) (hN : N * N = 0) :
    N.trace = 0 :=
  isNilpotent_iff_eq_zero.mp
    (Matrix.isNilpotent_trace_of_isNilpotent ⟨2, by rw [sq]; exact hN⟩)

/-! ### 2. Double-Triangle Orbit 2 & Orbit 1 Definitions and Structural Properties -/

/-- Double-triangle Orbit 2 premise family: the 6 exact-boundary premises with bitmasks
`{3, 6, 13, 23, 27, 29}` = `{{h,x}, {x,y}, {h,y,u}, {h,x,y,v}, {h,x,u,v}, {h,y,u,v}}`
on `dtInc` (`0=h, 1=x, 2=y, 3=u, 4=v`; edges `0=hx, 1=hy, 2=xy, 3=hu, 4=hv, 5=uv`). -/
def dtOrbit2 : Finset (Finset (Fin 5) × Finset (Fin 6)) :=
  {dtPrem {0, 1}, dtPrem {1, 2}, dtPrem {0, 2, 3},
   dtPrem {0, 1, 2, 4}, dtPrem {0, 1, 3, 4}, dtPrem {0, 2, 3, 4}}

/-- Double-triangle Orbit 1 premise family: the 6 exact-boundary premises with bitmasks
`{3, 6, 13, 23, 24, 29}` = `{{h,x}, {x,y}, {h,y,u}, {h,x,y,v}, {u,v}, {h,y,u,v}}`
on `dtInc`. -/
def dtOrbit1 : Finset (Finset (Fin 5) × Finset (Fin 6)) :=
  {dtPrem {0, 1}, dtPrem {1, 2}, dtPrem {0, 2, 3},
   dtPrem {0, 1, 2, 4}, dtPrem {3, 4}, dtPrem {0, 2, 3, 4}}

/-- **Structural Properties of Double-Triangle Orbit 2 (`dt_orbit2_properties`):**
The 6-premise family `dtOrbit2` simultaneously exhibits:
1. Unobserved hub (`{0} ∉ dtOrbit2.fst`),
2. Cross-lobe coupled premises (`{0, 2, 3, 4}` intersects both `{1, 2}` and `{3, 4}`), and
3. Zero eligible feedback cuts (every edge `l : Fin 6` is summed inside some premise). -/
theorem dt_orbit2_properties :
    (∀ p ∈ dtOrbit2, p.1 ≠ {0}) ∧
    (∃ p ∈ dtOrbit2, (∃ a ∈ p.1, a = 1 ∨ a = 2) ∧ (∃ b ∈ p.1, b = 3 ∨ b = 4)) ∧
    (∀ l : Fin 6, ∃ p ∈ dtOrbit2, l ∈ p.1.biUnion dtInc ∧ l ∉ p.2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simp only [dtOrbit2, dtPrem, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · refine ⟨dtPrem {0, 2, 3, 4}, by simp [dtOrbit2],
      ⟨2, by decide, Or.inr rfl⟩, ⟨3, by decide, Or.inl rfl⟩⟩
  · intro l
    fin_cases l
    · exact ⟨dtPrem {0, 1}, by simp [dtOrbit2], by decide, by decide⟩
    · exact ⟨dtPrem {0, 2, 3}, by simp [dtOrbit2], by decide, by decide⟩
    · exact ⟨dtPrem {1, 2}, by simp [dtOrbit2], by decide, by decide⟩
    · exact ⟨dtPrem {0, 2, 3}, by simp [dtOrbit2], by decide, by decide⟩
    · exact ⟨dtPrem {0, 1, 2, 4}, by simp [dtOrbit2], by decide, by decide⟩
    · exact ⟨dtPrem {0, 1, 3, 4}, by simp [dtOrbit2], by decide, by decide⟩

/-- **Structural Properties of Double-Triangle Orbit 1 (`dt_orbit1_properties`):**
The 6-premise family `dtOrbit1` also has an unobserved hub, cross-lobe coupled premises,
and zero eligible feedback cuts. -/
theorem dt_orbit1_properties :
    (∀ p ∈ dtOrbit1, p.1 ≠ {0}) ∧
    (∃ p ∈ dtOrbit1, (∃ a ∈ p.1, a = 1 ∨ a = 2) ∧ (∃ b ∈ p.1, b = 3 ∨ b = 4)) ∧
    (∀ l : Fin 6, ∃ p ∈ dtOrbit1, l ∈ p.1.biUnion dtInc ∧ l ∉ p.2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simp only [dtOrbit1, dtPrem, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · refine ⟨dtPrem {0, 2, 3, 4}, by simp [dtOrbit1],
      ⟨2, by decide, Or.inr rfl⟩, ⟨3, by decide, Or.inl rfl⟩⟩
  · intro l
    fin_cases l
    · exact ⟨dtPrem {0, 1}, by simp [dtOrbit1], by decide, by decide⟩
    · exact ⟨dtPrem {0, 2, 3}, by simp [dtOrbit1], by decide, by decide⟩
    · exact ⟨dtPrem {1, 2}, by simp [dtOrbit1], by decide, by decide⟩
    · exact ⟨dtPrem {0, 2, 3}, by simp [dtOrbit1], by decide, by decide⟩
    · exact ⟨dtPrem {0, 1, 2, 4}, by simp [dtOrbit1], by decide, by decide⟩
    · exact ⟨dtPrem {3, 4}, by simp [dtOrbit1], by decide, by decide⟩

/-! ### 3. Matrix Extraction & Contraction Identities on `dtInc` Over Arbitrary Fields `K` -/

private lemma prod_sub2K {α K : Type} [DecidableEq α] [CommMonoid K]
    {a b : α} (hab : a ≠ b) (f : ↥({a, b} : Finset α) → K) :
    (∏ e : ↥({a, b} : Finset α), f e) = f ⟨a, by simp⟩ * f ⟨b, by simp⟩ := by
  let e : Bool ≃ ↥({a, b} : Finset α) :=
    { toFun := fun x => if x then ⟨a, by simp⟩ else ⟨b, by simp⟩
      invFun := fun x => decide (x.1 = a)
      left_inv := fun x => by cases x <;> simp [hab.symm]
      right_inv := fun ⟨x, hx⟩ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [hab.symm] }
  rw [← Equiv.prod_comp e, Fintype.prod_bool]
  rfl

private lemma prod_sub3K {α K : Type} [DecidableEq α] [CommMonoid K]
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : ↥({a, b, c} : Finset α) → K) :
    (∏ e : ↥({a, b, c} : Finset α), f e) =
      f ⟨a, by simp⟩ * f ⟨b, by simp⟩ * f ⟨c, by simp⟩ := by
  let e : Fin 3 ≃ ↥({a, b, c} : Finset α) :=
    { toFun := fun i => match i with
        | 0 => ⟨a, by simp⟩
        | 1 => ⟨b, by simp⟩
        | 2 => ⟨c, by simp⟩
      invFun := fun x => if x.1 = a then 0 else if x.1 = b then 1 else 2
      left_inv := fun i => by fin_cases i <;> simp [hab.symm, hac.symm, hbc.symm]
      right_inv := fun ⟨x, hx⟩ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp [hab.symm, hac.symm, hbc.symm] }
  rw [← Equiv.prod_comp e, Fin.prod_univ_three]
  rfl

private lemma prod_sub4K {α K : Type} [DecidableEq α] [CommMonoid K]
    {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (f : ↥({a, b, c, d} : Finset α) → K) :
    (∏ e : ↥({a, b, c, d} : Finset α), f e) =
      f ⟨a, by simp⟩ * f ⟨b, by simp⟩ * f ⟨c, by simp⟩ * f ⟨d, by simp⟩ := by
  let e : Fin 4 ≃ ↥({a, b, c, d} : Finset α) :=
    { toFun := fun i => match i with
        | 0 => ⟨a, by simp⟩
        | 1 => ⟨b, by simp⟩
        | 2 => ⟨c, by simp⟩
        | 3 => ⟨d, by simp⟩
      invFun := fun x => if x.1 = a then 0 else if x.1 = b then 1 else if x.1 = c then 2 else 3
      left_inv := fun i => by
        fin_cases i <;> simp [hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
      right_inv := fun ⟨x, hx⟩ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;>
          simp [hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm] }
  rw [← Equiv.prod_comp e, Fin.prod_univ_four]
  rfl

private lemma prod_univ5K {K : Type} [CommMonoid K]
    (f : ↥(Finset.univ : Finset (Fin 5)) → K) :
    (∏ e : ↥(Finset.univ : Finset (Fin 5)), f e) =
      f ⟨0, Finset.mem_univ _⟩ * f ⟨1, Finset.mem_univ _⟩ * f ⟨2, Finset.mem_univ _⟩ *
      f ⟨3, Finset.mem_univ _⟩ * f ⟨4, Finset.mem_univ _⟩ := by
  have h : (∏ e : ↥(Finset.univ : Finset (Fin 5)), f e) = ∏ e : Fin 5, f ⟨e, Finset.mem_univ _⟩ :=
    Fintype.prod_equiv (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)) _ _ (fun _ => rfl)
  rw [h, Fin.prod_univ_five]

private def dtLegH {Dom : Fin 6 → Type} (a : Dom 0) (b : Dom 1) (d : Dom 3) (f : Dom 4) :
    LegAssign Dom (dtInc 0) := fun l =>
  match l with
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, h⟩ => absurd h (by decide)
  | ⟨3, _⟩ => d
  | ⟨4, _⟩ => f
  | ⟨5, h⟩ => absurd h (by decide)

private def dtLegX {Dom : Fin 6 → Type} (a : Dom 0) (c : Dom 2) :
    LegAssign Dom (dtInc 1) := fun l =>
  match l with
  | ⟨0, _⟩ => a
  | ⟨1, h⟩ => absurd h (by decide)
  | ⟨2, _⟩ => c
  | ⟨3, h⟩ => absurd h (by decide)
  | ⟨4, h⟩ => absurd h (by decide)
  | ⟨5, h⟩ => absurd h (by decide)

private def dtLegY {Dom : Fin 6 → Type} (b : Dom 1) (c : Dom 2) :
    LegAssign Dom (dtInc 2) := fun l =>
  match l with
  | ⟨0, h⟩ => absurd h (by decide)
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, h⟩ => absurd h (by decide)
  | ⟨4, h⟩ => absurd h (by decide)
  | ⟨5, h⟩ => absurd h (by decide)

private def dtLegU {Dom : Fin 6 → Type} (d : Dom 3) (g : Dom 5) :
    LegAssign Dom (dtInc 3) := fun l =>
  match l with
  | ⟨0, h⟩ => absurd h (by decide)
  | ⟨1, h⟩ => absurd h (by decide)
  | ⟨2, h⟩ => absurd h (by decide)
  | ⟨3, _⟩ => d
  | ⟨4, h⟩ => absurd h (by decide)
  | ⟨5, _⟩ => g

private def dtLegV {Dom : Fin 6 → Type} (f : Dom 4) (g : Dom 5) :
    LegAssign Dom (dtInc 4) := fun l =>
  match l with
  | ⟨0, h⟩ => absurd h (by decide)
  | ⟨1, h⟩ => absurd h (by decide)
  | ⟨2, h⟩ => absurd h (by decide)
  | ⟨3, h⟩ => absurd h (by decide)
  | ⟨4, _⟩ => f
  | ⟨5, _⟩ => g

private lemma dtLegH_eq {Dom : Fin 6 → Type} (g : LegAssign Dom (dtInc 0))
    (a : Dom 0) (b : Dom 1) (d : Dom 3) (f : Dom 4)
    (h0 : g ⟨0, by decide⟩ = a) (h1 : g ⟨1, by decide⟩ = b)
    (h3 : g ⟨3, by decide⟩ = d) (h4 : g ⟨4, by decide⟩ = f) :
    g = dtLegH a b d f := by
  funext ⟨l, hl⟩
  fin_cases l
  · exact h0
  · exact h1
  · exact absurd hl (by decide)
  · exact h3
  · exact h4
  · exact absurd hl (by decide)

private lemma dtLegX_eq {Dom : Fin 6 → Type} (g : LegAssign Dom (dtInc 1))
    (a : Dom 0) (c : Dom 2)
    (h0 : g ⟨0, by decide⟩ = a) (h2 : g ⟨2, by decide⟩ = c) :
    g = dtLegX a c := by
  funext ⟨l, hl⟩
  fin_cases l
  · exact h0
  · exact absurd hl (by decide)
  · exact h2
  · exact absurd hl (by decide)
  · exact absurd hl (by decide)
  · exact absurd hl (by decide)

private lemma dtLegY_eq {Dom : Fin 6 → Type} (g : LegAssign Dom (dtInc 2))
    (b : Dom 1) (c : Dom 2)
    (h1 : g ⟨1, by decide⟩ = b) (h2 : g ⟨2, by decide⟩ = c) :
    g = dtLegY b c := by
  funext ⟨l, hl⟩
  fin_cases l
  · exact absurd hl (by decide)
  · exact h1
  · exact h2
  · exact absurd hl (by decide)
  · exact absurd hl (by decide)
  · exact absurd hl (by decide)

private lemma dtLegU_eq {Dom : Fin 6 → Type} (g : LegAssign Dom (dtInc 3))
    (d : Dom 3) (k : Dom 5)
    (h3 : g ⟨3, by decide⟩ = d) (h5 : g ⟨5, by decide⟩ = k) :
    g = dtLegU d k := by
  funext ⟨l, hl⟩
  fin_cases l
  · exact absurd hl (by decide)
  · exact absurd hl (by decide)
  · exact absurd hl (by decide)
  · exact h3
  · exact absurd hl (by decide)
  · exact h5

private lemma dtLegV_eq {Dom : Fin 6 → Type} (g : LegAssign Dom (dtInc 4))
    (f : Dom 4) (k : Dom 5)
    (h4 : g ⟨4, by decide⟩ = f) (h5 : g ⟨5, by decide⟩ = k) :
    g = dtLegV f k := by
  funext ⟨l, hl⟩
  fin_cases l
  · exact absurd hl (by decide)
  · exact absurd hl (by decide)
  · exact absurd hl (by decide)
  · exact absurd hl (by decide)
  · exact h4
  · exact h5

/-- Matrix of factor `x` (`1`): rows `hx` (`Dom 0`), columns `xy` (`Dom 2`). -/
def dtMatX {K : Type} {Dom : Fin 6 → Type} (T : ∀ e : Fin 5, HNTensorK K Dom (dtInc e)) :
    Matrix (Dom 0) (Dom 2) K :=
  Matrix.of fun a c => T 1 (dtLegX a c)

/-- Matrix of factor `y` (`2`): rows `xy` (`Dom 2`), columns `hy` (`Dom 1`). -/
def dtMatY {K : Type} {Dom : Fin 6 → Type} (T : ∀ e : Fin 5, HNTensorK K Dom (dtInc e)) :
    Matrix (Dom 2) (Dom 1) K :=
  Matrix.of fun c b => T 2 (dtLegY b c)

/-- Matrix of factor `u` (`3`): rows `hu` (`Dom 3`), columns `uv` (`Dom 5`). -/
def dtMatU {K : Type} {Dom : Fin 6 → Type} (T : ∀ e : Fin 5, HNTensorK K Dom (dtInc e)) :
    Matrix (Dom 3) (Dom 5) K :=
  Matrix.of fun d g => T 3 (dtLegU d g)

/-- Matrix of factor `v` (`4`): rows `uv` (`Dom 5`), columns `hv` (`Dom 4`). -/
def dtMatV {K : Type} {Dom : Fin 6 → Type} (T : ∀ e : Fin 5, HNTensorK K Dom (dtInc e)) :
    Matrix (Dom 5) (Dom 4) K :=
  Matrix.of fun g f => T 4 (dtLegV f g)

/-- Hub slice matrix of factor `h` (`0`) at `(d : Dom 3, f : Dom 4)`:
rows `hy` (`Dom 1`), columns `hx` (`Dom 0`). -/
def dtHubSlice {K : Type} {Dom : Fin 6 → Type} (T : ∀ e : Fin 5, HNTensorK K Dom (dtInc e))
    (d : Dom 3) (f : Dom 4) : Matrix (Dom 1) (Dom 0) K :=
  Matrix.of fun b a => T 0 (dtLegH a b d f)

/-- Linear hub contraction `H[S] = ∑ d, ∑ f, S d f • H d f : Matrix (Dom 1) (Dom 0) K`. -/
def dtHubContr {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (dtInc e)) (S : Matrix (Dom 3) (Dom 4) K) :
    Matrix (Dom 1) (Dom 0) K :=
  ∑ d : Dom 3, ∑ f : Dom 4, S d f • dtHubSlice T d f

private lemma dtHubContr_apply {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (dtInc e)) (S : Matrix (Dom 3) (Dom 4) K)
    (b : Dom 1) (a : Dom 0) :
    dtHubContr T S b a = ∑ d : Dom 3, ∑ f : Dom 4, S d f * dtHubSlice T d f b a := by
  simp only [dtHubContr, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

private lemma dtHubContr_mul_right {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    {α : Type} (T : ∀ e : Fin 5, HNTensorK K Dom (dtInc e))
    (S : Matrix (Dom 3) (Dom 4) K) (M : Matrix (Dom 0) α K) :
    dtHubContr T S * M = ∑ d : Dom 3, ∑ f : Dom 4, S d f • (dtHubSlice T d f * M) := by
  unfold dtHubContr
  rw [Matrix.sum_mul]
  apply Finset.sum_congr rfl; intro d _
  rw [Matrix.sum_mul]
  apply Finset.sum_congr rfl; intro f _
  rw [Matrix.smul_mul]

private lemma mul_dtHubContr_left {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    {α : Type} (T : ∀ e : Fin 5, HNTensorK K Dom (dtInc e))
    (S : Matrix (Dom 3) (Dom 4) K) (M : Matrix α (Dom 1) K) :
    M * dtHubContr T S = ∑ d : Dom 3, ∑ f : Dom 4, S d f • (M * dtHubSlice T d f) := by
  unfold dtHubContr
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl; intro d _
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl; intro f _
  rw [Matrix.mul_smul]

private lemma trace_dtHubContr_mul {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (dtInc e))
    (S : Matrix (Dom 3) (Dom 4) K) (M : Matrix (Dom 0) (Dom 1) K) :
    (dtHubContr T S * M).trace =
      ∑ d : Dom 3, ∑ f : Dom 4, S d f * (dtHubSlice T d f * M).trace := by
  rw [dtHubContr_mul_right, Matrix.trace_sum]
  apply Finset.sum_congr rfl; intro d _
  rw [Matrix.trace_sum]
  apply Finset.sum_congr rfl; intro f _
  rw [Matrix.trace_smul, smul_eq_mul]

/-! #### Explicit open-leg constructors and contraction evaluations for all relevant masks -/

private def dtOpen3 {Dom : Fin 6 → Type} (b : Dom 1) (c : Dom 2) (d : Dom 3) (f : Dom 4) :
    LegAssign Dom (boundaryLegs dtInc {0, 1}) := fun l =>
  match l with
  | ⟨0, h⟩ => absurd h (by decide)
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d
  | ⟨4, _⟩ => f
  | ⟨5, h⟩ => absurd h (by decide)

private def dtOpen6 {Dom : Fin 6 → Type} (a : Dom 0) (b : Dom 1) :
    LegAssign Dom (boundaryLegs dtInc {1, 2}) := fun l =>
  match l with
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, h⟩ => absurd h (by decide)
  | ⟨3, h⟩ => absurd h (by decide)
  | ⟨4, h⟩ => absurd h (by decide)
  | ⟨5, h⟩ => absurd h (by decide)

private def dtOpen13 {Dom : Fin 6 → Type} (a : Dom 0) (c : Dom 2) (f : Dom 4) (g : Dom 5) :
    LegAssign Dom (boundaryLegs dtInc {0, 2, 3}) := fun l =>
  match l with
  | ⟨0, _⟩ => a
  | ⟨1, h⟩ => absurd h (by decide)
  | ⟨2, _⟩ => c
  | ⟨3, h⟩ => absurd h (by decide)
  | ⟨4, _⟩ => f
  | ⟨5, _⟩ => g

private def dtOpen23 {Dom : Fin 6 → Type} (d : Dom 3) (g : Dom 5) :
    LegAssign Dom (boundaryLegs dtInc {0, 1, 2, 4}) := fun l =>
  match l with
  | ⟨0, h⟩ => absurd h (by decide)
  | ⟨1, h⟩ => absurd h (by decide)
  | ⟨2, h⟩ => absurd h (by decide)
  | ⟨3, _⟩ => d
  | ⟨4, h⟩ => absurd h (by decide)
  | ⟨5, _⟩ => g

private def dtOpen24 {Dom : Fin 6 → Type} (d : Dom 3) (f : Dom 4) :
    LegAssign Dom (boundaryLegs dtInc {3, 4}) := fun l =>
  match l with
  | ⟨0, h⟩ => absurd h (by decide)
  | ⟨1, h⟩ => absurd h (by decide)
  | ⟨2, h⟩ => absurd h (by decide)
  | ⟨3, _⟩ => d
  | ⟨4, _⟩ => f
  | ⟨5, h⟩ => absurd h (by decide)

private def dtOpen27 {Dom : Fin 6 → Type} (b : Dom 1) (c : Dom 2) :
    LegAssign Dom (boundaryLegs dtInc {0, 1, 3, 4}) := fun l =>
  match l with
  | ⟨0, h⟩ => absurd h (by decide)
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, h⟩ => absurd h (by decide)
  | ⟨4, h⟩ => absurd h (by decide)
  | ⟨5, h⟩ => absurd h (by decide)

private lemma dtOpen27_eta {Dom : Fin 6 → Type}
    (x : LegAssign Dom (boundaryLegs dtInc {0, 1, 3, 4})) :
    x = dtOpen27 (x ⟨1, by decide⟩) (x ⟨2, by decide⟩) := by
  funext ⟨l, hl⟩
  fin_cases l <;> first | rfl | exact absurd hl (by decide)

private def dtOpen29 {Dom : Fin 6 → Type} (a : Dom 0) (c : Dom 2) :
    LegAssign Dom (boundaryLegs dtInc {0, 2, 3, 4}) := fun l =>
  match l with
  | ⟨0, _⟩ => a
  | ⟨1, h⟩ => absurd h (by decide)
  | ⟨2, _⟩ => c
  | ⟨3, h⟩ => absurd h (by decide)
  | ⟨4, h⟩ => absurd h (by decide)
  | ⟨5, h⟩ => absurd h (by decide)

private lemma dt_full_eq {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (dtInc e)) :
    evalFullTNK dtInc T ∅ emptyLegAssign =
      (dtHubContr T (dtMatU T * dtMatV T) * (dtMatX T * dtMatY T)).trace := by
  let W : Finset (Fin 6) := (Finset.univ : Finset (Fin 5)).biUnion dtInc \ ∅
  let eW : (Dom 0 × Dom 1 × Dom 2 × Dom 3 × Dom 4 × Dom 5) ≃ LegAssign Dom W :=
    { toFun := fun ⟨a, b, c, d, f, g⟩ l =>
        match l with
        | ⟨0, _⟩ => a
        | ⟨1, _⟩ => b
        | ⟨2, _⟩ => c
        | ⟨3, _⟩ => d
        | ⟨4, _⟩ => f
        | ⟨5, _⟩ => g
      invFun := fun w =>
        (w ⟨0, by decide⟩, w ⟨1, by decide⟩, w ⟨2, by decide⟩,
         w ⟨3, by decide⟩, w ⟨4, by decide⟩, w ⟨5, by decide⟩)
      left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> rfl }
  unfold evalFullTNK evalSubTNK
  rw [← Equiv.sum_comp eW]
  simp_rw [Fintype.sum_prod_type]
  have hLHS :
      (∑ a : Dom 0, ∑ b : Dom 1, ∑ c : Dom 2, ∑ d : Dom 3, ∑ f : Dom 4, ∑ g : Dom 5,
        ∏ e : ↥(Finset.univ : Finset (Fin 5)),
          T e.val (fun l =>
            if h : l.val ∈ (∅ : Finset (Fin 6)) then emptyLegAssign ⟨l.val, h⟩
            else eW (a, b, c, d, f, g)
              ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
      ∑ a : Dom 0, ∑ b : Dom 1, ∑ c : Dom 2, ∑ d : Dom 3, ∑ f : Dom 4, ∑ g : Dom 5,
        dtHubSlice T d f b a * dtMatX T a c * dtMatY T c b * dtMatU T d g * dtMatV T g f := by
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    apply Finset.sum_congr rfl; intro f _
    apply Finset.sum_congr rfl; intro g _
    rw [prod_univ5K]
    have h0 : (fun l : ↥(dtInc 0) =>
        if h : l.val ∈ (∅ : Finset (Fin 6)) then emptyLegAssign ⟨l.val, h⟩
        else eW (a, b, c, d, f, g)
          ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, l.2⟩, h⟩⟩) =
        dtLegH a b d f :=
      dtLegH_eq _ a b d f
        (by simp only [Finset.notMem_empty, ↓reduceDIte]; rfl)
        (by simp only [Finset.notMem_empty, ↓reduceDIte]; rfl)
        (by simp only [Finset.notMem_empty, ↓reduceDIte]; rfl)
        (by simp only [Finset.notMem_empty, ↓reduceDIte]; rfl)
    have h1 : (fun l : ↥(dtInc 1) =>
        if h : l.val ∈ (∅ : Finset (Fin 6)) then emptyLegAssign ⟨l.val, h⟩
        else eW (a, b, c, d, f, g)
          ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, l.2⟩, h⟩⟩) =
        dtLegX a c :=
      dtLegX_eq _ a c
        (by simp only [Finset.notMem_empty, ↓reduceDIte]; rfl)
        (by simp only [Finset.notMem_empty, ↓reduceDIte]; rfl)
    have h2 : (fun l : ↥(dtInc 2) =>
        if h : l.val ∈ (∅ : Finset (Fin 6)) then emptyLegAssign ⟨l.val, h⟩
        else eW (a, b, c, d, f, g)
          ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨2, Finset.mem_univ _, l.2⟩, h⟩⟩) =
        dtLegY b c :=
      dtLegY_eq _ b c
        (by simp only [Finset.notMem_empty, ↓reduceDIte]; rfl)
        (by simp only [Finset.notMem_empty, ↓reduceDIte]; rfl)
    have h3 : (fun l : ↥(dtInc 3) =>
        if h : l.val ∈ (∅ : Finset (Fin 6)) then emptyLegAssign ⟨l.val, h⟩
        else eW (a, b, c, d, f, g)
          ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨3, Finset.mem_univ _, l.2⟩, h⟩⟩) =
        dtLegU d g :=
      dtLegU_eq _ d g
        (by simp only [Finset.notMem_empty, ↓reduceDIte]; rfl)
        (by simp only [Finset.notMem_empty, ↓reduceDIte]; rfl)
    have h4 : (fun l : ↥(dtInc 4) =>
        if h : l.val ∈ (∅ : Finset (Fin 6)) then emptyLegAssign ⟨l.val, h⟩
        else eW (a, b, c, d, f, g)
          ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨4, Finset.mem_univ _, l.2⟩, h⟩⟩) =
        dtLegV f g :=
      dtLegV_eq _ f g
        (by simp only [Finset.notMem_empty, ↓reduceDIte]; rfl)
        (by simp only [Finset.notMem_empty, ↓reduceDIte]; rfl)
    rw [h0, h1, h2, h3, h4]
    simp only [dtHubSlice, dtMatX, dtMatY, dtMatU, dtMatV, Matrix.of_apply]
  rw [hLHS]
  symm
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dtHubContr_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro c _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro d _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro f _
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro g _
  ring

private lemma dt_sub3_eq {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (dtInc e))
    (b : Dom 1) (c : Dom 2) (d : Dom 3) (f : Dom 4) :
    evalSubTNK dtInc T {0, 1} (boundaryLegs dtInc {0, 1}) (dtOpen3 b c d f) =
      (dtHubSlice T d f * dtMatX T) b c := by
  let W : Finset (Fin 6) := ({0, 1} : Finset (Fin 5)).biUnion dtInc \ boundaryLegs dtInc {0, 1}
  let eW : Dom 0 ≃ LegAssign Dom W :=
    { toFun := fun a l =>
        match l with
        | ⟨0, _⟩ => a
        | ⟨1, h⟩ => absurd h (by decide)
        | ⟨2, h⟩ => absurd h (by decide)
        | ⟨3, h⟩ => absurd h (by decide)
        | ⟨4, h⟩ => absurd h (by decide)
        | ⟨5, h⟩ => absurd h (by decide)
      invFun := fun w => w ⟨0, by decide⟩
      left_inv := fun _ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  unfold evalSubTNK
  rw [← Equiv.sum_comp eW]
  simp only [Matrix.mul_apply]
  apply Finset.sum_congr rfl; intro a _
  rw [prod_sub2K (by decide : (0 : Fin 5) ≠ 1)]
  have hm0 : (0 : Fin 6) ∉ boundaryLegs dtInc {0, 1} := by decide
  have hm1 : (1 : Fin 6) ∈ boundaryLegs dtInc {0, 1} := by decide
  have hm2 : (2 : Fin 6) ∈ boundaryLegs dtInc {0, 1} := by decide
  have hm3 : (3 : Fin 6) ∈ boundaryLegs dtInc {0, 1} := by decide
  have hm4 : (4 : Fin 6) ∈ boundaryLegs dtInc {0, 1} := by decide
  have h0 : (fun l : ↥(dtInc 0) =>
      if h : l.val ∈ boundaryLegs dtInc {0, 1} then dtOpen3 b c d f ⟨l.val, h⟩
      else eW a ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨0, by simp, l.2⟩, h⟩⟩) =
      dtLegH a b d f :=
    dtLegH_eq _ a b d f
      (by simp only [hm0, ↓reduceDIte]; rfl)
      (by simp only [hm1, ↓reduceDIte]; rfl)
      (by simp only [hm3, ↓reduceDIte]; rfl)
      (by simp only [hm4, ↓reduceDIte]; rfl)
  have h1 : (fun l : ↥(dtInc 1) =>
      if h : l.val ∈ boundaryLegs dtInc {0, 1} then dtOpen3 b c d f ⟨l.val, h⟩
      else eW a ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨1, by simp, l.2⟩, h⟩⟩) =
      dtLegX a c :=
    dtLegX_eq _ a c
      (by simp only [hm0, ↓reduceDIte]; rfl)
      (by simp only [hm2, ↓reduceDIte]; rfl)
  rw [h0, h1]
  simp only [dtHubSlice, dtMatX, Matrix.of_apply]

private lemma dt_sub6_eq {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (dtInc e)) (a : Dom 0) (b : Dom 1) :
    evalSubTNK dtInc T {1, 2} (boundaryLegs dtInc {1, 2}) (dtOpen6 a b) =
      (dtMatX T * dtMatY T) a b := by
  let W : Finset (Fin 6) := ({1, 2} : Finset (Fin 5)).biUnion dtInc \ boundaryLegs dtInc {1, 2}
  let eW : Dom 2 ≃ LegAssign Dom W :=
    { toFun := fun c l =>
        match l with
        | ⟨0, h⟩ => absurd h (by decide)
        | ⟨1, h⟩ => absurd h (by decide)
        | ⟨2, _⟩ => c
        | ⟨3, h⟩ => absurd h (by decide)
        | ⟨4, h⟩ => absurd h (by decide)
        | ⟨5, h⟩ => absurd h (by decide)
      invFun := fun w => w ⟨2, by decide⟩
      left_inv := fun _ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  unfold evalSubTNK
  rw [← Equiv.sum_comp eW]
  simp only [Matrix.mul_apply]
  apply Finset.sum_congr rfl; intro c _
  rw [prod_sub2K (by decide : (1 : Fin 5) ≠ 2)]
  have hm0 : (0 : Fin 6) ∈ boundaryLegs dtInc {1, 2} := by decide
  have hm1 : (1 : Fin 6) ∈ boundaryLegs dtInc {1, 2} := by decide
  have hm2 : (2 : Fin 6) ∉ boundaryLegs dtInc {1, 2} := by decide
  have h1 : (fun l : ↥(dtInc 1) =>
      if h : l.val ∈ boundaryLegs dtInc {1, 2} then dtOpen6 a b ⟨l.val, h⟩
      else eW c ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨1, by simp, l.2⟩, h⟩⟩) =
      dtLegX a c :=
    dtLegX_eq _ a c
      (by simp only [hm0, ↓reduceDIte]; rfl)
      (by simp only [hm2, ↓reduceDIte]; rfl)
  have h2 : (fun l : ↥(dtInc 2) =>
      if h : l.val ∈ boundaryLegs dtInc {1, 2} then dtOpen6 a b ⟨l.val, h⟩
      else eW c ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨2, by simp, l.2⟩, h⟩⟩) =
      dtLegY b c :=
    dtLegY_eq _ b c
      (by simp only [hm1, ↓reduceDIte]; rfl)
      (by simp only [hm2, ↓reduceDIte]; rfl)
  rw [h1, h2]
  simp only [dtMatX, dtMatY, Matrix.of_apply]

private lemma dt_sub13_eq {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (dtInc e))
    (a : Dom 0) (c : Dom 2) (f : Dom 4) (g : Dom 5) :
    evalSubTNK dtInc T {0, 2, 3} (boundaryLegs dtInc {0, 2, 3}) (dtOpen13 a c f g) =
      ∑ d : Dom 3, dtMatU T d g * (dtMatY T * dtHubSlice T d f) c a := by
  let W : Finset (Fin 6) :=
    ({0, 2, 3} : Finset (Fin 5)).biUnion dtInc \ boundaryLegs dtInc {0, 2, 3}
  let eW : (Dom 3 × Dom 1) ≃ LegAssign Dom W :=
    { toFun := fun ⟨d, b⟩ l =>
        match l with
        | ⟨0, h⟩ => absurd h (by decide)
        | ⟨1, _⟩ => b
        | ⟨2, h⟩ => absurd h (by decide)
        | ⟨3, _⟩ => d
        | ⟨4, h⟩ => absurd h (by decide)
        | ⟨5, h⟩ => absurd h (by decide)
      invFun := fun w => (w ⟨3, by decide⟩, w ⟨1, by decide⟩)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  unfold evalSubTNK
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  have hLHS :
      (∑ d : Dom 3, ∑ b : Dom 1,
        ∏ e : ↥({0, 2, 3} : Finset (Fin 5)),
          T e.val (fun l =>
            if h : l.val ∈ boundaryLegs dtInc {0, 2, 3} then dtOpen13 a c f g ⟨l.val, h⟩
            else eW (d, b) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
      ∑ d : Dom 3, ∑ b : Dom 1, dtHubSlice T d f b a * dtMatY T c b * dtMatU T d g := by
    have hm0 : (0 : Fin 6) ∈ boundaryLegs dtInc {0, 2, 3} := by decide
    have hm1 : (1 : Fin 6) ∉ boundaryLegs dtInc {0, 2, 3} := by decide
    have hm2 : (2 : Fin 6) ∈ boundaryLegs dtInc {0, 2, 3} := by decide
    have hm3 : (3 : Fin 6) ∉ boundaryLegs dtInc {0, 2, 3} := by decide
    have hm4 : (4 : Fin 6) ∈ boundaryLegs dtInc {0, 2, 3} := by decide
    have hm5 : (5 : Fin 6) ∈ boundaryLegs dtInc {0, 2, 3} := by decide
    apply Finset.sum_congr rfl; intro d _
    apply Finset.sum_congr rfl; intro b _
    rw [prod_sub3K (by decide : (0 : Fin 5) ≠ 2) (by decide : (0 : Fin 5) ≠ 3)
          (by decide : (2 : Fin 5) ≠ 3)]
    have h0 : (fun l : ↥(dtInc 0) =>
        if h : l.val ∈ boundaryLegs dtInc {0, 2, 3} then dtOpen13 a c f g ⟨l.val, h⟩
        else eW (d, b) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨0, by simp, l.2⟩, h⟩⟩) =
        dtLegH a b d f :=
      dtLegH_eq _ a b d f
        (by simp only [hm0, ↓reduceDIte]; rfl)
        (by simp only [hm1, ↓reduceDIte]; rfl)
        (by simp only [hm3, ↓reduceDIte]; rfl)
        (by simp only [hm4, ↓reduceDIte]; rfl)
    have h2 : (fun l : ↥(dtInc 2) =>
        if h : l.val ∈ boundaryLegs dtInc {0, 2, 3} then dtOpen13 a c f g ⟨l.val, h⟩
        else eW (d, b) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨2, by simp, l.2⟩, h⟩⟩) =
        dtLegY b c :=
      dtLegY_eq _ b c
        (by simp only [hm1, ↓reduceDIte]; rfl)
        (by simp only [hm2, ↓reduceDIte]; rfl)
    have h3 : (fun l : ↥(dtInc 3) =>
        if h : l.val ∈ boundaryLegs dtInc {0, 2, 3} then dtOpen13 a c f g ⟨l.val, h⟩
        else eW (d, b) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨3, by simp, l.2⟩, h⟩⟩) =
        dtLegU d g :=
      dtLegU_eq _ d g
        (by simp only [hm3, ↓reduceDIte]; rfl)
        (by simp only [hm5, ↓reduceDIte]; rfl)
    rw [h0, h2, h3]
    simp only [dtHubSlice, dtMatY, dtMatU, Matrix.of_apply]
  rw [hLHS]
  symm
  simp only [Matrix.mul_apply]
  apply Finset.sum_congr rfl; intro d _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  ring

private lemma dt_sub13_contr_V {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (dtInc e)) (V : Matrix (Dom 5) (Dom 4) K)
    (c : Dom 2) (a : Dom 0) :
    (∑ f : Dom 4, ∑ g : Dom 5, V g f *
      evalSubTNK dtInc T {0, 2, 3} (boundaryLegs dtInc {0, 2, 3}) (dtOpen13 a c f g)) =
    (dtMatY T * dtHubContr T (dtMatU T * V)) c a := by
  simp_rw [dt_sub13_eq, Finset.mul_sum]
  have hSwap :
      (∑ f : Dom 4, ∑ g : Dom 5, ∑ d : Dom 3,
        V g f * (dtMatU T d g * (dtMatY T * dtHubSlice T d f) c a)) =
      ∑ d : Dom 3, ∑ f : Dom 4, ∑ g : Dom 5,
        V g f * (dtMatU T d g * (dtMatY T * dtHubSlice T d f) c a) := by
    trans (∑ f : Dom 4, ∑ d : Dom 3, ∑ g : Dom 5,
      V g f * (dtMatU T d g * (dtMatY T * dtHubSlice T d f) c a))
    · apply Finset.sum_congr rfl; intro f _; exact Finset.sum_comm
    · exact Finset.sum_comm
  rw [hSwap, mul_dtHubContr_left]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl; intro d _
  apply Finset.sum_congr rfl; intro f _
  change (∑ g : Dom 5, V g f * (dtMatU T d g * (dtMatY T * dtHubSlice T d f) c a)) =
    (∑ g : Dom 5, dtMatU T d g * V g f) * (dtMatY T * dtHubSlice T d f) c a
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro g _
  ring

private lemma dt_sub23_eq {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (dtInc e)) (d : Dom 3) (g : Dom 5) :
    evalSubTNK dtInc T {0, 1, 2, 4} (boundaryLegs dtInc {0, 1, 2, 4}) (dtOpen23 d g) =
      ∑ f : Dom 4, dtMatV T g f * (dtHubSlice T d f * (dtMatX T * dtMatY T)).trace := by
  let W : Finset (Fin 6) :=
    ({0, 1, 2, 4} : Finset (Fin 5)).biUnion dtInc \ boundaryLegs dtInc {0, 1, 2, 4}
  let eW : (Dom 4 × Dom 1 × Dom 0 × Dom 2) ≃ LegAssign Dom W :=
    { toFun := fun ⟨f, b, a, c⟩ l =>
        match l with
        | ⟨0, _⟩ => a
        | ⟨1, _⟩ => b
        | ⟨2, _⟩ => c
        | ⟨3, h⟩ => absurd h (by decide)
        | ⟨4, _⟩ => f
        | ⟨5, h⟩ => absurd h (by decide)
      invFun := fun w => (w ⟨4, by decide⟩, w ⟨1, by decide⟩, w ⟨0, by decide⟩, w ⟨2, by decide⟩)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  unfold evalSubTNK
  rw [← Equiv.sum_comp eW]
  simp_rw [Fintype.sum_prod_type]
  have hLHS :
      (∑ f : Dom 4, ∑ b : Dom 1, ∑ a : Dom 0, ∑ c : Dom 2,
        ∏ e : ↥({0, 1, 2, 4} : Finset (Fin 5)),
          T e.val (fun l =>
            if h : l.val ∈ boundaryLegs dtInc {0, 1, 2, 4} then dtOpen23 d g ⟨l.val, h⟩
            else eW (f, b, a, c)
              ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
      ∑ f : Dom 4, ∑ b : Dom 1, ∑ a : Dom 0, ∑ c : Dom 2,
        dtHubSlice T d f b a * dtMatX T a c * dtMatY T c b * dtMatV T g f := by
    have hm0 : (0 : Fin 6) ∉ boundaryLegs dtInc {0, 1, 2, 4} := by decide
    have hm1 : (1 : Fin 6) ∉ boundaryLegs dtInc {0, 1, 2, 4} := by decide
    have hm2 : (2 : Fin 6) ∉ boundaryLegs dtInc {0, 1, 2, 4} := by decide
    have hm3 : (3 : Fin 6) ∈ boundaryLegs dtInc {0, 1, 2, 4} := by decide
    have hm4 : (4 : Fin 6) ∉ boundaryLegs dtInc {0, 1, 2, 4} := by decide
    have hm5 : (5 : Fin 6) ∈ boundaryLegs dtInc {0, 1, 2, 4} := by decide
    apply Finset.sum_congr rfl; intro f _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro c _
    rw [prod_sub4K (by decide : (0 : Fin 5) ≠ 1) (by decide : (0 : Fin 5) ≠ 2)
          (by decide : (0 : Fin 5) ≠ 4) (by decide : (1 : Fin 5) ≠ 2)
          (by decide : (1 : Fin 5) ≠ 4) (by decide : (2 : Fin 5) ≠ 4)]
    have h0 : (fun l : ↥(dtInc 0) =>
        if h : l.val ∈ boundaryLegs dtInc {0, 1, 2, 4} then dtOpen23 d g ⟨l.val, h⟩
        else eW (f, b, a, c)
          ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨0, by simp, l.2⟩, h⟩⟩) =
        dtLegH a b d f :=
      dtLegH_eq _ a b d f
        (by simp only [hm0, ↓reduceDIte]; rfl)
        (by simp only [hm1, ↓reduceDIte]; rfl)
        (by simp only [hm3, ↓reduceDIte]; rfl)
        (by simp only [hm4, ↓reduceDIte]; rfl)
    have h1 : (fun l : ↥(dtInc 1) =>
        if h : l.val ∈ boundaryLegs dtInc {0, 1, 2, 4} then dtOpen23 d g ⟨l.val, h⟩
        else eW (f, b, a, c)
          ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨1, by simp, l.2⟩, h⟩⟩) =
        dtLegX a c :=
      dtLegX_eq _ a c
        (by simp only [hm0, ↓reduceDIte]; rfl)
        (by simp only [hm2, ↓reduceDIte]; rfl)
    have h2 : (fun l : ↥(dtInc 2) =>
        if h : l.val ∈ boundaryLegs dtInc {0, 1, 2, 4} then dtOpen23 d g ⟨l.val, h⟩
        else eW (f, b, a, c)
          ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨2, by simp, l.2⟩, h⟩⟩) =
        dtLegY b c :=
      dtLegY_eq _ b c
        (by simp only [hm1, ↓reduceDIte]; rfl)
        (by simp only [hm2, ↓reduceDIte]; rfl)
    have h4 : (fun l : ↥(dtInc 4) =>
        if h : l.val ∈ boundaryLegs dtInc {0, 1, 2, 4} then dtOpen23 d g ⟨l.val, h⟩
        else eW (f, b, a, c)
          ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨4, by simp, l.2⟩, h⟩⟩) =
        dtLegV f g :=
      dtLegV_eq _ f g
        (by simp only [hm4, ↓reduceDIte]; rfl)
        (by simp only [hm5, ↓reduceDIte]; rfl)
    rw [h0, h1, h2, h4]
    simp only [dtHubSlice, dtMatX, dtMatY, dtMatV, Matrix.of_apply]
  rw [hLHS]
  symm
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  apply Finset.sum_congr rfl; intro f _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro c _
  ring

private lemma dt_sub23_contr_U {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (dtInc e)) (U : Matrix (Dom 3) (Dom 5) K) :
    (∑ d : Dom 3, ∑ g : Dom 5, U d g *
      evalSubTNK dtInc T {0, 1, 2, 4} (boundaryLegs dtInc {0, 1, 2, 4}) (dtOpen23 d g)) =
    (dtHubContr T (U * dtMatV T) * (dtMatX T * dtMatY T)).trace := by
  simp_rw [dt_sub23_eq, Finset.mul_sum]
  rw [trace_dtHubContr_mul]
  apply Finset.sum_congr rfl; intro d _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro f _
  change (∑ g : Dom 5,
      U d g * (dtMatV T g f * (dtHubSlice T d f * (dtMatX T * dtMatY T)).trace)) =
    (∑ g : Dom 5, U d g * dtMatV T g f) * (dtHubSlice T d f * (dtMatX T * dtMatY T)).trace
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro g _
  ring

private lemma dt_sub24_eq {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (dtInc e)) (d : Dom 3) (f : Dom 4) :
    evalSubTNK dtInc T {3, 4} (boundaryLegs dtInc {3, 4}) (dtOpen24 d f) =
      (dtMatU T * dtMatV T) d f := by
  let W : Finset (Fin 6) := ({3, 4} : Finset (Fin 5)).biUnion dtInc \ boundaryLegs dtInc {3, 4}
  let eW : Dom 5 ≃ LegAssign Dom W :=
    { toFun := fun g l =>
        match l with
        | ⟨0, h⟩ => absurd h (by decide)
        | ⟨1, h⟩ => absurd h (by decide)
        | ⟨2, h⟩ => absurd h (by decide)
        | ⟨3, h⟩ => absurd h (by decide)
        | ⟨4, h⟩ => absurd h (by decide)
        | ⟨5, _⟩ => g
      invFun := fun w => w ⟨5, by decide⟩
      left_inv := fun _ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  unfold evalSubTNK
  rw [← Equiv.sum_comp eW]
  simp only [Matrix.mul_apply]
  apply Finset.sum_congr rfl; intro g _
  rw [prod_sub2K (by decide : (3 : Fin 5) ≠ 4)]
  have hm3 : (3 : Fin 6) ∈ boundaryLegs dtInc {3, 4} := by decide
  have hm4 : (4 : Fin 6) ∈ boundaryLegs dtInc {3, 4} := by decide
  have hm5 : (5 : Fin 6) ∉ boundaryLegs dtInc {3, 4} := by decide
  have h3 : (fun l : ↥(dtInc 3) =>
      if h : l.val ∈ boundaryLegs dtInc {3, 4} then dtOpen24 d f ⟨l.val, h⟩
      else eW g ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨3, by simp, l.2⟩, h⟩⟩) =
      dtLegU d g :=
    dtLegU_eq _ d g
      (by simp only [hm3, ↓reduceDIte]; rfl)
      (by simp only [hm5, ↓reduceDIte]; rfl)
  have h4 : (fun l : ↥(dtInc 4) =>
      if h : l.val ∈ boundaryLegs dtInc {3, 4} then dtOpen24 d f ⟨l.val, h⟩
      else eW g ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨4, by simp, l.2⟩, h⟩⟩) =
      dtLegV f g :=
    dtLegV_eq _ f g
      (by simp only [hm4, ↓reduceDIte]; rfl)
      (by simp only [hm5, ↓reduceDIte]; rfl)
  rw [h3, h4]
  simp only [dtMatU, dtMatV, Matrix.of_apply]

private lemma dt_sub27_eq {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (dtInc e)) (b : Dom 1) (c : Dom 2) :
    evalSubTNK dtInc T {0, 1, 3, 4} (boundaryLegs dtInc {0, 1, 3, 4}) (dtOpen27 b c) =
      (dtHubContr T (dtMatU T * dtMatV T) * dtMatX T) b c := by
  let W : Finset (Fin 6) :=
    ({0, 1, 3, 4} : Finset (Fin 5)).biUnion dtInc \ boundaryLegs dtInc {0, 1, 3, 4}
  let eW : (Dom 0 × Dom 3 × Dom 4 × Dom 5) ≃ LegAssign Dom W :=
    { toFun := fun ⟨a, d, f, g⟩ l =>
        match l with
        | ⟨0, _⟩ => a
        | ⟨1, h⟩ => absurd h (by decide)
        | ⟨2, h⟩ => absurd h (by decide)
        | ⟨3, _⟩ => d
        | ⟨4, _⟩ => f
        | ⟨5, _⟩ => g
      invFun := fun w => (w ⟨0, by decide⟩, w ⟨3, by decide⟩, w ⟨4, by decide⟩, w ⟨5, by decide⟩)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  unfold evalSubTNK
  rw [← Equiv.sum_comp eW]
  simp_rw [Fintype.sum_prod_type]
  have hLHS :
      (∑ a : Dom 0, ∑ d : Dom 3, ∑ f : Dom 4, ∑ g : Dom 5,
        ∏ e : ↥({0, 1, 3, 4} : Finset (Fin 5)),
          T e.val (fun l =>
            if h : l.val ∈ boundaryLegs dtInc {0, 1, 3, 4} then dtOpen27 b c ⟨l.val, h⟩
            else eW (a, d, f, g)
              ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
      ∑ a : Dom 0, ∑ d : Dom 3, ∑ f : Dom 4, ∑ g : Dom 5,
        dtHubSlice T d f b a * dtMatX T a c * dtMatU T d g * dtMatV T g f := by
    have hm0 : (0 : Fin 6) ∉ boundaryLegs dtInc {0, 1, 3, 4} := by decide
    have hm1 : (1 : Fin 6) ∈ boundaryLegs dtInc {0, 1, 3, 4} := by decide
    have hm2 : (2 : Fin 6) ∈ boundaryLegs dtInc {0, 1, 3, 4} := by decide
    have hm3 : (3 : Fin 6) ∉ boundaryLegs dtInc {0, 1, 3, 4} := by decide
    have hm4 : (4 : Fin 6) ∉ boundaryLegs dtInc {0, 1, 3, 4} := by decide
    have hm5 : (5 : Fin 6) ∉ boundaryLegs dtInc {0, 1, 3, 4} := by decide
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro d _
    apply Finset.sum_congr rfl; intro f _
    apply Finset.sum_congr rfl; intro g _
    rw [prod_sub4K (by decide : (0 : Fin 5) ≠ 1) (by decide : (0 : Fin 5) ≠ 3)
          (by decide : (0 : Fin 5) ≠ 4) (by decide : (1 : Fin 5) ≠ 3)
          (by decide : (1 : Fin 5) ≠ 4) (by decide : (3 : Fin 5) ≠ 4)]
    have h0 : (fun l : ↥(dtInc 0) =>
        if h : l.val ∈ boundaryLegs dtInc {0, 1, 3, 4} then dtOpen27 b c ⟨l.val, h⟩
        else eW (a, d, f, g)
          ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨0, by simp, l.2⟩, h⟩⟩) =
        dtLegH a b d f :=
      dtLegH_eq _ a b d f
        (by simp only [hm0, ↓reduceDIte]; rfl)
        (by simp only [hm1, ↓reduceDIte]; rfl)
        (by simp only [hm3, ↓reduceDIte]; rfl)
        (by simp only [hm4, ↓reduceDIte]; rfl)
    have h1 : (fun l : ↥(dtInc 1) =>
        if h : l.val ∈ boundaryLegs dtInc {0, 1, 3, 4} then dtOpen27 b c ⟨l.val, h⟩
        else eW (a, d, f, g)
          ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨1, by simp, l.2⟩, h⟩⟩) =
        dtLegX a c :=
      dtLegX_eq _ a c
        (by simp only [hm0, ↓reduceDIte]; rfl)
        (by simp only [hm2, ↓reduceDIte]; rfl)
    have h3 : (fun l : ↥(dtInc 3) =>
        if h : l.val ∈ boundaryLegs dtInc {0, 1, 3, 4} then dtOpen27 b c ⟨l.val, h⟩
        else eW (a, d, f, g)
          ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨3, by simp, l.2⟩, h⟩⟩) =
        dtLegU d g :=
      dtLegU_eq _ d g
        (by simp only [hm3, ↓reduceDIte]; rfl)
        (by simp only [hm5, ↓reduceDIte]; rfl)
    have h4 : (fun l : ↥(dtInc 4) =>
        if h : l.val ∈ boundaryLegs dtInc {0, 1, 3, 4} then dtOpen27 b c ⟨l.val, h⟩
        else eW (a, d, f, g)
          ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨4, by simp, l.2⟩, h⟩⟩) =
        dtLegV f g :=
      dtLegV_eq _ f g
        (by simp only [hm4, ↓reduceDIte]; rfl)
        (by simp only [hm5, ↓reduceDIte]; rfl)
    rw [h0, h1, h3, h4]
    simp only [dtHubSlice, dtMatX, dtMatU, dtMatV, Matrix.of_apply]
  rw [hLHS]
  symm
  simp only [Matrix.mul_apply, dtHubContr_apply]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro d _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro f _
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro g _
  ring

private lemma dt_sub29_eq {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (dtInc e)) (a : Dom 0) (c : Dom 2) :
    evalSubTNK dtInc T {0, 2, 3, 4} (boundaryLegs dtInc {0, 2, 3, 4}) (dtOpen29 a c) =
      (dtMatY T * dtHubContr T (dtMatU T * dtMatV T)) c a := by
  let W : Finset (Fin 6) :=
    ({0, 2, 3, 4} : Finset (Fin 5)).biUnion dtInc \ boundaryLegs dtInc {0, 2, 3, 4}
  let eW : (Dom 1 × Dom 3 × Dom 4 × Dom 5) ≃ LegAssign Dom W :=
    { toFun := fun ⟨b, d, f, g⟩ l =>
        match l with
        | ⟨0, h⟩ => absurd h (by decide)
        | ⟨1, _⟩ => b
        | ⟨2, h⟩ => absurd h (by decide)
        | ⟨3, _⟩ => d
        | ⟨4, _⟩ => f
        | ⟨5, _⟩ => g
      invFun := fun w => (w ⟨1, by decide⟩, w ⟨3, by decide⟩, w ⟨4, by decide⟩, w ⟨5, by decide⟩)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  unfold evalSubTNK
  rw [← Equiv.sum_comp eW]
  simp_rw [Fintype.sum_prod_type]
  have hLHS :
      (∑ b : Dom 1, ∑ d : Dom 3, ∑ f : Dom 4, ∑ g : Dom 5,
        ∏ e : ↥({0, 2, 3, 4} : Finset (Fin 5)),
          T e.val (fun l =>
            if h : l.val ∈ boundaryLegs dtInc {0, 2, 3, 4} then dtOpen29 a c ⟨l.val, h⟩
            else eW (b, d, f, g)
              ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
      ∑ b : Dom 1, ∑ d : Dom 3, ∑ f : Dom 4, ∑ g : Dom 5,
        dtHubSlice T d f b a * dtMatY T c b * dtMatU T d g * dtMatV T g f := by
    have hm0 : (0 : Fin 6) ∈ boundaryLegs dtInc {0, 2, 3, 4} := by decide
    have hm1 : (1 : Fin 6) ∉ boundaryLegs dtInc {0, 2, 3, 4} := by decide
    have hm2 : (2 : Fin 6) ∈ boundaryLegs dtInc {0, 2, 3, 4} := by decide
    have hm3 : (3 : Fin 6) ∉ boundaryLegs dtInc {0, 2, 3, 4} := by decide
    have hm4 : (4 : Fin 6) ∉ boundaryLegs dtInc {0, 2, 3, 4} := by decide
    have hm5 : (5 : Fin 6) ∉ boundaryLegs dtInc {0, 2, 3, 4} := by decide
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro d _
    apply Finset.sum_congr rfl; intro f _
    apply Finset.sum_congr rfl; intro g _
    rw [prod_sub4K (by decide : (0 : Fin 5) ≠ 2) (by decide : (0 : Fin 5) ≠ 3)
          (by decide : (0 : Fin 5) ≠ 4) (by decide : (2 : Fin 5) ≠ 3)
          (by decide : (2 : Fin 5) ≠ 4) (by decide : (3 : Fin 5) ≠ 4)]
    have h0 : (fun l : ↥(dtInc 0) =>
        if h : l.val ∈ boundaryLegs dtInc {0, 2, 3, 4} then dtOpen29 a c ⟨l.val, h⟩
        else eW (b, d, f, g)
          ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨0, by simp, l.2⟩, h⟩⟩) =
        dtLegH a b d f :=
      dtLegH_eq _ a b d f
        (by simp only [hm0, ↓reduceDIte]; rfl)
        (by simp only [hm1, ↓reduceDIte]; rfl)
        (by simp only [hm3, ↓reduceDIte]; rfl)
        (by simp only [hm4, ↓reduceDIte]; rfl)
    have h2 : (fun l : ↥(dtInc 2) =>
        if h : l.val ∈ boundaryLegs dtInc {0, 2, 3, 4} then dtOpen29 a c ⟨l.val, h⟩
        else eW (b, d, f, g)
          ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨2, by simp, l.2⟩, h⟩⟩) =
        dtLegY b c :=
      dtLegY_eq _ b c
        (by simp only [hm1, ↓reduceDIte]; rfl)
        (by simp only [hm2, ↓reduceDIte]; rfl)
    have h3 : (fun l : ↥(dtInc 3) =>
        if h : l.val ∈ boundaryLegs dtInc {0, 2, 3, 4} then dtOpen29 a c ⟨l.val, h⟩
        else eW (b, d, f, g)
          ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨3, by simp, l.2⟩, h⟩⟩) =
        dtLegU d g :=
      dtLegU_eq _ d g
        (by simp only [hm3, ↓reduceDIte]; rfl)
        (by simp only [hm5, ↓reduceDIte]; rfl)
    have h4 : (fun l : ↥(dtInc 4) =>
        if h : l.val ∈ boundaryLegs dtInc {0, 2, 3, 4} then dtOpen29 a c ⟨l.val, h⟩
        else eW (b, d, f, g)
          ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨4, by simp, l.2⟩, h⟩⟩) =
        dtLegV f g :=
      dtLegV_eq _ f g
        (by simp only [hm4, ↓reduceDIte]; rfl)
        (by simp only [hm5, ↓reduceDIte]; rfl)
    rw [h0, h2, h3, h4]
    simp only [dtHubSlice, dtMatY, dtMatU, dtMatV, Matrix.of_apply]
  rw [hLHS]
  symm
  simp only [Matrix.mul_apply, dtHubContr_apply]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro d _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro f _
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro g _
  ring

/-! ### 4. All-Dimension All-Field Entailment for Orbit 2 & Orbit 1 -/

/-- **HEADLINE THEOREM 1A (`dt_orbit2_entails_allDimK`):**
On the double-triangle hypergraph `dtInc`, the 6-premise Orbit 2 family
`dtOrbit2 = {3, 6, 13, 23, 27, 29}` (unobserved hub, cross-lobe coupled, zero feedback cuts)
entails full-contraction equality over **EVERY** field `K` and **ALL** finite leg dimensions!

**Proof (6-line square-zero nilpotency):**
Set `P_s = X_s * Y_s`, `R_s = U_s * V_s`, `W = U₀ * V₁`, `D_s = H_s[W] - H_s[R_s]`, and
`N = D₁ * P₁`. The premises yield `P₀ = P₁` (mask 6), `D₀ * X₀ = D₁ * X₁` (masks 3 & 27),
`Y₀ * D₀ = 0` (masks 13 & 29), and `T₁ - T₂ = N.trace` (mask 23). Hence
`N * N = (D₁ * X₀) * (Y₀ * D₀) * (X₀ * Y₁) = 0`, so `N.trace = 0` by
`matrix_trace_eq_zero_of_sq_eq_zero`! -/
theorem dt_orbit2_entails_allDimK (K : Type) [Field K] :
    HyperTNEntailsK K dtInc dtOrbit2 := by
  intro Dom _ _ T₁ T₂ hPrem
  funext x
  have hx : x = emptyLegAssign := by
    funext l; exact False.elim (Finset.notMem_empty l.val l.2)
  rw [hx, dt_full_eq T₁, dt_full_eq T₂]
  set X₀ := dtMatX T₁
  set X₁ := dtMatX T₂
  set Y₀ := dtMatY T₁
  set Y₁ := dtMatY T₂
  set U₀ := dtMatU T₁
  set U₁ := dtMatU T₂
  set V₀ := dtMatV T₁
  set V₁ := dtMatV T₂
  set P₀ := X₀ * Y₀
  set P₁ := X₁ * Y₁
  set R₀ := U₀ * V₀
  set R₁ := U₁ * V₁
  set W  := U₀ * V₁
  set D₀ := dtHubContr T₁ W - dtHubContr T₁ R₀
  set D₁ := dtHubContr T₂ W - dtHubContr T₂ R₁
  -- 1. Mask 6 (`{1, 2}`): `P₀ = P₁`
  have hP : P₀ = P₁ := by
    ext a b
    dsimp only [P₀, P₁, X₀, Y₀, X₁, Y₁]
    rw [← dt_sub6_eq T₁ a b, ← dt_sub6_eq T₂ a b]
    exact congrFun (hPrem (dtPrem {1, 2}) (by simp [dtOrbit2])) (dtOpen6 a b)
  -- 2. Mask 3 (`{0, 1}`): `H₀ d f * X₀ = H₁ d f * X₁`, hence `H₀[W] * X₀ = H₁[W] * X₁`
  have h3 : ∀ d f, dtHubSlice T₁ d f * X₀ = dtHubSlice T₂ d f * X₁ := by
    intro d f; ext b c
    dsimp only [X₀, X₁]
    rw [← dt_sub3_eq T₁ b c d f, ← dt_sub3_eq T₂ b c d f]
    exact congrFun (hPrem (dtPrem {0, 1}) (by simp [dtOrbit2])) (dtOpen3 b c d f)
  have h3W : dtHubContr T₁ W * X₀ = dtHubContr T₂ W * X₁ := by
    rw [dtHubContr_mul_right, dtHubContr_mul_right]
    apply Finset.sum_congr rfl; intro d _
    apply Finset.sum_congr rfl; intro f _
    rw [h3 d f]
  -- 3. Mask 27 (`{0, 1, 3, 4}`): `H₀[R₀] * X₀ = H₁[R₁] * X₁`, hence `D₀ * X₀ = D₁ * X₁`
  have h27 : dtHubContr T₁ R₀ * X₀ = dtHubContr T₂ R₁ * X₁ := by
    ext b c
    dsimp only [R₀, R₁, U₀, V₀, U₁, V₁, X₀, X₁]
    rw [← dt_sub27_eq T₁ b c, ← dt_sub27_eq T₂ b c]
    exact congrFun (hPrem (dtPrem {0, 1, 3, 4}) (by simp [dtOrbit2])) (dtOpen27 b c)
  have hDX : D₀ * X₀ = D₁ * X₁ := by
    simp only [D₀, D₁, Matrix.sub_mul, h3W, h27]
  -- 4. Mask 13 (`{0, 2, 3}`) contracted with `V₁`: `Y₀ * H₀[W] = Y₁ * H₁[R₁]`
  have h13 : Y₀ * dtHubContr T₁ W = Y₁ * dtHubContr T₂ R₁ := by
    ext c a
    dsimp only [Y₀, Y₁, W, R₁, U₀, U₁]
    rw [← dt_sub13_contr_V T₁ V₁ c a, ← dt_sub13_contr_V T₂ V₁ c a]
    apply Finset.sum_congr rfl; intro f _
    apply Finset.sum_congr rfl; intro g _
    have h13' := congrFun (hPrem (dtPrem {0, 2, 3}) (by simp [dtOrbit2])) (dtOpen13 a c f g)
    dsimp only [dtPrem] at h13'
    rw [h13']
  -- 5. Mask 29 (`{0, 2, 3, 4}`): `Y₀ * H₀[R₀] = Y₁ * H₁[R₁]`, hence `Y₀ * D₀ = 0`
  have h29 : Y₀ * dtHubContr T₁ R₀ = Y₁ * dtHubContr T₂ R₁ := by
    ext c a
    dsimp only [Y₀, Y₁, R₀, R₁, U₀, V₀, U₁, V₁]
    rw [← dt_sub29_eq T₁ a c, ← dt_sub29_eq T₂ a c]
    exact congrFun (hPrem (dtPrem {0, 2, 3, 4}) (by simp [dtOrbit2])) (dtOpen29 a c)
  have hYD : Y₀ * D₀ = 0 := by
    simp only [D₀, Matrix.mul_sub, h13, h29, sub_self]
  -- 6. Mask 23 (`{0, 1, 2, 4}`) contracted with `U₀`: `T₁_full = (H₁[W] * P₁).trace`
  have h23 : (dtHubContr T₁ R₀ * P₀).trace = (dtHubContr T₂ W * P₁).trace := by
    dsimp only [R₀, W, P₀, P₁, V₀, V₁, X₀, Y₀, X₁, Y₁]
    rw [← dt_sub23_contr_U T₁ U₀, ← dt_sub23_contr_U T₂ U₀]
    apply Finset.sum_congr rfl; intro d _
    apply Finset.sum_congr rfl; intro g _
    have h23' := congrFun (hPrem (dtPrem {0, 1, 2, 4}) (by simp [dtOrbit2])) (dtOpen23 d g)
    dsimp only [dtPrem] at h23'
    rw [h23']
  -- 7. Square-zero nilpotency of `N := D₁ * P₁`
  set N : Matrix (Dom 1) (Dom 1) K := D₁ * P₁
  have hNsq : N * N = 0 := by
    calc N * N
        = (D₁ * P₁) * (D₁ * P₁) := rfl
      _ = (D₁ * P₀) * (D₁ * P₁) := by congr 1; rw [hP]
      _ = D₁ * X₀ * Y₀ * (D₁ * X₁) * Y₁ := by simp only [P₀, P₁, Matrix.mul_assoc]
      _ = D₁ * X₀ * Y₀ * (D₀ * X₀) * Y₁ := by rw [← hDX]
      _ = (D₁ * X₀) * (Y₀ * D₀) * (X₀ * Y₁) := by simp only [Matrix.mul_assoc]
      _ = (D₁ * X₀) * (0 : Matrix (Dom 2) (Dom 0) K) * (X₀ * Y₁) := by rw [hYD]
      _ = 0 := by simp only [Matrix.mul_zero, Matrix.zero_mul]
  have hNtr : N.trace = 0 := matrix_trace_eq_zero_of_sq_eq_zero N hNsq
  have hDiff : (dtHubContr T₁ R₀ * P₀).trace - (dtHubContr T₂ R₁ * P₁).trace = 0 := by
    rw [h23, ← Matrix.trace_sub, ← Matrix.sub_mul]
    exact hNtr
  exact sub_eq_zero.mp hDiff

/-- **COROLLARY 1B (`dt_orbit2_hyperTNEntails`):**
Real all-finite-domain tensor-network entailment holds on Double-Triangle Orbit 2! -/
theorem dt_orbit2_hyperTNEntails : HyperTNEntails dtInc dtOrbit2 :=
  hyperTNEntailsK_real_iff.mp (dt_orbit2_entails_allDimK ℝ)

/-- **HEADLINE THEOREM 1C (`dt_orbit1_entails_allDimK`):**
On the double-triangle hypergraph `dtInc`, the 6-premise Orbit 1 family
`dtOrbit1 = {3, 6, 13, 23, 24, 29}` entails full-contraction equality over **EVERY** field `K`
and **ALL** finite leg dimensions (by deriving mask 27 from mask 3 + mask 24 and applying
`dt_orbit2_entails_allDimK`)! -/
theorem dt_orbit1_entails_allDimK (K : Type) [Field K] :
    HyperTNEntailsK K dtInc dtOrbit1 := by
  intro Dom _ _ T₁ T₂ hPrem
  apply dt_orbit2_entails_allDimK K Dom T₁ T₂
  intro p hp
  simp only [dtOrbit2, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hPrem (dtPrem {0, 1}) (by simp [dtOrbit1])
  · exact hPrem (dtPrem {1, 2}) (by simp [dtOrbit1])
  · exact hPrem (dtPrem {0, 2, 3}) (by simp [dtOrbit1])
  · exact hPrem (dtPrem {0, 1, 2, 4}) (by simp [dtOrbit1])
  · -- Derive Mask 27 (`{0, 1, 3, 4}`) from Mask 3 (`{0, 1}`) and Mask 24 (`{3, 4}`)
    funext x
    let b := x ⟨1, by decide⟩
    let c := x ⟨2, by decide⟩
    have hx : x = dtOpen27 b c := dtOpen27_eta x
    dsimp only [dtPrem]
    rw [hx, dt_sub27_eq T₁ b c, dt_sub27_eq T₂ b c]
    have h3 : ∀ d f, dtHubSlice T₁ d f * dtMatX T₁ = dtHubSlice T₂ d f * dtMatX T₂ := by
      intro d f; ext b' c'
      rw [← dt_sub3_eq T₁ b' c' d f, ← dt_sub3_eq T₂ b' c' d f]
      exact congrFun (hPrem (dtPrem {0, 1}) (by simp [dtOrbit1])) (dtOpen3 b' c' d f)
    have h24 : dtMatU T₁ * dtMatV T₁ = dtMatU T₂ * dtMatV T₂ := by
      ext d f
      rw [← dt_sub24_eq T₁ d f, ← dt_sub24_eq T₂ d f]
      exact congrFun (hPrem (dtPrem {3, 4}) (by simp [dtOrbit1])) (dtOpen24 d f)
    have hMat : dtHubContr T₁ (dtMatU T₁ * dtMatV T₁) * dtMatX T₁ =
        dtHubContr T₂ (dtMatU T₂ * dtMatV T₂) * dtMatX T₂ := by
      rw [h24, dtHubContr_mul_right, dtHubContr_mul_right]
      apply Finset.sum_congr rfl; intro d _
      apply Finset.sum_congr rfl; intro f _
      rw [h3 d f]
    exact congrFun (congrFun hMat b) c
  · exact hPrem (dtPrem {0, 2, 3, 4}) (by simp [dtOrbit1])

/-- **COROLLARY 1D (`dt_orbit1_hyperTNEntails`):**
Real all-finite-domain tensor-network entailment holds on Double-Triangle Orbit 1! -/
theorem dt_orbit1_hyperTNEntails : HyperTNEntails dtInc dtOrbit1 :=
  hyperTNEntailsK_real_iff.mp (dt_orbit1_entails_allDimK ℝ)

end DoubleTriangleSquareZero

section WalshCommonMaskObstruction

open scoped BigOperators
open CausalModel GeneralizedQ PartialScope TCWalshMultiChar TCUniversalWalshLift

/-! ### 2a. Common-Mask Walsh Character Distinctness & Exact Fourier-Projection Reconstruction -/

section CommonMaskFourier

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- A **common-mask sign-wire specification** on a finite semi-Markovian DAG `G`:
a finite global bit-register `BitIdx`, a read-incidence matrix `bitRead : V → BitIdx → Bool`,
and an owned bit `ownBit v : BitIdx` for every observed vertex `v : V` that is read by `v`
and ONLY possibly also read by directed children of `v` in `G` (never by non-children or ancestors).
Subsumes the universal edge-bit carrier of `TCUniversalWalshLift` as well as every subgraph
sign-wire mask `M ⊆ G.dir`. -/
structure CommonMaskSpec (G : SemiMarkovianGraph V U) where
  BitIdx : Type
  finBit : Fintype BitIdx
  decBit : DecidableEq BitIdx
  bitRead : V → BitIdx → Bool
  ownBit : V → BitIdx
  ownBit_read : ∀ v : V, bitRead v (ownBit v) = true
  ownBit_causal : ∀ u v : V, bitRead u (ownBit v) = true → u = v ∨ G.dir v u

attribute [instance] CommonMaskSpec.finBit CommonMaskSpec.decBit

/-- Single-row Walsh character `∏_{i : bitRead v i = true} wchi (b i)` at vertex `v`. -/
def rowChar {G : SemiMarkovianGraph V U} (spec : CommonMaskSpec G)
    (v : V) (b : spec.BitIdx → Bool) : ℝ :=
  ∏ i : spec.BitIdx, if spec.bitRead v i = true then wchi (b i) else 1

lemma rowChar_mul_self {G : SemiMarkovianGraph V U} (spec : CommonMaskSpec G)
    (v : V) (b : spec.BitIdx → Bool) :
    rowChar spec v b * rowChar spec v b = 1 := by
  unfold rowChar
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one; intro i _
  by_cases h : spec.bitRead v i = true
  · rw [ite_eq_left h, wchi_mul_self]
  · rw [ite_eq_right h, one_mul]

lemma abs_rowChar {G : SemiMarkovianGraph V U} (spec : CommonMaskSpec G)
    (v : V) (b : spec.BitIdx → Bool) :
    |rowChar spec v b| = 1 := by
  unfold rowChar
  rw [Finset.abs_prod]
  apply Finset.prod_eq_one; intro i _
  by_cases h : spec.bitRead v i = true
  · rw [ite_eq_left h, abs_wchi]
  · rw [ite_eq_right h, abs_one]

lemma rowChar_flip_of_read {G : SemiMarkovianGraph V U} (spec : CommonMaskSpec G)
    (v : V) (i₀ : spec.BitIdx) (b : spec.BitIdx → Bool)
    (hread : spec.bitRead v i₀ = true) :
    rowChar spec v (Function.update b i₀ (!(b i₀))) = - rowChar spec v b := by
  unfold rowChar
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  rw [ite_eq_left hread, ite_eq_left hread, Function.update_self, wchi_not]
  have hrest :
      ∏ i ∈ Finset.univ.erase i₀,
        (if spec.bitRead v i = true then wchi (Function.update b i₀ (!(b i₀)) i) else 1) =
      ∏ i ∈ Finset.univ.erase i₀,
        (if spec.bitRead v i = true then wchi (b i) else 1) := by
    apply Finset.prod_congr rfl; intro i hi
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [hrest, neg_mul]

lemma rowChar_flip_of_not_read {G : SemiMarkovianGraph V U} (spec : CommonMaskSpec G)
    (v : V) (i₀ : spec.BitIdx) (b : spec.BitIdx → Bool)
    (hnot : spec.bitRead v i₀ ≠ true) :
    rowChar spec v (Function.update b i₀ (!(b i₀))) = rowChar spec v b := by
  unfold rowChar
  apply Finset.prod_congr rfl; intro i _
  by_cases hi : i = i₀
  · subst hi; rw [ite_eq_right hnot, ite_eq_right hnot]
  · rw [Function.update_of_ne hi]

/-- Common-mask Walsh character `ψ_B(b) = ∏_{v ∈ B} rowChar spec v b` for a row subset `B ⊆ V`. -/
def commonMaskChar {G : SemiMarkovianGraph V U} (spec : CommonMaskSpec G)
    (B : Finset V) (b : spec.BitIdx → Bool) : ℝ :=
  ∏ v ∈ B, rowChar spec v b

lemma commonMaskChar_mul_self {G : SemiMarkovianGraph V U} (spec : CommonMaskSpec G)
    (B : Finset V) (b : spec.BitIdx → Bool) :
    commonMaskChar spec B b * commonMaskChar spec B b = 1 := by
  unfold commonMaskChar
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun v _ => rowChar_mul_self spec v b)

lemma commonMaskChar_mul {G : SemiMarkovianGraph V U} (spec : CommonMaskSpec G)
    (B₁ B₂ : Finset V) (b : spec.BitIdx → Bool) :
    commonMaskChar spec B₁ b * commonMaskChar spec B₂ b =
      commonMaskChar spec ((B₁ \ B₂) ∪ (B₂ \ B₁)) b := by
  unfold commonMaskChar
  have h1 : B₁ = (B₁ \ B₂) ∪ (B₁ ∩ B₂) := by
    ext v; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have h2 : B₂ = (B₂ \ B₁) ∪ (B₁ ∩ B₂) := by
    ext v; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hd1 : Disjoint (B₁ \ B₂) (B₁ ∩ B₂) := by
    rw [Finset.disjoint_left]; intro v ha hb
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mp hb).2
  have hd2 : Disjoint (B₂ \ B₁) (B₁ ∩ B₂) := by
    rw [Finset.disjoint_left]; intro v ha hb
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mp hb).1
  have hd12 : Disjoint (B₁ \ B₂) (B₂ \ B₁) := by
    rw [Finset.disjoint_left]; intro v ha hb
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1
  conv_lhs => arg 1; rw [h1]
  conv_lhs => arg 2; rw [h2]
  rw [Finset.prod_union hd1, Finset.prod_union hd2, Finset.prod_union hd12]
  have hsq : (∏ v ∈ B₁ ∩ B₂, rowChar spec v b) * (∏ v ∈ B₁ ∩ B₂, rowChar spec v b) = 1 :=
    commonMaskChar_mul_self spec (B₁ ∩ B₂) b
  calc ((∏ v ∈ B₁ \ B₂, rowChar spec v b) * (∏ v ∈ B₁ ∩ B₂, rowChar spec v b)) *
        ((∏ v ∈ B₂ \ B₁, rowChar spec v b) * (∏ v ∈ B₁ ∩ B₂, rowChar spec v b))
      = (∏ v ∈ B₁ \ B₂, rowChar spec v b) * (∏ v ∈ B₂ \ B₁, rowChar spec v b) *
        ((∏ v ∈ B₁ ∩ B₂, rowChar spec v b) * (∏ v ∈ B₁ ∩ B₂, rowChar spec v b)) := by ring
    _ = (∏ v ∈ B₁ \ B₂, rowChar spec v b) * (∏ v ∈ B₂ \ B₁, rowChar spec v b) := by
        rw [hsq, mul_one]

/-- Every nonempty row subset `A ⊆ V` has a topologically maximal (sink) vertex `v₀ ∈ A` in `G`;
flipping `spec.ownBit v₀` negates `commonMaskChar spec A`, forcing its sum over all bit
assignments to vanish identically. -/
lemma sum_commonMaskChar_eq_zero_of_nonempty {G : SemiMarkovianGraph V U}
    (spec : CommonMaskSpec G) {A : Finset V} (hA : A.Nonempty) :
    ∑ b : spec.BitIdx → Bool, commonMaskChar spec A b = 0 := by
  rcases G.exists_sink_of_nonempty hA with ⟨v₀, hv₀A, hsink⟩
  let i₀ : spec.BitIdx := spec.ownBit v₀
  let flip : (spec.BitIdx → Bool) ≃ (spec.BitIdx → Bool) :=
    { toFun := fun b => Function.update b i₀ (!(b i₀))
      invFun := fun b => Function.update b i₀ (!(b i₀))
      left_inv := fun b => by
        funext i; dsimp only
        by_cases hi : i = i₀
        · subst hi; rw [Function.update_self, Function.update_self, Bool.not_not]
        · rw [Function.update_of_ne hi, Function.update_of_ne hi]
      right_inv := fun b => by
        funext i; dsimp only
        by_cases hi : i = i₀
        · subst hi; rw [Function.update_self, Function.update_self, Bool.not_not]
        · rw [Function.update_of_ne hi, Function.update_of_ne hi] }
  have hneg : ∀ b : spec.BitIdx → Bool,
      commonMaskChar spec A (flip b) = - commonMaskChar spec A b := by
    intro b
    unfold commonMaskChar
    rw [← Finset.mul_prod_erase A _ hv₀A, ← Finset.mul_prod_erase A _ hv₀A]
    have hv₀_neg : rowChar spec v₀ (flip b) = - rowChar spec v₀ b :=
      rowChar_flip_of_read spec v₀ i₀ b (spec.ownBit_read v₀)
    have hrest : ∏ w ∈ A.erase v₀, rowChar spec w (flip b) =
        ∏ w ∈ A.erase v₀, rowChar spec w b := by
      apply Finset.prod_congr rfl; intro w hw
      have hne : w ≠ v₀ := (Finset.mem_erase.mp hw).1
      have hwA : w ∈ A := (Finset.mem_erase.mp hw).2
      have hnot : spec.bitRead w i₀ ≠ true := fun htr => by
        rcases spec.ownBit_causal w v₀ htr with rfl | hdir
        · exact hne rfl
        · exact hsink w hwA hdir
      exact rowChar_flip_of_not_read spec w i₀ b hnot
    rw [hv₀_neg, hrest, neg_mul]
  have hsum : ∑ b : spec.BitIdx → Bool, commonMaskChar spec A b =
      ∑ b : spec.BitIdx → Bool, (- commonMaskChar spec A b) := by
    rw [← Fintype.sum_equiv flip (fun b => commonMaskChar spec A (flip b))
        (fun b => commonMaskChar spec A b) (fun _ => rfl)]
    exact Finset.sum_congr rfl (fun b _ => hneg b)
  rw [Finset.sum_neg_distrib] at hsum
  linarith

/-- **Exact Orthogonality of Common-Mask Walsh Characters:**
For ALL subsets `B₁, B₂ ⊆ V`, `∑_b ψ_{B₁}(b) ψ_{B₂}(b) = 2^|BitIdx|` if `B₁ = B₂` and `0` otherwise. -/
theorem commonMaskChar_orthogonality {G : SemiMarkovianGraph V U}
    (spec : CommonMaskSpec G) (B₁ B₂ : Finset V) :
    ∑ b : spec.BitIdx → Bool, commonMaskChar spec B₁ b * commonMaskChar spec B₂ b =
      if B₁ = B₂ then (2 : ℝ) ^ Fintype.card spec.BitIdx else 0 := by
  by_cases hEq : B₁ = B₂
  · subst hEq
    rw [ite_eq_left rfl]
    simp_rw [commonMaskChar_mul_self]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  · rw [ite_eq_right hEq]
    simp_rw [commonMaskChar_mul]
    have hne : ((B₁ \ B₂) ∪ (B₂ \ B₁)).Nonempty := by
      by_cases h1 : B₁ ⊆ B₂
      · have h2 : ¬ B₂ ⊆ B₁ := fun h2 => hEq (Finset.Subset.antisymm h1 h2)
        rw [Finset.subset_iff] at h2
        push Not at h2
        rcases h2 with ⟨v, hv2, hv1⟩
        exact ⟨v, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv2, hv1⟩)⟩
      · rw [Finset.subset_iff] at h1
        push Not at h1
        rcases h1 with ⟨v, hv1, hv2⟩
        exact ⟨v, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv1, hv2⟩)⟩
    exact sum_commonMaskChar_eq_zero_of_nonempty spec hne

/-- **Theorem 2.1 (`walsh_characters_distinct`):**
In ANY common-mask Walsh specification on ANY finite acyclic graph `G`, all `2^|V|` subset
characters `B ↦ commonMaskChar spec B` are pairwise distinct (in fact pairwise orthogonal). -/
theorem walsh_characters_distinct {G : SemiMarkovianGraph V U}
    (spec : CommonMaskSpec G) {B₁ B₂ : Finset V} (hneq : B₁ ≠ B₂) :
    commonMaskChar spec B₁ ≠ commonMaskChar spec B₂ := by
  intro heq
  have h0 := commonMaskChar_orthogonality spec B₁ B₂
  rw [ite_eq_right hneq, heq] at h0
  have hpos := commonMaskChar_orthogonality spec B₂ B₂
  rw [ite_eq_left rfl] at hpos
  have hlt : (0 : ℝ) < (2 : ℝ) ^ Fintype.card spec.BitIdx := by positivity
  linarith

/-- Common-mask Walsh expansion on an active scope `S ⊆ V`:
`F_S(b) = ∑_{B ⊆ S} c(B) ψ_B(b)`. -/
def commonMaskEval {G : SemiMarkovianGraph V U} (spec : CommonMaskSpec G)
    (c : Finset V → ℝ) (S : Finset V) (b : spec.BitIdx → Bool) : ℝ :=
  ∑ B ∈ S.powerset, c B * commonMaskChar spec B b

/-- Exact Fourier inversion for a single coefficient `c B` (`B ⊆ S`) from `commonMaskEval spec c S`. -/
theorem commonMask_fourier_coeff {G : SemiMarkovianGraph V U} (spec : CommonMaskSpec G)
    (c : Finset V → ℝ) {S B : Finset V} (hBS : B ⊆ S) :
    c B = ((1 : ℝ) / (2 : ℝ) ^ Fintype.card spec.BitIdx) *
      ∑ b : spec.BitIdx → Bool, commonMaskChar spec B b * commonMaskEval spec c S b := by
  unfold commonMaskEval
  have h1 : (∑ b : spec.BitIdx → Bool,
      commonMaskChar spec B b * ∑ B' ∈ S.powerset, c B' * commonMaskChar spec B' b) =
      ∑ B' ∈ S.powerset,
        c B' * (∑ b : spec.BitIdx → Bool, commonMaskChar spec B b * commonMaskChar spec B' b) := by
    calc (∑ b : spec.BitIdx → Bool,
          commonMaskChar spec B b * ∑ B' ∈ S.powerset, c B' * commonMaskChar spec B' b)
        = ∑ b : spec.BitIdx → Bool, ∑ B' ∈ S.powerset,
            c B' * (commonMaskChar spec B b * commonMaskChar spec B' b) := by
          apply Finset.sum_congr rfl; intro b _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro B' _; ring
      _ = ∑ B' ∈ S.powerset, ∑ b : spec.BitIdx → Bool,
            c B' * (commonMaskChar spec B b * commonMaskChar spec B' b) := Finset.sum_comm
      _ = ∑ B' ∈ S.powerset,
            c B' * (∑ b : spec.BitIdx → Bool, commonMaskChar spec B b * commonMaskChar spec B' b) := by
          apply Finset.sum_congr rfl; intro B' _
          rw [← Finset.mul_sum]
  rw [h1]
  simp_rw [commonMaskChar_orthogonality]
  have hsingle : (∑ B' ∈ S.powerset,
      c B' * (if B = B' then (2 : ℝ) ^ Fintype.card spec.BitIdx else 0)) =
      c B * (2 : ℝ) ^ Fintype.card spec.BitIdx := by
    rw [Finset.sum_eq_single B]
    · rw [ite_eq_left rfl]
    · intro B' _ hne
      rw [ite_eq_right (Ne.symm hne), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_powerset.mpr hBS) hnot
  rw [hsingle]
  have hne2 : ((2 : ℝ) ^ Fintype.card spec.BitIdx) ≠ 0 := by positivity
  rw [show ((1 : ℝ) / (2 : ℝ) ^ Fintype.card spec.BitIdx) *
        (c B * (2 : ℝ) ^ Fintype.card spec.BitIdx) =
      c B * (((2 : ℝ) ^ Fintype.card spec.BitIdx) / ((2 : ℝ) ^ Fintype.card spec.BitIdx)) by ring,
      div_self hne2, mul_one]

/-- **Theorem 2.2 (`commonMask_fourier_reconstruction`):**
For ANY common-mask Walsh specification `spec` on ANY finite DAG `G`, ANY coefficient family `c`,
and ANY subscope `T ⊆ S` (in particular `S = Finset.univ` and `T = Finset.univ \ Y`), the subscope
expansion `commonMaskEval spec c T` is reconstructed **EXACTLY** from `commonMaskEval spec c S` by
Walsh-Fourier projection onto `T.powerset`. -/
theorem commonMask_fourier_reconstruction {G : SemiMarkovianGraph V U}
    (spec : CommonMaskSpec G) (c : Finset V → ℝ) {T S : Finset V} (hTS : T ⊆ S)
    (b : spec.BitIdx → Bool) :
    commonMaskEval spec c T b =
      ∑ B ∈ T.powerset, commonMaskChar spec B b *
        (((1 : ℝ) / (2 : ℝ) ^ Fintype.card spec.BitIdx) *
          ∑ b' : spec.BitIdx → Bool, commonMaskChar spec B b' * commonMaskEval spec c S b') := by
  conv_lhs => unfold commonMaskEval
  apply Finset.sum_congr rfl; intro B hB
  rw [← commonMask_fourier_coeff spec c ((Finset.mem_powerset.mp hB).trans hTS), mul_comm]

/-! #### Vertex-Localized Common-Mask Walsh Lift Models (`CommonMaskLiftSpec`, `CommonMaskModel`) -/

/-- Vertex-localized common-mask Walsh lift architecture on `G`: each vertex `v : V` stores local
bits `LocalBit v → Bool` with at least one dedicated own bit `ownLocal v : LocalBit v`, and its
row character reads `⟨v, ownLocal v⟩` plus any subset of bits stored at `v` and direct parents
`w` (`G.dir w v`). -/
structure CommonMaskLiftSpec (G : SemiMarkovianGraph V U) where
  LocalBit : V → Type
  finLocal : ∀ v, Fintype (LocalBit v)
  decLocal : ∀ v, DecidableEq (LocalBit v)
  ownLocal : ∀ v : V, LocalBit v
  readBit : V → (Σ w : V, LocalBit w) → Bool
  ownLocal_read : ∀ v : V, readBit v ⟨v, ownLocal v⟩ = true
  readBit_local : ∀ v : V, ∀ i : (Σ w : V, LocalBit w),
    readBit v i = true → i.1 = v ∨ G.dir i.1 v

attribute [instance] CommonMaskLiftSpec.finLocal CommonMaskLiftSpec.decLocal

/-- Underlying `CommonMaskSpec G` of a vertex-localized `CommonMaskLiftSpec G`. -/
def CommonMaskLiftSpec.toCommonMaskSpec {G : SemiMarkovianGraph V U}
    (L : CommonMaskLiftSpec G) : CommonMaskSpec G where
  BitIdx := Σ w : V, L.LocalBit w
  finBit := inferInstance
  decBit := inferInstance
  bitRead := L.readBit
  ownBit v := ⟨v, L.ownLocal v⟩
  ownBit_read := L.ownLocal_read
  ownBit_causal u v h := (L.readBit_local u ⟨v, L.ownLocal v⟩ h).imp Eq.symm id

/-- Lifted observation domain `Dom v := I.Dom v × (L.LocalBit v → Bool)`. -/
def commonMaskDom {G : SemiMarkovianGraph V U} (L : CommonMaskLiftSpec G)
    (I : ObsDomain V) : ObsDomain V where
  Dom v := I.Dom v × (L.LocalBit v → Bool)
  fin _ := inferInstance
  dec _ := inferInstance
  nonempty v := ⟨(Classical.arbitrary (I.Dom v), fun _ => false)⟩

/-- Project payload assignment from a common-mask lifted observation. -/
def projPay {G : SemiMarkovianGraph V U} {L : CommonMaskLiftSpec G} {I : ObsDomain V}
    (o : ObsAssign (commonMaskDom L I)) : ObsAssign I :=
  fun v => (o v).1

/-- Project global bit-register assignment from a common-mask lifted observation. -/
def projBits {G : SemiMarkovianGraph V U} {L : CommonMaskLiftSpec G} {I : ObsDomain V}
    (o : ObsAssign (commonMaskDom L I)) : L.toCommonMaskSpec.BitIdx → Bool :=
  fun i => (o i.1).2 i.2

/-- Reassemble a lifted observation from payload `x` and global bit-register assignment `b`. -/
def combinePayBits {G : SemiMarkovianGraph V U} {L : CommonMaskLiftSpec G} {I : ObsDomain V}
    (x : ObsAssign I) (b : L.toCommonMaskSpec.BitIdx → Bool) :
    ObsAssign (commonMaskDom L I) :=
  fun v => (x v, fun k => b ⟨v, k⟩)

/-- A **Common-Mask Walsh Lift Model** on `G` with bit architecture `L` and payload domain `I`:
each observed vertex `v` has kernel `pV v o l = 1 / |Dom v| + rowChar L v (projBits o) * δ v (projPay o) l`
with arbitrary latent confounders `DomU, pU` and arbitrary Markov-local perturbation `δ` bounded by
`1 / |Dom v|`. -/
structure CommonMaskModel (G : SemiMarkovianGraph V U)
    (L : CommonMaskLiftSpec G) (I : ObsDomain V) where
  DomU : U → Type
  finU : ∀ u, Fintype (DomU u)
  decU : ∀ u, DecidableEq (DomU u)
  nonemptyU : ∀ u, Nonempty (DomU u)
  pU : ∀ u : U, DomU u → ℝ
  pU_nonneg : ∀ u x, 0 ≤ pU u x
  pU_sum_one : ∀ u, ∑ x : DomU u, pU u x = 1
  δ : V → ObsAssign I → (∀ u : U, DomU u) → ℝ
  δ_local : ∀ v x₁ x₂ l₁ l₂,
    x₁ v = x₂ v →
    (∀ w, G.dir w v → x₁ w = x₂ w) →
    (∀ u, G.uHasChild u v → l₁ u = l₂ u) →
    δ v x₁ l₁ = δ v x₂ l₂
  δ_bound : ∀ v x l, |δ v x l| < 1 / (Fintype.card ((commonMaskDom L I).Dom v) : ℝ)

attribute [instance] CommonMaskModel.finU CommonMaskModel.decU CommonMaskModel.nonemptyU

/-- Realize a `CommonMaskModel` as a valid `CausalModel G (commonMaskDom L I)`. -/
noncomputable def CommonMaskModel.toCausalModel {G : SemiMarkovianGraph V U}
    {L : CommonMaskLiftSpec G} {I : ObsDomain V}
    (M : CommonMaskModel G L I) : CausalModel G (commonMaskDom L I) where
  DomU := M.DomU
  finU := M.finU
  decU := M.decU
  nonemptyU := M.nonemptyU
  pU := M.pU
  pU_nonneg := M.pU_nonneg
  pU_sum_one := M.pU_sum_one
  pV v o l :=
    1 / (Fintype.card ((commonMaskDom L I).Dom v) : ℝ) +
      rowChar L.toCommonMaskSpec v (projBits o) * M.δ v (projPay o) l
  pV_nonneg v o l := by
    have habs : |rowChar L.toCommonMaskSpec v (projBits o) * M.δ v (projPay o) l| <
        1 / (Fintype.card ((commonMaskDom L I).Dom v) : ℝ) := by
      rw [abs_mul, abs_rowChar, one_mul]
      exact M.δ_bound v (projPay o) l
    linarith [(abs_lt.mp habs).1]
  pV_local v o₁ o₂ l₁ l₂ hv hpa hlat := by
    have hδ := M.δ_local v (projPay o₁) (projPay o₂) l₁ l₂
      (congrArg Prod.fst hv) (fun w hw => congrArg Prod.fst (hpa w hw)) hlat
    have hch : rowChar L.toCommonMaskSpec v (projBits o₁) =
        rowChar L.toCommonMaskSpec v (projBits o₂) := by
      unfold rowChar
      apply Finset.prod_congr rfl; intro i _
      by_cases hr : L.toCommonMaskSpec.bitRead v i = true
      · rw [ite_eq_left hr, ite_eq_left hr]
        rcases L.readBit_local v i hr with hEq | hdir
        · have ho : o₁ i.1 = o₂ i.1 := hEq ▸ hv
          simp only [projBits, ho]
        · have ho : o₁ i.1 = o₂ i.1 := hpa i.1 hdir
          simp only [projBits, ho]
      · rw [ite_eq_right hr, ite_eq_right hr]
    rw [hch, hδ]
  pV_sum_one v o l := by
    rw [Finset.sum_add_distrib]
    have hcard_pos : (0 : ℝ) < (Fintype.card ((commonMaskDom L I).Dom v) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hcard_ne : (Fintype.card ((commonMaskDom L I).Dom v) : ℝ) ≠ 0 := ne_of_gt hcard_pos
    have h1 : ∑ _val : (commonMaskDom L I).Dom v,
        (1 / (Fintype.card ((commonMaskDom L I).Dom v) : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        show (Fintype.card ((commonMaskDom L I).Dom v) : ℝ) *
            (1 / (Fintype.card ((commonMaskDom L I).Dom v) : ℝ)) =
            (Fintype.card ((commonMaskDom L I).Dom v) : ℝ) /
            (Fintype.card ((commonMaskDom L I).Dom v) : ℝ) by ring,
        div_self hcard_ne]
    have h2 : ∑ val : (commonMaskDom L I).Dom v,
        rowChar L.toCommonMaskSpec v (projBits (Function.update o v val)) *
          M.δ v (projPay (Function.update o v val)) l = 0 := by
      change ∑ val : I.Dom v × (L.LocalBit v → Bool),
        rowChar L.toCommonMaskSpec v (projBits (Function.update o v val)) *
          M.δ v (projPay (Function.update o v val)) l = 0
      rw [Fintype.sum_prod_type]
      apply Finset.sum_eq_zero; intro x_v _
      have hpay : ∀ bits_v : L.LocalBit v → Bool,
          projPay (Function.update o v ((x_v, bits_v) : (commonMaskDom L I).Dom v)) =
            Function.update (projPay o) v x_v := by
        intro bits_v; funext w
        by_cases hw : w = v
        · subst hw
          have hs : Function.update o w ((x_v, bits_v) : (commonMaskDom L I).Dom w) w =
              (x_v, bits_v) := Function.update_self w _ o
          rw [projPay, hs, Function.update_self]
        · have hn : Function.update o v ((x_v, bits_v) : (commonMaskDom L I).Dom v) w = o w :=
            Function.update_of_ne hw _ o
          rw [projPay, hn, Function.update_of_ne hw]; rfl
      simp_rw [hpay, ← Finset.sum_mul]
      have hzero : ∑ bits_v : L.LocalBit v → Bool,
          rowChar L.toCommonMaskSpec v
            (projBits (Function.update o v ((x_v, bits_v) : (commonMaskDom L I).Dom v))) = 0 := by
        let k₀ : L.LocalBit v := L.ownLocal v
        let flipL : (L.LocalBit v → Bool) ≃ (L.LocalBit v → Bool) :=
          { toFun := fun f => Function.update f k₀ (!(f k₀))
            invFun := fun f => Function.update f k₀ (!(f k₀))
            left_inv := fun f => by
              funext k; dsimp only
              by_cases hk : k = k₀
              · subst hk; rw [Function.update_self, Function.update_self, Bool.not_not]
              · rw [Function.update_of_ne hk, Function.update_of_ne hk]
            right_inv := fun f => by
              funext k; dsimp only
              by_cases hk : k = k₀
              · subst hk; rw [Function.update_self, Function.update_self, Bool.not_not]
              · rw [Function.update_of_ne hk, Function.update_of_ne hk] }
        have hneg : ∀ bits_v : L.LocalBit v → Bool,
            rowChar L.toCommonMaskSpec v
              (projBits (Function.update o v ((x_v, flipL bits_v) : (commonMaskDom L I).Dom v))) =
            - rowChar L.toCommonMaskSpec v
              (projBits (Function.update o v ((x_v, bits_v) : (commonMaskDom L I).Dom v))) := by
          intro bits_v
          have hpb :
              projBits (Function.update o v ((x_v, flipL bits_v) : (commonMaskDom L I).Dom v)) =
              Function.update
                (projBits (Function.update o v ((x_v, bits_v) : (commonMaskDom L I).Dom v)))
                ⟨v, k₀⟩
                (!(projBits (Function.update o v ((x_v, bits_v) : (commonMaskDom L I).Dom v))
                  ⟨v, k₀⟩)) := by
            funext i
            rcases i with ⟨w, k⟩
            by_cases hw : w = v
            · subst w
              by_cases hk : k = k₀
              · subst k
                dsimp only [projBits, flipL, Equiv.coe_fn_mk, Function.update]
                simp
                rfl
              · have hne_sig : (⟨v, k⟩ : Σ w : V, L.LocalBit w) ≠ ⟨v, k₀⟩ := fun h =>
                  hk (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
                dsimp only [projBits, flipL, Equiv.coe_fn_mk, Function.update]
                simp [hk]
                exact fun h => absurd h hne_sig
            · have hne_sig : (⟨w, k⟩ : Σ w : V, L.LocalBit w) ≠ ⟨v, k₀⟩ := fun h =>
                hw (Sigma.mk.inj_iff.mp h).1
              dsimp only [projBits, Function.update]
              simp [hw]
              exact fun h => absurd h hne_sig
          rw [hpb]
          exact rowChar_flip_of_read L.toCommonMaskSpec v ⟨v, k₀⟩ _ (L.ownLocal_read v)
        have hsum := Fintype.sum_equiv flipL
          (fun bits_v => rowChar L.toCommonMaskSpec v
            (projBits (Function.update o v ((x_v, flipL bits_v) : (commonMaskDom L I).Dom v))))
          (fun bits_v => rowChar L.toCommonMaskSpec v
            (projBits (Function.update o v ((x_v, bits_v) : (commonMaskDom L I).Dom v))))
          (fun _ => rfl)
        simp_rw [hneg] at hsum
        rw [Finset.sum_neg_distrib] at hsum
        linarith
      rw [hzero, zero_mul]
    rw [h1, h2, add_zero]

lemma CommonMaskModel.isPositive {G : SemiMarkovianGraph V U}
    {L : CommonMaskLiftSpec G} {I : ObsDomain V}
    (M : CommonMaskModel G L I) (hpU : ∀ u x, 0 < M.pU u x) :
    M.toCausalModel.IsPositive := by
  refine TCGoal2AClosureAndSingletonSep.isPositive_of_pos hpU (fun v o l => ?_)
  show 0 < 1 / (Fintype.card ((commonMaskDom L I).Dom v) : ℝ) +
      rowChar L.toCommonMaskSpec v (projBits o) * M.δ v (projPay o) l
  have habs : |rowChar L.toCommonMaskSpec v (projBits o) * M.δ v (projPay o) l| <
      1 / (Fintype.card ((commonMaskDom L I).Dom v) : ℝ) := by
    rw [abs_mul, abs_rowChar, one_mul]
    exact M.δ_bound v (projPay o) l
  linarith [(abs_lt.mp habs).1]

/-- Scope-independent latent-integrated perturbation coefficient `c_M(x, B)` for a
`CommonMaskModel`. -/
noncomputable def CommonMaskModel.pertCoeff {G : SemiMarkovianGraph V U}
    {L : CommonMaskLiftSpec G} {I : ObsDomain V}
    (M : CommonMaskModel G L I) (x : ObsAssign I) (B : Finset V) : ℝ :=
  ∑ l : (∀ u : U, M.DomU u),
    (∏ v ∈ B, (Fintype.card ((commonMaskDom L I).Dom v) : ℝ) * M.δ v x l) *
    (∏ u : U, M.pU u (l u))

/-- Exact Walsh-Fourier expansion of `M.toCausalModel.Q S o` for EVERY scope `S ⊆ V`. -/
lemma CommonMaskModel.Q_eq_commonMaskEval {G : SemiMarkovianGraph V U}
    {L : CommonMaskLiftSpec G} {I : ObsDomain V}
    (M : CommonMaskModel G L I) (S : Finset V) (o : ObsAssign (commonMaskDom L I)) :
    M.toCausalModel.Q S o =
      (∏ v ∈ S, (1 / (Fintype.card ((commonMaskDom L I).Dom v) : ℝ))) *
        commonMaskEval L.toCommonMaskSpec (M.pertCoeff (projPay o)) S (projBits o) := by
  unfold CausalModel.Q CommonMaskModel.toCausalModel commonMaskEval CommonMaskModel.pertCoeff
  have hprod : ∀ l : (∀ u : U, M.DomU u),
      (∏ v ∈ S,
        (1 / (Fintype.card ((commonMaskDom L I).Dom v) : ℝ) +
          rowChar L.toCommonMaskSpec v (projBits o) * M.δ v (projPay o) l)) =
      (∏ v ∈ S, (1 / (Fintype.card ((commonMaskDom L I).Dom v) : ℝ))) *
        ∑ B ∈ S.powerset,
          (∏ v ∈ B, (Fintype.card ((commonMaskDom L I).Dom v) : ℝ) * M.δ v (projPay o) l) *
          commonMaskChar L.toCommonMaskSpec B (projBits o) := by
    intro l
    have hfac : ∀ v ∈ S,
        1 / (Fintype.card ((commonMaskDom L I).Dom v) : ℝ) +
          rowChar L.toCommonMaskSpec v (projBits o) * M.δ v (projPay o) l =
        (1 / (Fintype.card ((commonMaskDom L I).Dom v) : ℝ)) *
          ((Fintype.card ((commonMaskDom L I).Dom v) : ℝ) * M.δ v (projPay o) l *
            rowChar L.toCommonMaskSpec v (projBits o) + 1) := by
      intro v _
      have hne : (Fintype.card ((commonMaskDom L I).Dom v) : ℝ) ≠ 0 :=
        ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
      have hmul : (1 / (Fintype.card ((commonMaskDom L I).Dom v) : ℝ)) *
          (Fintype.card ((commonMaskDom L I).Dom v) : ℝ) = 1 := one_div_mul_cancel hne
      calc 1 / (Fintype.card ((commonMaskDom L I).Dom v) : ℝ) +
            rowChar L.toCommonMaskSpec v (projBits o) * M.δ v (projPay o) l
          = 1 / (Fintype.card ((commonMaskDom L I).Dom v) : ℝ) +
            1 * (M.δ v (projPay o) l * rowChar L.toCommonMaskSpec v (projBits o)) := by ring
        _ = 1 / (Fintype.card ((commonMaskDom L I).Dom v) : ℝ) +
            ((1 / (Fintype.card ((commonMaskDom L I).Dom v) : ℝ)) *
              (Fintype.card ((commonMaskDom L I).Dom v) : ℝ)) *
              (M.δ v (projPay o) l * rowChar L.toCommonMaskSpec v (projBits o)) := by rw [hmul]
        _ = (1 / (Fintype.card ((commonMaskDom L I).Dom v) : ℝ)) *
            ((Fintype.card ((commonMaskDom L I).Dom v) : ℝ) * M.δ v (projPay o) l *
              rowChar L.toCommonMaskSpec v (projBits o) + 1) := by ring
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_add]
    apply Finset.sum_congr rfl; intro B _
    rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib]
    rfl
  simp_rw [hprod]
  calc (∑ l : (∀ u : U, M.DomU u),
        ((∏ v ∈ S, 1 / (Fintype.card ((commonMaskDom L I).Dom v) : ℝ)) *
          ∑ B ∈ S.powerset,
            (∏ v ∈ B, (Fintype.card ((commonMaskDom L I).Dom v) : ℝ) * M.δ v (projPay o) l) *
              commonMaskChar L.toCommonMaskSpec B (projBits o)) *
          (∏ u : U, M.pU u (l u)))
      = (∏ v ∈ S, 1 / (Fintype.card ((commonMaskDom L I).Dom v) : ℝ)) *
        ∑ l : (∀ u : U, M.DomU u),
          ∑ B ∈ S.powerset,
            ((∏ v ∈ B, (Fintype.card ((commonMaskDom L I).Dom v) : ℝ) * M.δ v (projPay o) l) *
              (∏ u : U, M.pU u (l u))) *
              commonMaskChar L.toCommonMaskSpec B (projBits o) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro l _
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl; intro B _; ring
    _ = (∏ v ∈ S, 1 / (Fintype.card ((commonMaskDom L I).Dom v) : ℝ)) *
        ∑ B ∈ S.powerset,
          (∑ l : (∀ u : U, M.DomU u),
            (∏ v ∈ B, (Fintype.card ((commonMaskDom L I).Dom v) : ℝ) * M.δ v (projPay o) l) *
              (∏ u : U, M.pU u (l u))) *
            commonMaskChar L.toCommonMaskSpec B (projBits o) := by
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro B _
        rw [← Finset.sum_mul]

/-- Subscope collapse under a common-mask lift: agreement on `Q S` forces agreement on `Q T`
for **EVERY** subscope `T ⊆ S`. -/
theorem commonMask_subscope_Q_eq_of_Q_eq {G : SemiMarkovianGraph V U}
    {L : CommonMaskLiftSpec G} {I : ObsDomain V}
    (M₁ M₂ : CommonMaskModel G L I) {T S : Finset V} (hTS : T ⊆ S)
    (hQ : ∀ o, M₁.toCausalModel.Q S o = M₂.toCausalModel.Q S o) :
    ∀ o, M₁.toCausalModel.Q T o = M₂.toCausalModel.Q T o := by
  have hpref_pos : 0 < ∏ v ∈ S, (1 / (Fintype.card ((commonMaskDom L I).Dom v) : ℝ)) :=
    Finset.prod_pos (fun v _ => one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
  have hpref_ne : (∏ v ∈ S, (1 / (Fintype.card ((commonMaskDom L I).Dom v) : ℝ))) ≠ 0 :=
    ne_of_gt hpref_pos
  have hevalS : ∀ (x : ObsAssign I) (b : L.toCommonMaskSpec.BitIdx → Bool),
      commonMaskEval L.toCommonMaskSpec (M₁.pertCoeff x) S b =
      commonMaskEval L.toCommonMaskSpec (M₂.pertCoeff x) S b := by
    intro x b
    have ho := hQ (combinePayBits x b)
    rw [M₁.Q_eq_commonMaskEval S (combinePayBits x b),
        M₂.Q_eq_commonMaskEval S (combinePayBits x b)] at ho
    have hp : projPay (combinePayBits (L := L) x b) = x := rfl
    have hb : projBits (combinePayBits (L := L) x b) = b := funext fun ⟨_, _⟩ => rfl
    rw [hp, hb] at ho
    exact mul_left_cancel₀ hpref_ne ho
  intro o
  rw [M₁.Q_eq_commonMaskEval T o, M₂.Q_eq_commonMaskEval T o]
  congr 1
  rw [commonMask_fourier_reconstruction L.toCommonMaskSpec (M₁.pertCoeff (projPay o)) hTS,
      commonMask_fourier_reconstruction L.toCommonMaskSpec (M₂.pertCoeff (projPay o)) hTS]
  apply Finset.sum_congr rfl; intro B _
  congr 1
  congr 1
  apply Finset.sum_congr rfl; intro b' _
  rw [hevalS (projPay o) b']

/-- **Theorem 2.3 (`commonMask_obs_eq_implies_interventional_eq`):**
Any two common-mask Walsh lifts sharing the same mask `L` on ANY finite semi-Markovian DAG `G`
that agree on the observational distribution `Pobs` MUST agree identically on **EVERY**
interventional query `QXY X Y` (`∀ X Y : Finset V`). -/
theorem commonMask_obs_eq_implies_interventional_eq {G : SemiMarkovianGraph V U}
    {L : CommonMaskLiftSpec G} {I : ObsDomain V}
    (M₁ M₂ : CommonMaskModel G L I)
    (hobs : ∀ o, M₁.toCausalModel.Pobs o = M₂.toCausalModel.Pobs o)
    (X Y : Finset V) (o : ObsAssign (commonMaskDom L I)) :
    M₁.toCausalModel.QXY X Y o = M₂.toCausalModel.QXY X Y o := by
  have hQ : ∀ o', M₁.toCausalModel.Q (Finset.univ \ Y) o' =
      M₂.toCausalModel.Q (Finset.univ \ Y) o' :=
    commonMask_subscope_Q_eq_of_Q_eq M₁ M₂ (Finset.subset_univ _) hobs
  unfold CausalModel.QXY
  exact Finset.sum_congr rfl (fun o' _ => hQ o')

end CommonMaskFourier

/-- The universal edge-bit carrier of `TCUniversalWalshLift` (`#76`) is an instance of
`CommonMaskLiftSpec G` on every finite Markovian DAG `G`. -/
noncomputable def universalEdgeBitLiftSpec {V : Type} [Fintype V] [DecidableEq V]
    (G : SemiMarkovianGraph V Empty) : CommonMaskLiftSpec G where
  LocalBit v := VertexBit G v
  finLocal _ := inferInstance
  decLocal _ := inferInstance
  ownLocal v := Classical.choice (vertexBit_nonempty G v)
  readBit v i :=
    match i.2 with
    | Sum.inl c => decide (i.1 = v ∨ c.1 = v)
    | Sum.inr _ => decide (i.1 = v)
  ownLocal_read v := by
    dsimp only
    generalize Classical.choice (vertexBit_nonempty G v) = b
    cases b <;> simp
  readBit_local v i hr := by
    rcases i with ⟨w, b⟩
    cases b with
    | inl c =>
      simp only [decide_eq_true_eq] at hr
      rcases hr with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr c.2
    | inr _ =>
      simp only [decide_eq_true_eq] at hr
      exact Or.inl hr

/-! ### 2b. Concrete 4-Node Proper Partial-Premise Counterexample (`walshObsGraph`) -/

/-- 4-node semi-Markovian ADMG on `Fin 4` (`0 = B`, `1 = Y`, `2 = A`, `3 = L`):
directed edges `B → A`, `Y → A`, `A → L` (`0 → 2, 1 → 2, 2 → 3`) and
bidirected edges `B ↔ Y`, `Y ↔ A` (`u₀ = (0, 1)`, `u₁ = (1, 2)`). -/
def walshObsGraph : SemiMarkovianGraph (Fin 4) (Fin 2) where
  dir x y := (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3)
  decDir x y := inferInstance
  uChild₁ u := match u with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1
  uChild₂ u := match u with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2
  uChild_ne u := by fin_cases u <;> decide
  acyclic v h := by
    have hlt : ∀ a b : Fin 4,
        Relation.TransGen
          (fun x y : Fin 4 => (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3)) a b →
        a.val < b.val := by
      intro a b hab
      induction hab with
      | single h1 => rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ h2 ih => rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact lt_irrefl v.val (hlt v v h)

/-- Proper partial-scope premise set `{P(B, Y, A), P(A | do(B))}` on `walshObsGraph`
(leaf `3 = L` is marginalized out of the first premise). -/
def walshObsPrem : Finset (Finset (Fin 4) × Finset (Fin 4)) :=
  {({0, 1, 2}, ∅), ({2}, {0})}

private noncomputable def walshObsPV (s : Bool) (v : Fin 4) (o : ObsAssign (binObsDom (Fin 4)))
    (l : ∀ _ : Fin 2, Bool) : ℝ :=
  match v.val with
  | 0 => (1 : ℝ) / 2 + (1 / 3) * wchi (o 0) * wchi (l 0)
  | 1 => (1 : ℝ) / 2 + (1 / 3) * wchi (o 1) * wchi (l 0) * wchi (l 1)
  | 2 =>
      (1 : ℝ) / 2 +
        (if s then (1 : ℝ) else -1) *
          ((1 / 8) * wchi (o 2) * wchi (o 1) -
            (9 / 32) * wchi (o 2) * wchi (o 0) * wchi (l 1))
  | _ => (1 : ℝ) / 2

private lemma walshObsPV_0 (s : Bool) (o : ObsAssign (binObsDom (Fin 4)))
    (l : ∀ _ : Fin 2, Bool) :
    walshObsPV s 0 o l = (1 : ℝ) / 2 + (1 / 3) * wchi (o 0) * wchi (l 0) := rfl

private lemma walshObsPV_1 (s : Bool) (o : ObsAssign (binObsDom (Fin 4)))
    (l : ∀ _ : Fin 2, Bool) :
    walshObsPV s 1 o l = (1 : ℝ) / 2 + (1 / 3) * wchi (o 1) * wchi (l 0) * wchi (l 1) := rfl

private lemma walshObsPV_2 (s : Bool) (o : ObsAssign (binObsDom (Fin 4)))
    (l : ∀ _ : Fin 2, Bool) :
    walshObsPV s 2 o l =
      (1 : ℝ) / 2 +
        (if s then (1 : ℝ) else -1) *
          ((1 / 8) * wchi (o 2) * wchi (o 1) -
            (9 / 32) * wchi (o 2) * wchi (o 0) * wchi (l 1)) := rfl

private lemma walshObsPV_3 (s : Bool) (o : ObsAssign (binObsDom (Fin 4)))
    (l : ∀ _ : Fin 2, Bool) :
    walshObsPV s 3 o l = (1 : ℝ) / 2 := rfl

private lemma walshObsPV_pos (s : Bool) (v : Fin 4) (o : ObsAssign (binObsDom (Fin 4)))
    (l : ∀ _ : Fin 2, Bool) : 0 < walshObsPV s v o l := by
  fin_cases v
  · change 0 < walshObsPV s 0 o l
    rw [walshObsPV_0]
    have habs : |(1 / 3 : ℝ) * wchi (o 0) * wchi (l 0)| = 1 / 3 := by
      rw [abs_mul, abs_mul, abs_wchi, abs_wchi, mul_one, mul_one, abs_of_pos (by norm_num)]
    linarith [(abs_le.mp (le_of_eq habs)).1]
  · change 0 < walshObsPV s 1 o l
    rw [walshObsPV_1]
    have habs : |(1 / 3 : ℝ) * wchi (o 1) * wchi (l 0) * wchi (l 1)| = 1 / 3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_wchi, abs_wchi, abs_wchi, mul_one, mul_one, mul_one,
        abs_of_pos (by norm_num)]
    linarith [(abs_le.mp (le_of_eq habs)).1]
  · change 0 < walshObsPV s 2 o l
    rw [walshObsPV_2]
    have h1 : |(1 / 8 : ℝ) * wchi (o 2) * wchi (o 1)| = 1 / 8 := by
      rw [abs_mul, abs_mul, abs_wchi, abs_wchi, mul_one, mul_one, abs_of_pos (by norm_num)]
    have h2 : |(9 / 32 : ℝ) * wchi (o 2) * wchi (o 0) * wchi (l 1)| = 9 / 32 := by
      rw [abs_mul, abs_mul, abs_mul, abs_wchi, abs_wchi, abs_wchi, mul_one, mul_one, mul_one,
        abs_of_pos (by norm_num)]
    have hb1 := abs_le.mp (le_of_eq h1)
    have hb2 := abs_le.mp (le_of_eq h2)
    cases s
    · rw [show (if false then (1 : ℝ) else -1) = -1 from rfl]; linarith
    · rw [show (if true then (1 : ℝ) else -1) = 1 from rfl]; linarith
  · change 0 < walshObsPV s 3 o l
    rw [walshObsPV_3]; norm_num

private lemma walshObsPV_local (s : Bool) (v : Fin 4)
    (o₁ o₂ : ObsAssign (binObsDom (Fin 4))) (l₁ l₂ : ∀ _ : Fin 2, Bool)
    (hv : o₁ v = o₂ v)
    (hdir : ∀ w, walshObsGraph.dir w v → o₁ w = o₂ w)
    (hlat : ∀ u, walshObsGraph.uHasChild u v → l₁ u = l₂ u) :
    walshObsPV s v o₁ l₁ = walshObsPV s v o₂ l₂ := by
  fin_cases v
  · change walshObsPV s 0 o₁ l₁ = walshObsPV s 0 o₂ l₂
    rw [walshObsPV_0, walshObsPV_0]
    have hv0 : o₁ 0 = o₂ 0 := hv
    have hl0 : l₁ 0 = l₂ 0 := hlat 0 (Or.inl rfl)
    rw [hv0, hl0]
  · change walshObsPV s 1 o₁ l₁ = walshObsPV s 1 o₂ l₂
    rw [walshObsPV_1, walshObsPV_1]
    have hv1 : o₁ 1 = o₂ 1 := hv
    have hl0 : l₁ 0 = l₂ 0 := hlat 0 (Or.inr rfl)
    have hl1 : l₁ 1 = l₂ 1 := hlat 1 (Or.inl rfl)
    rw [hv1, hl0, hl1]
  · change walshObsPV s 2 o₁ l₁ = walshObsPV s 2 o₂ l₂
    rw [walshObsPV_2, walshObsPV_2]
    have hv2 : o₁ 2 = o₂ 2 := hv
    have ho0 : o₁ 0 = o₂ 0 := hdir 0 (Or.inl ⟨rfl, rfl⟩)
    have ho1 : o₁ 1 = o₂ 1 := hdir 1 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have hl1 : l₁ 1 = l₂ 1 := hlat 1 (Or.inr rfl)
    rw [hv2, ho0, ho1, hl1]
  · change walshObsPV s 3 o₁ l₁ = walshObsPV s 3 o₂ l₂
    rw [walshObsPV_3, walshObsPV_3]

private lemma walshObsPV_sum_one (s : Bool) (v : Fin 4)
    (o : ObsAssign (binObsDom (Fin 4))) (l : ∀ _ : Fin 2, Bool) :
    ∑ val : (binObsDom (Fin 4)).Dom v, walshObsPV s v (Function.update o v val) l = 1 := by
  fin_cases v
  · change ∑ val : Bool, walshObsPV s 0 (Function.update o 0 val) l = 1
    rw [Fintype.sum_bool, walshObsPV_0, walshObsPV_0]
    have hf0 : Function.update o 0 false 0 = (false : Bool) := Function.update_self 0 false o
    have ht0 : Function.update o 0 true 0 = (true : Bool) := Function.update_self 0 true o
    rw [hf0, ht0, show wchi false = 1 from rfl, show wchi true = -1 from rfl]
    ring
  · change ∑ val : Bool, walshObsPV s 1 (Function.update o 1 val) l = 1
    rw [Fintype.sum_bool, walshObsPV_1, walshObsPV_1]
    have hf1 : Function.update o 1 false 1 = (false : Bool) := Function.update_self 1 false o
    have ht1 : Function.update o 1 true 1 = (true : Bool) := Function.update_self 1 true o
    rw [hf1, ht1, show wchi false = 1 from rfl, show wchi true = -1 from rfl]
    ring
  · change ∑ val : Bool, walshObsPV s 2 (Function.update o 2 val) l = 1
    rw [Fintype.sum_bool, walshObsPV_2, walshObsPV_2]
    have hf2 : Function.update o 2 false 2 = (false : Bool) := Function.update_self 2 false o
    have ht2 : Function.update o 2 true 2 = (true : Bool) := Function.update_self 2 true o
    have hf0 : Function.update o 2 false 0 = o 0 :=
      Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2) false o
    have ht0 : Function.update o 2 true 0 = o 0 :=
      Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2) true o
    have hf1 : Function.update o 2 false 1 = o 1 :=
      Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2) false o
    have ht1 : Function.update o 2 true 1 = o 1 :=
      Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2) true o
    rw [hf2, ht2, hf0, ht0, hf1, ht1, show wchi false = 1 from rfl, show wchi true = -1 from rfl]
    ring
  · change ∑ _val : Bool, walshObsPV s 3 (Function.update o 3 _val) l = 1
    rw [Fintype.sum_bool, walshObsPV_3, walshObsPV_3]; norm_num

private noncomputable def walshObsModel (s : Bool) : CausalModel walshObsGraph (binObsDom (Fin 4)) where
  DomU _ := Bool
  finU _ := inferInstance
  decU _ := inferInstance
  nonemptyU _ := ⟨false⟩
  pU _ _ := (1 : ℝ) / 2
  pU_nonneg _ _ := by norm_num
  pU_sum_one _ := by rw [Fintype.sum_bool]; norm_num
  pV := walshObsPV s
  pV_nonneg v o l := le_of_lt (walshObsPV_pos s v o l)
  pV_local := walshObsPV_local s
  pV_sum_one := walshObsPV_sum_one s

/-- First strictly positive binary SEM on `walshObsGraph` (`P(A=0 | do(Y=0)) = 3/8`). -/
noncomputable def walshObsSEM₁ : CausalModel walshObsGraph (binObsDom (Fin 4)) := walshObsModel false

/-- Second strictly positive binary SEM on `walshObsGraph` (`P(A=0 | do(Y=0)) = 5/8`). -/
noncomputable def walshObsSEM₂ : CausalModel walshObsGraph (binObsDom (Fin 4)) := walshObsModel true

lemma walshObsModel_isPositive (s : Bool) : (walshObsModel s).IsPositive :=
  TCGoal2AClosureAndSingletonSep.isPositive_of_pos
    (fun _ _ => by dsimp only [walshObsModel]; norm_num) (walshObsPV_pos s)

lemma walshObsSEM₁_isPositive : walshObsSEM₁.IsPositive := walshObsModel_isPositive false

lemma walshObsSEM₂_isPositive : walshObsSEM₂.IsPositive := walshObsModel_isPositive true

private def mkLat2 (a b : Bool) : Fin 2 → Bool := fun i =>
  match i.val with
  | 0 => a
  | _ => b

private lemma mkLat2_0 (a b : Bool) : mkLat2 a b 0 = a := rfl

private lemma mkLat2_1 (a b : Bool) : mkLat2 a b 1 = b := rfl

private lemma sum_fin2_bool (f : (Fin 2 → Bool) → ℝ) :
    ∑ l : Fin 2 → Bool, f l =
      f (mkLat2 false false) + f (mkLat2 false true) +
      f (mkLat2 true false) + f (mkLat2 true true) := by
  let e : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun l => (l 0, l 1)
      invFun := fun p => mkLat2 p.1 p.2
      left_inv := fun l => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Fintype.sum_equiv e f (fun p => f (mkLat2 p.1 p.2))
        (fun l => congrArg f (funext fun i => by fin_cases i <;> rfl)),
      Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  ring

private lemma walshObsModel_Q_012 (s : Bool) (o : ObsAssign (binObsDom (Fin 4))) :
    (walshObsModel s).Q {0, 1, 2} o = 1 / 8 := by
  unfold CausalModel.Q
  have hprod012 : ∀ l : (∀ _ : Fin 2, Bool),
      ∏ v ∈ ({0, 1, 2} : Finset (Fin 4)), (walshObsModel s).pV v o l =
        walshObsPV s 0 o l * (walshObsPV s 1 o l * walshObsPV s 2 o l) := fun l => by
    rw [Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
        Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))),
        Finset.prod_singleton]
    rfl
  have hprodU : ∀ l : (∀ _ : Fin 2, Bool),
      ∏ u : Fin 2, (walshObsModel s).pU u (l u) = (1 : ℝ) / 4 := fun l => by
    rw [Fin.prod_univ_two]; dsimp only [walshObsModel]; norm_num
  change ∑ l : Fin 2 → Bool,
      (∏ v ∈ ({0, 1, 2} : Finset (Fin 4)), (walshObsModel s).pV v o l) *
      (∏ u : Fin 2, (walshObsModel s).pU u (l u)) = 1 / 8
  simp_rw [hprod012, hprodU]
  rw [sum_fin2_bool]
  simp_rw [walshObsPV_0, walshObsPV_1, walshObsPV_2, mkLat2_0, mkLat2_1]
  rw [show wchi false = 1 from rfl, show wchi true = -1 from rfl]
  cases h0 : (o 0 : Bool)
  · rw [show wchi false = 1 from rfl]; ring
  · rw [show wchi true = -1 from rfl]; ring

private lemma walshObsModel_Q_12 (s : Bool) (o : ObsAssign (binObsDom (Fin 4))) :
    (walshObsModel s).Q {1, 2} o =
      1 / 4 + (if s then (1 : ℝ) else -1) * (1 / 16) * wchi (o 2) * wchi (o 1) := by
  unfold CausalModel.Q
  have hprod12 : ∀ l : (∀ _ : Fin 2, Bool),
      ∏ v ∈ ({1, 2} : Finset (Fin 4)), (walshObsModel s).pV v o l =
        walshObsPV s 1 o l * walshObsPV s 2 o l := fun l => by
    rw [Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))),
        Finset.prod_singleton]
    rfl
  have hprodU : ∀ l : (∀ _ : Fin 2, Bool),
      ∏ u : Fin 2, (walshObsModel s).pU u (l u) = (1 : ℝ) / 4 := fun l => by
    rw [Fin.prod_univ_two]; dsimp only [walshObsModel]; norm_num
  change ∑ l : Fin 2 → Bool,
      (∏ v ∈ ({1, 2} : Finset (Fin 4)), (walshObsModel s).pV v o l) *
      (∏ u : Fin 2, (walshObsModel s).pU u (l u)) = _
  simp_rw [hprod12, hprodU]
  rw [sum_fin2_bool]
  simp_rw [walshObsPV_1, walshObsPV_2, mkLat2_0, mkLat2_1]
  rw [show wchi false = 1 from rfl, show wchi true = -1 from rfl]
  ring

private lemma walshObsModel_Q_02 (s : Bool) (o : ObsAssign (binObsDom (Fin 4))) :
    (walshObsModel s).Q {0, 2} o =
      1 / 4 + (if s then (1 : ℝ) else -1) * (1 / 16) * wchi (o 2) * wchi (o 1) := by
  unfold CausalModel.Q
  have hprod02 : ∀ l : (∀ _ : Fin 2, Bool),
      ∏ v ∈ ({0, 2} : Finset (Fin 4)), (walshObsModel s).pV v o l =
        walshObsPV s 0 o l * walshObsPV s 2 o l := fun l => by
    rw [Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({2} : Finset (Fin 4))),
        Finset.prod_singleton]
    rfl
  have hprodU : ∀ l : (∀ _ : Fin 2, Bool),
      ∏ u : Fin 2, (walshObsModel s).pU u (l u) = (1 : ℝ) / 4 := fun l => by
    rw [Fin.prod_univ_two]; dsimp only [walshObsModel]; norm_num
  change ∑ l : Fin 2 → Bool,
      (∏ v ∈ ({0, 2} : Finset (Fin 4)), (walshObsModel s).pV v o l) *
      (∏ u : Fin 2, (walshObsModel s).pU u (l u)) = _
  simp_rw [hprod02, hprodU]
  rw [sum_fin2_bool]
  simp_rw [walshObsPV_0, walshObsPV_2, mkLat2_0, mkLat2_1]
  rw [show wchi false = 1 from rfl, show wchi true = -1 from rfl]
  ring

private lemma walshObsGraph_isAncestral_012 :
    walshObsGraph.IsAncestralIn ({0, 1, 2} : Finset (Fin 4)) (Finset.univ \ ∅) := by
  have hanc :
      walshObsGraph.ancIn (Finset.univ \ (∅ : Finset (Fin 4))) {0, 1, 2} = {0, 1, 2} := by
    decide
  exact hanc ▸ walshObsGraph.ancIn_isAncestralIn (Finset.univ \ (∅ : Finset (Fin 4))) {0, 1, 2}

private lemma walshObsModel_QXY_prem1 (s : Bool) (o : ObsAssign (binObsDom (Fin 4))) :
    (walshObsModel s).QXY {0, 1, 2} ∅ o = 1 / 8 := by
  rw [GeneralizedQ.QXY_eq_Q_of_ancestral (walshObsModel s)
        (by decide : Disjoint ({0, 1, 2} : Finset (Fin 4)) ∅) walshObsGraph_isAncestral_012 o,
      walshObsModel_Q_012]

private lemma walshObsModel_QXY_prem2 (s : Bool) (o : ObsAssign (binObsDom (Fin 4))) :
    (walshObsModel s).QXY {2} {0} o = 1 / 2 := by
  have hanc : walshObsGraph.ancIn (Finset.univ \ ({0} : Finset (Fin 4))) {2} = {1, 2} := by
    decide
  rw [(walshObsModel s).QXY_eq_sumOver_anc (by decide : Disjoint ({2} : Finset (Fin 4)) {0}) o,
      hanc]
  have hsd : ({1, 2} : Finset (Fin 4)) \ {2} = insert 1 ∅ := by decide
  rw [hsd, CausalModel.sumOver_insert (Finset.notMem_empty (1 : Fin 4)),
      CausalModel.sumOver_empty]
  simp_rw [walshObsModel_Q_12]
  change ∑ y : Bool, ((1 : ℝ) / 4 + (if s then (1 : ℝ) else -1) * (1 / 16) *
      wchi (Function.update o 1 y 2) * wchi (Function.update o 1 y 1)) = 1 / 2
  rw [Fintype.sum_bool]
  have h1f : Function.update o 1 false 1 = (false : Bool) := Function.update_self 1 false o
  have h1t : Function.update o 1 true 1 = (true : Bool) := Function.update_self 1 true o
  have h2f : Function.update o 1 false 2 = o 2 :=
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1) false o
  have h2t : Function.update o 1 true 2 = o 2 :=
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1) true o
  rw [h1f, h1t, h2f, h2t, show wchi false = 1 from rfl, show wchi true = -1 from rfl]
  ring

private lemma walshObsModel_QXY_target (s : Bool) (o : ObsAssign (binObsDom (Fin 4))) :
    (walshObsModel s).QXY {2} {1} o =
      1 / 2 + (if s then (1 : ℝ) else -1) * (1 / 8) * wchi (o 2) * wchi (o 1) := by
  have hanc : walshObsGraph.ancIn (Finset.univ \ ({1} : Finset (Fin 4))) {2} = {0, 2} := by
    decide
  rw [(walshObsModel s).QXY_eq_sumOver_anc (by decide : Disjoint ({2} : Finset (Fin 4)) {1}) o,
      hanc]
  have hsd : ({0, 2} : Finset (Fin 4)) \ {2} = insert 0 ∅ := by decide
  rw [hsd, CausalModel.sumOver_insert (Finset.notMem_empty (0 : Fin 4)),
      CausalModel.sumOver_empty]
  simp_rw [walshObsModel_Q_02]
  change ∑ b : Bool, ((1 : ℝ) / 4 + (if s then (1 : ℝ) else -1) * (1 / 16) *
      wchi (Function.update o 0 b 2) * wchi (Function.update o 0 b 1)) = _
  rw [Fintype.sum_bool]
  have h1f : Function.update o 0 false 1 = o 1 :=
    Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0) false o
  have h1t : Function.update o 0 true 1 = o 1 :=
    Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0) true o
  have h2f : Function.update o 0 false 2 = o 2 :=
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0) false o
  have h2t : Function.update o 0 true 2 = o 2 :=
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0) true o
  rw [h1f, h1t, h2f, h2t]
  ring

lemma walshObsSEM₁_target_val :
    walshObsSEM₁.QXY {2} {1} (fun _ => false) = 3 / 8 := by
  rw [walshObsSEM₁, walshObsModel_QXY_target,
      show (if false then (1 : ℝ) else -1) = -1 from rfl,
      show wchi false = 1 from rfl]
  norm_num

lemma walshObsSEM₂_target_val :
    walshObsSEM₂.QXY {2} {1} (fun _ => false) = 5 / 8 := by
  rw [walshObsSEM₂, walshObsModel_QXY_target,
      show (if true then (1 : ℝ) else -1) = 1 from rfl,
      show wchi false = 1 from rfl]
  norm_num

/-- **Theorem 2.4 (`walshObs_not_PGIdentifiableOn`):**
On `walshObsGraph` with binary domains, `P(A | do(Y))` is NOT identifiable from
`{P(B, Y, A), P(A | do(B))}`: the strictly positive SEM pair `(walshObsSEM₁, walshObsSEM₂)` agrees
identically on both premises (`1/8` and `1/2`) while giving `3/8 ≠ 5/8` on the target. -/
theorem walshObs_not_PGIdentifiableOn :
    ¬ PGIdentifiableOn walshObsGraph (binObsDom (Fin 4)) walshObsPrem {2} {1} := by
  intro hid
  have hagree : ∀ p ∈ walshObsPrem, ∀ obs,
      walshObsSEM₁.QXY p.1 p.2 obs = walshObsSEM₂.QXY p.1 p.2 obs := by
    intro p hp obs
    simp only [walshObsPrem, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [walshObsSEM₁, walshObsSEM₂, walshObsModel_QXY_prem1, walshObsModel_QXY_prem1]
    · rw [walshObsSEM₁, walshObsSEM₂, walshObsModel_QXY_prem2, walshObsModel_QXY_prem2]
  have hEq := hid walshObsSEM₁ walshObsSEM₂ walshObsSEM₁_isPositive walshObsSEM₂_isPositive
    hagree (fun _ => false)
  rw [walshObsSEM₁_target_val, walshObsSEM₂_target_val] at hEq
  norm_num at hEq

/-- **Theorem 2.5 (`walshObs_not_PGIdentifiable`):**
`P(A | do(Y))` is NOT p-g-identifiable from `{P(B, Y, A), P(A | do(B))}` on `walshObsGraph` over
unrestricted finite domains. -/
theorem walshObs_not_PGIdentifiable :
    ¬ PGIdentifiable walshObsGraph walshObsPrem {2} {1} :=
  fun hid => walshObs_not_PGIdentifiableOn (hid (binObsDom (Fin 4)))

/-- **Theorem 2.6 (`walshObs_commonMask_forces_target_eq`):**
By contrast with `walshObs_not_PGIdentifiable`, for **ANY** common-mask Walsh lift `L` on
`walshObsGraph` and **ANY** payload domain `I`, agreement on the lifted first premise
`P(B, Y, A)` (`({0, 1, 2}, ∅)`, summing out leaf `L = 3`) **ALONE** forces exact agreement on the
lifted target `P(A | do(Y))` (`({2}, {1})`) via `commonMask_fourier_reconstruction`!
Hence NO common-mask Walsh lift can ever witness non-identifiability of this genuine non-ID target. -/
theorem walshObs_commonMask_forces_target_eq
    (L : CommonMaskLiftSpec walshObsGraph) (I : ObsDomain (Fin 4))
    (M₁ M₂ : CommonMaskModel walshObsGraph L I)
    (hprem1 : ∀ o, M₁.toCausalModel.QXY {0, 1, 2} ∅ o = M₂.toCausalModel.QXY {0, 1, 2} ∅ o) :
    ∀ o, M₁.toCausalModel.QXY {2} {1} o = M₂.toCausalModel.QXY {2} {1} o := by
  have hQ012 : ∀ o, M₁.toCausalModel.Q {0, 1, 2} o = M₂.toCausalModel.Q {0, 1, 2} o := by
    intro o
    have h := hprem1 o
    rw [GeneralizedQ.QXY_eq_Q_of_ancestral M₁.toCausalModel
          (by decide : Disjoint ({0, 1, 2} : Finset (Fin 4)) ∅) walshObsGraph_isAncestral_012 o,
        GeneralizedQ.QXY_eq_Q_of_ancestral M₂.toCausalModel
          (by decide : Disjoint ({0, 1, 2} : Finset (Fin 4)) ∅) walshObsGraph_isAncestral_012 o] at h
    exact h
  have hQ02 : ∀ o, M₁.toCausalModel.Q {0, 2} o = M₂.toCausalModel.Q {0, 2} o :=
    commonMask_subscope_Q_eq_of_Q_eq M₁ M₂ (by decide : ({0, 2} : Finset (Fin 4)) ⊆ {0, 1, 2}) hQ012
  have hanc : walshObsGraph.ancIn (Finset.univ \ ({1} : Finset (Fin 4))) {2} = {0, 2} := by decide
  intro o
  rw [M₁.toCausalModel.QXY_eq_sumOver_anc (by decide : Disjoint ({2} : Finset (Fin 4)) {1}) o,
      M₂.toCausalModel.QXY_eq_sumOver_anc (by decide : Disjoint ({2} : Finset (Fin 4)) {1}) o,
      hanc]
  exact CausalModel.sumOver_congr (fun o' _ => hQ02 o')

/-! ### 2c. Pruning Qualification (`pruneQualGraph`, `pruneQual_not_carrierValid`) -/

/-- 3-node Markovian DAG on `Fin 3` (`0 = H`, `1 = Y`, `2 = A`, `U = Empty`) with directed edges
`H → Y`, `H → A`, `Y → A` (`0 → 1, 0 → 2, 1 → 2`). -/
def pruneQualGraph : SemiMarkovianGraph (Fin 3) Empty where
  dir x y := (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2)
  decDir x y := inferInstance
  uChild₁ u := u.elim
  uChild₂ u := u.elim
  uChild_ne u := u.elim
  acyclic v h := by
    have hlt : ∀ a b : Fin 3,
        Relation.TransGen
          (fun x y : Fin 3 => (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2)) a b →
        a.val < b.val := by
      intro a b hab
      induction hab with
      | single h1 => rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ h2 ih => rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact lt_irrefl v.val (hlt v v h)

/-- `pruneQualGraph` is already ancestral-pruned for the interventional target `({2}, {1})`:
`Anc_{G[V \ {Y}]}({A}) = {H, A} = V \ {Y}`. -/
lemma pruneQual_ancIn_eq :
    pruneQualGraph.ancIn (Finset.univ \ ({1} : Finset (Fin 3))) {2} =
      Finset.univ \ ({1} : Finset (Fin 3)) := by
  decide

/-- **Theorem 2.7 (`pruneQual_not_carrierValid`):**
Even though `pruneQualGraph` is Markovian and already ancestral-pruned for target `({2}, {1})`
(`A | do(Y)`), the full target carrier `Finset.univ \ {1} = {0, 2}` FAILS `CarrierValid` because
the hidden random vertex `0 = H ∈ {0, 2} \ {2}` has directed child `1 = Y ∉ {0, 2}` (crossing
into the intervened set `{Y}`). Thus ancestral pruning restores `CarrierValid` for observational
targets (`Y_T = ∅`), NOT for general interventional targets (`Y_T ≠ ∅`). -/
theorem pruneQual_not_carrierValid :
    ¬ CarrierValid pruneQualGraph ({2} : Finset (Fin 3))
        (Finset.univ \ ({1} : Finset (Fin 3)))
        (Finset.univ \ ({1} : Finset (Fin 3))) := by
  rintro ⟨_, _, hedge⟩
  have h0_mem :
      (0 : Fin 3) ∈ (Finset.univ \ ({1} : Finset (Fin 3))) \ ({2} : Finset (Fin 3)) := by
    decide
  have h01 : pruneQualGraph.dir 0 1 := Or.inl ⟨rfl, rfl⟩
  have h0_in : (0 : Fin 3) ∈ Finset.univ \ ({1} : Finset (Fin 3)) := by decide
  have h1_in : (1 : Fin 3) ∈ Finset.univ \ ({1} : Finset (Fin 3)) :=
    (hedge 0 h0_mem 1 h01).mp h0_in
  exact absurd h1_in (by decide)

end WalshCommonMaskObstruction

section Parts34Opens

open scoped BigOperators Classical Matrix
open CausalModel GeneralizedQ PartialScope TCCompleteness
  TCGeneralTNGenInv TCUniversalWalshLift TCCycleDichotomyAndNestedMarkov
  TCGluingAndDepolarizingLift TCPartialDepolAndDoubleTriangle
  TCGoal2AClosureAndSingletonSep
open TransferCalculus hiding paSet

section DAGFullyReportedGapB

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Exact vertex-wise parent-coverage predicate for a fully-reported interventional target
`(X_T, Y_T)` (`X_T = Finset.univ \ Y_T`) on a finite Markovian DAG `G : SemiMarkovianGraph V Empty`:
every target outcome `v ∈ X_T` is reported by some premise `(X, Y) ∈ 𝒟` whose observed-or-intervened
set `X ∪ Y` contains all directed parents `paSet G {v}` of `v`. -/
def DAGFullyReportedCovered (G : SemiMarkovianGraph V Empty)
    (𝒟 : Finset (Finset V × Finset V)) (X_T : Finset V) : Prop :=
  ∀ v ∈ X_T, ∃ p ∈ 𝒟, v ∈ p.1 ∧ paSet G {v} ⊆ p.1 ∪ p.2

private lemma dag_ccompOf_eq_singleton (G : SemiMarkovianGraph V Empty)
    {P : Finset V} {v : V} (hv : v ∈ P) :
    G.ccompOf P v = {v} := by
  ext w
  rw [G.mem_ccompOf_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hp⟩
    rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨_, h1, _⟩
    · rfl
    · rcases h1.2.2 with ⟨u, _⟩
      exact u.elim
  · rintro rfl
    exact ⟨hv, Relation.ReflTransGen.refl⟩

private lemma dag_ancIn_inter_eq (G : SemiMarkovianGraph V Empty)
    {P X : Finset V} {v : V} (hvX : v ∈ X) (hvP : v ∈ P) :
    G.ancIn P (G.ancIn P {v} ∩ X) = G.ancIn P {v} := by
  set A := G.ancIn P {v}
  have hvA : v ∈ A :=
    G.mem_ancIn_iff.mpr ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self v, hvP⟩,
      hvP, Relation.ReflTransGen.refl⟩
  have hvX' : v ∈ A ∩ X := Finset.mem_inter.mpr ⟨hvA, hvX⟩
  apply Finset.Subset.antisymm
  · intro w hw
    rcases G.mem_ancIn_iff.mp hw with ⟨x, hx, hwP, hwx⟩
    have hxA : x ∈ A := (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1
    rcases G.mem_ancIn_iff.mp hxA with ⟨y, hy, _, hxy⟩
    exact G.mem_ancIn_iff.mpr ⟨y, hy, hwP, hwx.trans hxy⟩
  · intro w hw
    rcases G.mem_ancIn_iff.mp hw with ⟨y, hy, hwP, hwy⟩
    have hyv : y = v := Finset.mem_singleton.mp (Finset.mem_inter.mp hy).1
    subst y
    exact G.mem_ancIn_iff.mpr ⟨v, Finset.mem_inter.mpr ⟨hvX', hvP⟩, hwP, hwy⟩

private lemma dag_single_TCDerivable {G : SemiMarkovianGraph V Empty}
    {𝒟 : Finset (Finset V × Finset V)} {p : Finset V × Finset V} {v : V}
    (hp : p ∈ 𝒟) (hXY : Disjoint p.1 p.2)
    (hvX : v ∈ p.1) (hpa : paSet G {v} ⊆ p.1 ∪ p.2) :
    TCDerivable G 𝒟 {v} {v} := by
  rcases p with ⟨X, Y⟩
  dsimp only at hp hXY hvX hpa
  set P : Finset V := Finset.univ \ Y
  have hXP : X ⊆ P := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hXY hx⟩
  have hvP : v ∈ P := hXP hvX
  set A : Finset V := G.ancIn P {v}
  set X' : Finset V := A ∩ X
  set W : Finset V := A \ X'
  have hvA : v ∈ A :=
    G.mem_ancIn_iff.mpr ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self v, hvP⟩,
      hvP, Relation.ReflTransGen.refl⟩
  have hvX' : v ∈ X' := Finset.mem_inter.mpr ⟨hvA, hvX⟩
  have hAncEq : G.ancIn P X' = A := dag_ancIn_inter_eq G hvX hvP
  have h0 : TCDerivable G 𝒟 X P := TCDerivable.input hp hXY
  have h1 : TCDerivable G 𝒟 X' P := TCDerivable.r1 hXP Finset.inter_subset_right h0
  have h2 : TCDerivable G 𝒟 X' A := by
    have hcd := TCDerivable.canon_down (Finset.inter_subset_right.trans hXP) h1
    rwa [hAncEq] at hcd
  have hX'A : X' ⊆ A := Finset.inter_subset_left
  have hAncA : G.ancIn A X' = A := by
    rw [← hAncEq]
    exact PGIDHorizon.ancIn_ancIn G P X'
  -- No vertex in `W = A \ X'` can reach `v` through `W`, since all parents of `v` lie in `X ∪ Y`.
  have hNoReach : ∀ w ∈ W, ¬ reachVia G W w v := by
    intro w hw hreach
    cases hreach with
    | refl => exact (Finset.mem_sdiff.mp hw).2 hvX'
    | tail _ hlast =>
      rcases hlast with ⟨huW, huv⟩
      have huPa : _ ∈ paSet G {v} :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, Finset.mem_singleton_self v, huv⟩
      have huXY := hpa huPa
      have huA := (Finset.mem_sdiff.mp huW).1
      have huNotY := (Finset.mem_sdiff.mp (G.ancIn_subset P {v} huA)).2
      have huX := (Finset.mem_union.mp huXY).resolve_right huNotY
      exact (Finset.mem_sdiff.mp huW).2 (Finset.mem_inter.mpr ⟨huA, huX⟩)
  have hcc : PGIDHorizon.latProjCCompOfSet G W X' {v} = {v} := by
    apply Finset.Subset.antisymm
    · intro y hy
      rcases (PGIDHorizon.mem_latProjCCompOfSet_iff G).mp hy with ⟨x, hx, hpath⟩
      have hxv : x = v := Finset.mem_singleton.mp (Finset.mem_inter.mp hx).1
      subst x
      rcases Relation.ReflTransGen.cases_head hpath with rfl | ⟨_, hvb, _⟩
      · exact Finset.mem_singleton_self v
      · rcases hvb.2.2 with ⟨_, ⟨w, hwW, hwv, _⟩ | ⟨u, _⟩⟩
        · exact absurd hwv (hNoReach w hwW)
        · exact u.elim
    · exact PGIDHorizon.subset_latProjCCompOfSet G (Finset.singleton_subset_iff.mpr hvX')
  have hblk : latProjBlock G W {v} = {v} := by
    ext w
    simp only [latProjBlock, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro (rfl | ⟨hwW, c, rfl, hwc⟩)
      · rfl
      · exact absurd hwc (hNoReach w hwW)
    · exact Or.inl
  have h3 := TCDerivable.r2 (C := {v}) hX'A hAncA h2
  rw [hcc, hblk] at h3
  exact h3

/-- **Sufficiency (`TCDerivable`):** Under `DAGFullyReportedCovered G 𝒟 X_T`, the full c-factor
atom `(X_T, X_T)` is TC-derivable on any Markovian DAG `G`. -/
theorem dag_fullyReported_TCDerivable_of_covered {G : SemiMarkovianGraph V Empty}
    {𝒟 : Finset (Finset V × Finset V)} {X_T : Finset V}
    (hDisjD : ∀ p ∈ 𝒟, Disjoint p.1 p.2)
    (hCov : DAGFullyReportedCovered G 𝒟 X_T) :
    TCDerivable G 𝒟 X_T X_T := by
  apply TCCompleteness.tcDerivable_of_ccomps
  intro C hC
  rcases Finset.mem_image.mp hC with ⟨v, hv, rfl⟩
  rw [dag_ccompOf_eq_singleton G hv]
  rcases hCov v hv with ⟨p, hp, hvX, hpa⟩
  exact dag_single_TCDerivable hp (hDisjD p hp) hvX hpa

/-- **Sufficiency (`TCIdentifies`):** Under `DAGFullyReportedCovered G 𝒟 X_T`, the fully-reported
target `(X_T, Y_T)` is TC-identifiable. -/
theorem dag_fullyReported_TC_of_covered {G : SemiMarkovianGraph V Empty}
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (hDisjD : ∀ p ∈ 𝒟, Disjoint p.1 p.2)
    (hFull : X_T = Finset.univ \ Y_T)
    (hCov : DAGFullyReportedCovered G 𝒟 X_T) :
    TCIdentifies G 𝒟 X_T Y_T := by
  unfold TCIdentifies
  rw [← hFull]
  exact dag_fullyReported_TCDerivable_of_covered hDisjD hCov

/-- **Sufficiency (`GeneralTNGenInvIdentifies`):** Under `DAGFullyReportedCovered G 𝒟 X_T`,
the fully-reported target `(X_T, Y_T)` is derivable in `GeneralTNGenInv`. -/
theorem dag_fullyReported_GeneralTNGenInv_of_covered {G : SemiMarkovianGraph V Empty}
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (hDisjD : ∀ p ∈ 𝒟, Disjoint p.1 p.2)
    (hFull : X_T = Finset.univ \ Y_T)
    (hCov : DAGFullyReportedCovered G 𝒟 X_T) :
    GeneralTNGenInvIdentifies G 𝒟 X_T Y_T :=
  tcDerivable_to_generalTNGenInv (dag_fullyReported_TC_of_covered hDisjD hFull hCov)

/-- **Sufficiency (`CrossScopeIdentifiable`):** Under `DAGFullyReportedCovered G 𝒟 X_T`,
the fully-reported target `(X_T, Y_T)` is `CrossScopeIdentifiable` across ALL finite domains
(even with singleton alphabets). -/
theorem dag_fullyReported_CrossScope_of_covered {G : SemiMarkovianGraph V Empty}
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (hDisjD : ∀ p ∈ 𝒟, Disjoint p.1 p.2)
    (hFull : X_T = Finset.univ \ Y_T)
    (hCov : DAGFullyReportedCovered G 𝒟 X_T) :
    CrossScopeIdentifiable G 𝒟 X_T Y_T := by
  intro D M₁ M₂ hLoc₁ hLoc₂ hAgree obs
  have hFactor : ∀ (M : CrossScopeDistrictModel G D) (S : Finset V) (o : ObsAssign D),
      M.q S o = ∏ v ∈ S, M.q {v} o := by
    intro M S o
    rw [M.districtFactor S o]
    have hcc : G.ccomps S = S.image (fun v => ({v} : Finset V)) := by
      ext K
      simp only [SemiMarkovianGraph.ccomps, Finset.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, (dag_ccompOf_eq_singleton G hv).symm⟩
      · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, dag_ccompOf_eq_singleton G hv⟩
    rw [hcc, Finset.prod_image (fun a _ _ _ h => Finset.mem_singleton.mp (h ▸ Finset.mem_singleton_self a))]
  have hSumOne : ∀ (M : CrossScopeDistrictModel G D) (v : V) (o : ObsAssign D),
      ∑ x : D.Dom v, M.q {v} (Function.update o v x) = 1 := by
    intro M v o
    have hanc0 : G.ancIn {v} ∅ = ∅ := by
      ext w; simp [SemiMarkovianGraph.mem_ancIn_iff]
    have hm := M.ancMarginal (Finset.empty_subset {v}) hanc0 o
    rw [Finset.sdiff_empty] at hm
    have hm1 : sumOverSet (insert v ∅) (M.q {v}) o = M.q ∅ o := hm
    rw [sumOverSet_insert (by simp)] at hm1
    simp_rw [sumOverSet_empty] at hm1
    have hq0 : M.q ∅ o = 1 := by
      rw [hFactor M ∅ o, Finset.prod_empty]
    rw [hm1, hq0]
  have hSingleEq : ∀ v ∈ X_T, ∀ o : ObsAssign D, M₁.q {v} o = M₂.q {v} o := by
    intro v hv o
    rcases hCov v hv with ⟨⟨X, Y⟩, hp, hvX, hpa⟩
    have hXY : Disjoint X Y := hDisjD (X, Y) hp
    set P : Finset V := Finset.univ \ Y
    have hvP : v ∈ P := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_left.mp hXY hvX⟩
    set A : Finset V := G.ancIn P {v}
    set X' : Finset V := A ∩ X
    have hvA : v ∈ A :=
      G.mem_ancIn_iff.mpr ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self v, hvP⟩,
        hvP, Relation.ReflTransGen.refl⟩
    have hvX' : v ∈ X' := Finset.mem_inter.mpr ⟨hvA, hvX⟩
    have hAncEq : G.ancIn P X' = A := dag_ancIn_inter_eq G hvX hvP
    have hSplit : ∀ (M : CrossScopeDistrictModel G D) (hLoc : IsParentLocal M) (o' : ObsAssign D),
        csQuery M X' Y o' = M.q {v} o' * sumOverSet (A \ X') (M.q (A.erase v)) o' := by
      intro M hLoc o'
      rw [csQuery_eq_anc M (Disjoint.mono_left Finset.inter_subset_right hXY) o', hAncEq]
      have hqMul : ∀ o'' : ObsAssign D, M.q A o'' = M.q {v} o'' * M.q (A.erase v) o'' := by
        intro o''
        rw [hFactor M A o'', hFactor M (A.erase v) o'']
        conv_lhs => rw [← Finset.insert_erase hvA, Finset.prod_insert (Finset.notMem_erase v A)]
      rw [sumOverSet_congr (fun o'' _ => hqMul o'')]
      apply sumOverSet_mul_const_left
      intro o'' ho''
      apply hLoc {v} o'' o'
      intro w hw
      apply ho'' w
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwAX => ?_⟩
      rcases Finset.mem_union.mp hw with hwv | hwPa
      · rw [Finset.mem_singleton.mp hwv] at hwAX
        exact (Finset.mem_sdiff.mp hwAX).2 hvX'
      · have hwXY : w ∈ X ∪ Y := hpa hwPa
        have hwA : w ∈ A := (Finset.mem_sdiff.mp hwAX).1
        have hwNotY : w ∉ Y := (Finset.mem_sdiff.mp (G.ancIn_subset P {v} hwA)).2
        have hwX : w ∈ X := (Finset.mem_union.mp hwXY).resolve_right hwNotY
        exact (Finset.mem_sdiff.mp hwAX).2 (Finset.mem_inter.mpr ⟨hwA, hwX⟩)
    have hIndep : ∀ (M : CrossScopeDistrictModel G D) (hLoc : IsParentLocal M) (x : D.Dom v),
        sumOverSet (A \ X') (M.q (A.erase v)) (Function.update o v x) =
          sumOverSet (A \ X') (M.q (A.erase v)) o := by
      intro M hLoc x
      apply sumOverSet_local (T := A.erase v ∪ paSet G (A.erase v)) (hLoc (A.erase v))
      intro w hw
      have hwT : w ∈ A.erase v ∪ paSet G (A.erase v) := (Finset.mem_sdiff.mp hw).1
      have hwne : w ≠ v := by
        intro heq
        subst w
        rcases Finset.mem_union.mp hwT with hmem | hmem
        · exact Finset.notMem_erase v A hmem
        · rcases (Finset.mem_filter.mp hmem).2 with ⟨u, huEr, hdir⟩
          have huA : u ∈ A := (Finset.mem_erase.mp huEr).2
          rcases G.mem_ancIn_iff.mp huA with ⟨y, hy, _, hpath⟩
          have hyv : y = v := Finset.mem_singleton.mp (Finset.mem_inter.mp hy).1
          subst y
          have hpathG : Relation.ReflTransGen G.dir u v :=
            Relation.ReflTransGen.mono (fun _ _ h => h.2.2) _ _ hpath
          exact G.acyclic v (Relation.TransGen.head' hdir hpathG)
      exact Function.update_of_ne hwne x o
    have hDenom : ∀ (M : CrossScopeDistrictModel G D) (hLoc : IsParentLocal M),
        ∑ x : D.Dom v, csQuery M X' Y (Function.update o v x) =
          sumOverSet (A \ X') (M.q (A.erase v)) o := by
      intro M hLoc
      simp_rw [hSplit M hLoc, hIndep M hLoc, ← Finset.sum_mul, hSumOne M v o, one_mul]
    have hQueryEq : ∀ o' : ObsAssign D, csQuery M₁ X' Y o' = csQuery M₂ X' Y o' := fun o' => by
      rw [← csQuery_marginalize M₁ hXY Finset.inter_subset_right o',
          ← csQuery_marginalize M₂ hXY Finset.inter_subset_right o']
      exact sumOverSet_congr (fun o'' _ => hAgree (X, Y) hp o'')
    have hDenomEq : sumOverSet (A \ X') (M₁.q (A.erase v)) o =
        sumOverSet (A \ X') (M₂.q (A.erase v)) o := by
      rw [← hDenom M₁ hLoc₁, ← hDenom M₂ hLoc₂]
      exact Finset.sum_congr rfl (fun x _ => hQueryEq (Function.update o v x))
    have hMulEq : M₁.q {v} o * sumOverSet (A \ X') (M₁.q (A.erase v)) o =
        M₂.q {v} o * sumOverSet (A \ X') (M₁.q (A.erase v)) o := by
      rw [← hSplit M₁ hLoc₁ o, hDenomEq, ← hSplit M₂ hLoc₂ o]
      exact hQueryEq o
    exact mul_right_cancel₀ (ne_of_gt (sumOverSet_pos (fun o' => M₁.pos _ o') o)) hMulEq
  unfold csQuery
  rw [← hFull, Finset.sdiff_self, sumOverSet_empty, sumOverSet_empty,
      hFactor M₁ X_T obs, hFactor M₂ X_T obs]
  exact Finset.prod_congr rfl (fun v hv => hSingleEq v hv obs)

/-- **Fixed-Domain Necessity (`|D_v| ≥ 2`) for Fully-Reported Interventional Targets on DAGs:**
If `¬ DAGFullyReportedCovered G 𝒟 X_T`, then on ANY finite domain `D` with `∀ v, 2 ≤ |D.Dom v|`,
an explicit strictly positive Markovian twin `(M₁, M₂)` (uniform vs. single-vertex parent-parity
perturbation at an uncovered `v₀ ∈ X_T`) matches EVERY premise in `𝒟` and separates `(X_T, Y_T)`. -/
theorem dag_fullyReported_not_PGIdentifiableOn_of_not_covered
    {G : SemiMarkovianGraph V Empty} {D : ObsDomain V}
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (hFull : X_T = Finset.univ \ Y_T)
    (hCard : ∀ v : V, 2 ≤ Fintype.card (D.Dom v))
    (hNoCov : ¬ DAGFullyReportedCovered G 𝒟 X_T) :
    ¬ PGIdentifiableOn G D 𝒟 X_T Y_T := by
  classical
  have hv₀_ex : ∃ v₀ ∈ X_T, ∀ p ∈ 𝒟, v₀ ∈ p.1 → ¬ (paSet G {v₀} ⊆ p.1 ∪ p.2) := by
    by_contra h
    apply hNoCov
    intro v hv
    by_contra hno
    exact h ⟨v, hv, fun p hp hv1 hpa => hno ⟨p, hp, hv1, hpa⟩⟩
  rcases hv₀_ex with ⟨v₀, hv₀T, hv₀Fail⟩
  -- Pick two distinct states `a₀ v ≠ a₁ v` per vertex and build centered contrast `c v`.
  have hexPair : ∀ v : V, ∃ p : D.Dom v × D.Dom v, p.1 ≠ p.2 := fun v => by
    have h1 : 1 < Fintype.card (D.Dom v) := lt_of_lt_of_le (by norm_num) (hCard v)
    rcases Fintype.exists_pair_of_one_lt_card h1 with ⟨x, y, hxy⟩
    exact ⟨(x, y), hxy⟩
  let a₀ : ∀ v : V, D.Dom v := fun v => (Classical.choose (hexPair v)).1
  let a₁ : ∀ v : V, D.Dom v := fun v => (Classical.choose (hexPair v)).2
  have ha_ne : ∀ v : V, a₀ v ≠ a₁ v := fun v => Classical.choose_spec (hexPair v)
  let c : ∀ v : V, D.Dom v → ℝ := fun v x =>
    if x = a₀ v then 1 else if x = a₁ v then -1 else 0
  have hc_sum : ∀ v : V, ∑ x : D.Dom v, c v x = 0 := fun v => by
    have hsub : ∀ x : D.Dom v, x ∉ ({a₀ v, a₁ v} : Finset (D.Dom v)) → c v x = 0 := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [c, hx.1, hx.2]
    rw [← Finset.sum_subset (Finset.subset_univ {a₀ v, a₁ v}) (fun x _ hx => hsub x hx),
        Finset.sum_pair (ha_ne v)]
    simp [c, (ha_ne v).symm]
  have hc_abs : ∀ v x, |c v x| ≤ 1 := fun v x => by
    dsimp only [c]; split_ifs <;> norm_num
  have hc_a0 : ∀ v : V, c v (a₀ v) = 1 := fun v => by simp [c]
  have hcard_pos : ∀ v : V, (0 : ℝ) < Fintype.card (D.Dom v) := fun v =>
    Nat.cast_pos.mpr Fintype.card_pos
  have hprod_abs : ∀ (s : Finset V) (o : ObsAssign D), |∏ w ∈ s, c w (o w)| ≤ 1 := by
    intro s o
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, abs_mul]
      calc |c a (o a)| * |∏ w ∈ s, c w (o w)|
          ≤ 1 * 1 := mul_le_mul (hc_abs a (o a)) ih (abs_nonneg _) zero_le_one
        _ = 1 := mul_one 1
  have hv₀_not_pa : v₀ ∉ paSet G {v₀} := by
    intro hm
    rcases (Finset.mem_filter.mp hm).2 with ⟨x, hx, hdir⟩
    rw [Finset.mem_singleton.mp hx] at hdir
    exact G.acyclic v₀ (Relation.TransGen.single hdir)
  let ε : ℝ := 1 / (2 * (Fintype.card (D.Dom v₀) : ℝ))
  have hε_pos : 0 < ε := by
    dsimp only [ε]; have := hcard_pos v₀; positivity
  -- Pure uniform Markovian model `M₁`.
  let M₁ : CausalModel G D :=
    { DomU := fun _ => PUnit
      finU := fun _ => inferInstance
      decU := fun _ => inferInstance
      nonemptyU := fun _ => inferInstance
      pU := fun _ _ => 1
      pU_nonneg := fun u => u.elim
      pU_sum_one := fun u => u.elim
      pV := fun v _ _ => 1 / (Fintype.card (D.Dom v) : ℝ)
      pV_nonneg := fun v _ _ => by have := hcard_pos v; positivity
      pV_local := fun _ _ _ _ _ _ _ _ => rfl
      pV_sum_one := fun v _ _ => by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hne : (Fintype.card (D.Dom v) : ℝ) ≠ 0 := ne_of_gt (hcard_pos v)
        field_simp [hne] }
  -- Single-vertex perturbed Markovian model `M₂` (perturbing ONLY `v₀` by parent parity).
  let pV₂ (v : V) (o : ObsAssign D) (_ : ∀ _ : Empty, PUnit) : ℝ :=
    if v = v₀ then
      1 / (Fintype.card (D.Dom v₀) : ℝ) +
        ε * c v₀ (o v₀) * (∏ w ∈ paSet G {v₀}, c w (o w))
    else
      1 / (Fintype.card (D.Dom v) : ℝ)
  have hpV₂_pos : ∀ v o lat, 0 < pV₂ v o lat := by
    intro v o lat
    dsimp only [pV₂]
    split_ifs with hv
    · have hbound : |ε * c v₀ (o v₀) * (∏ w ∈ paSet G {v₀}, c w (o w))| ≤ ε := by
        rw [abs_mul, abs_mul, abs_of_pos hε_pos]
        have h1 : |c v₀ (o v₀)| * |∏ w ∈ paSet G {v₀}, c w (o w)| ≤ 1 :=
          (mul_le_mul (hc_abs v₀ (o v₀)) (hprod_abs (paSet G {v₀}) o)
            (abs_nonneg _) zero_le_one).trans (by norm_num)
        calc ε * |c v₀ (o v₀)| * |∏ w ∈ paSet G {v₀}, c w (o w)|
            = ε * (|c v₀ (o v₀)| * |∏ w ∈ paSet G {v₀}, c w (o w)|) := by ring
          _ ≤ ε * 1 := mul_le_mul_of_nonneg_left h1 (le_of_lt hε_pos)
          _ = ε := mul_one ε
      have hlt : ε < 1 / (Fintype.card (D.Dom v₀) : ℝ) := by
        dsimp only [ε]
        have hc0 := hcard_pos v₀
        rw [div_lt_div_iff₀ (by positivity) hc0]
        linarith
      linarith [(abs_le.mp hbound).1]
    · have := hcard_pos v; positivity
  let M₂ : CausalModel G D :=
    { DomU := fun _ => PUnit
      finU := fun _ => inferInstance
      decU := fun _ => inferInstance
      nonemptyU := fun _ => inferInstance
      pU := fun _ _ => 1
      pU_nonneg := fun u => u.elim
      pU_sum_one := fun u => u.elim
      pV := pV₂
      pV_nonneg := fun v o lat => le_of_lt (hpV₂_pos v o lat)
      pV_local := fun v o₁ o₂ _ _ hv hdir _ => by
        dsimp only [pV₂]
        by_cases hvv₀ : v = v₀
        · subst hvv₀
          rw [ite_eq_left rfl, ite_eq_left rfl, hv]
          congr 1; congr 1
          apply Finset.prod_congr rfl; intro w hw
          rcases (Finset.mem_filter.mp hw).2 with ⟨x, hx, hwdir⟩
          rw [Finset.mem_singleton.mp hx] at hwdir
          rw [hdir w hwdir]
        · rw [ite_eq_right hvv₀, ite_eq_right hvv₀]
      pV_sum_one := fun v o _ => by
        have hunif : ∑ _x : D.Dom v, (1 / (Fintype.card (D.Dom v) : ℝ)) = 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hne : (Fintype.card (D.Dom v) : ℝ) ≠ 0 := ne_of_gt (hcard_pos v)
          field_simp [hne]
        dsimp only [pV₂]
        by_cases hvv₀ : v = v₀
        · subst v
          simp only [↓reduceIte]
          rw [Finset.sum_add_distrib, hunif]
          have hzero : ∑ x : D.Dom v₀,
              ε * c v₀ (Function.update o v₀ x v₀) *
                (∏ w ∈ paSet G {v₀}, c w (Function.update o v₀ x w)) = 0 := by
            have hrew : ∀ x : D.Dom v₀,
                ε * c v₀ (Function.update o v₀ x v₀) *
                  (∏ w ∈ paSet G {v₀}, c w (Function.update o v₀ x w)) =
                c v₀ x * (ε * (∏ w ∈ paSet G {v₀}, c w (o w))) := by
              intro x
              rw [Function.update_self]
              have hpa_eq : (∏ w ∈ paSet G {v₀}, c w (Function.update o v₀ x w)) =
                  ∏ w ∈ paSet G {v₀}, c w (o w) := by
                apply Finset.prod_congr rfl; intro w hw
                have hwne : w ≠ v₀ := fun h => hv₀_not_pa (h ▸ hw)
                rw [Function.update_of_ne hwne]
              rw [hpa_eq]; ring
            simp_rw [hrew, ← Finset.sum_mul, hc_sum v₀, zero_mul]
          rw [hzero, add_zero]
        · simp_rw [ite_eq_right hvv₀]
          exact hunif }
  have hpos₁ : M₁.IsPositive :=
    isPositive_of_pos (fun u => u.elim) (fun v _ _ => by dsimp only [M₁]; have := hcard_pos v; positivity)
  have hpos₂ : M₂.IsPositive :=
    isPositive_of_pos (fun u => u.elim) (fun v o lat => hpV₂_pos v o lat)
  have hQ_empty : ∀ (M : CausalModel G D) (S : Finset V) (o : ObsAssign D),
      M.Q S o = ∏ v ∈ S, M.pV v o (fun u => u.elim) := by
    intro M S o
    let _ := M.finU
    have : Unique (∀ u : Empty, M.DomU u) :=
      { default := fun u => u.elim, uniq := fun l => funext fun u => u.elim }
    unfold CausalModel.Q
    rw [Fintype.sum_unique]
    have hdef : (@default (∀ u : Empty, M.DomU u) _) = fun u => u.elim := funext fun u => u.elim
    have hpu : (∏ u : Empty, M.pU u (Empty.elim u)) = 1 :=
      Finset.prod_eq_one (fun u _ => u.elim)
    rw [hdef, hpu, mul_one]
  -- Exact closed-form scope difference `M₂.Q P o - M₁.Q P o`.
  have hDiffQ : ∀ (P : Finset V) (o : ObsAssign D),
      M₂.Q P o - M₁.Q P o =
        if v₀ ∈ P then
          (∏ v ∈ P.erase v₀, (1 / (Fintype.card (D.Dom v) : ℝ))) *
            ε * c v₀ (o v₀) * (∏ w ∈ paSet G {v₀}, c w (o w))
        else 0 := by
    intro P o
    rw [hQ_empty M₂ P o, hQ_empty M₁ P o]
    by_cases hv₀P : v₀ ∈ P
    · rw [ite_eq_left hv₀P]
      conv_lhs =>
        rw [← Finset.insert_erase hv₀P, Finset.prod_insert (Finset.notMem_erase v₀ P),
            Finset.prod_insert (Finset.notMem_erase v₀ P)]
      have hrest2 : (∏ v ∈ P.erase v₀, M₂.pV v o (fun u => u.elim)) =
          ∏ v ∈ P.erase v₀, (1 / (Fintype.card (D.Dom v) : ℝ)) := by
        apply Finset.prod_congr rfl; intro v hv
        dsimp only [M₂, pV₂]; rw [ite_eq_right (Finset.mem_erase.mp hv).1]
      have hrest1 : (∏ v ∈ P.erase v₀, M₁.pV v o (fun u => u.elim)) =
          ∏ v ∈ P.erase v₀, (1 / (Fintype.card (D.Dom v) : ℝ)) := rfl
      rw [hrest2, hrest1]
      dsimp only [M₂, M₁, pV₂]; rw [ite_eq_left rfl]; ring
    · rw [ite_eq_right hv₀P]
      have hsame : (∏ v ∈ P, M₂.pV v o (fun u => u.elim)) =
          ∏ v ∈ P, M₁.pV v o (fun u => u.elim) := by
        apply Finset.prod_congr rfl; intro v hv
        have hne : v ≠ v₀ := fun h => hv₀P (h ▸ hv)
        dsimp only [M₂, M₁, pV₂]; rw [ite_eq_right hne]
      rw [hsame, sub_self]
  -- Summing a function whose `z`-marginal vanishes over any set `Z ∋ z` yields `0`.
  have hSumKill : ∀ {Z : Finset V} {z : V}, z ∈ Z →
      ∀ {f : ObsAssign D → ℝ}, (∀ o, ∑ x : D.Dom z, f (Function.update o z x) = 0) →
      ∀ obs, sumOverSet Z f obs = 0 := by
    intro Z z hz f hf obs
    have hEqZ : Z = Z.erase z ∪ {z} := by
      ext v; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      by_cases hv : v = z
      · subst hv; simp [hz]
      · simp [hv]
    have hDisjZ : Disjoint (Z.erase z) {z} := by simp
    rw [hEqZ, sumOverSet_union_disjoint hDisjZ]
    have hInner : ∀ o, sumOverSet {z} f o = 0 := fun o => by
      rw [show ({z} : Finset V) = insert z ∅ from rfl, sumOverSet_insert (by simp)]
      simp_rw [sumOverSet_empty]
      exact hf o
    rw [sumOverSet_congr (fun o _ => hInner o)]
    unfold sumOverSet; simp
  -- Verify exact agreement on every premise `p ∈ 𝒟`.
  intro hid
  have hAgree : ∀ p ∈ 𝒟, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs := by
    intro ⟨X, Y⟩ hp obs
    set P : Finset V := Finset.univ \ Y
    set Z : Finset V := Finset.univ \ (X ∪ Y)
    have hDiffQuery : M₂.QXY X Y obs - M₁.QXY X Y obs =
        sumOverSet Z (fun o => M₂.Q P o - M₁.Q P o) obs := by
      rw [M₂.QXY_eq_sumOver, M₁.QXY_eq_sumOver, ← sumOverSet_eq_sumOver, ← sumOverSet_eq_sumOver]
      unfold sumOverSet
      rw [Finset.sum_sub_distrib]
    suffices h0 : sumOverSet Z (fun o => M₂.Q P o - M₁.Q P o) obs = 0 by linarith
    by_cases hv₀P : v₀ ∈ P
    · by_cases hv₀X : v₀ ∈ X
      · -- Case 3: `v₀ ∈ X` ⇒ some parent `w₀ ∈ paSet G {v₀}` lies outside `X ∪ Y`, hence in `Z`.
        rcases Finset.not_subset.mp (hv₀Fail (X, Y) hp hv₀X) with ⟨w₀, hw₀Pa, hw₀NotXY⟩
        have hw₀Z : w₀ ∈ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w₀, hw₀NotXY⟩
        have hw₀ne : w₀ ≠ v₀ := fun h => hv₀_not_pa (h ▸ hw₀Pa)
        refine hSumKill hw₀Z (fun o => ?_) obs
        have hrew : ∀ x : D.Dom w₀,
            M₂.Q P (Function.update o w₀ x) - M₁.Q P (Function.update o w₀ x) =
            c w₀ x * ((∏ v ∈ P.erase v₀, (1 / (Fintype.card (D.Dom v) : ℝ))) *
              ε * c v₀ (o v₀) * (∏ w ∈ (paSet G {v₀}).erase w₀, c w (o w))) := by
          intro x
          rw [hDiffQ P (Function.update o w₀ x), ite_eq_left hv₀P,
              Function.update_of_ne (Ne.symm hw₀ne)]
          have hpaSplit : (∏ w ∈ paSet G {v₀}, c w (Function.update o w₀ x w)) =
              c w₀ x * ∏ w ∈ (paSet G {v₀}).erase w₀, c w (o w) := by
            conv_lhs =>
              rw [← Finset.insert_erase hw₀Pa, Finset.prod_insert (Finset.notMem_erase w₀ _),
                  Function.update_self]
            congr 1
            apply Finset.prod_congr rfl; intro w hw
            rw [Function.update_of_ne (Finset.mem_erase.mp hw).1]
          rw [hpaSplit]; ring
        simp_rw [hrew, ← Finset.sum_mul, hc_sum w₀, zero_mul]
      · -- Case 2: `v₀ ∈ P` and `v₀ ∉ X` ⇒ `v₀ ∈ Z`, so summing out `v₀` kills `c v₀`.
        have hv₀NotY : v₀ ∉ Y := (Finset.mem_sdiff.mp hv₀P).2
        have hv₀Z : v₀ ∈ Z :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₀, by simp [hv₀X, hv₀NotY]⟩
        refine hSumKill hv₀Z (fun o => ?_) obs
        have hrew : ∀ x : D.Dom v₀,
            M₂.Q P (Function.update o v₀ x) - M₁.Q P (Function.update o v₀ x) =
            c v₀ x * ((∏ v ∈ P.erase v₀, (1 / (Fintype.card (D.Dom v) : ℝ))) *
              ε * (∏ w ∈ paSet G {v₀}, c w (o w))) := by
          intro x
          rw [hDiffQ P (Function.update o v₀ x), ite_eq_left hv₀P, Function.update_self]
          have hpaEq : (∏ w ∈ paSet G {v₀}, c w (Function.update o v₀ x w)) =
              ∏ w ∈ paSet G {v₀}, c w (o w) := by
            apply Finset.prod_congr rfl; intro w hw
            have hwne : w ≠ v₀ := fun h => hv₀_not_pa (h ▸ hw)
            rw [Function.update_of_ne hwne]
          rw [hpaEq]; ring
        simp_rw [hrew, ← Finset.sum_mul, hc_sum v₀, zero_mul]
    · -- Case 1: `v₀ ∈ Y` ⇒ `v₀ ∉ P`, so `M₂.Q P = M₁.Q P` identically.
      rw [sumOverSet_congr (fun o _ => by rw [hDiffQ P o, ite_eq_right hv₀P])]
      unfold sumOverSet; simp
  -- Evaluate target separation at `obs₀ := a₀` (zero vertices summed out since `X_T = univ \ Y_T`).
  have hTargEq := hid M₁ M₂ hpos₁ hpos₂ hAgree a₀
  rw [M₁.QXY_eq_sumOver, M₂.QXY_eq_sumOver, ← sumOverSet_eq_sumOver, ← sumOverSet_eq_sumOver] at hTargEq
  have hZ_empty : Finset.univ \ (X_T ∪ Y_T) = ∅ := by
    ext v; rw [hFull]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.notMem_empty, iff_false]
    tauto
  rw [hZ_empty, sumOverSet_empty, sumOverSet_empty, ← hFull] at hTargEq
  have hDiffT := hDiffQ X_T a₀
  rw [ite_eq_left hv₀T, hc_a0 v₀, mul_one,
      Finset.prod_eq_one (fun w _ => hc_a0 w), mul_one] at hDiffT
  have hpos_gap : 0 < (∏ v ∈ X_T.erase v₀, (1 / (Fintype.card (D.Dom v) : ℝ))) * ε :=
    mul_pos (Finset.prod_pos (fun v _ => by have := hcard_pos v; positivity)) hε_pos
  linarith

/-- **Headline Theorem 3a (Fixed-Domain `|D_v| ≥ 2` Equivalence for Fully-Reported DAG Targets):**
On any finite Markovian DAG `G`, for any disjoint premise family `𝒟` and any fully-reported
interventional target `(X_T, Y_T)` (`X_T = univ \ Y_T`), on any finite domain `D` with
`∀ v, 2 ≤ |D.Dom v|`, `PGIdentifiableOn G D 𝒟 X_T Y_T ↔ DAGFullyReportedCovered G 𝒟 X_T`. -/
theorem dag_fullyReported_PGIdentifiableOn_iff
    {G : SemiMarkovianGraph V Empty} {D : ObsDomain V}
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (hDisjD : ∀ p ∈ 𝒟, Disjoint p.1 p.2)
    (hFull : X_T = Finset.univ \ Y_T)
    (hCard : ∀ v : V, 2 ≤ Fintype.card (D.Dom v)) :
    PGIdentifiableOn G D 𝒟 X_T Y_T ↔ DAGFullyReportedCovered G 𝒟 X_T :=
  ⟨fun h => by
    by_contra hno
    exact dag_fullyReported_not_PGIdentifiableOn_of_not_covered hFull hCard hno h,
   fun h => (dag_fullyReported_TC_of_covered hDisjD hFull h).sound D⟩

/-- **Headline Theorem 3b (All-Domain 5-Way Equivalence Closing Goal 2A Gap B for All
Fully-Reported Interventional Targets on All Finite DAGs):**
`TCIdentifies ↔ GeneralTNGenInvIdentifies ↔ CrossScopeIdentifiable ↔ PGIdentifiable ↔ DAGFullyReportedCovered`! -/
theorem dag_fullyReported_allDomain_equiv
    {G : SemiMarkovianGraph V Empty}
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (hDisjD : ∀ p ∈ 𝒟, Disjoint p.1 p.2)
    (hFull : X_T = Finset.univ \ Y_T) :
    (TCIdentifies G 𝒟 X_T Y_T ↔ PGIdentifiable G 𝒟 X_T Y_T) ∧
    (GeneralTNGenInvIdentifies G 𝒟 X_T Y_T ↔ PGIdentifiable G 𝒟 X_T Y_T) ∧
    (CrossScopeIdentifiable G 𝒟 X_T Y_T ↔ PGIdentifiable G 𝒟 X_T Y_T) ∧
    (PGIdentifiable G 𝒟 X_T Y_T ↔ DAGFullyReportedCovered G 𝒟 X_T) := by
  have hPG_cov : PGIdentifiable G 𝒟 X_T Y_T ↔ DAGFullyReportedCovered G 𝒟 X_T :=
    ⟨fun h => by
      by_contra hno
      exact dag_fullyReported_not_PGIdentifiableOn_of_not_covered hFull
        (fun _ => by simp [binObsDom]) hno (h (binObsDom V)),
     fun h => (dag_fullyReported_TC_of_covered hDisjD hFull h).sound⟩
  refine ⟨⟨TCIdentifies.sound,
      fun h => dag_fullyReported_TC_of_covered hDisjD hFull (hPG_cov.mp h)⟩,
    ⟨GeneralTNGenInvIdentifies.sound,
      fun h => dag_fullyReported_GeneralTNGenInv_of_covered hDisjD hFull (hPG_cov.mp h)⟩,
    ⟨CrossScopeIdentifiable.imp_PGIdentifiable,
      fun h => dag_fullyReported_CrossScope_of_covered hDisjD hFull (hPG_cov.mp h)⟩,
    hPG_cov⟩

end DAGFullyReportedGapB

/-! ==========================================================================
## Part 4 — Scale-Invariance of `HyperTNEntails` Twins & Regular-at-Zero
##          Polynomial Involution-Decoder No-Go (Zero `Analysis` Imports!)
========================================================================== -/

section RegularAtZeroDecoderNoGo

/-! ### 4a. Homogeneity & Scale-Invariance of `HyperTNEntails` Separating Twins -/

/-- Scaling every site tensor `T e` uniformly by `c : ℝ` scales every sub-network contraction
`evalSubTN inc T A O` by `c ^ A.card`. -/
theorem hyperTN_scale_evalSubTN {E L : Type} [DecidableEq L] {Dom : L → Type}
    [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, HNTensor Dom (inc e))
    (c : ℝ) (A : Finset E) (O : Finset L) (x : LegAssign Dom O) :
    evalSubTN inc (c • T) A O x = c ^ A.card * evalSubTN inc T A O x := by
  unfold evalSubTN
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro w _
  have hsmul : ∀ (e : A) (y : LegAssign Dom (inc e.val)), (c • T) e.val y = c * T e.val y :=
    fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul]
  simp_rw [hsmul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]

/-- Scaling every site tensor `T e` uniformly by `c : ℝ` scales the full contraction
`evalFullTN inc T O` by `c ^ Fintype.card E`. -/
theorem hyperTN_scale_evalFullTN {E L : Type} [Fintype E] [DecidableEq L] {Dom : L → Type}
    [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, HNTensor Dom (inc e))
    (c : ℝ) (O : Finset L) (x : LegAssign Dom O) :
    evalFullTN inc (c • T) O x = c ^ Fintype.card E * evalFullTN inc T O x := by
  unfold evalFullTN
  rw [hyperTN_scale_evalSubTN, Finset.card_univ]

/-- **Scale-Invariance of Separating Twins (`hyperTN_scale_preserves_twin`):**
For any `c ≠ 0`, if `(T₁, T₂)` is a separating twin for `(inc, Prem)`, then `(c • T₁, c • T₂)`
is also a separating twin for `(inc, Prem)` — approaching `(0, 0)` as `c → 0`. -/
theorem hyperTN_scale_preserves_twin {E L : Type} [Fintype E] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (T₁ T₂ : ∀ e : E, HNTensor Dom (inc e))
    (hPrem : ∀ p ∈ Prem, evalSubTN inc T₁ p.1 p.2 = evalSubTN inc T₂ p.1 p.2)
    (hSep : evalFullTN inc T₁ ∅ ≠ evalFullTN inc T₂ ∅)
    {c : ℝ} (hc : c ≠ 0) :
    (∀ p ∈ Prem, evalSubTN inc (c • T₁) p.1 p.2 = evalSubTN inc (c • T₂) p.1 p.2) ∧
    evalFullTN inc (c • T₁) ∅ ≠ evalFullTN inc (c • T₂) ∅ := by
  refine ⟨fun p hp => ?_, fun hEq => hSep ?_⟩
  · funext x
    rw [hyperTN_scale_evalSubTN, hyperTN_scale_evalSubTN, hPrem p hp]
  · funext x
    have hx := congrFun hEq x
    rw [hyperTN_scale_evalFullTN, hyperTN_scale_evalFullTN] at hx
    exact mul_left_cancel₀ (pow_ne_zero (Fintype.card E) hc) hx

/-! ### 4b. Real Idempotent Trace = Rank & Vanishing Criterion -/

/-- Every real idempotent matrix `P * P = P` has trace equal to the dimension of its range. -/
theorem real_idempotent_trace_eq_finrank {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (hIdem : P * P = P) :
    P.trace = (Module.finrank ℝ (LinearMap.range (Matrix.toLin' P)) : ℝ) := by
  let f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.toLin' P
  have htr : P.trace = basisTrace (Pi.basisFun ℝ (Fin n)) f := by
    unfold Matrix.trace Matrix.diag basisTrace
    apply Finset.sum_congr rfl; intro i _
    rw [Pi.basisFun_repr, Pi.basisFun_apply]
    dsimp only [f]
    rw [Matrix.toLin'_apply]
    unfold Matrix.mulVec dotProduct
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hf2 : ∀ x : Fin n → ℝ, f (f x) = f x := fun x => by
    dsimp only [f]
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hIdem]
  let U : Submodule ℝ (Fin n → ℝ) := LinearMap.range f
  let N : Submodule ℝ (Fin n → ℝ) := LinearMap.ker f
  have hDisj : Disjoint U N := by
    rw [Submodule.disjoint_def]
    rintro y ⟨x, rfl⟩ hyN
    exact (hf2 x).symm.trans (LinearMap.mem_ker.mp hyN)
  have hCodisj : Codisjoint U N := by
    rw [codisjoint_iff, eq_top_iff]
    intro x _
    refine Submodule.mem_sup.mpr ⟨f x, ⟨x, rfl⟩, x - f x, ?_, by abel⟩
    rw [LinearMap.mem_ker, map_sub, hf2 x, sub_self]
  have hUN : IsCompl U N := ⟨hDisj, hCodisj⟩
  have hU : ∀ u ∈ U, f u ∈ U := fun u _ => ⟨u, rfl⟩
  rw [htr, basisTrace_add_of_isCompl (Pi.basisFun ℝ (Fin n)) hUN f hU]
  have htrU : basisTrace (Module.finBasis ℝ U) (f.restrict (fun u hu => hU u hu)) =
      (Module.finrank ℝ U : ℝ) := by
    unfold basisTrace
    have hterm : ∀ i : Fin (Module.finrank ℝ U),
        (Module.finBasis ℝ U).repr
          ((f.restrict (fun u hu => hU u hu)) (Module.finBasis ℝ U i)) i = 1 := by
      intro i
      have hfix : (f.restrict (fun u hu => hU u hu)) (Module.finBasis ℝ U i) =
          Module.finBasis ℝ U i := by
        apply Subtype.ext
        rcases (Module.finBasis ℝ U i).2 with ⟨x, hx⟩
        change f (Module.finBasis ℝ U i).val = (Module.finBasis ℝ U i).val
        rw [← hx, hf2 x]
      rw [hfix, Module.Basis.repr_self, Finsupp.single_eq_same]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have htrN : basisTrace (Module.finBasis ℝ N)
      ((N.projectionOnto U hUN.symm).comp (f.comp N.subtype)) = 0 := by
    unfold basisTrace
    apply Finset.sum_eq_zero; intro j _
    have h0 : ((N.projectionOnto U hUN.symm).comp (f.comp N.subtype))
        (Module.finBasis ℝ N j) = 0 := by
      change N.projectionOnto U hUN.symm (f (Module.finBasis ℝ N j).val) = 0
      rw [LinearMap.mem_ker.mp (Module.finBasis ℝ N j).2, map_zero]
    rw [h0, map_zero, Finsupp.zero_apply]
  rw [htrU, htrN, add_zero]

/-- A real idempotent matrix vanishes iff its trace vanishes. -/
theorem real_idempotent_eq_zero_iff_trace_eq_zero {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (hIdem : P * P = P) :
    P = 0 ↔ P.trace = 0 := by
  constructor
  · rintro rfl; simp [Matrix.trace, Matrix.diag]
  · intro htr
    rw [real_idempotent_trace_eq_finrank P hIdem, Nat.cast_eq_zero] at htr
    have hbot : LinearMap.range (Matrix.toLin' P) = ⊥ := Submodule.finrank_eq_zero.mp htr
    ext i j
    have hmem : Matrix.toLin' P (Pi.single j (1 : ℝ)) ∈ (⊥ : Submodule ℝ (Fin n → ℝ)) :=
      hbot ▸ ⟨Pi.single j 1, rfl⟩
    have hvec : Matrix.toLin' P (Pi.single j (1 : ℝ)) = 0 := (Submodule.mem_bot ℝ).mp hmem
    have hval : (Matrix.toLin' P (Pi.single j (1 : ℝ))) i = 0 := congrFun hvec i
    rw [Matrix.toLin'_apply] at hval
    unfold Matrix.mulVec dotProduct at hval
    rw [Finset.sum_eq_single j] at hval
    · simpa [Pi.single_apply] using hval
    · intro k _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ j) h

/-! ### 4c. Regular-at-Zero Polynomial Involution-Decoder No-Go -/

/-- Entrywise evaluation of a polynomial matrix `J : Matrix (Fin n) (Fin n) (Polynomial ℝ)`
at a real scalar `c : ℝ`. -/
noncomputable def evalPolyMatrix {n : ℕ}
    (J : Matrix (Fin n) (Fin n) (Polynomial ℝ)) (c : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  J.map (Polynomial.eval c)

lemma evalPolyMatrix_mul {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (Polynomial ℝ)) (c : ℝ) :
    evalPolyMatrix (A * B) c = evalPolyMatrix A c * evalPolyMatrix B c := by
  ext i j
  simp only [evalPolyMatrix, Matrix.map_apply, Matrix.mul_apply]
  rw [← Polynomial.coe_evalRingHom, map_sum]
  apply Finset.sum_congr rfl; intro k _
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul]

lemma evalPolyMatrix_one {n : ℕ} (c : ℝ) :
    evalPolyMatrix (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ)) c = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [evalPolyMatrix]
  · simp [evalPolyMatrix, Matrix.one_apply_ne hij]

private lemma poly_eq_zero_of_eval_ne_zero {p : Polynomial ℝ}
    (h : ∀ c : ℝ, c ≠ 0 → Polynomial.eval c p = 0) : p = 0 := by
  by_contra hnz
  let f : ℕ → ℝ := fun k => (k : ℝ) + 1
  have hfInj : Function.Injective f := fun a b hab => by
    dsimp only [f] at hab
    exact_mod_cast (by linarith : (a : ℝ) = (b : ℝ))
  have hInf : Set.Infinite (Set.range f) := Set.infinite_range_of_injective hfInj
  have hSub : Set.range f ⊆ (p.roots.toFinset : Set ℝ) := by
    rintro _ ⟨k, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hnz]
    exact h (f k) (by dsimp only [f]; positivity)
  exact hInf (Set.Finite.subset (Finset.finite_toSet _) hSub)

private lemma poly_eq_const_of_eval_in_finset {q : Polynomial ℝ} {S : Finset ℝ}
    (h : ∀ c : ℝ, c ≠ 0 → Polynomial.eval c q ∈ S) :
    ∃ r ∈ S, q = Polynomial.C r := by
  let P : Polynomial ℝ := ∏ r ∈ S, (q - Polynomial.C r)
  have hP0 : P = 0 := by
    apply poly_eq_zero_of_eval_ne_zero
    intro c hc
    dsimp only [P]
    rw [← Polynomial.coe_evalRingHom, map_prod]
    exact Finset.prod_eq_zero (h c hc) (by simp)
  rcases Finset.prod_eq_zero_iff.mp hP0 with ⟨r, hrS, hr0⟩
  exact ⟨r, hrS, sub_eq_zero.mp hr0⟩

private lemma idempotent_of_involution {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M * M = 1) :
    (((1 : ℝ) / 2) • (1 - M)) * (((1 : ℝ) / 2) • (1 - M)) = ((1 : ℝ) / 2) • (1 - M) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hM]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

private lemma half_one_sub_eq_zero_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ((1 : ℝ) / 2) • (1 - M) = 0 ↔ M = 1 := by
  constructor
  · intro h
    ext i j
    have hij := congrFun (congrFun h i) j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul] at hij
    linarith
  · rintro rfl
    simp

private lemma evalPolyMatrix_trace_half_one_sub {n : ℕ}
    (J : Matrix (Fin n) (Fin n) (Polynomial ℝ)) (c : ℝ) :
    Polynomial.eval c ((1 - J).trace * Polynomial.C ((1 : ℝ) / 2)) =
      (((1 : ℝ) / 2) • (1 - evalPolyMatrix J c)).trace := by
  rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
  unfold Matrix.trace Matrix.diag
  rw [← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  simp only [Polynomial.coe_evalRingHom, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply_eq, smul_eq_mul, evalPolyMatrix, Matrix.map_apply,
    Polynomial.eval_sub, Polynomial.eval_one]

/-- A polynomial matrix family that is an involution (`J(c)² = I`) at every nonzero `c ≠ 0`
satisfies `J * J = 1` identically as a polynomial matrix (and hence at `c = 0` as well). -/
theorem poly_involution_sq_eq_one {n : ℕ}
    (J : Matrix (Fin n) (Fin n) (Polynomial ℝ))
    (hInv : ∀ c : ℝ, c ≠ 0 → evalPolyMatrix J c * evalPolyMatrix J c = 1) :
    J * J = 1 := by
  apply Matrix.ext; intro i j
  apply sub_eq_zero.mp
  apply poly_eq_zero_of_eval_ne_zero
  intro c hc
  rw [Polynomial.eval_sub]
  have h1 : Polynomial.eval c ((J * J) i j) = (evalPolyMatrix (J * J) c) i j := rfl
  have h2 : Polynomial.eval c ((1 : Matrix (Fin n) (Fin n) (Polynomial ℝ)) i j) =
      (evalPolyMatrix (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ)) c) i j := rfl
  rw [h1, h2, evalPolyMatrix_mul, evalPolyMatrix_one, hInv c hc, sub_self]

lemma poly_involution_eval_all {n : ℕ}
    (J : Matrix (Fin n) (Fin n) (Polynomial ℝ))
    (hInv : ∀ c : ℝ, c ≠ 0 → evalPolyMatrix J c * evalPolyMatrix J c = 1) (c : ℝ) :
    evalPolyMatrix J c * evalPolyMatrix J c = 1 := by
  rw [← evalPolyMatrix_mul, poly_involution_sq_eq_one J hInv, evalPolyMatrix_one]

/-- **Constant Idempotent-Trace Theorem (`poly_involution_trace_const`):**
For any polynomial matrix family `J : Matrix (Fin n) (Fin n) (Polynomial ℝ)` that is an
involution at every `c ≠ 0`, the negative-eigenspace projector trace
`((1 - J).trace * C (1/2))` is a constant integer `r ∈ {0, …, n}` across ALL `c ∈ ℝ`
(including `c = 0`)! -/
theorem poly_involution_trace_const {n : ℕ}
    (J : Matrix (Fin n) (Fin n) (Polynomial ℝ))
    (hInv : ∀ c : ℝ, c ≠ 0 → evalPolyMatrix J c * evalPolyMatrix J c = 1) :
    ∃ r : ℕ, r ≤ n ∧
      (1 - J).trace * Polynomial.C ((1 : ℝ) / 2) = Polynomial.C (r : ℝ) ∧
      ∀ c : ℝ, (((1 : ℝ) / 2) • (1 - evalPolyMatrix J c)).trace = (r : ℝ) := by
  let q : Polynomial ℝ := (1 - J).trace * Polynomial.C ((1 : ℝ) / 2)
  let S : Finset ℝ := (Finset.range (n + 1)).image (Nat.cast : ℕ → ℝ)
  have hInS : ∀ c : ℝ, c ≠ 0 → Polynomial.eval c q ∈ S := by
    intro c hc
    dsimp only [q]
    rw [evalPolyMatrix_trace_half_one_sub J c]
    set P : Matrix (Fin n) (Fin n) ℝ := ((1 : ℝ) / 2) • (1 - evalPolyMatrix J c)
    have hIdem : P * P = P := idempotent_of_involution (evalPolyMatrix J c) (hInv c hc)
    rw [real_idempotent_trace_eq_finrank P hIdem]
    have hle : Module.finrank ℝ (LinearMap.range (Matrix.toLin' P)) ≤ n := by
      calc Module.finrank ℝ (LinearMap.range (Matrix.toLin' P))
          ≤ Module.finrank ℝ (Fin n → ℝ) := Submodule.finrank_le _
        _ = n := by
            rw [Module.finrank_pi_fintype, Finset.sum_const, smul_eq_mul,
                Module.finrank_self, mul_one, Finset.card_univ, Fintype.card_fin]
    exact Finset.mem_image.mpr ⟨Module.finrank ℝ (LinearMap.range (Matrix.toLin' P)),
      Finset.mem_range.mpr (Nat.lt_succ_of_le hle), rfl⟩
  rcases poly_eq_const_of_eval_in_finset hInS with ⟨x, hxS, hq⟩
  rcases Finset.mem_image.mp hxS with ⟨r, hr, rfl⟩
  have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  refine ⟨r, hrle, hq, fun c => ?_⟩
  rw [← evalPolyMatrix_trace_half_one_sub J c]
  change Polynomial.eval c q = (r : ℝ)
  rw [hq, Polynomial.eval_C]

/-- **Regular-at-Zero Polynomial Involution-Decoder No-Go (`poly_involution_ne_one_at_zero_iff`):**
A polynomial matrix involution family `J(c)` (`J(c)² = I` for all `c ≠ 0`) is nontrivial at `c = 1`
(`J(1) ≠ I`) IF AND ONLY IF it remains nontrivial at `c = 0` (`J(0) ≠ I`)!
Combined with `hyperTN_scale_preserves_twin`, no regular-at-zero polynomial decoder can map
every separating twin `(c • T₁, c • T₂)` to a nontrivial involution while collapsing to `I` at `0`. -/
theorem poly_involution_ne_one_at_zero_iff {n : ℕ}
    (J : Matrix (Fin n) (Fin n) (Polynomial ℝ))
    (hInv : ∀ c : ℝ, c ≠ 0 → evalPolyMatrix J c * evalPolyMatrix J c = 1) :
    evalPolyMatrix J 0 ≠ 1 ↔ evalPolyMatrix J 1 ≠ 1 := by
  rcases poly_involution_trace_const J hInv with ⟨_, _, _, htr⟩
  have h0_idem := idempotent_of_involution (evalPolyMatrix J 0) (poly_involution_eval_all J hInv 0)
  have h1_idem := idempotent_of_involution (evalPolyMatrix J 1) (poly_involution_eval_all J hInv 1)
  have hEqIff : evalPolyMatrix J 0 = 1 ↔ evalPolyMatrix J 1 = 1 := by
    rw [← half_one_sub_eq_zero_iff,
        real_idempotent_eq_zero_iff_trace_eq_zero _ h0_idem,
        htr 0, ← htr 1,
        ← real_idempotent_eq_zero_iff_trace_eq_zero _ h1_idem,
        half_one_sub_eq_zero_iff]
  exact not_congr hEqIff

/-- General-scale form of the regular-at-zero no-go: `J(c) ≠ 1 ↔ J(0) ≠ 1` for every `c : ℝ`. -/
theorem poly_involution_ne_one_iff_at_zero {n : ℕ}
    (J : Matrix (Fin n) (Fin n) (Polynomial ℝ))
    (hInv : ∀ c : ℝ, c ≠ 0 → evalPolyMatrix J c * evalPolyMatrix J c = 1) (c : ℝ) :
    evalPolyMatrix J c ≠ 1 ↔ evalPolyMatrix J 0 ≠ 1 := by
  rcases poly_involution_trace_const J hInv with ⟨_, _, _, htr⟩
  have hc_idem := idempotent_of_involution (evalPolyMatrix J c) (poly_involution_eval_all J hInv c)
  have h0_idem := idempotent_of_involution (evalPolyMatrix J 0) (poly_involution_eval_all J hInv 0)
  have hEqIff : evalPolyMatrix J c = 1 ↔ evalPolyMatrix J 0 = 1 := by
    rw [← half_one_sub_eq_zero_iff,
        real_idempotent_eq_zero_iff_trace_eq_zero _ hc_idem,
        htr c, ← htr 0,
        ← real_idempotent_eq_zero_iff_trace_eq_zero _ h0_idem,
        half_one_sub_eq_zero_iff]
  exact not_congr hEqIff

end RegularAtZeroDecoderNoGo

end Parts34Opens

end Causality.TCDoubleTriangleCutoffAndWalshObstruction
