import Causality.TCRationalTransportAndFieldAffRelNoGo
import Causality.TCTheta222AndFigure8ClosedLobes
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Schreier
import Mathlib.LinearAlgebra.Projection

/-!
# Characteristic-Zero Field Equivalence, 7-Site Delayed `d = 2` Field Gate, Span-Saturated Determinant-1 Ratio-Decoder No-Go, Free-Edge Width Elimination, and Long-Arm Separate-Hub Double-Coset Criterion
(`TCFieldEquivPointJoinAndSaturatedNoGo` — Module #138)

Formalizes Round 14c (`14c.md`, `14c-field-gate.md`, `14c-long-arms.md`) with zero `sorry`,
zero `native_decide`, zero custom axioms, and zero `Analysis` imports:

## Part 1 — Characteristic-Zero Field Equivalence & Exact Minimality of Real/Complex Gaps
- `PremInternallyConnected`: every premise `(A, O) ∈ Prem` has a single internal-leg component `A`.
- `internallyConnected_charZero_entails_equiv`: for ANY two char-0 fields `K, k` and any
  boundary-closed internally-connected premise family, `HyperTNEntailsK K inc Prem ↔ HyperTNEntailsK k inc Prem`.
- `degreeTwo_charZero_entails_equiv`: on ANY finite hypergraph with max leg degree `≤ 2` and
  factor-connected exact-boundary premises, `HyperTNEntailsK K inc Prem ↔ HyperTNEntailsK k inc Prem`.
- `le3_premises_real_complex_iff`: whenever `Prem.card ≤ 3` (boundary-closed), `ℝ`-entailment ↔ `ℂ`-entailment.
- `fewFactors_real_complex_iff`: whenever `Fintype.card E ≤ 3` (exact-boundary), `ℝ`-entailment ↔ `ℂ`-entailment.
- `fourSite_deg3_minimal_gap`: concrete 4-site, 4-premise, 2-leg, max-degree-3 hypergraph attaining
  all three lower bounds simultaneously (`HyperTNEntailsK ℝ ∧ ¬ HyperTNEntailsK ℂ`).
- `hadamard_det_sq_le`, `binary_minor_bound_le3`, `binary_minor_bound_four`,
  `fourSite_singleLeg_real_complex_classification`: complete `S₄`-orbit classification of proper-scope
  families on 4 sites sharing a single leg having a real/complex gap.

## Part 2 — Pointed Substitution & 7-Site Delayed Real-vs-Complex `d = 2` Field Separation
- `PointJoinSite`, `pointJoinInc`, `pointJoinScopes`, `pointJoinPrem`.
- `pointJoin_entails_of_left`, `pointJoin_entailsLE_of_right`, `pointJoin_twinLE_of_matching_targets`.
- Concrete 7-site, 8-premise joined network (`sevenInc`, `sevenScopes`, `sevenPrem`):
  - `sevenSite_entails_real`: `HyperTNEntailsK ℝ sevenInc sevenPrem` (all dimensions);
  - `sevenSite_entails_complex_dim1`: `¬ TwinLE ℂ sevenInc sevenPrem 1`;
  - `sevenSite_twin_complex_dim2`: `TwinLE ℂ sevenInc sevenPrem 2` (targets `2 ≠ 8`).

## Part 3 — Span-Saturated, Port-Disconnecting Determinant-1 Matrix-Block Ratio-Decoder No-Go
- `EvenOffCapOddOnScope`, `saturatedMatrixBlock`: rational `2 × 2` determinant-1 matrix block
  (`V = [[1, 1], [t, 1 + t]]`, `U = J V J`, `D = U V⁻¹`, `det D = 1`, `tr D = c + c⁻¹`,
  targets `(1, 1)`, closed-form readout `f_c n = (c^n + c * (c⁻¹)^n) / (c + 1)`).
- `annihilator_append_four_modes`, `saturated_append_four_modes_not_projectiveTorsion`: appending
  two opposite-sign blocks (`c, b > 1`) preserves all premises and full targets identically while
  injecting four modes ruling out every projective torsion law `D^k = λ I`.
- `saturated4_portDisconn_witness`: concrete 4-factor port-disconnecting, integrally span-saturated
  witness (`1_S = 1_univ - 1_O`, pre-existing twin targets `-1 ≠ +1`, exact `4 × 4` Hankel
  determinant `625/1944 ≠ 0` at `c = 2, b = 3`).

## Part 4 — Free-Edge Width Elimination, Path-3 Kronecker Obstruction, & Long-Arm Double-Coset Criterion
- `FixedExterior`, `freeEdge_twin_iff`, `freeEdge_width_le`: exact row-span duality criterion and
  width bound `d ≤ 2 * min D_H D_K` for any degree-2 leg `l` with fixed exterior.
- `path3_kronecker_obstruction`: simultaneous-similarity intertwiner equivalence and explicit
  `2 × 2` nilpotent pair `(N, N)` vs `(N, Nᵀ)` (`tr(N N) = 0 ≠ 1 = tr(Nᵀ N)`).
- `SeparateThetaProblem`, `InvertibleArmTwin`, `separateTheta_inv_twin_iff_finiteDoubleCoset`:
  invertible-arm separating twin over char-0 `K` ↔ double-coset separation in a product of finite
  arm groups (via `IsJacobsonRing ℤ` finite-field specialization and regular permutation reps).
- `RibesZalesskiiProp`, `free_times_freeAbelian_doubleCoset_separated_of_RZ`: conditional on
  Ribes–Zalesskii profinite closure in `FreeGroup α`, double-coset separation in
  `FreeGroup α × Multiplicative (Fin r → ℤ)` lifts to a finite product quotient `Q × (Fin r → ZMod N)`.
-/

set_option autoImplicit false

namespace Causality
namespace TCFieldEquivPointJoinAndSaturatedNoGo

open scoped BigOperators Matrix
open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCRealificationAndAffRel
open Causality.TCAffRelLiftAndDiamondSpan
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCTwoPortNoGoAndAbelianCompiler
open Causality.TCRationalTransportAndFieldAffRelNoGo
open Causality.TCTheta222AndFigure8ClosedLobes

/-! ==========================================================================
## Part 1 — Characteristic-Zero Field Equivalence & Exact Minimality of Real/Complex Gaps
========================================================================== -/

section Part1CharZeroEquivAndMinimality

/-! ### 1a. Ring-hom pushforward & Characteristic-Zero Field Equivalence -/

/-- Ring homomorphism pushforward of sub-network contractions `evalSubTNK`. -/
lemma map_evalSubTNK {k K : Type} [Field k] [Field K] (φ : k →+* K)
    {E L : Type} [DecidableEq L] {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, HNTensorK k Dom (inc e))
    (A : Finset E) (O : Finset L) (x : LegAssign Dom O) :
    φ (evalSubTNK inc T A O x) = evalSubTNK (K := K) inc (fun e y => φ (T e y)) A O x := by
  unfold evalSubTNK
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_prod ..

/-- Any field homomorphism `φ : k →+* K` reflects `HyperTNEntailsK`: entailment over `K` implies
entailment over `k`. -/
lemma hyperTNEntailsK_of_ringHom {k K : Type} [Field k] [Field K] (φ : k →+* K)
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (hEnt : HyperTNEntailsK K inc Prem) :
    HyperTNEntailsK k inc Prem := by
  intro Dom _ _ T₁ T₂ hPrem
  funext x
  apply φ.injective
  unfold evalFullTNK
  rw [map_evalSubTNK φ, map_evalSubTNK φ]
  have hPremK : ∀ p ∈ Prem,
      evalSubTNK (K := K) inc (fun e y => φ (T₁ e y)) p.1 p.2 =
        evalSubTNK (K := K) inc (fun e y => φ (T₂ e y)) p.1 p.2 := by
    intro p hp
    funext y
    rw [← map_evalSubTNK φ, ← map_evalSubTNK φ, hPrem p hp]
  exact congrFun (hEnt Dom (fun e y => φ (T₁ e y)) (fun e y => φ (T₂ e y)) hPremK) x

/-- Every premise `(A, O) ∈ Prem` has every internal-leg connected component equal to `A` itself
(vacuously satisfied when `A = ∅`, since `internalComps inc ∅ O = ∅`). -/
def PremInternallyConnected {E L : Type} [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L)) : Prop :=
  ∀ p ∈ Prem, ∀ B ∈ internalComps inc p.1 p.2, B = p.1

/-- Equivalence between `HyperTNEntailsK K` and `HyperTNEntailsK ℚ` for any characteristic-zero
field `K` and any boundary-closed internally-connected premise family. -/
lemma internallyConnected_charZero_entails_iff_rat
    {K : Type} [Field K] [CharZero K]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (hB : ∀ p ∈ Prem, IsBoundaryClosedAny inc p.1 p.2)
    (hC : PremInternallyConnected inc Prem) :
    HyperTNEntailsK K inc Prem ↔ HyperTNEntailsK ℚ inc Prem := by
  constructor
  · exact hyperTNEntailsK_of_ringHom (Rat.castHom K)
  · intro hQ
    by_contra hNotK
    unfold HyperTNEntailsK at hNotK
    push Not at hNotK
    rcases hNotK with ⟨Dom, hFin, hDec, T₁, T₂, hPrem, hNeq⟩
    let tw : ComponentTensorTwin K inc Prem :=
      { Dom := Dom
        fin := hFin
        dec := hDec
        T₁ := T₁
        T₂ := T₂
        compPremEq := fun p hp B hBmem => by
          rw [hC p hp B hBmem]
          exact hPrem p hp
        fullNeq := hNeq }
    rcases charZeroComponentTwin_to_rat hB tw with ⟨twQ⟩
    exact twQ.not_hyperTNEntailsK hQ

/-- **HEADLINE THEOREM 1A (`internallyConnected_charZero_entails_equiv`):**
For ANY two characteristic-zero fields `K, k` and any boundary-closed internally-connected premise
family `(inc, Prem)`, `HyperTNEntailsK K inc Prem ↔ HyperTNEntailsK k inc Prem`. -/
theorem internallyConnected_charZero_entails_equiv
    {K k : Type} [Field K] [CharZero K] [Field k] [CharZero k]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (hB : ∀ p ∈ Prem, IsBoundaryClosedAny inc p.1 p.2)
    (hC : PremInternallyConnected inc Prem) :
    HyperTNEntailsK K inc Prem ↔ HyperTNEntailsK k inc Prem :=
  (internallyConnected_charZero_entails_iff_rat hB hC).trans
    (internallyConnected_charZero_entails_iff_rat hB hC).symm

/-- Exact-boundary sub-networks `(A, boundaryLegs inc A)` are always boundary-closed. -/
lemma isBoundaryClosedAny_boundaryLegs {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (A : Finset E) :
    IsBoundaryClosedAny inc A (boundaryLegs inc A) := by
  intro l hl e hle
  rcases Finset.mem_sdiff.mp hl with ⟨hlA, hlNotB⟩
  rcases Finset.mem_biUnion.mp hlA with ⟨e₁, he₁, hle₁⟩
  by_contra heNotA
  exact hlNotB (Finset.mem_filter.mpr ⟨Finset.mem_univ l, ⟨e₁, he₁, hle₁⟩, ⟨e, heNotA, hle⟩⟩)

/-- In a hypergraph where every leg has degree `≤ 2`, any leg shared by two distinct factors inside
`A` cannot belong to `boundaryLegs inc A`. -/
lemma boundaryLegs_not_mem_of_two_distinct_inside {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {l : L}
    (hdl : (Finset.univ.filter (fun e : E => l ∈ inc e)).card ≤ 2)
    {A : Finset E} {a b : E} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hla : l ∈ inc a) (hlb : l ∈ inc b) :
    l ∉ boundaryLegs inc A := by
  intro hlB
  rcases (Finset.mem_filter.mp hlB).2.2 with ⟨c, hcNotA, hlc⟩
  have hac : a ≠ c := fun h => hcNotA (h ▸ ha)
  have hbc : b ≠ c := fun h => hcNotA (h ▸ hb)
  have hsub : ({a, b, c} : Finset E) ⊆ Finset.univ.filter (fun e : E => l ∈ inc e) := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
    rcases he with rfl | rfl | rfl <;> assumption
  have hcard3 : ({a, b, c} : Finset E).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have hle := Finset.card_le_card hsub
  omega

/-- **HEADLINE THEOREM 1B (`degreeTwo_charZero_entails_equiv`):**
On ANY finite hypergraph of maximum leg degree `≤ 2` with factor-connected exact-boundary premises,
`HyperTNEntailsK K inc Prem ↔ HyperTNEntailsK k inc Prem` for ALL characteristic-zero fields `K, k`. -/
theorem degreeTwo_charZero_entails_equiv
    {K k : Type} [Field K] [CharZero K] [Field k] [CharZero k]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (hd : ∀ l : L, (Finset.univ.filter (fun e : E => l ∈ inc e)).card ≤ 2)
    (hc : ∀ p ∈ Prem, IsFactorConn inc p.1)
    (he : ∀ p ∈ Prem, p.2 = boundaryLegs inc p.1) :
    HyperTNEntailsK K inc Prem ↔ HyperTNEntailsK k inc Prem := by
  have hB : ∀ p ∈ Prem, IsBoundaryClosedAny inc p.1 p.2 := fun p hp => by
    rw [he p hp]
    exact isBoundaryClosedAny_boundaryLegs inc p.1
  have hC : PremInternallyConnected inc Prem := by
    classical
    intro p hp B hBmem
    rw [he p hp] at hBmem
    rcases Finset.mem_image.mp hBmem with ⟨e₀, he₀, rfl⟩
    apply Finset.Subset.antisymm (Finset.filter_subset _ _)
    intro e heA
    refine Finset.mem_filter.mpr ⟨heA, ?_⟩
    have hpath := (hc p hp).2 e₀ he₀ e heA
    clear heA
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ huv ih =>
      by_cases huvEq : u = v
      · subst huvEq; exact ih
      · rcases huv with ⟨huA, hvA, ⟨l, hl⟩⟩
        have hlu : l ∈ inc u := (Finset.mem_inter.mp hl).1
        have hlv : l ∈ inc v := (Finset.mem_inter.mp hl).2
        have hlNotB : l ∉ boundaryLegs inc p.1 :=
          boundaryLegs_not_mem_of_two_distinct_inside (hd l) huA hvA huvEq hlu hlv
        have hlInt : l ∈ (p.1.biUnion inc) \ boundaryLegs inc p.1 :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u, huA, hlu⟩, hlNotB⟩
        exact ih.tail ⟨huA, hvA, l, hlInt, hlu, hlv⟩
  exact internallyConnected_charZero_entails_equiv hB hC

/-! ### 1b. Field-Generic Monochromatic Flip & `≤ 3`-Premise / `≤ 3`-Factor Field Equivalence -/

/-- Soundness of a single monochromatic premise flip over ANY field `K`. -/
lemma evalFullTNK_eq_of_monoFlip {K : Type} [Field K] {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (A : Finset E) (O : Finset L)
    (hBdry : boundaryLegs inc A ⊆ O) (hOsub : O ⊆ A.biUnion inc)
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₁ T₂ Tleft Tright : ∀ e : E, HNTensorK K Dom (inc e))
    (hPrem : evalSubTNK inc T₁ A O = evalSubTNK inc T₂ A O)
    (hL_in : ∀ e ∈ A, Tleft e = T₁ e) (hR_in : ∀ e ∈ A, Tright e = T₂ e)
    (hOut : ∀ e, e ∉ A → Tleft e = Tright e) :
    evalFullTNK inc Tleft ∅ = evalFullTNK inc Tright ∅ := by
  funext x₀
  unfold evalFullTNK evalSubTNK
  let All : Finset L := Finset.univ.biUnion inc \ ∅
  let Int : Finset L := A.biUnion inc \ O
  have hIntSub : Int ⊆ All := by
    intro l hl
    rcases Finset.mem_sdiff.mp hl with ⟨hlA, _⟩
    rcases Finset.mem_biUnion.mp hlA with ⟨e, _, hle⟩
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, hle⟩, Finset.notMem_empty l⟩
  have hOAll : O ⊆ All \ Int := by
    intro l hlO
    have hlA := hOsub hlO
    rcases Finset.mem_biUnion.mp hlA with ⟨e, _, hle⟩
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, hle⟩, Finset.notMem_empty l⟩,
       fun h => (Finset.mem_sdiff.mp h).2 hlO⟩
  have hNoOut : ∀ e, e ∉ A → ∀ l ∈ inc e, l ∉ Int := by
    intro e hne l hle hlInt
    rcases Finset.mem_sdiff.mp hlInt with ⟨hlA, hlNoO⟩
    rcases Finset.mem_biUnion.mp hlA with ⟨e₁, he₁, hle₁⟩
    have hB : l ∈ boundaryLegs inc A :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ l, ⟨e₁, he₁, hle₁⟩, ⟨e, hne, hle⟩⟩
    exact hlNoO (hBdry hB)
  let eSplit : LegAssign Dom All ≃ LegAssign Dom (All \ Int) × LegAssign Dom Int :=
    { toFun := fun w =>
        (fun l => w ⟨l.1, (Finset.mem_sdiff.mp l.2).1⟩,
         fun l => w ⟨l.1, hIntSub l.2⟩)
      invFun := fun p l =>
        if h : l.1 ∈ Int then p.2 ⟨l.1, h⟩
        else p.1 ⟨l.1, Finset.mem_sdiff.mpr ⟨l.2, h⟩⟩
      left_inv := fun w => by
        funext l; by_cases h : l.1 ∈ Int <;> simp [h]
      right_inv := fun ⟨p₁, p₂⟩ => by
        ext l
        · have hn : l.1 ∉ Int := (Finset.mem_sdiff.mp l.2).2
          simp [hn]
        · simp [l.2] }
  rw [← Equiv.sum_comp eSplit.symm, ← Equiv.sum_comp eSplit.symm,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro wExt _
  let xO : LegAssign Dom O := fun l => wExt ⟨l.1, hOAll l.2⟩
  have hPull : ∀ (T Tbase : ∀ e : E, HNTensorK K Dom (inc e)),
      (∀ e ∈ A, T e = Tbase e) →
      (∀ e, e ∉ A → T e = Tleft e) →
      (∑ wIn : LegAssign Dom Int,
        ∏ e : ↥(Finset.univ : Finset E),
          T e.1 (fun l => if h : l.1 ∈ (∅ : Finset L) then x₀ ⟨l.1, h⟩
            else eSplit.symm (wExt, wIn) ⟨l.1, Finset.mem_sdiff.mpr
              ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, h⟩⟩)) =
      (∏ e : ↥(Finset.univ \ A),
        Tleft e.1 (fun l => wExt ⟨l.1, Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
              ⟨e.1, Finset.mem_univ e.1, l.2⟩, Finset.notMem_empty l.1⟩,
           hNoOut e.1 (Finset.mem_sdiff.mp e.2).2 l.1 l.2⟩⟩)) *
      evalSubTNK inc Tbase A O xO := by
    intro T Tbase hIn hOutT
    unfold evalSubTNK
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro wIn _
    let ePart : ↥(Finset.univ \ A) ⊕ ↥A ≃ ↥(Finset.univ : Finset E) :=
      { toFun := fun s => match s with
          | Sum.inl e => ⟨e.1, Finset.mem_univ e.1⟩
          | Sum.inr e => ⟨e.1, Finset.mem_univ e.1⟩
        invFun := fun e =>
          if h : e.1 ∈ A then Sum.inr ⟨e.1, h⟩
          else Sum.inl ⟨e.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e.1, h⟩⟩
        left_inv := fun s => by
          cases s with
          | inl e =>
            have h : e.1 ∉ A := (Finset.mem_sdiff.mp e.2).2
            simp [h]
          | inr e => simp [e.2]
        right_inv := fun e => by
          by_cases h : e.1 ∈ A <;> simp [h] }
    rw [← Equiv.prod_comp ePart, Fintype.prod_sum_type]
    congr 1
    · apply Finset.prod_congr rfl; intro e _
      have heNotA : e.1 ∉ A := (Finset.mem_sdiff.mp e.2).2
      dsimp only [ePart, Equiv.coe_fn_mk]
      rw [hOutT e.1 heNotA]
      apply congrArg (Tleft e.1); funext l
      have hnl : l.1 ∉ Int := hNoOut e.1 heNotA l.1 l.2
      simp only [Finset.notMem_empty, ↓reduceDIte, eSplit, Equiv.coe_fn_symm_mk, hnl]
    · apply Finset.prod_congr rfl; intro e _
      dsimp only [ePart, Equiv.coe_fn_mk]
      rw [hIn e.1 e.2]
      apply congrArg (Tbase e.1); funext l
      simp only [Finset.notMem_empty, ↓reduceDIte, eSplit, Equiv.coe_fn_symm_mk]
      by_cases hlO : l.1 ∈ O
      · have hnlInt : l.1 ∉ Int := fun h => (Finset.mem_sdiff.mp h).2 hlO
        simp only [hlO, hnlInt, ↓reduceDIte, xO]
      · have hlInt : l.1 ∈ Int :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, hlO⟩
        simp only [hlO, hlInt, ↓reduceDIte]
  rw [hPull Tleft T₁ hL_in (fun _ _ => rfl),
      hPull Tright T₂ hR_in (fun e hne => (hOut e hne).symm), hPrem]

/-- Scalar (dim-1) contraction formula for `evalSubTNK` over any field `K`. -/
lemma evalSubTNK_dim1_unit {K E L : Type} [Field K] [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (T : ∀ e : E, HNTensorK K (fun _ : L => PUnit) (inc e))
    (A : Finset E) (O : Finset L) (x : LegAssign (fun _ : L => PUnit) O) :
    evalSubTNK inc T A O x = ∏ e ∈ A, T e (fun _ => PUnit.unit) := by
  unfold evalSubTNK
  rw [Finset.sum_eq_single (fun _ => PUnit.unit)]
  · have hEq : ∀ e : ↥A,
        T e.1 (fun l => if h : l.1 ∈ O then x ⟨l.1, h⟩ else PUnit.unit) =
          T e.1 (fun _ => PUnit.unit) :=
      fun e => congrArg (T e.1) (funext (fun _ => rfl))
    simp_rw [hEq]
    exact Finset.prod_coe_sort A (fun e => T e (fun _ => PUnit.unit))
  · intro w _ hne; exfalso; apply hne; funext l; rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **HEADLINE THEOREM 1C (`le3_premises_real_complex_iff`):**
Whenever `Prem.card ≤ 3` with boundary-closed premises (`boundaryLegs inc p.1 ⊆ p.2` and
`p.2 ⊆ p.1.biUnion inc`), real entailment is equivalent to complex entailment:
`HyperTNEntailsK ℝ inc Prem ↔ HyperTNEntailsK ℂ inc Prem`! -/
theorem le3_premises_real_complex_iff {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (hCard : Prem.card ≤ 3)
    (hBdry : ∀ p ∈ Prem, boundaryLegs inc p.1 ⊆ p.2)
    (hOsub : ∀ p ∈ Prem, p.2 ⊆ p.1.biUnion inc) :
    HyperTNEntailsK ℝ inc Prem ↔ HyperTNEntailsK ℂ inc Prem := by
  constructor
  · intro hReal
    -- Step 1: `(fun _ => 1 : E → ZMod 2)` lies in the `ZMod 2`-span of `{indZ2 p.1 | p ∈ Prem}`.
    let S : Finset (Finset E) := Prem.image Prod.fst
    have hScard : S.card ≤ 3 := le_trans Finset.card_image_le hCard
    let W : Submodule (ZMod 2) (E → ZMod 2) :=
      Submodule.span (ZMod 2) ((S.image indZ2 : Finset (E → ZMod 2)) : Set (E → ZMod 2))
    have hOneInW : (fun _ : E => (1 : ZMod 2)) ∈ W := by
      by_contra hNotIn
      rcases exists_zmod2_hyperplane_sep W (fun _ => 1) hNotIn with ⟨s, hsW, hs1⟩
      let T₁ : ∀ e : E, HNTensorK ℝ (fun _ : L => PUnit) (inc e) := fun _ _ => 1
      let T₂ : ∀ e : E, HNTensorK ℝ (fun _ : L => PUnit) (inc e) := fun e _ => if s e then -1 else 1
      have hP : ∀ p ∈ Prem, evalSubTNK inc T₁ p.1 p.2 = evalSubTNK inc T₂ p.1 p.2 := by
        intro p hp; funext x
        rw [evalSubTNK_dim1_unit, evalSubTNK_dim1_unit]
        dsimp only [T₁, T₂]
        rw [Finset.prod_const_one]
        have hMemW : indZ2 p.1 ∈ W :=
          Submodule.subset_span (Finset.mem_coe.mpr
            (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hp)))
        have hSum0 : (∑ e ∈ p.1, if s e then (1 : ZMod 2) else 0) = 0 := by
          have h0 := hsW (indZ2 p.1) hMemW
          have hEq : (∑ e : E, (if s e then (1 : ZMod 2) else 0) * indZ2 p.1 e) =
              ∑ e ∈ p.1, if s e then (1 : ZMod 2) else 0 := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : E => e ∈ p.1)]
            have hF1 : Finset.univ.filter (fun e : E => e ∈ p.1) = p.1 := by ext e; simp
            have hF2 : (∑ e ∈ Finset.univ.filter (fun e : E => e ∉ p.1),
                (if s e then (1 : ZMod 2) else 0) * indZ2 p.1 e) = 0 :=
              Finset.sum_eq_zero (fun e he => by simp [indZ2, (Finset.mem_filter.mp he).2])
            rw [hF1, hF2, add_zero]
            exact Finset.sum_congr rfl (fun e he => by simp [indZ2, he])
          rwa [hEq] at h0
        exact ((prod_negOne_of_sum_zmod2 s p.1).1 hSum0).symm
      have hFull := congrFun (hReal (fun _ => PUnit) T₁ T₂ hP) (fun l => nomatch l.2)
      unfold evalFullTNK at hFull
      rw [evalSubTNK_dim1_unit, evalSubTNK_dim1_unit] at hFull
      dsimp only [T₁, T₂] at hFull
      rw [Finset.prod_const_one] at hFull
      have hSum1 : (∑ e : E, if s e then (1 : ZMod 2) else 0) = 1 := by simpa using hs1
      rw [(prod_negOne_of_sum_zmod2 s Finset.univ).2 hSum1] at hFull
      norm_num at hFull
    -- Step 2: Extract `J ⊆ S` (`J.card ≤ 3`) with `∑ A ∈ J, indZ2 A = 1`.
    have hExJ : ∃ J ⊆ S, ∀ e : E, (∑ A ∈ J, indZ2 A e) = 1 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [Submodule.mem_span_finset] at hOneInW
      rcases hOneInW with ⟨c, _, hcSum⟩
      let J : Finset (Finset E) := S.filter (fun A => c (indZ2 A) = 1)
      refine ⟨J, Finset.filter_subset _ _, fun e => ?_⟩
      have he := congrFun hcSum e
      rw [Finset.sum_apply] at he
      have hindInj : Function.Injective (indZ2 (E := E)) := by
        intro A B hAB; ext x; have hx := congrFun hAB x
        by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [indZ2, ha, hb] at hx ⊢
      have hRew : (∑ v ∈ S.image indZ2, (c v • v) e) = ∑ A ∈ J, indZ2 A e := by
        rw [Finset.sum_image (fun _ _ _ _ h => hindInj h)]
        rw [← Finset.sum_filter_add_sum_filter_not S (fun A => c (indZ2 A) = 1)]
        have hZero : (∑ A ∈ S.filter (fun A => ¬ c (indZ2 A) = 1),
            (c (indZ2 A) • indZ2 A) e) = 0 := by
          apply Finset.sum_eq_zero; intro A hA
          have hne := (Finset.mem_filter.mp hA).2
          have hc0 : c (indZ2 A) = 0 := by
            generalize c (indZ2 A) = z at hne ⊢; fin_cases z
            · rfl
            · exact absurd rfl hne
          simp [hc0]
        rw [hZero, add_zero]
        exact Finset.sum_congr rfl (fun A hA => by simp [(Finset.mem_filter.mp hA).2])
      rw [← hRew, he]
    rcases hExJ with ⟨J, hJS, hJsum⟩
    have hJcard : J.card ≤ 3 := le_trans (Finset.card_le_card hJS) hScard
    have hGetPrem : ∀ A ∈ J, ∃ O : Finset L, (A, O) ∈ Prem := by
      intro A hA
      rcases Finset.mem_image.mp (hJS hA) with ⟨⟨A', O⟩, hp, hEq⟩
      dsimp only at hEq; subst hEq; exact ⟨O, hp⟩
    -- Step 3: Prove complex entailment by monochromatic flips (or refute `hReal` in the 4-part case).
    intro Dom _ _ T₁ T₂ hPrem
    have hFlip : ∀ (A : Finset E), A ∈ J →
        ∀ (Tl Tr : ∀ e : E, HNTensorK ℂ Dom (inc e)),
          (∀ e ∈ A, Tl e = T₁ e) → (∀ e ∈ A, Tr e = T₂ e) → (∀ e, e ∉ A → Tl e = Tr e) →
          evalFullTNK inc Tl ∅ = evalFullTNK inc Tr ∅ := by
      intro A hA Tl Tr hL hR hO
      rcases hGetPrem A hA with ⟨O, hp⟩
      exact evalFullTNK_eq_of_monoFlip inc A O (hBdry (A, O) hp) (hOsub (A, O) hp)
        T₁ T₂ Tl Tr (hPrem (A, O) hp) hL hR hO
    have hFlipRev : ∀ (A : Finset E), A ∈ J →
        ∀ (Tl Tr : ∀ e : E, HNTensorK ℂ Dom (inc e)),
          (∀ e ∈ A, Tl e = T₂ e) → (∀ e ∈ A, Tr e = T₁ e) → (∀ e, e ∉ A → Tl e = Tr e) →
          evalFullTNK inc Tl ∅ = evalFullTNK inc Tr ∅ := fun A hA Tl Tr hL hR hO =>
      (hFlip A hA Tr Tl hR hL (fun e hne => (hO e hne).symm)).symm
    interval_cases hJc : J.card
    · have hJempty : J = ∅ := Finset.card_eq_zero.mp hJc
      have hEempty : IsEmpty E := ⟨fun e => by
        have h1 := hJsum e; rw [hJempty, Finset.sum_empty] at h1; exact absurd h1 (by decide)⟩
      funext x₀; unfold evalFullTNK evalSubTNK; simp
    · rcases Finset.card_eq_one.mp hJc with ⟨A₁, rfl⟩
      have hA1 : ∀ e : E, e ∈ A₁ := fun e => by
        have h1 := hJsum e; simp only [Finset.sum_singleton, indZ2] at h1
        by_contra hne; simp [hne] at h1
      exact hFlip A₁ (Finset.mem_singleton_self A₁) T₁ T₂ (fun _ _ => rfl) (fun _ _ => rfl)
        (fun e hne => absurd (hA1 e) hne)
    · rcases Finset.card_eq_two.mp hJc with ⟨A₁, A₂, hne12, rfl⟩
      have hPart : ∀ e : E, (e ∈ A₁ ∧ e ∉ A₂) ∨ (e ∉ A₁ ∧ e ∈ A₂) := fun e => by
        have h1 := hJsum e; rw [Finset.sum_pair hne12] at h1
        by_cases ha : e ∈ A₁ <;> by_cases hb : e ∈ A₂ <;> simp [indZ2, ha, hb] at h1 ⊢
      let Tm : ∀ e : E, HNTensorK ℂ Dom (inc e) := fun e => if e ∈ A₁ then T₂ e else T₁ e
      have h1 := hFlip A₁ (by simp) T₁ Tm (fun _ _ => rfl) (fun e he => by simp [Tm, he])
        (fun e hne => by simp [Tm, hne])
      have h2 := hFlip A₂ (by simp) Tm T₂
        (fun e he => by rcases hPart e with ⟨_, h2⟩ | ⟨h1, _⟩; exact absurd he h2; simp [Tm, h1])
        (fun _ _ => rfl)
        (fun e hne => by rcases hPart e with ⟨h1, _⟩ | ⟨_, h2⟩; simp [Tm, h1]; exact absurd h2 hne)
      exact h1.trans h2
    · rcases Finset.card_eq_three.mp hJc with ⟨A₁, A₂, A₃, h12, h13, h23, hJeq⟩
      subst hJeq
      have hS_eq_J : S = {A₁, A₂, A₃} :=
        (Finset.eq_of_subset_of_card_le hJS (by rw [hJc]; exact hScard)).symm
      have hCount : ∀ e : E,
          (e ∈ A₁ ∧ e ∈ A₂ ∧ e ∈ A₃) ∨ (e ∈ A₁ ∧ e ∉ A₂ ∧ e ∉ A₃) ∨
          (e ∉ A₁ ∧ e ∈ A₂ ∧ e ∉ A₃) ∨ (e ∉ A₁ ∧ e ∉ A₂ ∧ e ∈ A₃) := fun e => by
        have h1 := hJsum e
        have h1not : A₁ ∉ ({A₂, A₃} : Finset (Finset E)) := by simp [h12, h13]
        rw [Finset.sum_insert h1not, Finset.sum_pair h23] at h1
        by_cases ha : e ∈ A₁ <;> by_cases hb : e ∈ A₂ <;> by_cases hc : e ∈ A₃ <;>
          simp [indZ2, ha, hb, hc] at h1 ⊢
      let T : Finset E := A₁ ∩ A₂ ∩ A₃
      let U₁ : Finset E := A₁ \ T
      let U₂ : Finset E := A₂ \ T
      let U₃ : Finset E := A₃ \ T
      have hThreeFlip : ∀ (Ac Aa Ab : Finset E),
          Ac ∈ ({A₁, A₂, A₃} : Finset (Finset E)) →
          Aa ∈ ({A₁, A₂, A₃} : Finset (Finset E)) →
          Ab ∈ ({A₁, A₂, A₃} : Finset (Finset E)) →
          (∀ e : E, (e ∈ Ac ∧ e ∈ Aa ∧ e ∈ Ab) ∨
            (e ∉ Ac ∧ e ∈ Aa ∧ e ∉ Ab) ∨ (e ∉ Ac ∧ e ∉ Aa ∧ e ∈ Ab)) →
          evalFullTNK inc T₁ ∅ = evalFullTNK inc T₂ ∅ := by
        intro Ac Aa Ab hAc hAa hAb hCov
        let M1 : ∀ e : E, HNTensorK ℂ Dom (inc e) := fun e => if e ∈ Aa then T₂ e else T₁ e
        let M2 : ∀ e : E, HNTensorK ℂ Dom (inc e) := fun e => if e ∈ Aa ∧ e ∉ Ac then T₂ e else T₁ e
        have hs1 := hFlip Aa hAa T₁ M1 (fun _ _ => rfl) (fun e he => by simp [M1, he])
          (fun e hne => by simp [M1, hne])
        have hs2 := hFlipRev Ac hAc M1 M2
          (fun e he => by
            rcases hCov e with ⟨_, haa, _⟩ | ⟨hnac, _, _⟩ | ⟨hnac, _, _⟩
            · simp [M1, haa]
            · exact absurd he hnac
            · exact absurd he hnac)
          (fun e he => by simp [M2, he])
          (fun e hne => by by_cases haa : e ∈ Aa <;> simp [M1, M2, haa, hne])
        have hs3 := hFlip Ab hAb M2 T₂
          (fun e he => by
            rcases hCov e with ⟨hac, _, _⟩ | ⟨_, _, hnab⟩ | ⟨_, hnaa, _⟩
            · simp [M2, hac]
            · exact absurd he hnab
            · simp [M2, hnaa])
          (fun _ _ => rfl)
          (fun e hne => by
            rcases hCov e with ⟨_, _, hab⟩ | ⟨hnac, haa, _⟩ | ⟨_, _, hab⟩
            · exact absurd hab hne
            · simp [M2, haa, hnac]
            · exact absurd hab hne)
        exact hs1.trans (hs2.trans hs3)
      by_cases hTE : T = ∅
      · have hNoAll : ∀ e : E, ¬ (e ∈ A₁ ∧ e ∈ A₂ ∧ e ∈ A₃) := fun e ⟨h1, h2, h3⟩ => by
          have hm : e ∈ T := Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h1, h2⟩, h3⟩
          rw [hTE] at hm; exact Finset.notMem_empty e hm
        let M1 : ∀ e : E, HNTensorK ℂ Dom (inc e) := fun e => if e ∈ A₁ then T₂ e else T₁ e
        let M2 : ∀ e : E, HNTensorK ℂ Dom (inc e) := fun e => if e ∈ A₁ ∨ e ∈ A₂ then T₂ e else T₁ e
        have hs1 := hFlip A₁ (by simp) T₁ M1 (fun _ _ => rfl) (fun e he => by simp [M1, he])
          (fun e hne => by simp [M1, hne])
        have hs2 := hFlip A₂ (by simp) M1 M2
          (fun e he => by
            rcases hCount e with hall | ⟨_, h2, _⟩ | ⟨h1, _, _⟩ | ⟨_, h2, _⟩
            · exact absurd hall (hNoAll e)
            · exact absurd he h2
            · simp [M1, h1]
            · exact absurd he h2)
          (fun e he => by simp [M2, he])
          (fun e hne => by by_cases h1 : e ∈ A₁ <;> simp [M1, M2, h1, hne])
        have hs3 := hFlip A₃ (by simp) M2 T₂
          (fun e he => by
            rcases hCount e with hall | ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨h1, h2, _⟩
            · exact absurd hall (hNoAll e)
            · exact absurd he h3
            · exact absurd he h3
            · simp [M2, h1, h2])
          (fun _ _ => rfl)
          (fun e hne => by
            rcases hCount e with hall | ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
            · exact absurd hall (hNoAll e)
            · simp [M2, h1]
            · simp [M2, h2]
            · exact absurd h3 hne)
        exact hs1.trans (hs2.trans hs3)
      · by_cases hU1 : U₁ = ∅
        · refine hThreeFlip A₁ A₂ A₃ (by simp) (by simp) (by simp) (fun e => ?_)
          rcases hCount e with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · exact Or.inl ⟨h1, h2, h3⟩
          · exfalso
            have hm : e ∈ U₁ := Finset.mem_sdiff.mpr
              ⟨h1, fun ht => h2 (Finset.mem_inter.mp (Finset.mem_inter.mp ht).1).2⟩
            rw [hU1] at hm; exact Finset.notMem_empty e hm
          · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
          · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
        · by_cases hU2 : U₂ = ∅
          · refine hThreeFlip A₂ A₁ A₃ (by simp) (by simp) (by simp) (fun e => ?_)
            rcases hCount e with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
            · exact Or.inl ⟨h2, h1, h3⟩
            · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)
            · exfalso
              have hm : e ∈ U₂ := Finset.mem_sdiff.mpr
                ⟨h2, fun ht => h1 (Finset.mem_inter.mp (Finset.mem_inter.mp ht).1).1⟩
              rw [hU2] at hm; exact Finset.notMem_empty e hm
            · exact Or.inr (Or.inr ⟨h2, h1, h3⟩)
          · by_cases hU3 : U₃ = ∅
            · refine hThreeFlip A₃ A₁ A₂ (by simp) (by simp) (by simp) (fun e => ?_)
              rcases hCount e with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
              · exact Or.inl ⟨h3, h1, h2⟩
              · exact Or.inr (Or.inl ⟨h3, h1, h2⟩)
              · exact Or.inr (Or.inr ⟨h3, h1, h2⟩)
              · exfalso
                have hm : e ∈ U₃ := Finset.mem_sdiff.mpr
                  ⟨h3, fun ht => h1 (Finset.mem_inter.mp (Finset.mem_inter.mp ht).1).1⟩
                rw [hU3] at hm; exact Finset.notMem_empty e hm
            · exfalso
              rcases Finset.nonempty_iff_ne_empty.mpr hTE with ⟨eT, heT⟩
              rcases Finset.nonempty_iff_ne_empty.mpr hU1 with ⟨e1, he1⟩
              rcases Finset.nonempty_iff_ne_empty.mpr hU2 with ⟨e2, he2⟩
              rcases Finset.nonempty_iff_ne_empty.mpr hU3 with ⟨e3, he3⟩
              have heT1 : eT ∈ A₁ := (Finset.mem_inter.mp (Finset.mem_inter.mp heT).1).1
              have heT2 : eT ∈ A₂ := (Finset.mem_inter.mp (Finset.mem_inter.mp heT).1).2
              have heT3 : eT ∈ A₃ := (Finset.mem_inter.mp heT).2
              have he1m : e1 ∈ A₁ ∧ e1 ∉ A₂ ∧ e1 ∉ A₃ := by
                rcases Finset.mem_sdiff.mp he1 with ⟨h1, hnt⟩
                rcases hCount e1 with ⟨ha, hb, hc⟩ | h | ⟨hna, _, _⟩ | ⟨hna, _, _⟩
                · exact absurd (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨ha, hb⟩, hc⟩) hnt
                · exact h
                · exact absurd h1 hna
                · exact absurd h1 hna
              have he2m : e2 ∉ A₁ ∧ e2 ∈ A₂ ∧ e2 ∉ A₃ := by
                rcases Finset.mem_sdiff.mp he2 with ⟨h2, hnt⟩
                rcases hCount e2 with ⟨ha, hb, hc⟩ | ⟨_, hnb, _⟩ | h | ⟨_, hnb, _⟩
                · exact absurd (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨ha, hb⟩, hc⟩) hnt
                · exact absurd h2 hnb
                · exact h
                · exact absurd h2 hnb
              have he3m : e3 ∉ A₁ ∧ e3 ∉ A₂ ∧ e3 ∈ A₃ := by
                rcases Finset.mem_sdiff.mp he3 with ⟨h3, hnt⟩
                rcases hCount e3 with ⟨ha, hb, hc⟩ | ⟨_, _, hnc⟩ | ⟨_, _, hnc⟩ | h
                · exact absurd (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨ha, hb⟩, hc⟩) hnt
                · exact absurd h3 hnc
                · exact absurd h3 hnc
                · exact h
              have hneT1 : eT ≠ e1 := fun h => he1m.2.1 (h ▸ heT2)
              have hneT2 : eT ≠ e2 := fun h => he2m.1 (h ▸ heT1)
              have hneT3 : eT ≠ e3 := fun h => he3m.1 (h ▸ heT1)
              have hne12 : e1 ≠ e2 := fun h => he2m.1 (h ▸ he1m.1)
              have hne13 : e1 ≠ e3 := fun h => he3m.1 (h ▸ he1m.1)
              have hne23 : e2 ≠ e3 := fun h => he3m.2.1 (h ▸ he2m.2.1)
              let R₁ : ∀ e : E, HNTensorK ℝ (fun _ : L => PUnit) (inc e) := fun _ _ => 1
              let val : E → ℝ := fun e =>
                if e = eT then (1 : ℝ) / 2
                else if e = e1 ∨ e = e2 ∨ e = e3 then 2 else 1
              let R₂ : ∀ e : E, HNTensorK ℝ (fun _ : L => PUnit) (inc e) := fun e _ => val e
              have hPremR : ∀ p ∈ Prem, evalSubTNK inc R₁ p.1 p.2 = evalSubTNK inc R₂ p.1 p.2 := by
                intro p hp; funext x
                rw [evalSubTNK_dim1_unit, evalSubTNK_dim1_unit]
                dsimp only [R₁, R₂]; rw [Finset.prod_const_one]
                have hpS : p.1 ∈ S := Finset.mem_image.mpr ⟨p, hp, rfl⟩
                rw [hS_eq_J] at hpS
                simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
                have hPairProd : ∀ (A : Finset E) (ei : E), eT ∈ A → ei ∈ A → eT ≠ ei →
                    (∀ e ∈ A, e ≠ eT → e ≠ ei → val e = 1) → val ei = 2 →
                    (∏ e ∈ A, val e) = 1 := by
                  intro A ei hTA heiA hne hRest hei2
                  rw [← Finset.prod_subset (s₁ := {eT, ei})
                    (fun e he => by
                      simp only [Finset.mem_insert, Finset.mem_singleton] at he
                      rcases he with rfl | rfl <;> assumption)
                    (fun e he hnot => by
                      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
                      exact hRest e he hnot.1 hnot.2)]
                  rw [Finset.prod_pair hne, hei2]
                  simp only [val, ↓reduceIte]; norm_num
                rcases hpS with hEq | hEq | hEq <;> rw [hEq]
                · exact (hPairProd A₁ e1 heT1 he1m.1 hneT1
                    (fun e he h1 h2 => by
                      have hne2 : e ≠ e2 := fun h => he2m.1 (h ▸ he)
                      have hne3 : e ≠ e3 := fun h => he3m.1 (h ▸ he)
                      simp [val, h1, h2, hne2, hne3])
                    (by simp [val, hneT1.symm])).symm
                · exact (hPairProd A₂ e2 heT2 he2m.2.1 hneT2
                    (fun e he h1 h2 => by
                      have hne1 : e ≠ e1 := fun h => he1m.2.1 (h ▸ he)
                      have hne3 : e ≠ e3 := fun h => he3m.2.1 (h ▸ he)
                      simp [val, h1, h2, hne1, hne3])
                    (by simp [val, hneT2.symm])).symm
                · exact (hPairProd A₃ e3 heT3 he3m.2.2 hneT3
                    (fun e he h1 h2 => by
                      have hne1 : e ≠ e1 := fun h => he1m.2.2 (h ▸ he)
                      have hne2 : e ≠ e2 := fun h => he2m.2.2 (h ▸ he)
                      simp [val, h1, h2, hne1, hne2])
                    (by simp [val, hneT3.symm])).symm
              have hFullR := congrFun (hReal (fun _ => PUnit) R₁ R₂ hPremR) (fun l => nomatch l.2)
              unfold evalFullTNK at hFullR
              rw [evalSubTNK_dim1_unit, evalSubTNK_dim1_unit] at hFullR
              dsimp only [R₁, R₂] at hFullR
              rw [Finset.prod_const_one] at hFullR
              have hProd4 : (∏ e : E, val e) = 4 := by
                rw [← Finset.prod_subset (s₁ := ({eT, e1, e2, e3} : Finset E))
                  (Finset.subset_univ _)
                  (fun e _ hnot => by
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
                    simp [val, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2])]
                rw [Finset.prod_insert (by simp [hneT1, hneT2, hneT3]),
                    Finset.prod_insert (by simp [hne12, hne13]),
                    Finset.prod_pair hne23]
                simp only [val, ↓reduceIte, hneT1.symm, hneT2.symm, hneT3.symm, true_or, or_true]
                norm_num
              rw [hProd4] at hFullR
              norm_num at hFullR
  · exact hyperTNEntailsK_of_ringHom (algebraMap ℝ ℂ)

/-- **HEADLINE THEOREM 1D (`fewFactors_real_complex_iff`):**
Whenever `Fintype.card E ≤ 3` with exact-boundary premises (`p.2 = boundaryLegs inc p.1`),
`HyperTNEntailsK ℝ inc Prem ↔ HyperTNEntailsK ℂ inc Prem`! -/
theorem fewFactors_real_complex_iff {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (hn : Fintype.card E ≤ 3)
    (he : ∀ p ∈ Prem, p.2 = boundaryLegs inc p.1) :
    HyperTNEntailsK ℝ inc Prem ↔ HyperTNEntailsK ℂ inc Prem := by
  constructor
  · intro hReal
    let S : Finset (Finset E) := (Prem.image Prod.fst).filter Finset.Nonempty
    have hGetPrem : ∀ A ∈ S, (A, boundaryLegs inc A) ∈ Prem := by
      intro A hA
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hA).1 with ⟨⟨A', O⟩, hp, hEq⟩
      dsimp only at hEq; subst hEq
      have hO : O = boundaryLegs inc A' := he (A', O) hp
      exact hO ▸ hp
    have hBdrySub : ∀ A : Finset E, boundaryLegs inc A ⊆ A.biUnion inc := fun A l hl => by
      rcases (Finset.mem_filter.mp hl).2.1 with ⟨e, heA, hle⟩
      exact Finset.mem_biUnion.mpr ⟨e, heA, hle⟩
    -- Helper: every `e : E` must be covered by some `A ∈ S` (otherwise a `0/1` real dim-1 twin refutes `hReal`).
    have hCovered : ∀ e₀ : E, ∃ A ∈ S, e₀ ∈ A := by
      intro e₀
      by_contra hUncov
      push Not at hUncov
      let T₁ : ∀ e : E, HNTensorK ℝ (fun _ : L => PUnit) (inc e) := fun _ _ => 1
      let T₂ : ∀ e : E, HNTensorK ℝ (fun _ : L => PUnit) (inc e) := fun e _ => if e = e₀ then 0 else 1
      have hP : ∀ p ∈ Prem, evalSubTNK inc T₁ p.1 p.2 = evalSubTNK inc T₂ p.1 p.2 := by
        intro p hp; funext x
        rw [evalSubTNK_dim1_unit, evalSubTNK_dim1_unit]
        dsimp only [T₁, T₂]; rw [Finset.prod_const_one]
        symm; apply Finset.prod_eq_one; intro e heP
        have hne : e ≠ e₀ := by
          intro hEq; subst hEq
          exact hUncov p.1 (Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, ⟨e, heP⟩⟩) heP
        simp [hne]
      have hFull := congrFun (hReal (fun _ => PUnit) T₁ T₂ hP) (fun l => nomatch l.2)
      unfold evalFullTNK at hFull
      rw [evalSubTNK_dim1_unit, evalSubTNK_dim1_unit] at hFull
      dsimp only [T₁, T₂] at hFull
      rw [Finset.prod_const_one, Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp)] at hFull
      norm_num at hFull
    intro Dom _ _ T₁ T₂ hPrem
    have hFlip : ∀ (A : Finset E), A ∈ S →
        ∀ (Tl Tr : ∀ e : E, HNTensorK ℂ Dom (inc e)),
          (∀ e ∈ A, Tl e = T₁ e) → (∀ e ∈ A, Tr e = T₂ e) → (∀ e, e ∉ A → Tl e = Tr e) →
          evalFullTNK inc Tl ∅ = evalFullTNK inc Tr ∅ := fun A hA Tl Tr hL hR hO =>
      evalFullTNK_eq_of_monoFlip inc A (boundaryLegs inc A) Finset.Subset.rfl (hBdrySub A)
        T₁ T₂ Tl Tr (hPrem (A, boundaryLegs inc A) (hGetPrem A hA)) hL hR hO
    have hFlipRev : ∀ (A : Finset E), A ∈ S →
        ∀ (Tl Tr : ∀ e : E, HNTensorK ℂ Dom (inc e)),
          (∀ e ∈ A, Tl e = T₂ e) → (∀ e ∈ A, Tr e = T₁ e) → (∀ e, e ∉ A → Tl e = Tr e) →
          evalFullTNK inc Tl ∅ = evalFullTNK inc Tr ∅ := fun A hA Tl Tr hL hR hO =>
      (hFlip A hA Tr Tl hR hL (fun e hne => (hO e hne).symm)).symm
    by_cases hUniv : (Finset.univ : Finset E) ∈ S
    · exact hFlip Finset.univ hUniv T₁ T₂ (fun _ _ => rfl) (fun _ _ => rfl)
        (fun e hne => absurd (Finset.mem_univ e) hne)
    · -- Helper: 2-part partition flips
      have hPart2 : ∀ (A B : Finset E), A ∈ S → B ∈ S → Disjoint A B → A ∪ B = Finset.univ →
          evalFullTNK inc T₁ ∅ = evalFullTNK inc T₂ ∅ := by
        intro A B hA hB hDisj hU
        let Tm : ∀ e : E, HNTensorK ℂ Dom (inc e) := fun e => if e ∈ A then T₂ e else T₁ e
        have h1 := hFlip A hA T₁ Tm (fun _ _ => rfl) (fun e he => by simp [Tm, he])
          (fun e hne => by simp [Tm, hne])
        have h2 := hFlip B hB Tm T₂
          (fun e he => by
            have hna : e ∉ A := Finset.disjoint_right.mp hDisj he
            simp [Tm, hna])
          (fun _ _ => rfl)
          (fun e hne => by
            have ha : e ∈ A := by
              have hm : e ∈ A ∪ B := by rw [hU]; exact Finset.mem_univ e
              exact (Finset.mem_union.mp hm).resolve_right hne
            simp [Tm, ha])
        exact h1.trans h2
      interval_cases hCard : Fintype.card E
      · have hEempty : IsEmpty E := Fintype.card_eq_zero_iff.mp hCard
        funext x₀; unfold evalFullTNK evalSubTNK; simp
      · rcases Fintype.card_eq_one_iff.mp hCard with ⟨a, ha⟩
        rcases hCovered a with ⟨A, hAS, haA⟩
        have hEq : A = Finset.univ := by
          ext e; rw [ha e]; simp [haA]
        exact absurd (hEq ▸ hAS) hUniv
      · rcases (Finset.card_eq_two.mp (show (Finset.univ : Finset E).card = 2 by rw [Finset.card_univ, hCard])) with ⟨a, b, hab, hU⟩
        have hMemA : ∀ e : E, e = a ∨ e = b := fun e => by
          have : e ∈ ({a, b} : Finset E) := hU ▸ Finset.mem_univ e
          simpa using this
        have hSubPair : ∀ A ∈ S, A = {a} ∨ A = {b} := by
          intro A hAS
          have hNE := (Finset.mem_filter.mp hAS).2
          by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
          · exfalso; apply hUniv
            have : A = Finset.univ := by
              ext e; simp only [Finset.mem_univ, iff_true]
              rcases hMemA e with rfl | rfl <;> assumption
            exact this ▸ hAS
          · left; ext e; simp only [Finset.mem_singleton]
            exact ⟨fun he => (hMemA e).resolve_right (fun h => hb (h ▸ he)), fun h => h ▸ ha⟩
          · right; ext e; simp only [Finset.mem_singleton]
            exact ⟨fun he => (hMemA e).resolve_left (fun h => ha (h ▸ he)), fun h => h ▸ hb⟩
          · exfalso; rcases hNE with ⟨e, he⟩
            rcases hMemA e with rfl | rfl
            · exact ha he
            · exact hb he
        rcases hCovered a with ⟨Aa, hAaS, haAa⟩
        rcases hCovered b with ⟨Ab, hAbS, hbAb⟩
        have hSingA : ({a} : Finset E) ∈ S := by
          rcases hSubPair Aa hAaS with rfl | rfl
          · exact hAaS
          · exact absurd (Finset.mem_singleton.mp haAa) hab
        have hSingB : ({b} : Finset E) ∈ S := by
          rcases hSubPair Ab hAbS with rfl | rfl
          · exact absurd (Finset.mem_singleton.mp hbAb) hab.symm
          · exact hAbS
        exact hPart2 {a} {b} hSingA hSingB (Finset.disjoint_singleton.mpr hab)
          (by rw [hU]; ext e; simp)
      · rcases (Finset.card_eq_three.mp (show (Finset.univ : Finset E).card = 3 by rw [Finset.card_univ, hCard])) with
          ⟨a, b, c, hab, hac, hbc, hU⟩
        -- Check whether `S` contains any singleton `{x}`.
        by_cases hSing : ∃ x : E, ({x} : Finset E) ∈ S
        · rcases hSing with ⟨x, hxS⟩
          -- Let `y, z` be the other two elements of `E`.
          have hRest : ∃ y z : E, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
              (Finset.univ : Finset E) = {x, y, z} := by
            have hxU : x ∈ ({a, b, c} : Finset E) := hU ▸ Finset.mem_univ x
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxU
            rcases hxU with rfl | rfl | rfl
            · exact ⟨b, c, hab, hac, hbc, hU⟩
            · exact ⟨a, c, hab.symm, hbc, hac, by rw [hU]; ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
            · exact ⟨a, b, hac.symm, hbc.symm, hab, by rw [hU]; ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
          rcases hRest with ⟨y, z, hxy, hxz, hyz, hUxyz⟩
          have hAll : ∀ e : E, e = x ∨ e = y ∨ e = z := fun e => by
            have : e ∈ ({x, y, z} : Finset E) := hUxyz ▸ Finset.mem_univ e
            simpa using this
          by_cases hyzS : ({y, z} : Finset E) ∈ S
          · exact hPart2 {x} {y, z} hxS hyzS
              (Finset.disjoint_left.mpr fun e he1 he2 => by
                rw [Finset.mem_singleton.mp he1] at he2
                simp [hxy, hxz] at he2)
              (by rw [hUxyz]; ext e; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton])
          · by_cases hyS : ({y} : Finset E) ∈ S
            · by_cases hzS : ({z} : Finset E) ∈ S
              · -- 3 singletons `{x}, {y}, {z}`: 3 mono-flips!
                let M1 : ∀ e : E, HNTensorK ℂ Dom (inc e) := fun e => if e = x then T₂ e else T₁ e
                let M2 : ∀ e : E, HNTensorK ℂ Dom (inc e) :=
                  fun e => if e = x ∨ e = y then T₂ e else T₁ e
                have s1 := hFlip {x} hxS T₁ M1 (fun _ _ => rfl)
                  (fun e he => by rw [Finset.mem_singleton.mp he]; simp [M1])
                  (fun e hne => by simp [M1, Finset.mem_singleton.not.mp hne])
                have s2 := hFlip {y} hyS M1 M2
                  (fun e he => by rw [Finset.mem_singleton.mp he]; simp [M1, hxy.symm])
                  (fun e he => by rw [Finset.mem_singleton.mp he]; simp [M2])
                  (fun e hne => by
                    have hney : e ≠ y := Finset.mem_singleton.not.mp hne
                    by_cases h : e = x <;> simp [M1, M2, h, hney])
                have s3 := hFlip {z} hzS M2 T₂
                  (fun e he => by rw [Finset.mem_singleton.mp he]; simp [M2, hxz.symm, hyz.symm])
                  (fun _ _ => rfl)
                  (fun e hne => by
                    have hnez : e ≠ z := Finset.mem_singleton.not.mp hne
                    rcases hAll e with rfl | rfl | rfl
                    · simp [M2]
                    · simp [M2]
                    · exact absurd rfl hnez)
                exact s1.trans (s2.trans s3)
              · -- `{y} ∈ S, {z} ∉ S, {y, z} ∉ S` → `z` covered forces `{x, z} ∈ S`!
                rcases hCovered z with ⟨Az, hAzS, hzAz⟩
                have hAzEq : Az = {x, z} := by
                  have hneU : Az ≠ Finset.univ := fun h => hUniv (h ▸ hAzS)
                  by_cases hxA : x ∈ Az <;> by_cases hyA : y ∈ Az
                  · exfalso; apply hneU; ext e; simp only [Finset.mem_univ, iff_true]
                    rcases hAll e with rfl | rfl | rfl <;> assumption
                  · ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
                    exact ⟨fun he => (hAll e).elim Or.inl (fun h => h.elim (fun h' => absurd (h' ▸ he) hyA) Or.inr),
                      fun h => h.elim (fun h' => h' ▸ hxA) (fun h' => h' ▸ hzAz)⟩
                  · exfalso; apply hyzS
                    have : Az = {y, z} := by
                      ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
                      exact ⟨fun he => (hAll e).resolve_left (fun h' => hxA (h' ▸ he)),
                        fun h => h.elim (fun h' => h' ▸ hyA) (fun h' => h' ▸ hzAz)⟩
                    exact this ▸ hAzS
                  · exfalso; apply hzS
                    have : Az = {z} := by
                      ext e; simp only [Finset.mem_singleton]
                      exact ⟨fun he => ((hAll e).resolve_left (fun h' => hxA (h' ▸ he))).resolve_left
                        (fun h' => hyA (h' ▸ he)), fun h => h ▸ hzAz⟩
                    exact this ▸ hAzS
                exact hPart2 {y} {x, z} hyS (hAzEq ▸ hAzS)
                  (Finset.disjoint_left.mpr fun e he1 he2 => by
                    rw [Finset.mem_singleton.mp he1] at he2; simp [hxy.symm, hyz] at he2)
                  (by rw [hUxyz]; ext e; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto)
            · by_cases hzS : ({z} : Finset E) ∈ S
              · -- `{z} ∈ S, {y} ∉ S, {y, z} ∉ S` → `y` covered forces `{x, y} ∈ S`!
                rcases hCovered y with ⟨Ay, hAyS, hyAy⟩
                have hAyEq : Ay = {x, y} := by
                  have hneU : Ay ≠ Finset.univ := fun h => hUniv (h ▸ hAyS)
                  by_cases hxA : x ∈ Ay <;> by_cases hzA : z ∈ Ay
                  · exfalso; apply hneU; ext e; simp only [Finset.mem_univ, iff_true]
                    rcases hAll e with rfl | rfl | rfl <;> assumption
                  · ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
                    exact ⟨fun he => (hAll e).elim Or.inl (fun h => h.elim Or.inr (fun h' => absurd (h' ▸ he) hzA)),
                      fun h => h.elim (fun h' => h' ▸ hxA) (fun h' => h' ▸ hyAy)⟩
                  · exfalso; apply hyzS
                    have : Ay = {y, z} := by
                      ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
                      exact ⟨fun he => (hAll e).resolve_left (fun h' => hxA (h' ▸ he)),
                        fun h => h.elim (fun h' => h' ▸ hyAy) (fun h' => h' ▸ hzA)⟩
                    exact this ▸ hAyS
                  · exfalso; apply hyS
                    have : Ay = {y} := by
                      ext e; simp only [Finset.mem_singleton]
                      exact ⟨fun he => ((hAll e).resolve_left (fun h' => hxA (h' ▸ he))).resolve_right
                        (fun h' => hzA (h' ▸ he)), fun h => h ▸ hyAy⟩
                    exact this ▸ hAyS
                exact hPart2 {z} {x, y} hzS (hAyEq ▸ hAyS)
                  (Finset.disjoint_left.mpr fun e he1 he2 => by
                    rw [Finset.mem_singleton.mp he1] at he2; simp [hxz.symm, hyz.symm] at he2)
                  (by rw [hUxyz]; ext e; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto)
              · -- Remaining case: `{x}, {x, y}, {x, z} ∈ S` → 3 mono-flips (`{x,y}`, `{x}`, `{x,z}`)!
                rcases hCovered y with ⟨Ay, hAyS, hyAy⟩
                rcases hCovered z with ⟨Az, hAzS, hzAz⟩
                have hxyS : ({x, y} : Finset E) ∈ S := by
                  have hEq : Ay = {x, y} := by
                    by_cases hxA : x ∈ Ay <;> by_cases hzA : z ∈ Ay
                    · exfalso; apply hUniv
                      have : Ay = Finset.univ := by
                        ext e; simp only [Finset.mem_univ, iff_true]
                        rcases hAll e with rfl | rfl | rfl <;> assumption
                      exact this ▸ hAyS
                    · ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
                      exact ⟨fun he => (hAll e).elim Or.inl (fun h => h.elim Or.inr (fun h' => absurd (h' ▸ he) hzA)),
                        fun h => h.elim (fun h' => h' ▸ hxA) (fun h' => h' ▸ hyAy)⟩
                    · exfalso; apply hyzS
                      have : Ay = {y, z} := by
                        ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
                        exact ⟨fun he => (hAll e).resolve_left (fun h' => hxA (h' ▸ he)),
                          fun h => h.elim (fun h' => h' ▸ hyAy) (fun h' => h' ▸ hzA)⟩
                      exact this ▸ hAyS
                    · exfalso; apply hyS
                      have : Ay = {y} := by
                        ext e; simp only [Finset.mem_singleton]
                        exact ⟨fun he => ((hAll e).resolve_left (fun h' => hxA (h' ▸ he))).resolve_right
                          (fun h' => hzA (h' ▸ he)), fun h => h ▸ hyAy⟩
                      exact this ▸ hAyS
                  exact hEq ▸ hAyS
                have hxzS : ({x, z} : Finset E) ∈ S := by
                  have hEq : Az = {x, z} := by
                    by_cases hxA : x ∈ Az <;> by_cases hyA : y ∈ Az
                    · exfalso; apply hUniv
                      have : Az = Finset.univ := by
                        ext e; simp only [Finset.mem_univ, iff_true]
                        rcases hAll e with rfl | rfl | rfl <;> assumption
                      exact this ▸ hAzS
                    · ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
                      exact ⟨fun he => (hAll e).elim Or.inl (fun h => h.elim (fun h' => absurd (h' ▸ he) hyA) Or.inr),
                        fun h => h.elim (fun h' => h' ▸ hxA) (fun h' => h' ▸ hzAz)⟩
                    · exfalso; apply hyzS
                      have : Az = {y, z} := by
                        ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
                        exact ⟨fun he => (hAll e).resolve_left (fun h' => hxA (h' ▸ he)),
                          fun h => h.elim (fun h' => h' ▸ hyA) (fun h' => h' ▸ hzAz)⟩
                      exact this ▸ hAzS
                    · exfalso; apply hzS
                      have : Az = {z} := by
                        ext e; simp only [Finset.mem_singleton]
                        exact ⟨fun he => ((hAll e).resolve_left (fun h' => hxA (h' ▸ he))).resolve_left
                          (fun h' => hyA (h' ▸ he)), fun h => h ▸ hzAz⟩
                      exact this ▸ hAzS
                  exact hEq ▸ hAzS
                let M1 : ∀ e : E, HNTensorK ℂ Dom (inc e) :=
                  fun e => if e = x ∨ e = y then T₂ e else T₁ e
                let M2 : ∀ e : E, HNTensorK ℂ Dom (inc e) := fun e => if e = y then T₂ e else T₁ e
                have s1 := hFlip {x, y} hxyS T₁ M1 (fun _ _ => rfl)
                  (fun e he => by simp only [Finset.mem_insert, Finset.mem_singleton] at he; simp [M1, he])
                  (fun e hne => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne; simp [M1, hne.1, hne.2])
                have s2 := hFlipRev {x} hxS M1 M2
                  (fun e he => by rw [Finset.mem_singleton.mp he]; simp [M1])
                  (fun e he => by rw [Finset.mem_singleton.mp he]; simp [M2, hxy])
                  (fun e hne => by
                    have hnex : e ≠ x := Finset.mem_singleton.not.mp hne
                    by_cases h : e = y <;> simp [M1, M2, hnex, h])
                have s3 := hFlip {x, z} hxzS M2 T₂
                  (fun e he => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at he
                    rcases he with rfl | rfl
                    · simp [M2, hxy]
                    · simp [M2, hyz.symm])
                  (fun _ _ => rfl)
                  (fun e hne => by
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
                    rcases hAll e with rfl | rfl | rfl
                    · exact absurd rfl hne.1
                    · simp [M2]
                    · exact absurd rfl hne.2)
                exact s1.trans (s2.trans s3)
        · -- No singleton in `S` and `univ ∉ S`: every `A ∈ S` has card `2` → `(-1)` twin refutes `hReal`!
          exfalso
          let R₁ : ∀ e : E, HNTensorK ℝ (fun _ : L => PUnit) (inc e) := fun _ _ => 1
          let R₂ : ∀ e : E, HNTensorK ℝ (fun _ : L => PUnit) (inc e) := fun _ _ => -1
          have hP : ∀ p ∈ Prem, evalSubTNK inc R₁ p.1 p.2 = evalSubTNK inc R₂ p.1 p.2 := by
            intro p hp; funext x
            rw [evalSubTNK_dim1_unit, evalSubTNK_dim1_unit]
            dsimp only [R₁, R₂]; rw [Finset.prod_const_one, Finset.prod_const]
            by_cases hE : p.1 = ∅
            · rw [hE]; simp
            · have hpS : p.1 ∈ S := Finset.mem_filter.mpr
                ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, Finset.nonempty_iff_ne_empty.mpr hE⟩
              have hle3 : p.1.card ≤ 3 := by rw [← hCard]; exact Finset.card_le_univ p.1
              have hne0 : p.1.card ≠ 0 := by intro h0; exact hE (Finset.card_eq_zero.mp h0)
              have hne1 : p.1.card ≠ 1 := by
                intro h1; rcases Finset.card_eq_one.mp h1 with ⟨x, hx⟩
                exact hSing ⟨x, hx ▸ hpS⟩
              have hne3 : p.1.card ≠ 3 := by
                intro h3
                have : p.1 = Finset.univ := Finset.eq_univ_of_card p.1 (by rw [h3, hCard])
                exact hUniv (this ▸ hpS)
              have h2 : p.1.card = 2 := by omega
              rw [h2]; norm_num
          have hFull := congrFun (hReal (fun _ => PUnit) R₁ R₂ hP) (fun l => nomatch l.2)
          unfold evalFullTNK at hFull
          rw [evalSubTNK_dim1_unit, evalSubTNK_dim1_unit] at hFull
          dsimp only [R₁, R₂] at hFull
          rw [Finset.prod_const_one, Finset.prod_const, Finset.card_univ, hCard] at hFull
          norm_num at hFull
  · exact hyperTNEntailsK_of_ringHom (algebraMap ℝ ℂ)

/-! ### 1c. Concrete 4-Site, 4-Premise, 2-Leg, Max-Degree-3 Minimal Real/Complex Gap -/

/-- Minimal-gap 4-site, 2-leg, max-incidence-3 hypergraph:
leg `0` (`u`) = `{0, 1, 3}`, leg `1` (`v`) = `{1, 2, 3}`. -/
def minGapInc : Fin 4 → Finset (Fin 2)
  | 0 => {0}
  | 1 => {0, 1}
  | 2 => {1}
  | 3 => {0, 1}

/-- The 4 exact-boundary scopes `{0, 1, 2}, {0, 3}, {1, 3}, {2, 3}` on `minGapInc`. -/
def minGapScopes : Finset (Finset (Fin 4)) :=
  {{0, 1, 2}, {0, 3}, {1, 3}, {2, 3}}

/-- Exact-boundary premise set for `minGapInc`. -/
def minGapPrem : Finset (Finset (Fin 4) × Finset (Fin 2)) :=
  exactPremSet minGapInc minGapScopes

/-- Pointwise real entailment algebra for `{0,1,2}, {0,3}, {1,3}, {2,3}` (also reused in 1d). -/
lemma real_type2_pointwise_eq {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ}
    (h012 : a₀ * a₁ * a₂ = b₀ * b₁ * b₂)
    (h03 : a₀ * a₃ = b₀ * b₃)
    (h13 : a₁ * a₃ = b₁ * b₃)
    (h23 : a₂ * a₃ = b₂ * b₃) :
    a₀ * a₁ * a₂ * a₃ = b₀ * b₁ * b₂ * b₃ := by
  by_cases h0 : a₀ * a₁ * a₂ = 0
  · rw [h0, zero_mul, ← h012, h0, zero_mul]
  · by_cases ha3 : a₃ = 0
    · rw [ha3, mul_zero]
      have hb03 : b₀ * b₃ = 0 := by rw [← h03, ha3, mul_zero]
      have hb012 : b₀ * b₁ * b₂ ≠ 0 := h012 ▸ h0
      have hb0 : b₀ ≠ 0 := fun h => hb012 (by rw [h, zero_mul, zero_mul])
      have hb3 : b₃ = 0 := (mul_eq_zero.mp hb03).resolve_left hb0
      rw [hb3, mul_zero]
    · have hb012 : b₀ * b₁ * b₂ ≠ 0 := h012 ▸ h0
      have ha0 : a₀ ≠ 0 := fun h => h0 (by rw [h, zero_mul, zero_mul])
      have hb3 : b₃ ≠ 0 := fun h => by
        have h1 : a₀ * a₃ = 0 := by rw [h03, h, mul_zero]
        exact mul_ne_zero ha0 ha3 h1
      have hcube : a₃ ^ 3 = b₃ ^ 3 := by
        have hmul : (a₀ * a₁ * a₂) * a₃ ^ 3 = (a₀ * a₁ * a₂) * b₃ ^ 3 := by
          calc (a₀ * a₁ * a₂) * a₃ ^ 3
              = (a₀ * a₃) * (a₁ * a₃) * (a₂ * a₃) := by ring
            _ = (b₀ * b₃) * (b₁ * b₃) * (b₂ * b₃) := by rw [h03, h13, h23]
            _ = (b₀ * b₁ * b₂) * b₃ ^ 3 := by ring
            _ = (a₀ * a₁ * a₂) * b₃ ^ 3 := by rw [h012]
        exact mul_left_cancel₀ h0 hmul
      have hinj : Function.Injective (fun x : ℝ => x ^ 3) :=
        (Odd.strictMono_pow (⟨1, by norm_num⟩ : Odd 3)).injective
      have ha3b3 : a₃ = b₃ := hinj hcube
      rw [h012, ha3b3]

/-- **HEADLINE THEOREM 1E (`fourSite_deg3_minimal_gap`):**
The 4-site, 4-premise, 2-leg, max-incidence-3 hypergraph `(minGapInc, minGapPrem)` has
connected exact-boundary premises, entails over `ℝ` in ALL dimensions, and fails over `ℂ`
already at wire dimension `d = 1` — attaining all three lower bounds simultaneously! -/
theorem fourSite_deg3_minimal_gap :
    Fintype.card (Fin 4) = 4 ∧
    minGapPrem.card = 4 ∧
    (∀ l : Fin 2, (Finset.univ.filter (fun e : Fin 4 => l ∈ minGapInc e)).card = 3) ∧
    (∀ p ∈ minGapPrem, IsFactorConn minGapInc p.1 ∧ p.2 = boundaryLegs minGapInc p.1) ∧
    HyperTNEntailsK ℝ minGapInc minGapPrem ∧
    TwinLE ℂ minGapInc minGapScopes 1 ∧
    ¬ HyperTNEntailsK ℂ minGapInc minGapPrem := by
  have hBdryAll : ∀ A ∈ minGapScopes, boundaryLegs minGapInc A = Finset.univ := by
    intro A hA
    simp only [minGapScopes, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl <;> decide
  have hCardPrem : minGapPrem.card = 4 := by decide
  have hDeg3 : ∀ l : Fin 2, (Finset.univ.filter (fun e : Fin 4 => l ∈ minGapInc e)).card = 3 := by
    intro l; fin_cases l <;> decide
  have hConnPrem : ∀ p ∈ minGapPrem, IsFactorConn minGapInc p.1 ∧ p.2 = boundaryLegs minGapInc p.1 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨A, hA, rfl⟩
    refine ⟨?_, rfl⟩
    simp only [minGapScopes, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl
    · refine ⟨⟨0, by decide⟩, fun u hu v hv => ?_⟩
      have h01 : FactorAdj minGapInc 0 1 := ⟨0, by decide⟩
      have h12 : FactorAdj minGapInc 1 2 := ⟨1, by decide⟩
      have h10 : FactorAdj minGapInc 1 0 := ⟨0, by decide⟩
      have h21 : FactorAdj minGapInc 2 1 := ⟨1, by decide⟩
      fin_cases u <;> fin_cases v <;> simp at hu hv ⊢
      · exact .refl
      · exact .single ⟨by decide, by decide, h01⟩
      · exact (Relation.ReflTransGen.single ⟨by decide, by decide, h01⟩).tail ⟨by decide, by decide, h12⟩
      · exact .single ⟨by decide, by decide, h10⟩
      · exact .refl
      · exact .single ⟨by decide, by decide, h12⟩
      · exact (Relation.ReflTransGen.single ⟨by decide, by decide, h21⟩).tail ⟨by decide, by decide, h10⟩
      · exact .single ⟨by decide, by decide, h21⟩
      · exact .refl
    · refine ⟨⟨0, by decide⟩, fun u hu v hv => ?_⟩
      fin_cases u <;> fin_cases v <;> simp at hu hv ⊢
      · exact .refl
      · exact .single ⟨by decide, by decide, ⟨0, by decide⟩⟩
      · exact .single ⟨by decide, by decide, ⟨0, by decide⟩⟩
      · exact .refl
    · refine ⟨⟨1, by decide⟩, fun u hu v hv => ?_⟩
      fin_cases u <;> fin_cases v <;> simp at hu hv ⊢
      · exact .refl
      · exact .single ⟨by decide, by decide, ⟨0, by decide⟩⟩
      · exact .single ⟨by decide, by decide, ⟨0, by decide⟩⟩
      · exact .refl
    · refine ⟨⟨2, by decide⟩, fun u hu v hv => ?_⟩
      fin_cases u <;> fin_cases v <;> simp at hu hv ⊢
      · exact .refl
      · exact .single ⟨by decide, by decide, ⟨1, by decide⟩⟩
      · exact .single ⟨by decide, by decide, ⟨1, by decide⟩⟩
      · exact .refl
  have hReal : HyperTNEntailsK ℝ minGapInc minGapPrem := by
    rw [minGapPrem, hyperTNEntailsK_exactPremSet_iff]
    intro Dom _ _ T₁ T₂ hP
    funext x₀
    unfold evalFullTNK evalSubTNK
    have hBiU : (Finset.univ : Finset (Fin 4)).biUnion minGapInc \ ∅ = Finset.univ := by decide
    let eAll : LegAssign Dom (Finset.univ : Finset (Fin 2)) ≃
        LegAssign Dom ((Finset.univ : Finset (Fin 4)).biUnion minGapInc \ ∅) :=
      { toFun := fun w l => w ⟨l.1, Finset.mem_univ l.1⟩
        invFun := fun w l => w ⟨l.1, hBiU.symm ▸ l.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp eAll, ← Equiv.sum_comp eAll]
    apply Finset.sum_congr rfl; intro w _
    have hEvalPt : ∀ (T : ∀ e : Fin 4, HNTensorK ℝ Dom (minGapInc e)) (A : Finset (Fin 4)),
        A ∈ minGapScopes →
        evalSubTNK minGapInc T A (boundaryLegs minGapInc A)
          (fun l => w ⟨l.1, Finset.mem_univ l.1⟩) =
        ∏ e ∈ A, T e (fun l => w ⟨l.1, Finset.mem_univ l.1⟩) := by
      intro T A hA
      have hB : boundaryLegs minGapInc A = Finset.univ := hBdryAll A hA
      have hEmp : A.biUnion minGapInc \ boundaryLegs minGapInc A = ∅ := by rw [hB]; simp
      unfold evalSubTNK
      have hUniq : ∀ w' : LegAssign Dom (A.biUnion minGapInc \ boundaryLegs minGapInc A),
          w' = fun l => False.elim (Finset.notMem_empty l.1 (hEmp ▸ l.2)) := fun w' =>
        funext fun l => False.elim (Finset.notMem_empty l.1 (hEmp ▸ l.2))
      rw [Finset.sum_eq_single (fun l => False.elim (Finset.notMem_empty l.1 (hEmp ▸ l.2)))]
      · rw [← Finset.prod_coe_sort A]
        apply Finset.prod_congr rfl; intro e _
        apply congrArg (T e.1); funext l
        have hlB : l.1 ∈ boundaryLegs minGapInc A := hB.symm ▸ Finset.mem_univ l.1
        simp only [hlB, ↓reduceDIte]
      · intro w' _ hne; exact absurd (hUniq w') hne
      · intro h; exact absurd (Finset.mem_univ _) h
    let a (e : Fin 4) : ℝ := T₁ e (fun l => w ⟨l.1, Finset.mem_univ l.1⟩)
    let b (e : Fin 4) : ℝ := T₂ e (fun l => w ⟨l.1, Finset.mem_univ l.1⟩)
    have hEqA : ∀ A ∈ minGapScopes, (∏ e ∈ A, a e) = ∏ e ∈ A, b e := fun A hA => by
      have h := congrFun (hP A hA) (fun l => w ⟨l.1, Finset.mem_univ l.1⟩)
      rw [hEvalPt T₁ A hA, hEvalPt T₂ A hA] at h
      exact h
    have h012 : a 0 * a 1 * a 2 = b 0 * b 1 * b 2 := by
      have h := hEqA {0, 1, 2} (by simp [minGapScopes])
      rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide),
          Finset.prod_insert (by decide), Finset.prod_pair (by decide)] at h
      linarith
    have h03 : a 0 * a 3 = b 0 * b 3 := by
      simpa [Finset.prod_pair] using hEqA {0, 3} (by simp [minGapScopes])
    have h13 : a 1 * a 3 = b 1 * b 3 := by
      simpa [Finset.prod_pair] using hEqA {1, 3} (by simp [minGapScopes])
    have h23 : a 2 * a 3 = b 2 * b 3 := by
      simpa [Finset.prod_pair] using hEqA {2, 3} (by simp [minGapScopes])
    have hProdEq : ∀ T : ∀ e : Fin 4, HNTensorK ℝ Dom (minGapInc e),
        (∏ e : ↥(Finset.univ : Finset (Fin 4)),
          T e.1 (fun l => if h : l.1 ∈ (∅ : Finset (Fin 2)) then x₀ ⟨l.1, h⟩
            else eAll w ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, h⟩⟩)) =
        T 0 (fun l => w ⟨l.1, Finset.mem_univ l.1⟩) *
        T 1 (fun l => w ⟨l.1, Finset.mem_univ l.1⟩) *
        T 2 (fun l => w ⟨l.1, Finset.mem_univ l.1⟩) *
        T 3 (fun l => w ⟨l.1, Finset.mem_univ l.1⟩) := by
      intro T
      let eU : Fin 4 ≃ ↥(Finset.univ : Finset (Fin 4)) :=
        ⟨fun e => ⟨e, Finset.mem_univ e⟩, fun e => e.1, fun _ => rfl, fun _ => rfl⟩
      rw [← Equiv.prod_comp eU, Fin.prod_univ_four]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_ <;>
        (apply congrArg (T _); funext l; simp only [Finset.notMem_empty, ↓reduceDIte, eAll, eU, Equiv.coe_fn_mk])
    rw [hProdEq T₁, hProdEq T₂]
    exact real_type2_pointwise_eq h012 h03 h13 h23
  have hTwinC : TwinLE ℂ minGapInc minGapScopes 1 := by
    rcases exists_complex_cube_root with ⟨ω, hω3, hωNe⟩
    have hω0 : ω ≠ 0 := fun h => by rw [h, zero_pow (by decide)] at hω3; exact zero_ne_one hω3
    refine ⟨fun _ => PUnit, fun _ => inferInstance, fun _ => inferInstance,
      fun _ => by simp,
      fun _ _ => (1 : ℂ),
      fun e _ => if e = 3 then ω⁻¹ else ω,
      ?_, ?_⟩
    · intro A hA; funext x
      rw [evalSubTNK_dim1_unit, evalSubTNK_dim1_unit, Finset.prod_const_one]
      simp only [minGapScopes, Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl | rfl
      · rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
        simp only [show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
          show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte]
        symm
        calc ω * (ω * ω) = ω ^ 3 := by ring
          _ = 1 := hω3
      · rw [Finset.prod_pair (by decide)]
        simp only [show (0 : Fin 4) ≠ 3 by decide, ↓reduceIte]
        exact (mul_inv_cancel₀ hω0).symm
      · rw [Finset.prod_pair (by decide)]
        simp only [show (1 : Fin 4) ≠ 3 by decide, ↓reduceIte]
        exact (mul_inv_cancel₀ hω0).symm
      · rw [Finset.prod_pair (by decide)]
        simp only [show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte]
        exact (mul_inv_cancel₀ hω0).symm
    · intro hEq
      have h := congrFun hEq emptyLegAssign
      unfold evalFullTNK at h
      rw [evalSubTNK_dim1_unit, evalSubTNK_dim1_unit, Finset.prod_const_one,
          Fin.prod_univ_four] at h
      simp only [show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
        show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte] at h
      have hω2 : ω ^ 2 = 1 := by
        calc ω ^ 2 = ω * ω * ω * ω⁻¹ := by field_simp [hω0]
          _ = 1 := h.symm
      have hω1 : ω = 1 := by
        calc ω = ω ^ 2 * ω := by rw [hω2, one_mul]
          _ = ω ^ 3 := by ring
          _ = 1 := hω3
      exact hωNe hω1
  exact ⟨by decide, hCardPrem, hDeg3, hConnPrem, hReal, hTwinC, hTwinC.not_hyperTNEntailsK⟩

/-! ### 1d. Hadamard Bound, Binary Minor Bounds, & Complete 4-Site Single-Leg Classification -/

/-- Adding a linear combination of other rows (`i ∉ s`) preserves matrix determinant. -/
private lemma det_updateRow_add_finset_sum {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (A : Matrix n n R) (i : n) (s : Finset n) (hi : i ∉ s) (c : n → R) :
    (A.updateRow i (A i + ∑ j ∈ s, c j • A j)).det = A.det := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hia : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self a s)
    have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
    set B := A.updateRow i (A i + ∑ j ∈ s, c j • A j)
    have hEq : A.updateRow i (A i + ∑ j ∈ insert a s, c j • A j) =
        B.updateRow i (B i + c a • B a) := by
      ext r k
      by_cases hri : r = i
      · subst hri
        simp only [B, Matrix.updateRow_self, Matrix.updateRow_ne hia.symm,
          Pi.add_apply, Pi.smul_apply, Finset.sum_insert ha, Finset.sum_apply]
        ring
      · simp only [B, Matrix.updateRow_ne hri]
    rw [hEq, Matrix.det_updateRow_add_smul_self B hia (c a)]
    exact ih his

/-- **Hadamard's Determinant Inequality over `ℚ`:**
For any `n × n` rational matrix `M`, `(M.det)^2 ≤ ∏ i, ∑ j, (M i j)^2`.
Proved purely algebraically by `n`-step Gram-Schmidt row orthogonalization. -/
theorem hadamard_det_sq_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) :
    M.det ^ 2 ≤ ∏ i : Fin n, ∑ j : Fin n, M i j ^ 2 := by
  let dot (u v : Fin n → ℚ) : ℚ := ∑ j : Fin n, u j * v j
  have hDotSymm : ∀ u v, dot u v = dot v u := fun u v =>
    Finset.sum_congr rfl fun j _ => mul_comm (u j) (v j)
  have hDotAddL : ∀ u v w, dot (u + v) w = dot u w + dot v w := fun u v w => by
    simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hDotSmulL : ∀ c u v, dot (c • u) v = c * dot u v := fun c u v => by
    simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  have hDotSumL : ∀ (s : Finset (Fin n)) (f : Fin n → Fin n → ℚ) (w : Fin n → ℚ),
      dot (∑ j ∈ s, f j) w = ∑ j ∈ s, dot (f j) w := by
    intro s f w
    induction s using Finset.induction_on with
    | empty => simp [dot]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, hDotAddL, ih, Finset.sum_insert ha]
  have hDotNonneg : ∀ u, 0 ≤ dot u u := fun u =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg (u j)
  have hDotZero : ∀ u, dot u u = 0 → ∀ j, u j = 0 := by
    intro u h0 j
    have hsq : u j * u j = 0 := by
      have hle : u j * u j ≤ ∑ k : Fin n, u k * u k :=
        Finset.single_le_sum (fun k _ => mul_self_nonneg (u k)) (Finset.mem_univ j)
      have hge : 0 ≤ u j * u j := mul_self_nonneg (u j)
      linarith
    exact mul_self_eq_zero.mp hsq
  -- Inductively orthogonalize the first `k` rows of `M` while preserving `det` and not increasing row norms.
  have hStep : ∀ k : ℕ, k ≤ n →
      ∃ U : Matrix (Fin n) (Fin n) ℚ,
        U.det = M.det ∧
        (∀ i : Fin n, dot (U i) (U i) ≤ dot (M i) (M i)) ∧
        (∀ i j : Fin n, i.val < k → j.val < k → i ≠ j → dot (U i) (U j) = 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨M, rfl, fun _ => le_rfl, fun i _ hi => by omega⟩
    | succ k ih =>
      intro hk
      rcases ih (Nat.le_of_succ_le hk) with ⟨U, hDet, hNorm, hOrth⟩
      let i₀ : Fin n := ⟨k, hk⟩
      let s : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.val < k)
      have hi₀NotS : i₀ ∉ s := by simp [s, i₀]
      let c (j : Fin n) : ℚ :=
        if j ∈ s ∧ dot (U j) (U j) ≠ 0 then -(dot (U i₀) (U j) / dot (U j) (U j)) else 0
      let U' : Matrix (Fin n) (Fin n) ℚ := U.updateRow i₀ (U i₀ + ∑ j ∈ s, c j • U j)
      have hDet' : U'.det = M.det := (det_updateRow_add_finset_sum U i₀ s hi₀NotS c).trans hDet
      have hOrthNew : ∀ j ∈ s, dot (U' i₀) (U j) = 0 := by
        intro j hj
        have hU'i : U' i₀ = U i₀ + ∑ j' ∈ s, c j' • U j' := Matrix.updateRow_self
        rw [hU'i, hDotAddL, hDotSumL]
        have hjlt : j.val < k := (Finset.mem_filter.mp hj).2
        by_cases hjj : dot (U j) (U j) = 0
        · have hUj0 : ∀ t, U j t = 0 := hDotZero (U j) hjj
          have h1 : dot (U i₀) (U j) = 0 := Finset.sum_eq_zero fun t _ => by rw [hUj0 t, mul_zero]
          have h2 : ∑ j' ∈ s, dot (c j' • U j') (U j) = 0 :=
            Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun t _ => by rw [hUj0 t, mul_zero]
          rw [h1, h2, add_zero]
        · rw [Finset.sum_eq_single j]
          · rw [hDotSmulL]
            simp only [c, hj, hjj, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
            field_simp [hjj]; ring
          · intro j' hj' hne
            rw [hDotSmulL, hOrth j' j (Finset.mem_filter.mp hj').2 hjlt hne, mul_zero]
          · intro h; exact absurd hj h
      have hNorm' : ∀ i : Fin n, dot (U' i) (U' i) ≤ dot (M i) (M i) := by
        intro i
        by_cases hi : i = i₀
        · subst hi
          let w : Fin n → ℚ := ∑ j ∈ s, (-c j) • U j
          have hDecomp : U i₀ = U' i₀ + w := by
            funext t
            simp only [U', Matrix.updateRow_self, Pi.add_apply, w, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul, neg_mul, Finset.sum_neg_distrib]
            ring
          have hOrthW : dot (U' i₀) w = 0 := by
            rw [hDotSymm, hDotSumL]
            apply Finset.sum_eq_zero; intro j hj
            rw [hDotSmulL, hDotSymm, hOrthNew j hj, mul_zero]
          have hPyth : dot (U i₀) (U i₀) = dot (U' i₀) (U' i₀) + dot w w := by
            conv_lhs => rw [hDecomp]
            rw [hDotAddL, hDotSymm (U' i₀) (U' i₀ + w), hDotAddL, hDotSymm w (U' i₀ + w),
                hDotAddL, hOrthW, hDotSymm w (U' i₀), hOrthW]
            ring
          have hww := hDotNonneg w
          linarith [hNorm i₀]
        · have hEq : U' i = U i := Matrix.updateRow_ne hi
          rw [hEq]; exact hNorm i
      have hOrth' : ∀ i j : Fin n, i.val < k + 1 → j.val < k + 1 → i ≠ j → dot (U' i) (U' j) = 0 := by
        intro i j hi hj hne
        by_cases hii : i = i₀
        · subst hii
          have hjlt : j.val < k := by
            have : j.val ≠ k := fun h => hne (Fin.ext h.symm)
            omega
          have hjs : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjlt⟩
          have hU'j : U' j = U j := Matrix.updateRow_ne hne.symm
          rw [hU'j]
          exact hOrthNew j hjs
        · by_cases hji : j = i₀
          · subst hji
            have hilt : i.val < k := by
              have : i.val ≠ k := fun h => hne (Fin.ext h)
              omega
            have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hilt⟩
            have hU'i : U' i = U i := Matrix.updateRow_ne hne
            rw [hU'i, hDotSymm]
            exact hOrthNew i his
          · have hilt : i.val < k := by
              have : i.val ≠ k := fun h => hii (Fin.ext h)
              omega
            have hjlt : j.val < k := by
              have : j.val ≠ k := fun h => hji (Fin.ext h)
              omega
            have hU'i : U' i = U i := Matrix.updateRow_ne hii
            have hU'j : U' j = U j := Matrix.updateRow_ne hji
            rw [hU'i, hU'j]
            exact hOrth i j hilt hjlt hne
      exact ⟨U', hDet', hNorm', hOrth'⟩
  rcases hStep n le_rfl with ⟨U, hDet, hNorm, hOrth⟩
  have hDiag : U * Uᵀ = Matrix.diagonal (fun i : Fin n => dot (U i) (U i)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp only [↓reduceIte, dot]
    · simp only [h, ↓reduceIte]; exact hOrth i j i.isLt j.isLt h
  have hSq : M.det ^ 2 = ∏ i : Fin n, dot (U i) (U i) := by
    calc M.det ^ 2 = U.det * U.det := by rw [hDet, sq]
      _ = U.det * Uᵀ.det := by rw [Matrix.det_transpose]
      _ = (U * Uᵀ).det := (Matrix.det_mul U Uᵀ).symm
      _ = (Matrix.diagonal (fun i : Fin n => dot (U i) (U i))).det := by rw [hDiag]
      _ = ∏ i : Fin n, dot (U i) (U i) := Matrix.det_diagonal
  rw [hSq]
  calc (∏ i : Fin n, dot (U i) (U i))
      ≤ ∏ i : Fin n, dot (M i) (M i) :=
        Finset.prod_le_prod₀ (fun i _ => hDotNonneg (U i)) (fun i _ => hNorm i)
    _ = ∏ i : Fin n, ∑ j : Fin n, M i j ^ 2 := by
        apply Finset.prod_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _; ring

/-- Bordered `±1` determinant trick: for any `r × r` `{0, 1}`-matrix `M` over `ℤ`,
`2^(2r) * (M.det)^2 ≤ (r + 1)^(r + 1)`. -/
lemma binary_det_sq_bound {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ)
    (hBin : ∀ i j, M i j = 0 ∨ M i j = 1) :
    (2 : ℤ) ^ (2 * r) * M.det ^ 2 ≤ ((r + 1 : ℕ) : ℤ) ^ (r + 1) := by
  let MQ : Matrix (Fin r) (Fin r) ℚ := M.map (Int.castRingHom ℚ)
  let B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ :=
    Matrix.of fun i j =>
      if hi : i = 0 then 1
      else if hj : j = 0 then 1
      else 1 - 2 * MQ (i.pred hi) (j.pred hj)
  have hBentry : ∀ i j : Fin (r + 1), B i j ^ 2 = 1 := by
    intro i j
    dsimp only [B, Matrix.of_apply]
    split_ifs with hi hj
    · norm_num
    · norm_num
    · rcases hBin (i.pred hi) (j.pred hj) with h0 | h1
      · simp [MQ, h0]
      · simp [MQ, h1]; norm_num
  have hBhad : B.det ^ 2 ≤ ((r + 1 : ℕ) : ℚ) ^ (r + 1) := by
    calc B.det ^ 2
        ≤ ∏ i : Fin (r + 1), ∑ j : Fin (r + 1), B i j ^ 2 := hadamard_det_sq_le B
      _ = ∏ _i : Fin (r + 1), ((r + 1 : ℕ) : ℚ) := by
          apply Finset.prod_congr rfl; intro i _
          simp_rw [hBentry i]
          simp
      _ = ((r + 1 : ℕ) : ℚ) ^ (r + 1) := by simp
  -- Subtract row `0` from rows `1..r` to get `B'` with col `0` equal to `(1, 0, ..., 0)` and lower-right `-2 • MQ`.
  let B' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ :=
    Matrix.of fun i j => if i = 0 then B 0 j else B i j - B 0 j
  have hB'det : B'.det = B.det := by
    have hEq := Matrix.det_eq_of_forall_row_eq_smul_add_const_aux
      (A := B') (B := B) (s := Finset.univ.erase 0)
      (fun i => if i = 0 then 0 else (-1 : ℚ))
      (fun i hi => by
        have hi0 : i = 0 := by
          by_contra hne; exact hi (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
        simp [hi0])
      0 (Finset.notMem_erase 0 _)
      (fun i j => by
        dsimp only [B', Matrix.of_apply]
        by_cases h : i = 0 <;> simp [h, sub_eq_add_neg])
    exact hEq
  have hB'val : B'.det = (-2 : ℚ) ^ r * MQ.det := by
    rw [Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single (0 : Fin (r + 1))]
    · simp only [Fin.val_zero, pow_zero, one_mul]
      have h00 : B' 0 0 = 1 := by simp [B', B]
      rw [h00, one_mul]
      have hSub : B'.submatrix (0 : Fin (r + 1)).succAbove Fin.succ = (-2 : ℚ) • MQ := by
        ext i j
        simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.smul_apply, smul_eq_mul,
          B', B, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte, ↓reduceDIte, Fin.pred_succ]
        ring
      rw [hSub, Matrix.det_smul, Fintype.card_fin]
    · intro i _ hne
      have hi0 : B' i 0 = 0 := by simp [B', B, hne]
      rw [hi0, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hDetQ : MQ.det = (M.det : ℚ) := (RingHom.map_det (Int.castRingHom ℚ) M).symm
  have hQineq : ((2 : ℤ) ^ (2 * r) * M.det ^ 2 : ℚ) ≤ (((r + 1 : ℕ) : ℤ) ^ (r + 1) : ℚ) := by
    have hPow : ((-2 : ℚ) ^ r) ^ 2 = (2 : ℚ) ^ (2 * r) := by
      calc ((-2 : ℚ) ^ r) ^ 2 = ((-2 : ℚ) ^ 2) ^ r := by rw [← pow_mul, mul_comm, pow_mul]
        _ = ((2 : ℚ) ^ 2) ^ r := by norm_num
        _ = (2 : ℚ) ^ (2 * r) := by rw [← pow_mul]
    have hEqSq : ((2 : ℤ) ^ (2 * r) * M.det ^ 2 : ℚ) = B.det ^ 2 := by
      rw [← hB'det, hB'val, hDetQ, mul_pow, hPow]; push_cast; rfl
    rw [hEqSq]
    simpa using hBhad
  exact_mod_cast hQineq

/-- Every `r × r` `{0, 1}`-matrix with `r ≤ 3` has `|det| ≤ 2`. -/
lemma binary_minor_bound_le3 {r : ℕ} (hr : r ≤ 3) (M : Matrix (Fin r) (Fin r) ℤ)
    (hBin : ∀ i j, M i j = 0 ∨ M i j = 1) : M.det.natAbs ≤ 2 := by
  have h := binary_det_sq_bound M hBin
  have hNat : 2 ^ (2 * r) * M.det.natAbs ^ 2 ≤ (r + 1) ^ (r + 1) := by
    have hZ : ((2 ^ (2 * r) * M.det.natAbs ^ 2 : ℕ) : ℤ) ≤ (((r + 1) ^ (r + 1) : ℕ) : ℤ) := by
      push_cast; simpa [Int.natAbs_sq] using h
    exact_mod_cast hZ
  interval_cases r
  · simp [Matrix.det_fin_zero]
  · rw [Matrix.det_fin_one]; norm_num at hNat; omega
  · norm_num at hNat; nlinarith
  · norm_num at hNat; nlinarith

/-- Every `4 × 4` `{0, 1}`-matrix has `|det| ≤ 3`. -/
lemma binary_minor_bound_four (M : Matrix (Fin 4) (Fin 4) ℤ)
    (hBin : ∀ i j, M i j = 0 ∨ M i j = 1) : M.det.natAbs ≤ 3 := by
  have h := binary_det_sq_bound M hBin
  have hNat : 2 ^ 8 * M.det.natAbs ^ 2 ≤ 5 ^ 5 := by
    have hZ : ((2 ^ 8 * M.det.natAbs ^ 2 : ℕ) : ℤ) ≤ ((5 ^ 5 : ℕ) : ℤ) := by
      push_cast; simpa [Int.natAbs_sq] using h
    exact_mod_cast hZ
  nlinarith

/-- Single shared leg on 4 sites (`Fin 4`). -/
def singleLegInc : Fin 4 → Finset Unit := fun _ => {()}

/-- Indicator vector of a subset of `Fin 4` in `Fin 4 → ℤ`. -/
private def indZ4 (A : Finset (Fin 4)) : Fin 4 → ℤ := fun i => if i ∈ A then 1 else 0

/-- Indicator vector of a subset of `Fin 4` in `Fin 4 → ℚ`. -/
private def indQ4 (A : Finset (Fin 4)) : Fin 4 → ℚ := fun i => if i ∈ A then 1 else 0

/-- The two canonical 4-site single-leg real/complex gap scope families (all 4 triples, and
`{0,1,2}, {0,3}, {1,3}, {2,3}`). -/
def fourSiteType1 : Finset (Finset (Fin 4)) := {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}}
def fourSiteType2 : Finset (Finset (Fin 4)) := {{0, 1, 2}, {0, 3}, {1, 3}, {2, 3}}

private lemma boundaryLegs_singleLeg_eq {A : Finset (Fin 4)}
    (hNE : A.Nonempty) (hProp : A ≠ Finset.univ) :
    boundaryLegs singleLegInc A = {()} := by
  ext u; rcases u with ⟨⟩
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    iff_true, singleLegInc, and_true]
  refine ⟨hNE, ?_⟩
  by_contra hall; push Not at hall
  exact hProp (Finset.eq_univ_iff_forall.mpr hall)

private lemma mem_boundaryLegs_singleLeg {A : Finset (Fin 4)}
    (hNE : A.Nonempty) (hProp : A ≠ Finset.univ) :
    () ∈ boundaryLegs singleLegInc A := by
  rw [boundaryLegs_singleLeg_eq hNE hProp]
  exact Finset.mem_singleton_self ()

/-- Helper: single-leg contraction for proper nonempty scopes is the pointwise product. -/
private lemma evalSubTNK_singleLeg_proper {K : Type} [Field K]
    {Dom : Unit → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 4, HNTensorK K Dom (singleLegInc e))
    {A : Finset (Fin 4)} (hNE : A.Nonempty) (hProp : A ≠ Finset.univ)
    (x : LegAssign Dom (boundaryLegs singleLegInc A)) :
    evalSubTNK singleLegInc T A (boundaryLegs singleLegInc A) x =
      ∏ e ∈ A, T e (fun _ => x ⟨(), mem_boundaryLegs_singleLeg hNE hProp⟩) := by
  have hB : boundaryLegs singleLegInc A = {()} := boundaryLegs_singleLeg_eq hNE hProp
  have hEmp : A.biUnion singleLegInc \ boundaryLegs singleLegInc A = ∅ := by
    ext u; rcases u with ⟨⟩; simp [hB]
  unfold evalSubTNK
  have hUniq : ∀ w : LegAssign Dom (A.biUnion singleLegInc \ boundaryLegs singleLegInc A),
      w = fun l => False.elim (Finset.notMem_empty l.1 (hEmp ▸ l.2)) := fun w =>
    funext fun l => False.elim (Finset.notMem_empty l.1 (hEmp ▸ l.2))
  rw [Finset.sum_eq_single (fun l => False.elim (Finset.notMem_empty l.1 (hEmp ▸ l.2)))]
  · rw [← Finset.prod_coe_sort A]
    apply Finset.prod_congr rfl; intro e _
    apply congrArg (T e.1); funext ⟨u, _⟩
    cases u
    have hMem : () ∈ boundaryLegs singleLegInc A := mem_boundaryLegs_singleLeg hNE hProp
    simp only [hMem, ↓reduceDIte]
  · intro w _ hne; exact absurd (hUniq w) hne
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper: full contraction on `singleLegInc` is the sum over `Dom ()` of the 4-factor products. -/
private lemma evalFullTNK_singleLeg {K : Type} [Field K]
    {Dom : Unit → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 4, HNTensorK K Dom (singleLegInc e)) :
    evalFullTNK singleLegInc T ∅ emptyLegAssign =
      ∑ u : Dom (), ∏ e : Fin 4, T e (fun _ => u) := by
  unfold evalFullTNK evalSubTNK
  have hU : (Finset.univ : Finset (Fin 4)).biUnion singleLegInc \ ∅ = {()} := by
    ext x; rcases x with ⟨⟩; simp [singleLegInc]
  let eW : Dom () ≃ LegAssign Dom ((Finset.univ : Finset (Fin 4)).biUnion singleLegInc \ ∅) :=
    { toFun := fun u _ => u
      invFun := fun w => w ⟨(), hU.symm ▸ Finset.mem_singleton_self ()⟩
      left_inv := fun _ => rfl
      right_inv := fun w => funext fun ⟨x, hx⟩ => by cases x; rfl }
  let eU : Fin 4 ≃ ↥(Finset.univ : Finset (Fin 4)) :=
    ⟨fun e => ⟨e, Finset.mem_univ e⟩, fun e => e.1, fun _ => rfl, fun _ => rfl⟩
  rw [← Equiv.sum_comp eW]
  apply Finset.sum_congr rfl; intro u _
  rw [← Equiv.prod_comp eU]
  apply Finset.prod_congr rfl; intro e _
  apply congrArg (T e); funext ⟨x, _⟩
  cases x; simp only [Finset.notMem_empty, ↓reduceDIte, eW, eU, Equiv.coe_fn_mk]

/-- Permutation invariance of `HyperTNEntailsK` on `singleLegInc`. -/
private lemma singleLeg_entails_perm_iff {K : Type} [Field K]
    (σ : Equiv.Perm (Fin 4)) (P : Finset (Finset (Fin 4))) :
    HyperTNEntailsK K singleLegInc (exactPremSet singleLegInc (P.image (fun A => A.map σ.toEmbedding))) ↔
      HyperTNEntailsK K singleLegInc (exactPremSet singleLegInc P) := by
  have hOne : ∀ (τ : Equiv.Perm (Fin 4)) (Q : Finset (Finset (Fin 4))),
      HyperTNEntailsK K singleLegInc (exactPremSet singleLegInc Q) →
      HyperTNEntailsK K singleLegInc (exactPremSet singleLegInc (Q.image (fun A => A.map τ.toEmbedding))) := by
    intro τ Q hEnt
    rw [hyperTNEntailsK_exactPremSet_iff] at hEnt ⊢
    intro Dom _ _ T₁ T₂ hP
    let T₁' : ∀ e : Fin 4, HNTensorK K Dom (singleLegInc e) := fun e => T₁ (τ e)
    let T₂' : ∀ e : Fin 4, HNTensorK K Dom (singleLegInc e) := fun e => T₂ (τ e)
    have hP' : ∀ A ∈ Q,
        evalSubTNK singleLegInc T₁' A (boundaryLegs singleLegInc A) =
          evalSubTNK singleLegInc T₂' A (boundaryLegs singleLegInc A) := by
      intro A hA
      have hImg : A.map τ.toEmbedding ∈ Q.image (fun B => B.map τ.toEmbedding) :=
        Finset.mem_image_of_mem _ hA
      have hB : boundaryLegs singleLegInc (A.map τ.toEmbedding) = boundaryLegs singleLegInc A := by
        ext u; rcases u with ⟨⟩
        simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, singleLegInc,
          Finset.mem_singleton, and_true, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨⟨_, ⟨e₁, he₁, rfl⟩⟩, ⟨e₂, he₂⟩⟩
          exact ⟨⟨e₁, he₁⟩, ⟨τ.symm e₂, fun h => he₂ ⟨τ.symm e₂, h, τ.apply_symm_apply e₂⟩⟩⟩
        · rintro ⟨⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩
          exact ⟨⟨τ e₁, ⟨e₁, he₁, rfl⟩⟩, ⟨τ e₂, fun ⟨e, he, hEq⟩ => he₂ (τ.injective hEq ▸ he)⟩⟩
      funext x
      have hEq := congrFun (hP (A.map τ.toEmbedding) hImg) (fun l => x ⟨l.1, hB ▸ l.2⟩)
      have hEval : ∀ T : ∀ e : Fin 4, HNTensorK K Dom (singleLegInc e),
          evalSubTNK singleLegInc (fun e => T (τ e)) A (boundaryLegs singleLegInc A) x =
            evalSubTNK singleLegInc T (A.map τ.toEmbedding) (boundaryLegs singleLegInc (A.map τ.toEmbedding))
              (fun l => x ⟨l.1, hB ▸ l.2⟩) := by
        intro T
        have hBi : (A.map τ.toEmbedding).biUnion singleLegInc = A.biUnion singleLegInc := by
          ext u; rcases u with ⟨⟩
          simp only [Finset.mem_biUnion, Finset.mem_map, singleLegInc, Finset.mem_singleton,
            Equiv.coe_toEmbedding, and_true]
          exact ⟨fun ⟨_, ⟨e, he, _⟩⟩ => ⟨e, he⟩, fun ⟨e, he⟩ => ⟨τ e, ⟨e, he, rfl⟩⟩⟩
        unfold evalSubTNK
        let eW : LegAssign Dom (A.biUnion singleLegInc \ boundaryLegs singleLegInc A) ≃
            LegAssign Dom ((A.map τ.toEmbedding).biUnion singleLegInc \ boundaryLegs singleLegInc (A.map τ.toEmbedding)) :=
          { toFun := fun w l => w ⟨l.1, hBi ▸ hB ▸ l.2⟩
            invFun := fun w l => w ⟨l.1, hBi.symm ▸ hB.symm ▸ l.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Equiv.sum_comp eW.symm]
        apply Finset.sum_congr rfl; intro w _
        let eA : ↥A ≃ ↥(A.map τ.toEmbedding) :=
          { toFun := fun e => ⟨τ e.1, Finset.mem_map.mpr ⟨e.1, e.2, rfl⟩⟩
            invFun := fun e => ⟨τ.symm e.1, by
              rcases Finset.mem_map.mp e.2 with ⟨e', he', hEq⟩
              simpa [← hEq] using he'⟩
            left_inv := fun e => Subtype.ext (τ.symm_apply_apply e.1)
            right_inv := fun e => Subtype.ext (τ.apply_symm_apply e.1) }
        rw [← Equiv.prod_comp eA]
        apply Finset.prod_congr rfl; intro e _
        dsimp only [eA, Equiv.coe_fn_mk]
        apply congrArg (T (τ e.1)); funext ⟨u, _⟩
        cases u
        by_cases hu : () ∈ boundaryLegs singleLegInc A
        · have hu' : () ∈ boundaryLegs singleLegInc (A.map τ.toEmbedding) := hB.symm ▸ hu
          simp only [hu, hu', ↓reduceDIte]
        · have hu' : () ∉ boundaryLegs singleLegInc (A.map τ.toEmbedding) := fun h => hu (hB ▸ h)
          simp only [hu, hu', ↓reduceDIte, eW, Equiv.coe_fn_symm_mk]
      rw [hEval T₁, hEval T₂]
      exact hEq
    have hFull' := congrFun (hEnt Dom T₁' T₂' hP') emptyLegAssign
    rw [evalFullTNK_singleLeg, evalFullTNK_singleLeg] at hFull'
    funext x
    rw [TCTwoPortNoGoAndAbelianCompiler.legAssign_empty_eq x,
        evalFullTNK_singleLeg, evalFullTNK_singleLeg]
    have hRe : ∀ T : ∀ e : Fin 4, HNTensorK K Dom (singleLegInc e),
        (∑ u : Dom (), ∏ e : Fin 4, T e (fun _ => u)) =
          ∑ u : Dom (), ∏ e : Fin 4, T (τ e) (fun _ => u) := fun T =>
      Finset.sum_congr rfl fun u _ => (Equiv.prod_comp τ (fun e => T e (fun _ => u))).symm
    rw [hRe T₁, hRe T₂]
    exact hFull'
  constructor
  · intro h
    have hBack := hOne σ.symm (P.image (fun A => A.map σ.toEmbedding)) h
    have hEq : (P.image (fun A => A.map σ.toEmbedding)).image (fun A => A.map σ.symm.toEmbedding) = P := by
      ext A
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
        have : (B.map σ.toEmbedding).map σ.symm.toEmbedding = B := by
          ext e; simp
        rwa [this]
      · intro hA
        exact ⟨A.map σ.toEmbedding, ⟨A, hA, rfl⟩, by ext e; simp⟩
    rwa [hEq] at hBack
  · exact hOne σ P

/-- Removing the empty scope `∅` does not affect entailment on `singleLegInc`. -/
private lemma singleLeg_entails_filter_nonempty_iff {K : Type} [Field K]
    (P : Finset (Finset (Fin 4))) :
    HyperTNEntailsK K singleLegInc (exactPremSet singleLegInc P) ↔
      HyperTNEntailsK K singleLegInc (exactPremSet singleLegInc (P.filter Finset.Nonempty)) := by
  rw [hyperTNEntailsK_exactPremSet_iff, hyperTNEntailsK_exactPremSet_iff]
  constructor
  · intro h Dom _ _ T₁ T₂ hP
    apply h Dom T₁ T₂
    intro A hA
    by_cases hNE : A.Nonempty
    · exact hP A (Finset.mem_filter.mpr ⟨hA, hNE⟩)
    · have hE : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNE
      subst hE; funext x; unfold evalSubTNK; simp
  · intro h Dom _ _ T₁ T₂ hP
    exact h Dom T₁ T₂ fun A hA => hP A (Finset.mem_filter.mp hA).1

/-- Helper: `fourSiteType1` (all 4 triples) has a real/complex gap on `singleLegInc`. -/
private lemma fourSiteType1_gap :
    HyperTNEntailsK ℝ singleLegInc (exactPremSet singleLegInc fourSiteType1) ∧
    ¬ HyperTNEntailsK ℂ singleLegInc (exactPremSet singleLegInc fourSiteType1) := by
  constructor
  · rw [hyperTNEntailsK_exactPremSet_iff]
    intro Dom _ _ T₁ T₂ hP
    funext x; rw [TCTwoPortNoGoAndAbelianCompiler.legAssign_empty_eq x,
      evalFullTNK_singleLeg, evalFullTNK_singleLeg]
    apply Finset.sum_congr rfl; intro u _
    have hEqA : ∀ A ∈ fourSiteType1, (∏ e ∈ A, T₁ e (fun _ => u)) = ∏ e ∈ A, T₂ e (fun _ => u) := by
      intro A hA
      have hNE : A.Nonempty := by
        simp only [fourSiteType1, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl | rfl | rfl <;> decide
      have hProp : A ≠ Finset.univ := by
        simp only [fourSiteType1, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl | rfl | rfl <;> decide
      have h := congrFun (hP A hA) (fun _ => u)
      rwa [evalSubTNK_singleLeg_proper T₁ hNE hProp, evalSubTNK_singleLeg_proper T₂ hNE hProp] at h
    let a (e : Fin 4) : ℝ := T₁ e (fun _ => u)
    let b (e : Fin 4) : ℝ := T₂ e (fun _ => u)
    have h012 : a 0 * (a 1 * a 2) = b 0 * (b 1 * b 2) := by
      simpa [Finset.prod_insert, Finset.prod_pair] using hEqA {0, 1, 2} (by simp [fourSiteType1])
    have h013 : a 0 * (a 1 * a 3) = b 0 * (b 1 * b 3) := by
      simpa [Finset.prod_insert, Finset.prod_pair] using hEqA {0, 1, 3} (by simp [fourSiteType1])
    have h023 : a 0 * (a 2 * a 3) = b 0 * (b 2 * b 3) := by
      simpa [Finset.prod_insert, Finset.prod_pair] using hEqA {0, 2, 3} (by simp [fourSiteType1])
    have h123 : a 1 * (a 2 * a 3) = b 1 * (b 2 * b 3) := by
      simpa [Finset.prod_insert, Finset.prod_pair] using hEqA {1, 2, 3} (by simp [fourSiteType1])
    rw [Fin.prod_univ_four, Fin.prod_univ_four]
    have hinj : Function.Injective (fun t : ℝ => t ^ 3) :=
      (Odd.strictMono_pow (⟨1, by norm_num⟩ : Odd 3)).injective
    apply hinj
    show (a 0 * a 1 * a 2 * a 3) ^ 3 = (b 0 * b 1 * b 2 * b 3) ^ 3
    calc (a 0 * a 1 * a 2 * a 3) ^ 3
        = (a 0 * (a 1 * a 2)) * (a 0 * (a 1 * a 3)) * (a 0 * (a 2 * a 3)) * (a 1 * (a 2 * a 3)) := by ring
      _ = (b 0 * (b 1 * b 2)) * (b 0 * (b 1 * b 3)) * (b 0 * (b 2 * b 3)) * (b 1 * (b 2 * b 3)) := by
          rw [h012, h013, h023, h123]
      _ = (b 0 * b 1 * b 2 * b 3) ^ 3 := by ring
  · rcases exists_complex_cube_root with ⟨ω, hω3, hωNe⟩
    intro hEnt
    rw [hyperTNEntailsK_exactPremSet_iff] at hEnt
    have hFull := congrFun (hEnt (fun _ => PUnit) (fun _ _ => (1 : ℂ)) (fun _ _ => ω) (by
      intro A hA; funext x
      rw [evalSubTNK_dim1_unit, evalSubTNK_dim1_unit, Finset.prod_const_one, Finset.prod_const]
      have hcard : A.card = 3 := by
        simp only [fourSiteType1, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl | rfl | rfl <;> decide
      rw [hcard, hω3])) emptyLegAssign
    unfold evalFullTNK at hFull
    rw [evalSubTNK_dim1_unit, evalSubTNK_dim1_unit, Finset.prod_const_one, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin] at hFull
    have h4 : ω ^ 4 = ω := by calc ω ^ 4 = ω ^ 3 * ω := by ring
      _ = ω := by rw [hω3, one_mul]
    exact hωNe (h4.symm.trans hFull.symm)

/-- Helper: `fourSiteType2` (`{0,1,2}, {0,3}, {1,3}, {2,3}`) has a real/complex gap on `singleLegInc`. -/
private lemma fourSiteType2_gap :
    HyperTNEntailsK ℝ singleLegInc (exactPremSet singleLegInc fourSiteType2) ∧
    ¬ HyperTNEntailsK ℂ singleLegInc (exactPremSet singleLegInc fourSiteType2) := by
  constructor
  · rw [hyperTNEntailsK_exactPremSet_iff]
    intro Dom _ _ T₁ T₂ hP
    funext x; rw [TCTwoPortNoGoAndAbelianCompiler.legAssign_empty_eq x,
      evalFullTNK_singleLeg, evalFullTNK_singleLeg]
    apply Finset.sum_congr rfl; intro u _
    have hEqA : ∀ A ∈ fourSiteType2, (∏ e ∈ A, T₁ e (fun _ => u)) = ∏ e ∈ A, T₂ e (fun _ => u) := by
      intro A hA
      have hNE : A.Nonempty := by
        simp only [fourSiteType2, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl | rfl | rfl <;> decide
      have hProp : A ≠ Finset.univ := by
        simp only [fourSiteType2, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl | rfl | rfl <;> decide
      have h := congrFun (hP A hA) (fun _ => u)
      rwa [evalSubTNK_singleLeg_proper T₁ hNE hProp, evalSubTNK_singleLeg_proper T₂ hNE hProp] at h
    let a (e : Fin 4) : ℝ := T₁ e (fun _ => u)
    let b (e : Fin 4) : ℝ := T₂ e (fun _ => u)
    have h012 : a 0 * a 1 * a 2 = b 0 * b 1 * b 2 := by
      have h := hEqA {0, 1, 2} (by simp [fourSiteType2])
      rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide),
          Finset.prod_insert (by decide), Finset.prod_pair (by decide)] at h
      linarith
    have h03 : a 0 * a 3 = b 0 * b 3 := by
      simpa [Finset.prod_pair] using hEqA {0, 3} (by simp [fourSiteType2])
    have h13 : a 1 * a 3 = b 1 * b 3 := by
      simpa [Finset.prod_pair] using hEqA {1, 3} (by simp [fourSiteType2])
    have h23 : a 2 * a 3 = b 2 * b 3 := by
      simpa [Finset.prod_pair] using hEqA {2, 3} (by simp [fourSiteType2])
    rw [Fin.prod_univ_four, Fin.prod_univ_four]
    exact real_type2_pointwise_eq h012 h03 h13 h23
  · rcases exists_complex_cube_root with ⟨ω, hω3, hωNe⟩
    have hω0 : ω ≠ 0 := fun h => by rw [h, zero_pow (by decide)] at hω3; exact zero_ne_one hω3
    intro hEnt
    rw [hyperTNEntailsK_exactPremSet_iff] at hEnt
    have hFull := congrFun (hEnt (fun _ => PUnit) (fun _ _ => (1 : ℂ))
      (fun e _ => if e = 3 then ω⁻¹ else ω) (by
        intro A hA; funext x
        rw [evalSubTNK_dim1_unit, evalSubTNK_dim1_unit, Finset.prod_const_one]
        simp only [fourSiteType2, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl | rfl | rfl
        · rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
          simp only [show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
            show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte]
          symm
          calc ω * (ω * ω) = ω ^ 3 := by ring
            _ = 1 := hω3
        · rw [Finset.prod_pair (by decide)]
          simp only [show (0 : Fin 4) ≠ 3 by decide, ↓reduceIte]
          exact (mul_inv_cancel₀ hω0).symm
        · rw [Finset.prod_pair (by decide)]
          simp only [show (1 : Fin 4) ≠ 3 by decide, ↓reduceIte]
          exact (mul_inv_cancel₀ hω0).symm
        · rw [Finset.prod_pair (by decide)]
          simp only [show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte]
          exact (mul_inv_cancel₀ hω0).symm)) emptyLegAssign
    unfold evalFullTNK at hFull
    rw [evalSubTNK_dim1_unit, evalSubTNK_dim1_unit, Finset.prod_const_one, Fin.prod_univ_four] at hFull
    simp only [show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
      show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte] at hFull
    have hω2 : ω ^ 2 = 1 := by
      calc ω ^ 2 = ω * ω * ω * ω⁻¹ := by field_simp [hω0]
        _ = 1 := hFull.symm
    have hω1 : ω = 1 := by
      calc ω = ω ^ 2 * ω := by rw [hω2, one_mul]
        _ = ω ^ 3 := by ring
        _ = 1 := hω3
    exact hωNe hω1

/-- Helper: given a finite family `Q : Finset (Finset (Fin 4))`, extract a maximal linearly
independent subset `B ⊆ Q` over `ℚ` together with `r = B.card ≤ 4` pivot columns whose `r × r`
binary submatrix `M₀` has `M₀.det ≠ 0`, and Cramer's rule `M₀.det • v ∈ L` for every `v` in the
rational span of `Q`. -/
private lemma fin4_binary_pivot_cramer (Q : Finset (Finset (Fin 4))) :
    ∃ (r : ℕ) (_ : r ≤ 4) (B : Fin r → Finset (Fin 4)) (M₀ : Matrix (Fin r) (Fin r) ℤ),
      (∀ i, B i ∈ Q) ∧
      LinearIndependent ℚ (fun i : Fin r => indQ4 (B i)) ∧
      (∀ i j, M₀ i j = 0 ∨ M₀ i j = 1) ∧
      M₀.det ≠ 0 ∧
      (∀ v : Fin 4 → ℤ, (fun j => (v j : ℚ)) ∈ Submodule.span ℚ (indQ4 '' (Q : Set (Finset (Fin 4)))) →
        M₀.det • v ∈ AddSubgroup.closure (indZ4 '' (Q : Set (Finset (Fin 4))))) := by
  classical
  -- Choose a maximal linearly independent subset `Bset ⊆ Q` over `ℚ`.
  let IndepSets : Finset (Finset (Finset (Fin 4))) :=
    Q.powerset.filter (fun B => LinearIndependent ℚ (fun a : B => indQ4 a.val))
  have hEmpIn : (∅ : Finset (Finset (Fin 4))) ∈ IndepSets := by
    simp only [IndepSets, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.empty_subset Q, linearIndependent_empty_type⟩
  rcases Finset.exists_max_image IndepSets Finset.card ⟨∅, hEmpIn⟩ with ⟨Bset, hBmem, hBmax⟩
  have hBsub : Bset ⊆ Q := Finset.mem_powerset.mp (Finset.mem_filter.mp hBmem).1
  have hBindep : LinearIndependent ℚ (fun a : Bset => indQ4 a.val) := (Finset.mem_filter.mp hBmem).2
  have hBspan : Submodule.span ℚ (indQ4 '' (Q : Set (Finset (Fin 4)))) ≤
      Submodule.span ℚ (Set.range (fun a : Bset => indQ4 a.val)) := by
    rw [Submodule.span_le]
    rintro _ ⟨A, hAQ, rfl⟩
    by_cases hAB : A ∈ Bset
    · exact Submodule.subset_span ⟨⟨A, hAB⟩, rfl⟩
    · by_contra hNotSpan
      let B' : Finset (Finset (Fin 4)) := insert A Bset
      have hB'sub : B' ⊆ Q := Finset.insert_subset hAQ hBsub
      have hB'indep : LinearIndependent ℚ (fun a : B' => indQ4 a.val) := by
        let eIns : Option Bset ≃ B' :=
          { toFun := fun o => match o with
              | none => ⟨A, Finset.mem_insert_self A Bset⟩
              | some b => ⟨b.val, Finset.mem_insert_of_mem b.2⟩
            invFun := fun b =>
              if h : b.val = A then none
              else some ⟨b.val, (Finset.mem_insert.mp b.2).resolve_left h⟩
            left_inv := fun o => by
              cases o with
              | none => simp
              | some b =>
                have hne : b.val ≠ A := fun h => hAB (h ▸ b.2)
                simp [hne]
            right_inv := fun b => by
              by_cases h : b.val = A
              · simp [h]; exact Subtype.ext h.symm
              · simp [h] }
        rw [← linearIndependent_equiv' eIns
          (g := fun o : Option Bset => match o with | none => indQ4 A | some b => indQ4 b.val)
          (by funext o; cases o <;> rfl)]
        rw [linearIndependent_option]
        exact ⟨hBindep, hNotSpan⟩
      have hB'in : B' ∈ IndepSets := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB'sub, hB'indep⟩
      have hle := hBmax B' hB'in
      rw [Finset.card_insert_of_notMem hAB] at hle
      omega
  set r : ℕ := Bset.card
  have hrLe4 : r ≤ 4 := by
    have h1 := hBindep.fintype_card_le_finrank
    simp only [Fintype.card_coe, Module.finrank_fin_fun] at h1
    exact h1
  let eB : Fin r ≃ Bset := (Fintype.equivFinOfCardEq (Fintype.card_coe Bset)).symm
  let B : Fin r → Finset (Fin 4) := fun i => (eB i).val
  have hB_in_Q : ∀ i, B i ∈ Q := fun i => hBsub (eB i).2
  have hB_indep : LinearIndependent ℚ (fun i : Fin r => indQ4 (B i)) :=
    hBindep.comp eB eB.injective
  -- Choose a maximal linearly independent subset `Cset ⊆ Fin 4` of columns of `i ↦ indQ4 (B i)`.
  let colVec (j : Fin 4) : Fin r → ℚ := fun i => indQ4 (B i) j
  let ColIndep : Finset (Finset (Fin 4)) :=
    Finset.univ.powerset.filter (fun C => LinearIndependent ℚ (fun j : C => colVec j.val))
  have hCEmp : (∅ : Finset (Fin 4)) ∈ ColIndep := by
    simp only [ColIndep, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.empty_subset _, linearIndependent_empty_type⟩
  rcases Finset.exists_max_image ColIndep Finset.card ⟨∅, hCEmp⟩ with ⟨Cset, hCmem, hCmax⟩
  have hCindep : LinearIndependent ℚ (fun j : Cset => colVec j.val) := (Finset.mem_filter.mp hCmem).2
  have hCspanAll : Submodule.span ℚ (Set.range (fun j : Cset => colVec j.val)) = ⊤ := by
    -- First show every `colVec j` lies in the span of `Cset`.
    have hColsIn : ∀ j : Fin 4, colVec j ∈ Submodule.span ℚ (Set.range (fun j' : Cset => colVec j'.val)) := by
      intro j
      by_cases hj : j ∈ Cset
      · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
      · by_contra hNot
        let C' : Finset (Fin 4) := insert j Cset
        have hC'indep : LinearIndependent ℚ (fun k : C' => colVec k.val) := by
          let eIns : Option Cset ≃ C' :=
            { toFun := fun o => match o with
                | none => ⟨j, Finset.mem_insert_self j Cset⟩
                | some c => ⟨c.val, Finset.mem_insert_of_mem c.2⟩
              invFun := fun c =>
                if h : c.val = j then none
                else some ⟨c.val, (Finset.mem_insert.mp c.2).resolve_left h⟩
              left_inv := fun o => by
                cases o with
                | none => simp
                | some c =>
                  have hne : c.val ≠ j := fun h => hj (h ▸ c.2)
                  simp [hne]
              right_inv := fun c => by
                by_cases h : c.val = j
                · simp [h]; exact Subtype.ext h.symm
                · simp [h] }
          rw [← linearIndependent_equiv' eIns
            (g := fun o : Option Cset => match o with | none => colVec j | some c => colVec c.val)
            (by funext o; cases o <;> rfl)]
          rw [linearIndependent_option]
          exact ⟨hCindep, hNot⟩
        have hC'in : C' ∈ ColIndep :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hC'indep⟩
        have hle := hCmax C' hC'in
        rw [Finset.card_insert_of_notMem hj] at hle
        omega
    -- If the span were not `⊤`, a nonzero linear functional vanishes on every `colVec j`,
    -- contradicting linear independence of the rows `i ↦ indQ4 (B i)`!
    by_contra hNeTop
    set Scol := Submodule.span ℚ (Set.range (fun j' : Cset => colVec j'.val))
    rcases Submodule.exists_isCompl Scol with ⟨Tcol, hST⟩
    have hTne : Tcol ≠ ⊥ := by
      intro hBot
      apply hNeTop
      have := hST.sup_eq_top
      rwa [hBot, sup_bot_eq] at this
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hTne with ⟨t₀, ht₀T, ht₀Ne⟩
    -- Take linear functional `φ : (Fin r → ℚ) →ₗ[ℚ] ℚ` projecting onto `Tcol` and evaluating at a nonzero coord.
    let πT : (Fin r → ℚ) →ₗ[ℚ] Tcol := Tcol.projectionOnto Scol hST.symm
    have hπt₀ : (πT t₀).val = t₀ := congrArg Subtype.val (Submodule.projectionOnto_apply_left hST.symm ⟨t₀, ht₀T⟩)
    have hExI : ∃ i₀ : Fin r, (πT t₀).val i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact ht₀Ne (hπt₀ ▸ funext hall)
    rcases hExI with ⟨i₀, hi₀⟩
    let c (i : Fin r) : ℚ := (πT (Pi.single i 1)).val i₀
    have hcEval : ∀ u : Fin r → ℚ, (∑ i : Fin r, c i * u i) = (πT u).val i₀ := by
      intro u
      have hu : u = ∑ i : Fin r, u i • Pi.single i (1 : ℚ) := by
        funext k; simp [Finset.sum_apply, Pi.single_apply]
      have hπ : πT u = ∑ i : Fin r, u i • πT (Pi.single i 1) := by
        conv_lhs => rw [hu]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
      have hi := congrFun (congrArg Subtype.val hπ) i₀
      simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul] at hi
      rw [hi]; exact Finset.sum_congr rfl fun i _ => by dsimp only [c]; ring
    have hLinDep : ∑ i : Fin r, c i • indQ4 (B i) = 0 := by
      funext j
      rw [Finset.sum_apply]
      have h1 : (∑ i : Fin r, (c i • indQ4 (B i)) j) = ∑ i : Fin r, c i * colVec j i :=
        Finset.sum_congr rfl fun i _ => rfl
      rw [h1, hcEval (colVec j)]
      have h0 : πT (colVec j) = 0 := Submodule.projectionOnto_apply_right hST.symm ⟨colVec j, hColsIn j⟩
      rw [h0]; rfl
    have hc0 : ∀ i : Fin r, c i = 0 := Fintype.linearIndependent_iff.mp hB_indep c hLinDep
    have hContr : (πT t₀).val i₀ = 0 := by
      rw [← hcEval t₀]
      exact Finset.sum_eq_zero fun i _ => by rw [hc0 i, zero_mul]
    exact hi₀ hContr
  -- Therefore `Cset.card = r`!
  have hCcard : Cset.card = r := by
    have hBasis : Module.Basis Cset ℚ (Fin r → ℚ) := Module.Basis.mk hCindep hCspanAll.ge
    have hEq := Module.finrank_eq_card_basis hBasis
    rw [Module.finrank_fin_fun, Fintype.card_coe] at hEq
    exact hEq.symm
  let eC : Fin r ≃ Cset := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hCcard])).symm
  let M₀ : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j => indZ4 (B i) (eC j).val
  have hM₀Bin : ∀ i j, M₀ i j = 0 ∨ M₀ i j = 1 := fun i j => by
    dsimp only [M₀, Matrix.of_apply, indZ4]; split_ifs <;> simp
  let M₀Q : Matrix (Fin r) (Fin r) ℚ := M₀.map (Int.castRingHom ℚ)
  have hM₀Q_eq : ∀ i j, M₀Q i j = indQ4 (B i) (eC j).val := fun i j => by
    dsimp only [M₀Q, M₀, Matrix.map_apply, Matrix.of_apply, indZ4, indQ4]
    split_ifs <;> simp
  have hM₀Q_det_ne : M₀Q.det ≠ 0 := by
    intro h0
    have hNotIndep : ¬ LinearIndependent ℚ M₀Q.col := by
      -- If `M₀Q.det = 0`, `M₀Q.toLin'` is not injective on `Fin r → ℚ`, hence columns are dependent!
      intro hInd
      have hInj : Function.Injective M₀Q.mulVec := by
        intro x y hxy
        have hsub : M₀Q.mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
        have hLin : ∑ j : Fin r, (x j - y j) • M₀Q.col j = 0 := by
          funext i
          have hi := congrFun hsub i
          simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.zero_apply] at hi
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Pi.zero_apply]
          rw [← hi]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
        have hzero := Fintype.linearIndependent_iff.mp hInd (fun j => x j - y j) hLin
        funext j; exact sub_eq_zero.mp (hzero j)
      have hSurj : Function.Surjective M₀Q.toLin' :=
        LinearMap.injective_iff_surjective.mp hInj
      let eLin : (Fin r → ℚ) ≃ₗ[ℚ] (Fin r → ℚ) := LinearEquiv.ofBijective M₀Q.toLin' ⟨hInj, hSurj⟩
      let N : Matrix (Fin r) (Fin r) ℚ := Matrix.toLin'.symm eLin.symm.toLinearMap
      have hMN : M₀Q * N = 1 := by
        apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'.apply_symm_apply]
        exact LinearMap.ext fun x => eLin.apply_symm_apply x
      have h1 : M₀Q.det * N.det = 1 := by rw [← Matrix.det_mul, hMN, Matrix.det_one]
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    apply hNotIndep
    have hColEq : M₀Q.col = fun j => colVec (eC j).val := by
      funext j i; exact hM₀Q_eq i j
    rw [hColEq]
    exact hCindep.comp eC eC.injective
  have hM₀DetNe : M₀.det ≠ 0 := by
    intro h0; apply hM₀Q_det_ne
    rw [show M₀Q.det = (M₀.det : ℚ) from (RingHom.map_det (Int.castRingHom ℚ) M₀).symm, h0]
    simp
  refine ⟨r, hrLe4, B, M₀, hB_in_Q, hB_indep, hM₀Bin, hM₀DetNe, fun v hv => ?_⟩
  have hvB := hBspan hv
  have hRangeEq : Set.range (fun a : Bset => indQ4 a.val) = Set.range (fun i : Fin r => indQ4 (B i)) := by
    ext x; constructor
    · rintro ⟨a, rfl⟩; exact ⟨eB.symm a, by simp [B]⟩
    · rintro ⟨i, rfl⟩; exact ⟨eB i, rfl⟩
  rw [hRangeEq, Submodule.mem_span_range_iff_exists_fun] at hvB
  rcases hvB with ⟨c, hc⟩
  -- Restrict `hc` to the `r` pivot columns `eC j`: `M₀Qᵀ *ᵥ c = fun j => (v (eC j) : ℚ)`.
  have hSys : M₀Qᵀ.mulVec c = fun j : Fin r => (v (eC j).val : ℚ) := by
    funext j
    have hj := congrFun hc (eC j).val
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [← hj]
    exact Finset.sum_congr rfl fun i _ => by rw [hM₀Q_eq i j, mul_comm]
  -- Multiply by `(M₀Qᵀ).adjugate` (Cramer's rule!) to clear denominators!
  let k : Fin r → ℤ := (M₀ᵀ).adjugate.mulVec (fun j : Fin r => v (eC j).val)
  have hDetC : ∀ i : Fin r, (M₀.det : ℚ) * c i = (k i : ℚ) := by
    intro i
    have hAdj := congrArg (fun u => (M₀Qᵀ).adjugate.mulVec u) hSys
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose,
        Matrix.smul_mulVec, Matrix.one_mulVec] at hAdj
    have hi := congrFun hAdj i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    rw [show M₀Q.det = (M₀.det : ℚ) from (RingHom.map_det (Int.castRingHom ℚ) M₀).symm] at hi
    rw [hi]
    have hAdjMap : (M₀Qᵀ).adjugate = (M₀ᵀ).adjugate.map (Int.castRingHom ℚ) := by
      have hT : M₀Qᵀ = M₀ᵀ.map (Int.castRingHom ℚ) := by ext a b; rfl
      rw [hT, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, RingHom.mapMatrix_apply]
    rw [hAdjMap]
    simp only [k, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul,
      eq_intCast]
  have hEqZ : M₀.det • v = ∑ i : Fin r, k i • indZ4 (B i) := by
    funext j
    apply Int.cast_injective (α := ℚ)
    have hj := congrFun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum,
      Int.cast_mul] at hj ⊢
    calc (M₀.det : ℚ) * (v j : ℚ)
        = (M₀.det : ℚ) * ∑ i : Fin r, c i * indQ4 (B i) j := by rw [hj]
      _ = ∑ i : Fin r, ((M₀.det : ℚ) * c i) * indQ4 (B i) j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin r, (k i : ℚ) * (indZ4 (B i) j : ℚ) := by
          apply Finset.sum_congr rfl; intro i _
          rw [hDetC i]
          congr 1; dsimp only [indQ4, indZ4]; split_ifs <;> simp
  rw [hEqZ]
  exact sum_mem fun i _ => AddSubgroup.zsmul_mem
    (AddSubgroup.closure (indZ4 '' (Q : Set (Finset (Fin 4)))))
    (AddSubgroup.subset_closure ⟨B i, hB_in_Q i, rfl⟩) (k i)

private lemma prod_zpow_eq_one_of_mem_closure {K : Type} [Field K]
    (Q : Finset (Finset (Fin 4))) (ρ : Fin 4 → K)
    (hρNe : ∀ e, ρ e ≠ 0) (hBase : ∀ A ∈ Q, (∏ e ∈ A, ρ e) = 1)
    {v : Fin 4 → ℤ} (hv : v ∈ AddSubgroup.closure (indZ4 '' (Q : Set (Finset (Fin 4))))) :
    (∏ e : Fin 4, (ρ e) ^ (v e)) = 1 := by
  refine AddSubgroup.closure_induction (p := fun w _ => (∏ e : Fin 4, (ρ e) ^ (w e)) = 1)
    ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨A, hAQ, rfl⟩
    have h1 : (∏ e : Fin 4, (ρ e) ^ (indZ4 A e)) = ∏ e ∈ A, ρ e := by
      rw [← Finset.prod_subset (Finset.subset_univ A) (fun e _ he => by simp [indZ4, he])]
      exact Finset.prod_congr rfl fun e he => by simp [indZ4, he]
    rw [h1]
    exact hBase A hAQ
  · simp
  · intro x y _ _ hx hy
    have hmul : (∏ e : Fin 4, (ρ e) ^ ((x + y) e)) =
        (∏ e : Fin 4, (ρ e) ^ (x e)) * (∏ e : Fin 4, (ρ e) ^ (y e)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun e _ => zpow_add₀ (hρNe e) (x e) (y e)
    rw [hmul, hx, hy, mul_one]
  · intro x _ hx
    have hinv : (∏ e : Fin 4, (ρ e) ^ ((-x) e)) = (∏ e : Fin 4, (ρ e) ^ (x e))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun e _ => zpow_neg (ρ e) (x e)
    rw [hinv, hx, inv_one]

private lemma singleLeg_fin4_zmod3_detector
    (Q : Finset (Finset (Fin 4)))
    (hQProp : ∀ A ∈ Q, A.Nonempty ∧ A ≠ Finset.univ)
    (hRealQ : HyperTNEntailsK ℝ singleLegInc (exactPremSet singleLegInc Q))
    (hNotCQ : ¬ HyperTNEntailsK ℂ singleLegInc (exactPremSet singleLegInc Q)) :
    4 ≤ Q.card ∧
    Submodule.span ℚ (indQ4 '' (Q : Set (Finset (Fin 4)))) = ⊤ ∧
    ∃ s : Fin 4 → ZMod 3,
      (∀ A ∈ Q, (∑ j ∈ A, s j) = 0) ∧ (∑ j : Fin 4, s j) ≠ 0 := by
  classical
  have hMain : 4 ≤ Q.card ∧
      Submodule.span ℚ (indQ4 '' (Q : Set (Finset (Fin 4)))) = ⊤ ∧
      ∃ s : Fin 4 → ZMod 3,
        (∀ A ∈ Q, (∑ j ∈ A, s j) = 0) ∧ (∑ j : Fin 4, s j) ≠ 0 := by
    -- Step 1: Every site `i : Fin 4` is covered by some `A ∈ Q`.
    have hCov : ∀ i₀ : Fin 4, ∃ A ∈ Q, i₀ ∈ A := by
      intro i₀
      by_contra hUncov; push Not at hUncov
      rw [hyperTNEntailsK_exactPremSet_iff] at hRealQ
      have hFull := congrFun (hRealQ (fun _ => PUnit) (fun _ _ => (1 : ℝ))
        (fun e _ => if e = i₀ then 0 else 1) (by
          intro A hA; funext x
          rw [evalSubTNK_dim1_unit, evalSubTNK_dim1_unit, Finset.prod_const_one]
          symm; apply Finset.prod_eq_one; intro e he
          have hne : e ≠ i₀ := fun h => hUncov A hA (h ▸ he)
          simp [hne])) emptyLegAssign
      unfold evalFullTNK at hFull
      rw [evalSubTNK_dim1_unit, evalSubTNK_dim1_unit, Finset.prod_const_one,
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp)] at hFull
      norm_num at hFull
    -- Step 2: `indQ4 univ ∈ span_ℚ Q` (otherwise a rational orthogonal weight gives a real `2^(z_i)` twin).
    let VQ : Submodule ℚ (Fin 4 → ℚ) := Submodule.span ℚ (indQ4 '' (Q : Set (Finset (Fin 4))))
    have hUnivVQ : (fun _ : Fin 4 => (1 : ℚ)) ∈ VQ := by
      by_contra hNot
      rcases Submodule.exists_isCompl VQ with ⟨T, hVT⟩
      let πT : (Fin 4 → ℚ) →ₗ[ℚ] T := T.projectionOnto VQ hVT.symm
      have hπNe : (πT (fun _ => 1)).val ≠ 0 := by
        intro h0
        have hmem : (fun _ : Fin 4 => (1 : ℚ)) ∈ VQ ⊔ T := by rw [hVT.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hmem with ⟨v, hv, t, ht, hvt⟩
        have hπt : πT (fun _ => 1) = ⟨t, ht⟩ := by
          rw [← hvt, map_add, Submodule.projectionOnto_apply_right hVT.symm ⟨v, hv⟩,
              Submodule.projectionOnto_apply_left hVT.symm ⟨t, ht⟩, zero_add]
        have ht0 : t = 0 := (congrArg Subtype.val hπt).symm.trans h0
        rw [ht0, add_zero] at hvt
        exact hNot (hvt ▸ hv)
      have hEx : ∃ i₀ : Fin 4, (πT (fun _ => 1)).val i₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hπNe (funext hall)
      rcases hEx with ⟨i₀, hi₀⟩
      let φ (j : Fin 4) : ℚ := (πT (Pi.single j 1)).val i₀
      have hEval : ∀ u : Fin 4 → ℚ, (∑ j : Fin 4, φ j * u j) = (πT u).val i₀ := by
        intro u
        have hu : u = ∑ j : Fin 4, u j • Pi.single j (1 : ℚ) := by
          funext k; simp [Finset.sum_apply, Pi.single_apply]
        have hπ : πT u = ∑ j : Fin 4, u j • πT (Pi.single j 1) := by
          conv_lhs => rw [hu]; rw [map_sum]
          exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
        have hi := congrFun (congrArg Subtype.val hπ) i₀
        simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul] at hi
        rw [hi]; exact Finset.sum_congr rfl fun j _ => by dsimp only [φ]; ring
      let D : ℕ := ∏ j : Fin 4, (φ j).den
      have hDpos : 0 < D := Finset.prod_pos fun j _ => (φ j).den_pos
      let z (j : Fin 4) : ℤ := ((D / (φ j).den : ℕ) : ℤ) * (φ j).num
      have hzCast : ∀ j : Fin 4, (z j : ℚ) = (D : ℚ) * φ j := by
        intro j
        have hdvd : (φ j).den ∣ D := Finset.dvd_prod_of_mem (fun k => (φ k).den) (Finset.mem_univ j)
        have hmul : ((D / (φ j).den : ℕ) : ℚ) * ((φ j).den : ℚ) = (D : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        have hden : ((φ j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (φ j).den_pos)
        dsimp only [z]; push_cast
        calc ((D / (φ j).den : ℕ) : ℚ) * ((φ j).num : ℚ)
            = (((D / (φ j).den : ℕ) : ℚ) * ((φ j).den : ℚ)) * (((φ j).num : ℚ) / ((φ j).den : ℚ)) := by
              field_simp [hden]
          _ = (D : ℚ) * φ j := by rw [hmul, Rat.num_div_den]
      have hzA : ∀ A ∈ Q, (∑ j ∈ A, z j) = 0 := by
        intro A hA
        apply Int.cast_injective (α := ℚ)
        rw [Int.cast_sum, Int.cast_zero]
        have h1 : (∑ j ∈ A, (z j : ℚ)) = (D : ℚ) * ∑ j : Fin 4, φ j * indQ4 A j := by
          rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin 4 => j ∈ A)]
          have hF1 : Finset.univ.filter (fun j : Fin 4 => j ∈ A) = A := by ext j; simp
          have hF2 : ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => j ∉ A), (D : ℚ) * (φ j * indQ4 A j) = 0 :=
            Finset.sum_eq_zero fun j hj => by simp [indQ4, (Finset.mem_filter.mp hj).2]
          rw [hF1, hF2, add_zero]
          exact Finset.sum_congr rfl fun j hj => by rw [hzCast j]; simp [indQ4, hj]
        rw [h1, hEval (indQ4 A)]
        have h0 : πT (indQ4 A) = 0 :=
          Submodule.projectionOnto_apply_right hVT.symm ⟨indQ4 A, Submodule.subset_span ⟨A, hA, rfl⟩⟩
        rw [h0]; simp
      have hzU : (∑ j : Fin 4, z j) ≠ 0 := by
        intro h0
        have hq : (D : ℚ) * (πT (fun _ => 1)).val i₀ = 0 := by
          rw [← hEval (fun _ => 1), Finset.mul_sum]
          have h2 : ∑ j : Fin 4, (D : ℚ) * (φ j * 1) = ∑ j : Fin 4, (z j : ℚ) :=
            Finset.sum_congr rfl fun j _ => by rw [mul_one, hzCast j]
          rw [h2, ← Int.cast_sum, h0, Int.cast_zero]
        exact hi₀ ((mul_eq_zero.mp hq).resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hDpos)))
      -- Real dim-1 twin `T₁ ≡ 1`, `T₂ j = 2^(z j)` refutes `hRealQ`!
      rw [hyperTNEntailsK_exactPremSet_iff] at hRealQ
      have h2ne : (2 : ℝ) ≠ 0 := by norm_num
      have hProdZpow : ∀ A : Finset (Fin 4), (∏ j ∈ A, (2 : ℝ) ^ (z j)) = (2 : ℝ) ^ (∑ j ∈ A, z j) := by
        intro A
        induction A using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ h2ne]
      have hFull := congrFun (hRealQ (fun _ => PUnit) (fun _ _ => (1 : ℝ))
        (fun e _ => (2 : ℝ) ^ (z e)) (by
          intro A hA; funext x
          rw [evalSubTNK_dim1_unit, evalSubTNK_dim1_unit, Finset.prod_const_one, hProdZpow A,
              hzA A hA, zpow_zero])) emptyLegAssign
      unfold evalFullTNK at hFull
      rw [evalSubTNK_dim1_unit, evalSubTNK_dim1_unit, Finset.prod_const_one, hProdZpow] at hFull
      have h2gt : (1 : ℝ) < 2 := by norm_num
      rcases lt_or_gt_of_ne hzU with hlt | hgt
      · have hlt1 : (2 : ℝ) ^ (∑ j : Fin 4, z j) < (2 : ℝ) ^ (0 : ℤ) :=
          zpow_lt_zpow_right₀ h2gt hlt
        rw [zpow_zero] at hlt1; linarith
      · have hgt1 : (2 : ℝ) ^ (0 : ℤ) < (2 : ℝ) ^ (∑ j : Fin 4, z j) :=
          zpow_lt_zpow_right₀ h2gt hgt
        rw [zpow_zero] at hgt1; linarith
    -- Step 3: `indZ2 univ ∈ span_{ZMod 2} Q` (otherwise real `±1` twin refutes `hRealQ`).
    let W2 : Submodule (ZMod 2) (Fin 4 → ZMod 2) :=
      Submodule.span (ZMod 2) ((Q.image indZ2 : Finset (Fin 4 → ZMod 2)) : Set (Fin 4 → ZMod 2))
    have hUnivW2 : (fun _ : Fin 4 => (1 : ZMod 2)) ∈ W2 := by
      by_contra hNot
      rcases exists_zmod2_hyperplane_sep W2 (fun _ => 1) hNot with ⟨s, hsW, hs1⟩
      rw [hyperTNEntailsK_exactPremSet_iff] at hRealQ
      have hFull := congrFun (hRealQ (fun _ => PUnit) (fun _ _ => (1 : ℝ))
        (fun e _ => if s e then -1 else 1) (by
          intro A hA; funext x
          rw [evalSubTNK_dim1_unit, evalSubTNK_dim1_unit, Finset.prod_const_one]
          have h0 := hsW (indZ2 A) (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hA)))
          have hSum0 : (∑ e ∈ A, if s e then (1 : ZMod 2) else 0) = 0 := by
            have hF1 : Finset.univ.filter (fun e : Fin 4 => e ∈ A) = A := by ext e; simp
            have hF2 : ∑ e ∈ Finset.univ.filter (fun e : Fin 4 => e ∉ A),
                (if s e then (1 : ZMod 2) else 0) * indZ2 A e = 0 :=
              Finset.sum_eq_zero fun e he => by simp [indZ2, (Finset.mem_filter.mp he).2]
            calc (∑ e ∈ A, if s e then (1 : ZMod 2) else 0)
                = ∑ e ∈ A, (if s e then (1 : ZMod 2) else 0) * indZ2 A e :=
                  Finset.sum_congr rfl fun e he => by simp [indZ2, he]
              _ = (∑ e ∈ Finset.univ.filter (fun e : Fin 4 => e ∈ A),
                    (if s e then (1 : ZMod 2) else 0) * indZ2 A e) +
                  (∑ e ∈ Finset.univ.filter (fun e : Fin 4 => e ∉ A),
                    (if s e then (1 : ZMod 2) else 0) * indZ2 A e) := by rw [hF1, hF2, add_zero]
              _ = ∑ e : Fin 4, (if s e then (1 : ZMod 2) else 0) * indZ2 A e :=
                  Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : Fin 4 => e ∈ A) _
              _ = 0 := h0
          exact ((prod_negOne_of_sum_zmod2 s A).1 hSum0).symm)) emptyLegAssign
      unfold evalFullTNK at hFull
      rw [evalSubTNK_dim1_unit, evalSubTNK_dim1_unit, Finset.prod_const_one] at hFull
      rw [(prod_negOne_of_sum_zmod2 s Finset.univ).2 (by simpa using hs1)] at hFull
      norm_num at hFull
    -- Step 4: From `hNotCQ`, extract a pointwise nonzero complex ratio `ρ : Fin 4 → ℂˣ` killing `L` with `∏ ρ ≠ 1`,
    -- hence `(fun _ => 1 : Fin 4 → ℤ) ∉ L`!
    let L : AddSubgroup (Fin 4 → ℤ) := AddSubgroup.closure (indZ4 '' (Q : Set (Finset (Fin 4))))
    have hUnivNotL : (fun _ : Fin 4 => (1 : ℤ)) ∉ L := by
      intro hInL
      apply hNotCQ
      rw [hyperTNEntailsK_exactPremSet_iff]
      intro Dom _ _ T₁ T₂ hP
      funext x; rw [TCTwoPortNoGoAndAbelianCompiler.legAssign_empty_eq x,
        evalFullTNK_singleLeg, evalFullTNK_singleLeg]
      apply Finset.sum_congr rfl; intro u _
      let a (e : Fin 4) : ℂ := T₁ e (fun _ => u)
      let b (e : Fin 4) : ℂ := T₂ e (fun _ => u)
      have hEqA : ∀ A ∈ Q, (∏ e ∈ A, a e) = ∏ e ∈ A, b e := fun A hA => by
        have h := congrFun (hP A hA) (fun _ => u)
        rwa [evalSubTNK_singleLeg_proper T₁ (hQProp A hA).1 (hQProp A hA).2,
             evalSubTNK_singleLeg_proper T₂ (hQProp A hA).1 (hQProp A hA).2] at h
      by_cases ha0 : (∏ e : Fin 4, a e) = 0
      · rw [ha0]
        rcases Finset.prod_eq_zero_iff.mp ha0 with ⟨i₀, _, hai₀⟩
        rcases hCov i₀ with ⟨A₀, hA₀Q, hi₀A₀⟩
        have hbA₀ : (∏ e ∈ A₀, b e) = 0 := by
          rw [← hEqA A₀ hA₀Q]; exact Finset.prod_eq_zero hi₀A₀ hai₀
        rcases Finset.prod_eq_zero_iff.mp hbA₀ with ⟨j₀, _, hbj₀⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ j₀) hbj₀).symm
      · have haNe : ∀ e : Fin 4, a e ≠ 0 := fun e h => ha0 (Finset.prod_eq_zero (Finset.mem_univ e) h)
        have hbNe : ∀ e : Fin 4, b e ≠ 0 := by
          intro e hbe
          rcases hCov e with ⟨Ae, hAeQ, heAe⟩
          have haAe : (∏ i ∈ Ae, a i) = 0 := by
            rw [hEqA Ae hAeQ]; exact Finset.prod_eq_zero heAe hbe
          rcases Finset.prod_eq_zero_iff.mp haAe with ⟨i₀, _, hai₀⟩
          exact haNe i₀ hai₀
        let ρ (e : Fin 4) : ℂ := a e / b e
        have hρNe : ∀ e, ρ e ≠ 0 := fun e => div_ne_zero (haNe e) (hbNe e)
        have hBase : ∀ A ∈ Q, (∏ e ∈ A, ρ e) = 1 := fun A hAQ => by
          simp only [ρ, Finset.prod_div_distrib, hEqA A hAQ]
          exact div_self (Finset.prod_ne_zero_iff.mpr fun e _ => hbNe e)
        have hU1 := prod_zpow_eq_one_of_mem_closure Q ρ hρNe hBase hInL
        simp only [zpow_one, ρ, Finset.prod_div_distrib] at hU1
        exact (div_eq_one_iff_eq (Finset.prod_ne_zero_iff.mpr fun e _ => hbNe e)).mp hU1
    -- Step 5: Pivot minor + Hadamard bound forces `r = 4` and `M₀.det.natAbs = 3`!
    rcases fin4_binary_pivot_cramer Q with ⟨r, hrLe4, B, M₀, hBQ, hB_indep, hM₀Bin, hM₀DetNe, hCramer⟩
    have hTors2_ruleOut : M₀.det.natAbs = 1 ∨ M₀.det.natAbs = 2 → False := by
      intro h12
      rcases h12 with h1 | h2
      · have hIn := hCramer (fun _ => 1) hUnivVQ
        rcases Int.natAbs_eq M₀.det with hPos | hNeg
        · rw [h1] at hPos; exact hUnivNotL (by simpa [hPos] using hIn)
        · rw [h1] at hNeg
          have hNegIn : -((fun _ : Fin 4 => (1 : ℤ))) ∈ L := by simpa [hNeg] using hIn
          exact hUnivNotL (by simpa using L.neg_mem hNegIn)
      · -- `|M₀.det| = 2`, so `2 • v ∈ L` for every `v` in the rational span! Combined with `hUnivW2` → `univ ∈ L`!
        have hTwoIn : ∀ v : Fin 4 → ℤ, (fun j => (v j : ℚ)) ∈ VQ → (2 : ℤ) • v ∈ L := by
          intro v hv
          have hIn := hCramer v hv
          rcases Int.natAbs_eq M₀.det with hPos | hNeg
          · rw [h2] at hPos; simpa [hPos] using hIn
          · rw [h2] at hNeg
            have hNegIn : (-2 : ℤ) • v ∈ L := by simpa [hNeg] using hIn
            simpa [neg_smul] using L.neg_mem hNegIn
        rw [Submodule.mem_span_finset] at hUnivW2
        rcases hUnivW2 with ⟨c, _, hcSum⟩
        let J : Finset (Finset (Fin 4)) := Q.filter (fun A => c (indZ2 A) = 1)
        let ℓ : Fin 4 → ℤ := ∑ A ∈ J, indZ4 A
        have hℓL : ℓ ∈ L := sum_mem fun A hA =>
          AddSubgroup.subset_closure ⟨A, (Finset.mem_filter.mp hA).1, rfl⟩
        have hEven : ∀ j : Fin 4, (2 : ℤ) ∣ (1 - ℓ j) := by
          intro j
          have hj := congrFun hcSum j
          rw [Finset.sum_apply] at hj
          have hindInj : Function.Injective (indZ2 (E := Fin 4)) := by
            intro A₁ A₂ hEq; ext x; have hx := congrFun hEq x
            by_cases h1 : x ∈ A₁ <;> by_cases h2 : x ∈ A₂ <;> simp [indZ2, h1, h2] at hx ⊢
          have hRew : (∑ v ∈ Q.image indZ2, (c v • v) j) = ∑ A ∈ J, indZ2 A j := by
            rw [Finset.sum_image (fun _ _ _ _ h => hindInj h)]
            rw [← Finset.sum_filter_add_sum_filter_not Q (fun A => c (indZ2 A) = 1)]
            have hZ : ∑ A ∈ Q.filter (fun A => ¬ c (indZ2 A) = 1), (c (indZ2 A) • indZ2 A) j = 0 := by
              apply Finset.sum_eq_zero; intro A hA
              have hne := (Finset.mem_filter.mp hA).2
              have hc0 : c (indZ2 A) = 0 := by
                generalize c (indZ2 A) = z at hne ⊢; fin_cases z
                · rfl
                · exact absurd rfl hne
              simp [hc0]
            rw [hZ, add_zero]
            exact Finset.sum_congr rfl fun A hA => by simp [(Finset.mem_filter.mp hA).2]
          rw [hRew] at hj
          have hCast : ((1 - ℓ j : ℤ) : ZMod 2) = 0 := by
            have hℓCast : ((ℓ j : ℤ) : ZMod 2) = ∑ A ∈ J, indZ2 A j := by
              simp only [ℓ, Finset.sum_apply, Int.cast_sum]
              exact Finset.sum_congr rfl fun A _ => by dsimp only [indZ4, indZ2]; split_ifs <;> simp
            rw [Int.cast_sub, Int.cast_one, hℓCast, hj, sub_self]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hCast
        let w : Fin 4 → ℤ := fun j => (1 - ℓ j) / 2
        have h2w : (2 : ℤ) • w = (fun _ => 1) - ℓ := by
          funext j; simp only [Pi.smul_apply, zsmul_eq_mul, Pi.sub_apply, w]
          exact Int.mul_ediv_cancel' (hEven j)
        have hwVQ : (fun j => (w j : ℚ)) ∈ VQ := by
          have hℓVQ : (fun j => (ℓ j : ℚ)) ∈ VQ := by
            have hEq : (fun j => (ℓ j : ℚ)) = ∑ A ∈ J, indQ4 A := by
              funext j; simp only [ℓ, Finset.sum_apply, Int.cast_sum]
              exact Finset.sum_congr rfl fun A _ => by dsimp only [indZ4, indQ4]; split_ifs <;> simp
            rw [hEq]; exact sum_mem fun A hA => Submodule.subset_span ⟨A, (Finset.mem_filter.mp hA).1, rfl⟩
          have hDiffVQ : (fun j => (((2 : ℤ) • w) j : ℚ)) ∈ VQ := by
            rw [h2w]
            have hEq : (fun j => (((fun _ : Fin 4 => (1 : ℤ)) - ℓ) j : ℚ)) = (fun _ => 1) - (fun j => (ℓ j : ℚ)) := by
              funext j; simp
            rw [hEq]; exact VQ.sub_mem hUnivVQ hℓVQ
          have hScale : (fun j => (w j : ℚ)) = ((1 : ℚ) / 2) • (fun j => (((2 : ℤ) • w) j : ℚ)) := by
            funext j; simp
          rw [hScale]; exact VQ.smul_mem _ hDiffVQ
        have h2wL : (2 : ℤ) • w ∈ L := hTwoIn w hwVQ
        rw [h2w] at h2wL
        exact hUnivNotL (by simpa [sub_add_cancel] using L.add_mem h2wL hℓL)
    have hr4 : r = 4 := by
      by_contra hne
      have hle3 : r ≤ 3 := by omega
      have hbd := binary_minor_bound_le3 hle3 M₀ hM₀Bin
      have hpos : 0 < M₀.det.natAbs := Int.natAbs_pos.mpr hM₀DetNe
      exact hTors2_ruleOut (by omega)
    subst hr4
    have hDet3 : M₀.det.natAbs = 3 := by
      have hbd := binary_minor_bound_four M₀ hM₀Bin
      have hpos : 0 < M₀.det.natAbs := Int.natAbs_pos.mpr hM₀DetNe
      by_contra hne3
      exact hTors2_ruleOut (by omega)
    -- Step 6: Since `r = 4`, `VQ = ⊤`, `4 ≤ Q.card`, and `3 • v ∈ L` for EVERY `v : Fin 4 → ℤ`!
    have hVQtop : VQ = ⊤ := by
      have hSub : Submodule.span ℚ (Set.range (fun i : Fin 4 => indQ4 (B i))) ≤ VQ := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨B i, hBQ i, rfl⟩
      have hRkB : Module.finrank ℚ (Submodule.span ℚ (Set.range (fun i : Fin 4 => indQ4 (B i)))) = 4 := by
        rw [Module.finrank_eq_card_basis (Module.Basis.span hB_indep), Fintype.card_fin]
      have hRkTop : Module.finrank ℚ (Fin 4 → ℚ) = 4 := Module.finrank_fin_fun ℚ
      have hGe : 4 ≤ Module.finrank ℚ VQ := le_of_eq_of_le hRkB.symm (Submodule.finrank_mono hSub)
      have hLe : Module.finrank ℚ VQ ≤ 4 := le_of_le_of_eq (Submodule.finrank_le VQ) hRkTop
      exact Submodule.eq_top_of_finrank_eq (by rw [hRkTop]; omega)
    have hQcardGe4 : 4 ≤ Q.card := by
      have hBinj : Function.Injective B := fun i₁ i₂ h => hB_indep.injective (congrArg indQ4 h)
      have hImgSub : (Finset.univ.image B) ⊆ Q := by
        intro A hA; rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩; exact hBQ i
      calc 4 = Fintype.card (Fin 4) := (Fintype.card_fin 4).symm
        _ = (Finset.univ.image B).card := (Finset.card_image_of_injective Finset.univ hBinj).symm
        _ ≤ Q.card := Finset.card_le_card hImgSub
    have hThreeIn : ∀ v : Fin 4 → ℤ, (3 : ℤ) • v ∈ L := by
      intro v
      have hv : (fun j => (v j : ℚ)) ∈ VQ := by rw [hVQtop]; trivial
      have hIn := hCramer v hv
      rcases Int.natAbs_eq M₀.det with hPos | hNeg
      · rw [hDet3] at hPos; simpa [hPos] using hIn
      · rw [hDet3] at hNeg
        have hNegIn : (-3 : ℤ) • v ∈ L := by simpa [hNeg] using hIn
        simpa [neg_smul] using L.neg_mem hNegIn
    -- Step 7: Extract a `ZMod 3` detecting character `s : Fin 4 → ZMod 3` killing every `A ∈ Q` with `∑ s ≠ 0`.
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let indZ3 (A : Finset (Fin 4)) : Fin 4 → ZMod 3 := fun i => if i ∈ A then 1 else 0
    let W3 : Submodule (ZMod 3) (Fin 4 → ZMod 3) :=
      Submodule.span (ZMod 3) ((Q.image indZ3 : Finset (Fin 4 → ZMod 3)) : Set (Fin 4 → ZMod 3))
    have hUnivNotW3 : (fun _ : Fin 4 => (1 : ZMod 3)) ∉ W3 := by
      intro hMem
      rw [Submodule.mem_span_finset] at hMem
      rcases hMem with ⟨c, _, hcSum⟩
      have hindInj : Function.Injective indZ3 := by
        intro A₁ A₂ hEq; ext x; have hx := congrFun hEq x
        by_cases h1 : x ∈ A₁ <;> by_cases h2 : x ∈ A₂ <;> simp [indZ3, h1, h2] at hx ⊢
      let ℓ : Fin 4 → ℤ := ∑ A ∈ Q, ((c (indZ3 A)).val : ℤ) • indZ4 A
      have hℓL : ℓ ∈ L := sum_mem fun A hA =>
        L.zsmul_mem (AddSubgroup.subset_closure ⟨A, hA, rfl⟩) _
      have hDiv3 : ∀ j : Fin 4, (3 : ℤ) ∣ (1 - ℓ j) := by
        intro j
        have hj := congrFun hcSum j
        rw [Finset.sum_apply, Finset.sum_image (fun _ _ _ _ h => hindInj h)] at hj
        have hCast : ((1 - ℓ j : ℤ) : ZMod 3) = 0 := by
          have hℓCast : ((ℓ j : ℤ) : ZMod 3) = ∑ A ∈ Q, (c (indZ3 A) • indZ3 A) j := by
            simp only [ℓ, Finset.sum_apply, Pi.smul_apply]
            rw [Int.cast_sum]
            refine Finset.sum_congr rfl fun A _ => ?_
            simp only [smul_eq_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
            congr 1; dsimp only [indZ4, indZ3]; split_ifs <;> simp
          rw [Int.cast_sub, Int.cast_one, hℓCast, hj, sub_self]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hCast
      let w : Fin 4 → ℤ := fun j => (1 - ℓ j) / 3
      have h3w : (3 : ℤ) • w = (fun _ => 1) - ℓ := by
        funext j; simp only [Pi.smul_apply, zsmul_eq_mul, Pi.sub_apply, w]
        exact Int.mul_ediv_cancel' (hDiv3 j)
      have h3wL : (3 : ℤ) • w ∈ L := hThreeIn w
      rw [h3w] at h3wL
      exact hUnivNotL (by simpa [sub_add_cancel] using L.add_mem h3wL hℓL)
    rcases Submodule.exists_isCompl W3 with ⟨T3, hWT3⟩
    let πT3 : (Fin 4 → ZMod 3) →ₗ[ZMod 3] T3 := T3.projectionOnto W3 hWT3.symm
    have hπ3Ne : (πT3 (fun _ => 1)).val ≠ 0 := by
      intro h0
      have hmem : (fun _ : Fin 4 => (1 : ZMod 3)) ∈ W3 ⊔ T3 := by rw [hWT3.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hmem with ⟨v, hv, t, ht, hvt⟩
      have hπt : πT3 (fun _ => 1) = ⟨t, ht⟩ := by
        rw [← hvt, map_add, Submodule.projectionOnto_apply_right hWT3.symm ⟨v, hv⟩,
            Submodule.projectionOnto_apply_left hWT3.symm ⟨t, ht⟩, zero_add]
      have ht0 : t = 0 := (congrArg Subtype.val hπt).symm.trans h0
      rw [ht0, add_zero] at hvt
      exact hUnivNotW3 (hvt ▸ hv)
    have hEx3 : ∃ i₀ : Fin 4, (πT3 (fun _ => 1)).val i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hπ3Ne (funext hall)
    rcases hEx3 with ⟨i₀, hi₀⟩
    let s (j : Fin 4) : ZMod 3 := (πT3 (Pi.single j 1)).val i₀
    have hsEval : ∀ u : Fin 4 → ZMod 3, (∑ j : Fin 4, s j * u j) = (πT3 u).val i₀ := by
      intro u
      have hu : u = ∑ j : Fin 4, u j • Pi.single j (1 : ZMod 3) := by
        funext k; simp [Finset.sum_apply, Pi.single_apply]
      have hπ : πT3 u = ∑ j : Fin 4, u j • πT3 (Pi.single j 1) := by
        conv_lhs => rw [hu]; rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
      have hi := congrFun (congrArg Subtype.val hπ) i₀
      simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul] at hi
      rw [hi]; exact Finset.sum_congr rfl fun j _ => by dsimp only [s]; ring
    have hsKill : ∀ A ∈ Q, (∑ j ∈ A, s j) = 0 := by
      intro A hA
      have h1 : (∑ j ∈ A, s j) = ∑ j : Fin 4, s j * indZ3 A j := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin 4 => j ∈ A)]
        have hF1 : Finset.univ.filter (fun j : Fin 4 => j ∈ A) = A := by ext j; simp
        have hF2 : ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => j ∉ A), s j * indZ3 A j = 0 :=
          Finset.sum_eq_zero fun j hj => by simp [indZ3, (Finset.mem_filter.mp hj).2]
        rw [hF1, hF2, add_zero]
        exact Finset.sum_congr rfl fun j hj => by simp [indZ3, hj]
      rw [h1, hsEval (indZ3 A)]
      have h0 : πT3 (indZ3 A) = 0 :=
        Submodule.projectionOnto_apply_right hWT3.symm
          ⟨indZ3 A, Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hA))⟩
      rw [h0]; rfl
    have hsSumNe : (∑ j : Fin 4, s j) ≠ 0 := by
      have h1 : (∑ j : Fin 4, s j) = (πT3 (fun _ => 1)).val i₀ := by
        simpa [mul_one] using hsEval (fun _ => 1)
      rw [h1]; exact hi₀
    exact ⟨hQcardGe4, hVQtop, s, hsKill, hsSumNe⟩
  exact hMain

/-- **HEADLINE THEOREM 1F (`fourSite_singleLeg_real_complex_classification`):**
Complete classification of proper-scope families on 4 sites sharing a single leg that entail over
`ℝ` and fail over `ℂ`: up to permutation `σ : Equiv.Perm (Fin 4)` (and freely adding/removing
the empty scope `∅`), they are **precisely** the 4 triples (`fourSiteType1`) or
`{0,1,2}, {0,3}, {1,3}, {2,3}` (`fourSiteType2`)! -/
theorem fourSite_singleLeg_real_complex_classification
    (P : Finset (Finset (Fin 4))) (hProp : ∀ A ∈ P, A ≠ Finset.univ) :
    (HyperTNEntailsK ℝ singleLegInc (exactPremSet singleLegInc P) ∧
     ¬ HyperTNEntailsK ℂ singleLegInc (exactPremSet singleLegInc P)) ↔
    ∃ σ : Equiv.Perm (Fin 4),
      P.filter Finset.Nonempty = fourSiteType1.image (fun A => A.map σ.toEmbedding) ∨
      P.filter Finset.Nonempty = fourSiteType2.image (fun A => A.map σ.toEmbedding) := by
  constructor
  · rintro ⟨hReal, hNotC⟩
    let Q : Finset (Finset (Fin 4)) := P.filter Finset.Nonempty
    have hRealQ : HyperTNEntailsK ℝ singleLegInc (exactPremSet singleLegInc Q) :=
      (singleLeg_entails_filter_nonempty_iff P).mp hReal
    have hNotCQ : ¬ HyperTNEntailsK ℂ singleLegInc (exactPremSet singleLegInc Q) := fun h =>
      hNotC ((singleLeg_entails_filter_nonempty_iff P).mpr h)
    have hQProp : ∀ A ∈ Q, A.Nonempty ∧ A ≠ Finset.univ := fun A hA =>
      ⟨(Finset.mem_filter.mp hA).2, hProp A (Finset.mem_filter.mp hA).1⟩
    let VQ : Submodule ℚ (Fin 4 → ℚ) := Submodule.span ℚ (indQ4 '' (Q : Set (Finset (Fin 4))))
    rcases singleLeg_fin4_zmod3_detector Q hQProp hRealQ hNotCQ with ⟨hQcardGe4, hVQtop, s, hsKill, hsSumNe⟩
    -- Step 8: Show `∀ j : Fin 4, s j ≠ 0`!
    have hsAllNe : ∀ j : Fin 4, s j ≠ 0 := by
      by_contra hEx0; push Not at hEx0; rcases hEx0 with ⟨j₀, hj₀⟩
      let posS : Finset (Fin 4) := Finset.univ.filter (fun j => s j = 1)
      let negS : Finset (Fin 4) := Finset.univ.filter (fun j => s j = 2)
      have hDisjPN : Disjoint posS negS := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by
        rw [h1] at h2; exact absurd h2 (by decide)
      have hSubErase : posS ∪ negS ⊆ Finset.univ.erase j₀ := by
        intro j hj
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩
        intro hEq; subst hEq
        rcases Finset.mem_union.mp hj with h1 | h2
        · have := (Finset.mem_filter.mp h1).2; rw [hj₀] at this; exact absurd this (by decide)
        · have := (Finset.mem_filter.mp h2).2; rw [hj₀] at this; exact absurd this (by decide)
      have hSumCard : posS.card + negS.card ≤ 3 := by
        rw [← Finset.card_union_of_disjoint hDisjPN]
        have hle := Finset.card_le_card hSubErase
        rwa [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin] at hle
      have hz3 : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := fun z => by
        match z with
        | ⟨0, _⟩ => exact Or.inl rfl
        | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
        | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)
      have hZ3sum : (∑ j : Fin 4, s j) = (posS.card : ZMod 3) + 2 * (negS.card : ZMod 3) := by
        have hPart : Finset.univ = posS ∪ negS ∪ Finset.univ.filter (fun j => s j = 0) := by
          ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, posS, negS,
            true_iff]
          rcases hz3 (s j) with hz | hz | hz <;> simp [hz]
        have hDisj0 : Disjoint (posS ∪ negS) (Finset.univ.filter (fun j => s j = 0)) := by
          rw [Finset.disjoint_left]; intro j hj1 hj0
          have h0 := (Finset.mem_filter.mp hj0).2
          rcases Finset.mem_union.mp hj1 with h1 | h2
          · have := (Finset.mem_filter.mp h1).2; rw [h0] at this; exact absurd this (by decide)
          · have := (Finset.mem_filter.mp h2).2; rw [h0] at this; exact absurd this (by decide)
        conv_lhs => rw [hPart]
        rw [Finset.sum_union hDisj0, Finset.sum_union hDisjPN]
        have hP : ∑ j ∈ posS, s j = (posS.card : ZMod 3) := by
          rw [Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp hj).2), Finset.sum_const,
              nsmul_eq_mul, mul_one]
        have hN : ∑ j ∈ negS, s j = 2 * (negS.card : ZMod 3) := by
          rw [Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp hj).2), Finset.sum_const,
              nsmul_eq_mul, mul_comm]
        have hZ : ∑ j ∈ Finset.univ.filter (fun j => s j = 0), s j = 0 :=
          Finset.sum_eq_zero fun j hj => (Finset.mem_filter.mp hj).2
        rw [hP, hN, hZ, add_zero]
      by_cases hP3 : posS.card = 3
      · have hN0 : negS.card = 0 := by omega
        rw [hP3, hN0] at hZ3sum
        exact hsSumNe (hZ3sum.trans (by decide))
      · by_cases hN3 : negS.card = 3
        · have hP0 : posS.card = 0 := by omega
          rw [hP0, hN3] at hZ3sum
          exact hsSumNe (hZ3sum.trans (by decide))
        · -- Both `posS.card ≤ 2` and `negS.card ≤ 2`! Signed integer lift `sZ` is orthogonal to `VQ = ⊤`!
          let sZ (j : Fin 4) : ℤ := if s j = 0 then 0 else if s j = 1 then 1 else -1
          have hsZCast : ∀ j : Fin 4, (sZ j : ZMod 3) = s j := fun j => by
            dsimp only [sZ]; rcases hz3 (s j) with hz | hz | hz <;> (rw [hz]; decide)
          have hsZKill : ∀ A ∈ Q, (∑ j ∈ A, sZ j) = 0 := by
            intro A hA
            have hDiv : (3 : ℤ) ∣ ∑ j ∈ A, sZ j := by
              change ((3 : ℕ) : ℤ) ∣ ∑ j ∈ A, sZ j
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
              simp_rw [hsZCast]; exact hsKill A hA
            have hUp : ∑ j ∈ A, sZ j ≤ (posS.card : ℤ) := by
              have h1 : ∑ j ∈ A, sZ j ≤ ∑ j ∈ A, (if j ∈ posS then (1 : ℤ) else 0) :=
                Finset.sum_le_sum fun j _ => by
                  dsimp only [sZ, posS]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  rcases hz3 (s j) with hz | hz | hz <;> (rw [hz]; decide)
              have h2 : ∑ j ∈ A, (if j ∈ posS then (1 : ℤ) else 0) ≤
                  ∑ j : Fin 4, (if j ∈ posS then (1 : ℤ) else 0) :=
                Finset.sum_le_univ_sum_of_nonneg fun j => by split_ifs <;> norm_num
              have h3 : ∑ j : Fin 4, (if j ∈ posS then (1 : ℤ) else 0) = (posS.card : ℤ) := by
                rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
              linarith
            have hLo : -(negS.card : ℤ) ≤ ∑ j ∈ A, sZ j := by
              have h1 : ∑ j ∈ A, (if j ∈ negS then (-1 : ℤ) else 0) ≤ ∑ j ∈ A, sZ j :=
                Finset.sum_le_sum fun j _ => by
                  dsimp only [sZ, negS]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  rcases hz3 (s j) with hz | hz | hz <;> (rw [hz]; decide)
              have h2 : ∑ j : Fin 4, (if j ∈ negS then (-1 : ℤ) else 0) ≤
                  ∑ j ∈ A, (if j ∈ negS then (-1 : ℤ) else 0) := by
                have := Finset.sum_le_univ_sum_of_nonneg (s := A)
                  (f := fun j : Fin 4 => if j ∈ negS then (1 : ℤ) else 0)
                  (fun j => by split_ifs <;> norm_num)
                have hnegA : ∑ j ∈ A, (if j ∈ negS then (-1 : ℤ) else 0) =
                    -(∑ j ∈ A, (if j ∈ negS then (1 : ℤ) else 0)) := by
                  rw [← Finset.sum_neg_distrib]
                  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
                have hnegU : ∑ j : Fin 4, (if j ∈ negS then (-1 : ℤ) else 0) =
                    -(∑ j : Fin 4, (if j ∈ negS then (1 : ℤ) else 0)) := by
                  rw [← Finset.sum_neg_distrib]
                  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
                linarith
              have h3 : ∑ j : Fin 4, (if j ∈ negS then (-1 : ℤ) else 0) = -(negS.card : ℤ) := by
                rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; ring
              linarith
            rcases hDiv with ⟨k, hk⟩
            have hP2 : posS.card ≤ 2 := by omega
            have hN2 : negS.card ≤ 2 := by omega
            have hk0 : k = 0 := by omega
            omega
          -- Therefore `sZ` vanishes on ALL of `VQ = ⊤`, forcing `s = 0`!
          let ψ : (Fin 4 → ℚ) →ₗ[ℚ] ℚ :=
            { toFun := fun u => ∑ j : Fin 4, (sZ j : ℚ) * u j
              map_add' := fun u v => by
                simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
              map_smul' := fun c u => by
                simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => by ring }
          have hψZero : ∀ u ∈ VQ, ψ u = 0 := by
            intro u hu
            refine Submodule.span_induction (p := fun w _ => ψ w = 0) ?_ ?_ ?_ ?_ hu
            · rintro _ ⟨A, hAQ, rfl⟩
              dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]
              have h1 : (∑ j : Fin 4, (sZ j : ℚ) * indQ4 A j) = ∑ j ∈ A, (sZ j : ℚ) := by
                rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin 4 => j ∈ A)]
                have hF1 : Finset.univ.filter (fun j : Fin 4 => j ∈ A) = A := by ext j; simp
                have hF2 : ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => j ∉ A), (sZ j : ℚ) * indQ4 A j = 0 :=
                  Finset.sum_eq_zero fun j hj => by simp [indQ4, (Finset.mem_filter.mp hj).2]
                rw [hF1, hF2, add_zero]
                exact Finset.sum_congr rfl fun j hj => by simp [indQ4, hj]
              rw [h1, ← Int.cast_sum, hsZKill A hAQ, Int.cast_zero]
            · simp
            · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
            · intro c x _ hx; rw [map_smul, hx, smul_zero]
          have hsAll0 : ∀ j : Fin 4, s j = 0 := by
            intro j
            have h0 := hψZero (Pi.single j 1) (by dsimp only [VQ]; rw [hVQtop]; trivial)
            simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
            have hz0 : sZ j = 0 := Int.cast_eq_zero.mp h0
            rw [← hsZCast j, hz0, Int.cast_zero]
          exact hsSumNe (Finset.sum_eq_zero fun j _ => hsAll0 j)
    -- Step 9: Classify `s : Fin 4 → {1, 2} ⊂ ZMod 3` into the two `S₄`-orbits!
    have hz3' : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := fun z => by
      match z with
      | ⟨0, _⟩ => exact Or.inl rfl
      | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
      | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)
    let posS : Finset (Fin 4) := Finset.univ.filter (fun j => s j = 1)
    let t (j : Fin 4) : ZMod 3 := if posS.card ≤ 1 then -s j else s j
    have htKill : ∀ A ∈ Q, (∑ j ∈ A, t j) = 0 := by
      intro A hA
      by_cases h : posS.card ≤ 1
      · simp only [t, h, ↓reduceIte, Finset.sum_neg_distrib, hsKill A hA, neg_zero]
      · simp only [t, h, ↓reduceIte, hsKill A hA]
    have htAllNe : ∀ j : Fin 4, t j = 1 ∨ t j = 2 := by
      intro j
      have hne := hsAllNe j
      dsimp only [t]
      rcases hz3' (s j) with hz | hz | hz
      · exact absurd hz hne
      · split_ifs <;> (rw [hz]; decide)
      · split_ifs <;> (rw [hz]; decide)
    let tPos : Finset (Fin 4) := Finset.univ.filter (fun j => t j = 1)
    have htPosCard : tPos.card = 4 ∨ tPos.card = 3 := by
      have hNo2 : posS.card ≠ 2 := by
        intro h2
        apply hsSumNe
        have hSum : (∑ j : Fin 4, s j) = (posS.card : ZMod 3) + 2 * ((4 - posS.card : ℕ) : ZMod 3) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => s j = 1)]
          have h1 : ∑ j ∈ posS, s j = (posS.card : ZMod 3) := by
            rw [Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp hj).2), Finset.sum_const,
                nsmul_eq_mul, mul_one]
          have hComp : ∀ j ∈ Finset.univ.filter (fun j : Fin 4 => ¬ s j = 1), s j = 2 := by
            intro j hj
            have hne0 := hsAllNe j
            have hne1 := (Finset.mem_filter.mp hj).2
            rcases hz3' (s j) with hz | hz | hz
            · exact absurd hz hne0
            · exact absurd hz hne1
            · exact hz
          have h2' : ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => ¬ s j = 1), s j =
              2 * ((Finset.univ.filter (fun j : Fin 4 => ¬ s j = 1)).card : ZMod 3) := by
            rw [Finset.sum_congr rfl hComp, Finset.sum_const, nsmul_eq_mul, mul_comm]
          have hCardC : (Finset.univ.filter (fun j : Fin 4 => ¬ s j = 1)).card = 4 - posS.card := by
            have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4)))
              (p := fun j => s j = 1)
            rw [Finset.card_univ, Fintype.card_fin] at this
            change posS.card + _ = 4 at this
            omega
          change (∑ j ∈ posS, s j) + _ = _
          rw [h1, h2', hCardC]
        rw [hSum, h2]; decide
      have hLe4 : posS.card ≤ 4 := by
        have := Finset.card_le_univ posS; rwa [Fintype.card_fin] at this
      by_cases hLe1 : posS.card ≤ 1
      · have htEq : tPos = Finset.univ.filter (fun j : Fin 4 => ¬ s j = 1) := by
          ext j; simp only [tPos, t, hLe1, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
          have hne0 := hsAllNe j
          rcases hz3' (s j) with hz | hz | hz
          · exact absurd hz hne0
          · rw [hz]; decide
          · rw [hz]; decide
        have hCardC : tPos.card + posS.card = 4 := by
          rw [htEq]
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4)))
            (p := fun j => s j = 1)
          rw [Finset.card_univ, Fintype.card_fin] at this
          change posS.card + _ = 4 at this
          omega
        omega
      · have htEq : tPos = posS := by
          ext j; simp only [tPos, posS, t, hLe1, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [htEq]; omega
    rcases htPosCard with h4 | h3
    · -- Orbit 1: `t ≡ 1`, so `Q ⊆ fourSiteType1`, and `4 ≤ Q.card` forces `Q = fourSiteType1`!
      have ht1 : ∀ j : Fin 4, t j = 1 := fun j => by
        have hU : tPos = Finset.univ := Finset.eq_univ_of_card tPos (by rw [h4, Fintype.card_fin])
        have hj : j ∈ tPos := hU.symm ▸ Finset.mem_univ j
        exact (Finset.mem_filter.mp hj).2
      have hQsub1 : Q ⊆ fourSiteType1 := by
        intro A hA
        have hK := htKill A hA
        rw [Finset.sum_congr rfl (fun j _ => ht1 j), Finset.sum_const, nsmul_eq_mul, mul_one] at hK
        have hPos : 0 < A.card := Finset.card_pos.mpr (hQProp A hA).1
        have hLt4 : A.card < 4 := by
          have hle := Finset.card_le_univ A; rw [Fintype.card_fin] at hle
          have hne : A.card ≠ 4 := fun h => (hQProp A hA).2 (Finset.eq_univ_of_card A (by rw [h, Fintype.card_fin]))
          omega
        have hCard3 : A.card = 3 := by
          interval_cases A.card
          · exact absurd hK (by decide)
          · exact absurd hK (by decide)
          · rfl
        have hExMiss : ∃ x : Fin 4, x ∉ A := by
          by_contra hall; push Not at hall
          exact (hQProp A hA).2 (Finset.eq_univ_iff_forall.mpr hall)
        rcases hExMiss with ⟨x, hx⟩
        have hAEq : A = Finset.univ.erase x :=
          Finset.eq_of_subset_of_card_le
            (fun y hy => Finset.mem_erase.mpr ⟨fun h => hx (h ▸ hy), Finset.mem_univ y⟩)
            (by rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin, hCard3])
        rw [hAEq]; fin_cases x <;> decide
      have hQeq1 : Q = fourSiteType1 :=
        Finset.eq_of_subset_of_card_le hQsub1 (by show fourSiteType1.card ≤ Q.card; exact hQcardGe4)
      refine ⟨Equiv.refl (Fin 4), Or.inl ?_⟩
      rw [show P.filter Finset.Nonempty = Q from rfl, hQeq1]
      ext A; simp
    · -- Orbit 2: unique `g` with `t g = 2` and `∀ j ≠ g, t j = 1`!
      have hExG : ∃ g : Fin 4, t g = 2 ∧ ∀ j : Fin 4, j ≠ g → t j = 1 := by
        have hCardC : (Finset.univ \ tPos).card = 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ tPos), Finset.card_univ, Fintype.card_fin, h3]
        rcases Finset.card_eq_one.mp hCardC with ⟨g, hg⟩
        have hgMem : g ∈ Finset.univ \ tPos := hg ▸ Finset.mem_singleton_self g
        have hgNot1 : t g ≠ 1 := fun h1 =>
          (Finset.mem_sdiff.mp hgMem).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ g, h1⟩)
        refine ⟨g, (htAllNe g).resolve_left hgNot1, fun j hj => ?_⟩
        by_contra hjNot1
        have hjMem : j ∈ Finset.univ \ tPos := Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ j, fun h => hjNot1 (Finset.mem_filter.mp h).2⟩
        rw [hg] at hjMem
        exact hj (Finset.mem_singleton.mp hjMem)
      rcases hExG with ⟨g, htg2, htOther1⟩
      let σ : Equiv.Perm (Fin 4) := Equiv.swap 3 g
      have hσ3 : σ 3 = g := Equiv.swap_apply_left 3 g
      have hQsub2 : Q ⊆ fourSiteType2.image (fun A => A.map σ.toEmbedding) := by
        intro A hA
        have hK := htKill A hA
        have hPos : 0 < A.card := Finset.card_pos.mpr (hQProp A hA).1
        have hLt4 : A.card < 4 := by
          have hle := Finset.card_le_univ A; rw [Fintype.card_fin] at hle
          have hne : A.card ≠ 4 := fun h => (hQProp A hA).2 (Finset.eq_univ_of_card A (by rw [h, Fintype.card_fin]))
          omega
        by_cases hgA : g ∈ A
        · -- `g ∈ A`: `((A.erase g).card : ZMod 3) + 2 = 0` and `(A.erase g).card ≤ 2` → `(A.erase g).card = 1`!
          rw [← Finset.add_sum_erase A t hgA, htg2,
              Finset.sum_congr rfl (fun j hj => htOther1 j (Finset.mem_erase.mp hj).1),
              Finset.sum_const, nsmul_eq_mul, mul_one] at hK
          have hEcLe : (A.erase g).card ≤ 2 := by
            have := Finset.card_erase_of_mem hgA; omega
          have hEc1 : (A.erase g).card = 1 := by
            interval_cases (A.erase g).card
            · exact absurd hK (by decide)
            · rfl
            · exact absurd hK (by decide)
          rcases Finset.card_eq_one.mp hEc1 with ⟨x, hx⟩
          have hxMem : x ∈ A.erase g := hx ▸ Finset.mem_singleton_self x
          have hxg : x ≠ g := (Finset.mem_erase.mp hxMem).1
          have hAEq : A = {x, g} := by
            rw [← Finset.insert_erase hgA, hx, Finset.pair_comm]
          let y : Fin 4 := σ.symm x
          have hyNe3 : y ≠ 3 := fun h => hxg (by
            have := congrArg σ h; simpa [y, hσ3] using this)
          have hPairMem : ({y, 3} : Finset (Fin 4)) ∈ fourSiteType2 := by
            generalize hy : y = y' at hyNe3 ⊢
            fin_cases y'
            · decide
            · decide
            · decide
            · exact absurd rfl hyNe3
          refine Finset.mem_image.mpr ⟨{y, 3}, hPairMem, ?_⟩
          rw [hAEq]; ext z
          simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨w, rfl | rfl, rfl⟩
            · left; simp [y]
            · right; exact hσ3
          · rintro (rfl | rfl)
            · exact ⟨y, Or.inl rfl, by simp [y]⟩
            · exact ⟨3, Or.inr rfl, hσ3⟩
        · -- `g ∉ A`: `A ⊆ univ.erase g` and `(A.card : ZMod 3) = 0` → `A = univ.erase g = {0,1,2}.map σ`!
          rw [Finset.sum_congr rfl (fun j hj => htOther1 j (fun h => hgA (h ▸ hj))),
              Finset.sum_const, nsmul_eq_mul, mul_one] at hK
          have hCard3 : A.card = 3 := by
            interval_cases hc : A.card
            · exact absurd hK (by decide)
            · exact absurd hK (by decide)
            · rfl
          have hAEq : A = Finset.univ.erase g :=
            Finset.eq_of_subset_of_card_le
              (fun y hy => Finset.mem_erase.mpr ⟨fun h => hgA (h ▸ hy), Finset.mem_univ y⟩)
              (by rw [Finset.card_erase_of_mem (Finset.mem_univ g), Finset.card_univ, Fintype.card_fin, hCard3])
          refine Finset.mem_image.mpr ⟨{0, 1, 2}, by decide, ?_⟩
          rw [hAEq]; ext z
          simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨w, hw, rfl⟩ hEq
            have hw3 : w = 3 := σ.injective (hEq.trans hσ3.symm)
            rw [hw3] at hw; exact absurd hw (by decide)
          · intro hzg
            refine ⟨σ.symm z, ?_, σ.apply_symm_apply z⟩
            have hne3 : σ.symm z ≠ 3 := fun h => hzg (by
              have := congrArg σ h; simpa [hσ3] using this)
            generalize σ.symm z = w at hne3 ⊢
            fin_cases w <;> simp at hne3 ⊢
      have hCard2 : (fourSiteType2.image (fun A => A.map σ.toEmbedding)).card = 4 := by
        rw [Finset.card_image_of_injective]
        · decide
        · intro A₁ A₂ hEq; ext x
          have hx := Finset.ext_iff.mp hEq (σ x)
          simpa using hx
      have hQeq2 : Q = fourSiteType2.image (fun A => A.map σ.toEmbedding) :=
        Finset.eq_of_subset_of_card_le hQsub2 (by rw [hCard2]; exact hQcardGe4)
      exact ⟨σ, Or.inr hQeq2⟩
  · rintro ⟨σ, h1 | h2⟩
    · constructor
      · rw [singleLeg_entails_filter_nonempty_iff, h1, singleLeg_entails_perm_iff]
        exact fourSiteType1_gap.1
      · rw [singleLeg_entails_filter_nonempty_iff, h1, singleLeg_entails_perm_iff]
        exact fourSiteType1_gap.2
    · constructor
      · rw [singleLeg_entails_filter_nonempty_iff, h2, singleLeg_entails_perm_iff]
        exact fourSiteType2_gap.1
      · rw [singleLeg_entails_filter_nonempty_iff, h2, singleLeg_entails_perm_iff]
        exact fourSiteType2_gap.2

end Part1CharZeroEquivAndMinimality


/-! ==========================================================================
## Part 2 — Pointed Substitution & 7-Site Delayed Real-vs-Complex `d = 2` Field Separation
========================================================================== -/

section Part2PointedSubstitutionAndSevenSiteGate

/-! ### 2a. General Pointed Substitution (`pointJoinInc`, `pointJoinScopes`, `pointJoinPrem`) -/

/-- Site type of the pointed join of `E₁` (at `p₁`) and `E₂` (at `p₂`):
`Sum.inl ()` is the identified site, `Sum.inr (Sum.inl e)` are the unpointed sites of `E₁`,
and `Sum.inr (Sum.inr e)` are the unpointed sites of `E₂`. -/
abbrev PointJoinSite (E₁ E₂ : Type) (p₁ : E₁) (p₂ : E₂) : Type :=
  Unit ⊕ { e : E₁ // e ≠ p₁ } ⊕ { e : E₂ // e ≠ p₂ }

/-- Canonical injection of `E₁` into `PointJoinSite E₁ E₂ p₁ p₂` sending `p₁ ↦ Sum.inl ()`. -/
def pjInl {E₁ E₂ : Type} [DecidableEq E₁] (p₁ : E₁) (p₂ : E₂) (e : E₁) :
    PointJoinSite E₁ E₂ p₁ p₂ :=
  if h : e = p₁ then Sum.inl () else Sum.inr (Sum.inl ⟨e, h⟩)

/-- Canonical injection of `E₂` into `PointJoinSite E₁ E₂ p₁ p₂` sending `p₂ ↦ Sum.inl ()`. -/
def pjInr {E₁ E₂ : Type} [DecidableEq E₂] (p₁ : E₁) (p₂ : E₂) (e : E₂) :
    PointJoinSite E₁ E₂ p₁ p₂ :=
  if h : e = p₂ then Sum.inl () else Sum.inr (Sum.inr ⟨e, h⟩)

lemma pjInl_injective {E₁ E₂ : Type} [DecidableEq E₁] (p₁ : E₁) (p₂ : E₂) :
    Function.Injective (pjInl p₁ p₂) := by
  intro a b h
  unfold pjInl at h
  by_cases ha : a = p₁ <;> by_cases hb : b = p₁ <;> simp [ha, hb] at h
  · exact ha.trans hb.symm
  · exact h

lemma pjInr_injective {E₁ E₂ : Type} [DecidableEq E₂] (p₁ : E₁) (p₂ : E₂) :
    Function.Injective (pjInr p₁ p₂) := by
  intro a b h
  unfold pjInr at h
  by_cases ha : a = p₂ <;> by_cases hb : b = p₂ <;> simp [ha, hb] at h
  · exact ha.trans hb.symm
  · exact h

/-- Incidence map of the pointed join of `(E₁, L₁, inc₁)` at `p₁` and `(E₂, L₂, inc₂)` at `p₂`
on the disjoint leg union `L₁ ⊕ L₂`. -/
def pointJoinInc {E₁ E₂ L₁ L₂ : Type} [DecidableEq L₁] [DecidableEq L₂]
    (inc₁ : E₁ → Finset L₁) (inc₂ : E₂ → Finset L₂) (p₁ : E₁) (p₂ : E₂) :
    PointJoinSite E₁ E₂ p₁ p₂ → Finset (L₁ ⊕ L₂)
  | Sum.inl () => (inc₁ p₁).map Function.Embedding.inl ∪ (inc₂ p₂).map Function.Embedding.inr
  | Sum.inr (Sum.inl e) => (inc₁ e.1).map Function.Embedding.inl
  | Sum.inr (Sum.inr e) => (inc₂ e.1).map Function.Embedding.inr

/-- Lift a left scope `A : Finset E₁` to the pointed join: if `p₁ ∈ A`, absorb all of `E₂`. -/
def liftLeftScope {E₁ E₂ : Type} [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂]
    (p₁ : E₁) (p₂ : E₂) (A : Finset E₁) : Finset (PointJoinSite E₁ E₂ p₁ p₂) :=
  if p₁ ∈ A then A.image (pjInl p₁ p₂) ∪ Finset.univ.image (pjInr p₁ p₂)
  else A.image (pjInl p₁ p₂)

/-- Lift a right scope `B : Finset E₂` to the pointed join: if `p₂ ∈ B`, absorb all of `E₁`. -/
def liftRightScope {E₁ E₂ : Type} [Fintype E₁] [DecidableEq E₁] [DecidableEq E₂]
    (p₁ : E₁) (p₂ : E₂) (B : Finset E₂) : Finset (PointJoinSite E₁ E₂ p₁ p₂) :=
  if p₂ ∈ B then B.image (pjInr p₁ p₂) ∪ Finset.univ.image (pjInl p₁ p₂)
  else B.image (pjInr p₁ p₂)

/-- Combined lifted scope family for the pointed join. -/
def pointJoinScopes {E₁ E₂ : Type} [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂]
    (p₁ : E₁) (p₂ : E₂) (P₁ : Finset (Finset E₁)) (P₂ : Finset (Finset E₂)) :
    Finset (Finset (PointJoinSite E₁ E₂ p₁ p₂)) :=
  P₁.image (liftLeftScope p₁ p₂) ∪ P₂.image (liftRightScope p₁ p₂)

/-- Exact-boundary premise family for the pointed join. -/
def pointJoinPrem {E₁ E₂ L₁ L₂ : Type}
    [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂]
    [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]
    (inc₁ : E₁ → Finset L₁) (inc₂ : E₂ → Finset L₂) (p₁ : E₁) (p₂ : E₂)
    (P₁ : Finset (Finset E₁)) (P₂ : Finset (Finset E₂)) :
    Finset (Finset (PointJoinSite E₁ E₂ p₁ p₂) × Finset (L₁ ⊕ L₂)) :=
  exactPremSet (pointJoinInc inc₁ inc₂ p₁ p₂) (pointJoinScopes p₁ p₂ P₁ P₂)

private lemma mem_pointJoinInc_inl_iff {E₁ E₂ L₁ L₂ : Type} [DecidableEq L₁] [DecidableEq L₂]
    (inc₁ : E₁ → Finset L₁) (inc₂ : E₂ → Finset L₂) (p₁ : E₁) (p₂ : E₂)
    (s : PointJoinSite E₁ E₂ p₁ p₂) (l₁ : L₁) :
    Sum.inl l₁ ∈ pointJoinInc inc₁ inc₂ p₁ p₂ s ↔
      match s with
      | Sum.inl () => l₁ ∈ inc₁ p₁
      | Sum.inr (Sum.inl e) => l₁ ∈ inc₁ e.1
      | Sum.inr (Sum.inr _) => False := by
  cases s with
  | inl u => cases u; simp [pointJoinInc]
  | inr s' => cases s' <;> simp [pointJoinInc]

private lemma mem_pointJoinInc_inr_iff {E₁ E₂ L₁ L₂ : Type} [DecidableEq L₁] [DecidableEq L₂]
    (inc₁ : E₁ → Finset L₁) (inc₂ : E₂ → Finset L₂) (p₁ : E₁) (p₂ : E₂)
    (s : PointJoinSite E₁ E₂ p₁ p₂) (l₂ : L₂) :
    Sum.inr l₂ ∈ pointJoinInc inc₁ inc₂ p₁ p₂ s ↔
      match s with
      | Sum.inl () => l₂ ∈ inc₂ p₂
      | Sum.inr (Sum.inl _) => False
      | Sum.inr (Sum.inr e) => l₂ ∈ inc₂ e.1 := by
  cases s with
  | inl u => cases u; simp [pointJoinInc]
  | inr s' => cases s' <;> simp [pointJoinInc]

private lemma mem_liftLeftScope_iff {E₁ E₂ : Type} [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂]
    (p₁ : E₁) (p₂ : E₂) (A : Finset E₁) (s : PointJoinSite E₁ E₂ p₁ p₂) :
    s ∈ liftLeftScope p₁ p₂ A ↔
      match s with
      | Sum.inl () => p₁ ∈ A
      | Sum.inr (Sum.inl e) => e.1 ∈ A
      | Sum.inr (Sum.inr _) => p₁ ∈ A := by
  unfold liftLeftScope
  cases s with
  | inl u =>
    cases u
    by_cases hp : p₁ ∈ A <;> simp only [hp, ↓reduceIte, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and]
    · exact iff_true_intro (Or.inl ⟨p₁, hp, by simp [pjInl]⟩)
    · simp only [iff_false, not_exists, not_and]
      intro e he hEq; unfold pjInl at hEq
      by_cases h : e = p₁
      · exact hp (h ▸ he)
      · simp [h] at hEq
  | inr s' =>
    cases s' with
    | inl e =>
      by_cases hp : p₁ ∈ A <;> simp only [hp, ↓reduceIte, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and]
      · constructor
        · rintro (⟨a, ha, hEq⟩ | ⟨b, hEq⟩)
          · by_cases h : a = p₁
            · simp [pjInl, h] at hEq
            · simp [pjInl, h] at hEq
              exact hEq ▸ ha
          · by_cases h : b = p₂ <;> simp [pjInr, h] at hEq
        · intro heA; exact Or.inl ⟨e.1, heA, by simp [pjInl, e.2]⟩
      · constructor
        · rintro ⟨a, ha, hEq⟩
          by_cases h : a = p₁
          · simp [pjInl, h] at hEq
          · simp [pjInl, h] at hEq
            exact hEq ▸ ha
        · intro heA; exact ⟨e.1, heA, by simp [pjInl, e.2]⟩
    | inr e =>
      by_cases hp : p₁ ∈ A <;> simp only [hp, ↓reduceIte, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and]
      · exact iff_true_intro (Or.inr ⟨e.1, by simp [pjInr, e.2]⟩)
      · simp only [iff_false, not_exists, not_and]
        intro a _ hEq; by_cases h : a = p₁ <;> simp [pjInl, h] at hEq

private lemma mem_liftRightScope_iff {E₁ E₂ : Type} [Fintype E₁] [DecidableEq E₁] [DecidableEq E₂]
    (p₁ : E₁) (p₂ : E₂) (B : Finset E₂) (s : PointJoinSite E₁ E₂ p₁ p₂) :
    s ∈ liftRightScope p₁ p₂ B ↔
      match s with
      | Sum.inl () => p₂ ∈ B
      | Sum.inr (Sum.inl _) => p₂ ∈ B
      | Sum.inr (Sum.inr e) => e.1 ∈ B := by
  unfold liftRightScope
  cases s with
  | inl u =>
    cases u
    by_cases hp : p₂ ∈ B <;> simp only [hp, ↓reduceIte, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and]
    · exact iff_true_intro (Or.inl ⟨p₂, hp, by simp [pjInr]⟩)
    · simp only [iff_false, not_exists, not_and]
      intro e he hEq; unfold pjInr at hEq
      by_cases h : e = p₂
      · exact hp (h ▸ he)
      · simp [h] at hEq
  | inr s' =>
    cases s' with
    | inl e =>
      by_cases hp : p₂ ∈ B <;> simp only [hp, ↓reduceIte, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and]
      · exact iff_true_intro (Or.inr ⟨e.1, by simp [pjInl, e.2]⟩)
      · simp only [iff_false, not_exists, not_and]
        intro b _ hEq; by_cases h : b = p₂ <;> simp [pjInr, h] at hEq
    | inr e =>
      by_cases hp : p₂ ∈ B <;> simp only [hp, ↓reduceIte, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and]
      · constructor
        · rintro (⟨b, hb, hEq⟩ | ⟨a, hEq⟩)
          · by_cases h : b = p₂
            · simp [pjInr, h] at hEq
            · simp [pjInr, h] at hEq
              exact hEq ▸ hb
          · by_cases h : a = p₁ <;> simp [pjInl, h] at hEq
        · intro heB; exact Or.inl ⟨e.1, heB, by simp [pjInr, e.2]⟩
      · constructor
        · rintro ⟨b, hb, hEq⟩
          by_cases h : b = p₂
          · simp [pjInr, h] at hEq
          · simp [pjInr, h] at hEq
            exact hEq ▸ hb
        · intro heB; exact ⟨e.1, heB, by simp [pjInr, e.2]⟩

/-- Boundary of `liftLeftScope p₁ p₂ A` is literally `(boundaryLegs inc₁ A).map inl`. -/
lemma boundaryLegs_liftLeftScope {E₁ E₂ L₁ L₂ : Type}
    [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂]
    [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]
    (inc₁ : E₁ → Finset L₁) (inc₂ : E₂ → Finset L₂) (p₁ : E₁) (p₂ : E₂) (A : Finset E₁) :
    boundaryLegs (pointJoinInc inc₁ inc₂ p₁ p₂) (liftLeftScope p₁ p₂ A) =
      (boundaryLegs inc₁ A).map Function.Embedding.inl := by
  ext l
  cases l with
  | inl l₁ =>
    simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.inl_apply, Sum.inl.injEq, exists_eq_right]
    constructor
    · rintro ⟨⟨s₁, hs₁A, hl₁⟩, ⟨s₂, hs₂NotA, hl₂⟩⟩
      rw [mem_liftLeftScope_iff] at hs₁A hs₂NotA
      rw [mem_pointJoinInc_inl_iff] at hl₁ hl₂
      refine ⟨?_, ?_⟩
      · cases s₁ with
        | inl u => cases u; exact ⟨p₁, hs₁A, hl₁⟩
        | inr s' => cases s' with
          | inl e => exact ⟨e.1, hs₁A, hl₁⟩
          | inr _ => exact False.elim hl₁
      · cases s₂ with
        | inl u => cases u; exact ⟨p₁, hs₂NotA, hl₂⟩
        | inr s' => cases s' with
          | inl e => exact ⟨e.1, hs₂NotA, hl₂⟩
          | inr _ => exact False.elim hl₂
    · rintro ⟨⟨e₁, he₁A, hl₁⟩, ⟨e₂, he₂NotA, hl₂⟩⟩
      refine ⟨⟨pjInl p₁ p₂ e₁, ?_, ?_⟩, ⟨pjInl p₁ p₂ e₂, ?_, ?_⟩⟩
      · rw [mem_liftLeftScope_iff]
        by_cases h : e₁ = p₁
        · subst h; simp [pjInl, he₁A]
        · simp [pjInl, h, he₁A]
      · rw [mem_pointJoinInc_inl_iff]
        by_cases h : e₁ = p₁
        · subst h; simp [pjInl, hl₁]
        · simp [pjInl, h, hl₁]
      · rw [mem_liftLeftScope_iff]
        by_cases h : e₂ = p₁
        · subst h; simp [pjInl, he₂NotA]
        · simp [pjInl, h, he₂NotA]
      · rw [mem_pointJoinInc_inl_iff]
        by_cases h : e₂ = p₁
        · subst h; simp [pjInl, hl₂]
        · simp [pjInl, h, hl₂]
  | inr l₂ =>
    simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.inl_apply, reduceCtorEq, and_false, exists_false, iff_false]
    rintro ⟨⟨s₁, hs₁A, hl₁⟩, ⟨s₂, hs₂NotA, hl₂⟩⟩
    rw [mem_liftLeftScope_iff] at hs₁A hs₂NotA
    rw [mem_pointJoinInc_inr_iff] at hl₁ hl₂
    cases s₁ with
    | inl u =>
      cases u
      cases s₂ with
      | inl u₂ => cases u₂; exact hs₂NotA hs₁A
      | inr s' => cases s' with
        | inl _ => exact False.elim hl₂
        | inr _ => exact hs₂NotA hs₁A
    | inr s' =>
      cases s' with
      | inl _ => exact False.elim hl₁
      | inr _ =>
        cases s₂ with
        | inl u₂ => cases u₂; exact hs₂NotA hs₁A
        | inr s₂' => cases s₂' with
          | inl _ => exact False.elim hl₂
          | inr _ => exact hs₂NotA hs₁A

/-- Boundary of `liftRightScope p₁ p₂ B` is literally `(boundaryLegs inc₂ B).map inr`. -/
lemma boundaryLegs_liftRightScope {E₁ E₂ L₁ L₂ : Type}
    [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂]
    [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]
    (inc₁ : E₁ → Finset L₁) (inc₂ : E₂ → Finset L₂) (p₁ : E₁) (p₂ : E₂) (B : Finset E₂) :
    boundaryLegs (pointJoinInc inc₁ inc₂ p₁ p₂) (liftRightScope p₁ p₂ B) =
      (boundaryLegs inc₂ B).map Function.Embedding.inr := by
  ext l
  cases l with
  | inl l₁ =>
    simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.inr_apply, reduceCtorEq, and_false, exists_false, iff_false]
    rintro ⟨⟨s₁, hs₁B, hl₁⟩, ⟨s₂, hs₂NotB, hl₂⟩⟩
    rw [mem_liftRightScope_iff] at hs₁B hs₂NotB
    rw [mem_pointJoinInc_inl_iff] at hl₁ hl₂
    cases s₁ with
    | inl u =>
      cases u
      cases s₂ with
      | inl u₂ => cases u₂; exact hs₂NotB hs₁B
      | inr s' => cases s' with
        | inl _ => exact hs₂NotB hs₁B
        | inr _ => exact False.elim hl₂
    | inr s' =>
      cases s' with
      | inl _ =>
        cases s₂ with
        | inl u₂ => cases u₂; exact hs₂NotB hs₁B
        | inr s₂' => cases s₂' with
          | inl _ => exact hs₂NotB hs₁B
          | inr _ => exact False.elim hl₂
      | inr _ => exact False.elim hl₁
  | inr l₂ =>
    simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.inr_apply, Sum.inr.injEq, exists_eq_right]
    constructor
    · rintro ⟨⟨s₁, hs₁B, hl₁⟩, ⟨s₂, hs₂NotB, hl₂⟩⟩
      rw [mem_liftRightScope_iff] at hs₁B hs₂NotB
      rw [mem_pointJoinInc_inr_iff] at hl₁ hl₂
      refine ⟨?_, ?_⟩
      · cases s₁ with
        | inl u => cases u; exact ⟨p₂, hs₁B, hl₁⟩
        | inr s' => cases s' with
          | inl _ => exact False.elim hl₁
          | inr e => exact ⟨e.1, hs₁B, hl₁⟩
      · cases s₂ with
        | inl u => cases u; exact ⟨p₂, hs₂NotB, hl₂⟩
        | inr s' => cases s' with
          | inl _ => exact False.elim hl₂
          | inr e => exact ⟨e.1, hs₂NotB, hl₂⟩
    · rintro ⟨⟨e₁, he₁B, hl₁⟩, ⟨e₂, he₂NotB, hl₂⟩⟩
      refine ⟨⟨pjInr p₁ p₂ e₁, ?_, ?_⟩, ⟨pjInr p₁ p₂ e₂, ?_, ?_⟩⟩
      · rw [mem_liftRightScope_iff]
        by_cases h : e₁ = p₂
        · subst h; simp [pjInr, he₁B]
        · simp [pjInr, h, he₁B]
      · rw [mem_pointJoinInc_inr_iff]
        by_cases h : e₁ = p₂
        · subst h; simp [pjInr, hl₁]
        · simp [pjInr, h, hl₁]
      · rw [mem_liftRightScope_iff]
        by_cases h : e₂ = p₂
        · subst h; simp [pjInr, he₂NotB]
        · simp [pjInr, h, he₂NotB]
      · rw [mem_pointJoinInc_inr_iff]
        by_cases h : e₂ = p₂
        · subst h; simp [pjInr, hl₂]
        · simp [pjInr, h, hl₂]

/-- Effective left-network tensor obtained by contracting all of `E₂ \ {p₂}` against the shared site. -/
noncomputable def leftContractT {K : Type} [Field K] {E₁ E₂ L₁ L₂ : Type}
    [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂] [DecidableEq L₁] [DecidableEq L₂]
    {inc₁ : E₁ → Finset L₁} {inc₂ : E₂ → Finset L₂} {p₁ : E₁} {p₂ : E₂}
    {Dom : L₁ ⊕ L₂ → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ s : PointJoinSite E₁ E₂ p₁ p₂, HNTensorK K Dom (pointJoinInc inc₁ inc₂ p₁ p₂ s)) :
    ∀ e : E₁, HNTensorK K (fun l₁ => Dom (Sum.inl l₁)) (inc₁ e) :=
  fun e x =>
    if h : e = p₁ then
      ∑ w₂ : LegAssign (fun l₂ => Dom (Sum.inr l₂)) (Finset.univ.biUnion inc₂),
        T (Sum.inl ()) (fun l => match l with
          | ⟨Sum.inl l₁, hl⟩ =>
            x ⟨l₁, h ▸ (mem_pointJoinInc_inl_iff inc₁ inc₂ p₁ p₂ (Sum.inl ()) l₁).mp hl⟩
          | ⟨Sum.inr l₂, hl⟩ =>
            w₂ ⟨l₂, Finset.mem_biUnion.mpr ⟨p₂, Finset.mem_univ p₂,
              (mem_pointJoinInc_inr_iff inc₁ inc₂ p₁ p₂ (Sum.inl ()) l₂).mp hl⟩⟩) *
        ∏ e₂ : { e : E₂ // e ≠ p₂ },
          T (Sum.inr (Sum.inr e₂)) (fun l => match l with
            | ⟨Sum.inl l₁, hl⟩ =>
              False.elim ((mem_pointJoinInc_inl_iff inc₁ inc₂ p₁ p₂ (Sum.inr (Sum.inr e₂)) l₁).mp hl)
            | ⟨Sum.inr l₂, hl⟩ =>
              w₂ ⟨l₂, Finset.mem_biUnion.mpr ⟨e₂.1, Finset.mem_univ e₂.1,
                (mem_pointJoinInc_inr_iff inc₁ inc₂ p₁ p₂ (Sum.inr (Sum.inr e₂)) l₂).mp hl⟩⟩)
    else
      T (Sum.inr (Sum.inl ⟨e, h⟩)) (fun l => match l with
        | ⟨Sum.inl l₁, hl⟩ =>
          x ⟨l₁, (mem_pointJoinInc_inl_iff inc₁ inc₂ p₁ p₂ (Sum.inr (Sum.inl ⟨e, h⟩)) l₁).mp hl⟩
        | ⟨Sum.inr l₂, hl⟩ =>
          False.elim ((mem_pointJoinInc_inr_iff inc₁ inc₂ p₁ p₂ (Sum.inr (Sum.inl ⟨e, h⟩)) l₂).mp hl))

/-- Effective right-network tensor obtained by contracting all of `E₁ \ {p₁}` against the shared site. -/
noncomputable def rightContractT {K : Type} [Field K] {E₁ E₂ L₁ L₂ : Type}
    [Fintype E₁] [DecidableEq E₁] [DecidableEq E₂] [DecidableEq L₁] [DecidableEq L₂]
    {inc₁ : E₁ → Finset L₁} {inc₂ : E₂ → Finset L₂} {p₁ : E₁} {p₂ : E₂}
    {Dom : L₁ ⊕ L₂ → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ s : PointJoinSite E₁ E₂ p₁ p₂, HNTensorK K Dom (pointJoinInc inc₁ inc₂ p₁ p₂ s)) :
    ∀ e : E₂, HNTensorK K (fun l₂ => Dom (Sum.inr l₂)) (inc₂ e) :=
  fun e x =>
    if h : e = p₂ then
      ∑ w₁ : LegAssign (fun l₁ => Dom (Sum.inl l₁)) (Finset.univ.biUnion inc₁),
        T (Sum.inl ()) (fun l => match l with
          | ⟨Sum.inl l₁, hl⟩ =>
            w₁ ⟨l₁, Finset.mem_biUnion.mpr ⟨p₁, Finset.mem_univ p₁,
              (mem_pointJoinInc_inl_iff inc₁ inc₂ p₁ p₂ (Sum.inl ()) l₁).mp hl⟩⟩
          | ⟨Sum.inr l₂, hl⟩ =>
            x ⟨l₂, h ▸ (mem_pointJoinInc_inr_iff inc₁ inc₂ p₁ p₂ (Sum.inl ()) l₂).mp hl⟩) *
        ∏ e₁ : { e : E₁ // e ≠ p₁ },
          T (Sum.inr (Sum.inl e₁)) (fun l => match l with
            | ⟨Sum.inl l₁, hl⟩ =>
              w₁ ⟨l₁, Finset.mem_biUnion.mpr ⟨e₁.1, Finset.mem_univ e₁.1,
                (mem_pointJoinInc_inl_iff inc₁ inc₂ p₁ p₂ (Sum.inr (Sum.inl e₁)) l₁).mp hl⟩⟩
            | ⟨Sum.inr l₂, hl⟩ =>
              False.elim ((mem_pointJoinInc_inr_iff inc₁ inc₂ p₁ p₂ (Sum.inr (Sum.inl e₁)) l₂).mp hl))
    else
      T (Sum.inr (Sum.inr ⟨e, h⟩)) (fun l => match l with
        | ⟨Sum.inl l₁, hl⟩ =>
          False.elim ((mem_pointJoinInc_inl_iff inc₁ inc₂ p₁ p₂ (Sum.inr (Sum.inr ⟨e, h⟩)) l₁).mp hl)
        | ⟨Sum.inr l₂, hl⟩ =>
          x ⟨l₂, (mem_pointJoinInc_inr_iff inc₁ inc₂ p₁ p₂ (Sum.inr (Sum.inr ⟨e, h⟩)) l₂).mp hl⟩)

/-- **Left partial-contraction identity (`pointJoin_leftContract_eval`):**
Evaluating `leftContractT T` on any exact-boundary scope `A : Finset E₁` agrees entrywise with
evaluating `T` on the lifted scope `liftLeftScope p₁ p₂ A`! -/
theorem pointJoin_leftContract_eval {K : Type} [Field K] {E₁ E₂ L₁ L₂ : Type}
    [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂]
    [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]
    (inc₁ : E₁ → Finset L₁) (inc₂ : E₂ → Finset L₂) (p₁ : E₁) (p₂ : E₂)
    {Dom : L₁ ⊕ L₂ → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ s : PointJoinSite E₁ E₂ p₁ p₂, HNTensorK K Dom (pointJoinInc inc₁ inc₂ p₁ p₂ s))
    (A : Finset E₁)
    (x : LegAssign Dom (boundaryLegs (pointJoinInc inc₁ inc₂ p₁ p₂) (liftLeftScope p₁ p₂ A))) :
    evalSubTNK (pointJoinInc inc₁ inc₂ p₁ p₂) T (liftLeftScope p₁ p₂ A)
        (boundaryLegs (pointJoinInc inc₁ inc₂ p₁ p₂) (liftLeftScope p₁ p₂ A)) x =
      evalSubTNK inc₁ (leftContractT T) A (boundaryLegs inc₁ A)
        (fun l => x ⟨Sum.inl l.1, by
          rw [boundaryLegs_liftLeftScope]; exact Finset.mem_map_of_mem Function.Embedding.inl l.2⟩) := by
  let O₁ := boundaryLegs inc₁ A
  let O := boundaryLegs (pointJoinInc inc₁ inc₂ p₁ p₂) (liftLeftScope p₁ p₂ A)
  have hOeq : O = O₁.map Function.Embedding.inl := boundaryLegs_liftLeftScope inc₁ inc₂ p₁ p₂ A
  let x₁ : LegAssign (fun l₁ => Dom (Sum.inl l₁)) O₁ :=
    fun l => x ⟨Sum.inl l.1, by rw [boundaryLegs_liftLeftScope]; exact Finset.mem_map_of_mem Function.Embedding.inl l.2⟩
  by_cases hp : p₁ ∈ A
  · -- Case 1: `p₁ ∈ A`. Internal legs split as `(A.biUnion inc₁ \ O₁) ⊕ (univ.biUnion inc₂)`.
    have hBi : (liftLeftScope p₁ p₂ A).biUnion (pointJoinInc inc₁ inc₂ p₁ p₂) \ O =
        (A.biUnion inc₁ \ O₁).map Function.Embedding.inl ∪
        (Finset.univ.biUnion inc₂).map Function.Embedding.inr := by
      ext l
      cases l with
      | inl l₁ =>
        simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_union, Finset.mem_map,
          Function.Embedding.inl_apply, Function.Embedding.inr_apply, Sum.inl.injEq,
          reduceCtorEq, exists_eq_right, and_false, exists_false, or_false, hOeq]
        constructor
        · rintro ⟨⟨s, hsA, hl⟩, hlNotO⟩
          rw [mem_liftLeftScope_iff] at hsA
          rw [mem_pointJoinInc_inl_iff] at hl
          refine ⟨?_, hlNotO⟩
          cases s with
          | inl u => cases u; exact ⟨p₁, hp, hl⟩
          | inr s' => cases s' with
            | inl e => exact ⟨e.1, hsA, hl⟩
            | inr _ => exact False.elim hl
        · rintro ⟨⟨e, heA, hl⟩, hlNotO⟩
          refine ⟨⟨pjInl p₁ p₂ e, ?_, ?_⟩, hlNotO⟩
          · rw [mem_liftLeftScope_iff]
            by_cases h : e = p₁
            · subst h; simp [pjInl, heA]
            · simp [pjInl, h, heA]
          · rw [mem_pointJoinInc_inl_iff]
            by_cases h : e = p₁
            · subst h; simp [pjInl, hl]
            · simp [pjInl, h, hl]
      | inr l₂ =>
        simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_union, Finset.mem_map,
          Function.Embedding.inl_apply, Function.Embedding.inr_apply, Sum.inr.injEq,
          reduceCtorEq, exists_eq_right, and_false, exists_false, false_or, hOeq, not_false_eq_true,
          and_true, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨s, _, hl⟩
          rw [mem_pointJoinInc_inr_iff] at hl
          cases s with
          | inl u => cases u; exact ⟨p₂, hl⟩
          | inr s' => cases s' with
            | inl _ => exact False.elim hl
            | inr e => exact ⟨e.1, hl⟩
        · rintro ⟨e₂, hl⟩
          refine ⟨pjInr p₁ p₂ e₂, ?_, ?_⟩
          · rw [mem_liftLeftScope_iff]; unfold pjInr; split_ifs <;> simp [hp]
          · rw [mem_pointJoinInc_inr_iff]
            by_cases h : e₂ = p₂
            · subst h; simp [pjInr, hl]
            · simp [pjInr, h, hl]
    let W := (liftLeftScope p₁ p₂ A).biUnion (pointJoinInc inc₁ inc₂ p₁ p₂) \ O
    let W₁ := A.biUnion inc₁ \ O₁
    let W₂ := Finset.univ.biUnion inc₂
    let eW : (LegAssign (fun l₁ => Dom (Sum.inl l₁)) W₁ ×
              LegAssign (fun l₂ => Dom (Sum.inr l₂)) W₂) ≃ LegAssign Dom W :=
      { toFun := fun ⟨w₁, w₂⟩ l => match l with
          | ⟨Sum.inl l₁, hl⟩ => w₁ ⟨l₁, by
              have hm : Sum.inl l₁ ∈ W₁.map Function.Embedding.inl ∪ W₂.map Function.Embedding.inr :=
                hBi ▸ hl
              simpa using hm⟩
          | ⟨Sum.inr l₂, hl⟩ => w₂ ⟨l₂, by
              have hm : Sum.inr l₂ ∈ W₁.map Function.Embedding.inl ∪ W₂.map Function.Embedding.inr :=
                hBi ▸ hl
              simpa using hm⟩
        invFun := fun w =>
          (fun l₁ => w ⟨Sum.inl l₁.1, by dsimp only [W]; rw [hBi]; exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨l₁.1, l₁.2, rfl⟩)⟩,
           fun l₂ => w ⟨Sum.inr l₂.1, by dsimp only [W]; rw [hBi]; exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨l₂.1, l₂.2, rfl⟩)⟩)
        left_inv := fun ⟨_, _⟩ => Prod.ext rfl rfl
        right_inv := fun w => funext fun ⟨l, _⟩ => by cases l <;> rfl }
    let eSite : (↥(A.erase p₁) ⊕ Unit ⊕ { e : E₂ // e ≠ p₂ }) ≃ ↥(liftLeftScope p₁ p₂ A) :=
      { toFun := fun s => match s with
          | Sum.inl e => ⟨Sum.inr (Sum.inl ⟨e.1, (Finset.mem_erase.mp e.2).1⟩),
              (mem_liftLeftScope_iff p₁ p₂ A _).mpr (Finset.mem_erase.mp e.2).2⟩
          | Sum.inr (Sum.inl ()) => ⟨Sum.inl (), (mem_liftLeftScope_iff p₁ p₂ A _).mpr hp⟩
          | Sum.inr (Sum.inr e₂) => ⟨Sum.inr (Sum.inr e₂), (mem_liftLeftScope_iff p₁ p₂ A _).mpr hp⟩
        invFun := fun s => match s with
          | ⟨Sum.inl (), _⟩ => Sum.inr (Sum.inl ())
          | ⟨Sum.inr (Sum.inl e), hs⟩ => Sum.inl ⟨e.1, Finset.mem_erase.mpr
              ⟨e.2, (mem_liftLeftScope_iff p₁ p₂ A _).mp hs⟩⟩
          | ⟨Sum.inr (Sum.inr e₂), _⟩ => Sum.inr (Sum.inr e₂)
        left_inv := fun s => by rcases s with e | (⟨⟩ | e₂) <;> rfl
        right_inv := fun ⟨s, _⟩ => by rcases s with ⟨⟩ | (e | e₂) <;> rfl }
    let eA : (↥(A.erase p₁) ⊕ Unit) ≃ ↥A :=
      { toFun := fun s => match s with
          | Sum.inl e => ⟨e.1, (Finset.mem_erase.mp e.2).2⟩
          | Sum.inr () => ⟨p₁, hp⟩
        invFun := fun e =>
          if h : e.1 = p₁ then Sum.inr ()
          else Sum.inl ⟨e.1, Finset.mem_erase.mpr ⟨h, e.2⟩⟩
        left_inv := fun s => by
          rcases s with e | ⟨⟩
          · have hne : e.1 ≠ p₁ := (Finset.mem_erase.mp e.2).1; simp [hne]
          · simp
        right_inv := fun e => by
          by_cases h : e.1 = p₁
          · simp [h]; exact Subtype.ext h.symm
          · simp [h] }
    unfold evalSubTNK
    change (∑ w : LegAssign Dom W, _) = ∑ w₁ : LegAssign (fun l₁ => Dom (Sum.inl l₁)) W₁, _
    rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro w₁ _
    rw [← Equiv.prod_comp eA, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit)]
    have hSumRhs :
        (∏ e : ↥(A.erase p₁), leftContractT T (eA (Sum.inl e)).1 (fun l =>
          if h : l.1 ∈ O₁ then x₁ ⟨l.1, h⟩
          else w₁ ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨(eA (Sum.inl e)).1, (eA (Sum.inl e)).2, l.2⟩, h⟩⟩)) *
        leftContractT T (eA (Sum.inr ())).1 (fun l =>
          if h : l.1 ∈ O₁ then x₁ ⟨l.1, h⟩
          else w₁ ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨(eA (Sum.inr ())).1, (eA (Sum.inr ())).2, l.2⟩, h⟩⟩) =
        ∑ w₂ : LegAssign (fun l₂ => Dom (Sum.inr l₂)) W₂,
          (∏ e : ↥(A.erase p₁),
            T (Sum.inr (Sum.inl ⟨e.1, (Finset.mem_erase.mp e.2).1⟩)) (fun l =>
              if h : l.1 ∈ O then x ⟨l.1, h⟩
              else eW (w₁, w₂) ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
                ⟨Sum.inr (Sum.inl ⟨e.1, (Finset.mem_erase.mp e.2).1⟩),
                  (mem_liftLeftScope_iff p₁ p₂ A _).mpr (Finset.mem_erase.mp e.2).2, l.2⟩, h⟩⟩)) *
          (T (Sum.inl ()) (fun l =>
              if h : l.1 ∈ O then x ⟨l.1, h⟩
              else eW (w₁, w₂) ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
                ⟨Sum.inl (), (mem_liftLeftScope_iff p₁ p₂ A _).mpr hp, l.2⟩, h⟩⟩) *
           ∏ e₂ : { e : E₂ // e ≠ p₂ },
            T (Sum.inr (Sum.inr e₂)) (fun l =>
              if h : l.1 ∈ O then x ⟨l.1, h⟩
              else eW (w₁, w₂) ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
                ⟨Sum.inr (Sum.inr e₂), (mem_liftLeftScope_iff p₁ p₂ A _).mpr hp, l.2⟩, h⟩⟩)) := by
      dsimp only [eA, Equiv.coe_fn_mk, leftContractT]
      simp only [↓reduceDIte]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro w₂ _
      congr 1
      · apply Finset.prod_congr rfl; intro e _
        have hne : e.1 ≠ p₁ := (Finset.mem_erase.mp e.2).1
        simp only [hne, ↓reduceDIte]
        apply congrArg (T (Sum.inr (Sum.inl ⟨e.1, hne⟩))); funext ⟨l, hl⟩
        cases l with
        | inl l₁ =>
          by_cases h1 : l₁ ∈ O₁
          · have hO1 : Sum.inl l₁ ∈ O := hOeq.symm ▸ Finset.mem_map.mpr ⟨l₁, h1, rfl⟩
            simp only [h1, hO1, ↓reduceDIte, x₁]
          · have hO1 : Sum.inl l₁ ∉ O := fun h => h1 (by simpa [hOeq] using h)
            simp only [h1, hO1, ↓reduceDIte, eW, Equiv.coe_fn_mk]
        | inr l₂ => exact False.elim ((mem_pointJoinInc_inr_iff inc₁ inc₂ p₁ p₂ _ l₂).mp hl)
      · congr 1
        · apply congrArg (T (Sum.inl ())); funext ⟨l, hl⟩
          cases l with
          | inl l₁ =>
            by_cases h1 : l₁ ∈ O₁
            · have hO1 : Sum.inl l₁ ∈ O := hOeq.symm ▸ Finset.mem_map.mpr ⟨l₁, h1, rfl⟩
              simp only [h1, hO1, ↓reduceDIte, x₁]
            · have hO1 : Sum.inl l₁ ∉ O := fun h => h1 (by simpa [hOeq] using h)
              simp only [h1, hO1, ↓reduceDIte, eW, Equiv.coe_fn_mk]
          | inr l₂ =>
            have hO2 : Sum.inr l₂ ∉ O := by simp [hOeq]
            simp only [hO2, ↓reduceDIte, eW, Equiv.coe_fn_mk]
        · apply Finset.prod_congr rfl; intro e₂ _
          apply congrArg (T (Sum.inr (Sum.inr e₂))); funext ⟨l, hl⟩
          cases l with
          | inl l₁ => exact False.elim ((mem_pointJoinInc_inl_iff inc₁ inc₂ p₁ p₂ _ l₁).mp hl)
          | inr l₂ =>
            have hO2 : Sum.inr l₂ ∉ O := by simp [hOeq]
            simp only [hO2, ↓reduceDIte, eW, Equiv.coe_fn_mk]
    rw [hSumRhs]
    apply Finset.sum_congr rfl; intro w₂ _
    rw [← Equiv.prod_comp eSite, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit)]
    rfl
  · -- Case 2: `p₁ ∉ A`. Internal legs are simply `(A.biUnion inc₁ \ O₁).map inl`.
    have hBi : (liftLeftScope p₁ p₂ A).biUnion (pointJoinInc inc₁ inc₂ p₁ p₂) \ O =
        (A.biUnion inc₁ \ O₁).map Function.Embedding.inl := by
      ext l
      cases l with
      | inl l₁ =>
        simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_map,
          Function.Embedding.inl_apply, Sum.inl.injEq, exists_eq_right, hOeq]
        constructor
        · rintro ⟨⟨s, hsA, hl⟩, hlNotO⟩
          rw [mem_liftLeftScope_iff] at hsA
          rw [mem_pointJoinInc_inl_iff] at hl
          refine ⟨?_, hlNotO⟩
          cases s with
          | inl u => cases u; exact absurd hsA hp
          | inr s' => cases s' with
            | inl e => exact ⟨e.1, hsA, hl⟩
            | inr _ => exact False.elim hl
        · rintro ⟨⟨e, heA, hl⟩, hlNotO⟩
          have hne : e ≠ p₁ := fun h => hp (h ▸ heA)
          refine ⟨⟨Sum.inr (Sum.inl ⟨e, hne⟩), ?_, ?_⟩, hlNotO⟩
          · rw [mem_liftLeftScope_iff]; exact heA
          · rw [mem_pointJoinInc_inl_iff]; exact hl
      | inr l₂ =>
        simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_map,
          Function.Embedding.inl_apply, reduceCtorEq, and_false, exists_false, iff_false]
        rintro ⟨⟨s, hsA, hl⟩, _⟩
        rw [mem_liftLeftScope_iff] at hsA
        rw [mem_pointJoinInc_inr_iff] at hl
        cases s with
        | inl u => cases u; exact hp hsA
        | inr s' => cases s' with
          | inl _ => exact False.elim hl
          | inr _ => exact hp hsA
    let W := (liftLeftScope p₁ p₂ A).biUnion (pointJoinInc inc₁ inc₂ p₁ p₂) \ O
    let W₁ := A.biUnion inc₁ \ O₁
    let eW : LegAssign (fun l₁ => Dom (Sum.inl l₁)) W₁ ≃ LegAssign Dom W :=
      { toFun := fun w₁ l => match l with
          | ⟨Sum.inl l₁, hl⟩ => w₁ ⟨l₁, by dsimp only [W, W₁] at hl ⊢; rw [hBi] at hl; simpa using hl⟩
          | ⟨Sum.inr l₂, hl⟩ => False.elim (by dsimp only [W] at hl; rw [hBi] at hl; simp at hl)
        invFun := fun w l₁ => w ⟨Sum.inl l₁.1, by dsimp only [W]; rw [hBi]; exact Finset.mem_map.mpr ⟨l₁.1, l₁.2, rfl⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun w => funext fun ⟨l, hl⟩ => by
          cases l with
          | inl l₁ => rfl
          | inr l₂ => exact False.elim (by dsimp only [W] at hl; rw [hBi] at hl; simp at hl) }
    let eSite : ↥A ≃ ↥(liftLeftScope p₁ p₂ A) :=
      { toFun := fun e => ⟨Sum.inr (Sum.inl ⟨e.1, fun h => hp (h ▸ e.2)⟩),
          (mem_liftLeftScope_iff p₁ p₂ A _).mpr e.2⟩
        invFun := fun s => match s with
          | ⟨Sum.inl (), hs⟩ => False.elim (hp ((mem_liftLeftScope_iff p₁ p₂ A _).mp hs))
          | ⟨Sum.inr (Sum.inl e), hs⟩ => ⟨e.1, (mem_liftLeftScope_iff p₁ p₂ A _).mp hs⟩
          | ⟨Sum.inr (Sum.inr _), hs⟩ => False.elim (hp ((mem_liftLeftScope_iff p₁ p₂ A _).mp hs))
        left_inv := fun _ => rfl
        right_inv := fun ⟨s, hs⟩ => by
          cases s with
          | inl u => cases u; exact False.elim (hp ((mem_liftLeftScope_iff p₁ p₂ A _).mp hs))
          | inr s' => cases s' with
            | inl _ => rfl
            | inr _ => exact False.elim (hp ((mem_liftLeftScope_iff p₁ p₂ A _).mp hs)) }
    unfold evalSubTNK
    change (∑ w : LegAssign Dom W, _) = ∑ w₁ : LegAssign (fun l₁ => Dom (Sum.inl l₁)) W₁, _
    rw [← Equiv.sum_comp eW]
    apply Finset.sum_congr rfl; intro w₁ _
    rw [← Equiv.prod_comp eSite]
    apply Finset.prod_congr rfl; intro e _
    have hne : e.1 ≠ p₁ := fun h => hp (h ▸ e.2)
    dsimp only [eSite, Equiv.coe_fn_mk, leftContractT]
    simp only [hne, ↓reduceDIte]
    apply congrArg (T (Sum.inr (Sum.inl ⟨e.1, hne⟩))); funext ⟨l, hl⟩
    cases l with
    | inl l₁ =>
      by_cases h1 : l₁ ∈ boundaryLegs inc₁ A
      · have hO1 : Sum.inl l₁ ∈ boundaryLegs (pointJoinInc inc₁ inc₂ p₁ p₂) (liftLeftScope p₁ p₂ A) := by
          rw [boundaryLegs_liftLeftScope]; exact Finset.mem_map.mpr ⟨l₁, h1, rfl⟩
        simp only [h1, hO1, ↓reduceDIte]
      · have hO1 : Sum.inl l₁ ∉ boundaryLegs (pointJoinInc inc₁ inc₂ p₁ p₂) (liftLeftScope p₁ p₂ A) := by
          rw [boundaryLegs_liftLeftScope]; simpa using h1
        simp only [h1, hO1, ↓reduceDIte, eW, Equiv.coe_fn_mk]
    | inr l₂ => exact False.elim ((mem_pointJoinInc_inr_iff inc₁ inc₂ p₁ p₂ _ l₂).mp hl)

/-- **Right partial-contraction identity (`pointJoin_rightContract_eval`):**
Evaluating `rightContractT T` on any exact-boundary scope `B : Finset E₂` agrees entrywise with
evaluating `T` on the lifted scope `liftRightScope p₁ p₂ B`! -/
theorem pointJoin_rightContract_eval {K : Type} [Field K] {E₁ E₂ L₁ L₂ : Type}
    [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂]
    [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]
    (inc₁ : E₁ → Finset L₁) (inc₂ : E₂ → Finset L₂) (p₁ : E₁) (p₂ : E₂)
    {Dom : L₁ ⊕ L₂ → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ s : PointJoinSite E₁ E₂ p₁ p₂, HNTensorK K Dom (pointJoinInc inc₁ inc₂ p₁ p₂ s))
    (B : Finset E₂)
    (x : LegAssign Dom (boundaryLegs (pointJoinInc inc₁ inc₂ p₁ p₂) (liftRightScope p₁ p₂ B))) :
    evalSubTNK (pointJoinInc inc₁ inc₂ p₁ p₂) T (liftRightScope p₁ p₂ B)
        (boundaryLegs (pointJoinInc inc₁ inc₂ p₁ p₂) (liftRightScope p₁ p₂ B)) x =
      evalSubTNK inc₂ (rightContractT T) B (boundaryLegs inc₂ B)
        (fun l => x ⟨Sum.inr l.1, by
          rw [boundaryLegs_liftRightScope]; exact Finset.mem_map_of_mem Function.Embedding.inr l.2⟩) := by
  let O₂ := boundaryLegs inc₂ B
  let O := boundaryLegs (pointJoinInc inc₁ inc₂ p₁ p₂) (liftRightScope p₁ p₂ B)
  have hOeq : O = O₂.map Function.Embedding.inr := boundaryLegs_liftRightScope inc₁ inc₂ p₁ p₂ B
  let x₂ : LegAssign (fun l₂ => Dom (Sum.inr l₂)) O₂ :=
    fun l => x ⟨Sum.inr l.1, by rw [boundaryLegs_liftRightScope]; exact Finset.mem_map_of_mem Function.Embedding.inr l.2⟩
  by_cases hp : p₂ ∈ B
  · have hBi : (liftRightScope p₁ p₂ B).biUnion (pointJoinInc inc₁ inc₂ p₁ p₂) \ O =
        (Finset.univ.biUnion inc₁).map Function.Embedding.inl ∪
        (B.biUnion inc₂ \ O₂).map Function.Embedding.inr := by
      ext l
      cases l with
      | inl l₁ =>
        simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_union, Finset.mem_map,
          Function.Embedding.inl_apply, Function.Embedding.inr_apply, Sum.inl.injEq,
          reduceCtorEq, exists_eq_right, and_false, exists_false, or_false, hOeq, not_false_eq_true,
          and_true, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨s, _, hl⟩
          rw [mem_pointJoinInc_inl_iff] at hl
          cases s with
          | inl u => cases u; exact ⟨p₁, hl⟩
          | inr s' => cases s' with
            | inl e => exact ⟨e.1, hl⟩
            | inr _ => exact False.elim hl
        · rintro ⟨e₁, hl⟩
          refine ⟨pjInl p₁ p₂ e₁, ?_, ?_⟩
          · rw [mem_liftRightScope_iff]; unfold pjInl; split_ifs <;> simp [hp]
          · rw [mem_pointJoinInc_inl_iff]
            by_cases h : e₁ = p₁
            · subst h; simp [pjInl, hl]
            · simp [pjInl, h, hl]
      | inr l₂ =>
        simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_union, Finset.mem_map,
          Function.Embedding.inl_apply, Function.Embedding.inr_apply, Sum.inr.injEq,
          reduceCtorEq, exists_eq_right, and_false, exists_false, false_or, hOeq]
        constructor
        · rintro ⟨⟨s, hsB, hl⟩, hlNotO⟩
          rw [mem_liftRightScope_iff] at hsB
          rw [mem_pointJoinInc_inr_iff] at hl
          refine ⟨?_, hlNotO⟩
          cases s with
          | inl u => cases u; exact ⟨p₂, hp, hl⟩
          | inr s' => cases s' with
            | inl _ => exact False.elim hl
            | inr e => exact ⟨e.1, hsB, hl⟩
        · rintro ⟨⟨e, heB, hl⟩, hlNotO⟩
          refine ⟨⟨pjInr p₁ p₂ e, ?_, ?_⟩, hlNotO⟩
          · rw [mem_liftRightScope_iff]
            by_cases h : e = p₂
            · subst h; simp [pjInr, heB]
            · simp [pjInr, h, heB]
          · rw [mem_pointJoinInc_inr_iff]
            by_cases h : e = p₂
            · subst h; simp [pjInr, hl]
            · simp [pjInr, h, hl]
    let W := (liftRightScope p₁ p₂ B).biUnion (pointJoinInc inc₁ inc₂ p₁ p₂) \ O
    let W₁ := Finset.univ.biUnion inc₁
    let W₂ := B.biUnion inc₂ \ O₂
    let eW : (LegAssign (fun l₂ => Dom (Sum.inr l₂)) W₂ ×
              LegAssign (fun l₁ => Dom (Sum.inl l₁)) W₁) ≃ LegAssign Dom W :=
      { toFun := fun ⟨w₂, w₁⟩ l => match l with
          | ⟨Sum.inl l₁, hl⟩ => w₁ ⟨l₁, by
              have hm : Sum.inl l₁ ∈ W₁.map Function.Embedding.inl ∪ W₂.map Function.Embedding.inr :=
                hBi ▸ hl
              simpa using hm⟩
          | ⟨Sum.inr l₂, hl⟩ => w₂ ⟨l₂, by
              have hm : Sum.inr l₂ ∈ W₁.map Function.Embedding.inl ∪ W₂.map Function.Embedding.inr :=
                hBi ▸ hl
              simpa using hm⟩
        invFun := fun w =>
          (fun l₂ => w ⟨Sum.inr l₂.1, by dsimp only [W]; rw [hBi]; exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨l₂.1, l₂.2, rfl⟩)⟩,
           fun l₁ => w ⟨Sum.inl l₁.1, by dsimp only [W]; rw [hBi]; exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨l₁.1, l₁.2, rfl⟩)⟩)
        left_inv := fun ⟨_, _⟩ => Prod.ext rfl rfl
        right_inv := fun w => funext fun ⟨l, _⟩ => by cases l <;> rfl }
    let eSite : (↥(B.erase p₂) ⊕ Unit ⊕ { e : E₁ // e ≠ p₁ }) ≃ ↥(liftRightScope p₁ p₂ B) :=
      { toFun := fun s => match s with
          | Sum.inl e => ⟨Sum.inr (Sum.inr ⟨e.1, (Finset.mem_erase.mp e.2).1⟩),
              (mem_liftRightScope_iff p₁ p₂ B _).mpr (Finset.mem_erase.mp e.2).2⟩
          | Sum.inr (Sum.inl ()) => ⟨Sum.inl (), (mem_liftRightScope_iff p₁ p₂ B _).mpr hp⟩
          | Sum.inr (Sum.inr e₁) => ⟨Sum.inr (Sum.inl e₁), (mem_liftRightScope_iff p₁ p₂ B _).mpr hp⟩
        invFun := fun s => match s with
          | ⟨Sum.inl (), _⟩ => Sum.inr (Sum.inl ())
          | ⟨Sum.inr (Sum.inl e₁), _⟩ => Sum.inr (Sum.inr e₁)
          | ⟨Sum.inr (Sum.inr e), hs⟩ => Sum.inl ⟨e.1, Finset.mem_erase.mpr
              ⟨e.2, (mem_liftRightScope_iff p₁ p₂ B _).mp hs⟩⟩
        left_inv := fun s => by rcases s with e | (⟨⟩ | e₁) <;> rfl
        right_inv := fun ⟨s, _⟩ => by rcases s with ⟨⟩ | (e₁ | e) <;> rfl }
    let eB : (↥(B.erase p₂) ⊕ Unit) ≃ ↥B :=
      { toFun := fun s => match s with
          | Sum.inl e => ⟨e.1, (Finset.mem_erase.mp e.2).2⟩
          | Sum.inr () => ⟨p₂, hp⟩
        invFun := fun e =>
          if h : e.1 = p₂ then Sum.inr ()
          else Sum.inl ⟨e.1, Finset.mem_erase.mpr ⟨h, e.2⟩⟩
        left_inv := fun s => by
          rcases s with e | ⟨⟩
          · have hne : e.1 ≠ p₂ := (Finset.mem_erase.mp e.2).1; simp [hne]
          · simp
        right_inv := fun e => by
          by_cases h : e.1 = p₂
          · simp [h]; exact Subtype.ext h.symm
          · simp [h] }
    unfold evalSubTNK
    change (∑ w : LegAssign Dom W, _) = ∑ w₂ : LegAssign (fun l₂ => Dom (Sum.inr l₂)) W₂, _
    rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro w₂ _
    rw [← Equiv.prod_comp eB, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit)]
    have hSumRhs :
        (∏ e : ↥(B.erase p₂), rightContractT T (eB (Sum.inl e)).1 (fun l =>
          if h : l.1 ∈ O₂ then x₂ ⟨l.1, h⟩
          else w₂ ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨(eB (Sum.inl e)).1, (eB (Sum.inl e)).2, l.2⟩, h⟩⟩)) *
        rightContractT T (eB (Sum.inr ())).1 (fun l =>
          if h : l.1 ∈ O₂ then x₂ ⟨l.1, h⟩
          else w₂ ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨(eB (Sum.inr ())).1, (eB (Sum.inr ())).2, l.2⟩, h⟩⟩) =
        ∑ w₁ : LegAssign (fun l₁ => Dom (Sum.inl l₁)) W₁,
          (∏ e : ↥(B.erase p₂),
            T (Sum.inr (Sum.inr ⟨e.1, (Finset.mem_erase.mp e.2).1⟩)) (fun l =>
              if h : l.1 ∈ O then x ⟨l.1, h⟩
              else eW (w₂, w₁) ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
                ⟨Sum.inr (Sum.inr ⟨e.1, (Finset.mem_erase.mp e.2).1⟩),
                  (mem_liftRightScope_iff p₁ p₂ B _).mpr (Finset.mem_erase.mp e.2).2, l.2⟩, h⟩⟩)) *
          (T (Sum.inl ()) (fun l =>
              if h : l.1 ∈ O then x ⟨l.1, h⟩
              else eW (w₂, w₁) ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
                ⟨Sum.inl (), (mem_liftRightScope_iff p₁ p₂ B _).mpr hp, l.2⟩, h⟩⟩) *
           ∏ e₁ : { e : E₁ // e ≠ p₁ },
            T (Sum.inr (Sum.inl e₁)) (fun l =>
              if h : l.1 ∈ O then x ⟨l.1, h⟩
              else eW (w₂, w₁) ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
                ⟨Sum.inr (Sum.inl e₁), (mem_liftRightScope_iff p₁ p₂ B _).mpr hp, l.2⟩, h⟩⟩)) := by
      dsimp only [eB, Equiv.coe_fn_mk, rightContractT]
      simp only [↓reduceDIte]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro w₁ _
      congr 1
      · apply Finset.prod_congr rfl; intro e _
        have hne : e.1 ≠ p₂ := (Finset.mem_erase.mp e.2).1
        simp only [hne, ↓reduceDIte]
        apply congrArg (T (Sum.inr (Sum.inr ⟨e.1, hne⟩))); funext ⟨l, hl⟩
        cases l with
        | inl l₁ => exact False.elim ((mem_pointJoinInc_inl_iff inc₁ inc₂ p₁ p₂ _ l₁).mp hl)
        | inr l₂ =>
          by_cases h2 : l₂ ∈ O₂
          · have hO2 : Sum.inr l₂ ∈ O := hOeq.symm ▸ Finset.mem_map.mpr ⟨l₂, h2, rfl⟩
            simp only [h2, hO2, ↓reduceDIte, x₂]
          · have hO2 : Sum.inr l₂ ∉ O := fun h => h2 (by simpa [hOeq] using h)
            simp only [h2, hO2, ↓reduceDIte, eW, Equiv.coe_fn_mk]
      · congr 1
        · apply congrArg (T (Sum.inl ())); funext ⟨l, hl⟩
          cases l with
          | inl l₁ =>
            have hO1 : Sum.inl l₁ ∉ O := by simp [hOeq]
            simp only [hO1, ↓reduceDIte, eW, Equiv.coe_fn_mk]
          | inr l₂ =>
            by_cases h2 : l₂ ∈ O₂
            · have hO2 : Sum.inr l₂ ∈ O := hOeq.symm ▸ Finset.mem_map.mpr ⟨l₂, h2, rfl⟩
              simp only [h2, hO2, ↓reduceDIte, x₂]
            · have hO2 : Sum.inr l₂ ∉ O := fun h => h2 (by simpa [hOeq] using h)
              simp only [h2, hO2, ↓reduceDIte, eW, Equiv.coe_fn_mk]
        · apply Finset.prod_congr rfl; intro e₁ _
          apply congrArg (T (Sum.inr (Sum.inl e₁))); funext ⟨l, hl⟩
          cases l with
          | inl l₁ =>
            have hO1 : Sum.inl l₁ ∉ O := by simp [hOeq]
            simp only [hO1, ↓reduceDIte, eW, Equiv.coe_fn_mk]
          | inr l₂ => exact False.elim ((mem_pointJoinInc_inr_iff inc₁ inc₂ p₁ p₂ _ l₂).mp hl)
    rw [hSumRhs]
    apply Finset.sum_congr rfl; intro w₁ _
    rw [← Equiv.prod_comp eSite, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit)]
    rfl
  · have hBi : (liftRightScope p₁ p₂ B).biUnion (pointJoinInc inc₁ inc₂ p₁ p₂) \ O =
        (B.biUnion inc₂ \ O₂).map Function.Embedding.inr := by
      ext l
      cases l with
      | inl l₁ =>
        simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_map,
          Function.Embedding.inr_apply, reduceCtorEq, and_false, exists_false, iff_false]
        rintro ⟨⟨s, hsB, hl⟩, _⟩
        rw [mem_liftRightScope_iff] at hsB
        rw [mem_pointJoinInc_inl_iff] at hl
        cases s with
        | inl u => cases u; exact hp hsB
        | inr s' => cases s' with
          | inl _ => exact hp hsB
          | inr _ => exact False.elim hl
      | inr l₂ =>
        simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_map,
          Function.Embedding.inr_apply, Sum.inr.injEq, exists_eq_right, hOeq]
        constructor
        · rintro ⟨⟨s, hsB, hl⟩, hlNotO⟩
          rw [mem_liftRightScope_iff] at hsB
          rw [mem_pointJoinInc_inr_iff] at hl
          refine ⟨?_, hlNotO⟩
          cases s with
          | inl u => cases u; exact absurd hsB hp
          | inr s' => cases s' with
            | inl _ => exact False.elim hl
            | inr e => exact ⟨e.1, hsB, hl⟩
        · rintro ⟨⟨e, heB, hl⟩, hlNotO⟩
          have hne : e ≠ p₂ := fun h => hp (h ▸ heB)
          refine ⟨⟨Sum.inr (Sum.inr ⟨e, hne⟩), ?_, ?_⟩, hlNotO⟩
          · rw [mem_liftRightScope_iff]; exact heB
          · rw [mem_pointJoinInc_inr_iff]; exact hl
    let W := (liftRightScope p₁ p₂ B).biUnion (pointJoinInc inc₁ inc₂ p₁ p₂) \ O
    let W₂ := B.biUnion inc₂ \ O₂
    let eW : LegAssign (fun l₂ => Dom (Sum.inr l₂)) W₂ ≃ LegAssign Dom W :=
      { toFun := fun w₂ l => match l with
          | ⟨Sum.inl l₁, hl⟩ => False.elim (by dsimp only [W] at hl; rw [hBi] at hl; simp at hl)
          | ⟨Sum.inr l₂, hl⟩ => w₂ ⟨l₂, by dsimp only [W, W₂] at hl ⊢; rw [hBi] at hl; simpa using hl⟩
        invFun := fun w l₂ => w ⟨Sum.inr l₂.1, by dsimp only [W]; rw [hBi]; exact Finset.mem_map.mpr ⟨l₂.1, l₂.2, rfl⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun w => funext fun ⟨l, hl⟩ => by
          cases l with
          | inl l₁ => exact False.elim (by dsimp only [W] at hl; rw [hBi] at hl; simp at hl)
          | inr l₂ => rfl }
    let eSite : ↥B ≃ ↥(liftRightScope p₁ p₂ B) :=
      { toFun := fun e => ⟨Sum.inr (Sum.inr ⟨e.1, fun h => hp (h ▸ e.2)⟩),
          (mem_liftRightScope_iff p₁ p₂ B _).mpr e.2⟩
        invFun := fun s => match s with
          | ⟨Sum.inl (), hs⟩ => False.elim (hp ((mem_liftRightScope_iff p₁ p₂ B _).mp hs))
          | ⟨Sum.inr (Sum.inl _), hs⟩ => False.elim (hp ((mem_liftRightScope_iff p₁ p₂ B _).mp hs))
          | ⟨Sum.inr (Sum.inr e), hs⟩ => ⟨e.1, (mem_liftRightScope_iff p₁ p₂ B _).mp hs⟩
        left_inv := fun _ => rfl
        right_inv := fun ⟨s, hs⟩ => by
          cases s with
          | inl u => cases u; exact False.elim (hp ((mem_liftRightScope_iff p₁ p₂ B _).mp hs))
          | inr s' => cases s' with
            | inl _ => exact False.elim (hp ((mem_liftRightScope_iff p₁ p₂ B _).mp hs))
            | inr _ => rfl }
    unfold evalSubTNK
    change (∑ w : LegAssign Dom W, _) = ∑ w₂ : LegAssign (fun l₂ => Dom (Sum.inr l₂)) W₂, _
    rw [← Equiv.sum_comp eW]
    apply Finset.sum_congr rfl; intro w₂ _
    rw [← Equiv.prod_comp eSite]
    apply Finset.prod_congr rfl; intro e _
    have hne : e.1 ≠ p₂ := fun h => hp (h ▸ e.2)
    dsimp only [eSite, Equiv.coe_fn_mk, rightContractT]
    simp only [hne, ↓reduceDIte]
    apply congrArg (T (Sum.inr (Sum.inr ⟨e.1, hne⟩))); funext ⟨l, hl⟩
    cases l with
    | inl l₁ => exact False.elim ((mem_pointJoinInc_inl_iff inc₁ inc₂ p₁ p₂ _ l₁).mp hl)
    | inr l₂ =>
      by_cases h2 : l₂ ∈ boundaryLegs inc₂ B
      · have hO2 : Sum.inr l₂ ∈ boundaryLegs (pointJoinInc inc₁ inc₂ p₁ p₂) (liftRightScope p₁ p₂ B) := by
          rw [boundaryLegs_liftRightScope]; exact Finset.mem_map.mpr ⟨l₂, h2, rfl⟩
        simp only [h2, hO2, ↓reduceDIte]
      · have hO2 : Sum.inr l₂ ∉ boundaryLegs (pointJoinInc inc₁ inc₂ p₁ p₂) (liftRightScope p₁ p₂ B) := by
          rw [boundaryLegs_liftRightScope]; simpa using h2
        simp only [h2, hO2, ↓reduceDIte, eW, Equiv.coe_fn_mk]

private lemma evalSubTNK_congr_empty {K E L : Type} [Field K] [Fintype E] [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : E, HNTensorK K Dom (inc e)) {A₁ A₂ : Finset E} {O₁ O₂ : Finset L}
    (hA : A₁ = A₂) (hO₁ : O₁ = ∅) (hO₂ : O₂ = ∅)
    (x₁ : LegAssign Dom O₁) (x₂ : LegAssign Dom O₂) :
    evalSubTNK inc T A₁ O₁ x₁ = evalSubTNK inc T A₂ O₂ x₂ := by
  subst hA; subst hO₁; subst hO₂
  congr 1; funext l; exact False.elim (Finset.notMem_empty l.1 l.2)

/-- Full contraction of `T` on the pointed join equals full contraction of `leftContractT T`. -/
lemma pointJoin_leftContract_full {K : Type} [Field K] {E₁ E₂ L₁ L₂ : Type}
    [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂]
    [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]
    (inc₁ : E₁ → Finset L₁) (inc₂ : E₂ → Finset L₂) (p₁ : E₁) (p₂ : E₂)
    {Dom : L₁ ⊕ L₂ → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ s : PointJoinSite E₁ E₂ p₁ p₂, HNTensorK K Dom (pointJoinInc inc₁ inc₂ p₁ p₂ s)) :
    evalFullTNK (pointJoinInc inc₁ inc₂ p₁ p₂) T ∅ emptyLegAssign =
      evalFullTNK inc₁ (leftContractT T) ∅ emptyLegAssign := by
  have hUniv : liftLeftScope p₁ p₂ Finset.univ = Finset.univ := by
    ext s; simp only [Finset.mem_univ, iff_true, mem_liftLeftScope_iff]; rcases s with ⟨⟩ | (e | e) <;> simp
  have hBdry1 : boundaryLegs inc₁ Finset.univ = ∅ := by ext l; simp [boundaryLegs]
  have hBdryJ : boundaryLegs (pointJoinInc inc₁ inc₂ p₁ p₂) Finset.univ = ∅ := by
    ext l; simp [boundaryLegs]
  have hBdryJU : boundaryLegs (pointJoinInc inc₁ inc₂ p₁ p₂) (liftLeftScope p₁ p₂ Finset.univ) = ∅ := by
    rw [hUniv, hBdryJ]
  have hEv := pointJoin_leftContract_eval inc₁ inc₂ p₁ p₂ T Finset.univ
    (fun l => False.elim (Finset.notMem_empty l.1 (hBdryJU ▸ l.2)))
  unfold evalFullTNK
  exact (evalSubTNK_congr_empty (pointJoinInc inc₁ inc₂ p₁ p₂) T hUniv.symm rfl hBdryJU _ _).trans
    (hEv.trans (evalSubTNK_congr_empty inc₁ (leftContractT T) rfl hBdry1 rfl _ _))

/-- Full contraction of `T` on the pointed join equals full contraction of `rightContractT T`. -/
lemma pointJoin_rightContract_full {K : Type} [Field K] {E₁ E₂ L₁ L₂ : Type}
    [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂]
    [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]
    (inc₁ : E₁ → Finset L₁) (inc₂ : E₂ → Finset L₂) (p₁ : E₁) (p₂ : E₂)
    {Dom : L₁ ⊕ L₂ → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ s : PointJoinSite E₁ E₂ p₁ p₂, HNTensorK K Dom (pointJoinInc inc₁ inc₂ p₁ p₂ s)) :
    evalFullTNK (pointJoinInc inc₁ inc₂ p₁ p₂) T ∅ emptyLegAssign =
      evalFullTNK inc₂ (rightContractT T) ∅ emptyLegAssign := by
  have hUniv : liftRightScope p₁ p₂ Finset.univ = Finset.univ := by
    ext s; simp only [Finset.mem_univ, iff_true, mem_liftRightScope_iff]; rcases s with ⟨⟩ | (e | e) <;> simp
  have hBdry2 : boundaryLegs inc₂ Finset.univ = ∅ := by ext l; simp [boundaryLegs]
  have hBdryJ : boundaryLegs (pointJoinInc inc₁ inc₂ p₁ p₂) Finset.univ = ∅ := by
    ext l; simp [boundaryLegs]
  have hBdryJU : boundaryLegs (pointJoinInc inc₁ inc₂ p₁ p₂) (liftRightScope p₁ p₂ Finset.univ) = ∅ := by
    rw [hUniv, hBdryJ]
  have hEv := pointJoin_rightContract_eval inc₁ inc₂ p₁ p₂ T Finset.univ
    (fun l => False.elim (Finset.notMem_empty l.1 (hBdryJU ▸ l.2)))
  unfold evalFullTNK
  exact (evalSubTNK_congr_empty (pointJoinInc inc₁ inc₂ p₁ p₂) T hUniv.symm rfl hBdryJU _ _).trans
    (hEv.trans (evalSubTNK_congr_empty inc₂ (rightContractT T) rfl hBdry2 rfl _ _))

/-- **HEADLINE THEOREM 2A (`pointJoin_entails_of_left`):**
If the left component entails over `K` in all dimensions, then the pointed join entails over `K`! -/
theorem pointJoin_entails_of_left {K : Type} [Field K] {E₁ E₂ L₁ L₂ : Type}
    [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂]
    [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]
    (inc₁ : E₁ → Finset L₁) (inc₂ : E₂ → Finset L₂) (p₁ : E₁) (p₂ : E₂)
    (P₁ : Finset (Finset E₁)) (P₂ : Finset (Finset E₂))
    (hLeft : HyperTNEntailsK K inc₁ (exactPremSet inc₁ P₁)) :
    HyperTNEntailsK K (pointJoinInc inc₁ inc₂ p₁ p₂) (pointJoinPrem inc₁ inc₂ p₁ p₂ P₁ P₂) := by
  rw [pointJoinPrem, hyperTNEntailsK_exactPremSet_iff] at *
  intro Dom _ _ T₁ T₂ hP
  have hPL : ∀ A ∈ P₁,
      evalSubTNK inc₁ (leftContractT T₁) A (boundaryLegs inc₁ A) =
        evalSubTNK inc₁ (leftContractT T₂) A (boundaryLegs inc₁ A) := by
    intro A hA; funext x₁
    have hB := boundaryLegs_liftLeftScope inc₁ inc₂ p₁ p₂ A
    let x : LegAssign Dom (boundaryLegs (pointJoinInc inc₁ inc₂ p₁ p₂) (liftLeftScope p₁ p₂ A)) :=
      fun l => match l with
        | ⟨Sum.inl l₁, hl⟩ => x₁ ⟨l₁, by simpa [hB] using hl⟩
        | ⟨Sum.inr l₂, hl⟩ => False.elim (by simp [hB] at hl)
    have hEq := congrFun (hP (liftLeftScope p₁ p₂ A)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hA))) x
    rw [pointJoin_leftContract_eval, pointJoin_leftContract_eval] at hEq
    exact hEq
  have hFull := congrFun (hLeft (fun l₁ => Dom (Sum.inl l₁)) (leftContractT T₁) (leftContractT T₂) hPL)
    emptyLegAssign
  funext x
  rw [TCTwoPortNoGoAndAbelianCompiler.legAssign_empty_eq x,
      pointJoin_leftContract_full, pointJoin_leftContract_full]
  exact hFull

/-- **HEADLINE THEOREM 2B (`pointJoin_entailsLE_of_right`):**
If the right component has no `d`-bounded separating twin over `K`, neither does the pointed join! -/
theorem pointJoin_entailsLE_of_right {K : Type} [Field K] {E₁ E₂ L₁ L₂ : Type}
    [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂]
    [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]
    (inc₁ : E₁ → Finset L₁) (inc₂ : E₂ → Finset L₂) (p₁ : E₁) (p₂ : E₂)
    (P₁ : Finset (Finset E₁)) (P₂ : Finset (Finset E₂)) (d : ℕ)
    (hRight : ¬ TwinLE K inc₂ P₂ d) :
    ¬ TwinLE K (pointJoinInc inc₁ inc₂ p₁ p₂) (pointJoinScopes p₁ p₂ P₁ P₂) d := by
  intro ⟨Dom, _, _, hDim, T₁, T₂, hP, hSep⟩
  apply hRight
  refine ⟨fun l₂ => Dom (Sum.inr l₂), fun _ => inferInstance, fun _ => inferInstance,
    fun l₂ => hDim (Sum.inr l₂), rightContractT T₁, rightContractT T₂, ?_, ?_⟩
  · intro B hB; funext x₂
    have hBdry := boundaryLegs_liftRightScope inc₁ inc₂ p₁ p₂ B
    let x : LegAssign Dom (boundaryLegs (pointJoinInc inc₁ inc₂ p₁ p₂) (liftRightScope p₁ p₂ B)) :=
      fun l => match l with
        | ⟨Sum.inl l₁, hl⟩ => False.elim (by simp [hBdry] at hl)
        | ⟨Sum.inr l₂, hl⟩ => x₂ ⟨l₂, by simpa [hBdry] using hl⟩
    have hEq := congrFun (hP (liftRightScope p₁ p₂ B)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hB))) x
    rw [pointJoin_rightContract_eval, pointJoin_rightContract_eval] at hEq
    exact hEq
  · intro hEq
    apply hSep; funext x
    rw [TCTwoPortNoGoAndAbelianCompiler.legAssign_empty_eq x,
        pointJoin_rightContract_full, pointJoin_rightContract_full]
    exact congrFun hEq emptyLegAssign

/-- Product-rescaled joined tensor at the shared site with normalization divisor `t`. -/
noncomputable def pointJoinTensor {K : Type} [Field K] {E₁ E₂ L₁ L₂ : Type}
    [DecidableEq L₁] [DecidableEq L₂]
    {inc₁ : E₁ → Finset L₁} {inc₂ : E₂ → Finset L₂} {p₁ : E₁} {p₂ : E₂}
    {Dom₁ : L₁ → Type} {Dom₂ : L₂ → Type}
    (T₁ : ∀ e : E₁, HNTensorK K Dom₁ (inc₁ e))
    (T₂ : ∀ e : E₂, HNTensorK K Dom₂ (inc₂ e))
    (t : K) :
    ∀ s : PointJoinSite E₁ E₂ p₁ p₂,
      HNTensorK K (Sum.elim Dom₁ Dom₂) (pointJoinInc inc₁ inc₂ p₁ p₂ s)
  | Sum.inl (), y =>
      T₁ p₁ (fun l₁ => y ⟨Sum.inl l₁.1, (mem_pointJoinInc_inl_iff inc₁ inc₂ p₁ p₂ (Sum.inl ()) l₁.1).mpr l₁.2⟩) *
      T₂ p₂ (fun l₂ => y ⟨Sum.inr l₂.1, (mem_pointJoinInc_inr_iff inc₁ inc₂ p₁ p₂ (Sum.inl ()) l₂.1).mpr l₂.2⟩) / t
  | Sum.inr (Sum.inl e), y =>
      T₁ e.1 (fun l₁ => y ⟨Sum.inl l₁.1, (mem_pointJoinInc_inl_iff inc₁ inc₂ p₁ p₂ (Sum.inr (Sum.inl e)) l₁.1).mpr l₁.2⟩)
  | Sum.inr (Sum.inr e), y =>
      T₂ e.1 (fun l₂ => y ⟨Sum.inr l₂.1, (mem_pointJoinInc_inr_iff inc₁ inc₂ p₁ p₂ (Sum.inr (Sum.inr e)) l₂.1).mpr l₂.2⟩)

private lemma leftContractT_pointJoinTensor {K : Type} [Field K] {E₁ E₂ L₁ L₂ : Type}
    [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂] [DecidableEq L₁] [DecidableEq L₂]
    {inc₁ : E₁ → Finset L₁} {inc₂ : E₂ → Finset L₂} {p₁ : E₁} {p₂ : E₂}
    {Dom₁ : L₁ → Type} {Dom₂ : L₂ → Type} [∀ l, Fintype (Dom₁ l)] [∀ l, Fintype (Dom₂ l)]
    (T₁ : ∀ e : E₁, HNTensorK K Dom₁ (inc₁ e))
    (T₂ : ∀ e : E₂, HNTensorK K Dom₂ (inc₂ e))
    {t : K} (htNe : t ≠ 0) (htEq : evalFullTNK inc₂ T₂ ∅ emptyLegAssign = t) :
    leftContractT (pointJoinTensor (inc₁ := inc₁) (inc₂ := inc₂) (p₁ := p₁) (p₂ := p₂) T₁ T₂ t) = T₁ := by
  funext e x
  unfold leftContractT
  by_cases h : e = p₁
  · subst h
    simp only [↓reduceDIte, pointJoinTensor]
    have hFactor :
        (∑ w₂ : LegAssign Dom₂ (Finset.univ.biUnion inc₂),
          (T₁ e x * T₂ p₂ (fun l₂ => w₂ ⟨l₂.1, Finset.mem_biUnion.mpr ⟨p₂, Finset.mem_univ p₂, l₂.2⟩⟩) / t) *
          ∏ e₂ : { e : E₂ // e ≠ p₂ },
            T₂ e₂.1 (fun l₂ => w₂ ⟨l₂.1, Finset.mem_biUnion.mpr ⟨e₂.1, Finset.mem_univ e₂.1, l₂.2⟩⟩)) =
        (T₁ e x / t) *
          ∑ w₂ : LegAssign Dom₂ (Finset.univ.biUnion inc₂),
            T₂ p₂ (fun l₂ => w₂ ⟨l₂.1, Finset.mem_biUnion.mpr ⟨p₂, Finset.mem_univ p₂, l₂.2⟩⟩) *
            ∏ e₂ : { e : E₂ // e ≠ p₂ },
              T₂ e₂.1 (fun l₂ => w₂ ⟨l₂.1, Finset.mem_biUnion.mpr ⟨e₂.1, Finset.mem_univ e₂.1, l₂.2⟩⟩) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    change (∑ w₂ : LegAssign Dom₂ (Finset.univ.biUnion inc₂),
          (T₁ e x * T₂ p₂ (fun l₂ => w₂ ⟨l₂.1, Finset.mem_biUnion.mpr ⟨p₂, Finset.mem_univ p₂, l₂.2⟩⟩) / t) *
          ∏ e₂ : { e : E₂ // e ≠ p₂ },
            T₂ e₂.1 (fun l₂ => w₂ ⟨l₂.1, Finset.mem_biUnion.mpr ⟨e₂.1, Finset.mem_univ e₂.1, l₂.2⟩⟩)) = T₁ e x
    rw [hFactor]
    have hFull2 :
        (∑ w₂ : LegAssign Dom₂ (Finset.univ.biUnion inc₂),
          T₂ p₂ (fun l₂ => w₂ ⟨l₂.1, Finset.mem_biUnion.mpr ⟨p₂, Finset.mem_univ p₂, l₂.2⟩⟩) *
          ∏ e₂ : { e : E₂ // e ≠ p₂ },
            T₂ e₂.1 (fun l₂ => w₂ ⟨l₂.1, Finset.mem_biUnion.mpr ⟨e₂.1, Finset.mem_univ e₂.1, l₂.2⟩⟩)) = t := by
      rw [← htEq]; unfold evalFullTNK evalSubTNK
      let eW : LegAssign Dom₂ (Finset.univ.biUnion inc₂) ≃ LegAssign Dom₂ (Finset.univ.biUnion inc₂ \ ∅) :=
        { toFun := fun w l => w ⟨l.1, (Finset.mem_sdiff.mp l.2).1⟩
          invFun := fun w l => w ⟨l.1, Finset.mem_sdiff.mpr ⟨l.2, Finset.notMem_empty l.1⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp eW]
      apply Finset.sum_congr rfl; intro w₂ _
      let eE₂ : (Unit ⊕ { e : E₂ // e ≠ p₂ }) ≃ ↥(Finset.univ : Finset E₂) :=
        { toFun := fun s => match s with
            | Sum.inl () => ⟨p₂, Finset.mem_univ p₂⟩
            | Sum.inr e₂ => ⟨e₂.1, Finset.mem_univ e₂.1⟩
          invFun := fun e₂ => if h : e₂.1 = p₂ then Sum.inl () else Sum.inr ⟨e₂.1, h⟩
          left_inv := fun s => by rcases s with ⟨⟩ | e₂; simp; simp [e₂.2]
          right_inv := fun e₂ => by by_cases h : e₂.1 = p₂; simp [h]; exact Subtype.ext h.symm; simp [h] }
      rw [← Equiv.prod_comp eE₂, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit)]
      congr 1
    rw [hFull2, div_mul_cancel₀ _ htNe]
  · simp only [h, ↓reduceDIte, pointJoinTensor]

private lemma rightContractT_pointJoinTensor {K : Type} [Field K] {E₁ E₂ L₁ L₂ : Type}
    [Fintype E₁] [DecidableEq E₁] [DecidableEq E₂] [DecidableEq L₁] [DecidableEq L₂]
    {inc₁ : E₁ → Finset L₁} {inc₂ : E₂ → Finset L₂} {p₁ : E₁} {p₂ : E₂}
    {Dom₁ : L₁ → Type} {Dom₂ : L₂ → Type} [∀ l, Fintype (Dom₁ l)] [∀ l, Fintype (Dom₂ l)]
    (T₁ : ∀ e : E₁, HNTensorK K Dom₁ (inc₁ e))
    (T₂ : ∀ e : E₂, HNTensorK K Dom₂ (inc₂ e))
    {t : K} (htNe : t ≠ 0) (htEq : evalFullTNK inc₁ T₁ ∅ emptyLegAssign = t) :
    rightContractT (pointJoinTensor (inc₁ := inc₁) (inc₂ := inc₂) (p₁ := p₁) (p₂ := p₂) T₁ T₂ t) = T₂ := by
  funext e x
  unfold rightContractT
  by_cases h : e = p₂
  · subst h
    simp only [↓reduceDIte, pointJoinTensor]
    have hFactor :
        (∑ w₁ : LegAssign Dom₁ (Finset.univ.biUnion inc₁),
          (T₁ p₁ (fun l₁ => w₁ ⟨l₁.1, Finset.mem_biUnion.mpr ⟨p₁, Finset.mem_univ p₁, l₁.2⟩⟩) * T₂ e x / t) *
          ∏ e₁ : { e : E₁ // e ≠ p₁ },
            T₁ e₁.1 (fun l₁ => w₁ ⟨l₁.1, Finset.mem_biUnion.mpr ⟨e₁.1, Finset.mem_univ e₁.1, l₁.2⟩⟩)) =
        (T₂ e x / t) *
          ∑ w₁ : LegAssign Dom₁ (Finset.univ.biUnion inc₁),
            T₁ p₁ (fun l₁ => w₁ ⟨l₁.1, Finset.mem_biUnion.mpr ⟨p₁, Finset.mem_univ p₁, l₁.2⟩⟩) *
            ∏ e₁ : { e : E₁ // e ≠ p₁ },
              T₁ e₁.1 (fun l₁ => w₁ ⟨l₁.1, Finset.mem_biUnion.mpr ⟨e₁.1, Finset.mem_univ e₁.1, l₁.2⟩⟩) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    change (∑ w₁ : LegAssign Dom₁ (Finset.univ.biUnion inc₁),
          (T₁ p₁ (fun l₁ => w₁ ⟨l₁.1, Finset.mem_biUnion.mpr ⟨p₁, Finset.mem_univ p₁, l₁.2⟩⟩) * T₂ e x / t) *
          ∏ e₁ : { e : E₁ // e ≠ p₁ },
            T₁ e₁.1 (fun l₁ => w₁ ⟨l₁.1, Finset.mem_biUnion.mpr ⟨e₁.1, Finset.mem_univ e₁.1, l₁.2⟩⟩)) = T₂ e x
    rw [hFactor]
    have hFull1 :
        (∑ w₁ : LegAssign Dom₁ (Finset.univ.biUnion inc₁),
          T₁ p₁ (fun l₁ => w₁ ⟨l₁.1, Finset.mem_biUnion.mpr ⟨p₁, Finset.mem_univ p₁, l₁.2⟩⟩) *
          ∏ e₁ : { e : E₁ // e ≠ p₁ },
            T₁ e₁.1 (fun l₁ => w₁ ⟨l₁.1, Finset.mem_biUnion.mpr ⟨e₁.1, Finset.mem_univ e₁.1, l₁.2⟩⟩)) = t := by
      rw [← htEq]; unfold evalFullTNK evalSubTNK
      let eW : LegAssign Dom₁ (Finset.univ.biUnion inc₁) ≃ LegAssign Dom₁ (Finset.univ.biUnion inc₁ \ ∅) :=
        { toFun := fun w l => w ⟨l.1, (Finset.mem_sdiff.mp l.2).1⟩
          invFun := fun w l => w ⟨l.1, Finset.mem_sdiff.mpr ⟨l.2, Finset.notMem_empty l.1⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp eW]
      apply Finset.sum_congr rfl; intro w₁ _
      let eE₁ : (Unit ⊕ { e : E₁ // e ≠ p₁ }) ≃ ↥(Finset.univ : Finset E₁) :=
        { toFun := fun s => match s with
            | Sum.inl () => ⟨p₁, Finset.mem_univ p₁⟩
            | Sum.inr e₁ => ⟨e₁.1, Finset.mem_univ e₁.1⟩
          invFun := fun e₁ => if h : e₁.1 = p₁ then Sum.inl () else Sum.inr ⟨e₁.1, h⟩
          left_inv := fun s => by rcases s with ⟨⟩ | e₁; simp; simp [e₁.2]
          right_inv := fun e₁ => by by_cases h : e₁.1 = p₁; simp [h]; exact Subtype.ext h.symm; simp [h] }
      rw [← Equiv.prod_comp eE₁, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit)]
      congr 1
    rw [hFull1, div_mul_cancel₀ _ htNe]
  · simp only [h, ↓reduceDIte, pointJoinTensor]

/-- **HEADLINE THEOREM 2C (`pointJoin_twinLE_of_matching_targets`):**
If the left and right networks admit `d`-bounded twins with the **same ordered pair** of distinct
nonzero full targets `(t₀, t₁)`, then their pointed join admits a `d`-bounded twin with targets `(t₀, t₁)`! -/
theorem pointJoin_twinLE_of_matching_targets {K : Type} [Field K] {E₁ E₂ L₁ L₂ : Type}
    [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂]
    [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]
    (inc₁ : E₁ → Finset L₁) (inc₂ : E₂ → Finset L₂) (p₁ : E₁) (p₂ : E₂)
    (P₁ : Finset (Finset E₁)) (P₂ : Finset (Finset E₂)) (d : ℕ)
    {t₀ t₁ : K} (ht₀ : t₀ ≠ 0) (ht₁ : t₁ ≠ 0) (htNe : t₀ ≠ t₁)
    {Dom₁ : L₁ → Type} [∀ l, Fintype (Dom₁ l)] [∀ l, DecidableEq (Dom₁ l)]
    (hDim₁ : ∀ l, Fintype.card (Dom₁ l) ≤ d)
    (T₁₀ T₁₁ : ∀ e : E₁, HNTensorK K Dom₁ (inc₁ e))
    (hP₁ : ∀ A ∈ P₁, evalSubTNK inc₁ T₁₀ A (boundaryLegs inc₁ A) = evalSubTNK inc₁ T₁₁ A (boundaryLegs inc₁ A))
    (hF₁₀ : evalFullTNK inc₁ T₁₀ ∅ emptyLegAssign = t₀)
    (hF₁₁ : evalFullTNK inc₁ T₁₁ ∅ emptyLegAssign = t₁)
    {Dom₂ : L₂ → Type} [∀ l, Fintype (Dom₂ l)] [∀ l, DecidableEq (Dom₂ l)]
    (hDim₂ : ∀ l, Fintype.card (Dom₂ l) ≤ d)
    (T₂₀ T₂₁ : ∀ e : E₂, HNTensorK K Dom₂ (inc₂ e))
    (hP₂ : ∀ B ∈ P₂, evalSubTNK inc₂ T₂₀ B (boundaryLegs inc₂ B) = evalSubTNK inc₂ T₂₁ B (boundaryLegs inc₂ B))
    (hF₂₀ : evalFullTNK inc₂ T₂₀ ∅ emptyLegAssign = t₀)
    (hF₂₁ : evalFullTNK inc₂ T₂₁ ∅ emptyLegAssign = t₁) :
    TwinLE K (pointJoinInc inc₁ inc₂ p₁ p₂) (pointJoinScopes p₁ p₂ P₁ P₂) d := by
  let hFin : ∀ l, Fintype (Sum.elim Dom₁ Dom₂ l) := fun l =>
    Sum.casesOn l (fun _ => inferInstance) (fun _ => inferInstance)
  let hDec : ∀ l, DecidableEq (Sum.elim Dom₁ Dom₂ l) := fun l =>
    Sum.casesOn l (fun _ => inferInstance) (fun _ => inferInstance)
  let TJ₀ := pointJoinTensor (inc₁ := inc₁) (inc₂ := inc₂) (p₁ := p₁) (p₂ := p₂) T₁₀ T₂₀ t₀
  let TJ₁ := pointJoinTensor (inc₁ := inc₁) (inc₂ := inc₂) (p₁ := p₁) (p₂ := p₂) T₁₁ T₂₁ t₁
  have hL₀ : leftContractT TJ₀ = T₁₀ := leftContractT_pointJoinTensor T₁₀ T₂₀ ht₀ hF₂₀
  have hL₁ : leftContractT TJ₁ = T₁₁ := leftContractT_pointJoinTensor T₁₁ T₂₁ ht₁ hF₂₁
  have hR₀ : rightContractT TJ₀ = T₂₀ := rightContractT_pointJoinTensor T₁₀ T₂₀ ht₀ hF₁₀
  have hR₁ : rightContractT TJ₁ = T₂₁ := rightContractT_pointJoinTensor T₁₁ T₂₁ ht₁ hF₁₁
  refine ⟨Sum.elim Dom₁ Dom₂, hFin, hDec, fun l => by cases l with | inl l₁ => exact hDim₁ l₁ | inr l₂ => exact hDim₂ l₂,
    TJ₀, TJ₁, ?_, ?_⟩
  · intro S hS
    rcases Finset.mem_union.mp hS with hL | hR
    · rcases Finset.mem_image.mp hL with ⟨A, hA, rfl⟩
      funext x
      rw [pointJoin_leftContract_eval, pointJoin_leftContract_eval, hL₀, hL₁]
      exact congrFun (hP₁ A hA) _
    · rcases Finset.mem_image.mp hR with ⟨B, hB, rfl⟩
      funext x
      rw [pointJoin_rightContract_eval, pointJoin_rightContract_eval, hR₀, hR₁]
      exact congrFun (hP₂ B hB) _
  · intro hEq
    have hPt := congrFun hEq emptyLegAssign
    rw [pointJoin_leftContract_full, pointJoin_leftContract_full, hL₀, hL₁] at hPt
    change evalFullTNK inc₁ T₁₀ ∅ emptyLegAssign = evalFullTNK inc₁ T₁₁ ∅ emptyLegAssign at hPt
    rw [hF₁₀, hF₁₁] at hPt
    exact htNe hPt

/-! ### 2b. The Explicit 7-Site Delayed `d = 2` Real-vs-Complex Field Gate -/

/-- Triangle-with-pendant hypergraph (`0 = A, 1 = B, 2 = C, 3 = D`;
legs `0 = AB, 1 = BC, 2 = CA, 3 = BD`). -/
def triPendInc : Fin 4 → Finset (Fin 4)
  | 0 => {0, 2}
  | 1 => {0, 1, 3}
  | 2 => {1, 2}
  | 3 => {3}

/-- The four triangle-side scopes `AB, AC, ABC, BCD`. -/
def triPendScopes : Finset (Finset (Fin 4)) :=
  {{0, 1}, {0, 2}, {0, 1, 2}, {1, 2, 3}}

/-- Over ANY field `K`, `triPendInc` with `triPendScopes` entails at wire dimension `≤ 1`! -/
lemma triPend_not_twinLE_one (K : Type) [Field K] : ¬ TwinLE K triPendInc triPendScopes 1 := by
  rintro ⟨Dom, _, _, hDim, T₁, T₂, hP, hSep⟩
  by_cases hEmp : ∃ l : Fin 4, IsEmpty (Dom l)
  · rcases hEmp with ⟨l₀, hl₀⟩
    have hl₀U : l₀ ∈ (Finset.univ : Finset (Fin 4)).biUnion triPendInc \ ∅ := by
      fin_cases l₀ <;> decide
    have hWemp : IsEmpty (LegAssign Dom ((Finset.univ : Finset (Fin 4)).biUnion triPendInc \ ∅)) :=
      ⟨fun w => hl₀.false (w ⟨l₀, hl₀U⟩)⟩
    apply hSep; funext x; unfold evalFullTNK evalSubTNK
    have := hWemp
    simp
  · push Not at hEmp
    have hSub : ∀ l : Fin 4, Subsingleton (Dom l) := fun l =>
      Fintype.card_le_one_iff_subsingleton.mp (hDim l)
    let pt (l : Fin 4) : Dom l := (hEmp l).some
    have hEval1 : ∀ (T : ∀ e : Fin 4, HNTensorK K Dom (triPendInc e)) (A : Finset (Fin 4)) (O : Finset (Fin 4)),
        evalSubTNK triPendInc T A O (fun l => pt l.1) = ∏ e ∈ A, T e (fun l => pt l.1) := by
      intro T A O
      unfold evalSubTNK
      rw [Fintype.sum_eq_single (fun l : ↥(A.biUnion triPendInc \ O) => pt l.1)]
      · rw [← Finset.prod_coe_sort A]
        exact Finset.prod_congr rfl fun e _ =>
          congrArg (T e.1) (funext fun l => (hSub l.1).elim _ _)
      · intro w hne; exfalso; apply hne; funext l; exact (hSub l.1).elim _ _
    let a (e : Fin 4) : K := T₁ e (fun l => pt l.1)
    let b (e : Fin 4) : K := T₂ e (fun l => pt l.1)
    have hEqA : ∀ A ∈ triPendScopes, (∏ e ∈ A, a e) = ∏ e ∈ A, b e := fun A hA => by
      have h := congrFun (hP A hA) (fun l => pt l.1)
      rwa [hEval1 T₁ A _, hEval1 T₂ A _] at h
    have hAB : a 0 * a 1 = b 0 * b 1 := by
      simpa [Finset.prod_pair] using hEqA {0, 1} (by simp [triPendScopes])
    have hAC : a 0 * a 2 = b 0 * b 2 := by
      simpa [Finset.prod_pair] using hEqA {0, 2} (by simp [triPendScopes])
    have hABC : a 0 * a 1 * a 2 = b 0 * b 1 * b 2 := by
      have h := hEqA {0, 1, 2} (by simp [triPendScopes])
      rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide),
          Finset.prod_insert (by decide), Finset.prod_pair (by decide)] at h
      linear_combination h
    have hBCD : a 1 * a 2 * a 3 = b 1 * b 2 * b 3 := by
      have h := hEqA {1, 2, 3} (by simp [triPendScopes])
      rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide),
          Finset.prod_insert (by decide), Finset.prod_pair (by decide)] at h
      linear_combination h
    have hFullEq : a 0 * a 1 * a 2 * a 3 = b 0 * b 1 * b 2 * b 3 := by
      by_cases h0 : a 0 * a 1 * a 2 = 0
      · rw [h0, zero_mul, ← hABC, h0, zero_mul]
      · apply mul_left_cancel₀ h0
        calc (a 0 * a 1 * a 2) * (a 0 * a 1 * a 2 * a 3)
            = (a 0 * a 1) * (a 0 * a 2) * (a 1 * a 2 * a 3) := by ring
          _ = (b 0 * b 1) * (b 0 * b 2) * (b 1 * b 2 * b 3) := by rw [hAB, hAC, hBCD]
          _ = (b 0 * b 1 * b 2) * (b 0 * b 1 * b 2 * b 3) := by ring
          _ = (a 0 * a 1 * a 2) * (b 0 * b 1 * b 2 * b 3) := by rw [hABC]
    apply hSep; funext x
    rw [TCTwoPortNoGoAndAbelianCompiler.legAssign_empty_eq x]
    unfold evalFullTNK
    have hx : (emptyLegAssign : LegAssign Dom (∅ : Finset (Fin 4))) = fun l : ↥(∅ : Finset (Fin 4)) => pt l.1 :=
      funext fun l => False.elim (Finset.notMem_empty l.1 l.2)
    rw [hx, hEval1 T₁ Finset.univ ∅, hEval1 T₂ Finset.univ ∅,
        Fin.prod_univ_four, Fin.prod_univ_four]
    exact hFullEq

/-- The explicit 7-site joined hypergraph (`singleLegInc` joined at `D = 3` to `triPendInc` at `D = 3`). -/
def sevenInc : PointJoinSite (Fin 4) (Fin 4) 3 3 → Finset (Unit ⊕ Fin 4) :=
  pointJoinInc singleLegInc triPendInc 3 3

/-- The 8 lifted exact-boundary scopes on `sevenInc`. -/
def sevenScopes : Finset (Finset (PointJoinSite (Fin 4) (Fin 4) 3 3)) :=
  pointJoinScopes 3 3 fourSiteType1 triPendScopes

/-- The 8 exact-boundary premises on `sevenInc`. -/
def sevenPrem : Finset (Finset (PointJoinSite (Fin 4) (Fin 4) 3 3) × Finset (Unit ⊕ Fin 4)) :=
  pointJoinPrem singleLegInc triPendInc 3 3 fourSiteType1 triPendScopes

/-- **HEADLINE THEOREM 2D (`sevenSite_entails_real`):**
The 7-site joined network entails over `ℝ` in ALL finite dimensions! -/
theorem sevenSite_entails_real : HyperTNEntailsK ℝ sevenInc sevenPrem :=
  pointJoin_entails_of_left singleLegInc triPendInc 3 3 fourSiteType1 triPendScopes fourSiteType1_gap.1

/-- **HEADLINE THEOREM 2E (`sevenSite_entails_complex_dim1`):**
The 7-site joined network has NO complex separating twin of wire dimension `≤ 1`! -/
theorem sevenSite_entails_complex_dim1 : ¬ TwinLE ℂ sevenInc sevenScopes 1 :=
  pointJoin_entailsLE_of_right singleLegInc triPendInc 3 3 fourSiteType1 triPendScopes 1
    (triPend_not_twinLE_one ℂ)

private lemma prod_coe_pair {α K : Type} [DecidableEq α] [CommMonoid K] {a b : α} (hab : a ≠ b)
    (f : ↥({a, b} : Finset α) → K) :
    (∏ e : ↥({a, b} : Finset α), f e) =
      f ⟨a, Finset.mem_insert_self a {b}⟩ * f ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩ := by
  let e : Fin 2 ≃ ↥({a, b} : Finset α) :=
    { toFun := fun i => if i = 0 then ⟨a, Finset.mem_insert_self a {b}⟩
        else ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
      invFun := fun x => if x.1 = a then 0 else 1
      left_inv := fun i => by fin_cases i <;> simp [hab.symm]
      right_inv := fun ⟨x, hx⟩ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [hab.symm] }
  rw [← Equiv.prod_comp e, Fin.prod_univ_two]; simp [e]

private lemma prod_coe_triple {α K : Type} [DecidableEq α] [CommMonoid K] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : ↥({a, b, c} : Finset α) → K) :
    (∏ e : ↥({a, b, c} : Finset α), f e) =
      f ⟨a, Finset.mem_insert_self a {b, c}⟩ *
      (f ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self b {c})⟩ *
       f ⟨c, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))⟩) := by
  let e : Fin 3 ≃ ↥({a, b, c} : Finset α) :=
    { toFun := fun i => match i with
        | 0 => ⟨a, Finset.mem_insert_self a {b, c}⟩
        | 1 => ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self b {c})⟩
        | 2 => ⟨c, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))⟩
      invFun := fun x => if x.1 = a then 0 else if x.1 = b then 1 else 2
      left_inv := fun i => by fin_cases i <;> simp [hab.symm, hac.symm, hbc.symm]
      right_inv := fun ⟨x, hx⟩ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp [hab.symm, hac.symm, hbc.symm] }
  rw [← Equiv.prod_comp e, Fin.prod_univ_three, mul_assoc]; rfl

private lemma prod_coe_univ {α K : Type} [Fintype α] [CommMonoid K]
    (f : ↥(Finset.univ : Finset α) → K) :
    (∏ e : ↥(Finset.univ : Finset α), f e) = ∏ a : α, f ⟨a, Finset.mem_univ a⟩ :=
  (Equiv.prod_comp ⟨fun a => ⟨a, Finset.mem_univ a⟩, fun a => a.1, fun _ => rfl, fun _ => rfl⟩ f).symm

/-- **HEADLINE THEOREM 2F (`sevenSite_twin_complex_dim2`):**
The 7-site joined network admits an explicit complex separating twin of wire dimension `2`
(with matched left/right full targets `2 ≠ 8`)! -/
theorem sevenSite_twin_complex_dim2 : TwinLE ℂ sevenInc sevenScopes 2 := by
  rcases exists_complex_cube_root with ⟨ω, hω3, hωNe⟩
  have hω2 : ω ^ 2 + ω + 1 = 0 := by
    have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
      calc (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hω3
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hωNe)
  let α : ℂ := -4 - 2 * ω
  let β : ℂ := 6 + 2 * ω
  have hαβ : α + β = 2 := by dsimp only [α, β]; ring
  have hαωβ : α * ω + β = 8 := by dsimp only [α, β]; linear_combination -2 * hω2
  -- Left side (`singleLegInc`, `fourSiteType1`): `Dom₁ () = Fin 2`, targets `(2, 8)`.
  let Dom₁ : Unit → Type := fun _ => Fin 2
  let T₁₀ : ∀ e : Fin 4, HNTensorK ℂ Dom₁ (singleLegInc e) := fun e y =>
    if e = 3 then (if y ⟨(), by simp [singleLegInc]⟩ = 0 then α else β) else 1
  let T₁₁ : ∀ e : Fin 4, HNTensorK ℂ Dom₁ (singleLegInc e) := fun e y =>
    if y ⟨(), by simp [singleLegInc]⟩ = 0 then (if e = 3 then α * ω else ω)
    else (if e = 3 then β else 1)
  have hP₁ : ∀ A ∈ fourSiteType1,
      evalSubTNK singleLegInc T₁₀ A (boundaryLegs singleLegInc A) =
        evalSubTNK singleLegInc T₁₁ A (boundaryLegs singleLegInc A) := by
    intro A hA; funext x
    have hNE : A.Nonempty := by
      simp only [fourSiteType1, Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl | rfl <;> decide
    have hProp : A ≠ Finset.univ := by
      simp only [fourSiteType1, Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl | rfl <;> decide
    rw [evalSubTNK_singleLeg_proper T₁₀ hNE hProp, evalSubTNK_singleLeg_proper T₁₁ hNE hProp]
    generalize x ⟨(), mem_boundaryLegs_singleLeg hNE hProp⟩ = u
    simp only [fourSiteType1, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl <;>
    · rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide),
          Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
      have hu : u = 0 ∨ u = 1 := by
        match u with
        | ⟨0, _⟩ => exact Or.inl rfl
        | ⟨1, _⟩ => exact Or.inr rfl
      rcases hu with rfl | rfl <;>
        simp only [T₁₀, T₁₁, ↓reduceIte, show (0 : Fin 4) ≠ 3 by decide,
          show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide,
          show (1 : Fin 2) ≠ 0 by decide]
      first | (linear_combination -hω3) | (linear_combination -α * hω3)
  have hF₁₀ : evalFullTNK singleLegInc T₁₀ ∅ emptyLegAssign = (2 : ℂ) := by
    rw [evalFullTNK_singleLeg, Fin.sum_univ_two]
    simp only [Fin.prod_univ_four, T₁₀, show (0 : Fin 4) ≠ 3 by decide,
      show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, one_mul]
    exact hαβ
  have hF₁₁ : evalFullTNK singleLegInc T₁₁ ∅ emptyLegAssign = (8 : ℂ) := by
    rw [evalFullTNK_singleLeg, Fin.sum_univ_two]
    simp only [Fin.prod_univ_four, T₁₁, show (0 : Fin 4) ≠ 3 by decide,
      show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, one_mul]
    calc ω * ω * ω * (α * ω) + β = α * ω ^ 3 * ω + β := by ring
      _ = α * ω + β := by rw [hω3, mul_one]
      _ = 8 := hαωβ
  -- Right side (`triPendInc`, `triPendScopes`): `Dom₂ l = Fin 2`, targets `(2, 8)`.
  let Dom₂ : Fin 4 → Type := fun _ => Fin 2
  let diagA₀ : Fin 2 → ℂ := ![1, 1]
  let diagB₀ : Fin 2 → ℂ := ![3, -1]
  let diagC₀ : Fin 2 → ℂ := ![1, 1]
  let diagA₁ : Fin 2 → ℂ := ![2, -2]
  let diagB₁ : Fin 2 → ℂ := ![(3 : ℂ) / 2, (1 : ℂ) / 2]
  let diagC₁ : Fin 2 → ℂ := ![(1 : ℂ) / 2, -(1 : ℂ) / 2]
  let mkTriT (dA dB dC : Fin 2 → ℂ) (dD : ℂ) : ∀ e : Fin 4, HNTensorK ℂ Dom₂ (triPendInc e)
    | 0, y => if y ⟨0, by decide⟩ = y ⟨2, by decide⟩ then dA (y ⟨0, by decide⟩) else 0
    | 1, y => if y ⟨0, by decide⟩ = y ⟨1, by decide⟩ then dB (y ⟨0, by decide⟩) else 0
    | 2, y => if y ⟨1, by decide⟩ = y ⟨2, by decide⟩ then dC (y ⟨1, by decide⟩) else 0
    | 3, y => if y ⟨3, by decide⟩ = 0 then dD else 0
  let T₂₀ := mkTriT diagA₀ diagB₀ diagC₀ 1
  let T₂₁ := mkTriT diagA₁ diagB₁ diagC₁ 4
  -- Evaluate each of the 4 triangle premises and full contraction for any diagonal `mkTriT dA dB dC dD`!
  have hTriAB : ∀ dA dB dC dD (x : LegAssign Dom₂ (boundaryLegs triPendInc {0, 1})),
      evalSubTNK triPendInc (mkTriT dA dB dC dD) {0, 1} (boundaryLegs triPendInc {0, 1}) x =
        if x ⟨1, by decide⟩ = x ⟨2, by decide⟩ then dA (x ⟨1, by decide⟩) * dB (x ⟨1, by decide⟩) else 0 := by
    intro dA dB dC dD x
    have hW : (({0, 1} : Finset (Fin 4)).biUnion triPendInc) \ boundaryLegs triPendInc {0, 1} = {0} := by decide
    let eW : Fin 2 ≃ LegAssign Dom₂ ((({0, 1} : Finset (Fin 4)).biUnion triPendInc) \ boundaryLegs triPendInc {0, 1}) :=
      { toFun := fun i ⟨l, hl⟩ => match l with
          | 0 => i
          | 1 => False.elim (by have := hW ▸ hl; exact absurd this (by decide))
          | 2 => False.elim (by have := hW ▸ hl; exact absurd this (by decide))
          | 3 => False.elim (by have := hW ▸ hl; exact absurd this (by decide))
        invFun := fun w => w ⟨0, hW.symm ▸ Finset.mem_singleton_self 0⟩
        left_inv := fun _ => rfl
        right_inv := fun w => funext fun ⟨l, hl⟩ => by
          match l with
          | 0 => rfl
          | 1 => exact False.elim (by have := hW ▸ hl; exact absurd this (by decide))
          | 2 => exact False.elim (by have := hW ▸ hl; exact absurd this (by decide))
          | 3 => exact False.elim (by have := hW ▸ hl; exact absurd this (by decide)) }
    unfold evalSubTNK
    rw [← Equiv.sum_comp eW, Fin.sum_univ_two]
    have hTerm : ∀ i : Fin 2,
        (∏ e : ↥({0, 1} : Finset (Fin 4)),
          mkTriT dA dB dC dD e.1 (fun l =>
            if h : l.1 ∈ boundaryLegs triPendInc {0, 1} then x ⟨l.1, h⟩
            else eW i ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, h⟩⟩)) =
        (if i = x ⟨2, by decide⟩ then dA i else 0) *
        (if i = x ⟨1, by decide⟩ then dB i else 0) := by
      intro i
      rw [prod_coe_pair (by decide)]
      have h0not : (0 : Fin 4) ∉ boundaryLegs triPendInc {0, 1} := by decide
      have h1in : (1 : Fin 4) ∈ boundaryLegs triPendInc {0, 1} := by decide
      have h2in : (2 : Fin 4) ∈ boundaryLegs triPendInc {0, 1} := by decide
      simp [mkTriT, h0not, h1in, h2in, eW]
    rw [hTerm 0, hTerm 1]
    generalize x ⟨1, by decide⟩ = j
    generalize x ⟨2, by decide⟩ = k
    fin_cases j <;> fin_cases k <;> simp
  have hTriAC : ∀ dA dB dC dD (x : LegAssign Dom₂ (boundaryLegs triPendInc {0, 2})),
      evalSubTNK triPendInc (mkTriT dA dB dC dD) {0, 2} (boundaryLegs triPendInc {0, 2}) x =
        if x ⟨0, by decide⟩ = x ⟨1, by decide⟩ then dA (x ⟨0, by decide⟩) * dC (x ⟨0, by decide⟩) else 0 := by
    intro dA dB dC dD x
    have hW : (({0, 2} : Finset (Fin 4)).biUnion triPendInc) \ boundaryLegs triPendInc {0, 2} = {2} := by decide
    let eW : Fin 2 ≃ LegAssign Dom₂ ((({0, 2} : Finset (Fin 4)).biUnion triPendInc) \ boundaryLegs triPendInc {0, 2}) :=
      { toFun := fun k ⟨l, hl⟩ => match l with
          | 0 => False.elim (by have := hW ▸ hl; exact absurd this (by decide))
          | 1 => False.elim (by have := hW ▸ hl; exact absurd this (by decide))
          | 2 => k
          | 3 => False.elim (by have := hW ▸ hl; exact absurd this (by decide))
        invFun := fun w => w ⟨2, hW.symm ▸ Finset.mem_singleton_self 2⟩
        left_inv := fun _ => rfl
        right_inv := fun w => funext fun ⟨l, hl⟩ => by
          match l with
          | 0 => exact False.elim (by have := hW ▸ hl; exact absurd this (by decide))
          | 1 => exact False.elim (by have := hW ▸ hl; exact absurd this (by decide))
          | 2 => rfl
          | 3 => exact False.elim (by have := hW ▸ hl; exact absurd this (by decide)) }
    unfold evalSubTNK
    rw [← Equiv.sum_comp eW, Fin.sum_univ_two]
    have hTerm : ∀ k : Fin 2,
        (∏ e : ↥({0, 2} : Finset (Fin 4)),
          mkTriT dA dB dC dD e.1 (fun l =>
            if h : l.1 ∈ boundaryLegs triPendInc {0, 2} then x ⟨l.1, h⟩
            else eW k ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, h⟩⟩)) =
        (if x ⟨0, by decide⟩ = k then dA (x ⟨0, by decide⟩) else 0) *
        (if x ⟨1, by decide⟩ = k then dC (x ⟨1, by decide⟩) else 0) := by
      intro k
      rw [prod_coe_pair (by decide)]
      have h2not : (2 : Fin 4) ∉ boundaryLegs triPendInc {0, 2} := by decide
      have h0in : (0 : Fin 4) ∈ boundaryLegs triPendInc {0, 2} := by decide
      have h1in : (1 : Fin 4) ∈ boundaryLegs triPendInc {0, 2} := by decide
      simp [mkTriT, h2not, h0in, h1in, eW]
    rw [hTerm 0, hTerm 1]
    generalize x ⟨0, by decide⟩ = i
    generalize x ⟨1, by decide⟩ = j
    fin_cases i <;> fin_cases j <;> simp
  have hTriABC : ∀ dA dB dC dD (x : LegAssign Dom₂ (boundaryLegs triPendInc {0, 1, 2})),
      evalSubTNK triPendInc (mkTriT dA dB dC dD) {0, 1, 2} (boundaryLegs triPendInc {0, 1, 2}) x =
        dA 0 * dB 0 * dC 0 + dA 1 * dB 1 * dC 1 := by
    intro dA dB dC dD x
    have hW : (({0, 1, 2} : Finset (Fin 4)).biUnion triPendInc) \ boundaryLegs triPendInc {0, 1, 2} = {0, 1, 2} := by decide
    let eW : (Fin 2 × Fin 2 × Fin 2) ≃
        LegAssign Dom₂ ((({0, 1, 2} : Finset (Fin 4)).biUnion triPendInc) \ boundaryLegs triPendInc {0, 1, 2}) :=
      { toFun := fun ⟨i, j, k⟩ ⟨l, hl⟩ => match l with
          | 0 => i
          | 1 => j
          | 2 => k
          | 3 => False.elim (by have := hW ▸ hl; exact absurd this (by decide))
        invFun := fun w =>
          (w ⟨0, hW.symm ▸ by decide⟩,
           w ⟨1, hW.symm ▸ by decide⟩,
           w ⟨2, hW.symm ▸ by decide⟩)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun w => funext fun ⟨l, hl⟩ => by
          match l with
          | 0 => rfl
          | 1 => rfl
          | 2 => rfl
          | 3 => exact False.elim (by have := hW ▸ hl; exact absurd this (by decide)) }
    unfold evalSubTNK
    rw [← Equiv.sum_comp eW]
    simp_rw [Fintype.sum_prod_type]
    have hTerm : ∀ i j k : Fin 2,
        (∏ e : ↥({0, 1, 2} : Finset (Fin 4)),
          mkTriT dA dB dC dD e.1 (fun l =>
            if h : l.1 ∈ boundaryLegs triPendInc {0, 1, 2} then x ⟨l.1, h⟩
            else eW (i, j, k) ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, h⟩⟩)) =
        (if i = k then dA i else 0) * ((if i = j then dB i else 0) * (if j = k then dC j else 0)) := by
      intro i j k
      rw [prod_coe_triple (by decide) (by decide) (by decide)]
      have h0n : (0 : Fin 4) ∉ boundaryLegs triPendInc {0, 1, 2} := by decide
      have h1n : (1 : Fin 4) ∉ boundaryLegs triPendInc {0, 1, 2} := by decide
      have h2n : (2 : Fin 4) ∉ boundaryLegs triPendInc {0, 1, 2} := by decide
      simp [mkTriT, h0n, h1n, h2n, eW]
    simp_rw [hTerm]
    simp only [Fin.sum_univ_two, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide,
      show (1 : Fin 2) ≠ 0 by decide, zero_mul, mul_zero, add_zero, zero_add]
    ring
  have hTriBCD : ∀ dA dB dC dD (x : LegAssign Dom₂ (boundaryLegs triPendInc {1, 2, 3})),
      evalSubTNK triPendInc (mkTriT dA dB dC dD) {1, 2, 3} (boundaryLegs triPendInc {1, 2, 3}) x =
        if x ⟨0, by decide⟩ = x ⟨2, by decide⟩ then dB (x ⟨0, by decide⟩) * dC (x ⟨0, by decide⟩) * dD else 0 := by
    intro dA dB dC dD x
    have hW : (({1, 2, 3} : Finset (Fin 4)).biUnion triPendInc) \ boundaryLegs triPendInc {1, 2, 3} = {1, 3} := by decide
    let eW : (Fin 2 × Fin 2) ≃ LegAssign Dom₂ ((({1, 2, 3} : Finset (Fin 4)).biUnion triPendInc) \ boundaryLegs triPendInc {1, 2, 3}) :=
      { toFun := fun ⟨j, m⟩ ⟨l, hl⟩ => match l with
          | 0 => False.elim (by have := hW ▸ hl; exact absurd this (by decide))
          | 1 => j
          | 2 => False.elim (by have := hW ▸ hl; exact absurd this (by decide))
          | 3 => m
        invFun := fun w => (w ⟨1, hW.symm ▸ by decide⟩, w ⟨3, hW.symm ▸ by decide⟩)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun w => funext fun ⟨l, hl⟩ => by
          match l with
          | 0 => exact False.elim (by have := hW ▸ hl; exact absurd this (by decide))
          | 1 => rfl
          | 2 => exact False.elim (by have := hW ▸ hl; exact absurd this (by decide))
          | 3 => rfl }
    unfold evalSubTNK
    rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
    have hTerm : ∀ j m : Fin 2,
        (∏ e : ↥({1, 2, 3} : Finset (Fin 4)),
          mkTriT dA dB dC dD e.1 (fun l =>
            if h : l.1 ∈ boundaryLegs triPendInc {1, 2, 3} then x ⟨l.1, h⟩
            else eW (j, m) ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, h⟩⟩)) =
        (if x ⟨0, by decide⟩ = j then dB (x ⟨0, by decide⟩) else 0) *
        ((if j = x ⟨2, by decide⟩ then dC j else 0) * (if m = 0 then dD else 0)) := by
      intro j m
      rw [prod_coe_triple (by decide) (by decide) (by decide)]
      have h0in : (0 : Fin 4) ∈ boundaryLegs triPendInc {1, 2, 3} := by decide
      have h1n : (1 : Fin 4) ∉ boundaryLegs triPendInc {1, 2, 3} := by decide
      have h2in : (2 : Fin 4) ∈ boundaryLegs triPendInc {1, 2, 3} := by decide
      have h3n : (3 : Fin 4) ∉ boundaryLegs triPendInc {1, 2, 3} := by decide
      simp [mkTriT, h0in, h1n, h2in, h3n, eW]
    simp_rw [hTerm]
    generalize x ⟨0, by decide⟩ = i
    generalize x ⟨2, by decide⟩ = k
    fin_cases i <;> fin_cases k <;>
      simp [mul_assoc]
  have hTriFull : ∀ dA dB dC dD,
      evalFullTNK triPendInc (mkTriT dA dB dC dD) ∅ emptyLegAssign =
        (dA 0 * dB 0 * dC 0 + dA 1 * dB 1 * dC 1) * dD := by
    intro dA dB dC dD
    have hW : ((Finset.univ : Finset (Fin 4)).biUnion triPendInc) \ ∅ = Finset.univ := by decide
    let eW : (Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃
        LegAssign Dom₂ (((Finset.univ : Finset (Fin 4)).biUnion triPendInc) \ ∅) :=
      { toFun := fun ⟨i, j, k, m⟩ ⟨l, _⟩ => match l with
          | 0 => i
          | 1 => j
          | 2 => k
          | 3 => m
        invFun := fun w =>
          (w ⟨0, hW.symm ▸ Finset.mem_univ 0⟩,
           w ⟨1, hW.symm ▸ Finset.mem_univ 1⟩,
           w ⟨2, hW.symm ▸ Finset.mem_univ 2⟩,
           w ⟨3, hW.symm ▸ Finset.mem_univ 3⟩)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun w => funext fun ⟨l, _⟩ => by
          match l with
          | 0 => rfl
          | 1 => rfl
          | 2 => rfl
          | 3 => rfl }
    unfold evalFullTNK evalSubTNK
    rw [← Equiv.sum_comp eW]
    simp_rw [Fintype.sum_prod_type]
    have hTerm : ∀ i j k m : Fin 2,
        (∏ e : ↥(Finset.univ : Finset (Fin 4)),
          mkTriT dA dB dC dD e.1 (fun l =>
            if h : l.1 ∈ (∅ : Finset (Fin 4)) then emptyLegAssign ⟨l.1, h⟩
            else eW (i, j, k, m) ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, h⟩⟩)) =
        (if i = k then dA i else 0) * (if i = j then dB i else 0) *
          (if j = k then dC j else 0) * (if m = 0 then dD else 0) := by
      intro i j k m
      rw [prod_coe_univ, Fin.prod_univ_four]
      simp [mkTriT, eW]
    simp_rw [hTerm]
    simp only [Fin.sum_univ_two, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide,
      show (1 : Fin 2) ≠ 0 by decide, zero_mul, mul_zero, add_zero, zero_add]
    ring
  have hP₂ : ∀ B ∈ triPendScopes,
      evalSubTNK triPendInc T₂₀ B (boundaryLegs triPendInc B) =
        evalSubTNK triPendInc T₂₁ B (boundaryLegs triPendInc B) := by
    intro B hB; funext x
    simp only [triPendScopes, Finset.mem_insert, Finset.mem_singleton] at hB
    dsimp only [T₂₀, T₂₁]
    rcases hB with rfl | rfl | rfl | rfl
    · rw [hTriAB, hTriAB]
      generalize x ⟨1, by decide⟩ = j
      generalize x ⟨2, by decide⟩ = k
      fin_cases j <;> fin_cases k <;> simp [diagA₀, diagB₀, diagA₁, diagB₁]; norm_num
    · rw [hTriAC, hTriAC]
      generalize x ⟨0, by decide⟩ = i
      generalize x ⟨1, by decide⟩ = j
      fin_cases i <;> fin_cases j <;> simp [diagA₀, diagC₀, diagA₁, diagC₁]; norm_num
    · rw [hTriABC, hTriABC]
      simp only [diagA₀, diagB₀, diagC₀, diagA₁, diagB₁, diagC₁, Matrix.cons_val_zero,
        Matrix.cons_val_one]; norm_num
    · rw [hTriBCD, hTriBCD]
      generalize x ⟨0, by decide⟩ = i
      generalize x ⟨2, by decide⟩ = k
      fin_cases i <;> fin_cases k <;> simp [diagB₀, diagC₀, diagB₁, diagC₁] <;> norm_num
  have hF₂₀ : evalFullTNK triPendInc T₂₀ ∅ emptyLegAssign = (2 : ℂ) := by
    dsimp only [T₂₀]; rw [hTriFull]; simp [diagA₀, diagB₀, diagC₀]; norm_num
  have hF₂₁ : evalFullTNK triPendInc T₂₁ ∅ emptyLegAssign = (8 : ℂ) := by
    dsimp only [T₂₁]; rw [hTriFull]; simp [diagA₁, diagB₁, diagC₁]; norm_num
  exact pointJoin_twinLE_of_matching_targets singleLegInc triPendInc 3 3 fourSiteType1 triPendScopes 2
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ => by simp [Dom₁]) T₁₀ T₁₁ hP₁ hF₁₀ hF₁₁
    (Dom₂ := Dom₂) (fun _ => by simp [Dom₂])
    T₂₀ T₂₁ hP₂ hF₂₀ hF₂₁

/-- Site and premise counts of the 7-site delayed field gate (`7` sites, `8` premises). -/
theorem sevenSite_counts :
    Fintype.card (PointJoinSite (Fin 4) (Fin 4) 3 3) = 7 ∧
    sevenScopes.card = 8 ∧
    sevenPrem.card = 8 := by
  refine ⟨by decide, by decide, ?_⟩
  unfold sevenPrem pointJoinPrem exactPremSet
  rw [Finset.card_image_of_injective _ (fun A B h => (Prod.mk.inj h).1)]
  decide

end Part2PointedSubstitutionAndSevenSiteGate


/-! ==========================================================================
## Part 3 — Span-Saturated, Port-Disconnecting Determinant-1 Ratio-Decoder No-Go
========================================================================== -/

section Part3SaturatedDetOneNoGo

/-! ### 3a. Parity Criterion & Determinant-1 `2 × 2` Matrix Algebra -/

/-- Parity-on-common-ports criterion (`14c.md` §1):
an exterior cap `o ∉ S`, a carrier site in `S`, and a sign-flip set `W` all carrying both distinct
ports `u ≠ v`, such that `|W ∩ S|` is odd and `|W ∩ A|` is even for every premise `(A, O) ∈ Prem`
omitting `o`. -/
structure EvenOffCapOddOnScope {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (S : Finset E) (u v : L) (o : E) (W : Finset E) : Prop where
  uv_ne : u ≠ v
  o_not_mem_S : o ∉ S
  o_has_uv : u ∈ inc o ∧ v ∈ inc o
  exists_carrier : ∃ c ∈ S, u ∈ inc c ∧ v ∈ inc c
  W_has_uv : ∀ e ∈ W, u ∈ inc e ∧ v ∈ inc e
  odd_on_S : (W ∩ S).card % 2 = 1
  even_off_cap : ∀ p ∈ Prem, o ∉ p.1 → (W ∩ p.1).card % 2 = 0

/-- Parameter `t(c) = (c + c⁻¹ - 2) / 4`. -/
def satT {K : Type} [Field K] (c : K) : K := (c + c⁻¹ - 2) / 4

/-- Reference two-port matrix `V = [[1, 1], [t, 1 + t]]` (`det V = 1`). -/
def satV {K : Type} [Field K] (c : K) : Matrix (Fin 2) (Fin 2) K :=
  !![1, 1; satT c, 1 + satT c]

/-- Diagonal sign matrix `J = diag(1, -1)`. -/
def satJ (K : Type) [Field K] : Matrix (Fin 2) (Fin 2) K :=
  !![1, 0; 0, -1]

/-- Flipped two-port matrix `U = J * V * J = [[1, -1], [-t, 1 + t]]`. -/
def satU {K : Type} [Field K] (c : K) : Matrix (Fin 2) (Fin 2) K :=
  satJ K * satV c * satJ K

/-- Explicit inverse `V⁻¹ = [[1 + t, -1], [-t, 1]]`. -/
def satVinv {K : Type} [Field K] (c : K) : Matrix (Fin 2) (Fin 2) K :=
  !![1 + satT c, -1; -satT c, 1]

/-- Ratio matrix `D = U * V⁻¹` (`det D = 1`, `tr D = c + c⁻¹`). -/
def satD {K : Type} [Field K] (c : K) : Matrix (Fin 2) (Fin 2) K :=
  satU c * satVinv c

/-- Exterior cap matrix `E₁₁ = [[1, 0], [0, 0]]`. -/
def satE11 (K : Type) [Field K] : Matrix (Fin 2) (Fin 2) K :=
  !![1, 0; 0, 0]

/-- Entrywise readout `f_c(n) = ⟨E₁₁, D^n V⟩`. -/
def satReadout {K : Type} [Field K] (c : K) (n : ℕ) : K :=
  ∑ i : Fin 2, ∑ j : Fin 2, satE11 K i j * (satD c ^ n * satV c) i j

lemma satV_mul_satVinv {K : Type} [Field K] (c : K) : satV c * satVinv c = 1 := by
  ext i j
  match i, j with
  | 0, 0 =>
    simp only [satV, satVinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply_eq]; ring
  | 0, 1 =>
    simp only [satV, satVinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide)]; ring
  | 1, 0 =>
    simp only [satV, satVinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]; ring
  | 1, 1 =>
    simp only [satV, satVinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply_eq]; ring

lemma satVinv_mul_satV {K : Type} [Field K] (c : K) : satVinv c * satV c = 1 := by
  ext i j
  match i, j with
  | 0, 0 =>
    simp only [satV, satVinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply_eq]; ring
  | 0, 1 =>
    simp only [satV, satVinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide)]; ring
  | 1, 0 =>
    simp only [satV, satVinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]; ring
  | 1, 1 =>
    simp only [satV, satVinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply_eq]; ring

lemma satD_mul_satV {K : Type} [Field K] (c : K) : satD c * satV c = satU c := by
  rw [satD, Matrix.mul_assoc, satVinv_mul_satV, Matrix.mul_one]

lemma satV_det {K : Type} [Field K] (c : K) : (satV c).det = 1 := by
  rw [Matrix.det_fin_two]; simp [satV]

lemma satU_det {K : Type} [Field K] (c : K) : (satU c).det = 1 := by
  rw [satU, Matrix.det_mul, Matrix.det_mul, satV_det]
  have hJ : (satJ K).det = -1 := by rw [Matrix.det_fin_two]; simp [satJ]
  rw [hJ]; ring

lemma satD_det {K : Type} [Field K] (c : K) : (satD c).det = 1 := by
  rw [satD, Matrix.det_mul, satU_det, one_mul, Matrix.det_fin_two]
  simp [satVinv]

lemma satD_trace {K : Type} [Field K] [CharZero K] {c : K} (hc : c ≠ 0) :
    (satD c).trace = c + c⁻¹ := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, satD, satU, satV, satVinv, satJ,
    Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, satT]
  have h4 : (4 : K) ≠ 0 := by norm_num
  field_simp [hc, h4]; ring

lemma satD_sq {K : Type} [Field K] [CharZero K] {c : K} (hc : c ≠ 0) :
    satD c * satD c = (c + c⁻¹) • satD c - 1 := by
  have h4 : (4 : K) ≠ 0 := by norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [satD, satU, satV, satVinv, satJ, Matrix.mul_apply, Fin.sum_univ_two, satT] <;>
    (field_simp [hc, h4]; ring)

lemma satReadout_eq_entry00 {K : Type} [Field K] (c : K) (n : ℕ) :
    satReadout c n = (satD c ^ n * satV c) 0 0 := by
  simp [satReadout, satE11, Fin.sum_univ_two]

lemma satReadout_zero {K : Type} [Field K] (c : K) : satReadout c 0 = 1 := by
  rw [satReadout_eq_entry00, pow_zero, Matrix.one_mul]; simp [satV]

lemma satReadout_one {K : Type} [Field K] (c : K) : satReadout c 1 = 1 := by
  rw [satReadout_eq_entry00, pow_one, satD_mul_satV]
  simp [satU, satJ, satV, Matrix.mul_apply, Fin.sum_univ_two]

lemma satReadout_rec {K : Type} [Field K] [CharZero K] {c : K} (hc : c ≠ 0) (n : ℕ) :
    satReadout c (n + 2) = (c + c⁻¹) * satReadout c (n + 1) - satReadout c n := by
  rw [satReadout_eq_entry00, satReadout_eq_entry00, satReadout_eq_entry00]
  have hPow : satD c ^ (n + 2) * satV c =
      (c + c⁻¹) • (satD c ^ (n + 1) * satV c) - satD c ^ n * satV c := by
    calc satD c ^ (n + 2) * satV c
        = satD c ^ n * (satD c * satD c) * satV c := by rw [pow_add, pow_two]
      _ = satD c ^ n * ((c + c⁻¹) • satD c - 1) * satV c := by rw [satD_sq hc]
      _ = (c + c⁻¹) • (satD c ^ (n + 1) * satV c) - satD c ^ n * satV c := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
              ← pow_succ]
  rw [hPow]; simp

/-- Closed-form readout formula `f_c(n) = (c^n + c * (c⁻¹)^n) / (c + 1)`. -/
theorem satReadout_closed {K : Type} [Field K] [CharZero K] {c : K}
    (hc : c ≠ 0) (hc1 : c + 1 ≠ 0) (n : ℕ) :
    satReadout c n = (c ^ n + c * (c⁻¹) ^ n) / (c + 1) := by
  have hPair : ∀ m : ℕ,
      satReadout c m = (c ^ m + c * (c⁻¹) ^ m) / (c + 1) ∧
      satReadout c (m + 1) = (c ^ (m + 1) + c * (c⁻¹) ^ (m + 1)) / (c + 1) := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [satReadout_zero]; field_simp [hc1]; ring
      · rw [satReadout_one, pow_one, pow_one, mul_inv_cancel₀ hc, div_self hc1]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [satReadout_rec hc k, ih.2, ih.1]
      have h1 : (c + c⁻¹) * ((c ^ (k + 1) + c * c⁻¹ ^ (k + 1)) / (c + 1)) -
          (c ^ k + c * c⁻¹ ^ k) / (c + 1) =
          ((c + c⁻¹) * (c ^ (k + 1) + c * c⁻¹ ^ (k + 1)) - (c ^ k + c * c⁻¹ ^ k)) / (c + 1) := by
        ring
      rw [h1]; congr 1
      have hci : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
      have hci' : c⁻¹ * c = 1 := inv_mul_cancel₀ hc
      calc (c + c⁻¹) * (c ^ (k + 1) + c * c⁻¹ ^ (k + 1)) - (c ^ k + c * c⁻¹ ^ k)
          = c * c ^ (k + 1) + (c⁻¹ * c) * c ^ k + (c * c⁻¹) * c * c⁻¹ ^ k +
              c * (c⁻¹ * c⁻¹ ^ (k + 1)) - (c ^ k + c * c⁻¹ ^ k) := by
            rw [pow_succ c k, pow_succ c⁻¹ k]; ring
        _ = c ^ (k + 2) + c * c⁻¹ ^ (k + 2) := by
            rw [hci, hci', pow_succ c (k + 1), pow_succ c⁻¹ (k + 1)]; ring
  exact (hPair n).1

/-! ### 3b. Two-Port Block Tensor Network Construction & `saturatedMatrixBlock` -/

/-- Two-state leg domain on `{u, v}` and singleton `PUnit` on all other legs. -/
def SatBlockDom {L : Type} [DecidableEq L] (u v : L) (l : L) : Type :=
  if l = u ∨ l = v then Fin 2 else PUnit

instance instFintypeSatBlockDom {L : Type} [DecidableEq L] (u v l : L) :
    Fintype (SatBlockDom u v l) := by
  unfold SatBlockDom; split_ifs <;> infer_instance

instance instDecEqSatBlockDom {L : Type} [DecidableEq L] (u v l : L) :
    DecidableEq (SatBlockDom u v l) := by
  unfold SatBlockDom; split_ifs <;> infer_instance

def satDomU {L : Type} [DecidableEq L] (u v : L) : SatBlockDom u v u ≃ Fin 2 :=
  Equiv.cast (by unfold SatBlockDom; simp)

def satDomV {L : Type} [DecidableEq L] (u v : L) : SatBlockDom u v v ≃ Fin 2 :=
  Equiv.cast (by unfold SatBlockDom; simp)

private lemma satBlockDom_subsingleton {L : Type} [DecidableEq L] {u v l : L}
    (hu : l ≠ u) (hv : l ≠ v) : Subsingleton (SatBlockDom u v l) := by
  unfold SatBlockDom; simp only [hu, hv, or_self, ↓reduceIte]; infer_instance

private lemma satBlockDom_nonempty {L : Type} [DecidableEq L] (u v l : L) :
    Nonempty (SatBlockDom u v l) := by
  unfold SatBlockDom; split_ifs; exact ⟨0⟩; exact ⟨PUnit.unit⟩

/-- Reference-world (`V`) matrix-block tensor family on `SatBlockDom u v`. -/
def satBlockT₂ {K E L : Type} [Field K] [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (u v : L) (carrier o : E) (c sgn : K) :
    ∀ e : E, HNTensorK K (SatBlockDom u v) (inc e) :=
  fun e y =>
    if h1 : e = carrier ∧ u ∈ inc e ∧ v ∈ inc e then
      satV c (satDomU u v (y ⟨u, h1.2.1⟩)) (satDomV u v (y ⟨v, h1.2.2⟩))
    else if h2 : e = o ∧ u ∈ inc e ∧ v ∈ inc e then
      sgn * satE11 K (satDomU u v (y ⟨u, h2.2.1⟩)) (satDomV u v (y ⟨v, h2.2.2⟩))
    else 1

/-- Flipped-world (`U`) matrix-block tensor family multiplying each site of `W` by `J_{ii} J_{jj}`. -/
def satBlockT₁ {K E L : Type} [Field K] [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (u v : L) (carrier o : E) (W : Finset E) (c sgn : K) :
    ∀ e : E, HNTensorK K (SatBlockDom u v) (inc e) :=
  fun e y =>
    (if hW : e ∈ W ∧ u ∈ inc e ∧ v ∈ inc e then
       if satDomU u v (y ⟨u, hW.2.1⟩) = satDomV u v (y ⟨v, hW.2.2⟩) then (1 : K) else -1
     else 1) *
    satBlockT₂ inc u v carrier o c sgn e y

/-- Core properties of `(satBlockT₁, satBlockT₂)` over ANY field `K`:
1. Exact agreement on every premise in `Prem`;
2. Both full scalar targets equal `sgn`;
3. `twoPortMat` on `S` equals `(satU c, satV c)` under `satDomU, satDomV`;
4. `twoPortMat` on `univ \ S` in world 2 equals `sgn • satE11 K`. -/
theorem satBlock_properties {K E L : Type} [Field K]
    [Fintype E] [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {S : Finset E} {u v : L} {o : E} {W : Finset E}
    (h : EvenOffCapOddOnScope inc Prem S u v o W)
    {carrier : E} (hcarS : carrier ∈ S) (hcarU : u ∈ inc carrier) (hcarV : v ∈ inc carrier)
    (c sgn : K) :
    (∀ p ∈ Prem,
      evalSubTNK inc (satBlockT₁ inc u v carrier o W c sgn) p.1 p.2 =
        evalSubTNK inc (satBlockT₂ inc u v carrier o c sgn) p.1 p.2) ∧
    evalFullTNK inc (satBlockT₁ inc u v carrier o W c sgn) ∅ emptyLegAssign = sgn ∧
    evalFullTNK inc (satBlockT₂ inc u v carrier o c sgn) ∅ emptyLegAssign = sgn ∧
    (twoPortMat inc S u v h.uv_ne (satBlockT₁ inc u v carrier o W c sgn)).submatrix
        (satDomU u v).symm (satDomV u v).symm = satU c ∧
    (twoPortMat inc S u v h.uv_ne (satBlockT₂ inc u v carrier o c sgn)).submatrix
        (satDomU u v).symm (satDomV u v).symm = satV c ∧
    (twoPortMat inc (Finset.univ \ S) u v h.uv_ne (satBlockT₂ inc u v carrier o c sgn)).submatrix
        (satDomU u v).symm (satDomV u v).symm = sgn • satE11 K := by
  have hCarNeO : carrier ≠ o := fun hEq => h.o_not_mem_S (hEq ▸ hcarS)
  -- Helper: pointwise sign product over any `A : Finset E`.
  have hSignProd : ∀ (A : Finset E) (iu iv : Fin 2),
      (∏ e ∈ A, if e ∈ W then (if iu = iv then (1 : K) else -1) else 1) =
        (if iu = iv then (1 : K) else -1) ^ (W ∩ A).card := by
    intro A iu iv
    rw [← Finset.prod_subset (s₁ := W ∩ A) Finset.inter_subset_right
      (fun e heA heNot => by
        have hnotW : e ∉ W := fun hW => heNot (Finset.mem_inter.mpr ⟨hW, heA⟩)
        simp [hnotW])]
    rw [Finset.prod_congr rfl (g := fun _ => if iu = iv then (1 : K) else -1)
      (fun e he => by simp [(Finset.mem_inter.mp he).1]), Finset.prod_const]
  have hFullEval : ∀ (b : Bool),
      evalFullTNK inc (if b then satBlockT₁ inc u v carrier o W c sgn else satBlockT₂ inc u v carrier o c sgn)
        ∅ emptyLegAssign = sgn := by
    intro b
    let All : Finset L := Finset.univ.biUnion inc \ ∅
    have huA : u ∈ All := Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨o, Finset.mem_univ o, h.o_has_uv.1⟩, Finset.notMem_empty u⟩
    have hvA : v ∈ All := Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨o, Finset.mem_univ o, h.o_has_uv.2⟩, Finset.notMem_empty v⟩
    let eAll : (Fin 2 × Fin 2) ≃ LegAssign (SatBlockDom u v) All :=
      { toFun := fun ⟨i, j⟩ l =>
          if hl : l.1 = u then hl.symm ▸ (satDomU u v).symm i
          else if hlv : l.1 = v then hlv.symm ▸ (satDomV u v).symm j
          else (satBlockDom_nonempty u v l.1).some
        invFun := fun w => (satDomU u v (w ⟨u, huA⟩), satDomV u v (w ⟨v, hvA⟩))
        left_inv := fun ⟨i, j⟩ => by
          ext
          · simp
          · simp [h.uv_ne.symm]
        right_inv := fun w => funext fun ⟨l, hl⟩ => by
          by_cases hlu : l = u
          · subst hlu; simp
          · by_cases hlv : l = v
            · subst hlv; simp [hlu]
            · simp only [hlu, hlv, ↓reduceDIte]
              exact (satBlockDom_subsingleton hlu hlv).elim _ _ }
    unfold evalFullTNK evalSubTNK
    rw [← Equiv.sum_comp eAll, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : Fin 2)]
    · rw [Finset.sum_eq_single (0 : Fin 2)]
      · rw [prod_coe_univ]
        rw [← Finset.prod_subset (s₁ := ({carrier, o} : Finset E)) (Finset.subset_univ _)
          (fun e _ hnot => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, satBlockT₂, hnot.1, hnot.2, false_and, ↓reduceDIte]
            · simp only [↓reduceIte, satBlockT₁, satBlockT₂, hnot.1, hnot.2, false_and, ↓reduceDIte, mul_one]
              by_cases hW : e ∈ W ∧ u ∈ inc e ∧ v ∈ inc e
              · simp only [hW, and_self, ↓reduceDIte, Finset.notMem_empty, eAll, Equiv.coe_fn_mk,
                  h.uv_ne.symm, Equiv.apply_symm_apply, ↓reduceIte]
              · simp only [hW, ↓reduceDIte])]
        rw [Finset.prod_pair hCarNeO]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, satBlockT₂,
            hcarU, hcarV, h.o_has_uv.1, h.o_has_uv.2, hCarNeO.symm, false_and, and_self,
            ↓reduceDIte, Finset.notMem_empty, eAll, Equiv.coe_fn_mk, h.uv_ne.symm,
            Equiv.apply_symm_apply]
          simp [satV, satE11]
        · simp only [↓reduceIte, satBlockT₁, satBlockT₂,
            hcarU, hcarV, h.o_has_uv.1, h.o_has_uv.2, hCarNeO.symm, false_and, and_self,
            ↓reduceDIte, Finset.notMem_empty, eAll, Equiv.coe_fn_mk, h.uv_ne.symm,
            Equiv.apply_symm_apply]
          simp [satV, satE11]
      · intro j _ hj0
        apply Finset.prod_eq_zero (Finset.mem_univ (⟨o, Finset.mem_univ o⟩ : ↥(Finset.univ : Finset E)))
        have hE0 : satE11 K 0 j = 0 := by fin_cases j; exact absurd rfl hj0; simp [satE11]
        have hT₂0 : satBlockT₂ inc u v carrier o c sgn o (fun l =>
            if hl : l.1 ∈ (∅ : Finset L) then emptyLegAssign ⟨l.1, hl⟩
            else eAll (0, j) ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨o, Finset.mem_univ o, l.2⟩, hl⟩⟩) = 0 := by
          simp only [satBlockT₂, hCarNeO.symm, false_and, h.o_has_uv.1, h.o_has_uv.2, and_self,
            ↓reduceDIte, Finset.notMem_empty, eAll, Equiv.coe_fn_mk, h.uv_ne.symm,
            Equiv.apply_symm_apply, hE0, mul_zero]
        cases b
        · exact hT₂0
        · simp only [↓reduceIte]; unfold satBlockT₁; rw [hT₂0, mul_zero]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro i _ hi0
      apply Finset.sum_eq_zero; intro j _
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨o, Finset.mem_univ o⟩ : ↥(Finset.univ : Finset E)))
      have hE0 : satE11 K i j = 0 := by fin_cases i; exact absurd rfl hi0; fin_cases j <;> simp [satE11]
      have hT₂0 : satBlockT₂ inc u v carrier o c sgn o (fun l =>
          if hl : l.1 ∈ (∅ : Finset L) then emptyLegAssign ⟨l.1, hl⟩
          else eAll (i, j) ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨o, Finset.mem_univ o, l.2⟩, hl⟩⟩) = 0 := by
        simp only [satBlockT₂, hCarNeO.symm, false_and, h.o_has_uv.1, h.o_has_uv.2, and_self,
          ↓reduceDIte, Finset.notMem_empty, eAll, Equiv.coe_fn_mk, h.uv_ne.symm,
          Equiv.apply_symm_apply, hE0, mul_zero]
      cases b
      · exact hT₂0
      · simp only [↓reduceIte]; unfold satBlockT₁; rw [hT₂0, mul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  refine ⟨?_, hFullEval true, hFullEval false, ?_, ?_, ?_⟩
  · -- 1. Premise agreement (pointwise in every uncontracted integrand!)
    intro p hp; funext x
    unfold evalSubTNK
    apply Finset.sum_congr rfl; intro w _
    let valL (l : L) (hl : l ∈ p.1.biUnion inc) : SatBlockDom u v l :=
      if hO : l ∈ p.2 then x ⟨l, hO⟩ else w ⟨l, Finset.mem_sdiff.mpr ⟨hl, hO⟩⟩
    by_cases hoA : o ∈ p.1
    · -- Cap `o ∈ p.1`: `u, v ∈ p.1.biUnion inc`!
      have huBi : u ∈ p.1.biUnion inc := Finset.mem_biUnion.mpr ⟨o, hoA, h.o_has_uv.1⟩
      have hvBi : v ∈ p.1.biUnion inc := Finset.mem_biUnion.mpr ⟨o, hoA, h.o_has_uv.2⟩
      set iu : Fin 2 := satDomU u v (valL u huBi)
      set iv : Fin 2 := satDomV u v (valL v hvBi)
      by_cases h00 : iu = 0 ∧ iv = 0
      · apply Finset.prod_congr rfl; intro e _
        unfold satBlockT₁
        have hSign1 : (if hW : e.1 ∈ W ∧ u ∈ inc e.1 ∧ v ∈ inc e.1 then
            if satDomU u v (if hO : u ∈ p.2 then x ⟨u, hO⟩ else w ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, hW.2.1⟩, hO⟩⟩) =
               satDomV u v (if hO : v ∈ p.2 then x ⟨v, hO⟩ else w ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, hW.2.2⟩, hO⟩⟩)
            then (1 : K) else -1 else 1) = 1 := by
          by_cases hW : e.1 ∈ W ∧ u ∈ inc e.1 ∧ v ∈ inc e.1
          · simp only [hW, and_self, ↓reduceDIte]
            have hEq : satDomU u v (if hO : u ∈ p.2 then x ⟨u, hO⟩ else w ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, hW.2.1⟩, hO⟩⟩) =
                satDomV u v (if hO : v ∈ p.2 then x ⟨v, hO⟩ else w ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, hW.2.2⟩, hO⟩⟩) := by
              change iu = iv; rw [h00.1, h00.2]
            simp only [hEq, ↓reduceIte]
          · simp only [hW, ↓reduceDIte]
        rw [hSign1, one_mul]
      · -- `satE11 iu iv = 0`, so BOTH products vanish at factor `o`!
        have hE0 : satE11 K iu iv = 0 := by
          have hAux : ∀ a b : Fin 2, ¬(a = 0 ∧ b = 0) → satE11 K a b = 0 := fun a b hab => by
            fin_cases a <;> fin_cases b <;> simp [satE11] at hab ⊢
          exact hAux iu iv h00
        have hT₂o : satBlockT₂ inc u v carrier o c sgn o (fun l =>
            if hO : l.1 ∈ p.2 then x ⟨l.1, hO⟩
            else w ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨o, hoA, l.2⟩, hO⟩⟩) = 0 := by
          dsimp only [satBlockT₂]
          simp only [hCarNeO.symm, false_and, ↓reduceDIte]
          simp only [h.o_has_uv.1, h.o_has_uv.2, and_self, ↓reduceDIte]
          change sgn * satE11 K iu iv = 0
          rw [hE0, mul_zero]
        have h1 : (∏ e : ↥p.1, satBlockT₁ inc u v carrier o W c sgn e.1 (fun l =>
            if hO : l.1 ∈ p.2 then x ⟨l.1, hO⟩
            else w ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, hO⟩⟩)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ (⟨o, hoA⟩ : ↥p.1)) (by unfold satBlockT₁; rw [hT₂o, mul_zero])
        have h2 : (∏ e : ↥p.1, satBlockT₂ inc u v carrier o c sgn e.1 (fun l =>
            if hO : l.1 ∈ p.2 then x ⟨l.1, hO⟩
            else w ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, hO⟩⟩)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ (⟨o, hoA⟩ : ↥p.1)) hT₂o
        rw [h1, h2]
    · -- Cap `o ∉ p.1`: even parity `|W ∩ p.1| % 2 = 0`!
      by_cases hWA : (W ∩ p.1).Nonempty
      · rcases hWA with ⟨e₀, he₀⟩
        have huBi : u ∈ p.1.biUnion inc :=
          Finset.mem_biUnion.mpr ⟨e₀, (Finset.mem_inter.mp he₀).2, (h.W_has_uv e₀ (Finset.mem_inter.mp he₀).1).1⟩
        have hvBi : v ∈ p.1.biUnion inc :=
          Finset.mem_biUnion.mpr ⟨e₀, (Finset.mem_inter.mp he₀).2, (h.W_has_uv e₀ (Finset.mem_inter.mp he₀).1).2⟩
        set iu : Fin 2 := satDomU u v (valL u huBi)
        set iv : Fin 2 := satDomV u v (valL v hvBi)
        simp only [satBlockT₁]
        rw [Finset.prod_mul_distrib]
        have hS1 : (∏ e : ↥p.1,
            (if hW : e.1 ∈ W ∧ u ∈ inc e.1 ∧ v ∈ inc e.1 then
              if satDomU u v (if hO : u ∈ p.2 then x ⟨u, hO⟩ else w ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, hW.2.1⟩, hO⟩⟩) =
                 satDomV u v (if hO : v ∈ p.2 then x ⟨v, hO⟩ else w ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, hW.2.2⟩, hO⟩⟩)
              then (1 : K) else -1 else 1)) = 1 := by
          have hEq : (∏ e : ↥p.1,
              (if hW : e.1 ∈ W ∧ u ∈ inc e.1 ∧ v ∈ inc e.1 then
                if satDomU u v (if hO : u ∈ p.2 then x ⟨u, hO⟩ else w ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, hW.2.1⟩, hO⟩⟩) =
                   satDomV u v (if hO : v ∈ p.2 then x ⟨v, hO⟩ else w ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, hW.2.2⟩, hO⟩⟩)
                then (1 : K) else -1 else 1)) =
              ∏ e : ↥p.1, if e.1 ∈ W then (if iu = iv then (1 : K) else -1) else 1 :=
            Finset.prod_congr rfl fun e _ => by
              by_cases heW : e.1 ∈ W
              · have huv := h.W_has_uv e.1 heW
                simp only [heW, huv.1, huv.2, and_self, ↓reduceDIte, ↓reduceIte]
                rfl
              · simp only [heW, false_and, ↓reduceDIte, ↓reduceIte]
          rw [hEq, Finset.prod_coe_sort p.1 (fun e => if e ∈ W then (if iu = iv then (1 : K) else -1) else 1),
              hSignProd p.1 iu iv]
          have hEven : (W ∩ p.1).card % 2 = 0 := h.even_off_cap p hp hoA
          rcases Nat.dvd_iff_mod_eq_zero.mpr hEven with ⟨k, hk⟩
          rw [hk, pow_mul]
          by_cases hEqUV : iu = iv <;> simp [hEqUV]
        rw [hS1, one_mul]
      · -- `W ∩ p.1 = ∅`: every `e ∈ p.1` has `e ∉ W`, so `T₁ = T₂` identically on `p.1`!
        apply Finset.prod_congr rfl; intro e _
        have hnotW : e.1 ∉ W := fun hW => hWA ⟨e.1, Finset.mem_inter.mpr ⟨hW, e.2⟩⟩
        unfold satBlockT₁; simp [hnotW]
  · -- 4. `twoPortMat` on `S` for world 1 equals `satU c`!
    ext i j
    simp only [Matrix.submatrix_apply, twoPortMat, Matrix.of_apply]
    have hWsub : Subsingleton (LegAssign (SatBlockDom u v) (S.biUnion inc \ {u, v})) :=
      ⟨fun w₁ w₂ => funext fun ⟨l, hl⟩ => by
        have hnot : l ∉ ({u, v} : Finset L) := (Finset.mem_sdiff.mp hl).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact (satBlockDom_subsingleton hnot.1 hnot.2).elim _ _⟩
    let w₀ : LegAssign (SatBlockDom u v) (S.biUnion inc \ {u, v}) :=
      fun l => (satBlockDom_nonempty u v l.1).some
    have huO : u ∈ ({u, v} : Finset L) := Finset.mem_insert_self u {v}
    have hvO : v ∈ ({u, v} : Finset L) := Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    unfold evalSubTNK
    rw [Finset.sum_eq_single w₀ _ (fun h' => absurd (Finset.mem_univ w₀) h')]
    · simp only [satBlockT₁]
      rw [Finset.prod_mul_distrib]
      have hSgn : (∏ e : ↥S, if hW : e.1 ∈ W ∧ u ∈ inc e.1 ∧ v ∈ inc e.1 then
          if satDomU u v (if hO : u ∈ ({u, v} : Finset L) then twoPortAssign h.uv_ne ((satDomU u v).symm i) ((satDomV u v).symm j) ⟨u, hO⟩
            else w₀ ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, hW.2.1⟩, hO⟩⟩) =
             satDomV u v (if hO : v ∈ ({u, v} : Finset L) then twoPortAssign h.uv_ne ((satDomU u v).symm i) ((satDomV u v).symm j) ⟨v, hO⟩
            else w₀ ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, hW.2.2⟩, hO⟩⟩)
          then (1 : K) else -1 else 1) = if i = j then 1 else -1 := by
        have hEq : (∏ e : ↥S, if hW : e.1 ∈ W ∧ u ∈ inc e.1 ∧ v ∈ inc e.1 then
            if satDomU u v (if hO : u ∈ ({u, v} : Finset L) then twoPortAssign h.uv_ne ((satDomU u v).symm i) ((satDomV u v).symm j) ⟨u, hO⟩
              else w₀ ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, hW.2.1⟩, hO⟩⟩) =
               satDomV u v (if hO : v ∈ ({u, v} : Finset L) then twoPortAssign h.uv_ne ((satDomU u v).symm i) ((satDomV u v).symm j) ⟨v, hO⟩
              else w₀ ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, hW.2.2⟩, hO⟩⟩)
            then (1 : K) else -1 else 1) =
            ∏ e : ↥S, if e.1 ∈ W then (if i = j then (1 : K) else -1) else 1 :=
          Finset.prod_congr rfl fun e _ => by
            by_cases heW : e.1 ∈ W
            · have huv := h.W_has_uv e.1 heW
              simp only [heW, huv.1, huv.2, and_self, huO, hvO, ↓reduceDIte, ↓reduceIte,
                twoPortAssign_u, twoPortAssign_v, Equiv.apply_symm_apply]
            · simp only [heW, false_and, ↓reduceDIte, ↓reduceIte]
        rw [hEq, Finset.prod_coe_sort S (fun e => if e ∈ W then (if i = j then (1 : K) else -1) else 1),
            hSignProd S i j]
        have hOdd : (W ∩ S).card = 2 * ((W ∩ S).card / 2) + 1 := by
          have := h.odd_on_S; omega
        rw [hOdd, pow_succ, pow_mul]
        by_cases hij : i = j <;> simp [hij]
      have hVprod : (∏ e : ↥S, satBlockT₂ inc u v carrier o c sgn e.1 (fun l =>
          if hO : l.1 ∈ ({u, v} : Finset L) then twoPortAssign h.uv_ne ((satDomU u v).symm i) ((satDomV u v).symm j) ⟨l.1, hO⟩
          else w₀ ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, hO⟩⟩)) = satV c i j := by
        rw [Finset.prod_eq_single (⟨carrier, hcarS⟩ : ↥S)]
        · simp only [satBlockT₂, hcarU, hcarV, and_self, huO, hvO, ↓reduceDIte,
            twoPortAssign_u, twoPortAssign_v, Equiv.apply_symm_apply]
        · intro e _ hne
          have hneC : e.1 ≠ carrier := fun hEq => hne (Subtype.ext hEq)
          have hneo : e.1 ≠ o := fun hEq => h.o_not_mem_S (hEq ▸ e.2)
          simp only [satBlockT₂, hneC, hneo, false_and, ↓reduceDIte]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [hSgn, hVprod]
      fin_cases i <;> fin_cases j <;> simp [satU, satJ, satV, Matrix.mul_apply, Fin.sum_univ_two]
    · intro w _ hne; exact absurd (hWsub.elim w w₀) hne
  · -- 5. `twoPortMat` on `S` for world 2 equals `satV c`!
    ext i j
    simp only [Matrix.submatrix_apply, twoPortMat, Matrix.of_apply]
    have hWsub : Subsingleton (LegAssign (SatBlockDom u v) (S.biUnion inc \ {u, v})) :=
      ⟨fun w₁ w₂ => funext fun ⟨l, hl⟩ => by
        have hnot : l ∉ ({u, v} : Finset L) := (Finset.mem_sdiff.mp hl).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact (satBlockDom_subsingleton hnot.1 hnot.2).elim _ _⟩
    let w₀ : LegAssign (SatBlockDom u v) (S.biUnion inc \ {u, v}) :=
      fun l => (satBlockDom_nonempty u v l.1).some
    have huO : u ∈ ({u, v} : Finset L) := Finset.mem_insert_self u {v}
    have hvO : v ∈ ({u, v} : Finset L) := Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    unfold evalSubTNK
    rw [Finset.sum_eq_single w₀ _ (fun h' => absurd (Finset.mem_univ w₀) h')]
    · rw [Finset.prod_eq_single (⟨carrier, hcarS⟩ : ↥S)]
      · simp only [satBlockT₂, hcarU, hcarV, and_self, huO, hvO, ↓reduceDIte,
          twoPortAssign_u, twoPortAssign_v, Equiv.apply_symm_apply]
      · intro e _ hne
        have hneC : e.1 ≠ carrier := fun hEq => hne (Subtype.ext hEq)
        have hneo : e.1 ≠ o := fun hEq => h.o_not_mem_S (hEq ▸ e.2)
        simp only [satBlockT₂, hneC, hneo, false_and, ↓reduceDIte]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro w _ hne; exact absurd (hWsub.elim w w₀) hne
  · -- 6. `twoPortMat` on `univ \ S` for world 2 equals `sgn • satE11 K`!
    ext i j
    simp only [Matrix.submatrix_apply, twoPortMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    have hWsub : Subsingleton (LegAssign (SatBlockDom u v) ((Finset.univ \ S).biUnion inc \ {u, v})) :=
      ⟨fun w₁ w₂ => funext fun ⟨l, hl⟩ => by
        have hnot : l ∉ ({u, v} : Finset L) := (Finset.mem_sdiff.mp hl).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact (satBlockDom_subsingleton hnot.1 hnot.2).elim _ _⟩
    let w₀ : LegAssign (SatBlockDom u v) ((Finset.univ \ S).biUnion inc \ {u, v}) :=
      fun l => (satBlockDom_nonempty u v l.1).some
    have hoOut : o ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ o, h.o_not_mem_S⟩
    have huO : u ∈ ({u, v} : Finset L) := Finset.mem_insert_self u {v}
    have hvO : v ∈ ({u, v} : Finset L) := Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    unfold evalSubTNK
    rw [Finset.sum_eq_single w₀ _ (fun h' => absurd (Finset.mem_univ w₀) h')]
    · rw [Finset.prod_eq_single (⟨o, hoOut⟩ : ↥(Finset.univ \ S))]
      · simp only [satBlockT₂, hCarNeO.symm, false_and, h.o_has_uv.1, h.o_has_uv.2, and_self,
          huO, hvO, ↓reduceDIte, twoPortAssign_u, twoPortAssign_v, Equiv.apply_symm_apply]
      · intro e _ hne
        have hneo : e.1 ≠ o := fun hEq => hne (Subtype.ext hEq)
        have hneC : e.1 ≠ carrier := fun hEq => (Finset.mem_sdiff.mp e.2).2 (hEq ▸ hcarS)
        simp only [satBlockT₂, hneo, hneC, false_and, ↓reduceDIte]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro w _ hne; exact absurd (hWsub.elim w w₀) hne

/-- Bundled rational two-port determinant-1 matrix block (`14c.md` §1 blueprint). -/
structure RationalTwoPortBlock {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (u v : L) where
  Dom : L → Type
  fin : ∀ l, Fintype (Dom l)
  dec : ∀ l, DecidableEq (Dom l)
  T₁ : ∀ e : E, HNTensorK ℚ Dom (inc e)
  T₂ : ∀ e : E, HNTensorK ℚ Dom (inc e)
  matU : Matrix (Fin 2) (Fin 2) ℚ
  matV : Matrix (Fin 2) (Fin 2) ℚ
  portRatio : Matrix (Fin 2) (Fin 2) ℚ
  extMat : Matrix (Fin 2) (Fin 2) ℚ
  ratio_spec : portRatio * matV = matU

attribute [instance] RationalTwoPortBlock.fin RationalTwoPortBlock.dec

def RationalTwoPortBlock.AgreesOn {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {u v : L} (blk : RationalTwoPortBlock inc u v)
    (Prem : Finset (Finset E × Finset L)) : Prop :=
  ∀ p ∈ Prem, evalSubTNK inc blk.T₁ p.1 p.2 = evalSubTNK inc blk.T₂ p.1 p.2

noncomputable def RationalTwoPortBlock.Targets {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {u v : L} (blk : RationalTwoPortBlock inc u v) : ℚ × ℚ :=
  (evalFullTNK inc blk.T₁ ∅ emptyLegAssign, evalFullTNK inc blk.T₂ ∅ emptyLegAssign)

def RationalTwoPortBlock.readout {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {u v : L} (blk : RationalTwoPortBlock inc u v) (n : ℕ) : ℚ :=
  ∑ i : Fin 2, ∑ j : Fin 2, blk.extMat i j * (blk.portRatio ^ n * blk.matV) i j

/-- **HEADLINE THEOREM 3A (`saturatedMatrixBlock`):**
Under `EvenOffCapOddOnScope inc Prem S u v o W`, for EVERY rational `c > 1`, there is an explicit
rational two-port matrix block agreeing on `Prem`, with both full targets `(1, 1)`, ratio matrix
`D = U * V⁻¹` satisfying `det D = 1` and `tr D = c + c⁻¹`, and closed-form readout
`f_c(n) = (c^n + c * (c⁻¹)^n) / (c + 1)`! -/
theorem saturatedMatrixBlock {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {S : Finset E} {u v : L} {o : E} {W : Finset E}
    (h : EvenOffCapOddOnScope inc Prem S u v o W) {c : ℚ} (hc : 1 < c) :
    ∃ blk : RationalTwoPortBlock inc u v,
      blk.AgreesOn Prem ∧
      blk.Targets = (1, 1) ∧
      blk.portRatio.det = 1 ∧
      blk.portRatio.trace = c + c⁻¹ ∧
      ∀ n : ℕ, blk.readout n = (c ^ n + c * (c⁻¹) ^ n) / (c + 1) := by
  rcases h.exists_carrier with ⟨carrier, hcarS, hcarU, hcarV⟩
  have hProps := satBlock_properties (K := ℚ) h hcarS hcarU hcarV c 1
  have hc0 : c ≠ 0 := by linarith
  have hc1 : c + 1 ≠ 0 := by linarith
  refine ⟨{
    Dom := SatBlockDom u v
    fin := fun _ => inferInstance
    dec := fun _ => inferInstance
    T₁ := satBlockT₁ inc u v carrier o W c 1
    T₂ := satBlockT₂ inc u v carrier o c 1
    matU := satU c
    matV := satV c
    portRatio := satD c
    extMat := satE11 ℚ
    ratio_spec := satD_mul_satV c },
    hProps.1, Prod.ext hProps.2.1 hProps.2.2.1, satD_det c, satD_trace hc0,
    fun n => satReadout_closed hc0 hc1 n⟩

/-! ### 3c. Four-Mode Vandermonde Annihilator & Target-Preserving Projective-Torsion No-Go -/

/-- `4 × 4` Vandermonde determinant identity over any commutative ring. -/
lemma vandermonde4_det {K : Type} [CommRing K] (a : Fin 4 → K) :
    (Matrix.of fun i j : Fin 4 => a j ^ i.val).det =
      (a 1 - a 0) * (a 2 - a 0) * (a 2 - a 1) * (a 3 - a 0) * (a 3 - a 1) * (a 3 - a 2) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
    Matrix.of_apply, pow_zero, pow_one, one_mul, mul_one, Matrix.det_fin_three,
    Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show Fin.succ (2 : Fin 3) = (3 : Fin 4) by decide,
    show (0 : Fin 4).succAbove 0 = 1 by decide,
    show (0 : Fin 4).succAbove 1 = 2 by decide,
    show (0 : Fin 4).succAbove 2 = 3 by decide,
    show (1 : Fin 4).succAbove 0 = 0 by decide,
    show (1 : Fin 4).succAbove 1 = 2 by decide,
    show (1 : Fin 4).succAbove 2 = 3 by decide,
    show (2 : Fin 4).succAbove 0 = 0 by decide,
    show (2 : Fin 4).succAbove 1 = 1 by decide,
    show (2 : Fin 4).succAbove 2 = 3 by decide,
    show (3 : Fin 4).succAbove 0 = 0 by decide,
    show (3 : Fin 4).succAbove 1 = 1 by decide,
    show (3 : Fin 4).succAbove 2 = 2 by decide,
    show (3 : Fin 4).val = 3 from rfl]
  ring

private lemma shiftPolyApply_pow {K : Type} [Field K]
    (p : Polynomial K) (a : K) (n : ℕ) :
    shiftPolyApply p (fun k => a ^ k) n = Polynomial.eval a p * a ^ n := by
  unfold shiftPolyApply
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  have hSub : p.support ⊆ Finset.range (p.natDegree + 1) := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)))
  rw [Finset.sum_subset hSub (fun i _ hi => by
    have h0 : p.coeff i = 0 := by
      by_contra hne; exact hi (Polynomial.mem_support_iff.mpr hne)
    rw [h0, zero_mul])]
  exact Finset.sum_congr rfl fun i _ => by dsimp only; rw [pow_add]; ring

private lemma shiftPolyApply_smul_seq {K : Type} [Field K]
    (p : Polynomial K) (c : K) (f : ℕ → K) (n : ℕ) :
    shiftPolyApply p (fun k => c * f k) n = c * shiftPolyApply p f n := by
  unfold shiftPolyApply
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma shiftPolyApply_finset_sum_seq {K ι : Type} [Field K]
    (p : Polynomial K) (s : Finset ι) (f : ι → ℕ → K) (n : ℕ) :
    shiftPolyApply p (fun k => ∑ i ∈ s, f i k) n = ∑ i ∈ s, shiftPolyApply p (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [shiftPolyApply]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hAdd : ∀ (g h : ℕ → K), shiftPolyApply p (fun k => g k + h k) n =
        shiftPolyApply p g n + shiftPolyApply p h n := fun g h => by
      unfold shiftPolyApply; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hAdd, ih]

/-- **Four-Mode Vandermonde Annihilator Theorem (`annihilator_append_four_modes`):**
If `p` annihilates `f`, `a : Fin 4 → K` are pairwise distinct bases with `p(a_i) ≠ 0`, `w : Fin 4 → K`
are all nonzero weights, and `q` annihilates `n ↦ f n + ∑ i : Fin 4, w i * (a i) ^ n`, then
`q(a_i) = 0` for ALL `i : Fin 4`! -/
theorem annihilator_append_four_modes {K : Type} [Field K]
    {p q : Polynomial K} {f : ℕ → K} {a w : Fin 4 → K}
    (hAnnP : PolyAnn p f) (haInj : Function.Injective a)
    (hwNe : ∀ i : Fin 4, w i ≠ 0) (hpNe : ∀ i : Fin 4, Polynomial.eval (a i) p ≠ 0)
    (hAnnQ : PolyAnn q (fun n => f n + ∑ i : Fin 4, w i * a i ^ n)) :
    ∀ i : Fin 4, Polynomial.eval (a i) q = 0 := by
  let g : ℕ → K := fun n => f n + ∑ i : Fin 4, w i * a i ^ n
  have hPQ_g : ∀ n : ℕ, shiftPolyApply (p * q) g n = 0 := fun n => by
    rw [shiftPolyApply_mul]
    have hq0 : shiftPolyApply q g = fun _ => 0 := funext hAnnQ
    rw [hq0]; simp [shiftPolyApply]
  have hPQ_f : ∀ n : ℕ, shiftPolyApply (p * q) f n = 0 := fun n => by
    rw [mul_comm, shiftPolyApply_mul]
    have hp0 : shiftPolyApply p f = fun _ => 0 := funext hAnnP
    rw [hp0]; simp [shiftPolyApply]
  let x : Fin 4 → K := fun j => w j * Polynomial.eval (a j) (p * q)
  let V : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j => a j ^ i.val
  have hVx : V.mulVec x = 0 := by
    funext i
    have h0 := hPQ_g i.val
    dsimp only [g] at h0
    have hAdd : shiftPolyApply (p * q) (fun n => f n + ∑ j : Fin 4, w j * a j ^ n) i.val =
        shiftPolyApply (p * q) f i.val +
          shiftPolyApply (p * q) (fun n => ∑ j : Fin 4, w j * a j ^ n) i.val := by
      unfold shiftPolyApply; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hAdd, hPQ_f i.val, zero_add, shiftPolyApply_finset_sum_seq] at h0
    simp only [Matrix.mulVec, dotProduct, V, Matrix.of_apply, Pi.zero_apply]
    rw [← h0]
    exact Finset.sum_congr rfl fun j _ => by
      rw [shiftPolyApply_smul_seq, shiftPolyApply_pow]; dsimp only [x]; ring
  have hVdet : V.det ≠ 0 := by
    rw [vandermonde4_det]
    have hne : ∀ i j : Fin 4, i ≠ j → a i - a j ≠ 0 := fun i j hij =>
      sub_ne_zero.mpr (fun h => hij (haInj h))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (hne 1 0 (by decide)) (hne 2 0 (by decide))) (hne 2 1 (by decide)))
      (hne 3 0 (by decide))) (hne 3 1 (by decide))) (hne 3 2 (by decide))
  have hx0 : x = 0 := by
    have h1 := congrArg (fun u => V.adjugate.mulVec u) hVx
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
    funext j
    have hj := congrFun h1 j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    exact (mul_eq_zero.mp hj).resolve_left hVdet
  intro j
  have hxj : w j * (Polynomial.eval (a j) p * Polynomial.eval (a j) q) = 0 := by
    have := congrFun hx0 j
    simpa only [x, Polynomial.eval_mul, Pi.zero_apply] using this
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hxj).resolve_left (hwNe j))).resolve_left (hpNe j)

/-- **HEADLINE THEOREM 3B (`saturated_append_four_modes_not_projectiveTorsion`):**
Over ANY characteristic-zero field `K`, given `EvenOffCapOddOnScope inc Prem S u v o W` (which can
coexist with integral span saturation and port disconnection!), connectedness, ANY base
premise-agreeing pair `(Dom, T₁, T₂)`, and ANY old readout series `f : ℕ → K` annihilated by a
nonzero polynomial `p ≠ 0`:
appending two opposite-sign determinant-1 matrix blocks (`c, b` distinct integers `≥ 2`, cap negated
in the second block) preserves ALL premises and BOTH full targets (`+ 1 - 1 = 0`), while every
annihilator `q` of the enlarged series `g n = f n + satReadout c n - satReadout b n` vanishes at all
four bases `c, c⁻¹, b, b⁻¹` — ruling out EVERY projective torsion law `D^k = λ I` (`1 ≤ k`)! -/
theorem saturated_append_four_modes_not_projectiveTorsion
    {K E L : Type} [Field K] [CharZero K]
    [Fintype E] [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {S : Finset E} {u v : L} {o : E} {W : Finset E}
    (h : EvenOffCapOddOnScope inc Prem S u v o W)
    (hAllConn : IsFactorConn inc Finset.univ)
    (hIncNE : ∀ e : E, (inc e).Nonempty)
    (hPremConn : ∀ p ∈ Prem, IsFactorConn inc p.1 ∧ p.2 ⊆ p.1.biUnion inc)
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e))
    (hPremBase : ∀ p ∈ Prem, evalSubTNK inc T₁ p.1 p.2 = evalSubTNK inc T₂ p.1 p.2)
    (f : ℕ → K) (p : Polynomial K) (hpNe : p ≠ 0) (hAnnP : PolyAnn p f) :
    ∃ (c b : K) (carrier : E),
      carrier ∈ S ∧ c ≠ 0 ∧ b ≠ 0 ∧ c ≠ b ∧
      let blk₁ := blockSum (satBlockT₁ inc u v carrier o W c 1) (satBlockT₁ inc u v carrier o W b (-1))
      let blk₂ := blockSum (satBlockT₂ inc u v carrier o c 1) (satBlockT₂ inc u v carrier o b (-1))
      let T₁' := blockSum T₁ blk₁
      let T₂' := blockSum T₂ blk₂
      let g : ℕ → K := fun n => f n + satReadout c n - satReadout b n
      (∀ p' ∈ Prem, evalSubTNK inc T₁' p'.1 p'.2 = evalSubTNK inc T₂' p'.1 p'.2) ∧
      evalFullTNK inc T₁' ∅ emptyLegAssign = evalFullTNK inc T₁ ∅ emptyLegAssign ∧
      evalFullTNK inc T₂' ∅ emptyLegAssign = evalFullTNK inc T₂ ∅ emptyLegAssign ∧
      (satD c).det = 1 ∧ (satD b).det = 1 ∧
      (∀ q : Polynomial K, PolyAnn q g →
        Polynomial.eval c q = 0 ∧ Polynomial.eval c⁻¹ q = 0 ∧
        Polynomial.eval b q = 0 ∧ Polynomial.eval b⁻¹ q = 0) ∧
      (∀ (k : ℕ) (lam : K), 1 ≤ k → ¬ PolyAnn (Polynomial.X ^ k - Polynomial.C lam) g) := by
  classical
  rcases h.exists_carrier with ⟨carrier, hcarS, hcarU, hcarV⟩
  -- Pick two distinct integers `m₁ + 2, m₂ + 2 ≥ 2` such that neither they nor their inverses lie in `p.roots`.
  let R : Finset K := p.roots.toFinset
  let M : ℕ := 2 * R.card + 2
  let val (m : ℕ) : K := ((m + 2 : ℕ) : K)
  have hValInj : Function.Injective val := fun m₁ m₂ hEq => by
    have : m₁ + 2 = m₂ + 2 := Nat.cast_injective hEq
    omega
  have hInvInj : Function.Injective (fun m => (val m)⁻¹) := fun m₁ m₂ hEq =>
    hValInj (inv_injective hEq)
  let Bad₁ : Finset ℕ := (Finset.range M).filter (fun m => val m ∈ R)
  let Bad₂ : Finset ℕ := (Finset.range M).filter (fun m => (val m)⁻¹ ∈ R)
  have hB1 : Bad₁.card ≤ R.card := by
    calc Bad₁.card = (Bad₁.image val).card := (Finset.card_image_of_injective _ hValInj).symm
      _ ≤ R.card := Finset.card_le_card fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩; exact (Finset.mem_filter.mp hm).2
  have hB2 : Bad₂.card ≤ R.card := by
    calc Bad₂.card = (Bad₂.image (fun m => (val m)⁻¹)).card := (Finset.card_image_of_injective _ hInvInj).symm
      _ ≤ R.card := Finset.card_le_card fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩; exact (Finset.mem_filter.mp hm).2
  let Good : Finset ℕ := (Finset.range M).filter (fun m => val m ∉ R ∧ (val m)⁻¹ ∉ R)
  have hGoodCard : 2 ≤ Good.card := by
    have hCov : Finset.range M ⊆ Good ∪ (Bad₁ ∪ Bad₂) := by
      intro m hm
      by_cases h1 : val m ∈ R
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, h1⟩))
      · by_cases h2 : (val m)⁻¹ ∈ R
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, h2⟩))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, h1, h2⟩)
    have hLe := Finset.card_le_card hCov
    rw [Finset.card_range] at hLe
    have hU := le_trans hLe (Finset.card_union_le Good (Bad₁ ∪ Bad₂))
    have hB := Finset.card_union_le Bad₁ Bad₂
    omega
  rcases Finset.one_lt_card.mp (show 1 < Good.card by omega) with ⟨m₁, hm₁, m₂, hm₂, hmNe⟩
  let c : K := val m₁
  let b : K := val m₂
  have hc0 : c ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb0 : b ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc1 : c + 1 ≠ 0 := by
    have : c + 1 = ((m₁ + 3 : ℕ) : K) := by dsimp only [c, val]; push_cast; ring
    rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
  have hb1 : b + 1 ≠ 0 := by
    have : b + 1 = ((m₂ + 3 : ℕ) : K) := by dsimp only [b, val]; push_cast; ring
    rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
  have hcb : c ≠ b := fun hEq => hmNe (hValInj hEq)
  have hNatGt1_ne_inv : ∀ n₁ n₂ : ℕ, 2 ≤ n₁ → 2 ≤ n₂ → ((n₁ : K) ≠ ((n₂ : K)⁻¹)) := by
    intro n₁ n₂ hn₁ hn₂ hEq
    have h1 : (n₁ : K) * (n₂ : K) = 1 := by
      rw [hEq, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
    have hNat : n₁ * n₂ = 1 := Nat.cast_injective (R := K) (by push_cast; exact h1)
    nlinarith
  have hpc : Polynomial.eval c p ≠ 0 := fun h0 =>
    (Finset.mem_filter.mp hm₁).2.1 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpNe).mpr h0))
  have hpci : Polynomial.eval c⁻¹ p ≠ 0 := fun h0 =>
    (Finset.mem_filter.mp hm₁).2.2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpNe).mpr h0))
  have hpb : Polynomial.eval b p ≠ 0 := fun h0 =>
    (Finset.mem_filter.mp hm₂).2.1 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpNe).mpr h0))
  have hpbi : Polynomial.eval b⁻¹ p ≠ 0 := fun h0 =>
    (Finset.mem_filter.mp hm₂).2.2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpNe).mpr h0))
  have hCprops := satBlock_properties (K := K) h hcarS hcarU hcarV c 1
  have hBprops := satBlock_properties (K := K) h hcarS hcarU hcarV b (-1)
  let blk₁ := blockSum (satBlockT₁ inc u v carrier o W c 1) (satBlockT₁ inc u v carrier o W b (-1))
  let blk₂ := blockSum (satBlockT₂ inc u v carrier o c 1) (satBlockT₂ inc u v carrier o b (-1))
  have hBlkPrem : ∀ p' ∈ Prem, evalSubTNK inc blk₁ p'.1 p'.2 = evalSubTNK inc blk₂ p'.1 p'.2 :=
    fun p' hp' => blockSum_preserves_prem inc _ _ _ _ (hPremConn p' hp').1
      (fun e _ => hIncNE e) (hPremConn p' hp').2 (hCprops.1 p' hp') (hBprops.1 p' hp')
  have hBlkFull₁ : evalFullTNK inc blk₁ ∅ emptyLegAssign = 0 := by
    unfold evalFullTNK blk₁
    rw [(connected_contract_blockSum inc _ _ Finset.univ hAllConn (fun e _ => hIncNE e)).1]
    change evalFullTNK inc (satBlockT₁ inc u v carrier o W c 1) ∅ emptyLegAssign +
      evalFullTNK inc (satBlockT₁ inc u v carrier o W b (-1)) ∅ emptyLegAssign = 0
    rw [hCprops.2.1, hBprops.2.1, add_neg_cancel]
  have hBlkFull₂ : evalFullTNK inc blk₂ ∅ emptyLegAssign = 0 := by
    unfold evalFullTNK blk₂
    rw [(connected_contract_blockSum inc _ _ Finset.univ hAllConn (fun e _ => hIncNE e)).1]
    change evalFullTNK inc (satBlockT₂ inc u v carrier o c 1) ∅ emptyLegAssign +
      evalFullTNK inc (satBlockT₂ inc u v carrier o b (-1)) ∅ emptyLegAssign = 0
    rw [hCprops.2.2.1, hBprops.2.2.1, add_neg_cancel]
  -- Four-mode decomposition of `g n = f n + satReadout c n - satReadout b n`!
  let bases : Fin 4 → K := ![c, c⁻¹, b, b⁻¹]
  let wts : Fin 4 → K := ![(c + 1)⁻¹, c * (c + 1)⁻¹, -(b + 1)⁻¹, -(b * (b + 1)⁻¹)]
  have hBasesInj : Function.Injective bases := by
    intro i j hEq
    fin_cases i <;> fin_cases j <;> simp [bases] at hEq ⊢
    · exact absurd hEq (hNatGt1_ne_inv (m₁ + 2) (m₁ + 2) (by omega) (by omega))
    · exact absurd hEq hcb
    · exact absurd hEq (hNatGt1_ne_inv (m₁ + 2) (m₂ + 2) (by omega) (by omega))
    · exact absurd hEq.symm (hNatGt1_ne_inv (m₁ + 2) (m₁ + 2) (by omega) (by omega))
    · exact absurd hEq.symm (hNatGt1_ne_inv (m₂ + 2) (m₁ + 2) (by omega) (by omega))
    · exact absurd hEq hcb
    · exact absurd hEq.symm hcb
    · exact absurd hEq (hNatGt1_ne_inv (m₂ + 2) (m₁ + 2) (by omega) (by omega))
    · exact absurd hEq (hNatGt1_ne_inv (m₂ + 2) (m₂ + 2) (by omega) (by omega))
    · exact absurd hEq.symm (hNatGt1_ne_inv (m₁ + 2) (m₂ + 2) (by omega) (by omega))
    · exact absurd hEq.symm hcb
    · exact absurd hEq.symm (hNatGt1_ne_inv (m₂ + 2) (m₂ + 2) (by omega) (by omega))
  have hWtsNe : ∀ i : Fin 4, wts i ≠ 0 := by
    intro i; fin_cases i <;> simp [wts, hc0, hb0, hc1, hb1]
  have hPBaseNe : ∀ i : Fin 4, Polynomial.eval (bases i) p ≠ 0 := by
    intro i; fin_cases i <;> simp [bases, hpc, hpci, hpb, hpbi]
  have hGeq : ∀ n : ℕ, f n + satReadout c n - satReadout b n = f n + ∑ i : Fin 4, wts i * bases i ^ n := by
    intro n
    rw [satReadout_closed hc0 hc1 n, satReadout_closed hb0 hb1 n, Fin.sum_univ_four]
    simp only [wts, bases, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hc1, hb1]; ring
  have hFourRoots : ∀ q : Polynomial K,
      PolyAnn q (fun n => f n + satReadout c n - satReadout b n) →
      Polynomial.eval c q = 0 ∧ Polynomial.eval c⁻¹ q = 0 ∧
      Polynomial.eval b q = 0 ∧ Polynomial.eval b⁻¹ q = 0 := by
    intro q hAnnQ
    have hAnnQ' : PolyAnn q (fun n => f n + ∑ i : Fin 4, wts i * bases i ^ n) := by
      intro n; simpa only [← hGeq] using hAnnQ n
    have hall := annihilator_append_four_modes hAnnP hBasesInj hWtsNe hPBaseNe hAnnQ'
    exact ⟨hall 0, hall 1, hall 2, hall 3⟩
  refine ⟨c, b, carrier, hcarS, hc0, hb0, hcb, ?_, ?_, ?_, satD_det c, satD_det b, hFourRoots, ?_⟩
  · intro p' hp'
    exact blockSum_preserves_prem inc _ _ _ _ (hPremConn p' hp').1
      (fun e _ => hIncNE e) (hPremConn p' hp').2 (hPremBase p' hp') (hBlkPrem p' hp')
  · unfold evalFullTNK
    rw [(connected_contract_blockSum inc _ _ Finset.univ hAllConn (fun e _ => hIncNE e)).1]
    change evalFullTNK inc T₁ ∅ emptyLegAssign + evalFullTNK inc blk₁ ∅ emptyLegAssign =
      evalFullTNK inc T₁ ∅ emptyLegAssign
    rw [hBlkFull₁, add_zero]
  · unfold evalFullTNK
    rw [(connected_contract_blockSum inc _ _ Finset.univ hAllConn (fun e _ => hIncNE e)).1]
    change evalFullTNK inc T₂ ∅ emptyLegAssign + evalFullTNK inc blk₂ ∅ emptyLegAssign =
      evalFullTNK inc T₂ ∅ emptyLegAssign
    rw [hBlkFull₂, add_zero]
  · intro k lam hk hAnnTors
    rcases hFourRoots _ hAnnTors with ⟨h1, h2, _, _⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h1 h2
    have hcPow : c ^ k = lam := sub_eq_zero.mp h1
    have hciPow : (c⁻¹) ^ k = lam := sub_eq_zero.mp h2
    have h2k : c ^ (2 * k) = 1 := by
      calc c ^ (2 * k) = c ^ k * c ^ k := by rw [two_mul, pow_add]
        _ = c ^ k * (c⁻¹) ^ k := by rw [hcPow, ← hciPow]
        _ = (c * c⁻¹) ^ k := (mul_pow c c⁻¹ k).symm
        _ = 1 := by rw [mul_inv_cancel₀ hc0, one_pow]
    have hNatPow : (m₁ + 2) ^ (2 * k) = 1 :=
      Nat.cast_injective (R := K) (by dsimp only [c, val] at h2k; push_cast at h2k ⊢; exact h2k)
    have hGe2 : 2 ^ (2 * k) ≤ (m₁ + 2) ^ (2 * k) := Nat.pow_le_pow_left (by omega) (2 * k)
    have h2Ge2 : 2 ≤ 2 ^ (2 * k) := by
      have : 2 ^ 1 ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    omega

/-! ### 3d. Concrete 4-Factor Integrally Saturated Port-Disconnecting Witness (`14c.md` §1) -/

/-- Concrete 4-factor hypergraph (`0 = F₁, 1 = F₂, 2 = F₃, 3 = O`; ports `0 = u, 1 = v`). -/
def sat4Inc : Fin 4 → Finset (Fin 2) := fun _ => {0, 1}

/-- The 4 premises `{F₁, F₂}, {F₁, F₃}, {F₂, F₃}, {O}` with boundary `{u, v}`. -/
def sat4Prem : Finset (Finset (Fin 4) × Finset (Fin 2)) :=
  {({0, 1}, {0, 1}), ({0, 2}, {0, 1}), ({1, 2}, {0, 1}), ({3}, {0, 1})}

/-- All-nonzero exterior cap `O_cap(c) = [[a, -t], [1, a]]` with `a = 1 / (2 + t)` (`14c.md` §1). -/
def sat4AllNonzeroCap (c : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  let t := satT c
  let a := (2 + t)⁻¹
  !![a, -t; 1, a]

/-- **HEADLINE THEOREM 3C (`saturated4_portDisconn_witness`):**
The concrete 4-factor witness `(sat4Inc, sat4Prem)` simultaneously exhibits:
1. `EvenOffCapOddOnScope sat4Inc sat4Prem {0, 1, 2} 0 1 3 {0, 1, 2}`;
2. Integral span saturation (`1_S = 1_univ - 1_O`) AND rational saturation (`2 · 1_S = ∑ pairs`);
3. Port disconnection (`(S.biUnion sat4Inc) \ {0, 1} = ∅`);
4. Pre-existing scalar twin with full targets `-1 ≠ +1` agreeing on all 4 premises;
5. All-nonzero positive-determinant exterior cap `sat4AllNonzeroCap c` having entrywise inner
   product `1` with both `satU c` and `satV c` for every rational `c > 1`;
6. Exact `4 × 4` Hankel determinant `625 / 1944 ≠ 0` at `c = 2, b = 3` (with `null 0 = 0`,
   `null 1 = 0`, `null 2 = -5 / 6`)! -/
theorem saturated4_portDisconn_witness :
    EvenOffCapOddOnScope sat4Inc sat4Prem {0, 1, 2} 0 1 3 {0, 1, 2} ∧
    (∀ e : Fin 4, indZ4 {0, 1, 2} e = indZ4 Finset.univ e - indZ4 {3} e) ∧
    (∀ e : Fin 4, 2 * indZ4 {0, 1, 2} e = indZ4 {0, 1} e + indZ4 {0, 2} e + indZ4 {1, 2} e) ∧
    (({0, 1, 2} : Finset (Fin 4)).biUnion sat4Inc) \ {0, 1} = ∅ ∧
    (∃ (T₁ T₂ : ∀ e : Fin 4, HNTensorK ℚ (fun _ : Fin 2 => PUnit) (sat4Inc e)),
      (∀ p ∈ sat4Prem, evalSubTNK sat4Inc T₁ p.1 p.2 = evalSubTNK sat4Inc T₂ p.1 p.2) ∧
      evalFullTNK sat4Inc T₁ ∅ emptyLegAssign = -1 ∧
      evalFullTNK sat4Inc T₂ ∅ emptyLegAssign = 1) ∧
    (∀ c : ℚ, 1 < c →
      (∀ i j : Fin 2, sat4AllNonzeroCap c i j ≠ 0) ∧
      0 < (sat4AllNonzeroCap c).det ∧
      (∑ i : Fin 2, ∑ j : Fin 2, sat4AllNonzeroCap c i j * satV c i j) = 1 ∧
      (∑ i : Fin 2, ∑ j : Fin 2, sat4AllNonzeroCap c i j * satU c i j) = 1) ∧
    (let null : ℕ → ℚ := fun n => satReadout (2 : ℚ) n - satReadout (3 : ℚ) n
     let H₄ : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of fun i j => null (i.val + j.val)
     null 0 = 0 ∧ null 1 = 0 ∧ null 2 = -(5 : ℚ) / 6 ∧ H₄.det = (625 : ℚ) / 1944 ∧ H₄.det ≠ 0) := by
  refine ⟨?_, ?_, ?_, by decide, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, ⟨by decide, by decide⟩, ⟨0, by decide, by decide, by decide⟩,
      fun e _ => ⟨by simp [sat4Inc], by simp [sat4Inc]⟩, by decide, ?_⟩
    intro p hp ho
    simp only [sat4Prem, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · exact absurd (by decide) ho
  · intro e; fin_cases e <;> decide
  · intro e; fin_cases e <;> decide
  · refine ⟨fun e _ => if e = 3 then (1 : ℚ) else -1, fun _ _ => (1 : ℚ), ?_, ?_, ?_⟩
    · intro p hp; funext x
      rw [evalSubTNK_dim1_unit, evalSubTNK_dim1_unit, Finset.prod_const_one]
      simp only [sat4Prem, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · rw [Finset.prod_pair (by decide)]; norm_num
      · rw [Finset.prod_pair (by decide)]; norm_num
      · rw [Finset.prod_pair (by decide)]; norm_num
      · rw [Finset.prod_singleton]; norm_num
    · unfold evalFullTNK
      rw [evalSubTNK_dim1_unit, Fin.prod_univ_four]; norm_num
    · unfold evalFullTNK
      rw [evalSubTNK_dim1_unit, Finset.prod_const_one]
  · intro c hc
    have hc0 : c ≠ 0 := by linarith
    have htPos : 0 < satT c := by
      dsimp only [satT]
      have h1 : 0 < (c - 1) ^ 2 / (4 * c) := div_pos (sq_pos_of_ne_zero (by linarith)) (by linarith)
      have hEq : (c + c⁻¹ - 2) / 4 = (c - 1) ^ 2 / (4 * c) := by field_simp [hc0]; ring
      rwa [hEq]
    have h2tPos : 0 < 2 + satT c := by linarith
    have h2tNe : 2 + satT c ≠ 0 := ne_of_gt h2tPos
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [sat4AllNonzeroCap, h2tNe, ne_of_gt htPos]
    · rw [Matrix.det_fin_two]
      simp only [sat4AllNonzeroCap, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hsq : 0 ≤ (2 + satT c)⁻¹ * (2 + satT c)⁻¹ := mul_self_nonneg _
      linarith
    · simp only [Fin.sum_univ_two, sat4AllNonzeroCap, satV, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [h2tNe]; ring
    · simp only [Fin.sum_univ_two, sat4AllNonzeroCap, satU, satJ, satV, Matrix.mul_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      field_simp [h2tNe]; ring
  · intro null H₄
    have hVal : ∀ n : ℕ, null n =
        ((2 : ℚ) ^ n + 2 * (2⁻¹ : ℚ) ^ n) / 3 - ((3 : ℚ) ^ n + 3 * (3⁻¹ : ℚ) ^ n) / 4 := fun n => by
      dsimp only [null]
      rw [satReadout_closed (c := (2 : ℚ)) (by norm_num) (by norm_num) n,
          satReadout_closed (c := (3 : ℚ)) (by norm_num) (by norm_num) n]
      norm_num
    have h0 : null 0 = 0 := by rw [hVal 0]; norm_num
    have h1 : null 1 = 0 := by rw [hVal 1]; norm_num
    have h2 : null 2 = -(5 : ℚ) / 6 := by rw [hVal 2]; norm_num
    have h3 : null 3 = -(145 : ℚ) / 36 := by rw [hVal 3]; norm_num
    have h4 : null 4 = -(3215 : ℚ) / 216 := by rw [hVal 4]; norm_num
    have h5 : null 5 = -(64885 : ℚ) / 1296 := by rw [hVal 5]; norm_num
    have h6 : null 6 = -(1251215 : ℚ) / 7776 := by rw [hVal 6]; norm_num
    have hDet : H₄.det = (625 : ℚ) / 1944 := by
      rw [Matrix.det_succ_row_zero]
      simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, H₄,
        Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        show Fin.succ (2 : Fin 3) = (3 : Fin 4) by decide,
        show (0 : Fin 4).succAbove 0 = 1 by decide,
        show (0 : Fin 4).succAbove 1 = 2 by decide,
        show (0 : Fin 4).succAbove 2 = 3 by decide,
        show (1 : Fin 4).succAbove 0 = 0 by decide,
        show (1 : Fin 4).succAbove 1 = 2 by decide,
        show (1 : Fin 4).succAbove 2 = 3 by decide,
        show (2 : Fin 4).succAbove 0 = 0 by decide,
        show (2 : Fin 4).succAbove 1 = 1 by decide,
        show (2 : Fin 4).succAbove 2 = 3 by decide,
        show (3 : Fin 4).succAbove 0 = 0 by decide,
        show (3 : Fin 4).succAbove 1 = 1 by decide,
        show (3 : Fin 4).succAbove 2 = 2 by decide,
        show (3 : Fin 4).val = 3 from rfl,
        Nat.reduceAdd, zero_add, add_zero,
        h0, h1, h2, h3, h4, h5, h6]
      norm_num
    exact ⟨h0, h1, h2, hDet, by rw [hDet]; norm_num⟩

end Part3SaturatedDetOneNoGo


/-! ==========================================================================
## Part 4 — Free-Edge Width Elimination, Path-3 Kronecker Obstruction,
##          Long-Arm Separate-Hub Double-Coset Criterion, & `Free × ℤ^r` Separation
========================================================================== -/

section Part4FreeEdgeAndLongArms

/-! ### 4a. Free-Edge / Dumbbell Bridge Width Elimination (`freeEdge_twin_iff`, `freeEdge_width_le`) -/

/-- Fixed exterior data around a degree-2 leg `l` incident to precisely two distinct sites `h ≠ k`.
`TExt false` is world 0 and `TExt true` is world 1. -/
structure FixedExterior (K : Type) [Field K] {E L : Type}
    [DecidableEq E] [DecidableEq L] (inc : E → Finset L) (h k : E) (l : L) where
  DomExt : L → Type
  finExt : ∀ l', Fintype (DomExt l')
  decExt : ∀ l', DecidableEq (DomExt l')
  TExt : Bool → ∀ e : E, e ≠ h → e ≠ k → HNTensorK K DomExt (inc e)

attribute [instance] FixedExterior.finExt FixedExterior.decExt

section FreeEdgeCore

variable {K E L : Type} [Field K]
variable [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
variable {inc : E → Finset L} {h k : E} {l : L}

/-- One-slice paired index at `h` (`Bool ×` other legs of `h`). -/
abbrev HSlice (ex : FixedExterior K inc h k l) : Type :=
  Bool × LegAssign ex.DomExt (inc h \ {l})

/-- One-slice paired index at `k` (`Bool ×` other legs of `k`). -/
abbrev KSlice (ex : FixedExterior K inc h k l) : Type :=
  Bool × LegAssign ex.DomExt (inc k \ {l})

omit [Fintype L] in
private lemma l_mem_inc_endpoints (he : Finset.univ.filter (fun e : E => l ∈ inc e) = {h, k}) :
    l ∈ inc h ∧ l ∈ inc k ∧ ∀ e : E, l ∈ inc e → e = h ∨ e = k := by
  have hh : h ∈ Finset.univ.filter (fun e : E => l ∈ inc e) := by rw [he]; simp
  have hk' : k ∈ Finset.univ.filter (fun e : E => l ∈ inc e) := by rw [he]; simp
  refine ⟨(Finset.mem_filter.mp hh).2, (Finset.mem_filter.mp hk').2, fun e hle => ?_⟩
  have hm : e ∈ ({h, k} : Finset E) := he ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ e, hle⟩
  simpa using hm

/-- Assemble full hypergraph tensors on `UpdateOneDom ex.DomExt l (Fin d)` from `d` slice pairs
`(u, v)` at `h, k` and the fixed exterior `ex.TExt`. -/
def FixedExterior.assemble (ex : FixedExterior K inc h k l) (hk : h ≠ k)
    (he : Finset.univ.filter (fun e : E => l ∈ inc e) = {h, k})
    (d : ℕ) (u : Fin d → HSlice ex → K) (v : Fin d → KSlice ex → K) (b : Bool) :
    ∀ e : E, HNTensorK K (UpdateOneDom ex.DomExt l (Fin d)) (inc e) :=
  let hEnd := l_mem_inc_endpoints he
  fun e y =>
    if heh : e = h then
      let i : Fin d := updateOneDomSelf ex.DomExt l (Fin d) (y ⟨l, heh ▸ hEnd.1⟩)
      let yh : LegAssign ex.DomExt (inc h \ {l}) := fun l' =>
        updateOneDomNe ex.DomExt (Fin d) (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp l'.2).2)
          (y ⟨l'.1, heh ▸ (Finset.mem_sdiff.mp l'.2).1⟩)
      u i (b, yh)
    else if hek : e = k then
      let i : Fin d := updateOneDomSelf ex.DomExt l (Fin d) (y ⟨l, hek ▸ hEnd.2.1⟩)
      let yk : LegAssign ex.DomExt (inc k \ {l}) := fun l' =>
        updateOneDomNe ex.DomExt (Fin d) (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp l'.2).2)
          (y ⟨l'.1, hek ▸ (Finset.mem_sdiff.mp l'.2).1⟩)
      v i (b, yk)
    else
      ex.TExt b e heh hek fun l' =>
        updateOneDomNe ex.DomExt (Fin d)
          (fun (hEq : l'.1 = l) => (hEnd.2.2 e (hEq ▸ l'.2)).elim heh hek) (y l')

/-- Existence of a separating twin of width `d` on leg `l` extending the fixed exterior `ex`. -/
def FixedExterior.TwinAtWidth (ex : FixedExterior K inc h k l) (hk : h ≠ k)
    (he : Finset.univ.filter (fun e : E => l ∈ inc e) = {h, k})
    (Prem : Finset (Finset E × Finset L)) (d : ℕ) : Prop :=
  ∃ (u : Fin d → HSlice ex → K) (v : Fin d → KSlice ex → K),
    (∀ p ∈ Prem,
      evalSubTNK inc (ex.assemble hk he d u v false) p.1 p.2 =
        evalSubTNK inc (ex.assemble hk he d u v true) p.1 p.2) ∧
    evalFullTNK inc (ex.assemble hk he d u v false) ∅ ≠
      evalFullTNK inc (ex.assemble hk he d u v true) ∅

/-- Neutral contraction of a scope `A` containing neither `h` nor `k` (depends only on `ex`). -/
noncomputable def FixedExterior.evalNeutral (ex : FixedExterior K inc h k l)
    (A : Finset E) (O : Finset L) (hnh : h ∉ A) (hnk : k ∉ A) (b : Bool)
    (x : LegAssign ex.DomExt O) : K :=
  ∑ w : LegAssign ex.DomExt (A.biUnion inc \ O),
    ∏ e : ↥A, ex.TExt b e.1 (fun hEq => hnh (hEq ▸ e.2)) (fun hEq => hnk (hEq ▸ e.2)) fun l' =>
      if hO : l'.1 ∈ O then x ⟨l'.1, hO⟩
      else w ⟨l'.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l'.2⟩, hO⟩⟩

/-- All neutral premises (containing neither `h` nor `k`) agree in the fixed exterior. -/
def FixedExterior.NeutralInputsAgree (ex : FixedExterior K inc h k l)
    (Prem : Finset (Finset E × Finset L)) : Prop :=
  ∀ p ∈ Prem, ∀ (hnh : h ∉ p.1) (hnk : k ∉ p.1),
    ex.evalNeutral p.1 p.2 hnh hnk false = ex.evalNeutral p.1 p.2 hnh hnk true

/-- Exterior linear coefficient on an `h`-only scope `A` (`h ∈ A, k ∉ A`) at boundary `xExt`
on `O \ {l}` and slice coordinate `(b, yh) : HSlice ex`. -/
noncomputable def FixedExterior.hOnlyCoeff (ex : FixedExterior K inc h k l)
    (he : Finset.univ.filter (fun e : E => l ∈ inc e) = {h, k})
    (A : Finset E) (O : Finset L) (hhA : h ∈ A) (hnk : k ∉ A)
    (xExt : LegAssign ex.DomExt (O \ {l})) (s : HSlice ex) : K :=
  (if s.1 then (-1 : K) else 1) *
    ∑ w : LegAssign ex.DomExt (A.biUnion inc \ O),
      if ∀ l' : ↥(inc h \ {l}),
          (if hO : l'.1 ∈ O then xExt ⟨l'.1, Finset.mem_sdiff.mpr ⟨hO, (Finset.mem_sdiff.mp l'.2).2⟩⟩
           else w ⟨l'.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨h, hhA, (Finset.mem_sdiff.mp l'.2).1⟩, hO⟩⟩) =
          s.2 l'
      then ∏ e : ↥(A.erase h),
        ex.TExt s.1 e.1 (Finset.mem_erase.mp e.2).1 (fun hEq => hnk (hEq ▸ (Finset.mem_erase.mp e.2).2)) fun l' =>
          if hO : l'.1 ∈ O then xExt ⟨l'.1, Finset.mem_sdiff.mpr ⟨hO, fun hEq =>
            ((l_mem_inc_endpoints he).2.2 e.1 ((Finset.mem_singleton.mp hEq) ▸ l'.2)).elim
              (Finset.mem_erase.mp e.2).1 (fun hK => hnk (hK ▸ (Finset.mem_erase.mp e.2).2))⟩⟩
          else w ⟨l'.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, (Finset.mem_erase.mp e.2).2, l'.2⟩, hO⟩⟩
      else 0

/-- Exterior linear coefficient on a `k`-only scope `A` (`k ∈ A, h ∉ A`) at boundary `xExt`
on `O \ {l}` and slice coordinate `(b, yk) : KSlice ex`. -/
noncomputable def FixedExterior.kOnlyCoeff (ex : FixedExterior K inc h k l)
    (he : Finset.univ.filter (fun e : E => l ∈ inc e) = {h, k})
    (A : Finset E) (O : Finset L) (hkA : k ∈ A) (hnh : h ∉ A)
    (xExt : LegAssign ex.DomExt (O \ {l})) (s : KSlice ex) : K :=
  (if s.1 then (-1 : K) else 1) *
    ∑ w : LegAssign ex.DomExt (A.biUnion inc \ O),
      if ∀ l' : ↥(inc k \ {l}),
          (if hO : l'.1 ∈ O then xExt ⟨l'.1, Finset.mem_sdiff.mpr ⟨hO, (Finset.mem_sdiff.mp l'.2).2⟩⟩
           else w ⟨l'.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨k, hkA, (Finset.mem_sdiff.mp l'.2).1⟩, hO⟩⟩) =
          s.2 l'
      then ∏ e : ↥(A.erase k),
        ex.TExt s.1 e.1 (fun hEq => hnh (hEq ▸ (Finset.mem_erase.mp e.2).2)) (Finset.mem_erase.mp e.2).1 fun l' =>
          if hO : l'.1 ∈ O then xExt ⟨l'.1, Finset.mem_sdiff.mpr ⟨hO, fun hEq =>
            ((l_mem_inc_endpoints he).2.2 e.1 ((Finset.mem_singleton.mp hEq) ▸ l'.2)).elim
              (fun hH => hnh (hH ▸ (Finset.mem_erase.mp e.2).2)) (Finset.mem_erase.mp e.2).1⟩⟩
          else w ⟨l'.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, (Finset.mem_erase.mp e.2).2, l'.2⟩, hO⟩⟩
      else 0

/-- Bilinear exterior kernel on a both-endpoint scope `A` (`h ∈ A, k ∈ A, l ∉ O`) at boundary `x`
on `O`: residual `world 0 - world 1` per single slice pair `(sh, sk) : HSlice ex × KSlice ex`. -/
noncomputable def FixedExterior.bothKernel (ex : FixedExterior K inc h k l)
    (he : Finset.univ.filter (fun e : E => l ∈ inc e) = {h, k})
    (A : Finset E) (O : Finset L) (hhA : h ∈ A) (hkA : k ∈ A)
    (x : LegAssign ex.DomExt O) (sh : HSlice ex) (sk : KSlice ex) : K :=
  if sh.1 = sk.1 then
    (if sh.1 then (-1 : K) else 1) *
      ∑ w : LegAssign ex.DomExt ((A.biUnion inc \ O) \ {l}),
        if (∀ l' : ↥(inc h \ {l}),
              (if hO : l'.1 ∈ O then x ⟨l'.1, hO⟩
               else w ⟨l'.1, Finset.mem_sdiff.mpr
                 ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨h, hhA, (Finset.mem_sdiff.mp l'.2).1⟩, hO⟩,
                  (Finset.mem_sdiff.mp l'.2).2⟩⟩) = sh.2 l') ∧
           (∀ l' : ↥(inc k \ {l}),
              (if hO : l'.1 ∈ O then x ⟨l'.1, hO⟩
               else w ⟨l'.1, Finset.mem_sdiff.mpr
                 ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨k, hkA, (Finset.mem_sdiff.mp l'.2).1⟩, hO⟩,
                  (Finset.mem_sdiff.mp l'.2).2⟩⟩) = sk.2 l')
        then ∏ e : ↥((A.erase h).erase k),
          ex.TExt sh.1 e.1 (Finset.mem_erase.mp (Finset.mem_erase.mp e.2).2).1
            (Finset.mem_erase.mp e.2).1 fun l' =>
              if hO : l'.1 ∈ O then x ⟨l'.1, hO⟩
              else w ⟨l'.1, Finset.mem_sdiff.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
                    ⟨e.1, (Finset.mem_erase.mp (Finset.mem_erase.mp e.2).2).2, l'.2⟩, hO⟩,
                 fun hEq => ((l_mem_inc_endpoints he).2.2 e.1 ((Finset.mem_singleton.mp hEq) ▸ l'.2)).elim
                   (Finset.mem_erase.mp (Finset.mem_erase.mp e.2).2).1 (Finset.mem_erase.mp e.2).1⟩⟩
        else 0
  else 0

/-- Linear subspace `V_H ⊆ (HSlice ex → K)` of one-slice pairs at `h` satisfying all `h`-only premises. -/
noncomputable def FixedExterior.hSubspace (ex : FixedExterior K inc h k l)
    (he : Finset.univ.filter (fun e : E => l ∈ inc e) = {h, k})
    (Prem : Finset (Finset E × Finset L)) : Submodule K (HSlice ex → K) where
  carrier := { u | ∀ p ∈ Prem, ∀ (hhA : h ∈ p.1) (hnk : k ∉ p.1)
    (xExt : LegAssign ex.DomExt (p.2 \ {l})),
    (∑ s : HSlice ex, ex.hOnlyCoeff he p.1 p.2 hhA hnk xExt s * u s) = 0 }
  zero_mem' := fun _ _ _ _ _ => by simp
  add_mem' := fun ha hb p hp hhA hnk xExt => by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha p hp hhA hnk xExt,
      hb p hp hhA hnk xExt, add_zero]
  smul_mem' := fun c u ha p hp hhA hnk xExt => by
    have hEq : (∑ s : HSlice ex, ex.hOnlyCoeff he p.1 p.2 hhA hnk xExt s * (c • u) s) =
        c * ∑ s : HSlice ex, ex.hOnlyCoeff he p.1 p.2 hhA hnk xExt s * u s := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp [smul_eq_mul]; ring
    rw [hEq, ha p hp hhA hnk xExt, mul_zero]

/-- Linear subspace `V_K ⊆ (KSlice ex → K)` of one-slice pairs at `k` satisfying all `k`-only premises. -/
noncomputable def FixedExterior.kSubspace (ex : FixedExterior K inc h k l)
    (he : Finset.univ.filter (fun e : E => l ∈ inc e) = {h, k})
    (Prem : Finset (Finset E × Finset L)) : Submodule K (KSlice ex → K) where
  carrier := { v | ∀ p ∈ Prem, ∀ (hkA : k ∈ p.1) (hnh : h ∉ p.1)
    (xExt : LegAssign ex.DomExt (p.2 \ {l})),
    (∑ s : KSlice ex, ex.kOnlyCoeff he p.1 p.2 hkA hnh xExt s * v s) = 0 }
  zero_mem' := fun _ _ _ _ _ => by simp
  add_mem' := fun ha hb p hp hkA hnh xExt => by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha p hp hkA hnh xExt,
      hb p hp hkA hnh xExt, add_zero]
  smul_mem' := fun c v ha p hp hkA hnh xExt => by
    have hEq : (∑ s : KSlice ex, ex.kOnlyCoeff he p.1 p.2 hkA hnh xExt s * (c • v) s) =
        c * ∑ s : KSlice ex, ex.kOnlyCoeff he p.1 p.2 hkA hnh xExt s * v s := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp [smul_eq_mul]; ring
    rw [hEq, ha p hp hkA hnh xExt, mul_zero]

/-- Dimension of `V_H`. -/
noncomputable def FixedExterior.rH (ex : FixedExterior K inc h k l)
    (he : Finset.univ.filter (fun e : E => l ∈ inc e) = {h, k})
    (Prem : Finset (Finset E × Finset L)) : ℕ :=
  Module.finrank K (ex.hSubspace he Prem)

/-- Dimension of `V_K`. -/
noncomputable def FixedExterior.rK (ex : FixedExterior K inc h k l)
    (he : Finset.univ.filter (fun e : E => l ∈ inc e) = {h, k})
    (Prem : Finset (Finset E × Finset L)) : ℕ :=
  Module.finrank K (ex.kSubspace he Prem)

/-- Canonical `Fin rH`-basis of `V_H`. -/
noncomputable def FixedExterior.basisH (ex : FixedExterior K inc h k l)
    (he : Finset.univ.filter (fun e : E => l ∈ inc e) = {h, k})
    (Prem : Finset (Finset E × Finset L)) :
    Module.Basis (Fin (ex.rH he Prem)) K (ex.hSubspace he Prem) :=
  Module.finBasis K (ex.hSubspace he Prem)

/-- Canonical `Fin rK`-basis of `V_K`. -/
noncomputable def FixedExterior.basisK (ex : FixedExterior K inc h k l)
    (he : Finset.univ.filter (fun e : E => l ∈ inc e) = {h, k})
    (Prem : Finset (Finset E × Finset L)) :
    Module.Basis (Fin (ex.rK he Prem)) K (ex.kSubspace he Prem) :=
  Module.finBasis K (ex.kSubspace he Prem)

/-- Restrict a bilinear kernel on `HSlice ex × KSlice ex` to a coordinate row on `Fin rH × Fin rK`. -/
noncomputable def FixedExterior.restrictRow (ex : FixedExterior K inc h k l)
    (he : Finset.univ.filter (fun e : E => l ∈ inc e) = {h, k})
    (Prem : Finset (Finset E × Finset L)) (F : HSlice ex → KSlice ex → K) :
    (Fin (ex.rH he Prem) × Fin (ex.rK he Prem)) → K :=
  fun p => ∑ sh : HSlice ex, ∑ sk : KSlice ex,
    F sh sk * (ex.basisH he Prem p.1).1 sh * (ex.basisK he Prem p.2).1 sk

/-- Target linear functional row on `V_H ⊗ V_K` (in the canonical basis coordinates). -/
noncomputable def FixedExterior.targetRow (ex : FixedExterior K inc h k l)
    (he : Finset.univ.filter (fun e : E => l ∈ inc e) = {h, k})
    (Prem : Finset (Finset E × Finset L)) :
    (Fin (ex.rH he Prem) × Fin (ex.rK he Prem)) → K :=
  ex.restrictRow he Prem (ex.bothKernel he Finset.univ ∅ (Finset.mem_univ h) (Finset.mem_univ k) emptyLegAssign)

/-- Subspace of `V_H ⊗ V_K`-functionals spanned by all both-endpoint premise coordinate rows. -/
noncomputable def FixedExterior.bothInputRowSpan (ex : FixedExterior K inc h k l)
    (he : Finset.univ.filter (fun e : E => l ∈ inc e) = {h, k})
    (Prem : Finset (Finset E × Finset L)) :
    Submodule K ((Fin (ex.rH he Prem) × Fin (ex.rK he Prem)) → K) :=
  Submodule.span K { r | ∃ p ∈ Prem, ∃ (hhA : h ∈ p.1) (hkA : k ∈ p.1)
    (x : LegAssign ex.DomExt p.2), r = ex.restrictRow he Prem (ex.bothKernel he p.1 p.2 hhA hkA x) }

omit [Fintype L] in
/-- Evaluation formula for neutral scopes (`h ∉ A ∧ k ∉ A`). -/
private lemma evalSubTNK_assemble_neutral (ex : FixedExterior K inc h k l) (hk : h ≠ k)
    (he : Finset.univ.filter (fun e : E => l ∈ inc e) = {h, k})
    (d : ℕ) (u : Fin d → HSlice ex → K) (v : Fin d → KSlice ex → K)
    {A : Finset E} {O : Finset L} (hOsub : O ⊆ A.biUnion inc)
    (hnh : h ∉ A) (hnk : k ∉ A) (b : Bool)
    (x : LegAssign (UpdateOneDom ex.DomExt l (Fin d)) O) :
    evalSubTNK inc (ex.assemble hk he d u v b) A O x =
      ex.evalNeutral A O hnh hnk b (fun l' =>
        updateOneDomNe ex.DomExt (Fin d) (fun (hEq : l'.1 = l) => by
          rcases Finset.mem_biUnion.mp (hOsub l'.2) with ⟨e, heA, hle⟩
          exact ((l_mem_inc_endpoints he).2.2 e (hEq ▸ hle)).elim (fun hh => hnh (hh ▸ heA))
            (fun hk' => hnk (hk' ▸ heA))) (x l')) := by
  have hlNotBi : l ∉ A.biUnion inc := fun hl => by
    rcases Finset.mem_biUnion.mp hl with ⟨e, heA, hle⟩
    exact ((l_mem_inc_endpoints he).2.2 e hle).elim (fun hh => hnh (hh ▸ heA)) (fun hk' => hnk (hk' ▸ heA))
  let eW : LegAssign (UpdateOneDom ex.DomExt l (Fin d)) (A.biUnion inc \ O) ≃
      LegAssign ex.DomExt (A.biUnion inc \ O) :=
    { toFun := fun w l' => updateOneDomNe ex.DomExt (Fin d)
        (fun (hEq : l'.1 = l) => hlNotBi (hEq ▸ (Finset.mem_sdiff.mp l'.2).1)) (w l')
      invFun := fun w l' => (updateOneDomNe ex.DomExt (Fin d)
        (fun (hEq : l'.1 = l) => hlNotBi (hEq ▸ (Finset.mem_sdiff.mp l'.2).1))).symm (w l')
      left_inv := fun w => funext fun l' => Equiv.symm_apply_apply _ _
      right_inv := fun w => funext fun l' => Equiv.apply_symm_apply _ _ }
  unfold evalSubTNK FixedExterior.evalNeutral
  rw [← Equiv.sum_comp eW.symm]
  apply Finset.sum_congr rfl; intro w _
  apply Finset.prod_congr rfl; intro e _
  have hneh : e.1 ≠ h := fun hh => hnh (hh ▸ e.2)
  have hnek : e.1 ≠ k := fun hk' => hnk (hk' ▸ e.2)
  simp only [FixedExterior.assemble, hneh, hnek, ↓reduceDIte]
  apply congrArg (ex.TExt b e.1 hneh hnek); funext l'
  by_cases hO : l'.1 ∈ O
  · simp only [hO, ↓reduceDIte]
  · simp only [hO, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply]

omit [Fintype L] in
/-- Evaluation formula for `h`-only scopes (`h ∈ A ∧ k ∉ A ∧ l ∈ O`): difference world 0 minus world 1
at boundary `(xExt, l ↦ i)` equals `∑ s : HSlice ex, hOnlyCoeff ... s * u i s`! -/
private lemma evalSubTNK_assemble_hOnly_diff (ex : FixedExterior K inc h k l) (hk : h ≠ k)
    (he : Finset.univ.filter (fun e : E => l ∈ inc e) = {h, k})
    (d : ℕ) (u : Fin d → HSlice ex → K) (v : Fin d → KSlice ex → K)
    {A : Finset E} {O : Finset L} (hhA : h ∈ A) (hnk : k ∉ A) (hlO : l ∈ O)
    (x : LegAssign (UpdateOneDom ex.DomExt l (Fin d)) O) :
    evalSubTNK inc (ex.assemble hk he d u v false) A O x -
      evalSubTNK inc (ex.assemble hk he d u v true) A O x =
    ∑ s : HSlice ex, ex.hOnlyCoeff he A O hhA hnk
      (fun l' => updateOneDomNe ex.DomExt (Fin d) (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp l'.2).2)
        (x ⟨l'.1, (Finset.mem_sdiff.mp l'.2).1⟩)) s *
      u (updateOneDomSelf ex.DomExt l (Fin d) (x ⟨l, hlO⟩)) s := by
  set i : Fin d := updateOneDomSelf ex.DomExt l (Fin d) (x ⟨l, hlO⟩)
  set xExt : LegAssign ex.DomExt (O \ {l}) := fun l' =>
    updateOneDomNe ex.DomExt (Fin d) (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp l'.2).2) (x ⟨l'.1, (Finset.mem_sdiff.mp l'.2).1⟩)
  have hOne : ∀ b : Bool,
      evalSubTNK inc (ex.assemble hk he d u v b) A O x =
        ∑ yh : LegAssign ex.DomExt (inc h \ {l}),
          (∑ w : LegAssign ex.DomExt (A.biUnion inc \ O),
            if ∀ l' : ↥(inc h \ {l}),
                (if hO : l'.1 ∈ O then xExt ⟨l'.1, Finset.mem_sdiff.mpr ⟨hO, (Finset.mem_sdiff.mp l'.2).2⟩⟩
                 else w ⟨l'.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨h, hhA, (Finset.mem_sdiff.mp l'.2).1⟩, hO⟩⟩) = yh l'
            then ∏ e : ↥(A.erase h),
              ex.TExt b e.1 (Finset.mem_erase.mp e.2).1 (fun hEq => hnk (hEq ▸ (Finset.mem_erase.mp e.2).2)) fun l' =>
                if hO : l'.1 ∈ O then xExt ⟨l'.1, Finset.mem_sdiff.mpr ⟨hO, fun hEq =>
                  ((l_mem_inc_endpoints he).2.2 e.1 ((Finset.mem_singleton.mp hEq) ▸ l'.2)).elim
                    (Finset.mem_erase.mp e.2).1 (fun hK => hnk (hK ▸ (Finset.mem_erase.mp e.2).2))⟩⟩
                else w ⟨l'.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, (Finset.mem_erase.mp e.2).2, l'.2⟩, hO⟩⟩
            else 0) * u i (b, yh) := by
    intro b
    let eW : LegAssign (UpdateOneDom ex.DomExt l (Fin d)) (A.biUnion inc \ O) ≃
        LegAssign ex.DomExt (A.biUnion inc \ O) :=
      { toFun := fun w l' => updateOneDomNe ex.DomExt (Fin d)
          (fun (hEq : l'.1 = l) => (Finset.mem_sdiff.mp l'.2).2 (hEq ▸ hlO)) (w l')
        invFun := fun w l' => (updateOneDomNe ex.DomExt (Fin d)
          (fun (hEq : l'.1 = l) => (Finset.mem_sdiff.mp l'.2).2 (hEq ▸ hlO))).symm (w l')
        left_inv := fun w => funext fun l' => Equiv.symm_apply_apply _ _
        right_inv := fun w => funext fun l' => Equiv.apply_symm_apply _ _ }
    let eA : (Unit ⊕ ↥(A.erase h)) ≃ ↥A :=
      { toFun := fun s => match s with
          | Sum.inl () => ⟨h, hhA⟩
          | Sum.inr e => ⟨e.1, (Finset.mem_erase.mp e.2).2⟩
        invFun := fun e => if hh : e.1 = h then Sum.inl () else Sum.inr ⟨e.1, Finset.mem_erase.mpr ⟨hh, e.2⟩⟩
        left_inv := fun s => by rcases s with ⟨⟩ | e; simp; simp [(Finset.mem_erase.mp e.2).1]
        right_inv := fun e => by by_cases hh : e.1 = h; simp [hh]; exact Subtype.ext hh.symm; simp [hh] }
    unfold evalSubTNK
    rw [← Equiv.sum_comp eW.symm]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w _
    let yhW : LegAssign ex.DomExt (inc h \ {l}) := fun l' =>
      if hO : l'.1 ∈ O then xExt ⟨l'.1, Finset.mem_sdiff.mpr ⟨hO, (Finset.mem_sdiff.mp l'.2).2⟩⟩
      else w ⟨l'.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨h, hhA, (Finset.mem_sdiff.mp l'.2).1⟩, hO⟩⟩
    rw [Finset.sum_eq_single yhW]
    · simp only [yhW, implies_true, ↓reduceIte]
      rw [← Equiv.prod_comp eA, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit), mul_comm]
      congr 1
      · apply Finset.prod_congr rfl; intro e _
        have hneh : e.1 ≠ h := (Finset.mem_erase.mp e.2).1
        have hnek : e.1 ≠ k := fun hK => hnk (hK ▸ (Finset.mem_erase.mp e.2).2)
        dsimp only [eA, Equiv.coe_fn_mk]
        simp only [FixedExterior.assemble, hneh, hnek, ↓reduceDIte]
        apply congrArg (ex.TExt b e.1 hneh hnek); funext l'
        by_cases hO : l'.1 ∈ O
        · simp only [hO, ↓reduceDIte, xExt]
        · simp only [hO, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply]
      · dsimp only [eA, Equiv.coe_fn_mk]
        simp only [FixedExterior.assemble, ↓reduceDIte, hlO]
        congr 1; exact Prod.ext rfl (funext fun l' => by
          by_cases hO : l'.1 ∈ O
          · simp only [hO, ↓reduceDIte, xExt]
          · simp only [hO, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply])
    · intro yh _ hne
      have hNotAll : ¬ ∀ l' : ↥(inc h \ {l}), yhW l' = yh l' := fun hall => hne (funext hall).symm
      change (if ∀ l' : ↥(inc h \ {l}), yhW l' = yh l' then _ else 0) * _ = 0
      simp only [hNotAll, ↓reduceIte, zero_mul]
    · intro h'; exact absurd (Finset.mem_univ yhW) h'
  rw [hOne false, hOne true, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [FixedExterior.hOnlyCoeff, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul,
    Finset.sum_neg_distrib]
  ring

omit [Fintype L] in
/-- Evaluation formula for `k`-only scopes (`k ∈ A ∧ h ∉ A ∧ l ∈ O`). -/
private lemma evalSubTNK_assemble_kOnly_diff (ex : FixedExterior K inc h k l) (hk : h ≠ k)
    (he : Finset.univ.filter (fun e : E => l ∈ inc e) = {h, k})
    (d : ℕ) (u : Fin d → HSlice ex → K) (v : Fin d → KSlice ex → K)
    {A : Finset E} {O : Finset L} (hkA : k ∈ A) (hnh : h ∉ A) (hlO : l ∈ O)
    (x : LegAssign (UpdateOneDom ex.DomExt l (Fin d)) O) :
    evalSubTNK inc (ex.assemble hk he d u v false) A O x -
      evalSubTNK inc (ex.assemble hk he d u v true) A O x =
    ∑ s : KSlice ex, ex.kOnlyCoeff he A O hkA hnh
      (fun l' => updateOneDomNe ex.DomExt (Fin d) (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp l'.2).2)
        (x ⟨l'.1, (Finset.mem_sdiff.mp l'.2).1⟩)) s *
      v (updateOneDomSelf ex.DomExt l (Fin d) (x ⟨l, hlO⟩)) s := by
  set i : Fin d := updateOneDomSelf ex.DomExt l (Fin d) (x ⟨l, hlO⟩)
  set xExt : LegAssign ex.DomExt (O \ {l}) := fun l' =>
    updateOneDomNe ex.DomExt (Fin d) (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp l'.2).2) (x ⟨l'.1, (Finset.mem_sdiff.mp l'.2).1⟩)
  have hOne : ∀ b : Bool,
      evalSubTNK inc (ex.assemble hk he d u v b) A O x =
        ∑ yk : LegAssign ex.DomExt (inc k \ {l}),
          (∑ w : LegAssign ex.DomExt (A.biUnion inc \ O),
            if ∀ l' : ↥(inc k \ {l}),
                (if hO : l'.1 ∈ O then xExt ⟨l'.1, Finset.mem_sdiff.mpr ⟨hO, (Finset.mem_sdiff.mp l'.2).2⟩⟩
                 else w ⟨l'.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨k, hkA, (Finset.mem_sdiff.mp l'.2).1⟩, hO⟩⟩) = yk l'
            then ∏ e : ↥(A.erase k),
              ex.TExt b e.1 (fun hEq => hnh (hEq ▸ (Finset.mem_erase.mp e.2).2)) (Finset.mem_erase.mp e.2).1 fun l' =>
                if hO : l'.1 ∈ O then xExt ⟨l'.1, Finset.mem_sdiff.mpr ⟨hO, fun hEq =>
                  ((l_mem_inc_endpoints he).2.2 e.1 ((Finset.mem_singleton.mp hEq) ▸ l'.2)).elim
                    (fun hH => hnh (hH ▸ (Finset.mem_erase.mp e.2).2)) (Finset.mem_erase.mp e.2).1⟩⟩
                else w ⟨l'.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, (Finset.mem_erase.mp e.2).2, l'.2⟩, hO⟩⟩
            else 0) * v i (b, yk) := by
    intro b
    let eW : LegAssign (UpdateOneDom ex.DomExt l (Fin d)) (A.biUnion inc \ O) ≃
        LegAssign ex.DomExt (A.biUnion inc \ O) :=
      { toFun := fun w l' => updateOneDomNe ex.DomExt (Fin d)
          (fun (hEq : l'.1 = l) => (Finset.mem_sdiff.mp l'.2).2 (hEq ▸ hlO)) (w l')
        invFun := fun w l' => (updateOneDomNe ex.DomExt (Fin d)
          (fun (hEq : l'.1 = l) => (Finset.mem_sdiff.mp l'.2).2 (hEq ▸ hlO))).symm (w l')
        left_inv := fun w => funext fun l' => Equiv.symm_apply_apply _ _
        right_inv := fun w => funext fun l' => Equiv.apply_symm_apply _ _ }
    let eA : (Unit ⊕ ↥(A.erase k)) ≃ ↥A :=
      { toFun := fun s => match s with
          | Sum.inl () => ⟨k, hkA⟩
          | Sum.inr e => ⟨e.1, (Finset.mem_erase.mp e.2).2⟩
        invFun := fun e => if hke : e.1 = k then Sum.inl () else Sum.inr ⟨e.1, Finset.mem_erase.mpr ⟨hke, e.2⟩⟩
        left_inv := fun s => by rcases s with ⟨⟩ | e; simp; simp [(Finset.mem_erase.mp e.2).1]
        right_inv := fun e => by by_cases hke : e.1 = k; simp [hke]; exact Subtype.ext hke.symm; simp [hke] }
    unfold evalSubTNK
    rw [← Equiv.sum_comp eW.symm]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w _
    let ykW : LegAssign ex.DomExt (inc k \ {l}) := fun l' =>
      if hO : l'.1 ∈ O then xExt ⟨l'.1, Finset.mem_sdiff.mpr ⟨hO, (Finset.mem_sdiff.mp l'.2).2⟩⟩
      else w ⟨l'.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨k, hkA, (Finset.mem_sdiff.mp l'.2).1⟩, hO⟩⟩
    rw [Finset.sum_eq_single ykW]
    · simp only [ykW, implies_true, ↓reduceIte]
      rw [← Equiv.prod_comp eA, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit), mul_comm]
      congr 1
      · apply Finset.prod_congr rfl; intro e _
        have hneh : e.1 ≠ h := fun hH => hnh (hH ▸ (Finset.mem_erase.mp e.2).2)
        have hnek : e.1 ≠ k := (Finset.mem_erase.mp e.2).1
        dsimp only [eA, Equiv.coe_fn_mk]
        simp only [FixedExterior.assemble, hneh, hnek, ↓reduceDIte]
        apply congrArg (ex.TExt b e.1 hneh hnek); funext l'
        by_cases hO : l'.1 ∈ O
        · simp only [hO, ↓reduceDIte, xExt]
        · simp only [hO, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply]
      · dsimp only [eA, Equiv.coe_fn_mk]
        simp only [FixedExterior.assemble, hk.symm, ↓reduceDIte, hlO]
        congr 1; exact Prod.ext rfl (funext fun l' => by
          by_cases hO : l'.1 ∈ O
          · simp only [hO, ↓reduceDIte, xExt]
          · simp only [hO, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply])
    · intro yk _ hne
      have hNotAll : ¬ ∀ l' : ↥(inc k \ {l}), ykW l' = yk l' := fun hall => hne (funext hall).symm
      change (if ∀ l' : ↥(inc k \ {l}), ykW l' = yk l' then _ else 0) * _ = 0
      simp only [hNotAll, ↓reduceIte, zero_mul]
    · intro h'; exact absurd (Finset.mem_univ ykW) h'
  rw [hOne false, hOne true, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [FixedExterior.kOnlyCoeff, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul,
    Finset.sum_neg_distrib]
  ring

omit [Fintype L] in
/-- Evaluation formula for both-endpoint scopes (`h ∈ A ∧ k ∈ A ∧ l ∉ O`):
residual `world 0 - world 1` at boundary `x` equals the bilinear pairing of `bothKernel`
with `Z(sh, sk) = ∑ i : Fin d, u i sh * v i sk`! -/
private lemma evalSubTNK_assemble_both_diff (ex : FixedExterior K inc h k l) (hk : h ≠ k)
    (he : Finset.univ.filter (fun e : E => l ∈ inc e) = {h, k})
    (d : ℕ) (u : Fin d → HSlice ex → K) (v : Fin d → KSlice ex → K)
    {A : Finset E} {O : Finset L} (hhA : h ∈ A) (hkA : k ∈ A) (hlNotO : l ∉ O)
    (x : LegAssign (UpdateOneDom ex.DomExt l (Fin d)) O) :
    evalSubTNK inc (ex.assemble hk he d u v false) A O x -
      evalSubTNK inc (ex.assemble hk he d u v true) A O x =
    ∑ sh : HSlice ex, ∑ sk : KSlice ex,
      ex.bothKernel he A O hhA hkA
        (fun l' => updateOneDomNe ex.DomExt (Fin d) (fun (hEq : l'.1 = l) => hlNotO (hEq ▸ l'.2)) (x l')) sh sk *
      (∑ i : Fin d, u i sh * v i sk) := by
  set xExt : LegAssign ex.DomExt O := fun l' =>
    updateOneDomNe ex.DomExt (Fin d) (fun (hEq : l'.1 = l) => hlNotO (hEq ▸ l'.2)) (x l')
  have hlW : l ∈ A.biUnion inc \ O :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨h, hhA, (l_mem_inc_endpoints he).1⟩, hlNotO⟩
  have hOne : ∀ b : Bool,
      evalSubTNK inc (ex.assemble hk he d u v b) A O x =
        ∑ yh : LegAssign ex.DomExt (inc h \ {l}), ∑ yk : LegAssign ex.DomExt (inc k \ {l}),
          (∑ w : LegAssign ex.DomExt ((A.biUnion inc \ O) \ {l}),
            if (∀ l' : ↥(inc h \ {l}),
                  (if hO : l'.1 ∈ O then xExt ⟨l'.1, hO⟩
                   else w ⟨l'.1, Finset.mem_sdiff.mpr
                     ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨h, hhA, (Finset.mem_sdiff.mp l'.2).1⟩, hO⟩,
                      (Finset.mem_sdiff.mp l'.2).2⟩⟩) = yh l') ∧
               (∀ l' : ↥(inc k \ {l}),
                  (if hO : l'.1 ∈ O then xExt ⟨l'.1, hO⟩
                   else w ⟨l'.1, Finset.mem_sdiff.mpr
                     ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨k, hkA, (Finset.mem_sdiff.mp l'.2).1⟩, hO⟩,
                      (Finset.mem_sdiff.mp l'.2).2⟩⟩) = yk l')
            then ∏ e : ↥((A.erase h).erase k),
              ex.TExt b e.1 (Finset.mem_erase.mp (Finset.mem_erase.mp e.2).2).1
                (Finset.mem_erase.mp e.2).1 fun l' =>
                  if hO : l'.1 ∈ O then xExt ⟨l'.1, hO⟩
                  else w ⟨l'.1, Finset.mem_sdiff.mpr
                    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
                        ⟨e.1, (Finset.mem_erase.mp (Finset.mem_erase.mp e.2).2).2, l'.2⟩, hO⟩,
                     fun hEq => ((l_mem_inc_endpoints he).2.2 e.1 ((Finset.mem_singleton.mp hEq) ▸ l'.2)).elim
                       (Finset.mem_erase.mp (Finset.mem_erase.mp e.2).2).1 (Finset.mem_erase.mp e.2).1⟩⟩
            else 0) * (∑ i : Fin d, u i (b, yh) * v i (b, yk)) := by
    intro b
    let eW : (Fin d × LegAssign ex.DomExt ((A.biUnion inc \ O) \ {l})) ≃
        LegAssign (UpdateOneDom ex.DomExt l (Fin d)) (A.biUnion inc \ O) :=
      { toFun := fun ⟨i, w⟩ l' =>
          if hEq : l'.1 = l then hEq.symm ▸ (updateOneDomSelf ex.DomExt l (Fin d)).symm i
          else (updateOneDomNe ex.DomExt (Fin d) hEq).symm
            (w ⟨l'.1, Finset.mem_sdiff.mpr ⟨l'.2, Finset.notMem_singleton.mpr hEq⟩⟩)
        invFun := fun w =>
          (updateOneDomSelf ex.DomExt l (Fin d) (w ⟨l, hlW⟩),
           fun l' => updateOneDomNe ex.DomExt (Fin d) (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp l'.2).2)
             (w ⟨l'.1, (Finset.mem_sdiff.mp l'.2).1⟩))
        left_inv := fun ⟨i, w⟩ => Prod.ext (by simp) (funext fun l' => by
          have hne : l'.1 ≠ l := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp l'.2).2
          simp [hne])
        right_inv := fun w => funext fun l' => by
          by_cases hEq : l'.1 = l
          · cases l' with | mk lv hlv => dsimp only at hEq; subst hEq; simp
          · simp [hEq] }
    let eA : (Unit ⊕ Unit ⊕ ↥((A.erase h).erase k)) ≃ ↥A :=
      { toFun := fun s => match s with
          | Sum.inl () => ⟨h, hhA⟩
          | Sum.inr (Sum.inl ()) => ⟨k, hkA⟩
          | Sum.inr (Sum.inr e) => ⟨e.1, (Finset.mem_erase.mp (Finset.mem_erase.mp e.2).2).2⟩
        invFun := fun e =>
          if hh : e.1 = h then Sum.inl ()
          else if hke : e.1 = k then Sum.inr (Sum.inl ())
          else Sum.inr (Sum.inr ⟨e.1, Finset.mem_erase.mpr ⟨hke, Finset.mem_erase.mpr ⟨hh, e.2⟩⟩⟩)
        left_inv := fun s => by
          rcases s with ⟨⟩ | (⟨⟩ | e)
          · simp
          · simp [hk.symm]
          · simp [(Finset.mem_erase.mp (Finset.mem_erase.mp e.2).2).1, (Finset.mem_erase.mp e.2).1]
        right_inv := fun e => by
          by_cases hh : e.1 = h
          · simp [hh]; exact Subtype.ext hh.symm
          · by_cases hke : e.1 = k
            · simp [hke, hk.symm]; exact Subtype.ext hke.symm
            · simp [hh, hke] }
    unfold evalSubTNK
    rw [← Equiv.sum_comp eW, Fintype.sum_prod_type, Finset.sum_comm]
    have hRhs :
        (∑ yh : LegAssign ex.DomExt (inc h \ {l}), ∑ yk : LegAssign ex.DomExt (inc k \ {l}),
          (∑ w : LegAssign ex.DomExt ((A.biUnion inc \ O) \ {l}),
            if (∀ l' : ↥(inc h \ {l}),
                  (if hO : l'.1 ∈ O then xExt ⟨l'.1, hO⟩
                   else w ⟨l'.1, Finset.mem_sdiff.mpr
                     ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨h, hhA, (Finset.mem_sdiff.mp l'.2).1⟩, hO⟩,
                      (Finset.mem_sdiff.mp l'.2).2⟩⟩) = yh l') ∧
               (∀ l' : ↥(inc k \ {l}),
                  (if hO : l'.1 ∈ O then xExt ⟨l'.1, hO⟩
                   else w ⟨l'.1, Finset.mem_sdiff.mpr
                     ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨k, hkA, (Finset.mem_sdiff.mp l'.2).1⟩, hO⟩,
                      (Finset.mem_sdiff.mp l'.2).2⟩⟩) = yk l')
            then ∏ e : ↥((A.erase h).erase k),
              ex.TExt b e.1 (Finset.mem_erase.mp (Finset.mem_erase.mp e.2).2).1
                (Finset.mem_erase.mp e.2).1 fun l' =>
                  if hO : l'.1 ∈ O then xExt ⟨l'.1, hO⟩
                  else w ⟨l'.1, Finset.mem_sdiff.mpr
                    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
                        ⟨e.1, (Finset.mem_erase.mp (Finset.mem_erase.mp e.2).2).2, l'.2⟩, hO⟩,
                     fun hEq => ((l_mem_inc_endpoints he).2.2 e.1 ((Finset.mem_singleton.mp hEq) ▸ l'.2)).elim
                       (Finset.mem_erase.mp (Finset.mem_erase.mp e.2).2).1 (Finset.mem_erase.mp e.2).1⟩⟩
            else 0) * (∑ i : Fin d, u i (b, yh) * v i (b, yk))) =
        ∑ w : LegAssign ex.DomExt ((A.biUnion inc \ O) \ {l}),
          (∏ e : ↥((A.erase h).erase k),
            ex.TExt b e.1 (Finset.mem_erase.mp (Finset.mem_erase.mp e.2).2).1
              (Finset.mem_erase.mp e.2).1 fun l' =>
                if hO : l'.1 ∈ O then xExt ⟨l'.1, hO⟩
                else w ⟨l'.1, Finset.mem_sdiff.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
                      ⟨e.1, (Finset.mem_erase.mp (Finset.mem_erase.mp e.2).2).2, l'.2⟩, hO⟩,
                   fun hEq => ((l_mem_inc_endpoints he).2.2 e.1 ((Finset.mem_singleton.mp hEq) ▸ l'.2)).elim
                     (Finset.mem_erase.mp (Finset.mem_erase.mp e.2).2).1 (Finset.mem_erase.mp e.2).1⟩⟩) *
          (∑ i : Fin d,
            u i (b, fun l' => if hO : l'.1 ∈ O then xExt ⟨l'.1, hO⟩
              else w ⟨l'.1, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨h, hhA, (Finset.mem_sdiff.mp l'.2).1⟩, hO⟩, (Finset.mem_sdiff.mp l'.2).2⟩⟩) *
            v i (b, fun l' => if hO : l'.1 ∈ O then xExt ⟨l'.1, hO⟩
              else w ⟨l'.1, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨k, hkA, (Finset.mem_sdiff.mp l'.2).1⟩, hO⟩, (Finset.mem_sdiff.mp l'.2).2⟩⟩)) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_congr rfl (fun yh _ => Finset.sum_comm)]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro w _
      let yhW : LegAssign ex.DomExt (inc h \ {l}) := fun l' =>
        if hO : l'.1 ∈ O then xExt ⟨l'.1, hO⟩
        else w ⟨l'.1, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨h, hhA, (Finset.mem_sdiff.mp l'.2).1⟩, hO⟩, (Finset.mem_sdiff.mp l'.2).2⟩⟩
      let ykW : LegAssign ex.DomExt (inc k \ {l}) := fun l' =>
        if hO : l'.1 ∈ O then xExt ⟨l'.1, hO⟩
        else w ⟨l'.1, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨k, hkA, (Finset.mem_sdiff.mp l'.2).1⟩, hO⟩, (Finset.mem_sdiff.mp l'.2).2⟩⟩
      rw [Finset.sum_eq_single yhW]
      · rw [Finset.sum_eq_single ykW]
        · simp [yhW, ykW]
        · intro yk _ hne
          have hNot : ¬ (∀ l', ykW l' = yk l') := fun hc => hne (funext hc).symm
          change (if (∀ l', yhW l' = yhW l') ∧ (∀ l', ykW l' = yk l') then _ else 0) * _ = 0
          simp only [hNot, and_false, ↓reduceIte, zero_mul]
        · intro h'; exact absurd (Finset.mem_univ ykW) h'
      · intro yh _ hne
        apply Finset.sum_eq_zero; intro yk _
        have hNot : ¬ (∀ l', yhW l' = yh l') := fun hc => hne (funext hc).symm
        change (if (∀ l', yhW l' = yh l') ∧ (∀ l', ykW l' = yk l') then _ else 0) * _ = 0
        simp only [hNot, false_and, ↓reduceIte, zero_mul]
      · intro h'; exact absurd (Finset.mem_univ yhW) h'
    rw [hRhs]
    apply Finset.sum_congr rfl; intro w _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [← Equiv.prod_comp eA, Fintype.prod_sum_type, Fintype.prod_sum_type,
        Fintype.prod_unique (ι := Unit), Fintype.prod_unique (ι := Unit)]
    have hHval : ex.assemble hk he d u v b (eA (Sum.inl ())).1 (fun l' =>
        if hO : l'.1 ∈ O then x ⟨l'.1, hO⟩
        else eW (i, w) ⟨l'.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨(eA (Sum.inl ())).1, (eA (Sum.inl ())).2, l'.2⟩, hO⟩⟩) =
        u i (b, fun l' => if hO : l'.1 ∈ O then xExt ⟨l'.1, hO⟩
          else w ⟨l'.1, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨h, hhA, (Finset.mem_sdiff.mp l'.2).1⟩, hO⟩, (Finset.mem_sdiff.mp l'.2).2⟩⟩) := by
      dsimp only [eA, Equiv.coe_fn_mk]
      simp only [FixedExterior.assemble, ↓reduceDIte, hlNotO, eW, Equiv.coe_fn_mk,
        Equiv.apply_symm_apply]
      congr 1; exact Prod.ext rfl (funext fun l' => by
        have hne : l'.1 ≠ l := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp l'.2).2
        by_cases hO : l'.1 ∈ O
        · simp only [hO, ↓reduceDIte, xExt]
        · simp only [hO, hne, ↓reduceDIte, Equiv.apply_symm_apply])
    have hKval : ex.assemble hk he d u v b (eA (Sum.inr (Sum.inl ()))).1 (fun l' =>
        if hO : l'.1 ∈ O then x ⟨l'.1, hO⟩
        else eW (i, w) ⟨l'.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨(eA (Sum.inr (Sum.inl ()))).1, (eA (Sum.inr (Sum.inl ()))).2, l'.2⟩, hO⟩⟩) =
        v i (b, fun l' => if hO : l'.1 ∈ O then xExt ⟨l'.1, hO⟩
          else w ⟨l'.1, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨k, hkA, (Finset.mem_sdiff.mp l'.2).1⟩, hO⟩, (Finset.mem_sdiff.mp l'.2).2⟩⟩) := by
      dsimp only [eA, Equiv.coe_fn_mk]
      simp only [FixedExterior.assemble, hk.symm, ↓reduceDIte, hlNotO, eW, Equiv.coe_fn_mk,
        Equiv.apply_symm_apply]
      congr 1; exact Prod.ext rfl (funext fun l' => by
        have hne : l'.1 ≠ l := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp l'.2).2
        by_cases hO : l'.1 ∈ O
        · simp only [hO, ↓reduceDIte, xExt]
        · simp only [hO, hne, ↓reduceDIte, Equiv.apply_symm_apply])
    have hRest : (∏ e : ↥((A.erase h).erase k),
        ex.assemble hk he d u v b (eA (Sum.inr (Sum.inr e))).1 (fun l' =>
          if hO : l'.1 ∈ O then x ⟨l'.1, hO⟩
          else eW (i, w) ⟨l'.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨(eA (Sum.inr (Sum.inr e))).1, (eA (Sum.inr (Sum.inr e))).2, l'.2⟩, hO⟩⟩)) =
        ∏ e : ↥((A.erase h).erase k),
          ex.TExt b e.1 (Finset.mem_erase.mp (Finset.mem_erase.mp e.2).2).1
            (Finset.mem_erase.mp e.2).1 fun l' =>
              if hO : l'.1 ∈ O then xExt ⟨l'.1, hO⟩
              else w ⟨l'.1, Finset.mem_sdiff.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
                    ⟨e.1, (Finset.mem_erase.mp (Finset.mem_erase.mp e.2).2).2, l'.2⟩, hO⟩,
                 fun hEq => ((l_mem_inc_endpoints he).2.2 e.1 ((Finset.mem_singleton.mp hEq) ▸ l'.2)).elim
                   (Finset.mem_erase.mp (Finset.mem_erase.mp e.2).2).1 (Finset.mem_erase.mp e.2).1⟩⟩ := by
      apply Finset.prod_congr rfl; intro e _
      have hneh : e.1 ≠ h := (Finset.mem_erase.mp (Finset.mem_erase.mp e.2).2).1
      have hnek : e.1 ≠ k := (Finset.mem_erase.mp e.2).1
      dsimp only [eA, Equiv.coe_fn_mk]
      simp only [FixedExterior.assemble, hneh, hnek, ↓reduceDIte]
      apply congrArg (ex.TExt b e.1 hneh hnek); funext l'
      have hne : l'.1 ≠ l := fun hEq => ((l_mem_inc_endpoints he).2.2 e.1 (hEq ▸ l'.2)).elim hneh hnek
      by_cases hO : l'.1 ∈ O
      · simp only [hO, ↓reduceDIte, xExt]
      · simp only [hO, hne, ↓reduceDIte, eW, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
    rw [hHval, hKval, hRest]; ring
  rw [hOne false, hOne true]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, FixedExterior.bothKernel, ↓reduceIte,
    Bool.false_eq_true, Bool.true_eq_false, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
    one_mul, neg_mul, Finset.sum_neg_distrib]
  ring

/-- Elementary finite-dimensional linear duality: `t ∉ W ↔ ∃ z, (∀ w ∈ W, dot w z = 0) ∧ dot t z ≠ 0`. -/
private lemma not_mem_submodule_iff_exists_orth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule K (ι → K)) (t : ι → K) :
    t ∉ W ↔ ∃ z : ι → K, (∀ w ∈ W, (∑ a : ι, w a * z a) = 0) ∧ (∑ a : ι, t a * z a) ≠ 0 := by
  constructor
  · intro htNot
    rcases Submodule.exists_isCompl W with ⟨T, hWT⟩
    let πT : (ι → K) →ₗ[K] T := T.projectionOnto W hWT.symm
    have hπNe : (πT t).val ≠ 0 := by
      intro h0
      have hmem : t ∈ W ⊔ T := by rw [hWT.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hmem with ⟨w, hw, t', ht', hEq⟩
      have hπt : πT t = ⟨t', ht'⟩ := by
        rw [← hEq, map_add, Submodule.projectionOnto_apply_right hWT.symm ⟨w, hw⟩,
            Submodule.projectionOnto_apply_left hWT.symm ⟨t', ht'⟩, zero_add]
      have ht'0 : t' = 0 := (congrArg Subtype.val hπt).symm.trans h0
      rw [ht'0, add_zero] at hEq
      exact htNot (hEq ▸ hw)
    have hEx : ∃ a₀ : ι, (πT t).val a₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hπNe (funext hall)
    rcases hEx with ⟨a₀, ha₀⟩
    let z (a : ι) : K := (πT (Pi.single a 1)).val a₀
    have hEval : ∀ u : ι → K, (∑ a : ι, u a * z a) = (πT u).val a₀ := by
      intro u
      have hu : u = ∑ a : ι, u a • Pi.single a (1 : K) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      have hπ : πT u = ∑ a : ι, u a • πT (Pi.single a 1) := by
        conv_lhs => rw [hu]; rw [map_sum]
        exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
      have hi := congrFun (congrArg Subtype.val hπ) a₀
      simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul] at hi
      rw [hi]
    refine ⟨z, fun w hw => ?_, ?_⟩
    · rw [hEval w]; have h0 : πT w = 0 := Submodule.projectionOnto_apply_right hWT.symm ⟨w, hw⟩
      rw [h0]; rfl
    · rw [hEval t]; exact ha₀
  · rintro ⟨z, hzW, hzt⟩ htW
    exact hzt (hzW t htW)

/-- **HEADLINE THEOREM 4A (`freeEdge_twin_iff`):**
For ANY degree-2 leg `l` incident to precisely two distinct sites `h ≠ k` with exact-boundary
premises and fixed exterior agreeing on all neutral premises, a separating twin exists at some
width `d` **IF AND ONLY IF** `ex.targetRow ∉ ex.bothInputRowSpan Prem`! -/
theorem freeEdge_twin_iff (ex : FixedExterior K inc h k l) (hk : h ≠ k)
    (he : Finset.univ.filter (fun e : E => l ∈ inc e) = {h, k})
    (Prem : Finset (Finset E × Finset L))
    (heq : ∀ p ∈ Prem, p.2 = boundaryLegs inc p.1)
    (hok : ex.NeutralInputsAgree Prem) :
    (∃ d : ℕ, ex.TwinAtWidth hk he Prem d) ↔
      ex.targetRow he Prem ∉ ex.bothInputRowSpan he Prem := by
  have hEnd := l_mem_inc_endpoints he
  have hPairEval : ∀ (F : HSlice ex → KSlice ex → K) (d : ℕ)
      (u : Fin d → HSlice ex → K) (v : Fin d → KSlice ex → K)
      (hu : ∀ i, u i ∈ ex.hSubspace he Prem) (hv : ∀ i, v i ∈ ex.kSubspace he Prem),
      (∑ sh : HSlice ex, ∑ sk : KSlice ex, F sh sk * (∑ i : Fin d, u i sh * v i sk)) =
        ∑ p : Fin (ex.rH he Prem) × Fin (ex.rK he Prem),
          ex.restrictRow he Prem F p *
            (∑ i : Fin d,
              (ex.basisH he Prem).repr ⟨u i, hu i⟩ p.1 *
              (ex.basisK he Prem).repr ⟨v i, hv i⟩ p.2) := by
    intro F d u v hu hv
    have huExp : ∀ i sh, u i sh = ∑ α : Fin (ex.rH he Prem),
        (ex.basisH he Prem).repr ⟨u i, hu i⟩ α * (ex.basisH he Prem α).1 sh := fun i sh => by
      have h1 := congrFun (congrArg Subtype.val ((ex.basisH he Prem).sum_repr ⟨u i, hu i⟩)) sh
      simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul,
        Pi.smul_apply, smul_eq_mul] at h1
      exact h1.symm
    have hvExp : ∀ i sk, v i sk = ∑ β : Fin (ex.rK he Prem),
        (ex.basisK he Prem).repr ⟨v i, hv i⟩ β * (ex.basisK he Prem β).1 sk := fun i sk => by
      have h1 := congrFun (congrArg Subtype.val ((ex.basisK he Prem).sum_repr ⟨v i, hv i⟩)) sk
      simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul,
        Pi.smul_apply, smul_eq_mul] at h1
      exact h1.symm
    conv_rhs => rw [Fintype.sum_prod_type]; simp only [FixedExterior.restrictRow]
    calc (∑ sh, ∑ sk, F sh sk * (∑ i, u i sh * v i sk))
        = ∑ sh, ∑ sk, ∑ i, ∑ α, ∑ β,
            F sh sk * (ex.basisH he Prem α).1 sh * (ex.basisK he Prem β).1 sk *
              ((ex.basisH he Prem).repr ⟨u i, hu i⟩ α * (ex.basisK he Prem).repr ⟨v i, hv i⟩ β) := by
          apply Finset.sum_congr rfl; intro sh _
          apply Finset.sum_congr rfl; intro sk _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          rw [huExp i sh, hvExp i sk, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro α _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro β _; ring
      _ = ∑ α, ∑ β, (∑ sh, ∑ sk, F sh sk * (ex.basisH he Prem α).1 sh * (ex.basisK he Prem β).1 sk) *
            (∑ i, (ex.basisH he Prem).repr ⟨u i, hu i⟩ α * (ex.basisK he Prem).repr ⟨v i, hv i⟩ β) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          let term sh sk i α β :=
            F sh sk * (ex.basisH he Prem α).1 sh * (ex.basisK he Prem β).1 sk *
              ((ex.basisH he Prem).repr ⟨u i, hu i⟩ α * (ex.basisK he Prem).repr ⟨v i, hv i⟩ β)
          change (∑ sh, ∑ sk, ∑ i, ∑ α, ∑ β, term sh sk i α β) =
              ∑ α, ∑ β, ∑ sh, ∑ sk, ∑ i, term sh sk i α β
          calc (∑ sh, ∑ sk, ∑ i, ∑ α, ∑ β, term sh sk i α β)
              = ∑ sh, ∑ sk, ∑ α, ∑ i, ∑ β, term sh sk i α β :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ sh, ∑ sk, ∑ α, ∑ β, ∑ i, term sh sk i α β :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ sh, ∑ α, ∑ sk, ∑ β, ∑ i, term sh sk i α β :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ α, ∑ sh, ∑ sk, ∑ β, ∑ i, term sh sk i α β := Finset.sum_comm
            _ = ∑ α, ∑ sh, ∑ β, ∑ sk, ∑ i, term sh sk i α β :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ α, ∑ β, ∑ sh, ∑ sk, ∑ i, term sh sk i α β :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  constructor
  · rintro ⟨d, u, v, hP, hSep⟩
    have huIn : ∀ i : Fin d, u i ∈ ex.hSubspace he Prem := by
      intro i p hp hhA hnk xExt
      have hlO : l ∈ p.2 := by
        rw [heq p hp]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ l, ⟨h, hhA, hEnd.1⟩, ⟨k, hnk, hEnd.2.1⟩⟩
      let x : LegAssign (UpdateOneDom ex.DomExt l (Fin d)) p.2 := fun l' =>
        if hEq : l'.1 = l then hEq.symm ▸ (updateOneDomSelf ex.DomExt l (Fin d)).symm i
        else (updateOneDomNe ex.DomExt (Fin d) hEq).symm
          (xExt ⟨l'.1, Finset.mem_sdiff.mpr ⟨l'.2, Finset.notMem_singleton.mpr hEq⟩⟩)
      have hDiff := evalSubTNK_assemble_hOnly_diff ex hk he d u v hhA hnk hlO x
      have h0 : evalSubTNK inc (ex.assemble hk he d u v false) p.1 p.2 x -
          evalSubTNK inc (ex.assemble hk he d u v true) p.1 p.2 x = 0 :=
        sub_eq_zero.mpr (congrFun (hP p hp) x)
      rw [h0] at hDiff
      have hxExtEq : (fun l' : ↥(p.2 \ {l}) => updateOneDomNe ex.DomExt (Fin d) (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp l'.2).2)
          (x ⟨l'.1, (Finset.mem_sdiff.mp l'.2).1⟩)) = xExt := by
        funext l'; have hne : l'.1 ≠ l := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp l'.2).2
        simp [x, hne]
      have hiEq : updateOneDomSelf ex.DomExt l (Fin d) (x ⟨l, hlO⟩) = i := by simp [x]
      rw [hxExtEq, hiEq] at hDiff
      exact hDiff.symm
    have hvIn : ∀ i : Fin d, v i ∈ ex.kSubspace he Prem := by
      intro i p hp hkA hnh xExt
      have hlO : l ∈ p.2 := by
        rw [heq p hp]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ l, ⟨k, hkA, hEnd.2.1⟩, ⟨h, hnh, hEnd.1⟩⟩
      let x : LegAssign (UpdateOneDom ex.DomExt l (Fin d)) p.2 := fun l' =>
        if hEq : l'.1 = l then hEq.symm ▸ (updateOneDomSelf ex.DomExt l (Fin d)).symm i
        else (updateOneDomNe ex.DomExt (Fin d) hEq).symm
          (xExt ⟨l'.1, Finset.mem_sdiff.mpr ⟨l'.2, Finset.notMem_singleton.mpr hEq⟩⟩)
      have hDiff := evalSubTNK_assemble_kOnly_diff ex hk he d u v hkA hnh hlO x
      have h0 : evalSubTNK inc (ex.assemble hk he d u v false) p.1 p.2 x -
          evalSubTNK inc (ex.assemble hk he d u v true) p.1 p.2 x = 0 :=
        sub_eq_zero.mpr (congrFun (hP p hp) x)
      rw [h0] at hDiff
      have hxExtEq : (fun l' : ↥(p.2 \ {l}) => updateOneDomNe ex.DomExt (Fin d) (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp l'.2).2)
          (x ⟨l'.1, (Finset.mem_sdiff.mp l'.2).1⟩)) = xExt := by
        funext l'; have hne : l'.1 ≠ l := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp l'.2).2
        simp [x, hne]
      have hiEq : updateOneDomSelf ex.DomExt l (Fin d) (x ⟨l, hlO⟩) = i := by simp [x]
      rw [hxExtEq, hiEq] at hDiff
      exact hDiff.symm
    let Z : (Fin (ex.rH he Prem) × Fin (ex.rK he Prem)) → K := fun p =>
      ∑ i : Fin d,
        (ex.basisH he Prem).repr ⟨u i, huIn i⟩ p.1 *
        (ex.basisK he Prem).repr ⟨v i, hvIn i⟩ p.2
    rw [not_mem_submodule_iff_exists_orth]
    refine ⟨Z, ?_, ?_⟩
    · intro w hw
      refine Submodule.span_induction
        (p := fun r _ => (∑ a : Fin (ex.rH he Prem) × Fin (ex.rK he Prem), r a * Z a) = 0)
        ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨p, hp, hhA, hkA, xExt, rfl⟩
        have hlNotO : l ∉ p.2 := by
          rw [heq p hp]
          intro hlB
          rcases (Finset.mem_filter.mp hlB).2.2 with ⟨e, heNot, hle⟩
          exact (hEnd.2.2 e hle).elim (fun hh => heNot (hh ▸ hhA)) (fun hk' => heNot (hk' ▸ hkA))
        let x : LegAssign (UpdateOneDom ex.DomExt l (Fin d)) p.2 := fun l' =>
          (updateOneDomNe ex.DomExt (Fin d) (fun (hEq : l'.1 = l) => hlNotO (hEq ▸ l'.2))).symm (xExt l')
        have hDiff := evalSubTNK_assemble_both_diff ex hk he d u v hhA hkA hlNotO x
        have h0 : evalSubTNK inc (ex.assemble hk he d u v false) p.1 p.2 x -
            evalSubTNK inc (ex.assemble hk he d u v true) p.1 p.2 x = 0 :=
          sub_eq_zero.mpr (congrFun (hP p hp) x)
        rw [h0] at hDiff
        have hxEq : (fun l' : ↥p.2 => updateOneDomNe ex.DomExt (Fin d)
            (fun (hEq : l'.1 = l) => hlNotO (hEq ▸ l'.2)) (x l')) = xExt :=
          funext fun l' => Equiv.apply_symm_apply _ _
        rw [hxEq, hPairEval _ d u v huIn hvIn] at hDiff
        exact hDiff.symm
      · simp
      · intro a b _ _ ha hb; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha, hb, add_zero]
      · intro c a _ ha
        have hEq : (∑ p, (c • a) p * Z p) = c * ∑ p, a p * Z p := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp [smul_eq_mul]; ring
        rw [hEq, ha, mul_zero]
    · have hDiff := evalSubTNK_assemble_both_diff ex hk he d u v (Finset.mem_univ h) (Finset.mem_univ k)
        (Finset.notMem_empty l) emptyLegAssign
      have hxEq : (fun l' : ↥(∅ : Finset L) => updateOneDomNe ex.DomExt (Fin d)
          (fun (hEq : l'.1 = l) => (Finset.notMem_empty l) (hEq ▸ l'.2)) (emptyLegAssign l')) = emptyLegAssign :=
        funext fun l' => False.elim (Finset.notMem_empty l'.1 l'.2)
      rw [hxEq, hPairEval _ d u v huIn hvIn] at hDiff
      intro h0
      apply hSep; funext x
      rw [TCTwoPortNoGoAndAbelianCompiler.legAssign_empty_eq x]
      unfold evalFullTNK
      exact sub_eq_zero.mp (hDiff.trans h0)
  · intro hNotMem
    rcases (not_mem_submodule_iff_exists_orth _ _).mp hNotMem with ⟨Z, hZW, hZt⟩
    let d : ℕ := min (ex.rH he Prem) (ex.rK he Prem)
    have hFactor : ∃ (c : Fin d → Fin (ex.rH he Prem) → K) (e : Fin d → Fin (ex.rK he Prem) → K),
        ∀ α β, (∑ i : Fin d, c i α * e i β) = Z (α, β) := by
      by_cases hle : ex.rH he Prem ≤ ex.rK he Prem
      · have hd : d = ex.rH he Prem := min_eq_left hle
        refine ⟨fun i α => if i.val = α.val then 1 else 0,
                fun i β => Z (⟨i.val, hd ▸ i.isLt⟩, β), fun α β => ?_⟩
        rw [Finset.sum_eq_single ⟨α.val, hd.symm ▸ α.isLt⟩]
        · simp
        · intro i _ hne
          have hval : i.val ≠ α.val := fun hv => hne (Fin.ext hv)
          simp [hval]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · have hd : d = ex.rK he Prem := min_eq_right (le_of_not_ge hle)
        refine ⟨fun i α => Z (α, ⟨i.val, hd ▸ i.isLt⟩),
                fun i β => if i.val = β.val then 1 else 0, fun α β => ?_⟩
        rw [Finset.sum_eq_single ⟨β.val, hd.symm ▸ β.isLt⟩]
        · simp
        · intro i _ hne
          have hval : i.val ≠ β.val := fun hv => hne (Fin.ext hv)
          simp [hval]
        · intro h'; exact absurd (Finset.mem_univ _) h'
    rcases hFactor with ⟨c, e, hce⟩
    let u (i : Fin d) : HSlice ex → K := (∑ α : Fin (ex.rH he Prem), c i α • ex.basisH he Prem α).1
    let v (i : Fin d) : KSlice ex → K := (∑ β : Fin (ex.rK he Prem), e i β • ex.basisK he Prem β).1
    have huIn : ∀ i : Fin d, u i ∈ ex.hSubspace he Prem := fun i => (∑ α, c i α • ex.basisH he Prem α).2
    have hvIn : ∀ i : Fin d, v i ∈ ex.kSubspace he Prem := fun i => (∑ β, e i β • ex.basisK he Prem β).2
    have huRepr : ∀ i α, (ex.basisH he Prem).repr ⟨u i, huIn i⟩ α = c i α := fun i α => by
      have hSub : (⟨u i, huIn i⟩ : ex.hSubspace he Prem) = ∑ α', c i α' • ex.basisH he Prem α' :=
        Subtype.ext rfl
      rw [hSub, map_sum]
      simp [Finsupp.single_apply]
    have hvRepr : ∀ i β, (ex.basisK he Prem).repr ⟨v i, hvIn i⟩ β = e i β := fun i β => by
      have hSub : (⟨v i, hvIn i⟩ : ex.kSubspace he Prem) = ∑ β', e i β' • ex.basisK he Prem β' :=
        Subtype.ext rfl
      rw [hSub, map_sum]
      simp [Finsupp.single_apply]
    refine ⟨d, u, v, ?_, ?_⟩
    · intro p hp; funext x
      by_cases hhA : h ∈ p.1 <;> by_cases hkA : k ∈ p.1
      · have hlNotO : l ∉ p.2 := by
          rw [heq p hp]; intro hlB
          rcases (Finset.mem_filter.mp hlB).2.2 with ⟨e', he', hle'⟩
          exact (hEnd.2.2 e' hle').elim (fun hh => he' (hh ▸ hhA)) (fun hk' => he' (hk' ▸ hkA))
        apply sub_eq_zero.mp
        rw [evalSubTNK_assemble_both_diff ex hk he d u v hhA hkA hlNotO x, hPairEval _ d u v huIn hvIn]
        have hEqZ : ∀ a : Fin (ex.rH he Prem) × Fin (ex.rK he Prem),
            (∑ i : Fin d, (ex.basisH he Prem).repr ⟨u i, huIn i⟩ a.1 *
              (ex.basisK he Prem).repr ⟨v i, hvIn i⟩ a.2) = Z a := fun ⟨α, β⟩ => by
          simp_rw [huRepr, hvRepr]; exact hce α β
        simp_rw [hEqZ]
        exact hZW _ (Submodule.subset_span ⟨p, hp, hhA, hkA, _, rfl⟩)
      · have hlO : l ∈ p.2 := by
          rw [heq p hp]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ l, ⟨h, hhA, hEnd.1⟩, ⟨k, hkA, hEnd.2.1⟩⟩
        apply sub_eq_zero.mp
        rw [evalSubTNK_assemble_hOnly_diff ex hk he d u v hhA hkA hlO x]
        exact huIn _ p hp hhA hkA _
      · have hlO : l ∈ p.2 := by
          rw [heq p hp]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ l, ⟨k, hkA, hEnd.2.1⟩, ⟨h, hhA, hEnd.1⟩⟩
        apply sub_eq_zero.mp
        rw [evalSubTNK_assemble_kOnly_diff ex hk he d u v hkA hhA hlO x]
        exact hvIn _ p hp hkA hhA _
      · have hOsub : p.2 ⊆ p.1.biUnion inc := by
          rw [heq p hp]; intro l' hl'
          rcases (Finset.mem_filter.mp hl').2.1 with ⟨e', he', hle'⟩
          exact Finset.mem_biUnion.mpr ⟨e', he', hle'⟩
        rw [evalSubTNK_assemble_neutral ex hk he d u v hOsub hhA hkA false x,
            evalSubTNK_assemble_neutral ex hk he d u v hOsub hhA hkA true x,
            hok p hp hhA hkA]
    · intro hEq
      have h0 : evalFullTNK inc (ex.assemble hk he d u v false) ∅ emptyLegAssign -
          evalFullTNK inc (ex.assemble hk he d u v true) ∅ emptyLegAssign = 0 :=
        sub_eq_zero.mpr (congrFun hEq emptyLegAssign)
      unfold evalFullTNK at h0
      rw [evalSubTNK_assemble_both_diff ex hk he d u v (Finset.mem_univ h) (Finset.mem_univ k)
          (Finset.notMem_empty l) emptyLegAssign] at h0
      have hxEq : (fun l' : ↥(∅ : Finset L) => updateOneDomNe ex.DomExt (Fin d)
          (fun (hEq : l'.1 = l) => (Finset.notMem_empty l) (hEq ▸ l'.2)) (emptyLegAssign l')) = emptyLegAssign :=
        funext fun l' => False.elim (Finset.notMem_empty l'.1 l'.2)
      rw [hxEq, hPairEval _ d u v huIn hvIn] at h0
      have hEqZ : ∀ a : Fin (ex.rH he Prem) × Fin (ex.rK he Prem),
          (∑ i : Fin d, (ex.basisH he Prem).repr ⟨u i, huIn i⟩ a.1 *
            (ex.basisK he Prem).repr ⟨v i, hvIn i⟩ a.2) = Z a := fun ⟨α, β⟩ => by
        simp_rw [huRepr, hvRepr]; exact hce α β
      simp_rw [hEqZ] at h0
      exact hZt h0

/-- **HEADLINE THEOREM 4B (`freeEdge_width_le`):**
Whenever a separating twin exists at SOME width `d` on a degree-2 leg `l`, one already exists at
width `d' ≤ 2 * min D_H D_K` (where `D_H, D_K` are the products of the other wire sizes at `h, k`)! -/
theorem freeEdge_width_le (ex : FixedExterior K inc h k l) (hk : h ≠ k)
    (he : Finset.univ.filter (fun e : E => l ∈ inc e) = {h, k})
    (Prem : Finset (Finset E × Finset L))
    (heq : ∀ p ∈ Prem, p.2 = boundaryLegs inc p.1)
    (hok : ex.NeutralInputsAgree Prem)
    (hEx : ∃ d : ℕ, ex.TwinAtWidth hk he Prem d) :
    ∃ d' : ℕ,
      d' ≤ 2 * min (Fintype.card (LegAssign ex.DomExt (inc h \ {l})))
                   (Fintype.card (LegAssign ex.DomExt (inc k \ {l}))) ∧
      ex.TwinAtWidth hk he Prem d' := by
  have hNotMem := (freeEdge_twin_iff ex hk he Prem heq hok).mp hEx
  have hrH_le : ex.rH he Prem ≤ 2 * Fintype.card (LegAssign ex.DomExt (inc h \ {l})) := by
    have h1 : Module.finrank K (ex.hSubspace he Prem) ≤ Module.finrank K (HSlice ex → K) :=
      Submodule.finrank_le _
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_bool] at h1
    exact h1
  have hrK_le : ex.rK he Prem ≤ 2 * Fintype.card (LegAssign ex.DomExt (inc k \ {l})) := by
    have h1 : Module.finrank K (ex.kSubspace he Prem) ≤ Module.finrank K (KSlice ex → K) :=
      Submodule.finrank_le _
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_bool] at h1
    exact h1
  rcases (not_mem_submodule_iff_exists_orth _ _).mp hNotMem with ⟨Z, hZW, hZt⟩
  let d' : ℕ := min (ex.rH he Prem) (ex.rK he Prem)
  have hd'_le : d' ≤ 2 * min (Fintype.card (LegAssign ex.DomExt (inc h \ {l})))
                             (Fintype.card (LegAssign ex.DomExt (inc k \ {l}))) := by
    dsimp only [d']; omega
  have hEnd := l_mem_inc_endpoints he
  have hFactor : ∃ (c : Fin d' → Fin (ex.rH he Prem) → K) (e : Fin d' → Fin (ex.rK he Prem) → K),
      ∀ α β, (∑ i : Fin d', c i α * e i β) = Z (α, β) := by
    by_cases hle : ex.rH he Prem ≤ ex.rK he Prem
    · have hd : d' = ex.rH he Prem := min_eq_left hle
      refine ⟨fun i α => if i.val = α.val then 1 else 0,
              fun i β => Z (⟨i.val, hd ▸ i.isLt⟩, β), fun α β => ?_⟩
      rw [Finset.sum_eq_single ⟨α.val, hd.symm ▸ α.isLt⟩]
      · simp
      · intro i _ hne; have hv : i.val ≠ α.val := fun h' => hne (Fin.ext h'); simp [hv]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · have hd : d' = ex.rK he Prem := min_eq_right (le_of_not_ge hle)
      refine ⟨fun i α => Z (α, ⟨i.val, hd ▸ i.isLt⟩),
              fun i β => if i.val = β.val then 1 else 0, fun α β => ?_⟩
      rw [Finset.sum_eq_single ⟨β.val, hd.symm ▸ β.isLt⟩]
      · simp
      · intro i _ hne; have hv : i.val ≠ β.val := fun h' => hne (Fin.ext h'); simp [hv]
      · intro h'; exact absurd (Finset.mem_univ _) h'
  rcases hFactor with ⟨c, e, hce⟩
  let u (i : Fin d') : HSlice ex → K := (∑ α : Fin (ex.rH he Prem), c i α • ex.basisH he Prem α).1
  let v (i : Fin d') : KSlice ex → K := (∑ β : Fin (ex.rK he Prem), e i β • ex.basisK he Prem β).1
  have huIn : ∀ i : Fin d', u i ∈ ex.hSubspace he Prem := fun i => (∑ α, c i α • ex.basisH he Prem α).2
  have hvIn : ∀ i : Fin d', v i ∈ ex.kSubspace he Prem := fun i => (∑ β, e i β • ex.basisK he Prem β).2
  have hPair : ∀ F : HSlice ex → KSlice ex → K,
      (∑ sh : HSlice ex, ∑ sk : KSlice ex, F sh sk * (∑ i : Fin d', u i sh * v i sk)) =
        ∑ p : Fin (ex.rH he Prem) × Fin (ex.rK he Prem), ex.restrictRow he Prem F p * Z p := by
    intro F
    have huE : ∀ i sh, u i sh = ∑ α, c i α * (ex.basisH he Prem α).1 sh := fun i sh => by
      simp [u, Finset.sum_apply, smul_eq_mul]
    have hvE : ∀ i sk, v i sk = ∑ β, e i β * (ex.basisK he Prem β).1 sk := fun i sk => by
      simp [v, Finset.sum_apply, smul_eq_mul]
    conv_rhs => rw [Fintype.sum_prod_type]; simp only [FixedExterior.restrictRow]
    simp_rw [← hce, Finset.sum_mul, Finset.mul_sum]
    let term sh sk i α β :=
      F sh sk * (ex.basisH he Prem α).1 sh * (ex.basisK he Prem β).1 sk * (c i α * e i β)
    calc (∑ sh, ∑ sk, ∑ i, F sh sk * (u i sh * v i sk))
        = ∑ sh, ∑ sk, ∑ i, ∑ α, ∑ β, term sh sk i α β := by
          refine Finset.sum_congr rfl fun sh _ => Finset.sum_congr rfl fun sk _ =>
            Finset.sum_congr rfl fun i _ => ?_
          rw [huE i sh, hvE i sk, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun β _ => by dsimp only [term]; ring
      _ = ∑ sh, ∑ sk, ∑ α, ∑ i, ∑ β, term sh sk i α β :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ sh, ∑ sk, ∑ α, ∑ β, ∑ i, term sh sk i α β :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ sh, ∑ α, ∑ sk, ∑ β, ∑ i, term sh sk i α β :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ α, ∑ sh, ∑ sk, ∑ β, ∑ i, term sh sk i α β := Finset.sum_comm
      _ = ∑ α, ∑ sh, ∑ β, ∑ sk, ∑ i, term sh sk i α β :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ α, ∑ β, ∑ sh, ∑ sk, ∑ i, term sh sk i α β :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  refine ⟨d', hd'_le, u, v, ?_, ?_⟩
  · intro p hp; funext x
    by_cases hhA : h ∈ p.1 <;> by_cases hkA : k ∈ p.1
    · have hlNotO : l ∉ p.2 := by
        rw [heq p hp]; intro hlB
        rcases (Finset.mem_filter.mp hlB).2.2 with ⟨e', he', hle'⟩
        exact (hEnd.2.2 e' hle').elim (fun hh => he' (hh ▸ hhA)) (fun hk' => he' (hk' ▸ hkA))
      apply sub_eq_zero.mp
      rw [evalSubTNK_assemble_both_diff ex hk he d' u v hhA hkA hlNotO x, hPair]
      exact hZW _ (Submodule.subset_span ⟨p, hp, hhA, hkA, _, rfl⟩)
    · have hlO : l ∈ p.2 := by
        rw [heq p hp]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ l, ⟨h, hhA, hEnd.1⟩, ⟨k, hkA, hEnd.2.1⟩⟩
      apply sub_eq_zero.mp
      rw [evalSubTNK_assemble_hOnly_diff ex hk he d' u v hhA hkA hlO x]
      exact huIn _ p hp hhA hkA _
    · have hlO : l ∈ p.2 := by
        rw [heq p hp]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ l, ⟨k, hkA, hEnd.2.1⟩, ⟨h, hhA, hEnd.1⟩⟩
      apply sub_eq_zero.mp
      rw [evalSubTNK_assemble_kOnly_diff ex hk he d' u v hkA hhA hlO x]
      exact hvIn _ p hp hkA hhA _
    · have hOsub : p.2 ⊆ p.1.biUnion inc := by
        rw [heq p hp]; intro l' hl'
        rcases (Finset.mem_filter.mp hl').2.1 with ⟨e', he', hle'⟩
        exact Finset.mem_biUnion.mpr ⟨e', he', hle'⟩
      rw [evalSubTNK_assemble_neutral ex hk he d' u v hOsub hhA hkA false x,
          evalSubTNK_assemble_neutral ex hk he d' u v hOsub hhA hkA true x,
          hok p hp hhA hkA]
  · intro hEq
    have h0 : evalFullTNK inc (ex.assemble hk he d' u v false) ∅ emptyLegAssign -
        evalFullTNK inc (ex.assemble hk he d' u v true) ∅ emptyLegAssign = 0 :=
      sub_eq_zero.mpr (congrFun hEq emptyLegAssign)
    unfold evalFullTNK at h0
    rw [evalSubTNK_assemble_both_diff ex hk he d' u v (Finset.mem_univ h) (Finset.mem_univ k)
        (Finset.notMem_empty l) emptyLegAssign] at h0
    have hxEq : (fun l' : ↥(∅ : Finset L) => updateOneDomNe ex.DomExt (Fin d')
        (fun (hEq : l'.1 = l) => (Finset.notMem_empty l) (hEq ▸ l'.2)) (emptyLegAssign l')) = emptyLegAssign :=
      funext fun l' => False.elim (Finset.notMem_empty l'.1 l'.2)
    rw [hxEq, hPair] at h0
    exact hZt h0

end FreeEdgeCore

/-! ### 4b. Path-3 Kronecker Obstruction (`path3_kronecker_obstruction`) -/

/-- **HEADLINE THEOREM 4C (`path3_kronecker_obstruction`):**
1. Intertwiners `(p, q, r)` between length-3 paired paths `(I, A), (I, B)` and `(I, A'), (I, B')`
   force `p = q = r` and simultaneous similarity `p A = A' p ∧ p B = B' p` (wild classification).
2. Explicit `2 × 2` nilpotent pair `(N, N)` vs `(N, Nᵀ)`: `N` and `Nᵀ` are conjugate via the swap
   involution `S` (identical individual pencil types `(I, N) ≃ (I, Nᵀ)`), yet
   `tr(N * N) = 0 ≠ 1 = tr(Nᵀ * N)`. -/
theorem path3_kronecker_obstruction :
    (∀ {K : Type} [Field K] {n : ℕ} (A B A' B' p q r : Matrix (Fin n) (Fin n) K),
      (p * 1 = 1 * q ∧ p * A = A' * q ∧ q * 1 = 1 * r ∧ q * B = B' * r) ↔
        (p = q ∧ q = r ∧ p * A = A' * p ∧ p * B = B' * p)) ∧
    (let N : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
     let S : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 1, 0]
     S * S = 1 ∧ S * N * S = Nᵀ ∧
     (N * N).trace = 0 ∧ (Nᵀ * N).trace = 1 ∧ (N * N).trace ≠ (Nᵀ * N).trace) := by
  refine ⟨?_, ?_⟩
  · intro K _ n A B A' B' p q r
    constructor
    · rintro ⟨hpq, hA, hqr, hB⟩
      rw [Matrix.mul_one, Matrix.one_mul] at hpq hqr
      subst hpq; subst hqr
      exact ⟨rfl, rfl, hA, hB⟩
    · rintro ⟨rfl, rfl, hA, hB⟩
      exact ⟨by simp, hA, by simp, hB⟩
  · intro N S
    have hSS : S * S = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
    have hSNS : S * N * S = Nᵀ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S, N, Matrix.mul_apply, Fin.sum_univ_two]
    have hTr0 : (N * N).trace = 0 := by
      simp [Matrix.trace, Matrix.diag, N, Matrix.mul_apply, Fin.sum_univ_two]
    have hTr1 : (Nᵀ * N).trace = 1 := by
      simp [Matrix.trace, Matrix.diag, N, Matrix.mul_apply, Fin.sum_univ_two]
    exact ⟨hSS, hSNS, hTr0, hTr1, by rw [hTr0, hTr1]; norm_num⟩

/-! ### 4c. Finite-Field Specialization of Finitely Generated `ℤ`-Algebras & Long-Arm Double-Coset Criterion -/

/-- `ℤ` is a Jacobson ring (every nonzero prime ideal is maximal, and `⊥` is the intersection of
all `(p)` for primes `p`). -/
private lemma int_isJacobsonRing : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases hBot : P = ⊥
  · subst hBot
    apply le_antisymm _ bot_le
    intro x hx
    rw [Ideal.mem_bot]
    by_contra hx0
    rcases Nat.exists_infinite_primes (x.natAbs + 1) with ⟨p, hpgt, hpPrime⟩
    have hpInt : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpPrime
    let M : Ideal ℤ := Ideal.span {(p : ℤ)}
    have hMp : M.IsPrime :=
      (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hpPrime.ne_zero)).mpr hpInt
    have hMne : M ≠ ⊥ := fun h =>
      hpPrime.ne_zero (Int.natCast_eq_zero.mp (Ideal.span_singleton_eq_bot.mp h))
    have hMmax : M.IsMaximal := by
      have : M.IsPrime := hMp
      exact IsPrime.to_maximal_ideal hMne
    have hxM : x ∈ M := (Ideal.mem_sInf.mp hx) ⟨bot_le, hMmax⟩
    have hdvd : (p : ℤ) ∣ x := Ideal.mem_span_singleton.mp hxM
    have hdvdNat : p ∣ x.natAbs := Int.natCast_dvd.mp hdvd
    have hle : p ≤ x.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hx0) hdvdNat
    omega
  · have hMax : P.IsMaximal := by
      have : P.IsPrime := hP
      exact IsPrime.to_maximal_ideal hBot
    exact @Ideal.jacobson_eq_self_of_isMaximal ℤ _ P hMax

/-- **Finite-field specialization lemma (`finite_quotient_of_adjoin_int`):**
For ANY field `K` and ANY finite set `S₀ : Finset K`, the finitely generated `ℤ`-subalgebra
`R = Algebra.adjoin ℤ (S₀ : Set K)` admits a ring homomorphism `φ : R →+* F` into a **FINITE FIELD** `F`! -/
theorem finite_quotient_of_adjoin_int {K : Type} [Field K] (S₀ : Finset K) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F),
      Nonempty (Algebra.adjoin ℤ (S₀ : Set K) →+* F) := by
  have : IsJacobsonRing ℤ := int_isJacobsonRing
  let R : Subalgebra ℤ K := Algebra.adjoin ℤ (S₀ : Set K)
  have hNontriv : Nontrivial R := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  obtain ⟨m, hm⟩ := @Ideal.exists_maximal R _ hNontriv
  let F : Type := R ⧸ m
  let : Field F := @Ideal.Quotient.field R _ m hm
  let : Algebra ℤ F := Ideal.Quotient.algebra ℤ
  have : Algebra.FiniteType ℤ R :=
    (Subalgebra.fg_iff_finiteType R).mp (Subalgebra.fg_adjoin_finset S₀)
  have hFT_F : Algebra.FiniteType ℤ F :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ m) (Ideal.Quotient.mkₐ_surjective ℤ m)
  have hFinMod : Module.Finite ℤ F := finite_of_finite_type_of_isJacobsonRing ℤ F
  have hInt : (algebraMap ℤ F).IsIntegral := by
    obtain ⟨ι, hι, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial'.mp hFT_F
    rw [← f.comp_algebraMap]
    exact MvPolynomial.comp_C_integral_of_surjective_of_isJacobsonRing f.toRingHom hf
  have hNotInj : ¬ Function.Injective (algebraMap ℤ F) := by
    intro hInj
    have h2ne : (2 : F) ≠ 0 := by
      intro h0
      have hEq : algebraMap ℤ F 2 = algebraMap ℤ F 0 := by simpa using h0
      exact absurd (hInj hEq) (by decide)
    rcases hInt (2 : F)⁻¹ with ⟨p, hpMonic, hpEval⟩
    set n : ℕ := p.natDegree
    have hScaled : (2 : F) ^ n * Polynomial.eval₂ (algebraMap ℤ F) (2 : F)⁻¹ p = 0 := by
      rw [hpEval, mul_zero]
    rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum] at hScaled
    have hTerm : ∀ i ∈ Finset.range (n + 1),
        (2 : F) ^ n * (algebraMap ℤ F (p.coeff i) * ((2 : F)⁻¹) ^ i) =
          algebraMap ℤ F (p.coeff i) * (2 : F) ^ (n - i) := by
      intro i hi
      have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [inv_pow]
      calc (2 : F) ^ n * (algebraMap ℤ F (p.coeff i) * ((2 : F) ^ i)⁻¹)
          = algebraMap ℤ F (p.coeff i) * ((2 : F) ^ (n - i) * (2 : F) ^ i * ((2 : F) ^ i)⁻¹) := by
            rw [← pow_add, Nat.sub_add_cancel hle]; ring
        _ = algebraMap ℤ F (p.coeff i) * (2 : F) ^ (n - i) := by
            rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero i h2ne), mul_one]
    rw [Finset.sum_congr rfl hTerm, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
        hpMonic.coeff_natDegree, map_one] at hScaled
    have hEvenSum : (∑ i ∈ Finset.range n, algebraMap ℤ F (p.coeff i) * (2 : F) ^ (n - i)) =
        algebraMap ℤ F (2 * ∑ i ∈ Finset.range n, p.coeff i * (2 : ℤ) ^ (n - i - 1)) := by
      rw [map_mul, map_sum]
      simp only [map_mul, map_pow, map_ofNat]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i hi
      have hlt : i < n := Finset.mem_range.mp hi
      have hexp : n - i = (n - i - 1) + 1 := by omega
      conv_lhs => rw [hexp, pow_succ]
      ring
    rw [hEvenSum] at hScaled
    have hMap0 : algebraMap ℤ F (2 * (∑ i ∈ Finset.range n, p.coeff i * (2 : ℤ) ^ (n - i - 1)) + 1) =
        algebraMap ℤ F 0 := by
      rw [map_add, map_one, map_zero]; exact hScaled
    have hZ0 := hInj hMap0
    omega
  have hExDiff : ∃ a b : ℤ, a ≠ b ∧ algebraMap ℤ F a = algebraMap ℤ F b := by
    by_contra hAll; push Not at hAll; exact hNotInj fun a b h => by_contra fun hne => hAll a b hne h
  rcases hExDiff with ⟨a, b, hab, hEqAB⟩
  let d : ℕ := (a - b).natAbs
  have hdPos : 0 < d := Int.natAbs_pos.mpr (sub_ne_zero.mpr hab)
  have hdZero : (d : F) = 0 := by
    have hSub0 : algebraMap ℤ F (a - b) = 0 := by rw [map_sub, hEqAB, sub_self]
    rcases Int.natAbs_eq (a - b) with hPos | hNeg
    · rw [hPos] at hSub0; simpa [d] using hSub0
    · rw [hNeg, map_neg] at hSub0; simpa [d] using neg_eq_zero.mp hSub0
  have hdSmul : ∀ y : F, (d : ℤ) • y = 0 := fun y => by
    rw [zsmul_eq_mul, Int.cast_natCast, hdZero, zero_mul]
  rcases hFinMod.fg_top with ⟨s, hs⟩
  let Φ : (↥s → Fin d) → F := fun c => ∑ g : ↥s, ((c g).val : ℤ) • g.1
  have hSurj : Function.Surjective Φ := by
    intro y
    have hy : y ∈ Submodule.span ℤ (s : Set F) := by rw [hs]; trivial
    rw [Submodule.mem_span_finset] at hy
    rcases hy with ⟨c, _, rfl⟩
    let cMod : ↥s → Fin d := fun g =>
      ⟨(c g.1 % (d : ℤ)).toNat, by
        have hnn : 0 ≤ c g.1 % (d : ℤ) := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hdPos))
        have hlt : c g.1 % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hdPos)
        omega⟩
    refine ⟨cMod, ?_⟩
    dsimp only [Φ]
    rw [← Finset.sum_coe_sort s (fun g => c g • g)]
    apply Finset.sum_congr rfl; intro g _
    have hnn : 0 ≤ c g.1 % (d : ℤ) := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hdPos))
    have hToNat : ((cMod g).val : ℤ) = c g.1 % (d : ℤ) := Int.toNat_of_nonneg hnn
    rw [hToNat]
    have hDiv := Int.emod_add_mul_ediv (c g.1) (d : ℤ)
    calc (c g.1 % (d : ℤ)) • g.1
        = (c g.1 % (d : ℤ)) • g.1 + (c g.1 / (d : ℤ)) • ((d : ℤ) • g.1) := by
          rw [hdSmul, smul_zero, add_zero]
      _ = (c g.1 % (d : ℤ) + (d : ℤ) * (c g.1 / (d : ℤ))) • g.1 := by
          rw [add_smul, mul_comm (d : ℤ), mul_smul]
      _ = c g.1 • g.1 := by rw [hDiv]
  have hFinF : Finite F := Finite.of_surjective Φ hSurj
  exact ⟨F, inferInstance, hFinF, ⟨Ideal.Quotient.mk m⟩⟩

/-- Separate-hub generalized theta problem (`14c-long-arms.md`):
`numArms` parallel arms of lengths `armLen a`, with arm-interval premises, source-hub prefix
premises, and sink-hub suffix premises. -/
structure SeparateThetaProblem where
  numArms : ℕ
  armLen : Fin numArms → ℕ
  intervals : Finset (Σ a : Fin numArms, Fin (armLen a + 1) × Fin (armLen a + 1))
  srcPrems : Finset (∀ a : Fin numArms, Fin (armLen a + 1))
  snkPrems : Finset (∀ a : Fin numArms, Fin (armLen a + 1))

/-- Equivalence relation on cuts `Fin (P.armLen a + 1)` generated by interval premises on arm `a`. -/
def SeparateThetaProblem.cutRel (P : SeparateThetaProblem) (a : Fin P.numArms)
    (j l : Fin (P.armLen a + 1)) : Prop :=
  ⟨a, (j, l)⟩ ∈ P.intervals

/-- Quotient of cuts on arm `a` by interval identifications. -/
abbrev SeparateThetaProblem.CutClass (P : SeparateThetaProblem) (a : Fin P.numArms) : Type :=
  Quot (P.cutRel a)

/-- Non-identity cut classes on arm `a` (generators of arm `a`'s prefix free group). -/
abbrev SeparateThetaProblem.NonTrivClass (P : SeparateThetaProblem) (a : Fin P.numArms) : Type :=
  { q : P.CutClass a // q ≠ Quot.mk (P.cutRel a) 0 }

/-- Prefix free group `F_a` on arm `a`. -/
abbrev SeparateThetaProblem.ArmFreeGroup (P : SeparateThetaProblem) (a : Fin P.numArms) : Type :=
  FreeGroup (P.NonTrivClass a)

/-- Product prefix group `∏_a F_a`. -/
abbrev SeparateThetaProblem.ArmProdGroup (P : SeparateThetaProblem) : Type :=
  ∀ a : Fin P.numArms, P.ArmFreeGroup a

open Classical in
/-- Prefix element `p_{a, j} ∈ F_a` attached to cut `j` on arm `a` (`p_{a, 0} = 1`). -/
noncomputable def SeparateThetaProblem.prefixElem (P : SeparateThetaProblem)
    (a : Fin P.numArms) (j : Fin (P.armLen a + 1)) : P.ArmFreeGroup a :=
  if h : Quot.mk (P.cutRel a) j = Quot.mk (P.cutRel a) 0 then 1
  else FreeGroup.of ⟨Quot.mk (P.cutRel a) j, h⟩

lemma SeparateThetaProblem.prefixElem_zero (P : SeparateThetaProblem) (a : Fin P.numArms) :
    P.prefixElem a 0 = 1 := by
  unfold SeparateThetaProblem.prefixElem; simp

lemma SeparateThetaProblem.prefixElem_eq_of_interval (P : SeparateThetaProblem)
    {a : Fin P.numArms} {j l : Fin (P.armLen a + 1)}
    (h : (⟨a, (j, l)⟩ : Σ a : Fin P.numArms, Fin (P.armLen a + 1) × Fin (P.armLen a + 1)) ∈ P.intervals) :
    P.prefixElem a j = P.prefixElem a l := by
  have hq : Quot.mk (P.cutRel a) j = Quot.mk (P.cutRel a) l := Quot.sound h
  unfold SeparateThetaProblem.prefixElem
  generalize Quot.mk (P.cutRel a) j = q₁ at hq ⊢
  subst hq; rfl

/-- Source prefix tuple `s(c) ∈ ∏_a F_a`. -/
noncomputable def SeparateThetaProblem.sElem (P : SeparateThetaProblem)
    (c : ∀ a : Fin P.numArms, Fin (P.armLen a + 1)) : P.ArmProdGroup :=
  fun a => P.prefixElem a (c a)

/-- Sink suffix tuple `t(c) = (p_{a, len a} * p_{a, c a}⁻¹)_a ∈ ∏_a F_a`. -/
noncomputable def SeparateThetaProblem.tElem (P : SeparateThetaProblem)
    (c : ∀ a : Fin P.numArms, Fin (P.armLen a + 1)) : P.ArmProdGroup :=
  fun a => P.prefixElem a (Fin.last (P.armLen a)) * (P.prefixElem a (c a))⁻¹

/-- Full arm-product tuple `v = (p_{a, len a})_a ∈ ∏_a F_a`. -/
noncomputable def SeparateThetaProblem.vElem (P : SeparateThetaProblem) : P.ArmProdGroup :=
  fun a => P.prefixElem a (Fin.last (P.armLen a))

/-- Reference double-coset center `u = t(t₀) * s(s₀)`. -/
noncomputable def SeparateThetaProblem.uElem (P : SeparateThetaProblem)
    (s₀ t₀ : ∀ a : Fin P.numArms, Fin (P.armLen a + 1)) : P.ArmProdGroup :=
  P.tElem t₀ * P.sElem s₀

/-- Right-action subgroup `H = ⟨s(s₀)⁻¹ * s(c) | c ∈ srcPrems⟩`. -/
def SeparateThetaProblem.HSubgroup (P : SeparateThetaProblem)
    (s₀ : ∀ a : Fin P.numArms, Fin (P.armLen a + 1)) : Subgroup P.ArmProdGroup :=
  Subgroup.closure { w | ∃ c ∈ P.srcPrems, w = (P.sElem s₀)⁻¹ * P.sElem c }

/-- Left-action subgroup `G = ⟨t(c) * t(t₀)⁻¹ | c ∈ snkPrems⟩`. -/
def SeparateThetaProblem.GSubgroup (P : SeparateThetaProblem)
    (t₀ : ∀ a : Fin P.numArms, Fin (P.armLen a + 1)) : Subgroup P.ArmProdGroup :=
  Subgroup.closure { w | ∃ c ∈ P.snkPrems, w = P.tElem c * (P.tElem t₀)⁻¹ }

/-- Recursive prefix product helper for invertible arm matrices. -/
private def armPrefixGo {K : Type} [Field K] {m : ℕ} {len : Fin m → ℕ} {d : Fin m → ℕ}
    (A : ∀ a : Fin m, Fin (len a) → (Matrix (Fin (d a)) (Fin (d a)) K)ˣ)
    (a : Fin m) : ∀ n : ℕ, n ≤ len a → (Matrix (Fin (d a)) (Fin (d a)) K)ˣ
  | 0, _ => 1
  | n + 1, hn => A a ⟨n, hn⟩ * armPrefixGo A a n (Nat.le_of_succ_le hn)

/-- Ordered prefix product of invertible arm matrices up to cut `j`. -/
def armPrefix {K : Type} [Field K] {m : ℕ} {len : Fin m → ℕ} {d : Fin m → ℕ}
    (A : ∀ a : Fin m, Fin (len a) → (Matrix (Fin (d a)) (Fin (d a)) K)ˣ)
    (a : Fin m) (j : Fin (len a + 1)) : (Matrix (Fin (d a)) (Fin (d a)) K)ˣ :=
  armPrefixGo A a j.val (Nat.lt_succ_iff.mp j.isLt)

/-- Ring-valued recursive prefix product helper (for finite-field specialization). -/
private def matPrefixGo {R : Type} [CommRing R] {m : ℕ} {len : Fin m → ℕ} {d : Fin m → ℕ}
    (M : ∀ a : Fin m, Fin (len a) → Matrix (Fin (d a)) (Fin (d a)) R)
    (a : Fin m) : ∀ n : ℕ, n ≤ len a → Matrix (Fin (d a)) (Fin (d a)) R
  | 0, _ => 1
  | n + 1, hn => M a ⟨n, hn⟩ * matPrefixGo M a n (Nat.le_of_succ_le hn)

/-- Ring-valued recursive inverse-prefix product helper. -/
private def matPrefixInvGo {R : Type} [CommRing R] {m : ℕ} {len : Fin m → ℕ} {d : Fin m → ℕ}
    (Minv : ∀ a : Fin m, Fin (len a) → Matrix (Fin (d a)) (Fin (d a)) R)
    (a : Fin m) : ∀ n : ℕ, n ≤ len a → Matrix (Fin (d a)) (Fin (d a)) R
  | 0, _ => 1
  | n + 1, hn => matPrefixInvGo Minv a n (Nat.le_of_succ_le hn) * Minv a ⟨n, hn⟩

/-- Segment product from cut `j` to cut `l`: `armPrefix l * (armPrefix j)⁻¹`. -/
def armSeg {K : Type} [Field K] {m : ℕ} {len : Fin m → ℕ} {d : Fin m → ℕ}
    (A : ∀ a : Fin m, Fin (len a) → (Matrix (Fin (d a)) (Fin (d a)) K)ˣ)
    (a : Fin m) (j l : Fin (len a + 1)) : (Matrix (Fin (d a)) (Fin (d a)) K)ˣ :=
  armPrefix A a l * (armPrefix A a j)⁻¹

/-- Kronecker left action of a tuple of arm matrices on a hub vector. -/
def kronMulVec {K : Type} [CommSemiring K] {m : ℕ} {d : Fin m → ℕ}
    (M : ∀ a : Fin m, Matrix (Fin (d a)) (Fin (d a)) K)
    (x : (∀ a : Fin m, Fin (d a)) → K) : (∀ a : Fin m, Fin (d a)) → K :=
  fun i => ∑ j : (∀ a : Fin m, Fin (d a)), (∏ a : Fin m, M a (i a) (j a)) * x j

/-- Kronecker right action of a tuple of arm matrices on a hub covector. -/
def kronVecMul {K : Type} [CommSemiring K] {m : ℕ} {d : Fin m → ℕ}
    (y : (∀ a : Fin m, Fin (d a)) → K)
    (M : ∀ a : Fin m, Matrix (Fin (d a)) (Fin (d a)) K) : (∀ a : Fin m, Fin (d a)) → K :=
  fun j => ∑ i : (∀ a : Fin m, Fin (d a)), y i * (∏ a : Fin m, M a (i a) (j a))

private lemma kronMulVec_one {K : Type} [CommSemiring K] {m : ℕ} {d : Fin m → ℕ}
    (x : (∀ a : Fin m, Fin (d a)) → K) :
    kronMulVec (fun _ => (1 : Matrix _ _ K)) x = x := by
  funext i; unfold kronMulVec
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hne
    have hEx : ∃ a : Fin m, i a ≠ j a := by
      by_contra hall; push Not at hall; exact hne (funext hall).symm
    rcases hEx with ⟨a, ha⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha]), zero_mul]
  · intro h'; exact absurd (Finset.mem_univ i) h'

private lemma kronVecMul_one {K : Type} [CommSemiring K] {m : ℕ} {d : Fin m → ℕ}
    (y : (∀ a : Fin m, Fin (d a)) → K) :
    kronVecMul y (fun _ => (1 : Matrix _ _ K)) = y := by
  funext j; unfold kronVecMul
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hne
    have hEx : ∃ a : Fin m, i a ≠ j a := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rcases hEx with ⟨a, ha⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha]), mul_zero]
  · intro h'; exact absurd (Finset.mem_univ j) h'

private lemma kronMulVec_mul {K : Type} [CommSemiring K] {m : ℕ} {d : Fin m → ℕ}
    (M N : ∀ a : Fin m, Matrix (Fin (d a)) (Fin (d a)) K)
    (x : (∀ a : Fin m, Fin (d a)) → K) :
    kronMulVec (fun a => M a * N a) x = kronMulVec M (kronMulVec N x) := by
  funext i; unfold kronMulVec
  simp_rw [Matrix.mul_apply, Fintype.prod_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.prod_mul_distrib]; ring

private lemma kronVecMul_mul {K : Type} [CommSemiring K] {m : ℕ} {d : Fin m → ℕ}
    (y : (∀ a : Fin m, Fin (d a)) → K)
    (M N : ∀ a : Fin m, Matrix (Fin (d a)) (Fin (d a)) K) :
    kronVecMul y (fun a => M a * N a) = kronVecMul (kronVecMul y M) N := by
  funext j; unfold kronVecMul
  simp_rw [Matrix.mul_apply, Fintype.prod_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.prod_mul_distrib]; ring

private lemma dotProduct_kronVecMul {K : Type} [CommSemiring K] {m : ℕ} {d : Fin m → ℕ}
    (y x : (∀ a : Fin m, Fin (d a)) → K)
    (M : ∀ a : Fin m, Matrix (Fin (d a)) (Fin (d a)) K) :
    dotProduct (kronVecMul y M) x = dotProduct y (kronMulVec M x) := by
  simp only [dotProduct, kronVecMul, kronMulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- An invertible-arm separating twin for `P` over a field `K`. -/
def InvertibleArmTwin (K : Type) [Field K] (P : SeparateThetaProblem) : Prop :=
  ∃ (d : Fin P.numArms → ℕ)
    (A₀ A₁ : ∀ a : Fin P.numArms, Fin (P.armLen a) → (Matrix (Fin (d a)) (Fin (d a)) K)ˣ)
    (x₀ x₁ y₀ y₁ : (∀ a : Fin P.numArms, Fin (d a)) → K),
    (∀ iv ∈ P.intervals, armSeg A₀ iv.1 iv.2.1 iv.2.2 = armSeg A₁ iv.1 iv.2.1 iv.2.2) ∧
    (∀ c ∈ P.srcPrems,
      kronMulVec (fun a => (armPrefix A₀ a (c a)).1) x₀ =
        kronMulVec (fun a => (armPrefix A₁ a (c a)).1) x₁) ∧
    (∀ c ∈ P.snkPrems,
      kronVecMul y₀ (fun a => (armSeg A₀ a (c a) (Fin.last (P.armLen a))).1) =
        kronVecMul y₁ (fun a => (armSeg A₁ a (c a) (Fin.last (P.armLen a))).1)) ∧
    dotProduct y₀ (kronMulVec (fun a => (armPrefix A₀ a (Fin.last (P.armLen a))).1) x₀) ≠
      dotProduct y₁ (kronMulVec (fun a => (armPrefix A₁ a (Fin.last (P.armLen a))).1) x₁)

/-- Key algebraic lemma over ANY field `F`: an invertible-arm twin over `F` induces a homomorphism
into `∀ a, (Matrix (Fin (d a)) (Fin (d a)) F)ˣ` separating `P.vElem` from `G * {u} * H`! -/
private lemma invertibleArmTwin_separates_doubleCoset {F : Type} [Field F]
    (P : SeparateThetaProblem)
    {s₀ t₀ : ∀ a : Fin P.numArms, Fin (P.armLen a + 1)}
    (hs₀ : s₀ ∈ P.srcPrems) (ht₀ : t₀ ∈ P.snkPrems)
    (d : Fin P.numArms → ℕ)
    (A₀ A₁ : ∀ a : Fin P.numArms, Fin (P.armLen a) → (Matrix (Fin (d a)) (Fin (d a)) F)ˣ)
    (x₀ x₁ y₀ y₁ : (∀ a : Fin P.numArms, Fin (d a)) → F)
    (hIv : ∀ iv ∈ P.intervals, armSeg A₀ iv.1 iv.2.1 iv.2.2 = armSeg A₁ iv.1 iv.2.1 iv.2.2)
    (hSrc : ∀ c ∈ P.srcPrems,
      kronMulVec (fun a => (armPrefix A₀ a (c a)).1) x₀ =
        kronMulVec (fun a => (armPrefix A₁ a (c a)).1) x₁)
    (hSnk : ∀ c ∈ P.snkPrems,
      kronVecMul y₀ (fun a => (armSeg A₀ a (c a) (Fin.last (P.armLen a))).1) =
        kronVecMul y₁ (fun a => (armSeg A₁ a (c a) (Fin.last (P.armLen a))).1))
    (hGap : dotProduct y₀ (kronMulVec (fun a => (armPrefix A₀ a (Fin.last (P.armLen a))).1) x₀) ≠
      dotProduct y₁ (kronMulVec (fun a => (armPrefix A₁ a (Fin.last (P.armLen a))).1) x₁)) :
    ∃ ψ : ∀ a : Fin P.numArms, P.ArmFreeGroup a →* (Matrix (Fin (d a)) (Fin (d a)) F)ˣ,
      let Ψ : P.ArmProdGroup →* (∀ a, (Matrix (Fin (d a)) (Fin (d a)) F)ˣ) :=
        MonoidHom.pi fun a => (ψ a).comp (Pi.evalMonoidHom _ a)
      ∀ g ∈ P.GSubgroup t₀, ∀ h ∈ P.HSubgroup s₀,
        Ψ P.vElem ≠ Ψ g * Ψ (P.uElem s₀ t₀) * Ψ h := by
  classical
  let p (a : Fin P.numArms) (j : Fin (P.armLen a + 1)) : (Matrix (Fin (d a)) (Fin (d a)) F)ˣ :=
    (armPrefix A₀ a j)⁻¹ * armPrefix A₁ a j
  have hp0 : ∀ a, p a 0 = 1 := fun a => by simp [p, armPrefix, armPrefixGo]
  have hpIv : ∀ a j l, P.cutRel a j l → p a j = p a l := by
    intro a j l hrel
    have hEq := hIv ⟨a, (j, l)⟩ hrel
    unfold armSeg at hEq
    have h1 : (armPrefix A₀ a l)⁻¹ * (armPrefix A₀ a l * (armPrefix A₀ a j)⁻¹) * armPrefix A₁ a j =
        (armPrefix A₀ a l)⁻¹ * (armPrefix A₁ a l * (armPrefix A₁ a j)⁻¹) * armPrefix A₁ a j := by
      rw [hEq]
    simpa [p, mul_assoc] using h1
  let liftClass (a : Fin P.numArms) : P.CutClass a → (Matrix (Fin (d a)) (Fin (d a)) F)ˣ :=
    Quot.lift (p a) (hpIv a)
  let ψ (a : Fin P.numArms) : P.ArmFreeGroup a →* (Matrix (Fin (d a)) (Fin (d a)) F)ˣ :=
    FreeGroup.lift fun q => liftClass a q.1
  let Ψ : P.ArmProdGroup →* (∀ a, (Matrix (Fin (d a)) (Fin (d a)) F)ˣ) :=
    MonoidHom.pi fun a => (ψ a).comp (Pi.evalMonoidHom _ a)
  have hψPrefix : ∀ a j, ψ a (P.prefixElem a j) = p a j := by
    intro a j
    unfold SeparateThetaProblem.prefixElem
    split_ifs with hq
    · rw [map_one]
      have h1 : liftClass a (Quot.mk (P.cutRel a) j) = liftClass a (Quot.mk (P.cutRel a) 0) :=
        congrArg (liftClass a) hq
      exact (h1.trans (hp0 a)).symm
    · simp [ψ, liftClass]
  have hΨs : ∀ c a, Ψ (P.sElem c) a = p a (c a) := fun c a => hψPrefix a (c a)
  have hΨt : ∀ c a, Ψ (P.tElem c) a = p a (Fin.last (P.armLen a)) * (p a (c a))⁻¹ := fun c a => by
    change ψ a (P.prefixElem a (Fin.last (P.armLen a)) * (P.prefixElem a (c a))⁻¹) = _
    rw [map_mul, map_inv, hψPrefix, hψPrefix]
  let y'₀ := kronVecMul y₀ (fun a => (armPrefix A₀ a (Fin.last (P.armLen a))).1)
  let y'₁ := kronVecMul y₁ (fun a => (armPrefix A₀ a (Fin.last (P.armLen a))).1)
  have hSrcNorm : ∀ c ∈ P.srcPrems, x₀ = kronMulVec (fun a => (Ψ (P.sElem c) a).1) x₁ := by
    intro c hc
    have hEq := congrArg (kronMulVec (fun a => ((armPrefix A₀ a (c a))⁻¹).1)) (hSrc c hc)
    rw [← kronMulVec_mul, ← kronMulVec_mul] at hEq
    have hL : (fun a => ((armPrefix A₀ a (c a))⁻¹).1 * (armPrefix A₀ a (c a)).1) = fun _ => 1 :=
      funext fun a => Units.inv_mul (armPrefix A₀ a (c a))
    have hR : (fun a => ((armPrefix A₀ a (c a))⁻¹).1 * (armPrefix A₁ a (c a)).1) =
        fun a => (Ψ (P.sElem c) a).1 := funext fun a => by rw [hΨs c a]; rfl
    rw [hL, kronMulVec_one, hR] at hEq
    exact hEq
  have hSnkNorm : ∀ c ∈ P.snkPrems, y'₀ = kronVecMul y'₁ (fun a => (Ψ (P.tElem c) a).1) := by
    intro c hc
    have hEq := congrArg (fun z => kronVecMul z (fun a => (armPrefix A₀ a (c a)).1)) (hSnk c hc)
    rw [← kronVecMul_mul, ← kronVecMul_mul] at hEq
    have hL : (fun a => (armSeg A₀ a (c a) (Fin.last (P.armLen a))).1 * (armPrefix A₀ a (c a)).1) =
        fun a => (armPrefix A₀ a (Fin.last (P.armLen a))).1 := funext fun a => by
      change (armPrefix A₀ a (Fin.last (P.armLen a)) * (armPrefix A₀ a (c a))⁻¹ * armPrefix A₀ a (c a)).1 = _
      rw [mul_assoc, inv_mul_cancel, mul_one]
    have hR : kronVecMul y₁ (fun a => (armSeg A₁ a (c a) (Fin.last (P.armLen a))).1 * (armPrefix A₀ a (c a)).1) =
        kronVecMul y'₁ (fun a => (Ψ (P.tElem c) a).1) := by
      dsimp only [y'₁]
      rw [← kronVecMul_mul]
      congr 1; funext a
      rw [hΨt c a]
      change (armPrefix A₁ a (Fin.last (P.armLen a)) * (armPrefix A₁ a (c a))⁻¹ * armPrefix A₀ a (c a)).1 =
        (armPrefix A₀ a (Fin.last (P.armLen a)) * (p a (Fin.last (P.armLen a)) * (p a (c a))⁻¹)).1
      congr 1; simp [p, mul_assoc]
    rw [hL, hR] at hEq
    exact hEq
  have hInvH : ∀ h ∈ P.HSubgroup s₀, kronMulVec (fun a => (Ψ h a).1) x₁ = x₁ := by
    intro h hh
    refine Subgroup.closure_induction (p := fun w _ => kronMulVec (fun a => (Ψ w a).1) x₁ = x₁)
      ?_ ?_ ?_ ?_ hh
    · rintro _ ⟨c, hc, rfl⟩
      have h1 := (hSrcNorm s₀ hs₀).symm.trans (hSrcNorm c hc)
      have h2 := congrArg (kronMulVec (fun a => ((Ψ (P.sElem s₀) a)⁻¹).1)) h1
      rw [← kronMulVec_mul, ← kronMulVec_mul] at h2
      have hL : (fun a => ((Ψ (P.sElem s₀) a)⁻¹).1 * (Ψ (P.sElem s₀) a).1) = fun _ => 1 :=
        funext fun a => Units.inv_mul _
      have hR : (fun a => ((Ψ (P.sElem s₀) a)⁻¹).1 * (Ψ (P.sElem c) a).1) =
          fun a => (Ψ ((P.sElem s₀)⁻¹ * P.sElem c) a).1 := funext fun a => by
        rw [map_mul, map_inv]; rfl
      rw [hL, kronMulVec_one, hR] at h2
      exact h2.symm
    · have h1 : (fun a => (Ψ 1 a).1) = fun _ => 1 := funext fun a => by rw [map_one]; rfl
      rw [h1, kronMulVec_one]
    · intro w₁ w₂ _ _ hw₁ hw₂
      have hM : (fun a => (Ψ (w₁ * w₂) a).1) = fun a => (Ψ w₁ a).1 * (Ψ w₂ a).1 :=
        funext fun a => by rw [map_mul]; rfl
      rw [hM, kronMulVec_mul, hw₂, hw₁]
    · intro w _ hw
      have h2 := congrArg (kronMulVec (fun a => ((Ψ w a)⁻¹).1)) hw.symm
      rw [← kronMulVec_mul] at h2
      have hR : (fun a => ((Ψ w a)⁻¹).1 * (Ψ w a).1) = fun _ => 1 := funext fun a => Units.inv_mul _
      have hL : (fun a => ((Ψ w a)⁻¹).1) = fun a => (Ψ w⁻¹ a).1 := funext fun a => by rw [map_inv]; rfl
      rw [hR, kronMulVec_one, hL] at h2
      exact h2
  have hInvG : ∀ g ∈ P.GSubgroup t₀, kronVecMul y'₁ (fun a => (Ψ g a).1) = y'₁ := by
    intro g hg
    refine Subgroup.closure_induction (p := fun w _ => kronVecMul y'₁ (fun a => (Ψ w a).1) = y'₁)
      ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨c, hc, rfl⟩
      have h1 := (hSnkNorm c hc).symm.trans (hSnkNorm t₀ ht₀)
      have h2 := congrArg (fun z => kronVecMul z (fun a => ((Ψ (P.tElem t₀) a)⁻¹).1)) h1
      rw [← kronVecMul_mul (y := y'₁), ← kronVecMul_mul (y := y'₁)] at h2
      have hR : (fun a => (Ψ (P.tElem t₀) a).1 * ((Ψ (P.tElem t₀) a)⁻¹).1) = fun _ => 1 :=
        funext fun a => Units.mul_inv _
      have hL : (fun a => (Ψ (P.tElem c) a).1 * ((Ψ (P.tElem t₀) a)⁻¹).1) =
          fun a => (Ψ (P.tElem c * (P.tElem t₀)⁻¹) a).1 := funext fun a => by
        rw [map_mul, map_inv]; rfl
      rw [hR, kronVecMul_one, hL] at h2
      exact h2
    · have h1 : (fun a => (Ψ 1 a).1) = fun _ => 1 := funext fun a => by rw [map_one]; rfl
      rw [h1, kronVecMul_one]
    · intro w₁ w₂ _ _ hw₁ hw₂
      have hM : (fun a => (Ψ (w₁ * w₂) a).1) = fun a => (Ψ w₁ a).1 * (Ψ w₂ a).1 :=
        funext fun a => by rw [map_mul]; rfl
      rw [hM, kronVecMul_mul, hw₁, hw₂]
    · intro w _ hw
      have h2 := congrArg (fun z => kronVecMul z (fun a => ((Ψ w a)⁻¹).1)) hw.symm
      rw [← kronVecMul_mul (y := y'₁)] at h2
      have hR : (fun a => (Ψ w a).1 * ((Ψ w a)⁻¹).1) = fun _ => 1 := funext fun a => Units.mul_inv _
      have hL : (fun a => ((Ψ w a)⁻¹).1) = fun a => (Ψ w⁻¹ a).1 := funext fun a => by rw [map_inv]; rfl
      rw [hR, kronVecMul_one, hL] at h2
      exact h2
  refine ⟨ψ, fun g hg h hh hEq => hGap ?_⟩
  have hT0 : dotProduct y₀ (kronMulVec (fun a => (armPrefix A₀ a (Fin.last (P.armLen a))).1) x₀) =
      dotProduct y'₁ (kronMulVec (fun a => (Ψ (P.uElem s₀ t₀) a).1) x₁) := by
    rw [← dotProduct_kronVecMul]
    change dotProduct y'₀ x₀ = _
    rw [hSnkNorm t₀ ht₀, hSrcNorm s₀ hs₀, dotProduct_kronVecMul, ← kronMulVec_mul]
    congr 1; congr 1; funext a; rw [SeparateThetaProblem.uElem, map_mul]; rfl
  have hT1 : dotProduct y₁ (kronMulVec (fun a => (armPrefix A₁ a (Fin.last (P.armLen a))).1) x₁) =
      dotProduct y'₁ (kronMulVec (fun a => (Ψ P.vElem a).1) x₁) := by
    have hV : (fun a => (armPrefix A₁ a (Fin.last (P.armLen a))).1) =
        fun a => (armPrefix A₀ a (Fin.last (P.armLen a))).1 * (Ψ P.vElem a).1 := funext fun a => by
      have hv : Ψ P.vElem a = p a (Fin.last (P.armLen a)) := hψPrefix a (Fin.last (P.armLen a))
      rw [hv]; change (armPrefix A₁ a _).1 = (armPrefix A₀ a _ * ((armPrefix A₀ a _)⁻¹ * armPrefix A₁ a _)).1
      congr 1; simp
    rw [hV, kronMulVec_mul, ← dotProduct_kronVecMul]
  rw [hT0, hT1, hEq]
  have hSplit : (fun a => ((Ψ g * Ψ (P.uElem s₀ t₀) * Ψ h) a).1) =
      fun a => (Ψ g a).1 * ((Ψ (P.uElem s₀ t₀) a).1 * (Ψ h a).1) := funext fun a => by
    simp [mul_assoc]
  rw [hSplit, kronMulVec_mul, kronMulVec_mul, hInvH h hh]
  conv_rhs => rw [← dotProduct_kronVecMul, hInvG g hg]

/-- Regular left-multiplication permutation matrix of `g : Q` over `K`. -/
private def regPermMat {K Q : Type} [Field K] [DecidableEq Q] (g : Q) [Mul Q] : Matrix Q Q K :=
  Matrix.of fun q₁ q₂ => if g * q₂ = q₁ then 1 else 0

private lemma regPermMat_one {K Q : Type} [Field K] [Group Q] [DecidableEq Q] :
    regPermMat (K := K) (1 : Q) = 1 := by
  ext q₁ q₂; simp [regPermMat, Matrix.one_apply, eq_comm]

private lemma regPermMat_mul {K Q : Type} [Field K] [Group Q] [Fintype Q] [DecidableEq Q]
    (g₁ g₂ : Q) :
    regPermMat (K := K) (g₁ * g₂) = regPermMat (K := K) g₁ * regPermMat (K := K) g₂ := by
  ext q₁ q₂
  simp only [regPermMat, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (g₂ * q₂)]
  · simp [mul_assoc]
  · intro q _ hne; simp [hne.symm]
  · intro h'; exact absurd (Finset.mem_univ _) h'

/-- **HEADLINE THEOREM 4D (`separateTheta_inv_twin_iff_finiteDoubleCoset`):**
For ANY characteristic-zero field `K` and ANY separate-hub parallel-path problem `P` with
representatives `s₀ ∈ P.srcPrems`, `t₀ ∈ P.snkPrems`:
an invertible-arm separating twin over `K` exists **IF AND ONLY IF** there exist finite arm groups
`Q a` and homomorphisms `ψ a : P.ArmFreeGroup a →* Q a` separating `P.vElem` from the double coset
`G * {u} * H` in `∀ a, Q a`! -/
theorem separateTheta_inv_twin_iff_finiteDoubleCoset
    {K : Type} [Field K] [CharZero K] (P : SeparateThetaProblem)
    {s₀ t₀ : ∀ a : Fin P.numArms, Fin (P.armLen a + 1)}
    (hs₀ : s₀ ∈ P.srcPrems) (ht₀ : t₀ ∈ P.snkPrems) :
    InvertibleArmTwin K P ↔
      ∃ (Q : Fin P.numArms → Type) (_ : ∀ a, Group (Q a)) (_ : ∀ a, Finite (Q a))
        (ψ : ∀ a : Fin P.numArms, P.ArmFreeGroup a →* Q a),
        let Ψ : P.ArmProdGroup →* (∀ a, Q a) :=
          MonoidHom.pi fun a => (ψ a).comp (Pi.evalMonoidHom _ a)
        ∀ g ∈ P.GSubgroup t₀, ∀ h ∈ P.HSubgroup s₀,
          Ψ P.vElem ≠ Ψ g * Ψ (P.uElem s₀ t₀) * Ψ h := by
  classical
  constructor
  · -- Forward: specialize the finitely generated `ℤ`-subalgebra of entries & `Δ⁻¹` into a finite field `F`!
    rintro ⟨d, A₀, A₁, x₀, x₁, y₀, y₁, hIv, hSrc, hSnk, hGap⟩
    set Δ : K :=
      dotProduct y₀ (kronMulVec (fun a => (armPrefix A₀ a (Fin.last (P.armLen a))).1) x₀) -
      dotProduct y₁ (kronMulVec (fun a => (armPrefix A₁ a (Fin.last (P.armLen a))).1) x₁)
    have hΔne : Δ ≠ 0 := sub_ne_zero.mpr hGap
    let matEntries : Finset K :=
      Finset.univ.biUnion fun a : Fin P.numArms =>
        Finset.univ.biUnion fun k : Fin (P.armLen a) =>
          Finset.univ.biUnion fun i : Fin (d a) =>
            Finset.univ.biUnion fun j : Fin (d a) =>
              {(A₀ a k).1 i j, ((A₀ a k)⁻¹).1 i j, (A₁ a k).1 i j, ((A₁ a k)⁻¹).1 i j}
    let hubEntries : Finset K :=
      Finset.univ.biUnion fun i : (∀ a : Fin P.numArms, Fin (d a)) =>
        {x₀ i, x₁ i, y₀ i, y₁ i}
    let S₀ : Finset K := insert Δ⁻¹ (matEntries ∪ hubEntries)
    let R : Subalgebra ℤ K := Algebra.adjoin ℤ (S₀ : Set K)
    rcases finite_quotient_of_adjoin_int S₀ with ⟨F, hFieldF, hFinF, ⟨q⟩⟩
    let : Field F := hFieldF
    have : Finite F := hFinF
    have hMemMat : ∀ (a : Fin P.numArms) (k : Fin (P.armLen a)) (i j : Fin (d a)),
        (A₀ a k).1 i j ∈ S₀ ∧ ((A₀ a k)⁻¹).1 i j ∈ S₀ ∧
        (A₁ a k).1 i j ∈ S₀ ∧ ((A₁ a k)⁻¹).1 i j ∈ S₀ := by
      intro a k i j
      have hIn : ∀ z ∈ ({(A₀ a k).1 i j, ((A₀ a k)⁻¹).1 i j, (A₁ a k).1 i j, ((A₁ a k)⁻¹).1 i j} : Finset K),
          z ∈ S₀ := fun z hz =>
        Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hz⟩⟩⟩⟩))
      exact ⟨hIn _ (by simp), hIn _ (by simp), hIn _ (by simp), hIn _ (by simp)⟩
    have hMemHub : ∀ i : (∀ a : Fin P.numArms, Fin (d a)),
        x₀ i ∈ S₀ ∧ x₁ i ∈ S₀ ∧ y₀ i ∈ S₀ ∧ y₁ i ∈ S₀ := by
      intro i
      have hIn : ∀ z ∈ ({x₀ i, x₁ i, y₀ i, y₁ i} : Finset K), z ∈ S₀ := fun z hz =>
        Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hz⟩))
      exact ⟨hIn _ (by simp), hIn _ (by simp), hIn _ (by simp), hIn _ (by simp)⟩
    let A₀R (a : Fin P.numArms) (k : Fin (P.armLen a)) : Matrix (Fin (d a)) (Fin (d a)) R :=
      Matrix.of fun i j => ⟨(A₀ a k).1 i j, Algebra.subset_adjoin (Finset.mem_coe.mpr (hMemMat a k i j).1)⟩
    let A₀Rinv (a : Fin P.numArms) (k : Fin (P.armLen a)) : Matrix (Fin (d a)) (Fin (d a)) R :=
      Matrix.of fun i j => ⟨((A₀ a k)⁻¹).1 i j, Algebra.subset_adjoin (Finset.mem_coe.mpr (hMemMat a k i j).2.1)⟩
    let A₁R (a : Fin P.numArms) (k : Fin (P.armLen a)) : Matrix (Fin (d a)) (Fin (d a)) R :=
      Matrix.of fun i j => ⟨(A₁ a k).1 i j, Algebra.subset_adjoin (Finset.mem_coe.mpr (hMemMat a k i j).2.2.1)⟩
    let A₁Rinv (a : Fin P.numArms) (k : Fin (P.armLen a)) : Matrix (Fin (d a)) (Fin (d a)) R :=
      Matrix.of fun i j => ⟨((A₁ a k)⁻¹).1 i j, Algebra.subset_adjoin (Finset.mem_coe.mpr (hMemMat a k i j).2.2.2)⟩
    have hRinv : ∀ (a : Fin P.numArms) (k : Fin (P.armLen a)),
        A₀R a k * A₀Rinv a k = 1 ∧ A₀Rinv a k * A₀R a k = 1 ∧
        A₁R a k * A₁Rinv a k = 1 ∧ A₁Rinv a k * A₁R a k = 1 := by
      intro a k
      have hMatExt : ∀ (M N : Matrix (Fin (d a)) (Fin (d a)) R),
          M.map R.val.toRingHom = N.map R.val.toRingHom → M = N := fun M N hEq => by
        ext i j; exact congrFun (congrFun hEq i) j
      refine ⟨hMatExt _ _ (by rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]; exact Units.mul_inv (A₀ a k)),
              hMatExt _ _ (by rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]; exact Units.inv_mul (A₀ a k)),
              hMatExt _ _ (by rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]; exact Units.mul_inv (A₁ a k)),
              hMatExt _ _ (by rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]; exact Units.inv_mul (A₁ a k))⟩
    let A₀F (a : Fin P.numArms) (k : Fin (P.armLen a)) : (Matrix (Fin (d a)) (Fin (d a)) F)ˣ :=
      ⟨(A₀R a k).map q, (A₀Rinv a k).map q,
        by rw [← Matrix.map_mul, (hRinv a k).1, Matrix.map_one _ (map_zero _) (map_one _)],
        by rw [← Matrix.map_mul, (hRinv a k).2.1, Matrix.map_one _ (map_zero _) (map_one _)]⟩
    let A₁F (a : Fin P.numArms) (k : Fin (P.armLen a)) : (Matrix (Fin (d a)) (Fin (d a)) F)ˣ :=
      ⟨(A₁R a k).map q, (A₁Rinv a k).map q,
        by rw [← Matrix.map_mul, (hRinv a k).2.2.1, Matrix.map_one _ (map_zero _) (map_one _)],
        by rw [← Matrix.map_mul, (hRinv a k).2.2.2, Matrix.map_one _ (map_zero _) (map_one _)]⟩
    let x₀R : (∀ a, Fin (d a)) → R := fun i => ⟨x₀ i, Algebra.subset_adjoin (Finset.mem_coe.mpr (hMemHub i).1)⟩
    let x₁R : (∀ a, Fin (d a)) → R := fun i => ⟨x₁ i, Algebra.subset_adjoin (Finset.mem_coe.mpr (hMemHub i).2.1)⟩
    let y₀R : (∀ a, Fin (d a)) → R := fun i => ⟨y₀ i, Algebra.subset_adjoin (Finset.mem_coe.mpr (hMemHub i).2.2.1)⟩
    let y₁R : (∀ a, Fin (d a)) → R := fun i => ⟨y₁ i, Algebra.subset_adjoin (Finset.mem_coe.mpr (hMemHub i).2.2.2)⟩
    let x₀F := fun i => q (x₀R i)
    let x₁F := fun i => q (x₁R i)
    let y₀F := fun i => q (y₀R i)
    let y₁F := fun i => q (y₁R i)
    let prefR (MR : ∀ a : Fin P.numArms, Fin (P.armLen a) → Matrix (Fin (d a)) (Fin (d a)) R)
        (a : Fin P.numArms) (j : Fin (P.armLen a + 1)) : Matrix (Fin (d a)) (Fin (d a)) R :=
      matPrefixGo MR a j.val (Nat.lt_succ_iff.mp j.isLt)
    let prefRinv (MRinv : ∀ a : Fin P.numArms, Fin (P.armLen a) → Matrix (Fin (d a)) (Fin (d a)) R)
        (a : Fin P.numArms) (j : Fin (P.armLen a + 1)) : Matrix (Fin (d a)) (Fin (d a)) R :=
      matPrefixInvGo MRinv a j.val (Nat.lt_succ_iff.mp j.isLt)
    have hPrefMap : ∀ (a : Fin P.numArms) (j : Fin (P.armLen a + 1)),
        ((prefR A₀R a j).map R.val.toRingHom = (armPrefix A₀ a j).1 ∧
         (prefR A₀R a j).map q = (armPrefix A₀F a j).1) ∧
        ((prefRinv A₀Rinv a j).map R.val.toRingHom = ((armPrefix A₀ a j)⁻¹).1 ∧
         (prefRinv A₀Rinv a j).map q = ((armPrefix A₀F a j)⁻¹).1) ∧
        ((prefR A₁R a j).map R.val.toRingHom = (armPrefix A₁ a j).1 ∧
         (prefR A₁R a j).map q = (armPrefix A₁F a j).1) ∧
        ((prefRinv A₁Rinv a j).map R.val.toRingHom = ((armPrefix A₁ a j)⁻¹).1 ∧
         (prefRinv A₁Rinv a j).map q = ((armPrefix A₁F a j)⁻¹).1) := by
      intro a ⟨j, hj⟩
      have hGo : ∀ (n : ℕ) (hn : n ≤ P.armLen a),
          ((matPrefixGo A₀R a n hn).map R.val.toRingHom = (armPrefixGo A₀ a n hn).1 ∧
           (matPrefixGo A₀R a n hn).map q = (armPrefixGo A₀F a n hn).1) ∧
          ((matPrefixInvGo A₀Rinv a n hn).map R.val.toRingHom = ((armPrefixGo A₀ a n hn)⁻¹).1 ∧
           (matPrefixInvGo A₀Rinv a n hn).map q = ((armPrefixGo A₀F a n hn)⁻¹).1) ∧
          ((matPrefixGo A₁R a n hn).map R.val.toRingHom = (armPrefixGo A₁ a n hn).1 ∧
           (matPrefixGo A₁R a n hn).map q = (armPrefixGo A₁F a n hn).1) ∧
          ((matPrefixInvGo A₁Rinv a n hn).map R.val.toRingHom = ((armPrefixGo A₁ a n hn)⁻¹).1 ∧
           (matPrefixInvGo A₁Rinv a n hn).map q = ((armPrefixGo A₁F a n hn)⁻¹).1) := by
        intro n
        induction n with
        | zero =>
          intro _
          simp only [matPrefixGo, matPrefixInvGo, armPrefixGo, Units.val_one, inv_one,
            Matrix.map_one _ (map_zero _) (map_one _), and_self]
        | succ n ih =>
          intro hn
          rcases ih (Nat.le_of_succ_le hn) with ⟨⟨h0K, h0F⟩, ⟨h0iK, h0iF⟩, ⟨h1K, h1F⟩, ⟨h1iK, h1iF⟩⟩
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
          · simp only [matPrefixGo, armPrefixGo, Matrix.map_mul, Units.val_mul, h0K]; rfl
          · simp only [matPrefixGo, armPrefixGo, Matrix.map_mul, Units.val_mul, h0F]; rfl
          · simp only [matPrefixInvGo, armPrefixGo, mul_inv_rev, Matrix.map_mul, Units.val_mul, h0iK]; rfl
          · simp only [matPrefixInvGo, armPrefixGo, mul_inv_rev, Matrix.map_mul, Units.val_mul, h0iF]; rfl
          · simp only [matPrefixGo, armPrefixGo, Matrix.map_mul, Units.val_mul, h1K]; rfl
          · simp only [matPrefixGo, armPrefixGo, Matrix.map_mul, Units.val_mul, h1F]; rfl
          · simp only [matPrefixInvGo, armPrefixGo, mul_inv_rev, Matrix.map_mul, Units.val_mul, h1iK]; rfl
          · simp only [matPrefixInvGo, armPrefixGo, mul_inv_rev, Matrix.map_mul, Units.val_mul, h1iF]; rfl
      exact hGo j (Nat.lt_succ_iff.mp hj)
    have hKronMapMul : ∀ {S : Type} [CommRing S] (φ : R →+* S)
        (MR : ∀ a : Fin P.numArms, Matrix (Fin (d a)) (Fin (d a)) R)
        (xR : (∀ a, Fin (d a)) → R) (i : ∀ a, Fin (d a)),
        φ (kronMulVec MR xR i) = kronMulVec (fun a => (MR a).map φ) (fun j => φ (xR j)) i := by
      intro S _ φ MR xR i
      unfold kronMulVec; rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, map_prod]; rfl
    have hKronMapVec : ∀ {S : Type} [CommRing S] (φ : R →+* S)
        (yR : (∀ a, Fin (d a)) → R)
        (MR : ∀ a : Fin P.numArms, Matrix (Fin (d a)) (Fin (d a)) R) (j : ∀ a, Fin (d a)),
        φ (kronVecMul yR MR j) = kronVecMul (fun i => φ (yR i)) (fun a => (MR a).map φ) j := by
      intro S _ φ yR MR j
      unfold kronVecMul; rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_prod]; rfl
    have hDotMap : ∀ {S : Type} [CommRing S] (φ : R →+* S)
        (yR xR : (∀ a, Fin (d a)) → R),
        φ (dotProduct yR xR) = dotProduct (fun i => φ (yR i)) (fun i => φ (xR i)) := by
      intro S _ φ yR xR; unfold dotProduct; rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => map_mul φ _ _
    have hIvF : ∀ iv ∈ P.intervals, armSeg A₀F iv.1 iv.2.1 iv.2.2 = armSeg A₁F iv.1 iv.2.1 iv.2.2 := by
      intro iv hiv
      apply Units.ext
      have hEqR : prefR A₀R iv.1 iv.2.2 * prefRinv A₀Rinv iv.1 iv.2.1 =
          prefR A₁R iv.1 iv.2.2 * prefRinv A₁Rinv iv.1 iv.2.1 := by
        ext i j
        have hK : (armSeg A₀ iv.1 iv.2.1 iv.2.2).1 i j = (armSeg A₁ iv.1 iv.2.1 iv.2.2).1 i j :=
          congrFun (congrFun (congrArg (fun u : (Matrix (Fin (d iv.1)) (Fin (d iv.1)) K)ˣ => u.1) (hIv iv hiv)) i) j
        change ((prefR A₀R iv.1 iv.2.2 * prefRinv A₀Rinv iv.1 iv.2.1).map R.val.toRingHom) i j =
          ((prefR A₁R iv.1 iv.2.2 * prefRinv A₁Rinv iv.1 iv.2.1).map R.val.toRingHom) i j
        rw [Matrix.map_mul, Matrix.map_mul,
            (hPrefMap iv.1 iv.2.2).1.1, (hPrefMap iv.1 iv.2.1).2.1.1,
            (hPrefMap iv.1 iv.2.2).2.2.1.1, (hPrefMap iv.1 iv.2.1).2.2.2.1]
        exact hK
      have hMap := congrArg (Matrix.map · q) hEqR
      rw [Matrix.map_mul, Matrix.map_mul,
          (hPrefMap iv.1 iv.2.2).1.2, (hPrefMap iv.1 iv.2.1).2.1.2,
          (hPrefMap iv.1 iv.2.2).2.2.1.2, (hPrefMap iv.1 iv.2.1).2.2.2.2] at hMap
      exact hMap
    have hSrcF : ∀ c ∈ P.srcPrems,
        kronMulVec (fun a => (armPrefix A₀F a (c a)).1) x₀F =
          kronMulVec (fun a => (armPrefix A₁F a (c a)).1) x₁F := by
      intro c hc; funext i
      have hEqR : kronMulVec (fun a => prefR A₀R a (c a)) x₀R i =
          kronMulVec (fun a => prefR A₁R a (c a)) x₁R i := by
        apply Subtype.ext
        change R.val.toRingHom (kronMulVec (fun a => prefR A₀R a (c a)) x₀R i) =
          R.val.toRingHom (kronMulVec (fun a => prefR A₁R a (c a)) x₁R i)
        rw [hKronMapMul R.val.toRingHom, hKronMapMul R.val.toRingHom]
        simp_rw [(hPrefMap _ _).1.1, (hPrefMap _ _).2.2.1.1]
        exact congrFun (hSrc c hc) i
      have hMap := congrArg q hEqR
      rw [hKronMapMul q, hKronMapMul q] at hMap
      simp_rw [(hPrefMap _ _).1.2, (hPrefMap _ _).2.2.1.2] at hMap
      exact hMap
    have hSnkF : ∀ c ∈ P.snkPrems,
        kronVecMul y₀F (fun a => (armSeg A₀F a (c a) (Fin.last (P.armLen a))).1) =
          kronVecMul y₁F (fun a => (armSeg A₁F a (c a) (Fin.last (P.armLen a))).1) := by
      intro c hc; funext j
      have hEqR : kronVecMul y₀R (fun a => prefR A₀R a (Fin.last (P.armLen a)) * prefRinv A₀Rinv a (c a)) j =
          kronVecMul y₁R (fun a => prefR A₁R a (Fin.last (P.armLen a)) * prefRinv A₁Rinv a (c a)) j := by
        apply Subtype.ext
        change R.val.toRingHom _ = R.val.toRingHom _
        rw [hKronMapVec R.val.toRingHom, hKronMapVec R.val.toRingHom]
        have hM0 : (fun a => (prefR A₀R a (Fin.last (P.armLen a)) * prefRinv A₀Rinv a (c a)).map R.val.toRingHom) =
            fun a => (armSeg A₀ a (c a) (Fin.last (P.armLen a))).1 := funext fun a => by
          rw [Matrix.map_mul, (hPrefMap a _).1.1, (hPrefMap a _).2.1.1]; rfl
        have hM1 : (fun a => (prefR A₁R a (Fin.last (P.armLen a)) * prefRinv A₁Rinv a (c a)).map R.val.toRingHom) =
            fun a => (armSeg A₁ a (c a) (Fin.last (P.armLen a))).1 := funext fun a => by
          rw [Matrix.map_mul, (hPrefMap a _).2.2.1.1, (hPrefMap a _).2.2.2.1]; rfl
        rw [hM0, hM1]
        exact congrFun (hSnk c hc) j
      have hMap := congrArg q hEqR
      rw [hKronMapVec q, hKronMapVec q] at hMap
      have hM0 : (fun a => (prefR A₀R a (Fin.last (P.armLen a)) * prefRinv A₀Rinv a (c a)).map q) =
          fun a => (armSeg A₀F a (c a) (Fin.last (P.armLen a))).1 := funext fun a => by
        rw [Matrix.map_mul, (hPrefMap a _).1.2, (hPrefMap a _).2.1.2]; rfl
      have hM1 : (fun a => (prefR A₁R a (Fin.last (P.armLen a)) * prefRinv A₁Rinv a (c a)).map q) =
          fun a => (armSeg A₁F a (c a) (Fin.last (P.armLen a))).1 := funext fun a => by
        rw [Matrix.map_mul, (hPrefMap a _).2.2.1.2, (hPrefMap a _).2.2.2.2]; rfl
      rw [hM0, hM1] at hMap
      exact hMap
    have hGapF : dotProduct y₀F (kronMulVec (fun a => (armPrefix A₀F a (Fin.last (P.armLen a))).1) x₀F) ≠
        dotProduct y₁F (kronMulVec (fun a => (armPrefix A₁F a (Fin.last (P.armLen a))).1) x₁F) := by
      let ΔR : R :=
        dotProduct y₀R (kronMulVec (fun a => prefR A₀R a (Fin.last (P.armLen a))) x₀R) -
        dotProduct y₁R (kronMulVec (fun a => prefR A₁R a (Fin.last (P.armLen a))) x₁R)
      let invR : R := ⟨Δ⁻¹, Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))⟩
      have hUnitR : invR * ΔR = 1 := by
        apply Subtype.ext
        change R.val.toRingHom (invR * ΔR) = 1
        rw [map_mul, map_sub, hDotMap R.val.toRingHom, hDotMap R.val.toRingHom]
        have hK0 : (fun i => R.val.toRingHom (kronMulVec (fun a => prefR A₀R a (Fin.last (P.armLen a))) x₀R i)) =
            kronMulVec (fun a => (armPrefix A₀ a (Fin.last (P.armLen a))).1) x₀ := funext fun i => by
          rw [hKronMapMul R.val.toRingHom]; simp_rw [(hPrefMap _ _).1.1]; rfl
        have hK1 : (fun i => R.val.toRingHom (kronMulVec (fun a => prefR A₁R a (Fin.last (P.armLen a))) x₁R i)) =
            kronMulVec (fun a => (armPrefix A₁ a (Fin.last (P.armLen a))).1) x₁ := funext fun i => by
          rw [hKronMapMul R.val.toRingHom]; simp_rw [(hPrefMap _ _).2.2.1.1]; rfl
        rw [hK0, hK1]
        exact inv_mul_cancel₀ hΔne
      intro hEq
      have hq1 : q (invR * ΔR) = q 1 := congrArg q hUnitR
      rw [map_mul, map_sub, map_one, hDotMap q, hDotMap q] at hq1
      have hF0 : (fun i => q (kronMulVec (fun a => prefR A₀R a (Fin.last (P.armLen a))) x₀R i)) =
          kronMulVec (fun a => (armPrefix A₀F a (Fin.last (P.armLen a))).1) x₀F := funext fun i => by
        rw [hKronMapMul q]; simp_rw [(hPrefMap _ _).1.2]; rfl
      have hF1 : (fun i => q (kronMulVec (fun a => prefR A₁R a (Fin.last (P.armLen a))) x₁R i)) =
          kronMulVec (fun a => (armPrefix A₁F a (Fin.last (P.armLen a))).1) x₁F := funext fun i => by
        rw [hKronMapMul q]; simp_rw [(hPrefMap _ _).2.2.1.2]; rfl
      rw [hF0, hF1, hEq, sub_self, mul_zero] at hq1
      exact zero_ne_one hq1
    rcases invertibleArmTwin_separates_doubleCoset P hs₀ ht₀ d A₀F A₁F x₀F x₁F y₀F y₁F
      hIvF hSrcF hSnkF hGapF with ⟨ψ, hSep⟩
    exact ⟨fun a => (Matrix (Fin (d a)) (Fin (d a)) F)ˣ,
      fun _ => inferInstance, fun _ => inferInstance, ψ, hSep⟩
  · -- Reverse: regular left-multiplication permutation representation on each finite arm group `Q a`!
    rintro ⟨Q, hGrpQ, hFinQ, ψ, hSep⟩
    let : ∀ a, Group (Q a) := hGrpQ
    have : ∀ a, Finite (Q a) := hFinQ
    let : ∀ a, Fintype (Q a) := fun a => Fintype.ofFinite (Q a)
    let : ∀ a, DecidableEq (Q a) := fun _ => Classical.decEq _
    let Ψ : P.ArmProdGroup →* (∀ a, Q a) := MonoidHom.pi fun a => (ψ a).comp (Pi.evalMonoidHom _ a)
    let d : Fin P.numArms → ℕ := fun a => Fintype.card (Q a)
    let eQ (a : Fin P.numArms) : Q a ≃ Fin (d a) := Fintype.equivFin (Q a)
    let regFin (a : Fin P.numArms) (g : Q a) : (Matrix (Fin (d a)) (Fin (d a)) K)ˣ :=
      ⟨(regPermMat (K := K) g).submatrix (eQ a).symm (eQ a).symm,
       (regPermMat (K := K) g⁻¹).submatrix (eQ a).symm (eQ a).symm,
       by
         ext i j
         simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
         rw [Equiv.sum_comp (eQ a).symm
           (g := fun q => regPermMat (K := K) g ((eQ a).symm i) q * regPermMat (K := K) g⁻¹ q ((eQ a).symm j))]
         have hM := congrFun (congrFun ((regPermMat_mul (K := K) g g⁻¹).symm.trans (by rw [mul_inv_cancel, regPermMat_one])) ((eQ a).symm i)) ((eQ a).symm j)
         simpa [Matrix.mul_apply, Matrix.one_apply, (eQ a).symm.injective.eq_iff] using hM,
       by
         ext i j
         simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
         rw [Equiv.sum_comp (eQ a).symm
           (g := fun q => regPermMat (K := K) g⁻¹ ((eQ a).symm i) q * regPermMat (K := K) g q ((eQ a).symm j))]
         have hM := congrFun (congrFun ((regPermMat_mul (K := K) g⁻¹ g).symm.trans (by rw [inv_mul_cancel, regPermMat_one])) ((eQ a).symm i)) ((eQ a).symm j)
         simpa [Matrix.mul_apply, Matrix.one_apply, (eQ a).symm.injective.eq_iff] using hM⟩
    have hRegOne : ∀ a, regFin a 1 = 1 := fun a => Units.ext <| by
      ext i j; simp [regFin, regPermMat_one, Matrix.one_apply, (eQ a).symm.injective.eq_iff]
    have hRegMul : ∀ a g₁ g₂, regFin a (g₁ * g₂) = regFin a g₁ * regFin a g₂ := fun a g₁ g₂ => Units.ext <| by
      ext i j
      simp only [regFin, Units.val_mul, Matrix.mul_apply, Matrix.submatrix_apply]
      rw [Equiv.sum_comp (eQ a).symm
        (g := fun q => regPermMat (K := K) g₁ ((eQ a).symm i) q * regPermMat (K := K) g₂ q ((eQ a).symm j))]
      exact congrFun (congrFun (regPermMat_mul g₁ g₂) ((eQ a).symm i)) ((eQ a).symm j)
    let A₀ : ∀ a : Fin P.numArms, Fin (P.armLen a) → (Matrix (Fin (d a)) (Fin (d a)) K)ˣ :=
      fun _ _ => 1
    let A₁ : ∀ a : Fin P.numArms, Fin (P.armLen a) → (Matrix (Fin (d a)) (Fin (d a)) K)ˣ :=
      fun a k => regFin a (ψ a (P.prefixElem a k.succ * (P.prefixElem a k.castSucc)⁻¹))
    have hPref0 : ∀ a j, armPrefix A₀ a j = 1 := by
      intro a ⟨j, hj⟩
      have hGo : ∀ n hn, armPrefixGo A₀ a n hn = 1 := by
        intro n; induction n with
        | zero => intro _; rfl
        | succ n ih => intro hn; simp [armPrefixGo, A₀, ih (Nat.le_of_succ_le hn)]
      exact hGo j _
    have hPref1 : ∀ a j, armPrefix A₁ a j = regFin a (ψ a (P.prefixElem a j)) := by
      intro a ⟨j, hj⟩
      have hGo : ∀ (n : ℕ) (hn : n ≤ P.armLen a),
          armPrefixGo A₁ a n hn = regFin a (ψ a (P.prefixElem a ⟨n, Nat.lt_succ_of_le hn⟩)) := by
        intro n; induction n with
        | zero => intro _; simp [armPrefixGo, SeparateThetaProblem.prefixElem_zero, hRegOne]
        | succ n ih =>
          intro hn
          simp only [armPrefixGo, ih (Nat.le_of_succ_le hn), A₁, ← hRegMul, ← map_mul]
          congr 2; exact inv_mul_cancel_right _ _
      exact hGo j _
    let Gbar : Subgroup (∀ a, Q a) := (P.GSubgroup t₀).map Ψ
    let Hbar : Subgroup (∀ a, Q a) := (P.HSubgroup s₀).map Ψ
    let ubar : ∀ a, Q a := Ψ (P.uElem s₀ t₀)
    let vbar : ∀ a, Q a := Ψ P.vElem
    let sbar : ∀ a, Q a := Ψ (P.sElem s₀)
    let tbar : ∀ a, Q a := Ψ (P.tElem t₀)
    let x₁ : (∀ a, Fin (d a)) → K := fun i => if (fun a => (eQ a).symm (i a)) ∈ Hbar then 1 else 0
    let y₁ : (∀ a, Fin (d a)) → K := fun i => if (fun a => (eQ a).symm (i a)) * ubar⁻¹ ∈ Gbar then 1 else 0
    let x₀ : (∀ a, Fin (d a)) → K := kronMulVec (fun a => (regFin a (sbar a)).1) x₁
    let y₀ : (∀ a, Fin (d a)) → K := kronVecMul y₁ (fun a => (regFin a (tbar a)).1)
    have hKronReg : ∀ (z : ∀ a, Q a) (w : (∀ a, Fin (d a)) → K) (i : ∀ a, Fin (d a)),
        kronMulVec (fun a => (regFin a (z a)).1) w i = w (fun a => eQ a ((z a)⁻¹ * (eQ a).symm (i a))) := by
      intro z w i
      unfold kronMulVec
      let j₀ : ∀ a, Fin (d a) := fun a => eQ a ((z a)⁻¹ * (eQ a).symm (i a))
      rw [Finset.sum_eq_single j₀]
      · have hP1 : (∏ a : Fin P.numArms, (regFin a (z a)).1 (i a) (j₀ a)) = 1 :=
          Finset.prod_eq_one fun a _ => by simp [regFin, regPermMat, j₀]
        rw [hP1, one_mul]
      · intro j _ hne
        have hEx : ∃ a, j a ≠ j₀ a := by by_contra hall; push Not at hall; exact hne (funext hall)
        rcases hEx with ⟨a, ha⟩
        have hNot : z a * (eQ a).symm (j a) ≠ (eQ a).symm (i a) := by
          intro hEq; apply ha; dsimp only [j₀]
          have h1 := congrArg (fun q => (z a)⁻¹ * q) hEq
          simp only [inv_mul_cancel_left] at h1
          exact (eQ a).symm.injective (by simpa using h1)
        rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [regFin, regPermMat, hNot]), zero_mul]
      · intro h'; exact absurd (Finset.mem_univ j₀) h'
    have hKronCoReg : ∀ (z : ∀ a, Q a) (w : (∀ a, Fin (d a)) → K) (j : ∀ a, Fin (d a)),
        kronVecMul w (fun a => (regFin a (z a)).1) j = w (fun a => eQ a (z a * (eQ a).symm (j a))) := by
      intro z w j
      unfold kronVecMul
      let i₀ : ∀ a, Fin (d a) := fun a => eQ a (z a * (eQ a).symm (j a))
      rw [Finset.sum_eq_single i₀]
      · have hP1 : (∏ a : Fin P.numArms, (regFin a (z a)).1 (i₀ a) (j a)) = 1 :=
          Finset.prod_eq_one fun a _ => by simp [regFin, regPermMat, i₀]
        rw [hP1, mul_one]
      · intro i _ hne
        have hEx : ∃ a, i a ≠ i₀ a := by by_contra hall; push Not at hall; exact hne (funext hall)
        rcases hEx with ⟨a, ha⟩
        have hNot : z a * (eQ a).symm (j a) ≠ (eQ a).symm (i a) := fun hEq =>
          ha ((eQ a).symm.injective (by simpa [i₀] using hEq.symm))
        rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [regFin, regPermMat, hNot]), mul_zero]
      · intro h'; exact absurd (Finset.mem_univ i₀) h'
    refine ⟨d, A₀, A₁, x₀, x₁, y₀, y₁, ?_, ?_, ?_, ?_⟩
    · intro iv hiv
      simp only [armSeg, hPref0, hPref1, SeparateThetaProblem.prefixElem_eq_of_interval P hiv,
        mul_inv_cancel]
    · intro c hc; funext i
      simp only [hPref0, hPref1, Units.val_one, kronMulVec_one]
      dsimp only [x₀]
      rw [hKronReg, hKronReg]
      have hMem : sbar⁻¹ * Ψ (P.sElem c) ∈ Hbar :=
        ⟨(P.sElem s₀)⁻¹ * P.sElem c, Subgroup.subset_closure ⟨c, hc, rfl⟩, by simp [sbar]⟩
      have hIff : (fun a => (sbar a)⁻¹ * (eQ a).symm (i a)) ∈ Hbar ↔
          (fun a => (ψ a (P.prefixElem a (c a)))⁻¹ * (eQ a).symm (i a)) ∈ Hbar := by
        have hEq : (fun a => (ψ a (P.prefixElem a (c a)))⁻¹ * (eQ a).symm (i a)) =
            (sbar⁻¹ * Ψ (P.sElem c))⁻¹ * (fun a => (sbar a)⁻¹ * (eQ a).symm (i a)) := by
          funext a; simp [Ψ, sbar, SeparateThetaProblem.sElem, mul_assoc]
        rw [hEq]
        exact ⟨fun hm => Hbar.mul_mem (Hbar.inv_mem hMem) hm,
               fun hm => by simpa [mul_assoc] using Hbar.mul_mem hMem hm⟩
      simp only [x₁, Equiv.symm_apply_apply, hIff]
    · intro c hc; funext j
      have hS0 : (fun a => (armSeg A₀ a (c a) (Fin.last (P.armLen a))).1) = fun _ => 1 :=
        funext fun a => by simp [armSeg, hPref0]
      have hS1 : (fun a => (armSeg A₁ a (c a) (Fin.last (P.armLen a))).1) =
          fun a => (regFin a (Ψ (P.tElem c) a)).1 := funext fun a => by
        simp only [armSeg, hPref1, SeparateThetaProblem.tElem, Ψ, MonoidHom.pi_apply,
          MonoidHom.comp_apply, Pi.evalMonoidHom_apply, map_mul, map_inv, hRegMul]
        apply congrArg Units.val; congr 1
        exact (eq_inv_of_mul_eq_one_right (by rw [← hRegMul, mul_inv_cancel, hRegOne])).symm
      rw [hS0, kronVecMul_one, hS1]
      dsimp only [y₀]
      rw [hKronCoReg, hKronCoReg]
      have hMem : Ψ (P.tElem c) * tbar⁻¹ ∈ Gbar :=
        ⟨P.tElem c * (P.tElem t₀)⁻¹, Subgroup.subset_closure ⟨c, hc, rfl⟩, by simp [tbar]⟩
      have hIff : (fun a => tbar a * (eQ a).symm (j a)) * ubar⁻¹ ∈ Gbar ↔
          (fun a => Ψ (P.tElem c) a * (eQ a).symm (j a)) * ubar⁻¹ ∈ Gbar := by
        have hEq : (fun a => Ψ (P.tElem c) a * (eQ a).symm (j a)) * ubar⁻¹ =
            (Ψ (P.tElem c) * tbar⁻¹) * ((fun a => tbar a * (eQ a).symm (j a)) * ubar⁻¹) := by
          funext a; simp [mul_assoc]
        rw [hEq]
        exact ⟨fun hm => Gbar.mul_mem hMem hm,
               fun hm => by simpa [mul_assoc] using Gbar.mul_mem (Gbar.inv_mem hMem) hm⟩
      simp only [y₁, Equiv.symm_apply_apply, hIff]
    · have hT0 : dotProduct y₀ (kronMulVec (fun a => (armPrefix A₀ a (Fin.last (P.armLen a))).1) x₀) =
          dotProduct y₁ (kronMulVec (fun a => (regFin a (ubar a)).1) x₁) := by
        have h1 : (fun a => (armPrefix A₀ a (Fin.last (P.armLen a))).1) = fun _ => 1 :=
          funext fun a => by simp [hPref0]
        rw [h1, kronMulVec_one]
        dsimp only [y₀, x₀]
        rw [dotProduct_kronVecMul, ← kronMulVec_mul]
        congr 1; congr 1; funext a
        have huMul : tbar a * sbar a = ubar a := by
          dsimp only [tbar, sbar, ubar, SeparateThetaProblem.uElem]
          rw [map_mul]; rfl
        rw [← Units.val_mul, ← hRegMul, huMul]
      have hT1 : dotProduct y₁ (kronMulVec (fun a => (armPrefix A₁ a (Fin.last (P.armLen a))).1) x₁) =
          dotProduct y₁ (kronMulVec (fun a => (regFin a (vbar a)).1) x₁) := by
        congr 1; congr 1; funext a; rw [hPref1]; rfl
      rw [hT0, hT1]
      have hPairCount : ∀ z : ∀ a, Q a,
          dotProduct y₁ (kronMulVec (fun a => (regFin a (z a)).1) x₁) =
            ((Finset.univ.filter (fun q : ∀ a, Q a => q * ubar⁻¹ ∈ Gbar ∧ z⁻¹ * q ∈ Hbar)).card : K) := by
        intro z
        let eAll : (∀ a, Q a) ≃ (∀ a, Fin (d a)) := Equiv.piCongrRight eQ
        unfold dotProduct
        rw [← Equiv.sum_comp eAll]
        have hTerm : ∀ q : ∀ a, Q a,
            y₁ (eAll q) * kronMulVec (fun a => (regFin a (z a)).1) x₁ (eAll q) =
              if q ∈ Finset.univ.filter (fun q : ∀ a, Q a => q * ubar⁻¹ ∈ Gbar ∧ z⁻¹ * q ∈ Hbar) then 1 else 0 := by
          intro q
          rw [hKronReg]
          simp only [y₁, x₁, eAll, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply,
            Finset.mem_filter, Finset.mem_univ, true_and]
          change (if q * ubar⁻¹ ∈ Gbar then (1 : K) else 0) * (if z⁻¹ * q ∈ Hbar then 1 else 0) = _
          by_cases h1 : q * ubar⁻¹ ∈ Gbar <;> by_cases h2 : z⁻¹ * q ∈ Hbar <;> simp [h1, h2]
        simp_rw [hTerm]
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hPairCount ubar, hPairCount vbar]
      have hPosU : 0 < (Finset.univ.filter (fun q : ∀ a, Q a => q * ubar⁻¹ ∈ Gbar ∧ ubar⁻¹ * q ∈ Hbar)).card := by
        refine Finset.card_pos.mpr ⟨ubar, Finset.mem_filter.mpr ⟨Finset.mem_univ ubar, ?_, ?_⟩⟩
        · rw [mul_inv_cancel]; exact Gbar.one_mem
        · rw [inv_mul_cancel]; exact Hbar.one_mem
      have hZeroV : (Finset.univ.filter (fun q : ∀ a, Q a => q * ubar⁻¹ ∈ Gbar ∧ vbar⁻¹ * q ∈ Hbar)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro q _ ⟨hqG, hqH⟩
        rcases hqG with ⟨g, hgG, hEqG⟩
        rcases hqH with ⟨h, hhH, hEqH⟩
        apply hSep g hgG h⁻¹ ((P.HSubgroup s₀).inv_mem hhH)
        change vbar = Ψ g * ubar * Ψ h⁻¹
        rw [map_inv, hEqG, hEqH]
        group
      rw [hZeroV, Nat.cast_zero]
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hPosU)

/-! ### 4d. `FreeGroup α × ℤ^r` Double-Coset Separation Conditional on Ribes–Zalesskii -/

/-- **Ribes–Zalesskii Profinite Closure Property (`RibesZalesskiiProp`):**
Every product `G * H` of two finitely generated subgroups of `FreeGroup α` is separable from any
external element `w ∉ G * H` in a finite quotient of `FreeGroup α`. -/
def RibesZalesskiiProp (α : Type) : Prop :=
  ∀ (G H : Subgroup (FreeGroup α)), G.FG → H.FG →
    ∀ w : FreeGroup α, (∀ g ∈ G, ∀ h ∈ H, w ≠ g * h) →
      ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (φ : FreeGroup α →* Q),
        ∀ g ∈ G, ∀ h ∈ H, φ w ≠ φ g * φ h

/-- Reduction homomorphism `(Fin r → ℤ) →+ (Fin r → ZMod N)` lifted to `Multiplicative`. -/
private def mulRedMod (r N : ℕ) :
    Multiplicative (Fin r → ℤ) →* Multiplicative (Fin r → ZMod N) :=
  AddMonoidHom.toMultiplicative
    { toFun := fun v a => (v a : ZMod N)
      map_zero' := by funext a; simp
      map_add' := fun x y => by funext a; simp }

/-- **HEADLINE THEOREM 4E (`free_times_freeAbelian_doubleCoset_separated_of_RZ`):**
Assuming `RibesZalesskiiProp α`, for ANY finitely generated subgroups `G, H` of
`FreeGroup α × Multiplicative (Fin r → ℤ)` and any `u, v` with `v ∉ G * {u} * H`, there exist a
finite group `Q`, a homomorphism `φ : FreeGroup α →* Q`, and a positive modulus `N > 0` such that
the product quotient `φ × (· mod N)` separates `v` from `G * {u} * H`! -/
theorem free_times_freeAbelian_doubleCoset_separated_of_RZ
    {α : Type} {r : ℕ} (hRZ : RibesZalesskiiProp α)
    (G H : Subgroup (FreeGroup α × Multiplicative (Fin r → ℤ)))
    (hG : G.FG) (hH : H.FG)
    (u v : FreeGroup α × Multiplicative (Fin r → ℤ))
    (hv : ∀ g ∈ G, ∀ h ∈ H, v ≠ g * u * h) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (φ : FreeGroup α →* Q) (N : ℕ) (_ : NeZero N),
      let ψ : (FreeGroup α × Multiplicative (Fin r → ℤ)) →*
          (Q × Multiplicative (Fin r → ZMod N)) :=
        MonoidHom.prodMap φ (mulRedMod r N)
      ∀ g ∈ G, ∀ h ∈ H, ψ v ≠ ψ g * ψ u * ψ h := by
  classical
  let H' : Subgroup (FreeGroup α × Multiplicative (Fin r → ℤ)) :=
    H.map (MulAut.conj u).toMonoidHom
  have hH' : H'.FG := by
    have : IsMulFG H := hH
    exact IsMulFG.of_surjective ((MulAut.conj u).toMonoidHom.subgroupMap H)
      ((MulAut.conj u).toMonoidHom.subgroupMap_surjective H)
  let v' : FreeGroup α × Multiplicative (Fin r → ℤ) := v * u⁻¹
  have hv' : ∀ g ∈ G, ∀ h' ∈ H', v' ≠ g * h' := by
    rintro g hg _ ⟨h, hh, rfl⟩ hEq
    apply hv g hg h hh
    have h1 := congrArg (· * u) hEq
    simpa [v', MulAut.conj_apply, mul_assoc] using h1
  suffices hMain : ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (φ : FreeGroup α →* Q)
      (N : ℕ) (_ : NeZero N),
      let ψ : (FreeGroup α × Multiplicative (Fin r → ℤ)) →*
          (Q × Multiplicative (Fin r → ZMod N)) :=
        MonoidHom.prodMap φ (mulRedMod r N)
      ∀ g ∈ G, ∀ h' ∈ H', ψ v' ≠ ψ g * ψ h' by
    rcases hMain with ⟨Q, hGQ, hFQ, φ, N, hNZ, hSep⟩
    refine ⟨Q, hGQ, hFQ, φ, N, hNZ, fun g hg h hh hEq => ?_⟩
    apply hSep g hg (u * h * u⁻¹) ⟨h, hh, rfl⟩
    simp only [v', map_mul, map_inv]
    rw [hEq]; group
  let π : (FreeGroup α × Multiplicative (Fin r → ℤ)) →* FreeGroup α := MonoidHom.fst _ _
  let ab : (FreeGroup α × Multiplicative (Fin r → ℤ)) → (Fin r → ℤ) :=
    fun x => Multiplicative.toAdd x.2
  have habMul : ∀ x y, ab (x * y) = ab x + ab y := fun _ _ => rfl
  have habInv : ∀ x, ab x⁻¹ = -ab x := fun _ => rfl
  have habOne : ab 1 = 0 := rfl
  by_cases hFree : ∃ g₀ ∈ G, ∃ h₀ ∈ H', π v' = π g₀ * π h₀
  · rcases hFree with ⟨g₀, hg₀, h₀, hh₀, hπEq⟩
    let L : AddSubgroup (Fin r → ℤ) :=
      { carrier := { d | ∃ j ∈ G, ∃ k ∈ H', π j = π k ∧ d = ab j - ab k }
        zero_mem' := ⟨1, G.one_mem, 1, H'.one_mem, rfl, by simp [habOne]⟩
        add_mem' := by
          rintro _ _ ⟨j₁, hj₁, k₁, hk₁, h1, rfl⟩ ⟨j₂, hj₂, k₂, hk₂, h2, rfl⟩
          exact ⟨j₁ * j₂, G.mul_mem hj₁ hj₂, k₁ * k₂, H'.mul_mem hk₁ hk₂,
            by rw [map_mul, map_mul, h1, h2], by rw [habMul, habMul]; abel⟩
        neg_mem' := by
          rintro _ ⟨j, hj, k, hk, h1, rfl⟩
          exact ⟨j⁻¹, G.inv_mem hj, k⁻¹, H'.inv_mem hk,
            by rw [map_inv, map_inv, h1], by rw [habInv, habInv]; abel⟩ }
    let d₀ : Fin r → ℤ := ab v' - ab g₀ - ab h₀
    have hd₀NotL : d₀ ∉ L := by
      rintro ⟨j, hj, k, hk, hπjk, hdEq⟩
      apply hv' (g₀ * j) (G.mul_mem hg₀ hj) (k⁻¹ * h₀) (H'.mul_mem (H'.inv_mem hk) hh₀)
      apply Prod.ext
      · change π v' = π ((g₀ * j) * (k⁻¹ * h₀))
        rw [hπEq, map_mul, map_mul, map_mul, map_inv, hπjk]; group
      · apply Multiplicative.toAdd.injective
        change ab v' = ab ((g₀ * j) * (k⁻¹ * h₀))
        rw [habMul, habMul, habMul, habInv]
        have : ab j - ab k = ab v' - ab g₀ - ab h₀ := hdEq.symm
        calc ab v' = ab g₀ + (ab v' - ab g₀ - ab h₀) + ab h₀ := by abel
          _ = ab g₀ + (ab j - ab k) + ab h₀ := by rw [← this]
          _ = ab g₀ + ab j + (-ab k + ab h₀) := by abel
    rcases exists_modulus_separating_subgroup L {d₀}
      (fun d hd => (Finset.mem_singleton.mp hd) ▸ hd₀NotL) with ⟨N, hNpos, hNsep⟩
    have : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
    let redN (x : Fin r → ℤ) : Fin r → ZMod N := fun i => (x i : ZMod N)
    have hNoJoint : ∀ g ∈ G, ∀ h' ∈ H',
        redN (ab g) + redN (ab h') = redN (ab v') → π v' ≠ π g * π h' := by
      intro g hg h' hh' hMod hFreeEq
      let j := g₀⁻¹ * g
      let k := h₀ * h'⁻¹
      have hjG : j ∈ G := G.mul_mem (G.inv_mem hg₀) hg
      have hkH : k ∈ H' := H'.mul_mem hh₀ (H'.inv_mem hh')
      have hπjk : π j = π k := by
        dsimp only [j, k]; rw [map_mul, map_inv, map_mul, map_inv]
        have h1 : (π g₀)⁻¹ * (π g₀ * π h₀) * (π h')⁻¹ = (π g₀)⁻¹ * (π g * π h') * (π h')⁻¹ := by
          rw [← hπEq, hFreeEq]
        simpa [mul_assoc] using h1.symm
      have hℓL : ab j - ab k ∈ L := ⟨j, hjG, k, hkH, hπjk, rfl⟩
      apply hNsep d₀ (Finset.mem_singleton_self d₀) (ab j - ab k) hℓL
      intro i
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp
      have hiMod := congrFun hMod i
      have hEqDiff : d₀ i - (ab j - ab k) i = ab v' i - (ab g i + ab h' i) := by
        dsimp only [d₀, j, k]
        simp only [Pi.sub_apply, habMul, habInv, Pi.add_apply, Pi.neg_apply]; ring
      rw [hEqDiff]
      simp only [Int.cast_sub, Int.cast_add]
      exact sub_eq_zero.mpr (by simpa [redN] using hiMod.symm)
    let redG : G →* Multiplicative (Fin r → ZMod N) := (mulRedMod r N).comp ((MonoidHom.snd _ _).comp G.subtype)
    let redH : H' →* Multiplicative (Fin r → ZMod N) := (mulRedMod r N).comp ((MonoidHom.snd _ _).comp H'.subtype)
    let KG : Subgroup G := redG.ker
    let KH : Subgroup H' := redH.ker
    have : Group.FG G := hG
    have : Group.FG H' := hH'
    have : Finite (G ⧸ KG) :=
      Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange redG).symm.toEquiv
    have : Finite (H' ⧸ KH) :=
      Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange redH).symm.toEquiv
    have : KG.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have : KH.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have : Group.FG KG := inferInstance
    have : Group.FG KH := inferInstance
    let πG : G →* FreeGroup α := π.comp G.subtype
    let πH : H' →* FreeGroup α := π.comp H'.subtype
    let G₀ : Subgroup (FreeGroup α) := KG.map πG
    let H₀ : Subgroup (FreeGroup α) := KH.map πH
    have hG₀ : G₀.FG := IsMulFG.of_surjective (πG.subgroupMap KG) (πG.subgroupMap_surjective KG)
    have hH₀ : H₀.FG := IsMulFG.of_surjective (πH.subgroupMap KH) (πH.subgroupMap_surjective KH)
    have hResSep : ∀ r₁ : Fin r → ZMod N,
        ∃ (Qr : Type) (_ : Group Qr) (_ : Finite Qr) (φr : FreeGroup α →* Qr),
          ∀ g ∈ G, ∀ h' ∈ H',
            redN (ab g) = r₁ → redN (ab h') = redN (ab v') - r₁ →
            φr (π v') ≠ φr (π g) * φr (π h') := by
      intro r₁
      by_cases hEx : (∃ g₁ ∈ G, redN (ab g₁) = r₁) ∧ (∃ h₁ ∈ H', redN (ab h₁) = redN (ab v') - r₁)
      · rcases hEx with ⟨⟨g₁, hg₁, hgr₁⟩, ⟨h₁, hh₁, hhr₂⟩⟩
        have hOut : ∀ x ∈ G₀, ∀ y ∈ H₀, (π g₁)⁻¹ * π v' * (π h₁)⁻¹ ≠ x * y := by
          rintro _ ⟨⟨g', hg'⟩, hkg, rfl⟩ _ ⟨⟨h', hh'⟩, hkh, rfl⟩ hEq
          have hg'0 : redN (ab g') = 0 := by
            have h1 : redG ⟨g', hg'⟩ = 1 := hkg
            simpa [redG, mulRedMod, redN, ab] using congrArg Multiplicative.toAdd h1
          have hh'0 : redN (ab h') = 0 := by
            have h1 : redH ⟨h', hh'⟩ = 1 := hkh
            simpa [redH, mulRedMod, redN, ab] using congrArg Multiplicative.toAdd h1
          apply hNoJoint (g₁ * g') (G.mul_mem hg₁ hg') (h' * h₁) (H'.mul_mem hh' hh₁)
          · funext i
            simp only [Pi.add_apply, redN, habMul, Int.cast_add]
            have h1 := congrFun hgr₁ i
            have h2 := congrFun hg'0 i
            have h3 := congrFun hh'0 i
            have h4 := congrFun hhr₂ i
            simp only [redN, Pi.zero_apply, Pi.sub_apply] at h1 h2 h3 h4
            rw [h1, h2, h3, h4]; ring
          · have h1 := congrArg (fun z => π g₁ * z * π h₁) hEq
            simp only [πG, πH, MonoidHom.comp_apply, Subgroup.coe_subtype, map_mul, mul_assoc] at h1 ⊢
            simpa [mul_assoc] using h1
        rcases hRZ G₀ H₀ hG₀ hH₀ ((π g₁)⁻¹ * π v' * (π h₁)⁻¹) hOut with ⟨Qr, hGQr, hFQr, φr, hφr⟩
        refine ⟨Qr, hGQr, hFQr, φr, fun g hg h' hh' hrg hrh hEq => ?_⟩
        have hkg : (⟨g₁⁻¹ * g, G.mul_mem (G.inv_mem hg₁) hg⟩ : G) ∈ KG := by
          change redG ⟨g₁⁻¹ * g, _⟩ = 1
          apply Multiplicative.toAdd.injective
          change redN (ab (g₁⁻¹ * g)) = 0
          funext i
          have h1 := congrFun hrg i; have h2 := congrFun hgr₁ i
          simp only [redN, habMul, habInv, Pi.add_apply, Pi.neg_apply, Int.cast_add, Int.cast_neg,
            Pi.zero_apply] at h1 h2 ⊢
          rw [h1, h2, neg_add_cancel]
        have hkh : (⟨h' * h₁⁻¹, H'.mul_mem hh' (H'.inv_mem hh₁)⟩ : H') ∈ KH := by
          change redH ⟨h' * h₁⁻¹, _⟩ = 1
          apply Multiplicative.toAdd.injective
          change redN (ab (h' * h₁⁻¹)) = 0
          funext i
          have h1 := congrFun hrh i; have h2 := congrFun hhr₂ i
          simp only [redN, habMul, habInv, Pi.add_apply, Pi.neg_apply, Int.cast_add, Int.cast_neg,
            Pi.zero_apply] at h1 h2 ⊢
          rw [h1, h2, add_neg_cancel]
        apply hφr (π (g₁⁻¹ * g)) ⟨⟨g₁⁻¹ * g, _⟩, hkg, rfl⟩ (π (h' * h₁⁻¹)) ⟨⟨h' * h₁⁻¹, _⟩, hkh, rfl⟩
        simp only [map_mul, map_inv]
        rw [hEq]; group
      · refine ⟨PUnit, inferInstance, inferInstance, 1, fun g hg h' hh' hrg hrh _ => ?_⟩
        exact hEx ⟨⟨g, hg, hrg⟩, ⟨h', hh', hrh⟩⟩
    let Qr (r₁ : Fin r → ZMod N) : Type := (hResSep r₁).choose
    let : ∀ r₁, Group (Qr r₁) := fun r₁ => (hResSep r₁).choose_spec.choose
    have : ∀ r₁, Finite (Qr r₁) := fun r₁ => (hResSep r₁).choose_spec.choose_spec.choose
    let φr (r₁ : Fin r → ZMod N) : FreeGroup α →* Qr r₁ :=
      (hResSep r₁).choose_spec.choose_spec.choose_spec.choose
    have hφrSpec : ∀ r₁ g (_ : g ∈ G) h' (_ : h' ∈ H'),
        redN (ab g) = r₁ → redN (ab h') = redN (ab v') - r₁ →
        φr r₁ (π v') ≠ φr r₁ (π g) * φr r₁ (π h') :=
      fun r₁ => (hResSep r₁).choose_spec.choose_spec.choose_spec.choose_spec
    let Q : Type := ∀ r₁ : Fin r → ZMod N, Qr r₁
    let φ : FreeGroup α →* Q := MonoidHom.pi φr
    refine ⟨Q, inferInstance, inferInstance, φ, N, inferInstance, fun g hg h' hh' hEq => ?_⟩
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    have hModSum : redN (ab g) + redN (ab h') = redN (ab v') := by
      have hAdd := congrArg Multiplicative.toAdd h2
      simpa [mulRedMod, redN, ab, eq_comm] using hAdd.symm
    let r₁ := redN (ab g)
    have hrh : redN (ab h') = redN (ab v') - r₁ := eq_sub_of_add_eq' hModSum
    have hCoord := congrFun h1 r₁
    refine hφrSpec r₁ g hg h' hh' rfl hrh ?_
    change φ v'.1 r₁ = (φ g.1 * φ h'.1) r₁ at hCoord
    rw [Pi.mul_apply] at hCoord
    exact hCoord
  · push Not at hFree
    let Gπ : Subgroup (FreeGroup α) := G.map π
    let Hπ : Subgroup (FreeGroup α) := H'.map π
    have hGπ : Gπ.FG := by
      have : IsMulFG G := hG
      exact IsMulFG.of_surjective (π.subgroupMap G) (π.subgroupMap_surjective G)
    have hHπ : Hπ.FG := by
      have : IsMulFG H' := hH'
      exact IsMulFG.of_surjective (π.subgroupMap H') (π.subgroupMap_surjective H')
    have hNotIn : ∀ g ∈ Gπ, ∀ h ∈ Hπ, π v' ≠ g * h := by
      rintro _ ⟨g, hg, rfl⟩ _ ⟨h', hh', rfl⟩
      exact hFree g hg h' hh'
    rcases hRZ Gπ Hπ hGπ hHπ (π v') hNotIn with ⟨Q, hGQ, hFQ, φ, hφ⟩
    refine ⟨Q, hGQ, hFQ, φ, 1, inferInstance, fun g hg h' hh' hEq => ?_⟩
    have hFst := congrArg Prod.fst hEq
    exact hφ (π g) ⟨g, hg, rfl⟩ (π h') ⟨h', hh', rfl⟩ (by simpa [π] using hFst)

end Part4FreeEdgeAndLongArms

end TCFieldEquivPointJoinAndSaturatedNoGo
end Causality
