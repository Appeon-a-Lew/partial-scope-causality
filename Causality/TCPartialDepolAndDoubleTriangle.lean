import Causality.TCGluingAndDepolarizingLift

/-!
# Universal `≤ 3`-Premise Scalar Cutoff, Sharp Double-Triangle `d = 1 → 2` Phase Transition, Selective Partial-Sink Depolarization, & Rank-Free Diamond Residual Reductions (`TCPartialDepolAndDoubleTriangle`)

Four sharp structural theorems advancing Goal 2B (unobserved-hub / cross-lobe-coupled cyclic
networks and graph-independent premise-count cutoffs), Goal 2A (selective partial-sink
depolarization for non-upward-closed partial-scope marginals), and the remaining diamond
frontier (`99aacc86` and `k = 11 {3,7,10}`):

## Part 1 — Universal `≤ 3`-Premise Scalar Cutoff (Arbitrary Finite Hypergraphs!)
* `le3_premises_hyperTNEntails_iff_dim1`: On **ANY** finite hypergraph `(E, L, inc)` (arbitrary
  leg degrees, arbitrary cycles, **even disconnected premises**!), with at most 3 premises
  `Prem.card ≤ 3` satisfying boundary closure `boundaryLegs inc p.1 ⊆ p.2` and
  `p.2 ⊆ p.1.biUnion inc`, global `HyperTNEntails inc Prem` holds **IF AND ONLY IF**
  dimension-1 entailment `HyperTNEntailsDim1 inc Prem` holds!

## Part 2 — Sharp Coupled-Lobe Double-Triangle `d = 1 → 2` Phase Transition
* `dt_3_6_7_29_properties`: On the double triangle `(h, x, y, u, v)` with 4 connected exact-boundary
  premises `{h,x}, {x,y}, {h,x,y}, {h,y,u,v}` (masks `3, 6, 7, 29`): the hub `{h}` is unobserved,
  `{h,y,u,v}` couples both lobes, and EVERY edge is summed in some premise (zero feedback cuts).
* `dt_3_6_7_29_entails_dim1`: Dimension 1 entails full-contraction equality (`χ₃₁ = χ₃ + χ₆ - χ₇ + χ₂₉`).
* `dt_three_reps_not_entails_dim2`: A single explicit rational diagonal witness of dimension 2 on
  lobe `hxy` (and dimension 1 on `huv`, full contractions `2 ≠ 8`) simultaneously refutes
  `HyperTNEntails` on ALL THREE non-trivial 4-premise symmetry representatives `(3,6,7,29)`,
  `(6,7,11,21)`, and `(6,11,15,29)`, proving the `≤ 3`-premise cutoff `d = 1` is sharp!

## Part 3 — Selective Partial-Sink Depolarization Endomorphism & Triangle + Outgoing Edge Witness
* `partialDepolModel`: For **ANY** finite ADMG `G`, **ANY** finite domain `D`, **ANY** subset
  `L : Finset V`, any parent-local `M : CrossScopeDistrictModel G D`, and any `λ ∈ [0, 1]`,
  depolarizing ONLY vertices in `L` produces a valid `CrossScopeDistrictModel G D` interpolating
  from `q_S^{(0)} = unifWeight D (S ∩ L) * M.q (S \ L)` to `M`.
* `partialDepolModel_preserves_query_of_noStrictAnc`: For **ANY** partial-scope query `(X, Y)`
  (NO upward-closure needed!), if `L` contains no strict directed ancestor of `X` in `G[V \ Y]`,
  exact agreement `csQuery M₁ X Y = csQuery M₂ X Y` is preserved for ALL `λ ∈ [0, 1]`.
* `partialDepolModel_exists_small_sep_query`: Any target query separation survives for arbitrarily
  small `λ ∈ (0, δ)` (pure polynomial root finiteness, zero `Analysis` imports).
* `triEdge_fullDepol_breaks_but_partialDepol_and_SEM_separate`: On the binary 4-node ADMG
  `A ↔ C ↔ D ↔ A, A → B` with premises `{P(A,C,D), P(B)}` and target `P(B | do(A))`:
  (1) `(triEdgeM₀, triEdgeM₁)` is a matched `CrossScopeDistrictModel` twin whose shared triangle
      law violates the SEM Finner/Cauchy–Schwarz bound by `-113/4096 < 0`;
  (2) full all-vertex `depolModel` breaks agreement on `P(B)` at every `λ ∈ (0, 1)`
      (`Δ = 3 λ (λ - 1) / 64 ≠ 0`);
  (3) selective sink-only `partialDepolModel` (`L = {B}`) preserves BOTH premises for all `λ ∈ [0, 1]`
      and target separation for all `λ ∈ (0, 1]`, AND an explicit positive SEM twin proves
      `¬ PGIdentifiableOn triEdgeGraph triEdgeDom triEdgePrem {3} {0}`.

## Part 4 — Rank-Free `99aacc86` Wire-2 Residual Formula & `k = 11` Two-Cubic-Row Ghost Cancellation
* `f99aacc86_wire2_residual_eq`: On **ANY** `SplitBoxTwin 5 F5_99aacc86` (arbitrary core & ghost
  ranks!) and ANY 34-block projection `Q` fixing Model 1's 34-span:
  `T₁ - T₂ = ∑_b p₂(b) * eval99Ghost2 W₂ b (Q d_b - d_b)`, while replacing the wire-2 ghost
  `u_{2,b}` by the core vector `b₂` makes the sum vanish identically (`= 0`)!
* `k11_twoCubicRow_ghostCancel`: Exact rank-free 4-ghost cancellation identity
  `v_j^3 ⊗ R_i - v_i^3 ⊗ R_j` for any two model-A cubic rows in arbitrary ambient core dimension,
  together with linear-map transport `k11_linearMap_transport`.
-/

namespace Causality.TCPartialDepolAndDoubleTriangle

open Causality
open Causality.PartialScope
open Causality.TransferCalculus
open Causality.TCGeneralTNGenInv
open Causality.TCDegree2Realification
open Causality.TCK10K12Resolution
open Causality.TCAffRelLiftAndDiamondSpan
open Causality.TCForestDecidabilityAndBlockTransfer
open Causality.TCCycleDichotomyAndNestedMarkov
open Causality.TCFeedbackCutAndInterpolation
open Causality.TCGluingAndDepolarizingLift
open scoped BigOperators

/-! ==========================================================================
## Part 1 — Universal `≤ 3`-Premise Scalar Cutoff (Arbitrary Finite Hypergraphs!)
========================================================================== -/

section UniversalLe3Premises

/-- Boundary legs of a factor subset `A : Finset E`: legs touching BOTH `A` and `Aᶜ`. -/
def boundaryLegs {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (A : Finset E) : Finset L :=
  Finset.univ.filter (fun l => (∃ e ∈ A, l ∈ inc e) ∧ (∃ e : E, e ∉ A ∧ l ∈ inc e))

/-- Dimension-1 (scalar) tensor-network entailment: every leg has domain `PUnit`. -/
def HyperTNEntailsDim1 {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L)) : Prop :=
  ∀ (T₁ T₂ : ∀ e : E, HNTensor (fun _ : L => PUnit) (inc e)),
    (∀ p ∈ Prem, evalSubTN inc T₁ p.1 p.2 = evalSubTN inc T₂ p.1 p.2) →
    evalFullTN inc T₁ ∅ = evalFullTN inc T₂ ∅

/-- In dimension 1 (`Dom := fun _ => PUnit`), `evalSubTN inc T A O x` is `∏ e ∈ A, T e (fun _ => PUnit.unit)`. -/
lemma evalSubTN_dim1 {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (T : ∀ e : E, HNTensor (fun _ : L => PUnit) (inc e))
    (A : Finset E) (O : Finset L) (x : LegAssign (fun _ : L => PUnit) O) :
    evalSubTN inc T A O x = ∏ e ∈ A, T e (fun _ => PUnit.unit) := by
  unfold evalSubTN
  rw [Finset.sum_eq_single (fun _ => PUnit.unit)]
  · have hEq : ∀ e : ↥A, T e.1 (fun l => if h : l.1 ∈ O then x ⟨l.1, h⟩ else PUnit.unit) = T e.1 (fun _ => PUnit.unit) :=
      fun e => congrArg (T e.1) (funext (fun _ => rfl))
    simp_rw [hEq]
    exact Finset.prod_coe_sort A (fun e => T e (fun _ => PUnit.unit))
  · intro w _ hne; exfalso; apply hne; funext l; rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Soundness of a single monochromatic premise flip: if `boundaryLegs inc A ⊆ O` and
`O ⊆ A.biUnion inc`, and `evalSubTN inc T₁ A O = evalSubTN inc T₂ A O`, then for ANY two
networks `Tleft`, `Tright` that agree outside `A` and equal `T₁`, `T₂` on `A`, their full
contractions coincide! -/
lemma evalFullTN_eq_of_monoFlip {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (A : Finset E) (O : Finset L)
    (hBdry : boundaryLegs inc A ⊆ O) (hOsub : O ⊆ A.biUnion inc)
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₁ T₂ Tleft Tright : ∀ e : E, HNTensor Dom (inc e))
    (hPrem : evalSubTN inc T₁ A O = evalSubTN inc T₂ A O)
    (hL_in : ∀ e ∈ A, Tleft e = T₁ e) (hR_in : ∀ e ∈ A, Tright e = T₂ e)
    (hOut : ∀ e, e ∉ A → Tleft e = Tright e) :
    evalFullTN inc Tleft ∅ = evalFullTN inc Tright ∅ := by
  funext x₀
  unfold evalFullTN evalSubTN
  let All : Finset L := Finset.univ.biUnion inc \ ∅
  let Int : Finset L := A.biUnion inc \ O
  have hIntSub : Int ⊆ All := by
    intro l hl
    rcases Finset.mem_sdiff.mp hl with ⟨hlA, _⟩
    rcases Finset.mem_biUnion.mp hlA with ⟨e, _, hle⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, hle⟩, Finset.notMem_empty l⟩
  have hOAll : O ⊆ All \ Int := by
    intro l hlO
    have hlA := hOsub hlO
    rcases Finset.mem_biUnion.mp hlA with ⟨e, _, hle⟩
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, hle⟩, Finset.notMem_empty l⟩,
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
  rw [← Equiv.sum_comp eSplit.symm, ← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro wExt _
  let xO : LegAssign Dom O := fun l => wExt ⟨l.1, hOAll l.2⟩
  -- For any `T` agreeing with `Tbase` on `A` and with `Tleft` outside `A`, pull out `E \ A`!
  have hPull : ∀ (T Tbase : ∀ e : E, HNTensor Dom (inc e)),
      (∀ e ∈ A, T e = Tbase e) →
      (∀ e, e ∉ A → T e = Tleft e) →
      (∑ wIn : LegAssign Dom Int,
        ∏ e : ↥(Finset.univ : Finset E),
          T e.1 (fun l => if h : l.1 ∈ (∅ : Finset L) then x₀ ⟨l.1, h⟩
            else eSplit.symm (wExt, wIn) ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, h⟩⟩)) =
      (∏ e : ↥(Finset.univ \ A),
        Tleft e.1 (fun l => wExt ⟨l.1, Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, Finset.mem_univ e.1, l.2⟩, Finset.notMem_empty l.1⟩,
           hNoOut e.1 (Finset.mem_sdiff.mp e.2).2 l.1 l.2⟩⟩)) *
      evalSubTN inc Tbase A O xO := by
    intro T Tbase hIn hOutT
    unfold evalSubTN
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro wIn _
    rw [← Equiv.prod_comp (Equiv.subtypeUnivEquiv (fun _ : E => Finset.mem_univ _)).symm]
    dsimp only [Equiv.subtypeUnivEquiv, Equiv.coe_fn_symm_mk]
    rw [← Finset.prod_sdiff (Finset.subset_univ A)]
    congr 1
    · rw [← Finset.prod_coe_sort (Finset.univ \ A)]
      apply Finset.prod_congr rfl; intro e _
      have hne : e.1 ∉ A := (Finset.mem_sdiff.mp e.2).2
      rw [hOutT e.1 hne]
      apply congrArg (Tleft e.1); funext l
      have h1 : l.1 ∉ (∅ : Finset L) := Finset.notMem_empty _
      have h2 : l.1 ∉ Int := hNoOut e.1 hne l.1 l.2
      simp only [h1, h2, ↓reduceDIte, eSplit, Equiv.coe_fn_symm_mk]
    · rw [← Finset.prod_coe_sort A]
      apply Finset.prod_congr rfl; intro e _
      rw [hIn e.1 e.2]
      apply congrArg (Tbase e.1); funext l
      have h1 : l.1 ∉ (∅ : Finset L) := Finset.notMem_empty _
      by_cases hO : l.1 ∈ O
      · have hNotInt : l.1 ∉ Int := fun h => (Finset.mem_sdiff.mp h).2 hO
        simp only [h1, hO, hNotInt, ↓reduceDIte, eSplit, Equiv.coe_fn_symm_mk, xO]
      · have hInInt : l.1 ∈ Int := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, hO⟩
        simp only [h1, hO, hInInt, ↓reduceDIte, eSplit, Equiv.coe_fn_symm_mk]
  rw [hPull Tleft T₁ hL_in (fun _ _ => rfl),
      hPull Tright T₂ hR_in (fun e hne => (hOut e hne).symm),
      congrFun hPrem xO]

/-- Product of `±1` over `A` determined by its `ZMod 2` parity sum. -/
lemma prod_negOne_of_sum_zmod2 {E : Type} [DecidableEq E] (s : E → Bool) (A : Finset E) :
    ((∑ e ∈ A, if s e then (1 : ZMod 2) else 0) = 0 → (∏ e ∈ A, if s e then (-1 : ℝ) else 1) = 1) ∧
    ((∑ e ∈ A, if s e then (1 : ZMod 2) else 0) = 1 → (∏ e ∈ A, if s e then (-1 : ℝ) else 1) = -1) := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => by simp, fun h => by simp at h⟩
  | @insert a A' ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    cases hsa : s a
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, one_mul]
      exact ih
    · simp only [↓reduceIte, neg_mul, one_mul]
      have hcases : (∑ e ∈ A', if s e then (1 : ZMod 2) else 0) = 0 ∨
          (∑ e ∈ A', if s e then (1 : ZMod 2) else 0) = 1 := by
        have hZ2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        exact hZ2 _
      constructor
      · intro h
        rcases hcases with h0 | h1
        · rw [h0] at h; exact absurd h (by decide)
        · rw [ih.2 h1]; norm_num
      · intro h
        rcases hcases with h0 | h1
        · rw [ih.1 h0]
        · rw [h1] at h; exact absurd h (by decide)

/-- Over `ZMod 2`, if a vector `v₀` does not lie in a subspace `W ⊆ (E → ZMod 2)`, there is a
sign vector `s : E → Bool` orthogonal to `W` with `∑_e s(e) v₀(e) = 1 (mod 2)`! -/
lemma exists_zmod2_hyperplane_sep {E : Type} [Fintype E] [DecidableEq E]
    (W : Submodule (ZMod 2) (E → ZMod 2)) (v₀ : E → ZMod 2) (hv₀ : v₀ ∉ W) :
    ∃ s : E → Bool,
      (∀ w ∈ W, (∑ e : E, (if s e then (1 : ZMod 2) else 0) * w e) = 0) ∧
      (∑ e : E, (if s e then (1 : ZMod 2) else 0) * v₀ e) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases Submodule.exists_isCompl W with ⟨T, hWT⟩
  let πT : (E → ZMod 2) →ₗ[ZMod 2] T := T.projectionOnto W hWT.symm
  have hπnz : (πT v₀).val ≠ 0 := by
    intro h0
    have hmem : v₀ ∈ W ⊔ T := by rw [hWT.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨w, hw, t, ht, hwt⟩
    have hπt : πT v₀ = ⟨t, ht⟩ := by
      rw [← hwt, map_add, Submodule.projectionOnto_apply_right hWT.symm ⟨w, hw⟩,
          Submodule.projectionOnto_apply_left hWT.symm ⟨t, ht⟩, zero_add]
    have ht0 : t = 0 := by
      have hval := congrArg Subtype.val hπt
      rw [h0] at hval; exact hval.symm
    rw [ht0, add_zero] at hwt
    exact hv₀ (hwt ▸ hw)
  have hexE : ∃ e₀ : E, (πT v₀).val e₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hπnz (funext hall)
  rcases hexE with ⟨e₀, he₀⟩
  let φ : E → ZMod 2 := fun e => (πT (Pi.single e 1)).val e₀
  have hEval : ∀ u : E → ZMod 2, (∑ e : E, φ e * u e) = (πT u).val e₀ := by
    intro u
    have hdec : u = ∑ e : E, u e • Pi.single e (1 : ZMod 2) := by
      funext k; simp [Finset.sum_apply, Pi.single_apply]
    have hπ : πT u = ∑ e : E, u e • πT (Pi.single e (1 : ZMod 2)) := by
      conv_lhs => rw [hdec]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun e _ => map_smul _ _ _)
    have hi := congrFun (congrArg Subtype.val hπ) e₀
    simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul] at hi
    rw [hi]; apply Finset.sum_congr rfl; intro e _; dsimp only [φ]; ring
  let s : E → Bool := fun e => decide (φ e = 1)
  have hsEq : ∀ e : E, (if s e then (1 : ZMod 2) else 0) = φ e := by
    intro e
    have hZ2 : ∀ z : ZMod 2, (if decide (z = 1) then (1 : ZMod 2) else 0) = z := by
      intro z; fin_cases z <;> rfl
    exact hZ2 (φ e)
  refine ⟨s, fun w hw => ?_, ?_⟩
  · simp_rw [hsEq, hEval]
    have h0 : πT w = 0 := Submodule.projectionOnto_apply_right hWT.symm ⟨w, hw⟩
    rw [h0]; rfl
  · simp_rw [hsEq, hEval]
    have hZ2 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by
      intro z hz; fin_cases z
      · exact absurd rfl hz
      · rfl
    exact hZ2 _ he₀

/-- Indicator vector of a subset `A : Finset E` in `E → ZMod 2`. -/
def indZ2 {E : Type} [DecidableEq E] (A : Finset E) : E → ZMod 2 :=
  fun e => if e ∈ A then 1 else 0

/-- **HEADLINE THEOREM 1A (`le3_premises_hyperTNEntails_iff_dim1` — Universal `≤ 3`-Premise Scalar Cutoff):**
On **ANY** finite hypergraph `(E, L, inc)` (arbitrary leg degrees, arbitrary cycles, **even
disconnected premises**!), for **ANY** premise set `Prem` with `Prem.card ≤ 3` such that every
premise `(A, O) ∈ Prem` is boundary-closed (`boundaryLegs inc A ⊆ O`) with `O ⊆ A.biUnion inc`:
  `HyperTNEntails inc Prem ↔ HyperTNEntailsDim1 inc Prem`! -/
theorem le3_premises_hyperTNEntails_iff_dim1 {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (hCard : Prem.card ≤ 3)
    (hBdry : ∀ p ∈ Prem, boundaryLegs inc p.1 ⊆ p.2)
    (hOsub : ∀ p ∈ Prem, p.2 ⊆ p.1.biUnion inc) :
    HyperTNEntails inc Prem ↔ HyperTNEntailsDim1 inc Prem := by
  constructor
  · intro hEnt T₁ T₂ hP; exact hEnt (fun _ => PUnit) T₁ T₂ hP
  · intro hDim1
    -- Step 1: Show `(fun _ : E => (1 : ZMod 2))` lies in the `ZMod 2`-span of `{indZ2 p.1 | p ∈ Prem}`!
    let S : Finset (Finset E) := Prem.image Prod.fst
    have hScard : S.card ≤ 3 := le_trans Finset.card_image_le hCard
    let W : Submodule (ZMod 2) (E → ZMod 2) := Submodule.span (ZMod 2) ((S.image indZ2 : Finset (E → ZMod 2)) : Set (E → ZMod 2))
    have hOneInW : (fun _ : E => (1 : ZMod 2)) ∈ W := by
      by_contra hNotIn
      rcases exists_zmod2_hyperplane_sep W (fun _ => 1) hNotIn with ⟨s, hsW, hs1⟩
      -- Construct dim-1 sign counterexample `T₁ ≡ 1`, `T₂(e) = if s e then -1 else 1`!
      let T₁ : ∀ e : E, HNTensor (fun _ : L => PUnit) (inc e) := fun _ _ => 1
      let T₂ : ∀ e : E, HNTensor (fun _ : L => PUnit) (inc e) := fun e _ => if s e then -1 else 1
      have hP : ∀ p ∈ Prem, evalSubTN inc T₁ p.1 p.2 = evalSubTN inc T₂ p.1 p.2 := by
        intro p hp; funext x
        rw [evalSubTN_dim1, evalSubTN_dim1]
        dsimp only [T₁, T₂]
        rw [Finset.prod_const_one]
        have hMemW : indZ2 p.1 ∈ W :=
          Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hp)))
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
      have hFull := congrFun (hDim1 T₁ T₂ hP) (fun l => nomatch l.2)
      unfold evalFullTN at hFull
      rw [evalSubTN_dim1, evalSubTN_dim1] at hFull
      dsimp only [T₁, T₂] at hFull
      rw [Finset.prod_const_one] at hFull
      have hSum1 : (∑ e : E, if s e then (1 : ZMod 2) else 0) = 1 := by
        simpa using hs1
      rw [(prod_negOne_of_sum_zmod2 s Finset.univ).2 hSum1] at hFull
      norm_num at hFull
    -- Step 2: Extract a subset `J ⊆ S` (`J.card ≤ 3`) whose indicator sum in `ZMod 2` equals `1`!
    have hExJ : ∃ J ⊆ S, ∀ e : E, (∑ A ∈ J, indZ2 A e) = 1 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [Submodule.mem_span_finset] at hOneInW
      rcases hOneInW with ⟨c, hcSupp, hcSum⟩
      let J : Finset (Finset E) := S.filter (fun A => c (indZ2 A) = 1)
      refine ⟨J, Finset.filter_subset _ _, fun e => ?_⟩
      have he := congrFun hcSum e
      rw [Finset.sum_apply] at he
      -- Re-index over `S.image indZ2` via injectivity of `indZ2`!
      have hindInj : Function.Injective (indZ2 (E := E)) := by
        intro A B hAB
        ext x
        have hx := congrFun hAB x
        by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [indZ2, ha, hb] at hx ⊢
      have hRew : (∑ v ∈ S.image indZ2, (c v • v) e) = ∑ A ∈ J, indZ2 A e := by
        rw [Finset.sum_image (fun a _ b _ h => hindInj h)]
        rw [← Finset.sum_filter_add_sum_filter_not S (fun A => c (indZ2 A) = 1)]
        have hZero : (∑ A ∈ S.filter (fun A => ¬ c (indZ2 A) = 1), (c (indZ2 A) • indZ2 A) e) = 0 := by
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
    -- Helper: every `A ∈ J` comes from a premise `(A, O) ∈ Prem`!
    have hGetPrem : ∀ A ∈ J, ∃ O : Finset L, (A, O) ∈ Prem := by
      intro A hA
      rcases Finset.mem_image.mp (hJS hA) with ⟨⟨A', O⟩, hp, hEq⟩
      dsimp only at hEq; subst hEq; exact ⟨O, hp⟩
    -- Helper: monochromatic flip of a single subset `A ∈ J` on an arbitrary `Dom`!
    intro Dom _ _ T₁ T₂ hPrem
    have hFlip : ∀ (A : Finset E), A ∈ J →
        ∀ (Tl Tr : ∀ e : E, HNTensor Dom (inc e)),
          (∀ e ∈ A, Tl e = T₁ e) → (∀ e ∈ A, Tr e = T₂ e) → (∀ e, e ∉ A → Tl e = Tr e) →
          evalFullTN inc Tl ∅ = evalFullTN inc Tr ∅ := by
      intro A hA Tl Tr hL hR hO
      rcases hGetPrem A hA with ⟨O, hp⟩
      have hB : boundaryLegs inc A ⊆ O := hBdry (A, O) hp
      have hOs : O ⊆ A.biUnion inc := hOsub (A, O) hp
      have hPe : evalSubTN inc T₁ A O = evalSubTN inc T₂ A O := hPrem (A, O) hp
      exact evalFullTN_eq_of_monoFlip inc A O hB hOs T₁ T₂ Tl Tr hPe hL hR hO
    have hFlipRev : ∀ (A : Finset E), A ∈ J →
        ∀ (Tl Tr : ∀ e : E, HNTensor Dom (inc e)),
          (∀ e ∈ A, Tl e = T₂ e) → (∀ e ∈ A, Tr e = T₁ e) → (∀ e, e ∉ A → Tl e = Tr e) →
          evalFullTN inc Tl ∅ = evalFullTN inc Tr ∅ := by
      intro A hA Tl Tr hL hR hO
      exact (hFlip A hA Tr Tl hR hL (fun e hne => (hO e hne).symm)).symm
    -- Case split on `J.card ∈ {0, 1, 2, 3}`!
    interval_cases hJc : J.card
    · -- `J = ∅`: `E` is empty!
      have hJempty : J = ∅ := Finset.card_eq_zero.mp hJc
      have hEempty : IsEmpty E := ⟨fun e => by
        have h1 := hJsum e; rw [hJempty, Finset.sum_empty] at h1; exact absurd h1 (by decide)⟩
      funext x₀; unfold evalFullTN evalSubTN
      simp
    · -- `J = {A₁}`: `A₁ = Finset.univ`, 1 flip!
      rcases Finset.card_eq_one.mp hJc with ⟨A₁, rfl⟩
      have hA1 : ∀ e : E, e ∈ A₁ := fun e => by
        have h1 := hJsum e; simp only [Finset.sum_singleton, indZ2] at h1
        by_contra hne; simp [hne] at h1
      exact hFlip A₁ (Finset.mem_singleton_self A₁) T₁ T₂ (fun _ _ => rfl) (fun _ _ => rfl)
        (fun e hne => absurd (hA1 e) hne)
    · -- `J = {A₁, A₂}`: disjoint partition of `E`, 2 flips!
      rcases Finset.card_eq_two.mp hJc with ⟨A₁, A₂, hne12, rfl⟩
      have hPart : ∀ e : E, (e ∈ A₁ ∧ e ∉ A₂) ∨ (e ∉ A₁ ∧ e ∈ A₂) := fun e => by
        have h1 := hJsum e
        rw [Finset.sum_pair hne12] at h1
        by_cases ha : e ∈ A₁ <;> by_cases hb : e ∈ A₂ <;> simp [indZ2, ha, hb] at h1 ⊢
      let Tm : ∀ e : E, HNTensor Dom (inc e) := fun e => if e ∈ A₁ then T₂ e else T₁ e
      have h1 : evalFullTN inc T₁ ∅ = evalFullTN inc Tm ∅ :=
        hFlip A₁ (by simp) T₁ Tm (fun _ _ => rfl) (fun e he => by simp [Tm, he]) (fun e hne => by simp [Tm, hne])
      have h2 : evalFullTN inc Tm ∅ = evalFullTN inc T₂ ∅ :=
        hFlip A₂ (by simp) Tm T₂
          (fun e he => by
            rcases hPart e with ⟨_, hna2⟩ | ⟨hna1, _⟩
            · exact absurd he hna2
            · simp [Tm, hna1])
          (fun _ _ => rfl)
          (fun e hne => by
            rcases hPart e with ⟨ha1, _⟩ | ⟨_, ha2⟩
            · simp [Tm, ha1]
            · exact absurd ha2 hne)
      exact h1.trans h2
    · -- `J = {A₁, A₂, A₃}`: every `e ∈ E` belongs to 1 or 3 of `{A₁, A₂, A₃}`!
      rcases Finset.card_eq_three.mp hJc with ⟨A₁, A₂, A₃, h12, h13, h23, hJeq⟩
      subst hJeq
      have hS_eq_J : S = {A₁, A₂, A₃} :=
        (Finset.eq_of_subset_of_card_le hJS (by rw [hJc]; exact hScard)).symm
      have hCount : ∀ e : E,
          (e ∈ A₁ ∧ e ∈ A₂ ∧ e ∈ A₃) ∨
          (e ∈ A₁ ∧ e ∉ A₂ ∧ e ∉ A₃) ∨
          (e ∉ A₁ ∧ e ∈ A₂ ∧ e ∉ A₃) ∨
          (e ∉ A₁ ∧ e ∉ A₂ ∧ e ∈ A₃) := fun e => by
        have h1 := hJsum e
        have h1not : A₁ ∉ ({A₂, A₃} : Finset (Finset E)) := by simp [h12, h13]
        rw [Finset.sum_insert h1not, Finset.sum_pair h23] at h1
        by_cases ha : e ∈ A₁ <;> by_cases hb : e ∈ A₂ <;> by_cases hc : e ∈ A₃ <;>
          simp [indZ2, ha, hb, hc] at h1 ⊢
      let T : Finset E := A₁ ∩ A₂ ∩ A₃
      let U₁ : Finset E := A₁ \ T
      let U₂ : Finset E := A₂ \ T
      let U₃ : Finset E := A₃ \ T
      -- Reusable 3-flip helper when one `A_c = T` (i.e., `A_c ⊆ A_a`, `A_c ⊆ A_b`, and `A_a \ A_c, A_b \ A_c, A_c` partition `E`)!
      have hThreeFlip : ∀ (Ac Aa Ab : Finset E), Ac ∈ ({A₁, A₂, A₃} : Finset (Finset E)) →
          Aa ∈ ({A₁, A₂, A₃} : Finset (Finset E)) → Ab ∈ ({A₁, A₂, A₃} : Finset (Finset E)) →
          (∀ e : E, (e ∈ Ac ∧ e ∈ Aa ∧ e ∈ Ab) ∨ (e ∉ Ac ∧ e ∈ Aa ∧ e ∉ Ab) ∨ (e ∉ Ac ∧ e ∉ Aa ∧ e ∈ Ab)) →
          evalFullTN inc T₁ ∅ = evalFullTN inc T₂ ∅ := by
        intro Ac Aa Ab hAc hAa hAb hCov
        let M1 : ∀ e : E, HNTensor Dom (inc e) := fun e => if e ∈ Aa then T₂ e else T₁ e
        let M2 : ∀ e : E, HNTensor Dom (inc e) := fun e => if e ∈ Aa ∧ e ∉ Ac then T₂ e else T₁ e
        have hs1 : evalFullTN inc T₁ ∅ = evalFullTN inc M1 ∅ :=
          hFlip Aa hAa T₁ M1 (fun _ _ => rfl) (fun e he => by simp [M1, he]) (fun e hne => by simp [M1, hne])
        have hs2 : evalFullTN inc M1 ∅ = evalFullTN inc M2 ∅ :=
          hFlipRev Ac hAc M1 M2
            (fun e he => by
              rcases hCov e with ⟨_, haa, _⟩ | ⟨hnac, _, _⟩ | ⟨hnac, _, _⟩
              · simp [M1, haa]
              · exact absurd he hnac
              · exact absurd he hnac)
            (fun e he => by simp [M2, he])
            (fun e hne => by by_cases haa : e ∈ Aa <;> simp [M1, M2, haa, hne])
        have hs3 : evalFullTN inc M2 ∅ = evalFullTN inc T₂ ∅ :=
          hFlip Ab hAb M2 T₂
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
      · -- `T = ∅`: `A₁, A₂, A₃` are pairwise disjoint and cover `E` → 3 flips!
        have hNoAll : ∀ e : E, ¬ (e ∈ A₁ ∧ e ∈ A₂ ∧ e ∈ A₃) := fun e ⟨h1, h2, h3⟩ => by
          have hm : e ∈ T := Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h1, h2⟩, h3⟩
          rw [hTE] at hm; exact Finset.notMem_empty e hm
        let M1 : ∀ e : E, HNTensor Dom (inc e) := fun e => if e ∈ A₁ then T₂ e else T₁ e
        let M2 : ∀ e : E, HNTensor Dom (inc e) := fun e => if e ∈ A₁ ∨ e ∈ A₂ then T₂ e else T₁ e
        have hs1 : evalFullTN inc T₁ ∅ = evalFullTN inc M1 ∅ :=
          hFlip A₁ (by simp) T₁ M1 (fun _ _ => rfl) (fun e he => by simp [M1, he]) (fun e hne => by simp [M1, hne])
        have hs2 : evalFullTN inc M1 ∅ = evalFullTN inc M2 ∅ :=
          hFlip A₂ (by simp) M1 M2
            (fun e he => by
              rcases hCount e with hall | ⟨_, h2, _⟩ | ⟨h1, _, _⟩ | ⟨_, h2, _⟩
              · exact absurd hall (hNoAll e)
              · exact absurd he h2
              · simp [M1, h1]
              · exact absurd he h2)
            (fun e he => by simp [M2, he])
            (fun e hne => by by_cases h1 : e ∈ A₁ <;> simp [M1, M2, h1, hne])
        have hs3 : evalFullTN inc M2 ∅ = evalFullTN inc T₂ ∅ :=
          hFlip A₃ (by simp) M2 T₂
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
            have hm : e ∈ U₁ := Finset.mem_sdiff.mpr ⟨h1, fun ht => h2 (Finset.mem_inter.mp (Finset.mem_inter.mp ht).1).2⟩
            rw [hU1] at hm; exact Finset.notMem_empty e hm
          · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
          · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
        · by_cases hU2 : U₂ = ∅
          · refine hThreeFlip A₂ A₁ A₃ (by simp) (by simp) (by simp) (fun e => ?_)
            rcases hCount e with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
            · exact Or.inl ⟨h2, h1, h3⟩
            · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)
            · exfalso
              have hm : e ∈ U₂ := Finset.mem_sdiff.mpr ⟨h2, fun ht => h1 (Finset.mem_inter.mp (Finset.mem_inter.mp ht).1).1⟩
              rw [hU2] at hm; exact Finset.notMem_empty e hm
            · exact Or.inr (Or.inr ⟨h2, h1, h3⟩)
          · by_cases hU3 : U₃ = ∅
            · refine hThreeFlip A₃ A₁ A₂ (by simp) (by simp) (by simp) (fun e => ?_)
              rcases hCount e with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
              · exact Or.inl ⟨h3, h1, h2⟩
              · exact Or.inr (Or.inl ⟨h3, h1, h2⟩)
              · exact Or.inr (Or.inr ⟨h3, h1, h2⟩)
              · exfalso
                have hm : e ∈ U₃ := Finset.mem_sdiff.mpr ⟨h3, fun ht => h1 (Finset.mem_inter.mp (Finset.mem_inter.mp ht).1).1⟩
                rw [hU3] at hm; exact Finset.notMem_empty e hm
            · -- All four parts `T, U₁, U₂, U₃` are nonempty: explicit dim-1 `(1/2, 2, 2, 2)` witness!
              exfalso
              rcases Finset.nonempty_iff_ne_empty.mpr hTE with ⟨eT, heT⟩
              rcases Finset.nonempty_iff_ne_empty.mpr hU1 with ⟨e1, he1⟩
              rcases Finset.nonempty_iff_ne_empty.mpr hU2 with ⟨e2, he2⟩
              rcases Finset.nonempty_iff_ne_empty.mpr hU3 with ⟨e3, he3⟩
              have heT1 : eT ∈ A₁ := (Finset.mem_inter.mp (Finset.mem_inter.mp heT).1).1
              have heT2 : eT ∈ A₂ := (Finset.mem_inter.mp (Finset.mem_inter.mp heT).1).2
              have heT3 : eT ∈ A₃ := (Finset.mem_inter.mp heT).2
              have he1_mem : e1 ∈ A₁ ∧ e1 ∉ A₂ ∧ e1 ∉ A₃ := by
                rcases Finset.mem_sdiff.mp he1 with ⟨h1, hnt⟩
                rcases hCount e1 with ⟨ha, hb, hc⟩ | h | ⟨hna, _, _⟩ | ⟨hna, _, _⟩
                · exact absurd (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨ha, hb⟩, hc⟩) hnt
                · exact h
                · exact absurd h1 hna
                · exact absurd h1 hna
              have he2_mem : e2 ∉ A₁ ∧ e2 ∈ A₂ ∧ e2 ∉ A₃ := by
                rcases Finset.mem_sdiff.mp he2 with ⟨h2, hnt⟩
                rcases hCount e2 with ⟨ha, hb, hc⟩ | ⟨_, hnb, _⟩ | h | ⟨_, hnb, _⟩
                · exact absurd (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨ha, hb⟩, hc⟩) hnt
                · exact absurd h2 hnb
                · exact h
                · exact absurd h2 hnb
              have he3_mem : e3 ∉ A₁ ∧ e3 ∉ A₂ ∧ e3 ∈ A₃ := by
                rcases Finset.mem_sdiff.mp he3 with ⟨h3, hnt⟩
                rcases hCount e3 with ⟨ha, hb, hc⟩ | ⟨_, _, hnc⟩ | ⟨_, _, hnc⟩ | h
                · exact absurd (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨ha, hb⟩, hc⟩) hnt
                · exact absurd h3 hnc
                · exact absurd h3 hnc
                · exact h
              have hne_T1 : eT ≠ e1 := fun h => he1_mem.2.1 (h ▸ heT2)
              have hne_T2 : eT ≠ e2 := fun h => he2_mem.1 (h ▸ heT1)
              have hne_T3 : eT ≠ e3 := fun h => he3_mem.1 (h ▸ heT1)
              have hne_12 : e1 ≠ e2 := fun h => he2_mem.1 (h ▸ he1_mem.1)
              have hne_13 : e1 ≠ e3 := fun h => he3_mem.1 (h ▸ he1_mem.1)
              have hne_23 : e2 ≠ e3 := fun h => he3_mem.2.1 (h ▸ he2_mem.2.1)
              let S1 : ∀ e : E, HNTensor (fun _ : L => PUnit) (inc e) := fun _ _ => 1
              let val2 (e : E) : ℝ :=
                if e = eT then (1 / 2 : ℝ)
                else if e = e1 ∨ e = e2 ∨ e = e3 then 2
                else 1
              let S2 : ∀ e : E, HNTensor (fun _ : L => PUnit) (inc e) := fun e _ => val2 e
              -- Helper: product of `val2` over `{eT, e_i}` is `1` when `A` contains `eT, e_i` and none of the other `e_j`!
              have hProdPair : ∀ (A : Finset E) (ei : E),
                  eT ∈ A → ei ∈ A → (ei = e1 ∨ ei = e2 ∨ ei = e3) →
                  (∀ e ∈ A, e ≠ eT → e ≠ ei → e ≠ e1 ∧ e ≠ e2 ∧ e ≠ e3) →
                  (∏ e ∈ A, val2 e) = 1 := by
                intro A ei hTA heiA hei_is hOther
                have hneTi : eT ≠ ei := by
                  rcases hei_is with rfl | rfl | rfl <;> assumption
                have hSub : ({eT, ei} : Finset E) ⊆ A := by
                  intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
                  · exact hTA
                  · rw [Finset.mem_singleton.mp hx']; exact heiA
                rw [← Finset.prod_subset hSub]
                · rw [Finset.prod_pair hneTi]
                  dsimp only [val2]
                  simp only [↓reduceIte, hneTi.symm, hei_is]; norm_num
                · intro e heA hneP
                  have h1 : e ≠ eT := fun h => hneP (Finset.mem_insert.mpr (Or.inl h))
                  have h2 : e ≠ ei := fun h => hneP (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
                  have ho := hOther e heA h1 h2
                  dsimp only [val2]
                  simp [h1, ho.1, ho.2.1, ho.2.2]
              have hP : ∀ p ∈ Prem, evalSubTN inc S1 p.1 p.2 = evalSubTN inc S2 p.1 p.2 := by
                intro p hp; funext x
                rw [evalSubTN_dim1, evalSubTN_dim1]
                dsimp only [S1, S2]
                rw [Finset.prod_const_one]
                have hpIn : p.1 ∈ ({A₁, A₂, A₃} : Finset (Finset E)) := by
                  rw [← hS_eq_J]; exact Finset.mem_image_of_mem _ hp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hpIn
                rcases hpIn with hA | hA | hA <;> rw [hA]
                · exact (hProdPair A₁ e1 heT1 he1_mem.1 (Or.inl rfl) (fun e heA _ hne1 =>
                    ⟨hne1, fun h => he2_mem.1 (h ▸ heA), fun h => he3_mem.1 (h ▸ heA)⟩)).symm
                · exact (hProdPair A₂ e2 heT2 he2_mem.2.1 (Or.inr (Or.inl rfl)) (fun e heA _ hne2 =>
                    ⟨fun h => he1_mem.2.1 (h ▸ heA), hne2, fun h => he3_mem.2.1 (h ▸ heA)⟩)).symm
                · exact (hProdPair A₃ e3 heT3 he3_mem.2.2 (Or.inr (Or.inr rfl)) (fun e heA _ hne3 =>
                    ⟨fun h => he1_mem.2.2 (h ▸ heA), fun h => he2_mem.2.2 (h ▸ heA), hne3⟩)).symm
              have hFull := congrFun (hDim1 S1 S2 hP) (fun l => nomatch l.2)
              unfold evalFullTN at hFull
              rw [evalSubTN_dim1, evalSubTN_dim1] at hFull
              dsimp only [S1, S2] at hFull
              rw [Finset.prod_const_one] at hFull
              have hProd4 : (∏ e : E, val2 e) = 4 := by
                have hSub4 : ({eT, e1, e2, e3} : Finset E) ⊆ Finset.univ := Finset.subset_univ _
                rw [← Finset.prod_subset hSub4]
                · rw [Finset.prod_insert (by simp [hne_T1, hne_T2, hne_T3]),
                      Finset.prod_insert (by simp [hne_12, hne_13]),
                      Finset.prod_pair hne_23]
                  dsimp only [val2]
                  simp only [↓reduceIte, hne_T1.symm, hne_T2.symm, hne_T3.symm, true_or, or_true]
                  norm_num
                · intro e _ hne4
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne4
                  dsimp only [val2]
                  simp [hne4.1, hne4.2.1, hne4.2.2.1, hne4.2.2.2]
              rw [hProd4] at hFull
              norm_num at hFull

end UniversalLe3Premises

/-! ==========================================================================
## Part 2 — Sharp Coupled-Lobe Double-Triangle `d = 1 → 2` Phase Transition
========================================================================== -/

section DoubleTriangleSharpCutoff

/-- Double-triangle hypergraph on 5 vertices (`0=h, 1=x, 2=y, 3=u, 4=v`) and 6 edges
(`0=hx, 1=hy, 2=xy, 3=hu, 4=hv, 5=uv`). -/
def dtInc : Fin 5 → Finset (Fin 6)
  | 0 => {0, 1, 3, 4} -- h: hx, hy, hu, hv
  | 1 => {0, 2}       -- x: hx, xy
  | 2 => {1, 2}       -- y: hy, xy
  | 3 => {3, 5}       -- u: hu, uv
  | 4 => {4, 5}       -- v: hv, uv

/-- Exact-boundary premise `(A, boundaryLegs dtInc A)` on the double triangle. -/
def dtPrem (A : Finset (Fin 5)) : Finset (Fin 5) × Finset (Fin 6) :=
  (A, boundaryLegs dtInc A)

/-- The 3 symmetry representatives of the 16 non-trivial 4-premise connected families on the double triangle:
* `(3, 6, 7, 29)`: `{h,x}, {x,y}, {h,x,y}, {h,y,u,v}` (unobserved hub, cross-lobe coupling, zero feedback cuts!)
* `(6, 7, 11, 21)`: `{x,y}, {h,x,y}, {h,x,u}, {h,y,v}`
* `(6, 11, 15, 29)`: `{x,y}, {h,x,u}, {h,x,y,u}, {h,y,u,v}` -/
def dtPrem_3_6_7_29 : Finset (Finset (Fin 5) × Finset (Fin 6)) :=
  {dtPrem {0, 1}, dtPrem {1, 2}, dtPrem {0, 1, 2}, dtPrem {0, 2, 3, 4}}

def dtPrem_6_7_11_21 : Finset (Finset (Fin 5) × Finset (Fin 6)) :=
  {dtPrem {1, 2}, dtPrem {0, 1, 2}, dtPrem {0, 1, 3}, dtPrem {0, 2, 4}}

def dtPrem_6_11_15_29 : Finset (Finset (Fin 5) × Finset (Fin 6)) :=
  {dtPrem {1, 2}, dtPrem {0, 1, 3}, dtPrem {0, 1, 2, 3}, dtPrem {0, 2, 3, 4}}

/-- **HEADLINE THEOREM 2A (`dt_3_6_7_29_properties`):**
The 4-premise double-triangle family `dtPrem_3_6_7_29` (`{h,x}, {x,y}, {h,x,y}, {h,y,u,v}`)
simultaneously has:
1. NO singleton hub observation (`{0} ∉ Prem.fst`),
2. a cross-lobe coupled premise (`{0,2,3,4}` intersects BOTH `{1,2}` and `{3,4}`), and
3. ZERO eligible feedback cuts (every single edge `l : Fin 6` is summed inside some premise)! -/
theorem dt_3_6_7_29_properties :
    (∀ p ∈ dtPrem_3_6_7_29, p.1 ≠ {0}) ∧
    (∃ p ∈ dtPrem_3_6_7_29, (∃ a ∈ p.1, a = 1 ∨ a = 2) ∧ (∃ b ∈ p.1, b = 3 ∨ b = 4)) ∧
    (∀ l : Fin 6, ∃ p ∈ dtPrem_3_6_7_29, l ∈ p.1.biUnion dtInc ∧ l ∉ p.2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simp only [dtPrem_3_6_7_29, dtPrem, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  · refine ⟨dtPrem {0, 2, 3, 4}, by simp [dtPrem_3_6_7_29], ⟨2, by decide, Or.inr rfl⟩, ⟨3, by decide, Or.inl rfl⟩⟩
  · intro l
    fin_cases l
    · exact ⟨dtPrem {0, 1}, by simp [dtPrem_3_6_7_29], by decide, by decide⟩
    · exact ⟨dtPrem {0, 1, 2}, by simp [dtPrem_3_6_7_29], by decide, by decide⟩
    · exact ⟨dtPrem {1, 2}, by simp [dtPrem_3_6_7_29], by decide, by decide⟩
    · exact ⟨dtPrem {0, 2, 3, 4}, by simp [dtPrem_3_6_7_29], by decide, by decide⟩
    · exact ⟨dtPrem {0, 2, 3, 4}, by simp [dtPrem_3_6_7_29], by decide, by decide⟩
    · exact ⟨dtPrem {0, 2, 3, 4}, by simp [dtPrem_3_6_7_29], by decide, by decide⟩

/-- **HEADLINE THEOREM 2B (`dt_3_6_7_29_entails_dim1`):**
On `dtPrem_3_6_7_29`, dimension-1 (`PUnit`) entailment HOLDS unconditionally via the exact
integral incidence relation `χ_{31} = χ_3 + χ_6 - χ_7 + χ_{29}` and full vertex coverage! -/
theorem dt_3_6_7_29_entails_dim1 :
    HyperTNEntailsDim1 dtInc dtPrem_3_6_7_29 := by
  intro T₁ T₂ hP
  funext x₀
  unfold evalFullTN
  rw [evalSubTN_dim1, evalSubTN_dim1]
  let a (i : Fin 5) : ℝ := T₁ i (fun _ => PUnit.unit)
  let b (i : Fin 5) : ℝ := T₂ i (fun _ => PUnit.unit)
  have hEqOf : ∀ A : Finset (Fin 5), dtPrem A ∈ dtPrem_3_6_7_29 →
      (∏ e ∈ A, a e) = (∏ e ∈ A, b e) := by
    intro A hA
    have h := congrFun (hP (dtPrem A) hA) (fun _ => PUnit.unit)
    rwa [evalSubTN_dim1, evalSubTN_dim1] at h
  have h3 : a 0 * a 1 = b 0 * b 1 := by
    have h := hEqOf {0, 1} (by simp [dtPrem_3_6_7_29])
    simpa [Finset.prod_pair (by decide : (0 : Fin 5) ≠ 1)] using h
  have h6 : a 1 * a 2 = b 1 * b 2 := by
    have h := hEqOf {1, 2} (by simp [dtPrem_3_6_7_29])
    simpa [Finset.prod_pair (by decide : (1 : Fin 5) ≠ 2)] using h
  have h7 : a 0 * a 1 * a 2 = b 0 * b 1 * b 2 := by
    have h := hEqOf {0, 1, 2} (by simp [dtPrem_3_6_7_29])
    rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide : (1 : Fin 5) ≠ 2),
        Finset.prod_insert (by decide), Finset.prod_pair (by decide : (1 : Fin 5) ≠ 2)] at h
    linarith
  have h29 : a 0 * a 2 * a 3 * a 4 = b 0 * b 2 * b 3 * b 4 := by
    have h := hEqOf {0, 2, 3, 4} (by simp [dtPrem_3_6_7_29])
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_pair (by decide : (3 : Fin 5) ≠ 4),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_pair (by decide : (3 : Fin 5) ≠ 4)] at h
    linarith
  change (∏ i : Fin 5, a i) = ∏ i : Fin 5, b i
  rw [Fin.prod_univ_five, Fin.prod_univ_five]
  -- If `a 0 * a 1 * a 2 = 0`, then `b 0 * b 1 * b 2 = 0` too, so BOTH full products are 0!
  -- Otherwise `a 0 * a 1 * a 2 ≠ 0` and `(a0*a1*a2) * (a0*a1*a2*a3*a4) = (a0*a1)*(a1*a2)*(a0*a2*a3*a4)`!
  by_cases h0 : a 0 * a 1 * a 2 = 0
  · have hb0 : b 0 * b 1 * b 2 = 0 := by linarith
    have hL : a 0 * a 1 * a 2 * a 3 * a 4 = 0 := by rw [h0, zero_mul, zero_mul]
    have hR : b 0 * b 1 * b 2 * b 3 * b 4 = 0 := by rw [hb0, zero_mul, zero_mul]
    rw [hL, hR]
  · have hKey : (a 0 * a 1 * a 2) * (a 0 * a 1 * a 2 * a 3 * a 4) =
        (a 0 * a 1 * a 2) * (b 0 * b 1 * b 2 * b 3 * b 4) := by
      calc (a 0 * a 1 * a 2) * (a 0 * a 1 * a 2 * a 3 * a 4)
          = (a 0 * a 1) * (a 1 * a 2) * (a 0 * a 2 * a 3 * a 4) := by ring
        _ = (b 0 * b 1) * (b 1 * b 2) * (b 0 * b 2 * b 3 * b 4) := by rw [h3, h6, h29]
        _ = (b 0 * b 1 * b 2) * (b 0 * b 1 * b 2 * b 3 * b 4) := by ring
        _ = (a 0 * a 1 * a 2) * (b 0 * b 1 * b 2 * b 3 * b 4) := by rw [h7]
    exact mul_left_cancel₀ h0 hKey

/-- Leg domains for the dimension-2 double-triangle witness: `Fin 2` on lobe `hxy` (`0,1,2`),
`PUnit` on lobe `huv` (`3,4,5`). -/
def dtDom2 : Fin 6 → Type
  | 0 => Fin 2 | 1 => Fin 2 | 2 => Fin 2
  | 3 => PUnit | 4 => PUnit | 5 => PUnit

instance (l : Fin 6) : Fintype (dtDom2 l) :=
  match l with
  | 0 => inferInstanceAs (Fintype (Fin 2))
  | 1 => inferInstanceAs (Fintype (Fin 2))
  | 2 => inferInstanceAs (Fintype (Fin 2))
  | 3 => inferInstanceAs (Fintype PUnit)
  | 4 => inferInstanceAs (Fintype PUnit)
  | 5 => inferInstanceAs (Fintype PUnit)

instance (l : Fin 6) : DecidableEq (dtDom2 l) :=
  match l with
  | 0 => inferInstanceAs (DecidableEq (Fin 2))
  | 1 => inferInstanceAs (DecidableEq (Fin 2))
  | 2 => inferInstanceAs (DecidableEq (Fin 2))
  | 3 => inferInstanceAs (DecidableEq PUnit)
  | 4 => inferInstanceAs (DecidableEq PUnit)
  | 5 => inferInstanceAs (DecidableEq PUnit)

/-- Model 0 diagonal tensors: `h = (3, -1)`, `x = (1, 1)`, `y = (1, 1)`, `u = 1`, `v = 1`. -/
def dtT0 : ∀ e : Fin 5, HNTensor dtDom2 (dtInc e)
  | 0 => fun y =>
      let l0 : Fin 2 := y ⟨0, by decide⟩
      let l1 : Fin 2 := y ⟨1, by decide⟩
      if l0 = l1 then (if l0 = 0 then 3 else -1) else 0
  | 1 => fun y =>
      let l0 : Fin 2 := y ⟨0, by decide⟩
      let l2 : Fin 2 := y ⟨2, by decide⟩
      if l0 = l2 then 1 else 0
  | 2 => fun y =>
      let l1 : Fin 2 := y ⟨1, by decide⟩
      let l2 : Fin 2 := y ⟨2, by decide⟩
      if l1 = l2 then 1 else 0
  | 3 => fun _ => 1
  | 4 => fun _ => 1

/-- Model 1 diagonal tensors: `h = (3/2, 1/2)`, `x = (2, -2)`, `y = (1/2, -1/2)`, `u = 1`, `v = 4`. -/
noncomputable def dtT1 : ∀ e : Fin 5, HNTensor dtDom2 (dtInc e)
  | 0 => fun y =>
      let l0 : Fin 2 := y ⟨0, by decide⟩
      let l1 : Fin 2 := y ⟨1, by decide⟩
      if l0 = l1 then (if l0 = 0 then (3 / 2 : ℝ) else (1 / 2 : ℝ)) else 0
  | 1 => fun y =>
      let l0 : Fin 2 := y ⟨0, by decide⟩
      let l2 : Fin 2 := y ⟨2, by decide⟩
      if l0 = l2 then (if l0 = 0 then (2 : ℝ) else (-2 : ℝ)) else 0
  | 2 => fun y =>
      let l1 : Fin 2 := y ⟨1, by decide⟩
      let l2 : Fin 2 := y ⟨2, by decide⟩
      if l1 = l2 then (if l1 = 0 then (1 / 2 : ℝ) else (-1 / 2 : ℝ)) else 0
  | 3 => fun _ => 1
  | 4 => fun _ => 4

/-- Helper: evaluate a leg assignment `w` on any `dtDom2` subset via an explicit `Fin 2` tuple. -/
private lemma dt_full_eq :
    evalFullTN dtInc dtT0 ∅ (fun l => nomatch l.2) = 2 ∧
    evalFullTN dtInc dtT1 ∅ (fun l => nomatch l.2) = 8 := by
  let eW : (Fin 2 × Fin 2 × Fin 2) ≃ LegAssign dtDom2 ((Finset.univ : Finset (Fin 5)).biUnion dtInc \ ∅) :=
    { toFun := fun ⟨a, b, c⟩ l => match l with
        | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c
        | ⟨3, _⟩ => PUnit.unit | ⟨4, _⟩ => PUnit.unit | ⟨5, _⟩ => PUnit.unit
      invFun := fun w => (w ⟨0, by decide⟩, w ⟨1, by decide⟩, w ⟨2, by decide⟩)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> rfl }
  have hEval : ∀ (T : ∀ e : Fin 5, HNTensor dtDom2 (dtInc e)),
      evalFullTN dtInc T ∅ (fun l => nomatch l.2) =
        ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
          ∏ e : Fin 5, T e (fun l => eW (a, b, c) ⟨l.1, by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, l.2⟩, Finset.notMem_empty _⟩⟩) := by
    intro T
    unfold evalFullTN evalSubTN
    rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    rw [← Equiv.prod_comp (Equiv.subtypeUnivEquiv (fun _ : Fin 5 => Finset.mem_univ _)).symm]
    apply Finset.prod_congr rfl; intro e _
    dsimp only [Equiv.subtypeUnivEquiv, Equiv.coe_fn_symm_mk]
    apply congrArg (T e); funext l
    have hne : l.1 ∉ (∅ : Finset (Fin 6)) := Finset.notMem_empty _
    simp only [hne, ↓reduceDIte]
  constructor
  · rw [hEval dtT0]
    simp only [Fin.sum_univ_two, Fin.prod_univ_five, dtT0, eW, Equiv.coe_fn_mk]
    norm_num
  · rw [hEval dtT1]
    simp only [Fin.sum_univ_two, Fin.prod_univ_five, dtT1, eW, Equiv.coe_fn_mk]
    norm_num

/-- Helpers for expanding products over small `Finset` subtypes cleanly. -/
private lemma prod_sub2 {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) (f : ↥({a, b} : Finset α) → ℝ) :
    (∏ e : ↥({a, b} : Finset α), f e) = f ⟨a, by simp⟩ * f ⟨b, by simp⟩ := by
  let e : Bool ≃ ↥({a, b} : Finset α) :=
    { toFun := fun x => if x then ⟨a, by simp⟩ else ⟨b, by simp⟩
      invFun := fun x => decide (x.1 = a)
      left_inv := fun x => by cases x <;> simp [hab.symm]
      right_inv := fun ⟨x, hx⟩ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [hab.symm] }
  rw [← Equiv.prod_comp e, Fintype.prod_bool]; rfl

private lemma prod_sub3 {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : ↥({a, b, c} : Finset α) → ℝ) :
    (∏ e : ↥({a, b, c} : Finset α), f e) = f ⟨a, by simp⟩ * (f ⟨b, by simp⟩ * f ⟨c, by simp⟩) := by
  let e : Fin 3 ≃ ↥({a, b, c} : Finset α) :=
    { toFun := fun i => match i with | 0 => ⟨a, by simp⟩ | 1 => ⟨b, by simp⟩ | 2 => ⟨c, by simp⟩
      invFun := fun x => if x.1 = a then 0 else if x.1 = b then 1 else 2
      left_inv := fun i => by fin_cases i <;> simp [hab.symm, hac.symm, hbc.symm]
      right_inv := fun ⟨x, hx⟩ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp [hab.symm, hac.symm, hbc.symm] }
  rw [← Equiv.prod_comp e, Fin.prod_univ_three]; dsimp [e]; ring

private lemma prod_sub4 {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (f : ↥({a, b, c, d} : Finset α) → ℝ) :
    (∏ e : ↥({a, b, c, d} : Finset α), f e) =
      f ⟨a, by simp⟩ * (f ⟨b, by simp⟩ * (f ⟨c, by simp⟩ * f ⟨d, by simp⟩)) := by
  let e : Fin 4 ≃ ↥({a, b, c, d} : Finset α) :=
    { toFun := fun i => match i with | 0 => ⟨a, by simp⟩ | 1 => ⟨b, by simp⟩ | 2 => ⟨c, by simp⟩ | 3 => ⟨d, by simp⟩
      invFun := fun x => if x.1 = a then 0 else if x.1 = b then 1 else if x.1 = c then 2 else 3
      left_inv := fun i => by fin_cases i <;> simp [hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
      right_inv := fun ⟨x, hx⟩ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> simp [hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm] }
  rw [← Equiv.prod_comp e, Fin.prod_univ_four]; dsimp [e]; ring

/-- Helper: `(dtT0, dtT1)` agrees on EVERY one of the 7 masks `{3, 6, 7, 11, 15, 21, 29}`! -/
private lemma dt_seven_masks_agree :
    evalSubTN dtInc dtT0 {0, 1} (boundaryLegs dtInc {0, 1}) = evalSubTN dtInc dtT1 {0, 1} (boundaryLegs dtInc {0, 1}) ∧
    evalSubTN dtInc dtT0 {1, 2} (boundaryLegs dtInc {1, 2}) = evalSubTN dtInc dtT1 {1, 2} (boundaryLegs dtInc {1, 2}) ∧
    evalSubTN dtInc dtT0 {0, 1, 2} (boundaryLegs dtInc {0, 1, 2}) = evalSubTN dtInc dtT1 {0, 1, 2} (boundaryLegs dtInc {0, 1, 2}) ∧
    evalSubTN dtInc dtT0 {0, 1, 3} (boundaryLegs dtInc {0, 1, 3}) = evalSubTN dtInc dtT1 {0, 1, 3} (boundaryLegs dtInc {0, 1, 3}) ∧
    evalSubTN dtInc dtT0 {0, 1, 2, 3} (boundaryLegs dtInc {0, 1, 2, 3}) = evalSubTN dtInc dtT1 {0, 1, 2, 3} (boundaryLegs dtInc {0, 1, 2, 3}) ∧
    evalSubTN dtInc dtT0 {0, 2, 4} (boundaryLegs dtInc {0, 2, 4}) = evalSubTN dtInc dtT1 {0, 2, 4} (boundaryLegs dtInc {0, 2, 4}) ∧
    evalSubTN dtInc dtT0 {0, 2, 3, 4} (boundaryLegs dtInc {0, 2, 3, 4}) = evalSubTN dtInc dtT1 {0, 2, 3, 4} (boundaryLegs dtInc {0, 2, 3, 4}) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Mask 3: `{0, 1}`, summed leg = `{0}`
    funext x; unfold evalSubTN
    let eW : Fin 2 ≃ LegAssign dtDom2 (({0, 1} : Finset (Fin 5)).biUnion dtInc \ boundaryLegs dtInc {0, 1}) :=
      { toFun := fun a l => match l with
          | ⟨0, _⟩ => a
          | ⟨1, h⟩ | ⟨2, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ => absurd h (by decide)
        invFun := fun w => w ⟨0, by decide⟩
        left_inv := fun _ => rfl
        right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
    rw [← Equiv.sum_comp eW, ← Equiv.sum_comp eW]
    have hE : ∀ (T : ∀ e : Fin 5, HNTensor dtDom2 (dtInc e)),
        (∑ a : Fin 2, ∏ e : ↥({0, 1} : Finset (Fin 5)),
          T e.1 (fun l => if h : l.1 ∈ boundaryLegs dtInc {0, 1} then x ⟨l.1, h⟩
            else eW a ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, h⟩⟩)) =
        ∑ a : Fin 2,
          T 0 (fun l => match l with | ⟨0, _⟩ => a | ⟨1, _⟩ => x ⟨1, by decide⟩ | ⟨3, _⟩ => PUnit.unit | ⟨4, _⟩ => PUnit.unit | ⟨2, h⟩ | ⟨5, h⟩ => absurd h (by decide)) *
          T 1 (fun l => match l with | ⟨0, _⟩ => a | ⟨2, _⟩ => x ⟨2, by decide⟩ | ⟨1, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ => absurd h (by decide)) := by
      intro T; apply Finset.sum_congr rfl; intro a _
      rw [prod_sub2 (by decide : (0 : Fin 5) ≠ 1)]
      congr 1
      · apply congrArg (T 0); funext ⟨l, hl⟩; fin_cases l
        · dsimp only; rw [dite_eq_right_of_eq_false (eq_false (by decide))]; rfl
        · dsimp only; rw [dite_eq_left_of_eq_true (eq_true (by decide))]; rfl
        · exact absurd hl (by decide)
        · rfl
        · rfl
        · exact absurd hl (by decide)
      · apply congrArg (T 1); funext ⟨l, hl⟩; fin_cases l
        · dsimp only; rw [dite_eq_right_of_eq_false (eq_false (by decide))]; rfl
        · exact absurd hl (by decide)
        · dsimp only; rw [dite_eq_left_of_eq_true (eq_true (by decide))]; rfl
        · exact absurd hl (by decide)
        · exact absurd hl (by decide)
        · exact absurd hl (by decide)
    rw [hE dtT0, hE dtT1]
    have hFin : ∀ v1 v2 : Fin 2,
        (∑ a : Fin 2,
          dtT0 0 (fun l => match l with | ⟨0, _⟩ => a | ⟨1, _⟩ => v1 | ⟨3, _⟩ => PUnit.unit | ⟨4, _⟩ => PUnit.unit | ⟨2, h⟩ | ⟨5, h⟩ => absurd h (by decide)) *
          dtT0 1 (fun l => match l with | ⟨0, _⟩ => a | ⟨2, _⟩ => v2 | ⟨1, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ => absurd h (by decide))) =
        ∑ a : Fin 2,
          dtT1 0 (fun l => match l with | ⟨0, _⟩ => a | ⟨1, _⟩ => v1 | ⟨3, _⟩ => PUnit.unit | ⟨4, _⟩ => PUnit.unit | ⟨2, h⟩ | ⟨5, h⟩ => absurd h (by decide)) *
          dtT1 1 (fun l => match l with | ⟨0, _⟩ => a | ⟨2, _⟩ => v2 | ⟨1, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ => absurd h (by decide)) := by
      intro v1 v2; fin_cases v1 <;> fin_cases v2 <;> simp only [Fin.sum_univ_two, dtT0, dtT1] <;> norm_num
    exact hFin (x ⟨1, by decide⟩) (x ⟨2, by decide⟩)
  · -- Mask 6: `{1, 2}`, summed leg = `{2}`
    funext x; unfold evalSubTN
    let eW : Fin 2 ≃ LegAssign dtDom2 (({1, 2} : Finset (Fin 5)).biUnion dtInc \ boundaryLegs dtInc {1, 2}) :=
      { toFun := fun a l => match l with
          | ⟨2, _⟩ => a
          | ⟨0, h⟩ | ⟨1, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ => absurd h (by decide)
        invFun := fun w => w ⟨2, by decide⟩
        left_inv := fun _ => rfl
        right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
    rw [← Equiv.sum_comp eW, ← Equiv.sum_comp eW]
    have hE : ∀ (T : ∀ e : Fin 5, HNTensor dtDom2 (dtInc e)),
        (∑ a : Fin 2, ∏ e : ↥({1, 2} : Finset (Fin 5)),
          T e.1 (fun l => if h : l.1 ∈ boundaryLegs dtInc {1, 2} then x ⟨l.1, h⟩
            else eW a ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, h⟩⟩)) =
        ∑ a : Fin 2,
          T 1 (fun l => match l with | ⟨0, _⟩ => x ⟨0, by decide⟩ | ⟨2, _⟩ => a | ⟨1, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ => absurd h (by decide)) *
          T 2 (fun l => match l with | ⟨1, _⟩ => x ⟨1, by decide⟩ | ⟨2, _⟩ => a | ⟨0, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ => absurd h (by decide)) := by
      intro T; apply Finset.sum_congr rfl; intro a _
      rw [prod_sub2 (by decide : (1 : Fin 5) ≠ 2)]
      congr 1
      · apply congrArg (T 1); funext ⟨l, hl⟩; fin_cases l
        · dsimp only; rw [dite_eq_left_of_eq_true (eq_true (by decide))]; rfl
        · exact absurd hl (by decide)
        · dsimp only; rw [dite_eq_right_of_eq_false (eq_false (by decide))]; rfl
        · exact absurd hl (by decide)
        · exact absurd hl (by decide)
        · exact absurd hl (by decide)
      · apply congrArg (T 2); funext ⟨l, hl⟩; fin_cases l
        · exact absurd hl (by decide)
        · dsimp only; rw [dite_eq_left_of_eq_true (eq_true (by decide))]; rfl
        · dsimp only; rw [dite_eq_right_of_eq_false (eq_false (by decide))]; rfl
        · exact absurd hl (by decide)
        · exact absurd hl (by decide)
        · exact absurd hl (by decide)
    rw [hE dtT0, hE dtT1]
    have hFin : ∀ v0 v1 : Fin 2,
        (∑ a : Fin 2,
          dtT0 1 (fun l => match l with | ⟨0, _⟩ => v0 | ⟨2, _⟩ => a | ⟨1, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ => absurd h (by decide)) *
          dtT0 2 (fun l => match l with | ⟨1, _⟩ => v1 | ⟨2, _⟩ => a | ⟨0, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ => absurd h (by decide))) =
        ∑ a : Fin 2,
          dtT1 1 (fun l => match l with | ⟨0, _⟩ => v0 | ⟨2, _⟩ => a | ⟨1, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ => absurd h (by decide)) *
          dtT1 2 (fun l => match l with | ⟨1, _⟩ => v1 | ⟨2, _⟩ => a | ⟨0, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ => absurd h (by decide)) := by
      intro v0 v1; fin_cases v0 <;> fin_cases v1 <;> simp only [Fin.sum_univ_two, dtT0, dtT1] <;> norm_num
    exact hFin (x ⟨0, by decide⟩) (x ⟨1, by decide⟩)
  · -- Mask 7: `{0, 1, 2}`, summed legs = `{0, 1, 2}`
    funext x; unfold evalSubTN
    let eW : (Fin 2 × Fin 2 × Fin 2) ≃ LegAssign dtDom2 (({0, 1, 2} : Finset (Fin 5)).biUnion dtInc \ boundaryLegs dtInc {0, 1, 2}) :=
      { toFun := fun ⟨a, b, c⟩ l => match l with
          | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c
          | ⟨3, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ => absurd h (by decide)
        invFun := fun w => (w ⟨0, by decide⟩, w ⟨1, by decide⟩, w ⟨2, by decide⟩)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun w => by
          funext ⟨l, hl⟩; fin_cases l
          · rfl
          · rfl
          · rfl
          · exact absurd hl (by decide)
          · exact absurd hl (by decide)
          · exact absurd hl (by decide) }
    rw [← Equiv.sum_comp eW, ← Equiv.sum_comp eW, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hE : ∀ (T : ∀ e : Fin 5, HNTensor dtDom2 (dtInc e)),
        (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∏ e : ↥({0, 1, 2} : Finset (Fin 5)),
          T e.1 (fun l => if h : l.1 ∈ boundaryLegs dtInc {0, 1, 2} then x ⟨l.1, h⟩
            else eW (a, b, c) ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, h⟩⟩)) =
        ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
          T 0 (fun l => match l with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨3, _⟩ => PUnit.unit | ⟨4, _⟩ => PUnit.unit | ⟨2, h⟩ | ⟨5, h⟩ => absurd h (by decide)) *
          (T 1 (fun l => match l with | ⟨0, _⟩ => a | ⟨2, _⟩ => c | ⟨1, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ => absurd h (by decide)) *
           T 2 (fun l => match l with | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨0, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ => absurd h (by decide))) := by
      intro T
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro c _
      rw [prod_sub3 (by decide : (0 : Fin 5) ≠ 1) (by decide : (0 : Fin 5) ≠ 2) (by decide : (1 : Fin 5) ≠ 2)]
      congr 1
      · apply congrArg (T 0); funext ⟨l, hl⟩; fin_cases l
        · dsimp only; rw [dite_eq_right_of_eq_false (eq_false (by decide))]; rfl
        · dsimp only; rw [dite_eq_right_of_eq_false (eq_false (by decide))]; rfl
        · exact absurd hl (by decide)
        · rfl
        · rfl
        · exact absurd hl (by decide)
      · congr 1
        · apply congrArg (T 1); funext ⟨l, hl⟩; fin_cases l
          · dsimp only; rw [dite_eq_right_of_eq_false (eq_false (by decide))]; rfl
          · exact absurd hl (by decide)
          · dsimp only; rw [dite_eq_right_of_eq_false (eq_false (by decide))]; rfl
          · exact absurd hl (by decide)
          · exact absurd hl (by decide)
          · exact absurd hl (by decide)
        · apply congrArg (T 2); funext ⟨l, hl⟩; fin_cases l
          · exact absurd hl (by decide)
          · dsimp only; rw [dite_eq_right_of_eq_false (eq_false (by decide))]; rfl
          · dsimp only; rw [dite_eq_right_of_eq_false (eq_false (by decide))]; rfl
          · exact absurd hl (by decide)
          · exact absurd hl (by decide)
          · exact absurd hl (by decide)
    rw [hE dtT0, hE dtT1]
    simp only [Fin.sum_univ_two, dtT0, dtT1]; norm_num
  · -- Mask 11: `{0, 1, 3}`, summed legs = `{0, 3}` (`3` is `PUnit`)
    funext x; unfold evalSubTN
    let eW : Fin 2 ≃ LegAssign dtDom2 (({0, 1, 3} : Finset (Fin 5)).biUnion dtInc \ boundaryLegs dtInc {0, 1, 3}) :=
      { toFun := fun a l => match l with
          | ⟨0, _⟩ => a | ⟨3, _⟩ => PUnit.unit
          | ⟨1, h⟩ | ⟨2, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ => absurd h (by decide)
        invFun := fun w => w ⟨0, by decide⟩
        left_inv := fun _ => rfl
        right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
    rw [← Equiv.sum_comp eW, ← Equiv.sum_comp eW]
    have hE : ∀ (T : ∀ e : Fin 5, HNTensor dtDom2 (dtInc e)),
        (∑ a : Fin 2, ∏ e : ↥({0, 1, 3} : Finset (Fin 5)),
          T e.1 (fun l => if h : l.1 ∈ boundaryLegs dtInc {0, 1, 3} then x ⟨l.1, h⟩
            else eW a ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, h⟩⟩)) =
        ∑ a : Fin 2,
          T 0 (fun l => match l with | ⟨0, _⟩ => a | ⟨1, _⟩ => x ⟨1, by decide⟩ | ⟨3, _⟩ => PUnit.unit | ⟨4, _⟩ => PUnit.unit | ⟨2, h⟩ | ⟨5, h⟩ => absurd h (by decide)) *
          (T 1 (fun l => match l with | ⟨0, _⟩ => a | ⟨2, _⟩ => x ⟨2, by decide⟩ | ⟨1, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ => absurd h (by decide)) *
           T 3 (fun l => match l with | ⟨3, _⟩ => PUnit.unit | ⟨5, _⟩ => PUnit.unit | ⟨0, h⟩ | ⟨1, h⟩ | ⟨2, h⟩ | ⟨4, h⟩ => absurd h (by decide))) := by
      intro T; apply Finset.sum_congr rfl; intro a _
      rw [prod_sub3 (by decide : (0 : Fin 5) ≠ 1) (by decide : (0 : Fin 5) ≠ 3) (by decide : (1 : Fin 5) ≠ 3)]
      congr 1
      · apply congrArg (T 0); funext ⟨l, hl⟩; fin_cases l
        · dsimp only; rw [dite_eq_right_of_eq_false (eq_false (by decide))]; rfl
        · dsimp only; rw [dite_eq_left_of_eq_true (eq_true (by decide))]; rfl
        · exact absurd hl (by decide)
        · rfl
        · rfl
        · exact absurd hl (by decide)
      · congr 1
        · apply congrArg (T 1); funext ⟨l, hl⟩; fin_cases l
          · dsimp only; rw [dite_eq_right_of_eq_false (eq_false (by decide))]; rfl
          · exact absurd hl (by decide)
          · dsimp only; rw [dite_eq_left_of_eq_true (eq_true (by decide))]; rfl
          · exact absurd hl (by decide)
          · exact absurd hl (by decide)
          · exact absurd hl (by decide)
        · apply congrArg (T 3); funext ⟨l, hl⟩; fin_cases l <;> first | exact absurd hl (by decide) | rfl
    rw [hE dtT0, hE dtT1]
    have hFin : ∀ v1 v2 : Fin 2,
        (∑ a : Fin 2,
          dtT0 0 (fun l => match l with | ⟨0, _⟩ => a | ⟨1, _⟩ => v1 | ⟨3, _⟩ => PUnit.unit | ⟨4, _⟩ => PUnit.unit | ⟨2, h⟩ | ⟨5, h⟩ => absurd h (by decide)) *
          (dtT0 1 (fun l => match l with | ⟨0, _⟩ => a | ⟨2, _⟩ => v2 | ⟨1, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ => absurd h (by decide)) *
           dtT0 3 (fun l => match l with | ⟨3, _⟩ => PUnit.unit | ⟨5, _⟩ => PUnit.unit | ⟨0, h⟩ | ⟨1, h⟩ | ⟨2, h⟩ | ⟨4, h⟩ => absurd h (by decide)))) =
        ∑ a : Fin 2,
          dtT1 0 (fun l => match l with | ⟨0, _⟩ => a | ⟨1, _⟩ => v1 | ⟨3, _⟩ => PUnit.unit | ⟨4, _⟩ => PUnit.unit | ⟨2, h⟩ | ⟨5, h⟩ => absurd h (by decide)) *
          (dtT1 1 (fun l => match l with | ⟨0, _⟩ => a | ⟨2, _⟩ => v2 | ⟨1, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ => absurd h (by decide)) *
           dtT1 3 (fun l => match l with | ⟨3, _⟩ => PUnit.unit | ⟨5, _⟩ => PUnit.unit | ⟨0, h⟩ | ⟨1, h⟩ | ⟨2, h⟩ | ⟨4, h⟩ => absurd h (by decide))) := by
      intro v1 v2; fin_cases v1 <;> fin_cases v2 <;> simp only [Fin.sum_univ_two, dtT0, dtT1] <;> norm_num
    exact hFin (x ⟨1, by decide⟩) (x ⟨2, by decide⟩)
  · -- Mask 15: `{0, 1, 2, 3}`, summed legs = `{0, 1, 2, 3}`
    funext x; unfold evalSubTN
    let eW : (Fin 2 × Fin 2 × Fin 2) ≃ LegAssign dtDom2 (({0, 1, 2, 3} : Finset (Fin 5)).biUnion dtInc \ boundaryLegs dtInc {0, 1, 2, 3}) :=
      { toFun := fun ⟨a, b, c⟩ l => match l with
          | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => PUnit.unit
          | ⟨4, h⟩ | ⟨5, h⟩ => absurd h (by decide)
        invFun := fun w => (w ⟨0, by decide⟩, w ⟨1, by decide⟩, w ⟨2, by decide⟩)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun w => by
          funext ⟨l, hl⟩; fin_cases l
          · rfl
          · rfl
          · rfl
          · rfl
          · exact absurd hl (by decide)
          · exact absurd hl (by decide) }
    rw [← Equiv.sum_comp eW, ← Equiv.sum_comp eW, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hE : ∀ (T : ∀ e : Fin 5, HNTensor dtDom2 (dtInc e)),
        (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∏ e : ↥({0, 1, 2, 3} : Finset (Fin 5)),
          T e.1 (fun l => if h : l.1 ∈ boundaryLegs dtInc {0, 1, 2, 3} then x ⟨l.1, h⟩
            else eW (a, b, c) ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, h⟩⟩)) =
        ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
          T 0 (fun l => match l with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨3, _⟩ => PUnit.unit | ⟨4, _⟩ => PUnit.unit | ⟨2, h⟩ | ⟨5, h⟩ => absurd h (by decide)) *
          (T 1 (fun l => match l with | ⟨0, _⟩ => a | ⟨2, _⟩ => c | ⟨1, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ => absurd h (by decide)) *
          (T 2 (fun l => match l with | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨0, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ => absurd h (by decide)) *
           T 3 (fun l => match l with | ⟨3, _⟩ => PUnit.unit | ⟨5, _⟩ => PUnit.unit | ⟨0, h⟩ | ⟨1, h⟩ | ⟨2, h⟩ | ⟨4, h⟩ => absurd h (by decide)))) := by
      intro T
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro c _
      rw [prod_sub4 (by decide : (0 : Fin 5) ≠ 1) (by decide : (0 : Fin 5) ≠ 2) (by decide : (0 : Fin 5) ≠ 3)
            (by decide : (1 : Fin 5) ≠ 2) (by decide : (1 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 3)]
      congr 1
      · apply congrArg (T 0); funext ⟨l, hl⟩; fin_cases l
        · dsimp only; rw [dite_eq_right_of_eq_false (eq_false (by decide))]; rfl
        · dsimp only; rw [dite_eq_right_of_eq_false (eq_false (by decide))]; rfl
        · exact absurd hl (by decide)
        · rfl
        · rfl
        · exact absurd hl (by decide)
      · congr 1
        · apply congrArg (T 1); funext ⟨l, hl⟩; fin_cases l
          · dsimp only; rw [dite_eq_right_of_eq_false (eq_false (by decide))]; rfl
          · exact absurd hl (by decide)
          · dsimp only; rw [dite_eq_right_of_eq_false (eq_false (by decide))]; rfl
          · exact absurd hl (by decide)
          · exact absurd hl (by decide)
          · exact absurd hl (by decide)
        · congr 1
          · apply congrArg (T 2); funext ⟨l, hl⟩; fin_cases l
            · exact absurd hl (by decide)
            · dsimp only; rw [dite_eq_right_of_eq_false (eq_false (by decide))]; rfl
            · dsimp only; rw [dite_eq_right_of_eq_false (eq_false (by decide))]; rfl
            · exact absurd hl (by decide)
            · exact absurd hl (by decide)
            · exact absurd hl (by decide)
          · apply congrArg (T 3); funext ⟨l, hl⟩; fin_cases l <;> first | exact absurd hl (by decide) | rfl
    rw [hE dtT0, hE dtT1]
    simp only [Fin.sum_univ_two, dtT0, dtT1]; norm_num
  · -- Mask 21: `{0, 2, 4}`, summed legs = `{1, 4}` (`4` is `PUnit`)
    funext x; unfold evalSubTN
    let eW : Fin 2 ≃ LegAssign dtDom2 (({0, 2, 4} : Finset (Fin 5)).biUnion dtInc \ boundaryLegs dtInc {0, 2, 4}) :=
      { toFun := fun a l => match l with
          | ⟨1, _⟩ => a | ⟨4, _⟩ => PUnit.unit
          | ⟨0, h⟩ | ⟨2, h⟩ | ⟨3, h⟩ | ⟨5, h⟩ => absurd h (by decide)
        invFun := fun w => w ⟨1, by decide⟩
        left_inv := fun _ => rfl
        right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
    rw [← Equiv.sum_comp eW, ← Equiv.sum_comp eW]
    have hE : ∀ (T : ∀ e : Fin 5, HNTensor dtDom2 (dtInc e)),
        (∑ a : Fin 2, ∏ e : ↥({0, 2, 4} : Finset (Fin 5)),
          T e.1 (fun l => if h : l.1 ∈ boundaryLegs dtInc {0, 2, 4} then x ⟨l.1, h⟩
            else eW a ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, h⟩⟩)) =
        ∑ a : Fin 2,
          T 0 (fun l => match l with | ⟨0, _⟩ => x ⟨0, by decide⟩ | ⟨1, _⟩ => a | ⟨3, _⟩ => PUnit.unit | ⟨4, _⟩ => PUnit.unit | ⟨2, h⟩ | ⟨5, h⟩ => absurd h (by decide)) *
          (T 2 (fun l => match l with | ⟨1, _⟩ => a | ⟨2, _⟩ => x ⟨2, by decide⟩ | ⟨0, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ => absurd h (by decide)) *
           T 4 (fun l => match l with | ⟨4, _⟩ => PUnit.unit | ⟨5, _⟩ => PUnit.unit | ⟨0, h⟩ | ⟨1, h⟩ | ⟨2, h⟩ | ⟨3, h⟩ => absurd h (by decide))) := by
      intro T; apply Finset.sum_congr rfl; intro a _
      rw [prod_sub3 (by decide : (0 : Fin 5) ≠ 2) (by decide : (0 : Fin 5) ≠ 4) (by decide : (2 : Fin 5) ≠ 4)]
      congr 1
      · apply congrArg (T 0); funext ⟨l, hl⟩; fin_cases l
        · dsimp only; rw [dite_eq_left_of_eq_true (eq_true (by decide))]; rfl
        · dsimp only; rw [dite_eq_right_of_eq_false (eq_false (by decide))]; rfl
        · exact absurd hl (by decide)
        · rfl
        · rfl
        · exact absurd hl (by decide)
      · congr 1
        · apply congrArg (T 2); funext ⟨l, hl⟩; fin_cases l
          · exact absurd hl (by decide)
          · dsimp only; rw [dite_eq_right_of_eq_false (eq_false (by decide))]; rfl
          · dsimp only; rw [dite_eq_left_of_eq_true (eq_true (by decide))]; rfl
          · exact absurd hl (by decide)
          · exact absurd hl (by decide)
          · exact absurd hl (by decide)
        · apply congrArg (T 4); funext ⟨l, hl⟩; fin_cases l <;> first | exact absurd hl (by decide) | rfl
    rw [hE dtT0, hE dtT1]
    have hFin : ∀ v0 v2 : Fin 2,
        (∑ a : Fin 2,
          dtT0 0 (fun l => match l with | ⟨0, _⟩ => v0 | ⟨1, _⟩ => a | ⟨3, _⟩ => PUnit.unit | ⟨4, _⟩ => PUnit.unit | ⟨2, h⟩ | ⟨5, h⟩ => absurd h (by decide)) *
          (dtT0 2 (fun l => match l with | ⟨1, _⟩ => a | ⟨2, _⟩ => v2 | ⟨0, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ => absurd h (by decide)) *
           dtT0 4 (fun l => match l with | ⟨4, _⟩ => PUnit.unit | ⟨5, _⟩ => PUnit.unit | ⟨0, h⟩ | ⟨1, h⟩ | ⟨2, h⟩ | ⟨3, h⟩ => absurd h (by decide)))) =
        ∑ a : Fin 2,
          dtT1 0 (fun l => match l with | ⟨0, _⟩ => v0 | ⟨1, _⟩ => a | ⟨3, _⟩ => PUnit.unit | ⟨4, _⟩ => PUnit.unit | ⟨2, h⟩ | ⟨5, h⟩ => absurd h (by decide)) *
          (dtT1 2 (fun l => match l with | ⟨1, _⟩ => a | ⟨2, _⟩ => v2 | ⟨0, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ => absurd h (by decide)) *
           dtT1 4 (fun l => match l with | ⟨4, _⟩ => PUnit.unit | ⟨5, _⟩ => PUnit.unit | ⟨0, h⟩ | ⟨1, h⟩ | ⟨2, h⟩ | ⟨3, h⟩ => absurd h (by decide))) := by
      intro v0 v2; fin_cases v0 <;> fin_cases v2 <;> simp only [Fin.sum_univ_two, dtT0, dtT1] <;> norm_num
    exact hFin (x ⟨0, by decide⟩) (x ⟨2, by decide⟩)
  · -- Mask 29: `{0, 2, 3, 4}`, summed legs = `{1, 3, 4, 5}` (`3, 4, 5` are `PUnit`)
    funext x; unfold evalSubTN
    let eW : Fin 2 ≃ LegAssign dtDom2 (({0, 2, 3, 4} : Finset (Fin 5)).biUnion dtInc \ boundaryLegs dtInc {0, 2, 3, 4}) :=
      { toFun := fun a l => match l with
          | ⟨1, _⟩ => a | ⟨3, _⟩ => PUnit.unit | ⟨4, _⟩ => PUnit.unit | ⟨5, _⟩ => PUnit.unit
          | ⟨0, h⟩ | ⟨2, h⟩ => absurd h (by decide)
        invFun := fun w => w ⟨1, by decide⟩
        left_inv := fun _ => rfl
        right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
    rw [← Equiv.sum_comp eW, ← Equiv.sum_comp eW]
    have hE : ∀ (T : ∀ e : Fin 5, HNTensor dtDom2 (dtInc e)),
        (∑ a : Fin 2, ∏ e : ↥({0, 2, 3, 4} : Finset (Fin 5)),
          T e.1 (fun l => if h : l.1 ∈ boundaryLegs dtInc {0, 2, 3, 4} then x ⟨l.1, h⟩
            else eW a ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, h⟩⟩)) =
        ∑ a : Fin 2,
          T 0 (fun l => match l with | ⟨0, _⟩ => x ⟨0, by decide⟩ | ⟨1, _⟩ => a | ⟨3, _⟩ => PUnit.unit | ⟨4, _⟩ => PUnit.unit | ⟨2, h⟩ | ⟨5, h⟩ => absurd h (by decide)) *
          (T 2 (fun l => match l with | ⟨1, _⟩ => a | ⟨2, _⟩ => x ⟨2, by decide⟩ | ⟨0, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ => absurd h (by decide)) *
          (T 3 (fun l => match l with | ⟨3, _⟩ => PUnit.unit | ⟨5, _⟩ => PUnit.unit | ⟨0, h⟩ | ⟨1, h⟩ | ⟨2, h⟩ | ⟨4, h⟩ => absurd h (by decide)) *
           T 4 (fun l => match l with | ⟨4, _⟩ => PUnit.unit | ⟨5, _⟩ => PUnit.unit | ⟨0, h⟩ | ⟨1, h⟩ | ⟨2, h⟩ | ⟨3, h⟩ => absurd h (by decide)))) := by
      intro T; apply Finset.sum_congr rfl; intro a _
      rw [prod_sub4 (by decide : (0 : Fin 5) ≠ 2) (by decide : (0 : Fin 5) ≠ 3) (by decide : (0 : Fin 5) ≠ 4)
            (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4) (by decide : (3 : Fin 5) ≠ 4)]
      congr 1
      · apply congrArg (T 0); funext ⟨l, hl⟩; fin_cases l
        · dsimp only; rw [dite_eq_left_of_eq_true (eq_true (by decide))]; rfl
        · dsimp only; rw [dite_eq_right_of_eq_false (eq_false (by decide))]; rfl
        · exact absurd hl (by decide)
        · rfl
        · rfl
        · exact absurd hl (by decide)
      · congr 1
        · apply congrArg (T 2); funext ⟨l, hl⟩; fin_cases l
          · exact absurd hl (by decide)
          · dsimp only; rw [dite_eq_right_of_eq_false (eq_false (by decide))]; rfl
          · dsimp only; rw [dite_eq_left_of_eq_true (eq_true (by decide))]; rfl
          · exact absurd hl (by decide)
          · exact absurd hl (by decide)
          · exact absurd hl (by decide)
        · congr 1
          · apply congrArg (T 3); funext ⟨l, hl⟩; fin_cases l <;> first | exact absurd hl (by decide) | rfl
          · apply congrArg (T 4); funext ⟨l, hl⟩; fin_cases l <;> first | exact absurd hl (by decide) | rfl
    rw [hE dtT0, hE dtT1]
    have hFin : ∀ v0 v2 : Fin 2,
        (∑ a : Fin 2,
          dtT0 0 (fun l => match l with | ⟨0, _⟩ => v0 | ⟨1, _⟩ => a | ⟨3, _⟩ => PUnit.unit | ⟨4, _⟩ => PUnit.unit | ⟨2, h⟩ | ⟨5, h⟩ => absurd h (by decide)) *
          (dtT0 2 (fun l => match l with | ⟨1, _⟩ => a | ⟨2, _⟩ => v2 | ⟨0, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ => absurd h (by decide)) *
          (dtT0 3 (fun l => match l with | ⟨3, _⟩ => PUnit.unit | ⟨5, _⟩ => PUnit.unit | ⟨0, h⟩ | ⟨1, h⟩ | ⟨2, h⟩ | ⟨4, h⟩ => absurd h (by decide)) *
           dtT0 4 (fun l => match l with | ⟨4, _⟩ => PUnit.unit | ⟨5, _⟩ => PUnit.unit | ⟨0, h⟩ | ⟨1, h⟩ | ⟨2, h⟩ | ⟨3, h⟩ => absurd h (by decide))))) =
        ∑ a : Fin 2,
          dtT1 0 (fun l => match l with | ⟨0, _⟩ => v0 | ⟨1, _⟩ => a | ⟨3, _⟩ => PUnit.unit | ⟨4, _⟩ => PUnit.unit | ⟨2, h⟩ | ⟨5, h⟩ => absurd h (by decide)) *
          (dtT1 2 (fun l => match l with | ⟨1, _⟩ => a | ⟨2, _⟩ => v2 | ⟨0, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ => absurd h (by decide)) *
          (dtT1 3 (fun l => match l with | ⟨3, _⟩ => PUnit.unit | ⟨5, _⟩ => PUnit.unit | ⟨0, h⟩ | ⟨1, h⟩ | ⟨2, h⟩ | ⟨4, h⟩ => absurd h (by decide)) *
           dtT1 4 (fun l => match l with | ⟨4, _⟩ => PUnit.unit | ⟨5, _⟩ => PUnit.unit | ⟨0, h⟩ | ⟨1, h⟩ | ⟨2, h⟩ | ⟨3, h⟩ => absurd h (by decide)))) := by
      intro v0 v2; fin_cases v0 <;> fin_cases v2 <;> simp only [Fin.sum_univ_two, dtT0, dtT1] <;> norm_num
    exact hFin (x ⟨0, by decide⟩) (x ⟨2, by decide⟩)

/-- **HEADLINE THEOREM 2C (`dt_three_reps_not_entails_dim2`):**
The single rational diagonal dimension-2 witness `(dtT0, dtT1)` (full contractions `2 ≠ 8`)
simultaneously refutes `HyperTNEntails` on ALL THREE non-trivial 4-premise symmetry
representatives `(3,6,7,29)`, `(6,7,11,21)`, and `(6,11,15,29)` on the double triangle,
proving sharpness of the universal `≤ 3`-premise scalar cutoff (`le3_premises_hyperTNEntails_iff_dim1`)! -/
theorem dt_three_reps_not_entails_dim2 :
    ¬ HyperTNEntails dtInc dtPrem_3_6_7_29 ∧
    ¬ HyperTNEntails dtInc dtPrem_6_7_11_21 ∧
    ¬ HyperTNEntails dtInc dtPrem_6_11_15_29 := by
  rcases dt_seven_masks_agree with ⟨h3, h6, h7, h11, h15, h21, h29⟩
  rcases dt_full_eq with ⟨hF0, hF1⟩
  have hNe : evalFullTN dtInc dtT0 ∅ ≠ evalFullTN dtInc dtT1 ∅ := fun hEq => by
    have h := congrFun hEq (fun l => nomatch l.2)
    rw [hF0, hF1] at h; norm_num at h
  refine ⟨?_, ?_, ?_⟩
  · intro hEnt
    refine hNe (hEnt dtDom2 dtT0 dtT1 (fun p hp => ?_))
    simp only [dtPrem_3_6_7_29, dtPrem, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  · intro hEnt
    refine hNe (hEnt dtDom2 dtT0 dtT1 (fun p hp => ?_))
    simp only [dtPrem_6_7_11_21, dtPrem, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  · intro hEnt
    refine hNe (hEnt dtDom2 dtT0 dtT1 (fun p hp => ?_))
    simp only [dtPrem_6_11_15_29, dtPrem, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption

end DoubleTriangleSharpCutoff

/-! ==========================================================================
## Part 3 — Selective Partial-Sink Depolarization Endomorphism & Triangle-Edge Witness
========================================================================== -/

section SelectivePartialDepolarization

/-- Selective depolarizing-channel kernel formula depolarizing ONLY vertices in `L : Finset V`
at noise retention `λ ∈ [0, 1]`:
`q_S^{(L, λ)}(obs) = ∑_{B ⊆ S ∩ L} λ^|B| (1 - λ)^|(S ∩ L) \ B| * unifWeight D ((S ∩ L) \ B) * M.q ((S \ L) ∪ B) obs`. -/
noncomputable def partialDepolQ {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) (L : Finset V) (lam : ℝ) (S : Finset V) (obs : ObsAssign D) : ℝ :=
  ∑ B ∈ (S ∩ L).powerset,
    lam ^ B.card * (1 - lam) ^ ((S ∩ L) \ B).card * unifWeight D ((S ∩ L) \ B) * M.q ((S \ L) ∪ B) obs

lemma partialDepolQ_empty {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) (L : Finset V) (lam : ℝ) (obs : ObsAssign D) :
    partialDepolQ M L lam ∅ obs = 1 := by
  unfold partialDepolQ unifWeight
  have hQ0 : M.q ∅ obs = 1 := by
    have hd := M.districtFactor ∅ obs
    have hc : G.ccomps ∅ = ∅ := by ext K; simp [SemiMarkovianGraph.ccomps]
    rw [hc, Finset.prod_empty] at hd; exact hd
  simp [hQ0]

lemma partialDepolQ_zero {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) (L : Finset V) (S : Finset V) (obs : ObsAssign D) :
    partialDepolQ M L 0 S obs = unifWeight D (S ∩ L) * M.q (S \ L) obs := by
  unfold partialDepolQ
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro B _ hne
    have hpos : B.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    simp [zero_pow hpos]
  · intro h; exact absurd (Finset.empty_mem_powerset (S ∩ L)) h

lemma partialDepolQ_one {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) (L : Finset V) (S : Finset V) (obs : ObsAssign D) :
    partialDepolQ M L 1 S obs = M.q S obs := by
  unfold partialDepolQ
  rw [Finset.sum_eq_single (S ∩ L)]
  · have hEq : (S \ L) ∪ (S ∩ L) = S := by
      ext v; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      by_cases h : v ∈ L <;> simp [h]
    simp [unifWeight, hEq]
  · intro B hB hne
    have hSub : B ⊆ S ∩ L := Finset.mem_powerset.mp hB
    have hDiffNe : ((S ∩ L) \ B).card ≠ 0 :=
      Finset.card_ne_zero.mpr (Finset.sdiff_nonempty.mpr (fun h => hne (Finset.Subset.antisymm hSub h)))
    simp [zero_pow hDiffNe]
  · intro h; exact absurd (Finset.mem_powerset_self (S ∩ L)) h

/-- `partialDepolQ` factors multiplicatively across disjoint sets with no cross-latents! -/
lemma partialDepolQ_union_of_noCrossLatent {V U : Type} [Fintype V] [DecidableEq V]
    [Fintype U] [DecidableEq U] {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) (L : Finset V) (lam : ℝ) {S₁ S₂ : Finset V}
    (hDisj : Disjoint S₁ S₂) (hNCL : NoCrossLatent G S₁ S₂) (obs : ObsAssign D) :
    partialDepolQ M L lam (S₁ ∪ S₂) obs = partialDepolQ M L lam S₁ obs * partialDepolQ M L lam S₂ obs := by
  unfold partialDepolQ
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hIL : (S₁ ∪ S₂) ∩ L = (S₁ ∩ L) ∪ (S₂ ∩ L) := Finset.union_inter_distrib_right S₁ S₂ L
  have hDisjL : Disjoint (S₁ ∩ L) (S₂ ∩ L) :=
    Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hDisj
  refine Finset.sum_bij (fun B _ => (B ∩ S₁, B ∩ S₂)) ?_ ?_ ?_ ?_
  · intro B hB
    have hSub := Finset.mem_powerset.mp hB
    refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.mem_powerset.mpr ?_⟩
    · intro v hv
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).2, (Finset.mem_inter.mp (hSub (Finset.mem_inter.mp hv).1)).2⟩
    · intro v hv
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).2, (Finset.mem_inter.mp (hSub (Finset.mem_inter.mp hv).1)).2⟩
  · intro B₁ hB₁ B₂ hB₂ hEq
    have h1 : B₁ ∩ S₁ = B₂ ∩ S₁ := congrArg Prod.fst hEq
    have h2 : B₁ ∩ S₂ = B₂ ∩ S₂ := congrArg Prod.snd hEq
    have hSub1 : B₁ ⊆ S₁ ∪ S₂ := Finset.Subset.trans (Finset.mem_powerset.mp hB₁) Finset.inter_subset_left
    have hSub2 : B₂ ⊆ S₁ ∪ S₂ := Finset.Subset.trans (Finset.mem_powerset.mp hB₂) Finset.inter_subset_left
    calc B₁ = B₁ ∩ (S₁ ∪ S₂) := (Finset.inter_eq_left.mpr hSub1).symm
      _ = (B₁ ∩ S₁) ∪ (B₁ ∩ S₂) := Finset.inter_union_distrib_left B₁ S₁ S₂
      _ = (B₂ ∩ S₁) ∪ (B₂ ∩ S₂) := by rw [h1, h2]
      _ = B₂ ∩ (S₁ ∪ S₂) := (Finset.inter_union_distrib_left B₂ S₁ S₂).symm
      _ = B₂ := Finset.inter_eq_left.mpr hSub2
  · intro ⟨B₁, B₂⟩ hP
    rcases Finset.mem_product.mp hP with ⟨h1, h2⟩
    have hS1 := Finset.mem_powerset.mp h1
    have hS2 := Finset.mem_powerset.mp h2
    have hS1' : B₁ ⊆ S₁ := Finset.Subset.trans hS1 Finset.inter_subset_left
    have hS2' : B₂ ⊆ S₂ := Finset.Subset.trans hS2 Finset.inter_subset_left
    refine ⟨B₁ ∪ B₂, Finset.mem_powerset.mpr (by rw [hIL]; exact Finset.union_subset_union hS1 hS2), Prod.ext ?_ ?_⟩
    · ext v; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h, hv1⟩ => h.resolve_right (fun hv2 => Finset.disjoint_left.mp hDisj hv1 (hS2' hv2)),
             fun hv => ⟨Or.inl hv, hS1' hv⟩⟩
    · ext v; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h, hv2⟩ => h.resolve_left (fun hv1 => Finset.disjoint_left.mp hDisj (hS1' hv1) hv2),
             fun hv => ⟨Or.inr hv, hS2' hv⟩⟩
  · intro B hB
    have hSub := Finset.mem_powerset.mp hB
    have hSubU : B ⊆ S₁ ∪ S₂ := Finset.Subset.trans hSub Finset.inter_subset_left
    have hBD : Disjoint (B ∩ S₁) (B ∩ S₂) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hDisj
    have hBeq : B = (B ∩ S₁) ∪ (B ∩ S₂) := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hSubU]
    have hDiffEq : ((S₁ ∪ S₂) ∩ L) \ B = ((S₁ ∩ L) \ (B ∩ S₁)) ∪ ((S₂ ∩ L) \ (B ∩ S₂)) := by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
      by_cases hvB : v ∈ B <;> by_cases hvL : v ∈ L <;> by_cases hv1 : v ∈ S₁ <;> by_cases hv2 : v ∈ S₂ <;>
        simp [hvB, hvL, hv1, hv2]
    have hDiffD : Disjoint ((S₁ ∩ L) \ (B ∩ S₁)) ((S₂ ∩ L) \ (B ∩ S₂)) :=
      Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hDisjL
    have hCardB : B.card = (B ∩ S₁).card + (B ∩ S₂).card := by
      conv_lhs => rw [hBeq]
      exact Finset.card_union_of_disjoint hBD
    have hCardD : (((S₁ ∪ S₂) ∩ L) \ B).card = ((S₁ ∩ L) \ (B ∩ S₁)).card + ((S₂ ∩ L) \ (B ∩ S₂)).card := by
      rw [hDiffEq]; exact Finset.card_union_of_disjoint hDiffD
    have hUW : unifWeight D (((S₁ ∪ S₂) ∩ L) \ B) =
        unifWeight D ((S₁ ∩ L) \ (B ∩ S₁)) * unifWeight D ((S₂ ∩ L) \ (B ∩ S₂)) := by
      rw [hDiffEq]; exact unifWeight_union_disjoint D hDiffD
    let A₁ : Finset V := (S₁ \ L) ∪ (B ∩ S₁)
    let A₂ : Finset V := (S₂ \ L) ∪ (B ∩ S₂)
    have hA1Sub : A₁ ⊆ S₁ := Finset.union_subset Finset.sdiff_subset Finset.inter_subset_right
    have hA2Sub : A₂ ⊆ S₂ := Finset.union_subset Finset.sdiff_subset Finset.inter_subset_right
    have hAD : Disjoint A₁ A₂ := Disjoint.mono hA1Sub hA2Sub hDisj
    have hNCLA : NoCrossLatent G A₁ A₂ :=
      fun u ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩ => hNCL u ⟨⟨a, hA1Sub ha, hua⟩, ⟨b, hA2Sub hb, hub⟩⟩
    have hUeq : ((S₁ ∪ S₂) \ L) ∪ B = A₁ ∪ A₂ := by
      ext v; simp only [A₁, A₂, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · rintro (⟨h1 | h2, hnL⟩ | hvB)
        · exact Or.inl (Or.inl ⟨h1, hnL⟩)
        · exact Or.inr (Or.inl ⟨h2, hnL⟩)
        · rcases Finset.mem_union.mp (hSubU hvB) with hv1 | hv2
          · exact Or.inl (Or.inr ⟨hvB, hv1⟩)
          · exact Or.inr (Or.inr ⟨hvB, hv2⟩)
      · rintro ((⟨hv1, hnL⟩ | ⟨hvB, _⟩) | (⟨hv2, hnL⟩ | ⟨hvB, _⟩))
        · exact Or.inl ⟨Or.inl hv1, hnL⟩
        · exact Or.inr hvB
        · exact Or.inl ⟨Or.inr hv2, hnL⟩
        · exact Or.inr hvB
    have hQ : M.q (((S₁ ∪ S₂) \ L) ∪ B) obs = M.q A₁ obs * M.q A₂ obs := by
      rw [hUeq]; exact crossScope_q_union_of_noCrossLatent M hAD hNCLA obs
    rw [hCardB, hCardD, hUW, hQ, pow_add, pow_add]; ring

/-- **HEADLINE THEOREM 3A (`partialDepolModel` — Selective Partial Depolarization Endomorphism):**
For **ANY** finite semi-Markovian ADMG `G`, **ANY** finite domain `D`, **ANY** subset
`L : Finset V`, any parent-local `M : CrossScopeDistrictModel G D`, and any `λ ∈ [0, 1]`,
`partialDepolModel M hLoc L lam h0 h1` is a valid `CrossScopeDistrictModel G D`! -/
noncomputable def partialDepolModel {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) (hLoc : IsParentLocal M)
    (L : Finset V) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) : CrossScopeDistrictModel G D where
  q := partialDepolQ M L lam
  pos := fun S obs => by
    by_cases hlam0 : lam = 0
    · rw [hlam0, partialDepolQ_zero]; exact mul_pos (unifWeight_pos D _) (M.pos _ obs)
    · unfold partialDepolQ
      have hNN : ∀ B ∈ (S ∩ L).powerset,
          0 ≤ lam ^ B.card * (1 - lam) ^ ((S ∩ L) \ B).card * unifWeight D ((S ∩ L) \ B) * M.q ((S \ L) ∪ B) obs :=
        fun B _ => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _))
          (le_of_lt (unifWeight_pos D _))) (le_of_lt (M.pos _ obs))
      have hpos : 0 < lam := lt_of_le_of_ne h0 (Ne.symm hlam0)
      have hSpos : 0 < lam ^ (S ∩ L).card * (1 - lam) ^ ((S ∩ L) \ (S ∩ L)).card *
          unifWeight D ((S ∩ L) \ (S ∩ L)) * M.q ((S \ L) ∪ (S ∩ L)) obs := by
        simp only [Finset.sdiff_self, Finset.card_empty, pow_zero, mul_one, unifWeight, Finset.prod_empty]
        exact mul_pos (pow_pos hpos _) (M.pos _ obs)
      exact Finset.sum_pos' hNN ⟨S ∩ L, Finset.mem_powerset_self _, hSpos⟩
  districtFactor := fun P obs => by
    have hCcompsDisj : ∀ K₁ ∈ G.ccomps P, ∀ K₂ ∈ G.ccomps P, K₁ ≠ K₂ → Disjoint K₁ K₂ ∧ NoCrossLatent G K₁ K₂ := by
      intro K₁ hK₁ K₂ hK₂ hne
      rcases Finset.mem_image.mp hK₁ with ⟨v₁, hv₁, rfl⟩
      rcases Finset.mem_image.mp hK₂ with ⟨v₂, hv₂, rfl⟩
      have hD : Disjoint (G.ccompOf P v₁) (G.ccompOf P v₂) := by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        apply hne
        have h12 : Relation.ReflTransGen (G.biAdjIn P) v₁ v₂ :=
          Relation.ReflTransGen.trans ((G.mem_ccompOf_iff).mp hw1).2
            (G.biAdjIn_reflTransGen_symm ((G.mem_ccompOf_iff).mp hw2).2)
        ext x; rw [G.mem_ccompOf_iff, G.mem_ccompOf_iff]
        exact ⟨fun ⟨_, hp⟩ => ⟨hv₂, Relation.ReflTransGen.trans (G.biAdjIn_reflTransGen_symm h12) hp⟩,
               fun ⟨_, hp⟩ => ⟨hv₁, Relation.ReflTransGen.trans h12 hp⟩⟩
      refine ⟨hD, fun u ⟨⟨x, hx, hux⟩, ⟨y, hy, huy⟩⟩ => ?_⟩
      have hxy_ne : x ≠ y := fun h => Finset.disjoint_left.mp hD (h ▸ hx) hy
      have hbi : ∃ u, (G.uChild₁ u = x ∧ G.uChild₂ u = y) ∨ (G.uChild₁ u = y ∧ G.uChild₂ u = x) := ⟨u, by
        rcases hux with h1 | h1 <;> rcases huy with h2 | h2
        · exact absurd (h1.symm.trans h2) hxy_ne
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact absurd (h1.symm.trans h2) hxy_ne⟩
      have hxy : G.biAdjIn P x y := ⟨G.ccompOf_subset P v₁ hx, G.ccompOf_subset P v₂ hy, hbi⟩
      have hyIn1 : y ∈ G.ccompOf P v₁ := (G.mem_ccompOf_iff).mpr
        ⟨hv₁, Relation.ReflTransGen.tail ((G.mem_ccompOf_iff).mp hx).2 hxy⟩
      exact Finset.disjoint_left.mp hD hyIn1 hy
    have hUnion : (G.ccomps P).biUnion id = P := by
      ext v; simp only [Finset.mem_biUnion, id_eq, SemiMarkovianGraph.ccomps, Finset.mem_image]
      constructor
      · rintro ⟨K, ⟨u, _, rfl⟩, hv⟩; exact G.ccompOf_subset P u hv
      · intro hv; exact ⟨G.ccompOf P v, ⟨v, hv, rfl⟩, (G.mem_ccompOf_iff).mpr ⟨hv, Relation.ReflTransGen.refl⟩⟩
    have hProdGen : ∀ (𝒞 : Finset (Finset V)), 𝒞 ⊆ G.ccomps P →
        partialDepolQ M L lam (𝒞.biUnion id) obs = ∏ K ∈ 𝒞, partialDepolQ M L lam K obs := by
      intro 𝒞
      induction 𝒞 using Finset.induction_on with
      | empty => intro _; simp [partialDepolQ_empty]
      | @insert K 𝒞' hKn ih =>
        intro hSub
        have hK : K ∈ G.ccomps P := hSub (Finset.mem_insert_self K 𝒞')
        have hSub' : 𝒞' ⊆ G.ccomps P := Finset.Subset.trans (Finset.subset_insert K 𝒞') hSub
        rw [Finset.biUnion_insert, id_eq, Finset.prod_insert hKn]
        have hDisj : Disjoint K (𝒞'.biUnion id) := by
          rw [Finset.disjoint_biUnion_right]; intro J hJ
          exact (hCcompsDisj K hK J (hSub' hJ) (fun h => hKn (h ▸ hJ))).1
        have hNCL : NoCrossLatent G K (𝒞'.biUnion id) := by
          rintro u ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩
          rcases Finset.mem_biUnion.mp hb with ⟨J, hJ, hbJ⟩
          exact (hCcompsDisj K hK J (hSub' hJ) (fun h => hKn (h ▸ hJ))).2 u ⟨⟨a, ha, hua⟩, ⟨b, hbJ, hub⟩⟩
        rw [partialDepolQ_union_of_noCrossLatent M L lam hDisj hNCL obs, ih hSub']
    conv_lhs => rw [← hUnion]
    exact hProdGen (G.ccomps P) (Finset.Subset.refl _)
  ancMarginal := fun {P B} hBP hAnc obs => by
    unfold sumOverSet partialDepolQ
    rw [Finset.sum_comm]
    have hIUS : ∀ X : Finset V, (X ∩ B) ∪ (X \ B) = X := fun X => by
      ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases h : v ∈ B <;> simp [h]
    -- Split `A ∈ (P ∩ L).powerset` into `(A_B, A_out) ∈ (B ∩ L).powerset ×ˢ ((P \ B) ∩ L).powerset`!
    have hSplitSum : (∑ A ∈ (P ∩ L).powerset,
          ∑ obs' ∈ Finset.univ.filter (fun obs' : ObsAssign D => AgreeOn (Finset.univ \ (P \ B)) obs' obs),
            lam ^ A.card * (1 - lam) ^ ((P ∩ L) \ A).card * unifWeight D ((P ∩ L) \ A) * M.q ((P \ L) ∪ A) obs') =
        ∑ A_B ∈ (B ∩ L).powerset, ∑ A_out ∈ ((P \ B) ∩ L).powerset,
          lam ^ (A_B.card + A_out.card) * (1 - lam) ^ (((B ∩ L) \ A_B).card + (((P \ B) ∩ L) \ A_out).card) *
          (unifWeight D ((B ∩ L) \ A_B) * unifWeight D (((P \ B) ∩ L) \ A_out)) *
          ∑ obs' ∈ Finset.univ.filter (fun obs' : ObsAssign D => AgreeOn (Finset.univ \ (P \ B)) obs' obs),
            M.q (((B \ L) ∪ A_B) ∪ (((P \ B) \ L) ∪ A_out)) obs' := by
      conv_rhs => rw [← Finset.sum_product']
      refine Finset.sum_bij (fun A _ => (A ∩ B, A \ B)) ?_ ?_ ?_ ?_
      · intro A hA
        have hSub := Finset.mem_powerset.mp hA
        refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.mem_powerset.mpr ?_⟩
        · intro v hv
          exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).2, (Finset.mem_inter.mp (hSub (Finset.mem_inter.mp hv).1)).2⟩
        · intro v hv
          rcases Finset.mem_sdiff.mp hv with ⟨hvA, hvNB⟩
          rcases Finset.mem_inter.mp (hSub hvA) with ⟨hvP, hvL⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvP, hvNB⟩, hvL⟩
      · intro A₁ _ A₂ _ hEq
        have h1 : A₁ ∩ B = A₂ ∩ B := congrArg Prod.fst hEq
        have h2 : A₁ \ B = A₂ \ B := congrArg Prod.snd hEq
        calc A₁ = (A₁ ∩ B) ∪ (A₁ \ B) := (hIUS A₁).symm
          _ = (A₂ ∩ B) ∪ (A₂ \ B) := by rw [h1, h2]
          _ = A₂ := hIUS A₂
      · intro ⟨A_B, A_out⟩ hP
        rcases Finset.mem_product.mp hP with ⟨h1, h2⟩
        have hS1 := Finset.mem_powerset.mp h1
        have hS2 := Finset.mem_powerset.mp h2
        refine ⟨A_B ∪ A_out, Finset.mem_powerset.mpr (Finset.union_subset
          (fun v hv => Finset.mem_inter.mpr ⟨hBP (Finset.mem_inter.mp (hS1 hv)).1, (Finset.mem_inter.mp (hS1 hv)).2⟩)
          (fun v hv => Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_inter.mp (hS2 hv)).1).1, (Finset.mem_inter.mp (hS2 hv)).2⟩)),
          Prod.ext ?_ ?_⟩
        · ext v; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨h, hvB⟩ => h.resolve_right (fun hvO => (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hS2 hvO)).1).2 hvB),
                 fun hv => ⟨Or.inl hv, (Finset.mem_inter.mp (hS1 hv)).1⟩⟩
        · ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨h, hvNB⟩ => h.resolve_left (fun hv => hvNB (Finset.mem_inter.mp (hS1 hv)).1),
                 fun hv => ⟨Or.inr hv, (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hS2 hv)).1).2⟩⟩
      · intro A hA
        have hSub := Finset.mem_powerset.mp hA
        have hAD : Disjoint (A ∩ B) (A \ B) :=
          Finset.disjoint_left.mpr (fun v h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)
        have hAeq : A = (A ∩ B) ∪ (A \ B) := (hIUS A).symm
        have hCardA : A.card = (A ∩ B).card + (A \ B).card := by
          conv_lhs => rw [hAeq]; exact Finset.card_union_of_disjoint hAD
        have hDiffEq : (P ∩ L) \ A = ((B ∩ L) \ (A ∩ B)) ∪ (((P \ B) ∩ L) \ (A \ B)) := by
          ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
          by_cases hvB : v ∈ B <;> by_cases hvL : v ∈ L <;> by_cases hvA : v ∈ A <;> simp [hvB, hvL, hvA]
          exact hBP hvB
        have hDiffD : Disjoint ((B ∩ L) \ (A ∩ B)) (((P \ B) ∩ L) \ (A \ B)) := by
          rw [Finset.disjoint_left]; intro v h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp h2).1).1).2
            (Finset.mem_inter.mp (Finset.mem_sdiff.mp h1).1).1
        have hCardD : ((P ∩ L) \ A).card = ((B ∩ L) \ (A ∩ B)).card + (((P \ B) ∩ L) \ (A \ B)).card := by
          rw [hDiffEq]; exact Finset.card_union_of_disjoint hDiffD
        have hUW : unifWeight D ((P ∩ L) \ A) =
            unifWeight D ((B ∩ L) \ (A ∩ B)) * unifWeight D (((P \ B) ∩ L) \ (A \ B)) := by
          rw [hDiffEq]; exact unifWeight_union_disjoint D hDiffD
        have hUeq : (P \ L) ∪ A = ((B \ L) ∪ (A ∩ B)) ∪ (((P \ B) \ L) ∪ (A \ B)) := by
          ext v; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
          by_cases hvB : v ∈ B <;> by_cases hvL : v ∈ L <;> by_cases hvA : v ∈ A <;> simp [hvB, hvL, hvA]
          exact hBP hvB
        rw [← Finset.mul_sum, hCardA, hCardD, hUW]
        dsimp only
        congr 1; apply Finset.sum_congr rfl; intro i _; rw [hUeq]
    rw [hSplitSum]
    -- Inner sum cancellation for every `(A_B, A_out)`!
    have hInner : ∀ A_B ∈ (B ∩ L).powerset, ∀ A_out ∈ ((P \ B) ∩ L).powerset,
        unifWeight D (((P \ B) ∩ L) \ A_out) *
          (∑ obs' ∈ Finset.univ.filter (fun obs' : ObsAssign D => AgreeOn (Finset.univ \ (P \ B)) obs' obs),
            M.q (((B \ L) ∪ A_B) ∪ (((P \ B) \ L) ∪ A_out)) obs') = M.q ((B \ L) ∪ A_B) obs := by
      intro A_B hAB A_out hAout
      have hSubB : A_B ⊆ B ∩ L := Finset.mem_powerset.mp hAB
      have hSubO : A_out ⊆ (P \ B) ∩ L := Finset.mem_powerset.mp hAout
      let Bsub : Finset V := (B \ L) ∪ A_B
      let Osub : Finset V := ((P \ B) \ L) ∪ A_out
      have hBsub_B : Bsub ⊆ B := Finset.union_subset Finset.sdiff_subset (Finset.Subset.trans hSubB Finset.inter_subset_left)
      have hOsub_PB : Osub ⊆ P \ B := Finset.union_subset Finset.sdiff_subset (Finset.Subset.trans hSubO Finset.inter_subset_left)
      have hDisjBO : Disjoint Bsub Osub := by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        exact (Finset.mem_sdiff.mp (hOsub_PB hv2)).2 (hBsub_B hv1)
      let R : Finset V := ((P \ B) ∩ L) \ A_out
      have hR_eq : (P \ B) \ Osub = R := by
        ext v; simp only [R, Osub, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
        tauto
      let mkBase (g : ∀ v : R, D.Dom v) : ObsAssign D := fun v => if hv : v ∈ R then g ⟨v, hv⟩ else obs v
      have hSplitObs : (∑ obs' ∈ Finset.univ.filter (fun obs' : ObsAssign D => AgreeOn (Finset.univ \ (P \ B)) obs' obs),
            M.q (Bsub ∪ Osub) obs') =
          ∑ g : (∀ v : R, D.Dom v), sumOverSet Osub (M.q (Bsub ∪ Osub)) (mkBase g) := by
        unfold sumOverSet
        let e : (Σ g : (∀ v : R, D.Dom v),
            { o : ObsAssign D // AgreeOn (Finset.univ \ Osub) o (mkBase g) }) ≃
            { o : ObsAssign D // AgreeOn (Finset.univ \ (P \ B)) o obs } :=
          { toFun := fun p => ⟨p.2.1, fun v hv => by
              have hnvPB : v ∉ P \ B := (Finset.mem_sdiff.mp hv).2
              have hnvO : v ∉ Osub := fun h => hnvPB (hOsub_PB h)
              have hnvR : v ∉ R := fun h => hnvPB (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).1
              have h1 := p.2.2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnvO⟩)
              simpa [mkBase, hnvR] using h1⟩
            invFun := fun o => ⟨fun v => o.1 v.1, ⟨o.1, fun v hv => by
              have hnvO : v ∉ Osub := (Finset.mem_sdiff.mp hv).2
              by_cases hvPB : v ∈ P \ B
              · have hvR : v ∈ R := by rw [← hR_eq]; exact Finset.mem_sdiff.mpr ⟨hvPB, hnvO⟩
                simp [mkBase, hvR]
              · have hvR : v ∉ R := fun h => hvPB (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).1
                simp [mkBase, hvR, o.2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvPB⟩)]⟩⟩
            left_inv := fun ⟨g, ⟨o, ho⟩⟩ => by
              ext v
              · have hvO : v.1 ∉ Osub := by
                  have hv' : v.1 ∈ (P \ B) \ Osub := hR_eq.symm ▸ v.2
                  exact (Finset.mem_sdiff.mp hv').2
                have h1 := ho v.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v.1, hvO⟩)
                simpa [mkBase, v.2] using h1
              · rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        rw [sum_filter_eq_sum_subtype, ← Equiv.sum_comp e, Fintype.sum_sigma]
        apply Finset.sum_congr rfl; intro g _
        rw [sum_filter_eq_sum_subtype]; rfl
      rw [hSplitObs]
      have hAncSub : G.ancIn (Bsub ∪ Osub) Bsub = Bsub := by
        apply Finset.Subset.antisymm
        · intro u hu
          rcases G.mem_ancIn_iff.mp hu with ⟨w, hw, huU, hpath⟩
          have hwB : w ∈ Bsub := (Finset.mem_inter.mp hw).1
          have hSubP : Bsub ∪ Osub ⊆ P :=
            Finset.union_subset (Finset.Subset.trans hBsub_B hBP) (Finset.Subset.trans hOsub_PB Finset.sdiff_subset)
          have hpathP : Relation.ReflTransGen (G.dirIn P) u w :=
            Relation.ReflTransGen.mono (fun x y hxy => ⟨hSubP hxy.1, hSubP hxy.2.1, hxy.2.2⟩) _ _ hpath
          have huB : u ∈ B := by
            rw [← hAnc]
            exact G.mem_ancIn_iff.mpr ⟨w, Finset.mem_inter.mpr ⟨hBsub_B hwB, hBP (hBsub_B hwB)⟩, hSubP huU, hpathP⟩
          exact (Finset.mem_union.mp huU).resolve_right (fun h => (Finset.mem_sdiff.mp (hOsub_PB h)).2 huB)
        · exact G.subset_ancIn Finset.subset_union_left
      have hSdiffEq : (Bsub ∪ Osub) \ Bsub = Osub := Finset.union_sdiff_cancel_left hDisjBO
      have hConst : ∀ g : (∀ v : R, D.Dom v),
          sumOverSet Osub (M.q (Bsub ∪ Osub)) (mkBase g) = M.q Bsub obs := by
        intro g
        conv_lhs => arg 1; rw [← hSdiffEq]
        rw [M.ancMarginal Finset.subset_union_left hAncSub]
        apply hLoc Bsub (mkBase g) obs
        intro v hv
        have hvNotR : v ∉ R := by
          intro hvR
          have hvPB : v ∈ P \ B := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hvR).1).1
          rcases Finset.mem_union.mp hv with hvBsub | hvPa
          · exact (Finset.mem_sdiff.mp hvPB).2 (hBsub_B hvBsub)
          · rcases (Finset.mem_filter.mp hvPa).2 with ⟨w, hwBsub, hdir⟩
            have hvB : v ∈ B := by
              rw [← hAnc]
              exact G.mem_ancIn_iff.mpr ⟨w, Finset.mem_inter.mpr ⟨hBsub_B hwBsub, hBP (hBsub_B hwBsub)⟩,
                (Finset.mem_sdiff.mp hvPB).1,
                Relation.ReflTransGen.single ⟨(Finset.mem_sdiff.mp hvPB).1, hBP (hBsub_B hwBsub), hdir⟩⟩
            exact (Finset.mem_sdiff.mp hvPB).2 hvB
        simp [mkBase, hvNotR]
      simp_rw [hConst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_pi]
      rw [← mul_assoc]
      have hCancel : unifWeight D R * ((∏ v : R, Fintype.card (D.Dom v.1) : ℕ) : ℝ) = 1 := by
        unfold unifWeight
        rw [← Finset.prod_coe_sort R, Nat.cast_prod, ← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one (fun v _ => inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      rw [hCancel, one_mul]
    -- Binomial sum identity `∑ A ∈ T.powerset, lam^|A| * (1 - lam)^|T \ A| = 1`!
    have hBinom : ∀ T : Finset V, ∑ A ∈ T.powerset, lam ^ A.card * (1 - lam) ^ (T \ A).card = 1 := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert x T' hx ih =>
        have hPow : (insert x T').powerset = T'.powerset ∪ T'.powerset.image (insert x) := Finset.powerset_insert T' x
        have hDisj : Disjoint T'.powerset (T'.powerset.image (insert x)) := by
          rw [Finset.disjoint_left]; intro A h1 h2
          rcases Finset.mem_image.mp h2 with ⟨A', _, rfl⟩
          exact hx (Finset.mem_powerset.mp h1 (Finset.mem_insert_self x A'))
        rw [hPow, Finset.sum_union hDisj, Finset.sum_image (fun A₁ h1 A₂ h2 hEq => by
          ext v; by_cases hv : v = x
          · subst hv; exact ⟨fun h => absurd (Finset.mem_powerset.mp h1 h) hx,
              fun h => absurd (Finset.mem_powerset.mp h2 h) hx⟩
          · have := Finset.ext_iff.mp hEq v; simpa [hv] using this)]
        have hSum1 : (∑ A ∈ T'.powerset, lam ^ A.card * (1 - lam) ^ ((insert x T') \ A).card) =
            (1 - lam) * ∑ A ∈ T'.powerset, lam ^ A.card * (1 - lam) ^ (T' \ A).card := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro A hA
          have hxA : x ∉ A := fun h => hx (Finset.mem_powerset.mp hA h)
          have hsdiff : (insert x T') \ A = insert x (T' \ A) := by
            ext v; simp only [Finset.mem_sdiff, Finset.mem_insert]
            by_cases hv : v = x <;> simp [hv, hxA]
          rw [hsdiff, Finset.card_insert_of_notMem (fun h => hx (Finset.mem_sdiff.mp h).1), pow_succ]; ring
        have hSum2 : (∑ A ∈ T'.powerset, lam ^ (insert x A).card * (1 - lam) ^ ((insert x T') \ insert x A).card) =
            lam * ∑ A ∈ T'.powerset, lam ^ A.card * (1 - lam) ^ (T' \ A).card := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro A hA
          have hxA : x ∉ A := fun h => hx (Finset.mem_powerset.mp hA h)
          have hsdiff : (insert x T') \ insert x A = T' \ A := by
            ext v; simp only [Finset.mem_sdiff, Finset.mem_insert]
            by_cases hv : v = x <;> simp [hv, hx]
          rw [hsdiff, Finset.card_insert_of_notMem hxA, pow_succ]; ring
        rw [hSum1, hSum2, ih]; ring
    apply Finset.sum_congr rfl; intro A_B hAB
    have hStep : (∑ A_out ∈ ((P \ B) ∩ L).powerset,
          lam ^ (A_B.card + A_out.card) * (1 - lam) ^ (((B ∩ L) \ A_B).card + (((P \ B) ∩ L) \ A_out).card) *
          (unifWeight D ((B ∩ L) \ A_B) * unifWeight D (((P \ B) ∩ L) \ A_out)) *
          ∑ obs' ∈ Finset.univ.filter (fun obs' : ObsAssign D => AgreeOn (Finset.univ \ (P \ B)) obs' obs),
            M.q (((B \ L) ∪ A_B) ∪ (((P \ B) \ L) ∪ A_out)) obs') =
        (lam ^ A_B.card * (1 - lam) ^ ((B ∩ L) \ A_B).card * unifWeight D ((B ∩ L) \ A_B) * M.q ((B \ L) ∪ A_B) obs) *
          (∑ A_out ∈ ((P \ B) ∩ L).powerset, lam ^ A_out.card * (1 - lam) ^ (((P \ B) ∩ L) \ A_out).card) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro A_out hAout
      have hi := hInner A_B hAB A_out hAout
      rw [pow_add, pow_add]
      calc lam ^ A_B.card * lam ^ A_out.card * ((1 - lam) ^ ((B ∩ L) \ A_B).card * (1 - lam) ^ (((P \ B) ∩ L) \ A_out).card) *
            (unifWeight D ((B ∩ L) \ A_B) * unifWeight D (((P \ B) ∩ L) \ A_out)) *
            (∑ obs' ∈ Finset.univ.filter (fun obs' : ObsAssign D => AgreeOn (Finset.univ \ (P \ B)) obs' obs),
              M.q (((B \ L) ∪ A_B) ∪ (((P \ B) \ L) ∪ A_out)) obs')
          = (lam ^ A_B.card * (1 - lam) ^ ((B ∩ L) \ A_B).card * unifWeight D ((B ∩ L) \ A_B)) *
            (unifWeight D (((P \ B) ∩ L) \ A_out) *
              ∑ obs' ∈ Finset.univ.filter (fun obs' : ObsAssign D => AgreeOn (Finset.univ \ (P \ B)) obs' obs),
                M.q (((B \ L) ∪ A_B) ∪ (((P \ B) \ L) ∪ A_out)) obs') *
            (lam ^ A_out.card * (1 - lam) ^ (((P \ B) ∩ L) \ A_out).card) := by ring
        _ = (lam ^ A_B.card * (1 - lam) ^ ((B ∩ L) \ A_B).card * unifWeight D ((B ∩ L) \ A_B) * M.q ((B \ L) ∪ A_B) obs) *
            (lam ^ A_out.card * (1 - lam) ^ (((P \ B) ∩ L) \ A_out).card) := by rw [hi]
    rw [hStep, hBinom ((P \ B) ∩ L), mul_one]

/-- Partial-scope interventional query `Q_M(X, Y) = ∑_{(V \ Y) \ X} M.q (V \ Y)` for a `CrossScopeDistrictModel`. -/
noncomputable def csQuery {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) (X Y : Finset V) (obs : ObsAssign D) : ℝ :=
  sumOverSet ((Finset.univ \ Y) \ X) (M.q (Finset.univ \ Y)) obs

/-- `L` contains NO strict directed ancestor of `X` in `G[V \ Y]` (every vertex of `L` inside
`H := G.ancIn (V \ Y) X` is a directed sink in `G[H]`, hence in `X` with no outgoing directed edge in `H`). -/
def NoStrictAncIn {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    (G : SemiMarkovianGraph V U) (L X Y : Finset V) : Prop :=
  ∀ u ∈ L, u ∈ G.ancIn (Finset.univ \ Y) X → ∀ w ∈ G.ancIn (Finset.univ \ Y) X, ¬ G.dir u w

/-- Helper: `csQuery M X Y obs` equals `sumOverSet (H \ X) (M.q H) obs` where `H = G.ancIn (V \ Y) X`! -/
lemma csQuery_eq_anc {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) {X Y : Finset V} (hDisj : Disjoint X Y) (obs : ObsAssign D) :
    let H := G.ancIn (Finset.univ \ Y) X
    csQuery M X Y obs = sumOverSet (H \ X) (M.q H) obs := by
  intro H
  let P := Finset.univ \ Y
  have hXP : X ⊆ P := fun v hv => Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_left.mp hDisj hv⟩
  have hHP : H ⊆ P := G.ancIn_subset P X
  have hXH : X ⊆ H := G.subset_ancIn hXP
  have hAncH : G.ancIn P H = H := by
    apply Finset.Subset.antisymm
    · intro u hu
      rcases G.mem_ancIn_iff.mp hu with ⟨w, hw, huP, h1⟩
      rcases G.mem_ancIn_iff.mp (Finset.mem_inter.mp hw).1 with ⟨z, hz, _, h2⟩
      exact G.mem_ancIn_iff.mpr ⟨z, hz, huP, Relation.ReflTransGen.trans h1 h2⟩
    · exact G.subset_ancIn hHP
  -- Split `P \ X = (P \ H) ∪ (H \ X)` (disjoint!)
  have hSplit : P \ X = (P \ H) ∪ (H \ X) := by
    ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hvP, hvX⟩
      by_cases hvH : v ∈ H
      · exact Or.inr ⟨hvH, hvX⟩
      · exact Or.inl ⟨hvP, hvH⟩
    · rintro (⟨hvP, _⟩ | ⟨hvH, hvX⟩)
      · exact ⟨hvP, fun hvX => ‹v ∉ H› (hXH hvX)⟩
      · exact ⟨hHP hvH, hvX⟩
  have hDisjS : Disjoint (H \ X) (P \ H) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  unfold csQuery
  -- Use `sumOverSet_union_disjoint`: sum over `H \ X`, then inside sum over `P \ H` (which yields `M.q H` by `M.ancMarginal`!)
  let mkO (o1 : { o : ObsAssign D // AgreeOn (Finset.univ \ (H \ X)) o obs }) : ObsAssign D := o1.1
  have hIter : sumOverSet (P \ X) (M.q P) obs =
      sumOverSet (H \ X) (fun o => sumOverSet (P \ H) (M.q P) o) obs := by
    unfold sumOverSet
    let e : (Σ o1 : { o : ObsAssign D // AgreeOn (Finset.univ \ (H \ X)) o obs },
        { o2 : ObsAssign D // AgreeOn (Finset.univ \ (P \ H)) o2 o1.1 }) ≃
        { o : ObsAssign D // AgreeOn (Finset.univ \ (P \ X)) o obs } :=
      { toFun := fun p => ⟨p.2.1, fun v hv => by
          have hnvPX : v ∉ P \ X := (Finset.mem_sdiff.mp hv).2
          have hnvPH : v ∉ P \ H := fun h => hnvPX (by rw [hSplit]; exact Finset.mem_union_left _ h)
          have hnvHX : v ∉ H \ X := fun h => hnvPX (by rw [hSplit]; exact Finset.mem_union_right _ h)
          exact (p.2.2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnvPH⟩)).trans
            (p.1.2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnvHX⟩))⟩
        invFun := fun o =>
          let o1 : ObsAssign D := fun v => if v ∈ H \ X then o.1 v else obs v
          ⟨⟨o1, fun v hv => by
              have hnv : v ∉ H \ X := (Finset.mem_sdiff.mp hv).2
              dsimp only [o1]; simp [hnv]⟩,
           ⟨o.1, fun v hv => by
             have hnvPH : v ∉ P \ H := (Finset.mem_sdiff.mp hv).2
             dsimp only [o1]
             by_cases hvHX : v ∈ H \ X
             · simp [hvHX]
             · have hnvPX : v ∉ P \ X := by rw [hSplit, Finset.mem_union, not_or]; exact ⟨hnvPH, hvHX⟩
               simp [hvHX, o.2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnvPX⟩)]⟩⟩
        left_inv := fun ⟨⟨o1, ho1⟩, ⟨o2, ho2⟩⟩ => by
          ext v
          · dsimp only
            by_cases hvHX : v ∈ H \ X
            · have hnvPH : v ∉ P \ H := Finset.disjoint_left.mp hDisjS hvHX
              simp [hvHX, ho2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnvPH⟩)]
            · simp [hvHX, ho1 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvHX⟩)]
          · rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [sum_filter_eq_sum_subtype, sum_filter_eq_sum_subtype, ← Equiv.sum_comp e, Fintype.sum_sigma]
    apply Finset.sum_congr rfl; intro o1 _
    rw [sum_filter_eq_sum_subtype]; rfl
  rw [hIter]
  unfold sumOverSet
  apply Finset.sum_congr rfl; intro o _
  exact M.ancMarginal hHP hAncH o

/-- Helper: iterated `sumOverSet` over disjoint subsets commutes! -/
lemma sumOverSet_comm {V : Type} [Fintype V] [DecidableEq V] {D : ObsDomain V}
    {S₁ S₂ : Finset V} (hDisj : Disjoint S₁ S₂) (f : ObsAssign D → ℝ) (obs : ObsAssign D) :
    sumOverSet S₁ (fun o => sumOverSet S₂ f o) obs = sumOverSet S₂ (fun o => sumOverSet S₁ f o) obs := by
  unfold sumOverSet
  -- Both sides equal `∑ obs' with AgreeOn (univ \ (S₁ ∪ S₂)) obs' obs, f obs'`!
  have hBoth : ∀ (A B : Finset V), Disjoint A B →
      (∑ o1 ∈ Finset.univ.filter (fun o1 : ObsAssign D => AgreeOn (Finset.univ \ A) o1 obs),
        ∑ o2 ∈ Finset.univ.filter (fun o2 : ObsAssign D => AgreeOn (Finset.univ \ B) o2 o1), f o2) =
      ∑ o ∈ Finset.univ.filter (fun o : ObsAssign D => AgreeOn (Finset.univ \ (A ∪ B)) o obs), f o := by
    intro A B hD
    let e : (Σ o1 : { o : ObsAssign D // AgreeOn (Finset.univ \ A) o obs },
        { o2 : ObsAssign D // AgreeOn (Finset.univ \ B) o2 o1.1 }) ≃
        { o : ObsAssign D // AgreeOn (Finset.univ \ (A ∪ B)) o obs } :=
      { toFun := fun p => ⟨p.2.1, fun v hv => by
          have hnv : v ∉ A ∪ B := (Finset.mem_sdiff.mp hv).2
          exact (p.2.2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h => hnv (Finset.mem_union_right A h)⟩)).trans
            (p.1.2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h => hnv (Finset.mem_union_left B h)⟩))⟩
        invFun := fun o =>
          let o1 : ObsAssign D := fun v => if v ∈ A then o.1 v else obs v
          ⟨⟨o1, fun v hv => by simp [o1, (Finset.mem_sdiff.mp hv).2]⟩,
           ⟨o.1, fun v hv => by
             have hnvB : v ∉ B := (Finset.mem_sdiff.mp hv).2
             by_cases hvA : v ∈ A
             · simp [o1, hvA]
             · simp [o1, hvA, o.2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simp [hvA, hnvB]⟩)]⟩⟩
        left_inv := fun ⟨⟨o1, ho1⟩, ⟨o2, ho2⟩⟩ => by
          ext v
          · dsimp only
            by_cases hvA : v ∈ A
            · have hnvB : v ∉ B := Finset.disjoint_left.mp hD hvA
              simp [hvA, ho2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnvB⟩)]
            · simp [hvA, ho1 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvA⟩)]
          · rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [sum_filter_eq_sum_subtype, sum_filter_eq_sum_subtype, ← Equiv.sum_comp e, Fintype.sum_sigma]
    apply Finset.sum_congr rfl; intro o1 _
    rw [sum_filter_eq_sum_subtype]; rfl
  rw [hBoth S₁ S₂ hDisj, hBoth S₂ S₁ hDisj.symm, Finset.union_comm]

/-- **HEADLINE THEOREM 3B (`partialDepolModel_preserves_query_of_noStrictAnc` — Non-Upward-Closed Partial-Scope Preservation):**
For **ANY** finite ADMG `G`, **ANY** partial-scope query `(X, Y)` (disjoint `X, Y`, NO upward-closure!),
and **ANY** depolarized set `L` containing no strict directed ancestor of `X` in `G[V \ Y]`
(`NoStrictAncIn G L X Y`):
1. `csQuery (partialDepolModel M hLoc L lam h0 h1) X Y` is the exact product depolarizing channel
   on `X ∩ L` applied to `csQuery M X Y`;
2. Consequently, whenever `∀ obs, csQuery M₁ X Y obs = csQuery M₂ X Y obs`, the depolarized
   models agree **EXACTLY** on `(X, Y)` for **EVERY** `λ ∈ [0, 1]`! -/
theorem partialDepolModel_preserves_query_of_noStrictAnc {V U : Type}
    [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M₁ M₂ : CrossScopeDistrictModel G D) (hLoc₁ : IsParentLocal M₁) (hLoc₂ : IsParentLocal M₂)
    (L X Y : Finset V) (hDisj : Disjoint X Y) (hNoAnc : NoStrictAncIn G L X Y)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hEq : ∀ obs, csQuery M₁ X Y obs = csQuery M₂ X Y obs) :
    ∀ obs, csQuery (partialDepolModel M₁ hLoc₁ L lam h0 h1) X Y obs =
           csQuery (partialDepolModel M₂ hLoc₂ L lam h0 h1) X Y obs := by
  let H := G.ancIn (Finset.univ \ Y) X
  have hXP : X ⊆ Finset.univ \ Y := fun v hv => Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_left.mp hDisj hv⟩
  have hXH : X ⊆ H := G.subset_ancIn hXP
  -- Every `u ∈ H ∩ L` lies in `X` (otherwise `u ∈ H \ X` has a positive-length path to `X`, so a directed child in `H`!).
  have hHL_eq_XL : H ∩ L = X ∩ L := by
    ext u; simp only [Finset.mem_inter]
    constructor
    · rintro ⟨huH, huL⟩
      refine ⟨?_, huL⟩
      by_contra huNX
      rcases G.mem_ancIn_iff.mp huH with ⟨w, hw, _, hpath⟩
      have hwX : w ∈ X := (Finset.mem_inter.mp hw).1
      rcases Relation.ReflTransGen.cases_head hpath with rfl | ⟨b, hab, hbw⟩
      · exact huNX hwX
      · have hbH : b ∈ H := G.mem_ancIn_iff.mpr ⟨w, hw, hab.2.1, hbw⟩
        exact hNoAnc u huL huH b hbH hab.2.2
    · rintro ⟨huX, huL⟩; exact ⟨hXH huX, huL⟩
  -- Express `csQuery (partialDepolModel M ...)` purely in terms of `csQuery M X Y`!
  have hFormula : ∀ (M : CrossScopeDistrictModel G D) (hLoc : IsParentLocal M) (obs : ObsAssign D),
      csQuery (partialDepolModel M hLoc L lam h0 h1) X Y obs =
        ∑ B ∈ (X ∩ L).powerset,
          lam ^ B.card * (1 - lam) ^ ((X ∩ L) \ B).card * unifWeight D ((X ∩ L) \ B) *
            sumOverSet ((X ∩ L) \ B) (csQuery M X Y) obs := by
    intro M hLoc obs
    rw [csQuery_eq_anc (partialDepolModel M hLoc L lam h0 h1) hDisj obs]
    change ∑ o ∈ Finset.univ.filter (fun o : ObsAssign D => AgreeOn (Finset.univ \ (H \ X)) o obs),
        partialDepolQ M L lam H o = _
    unfold partialDepolQ
    rw [Finset.sum_comm, hHL_eq_XL]
    apply Finset.sum_congr rfl; intro B hB
    rw [← Finset.mul_sum]
    congr 1
    -- Show `H_B := (H \ L) ∪ B` is ancestral in `G[H]` and `H \ H_B = (X ∩ L) \ B`!
    have hBsub : B ⊆ X ∩ L := Finset.mem_powerset.mp hB
    let HB : Finset V := (H \ L) ∪ B
    have hHBsub : HB ⊆ H := Finset.union_subset Finset.sdiff_subset (Finset.Subset.trans hBsub (by rw [← hHL_eq_XL]; exact Finset.inter_subset_left))
    have hDiffHB : H \ HB = (X ∩ L) \ B := by
      ext v; simp only [HB, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro ⟨hvH, hnot⟩
        push Not at hnot
        have hvL : v ∈ L := hnot.1 hvH
        have hvX : v ∈ X := (Finset.mem_inter.mp (hHL_eq_XL ▸ Finset.mem_inter.mpr ⟨hvH, hvL⟩)).1
        exact ⟨⟨hvX, hvL⟩, hnot.2⟩
      · rintro ⟨⟨hvX, hvL⟩, hnvB⟩
        exact ⟨hXH hvX, fun h => by rcases h with ⟨_, hnL⟩ | hvB; exact hnL hvL; exact hnvB hvB⟩
    have hAncHB : G.ancIn H HB = HB := by
      apply Finset.Subset.antisymm
      · intro u hu
        rcases G.mem_ancIn_iff.mp hu with ⟨w, hw, huH, hpath⟩
        have hwHB : w ∈ HB := (Finset.mem_inter.mp hw).1
        rcases Relation.ReflTransGen.cases_head hpath with rfl | ⟨b, hab, _⟩
        · exact hwHB
        · by_cases huL : u ∈ L
          · exact absurd hab.2.2 (hNoAnc u huL hab.1 b hab.2.1)
          · exact Finset.mem_union_left B (Finset.mem_sdiff.mpr ⟨hab.1, huL⟩)
      · exact G.subset_ancIn hHBsub
    have hM : ∀ o : ObsAssign D, M.q HB o = sumOverSet ((X ∩ L) \ B) (M.q H) o := fun o => by
      rw [← hDiffHB]; exact (M.ancMarginal hHBsub hAncHB o).symm
    change sumOverSet (H \ X) (fun o => M.q HB o) obs = sumOverSet ((X ∩ L) \ B) (csQuery M X Y) obs
    simp_rw [hM]
    have hDisjS : Disjoint (H \ X) ((X ∩ L) \ B) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp h2).1).1
    rw [sumOverSet_comm hDisjS]
    unfold sumOverSet
    exact Finset.sum_congr rfl (fun o _ => (csQuery_eq_anc M hDisj o).symm)
  intro obs
  rw [hFormula M₁ hLoc₁ obs, hFormula M₂ hLoc₂ obs]
  apply Finset.sum_congr rfl; intro B _
  congr 1
  unfold sumOverSet
  exact Finset.sum_congr rfl (fun o _ => hEq o)

/-- **HEADLINE THEOREM 3C (`partialDepolModel_exists_small_sep_query` — Arbitrarily Small Retention Target Separation):**
If `csQuery M₁ X Y obs ≠ csQuery M₂ X Y obs`, then for **EVERY** `δ > 0`, there exists
`λ ∈ (0, min δ 1)` where `partialDepolModel M₁ L λ` and `partialDepolModel M₂ L λ` STILL disagree
on `csQuery _ X Y obs`! (Pure polynomial root finiteness, zero `Analysis` imports!) -/
theorem partialDepolModel_exists_small_sep_query {V U : Type}
    [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M₁ M₂ : CrossScopeDistrictModel G D) (hLoc₁ : IsParentLocal M₁) (hLoc₂ : IsParentLocal M₂)
    (L X Y : Finset V) (obs : ObsAssign D)
    (hNeq : csQuery M₁ X Y obs ≠ csQuery M₂ X Y obs)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1),
      0 < lam ∧ lam < δ ∧
      csQuery (partialDepolModel M₁ hLoc₁ L lam h0 h1) X Y obs ≠
      csQuery (partialDepolModel M₂ hLoc₂ L lam h0 h1) X Y obs := by
  let S : Finset V := Finset.univ \ Y
  let F : Finset (ObsAssign D) := Finset.univ.filter (fun o : ObsAssign D => AgreeOn (Finset.univ \ (S \ X)) o obs)
  let P : Polynomial ℝ :=
    ∑ B ∈ (S ∩ L).powerset,
      Polynomial.C (unifWeight D ((S ∩ L) \ B) * ∑ o ∈ F, (M₁.q ((S \ L) ∪ B) o - M₂.q ((S \ L) ∪ B) o)) *
        Polynomial.X ^ B.card * (1 - Polynomial.X) ^ ((S ∩ L) \ B).card
  have hEval : ∀ (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1),
      Polynomial.eval lam P =
        csQuery (partialDepolModel M₁ hLoc₁ L lam h0 h1) X Y obs -
        csQuery (partialDepolModel M₂ hLoc₂ L lam h0 h1) X Y obs := by
    intro lam h0 h1
    dsimp only [P, csQuery, sumOverSet, partialDepolModel, partialDepolQ]
    rw [← Polynomial.coe_evalRingHom, map_sum, ← Finset.sum_sub_distrib]
    have hR : (∑ o ∈ F,
        ((∑ B ∈ (S ∩ L).powerset,
            lam ^ B.card * (1 - lam) ^ ((S ∩ L) \ B).card * unifWeight D ((S ∩ L) \ B) * M₁.q ((S \ L) ∪ B) o) -
         (∑ B ∈ (S ∩ L).powerset,
            lam ^ B.card * (1 - lam) ^ ((S ∩ L) \ B).card * unifWeight D ((S ∩ L) \ B) * M₂.q ((S \ L) ∪ B) o))) =
        ∑ B ∈ (S ∩ L).powerset, ∑ o ∈ F,
          (lam ^ B.card * (1 - lam) ^ ((S ∩ L) \ B).card * unifWeight D ((S ∩ L) \ B) * M₁.q ((S \ L) ∪ B) o -
           lam ^ B.card * (1 - lam) ^ ((S ∩ L) \ B).card * unifWeight D ((S ∩ L) \ B) * M₂.q ((S \ L) ∪ B) o) := by
      simp_rw [← Finset.sum_sub_distrib]
      exact Finset.sum_comm
    rw [hR]
    apply Finset.sum_congr rfl; intro B _
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro o _; ring
  have hPnz : P ≠ 0 := by
    intro h0
    have hAt1 := hEval 1 (by norm_num) (le_refl 1)
    rw [h0, Polynomial.eval_zero] at hAt1
    have h1eq : ∀ (M : CrossScopeDistrictModel G D) (hLoc : IsParentLocal M),
        csQuery (partialDepolModel M hLoc L 1 (by norm_num) (le_refl 1)) X Y obs = csQuery M X Y obs := by
      intro M hLoc; unfold csQuery sumOverSet; dsimp only [partialDepolModel]
      exact Finset.sum_congr rfl (fun o _ => partialDepolQ_one M L S o)
    rw [h1eq M₁ hLoc₁, h1eq M₂ hLoc₂] at hAt1
    exact hNeq (sub_eq_zero.mp hAt1.symm)
  let m : ℝ := min δ 1
  have hm : 0 < m := lt_min hδ (by norm_num)
  let f : ℕ → ℝ := fun k => m / ((k : ℝ) + 2)
  have hfInj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    have ha : (0 : ℝ) < (a : ℝ) + 2 := by positivity
    have hb : (0 : ℝ) < (b : ℝ) + 2 := by positivity
    have h1 : m * ((b : ℝ) + 2) = m * ((a : ℝ) + 2) := (div_eq_div_iff (ne_of_gt ha) (ne_of_gt hb)).mp hab
    have h2 : (b : ℝ) + 2 = (a : ℝ) + 2 := mul_left_cancel₀ (ne_of_gt hm) h1
    exact_mod_cast (by linarith : (a : ℝ) = (b : ℝ))
  have hEx : ∃ k : ℕ, f k ∉ P.roots.toFinset := by
    by_contra hall; push Not at hall
    have hInf : Set.Infinite (Set.range f) := Set.infinite_range_of_injective hfInj
    have hSub : Set.range f ⊆ (P.roots.toFinset : Set ℝ) := by rintro _ ⟨k, rfl⟩; exact hall k
    exact hInf (Set.Finite.subset (Finset.finite_toSet _) hSub)
  rcases hEx with ⟨k, hk⟩
  have hkpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hlt1 : f k < m := by dsimp only [f]; rw [div_lt_iff₀ hkpos]; nlinarith
  have hpos_fk : 0 < f k := div_pos hm hkpos
  have hle1 : f k ≤ 1 := le_trans (le_of_lt hlt1) (min_le_right δ 1)
  have hltδ : f k < δ := lt_of_lt_of_le hlt1 (min_le_left δ 1)
  refine ⟨f k, le_of_lt hpos_fk, hle1, hpos_fk, hltδ, ?_⟩
  intro hEq
  apply hk
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hPnz]
  change Polynomial.eval (f k) P = 0
  rw [hEval (f k) (le_of_lt hpos_fk) hle1, hEq, sub_self]

/-! ### 3b. Binary 4-Node Triangle + Outgoing Edge (`A ↔ C ↔ D ↔ A`, `A → B`) Witness -/

/-- 4-node ADMG `triEdgeGraph`: `0=A, 1=C, 2=D, 3=B`, bidirected triangle `0↔1↔2↔0`, directed edge `0→3`. -/
def triEdgeGraph : SemiMarkovianGraph (Fin 4) (Fin 3) where
  dir u v := u = 0 ∧ v = 3
  decDir u v := inferInstanceAs (Decidable (u = 0 ∧ v = 3))
  uChild₁
    | 0 => 0 | 1 => 1 | 2 => 2
  uChild₂
    | 0 => 1 | 1 => 2 | 2 => 0
  uChild_ne u := by fin_cases u <;> decide
  acyclic v h := by
    have hEnds : ∀ {a b : Fin 4}, Relation.TransGen (fun u w : Fin 4 => u = 0 ∧ w = 3) a b → a = 0 ∧ b = 3 := by
      intro a b hp
      induction hp with
      | single hab => exact hab
      | tail _ hbc ih => exact ⟨ih.1, hbc.2⟩
    have h03 := hEnds h
    have : (0 : Fin 4) = 3 := h03.1.symm.trans h03.2
    exact absurd this (by decide)

/-- Binary observation domain on `Fin 4`. -/
abbrev triEdgeDom : ObsDomain (Fin 4) where
  Dom _ := Bool
  fin _ := inferInstance
  dec _ := inferInstance
  nonempty _ := ⟨false⟩

/-- Shared triangle joint law `p_tri(a,c,d) = (3/4)((3/4)δ_{111} + (1/4)δ_{000}) + (1/4)(1/8)`:
* `(true, true, true) ↦ 19/32`
* `(false, false, false) ↦ 7/32`
* all other 6 triples `↦ 1/32`
Check: `19/32 + 7/32 + 6/32 = 32/32 = 1`, `P(A=1) = 19/32 + 3/32 = 11/16`! -/
noncomputable def triEdgeP3 (a c d : Bool) : ℝ :=
  if a = true ∧ c = true ∧ d = true then (19 / 32 : ℝ)
  else if a = false ∧ c = false ∧ d = false then (7 / 32 : ℝ)
  else (1 / 32 : ℝ)

/-- Marginal of `triEdgeP3` on any subset `T ⊆ {0, 1, 2}` of the triangle. -/
noncomputable def triEdgePMarg (T : Finset (Fin 4)) (obs : ObsAssign triEdgeDom) : ℝ :=
  ∑ a : Bool, ∑ c : Bool, ∑ d : Bool,
    if ((0 : Fin 4) ∈ T → a = obs 0) ∧ ((1 : Fin 4) ∈ T → c = obs 1) ∧ ((2 : Fin 4) ∈ T → d = obs 2)
    then triEdgeP3 a c d else 0

/-- Model 0 mechanism for `B | A`: constant `1/2`. -/
noncomputable def triEdgeK0 (_a _b : Bool) : ℝ := (1 / 2 : ℝ)

/-- Model 1 mechanism for `B | A`: `P₁(B=1 | A=a) = 1/2 + (1[a=1] - 11/16)/4`, so
`P₁(B=1 | A=true) = 37/64`, `P₁(B=1 | A=false) = 21/64`! -/
noncomputable def triEdgeK1 (a b : Bool) : ℝ :=
  let p1 : ℝ := if a then (37 / 64 : ℝ) else (21 / 64 : ℝ)
  if b then p1 else 1 - p1

lemma triEdgeK0_pos (a b : Bool) : 0 < triEdgeK0 a b := by unfold triEdgeK0; norm_num
lemma triEdgeK1_pos (a b : Bool) : 0 < triEdgeK1 a b := by cases a <;> cases b <;> unfold triEdgeK1 <;> norm_num
lemma triEdgeK0_sum (a : Bool) : ∑ b : Bool, triEdgeK0 a b = 1 := by simp [triEdgeK0]
lemma triEdgeK1_sum (a : Bool) : ∑ b : Bool, triEdgeK1 a b = 1 := by cases a <;> simp [triEdgeK1]

/-- Build a `CrossScopeDistrictModel` on `triEdgeGraph` from `triEdgeP3` and any positive kernel `K(a, b)`. -/
noncomputable def mkTriEdgeCS (K : Bool → Bool → ℝ) (hKpos : ∀ a b, 0 < K a b) (hKsum : ∀ a, ∑ b : Bool, K a b = 1) :
    CrossScopeDistrictModel triEdgeGraph triEdgeDom where
  q S obs := triEdgePMarg S obs * (if (3 : Fin 4) ∈ S then K (obs 0) (obs 3) else 1)
  pos := fun S obs => by
    have hPpos : 0 < triEdgePMarg S obs := by
      unfold triEdgePMarg
      have hNN : ∀ a : Bool, 0 ≤ ∑ c : Bool, ∑ d : Bool,
          if ((0 : Fin 4) ∈ S → a = obs 0) ∧ ((1 : Fin 4) ∈ S → c = obs 1) ∧ ((2 : Fin 4) ∈ S → d = obs 2)
          then triEdgeP3 a c d else 0 := fun a =>
        Finset.sum_nonneg (fun c _ => Finset.sum_nonneg (fun d _ => by
          split_ifs
          · cases a <;> cases c <;> cases d <;> unfold triEdgeP3 <;> norm_num
          · exact le_refl 0))
      have hHit : 0 < ∑ c : Bool, ∑ d : Bool,
          if ((0 : Fin 4) ∈ S → obs 0 = obs 0) ∧ ((1 : Fin 4) ∈ S → c = obs 1) ∧ ((2 : Fin 4) ∈ S → d = obs 2)
          then triEdgeP3 (obs 0) c d else 0 := by
        refine Finset.sum_pos' (fun c _ => Finset.sum_nonneg (fun d _ => by
          split_ifs
          · cases obs 0 <;> cases c <;> cases d <;> unfold triEdgeP3 <;> norm_num
          · exact le_refl 0)) ⟨obs 1, Finset.mem_univ _, Finset.sum_pos' (fun d _ => by
          split_ifs
          · cases obs 0 <;> cases obs 1 <;> cases d <;> unfold triEdgeP3 <;> norm_num
          · exact le_refl 0) ⟨obs 2, Finset.mem_univ _, by
            simp only [implies_true, and_self, ↓reduceIte]
            cases obs 0 <;> cases obs 1 <;> cases obs 2 <;> unfold triEdgeP3 <;> norm_num⟩⟩
      exact Finset.sum_pos' (fun a _ => hNN a) ⟨obs 0, Finset.mem_univ _, hHit⟩
    refine mul_pos hPpos ?_
    split_ifs
    · exact hKpos _ _
    · norm_num
  districtFactor := fun P obs => by
    -- The c-components of `P` in `triEdgeGraph` are `{P ∩ {0,1,2}}` (if nonempty) and `{{3}}` (if `3 ∈ P`)!
    let T := P.erase 3
    have hT_sub : ∀ v ∈ T, v = 0 ∨ v = 1 ∨ v = 2 := by
      intro v hv; have hne := (Finset.mem_erase.mp hv).1; fin_cases v <;> simp_all
    have hCompT : ∀ v ∈ T, triEdgeGraph.ccompOf P v = T := by
      intro v hv
      have hvP : v ∈ P := Finset.mem_of_mem_erase hv
      ext w; rw [triEdgeGraph.mem_ccompOf_iff]
      constructor
      · rintro ⟨_, hp⟩
        refine Finset.mem_erase.mpr ⟨?_, ?_⟩
        · intro hw3; subst hw3
          have hStep : ∀ {x y : Fin 4}, Relation.ReflTransGen (triEdgeGraph.biAdjIn P) x y → x ≠ 3 → y ≠ 3 := by
            intro x y h; induction h with
            | refl => exact id
            | @tail a b _ hab ih =>
              intro hne3 heq; subst heq
              rcases hab.2.2 with ⟨u, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
                (fin_cases u <;> simp [triEdgeGraph] at h1 h2)
          exact hStep hp (Finset.mem_erase.mp hv).1 rfl
        · cases hp with
          | refl => exact hvP
          | tail _ hab => exact hab.2.1
      · intro hw
        have hwP : w ∈ P := Finset.mem_of_mem_erase hw
        refine ⟨hvP, ?_⟩
        by_cases hvw : v = w
        · subst hvw; exact Relation.ReflTransGen.refl
        · refine Relation.ReflTransGen.single ⟨hvP, hwP, ?_⟩
          rcases hT_sub v hv with rfl | rfl | rfl <;> rcases hT_sub w hw with rfl | rfl | rfl
          · exact absurd rfl hvw
          · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨2, Or.inr ⟨rfl, rfl⟩⟩
          · exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
          · exact absurd rfl hvw
          · exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨2, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨1, Or.inr ⟨rfl, rfl⟩⟩
          · exact absurd rfl hvw
    have hComp3 : (3 : Fin 4) ∈ P → triEdgeGraph.ccompOf P 3 = {3} := by
      intro h3P; ext w; rw [triEdgeGraph.mem_ccompOf_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hp⟩
        rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨b, hab, _⟩
        · rfl
        · exfalso
          rcases hab.2.2 with ⟨u, ⟨h1, _⟩ | ⟨_, h2⟩⟩
          · fin_cases u <;> simp [triEdgeGraph] at h1
          · fin_cases u <;> simp [triEdgeGraph] at h2
      · rintro rfl; exact ⟨h3P, Relation.ReflTransGen.refl⟩
    have hPMarg_T : triEdgePMarg T obs = triEdgePMarg P obs := by
      unfold triEdgePMarg; apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro d _
      have h0 : (0 : Fin 4) ∈ T ↔ (0 : Fin 4) ∈ P := by simp [T]
      have h1 : (1 : Fin 4) ∈ T ↔ (1 : Fin 4) ∈ P := by simp [T]
      have h2 : (2 : Fin 4) ∈ T ↔ (2 : Fin 4) ∈ P := by simp [T]
      exact if_congr (by rw [h0, h1, h2]) rfl rfl
    have hPMarg_3 : triEdgePMarg ({3} : Finset (Fin 4)) obs = 1 := by
      unfold triEdgePMarg
      simp only [Finset.mem_singleton, (by decide : (0 : Fin 4) ≠ 3), (by decide : (1 : Fin 4) ≠ 3),
        (by decide : (2 : Fin 4) ≠ 3), false_implies, and_self, ↓reduceIte, Fintype.sum_bool, triEdgeP3]
      norm_num
    by_cases h3P : (3 : Fin 4) ∈ P
    · by_cases hTE : T = ∅
      · have hPeq : P = {3} := by
          ext v; simp only [Finset.mem_singleton]
          constructor
          · intro hv; by_contra hne; have : v ∈ T := Finset.mem_erase.mpr ⟨hne, hv⟩; rw [hTE] at this; exact Finset.notMem_empty v this
          · rintro rfl; exact h3P
        have hC : triEdgeGraph.ccomps P = {{3}} := by
          ext K; simp only [SemiMarkovianGraph.ccomps, Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro ⟨v, hv, rfl⟩; rw [hPeq, Finset.mem_singleton] at hv; subst hv; exact hComp3 h3P
          · rintro rfl; exact ⟨3, h3P, hComp3 h3P⟩
        rw [hC, Finset.prod_singleton, hPeq]
      · rcases Finset.nonempty_iff_ne_empty.mpr hTE with ⟨v₀, hv₀⟩
        have hTne3 : T ≠ {3} := fun h => by
          have : (3 : Fin 4) ∈ T := h ▸ Finset.mem_singleton_self 3
          exact (Finset.mem_erase.mp this).1 rfl
        have hC : triEdgeGraph.ccomps P = {T, {3}} := by
          ext K; simp only [SemiMarkovianGraph.ccomps, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨v, hv, rfl⟩
            by_cases hv3 : v = 3
            · subst hv3; exact Or.inr (hComp3 h3P)
            · exact Or.inl (hCompT v (Finset.mem_erase.mpr ⟨hv3, hv⟩))
          · rintro (rfl | rfl)
            · exact ⟨v₀, Finset.mem_of_mem_erase hv₀, hCompT v₀ hv₀⟩
            · exact ⟨3, h3P, hComp3 h3P⟩
        have h3notT : (3 : Fin 4) ∉ T := Finset.notMem_erase 3 P
        rw [hC, Finset.prod_pair hTne3, hPMarg_T, hPMarg_3]
        simp only [h3P, h3notT, Finset.mem_singleton, ↓reduceIte, mul_one, one_mul]
    · by_cases hTE : T = ∅
      · have hPE : P = ∅ := by
          ext v; simp only [Finset.notMem_empty, iff_false]
          intro hv
          have hne : v ≠ 3 := fun h => h3P (h ▸ hv)
          have : v ∈ T := Finset.mem_erase.mpr ⟨hne, hv⟩
          rw [hTE] at this; exact Finset.notMem_empty v this
        have hC : triEdgeGraph.ccomps P = ∅ := by rw [hPE]; ext K; simp [SemiMarkovianGraph.ccomps]
        rw [hC, Finset.prod_empty, hPE]
        unfold triEdgePMarg
        simp only [Finset.notMem_empty, false_implies, and_self, ↓reduceIte, Fintype.sum_bool, triEdgeP3]
        norm_num
      · rcases Finset.nonempty_iff_ne_empty.mpr hTE with ⟨v₀, hv₀⟩
        have hTeqP : T = P := Finset.erase_eq_of_notMem h3P
        have hC : triEdgeGraph.ccomps P = {P} := by
          ext K; simp only [SemiMarkovianGraph.ccomps, Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro ⟨v, hv, rfl⟩; exact (hCompT v (hTeqP.symm ▸ hv)).trans hTeqP
          · rintro rfl; exact ⟨v₀, Finset.mem_of_mem_erase hv₀, (hCompT v₀ hv₀).trans hTeqP⟩
        rw [hC, Finset.prod_singleton]
  ancMarginal := fun {P B} hBP hAnc obs => by
    -- Helper 1: 1-bit Boolean marginalization lemma for `R ⊆ P`.
    have hBit : ∀ (R : Finset (Fin 4)) (v : Fin 4), (v ∈ R → v ∈ P) → ∀ (x₀ x' : Bool) (val : ℝ),
        (∑ x : Bool, if (v ∉ R → x = x₀) ∧ (v ∈ P → x' = x) then val else 0) =
        if v ∈ P \ R → x' = x₀ then val else 0 := by
      intro R v hv x₀ x' val
      by_cases hvR : v ∈ R
      · have hvP : v ∈ P := hv hvR
        have hnot : v ∉ P \ R := by simp [hvR]
        simp only [hvR, not_true_eq_false, false_implies, true_and, hvP, true_implies, hnot]
        rw [Finset.sum_eq_single x']
        · simp
        · intro x _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hiff : v ∈ P \ R ↔ v ∈ P := by simp [hvR]
        simp only [hvR, not_false_eq_true, true_implies, hiff]
        rw [Finset.sum_eq_single x₀]
        · by_cases hvP : v ∈ P <;> simp [hvP]
        · intro x _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    -- Helper 2: `e4 : Bool^4 ≃ ObsAssign triEdgeDom`.
    let e4 : (Bool × Bool × Bool × Bool) ≃ ObsAssign triEdgeDom :=
      { toFun := fun ⟨a, c, d, b⟩ v => match v with | 0 => a | 1 => c | 2 => d | 3 => b
        invFun := fun o => (o 0, o 1, o 2, o 3)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun o => by funext v; fin_cases v <;> rfl }
    -- Helper 3: marginalizing `triEdgePMarg P` over any `R ⊆ P` with `3 ∉ R` yields `triEdgePMarg (P \ R)`.
    have hTriSum : ∀ (R : Finset (Fin 4)), R ⊆ P → (3 : Fin 4) ∉ R →
        (∑ o ∈ Finset.univ.filter (fun o : ObsAssign triEdgeDom => AgreeOn (Finset.univ \ R) o obs),
          triEdgePMarg P o) = triEdgePMarg (P \ R) obs := by
      intro R hRP h3R
      rw [Finset.sum_filter, ← Equiv.sum_comp e4, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hBfix : ∀ a c d : Bool,
          (∑ b : Bool, if AgreeOn (Finset.univ \ R) (e4 (a, c, d, b)) obs then triEdgePMarg P (e4 (a, c, d, b)) else 0) =
          if ((0 : Fin 4) ∉ R → a = obs 0) ∧ ((1 : Fin 4) ∉ R → c = obs 1) ∧ ((2 : Fin 4) ∉ R → d = obs 2)
          then triEdgePMarg P (e4 (a, c, d, obs 3)) else 0 := by
        intro a c d
        rw [Finset.sum_eq_single (obs 3)]
        · have hAg : AgreeOn (Finset.univ \ R) (e4 (a, c, d, obs 3)) obs ↔
              (((0 : Fin 4) ∉ R → a = obs 0) ∧ ((1 : Fin 4) ∉ R → c = obs 1) ∧ ((2 : Fin 4) ∉ R → d = obs 2)) := by
            unfold AgreeOn
            constructor
            · intro h; refine ⟨fun h0 => h 0 (by simp [h0]), fun h1 => h 1 (by simp [h1]), fun h2 => h 2 (by simp [h2])⟩
            · rintro ⟨h0, h1, h2⟩ v hv
              have hnv := (Finset.mem_sdiff.mp hv).2
              fin_cases v
              · exact h0 hnv
              · exact h1 hnv
              · exact h2 hnv
              · rfl
          simp only [hAg]
        · intro b _ hne
          have hNAg : ¬ AgreeOn (Finset.univ \ R) (e4 (a, c, d, b)) obs := fun h =>
            hne (h 3 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ 3, h3R⟩))
          simp [hNAg]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hBfix]
      unfold triEdgePMarg
      have hPull : ∀ a c d : Bool,
          (if ((0 : Fin 4) ∉ R → a = obs 0) ∧ ((1 : Fin 4) ∉ R → c = obs 1) ∧ ((2 : Fin 4) ∉ R → d = obs 2) then
            ∑ a' : Bool, ∑ c' : Bool, ∑ d' : Bool,
              if ((0 : Fin 4) ∈ P → a' = a) ∧ ((1 : Fin 4) ∈ P → c' = c) ∧ ((2 : Fin 4) ∈ P → d' = d)
              then triEdgeP3 a' c' d' else 0
          else 0) =
          ∑ a' : Bool, ∑ c' : Bool, ∑ d' : Bool,
            if ((0 : Fin 4) ∉ R → a = obs 0) ∧ ((0 : Fin 4) ∈ P → a' = a) then
              if ((1 : Fin 4) ∉ R → c = obs 1) ∧ ((1 : Fin 4) ∈ P → c' = c) then
                if ((2 : Fin 4) ∉ R → d = obs 2) ∧ ((2 : Fin 4) ∈ P → d' = d) then
                  triEdgeP3 a' c' d'
                else 0
              else 0
            else 0 := by
        intro a c d
        by_cases h012 : ((0 : Fin 4) ∉ R → a = obs 0) ∧ ((1 : Fin 4) ∉ R → c = obs 1) ∧ ((2 : Fin 4) ∉ R → d = obs 2)
        · simp only [eq_true h012, ↓reduceIte]
          apply Finset.sum_congr rfl; intro a' _
          apply Finset.sum_congr rfl; intro c' _
          apply Finset.sum_congr rfl; intro d' _
          by_cases ha : (0 : Fin 4) ∈ P → a' = a <;>
          by_cases hc : (1 : Fin 4) ∈ P → c' = c <;>
          by_cases hd : (2 : Fin 4) ∈ P → d' = d
          · simp only [eq_true (⟨ha, hc, hd⟩ : ((0 : Fin 4) ∈ P → a' = a) ∧ ((1 : Fin 4) ∈ P → c' = c) ∧ ((2 : Fin 4) ∈ P → d' = d)),
              eq_true (⟨h012.1, ha⟩ : ((0 : Fin 4) ∉ R → a = obs 0) ∧ ((0 : Fin 4) ∈ P → a' = a)),
              eq_true (⟨h012.2.1, hc⟩ : ((1 : Fin 4) ∉ R → c = obs 1) ∧ ((1 : Fin 4) ∈ P → c' = c)),
              eq_true (⟨h012.2.2, hd⟩ : ((2 : Fin 4) ∉ R → d = obs 2) ∧ ((2 : Fin 4) ∈ P → d' = d)), ↓reduceIte]
          · simp only [eq_false (fun h : ((0 : Fin 4) ∈ P → a' = a) ∧ ((1 : Fin 4) ∈ P → c' = c) ∧ ((2 : Fin 4) ∈ P → d' = d) => hd h.2.2),
              eq_true (⟨h012.1, ha⟩ : ((0 : Fin 4) ∉ R → a = obs 0) ∧ ((0 : Fin 4) ∈ P → a' = a)),
              eq_true (⟨h012.2.1, hc⟩ : ((1 : Fin 4) ∉ R → c = obs 1) ∧ ((1 : Fin 4) ∈ P → c' = c)),
              eq_false (fun h : ((2 : Fin 4) ∉ R → d = obs 2) ∧ ((2 : Fin 4) ∈ P → d' = d) => hd h.2), ↓reduceIte]
          · simp only [eq_false (fun h : ((0 : Fin 4) ∈ P → a' = a) ∧ ((1 : Fin 4) ∈ P → c' = c) ∧ ((2 : Fin 4) ∈ P → d' = d) => hc h.2.1),
              eq_true (⟨h012.1, ha⟩ : ((0 : Fin 4) ∉ R → a = obs 0) ∧ ((0 : Fin 4) ∈ P → a' = a)),
              eq_false (fun h : ((1 : Fin 4) ∉ R → c = obs 1) ∧ ((1 : Fin 4) ∈ P → c' = c) => hc h.2), ↓reduceIte]
          · simp only [eq_false (fun h : ((0 : Fin 4) ∈ P → a' = a) ∧ ((1 : Fin 4) ∈ P → c' = c) ∧ ((2 : Fin 4) ∈ P → d' = d) => hc h.2.1),
              eq_true (⟨h012.1, ha⟩ : ((0 : Fin 4) ∉ R → a = obs 0) ∧ ((0 : Fin 4) ∈ P → a' = a)),
              eq_false (fun h : ((1 : Fin 4) ∉ R → c = obs 1) ∧ ((1 : Fin 4) ∈ P → c' = c) => hc h.2), ↓reduceIte]
          · simp only [eq_false (fun h : ((0 : Fin 4) ∈ P → a' = a) ∧ ((1 : Fin 4) ∈ P → c' = c) ∧ ((2 : Fin 4) ∈ P → d' = d) => ha h.1),
              eq_false (fun h : ((0 : Fin 4) ∉ R → a = obs 0) ∧ ((0 : Fin 4) ∈ P → a' = a) => ha h.2), ↓reduceIte]
          · simp only [eq_false (fun h : ((0 : Fin 4) ∈ P → a' = a) ∧ ((1 : Fin 4) ∈ P → c' = c) ∧ ((2 : Fin 4) ∈ P → d' = d) => ha h.1),
              eq_false (fun h : ((0 : Fin 4) ∉ R → a = obs 0) ∧ ((0 : Fin 4) ∈ P → a' = a) => ha h.2), ↓reduceIte]
          · simp only [eq_false (fun h : ((0 : Fin 4) ∈ P → a' = a) ∧ ((1 : Fin 4) ∈ P → c' = c) ∧ ((2 : Fin 4) ∈ P → d' = d) => ha h.1),
              eq_false (fun h : ((0 : Fin 4) ∉ R → a = obs 0) ∧ ((0 : Fin 4) ∈ P → a' = a) => ha h.2), ↓reduceIte]
          · simp only [eq_false (fun h : ((0 : Fin 4) ∈ P → a' = a) ∧ ((1 : Fin 4) ∈ P → c' = c) ∧ ((2 : Fin 4) ∈ P → d' = d) => ha h.1),
              eq_false (fun h : ((0 : Fin 4) ∉ R → a = obs 0) ∧ ((0 : Fin 4) ∈ P → a' = a) => ha h.2), ↓reduceIte]
        · simp only [eq_false h012, ↓reduceIte]
          symm; apply Finset.sum_eq_zero; intro a' _
          apply Finset.sum_eq_zero; intro c' _
          apply Finset.sum_eq_zero; intro d' _
          by_cases h0 : (0 : Fin 4) ∉ R → a = obs 0
          · by_cases h1 : (1 : Fin 4) ∉ R → c = obs 1
            · have h2 : ¬ ((2 : Fin 4) ∉ R → d = obs 2) := fun h2 => h012 ⟨h0, h1, h2⟩
              simp only [eq_false (fun h : ((2 : Fin 4) ∉ R → d = obs 2) ∧ ((2 : Fin 4) ∈ P → d' = d) => h2 h.1),
                ↓reduceIte, ite_self]
            · simp only [eq_false (fun h : ((1 : Fin 4) ∉ R → c = obs 1) ∧ ((1 : Fin 4) ∈ P → c' = c) => h1 h.1),
                ↓reduceIte, ite_self]
          · simp only [eq_false (fun h : ((0 : Fin 4) ∉ R → a = obs 0) ∧ ((0 : Fin 4) ∈ P → a' = a) => h0 h.1),
              ↓reduceIte]
      simp_rw [e4, Equiv.coe_fn_mk, hPull]
      -- Pull `∑ a', ∑ c', ∑ d'` outside `∑ a, ∑ c, ∑ d`:
      -- First swap `a'` outside `d`, `c`, `a`:
      conv_lhs => arg 2; ext a; arg 2; ext c; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a' _
      -- Swap `c'` outside `d`, `c`, `a`:
      conv_lhs => arg 2; ext a; arg 2; ext c; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c' _
      -- Swap `d'` outside `d`, `c`, `a`:
      conv_lhs => arg 2; ext a; arg 2; ext c; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d' _
      -- Apply `hBit` successively on `d`, then `c`, then `a`!
      have hd : ∀ a c : Bool,
          (∑ d : Bool,
            if ((0 : Fin 4) ∉ R → a = obs 0) ∧ ((0 : Fin 4) ∈ P → a' = a) then
              if ((1 : Fin 4) ∉ R → c = obs 1) ∧ ((1 : Fin 4) ∈ P → c' = c) then
                if ((2 : Fin 4) ∉ R → d = obs 2) ∧ ((2 : Fin 4) ∈ P → d' = d) then
                  triEdgeP3 a' c' d'
                else 0
              else 0
            else 0) =
          if ((0 : Fin 4) ∉ R → a = obs 0) ∧ ((0 : Fin 4) ∈ P → a' = a) then
            if ((1 : Fin 4) ∉ R → c = obs 1) ∧ ((1 : Fin 4) ∈ P → c' = c) then
              if (2 : Fin 4) ∈ P \ R → d' = obs 2 then triEdgeP3 a' c' d' else 0
            else 0
          else 0 := by
        intro a c
        by_cases h0 : ((0 : Fin 4) ∉ R → a = obs 0) ∧ ((0 : Fin 4) ∈ P → a' = a)
        · by_cases h1 : ((1 : Fin 4) ∉ R → c = obs 1) ∧ ((1 : Fin 4) ∈ P → c' = c)
          · simp only [eq_true h0, eq_true h1, ↓reduceIte]
            exact hBit R 2 (fun h => hRP h) (obs 2) d' (triEdgeP3 a' c' d')
          · simp only [eq_true h0, eq_false h1, ↓reduceIte, Finset.sum_const_zero]
        · simp only [eq_false h0, ↓reduceIte, Finset.sum_const_zero]
      simp_rw [hd]
      have hc : ∀ a : Bool,
          (∑ c : Bool,
            if ((0 : Fin 4) ∉ R → a = obs 0) ∧ ((0 : Fin 4) ∈ P → a' = a) then
              if ((1 : Fin 4) ∉ R → c = obs 1) ∧ ((1 : Fin 4) ∈ P → c' = c) then
                if (2 : Fin 4) ∈ P \ R → d' = obs 2 then triEdgeP3 a' c' d' else 0
              else 0
            else 0) =
          if ((0 : Fin 4) ∉ R → a = obs 0) ∧ ((0 : Fin 4) ∈ P → a' = a) then
            if (1 : Fin 4) ∈ P \ R → c' = obs 1 then
              if (2 : Fin 4) ∈ P \ R → d' = obs 2 then triEdgeP3 a' c' d' else 0
            else 0
          else 0 := by
        intro a
        by_cases h0 : ((0 : Fin 4) ∉ R → a = obs 0) ∧ ((0 : Fin 4) ∈ P → a' = a)
        · simp only [eq_true h0, ↓reduceIte]
          exact hBit R 1 (fun h => hRP h) (obs 1) c' _
        · simp only [eq_false h0, ↓reduceIte, Finset.sum_const_zero]
      simp_rw [hc]
      rw [hBit R 0 (fun h => hRP h) (obs 0) a' _]
      by_cases h1 : (0 : Fin 4) ∈ P \ R → a' = obs 0 <;>
      by_cases h2 : (1 : Fin 4) ∈ P \ R → c' = obs 1 <;>
      by_cases h3 : (2 : Fin 4) ∈ P \ R → d' = obs 2
      · simp only [eq_true h1, eq_true h2, eq_true h3, and_self, ↓reduceIte]
      · simp only [eq_true h1, eq_true h2, eq_false h3, and_false, ↓reduceIte]
      · simp only [eq_true h1, eq_false h2, false_and, and_false, ↓reduceIte]
      · simp only [eq_true h1, eq_false h2, false_and, and_false, ↓reduceIte]
      · simp only [eq_false h1, false_and, ↓reduceIte]
      · simp only [eq_false h1, false_and, ↓reduceIte]
      · simp only [eq_false h1, false_and, ↓reduceIte]
      · simp only [eq_false h1, false_and, ↓reduceIte]
    -- Now split on `3 ∈ P` and `3 ∈ B`!
    unfold sumOverSet
    have hPdiff : P \ (P \ B) = B := Finset.sdiff_sdiff_eq_self hBP
    by_cases h3P : (3 : Fin 4) ∈ P
    · by_cases h3B : (3 : Fin 4) ∈ B
      · -- Case `3 ∈ B ⊆ P`: both `3 ∉ P \ B` and `0 ∉ P \ B` (by `hAnc`)!
        have h3notR : (3 : Fin 4) ∉ P \ B := by simp [h3B]
        have h0notR : (0 : Fin 4) ∉ P \ B := by
          intro h0R
          have h0P := (Finset.mem_sdiff.mp h0R).1
          have h0B : (0 : Fin 4) ∈ B := by
            rw [← hAnc]
            exact triEdgeGraph.mem_ancIn_iff.mpr ⟨3, Finset.mem_inter.mpr ⟨h3B, h3P⟩, h0P,
              Relation.ReflTransGen.single ⟨h0P, h3P, ⟨rfl, rfl⟩⟩⟩
          exact (Finset.mem_sdiff.mp h0R).2 h0B
        have hConst : ∀ o ∈ Finset.univ.filter (fun o : ObsAssign triEdgeDom => AgreeOn (Finset.univ \ (P \ B)) o obs),
            triEdgePMarg P o * (if (3 : Fin 4) ∈ P then K (o 0) (o 3) else 1) =
            triEdgePMarg P o * K (obs 0) (obs 3) := by
          intro o ho
          have hAg := (Finset.mem_filter.mp ho).2
          have ho0 : o 0 = obs 0 := hAg 0 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ 0, h0notR⟩)
          have ho3 : o 3 = obs 3 := hAg 3 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ 3, h3notR⟩)
          simp only [h3P, ↓reduceIte, ho0, ho3]
        simp only [h3B, ↓reduceIte]
        rw [Finset.sum_congr rfl hConst, ← Finset.sum_mul,
            hTriSum (P \ B) Finset.sdiff_subset h3notR, hPdiff]
      · -- Case `3 ∈ P` and `3 ∉ B`: `3 ∈ P \ B`; sum `K (o 0) (o 3)` over `o 3 : Bool` first!
        have h3R : (3 : Fin 4) ∈ P \ B := Finset.mem_sdiff.mpr ⟨h3P, h3B⟩
        let R' : Finset (Fin 4) := (P \ B).erase 3
        have h3notR' : (3 : Fin 4) ∉ R' := Finset.notMem_erase 3 _
        have hR'sub : R' ⊆ P := Finset.Subset.trans (Finset.erase_subset _ _) Finset.sdiff_subset
        have hPR' : P \ R' = insert 3 B := by
          ext v; simp only [R', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
          by_cases hv3 : v = 3
          · subst hv3; simp [h3P]
          · by_cases hvB : v ∈ B
            · simp [hv3, hvB, hBP hvB]
            · simp [hv3, hvB]
        have hPMarg_ins : triEdgePMarg (insert 3 B) obs = triEdgePMarg B obs := by
          unfold triEdgePMarg; apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro d _
          have h0 : (0 : Fin 4) ∈ insert 3 B ↔ (0 : Fin 4) ∈ B := by simp
          have h1 : (1 : Fin 4) ∈ insert 3 B ↔ (1 : Fin 4) ∈ B := by simp
          have h2 : (2 : Fin 4) ∈ insert 3 B ↔ (2 : Fin 4) ∈ B := by simp
          exact if_congr (by rw [h0, h1, h2]) rfl rfl
        simp only [h3P, h3B, ↓reduceIte, mul_one]
        rw [Finset.sum_filter, ← Equiv.sum_comp e4, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        have hSumB : ∀ a c d : Bool,
            (∑ b : Bool, if AgreeOn (Finset.univ \ (P \ B)) (e4 (a, c, d, b)) obs then
                triEdgePMarg P (e4 (a, c, d, b)) * K (e4 (a, c, d, b) 0) (e4 (a, c, d, b) 3)
              else 0) =
            ∑ b : Bool, if AgreeOn (Finset.univ \ R') (e4 (a, c, d, b)) obs then
              triEdgePMarg P (e4 (a, c, d, b)) else 0 := by
          intro a c d
          have hAgPB : ∀ b : Bool, AgreeOn (Finset.univ \ (P \ B)) (e4 (a, c, d, b)) obs ↔
              (((0 : Fin 4) ∉ R' → a = obs 0) ∧ ((1 : Fin 4) ∉ R' → c = obs 1) ∧ ((2 : Fin 4) ∉ R' → d = obs 2)) := by
            intro b; unfold AgreeOn
            constructor
            · intro h
              refine ⟨fun h0 => h 0 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ 0, fun hp => h0 (Finset.mem_erase.mpr ⟨by decide, hp⟩)⟩),
                      fun h1 => h 1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ 1, fun hp => h1 (Finset.mem_erase.mpr ⟨by decide, hp⟩)⟩),
                      fun h2 => h 2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ 2, fun hp => h2 (Finset.mem_erase.mpr ⟨by decide, hp⟩)⟩)⟩
            · rintro ⟨h0, h1, h2⟩ v hv
              have hnv := (Finset.mem_sdiff.mp hv).2
              fin_cases v
              · exact h0 (fun hp => hnv (Finset.mem_of_mem_erase hp))
              · exact h1 (fun hp => hnv (Finset.mem_of_mem_erase hp))
              · exact h2 (fun hp => hnv (Finset.mem_of_mem_erase hp))
              · exact absurd h3R hnv
          have hPMarg_indep : ∀ b : Bool, triEdgePMarg P (e4 (a, c, d, b)) = triEdgePMarg P (e4 (a, c, d, obs 3)) :=
            fun _ => rfl
          have hLHS : (∑ b : Bool, if AgreeOn (Finset.univ \ (P \ B)) (e4 (a, c, d, b)) obs then
                triEdgePMarg P (e4 (a, c, d, b)) * K (e4 (a, c, d, b) 0) (e4 (a, c, d, b) 3)
              else 0) =
              if ((0 : Fin 4) ∉ R' → a = obs 0) ∧ ((1 : Fin 4) ∉ R' → c = obs 1) ∧ ((2 : Fin 4) ∉ R' → d = obs 2)
              then triEdgePMarg P (e4 (a, c, d, obs 3)) else 0 := by
            simp_rw [hAgPB, hPMarg_indep]
            split_ifs
            · simp only [e4, Equiv.coe_fn_mk]
              rw [← Finset.mul_sum, hKsum a, mul_one]
            · simp
          have hRHS : (∑ b : Bool, if AgreeOn (Finset.univ \ R') (e4 (a, c, d, b)) obs then
                triEdgePMarg P (e4 (a, c, d, b)) else 0) =
              if ((0 : Fin 4) ∉ R' → a = obs 0) ∧ ((1 : Fin 4) ∉ R' → c = obs 1) ∧ ((2 : Fin 4) ∉ R' → d = obs 2)
              then triEdgePMarg P (e4 (a, c, d, obs 3)) else 0 := by
            rw [Finset.sum_eq_single (obs 3)]
            · have hAg : AgreeOn (Finset.univ \ R') (e4 (a, c, d, obs 3)) obs ↔
                  (((0 : Fin 4) ∉ R' → a = obs 0) ∧ ((1 : Fin 4) ∉ R' → c = obs 1) ∧ ((2 : Fin 4) ∉ R' → d = obs 2)) := by
                unfold AgreeOn
                constructor
                · intro h; refine ⟨fun h0 => h 0 (by simp [h0]), fun h1 => h 1 (by simp [h1]), fun h2 => h 2 (by simp [h2])⟩
                · rintro ⟨h0, h1, h2⟩ v hv
                  have hnv := (Finset.mem_sdiff.mp hv).2
                  fin_cases v
                  · exact h0 hnv
                  · exact h1 hnv
                  · exact h2 hnv
                  · rfl
              simp only [hAg]
            · intro b _ hne
              have hNAg : ¬ AgreeOn (Finset.univ \ R') (e4 (a, c, d, b)) obs := fun h =>
                hne (h 3 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ 3, h3notR'⟩))
              simp [hNAg]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hLHS, hRHS]
        simp_rw [hSumB]
        have hBack := hTriSum R' hR'sub h3notR'
        rw [Finset.sum_filter, ← Equiv.sum_comp e4, Fintype.sum_prod_type] at hBack
        simp_rw [Fintype.sum_prod_type] at hBack
        rw [hBack, hPR', hPMarg_ins]
    · -- Case `3 ∉ P`: `3 ∉ B` and `3 ∉ P \ B`!
      have h3B : (3 : Fin 4) ∉ B := fun h => h3P (hBP h)
      have h3notR : (3 : Fin 4) ∉ P \ B := fun h => h3P (Finset.mem_sdiff.mp h).1
      simp only [h3P, h3B, ↓reduceIte, mul_one]
      rw [hTriSum (P \ B) Finset.sdiff_subset h3notR, hPdiff]

lemma mkTriEdgeCS_isParentLocal (K : Bool → Bool → ℝ) (hKpos : ∀ a b, 0 < K a b) (hKsum : ∀ a, ∑ b : Bool, K a b = 1) :
    IsParentLocal (mkTriEdgeCS K hKpos hKsum) := by
  intro P obs₁ obs₂ hAg
  change triEdgePMarg P obs₁ * (if (3 : Fin 4) ∈ P then K (obs₁ 0) (obs₁ 3) else 1) =
    triEdgePMarg P obs₂ * (if (3 : Fin 4) ∈ P then K (obs₂ 0) (obs₂ 3) else 1)
  have hTri : triEdgePMarg P obs₁ = triEdgePMarg P obs₂ := by
    unfold triEdgePMarg
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    have h0 : ((0 : Fin 4) ∈ P → a = obs₁ 0) ↔ ((0 : Fin 4) ∈ P → a = obs₂ 0) :=
      ⟨fun h hP => (h hP).trans (hAg 0 (Finset.mem_union_left _ hP)),
       fun h hP => (h hP).trans (hAg 0 (Finset.mem_union_left _ hP)).symm⟩
    have h1 : ((1 : Fin 4) ∈ P → c = obs₁ 1) ↔ ((1 : Fin 4) ∈ P → c = obs₂ 1) :=
      ⟨fun h hP => (h hP).trans (hAg 1 (Finset.mem_union_left _ hP)),
       fun h hP => (h hP).trans (hAg 1 (Finset.mem_union_left _ hP)).symm⟩
    have h2 : ((2 : Fin 4) ∈ P → d = obs₁ 2) ↔ ((2 : Fin 4) ∈ P → d = obs₂ 2) :=
      ⟨fun h hP => (h hP).trans (hAg 2 (Finset.mem_union_left _ hP)),
       fun h hP => (h hP).trans (hAg 2 (Finset.mem_union_left _ hP)).symm⟩
    exact if_congr (by rw [h0, h1, h2]) rfl rfl
  rw [hTri]; congr 1
  by_cases h3P : (3 : Fin 4) ∈ P
  · simp only [h3P, ↓reduceIte]
    have ho3 : obs₁ 3 = obs₂ 3 := hAg 3 (Finset.mem_union_left _ h3P)
    have h0pa : (0 : Fin 4) ∈ TCGluingAndDepolarizingLift.paSet triEdgeGraph P := by
      simp only [TCGluingAndDepolarizingLift.paSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨3, h3P, ⟨rfl, rfl⟩⟩
    have ho0 : obs₁ 0 = obs₂ 0 := hAg 0 (Finset.mem_union_right _ h0pa)
    rw [ho0, ho3]
  · simp [h3P]

noncomputable def triEdgeM0 : CrossScopeDistrictModel triEdgeGraph triEdgeDom :=
  mkTriEdgeCS triEdgeK0 triEdgeK0_pos triEdgeK0_sum

noncomputable def triEdgeM1 : CrossScopeDistrictModel triEdgeGraph triEdgeDom :=
  mkTriEdgeCS triEdgeK1 triEdgeK1_pos triEdgeK1_sum

lemma triEdgeM0_isParentLocal : IsParentLocal triEdgeM0 :=
  mkTriEdgeCS_isParentLocal triEdgeK0 triEdgeK0_pos triEdgeK0_sum

lemma triEdgeM1_isParentLocal : IsParentLocal triEdgeM1 :=
  mkTriEdgeCS_isParentLocal triEdgeK1 triEdgeK1_pos triEdgeK1_sum

/-- Independent-triangle positive SEM on `triEdgeGraph` matching `P(A=1) = 11/16`, `P(C=1) = P(D=1) = 1/2`,
and mechanism `K(A, B)` for `B | A`. -/
noncomputable def mkTriEdgeIndepSEM (K : Bool → Bool → ℝ) (hKpos : ∀ a b, 0 < K a b) (hKsum : ∀ a, ∑ b : Bool, K a b = 1) :
    CausalModel triEdgeGraph triEdgeDom where
  DomU _ := PUnit
  finU _ := inferInstance
  decU _ := inferInstance
  nonemptyU _ := ⟨PUnit.unit⟩
  pU _ _ := 1
  pU_nonneg _ _ := zero_le_one
  pU_sum_one _ := by simp
  pV v obs _ := match v with
    | 0 => if (obs 0 : Bool) then (11 / 16 : ℝ) else (5 / 16 : ℝ)
    | 1 => (1 / 2 : ℝ)
    | 2 => (1 / 2 : ℝ)
    | 3 => K (obs 0) (obs 3)
  pV_nonneg v obs _ := by
    fin_cases v
    · dsimp only; cases (obs 0 : Bool) <;> norm_num
    · norm_num
    · norm_num
    · exact le_of_lt (hKpos _ _)
  pV_local v obs₁ obs₂ _ _ hv hpa _ := by
    fin_cases v
    · change obs₁ 0 = obs₂ 0 at hv; dsimp only; rw [hv]
    · rfl
    · rfl
    · have h0 : obs₁ 0 = obs₂ 0 := hpa 0 ⟨rfl, rfl⟩
      change obs₁ 3 = obs₂ 3 at hv; dsimp only; rw [hv, h0]
  pV_sum_one v obs _ := by
    fin_cases v
    · change ∑ val : Bool, (if Function.update obs 0 val 0 then (11 / 16 : ℝ) else (5 / 16 : ℝ)) = 1
      have h0 : ∀ val : Bool, Function.update obs 0 val 0 = val := fun val => Function.update_self 0 val obs
      simp_rw [h0]; norm_num
    · change ∑ _ : Bool, (1 / 2 : ℝ) = 1; norm_num
    · change ∑ _ : Bool, (1 / 2 : ℝ) = 1; norm_num
    · change ∑ val : Bool, K (Function.update obs 3 val 0) (Function.update obs 3 val 3) = 1
      have h0 : ∀ b : Bool, Function.update obs 3 b 0 = obs 0 := fun b =>
        Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3) b obs
      have h3 : ∀ b : Bool, Function.update obs 3 b 3 = b := fun b => Function.update_self 3 b obs
      simp_rw [h0, h3]
      exact hKsum (obs 0)

lemma mkTriEdgeIndepSEM_isPositive (K : Bool → Bool → ℝ) (hKpos : ∀ a b, 0 < K a b) (hKsum : ∀ a, ∑ b : Bool, K a b = 1) :
    (mkTriEdgeIndepSEM K hKpos hKsum).IsPositive := by
  intro obs
  unfold CausalModel.Pobs CausalModel.Q
  simp only [mkTriEdgeIndepSEM, Finset.prod_const_one, mul_one]
  refine Finset.sum_pos' (fun _ _ => Finset.prod_nonneg (fun v _ => by
    fin_cases v
    · dsimp only; cases (obs 0 : Bool) <;> norm_num
    · norm_num
    · norm_num
    · exact le_of_lt (hKpos _ _))) ⟨fun _ => PUnit.unit, Finset.mem_univ _, Finset.prod_pos (fun v _ => by
    fin_cases v
    · dsimp only; cases (obs 0 : Bool) <;> norm_num
    · norm_num
    · norm_num
    · exact hKpos _ _)⟩

/-- The premise set `{P(A, C, D), P(B)}` on `triEdgeGraph`. -/
def triEdgePrem : Finset (Finset (Fin 4) × Finset (Fin 4)) :=
  {({0, 1, 2}, ∅), ({3}, ∅)}

/-- All-`true` observation assignment on `triEdgeDom`. -/
def triEdgeObsTrue : ObsAssign triEdgeDom := fun _ => true

/-- Update coordinate `0` of an `ObsAssign triEdgeDom` to `a : Bool`. -/
def triEdgeUpdate0 (obs : ObsAssign triEdgeDom) (a : Bool) : ObsAssign triEdgeDom :=
  fun v => match v with | 0 => a | 1 => obs 1 | 2 => obs 2 | 3 => obs 3

/-- Helper: for any `M : CrossScopeDistrictModel triEdgeGraph triEdgeDom`:
1. `csQuery M {3} {0} obs = M.q {3} obs`, and
2. `csQuery M {3} ∅ obs = ∑ a : Bool, M.q {0, 3} (triEdgeUpdate0 obs a)`. -/
private lemma triEdge_csQuery_formulas (M : CrossScopeDistrictModel triEdgeGraph triEdgeDom)
    (obs : ObsAssign triEdgeDom) :
    csQuery M {3} {0} obs = M.q {3} obs ∧
    csQuery M {3} ∅ obs = ∑ a : Bool, M.q {0, 3} (triEdgeUpdate0 obs a) := by
  constructor
  · have hP : (Finset.univ \ ({0} : Finset (Fin 4))) = ({1, 2, 3} : Finset (Fin 4)) := by decide
    have hAnc : triEdgeGraph.ancIn ({1, 2, 3} : Finset (Fin 4)) {3} = {3} := by
      apply Finset.Subset.antisymm
      · intro u hu
        rcases triEdgeGraph.mem_ancIn_iff.mp hu with ⟨w, hw, _, hpath⟩
        have hw3 : w = 3 := Finset.mem_singleton.mp (Finset.mem_inter.mp hw).1
        rcases Relation.ReflTransGen.cases_tail hpath with rfl | ⟨x, _, hxw⟩
        · exact Finset.mem_singleton.mpr hw3
        · exfalso
          have hx0 : x = 0 := hxw.2.2.1
          have hxIn : x ∈ ({1, 2, 3} : Finset (Fin 4)) := hxw.1
          rw [hx0] at hxIn; revert hxIn; decide
      · exact triEdgeGraph.subset_ancIn (by decide)
    unfold csQuery
    rw [hP]
    exact M.ancMarginal (by decide : ({3} : Finset (Fin 4)) ⊆ {1, 2, 3}) hAnc obs
  · -- First marginalize `Finset.univ \ {0, 3} = {1, 2}` using `M.ancMarginal`, then sum over `0`!
    have hAnc : triEdgeGraph.ancIn (Finset.univ : Finset (Fin 4)) {0, 3} = {0, 3} := by
      apply Finset.Subset.antisymm
      · intro u hu
        rcases triEdgeGraph.mem_ancIn_iff.mp hu with ⟨w, hw, _, hpath⟩
        rcases Relation.ReflTransGen.cases_head hpath with rfl | ⟨x, hux, _⟩
        · exact (Finset.mem_inter.mp hw).1
        · rw [hux.2.2.1]; decide
      · exact triEdgeGraph.subset_ancIn (Finset.subset_univ _)
    have hSplit : (Finset.univ : Finset (Fin 4)) \ ({3} : Finset (Fin 4)) =
        ({0} : Finset (Fin 4)) ∪ (Finset.univ \ ({0, 3} : Finset (Fin 4))) := by decide
    have hDisj : Disjoint ({0} : Finset (Fin 4)) (Finset.univ \ ({0, 3} : Finset (Fin 4))) := by decide
    unfold csQuery
    rw [Finset.sdiff_empty, hSplit]
    -- Split `sumOverSet ({0} ∪ {1, 2})` via `sumOverSet_comm`!
    have hIter : sumOverSet (({0} : Finset (Fin 4)) ∪ (Finset.univ \ ({0, 3} : Finset (Fin 4)))) (M.q Finset.univ) obs =
        sumOverSet ({0} : Finset (Fin 4)) (fun o => sumOverSet (Finset.univ \ ({0, 3} : Finset (Fin 4))) (M.q Finset.univ) o) obs := by
      unfold sumOverSet
      let e : (Σ o1 : { o : ObsAssign triEdgeDom // AgreeOn (Finset.univ \ ({0} : Finset (Fin 4))) o obs },
          { o2 : ObsAssign triEdgeDom // AgreeOn (Finset.univ \ (Finset.univ \ ({0, 3} : Finset (Fin 4)))) o2 o1.1 }) ≃
          { o : ObsAssign triEdgeDom // AgreeOn (Finset.univ \ (({0} : Finset (Fin 4)) ∪ (Finset.univ \ ({0, 3} : Finset (Fin 4))))) o obs } :=
        { toFun := fun p => ⟨p.2.1, fun v hv => by
            have hnv : v ∉ ({0} : Finset (Fin 4)) ∪ (Finset.univ \ ({0, 3} : Finset (Fin 4))) := (Finset.mem_sdiff.mp hv).2
            have h1 : v ∉ ({0} : Finset (Fin 4)) := fun h => hnv (Finset.mem_union_left _ h)
            have h2 : v ∉ Finset.univ \ ({0, 3} : Finset (Fin 4)) := fun h => hnv (Finset.mem_union_right _ h)
            exact (p.2.2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, h2⟩)).trans
              (p.1.2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, h1⟩))⟩
          invFun := fun o =>
            let o1 : ObsAssign triEdgeDom := fun v => if v = 0 then o.1 v else obs v
            ⟨⟨o1, fun v hv => by
                have hne : v ≠ 0 := by intro h; subst h; exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_singleton_self 0)
                dsimp only [o1]; simp [hne]⟩,
             ⟨o.1, fun v hv => by
                have hv03 : v ∈ ({0, 3} : Finset (Fin 4)) := by
                  by_contra h; exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, h⟩)
                dsimp only [o1]
                by_cases hv0 : v = 0
                · simp [hv0]
                · have hv3 : v = 3 := by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hv03
                    exact hv03.resolve_left hv0
                  subst hv3
                  simp only [hv0, ↓reduceIte]
                  exact o.2 3 (by decide)⟩⟩
          left_inv := fun ⟨⟨o1, ho1⟩, ⟨o2, ho2⟩⟩ => by
            ext v
            · dsimp only
              by_cases hv0 : v = 0
              · subst hv0; simp [ho2 0 (by decide)]
              · simp [hv0, ho1 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simp [hv0]⟩)]
            · rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [sum_filter_eq_sum_subtype, sum_filter_eq_sum_subtype, ← Equiv.sum_comp e, Fintype.sum_sigma]
      apply Finset.sum_congr rfl; intro o1 _
      rw [sum_filter_eq_sum_subtype]; rfl
    rw [hIter]
    have hIn : ∀ obs' : ObsAssign triEdgeDom,
        sumOverSet (Finset.univ \ ({0, 3} : Finset (Fin 4))) (M.q Finset.univ) obs' =
        M.q {0, 3} obs' := fun obs' => M.ancMarginal (Finset.subset_univ _) hAnc obs'
    simp_rw [hIn]
    unfold sumOverSet
    let e0 : Bool ≃ {o : ObsAssign triEdgeDom // AgreeOn (Finset.univ \ ({0} : Finset (Fin 4))) o obs} :=
      { toFun := fun a => ⟨triEdgeUpdate0 obs a, fun v hv => by
          have hne : v ≠ 0 := by intro h; subst h; exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_singleton_self 0)
          fin_cases v
          · exact absurd rfl hne
          · rfl
          · rfl
          · rfl⟩
        invFun := fun o => o.1 0
        left_inv := fun _ => rfl
        right_inv := fun ⟨o, ho⟩ => Subtype.ext (by
          funext v; fin_cases v
          · rfl
          · exact (ho 1 (by decide)).symm
          · exact (ho 2 (by decide)).symm
          · exact (ho 3 (by decide)).symm) }
    rw [sum_filter_eq_sum_subtype, ← Equiv.sum_comp e0]
    rfl

/-- **HEADLINE THEOREM 3D (`triEdge_fullDepol_breaks_but_partialDepol_and_SEM_separate`):**
On the binary 4-node ADMG `A ↔ C ↔ D ↔ A, A → B` with non-upward-closed premises
`{P(A, C, D), P(B)}` and target `P(B | do(A))`:
1. `(triEdgeM0, triEdgeM1)` is a matched `CrossScopeDistrictModel` twin separating `P(B=1 | do(A=1))`
   (`1/2 ≠ 37/64`) whose shared triangle law violates the SEM Finner bound by `-113/4096 < 0`;
2. full all-vertex `depolModel` breaks agreement on `P(B=1)` at EVERY `λ ∈ (0, 1)` with exact gap
   `3 λ (λ - 1) / 64`;
3. selective sink-only `partialDepolModel` (`L = {B}`) preserves BOTH premises for ALL `λ ∈ [0, 1]`
   and target separation (`5 λ / 64`) for ALL `λ ∈ (0, 1]`;
4. an explicit positive independent-triangle SEM twin refutes `PGIdentifiableOn` on `{P(A,C,D), P(B)}`. -/
theorem triEdge_fullDepol_breaks_but_partialDepol_and_SEM_separate :
    ((∀ p ∈ triEdgePrem, ∀ obs, csQuery triEdgeM0 p.1 p.2 obs = csQuery triEdgeM1 p.1 p.2 obs) ∧
     csQuery triEdgeM0 {3} {0} triEdgeObsTrue = 1 / 2 ∧
     csQuery triEdgeM1 {3} {0} triEdgeObsTrue = 37 / 64 ∧
     ((∑ c : Bool, ∑ d : Bool, triEdgeP3 true c d) *
      (∑ a : Bool, ∑ d : Bool, triEdgeP3 a true d) *
      (∑ a : Bool, ∑ c : Bool, triEdgeP3 a c true) - (triEdgeP3 true true true) ^ 2 = -113 / 4096)) ∧
    (∀ (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1),
      csQuery (depolModel triEdgeM1 triEdgeM1_isParentLocal lam h0 h1) {3} ∅ triEdgeObsTrue -
      csQuery (depolModel triEdgeM0 triEdgeM0_isParentLocal lam h0 h1) {3} ∅ triEdgeObsTrue =
      3 * lam * (lam - 1) / 64) ∧
    (∀ (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1),
      (∀ p ∈ triEdgePrem, ∀ obs,
        csQuery (partialDepolModel triEdgeM0 triEdgeM0_isParentLocal ({3} : Finset (Fin 4)) lam h0 h1) p.1 p.2 obs =
        csQuery (partialDepolModel triEdgeM1 triEdgeM1_isParentLocal ({3} : Finset (Fin 4)) lam h0 h1) p.1 p.2 obs) ∧
      csQuery (partialDepolModel triEdgeM1 triEdgeM1_isParentLocal ({3} : Finset (Fin 4)) lam h0 h1) {3} {0} triEdgeObsTrue -
      csQuery (partialDepolModel triEdgeM0 triEdgeM0_isParentLocal ({3} : Finset (Fin 4)) lam h0 h1) {3} {0} triEdgeObsTrue =
      5 * lam / 64) ∧
    ¬ PGIdentifiableOn triEdgeGraph triEdgeDom triEdgePrem {3} {0} := by
  have hPMarg_0_val : ∀ (S : Finset (Fin 4)), (0 : Fin 4) ∈ S → (1 : Fin 4) ∉ S → (2 : Fin 4) ∉ S →
      ∀ (obs : ObsAssign triEdgeDom),
      triEdgePMarg S obs = if (obs 0 : Bool) then (11 / 16 : ℝ) else (5 / 16 : ℝ) := by
    intro S h0 h1 h2 obs
    unfold triEdgePMarg
    simp only [h0, h1, h2, true_implies, false_implies, and_true]
    cases (obs 0 : Bool) <;> (simp [triEdgeP3]; norm_num)
  have hPremEq : ∀ p ∈ triEdgePrem, ∀ obs, csQuery triEdgeM0 p.1 p.2 obs = csQuery triEdgeM1 p.1 p.2 obs := by
    intro p hp obs
    simp only [triEdgePrem, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · -- Premise 1: `({0, 1, 2}, ∅)`: marginalize `{3}` using `ancMarginal`!
      have hAnc : triEdgeGraph.ancIn (Finset.univ : Finset (Fin 4)) {0, 1, 2} = {0, 1, 2} := by
        apply Finset.Subset.antisymm
        · intro u hu
          rcases triEdgeGraph.mem_ancIn_iff.mp hu with ⟨w, hw, _, hpath⟩
          rcases Relation.ReflTransGen.cases_head hpath with rfl | ⟨x, hux, _⟩
          · exact (Finset.mem_inter.mp hw).1
          · rw [hux.2.2.1]; decide
        · exact triEdgeGraph.subset_ancIn (Finset.subset_univ _)
      unfold csQuery
      dsimp only
      rw [Finset.sdiff_empty,
          triEdgeM0.ancMarginal (Finset.subset_univ _) hAnc obs,
          triEdgeM1.ancMarginal (Finset.subset_univ _) hAnc obs]
      change triEdgePMarg {0, 1, 2} obs * (if (3 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) then _ else 1) =
        triEdgePMarg {0, 1, 2} obs * (if (3 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) then _ else 1)
      simp
    · -- Premise 2: `({3}, ∅)`: use `triEdge_csQuery_formulas.2`!
      dsimp only
      rw [(triEdge_csQuery_formulas triEdgeM0 obs).2, (triEdge_csQuery_formulas triEdgeM1 obs).2]
      have h03 : ∀ (K : Bool → Bool → ℝ) (hKpos : ∀ a b, 0 < K a b) (hKsum : ∀ a, ∑ b : Bool, K a b = 1),
          (∑ a : Bool, (mkTriEdgeCS K hKpos hKsum).q {0, 3} (triEdgeUpdate0 obs a)) =
          (11 / 16 : ℝ) * K true (obs 3) + (5 / 16 : ℝ) * K false (obs 3) := by
        intro K hKpos hKsum
        have hT : ∀ a : Bool, (mkTriEdgeCS K hKpos hKsum).q {0, 3} (triEdgeUpdate0 obs a) =
            (if a then (11 / 16 : ℝ) else (5 / 16 : ℝ)) * K a (obs 3) := by
          intro a
          have h3 : (3 : Fin 4) ∈ ({0, 3} : Finset (Fin 4)) := by decide
          change triEdgePMarg {0, 3} (triEdgeUpdate0 obs a) *
            (if (3 : Fin 4) ∈ ({0, 3} : Finset (Fin 4)) then K a (obs 3) else 1) = _
          rw [hPMarg_0_val {0, 3} (by decide) (by decide) (by decide) (triEdgeUpdate0 obs a)]
          simp only [triEdgeUpdate0, h3, ↓reduceIte]
          cases a <;> rfl
        simp_rw [hT]
        simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      unfold triEdgeM0 triEdgeM1
      rw [h03 triEdgeK0 triEdgeK0_pos triEdgeK0_sum, h03 triEdgeK1 triEdgeK1_pos triEdgeK1_sum]
      cases (obs 3 : Bool) <;> simp [triEdgeK0, triEdgeK1] <;> norm_num
  have hQ0 : csQuery triEdgeM0 {3} {0} triEdgeObsTrue = 1 / 2 := by
    rw [(triEdge_csQuery_formulas triEdgeM0 triEdgeObsTrue).1]
    change triEdgePMarg {3} triEdgeObsTrue * (if (3 : Fin 4) ∈ ({3} : Finset (Fin 4)) then triEdgeK0 true true else 1) = 1 / 2
    have hP1 : triEdgePMarg {3} triEdgeObsTrue = 1 := by unfold triEdgePMarg; simp [triEdgeP3]; norm_num
    rw [hP1]; simp [triEdgeK0]
  have hQ1 : csQuery triEdgeM1 {3} {0} triEdgeObsTrue = 37 / 64 := by
    rw [(triEdge_csQuery_formulas triEdgeM1 triEdgeObsTrue).1]
    change triEdgePMarg {3} triEdgeObsTrue * (if (3 : Fin 4) ∈ ({3} : Finset (Fin 4)) then triEdgeK1 true true else 1) = 37 / 64
    have hP1 : triEdgePMarg {3} triEdgeObsTrue = 1 := by unfold triEdgePMarg; simp [triEdgeP3]; norm_num
    rw [hP1]; simp [triEdgeK1]
  refine ⟨⟨hPremEq, hQ0, hQ1, ?_⟩, ?_, ?_, ?_⟩
  · -- (1d) Negative Finner slack `-113/4096`
    simp [triEdgeP3]; norm_num
  · -- (2) Full all-vertex `depolModel` breaks `P(B=1)` by `3 * lam * (lam - 1) / 64`!
    intro lam h0 h1
    rw [(triEdge_csQuery_formulas (depolModel triEdgeM1 triEdgeM1_isParentLocal lam h0 h1) triEdgeObsTrue).2,
        (triEdge_csQuery_formulas (depolModel triEdgeM0 triEdgeM0_isParentLocal lam h0 h1) triEdgeObsTrue).2]
    have hPow : ({0, 3} : Finset (Fin 4)).powerset = {∅, {0}, {3}, {0, 3}} := by decide
    have hEvalDepol : ∀ (K : Bool → Bool → ℝ) (hKpos : ∀ a b, 0 < K a b) (hKsum : ∀ a, ∑ b : Bool, K a b = 1),
        (∑ a : Bool, depolQ (mkTriEdgeCS K hKpos hKsum) lam {0, 3} (triEdgeUpdate0 triEdgeObsTrue a)) =
        (1 - lam) ^ 2 * (1 / 2) + lam * (1 - lam) * (1 / 2) +
        lam * (1 - lam) * (1 / 2) * (K true true + K false true) +
        lam ^ 2 * ((11 / 16 : ℝ) * K true true + (5 / 16 : ℝ) * K false true) := by
      intro K hKpos hKsum
      have hTerm : ∀ a : Bool,
          depolQ (mkTriEdgeCS K hKpos hKsum) lam {0, 3} (triEdgeUpdate0 triEdgeObsTrue a) =
          (1 - lam) ^ 2 * (1 / 4) +
          lam * (1 - lam) * (1 / 2) * (if a then (11 / 16 : ℝ) else (5 / 16 : ℝ)) +
          lam * (1 - lam) * (1 / 2) * K a true +
          lam ^ 2 * ((if a then (11 / 16 : ℝ) else (5 / 16 : ℝ)) * K a true) := by
        intro a
        unfold depolQ
        rw [hPow, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
        have hCard0 : (∅ : Finset (Fin 4)).card = 0 := by decide
        have hCard0d : (({0, 3} : Finset (Fin 4)) \ ∅).card = 2 := by decide
        have hCard1 : ({0} : Finset (Fin 4)).card = 1 := by decide
        have hCard1d : (({0, 3} : Finset (Fin 4)) \ {0}).card = 1 := by decide
        have hCard2 : ({3} : Finset (Fin 4)).card = 1 := by decide
        have hCard2d : (({0, 3} : Finset (Fin 4)) \ {3}).card = 1 := by decide
        have hCard3 : ({0, 3} : Finset (Fin 4)).card = 2 := by decide
        have hCard3d : (({0, 3} : Finset (Fin 4)) \ {0, 3}).card = 0 := by decide
        have hUW0 : unifWeight triEdgeDom (({0, 3} : Finset (Fin 4)) \ ∅) = 1 / 4 := by
          have : ({0, 3} : Finset (Fin 4)) \ ∅ = {0, 3} := by decide
          rw [this]; unfold unifWeight; rw [Finset.prod_pair (by decide : (0 : Fin 4) ≠ 3)]; simp [triEdgeDom]; norm_num
        have hUW1 : unifWeight triEdgeDom (({0, 3} : Finset (Fin 4)) \ {0}) = 1 / 2 := by
          have : ({0, 3} : Finset (Fin 4)) \ {0} = {3} := by decide
          rw [this]; unfold unifWeight; rw [Finset.prod_singleton]; simp [triEdgeDom]
        have hUW2 : unifWeight triEdgeDom (({0, 3} : Finset (Fin 4)) \ {3}) = 1 / 2 := by
          have : ({0, 3} : Finset (Fin 4)) \ {3} = {0} := by decide
          rw [this]; unfold unifWeight; rw [Finset.prod_singleton]; simp [triEdgeDom]
        have hUW3 : unifWeight triEdgeDom (({0, 3} : Finset (Fin 4)) \ {0, 3}) = 1 := by
          have : ({0, 3} : Finset (Fin 4)) \ {0, 3} = ∅ := by decide
          rw [this]; unfold unifWeight; simp
        have hqE : (mkTriEdgeCS K hKpos hKsum).q ∅ (triEdgeUpdate0 triEdgeObsTrue a) = 1 := by
          change triEdgePMarg ∅ _ * (if (3 : Fin 4) ∈ (∅ : Finset (Fin 4)) then _ else 1) = 1
          unfold triEdgePMarg; simp [triEdgeP3]; norm_num
        have hq0 : (mkTriEdgeCS K hKpos hKsum).q {0} (triEdgeUpdate0 triEdgeObsTrue a) =
            if a then (11 / 16 : ℝ) else (5 / 16 : ℝ) := by
          have h30 : (3 : Fin 4) ∉ ({0} : Finset (Fin 4)) := by decide
          change triEdgePMarg {0} _ * (if (3 : Fin 4) ∈ ({0} : Finset (Fin 4)) then _ else 1) = _
          rw [hPMarg_0_val {0} (by decide) (by decide) (by decide)]; simp only [triEdgeUpdate0, h30, ↓reduceIte, mul_one]; cases a <;> rfl
        have hq3 : (mkTriEdgeCS K hKpos hKsum).q {3} (triEdgeUpdate0 triEdgeObsTrue a) = K a true := by
          change triEdgePMarg {3} _ * (if (3 : Fin 4) ∈ ({3} : Finset (Fin 4)) then K a true else 1) = _
          have hP1 : triEdgePMarg {3} (triEdgeUpdate0 triEdgeObsTrue a) = 1 := by
            unfold triEdgePMarg; simp [triEdgeP3]; norm_num
          simp [hP1]
        have hq03 : (mkTriEdgeCS K hKpos hKsum).q {0, 3} (triEdgeUpdate0 triEdgeObsTrue a) =
            (if a then (11 / 16 : ℝ) else (5 / 16 : ℝ)) * K a true := by
          have h3 : (3 : Fin 4) ∈ ({0, 3} : Finset (Fin 4)) := by decide
          change triEdgePMarg {0, 3} _ * (if (3 : Fin 4) ∈ ({0, 3} : Finset (Fin 4)) then K a true else 1) = _
          rw [hPMarg_0_val {0, 3} (by decide) (by decide) (by decide)]; simp only [triEdgeUpdate0, h3, ↓reduceIte]; cases a <;> rfl
        rw [hCard0, hCard0d, hCard1, hCard1d, hCard2, hCard2d, hCard3, hCard3d,
            hUW0, hUW1, hUW2, hUW3, hqE, hq0, hq3, hq03]
        ring
      simp_rw [hTerm]
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      ring
    change (∑ a : Bool, depolQ triEdgeM1 lam {0, 3} (triEdgeUpdate0 triEdgeObsTrue a)) -
      (∑ a : Bool, depolQ triEdgeM0 lam {0, 3} (triEdgeUpdate0 triEdgeObsTrue a)) =
      3 * lam * (lam - 1) / 64
    unfold triEdgeM0 triEdgeM1
    rw [hEvalDepol triEdgeK1 triEdgeK1_pos triEdgeK1_sum,
        hEvalDepol triEdgeK0 triEdgeK0_pos triEdgeK0_sum]
    unfold triEdgeK0 triEdgeK1
    norm_num; ring
  · -- (3) Selective sink-only `partialDepolModel` (`L = {3}`) preserves BOTH premises AND separates target by `5 * lam / 64`!
    intro lam h0 h1
    constructor
    · intro p hp obs
      have hDisj : Disjoint p.1 p.2 := by
        simp only [triEdgePrem, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> exact Finset.disjoint_empty_right _
      have hNoAnc : NoStrictAncIn triEdgeGraph ({3} : Finset (Fin 4)) p.1 p.2 := by
        intro u hu _ w _ hdir
        rw [Finset.mem_singleton] at hu; rw [hu] at hdir
        exact absurd hdir.1 (by decide)
      exact partialDepolModel_preserves_query_of_noStrictAnc
        triEdgeM0 triEdgeM1 triEdgeM0_isParentLocal triEdgeM1_isParentLocal
        ({3} : Finset (Fin 4)) p.1 p.2 hDisj hNoAnc lam h0 h1 (hPremEq p hp) obs
    · rw [(triEdge_csQuery_formulas (partialDepolModel triEdgeM1 triEdgeM1_isParentLocal ({3} : Finset (Fin 4)) lam h0 h1) triEdgeObsTrue).1,
          (triEdge_csQuery_formulas (partialDepolModel triEdgeM0 triEdgeM0_isParentLocal ({3} : Finset (Fin 4)) lam h0 h1) triEdgeObsTrue).1]
      have hPD3 : ∀ (K : Bool → Bool → ℝ) (hKpos : ∀ a b, 0 < K a b) (hKsum : ∀ a, ∑ b : Bool, K a b = 1),
          partialDepolQ (mkTriEdgeCS K hKpos hKsum) ({3} : Finset (Fin 4)) lam {3} triEdgeObsTrue =
          (1 - lam) * (1 / 2) + lam * K true true := by
        intro K hKpos hKsum
        unfold partialDepolQ
        have hInter : ({3} : Finset (Fin 4)) ∩ {3} = {3} := by decide
        have hPow3 : ({3} : Finset (Fin 4)).powerset = {∅, {3}} := by decide
        rw [hInter, hPow3, Finset.sum_pair (by decide : (∅ : Finset (Fin 4)) ≠ {3})]
        have hS1 : ({3} : Finset (Fin 4)) \ ∅ = {3} := by decide
        have hS2 : ({3} : Finset (Fin 4)) \ {3} = ∅ := by decide
        have hUW : unifWeight triEdgeDom ({3} : Finset (Fin 4)) = 1 / 2 := by
          unfold unifWeight; rw [Finset.prod_singleton]; simp [triEdgeDom]
        have hUWE : unifWeight triEdgeDom (∅ : Finset (Fin 4)) = 1 := by unfold unifWeight; simp
        have hqE : (mkTriEdgeCS K hKpos hKsum).q ∅ triEdgeObsTrue = 1 := by
          change triEdgePMarg ∅ _ * (if (3 : Fin 4) ∈ (∅ : Finset (Fin 4)) then _ else 1) = 1
          unfold triEdgePMarg; simp [triEdgeP3]; norm_num
        have hq3 : (mkTriEdgeCS K hKpos hKsum).q {3} triEdgeObsTrue = K true true := by
          change triEdgePMarg {3} _ * (if (3 : Fin 4) ∈ ({3} : Finset (Fin 4)) then K true true else 1) = _
          have hP1 : triEdgePMarg {3} triEdgeObsTrue = 1 := by unfold triEdgePMarg; simp [triEdgeP3]; norm_num
          simp [hP1]
        rw [hS1, hS2, Finset.empty_union, Finset.empty_union, hUW, hUWE, hqE, hq3]
        simp
      change partialDepolQ triEdgeM1 ({3} : Finset (Fin 4)) lam {3} triEdgeObsTrue -
        partialDepolQ triEdgeM0 ({3} : Finset (Fin 4)) lam {3} triEdgeObsTrue = 5 * lam / 64
      unfold triEdgeM0 triEdgeM1
      rw [hPD3 triEdgeK1 triEdgeK1_pos triEdgeK1_sum, hPD3 triEdgeK0 triEdgeK0_pos triEdgeK0_sum]
      unfold triEdgeK0 triEdgeK1
      norm_num; ring
  · -- (4) Explicit positive independent-triangle SEM twin refutes `PGIdentifiableOn`!
    intro hID
    let S0 := mkTriEdgeIndepSEM triEdgeK0 triEdgeK0_pos triEdgeK0_sum
    let S1 := mkTriEdgeIndepSEM triEdgeK1 triEdgeK1_pos triEdgeK1_sum
    let e4 : (Bool × Bool × Bool × Bool) ≃ ObsAssign triEdgeDom :=
      { toFun := fun ⟨a, c, d, b⟩ v => match v with | 0 => a | 1 => c | 2 => d | 3 => b
        invFun := fun o => (o 0, o 1, o 2, o 3)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun o => by funext v; fin_cases v <;> rfl }
    have hQ_SEM : ∀ (K : Bool → Bool → ℝ) (hKpos : ∀ a b, 0 < K a b) (hKsum : ∀ a, ∑ b : Bool, K a b = 1)
        (S : Finset (Fin 4)) (obs : ObsAssign triEdgeDom),
        (mkTriEdgeIndepSEM K hKpos hKsum).Q S obs =
        (if (0 : Fin 4) ∈ S then (if (obs 0 : Bool) then (11 / 16 : ℝ) else (5 / 16 : ℝ)) else 1) *
        (if (1 : Fin 4) ∈ S then (1 / 2 : ℝ) else 1) *
        (if (2 : Fin 4) ∈ S then (1 / 2 : ℝ) else 1) *
        (if (3 : Fin 4) ∈ S then K (obs 0) (obs 3) else 1) := by
      intro K hKpos hKsum S obs
      unfold CausalModel.Q
      dsimp only [mkTriEdgeIndepSEM]
      rw [Finset.sum_eq_single (fun _ => PUnit.unit)]
      · simp only [Finset.prod_const_one, mul_one]
        have hUS : S = Finset.univ ∩ S := (Finset.univ_inter S).symm
        conv_lhs => rw [hUS]
        rw [← Finset.prod_ite_mem Finset.univ S, Fin.prod_univ_four]
      · intro f _ hne; exfalso; exact hne (funext (fun _ => rfl))
      · intro h; exact absurd (Finset.mem_univ _) h
    have hQXY_ACD : ∀ obs, S0.QXY {0, 1, 2} ∅ obs = S1.QXY {0, 1, 2} ∅ obs := by
      intro obs
      unfold CausalModel.QXY
      rw [Finset.union_empty, Finset.sdiff_empty]
      let upd3 : Bool → ObsAssign triEdgeDom := fun b v => match v with | 0 => obs 0 | 1 => obs 1 | 2 => obs 2 | 3 => b
      let eB : Bool ≃ {o : ObsAssign triEdgeDom // AgreeOn ({0, 1, 2} : Finset (Fin 4)) o obs} :=
        { toFun := fun b => ⟨upd3 b, fun v hv => by
            fin_cases v
            · rfl
            · rfl
            · rfl
            · exact absurd hv (by decide)⟩
          invFun := fun o => o.1 3
          left_inv := fun _ => rfl
          right_inv := fun ⟨o, ho⟩ => Subtype.ext (by
            funext v; fin_cases v
            · exact (ho 0 (by decide)).symm
            · exact (ho 1 (by decide)).symm
            · exact (ho 2 (by decide)).symm
            · rfl) }
      rw [sum_filter_eq_sum_subtype, sum_filter_eq_sum_subtype, ← Equiv.sum_comp eB, ← Equiv.sum_comp eB]
      dsimp only [S0, S1]
      simp_rw [hQ_SEM]
      simp only [Finset.mem_univ, ↓reduceIte, eB, Equiv.coe_fn_mk, upd3]
      have hSum : ∀ a : Bool,
          (∑ x : Bool, (if a = true then (11 / 16 : ℝ) else (5 / 16 : ℝ)) * (1 / 2) * (1 / 2) * triEdgeK0 a x) =
          ∑ x : Bool, (if a = true then (11 / 16 : ℝ) else (5 / 16 : ℝ)) * (1 / 2) * (1 / 2) * triEdgeK1 a x := by
        intro a; cases a <;> simp [triEdgeK0, triEdgeK1] <;> norm_num
      exact hSum (obs 0)
    have hQXY_B : ∀ obs, S0.QXY {3} ∅ obs = S1.QXY {3} ∅ obs := by
      intro obs
      unfold CausalModel.QXY
      rw [Finset.union_empty, Finset.sdiff_empty]
      rw [Finset.sum_filter, ← Equiv.sum_comp e4, Fintype.sum_prod_type,
          Finset.sum_filter, ← Equiv.sum_comp e4, Fintype.sum_prod_type]
      dsimp only [S0, S1]
      simp_rw [Fintype.sum_prod_type, hQ_SEM]
      have hAg : ∀ a c d b : Bool, AgreeOn ({3} : Finset (Fin 4)) (e4 (a, c, d, b)) obs ↔ b = obs 3 := by
        intro a c d b; unfold AgreeOn; constructor
        · intro h; exact h 3 (Finset.mem_singleton_self 3)
        · intro hb v hv; rw [Finset.mem_singleton.mp hv]; exact hb
      simp_rw [hAg]
      simp only [Finset.mem_univ, ↓reduceIte, e4, Equiv.coe_fn_mk]
      cases (obs 3 : Bool) <;> simp [triEdgeK0, triEdgeK1] <;> norm_num
    have hEqTarget := hID S0 S1 (mkTriEdgeIndepSEM_isPositive triEdgeK0 triEdgeK0_pos triEdgeK0_sum)
      (mkTriEdgeIndepSEM_isPositive triEdgeK1 triEdgeK1_pos triEdgeK1_sum)
      (fun p hp obs => by
        simp only [triEdgePrem, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact hQXY_ACD obs
        · exact hQXY_B obs) triEdgeObsTrue
    -- Evaluate `S0.QXY {3} {0} triEdgeObsTrue = 1/2` vs `S1.QXY {3} {0} triEdgeObsTrue = 37/64`!
    unfold CausalModel.QXY at hEqTarget
    rw [Finset.sum_filter, ← Equiv.sum_comp e4, Fintype.sum_prod_type,
        Finset.sum_filter, ← Equiv.sum_comp e4, Fintype.sum_prod_type] at hEqTarget
    dsimp only [S0, S1] at hEqTarget
    simp_rw [Fintype.sum_prod_type, hQ_SEM] at hEqTarget
    have hAg03 : ∀ a c d b : Bool, AgreeOn (({3} : Finset (Fin 4)) ∪ {0}) (e4 (a, c, d, b)) triEdgeObsTrue ↔
        (a = true ∧ b = true) := by
      intro a c d b; unfold AgreeOn; constructor
      · intro h; exact ⟨h 0 (by decide), h 3 (by decide)⟩
      · rintro ⟨ha, hb⟩ v hv
        have : v = 3 ∨ v = 0 := by simpa using hv
        rcases this with rfl | rfl <;> assumption
    have hM0 : (0 : Fin 4) ∉ (Finset.univ \ ({0} : Finset (Fin 4))) := by decide
    have hM1 : (1 : Fin 4) ∈ (Finset.univ \ ({0} : Finset (Fin 4))) := by decide
    have hM2 : (2 : Fin 4) ∈ (Finset.univ \ ({0} : Finset (Fin 4))) := by decide
    have hM3 : (3 : Fin 4) ∈ (Finset.univ \ ({0} : Finset (Fin 4))) := by decide
    simp_rw [hAg03] at hEqTarget
    simp only [hM0, hM1, hM2, hM3, ↓reduceIte, e4, Equiv.coe_fn_mk] at hEqTarget
    simp [triEdgeK0, triEdgeK1] at hEqTarget
    norm_num at hEqTarget

end SelectivePartialDepolarization

/-! ==========================================================================
## Part 4 — Rank-Free Diamond Residual Reductions (`99aacc86` & `k = 11 {3,7,10}`)
========================================================================== -/

section RankFreeDiamondResiduals

/-- **HEADLINE THEOREM 4A (`f99aacc86_wire2_residual_eq`):**
For **ANY** `SplitBoxTwin 5 F5_99aacc86` (arbitrary core dimension, arbitrary anchor rank) and
**ANY** 34-block projection `c : tw.A₂ → tw.A₁ → ℝ` onto `A₃₄ = span_a (a₃ ⊗ a₄)` that fixes the
common root `K` (such a `c` exists for EVERY `SplitBoxTwin` via any linear projection `Q` onto
`A₃₄`), let `dQ b := ∑_a c b a * (a₃ ⊗ a₄)` and `dB b := b₃ ⊗ b₄`. Then:
1. the exact target discrepancy `T₁ - T₂` reduces unconditionally to the single wire-2 ghost
   residual `∑_b p₂(b) * eval99Ghost2 tw tw.W₂ b (dQ b - dB b)`, AND
2. replacing the wire-2 ghost `u_{2,b}` by the core vector `b₂` makes the same sum vanish
   identically (`= 0`)! -/
theorem f99aacc86_wire2_residual_eq (tw : SplitBoxTwin 5 F5_99aacc86)
    (c : tw.A₂ → tw.A₁ → ℝ)
    (hQRoot : ∀ y : (∀ i : Fin 5, tw.I i),
      (∑ b : tw.A₂, tw.p₂ b * (tw.B₂Core 0 b (y 0) * tw.B₂Core 1 b (y 1) * tw.B₂Core 2 b (y 2)) *
        (∑ a : tw.A₁, c b a * (tw.B₁Core 3 a (y 3) * tw.B₁Core 4 a (y 4)))) =
      (∑ b : tw.A₂, tw.p₂ b * ∏ i : Fin 5, tw.B₂Core i b (y i))) :
    let dQ : tw.A₂ → tw.I 3 → tw.I 4 → ℝ :=
      fun b y3 y4 => ∑ a : tw.A₁, c b a * (tw.B₁Core 3 a y3 * tw.B₁Core 4 a y4)
    let dB : tw.A₂ → tw.I 3 → tw.I 4 → ℝ :=
      fun b y3 y4 => tw.B₂Core 3 b y3 * tw.B₂Core 4 b y4
    ((∑ y : (∀ i : Fin 5, tw.I i),
        (∑ a : tw.A₁, tw.p₁ a * ∏ i : Fin 5, tw.B₁Core i a (y i)) * tw.W₁ (fun i => Sum.inl (y i))) -
     (∑ y : (∀ i : Fin 5, tw.I i),
        (∑ b : tw.A₂, tw.p₂ b * ∏ i : Fin 5, tw.B₂Core i b (y i)) * tw.W₂ (fun i => Sum.inl (y i))) =
     ∑ b : tw.A₂, tw.p₂ b * eval99Ghost2 tw tw.W₂ b (fun y3 y4 => dQ b y3 y4 - dB b y3 y4)) ∧
    (∑ b : tw.A₂, tw.p₂ b * eval99Core tw tw.W₂ b (fun y3 y4 => dQ b y3 y4 - dB b y3 y4)) = 0 := by
  intro dQ dB
  let e5 : (tw.I 0 × tw.I 1 × tw.I 2 × tw.I 3 × tw.I 4) ≃ (∀ i : Fin 5, tw.I i) :=
    { toFun := fun p i => match i with
        | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | 3 => p.2.2.2.1 | 4 => p.2.2.2.2
      invFun := fun y => (y 0, y 1, y 2, y 3, y 4)
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun y => by funext i; fin_cases i <;> rfl }
  have hSumCore : ∀ (W : (∀ i : Fin 5, tw.I i ⊕ tw.A₂ ⊕ tw.A₁) → ℝ)
      (D : tw.A₂ → tw.I 3 → tw.I 4 → ℝ),
      (∑ y : (∀ i : Fin 5, tw.I i),
        (∑ b : tw.A₂, tw.p₂ b * (tw.B₂Core 0 b (y 0) * tw.B₂Core 1 b (y 1) * tw.B₂Core 2 b (y 2)) *
          D b (y 3) (y 4)) * W (fun i => Sum.inl (y i))) =
      ∑ b : tw.A₂, tw.p₂ b * eval99Core tw W b (D b) := by
    intro W D
    rw [← Equiv.sum_comp e5, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Finset.sum_mul]
    conv_lhs => arg 2; ext y0; arg 2; ext y1; arg 2; ext y2; arg 2; ext y3; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext y0; arg 2; ext y1; arg 2; ext y2; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext y0; arg 2; ext y1; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext y0; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    unfold eval99Core
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y0 _
    apply Finset.sum_congr rfl; intro y1 _
    apply Finset.sum_congr rfl; intro y2 _
    apply Finset.sum_congr rfl; intro y3 _
    apply Finset.sum_congr rfl; intro y4 _
    dsimp only [e5, Equiv.coe_fn_mk]
    calc tw.p₂ b * (tw.B₂Core 0 b y0 * tw.B₂Core 1 b y1 * tw.B₂Core 2 b y2) * D b y3 y4 *
           W (fun i => Sum.inl (e5 (y0, y1, y2, y3, y4) i))
        = tw.p₂ b * (tw.B₂Core 0 b y0 * tw.B₂Core 1 b y1 * tw.B₂Core 2 b y2 * D b y3 y4 *
           W (fun i => Sum.inl (e5 (y0, y1, y2, y3, y4) i))) := by ring
      _ = _ := by congr 1; congr 1; apply congrArg W; funext i; fin_cases i <;> rfl
  have hProd5 : ∀ (b : tw.A₂) (y : ∀ i : Fin 5, tw.I i),
      tw.p₂ b * ∏ i : Fin 5, tw.B₂Core i b (y i) =
      tw.p₂ b * (tw.B₂Core 0 b (y 0) * tw.B₂Core 1 b (y 1) * tw.B₂Core 2 b (y 2)) * dB b (y 3) (y 4) := by
    intro b y; rw [Fin.prod_univ_five]; dsimp only [dB]; ring
  have hT1 : (∑ y : (∀ i : Fin 5, tw.I i),
        (∑ a : tw.A₁, tw.p₁ a * ∏ i : Fin 5, tw.B₁Core i a (y i)) * tw.W₁ (fun i => Sum.inl (y i))) =
      ∑ b : tw.A₂, tw.p₂ b * eval99Ghost2 tw tw.W₂ b (dQ b) := by
    have hK' : ∀ y : (∀ i : Fin 5, tw.I i), (∑ a : tw.A₁, tw.p₁ a * ∏ i : Fin 5, tw.B₁Core i a (y i)) =
        ∑ b : tw.A₂, tw.p₂ b * (tw.B₂Core 0 b (y 0) * tw.B₂Core 1 b (y 1) * tw.B₂Core 2 b (y 2)) * dQ b (y 3) (y 4) :=
      fun y => (tw.hK y).trans (hQRoot y).symm
    simp_rw [hK']
    rw [hSumCore tw.W₁ dQ]
    apply Finset.sum_congr rfl; intro b _
    rw [f99aacc86_one_ghost_residual tw b (c b)]
  have hT2_core : (∑ y : (∀ i : Fin 5, tw.I i),
        (∑ b : tw.A₂, tw.p₂ b * ∏ i : Fin 5, tw.B₂Core i b (y i)) * tw.W₂ (fun i => Sum.inl (y i))) =
      ∑ b : tw.A₂, tw.p₂ b * eval99Core tw tw.W₂ b (dB b) := by
    simp_rw [hProd5]
    exact hSumCore tw.W₂ dB
  have hT2_ghost : (∑ y : (∀ i : Fin 5, tw.I i),
        (∑ b : tw.A₂, tw.p₂ b * ∏ i : Fin 5, tw.B₂Core i b (y i)) * tw.W₂ (fun i => Sum.inl (y i))) =
      ∑ b : tw.A₂, tw.p₂ b * eval99Ghost2 tw tw.W₂ b (dB b) := by
    rw [hT2_core]
    apply Finset.sum_congr rfl; intro b _
    have hTan := f99aacc86_ghost2_eq_core_of_tangent tw b (tw.B₂Core 4 b) (fun _ => 0)
    have hdB_eq : (fun y3 y4 => tw.B₂Core 3 b y3 * tw.B₂Core 4 b y4 + 0 * tw.B₂Core 4 b y4) = dB b := by
      funext y3 y4; dsimp only [dB]; ring
    rw [hdB_eq] at hTan
    rw [hTan]
  have hSubGhost : ∀ b : tw.A₂,
      eval99Ghost2 tw tw.W₂ b (fun y3 y4 => dQ b y3 y4 - dB b y3 y4) =
      eval99Ghost2 tw tw.W₂ b (dQ b) - eval99Ghost2 tw tw.W₂ b (dB b) := by
    intro b; unfold eval99Ghost2
    simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
  have hSubCore : ∀ b : tw.A₂,
      eval99Core tw tw.W₂ b (fun y3 y4 => dQ b y3 y4 - dB b y3 y4) =
      eval99Core tw tw.W₂ b (dQ b) - eval99Core tw tw.W₂ b (dB b) := by
    intro b; unfold eval99Core
    simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
  constructor
  · rw [hT1, hT2_ghost, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro b _
    rw [hSubGhost b, mul_sub]
  · have hQ_W2 : ∑ b : tw.A₂, tw.p₂ b * eval99Core tw tw.W₂ b (dQ b) =
        ∑ b : tw.A₂, tw.p₂ b * eval99Core tw tw.W₂ b (dB b) := by
      rw [← hSumCore tw.W₂ dQ, ← hT2_core]
      apply Finset.sum_congr rfl; intro y _
      rw [hQRoot y]
    have hSplit : (∑ b : tw.A₂, tw.p₂ b * eval99Core tw tw.W₂ b (fun y3 y4 => dQ b y3 y4 - dB b y3 y4)) =
        (∑ b : tw.A₂, tw.p₂ b * eval99Core tw tw.W₂ b (dQ b)) -
        (∑ b : tw.A₂, tw.p₂ b * eval99Core tw tw.W₂ b (dB b)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro b _
      rw [hSubCore b, mul_sub]
    rw [hSplit, hQ_W2, sub_self]

/-- Place values `x₁` on `S₁`, `x₂` on `S₂` (disjoint from `S₁`), and `z` on the complement `univ \ (S₁ ∪ S₂)`. -/
def placeTwo {k : ℕ} {J : Fin k → Type} (S₁ S₂ : Finset (Fin k))
    (x₁ : ∀ i : S₁, J i) (x₂ : ∀ i : S₂, J i)
    (z : ∀ i : (Finset.univ \ (S₁ ∪ S₂) : Finset (Fin k)), J i) (i : Fin k) : J i :=
  if h1 : i ∈ S₁ then x₁ ⟨i, h1⟩
  else if h2 : i ∈ S₂ then x₂ ⟨i, h2⟩
  else z ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun h => by
    rcases Finset.mem_union.mp h with h' | h'
    · exact h1 h'
    · exact h2 h'⟩⟩

/-- **HEADLINE THEOREM 4B (`k11_twoCubicRow_ghostCancel`):**
Exact rank-free 4-ghost cancellation identity for the `k = 11 {3,7,10}` certificate:
for **ANY** `SplitBoxTwin 11 F11_3710` (arbitrary core dimension!), **ANY** two disjoint 3-wire
subsets `S₁, S₂ ⊆ Fin 11`, **ANY** two model-1 anchors `a₁, a₂ : tw.A₁`, and **ANY** ambient
assignment `z` on the remaining 5 wires, the two model-A cubic rows cancel their common
`W₂(v_{a₁}^{S₁} ⊗ v_{a₂}^{S₂} ⊗ z)` ghost head identically:
`W₁(a₁^{S₁} ⊗ v_{a₂}^{S₂} ⊗ z) = W₂(v_{a₁}^{S₁} ⊗ v_{a₂}^{S₂} ⊗ z) = W₁(v_{a₁}^{S₁} ⊗ a₂^{S₂} ⊗ z)`! -/
theorem k11_twoCubicRow_ghostCancel (tw : SplitBoxTwin 11 F11_3710)
    (S₁ S₂ : Finset (Fin 11)) (h1 : S₁.card = 3) (h2 : S₂.card = 3) (hDisj : Disjoint S₁ S₂)
    (a₁ a₂ : tw.A₁)
    (z : ∀ i : (Finset.univ \ (S₁ ∪ S₂) : Finset (Fin 11)), tw.I i ⊕ tw.A₂ ⊕ tw.A₁) :
    (∑ x₁ : (∀ i : S₁, tw.I i), (∏ i : S₁, tw.B₁Core i.1 a₁ (x₁ i)) *
      tw.W₁ (placeTwo S₁ S₂ (fun i => Sum.inl (x₁ i)) (fun _ => Sum.inr (Sum.inr a₂)) z)) =
    tw.W₂ (placeTwo S₁ S₂ (fun _ => Sum.inr (Sum.inr a₁)) (fun _ => Sum.inr (Sum.inr a₂)) z) ∧
    (∑ x₂ : (∀ i : S₂, tw.I i), (∏ i : S₂, tw.B₁Core i.1 a₂ (x₂ i)) *
      tw.W₁ (placeTwo S₁ S₂ (fun _ => Sum.inr (Sum.inr a₁)) (fun i => Sum.inl (x₂ i)) z)) =
    tw.W₂ (placeTwo S₁ S₂ (fun _ => Sum.inr (Sum.inr a₁)) (fun _ => Sum.inr (Sum.inr a₂)) z) ∧
    (∑ x₁ : (∀ i : S₁, tw.I i), (∏ i : S₁, tw.B₁Core i.1 a₁ (x₁ i)) *
      tw.W₁ (placeTwo S₁ S₂ (fun i => Sum.inl (x₁ i)) (fun _ => Sum.inr (Sum.inr a₂)) z)) =
    (∑ x₂ : (∀ i : S₂, tw.I i), (∏ i : S₂, tw.B₁Core i.1 a₂ (x₂ i)) *
      tw.W₁ (placeTwo S₁ S₂ (fun _ => Sum.inr (Sum.inr a₁)) (fun i => Sum.inl (x₂ i)) z)) := by
  have hS1 : S₁ ∈ F11_3710 := Finset.mem_filter.mpr ⟨Finset.mem_univ S₁, Or.inl h1⟩
  have hS2 : S₂ ∈ F11_3710 := Finset.mem_filter.mpr ⟨Finset.mem_univ S₂, Or.inl h2⟩
  let bR1 : ∀ i : (Finset.univ \ S₁ : Finset (Fin 11)), tw.I i ⊕ tw.A₂ ⊕ tw.A₁ := fun i =>
    if hi2 : i.1 ∈ S₂ then Sum.inr (Sum.inr a₂)
    else z ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i.1, fun h => by
      rcases Finset.mem_union.mp h with h' | h'
      · exact (Finset.mem_sdiff.mp i.2).2 h'
      · exact hi2 h'⟩⟩
  let bR2 : ∀ i : (Finset.univ \ S₂ : Finset (Fin 11)), tw.I i ⊕ tw.A₂ ⊕ tw.A₁ := fun i =>
    if hi1 : i.1 ∈ S₁ then Sum.inr (Sum.inr a₁)
    else z ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i.1, fun h => by
      rcases Finset.mem_union.mp h with h' | h'
      · exact hi1 h'
      · exact (Finset.mem_sdiff.mp i.2).2 h'⟩⟩
  have hEq1 : (∑ x₁ : (∀ i : S₁, tw.I i), (∏ i : S₁, tw.B₁Core i.1 a₁ (x₁ i)) *
        tw.W₁ (placeTwo S₁ S₂ (fun i => Sum.inl (x₁ i)) (fun _ => Sum.inr (Sum.inr a₂)) z)) =
      tw.W₂ (placeTwo S₁ S₂ (fun _ => Sum.inr (Sum.inr a₁)) (fun _ => Sum.inr (Sum.inr a₂)) z) :=
    tw.hX₁ S₁ hS1 a₁ bR1
  have hEq2 : (∑ x₂ : (∀ i : S₂, tw.I i), (∏ i : S₂, tw.B₁Core i.1 a₂ (x₂ i)) *
        tw.W₁ (placeTwo S₁ S₂ (fun _ => Sum.inr (Sum.inr a₁)) (fun i => Sum.inl (x₂ i)) z)) =
      tw.W₂ (placeTwo S₁ S₂ (fun _ => Sum.inr (Sum.inr a₁)) (fun _ => Sum.inr (Sum.inr a₂)) z) := by
    have hX := tw.hX₁ S₂ hS2 a₂ bR2
    refine Eq.trans ?_ (hX.trans ?_)
    · apply Finset.sum_congr rfl; intro x₂ _
      congr 1; apply congrArg tw.W₁; funext i
      unfold placeTwo TCSwapProj.mergeSub bR2
      by_cases hi2 : i ∈ S₂
      · have hi1 : i ∉ S₁ := Finset.disjoint_right.mp hDisj hi2
        simp [hi1, hi2]
      · by_cases hi1 : i ∈ S₁ <;> simp [hi1, hi2]
    · apply congrArg tw.W₂; funext i
      unfold placeTwo TCSwapProj.mergeSub bR2
      by_cases hi2 : i ∈ S₂
      · have hi1 : i ∉ S₁ := Finset.disjoint_right.mp hDisj hi2
        simp [hi1, hi2]
      · by_cases hi1 : i ∈ S₁ <;> simp [hi1, hi2]
  exact ⟨hEq1, hEq2, hEq1.trans hEq2.symm⟩

end RankFreeDiamondResiduals

end Causality.TCPartialDepolAndDoubleTriangle
