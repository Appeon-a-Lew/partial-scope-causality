import Causality.TCTwoPortNoGoAndAbelianCompiler
import Causality.TCDoubleTriangleCutoffAndWalshObstruction
import Causality.TCCycleDichotomyAndNestedMarkov

/-!
# Module #135: Closed-Lobe Figure-Eight Reduction & Sharp `C₃ ∨ C₄` Cutoff, Paired-Hub & Fused-Hub `Θ(2,2,2)`, Universal Tag Codes, Separate-Hub Partial-Shift Engine, and Target-Visible Two-Mode Null Injection
(`TCTheta222AndFigure8ClosedLobes`)

Formalizes the Round 13c Goal 2B breakthroughs and target-visible ratio-decoder no-go with zero
`sorry`, zero custom axioms, zero `native_decide`, and zero `Analysis` imports:

1. **Part 1 — Closed-Lobe Figure-Eight Reduction & Sharp `d = 2` Cutoff on `C₃ ∨ C₄`:**
   - `figure8Inc m n`, `EveryHubInputClosesLobe`, `fig8Proj1`, `fig8Proj2`.
   - `closedLobe_partialContract`, `cycle_shift_nonzero_targets`, `scaledHubTensor_partialTrace`.
   - `figure8_closedHub_entails_iff`: over any field `K` with `(2 : K) ≠ 0` (in particular `ℝ` and `ℂ`),
     closed-lobe figure-eight entailment holds iff at least one projected cycle entails.
   - `figure8_closedHub_34_real_cutoff` & `figure8_closedHub_34_complex_cutoff`: every failing
     closed-lobe family on `C₃ ∨ C₄` has a separating twin of wire dimension `≤ 2` over both `ℝ` and `ℂ`.
   - `figure8_closedHub_34_sharp`: explicit 7-premise closed-lobe family on `C₃ ∨ C₄` that entails
     in dimension 1 over EVERY field `K` (`t² = t³ = 1 → t = 1`), yet separates at dimension 2 with
     exact targets `1 ≠ 2` over both `ℝ` and `ℂ`.

2. **Part 2 — Paired-Hub 16-State Cutoff & Midpoint-Hub Fusion on `Θ(2,2,2)`:**
   - `theta222Inc`, `theta122Inc`, `ExactlyOneHubInputsAreSingletons`, `starSwitch`.
   - `theta_pairedHub_iff` & `theta_pairedHub_cutoff_two`: exact 16-state switching characterization
     and sharp dimension-2 rational twin cutoff over EVERY field `K`.
   - `theta_fusedHub_twinLE_iff` & `theta_fusedHub_anyPair_twinLE_iff`: co-occurring hub-midpoint
     fusion equivalence `TwinLE K theta222Inc P d ↔ TwinLE K theta122Inc (contract P) d`.

3. **Part 3 — Two-Hub Linearization & Exact Pairwise-Intersection Criterion for Universal Tag Codes:**
   - `thetaMArmInc`, `UniversalTagCode`, `no_disjoint_contraction_code` (over EVERY field `K` via
     `matrix_trace_eq_zero_of_sq_eq_zero`).
   - `exists_shareCode_of_pairwiseIntersecting` (general `m`-arm additive `ZMod k` share code) &
     `exists_ternaryThresholdCode` (`3`-arm odd-modulus threshold code of tag size `≤ k + 1`).
   - `thetaMArm_tagCode_lift`, `thetaMArm_shareCode_lift`, and `theta_thresholdCode_lift`.

4. **Part 4 — Separate-Hub `Θ(2,2,2)` Reversible Constraint-Graph, Signed-Count Twin, & DFA Zero-Test:**
   - `PartialShiftShape`, `SeparateHubs`, reversible constraint graph `RevMove`, `signedClassCount`.
   - `shiftTerm_eq_of_reversible_move` & `separateHub_target_eq_of_zeroSignedCount`: zero signed
     counts imply target equality for every commuting invertible realization (even non-diagonalizable).
   - `exists_modulus_separating_subgroup`, `finiteCosetIndicator_signedCount`, and
     `separateHub_exists_binaryShiftTwin`: nonzero live signed count yields an explicit `0/1`
     rational shift twin on `theta222Inc`.
   - `binaryFiberCount_rowSpanZero` & `binaryFiberCount_diff_bound`: an `s`-state linear
     representation nonzero on some word is nonzero on a word of length `≤ s - 1`.

5. **Part 5 — Target-Visible Ratio-Decoder Two-Mode Null Injection:**
   - `GaugeWeight`, `shiftPolyApply`, `PolyAnn`, `annihilator_append_two_modes`.
   - `singleton_gauge_twin`, `two_mode_full_target_zero`, and
     `visibleRatio_not_projectiveTorsion_of_weight`.
   - Concrete 4-factor port-disconnecting gadget (`portDisconnInc`, `portDisconnPrem`,
     `portDisconnWeight`, `c = 2, b = 3`, Hankel determinant `-1/6 ≠ 0`).
-/

namespace Causality.TCTheta222AndFigure8ClosedLobes

open scoped BigOperators Matrix
open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCDegree2Realification
open Causality.TCAffRelLiftAndDiamondSpan
open Causality.TCForestDecidabilityAndBlockTransfer
open Causality.TCCycleDichotomyAndNestedMarkov
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCDoubleTriangleCutoffAndWalshObstruction
open Causality.TCTwoPortNoGoAndAbelianCompiler

set_option autoImplicit false

/-! ==========================================================================
## Part 0 — Shared Exact-Boundary & Bounded-Dimension Twin Preliminaries
========================================================================== -/

section ExactBoundaryPrelims

/-- Exact-boundary premise set induced by a family `P` of factor subsets. -/
def exactPremSet {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (P : Finset (Finset E)) : Finset (Finset E × Finset L) :=
  P.image (fun A => (A, boundaryLegs inc A))

/-- Existence of a separating `K`-twin on `(inc, exactPremSet inc P)` with every wire
dimension bounded by `d`. -/
def TwinLE (K : Type) [Field K] {E L : Type} [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L] (inc : E → Finset L) (P : Finset (Finset E)) (d : ℕ) : Prop :=
  ∃ (Dom : L → Type) (_ : ∀ l, Fintype (Dom l)) (_ : ∀ l, DecidableEq (Dom l)),
    (∀ l, Fintype.card (Dom l) ≤ d) ∧
    ∃ (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e)),
      (∀ A ∈ P, evalSubTNK inc T₁ A (boundaryLegs inc A) =
        evalSubTNK inc T₂ A (boundaryLegs inc A)) ∧
      evalFullTNK inc T₁ ∅ ≠ evalFullTNK inc T₂ ∅

lemma hyperTNEntailsK_exactPremSet_iff (K : Type) [Field K] {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (P : Finset (Finset E)) :
    HyperTNEntailsK K inc (exactPremSet inc P) ↔
      ∀ (Dom : L → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
        (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e)),
        (∀ A ∈ P, evalSubTNK inc T₁ A (boundaryLegs inc A) =
          evalSubTNK inc T₂ A (boundaryLegs inc A)) →
        evalFullTNK inc T₁ ∅ = evalFullTNK inc T₂ ∅ := by
  constructor
  · intro h Dom _ _ T₁ T₂ hP
    apply h Dom T₁ T₂
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨A, hA, rfl⟩
    exact hP A hA
  · intro h Dom _ _ T₁ T₂ hP
    apply h Dom T₁ T₂
    intro A hA
    exact hP (A, boundaryLegs inc A) (Finset.mem_image.mpr ⟨A, hA, rfl⟩)

lemma TwinLE.not_hyperTNEntailsK {K : Type} [Field K] {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {P : Finset (Finset E)} {d : ℕ}
    (h : TwinLE K inc P d) :
    ¬ HyperTNEntailsK K inc (exactPremSet inc P) := by
  intro hEnt
  rcases h with ⟨Dom, _, _, _, T₁, T₂, hP, hSep⟩
  exact hSep ((hyperTNEntailsK_exactPremSet_iff K inc P).mp hEnt Dom T₁ T₂ hP)

/-- On dimension-1 domains `fun _ => PUnit`, every sub-contraction is simply the product of
the scalar factor values over `A`. -/
lemma evalSubTNK_dim1 {K : Type} [Field K] {E L : Type} [DecidableEq L]
    (inc : E → Finset L) (T : ∀ e : E, HNTensorK K (fun _ : L => PUnit) (inc e))
    (A : Finset E) (O : Finset L) (x : LegAssign (fun _ : L => PUnit) O) :
    evalSubTNK inc T A O x = ∏ e ∈ A, T e (fun _ => PUnit.unit) := by
  unfold evalSubTNK
  rw [Finset.sum_eq_single (fun _ => PUnit.unit)]
  · have hEq : ∀ e : ↥A,
        T e.val (fun l => if h : l.val ∈ O then x ⟨l.val, h⟩ else PUnit.unit) =
          T e.val (fun _ => PUnit.unit) := fun e => congrArg (T e.val) (funext fun _ => rfl)
    simp_rw [hEq]
    exact Finset.prod_coe_sort A (fun e => T e (fun _ => PUnit.unit))
  · intro w _ hne; exfalso; apply hne; funext l; rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Scaling a single site `e₀` by `c : K` scales `evalSubTNK inc T A O x` by `c` if `e₀ ∈ A`
and leaves it unchanged otherwise. -/
def scaleSite {K : Type} [Field K] {E L : Type} [DecidableEq E] {Dom : L → Type}
    {inc : E → Finset L} (e₀ : E) (c : K)
    (T : ∀ e : E, HNTensorK K Dom (inc e)) :
    ∀ e : E, HNTensorK K Dom (inc e) :=
  fun e x => if e = e₀ then c * T e x else T e x

lemma evalSubTNK_scaleSite {K : Type} [Field K] {E L : Type} [DecidableEq E] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (e₀ : E) (c : K)
    (T : ∀ e : E, HNTensorK K Dom (inc e)) (A : Finset E) (O : Finset L) (x : LegAssign Dom O) :
    evalSubTNK inc (scaleSite e₀ c T) A O x =
      (if e₀ ∈ A then c else 1) * evalSubTNK inc T A O x := by
  unfold evalSubTNK
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro w _
  by_cases he₀ : e₀ ∈ A
  · simp only [he₀, ↓reduceIte]
    let e₀Sub : ↥A := ⟨e₀, he₀⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀Sub),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀Sub)]
    have hHead : scaleSite e₀ c T e₀Sub.val
        (fun l => if h : l.val ∈ O then x ⟨l.val, h⟩
          else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e₀Sub.val, e₀Sub.2, l.2⟩, h⟩⟩) =
        c * T e₀Sub.val
        (fun l => if h : l.val ∈ O then x ⟨l.val, h⟩
          else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e₀Sub.val, e₀Sub.2, l.2⟩, h⟩⟩) := by
      simp only [scaleSite, e₀Sub, ↓reduceIte]
    rw [hHead, mul_assoc]
    congr 1; congr 1
    apply Finset.prod_congr rfl; intro e he
    have hne : e.val ≠ e₀ := fun h => (Finset.mem_erase.mp he).1 (Subtype.ext h)
    simp only [scaleSite, hne, ↓reduceIte]
  · simp only [he₀, ↓reduceIte, one_mul]
    apply Finset.prod_congr rfl; intro e _
    have hne : e.val ≠ e₀ := fun h => he₀ (h ▸ e.2)
    simp only [scaleSite, hne, ↓reduceIte]

/-- For any exact boundary `(A, boundaryLegs inc A)` on a degree-2 hypergraph, internal legs
have both endpoints inside `A`. -/
lemma degree2_exact_isBoundaryClosed {E L : Type} [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {ep₁ ep₂ : L → E}
    (hDeg : IsDegTwo inc ep₁ ep₂) (A : Finset E) :
    IsBoundaryClosed inc ep₁ ep₂ A (boundaryLegs inc A) := by
  intro l hl
  rcases Finset.mem_sdiff.mp hl with ⟨hlA, hlNotB⟩
  rcases Finset.mem_biUnion.mp hlA with ⟨e₀, he₀A, hle₀⟩
  have hmem : ∀ e : E, l ∈ inc e → e ∈ A := by
    intro e hle
    by_contra heNotA
    exact hlNotB (Finset.mem_filter.mpr ⟨Finset.mem_univ l, ⟨e₀, he₀A, hle₀⟩, ⟨e, heNotA, hle⟩⟩)
  exact ⟨hmem (ep₁ l) (((hDeg l).2 (ep₁ l)).mpr (Or.inl rfl)),
         hmem (ep₂ l) (((hDeg l).2 (ep₂ l)).mpr (Or.inr rfl))⟩

/-- On a degree-2 hypergraph, `IsFactorConn inc A` implies `IsConnSub inc A (boundaryLegs inc A)`. -/
lemma degree2_exact_isConnSub {E L : Type} [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {ep₁ ep₂ : L → E}
    (hDeg : IsDegTwo inc ep₁ ep₂) {A : Finset E} (hConn : IsFactorConn inc A) :
    IsConnSub inc A (boundaryLegs inc A) := by
  refine ⟨hConn.1, fun u hu v hv => ?_⟩
  have hpath := hConn.2 u hu v hv
  induction hpath with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b _ hab ih =>
    rcases hab with ⟨haA, hbA, ⟨l, hl⟩⟩
    have hla : l ∈ inc a := (Finset.mem_inter.mp hl).1
    have hlb : l ∈ inc b := (Finset.mem_inter.mp hl).2
    by_cases habEq : a = b
    · subst habEq; exact ih haA
    · have hlInt : l ∈ (A.biUnion inc) \ boundaryLegs inc A := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨a, haA, hla⟩, ?_⟩
        intro hlB
        rcases (Finset.mem_filter.mp hlB).2.2 with ⟨eOut, heOutNotA, hleOut⟩
        have haEp := ((hDeg l).2 a).mp hla
        have hbEp := ((hDeg l).2 b).mp hlb
        have heEp := ((hDeg l).2 eOut).mp hleOut
        rcases haEp with rfl | rfl <;> rcases hbEp with hEq | hEq
        · exact habEq hEq.symm
        · subst hEq
          rcases heEp with rfl | rfl
          · exact heOutNotA haA
          · exact heOutNotA hbA
        · subst hEq
          rcases heEp with rfl | rfl
          · exact heOutNotA hbA
          · exact heOutNotA haA
        · exact habEq hEq.symm
      exact Relation.ReflTransGen.tail (ih haA) ⟨haA, hbA, l, hlInt, hla, hlb⟩

/-- On a degree-2 hypergraph, `boundaryLegs inc A ⊆ A.biUnion inc`. -/
lemma boundaryLegs_subset_biUnion {E L : Type} [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L] (inc : E → Finset L) (A : Finset E) :
    boundaryLegs inc A ⊆ A.biUnion inc := by
  intro l hl
  rcases (Finset.mem_filter.mp hl).2.1 with ⟨e, heA, hle⟩
  exact Finset.mem_biUnion.mpr ⟨e, heA, hle⟩

/-- `boundaryLegs inc Finset.univ = ∅`. -/
lemma boundaryLegs_univ {E L : Type} [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L] (inc : E → Finset L) :
    boundaryLegs inc Finset.univ = ∅ := by
  ext l
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, not_true_eq_false, false_and,
    exists_false, and_false, Finset.notMem_empty]

/-- Transport `evalSubTNK` across set equalities `A₁ = A₂` and `O₁ = O₂`. -/
lemma evalSubTNK_congr_set {K : Type} [Field K] {E L : Type} [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, HNTensorK K Dom (inc e))
    {A₁ A₂ : Finset E} {O₁ O₂ : Finset L} (hA : A₁ = A₂) (hO : O₁ = O₂)
    (x : LegAssign Dom O₁) :
    evalSubTNK inc T A₁ O₁ x = evalSubTNK inc T A₂ O₂ (castLeg hO x) := by
  subst hA; subst hO; rfl

/-- Transport equality of `evalSubTNK` across set equalities `A₁ = A₂` and `O₁ = O₂`. -/
lemma evalSubTNK_eq_of_eq_sets {K : Type} [Field K] {E L : Type} [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T₀ T₁ : ∀ e : E, HNTensorK K Dom (inc e))
    {A₁ A₂ : Finset E} {O₁ O₂ : Finset L} (hA : A₁ = A₂) (hO : O₁ = O₂)
    (hEq : evalSubTNK inc T₀ A₂ O₂ = evalSubTNK inc T₁ A₂ O₂)
    (x : LegAssign Dom O₁) :
    evalSubTNK inc T₀ A₁ O₁ x = evalSubTNK inc T₁ A₁ O₁ x := by
  subst hA; subst hO; exact congrFun hEq x

/-- Transport `evalSubTNK` across a family of leg-domain bijections `eDom : ∀ l, Dom₁ l ≃ Dom₂ l`. -/
lemma evalSubTNK_domEquiv {K : Type} [Field K] {E L : Type} [DecidableEq L]
    {Dom₁ Dom₂ : L → Type} [∀ l, Fintype (Dom₁ l)] [∀ l, Fintype (Dom₂ l)]
    (inc : E → Finset L) (eDom : ∀ l, Dom₁ l ≃ Dom₂ l)
    (T : ∀ e : E, HNTensorK K Dom₂ (inc e))
    (A : Finset E) (O : Finset L) (x : LegAssign Dom₁ O) :
    evalSubTNK inc (fun e y => T e (fun l => eDom l.val (y l))) A O x =
      evalSubTNK inc T A O (fun l => eDom l.val (x l)) := by
  let eW : LegAssign Dom₁ (A.biUnion inc \ O) ≃ LegAssign Dom₂ (A.biUnion inc \ O) :=
    { toFun := fun w l => eDom l.val (w l)
      invFun := fun w l => (eDom l.val).symm (w l)
      left_inv := fun w => by funext l; exact Equiv.symm_apply_apply _ _
      right_inv := fun w => by funext l; exact Equiv.apply_symm_apply _ _ }
  unfold evalSubTNK
  rw [← Equiv.sum_comp eW.symm]
  apply Finset.sum_congr rfl; intro w _
  apply Finset.prod_congr rfl; intro e _
  apply congrArg (T e.val); funext l
  by_cases h : l.val ∈ O
  · simp only [h, ↓reduceDIte]
  · simp only [h, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply]

end ExactBoundaryPrelims

/-! ==========================================================================
## Part 1 — Closed-Lobe Figure-Eight Reduction & Sharp `d = 2` Cutoff on `C₃ ∨ C₄`
========================================================================== -/

section Figure8ClosedLobes

/-- Sites of the figure-eight graph `C_m ∨ C_n`: `none` is the shared 4-leg hub,
`some (Sum.inl i)` are the non-hub sites of lobe 1 (`Fin m \ {0}`), and
`some (Sum.inr j)` are the non-hub sites of lobe 2 (`Fin n \ {0}`). -/
abbrev Fig8Site (m n : ℕ) [NeZero m] [NeZero n] : Type :=
  Option ({i : Fin m // i ≠ 0} ⊕ {j : Fin n // j ≠ 0})

/-- Legs of the figure-eight graph `C_m ∨ C_n`: `Sum.inl l` on lobe 1 and `Sum.inr l` on lobe 2. -/
abbrev Fig8Leg (m n : ℕ) : Type := Fin m ⊕ Fin n

private instance instFintypeSumElim {α β : Type} (D₁ : α → Type) (D₂ : β → Type)
    [∀ a, Fintype (D₁ a)] [∀ b, Fintype (D₂ b)] : ∀ l : α ⊕ β, Fintype (Sum.elim D₁ D₂ l)
  | Sum.inl a => inferInstanceAs (Fintype (D₁ a))
  | Sum.inr b => inferInstanceAs (Fintype (D₂ b))

private instance instDecidableEqSumElim {α β : Type} (D₁ : α → Type) (D₂ : β → Type)
    [∀ a, DecidableEq (D₁ a)] [∀ b, DecidableEq (D₂ b)] : ∀ l : α ⊕ β, DecidableEq (Sum.elim D₁ D₂ l)
  | Sum.inl a => inferInstanceAs (DecidableEq (D₁ a))
  | Sum.inr b => inferInstanceAs (DecidableEq (D₂ b))

/-- Embed `Fin m` as lobe 1 of `Fig8Site m n` (sending `0 ↦ none`). -/
def fig8Emb1 {m n : ℕ} [NeZero m] [NeZero n] (i : Fin m) : Fig8Site m n :=
  if h : i = 0 then none else some (Sum.inl ⟨i, h⟩)

/-- Embed `Fin n` as lobe 2 of `Fig8Site m n` (sending `0 ↦ none`). -/
def fig8Emb2 {m n : ℕ} [NeZero m] [NeZero n] (j : Fin n) : Fig8Site m n :=
  if h : j = 0 then none else some (Sum.inr ⟨j, h⟩)

lemma fig8Emb1_injective {m n : ℕ} [NeZero m] [NeZero n] :
    Function.Injective (fig8Emb1 (m := m) (n := n)) := by
  intro i₁ i₂ h
  unfold fig8Emb1 at h
  by_cases h1 : i₁ = 0 <;> by_cases h2 : i₂ = 0
  · exact h1.trans h2.symm
  · simp only [h1, h2, ↓reduceDIte] at h; cases h
  · simp only [h1, h2, ↓reduceDIte] at h; cases h
  · simp only [h1, h2, ↓reduceDIte] at h
    exact congrArg Subtype.val (Sum.inl.inj (Option.some.inj h))

lemma fig8Emb2_injective {m n : ℕ} [NeZero m] [NeZero n] :
    Function.Injective (fig8Emb2 (m := m) (n := n)) := by
  intro j₁ j₂ h
  unfold fig8Emb2 at h
  by_cases h1 : j₁ = 0 <;> by_cases h2 : j₂ = 0
  · exact h1.trans h2.symm
  · simp only [h1, h2, ↓reduceDIte] at h; cases h
  · simp only [h1, h2, ↓reduceDIte] at h; cases h
  · simp only [h1, h2, ↓reduceDIte] at h
    exact congrArg Subtype.val (Sum.inr.inj (Option.some.inj h))

/-- Factor set of lobe 1 (including the hub `none`). -/
def fig8Lobe1 (m n : ℕ) [NeZero m] [NeZero n] : Finset (Fig8Site m n) :=
  Finset.univ.image fig8Emb1

/-- Factor set of lobe 2 (including the hub `none`). -/
def fig8Lobe2 (m n : ℕ) [NeZero m] [NeZero n] : Finset (Fig8Site m n) :=
  Finset.univ.image fig8Emb2

/-- Incidence map of the figure-eight graph `C_m ∨ C_n`. -/
def figure8Inc (m n : ℕ) [NeZero m] [NeZero n] : Fig8Site m n → Finset (Fig8Leg m n)
  | none =>
      (cycleInc m 0).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (cycleInc n 0).map ⟨Sum.inr, Sum.inr_injective⟩
  | some (Sum.inl i) => (cycleInc m i.val).map ⟨Sum.inl, Sum.inl_injective⟩
  | some (Sum.inr j) => (cycleInc n j.val).map ⟨Sum.inr, Sum.inr_injective⟩

/-- Closed-lobe condition: every premise containing the hub contains one entire lobe. -/
def EveryHubInputClosesLobe (m n : ℕ) [NeZero m] [NeZero n]
    (P : Finset (Finset (Fig8Site m n))) : Prop :=
  ∀ A ∈ P, (none : Fig8Site m n) ∈ A → fig8Lobe1 m n ⊆ A ∨ fig8Lobe2 m n ⊆ A

/-- Pull a figure-eight factor subset back to lobe 1 (`Fin m`). -/
def fig8Pull1 {m n : ℕ} [NeZero m] [NeZero n] (A : Finset (Fig8Site m n)) : Finset (Fin m) :=
  Finset.univ.filter (fun i => fig8Emb1 (n := n) i ∈ A)

/-- Pull a figure-eight factor subset back to lobe 2 (`Fin n`). -/
def fig8Pull2 {m n : ℕ} [NeZero m] [NeZero n] (A : Finset (Fig8Site m n)) : Finset (Fin n) :=
  Finset.univ.filter (fun j => fig8Emb2 (m := m) j ∈ A)

/-- Projected premise family on lobe 1 (`C_m`): off-hub lobe-1 premises and hub premises
closing lobe 2. -/
def fig8Proj1 (m n : ℕ) [NeZero m] [NeZero n]
    (P : Finset (Finset (Fig8Site m n))) : Finset (Finset (Fin m)) :=
  (P.filter (fun A => ((none : Fig8Site m n) ∉ A ∧ A ⊆ fig8Lobe1 m n) ∨ fig8Lobe2 m n ⊆ A)).image
    fig8Pull1

/-- Projected premise family on lobe 2 (`C_n`): off-hub lobe-2 premises and hub premises
closing lobe 1. -/
def fig8Proj2 (m n : ℕ) [NeZero m] [NeZero n]
    (P : Finset (Finset (Fig8Site m n))) : Finset (Finset (Fin n)) :=
  (P.filter (fun A => ((none : Fig8Site m n) ∉ A ∧ A ⊆ fig8Lobe2 m n) ∨ fig8Lobe1 m n ⊆ A)).image
    fig8Pull2

lemma mem_fig8Lobe1_iff {m n : ℕ} [NeZero m] [NeZero n] (e : Fig8Site m n) :
    e ∈ fig8Lobe1 m n ↔ (e = none ∨ ∃ i : {i : Fin m // i ≠ 0}, e = some (Sum.inl i)) := by
  unfold fig8Lobe1
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i = 0
    · left; simp only [fig8Emb1, hi, ↓reduceDIte]
    · right; exact ⟨⟨i, hi⟩, by simp only [fig8Emb1, hi, ↓reduceDIte]⟩
  · rintro (rfl | ⟨⟨i, hi⟩, rfl⟩)
    · exact ⟨0, by simp only [fig8Emb1, ↓reduceDIte]⟩
    · exact ⟨i, by simp only [fig8Emb1, hi, ↓reduceDIte]⟩

lemma mem_fig8Lobe2_iff {m n : ℕ} [NeZero m] [NeZero n] (e : Fig8Site m n) :
    e ∈ fig8Lobe2 m n ↔ (e = none ∨ ∃ j : {j : Fin n // j ≠ 0}, e = some (Sum.inr j)) := by
  unfold fig8Lobe2
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hj : j = 0
    · left; simp only [fig8Emb2, hj, ↓reduceDIte]
    · right; exact ⟨⟨j, hj⟩, by simp only [fig8Emb2, hj, ↓reduceDIte]⟩
  · rintro (rfl | ⟨⟨j, hj⟩, rfl⟩)
    · exact ⟨0, by simp only [fig8Emb2, ↓reduceDIte]⟩
    · exact ⟨j, by simp only [fig8Emb2, hj, ↓reduceDIte]⟩

lemma sum_inl_mem_figure8Inc {m n : ℕ} [NeZero m] [NeZero n] (e : Fig8Site m n) (l : Fin m) :
    Sum.inl l ∈ figure8Inc m n e ↔ ∃ i : Fin m, e = fig8Emb1 i ∧ l ∈ cycleInc m i := by
  cases e with
  | none =>
    simp only [figure8Inc, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
      Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false]
    constructor
    · rintro ⟨l', hl', rfl⟩
      exact ⟨0, by simp only [fig8Emb1, ↓reduceDIte], hl'⟩
    · rintro ⟨i, hi, hl⟩
      have hi0 : i = 0 := by
        by_contra hne
        simp only [fig8Emb1, hne, ↓reduceDIte] at hi
        cases hi
      subst hi0
      exact ⟨l, hl, rfl⟩
  | some s =>
    cases s with
    | inl i =>
      simp only [figure8Inc, Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inl.injEq,
        exists_eq_right]
      constructor
      · intro hl
        exact ⟨i.val, by simp only [fig8Emb1, i.2, ↓reduceDIte], hl⟩
      · rintro ⟨i', hi', hl⟩
        have hEq : i' = i.val := by
          apply fig8Emb1_injective (m := m) (n := n)
          rw [← hi']
          simp only [fig8Emb1, i.2, ↓reduceDIte]
        exact hEq ▸ hl
    | inr j =>
      simp only [figure8Inc, Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
        exists_false, false_iff]
      rintro ⟨i', hi', _⟩
      by_cases h0 : i' = 0
      · simp only [fig8Emb1, h0, ↓reduceDIte] at hi'; cases hi'
      · simp only [fig8Emb1, h0, ↓reduceDIte] at hi'; cases hi'

lemma sum_inr_mem_figure8Inc {m n : ℕ} [NeZero m] [NeZero n] (e : Fig8Site m n) (l : Fin n) :
    Sum.inr l ∈ figure8Inc m n e ↔ ∃ j : Fin n, e = fig8Emb2 j ∧ l ∈ cycleInc n j := by
  cases e with
  | none =>
    simp only [figure8Inc, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
      reduceCtorEq, and_false, exists_false, false_or, Sum.inr.injEq]
    constructor
    · rintro ⟨l', hl', rfl⟩
      exact ⟨0, by simp only [fig8Emb2, ↓reduceDIte], hl'⟩
    · rintro ⟨j, hj, hl⟩
      have hj0 : j = 0 := by
        by_contra hne
        simp only [fig8Emb2, hne, ↓reduceDIte] at hj
        cases hj
      subst hj0
      exact ⟨l, hl, rfl⟩
  | some s =>
    cases s with
    | inl i =>
      simp only [figure8Inc, Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
        exists_false, false_iff]
      rintro ⟨j', hj', _⟩
      by_cases h0 : j' = 0
      · simp only [fig8Emb2, h0, ↓reduceDIte] at hj'; cases hj'
      · simp only [fig8Emb2, h0, ↓reduceDIte] at hj'; cases hj'
    | inr j =>
      simp only [figure8Inc, Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inr.injEq,
        exists_eq_right]
      constructor
      · intro hl
        exact ⟨j.val, by simp only [fig8Emb2, j.2, ↓reduceDIte], hl⟩
      · rintro ⟨j', hj', hl⟩
        have hEq : j' = j.val := by
          apply fig8Emb2_injective (m := m) (n := n)
          rw [← hj']
          simp only [fig8Emb2, j.2, ↓reduceDIte]
        exact hEq ▸ hl

/-- Any connected subset `A` of `figure8Inc m n` not containing the hub lies entirely in one lobe. -/
lemma fig8_conn_noHub_subset_lobe {m n : ℕ} [NeZero m] [NeZero n]
    {A : Finset (Fig8Site m n)} (hConn : IsFactorConn (figure8Inc m n) A)
    (hNoHub : (none : Fig8Site m n) ∉ A) :
    A ⊆ fig8Lobe1 m n ∨ A ⊆ fig8Lobe2 m n := by
  rcases hConn.1 with ⟨e₀, he₀⟩
  have hStepSame : ∀ {u v : Fig8Site m n},
      u ∈ A → v ∈ A → FactorAdj (figure8Inc m n) u v →
      (u ∈ fig8Lobe1 m n ↔ v ∈ fig8Lobe1 m n) := by
    intro u v hu hv ⟨l, hl⟩
    have hlu := (Finset.mem_inter.mp hl).1
    have hlv := (Finset.mem_inter.mp hl).2
    cases l with
    | inl l₁ =>
      rcases (sum_inl_mem_figure8Inc u l₁).mp hlu with ⟨i₁, rfl, _⟩
      rcases (sum_inl_mem_figure8Inc v l₁).mp hlv with ⟨i₂, rfl, _⟩
      simp only [fig8Lobe1, Finset.mem_image, Finset.mem_univ, true_and, exists_apply_eq_apply]
    | inr l₂ =>
      rcases (sum_inr_mem_figure8Inc u l₂).mp hlu with ⟨j₁, rfl, _⟩
      rcases (sum_inr_mem_figure8Inc v l₂).mp hlv with ⟨j₂, rfl, _⟩
      have hj1 : j₁ ≠ 0 := fun h => hNoHub (by simpa [fig8Emb2, h] using hu)
      have hj2 : j₂ ≠ 0 := fun h => hNoHub (by simpa [fig8Emb2, h] using hv)
      have hn1 : fig8Emb2 (m := m) j₁ ∉ fig8Lobe1 m n := by
        rw [mem_fig8Lobe1_iff]; simp only [fig8Emb2, hj1, ↓reduceDIte, reduceCtorEq, false_or]
        rintro ⟨_, h⟩; cases h
      have hn2 : fig8Emb2 (m := m) j₂ ∉ fig8Lobe1 m n := by
        rw [mem_fig8Lobe1_iff]; simp only [fig8Emb2, hj2, ↓reduceDIte, reduceCtorEq, false_or]
        rintro ⟨_, h⟩; cases h
      simp only [hn1, hn2]
  have hPathSame : ∀ {u v : Fig8Site m n},
      Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ FactorAdj (figure8Inc m n) a b) u v →
      (u ∈ fig8Lobe1 m n ↔ v ∈ fig8Lobe1 m n) := by
    intro u v hp
    induction hp with
    | refl => exact Iff.rfl
    | @tail a b _ hab ih => exact ih.trans (hStepSame hab.1 hab.2.1 hab.2.2)
  by_cases h1 : e₀ ∈ fig8Lobe1 m n
  · left
    intro e he
    exact (hPathSame (hConn.2 e₀ he₀ e he)).mp h1
  · right
    intro e he
    have heNot1 : e ∉ fig8Lobe1 m n := fun h => h1 ((hPathSame (hConn.2 e₀ he₀ e he)).mpr h)
    cases e with
    | none => exact absurd he hNoHub
    | some s =>
      cases s with
      | inl i => exact absurd ((mem_fig8Lobe1_iff _).mpr (Or.inr ⟨i, rfl⟩)) heNot1
      | inr j => exact (mem_fig8Lobe2_iff _).mpr (Or.inr ⟨j, rfl⟩)

/-- Exact boundary of a lobe-1-projected premise in `figure8Inc m n` matches
`(boundaryLegs (cycleInc m) (fig8Pull1 A)).map inl`. -/
lemma fig8_boundaryLegs_proj1 {m n : ℕ} [NeZero m] [NeZero n]
    {A : Finset (Fig8Site m n)}
    (hA : ((none : Fig8Site m n) ∉ A ∧ A ⊆ fig8Lobe1 m n) ∨ fig8Lobe2 m n ⊆ A) :
    boundaryLegs (figure8Inc m n) A =
      (boundaryLegs (cycleInc m) (fig8Pull1 A)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
  ext l
  cases l with
  | inl l₁ =>
    have hMap : (Sum.inl l₁ : Fig8Leg m n) ∈
        (boundaryLegs (cycleInc m) (fig8Pull1 A)).map ⟨(Sum.inl : Fin m → Fig8Leg m n), Sum.inl_injective⟩ ↔
        l₁ ∈ boundaryLegs (cycleInc m) (fig8Pull1 A) := by
      simp
    rw [hMap]
    unfold boundaryLegs fig8Pull1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨e₁, he₁A, hl₁⟩, ⟨e₂, he₂nA, hl₂⟩⟩
      rcases (sum_inl_mem_figure8Inc e₁ l₁).mp hl₁ with ⟨i₁, rfl, hli₁⟩
      rcases (sum_inl_mem_figure8Inc e₂ l₁).mp hl₂ with ⟨i₂, rfl, hli₂⟩
      exact ⟨⟨i₁, he₁A, hli₁⟩, ⟨i₂, he₂nA, hli₂⟩⟩
    · rintro ⟨⟨i₁, hi₁A, hli₁⟩, ⟨i₂, hi₂nA, hli₂⟩⟩
      exact ⟨⟨fig8Emb1 i₁, hi₁A, (sum_inl_mem_figure8Inc _ _).mpr ⟨i₁, rfl, hli₁⟩⟩,
             ⟨fig8Emb1 i₂, hi₂nA, (sum_inl_mem_figure8Inc _ _).mpr ⟨i₂, rfl, hli₂⟩⟩⟩
  | inr l₂ =>
    simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, iff_false, not_and]
    rintro ⟨e₁, he₁A, hl₁⟩ ⟨e₂, he₂nA, hl₂⟩
    rcases (sum_inr_mem_figure8Inc e₁ l₂).mp hl₁ with ⟨j₁, rfl, _⟩
    rcases (sum_inr_mem_figure8Inc e₂ l₂).mp hl₂ with ⟨j₂, rfl, _⟩
    rcases hA with ⟨hNoHub, hSub1⟩ | hSup2
    · have hj1 : fig8Emb2 (m := m) j₁ ∈ fig8Lobe1 m n := hSub1 he₁A
      by_cases h0 : j₁ = 0
      · subst h0; exact hNoHub (by simpa [fig8Emb2] using he₁A)
      · rw [mem_fig8Lobe1_iff] at hj1
        simp only [fig8Emb2, h0, ↓reduceDIte, reduceCtorEq, false_or] at hj1
        rcases hj1 with ⟨_, h⟩; cases h
    · exact he₂nA (hSup2 (Finset.mem_image.mpr ⟨j₂, Finset.mem_univ j₂, rfl⟩))

/-- Symmetric boundary lemma for lobe 2. -/
lemma fig8_boundaryLegs_proj2 {m n : ℕ} [NeZero m] [NeZero n]
    {A : Finset (Fig8Site m n)}
    (hA : ((none : Fig8Site m n) ∉ A ∧ A ⊆ fig8Lobe2 m n) ∨ fig8Lobe1 m n ⊆ A) :
    boundaryLegs (figure8Inc m n) A =
      (boundaryLegs (cycleInc n) (fig8Pull2 A)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
  ext l
  cases l with
  | inl l₁ =>
    simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, iff_false, not_and]
    rintro ⟨e₁, he₁A, hl₁⟩ ⟨e₂, he₂nA, hl₂⟩
    rcases (sum_inl_mem_figure8Inc e₁ l₁).mp hl₁ with ⟨i₁, rfl, _⟩
    rcases (sum_inl_mem_figure8Inc e₂ l₁).mp hl₂ with ⟨i₂, rfl, _⟩
    rcases hA with ⟨hNoHub, hSub2⟩ | hSup1
    · have hi1 : fig8Emb1 (n := n) i₁ ∈ fig8Lobe2 m n := hSub2 he₁A
      by_cases h0 : i₁ = 0
      · subst h0; exact hNoHub (by simpa [fig8Emb1] using he₁A)
      · rw [mem_fig8Lobe2_iff] at hi1
        simp only [fig8Emb1, h0, ↓reduceDIte, reduceCtorEq, false_or] at hi1
        rcases hi1 with ⟨_, h⟩; cases h
    · exact he₂nA (hSup1 (Finset.mem_image.mpr ⟨i₂, Finset.mem_univ i₂, rfl⟩))
  | inr l₂ =>
    have hMap : (Sum.inr l₂ : Fig8Leg m n) ∈
        (boundaryLegs (cycleInc n) (fig8Pull2 A)).map ⟨(Sum.inr : Fin n → Fig8Leg m n), Sum.inr_injective⟩ ↔
        l₂ ∈ boundaryLegs (cycleInc n) (fig8Pull2 A) := by
      simp
    rw [hMap]
    unfold boundaryLegs fig8Pull2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨e₁, he₁A, hl₁⟩, ⟨e₂, he₂nA, hl₂⟩⟩
      rcases (sum_inr_mem_figure8Inc e₁ l₂).mp hl₁ with ⟨j₁, rfl, hlj₁⟩
      rcases (sum_inr_mem_figure8Inc e₂ l₂).mp hl₂ with ⟨j₂, rfl, hlj₂⟩
      exact ⟨⟨j₁, he₁A, hlj₁⟩, ⟨j₂, he₂nA, hlj₂⟩⟩
    · rintro ⟨⟨j₁, hj₁A, hlj₁⟩, ⟨j₂, hj₂nA, hlj₂⟩⟩
      exact ⟨⟨fig8Emb2 j₁, hj₁A, (sum_inr_mem_figure8Inc _ _).mpr ⟨j₁, rfl, hlj₁⟩⟩,
             ⟨fig8Emb2 j₂, hj₂nA, (sum_inr_mem_figure8Inc _ _).mpr ⟨j₂, rfl, hlj₂⟩⟩⟩

/-- Projecting a connected closed-lobe premise to lobe 1 preserves factor connectivity on `cycleInc m`. -/
lemma fig8Pull1_isFactorConn {m n : ℕ} [NeZero m] [NeZero n]
    {A : Finset (Fig8Site m n)} (hConn : IsFactorConn (figure8Inc m n) A)
    (hA : ((none : Fig8Site m n) ∉ A ∧ A ⊆ fig8Lobe1 m n) ∨ fig8Lobe2 m n ⊆ A) :
    IsFactorConn (cycleInc m) (fig8Pull1 A) := by
  have hNE : (fig8Pull1 A).Nonempty := by
    rcases hA with ⟨_, hSub1⟩ | hSup2
    · rcases hConn.1 with ⟨e₀, he₀⟩
      rcases Finset.mem_image.mp (hSub1 he₀) with ⟨i₀, _, rfl⟩
      exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, he₀⟩⟩
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0,
        hSup2 (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp [fig8Emb1, fig8Emb2]⟩)⟩⟩
  refine ⟨hNE, fun i₁ hi₁ i₂ hi₂ => ?_⟩
  have he1 : fig8Emb1 (n := n) i₁ ∈ A := (Finset.mem_filter.mp hi₁).2
  have he2 : fig8Emb1 (n := n) i₂ ∈ A := (Finset.mem_filter.mp hi₂).2
  let projSite : Fig8Site m n → Fin m
    | none => 0
    | some (Sum.inl i) => i.val
    | some (Sum.inr _) => 0
  have hproj_emb : ∀ i : Fin m, projSite (fig8Emb1 (n := n) i) = i := fun i => by
    unfold fig8Emb1
    by_cases h0 : i = 0
    · subst h0; simp only [↓reduceDIte, projSite]
    · simp only [h0, ↓reduceDIte, projSite]
  have hStep : ∀ {u v : Fig8Site m n}, u ∈ A → v ∈ A → FactorAdj (figure8Inc m n) u v →
      projSite u = projSite v ∨
      (projSite u ∈ fig8Pull1 A ∧ projSite v ∈ fig8Pull1 A ∧
        FactorAdj (cycleInc m) (projSite u) (projSite v)) := by
    intro u v hu hv ⟨l, hl⟩
    have hlu := (Finset.mem_inter.mp hl).1
    have hlv := (Finset.mem_inter.mp hl).2
    cases l with
    | inl l₁ =>
      rcases (sum_inl_mem_figure8Inc u l₁).mp hlu with ⟨iu, rfl, hliu⟩
      rcases (sum_inl_mem_figure8Inc v l₁).mp hlv with ⟨iv, rfl, hliv⟩
      rw [hproj_emb, hproj_emb]
      right
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ iu, hu⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ iv, hv⟩,
             ⟨l₁, Finset.mem_inter.mpr ⟨hliu, hliv⟩⟩⟩
    | inr l₂ =>
      rcases (sum_inr_mem_figure8Inc u l₂).mp hlu with ⟨ju, rfl, _⟩
      rcases (sum_inr_mem_figure8Inc v l₂).mp hlv with ⟨jv, rfl, _⟩
      left
      have h0 : ∀ j : Fin n, projSite (fig8Emb2 (m := m) j) = 0 := fun j => by
        unfold fig8Emb2; split_ifs <;> rfl
      rw [h0, h0]
  have hLift : ∀ {u v : Fig8Site m n},
      Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ FactorAdj (figure8Inc m n) a b) u v →
      Relation.ReflTransGen (fun a b => a ∈ fig8Pull1 A ∧ b ∈ fig8Pull1 A ∧ FactorAdj (cycleInc m) a b)
        (projSite u) (projSite v) := by
    intro u v hp
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      rcases hStep hab.1 hab.2.1 hab.2.2 with hEq | hAdj
      · exact hEq ▸ ih
      · exact Relation.ReflTransGen.tail ih hAdj
  simpa only [hproj_emb] using hLift (hConn.2 _ he1 _ he2)

/-- Symmetric factor-connectivity preservation for `fig8Pull2`. -/
lemma fig8Pull2_isFactorConn {m n : ℕ} [NeZero m] [NeZero n]
    {A : Finset (Fig8Site m n)} (hConn : IsFactorConn (figure8Inc m n) A)
    (hA : ((none : Fig8Site m n) ∉ A ∧ A ⊆ fig8Lobe2 m n) ∨ fig8Lobe1 m n ⊆ A) :
    IsFactorConn (cycleInc n) (fig8Pull2 A) := by
  have hNE : (fig8Pull2 A).Nonempty := by
    rcases hA with ⟨_, hSub2⟩ | hSup1
    · rcases hConn.1 with ⟨e₀, he₀⟩
      rcases Finset.mem_image.mp (hSub2 he₀) with ⟨j₀, _, rfl⟩
      exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, he₀⟩⟩
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0,
        hSup1 (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp [fig8Emb1, fig8Emb2]⟩)⟩⟩
  refine ⟨hNE, fun j₁ hj₁ j₂ hj₂ => ?_⟩
  have he1 : fig8Emb2 (m := m) j₁ ∈ A := (Finset.mem_filter.mp hj₁).2
  have he2 : fig8Emb2 (m := m) j₂ ∈ A := (Finset.mem_filter.mp hj₂).2
  let projSite : Fig8Site m n → Fin n
    | none => 0
    | some (Sum.inl _) => 0
    | some (Sum.inr j) => j.val
  have hproj_emb : ∀ j : Fin n, projSite (fig8Emb2 (m := m) j) = j := fun j => by
    unfold fig8Emb2
    by_cases h0 : j = 0
    · subst h0; simp only [↓reduceDIte, projSite]
    · simp only [h0, ↓reduceDIte, projSite]
  have hStep : ∀ {u v : Fig8Site m n}, u ∈ A → v ∈ A → FactorAdj (figure8Inc m n) u v →
      projSite u = projSite v ∨
      (projSite u ∈ fig8Pull2 A ∧ projSite v ∈ fig8Pull2 A ∧
        FactorAdj (cycleInc n) (projSite u) (projSite v)) := by
    intro u v hu hv ⟨l, hl⟩
    have hlu := (Finset.mem_inter.mp hl).1
    have hlv := (Finset.mem_inter.mp hl).2
    cases l with
    | inr l₂ =>
      rcases (sum_inr_mem_figure8Inc u l₂).mp hlu with ⟨ju, rfl, hlju⟩
      rcases (sum_inr_mem_figure8Inc v l₂).mp hlv with ⟨jv, rfl, hljv⟩
      rw [hproj_emb, hproj_emb]
      right
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ ju, hu⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ jv, hv⟩,
             ⟨l₂, Finset.mem_inter.mpr ⟨hlju, hljv⟩⟩⟩
    | inl l₁ =>
      rcases (sum_inl_mem_figure8Inc u l₁).mp hlu with ⟨iu, rfl, _⟩
      rcases (sum_inl_mem_figure8Inc v l₁).mp hlv with ⟨iv, rfl, _⟩
      left
      have h0 : ∀ i : Fin m, projSite (fig8Emb1 (n := n) i) = 0 := fun i => by
        unfold fig8Emb1; split_ifs <;> rfl
      rw [h0, h0]
  have hLift : ∀ {u v : Fig8Site m n},
      Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ FactorAdj (figure8Inc m n) a b) u v →
      Relation.ReflTransGen (fun a b => a ∈ fig8Pull2 A ∧ b ∈ fig8Pull2 A ∧ FactorAdj (cycleInc n) a b)
        (projSite u) (projSite v) := by
    intro u v hp
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      rcases hStep hab.1 hab.2.1 hab.2.2 with hEq | hAdj
      · exact hEq ▸ ih
      · exact Relation.ReflTransGen.tail ih hAdj
  simpa only [hproj_emb] using hLift (hConn.2 _ he1 _ he2)

/-- Contract the entire second lobe of a figure-eight network into the shared hub, producing a
network on `cycleInc m` over `Dom₁ l := Dom (Sum.inl l)`. -/
noncomputable def contractLobe2 {K : Type} [Field K] {m n : ℕ} [NeZero m] [NeZero n]
    {Dom : Fig8Leg m n → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fig8Site m n, HNTensorK K Dom (figure8Inc m n e)) :
    ∀ i : Fin m, HNTensorK K (fun l : Fin m => Dom (Sum.inl l)) (cycleInc m i) :=
  fun i x =>
    if hi : i = 0 then
      ∑ w : ∀ l : Fin n, Dom (Sum.inr l),
        T none (fun l =>
          match l with
          | ⟨Sum.inl l₁, hl₁⟩ =>
            x ⟨l₁, by
              subst hi
              simpa [figure8Inc] using hl₁⟩
          | ⟨Sum.inr l₂, _⟩ => w l₂) *
        ∏ j : {j : Fin n // j ≠ 0},
          T (some (Sum.inr j)) (fun l =>
            match l with
            | ⟨Sum.inl _, hl⟩ => False.elim (by simp [figure8Inc] at hl)
            | ⟨Sum.inr l₂, _⟩ => w l₂)
    else
      T (some (Sum.inl ⟨i, hi⟩)) (fun l =>
        match l with
        | ⟨Sum.inl l₁, hl₁⟩ => x ⟨l₁, by simpa [figure8Inc] using hl₁⟩
        | ⟨Sum.inr _, hl⟩ => False.elim (by simp [figure8Inc] at hl))

/-- Symmetric contraction of the entire first lobe into the hub, producing a network on `cycleInc n`. -/
noncomputable def contractLobe1 {K : Type} [Field K] {m n : ℕ} [NeZero m] [NeZero n]
    {Dom : Fig8Leg m n → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fig8Site m n, HNTensorK K Dom (figure8Inc m n e)) :
    ∀ j : Fin n, HNTensorK K (fun l : Fin n => Dom (Sum.inr l)) (cycleInc n j) :=
  fun j x =>
    if hj : j = 0 then
      ∑ w : ∀ l : Fin m, Dom (Sum.inl l),
        T none (fun l =>
          match l with
          | ⟨Sum.inl l₁, _⟩ => w l₁
          | ⟨Sum.inr l₂, hl₂⟩ =>
            x ⟨l₂, by
              subst hj
              simpa [figure8Inc] using hl₂⟩) *
        ∏ i : {i : Fin m // i ≠ 0},
          T (some (Sum.inl i)) (fun l =>
            match l with
            | ⟨Sum.inl l₁, _⟩ => w l₁
            | ⟨Sum.inr _, hl⟩ => False.elim (by simp [figure8Inc] at hl))
    else
      T (some (Sum.inr ⟨j, hj⟩)) (fun l =>
        match l with
        | ⟨Sum.inl _, hl⟩ => False.elim (by simp [figure8Inc] at hl)
        | ⟨Sum.inr l₂, hl₂⟩ => x ⟨l₂, by simpa [figure8Inc] using hl₂⟩)

/-- **Closed-Lobe Partial Contraction (`closedLobe_partialContract`):**
For any subset `A` of `figure8Inc m n` that either avoids the hub inside lobe 1 or closes all of
lobe 2, its exact-boundary contraction on `figure8Inc m n` equals the exact-boundary contraction
of `contractLobe2 T` on `cycleInc m` at `fig8Pull1 A`! -/
theorem closedLobe_partialContract {K : Type} [Field K] {m n : ℕ} [NeZero m] [NeZero n]
    {Dom : Fig8Leg m n → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fig8Site m n, HNTensorK K Dom (figure8Inc m n e))
    (A : Finset (Fig8Site m n))
    (hA : ((none : Fig8Site m n) ∉ A ∧ A ⊆ fig8Lobe1 m n) ∨ fig8Lobe2 m n ⊆ A)
    (x : LegAssign Dom (boundaryLegs (figure8Inc m n) A)) :
    evalSubTNK (figure8Inc m n) T A (boundaryLegs (figure8Inc m n) A) x =
      evalSubTNK (cycleInc m) (contractLobe2 T) (fig8Pull1 A)
        (boundaryLegs (cycleInc m) (fig8Pull1 A))
        (fun l => x ⟨Sum.inl l.val, by
          rw [fig8_boundaryLegs_proj1 hA]
          exact Finset.mem_map.mpr ⟨l.val, l.2, rfl⟩⟩) := by
  let O := boundaryLegs (figure8Inc m n) A
  let O₁ := boundaryLegs (cycleInc m) (fig8Pull1 A)
  have hOeq : O = O₁.map ⟨Sum.inl, Sum.inl_injective⟩ := fig8_boundaryLegs_proj1 hA
  let x₁ : LegAssign (fun l : Fin m => Dom (Sum.inl l)) O₁ :=
    fun l => x ⟨Sum.inl l.val, by rw [fig8_boundaryLegs_proj1 hA]; exact Finset.mem_map.mpr ⟨l.val, l.2, rfl⟩⟩
  have hBi1 : ∀ l₁ : Fin m, Sum.inl l₁ ∈ A.biUnion (figure8Inc m n) ↔
      l₁ ∈ (fig8Pull1 A).biUnion (cycleInc m) := by
    intro l₁
    simp only [Finset.mem_biUnion, sum_inl_mem_figure8Inc, fig8Pull1, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, heA, i, rfl, hli⟩; exact ⟨i, heA, hli⟩
    · rintro ⟨i, hiA, hli⟩; exact ⟨fig8Emb1 i, hiA, i, rfl, hli⟩
  have hO1 : ∀ l₁ : Fin m, Sum.inl l₁ ∈ O ↔ l₁ ∈ O₁ := by
    intro l₁
    rw [hOeq]
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right]
  have hO2 : ∀ l₂ : Fin n, Sum.inr l₂ ∉ O := by
    intro l₂ h
    rw [hOeq] at h
    rcases Finset.mem_map.mp h with ⟨_, _, hEq⟩
    cases hEq
  rcases hA with ⟨hNoHub, hSub1⟩ | hSup2
  · -- Case 1: off-hub subset of lobe 1 (`none ∉ A`, `A ⊆ fig8Lobe1 m n`).
    have hBi2 : ∀ l₂ : Fin n, Sum.inr l₂ ∉ A.biUnion (figure8Inc m n) := by
      intro l₂ h
      rcases Finset.mem_biUnion.mp h with ⟨e, heA, hle⟩
      rcases (sum_inr_mem_figure8Inc e l₂).mp hle with ⟨j, rfl, _⟩
      by_cases hj : j = 0
      · subst hj; exact hNoHub (by simpa [fig8Emb2] using heA)
      · have h1 := (mem_fig8Lobe1_iff _).mp (hSub1 heA)
        simp only [fig8Emb2, hj, ↓reduceDIte, reduceCtorEq, false_or] at h1
        rcases h1 with ⟨_, hc⟩; cases hc
    let eW : LegAssign Dom ((A.biUnion (figure8Inc m n)) \ O) ≃
        LegAssign (fun l : Fin m => Dom (Sum.inl l)) (((fig8Pull1 A).biUnion (cycleInc m)) \ O₁) :=
      { toFun := fun w l =>
          w ⟨Sum.inl l.val, Finset.mem_sdiff.mpr
            ⟨(hBi1 l.val).mpr (Finset.mem_sdiff.mp l.2).1,
             fun h => (Finset.mem_sdiff.mp l.2).2 ((hO1 l.val).mp h)⟩⟩
        invFun := fun w l =>
          match l with
          | ⟨Sum.inl l₁, hl₁⟩ =>
            w ⟨l₁, Finset.mem_sdiff.mpr
              ⟨(hBi1 l₁).mp (Finset.mem_sdiff.mp hl₁).1,
               fun h => (Finset.mem_sdiff.mp hl₁).2 ((hO1 l₁).mpr h)⟩⟩
          | ⟨Sum.inr l₂, hl₂⟩ => False.elim (hBi2 l₂ (Finset.mem_sdiff.mp hl₂).1)
        left_inv := fun w => by
          funext ⟨l, hl⟩
          cases l with
          | inl l₁ => rfl
          | inr l₂ => exact False.elim (hBi2 l₂ (Finset.mem_sdiff.mp hl).1)
        right_inv := fun w => by funext l; rfl }
    let eFac : ↥A ≃ ↥(fig8Pull1 A) :=
      { toFun := fun e =>
          match e with
          | ⟨none, h⟩ => False.elim (hNoHub h)
          | ⟨some (Sum.inl i), h⟩ =>
            ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [fig8Emb1, i.2] using h⟩⟩
          | ⟨some (Sum.inr j), h⟩ =>
            False.elim (by
              have h1 := (mem_fig8Lobe1_iff _).mp (hSub1 h)
              rcases h1 with hc | ⟨_, hc⟩ <;> cases hc)
        invFun := fun i => ⟨fig8Emb1 i.val, (Finset.mem_filter.mp i.2).2⟩
        left_inv := fun e => by
          rcases e with ⟨e, he⟩
          cases e with
          | none => exact False.elim (hNoHub he)
          | some s =>
            cases s with
            | inl i => exact Subtype.ext (by simp only [fig8Emb1, i.2, ↓reduceDIte])
            | inr j =>
              exfalso
              have h1 := (mem_fig8Lobe1_iff _).mp (hSub1 he)
              rcases h1 with hc | ⟨_, hc⟩ <;> cases hc
        right_inv := fun i => by
          have hi0 : i.val ≠ 0 := by
            intro h0
            have hm := (Finset.mem_filter.mp i.2).2
            rw [h0] at hm
            exact hNoHub (by simpa [fig8Emb1] using hm)
          exact Subtype.ext (by simp only [fig8Emb1, hi0, ↓reduceDIte]) }
    unfold evalSubTNK
    rw [← Equiv.sum_comp eW.symm]
    apply Finset.sum_congr rfl; intro w₁ _
    rw [← Equiv.prod_comp eFac.symm]
    apply Finset.prod_congr rfl; intro i _
    have hi0 : i.val ≠ 0 := by
      intro h0
      have hm := (Finset.mem_filter.mp i.2).2
      rw [h0] at hm
      exact hNoHub (by simpa [fig8Emb1] using hm)
    change T (fig8Emb1 i.val) _ = contractLobe2 T i.val _
    unfold contractLobe2
    simp only [hi0, ↓reduceDIte]
    have hT : ∀ (e₁ e₂ : Fig8Site m n) (_ : e₁ = e₂)
        (a : LegAssign Dom (figure8Inc m n e₁)) (b : LegAssign Dom (figure8Inc m n e₂)),
        (∀ l (hl₁ : l ∈ figure8Inc m n e₁) (hl₂ : l ∈ figure8Inc m n e₂), a ⟨l, hl₁⟩ = b ⟨l, hl₂⟩) →
        T e₁ a = T e₂ b := by
      rintro e₁ _ rfl a b h; exact congrArg (T e₁) (funext fun l => h l.val l.2 l.2)
    apply hT (fig8Emb1 i.val) (some (Sum.inl ⟨i.val, hi0⟩)) (by simp [fig8Emb1, hi0])
    intro l hl₁ hl₂
    cases l with
    | inl l₁ =>
      by_cases hlO : (Sum.inl l₁ : Fig8Leg m n) ∈ boundaryLegs (figure8Inc m n) A
      · have hlO1 : l₁ ∈ boundaryLegs (cycleInc m) (fig8Pull1 A) := (hO1 l₁).mp hlO
        simp only [hlO, hlO1, ↓reduceDIte]
      · have hlO1 : l₁ ∉ boundaryLegs (cycleInc m) (fig8Pull1 A) := fun h => hlO ((hO1 l₁).mpr h)
        simp only [hlO, hlO1, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk]
    | inr l₂ => exact False.elim (by simp [figure8Inc] at hl₂)
  · -- Case 2: hub premise closing lobe 2 (`fig8Lobe2 m n ⊆ A`).
    have hBi2 : ∀ l₂ : Fin n, Sum.inr l₂ ∈ A.biUnion (figure8Inc m n) := fun l₂ =>
      Finset.mem_biUnion.mpr ⟨fig8Emb2 l₂,
        hSup2 (Finset.mem_image.mpr ⟨l₂, Finset.mem_univ l₂, rfl⟩),
        (sum_inr_mem_figure8Inc _ _).mpr ⟨l₂, rfl, by simp [cycleInc]⟩⟩
    have hHubA : (none : Fig8Site m n) ∈ A :=
      hSup2 (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp [fig8Emb2]⟩)
    have h0Pull : (0 : Fin m) ∈ fig8Pull1 A :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simpa [fig8Emb1] using hHubA⟩
    let eW : LegAssign Dom ((A.biUnion (figure8Inc m n)) \ O) ≃
        LegAssign (fun l : Fin m => Dom (Sum.inl l)) (((fig8Pull1 A).biUnion (cycleInc m)) \ O₁) ×
        (∀ l₂ : Fin n, Dom (Sum.inr l₂)) :=
      { toFun := fun w =>
          (fun l => w ⟨Sum.inl l.val, Finset.mem_sdiff.mpr
            ⟨(hBi1 l.val).mpr (Finset.mem_sdiff.mp l.2).1,
             fun h => (Finset.mem_sdiff.mp l.2).2 ((hO1 l.val).mp h)⟩⟩,
           fun l₂ => w ⟨Sum.inr l₂, Finset.mem_sdiff.mpr ⟨hBi2 l₂, hO2 l₂⟩⟩)
        invFun := fun ⟨w₁, w₂⟩ l =>
          match l with
          | ⟨Sum.inl l₁, hl₁⟩ =>
            w₁ ⟨l₁, Finset.mem_sdiff.mpr
              ⟨(hBi1 l₁).mp (Finset.mem_sdiff.mp hl₁).1,
               fun h => (Finset.mem_sdiff.mp hl₁).2 ((hO1 l₁).mpr h)⟩⟩
          | ⟨Sum.inr l₂, _⟩ => w₂ l₂
        left_inv := fun w => by
          funext ⟨l, hl⟩; cases l <;> rfl
        right_inv := fun ⟨w₁, w₂⟩ => Prod.ext (funext fun _ => rfl) (funext fun _ => rfl) }
    let A1Rest : Finset (Fin m) := (fig8Pull1 A).erase 0
    let eFac : ↥A ≃ Unit ⊕ ↥A1Rest ⊕ {j : Fin n // j ≠ 0} :=
      { toFun := fun e =>
          match e with
          | ⟨none, _⟩ => Sum.inl ()
          | ⟨some (Sum.inl i), h⟩ =>
            Sum.inr (Sum.inl ⟨i.val, Finset.mem_erase.mpr
              ⟨i.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [fig8Emb1, i.2] using h⟩⟩⟩)
          | ⟨some (Sum.inr j), _⟩ => Sum.inr (Sum.inr j)
        invFun := fun s =>
          match s with
          | Sum.inl () => ⟨none, hHubA⟩
          | Sum.inr (Sum.inl i) =>
            ⟨some (Sum.inl ⟨i.val, (Finset.mem_erase.mp i.2).1⟩), by
              have hm := (Finset.mem_filter.mp (Finset.mem_erase.mp i.2).2).2
              simpa [fig8Emb1, (Finset.mem_erase.mp i.2).1] using hm⟩
          | Sum.inr (Sum.inr j) =>
            ⟨some (Sum.inr j), hSup2 (Finset.mem_image.mpr
              ⟨j.val, Finset.mem_univ _, by simp [fig8Emb2, j.2]⟩)⟩
        left_inv := fun ⟨e, he⟩ => by
          cases e with
          | none => rfl
          | some s =>
            cases s with
            | inl i => rfl
            | inr j => rfl
        right_inv := fun s => by
          rcases s with ⟨⟩ | (⟨i, hi⟩ | ⟨j, hj⟩) <;> rfl }
    unfold evalSubTNK
    rw [← Equiv.sum_comp eW.symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro w₁ _
    have hRHS :
        (∏ e : ↥(fig8Pull1 A),
          contractLobe2 T e.val (fun l =>
            if h : l.val ∈ O₁ then x₁ ⟨l.val, h⟩
            else w₁ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
        contractLobe2 T 0 (fun l =>
            if h : l.val ∈ O₁ then x₁ ⟨l.val, h⟩
            else w₁ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨0, h0Pull, l.2⟩, h⟩⟩) *
        ∏ i : ↥A1Rest,
          contractLobe2 T i.val (fun l =>
            if h : l.val ∈ O₁ then x₁ ⟨l.val, h⟩
            else w₁ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨i.val, (Finset.mem_erase.mp i.2).2, l.2⟩, h⟩⟩) := by
      let eP : ↥(fig8Pull1 A) ≃ Unit ⊕ ↥A1Rest :=
        { toFun := fun i =>
            if h : i.val = 0 then Sum.inl ()
            else Sum.inr ⟨i.val, Finset.mem_erase.mpr ⟨h, i.2⟩⟩
          invFun := fun s =>
            match s with
            | Sum.inl () => ⟨0, h0Pull⟩
            | Sum.inr i => ⟨i.val, (Finset.mem_erase.mp i.2).2⟩
          left_inv := fun i => by
            by_cases h : i.val = 0
            · simp only [h, ↓reduceDIte]; exact Subtype.ext h.symm
            · simp only [h, ↓reduceDIte]
          right_inv := fun s => by
            cases s with
            | inl u => cases u; simp only [↓reduceDIte]
            | inr i => simp only [(Finset.mem_erase.mp i.2).1, ↓reduceDIte] }
      rw [← Equiv.prod_comp eP.symm, Fintype.prod_sum_type, Fintype.prod_unique]
      rfl
    rw [hRHS]
    have hHubDef : contractLobe2 T 0 (fun l =>
        if h : l.val ∈ O₁ then x₁ ⟨l.val, h⟩
        else w₁ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨0, h0Pull, l.2⟩, h⟩⟩) =
      ∑ w₂ : ∀ l : Fin n, Dom (Sum.inr l),
        T none (fun l =>
          match l with
          | ⟨Sum.inl l₁, hl₁⟩ =>
            if h : l₁ ∈ O₁ then x₁ ⟨l₁, h⟩
            else w₁ ⟨l₁, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨0, h0Pull, by simpa [figure8Inc] using hl₁⟩, h⟩⟩
          | ⟨Sum.inr l₂, _⟩ => w₂ l₂) *
        ∏ j : {j : Fin n // j ≠ 0},
          T (some (Sum.inr j)) (fun l =>
            match l with
            | ⟨Sum.inl _, hl⟩ => False.elim (by simp [figure8Inc] at hl)
            | ⟨Sum.inr l₂, _⟩ => w₂ l₂) := by
      simp only [contractLobe2, ↓reduceDIte]
    rw [hHubDef, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro w₂ _
    rw [← Equiv.prod_comp eFac.symm, Fintype.prod_sum_type, Fintype.prod_unique,
        Fintype.prod_sum_type]
    have hHubEq :
        T none (fun l =>
          if h : l.val ∈ O then x ⟨l.val, h⟩
          else eW.symm (w₁, w₂) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨none, hHubA, l.2⟩, h⟩⟩) =
        T none (fun l =>
          match l with
          | ⟨Sum.inl l₁, hl₁⟩ =>
            if h : l₁ ∈ O₁ then x₁ ⟨l₁, h⟩
            else w₁ ⟨l₁, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨0, h0Pull, by simpa [figure8Inc] using hl₁⟩, h⟩⟩
          | ⟨Sum.inr l₂, _⟩ => w₂ l₂) := by
      apply congrArg (T none); funext ⟨l, hl⟩
      cases l with
      | inl l₁ =>
        by_cases hlO : Sum.inl l₁ ∈ O
        · have hlO1 : l₁ ∈ O₁ := (hO1 l₁).mp hlO
          simp only [hlO, hlO1, ↓reduceDIte, x₁]
        · have hlO1 : l₁ ∉ O₁ := fun h => hlO ((hO1 l₁).mpr h)
          simp only [hlO, hlO1, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk]
      | inr l₂ =>
        simp only [hO2 l₂, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk]
    have hRest1Eq :
        (∏ i : ↥A1Rest,
          T (some (Sum.inl ⟨i.val, (Finset.mem_erase.mp i.2).1⟩)) (fun l =>
            if h : l.val ∈ O then x ⟨l.val, h⟩
            else eW.symm (w₁, w₂) ⟨l.val, Finset.mem_sdiff.mpr
              ⟨Finset.mem_biUnion.mpr ⟨some (Sum.inl ⟨i.val, (Finset.mem_erase.mp i.2).1⟩),
                (by
                  have hm := (Finset.mem_filter.mp (Finset.mem_erase.mp i.2).2).2
                  simpa [fig8Emb1, (Finset.mem_erase.mp i.2).1] using hm), l.2⟩, h⟩⟩)) =
        ∏ i : ↥A1Rest,
          contractLobe2 T i.val (fun l =>
            if h : l.val ∈ O₁ then x₁ ⟨l.val, h⟩
            else w₁ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨i.val, (Finset.mem_erase.mp i.2).2, l.2⟩, h⟩⟩) := by
      apply Finset.prod_congr rfl; intro i _
      have hi0 : i.val ≠ 0 := (Finset.mem_erase.mp i.2).1
      simp only [contractLobe2, hi0, ↓reduceDIte]
      apply congrArg (T (some (Sum.inl ⟨i.val, hi0⟩))); funext ⟨l, hl⟩
      cases l with
      | inl l₁ =>
        by_cases hlO : Sum.inl l₁ ∈ O
        · have hlO1 : l₁ ∈ O₁ := (hO1 l₁).mp hlO
          simp only [hlO, hlO1, ↓reduceDIte, x₁]
        · have hlO1 : l₁ ∉ O₁ := fun h => hlO ((hO1 l₁).mpr h)
          simp only [hlO, hlO1, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk]
      | inr l₂ => exact False.elim (by simp [figure8Inc] at hl)
    have hRest2Eq :
        (∏ j : {j : Fin n // j ≠ 0},
          T (some (Sum.inr j)) (fun l =>
            if h : l.val ∈ O then x ⟨l.val, h⟩
            else eW.symm (w₁, w₂) ⟨l.val, Finset.mem_sdiff.mpr
              ⟨Finset.mem_biUnion.mpr ⟨some (Sum.inr j),
                hSup2 (Finset.mem_image.mpr ⟨j.val, Finset.mem_univ _, by simp [fig8Emb2, j.2]⟩), l.2⟩, h⟩⟩)) =
        ∏ j : {j : Fin n // j ≠ 0},
          T (some (Sum.inr j)) (fun l =>
            match l with
            | ⟨Sum.inl _, hl⟩ => False.elim (by simp [figure8Inc] at hl)
            | ⟨Sum.inr l₂, _⟩ => w₂ l₂) := by
      apply Finset.prod_congr rfl; intro j _
      apply congrArg (T (some (Sum.inr j))); funext ⟨l, hl⟩
      cases l with
      | inl l₁ => exact False.elim (by simp [figure8Inc] at hl)
      | inr l₂ => simp only [hO2 l₂, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk]
    dsimp only [eFac, Equiv.coe_fn_symm_mk]
    rw [hHubEq, hRest1Eq, hRest2Eq]
    ring

/-- Symmetric partial-contraction theorem for lobe 1 (`contractLobe1`). -/
theorem closedLobe_partialContract_lobe1 {K : Type} [Field K] {m n : ℕ} [NeZero m] [NeZero n]
    {Dom : Fig8Leg m n → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fig8Site m n, HNTensorK K Dom (figure8Inc m n e))
    (A : Finset (Fig8Site m n))
    (hA : ((none : Fig8Site m n) ∉ A ∧ A ⊆ fig8Lobe2 m n) ∨ fig8Lobe1 m n ⊆ A)
    (x : LegAssign Dom (boundaryLegs (figure8Inc m n) A)) :
    evalSubTNK (figure8Inc m n) T A (boundaryLegs (figure8Inc m n) A) x =
      evalSubTNK (cycleInc n) (contractLobe1 T) (fig8Pull2 A)
        (boundaryLegs (cycleInc n) (fig8Pull2 A))
        (fun l => x ⟨Sum.inr l.val, by
          rw [fig8_boundaryLegs_proj2 hA]
          exact Finset.mem_map.mpr ⟨l.val, l.2, rfl⟩⟩) := by
  let O := boundaryLegs (figure8Inc m n) A
  let O₂ := boundaryLegs (cycleInc n) (fig8Pull2 A)
  have hOeq : O = O₂.map ⟨Sum.inr, Sum.inr_injective⟩ := fig8_boundaryLegs_proj2 hA
  let x₂ : LegAssign (fun l : Fin n => Dom (Sum.inr l)) O₂ :=
    fun l => x ⟨Sum.inr l.val, by rw [fig8_boundaryLegs_proj2 hA]; exact Finset.mem_map.mpr ⟨l.val, l.2, rfl⟩⟩
  have hBi2 : ∀ l₂ : Fin n, Sum.inr l₂ ∈ A.biUnion (figure8Inc m n) ↔
      l₂ ∈ (fig8Pull2 A).biUnion (cycleInc n) := by
    intro l₂
    simp only [Finset.mem_biUnion, sum_inr_mem_figure8Inc, fig8Pull2, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, heA, j, rfl, hlj⟩; exact ⟨j, heA, hlj⟩
    · rintro ⟨j, hjA, hlj⟩; exact ⟨fig8Emb2 j, hjA, j, rfl, hlj⟩
  have hO2 : ∀ l₂ : Fin n, Sum.inr l₂ ∈ O ↔ l₂ ∈ O₂ := by
    intro l₂
    rw [hOeq]
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inr.injEq, exists_eq_right]
  have hO1 : ∀ l₁ : Fin m, Sum.inl l₁ ∉ O := by
    intro l₁ h
    rw [hOeq] at h
    rcases Finset.mem_map.mp h with ⟨_, _, hEq⟩
    cases hEq
  rcases hA with ⟨hNoHub, hSub2⟩ | hSup1
  · have hBi1 : ∀ l₁ : Fin m, Sum.inl l₁ ∉ A.biUnion (figure8Inc m n) := by
      intro l₁ h
      rcases Finset.mem_biUnion.mp h with ⟨e, heA, hle⟩
      rcases (sum_inl_mem_figure8Inc e l₁).mp hle with ⟨i, rfl, _⟩
      by_cases hi : i = 0
      · subst hi; exact hNoHub (by simpa [fig8Emb1] using heA)
      · have h2 := (mem_fig8Lobe2_iff _).mp (hSub2 heA)
        simp only [fig8Emb1, hi, ↓reduceDIte, reduceCtorEq, false_or] at h2
        rcases h2 with ⟨_, hc⟩; cases hc
    let eW : LegAssign Dom ((A.biUnion (figure8Inc m n)) \ O) ≃
        LegAssign (fun l : Fin n => Dom (Sum.inr l)) (((fig8Pull2 A).biUnion (cycleInc n)) \ O₂) :=
      { toFun := fun w l =>
          w ⟨Sum.inr l.val, Finset.mem_sdiff.mpr
            ⟨(hBi2 l.val).mpr (Finset.mem_sdiff.mp l.2).1,
             fun h => (Finset.mem_sdiff.mp l.2).2 ((hO2 l.val).mp h)⟩⟩
        invFun := fun w l =>
          match l with
          | ⟨Sum.inl l₁, hl₁⟩ => False.elim (hBi1 l₁ (Finset.mem_sdiff.mp hl₁).1)
          | ⟨Sum.inr l₂, hl₂⟩ =>
            w ⟨l₂, Finset.mem_sdiff.mpr
              ⟨(hBi2 l₂).mp (Finset.mem_sdiff.mp hl₂).1,
               fun h => (Finset.mem_sdiff.mp hl₂).2 ((hO2 l₂).mpr h)⟩⟩
        left_inv := fun w => by
          funext ⟨l, hl⟩
          cases l with
          | inl l₁ => exact False.elim (hBi1 l₁ (Finset.mem_sdiff.mp hl).1)
          | inr l₂ => rfl
        right_inv := fun w => by funext l; rfl }
    let eFac : ↥A ≃ ↥(fig8Pull2 A) :=
      { toFun := fun e =>
          match e with
          | ⟨none, h⟩ => False.elim (hNoHub h)
          | ⟨some (Sum.inl i), h⟩ =>
            False.elim (by
              have h2 := (mem_fig8Lobe2_iff _).mp (hSub2 h)
              rcases h2 with hc | ⟨_, hc⟩ <;> cases hc)
          | ⟨some (Sum.inr j), h⟩ =>
            ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [fig8Emb2, j.2] using h⟩⟩
        invFun := fun j => ⟨fig8Emb2 j.val, (Finset.mem_filter.mp j.2).2⟩
        left_inv := fun ⟨e, he⟩ => by
          cases e with
          | none => exact False.elim (hNoHub he)
          | some s =>
            cases s with
            | inl i =>
              exfalso
              have h2 := (mem_fig8Lobe2_iff _).mp (hSub2 he)
              rcases h2 with hc | ⟨_, hc⟩ <;> cases hc
            | inr j => exact Subtype.ext (by simp only [fig8Emb2, j.2, ↓reduceDIte])
        right_inv := fun j => by
          have hj0 : j.val ≠ 0 := by
            intro h0
            have hm := (Finset.mem_filter.mp j.2).2
            rw [h0] at hm
            exact hNoHub (by simpa [fig8Emb2] using hm)
          exact Subtype.ext (by simp only [fig8Emb2, hj0, ↓reduceDIte]) }
    unfold evalSubTNK
    rw [← Equiv.sum_comp eW.symm]
    apply Finset.sum_congr rfl; intro w₂ _
    rw [← Equiv.prod_comp eFac.symm]
    apply Finset.prod_congr rfl; intro j _
    have hj0 : j.val ≠ 0 := by
      intro h0
      have hm := (Finset.mem_filter.mp j.2).2
      rw [h0] at hm
      exact hNoHub (by simpa [fig8Emb2] using hm)
    change T (fig8Emb2 j.val) _ = contractLobe1 T j.val _
    unfold contractLobe1
    simp only [hj0, ↓reduceDIte]
    have hT : ∀ (e₁ e₂ : Fig8Site m n) (_ : e₁ = e₂)
        (a : LegAssign Dom (figure8Inc m n e₁)) (b : LegAssign Dom (figure8Inc m n e₂)),
        (∀ l (hl₁ : l ∈ figure8Inc m n e₁) (hl₂ : l ∈ figure8Inc m n e₂), a ⟨l, hl₁⟩ = b ⟨l, hl₂⟩) →
        T e₁ a = T e₂ b := by
      rintro e₁ _ rfl a b h; exact congrArg (T e₁) (funext fun l => h l.val l.2 l.2)
    apply hT (fig8Emb2 j.val) (some (Sum.inr ⟨j.val, hj0⟩)) (by simp [fig8Emb2, hj0])
    intro l hl₁ hl₂
    cases l with
    | inl l₁ => exact False.elim (by simp [figure8Inc] at hl₂)
    | inr l₂ =>
      by_cases hlO : (Sum.inr l₂ : Fig8Leg m n) ∈ boundaryLegs (figure8Inc m n) A
      · have hlO2 : l₂ ∈ boundaryLegs (cycleInc n) (fig8Pull2 A) := (hO2 l₂).mp hlO
        simp only [hlO, hlO2, ↓reduceDIte]
      · have hlO2 : l₂ ∉ boundaryLegs (cycleInc n) (fig8Pull2 A) := fun h => hlO ((hO2 l₂).mpr h)
        simp only [hlO, hlO2, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk]
  · have hBi1 : ∀ l₁ : Fin m, Sum.inl l₁ ∈ A.biUnion (figure8Inc m n) := fun l₁ =>
      Finset.mem_biUnion.mpr ⟨fig8Emb1 l₁,
        hSup1 (Finset.mem_image.mpr ⟨l₁, Finset.mem_univ l₁, rfl⟩),
        (sum_inl_mem_figure8Inc _ _).mpr ⟨l₁, rfl, by simp [cycleInc]⟩⟩
    have hHubA : (none : Fig8Site m n) ∈ A :=
      hSup1 (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp [fig8Emb1]⟩)
    have h0Pull : (0 : Fin n) ∈ fig8Pull2 A :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simpa [fig8Emb2] using hHubA⟩
    let eW : LegAssign Dom ((A.biUnion (figure8Inc m n)) \ O) ≃
        LegAssign (fun l : Fin n => Dom (Sum.inr l)) (((fig8Pull2 A).biUnion (cycleInc n)) \ O₂) ×
        (∀ l₁ : Fin m, Dom (Sum.inl l₁)) :=
      { toFun := fun w =>
          (fun l => w ⟨Sum.inr l.val, Finset.mem_sdiff.mpr
            ⟨(hBi2 l.val).mpr (Finset.mem_sdiff.mp l.2).1,
             fun h => (Finset.mem_sdiff.mp l.2).2 ((hO2 l.val).mp h)⟩⟩,
           fun l₁ => w ⟨Sum.inl l₁, Finset.mem_sdiff.mpr ⟨hBi1 l₁, hO1 l₁⟩⟩)
        invFun := fun ⟨w₂, w₁⟩ l =>
          match l with
          | ⟨Sum.inl l₁, _⟩ => w₁ l₁
          | ⟨Sum.inr l₂, hl₂⟩ =>
            w₂ ⟨l₂, Finset.mem_sdiff.mpr
              ⟨(hBi2 l₂).mp (Finset.mem_sdiff.mp hl₂).1,
               fun h => (Finset.mem_sdiff.mp hl₂).2 ((hO2 l₂).mpr h)⟩⟩
        left_inv := fun w => by funext ⟨l, hl⟩; cases l <;> rfl
        right_inv := fun ⟨w₂, w₁⟩ => Prod.ext (funext fun _ => rfl) (funext fun _ => rfl) }
    let A2Rest : Finset (Fin n) := (fig8Pull2 A).erase 0
    let eFac : ↥A ≃ Unit ⊕ ↥A2Rest ⊕ {i : Fin m // i ≠ 0} :=
      { toFun := fun e =>
          match e with
          | ⟨none, _⟩ => Sum.inl ()
          | ⟨some (Sum.inr j), h⟩ =>
            Sum.inr (Sum.inl ⟨j.val, Finset.mem_erase.mpr
              ⟨j.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [fig8Emb2, j.2] using h⟩⟩⟩)
          | ⟨some (Sum.inl i), _⟩ => Sum.inr (Sum.inr i)
        invFun := fun s =>
          match s with
          | Sum.inl () => ⟨none, hHubA⟩
          | Sum.inr (Sum.inl j) =>
            ⟨some (Sum.inr ⟨j.val, (Finset.mem_erase.mp j.2).1⟩), by
              have hm := (Finset.mem_filter.mp (Finset.mem_erase.mp j.2).2).2
              simpa [fig8Emb2, (Finset.mem_erase.mp j.2).1] using hm⟩
          | Sum.inr (Sum.inr i) =>
            ⟨some (Sum.inl i), hSup1 (Finset.mem_image.mpr
              ⟨i.val, Finset.mem_univ _, by simp [fig8Emb1, i.2]⟩)⟩
        left_inv := fun ⟨e, _⟩ => by
          cases e with
          | none => rfl
          | some s => cases s <;> rfl
        right_inv := fun s => by
          rcases s with ⟨⟩ | (⟨j, hj⟩ | ⟨i, hi⟩) <;> rfl }
    unfold evalSubTNK
    rw [← Equiv.sum_comp eW.symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro w₂ _
    have hRHS :
        (∏ e : ↥(fig8Pull2 A),
          contractLobe1 T e.val (fun l =>
            if h : l.val ∈ O₂ then x₂ ⟨l.val, h⟩
            else w₂ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
        contractLobe1 T 0 (fun l =>
            if h : l.val ∈ O₂ then x₂ ⟨l.val, h⟩
            else w₂ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨0, h0Pull, l.2⟩, h⟩⟩) *
        ∏ j : ↥A2Rest,
          contractLobe1 T j.val (fun l =>
            if h : l.val ∈ O₂ then x₂ ⟨l.val, h⟩
            else w₂ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨j.val, (Finset.mem_erase.mp j.2).2, l.2⟩, h⟩⟩) := by
      let eP : ↥(fig8Pull2 A) ≃ Unit ⊕ ↥A2Rest :=
        { toFun := fun j =>
            if h : j.val = 0 then Sum.inl ()
            else Sum.inr ⟨j.val, Finset.mem_erase.mpr ⟨h, j.2⟩⟩
          invFun := fun s =>
            match s with
            | Sum.inl () => ⟨0, h0Pull⟩
            | Sum.inr j => ⟨j.val, (Finset.mem_erase.mp j.2).2⟩
          left_inv := fun j => by
            by_cases h : j.val = 0
            · simp only [h, ↓reduceDIte]; exact Subtype.ext h.symm
            · simp only [h, ↓reduceDIte]
          right_inv := fun s => by
            cases s with
            | inl u => cases u; simp only [↓reduceDIte]
            | inr j => simp only [(Finset.mem_erase.mp j.2).1, ↓reduceDIte] }
      rw [← Equiv.prod_comp eP.symm, Fintype.prod_sum_type, Fintype.prod_unique]
      rfl
    rw [hRHS]
    have hHubDef : contractLobe1 T 0 (fun l =>
        if h : l.val ∈ O₂ then x₂ ⟨l.val, h⟩
        else w₂ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨0, h0Pull, l.2⟩, h⟩⟩) =
      ∑ w₁ : ∀ l : Fin m, Dom (Sum.inl l),
        T none (fun l =>
          match l with
          | ⟨Sum.inl l₁, _⟩ => w₁ l₁
          | ⟨Sum.inr l₂, hl₂⟩ =>
            if h : l₂ ∈ O₂ then x₂ ⟨l₂, h⟩
            else w₂ ⟨l₂, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨0, h0Pull, by simpa [figure8Inc] using hl₂⟩, h⟩⟩) *
        ∏ i : {i : Fin m // i ≠ 0},
          T (some (Sum.inl i)) (fun l =>
            match l with
            | ⟨Sum.inl l₁, _⟩ => w₁ l₁
            | ⟨Sum.inr _, hl⟩ => False.elim (by simp [figure8Inc] at hl)) := by
      simp only [contractLobe1, ↓reduceDIte]
    rw [hHubDef, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro w₁ _
    rw [← Equiv.prod_comp eFac.symm, Fintype.prod_sum_type, Fintype.prod_unique,
        Fintype.prod_sum_type]
    have hHubEq :
        T none (fun l =>
          if h : l.val ∈ O then x ⟨l.val, h⟩
          else eW.symm (w₂, w₁) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨none, hHubA, l.2⟩, h⟩⟩) =
        T none (fun l =>
          match l with
          | ⟨Sum.inl l₁, _⟩ => w₁ l₁
          | ⟨Sum.inr l₂, hl₂⟩ =>
            if h : l₂ ∈ O₂ then x₂ ⟨l₂, h⟩
            else w₂ ⟨l₂, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨0, h0Pull, by simpa [figure8Inc] using hl₂⟩, h⟩⟩) := by
      apply congrArg (T none); funext ⟨l, hl⟩
      cases l with
      | inl l₁ => simp only [hO1 l₁, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk]
      | inr l₂ =>
        by_cases hlO : Sum.inr l₂ ∈ O
        · have hlO2 : l₂ ∈ O₂ := (hO2 l₂).mp hlO
          simp only [hlO, hlO2, ↓reduceDIte, x₂]
        · have hlO2 : l₂ ∉ O₂ := fun h => hlO ((hO2 l₂).mpr h)
          simp only [hlO, hlO2, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk]
    have hRest2Eq :
        (∏ j : ↥A2Rest,
          T (some (Sum.inr ⟨j.val, (Finset.mem_erase.mp j.2).1⟩)) (fun l =>
            if h : l.val ∈ O then x ⟨l.val, h⟩
            else eW.symm (w₂, w₁) ⟨l.val, Finset.mem_sdiff.mpr
              ⟨Finset.mem_biUnion.mpr ⟨some (Sum.inr ⟨j.val, (Finset.mem_erase.mp j.2).1⟩),
                (by
                  have hm := (Finset.mem_filter.mp (Finset.mem_erase.mp j.2).2).2
                  simpa [fig8Emb2, (Finset.mem_erase.mp j.2).1] using hm), l.2⟩, h⟩⟩)) =
        ∏ j : ↥A2Rest,
          contractLobe1 T j.val (fun l =>
            if h : l.val ∈ O₂ then x₂ ⟨l.val, h⟩
            else w₂ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨j.val, (Finset.mem_erase.mp j.2).2, l.2⟩, h⟩⟩) := by
      apply Finset.prod_congr rfl; intro j _
      have hj0 : j.val ≠ 0 := (Finset.mem_erase.mp j.2).1
      simp only [contractLobe1, hj0, ↓reduceDIte]
      apply congrArg (T (some (Sum.inr ⟨j.val, hj0⟩))); funext ⟨l, hl⟩
      cases l with
      | inl l₁ => exact False.elim (by simp [figure8Inc] at hl)
      | inr l₂ =>
        by_cases hlO : Sum.inr l₂ ∈ O
        · have hlO2 : l₂ ∈ O₂ := (hO2 l₂).mp hlO
          simp only [hlO, hlO2, ↓reduceDIte, x₂]
        · have hlO2 : l₂ ∉ O₂ := fun h => hlO ((hO2 l₂).mpr h)
          simp only [hlO, hlO2, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk]
    have hRest1Eq :
        (∏ i : {i : Fin m // i ≠ 0},
          T (some (Sum.inl i)) (fun l =>
            if h : l.val ∈ O then x ⟨l.val, h⟩
            else eW.symm (w₂, w₁) ⟨l.val, Finset.mem_sdiff.mpr
              ⟨Finset.mem_biUnion.mpr ⟨some (Sum.inl i),
                hSup1 (Finset.mem_image.mpr ⟨i.val, Finset.mem_univ _, by simp [fig8Emb1, i.2]⟩), l.2⟩, h⟩⟩)) =
        ∏ i : {i : Fin m // i ≠ 0},
          T (some (Sum.inl i)) (fun l =>
            match l with
            | ⟨Sum.inl l₁, _⟩ => w₁ l₁
            | ⟨Sum.inr _, hl⟩ => False.elim (by simp [figure8Inc] at hl)) := by
      apply Finset.prod_congr rfl; intro i _
      apply congrArg (T (some (Sum.inl i))); funext ⟨l, hl⟩
      cases l with
      | inl l₁ => simp only [hO1 l₁, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk]
      | inr l₂ => exact False.elim (by simp [figure8Inc] at hl)
    dsimp only [eFac, Equiv.coe_fn_symm_mk]
    rw [hHubEq, hRest2Eq, hRest1Eq]
    ring

lemma closedLobe_fullContract_lobe2 {K : Type} [Field K] {m n : ℕ} [NeZero m] [NeZero n]
    {Dom : Fig8Leg m n → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fig8Site m n, HNTensorK K Dom (figure8Inc m n e)) :
    evalFullTNK (figure8Inc m n) T ∅ emptyLegAssign =
      evalFullTNK (cycleInc m) (contractLobe2 T) ∅ emptyLegAssign := by
  have hB : (∅ : Finset (Fig8Leg m n)) = boundaryLegs (figure8Inc m n) Finset.univ :=
    (boundaryLegs_univ _).symm
  have hP : fig8Pull1 (m := m) (n := n) Finset.univ = Finset.univ := by
    ext i; simp [fig8Pull1]
  have hB1 : boundaryLegs (cycleInc m) (fig8Pull1 (m := m) (n := n) Finset.univ) = ∅ := by
    rw [hP]; exact boundaryLegs_univ _
  unfold evalFullTNK
  rw [evalSubTNK_congr_set (figure8Inc m n) T rfl hB emptyLegAssign,
      closedLobe_partialContract T Finset.univ (Or.inr (Finset.subset_univ _)),
      evalSubTNK_congr_set (cycleInc m) (contractLobe2 T) hP hB1]
  exact congrArg _ (legAssign_empty_eq _)

lemma closedLobe_fullContract_lobe1 {K : Type} [Field K] {m n : ℕ} [NeZero m] [NeZero n]
    {Dom : Fig8Leg m n → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fig8Site m n, HNTensorK K Dom (figure8Inc m n e)) :
    evalFullTNK (figure8Inc m n) T ∅ emptyLegAssign =
      evalFullTNK (cycleInc n) (contractLobe1 T) ∅ emptyLegAssign := by
  have hB : (∅ : Finset (Fig8Leg m n)) = boundaryLegs (figure8Inc m n) Finset.univ :=
    (boundaryLegs_univ _).symm
  have hP : fig8Pull2 (m := m) (n := n) Finset.univ = Finset.univ := by
    ext j; simp [fig8Pull2]
  have hB2 : boundaryLegs (cycleInc n) (fig8Pull2 (m := m) (n := n) Finset.univ) = ∅ := by
    rw [hP]; exact boundaryLegs_univ _
  unfold evalFullTNK
  rw [evalSubTNK_congr_set (figure8Inc m n) T rfl hB emptyLegAssign,
      closedLobe_partialContract_lobe1 T Finset.univ (Or.inr (Finset.subset_univ _)),
      evalSubTNK_congr_set (cycleInc n) (contractLobe1 T) hP hB2]
  exact congrArg _ (legAssign_empty_eq _)

/-- Glue two cycle networks `U` on `cycleInc m` and `V` on `cycleInc n` at the shared 4-leg hub
with hub scaling `t⁻¹` (`P_b ⊗ Q_b / T_b`). -/
def glueFig8 {K : Type} [Field K] {m n : ℕ} [NeZero m] [NeZero n]
    {Dom₁ : Fin m → Type} {Dom₂ : Fin n → Type}
    (U : ∀ i : Fin m, HNTensorK K Dom₁ (cycleInc m i))
    (V : ∀ j : Fin n, HNTensorK K Dom₂ (cycleInc n j))
    (t : K) :
    ∀ e : Fig8Site m n, HNTensorK K (Sum.elim Dom₁ Dom₂) (figure8Inc m n e)
  | none => fun x =>
      U 0 (fun l => x ⟨Sum.inl l.val, Finset.mem_union_left _
        (Finset.mem_map.mpr ⟨l.val, l.2, rfl⟩)⟩) *
      V 0 (fun l => x ⟨Sum.inr l.val, Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨l.val, l.2, rfl⟩)⟩) * t⁻¹
  | some (Sum.inl i) => fun x =>
      U i.val (fun l => x ⟨Sum.inl l.val, Finset.mem_map.mpr ⟨l.val, l.2, rfl⟩⟩)
  | some (Sum.inr j) => fun x =>
      V j.val (fun l => x ⟨Sum.inr l.val, Finset.mem_map.mpr ⟨l.val, l.2, rfl⟩⟩)

/-- **Scaled Hub Tensor Partial Trace (`scaledHubTensor_partialTrace`):**
When `evalFullTNK (cycleInc n) V ∅ = t ≠ 0`, contracting lobe 2 of `glueFig8 U V t` recovers `U`
identically (and symmetrically contracting lobe 1 recovers `V` when `evalFullTNK U = t ≠ 0`)! -/
theorem scaledHubTensor_partialTrace {K : Type} [Field K] {m n : ℕ} [NeZero m] [NeZero n]
    {Dom₁ : Fin m → Type} {Dom₂ : Fin n → Type}
    [∀ l, Fintype (Dom₁ l)] [∀ l, Fintype (Dom₂ l)]
    (U : ∀ i : Fin m, HNTensorK K Dom₁ (cycleInc m i))
    (V : ∀ j : Fin n, HNTensorK K Dom₂ (cycleInc n j))
    (t : K) (ht : t ≠ 0)
    (hU : evalFullTNK (cycleInc m) U ∅ emptyLegAssign = t)
    (hV : evalFullTNK (cycleInc n) V ∅ emptyLegAssign = t) :
    contractLobe2 (glueFig8 U V t) = U ∧ contractLobe1 (glueFig8 U V t) = V := by
  have hFullCycle : ∀ {L : ℕ} [NeZero L] {D : Fin L → Type} [∀ l, Fintype (D l)]
      (W : ∀ i : Fin L, HNTensorK K D (cycleInc L i)),
      evalFullTNK (cycleInc L) W ∅ emptyLegAssign =
        ∑ w : ∀ l : Fin L, D l,
          W 0 (fun l => w l.val) * ∏ j : {j : Fin L // j ≠ 0}, W j.val (fun l => w l.val) := by
    intro L _ D _ W
    have hBi : (Finset.univ : Finset (Fin L)).biUnion (cycleInc L) \ ∅ = Finset.univ := by
      ext l
      simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.notMem_empty, not_false_eq_true, and_true, iff_true]
      exact ⟨l, by simp [cycleInc]⟩
    let eW : (∀ l : Fin L, D l) ≃
        LegAssign D ((Finset.univ : Finset (Fin L)).biUnion (cycleInc L) \ ∅) :=
      { toFun := fun w l => w l.val
        invFun := fun w l => w ⟨l, by rw [hBi]; exact Finset.mem_univ l⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eFac : (Unit ⊕ {j : Fin L // j ≠ 0}) ≃ ↥(Finset.univ : Finset (Fin L)) :=
      { toFun := fun s =>
          match s with
          | Sum.inl () => ⟨0, Finset.mem_univ 0⟩
          | Sum.inr j => ⟨j.val, Finset.mem_univ j.val⟩
        invFun := fun i =>
          if h : i.val = 0 then Sum.inl () else Sum.inr ⟨i.val, h⟩
        left_inv := fun s => by
          rcases s with ⟨⟩ | ⟨j, hj⟩
          · simp only [↓reduceDIte]
          · simp only [hj, ↓reduceDIte]
        right_inv := fun i => by
          by_cases h : i.val = 0
          · simp only [h, ↓reduceDIte]; exact Subtype.ext h.symm
          · simp only [h, ↓reduceDIte] }
    unfold evalFullTNK evalSubTNK
    rw [← Equiv.sum_comp eW]
    apply Finset.sum_congr rfl; intro w _
    rw [← Equiv.prod_comp eFac, Fintype.prod_sum_type, Fintype.prod_unique]
    rfl
  constructor
  · funext i x
    unfold contractLobe2
    by_cases hi : i = 0
    · subst hi
      simp only [↓reduceDIte, glueFig8]
      change (∑ w : ∀ l : Fin n, Dom₂ l,
        U 0 x * V 0 (fun l => w l.val) * t⁻¹ *
          ∏ j : {j : Fin n // j ≠ 0}, V j.val (fun l => w l.val)) = U 0 x
      have hFact :
          (∑ w : ∀ l : Fin n, Dom₂ l,
            U 0 x * V 0 (fun l => w l.val) * t⁻¹ *
              ∏ j : {j : Fin n // j ≠ 0}, V j.val (fun l => w l.val)) =
          U 0 x * t⁻¹ *
            ∑ w : ∀ l : Fin n, Dom₂ l,
              V 0 (fun l => w l.val) * ∏ j : {j : Fin n // j ≠ 0}, V j.val (fun l => w l.val) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro w _; ring
      rw [hFact, ← hFullCycle V, hV]
      calc U 0 x * t⁻¹ * t = U 0 x * (t⁻¹ * t) := by ring
        _ = U 0 x * 1 := by rw [inv_mul_cancel₀ ht]
        _ = U 0 x := mul_one _
    · simp only [hi, ↓reduceDIte, glueFig8]
  · funext j x
    unfold contractLobe1
    by_cases hj : j = 0
    · subst hj
      simp only [↓reduceDIte, glueFig8]
      change (∑ w : ∀ l : Fin m, Dom₁ l,
        U 0 (fun l => w l.val) * V 0 x * t⁻¹ *
          ∏ i : {i : Fin m // i ≠ 0}, U i.val (fun l => w l.val)) = V 0 x
      have hFact :
          (∑ w : ∀ l : Fin m, Dom₁ l,
            U 0 (fun l => w l.val) * V 0 x * t⁻¹ *
              ∏ i : {i : Fin m // i ≠ 0}, U i.val (fun l => w l.val)) =
          V 0 x * t⁻¹ *
            ∑ w : ∀ l : Fin m, Dom₁ l,
              U 0 (fun l => w l.val) * ∏ i : {i : Fin m // i ≠ 0}, U i.val (fun l => w l.val) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro w _; ring
      rw [hFact, ← hFullCycle U, hU]
      calc V 0 x * t⁻¹ * t = V 0 x * (t⁻¹ * t) := by ring
        _ = V 0 x * 1 := by rw [inv_mul_cancel₀ ht]
        _ = V 0 x := mul_one _
    · simp only [hj, ↓reduceDIte, glueFig8]

/-- Connectivity of the full cycle `cycleInc L`. -/
lemma cycleInc_isFactorConn_univ (L : ℕ) [NeZero L] :
    IsFactorConn (cycleInc L) Finset.univ := by
  refine ⟨⟨0, Finset.mem_univ 0⟩, fun i _ j _ => ?_⟩
  have hStep : ∀ k : ℕ,
      Relation.ReflTransGen
        (fun u v : Fin L => u ∈ Finset.univ ∧ v ∈ Finset.univ ∧ FactorAdj (cycleInc L) u v)
        i (i + finNat L k) := by
    intro k; induction k with
    | zero => simpa using Relation.ReflTransGen.refl
    | succ k ih =>
      refine Relation.ReflTransGen.tail ih ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
      refine ⟨i + finNat L (k + 1), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · rw [finNat_add, finNat_one, ← add_assoc]
        simp [cycleInc]
      · simp [cycleInc]
  have hk : i + finNat L ((j - i).val) = j := by
    simp only [finNat_val_eq, add_sub_cancel]
  simpa only [hk] using hStep (j - i).val

/-- **Cycle Target Normalization (`cycle_shift_nonzero_targets`):**
Over any field `K` with `(2 : K) ≠ 0`, any separating twin on `cycleInc L` for connected
exact-boundary premises `Q` transforms (by hub scaling + 1-dimensional `blockSum`) into a
separating twin with exact full targets `1` and `2`. -/
theorem cycle_shift_nonzero_targets {K : Type} [Field K] (_h2 : (2 : K) ≠ 0)
    {L : ℕ} [NeZero L]
    (Q : Finset (Finset (Fin L)))
    (hQConn : ∀ A ∈ Q, IsFactorConn (cycleInc L) A)
    (hNot : ¬ HyperTNEntailsK K (cycleInc L) (exactPremSet (cycleInc L) Q)) :
    ∃ (Dom : Fin L → Type) (_ : ∀ l, Fintype (Dom l)) (_ : ∀ l, DecidableEq (Dom l))
      (U₀ U₁ : ∀ i : Fin L, HNTensorK K Dom (cycleInc L i)),
      (∀ A ∈ Q, evalSubTNK (cycleInc L) U₀ A (boundaryLegs (cycleInc L) A) =
        evalSubTNK (cycleInc L) U₁ A (boundaryLegs (cycleInc L) A)) ∧
      evalFullTNK (cycleInc L) U₀ ∅ emptyLegAssign = 1 ∧
      evalFullTNK (cycleInc L) U₁ ∅ emptyLegAssign = 2 := by
  classical
  have hEx : ∃ (Dom₀ : Fin L → Type) (_ : ∀ l, Fintype (Dom₀ l)) (_ : ∀ l, DecidableEq (Dom₀ l))
      (T₀ T₁ : ∀ i : Fin L, HNTensorK K Dom₀ (cycleInc L i)),
      (∀ A ∈ Q, evalSubTNK (cycleInc L) T₀ A (boundaryLegs (cycleInc L) A) =
        evalSubTNK (cycleInc L) T₁ A (boundaryLegs (cycleInc L) A)) ∧
      evalFullTNK (cycleInc L) T₀ ∅ emptyLegAssign ≠
        evalFullTNK (cycleInc L) T₁ ∅ emptyLegAssign := by
    by_contra hall
    push Not at hall
    apply hNot
    rw [hyperTNEntailsK_exactPremSet_iff]
    intro Dom₀ _ _ T₀ T₁ hP
    funext x
    rw [legAssign_empty_eq x]
    exact hall Dom₀ inferInstance inferInstance T₀ T₁ hP
  rcases hEx with ⟨Dom₀, _, _, T₀, T₁, hP₀, hSep₀⟩
  set t₀ : K := evalFullTNK (cycleInc L) T₀ ∅ emptyLegAssign
  set t₁ : K := evalFullTNK (cycleInc L) T₁ ∅ emptyLegAssign
  have hDiff : t₁ - t₀ ≠ 0 := sub_ne_zero.mpr hSep₀.symm
  -- Step 1: scale site `0` by `(t₁ - t₀)⁻¹` in both models so `t₁' - t₀' = 1`.
  let T₀' := scaleSite (0 : Fin L) (t₁ - t₀)⁻¹ T₀
  let T₁' := scaleSite (0 : Fin L) (t₁ - t₀)⁻¹ T₁
  have hP' : ∀ A ∈ Q, evalSubTNK (cycleInc L) T₀' A (boundaryLegs (cycleInc L) A) =
      evalSubTNK (cycleInc L) T₁' A (boundaryLegs (cycleInc L) A) := by
    intro A hA; funext x
    rw [evalSubTNK_scaleSite, evalSubTNK_scaleSite, hP₀ A hA]
  have hF0' : evalFullTNK (cycleInc L) T₀' ∅ emptyLegAssign = (t₁ - t₀)⁻¹ * t₀ := by
    unfold evalFullTNK
    rw [evalSubTNK_scaleSite]
    simp only [Finset.mem_univ, ↓reduceIte]
    rfl
  have hF1' : evalFullTNK (cycleInc L) T₁' ∅ emptyLegAssign = (t₁ - t₀)⁻¹ * t₁ := by
    unfold evalFullTNK
    rw [evalSubTNK_scaleSite]
    simp only [Finset.mem_univ, ↓reduceIte]
    rfl
  -- Step 2: append a common 1-dimensional scalar block with full target `1 - t₀'`.
  let c : K := 1 - (t₁ - t₀)⁻¹ * t₀
  let S : ∀ i : Fin L, HNTensorK K (fun _ : Fin L => PUnit) (cycleInc L i) :=
    fun i _ => if i = 0 then c else 1
  have hIncNE : ∀ i : Fin L, (cycleInc L i).Nonempty := fun i => ⟨i, by simp [cycleInc]⟩
  have hFullS : evalFullTNK (cycleInc L) S ∅ emptyLegAssign = c := by
    unfold evalFullTNK
    rw [evalSubTNK_dim1]
    rw [Finset.prod_eq_single (0 : Fin L)]
    · simp only [S, ↓reduceIte]
    · intro i _ hi; simp only [S, hi, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ 0) h
  let Dom := DomSum Dom₀ (fun _ : Fin L => PUnit)
  let U₀ := blockSum T₀' S
  let U₁ := blockSum T₁' S
  refine ⟨Dom, inferInstance, inferInstance, U₀, U₁, ?_, ?_, ?_⟩
  · intro A hA
    exact blockSum_preserves_prem (cycleInc L) T₀' T₁' S S (hQConn A hA)
      (fun e _ => hIncNE e) (boundaryLegs_subset_biUnion _ A) (hP' A hA) rfl
  · unfold evalFullTNK
    rw [(connected_contract_blockSum (cycleInc L) T₀' S Finset.univ (cycleInc_isFactorConn_univ L)
      (fun e _ => hIncNE e)).1]
    change evalFullTNK (cycleInc L) T₀' ∅ emptyLegAssign +
      evalFullTNK (cycleInc L) S ∅ emptyLegAssign = 1
    rw [hF0', hFullS]
    dsimp only [c]; ring
  · unfold evalFullTNK
    rw [(connected_contract_blockSum (cycleInc L) T₁' S Finset.univ (cycleInc_isFactorConn_univ L)
      (fun e _ => hIncNE e)).1]
    change evalFullTNK (cycleInc L) T₁' ∅ emptyLegAssign +
      evalFullTNK (cycleInc L) S ∅ emptyLegAssign = 2
    rw [hF1', hFullS]
    dsimp only [c]
    have hSub : (t₁ - t₀)⁻¹ * t₁ + (1 - (t₁ - t₀)⁻¹ * t₀) = 1 + (t₁ - t₀)⁻¹ * (t₁ - t₀) := by ring
    rw [hSub, inv_mul_cancel₀ hDiff]
    norm_num

/-- **HEADLINE THEOREM 1A (`figure8_closedHub_entails_iff`):**
Over any field `K` with `(2 : K) ≠ 0` (in particular `ℚ`, `ℝ`, and `ℂ`), for any `m, n ≥ 3`
and any connected closed-lobe premise family `P` on `figure8Inc m n`,
entailment on the figure-eight holds **if and only if** at least one of the two projected
single-cycle problems entails! -/
theorem figure8_closedHub_entails_iff {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    {m n : ℕ} [NeZero m] [NeZero n]
    (P : Finset (Finset (Fig8Site m n)))
    (hConn : ∀ A ∈ P, IsFactorConn (figure8Inc m n) A)
    (hClosed : EveryHubInputClosesLobe m n P) :
    HyperTNEntailsK K (figure8Inc m n) (exactPremSet (figure8Inc m n) P) ↔
      HyperTNEntailsK K (cycleInc m) (exactPremSet (cycleInc m) (fig8Proj1 m n P)) ∨
      HyperTNEntailsK K (cycleInc n) (exactPremSet (cycleInc n) (fig8Proj2 m n P)) := by
  constructor
  · -- `→`: contrapositive via normalized `(1, 2)` twins and `glueFig8`.
    intro hEnt
    by_contra hNor
    rw [not_or] at hNor
    have hQ1Conn : ∀ B ∈ fig8Proj1 m n P, IsFactorConn (cycleInc m) B := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
      rcases Finset.mem_filter.mp hA with ⟨hAP, hCond⟩
      exact fig8Pull1_isFactorConn (hConn A hAP) hCond
    have hQ2Conn : ∀ B ∈ fig8Proj2 m n P, IsFactorConn (cycleInc n) B := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
      rcases Finset.mem_filter.mp hA with ⟨hAP, hCond⟩
      exact fig8Pull2_isFactorConn (hConn A hAP) hCond
    rcases cycle_shift_nonzero_targets h2 (fig8Proj1 m n P) hQ1Conn hNor.1 with
      ⟨Dom₁, _, _, U₀, U₁, hUprem, hU0, hU1⟩
    rcases cycle_shift_nonzero_targets h2 (fig8Proj2 m n P) hQ2Conn hNor.2 with
      ⟨Dom₂, _, _, V₀, V₁, hVprem, hV0, hV1⟩
    let T₀ := glueFig8 U₀ V₀ (1 : K)
    let T₁ := glueFig8 U₁ V₁ (2 : K)
    have hGlue0 := scaledHubTensor_partialTrace U₀ V₀ (1 : K) one_ne_zero hU0 hV0
    have hGlue1 := scaledHubTensor_partialTrace U₁ V₁ (2 : K) h2 hU1 hV1
    have hPremEq : ∀ A ∈ P,
        evalSubTNK (figure8Inc m n) T₀ A (boundaryLegs (figure8Inc m n) A) =
          evalSubTNK (figure8Inc m n) T₁ A (boundaryLegs (figure8Inc m n) A) := by
      intro A hAP
      have hCases :
          (((none : Fig8Site m n) ∉ A ∧ A ⊆ fig8Lobe1 m n) ∨ fig8Lobe2 m n ⊆ A) ∨
          (((none : Fig8Site m n) ∉ A ∧ A ⊆ fig8Lobe2 m n) ∨ fig8Lobe1 m n ⊆ A) := by
        by_cases hHub : (none : Fig8Site m n) ∈ A
        · rcases hClosed A hAP hHub with h1 | h2'
          · exact Or.inr (Or.inr h1)
          · exact Or.inl (Or.inr h2')
        · rcases fig8_conn_noHub_subset_lobe (hConn A hAP) hHub with h1 | h2'
          · exact Or.inl (Or.inl ⟨hHub, h1⟩)
          · exact Or.inr (Or.inl ⟨hHub, h2'⟩)
      rcases hCases with h1 | h2'
      · funext x
        rw [closedLobe_partialContract T₀ A h1 x, closedLobe_partialContract T₁ A h1 x,
            hGlue0.1, hGlue1.1]
        have hMem : fig8Pull1 A ∈ fig8Proj1 m n P :=
          Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hAP, h1⟩, rfl⟩
        exact congrFun (hUprem _ hMem) _
      · funext x
        rw [closedLobe_partialContract_lobe1 T₀ A h2' x,
            closedLobe_partialContract_lobe1 T₁ A h2' x,
            hGlue0.2, hGlue1.2]
        have hMem : fig8Pull2 A ∈ fig8Proj2 m n P :=
          Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hAP, h2'⟩, rfl⟩
        exact congrFun (hVprem _ hMem) _
    have hFullEq := congrFun
      ((hyperTNEntailsK_exactPremSet_iff K (figure8Inc m n) P).mp hEnt
        (Sum.elim Dom₁ Dom₂) T₀ T₁ hPremEq)
      emptyLegAssign
    rw [closedLobe_fullContract_lobe2 T₀, closedLobe_fullContract_lobe2 T₁,
        hGlue0.1, hGlue1.1] at hFullEq
    have h12 : (1 : K) = 2 := hU0.symm.trans (hFullEq.trans hU1)
    have h01 : (1 : K) = 0 := by
      calc (1 : K) = (2 : K) - 1 := by ring
        _ = 1 - 1 := by rw [← h12]
        _ = 0 := sub_self 1
    exact one_ne_zero h01
  · -- `←`: lobe contraction.
    rintro (h1 | h2')
    · rw [hyperTNEntailsK_exactPremSet_iff] at h1 ⊢
      intro Dom _ _ T₀ T₁ hPrem
      funext x
      rw [legAssign_empty_eq x, closedLobe_fullContract_lobe2 T₀, closedLobe_fullContract_lobe2 T₁]
      apply congrFun (h1 (fun l => Dom (Sum.inl l)) (contractLobe2 T₀) (contractLobe2 T₁) _) emptyLegAssign
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨A, hAf, rfl⟩
      rcases Finset.mem_filter.mp hAf with ⟨hAP, hCond⟩
      funext x₁
      let xFull : LegAssign Dom (boundaryLegs (figure8Inc m n) A) := fun l =>
        match l with
        | ⟨Sum.inl l₁, hl₁⟩ =>
          x₁ ⟨l₁, by
            rw [fig8_boundaryLegs_proj1 hCond] at hl₁
            simpa using hl₁⟩
        | ⟨Sum.inr l₂, hl₂⟩ =>
          False.elim (by
            rw [fig8_boundaryLegs_proj1 hCond] at hl₂
            rcases Finset.mem_map.mp hl₂ with ⟨_, _, hc⟩
            cases hc)
      have h0 := closedLobe_partialContract T₀ A hCond xFull
      have h1' := closedLobe_partialContract T₁ A hCond xFull
      have hEqX : (fun l : ↥(boundaryLegs (cycleInc m) (fig8Pull1 A)) =>
          xFull ⟨Sum.inl l.val, by
            rw [fig8_boundaryLegs_proj1 hCond]
            exact Finset.mem_map.mpr ⟨l.val, l.2, rfl⟩⟩) = x₁ := by
        funext l; rfl
      rw [hEqX] at h0 h1'
      rw [← h0, ← h1', hPrem A hAP]
    · rw [hyperTNEntailsK_exactPremSet_iff] at h2' ⊢
      intro Dom _ _ T₀ T₁ hPrem
      funext x
      rw [legAssign_empty_eq x, closedLobe_fullContract_lobe1 T₀, closedLobe_fullContract_lobe1 T₁]
      apply congrFun (h2' (fun l => Dom (Sum.inr l)) (contractLobe1 T₀) (contractLobe1 T₁) _) emptyLegAssign
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨A, hAf, rfl⟩
      rcases Finset.mem_filter.mp hAf with ⟨hAP, hCond⟩
      funext x₂
      let xFull : LegAssign Dom (boundaryLegs (figure8Inc m n) A) := fun l =>
        match l with
        | ⟨Sum.inl l₁, hl₁⟩ =>
          False.elim (by
            rw [fig8_boundaryLegs_proj2 hCond] at hl₁
            rcases Finset.mem_map.mp hl₁ with ⟨_, _, hc⟩
            cases hc)
        | ⟨Sum.inr l₂, hl₂⟩ =>
          x₂ ⟨l₂, by
            rw [fig8_boundaryLegs_proj2 hCond] at hl₂
            simpa using hl₂⟩
      have h0 := closedLobe_partialContract_lobe1 T₀ A hCond xFull
      have h1' := closedLobe_partialContract_lobe1 T₁ A hCond xFull
      have hEqX : (fun l : ↥(boundaryLegs (cycleInc n) (fig8Pull2 A)) =>
          xFull ⟨Sum.inr l.val, by
            rw [fig8_boundaryLegs_proj2 hCond]
            exact Finset.mem_map.mpr ⟨l.val, l.2, rfl⟩⟩) = x₂ := by
        funext l; rfl
      rw [hEqX] at h0 h1'
      rw [← h0, ← h1', hPrem A hAP]

/-! ### 1b. Single-Cycle Open-Arc Extraction, `L ≤ 4` Prime-Divisor `p ∈ {2, 3}`, & Dim-2 Targets `(1, 2)` -/

/-- `cycleInc L` (`L ≥ 3`) is an exact degree-2 hypergraph (`ep₁ l = l`, `ep₂ l = l - 1`). -/
lemma cycleInc_isDegTwo {L : ℕ} [NeZero L] (hL : 3 ≤ L) :
    IsDegTwo (cycleInc L) (fun l : Fin L => l) (fun l : Fin L => l - 1) := by
  intro l
  constructor
  · intro h
    have h1 : (1 : Fin L) = 0 := by
      have := sub_eq_zero.mpr h.symm
      simpa using this
    have hv := congrArg Fin.val h1
    have hv1 : (1 : Fin L).val = 1 := by
      rw [← finNat_one, finNat_val, Nat.mod_eq_of_lt (by omega : 1 < L)]
    rw [hv1, Fin.val_zero] at hv
    omega
  · intro e
    simp only [cycleInc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (by simp)
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (by simp)

/-- On `cycleInc L` (`L ≥ 3`), real and complex entailment coincide for every connected
exact-boundary premise family. -/
theorem cycle_real_iff_complex {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (Q : Finset (Finset (Fin L)))
    (hQConn : ∀ A ∈ Q, IsFactorConn (cycleInc L) A) :
    HyperTNEntails (cycleInc L) (exactPremSet (cycleInc L) Q) ↔
      HyperTNEntailsK ℂ (cycleInc L) (exactPremSet (cycleInc L) Q) := by
  have hDeg := cycleInc_isDegTwo hL
  refine degree2_hyperTNEntails_iff_complex hDeg ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨A, _, rfl⟩
    exact degree2_exact_isBoundaryClosed hDeg A
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨A, hA, rfl⟩
    exact degree2_exact_isConnSub hDeg (hQConn A hA)
  · have h := degree2_exact_isConnSub hDeg (cycleInc_isFactorConn_univ L)
    rwa [boundaryLegs_univ] at h

/-- Every proper factor-connected subset `A` of `cycleInc L` (`L ≥ 3`) is an `OpenArc L`
with `A = a.arcFactors` and `boundaryLegs (cycleInc L) A = a.arcBoundary`. -/
lemma cycle_connected_proper_eq_openArc {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    {A : Finset (Fin L)} (hConn : IsFactorConn (cycleInc L) A) (hProp : A ≠ Finset.univ) :
    ∃ a : OpenArc L, A = a.arcFactors ∧ boundaryLegs (cycleInc L) A = a.arcBoundary := by
  classical
  -- Step 1: find a start vertex `u ∈ A` with `u - 1 ∉ A`.
  have hExStart : ∃ u : Fin L, u ∈ A ∧ u - 1 ∉ A := by
    have hOut : ∃ v : Fin L, v ∉ A := by
      by_contra hall; push Not at hall
      exact hProp (Finset.eq_univ_iff_forall.mpr hall)
    rcases hOut with ⟨v₀, hv₀⟩
    rcases hConn.1 with ⟨a₀, ha₀⟩
    have hEx : ∃ k : ℕ, v₀ + finNat L k ∈ A :=
      ⟨(a₀ - v₀).val, by simpa [finNat_val_eq] using ha₀⟩
    let k := Nat.find hEx
    have hkMem : v₀ + finNat L k ∈ A := Nat.find_spec hEx
    have hkPos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, finNat_zero, add_zero] at hkMem
      exact hv₀ hkMem
    have hPrev : v₀ + finNat L (k - 1) ∉ A := Nat.find_min hEx (by omega)
    refine ⟨v₀ + finNat L k, hkMem, ?_⟩
    have hEq : v₀ + finNat L k - 1 = v₀ + finNat L (k - 1) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, finNat_add, finNat_one, ← add_assoc, add_sub_cancel_right]
    rwa [hEq]
  rcases hExStart with ⟨u, huA, huPrev⟩
  -- Step 2: find the first `len ≥ 1` with `u + len ∉ A`.
  have hExEnd : ∃ k : ℕ, u + finNat L k ∉ A :=
    ⟨L - 1, by
      have hEq : u + finNat L (L - 1) = u - 1 := by
        have hadd : u + finNat L (L - 1) + 1 = u := by
          rw [add_assoc, ← finNat_one, ← finNat_add, show L - 1 + 1 = L by omega,
            finNat_self, add_zero]
        exact eq_sub_of_add_eq hadd
      rwa [hEq]⟩
  let len := Nat.find hExEnd
  have hlenOut : u + finNat L len ∉ A := Nat.find_spec hExEnd
  have hlenPos : 1 ≤ len := by
    by_contra hlt
    have h0 : len = 0 := by omega
    rw [h0, finNat_zero, add_zero] at hlenOut
    exact hlenOut huA
  have hlenLt : len < L := by
    have hle : len ≤ L - 1 := Nat.find_min' hExEnd (by
      have hEq : u + finNat L (L - 1) = u - 1 := by
        have hadd : u + finNat L (L - 1) + 1 = u := by
          rw [add_assoc, ← finNat_one, ← finNat_add, show L - 1 + 1 = L by omega,
            finNat_self, add_zero]
        exact eq_sub_of_add_eq hadd
      rwa [hEq])
    omega
  let a : OpenArc L := ⟨u, len, hlenPos, hlenLt⟩
  have hSub : a.arcFactors ⊆ A := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨t, ht, rfl⟩
    by_contra hOut
    exact Nat.find_min hExEnd (Finset.mem_range.mp ht) hOut
  have hEqFac : A = a.arcFactors := by
    apply Finset.Subset.antisymm _ hSub
    intro v hv
    have hWalk : ∀ {x y : Fin L},
        Relation.ReflTransGen (fun p q => p ∈ A ∧ q ∈ A ∧ FactorAdj (cycleInc L) p q) x y →
        x ∈ a.arcFactors → y ∈ a.arcFactors := by
      intro x y hp
      induction hp with
      | refl => exact id
      | @tail p q _ hpq ih =>
        intro hx
        have hpA : p ∈ a.arcFactors := ih hx
        rcases Finset.mem_image.mp hpA with ⟨t, ht, rfl⟩
        have htLt : t < len := Finset.mem_range.mp ht
        rcases hpq.2.2 with ⟨l, hl⟩
        have hlp := (Finset.mem_inter.mp hl).1
        have hlq := (Finset.mem_inter.mp hl).2
        have hDeg := cycleInc_isDegTwo hL l
        have hpEp := (hDeg.2 _).mp hlp
        have hqEp := (hDeg.2 _).mp hlq
        dsimp only at hpEp hqEp
        have hAdjCases : q = u + finNat L t ∨ q = u + finNat L t - 1 ∨ q = u + finNat L t + 1 := by
          rcases hpEp with h1 | h1 <;> rcases hqEp with h2 | h2
          · exact Or.inl (h2.trans h1.symm)
          · exact Or.inr (Or.inl (h2.trans (by rw [← h1])))
          · exact Or.inr (Or.inr (by rw [h2, h1, sub_add_cancel]))
          · exact Or.inl (h2.trans h1.symm)
        rcases hAdjCases with rfl | rfl | rfl
        · exact hpA
        · by_cases ht0 : t = 0
          · subst ht0
            exfalso
            rw [finNat_zero, add_zero] at hpq
            exact huPrev hpq.2.1
          · refine Finset.mem_image.mpr ⟨t - 1, Finset.mem_range.mpr (by dsimp only [a]; omega), ?_⟩
            have ht1 : t = (t - 1) + 1 := by omega
            dsimp only [a]
            conv_rhs => rw [ht1, finNat_add, finNat_one, ← add_assoc, add_sub_cancel_right]
        · by_cases htEnd : t + 1 = len
          · exfalso
            have hqEq : u + finNat L t + 1 = u + finNat L len := by
              rw [add_assoc, ← finNat_one, ← finNat_add, htEnd]
            rw [hqEq] at hpq
            exact hlenOut hpq.2.1
          · refine Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr (by dsimp only [a]; omega), ?_⟩
            dsimp only [a]
            rw [finNat_add, finNat_one, add_assoc]
    exact hWalk (hConn.2 u huA v hv)
      (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by dsimp only [a]; omega), by simp [a]⟩)
  refine ⟨a, hEqFac, ?_⟩
  rw [hEqFac]
  ext l
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, OpenArc.arcBoundary,
    Finset.mem_insert, Finset.mem_singleton]
  have hDeg := cycleInc_isDegTwo hL l
  have hTouch : ∀ e : Fin L, l ∈ cycleInc L e ↔ e = l ∨ e = l - 1 := hDeg.2
  have hEndEq : a.arcEnd = u + finNat L len := rfl
  constructor
  · rintro ⟨⟨e₁, he₁, hle₁⟩, ⟨e₂, he₂, hle₂⟩⟩
    rcases (hTouch e₁).mp hle₁ with he1 | he1 <;> rcases (hTouch e₂).mp hle₂ with he2 | he2
    · rw [he1] at he₁; rw [he2] at he₂; exact absurd he₁ he₂
    · -- `l ∈ a.arcFactors`, `l - 1 ∉ a.arcFactors` ⇒ `l = u`!
      rw [he1] at he₁; rw [he2] at he₂
      rcases Finset.mem_image.mp he₁ with ⟨t, ht, hteq⟩
      have htLt : t < len := Finset.mem_range.mp ht
      by_cases ht0 : t = 0
      · left; subst ht0; rw [← hteq]; simp [a]
      · exfalso
        apply he₂
        refine Finset.mem_image.mpr ⟨t - 1, Finset.mem_range.mpr (by dsimp only [a]; omega), ?_⟩
        have ht1 : t = (t - 1) + 1 := by omega
        dsimp only [a]; rw [← hteq]
        conv_rhs => rw [ht1, finNat_add, finNat_one, ← add_assoc, add_sub_cancel_right]
    · -- `l - 1 ∈ a.arcFactors`, `l ∉ a.arcFactors` ⇒ `l = u + len`!
      rw [he1] at he₁; rw [he2] at he₂
      rcases Finset.mem_image.mp he₁ with ⟨t, ht, hteq⟩
      have htLt : t < len := Finset.mem_range.mp ht
      have hlEq : l = u + finNat L (t + 1) := by
        dsimp only [a] at hteq
        rw [finNat_add, finNat_one, ← add_assoc, hteq, sub_add_cancel]
      by_cases htEnd : t + 1 = len
      · right; rw [hlEq, htEnd]
      · exfalso; apply he₂
        exact Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr (by dsimp only [a]; omega),
          by dsimp only [a]; exact hlEq.symm⟩
    · rw [he1] at he₁; rw [he2] at he₂; exact absurd he₁ he₂
  · rintro (hl | hl)
    · rw [hl]
      refine ⟨⟨u, hEqFac ▸ huA, by simp [a, cycleInc]⟩,
              ⟨u - 1, hEqFac ▸ huPrev, by simp [a, cycleInc]⟩⟩
    · rw [hl]
      refine ⟨⟨u + finNat L (len - 1),
               Finset.mem_image.mpr ⟨len - 1, Finset.mem_range.mpr (by dsimp only [a]; omega), rfl⟩, ?_⟩,
              ⟨a.arcEnd, hEqFac ▸ hlenOut, by simp [cycleInc]⟩⟩
      have hAdd : u + finNat L (len - 1) + 1 = a.arcEnd := by
        rw [add_assoc, ← finNat_one, ← finNat_add, show len - 1 + 1 = len by omega, hEndEq]
      rw [← hAdd]; simp [cycleInc]

/-- Directed step in the premise boundary graph of `arcs : Finset (OpenArc L)`. -/
structure ArcStep {L : ℕ} [NeZero L] (arcs : Finset (OpenArc L)) where
  arc : OpenArc L
  mem : arc ∈ arcs
  dir : Bool

def ArcStep.src {L : ℕ} [NeZero L] {arcs : Finset (OpenArc L)} (s : ArcStep arcs) : Fin L :=
  if s.dir then s.arc.start else s.arc.arcEnd

def ArcStep.dst {L : ℕ} [NeZero L] {arcs : Finset (OpenArc L)} (s : ArcStep arcs) : Fin L :=
  if s.dir then s.arc.arcEnd else s.arc.start

def ArcStep.wind {L : ℕ} [NeZero L] {arcs : Finset (OpenArc L)} (s : ArcStep arcs) : ℤ :=
  if s.dir then s.arc.arcWinding else -s.arc.arcWinding

def ArcStep.slen {L : ℕ} [NeZero L] {arcs : Finset (OpenArc L)} (s : ArcStep arcs) : ℤ :=
  if s.dir then (s.arc.len : ℤ) else -(s.arc.len : ℤ)

lemma ArcStep.balance {L : ℕ} [NeZero L] {arcs : Finset (OpenArc L)} (s : ArcStep arcs) :
    (s.src.val : ℤ) + s.slen = (s.dst.val : ℤ) + (L : ℤ) * s.wind := by
  have h := s.arc.length_eq_winding
  cases hs : s.dir <;> simp only [ArcStep.src, ArcStep.dst, ArcStep.slen, ArcStep.wind, hs,
    Bool.false_eq_true, ↓reduceIte] <;> linarith

lemma ArcStep.abs_slen_le {L : ℕ} [NeZero L] {arcs : Finset (OpenArc L)} (s : ArcStep arcs) :
    |s.slen| ≤ (L : ℤ) - 1 := by
  have hlt : s.arc.len < L := s.arc.hlen_lt
  cases hs : s.dir
  · simp only [ArcStep.slen, hs, Bool.false_eq_true, ↓reduceIte, abs_neg, Nat.abs_cast]
    omega
  · simp only [ArcStep.slen, hs, ↓reduceIte, Nat.abs_cast]
    omega

/-- Explicit `k`-step walk in the premise boundary graph. -/
structure FinArcWalk {L : ℕ} [NeZero L] (arcs : Finset (OpenArc L)) (k : ℕ) where
  verts : Fin (k + 1) → Fin L
  steps : Fin k → ArcStep arcs
  src_eq : ∀ t : Fin k, (steps t).src = verts t.castSucc
  dst_eq : ∀ t : Fin k, (steps t).dst = verts t.succ

def FinArcWalk.winding {L : ℕ} [NeZero L] {arcs : Finset (OpenArc L)} {k : ℕ}
    (W : FinArcWalk arcs k) : ℤ :=
  ∑ t : Fin k, (W.steps t).wind

lemma FinArcWalk.toArcWalk {L : ℕ} [NeZero L] {arcs : Finset (OpenArc L)} :
    ∀ {k : ℕ} (W : FinArcWalk arcs k),
      ArcWalk arcs (W.verts 0) (W.verts (Fin.last k)) W.winding := by
  intro k
  induction k with
  | zero =>
    intro W
    have hw : W.winding = 0 := by simp [FinArcWalk.winding]
    rw [hw]
    exact ArcWalk.nil (W.verts 0)
  | succ k ih =>
    intro W
    let W' : FinArcWalk arcs k :=
      { verts := fun i => W.verts i.succ
        steps := fun t => W.steps t.succ
        src_eq := fun t => W.src_eq t.succ
        dst_eq := fun t => W.dst_eq t.succ }
    have hRest : ArcWalk arcs (W.verts (1 : Fin (k + 2))) (W.verts (Fin.last (k + 1))) W'.winding := by
      simpa [W'] using ih W'
    have hWind : W.winding = (W.steps 0).wind + W'.winding := by
      unfold FinArcWalk.winding
      rw [Fin.sum_univ_succ]
    rw [hWind]
    have h0src := W.src_eq 0
    have h0dst := W.dst_eq 0
    cases hd : (W.steps 0).dir
    · simp only [ArcStep.src, ArcStep.dst, ArcStep.wind, hd, Bool.false_eq_true, ↓reduceIte] at h0src h0dst ⊢
      exact ArcWalk.bwd (W.steps 0).arc (W.steps 0).mem h0dst h0src hRest
    · simp only [ArcStep.src, ArcStep.dst, ArcStep.wind, hd, ↓reduceIte] at h0src h0dst ⊢
      exact ArcWalk.fwd (W.steps 0).arc (W.steps 0).mem h0src h0dst hRest

lemma ArcWalk.toFinArcWalk {L : ℕ} [NeZero L] {arcs : Finset (OpenArc L)}
    {u v : Fin L} {w : ℤ} (h : ArcWalk arcs u v w) :
    ∃ (k : ℕ) (W : FinArcWalk arcs k),
      W.verts 0 = u ∧ W.verts (Fin.last k) = v ∧ W.winding = w := by
  induction h with
  | nil u =>
    refine ⟨0, ⟨fun _ => u, fun t => Fin.elim0 t, fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩,
      rfl, rfl, by simp [FinArcWalk.winding]⟩
  | @fwd u v x w' a ha hs he _ ih =>
    rcases ih with ⟨k, W, h0, hlast, hwind⟩
    let s0 : ArcStep arcs := ⟨a, ha, true⟩
    let W' : FinArcWalk arcs (k + 1) :=
      { verts := Fin.cons u W.verts
        steps := Fin.cons s0 W.steps
        src_eq := fun t => by
          refine Fin.cases ?_ ?_ t
          · simp [s0, ArcStep.src, hs]
          · intro i; simpa [Fin.castSucc_succ] using W.src_eq i
        dst_eq := fun t => by
          refine Fin.cases ?_ ?_ t
          · simp [s0, ArcStep.dst, he, h0]
          · intro i; simpa using W.dst_eq i }
    refine ⟨k + 1, W', rfl, by
      dsimp only [W']
      have hfl : Fin.last (k + 1) = (Fin.last k).succ := Fin.ext rfl
      rw [hfl, Fin.cons_succ]; exact hlast, ?_⟩
    unfold FinArcWalk.winding
    rw [Fin.sum_univ_succ]
    simp only [W', Fin.cons_zero, Fin.cons_succ, s0, ArcStep.wind, ↓reduceIte]
    exact congrArg (a.arcWinding + ·) hwind
  | @bwd u v x w' a ha hs he _ ih =>
    rcases ih with ⟨k, W, h0, hlast, hwind⟩
    let s0 : ArcStep arcs := ⟨a, ha, false⟩
    let W' : FinArcWalk arcs (k + 1) :=
      { verts := Fin.cons u W.verts
        steps := Fin.cons s0 W.steps
        src_eq := fun t => by
          refine Fin.cases ?_ ?_ t
          · simp [s0, ArcStep.src, he]
          · intro i; simpa [Fin.castSucc_succ] using W.src_eq i
        dst_eq := fun t => by
          refine Fin.cases ?_ ?_ t
          · simp [s0, ArcStep.dst, hs, h0]
          · intro i; simpa using W.dst_eq i }
    refine ⟨k + 1, W', rfl, by
      dsimp only [W']
      have hfl : Fin.last (k + 1) = (Fin.last k).succ := Fin.ext rfl
      rw [hfl, Fin.cons_succ]; exact hlast, ?_⟩
    unfold FinArcWalk.winding
    rw [Fin.sum_univ_succ]
    simp only [W', Fin.cons_zero, Fin.cons_succ, s0, ArcStep.wind, Bool.false_eq_true, ↓reduceIte]
    exact congrArg ((-a.arcWinding) + ·) hwind

/-- Length-winding bound for a closed `FinArcWalk`: `|W.winding| < k` whenever `W.winding ≠ 0`. -/
lemma FinArcWalk.abs_winding_lt {L : ℕ} [NeZero L] {arcs : Finset (OpenArc L)} {k : ℕ}
    (W : FinArcWalk arcs k) (hClosed : W.verts 0 = W.verts (Fin.last k)) (hNe : W.winding ≠ 0) :
    |W.winding| < (k : ℤ) := by
  have hTele : ∀ m : ℕ, ∀ (hm : m ≤ k),
      ((W.verts 0).val : ℤ) + ∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val < m), (W.steps t).slen =
        ((W.verts ⟨m, by omega⟩).val : ℤ) +
          (L : ℤ) * ∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val < m), (W.steps t).wind := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hSplit : ∀ (f : Fin k → ℤ),
          (∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val < m + 1), f t) =
            (∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val < m), f t) + f ⟨m, by omega⟩ := by
        intro f
        have hSet : Finset.univ.filter (fun t : Fin k => t.val < m + 1) =
            insert ⟨m, by omega⟩ (Finset.univ.filter (fun t : Fin k => t.val < m)) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          omega
        have hNot : (⟨m, by omega⟩ : Fin k) ∉ Finset.univ.filter (fun t : Fin k => t.val < m) := by
          simp
        rw [hSet, Finset.sum_insert hNot, add_comm]
      rw [hSplit, hSplit]
      have hPrev := ih (by omega)
      have hStep := (W.steps ⟨m, by omega⟩).balance
      rw [W.src_eq ⟨m, by omega⟩, W.dst_eq ⟨m, by omega⟩] at hStep
      change ((W.verts ⟨m, by omega⟩).val : ℤ) + (W.steps ⟨m, by omega⟩).slen =
        ((W.verts ⟨m + 1, by omega⟩).val : ℤ) + (L : ℤ) * (W.steps ⟨m, by omega⟩).wind at hStep
      linarith
  have hAll := hTele k le_rfl
  have hFiltAll : Finset.univ.filter (fun t : Fin k => t.val < k) = Finset.univ := by
    ext t; simp
  rw [hFiltAll] at hAll
  have hLast : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := rfl
  rw [hLast, ← hClosed] at hAll
  have hEq : (L : ℤ) * W.winding = ∑ t : Fin k, (W.steps t).slen := by
    unfold FinArcWalk.winding; linarith
  have hAbs : (L : ℤ) * |W.winding| ≤ (k : ℤ) * ((L : ℤ) - 1) := by
    have hLpos : (0 : ℤ) ≤ (L : ℤ) := Nat.cast_nonneg L
    calc (L : ℤ) * |W.winding|
        = |(L : ℤ)| * |W.winding| := by rw [abs_of_nonneg hLpos]
      _ = |(L : ℤ) * W.winding| := (abs_mul _ _).symm
      _ = |∑ t : Fin k, (W.steps t).slen| := by rw [hEq]
      _ ≤ ∑ t : Fin k, |(W.steps t).slen| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t : Fin k, ((L : ℤ) - 1) :=
          Finset.sum_le_sum (fun t _ => (W.steps t).abs_slen_le)
      _ = (k : ℤ) * ((L : ℤ) - 1) := by simp; ring
  have hkPos : (1 : ℤ) ≤ (k : ℤ) := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    exact hNe (by simp [FinArcWalk.winding])
  have hLpos : (0 : ℤ) < (L : ℤ) := Nat.cast_pos.mpr (NeZero.pos L)
  nlinarith

/-- **Prime-Divisor `p ∈ {2, 3}` Theorem for `L ≤ 4` Cycles (`cycle_le4_exists_prime_div_2_or_3`):**
For `3 ≤ L ≤ 4`, if `¬ HasUnitWindingComp arcs`, then there exist `p ∈ {2, 3}` and a potential
`φ : Fin L → ℤ` such that `(p : ℤ) ∣ φ a.start + a.arcWinding - φ a.arcEnd` for every `a ∈ arcs`! -/
theorem cycle_le4_exists_prime_div_2_or_3 {L : ℕ} [NeZero L] (_hL3 : 3 ≤ L) (hL4 : L ≤ 4)
    (arcs : Finset (OpenArc L)) (hNo : ¬ HasUnitWindingComp arcs) :
    ∃ (p : ℕ) (φ : Fin L → ℤ), (p = 2 ∨ p = 3) ∧
      ∀ a ∈ arcs, (p : ℤ) ∣ (φ a.start + a.arcWinding - φ a.arcEnd) := by
  classical
  let CanReach (u v : Fin L) : Prop := ∃ w : ℤ, ArcWalk arcs u v w
  have hRefl : ∀ u, CanReach u u := fun u => ⟨0, ArcWalk.nil u⟩
  have hSymm : ∀ {u v}, CanReach u v → CanReach v u := fun ⟨w, h⟩ => ⟨-w, h.symm⟩
  have hTrans : ∀ {u v x}, CanReach u v → CanReach v x → CanReach u x :=
    fun ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ => ⟨w₁ + w₂, h₁.trans h₂⟩
  let compSet (u : Fin L) : Finset (Fin L) := Finset.univ.filter (fun v => CanReach u v)
  have hCompNE : ∀ u, (compSet u).Nonempty :=
    fun u => ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hRefl u⟩⟩
  let rep (u : Fin L) : Fin L := (compSet u).min' (hCompNE u)
  have hRepEq : ∀ {u v}, CanReach u v → rep u = rep v := by
    intro u v huv
    have hset : compSet u = compSet v := by
      ext x; simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => hTrans (hSymm huv) h, fun h => hTrans huv h⟩
    simp only [rep, hset]
  have hRepReach : ∀ u, CanReach (rep u) u := fun u =>
    hSymm (Finset.mem_filter.mp (Finset.min'_mem (compSet u) (hCompNE u))).2
  let φ (u : Fin L) : ℤ := Classical.choose (hRepReach u)
  have hφ_walk : ∀ u, ArcWalk arcs (rep u) u (φ u) := fun u => Classical.choose_spec (hRepReach u)
  -- For any vertex `u`, let `mGen u` be the positive winding generator (or `0` if all windings are `0`).
  let hasPosW (u : Fin L) : Prop := ∃ m : ℕ, 0 < m ∧ ArcWalk arcs u u (m : ℤ)
  let mGen (u : Fin L) : ℕ := if h : hasPosW u then Nat.find h else 0
  have hmGen_ne1 : ∀ u, mGen u ≠ 1 := by
    intro u; dsimp only [mGen]; split_ifs with h
    · intro h1
      have hspec := Nat.find_spec h
      rw [h1] at hspec
      exact hNo ⟨u, by simpa using hspec.2⟩
    · omega
  have hmGen_dvd : ∀ u (w : ℤ), ArcWalk arcs u u w → (mGen u : ℤ) ∣ w := by
    intro u w hw
    dsimp only [mGen]; split_ifs with h
    · set m := Nat.find h
      have hm_pos : 0 < m := (Nat.find_spec h).1
      have hm_walk : ArcWalk arcs u u (m : ℤ) := (Nat.find_spec h).2
      have hrem : ArcWalk arcs u u (w % (m : ℤ)) := by
        have hq := hm_walk.zsmul (-(w / (m : ℤ)))
        have hcomb := ArcWalk.trans hw hq
        convert hcomb using 1
        have := Int.mul_ediv_add_emod w (m : ℤ)
        linarith
      have hr0 : w % (m : ℤ) = 0 := by
        by_contra hne
        have hge : 0 ≤ w % (m : ℤ) := Int.emod_nonneg w (by omega)
        have hlt : w % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos w (by omega)
        let r : ℕ := (w % (m : ℤ)).toNat
        have hr_eq : (r : ℤ) = w % (m : ℤ) := Int.toNat_of_nonneg hge
        have hr_pos : 0 < r := by omega
        have hr_lt : r < m := by omega
        exact Nat.find_min h hr_lt ⟨hr_pos, hr_eq.symm ▸ hrem⟩
      exact Int.dvd_of_emod_eq_zero hr0
    · have hw0 : w = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have heq : ((-w).toNat : ℤ) = -w := Int.toNat_of_nonneg (by omega)
          exact h ⟨(-w).toNat, by omega, heq.symm ▸ hw.symm⟩
        · have heq : (w.toNat : ℤ) = w := Int.toNat_of_nonneg (by omega)
          exact h ⟨w.toNat, by omega, heq.symm ▸ hw⟩
      rw [hw0]; exact dvd_zero _
  -- Key bound: whenever `hasPosW u`, `2 ≤ mGen u < (compSet u).card`!
  have hmGen_lt_card : ∀ u, hasPosW u → 2 ≤ mGen u ∧ mGen u < (compSet u).card := by
    intro u huPos
    have hGe2 : 2 ≤ mGen u := by
      have h1 := hmGen_ne1 u
      have hPos : 0 < mGen u := by
        dsimp only [mGen]; simp only [huPos, ↓reduceDIte]; exact (Nat.find_spec huPos).1
      omega
    refine ⟨hGe2, ?_⟩
    -- Take a shortest nonzero closed `FinArcWalk` in `compSet u`.
    let HasLen (k : ℕ) : Prop :=
      ∃ W : FinArcWalk arcs k, W.verts 0 ∈ compSet u ∧ W.verts 0 = W.verts (Fin.last k) ∧ W.winding ≠ 0
    have hExLen : ∃ k : ℕ, HasLen k := by
      rcases huPos with ⟨m, hmPos, hmWalk⟩
      rcases ArcWalk.toFinArcWalk hmWalk with ⟨k, W, h0, hlast, hwind⟩
      exact ⟨k, W, by rw [h0]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hRefl u⟩,
        h0.trans hlast.symm, by rw [hwind]; omega⟩
    let k₀ := Nat.find hExLen
    rcases Nat.find_spec hExLen with ⟨W, hW0Mem, hWClosed, hWNe⟩
    have hVertInComp : ∀ t : Fin (k₀ + 1), W.verts t ∈ compSet u := by
      intro t
      have hReach0 : CanReach u (W.verts 0) := (Finset.mem_filter.mp hW0Mem).2
      have hWalkT : ∀ m : ℕ, ∀ (hm : m ≤ k₀), CanReach (W.verts 0) (W.verts ⟨m, by omega⟩) := by
        intro m; induction m with
        | zero => intro _; exact hRefl _
        | succ m ih =>
          intro hm
          refine hTrans (ih (by omega)) ?_
          have hsrc := W.src_eq ⟨m, by omega⟩
          have hdst := W.dst_eq ⟨m, by omega⟩
          cases hd : (W.steps ⟨m, by omega⟩).dir
          · simp only [ArcStep.src, ArcStep.dst, hd, Bool.false_eq_true, ↓reduceIte] at hsrc hdst
            exact ⟨-(W.steps ⟨m, by omega⟩).arc.arcWinding, by
              simpa using ArcWalk.bwd (W.steps ⟨m, by omega⟩).arc (W.steps ⟨m, by omega⟩).mem hdst hsrc (ArcWalk.nil _)⟩
          · simp only [ArcStep.src, ArcStep.dst, hd, ↓reduceIte] at hsrc hdst
            exact ⟨(W.steps ⟨m, by omega⟩).arc.arcWinding, by
              simpa using ArcWalk.fwd (W.steps ⟨m, by omega⟩).arc (W.steps ⟨m, by omega⟩).mem hsrc hdst (ArcWalk.nil _)⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTrans hReach0 (hWalkT t.val (Nat.le_of_lt_succ t.2))⟩
    -- Pigeonhole: `k₀ ≤ (compSet u).card`!
    have hkLeCard : k₀ ≤ (compSet u).card := by
      by_contra hgt
      have hCardLt : Fintype.card (↥(compSet u)) < Fintype.card (Fin k₀) := by
        rw [Fintype.card_coe, Fintype.card_fin]; omega
      let g : Fin k₀ → ↥(compSet u) := fun t => ⟨W.verts t.castSucc, hVertInComp t.castSucc⟩
      rcases Fintype.exists_ne_map_eq_of_card_lt g hCardLt with ⟨t₁, t₂, hne, hEq⟩
      have hVEq : W.verts t₁.castSucc = W.verts t₂.castSucc := congrArg Subtype.val hEq
      -- WLOG `i < j < k₀` with `W.verts i = W.verts j`.
      have hOrd : ∃ i j : Fin k₀, i.val < j.val ∧ W.verts i.castSucc = W.verts j.castSucc := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt'
        · exact ⟨t₁, t₂, hlt, hVEq⟩
        · exact ⟨t₂, t₁, hgt', hVEq.symm⟩
      rcases hOrd with ⟨i, j, hij, hEqij⟩
      let d : ℕ := j.val - i.val
      have hdPos : 0 < d := by omega
      have hdLt : d < k₀ := by omega
      let W_in : FinArcWalk arcs d :=
        { verts := fun t => W.verts ⟨i.val + t.val, by omega⟩
          steps := fun t => W.steps ⟨i.val + t.val, by omega⟩
          src_eq := fun t => W.src_eq ⟨i.val + t.val, by omega⟩
          dst_eq := fun t => W.dst_eq ⟨i.val + t.val, by omega⟩ }
      let W_out : FinArcWalk arcs (k₀ - d) :=
        { verts := fun t =>
            if h : t.val < i.val then W.verts ⟨t.val, by omega⟩
            else W.verts ⟨t.val + d, by omega⟩
          steps := fun t =>
            if h : t.val < i.val then W.steps ⟨t.val, by omega⟩
            else W.steps ⟨t.val + d, by omega⟩
          src_eq := fun t => by
            by_cases h : t.val < i.val
            · simp only [Fin.val_castSucc, h, ↓reduceDIte]; exact W.src_eq ⟨t.val, by omega⟩
            · simp only [Fin.val_castSucc, h, ↓reduceDIte]; exact W.src_eq ⟨t.val + d, by omega⟩
          dst_eq := fun t => by
            by_cases h : t.val < i.val
            · by_cases h1 : t.val + 1 < i.val
              · simp only [Fin.val_succ, h, h1, ↓reduceDIte]; exact W.dst_eq ⟨t.val, by omega⟩
              · have heqI : t.val + 1 = i.val := by omega
                have hDst := W.dst_eq ⟨t.val, by omega⟩
                simp only [Fin.val_succ, h, h1, ↓reduceDIte]
                have hA : (⟨t.val + 1, by omega⟩ : Fin (k₀ + 1)) = i.castSucc :=
                  Fin.ext (by simp only [Fin.val_castSucc]; omega)
                have hB : (⟨t.val + 1 + d, by omega⟩ : Fin (k₀ + 1)) = j.castSucc :=
                  Fin.ext (by simp only [Fin.val_castSucc, d]; omega)
                exact hDst.trans (by rw [show (⟨t.val, by omega⟩ : Fin k₀).succ = i.castSucc from hA, hEqij, ← hB])
            · have h1 : ¬ (t.val + 1 < i.val) := by omega
              simp only [Fin.val_succ, h, h1, ↓reduceDIte]
              exact (W.dst_eq ⟨t.val + d, by omega⟩).trans
                (congrArg W.verts (Fin.ext (by dsimp only [Fin.succ]; omega))) }
      -- Sum of windings of `W_in` and `W_out` equals `W.winding`!
      have hSumW : W_in.winding + W_out.winding = W.winding := by
        let eIdx : Fin d ⊕ Fin (k₀ - d) ≃ Fin k₀ :=
          { toFun := fun s =>
              match s with
              | Sum.inl t => ⟨i.val + t.val, by omega⟩
              | Sum.inr t => if h : t.val < i.val then ⟨t.val, by omega⟩ else ⟨t.val + d, by omega⟩
            invFun := fun t =>
              if h1 : t.val < i.val then Sum.inr ⟨t.val, by omega⟩
              else if h2 : t.val < j.val then Sum.inl ⟨t.val - i.val, by omega⟩
              else Sum.inr ⟨t.val - d, by omega⟩
            left_inv := fun s => by
              cases s with
              | inl t =>
                have h1 : ¬ (i.val + t.val < i.val) := by omega
                have h2 : i.val + t.val < j.val := by omega
                simp only [h1, h2, ↓reduceDIte]
                exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
              | inr t =>
                by_cases h : t.val < i.val
                · simp only [h, ↓reduceDIte]
                · have h1 : ¬ (t.val + d < i.val) := by omega
                  have h2 : ¬ (t.val + d < j.val) := by omega
                  simp only [h, h1, h2, ↓reduceDIte]
                  exact congrArg Sum.inr (Fin.ext (by dsimp only [d]; omega))
            right_inv := fun t => by
              by_cases h1 : t.val < i.val
              · simp only [h1, ↓reduceDIte]
              · by_cases h2 : t.val < j.val
                · simp only [h1, h2, ↓reduceDIte]; exact Fin.ext (by dsimp only; omega)
                · have h3 : ¬ (t.val - d < i.val) := by omega
                  simp only [h1, h2, h3, ↓reduceDIte]; exact Fin.ext (by dsimp only [d]; omega) }
        unfold FinArcWalk.winding
        rw [← Equiv.sum_comp eIdx, Fintype.sum_sum_type]
        congr 1
        apply Finset.sum_congr rfl; intro t _
        by_cases h : t.val < i.val <;> simp only [W_out, eIdx, Equiv.coe_fn_mk, h, ↓reduceDIte]
      by_cases hIn0 : W_in.winding = 0
      · have hOutNe : W_out.winding ≠ 0 := by omega
        have hOut0 : W_out.verts 0 = W.verts 0 := by
          by_cases hi0 : 0 < i.val
          · simp only [W_out, Fin.val_zero, hi0, ↓reduceDIte]; rfl
          · have hiEq0 : i.val = 0 := by omega
            simp only [W_out, Fin.val_zero, hi0, ↓reduceDIte]
            have hA : (⟨0 + d, by omega⟩ : Fin (k₀ + 1)) = j.castSucc :=
              Fin.ext (by simp only [Fin.val_castSucc, d]; omega)
            have hB : (0 : Fin (k₀ + 1)) = i.castSucc :=
              Fin.ext (by simp only [Fin.val_castSucc, Fin.val_zero]; omega)
            rw [hA, ← hEqij, ← hB]
        have hOutLast : W_out.verts (Fin.last (k₀ - d)) = W.verts (Fin.last k₀) := by
          have hNotLt : ¬ (k₀ - d < i.val) := by omega
          simp only [W_out, Fin.val_last, hNotLt, ↓reduceDIte]
          exact congrArg W.verts (Fin.ext (by dsimp only [Fin.last, d]; omega))
        exact Nat.find_min hExLen (show k₀ - d < k₀ by omega)
          ⟨W_out, hOut0 ▸ hW0Mem, hOut0.trans (hWClosed.trans hOutLast.symm), hOutNe⟩
      · have hInClosed : W_in.verts 0 = W_in.verts (Fin.last d) := by
          have hA : (⟨i.val + 0, by omega⟩ : Fin (k₀ + 1)) = i.castSucc :=
            Fin.ext (by simp only [Fin.val_castSucc]; omega)
          have hB : (⟨i.val + d, by omega⟩ : Fin (k₀ + 1)) = j.castSucc :=
            Fin.ext (by simp only [Fin.val_castSucc, d]; omega)
          change W.verts ⟨i.val + 0, _⟩ = W.verts ⟨i.val + d, _⟩
          rw [hA, hB]; exact hEqij
        exact Nat.find_min hExLen hdLt ⟨W_in, hVertInComp i.castSucc, hInClosed, hIn0⟩
    have hAbsLt := W.abs_winding_lt hWClosed hWNe
    have hWalkV : ArcWalk arcs (W.verts 0) (W.verts 0) W.winding :=
      hWClosed ▸ W.toArcWalk
    rcases (Finset.mem_filter.mp hW0Mem).2 with ⟨wu, hwu⟩
    have hWalkU : ArcWalk arcs u u W.winding := by
      have h := (hwu.trans hWalkV).trans hwu.symm
      convert h using 1; ring
    have hWalkAbs : ArcWalk arcs u u |W.winding| := by
      rcases le_or_gt 0 W.winding with hnn | hneg
      · rwa [abs_of_nonneg hnn]
      · rw [abs_of_neg hneg]; exact hWalkU.symm
    let m : ℕ := W.winding.natAbs
    have hmEq : (m : ℤ) = |W.winding| := Int.natCast_natAbs W.winding
    have hmPos : 0 < m := by omega
    have hmLe : mGen u ≤ m := by
      dsimp only [mGen]; simp only [huPos, ↓reduceDIte]
      exact Nat.find_min' huPos ⟨hmPos, hmEq.symm ▸ hWalkAbs⟩
    omega
  -- Now choose `p ∈ {2, 3}` dividing `mGen (rep u)` for EVERY `u : Fin L`!
  have hExP : ∃ p : ℕ, (p = 2 ∨ p = 3) ∧ ∀ u : Fin L, (p : ℤ) ∣ (mGen (rep u) : ℤ) := by
    by_cases hAny : ∃ u : Fin L, hasPosW (rep u)
    · rcases hAny with ⟨u₀, hu₀⟩
      have hB0 := hmGen_lt_card (rep u₀) hu₀
      have hCardLe : (compSet (rep u₀)).card ≤ 4 :=
        le_trans (Finset.card_le_univ _) (by simpa [Fintype.card_fin] using hL4)
      have hpCases : mGen (rep u₀) = 2 ∨ mGen (rep u₀) = 3 := by omega
      refine ⟨mGen (rep u₀), hpCases, fun u => ?_⟩
      by_cases hu : hasPosW (rep u)
      · have hBu := hmGen_lt_card (rep u) hu
        -- Two components of size ≥ 3 inside `Fin L` (`L ≤ 4`) must intersect, hence coincide!
        have hInter : ((compSet (rep u₀)) ∩ (compSet (rep u))).Nonempty := by
          by_contra hEmpty
          rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
          have hDisj : Disjoint (compSet (rep u₀)) (compSet (rep u)) :=
            Finset.disjoint_iff_inter_eq_empty.mpr hEmpty
          have hUnion := Finset.card_union_of_disjoint hDisj
          have hLe : ((compSet (rep u₀)) ∪ (compSet (rep u))).card ≤ 4 :=
            le_trans (Finset.card_le_univ _) (by simpa [Fintype.card_fin] using hL4)
          omega
        rcases hInter with ⟨v, hv⟩
        have hv1 : CanReach (rep u₀) v := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2
        have hv2 : CanReach (rep u) v := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
        have hSame : rep (rep u₀) = rep (rep u) := hRepEq (hTrans hv1 (hSymm hv2))
        have hIdem : ∀ x, rep (rep x) = rep x := fun x => hRepEq (hRepReach x)
        rw [hIdem, hIdem] at hSame
        rw [← hSame]
      · have h0 : mGen (rep u) = 0 := by dsimp only [mGen]; simp only [hu, ↓reduceDIte]
        rw [h0, Nat.cast_zero]; exact dvd_zero _
    · push Not at hAny
      refine ⟨2, Or.inl rfl, fun u => ?_⟩
      have h0 : mGen (rep u) = 0 := by dsimp only [mGen]; simp only [hAny u, ↓reduceDIte]
      rw [h0, Nat.cast_zero]; exact dvd_zero _
  rcases hExP with ⟨p, hp, hpDvd⟩
  refine ⟨p, φ, hp, fun a ha => ?_⟩
  have hReach : CanReach a.start a.arcEnd :=
    ⟨a.arcWinding, by simpa using ArcWalk.fwd a ha rfl rfl (ArcWalk.nil _)⟩
  have hreq := hRepEq hReach
  have hClosed : ArcWalk arcs (rep a.start) (rep a.start) (φ a.start + a.arcWinding - φ a.arcEnd) := by
    have h1 := hφ_walk a.start
    have h2 : ArcWalk arcs a.start a.arcEnd a.arcWinding :=
      by simpa using ArcWalk.fwd a ha rfl rfl (ArcWalk.nil _)
    have h3 : ArcWalk arcs a.arcEnd (rep a.start) (-φ a.arcEnd) := hreq ▸ (hφ_walk a.arcEnd).symm
    have htot := (h1.trans h2).trans h3
    convert htot using 1; ring
  exact dvd_trans (hpDvd a.start) (hmGen_dvd (rep a.start) _ hClosed)

/-- Matrix-product tensor on `cycleInc L` with constant leg domain `Fin 2`. -/
def mat2CycleTensor {K : Type} {L : ℕ} [NeZero L]
    (M : Fin L → Matrix (Fin 2) (Fin 2) K) (e : Fin L) :
    HNTensorK K (fun _ : Fin L => Fin 2) (cycleInc L e) :=
  fun x => M e (x ⟨e, by simp [cycleInc]⟩) (x ⟨e + 1, by simp [cycleInc]⟩)

/-- Ordered forward matrix product of `k` consecutive sites starting at `u : Fin L`. -/
def mat2ArcProd {K : Type} [Field K] {L : ℕ} [NeZero L]
    (M : Fin L → Matrix (Fin 2) (Fin 2) K) : Fin L → ℕ → Matrix (Fin 2) (Fin 2) K
  | _, 0 => 1
  | u, k + 1 => mat2ArcProd M u k * M (u + finNat L k)

lemma evalSubTNK_mat2CycleTensor_openArc {K : Type} [Field K] {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (M : Fin L → Matrix (Fin 2) (Fin 2) K) (a : OpenArc L)
    (x : LegAssign (fun _ : Fin L => Fin 2) a.arcBoundary) :
    evalSubTNK (cycleInc L) (mat2CycleTensor M) a.arcFactors a.arcBoundary x =
      mat2ArcProd M a.start a.len
        (x ⟨a.start, by simp [OpenArc.arcBoundary]⟩)
        (x ⟨a.arcEnd, by simp [OpenArc.arcBoundary]⟩) := by
  rcases a with ⟨u, len, hpos, hlt⟩
  revert x
  induction len with
  | zero => omega
  | succ m ih =>
    intro x
    by_cases hm0 : m = 0
    · subst hm0
      have hfac : (OpenArc.mk u 1 hpos hlt).arcFactors = {u} := by
        ext e; simp [OpenArc.arcFactors]
      have hbd : (OpenArc.mk u 1 hpos hlt).arcBoundary = {u, u + 1} := by
        simp [OpenArc.arcBoundary, OpenArc.arcEnd]
      have hWempty : (OpenArc.mk u 1 hpos hlt).arcFactors.biUnion (cycleInc L) \
          (OpenArc.mk u 1 hpos hlt).arcBoundary = ∅ := by
        rw [hfac, hbd]; ext l; simp [cycleInc]
      unfold evalSubTNK
      let w₀ : LegAssign (fun _ : Fin L => Fin 2)
          ((OpenArc.mk u 1 hpos hlt).arcFactors.biUnion (cycleInc L) \
            (OpenArc.mk u 1 hpos hlt).arcBoundary) :=
        fun l => absurd (by rw [← hWempty]; exact l.2) (Finset.notMem_empty _)
      rw [Finset.sum_eq_single w₀]
      · have huMem : u ∈ (OpenArc.mk u 1 hpos hlt).arcFactors := by
          rw [hfac]; exact Finset.mem_singleton_self u
        rw [Finset.prod_eq_single (⟨u, huMem⟩ : ↥(OpenArc.mk u 1 hpos hlt).arcFactors)]
        · have huBd : u ∈ (OpenArc.mk u 1 hpos hlt).arcBoundary := by
            rw [hbd]; exact Finset.mem_insert_self u {u + 1}
          have hu1Bd : u + 1 ∈ (OpenArc.mk u 1 hpos hlt).arcBoundary := by
            rw [hbd]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self (u + 1))
          simp only [mat2CycleTensor, mat2ArcProd, Matrix.one_mul, finNat_zero, add_zero,
            huBd, hu1Bd, ↓reduceDIte]
          rfl
        · intro e _ hne'; exact absurd (Subtype.ext (Finset.mem_singleton.mp (hfac ▸ e.2))) hne'
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro w _ hne'; exfalso; apply hne'; funext l
        exact absurd (by rw [← hWempty]; exact l.2) (Finset.notMem_empty _)
      · intro h; exact absurd (Finset.mem_univ w₀) h
    · have hmPos : 1 ≤ m := by omega
      have hmLt : m < L := by omega
      let aPrev : OpenArc L := ⟨u, m, hmPos, hmLt⟩
      let aCur : OpenArc L := ⟨u, m + 1, hpos, hlt⟩
      let eLast : Fin L := u + finNat L m
      have heLastEnd : eLast + 1 = aCur.arcEnd := by
        simp [eLast, aCur, OpenArc.arcEnd, finNat_add, finNat_one, add_assoc]
      have hFacSplit : aCur.arcFactors = insert eLast aPrev.arcFactors := by
        ext e; simp [aCur, aPrev, OpenArc.arcFactors, Finset.range_add_one, eLast]
      have heLast_notMem : eLast ∉ aPrev.arcFactors := by
        intro hm
        rcases Finset.mem_image.mp hm with ⟨t, ht, hteq⟩
        have htLt : t < m := Finset.mem_range.mp ht
        dsimp only [aPrev, eLast] at hteq
        have hv := congrArg Fin.val (add_left_cancel hteq)
        simp only [finNat_val, Nat.mod_eq_of_lt (lt_trans htLt hmLt),
          Nat.mod_eq_of_lt hmLt] at hv
        omega
      have heLast_ne_u : eLast ≠ u := aPrev.start_ne_end.symm
      have heLast_ne_end : eLast ≠ aCur.arcEnd := by
        intro h
        dsimp only [eLast, aCur, OpenArc.arcEnd] at h
        have hv := congrArg Fin.val (add_left_cancel h)
        simp only [finNat_val, Nat.mod_eq_of_lt hmLt, Nat.mod_eq_of_lt hlt] at hv
        omega
      have hu_ne_end : u ≠ aCur.arcEnd := aCur.start_ne_end
      have hWsplit : aCur.arcFactors.biUnion (cycleInc L) \ aCur.arcBoundary =
          insert eLast (aPrev.arcFactors.biUnion (cycleInc L) \ aPrev.arcBoundary) := by
        ext l
        simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert, OpenArc.arcBoundary,
          Finset.mem_singleton, not_or]
        constructor
        · rintro ⟨⟨e, he, hle⟩, hlu, hleEnd⟩
          rw [hFacSplit, Finset.mem_insert] at he
          rcases he with rfl | hePrev
          · simp only [cycleInc, Finset.mem_insert, Finset.mem_singleton] at hle
            rcases hle with rfl | rfl
            · exact Or.inl rfl
            · exact absurd heLastEnd hleEnd
          · by_cases hleL : l = eLast
            · exact Or.inl hleL
            · exact Or.inr ⟨⟨e, hePrev, hle⟩, hlu, hleL⟩
        · rintro (rfl | ⟨⟨e, hePrev, hle⟩, hlu, hleL⟩)
          · exact ⟨⟨eLast, by rw [hFacSplit]; exact Finset.mem_insert_self _ _, by simp [cycleInc]⟩,
              heLast_ne_u, heLast_ne_end⟩
          · refine ⟨⟨e, by rw [hFacSplit]; exact Finset.mem_insert_of_mem hePrev, hle⟩, hlu, ?_⟩
            intro hEq
            have hDeg := cycleInc_isDegTwo hL l
            have hEp := (hDeg.2 e).mp hle
            dsimp only at hEp
            rcases hEp with rfl | h1
            · -- `e = aCur.arcEnd`, impossible since `e ∈ aPrev.arcFactors` and `m + 1 < L`!
              rcases Finset.mem_image.mp hePrev with ⟨t, ht, hteq⟩
              have htLt : t < m := Finset.mem_range.mp ht
              dsimp only [aPrev, aCur, OpenArc.arcEnd] at hteq hEq
              have hv := congrArg Fin.val (add_left_cancel (hteq.trans hEq))
              simp only [finNat_val, Nat.mod_eq_of_lt (lt_trans htLt hmLt),
                Nat.mod_eq_of_lt hlt] at hv
              omega
            · -- `e = aCur.arcEnd - 1 = eLast`, impossible since `eLast ∉ aPrev.arcFactors`!
              have heEq : e = eLast := by
                rw [h1, hEq, ← heLastEnd, add_sub_cancel_right]
              exact heLast_notMem (heEq ▸ hePrev)
      have heLastNotInPrevW : eLast ∉ aPrev.arcFactors.biUnion (cycleInc L) \ aPrev.arcBoundary := by
        simp [OpenArc.arcBoundary, aPrev, OpenArc.arcEnd, eLast]
      let Wcur := aCur.arcFactors.biUnion (cycleInc L) \ aCur.arcBoundary
      let Wprev := aPrev.arcFactors.biUnion (cycleInc L) \ aPrev.arcBoundary
      let eW : (Fin 2 × LegAssign (fun _ : Fin L => Fin 2) Wprev) ≃
          LegAssign (fun _ : Fin L => Fin 2) Wcur :=
        { toFun := fun ⟨z, w⟩ ⟨lv, hlv⟩ =>
            if h : lv = eLast then z
            else w ⟨lv, by
              dsimp only [Wcur] at hlv; rw [hWsplit, Finset.mem_insert] at hlv
              exact hlv.resolve_left h⟩
          invFun := fun w =>
            (w ⟨eLast, by dsimp only [Wcur]; rw [hWsplit]; exact Finset.mem_insert_self _ _⟩,
             fun l => w ⟨l.val, by dsimp only [Wcur]; rw [hWsplit]; exact Finset.mem_insert_of_mem l.2⟩)
          left_inv := fun ⟨z, w⟩ => by
            refine Prod.ext (by simp) (funext fun l => ?_)
            have hne : l.val ≠ eLast := fun h => heLastNotInPrevW (h ▸ l.2)
            simp only [hne, ↓reduceDIte]
          right_inv := fun w => by
            funext ⟨l, hl⟩
            by_cases h : l = eLast
            · subst h; simp only [↓reduceDIte]
            · simp only [h, ↓reduceDIte] }
      let eFac : (Unit ⊕ ↥aPrev.arcFactors) ≃ ↥aCur.arcFactors :=
        { toFun := fun s =>
            match s with
            | Sum.inl () => ⟨eLast, hFacSplit ▸ Finset.mem_insert_self _ _⟩
            | Sum.inr e => ⟨e.val, hFacSplit ▸ Finset.mem_insert_of_mem e.2⟩
          invFun := fun e =>
            if h : e.val = eLast then Sum.inl ()
            else Sum.inr ⟨e.val, (Finset.mem_insert.mp (hFacSplit ▸ e.2)).resolve_left h⟩
          left_inv := fun s => by
            rcases s with ⟨⟩ | ⟨e, he⟩
            · simp only [↓reduceDIte]
            · have hne : e ≠ eLast := fun h => heLast_notMem (h ▸ he)
              simp only [hne, ↓reduceDIte]
          right_inv := fun e => by
            by_cases h : e.val = eLast
            · simp only [h, ↓reduceDIte]; exact Subtype.ext h.symm
            · simp only [h, ↓reduceDIte] }
      change evalSubTNK (cycleInc L) (mat2CycleTensor M) aCur.arcFactors aCur.arcBoundary x =
        (mat2ArcProd M u m * M eLast) (x ⟨u, _⟩) (x ⟨aCur.arcEnd, _⟩)
      rw [Matrix.mul_apply]
      unfold evalSubTNK
      rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro z _
      let xPrev : LegAssign (fun _ : Fin L => Fin 2) aPrev.arcBoundary := fun l =>
        if h : l.val = u then x ⟨u, by simp [OpenArc.arcBoundary]⟩ else z
      have hIH := ih hmPos hmLt xPrev
      have hXPrevU : xPrev ⟨u, by simp [aPrev, OpenArc.arcBoundary]⟩ = x ⟨u, by simp [OpenArc.arcBoundary]⟩ := by
        simp [xPrev]
      have hXPrevEnd : xPrev ⟨aPrev.arcEnd, by simp [aPrev, OpenArc.arcBoundary]⟩ = z := by
        have hne : aPrev.arcEnd ≠ u := aPrev.start_ne_end.symm
        simp only [xPrev, hne, ↓reduceDIte]
      rw [hXPrevU, hXPrevEnd] at hIH
      rw [← hIH]
      unfold evalSubTNK
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro w _
      rw [← Equiv.prod_comp eFac, Fintype.prod_sum_type, Fintype.prod_unique, mul_comm]
      congr 1
      · apply Finset.prod_congr rfl; intro e _
        apply congrArg (mat2CycleTensor M e.val); funext ⟨l, hl⟩
        have hNotEnd : l ≠ aCur.arcEnd := by
          intro hEq
          have hDeg := cycleInc_isDegTwo hL l
          have hEp := (hDeg.2 e.val).mp hl
          dsimp only at hEp
          rcases hEp with h1 | h1
          · rcases Finset.mem_image.mp e.2 with ⟨t, ht, hteq⟩
            have htLt : t < m := Finset.mem_range.mp ht
            dsimp only [aPrev, aCur, OpenArc.arcEnd] at hteq hEq
            have hv := congrArg Fin.val (add_left_cancel (hteq.trans (h1.trans hEq)))
            simp only [finNat_val, Nat.mod_eq_of_lt (lt_trans htLt hmLt),
              Nat.mod_eq_of_lt hlt] at hv
            omega
          · exact heLast_notMem ((h1.trans (by rw [hEq, ← heLastEnd, add_sub_cancel_right])) ▸ e.2)
        by_cases hlu : l = u
        · subst l
          have hmCur : u ∈ aCur.arcBoundary := by simp [aCur, OpenArc.arcBoundary]
          have hmPrev : u ∈ ({ start := u, len := m, hlen_pos := hmPos, hlen_lt := hmLt } : OpenArc L).arcBoundary := by
            simp [OpenArc.arcBoundary]
          simp only [hmCur, hmPrev, ↓reduceDIte, xPrev]
        · by_cases hleL : l = eLast
          · subst l
            have hmCur : eLast ∉ aCur.arcBoundary := by
              simp [aCur, OpenArc.arcBoundary, heLast_ne_u, heLast_ne_end]
            have hmPrev : eLast ∈ ({ start := u, len := m, hlen_pos := hmPos, hlen_lt := hmLt } : OpenArc L).arcBoundary := by
              simp [OpenArc.arcBoundary, OpenArc.arcEnd, eLast]
            simp only [hmCur, hmPrev, ↓reduceDIte, eW, Equiv.coe_fn_mk, xPrev, heLast_ne_u]
          · have hmCur : l ∉ aCur.arcBoundary := by
              simp [aCur, OpenArc.arcBoundary, hlu, hNotEnd]
            have hmPrev : l ∉ ({ start := u, len := m, hlen_pos := hmPos, hlen_lt := hmLt } : OpenArc L).arcBoundary := by
              simp [OpenArc.arcBoundary, OpenArc.arcEnd, hlu, hleL, eLast]
            simp only [hmCur, hmPrev, ↓reduceDIte, eW, Equiv.coe_fn_mk, hleL]
      · simp only [eFac, Equiv.coe_fn_mk, mat2CycleTensor]
        have hm1 : eLast ∉ aCur.arcBoundary := by
          simp [aCur, OpenArc.arcBoundary, heLast_ne_u, heLast_ne_end]
        have hm2 : eLast + 1 ∈ aCur.arcBoundary := by
          rw [heLastEnd]; simp [aCur, OpenArc.arcBoundary]
        simp only [hm1, hm2, ↓reduceDIte, eW, Equiv.coe_fn_mk]
        congr 2; exact Subtype.ext heLastEnd

lemma evalFullTNK_mat2CycleTensor {K : Type} [Field K] {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (M : Fin L → Matrix (Fin 2) (Fin 2) K) :
    evalFullTNK (cycleInc L) (mat2CycleTensor M) ∅ emptyLegAssign = (mat2ArcProd M 0 L).trace := by
  let a : OpenArc L := ⟨0, L - 1, by omega, by omega⟩
  have hLast1 : a.arcEnd = finNat L (L - 1) := by simp [a, OpenArc.arcEnd]
  have hLastPlus1 : a.arcEnd + 1 = 0 := by
    rw [hLast1, ← finNat_one, ← finNat_add, show L - 1 + 1 = L by omega, finNat_self]
  have hEndNe0 : a.arcEnd ≠ 0 := a.start_ne_end.symm
  have hNotMem : a.arcEnd ∉ a.arcFactors := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨t, ht, hteq⟩
    have htLt : t < L - 1 := Finset.mem_range.mp ht
    dsimp only [a, OpenArc.arcEnd] at hteq
    have hv := congrArg Fin.val (add_left_cancel hteq)
    simp only [finNat_val, Nat.mod_eq_of_lt (lt_trans htLt (by omega : L - 1 < L)),
      Nat.mod_eq_of_lt (by omega : L - 1 < L)] at hv
    omega
  have hUnivFac : (Finset.univ : Finset (Fin L)) = insert a.arcEnd a.arcFactors := by
    ext e; simp only [Finset.mem_univ, Finset.mem_insert, true_iff, a, OpenArc.arcFactors,
      Finset.mem_image, Finset.mem_range, zero_add]
    by_cases h : e.val = L - 1
    · left; rw [hLast1]; exact Fin.ext (by simp [h, Nat.mod_eq_of_lt (by omega : L - 1 < L)])
    · right; exact ⟨e.val, by have := e.2; omega, finNat_val_eq L e⟩
  have hBi : (Finset.univ : Finset (Fin L)).biUnion (cycleInc L) \ ∅ = Finset.univ := by
    ext l
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.notMem_empty, not_false_eq_true, and_true, iff_true]
    exact ⟨l, by simp [cycleInc]⟩
  have hBiA : a.arcFactors.biUnion (cycleInc L) = Finset.univ := by
    ext l
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    by_cases hl : l = a.arcEnd
    · refine ⟨a.start + finNat L (L - 2), Finset.mem_image.mpr ⟨L - 2, Finset.mem_range.mpr (by dsimp only [a]; omega), rfl⟩, ?_⟩
      have hAdd : a.start + finNat L (L - 2) + 1 = a.arcEnd := by
        rw [add_assoc, ← finNat_one, ← finNat_add, show L - 2 + 1 = L - 1 by omega]
      rw [hl, ← hAdd]; simp [cycleInc]
    · have hlMem : l ∈ a.arcFactors := (Finset.mem_insert.mp (hUnivFac ▸ Finset.mem_univ l)).resolve_left hl
      exact ⟨l, hlMem, by simp [cycleInc]⟩
  let Wa := a.arcFactors.biUnion (cycleInc L) \ a.arcBoundary
  let eW : (Fin 2 × Fin 2 × LegAssign (fun _ : Fin L => Fin 2) Wa) ≃
      LegAssign (fun _ : Fin L => Fin 2) ((Finset.univ : Finset (Fin L)).biUnion (cycleInc L) \ ∅) :=
    { toFun := fun ⟨x0, xE, w⟩ l =>
        if h0 : l.val = 0 then x0
        else if hE : l.val = a.arcEnd then xE
        else w ⟨l.val, Finset.mem_sdiff.mpr ⟨by rw [hBiA]; exact Finset.mem_univ l.val,
          by simp [OpenArc.arcBoundary, a, h0, hE]⟩⟩
      invFun := fun w =>
        (w ⟨0, by rw [hBi]; exact Finset.mem_univ (0 : Fin L)⟩,
         w ⟨a.arcEnd, by rw [hBi]; exact Finset.mem_univ a.arcEnd⟩,
         fun l => w ⟨l.val, by rw [hBi]; exact Finset.mem_univ l.val⟩)
      left_inv := fun ⟨x0, xE, w⟩ => by
        refine Prod.ext (by simp) (Prod.ext (by simp [hEndNe0]) (funext fun l => ?_))
        have hNotBd := (Finset.mem_sdiff.mp l.2).2
        have h0 : l.val ≠ 0 := fun h => hNotBd (by simp [OpenArc.arcBoundary, a, h])
        have hE : l.val ≠ a.arcEnd := fun h => hNotBd (by simp [OpenArc.arcBoundary, a, h])
        simp only [h0, hE, ↓reduceDIte]
      right_inv := fun w => by
        funext ⟨l, hl⟩
        by_cases h0 : l = 0
        · subst h0; simp only [↓reduceDIte]
        · by_cases hE : l = a.arcEnd
          · subst hE; simp only [h0, ↓reduceDIte]
          · simp only [h0, hE, ↓reduceDIte] }
  let eFac : (Unit ⊕ ↥a.arcFactors) ≃ ↥(Finset.univ : Finset (Fin L)) :=
    { toFun := fun s =>
        match s with
        | Sum.inl () => ⟨a.arcEnd, Finset.mem_univ _⟩
        | Sum.inr e => ⟨e.val, Finset.mem_univ _⟩
      invFun := fun e =>
        if h : e.val = a.arcEnd then Sum.inl ()
        else Sum.inr ⟨e.val, (Finset.mem_insert.mp (hUnivFac ▸ e.2)).resolve_left h⟩
      left_inv := fun s => by
        rcases s with ⟨⟩ | ⟨e, he⟩
        · simp only [↓reduceDIte]
        · have hne : e ≠ a.arcEnd := fun h => hNotMem (h ▸ he)
          simp only [hne, ↓reduceDIte]
      right_inv := fun e => by
        by_cases h : e.val = a.arcEnd
        · simp only [h, ↓reduceDIte]; exact Subtype.ext h.symm
        · simp only [h, ↓reduceDIte] }
  have hLsplit : L = (L - 1) + 1 := by omega
  rw [show mat2ArcProd M 0 L = mat2ArcProd M 0 (L - 1) * M a.arcEnd from
    congrArg (mat2ArcProd M 0) hLsplit]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  unfold evalFullTNK evalSubTNK
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x0 _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro xE _
  let xBd : LegAssign (fun _ : Fin L => Fin 2) a.arcBoundary := fun l =>
    if l.val = 0 then x0 else xE
  have hArc := evalSubTNK_mat2CycleTensor_openArc hL M a xBd
  have hxBd0 : xBd ⟨a.start, by simp [OpenArc.arcBoundary]⟩ = x0 := by simp [xBd, a]
  have hxBdE : xBd ⟨a.arcEnd, by simp [OpenArc.arcBoundary]⟩ = xE := by simp [xBd, hEndNe0]
  rw [hxBd0, hxBdE] at hArc
  rw [← hArc]
  unfold evalSubTNK
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro w _
  rw [← Equiv.prod_comp eFac, Fintype.prod_sum_type, Fintype.prod_unique, mul_comm]
  congr 1
  · apply Finset.prod_congr rfl; intro e _
    apply congrArg (mat2CycleTensor M e.val); funext ⟨l, hl⟩
    by_cases h0 : l = 0
    · subst h0
      have hm : (0 : Fin L) ∈ a.arcBoundary := by simp [OpenArc.arcBoundary, a]
      simp only [Finset.notMem_empty, hm, ↓reduceDIte, eW, Equiv.coe_fn_mk, xBd, ↓reduceIte]
    · by_cases hE : l = a.arcEnd
      · subst hE
        have hm : a.arcEnd ∈ a.arcBoundary := by simp [OpenArc.arcBoundary]
        simp only [Finset.notMem_empty, hm, ↓reduceDIte, eW, Equiv.coe_fn_mk, h0, xBd,
          ↓reduceIte]
      · have hm : l ∉ a.arcBoundary := by simp [OpenArc.arcBoundary, a, h0, hE]
        simp only [Finset.notMem_empty, hm, ↓reduceDIte, eW, Equiv.coe_fn_mk, h0, hE]
  · simp only [eFac, Equiv.coe_fn_mk, mat2CycleTensor, Finset.notMem_empty, ↓reduceDIte,
      eW, hEndNe0, hLastPlus1]

/-- Companion matrix `R = !![0, -1; 1, -1]` of order 3 over any field `K`. -/
def matR (K : Type) [Field K] : Matrix (Fin 2) (Fin 2) K :=
  !![0, -1; 1, -1]

/-- Integer power of `matR K` reduced modulo 3. -/
def matRPow (K : Type) [Field K] (z : ℤ) : Matrix (Fin 2) (Fin 2) K :=
  if z % 3 = 0 then 1
  else if z % 3 = 1 then matR K
  else matR K * matR K

lemma matR_cube (K : Type) [Field K] : matR K * matR K * matR K = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matR, Matrix.mul_apply, Fin.sum_univ_two]

lemma matRPow_zero (K : Type) [Field K] : matRPow K 0 = 1 := by
  simp [matRPow]

lemma matRPow_one (K : Type) [Field K] : matRPow K 1 = matR K := by
  simp [matRPow]

lemma matRPow_of_dvd (K : Type) [Field K] {z : ℤ} (h : (3 : ℤ) ∣ z) : matRPow K z = 1 := by
  have hm : z % 3 = 0 := Int.emod_eq_zero_of_dvd h
  simp [matRPow, hm]

lemma matRPow_add (K : Type) [Field K] (a b : ℤ) :
    matRPow K (a + b) = matRPow K a * matRPow K b := by
  have hMod : ∀ x : ℤ, x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := fun x => by omega
  have hR3 := matR_cube K
  have hR4 : matR K * matR K * (matR K * matR K) = matR K := by
    calc matR K * matR K * (matR K * matR K)
        = (matR K * matR K * matR K) * matR K := by simp only [Matrix.mul_assoc]
      _ = 1 * matR K := by rw [hR3]
      _ = matR K := Matrix.one_mul _
  rcases hMod a with ha | ha | ha <;> rcases hMod b with hb | hb | hb
  · have hab : (a + b) % 3 = 0 := by omega
    simp [matRPow, ha, hb, hab]
  · have hab : (a + b) % 3 = 1 := by omega
    simp [matRPow, ha, hb, hab]
  · have hab : (a + b) % 3 = 2 := by omega
    simp [matRPow, ha, hb, hab]
  · have hab : (a + b) % 3 = 1 := by omega
    simp [matRPow, ha, hb, hab]
  · have hab : (a + b) % 3 = 2 := by omega
    simp [matRPow, ha, hb, hab]
  · have hab : (a + b) % 3 = 0 := by omega
    simp [matRPow, ha, hb, hab]
    calc (1 : Matrix (Fin 2) (Fin 2) K) = matR K * matR K * matR K := hR3.symm
      _ = matR K * (matR K * matR K) := Matrix.mul_assoc _ _ _
  · have hab : (a + b) % 3 = 2 := by omega
    simp [matRPow, ha, hb, hab]
  · have hab : (a + b) % 3 = 0 := by omega
    simp [matRPow, ha, hb, hab, hR3]
  · have hab : (a + b) % 3 = 1 := by omega
    simp [matRPow, ha, hb, hab, hR4]

/-- Hub matrix `D = (-I - 5 R) / 3` giving `tr(D) = 1` and `tr(D R) = 2`. -/
noncomputable def matD (K : Type) [Field K] : Matrix (Fin 2) (Fin 2) K :=
  (-(1 : K) / 3) • (1 : Matrix (Fin 2) (Fin 2) K) + (-(5 : K) / 3) • matR K

lemma matD_comm_matRPow (K : Type) [Field K] (z : ℤ) :
    matD K * matRPow K z = matRPow K z * matD K := by
  have hCommR : matD K * matR K = matR K * matD K := by
    simp only [matD, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
  unfold matRPow
  split_ifs
  · simp
  · exact hCommR
  · rw [← Matrix.mul_assoc, hCommR, Matrix.mul_assoc, hCommR, ← Matrix.mul_assoc]

lemma matD_trace {K : Type} [Field K] (h3 : (3 : K) ≠ 0) : (matD K).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, matD, matR, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul]
  field_simp [h3]
  ring

lemma matD_mul_matR_trace {K : Type} [Field K] (h3 : (3 : K) ≠ 0) :
    (matD K * matR K).trace = 2 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply, matD, matR]
  field_simp [h3]
  ring

/-- **Dimension-2 Cycle Twin with Exact Targets `(1, 2)` for `3 ≤ L ≤ 4`:**
Over any field `K` with `(2 : K) ≠ 0` and `(3 : K) ≠ 0`, whenever `¬ HasUnitWindingComp arcs`
on `cycleInc L` (`3 ≤ L ≤ 4`), there exists a dimension-2 twin agreeing on `openArcPremSet arcs`
with exact full targets `1` and `2`! -/
theorem cycle_le4_dim2_targets_1_2 {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {L : ℕ} [NeZero L] (hL3 : 3 ≤ L) (hL4 : L ≤ 4)
    (arcs : Finset (OpenArc L)) (hNo : ¬ HasUnitWindingComp arcs) :
    ∃ (U₀ U₁ : ∀ i : Fin L, HNTensorK K (fun _ : Fin L => Fin 2) (cycleInc L i)),
      (∀ a ∈ arcs, evalSubTNK (cycleInc L) U₀ a.arcFactors a.arcBoundary =
        evalSubTNK (cycleInc L) U₁ a.arcFactors a.arcBoundary) ∧
      evalFullTNK (cycleInc L) U₀ ∅ emptyLegAssign = 1 ∧
      evalFullTNK (cycleInc L) U₁ ∅ emptyLegAssign = 2 := by
  rcases cycle_le4_exists_prime_div_2_or_3 hL3 hL4 arcs hNo with ⟨p, φ, hp, hDvd⟩
  let α : Fin L → ℤ := fun e => (if e.val = L - 1 then 1 else 0) + φ e - φ (e + 1)
  have hSumArc : ∀ (u : Fin L) (k : ℕ), k < L →
      (∑ t ∈ Finset.range k, α (u + finNat L t)) =
        φ u + (if L ≤ u.val + k then 1 else 0) - φ (u + finNat L k) := by
    intro u k; induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hkL
      rw [Finset.sum_range_succ, ih (by omega)]
      dsimp only [α]
      have hAdd : u + finNat L k + 1 = u + finNat L (k + 1) := by
        rw [finNat_add, finNat_one, add_assoc]
      rw [hAdd]
      have hval : (u + finNat L k).val = (u.val + k) % L := by
        simp [Fin.val_add, finNat_val, Nat.mod_eq_of_lt (by omega : k < L)]
      have hseam : (u + finNat L k).val = L - 1 ↔ u.val + k = L - 1 := by
        rw [hval]; have hs := u.2
        constructor
        · intro h
          by_cases hc : u.val + k < L
          · rw [Nat.mod_eq_of_lt hc] at h; exact h
          · have hsub : (u.val + k) % L = u.val + k - L := by
              have : u.val + k - L < L := by omega
              rw [← Nat.mod_eq_of_lt this]
              conv_lhs => rw [show u.val + k = (u.val + k - L) + L by omega]
              exact Nat.add_mod_right _ _
            rw [hsub] at h; omega
        · intro h; rw [h, Nat.mod_eq_of_lt (by omega)]
      by_cases hc1 : L ≤ u.val + k
      · have hc2 : L ≤ u.val + (k + 1) := by omega
        have hns : ¬ (u + finNat L k).val = L - 1 := by rw [hseam]; omega
        simp only [hc1, hc2, hns, ↓reduceIte]; ring
      · by_cases hsm : u.val + k = L - 1
        · have hc2 : L ≤ u.val + (k + 1) := by omega
          have hs' : (u + finNat L k).val = L - 1 := hseam.mpr hsm
          simp only [hc1, hc2, hs', ↓reduceIte]; ring
        · have hc2 : ¬ (L ≤ u.val + (k + 1)) := by omega
          have hns : ¬ (u + finNat L k).val = L - 1 := by rw [hseam]; exact hsm
          simp only [hc1, hc2, hns, ↓reduceIte]; ring
  have hSumFull : (∑ t ∈ Finset.range L, α ((0 : Fin L) + finNat L t)) = 1 := by
    have hLsplit : L = (L - 1) + 1 := by omega
    conv_lhs => arg 1; rw [hLsplit]
    rw [Finset.sum_range_succ, hSumArc 0 (L - 1) (by omega)]
    have hlt : ¬ (L ≤ (0 : Fin L).val + (L - 1)) := by simp; omega
    have hSeam : ((0 : Fin L) + finNat L (L - 1)).val = L - 1 := by
      simp [finNat_val, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
    have hAdd0 : (0 : Fin L) + finNat L (L - 1) + 1 = 0 := by
      rw [zero_add, ← finNat_one, ← finNat_add, show L - 1 + 1 = L by omega, finNat_self]
    simp only [hlt, ↓reduceIte, α, hSeam, hAdd0]
    ring
  -- General commuting-power helper: given hub matrix `H` and hom `G : ℤ → Matrix (Fin 2) (Fin 2) K`
  -- commuting with `H`, `mat2ArcProd` evaluates cleanly!
  have hCommProd : ∀ (H : Matrix (Fin 2) (Fin 2) K) (G : ℤ → Matrix (Fin 2) (Fin 2) K),
      G 0 = 1 → (∀ x y, G (x + y) = G x * G y) → (∀ x, H * G x = G x * H) →
      ∀ (u : Fin L) (k : ℕ), k ≤ L →
        mat2ArcProd (fun e => (if e = 0 then H else 1) * G (α e)) u k =
          mat2ArcProd (fun e => if e = 0 then H else 1) u k *
            G (∑ t ∈ Finset.range k, α (u + finNat L t)) := by
    intro H G hG0 hGadd hComm u k
    induction k with
    | zero => intro _; simp [mat2ArcProd, hG0]
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, hGadd]
      dsimp only [mat2ArcProd]
      rw [ih (by omega)]
      have hStepComm : ∀ (e : Fin L) (x : ℤ),
          G x * (if e = 0 then H else 1) = (if e = 0 then H else 1) * G x := by
        intro e x
        by_cases he : e = 0
        · simp only [he, ↓reduceIte]; exact (hComm x).symm
        · simp only [he, ↓reduceIte, Matrix.mul_one, Matrix.one_mul]
      calc mat2ArcProd (fun e => if e = 0 then H else 1) u k *
            G (∑ t ∈ Finset.range k, α (u + finNat L t)) *
            ((if u + finNat L k = 0 then H else 1) * G (α (u + finNat L k)))
          = mat2ArcProd (fun e => if e = 0 then H else 1) u k *
            (G (∑ t ∈ Finset.range k, α (u + finNat L t)) *
              (if u + finNat L k = 0 then H else 1)) * G (α (u + finNat L k)) := by
            simp only [Matrix.mul_assoc]
        _ = mat2ArcProd (fun e => if e = 0 then H else 1) u k *
            ((if u + finNat L k = 0 then H else 1) *
              G (∑ t ∈ Finset.range k, α (u + finNat L t))) * G (α (u + finNat L k)) := by
            rw [hStepComm]
        _ = mat2ArcProd (fun e => if e = 0 then H else 1) u k *
            (if u + finNat L k = 0 then H else 1) *
            (G (∑ t ∈ Finset.range k, α (u + finNat L t)) * G (α (u + finNat L k))) := by
            simp only [Matrix.mul_assoc]
  have hBaseFull : ∀ (H : Matrix (Fin 2) (Fin 2) K),
      mat2ArcProd (fun e : Fin L => if e = 0 then H else 1) 0 L = H := by
    intro H
    have hGen : ∀ k : ℕ, 1 ≤ k → k ≤ L →
        mat2ArcProd (fun e : Fin L => if e = 0 then H else 1) 0 k = H := by
      intro k hk1
      induction k with
      | zero => omega
      | succ k ih =>
        intro hkL
        by_cases hk0 : k = 0
        · subst hk0; simp [mat2ArcProd]
        · dsimp only [mat2ArcProd]
          rw [ih (by omega) (by omega)]
          have hne0 : finNat L k ≠ 0 := by
            intro h
            have hv := congrArg Fin.val h
            simp only [finNat_val, Nat.mod_eq_of_lt (by omega : k < L), Fin.val_zero] at hv
            omega
          simp only [zero_add, hne0, ↓reduceIte, Matrix.mul_one]
    exact hGen L (by omega) le_rfl
  rcases hp with rfl | rfl
  · -- Case `p = 2`: diagonal `diag(3/2, -1/2)` with sign character `G(z) = diag(1, (-1)^z)`.
    let H : Matrix (Fin 2) (Fin 2) K := !![(3 : K) / 2, 0; 0, -(1 : K) / 2]
    let G : ℤ → Matrix (Fin 2) (Fin 2) K :=
      fun z => !![1, 0; 0, if z % 2 = 0 then 1 else -1]
    have hG0 : G 0 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [G]
    have hGadd : ∀ x y : ℤ, G (x + y) = G x * G y := by
      intro x y
      have h2m : ∀ z : ℤ, z % 2 = 0 ∨ z % 2 = 1 := fun z => by omega
      rcases h2m x with hx | hx <;> rcases h2m y with hy | hy
      · have hxy : (x + y) % 2 = 0 := by omega
        simp only [G, hx, hy, hxy, ↓reduceIte]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · have hxy : (x + y) % 2 = 1 := by omega
        simp only [G, hx, hy, hxy, one_ne_zero, ↓reduceIte]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · have hxy : (x + y) % 2 = 1 := by omega
        simp only [G, hx, hy, hxy, one_ne_zero, ↓reduceIte]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · have hxy : (x + y) % 2 = 0 := by omega
        simp only [G, hx, hy, hxy, one_ne_zero, ↓reduceIte]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hComm : ∀ x : ℤ, H * G x = G x * H := by
      intro x; ext i j; fin_cases i <;> fin_cases j <;>
        simp [H, G, Matrix.mul_apply, Fin.sum_univ_two]
    let M₀ : Fin L → Matrix (Fin 2) (Fin 2) K := fun e => if e = 0 then H else 1
    let M₁ : Fin L → Matrix (Fin 2) (Fin 2) K := fun e => M₀ e * G (α e)
    refine ⟨mat2CycleTensor M₀, mat2CycleTensor M₁, ?_, ?_, ?_⟩
    · intro a ha; funext x
      rw [evalSubTNK_mat2CycleTensor_openArc hL3 M₀ a x,
          evalSubTNK_mat2CycleTensor_openArc hL3 M₁ a x,
          hCommProd H G hG0 hGadd hComm a.start a.len (le_of_lt a.hlen_lt),
          hSumArc a.start a.len a.hlen_lt]
      have hd : (2 : ℤ) ∣ (φ a.start + (if L ≤ a.start.val + a.len then 1 else 0) - φ (a.start + finNat L a.len)) :=
        hDvd a ha
      have hG1 : G (φ a.start + (if L ≤ a.start.val + a.len then 1 else 0) - φ (a.start + finNat L a.len)) = 1 := by
        have hm := Int.emod_eq_zero_of_dvd hd
        ext i j; fin_cases i <;> fin_cases j <;> simp [G, hm]
      rw [hG1, Matrix.mul_one]
    · rw [evalFullTNK_mat2CycleTensor hL3 M₀, hBaseFull H]
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, H]
      field_simp [h2]; ring
    · rw [evalFullTNK_mat2CycleTensor hL3 M₁,
          hCommProd H G hG0 hGadd hComm 0 L le_rfl, hBaseFull H, hSumFull]
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply, H, G]
      field_simp [h2]; ring
  · -- Case `p = 3`: hub `matD K` and powers `matRPow K`.
    let M₀ : Fin L → Matrix (Fin 2) (Fin 2) K := fun e => if e = 0 then matD K else 1
    let M₁ : Fin L → Matrix (Fin 2) (Fin 2) K := fun e => M₀ e * matRPow K (α e)
    refine ⟨mat2CycleTensor M₀, mat2CycleTensor M₁, ?_, ?_, ?_⟩
    · intro a ha; funext x
      have hd : (3 : ℤ) ∣ (φ a.start + (if L ≤ a.start.val + a.len then 1 else 0) - φ (a.start + finNat L a.len)) :=
        hDvd a ha
      rw [evalSubTNK_mat2CycleTensor_openArc hL3 M₀ a x,
          evalSubTNK_mat2CycleTensor_openArc hL3 M₁ a x,
          hCommProd (matD K) (matRPow K) (matRPow_zero K) (matRPow_add K) (matD_comm_matRPow K)
            a.start a.len (le_of_lt a.hlen_lt),
          hSumArc a.start a.len a.hlen_lt,
          matRPow_of_dvd K hd, Matrix.mul_one]
    · rw [evalFullTNK_mat2CycleTensor hL3 M₀, hBaseFull (matD K), matD_trace h3]
    · rw [evalFullTNK_mat2CycleTensor hL3 M₁,
          hCommProd (matD K) (matRPow K) (matRPow_zero K) (matRPow_add K) (matD_comm_matRPow K)
            0 L le_rfl, hBaseFull (matD K), hSumFull, matRPow_one K, matD_mul_matR_trace h3]

/-- Helper turning a failing connected `cycleInc L` (`3 ≤ L ≤ 4`) family into a dimension-2 twin
with exact targets `(1, 2)` over `K` (`ℝ` or `ℂ`). -/
lemma cycle_le4_not_entails_dim2_1_2 {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {L : ℕ} [NeZero L] (hL3 : 3 ≤ L) (hL4 : L ≤ 4)
    (Q : Finset (Finset (Fin L)))
    (hQConn : ∀ A ∈ Q, IsFactorConn (cycleInc L) A)
    (hNotReal : ¬ HyperTNEntails (cycleInc L) (exactPremSet (cycleInc L) Q)) :
    ∃ (U₀ U₁ : ∀ i : Fin L, HNTensorK K (fun _ : Fin L => Fin 2) (cycleInc L i)),
      (∀ A ∈ Q, evalSubTNK (cycleInc L) U₀ A (boundaryLegs (cycleInc L) A) =
        evalSubTNK (cycleInc L) U₁ A (boundaryLegs (cycleInc L) A)) ∧
      evalFullTNK (cycleInc L) U₀ ∅ emptyLegAssign = 1 ∧
      evalFullTNK (cycleInc L) U₁ ∅ emptyLegAssign = 2 := by
  classical
  have hNoUniv : Finset.univ ∉ Q := by
    intro hU
    apply hNotReal
    rw [← hyperTNEntailsK_real_iff, hyperTNEntailsK_exactPremSet_iff]
    intro Dom _ _ T₀ T₁ hP
    have h := hP Finset.univ hU
    rwa [boundaryLegs_univ] at h
  have hEachArc : ∀ A ∈ Q, ∃ a : OpenArc L, A = a.arcFactors ∧ boundaryLegs (cycleInc L) A = a.arcBoundary :=
    fun A hA => cycle_connected_proper_eq_openArc hL3 (hQConn A hA) (fun h => hNoUniv (h ▸ hA))
  let arcs : Finset (OpenArc L) := Q.attach.image (fun A => (hEachArc A.val A.2).choose)
  have hPremEq : exactPremSet (cycleInc L) Q = openArcPremSet arcs := by
    ext ⟨A, O⟩
    simp only [exactPremSet, openArcPremSet, arcs, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨B, hBQ, rfl, rfl⟩
      let a := (hEachArc B hBQ).choose
      have ha := (hEachArc B hBQ).choose_spec
      exact ⟨a, ⟨B, hBQ, rfl⟩, ha.1.symm, ha.2.symm⟩
    · rintro ⟨a, ⟨B, hBQ, rfl⟩, rfl, rfl⟩
      have ha := (hEachArc B hBQ).choose_spec
      exact ⟨B, hBQ, ha.1, ha.2⟩
  rw [hPremEq, cycle_openArc_hyperTNEntails_iff (by omega : 2 ≤ L)] at hNotReal
  rcases cycle_le4_dim2_targets_1_2 (K := K) h2 h3 hL3 hL4 arcs hNotReal with ⟨U₀, U₁, hArc, h0, h1⟩
  refine ⟨U₀, U₁, fun A hA => ?_, h0, h1⟩
  have hSpec := (hEachArc A hA).choose_spec
  have hMem : (hEachArc A hA).choose ∈ arcs :=
    Finset.mem_image.mpr ⟨⟨A, hA⟩, Finset.mem_attach _ _, rfl⟩
  funext x
  exact evalSubTNK_eq_of_eq_sets (cycleInc L) U₀ U₁ hSpec.1 hSpec.2 (hArc _ hMem) x

/-- **HEADLINE THEOREM 1B (`figure8_closedHub_34_real_cutoff`):**
On `C₃ ∨ C₄`, every failing connected closed-lobe family admits a **real** separating twin of
wire dimension `≤ 2`! -/
theorem figure8_closedHub_34_real_cutoff
    (P : Finset (Finset (Fig8Site 3 4)))
    (hConn : ∀ A ∈ P, IsFactorConn (figure8Inc 3 4) A)
    (hClosed : EveryHubInputClosesLobe 3 4 P) :
    ¬ HyperTNEntails (figure8Inc 3 4) (exactPremSet (figure8Inc 3 4) P) ↔
      TwinLE ℝ (figure8Inc 3 4) P 2 := by
  constructor
  · intro hNot
    rw [← hyperTNEntailsK_real_iff, figure8_closedHub_entails_iff (by norm_num) P hConn hClosed,
        not_or] at hNot
    have hQ1Conn : ∀ B ∈ fig8Proj1 3 4 P, IsFactorConn (cycleInc 3) B := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨A, hAf, rfl⟩
      rcases Finset.mem_filter.mp hAf with ⟨hAP, hCond⟩
      exact fig8Pull1_isFactorConn (hConn A hAP) hCond
    have hQ2Conn : ∀ B ∈ fig8Proj2 3 4 P, IsFactorConn (cycleInc 4) B := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨A, hAf, rfl⟩
      rcases Finset.mem_filter.mp hAf with ⟨hAP, hCond⟩
      exact fig8Pull2_isFactorConn (hConn A hAP) hCond
    rcases cycle_le4_not_entails_dim2_1_2 (K := ℝ) (by norm_num) (by norm_num)
      (by omega) (by omega) (fig8Proj1 3 4 P) hQ1Conn (by simpa [hyperTNEntailsK_real_iff] using hNot.1) with
      ⟨U₀, U₁, hUprem, hU0, hU1⟩
    rcases cycle_le4_not_entails_dim2_1_2 (K := ℝ) (by norm_num) (by norm_num)
      (by omega) (by omega) (fig8Proj2 3 4 P) hQ2Conn (by simpa [hyperTNEntailsK_real_iff] using hNot.2) with
      ⟨V₀, V₁, hVprem, hV0, hV1⟩
    let T₀ := glueFig8 U₀ V₀ (1 : ℝ)
    let T₁ := glueFig8 U₁ V₁ (2 : ℝ)
    have hGlue0 := scaledHubTensor_partialTrace U₀ V₀ (1 : ℝ) one_ne_zero hU0 hV0
    have hGlue1 := scaledHubTensor_partialTrace U₁ V₁ (2 : ℝ) (by norm_num) hU1 hV1
    refine ⟨Sum.elim (fun _ => Fin 2) (fun _ => Fin 2),
      fun l => inferInstance,
      fun l => inferInstance,
      fun | Sum.inl _ => (Fintype.card_fin 2).le | Sum.inr _ => (Fintype.card_fin 2).le,
      T₀, T₁, ?_, ?_⟩
    · intro A hAP
      have hCases :
          (((none : Fig8Site 3 4) ∉ A ∧ A ⊆ fig8Lobe1 3 4) ∨ fig8Lobe2 3 4 ⊆ A) ∨
          (((none : Fig8Site 3 4) ∉ A ∧ A ⊆ fig8Lobe2 3 4) ∨ fig8Lobe1 3 4 ⊆ A) := by
        by_cases hHub : (none : Fig8Site 3 4) ∈ A
        · rcases hClosed A hAP hHub with h1 | h2'
          · exact Or.inr (Or.inr h1)
          · exact Or.inl (Or.inr h2')
        · rcases fig8_conn_noHub_subset_lobe (hConn A hAP) hHub with h1 | h2'
          · exact Or.inl (Or.inl ⟨hHub, h1⟩)
          · exact Or.inr (Or.inl ⟨hHub, h2'⟩)
      rcases hCases with h1 | h2'
      · funext x
        rw [closedLobe_partialContract T₀ A h1 x, closedLobe_partialContract T₁ A h1 x,
            hGlue0.1, hGlue1.1]
        exact congrFun (hUprem _ (Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hAP, h1⟩, rfl⟩)) _
      · funext x
        rw [closedLobe_partialContract_lobe1 T₀ A h2' x,
            closedLobe_partialContract_lobe1 T₁ A h2' x,
            hGlue0.2, hGlue1.2]
        exact congrFun (hVprem _ (Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hAP, h2'⟩, rfl⟩)) _
    · rw [hnTensorK_empty_ne_iff, closedLobe_fullContract_lobe2 T₀, closedLobe_fullContract_lobe2 T₁,
          hGlue0.1, hGlue1.1]
      intro hEq
      have h12 : (1 : ℝ) = 2 := hU0.symm.trans (hEq.trans hU1)
      norm_num at h12
  · intro hTwin
    rw [← hyperTNEntailsK_real_iff]
    exact hTwin.not_hyperTNEntailsK

/-- **HEADLINE THEOREM 1C (`figure8_closedHub_34_complex_cutoff`):**
On `C₃ ∨ C₄`, every failing connected closed-lobe family admits a **complex** separating twin of
wire dimension `≤ 2`! -/
theorem figure8_closedHub_34_complex_cutoff
    (P : Finset (Finset (Fig8Site 3 4)))
    (hConn : ∀ A ∈ P, IsFactorConn (figure8Inc 3 4) A)
    (hClosed : EveryHubInputClosesLobe 3 4 P) :
    ¬ HyperTNEntailsK ℂ (figure8Inc 3 4) (exactPremSet (figure8Inc 3 4) P) ↔
      TwinLE ℂ (figure8Inc 3 4) P 2 := by
  constructor
  · intro hNot
    rw [figure8_closedHub_entails_iff (by norm_num) P hConn hClosed, not_or] at hNot
    have hQ1Conn : ∀ B ∈ fig8Proj1 3 4 P, IsFactorConn (cycleInc 3) B := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨A, hAf, rfl⟩
      rcases Finset.mem_filter.mp hAf with ⟨hAP, hCond⟩
      exact fig8Pull1_isFactorConn (hConn A hAP) hCond
    have hQ2Conn : ∀ B ∈ fig8Proj2 3 4 P, IsFactorConn (cycleInc 4) B := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨A, hAf, rfl⟩
      rcases Finset.mem_filter.mp hAf with ⟨hAP, hCond⟩
      exact fig8Pull2_isFactorConn (hConn A hAP) hCond
    have hNot1R : ¬ HyperTNEntails (cycleInc 3) (exactPremSet (cycleInc 3) (fig8Proj1 3 4 P)) := by
      rw [cycle_real_iff_complex (by omega) _ hQ1Conn]; exact hNot.1
    have hNot2R : ¬ HyperTNEntails (cycleInc 4) (exactPremSet (cycleInc 4) (fig8Proj2 3 4 P)) := by
      rw [cycle_real_iff_complex (by omega) _ hQ2Conn]; exact hNot.2
    rcases cycle_le4_not_entails_dim2_1_2 (K := ℂ) (by norm_num) (by norm_num)
      (by omega) (by omega) (fig8Proj1 3 4 P) hQ1Conn hNot1R with
      ⟨U₀, U₁, hUprem, hU0, hU1⟩
    rcases cycle_le4_not_entails_dim2_1_2 (K := ℂ) (by norm_num) (by norm_num)
      (by omega) (by omega) (fig8Proj2 3 4 P) hQ2Conn hNot2R with
      ⟨V₀, V₁, hVprem, hV0, hV1⟩
    let T₀ := glueFig8 U₀ V₀ (1 : ℂ)
    let T₁ := glueFig8 U₁ V₁ (2 : ℂ)
    have hGlue0 := scaledHubTensor_partialTrace U₀ V₀ (1 : ℂ) one_ne_zero hU0 hV0
    have hGlue1 := scaledHubTensor_partialTrace U₁ V₁ (2 : ℂ) (by norm_num) hU1 hV1
    refine ⟨Sum.elim (fun _ => Fin 2) (fun _ => Fin 2),
      fun l => inferInstance,
      fun l => inferInstance,
      fun | Sum.inl _ => (Fintype.card_fin 2).le | Sum.inr _ => (Fintype.card_fin 2).le,
      T₀, T₁, ?_, ?_⟩
    · intro A hAP
      have hCases :
          (((none : Fig8Site 3 4) ∉ A ∧ A ⊆ fig8Lobe1 3 4) ∨ fig8Lobe2 3 4 ⊆ A) ∨
          (((none : Fig8Site 3 4) ∉ A ∧ A ⊆ fig8Lobe2 3 4) ∨ fig8Lobe1 3 4 ⊆ A) := by
        by_cases hHub : (none : Fig8Site 3 4) ∈ A
        · rcases hClosed A hAP hHub with h1 | h2'
          · exact Or.inr (Or.inr h1)
          · exact Or.inl (Or.inr h2')
        · rcases fig8_conn_noHub_subset_lobe (hConn A hAP) hHub with h1 | h2'
          · exact Or.inl (Or.inl ⟨hHub, h1⟩)
          · exact Or.inr (Or.inl ⟨hHub, h2'⟩)
      rcases hCases with h1 | h2'
      · funext x
        rw [closedLobe_partialContract T₀ A h1 x, closedLobe_partialContract T₁ A h1 x,
            hGlue0.1, hGlue1.1]
        exact congrFun (hUprem _ (Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hAP, h1⟩, rfl⟩)) _
      · funext x
        rw [closedLobe_partialContract_lobe1 T₀ A h2' x,
            closedLobe_partialContract_lobe1 T₁ A h2' x,
            hGlue0.2, hGlue1.2]
        exact congrFun (hVprem _ (Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hAP, h2'⟩, rfl⟩)) _
    · rw [hnTensorK_empty_ne_iff, closedLobe_fullContract_lobe2 T₀, closedLobe_fullContract_lobe2 T₁,
          hGlue0.1, hGlue1.1]
      intro hEq
      have h12 : (1 : ℂ) = 2 := hU0.symm.trans (hEq.trans hU1)
      norm_num at h12
  · exact TwinLE.not_hyperTNEntailsK

/-! ### 1c. Sharp 7-Premise `d = 1 → 2` Witness on `C₃ ∨ C₄` (`figure8_closedHub_34_sharp`) -/

/-- The 5 non-hub sites of `C₃ ∨ C₄`: `x, y` on lobe 1 and `a, b, c` on lobe 2. -/
def f8x : Fig8Site 3 4 := some (Sum.inl ⟨1, by decide⟩)
def f8y : Fig8Site 3 4 := some (Sum.inl ⟨2, by decide⟩)
def f8a : Fig8Site 3 4 := some (Sum.inr ⟨1, by decide⟩)
def f8b : Fig8Site 3 4 := some (Sum.inr ⟨2, by decide⟩)
def f8c : Fig8Site 3 4 := some (Sum.inr ⟨3, by decide⟩)

/-- The 7-premise closed-lobe family on `C₃ ∨ C₄`: `{x, y}`, `{a, b, c}`, and the 5 complements
of individual non-hub sites. -/
def fig8_34_sharpPrem : Finset (Finset (Fig8Site 3 4)) :=
  { {f8x, f8y}, {f8a, f8b, f8c},
    Finset.univ.erase f8x, Finset.univ.erase f8y,
    Finset.univ.erase f8a, Finset.univ.erase f8b, Finset.univ.erase f8c }

lemma fig8_34_sharpPrem_closed : EveryHubInputClosesLobe 3 4 fig8_34_sharpPrem := by
  intro A hA hHub
  simp only [fig8_34_sharpPrem, Finset.mem_insert, Finset.mem_singleton] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; revert hHub; decide
  · exfalso; revert hHub; decide
  · right; decide
  · right; decide
  · left; decide
  · left; decide
  · left; decide

lemma fig8_34_sharpPrem_conn : ∀ A ∈ fig8_34_sharpPrem, IsFactorConn (figure8Inc 3 4) A := by
  intro A hA
  have hAdj : ∀ u v : Fig8Site 3 4, FactorAdj (figure8Inc 3 4) u v →
      ∀ B : Finset (Fig8Site 3 4), u ∈ B → v ∈ B →
        Relation.ReflTransGen (fun p q => p ∈ B ∧ q ∈ B ∧ FactorAdj (figure8Inc 3 4) p q) u v :=
    fun _ _ h _ hu hv => Relation.ReflTransGen.single ⟨hu, hv, h⟩
  have hx_y : FactorAdj (figure8Inc 3 4) f8x f8y := ⟨Sum.inl 2, by decide⟩
  have hy_x : FactorAdj (figure8Inc 3 4) f8y f8x := factorAdj_symm _ hx_y
  have hh_x : FactorAdj (figure8Inc 3 4) none f8x := ⟨Sum.inl 1, by decide⟩
  have hx_h : FactorAdj (figure8Inc 3 4) f8x none := factorAdj_symm _ hh_x
  have hh_y : FactorAdj (figure8Inc 3 4) none f8y := ⟨Sum.inl 0, by decide⟩
  have hy_h : FactorAdj (figure8Inc 3 4) f8y none := factorAdj_symm _ hh_y
  have hh_a : FactorAdj (figure8Inc 3 4) none f8a := ⟨Sum.inr 1, by decide⟩
  have ha_h : FactorAdj (figure8Inc 3 4) f8a none := factorAdj_symm _ hh_a
  have ha_b : FactorAdj (figure8Inc 3 4) f8a f8b := ⟨Sum.inr 2, by decide⟩
  have hb_a : FactorAdj (figure8Inc 3 4) f8b f8a := factorAdj_symm _ ha_b
  have hb_c : FactorAdj (figure8Inc 3 4) f8b f8c := ⟨Sum.inr 3, by decide⟩
  have hc_b : FactorAdj (figure8Inc 3 4) f8c f8b := factorAdj_symm _ hb_c
  have hc_h : FactorAdj (figure8Inc 3 4) f8c none := ⟨Sum.inr 0, by decide⟩
  have hh_c : FactorAdj (figure8Inc 3 4) none f8c := factorAdj_symm _ hc_h
  have hSites : ∀ e : Fig8Site 3 4, e = none ∨ e = f8x ∨ e = f8y ∨ e = f8a ∨ e = f8b ∨ e = f8c := by
    intro e
    cases e with
    | none => exact Or.inl rfl
    | some s =>
      cases s with
      | inl i =>
        rcases i with ⟨i, hi⟩
        fin_cases i
        · exact absurd rfl hi
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      | inr j =>
        rcases j with ⟨j, hj⟩
        fin_cases j
        · exact absurd rfl hj
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  -- Helper: to prove `IsFactorConn _ B`, exhibit a star root `r ∈ B` reachable to/from every `e ∈ B`.
  have hFromRoot : ∀ (B : Finset (Fig8Site 3 4)) (r : Fig8Site 3 4), r ∈ B →
      (∀ e ∈ B,
        Relation.ReflTransGen (fun p q => p ∈ B ∧ q ∈ B ∧ FactorAdj (figure8Inc 3 4) p q) r e ∧
        Relation.ReflTransGen (fun p q => p ∈ B ∧ q ∈ B ∧ FactorAdj (figure8Inc 3 4) p q) e r) →
      IsFactorConn (figure8Inc 3 4) B := fun B r hr h =>
    ⟨⟨r, hr⟩, fun u hu v hv => Relation.ReflTransGen.trans (h u hu).2 (h v hv).1⟩
  simp only [fig8_34_sharpPrem, Finset.mem_insert, Finset.mem_singleton] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine hFromRoot _ f8x (by decide) (fun e he => ?_)
    rcases Finset.mem_insert.mp he with rfl | h1
    · exact ⟨.refl, .refl⟩
    · rw [Finset.mem_singleton.mp h1]
      exact ⟨hAdj _ _ hx_y _ (by decide) (by decide), hAdj _ _ hy_x _ (by decide) (by decide)⟩
  · refine hFromRoot _ f8b (by decide) (fun e he => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨hAdj _ _ hb_a _ (by decide) (by decide), hAdj _ _ ha_b _ (by decide) (by decide)⟩
    · exact ⟨.refl, .refl⟩
    · exact ⟨hAdj _ _ hb_c _ (by decide) (by decide), hAdj _ _ hc_b _ (by decide) (by decide)⟩
  · refine hFromRoot _ none (by decide) (fun e he => ?_)
    rcases hSites e with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.refl, .refl⟩
    · exact absurd he (by decide)
    · exact ⟨hAdj _ _ hh_y _ (by decide) (by decide), hAdj _ _ hy_h _ (by decide) (by decide)⟩
    · exact ⟨hAdj _ _ hh_a _ (by decide) (by decide), hAdj _ _ ha_h _ (by decide) (by decide)⟩
    · exact ⟨.trans (hAdj _ _ hh_a _ (by decide) (by decide)) (hAdj _ _ ha_b _ (by decide) (by decide)),
             .trans (hAdj _ _ hb_a _ (by decide) (by decide)) (hAdj _ _ ha_h _ (by decide) (by decide))⟩
    · exact ⟨hAdj _ _ hh_c _ (by decide) (by decide), hAdj _ _ hc_h _ (by decide) (by decide)⟩
  · refine hFromRoot _ none (by decide) (fun e he => ?_)
    rcases hSites e with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.refl, .refl⟩
    · exact ⟨hAdj _ _ hh_x _ (by decide) (by decide), hAdj _ _ hx_h _ (by decide) (by decide)⟩
    · exact absurd he (by decide)
    · exact ⟨hAdj _ _ hh_a _ (by decide) (by decide), hAdj _ _ ha_h _ (by decide) (by decide)⟩
    · exact ⟨.trans (hAdj _ _ hh_a _ (by decide) (by decide)) (hAdj _ _ ha_b _ (by decide) (by decide)),
             .trans (hAdj _ _ hb_a _ (by decide) (by decide)) (hAdj _ _ ha_h _ (by decide) (by decide))⟩
    · exact ⟨hAdj _ _ hh_c _ (by decide) (by decide), hAdj _ _ hc_h _ (by decide) (by decide)⟩
  · refine hFromRoot _ none (by decide) (fun e he => ?_)
    rcases hSites e with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.refl, .refl⟩
    · exact ⟨hAdj _ _ hh_x _ (by decide) (by decide), hAdj _ _ hx_h _ (by decide) (by decide)⟩
    · exact ⟨hAdj _ _ hh_y _ (by decide) (by decide), hAdj _ _ hy_h _ (by decide) (by decide)⟩
    · exact absurd he (by decide)
    · exact ⟨.trans (hAdj _ _ hh_c _ (by decide) (by decide)) (hAdj _ _ hc_b _ (by decide) (by decide)),
             .trans (hAdj _ _ hb_c _ (by decide) (by decide)) (hAdj _ _ hc_h _ (by decide) (by decide))⟩
    · exact ⟨hAdj _ _ hh_c _ (by decide) (by decide), hAdj _ _ hc_h _ (by decide) (by decide)⟩
  · refine hFromRoot _ none (by decide) (fun e he => ?_)
    rcases hSites e with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.refl, .refl⟩
    · exact ⟨hAdj _ _ hh_x _ (by decide) (by decide), hAdj _ _ hx_h _ (by decide) (by decide)⟩
    · exact ⟨hAdj _ _ hh_y _ (by decide) (by decide), hAdj _ _ hy_h _ (by decide) (by decide)⟩
    · exact ⟨hAdj _ _ hh_a _ (by decide) (by decide), hAdj _ _ ha_h _ (by decide) (by decide)⟩
    · exact absurd he (by decide)
    · exact ⟨hAdj _ _ hh_c _ (by decide) (by decide), hAdj _ _ hc_h _ (by decide) (by decide)⟩
  · refine hFromRoot _ none (by decide) (fun e he => ?_)
    rcases hSites e with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.refl, .refl⟩
    · exact ⟨hAdj _ _ hh_x _ (by decide) (by decide), hAdj _ _ hx_h _ (by decide) (by decide)⟩
    · exact ⟨hAdj _ _ hh_y _ (by decide) (by decide), hAdj _ _ hy_h _ (by decide) (by decide)⟩
    · exact ⟨hAdj _ _ hh_a _ (by decide) (by decide), hAdj _ _ ha_h _ (by decide) (by decide)⟩
    · exact ⟨.trans (hAdj _ _ hh_a _ (by decide) (by decide)) (hAdj _ _ ha_b _ (by decide) (by decide)),
             .trans (hAdj _ _ hb_a _ (by decide) (by decide)) (hAdj _ _ ha_h _ (by decide) (by decide))⟩
    · exact absurd he (by decide)

/-- **HEADLINE THEOREM 1D (`figure8_closedHub_34_sharp`):**
The explicit 7-premise closed-lobe family `fig8_34_sharpPrem` on `C₃ ∨ C₄`:
1. Entails in dimension 1 over **EVERY** field `K` (in particular both `ℝ` and `ℂ`), via
   `t² = t³ = 1 → t = 1`;
2. Separates at dimension 2 with exact full targets `1 ≠ 2` over **EVERY** field `K` with
   `(2 : K) ≠ 0` and `(3 : K) ≠ 0` (in particular both `ℝ` and `ℂ`)! -/
theorem figure8_closedHub_34_sharp :
    (∀ (K : Type) [Field K]
        (T₁ T₂ : ∀ e : Fig8Site 3 4, HNTensorK K (fun _ => PUnit) (figure8Inc 3 4 e)),
        (∀ A ∈ fig8_34_sharpPrem,
          evalSubTNK (figure8Inc 3 4) T₁ A (boundaryLegs (figure8Inc 3 4) A) =
          evalSubTNK (figure8Inc 3 4) T₂ A (boundaryLegs (figure8Inc 3 4) A)) →
        evalFullTNK (figure8Inc 3 4) T₁ ∅ = evalFullTNK (figure8Inc 3 4) T₂ ∅) ∧
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 → (3 : K) ≠ 0 →
      ∃ (T₁ T₂ : ∀ e : Fig8Site 3 4, HNTensorK K (fun _ => Fin 2) (figure8Inc 3 4 e)),
        (∀ A ∈ fig8_34_sharpPrem,
          evalSubTNK (figure8Inc 3 4) T₁ A (boundaryLegs (figure8Inc 3 4) A) =
          evalSubTNK (figure8Inc 3 4) T₂ A (boundaryLegs (figure8Inc 3 4) A)) ∧
        evalFullTNK (figure8Inc 3 4) T₁ ∅ emptyLegAssign = 1 ∧
        evalFullTNK (figure8Inc 3 4) T₂ ∅ emptyLegAssign = 2) ∧
    TwinLE ℝ (figure8Inc 3 4) fig8_34_sharpPrem 2 ∧
    TwinLE ℂ (figure8Inc 3 4) fig8_34_sharpPrem 2 := by
  have hDim1 : ∀ (K : Type) [Field K]
      (T₁ T₂ : ∀ e : Fig8Site 3 4, HNTensorK K (fun _ => PUnit) (figure8Inc 3 4 e)),
      (∀ A ∈ fig8_34_sharpPrem,
        evalSubTNK (figure8Inc 3 4) T₁ A (boundaryLegs (figure8Inc 3 4) A) =
        evalSubTNK (figure8Inc 3 4) T₂ A (boundaryLegs (figure8Inc 3 4) A)) →
      evalFullTNK (figure8Inc 3 4) T₁ ∅ = evalFullTNK (figure8Inc 3 4) T₂ ∅ := by
    intro K _ T₁ T₂ hPrem
    funext x₀
    rw [legAssign_empty_eq x₀]
    let f₁ (e : Fig8Site 3 4) : K := T₁ e (fun _ => PUnit.unit)
    let f₂ (e : Fig8Site 3 4) : K := T₂ e (fun _ => PUnit.unit)
    have hProdEq : ∀ A ∈ fig8_34_sharpPrem, (∏ e ∈ A, f₁ e) = ∏ e ∈ A, f₂ e := by
      intro A hA
      have h := congrFun (hPrem A hA) (fun _ => PUnit.unit)
      rwa [evalSubTNK_dim1, evalSubTNK_dim1] at h
    unfold evalFullTNK
    rw [evalSubTNK_dim1, evalSubTNK_dim1]
    set P₁ : K := ∏ e : Fig8Site 3 4, f₁ e
    set P₂ : K := ∏ e : Fig8Site 3 4, f₂ e
    have hUnivSplit : ∀ (g : Fig8Site 3 4 → K) (v : Fig8Site 3 4),
        (∏ e : Fig8Site 3 4, g e) = g v * ∏ e ∈ Finset.univ.erase v, g e :=
      fun g v => (Finset.mul_prod_erase Finset.univ g (Finset.mem_univ v)).symm
    have hXY : f₁ f8x * f₁ f8y = f₂ f8x * f₂ f8y := by
      have h := hProdEq {f8x, f8y} (by simp [fig8_34_sharpPrem])
      rwa [Finset.prod_pair (by decide : f8x ≠ f8y), Finset.prod_pair (by decide : f8x ≠ f8y)] at h
    have hABC : f₁ f8a * (f₁ f8b * f₁ f8c) = f₂ f8a * (f₂ f8b * f₂ f8c) := by
      have h := hProdEq {f8a, f8b, f8c} (by simp [fig8_34_sharpPrem])
      rw [Finset.prod_insert (by decide : f8a ∉ ({f8b, f8c} : Finset (Fig8Site 3 4))),
          Finset.prod_pair (by decide : f8b ≠ f8c),
          Finset.prod_insert (by decide : f8a ∉ ({f8b, f8c} : Finset (Fig8Site 3 4))),
          Finset.prod_pair (by decide : f8b ≠ f8c)] at h
      exact h
    have hErase : ∀ v ∈ ({f8x, f8y, f8a, f8b, f8c} : Finset (Fig8Site 3 4)),
        (∏ e ∈ Finset.univ.erase v, f₁ e) = ∏ e ∈ Finset.univ.erase v, f₂ e := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;>
        exact hProdEq _ (by simp [fig8_34_sharpPrem])
    -- Core scalar argument: works identically whether `P₁ = 0` or `P₁ ≠ 0`!
    by_cases hP10 : P₁ = 0
    · by_cases hP20 : P₂ = 0
      · exact hP10.trans hP20.symm
      · exfalso
        have hF2nz : ∀ e : Fig8Site 3 4, f₂ e ≠ 0 := by
          intro e h0
          apply hP20
          exact Finset.prod_eq_zero (Finset.mem_univ e) h0
        have hEr2nz : ∀ v ∈ ({f8x, f8y, f8a, f8b, f8c} : Finset (Fig8Site 3 4)),
            (∏ e ∈ Finset.univ.erase v, f₁ e) ≠ 0 := by
          intro v hv
          rw [hErase v hv]
          exact Finset.prod_ne_zero_iff.mpr (fun e _ => hF2nz e)
        -- Every non-hub factor `f₁ v` is forced to be `0` because `f₁ v * (∏ erase v) = P₁ = 0`!
        have hF1x0 : f₁ f8x = 0 :=
          (mul_eq_zero.mp ((hUnivSplit f₁ f8x).symm.trans hP10)).resolve_right
            (hEr2nz f8x (by decide))
        rw [hF1x0, zero_mul] at hXY
        exact mul_ne_zero (hF2nz f8x) (hF2nz f8y) hXY.symm
    · -- `P₁ ≠ 0`: every `f₁ e ≠ 0`, hence every `f₂ v ≠ 0` and `f₁ v * P₂ = f₂ v * P₁`!
      have hF1nz : ∀ e : Fig8Site 3 4, f₁ e ≠ 0 := by
        intro e h0; exact hP10 (Finset.prod_eq_zero (Finset.mem_univ e) h0)
      have hRel : ∀ v ∈ ({f8x, f8y, f8a, f8b, f8c} : Finset (Fig8Site 3 4)),
          f₁ v * P₂ = f₂ v * P₁ := by
        intro v hv
        have hEr := hErase v hv
        have hErNz : (∏ e ∈ Finset.univ.erase v, f₁ e) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr (fun e _ => hF1nz e)
        have hMul : (f₁ v * P₂) * (∏ e ∈ Finset.univ.erase v, f₁ e) =
            (f₂ v * P₁) * (∏ e ∈ Finset.univ.erase v, f₁ e) := by
          calc (f₁ v * P₂) * (∏ e ∈ Finset.univ.erase v, f₁ e)
              = (f₁ v * ∏ e ∈ Finset.univ.erase v, f₁ e) * P₂ := by ring
            _ = P₁ * P₂ := by rw [← hUnivSplit f₁ v]
            _ = P₁ * (f₂ v * ∏ e ∈ Finset.univ.erase v, f₂ e) := by
                rw [show P₂ = ∏ e, f₂ e from rfl, hUnivSplit f₂ v]
            _ = (f₂ v * P₁) * (∏ e ∈ Finset.univ.erase v, f₁ e) := by rw [← hEr]; ring
        exact mul_right_cancel₀ hErNz hMul
      have hRelX := hRel f8x (by decide)
      have hRelY := hRel f8y (by decide)
      have hRelA := hRel f8a (by decide)
      have hRelB := hRel f8b (by decide)
      have hRelC := hRel f8c (by decide)
      -- From `f₁ x * f₁ y = f₂ x * f₂ y ≠ 0`, deduce `P₂² = P₁²`!
      have hSq : P₂ ^ 2 = P₁ ^ 2 := by
        have hNz : f₁ f8x * f₁ f8y ≠ 0 := mul_ne_zero (hF1nz f8x) (hF1nz f8y)
        apply mul_left_cancel₀ hNz
        calc (f₁ f8x * f₁ f8y) * P₂ ^ 2
            = (f₁ f8x * P₂) * (f₁ f8y * P₂) := by ring
          _ = (f₂ f8x * P₁) * (f₂ f8y * P₁) := by rw [hRelX, hRelY]
          _ = (f₂ f8x * f₂ f8y) * P₁ ^ 2 := by ring
          _ = (f₁ f8x * f₁ f8y) * P₁ ^ 2 := by rw [hXY]
      -- From `f₁ a * f₁ b * f₁ c = f₂ a * f₂ b * f₂ c ≠ 0`, deduce `P₂³ = P₁³`!
      have hCube : P₂ ^ 3 = P₁ ^ 3 := by
        have hNz : f₁ f8a * (f₁ f8b * f₁ f8c) ≠ 0 :=
          mul_ne_zero (hF1nz f8a) (mul_ne_zero (hF1nz f8b) (hF1nz f8c))
        apply mul_left_cancel₀ hNz
        calc (f₁ f8a * (f₁ f8b * f₁ f8c)) * P₂ ^ 3
            = (f₁ f8a * P₂) * ((f₁ f8b * P₂) * (f₁ f8c * P₂)) := by ring
          _ = (f₂ f8a * P₁) * ((f₂ f8b * P₁) * (f₂ f8c * P₁)) := by rw [hRelA, hRelB, hRelC]
          _ = (f₂ f8a * (f₂ f8b * f₂ f8c)) * P₁ ^ 3 := by ring
          _ = (f₁ f8a * (f₁ f8b * f₁ f8c)) * P₁ ^ 3 := by rw [hABC]
      -- Combine `P₂² = P₁²` and `P₂³ = P₁³` with `P₁ ≠ 0`: `P₁² * P₂ = P₂³ = P₁³ = P₁² * P₁`!
      have hP1sqNz : P₁ ^ 2 ≠ 0 := pow_ne_zero 2 hP10
      apply mul_left_cancel₀ hP1sqNz
      calc P₁ ^ 2 * P₁ = P₁ ^ 3 := by ring
        _ = P₂ ^ 3 := hCube.symm
        _ = P₂ ^ 2 * P₂ := by ring
        _ = P₁ ^ 2 * P₂ := by rw [hSq]
  -- Part 2: explicit dimension-2 twin over any field `K` with `2 ≠ 0` and `3 ≠ 0`.
  have hDim2 : ∀ (K : Type) [Field K], (2 : K) ≠ 0 → (3 : K) ≠ 0 →
      ∃ (T₁ T₂ : ∀ e : Fig8Site 3 4, HNTensorK K (fun _ => Fin 2) (figure8Inc 3 4 e)),
        (∀ A ∈ fig8_34_sharpPrem,
          evalSubTNK (figure8Inc 3 4) T₁ A (boundaryLegs (figure8Inc 3 4) A) =
          evalSubTNK (figure8Inc 3 4) T₂ A (boundaryLegs (figure8Inc 3 4) A)) ∧
        evalFullTNK (figure8Inc 3 4) T₁ ∅ emptyLegAssign = 1 ∧
        evalFullTNK (figure8Inc 3 4) T₂ ∅ emptyLegAssign = 2 := by
    intro K _ h2 h3
    -- Build the two projected open-arc families explicitly and certify `¬ HasUnitWindingComp`!
    let arcs3 : Finset (OpenArc 3) :=
      { ⟨1, 2, by omega, by omega⟩, ⟨2, 2, by omega, by omega⟩, ⟨0, 2, by omega, by omega⟩ }
    let arcs4 : Finset (OpenArc 4) :=
      { ⟨1, 3, by omega, by omega⟩, ⟨2, 3, by omega, by omega⟩,
        ⟨3, 3, by omega, by omega⟩, ⟨0, 3, by omega, by omega⟩ }
    have hNo3 : ¬ HasUnitWindingComp arcs3 := by
      rintro ⟨u, hW⟩
      let pot : Fin 3 → ℤ | 0 => 0 | 1 => 1 | 2 => 0
      have hInv : ∀ {v₁ v₂ : Fin 3} {w : ℤ}, ArcWalk arcs3 v₁ v₂ w →
          (2 : ℤ) ∣ (pot v₁ + w - pot v₂) := by
        intro v₁ v₂ w hw; induction hw with
        | nil v => simp
        | @fwd v₁ vm v₂ w' a ha hs he _ ih =>
          subst hs; subst he
          have hS : (2 : ℤ) ∣ (pot a.start + a.arcWinding - pot a.arcEnd) := by
            simp only [arcs3, Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl | rfl <;> decide
          have := dvd_add hS ih; convert this using 1; ring
        | @bwd v₁ vm v₂ w' a ha hs he _ ih =>
          subst hs; subst he
          have hS : (2 : ℤ) ∣ (pot a.arcEnd + (-a.arcWinding) - pot a.start) := by
            simp only [arcs3, Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl | rfl <;> decide
          have := dvd_add hS ih; convert this using 1; ring
      have h := hInv hW
      simp only [add_sub_cancel_left] at h
      omega
    have hNo4 : ¬ HasUnitWindingComp arcs4 := by
      rintro ⟨u, hW⟩
      let pot : Fin 4 → ℤ | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 0
      have hInv : ∀ {v₁ v₂ : Fin 4} {w : ℤ}, ArcWalk arcs4 v₁ v₂ w →
          (3 : ℤ) ∣ (pot v₁ + w - pot v₂) := by
        intro v₁ v₂ w hw; induction hw with
        | nil v => simp
        | @fwd v₁ vm v₂ w' a ha hs he _ ih =>
          subst hs; subst he
          have hS : (3 : ℤ) ∣ (pot a.start + a.arcWinding - pot a.arcEnd) := by
            simp only [arcs4, Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl | rfl | rfl <;> decide
          have := dvd_add hS ih; convert this using 1; ring
        | @bwd v₁ vm v₂ w' a ha hs he _ ih =>
          subst hs; subst he
          have hS : (3 : ℤ) ∣ (pot a.arcEnd + (-a.arcWinding) - pot a.start) := by
            simp only [arcs4, Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl | rfl | rfl <;> decide
          have := dvd_add hS ih; convert this using 1; ring
      have h := hInv hW
      simp only [add_sub_cancel_left] at h
      omega
    rcases cycle_le4_dim2_targets_1_2 (K := K) h2 h3 (by omega) (by omega) arcs3 hNo3 with
      ⟨U₀, U₁, hUarc, hU0, hU1⟩
    rcases cycle_le4_dim2_targets_1_2 (K := K) h2 h3 (by omega) (by omega) arcs4 hNo4 with
      ⟨V₀, V₁, hVarc, hV0, hV1⟩
    -- Notice `Sum.elim (fun _ : Fin 3 => Fin 2) (fun _ : Fin 4 => Fin 2)` is definitionally equal to
    -- `fun _ : Fig8Leg 3 4 => Fin 2` on both `inl` and `inr`; transport cleanly via `Equiv.cast`!
    let eDom : ∀ l : Fig8Leg 3 4, (Sum.elim (fun _ : Fin 3 => Fin 2) (fun _ : Fin 4 => Fin 2) l) ≃ Fin 2 :=
      fun l => match l with | Sum.inl _ => Equiv.refl _ | Sum.inr _ => Equiv.refl _
    let T₀Raw := glueFig8 U₀ V₀ (1 : K)
    let T₁Raw := glueFig8 U₁ V₁ (2 : K)
    let T₀ : ∀ e : Fig8Site 3 4, HNTensorK K (fun _ => Fin 2) (figure8Inc 3 4 e) :=
      fun e x => T₀Raw e (fun l => (eDom l.val).symm (x l))
    let T₁ : ∀ e : Fig8Site 3 4, HNTensorK K (fun _ => Fin 2) (figure8Inc 3 4 e) :=
      fun e x => T₁Raw e (fun l => (eDom l.val).symm (x l))
    have hEvalRaw : ∀ (TRaw : ∀ e : Fig8Site 3 4, HNTensorK K (Sum.elim (fun _ => Fin 2) (fun _ => Fin 2)) (figure8Inc 3 4 e))
        (A : Finset (Fig8Site 3 4)) (O : Finset (Fig8Leg 3 4))
        (x : LegAssign (fun _ => Fin 2) O),
        evalSubTNK (figure8Inc 3 4) (fun e y => TRaw e (fun l => (eDom l.val).symm (y l))) A O x =
          evalSubTNK (figure8Inc 3 4) TRaw A O (fun l => (eDom l.val).symm (x l)) := by
      intro TRaw A O x
      let eW : LegAssign (fun _ => Fin 2) (A.biUnion (figure8Inc 3 4) \ O) ≃
          LegAssign (Sum.elim (fun _ => Fin 2) (fun _ => Fin 2)) (A.biUnion (figure8Inc 3 4) \ O) :=
        { toFun := fun w l => (eDom l.val).symm (w l)
          invFun := fun w l => eDom l.val (w l)
          left_inv := fun w => by funext l; exact Equiv.apply_symm_apply _ _
          right_inv := fun w => by funext l; exact Equiv.symm_apply_apply _ _ }
      unfold evalSubTNK
      rw [← Equiv.sum_comp eW.symm]
      apply Finset.sum_congr rfl; intro w _
      apply Finset.prod_congr rfl; intro e _
      apply congrArg (TRaw e.val); funext l
      by_cases h : l.val ∈ O
      · simp only [h, ↓reduceDIte]
      · simp only [h, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply]
    have hGlue0 := scaledHubTensor_partialTrace U₀ V₀ (1 : K) one_ne_zero hU0 hV0
    have hGlue1 := scaledHubTensor_partialTrace U₁ V₁ (2 : K) h2 hU1 hV1
    refine ⟨T₀, T₁, ?_, ?_, ?_⟩
    · intro A hA
      funext x
      rw [hEvalRaw T₀Raw, hEvalRaw T₁Raw]
      simp only [fig8_34_sharpPrem, Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- `{f8x, f8y}` → arc `⟨1, 2⟩ ∈ arcs3`
        have hCond : ((none : Fig8Site 3 4) ∉ ({f8x, f8y} : Finset (Fig8Site 3 4)) ∧
            ({f8x, f8y} : Finset (Fig8Site 3 4)) ⊆ fig8Lobe1 3 4) ∨
            fig8Lobe2 3 4 ⊆ ({f8x, f8y} : Finset (Fig8Site 3 4)) := Or.inl ⟨by decide, by decide⟩
        rw [closedLobe_partialContract T₀Raw _ hCond, closedLobe_partialContract T₁Raw _ hCond,
            hGlue0.1, hGlue1.1]
        let a0 : OpenArc 3 := ⟨1, 2, by omega, by omega⟩
        have hF : fig8Pull1 ({f8x, f8y} : Finset (Fig8Site 3 4)) = a0.arcFactors := by decide
        have hB : boundaryLegs (cycleInc 3) (fig8Pull1 ({f8x, f8y} : Finset (Fig8Site 3 4))) =
            a0.arcBoundary := by decide
        exact evalSubTNK_eq_of_eq_sets (cycleInc 3) U₀ U₁ hF hB (hUarc a0 (by simp [arcs3, a0])) _
      · -- `{f8a, f8b, f8c}` → arc `⟨1, 3⟩ ∈ arcs4`
        have hCond : ((none : Fig8Site 3 4) ∉ ({f8a, f8b, f8c} : Finset (Fig8Site 3 4)) ∧
            ({f8a, f8b, f8c} : Finset (Fig8Site 3 4)) ⊆ fig8Lobe2 3 4) ∨
            fig8Lobe1 3 4 ⊆ ({f8a, f8b, f8c} : Finset (Fig8Site 3 4)) := Or.inl ⟨by decide, by decide⟩
        rw [closedLobe_partialContract_lobe1 T₀Raw _ hCond, closedLobe_partialContract_lobe1 T₁Raw _ hCond,
            hGlue0.2, hGlue1.2]
        let a0 : OpenArc 4 := ⟨1, 3, by omega, by omega⟩
        have hF : fig8Pull2 ({f8a, f8b, f8c} : Finset (Fig8Site 3 4)) = a0.arcFactors := by decide
        have hB : boundaryLegs (cycleInc 4) (fig8Pull2 ({f8a, f8b, f8c} : Finset (Fig8Site 3 4))) =
            a0.arcBoundary := by decide
        exact evalSubTNK_eq_of_eq_sets (cycleInc 4) V₀ V₁ hF hB (hVarc a0 (by simp [arcs4, a0])) _
      · -- `univ.erase f8x` → arc `⟨2, 2⟩ ∈ arcs3`
        have hCond : ((none : Fig8Site 3 4) ∉ Finset.univ.erase f8x ∧
            Finset.univ.erase f8x ⊆ fig8Lobe1 3 4) ∨
            fig8Lobe2 3 4 ⊆ Finset.univ.erase f8x := Or.inr (by decide)
        rw [closedLobe_partialContract T₀Raw _ hCond, closedLobe_partialContract T₁Raw _ hCond,
            hGlue0.1, hGlue1.1]
        let a0 : OpenArc 3 := ⟨2, 2, by omega, by omega⟩
        have hF : fig8Pull1 (Finset.univ.erase f8x) = a0.arcFactors := by decide
        have hB : boundaryLegs (cycleInc 3) (fig8Pull1 (Finset.univ.erase f8x)) =
            a0.arcBoundary := by decide
        exact evalSubTNK_eq_of_eq_sets (cycleInc 3) U₀ U₁ hF hB (hUarc a0 (by simp [arcs3, a0])) _
      · -- `univ.erase f8y` → arc `⟨0, 2⟩ ∈ arcs3`
        have hCond : ((none : Fig8Site 3 4) ∉ Finset.univ.erase f8y ∧
            Finset.univ.erase f8y ⊆ fig8Lobe1 3 4) ∨
            fig8Lobe2 3 4 ⊆ Finset.univ.erase f8y := Or.inr (by decide)
        rw [closedLobe_partialContract T₀Raw _ hCond, closedLobe_partialContract T₁Raw _ hCond,
            hGlue0.1, hGlue1.1]
        let a0 : OpenArc 3 := ⟨0, 2, by omega, by omega⟩
        have hF : fig8Pull1 (Finset.univ.erase f8y) = a0.arcFactors := by decide
        have hB : boundaryLegs (cycleInc 3) (fig8Pull1 (Finset.univ.erase f8y)) =
            a0.arcBoundary := by decide
        exact evalSubTNK_eq_of_eq_sets (cycleInc 3) U₀ U₁ hF hB (hUarc a0 (by simp [arcs3, a0])) _
      · -- `univ.erase f8a` → arc `⟨2, 3⟩ ∈ arcs4`
        have hCond : ((none : Fig8Site 3 4) ∉ Finset.univ.erase f8a ∧
            Finset.univ.erase f8a ⊆ fig8Lobe2 3 4) ∨
            fig8Lobe1 3 4 ⊆ Finset.univ.erase f8a := Or.inr (by decide)
        rw [closedLobe_partialContract_lobe1 T₀Raw _ hCond, closedLobe_partialContract_lobe1 T₁Raw _ hCond,
            hGlue0.2, hGlue1.2]
        let a0 : OpenArc 4 := ⟨2, 3, by omega, by omega⟩
        have hF : fig8Pull2 (Finset.univ.erase f8a) = a0.arcFactors := by decide
        have hB : boundaryLegs (cycleInc 4) (fig8Pull2 (Finset.univ.erase f8a)) =
            a0.arcBoundary := by decide
        exact evalSubTNK_eq_of_eq_sets (cycleInc 4) V₀ V₁ hF hB (hVarc a0 (by simp [arcs4, a0])) _
      · -- `univ.erase f8b` → arc `⟨3, 3⟩ ∈ arcs4`
        have hCond : ((none : Fig8Site 3 4) ∉ Finset.univ.erase f8b ∧
            Finset.univ.erase f8b ⊆ fig8Lobe2 3 4) ∨
            fig8Lobe1 3 4 ⊆ Finset.univ.erase f8b := Or.inr (by decide)
        rw [closedLobe_partialContract_lobe1 T₀Raw _ hCond, closedLobe_partialContract_lobe1 T₁Raw _ hCond,
            hGlue0.2, hGlue1.2]
        let a0 : OpenArc 4 := ⟨3, 3, by omega, by omega⟩
        have hF : fig8Pull2 (Finset.univ.erase f8b) = a0.arcFactors := by decide
        have hB : boundaryLegs (cycleInc 4) (fig8Pull2 (Finset.univ.erase f8b)) =
            a0.arcBoundary := by decide
        exact evalSubTNK_eq_of_eq_sets (cycleInc 4) V₀ V₁ hF hB (hVarc a0 (by simp [arcs4, a0])) _
      · -- `univ.erase f8c` → arc `⟨0, 3⟩ ∈ arcs4`
        have hCond : ((none : Fig8Site 3 4) ∉ Finset.univ.erase f8c ∧
            Finset.univ.erase f8c ⊆ fig8Lobe2 3 4) ∨
            fig8Lobe1 3 4 ⊆ Finset.univ.erase f8c := Or.inr (by decide)
        rw [closedLobe_partialContract_lobe1 T₀Raw _ hCond, closedLobe_partialContract_lobe1 T₁Raw _ hCond,
            hGlue0.2, hGlue1.2]
        let a0 : OpenArc 4 := ⟨0, 3, by omega, by omega⟩
        have hF : fig8Pull2 (Finset.univ.erase f8c) = a0.arcFactors := by decide
        have hB : boundaryLegs (cycleInc 4) (fig8Pull2 (Finset.univ.erase f8c)) =
            a0.arcBoundary := by decide
        exact evalSubTNK_eq_of_eq_sets (cycleInc 4) V₀ V₁ hF hB (hVarc a0 (by simp [arcs4, a0])) _
    · unfold evalFullTNK
      have hEmp : (fun l : ↥(∅ : Finset (Fig8Leg 3 4)) =>
          (eDom l.val).symm (emptyLegAssign (Dom := fun _ => Fin 2) l)) =
          emptyLegAssign (Dom := Sum.elim (fun _ => Fin 2) (fun _ => Fin 2)) :=
        legAssign_empty_eq _
      rw [hEvalRaw T₀Raw, hEmp]
      change evalFullTNK (figure8Inc 3 4) T₀Raw ∅ emptyLegAssign = 1
      rw [closedLobe_fullContract_lobe2 T₀Raw, hGlue0.1]
      exact hU0
    · unfold evalFullTNK
      have hEmp : (fun l : ↥(∅ : Finset (Fig8Leg 3 4)) =>
          (eDom l.val).symm (emptyLegAssign (Dom := fun _ => Fin 2) l)) =
          emptyLegAssign (Dom := Sum.elim (fun _ => Fin 2) (fun _ => Fin 2)) :=
        legAssign_empty_eq _
      rw [hEvalRaw T₁Raw, hEmp]
      change evalFullTNK (figure8Inc 3 4) T₁Raw ∅ emptyLegAssign = 2
      rw [closedLobe_fullContract_lobe2 T₁Raw, hGlue1.1]
      exact hU1
  refine ⟨hDim1, hDim2, ?_, ?_⟩
  · rcases hDim2 ℝ (by norm_num) (by norm_num) with ⟨T₁, T₂, hP, h1, h2⟩
    exact ⟨fun _ => Fin 2, inferInstance, inferInstance, fun _ => by simp, T₁, T₂, hP,
      (hnTensorK_empty_ne_iff _ _).mpr (by rw [h1, h2]; norm_num)⟩
  · rcases hDim2 ℂ (by norm_num) (by norm_num) with ⟨T₁, T₂, hP, h1, h2⟩
    exact ⟨fun _ => Fin 2, inferInstance, inferInstance, fun _ => by simp, T₁, T₂, hP,
      (hnTensorK_empty_ne_iff _ _).mpr (by rw [h1, h2]; norm_num)⟩

end Figure8ClosedLobes

/-! ==========================================================================
## Part 2 — Paired-Hub 16-State Cutoff & Midpoint-Hub Fusion on `Θ(2,2,2)`
========================================================================== -/

section ThetaPairedAndFused

/-- The `Θ(2,2,2)` hypergraph: hubs `0, 1` and three arm midpoints `2, 3, 4`, with left wires
`0, 1, 2` (from hub `0`) and right wires `3, 4, 5` (from hub `1`). -/
def theta222Inc : Fin 5 → Finset (Fin 6)
  | 0 => {0, 1, 2}
  | 1 => {3, 4, 5}
  | 2 => {0, 3}
  | 3 => {1, 4}
  | 4 => {2, 5}

/-- The `Θ(1,2,2)` hypergraph obtained by fusing hub `0` and midpoint `2` along wire `0`. -/
def theta122Inc : Fin 4 → Finset (Fin 5)
  | 0 => {0, 1, 2}
  | 1 => {0, 3, 4}
  | 2 => {1, 3}
  | 3 => {2, 4}

/-- Midpoint site of arm `i : Fin 3` in `theta222Inc`. -/
def armSite (i : Fin 3) : Fin 5 := ⟨i.val + 2, by omega⟩

/-- Left wire `(hub 0, midpoint i)` of arm `i : Fin 3` in `theta222Inc`. -/
def armLeftLeg (i : Fin 3) : Fin 6 := ⟨i.val, by omega⟩

/-- Right wire `(hub 1, midpoint i)` of arm `i : Fin 3` in `theta222Inc`. -/
def armRightLeg (i : Fin 3) : Fin 6 := ⟨i.val + 3, by omega⟩

/-- Both-hub scope with arm mask `U : Finset (Fin 3)`: `{0, 1} ∪ U.image armSite`. -/
def bothHubScope (U : Finset (Fin 3)) : Finset (Fin 5) :=
  {0, 1} ∪ U.image armSite

private lemma cast_subtype_apply_eq {α : Type} {S : Finset α} {P : α → Type}
    (f : ∀ x : ↥S, P x.val) {a b : α} (ha : a ∈ S) (hb : b ∈ S) (h : a = b) :
    cast (congrArg P h) (f ⟨a, ha⟩) = f ⟨b, hb⟩ := by
  subst h; rfl

/-- General hypergraph transport along site bijection `eE` and leg bijection `eL`. -/
lemma twinLE_of_graphIso {K : Type} [Field K] {E₁ L₁ E₂ L₂ : Type}
    [Fintype E₁] [DecidableEq E₁] [Fintype L₁] [DecidableEq L₁]
    [Fintype E₂] [DecidableEq E₂] [Fintype L₂] [DecidableEq L₂]
    {inc₁ : E₁ → Finset L₁} {inc₂ : E₂ → Finset L₂}
    (eE : E₁ ≃ E₂) (eL : L₁ ≃ L₂)
    (hInc : ∀ e : E₁, (inc₁ e).map eL.toEmbedding = inc₂ (eE e))
    {P₁ : Finset (Finset E₁)} {P₂ : Finset (Finset E₂)}
    (hP : P₂ = P₁.image (fun A => A.map eE.toEmbedding)) {d : ℕ} :
    TwinLE K inc₁ P₁ d → TwinLE K inc₂ P₂ d := by
  rintro ⟨Dom₁, _, _, hCard, T₁, T₂, hPrem, hSep⟩
  let Dom₂ : L₂ → Type := fun l₂ => Dom₁ (eL.symm l₂)
  have hDomL1 : ∀ l₁ : L₁, Dom₂ (eL l₁) = Dom₁ l₁ :=
    fun l₁ => congrArg Dom₁ (eL.symm_apply_apply l₁)
  have hIncMem : ∀ (e : E₁) (l₂ : L₂), l₂ ∈ inc₂ (eE e) ↔ eL.symm l₂ ∈ inc₁ e := by
    intro e l₂
    rw [← hInc e, Finset.mem_map]
    constructor
    · rintro ⟨l₁, hl₁, rfl⟩; simpa using hl₁
    · intro hl₁; exact ⟨eL.symm l₂, hl₁, by simp⟩
  let mapT : (∀ e : E₁, HNTensorK K Dom₁ (inc₁ e)) → (∀ e : E₂, HNTensorK K Dom₂ (inc₂ e)) :=
    fun T e₂ x =>
      T (eE.symm e₂) (fun l₁ =>
        cast (hDomL1 l₁.val) (x ⟨eL l₁.val, by
          have h := (hIncMem (eE.symm e₂) (eL l₁.val)).mpr (by simp)
          simpa using h⟩))
  have hBdryMap : ∀ A : Finset E₁,
      boundaryLegs inc₂ (A.map eE.toEmbedding) = (boundaryLegs inc₁ A).map eL.toEmbedding := by
    intro A; ext l₂
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨⟨e₂, ⟨e₁, he₁A, rfl⟩, hl₂⟩, ⟨e₂', he₂'n, hl₂'⟩⟩
      refine ⟨eL.symm l₂, ⟨⟨e₁, he₁A, (hIncMem e₁ l₂).mp hl₂⟩,
        ⟨eE.symm e₂', fun h => he₂'n ⟨eE.symm e₂', h, by simp⟩,
         (hIncMem (eE.symm e₂') l₂).mp (by simpa using hl₂')⟩⟩, by simp⟩
    · rintro ⟨l₁, ⟨⟨e₁, he₁A, hl₁⟩, ⟨e₁', he₁'n, hl₁'⟩⟩, rfl⟩
      refine ⟨⟨eE e₁, ⟨e₁, he₁A, rfl⟩, (hIncMem e₁ (eL l₁)).mpr (by simpa using hl₁)⟩,
        ⟨eE e₁', ?_, (hIncMem e₁' (eL l₁)).mpr (by simpa using hl₁')⟩⟩
      rintro ⟨e, heA, hEq⟩
      exact he₁'n ((eE.injective hEq) ▸ heA)
  have hBiMap : ∀ A : Finset E₁,
      (A.map eE.toEmbedding).biUnion inc₂ = (A.biUnion inc₁).map eL.toEmbedding := by
    intro A; ext l₂
    simp only [Finset.mem_biUnion, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨e₂, ⟨e₁, he₁A, rfl⟩, hl₂⟩
      exact ⟨eL.symm l₂, ⟨e₁, he₁A, (hIncMem e₁ l₂).mp hl₂⟩, by simp⟩
    · rintro ⟨l₁, ⟨e₁, he₁A, hl₁⟩, rfl⟩
      exact ⟨eE e₁, ⟨e₁, he₁A, rfl⟩, (hIncMem e₁ (eL l₁)).mpr (by simpa using hl₁)⟩
  have hEvalMap : ∀ (T : ∀ e : E₁, HNTensorK K Dom₁ (inc₁ e)) (A : Finset E₁) (O₁ : Finset L₁)
      (x₂ : LegAssign Dom₂ (O₁.map eL.toEmbedding)),
      evalSubTNK inc₂ (mapT T) (A.map eE.toEmbedding) (O₁.map eL.toEmbedding) x₂ =
        evalSubTNK inc₁ T A O₁ (fun l₁ =>
          cast (hDomL1 l₁.val) (x₂ ⟨eL l₁.val, Finset.mem_map.mpr ⟨l₁.val, l₁.2, rfl⟩⟩)) := by
    intro T A O₁ x₂
    have hDiff : (A.map eE.toEmbedding).biUnion inc₂ \ O₁.map eL.toEmbedding =
        (A.biUnion inc₁ \ O₁).map eL.toEmbedding := by
      rw [hBiMap A, Finset.map_sdiff]
    let eW : LegAssign Dom₁ (A.biUnion inc₁ \ O₁) ≃
        LegAssign Dom₂ ((A.map eE.toEmbedding).biUnion inc₂ \ O₁.map eL.toEmbedding) :=
      { toFun := fun w ⟨lv₂, hlv₂⟩ =>
          w ⟨eL.symm lv₂, by
            rw [hDiff] at hlv₂
            rcases Finset.mem_map.mp hlv₂ with ⟨l₁, hl₁, hEq⟩
            have h1 : eL.symm lv₂ = l₁ := by rw [← hEq]; simp
            exact h1 ▸ hl₁⟩
        invFun := fun w l₁ =>
          cast (hDomL1 l₁.val) (w ⟨eL l₁.val, by rw [hDiff]; exact Finset.mem_map.mpr ⟨l₁.val, l₁.2, rfl⟩⟩)
        left_inv := fun w => by
          funext l₁
          exact cast_subtype_apply_eq w _ l₁.2 (eL.symm_apply_apply l₁.val)
        right_inv := fun w => by
          funext ⟨l₂, hl₂⟩
          exact cast_subtype_apply_eq (P := Dom₂) w _ hl₂ (eL.apply_symm_apply l₂) }
    let eFac : ↥A ≃ ↥(A.map eE.toEmbedding) :=
      { toFun := fun e => ⟨eE e.val, Finset.mem_map.mpr ⟨e.val, e.2, rfl⟩⟩
        invFun := fun e =>
          ⟨eE.symm e.val, by
            rcases Finset.mem_map.mp e.2 with ⟨e₁, he₁, hEq⟩
            have : eE.symm e.val = e₁ := by rw [← hEq]; simp
            exact this ▸ he₁⟩
        left_inv := fun e => Subtype.ext (by simp)
        right_inv := fun e => Subtype.ext (by simp) }
    unfold evalSubTNK
    rw [← Equiv.sum_comp eW]
    apply Finset.sum_congr rfl; intro w _
    rw [← Equiv.prod_comp eFac]
    apply Finset.prod_congr rfl; intro e _
    have hT : ∀ (e₁ e₂ : E₁) (h : e₁ = e₂) (x : LegAssign Dom₁ (inc₁ e₁)) (y : LegAssign Dom₁ (inc₁ e₂)),
        (∀ l (hl₁ : l ∈ inc₁ e₁) (hl₂ : l ∈ inc₁ e₂), x ⟨l, hl₁⟩ = y ⟨l, hl₂⟩) →
        T e₁ x = T e₂ y := by
      rintro e₁ _ rfl x y h; exact congrArg (T e₁) (funext fun l => h l.val l.2 l.2)
    simp only [eFac, Equiv.coe_fn_mk, mapT]
    apply hT (eE.symm (eE e.val)) e.val (eE.symm_apply_apply e.val)
    intro l₁ hl₁ _
    by_cases hlO : l₁ ∈ O₁
    · have hlO2 : eL l₁ ∈ O₁.map eL.toEmbedding := Finset.mem_map.mpr ⟨l₁, hlO, rfl⟩
      simp only [hlO, hlO2, ↓reduceDIte]
    · have hlO2 : eL l₁ ∉ O₁.map eL.toEmbedding := by
        intro h; rcases Finset.mem_map.mp h with ⟨l₁', hl₁', hEq⟩
        exact hlO ((eL.injective hEq) ▸ hl₁')
      simp only [hlO, hlO2, ↓reduceDIte, eW, Equiv.coe_fn_mk]
      exact cast_subtype_apply_eq w _ _ (eL.symm_apply_apply l₁)
  refine ⟨Dom₂, fun l₂ => inferInstanceAs (Fintype (Dom₁ (eL.symm l₂))),
    fun l₂ => inferInstanceAs (DecidableEq (Dom₁ (eL.symm l₂))),
    fun l₂ => hCard (eL.symm l₂), mapT T₁, mapT T₂, ?_, ?_⟩
  · intro B hB
    rw [hP] at hB
    rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
    funext x₂
    rw [evalSubTNK_congr_set inc₂ (mapT T₁) rfl (hBdryMap A) x₂,
        evalSubTNK_congr_set inc₂ (mapT T₂) rfl (hBdryMap A) x₂,
        hEvalMap T₁ A (boundaryLegs inc₁ A), hEvalMap T₂ A (boundaryLegs inc₁ A),
        hPrem A hA]
  · rw [hnTensorK_empty_ne_iff] at hSep ⊢
    have hU : (Finset.univ : Finset E₂) = (Finset.univ : Finset E₁).map eE.toEmbedding := by
      ext e₂; simp only [Finset.mem_univ, Finset.mem_map, Equiv.toEmbedding_apply, true_and, true_iff]
      exact ⟨eE.symm e₂, by simp⟩
    have hE : (∅ : Finset L₂) = (∅ : Finset L₁).map eL.toEmbedding := by simp
    unfold evalFullTNK
    rw [evalSubTNK_congr_set inc₂ (mapT T₁) hU hE emptyLegAssign,
        evalSubTNK_congr_set inc₂ (mapT T₂) hU hE emptyLegAssign,
        hEvalMap T₁ Finset.univ ∅, hEvalMap T₂ Finset.univ ∅]
    have hx : (fun l₁ : ↥(∅ : Finset L₁) =>
        cast (hDomL1 l₁.val) (castLeg hE (emptyLegAssign (Dom := Dom₂))
          ⟨eL l₁.val, Finset.mem_map.mpr ⟨l₁.val, l₁.2, rfl⟩⟩)) = emptyLegAssign :=
      legAssign_empty_eq _
    rw [hx]
    exact hSep

/-- Hub-swap automorphism of `theta222Inc` (`0 ↔ 1`, midpoints fixed). -/
def thetaSwapSite : Equiv.Perm (Fin 5) where
  toFun | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 4
  invFun | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 4
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Leg bijection induced by `thetaSwapSite` (`0 ↔ 3`, `1 ↔ 4`, `2 ↔ 5`). -/
def thetaSwapLeg : Equiv.Perm (Fin 6) where
  toFun | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2
  invFun | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

lemma thetaSwap_inc (e : Fin 5) :
    (theta222Inc e).map thetaSwapLeg.toEmbedding = theta222Inc (thetaSwapSite e) := by
  fin_cases e <;> decide

/-! ### 2a. Paired-Hub 16-State Switching Test & Cutoff 2 -/

/-- Paired-hub hypothesis: the only allowed premises containing exactly one hub are the
hub singletons `{0}` and `{1}`. -/
def ExactlyOneHubInputsAreSingletons (P : Finset (Finset (Fin 5))) : Prop :=
  ∀ A ∈ P, ((0 : Fin 5) ∈ A ∧ (1 : Fin 5) ∉ A → A = {0}) ∧
           ((1 : Fin 5) ∈ A ∧ (0 : Fin 5) ∉ A → A = {1})

/-- 16-state switching graph on `Bool × Finset (Fin 3)` for paired-hub `Θ(2,2,2)` families. -/
def starSwitch (P : Finset (Finset (Fin 5))) (s₁ s₂ : Bool × Finset (Fin 3)) : Prop :=
  (∃ i : Fin 3, {armSite i} ∈ P ∧ s₁.1 = s₂.1 ∧ s₂.2 = symmDiff s₁.2 {i}) ∨
  (∃ U : Finset (Fin 3), bothHubScope U ∈ P ∧
    ((s₁.1 = false ∧ s₂.1 = true ∧ Disjoint s₁.2 U ∧ s₂.2 = s₁.2 ∪ U) ∨
     (s₁.1 = true ∧ s₂.1 = false ∧ Disjoint s₂.2 U ∧ s₁.2 = s₂.2 ∪ U))) ∨
  (({0} : Finset (Fin 5)) ∈ P ∧ ({1} : Finset (Fin 5)) ∈ P ∧ s₁.1 = !s₂.1 ∧ s₁.2 = s₂.2)

lemma starSwitch_symm {P : Finset (Finset (Fin 5))} {s₁ s₂ : Bool × Finset (Fin 3)}
    (h : starSwitch P s₁ s₂) : starSwitch P s₂ s₁ := by
  rcases h with ⟨i, hi, hb, hs⟩ | ⟨U, hU, h1 | h2⟩ | ⟨h0, h1, hb, hs⟩
  · exact Or.inl ⟨i, hi, hb.symm, by rw [hs, symmDiff_symmDiff_cancel_right]⟩
  · rcases h1 with ⟨ha, hb, hd, he⟩; exact Or.inr (Or.inl ⟨U, hU, Or.inr ⟨hb, ha, hd, he⟩⟩)
  · rcases h2 with ⟨ha, hb, hd, he⟩; exact Or.inr (Or.inl ⟨U, hU, Or.inl ⟨hb, ha, hd, he⟩⟩)
  · exact Or.inr (Or.inr ⟨h0, h1, by cases h1b : s₁.1 <;> cases h2b : s₂.1 <;> simp_all, hs.symm⟩)

lemma starSwitch_reachable_symm {P : Finset (Finset (Fin 5))} {s₁ s₂ : Bool × Finset (Fin 3)}
    (h : Relation.ReflTransGen (starSwitch P) s₁ s₂) :
    Relation.ReflTransGen (starSwitch P) s₂ s₁ := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .head (starSwitch_symm hstep) ih

private def thetaLeg0 {Dom : Fin 6 → Type} (a : ∀ i : Fin 3, Dom (armLeftLeg i)) :
    LegAssign Dom (theta222Inc 0) := fun l =>
  match l with
  | ⟨0, _⟩ => a 0
  | ⟨1, _⟩ => a 1
  | ⟨2, _⟩ => a 2
  | ⟨3, h⟩ => absurd h (by decide)
  | ⟨4, h⟩ => absurd h (by decide)
  | ⟨5, h⟩ => absurd h (by decide)

private def thetaLeg1 {Dom : Fin 6 → Type} (c : ∀ i : Fin 3, Dom (armRightLeg i)) :
    LegAssign Dom (theta222Inc 1) := fun l =>
  match l with
  | ⟨0, h⟩ => absurd h (by decide)
  | ⟨1, h⟩ => absurd h (by decide)
  | ⟨2, h⟩ => absurd h (by decide)
  | ⟨3, _⟩ => c 0
  | ⟨4, _⟩ => c 1
  | ⟨5, _⟩ => c 2

private def thetaLegArm {Dom : Fin 6 → Type} (i : Fin 3)
    (a : Dom (armLeftLeg i)) (c : Dom (armRightLeg i)) :
    LegAssign Dom (theta222Inc (armSite i)) := fun l =>
  if hL : l.val = armLeftLeg i then hL.symm ▸ a
  else
    have hR : l.val = armRightLeg i := by
      have hl := l.2
      fin_cases i <;>
        (simp only [armSite, theta222Inc, Finset.mem_insert, Finset.mem_singleton] at hl;
         simp only [armLeftLeg, armRightLeg] at hL ⊢;
         exact hl.resolve_left hL)
    hR.symm ▸ c

/-- Star evaluation of a pair `(T₀, T₁)` on `theta222Inc` at state `(b, v)`: hub `b` contracted
with arm `i` from model `1` if `i ∈ v` and model `0` otherwise. -/
noncomputable def evalThetaStar {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T₀ T₁ : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)) (b : Bool) (v : Finset (Fin 3)) : K :=
  ∑ a : (∀ i : Fin 3, Dom (armLeftLeg i)), ∑ c : (∀ i : Fin 3, Dom (armRightLeg i)),
    (if b then T₁ 0 else T₀ 0) (thetaLeg0 a) *
    (if b then T₁ 1 else T₀ 1) (thetaLeg1 c) *
    ∏ i : Fin 3, (if i ∈ v then T₁ (armSite i) else T₀ (armSite i)) (thetaLegArm i (a i) (c i))

private lemma theta222_full_eq_star {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T₀ T₁ : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)) :
    evalFullTNK theta222Inc T₀ ∅ emptyLegAssign = evalThetaStar T₀ T₁ false ∅ ∧
    evalFullTNK theta222Inc T₁ ∅ emptyLegAssign = evalThetaStar T₀ T₁ true Finset.univ := by
  have hGen : ∀ (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)),
      evalFullTNK theta222Inc T ∅ emptyLegAssign =
        ∑ a : (∀ i : Fin 3, Dom (armLeftLeg i)), ∑ c : (∀ i : Fin 3, Dom (armRightLeg i)),
          T 0 (thetaLeg0 a) * T 1 (thetaLeg1 c) *
          ∏ i : Fin 3, T (armSite i) (thetaLegArm i (a i) (c i)) := by
    intro T
    let W : Finset (Fin 6) := (Finset.univ : Finset (Fin 5)).biUnion theta222Inc \ ∅
    let eW : ((∀ i : Fin 3, Dom (armLeftLeg i)) × (∀ i : Fin 3, Dom (armRightLeg i))) ≃
        LegAssign Dom W :=
      { toFun := fun ⟨a, c⟩ l =>
          match l with
          | ⟨0, _⟩ => a 0 | ⟨1, _⟩ => a 1 | ⟨2, _⟩ => a 2
          | ⟨3, _⟩ => c 0 | ⟨4, _⟩ => c 1 | ⟨5, _⟩ => c 2
        invFun := fun w =>
          (fun i => match i with | 0 => w ⟨0, by decide⟩ | 1 => w ⟨1, by decide⟩ | 2 => w ⟨2, by decide⟩,
           fun i => match i with | 0 => w ⟨3, by decide⟩ | 1 => w ⟨4, by decide⟩ | 2 => w ⟨5, by decide⟩)
        left_inv := fun ⟨a, c⟩ => Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> rfl)
        right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> rfl }
    unfold evalFullTNK evalSubTNK
    rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro c _
    have hProd :
        (∏ e : ↥(Finset.univ : Finset (Fin 5)),
          T e.val (fun l => if h : l.val ∈ (∅ : Finset (Fin 6)) then emptyLegAssign ⟨l.val, h⟩
            else eW (a, c) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
        T 0 (thetaLeg0 a) * T 1 (thetaLeg1 c) *
          (T (armSite 0) (thetaLegArm 0 (a 0) (c 0)) *
           T (armSite 1) (thetaLegArm 1 (a 1) (c 1)) *
           T (armSite 2) (thetaLegArm 2 (a 2) (c 2))) := by
      have h5 : (∏ e : ↥(Finset.univ : Finset (Fin 5)),
          T e.val (fun l => if h : l.val ∈ (∅ : Finset (Fin 6)) then emptyLegAssign ⟨l.val, h⟩
            else eW (a, c) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
          ∏ e : Fin 5,
            T e (fun l => if h : l.val ∈ (∅ : Finset (Fin 6)) then emptyLegAssign ⟨l.val, h⟩
              else eW (a, c) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, l.2⟩, h⟩⟩) :=
        Fintype.prod_equiv (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)) _ _ (fun _ => rfl)
      rw [h5, Fin.prod_univ_five]
      have h0 : (fun l : ↥(theta222Inc 0) =>
          if h : l.val ∈ (∅ : Finset (Fin 6)) then emptyLegAssign ⟨l.val, h⟩
          else eW (a, c) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, l.2⟩, h⟩⟩) =
          thetaLeg0 a := by
        funext ⟨l, hl⟩; fin_cases l <;> first | (simp only [Finset.notMem_empty, ↓reduceDIte]; rfl) | exact absurd hl (by decide)
      have h1 : (fun l : ↥(theta222Inc 1) =>
          if h : l.val ∈ (∅ : Finset (Fin 6)) then emptyLegAssign ⟨l.val, h⟩
          else eW (a, c) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, l.2⟩, h⟩⟩) =
          thetaLeg1 c := by
        funext ⟨l, hl⟩; fin_cases l <;> first | (simp only [Finset.notMem_empty, ↓reduceDIte]; rfl) | exact absurd hl (by decide)
      have hArm : ∀ i : Fin 3, (fun l : ↥(theta222Inc (armSite i)) =>
          if h : l.val ∈ (∅ : Finset (Fin 6)) then emptyLegAssign ⟨l.val, h⟩
          else eW (a, c) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨armSite i, Finset.mem_univ _, l.2⟩, h⟩⟩) =
          thetaLegArm i (a i) (c i) := by
        intro i; funext ⟨l, hl⟩
        fin_cases i <;> fin_cases l <;>
          first | (simp only [Finset.notMem_empty, ↓reduceDIte, thetaLegArm, armLeftLeg, armRightLeg]; rfl)
                | exact absurd hl (by decide)
      rw [show (2 : Fin 5) = armSite 0 from rfl, show (3 : Fin 5) = armSite 1 from rfl,
          show (4 : Fin 5) = armSite 2 from rfl, h0, h1, hArm 0, hArm 1, hArm 2]
      ring
    rw [hProd, Fin.prod_univ_three]
  exact ⟨by simpa [evalThetaStar] using hGen T₀, by simpa [evalThetaStar] using hGen T₁⟩

private lemma theta222_armSite_mem_bothHubScope (U : Finset (Fin 3)) (i : Fin 3) :
    armSite i ∈ bothHubScope U ↔ i ∈ U := by
  simp only [bothHubScope, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image]
  have h0 : armSite i ≠ 0 := by fin_cases i <;> decide
  have h1 : armSite i ≠ 1 := by fin_cases i <;> decide
  have hInj : ∀ j : Fin 3, armSite j = armSite i ↔ j = i := fun j => by
    fin_cases i <;> fin_cases j <;> decide
  simp [h0, h1, hInj]

private lemma theta222_bothHubScope_mem_bdry (U : Finset (Fin 3)) :
    (∀ i : Fin 3, armLeftLeg i ∈ boundaryLegs theta222Inc (bothHubScope U) ↔ i ∉ U) ∧
    (∀ i : Fin 3, armRightLeg i ∈ boundaryLegs theta222Inc (bothHubScope U) ↔ i ∉ U) := by
  have hLeg : ∀ l : Fin 6, l ∈ boundaryLegs theta222Inc (bothHubScope U) ↔
      ∃ e : Fin 5, e ∉ bothHubScope U ∧ l ∈ theta222Inc e := by
    intro l
    simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    fin_cases l
    · exact ⟨0, by simp [bothHubScope], by decide⟩
    · exact ⟨0, by simp [bothHubScope], by decide⟩
    · exact ⟨0, by simp [bothHubScope], by decide⟩
    · exact ⟨1, by simp [bothHubScope], by decide⟩
    · exact ⟨1, by simp [bothHubScope], by decide⟩
    · exact ⟨1, by simp [bothHubScope], by decide⟩
  have hTouch : ∀ (a : Fin 3) (e : Fin 5),
      (armLeftLeg a ∈ theta222Inc e ↔ e = 0 ∨ e = armSite a) ∧
      (armRightLeg a ∈ theta222Inc e ↔ e = 1 ∨ e = armSite a) := by
    intro a e; fin_cases a <;> fin_cases e <;> decide
  constructor
  · intro i
    rw [hLeg, ← theta222_armSite_mem_bothHubScope U i]
    constructor
    · rintro ⟨e, heNot, hle⟩
      rcases (hTouch i e).1.mp hle with rfl | rfl
      · exact absurd (by simp [bothHubScope]) heNot
      · exact heNot
    · intro h; exact ⟨armSite i, h, (hTouch i (armSite i)).1.mpr (Or.inr rfl)⟩
  · intro i
    rw [hLeg, ← theta222_armSite_mem_bothHubScope U i]
    constructor
    · rintro ⟨e, heNot, hle⟩
      rcases (hTouch i e).2.mp hle with rfl | rfl
      · exact absurd (by simp [bothHubScope]) heNot
      · exact heNot
    · intro h; exact ⟨armSite i, h, (hTouch i (armSite i)).2.mpr (Or.inr rfl)⟩

private lemma theta222_bothHubScope_eval {K : Type} [Field K] {Dom : Fin 6 → Type}
    [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e))
    (U : Finset (Fin 3))
    (aOpen : ∀ i : ↥(Finset.univ \ U), Dom (armLeftLeg i.val))
    (cOpen : ∀ i : ↥(Finset.univ \ U), Dom (armRightLeg i.val)) :
    let xOpen : LegAssign Dom (boundaryLegs theta222Inc (bothHubScope U)) := fun l =>
      match l with
      | ⟨0, h⟩ => aOpen ⟨0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ((theta222_bothHubScope_mem_bdry U).1 0).mp h⟩⟩
      | ⟨1, h⟩ => aOpen ⟨1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ((theta222_bothHubScope_mem_bdry U).1 1).mp h⟩⟩
      | ⟨2, h⟩ => aOpen ⟨2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ((theta222_bothHubScope_mem_bdry U).1 2).mp h⟩⟩
      | ⟨3, h⟩ => cOpen ⟨0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ((theta222_bothHubScope_mem_bdry U).2 0).mp h⟩⟩
      | ⟨4, h⟩ => cOpen ⟨1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ((theta222_bothHubScope_mem_bdry U).2 1).mp h⟩⟩
      | ⟨5, h⟩ => cOpen ⟨2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ((theta222_bothHubScope_mem_bdry U).2 2).mp h⟩⟩
    evalSubTNK theta222Inc T (bothHubScope U) (boundaryLegs theta222Inc (bothHubScope U)) xOpen =
      ∑ aIn : (∀ i : ↥U, Dom (armLeftLeg i.val)), ∑ cIn : (∀ i : ↥U, Dom (armRightLeg i.val)),
        T 0 (thetaLeg0 (fun i => if h : i ∈ U then aIn ⟨i, h⟩ else aOpen ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩)) *
        T 1 (thetaLeg1 (fun i => if h : i ∈ U then cIn ⟨i, h⟩ else cOpen ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩)) *
        ∏ i : ↥U, T (armSite i.val) (thetaLegArm i.val (aIn i) (cIn i)) := by
  intro xOpen
  have hBi : (bothHubScope U).biUnion theta222Inc = Finset.univ := by
    ext l; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    fin_cases l
    · exact ⟨0, by simp [bothHubScope], by decide⟩
    · exact ⟨0, by simp [bothHubScope], by decide⟩
    · exact ⟨0, by simp [bothHubScope], by decide⟩
    · exact ⟨1, by simp [bothHubScope], by decide⟩
    · exact ⟨1, by simp [bothHubScope], by decide⟩
    · exact ⟨1, by simp [bothHubScope], by decide⟩
  have hIntMem : ∀ i : Fin 3,
      (armLeftLeg i ∈ (bothHubScope U).biUnion theta222Inc \ boundaryLegs theta222Inc (bothHubScope U) ↔ i ∈ U) ∧
      (armRightLeg i ∈ (bothHubScope U).biUnion theta222Inc \ boundaryLegs theta222Inc (bothHubScope U) ↔ i ∈ U) := by
    intro i
    simp only [hBi, Finset.mem_sdiff, Finset.mem_univ, true_and,
      (theta222_bothHubScope_mem_bdry U).1 i, (theta222_bothHubScope_mem_bdry U).2 i, not_not,
      and_self]
  let W := (bothHubScope U).biUnion theta222Inc \ boundaryLegs theta222Inc (bothHubScope U)
  let eW : ((∀ i : ↥U, Dom (armLeftLeg i.val)) × (∀ i : ↥U, Dom (armRightLeg i.val))) ≃
      LegAssign Dom W :=
    { toFun := fun ⟨aIn, cIn⟩ l =>
        match l with
        | ⟨0, h⟩ => aIn ⟨0, (hIntMem 0).1.mp h⟩
        | ⟨1, h⟩ => aIn ⟨1, (hIntMem 1).1.mp h⟩
        | ⟨2, h⟩ => aIn ⟨2, (hIntMem 2).1.mp h⟩
        | ⟨3, h⟩ => cIn ⟨0, (hIntMem 0).2.mp h⟩
        | ⟨4, h⟩ => cIn ⟨1, (hIntMem 1).2.mp h⟩
        | ⟨5, h⟩ => cIn ⟨2, (hIntMem 2).2.mp h⟩
      invFun := fun w =>
        (fun i => w ⟨armLeftLeg i.val, (hIntMem i.val).1.mpr i.2⟩,
         fun i => w ⟨armRightLeg i.val, (hIntMem i.val).2.mpr i.2⟩)
      left_inv := fun ⟨aIn, cIn⟩ =>
        Prod.ext (funext fun ⟨i, hi⟩ => by fin_cases i <;> rfl)
                 (funext fun ⟨i, hi⟩ => by fin_cases i <;> rfl)
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> rfl }
  let eFac : (Bool ⊕ ↥U) ≃ ↥(bothHubScope U) :=
    { toFun := fun s =>
        match s with
        | Sum.inl false => ⟨0, by simp [bothHubScope]⟩
        | Sum.inl true => ⟨1, by simp [bothHubScope]⟩
        | Sum.inr i => ⟨armSite i.val, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i.val, i.2, rfl⟩)⟩
      invFun := fun e =>
        match e with
        | ⟨0, _⟩ => Sum.inl false
        | ⟨1, _⟩ => Sum.inl true
        | ⟨2, h⟩ => Sum.inr ⟨0, (theta222_armSite_mem_bothHubScope U 0).mp h⟩
        | ⟨3, h⟩ => Sum.inr ⟨1, (theta222_armSite_mem_bothHubScope U 1).mp h⟩
        | ⟨4, h⟩ => Sum.inr ⟨2, (theta222_armSite_mem_bothHubScope U 2).mp h⟩
      left_inv := fun s => by
        rcases s with b | ⟨i, hi⟩
        · cases b <;> rfl
        · fin_cases i <;> rfl
      right_inv := fun ⟨e, he⟩ => by fin_cases e <;> rfl }
  unfold evalSubTNK
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro aIn _
  apply Finset.sum_congr rfl; intro cIn _
  rw [← Equiv.prod_comp eFac, Fintype.prod_sum_type, Fintype.prod_bool]
  dsimp only [eFac, Equiv.coe_fn_mk]
  rw [mul_comm (T 1 _)]
  have hBdL : ∀ i : Fin 3, armLeftLeg i ∈ boundaryLegs theta222Inc (bothHubScope U) ↔ i ∉ U :=
    (theta222_bothHubScope_mem_bdry U).1
  have hBdR : ∀ i : Fin 3, armRightLeg i ∈ boundaryLegs theta222Inc (bothHubScope U) ↔ i ∉ U :=
    (theta222_bothHubScope_mem_bdry U).2
  have h0Eq : (fun l : ↥(theta222Inc 0) =>
      if h : l.val ∈ boundaryLegs theta222Inc (bothHubScope U) then xOpen ⟨l.val, h⟩
      else eW (aIn, cIn) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨0, by simp [bothHubScope], l.2⟩, h⟩⟩) =
      thetaLeg0 (fun i => if h : i ∈ U then aIn ⟨i, h⟩ else aOpen ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) := by
    funext ⟨l, hl⟩
    match l with
    | 0 =>
      by_cases h0 : (0 : Fin 3) ∈ U
      · have hnb : (0 : Fin 6) ∉ boundaryLegs theta222Inc (bothHubScope U) := fun h => ((hBdL 0).mp h) h0
        simp only [hnb, h0, ↓reduceDIte, thetaLeg0, eW, Equiv.coe_fn_mk]; rfl
      · have hb : (0 : Fin 6) ∈ boundaryLegs theta222Inc (bothHubScope U) := (hBdL 0).mpr h0
        simp only [hb, h0, ↓reduceDIte, thetaLeg0, xOpen]; rfl
    | 1 =>
      by_cases h1 : (1 : Fin 3) ∈ U
      · have hnb : (1 : Fin 6) ∉ boundaryLegs theta222Inc (bothHubScope U) := fun h => ((hBdL 1).mp h) h1
        simp only [hnb, h1, ↓reduceDIte, thetaLeg0, eW, Equiv.coe_fn_mk]; rfl
      · have hb : (1 : Fin 6) ∈ boundaryLegs theta222Inc (bothHubScope U) := (hBdL 1).mpr h1
        simp only [hb, h1, ↓reduceDIte, thetaLeg0, xOpen]; rfl
    | 2 =>
      by_cases h2 : (2 : Fin 3) ∈ U
      · have hnb : (2 : Fin 6) ∉ boundaryLegs theta222Inc (bothHubScope U) := fun h => ((hBdL 2).mp h) h2
        simp only [hnb, h2, ↓reduceDIte, thetaLeg0, eW, Equiv.coe_fn_mk]; rfl
      · have hb : (2 : Fin 6) ∈ boundaryLegs theta222Inc (bothHubScope U) := (hBdL 2).mpr h2
        simp only [hb, h2, ↓reduceDIte, thetaLeg0, xOpen]; rfl
    | 3 | 4 | 5 => exact absurd hl (by decide)
  have h1Eq : (fun l : ↥(theta222Inc 1) =>
      if h : l.val ∈ boundaryLegs theta222Inc (bothHubScope U) then xOpen ⟨l.val, h⟩
      else eW (aIn, cIn) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨1, by simp [bothHubScope], l.2⟩, h⟩⟩) =
      thetaLeg1 (fun i => if h : i ∈ U then cIn ⟨i, h⟩ else cOpen ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) := by
    funext ⟨l, hl⟩
    match l with
    | 0 | 1 | 2 => exact absurd hl (by decide)
    | 3 =>
      by_cases h0 : (0 : Fin 3) ∈ U
      · have hnb : (3 : Fin 6) ∉ boundaryLegs theta222Inc (bothHubScope U) := fun h => ((hBdR 0).mp h) h0
        simp only [hnb, h0, ↓reduceDIte, thetaLeg1, eW, Equiv.coe_fn_mk]; rfl
      · have hb : (3 : Fin 6) ∈ boundaryLegs theta222Inc (bothHubScope U) := (hBdR 0).mpr h0
        simp only [hb, h0, ↓reduceDIte, thetaLeg1, xOpen]; rfl
    | 4 =>
      by_cases h1 : (1 : Fin 3) ∈ U
      · have hnb : (4 : Fin 6) ∉ boundaryLegs theta222Inc (bothHubScope U) := fun h => ((hBdR 1).mp h) h1
        simp only [hnb, h1, ↓reduceDIte, thetaLeg1, eW, Equiv.coe_fn_mk]; rfl
      · have hb : (4 : Fin 6) ∈ boundaryLegs theta222Inc (bothHubScope U) := (hBdR 1).mpr h1
        simp only [hb, h1, ↓reduceDIte, thetaLeg1, xOpen]; rfl
    | 5 =>
      by_cases h2 : (2 : Fin 3) ∈ U
      · have hnb : (5 : Fin 6) ∉ boundaryLegs theta222Inc (bothHubScope U) := fun h => ((hBdR 2).mp h) h2
        simp only [hnb, h2, ↓reduceDIte, thetaLeg1, eW, Equiv.coe_fn_mk]; rfl
      · have hb : (5 : Fin 6) ∈ boundaryLegs theta222Inc (bothHubScope U) := (hBdR 2).mpr h2
        simp only [hb, h2, ↓reduceDIte, thetaLeg1, xOpen]; rfl
  have hArmEq : ∀ i : ↥U,
      (fun l : ↥(theta222Inc (armSite i.val)) =>
        if h : l.val ∈ boundaryLegs theta222Inc (bothHubScope U) then xOpen ⟨l.val, h⟩
        else eW (aIn, cIn) ⟨l.val, Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨armSite i.val, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i.val, i.2, rfl⟩), l.2⟩, h⟩⟩) =
      thetaLegArm i.val (aIn i) (cIn i) := by
    intro ⟨i, hi⟩
    funext ⟨l, hl⟩
    dsimp only at hl
    match i with
    | 0 =>
      have h0 : (0 : Fin 6) ∉ boundaryLegs theta222Inc (bothHubScope U) := fun h => ((hBdL 0).mp h) hi
      have h3 : (3 : Fin 6) ∉ boundaryLegs theta222Inc (bothHubScope U) := fun h => ((hBdR 0).mp h) hi
      match l with
      | 0 => simp only [h0, ↓reduceDIte, thetaLegArm, armLeftLeg, eW]; rfl
      | 3 =>
        have hne : (3 : Fin 6) ≠ armLeftLeg 0 := by decide
        simp only [h3, hne, ↓reduceDIte, thetaLegArm, eW, Equiv.coe_fn_mk]; rfl
      | 1 | 2 | 4 | 5 => exact absurd hl (by decide)
    | 1 =>
      have h1 : (1 : Fin 6) ∉ boundaryLegs theta222Inc (bothHubScope U) := fun h => ((hBdL 1).mp h) hi
      have h4 : (4 : Fin 6) ∉ boundaryLegs theta222Inc (bothHubScope U) := fun h => ((hBdR 1).mp h) hi
      match l with
      | 1 => simp only [h1, ↓reduceDIte, thetaLegArm, armLeftLeg, eW]; rfl
      | 4 =>
        have hne : (4 : Fin 6) ≠ armLeftLeg 1 := by decide
        simp only [h4, hne, ↓reduceDIte, thetaLegArm, eW, Equiv.coe_fn_mk]; rfl
      | 0 | 2 | 3 | 5 => exact absurd hl (by decide)
    | 2 =>
      have h2 : (2 : Fin 6) ∉ boundaryLegs theta222Inc (bothHubScope U) := fun h => ((hBdL 2).mp h) hi
      have h5 : (5 : Fin 6) ∉ boundaryLegs theta222Inc (bothHubScope U) := fun h => ((hBdR 2).mp h) hi
      match l with
      | 2 => simp only [h2, ↓reduceDIte, thetaLegArm, armLeftLeg, eW]; rfl
      | 5 =>
        have hne : (5 : Fin 6) ≠ armLeftLeg 2 := by decide
        simp only [h5, hne, ↓reduceDIte, thetaLegArm, eW, Equiv.coe_fn_mk]; rfl
      | 0 | 1 | 3 | 4 => exact absurd hl (by decide)
  rw [h0Eq, h1Eq]
  congr 1
  apply Finset.prod_congr rfl; intro i _
  rw [hArmEq i]

/-- Soundness of a single `starSwitch` step for any premise-satisfying `(T₀, T₁)` over any field `K`. -/
private lemma evalThetaStar_eq_of_starSwitch {K : Type} [Field K] {Dom : Fin 6 → Type}
    [∀ l, Fintype (Dom l)]
    {P : Finset (Finset (Fin 5))}
    {T₀ T₁ : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)}
    (hPrem : ∀ A ∈ P, evalSubTNK theta222Inc T₀ A (boundaryLegs theta222Inc A) =
      evalSubTNK theta222Inc T₁ A (boundaryLegs theta222Inc A))
    {s₁ s₂ : Bool × Finset (Fin 3)} (hStep : starSwitch P s₁ s₂) :
    evalThetaStar T₀ T₁ s₁.1 s₁.2 = evalThetaStar T₀ T₁ s₂.1 s₂.2 := by
  have hSingleEq : ∀ e₀ : Fin 5, ({e₀} : Finset (Fin 5)) ∈ P → T₀ e₀ = T₁ e₀ := by
    intro e₀ he₀
    have hB : boundaryLegs theta222Inc {e₀} = theta222Inc e₀ := by fin_cases e₀ <;> decide
    have hSub := hPrem {e₀} he₀
    funext x
    have hx := congrFun hSub (castLeg hB.symm x)
    have hEval : ∀ (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)),
        evalSubTNK theta222Inc T {e₀} (boundaryLegs theta222Inc {e₀}) (castLeg hB.symm x) = T e₀ x := by
      intro T
      rw [evalSubTNK_congr_set theta222Inc T rfl hB (castLeg hB.symm x), castLeg_castLeg, castLeg_rfl]
      unfold evalSubTNK
      have hEmpty : ({e₀} : Finset (Fin 5)).biUnion theta222Inc \ theta222Inc e₀ = ∅ := by simp
      let w₀ : LegAssign Dom (({e₀} : Finset (Fin 5)).biUnion theta222Inc \ theta222Inc e₀) :=
        fun ⟨lv, hlv⟩ => absurd (by rw [← hEmpty]; exact hlv) (Finset.notMem_empty lv)
      rw [Finset.sum_eq_single w₀]
      · rw [Finset.prod_eq_single (⟨e₀, Finset.mem_singleton_self e₀⟩ : ↥({e₀} : Finset (Fin 5)))]
        · apply congrArg (T e₀); funext l; simp only [l.2, ↓reduceDIte]
        · intro e _ hne; exact absurd (Subtype.ext (Finset.mem_singleton.mp e.2)) hne
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro w _ hne; exfalso; apply hne; funext ⟨lv, hlv⟩
        exact absurd (by rw [← hEmpty]; exact hlv) (Finset.notMem_empty lv)
      · intro h; exact absurd (Finset.mem_univ w₀) h
    rw [hEval T₀, hEval T₁] at hx
    exact hx
  have hMaskStep : ∀ (U v : Finset (Fin 3)), bothHubScope U ∈ P → Disjoint v U →
      evalThetaStar T₀ T₁ false v = evalThetaStar T₀ T₁ true (v ∪ U) := by
    intro U v hU hDisj
    let eA : (∀ i : Fin 3, Dom (armLeftLeg i)) ≃
        (∀ i : ↥(Finset.univ \ U), Dom (armLeftLeg i.val)) × (∀ i : ↥U, Dom (armLeftLeg i.val)) :=
      { toFun := fun a => (fun i => a i.val, fun i => a i.val)
        invFun := fun ⟨aO, aI⟩ i =>
          if h : i ∈ U then aI ⟨i, h⟩ else aO ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩
        left_inv := fun a => by funext i; by_cases h : i ∈ U <;> simp only [h, ↓reduceDIte]
        right_inv := fun ⟨aO, aI⟩ => Prod.ext
          (funext fun i => by have h : i.val ∉ U := (Finset.mem_sdiff.mp i.2).2; simp only [h, ↓reduceDIte])
          (funext fun i => by simp only [i.2, ↓reduceDIte]) }
    let eC : (∀ i : Fin 3, Dom (armRightLeg i)) ≃
        (∀ i : ↥(Finset.univ \ U), Dom (armRightLeg i.val)) × (∀ i : ↥U, Dom (armRightLeg i.val)) :=
      { toFun := fun c => (fun i => c i.val, fun i => c i.val)
        invFun := fun ⟨cO, cI⟩ i =>
          if h : i ∈ U then cI ⟨i, h⟩ else cO ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩
        left_inv := fun c => by funext i; by_cases h : i ∈ U <;> simp only [h, ↓reduceDIte]
        right_inv := fun ⟨cO, cI⟩ => Prod.ext
          (funext fun i => by have h : i.val ∉ U := (Finset.mem_sdiff.mp i.2).2; simp only [h, ↓reduceDIte])
          (funext fun i => by simp only [i.2, ↓reduceDIte]) }
    have hFactor : ∀ (b : Bool) (w : Finset (Fin 3)),
        (∀ i ∈ U, (i ∈ w) = b) →
        evalThetaStar T₀ T₁ b w =
          ∑ aO : (∀ i : ↥(Finset.univ \ U), Dom (armLeftLeg i.val)),
          ∑ cO : (∀ i : ↥(Finset.univ \ U), Dom (armRightLeg i.val)),
            (∏ i : ↥(Finset.univ \ U),
              (if i.val ∈ w then T₁ (armSite i.val) else T₀ (armSite i.val))
                (thetaLegArm i.val (aO i) (cO i))) *
            (∑ aI : (∀ i : ↥U, Dom (armLeftLeg i.val)), ∑ cI : (∀ i : ↥U, Dom (armRightLeg i.val)),
              (if b then T₁ 0 else T₀ 0) (thetaLeg0 (eA.symm (aO, aI))) *
              (if b then T₁ 1 else T₀ 1) (thetaLeg1 (eC.symm (cO, cI))) *
              ∏ i : ↥U, (if b then T₁ (armSite i.val) else T₀ (armSite i.val))
                (thetaLegArm i.val (aI i) (cI i))) := by
      intro b w hwU
      unfold evalThetaStar
      rw [← Equiv.sum_comp eA.symm, Fintype.sum_prod_type]
      simp_rw [← Equiv.sum_comp eC.symm, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro aO _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro cO _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro aI _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro cI _
      have hSplit : ∀ (f : Fin 3 → K),
          (∏ i : Fin 3, f i) = (∏ i : ↥(Finset.univ \ U), f i.val) * (∏ i : ↥U, f i.val) := by
        intro f
        rw [Finset.prod_coe_sort, Finset.prod_coe_sort, Finset.prod_sdiff (Finset.subset_univ U)]
      rw [hSplit]
      have hIn : (∏ i : ↥U,
          (if i.val ∈ w then T₁ (armSite i.val) else T₀ (armSite i.val))
            (thetaLegArm i.val (eA.symm (aO, aI) i.val) (eC.symm (cO, cI) i.val))) =
          ∏ i : ↥U, (if b then T₁ (armSite i.val) else T₀ (armSite i.val))
            (thetaLegArm i.val (aI i) (cI i)) := by
        apply Finset.prod_congr rfl; intro i _
        have hbi := hwU i.val i.2
        simp only [eA, eC, Equiv.coe_fn_symm_mk, i.2, ↓reduceDIte]
        cases b
        · have hn : i.val ∉ w := by simpa using hbi
          simp only [hn, Bool.false_eq_true, ↓reduceIte]
        · have hm : i.val ∈ w := by simpa using hbi
          simp only [hm, ↓reduceIte]
      have hOut : (∏ i : ↥(Finset.univ \ U),
          (if i.val ∈ w then T₁ (armSite i.val) else T₀ (armSite i.val))
            (thetaLegArm i.val (eA.symm (aO, aI) i.val) (eC.symm (cO, cI) i.val))) =
          ∏ i : ↥(Finset.univ \ U),
            (if i.val ∈ w then T₁ (armSite i.val) else T₀ (armSite i.val))
              (thetaLegArm i.val (aO i) (cO i)) := by
        apply Finset.prod_congr rfl; intro i _
        have hni : i.val ∉ U := (Finset.mem_sdiff.mp i.2).2
        simp only [eA, eC, Equiv.coe_fn_symm_mk, hni, ↓reduceDIte]
      rw [hIn, hOut]; ring
    rw [hFactor false v (fun i hi => by
          have hni : i ∉ v := Finset.disjoint_right.mp hDisj hi
          simp [hni]),
        hFactor true (v ∪ U) (fun i hi => by simp [Finset.mem_union_right v hi])]
    apply Finset.sum_congr rfl; intro aO _
    apply Finset.sum_congr rfl; intro cO _
    congr 1
    · apply Finset.prod_congr rfl; intro i _
      have hni : i.val ∉ U := (Finset.mem_sdiff.mp i.2).2
      have hiff : i.val ∈ v ↔ i.val ∈ v ∪ U := by simp [hni]
      simp only [hiff]
    · have h0 := theta222_bothHubScope_eval T₀ U aO cO
      have h1 := theta222_bothHubScope_eval T₁ U aO cO
      dsimp only at h0 h1
      let xOpen : LegAssign Dom (boundaryLegs theta222Inc (bothHubScope U)) := fun l =>
        match l with
        | ⟨0, h⟩ => aO ⟨0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ((theta222_bothHubScope_mem_bdry U).1 0).mp h⟩⟩
        | ⟨1, h⟩ => aO ⟨1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ((theta222_bothHubScope_mem_bdry U).1 1).mp h⟩⟩
        | ⟨2, h⟩ => aO ⟨2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ((theta222_bothHubScope_mem_bdry U).1 2).mp h⟩⟩
        | ⟨3, h⟩ => cO ⟨0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ((theta222_bothHubScope_mem_bdry U).2 0).mp h⟩⟩
        | ⟨4, h⟩ => cO ⟨1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ((theta222_bothHubScope_mem_bdry U).2 1).mp h⟩⟩
        | ⟨5, h⟩ => cO ⟨2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ((theta222_bothHubScope_mem_bdry U).2 2).mp h⟩⟩
      have hEqP := congrFun (hPrem (bothHubScope U) hU) xOpen
      rw [h0, h1] at hEqP
      simpa only [Bool.false_eq_true, ↓reduceIte, eA, eC, Equiv.coe_fn_symm_mk] using hEqP
  rcases hStep with ⟨i, hi, hb, hs⟩ | ⟨U, hU, h1 | h2⟩ | ⟨h0, h1, hb, hs⟩
  · -- Arm toggle `{armSite i} ∈ P`
    have hArm := hSingleEq (armSite i) hi
    unfold evalThetaStar
    rw [hb, hs]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro c _
    congr 1
    apply Finset.prod_congr rfl; intro j _
    by_cases hji : j = i
    · subst hji; rw [hArm]; split_ifs <;> rfl
    · have hiff : j ∈ s₁.2 ↔ j ∈ symmDiff s₁.2 {i} := by
        simp [Finset.mem_symmDiff, hji]
      simp only [hiff]
  · -- Both-hub forward step
    rcases h1 with ⟨hb1, hb2, hDisj, hEq⟩
    rw [hb1, hb2, hEq]
    exact hMaskStep U s₁.2 hU hDisj
  · -- Both-hub backward step
    rcases h2 with ⟨hb1, hb2, hDisj, hEq⟩
    rw [hb1, hb2, hEq]
    exact (hMaskStep U s₂.2 hU hDisj).symm
  · -- Both hub singletons observed
    have hH0 := hSingleEq 0 h0
    have hH1 := hSingleEq 1 h1
    unfold evalThetaStar
    rw [hs, hH0, hH1]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro c _
    simp only [ite_self]

private def pairedHubDom : Fin 6 → Type
  | 0 => Fin 2 | 1 => Fin 2 | 2 => Fin 2
  | 3 => PUnit | 4 => PUnit | 5 => PUnit

private instance instFintypePairedHubDom : ∀ l : Fin 6, Fintype (pairedHubDom l)
  | 0 => inferInstanceAs (Fintype (Fin 2))
  | 1 => inferInstanceAs (Fintype (Fin 2))
  | 2 => inferInstanceAs (Fintype (Fin 2))
  | 3 => inferInstanceAs (Fintype PUnit)
  | 4 => inferInstanceAs (Fintype PUnit)
  | 5 => inferInstanceAs (Fintype PUnit)

private instance instDecEqPairedHubDom : ∀ l : Fin 6, DecidableEq (pairedHubDom l)
  | 0 => inferInstanceAs (DecidableEq (Fin 2))
  | 1 => inferInstanceAs (DecidableEq (Fin 2))
  | 2 => inferInstanceAs (DecidableEq (Fin 2))
  | 3 => inferInstanceAs (DecidableEq PUnit)
  | 4 => inferInstanceAs (DecidableEq PUnit)
  | 5 => inferInstanceAs (DecidableEq PUnit)

/-- Core dimension-2 separator construction for paired-hub `Θ(2,2,2)` when hub `1` is the
scalar hub (`¬ ({0} ∈ P ∧ {1} ∉ P)`). -/
private lemma theta_pairedHub_twin_of_not_reach_hub1Scalar {K : Type} [Field K]
    {P : Finset (Finset (Fin 5))}
    (hConn : ∀ A ∈ P, IsFactorConn theta222Inc A)
    (hOneHub : ExactlyOneHubInputsAreSingletons P)
    (hNotHub0Only : ¬ (({0} : Finset (Fin 5)) ∈ P ∧ ({1} : Finset (Fin 5)) ∉ P))
    (hUnreach : ¬ Relation.ReflTransGen (starSwitch P) (false, ∅) (true, Finset.univ)) :
    TwinLE K theta222Inc P 2 := by
  classical
  let live (s : Bool × Finset (Fin 3)) : Prop := Relation.ReflTransGen (starSwitch P) (false, ∅) s
  let Obs : Finset (Fin 3) := Finset.univ.filter (fun i => {armSite i} ∈ P)
  have hToggleObs : ∀ (b : Bool) (v w : Finset (Fin 3)),
      (∀ i : Fin 3, i ∉ Obs → (i ∈ v ↔ i ∈ w)) → (live (b, v) ↔ live (b, w)) := by
    intro b v w hSame
    have hDiff : symmDiff v w ⊆ Obs := by
      intro i hi
      by_contra hni
      have h1 := hSame i hni
      rw [Finset.mem_symmDiff] at hi
      tauto
    have hGen : ∀ (S : Finset (Fin 3)), S ⊆ Obs →
        ∀ u : Finset (Fin 3), Relation.ReflTransGen (starSwitch P) (b, u) (b, symmDiff u S) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _ u
        have hEmp : symmDiff u ∅ = u := by ext j; simp [Finset.mem_symmDiff]
        rw [hEmp]
      | @insert i S' hi ih =>
        intro hSub u
        have hiObs : i ∈ Obs := hSub (Finset.mem_insert_self i S')
        have hS'Sub : S' ⊆ Obs := fun j hj => hSub (Finset.mem_insert_of_mem hj)
        have hStep : starSwitch P (b, symmDiff u S') (b, symmDiff (symmDiff u S') {i}) :=
          Or.inl ⟨i, (Finset.mem_filter.mp hiObs).2, rfl, rfl⟩
        have hEq : symmDiff (symmDiff u S') {i} = symmDiff u (insert i S') := by
          ext j; by_cases hji : j = i
          · subst hji; by_cases hu : j ∈ u <;> simp [Finset.mem_symmDiff, hi, hu]
          · simp [Finset.mem_symmDiff, hji]
        exact hEq ▸ Relation.ReflTransGen.tail (ih hS'Sub u) hStep
    have hPath : Relation.ReflTransGen (starSwitch P) (b, v) (b, w) := by
      have h1 := hGen (symmDiff v w) hDiff v
      have hEq : symmDiff v (symmDiff v w) = w := by simp
      rwa [hEq] at h1
    exact ⟨fun h => h.trans hPath, fun h => h.trans (starSwitch_reachable_symm hPath)⟩
  let Dom : Fin 6 → Type := pairedHubDom
  have hDomL : ∀ i : Fin 3, Dom (armLeftLeg i) = Fin 2 := fun i => by fin_cases i <;> rfl
  have hDomR : ∀ i : Fin 3, Dom (armRightLeg i) = PUnit := fun i => by fin_cases i <;> rfl
  let toFin2 (i : Fin 3) (v : Dom (armLeftLeg i)) : Fin 2 := cast (hDomL i) v
  let ofFin2 (i : Fin 3) (v : Fin 2) : Dom (armLeftLeg i) := cast (hDomL i).symm v
  have hToOf : ∀ (i : Fin 3) (v : Fin 2), toFin2 i (ofFin2 i v) = v := fun i v => by
    simp only [toFin2, ofFin2, cast_cast, cast_eq]
  have hOfTo : ∀ (i : Fin 3) (v : Dom (armLeftLeg i)), ofFin2 i (toFin2 i v) = v := fun i v => by
    simp only [toFin2, ofFin2, cast_cast, cast_eq]
  let ofUnit (i : Fin 3) : Dom (armRightLeg i) := cast (hDomR i).symm PUnit.unit
  have hUnitEq : ∀ (i : Fin 3) (v : Dom (armRightLeg i)), v = ofUnit i := fun i v => by
    have hSub : Subsingleton (Dom (armRightLeg i)) := by
      fin_cases i <;> dsimp only [Dom, pairedHubDom, armRightLeg] <;> infer_instance
    exact Subsingleton.elim v (ofUnit i)
  let maskOf (a : ∀ i : Fin 3, Dom (armLeftLeg i)) : Finset (Fin 3) :=
    Finset.univ.filter (fun i => toFin2 i (a i) = 1)
  let mkT (b : Bool) : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)
    | 0 => fun x =>
        let v : Finset (Fin 3) := Finset.univ.filter (fun i =>
          toFin2 i (x ⟨armLeftLeg i, by fin_cases i <;> decide⟩) = 1)
        if live (b, v) then 1 else 0
    | 1 => fun _ => 1
    | 2 => fun x =>
        let target : Fin 2 := if b && !decide ((0 : Fin 3) ∈ Obs) then 1 else 0
        if toFin2 0 (x ⟨0, by decide⟩) = target then 1 else 0
    | 3 => fun x =>
        let target : Fin 2 := if b && !decide ((1 : Fin 3) ∈ Obs) then 1 else 0
        if toFin2 1 (x ⟨1, by decide⟩) = target then 1 else 0
    | 4 => fun x =>
        let target : Fin 2 := if b && !decide ((2 : Fin 3) ∈ Obs) then 1 else 0
        if toFin2 2 (x ⟨2, by decide⟩) = target then 1 else 0
  have hCard : ∀ l : Fin 6, Fintype.card (Dom l) ≤ 2 := by
    intro l; match l with
    | 0 => simp [Dom, pairedHubDom]
    | 1 => simp [Dom, pairedHubDom]
    | 2 => simp [Dom, pairedHubDom]
    | 3 => simp [Dom, pairedHubDom]
    | 4 => simp [Dom, pairedHubDom]
    | 5 => simp [Dom, pairedHubDom]
  have hArmEval : ∀ (b : Bool) (i : Fin 3) (a : Dom (armLeftLeg i)) (c : Dom (armRightLeg i)),
      mkT b (armSite i) (thetaLegArm i a c) =
        if toFin2 i a = (if b && !decide (i ∈ Obs) then 1 else 0) then 1 else 0 := by
    intro b i a c
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  have hHub0Eval : ∀ (b : Bool) (a : ∀ i : Fin 3, Dom (armLeftLeg i)),
      mkT b 0 (thetaLeg0 a) = if live (b, maskOf a) then 1 else 0 := by
    intro b a
    have hMaskEq : (Finset.univ.filter (fun i : Fin 3 =>
        toFin2 i (thetaLeg0 a ⟨armLeftLeg i, by fin_cases i <;> decide⟩) = 1)) = maskOf a := by
      ext i; fin_cases i <;> rfl
    simp only [mkT, hMaskEq]
  refine ⟨Dom, fun _ => inferInstance, fun _ => inferInstance,
    hCard, mkT false, mkT true, ?_, ?_⟩
  · -- Check every premise `A ∈ P`.
    intro A hAP
    by_cases h0 : (0 : Fin 5) ∈ A
    · by_cases h1 : (1 : Fin 5) ∈ A
      · -- Both hubs in `A`: `A = bothHubScope U` for `U := filter (armSite i ∈ A)`!
        let U : Finset (Fin 3) := Finset.univ.filter (fun i => armSite i ∈ A)
        have hAeq : A = bothHubScope U := by
          ext e; match e with
          | 0 => simp [bothHubScope, h0]
          | 1 => simp [bothHubScope, h1]
          | 2 => exact ((theta222_armSite_mem_bothHubScope U 0).trans
              (by simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]; rfl)).symm
          | 3 => exact ((theta222_armSite_mem_bothHubScope U 1).trans
              (by simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]; rfl)).symm
          | 4 => exact ((theta222_armSite_mem_bothHubScope U 2).trans
              (by simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]; rfl)).symm
        have hUmem : bothHubScope U ∈ P := hAeq ▸ hAP
        funext x
        apply evalSubTNK_eq_of_eq_sets theta222Inc (mkT false) (mkT true) hAeq (by rw [hAeq]) _ x
        funext xOpen
        let aOpen : ∀ i : ↥(Finset.univ \ U), Dom (armLeftLeg i.val) := fun i =>
          xOpen ⟨armLeftLeg i.val, ((theta222_bothHubScope_mem_bdry U).1 i.val).mpr (Finset.mem_sdiff.mp i.2).2⟩
        let cOpen : ∀ i : ↥(Finset.univ \ U), Dom (armRightLeg i.val) := fun i =>
          xOpen ⟨armRightLeg i.val, ((theta222_bothHubScope_mem_bdry U).2 i.val).mpr (Finset.mem_sdiff.mp i.2).2⟩
        have hxEta : xOpen = (fun l =>
            match l with
            | ⟨0, h⟩ => aOpen ⟨0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ((theta222_bothHubScope_mem_bdry U).1 0).mp h⟩⟩
            | ⟨1, h⟩ => aOpen ⟨1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ((theta222_bothHubScope_mem_bdry U).1 1).mp h⟩⟩
            | ⟨2, h⟩ => aOpen ⟨2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ((theta222_bothHubScope_mem_bdry U).1 2).mp h⟩⟩
            | ⟨3, h⟩ => cOpen ⟨0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ((theta222_bothHubScope_mem_bdry U).2 0).mp h⟩⟩
            | ⟨4, h⟩ => cOpen ⟨1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ((theta222_bothHubScope_mem_bdry U).2 1).mp h⟩⟩
            | ⟨5, h⟩ => cOpen ⟨2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ((theta222_bothHubScope_mem_bdry U).2 2).mp h⟩⟩) := by
          funext ⟨l, hl⟩; fin_cases l <;> rfl
        rw [hxEta, theta222_bothHubScope_eval (mkT false) U aOpen cOpen,
            theta222_bothHubScope_eval (mkT true) U aOpen cOpen]
        -- Collapse the sum over `aIn, cIn` in each world `b` to its unique contributing tuple!
        have hCollapse : ∀ b : Bool,
            (∑ aIn : (∀ i : ↥U, Dom (armLeftLeg i.val)), ∑ cIn : (∀ i : ↥U, Dom (armRightLeg i.val)),
              mkT b 0 (thetaLeg0 (fun i => if h : i ∈ U then aIn ⟨i, h⟩ else aOpen ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩)) *
              mkT b 1 (thetaLeg1 (fun i => if h : i ∈ U then cIn ⟨i, h⟩ else cOpen ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩)) *
              ∏ i : ↥U, mkT b (armSite i.val) (thetaLegArm i.val (aIn i) (cIn i))) =
            if live (b,
              (Finset.univ.filter (fun i : Fin 3 =>
                if h : i ∈ U then (b && !decide (i ∈ Obs)) = true
                else toFin2 i (aOpen ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) = 1)))
            then 1 else 0 := by
          intro b
          let aStar : ∀ i : ↥U, Dom (armLeftLeg i.val) := fun i =>
            ofFin2 i.val (if b && !decide (i.val ∈ Obs) then 1 else 0)
          let cStar : ∀ i : ↥U, Dom (armRightLeg i.val) := fun i => ofUnit i.val
          rw [Finset.sum_eq_single aStar]
          · rw [Finset.sum_eq_single cStar]
            · have hProd1 : (∏ i : ↥U, mkT b (armSite i.val) (thetaLegArm i.val (aStar i) (cStar i))) = 1 := by
                apply Finset.prod_eq_one; intro i _
                rw [hArmEval, hToOf]
                simp only [↓reduceIte]
              have h1Eq : mkT b 1 = fun _ => 1 := rfl
              rw [hProd1, mul_one, h1Eq, mul_one, hHub0Eval]
              congr 1; congr 1; congr 1
              ext i
              simp only [maskOf, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hi : i ∈ U
              · simp only [hi, ↓reduceDIte, aStar, hToOf]
                cases (b && !decide (i ∈ Obs)) <;> simp
              · simp only [hi, ↓reduceDIte]
            · intro c _ hne; exfalso; apply hne
              funext i; exact hUnitEq i.val (c i)
            · intro h; exact absurd (Finset.mem_univ cStar) h
          · intro aIn _ hne
            apply Finset.sum_eq_zero; intro cIn _
            have hEx : ∃ i : ↥U, aIn i ≠ aStar i := by
              by_contra hall; push Not at hall
              exact hne (funext hall)
            rcases hEx with ⟨i₀, hi₀⟩
            have hProd0 : (∏ i : ↥U, mkT b (armSite i.val) (thetaLegArm i.val (aIn i) (cIn i))) = 0 := by
              apply Finset.prod_eq_zero (Finset.mem_univ i₀)
              rw [hArmEval]
              have hne2 : toFin2 i₀.val (aIn i₀) ≠ if b && !decide (i₀.val ∈ Obs) then 1 else 0 := by
                intro hEq
                apply hi₀
                rw [← hOfTo i₀.val (aIn i₀), hEq]
              simp only [hne2, ↓reduceIte]
            rw [hProd0, mul_zero]
          · intro h; exact absurd (Finset.mem_univ aStar) h
        rw [hCollapse false, hCollapse true]
        -- Compare the two `live` states!
        let vOpen : Finset (Fin 3) := Finset.univ.filter (fun i : Fin 3 =>
          if h : i ∈ U then False else toFin2 i (aOpen ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) = 1)
        have hDisj : Disjoint vOpen U := by
          rw [Finset.disjoint_left]; intro i hi hiU
          have h := (Finset.mem_filter.mp hi).2
          simp only [hiU, ↓reduceDIte] at h
        have hMask0 :
            Finset.univ.filter (fun i : Fin 3 =>
              if h : i ∈ U then (false && !decide (i ∈ Obs)) = true
              else toFin2 i (aOpen ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) = 1) = vOpen := by
          ext i; simp only [vOpen, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i ∈ U <;> simp [hi]
        have hLiveStep : live (false, vOpen) ↔ live (true, vOpen ∪ U) := by
          have hEdge : starSwitch P (false, vOpen) (true, vOpen ∪ U) :=
            Or.inr (Or.inl ⟨U, hUmem, Or.inl ⟨rfl, rfl, hDisj, rfl⟩⟩)
          exact ⟨fun h => h.tail hEdge, fun h => h.tail (starSwitch_symm hEdge)⟩
        have hLiveObs : live (true, vOpen ∪ U) ↔
            live (true, Finset.univ.filter (fun i : Fin 3 =>
              if h : i ∈ U then (true && !decide (i ∈ Obs)) = true
              else toFin2 i (aOpen ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) = 1)) := by
          apply hToggleObs
          intro i hiNotObs
          simp only [Finset.mem_union, vOpen, Finset.mem_filter, Finset.mem_univ, true_and,
            Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not]
          by_cases hiU : i ∈ U
          · simp [hiU, hiNotObs]
          · simp [hiU]
        rw [hMask0]
        have hIff : live (false, vOpen) ↔
            live (true, Finset.univ.filter (fun i : Fin 3 =>
              if h : i ∈ U then (true && !decide (i ∈ Obs)) = true
              else toFin2 i (aOpen ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) = 1)) :=
          hLiveStep.trans hLiveObs
        simp only [hIff]
      · -- `0 ∈ A`, `1 ∉ A`: by `hOneHub`, `A = {0}`, so `{0} ∈ P`, hence `{1} ∈ P` by `hNotHub0Only`!
        have hA0 : A = {0} := (hOneHub A hAP).1 ⟨h0, h1⟩
        subst hA0
        have h1P : ({1} : Finset (Fin 5)) ∈ P := by
          by_contra h1Not
          exact hNotHub0Only ⟨hAP, h1Not⟩
        have hT0Eq : mkT false 0 = mkT true 0 := by
          funext x
          simp only [mkT]
          have hEdge : ∀ v : Finset (Fin 3), live (false, v) ↔ live (true, v) := fun v =>
            let hs : starSwitch P (false, v) (true, v) := Or.inr (Or.inr ⟨hAP, h1P, rfl, rfl⟩)
            ⟨fun h => h.tail hs, fun h => h.tail (starSwitch_symm hs)⟩
          simp only [hEdge]
        funext x; unfold evalSubTNK
        apply Finset.sum_congr rfl; intro w _
        apply Finset.prod_congr rfl; intro e _
        have heSub : e = ⟨0, Finset.mem_singleton_self 0⟩ := Subtype.ext (Finset.mem_singleton.mp e.2)
        rw [heSub, hT0Eq]
    · by_cases h1 : (1 : Fin 5) ∈ A
      · -- `0 ∉ A`, `1 ∈ A`: by `hOneHub`, `A = {1}`, where `mkT false 1 = mkT true 1 = 1`!
        have hA1 : A = {1} := (hOneHub A hAP).2 ⟨h1, h0⟩
        subst hA1
        funext x; unfold evalSubTNK
        apply Finset.sum_congr rfl; intro w _
        apply Finset.prod_congr rfl; intro e _
        have heSub : e = ⟨1, Finset.mem_singleton_self 1⟩ := Subtype.ext (Finset.mem_singleton.mp e.2)
        rw [heSub]
      · -- Neither hub in `A`: since `A` is connected, `A` must be a midpoint singleton `{armSite i}`!
        rcases (hConn A hAP).1 with ⟨e₀, he₀A⟩
        have hSingClean : A = {e₀} := by
          ext e; simp only [Finset.mem_singleton]
          constructor
          · intro he
            have hp := (hConn A hAP).2 e₀ he₀A e he
            clear he
            induction hp with
            | refl => rfl
            | @tail a b _ hab ih =>
              rcases hab with ⟨haA, hbA, ⟨l, hl⟩⟩
              have hla := (Finset.mem_inter.mp hl).1
              have hlb := (Finset.mem_inter.mp hl).2
              have habEq : a = b := by
                fin_cases a <;> fin_cases b <;>
                  first | rfl | exact absurd haA h0 | exact absurd haA h1
                        | exact absurd hbA h0 | exact absurd hbA h1
                        | (fin_cases l <;> simp [theta222Inc] at hla hlb)
              exact habEq.symm.trans ih
          · rintro rfl; exact he₀A
        subst hSingClean
        have hTeq : mkT false e₀ = mkT true e₀ := by
          match e₀ with
          | 0 => exact absurd (Finset.mem_singleton_self 0) h0
          | 1 => exact absurd (Finset.mem_singleton_self 1) h1
          | 2 =>
            have hm : (0 : Fin 3) ∈ Obs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAP⟩
            funext x; simp [mkT, hm]
          | 3 =>
            have hm : (1 : Fin 3) ∈ Obs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAP⟩
            funext x; simp [mkT, hm]
          | 4 =>
            have hm : (2 : Fin 3) ∈ Obs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAP⟩
            funext x; simp [mkT, hm]
        funext x; unfold evalSubTNK
        apply Finset.sum_congr rfl; intro w _
        apply Finset.prod_congr rfl; intro e _
        have heSub : e = ⟨e₀, Finset.mem_singleton_self e₀⟩ := Subtype.ext (Finset.mem_singleton.mp e.2)
        rw [heSub, hTeq]
  · -- Full targets: world `0` gives `1`, world `1` gives `0`!
    rw [hnTensorK_empty_ne_iff, (theta222_full_eq_star (mkT false) (mkT true)).1,
        (theta222_full_eq_star (mkT false) (mkT true)).2]
    have hEvalWorld : ∀ b : Bool,
        evalThetaStar (mkT false) (mkT true) b (if b then Finset.univ else ∅) =
          if live (b, if b then Finset.univ \ Obs else ∅) then 1 else 0 := by
      intro b
      unfold evalThetaStar
      let aStar : ∀ i : Fin 3, Dom (armLeftLeg i) := fun i =>
        ofFin2 i (if b && !decide (i ∈ Obs) then 1 else 0)
      let cStar : ∀ i : Fin 3, Dom (armRightLeg i) := fun i => ofUnit i
      rw [Finset.sum_eq_single aStar]
      · rw [Finset.sum_eq_single cStar]
        · have hProd1 : (∏ i : Fin 3,
              (if i ∈ (if b then Finset.univ else ∅) then mkT true (armSite i) else mkT false (armSite i))
                (thetaLegArm i (aStar i) (cStar i))) = 1 := by
            apply Finset.prod_eq_one; intro i _
            have hArmB : (if i ∈ (if b then Finset.univ else ∅) then mkT true (armSite i) else mkT false (armSite i)) =
                mkT b (armSite i) := by cases b <;> simp
            rw [hArmB, hArmEval, hToOf]
            simp only [↓reduceIte]
          have hH0 : (if b then mkT true 0 else mkT false 0) = mkT b 0 := by cases b <;> rfl
          have hH1 : (if b then mkT true 1 else mkT false 1) = mkT b 1 := by cases b <;> rfl
          have h1Eq : mkT b 1 = fun _ => 1 := rfl
          rw [hProd1, mul_one, hH1, h1Eq, mul_one, hH0, hHub0Eval]
          congr 1; congr 1; congr 1
          ext i
          simp only [maskOf, Finset.mem_filter, Finset.mem_univ, true_and, aStar, hToOf]
          cases b <;> by_cases hi : i ∈ Obs <;> simp [hi]
        · intro c _ hne; exfalso; apply hne; funext i; exact hUnitEq i (c i)
        · intro h; exact absurd (Finset.mem_univ cStar) h
      · intro a _ hne
        apply Finset.sum_eq_zero; intro c _
        have hEx : ∃ i : Fin 3, a i ≠ aStar i := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        rcases hEx with ⟨i₀, hi₀⟩
        have hProd0 : (∏ i : Fin 3,
            (if i ∈ (if b then Finset.univ else ∅) then mkT true (armSite i) else mkT false (armSite i))
              (thetaLegArm i (a i) (c i))) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ i₀)
          have hArmB : (if i₀ ∈ (if b then Finset.univ else ∅) then mkT true (armSite i₀) else mkT false (armSite i₀)) =
              mkT b (armSite i₀) := by cases b <;> simp
          rw [hArmB, hArmEval]
          have hne2 : toFin2 i₀ (a i₀) ≠ if b && !decide (i₀ ∈ Obs) then 1 else 0 := by
            intro hEq; apply hi₀; rw [← hOfTo i₀ (a i₀), hEq]
          simp only [hne2, ↓reduceIte]
        rw [hProd0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ aStar) h
    have hW0 := hEvalWorld false
    have hW1 := hEvalWorld true
    simp only [Bool.false_eq_true, ↓reduceIte] at hW0
    simp only [↓reduceIte] at hW1
    rw [hW0, hW1]
    have hLive0 : live (false, ∅) := Relation.ReflTransGen.refl
    have hNotLive1 : ¬ live (true, Finset.univ \ Obs) := by
      intro hL
      apply hUnreach
      exact (hToggleObs true (Finset.univ \ Obs) Finset.univ (fun i hi => by simp [hi])).mp hL
    simp only [hLive0, hNotLive1, ↓reduceIte]
    exact one_ne_zero

/-- Helper: whenever `(true, univ)` is unreachable in `starSwitch P`, there is a dim-2 twin
on `theta222Inc` over ANY field `K` (handling both hub-singleton orientations via `thetaSwapSite`). -/
private lemma theta_pairedHub_twin_of_not_reach {K : Type} [Field K]
    {P : Finset (Finset (Fin 5))}
    (hConn : ∀ A ∈ P, IsFactorConn theta222Inc A)
    (hOneHub : ExactlyOneHubInputsAreSingletons P)
    (hUnreach : ¬ Relation.ReflTransGen (starSwitch P) (false, ∅) (true, Finset.univ)) :
    TwinLE K theta222Inc P 2 := by
  by_cases hHub0Only : ({0} : Finset (Fin 5)) ∈ P ∧ ({1} : Finset (Fin 5)) ∉ P
  · let P' : Finset (Finset (Fin 5)) := P.image (fun A => A.map thetaSwapSite.toEmbedding)
    have hSwapInv : ∀ A : Finset (Fin 5),
        (A.map thetaSwapSite.toEmbedding).map thetaSwapSite.toEmbedding = A := by
      intro A; ext e; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨_, ⟨e₁, he₁, rfl⟩, rfl⟩
        have hInv : thetaSwapSite (thetaSwapSite e₁) = e₁ := by fin_cases e₁ <;> rfl
        rwa [hInv]
      · intro he
        have hInv : thetaSwapSite (thetaSwapSite e) = e := by fin_cases e <;> rfl
        exact ⟨thetaSwapSite e, ⟨e, he, rfl⟩, hInv⟩
    have hPBack : P = P'.image (fun A => A.map thetaSwapSite.toEmbedding) := by
      ext A; simp only [P', Finset.mem_image]
      constructor
      · intro hA; exact ⟨A.map thetaSwapSite.toEmbedding, ⟨A, hA, rfl⟩, hSwapInv A⟩
      · rintro ⟨_, ⟨A₁, hA₁, rfl⟩, rfl⟩; rwa [hSwapInv A₁]
    have hSwapBoth : ∀ U : Finset (Fin 3),
        (bothHubScope U).map thetaSwapSite.toEmbedding = bothHubScope U := by
      intro U; ext e
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, bothHubScope, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, armSite]
      fin_cases e
      · exact ⟨fun _ => Or.inl (Or.inl rfl), fun _ => ⟨1, Or.inl (Or.inr rfl), rfl⟩⟩
      · exact ⟨fun _ => Or.inl (Or.inr rfl), fun _ => ⟨0, Or.inl (Or.inl rfl), rfl⟩⟩
      · exact ⟨fun ⟨a, ha, hEq⟩ => by
                 match a with
                 | 2 => exact ha
                 | 0 | 1 | 3 | 4 => exact absurd hEq (by decide),
               fun h => ⟨2, h, rfl⟩⟩
      · exact ⟨fun ⟨a, ha, hEq⟩ => by
                 match a with
                 | 3 => exact ha
                 | 0 | 1 | 2 | 4 => exact absurd hEq (by decide),
               fun h => ⟨3, h, rfl⟩⟩
      · exact ⟨fun ⟨a, ha, hEq⟩ => by
                 match a with
                 | 4 => exact ha
                 | 0 | 1 | 2 | 3 => exact absurd hEq (by decide),
               fun h => ⟨4, h, rfl⟩⟩
    have hSwapArm : ∀ i : Fin 3,
        ({armSite i} : Finset (Fin 5)).map thetaSwapSite.toEmbedding = {armSite i} := by
      intro i; fin_cases i <;> decide
    have hMemSwap : ∀ B : Finset (Fin 5), B ∈ P' ↔ B.map thetaSwapSite.toEmbedding ∈ P := by
      intro B; simp only [P', Finset.mem_image]
      constructor
      · rintro ⟨A, hA, rfl⟩; rwa [hSwapInv A]
      · intro h; exact ⟨B.map thetaSwapSite.toEmbedding, h, hSwapInv B⟩
    have hSwitchEq : starSwitch P' = starSwitch P := by
      funext s₁ s₂; apply propext
      have hArmIff : ∀ i : Fin 3, {armSite i} ∈ P' ↔ {armSite i} ∈ P := fun i => by
        rw [hMemSwap, hSwapArm i]
      have hBothIff : ∀ U : Finset (Fin 3), bothHubScope U ∈ P' ↔ bothHubScope U ∈ P := fun U => by
        rw [hMemSwap, hSwapBoth U]
      have hHub0Iff : ({0} : Finset (Fin 5)) ∈ P' ↔ ({1} : Finset (Fin 5)) ∈ P := by
        rw [hMemSwap]; exact Iff.of_eq (congrArg (· ∈ P) (by decide))
      have hHub1Iff : ({1} : Finset (Fin 5)) ∈ P' ↔ ({0} : Finset (Fin 5)) ∈ P := by
        rw [hMemSwap]; exact Iff.of_eq (congrArg (· ∈ P) (by decide))
      unfold starSwitch
      simp only [hArmIff, hBothIff, hHub0Iff, hHub1Iff]
      exact or_congr_right (or_congr_right
        ⟨fun ⟨h1, h0, h⟩ => ⟨h0, h1, h⟩, fun ⟨h0, h1, h⟩ => ⟨h1, h0, h⟩⟩)
    have hConn' : ∀ B ∈ P', IsFactorConn theta222Inc B := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
      rcases hConn A hA with ⟨⟨a₀, ha₀⟩, hPath⟩
      refine ⟨⟨thetaSwapSite a₀, Finset.mem_map.mpr ⟨a₀, ha₀, rfl⟩⟩, fun u hu v hv => ?_⟩
      rcases Finset.mem_map.mp hu with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_map.mp hv with ⟨v₁, hv₁, rfl⟩
      have hp := hPath u₁ hu₁ v₁ hv₁
      clear hv hv₁
      induction hp with
      | refl => exact .refl
      | @tail a b _ hab ih =>
        refine .tail ih ⟨Finset.mem_map.mpr ⟨a, hab.1, rfl⟩, Finset.mem_map.mpr ⟨b, hab.2.1, rfl⟩, ?_⟩
        rcases hab.2.2 with ⟨l, hl⟩
        refine ⟨thetaSwapLeg l, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
        · simp only [Equiv.toEmbedding_apply]
          rw [← thetaSwap_inc]; exact Finset.mem_map.mpr ⟨l, (Finset.mem_inter.mp hl).1, rfl⟩
        · simp only [Equiv.toEmbedding_apply]
          rw [← thetaSwap_inc]; exact Finset.mem_map.mpr ⟨l, (Finset.mem_inter.mp hl).2, rfl⟩
    have hOneHub' : ExactlyOneHubInputsAreSingletons P' := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
      have h0Mem : (0 : Fin 5) ∈ A.map thetaSwapSite.toEmbedding ↔ (1 : Fin 5) ∈ A := by
        simp only [Finset.mem_map, Equiv.toEmbedding_apply]
        exact ⟨fun ⟨e, he, hEq⟩ => by
                 match e with
                 | 1 => exact he
                 | 0 | 2 | 3 | 4 => exact absurd hEq (by decide),
               fun h => ⟨1, h, rfl⟩⟩
      have h1Mem : (1 : Fin 5) ∈ A.map thetaSwapSite.toEmbedding ↔ (0 : Fin 5) ∈ A := by
        simp only [Finset.mem_map, Equiv.toEmbedding_apply]
        exact ⟨fun ⟨e, he, hEq⟩ => by
                 match e with
                 | 0 => exact he
                 | 1 | 2 | 3 | 4 => exact absurd hEq (by decide),
               fun h => ⟨0, h, rfl⟩⟩
      constructor
      · rintro ⟨h0', h1'⟩
        rw [(hOneHub A hA).2 ⟨h0Mem.mp h0', fun h => h1' (h1Mem.mpr h)⟩]; decide
      · rintro ⟨h1', h0'⟩
        rw [(hOneHub A hA).1 ⟨h1Mem.mp h1', fun h => h0' (h0Mem.mpr h)⟩]; decide
    have hNotHub0Only' : ¬ (({0} : Finset (Fin 5)) ∈ P' ∧ ({1} : Finset (Fin 5)) ∉ P') :=
      fun ⟨_, h1Not'⟩ => h1Not' (Finset.mem_image.mpr ⟨{0}, hHub0Only.1, by decide⟩)
    exact twinLE_of_graphIso thetaSwapSite thetaSwapLeg thetaSwap_inc hPBack
      (theta_pairedHub_twin_of_not_reach_hub1Scalar hConn' hOneHub' hNotHub0Only'
        (by rw [hSwitchEq]; exact hUnreach))
  · exact theta_pairedHub_twin_of_not_reach_hub1Scalar hConn hOneHub hHub0Only hUnreach

/-- **HEADLINE THEOREM 2A (`theta_pairedHub_iff`):**
Over **ANY** field `K`, for any connected premise family `P` on `Θ(2,2,2)` whose only
exactly-one-hub premises are hub singletons, `HyperTNEntailsK K theta222Inc (exactPremSet theta222Inc P)`
holds **if and only if** `(true, univ)` is reachable from `(false, ∅)` in the 16-state switching
graph `starSwitch P`! -/
theorem theta_pairedHub_iff {K : Type} [Field K]
    {P : Finset (Finset (Fin 5))}
    (hConn : ∀ A ∈ P, IsFactorConn theta222Inc A)
    (hOneHub : ExactlyOneHubInputsAreSingletons P) :
    HyperTNEntailsK K theta222Inc (exactPremSet theta222Inc P) ↔
      Relation.ReflTransGen (starSwitch P) (false, ∅) (true, Finset.univ) := by
  constructor
  · intro hEnt
    by_contra hUnreach
    exact (theta_pairedHub_twin_of_not_reach (K := K) hConn hOneHub hUnreach).not_hyperTNEntailsK hEnt
  · intro hReach
    rw [hyperTNEntailsK_exactPremSet_iff]
    intro Dom _ _ T₀ T₁ hPrem
    funext x
    rw [legAssign_empty_eq x, (theta222_full_eq_star T₀ T₁).1, (theta222_full_eq_star T₀ T₁).2]
    have hWalk : ∀ s : Bool × Finset (Fin 3),
        Relation.ReflTransGen (starSwitch P) (false, ∅) s →
        evalThetaStar T₀ T₁ false ∅ = evalThetaStar T₀ T₁ s.1 s.2 := by
      intro s h
      induction h with
      | refl => rfl
      | tail _ hstep ih => exact ih.trans (evalThetaStar_eq_of_starSwitch hPrem hstep)
    exact hWalk (true, Finset.univ) hReach

/-- **HEADLINE THEOREM 2B (`theta_pairedHub_cutoff_two`):**
Every failing paired-hub family on `Θ(2,2,2)` admits a separating twin of wire dimension `≤ 2`
over **ANY** field `K`! -/
theorem theta_pairedHub_cutoff_two {K : Type} [Field K]
    {P : Finset (Finset (Fin 5))}
    (hConn : ∀ A ∈ P, IsFactorConn theta222Inc A)
    (hOneHub : ExactlyOneHubInputsAreSingletons P) :
    ¬ HyperTNEntailsK K theta222Inc (exactPremSet theta222Inc P) ↔
      TwinLE K theta222Inc P 2 := by
  constructor
  · intro hNot
    rw [theta_pairedHub_iff hConn hOneHub] at hNot
    exact theta_pairedHub_twin_of_not_reach hConn hOneHub hNot
  · exact TwinLE.not_hyperTNEntailsK

/-! ### 2b. Co-Occurring Hub-Midpoint Fusion (`Θ(2,2,2) ↔ Θ(1,2,2)`) -/

/-- Two sites `u, v` always co-occur in a premise family `P`. -/
def AlwaysCoOccur {E : Type} (P : Finset (Finset E)) (u v : E) : Prop :=
  ∀ A ∈ P, u ∈ A ↔ v ∈ A

/-- Map a site of `theta222Inc` to `theta122Inc` by fusing midpoint `2` into hub `0`. -/
def fuseSite02 : Fin 5 → Fin 4
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 2
  | 4 => 3

/-- Contract a premise family `P` on `theta222Inc` to `theta122Inc` by fusing `0` and `2`. -/
def contractTheta02 (P : Finset (Finset (Fin 5))) : Finset (Finset (Fin 4)) :=
  P.image (fun A => A.image fuseSite02)

private lemma fuse02_mem_iff {A : Finset (Fin 5)} (hCo : (0 : Fin 5) ∈ A ↔ (2 : Fin 5) ∈ A) :
    ((0 : Fin 4) ∈ A.image fuseSite02 ↔ (0 : Fin 5) ∈ A) ∧
    ((1 : Fin 4) ∈ A.image fuseSite02 ↔ (1 : Fin 5) ∈ A) ∧
    ((2 : Fin 4) ∈ A.image fuseSite02 ↔ (3 : Fin 5) ∈ A) ∧
    ((3 : Fin 4) ∈ A.image fuseSite02 ↔ (4 : Fin 5) ∈ A) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Finset.mem_image]
    constructor
    · rintro ⟨e, he, hEq⟩
      match e with
      | 0 => exact he
      | 2 => exact hCo.mpr he
      | 1 | 3 | 4 => exact absurd hEq (by decide)
    · intro h0; exact ⟨0, h0, rfl⟩
  · simp only [Finset.mem_image]
    exact ⟨fun ⟨e, he, hEq⟩ => by
             match e with
             | 1 => exact he
             | 0 | 2 | 3 | 4 => exact absurd hEq (by decide),
           fun h => ⟨1, h, rfl⟩⟩
  · simp only [Finset.mem_image]
    exact ⟨fun ⟨e, he, hEq⟩ => by
             match e with
             | 3 => exact he
             | 0 | 1 | 2 | 4 => exact absurd hEq (by decide),
           fun h => ⟨3, h, rfl⟩⟩
  · simp only [Finset.mem_image]
    exact ⟨fun ⟨e, he, hEq⟩ => by
             match e with
             | 4 => exact he
             | 0 | 1 | 2 | 3 => exact absurd hEq (by decide),
           fun h => ⟨4, h, rfl⟩⟩

private def legMap02 : Fin 5 → Fin 6
  | 0 => 3
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 5

private lemma legMap02_injective : Function.Injective legMap02 := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp [legMap02] at h ⊢

private lemma fuse02_boundary {A : Finset (Fin 5)} (hCo : (0 : Fin 5) ∈ A ↔ (2 : Fin 5) ∈ A) :
    boundaryLegs theta222Inc A = (boundaryLegs theta122Inc (A.image fuseSite02)).map
      ⟨legMap02, legMap02_injective⟩ := by
  have hm := fuse02_mem_iff hCo
  ext l
  fin_cases l <;>
    (simp only [Finset.mem_map, Function.Embedding.coeFn_mk];
     simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and])
  · -- leg `0` touches only `0, 2`, which co-occur in `A`, so `0 ∉ boundaryLegs theta222Inc A`!
    constructor
    · rintro ⟨⟨e₁, he₁, hl₁⟩, ⟨e₂, he₂, hl₂⟩⟩
      have h1 : e₁ = 0 ∨ e₁ = 2 := by fin_cases e₁ <;> simp [theta222Inc] at hl₁ ⊢
      have h2 : e₂ = 0 ∨ e₂ = 2 := by fin_cases e₂ <;> simp [theta222Inc] at hl₂ ⊢
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd he₁ he₂
      · exact absurd (hCo.mp he₁) he₂
      · exact absurd (hCo.mpr he₁) he₂
      · exact absurd he₁ he₂
    · rintro ⟨l', _, hEq⟩; fin_cases l' <;> simp [legMap02] at hEq
  · -- leg `1` = `legMap02 1` (between `0` and `3` ↔ between `0` and `2` in `theta122Inc`)
    constructor
    · rintro ⟨⟨e₁, he₁, hl₁⟩, ⟨e₂, he₂, hl₂⟩⟩
      refine ⟨1, ⟨⟨fuseSite02 e₁, Finset.mem_image.mpr ⟨e₁, he₁, rfl⟩, by fin_cases e₁ <;> simp [theta222Inc, theta122Inc, fuseSite02] at hl₁ ⊢⟩,
        ⟨fuseSite02 e₂, ?_, by fin_cases e₂ <;> simp [theta222Inc, theta122Inc, fuseSite02] at hl₂ ⊢⟩⟩, rfl⟩
      fin_cases e₂ <;> simp [theta222Inc] at hl₂
      · exact fun h => he₂ (hm.1.mp h)
      · exact fun h => he₂ (hm.2.2.1.mp h)
    · rintro ⟨l', ⟨⟨e₁', he₁', hl₁'⟩, ⟨e₂', he₂', hl₂'⟩⟩, hEq⟩
      have hl' : l' = 1 := by fin_cases l' <;> simp [legMap02] at hEq ⊢
      subst hl'
      refine ⟨?_, ?_⟩
      · fin_cases e₁' <;> simp [theta122Inc] at hl₁'
        · exact ⟨0, hm.1.mp he₁', by decide⟩
        · exact ⟨3, hm.2.2.1.mp he₁', by decide⟩
      · fin_cases e₂' <;> simp [theta122Inc] at hl₂'
        · exact ⟨0, fun h => he₂' (hm.1.mpr h), by decide⟩
        · exact ⟨3, fun h => he₂' (hm.2.2.1.mpr h), by decide⟩
  · -- leg `2` = `legMap02 2` (between `0` and `4` ↔ between `0` and `3`)
    constructor
    · rintro ⟨⟨e₁, he₁, hl₁⟩, ⟨e₂, he₂, hl₂⟩⟩
      refine ⟨2, ⟨⟨fuseSite02 e₁, Finset.mem_image.mpr ⟨e₁, he₁, rfl⟩, by fin_cases e₁ <;> simp [theta222Inc, theta122Inc, fuseSite02] at hl₁ ⊢⟩,
        ⟨fuseSite02 e₂, ?_, by fin_cases e₂ <;> simp [theta222Inc, theta122Inc, fuseSite02] at hl₂ ⊢⟩⟩, rfl⟩
      fin_cases e₂ <;> simp [theta222Inc] at hl₂
      · exact fun h => he₂ (hm.1.mp h)
      · exact fun h => he₂ (hm.2.2.2.mp h)
    · rintro ⟨l', ⟨⟨e₁', he₁', hl₁'⟩, ⟨e₂', he₂', hl₂'⟩⟩, hEq⟩
      have hl' : l' = 2 := by fin_cases l' <;> simp [legMap02] at hEq ⊢
      subst hl'
      refine ⟨?_, ?_⟩
      · fin_cases e₁' <;> simp [theta122Inc] at hl₁'
        · exact ⟨0, hm.1.mp he₁', by decide⟩
        · exact ⟨4, hm.2.2.2.mp he₁', by decide⟩
      · fin_cases e₂' <;> simp [theta122Inc] at hl₂'
        · exact ⟨0, fun h => he₂' (hm.1.mpr h), by decide⟩
        · exact ⟨4, fun h => he₂' (hm.2.2.2.mpr h), by decide⟩
  · -- leg `3` = `legMap02 0` (between `1` and `2` ↔ between `1` and `0`)
    constructor
    · rintro ⟨⟨e₁, he₁, hl₁⟩, ⟨e₂, he₂, hl₂⟩⟩
      refine ⟨0, ⟨⟨fuseSite02 e₁, Finset.mem_image.mpr ⟨e₁, he₁, rfl⟩, by fin_cases e₁ <;> simp [theta222Inc, theta122Inc, fuseSite02] at hl₁ ⊢⟩,
        ⟨fuseSite02 e₂, ?_, by fin_cases e₂ <;> simp [theta222Inc, theta122Inc, fuseSite02] at hl₂ ⊢⟩⟩, rfl⟩
      fin_cases e₂ <;> simp [theta222Inc] at hl₂
      · exact fun h => he₂ (hm.2.1.mp h)
      · exact fun h => he₂ (hCo.mp (hm.1.mp h))
    · rintro ⟨l', ⟨⟨e₁', he₁', hl₁'⟩, ⟨e₂', he₂', hl₂'⟩⟩, hEq⟩
      have hl' : l' = 0 := by fin_cases l' <;> simp [legMap02] at hEq ⊢
      subst hl'
      refine ⟨?_, ?_⟩
      · fin_cases e₁' <;> simp [theta122Inc] at hl₁'
        · exact ⟨2, hCo.mp (hm.1.mp he₁'), by decide⟩
        · exact ⟨1, hm.2.1.mp he₁', by decide⟩
      · fin_cases e₂' <;> simp [theta122Inc] at hl₂'
        · exact ⟨2, fun h => he₂' (hm.1.mpr (hCo.mpr h)), by decide⟩
        · exact ⟨1, fun h => he₂' (hm.2.1.mpr h), by decide⟩
  · -- leg `4` = `legMap02 3` (between `1` and `3` ↔ between `1` and `2`)
    constructor
    · rintro ⟨⟨e₁, he₁, hl₁⟩, ⟨e₂, he₂, hl₂⟩⟩
      refine ⟨3, ⟨⟨fuseSite02 e₁, Finset.mem_image.mpr ⟨e₁, he₁, rfl⟩, by fin_cases e₁ <;> simp [theta222Inc, theta122Inc, fuseSite02] at hl₁ ⊢⟩,
        ⟨fuseSite02 e₂, ?_, by fin_cases e₂ <;> simp [theta222Inc, theta122Inc, fuseSite02] at hl₂ ⊢⟩⟩, rfl⟩
      fin_cases e₂ <;> simp [theta222Inc] at hl₂
      · exact fun h => he₂ (hm.2.1.mp h)
      · exact fun h => he₂ (hm.2.2.1.mp h)
    · rintro ⟨l', ⟨⟨e₁', he₁', hl₁'⟩, ⟨e₂', he₂', hl₂'⟩⟩, hEq⟩
      have hl' : l' = 3 := by fin_cases l' <;> simp [legMap02] at hEq ⊢
      subst hl'
      refine ⟨?_, ?_⟩
      · fin_cases e₁' <;> simp [theta122Inc] at hl₁'
        · exact ⟨1, hm.2.1.mp he₁', by decide⟩
        · exact ⟨3, hm.2.2.1.mp he₁', by decide⟩
      · fin_cases e₂' <;> simp [theta122Inc] at hl₂'
        · exact ⟨1, fun h => he₂' (hm.2.1.mpr h), by decide⟩
        · exact ⟨3, fun h => he₂' (hm.2.2.1.mpr h), by decide⟩
  · -- leg `5` = `legMap02 4` (between `1` and `4` ↔ between `1` and `3`)
    constructor
    · rintro ⟨⟨e₁, he₁, hl₁⟩, ⟨e₂, he₂, hl₂⟩⟩
      refine ⟨4, ⟨⟨fuseSite02 e₁, Finset.mem_image.mpr ⟨e₁, he₁, rfl⟩, by fin_cases e₁ <;> simp [theta222Inc, theta122Inc, fuseSite02] at hl₁ ⊢⟩,
        ⟨fuseSite02 e₂, ?_, by fin_cases e₂ <;> simp [theta222Inc, theta122Inc, fuseSite02] at hl₂ ⊢⟩⟩, rfl⟩
      fin_cases e₂ <;> simp [theta222Inc] at hl₂
      · exact fun h => he₂ (hm.2.1.mp h)
      · exact fun h => he₂ (hm.2.2.2.mp h)
    · rintro ⟨l', ⟨⟨e₁', he₁', hl₁'⟩, ⟨e₂', he₂', hl₂'⟩⟩, hEq⟩
      have hl' : l' = 4 := by fin_cases l' <;> simp [legMap02] at hEq ⊢
      subst hl'
      refine ⟨?_, ?_⟩
      · fin_cases e₁' <;> simp [theta122Inc] at hl₁'
        · exact ⟨1, hm.2.1.mp he₁', by decide⟩
        · exact ⟨4, hm.2.2.2.mp he₁', by decide⟩
      · fin_cases e₂' <;> simp [theta122Inc] at hl₂'
        · exact ⟨1, fun h => he₂' (hm.2.1.mpr h), by decide⟩
        · exact ⟨4, fun h => he₂' (hm.2.2.2.mpr h), by decide⟩

/-- Fuse sites `0` and `2` of a `theta222Inc` tensor network along wire `0`, yielding a
`theta122Inc` network on `Dom' l' := Dom (legMap02 l')`. -/
noncomputable def fuseTensor02 {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)) :
    ∀ e' : Fin 4, HNTensorK K (fun l' => Dom (legMap02 l')) (theta122Inc e')
  | 0 => fun x =>
      ∑ w0 : Dom 0,
        T 0 (fun l =>
          match l with
          | ⟨0, _⟩ => w0
          | ⟨1, _⟩ => x ⟨1, by decide⟩
          | ⟨2, _⟩ => x ⟨2, by decide⟩
          | ⟨3, h⟩ => absurd h (by decide)
          | ⟨4, h⟩ => absurd h (by decide)
          | ⟨5, h⟩ => absurd h (by decide)) *
        T 2 (fun l =>
          match l with
          | ⟨0, _⟩ => w0
          | ⟨1, h⟩ => absurd h (by decide)
          | ⟨2, h⟩ => absurd h (by decide)
          | ⟨3, _⟩ => x ⟨0, by decide⟩
          | ⟨4, h⟩ => absurd h (by decide)
          | ⟨5, h⟩ => absurd h (by decide))
  | 1 => fun x => T 1 (fun l =>
      match l with
      | ⟨0, h⟩ => absurd h (by decide)
      | ⟨1, h⟩ => absurd h (by decide)
      | ⟨2, h⟩ => absurd h (by decide)
      | ⟨3, _⟩ => x ⟨0, by decide⟩
      | ⟨4, _⟩ => x ⟨3, by decide⟩
      | ⟨5, _⟩ => x ⟨4, by decide⟩)
  | 2 => fun x => T 3 (fun l =>
      match l with
      | ⟨0, h⟩ => absurd h (by decide)
      | ⟨1, _⟩ => x ⟨1, by decide⟩
      | ⟨2, h⟩ => absurd h (by decide)
      | ⟨3, h⟩ => absurd h (by decide)
      | ⟨4, _⟩ => x ⟨3, by decide⟩
      | ⟨5, h⟩ => absurd h (by decide))
  | 3 => fun x => T 4 (fun l =>
      match l with
      | ⟨0, h⟩ => absurd h (by decide)
      | ⟨1, h⟩ => absurd h (by decide)
      | ⟨2, _⟩ => x ⟨2, by decide⟩
      | ⟨3, h⟩ => absurd h (by decide)
      | ⟨4, h⟩ => absurd h (by decide)
      | ⟨5, _⟩ => x ⟨4, by decide⟩)

private lemma fuse02_biUnion_iff {A : Finset (Fin 5)} (hCo : (0 : Fin 5) ∈ A ↔ (2 : Fin 5) ∈ A) :
    ∀ l' : Fin 5, legMap02 l' ∈ A.biUnion theta222Inc ↔
      l' ∈ (A.image fuseSite02).biUnion theta122Inc := by
  intro l'
  fin_cases l' <;>
    simp only [legMap02, Finset.mem_biUnion, Finset.mem_image] <;>
  · constructor
    · rintro ⟨e, heA, hle⟩
      exact ⟨fuseSite02 e, ⟨e, heA, rfl⟩, by fin_cases e <;> simp [theta222Inc, theta122Inc, fuseSite02] at hle ⊢⟩
    · rintro ⟨e', ⟨e, heA, rfl⟩, hle'⟩
      fin_cases e <;> simp [fuseSite02, theta122Inc] at hle' <;>
        first | exact ⟨_, heA, by decide⟩ | exact ⟨_, hCo.mp heA, by decide⟩ | exact ⟨_, hCo.mpr heA, by decide⟩

private lemma evalSubTNK_fuseTensor02_mem {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e))
    (A : Finset (Fin 5)) (hCo : (0 : Fin 5) ∈ A ↔ (2 : Fin 5) ∈ A)
    (h0A : (0 : Fin 5) ∈ A)
    (x : LegAssign Dom (boundaryLegs theta222Inc A)) :
    evalSubTNK theta222Inc T A (boundaryLegs theta222Inc A) x =
      evalSubTNK theta122Inc (fuseTensor02 T) (A.image fuseSite02)
        (boundaryLegs theta122Inc (A.image fuseSite02))
        (fun l' => x ⟨legMap02 l'.val, by
          rw [fuse02_boundary hCo]; exact Finset.mem_map.mpr ⟨l'.val, l'.2, rfl⟩⟩) := by
  have hm := fuse02_mem_iff hCo
  let O := boundaryLegs theta222Inc A
  let O' := boundaryLegs theta122Inc (A.image fuseSite02)
  have hOeq : O = O'.map ⟨legMap02, legMap02_injective⟩ := fuse02_boundary hCo
  let x' : LegAssign (fun l' => Dom (legMap02 l')) O' :=
    fun l' => x ⟨legMap02 l'.val, by rw [fuse02_boundary hCo]; exact Finset.mem_map.mpr ⟨l'.val, l'.2, rfl⟩⟩
  have hOiff : ∀ l' : Fin 5, legMap02 l' ∈ O ↔ l' ∈ O' := by
    intro l'; rw [hOeq]; simp
  have h0NotO : (0 : Fin 6) ∉ O := by
    intro h; rw [hOeq] at h; rcases Finset.mem_map.mp h with ⟨l', _, hEq⟩
    fin_cases l' <;> simp [legMap02] at hEq
  have hBiIff := fuse02_biUnion_iff hCo
  · -- Both `0, 2 ∈ A`: wire `0` is internal to `A` and gets summed into `fuseTensor02 T 0`!
    have h2A : (2 : Fin 5) ∈ A := hCo.mp h0A
    have h0Bi : (0 : Fin 6) ∈ A.biUnion theta222Inc :=
      Finset.mem_biUnion.mpr ⟨0, h0A, by decide⟩
    let W := A.biUnion theta222Inc \ O
    let W' := (A.image fuseSite02).biUnion theta122Inc \ O'
    let eW : (Dom 0 × LegAssign (fun l' => Dom (legMap02 l')) W') ≃ LegAssign Dom W :=
      { toFun := fun ⟨w0, w'⟩ l =>
          match l with
          | ⟨0, _⟩ => w0
          | ⟨1, hl⟩ => w' ⟨1, Finset.mem_sdiff.mpr ⟨(hBiIff 1).mp (Finset.mem_sdiff.mp hl).1,
              fun h => (Finset.mem_sdiff.mp hl).2 ((hOiff 1).mpr h)⟩⟩
          | ⟨2, hl⟩ => w' ⟨2, Finset.mem_sdiff.mpr ⟨(hBiIff 2).mp (Finset.mem_sdiff.mp hl).1,
              fun h => (Finset.mem_sdiff.mp hl).2 ((hOiff 2).mpr h)⟩⟩
          | ⟨3, hl⟩ => w' ⟨0, Finset.mem_sdiff.mpr ⟨(hBiIff 0).mp (Finset.mem_sdiff.mp hl).1,
              fun h => (Finset.mem_sdiff.mp hl).2 ((hOiff 0).mpr h)⟩⟩
          | ⟨4, hl⟩ => w' ⟨3, Finset.mem_sdiff.mpr ⟨(hBiIff 3).mp (Finset.mem_sdiff.mp hl).1,
              fun h => (Finset.mem_sdiff.mp hl).2 ((hOiff 3).mpr h)⟩⟩
          | ⟨5, hl⟩ => w' ⟨4, Finset.mem_sdiff.mpr ⟨(hBiIff 4).mp (Finset.mem_sdiff.mp hl).1,
              fun h => (Finset.mem_sdiff.mp hl).2 ((hOiff 4).mpr h)⟩⟩
        invFun := fun w =>
          (w ⟨0, Finset.mem_sdiff.mpr ⟨h0Bi, h0NotO⟩⟩,
           fun l' => w ⟨legMap02 l'.val, Finset.mem_sdiff.mpr
             ⟨(hBiIff l'.val).mpr (Finset.mem_sdiff.mp l'.2).1,
              fun h => (Finset.mem_sdiff.mp l'.2).2 ((hOiff l'.val).mp h)⟩⟩)
        left_inv := fun ⟨w0, w'⟩ => Prod.ext rfl (funext fun ⟨l', hl'⟩ => by fin_cases l' <;> rfl)
        right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> rfl }
    let A'Rest : Finset (Fin 4) := (A.image fuseSite02).erase 0
    have h0A' : (0 : Fin 4) ∈ A.image fuseSite02 := hm.1.mpr h0A
    let eFac : (Bool ⊕ ↥A'Rest) ≃ ↥A :=
      { toFun := fun s =>
          match s with
          | Sum.inl false => ⟨0, h0A⟩
          | Sum.inl true => ⟨2, h2A⟩
          | Sum.inr e' =>
            match e' with
            | ⟨0, h⟩ => absurd rfl (Finset.mem_erase.mp h).1
            | ⟨1, h⟩ => ⟨1, hm.2.1.mp (Finset.mem_erase.mp h).2⟩
            | ⟨2, h⟩ => ⟨3, hm.2.2.1.mp (Finset.mem_erase.mp h).2⟩
            | ⟨3, h⟩ => ⟨4, hm.2.2.2.mp (Finset.mem_erase.mp h).2⟩
        invFun := fun e =>
          match e with
          | ⟨0, _⟩ => Sum.inl false
          | ⟨2, _⟩ => Sum.inl true
          | ⟨1, h⟩ => Sum.inr ⟨1, Finset.mem_erase.mpr ⟨by decide, hm.2.1.mpr h⟩⟩
          | ⟨3, h⟩ => Sum.inr ⟨2, Finset.mem_erase.mpr ⟨by decide, hm.2.2.1.mpr h⟩⟩
          | ⟨4, h⟩ => Sum.inr ⟨3, Finset.mem_erase.mpr ⟨by decide, hm.2.2.2.mpr h⟩⟩
        left_inv := fun s => by
          rcases s with b | ⟨e', he'⟩
          · cases b <;> rfl
          · fin_cases e'
            · exact absurd rfl (Finset.mem_erase.mp he').1
            · rfl
            · rfl
            · rfl
        right_inv := fun ⟨e, he⟩ => by fin_cases e <;> rfl }
    let eFac' : (Unit ⊕ ↥A'Rest) ≃ ↥(A.image fuseSite02) :=
      { toFun := fun s =>
          match s with
          | Sum.inl () => ⟨0, h0A'⟩
          | Sum.inr e' => ⟨e'.val, (Finset.mem_erase.mp e'.2).2⟩
        invFun := fun e' =>
          if h : e'.val = 0 then Sum.inl () else Sum.inr ⟨e'.val, Finset.mem_erase.mpr ⟨h, e'.2⟩⟩
        left_inv := fun s => by
          rcases s with ⟨⟩ | ⟨e', he'⟩
          · simp only [↓reduceDIte]
          · simp only [(Finset.mem_erase.mp he').1, ↓reduceDIte]
        right_inv := fun e' => by
          by_cases h : e'.val = 0
          · simp only [h, ↓reduceDIte]; exact Subtype.ext h.symm
          · simp only [h, ↓reduceDIte] }
    unfold evalSubTNK
    rw [← Equiv.sum_comp eW, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w' _
    rw [← Equiv.prod_comp eFac', Fintype.prod_sum_type, Fintype.prod_unique]
    dsimp only [eFac', Equiv.coe_fn_mk, fuseTensor02]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro w0 _
    rw [← Equiv.prod_comp eFac, Fintype.prod_sum_type, Fintype.prod_bool]
    dsimp only [eFac, Equiv.coe_fn_mk]
    rw [mul_comm (T 2 _)]
    have hLegEq : ∀ (l' : Fin 5) (hBi : legMap02 l' ∈ A.biUnion theta222Inc),
        (if h : legMap02 l' ∈ boundaryLegs theta222Inc A then x ⟨legMap02 l', h⟩
         else eW (w0, w') ⟨legMap02 l', Finset.mem_sdiff.mpr ⟨hBi, h⟩⟩) =
        ((if h' : l' ∈ boundaryLegs theta122Inc (A.image fuseSite02) then x' ⟨l', h'⟩
          else w' ⟨l', Finset.mem_sdiff.mpr ⟨(hBiIff l').mp hBi, h'⟩⟩) : Dom (legMap02 l')) := by
      intro l' hBi
      by_cases hb : legMap02 l' ∈ boundaryLegs theta222Inc A
      · have hb' : l' ∈ boundaryLegs theta122Inc (A.image fuseSite02) := (hOiff l').mp hb
        simp only [hb, hb', ↓reduceDIte, x']
      · have hb' : l' ∉ boundaryLegs theta122Inc (A.image fuseSite02) := fun h => hb ((hOiff l').mpr h)
        simp only [hb, hb', ↓reduceDIte]
        match l' with
        | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
    have h0Nb : (0 : Fin 6) ∉ boundaryLegs theta222Inc A := h0NotO
    congr 1
    · congr 1
      · apply congrArg (T 0); funext ⟨l, hl⟩
        match l with
        | 0 => simp only [h0Nb, ↓reduceDIte]; rfl
        | 1 => exact hLegEq 1 (Finset.mem_biUnion.mpr ⟨0, h0A, by decide⟩)
        | 2 => exact hLegEq 2 (Finset.mem_biUnion.mpr ⟨0, h0A, by decide⟩)
        | 3 | 4 | 5 => exact absurd hl (by decide)
      · apply congrArg (T 2); funext ⟨l, hl⟩
        match l with
        | 0 => simp only [h0Nb, ↓reduceDIte]; rfl
        | 3 => exact hLegEq 0 (Finset.mem_biUnion.mpr ⟨2, h2A, by decide⟩)
        | 1 | 2 | 4 | 5 => exact absurd hl (by decide)
    · apply Finset.prod_congr rfl; intro ⟨e', he'⟩ _
      match e' with
      | 0 => exact absurd rfl (Finset.mem_erase.mp he').1
      | 1 =>
        have h1A : (1 : Fin 5) ∈ A := hm.2.1.mp (Finset.mem_erase.mp he').2
        apply congrArg (T 1); funext ⟨l, hl⟩; dsimp only at hl
        match l with
        | 3 => exact hLegEq 0 (Finset.mem_biUnion.mpr ⟨1, h1A, by decide⟩)
        | 4 => exact hLegEq 3 (Finset.mem_biUnion.mpr ⟨1, h1A, by decide⟩)
        | 5 => exact hLegEq 4 (Finset.mem_biUnion.mpr ⟨1, h1A, by decide⟩)
        | 0 | 1 | 2 => exact absurd hl (by decide)
      | 2 =>
        have h3A : (3 : Fin 5) ∈ A := hm.2.2.1.mp (Finset.mem_erase.mp he').2
        apply congrArg (T 3); funext ⟨l, hl⟩; dsimp only at hl
        match l with
        | 1 => exact hLegEq 1 (Finset.mem_biUnion.mpr ⟨3, h3A, by decide⟩)
        | 4 => exact hLegEq 3 (Finset.mem_biUnion.mpr ⟨3, h3A, by decide⟩)
        | 0 | 2 | 3 | 5 => exact absurd hl (by decide)
      | 3 =>
        have h4A : (4 : Fin 5) ∈ A := hm.2.2.2.mp (Finset.mem_erase.mp he').2
        apply congrArg (T 4); funext ⟨l, hl⟩; dsimp only at hl
        match l with
        | 2 => exact hLegEq 2 (Finset.mem_biUnion.mpr ⟨4, h4A, by decide⟩)
        | 5 => exact hLegEq 4 (Finset.mem_biUnion.mpr ⟨4, h4A, by decide⟩)
        | 0 | 1 | 3 | 4 => exact absurd hl (by decide)
private lemma evalSubTNK_fuseTensor02_notMem {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e))
    (A : Finset (Fin 5)) (hCo : (0 : Fin 5) ∈ A ↔ (2 : Fin 5) ∈ A)
    (h0A : (0 : Fin 5) ∉ A)
    (x : LegAssign Dom (boundaryLegs theta222Inc A)) :
    evalSubTNK theta222Inc T A (boundaryLegs theta222Inc A) x =
      evalSubTNK theta122Inc (fuseTensor02 T) (A.image fuseSite02)
        (boundaryLegs theta122Inc (A.image fuseSite02))
        (fun l' => x ⟨legMap02 l'.val, by
          rw [fuse02_boundary hCo]; exact Finset.mem_map.mpr ⟨l'.val, l'.2, rfl⟩⟩) := by
  have hm := fuse02_mem_iff hCo
  let O := boundaryLegs theta222Inc A
  let O' := boundaryLegs theta122Inc (A.image fuseSite02)
  have hOeq : O = O'.map ⟨legMap02, legMap02_injective⟩ := fuse02_boundary hCo
  let x' : LegAssign (fun l' => Dom (legMap02 l')) O' :=
    fun l' => x ⟨legMap02 l'.val, by rw [fuse02_boundary hCo]; exact Finset.mem_map.mpr ⟨l'.val, l'.2, rfl⟩⟩
  have hOiff : ∀ l' : Fin 5, legMap02 l' ∈ O ↔ l' ∈ O' := by
    intro l'; rw [hOeq]; simp
  have hBiIff := fuse02_biUnion_iff hCo
  · -- Neither `0` nor `2` in `A`: wire `0` does not touch `A`!
    have h2NotA : (2 : Fin 5) ∉ A := fun h => h0A (hCo.mpr h)
    have h0NotBi : (0 : Fin 6) ∉ A.biUnion theta222Inc := by
      intro h; rcases Finset.mem_biUnion.mp h with ⟨e, he, hl⟩
      fin_cases e <;> simp [theta222Inc] at hl
      · exact h0A he
      · exact h2NotA he
    let W := A.biUnion theta222Inc \ O
    let W' := (A.image fuseSite02).biUnion theta122Inc \ O'
    let eW : LegAssign (fun l' => Dom (legMap02 l')) W' ≃ LegAssign Dom W :=
      { toFun := fun w' l =>
          match l with
          | ⟨0, hl⟩ => absurd (Finset.mem_sdiff.mp hl).1 h0NotBi
          | ⟨1, hl⟩ => w' ⟨1, Finset.mem_sdiff.mpr ⟨(hBiIff 1).mp (Finset.mem_sdiff.mp hl).1,
              fun h => (Finset.mem_sdiff.mp hl).2 ((hOiff 1).mpr h)⟩⟩
          | ⟨2, hl⟩ => w' ⟨2, Finset.mem_sdiff.mpr ⟨(hBiIff 2).mp (Finset.mem_sdiff.mp hl).1,
              fun h => (Finset.mem_sdiff.mp hl).2 ((hOiff 2).mpr h)⟩⟩
          | ⟨3, hl⟩ => w' ⟨0, Finset.mem_sdiff.mpr ⟨(hBiIff 0).mp (Finset.mem_sdiff.mp hl).1,
              fun h => (Finset.mem_sdiff.mp hl).2 ((hOiff 0).mpr h)⟩⟩
          | ⟨4, hl⟩ => w' ⟨3, Finset.mem_sdiff.mpr ⟨(hBiIff 3).mp (Finset.mem_sdiff.mp hl).1,
              fun h => (Finset.mem_sdiff.mp hl).2 ((hOiff 3).mpr h)⟩⟩
          | ⟨5, hl⟩ => w' ⟨4, Finset.mem_sdiff.mpr ⟨(hBiIff 4).mp (Finset.mem_sdiff.mp hl).1,
              fun h => (Finset.mem_sdiff.mp hl).2 ((hOiff 4).mpr h)⟩⟩
        invFun := fun w l' =>
          w ⟨legMap02 l'.val, Finset.mem_sdiff.mpr
            ⟨(hBiIff l'.val).mpr (Finset.mem_sdiff.mp l'.2).1,
             fun h => (Finset.mem_sdiff.mp l'.2).2 ((hOiff l'.val).mp h)⟩⟩
        left_inv := fun w' => by funext ⟨l', hl'⟩; fin_cases l' <;> rfl
        right_inv := fun w => by
          funext ⟨l, hl⟩; fin_cases l
          · exact absurd (Finset.mem_sdiff.mp hl).1 h0NotBi
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl }
    let eFac : ↥(A.image fuseSite02) ≃ ↥A :=
      { toFun := fun e' =>
          match e' with
          | ⟨0, h⟩ => absurd (hm.1.mp h) h0A
          | ⟨1, h⟩ => ⟨1, hm.2.1.mp h⟩
          | ⟨2, h⟩ => ⟨3, hm.2.2.1.mp h⟩
          | ⟨3, h⟩ => ⟨4, hm.2.2.2.mp h⟩
        invFun := fun e =>
          match e with
          | ⟨0, h⟩ => absurd h h0A
          | ⟨2, h⟩ => absurd h h2NotA
          | ⟨1, h⟩ => ⟨1, hm.2.1.mpr h⟩
          | ⟨3, h⟩ => ⟨2, hm.2.2.1.mpr h⟩
          | ⟨4, h⟩ => ⟨3, hm.2.2.2.mpr h⟩
        left_inv := fun ⟨e', he'⟩ => by
          fin_cases e'
          · exact absurd (hm.1.mp he') h0A
          · rfl
          · rfl
          · rfl
        right_inv := fun ⟨e, he⟩ => by
          fin_cases e
          · exact absurd he h0A
          · rfl
          · exact absurd he h2NotA
          · rfl
          · rfl }
    unfold evalSubTNK
    rw [← Equiv.sum_comp eW]
    apply Finset.sum_congr rfl; intro w' _
    rw [← Equiv.prod_comp eFac]
    have hLegEq : ∀ (l' : Fin 5) (hBi : legMap02 l' ∈ A.biUnion theta222Inc),
        (if h : legMap02 l' ∈ boundaryLegs theta222Inc A then x ⟨legMap02 l', h⟩
         else eW w' ⟨legMap02 l', Finset.mem_sdiff.mpr ⟨hBi, h⟩⟩) =
        ((if h' : l' ∈ boundaryLegs theta122Inc (A.image fuseSite02) then x' ⟨l', h'⟩
          else w' ⟨l', Finset.mem_sdiff.mpr ⟨(hBiIff l').mp hBi, h'⟩⟩) : Dom (legMap02 l')) := by
      intro l' hBi
      by_cases hb : legMap02 l' ∈ boundaryLegs theta222Inc A
      · have hb' : l' ∈ boundaryLegs theta122Inc (A.image fuseSite02) := (hOiff l').mp hb
        simp only [hb, hb', ↓reduceDIte, x']
      · have hb' : l' ∉ boundaryLegs theta122Inc (A.image fuseSite02) := fun h => hb ((hOiff l').mpr h)
        simp only [hb, hb', ↓reduceDIte]
        match l' with
        | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
    apply Finset.prod_congr rfl; intro ⟨e', he'⟩ _
    dsimp only [eFac, Equiv.coe_fn_mk]
    match e' with
    | 0 => exact absurd (hm.1.mp he') h0A
    | 1 =>
      have h1A : (1 : Fin 5) ∈ A := hm.2.1.mp he'
      apply congrArg (T 1); funext ⟨l, hl⟩; dsimp only at hl
      match l with
      | 3 => exact hLegEq 0 (Finset.mem_biUnion.mpr ⟨1, h1A, by decide⟩)
      | 4 => exact hLegEq 3 (Finset.mem_biUnion.mpr ⟨1, h1A, by decide⟩)
      | 5 => exact hLegEq 4 (Finset.mem_biUnion.mpr ⟨1, h1A, by decide⟩)
      | 0 | 1 | 2 => exact absurd hl (by decide)
    | 2 =>
      have h3A : (3 : Fin 5) ∈ A := hm.2.2.1.mp he'
      apply congrArg (T 3); funext ⟨l, hl⟩; dsimp only at hl
      match l with
      | 1 => exact hLegEq 1 (Finset.mem_biUnion.mpr ⟨3, h3A, by decide⟩)
      | 4 => exact hLegEq 3 (Finset.mem_biUnion.mpr ⟨3, h3A, by decide⟩)
      | 0 | 2 | 3 | 5 => exact absurd hl (by decide)
    | 3 =>
      have h4A : (4 : Fin 5) ∈ A := hm.2.2.2.mp he'
      apply congrArg (T 4); funext ⟨l, hl⟩; dsimp only at hl
      match l with
      | 2 => exact hLegEq 2 (Finset.mem_biUnion.mpr ⟨4, h4A, by decide⟩)
      | 5 => exact hLegEq 4 (Finset.mem_biUnion.mpr ⟨4, h4A, by decide⟩)
      | 0 | 1 | 3 | 4 => exact absurd hl (by decide)

/-- Exact contraction preservation under `fuseTensor02` for any subset `A` with `0 ∈ A ↔ 2 ∈ A`. -/
lemma evalSubTNK_fuseTensor02 {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e))
    (A : Finset (Fin 5)) (hCo : (0 : Fin 5) ∈ A ↔ (2 : Fin 5) ∈ A)
    (x : LegAssign Dom (boundaryLegs theta222Inc A)) :
    evalSubTNK theta222Inc T A (boundaryLegs theta222Inc A) x =
      evalSubTNK theta122Inc (fuseTensor02 T) (A.image fuseSite02)
        (boundaryLegs theta122Inc (A.image fuseSite02))
        (fun l' => x ⟨legMap02 l'.val, by
          rw [fuse02_boundary hCo]; exact Finset.mem_map.mpr ⟨l'.val, l'.2, rfl⟩⟩) := by
  by_cases h0A : (0 : Fin 5) ∈ A
  · exact evalSubTNK_fuseTensor02_mem T A hCo h0A x
  · exact evalSubTNK_fuseTensor02_notMem T A hCo h0A x

/-- **HEADLINE THEOREM 2C (`theta_fusedHub_twinLE_iff`):**
Over **ANY** field `K` and for every `d ≥ 1` (in fact every `d : ℕ`), if hub `0` and midpoint `2`
always co-occur in `P`, then separating twins of wire dimension `≤ d` on `Θ(2,2,2)` are equivalent
to separating twins of wire dimension `≤ d` on the contracted `Θ(1,2,2)`! -/
theorem theta_fusedHub_twinLE_iff {K : Type} [Field K]
    {P : Finset (Finset (Fin 5))} (hCo : AlwaysCoOccur P 0 2) {d : ℕ} (_hd : 1 ≤ d) :
    TwinLE K theta222Inc P d ↔ TwinLE K theta122Inc (contractTheta02 P) d := by
  have hUnivImg : (Finset.univ : Finset (Fin 5)).image fuseSite02 = Finset.univ := by decide
  have hFullFuse : ∀ {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
      (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)),
      evalFullTNK theta222Inc T ∅ emptyLegAssign =
        evalFullTNK theta122Inc (fuseTensor02 T) ∅ emptyLegAssign := by
    intro Dom _ T
    have hB1 : (∅ : Finset (Fin 6)) = boundaryLegs theta222Inc Finset.univ :=
      (boundaryLegs_univ _).symm
    have hB2 : boundaryLegs theta122Inc ((Finset.univ : Finset (Fin 5)).image fuseSite02) = ∅ := by
      rw [hUnivImg]; exact boundaryLegs_univ _
    unfold evalFullTNK
    rw [evalSubTNK_congr_set theta222Inc T rfl hB1 emptyLegAssign,
        evalSubTNK_fuseTensor02 T Finset.univ (by simp),
        evalSubTNK_congr_set theta122Inc (fuseTensor02 T) hUnivImg hB2]
    exact congrArg _ (legAssign_empty_eq _)
  constructor
  · -- `→`: fuse sites `0` and `2` via `fuseTensor02`.
    rintro ⟨Dom, _, _, hCard, T₁, T₂, hPrem, hSep⟩
    refine ⟨fun l' => Dom (legMap02 l'), fun l' => inferInstance, fun l' => inferInstance,
      fun l' => hCard (legMap02 l'), fuseTensor02 T₁, fuseTensor02 T₂, ?_, ?_⟩
    · intro B hB
      rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
      funext x'
      let xFull : LegAssign Dom (boundaryLegs theta222Inc A) := fun l =>
        match l with
        | ⟨0, h⟩ => False.elim (by
            rw [fuse02_boundary (hCo A hA)] at h
            rcases Finset.mem_map.mp h with ⟨l', _, hEq⟩
            match l' with
            | 0 | 1 | 2 | 3 | 4 => exact absurd hEq (by decide))
        | ⟨1, h⟩ => x' ⟨1, by
            rw [fuse02_boundary (hCo A hA), Finset.mem_map] at h
            rcases h with ⟨l', hl', hEq⟩
            have hEq' : legMap02 l' = legMap02 1 := hEq
            exact (legMap02_injective hEq') ▸ hl'⟩
        | ⟨2, h⟩ => x' ⟨2, by
            rw [fuse02_boundary (hCo A hA), Finset.mem_map] at h
            rcases h with ⟨l', hl', hEq⟩
            have hEq' : legMap02 l' = legMap02 2 := hEq
            exact (legMap02_injective hEq') ▸ hl'⟩
        | ⟨3, h⟩ => x' ⟨0, by
            rw [fuse02_boundary (hCo A hA), Finset.mem_map] at h
            rcases h with ⟨l', hl', hEq⟩
            have hEq' : legMap02 l' = legMap02 0 := hEq
            exact (legMap02_injective hEq') ▸ hl'⟩
        | ⟨4, h⟩ => x' ⟨3, by
            rw [fuse02_boundary (hCo A hA), Finset.mem_map] at h
            rcases h with ⟨l', hl', hEq⟩
            have hEq' : legMap02 l' = legMap02 3 := hEq
            exact (legMap02_injective hEq') ▸ hl'⟩
        | ⟨5, h⟩ => x' ⟨4, by
            rw [fuse02_boundary (hCo A hA), Finset.mem_map] at h
            rcases h with ⟨l', hl', hEq⟩
            have hEq' : legMap02 l' = legMap02 4 := hEq
            exact (legMap02_injective hEq') ▸ hl'⟩
      have h1 := evalSubTNK_fuseTensor02 T₁ A (hCo A hA) xFull
      have h2 := evalSubTNK_fuseTensor02 T₂ A (hCo A hA) xFull
      have hxEq : (fun l' : ↥(boundaryLegs theta122Inc (A.image fuseSite02)) =>
          xFull ⟨legMap02 l'.val, by
            rw [fuse02_boundary (hCo A hA)]; exact Finset.mem_map.mpr ⟨l'.val, l'.2, rfl⟩⟩) = x' := by
        funext ⟨l', hl'⟩; fin_cases l' <;> rfl
      rw [hxEq] at h1 h2
      rw [← h1, ← h2, hPrem A hA]
    · rw [hnTensorK_empty_ne_iff] at hSep ⊢
      rw [← hFullFuse T₁, ← hFullFuse T₂]
      exact hSep
  · -- `←`: split site `0` using `T'` at hub `0` and an identity matrix at midpoint `2`!
    rintro ⟨Dom', _, _, hCard', T₁', T₂', hPrem', hSep'⟩
    let liftLeg : Fin 6 → Fin 5
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 3 | 5 => 4
    let Dom : Fin 6 → Type := fun l => Dom' (liftLeg l)
    let splitT (T' : ∀ e' : Fin 4, HNTensorK K Dom' (theta122Inc e')) :
        ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)
      | 0 => fun x => T' 0 (fun l' =>
          match l' with
          | ⟨0, _⟩ => x ⟨0, by decide⟩
          | ⟨1, _⟩ => x ⟨1, by decide⟩
          | ⟨2, _⟩ => x ⟨2, by decide⟩
          | ⟨3, h⟩ => absurd h (by decide)
          | ⟨4, h⟩ => absurd h (by decide))
      | 1 => fun x => T' 1 (fun l' =>
          match l' with
          | ⟨0, _⟩ => x ⟨3, by decide⟩
          | ⟨1, h⟩ => absurd h (by decide)
          | ⟨2, h⟩ => absurd h (by decide)
          | ⟨3, _⟩ => x ⟨4, by decide⟩
          | ⟨4, _⟩ => x ⟨5, by decide⟩)
      | 2 => fun x => if (x ⟨0, by decide⟩ : Dom' 0) = (x ⟨3, by decide⟩ : Dom' 0) then 1 else 0
      | 3 => fun x => T' 2 (fun l' =>
          match l' with
          | ⟨0, h⟩ => absurd h (by decide)
          | ⟨1, _⟩ => x ⟨1, by decide⟩
          | ⟨2, h⟩ => absurd h (by decide)
          | ⟨3, _⟩ => x ⟨4, by decide⟩
          | ⟨4, h⟩ => absurd h (by decide))
      | 4 => fun x => T' 3 (fun l' =>
          match l' with
          | ⟨0, h⟩ => absurd h (by decide)
          | ⟨1, h⟩ => absurd h (by decide)
          | ⟨2, _⟩ => x ⟨2, by decide⟩
          | ⟨3, h⟩ => absurd h (by decide)
          | ⟨4, _⟩ => x ⟨5, by decide⟩)
    let eDom : ∀ l' : Fin 5, Dom (legMap02 l') ≃ Dom' l'
      | 0 => Equiv.refl (Dom' 0)
      | 1 => Equiv.refl (Dom' 1)
      | 2 => Equiv.refl (Dom' 2)
      | 3 => Equiv.refl (Dom' 3)
      | 4 => Equiv.refl (Dom' 4)
    have hFuseSplit : ∀ (T' : ∀ e' : Fin 4, HNTensorK K Dom' (theta122Inc e')),
        fuseTensor02 (splitT T') = fun e' y => T' e' (fun l' => eDom l'.val (y l')) := by
      intro T'
      funext e' x
      match e' with
      | 0 =>
        let y0 : Dom' 0 := x ⟨0, by decide⟩
        let y1 : Dom' 1 := x ⟨1, by decide⟩
        let y2 : Dom' 2 := x ⟨2, by decide⟩
        have hLhs : fuseTensor02 (splitT T') 0 x =
            ∑ w0 : Dom' 0,
              T' 0 (fun l' =>
                match l' with
                | ⟨0, _⟩ => w0
                | ⟨1, _⟩ => y1
                | ⟨2, _⟩ => y2
                | ⟨3, h⟩ => absurd h (by decide)
                | ⟨4, h⟩ => absurd h (by decide)) *
              (if w0 = y0 then 1 else 0) := rfl
        rw [hLhs, Finset.sum_eq_single y0]
        · simp only [↓reduceIte, mul_one]
          apply congrArg (T' 0); funext ⟨l', hl'⟩
          match l' with
          | 0 | 1 | 2 => rfl
          | 3 | 4 => exact absurd hl' (by decide)
        · intro w0 _ hne; simp only [hne, ↓reduceIte, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      | 1 =>
        apply congrArg (T' 1); funext ⟨l', hl'⟩
        match l' with
        | 0 | 3 | 4 => rfl
        | 1 | 2 => exact absurd hl' (by decide)
      | 2 =>
        apply congrArg (T' 2); funext ⟨l', hl'⟩
        match l' with
        | 1 | 3 => rfl
        | 0 | 2 | 4 => exact absurd hl' (by decide)
      | 3 =>
        apply congrArg (T' 3); funext ⟨l', hl'⟩
        match l' with
        | 2 | 4 => rfl
        | 0 | 1 | 3 => exact absurd hl' (by decide)
    refine ⟨Dom, fun l => inferInstance, fun l => inferInstance,
      fun l => hCard' (liftLeg l), splitT T₁', splitT T₂', ?_, ?_⟩
    · intro A hA; funext x
      rw [evalSubTNK_fuseTensor02 (splitT T₁') A (hCo A hA) x,
          evalSubTNK_fuseTensor02 (splitT T₂') A (hCo A hA) x,
          hFuseSplit T₁', hFuseSplit T₂',
          evalSubTNK_domEquiv theta122Inc eDom T₁',
          evalSubTNK_domEquiv theta122Inc eDom T₂']
      exact congrFun (hPrem' (A.image fuseSite02) (Finset.mem_image.mpr ⟨A, hA, rfl⟩)) _
    · rw [hnTensorK_empty_ne_iff] at hSep' ⊢
      rw [hFullFuse (splitT T₁'), hFullFuse (splitT T₂'),
          hFuseSplit T₁', hFuseSplit T₂']
      unfold evalFullTNK
      rw [evalSubTNK_domEquiv theta122Inc eDom T₁',
          evalSubTNK_domEquiv theta122Inc eDom T₂']
      have hx : (fun l' : ↥(∅ : Finset (Fin 5)) =>
          eDom l'.val (emptyLegAssign (Dom := fun l' => Dom (legMap02 l')) l')) = emptyLegAssign :=
        legAssign_empty_eq _
      rw [hx]
      exact hSep'

/-- Site involution swapping arm `a` with arm `0` on `theta222Inc`. -/
def thetaArmSwapSite (a : Fin 3) : Fin 5 ≃ Fin 5 :=
  Equiv.swap (armSite 0) (armSite a)

/-- Leg involution swapping arm `a`'s wires with arm `0`'s wires on `theta222Inc`. -/
def thetaArmSwapLeg (a : Fin 3) : Fin 6 ≃ Fin 6 :=
  (Equiv.swap (armLeftLeg 0) (armLeftLeg a)).trans (Equiv.swap (armRightLeg 0) (armRightLeg a))

/-- Automorphism of `theta222Inc` sending hub `h : Fin 2` to `0` and midpoint `armSite a` to `2`. -/
def thetaAlignSite (h : Fin 2) (a : Fin 3) : Fin 5 ≃ Fin 5 :=
  (if h = 0 then Equiv.refl (Fin 5) else thetaSwapSite).trans (thetaArmSwapSite a)

def thetaAlignLeg (h : Fin 2) (a : Fin 3) : Fin 6 ≃ Fin 6 :=
  (if h = 0 then Equiv.refl (Fin 6) else thetaSwapLeg).trans (thetaArmSwapLeg a)

/-- Contraction of `P` on `theta222Inc` fusing hub `h : Fin 2` with midpoint `armSite a`. -/
def contractThetaPair (h : Fin 2) (a : Fin 3) (P : Finset (Finset (Fin 5))) :
    Finset (Finset (Fin 4)) :=
  contractTheta02 (P.image (fun A => A.map (thetaAlignSite h a).toEmbedding))

private lemma thetaAlignSite_hub (h : Fin 2) (a : Fin 3) :
    thetaAlignSite h a ⟨h.val, by omega⟩ = 0 := by
  fin_cases h <;> fin_cases a <;> decide

private lemma thetaAlignSite_arm (h : Fin 2) (a : Fin 3) :
    thetaAlignSite h a (armSite a) = 2 := by
  fin_cases h <;> fin_cases a <;> decide

/-- **General 6-Pair Co-Occurring Hub-Midpoint Fusion (`theta_fusedHub_anyPair_twinLE_iff`):**
For ANY hub `h ∈ {0, 1}` and ANY midpoint `armSite a ∈ {2, 3, 4}` that always co-occur in `P`,
`TwinLE K theta222Inc P d ↔ TwinLE K theta122Inc (contractThetaPair h a P) d` for every `d ≥ 1`! -/
theorem theta_fusedHub_anyPair_twinLE_iff {K : Type} [Field K]
    (h : Fin 2) (a : Fin 3)
    {P : Finset (Finset (Fin 5))}
    (hCo : AlwaysCoOccur P ⟨h.val, by omega⟩ (armSite a)) {d : ℕ} (hd : 1 ≤ d) :
    TwinLE K theta222Inc P d ↔ TwinLE K theta122Inc (contractThetaPair h a P) d := by
  let P' : Finset (Finset (Fin 5)) := P.image (fun A => A.map (thetaAlignSite h a).toEmbedding)
  have hInc : ∀ e : Fin 5,
      (theta222Inc e).map (thetaAlignLeg h a).toEmbedding = theta222Inc (thetaAlignSite h a e) := by
    intro e; fin_cases h <;> fin_cases a <;> fin_cases e <;> decide
  have hIncSymm : ∀ e : Fin 5,
      (theta222Inc e).map (thetaAlignLeg h a).symm.toEmbedding =
        theta222Inc ((thetaAlignSite h a).symm e) := by
    intro e; fin_cases h <;> fin_cases a <;> fin_cases e <;> decide
  have hMapH : thetaAlignSite h a ⟨h.val, by omega⟩ = 0 := thetaAlignSite_hub h a
  have hMapA : thetaAlignSite h a (armSite a) = 2 := thetaAlignSite_arm h a
  have hCo' : AlwaysCoOccur P' 0 2 := by
    intro B hB
    rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨e, heA, heEq⟩
      have heH : e = ⟨h.val, by omega⟩ := (thetaAlignSite h a).injective (heEq.trans hMapH.symm)
      exact ⟨armSite a, (hCo A hA).mp (heH ▸ heA), hMapA⟩
    · rintro ⟨e, heA, heEq⟩
      have heM : e = armSite a := (thetaAlignSite h a).injective (heEq.trans hMapA.symm)
      exact ⟨⟨h.val, by omega⟩, (hCo A hA).mpr (heM ▸ heA), hMapH⟩
  have hPBack : P = P'.image (fun A => A.map (thetaAlignSite h a).symm.toEmbedding) := by
    ext A; simp only [P', Finset.mem_image]
    constructor
    · intro hA
      refine ⟨A.map (thetaAlignSite h a).toEmbedding, ⟨A, hA, rfl⟩, ?_⟩
      ext e; simp
    · rintro ⟨_, ⟨A₁, hA₁, rfl⟩, rfl⟩
      convert hA₁ using 1; ext e; simp
  constructor
  · intro hTwin
    exact (theta_fusedHub_twinLE_iff hCo' hd).mp
      (twinLE_of_graphIso (thetaAlignSite h a) (thetaAlignLeg h a) hInc rfl hTwin)
  · intro hTwin
    exact twinLE_of_graphIso (thetaAlignSite h a).symm (thetaAlignLeg h a).symm hIncSymm hPBack
      ((theta_fusedHub_twinLE_iff hCo' hd).mpr hTwin)

end ThetaPairedAndFused

/-! ==========================================================================
## Part 3 — Two-Hub Linearization & Exact Pairwise-Intersection Criterion for Universal Tag Codes
========================================================================== -/

section ThetaTagCodes

/-- General `m`-arm length-two theta hypergraph `Θ(2, ..., 2)`:
sites `0` (source hub), `1` (sink hub), and `i + 2` (midpoint of arm `i : Fin m`);
legs `(i, false)` (source-to-midpoint) and `(i, true)` (sink-to-midpoint). -/
def thetaMArmInc (m : ℕ) (e : Fin (m + 2)) : Finset (Fin m × Bool) :=
  if _h0 : e.val = 0 then Finset.univ.image (fun i : Fin m => (i, false))
  else if _h1 : e.val = 1 then Finset.univ.image (fun i : Fin m => (i, true))
  else
    let i : Fin m := ⟨e.val - 2, by have := e.isLt; omega⟩
    {(i, false), (i, true)}

/-- Midpoint site of arm `i : Fin m` in `thetaMArmInc m`. -/
def mArmSite {m : ℕ} (i : Fin m) : Fin (m + 2) := ⟨i.val + 2, by omega⟩

/-- Partial contraction of two `m`-arm tag tensors `f, g` over contracted arm subset `U`,
leaving open boundary indices `α, β` on `Finset.univ \ U`. -/
def tagPartialContract {K : Type} [Field K] {m : ℕ} {Tag : Fin m → Type} [∀ i, Fintype (Tag i)]
    (f g : (∀ i : Fin m, Tag i) → K) (U : Finset (Fin m))
    (α β : LegAssign Tag (Finset.univ \ U)) : K :=
  ∑ w : LegAssign Tag U,
    f (fun i => if h : i ∈ U then w ⟨i, h⟩ else α ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) *
    g (fun i => if h : i ∈ U then w ⟨i, h⟩ else β ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩)

/-- Full contraction of two `m`-arm tag tensors `f, g`. -/
def fullTagContract {K : Type} [Field K] {m : ℕ} {Tag : Fin m → Type} [∀ i, Fintype (Tag i)]
    (f g : (∀ i : Fin m, Tag i) → K) : K :=
  ∑ τ : (∀ i : Fin m, Tag i), f τ * g τ

/-- A rank-`k` universal tag code over `K` on `m` arms for authorized contracted arm masks `masks`. -/
structure UniversalTagCode (K : Type) [Field K] (m k : ℕ) (masks : Finset (Finset (Fin m))) where
  Tag : Fin m → Type
  instFin : ∀ i, Fintype (Tag i)
  instDec : ∀ i, DecidableEq (Tag i)
  x : Fin k → (∀ i : Fin m, Tag i) → K
  y : Fin k → (∀ i : Fin m, Tag i) → K
  offDiag_zero : ∀ U ∈ masks, ∀ t u : Fin k, t ≠ u →
    ∀ α β : LegAssign Tag (Finset.univ \ U),
      tagPartialContract (x t) (y u) U α β = 0
  diag_const : ∀ U ∈ masks, ∀ t₁ t₂ : Fin k,
    ∀ α β : LegAssign Tag (Finset.univ \ U),
      tagPartialContract (x t₁) (y t₁) U α β = tagPartialContract (x t₂) (y t₂) U α β
  full_offDiag_zero : ∀ t u : Fin k, t ≠ u → fullTagContract (x t) (y u) = 0
  full_diag_const : ∃ c : K, c ≠ 0 ∧ ∀ t : Fin k, fullTagContract (x t) (y t) = c

attribute [instance] UniversalTagCode.instFin UniversalTagCode.instDec

/-- **HEADLINE THEOREM 3A (`no_disjoint_contraction_code`):**
Over **ANY** field `K` (in particular every characteristic-0 field), if `k ≥ 2` and `masks`
contains two disjoint arm masks `U, V`, then NO `UniversalTagCode K m k masks` exists!
Proof via matrix flattening `X_t Y_u = δ_{tu} P`, `Y_u X_t = δ_{tu} Q ⇒ P² = 0 ⇒ tr(P) = 0`
(calling Module #126's `matrix_trace_eq_zero_of_sq_eq_zero`), contradicting nonzero full diagonal
contraction! -/
theorem no_disjoint_contraction_code {K : Type} [Field K] {m k : ℕ}
    {masks : Finset (Finset (Fin m))} {U V : Finset (Fin m)}
    (hU : U ∈ masks) (hV : V ∈ masks) (hDisj : Disjoint U V) (hk : 2 ≤ k) :
    IsEmpty (UniversalTagCode K m k masks) := by
  refine ⟨fun C => ?_⟩
  let A : Finset (Fin m) := U
  let B : Finset (Fin m) := Finset.univ \ U
  let combine (α : LegAssign C.Tag A) (β : LegAssign C.Tag B) : ∀ i : Fin m, C.Tag i :=
    fun i => if h : i ∈ A then α ⟨i, h⟩ else β ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩
  let X (t : Fin k) : Matrix (LegAssign C.Tag B) (LegAssign C.Tag A) K :=
    Matrix.of fun β α => C.x t (combine α β)
  let Y (u : Fin k) : Matrix (LegAssign C.Tag A) (LegAssign C.Tag B) K :=
    Matrix.of fun α β => C.y u (combine α β)
  have hXY : ∀ t u : Fin k, ∀ β₁ β₂ : LegAssign C.Tag B,
      (X t * Y u) β₁ β₂ = tagPartialContract (C.x t) (C.y u) U β₁ β₂ := by
    intro t u β₁ β₂
    simp only [Matrix.mul_apply, X, Y, Matrix.of_apply, tagPartialContract, combine, A]
  have hXY_diag : ∀ t₁ t₂ : Fin k, X t₁ * Y t₁ = X t₂ * Y t₂ := by
    intro t₁ t₂; ext β₁ β₂
    rw [hXY, hXY, C.diag_const U hU t₁ t₂ β₁ β₂]
  -- Since `V ⊆ B`, `Y u * X t` sums `tagPartialContract _ _ V` over the extra legs `B \ V`!
  have hVsubB : V ⊆ B := fun i hi =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, Finset.disjoint_right.mp hDisj hi⟩
  have hYX_off : ∀ t u : Fin k, t ≠ u → Y u * X t = 0 := by
    intro t u htu
    ext α₁ α₂
    simp only [Matrix.mul_apply, Y, X, Matrix.of_apply, Matrix.zero_apply]
    let eB : (LegAssign C.Tag (B \ V) × LegAssign C.Tag V) ≃ LegAssign C.Tag B :=
      { toFun := fun ⟨wE, wV⟩ i =>
          if h : i.val ∈ V then wV ⟨i.val, h⟩
          else wE ⟨i.val, Finset.mem_sdiff.mpr ⟨i.2, h⟩⟩
        invFun := fun β =>
          (fun i => β ⟨i.val, (Finset.mem_sdiff.mp i.2).1⟩,
           fun i => β ⟨i.val, hVsubB i.2⟩)
        left_inv := fun ⟨wE, wV⟩ => Prod.ext
          (funext fun i => by have hn : i.val ∉ V := (Finset.mem_sdiff.mp i.2).2; simp only [hn, ↓reduceDIte])
          (funext fun i => by simp only [i.2, ↓reduceDIte])
        right_inv := fun β => by funext i; by_cases h : i.val ∈ V <;> simp only [h, ↓reduceDIte] }
    rw [← Equiv.sum_comp eB, Fintype.sum_prod_type]
    apply Finset.sum_eq_zero; intro wE _
    let α₁' : LegAssign C.Tag (Finset.univ \ V) := fun i =>
      if h : i.val ∈ A then α₁ ⟨i.val, h⟩
      else wE ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i.val, h⟩, (Finset.mem_sdiff.mp i.2).2⟩⟩
    let α₂' : LegAssign C.Tag (Finset.univ \ V) := fun i =>
      if h : i.val ∈ A then α₂ ⟨i.val, h⟩
      else wE ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i.val, h⟩, (Finset.mem_sdiff.mp i.2).2⟩⟩
    have hEqSum :
        (∑ wV : LegAssign C.Tag V,
          C.y u (combine α₁ (eB (wE, wV))) * C.x t (combine α₂ (eB (wE, wV)))) =
        tagPartialContract (C.x t) (C.y u) V α₂' α₁' := by
      unfold tagPartialContract
      apply Finset.sum_congr rfl; intro wV _
      rw [mul_comm]
      congr 1
      · apply congrArg (C.x t); funext i
        by_cases hiV : i ∈ V
        · have hiNotA : i ∉ A := Finset.disjoint_right.mp hDisj hiV
          simp only [combine, hiNotA, hiV, ↓reduceDIte, eB, Equiv.coe_fn_mk]
        · by_cases hiA : i ∈ A
          · simp only [combine, hiA, hiV, ↓reduceDIte, α₂']
          · simp only [combine, hiA, hiV, ↓reduceDIte, eB, Equiv.coe_fn_mk, α₂']
      · apply congrArg (C.y u); funext i
        by_cases hiV : i ∈ V
        · have hiNotA : i ∉ A := Finset.disjoint_right.mp hDisj hiV
          simp only [combine, hiNotA, hiV, ↓reduceDIte, eB, Equiv.coe_fn_mk]
        · by_cases hiA : i ∈ A
          · simp only [combine, hiA, hiV, ↓reduceDIte, α₁']
          · simp only [combine, hiA, hiV, ↓reduceDIte, eB, Equiv.coe_fn_mk, α₁']
    rw [hEqSum, C.offDiag_zero V hV t u htu α₂' α₁']
  let t₀ : Fin k := ⟨0, by omega⟩
  let t₁ : Fin k := ⟨1, by omega⟩
  have hne : t₀ ≠ t₁ := by
    intro h; have hv := congrArg Fin.val h; dsimp only [t₀, t₁] at hv; omega
  let P : Matrix (LegAssign C.Tag B) (LegAssign C.Tag B) K := X t₀ * Y t₀
  have hP2 : P * P = 0 := by
    calc P * P = (X t₁ * Y t₁) * (X t₀ * Y t₀) := by
          dsimp only [P]; exact congrArg (· * (X t₀ * Y t₀)) (hXY_diag t₀ t₁)
      _ = X t₁ * (Y t₁ * X t₀) * Y t₀ := by simp only [Matrix.mul_assoc]
      _ = X t₁ * (0 : Matrix (LegAssign C.Tag A) (LegAssign C.Tag A) K) * Y t₀ := by rw [hYX_off t₀ t₁ hne]
      _ = 0 := by simp
  have hTr0 : P.trace = 0 := matrix_trace_eq_zero_of_sq_eq_zero P hP2
  have hTrFull : P.trace = fullTagContract (C.x t₀) (C.y t₀) := by
    let eAll : (LegAssign C.Tag B × LegAssign C.Tag A) ≃ (∀ i : Fin m, C.Tag i) :=
      { toFun := fun ⟨β, α⟩ => combine α β
        invFun := fun τ => (fun i => τ i.val, fun i => τ i.val)
        left_inv := fun ⟨β, α⟩ => Prod.ext
          (funext fun i => by have hn : i.val ∉ A := (Finset.mem_sdiff.mp i.2).2; simp only [combine, hn, ↓reduceDIte])
          (funext fun i => by simp only [combine, i.2, ↓reduceDIte])
        right_inv := fun τ => by funext i; by_cases h : i ∈ A <;> simp only [combine, h, ↓reduceDIte] }
    unfold Matrix.trace Matrix.diag fullTagContract
    rw [← Equiv.sum_comp eAll, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro β _
    simp only [P, Matrix.mul_apply, X, Y, Matrix.of_apply, eAll, Equiv.coe_fn_mk]
  rcases C.full_diag_const with ⟨c, hcNe, hcEq⟩
  rw [hTrFull, hcEq t₀] at hTr0
  exact hcNe hTr0

private def singleArmTag {m : ℕ} (i₀ : Fin m) (k : ℕ) (i : Fin m) : Type :=
  if i = i₀ then Fin k else PUnit

private instance instFintypeSingleArmTag {m : ℕ} (i₀ : Fin m) (k : ℕ) (i : Fin m) :
    Fintype (singleArmTag i₀ k i) :=
  if h : i = i₀ then
    Fintype.ofEquiv (Fin k) (Equiv.cast (by simp only [singleArmTag, h, ↓reduceIte] : Fin k = singleArmTag i₀ k i))
  else
    Fintype.ofEquiv PUnit (Equiv.cast (by simp only [singleArmTag, h, ↓reduceIte] : PUnit = singleArmTag i₀ k i))

private instance instDecEqSingleArmTag {m : ℕ} (i₀ : Fin m) (k : ℕ) (i : Fin m) :
    DecidableEq (singleArmTag i₀ k i) :=
  if h : i = i₀ then
    (Equiv.cast (by simp only [singleArmTag, h, ↓reduceIte] : singleArmTag i₀ k i = Fin k)).decidableEq
  else
    (Equiv.cast (by simp only [singleArmTag, h, ↓reduceIte] : singleArmTag i₀ k i = PUnit)).decidableEq

/-- **General `m`-Arm Additive `ZMod k` Share Code (`exists_shareCode_of_pairwiseIntersecting`):**
Over any characteristic-0 field `K`, for `1 ≤ k`, `1 ≤ m`, and any family `masks` of nonempty
pairwise-intersecting subsets of `Fin m`, there exists a `UniversalTagCode K m k masks`! -/
theorem exists_shareCode_of_pairwiseIntersecting {K : Type} [Field K] [CharZero K]
    {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (masks : Finset (Finset (Fin m)))
    (hNE : ∀ U ∈ masks, U.Nonempty)
    (hInt : ∀ U ∈ masks, ∀ V ∈ masks, (U ∩ V).Nonempty) :
    Nonempty (UniversalTagCode K m k masks) := by
  classical
  by_cases hEmpty : masks = ∅
  · subst hEmpty
    let i₀ : Fin m := ⟨0, by omega⟩
    let Tag : Fin m → Type := singleArmTag i₀ k
    have hTag0 : Tag i₀ = Fin k := by simp [Tag, singleArmTag]
    have hTagNe : ∀ i : Fin m, i ≠ i₀ → Tag i = PUnit := fun i h => by simp [Tag, singleArmTag, h]
    let toK (v : Tag i₀) : Fin k := cast hTag0 v
    let ofK (t : Fin k) : Tag i₀ := cast hTag0.symm t
    have hToOf : ∀ t : Fin k, toK (ofK t) = t := fun t => by simp [toK, ofK]
    have hOfTo : ∀ v : Tag i₀, ofK (toK v) = v := fun v => by simp [toK, ofK]
    refine ⟨{
      Tag := Tag
      instFin := fun _ => inferInstance
      instDec := fun _ => inferInstance
      x := fun t τ => if toK (τ i₀) = t then 1 else 0
      y := fun u τ => if toK (τ i₀) = u then 1 else 0
      offDiag_zero := fun U hU => False.elim (Finset.notMem_empty U hU)
      diag_const := fun U hU => False.elim (Finset.notMem_empty U hU)
      full_offDiag_zero := fun t u htu => by
        unfold fullTagContract
        apply Finset.sum_eq_zero; intro τ _
        by_cases h : toK (τ i₀) = t
        · simp only [h, htu, ↓reduceIte, mul_zero]
        · simp only [h, ↓reduceIte, zero_mul]
      full_diag_const := ⟨1, one_ne_zero, fun t => by
        unfold fullTagContract
        let τ₀ : ∀ i : Fin m, Tag i := fun i =>
          if h : i = i₀ then h ▸ ofK t
          else cast (hTagNe i h).symm PUnit.unit
        rw [Finset.sum_eq_single τ₀]
        · simp only [τ₀, ↓reduceDIte, hToOf, ↓reduceIte, mul_one]
        · intro τ _ hne
          have hNe0 : toK (τ i₀) ≠ t := by
            intro hEq; apply hne; funext i
            by_cases hi : i = i₀
            · subst hi; simp only [τ₀, ↓reduceDIte]; rw [← hOfTo (τ i₀), hEq]
            · simp only [τ₀, hi, ↓reduceDIte]
              have hSub : Subsingleton (Tag i) := by
                dsimp only [Tag, singleArmTag]; simp only [hi, ↓reduceIte]; infer_instance
              exact Subsingleton.elim _ _
          simp only [hNe0, ↓reduceIte, mul_zero]
        · intro h; exact absurd (Finset.mem_univ τ₀) h⟩
    }⟩
  · have hMasksNE : masks.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
    have : NeZero k := ⟨by omega⟩
    let Tag : Fin m → Type := fun i => {U : ↥masks // i ∈ U.val} → ZMod k
    let InCoset (t : Fin k) (τ : ∀ i : Fin m, Tag i) : Prop :=
      ∀ U : ↥masks, (∑ i : ↥U.val, τ i.val ⟨U, i.2⟩) = (t.val : ZMod k)
    let C0 : Finset (∀ i : Fin m, Tag i) := Finset.univ.filter (fun τ => InCoset 0 τ)
    have hC0Pos : 0 < C0.card := by
      refine Finset.card_pos.mpr ⟨fun _ _ => 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun U => by simp⟩⟩
    have hC0Ne : (C0.card : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hC0Pos)
    have hZModInj : ∀ t u : Fin k, (t.val : ZMod k) = (u.val : ZMod k) → t = u := by
      intro t u hEq
      have hv := congrArg ZMod.val hEq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt t.2, Nat.mod_eq_of_lt u.2] at hv
      exact Fin.ext hv
    -- Helper: for any subset `A` intersecting every `U ∈ masks`, construct a shift `e_t` supported on `A`.
    have hShiftVec : ∀ (A : Finset (Fin m)), (∀ U ∈ masks, (U ∩ A).Nonempty) → ∀ t : Fin k,
        ∃ e : (∀ i : Fin m, Tag i),
          (∀ i : Fin m, i ∉ A → e i = 0) ∧
          (∀ U : ↥masks, (∑ i : ↥U.val, e i.val ⟨U, i.2⟩) = (t.val : ZMod k)) := by
      intro A hMeet t
      let pick (U : ↥masks) : Fin m := (hMeet U.val U.2).choose
      have hPickU : ∀ U : ↥masks, pick U ∈ U.val := fun U =>
        (Finset.mem_inter.mp (hMeet U.val U.2).choose_spec).1
      have hPickA : ∀ U : ↥masks, pick U ∈ A := fun U =>
        (Finset.mem_inter.mp (hMeet U.val U.2).choose_spec).2
      let e : ∀ i : Fin m, Tag i := fun i s =>
        if i = pick s.val then (t.val : ZMod k) else 0
      refine ⟨e, ?_, ?_⟩
      · intro i hiNotA; funext s
        have hne : i ≠ pick s.val := fun h => hiNotA (h ▸ hPickA s.val)
        simp only [e, hne, ↓reduceIte]; rfl
      · intro U
        rw [Finset.sum_eq_single (⟨pick U, hPickU U⟩ : ↥U.val)]
        · simp only [e, ↓reduceIte]
        · intro i _ hne
          have hne' : i.val ≠ pick U := fun h => hne (Subtype.ext h)
          simp only [e, hne', ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
    refine ⟨{
      Tag := Tag
      instFin := fun _ => inferInstance
      instDec := fun _ => inferInstance
      x := fun t τ => if InCoset t τ then 1 else 0
      y := fun u τ => if InCoset u τ then (C0.card : K)⁻¹ else 0
      offDiag_zero := fun A hA t u htu α β => by
        unfold tagPartialContract
        apply Finset.sum_eq_zero; intro w _
        by_cases h1 : InCoset t (fun i => if h : i ∈ A then w ⟨i, h⟩ else α ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩)
        · have hNot2 : ¬ InCoset u (fun i => if h : i ∈ A then w ⟨i, h⟩ else β ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) := by
            intro h2
            have ht := h1 ⟨A, hA⟩
            have hu := h2 ⟨A, hA⟩
            have hEqL : ∀ (γ : LegAssign Tag (Finset.univ \ A)),
                (∑ i : ↥A, ((if h : i.val ∈ A then w ⟨i.val, h⟩
                    else γ ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i.val, h⟩⟩) : Tag i.val) ⟨⟨A, hA⟩, i.2⟩) =
                ∑ i : ↥A, w i ⟨⟨A, hA⟩, i.2⟩ :=
              fun γ => Finset.sum_congr rfl (fun i _ => by simp only [i.2, ↓reduceDIte])
            rw [hEqL α] at ht
            rw [hEqL β] at hu
            exact htu (hZModInj t u (ht.symm.trans hu))
          simp only [h1, hNot2, ↓reduceIte, mul_zero]
        · simp only [h1, ↓reduceIte, zero_mul]
      diag_const := fun A hA t₁ t₂ α β => by
        have hEqZero : ∀ t : Fin k,
            tagPartialContract (fun τ => if InCoset t τ then (1 : K) else 0)
              (fun τ => if InCoset t τ then (C0.card : K)⁻¹ else 0) A α β =
            tagPartialContract (fun τ => if InCoset 0 τ then (1 : K) else 0)
              (fun τ => if InCoset 0 τ then (C0.card : K)⁻¹ else 0) A α β := by
          intro t
          rcases hShiftVec A (fun U hU => hInt U hU A hA) t with ⟨e, heZero, heSum⟩
          let eW : LegAssign Tag A ≃ LegAssign Tag A :=
            { toFun := fun w i => w i - e i.val
              invFun := fun w i => w i + e i.val
              left_inv := fun w => by funext i; exact sub_add_cancel _ _
              right_inv := fun w => by funext i; exact add_sub_cancel_right _ _ }
          unfold tagPartialContract
          rw [← Equiv.sum_comp eW.symm]
          apply Finset.sum_congr rfl; intro w _
          have hCosIff : ∀ (γ : LegAssign Tag (Finset.univ \ A)),
              InCoset t (fun i => if h : i ∈ A then (eW.symm w) ⟨i, h⟩ else γ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) ↔
              InCoset 0 (fun i => if h : i ∈ A then w ⟨i, h⟩ else γ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) := by
            intro γ
            unfold InCoset
            apply forall_congr'; intro U
            have hTerm : ∀ i : ↥U.val,
                ((if h : i.val ∈ A then (eW.symm w) ⟨i.val, h⟩ else γ ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i.val, h⟩⟩) : Tag i.val) ⟨U, i.2⟩ =
                ((if h : i.val ∈ A then w ⟨i.val, h⟩ else γ ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i.val, h⟩⟩) : Tag i.val) ⟨U, i.2⟩ +
                  e i.val ⟨U, i.2⟩ := by
              intro i
              by_cases hi : i.val ∈ A
              · simp only [hi, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk]; rfl
              · simp only [hi, ↓reduceDIte, heZero i.val hi]; exact (add_zero _).symm
            simp_rw [hTerm, Finset.sum_add_distrib, heSum U]
            simp only [Fin.val_zero, Nat.cast_zero, add_eq_right]
          simp only [hCosIff α, hCosIff β]
        rw [hEqZero t₁, hEqZero t₂]
      full_offDiag_zero := fun t u htu => by
        unfold fullTagContract
        apply Finset.sum_eq_zero; intro τ _
        by_cases h1 : InCoset t τ
        · have h2 : ¬ InCoset u τ := by
            intro hu
            rcases hMasksNE with ⟨A, hA⟩
            exact htu (hZModInj t u ((h1 ⟨A, hA⟩).symm.trans (hu ⟨A, hA⟩)))
          simp only [h1, h2, ↓reduceIte, mul_zero]
        · simp only [h1, ↓reduceIte, zero_mul]
      full_diag_const := ⟨1, one_ne_zero, fun t => by
        rcases hShiftVec Finset.univ (fun U hU => by simpa using hNE U hU) t with ⟨e, _, heSum⟩
        let eAll : (∀ i : Fin m, Tag i) ≃ (∀ i : Fin m, Tag i) :=
          { toFun := fun τ i => τ i - e i
            invFun := fun τ i => τ i + e i
            left_inv := fun τ => by funext i; exact sub_add_cancel _ _
            right_inv := fun τ => by funext i; exact add_sub_cancel_right _ _ }
        unfold fullTagContract
        rw [← Equiv.sum_comp eAll.symm]
        have hCosIff : ∀ τ : (∀ i : Fin m, Tag i), InCoset t (eAll.symm τ) ↔ InCoset 0 τ := by
          intro τ; unfold InCoset
          apply forall_congr'; intro U
          have hSum : (∑ i : ↥U.val, (eAll.symm τ) i.val ⟨U, i.2⟩) =
              (∑ i : ↥U.val, τ i.val ⟨U, i.2⟩) + ∑ i : ↥U.val, e i.val ⟨U, i.2⟩ := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro i _; rfl
          rw [hSum, heSum U]
          simp only [Fin.val_zero, Nat.cast_zero, add_eq_right]
        simp_rw [hCosIff]
        have hTerm : ∀ τ : (∀ i : Fin m, Tag i),
            (if InCoset 0 τ then (1 : K) else 0) * (if InCoset 0 τ then (C0.card : K)⁻¹ else 0) =
              if τ ∈ C0 then (C0.card : K)⁻¹ else 0 := by
          intro τ
          by_cases h : InCoset 0 τ
          · have hm : τ ∈ C0 := Finset.mem_filter.mpr ⟨Finset.mem_univ τ, h⟩
            simp only [h, hm, ↓reduceIte, one_mul]
          · have hm : τ ∉ C0 := fun hc => h (Finset.mem_filter.mp hc).2
            simp only [h, hm, ↓reduceIte, mul_zero]
        simp_rw [hTerm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          mul_inv_cancel₀ hC0Ne]⟩
    }⟩

/-- **3-Arm Odd-Modulus Threshold Tag Code (`exists_ternaryThresholdCode`):**
Over any characteristic-0 field `K`, for `1 ≤ k` and any family `masks` of nonempty
pairwise-intersecting subsets of `Fin 3`, there exists a `UniversalTagCode K 3 k masks` whose
tag alphabet on EVERY arm has cardinality `≤ k + 1`! -/
theorem exists_ternaryThresholdCode {K : Type} [Field K] [CharZero K]
    {k : ℕ} (hk : 1 ≤ k) (masks : Finset (Finset (Fin 3)))
    (hNE : ∀ U ∈ masks, U.Nonempty)
    (hInt : ∀ U ∈ masks, ∀ V ∈ masks, (U ∩ V).Nonempty) :
    ∃ C : UniversalTagCode K 3 k masks, ∀ i : Fin 3, Fintype.card (C.Tag i) ≤ k + 1 := by
  classical
  by_cases hCommon : ∃ i₀ : Fin 3, ∀ U ∈ masks, i₀ ∈ U
  · -- Case 1: one fixed arm `i₀` belongs to every mask → tag size `k` on `i₀`, `1` elsewhere!
    rcases hCommon with ⟨i₀, hi₀⟩
    let Tag : Fin 3 → Type := singleArmTag i₀ k
    have hTag0 : Tag i₀ = Fin k := by simp [Tag, singleArmTag]
    have hTagNe : ∀ i : Fin 3, i ≠ i₀ → Tag i = PUnit := fun i h => by simp [Tag, singleArmTag, h]
    let toK (v : Tag i₀) : Fin k := cast hTag0 v
    let ofK (t : Fin k) : Tag i₀ := cast hTag0.symm t
    have hToOf : ∀ t : Fin k, toK (ofK t) = t := fun t => by simp [toK, ofK]
    have hOfTo : ∀ v : Tag i₀, ofK (toK v) = v := fun v => by simp [toK, ofK]
    have hSub : ∀ i : Fin 3, i ≠ i₀ → Subsingleton (Tag i) := fun i hi => by
      dsimp only [Tag, singleArmTag]; simp only [hi, ↓reduceIte]; infer_instance
    refine ⟨{
      Tag := Tag
      instFin := fun _ => inferInstance
      instDec := fun _ => inferInstance
      x := fun t τ => if toK (τ i₀) = t then 1 else 0
      y := fun u τ => if toK (τ i₀) = u then 1 else 0
      offDiag_zero := fun U hU t u htu α β => by
        unfold tagPartialContract
        have hiU : i₀ ∈ U := hi₀ U hU
        apply Finset.sum_eq_zero; intro w _
        simp only [hiU, ↓reduceDIte]
        by_cases h : toK (w ⟨i₀, hiU⟩) = t
        · simp only [h, htu, ↓reduceIte, mul_zero]
        · simp only [h, ↓reduceIte, zero_mul]
      diag_const := fun U hU t₁ t₂ α β => by
        have hiU : i₀ ∈ U := hi₀ U hU
        have hEval : ∀ t : Fin k,
            tagPartialContract (fun τ : (∀ i : Fin 3, Tag i) => if toK (τ i₀) = t then (1 : K) else 0)
              (fun τ => if toK (τ i₀) = t then (1 : K) else 0) U α β = 1 := by
          intro t
          unfold tagPartialContract
          let wStar : LegAssign Tag U := fun i =>
            if h : i.val = i₀ then h ▸ ofK t
            else cast (hTagNe i.val h).symm PUnit.unit
          rw [Finset.sum_eq_single wStar]
          · simp only [hiU, ↓reduceDIte, wStar, hToOf, ↓reduceIte, mul_one]
          · intro w _ hne
            have hne0 : toK (w ⟨i₀, hiU⟩) ≠ t := by
              intro hEq; apply hne; funext ⟨i, hi⟩
              by_cases h : i = i₀
              · subst i; simp only [wStar, ↓reduceDIte]; rw [← hOfTo (w ⟨i₀, hiU⟩), hEq]
              · have := hSub i h; exact Subsingleton.elim _ _
            simp only [hiU, ↓reduceDIte, hne0, ↓reduceIte, mul_zero]
          · intro h; exact absurd (Finset.mem_univ wStar) h
        rw [hEval t₁, hEval t₂]
      full_offDiag_zero := fun t u htu => by
        unfold fullTagContract
        apply Finset.sum_eq_zero; intro τ _
        by_cases h : toK (τ i₀) = t
        · simp only [h, htu, ↓reduceIte, mul_zero]
        · simp only [h, ↓reduceIte, zero_mul]
      full_diag_const := ⟨1, one_ne_zero, fun t => by
        unfold fullTagContract
        let τ₀ : ∀ i : Fin 3, Tag i := fun i =>
          if h : i = i₀ then h ▸ ofK t
          else cast (hTagNe i h).symm PUnit.unit
        rw [Finset.sum_eq_single τ₀]
        · simp only [τ₀, ↓reduceDIte, hToOf, ↓reduceIte, mul_one]
        · intro τ _ hne
          have hne0 : toK (τ i₀) ≠ t := by
            intro hEq; apply hne; funext i
            by_cases h : i = i₀
            · subst i; simp only [τ₀, ↓reduceDIte]; rw [← hOfTo (τ i₀), hEq]
            · have := hSub i h; exact Subsingleton.elim _ _
          simp only [hne0, ↓reduceIte, mul_zero]
        · intro h; exact absurd (Finset.mem_univ τ₀) h⟩
    }, fun i => by
      by_cases h : i = i₀
      · have hEq : Tag i = Fin k := by simp [Tag, singleArmTag, h]
        rw [Fintype.card_congr (Equiv.cast hEq), Fintype.card_fin]; omega
      · have hEq : Tag i = PUnit := by simp [Tag, singleArmTag, h]
        rw [Fintype.card_congr (Equiv.cast hEq), Fintype.card_punit]; omega⟩
  · -- Case 2: every mask in `masks` has cardinality `≥ 2` → odd-modulus ternary threshold code!
    push Not at hCommon
    have hCard2 : ∀ U ∈ masks, 2 ≤ U.card := by
      intro U hU
      by_contra hlt
      have h1 : U.card = 1 := by
        have hpos : 0 < U.card := Finset.card_pos.mpr (hNE U hU)
        omega
      rcases Finset.card_eq_one.mp h1 with ⟨i₀, rfl⟩
      rcases hCommon i₀ with ⟨V, hV, hi₀NotV⟩
      rcases hInt {i₀} hU V hV with ⟨j, hj⟩
      have hj1 : j = i₀ := Finset.mem_singleton.mp (Finset.mem_inter.mp hj).1
      exact hi₀NotV (hj1 ▸ (Finset.mem_inter.mp hj).2)
    let q : ℕ := if k % 2 = 1 then k else k + 1
    have hqOdd : q % 2 = 1 := by dsimp only [q]; split_ifs <;> omega
    have hqGeK : k ≤ q := by dsimp only [q]; split_ifs <;> omega
    have hqLe : q ≤ k + 1 := by dsimp only [q]; split_ifs <;> omega
    have hqPos : 0 < q := by omega
    have : NeZero q := ⟨Nat.ne_of_gt hqPos⟩
    have hqNeK : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hqPos)
    have hTwoInv : (2 : ZMod q) * (((q + 1) / 2 : ℕ) : ZMod q) = 1 := by
      rw [show (2 : ZMod q) = ((2 : ℕ) : ZMod q) by norm_num, ← Nat.cast_mul,
          show 2 * ((q + 1) / 2) = q + 1 by omega,
          Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
    have hMul2Zero : ∀ a : ZMod q, (2 : ZMod q) * a = 0 → a = 0 := by
      intro a ha
      calc a = 1 * a := (one_mul a).symm
        _ = ((((q + 1) / 2 : ℕ) : ZMod q) * 2) * a := by
              rw [mul_comm (((q + 1) / 2 : ℕ) : ZMod q) 2, hTwoInv]
        _ = (((q + 1) / 2 : ℕ) : ZMod q) * (2 * a) := mul_assoc _ _ _
        _ = 0 := by rw [ha, mul_zero]
    let triple (r : ZMod q) (t : Fin k) : Fin 3 → ZMod q :=
      fun i => r + (i.val : ZMod q) * (t.val : ZMod q)
    -- Core MDS uniqueness: any two distinct coordinates of `triple r t` uniquely determine `(r, t)`!
    have hMDS : ∀ (r₁ r₂ : ZMod q) (t₁ t₂ : Fin k) (i₁ i₂ : Fin 3),
        i₁ ≠ i₂ → triple r₁ t₁ i₁ = triple r₂ t₂ i₁ → triple r₁ t₁ i₂ = triple r₂ t₂ i₂ →
        t₁ = t₂ ∧ r₁ = r₂ := by
      intro r₁ r₂ t₁ t₂ i₁ i₂ hne h1 h2
      dsimp only [triple] at h1 h2
      have hDiff : ((i₂.val : ZMod q) - (i₁.val : ZMod q)) * ((t₁.val : ZMod q) - (t₂.val : ZMod q)) = 0 := by
        linear_combination h2 - h1
      have hT : (t₁.val : ZMod q) = (t₂.val : ZMod q) := by
        apply sub_eq_zero.mp
        match i₁, i₂ with
        | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hne
        | 0, 1 => simpa using hDiff
        | 0, 2 => exact hMul2Zero _ (by simpa using hDiff)
        | 1, 0 =>
          have : -((t₁.val : ZMod q) - (t₂.val : ZMod q)) = 0 := by simpa using hDiff
          exact neg_eq_zero.mp this
        | 1, 2 =>
          have h21 : (2 : ZMod q) - 1 = 1 := by ring
          simpa [h21] using hDiff
        | 2, 0 =>
          exact hMul2Zero _ (neg_eq_zero.mp (by
            have hSub : (0 : ZMod q) - 2 = -(2 : ZMod q) := zero_sub 2
            simpa [hSub, neg_mul] using hDiff))
        | 2, 1 =>
          have : -((t₁.val : ZMod q) - (t₂.val : ZMod q)) = 0 := by
            have hSub : (1 : ZMod q) - 2 = -(1 : ZMod q) := by ring
            simpa [hSub] using hDiff
          exact neg_eq_zero.mp this
      have htEq : t₁ = t₂ := by
        have hv := congrArg ZMod.val hT
        rw [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (lt_of_lt_of_le t₁.2 hqGeK),
            Nat.mod_eq_of_lt (lt_of_lt_of_le t₂.2 hqGeK)] at hv
        exact Fin.ext hv
      subst htEq
      have hrEq : r₁ = r₂ := by linear_combination h1
      exact ⟨rfl, hrEq⟩
    let isCode (t : Fin k) (τ : Fin 3 → ZMod q) : Prop := ∃ r : ZMod q, τ = triple r t
    have hTwoInU : ∀ U ∈ masks, ∃ i₁ i₂ : Fin 3, i₁ ∈ U ∧ i₂ ∈ U ∧ i₁ ≠ i₂ := by
      intro U hU
      have h2 := hCard2 U hU
      rcases Finset.one_lt_card.mp (by omega : 1 < U.card) with ⟨i₁, hi₁, i₂, hi₂, hne⟩
      exact ⟨i₁, i₂, hi₁, hi₂, hne⟩
    refine ⟨{
      Tag := fun _ => ZMod q
      instFin := fun _ => inferInstance
      instDec := fun _ => inferInstance
      x := fun t τ => if isCode t τ then 1 else 0
      y := fun u τ => if isCode u τ then (q : K)⁻¹ else 0
      offDiag_zero := fun U hU t u htu α β => by
        unfold tagPartialContract
        rcases hTwoInU U hU with ⟨i₁, i₂, hi₁, hi₂, hne⟩
        apply Finset.sum_eq_zero; intro w _
        by_cases h1 : isCode t (fun i => if h : i ∈ U then w ⟨i, h⟩ else α ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩)
        · have h2 : ¬ isCode u (fun i => if h : i ∈ U then w ⟨i, h⟩ else β ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) := by
            rintro ⟨r₂, hr₂⟩
            rcases h1 with ⟨r₁, hr₁⟩
            have heq1 : triple r₁ t i₁ = triple r₂ u i₁ := by
              have a := congrFun hr₁ i₁; have b := congrFun hr₂ i₁
              simp only [hi₁, ↓reduceDIte] at a b; exact a.symm.trans b
            have heq2 : triple r₁ t i₂ = triple r₂ u i₂ := by
              have a := congrFun hr₁ i₂; have b := congrFun hr₂ i₂
              simp only [hi₂, ↓reduceDIte] at a b; exact a.symm.trans b
            exact htu (hMDS r₁ r₂ t u i₁ i₂ hne heq1 heq2).1
          simp only [h1, h2, ↓reduceIte, mul_zero]
        · simp only [h1, ↓reduceIte, zero_mul]
      diag_const := fun U hU t₁ t₂ α β => by
        rcases hTwoInU U hU with ⟨i₁, i₂, hi₁, hi₂, hne⟩
        by_cases hUniv : U = Finset.univ
        · subst hUniv
          have hEval : ∀ t : Fin k,
              tagPartialContract (fun τ => if isCode t τ then (1 : K) else 0)
                (fun τ => if isCode t τ then (q : K)⁻¹ else 0) Finset.univ α β = 1 := by
            intro t; unfold tagPartialContract
            let mkW (r : ZMod q) : LegAssign (fun _ : Fin 3 => ZMod q) Finset.univ := fun i => triple r t i.val
            have hInj : Function.Injective mkW := fun r₁ r₂ h =>
              (hMDS r₁ r₂ t t i₁ i₂ hne (congrFun h ⟨i₁, hi₁⟩) (congrFun h ⟨i₂, hi₂⟩)).2
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mkW))]
            · rw [Finset.sum_image (fun _ _ _ _ h => hInj h)]
              have hTerm : ∀ r : ZMod q,
                  (if isCode t (fun i => if h : i ∈ (Finset.univ : Finset (Fin 3)) then mkW r ⟨i, h⟩ else α ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) then (1 : K) else 0) *
                  (if isCode t (fun i => if h : i ∈ (Finset.univ : Finset (Fin 3)) then mkW r ⟨i, h⟩ else β ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) then (q : K)⁻¹ else 0) =
                  (q : K)⁻¹ := by
                intro r
                have hc : isCode t (fun i => if h : i ∈ (Finset.univ : Finset (Fin 3)) then mkW r ⟨i, h⟩ else α ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) :=
                  ⟨r, by funext i; simp [mkW]⟩
                have hc' : isCode t (fun i => if h : i ∈ (Finset.univ : Finset (Fin 3)) then mkW r ⟨i, h⟩ else β ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) :=
                  ⟨r, by funext i; simp [mkW]⟩
                simp only [hc, hc', ↓reduceIte, one_mul]
              simp_rw [hTerm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
                mul_inv_cancel₀ hqNeK]
            · intro w _ hwNot
              by_cases h1 : isCode t (fun i => if h : i ∈ (Finset.univ : Finset (Fin 3)) then w ⟨i, h⟩ else α ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩)
              · exfalso; rcases h1 with ⟨r, hr⟩
                apply hwNot
                refine Finset.mem_image.mpr ⟨r, Finset.mem_univ r, ?_⟩
                funext ⟨i, hi⟩
                have h := congrFun hr i
                simp only [Finset.mem_univ, ↓reduceDIte] at h
                exact h.symm
              · simp only [h1, ↓reduceIte, zero_mul]
          rw [hEval t₁, hEval t₂]
        · -- `U.card = 2`, so there is a unique open arm `j₀ ∉ U`!
          have hExOut : ∃ j₀ : Fin 3, j₀ ∉ U := by
            by_contra hall; push Not at hall
            exact hUniv (Finset.eq_univ_iff_forall.mpr hall)
          rcases hExOut with ⟨j₀, hj₀NotU⟩
          have hj₀Diff : j₀ ∈ (Finset.univ \ U) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₀, hj₀NotU⟩
          have hOnlyOut : ∀ i : Fin 3, i ∉ U → i = j₀ := by
            intro i hiNotU
            by_contra hneJ
            have hCardU : U.card ≤ 1 := by
              have hSub : U ⊆ Finset.univ \ {i, j₀} := by
                intro x hx; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                  Finset.mem_singleton, true_and, not_or]
                exact ⟨fun h => hiNotU (h ▸ hx), fun h => hj₀NotU (h ▸ hx)⟩
              have hle := Finset.card_le_card hSub
              have hPair : ({i, j₀} : Finset (Fin 3)).card = 2 := Finset.card_pair hneJ
              have hSdiff : (Finset.univ \ ({i, j₀} : Finset (Fin 3))).card = 1 := by
                rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hPair]
              omega
            have := hCard2 U hU; omega
          have hEval : ∀ t : Fin k,
              tagPartialContract (fun τ => if isCode t τ then (1 : K) else 0)
                (fun τ => if isCode t τ then (q : K)⁻¹ else 0) U α β =
              if α ⟨j₀, hj₀Diff⟩ = β ⟨j₀, hj₀Diff⟩ then (q : K)⁻¹ else 0 := by
            intro t
            unfold tagPartialContract
            let rStar : ZMod q := α ⟨j₀, hj₀Diff⟩ - (j₀.val : ZMod q) * (t.val : ZMod q)
            let wStar : LegAssign (fun _ : Fin 3 => ZMod q) U := fun i => triple rStar t i.val
            rw [Finset.sum_eq_single wStar]
            · have h1 : isCode t (fun i => if h : i ∈ U then wStar ⟨i, h⟩ else α ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) := by
                refine ⟨rStar, funext fun i => ?_⟩
                by_cases hi : i ∈ U
                · simp only [hi, ↓reduceDIte, wStar]
                · have hEqJ := hOnlyOut i hi; subst hEqJ
                  simp only [hi, ↓reduceDIte, triple, rStar, sub_add_cancel]
              by_cases hAB : α ⟨j₀, hj₀Diff⟩ = β ⟨j₀, hj₀Diff⟩
              · have h2 : isCode t (fun i => if h : i ∈ U then wStar ⟨i, h⟩ else β ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) := by
                  refine ⟨rStar, funext fun i => ?_⟩
                  by_cases hi : i ∈ U
                  · simp only [hi, ↓reduceDIte, wStar]
                  · have hEqJ := hOnlyOut i hi; subst hEqJ
                    simp only [hi, ↓reduceDIte, triple, rStar, ← hAB, sub_add_cancel]
                simp only [h1, h2, hAB, ↓reduceIte, one_mul]
              · have h2 : ¬ isCode t (fun i => if h : i ∈ U then wStar ⟨i, h⟩ else β ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) := by
                  rintro ⟨r', hr'⟩
                  have hEq1 : triple rStar t i₁ = triple r' t i₁ := by
                    have h := congrFun hr' i₁; simp only [hi₁, ↓reduceDIte, wStar] at h; exact h
                  have hEq2 : triple rStar t i₂ = triple r' t i₂ := by
                    have h := congrFun hr' i₂; simp only [hi₂, ↓reduceDIte, wStar] at h; exact h
                  have hrEq := (hMDS rStar r' t t i₁ i₂ hne hEq1 hEq2).2
                  subst hrEq
                  have hJ := congrFun hr' j₀
                  simp only [hj₀NotU, ↓reduceDIte, triple, rStar, sub_add_cancel] at hJ
                  exact hAB hJ.symm
                simp only [h1, h2, hAB, ↓reduceIte, mul_zero]
            · intro w _ hneW
              have hNot1 : ¬ isCode t (fun i => if h : i ∈ U then w ⟨i, h⟩ else α ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) := by
                rintro ⟨r', hr'⟩
                have hJ := congrFun hr' j₀
                simp only [hj₀NotU, ↓reduceDIte, triple] at hJ
                have hrEq : r' = rStar := by
                  dsimp only [rStar]; linear_combination -hJ
                subst hrEq
                apply hneW; funext ⟨i, hi⟩
                have h := congrFun hr' i
                simp only [hi, ↓reduceDIte] at h
                exact h
              simp only [hNot1, ↓reduceIte, zero_mul]
            · intro h; exact absurd (Finset.mem_univ wStar) h
          rw [hEval t₁, hEval t₂]
      full_offDiag_zero := fun t u htu => by
        unfold fullTagContract
        apply Finset.sum_eq_zero; intro τ _
        by_cases h1 : isCode t τ
        · have h2 : ¬ isCode u τ := by
            rintro ⟨r₂, hr₂⟩
            rcases h1 with ⟨r₁, hr₁⟩
            exact htu (hMDS r₁ r₂ t u 0 1 (by simp)
              (congrFun (hr₁.symm.trans hr₂) 0) (congrFun (hr₁.symm.trans hr₂) 1)).1
          simp only [h1, h2, ↓reduceIte, mul_zero]
        · simp only [h1, ↓reduceIte, zero_mul]
      full_diag_const := ⟨1, one_ne_zero, fun t => by
        unfold fullTagContract
        have hInj : Function.Injective (fun r : ZMod q => triple r t) := fun r₁ r₂ h =>
          (hMDS r₁ r₂ t t 0 1 (by simp) (congrFun h 0) (congrFun h 1)).2
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun r : ZMod q => triple r t)))]
        · rw [Finset.sum_image (fun _ _ _ _ h => hInj h)]
          have hTerm : ∀ r : ZMod q,
              (if isCode t (triple r t) then (1 : K) else 0) *
              (if isCode t (triple r t) then (q : K)⁻¹ else 0) = (q : K)⁻¹ := fun r => by
            have hc : isCode t (triple r t) := ⟨r, rfl⟩
            simp only [hc, ↓reduceIte, one_mul]
          simp_rw [hTerm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
            mul_inv_cancel₀ hqNeK]
        · intro τ _ hNot
          have hnc : ¬ isCode t τ := fun ⟨r, hr⟩ =>
            hNot (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr.symm⟩)
          simp only [hnc, ↓reduceIte, zero_mul]⟩
    }, fun _ => by simp only [ZMod.card]; exact hqLe⟩

/-! ### 3b. Two-Hub Linearization Lift on `Θ(2, ..., 2)` and `Θ(2, 2, 2)` -/

/-- Fixed arm pencils on `m` arms for a premise family `P` on `thetaMArmInc m`. -/
structure AllowedArmPencils (K : Type) [Field K] (m : ℕ) (P : Finset (Finset (Fin (m + 2)))) where
  DL : Fin m → Type
  DR : Fin m → Type
  instFinL : ∀ i, Fintype (DL i)
  instDecL : ∀ i, DecidableEq (DL i)
  instFinR : ∀ i, Fintype (DR i)
  instDecR : ∀ i, DecidableEq (DR i)
  armMat : Bool → ∀ i : Fin m, DL i → DR i → K
  singleton_eq : ∀ i : Fin m, ({mArmSite i} : Finset (Fin (m + 2))) ∈ P →
    armMat false i = armMat true i

attribute [instance] AllowedArmPencils.instFinL AllowedArmPencils.instDecL
  AllowedArmPencils.instFinR AllowedArmPencils.instDecR

/-- Maximum wire dimension of an arm-pencil family. -/
def maxLegDim {K : Type} [Field K] {m : ℕ} {P : Finset (Finset (Fin (m + 2)))}
    (A : AllowedArmPencils K m P) : ℕ :=
  Finset.univ.sup (fun i : Fin m => max (Fintype.card (A.DL i)) (Fintype.card (A.DR i)))

/-- Two-hub arm masks occurring in a premise family `P` on `thetaMArmInc m`. -/
def mBothHubMasks {m : ℕ} (P : Finset (Finset (Fin (m + 2)))) : Finset (Finset (Fin m)) :=
  (P.filter (fun S => (0 : Fin (m + 2)) ∈ S ∧ (1 : Fin (m + 2)) ∈ S)).image
    (fun S => Finset.univ.filter (fun i : Fin m => mArmSite i ∈ S))

/-- Source-hub contraction on a source-only arm subset `U : Finset (Fin m)` at open boundary
`aO` on `univ \ U` and `cI` on `U`. -/
def srcOnlyEval {K : Type} [Field K] {m : ℕ} {P : Finset (Finset (Fin (m + 2)))}
    (A : AllowedArmPencils K m P) (b : Bool) (x : (∀ i : Fin m, A.DL i) → K)
    (U : Finset (Fin m))
    (aO : LegAssign A.DL (Finset.univ \ U)) (cI : LegAssign A.DR U) : K :=
  ∑ aI : LegAssign A.DL U,
    x (fun i => if h : i ∈ U then aI ⟨i, h⟩ else aO ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) *
    ∏ i : ↥U, A.armMat b i.val (aI i) (cI i)

/-- Sink-hub contraction on a sink-only arm subset `U : Finset (Fin m)`. -/
def snkOnlyEval {K : Type} [Field K] {m : ℕ} {P : Finset (Finset (Fin (m + 2)))}
    (A : AllowedArmPencils K m P) (b : Bool) (y : (∀ i : Fin m, A.DR i) → K)
    (U : Finset (Fin m))
    (aI : LegAssign A.DL U) (cO : LegAssign A.DR (Finset.univ \ U)) : K :=
  ∑ cI : LegAssign A.DR U,
    y (fun i => if h : i ∈ U then cI ⟨i, h⟩ else cO ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) *
    ∏ i : ↥U, A.armMat b i.val (aI i) (cI i)

/-- Two-hub boundary evaluation on contracted arm mask `U` at open boundary `(aO, cO)` on `univ \ U`. -/
def twoHubEval {K : Type} [Field K] {m : ℕ} {P : Finset (Finset (Fin (m + 2)))}
    (A : AllowedArmPencils K m P) (b : Bool)
    (x : (∀ i : Fin m, A.DL i) → K) (y : (∀ i : Fin m, A.DR i) → K)
    (U : Finset (Fin m))
    (aO : LegAssign A.DL (Finset.univ \ U)) (cO : LegAssign A.DR (Finset.univ \ U)) : K :=
  ∑ aI : LegAssign A.DL U, ∑ cI : LegAssign A.DR U,
    x (fun i => if h : i ∈ U then aI ⟨i, h⟩ else aO ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) *
    y (fun i => if h : i ∈ U then cI ⟨i, h⟩ else cO ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) *
    ∏ i : ↥U, A.armMat b i.val (aI i) (cI i)

/-- Full scalar target evaluation of a hub pair `(x, y)` with arm pencils `A` in world `b`. -/
def fullHubEval {K : Type} [Field K] {m : ℕ} {P : Finset (Finset (Fin (m + 2)))}
    (A : AllowedArmPencils K m P) (b : Bool)
    (x : (∀ i : Fin m, A.DL i) → K) (y : (∀ i : Fin m, A.DR i) → K) : K :=
  ∑ a : (∀ i : Fin m, A.DL i), ∑ c : (∀ i : Fin m, A.DR i),
    x a * y c * ∏ i : Fin m, A.armMat b i (a i) (c i)

/-- A rank-`k` hub tensor `z = ∑_{t < k} x^t ⊗ y^t` where every `x^t` satisfies all source-only
premises of `P` and every `y^t` satisfies all sink-only premises of `P`. -/
structure AllowedHubTensorProduct {K : Type} [Field K] {m : ℕ}
    {P : Finset (Finset (Fin (m + 2)))} (A : AllowedArmPencils K m P) (k : ℕ) where
  xs : Fin k → Bool → (∀ i : Fin m, A.DL i) → K
  ys : Fin k → Bool → (∀ i : Fin m, A.DR i) → K
  src_ok : ∀ t : Fin k, ∀ S ∈ P, (0 : Fin (m + 2)) ∈ S → (1 : Fin (m + 2)) ∉ S →
    let U := Finset.univ.filter (fun i : Fin m => mArmSite i ∈ S)
    ∀ aO cI, srcOnlyEval A false (xs t false) U aO cI = srcOnlyEval A true (xs t true) U aO cI
  snk_ok : ∀ t : Fin k, ∀ S ∈ P, (1 : Fin (m + 2)) ∈ S → (0 : Fin (m + 2)) ∉ S →
    let U := Finset.univ.filter (fun i : Fin m => mArmSite i ∈ S)
    ∀ aI cO, snkOnlyEval A false (ys t false) U aI cO = snkOnlyEval A true (ys t true) U aI cO

/-- Linearized two-hub boundary difference `F_U(z)` on contracted arm mask `U`. -/
def linearBoundaryDiff {K : Type} [Field K] {m : ℕ} {P : Finset (Finset (Fin (m + 2)))}
    (A : AllowedArmPencils K m P) {k : ℕ} (z : AllowedHubTensorProduct A k)
    (U : Finset (Fin m))
    (aO : LegAssign A.DL (Finset.univ \ U)) (cO : LegAssign A.DR (Finset.univ \ U)) : K :=
  ∑ t : Fin k, (twoHubEval A false (z.xs t false) (z.ys t false) U aO cO -
                twoHubEval A true (z.xs t true) (z.ys t true) U aO cO)

/-- Linearized full target difference `T(z)`. -/
def linearTargetDiff {K : Type} [Field K] {m : ℕ} {P : Finset (Finset (Fin (m + 2)))}
    (A : AllowedArmPencils K m P) {k : ℕ} (z : AllowedHubTensorProduct A k) : K :=
  ∑ t : Fin k, (fullHubEval A false (z.xs t false) (z.ys t false) -
                fullHubEval A true (z.xs t true) (z.ys t true))

/-- Wire domain `C.Tag i × DL i` (left) / `C.Tag i × DR i` (right) for the tag-code lift. -/
def armWireDom {K : Type} [Field K] {m k : ℕ} {P : Finset (Finset (Fin (m + 2)))}
    (A : AllowedArmPencils K m P) (C : UniversalTagCode K m k (mBothHubMasks P))
    (l : Fin m × Bool) : Type :=
  C.Tag l.1 × (match l.2 with | false => A.DL l.1 | true => A.DR l.1)

instance instFintypeArmWireDom {K : Type} [Field K] {m k : ℕ} {P : Finset (Finset (Fin (m + 2)))}
    (A : AllowedArmPencils K m P) (C : UniversalTagCode K m k (mBothHubMasks P)) :
    ∀ l : Fin m × Bool, Fintype (armWireDom A C l)
  | ⟨i, false⟩ => inferInstanceAs (Fintype (C.Tag i × A.DL i))
  | ⟨i, true⟩ => inferInstanceAs (Fintype (C.Tag i × A.DR i))

instance instDecEqArmWireDom {K : Type} [Field K] {m k : ℕ} {P : Finset (Finset (Fin (m + 2)))}
    (A : AllowedArmPencils K m P) (C : UniversalTagCode K m k (mBothHubMasks P)) :
    ∀ l : Fin m × Bool, DecidableEq (armWireDom A C l)
  | ⟨i, false⟩ => inferInstanceAs (DecidableEq (C.Tag i × A.DL i))
  | ⟨i, true⟩ => inferInstanceAs (DecidableEq (C.Tag i × A.DR i))

private lemma sum_prod_interchange {K A B C D₁ D₂ : Type} [Field K]
    [Fintype A] [Fintype B] [Fintype C] [Fintype D₁] [Fintype D₂]
    (f : A → C → K) (g : B → C → K) (h : A → D₁ → K) (p : B → D₂ → K) (r : D₁ → D₂ → K) :
    (∑ c : C, ∑ d₁ : D₁, ∑ d₂ : D₂,
      (∑ a : A, f a c * h a d₁) * (∑ b : B, g b c * p b d₂) * r d₁ d₂) =
    ∑ a : A, ∑ b : B,
      (∑ c : C, f a c * g b c) * (∑ d₁ : D₁, ∑ d₂ : D₂, h a d₁ * p b d₂ * r d₁ d₂) := by
  have hL : (∑ c : C, ∑ d₁ : D₁, ∑ d₂ : D₂,
      (∑ a : A, f a c * h a d₁) * (∑ b : B, g b c * p b d₂) * r d₁ d₂) =
      ∑ c : C, ∑ d₁ : D₁, ∑ d₂ : D₂, ∑ a : A, ∑ b : B,
        (f a c * g b c) * (h a d₁ * p b d₂ * r d₁ d₂) := by
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d₁ _
    apply Finset.sum_congr rfl; intro d₂ _
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro b _
    ring
  have hR : (∑ a : A, ∑ b : B,
      (∑ c : C, f a c * g b c) * (∑ d₁ : D₁, ∑ d₂ : D₂, h a d₁ * p b d₂ * r d₁ d₂)) =
      ∑ a : A, ∑ b : B, ∑ c : C, ∑ d₁ : D₁, ∑ d₂ : D₂,
        (f a c * g b c) * (h a d₁ * p b d₂ * r d₁ d₂) := by
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro c _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d₁ _
    rw [Finset.mul_sum]
  rw [hL, hR]
  trans (∑ c : C, ∑ a : A, ∑ b : B, ∑ d₁ : D₁, ∑ d₂ : D₂,
      (f a c * g b c) * (h a d₁ * p b d₂ * r d₁ d₂))
  · apply Finset.sum_congr rfl; intro c _
    trans (∑ d₁ : D₁, ∑ a : A, ∑ b : B, ∑ d₂ : D₂,
        (f a c * g b c) * (h a d₁ * p b d₂ * r d₁ d₂))
    · apply Finset.sum_congr rfl; intro d₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]

private lemma thetaMArm_val1 (m : ℕ) : (1 : Fin (m + 2)).val = 1 := by
  rw [← finNat_one, finNat_val, Nat.mod_eq_of_lt (by omega : 1 < m + 2)]

private lemma thetaMArm_inc0 (m : ℕ) (i : Fin m) : (i, false) ∈ thetaMArmInc m 0 := by
  simp [thetaMArmInc]

private lemma thetaMArm_inc1 (m : ℕ) (i : Fin m) : (i, true) ∈ thetaMArmInc m 1 := by
  simp [thetaMArmInc]

private lemma thetaMArm_incMidL (m : ℕ) (i : Fin m) : (i, false) ∈ thetaMArmInc m (mArmSite i) := by
  simp [thetaMArmInc, mArmSite]

private lemma thetaMArm_incMidR (m : ℕ) (i : Fin m) : (i, true) ∈ thetaMArmInc m (mArmSite i) := by
  simp [thetaMArmInc, mArmSite]

private lemma thetaMArm_legTouch (m : ℕ) (i : Fin m) (e : Fin (m + 2)) :
    ((i, false) ∈ thetaMArmInc m e ↔ e = 0 ∨ e = mArmSite i) ∧
    ((i, true) ∈ thetaMArmInc m e ↔ e = 1 ∨ e = mArmSite i) := by
  have hVal1 := thetaMArm_val1 m
  constructor
  · unfold thetaMArmInc
    by_cases h0 : e.val = 0
    · have he0 : e = 0 := Fin.ext h0
      simp [he0]
    · by_cases h1 : e.val = 1
      · have hne0 : e ≠ 0 := fun h => h0 (congrArg Fin.val h)
        have hneM : e ≠ mArmSite i := fun h => by have := congrArg Fin.val h; simp [mArmSite] at this; omega
        simp [h1, hne0, hneM]
      · have hne0 : e ≠ 0 := fun h => h0 (congrArg Fin.val h)
        simp only [h0, h1, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
          and_true, Bool.false_eq_true, and_false, or_false, hne0, false_or, Fin.ext_iff, mArmSite]
        omega
  · unfold thetaMArmInc
    by_cases h0 : e.val = 0
    · have hne1 : e ≠ 1 := fun h => by have := congrArg Fin.val h; rw [hVal1] at this; omega
      have hneM : e ≠ mArmSite i := fun h => by have := congrArg Fin.val h; simp [mArmSite] at this; omega
      simp [h0, hne1, hneM]
    · by_cases h1 : e.val = 1
      · have he1 : e = 1 := Fin.ext (h1.trans hVal1.symm)
        simp [he1]
      · have hne1 : e ≠ 1 := fun h => h1 ((congrArg Fin.val h).trans hVal1)
        simp only [h0, h1, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
          Bool.true_eq_false, and_false, false_or, and_true, hne1, Fin.ext_iff, mArmSite]
        omega

private def tagLiftTensor {K : Type} [Field K] {m k : ℕ} {P : Finset (Finset (Fin (m + 2)))}
    (A : AllowedArmPencils K m P) (z : AllowedHubTensorProduct A k)
    (C : UniversalTagCode K m k (mBothHubMasks P))
    (b : Bool) (e : Fin (m + 2)) : HNTensorK K (armWireDom A C) (thetaMArmInc m e) := fun x =>
  if h0 : e.val = 0 then
    let τ : ∀ i : Fin m, C.Tag i := fun i => (x ⟨(i, false), by simp [thetaMArmInc, h0]⟩).1
    let a : ∀ i : Fin m, A.DL i := fun i => (x ⟨(i, false), by simp [thetaMArmInc, h0]⟩).2
    ∑ t : Fin k, C.x t τ * z.xs t b a
  else if h1 : e.val = 1 then
    let τ : ∀ i : Fin m, C.Tag i := fun i => (x ⟨(i, true), by simp [thetaMArmInc, h1]⟩).1
    let c : ∀ i : Fin m, A.DR i := fun i => (x ⟨(i, true), by simp [thetaMArmInc, h1]⟩).2
    ∑ u : Fin k, C.y u τ * z.ys u b c
  else
    let i : Fin m := ⟨e.val - 2, by have := e.isLt; omega⟩
    let pL := x ⟨(i, false), by simp [thetaMArmInc, h0, h1, i]⟩
    let pR := x ⟨(i, true), by simp [thetaMArmInc, h0, h1, i]⟩
    if pL.1 = pR.1 then A.armMat b i pL.2 pR.2 else 0

private lemma tagLiftTensor_zero {K : Type} [Field K] {m k : ℕ} {P : Finset (Finset (Fin (m + 2)))}
    (A : AllowedArmPencils K m P) (z : AllowedHubTensorProduct A k)
    (C : UniversalTagCode K m k (mBothHubMasks P))
    (b : Bool) (x : LegAssign (armWireDom A C) (thetaMArmInc m 0)) :
    tagLiftTensor A z C b 0 x =
      ∑ t : Fin k, C.x t (fun i => (x ⟨(i, false), thetaMArm_inc0 m i⟩).1) *
        z.xs t b (fun i => (x ⟨(i, false), thetaMArm_inc0 m i⟩).2) := by
  simp only [tagLiftTensor, Fin.val_zero, ↓reduceDIte]

private lemma tagLiftTensor_one {K : Type} [Field K] {m k : ℕ} {P : Finset (Finset (Fin (m + 2)))}
    (A : AllowedArmPencils K m P) (z : AllowedHubTensorProduct A k)
    (C : UniversalTagCode K m k (mBothHubMasks P))
    (b : Bool) (x : LegAssign (armWireDom A C) (thetaMArmInc m 1)) :
    tagLiftTensor A z C b 1 x =
      ∑ u : Fin k, C.y u (fun i => (x ⟨(i, true), thetaMArm_inc1 m i⟩).1) *
        z.ys u b (fun i => (x ⟨(i, true), thetaMArm_inc1 m i⟩).2) := by
  simp only [tagLiftTensor, thetaMArm_val1, one_ne_zero, ↓reduceDIte]

private lemma tagLiftTensor_arm {K : Type} [Field K] {m k : ℕ} {P : Finset (Finset (Fin (m + 2)))}
    (A : AllowedArmPencils K m P) (z : AllowedHubTensorProduct A k)
    (C : UniversalTagCode K m k (mBothHubMasks P))
    (b : Bool) (i : Fin m) (x : LegAssign (armWireDom A C) (thetaMArmInc m (mArmSite i))) :
    tagLiftTensor A z C b (mArmSite i) x =
      if (x ⟨(i, false), thetaMArm_incMidL m i⟩).1 = (x ⟨(i, true), thetaMArm_incMidR m i⟩).1 then
        A.armMat b i (x ⟨(i, false), thetaMArm_incMidL m i⟩).2 (x ⟨(i, true), thetaMArm_incMidR m i⟩).2
      else 0 := by
  have h0 : (mArmSite i).val ≠ 0 := by dsimp only [mArmSite]; omega
  have h1 : (mArmSite i).val ≠ 1 := by dsimp only [mArmSite]; omega
  have hiEq : (⟨(mArmSite i).val - 2, by have := (mArmSite i).isLt; omega⟩ : Fin m) = i :=
    Fin.ext (by simp [mArmSite])
  have hAux : ∀ (j : Fin m) (_ : j = i)
      (hL : (j, false) ∈ thetaMArmInc m (mArmSite i))
      (hR : (j, true) ∈ thetaMArmInc m (mArmSite i)),
      (if (x ⟨(j, false), hL⟩).1 = (x ⟨(j, true), hR⟩).1 then
        A.armMat b j (x ⟨(j, false), hL⟩).2 (x ⟨(j, true), hR⟩).2 else 0) =
      (if (x ⟨(i, false), thetaMArm_incMidL m i⟩).1 = (x ⟨(i, true), thetaMArm_incMidR m i⟩).1 then
        A.armMat b i (x ⟨(i, false), thetaMArm_incMidL m i⟩).2 (x ⟨(i, true), thetaMArm_incMidR m i⟩).2 else 0) := by
    rintro _ rfl _ _; rfl
  simp only [tagLiftTensor, h0, h1, ↓reduceDIte]
  exact hAux _ hiEq _ _

private lemma thetaMArm_twoHub_bdry {m : ℕ} {S : Finset (Fin (m + 2))}
    (h0S : (0 : Fin (m + 2)) ∈ S) (h1S : (1 : Fin (m + 2)) ∈ S) (i : Fin m) :
    ((i, false) ∈ boundaryLegs (thetaMArmInc m) S ↔ i ∉ Finset.univ.filter (fun i : Fin m => mArmSite i ∈ S)) ∧
    ((i, true) ∈ boundaryLegs (thetaMArmInc m) S ↔ i ∉ Finset.univ.filter (fun i : Fin m => mArmSite i ∈ S)) := by
  have hInc0 := thetaMArm_inc0 m
  have hInc1 := thetaMArm_inc1 m
  have hIncMidL := thetaMArm_incMidL m
  have hIncMidR := thetaMArm_incMidR m
  have hLegTouch := thetaMArm_legTouch m
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · constructor
    · rintro ⟨_, ⟨e, heNot, hle⟩⟩ hiS
      rcases (hLegTouch i e).1.mp hle with rfl | rfl
      · exact heNot h0S
      · exact heNot hiS
    · intro hiNotS
      exact ⟨⟨0, h0S, hInc0 i⟩, ⟨mArmSite i, hiNotS, hIncMidL i⟩⟩
  · constructor
    · rintro ⟨_, ⟨e, heNot, hle⟩⟩ hiS
      rcases (hLegTouch i e).2.mp hle with rfl | rfl
      · exact heNot h1S
      · exact heNot hiS
    · intro hiNotS
      exact ⟨⟨1, h1S, hInc1 i⟩, ⟨mArmSite i, hiNotS, hIncMidR i⟩⟩

private lemma thetaMArm_tagCode_twoHub_term {K : Type} [Field K] {m k : ℕ}
    {P : Finset (Finset (Fin (m + 2)))}
    (A : AllowedArmPencils K m P) (z : AllowedHubTensorProduct A k)
    (C : UniversalTagCode K m k (mBothHubMasks P))
    {S : Finset (Fin (m + 2))}
    (h0S : (0 : Fin (m + 2)) ∈ S) (h1S : (1 : Fin (m + 2)) ∈ S)
    (x : LegAssign (armWireDom A C) (boundaryLegs (thetaMArmInc m) S))
    (U : Finset (Fin m)) (hUeq : U = Finset.univ.filter (fun i : Fin m => mArmSite i ∈ S))
    (hBdry : ∀ i : Fin m,
      ((i, false) ∈ boundaryLegs (thetaMArmInc m) S ↔ i ∉ U) ∧
      ((i, true) ∈ boundaryLegs (thetaMArmInc m) S ↔ i ∉ U))
    (αTag βTag : LegAssign C.Tag (Finset.univ \ U))
    (aO : LegAssign A.DL (Finset.univ \ U)) (cO : LegAssign A.DR (Finset.univ \ U))
    (hα : ∀ i : ↥(Finset.univ \ U), αTag i = (x ⟨(i.val, false), (hBdry i.val).1.mpr (Finset.mem_sdiff.mp i.2).2⟩).1)
    (hβ : ∀ i : ↥(Finset.univ \ U), βTag i = (x ⟨(i.val, true), (hBdry i.val).2.mpr (Finset.mem_sdiff.mp i.2).2⟩).1)
    (haO : ∀ i : ↥(Finset.univ \ U), aO i = (x ⟨(i.val, false), (hBdry i.val).1.mpr (Finset.mem_sdiff.mp i.2).2⟩).2)
    (hcO : ∀ i : ↥(Finset.univ \ U), cO i = (x ⟨(i.val, true), (hBdry i.val).2.mpr (Finset.mem_sdiff.mp i.2).2⟩).2)
    (b : Bool)
    (w : LegAssign (armWireDom A C) (S.biUnion (thetaMArmInc m) \ boundaryLegs (thetaMArmInc m) S))
    (τL τR : LegAssign C.Tag U) (aI : LegAssign A.DL U) (cI : LegAssign A.DR U)
    (hwL : ∀ (i : Fin m) (hi : i ∈ U) (hl : (i, false) ∈ S.biUnion (thetaMArmInc m) \ boundaryLegs (thetaMArmInc m) S),
      w ⟨(i, false), hl⟩ = (τL ⟨i, hi⟩, aI ⟨i, hi⟩))
    (hwR : ∀ (i : Fin m) (hi : i ∈ U) (hl : (i, true) ∈ S.biUnion (thetaMArmInc m) \ boundaryLegs (thetaMArmInc m) S),
      w ⟨(i, true), hl⟩ = (τR ⟨i, hi⟩, cI ⟨i, hi⟩)) :
    (∏ e : ↥S, tagLiftTensor A z C b e.val (fun l =>
      if h : l.val ∈ boundaryLegs (thetaMArmInc m) S then x ⟨l.val, h⟩
      else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
    if τL = τR then
      (∑ t : Fin k, C.x t (fun i => if h : i ∈ U then τL ⟨i, h⟩ else αTag ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) *
        z.xs t b (fun i => if h : i ∈ U then aI ⟨i, h⟩ else aO ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩)) *
      (∑ u : Fin k, C.y u (fun i => if h : i ∈ U then τL ⟨i, h⟩ else βTag ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) *
        z.ys u b (fun i => if h : i ∈ U then cI ⟨i, h⟩ else cO ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩)) *
      ∏ i : ↥U, A.armMat b i.val (aI i) (cI i)
    else 0 := by
  have hVal1 := thetaMArm_val1 m
  have hUmemIff : ∀ i : Fin m, i ∈ U ↔ mArmSite i ∈ S := by
    intro i; rw [hUeq]; simp
  let eFac : (Bool ⊕ ↥U) ≃ ↥S :=
    { toFun := fun s =>
        match s with
        | Sum.inl false => ⟨0, h0S⟩
        | Sum.inl true => ⟨1, h1S⟩
        | Sum.inr i => ⟨mArmSite i.val, (hUmemIff i.val).mp i.2⟩
      invFun := fun e =>
        if h0 : e.val.val = 0 then Sum.inl false
        else if h1 : e.val.val = 1 then Sum.inl true
        else Sum.inr ⟨⟨e.val.val - 2, by have := e.val.isLt; omega⟩,
          (hUmemIff ⟨e.val.val - 2, by have := e.val.isLt; omega⟩).mpr (by
            have hEq : mArmSite ⟨e.val.val - 2, by have := e.val.isLt; omega⟩ = e.val :=
              Fin.ext (by simp [mArmSite]; omega)
            exact hEq.symm ▸ e.2)⟩
      left_inv := fun s => by
        rcases s with b' | ⟨i, hi⟩
        · cases b'
          · simp
          · simp only [hVal1, one_ne_zero, ↓reduceDIte]
        · have h0 : (mArmSite i).val ≠ 0 := by dsimp only [mArmSite]; omega
          have h1 : (mArmSite i).val ≠ 1 := by dsimp only [mArmSite]; omega
          simp only [h0, h1, ↓reduceDIte]
          exact congrArg Sum.inr (Subtype.ext (Fin.ext (by simp [mArmSite])))
      right_inv := fun e => by
        by_cases h0 : e.val.val = 0
        · simp only [h0, ↓reduceDIte]; exact Subtype.ext (Fin.ext h0.symm)
        · by_cases h1 : e.val.val = 1
          · simp only [h1, ↓reduceDIte]; exact Subtype.ext (Fin.ext (hVal1.trans h1.symm))
          · simp only [h0, h1, ↓reduceDIte]; exact Subtype.ext (Fin.ext (by simp [mArmSite]; omega)) }
  by_cases hEqτ : τL = τR
  · rw [ite_eq_left hEqτ]
    subst hEqτ
    rw [← Equiv.prod_comp eFac, Fintype.prod_sum_type, Fintype.prod_bool]
    dsimp only [eFac, Equiv.coe_fn_mk]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [mul_comm]
      refine congrArg₂ (· * ·) ?_ ?_
      · rw [tagLiftTensor_zero]
        apply Finset.sum_congr rfl; intro t _
        refine congrArg₂ (· * ·) ?_ ?_
        · apply congrArg (C.x t); funext i
          by_cases hi : i ∈ U
          · have hnb : (i, false) ∉ boundaryLegs (thetaMArmInc m) S := fun h => ((hBdry i).1.mp h) hi
            simp only [hnb, hi, ↓reduceDIte, hwL i hi]
          · have hb : (i, false) ∈ boundaryLegs (thetaMArmInc m) S := (hBdry i).1.mpr hi
            simp only [hb, hi, ↓reduceDIte, hα]
        · apply congrArg (z.xs t b); funext i
          by_cases hi : i ∈ U
          · have hnb : (i, false) ∉ boundaryLegs (thetaMArmInc m) S := fun h => ((hBdry i).1.mp h) hi
            simp only [hnb, hi, ↓reduceDIte, hwL i hi]
          · have hb : (i, false) ∈ boundaryLegs (thetaMArmInc m) S := (hBdry i).1.mpr hi
            simp only [hb, hi, ↓reduceDIte, haO]
      · rw [tagLiftTensor_one]
        apply Finset.sum_congr rfl; intro u _
        refine congrArg₂ (· * ·) ?_ ?_
        · apply congrArg (C.y u); funext i
          by_cases hi : i ∈ U
          · have hnb : (i, true) ∉ boundaryLegs (thetaMArmInc m) S := fun h => ((hBdry i).2.mp h) hi
            simp only [hnb, hi, ↓reduceDIte, hwR i hi]
          · have hb : (i, true) ∈ boundaryLegs (thetaMArmInc m) S := (hBdry i).2.mpr hi
            simp only [hb, hi, ↓reduceDIte, hβ]
        · apply congrArg (z.ys u b); funext i
          by_cases hi : i ∈ U
          · have hnb : (i, true) ∉ boundaryLegs (thetaMArmInc m) S := fun h => ((hBdry i).2.mp h) hi
            simp only [hnb, hi, ↓reduceDIte, hwR i hi]
          · have hb : (i, true) ∈ boundaryLegs (thetaMArmInc m) S := (hBdry i).2.mpr hi
            simp only [hb, hi, ↓reduceDIte, hcO]
    · apply Finset.prod_congr rfl; intro i _
      have hnbL : (i.val, false) ∉ boundaryLegs (thetaMArmInc m) S := fun h => ((hBdry i.val).1.mp h) i.2
      have hnbR : (i.val, true) ∉ boundaryLegs (thetaMArmInc m) S := fun h => ((hBdry i.val).2.mp h) i.2
      rw [tagLiftTensor_arm]
      simp only [hnbL, hnbR, ↓reduceDIte, hwL i.val i.2, hwR i.val i.2, ↓reduceIte]
  · rw [ite_eq_right hEqτ]
    have hEx : ∃ i : ↥U, τL i ≠ τR i := by
      by_contra hall; push Not at hall; exact hEqτ (funext hall)
    rcases hEx with ⟨i₀, hi₀⟩
    rw [← Equiv.prod_comp eFac, Fintype.prod_sum_type]
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ i₀)
    have hnbL : (i₀.val, false) ∉ boundaryLegs (thetaMArmInc m) S := fun h => ((hBdry i₀.val).1.mp h) i₀.2
    have hnbR : (i₀.val, true) ∉ boundaryLegs (thetaMArmInc m) S := fun h => ((hBdry i₀.val).2.mp h) i₀.2
    dsimp only [eFac, Equiv.coe_fn_mk]
    rw [tagLiftTensor_arm]
    simp only [hnbL, hnbR, ↓reduceDIte, hwL i₀.val i₀.2, hwR i₀.val i₀.2, hi₀, ↓reduceIte]

private lemma thetaMArm_twoHub_interchange {K : Type} [Field K] {m k : ℕ}
    {P : Finset (Finset (Fin (m + 2)))}
    (A : AllowedArmPencils K m P) (z : AllowedHubTensorProduct A k)
    (C : UniversalTagCode K m k (mBothHubMasks P))
    (U : Finset (Fin m))
    (αTag βTag : LegAssign C.Tag (Finset.univ \ U))
    (aO : LegAssign A.DL (Finset.univ \ U)) (cO : LegAssign A.DR (Finset.univ \ U))
    (b : Bool) :
    (∑ τL : LegAssign C.Tag U, ∑ aI : LegAssign A.DL U, ∑ cI : LegAssign A.DR U,
      (∑ t : Fin k, C.x t (fun i => if h : i ∈ U then τL ⟨i, h⟩ else αTag ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) *
        z.xs t b (fun i => if h : i ∈ U then aI ⟨i, h⟩ else aO ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩)) *
      (∑ u : Fin k, C.y u (fun i => if h : i ∈ U then τL ⟨i, h⟩ else βTag ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) *
        z.ys u b (fun i => if h : i ∈ U then cI ⟨i, h⟩ else cO ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩)) *
      ∏ i : ↥U, A.armMat b i.val (aI i) (cI i)) =
    ∑ t : Fin k, ∑ u : Fin k,
      tagPartialContract (C.x t) (C.y u) U αTag βTag *
      twoHubEval A b (z.xs t b) (z.ys u b) U aO cO := by
  unfold tagPartialContract twoHubEval
  let fX (t : Fin k) (τL : LegAssign C.Tag U) : K :=
    C.x t (fun i => if h : i ∈ U then τL ⟨i, h⟩ else αTag ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩)
  let fY (u : Fin k) (τL : LegAssign C.Tag U) : K :=
    C.y u (fun i => if h : i ∈ U then τL ⟨i, h⟩ else βTag ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩)
  let gX (t : Fin k) (aI : LegAssign A.DL U) : K :=
    z.xs t b (fun i => if h : i ∈ U then aI ⟨i, h⟩ else aO ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩)
  let gY (u : Fin k) (cI : LegAssign A.DR U) : K :=
    z.ys u b (fun i => if h : i ∈ U then cI ⟨i, h⟩ else cO ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩)
  let hM (aI : LegAssign A.DL U) (cI : LegAssign A.DR U) : K :=
    ∏ i : ↥U, A.armMat b i.val (aI i) (cI i)
  change (∑ τL : LegAssign C.Tag U, ∑ aI : LegAssign A.DL U, ∑ cI : LegAssign A.DR U,
      (∑ t : Fin k, fX t τL * gX t aI) * (∑ u : Fin k, fY u τL * gY u cI) * hM aI cI) =
    ∑ t : Fin k, ∑ u : Fin k,
      (∑ τL : LegAssign C.Tag U, fX t τL * fY u τL) *
      (∑ aI : LegAssign A.DL U, ∑ cI : LegAssign A.DR U, gX t aI * gY u cI * hM aI cI)
  calc
    (∑ τL : LegAssign C.Tag U, ∑ aI : LegAssign A.DL U, ∑ cI : LegAssign A.DR U,
        (∑ t : Fin k, fX t τL * gX t aI) * (∑ u : Fin k, fY u τL * gY u cI) * hM aI cI)
      = ∑ τL : LegAssign C.Tag U, ∑ aI : LegAssign A.DL U, ∑ cI : LegAssign A.DR U,
          ∑ t : Fin k, ∑ u : Fin k, (fX t τL * fY u τL) * (gX t aI * gY u cI * hM aI cI) := by
            refine Finset.sum_congr rfl fun τL _ => Finset.sum_congr rfl fun aI _ =>
              Finset.sum_congr rfl fun cI _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => by ring
    _ = ∑ t : Fin k, ∑ u : Fin k, ∑ τL : LegAssign C.Tag U,
          ∑ aI : LegAssign A.DL U, ∑ cI : LegAssign A.DR U,
            (fX t τL * fY u τL) * (gX t aI * gY u cI * hM aI cI) := by
          conv_lhs => arg 2; ext τL; arg 2; ext aI; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext τL; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          conv_lhs => arg 2; ext τL; arg 2; ext aI; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext τL; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
    _ = ∑ t : Fin k, ∑ u : Fin k,
          (∑ τL : LegAssign C.Tag U, fX t τL * fY u τL) *
          (∑ aI : LegAssign A.DL U, ∑ cI : LegAssign A.DR U, gX t aI * gY u cI * hM aI cI) := by
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun τL _ => ?_
          simp_rw [Finset.mul_sum]

private lemma thetaMArm_twoHub_collapse {K : Type} [Field K] {m k : ℕ}
    {P : Finset (Finset (Fin (m + 2)))}
    (A : AllowedArmPencils K m P) (z : AllowedHubTensorProduct A k)
    (C : UniversalTagCode K m k (mBothHubMasks P))
    {S : Finset (Fin (m + 2))}
    (h0S : (0 : Fin (m + 2)) ∈ S) (h1S : (1 : Fin (m + 2)) ∈ S)
    (x : LegAssign (armWireDom A C) (boundaryLegs (thetaMArmInc m) S))
    (U : Finset (Fin m)) (hUeq : U = Finset.univ.filter (fun i : Fin m => mArmSite i ∈ S))
    (hBdry : ∀ i : Fin m,
      ((i, false) ∈ boundaryLegs (thetaMArmInc m) S ↔ i ∉ U) ∧
      ((i, true) ∈ boundaryLegs (thetaMArmInc m) S ↔ i ∉ U))
    (αTag βTag : LegAssign C.Tag (Finset.univ \ U))
    (aO : LegAssign A.DL (Finset.univ \ U)) (cO : LegAssign A.DR (Finset.univ \ U))
    (hα : ∀ i : ↥(Finset.univ \ U), αTag i = (x ⟨(i.val, false), (hBdry i.val).1.mpr (Finset.mem_sdiff.mp i.2).2⟩).1)
    (hβ : ∀ i : ↥(Finset.univ \ U), βTag i = (x ⟨(i.val, true), (hBdry i.val).2.mpr (Finset.mem_sdiff.mp i.2).2⟩).1)
    (haO : ∀ i : ↥(Finset.univ \ U), aO i = (x ⟨(i.val, false), (hBdry i.val).1.mpr (Finset.mem_sdiff.mp i.2).2⟩).2)
    (hcO : ∀ i : ↥(Finset.univ \ U), cO i = (x ⟨(i.val, true), (hBdry i.val).2.mpr (Finset.mem_sdiff.mp i.2).2⟩).2)
    (b : Bool) :
    evalSubTNK (thetaMArmInc m) (tagLiftTensor A z C b) S (boundaryLegs (thetaMArmInc m) S) x =
      ∑ τL : LegAssign C.Tag U, ∑ aI : LegAssign A.DL U, ∑ cI : LegAssign A.DR U,
        (∑ t : Fin k, C.x t (fun i => if h : i ∈ U then τL ⟨i, h⟩ else αTag ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) *
          z.xs t b (fun i => if h : i ∈ U then aI ⟨i, h⟩ else aO ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩)) *
        (∑ u : Fin k, C.y u (fun i => if h : i ∈ U then τL ⟨i, h⟩ else βTag ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) *
          z.ys u b (fun i => if h : i ∈ U then cI ⟨i, h⟩ else cO ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩)) *
        ∏ i : ↥U, A.armMat b i.val (aI i) (cI i) := by
  have hInc0 := thetaMArm_inc0 m
  have hInc1 := thetaMArm_inc1 m
  have hBi : S.biUnion (thetaMArmInc m) = Finset.univ := by
    ext ⟨i, flag⟩; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    cases flag
    · exact ⟨0, h0S, hInc0 i⟩
    · exact ⟨1, h1S, hInc1 i⟩
  let W := S.biUnion (thetaMArmInc m) \ boundaryLegs (thetaMArmInc m) S
  have hWmem : ∀ i : Fin m,
      ((i, false) ∈ W ↔ i ∈ U) ∧ ((i, true) ∈ W ↔ i ∈ U) := by
    intro i; simp [W, hBi, hBdry i]
  let eW : ((LegAssign C.Tag U × LegAssign C.Tag U) × (LegAssign A.DL U × LegAssign A.DR U)) ≃
      LegAssign (armWireDom A C) W :=
    { toFun := fun ⟨⟨τL, τR⟩, ⟨aI, cI⟩⟩ l =>
        match l with
        | ⟨(i, false), hl⟩ => (τL ⟨i, (hWmem i).1.mp hl⟩, aI ⟨i, (hWmem i).1.mp hl⟩)
        | ⟨(i, true), hl⟩ => (τR ⟨i, (hWmem i).2.mp hl⟩, cI ⟨i, (hWmem i).2.mp hl⟩)
      invFun := fun w =>
        ((fun i => (w ⟨(i.val, false), (hWmem i.val).1.mpr i.2⟩).1,
          fun i => (w ⟨(i.val, true), (hWmem i.val).2.mpr i.2⟩).1),
         (fun i => (w ⟨(i.val, false), (hWmem i.val).1.mpr i.2⟩).2,
          fun i => (w ⟨(i.val, true), (hWmem i.val).2.mpr i.2⟩).2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun w => by funext ⟨⟨i, flag⟩, hl⟩; cases flag <;> rfl }
  unfold evalSubTNK
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro τL _
  rw [Finset.sum_eq_single τL]
  · apply Finset.sum_congr rfl; intro aI _
    apply Finset.sum_congr rfl; intro cI _
    have ht := thetaMArm_tagCode_twoHub_term A z C h0S h1S x U hUeq hBdry αTag βTag aO cO hα hβ haO hcO b
      (eW ((τL, τL), (aI, cI))) τL τL aI cI (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    rw [ite_eq_left rfl] at ht
    exact ht
  · intro τR _ hneR
    apply Finset.sum_eq_zero; intro aI _
    apply Finset.sum_eq_zero; intro cI _
    have ht := thetaMArm_tagCode_twoHub_term A z C h0S h1S x U hUeq hBdry αTag βTag aO cO hα hβ haO hcO b
      (eW ((τL, τR), (aI, cI))) τL τR aI cI (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    rw [ite_eq_right (Ne.symm hneR)] at ht
    exact ht
  · intro h; exact absurd (Finset.mem_univ τL) h

private lemma thetaMArm_tagCode_twoHub_eval {K : Type} [Field K] {m k : ℕ}
    {P : Finset (Finset (Fin (m + 2)))}
    (A : AllowedArmPencils K m P) (z : AllowedHubTensorProduct A k)
    (C : UniversalTagCode K m k (mBothHubMasks P))
    {S : Finset (Fin (m + 2))}
    (h0S : (0 : Fin (m + 2)) ∈ S) (h1S : (1 : Fin (m + 2)) ∈ S)
    (x : LegAssign (armWireDom A C) (boundaryLegs (thetaMArmInc m) S))
    (U : Finset (Fin m)) (hUeq : U = Finset.univ.filter (fun i : Fin m => mArmSite i ∈ S))
    (hBdry : ∀ i : Fin m,
      ((i, false) ∈ boundaryLegs (thetaMArmInc m) S ↔ i ∉ U) ∧
      ((i, true) ∈ boundaryLegs (thetaMArmInc m) S ↔ i ∉ U))
    (αTag βTag : LegAssign C.Tag (Finset.univ \ U))
    (aO : LegAssign A.DL (Finset.univ \ U)) (cO : LegAssign A.DR (Finset.univ \ U))
    (hα : ∀ i : ↥(Finset.univ \ U), αTag i = (x ⟨(i.val, false), (hBdry i.val).1.mpr (Finset.mem_sdiff.mp i.2).2⟩).1)
    (hβ : ∀ i : ↥(Finset.univ \ U), βTag i = (x ⟨(i.val, true), (hBdry i.val).2.mpr (Finset.mem_sdiff.mp i.2).2⟩).1)
    (haO : ∀ i : ↥(Finset.univ \ U), aO i = (x ⟨(i.val, false), (hBdry i.val).1.mpr (Finset.mem_sdiff.mp i.2).2⟩).2)
    (hcO : ∀ i : ↥(Finset.univ \ U), cO i = (x ⟨(i.val, true), (hBdry i.val).2.mpr (Finset.mem_sdiff.mp i.2).2⟩).2)
    (b : Bool) :
    evalSubTNK (thetaMArmInc m) (tagLiftTensor A z C b) S (boundaryLegs (thetaMArmInc m) S) x =
      ∑ t : Fin k, ∑ u : Fin k,
        tagPartialContract (C.x t) (C.y u) U αTag βTag *
        twoHubEval A b (z.xs t b) (z.ys u b) U aO cO :=
  (thetaMArm_twoHub_collapse A z C h0S h1S x U hUeq hBdry αTag βTag aO cO hα hβ haO hcO b).trans
    (thetaMArm_twoHub_interchange A z C U αTag βTag aO cO b)

private lemma thetaMArm_tagCode_twoHub {K : Type} [Field K] {m k : ℕ}
    {P : Finset (Finset (Fin (m + 2)))}
    (A : AllowedArmPencils K m P) (z : AllowedHubTensorProduct A k)
    (C : UniversalTagCode K m k (mBothHubMasks P))
    (hp : ∀ U ∈ mBothHubMasks P, ∀ aO cO, linearBoundaryDiff A z U aO cO = 0)
    {S : Finset (Fin (m + 2))} (hSP : S ∈ P)
    (h0S : (0 : Fin (m + 2)) ∈ S) (h1S : (1 : Fin (m + 2)) ∈ S) :
    evalSubTNK (thetaMArmInc m) (tagLiftTensor A z C false) S (boundaryLegs (thetaMArmInc m) S) =
      evalSubTNK (thetaMArmInc m) (tagLiftTensor A z C true) S (boundaryLegs (thetaMArmInc m) S) := by
  let U : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => mArmSite i ∈ S)
  have hUmem : U ∈ mBothHubMasks P :=
    Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨hSP, h0S, h1S⟩, rfl⟩
  have hBdry := thetaMArm_twoHub_bdry h0S h1S
  funext x
  let αTag : LegAssign C.Tag (Finset.univ \ U) := fun i =>
    (x ⟨(i.val, false), (hBdry i.val).1.mpr (Finset.mem_sdiff.mp i.2).2⟩).1
  let βTag : LegAssign C.Tag (Finset.univ \ U) := fun i =>
    (x ⟨(i.val, true), (hBdry i.val).2.mpr (Finset.mem_sdiff.mp i.2).2⟩).1
  let aO : LegAssign A.DL (Finset.univ \ U) := fun i =>
    (x ⟨(i.val, false), (hBdry i.val).1.mpr (Finset.mem_sdiff.mp i.2).2⟩).2
  let cO : LegAssign A.DR (Finset.univ \ U) := fun i =>
    (x ⟨(i.val, true), (hBdry i.val).2.mpr (Finset.mem_sdiff.mp i.2).2⟩).2
  rw [thetaMArm_tagCode_twoHub_eval A z C h0S h1S x U rfl hBdry αTag βTag aO cO
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) false,
      thetaMArm_tagCode_twoHub_eval A z C h0S h1S x U rfl hBdry αTag βTag aO cO
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) true]
  have hDiag : ∀ b : Bool,
      (∑ t : Fin k, ∑ u : Fin k,
        tagPartialContract (C.x t) (C.y u) U αTag βTag *
        twoHubEval A b (z.xs t b) (z.ys u b) U aO cO) =
      ∑ t : Fin k,
        tagPartialContract (C.x t) (C.y t) U αTag βTag *
        twoHubEval A b (z.xs t b) (z.ys t b) U aO cO := by
    intro b; apply Finset.sum_congr rfl; intro t _
    rw [Finset.sum_eq_single t]
    · intro u _ hne; rw [C.offDiag_zero U hUmem t u hne.symm αTag βTag, zero_mul]
    · intro h; exact absurd (Finset.mem_univ t) h
  rw [hDiag false, hDiag true]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · let t₀ : Fin k := ⟨0, Nat.pos_of_ne_zero hk0⟩
    have hConst : ∀ b : Bool,
        (∑ t : Fin k,
          tagPartialContract (C.x t) (C.y t) U αTag βTag *
          twoHubEval A b (z.xs t b) (z.ys t b) U aO cO) =
        tagPartialContract (C.x t₀) (C.y t₀) U αTag βTag *
          ∑ t : Fin k, twoHubEval A b (z.xs t b) (z.ys t b) U aO cO := by
      intro b; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro t _
      rw [C.diag_const U hUmem t t₀ αTag βTag]
    rw [hConst false, hConst true]
    apply sub_eq_zero.mp
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    change tagPartialContract (C.x t₀) (C.y t₀) U αTag βTag * linearBoundaryDiff A z U aO cO = 0
    rw [hp U hUmem aO cO, mul_zero]

private lemma thetaMArm_tagCode_srcOnly {K : Type} [Field K] {m k : ℕ}
    {P : Finset (Finset (Fin (m + 2)))}
    (A : AllowedArmPencils K m P) (z : AllowedHubTensorProduct A k)
    (C : UniversalTagCode K m k (mBothHubMasks P))
    {S : Finset (Fin (m + 2))} (hSP : S ∈ P)
    (h0S : (0 : Fin (m + 2)) ∈ S) (h1S : (1 : Fin (m + 2)) ∉ S) :
    evalSubTNK (thetaMArmInc m) (tagLiftTensor A z C false) S (boundaryLegs (thetaMArmInc m) S) =
      evalSubTNK (thetaMArmInc m) (tagLiftTensor A z C true) S (boundaryLegs (thetaMArmInc m) S) := by
  have hVal1 := thetaMArm_val1 m
  have hInc0 := thetaMArm_inc0 m
  have hInc1 := thetaMArm_inc1 m
  have hIncMidL := thetaMArm_incMidL m
  have hIncMidR := thetaMArm_incMidR m
  have hLegTouch := thetaMArm_legTouch m
  let U : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => mArmSite i ∈ S)
  have hBdry : ∀ i : Fin m,
      ((i, false) ∈ boundaryLegs (thetaMArmInc m) S ↔ i ∉ U) ∧
      ((i, true) ∈ boundaryLegs (thetaMArmInc m) S ↔ i ∈ U) := by
    intro i; simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, U]
    constructor
    · constructor
      · rintro ⟨_, ⟨e, heNot, hle⟩⟩ hiS
        rcases (hLegTouch i e).1.mp hle with rfl | rfl
        · exact heNot h0S
        · exact heNot hiS
      · intro hiNotS; exact ⟨⟨0, h0S, hInc0 i⟩, ⟨mArmSite i, hiNotS, hIncMidL i⟩⟩
    · constructor
      · rintro ⟨⟨e, heS, hle⟩, _⟩
        rcases (hLegTouch i e).2.mp hle with rfl | rfl
        · exact absurd heS h1S
        · exact heS
      · intro hiS; exact ⟨⟨mArmSite i, hiS, hIncMidR i⟩, ⟨1, h1S, hInc1 i⟩⟩
  have hBi : ∀ i : Fin m,
      (i, false) ∈ S.biUnion (thetaMArmInc m) ∧
      ((i, true) ∈ S.biUnion (thetaMArmInc m) ↔ i ∈ U) := by
    intro i
    refine ⟨Finset.mem_biUnion.mpr ⟨0, h0S, hInc0 i⟩, ?_⟩
    simp only [Finset.mem_biUnion, U, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, heS, hle⟩
      rcases (hLegTouch i e).2.mp hle with rfl | rfl
      · exact absurd heS h1S
      · exact heS
    · intro hiS; exact ⟨mArmSite i, hiS, hIncMidR i⟩
  funext x
  let τBd : ∀ i : Fin m, C.Tag i := fun i =>
    if hi : i ∈ U then (x ⟨(i, true), (hBdry i).2.mpr hi⟩).1
    else (x ⟨(i, false), (hBdry i).1.mpr hi⟩).1
  let aO : LegAssign A.DL (Finset.univ \ U) := fun i =>
    (x ⟨(i.val, false), (hBdry i.val).1.mpr (Finset.mem_sdiff.mp i.2).2⟩).2
  let cI : LegAssign A.DR U := fun i =>
    (x ⟨(i.val, true), (hBdry i.val).2.mpr i.2⟩).2
  have hEvalSrc : ∀ b : Bool,
      evalSubTNK (thetaMArmInc m) (tagLiftTensor A z C b) S (boundaryLegs (thetaMArmInc m) S) x =
        ∑ t : Fin k, C.x t τBd * srcOnlyEval A b (z.xs t b) U aO cI := by
    intro b
    let W := S.biUnion (thetaMArmInc m) \ boundaryLegs (thetaMArmInc m) S
    have hWmem : ∀ i : Fin m, ((i, false) ∈ W ↔ i ∈ U) ∧ (i, true) ∉ W := by
      intro i; simp [W, hBi i, hBdry i]
    let eW : (LegAssign C.Tag U × LegAssign A.DL U) ≃ LegAssign (armWireDom A C) W :=
      { toFun := fun ⟨τI, aI⟩ l =>
          match l with
          | ⟨(i, false), hl⟩ => (τI ⟨i, (hWmem i).1.mp hl⟩, aI ⟨i, (hWmem i).1.mp hl⟩)
          | ⟨(i, true), hl⟩ => absurd hl (hWmem i).2
        invFun := fun w =>
          (fun i => (w ⟨(i.val, false), (hWmem i.val).1.mpr i.2⟩).1,
           fun i => (w ⟨(i.val, false), (hWmem i.val).1.mpr i.2⟩).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun w => by
          funext ⟨⟨i, flag⟩, hl⟩
          cases flag
          · rfl
          · exact absurd hl (hWmem i).2 }
    let eFac : (Unit ⊕ ↥U) ≃ ↥S :=
      { toFun := fun s =>
          match s with
          | Sum.inl () => ⟨0, h0S⟩
          | Sum.inr i => ⟨mArmSite i.val, (Finset.mem_filter.mp i.2).2⟩
        invFun := fun e =>
          if h0 : e.val.val = 0 then Sum.inl ()
          else if h1 : e.val.val = 1 then absurd (Fin.ext (h1.trans hVal1.symm) ▸ e.2) h1S
          else Sum.inr ⟨⟨e.val.val - 2, by have := e.val.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hEq : mArmSite ⟨e.val.val - 2, by have := e.val.isLt; omega⟩ = e.val :=
                Fin.ext (by simp [mArmSite]; omega)
              exact hEq.symm ▸ e.2⟩⟩
        left_inv := fun s => by
          rcases s with ⟨⟩ | ⟨i, hi⟩
          · simp
          · have h0 : (mArmSite i).val ≠ 0 := by dsimp only [mArmSite]; omega
            have h1 : (mArmSite i).val ≠ 1 := by dsimp only [mArmSite]; omega
            simp only [h0, h1, ↓reduceDIte]
            exact congrArg Sum.inr (Subtype.ext (Fin.ext (by simp [mArmSite])))
        right_inv := fun e => by
          by_cases h0 : e.val.val = 0
          · simp only [h0, ↓reduceDIte]; exact Subtype.ext (Fin.ext h0.symm)
          · by_cases h1 : e.val.val = 1
            · exact absurd (Fin.ext (h1.trans hVal1.symm) ▸ e.2) h1S
            · simp only [h0, h1, ↓reduceDIte]; exact Subtype.ext (Fin.ext (by simp [mArmSite]; omega)) }
    unfold evalSubTNK
    rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
    let τStar : LegAssign C.Tag U := fun i => τBd i.val
    rw [Finset.sum_eq_single τStar]
    · unfold srcOnlyEval
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro aI _
      rw [← Equiv.prod_comp eFac, Fintype.prod_sum_type, Fintype.prod_unique]
      dsimp only [eFac, Equiv.coe_fn_mk]
      rw [tagLiftTensor_zero, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro t _
      rw [mul_assoc]
      congr 1
      · apply congrArg (C.x t); funext i
        by_cases hi : i ∈ U
        · have hnb : (i, false) ∉ boundaryLegs (thetaMArmInc m) S := fun h => ((hBdry i).1.mp h) hi
          simp only [hnb, ↓reduceDIte, eW, Equiv.coe_fn_mk, τStar]
        · have hb : (i, false) ∈ boundaryLegs (thetaMArmInc m) S := (hBdry i).1.mpr hi
          simp only [hb, hi, ↓reduceDIte, τBd]
      · congr 1
        · apply congrArg (z.xs t b); funext i
          by_cases hi : i ∈ U
          · have hnb : (i, false) ∉ boundaryLegs (thetaMArmInc m) S := fun h => ((hBdry i).1.mp h) hi
            simp only [hnb, hi, ↓reduceDIte, eW, Equiv.coe_fn_mk]
          · have hb : (i, false) ∈ boundaryLegs (thetaMArmInc m) S := (hBdry i).1.mpr hi
            simp only [hb, hi, ↓reduceDIte, aO]
        · apply Finset.prod_congr rfl; intro i _
          have hnbL : (i.val, false) ∉ boundaryLegs (thetaMArmInc m) S := fun h => ((hBdry i.val).1.mp h) i.2
          have hbR : (i.val, true) ∈ boundaryLegs (thetaMArmInc m) S := (hBdry i.val).2.mpr i.2
          rw [tagLiftTensor_arm]
          simp only [hnbL, hbR, ↓reduceDIte, eW, Equiv.coe_fn_mk, τStar, τBd, i.2, ↓reduceIte, cI]
    · intro τI _ hneτ
      apply Finset.sum_eq_zero; intro aI _
      have hEx : ∃ i : ↥U, τI i ≠ τStar i := by
        by_contra hall; push Not at hall; exact hneτ (funext hall)
      rcases hEx with ⟨i₀, hi₀⟩
      rw [← Equiv.prod_comp eFac, Fintype.prod_sum_type]
      apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero (Finset.mem_univ i₀)
      have hnbL : (i₀.val, false) ∉ boundaryLegs (thetaMArmInc m) S := fun h => ((hBdry i₀.val).1.mp h) i₀.2
      have hbR : (i₀.val, true) ∈ boundaryLegs (thetaMArmInc m) S := (hBdry i₀.val).2.mpr i₀.2
      have hi₀' : τI i₀ ≠ (x ⟨(i₀.val, true), hbR⟩).1 := by
        simpa only [τStar, τBd, i₀.2, ↓reduceDIte] using hi₀
      dsimp only [eFac, Equiv.coe_fn_mk]
      rw [tagLiftTensor_arm]
      simp only [hnbL, hbR, ↓reduceDIte, eW, Equiv.coe_fn_mk, hi₀', ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ τStar) h
  rw [hEvalSrc false, hEvalSrc true]
  apply Finset.sum_congr rfl; intro t _
  rw [z.src_ok t S hSP h0S h1S aO cI]

private lemma thetaMArm_tagCode_snkOnly {K : Type} [Field K] {m k : ℕ}
    {P : Finset (Finset (Fin (m + 2)))}
    (A : AllowedArmPencils K m P) (z : AllowedHubTensorProduct A k)
    (C : UniversalTagCode K m k (mBothHubMasks P))
    {S : Finset (Fin (m + 2))} (hSP : S ∈ P)
    (h0S : (0 : Fin (m + 2)) ∉ S) (h1S : (1 : Fin (m + 2)) ∈ S) :
    evalSubTNK (thetaMArmInc m) (tagLiftTensor A z C false) S (boundaryLegs (thetaMArmInc m) S) =
      evalSubTNK (thetaMArmInc m) (tagLiftTensor A z C true) S (boundaryLegs (thetaMArmInc m) S) := by
  have hVal1 := thetaMArm_val1 m
  have hInc0 := thetaMArm_inc0 m
  have hInc1 := thetaMArm_inc1 m
  have hIncMidL := thetaMArm_incMidL m
  have hIncMidR := thetaMArm_incMidR m
  have hLegTouch := thetaMArm_legTouch m
  let U : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => mArmSite i ∈ S)
  have hBdry : ∀ i : Fin m,
      ((i, false) ∈ boundaryLegs (thetaMArmInc m) S ↔ i ∈ U) ∧
      ((i, true) ∈ boundaryLegs (thetaMArmInc m) S ↔ i ∉ U) := by
    intro i; simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, U]
    constructor
    · constructor
      · rintro ⟨⟨e, heS, hle⟩, _⟩
        rcases (hLegTouch i e).1.mp hle with rfl | rfl
        · exact absurd heS h0S
        · exact heS
      · intro hiS; exact ⟨⟨mArmSite i, hiS, hIncMidL i⟩, ⟨0, h0S, hInc0 i⟩⟩
    · constructor
      · rintro ⟨_, ⟨e, heNot, hle⟩⟩ hiS
        rcases (hLegTouch i e).2.mp hle with rfl | rfl
        · exact heNot h1S
        · exact heNot hiS
      · intro hiNotS; exact ⟨⟨1, h1S, hInc1 i⟩, ⟨mArmSite i, hiNotS, hIncMidR i⟩⟩
  have hBi : ∀ i : Fin m,
      ((i, false) ∈ S.biUnion (thetaMArmInc m) ↔ i ∈ U) ∧
      (i, true) ∈ S.biUnion (thetaMArmInc m) := by
    intro i
    refine ⟨?_, Finset.mem_biUnion.mpr ⟨1, h1S, hInc1 i⟩⟩
    simp only [Finset.mem_biUnion, U, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, heS, hle⟩
      rcases (hLegTouch i e).1.mp hle with rfl | rfl
      · exact absurd heS h0S
      · exact heS
    · intro hiS; exact ⟨mArmSite i, hiS, hIncMidL i⟩
  funext x
  let τBd : ∀ i : Fin m, C.Tag i := fun i =>
    if hi : i ∈ U then (x ⟨(i, false), (hBdry i).1.mpr hi⟩).1
    else (x ⟨(i, true), (hBdry i).2.mpr hi⟩).1
  let aI : LegAssign A.DL U := fun i =>
    (x ⟨(i.val, false), (hBdry i.val).1.mpr i.2⟩).2
  let cO : LegAssign A.DR (Finset.univ \ U) := fun i =>
    (x ⟨(i.val, true), (hBdry i.val).2.mpr (Finset.mem_sdiff.mp i.2).2⟩).2
  have hEvalSnk : ∀ b : Bool,
      evalSubTNK (thetaMArmInc m) (tagLiftTensor A z C b) S (boundaryLegs (thetaMArmInc m) S) x =
        ∑ u : Fin k, C.y u τBd * snkOnlyEval A b (z.ys u b) U aI cO := by
    intro b
    let W := S.biUnion (thetaMArmInc m) \ boundaryLegs (thetaMArmInc m) S
    have hWmem : ∀ i : Fin m, (i, false) ∉ W ∧ ((i, true) ∈ W ↔ i ∈ U) := by
      intro i; simp [W, hBi i, hBdry i]
    let eW : (LegAssign C.Tag U × LegAssign A.DR U) ≃ LegAssign (armWireDom A C) W :=
      { toFun := fun ⟨τI, cI⟩ l =>
          match l with
          | ⟨(i, false), hl⟩ => absurd hl (hWmem i).1
          | ⟨(i, true), hl⟩ => (τI ⟨i, (hWmem i).2.mp hl⟩, cI ⟨i, (hWmem i).2.mp hl⟩)
        invFun := fun w =>
          (fun i => (w ⟨(i.val, true), (hWmem i.val).2.mpr i.2⟩).1,
           fun i => (w ⟨(i.val, true), (hWmem i.val).2.mpr i.2⟩).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun w => by
          funext ⟨⟨i, flag⟩, hl⟩
          cases flag
          · exact absurd hl (hWmem i).1
          · rfl }
    let eFac : (Unit ⊕ ↥U) ≃ ↥S :=
      { toFun := fun s =>
          match s with
          | Sum.inl () => ⟨1, h1S⟩
          | Sum.inr i => ⟨mArmSite i.val, (Finset.mem_filter.mp i.2).2⟩
        invFun := fun e =>
          if h0 : e.val.val = 0 then absurd ((show e.val = 0 from Fin.ext h0) ▸ e.2) h0S
          else if h1 : e.val.val = 1 then Sum.inl ()
          else Sum.inr ⟨⟨e.val.val - 2, by have := e.val.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hEq : mArmSite ⟨e.val.val - 2, by have := e.val.isLt; omega⟩ = e.val :=
                Fin.ext (by simp [mArmSite]; omega)
              exact hEq.symm ▸ e.2⟩⟩
        left_inv := fun s => by
          rcases s with ⟨⟩ | ⟨i, hi⟩
          · simp only [hVal1, one_ne_zero, ↓reduceDIte]
          · have h0 : (mArmSite i).val ≠ 0 := by dsimp only [mArmSite]; omega
            have h1 : (mArmSite i).val ≠ 1 := by dsimp only [mArmSite]; omega
            simp only [h0, h1, ↓reduceDIte]
            exact congrArg Sum.inr (Subtype.ext (Fin.ext (by simp [mArmSite])))
        right_inv := fun e => by
          by_cases h0 : e.val.val = 0
          · exact absurd ((show e.val = 0 from Fin.ext h0) ▸ e.2) h0S
          · by_cases h1 : e.val.val = 1
            · simp only [h1, ↓reduceDIte]; exact Subtype.ext (Fin.ext (hVal1.trans h1.symm))
            · simp only [h0, h1, ↓reduceDIte]; exact Subtype.ext (Fin.ext (by simp [mArmSite]; omega)) }
    unfold evalSubTNK
    rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
    let τStar : LegAssign C.Tag U := fun i => τBd i.val
    rw [Finset.sum_eq_single τStar]
    · unfold snkOnlyEval
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro cI _
      rw [← Equiv.prod_comp eFac, Fintype.prod_sum_type, Fintype.prod_unique]
      dsimp only [eFac, Equiv.coe_fn_mk]
      rw [tagLiftTensor_one, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro u _
      rw [mul_assoc]
      congr 1
      · apply congrArg (C.y u); funext i
        by_cases hi : i ∈ U
        · have hnb : (i, true) ∉ boundaryLegs (thetaMArmInc m) S := fun h => ((hBdry i).2.mp h) hi
          simp only [hnb, ↓reduceDIte, eW, Equiv.coe_fn_mk, τStar]
        · have hb : (i, true) ∈ boundaryLegs (thetaMArmInc m) S := (hBdry i).2.mpr hi
          simp only [hb, hi, ↓reduceDIte, τBd]
      · congr 1
        · apply congrArg (z.ys u b); funext i
          by_cases hi : i ∈ U
          · have hnb : (i, true) ∉ boundaryLegs (thetaMArmInc m) S := fun h => ((hBdry i).2.mp h) hi
            simp only [hnb, hi, ↓reduceDIte, eW, Equiv.coe_fn_mk]
          · have hb : (i, true) ∈ boundaryLegs (thetaMArmInc m) S := (hBdry i).2.mpr hi
            simp only [hb, hi, ↓reduceDIte, cO]
        · apply Finset.prod_congr rfl; intro i _
          have hbL : (i.val, false) ∈ boundaryLegs (thetaMArmInc m) S := (hBdry i.val).1.mpr i.2
          have hnbR : (i.val, true) ∉ boundaryLegs (thetaMArmInc m) S := fun h => ((hBdry i.val).2.mp h) i.2
          rw [tagLiftTensor_arm]
          simp only [hbL, hnbR, ↓reduceDIte, eW, Equiv.coe_fn_mk, τStar, τBd, i.2, ↓reduceIte, aI]
    · intro τI _ hneτ
      apply Finset.sum_eq_zero; intro cI _
      have hEx : ∃ i : ↥U, τI i ≠ τStar i := by
        by_contra hall; push Not at hall; exact hneτ (funext hall)
      rcases hEx with ⟨i₀, hi₀⟩
      rw [← Equiv.prod_comp eFac, Fintype.prod_sum_type]
      apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero (Finset.mem_univ i₀)
      have hbL : (i₀.val, false) ∈ boundaryLegs (thetaMArmInc m) S := (hBdry i₀.val).1.mpr i₀.2
      have hnbR : (i₀.val, true) ∉ boundaryLegs (thetaMArmInc m) S := fun h => ((hBdry i₀.val).2.mp h) i₀.2
      have hi₀' : (x ⟨(i₀.val, false), hbL⟩).1 ≠ τI i₀ := by
        simpa only [τStar, τBd, i₀.2, ↓reduceDIte] using hi₀.symm
      dsimp only [eFac, Equiv.coe_fn_mk]
      rw [tagLiftTensor_arm]
      simp only [hbL, hnbR, ↓reduceDIte, eW, Equiv.coe_fn_mk, hi₀', ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ τStar) h
  rw [hEvalSnk false, hEvalSnk true]
  apply Finset.sum_congr rfl; intro u _
  rw [z.snk_ok u S hSP h1S h0S aI cO]

private lemma thetaMArm_tagCode_full {K : Type} [Field K] {m k : ℕ}
    {P : Finset (Finset (Fin (m + 2)))}
    (A : AllowedArmPencils K m P) (z : AllowedHubTensorProduct A k)
    (C : UniversalTagCode K m k (mBothHubMasks P))
    (ht : linearTargetDiff A z ≠ 0) :
    evalFullTNK (thetaMArmInc m) (tagLiftTensor A z C false) ∅ ≠
      evalFullTNK (thetaMArmInc m) (tagLiftTensor A z C true) ∅ := by
  have hVal1 := thetaMArm_val1 m
  have hInc0 := thetaMArm_inc0 m
  have hInc1 := thetaMArm_inc1 m
  rw [hnTensorK_empty_ne_iff]
  have hEvalFull : ∀ b : Bool,
      evalFullTNK (thetaMArmInc m) (tagLiftTensor A z C b) ∅ emptyLegAssign =
        ∑ t : Fin k, ∑ u : Fin k,
          fullTagContract (C.x t) (C.y u) * fullHubEval A b (z.xs t b) (z.ys u b) := by
    intro b
    have hBi : (Finset.univ : Finset (Fin (m + 2))).biUnion (thetaMArmInc m) \ ∅ = Finset.univ := by
      ext ⟨i, flag⟩
      simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.notMem_empty, not_false_eq_true, and_true, iff_true]
      cases flag
      · exact ⟨0, hInc0 i⟩
      · exact ⟨1, hInc1 i⟩
    let W := (Finset.univ : Finset (Fin (m + 2))).biUnion (thetaMArmInc m) \ ∅
    let eW : (((∀ i : Fin m, C.Tag i) × (∀ i : Fin m, C.Tag i)) ×
        ((∀ i : Fin m, A.DL i) × (∀ i : Fin m, A.DR i))) ≃ LegAssign (armWireDom A C) W :=
      { toFun := fun ⟨⟨τL, τR⟩, ⟨a, c⟩⟩ l =>
          match l with
          | ⟨(i, false), _⟩ => (τL i, a i)
          | ⟨(i, true), _⟩ => (τR i, c i)
        invFun := fun w =>
          ((fun i => (w ⟨(i, false), by dsimp only [W]; rw [hBi]; exact Finset.mem_univ _⟩).1,
            fun i => (w ⟨(i, true), by dsimp only [W]; rw [hBi]; exact Finset.mem_univ _⟩).1),
           (fun i => (w ⟨(i, false), by dsimp only [W]; rw [hBi]; exact Finset.mem_univ _⟩).2,
            fun i => (w ⟨(i, true), by dsimp only [W]; rw [hBi]; exact Finset.mem_univ _⟩).2))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun w => by funext ⟨⟨i, flag⟩, _⟩; cases flag <;> rfl }
    let eFac : (Bool ⊕ Fin m) ≃ ↥(Finset.univ : Finset (Fin (m + 2))) :=
      { toFun := fun s =>
          match s with
          | Sum.inl false => ⟨0, Finset.mem_univ _⟩
          | Sum.inl true => ⟨1, Finset.mem_univ _⟩
          | Sum.inr i => ⟨mArmSite i, Finset.mem_univ _⟩
        invFun := fun e =>
          if h0 : e.val.val = 0 then Sum.inl false
          else if h1 : e.val.val = 1 then Sum.inl true
          else Sum.inr ⟨e.val.val - 2, by have := e.val.isLt; omega⟩
        left_inv := fun s => by
          rcases s with b' | i
          · cases b'
            · simp
            · simp only [hVal1, one_ne_zero, ↓reduceDIte]
          · have h0 : (mArmSite i).val ≠ 0 := by dsimp only [mArmSite]; omega
            have h1 : (mArmSite i).val ≠ 1 := by dsimp only [mArmSite]; omega
            simp only [h0, h1, ↓reduceDIte]; exact congrArg Sum.inr (Fin.ext (by simp [mArmSite]))
        right_inv := fun e => by
          by_cases h0 : e.val.val = 0
          · simp only [h0, ↓reduceDIte]; exact Subtype.ext (Fin.ext h0.symm)
          · by_cases h1 : e.val.val = 1
            · simp only [h1, ↓reduceDIte]; exact Subtype.ext (Fin.ext (hVal1.trans h1.symm))
            · simp only [h0, h1, ↓reduceDIte]; exact Subtype.ext (Fin.ext (by simp [mArmSite]; omega)) }
    unfold evalFullTNK evalSubTNK
    rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hCollapse :
        (∑ τL : (∀ i : Fin m, C.Tag i), ∑ τR : (∀ i : Fin m, C.Tag i),
          ∑ a : (∀ i : Fin m, A.DL i), ∑ c : (∀ i : Fin m, A.DR i),
            ∏ e : ↥(Finset.univ : Finset (Fin (m + 2))), tagLiftTensor A z C b e.val (fun l =>
              if h : l.val ∈ (∅ : Finset (Fin m × Bool)) then emptyLegAssign ⟨l.val, h⟩
              else eW ((τL, τR), (a, c)) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
        ∑ τL : (∀ i : Fin m, C.Tag i), ∑ a : (∀ i : Fin m, A.DL i), ∑ c : (∀ i : Fin m, A.DR i),
          (∑ t : Fin k, C.x t τL * z.xs t b a) *
          (∑ u : Fin k, C.y u τL * z.ys u b c) *
          ∏ i : Fin m, A.armMat b i (a i) (c i) := by
      apply Finset.sum_congr rfl; intro τL _
      rw [Finset.sum_eq_single τL]
      · apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro c _
        rw [← Equiv.prod_comp eFac, Fintype.prod_sum_type, Fintype.prod_bool]
        dsimp only [eFac, Equiv.coe_fn_mk]
        congr 1
        · rw [mul_comm]
          refine congrArg₂ (· * ·) ?_ ?_
          · rw [tagLiftTensor_zero]
            simp only [Finset.notMem_empty, ↓reduceDIte, eW, Equiv.coe_fn_mk]
          · rw [tagLiftTensor_one]
            simp only [Finset.notMem_empty, ↓reduceDIte, eW, Equiv.coe_fn_mk]
        · apply Finset.prod_congr rfl; intro i _
          rw [tagLiftTensor_arm]
          simp only [Finset.notMem_empty, ↓reduceDIte, eW, Equiv.coe_fn_mk, ↓reduceIte]
      · intro τR _ hneR
        apply Finset.sum_eq_zero; intro a _
        apply Finset.sum_eq_zero; intro c _
        have hEx : ∃ i : Fin m, τL i ≠ τR i := by
          by_contra hall; push Not at hall; exact hneR (funext hall).symm
        rcases hEx with ⟨i₀, hi₀⟩
        rw [← Equiv.prod_comp eFac, Fintype.prod_sum_type]
        apply mul_eq_zero_of_right
        apply Finset.prod_eq_zero (Finset.mem_univ i₀)
        dsimp only [eFac, Equiv.coe_fn_mk]
        rw [tagLiftTensor_arm]
        simp only [Finset.notMem_empty, ↓reduceDIte, eW, Equiv.coe_fn_mk, hi₀, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ τL) h
    rw [hCollapse]
    unfold fullTagContract fullHubEval
    exact sum_prod_interchange C.x C.y (fun t a => z.xs t b a) (fun u c => z.ys u b c)
      (fun a c => ∏ i : Fin m, A.armMat b i (a i) (c i))
  rcases C.full_diag_const with ⟨c, hcNe, hcEq⟩
  have hSimp : ∀ b : Bool,
      evalFullTNK (thetaMArmInc m) (tagLiftTensor A z C b) ∅ emptyLegAssign =
        c * ∑ t : Fin k, fullHubEval A b (z.xs t b) (z.ys t b) := by
    intro b
    rw [hEvalFull b, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro t _
    rw [Finset.sum_eq_single t]
    · rw [hcEq t]
    · intro u _ hne; rw [C.full_offDiag_zero t u hne.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ t) h
  rw [hSimp false, hSimp true]
  intro hEq
  have hDiff0 : c * linearTargetDiff A z = 0 := by
    unfold linearTargetDiff
    rw [Finset.sum_sub_distrib, mul_sub, hEq, sub_self]
  exact ht ((mul_eq_zero.mp hDiff0).resolve_left hcNe)

/-- **Master Tag-Code Lift Theorem (`thetaMArm_tagCode_lift`):**
Given fixed arm pencils `A`, a rank-`k` hub tensor `z = ∑_{t < k} x^t ⊗ y^t` annihilating all
two-hub boundary differences with nonzero target difference, and ANY `UniversalTagCode` for
`mBothHubMasks P`, tensoring `A` with tag identities produces a genuine separating twin on
`thetaMArmInc m` with wire dimensions `|Tag i| * |DL i|` and `|Tag i| * |DR i|`! -/
theorem thetaMArm_tagCode_lift {K : Type} [Field K] {m k : ℕ}
    {P : Finset (Finset (Fin (m + 2)))}
    (hConn : ∀ S ∈ P, IsFactorConn (thetaMArmInc m) S)
    (A : AllowedArmPencils K m P) (z : AllowedHubTensorProduct A k)
    (C : UniversalTagCode K m k (mBothHubMasks P))
    (hp : ∀ U ∈ mBothHubMasks P, ∀ aO cO, linearBoundaryDiff A z U aO cO = 0)
    (ht : linearTargetDiff A z ≠ 0) :
    ∃ (T₀ T₁ : ∀ e : Fin (m + 2),
        HNTensorK K (armWireDom A C) (thetaMArmInc m e)),
      (∀ S ∈ P, evalSubTNK (thetaMArmInc m) T₀ S (boundaryLegs (thetaMArmInc m) S) =
        evalSubTNK (thetaMArmInc m) T₁ S (boundaryLegs (thetaMArmInc m) S)) ∧
      evalFullTNK (thetaMArmInc m) T₀ ∅ ≠ evalFullTNK (thetaMArmInc m) T₁ ∅ := by
  refine ⟨tagLiftTensor A z C false, tagLiftTensor A z C true, ?_,
    thetaMArm_tagCode_full A z C ht⟩
  intro S hSP
  by_cases h0S : (0 : Fin (m + 2)) ∈ S
  · by_cases h1S : (1 : Fin (m + 2)) ∈ S
    · exact thetaMArm_tagCode_twoHub A z C hp hSP h0S h1S
    · exact thetaMArm_tagCode_srcOnly A z C hSP h0S h1S
  · by_cases h1S : (1 : Fin (m + 2)) ∈ S
    · exact thetaMArm_tagCode_snkOnly A z C hSP h0S h1S
    · -- Neither hub in `S`: by connectedness, `S = {mArmSite i₀}`!
      have hVal1 := thetaMArm_val1 m
      have hLegTouch := thetaMArm_legTouch m
      rcases (hConn S hSP).1 with ⟨e₀, he₀S⟩
      have hSing : S = {e₀} := by
        ext e; simp only [Finset.mem_singleton]
        constructor
        · intro he
          have hp := (hConn S hSP).2 e₀ he₀S e he
          clear he
          induction hp with
          | refl => rfl
          | @tail a b _ hab ih =>
            rcases hab with ⟨haS, hbS, ⟨⟨i, flag⟩, hl⟩⟩
            have hla := (Finset.mem_inter.mp hl).1
            have hlb := (Finset.mem_inter.mp hl).2
            cases flag
            · rcases (hLegTouch i a).1.mp hla with rfl | rfl
              · exact absurd haS h0S
              · rcases (hLegTouch i b).1.mp hlb with rfl | rfl
                · exact absurd hbS h0S
                · exact ih
            · rcases (hLegTouch i a).2.mp hla with rfl | rfl
              · exact absurd haS h1S
              · rcases (hLegTouch i b).2.mp hlb with rfl | rfl
                · exact absurd hbS h1S
                · exact ih
        · rintro rfl; exact he₀S
      subst hSing
      have h0ne : e₀.val ≠ 0 := fun h => h0S ((show e₀ = 0 from Fin.ext h) ▸ Finset.mem_singleton_self e₀)
      have h1ne : e₀.val ≠ 1 := fun h => h1S (Fin.ext (h.trans hVal1.symm) ▸ Finset.mem_singleton_self e₀)
      let i₀ : Fin m := ⟨e₀.val - 2, by have := e₀.isLt; omega⟩
      have he₀Eq : e₀ = mArmSite i₀ := Fin.ext (by simp [mArmSite, i₀]; omega)
      have hArmEq : A.armMat false i₀ = A.armMat true i₀ := A.singleton_eq i₀ (he₀Eq ▸ hSP)
      funext x; unfold evalSubTNK
      apply Finset.sum_congr rfl; intro w _
      apply Finset.prod_congr rfl; intro e _
      have heSub : e = ⟨e₀, Finset.mem_singleton_self e₀⟩ := Subtype.ext (Finset.mem_singleton.mp e.2)
      rw [heSub]
      simp only [tagLiftTensor, h0ne, h1ne, ↓reduceDIte]
      change (if _ then A.armMat false i₀ _ _ else 0) = (if _ then A.armMat true i₀ _ _ else 0)
      rw [hArmEq]

/-- **HEADLINE THEOREM 3B (`thetaMArm_shareCode_lift`):**
General `m`-arm additive `ZMod k` share-code lift over any characteristic-0 field `K`:
if the two-hub contracted arm masks are nonempty and pairwise intersecting, any rank-`k`
linearized hub tensor annihilating all two-hub boundaries with nonzero target difference lifts
to a genuine separating twin on `Θ(2, ..., 2)` (`thetaMArmInc m`)! -/
theorem thetaMArm_shareCode_lift {K : Type} [Field K] [CharZero K] {m k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k)
    {P : Finset (Finset (Fin (m + 2)))}
    (hConn : ∀ S ∈ P, IsFactorConn (thetaMArmInc m) S)
    (hNE : ∀ U ∈ mBothHubMasks P, U.Nonempty)
    (hInt : ∀ U ∈ mBothHubMasks P, ∀ V ∈ mBothHubMasks P, (U ∩ V).Nonempty)
    (A : AllowedArmPencils K m P) (z : AllowedHubTensorProduct A k)
    (hp : ∀ U ∈ mBothHubMasks P, ∀ aO cO, linearBoundaryDiff A z U aO cO = 0)
    (ht : linearTargetDiff A z ≠ 0) :
    ¬ HyperTNEntailsK K (thetaMArmInc m) (exactPremSet (thetaMArmInc m) P) := by
  rcases exists_shareCode_of_pairwiseIntersecting (K := K) hm hk (mBothHubMasks P) hNE hInt with ⟨C⟩
  rcases thetaMArm_tagCode_lift hConn A z C hp ht with ⟨T₀, T₁, hPrem, hSep⟩
  intro hEnt
  exact hSep ((hyperTNEntailsK_exactPremSet_iff K (thetaMArmInc m) P).mp hEnt _ T₀ T₁ hPrem)

/-- Leg equivalence between `Fin 3 × Bool` (`thetaMArmInc 3`) and `Fin 6` (`theta222Inc`). -/
def theta3LegEquiv : (Fin 3 × Bool) ≃ Fin 6 where
  toFun p := if p.2 then armRightLeg p.1 else armLeftLeg p.1
  invFun l :=
    match l with
    | 0 => (0, false) | 1 => (1, false) | 2 => (2, false)
    | 3 => (0, true)  | 4 => (1, true)  | 5 => (2, true)
  left_inv p := by rcases p with ⟨i, b⟩; fin_cases i <;> cases b <;> rfl
  right_inv l := by fin_cases l <;> rfl

lemma theta3_inc_equiv (e : Fin 5) :
    (thetaMArmInc 3 e).map theta3LegEquiv.toEmbedding = theta222Inc e := by
  fin_cases e <;> decide

/-- **HEADLINE THEOREM 3C (`theta_thresholdCode_lift`):**
On `Θ(2,2,2)` (`theta222Inc`) over any characteristic-0 field `K`, given fixed arm pencils `A`
and a rank-`k` (`1 ≤ k`) hub tensor `z = ∑_{t < k} x^t ⊗ y^t` annihilating all two-hub boundary
differences with nonzero target difference, if all two-hub masks are nonempty and pairwise
intersecting, then `TwinLE K theta222Inc P ((k + 1) * maxLegDim A)` holds! -/
theorem theta_thresholdCode_lift {K : Type} [Field K] [CharZero K] {k : ℕ} (hk : 1 ≤ k)
    {P : Finset (Finset (Fin 5))}
    (hConn : ∀ S ∈ P, IsFactorConn (thetaMArmInc 3) S)
    (hNE : ∀ U ∈ mBothHubMasks P, U.Nonempty)
    (hInt : ∀ U ∈ mBothHubMasks P, ∀ V ∈ mBothHubMasks P, (U ∩ V).Nonempty)
    (A : AllowedArmPencils K 3 P) (z : AllowedHubTensorProduct A k)
    (hp : ∀ U ∈ mBothHubMasks P, ∀ aO cO, linearBoundaryDiff A z U aO cO = 0)
    (ht : linearTargetDiff A z ≠ 0) :
    TwinLE K theta222Inc P ((k + 1) * maxLegDim A) := by
  rcases exists_ternaryThresholdCode (K := K) hk (mBothHubMasks P) hNE hInt with ⟨C, hCardC⟩
  rcases thetaMArm_tagCode_lift hConn A z C hp ht with ⟨T₀, T₁, hPrem, hSep⟩
  have hTwinM : TwinLE K (thetaMArmInc 3) P ((k + 1) * maxLegDim A) := by
    refine ⟨armWireDom A C, fun _ => inferInstance, fun _ => inferInstance, ?_, T₀, T₁, hPrem, hSep⟩
    intro ⟨i, flag⟩
    have hLeSup : max (Fintype.card (A.DL i)) (Fintype.card (A.DR i)) ≤ maxLegDim A :=
      Finset.le_sup (f := fun j : Fin 3 => max (Fintype.card (A.DL j)) (Fintype.card (A.DR j))) (Finset.mem_univ i)
    cases flag
    · change Fintype.card (C.Tag i × A.DL i) ≤ (k + 1) * maxLegDim A
      rw [Fintype.card_prod]
      exact Nat.mul_le_mul (hCardC i) (le_trans (le_max_left _ _) hLeSup)
    · change Fintype.card (C.Tag i × A.DR i) ≤ (k + 1) * maxLegDim A
      rw [Fintype.card_prod]
      exact Nat.mul_le_mul (hCardC i) (le_trans (le_max_right _ _) hLeSup)
  have hPId : P = P.image (fun S => S.map (Equiv.refl (Fin 5)).toEmbedding) := by
    ext S; simp
  exact twinLE_of_graphIso (Equiv.refl (Fin 5)) theta3LegEquiv theta3_inc_equiv hPId hTwinM

end ThetaTagCodes

/-! ==========================================================================
## Part 4 — Separate-Hub `Θ(2,2,2)` Reversible Constraint-Graph, Signed-Count Twin, & DFA Zero-Test
========================================================================== -/

section SeparateHubShiftEngine

/-- Separate-hub condition on `Θ(2,2,2)`: no premise contains both hub `0` and hub `1`. -/
def SeparateHubs (P : Finset (Finset (Fin 5))) : Prop :=
  ∀ A ∈ P, ¬ ((0 : Fin 5) ∈ A ∧ (1 : Fin 5) ∈ A)

/-- Partial-shift + unit-arm shape on the three arms of `Θ(2,2,2)`. Each arm carries finite
partial-shift input/output index types `InIdx a, OutIdx a` with partial bijections `mapArm b a`,
plus flags `isUnit a` (commuting invertible factor `(I, M_a)`) and `isFixed a` (observed arm). -/
structure PartialShiftShape where
  InIdx : Fin 3 → Type
  OutIdx : Fin 3 → Type
  instFinIn : ∀ a, Fintype (InIdx a)
  instDecIn : ∀ a, DecidableEq (InIdx a)
  instFinOut : ∀ a, Fintype (OutIdx a)
  instDecOut : ∀ a, DecidableEq (OutIdx a)
  mapArm : Bool → ∀ a : Fin 3, InIdx a → Option (OutIdx a)
  mapArm_inj : ∀ b a i₁ i₂ j, mapArm b a i₁ = some j → mapArm b a i₂ = some j → i₁ = i₂
  isUnit : Fin 3 → Bool
  isFixed : Fin 3 → Bool
  fixed_spec : ∀ a, isFixed a = true → isUnit a = false ∧ mapArm false a = mapArm true a

attribute [instance] PartialShiftShape.instFinIn PartialShiftShape.instDecIn
  PartialShiftShape.instFinOut PartialShiftShape.instDecOut

abbrev SrcIdx (S : PartialShiftShape) : Type := ∀ a : Fin 3, S.InIdx a
abbrev SnkIdx (S : PartialShiftShape) : Type := ∀ a : Fin 3, S.OutIdx a
abbrev SrcVert (S : PartialShiftShape) : Type := Bool × SrcIdx S
abbrev SnkVert (S : PartialShiftShape) : Type := Bool × SnkIdx S

/-- Unit-arm indicator vector `e_U ∈ ℤ^3` supported on `U ∩ {a | isUnit a}`. -/
def unitInd (S : PartialShiftShape) (U : Finset (Fin 3)) : Fin 3 → ℤ :=
  fun a => if a ∈ U ∧ S.isUnit a = true then 1 else 0

/-- Source-only arm masks occurring in `P`. -/
def srcPremMasks (P : Finset (Finset (Fin 5))) : Finset (Finset (Fin 3)) :=
  (P.filter (fun A => (0 : Fin 5) ∈ A ∧ (1 : Fin 5) ∉ A)).image
    (fun A => Finset.univ.filter (fun a : Fin 3 => armSite a ∈ A))

/-- Sink-only arm masks occurring in `P`. -/
def snkPremMasks (P : Finset (Finset (Fin 5))) : Finset (Finset (Fin 3)) :=
  (P.filter (fun A => (1 : Fin 5) ∈ A ∧ (0 : Fin 5) ∉ A)).image
    (fun A => Finset.univ.filter (fun a : Fin 3 => armSite a ∈ A))

/-- Source-tuple matching predicate for source-only premise mask `U` and boundary tuple `(bdO, bdI)`. -/
def SrcMatches (S : PartialShiftShape) (U : Finset (Fin 3)) (b : Bool) (i : SrcIdx S)
    (bdO : LegAssign S.OutIdx U) (bdI : LegAssign S.InIdx (Finset.univ \ U)) : Prop :=
  (∀ a : ↥U, S.mapArm b a.val (i a.val) = some (bdO a)) ∧
  (∀ a : ↥(Finset.univ \ U), i a.val = bdI a)

/-- Sink-tuple matching predicate for sink-only premise mask `U` and boundary tuple `(bdI, bdO)`. -/
def SnkMatches (S : PartialShiftShape) (U : Finset (Fin 3)) (b : Bool) (j : SnkIdx S)
    (bdI : LegAssign S.InIdx U) (bdO : LegAssign S.OutIdx (Finset.univ \ U)) : Prop :=
  (∀ a : ↥U, S.mapArm b a.val (bdI a) = some (j a.val)) ∧
  (∀ a : ↥(Finset.univ \ U), j a.val = bdO a)

lemma SrcMatches.unique {S : PartialShiftShape} {U : Finset (Fin 3)} {b : Bool}
    {bdO : LegAssign S.OutIdx U} {bdI : LegAssign S.InIdx (Finset.univ \ U)}
    {i₁ i₂ : SrcIdx S}
    (h₁ : SrcMatches S U b i₁ bdO bdI) (h₂ : SrcMatches S U b i₂ bdO bdI) : i₁ = i₂ := by
  funext a
  by_cases ha : a ∈ U
  · exact S.mapArm_inj b a (i₁ a) (i₂ a) (bdO ⟨a, ha⟩) (h₁.1 ⟨a, ha⟩) (h₂.1 ⟨a, ha⟩)
  · have haD : a ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩
    exact (h₁.2 ⟨a, haD⟩).trans (h₂.2 ⟨a, haD⟩).symm

lemma SnkMatches.unique {S : PartialShiftShape} {U : Finset (Fin 3)} {b : Bool}
    {bdI : LegAssign S.InIdx U} {bdO : LegAssign S.OutIdx (Finset.univ \ U)}
    {j₁ j₂ : SnkIdx S}
    (h₁ : SnkMatches S U b j₁ bdI bdO) (h₂ : SnkMatches S U b j₂ bdI bdO) : j₁ = j₂ := by
  funext a
  by_cases ha : a ∈ U
  · exact Option.some.inj ((h₁.1 ⟨a, ha⟩).symm.trans (h₂.1 ⟨a, ha⟩))
  · have haD : a ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩
    exact (h₁.2 ⟨a, haD⟩).trans (h₂.2 ⟨a, haD⟩).symm

/-- Reversible source constraint-graph edges labeled by `h : Fin 3 → ℤ`. -/
def SrcEdge (S : PartialShiftShape) (P : Finset (Finset (Fin 5)))
    (p₁ p₂ : SrcVert S) (h : Fin 3 → ℤ) : Prop :=
  ∃ U ∈ srcPremMasks P, ∃ (bdO : LegAssign S.OutIdx U) (bdI : LegAssign S.InIdx (Finset.univ \ U)),
    (p₁.1 = false ∧ p₂.1 = true ∧ SrcMatches S U false p₁.2 bdO bdI ∧
      SrcMatches S U true p₂.2 bdO bdI ∧ h = -unitInd S U) ∨
    (p₁.1 = true ∧ p₂.1 = false ∧ SrcMatches S U true p₁.2 bdO bdI ∧
      SrcMatches S U false p₂.2 bdO bdI ∧ h = unitInd S U)

/-- Source zero-mark: a boundary tuple realized in world `p.1` but absent in world `!p.1`. -/
def SrcZeroMark (S : PartialShiftShape) (P : Finset (Finset (Fin 5))) (p : SrcVert S) : Prop :=
  ∃ U ∈ srcPremMasks P, ∃ (bdO : LegAssign S.OutIdx U) (bdI : LegAssign S.InIdx (Finset.univ \ U)),
    SrcMatches S U p.1 p.2 bdO bdI ∧ ¬ ∃ i' : SrcIdx S, SrcMatches S U (!p.1) i' bdO bdI

/-- Reversible sink constraint-graph edges labeled by `h : Fin 3 → ℤ`. -/
def SnkEdge (S : PartialShiftShape) (P : Finset (Finset (Fin 5)))
    (q₁ q₂ : SnkVert S) (h : Fin 3 → ℤ) : Prop :=
  ∃ U ∈ snkPremMasks P, ∃ (bdI : LegAssign S.InIdx U) (bdO : LegAssign S.OutIdx (Finset.univ \ U)),
    (q₁.1 = false ∧ q₂.1 = true ∧ SnkMatches S U false q₁.2 bdI bdO ∧
      SnkMatches S U true q₂.2 bdI bdO ∧ h = -unitInd S U) ∨
    (q₁.1 = true ∧ q₂.1 = false ∧ SnkMatches S U true q₁.2 bdI bdO ∧
      SnkMatches S U false q₂.2 bdI bdO ∧ h = unitInd S U)

/-- Sink zero-mark: a boundary tuple realized in world `q.1` but absent in world `!q.1`. -/
def SnkZeroMark (S : PartialShiftShape) (P : Finset (Finset (Fin 5))) (q : SnkVert S) : Prop :=
  ∃ U ∈ snkPremMasks P, ∃ (bdI : LegAssign S.InIdx U) (bdO : LegAssign S.OutIdx (Finset.univ \ U)),
    SnkMatches S U q.1 q.2 bdI bdO ∧ ¬ ∃ j' : SnkIdx S, SnkMatches S U (!q.1) j' bdI bdO

lemma SrcEdge.symm {S : PartialShiftShape} {P : Finset (Finset (Fin 5))}
    {p₁ p₂ : SrcVert S} {h : Fin 3 → ℤ} (he : SrcEdge S P p₁ p₂ h) :
    SrcEdge S P p₂ p₁ (-h) := by
  rcases he with ⟨U, hU, bdO, bdI, ⟨h1, h2, m1, m2, rfl⟩ | ⟨h1, h2, m1, m2, rfl⟩⟩
  · exact ⟨U, hU, bdO, bdI, Or.inr ⟨h2, h1, m2, m1, neg_neg _⟩⟩
  · exact ⟨U, hU, bdO, bdI, Or.inl ⟨h2, h1, m2, m1, rfl⟩⟩

lemma SnkEdge.symm {S : PartialShiftShape} {P : Finset (Finset (Fin 5))}
    {q₁ q₂ : SnkVert S} {h : Fin 3 → ℤ} (he : SnkEdge S P q₁ q₂ h) :
    SnkEdge S P q₂ q₁ (-h) := by
  rcases he with ⟨U, hU, bdI, bdO, ⟨h1, h2, m1, m2, rfl⟩ | ⟨h1, h2, m1, m2, rfl⟩⟩
  · exact ⟨U, hU, bdI, bdO, Or.inr ⟨h2, h1, m2, m1, neg_neg _⟩⟩
  · exact ⟨U, hU, bdI, bdO, Or.inl ⟨h2, h1, m2, m1, rfl⟩⟩

/-- Combined reversible state move on `SrcVert S × SnkVert S × (Fin 3 → ℤ)`. -/
def RevMove (S : PartialShiftShape) (P : Finset (Finset (Fin 5)))
    (st₁ st₂ : SrcVert S × SnkVert S × (Fin 3 → ℤ)) : Prop :=
  (st₁.2.1 = st₂.2.1 ∧ ∃ h, SrcEdge S P st₁.1 st₂.1 h ∧ st₂.2.2 = st₁.2.2 - h) ∨
  (st₁.1 = st₂.1 ∧ ∃ h, SnkEdge S P st₁.2.1 st₂.2.1 h ∧ st₂.2.2 = st₁.2.2 - h)

lemma RevMove.symm {S : PartialShiftShape} {P : Finset (Finset (Fin 5))}
    {st₁ st₂ : SrcVert S × SnkVert S × (Fin 3 → ℤ)} (hm : RevMove S P st₁ st₂) :
    RevMove S P st₂ st₁ := by
  rcases hm with ⟨hq, h, he, hz⟩ | ⟨hp, h, he, hz⟩
  · exact Or.inl ⟨hq.symm, -h, he.symm, by rw [hz]; abel⟩
  · exact Or.inr ⟨hp.symm, -h, he.symm, by rw [hz]; abel⟩

lemma revMove_reachable_symm {S : PartialShiftShape} {P : Finset (Finset (Fin 5))}
    {st₁ st₂ : SrcVert S × SnkVert S × (Fin 3 → ℤ)}
    (h : Relation.ReflTransGen (RevMove S P) st₁ st₂) :
    Relation.ReflTransGen (RevMove S P) st₂ st₁ := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .head hstep.symm ih

/-- Target-term validity, exponent, state, dead/live predicates, and signed class count. -/
def IsTargetTerm (S : PartialShiftShape) (b : Bool) (i : SrcIdx S) (j : SnkIdx S) : Prop :=
  ∀ a : Fin 3, S.mapArm b a (i a) = some (j a)

def targetExp (S : PartialShiftShape) (b : Bool) : Fin 3 → ℤ :=
  if b then unitInd S Finset.univ else 0

def targetState (S : PartialShiftShape) (b : Bool) (i : SrcIdx S) (j : SnkIdx S) :
    SrcVert S × SnkVert S × (Fin 3 → ℤ) :=
  ((b, i), (b, j), targetExp S b)

def SrcDead (S : PartialShiftShape) (P : Finset (Finset (Fin 5))) (p : SrcVert S) : Prop :=
  ∃ p₀, SrcZeroMark S P p₀ ∧ Relation.ReflTransGen (fun u v => ∃ h, SrcEdge S P u v h) p₀ p

def SnkDead (S : PartialShiftShape) (P : Finset (Finset (Fin 5))) (q : SnkVert S) : Prop :=
  ∃ q₀, SnkZeroMark S P q₀ ∧ Relation.ReflTransGen (fun u v => ∃ h, SnkEdge S P u v h) q₀ q

def IsLiveTerm (S : PartialShiftShape) (P : Finset (Finset (Fin 5)))
    (b : Bool) (i : SrcIdx S) (j : SnkIdx S) : Prop :=
  IsTargetTerm S b i j ∧ ¬ SrcDead S P (b, i) ∧ ¬ SnkDead S P (b, j)

open Classical in
/-- Signed count (`+1` for world `false`, `-1` for world `true`) of all live target terms
reachable from state `st` under `RevMove S P`. -/
noncomputable def signedClassCount (S : PartialShiftShape) (P : Finset (Finset (Fin 5)))
    (st : SrcVert S × SnkVert S × (Fin 3 → ℤ)) : ℤ :=
  ∑ t : Bool × SrcIdx S × SnkIdx S,
    if IsLiveTerm S P t.1 t.2.1 t.2.2 ∧
        Relation.ReflTransGen (RevMove S P) st (targetState S t.1 t.2.1 t.2.2) then
      if t.1 then (-1 : ℤ) else 1
    else 0

/-! ### 4a. Commuting Invertible Realizations & Sufficiency of Zero Signed Counts -/

/-- Integer power of an invertible matrix pair `(M, Minv)`. -/
def matZPow {K V : Type} [Field K] [Fintype V] [DecidableEq V]
    (M Minv : Matrix V V K) (z : ℤ) : Matrix V V K :=
  if 0 ≤ z then M ^ z.toNat else Minv ^ (-z).toNat

lemma matZPow_zero {K V : Type} [Field K] [Fintype V] [DecidableEq V]
    (M Minv : Matrix V V K) : matZPow M Minv 0 = 1 := by
  simp [matZPow]

lemma matZPow_one {K V : Type} [Field K] [Fintype V] [DecidableEq V]
    (M Minv : Matrix V V K) : matZPow M Minv 1 = M := by
  simp [matZPow]

lemma matZPow_add {K V : Type} [Field K] [Fintype V] [DecidableEq V]
    {M Minv : Matrix V V K} (hLR : M * Minv = 1) (hRL : Minv * M = 1) (a b : ℤ) :
    matZPow M Minv (a + b) = matZPow M Minv a * matZPow M Minv b := by
  have hPowCancelL : ∀ (m n : ℕ), M ^ m * Minv ^ n =
      if n ≤ m then M ^ (m - n) else Minv ^ (n - m) := by
    intro m; induction m with
    | zero =>
      intro n; by_cases h : n ≤ 0
      · have hn0 : n = 0 := by omega
        subst hn0; simp
      · simp [h]
    | succ m ih =>
      intro n; cases n with
      | zero => simp
      | succ n =>
        have hStep : M ^ (m + 1) * Minv ^ (n + 1) = M ^ m * Minv ^ n := by
          calc M ^ (m + 1) * Minv ^ (n + 1)
              = (M ^ m * M) * (Minv * Minv ^ n) := by rw [pow_succ, pow_succ']
            _ = M ^ m * (M * Minv) * Minv ^ n := by simp only [Matrix.mul_assoc]
            _ = M ^ m * Minv ^ n := by rw [hLR, Matrix.mul_one]
        rw [hStep, ih n]
        by_cases h : n ≤ m
        · have h1 : n + 1 ≤ m + 1 := by omega
          simp only [h, h1, ↓reduceIte, Nat.add_sub_add_right]
        · have h1 : ¬ (n + 1 ≤ m + 1) := by omega
          simp only [h, h1, ↓reduceIte, Nat.add_sub_add_right]
  have hPowCancelR : ∀ (m n : ℕ), Minv ^ m * M ^ n =
      if m ≤ n then M ^ (n - m) else Minv ^ (m - n) := by
    intro m; induction m with
    | zero =>
      intro n; simp
    | succ m ih =>
      intro n; cases n with
      | zero => simp
      | succ n =>
        have hStep : Minv ^ (m + 1) * M ^ (n + 1) = Minv ^ m * M ^ n := by
          calc Minv ^ (m + 1) * M ^ (n + 1)
              = (Minv ^ m * Minv) * (M * M ^ n) := by rw [pow_succ, pow_succ']
            _ = Minv ^ m * (Minv * M) * M ^ n := by simp only [Matrix.mul_assoc]
            _ = Minv ^ m * M ^ n := by rw [hRL, Matrix.mul_one]
        rw [hStep, ih n]
        by_cases h : m ≤ n
        · have h1 : m + 1 ≤ n + 1 := by omega
          simp only [h, h1, ↓reduceIte, Nat.add_sub_add_right]
        · have h1 : ¬ (m + 1 ≤ n + 1) := by omega
          simp only [h, h1, ↓reduceIte, Nat.add_sub_add_right]
  unfold matZPow
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have hab : 0 ≤ a + b := by omega
    simp only [ha, hb, hab, ↓reduceIte, ← pow_add]
    congr 1; omega
  · simp only [ha, hb, ↓reduceIte]
    rw [hPowCancelL]
    by_cases hab : 0 ≤ a + b
    · have hle : (-b).toNat ≤ a.toNat := by omega
      simp only [hab, hle, ↓reduceIte]
      congr 1; omega
    · have hle : ¬ ((-b).toNat ≤ a.toNat) := by omega
      simp only [hab, hle, ↓reduceIte]
      congr 1; omega
  · simp only [ha, hb, ↓reduceIte]
    rw [hPowCancelR]
    by_cases hab : 0 ≤ a + b
    · have hle : (-a).toNat ≤ b.toNat := by omega
      simp only [hab, hle, ↓reduceIte]
      congr 1; omega
    · have hle : ¬ ((-a).toNat ≤ b.toNat) := by omega
      simp only [hab, hle, ↓reduceIte]
      congr 1; omega
  · have hab : ¬ (0 ≤ a + b) := by omega
    simp only [ha, hb, hab, ↓reduceIte, ← pow_add]
    congr 1; omega

/-- A commuting invertible realization of a `PartialShiftShape` satisfying all separate-hub
constraint equations of `P` over an arbitrary field `K` (no diagonalizability needed!). -/
structure CommInvRealization (K : Type) [Field K] (S : PartialShiftShape)
    (P : Finset (Finset (Fin 5))) where
  V : Type
  instFin : Fintype V
  instDec : DecidableEq V
  M : Fin 3 → Matrix V V K
  Minv : Fin 3 → Matrix V V K
  mul_inv : ∀ a, M a * Minv a = 1
  inv_mul : ∀ a, Minv a * M a = 1
  comm : ∀ a b, M a * M b = M b * M a
  X : SrcVert S → (V → K)
  Y : SnkVert S → (V → K)
  src_edge_eq : ∀ p₁ p₂ h, SrcEdge S P p₁ p₂ h →
    X p₂ = (matZPow (M 0) (Minv 0) (h 0) * matZPow (M 1) (Minv 1) (h 1) * matZPow (M 2) (Minv 2) (h 2)) *ᵥ X p₁
  src_zero_eq : ∀ p, SrcZeroMark S P p → X p = 0
  snk_edge_eq : ∀ q₁ q₂ h, SnkEdge S P q₁ q₂ h →
    Y q₂ = Y q₁ ᵥ* (matZPow (M 0) (Minv 0) (h 0) * matZPow (M 1) (Minv 1) (h 1) * matZPow (M 2) (Minv 2) (h 2))
  snk_zero_eq : ∀ q, SnkZeroMark S P q → Y q = 0

attribute [instance] CommInvRealization.instFin CommInvRealization.instDec

/-- Monomial matrix `M^e = M_0^{e_0} M_1^{e_1} M_2^{e_2}` for a `CommInvRealization`. -/
def powM {K : Type} [Field K] {S : PartialShiftShape} {P : Finset (Finset (Fin 5))}
    (R : CommInvRealization K S P) (e : Fin 3 → ℤ) : Matrix R.V R.V K :=
  matZPow (R.M 0) (R.Minv 0) (e 0) *
  matZPow (R.M 1) (R.Minv 1) (e 1) *
  matZPow (R.M 2) (R.Minv 2) (e 2)

lemma powM_add {K : Type} [Field K] {S : PartialShiftShape} {P : Finset (Finset (Fin 5))}
    (R : CommInvRealization K S P) (e₁ e₂ : Fin 3 → ℤ) :
    powM R (e₁ + e₂) = powM R e₁ * powM R e₂ := by
  have hCommInv : ∀ a b, R.Minv a * R.M b = R.M b * R.Minv a := fun a b => by
    calc R.Minv a * R.M b = R.Minv a * (R.M b * 1) := by rw [Matrix.mul_one]
      _ = R.Minv a * (R.M b * (R.M a * R.Minv a)) := by rw [R.mul_inv a]
      _ = R.Minv a * ((R.M b * R.M a) * R.Minv a) := by simp only [Matrix.mul_assoc]
      _ = R.Minv a * ((R.M a * R.M b) * R.Minv a) := by rw [R.comm b a]
      _ = (R.Minv a * R.M a) * (R.M b * R.Minv a) := by simp only [Matrix.mul_assoc]
      _ = R.M b * R.Minv a := by rw [R.inv_mul a, Matrix.one_mul]
  have hCommInvInv : ∀ a b, R.Minv a * R.Minv b = R.Minv b * R.Minv a := fun a b => by
    calc R.Minv a * R.Minv b = (R.Minv a * R.Minv b) * 1 := (Matrix.mul_one _).symm
      _ = R.Minv a * (R.Minv b * (R.M a * R.Minv a)) := by rw [R.mul_inv a]; simp only [Matrix.mul_assoc]
      _ = R.Minv a * ((R.M a * R.Minv b) * R.Minv a) := by
            rw [← Matrix.mul_assoc (R.Minv b), hCommInv b a]
      _ = (R.Minv a * R.M a) * (R.Minv b * R.Minv a) := by simp only [Matrix.mul_assoc]
      _ = R.Minv b * R.Minv a := by rw [R.inv_mul a, Matrix.one_mul]
  have hPowComm : ∀ {A B : Matrix R.V R.V K}, A * B = B * A → ∀ m n : ℕ, A ^ m * B ^ n = B ^ n * A ^ m := by
    intro A B hAB m n
    exact Commute.pow_pow hAB m n
  have hZPowComm : ∀ a b (x y : ℤ),
      matZPow (R.M a) (R.Minv a) x * matZPow (R.M b) (R.Minv b) y =
      matZPow (R.M b) (R.Minv b) y * matZPow (R.M a) (R.Minv a) x := by
    intro a b x y
    unfold matZPow
    split_ifs
    · exact hPowComm (R.comm a b) _ _
    · exact hPowComm (hCommInv b a).symm _ _
    · exact hPowComm (hCommInv a b) _ _
    · exact hPowComm (hCommInvInv a b) _ _
  unfold powM
  simp only [Pi.add_apply]
  rw [matZPow_add (R.mul_inv 0) (R.inv_mul 0),
      matZPow_add (R.mul_inv 1) (R.inv_mul 1),
      matZPow_add (R.mul_inv 2) (R.inv_mul 2)]
  set A0 := matZPow (R.M 0) (R.Minv 0) (e₁ 0)
  set B0 := matZPow (R.M 0) (R.Minv 0) (e₂ 0)
  set A1 := matZPow (R.M 1) (R.Minv 1) (e₁ 1)
  set B1 := matZPow (R.M 1) (R.Minv 1) (e₂ 1)
  set A2 := matZPow (R.M 2) (R.Minv 2) (e₁ 2)
  set B2 := matZPow (R.M 2) (R.Minv 2) (e₂ 2)
  have c01 : B0 * A1 = A1 * B0 := hZPowComm 0 1 (e₂ 0) (e₁ 1)
  have c02 : B0 * A2 = A2 * B0 := hZPowComm 0 2 (e₂ 0) (e₁ 2)
  have c12 : B1 * A2 = A2 * B1 := hZPowComm 1 2 (e₂ 1) (e₁ 2)
  calc (A0 * B0) * (A1 * B1) * (A2 * B2)
      = A0 * (B0 * A1) * B1 * (A2 * B2) := by simp only [Matrix.mul_assoc]
    _ = A0 * (A1 * B0) * B1 * (A2 * B2) := by rw [c01]
    _ = A0 * A1 * B0 * (B1 * A2) * B2 := by simp only [Matrix.mul_assoc]
    _ = A0 * A1 * B0 * (A2 * B1) * B2 := by rw [c12]
    _ = A0 * A1 * (B0 * A2) * B1 * B2 := by simp only [Matrix.mul_assoc]
    _ = A0 * A1 * (A2 * B0) * B1 * B2 := by rw [c02]
    _ = (A0 * A1 * A2) * (B0 * B1 * B2) := by simp only [Matrix.mul_assoc]

/-- Elementary dot-product / matrix associativity helpers (API-stable across Lean versions). -/
private lemma dot_mulVec_assoc {K V : Type} [Field K] [Fintype V]
    (y x : V → K) (A B : Matrix V V K) :
    dotProduct y ((A * B) *ᵥ x) = dotProduct y (A *ᵥ (B *ᵥ x)) := by
  rw [Matrix.mulVec_mulVec]

private lemma dot_vecMul_mulVec {K V : Type} [Field K] [Fintype V]
    (y x : V → K) (A B : Matrix V V K) :
    dotProduct (y ᵥ* A) (B *ᵥ x) = dotProduct y ((A * B) *ᵥ x) := by
  simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum]
  trans (∑ i : V, ∑ j : V, ∑ k : V, y j * A j i * (B i k * x k))
  · apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    trans (∑ k : V, ∑ i : V, y j * A j i * (B i k * x k))
    · exact Finset.sum_comm
    · apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro i _; ring

/-- **HEADLINE LEMMA 4A (`shiftTerm_eq_of_reversible_move`):**
Every reversible constraint-graph move `RevMove S P st₁ st₂` preserves the scalar pairing
`dotProduct (R.Y q) (powM R z *ᵥ R.X p)` in EVERY commuting invertible realization `R` (with no
diagonalizability assumption)! -/
theorem shiftTerm_eq_of_reversible_move {K : Type} [Field K] {S : PartialShiftShape}
    {P : Finset (Finset (Fin 5))} (R : CommInvRealization K S P)
    {st₁ st₂ : SrcVert S × SnkVert S × (Fin 3 → ℤ)} (hm : RevMove S P st₁ st₂) :
    dotProduct (R.Y st₁.2.1) (powM R st₁.2.2 *ᵥ R.X st₁.1) =
      dotProduct (R.Y st₂.2.1) (powM R st₂.2.2 *ᵥ R.X st₂.1) := by
  rcases hm with ⟨hq, h, he, hz⟩ | ⟨hp, h, he, hz⟩
  · rw [← hq, hz, R.src_edge_eq st₁.1 st₂.1 h he]
    change dotProduct (R.Y st₁.2.1) (powM R st₁.2.2 *ᵥ R.X st₁.1) =
      dotProduct (R.Y st₁.2.1) (powM R (st₁.2.2 - h) *ᵥ (powM R h *ᵥ R.X st₁.1))
    rw [← dot_mulVec_assoc, ← powM_add, sub_add_cancel]
  · rw [← hp, hz, R.snk_edge_eq st₁.2.1 st₂.2.1 h he]
    change dotProduct (R.Y st₁.2.1) (powM R st₁.2.2 *ᵥ R.X st₁.1) =
      dotProduct (R.Y st₁.2.1 ᵥ* powM R h) (powM R (st₁.2.2 - h) *ᵥ R.X st₁.1)
    rw [dot_vecMul_mulVec, ← powM_add, add_sub_cancel]

open Classical in
/-- **HEADLINE THEOREM 4B (`separateHub_target_eq_of_zeroSignedCount`):**
If every reachable live target-term class has `signedClassCount = 0`, then the full target
difference vanishes for EVERY commuting invertible realization `R` over ANY field `K`! -/
theorem separateHub_target_eq_of_zeroSignedCount {K : Type} [Field K] {S : PartialShiftShape}
    {P : Finset (Finset (Fin 5))}
    (hZero : ∀ b i j, IsLiveTerm S P b i j → signedClassCount S P (targetState S b i j) = 0)
    (R : CommInvRealization K S P) :
    (∑ i : SrcIdx S, ∑ j : SnkIdx S,
      if IsTargetTerm S false i j then
        dotProduct (R.Y (false, j)) (powM R (targetExp S false) *ᵥ R.X (false, i))
      else 0) =
    (∑ i : SrcIdx S, ∑ j : SnkIdx S,
      if IsTargetTerm S true i j then
        dotProduct (R.Y (true, j)) (powM R (targetExp S true) *ᵥ R.X (true, i))
      else 0) := by
  classical
  have hSrcDead0 : ∀ p, SrcDead S P p → R.X p = 0 := by
    rintro p ⟨p₀, hp₀, hp⟩
    induction hp with
    | refl => exact R.src_zero_eq p₀ hp₀
    | @tail u v _ huv ih =>
      rcases huv with ⟨h, he⟩
      rw [R.src_edge_eq u v h he, ih, Matrix.mulVec_zero]
  have hSnkDead0 : ∀ q, SnkDead S P q → R.Y q = 0 := by
    rintro q ⟨q₀, hq₀, hq⟩
    induction hq with
    | refl => exact R.snk_zero_eq q₀ hq₀
    | @tail u v _ huv ih =>
      rcases huv with ⟨h, he⟩
      rw [R.snk_edge_eq u v h he, ih, Matrix.zero_vecMul]
  have hWalkEq : ∀ {st₁ st₂}, Relation.ReflTransGen (RevMove S P) st₁ st₂ →
      dotProduct (R.Y st₁.2.1) (powM R st₁.2.2 *ᵥ R.X st₁.1) =
        dotProduct (R.Y st₂.2.1) (powM R st₂.2.2 *ᵥ R.X st₂.1) := by
    intro st₁ st₂ hp
    induction hp with
    | refl => rfl
    | tail _ hstep ih => exact ih.trans (shiftTerm_eq_of_reversible_move R hstep)
  -- Rewrite the target difference as a single signed sum over live target terms!
  let Term := Bool × SrcIdx S × SnkIdx S
  let termVal (t : Term) : K :=
    dotProduct (R.Y (t.1, t.2.2)) (powM R (targetExp S t.1) *ᵥ R.X (t.1, t.2.1))
  let termSign (t : Term) : ℤ := if t.1 then -1 else 1
  let Live : Finset Term := Finset.univ.filter (fun t => IsLiveTerm S P t.1 t.2.1 t.2.2)
  have hDiffEq :
      (∑ i : SrcIdx S, ∑ j : SnkIdx S,
        if IsTargetTerm S false i j then
          dotProduct (R.Y (false, j)) (powM R (targetExp S false) *ᵥ R.X (false, i))
        else 0) -
      (∑ i : SrcIdx S, ∑ j : SnkIdx S,
        if IsTargetTerm S true i j then
          dotProduct (R.Y (true, j)) (powM R (targetExp S true) *ᵥ R.X (true, i))
        else 0) =
      ∑ t ∈ Live, (termSign t : K) * termVal t := by
    have hSumLive :
        (∑ t ∈ Live, (termSign t : K) * termVal t) =
        ∑ t : Term, if IsTargetTerm S t.1 t.2.1 t.2.2 then (termSign t : K) * termVal t else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro t _
      by_cases ht : IsTargetTerm S t.1 t.2.1 t.2.2
      · by_cases hL : IsLiveTerm S P t.1 t.2.1 t.2.2
        · simp only [ht, hL, ↓reduceIte]
        · simp only [ht, hL, ↓reduceIte]
          have hDead : SrcDead S P (t.1, t.2.1) ∨ SnkDead S P (t.1, t.2.2) := by
            unfold IsLiveTerm at hL; tauto
          rcases hDead with hd | hd
          · simp [termVal, hSrcDead0 _ hd]
          · simp [termVal, hSnkDead0 _ hd]
      · have hNotL : ¬ IsLiveTerm S P t.1 t.2.1 t.2.2 := fun h => ht h.1
        simp only [ht, hNotL, ↓reduceIte]
    rw [hSumLive, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    simp_rw [Fintype.sum_prod_type]
    simp only [termSign, termVal, Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_one,
      neg_mul, one_mul]
    have hNeg : (∑ i : SrcIdx S, ∑ j : SnkIdx S,
        if IsTargetTerm S true i j then
          -dotProduct (R.Y (true, j)) (powM R (targetExp S true) *ᵥ R.X (true, i))
        else 0) =
      -(∑ i : SrcIdx S, ∑ j : SnkIdx S,
        if IsTargetTerm S true i j then
          dotProduct (R.Y (true, j)) (powM R (targetExp S true) *ᵥ R.X (true, i))
        else 0) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro j _
      split_ifs <;> simp
    rw [hNeg, ← sub_eq_add_neg]
  apply sub_eq_zero.mp
  rw [hDiffEq]
  -- Partition `Live` by `RevMove`-equivalence class `classOf t : Finset Term`!
  let classOf (t : Term) : Finset Term :=
    Live.filter (fun t' => Relation.ReflTransGen (RevMove S P) (targetState S t.1 t.2.1 t.2.2)
      (targetState S t'.1 t'.2.1 t'.2.2))
  let classes : Finset (Finset Term) := Live.image classOf
  have hCover : classes.biUnion id = Live := by
    ext t; simp only [classes, Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · rintro ⟨_, ⟨_, _, rfl⟩, ht⟩; exact (Finset.mem_filter.mp ht).1
    · intro ht; exact ⟨classOf t, ⟨t, ht, rfl⟩, Finset.mem_filter.mpr ⟨ht, .refl⟩⟩
  have hDisj : Set.PairwiseDisjoint (classes : Set (Finset Term)) id := by
    intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_image.mp hC₁ with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨t₂, _, rfl⟩
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht1 ht2
    apply hne
    have hr1 := (Finset.mem_filter.mp ht1).2
    have hr2 := (Finset.mem_filter.mp ht2).2
    have h12 := hr1.trans (revMove_reachable_symm hr2)
    ext u; simp only [classOf, Finset.mem_filter]
    exact ⟨fun ⟨hu, h⟩ => ⟨hu, (revMove_reachable_symm h12).trans h⟩,
           fun ⟨hu, h⟩ => ⟨hu, h12.trans h⟩⟩
  rw [← hCover, Finset.sum_biUnion hDisj]
  apply Finset.sum_eq_zero; intro C hC
  rcases Finset.mem_image.mp hC with ⟨t₀, ht₀L, rfl⟩
  have hConst : ∀ t ∈ classOf t₀, termVal t = termVal t₀ := fun t ht =>
    (hWalkEq (Finset.mem_filter.mp ht).2).symm
  calc (∑ t ∈ classOf t₀, (termSign t : K) * termVal t)
      = ∑ t ∈ classOf t₀, (termSign t : K) * termVal t₀ :=
        Finset.sum_congr rfl (fun t ht => by rw [hConst t ht])
    _ = ((∑ t ∈ classOf t₀, termSign t : ℤ) : K) * termVal t₀ := by
        rw [← Finset.sum_mul, Int.cast_sum]
    _ = (signedClassCount S P (targetState S t₀.1 t₀.2.1 t₀.2.2) : K) * termVal t₀ := by
        congr 2
        unfold signedClassCount classOf
        rw [Finset.sum_filter, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro t _
        by_cases h1 : IsLiveTerm S P t.1 t.2.1 t.2.2 <;>
          by_cases h2 : Relation.ReflTransGen (RevMove S P) (targetState S t₀.1 t₀.2.1 t₀.2.2)
            (targetState S t.1 t.2.1 t.2.2) <;>
          simp [termSign, h1, h2]
    _ = 0 := by
        rw [hZero t₀.1 t₀.2.1 t₀.2.2 (Finset.mem_filter.mp ht₀L).2, Int.cast_zero, zero_mul]

/-! ### 4b. Elementary Subgroup Modulus Separation (Zero Smith Normal Form Needed!) -/

/-- **Elementary Subgroup Modulus Separation (`exists_modulus_separating_subgroup`):**
For ANY additive subgroup `L ≤ (Fin r → ℤ)` and ANY finite set `Bad` disjoint from `L`,
there exists a positive modulus `N > 0` such that NO `d ∈ Bad` lies in `L mod N`! -/
theorem exists_modulus_separating_subgroup {r : ℕ}
    (L : AddSubgroup (Fin r → ℤ)) (Bad : Finset (Fin r → ℤ))
    (hBad : ∀ d ∈ Bad, d ∉ L) :
    ∃ N : ℕ, 0 < N ∧ ∀ d ∈ Bad, ∀ ℓ ∈ L, ¬ (∀ a : Fin r, (N : ℤ) ∣ (d a - ℓ a)) := by
  classical
  let toQ : (Fin r → ℤ) → (Fin r → ℚ) := fun x a => (x a : ℚ)
  let S : Submodule ℚ (Fin r → ℚ) := Submodule.span ℚ (toQ '' (L : Set (Fin r → ℤ)))
  rcases Submodule.exists_isCompl S with ⟨T, hST⟩
  -- Self-contained `S ⊕ T = ⊤` linear projections (zero reliance on external projection API).
  have hDecomp : ∀ x : Fin r → ℚ, ∃ s : Fin r → ℚ, s ∈ S ∧ ∃ t : Fin r → ℚ, t ∈ T ∧ s + t = x := by
    intro x
    have hx : x ∈ S ⊔ T := by rw [hST.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨s, hs, t, ht, hst⟩
    exact ⟨s, hs, t, ht, hst⟩
  let pS (x : Fin r → ℚ) : Fin r → ℚ := (hDecomp x).choose
  let pT (x : Fin r → ℚ) : Fin r → ℚ := (hDecomp x).choose_spec.2.choose
  have hpS_mem : ∀ x, pS x ∈ S := fun x => (hDecomp x).choose_spec.1
  have hpT_mem : ∀ x, pT x ∈ T := fun x => (hDecomp x).choose_spec.2.choose_spec.1
  have hpST_eq : ∀ x, pS x + pT x = x := fun x => (hDecomp x).choose_spec.2.choose_spec.2
  have hUniq : ∀ {s₁ s₂ t₁ t₂ : Fin r → ℚ}, s₁ ∈ S → s₂ ∈ S → t₁ ∈ T → t₂ ∈ T →
      s₁ + t₁ = s₂ + t₂ → s₁ = s₂ ∧ t₁ = t₂ := by
    intro s₁ s₂ t₁ t₂ hs₁ hs₂ ht₁ ht₂ hEq
    have hDiff : s₁ - s₂ = t₂ - t₁ := by
      have := congrArg (fun v => v - s₂ - t₁) hEq
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
    have hInS : s₁ - s₂ ∈ S := S.sub_mem hs₁ hs₂
    have hInT : s₁ - s₂ ∈ T := hDiff ▸ T.sub_mem ht₂ ht₁
    have h0 : s₁ - s₂ = 0 := Submodule.disjoint_def.mp hST.disjoint (s₁ - s₂) hInS hInT
    have ht0 : t₂ - t₁ = 0 := hDiff.symm.trans h0
    exact ⟨sub_eq_zero.mp h0, (sub_eq_zero.mp ht0).symm⟩
  let πS : (Fin r → ℚ) →ₗ[ℚ] (Fin r → ℚ) :=
    { toFun := pS
      map_add' := fun x y =>
        (hUniq (hpS_mem (x + y)) (S.add_mem (hpS_mem x) (hpS_mem y))
          (hpT_mem (x + y)) (T.add_mem (hpT_mem x) (hpT_mem y))
          (by
            calc pS (x + y) + pT (x + y) = x + y := hpST_eq (x + y)
              _ = (pS x + pT x) + (pS y + pT y) := by rw [hpST_eq x, hpST_eq y]
              _ = (pS x + pS y) + (pT x + pT y) := by abel)).1
      map_smul' := fun c x =>
        (hUniq (hpS_mem (c • x)) (S.smul_mem c (hpS_mem x))
          (hpT_mem (c • x)) (T.smul_mem c (hpT_mem x))
          (by rw [hpST_eq, ← smul_add, hpST_eq])).1 }
  let πT : (Fin r → ℚ) →ₗ[ℚ] (Fin r → ℚ) :=
    { toFun := pT
      map_add' := fun x y =>
        (hUniq (hpS_mem (x + y)) (S.add_mem (hpS_mem x) (hpS_mem y))
          (hpT_mem (x + y)) (T.add_mem (hpT_mem x) (hpT_mem y))
          (by
            calc pS (x + y) + pT (x + y) = x + y := hpST_eq (x + y)
              _ = (pS x + pT x) + (pS y + pT y) := by rw [hpST_eq x, hpST_eq y]
              _ = (pS x + pS y) + (pT x + pT y) := by abel)).2
      map_smul' := fun c x =>
        (hUniq (hpS_mem (c • x)) (S.smul_mem c (hpS_mem x))
          (hpT_mem (c • x)) (T.smul_mem c (hpT_mem x))
          (by rw [hpST_eq, ← smul_add, hpST_eq])).2 }
  have hπS_of_mem : ∀ x ∈ S, πS x = x := fun x hx =>
    (hUniq (hpS_mem x) hx (hpT_mem x) T.zero_mem (by rw [hpST_eq, add_zero])).1
  have hπT_of_mem : ∀ x ∈ S, πT x = 0 := fun x hx =>
    (hUniq (hpS_mem x) hx (hpT_mem x) T.zero_mem (by rw [hpST_eq, add_zero])).2
  -- Finite-sum characterization of `S` via `Submodule.span_le` (zero `Finsupp` API!).
  let S_fin : Submodule ℚ (Fin r → ℚ) :=
    { carrier := {v | ∃ (F : Finset (Fin r → ℤ)) (c : (Fin r → ℤ) → ℚ),
        (∀ ℓ ∈ F, ℓ ∈ L) ∧ v = ∑ ℓ ∈ F, c ℓ • toQ ℓ}
      zero_mem' := ⟨∅, fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _), by simp⟩
      add_mem' := by
        rintro x y ⟨Fx, cx, hFx, rfl⟩ ⟨Fy, cy, hFy, rfl⟩
        refine ⟨Fx ∪ Fy, fun ℓ => (if ℓ ∈ Fx then cx ℓ else 0) + (if ℓ ∈ Fy then cy ℓ else 0),
          fun ℓ hℓ => (Finset.mem_union.mp hℓ).elim (hFx ℓ) (hFy ℓ), ?_⟩
        simp_rw [add_smul]
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_subset Finset.subset_union_left]
          · apply Finset.sum_congr rfl; intro ℓ hℓ; simp only [hℓ, ↓reduceIte]
          · intro ℓ _ hNot; simp only [hNot, ↓reduceIte, zero_smul]
        · rw [← Finset.sum_subset Finset.subset_union_right]
          · apply Finset.sum_congr rfl; intro ℓ hℓ; simp only [hℓ, ↓reduceIte]
          · intro ℓ _ hNot; simp only [hNot, ↓reduceIte, zero_smul]
      smul_mem' := by
        rintro a x ⟨Fx, cx, hFx, rfl⟩
        refine ⟨Fx, fun ℓ => a * cx ℓ, hFx, ?_⟩
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl; intro ℓ _; rw [smul_smul] }
  have hS_le : S ≤ S_fin := Submodule.span_le.mpr (by
    rintro _ ⟨ℓ, hℓ, rfl⟩
    exact ⟨{ℓ}, fun _ => 1, fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hℓ, by simp⟩)
  -- Step 1: single-element separation `∀ d ∉ L, ∃ N > 0, ...`!
  have hSingle : ∀ d : Fin r → ℤ, d ∉ L →
      ∃ N : ℕ, 0 < N ∧ ∀ ℓ ∈ L, ¬ (∀ a : Fin r, (N : ℤ) ∣ (d a - ℓ a)) := by
    intro d hdNotL
    by_cases hdS : toQ d ∈ S
    · -- Case B: `toQ d ∈ S`. Clear denominators of `πS` on standard basis vectors!
      have hBasisRep : ∀ j : Fin r, ∃ (F : Finset (Fin r → ℤ)) (c : (Fin r → ℤ) → ℚ),
          (∀ ℓ ∈ F, ℓ ∈ L) ∧ πS (Pi.single j (1 : ℚ)) = ∑ ℓ ∈ F, c ℓ • toQ ℓ :=
        fun j => hS_le (hpS_mem (Pi.single j (1 : ℚ)))
      let F (j : Fin r) : Finset (Fin r → ℤ) := (hBasisRep j).choose
      let c (j : Fin r) : (Fin r → ℤ) → ℚ := (hBasisRep j).choose_spec.choose
      have hFL : ∀ j, ∀ ℓ ∈ F j, ℓ ∈ L := fun j => (hBasisRep j).choose_spec.choose_spec.1
      have hFsum : ∀ j, πS (Pi.single j (1 : ℚ)) = ∑ ℓ ∈ F j, c j ℓ • toQ ℓ :=
        fun j => (hBasisRep j).choose_spec.choose_spec.2
      let D : ℕ := ∏ j : Fin r, ∏ ℓ ∈ F j, (c j ℓ).den
      have hDpos : 0 < D := Finset.prod_pos (fun j _ => Finset.prod_pos (fun ℓ _ => (c j ℓ).den_pos))
      have hDvdDen : ∀ j : Fin r, ∀ ℓ ∈ F j, (c j ℓ).den ∣ D := fun j ℓ hℓ =>
        dvd_trans (Finset.dvd_prod_of_mem (fun ℓ' => (c j ℓ').den) hℓ)
          (Finset.dvd_prod_of_mem (fun j' => ∏ ℓ' ∈ F j', (c j' ℓ').den) (Finset.mem_univ j))
      -- Key claim: for EVERY `w : Fin r → ℤ` with `toQ w ∈ S`, `(D : ℤ) • w ∈ L`!
      have hClear : ∀ w : Fin r → ℤ, toQ w ∈ S → (D : ℤ) • w ∈ L := by
        intro w hwS
        have hW : toQ w = ∑ j : Fin r, (w j : ℚ) • Pi.single j (1 : ℚ) := by
          funext a
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, toQ]
        have hExp : toQ w = ∑ j : Fin r, ∑ ℓ ∈ F j, ((w j : ℚ) * c j ℓ) • toQ ℓ := by
          conv_lhs => rw [← hπS_of_mem (toQ w) hwS, hW]
          rw [map_sum]
          apply Finset.sum_congr rfl; intro j _
          rw [map_smul, hFsum j, Finset.smul_sum]
          apply Finset.sum_congr rfl; intro ℓ _
          rw [smul_smul]
        let coeffZ (j : Fin r) (ℓ : Fin r → ℤ) : ℤ :=
          w j * (((D / (c j ℓ).den : ℕ) : ℤ) * (c j ℓ).num)
        have hCoeffQ : ∀ j : Fin r, ∀ ℓ ∈ F j,
            (D : ℚ) * ((w j : ℚ) * c j ℓ) = (coeffZ j ℓ : ℚ) := by
          intro j ℓ hℓ
          set qj : ℚ := c j ℓ
          have hdvd : qj.den ∣ D := hDvdDen j ℓ hℓ
          have hDmul : (D / qj.den) * qj.den = D := Nat.div_mul_cancel hdvd
          have hDenNe : (qj.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt qj.den_pos)
          have hNumDen : (qj.num : ℚ) / (qj.den : ℚ) = qj := Rat.num_div_den qj
          have hCastD : ((D / qj.den : ℕ) : ℚ) * (qj.den : ℚ) = (D : ℚ) := by
            exact_mod_cast hDmul
          dsimp only [coeffZ]
          push_cast
          calc (D : ℚ) * ((w j : ℚ) * qj)
              = (w j : ℚ) * (((D / qj.den : ℕ) : ℚ) * (qj.den : ℚ)) * ((qj.num : ℚ) / (qj.den : ℚ)) := by
                rw [hCastD, hNumDen]; ring
            _ = (w j : ℚ) * (((D / qj.den : ℕ) : ℚ) * (qj.num : ℚ)) := by
                field_simp [hDenNe]
        have hEqZ : (D : ℤ) • w = ∑ j : Fin r, ∑ ℓ ∈ F j, coeffZ j ℓ • ℓ := by
          funext a
          apply Int.cast_injective (α := ℚ)
          have ha := congrFun hExp a
          calc (((D : ℤ) • w) a : ℚ)
              = (D : ℚ) * toQ w a := by simp [toQ]
            _ = (D : ℚ) * (∑ j : Fin r, ∑ ℓ ∈ F j, ((w j : ℚ) * c j ℓ) * toQ ℓ a) := by
                rw [ha]; simp [Finset.sum_apply]
            _ = ∑ j : Fin r, ∑ ℓ ∈ F j, ((D : ℚ) * ((w j : ℚ) * c j ℓ)) * toQ ℓ a := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro j _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro ℓ _; ring
            _ = ∑ j : Fin r, ∑ ℓ ∈ F j, (coeffZ j ℓ : ℚ) * toQ ℓ a := by
                apply Finset.sum_congr rfl; intro j _
                apply Finset.sum_congr rfl; intro ℓ hℓ; rw [hCoeffQ j ℓ hℓ]
            _ = ((∑ j : Fin r, ∑ ℓ ∈ F j, coeffZ j ℓ • ℓ) a : ℚ) := by
                simp [toQ, Finset.sum_apply, zsmul_eq_mul]
        rw [hEqZ]
        exact sum_mem (fun j _ => sum_mem (fun ℓ hℓ => L.zsmul_mem (hFL j ℓ hℓ) (coeffZ j ℓ)))
      refine ⟨D, hDpos, fun ℓ hℓL hDiv => ?_⟩
      let w : Fin r → ℤ := fun a => (d a - ℓ a) / (D : ℤ)
      have hDw : (D : ℤ) • w = d - ℓ := by
        funext a
        simp only [Pi.smul_apply, zsmul_eq_mul, Pi.sub_apply, w]
        exact Int.mul_ediv_cancel' (hDiv a)
      have hwS : toQ w ∈ S := by
        have hℓS : toQ ℓ ∈ S := Submodule.subset_span ⟨ℓ, hℓL, rfl⟩
        have hSubS : toQ (d - ℓ) ∈ S := by
          have : toQ (d - ℓ) = toQ d - toQ ℓ := by funext a; simp [toQ]
          rw [this]; exact S.sub_mem hdS hℓS
        have hDQ : (D : ℚ) • toQ w = toQ (d - ℓ) := by
          rw [← hDw]; funext a; simp [toQ, zsmul_eq_mul]
        have hDNe : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hDpos)
        have hEqW : toQ w = (D : ℚ)⁻¹ • toQ (d - ℓ) := by
          rw [← hDQ, smul_smul, inv_mul_cancel₀ hDNe, one_smul]
        rw [hEqW]; exact S.smul_mem _ hSubS
      have hInL : d - ℓ ∈ L := hDw ▸ hClear w hwS
      have hdInL : d ∈ L := by
        have := L.add_mem hInL hℓL
        simpa [sub_add_cancel] using this
      exact hdNotL hdInL
    · -- Case A: `toQ d ∉ S`. Extract a `ℚ`-linear functional vanishing on `S` and nonzero at `toQ d`!
      have hπNe : πT (toQ d) ≠ 0 := by
        intro h0
        have hEq : pS (toQ d) = toQ d := by
          have h := hpST_eq (toQ d)
          change pS (toQ d) + πT (toQ d) = toQ d at h
          rw [h0, add_zero] at h
          exact h
        exact hdS (hEq ▸ hpS_mem (toQ d))
      have hExA : ∃ a₀ : Fin r, (πT (toQ d)) a₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hπNe (funext hall)
      rcases hExA with ⟨a₀, ha₀⟩
      let f : (Fin r → ℚ) →ₗ[ℚ] ℚ :=
        { toFun := fun x => (πT x) a₀
          map_add' := fun x y => by simp
          map_smul' := fun c x => by simp }
      let D : ℕ := ∏ j : Fin r, (f (Pi.single j (1 : ℚ))).den
      have hDpos : 0 < D := Finset.prod_pos (fun j _ => (f (Pi.single j 1)).den_pos)
      let c (j : Fin r) : ℤ := ((D / (f (Pi.single j (1 : ℚ))).den : ℕ) : ℤ) * (f (Pi.single j 1)).num
      have hDot : ∀ x : Fin r → ℤ, ((∑ j : Fin r, c j * x j : ℤ) : ℚ) = (D : ℚ) * f (toQ x) := by
        intro x
        have hX : toQ x = ∑ j : Fin r, (x j : ℚ) • Pi.single j (1 : ℚ) := by
          funext a
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, toQ]
        rw [hX, map_sum, Finset.mul_sum, Int.cast_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [map_smul, smul_eq_mul, Int.cast_mul]
        set qj : ℚ := f (Pi.single j 1)
        have hdvd : qj.den ∣ D :=
          Finset.dvd_prod_of_mem (fun j' => (f (Pi.single j' 1)).den) (Finset.mem_univ j)
        have hDmul : (D / qj.den) * qj.den = D := Nat.div_mul_cancel hdvd
        have hDenNe : (qj.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt qj.den_pos)
        have hNumDen : (qj.num : ℚ) / (qj.den : ℚ) = qj := Rat.num_div_den qj
        have hCastD : ((D / qj.den : ℕ) : ℚ) * (qj.den : ℚ) = (D : ℚ) := by exact_mod_cast hDmul
        dsimp only [c]; push_cast
        calc (((D / qj.den : ℕ) : ℚ) * (qj.num : ℚ)) * (x j : ℚ)
            = (x j : ℚ) * (((D / qj.den : ℕ) : ℚ) * (qj.den : ℚ)) * ((qj.num : ℚ) / (qj.den : ℚ)) := by
              field_simp [hDenNe]
          _ = (D : ℚ) * ((x j : ℚ) * qj) := by
              rw [hCastD, hNumDen]; ring
      let m : ℤ := ∑ j : Fin r, c j * d j
      have hmNe : m ≠ 0 := by
        intro h0
        have h0' : (∑ j : Fin r, c j * d j) = 0 := h0
        have hq : (D : ℚ) * f (toQ d) = 0 := by rw [← hDot d, h0', Int.cast_zero]
        have hDNe : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hDpos)
        exact ha₀ ((mul_eq_zero.mp hq).resolve_left hDNe)
      refine ⟨m.natAbs + 1, by omega, fun ℓ hℓL hDiv => ?_⟩
      have hℓ0 : (∑ j : Fin r, c j * ℓ j) = 0 := by
        apply Int.cast_injective (α := ℚ)
        rw [hDot ℓ, Int.cast_zero]
        have hℓS : toQ ℓ ∈ S := Submodule.subset_span ⟨ℓ, hℓL, rfl⟩
        have hf0 : f (toQ ℓ) = 0 := by
          change (πT (toQ ℓ)) a₀ = 0
          rw [hπT_of_mem (toQ ℓ) hℓS]; rfl
        rw [hf0, mul_zero]
      have hDvdM : ((m.natAbs + 1 : ℕ) : ℤ) ∣ m := by
        have hSub : m = ∑ j : Fin r, c j * (d j - ℓ j) := by
          have : (∑ j : Fin r, c j * (d j - ℓ j)) =
              (∑ j : Fin r, c j * d j) - (∑ j : Fin r, c j * ℓ j) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro j _; ring
          rw [this, hℓ0, sub_zero]
        conv_rhs => rw [hSub]
        exact Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_right (hDiv j) (c j))
      rcases hDvdM with ⟨k, hk⟩
      have hkNe : k ≠ 0 := fun h => hmNe (by rw [hk, h, mul_zero])
      have hNat : (m.natAbs + 1) * k.natAbs = m.natAbs := by
        have h := congrArg Int.natAbs hk
        rw [Int.natAbs_mul, Int.natAbs_natCast] at h
        exact h.symm
      have hkPos : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hkNe
      have hLe : m.natAbs + 1 ≤ (m.natAbs + 1) * k.natAbs := Nat.le_mul_of_pos_right _ (by omega)
      omega
  -- Step 2: take the product of the per-element moduli over `Bad`!
  let modOf (d : Fin r → ℤ) : ℕ :=
    if h : d ∈ Bad then (hSingle d (hBad d h)).choose else 1
  let N : ℕ := ∏ d ∈ Bad, modOf d
  have hNpos : 0 < N := Finset.prod_pos (fun d hd => by
    simp only [modOf, hd, ↓reduceDIte]; exact (hSingle d (hBad d hd)).choose_spec.1)
  refine ⟨N, hNpos, fun d hd ℓ hℓL hDiv => ?_⟩
  have hDvdN : (modOf d : ℤ) ∣ (N : ℤ) := by
    exact_mod_cast Finset.dvd_prod_of_mem modOf hd
  have hSpec := (hSingle d (hBad d hd)).choose_spec.2 ℓ hℓL
  apply hSpec
  intro a
  have hEq : modOf d = (hSingle d (hBad d hd)).choose := by simp [modOf, hd]
  exact dvd_trans (hEq ▸ hDvdN) (hDiv a)

/-! ### 4c. Finite Coset Indicator Signed Count & Explicit 0/1 Shift Twin on `Θ(2,2,2)` -/

/-- Labeled walk in the source constraint graph accumulating edge labels in `Fin 3 → ℤ`. -/
inductive SrcWalk (S : PartialShiftShape) (P : Finset (Finset (Fin 5))) :
    SrcVert S → SrcVert S → (Fin 3 → ℤ) → Prop
  | nil (p : SrcVert S) : SrcWalk S P p p 0
  | cons {p₁ p₂ p₃ : SrcVert S} {h e : Fin 3 → ℤ} :
      SrcEdge S P p₁ p₂ h → SrcWalk S P p₂ p₃ e → SrcWalk S P p₁ p₃ (h + e)

/-- Labeled walk in the sink constraint graph accumulating edge labels in `Fin 3 → ℤ`. -/
inductive SnkWalk (S : PartialShiftShape) (P : Finset (Finset (Fin 5))) :
    SnkVert S → SnkVert S → (Fin 3 → ℤ) → Prop
  | nil (q : SnkVert S) : SnkWalk S P q q 0
  | cons {q₁ q₂ q₃ : SnkVert S} {h e : Fin 3 → ℤ} :
      SnkEdge S P q₁ q₂ h → SnkWalk S P q₂ q₃ e → SnkWalk S P q₁ q₃ (h + e)

lemma SrcWalk.trans {S : PartialShiftShape} {P : Finset (Finset (Fin 5))}
    {p₁ p₂ p₃ : SrcVert S} {e₁ e₂ : Fin 3 → ℤ}
    (w₁ : SrcWalk S P p₁ p₂ e₁) (w₂ : SrcWalk S P p₂ p₃ e₂) :
    SrcWalk S P p₁ p₃ (e₁ + e₂) := by
  induction w₁ with
  | nil _ => simpa using w₂
  | cons he _ ih => rw [add_assoc]; exact .cons he (ih w₂)

lemma SrcWalk.symm {S : PartialShiftShape} {P : Finset (Finset (Fin 5))}
    {p₁ p₂ : SrcVert S} {e : Fin 3 → ℤ} (w : SrcWalk S P p₁ p₂ e) :
    SrcWalk S P p₂ p₁ (-e) := by
  induction w with
  | nil p => simpa using SrcWalk.nil p
  | cons he _ ih =>
    have h := ih.trans (SrcWalk.cons he.symm (.nil _))
    convert h using 1; abel

lemma SnkWalk.trans {S : PartialShiftShape} {P : Finset (Finset (Fin 5))}
    {q₁ q₂ q₃ : SnkVert S} {e₁ e₂ : Fin 3 → ℤ}
    (w₁ : SnkWalk S P q₁ q₂ e₁) (w₂ : SnkWalk S P q₂ q₃ e₂) :
    SnkWalk S P q₁ q₃ (e₁ + e₂) := by
  induction w₁ with
  | nil _ => simpa using w₂
  | cons he _ ih => rw [add_assoc]; exact .cons he (ih w₂)

lemma SnkWalk.symm {S : PartialShiftShape} {P : Finset (Finset (Fin 5))}
    {q₁ q₂ : SnkVert S} {e : Fin 3 → ℤ} (w : SnkWalk S P q₁ q₂ e) :
    SnkWalk S P q₂ q₁ (-e) := by
  induction w with
  | nil q => simpa using SnkWalk.nil q
  | cons he _ ih =>
    have h := ih.trans (SnkWalk.cons he.symm (.nil _))
    convert h using 1; abel

lemma SrcWalk.single {S : PartialShiftShape} {P : Finset (Finset (Fin 5))}
    {p₁ p₂ : SrcVert S} {h : Fin 3 → ℤ} (he : SrcEdge S P p₁ p₂ h) :
    SrcWalk S P p₁ p₂ h := by
  simpa using SrcWalk.cons he (.nil p₂)

lemma SnkWalk.single {S : PartialShiftShape} {P : Finset (Finset (Fin 5))}
    {q₁ q₂ : SnkVert S} {h : Fin 3 → ℤ} (he : SnkEdge S P q₁ q₂ h) :
    SnkWalk S P q₁ q₂ h := by
  simpa using SnkWalk.cons he (.nil q₂)

lemma revMove_reachable_iff_walks {S : PartialShiftShape} {P : Finset (Finset (Fin 5))}
    (p₁ p₂ : SrcVert S) (q₁ q₂ : SnkVert S) (z₁ z₂ : Fin 3 → ℤ) :
    Relation.ReflTransGen (RevMove S P) (p₁, q₁, z₁) (p₂, q₂, z₂) ↔
      ∃ e₁ e₂ : Fin 3 → ℤ, SrcWalk S P p₁ p₂ e₁ ∧ SnkWalk S P q₁ q₂ e₂ ∧ z₂ = z₁ - e₁ - e₂ := by
  constructor
  · intro h
    generalize hst₁ : (p₁, q₁, z₁) = st₁ at h
    generalize hst₂ : (p₂, q₂, z₂) = st₂ at h
    induction h generalizing p₂ q₂ z₂ with
    | refl =>
      subst hst₁
      rcases Prod.mk.inj hst₂ with ⟨rfl, hrest⟩
      rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
      exact ⟨0, 0, .nil _, .nil _, by abel⟩
    | @tail mid st₂' _ hstep ih =>
      rcases mid with ⟨pm, qm, zm⟩
      rcases ih pm qm zm rfl with ⟨e₁, e₂, w₁, w₂, hzm⟩
      subst hst₂
      rcases hstep with ⟨hq, h, he, hz⟩ | ⟨hp, h, he, hz⟩
      · dsimp only at hq hz
        subst hq
        exact ⟨e₁ + h, e₂, w₁.trans (SrcWalk.single he), w₂, by rw [hz, hzm]; abel⟩
      · dsimp only at hp hz
        subst hp
        exact ⟨e₁, e₂ + h, w₁, w₂.trans (SnkWalk.single he), by rw [hz, hzm]; abel⟩
  · rintro ⟨e₁, e₂, w₁, w₂, rfl⟩
    have hSrc : ∀ {a b : SrcVert S} {e : Fin 3 → ℤ} (w : SrcWalk S P a b e) (q : SnkVert S) (z : Fin 3 → ℤ),
        Relation.ReflTransGen (RevMove S P) (a, q, z) (b, q, z - e) := by
      intro a b e w
      induction w with
      | nil p => intro q z; simpa using Relation.ReflTransGen.refl
      | @cons a m b h e' he _ ih =>
        intro q z
        have h1 : RevMove S P (a, q, z) (m, q, z - h) := Or.inl ⟨rfl, h, he, rfl⟩
        have h2 := ih q (z - h)
        have hEq : z - h - e' = z - (h + e') := by abel
        exact .head h1 (hEq ▸ h2)
    have hSnk : ∀ {a b : SnkVert S} {e : Fin 3 → ℤ} (w : SnkWalk S P a b e) (p : SrcVert S) (z : Fin 3 → ℤ),
        Relation.ReflTransGen (RevMove S P) (p, a, z) (p, b, z - e) := by
      intro a b e w
      induction w with
      | nil q => intro p z; simpa using Relation.ReflTransGen.refl
      | @cons a m b h e' he _ ih =>
        intro p z
        have h1 : RevMove S P (p, a, z) (p, m, z - h) := Or.inr ⟨rfl, h, he, rfl⟩
        have h2 := ih p (z - h)
        have hEq : z - h - e' = z - (h + e') := by abel
        exact .head h1 (hEq ▸ h2)
    exact (hSrc w₁ q₁ z₁).trans (hSnk w₂ p₂ (z₁ - e₁))

open Classical in
/-- **HEADLINE LEMMA 4C (`finiteCosetIndicator_signedCount`):**
For two subgroups `Hbar, Gbar` of a finite abelian group `A` and any target coset offset `z₀ : A`,
the dot product of the indicator vector `1_{x + Hbar}` and the indicator covector `1_{y + Gbar}`
equals `|(Hbar ∩ Gbar)|` when `y - x ∈ Hbar ⊔ Gbar`, and `0` otherwise! -/
theorem finiteCosetIndicator_signedCount {K A : Type} [Field K] [AddCommGroup A]
    [Fintype A] [DecidableEq A]
    (Hbar Gbar : AddSubgroup A) (x y : A) :
    (∑ u : A, (if u - x ∈ Hbar then (1 : K) else 0) * (if u - y ∈ Gbar then (1 : K) else 0)) =
      if y - x ∈ Hbar ⊔ Gbar then ((Finset.univ.filter (fun g : A => g ∈ Hbar ∧ g ∈ Gbar)).card : K)
      else 0 := by
  classical
  by_cases hMem : y - x ∈ Hbar ⊔ Gbar
  · simp only [hMem, ↓reduceIte]
    rw [AddSubgroup.mem_sup] at hMem
    rcases hMem with ⟨h₀, hh₀, g₀, hg₀, hEq⟩
    let u₀ : A := x + h₀
    have hu₀H : u₀ - x ∈ Hbar := by simpa [u₀] using hh₀
    have hu₀G : u₀ - y ∈ Gbar := by
      have : u₀ - y = -g₀ := by
        dsimp only [u₀]
        have h1 : x + h₀ - y = -(y - x - h₀) := by abel
        rw [h1, ← hEq]; abel
      rw [this]; exact Gbar.neg_mem hg₀
    let eShift : A ≃ A := Equiv.addLeft u₀
    rw [← Equiv.sum_comp eShift]
    have hTerm : ∀ g : A,
        (if (u₀ + g) - x ∈ Hbar then (1 : K) else 0) * (if (u₀ + g) - y ∈ Gbar then (1 : K) else 0) =
        if g ∈ Finset.univ.filter (fun g : A => g ∈ Hbar ∧ g ∈ Gbar) then 1 else 0 := by
      intro g
      have h1 : (u₀ + g) - x ∈ Hbar ↔ g ∈ Hbar := by
        have : (u₀ + g) - x = (u₀ - x) + g := by abel
        rw [this]
        exact ⟨fun h => by simpa using Hbar.sub_mem h hu₀H, fun h => Hbar.add_mem hu₀H h⟩
      have h2 : (u₀ + g) - y ∈ Gbar ↔ g ∈ Gbar := by
        have : (u₀ + g) - y = (u₀ - y) + g := by abel
        rw [this]
        exact ⟨fun h => by simpa using Gbar.sub_mem h hu₀G, fun h => Gbar.add_mem hu₀G h⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1, h2]
      by_cases hgH : g ∈ Hbar <;> by_cases hgG : g ∈ Gbar <;> simp [hgH, hgG]
    have hSumEq :
        (∑ g : A, (if eShift g - x ∈ Hbar then (1 : K) else 0) *
          (if eShift g - y ∈ Gbar then (1 : K) else 0)) =
        ∑ g : A, if g ∈ Finset.univ.filter (fun g : A => g ∈ Hbar ∧ g ∈ Gbar) then (1 : K) else 0 :=
      Finset.sum_congr rfl (fun g _ => hTerm g)
    rw [hSumEq, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  · simp only [hMem, ↓reduceIte]
    apply Finset.sum_eq_zero; intro u _
    by_cases h1 : u - x ∈ Hbar
    · have h2 : u - y ∉ Gbar := by
        intro hg
        apply hMem
        rw [AddSubgroup.mem_sup]
        exact ⟨u - x, h1, -(u - y), Gbar.neg_mem hg, by abel⟩
      simp only [h1, h2, ↓reduceIte, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul]

private def shiftUnitDom (S : PartialShiftShape) (N : ℕ) (a : Fin 3) : Type :=
  if S.isUnit a = true then ZMod N else PUnit

private instance instFintypeShiftUnitDom (S : PartialShiftShape) (N : ℕ) [NeZero N] (a : Fin 3) :
    Fintype (shiftUnitDom S N a) :=
  if h : S.isUnit a = true then
    Fintype.ofEquiv (ZMod N) (Equiv.cast (by simp [shiftUnitDom, h] : ZMod N = shiftUnitDom S N a))
  else
    Fintype.ofEquiv PUnit (Equiv.cast (by simp [shiftUnitDom, h] : PUnit = shiftUnitDom S N a))

private instance instDecEqShiftUnitDom (S : PartialShiftShape) (N : ℕ) [NeZero N] (a : Fin 3) :
    DecidableEq (shiftUnitDom S N a) :=
  if h : S.isUnit a = true then
    (Equiv.cast (by simp [shiftUnitDom, h] : shiftUnitDom S N a = ZMod N)).decidableEq
  else
    (Equiv.cast (by simp [shiftUnitDom, h] : shiftUnitDom S N a = PUnit)).decidableEq

private def shiftWireDom (S : PartialShiftShape) (N : ℕ) (l : Fin 6) : Type :=
  match l with
  | 0 => S.InIdx 0 × shiftUnitDom S N 0 | 1 => S.InIdx 1 × shiftUnitDom S N 1
  | 2 => S.InIdx 2 × shiftUnitDom S N 2 | 3 => S.OutIdx 0 × shiftUnitDom S N 0
  | 4 => S.OutIdx 1 × shiftUnitDom S N 1 | 5 => S.OutIdx 2 × shiftUnitDom S N 2

private instance instFintypeShiftWireDom (S : PartialShiftShape) (N : ℕ) [NeZero N] :
    ∀ l : Fin 6, Fintype (shiftWireDom S N l)
  | 0 => inferInstanceAs (Fintype (S.InIdx 0 × shiftUnitDom S N 0))
  | 1 => inferInstanceAs (Fintype (S.InIdx 1 × shiftUnitDom S N 1))
  | 2 => inferInstanceAs (Fintype (S.InIdx 2 × shiftUnitDom S N 2))
  | 3 => inferInstanceAs (Fintype (S.OutIdx 0 × shiftUnitDom S N 0))
  | 4 => inferInstanceAs (Fintype (S.OutIdx 1 × shiftUnitDom S N 1))
  | 5 => inferInstanceAs (Fintype (S.OutIdx 2 × shiftUnitDom S N 2))

private instance instDecEqShiftWireDom (S : PartialShiftShape) (N : ℕ) [NeZero N] :
    ∀ l : Fin 6, DecidableEq (shiftWireDom S N l)
  | 0 => inferInstanceAs (DecidableEq (S.InIdx 0 × shiftUnitDom S N 0))
  | 1 => inferInstanceAs (DecidableEq (S.InIdx 1 × shiftUnitDom S N 1))
  | 2 => inferInstanceAs (DecidableEq (S.InIdx 2 × shiftUnitDom S N 2))
  | 3 => inferInstanceAs (DecidableEq (S.OutIdx 0 × shiftUnitDom S N 0))
  | 4 => inferInstanceAs (DecidableEq (S.OutIdx 1 × shiftUnitDom S N 1))
  | 5 => inferInstanceAs (DecidableEq (S.OutIdx 2 × shiftUnitDom S N 2))

private lemma shiftUnitEqZ (S : PartialShiftShape) (N : ℕ) (a : Fin 3) (h : S.isUnit a = true) :
    shiftUnitDom S N a = ZMod N := by
  simp [shiftUnitDom, h]

private lemma shiftUnitEqP (S : PartialShiftShape) (N : ℕ) (a : Fin 3) (h : S.isUnit a ≠ true) :
    shiftUnitDom S N a = PUnit := by
  simp [shiftUnitDom, h]

private def shiftToA (S : PartialShiftShape) (N : ℕ)
    (u : ∀ a : Fin 3, shiftUnitDom S N a) : Fin 3 → ZMod N :=
  fun a => if h : S.isUnit a = true then cast (shiftUnitEqZ S N a h) (u a) else 0

private def shiftOfA (S : PartialShiftShape) (N : ℕ)
    (v : Fin 3 → ZMod N) : ∀ a : Fin 3, shiftUnitDom S N a :=
  fun a => if h : S.isUnit a = true then cast (shiftUnitEqZ S N a h).symm (v a)
           else cast (shiftUnitEqP S N a h).symm PUnit.unit

private lemma shiftUnitDom_subsingleton (S : PartialShiftShape) (N : ℕ) (a : Fin 3)
    (h : S.isUnit a ≠ true) : Subsingleton (shiftUnitDom S N a) := by
  dsimp only [shiftUnitDom]
  split_ifs with ht
  · exact absurd ht h
  · infer_instance

private lemma shiftOfTo (S : PartialShiftShape) (N : ℕ) (u : ∀ a : Fin 3, shiftUnitDom S N a) :
    shiftOfA S N (shiftToA S N u) = u := by
  funext a
  by_cases h : S.isUnit a = true
  · simp only [shiftOfA, shiftToA, h, ↓reduceDIte, cast_cast, cast_eq]
  · exact (shiftUnitDom_subsingleton S N a h).elim _ _

private lemma shiftToOf (S : PartialShiftShape) (N : ℕ) (v : Fin 3 → ZMod N)
    (hv : ∀ a, S.isUnit a = false → v a = 0) :
    shiftToA S N (shiftOfA S N v) = v := by
  funext a
  by_cases h : S.isUnit a = true
  · simp only [shiftToA, shiftOfA, h, ↓reduceDIte, cast_cast, cast_eq]
  · have hf : S.isUnit a = false := Bool.eq_false_iff.mpr h
    simp only [shiftToA, hf, Bool.false_eq_true, ↓reduceDIte, hv a hf]

private def shiftRedN (S : PartialShiftShape) (N : ℕ) : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N) where
  toFun e a := if S.isUnit a = true then (e a : ZMod N) else 0
  map_zero' := by funext a; simp
  map_add' e₁ e₂ := by funext a; by_cases h : S.isUnit a = true <;> simp [h]

private lemma shiftDomL (S : PartialShiftShape) (N : ℕ) (a : Fin 3) :
    shiftWireDom S N (armLeftLeg a) = (S.InIdx a × shiftUnitDom S N a) := by
  fin_cases a <;> rfl

private lemma shiftDomR (S : PartialShiftShape) (N : ℕ) (a : Fin 3) :
    shiftWireDom S N (armRightLeg a) = (S.OutIdx a × shiftUnitDom S N a) := by
  fin_cases a <;> rfl

private def shiftToL (S : PartialShiftShape) (N : ℕ) (a : Fin 3)
    (v : shiftWireDom S N (armLeftLeg a)) : S.InIdx a × shiftUnitDom S N a :=
  cast (shiftDomL S N a) v

private def shiftToR (S : PartialShiftShape) (N : ℕ) (a : Fin 3)
    (v : shiftWireDom S N (armRightLeg a)) : S.OutIdx a × shiftUnitDom S N a :=
  cast (shiftDomR S N a) v

private def shiftOfL (S : PartialShiftShape) (N : ℕ) (a : Fin 3)
    (v : S.InIdx a × shiftUnitDom S N a) : shiftWireDom S N (armLeftLeg a) :=
  cast (shiftDomL S N a).symm v

private def shiftOfR (S : PartialShiftShape) (N : ℕ) (a : Fin 3)
    (v : S.OutIdx a × shiftUnitDom S N a) : shiftWireDom S N (armRightLeg a) :=
  cast (shiftDomR S N a).symm v

private lemma shiftToL_ofL (S : PartialShiftShape) (N : ℕ) (a : Fin 3) (v) :
    shiftToL S N a (shiftOfL S N a v) = v := by
  simp only [shiftToL, shiftOfL, cast_cast, cast_eq]

private lemma shiftOfL_toL (S : PartialShiftShape) (N : ℕ) (a : Fin 3) (v) :
    shiftOfL S N a (shiftToL S N a v) = v := by
  simp only [shiftToL, shiftOfL, cast_cast, cast_eq]

private lemma shiftToR_ofR (S : PartialShiftShape) (N : ℕ) (a : Fin 3) (v) :
    shiftToR S N a (shiftOfR S N a v) = v := by
  simp only [shiftToR, shiftOfR, cast_cast, cast_eq]

private lemma shiftOfR_toR (S : PartialShiftShape) (N : ℕ) (a : Fin 3) (v) :
    shiftOfR S N a (shiftToR S N a v) = v := by
  simp only [shiftToR, shiftOfR, cast_cast, cast_eq]

private def shiftUnit (S : PartialShiftShape) (N : ℕ) (b : Bool) (a : Fin 3)
    (u : shiftUnitDom S N a) : shiftUnitDom S N a :=
  if h : S.isUnit a = true then
    cast (shiftUnitEqZ S N a h).symm
      (cast (shiftUnitEqZ S N a h) u + if b then (1 : ZMod N) else 0)
  else u

private lemma shiftUnit_eq_of_not_unit (S : PartialShiftShape) (N : ℕ) (b : Bool) (a : Fin 3)
    (h : S.isUnit a = false) (u : shiftUnitDom S N a) :
    shiftUnit S N b a u = u := by
  simp [shiftUnit, h]

private lemma theta222_legTouch (a : Fin 3) (e : Fin 5) :
    (armLeftLeg a ∈ theta222Inc e ↔ e = 0 ∨ e = armSite a) ∧
    (armRightLeg a ∈ theta222Inc e ↔ e = 1 ∨ e = armSite a) := by
  fin_cases a <;> fin_cases e <;> decide

private def shiftTwinTensor {K : Type} [Field K] (S : PartialShiftShape) (N : ℕ) [NeZero N]
    (mkX : Bool → SrcIdx S → (∀ a : Fin 3, shiftUnitDom S N a) → K)
    (mkY : Bool → SnkIdx S → (∀ a : Fin 3, shiftUnitDom S N a) → K)
    (b : Bool) : ∀ e : Fin 5, HNTensorK K (shiftWireDom S N) (theta222Inc e)
  | 0 => fun x =>
      let i : SrcIdx S := fun a => (shiftToL S N a (x ⟨armLeftLeg a, by fin_cases a <;> decide⟩)).1
      let u : ∀ a : Fin 3, shiftUnitDom S N a := fun a => (shiftToL S N a (x ⟨armLeftLeg a, by fin_cases a <;> decide⟩)).2
      mkX b i u
  | 1 => fun x =>
      let j : SnkIdx S := fun a => (shiftToR S N a (x ⟨armRightLeg a, by fin_cases a <;> decide⟩)).1
      let v : ∀ a : Fin 3, shiftUnitDom S N a := fun a => (shiftToR S N a (x ⟨armRightLeg a, by fin_cases a <;> decide⟩)).2
      mkY b j v
  | 2 => fun x =>
      let pL := shiftToL S N 0 (x ⟨0, by decide⟩)
      let pR := shiftToR S N 0 (x ⟨3, by decide⟩)
      if S.mapArm b 0 pL.1 = some pR.1 ∧ shiftUnit S N b 0 pL.2 = pR.2 then 1 else 0
  | 3 => fun x =>
      let pL := shiftToL S N 1 (x ⟨1, by decide⟩)
      let pR := shiftToR S N 1 (x ⟨4, by decide⟩)
      if S.mapArm b 1 pL.1 = some pR.1 ∧ shiftUnit S N b 1 pL.2 = pR.2 then 1 else 0
  | 4 => fun x =>
      let pL := shiftToL S N 2 (x ⟨2, by decide⟩)
      let pR := shiftToR S N 2 (x ⟨5, by decide⟩)
      if S.mapArm b 2 pL.1 = some pR.1 ∧ shiftUnit S N b 2 pL.2 = pR.2 then 1 else 0

private lemma shiftTwinTensor_arm {K : Type} [Field K] (S : PartialShiftShape) (N : ℕ) [NeZero N]
    (mkX : Bool → SrcIdx S → (∀ a : Fin 3, shiftUnitDom S N a) → K)
    (mkY : Bool → SnkIdx S → (∀ a : Fin 3, shiftUnitDom S N a) → K)
    (b : Bool) (a : Fin 3) (x : LegAssign (shiftWireDom S N) (theta222Inc (armSite a))) :
    shiftTwinTensor S N mkX mkY b (armSite a) x =
      if S.mapArm b a (shiftToL S N a (x ⟨armLeftLeg a, by fin_cases a <;> decide⟩)).1 =
          some (shiftToR S N a (x ⟨armRightLeg a, by fin_cases a <;> decide⟩)).1 ∧
        shiftUnit S N b a (shiftToL S N a (x ⟨armLeftLeg a, by fin_cases a <;> decide⟩)).2 =
          (shiftToR S N a (x ⟨armRightLeg a, by fin_cases a <;> decide⟩)).2
      then 1 else 0 := by
  fin_cases a <;> rfl

private lemma theta222_srcBdry {A : Finset (Fin 5)} (h0A : (0 : Fin 5) ∈ A) (h1NotA : (1 : Fin 5) ∉ A) (a : Fin 3) :
    (armLeftLeg a ∈ boundaryLegs theta222Inc A ↔ a ∉ Finset.univ.filter (fun a : Fin 3 => armSite a ∈ A)) ∧
    (armRightLeg a ∈ boundaryLegs theta222Inc A ↔ a ∈ Finset.univ.filter (fun a : Fin 3 => armSite a ∈ A)) := by
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · constructor
    · rintro ⟨_, ⟨e, heNot, hle⟩⟩ haA
      rcases (theta222_legTouch a e).1.mp hle with rfl | rfl
      · exact heNot h0A
      · exact heNot haA
    · intro haNotA
      exact ⟨⟨0, h0A, (theta222_legTouch a 0).1.mpr (Or.inl rfl)⟩,
             ⟨armSite a, haNotA, (theta222_legTouch a (armSite a)).1.mpr (Or.inr rfl)⟩⟩
  · constructor
    · rintro ⟨⟨e, heA, hle⟩, _⟩
      rcases (theta222_legTouch a e).2.mp hle with rfl | rfl
      · exact absurd heA h1NotA
      · exact heA
    · intro haA
      exact ⟨⟨armSite a, haA, (theta222_legTouch a (armSite a)).2.mpr (Or.inr rfl)⟩,
             ⟨1, h1NotA, (theta222_legTouch a 1).2.mpr (Or.inl rfl)⟩⟩

private lemma theta222_snkBdry {A : Finset (Fin 5)} (h0NotA : (0 : Fin 5) ∉ A) (h1A : (1 : Fin 5) ∈ A) (a : Fin 3) :
    (armLeftLeg a ∈ boundaryLegs theta222Inc A ↔ a ∈ Finset.univ.filter (fun a : Fin 3 => armSite a ∈ A)) ∧
    (armRightLeg a ∈ boundaryLegs theta222Inc A ↔ a ∉ Finset.univ.filter (fun a : Fin 3 => armSite a ∈ A)) := by
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · constructor
    · rintro ⟨⟨e, heA, hle⟩, _⟩
      rcases (theta222_legTouch a e).1.mp hle with rfl | rfl
      · exact absurd heA h0NotA
      · exact heA
    · intro haA
      exact ⟨⟨armSite a, haA, (theta222_legTouch a (armSite a)).1.mpr (Or.inr rfl)⟩,
             ⟨0, h0NotA, (theta222_legTouch a 0).1.mpr (Or.inl rfl)⟩⟩
  · constructor
    · rintro ⟨_, ⟨e, heNot, hle⟩⟩ haA
      rcases (theta222_legTouch a e).2.mp hle with rfl | rfl
      · exact heNot h1A
      · exact heNot haA
    · intro haNotA
      exact ⟨⟨1, h1A, (theta222_legTouch a 1).2.mpr (Or.inl rfl)⟩,
             ⟨armSite a, haNotA, (theta222_legTouch a (armSite a)).2.mpr (Or.inr rfl)⟩⟩

open Classical in
private lemma shiftTwinTensor_srcEval {K : Type} [Field K] (S : PartialShiftShape) (N : ℕ) [NeZero N]
    (mkX : Bool → SrcIdx S → (∀ a : Fin 3, shiftUnitDom S N a) → K)
    (mkY : Bool → SnkIdx S → (∀ a : Fin 3, shiftUnitDom S N a) → K)
    {A : Finset (Fin 5)} (h0A : (0 : Fin 5) ∈ A) (h1NotA : (1 : Fin 5) ∉ A)
    (x : LegAssign (shiftWireDom S N) (boundaryLegs theta222Inc A)) (b : Bool) :
    evalSubTNK theta222Inc (shiftTwinTensor S N mkX mkY b) A (boundaryLegs theta222Inc A) x =
      ∑ i : SrcIdx S,
        if SrcMatches S (Finset.univ.filter (fun a : Fin 3 => armSite a ∈ A)) b i
            (fun a => (shiftToR S N a.val (x ⟨armRightLeg a.val, (theta222_srcBdry h0A h1NotA a.val).2.mpr a.2⟩)).1)
            (fun a => (shiftToL S N a.val (x ⟨armLeftLeg a.val, (theta222_srcBdry h0A h1NotA a.val).1.mpr (Finset.mem_sdiff.mp a.2).2⟩)).1) then
          mkX b i (shiftOfA S N (shiftToA S N
            (fun a => if ha : a ∈ Finset.univ.filter (fun a : Fin 3 => armSite a ∈ A) then
                (shiftToR S N a (x ⟨armRightLeg a, (theta222_srcBdry h0A h1NotA a).2.mpr ha⟩)).2
              else (shiftToL S N a (x ⟨armLeftLeg a, (theta222_srcBdry h0A h1NotA a).1.mpr ha⟩)).2) -
            if b then shiftRedN S N (unitInd S (Finset.univ.filter (fun a : Fin 3 => armSite a ∈ A))) else 0))
        else 0 := by
  let U : Finset (Fin 3) := Finset.univ.filter (fun a : Fin 3 => armSite a ∈ A)
  have hBdry := theta222_srcBdry h0A h1NotA
  let bdO : LegAssign S.OutIdx U := fun a => (shiftToR S N a.val (x ⟨armRightLeg a.val, (hBdry a.val).2.mpr a.2⟩)).1
  let bdI : LegAssign S.InIdx (Finset.univ \ U) := fun a =>
    (shiftToL S N a.val (x ⟨armLeftLeg a.val, (hBdry a.val).1.mpr (Finset.mem_sdiff.mp a.2).2⟩)).1
  let uBd : ∀ a : Fin 3, shiftUnitDom S N a := fun a =>
    if ha : a ∈ U then (shiftToR S N a (x ⟨armRightLeg a, (hBdry a).2.mpr ha⟩)).2
    else (shiftToL S N a (x ⟨armLeftLeg a, (hBdry a).1.mpr ha⟩)).2
  change evalSubTNK theta222Inc (shiftTwinTensor S N mkX mkY b) A (boundaryLegs theta222Inc A) x =
    ∑ i : SrcIdx S,
      if SrcMatches S U b i bdO bdI then
        mkX b i (shiftOfA S N (shiftToA S N uBd - if b then shiftRedN S N (unitInd S U) else 0))
      else 0
  have hBi : ∀ a : Fin 3,
      armLeftLeg a ∈ A.biUnion theta222Inc ∧
      (armRightLeg a ∈ A.biUnion theta222Inc ↔ a ∈ U) := by
    intro a
    simp only [Finset.mem_biUnion, U, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨0, h0A, (theta222_legTouch a 0).1.mpr (Or.inl rfl)⟩, ?_⟩
    constructor
    · rintro ⟨e, heA, hle⟩
      rcases (theta222_legTouch a e).2.mp hle with rfl | rfl
      · exact absurd heA h1NotA
      · exact heA
    · intro haA; exact ⟨armSite a, haA, (theta222_legTouch a (armSite a)).2.mpr (Or.inr rfl)⟩
  let W := A.biUnion theta222Inc \ boundaryLegs theta222Inc A
  have hWmem : ∀ a : Fin 3, (armLeftLeg a ∈ W ↔ a ∈ U) ∧ armRightLeg a ∉ W := by
    intro a; simp [W, U, hBi a, hBdry a]
  let eW : (LegAssign S.InIdx U × LegAssign (shiftUnitDom S N) U) ≃ LegAssign (shiftWireDom S N) W :=
    { toFun := fun ⟨iIn, uIn⟩ l =>
        match l with
        | ⟨0, hl⟩ => shiftOfL S N 0 (iIn ⟨0, (hWmem 0).1.mp hl⟩, uIn ⟨0, (hWmem 0).1.mp hl⟩)
        | ⟨1, hl⟩ => shiftOfL S N 1 (iIn ⟨1, (hWmem 1).1.mp hl⟩, uIn ⟨1, (hWmem 1).1.mp hl⟩)
        | ⟨2, hl⟩ => shiftOfL S N 2 (iIn ⟨2, (hWmem 2).1.mp hl⟩, uIn ⟨2, (hWmem 2).1.mp hl⟩)
        | ⟨3, hl⟩ => absurd hl (hWmem 0).2
        | ⟨4, hl⟩ => absurd hl (hWmem 1).2
        | ⟨5, hl⟩ => absurd hl (hWmem 2).2
      invFun := fun w =>
        (fun a => (shiftToL S N a.val (w ⟨armLeftLeg a.val, (hWmem a.val).1.mpr a.2⟩)).1,
         fun a => (shiftToL S N a.val (w ⟨armLeftLeg a.val, (hWmem a.val).1.mpr a.2⟩)).2)
      left_inv := fun ⟨_, _⟩ =>
        Prod.ext (funext fun ⟨a, _⟩ => by
          match a with
          | 0 => exact congrArg Prod.fst (shiftToL_ofL S N 0 _)
          | 1 => exact congrArg Prod.fst (shiftToL_ofL S N 1 _)
          | 2 => exact congrArg Prod.fst (shiftToL_ofL S N 2 _))
                 (funext fun ⟨a, _⟩ => by
          match a with
          | 0 => exact congrArg Prod.snd (shiftToL_ofL S N 0 _)
          | 1 => exact congrArg Prod.snd (shiftToL_ofL S N 1 _)
          | 2 => exact congrArg Prod.snd (shiftToL_ofL S N 2 _))
      right_inv := fun w => by
        funext ⟨l, hl⟩
        match l with
        | 0 => exact shiftOfL_toL S N 0 _
        | 1 => exact shiftOfL_toL S N 1 _
        | 2 => exact shiftOfL_toL S N 2 _
        | 3 => exact absurd hl (hWmem 0).2
        | 4 => exact absurd hl (hWmem 1).2
        | 5 => exact absurd hl (hWmem 2).2 }
  have toL_eW : ∀ (iIn : LegAssign S.InIdx U) (uIn : LegAssign (shiftUnitDom S N) U) (a : ↥U)
      (hl : armLeftLeg a.val ∈ W),
      shiftToL S N a.val (eW (iIn, uIn) ⟨armLeftLeg a.val, hl⟩) = (iIn a, uIn a) := by
    intro iIn uIn ⟨a, _⟩ hl
    match a with
    | 0 => exact shiftToL_ofL S N 0 _
    | 1 => exact shiftToL_ofL S N 1 _
    | 2 => exact shiftToL_ofL S N 2 _
  let eFac : (Unit ⊕ ↥U) ≃ ↥A :=
    { toFun := fun s =>
        match s with
        | Sum.inl () => ⟨0, h0A⟩
        | Sum.inr a => ⟨armSite a.val, (Finset.mem_filter.mp a.2).2⟩
      invFun := fun e =>
        match e with
        | ⟨0, _⟩ => Sum.inl ()
        | ⟨1, h⟩ => absurd h h1NotA
        | ⟨2, h⟩ => Sum.inr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        | ⟨3, h⟩ => Sum.inr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        | ⟨4, h⟩ => Sum.inr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      left_inv := fun s => by rcases s with ⟨⟩ | ⟨a, _⟩; rfl; fin_cases a <;> rfl
      right_inv := fun ⟨e, he⟩ => by fin_cases e; rfl; exact absurd he h1NotA; rfl; rfl; rfl }
  let uShift : ∀ a : Fin 3, shiftUnitDom S N a :=
    shiftOfA S N (shiftToA S N uBd - if b then shiftRedN S N (unitInd S U) else 0)
  have hShiftBack : ∀ a : ↥U, shiftUnit S N b a.val (uShift a.val) = uBd a.val := by
    intro ⟨a, ha⟩
    dsimp only [uShift, shiftUnit, shiftOfA]
    by_cases hu : S.isUnit a = true
    · simp only [hu, ↓reduceDIte, cast_cast, cast_eq, Pi.sub_apply]
      have hSub : (shiftToA S N uBd a - (if b then shiftRedN S N (unitInd S U) else 0) a) +
          (if b then (1 : ZMod N) else 0) = shiftToA S N uBd a := by
        cases b <;> simp [shiftRedN, unitInd, ha, hu]
      rw [hSub]; simp only [shiftToA, hu, ↓reduceDIte, cast_cast, cast_eq]
    · exact (shiftUnitDom_subsingleton S N a hu).elim _ _
  have hShiftUniq : ∀ (a : ↥U) (u' : shiftUnitDom S N a.val),
      shiftUnit S N b a.val u' = uBd a.val ↔ u' = uShift a.val := by
    intro ⟨a, ha⟩ u'
    constructor
    · intro hEq
      have h1 := hShiftBack ⟨a, ha⟩
      by_cases hu : S.isUnit a = true
      · dsimp only [shiftUnit] at hEq h1
        simp only [hu, ↓reduceDIte] at hEq h1
        have hc : cast (shiftUnitEqZ S N a hu) u' = cast (shiftUnitEqZ S N a hu) (uShift a) := by
          have h2 := congrArg (cast (shiftUnitEqZ S N a hu)) (hEq.trans h1.symm)
          simp only [cast_cast, cast_eq] at h2
          exact add_right_cancel h2
        have h3 := congrArg (cast (shiftUnitEqZ S N a hu).symm) hc
        simpa only [cast_cast, cast_eq] using h3
      · exact (shiftUnitDom_subsingleton S N a hu).elim _ _
    · rintro rfl; exact hShiftBack ⟨a, ha⟩
  unfold evalSubTNK
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  let uInStar : LegAssign (shiftUnitDom S N) U := fun a => uShift a.val
  have hSumU :
      (∑ iIn : LegAssign S.InIdx U, ∑ uIn : LegAssign (shiftUnitDom S N) U,
        ∏ e : ↥A, shiftTwinTensor S N mkX mkY b e.val (fun l =>
          if h : l.val ∈ boundaryLegs theta222Inc A then x ⟨l.val, h⟩
          else eW (iIn, uIn) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
      ∑ iIn : LegAssign S.InIdx U,
        if ∀ a : ↥U, S.mapArm b a.val (iIn a) = some (bdO a) then
          mkX b (fun a => if h : a ∈ U then iIn ⟨a, h⟩ else bdI ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, h⟩⟩) uShift
        else 0 := by
    apply Finset.sum_congr rfl; intro iIn _
    rw [Finset.sum_eq_single uInStar]
    · rw [← Equiv.prod_comp eFac, Fintype.prod_sum_type, Fintype.prod_unique]
      have hHub : shiftTwinTensor S N mkX mkY b (eFac (Sum.inl ())).val (fun l =>
          if h : l.val ∈ boundaryLegs theta222Inc A then x ⟨l.val, h⟩
          else eW (iIn, uInStar) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨0, h0A, l.2⟩, h⟩⟩) =
          mkX b (fun a => if h : a ∈ U then iIn ⟨a, h⟩ else bdI ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, h⟩⟩) uShift := by
        dsimp only [eFac, Equiv.coe_fn_mk, shiftTwinTensor]
        congr 1
        · funext a
          by_cases ha : a ∈ U
          · have hnb : armLeftLeg a ∉ boundaryLegs theta222Inc A := fun h => ((hBdry a).1.mp h) ha
            simp only [ha, hnb, ↓reduceDIte]
            exact congrArg Prod.fst (toL_eW iIn uInStar ⟨a, ha⟩ _)
          · have hb : armLeftLeg a ∈ boundaryLegs theta222Inc A := (hBdry a).1.mpr ha
            simp only [ha, hb, ↓reduceDIte, bdI]
        · funext a
          by_cases ha : a ∈ U
          · have hnb : armLeftLeg a ∉ boundaryLegs theta222Inc A := fun h => ((hBdry a).1.mp h) ha
            simp only [hnb, ↓reduceDIte]
            exact congrArg Prod.snd (toL_eW iIn uInStar ⟨a, ha⟩ _)
          · have hb : armLeftLeg a ∈ boundaryLegs theta222Inc A := (hBdry a).1.mpr ha
            have hEqU : uShift a = uBd a := by
              dsimp only [uShift, shiftOfA]
              by_cases hu : S.isUnit a = true
              · simp only [hu, ↓reduceDIte, Pi.sub_apply]
                have h0 : (if b then shiftRedN S N (unitInd S U) else 0) a = 0 := by cases b <;> simp [shiftRedN, unitInd, ha]
                rw [h0, sub_zero]; simp only [shiftToA, hu, ↓reduceDIte, cast_cast, cast_eq]
              · exact (shiftUnitDom_subsingleton S N a hu).elim _ _
            rw [hEqU]
            simp only [ha, hb, ↓reduceDIte, uBd]
      have hArms : (∏ a : ↥U, shiftTwinTensor S N mkX mkY b (eFac (Sum.inr a)).val (fun l =>
          if h : l.val ∈ boundaryLegs theta222Inc A then x ⟨l.val, h⟩
          else eW (iIn, uInStar) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨armSite a.val, (Finset.mem_filter.mp a.2).2, l.2⟩, h⟩⟩)) =
          if ∀ a : ↥U, S.mapArm b a.val (iIn a) = some (bdO a) then 1 else 0 := by
        have hEach : ∀ a : ↥U,
            shiftTwinTensor S N mkX mkY b (eFac (Sum.inr a)).val (fun l =>
              if h : l.val ∈ boundaryLegs theta222Inc A then x ⟨l.val, h⟩
              else eW (iIn, uInStar) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨armSite a.val, (Finset.mem_filter.mp a.2).2, l.2⟩, h⟩⟩) =
            if S.mapArm b a.val (iIn a) = some (bdO a) then 1 else 0 := by
          intro ⟨a, ha⟩
          have hnbL : armLeftLeg a ∉ boundaryLegs theta222Inc A := fun h => ((hBdry a).1.mp h) ha
          have hbR : armRightLeg a ∈ boundaryLegs theta222Inc A := (hBdry a).2.mpr ha
          have hSh : shiftUnit S N b a (uShift a) = (shiftToR S N a (x ⟨armRightLeg a, hbR⟩)).2 := by
            simpa only [uBd, ha, ↓reduceDIte] using hShiftBack ⟨a, ha⟩
          dsimp only [eFac, Equiv.coe_fn_mk]
          rw [shiftTwinTensor_arm]
          simp only [hnbL, hbR, ↓reduceDIte, toL_eW iIn uInStar ⟨a, ha⟩, uInStar, bdO, hSh, and_true]
        simp_rw [hEach]
        by_cases hall : ∀ a : ↥U, S.mapArm b a.val (iIn a) = some (bdO a)
        · rw [ite_eq_left hall]
          exact Finset.prod_eq_one (fun a _ => by simp only [hall a, ↓reduceIte])
        · rw [ite_eq_right hall]
          push Not at hall; rcases hall with ⟨a₀, ha₀⟩
          exact Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp only [ha₀, ↓reduceIte])
      rw [hHub, hArms]; split_ifs <;> simp
    · intro uIn _ hneU
      have hEx : ∃ a : ↥U, uIn a ≠ uInStar a := by
        by_contra hall; push Not at hall; exact hneU (funext hall)
      rcases hEx with ⟨⟨a₀, ha₀⟩, hne0⟩
      rw [← Equiv.prod_comp eFac, Fintype.prod_sum_type]
      apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨a₀, ha₀⟩ : ↥U))
      have hnbL : armLeftLeg a₀ ∉ boundaryLegs theta222Inc A := fun h => ((hBdry a₀).1.mp h) ha₀
      have hbR : armRightLeg a₀ ∈ boundaryLegs theta222Inc A := (hBdry a₀).2.mpr ha₀
      have hNotSh : shiftUnit S N b a₀ (uIn ⟨a₀, ha₀⟩) ≠ (shiftToR S N a₀ (x ⟨armRightLeg a₀, hbR⟩)).2 := by
        intro h
        have h' : shiftUnit S N b a₀ (uIn ⟨a₀, ha₀⟩) = uBd a₀ := by
          simpa only [uBd, ha₀, ↓reduceDIte] using h
        exact hne0 ((hShiftUniq ⟨a₀, ha₀⟩ (uIn ⟨a₀, ha₀⟩)).mp h')
      dsimp only [eFac, Equiv.coe_fn_mk]
      rw [shiftTwinTensor_arm]
      simp only [hnbL, hbR, ↓reduceDIte, toL_eW iIn uIn ⟨a₀, ha₀⟩, hNotSh, and_false, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ uInStar) h
  rw [hSumU]
  let emb (iIn : LegAssign S.InIdx U) : SrcIdx S :=
    fun a => if h : a ∈ U then iIn ⟨a, h⟩ else bdI ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, h⟩⟩
  have hInj : Function.Injective emb := fun i₁ i₂ h => funext fun a => by
    have := congrFun h a.val; simp only [emb, a.2, ↓reduceDIte] at this; exact this
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
  · rw [Finset.sum_image (fun _ _ _ _ h => hInj h)]
    apply Finset.sum_congr rfl; intro iIn _
    have hIff : SrcMatches S U b (emb iIn) bdO bdI ↔ ∀ a : ↥U, S.mapArm b a.val (iIn a) = some (bdO a) := by
      unfold SrcMatches
      constructor
      · intro h a; simpa [emb, a.2] using h.1 a
      · intro h; exact ⟨fun a => by simpa [emb, a.2] using h a,
          fun a => by have hn : a.val ∉ U := (Finset.mem_sdiff.mp a.2).2; simp [emb, hn]⟩
    simp only [hIff]; rfl
  · intro i _ hNot
    have hNotM : ¬ SrcMatches S U b i bdO bdI := fun hm => by
      apply hNot
      refine Finset.mem_image.mpr ⟨fun a => i a.val, Finset.mem_univ _, ?_⟩
      funext a; by_cases ha : a ∈ U
      · simp only [emb, ha, ↓reduceDIte]
      · simp only [emb, ha, ↓reduceDIte]; exact (hm.2 ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩).symm
    simp only [hNotM, ↓reduceIte]

open Classical in
private lemma shiftTwinTensor_snkEval {K : Type} [Field K] (S : PartialShiftShape) (N : ℕ) [NeZero N]
    (mkX : Bool → SrcIdx S → (∀ a : Fin 3, shiftUnitDom S N a) → K)
    (mkY : Bool → SnkIdx S → (∀ a : Fin 3, shiftUnitDom S N a) → K)
    {A : Finset (Fin 5)} (h0NotA : (0 : Fin 5) ∉ A) (h1A : (1 : Fin 5) ∈ A)
    (x : LegAssign (shiftWireDom S N) (boundaryLegs theta222Inc A)) (b : Bool) :
    evalSubTNK theta222Inc (shiftTwinTensor S N mkX mkY b) A (boundaryLegs theta222Inc A) x =
      ∑ j : SnkIdx S,
        if SnkMatches S (Finset.univ.filter (fun a : Fin 3 => armSite a ∈ A)) b j
            (fun a => (shiftToL S N a.val (x ⟨armLeftLeg a.val, (theta222_snkBdry h0NotA h1A a.val).1.mpr a.2⟩)).1)
            (fun a => (shiftToR S N a.val (x ⟨armRightLeg a.val, (theta222_snkBdry h0NotA h1A a.val).2.mpr (Finset.mem_sdiff.mp a.2).2⟩)).1) then
          mkY b j (shiftOfA S N (shiftToA S N
            (fun a => if ha : a ∈ Finset.univ.filter (fun a : Fin 3 => armSite a ∈ A) then
                (shiftToL S N a (x ⟨armLeftLeg a, (theta222_snkBdry h0NotA h1A a).1.mpr ha⟩)).2
              else (shiftToR S N a (x ⟨armRightLeg a, (theta222_snkBdry h0NotA h1A a).2.mpr ha⟩)).2) +
            if b then shiftRedN S N (unitInd S (Finset.univ.filter (fun a : Fin 3 => armSite a ∈ A))) else 0))
        else 0 := by
  let U : Finset (Fin 3) := Finset.univ.filter (fun a : Fin 3 => armSite a ∈ A)
  have hBdry := theta222_snkBdry h0NotA h1A
  let bdI : LegAssign S.InIdx U := fun a => (shiftToL S N a.val (x ⟨armLeftLeg a.val, (hBdry a.val).1.mpr a.2⟩)).1
  let bdO : LegAssign S.OutIdx (Finset.univ \ U) := fun a =>
    (shiftToR S N a.val (x ⟨armRightLeg a.val, (hBdry a.val).2.mpr (Finset.mem_sdiff.mp a.2).2⟩)).1
  let vBd : ∀ a : Fin 3, shiftUnitDom S N a := fun a =>
    if ha : a ∈ U then (shiftToL S N a (x ⟨armLeftLeg a, (hBdry a).1.mpr ha⟩)).2
    else (shiftToR S N a (x ⟨armRightLeg a, (hBdry a).2.mpr ha⟩)).2
  change evalSubTNK theta222Inc (shiftTwinTensor S N mkX mkY b) A (boundaryLegs theta222Inc A) x =
    ∑ j : SnkIdx S,
      if SnkMatches S U b j bdI bdO then
        mkY b j (shiftOfA S N (shiftToA S N vBd + if b then shiftRedN S N (unitInd S U) else 0))
      else 0
  have hBi : ∀ a : Fin 3,
      (armLeftLeg a ∈ A.biUnion theta222Inc ↔ a ∈ U) ∧
      armRightLeg a ∈ A.biUnion theta222Inc := by
    intro a
    simp only [Finset.mem_biUnion, U, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ⟨1, h1A, (theta222_legTouch a 1).2.mpr (Or.inl rfl)⟩⟩
    constructor
    · rintro ⟨e, heA, hle⟩
      rcases (theta222_legTouch a e).1.mp hle with rfl | rfl
      · exact absurd heA h0NotA
      · exact heA
    · intro haA; exact ⟨armSite a, haA, (theta222_legTouch a (armSite a)).1.mpr (Or.inr rfl)⟩
  let W := A.biUnion theta222Inc \ boundaryLegs theta222Inc A
  have hWmem : ∀ a : Fin 3, armLeftLeg a ∉ W ∧ (armRightLeg a ∈ W ↔ a ∈ U) := by
    intro a; simp [W, U, hBi a, hBdry a]
  let eW : (LegAssign S.OutIdx U × LegAssign (shiftUnitDom S N) U) ≃ LegAssign (shiftWireDom S N) W :=
    { toFun := fun ⟨jIn, vIn⟩ l =>
        match l with
        | ⟨0, hl⟩ => absurd hl (hWmem 0).1
        | ⟨1, hl⟩ => absurd hl (hWmem 1).1
        | ⟨2, hl⟩ => absurd hl (hWmem 2).1
        | ⟨3, hl⟩ => shiftOfR S N 0 (jIn ⟨0, (hWmem 0).2.mp hl⟩, vIn ⟨0, (hWmem 0).2.mp hl⟩)
        | ⟨4, hl⟩ => shiftOfR S N 1 (jIn ⟨1, (hWmem 1).2.mp hl⟩, vIn ⟨1, (hWmem 1).2.mp hl⟩)
        | ⟨5, hl⟩ => shiftOfR S N 2 (jIn ⟨2, (hWmem 2).2.mp hl⟩, vIn ⟨2, (hWmem 2).2.mp hl⟩)
      invFun := fun w =>
        (fun a => (shiftToR S N a.val (w ⟨armRightLeg a.val, (hWmem a.val).2.mpr a.2⟩)).1,
         fun a => (shiftToR S N a.val (w ⟨armRightLeg a.val, (hWmem a.val).2.mpr a.2⟩)).2)
      left_inv := fun ⟨_, _⟩ =>
        Prod.ext (funext fun ⟨a, _⟩ => by
          match a with
          | 0 => exact congrArg Prod.fst (shiftToR_ofR S N 0 _)
          | 1 => exact congrArg Prod.fst (shiftToR_ofR S N 1 _)
          | 2 => exact congrArg Prod.fst (shiftToR_ofR S N 2 _))
                 (funext fun ⟨a, _⟩ => by
          match a with
          | 0 => exact congrArg Prod.snd (shiftToR_ofR S N 0 _)
          | 1 => exact congrArg Prod.snd (shiftToR_ofR S N 1 _)
          | 2 => exact congrArg Prod.snd (shiftToR_ofR S N 2 _))
      right_inv := fun w => by
        funext ⟨l, hl⟩
        match l with
        | 0 => exact absurd hl (hWmem 0).1
        | 1 => exact absurd hl (hWmem 1).1
        | 2 => exact absurd hl (hWmem 2).1
        | 3 => exact shiftOfR_toR S N 0 _
        | 4 => exact shiftOfR_toR S N 1 _
        | 5 => exact shiftOfR_toR S N 2 _ }
  have toR_eW : ∀ (jIn : LegAssign S.OutIdx U) (vIn : LegAssign (shiftUnitDom S N) U) (a : ↥U)
      (hl : armRightLeg a.val ∈ W),
      shiftToR S N a.val (eW (jIn, vIn) ⟨armRightLeg a.val, hl⟩) = (jIn a, vIn a) := by
    intro jIn vIn ⟨a, _⟩ hl
    match a with
    | 0 => exact shiftToR_ofR S N 0 _
    | 1 => exact shiftToR_ofR S N 1 _
    | 2 => exact shiftToR_ofR S N 2 _
  let eFac : (Unit ⊕ ↥U) ≃ ↥A :=
    { toFun := fun s =>
        match s with
        | Sum.inl () => ⟨1, h1A⟩
        | Sum.inr a => ⟨armSite a.val, (Finset.mem_filter.mp a.2).2⟩
      invFun := fun e =>
        match e with
        | ⟨0, h⟩ => absurd h h0NotA
        | ⟨1, _⟩ => Sum.inl ()
        | ⟨2, h⟩ => Sum.inr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        | ⟨3, h⟩ => Sum.inr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        | ⟨4, h⟩ => Sum.inr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      left_inv := fun s => by rcases s with ⟨⟩ | ⟨a, _⟩; rfl; fin_cases a <;> rfl
      right_inv := fun ⟨e, he⟩ => by fin_cases e; exact absurd he h0NotA; rfl; rfl; rfl; rfl }
  let vShift : ∀ a : Fin 3, shiftUnitDom S N a :=
    shiftOfA S N (shiftToA S N vBd + if b then shiftRedN S N (unitInd S U) else 0)
  have hShiftFwd : ∀ a : ↥U, shiftUnit S N b a.val (vBd a.val) = vShift a.val := by
    intro ⟨a, ha⟩
    dsimp only [vShift, shiftUnit, shiftOfA]
    by_cases hu : S.isUnit a = true
    · simp only [hu, ↓reduceDIte, Pi.add_apply]
      congr 1; cases b <;> simp [shiftToA, shiftRedN, unitInd, ha, hu]
    · exact (shiftUnitDom_subsingleton S N a hu).elim _ _
  unfold evalSubTNK
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  let vInStar : LegAssign (shiftUnitDom S N) U := fun a => vShift a.val
  have hSumV :
      (∑ jIn : LegAssign S.OutIdx U, ∑ vIn : LegAssign (shiftUnitDom S N) U,
        ∏ e : ↥A, shiftTwinTensor S N mkX mkY b e.val (fun l =>
          if h : l.val ∈ boundaryLegs theta222Inc A then x ⟨l.val, h⟩
          else eW (jIn, vIn) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
      ∑ jIn : LegAssign S.OutIdx U,
        if ∀ a : ↥U, S.mapArm b a.val (bdI a) = some (jIn a) then
          mkY b (fun a => if h : a ∈ U then jIn ⟨a, h⟩ else bdO ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, h⟩⟩) vShift
        else 0 := by
    apply Finset.sum_congr rfl; intro jIn _
    rw [Finset.sum_eq_single vInStar]
    · rw [← Equiv.prod_comp eFac, Fintype.prod_sum_type, Fintype.prod_unique]
      have hHub : shiftTwinTensor S N mkX mkY b (eFac (Sum.inl ())).val (fun l =>
          if h : l.val ∈ boundaryLegs theta222Inc A then x ⟨l.val, h⟩
          else eW (jIn, vInStar) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨1, h1A, l.2⟩, h⟩⟩) =
          mkY b (fun a => if h : a ∈ U then jIn ⟨a, h⟩ else bdO ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, h⟩⟩) vShift := by
        dsimp only [eFac, Equiv.coe_fn_mk, shiftTwinTensor]
        congr 1
        · funext a
          by_cases ha : a ∈ U
          · have hnb : armRightLeg a ∉ boundaryLegs theta222Inc A := fun h => ((hBdry a).2.mp h) ha
            simp only [ha, hnb, ↓reduceDIte]
            exact congrArg Prod.fst (toR_eW jIn vInStar ⟨a, ha⟩ _)
          · have hb : armRightLeg a ∈ boundaryLegs theta222Inc A := (hBdry a).2.mpr ha
            simp only [ha, hb, ↓reduceDIte, bdO]
        · funext a
          by_cases ha : a ∈ U
          · have hnb : armRightLeg a ∉ boundaryLegs theta222Inc A := fun h => ((hBdry a).2.mp h) ha
            simp only [hnb, ↓reduceDIte]
            exact congrArg Prod.snd (toR_eW jIn vInStar ⟨a, ha⟩ _)
          · have hb : armRightLeg a ∈ boundaryLegs theta222Inc A := (hBdry a).2.mpr ha
            have hEqV : vShift a = vBd a := by
              dsimp only [vShift, shiftOfA]
              by_cases hu : S.isUnit a = true
              · simp only [hu, ↓reduceDIte, Pi.add_apply]
                have h0 : (if b then shiftRedN S N (unitInd S U) else 0) a = 0 := by cases b <;> simp [shiftRedN, unitInd, ha]
                rw [h0, add_zero]; simp only [shiftToA, hu, ↓reduceDIte, cast_cast, cast_eq]
              · exact (shiftUnitDom_subsingleton S N a hu).elim _ _
            rw [hEqV]
            simp only [ha, hb, ↓reduceDIte, vBd]
      have hArms : (∏ a : ↥U, shiftTwinTensor S N mkX mkY b (eFac (Sum.inr a)).val (fun l =>
          if h : l.val ∈ boundaryLegs theta222Inc A then x ⟨l.val, h⟩
          else eW (jIn, vInStar) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨armSite a.val, (Finset.mem_filter.mp a.2).2, l.2⟩, h⟩⟩)) =
          if ∀ a : ↥U, S.mapArm b a.val (bdI a) = some (jIn a) then 1 else 0 := by
        have hEach : ∀ a : ↥U,
            shiftTwinTensor S N mkX mkY b (eFac (Sum.inr a)).val (fun l =>
              if h : l.val ∈ boundaryLegs theta222Inc A then x ⟨l.val, h⟩
              else eW (jIn, vInStar) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨armSite a.val, (Finset.mem_filter.mp a.2).2, l.2⟩, h⟩⟩) =
            if S.mapArm b a.val (bdI a) = some (jIn a) then 1 else 0 := by
          intro ⟨a, ha⟩
          have hbL : armLeftLeg a ∈ boundaryLegs theta222Inc A := (hBdry a).1.mpr ha
          have hnbR : armRightLeg a ∉ boundaryLegs theta222Inc A := fun h => ((hBdry a).2.mp h) ha
          have hSh : shiftUnit S N b a (shiftToL S N a (x ⟨armLeftLeg a, hbL⟩)).2 = vShift a := by
            simpa only [vBd, ha, ↓reduceDIte] using hShiftFwd ⟨a, ha⟩
          dsimp only [eFac, Equiv.coe_fn_mk]
          rw [shiftTwinTensor_arm]
          simp only [hbL, hnbR, ↓reduceDIte, toR_eW jIn vInStar ⟨a, ha⟩, vInStar, bdI, hSh, and_true]
        simp_rw [hEach]
        by_cases hall : ∀ a : ↥U, S.mapArm b a.val (bdI a) = some (jIn a)
        · rw [ite_eq_left hall]
          exact Finset.prod_eq_one (fun a _ => by simp only [hall a, ↓reduceIte])
        · rw [ite_eq_right hall]
          push Not at hall; rcases hall with ⟨a₀, ha₀⟩
          exact Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp only [ha₀, ↓reduceIte])
      rw [hHub, hArms]; split_ifs <;> simp
    · intro vIn _ hneV
      have hEx : ∃ a : ↥U, vIn a ≠ vInStar a := by
        by_contra hall; push Not at hall; exact hneV (funext hall)
      rcases hEx with ⟨⟨a₀, ha₀⟩, hne0⟩
      rw [← Equiv.prod_comp eFac, Fintype.prod_sum_type]
      apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨a₀, ha₀⟩ : ↥U))
      have hbL : armLeftLeg a₀ ∈ boundaryLegs theta222Inc A := (hBdry a₀).1.mpr ha₀
      have hnbR : armRightLeg a₀ ∉ boundaryLegs theta222Inc A := fun h => ((hBdry a₀).2.mp h) ha₀
      have hSh : shiftUnit S N b a₀ (shiftToL S N a₀ (x ⟨armLeftLeg a₀, hbL⟩)).2 = vShift a₀ := by
        simpa only [vBd, ha₀, ↓reduceDIte] using hShiftFwd ⟨a₀, ha₀⟩
      dsimp only [eFac, Equiv.coe_fn_mk]
      rw [shiftTwinTensor_arm]
      simp only [hbL, hnbR, ↓reduceDIte, toR_eW jIn vIn ⟨a₀, ha₀⟩, hSh]
      have hNe' : vShift a₀ ≠ vIn ⟨a₀, ha₀⟩ := hne0.symm
      simp only [hNe', and_false, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ vInStar) h
  rw [hSumV]
  let emb (jIn : LegAssign S.OutIdx U) : SnkIdx S :=
    fun a => if h : a ∈ U then jIn ⟨a, h⟩ else bdO ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, h⟩⟩
  have hInj : Function.Injective emb := fun j₁ j₂ h => funext fun a => by
    have := congrFun h a.val; simp only [emb, a.2, ↓reduceDIte] at this; exact this
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
  · rw [Finset.sum_image (fun _ _ _ _ h => hInj h)]
    apply Finset.sum_congr rfl; intro jIn _
    have hIff : SnkMatches S U b (emb jIn) bdI bdO ↔ ∀ a : ↥U, S.mapArm b a.val (bdI a) = some (jIn a) := by
      unfold SnkMatches
      constructor
      · intro h a; simpa [emb, a.2] using h.1 a
      · intro h; exact ⟨fun a => by simpa [emb, a.2] using h a,
          fun a => by have hn : a.val ∉ U := (Finset.mem_sdiff.mp a.2).2; simp [emb, hn]⟩
    simp only [hIff]; rfl
  · intro j _ hNot
    have hNotM : ¬ SnkMatches S U b j bdI bdO := fun hm => by
      apply hNot
      refine Finset.mem_image.mpr ⟨fun a => j a.val, Finset.mem_univ _, ?_⟩
      funext a; by_cases ha : a ∈ U
      · simp only [emb, ha, ↓reduceDIte]
      · simp only [emb, ha, ↓reduceDIte]; exact (hm.2 ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩).symm
    simp only [hNotM, ↓reduceIte]

open Classical in
private lemma shiftTwinTensor_fullEval {K : Type} [Field K] (S : PartialShiftShape) (N : ℕ) [NeZero N]
    (mkX : Bool → SrcIdx S → (∀ a : Fin 3, shiftUnitDom S N a) → K)
    (mkY : Bool → SnkIdx S → (∀ a : Fin 3, shiftUnitDom S N a) → K)
    (b : Bool) :
    evalFullTNK theta222Inc (shiftTwinTensor S N mkX mkY b) ∅ emptyLegAssign =
      ∑ i : SrcIdx S, ∑ j : SnkIdx S,
        if IsTargetTerm S b i j then
          ∑ u : (∀ k : Fin 3, shiftUnitDom S N k), mkX b i u * mkY b j (fun k => shiftUnit S N b k (u k))
        else 0 := by
  rw [show evalFullTNK theta222Inc (shiftTwinTensor S N mkX mkY b) ∅ emptyLegAssign =
      ∑ a : (∀ k : Fin 3, shiftWireDom S N (armLeftLeg k)),
        ∑ c : (∀ k : Fin 3, shiftWireDom S N (armRightLeg k)),
          shiftTwinTensor S N mkX mkY b 0 (thetaLeg0 a) *
          shiftTwinTensor S N mkX mkY b 1 (thetaLeg1 c) *
          ∏ k : Fin 3, shiftTwinTensor S N mkX mkY b (armSite k) (thetaLegArm k (a k) (c k)) from by
    have h := theta222_full_eq_star (shiftTwinTensor S N mkX mkY b) (shiftTwinTensor S N mkX mkY b)
    simpa [evalThetaStar] using h.1]
  let eL : (SrcIdx S × (∀ k : Fin 3, shiftUnitDom S N k)) ≃ (∀ k : Fin 3, shiftWireDom S N (armLeftLeg k)) :=
    { toFun := fun ⟨i, u⟩ k => shiftOfL S N k (i k, u k)
      invFun := fun a => (fun k => (shiftToL S N k (a k)).1, fun k => (shiftToL S N k (a k)).2)
      left_inv := fun ⟨i, u⟩ => Prod.ext (funext fun k => congrArg Prod.fst (shiftToL_ofL S N k (i k, u k)))
                                         (funext fun k => congrArg Prod.snd (shiftToL_ofL S N k (i k, u k)))
      right_inv := fun a => funext fun k => shiftOfL_toL S N k (a k) }
  let eR : (SnkIdx S × (∀ k : Fin 3, shiftUnitDom S N k)) ≃ (∀ k : Fin 3, shiftWireDom S N (armRightLeg k)) :=
    { toFun := fun ⟨j, v⟩ k => shiftOfR S N k (j k, v k)
      invFun := fun c => (fun k => (shiftToR S N k (c k)).1, fun k => (shiftToR S N k (c k)).2)
      left_inv := fun ⟨j, v⟩ => Prod.ext (funext fun k => congrArg Prod.fst (shiftToR_ofR S N k (j k, v k)))
                                         (funext fun k => congrArg Prod.snd (shiftToR_ofR S N k (j k, v k)))
      right_inv := fun c => funext fun k => shiftOfR_toR S N k (c k) }
  rw [← Equiv.sum_comp eL, Fintype.sum_prod_type]
  simp_rw [← Equiv.sum_comp eR, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  have hArmEval : ∀ (k : Fin 3) (u v : ∀ a : Fin 3, shiftUnitDom S N a),
      shiftTwinTensor S N mkX mkY b (armSite k) (thetaLegArm k (eL (i, u) k) (eR (j, v) k)) =
        if S.mapArm b k (i k) = some (j k) ∧ shiftUnit S N b k (u k) = v k then 1 else 0 := by
    intro k u v
    rw [shiftTwinTensor_arm]
    have hL : shiftToL S N k (thetaLegArm k (eL (i, u) k) (eR (j, v) k) ⟨armLeftLeg k, by fin_cases k <;> decide⟩) = (i k, u k) := by
      have h1 : thetaLegArm k (eL (i, u) k) (eR (j, v) k) ⟨armLeftLeg k, by fin_cases k <;> decide⟩ = shiftOfL S N k (i k, u k) := by
        fin_cases k <;> rfl
      rw [h1, shiftToL_ofL]
    have hR : shiftToR S N k (thetaLegArm k (eL (i, u) k) (eR (j, v) k) ⟨armRightLeg k, by fin_cases k <;> decide⟩) = (j k, v k) := by
      have h1 : thetaLegArm k (eL (i, u) k) (eR (j, v) k) ⟨armRightLeg k, by fin_cases k <;> decide⟩ = shiftOfR S N k (j k, v k) := by
        fin_cases k <;> rfl
      rw [h1, shiftToR_ofR]
    rw [hL, hR]
  by_cases hTT : IsTargetTerm S b i j
  · simp only [hTT, ↓reduceIte]
    apply Finset.sum_congr rfl; intro u _
    rw [Finset.sum_eq_single (fun k => shiftUnit S N b k (u k))]
    · have hProd1 : (∏ k : Fin 3, shiftTwinTensor S N mkX mkY b (armSite k)
          (thetaLegArm k (eL (i, u) k) (eR (j, fun k => shiftUnit S N b k (u k)) k))) = 1 := by
        apply Finset.prod_eq_one; intro k _
        rw [hArmEval k u (fun k => shiftUnit S N b k (u k)), hTT k]; simp
      have hH0 : shiftTwinTensor S N mkX mkY b 0 (thetaLeg0 (eL (i, u))) = mkX b i u := by
        dsimp only [shiftTwinTensor]; congr 1
        · funext k; have : thetaLeg0 (eL (i, u)) ⟨armLeftLeg k, by fin_cases k <;> decide⟩ = shiftOfL S N k (i k, u k) := by fin_cases k <;> rfl
          rw [this, shiftToL_ofL]
        · funext k; have : thetaLeg0 (eL (i, u)) ⟨armLeftLeg k, by fin_cases k <;> decide⟩ = shiftOfL S N k (i k, u k) := by fin_cases k <;> rfl
          rw [this, shiftToL_ofL]
      have hH1 : shiftTwinTensor S N mkX mkY b 1 (thetaLeg1 (eR (j, fun k => shiftUnit S N b k (u k)))) =
          mkY b j (fun k => shiftUnit S N b k (u k)) := by
        dsimp only [shiftTwinTensor]; congr 1
        · funext k; have : thetaLeg1 (eR (j, fun k => shiftUnit S N b k (u k))) ⟨armRightLeg k, by fin_cases k <;> decide⟩ =
            shiftOfR S N k (j k, shiftUnit S N b k (u k)) := by fin_cases k <;> rfl
          rw [this, shiftToR_ofR]
        · funext k; have : thetaLeg1 (eR (j, fun k => shiftUnit S N b k (u k))) ⟨armRightLeg k, by fin_cases k <;> decide⟩ =
            shiftOfR S N k (j k, shiftUnit S N b k (u k)) := by fin_cases k <;> rfl
          rw [this, shiftToR_ofR]
      rw [hProd1, mul_one, hH0, hH1]
    · intro v _ hneV
      have hEx : ∃ k : Fin 3, shiftUnit S N b k (u k) ≠ v k := by
        by_contra hall; push Not at hall; exact hneV (funext hall).symm
      rcases hEx with ⟨k₀, hk₀⟩
      have hProd0 : (∏ k : Fin 3, shiftTwinTensor S N mkX mkY b (armSite k)
          (thetaLegArm k (eL (i, u) k) (eR (j, v) k))) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ k₀)
        rw [hArmEval k₀ u v]; simp only [hk₀, and_false, ↓reduceIte]
      rw [hProd0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hTT, ↓reduceIte]
    apply Finset.sum_eq_zero; intro u _
    apply Finset.sum_eq_zero; intro v _
    have hEx : ∃ k : Fin 3, S.mapArm b k (i k) ≠ some (j k) := by
      by_contra hall; push Not at hall; exact hTT hall
    rcases hEx with ⟨k₀, hk₀⟩
    have hProd0 : (∏ k : Fin 3, shiftTwinTensor S N mkX mkY b (armSite k)
        (thetaLegArm k (eL (i, u) k) (eR (j, v) k))) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ k₀)
      rw [hArmEval k₀ u v]; simp only [hk₀, false_and, ↓reduceIte]
    rw [hProd0, mul_zero]

open Classical in
/-- **HEADLINE THEOREM 4D (`separateHub_exists_binaryShiftTwin`):**
Over any characteristic-0 field `K` (in particular `ℚ`, `ℝ`, and `ℂ`), for any connected
separate-hub premise family `P` on `Θ(2,2,2)` and any `PartialShiftShape S` compatible with `P`'s
arm singletons: if SOME live target term `(b_*, i_*, j_*)` has `signedClassCount ≠ 0`, then
there exists an explicit **0/1 tensor-network separating twin** on `theta222Inc` agreeing on all
premises in `P` and separating the full target! -/
theorem separateHub_exists_binaryShiftTwin {K : Type} [Field K] [CharZero K]
    (S : PartialShiftShape) (P : Finset (Finset (Fin 5)))
    (hConn : ∀ A ∈ P, IsFactorConn theta222Inc A)
    (hSep : SeparateHubs P)
    (hFixedArm : ∀ a : Fin 3, ({armSite a} : Finset (Fin 5)) ∈ P → S.isFixed a = true)
    (bStar : Bool) (iStar : SrcIdx S) (jStar : SnkIdx S)
    (hLive : IsLiveTerm S P bStar iStar jStar)
    (hCountNe : signedClassCount S P (targetState S bStar iStar jStar) ≠ 0) :
    ∃ (Dom : Fin 6 → Type) (_ : ∀ l, Fintype (Dom l)) (_ : ∀ l, DecidableEq (Dom l))
      (T₀ T₁ : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)),
      (∀ e x, (T₀ e x = 0 ∨ T₀ e x = 1) ∧ (T₁ e x = 0 ∨ T₁ e x = 1)) ∧
      (∀ A ∈ P, evalSubTNK theta222Inc T₀ A (boundaryLegs theta222Inc A) =
        evalSubTNK theta222Inc T₁ A (boundaryLegs theta222Inc A)) ∧
      evalFullTNK theta222Inc T₀ ∅ ≠ evalFullTNK theta222Inc T₁ ∅ := by
  let pStar : SrcVert S := (bStar, iStar)
  let qStar : SnkVert S := (bStar, jStar)
  let zStar : Fin 3 → ℤ := targetExp S bStar
  let H : AddSubgroup (Fin 3 → ℤ) :=
    { carrier := {e | SrcWalk S P pStar pStar e}
      zero_mem' := .nil pStar
      add_mem' := fun h1 h2 => h1.trans h2
      neg_mem' := fun h1 => h1.symm }
  let G : AddSubgroup (Fin 3 → ℤ) :=
    { carrier := {e | SnkWalk S P qStar qStar e}
      zero_mem' := .nil qStar
      add_mem' := fun h1 h2 => h1.trans h2
      neg_mem' := fun h1 => h1.symm }
  have hSrcEdgeNonUnit : ∀ {p₁ p₂ h}, SrcEdge S P p₁ p₂ h → ∀ a, S.isUnit a = false → h a = 0 := by
    intro p₁ p₂ h he a ha
    rcases he with ⟨U, _, _, _, ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩⟩ <;>
      simp [unitInd, ha]
  have hSnkEdgeNonUnit : ∀ {q₁ q₂ h}, SnkEdge S P q₁ q₂ h → ∀ a, S.isUnit a = false → h a = 0 := by
    intro q₁ q₂ h he a ha
    rcases he with ⟨U, _, _, _, ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩⟩ <;>
      simp [unitInd, ha]
  have hSrcWalkNonUnit : ∀ {p₁ p₂ e}, SrcWalk S P p₁ p₂ e → ∀ a, S.isUnit a = false → e a = 0 := by
    intro p₁ p₂ e w a ha
    induction w with
    | nil _ => rfl
    | cons he _ ih => simp [hSrcEdgeNonUnit he a ha, ih]
  have hSnkWalkNonUnit : ∀ {q₁ q₂ e}, SnkWalk S P q₁ q₂ e → ∀ a, S.isUnit a = false → e a = 0 := by
    intro q₁ q₂ e w a ha
    induction w with
    | nil _ => rfl
    | cons he _ ih => simp [hSnkEdgeNonUnit he a ha, ih]
  let inSrcComp (p : SrcVert S) : Prop := ∃ e, SrcWalk S P pStar p e
  let inSnkComp (q : SnkVert S) : Prop := ∃ e, SnkWalk S P qStar q e
  let π (p : SrcVert S) : Fin 3 → ℤ := if h : inSrcComp p then h.choose else 0
  let ρ (q : SnkVert S) : Fin 3 → ℤ := if h : inSnkComp q then h.choose else 0
  have hπWalk : ∀ p, inSrcComp p → SrcWalk S P pStar p (π p) := fun p hp => by
    simp only [π, hp, ↓reduceDIte]; exact hp.choose_spec
  have hρWalk : ∀ q, inSnkComp q → SnkWalk S P qStar q (ρ q) := fun q hq => by
    simp only [ρ, hq, ↓reduceDIte]; exact hq.choose_spec
  have hSrcNotMark : ∀ p, inSrcComp p → ¬ SrcZeroMark S P p := by
    intro p hp hMark
    apply hLive.2.1
    refine ⟨p, hMark, ?_⟩
    have hRev : SrcWalk S P p pStar (-π p) := (hπWalk p hp).symm
    have hToR : ∀ {a b e}, SrcWalk S P a b e →
        Relation.ReflTransGen (fun u v => ∃ h, SrcEdge S P u v h) a b := by
      intro a b e w; induction w with
      | nil _ => exact .refl
      | cons he _ ih => exact .head ⟨_, he⟩ ih
    exact hToR hRev
  have hSnkNotMark : ∀ q, inSnkComp q → ¬ SnkZeroMark S P q := by
    intro q hq hMark
    apply hLive.2.2
    refine ⟨q, hMark, ?_⟩
    have hRev : SnkWalk S P q qStar (-ρ q) := (hρWalk q hq).symm
    have hToR : ∀ {a b e}, SnkWalk S P a b e →
        Relation.ReflTransGen (fun u v => ∃ h, SnkEdge S P u v h) a b := by
      intro a b e w; induction w with
      | nil _ => exact .refl
      | cons he _ ih => exact .head ⟨_, he⟩ ih
    exact hToR hRev
  have hReachIff : ∀ (p : SrcVert S) (q : SnkVert S) (z : Fin 3 → ℤ),
      inSrcComp p → inSnkComp q →
      (Relation.ReflTransGen (RevMove S P) (pStar, qStar, zStar) (p, q, z) ↔
        (zStar - z - π p - ρ q) ∈ H ⊔ G) := by
    intro p q z hp hq
    rw [revMove_reachable_iff_walks, AddSubgroup.mem_sup]
    constructor
    · rintro ⟨e₁, e₂, w₁, w₂, hz⟩
      refine ⟨e₁ - π p, ?_, e₂ - ρ q, ?_, ?_⟩
      · change SrcWalk S P pStar pStar (e₁ - π p)
        have := w₁.trans (hπWalk p hp).symm
        convert this using 1; abel
      · change SnkWalk S P qStar qStar (e₂ - ρ q)
        have := w₂.trans (hρWalk q hq).symm
        convert this using 1; abel
      · rw [hz]; abel
    · rintro ⟨h, hh, g, hg, hEq⟩
      refine ⟨h + π p, g + ρ q, hh.trans (hπWalk p hp), hg.trans (hρWalk q hq), ?_⟩
      have h2 : h + g + z + π p + ρ q = zStar := by
        calc h + g + z + π p + ρ q
            = (zStar - z - π p - ρ q) + z + π p + ρ q := by rw [hEq]
          _ = zStar := by abel
      rw [← h2]; abel
  let offset (t : Bool × SrcIdx S × SnkIdx S) : Fin 3 → ℤ :=
    zStar - targetExp S t.1 - π (t.1, t.2.1) - ρ (t.1, t.2.2)
  let Bad : Finset (Fin 3 → ℤ) :=
    (Finset.univ.filter (fun t : Bool × SrcIdx S × SnkIdx S =>
      IsTargetTerm S t.1 t.2.1 t.2.2 ∧ inSrcComp (t.1, t.2.1) ∧ inSnkComp (t.1, t.2.2) ∧
      offset t ∉ H ⊔ G)).image offset
  have hBadSpec : ∀ d ∈ Bad, d ∉ H ⊔ G := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨t, ht, rfl⟩
    exact (Finset.mem_filter.mp ht).2.2.2.2
  obtain ⟨N, hNpos, hNsep⟩ := exists_modulus_separating_subgroup (H ⊔ G) Bad hBadSpec
  have : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  let redN := shiftRedN S N
  let Hbar : AddSubgroup (Fin 3 → ZMod N) := H.map redN
  let Gbar : AddSubgroup (Fin 3 → ZMod N) := G.map redN
  have hModIff : ∀ t : Bool × SrcIdx S × SnkIdx S,
      IsTargetTerm S t.1 t.2.1 t.2.2 → inSrcComp (t.1, t.2.1) → inSnkComp (t.1, t.2.2) →
      (redN (offset t) ∈ Hbar ⊔ Gbar ↔ offset t ∈ H ⊔ G) := by
    intro t ht hp hq
    constructor
    · intro hMem
      by_contra hNot
      have hdBad : offset t ∈ Bad :=
        Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht, hp, hq, hNot⟩, rfl⟩
      rw [AddSubgroup.mem_sup] at hMem
      rcases hMem with ⟨_, ⟨h, hh, rfl⟩, _, ⟨g, hg, rfl⟩, hEq⟩
      apply hNsep (offset t) hdBad (h + g) (AddSubgroup.mem_sup.mpr ⟨h, hh, g, hg, rfl⟩)
      intro a
      by_cases ha : S.isUnit a = true
      · have haEq := congrFun hEq a
        simp only [Pi.add_apply, redN, shiftRedN, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ha, ↓reduceIte] at haEq
        have hSub0 : ((offset t a - (h + g) a : ℤ) : ZMod N) = 0 := by
          simp only [Pi.add_apply]; push_cast; linear_combination -haEq
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hSub0
      · have haf : S.isUnit a = false := Bool.eq_false_iff.mpr ha
        have hOff0 : offset t a = 0 := by
          dsimp only [offset, zStar, targetExp]
          have h1 : (if bStar then unitInd S Finset.univ else 0) a = 0 := by
            cases bStar <;> simp [unitInd, haf]
          have h2 : (if t.1 then unitInd S Finset.univ else 0) a = 0 := by
            cases t.1 <;> simp [unitInd, haf]
          have h3 : π (t.1, t.2.1) a = 0 := hSrcWalkNonUnit (hπWalk _ hp) a haf
          have h4 : ρ (t.1, t.2.2) a = 0 := hSnkWalkNonUnit (hρWalk _ hq) a haf
          simp [h1, h2, h3, h4]
        have hHG0 : (h + g) a = 0 := by
          simp [Pi.add_apply, hSrcWalkNonUnit hh a haf, hSnkWalkNonUnit hg a haf]
        rw [hOff0, hHG0, sub_zero]; exact dvd_zero _
    · intro hMem
      rw [AddSubgroup.mem_sup] at hMem ⊢
      rcases hMem with ⟨h, hh, g, hg, hEq⟩
      exact ⟨redN h, ⟨h, hh, rfl⟩, redN g, ⟨g, hg, rfl⟩, by rw [← map_add, hEq]⟩
  let mkX (b : Bool) (i : SrcIdx S) (u : ∀ a : Fin 3, shiftUnitDom S N a) : K :=
    if inSrcComp (b, i) ∧ shiftToA S N u - redN (π (b, i)) ∈ Hbar then 1 else 0
  let mkY (b : Bool) (j : SnkIdx S) (v : ∀ a : Fin 3, shiftUnitDom S N a) : K :=
    if inSnkComp (b, j) ∧ shiftToA S N v - (redN zStar - redN (ρ (b, j))) ∈ Gbar then 1 else 0
  have hSrcEdgeInv : ∀ {p₁ p₂ h}, SrcEdge S P p₁ p₂ h →
      ∀ u : (∀ a : Fin 3, shiftUnitDom S N a),
        mkX p₂.1 p₂.2 (shiftOfA S N (shiftToA S N u + redN h)) = mkX p₁.1 p₁.2 u := by
    intro p₁ p₂ h he u
    have hCompIff : inSrcComp p₂ ↔ inSrcComp p₁ :=
      ⟨fun ⟨e, w⟩ => ⟨e + (-h), w.trans (SrcWalk.single he.symm)⟩,
       fun ⟨e, w⟩ => ⟨e + h, w.trans (SrcWalk.single he)⟩⟩
    have hNonU : ∀ a, S.isUnit a = false → (shiftToA S N u + redN h) a = 0 := fun a ha => by
      simp [shiftToA, redN, shiftRedN, ha]
    unfold mkX
    rw [shiftToOf S N _ hNonU]
    by_cases hp1 : inSrcComp p₁
    · have hp2 : inSrcComp p₂ := hCompIff.mpr hp1
      have hDiffH : π p₁ + h - π p₂ ∈ H := by
        change SrcWalk S P pStar pStar (π p₁ + h - π p₂)
        have h1 := ((hπWalk p₁ hp1).trans (SrcWalk.single he)).trans (hπWalk p₂ hp2).symm
        convert h1 using 1; abel
      have hDiffHbar : redN (π p₁) + redN h - redN (π p₂) ∈ Hbar := by
        refine ⟨π p₁ + h - π p₂, hDiffH, ?_⟩; simp only [map_sub, map_add]
      have hMemIff : shiftToA S N u + redN h - redN (π p₂) ∈ Hbar ↔ shiftToA S N u - redN (π p₁) ∈ Hbar := by
        have hEq : shiftToA S N u + redN h - redN (π p₂) =
            (shiftToA S N u - redN (π p₁)) + (redN (π p₁) + redN h - redN (π p₂)) := by abel
        rw [hEq]
        exact ⟨fun hm => by simpa using Hbar.sub_mem hm hDiffHbar, fun hm => Hbar.add_mem hm hDiffHbar⟩
      simp only [hp1, hp2, true_and, hMemIff]
    · have hp2 : ¬ inSrcComp p₂ := fun h2 => hp1 (hCompIff.mp h2)
      simp only [hp1, hp2, false_and, ↓reduceIte]
  have hSnkEdgeInv : ∀ {q₁ q₂ h}, SnkEdge S P q₁ q₂ h →
      ∀ v : (∀ a : Fin 3, shiftUnitDom S N a),
        mkY q₂.1 q₂.2 (shiftOfA S N (shiftToA S N v - redN h)) = mkY q₁.1 q₁.2 v := by
    intro q₁ q₂ h he v
    have hCompIff : inSnkComp q₂ ↔ inSnkComp q₁ :=
      ⟨fun ⟨e, w⟩ => ⟨e + (-h), w.trans (SnkWalk.single he.symm)⟩,
       fun ⟨e, w⟩ => ⟨e + h, w.trans (SnkWalk.single he)⟩⟩
    have hNonU : ∀ a, S.isUnit a = false → (shiftToA S N v - redN h) a = 0 := fun a ha => by
      simp [shiftToA, redN, shiftRedN, ha]
    unfold mkY
    rw [shiftToOf S N _ hNonU]
    by_cases hq1 : inSnkComp q₁
    · have hq2 : inSnkComp q₂ := hCompIff.mpr hq1
      have hDiffG : ρ q₁ + h - ρ q₂ ∈ G := by
        change SnkWalk S P qStar qStar (ρ q₁ + h - ρ q₂)
        have h1 := ((hρWalk q₁ hq1).trans (SnkWalk.single he)).trans (hρWalk q₂ hq2).symm
        convert h1 using 1; abel
      have hDiffGbar : redN (ρ q₁) + redN h - redN (ρ q₂) ∈ Gbar := by
        refine ⟨ρ q₁ + h - ρ q₂, hDiffG, ?_⟩; simp only [map_sub, map_add]
      have hMemIff : shiftToA S N v - redN h - (redN zStar - redN (ρ q₂)) ∈ Gbar ↔
          shiftToA S N v - (redN zStar - redN (ρ q₁)) ∈ Gbar := by
        have hEq : shiftToA S N v - redN h - (redN zStar - redN (ρ q₂)) =
            (shiftToA S N v - (redN zStar - redN (ρ q₁))) - (redN (ρ q₁) + redN h - redN (ρ q₂)) := by abel
        rw [hEq]
        exact ⟨fun hm => by simpa using Gbar.add_mem hm hDiffGbar, fun hm => Gbar.sub_mem hm hDiffGbar⟩
      simp only [hq1, hq2, true_and, hMemIff]
    · have hq2 : ¬ inSnkComp q₂ := fun h2 => hq1 (hCompIff.mp h2)
      simp only [hq1, hq2, false_and, ↓reduceIte]
  refine ⟨shiftWireDom S N, fun _ => inferInstance, fun _ => inferInstance,
    shiftTwinTensor S N mkX mkY false, shiftTwinTensor S N mkX mkY true, ?_, ?_, ?_⟩
  · -- All entries are `0` or `1`!
    intro e x
    match e with
    | 0 => simp only [shiftTwinTensor, mkX]; constructor <;> (split_ifs <;> tauto)
    | 1 => simp only [shiftTwinTensor, mkY]; constructor <;> (split_ifs <;> tauto)
    | 2 | 3 | 4 => simp only [shiftTwinTensor]; constructor <;> (split_ifs <;> tauto)
  · -- Verify every separate-hub premise `A ∈ P`!
    intro A hAP
    by_cases h0A : (0 : Fin 5) ∈ A
    · have h1NotA : (1 : Fin 5) ∉ A := fun h1 => hSep A hAP ⟨h0A, h1⟩
      let U : Finset (Fin 3) := Finset.univ.filter (fun a : Fin 3 => armSite a ∈ A)
      have hUmem : U ∈ srcPremMasks P :=
        Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hAP, h0A, h1NotA⟩, rfl⟩
      funext x
      let bdO : LegAssign S.OutIdx U :=
        fun a => (shiftToR S N a.val (x ⟨armRightLeg a.val, (theta222_srcBdry h0A h1NotA a.val).2.mpr a.2⟩)).1
      let bdI : LegAssign S.InIdx (Finset.univ \ U) :=
        fun a => (shiftToL S N a.val (x ⟨armLeftLeg a.val, (theta222_srcBdry h0A h1NotA a.val).1.mpr (Finset.mem_sdiff.mp a.2).2⟩)).1
      let uBd : ∀ a : Fin 3, shiftUnitDom S N a := fun a =>
        if ha : a ∈ U then (shiftToR S N a (x ⟨armRightLeg a, (theta222_srcBdry h0A h1NotA a).2.mpr ha⟩)).2
        else (shiftToL S N a (x ⟨armLeftLeg a, (theta222_srcBdry h0A h1NotA a).1.mpr ha⟩)).2
      rw [shiftTwinTensor_srcEval S N mkX mkY h0A h1NotA x false,
          shiftTwinTensor_srcEval S N mkX mkY h0A h1NotA x true]
      change (∑ i : SrcIdx S, if SrcMatches S U false i bdO bdI then
          mkX false i (shiftOfA S N (shiftToA S N uBd - if false then shiftRedN S N (unitInd S U) else 0)) else 0) =
        ∑ i : SrcIdx S, if SrcMatches S U true i bdO bdI then
          mkX true i (shiftOfA S N (shiftToA S N uBd - if true then shiftRedN S N (unitInd S U) else 0)) else 0
      by_cases hEx0 : ∃ i₀ : SrcIdx S, SrcMatches S U false i₀ bdO bdI
      · rcases hEx0 with ⟨i₀, hi₀⟩
        rw [Finset.sum_eq_single i₀]
        · simp only [hi₀, ↓reduceIte, Bool.false_eq_true, sub_zero, shiftOfTo]
          by_cases hEx1 : ∃ i₁ : SrcIdx S, SrcMatches S U true i₁ bdO bdI
          · rcases hEx1 with ⟨i₁, hi₁⟩
            rw [Finset.sum_eq_single i₁]
            · simp only [hi₁, ↓reduceIte]
              have hEdge : SrcEdge S P (false, i₀) (true, i₁) (-unitInd S U) :=
                ⟨U, hUmem, bdO, bdI, Or.inl ⟨rfl, rfl, hi₀, hi₁, rfl⟩⟩
              have hInv := hSrcEdgeInv hEdge uBd
              simpa [redN, map_neg, sub_eq_add_neg] using hInv.symm
            · intro i _ hne; have hnm : ¬ SrcMatches S U true i bdO bdI := fun h => hne (h.unique hi₁)
              simp only [hnm, ↓reduceIte]
            · intro h; exact absurd (Finset.mem_univ i₁) h
          · have hMark : SrcZeroMark S P (false, i₀) := ⟨U, hUmem, bdO, bdI, hi₀, hEx1⟩
            have hNotComp : ¬ inSrcComp (false, i₀) := fun hc => hSrcNotMark (false, i₀) hc hMark
            simp only [mkX, hNotComp, false_and, ↓reduceIte]
            symm; apply Finset.sum_eq_zero; intro i _
            have hnm : ¬ SrcMatches S U true i bdO bdI := fun h => hEx1 ⟨i, h⟩
            simp only [hnm, ↓reduceIte]
        · intro i _ hne; have hnm : ¬ SrcMatches S U false i bdO bdI := fun h => hne (h.unique hi₀)
          simp only [hnm, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      · have h0 : (∑ i : SrcIdx S, if SrcMatches S U false i bdO bdI then
            mkX false i (shiftOfA S N (shiftToA S N uBd - if false then shiftRedN S N (unitInd S U) else 0)) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro i _
          have hnm : ¬ SrcMatches S U false i bdO bdI := fun h => hEx0 ⟨i, h⟩
          simp only [hnm, ↓reduceIte]
        rw [h0]; symm
        apply Finset.sum_eq_zero; intro i₁ _
        by_cases hi₁ : SrcMatches S U true i₁ bdO bdI
        · have hMark : SrcZeroMark S P (true, i₁) := ⟨U, hUmem, bdO, bdI, hi₁, hEx0⟩
          have hNotComp : ¬ inSrcComp (true, i₁) := fun hc => hSrcNotMark (true, i₁) hc hMark
          simp only [hi₁, ↓reduceIte, mkX, hNotComp, false_and]
        · simp only [hi₁, ↓reduceIte]
    · by_cases h1A : (1 : Fin 5) ∈ A
      · let U : Finset (Fin 3) := Finset.univ.filter (fun a : Fin 3 => armSite a ∈ A)
        have hUmem : U ∈ snkPremMasks P :=
          Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hAP, h1A, h0A⟩, rfl⟩
        funext x
        let bdI : LegAssign S.InIdx U :=
          fun a => (shiftToL S N a.val (x ⟨armLeftLeg a.val, (theta222_snkBdry h0A h1A a.val).1.mpr a.2⟩)).1
        let bdO : LegAssign S.OutIdx (Finset.univ \ U) :=
          fun a => (shiftToR S N a.val (x ⟨armRightLeg a.val, (theta222_snkBdry h0A h1A a.val).2.mpr (Finset.mem_sdiff.mp a.2).2⟩)).1
        let vBd : ∀ a : Fin 3, shiftUnitDom S N a := fun a =>
          if ha : a ∈ U then (shiftToL S N a (x ⟨armLeftLeg a, (theta222_snkBdry h0A h1A a).1.mpr ha⟩)).2
          else (shiftToR S N a (x ⟨armRightLeg a, (theta222_snkBdry h0A h1A a).2.mpr ha⟩)).2
        rw [shiftTwinTensor_snkEval S N mkX mkY h0A h1A x false,
            shiftTwinTensor_snkEval S N mkX mkY h0A h1A x true]
        change (∑ j : SnkIdx S, if SnkMatches S U false j bdI bdO then
            mkY false j (shiftOfA S N (shiftToA S N vBd + if false then shiftRedN S N (unitInd S U) else 0)) else 0) =
          ∑ j : SnkIdx S, if SnkMatches S U true j bdI bdO then
            mkY true j (shiftOfA S N (shiftToA S N vBd + if true then shiftRedN S N (unitInd S U) else 0)) else 0
        by_cases hEx0 : ∃ j₀ : SnkIdx S, SnkMatches S U false j₀ bdI bdO
        · rcases hEx0 with ⟨j₀, hj₀⟩
          rw [Finset.sum_eq_single j₀]
          · simp only [hj₀, ↓reduceIte, Bool.false_eq_true, add_zero, shiftOfTo]
            by_cases hEx1 : ∃ j₁ : SnkIdx S, SnkMatches S U true j₁ bdI bdO
            · rcases hEx1 with ⟨j₁, hj₁⟩
              rw [Finset.sum_eq_single j₁]
              · simp only [hj₁, ↓reduceIte]
                have hEdge : SnkEdge S P (false, j₀) (true, j₁) (-unitInd S U) :=
                  ⟨U, hUmem, bdI, bdO, Or.inl ⟨rfl, rfl, hj₀, hj₁, rfl⟩⟩
                have hInv := hSnkEdgeInv hEdge vBd
                simpa [redN, map_neg, sub_neg_eq_add] using hInv.symm
              · intro j _ hne; have hnm : ¬ SnkMatches S U true j bdI bdO := fun h => hne (h.unique hj₁)
                simp only [hnm, ↓reduceIte]
              · intro h; exact absurd (Finset.mem_univ j₁) h
            · have hMark : SnkZeroMark S P (false, j₀) := ⟨U, hUmem, bdI, bdO, hj₀, hEx1⟩
              have hNotComp : ¬ inSnkComp (false, j₀) := fun hc => hSnkNotMark (false, j₀) hc hMark
              simp only [mkY, hNotComp, false_and, ↓reduceIte]
              symm; apply Finset.sum_eq_zero; intro j _
              have hnm : ¬ SnkMatches S U true j bdI bdO := fun h => hEx1 ⟨j, h⟩
              simp only [hnm, ↓reduceIte]
          · intro j _ hne; have hnm : ¬ SnkMatches S U false j bdI bdO := fun h => hne (h.unique hj₀)
            simp only [hnm, ↓reduceIte]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        · have h0 : (∑ j : SnkIdx S, if SnkMatches S U false j bdI bdO then
              mkY false j (shiftOfA S N (shiftToA S N vBd + if false then shiftRedN S N (unitInd S U) else 0)) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro j _
            have hnm : ¬ SnkMatches S U false j bdI bdO := fun h => hEx0 ⟨j, h⟩
            simp only [hnm, ↓reduceIte]
          rw [h0]; symm
          apply Finset.sum_eq_zero; intro j₁ _
          by_cases hj₁ : SnkMatches S U true j₁ bdI bdO
          · have hMark : SnkZeroMark S P (true, j₁) := ⟨U, hUmem, bdI, bdO, hj₁, hEx0⟩
            have hNotComp : ¬ inSnkComp (true, j₁) := fun hc => hSnkNotMark (true, j₁) hc hMark
            simp only [hj₁, ↓reduceIte, mkY, hNotComp, false_and]
          · simp only [hj₁, ↓reduceIte]
      · -- Neither hub in `A`: by connectedness, `A = {armSite a}`, so `S.isFixed a = true`!
        rcases (hConn A hAP).1 with ⟨e₀, he₀A⟩
        have hSing : A = {e₀} := by
          ext e; simp only [Finset.mem_singleton]
          constructor
          · intro he
            have hp := (hConn A hAP).2 e₀ he₀A e he
            clear he
            induction hp with
            | refl => rfl
            | @tail a b _ hab ih =>
              rcases hab with ⟨haA, hbA, ⟨l, hl⟩⟩
              have hla := (Finset.mem_inter.mp hl).1
              have hlb := (Finset.mem_inter.mp hl).2
              have habEq : a = b := by
                fin_cases a <;> fin_cases b <;>
                  first | rfl | exact absurd haA h0A | exact absurd haA h1A
                        | exact absurd hbA h0A | exact absurd hbA h1A
                        | (fin_cases l <;> simp [theta222Inc] at hla hlb)
              exact habEq.symm.trans ih
          · rintro rfl; exact he₀A
        subst hSing
        have hTeq : shiftTwinTensor S N mkX mkY false e₀ = shiftTwinTensor S N mkX mkY true e₀ := by
          match e₀ with
          | 0 => exact absurd (Finset.mem_singleton_self 0) h0A
          | 1 => exact absurd (Finset.mem_singleton_self 1) h1A
          | 2 =>
            have hf := S.fixed_spec 0 (hFixedArm 0 hAP)
            funext x; simp only [shiftTwinTensor, shiftUnit_eq_of_not_unit S N _ 0 hf.1, hf.2]
          | 3 =>
            have hf := S.fixed_spec 1 (hFixedArm 1 hAP)
            funext x; simp only [shiftTwinTensor, shiftUnit_eq_of_not_unit S N _ 1 hf.1, hf.2]
          | 4 =>
            have hf := S.fixed_spec 2 (hFixedArm 2 hAP)
            funext x; simp only [shiftTwinTensor, shiftUnit_eq_of_not_unit S N _ 2 hf.1, hf.2]
        funext x; unfold evalSubTNK
        apply Finset.sum_congr rfl; intro w _
        apply Finset.prod_congr rfl; intro e _
        have heSub : e = ⟨e₀, Finset.mem_singleton_self e₀⟩ := Subtype.ext (Finset.mem_singleton.mp e.2)
        rw [heSub, hTeq]
  · -- Full target separation via `finiteCosetIndicator_signedCount`!
    rw [hnTensorK_empty_ne_iff]
    let IntCard : ℕ := (Finset.univ.filter (fun g : Fin 3 → ZMod N => g ∈ Hbar ∧ g ∈ Gbar)).card
    have hIntPos : 0 < IntCard :=
      Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Hbar.zero_mem, Gbar.zero_mem⟩⟩
    have hFullWorld : ∀ b : Bool,
        evalFullTNK theta222Inc (shiftTwinTensor S N mkX mkY b) ∅ emptyLegAssign =
          ∑ i : SrcIdx S, ∑ j : SnkIdx S,
            if IsTargetTerm S b i j ∧ inSrcComp (b, i) ∧ inSnkComp (b, j) ∧
                offset (b, i, j) ∈ H ⊔ G then (IntCard : K)
            else 0 := by
      intro b
      rw [shiftTwinTensor_fullEval]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      by_cases hTT : IsTargetTerm S b i j
      · by_cases hC : inSrcComp (b, i) ∧ inSnkComp (b, j)
        · simp only [hTT, hC.1, hC.2, true_and, ↓reduceIte]
          have hToShift : ∀ u : (∀ k : Fin 3, shiftUnitDom S N k),
              shiftToA S N (fun k => shiftUnit S N b k (u k)) = shiftToA S N u + redN (targetExp S b) := by
            intro u; funext a
            by_cases hu : S.isUnit a = true
            · cases b <;> simp [shiftToA, shiftUnit, redN, shiftRedN, targetExp, unitInd, hu]
            · simp [shiftToA, redN, shiftRedN, hu]
          have hSubEq :
              (∑ u : (∀ k : Fin 3, shiftUnitDom S N k),
                mkX b i u * mkY b j (fun k => shiftUnit S N b k (u k))) =
              ∑ v : (Fin 3 → ZMod N),
                (if v - redN (π (b, i)) ∈ Hbar then (1 : K) else 0) *
                (if v - (redN zStar - redN (ρ (b, j)) - redN (targetExp S b)) ∈ Gbar then (1 : K) else 0) := by
            have hInjToA : Function.Injective (shiftToA S N) := fun u₁ u₂ h => by
              rw [← shiftOfTo S N u₁, ← shiftOfTo S N u₂, h]
            symm
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (shiftToA S N)))]
            · rw [Finset.sum_image (fun _ _ _ _ h => hInjToA h)]
              apply Finset.sum_congr rfl; intro u _
              simp only [mkX, mkY, hC.1, hC.2, true_and, hToShift]
              have hEqG : shiftToA S N u + redN (targetExp S b) - (redN zStar - redN (ρ (b, j))) =
                  shiftToA S N u - (redN zStar - redN (ρ (b, j)) - redN (targetExp S b)) := by abel
              rw [hEqG]
            · intro v _ hvNot
              by_cases h1 : v - redN (π (b, i)) ∈ Hbar
              · exfalso; apply hvNot
                refine Finset.mem_image.mpr ⟨shiftOfA S N v, Finset.mem_univ _, shiftToOf S N v (fun a ha => ?_)⟩
                rcases h1 with ⟨h, _, hhEq⟩
                have haEq := congrFun hhEq a
                simp only [redN, shiftRedN, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.sub_apply, ha,
                  Bool.false_eq_true, ↓reduceIte, sub_zero] at haEq
                exact haEq.symm
              · simp only [h1, ↓reduceIte, zero_mul]
          rw [hSubEq, finiteCosetIndicator_signedCount Hbar Gbar]
          have hOffEq : redN zStar - redN (ρ (b, j)) - redN (targetExp S b) - redN (π (b, i)) =
              redN (offset (b, i, j)) := by
            dsimp only [offset]; simp only [map_sub]; abel
          rw [hOffEq, hModIff (b, i, j) hTT hC.1 hC.2]
        · simp only [hTT, ↓reduceIte]
          have hNotBoth : ¬ (inSrcComp (b, i) ∧ inSnkComp (b, j) ∧ offset (b, i, j) ∈ H ⊔ G) :=
            fun h => hC ⟨h.1, h.2.1⟩
          simp only [hNotBoth, and_false, ↓reduceIte]
          apply Finset.sum_eq_zero; intro u _
          rcases not_and_or.mp hC with h1 | h2
          · simp [mkX, h1]
          · simp [mkY, h2]
      · simp only [hTT, false_and, ↓reduceIte]
    intro hFullEq
    have hDiff :
        evalFullTNK theta222Inc (shiftTwinTensor S N mkX mkY false) ∅ emptyLegAssign -
          evalFullTNK theta222Inc (shiftTwinTensor S N mkX mkY true) ∅ emptyLegAssign =
        (signedClassCount S P (targetState S bStar iStar jStar) : K) * (IntCard : K) := by
      rw [hFullWorld false, hFullWorld true]
      have hLiveEq : ∀ (b : Bool) (i : SrcIdx S) (j : SnkIdx S),
          (IsTargetTerm S b i j ∧ inSrcComp (b, i) ∧ inSnkComp (b, j) ∧ offset (b, i, j) ∈ H ⊔ G) ↔
          (IsLiveTerm S P b i j ∧
            Relation.ReflTransGen (RevMove S P) (targetState S bStar iStar jStar) (targetState S b i j)) := by
        intro b i j
        constructor
        · rintro ⟨hTT, hC1, hC2, hOff⟩
          have hR := (hReachIff (b, i) (b, j) (targetExp S b) hC1 hC2).mpr hOff
          refine ⟨⟨hTT, ?_, ?_⟩, hR⟩
          · rintro ⟨p₀, hM, hp⟩
            apply hLive.2.1
            have hRev : Relation.ReflTransGen (fun u v => ∃ h, SrcEdge S P u v h) (b, i) pStar := by
              have hToR : ∀ {x y e}, SrcWalk S P x y e →
                  Relation.ReflTransGen (fun u v => ∃ h, SrcEdge S P u v h) x y := by
                intro x y e w; induction w with
                | nil _ => exact .refl
                | cons he _ ih => exact .head ⟨_, he⟩ ih
              exact hToR (hπWalk (b, i) hC1).symm
            exact ⟨p₀, hM, hp.trans hRev⟩
          · rintro ⟨q₀, hM, hq⟩
            apply hLive.2.2
            have hRev : Relation.ReflTransGen (fun u v => ∃ h, SnkEdge S P u v h) (b, j) qStar := by
              have hToR : ∀ {x y e}, SnkWalk S P x y e →
                  Relation.ReflTransGen (fun u v => ∃ h, SnkEdge S P u v h) x y := by
                intro x y e w; induction w with
                | nil _ => exact .refl
                | cons he _ ih => exact .head ⟨_, he⟩ ih
              exact hToR (hρWalk (b, j) hC2).symm
            exact ⟨q₀, hM, hq.trans hRev⟩
        · rintro ⟨hL, hR⟩
          rcases (revMove_reachable_iff_walks pStar (b, i) qStar (b, j) zStar (targetExp S b)).mp hR with
            ⟨e₁, e₂, w₁, w₂, _⟩
          have hC1 : inSrcComp (b, i) := ⟨e₁, w₁⟩
          have hC2 : inSnkComp (b, j) := ⟨e₂, w₂⟩
          exact ⟨hL.1, hC1, hC2, (hReachIff (b, i) (b, j) (targetExp S b) hC1 hC2).mp hR⟩
      unfold signedClassCount
      rw [Int.cast_sum, Finset.sum_mul, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      simp_rw [Fintype.sum_prod_type]
      simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_ite, Int.cast_neg, Int.cast_one,
        Int.cast_zero, ite_mul, neg_mul, one_mul, zero_mul]
      have hNeg : (∑ i : SrcIdx S, ∑ j : SnkIdx S,
          if IsLiveTerm S P true i j ∧
              Relation.ReflTransGen (RevMove S P) (targetState S bStar iStar jStar) (targetState S true i j) then
            -(IntCard : K)
          else 0) =
        -(∑ i : SrcIdx S, ∑ j : SnkIdx S,
          if IsTargetTerm S true i j ∧ inSrcComp (true, i) ∧ inSnkComp (true, j) ∧
              offset (true, i, j) ∈ H ⊔ G then (IntCard : K)
          else 0) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro i _
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro j _
        simp only [hLiveEq true i j]
        split_ifs <;> simp
      rw [hNeg, ← sub_eq_add_neg]
      congr 1
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      simp only [hLiveEq false i j]
    rw [hFullEq, sub_self] at hDiff
    have hProdNe : (signedClassCount S P (targetState S bStar iStar jStar) : K) * (IntCard : K) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hCountNe) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hIntPos))
    exact hProdNe hDiff.symm

/-! ### 4d. Finite-Automaton Linear-Representation Zero-Test Bound (`binaryFiberCount_rowSpanZero`) -/

/-- Row state reached by an `s`-state linear representation `(init, step)` on a word `w : List Alph`. -/
def runLinRep {K Alph : Type} [Field K] {s : ℕ}
    (init : Fin s → K) (step : Alph → Matrix (Fin s) (Fin s) K) : List Alph → (Fin s → K)
  | [] => init
  | a :: w => runLinRep (init ᵥ* step a) step w

lemma runLinRep_append {K Alph : Type} [Field K] {s : ℕ}
    (init : Fin s → K) (step : Alph → Matrix (Fin s) (Fin s) K) (w₁ w₂ : List Alph) :
    runLinRep init step (w₁ ++ w₂) = runLinRep (runLinRep init step w₁) step w₂ := by
  induction w₁ generalizing init with
  | nil => rfl
  | cons a w₁ ih => exact ih (init ᵥ* step a)

lemma runLinRep_concat {K Alph : Type} [Field K] {s : ℕ}
    (init : Fin s → K) (step : Alph → Matrix (Fin s) (Fin s) K) (w : List Alph) (a : Alph) :
    runLinRep init step (w ++ [a]) = runLinRep init step w ᵥ* step a := by
  rw [runLinRep_append]; rfl

/-- Scalar readout of an `s`-state linear representation `(init, step, final)` on word `w`. -/
def evalLinRep {K Alph : Type} [Field K] {s : ℕ}
    (init : Fin s → K) (step : Alph → Matrix (Fin s) (Fin s) K) (final : Fin s → K)
    (w : List Alph) : K :=
  dotProduct (runLinRep init step w) final

/-- **HEADLINE THEOREM 4E (`binaryFiberCount_rowSpanZero`):**
Over **ANY** field `K` (in particular `ℚ`), if an `s`-state linear representation
`(init, step, final)` is nonzero on SOME word `w : List Alph`, then it is already nonzero on a word
of length `≤ s - 1` (by strictly ascending row-span dimension)! -/
theorem binaryFiberCount_rowSpanZero {K Alph : Type} [Field K] {s : ℕ}
    (init : Fin s → K) (step : Alph → Matrix (Fin s) (Fin s) K) (final : Fin s → K)
    (hNe : ∃ w : List Alph, evalLinRep init step final w ≠ 0) :
    ∃ w : List Alph, w.length ≤ s - 1 ∧ evalLinRep init step final w ≠ 0 := by
  classical
  -- First rule out `s = 0` and `init = 0`.
  have hsPos : 1 ≤ s := by
    by_contra hlt
    have hs0 : s = 0 := by omega
    subst hs0
    rcases hNe with ⟨w, hw⟩
    exact hw (by simp [evalLinRep, dotProduct])
  have hInitNe : init ≠ 0 := by
    intro h0
    rcases hNe with ⟨w, hw⟩
    have hZeroRun : ∀ u : List Alph, runLinRep (0 : Fin s → K) step u = 0 := by
      intro u; induction u with
      | nil => rfl
      | cons a u ih =>
        have h0v : (0 : Fin s → K) ᵥ* step a = 0 := by funext j; simp [Matrix.vecMul, dotProduct]
        simp only [runLinRep, h0v]; exact ih
    rw [h0] at hw
    exact hw (by simp [evalLinRep, hZeroRun w])
  -- Define the ascending row-span chain `W k := span {runLinRep init step w | w.length ≤ k}`.
  let W (k : ℕ) : Submodule K (Fin s → K) :=
    Submodule.span K {v : Fin s → K | ∃ w : List Alph, w.length ≤ k ∧ v = runLinRep init step w}
  have hMono : ∀ k : ℕ, W k ≤ W (k + 1) := fun k =>
    Submodule.span_mono (fun v ⟨w, hw, hv⟩ => ⟨w, by omega, hv⟩)
  -- Right-translation linear map `v ↦ v ᵥ* step a`.
  let rMul (a : Alph) : (Fin s → K) →ₗ[K] (Fin s → K) :=
    { toFun := fun v => v ᵥ* step a
      map_add' := fun u v => by
        funext j; simp only [Matrix.vecMul, dotProduct, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        funext j; simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_assoc, Finset.mul_sum] }
  -- If `W k = W (k + 1)`, then `W k` is closed under `rMul a` for every `a : Alph`, hence contains EVERY `runLinRep w`!
  have hStab : ∀ k : ℕ, W k = W (k + 1) → ∀ w : List Alph, runLinRep init step w ∈ W k := by
    intro k hEq
    have hClosed : ∀ (a : Alph) (v : Fin s → K), v ∈ W k → rMul a v ∈ W k := by
      intro a v hv
      have hMapLe : Submodule.map (rMul a) (W k) ≤ W (k + 1) := by
        rw [Submodule.map_span_le]
        rintro _ ⟨w, hw, rfl⟩
        exact Submodule.subset_span ⟨w ++ [a], by simp; omega, (runLinRep_concat init step w a).symm⟩
      rw [← hEq] at hMapLe
      exact hMapLe ⟨v, hv, rfl⟩
    have hClosedWord : ∀ (w : List Alph) (v : Fin s → K), v ∈ W k → runLinRep v step w ∈ W k := by
      intro w; induction w with
      | nil => intro v hv; exact hv
      | cons a w ih => intro v hv; exact ih (v ᵥ* step a) (hClosed a v hv)
    intro w
    exact hClosedWord w init (Submodule.subset_span ⟨[], by simp, rfl⟩)
  -- Therefore EVERY `runLinRep init step w` lies in `W (s - 1)`!
  have hAllIn : ∀ w : List Alph, runLinRep init step w ∈ W (s - 1) := by
    by_cases hSome : ∃ k < s - 1, W k = W (k + 1)
    · rcases hSome with ⟨k, hk, hEq⟩
      have hLe : W k ≤ W (s - 1) :=
        Submodule.span_mono (fun v ⟨w, hw, hv⟩ => ⟨w, by omega, hv⟩)
      exact fun w => hLe (hStab k hEq w)
    · push Not at hSome
      have hRank0 : 1 ≤ Module.finrank K (W 0) := by
        have hMem0 : init ∈ W 0 := Submodule.subset_span ⟨[], le_rfl, rfl⟩
        by_contra hlt
        have h0 : Module.finrank K (W 0) = 0 := by omega
        have hBot := Submodule.finrank_eq_zero.mp h0
        exact hInitNe ((Submodule.mem_bot K).mp (hBot ▸ hMem0))
      have hGrow : ∀ k : ℕ, k ≤ s - 1 → k + 1 ≤ Module.finrank K (W k) := by
        intro k; induction k with
        | zero => intro _; exact hRank0
        | succ k ih =>
          intro hk
          have hlt : W k < W (k + 1) := lt_of_le_of_ne (hMono k) (hSome k (by omega))
          have hfl := Submodule.finrank_lt_finrank_of_lt hlt
          have := ih (by omega)
          omega
      have hTop : W (s - 1) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have hGe := hGrow (s - 1) le_rfl
        have hLe := Submodule.finrank_le (W (s - 1))
        have hAmb : Module.finrank K (Fin s → K) = s := by
          rw [Module.finrank_pi_fintype, Finset.sum_const, smul_eq_mul,
              Module.finrank_self, mul_one, Finset.card_univ, Fintype.card_fin]
        omega
      intro w; rw [hTop]; trivial
  -- Now conclude by contradiction!
  by_contra hAllZero
  push Not at hAllZero
  let readout : (Fin s → K) →ₗ[K] K :=
    { toFun := fun v => dotProduct v final
      map_add' := fun u v => by
        simp only [dotProduct, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [dotProduct, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  have hVanish : W (s - 1) ≤ LinearMap.ker readout := by
    rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    exact hAllZero w hw
  rcases hNe with ⟨w, hw⟩
  exact hw (hVanish (hAllIn w))

/-- Direct-sum corollary for the difference of two linear representations of sizes `s₁, s₂`
(e.g., two determinized DFA fiber-counting representations): if they differ on some word, they
already differ on a word of length `≤ s₁ + s₂ - 1`! -/
theorem binaryFiberCount_diff_bound {K Alph : Type} [Field K] {s₁ s₂ : ℕ}
    (init₁ : Fin s₁ → K) (step₁ : Alph → Matrix (Fin s₁) (Fin s₁) K) (final₁ : Fin s₁ → K)
    (init₂ : Fin s₂ → K) (step₂ : Alph → Matrix (Fin s₂) (Fin s₂) K) (final₂ : Fin s₂ → K)
    (hNe : ∃ w : List Alph, evalLinRep init₁ step₁ final₁ w ≠ evalLinRep init₂ step₂ final₂ w) :
    ∃ w : List Alph, w.length ≤ s₁ + s₂ - 1 ∧
      evalLinRep init₁ step₁ final₁ w ≠ evalLinRep init₂ step₂ final₂ w := by
  let eSum : Fin s₁ ⊕ Fin s₂ ≃ Fin (s₁ + s₂) :=
    { toFun := fun x =>
        match x with
        | Sum.inl i => ⟨i.val, by have := i.isLt; omega⟩
        | Sum.inr j => ⟨s₁ + j.val, by have := j.isLt; omega⟩
      invFun := fun k =>
        if h : k.val < s₁ then Sum.inl ⟨k.val, h⟩
        else Sum.inr ⟨k.val - s₁, by have := k.isLt; omega⟩
      left_inv := fun x => by
        cases x with
        | inl i => simp only [i.2, ↓reduceDIte]
        | inr j =>
          have h : ¬ (s₁ + j.val < s₁) := by omega
          simp only [h, ↓reduceDIte]
          exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
      right_inv := fun k => by
        by_cases h : k.val < s₁
        · simp only [h, ↓reduceDIte]
        · simp only [h, ↓reduceDIte]; exact Fin.ext (by dsimp only; omega) }
  let init : Fin (s₁ + s₂) → K := fun i =>
    match eSum.symm i with
    | Sum.inl i₁ => init₁ i₁
    | Sum.inr i₂ => init₂ i₂
  let final : Fin (s₁ + s₂) → K := fun i =>
    match eSum.symm i with
    | Sum.inl i₁ => final₁ i₁
    | Sum.inr i₂ => -final₂ i₂
  let step (a : Alph) : Matrix (Fin (s₁ + s₂)) (Fin (s₁ + s₂)) K :=
    Matrix.of fun i j =>
      match eSum.symm i, eSum.symm j with
      | Sum.inl i₁, Sum.inl j₁ => step₁ a i₁ j₁
      | Sum.inr i₂, Sum.inr j₂ => step₂ a i₂ j₂
      | _, _ => 0
  have hRun : ∀ (w : List Alph) (v₁ : Fin s₁ → K) (v₂ : Fin s₂ → K),
      runLinRep (fun i => match eSum.symm i with | Sum.inl i₁ => v₁ i₁ | Sum.inr i₂ => v₂ i₂) step w =
        fun i => match eSum.symm i with
          | Sum.inl i₁ => runLinRep v₁ step₁ w i₁
          | Sum.inr i₂ => runLinRep v₂ step₂ w i₂ := by
    intro w; induction w with
    | nil => intro _ _; rfl
    | cons a w ih =>
      intro v₁ v₂
      simp only [runLinRep]
      have hStep : (fun i => match eSum.symm i with | Sum.inl i₁ => v₁ i₁ | Sum.inr i₂ => v₂ i₂) ᵥ* step a =
          fun j => match eSum.symm j with | Sum.inl j₁ => (v₁ ᵥ* step₁ a) j₁ | Sum.inr j₂ => (v₂ ᵥ* step₂ a) j₂ := by
        funext j
        simp only [Matrix.vecMul, dotProduct]
        rw [← Equiv.sum_comp eSum, Fintype.sum_sum_type]
        cases hj : eSum.symm j with
        | inl j₁ =>
          have h1 : (∑ i₁ : Fin s₁,
              (match eSum.symm (eSum (Sum.inl i₁)) with | Sum.inl k => v₁ k | Sum.inr k => v₂ k) *
              step a (eSum (Sum.inl i₁)) j) = ∑ i₁ : Fin s₁, v₁ i₁ * step₁ a i₁ j₁ := by
            apply Finset.sum_congr rfl; intro i₁ _
            simp only [Equiv.symm_apply_apply, step, Matrix.of_apply, hj]
          have h2 : (∑ i₂ : Fin s₂,
              (match eSum.symm (eSum (Sum.inr i₂)) with | Sum.inl k => v₁ k | Sum.inr k => v₂ k) *
              step a (eSum (Sum.inr i₂)) j) = 0 := by
            apply Finset.sum_eq_zero; intro i₂ _
            simp only [Equiv.symm_apply_apply, step, Matrix.of_apply, hj, mul_zero]
          rw [h1, h2, add_zero]
        | inr j₂ =>
          have h1 : (∑ i₁ : Fin s₁,
              (match eSum.symm (eSum (Sum.inl i₁)) with | Sum.inl k => v₁ k | Sum.inr k => v₂ k) *
              step a (eSum (Sum.inl i₁)) j) = 0 := by
            apply Finset.sum_eq_zero; intro i₁ _
            simp only [Equiv.symm_apply_apply, step, Matrix.of_apply, hj, mul_zero]
          have h2 : (∑ i₂ : Fin s₂,
              (match eSum.symm (eSum (Sum.inr i₂)) with | Sum.inl k => v₁ k | Sum.inr k => v₂ k) *
              step a (eSum (Sum.inr i₂)) j) = ∑ i₂ : Fin s₂, v₂ i₂ * step₂ a i₂ j₂ := by
            apply Finset.sum_congr rfl; intro i₂ _
            simp only [Equiv.symm_apply_apply, step, Matrix.of_apply, hj]
          rw [h1, h2, zero_add]
      rw [hStep]
      exact ih (v₁ ᵥ* step₁ a) (v₂ ᵥ* step₂ a)
  have hEvalDiff : ∀ w : List Alph,
      evalLinRep init step final w =
        evalLinRep init₁ step₁ final₁ w - evalLinRep init₂ step₂ final₂ w := by
    intro w
    unfold evalLinRep dotProduct
    rw [hRun w init₁ init₂, ← Equiv.sum_comp eSum, Fintype.sum_sum_type]
    have h1 : (∑ i₁ : Fin s₁,
        (match eSum.symm (eSum (Sum.inl i₁)) with
          | Sum.inl k => runLinRep init₁ step₁ w k
          | Sum.inr k => runLinRep init₂ step₂ w k) * final (eSum (Sum.inl i₁))) =
        ∑ i₁ : Fin s₁, runLinRep init₁ step₁ w i₁ * final₁ i₁ := by
      apply Finset.sum_congr rfl; intro i₁ _; simp only [final, Equiv.symm_apply_apply]
    have h2 : (∑ i₂ : Fin s₂,
        (match eSum.symm (eSum (Sum.inr i₂)) with
          | Sum.inl k => runLinRep init₁ step₁ w k
          | Sum.inr k => runLinRep init₂ step₂ w k) * final (eSum (Sum.inr i₂))) =
        -(∑ i₂ : Fin s₂, runLinRep init₂ step₂ w i₂ * final₂ i₂) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro i₂ _; simp only [final, Equiv.symm_apply_apply, mul_neg]
    rw [h1, h2, sub_eq_add_neg]
  rcases hNe with ⟨w₀, hw₀⟩
  have hNe' : ∃ w : List Alph, evalLinRep init step final w ≠ 0 :=
    ⟨w₀, by rw [hEvalDiff w₀]; exact sub_ne_zero.mpr hw₀⟩
  rcases binaryFiberCount_rowSpanZero init step final hNe' with ⟨w, hwLen, hwNe⟩
  exact ⟨w, hwLen, sub_ne_zero.mp (hEvalDiff w ▸ hwNe)⟩

end SeparateHubShiftEngine


/-! ==========================================================================
## Part 5 — Target-Visible Ratio-Decoder Two-Mode Null Injection
========================================================================== -/

section VisibleRatioNullInjection

/-! ### 5a. Gauge Weights & Shift-Operator Polynomial Annihilator Lemma -/

/-- Integer factor weight vector `δ : E → ℤ` vanishing on every premise in `Prem` and on the
full factor set `Finset.univ`, while having nonzero total weight on the two-port scope `S`. -/
structure GaugeWeight {E L : Type} [Fintype E]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (S : Finset E) (δ : E → ℤ) : Prop where
  prem_zero : ∀ p ∈ Prem, (∑ e ∈ p.1, δ e) = 0
  full_zero : (∑ e : E, δ e) = 0
  port_ne : (∑ e ∈ S, δ e) ≠ 0

lemma GaugeWeight.exists_out {E L : Type} [Fintype E]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)} {S : Finset E} {δ : E → ℤ}
    (h : GaugeWeight inc Prem S δ) : ∃ eOut : E, eOut ∉ S := by
  by_contra hall
  push Not at hall
  have hU : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
  exact h.port_ne (hU ▸ h.full_zero)

/-- Shift-operator action `(p(σ) f)(n) = ∑ i, p_i * f(n + i)` of a polynomial `p : Polynomial K`
on a sequence `f : ℕ → K`. -/
noncomputable def shiftPolyApply {K : Type} [Field K]
    (p : Polynomial K) (f : ℕ → K) (n : ℕ) : K :=
  ∑ i ∈ p.support, p.coeff i * f (n + i)

/-- `p` annihilates the sequence `f` under the shift operator. -/
def PolyAnn {K : Type} [Field K] (p : Polynomial K) (f : ℕ → K) : Prop :=
  ∀ n : ℕ, shiftPolyApply p f n = 0

private lemma shiftPolyApply_eq_sum_range {K : Type} [Field K]
    (p : Polynomial K) (f : ℕ → K) (n N : ℕ) (hN : p.natDegree < N) :
    shiftPolyApply p f n = ∑ i ∈ Finset.range N, p.coeff i * f (n + i) := by
  unfold shiftPolyApply
  refine Finset.sum_subset ?_ ?_
  · intro i hi
    have hne : p.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
    exact Finset.mem_range.mpr (lt_of_le_of_lt (Polynomial.le_natDegree_of_ne_zero hne) hN)
  · intro i _ hi
    have h0 : p.coeff i = 0 := by
      by_contra hne
      exact hi (Polynomial.mem_support_iff.mpr hne)
    rw [h0, zero_mul]

private lemma shiftPolyApply_zero_poly {K : Type} [Field K] (f : ℕ → K) (n : ℕ) :
    shiftPolyApply (0 : Polynomial K) f n = 0 := by
  simp [shiftPolyApply]

private lemma shiftPolyApply_zero_seq {K : Type} [Field K] (p : Polynomial K) (n : ℕ) :
    shiftPolyApply p (fun _ => 0) n = 0 := by
  simp [shiftPolyApply]

private lemma shiftPolyApply_add_poly {K : Type} [Field K]
    (p q : Polynomial K) (f : ℕ → K) (n : ℕ) :
    shiftPolyApply (p + q) f n = shiftPolyApply p f n + shiftPolyApply q f n := by
  let N : ℕ := max p.natDegree q.natDegree + 1
  have hpN : p.natDegree < N := Nat.lt_succ_of_le (le_max_left _ _)
  have hqN : q.natDegree < N := Nat.lt_succ_of_le (le_max_right _ _)
  have hpqN : (p + q).natDegree < N := Nat.lt_succ_of_le (Polynomial.natDegree_add_le p q)
  rw [shiftPolyApply_eq_sum_range (p + q) f n N hpqN,
      shiftPolyApply_eq_sum_range p f n N hpN,
      shiftPolyApply_eq_sum_range q f n N hqN,
      ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [Polynomial.coeff_add, add_mul]

private lemma shiftPolyApply_finset_sum_poly {K ι : Type} [Field K]
    (s : Finset ι) (g : ι → Polynomial K) (f : ℕ → K) (n : ℕ) :
    shiftPolyApply (∑ i ∈ s, g i) f n = ∑ i ∈ s, shiftPolyApply (g i) f n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [shiftPolyApply_zero_poly]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, shiftPolyApply_add_poly, ih, Finset.sum_insert ha]

private lemma shiftPolyApply_add_seq {K : Type} [Field K]
    (p : Polynomial K) (f g : ℕ → K) (n : ℕ) :
    shiftPolyApply p (fun k => f k + g k) n = shiftPolyApply p f n + shiftPolyApply p g n := by
  unfold shiftPolyApply
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

private lemma shiftPolyApply_sub_seq {K : Type} [Field K]
    (p : Polynomial K) (f g : ℕ → K) (n : ℕ) :
    shiftPolyApply p (fun k => f k - g k) n = shiftPolyApply p f n - shiftPolyApply p g n := by
  unfold shiftPolyApply
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

private lemma shiftPolyApply_C_mul {K : Type} [Field K]
    (a : K) (p : Polynomial K) (f : ℕ → K) (n : ℕ) :
    shiftPolyApply (Polynomial.C a * p) f n = a * shiftPolyApply p f n := by
  let N : ℕ := max (Polynomial.C a * p).natDegree p.natDegree + 1
  rw [shiftPolyApply_eq_sum_range (Polynomial.C a * p) f n N (Nat.lt_succ_of_le (le_max_left _ _)),
      shiftPolyApply_eq_sum_range p f n N (Nat.lt_succ_of_le (le_max_right _ _)),
      Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Polynomial.coeff_C_mul, mul_assoc]

private lemma shiftPolyApply_X_mul {K : Type} [Field K]
    (p : Polynomial K) (f : ℕ → K) (n : ℕ) :
    shiftPolyApply (Polynomial.X * p) f n = shiftPolyApply p f (n + 1) := by
  let N : ℕ := max (Polynomial.X * p).natDegree (p.natDegree + 1) + 1
  have hXP : (Polynomial.X * p).natDegree < N + 1 := by omega
  have hP : p.natDegree < N := by omega
  rw [shiftPolyApply_eq_sum_range (Polynomial.X * p) f n (N + 1) hXP,
      Finset.sum_range_succ',
      Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul, zero_mul, add_zero,
      shiftPolyApply_eq_sum_range p f (n + 1) N hP]
  apply Finset.sum_congr rfl; intro i _
  rw [Polynomial.coeff_X_mul]
  congr 1
  rw [show n + (i + 1) = n + 1 + i by omega]

private lemma shiftPolyApply_C_mul_X_pow_mul {K : Type} [Field K]
    (a : K) (k : ℕ) (q : Polynomial K) (f : ℕ → K) (n : ℕ) :
    shiftPolyApply (Polynomial.C a * Polynomial.X ^ k * q) f n = a * shiftPolyApply q f (n + k) := by
  induction k generalizing n with
  | zero => simp [shiftPolyApply_C_mul]
  | succ k ih =>
    have hEq : Polynomial.C a * Polynomial.X ^ (k + 1) * q =
        Polynomial.X * (Polynomial.C a * Polynomial.X ^ k * q) := by ring
    rw [hEq, shiftPolyApply_X_mul, ih (n + 1)]
    congr 1; congr 1; omega

private lemma poly_eq_sum_C_mul_X_pow {K : Type} [Field K] (p : Polynomial K) :
    p = ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
  have hSumCoeff : ∀ (s : Finset ℕ) (g : ℕ → Polynomial K) (m : ℕ),
      (∑ i ∈ s, g i).coeff m = ∑ i ∈ s, (g i).coeff m := by
    intro s g m
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]
  ext m
  rw [hSumCoeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m < p.natDegree + 1
  · rw [Finset.sum_eq_single m]
    · simp
    · intro i _ hne; split_ifs with h
      · omega
      · rfl
    · intro h; exact absurd (Finset.mem_range.mpr hm) h
  · have h0 : p.coeff m = 0 := by
      by_contra hne
      have hle := Polynomial.le_natDegree_of_ne_zero hne
      omega
    rw [h0]
    symm
    apply Finset.sum_eq_zero; intro i hi
    have := Finset.mem_range.mp hi
    split_ifs with h
    · omega
    · rfl

lemma shiftPolyApply_mul {K : Type} [Field K]
    (p q : Polynomial K) (f : ℕ → K) (n : ℕ) :
    shiftPolyApply (p * q) f n = shiftPolyApply p (shiftPolyApply q f) n := by
  conv_lhs => rw [poly_eq_sum_C_mul_X_pow p]
  rw [Finset.sum_mul, shiftPolyApply_finset_sum_poly]
  rw [shiftPolyApply_eq_sum_range p (shiftPolyApply q f) n (p.natDegree + 1) (Nat.lt_succ_self _)]
  apply Finset.sum_congr rfl; intro i _
  exact shiftPolyApply_C_mul_X_pow_mul (p.coeff i) i q f n

lemma shiftPolyApply_zpow_sub_one {K : Type} [Field K]
    (p : Polynomial K) {z : K} (hz : z ≠ 0) (n : ℕ) :
    shiftPolyApply p (fun k => z ^ ((k : ℤ) - 1)) n =
      Polynomial.eval z p * z ^ ((n : ℤ) - 1) := by
  rw [shiftPolyApply_eq_sum_range p _ n (p.natDegree + 1) (Nat.lt_succ_self _)]
  have hEval : Polynomial.eval z p = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * z ^ i := by
    have hEvalSum : ∀ (s : Finset ℕ) (g : ℕ → Polynomial K),
        Polynomial.eval z (∑ i ∈ s, g i) = ∑ i ∈ s, Polynomial.eval z (g i) := by
      intro s g; classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]
    conv_lhs => rw [poly_eq_sum_C_mul_X_pow p]
    rw [hEvalSum]
    apply Finset.sum_congr rfl; intro i _
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [hEval, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  have hExp : (((n + i : ℕ) : ℤ) - 1) = (i : ℤ) + ((n : ℤ) - 1) := by push_cast; ring
  rw [hExp, zpow_add₀ hz, zpow_natCast]
  ring

/-- **HEADLINE LEMMA 5A (`annihilator_append_two_modes`):**
Over **ANY** field `K`, if polynomial `p` annihilates sequence `f`, `z ≠ b` are nonzero scalars
with `p(z) ≠ 0` and `p(b) ≠ 0`, and polynomial `q` annihilates `n ↦ f(n) + z^(n-1) - b^(n-1)`
(with integer exponent `n - 1` including `n = 0`), then `q(z) = 0 ∧ q(b) = 0`! -/
theorem annihilator_append_two_modes {K : Type} [Field K]
    {p q : Polynomial K} {f : ℕ → K} {z b : K}
    (hAnnP : PolyAnn p f) (hz : z ≠ 0) (hb : b ≠ 0) (hzb : z ≠ b)
    (hpz : Polynomial.eval z p ≠ 0) (hpb : Polynomial.eval b p ≠ 0)
    (hAnnQ : PolyAnn q (fun n => f n + z ^ ((n : ℤ) - 1) - b ^ ((n : ℤ) - 1))) :
    Polynomial.eval z q = 0 ∧ Polynomial.eval b q = 0 := by
  let g : ℕ → K := fun n => f n + z ^ ((n : ℤ) - 1) - b ^ ((n : ℤ) - 1)
  have hPQ_g : ∀ n : ℕ, shiftPolyApply (p * q) g n = 0 := fun n => by
    rw [shiftPolyApply_mul]
    have hq0 : shiftPolyApply q g = fun _ => 0 := funext hAnnQ
    rw [hq0, shiftPolyApply_zero_seq]
  have hPQ_f : ∀ n : ℕ, shiftPolyApply (p * q) f n = 0 := fun n => by
    rw [mul_comm, shiftPolyApply_mul]
    have hp0 : shiftPolyApply p f = fun _ => 0 := funext hAnnP
    rw [hp0, shiftPolyApply_zero_seq]
  have hComb : ∀ n : ℕ,
      Polynomial.eval z (p * q) * z ^ ((n : ℤ) - 1) -
        Polynomial.eval b (p * q) * b ^ ((n : ℤ) - 1) = 0 := fun n => by
    have h := hPQ_g n
    dsimp only [g] at h
    rw [shiftPolyApply_sub_seq, shiftPolyApply_add_seq, hPQ_f n, zero_add,
        shiftPolyApply_zpow_sub_one (p * q) hz n,
        shiftPolyApply_zpow_sub_one (p * q) hb n] at h
    exact h
  have h1 : Polynomial.eval z (p * q) - Polynomial.eval b (p * q) = 0 := by
    simpa using hComb 1
  have h2 : Polynomial.eval z (p * q) * z - Polynomial.eval b (p * q) * b = 0 := by
    have h := hComb 2
    rw [show ((2 : ℕ) : ℤ) - 1 = 1 by norm_num, zpow_one, zpow_one] at h
    exact h
  have hEqAB : Polynomial.eval z (p * q) = Polynomial.eval b (p * q) := sub_eq_zero.mp h1
  have hFact : Polynomial.eval z (p * q) * (z - b) = 0 := by
    rw [← hEqAB] at h2; linear_combination h2
  have hA0 : Polynomial.eval z (p * q) = 0 :=
    (mul_eq_zero.mp hFact).resolve_right (sub_ne_zero.mpr hzb)
  have hB0 : Polynomial.eval b (p * q) = 0 := hEqAB.symm.trans hA0
  rw [Polynomial.eval_mul] at hA0 hB0
  exact ⟨(mul_eq_zero.mp hA0).resolve_left hpz, (mul_eq_zero.mp hB0).resolve_left hpb⟩

/-! ### 5b. Singleton Gauge Twins, Two-Mode Null Block, & Projective-Torsion No-Go -/

private lemma finset_prod_zpow₀ {K E : Type} [Field K] {c : K} (hc : c ≠ 0)
    (A : Finset E) (δ : E → ℤ) :
    (∏ e ∈ A, c ^ (δ e)) = c ^ (∑ e ∈ A, δ e) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hc]

/-- Singleton-domain gauge tensor (model 1): assigns `(if e = eOut then sign else 1) * c^(δ e)`. -/
def gaugeTensor₁ {K E L : Type} [Field K] [DecidableEq E] {inc : E → Finset L}
    (δ : E → ℤ) (c sign : K) (eOut : E) :
    ∀ e : E, HNTensorK K (fun _ : L => PUnit) (inc e) :=
  fun e _ => (if e = eOut then sign else 1) * c ^ (δ e)

/-- Singleton-domain reference tensor (model 2): assigns `if e = eOut then sign else 1`. -/
def gaugeTensor₂ {K E L : Type} [Field K] [DecidableEq E] {inc : E → Finset L}
    (sign : K) (eOut : E) :
    ∀ e : E, HNTensorK K (fun _ : L => PUnit) (inc e) :=
  fun e _ => if e = eOut then sign else 1

private lemma evalSubTNK_gaugeTensor₁ {K E L : Type} [Field K] [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (δ : E → ℤ) {c : K} (hc : c ≠ 0) (sign : K) (eOut : E)
    (A : Finset E) (O : Finset L) (x : LegAssign (fun _ : L => PUnit) O) :
    evalSubTNK inc (gaugeTensor₁ δ c sign eOut) A O x =
      (if eOut ∈ A then sign else 1) * c ^ (∑ e ∈ A, δ e) := by
  rw [evalSubTNK_dim1]
  simp only [gaugeTensor₁]
  rw [Finset.prod_mul_distrib, finset_prod_zpow₀ hc A δ]
  congr 1
  by_cases hOut : eOut ∈ A
  · simp only [hOut, ↓reduceIte]
    rw [Finset.prod_eq_single eOut]
    · simp
    · intro e _ hne; simp [hne]
    · intro h; exact absurd hOut h
  · simp only [hOut, ↓reduceIte]
    apply Finset.prod_eq_one; intro e he
    have hne : e ≠ eOut := fun h => hOut (h ▸ he)
    simp [hne]

private lemma evalSubTNK_gaugeTensor₂ {K E L : Type} [Field K] [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (sign : K) (eOut : E)
    (A : Finset E) (O : Finset L) (x : LegAssign (fun _ : L => PUnit) O) :
    evalSubTNK inc (gaugeTensor₂ sign eOut) A O x = if eOut ∈ A then sign else 1 := by
  rw [evalSubTNK_dim1]
  simp only [gaugeTensor₂]
  by_cases hOut : eOut ∈ A
  · simp only [hOut, ↓reduceIte]
    rw [Finset.prod_eq_single eOut]
    · simp
    · intro e _ hne; simp [hne]
    · intro h; exact absurd hOut h
  · simp only [hOut, ↓reduceIte]
    apply Finset.prod_eq_one; intro e he
    have hne : e ≠ eOut := fun h => hOut (h ▸ he)
    simp [hne]

/-- Connected `twoPortMat` block-sum identity requiring ONLY `IsFactorConn inc S` (NOT
`SingleIncidenceTwoPort` — applies even when deleting `{u, v}` disconnects `S`!). -/
lemma twoPortMat_blockSum_of_conn {K E L : Type} [Field K] [DecidableEq L]
    {Dom₁ Dom₂ : L → Type} [∀ l, Fintype (Dom₁ l)] [∀ l, Fintype (Dom₂ l)]
    (inc : E → Finset L) (S : Finset E) {u v : L} (huv : u ≠ v)
    (hConn : IsFactorConn inc S) (hIncNE : ∀ e ∈ S, (inc e).Nonempty)
    (hUV : ({u, v} : Finset L) ⊆ S.biUnion inc)
    (T₁ : ∀ e : E, HNTensorK K Dom₁ (inc e))
    (T₂ : ∀ e : E, HNTensorK K Dom₂ (inc e)) :
    twoPortMat inc S u v huv (blockSum T₁ T₂) =
      Matrix.fromBlocks (twoPortMat inc S u v huv T₁) 0 0 (twoPortMat inc S u v huv T₂) := by
  have hBC := (connected_contract_blockSum inc T₁ T₂ S hConn hIncNE).2
    {u, v} (Finset.insert_nonempty u {v}) hUV
  ext i j
  simp only [twoPortMat, Matrix.of_apply]
  cases i with
  | inl i₁ =>
    cases j with
    | inl j₁ =>
      have hArg : twoPortAssign (Dom := DomSum Dom₁ Dom₂) huv (Sum.inl i₁) (Sum.inl j₁) =
          fun l => (Sum.inl (twoPortAssign (Dom := Dom₁) huv i₁ j₁ l) : DomSum Dom₁ Dom₂ l.val) := by
        funext ⟨lv, hlp⟩
        rcases Finset.mem_insert.mp hlp with hl | hl
        · subst hl; simp only [twoPortAssign_u]
        · have hlv : lv = v := Finset.mem_singleton.mp hl
          subst hlv; simp only [twoPortAssign_v]
      rw [hArg, hBC.1]; rfl
    | inr j₂ =>
      have hMix : ∃ l₁ l₂ : ({u, v} : Finset L),
          sumTag (twoPortAssign (Dom := DomSum Dom₁ Dom₂) huv (Sum.inl i₁) (Sum.inr j₂) l₁) ≠
          sumTag (twoPortAssign (Dom := DomSum Dom₁ Dom₂) huv (Sum.inl i₁) (Sum.inr j₂) l₂) := by
        refine ⟨⟨u, Finset.mem_insert_self u {v}⟩,
          ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩, ?_⟩
        rw [twoPortAssign_u, twoPortAssign_v]
        exact fun h => Bool.noConfusion h
      rw [hBC.2.2 _ hMix]; rfl
  | inr i₂ =>
    cases j with
    | inl j₁ =>
      have hMix : ∃ l₁ l₂ : ({u, v} : Finset L),
          sumTag (twoPortAssign (Dom := DomSum Dom₁ Dom₂) huv (Sum.inr i₂) (Sum.inl j₁) l₁) ≠
          sumTag (twoPortAssign (Dom := DomSum Dom₁ Dom₂) huv (Sum.inr i₂) (Sum.inl j₁) l₂) := by
        refine ⟨⟨u, Finset.mem_insert_self u {v}⟩,
          ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩, ?_⟩
        rw [twoPortAssign_u, twoPortAssign_v]
        exact fun h => Bool.noConfusion h
      rw [hBC.2.2 _ hMix]; rfl
    | inr j₂ =>
      have hArg : twoPortAssign (Dom := DomSum Dom₁ Dom₂) huv (Sum.inr i₂) (Sum.inr j₂) =
          fun l => (Sum.inr (twoPortAssign (Dom := Dom₂) huv i₂ j₂ l) : DomSum Dom₁ Dom₂ l.val) := by
        funext ⟨lv, hlp⟩
        rcases Finset.mem_insert.mp hlp with hl | hl
        · subst hl; simp only [twoPortAssign_u]
        · have hlv : lv = v := Finset.mem_singleton.mp hl
          subst hlv; simp only [twoPortAssign_v]
      rw [hArg, hBC.2.1]; rfl

/-- **HEADLINE THEOREM 5B (`singleton_gauge_twin`):**
Given `GaugeWeight inc Prem S δ`, an exterior site `eOut ∉ S`, and any `c ≠ 0`, `sign : K`,
the singleton-domain pair `(gaugeTensor₁ δ c sign eOut, gaugeTensor₂ sign eOut)` agrees on all
premises in `Prem`, has BOTH full targets equal to `sign`, has two-port matrices `((c^s) • 1, 1)`
across any `u ≠ v`, and has exterior contractions `(sign * (c^s)⁻¹, sign)` on `univ \ S`! -/
theorem singleton_gauge_twin {K E L : Type} [Field K]
    [Fintype E] [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)} {S : Finset E} {δ : E → ℤ}
    (hW : GaugeWeight inc Prem S δ) {eOut : E} (hOut : eOut ∉ S)
    {c : K} (hc : c ≠ 0) (sign : K) {u v : L} (huv : u ≠ v) :
    (∀ p ∈ Prem,
      evalSubTNK inc (gaugeTensor₁ δ c sign eOut) p.1 p.2 =
        evalSubTNK inc (gaugeTensor₂ sign eOut) p.1 p.2) ∧
    evalFullTNK inc (gaugeTensor₁ δ c sign eOut) ∅ emptyLegAssign = sign ∧
    evalFullTNK inc (gaugeTensor₂ sign eOut) ∅ emptyLegAssign = sign ∧
    twoPortMat inc S u v huv (gaugeTensor₁ δ c sign eOut) =
      (c ^ (∑ e ∈ S, δ e)) • (1 : Matrix PUnit PUnit K) ∧
    twoPortMat inc S u v huv (gaugeTensor₂ sign eOut) = (1 : Matrix PUnit PUnit K) ∧
    (∀ (O : Finset L) (x : LegAssign (fun _ : L => PUnit) O),
      evalSubTNK inc (gaugeTensor₁ δ c sign eOut) (Finset.univ \ S) O x =
        sign * (c ^ (∑ e ∈ S, δ e))⁻¹ ∧
      evalSubTNK inc (gaugeTensor₂ sign eOut) (Finset.univ \ S) O x = sign) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; funext x
    rw [evalSubTNK_gaugeTensor₁ inc δ hc sign eOut p.1 p.2 x,
        evalSubTNK_gaugeTensor₂ inc sign eOut p.1 p.2 x,
        hW.prem_zero p hp, zpow_zero, mul_one]
  · unfold evalFullTNK
    rw [evalSubTNK_gaugeTensor₁ inc δ hc sign eOut Finset.univ ∅ emptyLegAssign,
        hW.full_zero, zpow_zero, mul_one]
    simp
  · unfold evalFullTNK
    rw [evalSubTNK_gaugeTensor₂ inc sign eOut Finset.univ ∅ emptyLegAssign]
    simp
  · ext i j
    simp only [twoPortMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Subsingleton.elim i j, Matrix.one_apply_eq, mul_one]
    rw [evalSubTNK_gaugeTensor₁ inc δ hc sign eOut S {u, v}]
    simp only [hOut, ↓reduceIte, one_mul]
  · ext i j
    simp only [twoPortMat, Matrix.of_apply, Subsingleton.elim i j, Matrix.one_apply_eq]
    rw [evalSubTNK_gaugeTensor₂ inc sign eOut S {u, v}]
    simp only [hOut, ↓reduceIte]
  · intro O x
    have hOutIn : eOut ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ eOut, hOut⟩
    have hSumComp : (∑ e ∈ Finset.univ \ S, δ e) = -(∑ e ∈ S, δ e) := by
      have hDisj : Disjoint (Finset.univ \ S) S := Finset.sdiff_disjoint
      have hUnion : (Finset.univ \ S) ∪ S = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ S)
      have hAdd : (∑ e ∈ Finset.univ \ S, δ e) + (∑ e ∈ S, δ e) = 0 := by
        rw [← Finset.sum_union hDisj, hUnion]; exact hW.full_zero
      omega
    rw [evalSubTNK_gaugeTensor₁ inc δ hc sign eOut (Finset.univ \ S) O x,
        evalSubTNK_gaugeTensor₂ inc sign eOut (Finset.univ \ S) O x,
        hSumComp, zpow_neg]
    simp only [hOutIn, ↓reduceIte, and_self]

/-- Two-mode null-target block (model 1): `blockSum` of `(c, +1)` and `(b, -1)` gauge blocks. -/
noncomputable def twoModeTensor₁ {K E L : Type} [Field K] [DecidableEq E] {inc : E → Finset L}
    (δ : E → ℤ) (c b : K) (eOut : E) :
    ∀ e : E, HNTensorK K (DomSum (fun _ : L => PUnit) (fun _ : L => PUnit)) (inc e) :=
  blockSum (gaugeTensor₁ δ c 1 eOut) (gaugeTensor₁ δ b (-1) eOut)

/-- Two-mode null-target block (model 2): `blockSum` of `(1, +1)` and `(1, -1)` reference blocks. -/
noncomputable def twoModeTensor₂ {K E L : Type} [Field K] [DecidableEq E] {inc : E → Finset L}
    (eOut : E) :
    ∀ e : E, HNTensorK K (DomSum (fun _ : L => PUnit) (fun _ : L => PUnit)) (inc e) :=
  blockSum (gaugeTensor₂ (K := K) (inc := inc) (1 : K) eOut)
    (gaugeTensor₂ (K := K) (inc := inc) (-1 : K) eOut)

/-- **HEADLINE THEOREM 5C (`two_mode_full_target_zero`):**
The two-mode block `(twoModeTensor₁ δ c b eOut, twoModeTensor₂ eOut)` agrees on every connected
premise in `Prem`, has **BOTH full scalar targets equal to `0`**, and has block-diagonal two-port
matrices `diag(c^s, b^s)` vs `diag(1, 1)` on `S`! -/
theorem two_mode_full_target_zero {K E L : Type} [Field K]
    [Fintype E] [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)} {S : Finset E} {δ : E → ℤ}
    (hW : GaugeWeight inc Prem S δ) {eOut : E} (hOut : eOut ∉ S)
    (hAllConn : IsFactorConn inc Finset.univ)
    (hIncNE : ∀ e : E, (inc e).Nonempty)
    (hPremConn : ∀ p ∈ Prem, IsFactorConn inc p.1 ∧ p.2 ⊆ p.1.biUnion inc)
    (hSConn : IsFactorConn inc S)
    {u v : L} (huv : u ≠ v) (hUV : ({u, v} : Finset L) ⊆ S.biUnion inc)
    {c b : K} (hc : c ≠ 0) (hb : b ≠ 0) :
    (∀ p ∈ Prem,
      evalSubTNK inc (twoModeTensor₁ (inc := inc) δ c b eOut) p.1 p.2 =
        evalSubTNK inc (twoModeTensor₂ (K := K) (inc := inc) eOut) p.1 p.2) ∧
    evalFullTNK inc (twoModeTensor₁ (inc := inc) δ c b eOut) ∅ emptyLegAssign = (0 : K) ∧
    evalFullTNK inc (twoModeTensor₂ (K := K) (inc := inc) eOut) ∅ emptyLegAssign = (0 : K) ∧
    twoPortMat inc S u v huv (twoModeTensor₁ (inc := inc) δ c b eOut) =
      Matrix.fromBlocks ((c ^ (∑ e ∈ S, δ e)) • (1 : Matrix PUnit PUnit K)) 0 0
        ((b ^ (∑ e ∈ S, δ e)) • (1 : Matrix PUnit PUnit K)) ∧
    twoPortMat inc S u v huv (twoModeTensor₂ (K := K) (inc := inc) eOut) =
      Matrix.fromBlocks (1 : Matrix PUnit PUnit K) 0 0 (1 : Matrix PUnit PUnit K) := by
  have hC := singleton_gauge_twin hW hOut hc (1 : K) huv
  have hB := singleton_gauge_twin hW hOut hb (-1 : K) huv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact blockSum_preserves_prem inc _ _ _ _
      (hPremConn p hp).1 (fun e _ => hIncNE e) (hPremConn p hp).2
      (hC.1 p hp) (hB.1 p hp)
  · unfold evalFullTNK twoModeTensor₁
    rw [(connected_contract_blockSum inc _ _ Finset.univ hAllConn (fun e _ => hIncNE e)).1]
    change evalFullTNK inc (gaugeTensor₁ δ c 1 eOut) ∅ emptyLegAssign +
        evalFullTNK inc (gaugeTensor₁ δ b (-1) eOut) ∅ emptyLegAssign = 0
    rw [hC.2.1, hB.2.1, add_neg_cancel]
  · unfold evalFullTNK twoModeTensor₂
    rw [(connected_contract_blockSum inc _ _ Finset.univ hAllConn (fun e _ => hIncNE e)).1]
    change evalFullTNK inc (gaugeTensor₂ (K := K) (inc := inc) (1 : K) eOut) ∅ emptyLegAssign +
        evalFullTNK inc (gaugeTensor₂ (K := K) (inc := inc) (-1 : K) eOut) ∅ emptyLegAssign = 0
    rw [hC.2.2.1, hB.2.2.1, add_neg_cancel]
  · unfold twoModeTensor₁
    rw [twoPortMat_blockSum_of_conn inc S huv hSConn (fun e _ => hIncNE e) hUV,
        hC.2.2.2.1, hB.2.2.2.1]
  · unfold twoModeTensor₂
    rw [twoPortMat_blockSum_of_conn inc S huv hSConn (fun e _ => hIncNE e) hUV,
        hC.2.2.2.2.1, hB.2.2.2.2.1]

/-- Finite-dimensional matrix-realization annihilator soundness: if a matrix `A` realizes a
sequence `g n = dotProduct w₀ ((A ^ n) *ᵥ v₀)` and `∑ i ∈ q.support, q.coeff i • A ^ i = 0`,
then `PolyAnn q g`! In particular, projective torsion `A ^ k = lam • 1` implies
`PolyAnn (Polynomial.X ^ k - Polynomial.C lam) g`. -/
lemma polyAnn_of_matrix_annihilator {K : Type} [Field K] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) K) (v₀ w₀ : Fin d → K)
    (q : Polynomial K) (hAnn : (∑ i ∈ q.support, q.coeff i • A ^ i) = 0) :
    PolyAnn q (fun n => dotProduct w₀ ((A ^ n) *ᵥ v₀)) := by
  intro n
  unfold shiftPolyApply
  have hTerm : ∀ i ∈ q.support,
      q.coeff i * dotProduct w₀ ((A ^ (n + i)) *ᵥ v₀) =
        dotProduct w₀ ((A ^ n) *ᵥ ((q.coeff i • A ^ i) *ᵥ v₀)) := by
    intro i _
    rw [pow_add, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul,
      smul_eq_mul]
  rw [Finset.sum_congr rfl hTerm]
  have hSum : ∀ (s : Finset ℕ) (g : ℕ → Matrix (Fin d) (Fin d) K),
      (∑ i ∈ s, dotProduct w₀ ((A ^ n) *ᵥ (g i *ᵥ v₀))) =
        dotProduct w₀ ((A ^ n) *ᵥ ((∑ i ∈ s, g i) *ᵥ v₀)) := by
    intro s g; classical
    induction s using Finset.induction_on with
    | empty => simp [Matrix.zero_mulVec, Matrix.mulVec_zero, dotProduct_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih,
          Matrix.add_mulVec, Matrix.mulVec_add, dotProduct_add]
  rw [hSum, hAnn, Matrix.zero_mulVec, Matrix.mulVec_zero, dotProduct_zero]

lemma polyAnn_projectiveTorsion_of_matrix {K : Type} [Field K] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) K) (v₀ w₀ : Fin d → K)
    (k : ℕ) (lam : K)
    (hTors : A ^ k = lam • (1 : Matrix (Fin d) (Fin d) K)) :
    PolyAnn (Polynomial.X ^ k - Polynomial.C lam) (fun n => dotProduct w₀ ((A ^ n) *ᵥ v₀)) := by
  intro n
  have hX : shiftPolyApply (Polynomial.X ^ k) (fun m => dotProduct w₀ ((A ^ m) *ᵥ v₀)) n =
      dotProduct w₀ ((A ^ (n + k)) *ᵥ v₀) := by
    have h1 := shiftPolyApply_C_mul_X_pow_mul (1 : K) k (1 : Polynomial K)
      (fun m => dotProduct w₀ ((A ^ m) *ᵥ v₀)) n
    have h1' : shiftPolyApply (1 : Polynomial K) (fun m => dotProduct w₀ ((A ^ m) *ᵥ v₀)) (n + k) =
        dotProduct w₀ ((A ^ (n + k)) *ᵥ v₀) := by
      rw [shiftPolyApply_eq_sum_range 1 _ (n + k) 1 (by simp)]
      simp
    simpa [h1'] using h1
  have hC : shiftPolyApply (Polynomial.C (-lam)) (fun m => dotProduct w₀ ((A ^ m) *ᵥ v₀)) n =
      -lam * dotProduct w₀ ((A ^ n) *ᵥ v₀) := by
    have h1 := shiftPolyApply_C_mul (-lam) (1 : Polynomial K)
      (fun m => dotProduct w₀ ((A ^ m) *ᵥ v₀)) n
    have h1' : shiftPolyApply (1 : Polynomial K) (fun m => dotProduct w₀ ((A ^ m) *ᵥ v₀)) n =
        dotProduct w₀ ((A ^ n) *ᵥ v₀) := by
      rw [shiftPolyApply_eq_sum_range 1 _ n 1 (by simp)]
      simp
    simpa [h1'] using h1
  have hSub : Polynomial.X ^ k - Polynomial.C lam = Polynomial.X ^ k + Polynomial.C (-lam) := by
    rw [map_neg, sub_eq_add_neg]
  rw [hSub, shiftPolyApply_add_poly, hX, hC, pow_add, hTors, mul_smul_comm, Matrix.mul_one,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

/-- **HEADLINE THEOREM 5D (`visibleRatio_not_projectiveTorsion_of_weight`):**
Over **ANY** characteristic-zero field `K` (in particular `ℚ`, `ℝ`, and `ℂ`), given a
`GaugeWeight inc Prem S δ` on a connected hypergraph with connected premises and connected
two-port scope `S` (even when deleting `{u, v}` disconnects `S`!), ANY base premise-agreeing pair
`(Dom, T₁, T₂)`, and ANY old one-letter readout series `f : ℕ → K` annihilated by a nonzero
polynomial `p ≠ 0`:

Appending the two-mode null-target block with chosen positive integer bases `c, b` produces an
enlarged pair `(T₁', T₂')` such that:
1. All premises in `Prem` remain equal,
2. **BOTH** full scalar targets `evalFullTNK T₁' ∅` and `evalFullTNK T₂' ∅` remain **identically
   unchanged** (preserving any pre-existing target gap verbatim!),
3. `twoPortMat` on `S` appends the exact block-diagonal pair `(diag(z, w), diag(1, 1))` where
   `z = c^s`, `w = b^s` are distinct nonzero scalars,
4. Every polynomial `q` annihilating the enlarged series `g n := f n + z^(n-1) - w^(n-1)` vanishes
   at BOTH `z` and `w`, and
5. **No projective torsion polynomial `X^k - C lam` (`1 ≤ k`) can annihilate `g`** — ruling out
   every finite-order (even projective!) identity `A^k = lam • I` on the minimal
   reachable/observable quotient! -/
theorem visibleRatio_not_projectiveTorsion_of_weight {K E L : Type} [Field K] [CharZero K]
    [Fintype E] [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)} {S : Finset E} {δ : E → ℤ}
    (hW : GaugeWeight inc Prem S δ)
    (hAllConn : IsFactorConn inc Finset.univ)
    (hIncNE : ∀ e : E, (inc e).Nonempty)
    (hPremConn : ∀ p ∈ Prem, IsFactorConn inc p.1 ∧ p.2 ⊆ p.1.biUnion inc)
    (hSConn : IsFactorConn inc S)
    {u v : L} (huv : u ≠ v) (hUV : ({u, v} : Finset L) ⊆ S.biUnion inc)
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e))
    (hPremBase : ∀ p ∈ Prem, evalSubTNK inc T₁ p.1 p.2 = evalSubTNK inc T₂ p.1 p.2)
    (f : ℕ → K) (p : Polynomial K) (hpNe : p ≠ 0) (hAnnP : PolyAnn p f) :
    ∃ (c b : K) (eOut : E),
      c ≠ 0 ∧ b ≠ 0 ∧ eOut ∉ S ∧
      let s : ℤ := ∑ e ∈ S, δ e
      let z : K := c ^ s
      let w : K := b ^ s
      let T₁' := blockSum T₁ (twoModeTensor₁ (inc := inc) δ c b eOut)
      let T₂' := blockSum T₂ (twoModeTensor₂ (inc := inc) eOut)
      z ≠ 0 ∧ w ≠ 0 ∧ z ≠ w ∧
      (∀ p' ∈ Prem, evalSubTNK inc T₁' p'.1 p'.2 = evalSubTNK inc T₂' p'.1 p'.2) ∧
      evalFullTNK inc T₁' ∅ emptyLegAssign = evalFullTNK inc T₁ ∅ emptyLegAssign ∧
      evalFullTNK inc T₂' ∅ emptyLegAssign = evalFullTNK inc T₂ ∅ emptyLegAssign ∧
      twoPortMat inc S u v huv T₁' =
        Matrix.fromBlocks (twoPortMat inc S u v huv T₁) 0 0
          (Matrix.fromBlocks (z • (1 : Matrix PUnit PUnit K)) 0 0 (w • (1 : Matrix PUnit PUnit K))) ∧
      twoPortMat inc S u v huv T₂' =
        Matrix.fromBlocks (twoPortMat inc S u v huv T₂) 0 0
          (Matrix.fromBlocks (1 : Matrix PUnit PUnit K) 0 0 (1 : Matrix PUnit PUnit K)) ∧
      (∀ q : Polynomial K,
        PolyAnn q (fun n => f n + z ^ ((n : ℤ) - 1) - w ^ ((n : ℤ) - 1)) →
        Polynomial.eval z q = 0 ∧ Polynomial.eval w q = 0) ∧
      (∀ (k : ℕ) (lam : K), 1 ≤ k →
        ¬ PolyAnn (Polynomial.X ^ k - Polynomial.C lam)
            (fun n => f n + z ^ ((n : ℤ) - 1) - w ^ ((n : ℤ) - 1))) := by
  classical
  rcases hW.exists_out with ⟨eOut, hOut⟩
  set s : ℤ := ∑ e ∈ S, δ e
  have hsNe : s ≠ 0 := hW.port_ne
  have hsAbsPos : 0 < s.natAbs := Int.natAbs_pos.mpr hsNe
  -- Prove strict injectivity of `m ↦ (((m + 2 : ℕ) : K) ^ s) ^ k` for every `k ≥ 1`!
  have hZPowInj : ∀ (k : ℕ), 1 ≤ k → ∀ m₁ m₂ : ℕ,
      (((m₁ + 2 : ℕ) : K) ^ s) ^ k = (((m₂ + 2 : ℕ) : K) ^ s) ^ k → m₁ = m₂ := by
    intro k hk m₁ m₂ hEq
    have hExpNe : s.natAbs * k ≠ 0 := Nat.mul_ne_zero (Nat.ne_of_gt hsAbsPos) (by omega)
    have hNatPowEq : ((m₁ + 2 : ℕ) : K) ^ (s.natAbs * k) = ((m₂ + 2 : ℕ) : K) ^ (s.natAbs * k) := by
      rcases le_or_gt 0 s with hnn | hneg
      · have hsEq : (s.natAbs : ℤ) = s := by
          rw [Int.natCast_natAbs, abs_of_nonneg hnn]
        rw [← hsEq, zpow_natCast, zpow_natCast, ← pow_mul, ← pow_mul] at hEq
        exact hEq
      · have hsEq : -((s.natAbs : ℤ)) = s := by
          have : (s.natAbs : ℤ) = -s := by rw [Int.natCast_natAbs, abs_of_neg hneg]
          omega
        rw [← hsEq, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, inv_pow, inv_pow,
            ← pow_mul, ← pow_mul] at hEq
        have hInv := congrArg Inv.inv hEq
        simpa only [inv_inv] using hInv
    have hCastEq : (((m₁ + 2) ^ (s.natAbs * k) : ℕ) : K) = (((m₂ + 2) ^ (s.natAbs * k) : ℕ) : K) := by
      rw [Nat.cast_pow, Nat.cast_pow]; exact hNatPowEq
    have hNatEq : (m₁ + 2) ^ (s.natAbs * k) = (m₂ + 2) ^ (s.natAbs * k) := Nat.cast_injective hCastEq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.pow_lt_pow_left (show m₁ + 2 < m₂ + 2 by omega) hExpNe
      omega
    · have := Nat.pow_lt_pow_left (show m₂ + 2 < m₁ + 2 by omega) hExpNe
      omega
  -- Choose two distinct indices `m₁ ≠ m₂` whose values `((m + 2 : ℕ) : K) ^ s` avoid `p.roots`!
  let val (m : ℕ) : K := ((m + 2 : ℕ) : K) ^ s
  have hValInj : Function.Injective val := fun m₁ m₂ h =>
    hZPowInj 1 le_rfl m₁ m₂ (by simpa [val] using h)
  let R : Finset K := p.roots.toFinset
  let M : ℕ := R.card + 2
  have hCardGood : 2 ≤ ((Finset.range M).filter (fun m => val m ∉ R)).card := by
    have hBadLe : ((Finset.range M).filter (fun m => val m ∈ R)).card ≤ R.card := by
      have hImg : (((Finset.range M).filter (fun m => val m ∈ R)).image val) ⊆ R := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
        exact (Finset.mem_filter.mp hm).2
      calc ((Finset.range M).filter (fun m => val m ∈ R)).card
          = (((Finset.range M).filter (fun m => val m ∈ R)).image val).card :=
            (Finset.card_image_of_injective _ hValInj).symm
        _ ≤ R.card := Finset.card_le_card hImg
    have hSplit : ((Finset.range M).filter (fun m => val m ∈ R)).card +
        ((Finset.range M).filter (fun m => val m ∉ R)).card = M := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)),
          show (Finset.range M).filter (fun m => val m ∈ R) ∪
            (Finset.range M).filter (fun m => val m ∉ R) = Finset.range M by
              ext m; simp only [Finset.mem_union, Finset.mem_filter]; tauto,
          Finset.card_range]
    omega
  rcases Finset.one_lt_card.mp (show 1 < ((Finset.range M).filter (fun m => val m ∉ R)).card by omega) with
    ⟨m₁, hm₁, m₂, hm₂, hmNe⟩
  have hm₁NotR : val m₁ ∉ R := (Finset.mem_filter.mp hm₁).2
  have hm₂NotR : val m₂ ∉ R := (Finset.mem_filter.mp hm₂).2
  have hpz : Polynomial.eval (val m₁) p ≠ 0 := fun h0 =>
    hm₁NotR (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpNe).mpr h0))
  have hpw : Polynomial.eval (val m₂) p ≠ 0 := fun h0 =>
    hm₂NotR (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpNe).mpr h0))
  let c : K := ((m₁ + 2 : ℕ) : K)
  let b : K := ((m₂ + 2 : ℕ) : K)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb : b ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz : c ^ s ≠ 0 := zpow_ne_zero s hc
  have hw : b ^ s ≠ 0 := zpow_ne_zero s hb
  have hzw : c ^ s ≠ b ^ s := fun h => hmNe (hValInj h)
  have hTwo := two_mode_full_target_zero hW hOut hAllConn hIncNE hPremConn hSConn huv hUV hc hb
  refine ⟨c, b, eOut, hc, hb, hOut, hz, hw, hzw, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p' hp'
    exact blockSum_preserves_prem inc _ _ _ _
      (hPremConn p' hp').1 (fun e _ => hIncNE e) (hPremConn p' hp').2
      (hPremBase p' hp') (hTwo.1 p' hp')
  · unfold evalFullTNK
    rw [(connected_contract_blockSum inc _ _ Finset.univ hAllConn (fun e _ => hIncNE e)).1]
    change evalFullTNK inc T₁ ∅ emptyLegAssign +
        evalFullTNK inc (twoModeTensor₁ (inc := inc) δ c b eOut) ∅ emptyLegAssign =
      evalFullTNK inc T₁ ∅ emptyLegAssign
    rw [hTwo.2.1, add_zero]
  · unfold evalFullTNK
    rw [(connected_contract_blockSum inc _ _ Finset.univ hAllConn (fun e _ => hIncNE e)).1]
    change evalFullTNK inc T₂ ∅ emptyLegAssign +
        evalFullTNK inc (twoModeTensor₂ (K := K) (inc := inc) eOut) ∅ emptyLegAssign =
      evalFullTNK inc T₂ ∅ emptyLegAssign
    rw [hTwo.2.2.1, add_zero]
  · rw [twoPortMat_blockSum_of_conn inc S huv hSConn (fun e _ => hIncNE e) hUV, hTwo.2.2.2.1]
  · rw [twoPortMat_blockSum_of_conn inc S huv hSConn (fun e _ => hIncNE e) hUV, hTwo.2.2.2.2]
  · intro q hAnnQ
    exact annihilator_append_two_modes hAnnP hz hw hzw hpz hpw hAnnQ
  · intro k lam hk hAnnTors
    have hRoots := annihilator_append_two_modes hAnnP hz hw hzw hpz hpw hAnnTors
    have hzK : (c ^ s) ^ k = lam := by
      have h := hRoots.1
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h
      exact sub_eq_zero.mp h
    have hwK : (b ^ s) ^ k = lam := by
      have h := hRoots.2
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h
      exact sub_eq_zero.mp h
    exact hmNe (hZPowInj k hk m₁ m₂ (hzK.trans hwK.symm))

/-! ### 5c. Concrete 4-Factor Port-Disconnecting Gadget (`f, g, z, o`, `S = {f, g}`, `c = 2, b = 3`) -/

/-- The 4-factor port-disconnecting hypergraph (`0 = f, 1 = g, 2 = z, 3 = o`; ports `0 = u, 1 = v`):
every factor is incident to `{0, 1}`! -/
def portDisconnInc : Fin 4 → Finset (Fin 2) := fun _ => {0, 1}

/-- The two premises `{f, z}` and `{g, o}` with boundary `{u, v}`. -/
def portDisconnPrem : Finset (Finset (Fin 4) × Finset (Fin 2)) :=
  {({0, 2}, {0, 1}), ({1, 3}, {0, 1})}

/-- Gauge weight `δ_f = 1, δ_g = 0, δ_z = -1, δ_o = 0` on `portDisconnInc`. -/
def portDisconnWeight : Fin 4 → ℤ
  | 0 => 1
  | 1 => 0
  | 2 => -1
  | 3 => 0

/-- Verification of `GaugeWeight`, connectedness, exact boundaries, and port disconnection on
`portDisconnInc`! -/
theorem portDisconn_gaugeWeight_and_disconnects :
    GaugeWeight portDisconnInc portDisconnPrem {0, 1} portDisconnWeight ∧
    IsFactorConn portDisconnInc Finset.univ ∧
    IsFactorConn portDisconnInc {0, 1} ∧
    (∀ e : Fin 4, (portDisconnInc e).Nonempty) ∧
    (∀ p ∈ portDisconnPrem, IsFactorConn portDisconnInc p.1 ∧ p.2 = boundaryLegs portDisconnInc p.1 ∧
      p.2 ⊆ p.1.biUnion portDisconnInc) ∧
    (({0, 1} : Finset (Fin 4)).biUnion portDisconnInc) \ {0, 1} = ∅ := by
  have hAdj : ∀ a b : Fin 4, FactorAdj portDisconnInc a b :=
    fun a b => ⟨0, by simp [portDisconnInc]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro p hp
      simp only [portDisconnPrem, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> decide
    · decide
    · decide
  · exact ⟨⟨0, Finset.mem_univ 0⟩, fun u hu v hv => Relation.ReflTransGen.single ⟨hu, hv, hAdj u v⟩⟩
  · exact ⟨⟨0, by decide⟩, fun u hu v hv => Relation.ReflTransGen.single ⟨hu, hv, hAdj u v⟩⟩
  · intro e; exact ⟨0, by simp [portDisconnInc]⟩
  · intro p hp
    simp only [portDisconnPrem, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · refine ⟨⟨⟨0, by decide⟩, fun u hu v hv => Relation.ReflTransGen.single ⟨hu, hv, hAdj u v⟩⟩,
        by decide, by decide⟩
    · refine ⟨⟨⟨1, by decide⟩, fun u hu v hv => Relation.ReflTransGen.single ⟨hu, hv, hAdj u v⟩⟩,
        by decide, by decide⟩
  · decide

/-- Exact Hankel determinant verification for the two-mode readout `2^(n-1) - 3^(n-1)` (`-1/6 ≠ 0`)
and the three-mode readout `1 + 2^(n-1) - 3^(n-1)` (`-2/3 ≠ 0`) over `ℚ`! -/
theorem portDisconn_hankel_dets :
    let seq : ℕ → ℚ := fun n => (2 : ℚ) ^ ((n : ℤ) - 1) - (3 : ℚ) ^ ((n : ℤ) - 1)
    let v : ℕ → ℚ := fun n => 1 + seq n
    let H₂ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j => seq (i.val + j.val)
    let H₃ : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun i j => v (i.val + j.val)
    seq 1 = 0 ∧ seq 2 = -1 ∧ H₂.det = -(1 : ℚ) / 6 ∧ H₂.det ≠ 0 ∧
    H₃.det = -(2 : ℚ) / 3 ∧ H₃.det ≠ 0 := by
  intro seq v H₂ H₃
  have hs0 : seq 0 = (1 : ℚ) / 6 := by dsimp only [seq]; norm_num
  have hs1 : seq 1 = 0 := by dsimp only [seq]; norm_num
  have hs2 : seq 2 = -1 := by dsimp only [seq]; norm_num
  have hs3 : seq 3 = -5 := by dsimp only [seq]; norm_num
  have hs4 : seq 4 = -19 := by dsimp only [seq]; norm_num
  have hDet2 : H₂.det = -(1 : ℚ) / 6 := by
    rw [Matrix.det_fin_two]
    change seq 0 * seq 2 - seq 1 * seq 1 = -(1 : ℚ) / 6
    rw [hs0, hs1, hs2]
    norm_num
  have hDet3 : H₃.det = -(2 : ℚ) / 3 := by
    have h00 : H₃ 0 0 = 7 / 6 := by change 1 + seq 0 = 7 / 6; rw [hs0]; norm_num
    have h01 : H₃ 0 1 = 1 := by change 1 + seq 1 = 1; rw [hs1]; norm_num
    have h02 : H₃ 0 2 = 0 := by change 1 + seq 2 = 0; rw [hs2]; norm_num
    have h10 : H₃ 1 0 = 1 := by change 1 + seq 1 = 1; rw [hs1]; norm_num
    have h11 : H₃ 1 1 = 0 := by change 1 + seq 2 = 0; rw [hs2]; norm_num
    have h12 : H₃ 1 2 = -4 := by change 1 + seq 3 = -4; rw [hs3]; norm_num
    have h20 : H₃ 2 0 = 0 := by change 1 + seq 2 = 0; rw [hs2]; norm_num
    have h21 : H₃ 2 1 = -4 := by change 1 + seq 3 = -4; rw [hs3]; norm_num
    have h22 : H₃ 2 2 = -18 := by change 1 + seq 4 = -18; rw [hs4]; norm_num
    rw [Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21, h22]
    norm_num
  exact ⟨hs1, hs2, hDet2, by rw [hDet2]; norm_num, hDet3, by rw [hDet3]; norm_num⟩

end VisibleRatioNullInjection

end Causality.TCTheta222AndFigure8ClosedLobes
