import Causality.R17.CharTransferAndRP2
import Causality.TCOneLongArmCutoffAndPrefixBarriers
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.GroupTheory.PGroup

/-!
# Round 18a (Subfile 3, Module `#148`): Multi-Summand Char-`p` → Char-`0` Lifting, Fixed-Shape Exceptional Primes, and Hyperwire Trace-Dual Descent
(`Causality.R18.CharMultisumAndHyperwireDescent`)

Formalizes the two Round 18a pillars (`18a-char-multisum.md` and `18a-hyperwire-descent.md`)
with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms, and ZERO
`Mathlib.Analysis.*` imports:

1. **Part 1 — One-Long-Arm Modular-to-Integer-Imbalance Lift:**
   `oneLong_charP_forces_intImbalance`, `oneLong_charP_lifts_to_rat`,
   `oneLong_charP_lifts_to_charZero`, `oneLong_charP_lifts_to_complex`,
   `oneLong_charZero_entails_implies_allChar_multisum`.
2. **Part 2 — Independent Linear Pivot Sites with Rank-Preserving Lifts:**
   `exists_fullRank_submatrix`, `lift_pivot_kernel`, `pivotSystemMatrix`,
   `linearPivot_charP_lift_sameWidth`, `linearPivot_primeField_lift_rat_sameWidth`.
3. **Part 3 — Prime-Root Phase Lifts & Constant-Weight Finite `p`-Group Cosets:**
   `geomSum_prime_irreducible_rat`, `primeRoot_intSum_eq_zero_iff`, `ClasswisePhaseBalanced`,
   `primeRootPhase_charP_lift`, `primeRootPhase_binary_iff`, `IsLeftCosetOrEmpty`,
   `ConstWeightCosetTensor`, `premise_nonzero_of_full_ne_zero`, `cosetFiber_card_eq_subgroup`,
   `constWeightPGroupCoset_unambiguous`, `constWeightPGroupCoset_charP_lifts_to_charZero`,
   `constWeightPGroupCoset_charP_lifts_to_complex`.
4. **Part 4 — Fixed-Shape Exceptional Primes Quotient Characteristic Test:**
   `FixedShapeTwin`, `TwinVar`, `shapeIdeal`, `ShapeRing`, `shapeRing_hom_iff_fixedShapeTwin`,
   `no_fixedShapeTwin_charZero_iff_ringChar_pos`, `no_badPrimes_of_unit_in_quotient`,
   `no_fixedShapeTwin_of_not_dvd_annihilator`, `exceptionalPrimes_iff_dvd_char`,
   `exceptionalPrimes_finiteField_iff_dvd_char`, `finite_exceptionalPrimes_under_widthCap`.
5. **Part 5 — Hyperwire Trace-Dual Descent to Prime Fields `𝔽_p`:**
   `hyperwire_traceDual_descent_finExt`, `hyperwire_traceDual_descent_primeField`,
   `hyperwire_traceDual_unitGap_of_connected`, `hyperwire_traceDual_descent_primeField_of_charP`,
   `hyperwire_allCharP_entails_iff_primeField`.
-/

set_option autoImplicit false

namespace Causality.R18.CharMultisumAndHyperwireDescent

open scoped BigOperators Matrix
open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCRealificationAndAffRel
open Causality.TCRationalTransportAndFieldAffRelNoGo
open Causality.TCTheta222AndFigure8ClosedLobes
open Causality.TCFieldEquivPointJoinAndSaturatedNoGo
open Causality.TCOneLongArmCutoffAndPrefixBarriers
open Causality.R17.CharTransferAndRP2

/-! ==========================================================================
## Shared Contraction Helpers
========================================================================== -/

private lemma evalFullTNK_ne_iff_empty' {K : Type} [Field K] {E L : Type}
    [Fintype E] [DecidableEq L] {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e)) :
    evalFullTNK inc T₁ ∅ ≠ evalFullTNK inc T₂ ∅ ↔
      evalFullTNK inc T₁ ∅ emptyLegAssign ≠ evalFullTNK inc T₂ ∅ emptyLegAssign := by
  refine ⟨fun hNe hEq => hNe (funext fun x => ?_), fun hNe hEq => hNe (congrFun hEq emptyLegAssign)⟩
  have hx : x = emptyLegAssign := funext fun l => (Finset.notMem_empty l.val l.2).elim
  rw [hx]; exact hEq

private lemma map_evalSubTNR_ring {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    {E L : Type} [DecidableEq L] {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, LegAssign Dom (inc e) → R)
    (A : Finset E) (O : Finset L) (x : LegAssign Dom O) :
    φ (evalSubTNR inc T A O x) = evalSubTNR inc (fun e y => φ (T e y)) A O x := by
  unfold evalSubTNR; rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_prod ..

/-! ==========================================================================
## Part 1 — One-Long-Arm Modular-to-Integer-Imbalance Lift
========================================================================== -/

section Part1OneLongLift

/-- **Integer Class-Imbalance Extraction (`oneLong_charP_forces_intImbalance`):**
On any separate-hub theta `oneLongThetaInc m r`, any separating `OneLongRealization F P S` over a
char-`p` field `F` forces a live target word state with nonzero integer signed count. -/
theorem oneLong_charP_forces_intImbalance
    {F : Type} [Field F] {p : ℕ} [CharP F p] {m r : ℕ}
    (P : OneLongSeparateTheta m r) (S : ShortPencilShape r)
    (R : OneLongRealization F P S) (hSep : R.fullSum false ≠ R.fullSum true) :
    ∃ (b : Bool) (p₀ : ShortSrcIdx S) (q₀ : ShortSnkIdx S),
      IsLiveWordTerm P S b p₀ q₀ ∧
      wordSignedCount P S (wordTargetState m S b p₀ q₀) ≠ 0 := by
  have _ : (p : F) = 0 := CharP.cast_eq_zero F p
  by_contra hZero; push Not at hZero
  exact hSep (oneLong_fullSum_eq_of_zeroSignedCount hZero R)

/-- **One-Long-Arm Char-`p` → `ℚ` `{0, 1}` Lift (`oneLong_charP_lifts_to_rat`):**
Any separating char-`p` `OneLongRealization F P S` yields an explicit `{0, 1}`-valued rational
`HyperTNTwinK ℚ` on `oneLongThetaInc m r` with explicit wire-dimension bound. -/
theorem oneLong_charP_lifts_to_rat
    {F : Type} [Field F] {p : ℕ} [CharP F p] {m r : ℕ}
    (P : OneLongSeparateTheta m r) (S : ShortPencilShape r)
    (hFixedShort : ∀ a : Fin r, P.fixedShort a = true → S.isFixed a = true)
    (R : OneLongRealization F P S) (hSep : R.fullSum false ≠ R.fullSum true) :
    ∃ (N : ℕ) (_ : NeZero N)
      (tw : HyperTNTwinK ℚ (oneLongThetaInc m r) (exactPremSet (oneLongThetaInc m r) P.toPremSet)),
      (∀ l, Fintype.card (tw.Dom l) ≤ longPrefixDimBound m S N) ∧
      (∀ e x, tw.T₁ e x = 0 ∨ tw.T₁ e x = 1) ∧
      (∀ e x, tw.T₂ e x = 0 ∨ tw.T₂ e x = 1) := by
  rcases oneLong_charP_forces_intImbalance P S R hSep with ⟨b, p₀, q₀, hLive, hCount⟩
  rcases longPrefix_construct_ratTwin P S hFixedShort b p₀ q₀ hLive hCount with
    ⟨N, hNZ, Dom, hFin, hDec, T₀, T₁, hDim, hB0, hB1, hPrem, hFull⟩
  refine ⟨N, hNZ, {
    Dom := Dom, fin := hFin, dec := hDec, T₁ := T₀, T₂ := T₁,
    premEq := fun q hq => by
      rcases Finset.mem_image.mp hq with ⟨A, hA, rfl⟩; exact hPrem A hA,
    fullNeq := hFull }, hDim, hB0, hB1⟩

/-- **One-Long-Arm Char-`p` → Any Char-0 Field Lift (`oneLong_charP_lifts_to_charZero`):** -/
theorem oneLong_charP_lifts_to_charZero
    {F K : Type} [Field F] {p : ℕ} [CharP F p] [Field K] [CharZero K] {m r : ℕ}
    (P : OneLongSeparateTheta m r) (S : ShortPencilShape r)
    (hFixedShort : ∀ a : Fin r, P.fixedShort a = true → S.isFixed a = true)
    (R : OneLongRealization F P S) (hSep : R.fullSum false ≠ R.fullSum true) :
    ∃ (N : ℕ) (_ : NeZero N)
      (tw : HyperTNTwinK K (oneLongThetaInc m r) (exactPremSet (oneLongThetaInc m r) P.toPremSet)),
      (∀ l, Fintype.card (tw.Dom l) ≤ longPrefixDimBound m S N) ∧
      (∀ e x, tw.T₁ e x = 0 ∨ tw.T₁ e x = 1) ∧
      (∀ e x, tw.T₂ e x = 0 ∨ tw.T₂ e x = 1) := by
  rcases oneLong_charP_lifts_to_rat P S hFixedShort R hSep with ⟨N, hNZ, twQ, hDim, hB1, hB2⟩
  let φ : ℚ →+* K := Rat.castHom K
  refine ⟨N, hNZ, {
    Dom := twQ.Dom, fin := twQ.fin, dec := twQ.dec,
    T₁ := fun e y => φ (twQ.T₁ e y), T₂ := fun e y => φ (twQ.T₂ e y),
    premEq := fun q hq => funext fun x => by
      rw [← map_evalSubTNK φ, ← map_evalSubTNK φ, twQ.premEq q hq],
    fullNeq := (evalFullTNK_ne_iff_empty' _ _ _).mpr fun hEq =>
      (evalFullTNK_ne_iff_empty' _ _ _).mp twQ.fullNeq (Rat.cast_injective (α := K) (by
        unfold evalFullTNK at hEq ⊢
        simpa only [φ, Rat.coe_castHom] using
          (map_evalSubTNK φ _ _ _ _ _).trans (hEq.trans (map_evalSubTNK φ _ _ _ _ _).symm))) }, hDim,
    fun e y => (hB1 e y).imp (fun h => by change φ (twQ.T₁ e y) = 0; rw [h, map_zero])
      (fun h => by change φ (twQ.T₁ e y) = 1; rw [h, map_one]),
    fun e y => (hB2 e y).imp (fun h => by change φ (twQ.T₂ e y) = 0; rw [h, map_zero])
      (fun h => by change φ (twQ.T₂ e y) = 1; rw [h, map_one])⟩

/-- **HEADLINE THEOREM 1A (`oneLong_charP_lifts_to_complex`):**
On separate-hub thetas `oneLongThetaInc m r`, any char-`p` separating realization forces a nonzero
integer class imbalance and lifts to a `{0, 1}`-valued complex separating twin `HyperTNTwinK ℂ`. -/
theorem oneLong_charP_lifts_to_complex
    {F : Type} [Field F] {p : ℕ} [CharP F p] {m r : ℕ}
    (P : OneLongSeparateTheta m r) (S : ShortPencilShape r)
    (hFixedShort : ∀ a : Fin r, P.fixedShort a = true → S.isFixed a = true)
    (R : OneLongRealization F P S) (hSep : R.fullSum false ≠ R.fullSum true) :
    ∃ (N : ℕ) (_ : NeZero N)
      (tw : HyperTNTwinK ℂ (oneLongThetaInc m r) (exactPremSet (oneLongThetaInc m r) P.toPremSet)),
      (∀ l, Fintype.card (tw.Dom l) ≤ longPrefixDimBound m S N) ∧
      (∀ e x, tw.T₁ e x = 0 ∨ tw.T₁ e x = 1) ∧
      (∀ e x, tw.T₂ e x = 0 ∨ tw.T₂ e x = 1) :=
  oneLong_charP_lifts_to_charZero P S hFixedShort R hSep

/-- **HEADLINE THEOREM 1B (`oneLong_charZero_entails_implies_allChar_multisum`):**
Characteristic-0 entailment on `oneLongThetaInc m r` implies target equality for every
multi-summand char-`p` realization `OneLongRealization F P S` over every prime-characteristic `F`. -/
theorem oneLong_charZero_entails_implies_allChar_multisum
    {K₀ F : Type} [Field K₀] [CharZero K₀] [Field F] {p : ℕ} [CharP F p] {m r : ℕ}
    (P : OneLongSeparateTheta m r) (S : ShortPencilShape r)
    (hFixedShort : ∀ a : Fin r, P.fixedShort a = true → S.isFixed a = true)
    (hEnt : HyperTNEntailsK K₀ (oneLongThetaInc m r)
      (exactPremSet (oneLongThetaInc m r) P.toPremSet))
    (R : OneLongRealization F P S) :
    R.fullSum false = R.fullSum true := by
  by_contra hSep
  rcases oneLong_charP_lifts_to_charZero (K := K₀) P S hFixedShort R hSep with ⟨_, _, tw, _, _, _⟩
  exact tw.not_hyperTNEntailsK hEnt

end Part1OneLongLift

/-! ==========================================================================
## Part 2 — Independent Linear Pivot Sites with Rank-Preserving Lifts
========================================================================== -/

section Part2LinearPivotLift

/-- Extract an `r × r` nonsingular minor from a matrix `A` of rank `r` over a field `F`. -/
theorem exists_fullRank_submatrix {F Row Col : Type*} [Field F]
    [Fintype Row] [DecidableEq Row] [Fintype Col] [DecidableEq Col]
    (A : Matrix Row Col F) :
    ∃ (rowIdx : Fin A.rank ↪ Row) (colIdx : Fin A.rank ↪ Col),
      (A.submatrix rowIdx colIdx).det ≠ 0 := by
  classical
  set r := A.rank
  obtain ⟨κ₁, f₁, hf₁Inj, hSpan₁, hLI₁⟩ := exists_linearIndependent' F A.row
  have : Finite κ₁ := Finite.of_injective f₁ hf₁Inj
  let : Fintype κ₁ := Fintype.ofFinite κ₁
  have hCard₁ : Fintype.card κ₁ = r := by
    have h1 := finrank_span_eq_card hLI₁; rw [hSpan₁, ← A.rank_eq_finrank_span_row] at h1; exact h1.symm
  let e₁ : Fin r ≃ κ₁ := (Fintype.equivFinOfCardEq hCard₁).symm
  let rowIdx : Fin r ↪ Row := ⟨f₁ ∘ e₁, hf₁Inj.comp e₁.injective⟩
  let B : Matrix (Fin r) Col F := A.submatrix rowIdx id
  have hLIRow : LinearIndependent F B.row := by
    change LinearIndependent F ((A.row ∘ f₁) ∘ e₁); exact hLI₁.comp e₁ e₁.injective
  have hRankBT : Bᵀ.rank = r := by rw [Matrix.rank_transpose]; simpa [B] using hLIRow.rank_matrix
  obtain ⟨κ₂, f₂, hf₂Inj, hSpan₂, hLI₂⟩ := exists_linearIndependent' F Bᵀ.row
  have : Finite κ₂ := Finite.of_injective f₂ hf₂Inj
  let : Fintype κ₂ := Fintype.ofFinite κ₂
  have hCard₂ : Fintype.card κ₂ = r := by
    have h2 := finrank_span_eq_card hLI₂
    rw [hSpan₂, ← Bᵀ.rank_eq_finrank_span_row, hRankBT] at h2; exact h2.symm
  let e₂ : Fin r ≃ κ₂ := (Fintype.equivFinOfCardEq hCard₂).symm
  let colIdx : Fin r ↪ Col := ⟨f₂ ∘ e₂, hf₂Inj.comp e₂.injective⟩
  refine ⟨rowIdx, colIdx, ?_⟩
  have hLICol : LinearIndependent F (A.submatrix rowIdx colIdx).col := by
    change LinearIndependent F ((Bᵀ.row ∘ f₂) ∘ e₂); exact hLI₂.comp e₂ e₂.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_col_iff_isUnit.mp hLICol)).ne_zero

private lemma row_mem_span_of_rank_le {R F K Row Col : Type*}
    [CommRing R] [IsDomain R] [Field F] [Field K]
    [Fintype Row] [DecidableEq Row] [Fintype Col] [DecidableEq Col]
    (ρ : R →+* F) (ι : R →+* K) (hι : Function.Injective ι)
    (M : Matrix Row Col R) {r : ℕ} (rowIdx : Fin r ↪ Row) (colIdx : Fin r ↪ Col)
    (hDetF : ρ (M.submatrix rowIdx colIdx).det ≠ 0)
    (hRankLe : (M.map ι).rank ≤ r) (i : Row) :
    (M.map ι).row i ∈ Submodule.span K (Set.range (fun k : Fin r => (M.map ι).row (rowIdx k))) := by
  let A_K : Matrix (Fin r) (Fin r) K := (M.map ι).submatrix rowIdx colIdx
  have hDetKNe : A_K.det ≠ 0 := by
    rw [show A_K.det = ι (M.submatrix rowIdx colIdx).det from (ι.map_det_submatrix M rowIdx colIdx).symm]
    exact fun h0 => hDetF (by rw [hι (h0.trans (map_zero ι).symm), map_zero])
  have hLI_A : LinearIndependent K A_K.row :=
    Matrix.linearIndependent_row_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A_K).mpr (isUnit_iff_ne_zero.mpr hDetKNe))
  let proj : (Col → K) →ₗ[K] (Fin r → K) :=
    { toFun := fun v k => v (colIdx k), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hLI_rows : LinearIndependent K (fun k : Fin r => (M.map ι).row (rowIdx k)) :=
    LinearIndependent.of_comp proj hLI_A
  let S₁ := Submodule.span K (Set.range (fun k : Fin r => (M.map ι).row (rowIdx k)))
  let S₂ := Submodule.span K (Set.range (M.map ι).row)
  have hLe : S₁ ≤ S₂ := Submodule.span_mono fun _ ⟨k, hk⟩ => ⟨rowIdx k, hk⟩
  have hFin₁ : Module.finrank K S₁ = r := by simpa [S₁] using finrank_span_eq_card hLI_rows
  have hFin₂ : Module.finrank K S₂ = (M.map ι).rank := (M.map ι).rank_eq_finrank_span_row.symm
  change (M.map ι).row i ∈ S₁
  rw [Submodule.eq_of_le_of_finrank_eq hLe (le_antisymm (Submodule.finrank_mono hLe) (by omega))]
  exact Submodule.subset_span ⟨i, rfl⟩

private lemma sum_split_emb {Col S : Type*} [Fintype Col] [DecidableEq Col] [AddCommMonoid S]
    {r : ℕ} (colIdx : Fin r ↪ Col) (f : Col → S) :
    (∑ j : Col, f j) =
      (∑ k : Fin r, f (colIdx k)) + ∑ j ∈ Finset.univ \ Finset.univ.image colIdx, f j := by
  conv_lhs => rw [← Finset.union_sdiff_of_subset (Finset.subset_univ (Finset.univ.image colIdx))]
  rw [Finset.sum_union disjoint_sdiff_self_right,
    Finset.sum_image (fun _ _ _ _ hab => colIdx.injective hab)]

/-- **Linear Pivot Kernel Lift (`lift_pivot_kernel`):**
Under rank preservation `(M.map ι).rank = (M.map ρ).rank`, lifts any modular kernel vector `vF`
to a denominator `d : R` (`ρ d ≠ 0`) and numerator `vNum : Col → R` with `ρ (vNum j) = ρ d * vF j`
and `(M.map ι).mulVec (fun j => (ι d)⁻¹ * ι (vNum j)) = 0`. -/
theorem lift_pivot_kernel {R F K Row Col : Type*}
    [CommRing R] [IsDomain R] [Field F] [Field K]
    [Fintype Row] [Fintype Col]
    (ρ : R →+* F) (ι : R →+* K) (hι : Function.Injective ι)
    (M : Matrix Row Col R) (vF : Col → F) (hvF : (M.map ρ).mulVec vF = 0)
    (freeLift : Col → R) (hFree : ∀ j, ρ (freeLift j) = vF j)
    (hRank : (M.map ι).rank = (M.map ρ).rank) :
    ∃ (d : R) (vNum : Col → R),
      ρ d ≠ 0 ∧ (∀ j, ρ (vNum j) = ρ d * vF j) ∧
      (M.map ι).mulVec (fun j => (ι d)⁻¹ * ι (vNum j)) = 0 := by
  classical
  obtain ⟨rowIdx, colIdx, hDetF_map⟩ := exists_fullRank_submatrix (M.map ρ)
  let r := (M.map ρ).rank
  let A : Matrix (Fin r) (Fin r) R := M.submatrix rowIdx colIdx
  let d : R := A.det
  have hDetF : ρ d ≠ 0 := by rw [ρ.map_det_submatrix M rowIdx colIdx]; exact hDetF_map
  let freeCols : Finset Col := Finset.univ \ Finset.univ.image colIdx
  let b : Fin r → R := fun i => ∑ j ∈ freeCols, M (rowIdx i) j * freeLift j
  let vDep : Fin r → R := -(A.adjugate.mulVec b)
  have hADep : A.mulVec vDep = -(d • b) := by
    dsimp only [vDep]
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  let vNum : Col → R := fun j =>
    if h : ∃ k : Fin r, colIdx k = j then vDep h.choose else d * freeLift j
  have hvNum_piv : ∀ k : Fin r, vNum (colIdx k) = vDep k := fun k => by
    have hex : ∃ k' : Fin r, colIdx k' = colIdx k := ⟨k, rfl⟩
    simp only [vNum, hex, ↓reduceDIte]; rw [colIdx.injective hex.choose_spec]
  have hvNum_free : ∀ j ∈ freeCols, vNum j = d * freeLift j := fun j hj => by
    have hno : ¬ ∃ k : Fin r, colIdx k = j := by
      rintro ⟨k, rfl⟩; exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_image_of_mem colIdx (Finset.mem_univ k))
    simp only [vNum, hno, ↓reduceDIte]
  have hPivZero : ∀ i : Fin r, (M.mulVec vNum) (rowIdx i) = 0 := fun i => by
    change (∑ j : Col, M (rowIdx i) j * vNum j) = 0
    rw [sum_split_emb colIdx (fun j => M (rowIdx i) j * vNum j)]
    have h1 : (∑ k : Fin r, M (rowIdx i) (colIdx k) * vNum (colIdx k)) = -(d * b i) := by
      have hEq : (∑ k : Fin r, M (rowIdx i) (colIdx k) * vNum (colIdx k)) = (A.mulVec vDep) i :=
        Finset.sum_congr rfl fun k _ => by rw [hvNum_piv k]; rfl
      rw [hEq, hADep]; simp [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    have h2 : (∑ j ∈ freeCols, M (rowIdx i) j * vNum j) = d * b i := by
      dsimp only [b]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by rw [hvNum_free j hj]; ring
    rw [h1, h2, neg_add_cancel]
  have hRed : ∀ j : Col, ρ (vNum j) = ρ d * vF j := by
    let A_F : Matrix (Fin r) (Fin r) F := A.map ρ
    let diff : Fin r → F := fun k => ρ (vDep k) - ρ d * vF (colIdx k)
    have hADiff : A_F.mulVec diff = 0 := by
      funext i
      have h0R : ρ (∑ j : Col, M (rowIdx i) j * vNum j) = 0 := by
        change ρ ((M.mulVec vNum) (rowIdx i)) = 0; rw [hPivZero i, map_zero]
      have h0F : ρ d * (∑ j : Col, ρ (M (rowIdx i) j) * vF j) = 0 := by
        change ρ d * ((M.map ρ).mulVec vF) (rowIdx i) = 0; rw [hvF]; simp
      rw [sum_split_emb colIdx (fun j => M (rowIdx i) j * vNum j), map_add, map_sum, map_sum] at h0R
      rw [sum_split_emb colIdx (fun j => ρ (M (rowIdx i) j) * vF j), mul_add, Finset.mul_sum, Finset.mul_sum] at h0F
      have hFreeEq : (∑ j ∈ freeCols, ρ (M (rowIdx i) j * vNum j)) =
          ∑ j ∈ freeCols, ρ d * (ρ (M (rowIdx i) j) * vF j) :=
        Finset.sum_congr rfl fun j hj => by rw [hvNum_free j hj, map_mul, map_mul, hFree j]; ring
      rw [hFreeEq] at h0R
      have hSub := sub_eq_zero.mpr (add_right_cancel (h0R.trans h0F.symm))
      rw [← Finset.sum_sub_distrib] at hSub
      convert hSub using 1
      change (∑ k : Fin r, A_F i k * diff k) = _
      exact Finset.sum_congr rfl fun k _ => by rw [hvNum_piv k, map_mul]; simp [A_F, A, diff]; ring
    have hDiff0 : ∀ k : Fin r, diff k = 0 := fun k => by
      have hMul : (A_F.adjugate * A_F).mulVec diff = 0 := by
        rw [← Matrix.mulVec_mulVec, hADiff, Matrix.mulVec_zero]
      rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hMul
      have hpt := congrFun hMul k
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, A_F] at hpt
      exact (mul_eq_zero.mp hpt).resolve_left (show (A.map ρ).det ≠ 0 from hDetF_map)
    intro j
    by_cases hPiv : ∃ k : Fin r, colIdx k = j
    · rcases hPiv with ⟨k, rfl⟩; rw [hvNum_piv k]; exact sub_eq_zero.mp (hDiff0 k)
    · have hjFree : j ∈ freeCols := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun hj => by
        rcases Finset.mem_image.mp hj with ⟨k, _, hk⟩; exact hPiv ⟨k, hk⟩⟩
      rw [hvNum_free j hjFree, map_mul, hFree j]
  refine ⟨d, vNum, hDetF, hRed, funext fun i => ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
    (row_mem_span_of_rank_le ρ ι hι M rowIdx colIdx hDetF (le_of_eq hRank) i)
  have hRowVal : ∀ j : Col, (M.map ι) i j = ∑ k : Fin r, c k * (M.map ι) (rowIdx k) j := fun j => by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply] using (congrFun hc j).symm
  change (∑ j : Col, (M.map ι) i j * ((ι d)⁻¹ * ι (vNum j))) = 0
  simp_rw [hRowVal, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hInner : (∑ j : Col, c k * (M.map ι) (rowIdx k) j * ((ι d)⁻¹ * ι (vNum j))) =
      c k * (ι d)⁻¹ * ι ((M.mulVec vNum) (rowIdx k)) := by
    change _ = c k * (ι d)⁻¹ * ι (∑ j : Col, M (rowIdx k) j * vNum j)
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [Matrix.map_apply, map_mul]; ring
  rw [hInner, hPivZero k, map_zero, mul_zero]

/-- Cofactor of site `h ∈ A` in `evalSubTNR inc T A O x` at entry `y : LegAssign Dom (inc h)`. -/
noncomputable def pivotCoeff {R : Type} [CommRing R] {E L : Type} [DecidableEq E] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, LegAssign Dom (inc e) → R)
    (A : Finset E) (O : Finset L) (h : E) (hh : h ∈ A)
    (x : LegAssign Dom O) (y : LegAssign Dom (inc h)) : R :=
  ∑ w : LegAssign Dom ((A.biUnion inc) \ O),
    if (fun l : inc h =>
        if hO : l.val ∈ O then x ⟨l.val, hO⟩
        else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨h, hh, l.2⟩, hO⟩⟩) = y
    then ∏ e : A.erase h, T e.val (fun l =>
        if hO : l.val ∈ O then x ⟨l.val, hO⟩
        else w ⟨l.val, Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨e.val, (Finset.mem_erase.mp e.2).2, l.2⟩, hO⟩⟩)
    else 0

private lemma map_pivotCoeff {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    {E L : Type} [DecidableEq E] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, LegAssign Dom (inc e) → R)
    (A : Finset E) (O : Finset L) (h : E) (hh : h ∈ A)
    (x : LegAssign Dom O) (y : LegAssign Dom (inc h)) :
    φ (pivotCoeff inc T A O h hh x y) = pivotCoeff inc (fun e z => φ (T e z)) A O h hh x y := by
  unfold pivotCoeff; rw [map_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  split_ifs
  · exact map_prod ..
  · exact map_zero φ

private lemma evalSubTNR_eq_sum_pivotCoeff {R : Type} [CommRing R] {E L : Type}
    [DecidableEq E] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, LegAssign Dom (inc e) → R)
    (A : Finset E) (O : Finset L) (h : E) (hh : h ∈ A) (x : LegAssign Dom O) :
    evalSubTNR inc T A O x =
      ∑ y : LegAssign Dom (inc h), pivotCoeff inc T A O h hh x y * T h y := by
  unfold pivotCoeff evalSubTNR; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  let y₀ : LegAssign Dom (inc h) := fun l =>
    if hO : l.val ∈ O then x ⟨l.val, hO⟩
    else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨h, hh, l.2⟩, hO⟩⟩
  rw [Finset.sum_eq_single y₀]
  · simp only [y₀, ↓reduceIte]
    let f : E → R := fun e =>
      if he : e ∈ A then T e (fun l =>
        if hO : l.val ∈ O then x ⟨l.val, hO⟩
        else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, he, l.2⟩, hO⟩⟩)
      else 1
    have hL : (∏ e : A, T e.val (fun l =>
        if hO : l.val ∈ O then x ⟨l.val, hO⟩
        else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, hO⟩⟩)) =
        ∏ e ∈ A, f e := by
      rw [← Finset.prod_coe_sort A]; exact Finset.prod_congr rfl fun e _ => by simp [f, e.2]
    have hR : (∏ e : A.erase h, T e.val (fun l =>
        if hO : l.val ∈ O then x ⟨l.val, hO⟩
        else w ⟨l.val, Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨e.val, (Finset.mem_erase.mp e.2).2, l.2⟩, hO⟩⟩)) =
        ∏ e ∈ A.erase h, f e := by
      rw [← Finset.prod_coe_sort (A.erase h)]
      exact Finset.prod_congr rfl fun e _ => by simp [f, (Finset.mem_erase.mp e.2).2]
    rw [hL, hR, ← Finset.mul_prod_erase A f hh, mul_comm]
    congr 1; simp [f, hh]
  · intro y _ hyNe; simp only [y₀, Ne.symm hyNe, ↓reduceIte, zero_mul]
  · intro hNot; exact (hNot (Finset.mem_univ y₀)).elim

abbrev PivotRow {E L : Type} (Prem : Finset (Finset E × Finset L)) (Dom : L → Type) (h : E) : Type :=
  Σ (p : { p : Finset E × Finset L // p ∈ Prem ∧ h ∈ p.1 }), LegAssign Dom p.1.2

abbrev PivotCol {E L : Type} (inc : E → Finset L) (Dom : L → Type) (h : E) : Type :=
  Bool × LegAssign Dom (inc h)

/-- Linear system matrix `M_h` over `R` encoding all matched premise equations containing pivot `h`. -/
noncomputable def pivotSystemMatrix {R : Type} [CommRing R] {E L : Type}
    [DecidableEq E] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (L₁ L₂ : ∀ e : E, LegAssign Dom (inc e) → R) (h : E) :
    Matrix (PivotRow Prem Dom h) (PivotCol inc Dom h) R :=
  fun row col => match col with
    | (false, y) => pivotCoeff inc L₁ row.1.1.1 row.1.1.2 h row.1.2.2 row.2 y
    | (true, y)  => -pivotCoeff inc L₂ row.1.1.1 row.1.1.2 h row.1.2.2 row.2 y

private lemma mulVec_pivotSystemMatrix_apply {R S : Type} [CommRing R] [Field S] (φ : R →+* S)
    {E L : Type} [DecidableEq E] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (L₁ L₂ : ∀ e : E, LegAssign Dom (inc e) → R) (h : E)
    (T₁ T₂ : ∀ e : E, HNTensorK S Dom (inc e))
    (v : PivotCol inc Dom h → S)
    (hv₁ : ∀ y, v (false, y) = T₁ h y) (hv₂ : ∀ y, v (true, y) = T₂ h y)
    (q : Finset E × Finset L) (hq : q ∈ Prem) (hh : h ∈ q.1) (x : LegAssign Dom q.2)
    (hOff₁ : ∀ e ∈ q.1.erase h, T₁ e = fun z => φ (L₁ e z))
    (hOff₂ : ∀ e ∈ q.1.erase h, T₂ e = fun z => φ (L₂ e z)) :
    ((pivotSystemMatrix inc Prem L₁ L₂ h).map φ).mulVec v ⟨⟨q, hq, hh⟩, x⟩ =
    evalSubTNK inc T₁ q.1 q.2 x - evalSubTNK inc T₂ q.1 q.2 x := by
  change (∑ c : PivotCol inc Dom h,
    φ (pivotSystemMatrix inc Prem L₁ L₂ h ⟨⟨q, hq, hh⟩, x⟩ c) * v c) = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp_rw [hv₁, hv₂]
  have hEval : ∀ (L : ∀ e : E, LegAssign Dom (inc e) → R) (T : ∀ e : E, HNTensorK S Dom (inc e)),
      (∀ e ∈ q.1.erase h, T e = fun z => φ (L e z)) →
      (∑ y : LegAssign Dom (inc h), φ (pivotCoeff inc L q.1 q.2 h hh x y) * T h y) =
        evalSubTNK inc T q.1 q.2 x := fun L T hOff => by
    change _ = evalSubTNR inc T q.1 q.2 x
    rw [evalSubTNR_eq_sum_pivotCoeff inc T q.1 q.2 h hh x]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_pivotCoeff φ]
    congr 1; unfold pivotCoeff
    refine Finset.sum_congr rfl fun _ _ => ?_
    split_ifs
    · exact Finset.prod_congr rfl fun e _ => by rw [hOff e.val e.2]
    · rfl
  have h1 := hEval L₁ T₁ hOff₁
  have h2 := hEval L₂ T₂ hOff₂
  have hNeg : (∑ y : LegAssign Dom (inc h), φ (-pivotCoeff inc L₂ q.1 q.2 h hh x y) * T₂ h y) =
      -evalSubTNK inc T₂ q.1 q.2 x := by
    rw [← h2, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ => by rw [map_neg, neg_mul]
  change (∑ y, φ (-pivotCoeff inc L₂ q.1 q.2 h hh x y) * T₂ h y) +
      (∑ y, φ (pivotCoeff inc L₁ q.1 q.2 h hh x y) * T₁ h y) = _
  rw [hNeg, h1, sub_eq_neg_add, add_comm]

/-- **HEADLINE THEOREM 2A (`linearPivot_charP_lift_sameWidth`):**
Under sparse pivots (`∀ p ∈ Prem, (p.1 ∩ Piv).card ≤ 1`), pivot-free ring agreement, and
rank-preserving pivot matrices `((pivotSystemMatrix ... h).map ι).rank = ((... h).map ρ).rank`,
every twin `tw` over `F` lifts to a SAME-WIDTH separating twin over `K` on `tw.Dom`. -/
theorem linearPivot_charP_lift_sameWidth
    {R F K : Type} [CommRing R] [IsDomain R] [Field F] [Field K]
    (ρ : R →+* F) (ι : R →+* K) (hι : Function.Injective ι)
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (tw : HyperTNTwinK F inc Prem)
    (Piv : Finset E)
    (hSparse : ∀ p ∈ Prem, (p.1 ∩ Piv).card ≤ 1)
    (L₁ L₂ : ∀ e : E, LegAssign tw.Dom (inc e) → R)
    (hLift₁ : ∀ e y, ρ (L₁ e y) = tw.T₁ e y)
    (hLift₂ : ∀ e y, ρ (L₂ e y) = tw.T₂ e y)
    (hDisjPrem : ∀ p ∈ Prem, Disjoint p.1 Piv →
      ∀ x : LegAssign tw.Dom p.2, evalSubTNR inc L₁ p.1 p.2 x = evalSubTNR inc L₂ p.1 p.2 x)
    (hRank : ∀ h ∈ Piv,
      ((pivotSystemMatrix inc Prem L₁ L₂ h).map ι).rank =
      ((pivotSystemMatrix inc Prem L₁ L₂ h).map ρ).rank) :
    ∃ (T'₁ T'₂ : ∀ e : E, HNTensorK K tw.Dom (inc e)),
      (∀ p ∈ Prem, evalSubTNK inc T'₁ p.1 p.2 = evalSubTNK inc T'₂ p.1 p.2) ∧
      evalFullTNK inc T'₁ ∅ ≠ evalFullTNK inc T'₂ ∅ := by
  have hEachPiv : ∀ h ∈ Piv, ∃ (d : R) (vNum : PivotCol inc tw.Dom h → R),
      ρ d ≠ 0 ∧ (∀ y, ρ (vNum (false, y)) = ρ d * tw.T₁ h y) ∧
      (∀ y, ρ (vNum (true, y)) = ρ d * tw.T₂ h y) ∧
      ((pivotSystemMatrix inc Prem L₁ L₂ h).map ι).mulVec (fun c => (ι d)⁻¹ * ι (vNum c)) = 0 := by
    intro h hhPiv
    let vF : PivotCol inc tw.Dom h → F := fun c => match c with | (false, y) => tw.T₁ h y | (true, y) => tw.T₂ h y
    let freeL : PivotCol inc tw.Dom h → R := fun c => match c with | (false, y) => L₁ h y | (true, y) => L₂ h y
    have hvF : ((pivotSystemMatrix inc Prem L₁ L₂ h).map ρ).mulVec vF = 0 := by
      funext ⟨⟨q, hq, hh⟩, x⟩
      rw [mulVec_pivotSystemMatrix_apply ρ inc Prem L₁ L₂ h tw.T₁ tw.T₂ vF
        (fun _ => rfl) (fun _ => rfl) q hq hh x
        (fun e _ => funext fun z => (hLift₁ e z).symm)
        (fun e _ => funext fun z => (hLift₂ e z).symm),
        congrFun (tw.premEq q hq) x, sub_self]; rfl
    rcases lift_pivot_kernel ρ ι hι (pivotSystemMatrix inc Prem L₁ L₂ h) vF hvF freeL
        (fun ⟨b, y⟩ => by cases b <;> simp [freeL, vF, hLift₁, hLift₂]) (hRank h hhPiv) with
      ⟨d, vNum, hd, hRed, hKer⟩
    exact ⟨d, vNum, hd, fun y => hRed (false, y), fun y => hRed (true, y), hKer⟩
  let dSite : E → R := fun e => if h : e ∈ Piv then (hEachPiv e h).choose else 1
  let N₁ : ∀ e : E, LegAssign tw.Dom (inc e) → R := fun e y =>
    if h : e ∈ Piv then (hEachPiv e h).choose_spec.choose (false, y) else L₁ e y
  let N₂ : ∀ e : E, LegAssign tw.Dom (inc e) → R := fun e y =>
    if h : e ∈ Piv then (hEachPiv e h).choose_spec.choose (true, y) else L₂ e y
  have hdSiteNe : ∀ e : E, ρ (dSite e) ≠ 0 := fun e => by
    dsimp only [dSite]; split_ifs with h
    · exact (hEachPiv e h).choose_spec.choose_spec.1
    · rw [map_one]; exact one_ne_zero
  have hιdSiteNe : ∀ e : E, ι (dSite e) ≠ 0 := fun e h0 =>
    hdSiteNe e (by rw [hι (h0.trans (map_zero ι).symm), map_zero])
  let T'₁ : ∀ e : E, HNTensorK K tw.Dom (inc e) := fun e y => (ι (dSite e))⁻¹ * ι (N₁ e y)
  let T'₂ : ∀ e : E, HNTensorK K tw.Dom (inc e) := fun e y => (ι (dSite e))⁻¹ * ι (N₂ e y)
  have hT'₁_off : ∀ e ∉ Piv, T'₁ e = fun y => ι (L₁ e y) := fun e he => funext fun y => by simp [T'₁, dSite, N₁, he]
  have hT'₂_off : ∀ e ∉ Piv, T'₂ e = fun y => ι (L₂ e y) := fun e he => funext fun y => by simp [T'₂, dSite, N₂, he]
  refine ⟨T'₁, T'₂, ?_, ?_⟩
  · intro q hq; funext x
    by_cases hDisj : Disjoint q.1 Piv
    · have hEq : ∀ (L : ∀ e : E, LegAssign tw.Dom (inc e) → R) (T : ∀ e : E, HNTensorK K tw.Dom (inc e)),
          (∀ e ∉ Piv, T e = fun y => ι (L e y)) → evalSubTNK inc T q.1 q.2 x = ι (evalSubTNR inc L q.1 q.2 x) :=
        fun L T hOff => by
          rw [map_evalSubTNR_ring]; unfold evalSubTNK evalSubTNR
          exact Finset.sum_congr rfl fun _ _ => Finset.prod_congr rfl fun e _ => by
            rw [hOff e.val (Finset.disjoint_left.mp hDisj e.2)]
      rw [hEq L₁ T'₁ hT'₁_off, hEq L₂ T'₂ hT'₂_off, hDisjPrem q hq hDisj x]
    · obtain ⟨h, hhA, hhPiv⟩ := Finset.not_disjoint_iff.mp hDisj
      have hOther : ∀ e ∈ q.1.erase h, e ∉ Piv := fun e he hePiv => by
        have hSub : ({e, h} : Finset E) ⊆ q.1 ∩ Piv := fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp he).2, hePiv⟩
          · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_inter.mpr ⟨hhA, hhPiv⟩
        have h2 : 2 ≤ (q.1 ∩ Piv).card :=
          (Finset.card_pair (Finset.mem_erase.mp he).1).symm.trans_le (Finset.card_le_card hSub)
        have := hSparse q hq; omega
      have hKer := congrFun (hEachPiv h hhPiv).choose_spec.choose_spec.2.2.2 ⟨⟨q, hq, hhA⟩, x⟩
      rw [mulVec_pivotSystemMatrix_apply ι inc Prem L₁ L₂ h T'₁ T'₂
        (fun c => (ι (hEachPiv h hhPiv).choose)⁻¹ * ι ((hEachPiv h hhPiv).choose_spec.choose c))
        (fun y => by simp [T'₁, dSite, N₁, hhPiv])
        (fun y => by simp [T'₂, dSite, N₂, hhPiv])
        q hq hhA x
        (fun e he => hT'₁_off e (hOther e he)) (fun e he => hT'₂_off e (hOther e he))] at hKer
      exact sub_eq_zero.mp hKer
  · rw [evalFullTNK_ne_iff_empty']; intro hEqFull
    let D : R := ∏ e : E, dSite e
    have hρDNe : ρ D ≠ 0 := by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun e _ => hdSiteNe e
    have hScale : ∀ N : ∀ e : E, LegAssign tw.Dom (inc e) → R,
        ι D * evalFullTNK inc (fun e y => (ι (dSite e))⁻¹ * ι (N e y)) ∅ emptyLegAssign =
          ι (evalSubTNR inc N Finset.univ ∅ emptyLegAssign) := fun N => by
      unfold evalFullTNK evalSubTNK evalSubTNR; rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_
      have h1 : ι D * (∏ e : (Finset.univ : Finset E), (ι (dSite e.val))⁻¹) = 1 := by
        dsimp only [D]; rw [map_prod, ← Finset.prod_coe_sort Finset.univ, ← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun e _ => mul_inv_cancel₀ (hιdSiteNe e.val)
      rw [Finset.prod_mul_distrib, ← mul_assoc, h1, one_mul, map_prod]
    have hEqInt : evalSubTNR inc N₁ Finset.univ ∅ emptyLegAssign =
        evalSubTNR inc N₂ Finset.univ ∅ emptyLegAssign :=
      hι (by rw [← hScale N₁, ← hScale N₂]; exact congrArg (ι D * ·) hEqFull)
    have hRedFull : ∀ (N : ∀ e : E, LegAssign tw.Dom (inc e) → R) (T : ∀ e : E, HNTensorK F tw.Dom (inc e)),
        (∀ e y, ρ (N e y) = ρ (dSite e) * T e y) →
        ρ (evalSubTNR inc N Finset.univ ∅ emptyLegAssign) = ρ D * evalFullTNK inc T ∅ emptyLegAssign :=
      fun N T hR => by
        unfold evalFullTNK evalSubTNK evalSubTNR; rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [map_prod]; simp_rw [hR]; rw [Finset.prod_mul_distrib]
        have hProdD : (∏ e : (Finset.univ : Finset E), ρ (dSite e.val)) = ρ D := by
          dsimp only [D]; rw [map_prod]; exact Finset.prod_coe_sort (Finset.univ : Finset E) (fun e => ρ (dSite e))
        rw [hProdD]
    have hN₁Red : ∀ e y, ρ (N₁ e y) = ρ (dSite e) * tw.T₁ e y := fun e y => by
      dsimp only [N₁, dSite]; split_ifs with h
      · exact (hEachPiv e h).choose_spec.choose_spec.2.1 y
      · rw [map_one, one_mul, hLift₁ e y]
    have hN₂Red : ∀ e y, ρ (N₂ e y) = ρ (dSite e) * tw.T₂ e y := fun e y => by
      dsimp only [N₂, dSite]; split_ifs with h
      · exact (hEachPiv e h).choose_spec.choose_spec.2.2.1 y
      · rw [map_one, one_mul, hLift₂ e y]
    have hEqF := congrArg ρ hEqInt
    rw [hRedFull N₁ tw.T₁ hN₁Red, hRedFull N₂ tw.T₂ hN₂Red] at hEqF
    exact (evalFullTNK_ne_iff_empty' _ _ _).mp tw.fullNeq (mul_left_cancel₀ hρDNe hEqF)

/-- **Prime-Field Rational Pivot Lift (`linearPivot_primeField_lift_rat_sameWidth`):**
Integer representatives satisfying the pivot-rank check over `ZMod p` and `ℚ` directly yield a
SAME-WIDTH rational separating twin. -/
theorem linearPivot_primeField_lift_rat_sameWidth
    {p : ℕ} [Fact p.Prime]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (tw : HyperTNTwinK (ZMod p) inc Prem) (Piv : Finset E)
    (hSparse : ∀ p ∈ Prem, (p.1 ∩ Piv).card ≤ 1)
    (L₁ L₂ : ∀ e : E, LegAssign tw.Dom (inc e) → ℤ)
    (hLift₁ : ∀ e y, (L₁ e y : ZMod p) = tw.T₁ e y)
    (hLift₂ : ∀ e y, (L₂ e y : ZMod p) = tw.T₂ e y)
    (hDisjPrem : ∀ p ∈ Prem, Disjoint p.1 Piv →
      ∀ x : LegAssign tw.Dom p.2, evalSubTNR inc L₁ p.1 p.2 x = evalSubTNR inc L₂ p.1 p.2 x)
    (hRank : ∀ h ∈ Piv,
      ((pivotSystemMatrix inc Prem L₁ L₂ h).map (Int.castRingHom ℚ)).rank =
      ((pivotSystemMatrix inc Prem L₁ L₂ h).map (Int.castRingHom (ZMod p))).rank) :
    ∃ (T'₁ T'₂ : ∀ e : E, HNTensorK ℚ tw.Dom (inc e)),
      (∀ p ∈ Prem, evalSubTNK inc T'₁ p.1 p.2 = evalSubTNK inc T'₂ p.1 p.2) ∧
      evalFullTNK inc T'₁ ∅ ≠ evalFullTNK inc T'₂ ∅ :=
  linearPivot_charP_lift_sameWidth (Int.castRingHom (ZMod p)) (Int.castRingHom ℚ)
    Int.cast_injective tw Piv hSparse L₁ L₂ hLift₁ hLift₂ hDisjPrem hRank

end Part2LinearPivotLift

/-! ==========================================================================
## Part 3 — Prime-Root Phase Lifts & Constant-Weight Finite `p`-Group Cosets
========================================================================== -/

section Part3PrimePhaseAndPGroupCoset

/-! ### 3a. Prime Cyclotomic Irreducibility (Zero `Analysis`) & Coefficient Lemma -/

private lemma geomSum_coeff {R : Type*} [CommRing R] (n k : ℕ) :
    (∑ i ∈ Finset.range n, (Polynomial.X : Polynomial R) ^ i).coeff k = if k < n then 1 else 0 := by
  change (Polynomial.lcoeff R k) (∑ i ∈ Finset.range n, (Polynomial.X : Polynomial R) ^ i) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  by_cases hk : k < n
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k (fun _ _ h => by simp [Ne.symm h])
      (fun h => (h (Finset.mem_range.mpr hk)).elim)]
    simp
  · simp only [hk, ↓reduceIte]
    exact Finset.sum_eq_zero fun b hb => by
      have hlt : b < n := Finset.mem_range.mp hb
      simp [show k ≠ b by omega]

private lemma geomSum_natDegree {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 0 < n) :
    (∑ i ∈ Finset.range n, (Polynomial.X : Polynomial R) ^ i).natDegree = n - 1 := by
  apply le_antisymm
  · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      rw [geomSum_coeff]; simp [show ¬ k < n by omega]
  · exact Polynomial.le_natDegree_of_ne_zero (by rw [geomSum_coeff]; simp [show n - 1 < n by omega])

/-- The `p`-th cyclotomic polynomial `∑_{i=0}^{p-1} X^i` is irreducible over `ℚ` for every prime
`p` (proved via `Polynomial.generalizedEisenstein` + Gauss's lemma, ZERO `Analysis`). -/
theorem geomSum_prime_irreducible_rat (p : ℕ) [hp : Fact p.Prime] :
    Irreducible (∑ i ∈ Finset.range p, (Polynomial.X : Polynomial ℚ) ^ i) := by
  let fZ : Polynomial ℤ := ∑ i ∈ Finset.range p, Polynomial.X ^ i
  have hp2 : 2 ≤ p := hp.out.two_le
  have hfNat : fZ.natDegree = p - 1 := geomSum_natDegree (by omega)
  have hfMonic : fZ.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hfNat, geomSum_coeff]
    simp [show p - 1 < p by omega]
  have hfIrrZ : Irreducible fZ := by
    apply Polynomial.generalizedEisenstein (R := ℤ) (K := ZMod p)
      (q := Polynomial.X - 1) (f := fZ) (p := p - 1)
    · rw [show (Polynomial.X - 1 : Polynomial ℤ).map (algebraMap ℤ (ZMod p)) =
        Polynomial.X - Polynomial.C (1 : ZMod p) by simp]
      exact Polynomial.irreducible_X_sub_C 1
    · simpa using Polynomial.monic_X_sub_C (1 : ℤ)
    · exact hfMonic.isPrimitive
    · omega
    · rw [hfMonic.leadingCoeff, map_one]; exact one_ne_zero
    · rw [hfMonic.leadingCoeff, map_one, Polynomial.C_1, one_mul,
        show (Polynomial.X - 1 : Polynomial ℤ).map (algebraMap ℤ (ZMod p)) = Polynomial.X - 1 by simp,
        show fZ.map (algebraMap ℤ (ZMod p)) = ∑ i ∈ Finset.range p, (Polynomial.X : Polynomial (ZMod p)) ^ i by
          dsimp only [fZ]; rw [Polynomial.map_sum]; exact Finset.sum_congr rfl fun _ _ => by simp]
      have hX1Ne : (Polynomial.X - 1 : Polynomial (ZMod p)) ≠ 0 := fun h0 => by
        have h1 := congrArg (fun q : Polynomial (ZMod p) => q.coeff 1) h0
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_one] at h1
        simp at h1
      apply mul_right_cancel₀ hX1Ne
      calc (∑ i ∈ Finset.range p, (Polynomial.X : Polynomial (ZMod p)) ^ i) * (Polynomial.X - 1)
          = (Polynomial.X : Polynomial (ZMod p)) ^ p - 1 := geom_sum_mul Polynomial.X p
        _ = (Polynomial.X - 1 : Polynomial (ZMod p)) ^ p := by rw [sub_pow_char, one_pow]
        _ = (Polynomial.X - 1 : Polynomial (ZMod p)) ^ (p - 1) * (Polynomial.X - 1) := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    · intro h0
      have hMod : fZ %ₘ (Polynomial.X - 1) = Polynomial.C (p : ℤ) := by
        rw [show (Polynomial.X - 1 : Polynomial ℤ) = Polynomial.X - Polynomial.C 1 by simp,
          Polynomial.modByMonic_X_sub_C_eq_C_eval]
        congr 1; change (Polynomial.evalRingHom (1 : ℤ)) fZ = (p : ℤ)
        dsimp only [fZ]; rw [map_sum]; simp
      rw [hMod, Polynomial.map_C] at h0
      have hpMem : (p : ℤ) ∈ (RingHom.ker (algebraMap ℤ (ZMod p))) ^ 2 :=
        Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using congrArg (fun q => q.coeff 0) h0)
      have hKerLe : RingHom.ker (algebraMap ℤ (ZMod p)) ≤ Ideal.span {(p : ℤ)} := fun z hz =>
        Ideal.mem_span_singleton.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp (RingHom.mem_ker.mp hz))
      have hpMem2 : (p : ℤ) ∈ Ideal.span {(p : ℤ) ^ 2} := by
        rw [← Ideal.span_singleton_pow]; exact (Ideal.pow_right_mono hKerLe 2) hpMem
      have hDvdN : p ^ 2 ∣ p := Int.natCast_dvd_natCast.mp
        (by simpa [Nat.cast_pow] using Ideal.mem_span_singleton.mp hpMem2)
      have hLe : p ^ 2 ≤ p := Nat.le_of_dvd (by omega) hDvdN
      nlinarith
  have hfIrrQ := (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
    (K := ℚ) hfMonic.isPrimitive).mp hfIrrZ
  rwa [show fZ.map (algebraMap ℤ ℚ) = ∑ i ∈ Finset.range p, (Polynomial.X : Polynomial ℚ) ^ i by
    dsimp only [fZ]; rw [Polynomial.map_sum]; exact Finset.sum_congr rfl fun _ _ => by simp] at hfIrrQ

/-- **Prime-Root Integer-Coefficient Vanishing Criterion (`primeRoot_intSum_eq_zero_iff`):**
For any prime `p`, char-0 field `K`, primitive `p`-th root `ζ : K` (`ζ ^ p = 1`, `ζ ≠ 1`), and
`c : ZMod p → ℤ`: `∑ a : ZMod p, (c a : K) * ζ ^ a.val = 0 ↔ ∀ a b : ZMod p, c a = c b`. -/
theorem primeRoot_intSum_eq_zero_iff {K : Type*} [Field K] [CharZero K]
    {p : ℕ} [hp : Fact p.Prime] {ζ : K} (hPow : ζ ^ p = 1) (hNe1 : ζ ≠ 1)
    (c : ZMod p → ℤ) :
    (∑ a : ZMod p, (c a : K) * ζ ^ a.val) = 0 ↔ ∀ a b : ZMod p, c a = c b := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hGeom0 : (∑ i ∈ Finset.range p, ζ ^ i) = 0 :=
    (mul_eq_zero.mp (by rw [geom_sum_mul, hPow, sub_self])).resolve_right (sub_ne_zero.mpr hNe1)
  have hSumRange : ∀ f : ℕ → K, (∑ a : ZMod p, f a.val) = ∑ i ∈ Finset.range p, f i := fun f => by
    rw [← Equiv.sum_comp (ZMod.finEquiv p).toEquiv]
    have hVal : ∀ i : Fin p, ((ZMod.finEquiv p).toEquiv i).val = i.val := by
      cases p with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ m => intro i; rfl
    simp_rw [hVal]; exact Fin.sum_univ_eq_sum_range f p
  constructor
  · intro hSum0
    let Q : Polynomial ℚ := ∑ i ∈ Finset.range p, Polynomial.X ^ i
    let P : Polynomial ℚ := ∑ a : ZMod p, Polynomial.C (c a : ℚ) * Polynomial.X ^ a.val
    let ev : Polynomial ℚ →+* K := Polynomial.eval₂RingHom (Rat.castHom K) ζ
    have hEvQ : ev Q = 0 := by
      dsimp only [Q, ev]; rw [map_sum]
      simpa only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_pow, Polynomial.eval₂_X] using hGeom0
    have hEvP : ev P = 0 := by
      dsimp only [P, ev]; rw [map_sum]
      convert hSum0 using 1
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_pow, Polynomial.eval₂_X, Rat.coe_castHom, Rat.cast_intCast]
    have hIrrQ : Irreducible Q := geomSum_prime_irreducible_rat p
    have hQDvdP : Q ∣ P := by
      let g := EuclideanDomain.gcd P Q
      rcases hIrrQ.dvd_iff.mp (EuclideanDomain.gcd_dvd_right P Q) with hUnit | hAssoc
      · exfalso
        have hEvG : ev g = 0 := by
          dsimp only [g]
          rw [EuclideanDomain.gcd_eq_gcd_ab P Q, map_add, map_mul, map_mul, hEvP, hEvQ]; ring
        rcases Polynomial.isUnit_iff.mp hUnit with ⟨u, huUnit, hEq⟩
        dsimp only [g] at hEvG; rw [← hEq] at hEvG
        exact huUnit.ne_zero (by
          simpa [ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] using hEvG)
      · exact hAssoc.dvd.trans (EuclideanDomain.gcd_dvd_left P Q)
    have hCoeffP : ∀ k : ℕ, P.coeff k = if h : k < p then (c (k : ZMod p) : ℚ) else 0 := fun k => by
      change (Polynomial.lcoeff ℚ k) P = _; dsimp only [P]; rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hk : k < p
      · simp only [hk, ↓reduceDIte]
        let a₀ : ZMod p := (k : ZMod p)
        have ha₀Val : a₀.val = k := by dsimp only [a₀]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]
        rw [Finset.sum_eq_single a₀]
        · simp [a₀, ha₀Val]
        · intro a _ haNe
          have hValNe : a.val ≠ k := fun hEq => haNe (by rw [← ZMod.natCast_zmod_val a, hEq])
          simp [Ne.symm hValNe]
        · intro hNot; exact (hNot (Finset.mem_univ a₀)).elim
      · simp only [hk, ↓reduceDIte]
        exact Finset.sum_eq_zero fun a _ => by
          have := ZMod.val_lt a; simp [show k ≠ a.val by omega]
    have hQNat : Q.natDegree = p - 1 := geomSum_natDegree hp.out.pos
    have hPNatLe : P.natDegree ≤ p - 1 := by
      have hp2 : 2 ≤ p := hp.out.two_le
      exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
        rw [hCoeffP]; simp [show ¬ n < p by omega]
    rcases hQDvdP with ⟨R, hPR⟩
    have hRConst : ∃ r : ℚ, R = Polynomial.C r := by
      by_cases hR0 : R = 0
      · exact ⟨0, by simp [hR0]⟩
      · have hDegAdd : P.natDegree = Q.natDegree + R.natDegree := by
          rw [hPR, Polynomial.natDegree_mul hIrrQ.ne_zero hR0]
        exact ⟨R.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero (by omega)⟩
    rcases hRConst with ⟨r, rfl⟩
    have hAllR : ∀ a : ZMod p, (c a : ℚ) = r := fun a => by
      have haLt : a.val < p := ZMod.val_lt a
      have hPval := congrArg (fun f : Polynomial ℚ => f.coeff a.val) hPR
      rw [hCoeffP a.val, Polynomial.coeff_mul_C, geomSum_coeff] at hPval
      simpa [haLt, ZMod.natCast_zmod_val a] using hPval
    intro a b; exact Int.cast_injective ((hAllR a).trans (hAllR b).symm)
  · intro hConst
    have hEq : (∑ a : ZMod p, (c a : K) * ζ ^ a.val) = (c 0 : K) * ∑ a : ZMod p, ζ ^ a.val := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [hConst a 0]
    rw [hEq, hSumRange (fun i => ζ ^ i), hGeom0, mul_zero]

private lemma primeRoot_intSum_ne_zero_of_charP
    {F K : Type*} [Field F] [Field K] [CharZero K]
    {p : ℕ} [Fact p.Prime] [CharP F p] {ζ : K} (hPow : ζ ^ p = 1) (hNe1 : ζ ≠ 1)
    (c : ZMod p → ℤ) (hSumFNe : ((∑ a : ZMod p, c a : ℤ) : F) ≠ 0) :
    (∑ a : ZMod p, (c a : K) * ζ ^ a.val) ≠ 0 := by
  intro hZero
  have hConst := (primeRoot_intSum_eq_zero_iff hPow hNe1 c).mp hZero
  apply hSumFNe
  have hEqZ : (∑ a : ZMod p, c a) = (p : ℤ) * c 0 := by
    calc (∑ a : ZMod p, c a) = ∑ _a : ZMod p, c 0 := Finset.sum_congr rfl fun a _ => hConst a 0
      _ = (p : ℤ) * c 0 := by simp [ZMod.card p]
  rw [hEqZ, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero F p, zero_mul]

/-! ### 3b. Character Separation on Finitely Generated Subgroups of `Fˣ` -/

private lemma exists_pow_eq_units' {K : Type*} [Field K] [IsAlgClosed K]
    (c : Kˣ) {m : ℕ} (hm : 0 < m) : ∃ ζ : Kˣ, ζ ^ m = c := by
  let q : Polynomial K := Polynomial.X ^ m - Polynomial.C (c : K)
  have hqNat : q.natDegree = m := by
    dsimp only [q]; rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C]; exact hm
  rcases IsAlgClosed.exists_root q (fun h0 => by
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0); omega) with ⟨ζ, hζ⟩
  have hPow : ζ ^ m = (c : K) := sub_eq_zero.mp (by simpa [q] using hζ)
  exact ⟨Units.mk0 ζ (fun h0 => c.ne_zero (by rw [← hPow, h0, zero_pow (by omega)])),
    Units.ext (by simpa using hPow)⟩

private lemma exists_nontrivial_root_of_unity' {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {m : ℕ} (hm : 2 ≤ m) : ∃ ζ : Kˣ, ζ ^ m = 1 ∧ ζ ≠ 1 := by
  let f : Polynomial K := ∑ j ∈ Finset.range m, Polynomial.X ^ j
  have hfNat : f.natDegree = m - 1 := geomSum_natDegree (by omega)
  rcases IsAlgClosed.exists_root f (fun h0 => by
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0); omega) with ⟨ζ, hζ⟩
  have hSum0 : (∑ j ∈ Finset.range m, ζ ^ j) = 0 := by
    have hEv : (Polynomial.evalRingHom ζ) f = 0 := hζ
    dsimp only [f] at hEv; rw [map_sum] at hEv; simpa [Polynomial.coe_evalRingHom] using hEv
  have hPow1 : ζ ^ m = 1 := by
    have hSub : ζ ^ m - 1 = 0 := by rw [← geom_sum_mul ζ m, hSum0, zero_mul]
    exact sub_eq_zero.mp hSub
  have hζNe1 : ζ ≠ 1 := fun h1 => by
    rw [h1] at hSum0; simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hSum0
    exact Nat.cast_ne_zero.mpr (by omega) hSum0
  exact ⟨Units.mk0 ζ (fun h0 => one_ne_zero (by rw [← hPow1, h0, zero_pow (by omega)])),
    Units.ext (by simpa using hPow1), fun hEq => hζNe1 (congrArg Units.val hEq)⟩

private lemma exists_monoidHom_zpowers_ne_one' {K G : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] {d : G} (hd : d ≠ 1) :
    ∃ χ : Subgroup.zpowers d →* Kˣ, χ ⟨d, Subgroup.mem_zpowers d⟩ ≠ 1 := by
  classical
  have hRep : ∀ x : Subgroup.zpowers d, ∃ k : ℤ, d ^ k = x.val := fun x => Subgroup.mem_zpowers_iff.mp x.2
  have hExZeta : ∃ ζ : Kˣ, ζ ≠ 1 ∧ ∀ {k₁ k₂ : ℤ}, d ^ k₁ = d ^ k₂ → ζ ^ k₁ = ζ ^ k₂ := by
    by_cases hTor : ∃ n : ℕ, 0 < n ∧ d ^ n = 1
    · set m := Nat.find hTor
      have hmPos : 0 < m := (Nat.find_spec hTor).1
      have hmPow : d ^ m = 1 := (Nat.find_spec hTor).2
      have hmGe2 : 2 ≤ m := by
        by_contra hlt; have hm1 : m = 1 := by omega
        rw [hm1, pow_one] at hmPow; exact hd hmPow
      rcases exists_nontrivial_root_of_unity' (K := K) hmGe2 with ⟨ζ, hζPow, hζNe1⟩
      refine ⟨ζ, hζNe1, fun {k₁ k₂} hEq => ?_⟩
      have hDiff : d ^ (k₁ - k₂) = 1 := by rw [zpow_sub, hEq, mul_inv_cancel]
      let r : ℤ := (k₁ - k₂) % (m : ℤ); let q : ℤ := (k₁ - k₂) / (m : ℤ)
      have hDiv : k₁ - k₂ = (m : ℤ) * q + r := (Int.mul_ediv_add_emod _ _).symm
      have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
      have hrLt : r < (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
      have hrZero : r = 0 := by
        by_contra hrNe
        have hrPow : d ^ r = 1 := by
          have : d ^ r = d ^ (k₁ - k₂) * ((d ^ m) ^ q)⁻¹ := by
            rw [hDiv, zpow_add, zpow_mul, zpow_natCast, mul_comm ((d ^ m) ^ q), mul_inv_cancel_right]
          rw [this, hDiff, hmPow, one_zpow, inv_one, mul_one]
        exact Nat.find_min hTor (show r.toNat < m by omega)
          ⟨by omega, by rw [← zpow_natCast, Int.toNat_of_nonneg hr0]; exact hrPow⟩
      exact mul_inv_eq_one.mp (by rw [← zpow_sub, hDiv, hrZero, add_zero, zpow_mul, zpow_natCast, hζPow, one_zpow])
    · refine ⟨Units.mk0 (2 : K) (Nat.cast_ne_zero.mpr (by decide)),
        fun hEq => (by decide : (2 : ℕ) ≠ 1) (Nat.cast_injective
          (show ((2 : ℕ) : K) = ((1 : ℕ) : K) by simpa using congrArg Units.val hEq)),
        fun {k₁ k₂} hEq => ?_⟩
      have hk : k₁ = k₂ := by
        by_contra hNe; rcases lt_or_gt_of_ne hNe with hlt | hgt
        · exact hTor ⟨(k₂ - k₁).toNat, by omega, by
            rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_sub, hEq, mul_inv_cancel]⟩
        · exact hTor ⟨(k₁ - k₂).toNat, by omega, by
            rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_sub, hEq, mul_inv_cancel]⟩
      rw [hk]
  rcases hExZeta with ⟨ζ, hζNe1, hWD⟩
  refine ⟨{ toFun := fun x => ζ ^ (hRep x).choose
            map_one' := by
              rw [hWD (by rw [zpow_zero]; exact (hRep 1).choose_spec), zpow_zero]
            map_mul' := fun x y => by
              rw [hWD (show d ^ (hRep (x * y)).choose = d ^ ((hRep x).choose + (hRep y).choose) by
                rw [zpow_add, (hRep (x * y)).choose_spec, (hRep x).choose_spec, (hRep y).choose_spec]; rfl),
                zpow_add] }, ?_⟩
  change ζ ^ (hRep ⟨d, Subgroup.mem_zpowers d⟩).choose ≠ 1
  rw [hWD (by rw [zpow_one]; exact (hRep ⟨d, Subgroup.mem_zpowers d⟩).choose_spec), zpow_one]; exact hζNe1

private lemma monoidHom_extend_one' {K G : Type*} [Field K] [IsAlgClosed K] [CommGroup G]
    (H : Subgroup G) (χ : H →* Kˣ) (a : G) :
    ∃ χ' : (H ⊔ Subgroup.zpowers a : Subgroup G) →* Kˣ,
      ∀ h : H, χ' ⟨h.val, Subgroup.mem_sup_left h.2⟩ = χ h := by
  classical
  have hRep : ∀ x : (H ⊔ Subgroup.zpowers a : Subgroup G), ∃ (h : H) (k : ℤ), h.val * a ^ k = x.val := fun x => by
    rcases Subgroup.mem_sup.mp x.2 with ⟨h, hh, _, hy, hEq⟩
    rcases Subgroup.mem_zpowers_iff.mp hy with ⟨k, rfl⟩; exact ⟨⟨h, hh⟩, k, hEq⟩
  have hExZeta : ∃ ζ : Kˣ, ∀ {h₁ h₂ : H} {k₁ k₂ : ℤ},
      h₁.val * a ^ k₁ = h₂.val * a ^ k₂ → χ h₁ * ζ ^ k₁ = χ h₂ * ζ ^ k₂ := by
    by_cases hRel : ∃ n : ℕ, 0 < n ∧ a ^ n ∈ H
    · let m := Nat.find hRel
      have hmPos := (Nat.find_spec hRel).1; have hmMem := (Nat.find_spec hRel).2
      rcases exists_pow_eq_units' (χ ⟨a ^ m, hmMem⟩) hmPos with ⟨ζ, hζPow⟩
      refine ⟨ζ, fun {h₁ h₂ k₁ k₂} hEq => ?_⟩
      have hDiff : a ^ (k₁ - k₂) = h₁.val⁻¹ * h₂.val := by
        rw [zpow_sub, eq_inv_mul_iff_mul_eq, ← mul_assoc, hEq, mul_inv_cancel_right]
      have hDiffH : a ^ (k₁ - k₂) ∈ H := hDiff ▸ H.mul_mem (H.inv_mem h₁.2) h₂.2
      let r : ℤ := (k₁ - k₂) % (m : ℤ); let q : ℤ := (k₁ - k₂) / (m : ℤ)
      have hDiv : k₁ - k₂ = (m : ℤ) * q + r := (Int.mul_ediv_add_emod _ _).symm
      have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega); have hrLt : r < (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
      have hrZero : r = 0 := by
        by_contra hrNe
        have hrMem : a ^ r ∈ H := by
          have : a ^ r = a ^ (k₁ - k₂) * ((a ^ m) ^ q)⁻¹ := by
            rw [hDiv, zpow_add, zpow_mul, zpow_natCast, mul_comm ((a ^ m) ^ q), mul_inv_cancel_right]
          rw [this]; exact H.mul_mem hDiffH (H.inv_mem (H.zpow_mem hmMem q))
        exact Nat.find_min hRel (show r.toNat < m by omega)
          ⟨by omega, by rw [← zpow_natCast, Int.toNat_of_nonneg hr0]; exact hrMem⟩
      have hDq : k₁ - k₂ = (m : ℤ) * q := by rw [hDiv, hrZero, add_zero]
      have hH21 : h₁⁻¹ * h₂ = ⟨a ^ m, hmMem⟩ ^ q := Subtype.ext (by
        change h₁.val⁻¹ * h₂.val = (a ^ m) ^ q; rw [← hDiff, hDq, zpow_mul, zpow_natCast])
      have hKey : (χ h₁)⁻¹ * χ h₂ = ζ ^ k₁ * (ζ ^ k₂)⁻¹ := by
        rw [← map_inv, ← map_mul, hH21, map_zpow, ← hζPow, ← zpow_natCast, ← zpow_mul, ← hDq, zpow_sub]
      calc χ h₁ * ζ ^ k₁ = χ h₁ * (ζ ^ k₁ * (ζ ^ k₂)⁻¹) * ζ ^ k₂ := by
              rw [mul_assoc (χ h₁), mul_assoc (ζ ^ k₁), inv_mul_cancel, mul_one]
        _ = χ h₁ * ((χ h₁)⁻¹ * χ h₂) * ζ ^ k₂ := by rw [← hKey]
        _ = χ h₂ * ζ ^ k₂ := by rw [mul_inv_cancel_left]
    · refine ⟨1, fun {h₁ h₂ k₁ k₂} hEq => ?_⟩
      have hDiffH : a ^ (k₁ - k₂) ∈ H :=
        (show a ^ (k₁ - k₂) = h₁.val⁻¹ * h₂.val by
          rw [zpow_sub, eq_inv_mul_iff_mul_eq, ← mul_assoc, hEq, mul_inv_cancel_right]) ▸
          H.mul_mem (H.inv_mem h₁.2) h₂.2
      have hk : k₁ = k₂ := by
        by_contra hNe; rcases lt_or_gt_of_ne hNe with hlt | hgt
        · exact hRel ⟨(k₂ - k₁).toNat, by omega, by
            rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), show a ^ (k₂ - k₁) = (a ^ (k₁ - k₂))⁻¹ by
              rw [← zpow_neg, neg_sub]]
            exact H.inv_mem hDiffH⟩
        · exact hRel ⟨(k₁ - k₂).toNat, by omega, by rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]; exact hDiffH⟩
      subst hk; rw [Subtype.ext (mul_right_cancel hEq)]
  rcases hExZeta with ⟨ζ, hWD⟩
  refine ⟨{ toFun := fun x => χ (hRep x).choose * ζ ^ (hRep x).choose_spec.choose
            map_one' := by
              have h0 : (hRep 1).choose.val * a ^ (hRep 1).choose_spec.choose = (1 : H).val * a ^ (0 : ℤ) := by
                rw [zpow_zero, mul_one]; exact (hRep 1).choose_spec.choose_spec
              rw [hWD h0, map_one, zpow_zero, mul_one]
            map_mul' := fun x y => by
              let hx := (hRep x).choose; let kx := (hRep x).choose_spec.choose
              let hy := (hRep y).choose; let ky := (hRep y).choose_spec.choose
              have hEq : (hRep (x * y)).choose.val * a ^ (hRep (x * y)).choose_spec.choose =
                  (hx * hy).val * a ^ (kx + ky) := by
                rw [(hRep (x * y)).choose_spec.choose_spec]
                change x.val * y.val = (hx.val * hy.val) * a ^ (kx + ky)
                rw [← (hRep x).choose_spec.choose_spec, ← (hRep y).choose_spec.choose_spec, zpow_add]; ac_rfl
              change χ _ * ζ ^ _ = (χ hx * ζ ^ kx) * (χ hy * ζ ^ ky)
              rw [hWD hEq, map_mul, zpow_add]; ac_rfl }, fun h =>
    (hWD (by rw [zpow_zero, mul_one]; exact (hRep ⟨h.val, Subgroup.mem_sup_left h.2⟩).choose_spec.choose_spec)).trans
      (by rw [zpow_zero, mul_one])⟩

private lemma monoidHom_extend_finset' {K G : Type*} [Field K] [IsAlgClosed K] [CommGroup G]
    (S : Finset G) : ∀ (H : Subgroup G) (χ : H →* Kˣ),
    ∃ χ' : (H ⊔ Subgroup.closure (S : Set G) : Subgroup G) →* Kˣ,
      ∀ h : H, χ' ⟨h.val, Subgroup.mem_sup_left h.2⟩ = χ h := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro H χ
    have hSub : (H ⊔ Subgroup.closure ((∅ : Finset G) : Set G)) = H := by simp [Subgroup.closure_empty]
    exact ⟨{ toFun := fun x => χ ⟨x.val, hSub.le x.2⟩, map_one' := χ.map_one,
             map_mul' := fun x y => χ.map_mul ⟨x.val, hSub.le x.2⟩ ⟨y.val, hSub.le y.2⟩ }, fun _ => rfl⟩
  | @insert a s _ ih =>
    intro H χ
    rcases monoidHom_extend_one' H χ a with ⟨χ₁, hχ₁⟩
    rcases ih (H ⊔ Subgroup.zpowers a) χ₁ with ⟨χ₂, hχ₂⟩
    have hEqSub : (H ⊔ Subgroup.closure ((insert a s : Finset G) : Set G)) =
        ((H ⊔ Subgroup.zpowers a) ⊔ Subgroup.closure (s : Set G)) := by
      apply le_antisymm
      · refine sup_le (le_sup_of_le_left le_sup_left) ((Subgroup.closure_le _).mpr fun x hx => ?_)
        rcases Set.mem_insert_iff.mp (Finset.coe_insert a s ▸ hx) with rfl | hxs
        · exact Subgroup.mem_sup_left (Subgroup.mem_sup_right (Subgroup.mem_zpowers x))
        · exact Subgroup.mem_sup_right (Subgroup.subset_closure hxs)
      · refine sup_le (sup_le le_sup_left (Subgroup.zpowers_le.mpr
          (Subgroup.mem_sup_right (Subgroup.subset_closure (by simp)))))
          ((Subgroup.closure_le _).mpr fun x hx => Subgroup.mem_sup_right (Subgroup.subset_closure (by simp [hx])))
    exact ⟨{ toFun := fun x => χ₂ ⟨x.val, hEqSub.le x.2⟩, map_one' := χ₂.map_one,
             map_mul' := fun x y => χ₂.map_mul ⟨x.val, hEqSub.le x.2⟩ ⟨y.val, hEqSub.le y.2⟩ },
      fun h => (hχ₂ ⟨h.val, Subgroup.mem_sup_left h.2⟩).trans (hχ₁ h)⟩

private lemma exists_monoidHom_sum_ne_zero' {K G : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] (S₀ : Finset G) :
    ∀ (n : ℕ) (T : Finset (Subgroup.closure (S₀ : Set G))), T.card = n →
      ∀ (c : Subgroup.closure (S₀ : Set G) → K), (∃ g₀ ∈ T, c g₀ ≠ 0) →
      ∃ χ : Subgroup.closure (S₀ : Set G) →* Kˣ, (∑ g ∈ T, c g * (χ g : K)) ≠ 0 := by
  classical
  intro n; induction n with
  | zero => intro T hcard _ ⟨g₀, hg₀, _⟩; rw [Finset.card_eq_zero.mp hcard] at hg₀; exact (Finset.notMem_empty g₀ hg₀).elim
  | succ n ih =>
    intro T hcard c ⟨g₀, hg₀, hc₀⟩
    by_contra hAll0; push Not at hAll0
    by_cases hOnly : T = {g₀}
    · have h1 := hAll0 1; rw [hOnly, Finset.sum_singleton] at h1
      simp only [MonoidHom.one_apply, Units.val_one, mul_one] at h1; exact hc₀ h1
    · have hEx1 : ∃ g₁ ∈ T, g₁ ≠ g₀ := by
        by_contra hNo; push Not at hNo
        exact hOnly (Finset.ext fun g => ⟨fun hg => Finset.mem_singleton.mpr (hNo g hg),
          fun h => Finset.mem_singleton.mp h ▸ hg₀⟩)
      rcases hEx1 with ⟨g₁, hg₁, hg₁Ne⟩
      have hdNe : g₀ * g₁⁻¹ ≠ 1 := fun h => hg₁Ne (mul_inv_eq_one.mp h).symm
      rcases exists_monoidHom_zpowers_ne_one' (K := K) (fun h => hdNe (Subtype.ext h)) with ⟨χa, hχa⟩
      rcases monoidHom_extend_finset' S₀ (Subgroup.zpowers (g₀ * g₁⁻¹).val) χa with ⟨χb, hχb⟩
      have hSup : Subgroup.closure (S₀ : Set G) ≤
          Subgroup.zpowers (g₀ * g₁⁻¹).val ⊔ Subgroup.closure (S₀ : Set G) := le_sup_right
      let χ₀ : Subgroup.closure (S₀ : Set G) →* Kˣ :=
        { toFun := fun x => χb ⟨x.val, hSup x.2⟩, map_one' := χb.map_one,
          map_mul' := fun x y => χb.map_mul ⟨x.val, hSup x.2⟩ ⟨y.val, hSup y.2⟩ }
      have hχ₀Ne : (χ₀ g₀ : K) ≠ (χ₀ g₁ : K) := fun hEq =>
        ((hχb ⟨(g₀ * g₁⁻¹).val, Subgroup.mem_zpowers _⟩).symm ▸ hχa) (Units.ext (by
          change (χ₀ (g₀ * g₁⁻¹) : K) = 1
          rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, hEq, mul_inv_cancel₀ (χ₀ g₁).ne_zero]))
      let c' : Subgroup.closure (S₀ : Set G) → K := fun g => c g * ((χ₀ g : K) - (χ₀ g₁ : K))
      rcases ih (T.erase g₁) (by have := Finset.card_erase_of_mem hg₁; omega) c'
        ⟨g₀, Finset.mem_erase.mpr ⟨hg₁Ne.symm, hg₀⟩, mul_ne_zero hc₀ (sub_ne_zero.mpr hχ₀Ne)⟩ with ⟨χ, hχNe⟩
      apply hχNe
      have hComb : (∑ g ∈ T, c g * ((χ₀ * χ) g : K)) - (χ₀ g₁ : K) * (∑ g ∈ T, c g * (χ g : K)) = 0 := by
        rw [hAll0 (χ₀ * χ), hAll0 χ, mul_zero, sub_zero]
      have hRew : (∑ g ∈ T, c g * ((χ₀ * χ) g : K)) - (χ₀ g₁ : K) * (∑ g ∈ T, c g * (χ g : K)) =
          ∑ g ∈ T, c' g * (χ g : K) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun g _ => by simp only [MonoidHom.mul_apply, Units.val_mul, c']; ring
      rw [hRew, ← Finset.add_sum_erase T (fun g => c' g * (χ g : K)) hg₁] at hComb
      simpa [c'] using hComb

/-! ### 3c. Compatible Prime-Root Phase Lifts -/

/-- Count of nonzero internal summands in `evalSubTNK inc T A O x` with product `g : Fˣ` and phase `a : ZMod p`. -/
noncomputable def phaseClassCount {F : Type} [Field F] {p : ℕ}
    {E L : Type} [DecidableEq L] {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, HNTensorK F Dom (inc e))
    (s : ∀ e : E, LegAssign Dom (inc e) → ZMod p)
    (A : Finset E) (O : Finset L) (x : LegAssign Dom O) (g : Fˣ) (a : ZMod p) : ℕ := by
  classical
  exact (Finset.univ.filter fun w : LegAssign Dom ((A.biUnion inc) \ O) =>
    (∏ e : A, T e.val (fun l =>
      if h : l.val ∈ O then x ⟨l.val, h⟩
      else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) = (g : F) ∧
    (∑ e : A, s e.val (fun l =>
      if h : l.val ∈ O then x ⟨l.val, h⟩
      else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) = a).card

/-- Signed integer count (world 1 minus world 2) of summands with product `g : Fˣ` and phase `a : ZMod p`. -/
noncomputable def phaseSignedCount {F : Type} [Field F] {p : ℕ}
    {E L : Type} [DecidableEq L] {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T₁ T₂ : ∀ e : E, HNTensorK F Dom (inc e))
    (s₁ s₂ : ∀ e : E, LegAssign Dom (inc e) → ZMod p)
    (A : Finset E) (O : Finset L) (x : LegAssign Dom O) (g : Fˣ) (a : ZMod p) : ℤ :=
  (phaseClassCount inc T₁ s₁ A O x g a : ℤ) - (phaseClassCount inc T₂ s₂ A O x g a : ℤ)

/-- Classwise balanced-phase hypothesis: in every observed entry and product class `g : Fˣ`, the
signed phase count is independent of `a : ZMod p`. -/
def ClasswisePhaseBalanced {F : Type} [Field F] {p : ℕ}
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (tw : HyperTNTwinK F inc Prem)
    (s₁ s₂ : ∀ e : E, LegAssign tw.Dom (inc e) → ZMod p) : Prop :=
  ∀ q ∈ Prem, ∀ (x : LegAssign tw.Dom q.2) (g : Fˣ) (a b : ZMod p),
    phaseSignedCount inc tw.T₁ tw.T₂ s₁ s₂ q.1 q.2 x g a =
    phaseSignedCount inc tw.T₁ tw.T₂ s₁ s₂ q.1 q.2 x g b

private noncomputable def phaseTwistTensor {F K : Type} [Field F] [Field K] {p : ℕ}
    {E L : Type} {Dom : L → Type} {inc : E → Finset L}
    {G₀ : Subgroup Fˣ} (T : ∀ e : E, HNTensorK F Dom (inc e))
    (hMem : ∀ e y (h : T e y ≠ 0), Units.mk0 (T e y) h ∈ G₀)
    (s : ∀ e : E, LegAssign Dom (inc e) → ZMod p)
    (χ : G₀ →* Kˣ) (ζ : K) (e : E) (y : LegAssign Dom (inc e)) : K := by
  classical
  exact if h : T e y = 0 then 0 else (χ ⟨Units.mk0 (T e y) h, hMem e y h⟩ : K) * ζ ^ (s e y).val

private lemma phaseTwistTensor_eq_zero_iff {F K : Type} [Field F] [Field K] {p : ℕ}
    {E L : Type} {Dom : L → Type} {inc : E → Finset L}
    {G₀ : Subgroup Fˣ} (T : ∀ e : E, HNTensorK F Dom (inc e))
    (hMem : ∀ e y (h : T e y ≠ 0), Units.mk0 (T e y) h ∈ G₀)
    (s : ∀ e : E, LegAssign Dom (inc e) → ZMod p)
    (χ : G₀ →* Kˣ) {ζ : K} (hζNe : ζ ≠ 0) (e : E) (y : LegAssign Dom (inc e)) :
    phaseTwistTensor T hMem s χ ζ e y = 0 ↔ T e y = 0 := by
  classical
  unfold phaseTwistTensor; by_cases h : T e y = 0
  · simp [h]
  · simp only [h, ↓reduceDIte, iff_false]; exact mul_ne_zero (χ _).ne_zero (pow_ne_zero _ hζNe)

private lemma evalSubTNK_phaseTwist_grouped {F K : Type} [Field F] [Field K]
    {p : ℕ} [hp : Fact p.Prime]
    {E L : Type} [DecidableEq L] {Dom : L → Type} [∀ l, Fintype (Dom l)] {inc : E → Finset L}
    {G₀ : Subgroup Fˣ} (T : ∀ e : E, HNTensorK F Dom (inc e))
    (hMem : ∀ e y (h : T e y ≠ 0), Units.mk0 (T e y) h ∈ G₀)
    (s : ∀ e : E, LegAssign Dom (inc e) → ZMod p)
    (A : Finset E) (O : Finset L) (x : LegAssign Dom O) :
    ∃ S : Finset G₀, ∀ Tset : Finset G₀, S ⊆ Tset →
      evalSubTNK inc T A O x =
        ∑ g ∈ Tset, (∑ a : ZMod p, (phaseClassCount inc T s A O x g.val a : F)) * (g.val : F) ∧
      ∀ (χ : G₀ →* Kˣ) {ζ : K}, ζ ^ p = 1 →
        evalSubTNK inc (phaseTwistTensor T hMem s χ ζ) A O x =
          ∑ g ∈ Tset, (∑ a : ZMod p, (phaseClassCount inc T s A O x g.val a : K) * ζ ^ a.val) * (χ g : K) := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let W := nonzeroSummands inc T A O x
  let patch (w : LegAssign Dom ((A.biUnion inc) \ O)) (e : A) : LegAssign Dom (inc e.val) :=
    fun l => if h : l.val ∈ O then x ⟨l.val, h⟩
      else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩
  let gOf (w : W) : G₀ :=
    ∏ e : A, ⟨Units.mk0 (T e.val (patch w.1 e))
      (fun h0 => (Finset.mem_filter.mp w.2).2 (Finset.prod_eq_zero (Finset.mem_univ e) h0)), hMem e.val _ _⟩
  let phOf (w : W) : ZMod p := ∑ e : A, s e.val (patch w.1 e)
  have hgOfF : ∀ w : W, ((gOf w).val : F) = ∏ e : A, T e.val (patch w.1 e) := fun w => by
    change ((Units.coeHom F).comp G₀.subtype) (gOf w) = _; dsimp only [gOf]; rw [map_prod]; rfl
  have hProdK : ∀ (χ : G₀ →* Kˣ) {ζ : K} (_ : ζ ^ p = 1) (w : W),
      (∏ e : A, phaseTwistTensor T hMem s χ ζ e.val (patch w.1 e)) = ζ ^ (phOf w).val * (χ (gOf w) : K) := by
    intro χ ζ hPow w
    have hEach : ∀ e : A, T e.val (patch w.1 e) ≠ 0 :=
      fun e h0 => (Finset.mem_filter.mp w.2).2 (Finset.prod_eq_zero (Finset.mem_univ e) h0)
    have h1 : (∏ e : A, phaseTwistTensor T hMem s χ ζ e.val (patch w.1 e)) =
        (∏ e : A, (χ ⟨Units.mk0 (T e.val (patch w.1 e)) (hEach e), hMem e.val _ (hEach e)⟩ : K)) *
        (∏ e : A, ζ ^ (s e.val (patch w.1 e)).val) := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun e _ => by unfold phaseTwistTensor; simp [hEach e]
    have hChi : (∏ e : A, (χ ⟨Units.mk0 (T e.val (patch w.1 e)) (hEach e), hMem e.val _ (hEach e)⟩ : K)) =
        (χ (gOf w) : K) := by
      change _ = (Units.coeHom K) (χ (gOf w)); dsimp only [gOf]; rw [map_prod, map_prod]; rfl
    have hZeta : (∏ e : A, ζ ^ (s e.val (patch w.1 e)).val) = ζ ^ (phOf w).val := by
      rw [Finset.prod_pow_eq_pow_sum]
      have hCast : (((∑ e : A, (s e.val (patch w.1 e)).val) : ℕ) : ZMod p) = phOf w := by
        rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun _ _ => ZMod.natCast_zmod_val _
      rw [← Nat.div_add_mod (∑ e : A, (s e.val (patch w.1 e)).val) p, pow_add, pow_mul, hPow, one_pow, one_mul,
        ← ZMod.val_natCast p, hCast]
    rw [h1, hChi, hZeta, mul_comm]
  have hCardFiber : ∀ (g : G₀) (a : ZMod p),
      (W.attach.filter (fun w => gOf w = g ∧ phOf w = a)).card = phaseClassCount inc T s A O x g.val a := fun g a => by
    unfold phaseClassCount
    refine Finset.card_bij (fun w _ => w.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro w hw; have hga := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w.1, by rw [← hgOfF w, hga.1], hga.2⟩
    · intro w hw; have hwP := (Finset.mem_filter.mp hw).2
      have hwW : w ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwP.1.symm ▸ g.val.ne_zero⟩
      exact ⟨⟨w, hwW⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
        Subtype.ext (Units.ext (by rw [hgOfF]; exact hwP.1)), hwP.2⟩, rfl⟩
  refine ⟨W.attach.image gOf, fun Tset hSub => ⟨?_, fun χ ζ hPow => ?_⟩⟩
  · unfold evalSubTNK; rw [← Finset.sum_filter_ne_zero]
    change (∑ w ∈ W, _) = _
    rw [← Finset.sum_attach W, Finset.sum_congr rfl (fun w _ => (hgOfF w).symm),
      ← Finset.sum_fiberwise_of_maps_to (g := gOf) (t := Tset) (fun w hw => hSub (Finset.mem_image_of_mem gOf hw))]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := phOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hEqF : ((W.attach.filter (fun w => gOf w = g)).filter (fun w => phOf w = a)) =
        W.attach.filter (fun w => gOf w = g ∧ phOf w = a) := by ext w; simp
    rw [hEqF, Finset.sum_congr rfl (fun w hw => by rw [(Finset.mem_filter.mp hw).2.1]),
      Finset.sum_const, nsmul_eq_mul, hCardFiber g a]
  · have hζNe : ζ ≠ 0 := fun h0 => one_ne_zero (by rw [← hPow, h0, zero_pow hp.out.ne_zero])
    unfold evalSubTNK; rw [← Finset.sum_filter_ne_zero]
    have hFilt : (Finset.univ.filter fun w => (∏ e : A, phaseTwistTensor T hMem s χ ζ e.val (patch w e)) ≠ 0) = W := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, W, nonzeroSummands, ne_eq,
        Finset.prod_eq_zero_iff, phaseTwistTensor_eq_zero_iff T hMem s χ hζNe]; rfl
    rw [hFilt, ← Finset.sum_attach W, Finset.sum_congr rfl (fun w _ => hProdK χ hPow w),
      ← Finset.sum_fiberwise_of_maps_to (g := gOf) (t := Tset) (fun w hw => hSub (Finset.mem_image_of_mem gOf hw))]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := phOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hEqF : ((W.attach.filter (fun w => gOf w = g)).filter (fun w => phOf w = a)) =
        W.attach.filter (fun w => gOf w = g ∧ phOf w = a) := by ext w; simp
    rw [hEqF, Finset.sum_congr rfl (fun w hw => by have hga := (Finset.mem_filter.mp hw).2; rw [hga.1, hga.2]),
      Finset.sum_const, nsmul_eq_mul, hCardFiber g a, mul_assoc]

private lemma evalSubTNK_phaseTwist_sub {F K : Type} [Field F] [Field K] {p : ℕ} [Fact p.Prime]
    {E L : Type} [DecidableEq L] {Dom : L → Type} [∀ l, Fintype (Dom l)] {inc : E → Finset L}
    {G₀ : Subgroup Fˣ} (T₁ T₂ : ∀ e : E, HNTensorK F Dom (inc e))
    (hM₁ : ∀ e y (h : T₁ e y ≠ 0), Units.mk0 (T₁ e y) h ∈ G₀)
    (hM₂ : ∀ e y (h : T₂ e y ≠ 0), Units.mk0 (T₂ e y) h ∈ G₀)
    (s₁ s₂ : ∀ e : E, LegAssign Dom (inc e) → ZMod p) (A : Finset E) (O : Finset L) (x : LegAssign Dom O) :
    ∃ S : Finset G₀, ∀ Tset : Finset G₀, S ⊆ Tset →
      evalSubTNK inc T₁ A O x - evalSubTNK inc T₂ A O x =
        ∑ g ∈ Tset, ((∑ a : ZMod p, phaseSignedCount inc T₁ T₂ s₁ s₂ A O x g.val a : ℤ) : F) * (g.val : F) ∧
      ∀ (χ : G₀ →* Kˣ) {ζ : K}, ζ ^ p = 1 →
        evalSubTNK inc (phaseTwistTensor T₁ hM₁ s₁ χ ζ) A O x -
        evalSubTNK inc (phaseTwistTensor T₂ hM₂ s₂ χ ζ) A O x =
          ∑ g ∈ Tset, (∑ a : ZMod p, (phaseSignedCount inc T₁ T₂ s₁ s₂ A O x g.val a : K) * ζ ^ a.val) * (χ g : K) := by
  classical
  rcases evalSubTNK_phaseTwist_grouped (K := K) T₁ hM₁ s₁ A O x with ⟨S₁, hG₁⟩
  rcases evalSubTNK_phaseTwist_grouped (K := K) T₂ hM₂ s₂ A O x with ⟨S₂, hG₂⟩
  refine ⟨S₁ ∪ S₂, fun Tset hSub => ⟨?_, fun χ ζ hPow => ?_⟩⟩
  · rw [(hG₁ Tset (Finset.subset_union_left.trans hSub)).1,
        (hG₂ Tset (Finset.subset_union_right.trans hSub)).1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← sub_mul, ← Finset.sum_sub_distrib, Int.cast_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ => by simp [phaseSignedCount]
  · rw [(hG₁ Tset (Finset.subset_union_left.trans hSub)).2 χ hPow,
        (hG₂ Tset (Finset.subset_union_right.trans hSub)).2 χ hPow, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← sub_mul, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ => by simp [phaseSignedCount, sub_mul]

/-- **HEADLINE THEOREM 3A (`primeRootPhase_charP_lift`):**
For any twin `tw : HyperTNTwinK F inc Prem` over char-`p` field `F` and any algebraically closed
char-0 field `K`, if `ZMod p`-phases `(s₁, s₂)` satisfy `ClasswisePhaseBalanced`, then `tw` lifts
to a SAME-WIDTH, SAME-SUPPORT separating twin `(T'₁, T'₂)` over `K`. -/
theorem primeRootPhase_charP_lift
    {F K : Type} [Field F] {p : ℕ} [hp : Fact p.Prime] [CharP F p]
    [Field K] [CharZero K] [IsAlgClosed K]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (tw : HyperTNTwinK F inc Prem)
    (s₁ s₂ : ∀ e : E, LegAssign tw.Dom (inc e) → ZMod p)
    (hBal : ClasswisePhaseBalanced tw s₁ s₂) :
    ∃ (T'₁ T'₂ : ∀ e : E, HNTensorK K tw.Dom (inc e)),
      (∀ e y, T'₁ e y = 0 ↔ tw.T₁ e y = 0) ∧
      (∀ e y, T'₂ e y = 0 ↔ tw.T₂ e y = 0) ∧
      (∀ q ∈ Prem, evalSubTNK inc T'₁ q.1 q.2 = evalSubTNK inc T'₂ q.1 q.2) ∧
      evalFullTNK inc T'₁ ∅ ≠ evalFullTNK inc T'₂ ∅ := by
  classical
  obtain ⟨ζu, hζPowU, hζNe1U⟩ := exists_nontrivial_root_of_unity' (K := K) hp.out.two_le
  let ζ : K := ζu.val
  have hζPow : ζ ^ p = 1 := by simpa [ζ] using congrArg Units.val hζPowU
  have hζNe1 : ζ ≠ 1 := fun h => hζNe1U (Units.ext h)
  let entriesOf (T : ∀ e : E, HNTensorK F tw.Dom (inc e)) : Finset Fˣ :=
    Finset.univ.biUnion fun e : E =>
      (Finset.univ.filter (fun y : LegAssign tw.Dom (inc e) => T e y ≠ 0)).attach.image
        fun y => Units.mk0 (T e y.1) (by exact (Finset.mem_filter.mp y.2).2)
  let S₀ : Finset Fˣ := entriesOf tw.T₁ ∪ entriesOf tw.T₂
  let G₀ := Subgroup.closure (S₀ : Set Fˣ)
  have hMem₁ : ∀ e y (h : tw.T₁ e y ≠ 0), Units.mk0 (tw.T₁ e y) h ∈ G₀ := fun e y h =>
    Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, Finset.mem_image.mpr
        ⟨⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩⟩, Finset.mem_attach _ _, rfl⟩⟩)))
  have hMem₂ : ∀ e y (h : tw.T₂ e y ≠ 0), Units.mk0 (tw.T₂ e y) h ∈ G₀ := fun e y h =>
    Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, Finset.mem_image.mpr
        ⟨⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩⟩, Finset.mem_attach _ _, rfl⟩⟩)))
  rcases evalSubTNK_phaseTwist_sub (K := K) tw.T₁ tw.T₂ hMem₁ hMem₂ s₁ s₂ Finset.univ ∅ emptyLegAssign with
    ⟨Tset, hFullSub⟩
  have hDiffFNe : (∑ g ∈ Tset, ((∑ a : ZMod p,
      phaseSignedCount inc tw.T₁ tw.T₂ s₁ s₂ Finset.univ ∅ emptyLegAssign g.val a : ℤ) : F) * (g.val : F)) ≠ 0 := by
    rw [← (hFullSub Tset (Finset.Subset.refl Tset)).1]
    exact sub_ne_zero.mpr ((evalFullTNK_ne_iff_empty' inc tw.T₁ tw.T₂).mp tw.fullNeq)
  obtain ⟨g₀, hg₀Mem, hg₀Nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hDiffFNe
  let coeffK (g : G₀) : K := ∑ a : ZMod p,
    (phaseSignedCount inc tw.T₁ tw.T₂ s₁ s₂ Finset.univ ∅ emptyLegAssign g.val a : K) * ζ ^ a.val
  rcases exists_monoidHom_sum_ne_zero' (K := K) S₀ Tset.card Tset rfl coeffK
      ⟨g₀, hg₀Mem, primeRoot_intSum_ne_zero_of_charP hζPow hζNe1 _ (fun h0 => hg₀Nz (by rw [h0, zero_mul]))⟩ with
    ⟨χ, hχNe⟩
  refine ⟨phaseTwistTensor tw.T₁ hMem₁ s₁ χ ζ, phaseTwistTensor tw.T₂ hMem₂ s₂ χ ζ,
    phaseTwistTensor_eq_zero_iff tw.T₁ hMem₁ s₁ χ ζu.ne_zero,
    phaseTwistTensor_eq_zero_iff tw.T₂ hMem₂ s₂ χ ζu.ne_zero, ?_, ?_⟩
  · intro q hq; funext x
    rcases evalSubTNK_phaseTwist_sub (K := K) tw.T₁ tw.T₂ hMem₁ hMem₂ s₁ s₂ q.1 q.2 x with ⟨S, hSub⟩
    apply sub_eq_zero.mp
    rw [(hSub S (Finset.Subset.refl S)).2 χ hζPow]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [(primeRoot_intSum_eq_zero_iff hζPow hζNe1 _).mpr (hBal q hq x g.val), zero_mul]
  · rw [evalFullTNK_ne_iff_empty']; intro hEq; apply hχNe
    rw [← (hFullSub Tset (Finset.Subset.refl Tset)).2 χ hζPow]
    change evalFullTNK inc _ ∅ emptyLegAssign - evalFullTNK inc _ ∅ emptyLegAssign = 0
    rw [hEq, sub_self]

open Classical in
/-- **Binary Prime-Root Phase Exact Iff (`primeRootPhase_binary_iff`):**
For a `{0, 1}`-valued twin over char-`p` field `F` and ANY primitive `p`-th root `ζ : K`
(`ζ ^ p = 1`, `ζ ≠ 1`) in ANY char-0 field `K`, the `{0, ζ^a}`-tensors match on all premises
**IF AND ONLY IF** `ClasswisePhaseBalanced` holds; moreover, the full target gap ALWAYS survives. -/
theorem primeRootPhase_binary_iff
    {F K : Type} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    [Field K] [CharZero K] {ζ : K} (hζPow : ζ ^ p = 1) (hζNe1 : ζ ≠ 1)
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (tw : HyperTNTwinK F inc Prem)
    (hBin₁ : ∀ e y, tw.T₁ e y = 0 ∨ tw.T₁ e y = 1)
    (hBin₂ : ∀ e y, tw.T₂ e y = 0 ∨ tw.T₂ e y = 1)
    (s₁ s₂ : ∀ e : E, LegAssign tw.Dom (inc e) → ZMod p) :
    let T'₁ : ∀ e : E, HNTensorK K tw.Dom (inc e) := fun e y => if tw.T₁ e y = 0 then 0 else ζ ^ (s₁ e y).val
    let T'₂ : ∀ e : E, HNTensorK K tw.Dom (inc e) := fun e y => if tw.T₂ e y = 0 then 0 else ζ ^ (s₂ e y).val
    ((∀ q ∈ Prem, evalSubTNK inc T'₁ q.1 q.2 = evalSubTNK inc T'₂ q.1 q.2) ↔
      ClasswisePhaseBalanced tw s₁ s₂) ∧
    evalFullTNK inc T'₁ ∅ ≠ evalFullTNK inc T'₂ ∅ := by
  let G₁ : Subgroup Fˣ := ⊥
  have hM₁ : ∀ e y (h : tw.T₁ e y ≠ 0), Units.mk0 (tw.T₁ e y) h ∈ G₁ := fun e y h =>
    Subgroup.mem_bot.mpr (Units.ext ((hBin₁ e y).resolve_left h))
  have hM₂ : ∀ e y (h : tw.T₂ e y ≠ 0), Units.mk0 (tw.T₂ e y) h ∈ G₁ := fun e y h =>
    Subgroup.mem_bot.mpr (Units.ext ((hBin₂ e y).resolve_left h))
  have hEqT₁ : (fun e y => if tw.T₁ e y = 0 then (0 : K) else ζ ^ (s₁ e y).val) =
      phaseTwistTensor tw.T₁ hM₁ s₁ (1 : G₁ →* Kˣ) ζ := by funext e y; unfold phaseTwistTensor; split_ifs <;> simp
  have hEqT₂ : (fun e y => if tw.T₂ e y = 0 then (0 : K) else ζ ^ (s₂ e y).val) =
      phaseTwistTensor tw.T₂ hM₂ s₂ (1 : G₁ →* Kˣ) ζ := by funext e y; unfold phaseTwistTensor; split_ifs <;> simp
  have hSing : ∀ S : Finset G₁, S ⊆ ({1} : Finset G₁) := fun _ g _ =>
    Finset.mem_singleton.mpr (Subtype.ext (Subgroup.mem_bot.mp g.2))
  have hZeroOffOne : ∀ (T : ∀ e : E, HNTensorK F tw.Dom (inc e)) (_ : ∀ e y, T e y = 0 ∨ T e y = 1)
      (s : ∀ e : E, LegAssign tw.Dom (inc e) → ZMod p) (A : Finset E) (O : Finset L)
      (x : LegAssign tw.Dom O) (g : Fˣ) (_ : g ≠ 1) (a : ZMod p),
      phaseClassCount inc T s A O x g a = 0 := by
    intro T hBin s A O x g hgNe a; unfold phaseClassCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro w _ ⟨hProd, _⟩
    by_cases hEx : ∃ e : A, T e.val (fun l =>
        if h : l.val ∈ O then x ⟨l.val, h⟩
        else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) = 0
    · rcases hEx with ⟨e, he⟩; exact g.ne_zero (hProd.symm.trans (Finset.prod_eq_zero (Finset.mem_univ e) he))
    · push Not at hEx
      exact hgNe (Units.ext (hProd.symm.trans (Finset.prod_eq_one fun e _ => (hBin e.val _).resolve_left (hEx e))))
  dsimp only; rw [hEqT₁, hEqT₂]
  constructor
  · constructor
    · intro hPrem q hq x g a b
      by_cases hg : g = 1
      · subst hg
        rcases evalSubTNK_phaseTwist_sub (K := K) tw.T₁ tw.T₂ hM₁ hM₂ s₁ s₂ q.1 q.2 x with ⟨S, hSub⟩
        have h0 := (hSub {1} (hSing S)).2 1 hζPow
        rw [congrFun (hPrem q hq) x, sub_self, Finset.sum_singleton] at h0
        simp only [MonoidHom.one_apply, Units.val_one, mul_one] at h0
        exact (primeRoot_intSum_eq_zero_iff hζPow hζNe1 _).mp h0.symm a b
      · simp [phaseSignedCount, hZeroOffOne tw.T₁ hBin₁ s₁ q.1 q.2 x g hg,
              hZeroOffOne tw.T₂ hBin₂ s₂ q.1 q.2 x g hg]
    · intro hBal q hq; funext x
      rcases evalSubTNK_phaseTwist_sub (K := K) tw.T₁ tw.T₂ hM₁ hM₂ s₁ s₂ q.1 q.2 x with ⟨S, hSub⟩
      apply sub_eq_zero.mp; rw [(hSub {1} (hSing S)).2 1 hζPow, Finset.sum_singleton]
      simp only [MonoidHom.one_apply, Units.val_one, mul_one]
      exact (primeRoot_intSum_eq_zero_iff hζPow hζNe1 _).mpr (hBal q hq x 1)
  · rw [evalFullTNK_ne_iff_empty']; intro hEqFull
    rcases evalSubTNK_phaseTwist_sub (K := K) tw.T₁ tw.T₂ hM₁ hM₂ s₁ s₂ Finset.univ ∅ emptyLegAssign with ⟨S, hSub⟩
    have hK0 := (hSub {1} (hSing S)).2 1 hζPow
    unfold evalFullTNK at hEqFull; rw [hEqFull, sub_self, Finset.sum_singleton] at hK0
    simp only [MonoidHom.one_apply, Units.val_one, mul_one] at hK0
    have hF := (hSub {1} (hSing S)).1
    rw [Finset.sum_singleton] at hF
    simp only [OneMemClass.coe_one, Units.val_one, mul_one] at hF
    exact primeRoot_intSum_ne_zero_of_charP hζPow hζNe1 _
      (hF ▸ sub_ne_zero.mpr ((evalFullTNK_ne_iff_empty' inc tw.T₁ tw.T₂).mp tw.fullNeq)) hK0.symm

/-! ### 3d. Constant-Weight Finite `p`-Group Coset Non-Separation -/

/-- A subset of a group `G` is either empty or a left coset `g * H` of a subgroup `H ≤ G`. -/
def IsLeftCosetOrEmpty {G : Type*} [Group G] (S : Set G) : Prop :=
  S = ∅ ∨ ∃ (g : G) (H : Subgroup G), S = (fun h => g * h) '' (H : Set G)

/-- Constant-weight left-coset tensor family over group-valued wire domains. -/
def ConstWeightCosetTensor {F : Type} [Field F] {E L : Type}
    {Dom : L → Type} [∀ l, Group (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, HNTensorK F Dom (inc e)) : Prop :=
  (∀ e : E, IsLeftCosetOrEmpty { y : LegAssign Dom (inc e) | T e y ≠ 0 }) ∧
  (∀ e : E, ∃ c : F, ∀ y : LegAssign Dom (inc e), T e y ≠ 0 → T e y = c)

/-- **Exterior-Closure Nonvanishing (`premise_nonzero_of_full_ne_zero`):**
If `(A, O)` is boundary-closed, every open leg domain in `O` is nonempty, and the full contraction
is nonzero, then `evalSubTNK inc T A O` cannot vanish identically. -/
theorem premise_nonzero_of_full_ne_zero {F : Type} [Field F] {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, HNTensorK F Dom (inc e))
    {A : Finset E} {O : Finset L} (hBnd : IsBoundaryClosedAny inc A O)
    (hDomNE : ∀ l ∈ O, Nonempty (Dom l))
    (hFull : evalFullTNK inc T ∅ emptyLegAssign ≠ 0) :
    ∃ x : LegAssign Dom O, evalSubTNK inc T A O x ≠ 0 := by
  classical
  by_contra hAll0; push Not at hAll0; apply hFull
  let U : Finset L := (Finset.univ : Finset E).biUnion inc
  let W_in : Finset L := (A.biUnion inc) \ O
  let W_out : Finset L := U \ W_in
  have hSubIn : W_in ⊆ U := fun l hl => by
    rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hl).1 with ⟨e, _, hle⟩
    exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, hle⟩
  let splitEquiv : LegAssign Dom (U \ ∅) ≃ (LegAssign Dom W_out × LegAssign Dom W_in) :=
    { toFun := fun w =>
        (fun l => w ⟨l.val, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp l.2).1, Finset.notMem_empty _⟩⟩,
         fun l => w ⟨l.val, Finset.mem_sdiff.mpr ⟨hSubIn l.2, Finset.notMem_empty _⟩⟩)
      invFun := fun p l =>
        if h : l.val ∈ W_in then p.2 ⟨l.val, h⟩
        else p.1 ⟨l.val, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp l.2).1, h⟩⟩
      left_inv := fun w => funext fun l => by dsimp only; split_ifs <;> rfl
      right_inv := fun p => Prod.ext
        (funext fun l => by simp [(Finset.mem_sdiff.mp l.2).2])
        (funext fun l => by simp [l.2]) }
  unfold evalFullTNK evalSubTNK
  rw [← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun wOut _ => ?_
  let x : LegAssign Dom O := fun l =>
    if hl : l.val ∈ U then
      wOut ⟨l.val, Finset.mem_sdiff.mpr ⟨hl, fun hIn => (Finset.mem_sdiff.mp hIn).2 l.2⟩⟩
    else (hDomNE l.val l.2).some
  let extProd : F := ∏ e : (Finset.univ \ A : Finset E),
    T e.val (fun l => wOut ⟨l.val, Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨e.val, Finset.mem_univ e.val, l.2⟩,
       fun hIn => (Finset.mem_sdiff.mp e.2).2 (hBnd l.val hIn e.val l.2)⟩⟩)
  have hFactor : ∀ wIn : LegAssign Dom W_in,
      (∏ e : (Finset.univ : Finset E), T e.val (fun l =>
        if h : l.val ∈ (∅ : Finset L) then emptyLegAssign ⟨l.val, h⟩
        else splitEquiv.symm (wOut, wIn)
          ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
      extProd * ∏ e : A, T e.val (fun l =>
        if h : l.val ∈ O then x ⟨l.val, h⟩
        else wIn ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) := by
    intro wIn
    let g : E → F := fun e => T e (fun l =>
      splitEquiv.symm (wOut, wIn)
        ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, l.2⟩, Finset.notMem_empty _⟩⟩)
    have hL : (∏ e : (Finset.univ : Finset E), T e.val (fun l =>
        if h : l.val ∈ (∅ : Finset L) then emptyLegAssign ⟨l.val, h⟩
        else splitEquiv.symm (wOut, wIn)
          ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
        ∏ e ∈ (Finset.univ : Finset E), g e := by
      rw [← Finset.prod_coe_sort (Finset.univ : Finset E) g]
      exact Finset.prod_congr rfl fun e _ => by simp [g]
    rw [hL, ← Finset.sdiff_union_of_subset (Finset.subset_univ A),
      Finset.prod_union disjoint_sdiff_self_left]
    congr 1
    · rw [← Finset.prod_coe_sort (Finset.univ \ A)]
      refine Finset.prod_congr rfl fun e _ => ?_; dsimp only [g]; congr 1; funext l
      have hNotIn : l.val ∉ W_in := fun hIn => (Finset.mem_sdiff.mp e.2).2 (hBnd l.val hIn e.val l.2)
      simp [splitEquiv, hNotIn]
    · rw [← Finset.prod_coe_sort A]
      refine Finset.prod_congr rfl fun e _ => ?_; dsimp only [g]; congr 1; funext l
      by_cases hO : l.val ∈ O
      · have hNotIn : l.val ∉ W_in := fun hIn => (Finset.mem_sdiff.mp hIn).2 hO
        have hlU : l.val ∈ U := Finset.mem_biUnion.mpr ⟨e.val, Finset.mem_univ e.val, l.2⟩
        simp [splitEquiv, hNotIn, x, hO, hlU]
      · have hIn : l.val ∈ W_in := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, hO⟩
        simp [splitEquiv, hIn, hO]
  simp_rw [hFactor, ← Finset.mul_sum]
  change extProd * evalSubTNK inc T A O x = 0; rw [hAll0 x, mul_zero]

/-- **Coset Fiber Cardinality (`cosetFiber_card_eq_subgroup`):**
For a left-coset tensor family over finite groups `Dom l`, every nonempty `nonzeroSummands inc T A O x`
has the SAME cardinality `Nat.card Ksub` (independent of `x`), dividing `Fintype.card (LegAssign Dom W_in)`. -/
theorem cosetFiber_card_eq_subgroup {F : Type} [Field F] {E L : Type}
    [DecidableEq L] {Dom : L → Type} [∀ l, Group (Dom l)] [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, HNTensorK F Dom (inc e))
    (hCoset : ∀ e : E, IsLeftCosetOrEmpty { y : LegAssign Dom (inc e) | T e y ≠ 0 })
    (A : Finset E) (O : Finset L) :
    ∃ Ksub : Subgroup (LegAssign Dom ((A.biUnion inc) \ O)),
      Nat.card Ksub ∣ Fintype.card (LegAssign Dom ((A.biUnion inc) \ O)) ∧
      ∀ x : LegAssign Dom O, (nonzeroSummands inc T A O x).Nonempty →
        (nonzeroSummands inc T A O x).card = Nat.card Ksub := by
  classical
  let W_in := (A.biUnion inc) \ O
  let φ (e : A) : LegAssign Dom W_in →* LegAssign Dom (inc e.val) :=
    { toFun := fun v l => if h : l.val ∈ O then 1
        else v ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩
      map_one' := funext fun l => by split_ifs <;> rfl
      map_mul' := fun _ _ => funext fun l => by dsimp only [Pi.mul_apply]; split_ifs; exact (mul_one (1 : Dom l.val)).symm; rfl }
  let H_e (e : A) : Subgroup (LegAssign Dom (inc e.val)) :=
    if h : ∃ (g : LegAssign Dom (inc e.val)) (H : Subgroup (LegAssign Dom (inc e.val))),
        { y | T e.val y ≠ 0 } = (fun u => g * u) '' (H : Set _)
    then h.choose_spec.choose else ⊥
  let Ksub : Subgroup (LegAssign Dom W_in) := ⨅ e : A, (H_e e).comap (φ e)
  refine ⟨Ksub, by rw [← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card Ksub, ?_⟩
  intro x ⟨w₀, hw₀⟩
  let patch (w : LegAssign Dom W_in) (e : A) : LegAssign Dom (inc e.val) :=
    fun l => if h : l.val ∈ O then x ⟨l.val, h⟩
      else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩
  have hPatchMul : ∀ (w : LegAssign Dom W_in) (e : A),
      patch w e = patch w₀ e * φ e (w₀⁻¹ * w) := fun w e => funext fun l => by
    change patch w e l = patch w₀ e l * (φ e) (w₀⁻¹ * w) l
    by_cases hO : l.val ∈ O <;> simp [patch, φ, hO]
  have hEach₀ : ∀ e : A, T e.val (patch w₀ e) ≠ 0 :=
    fun e h0 => (Finset.mem_filter.mp hw₀).2 (Finset.prod_eq_zero (Finset.mem_univ e) h0)
  have hMemIff : ∀ w : LegAssign Dom W_in, w ∈ nonzeroSummands inc T A O x ↔ w₀⁻¹ * w ∈ Ksub := by
    intro w
    simp only [nonzeroSummands, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      Finset.prod_eq_zero_iff, not_exists, Ksub, Subgroup.mem_iInf, Subgroup.mem_comap]
    refine forall_congr' fun e => ?_
    have hEx : ∃ (g : LegAssign Dom (inc e.val)) (H : Subgroup (LegAssign Dom (inc e.val))),
        { y | T e.val y ≠ 0 } = (fun u => g * u) '' (H : Set _) := by
      rcases hCoset e.val with hEmp | hC
      · exfalso; have hm : patch w₀ e ∈ ({ y | T e.val y ≠ 0 } : Set _) := hEach₀ e; rw [hEmp] at hm; exact hm
      · exact hC
    have hHeEq : H_e e = hEx.choose_spec.choose := by simp only [H_e, hEx, ↓reduceDIte]
    rw [hHeEq]
    let g_e := hEx.choose; let H := hEx.choose_spec.choose; have hSet := hEx.choose_spec.choose_spec
    rcases (hSet ▸ hEach₀ e : patch w₀ e ∈ (fun u => g_e * u) '' (H : Set _)) with ⟨a₀, ha₀, hg₀⟩
    have hg₀' : g_e * a₀ = patch w₀ e := hg₀
    constructor
    · intro hNz
      rcases (hSet ▸ hNz : patch w e ∈ (fun u => g_e * u) '' (H : Set _)) with ⟨a₁, ha₁, hg₁⟩
      have hg₁' : g_e * a₁ = patch w e := hg₁
      have hShift : φ e (w₀⁻¹ * w) = a₀⁻¹ * a₁ :=
        eq_inv_mul_iff_mul_eq.mpr (mul_left_cancel (a := g_e) (by rw [← mul_assoc, hg₀', ← hPatchMul w e, hg₁']))
      rw [hShift]; exact H.mul_mem (H.inv_mem ha₀) ha₁
    · intro hInH
      have hMemW : patch w e ∈ ({ y | T e.val y ≠ 0 } : Set _) := by
        rw [hSet]
        exact ⟨a₀ * φ e (w₀⁻¹ * w), H.mul_mem ha₀ hInH, by
          change g_e * (a₀ * φ e (w₀⁻¹ * w)) = patch w e; rw [← mul_assoc, hg₀', ← hPatchMul w e]⟩
      exact hMemW
  let bij : { w : LegAssign Dom W_in // w ∈ nonzeroSummands inc T A O x } ≃ Ksub :=
    ⟨fun w => ⟨w₀⁻¹ * w.1, (hMemIff w.1).mp w.2⟩,
     fun k => ⟨w₀ * k.1, (hMemIff (w₀ * k.1)).mpr (by simp [k.2])⟩,
     fun w => Subtype.ext (by simp), fun k => Subtype.ext (by simp)⟩
  rw [← Fintype.card_coe, Fintype.card_congr bij, Nat.card_eq_fintype_card]

/-- **Unambiguity of Constant-Weight Finite `p`-Group Coset Twins (`constWeightPGroupCoset_unambiguous`):** -/
theorem constWeightPGroupCoset_unambiguous
    {F : Type} [Field F] {p : ℕ} [hp : Fact p.Prime] [CharP F p]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (tw : HyperTNTwinK F inc Prem)
    [∀ l, Group (tw.Dom l)] (hPGroup : ∀ l, IsPGroup p (tw.Dom l))
    (hBnd : ∀ q ∈ Prem, IsBoundaryClosedAny inc q.1 q.2)
    (hCW₁ : ConstWeightCosetTensor inc tw.T₁) (hCW₂ : ConstWeightCosetTensor inc tw.T₂) :
    UnambiguousPremises inc Prem tw.T₁ ∧ UnambiguousPremises inc Prem tw.T₂ := by
  classical
  have hPremNonzero : ∀ q ∈ Prem, ∃ x₀ : LegAssign tw.Dom q.2,
      evalSubTNK inc tw.T₁ q.1 q.2 x₀ ≠ 0 ∧ evalSubTNK inc tw.T₂ q.1 q.2 x₀ ≠ 0 := by
    have hOneNz : evalFullTNK inc tw.T₁ ∅ emptyLegAssign ≠ 0 ∨
        evalFullTNK inc tw.T₂ ∅ emptyLegAssign ≠ 0 := by
      by_contra hBoth0; push Not at hBoth0
      exact (evalFullTNK_ne_iff_empty' inc tw.T₁ tw.T₂).mp tw.fullNeq (hBoth0.1.trans hBoth0.2.symm)
    intro q hq; rcases hOneNz with h1 | h2
    · obtain ⟨x₀, hx₀⟩ := premise_nonzero_of_full_ne_zero inc tw.T₁ (hBnd q hq) (fun _ _ => ⟨1⟩) h1
      exact ⟨x₀, hx₀, by rw [← congrFun (tw.premEq q hq) x₀]; exact hx₀⟩
    · obtain ⟨x₀, hx₀⟩ := premise_nonzero_of_full_ne_zero inc tw.T₂ (hBnd q hq) (fun _ _ => ⟨1⟩) h2
      exact ⟨x₀, by rw [congrFun (tw.premEq q hq) x₀]; exact hx₀, hx₀⟩
  have hCardPowP : ∀ S : Finset L, ∃ k : ℕ, Fintype.card (LegAssign tw.Dom S) = p ^ k := fun S => by
    have hEach : ∀ l : S, ∃ k : ℕ, Fintype.card (tw.Dom l.val) = p ^ k := fun l => by
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hPGroup l.val)
      exact ⟨k, by rw [← Nat.card_eq_fintype_card, hk]⟩
    choose k hk using hEach
    exact ⟨∑ l : S, k l, by rw [Fintype.card_pi, ← Finset.prod_pow_eq_pow_sum]; exact Finset.prod_congr rfl fun l _ => hk l⟩
  have hOneWorld : ∀ (T : ∀ e : E, HNTensorK F tw.Dom (inc e)), ConstWeightCosetTensor inc T →
      (∀ q ∈ Prem, ∃ x₀ : LegAssign tw.Dom q.2, evalSubTNK inc T q.1 q.2 x₀ ≠ 0) →
      UnambiguousPremises inc Prem T := by
    intro T hCW hNz q hq x
    by_cases hNE : (nonzeroSummands inc T q.1 q.2 x).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hNz q hq
      have hNE₀ : (nonzeroSummands inc T q.1 q.2 x₀).Nonempty := by
        by_contra hEmp; apply hx₀; unfold evalSubTNK
        exact Finset.sum_eq_zero fun w _ => by
          by_contra hW; exact hEmp ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hW⟩⟩
      choose c hc using hCW.2
      have hEval₀ : evalSubTNK inc T q.1 q.2 x₀ = ((nonzeroSummands inc T q.1 q.2 x₀).card : F) * ∏ e : q.1, c e.val := by
        unfold evalSubTNK; rw [← Finset.sum_filter_ne_zero]
        change (∑ w ∈ nonzeroSummands inc T q.1 q.2 x₀,
          ∏ e : q.1, T e.val (fun l =>
            if h : l.val ∈ q.2 then x₀ ⟨l.val, h⟩
            else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) = _
        calc (∑ w ∈ nonzeroSummands inc T q.1 q.2 x₀,
              ∏ e : q.1, T e.val (fun l =>
                if h : l.val ∈ q.2 then x₀ ⟨l.val, h⟩
                else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩))
            = ∑ _w ∈ nonzeroSummands inc T q.1 q.2 x₀, ∏ e : q.1, c e.val := by
                refine Finset.sum_congr rfl fun w hw => Finset.prod_congr rfl fun e _ => ?_
                exact hc e.val _ (fun h0 => (Finset.mem_filter.mp hw).2 (Finset.prod_eq_zero (Finset.mem_univ e) h0))
          _ = ((nonzeroSummands inc T q.1 q.2 x₀).card : F) * ∏ e : q.1, c e.val := by
                rw [Finset.sum_const, nsmul_eq_mul]
      have hNotDvd₀ : ¬ p ∣ (nonzeroSummands inc T q.1 q.2 x₀).card := fun hDvd =>
        hx₀ (by rw [hEval₀, (CharP.cast_eq_zero_iff F p _).mpr hDvd, zero_mul])
      obtain ⟨Ksub, hDvd, hCardK⟩ := cosetFiber_card_eq_subgroup inc T hCW.1 q.1 q.2
      obtain ⟨k, hk⟩ := hCardPowP ((q.1.biUnion inc) \ q.2)
      rw [hk] at hDvd
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp.out).mp hDvd
      have hj0 : j = 0 := by
        by_contra hjNe
        exact hNotDvd₀ (by rw [hCardK x₀ hNE₀, hj]; exact dvd_pow_self p hjNe)
      rw [hCardK x hNE, hj, hj0, pow_zero]
    · rw [Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hNE)]; exact Nat.zero_le 1
  exact ⟨hOneWorld tw.T₁ hCW₁ (fun q hq => by rcases hPremNonzero q hq with ⟨x₀, h1, _⟩; exact ⟨x₀, h1⟩),
         hOneWorld tw.T₂ hCW₂ (fun q hq => by rcases hPremNonzero q hq with ⟨x₀, _, h2⟩; exact ⟨x₀, h2⟩)⟩

/-- **HEADLINE THEOREM 3B (`constWeightPGroupCoset_charP_lifts_to_charZero`):**
Every boundary-closed separating twin over a char-`p` field `F` whose wire domains are (not
necessarily abelian!) finite `p`-groups and whose site supports are constant-weight left cosets
lifts to a SAME-WIDTH, SAME-SUPPORT separating twin over ANY algebraically closed char-0 field `K`. -/
theorem constWeightPGroupCoset_charP_lifts_to_charZero
    {F K : Type} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    [Field K] [CharZero K] [IsAlgClosed K]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (tw : HyperTNTwinK F inc Prem)
    [∀ l, Group (tw.Dom l)] (hPGroup : ∀ l, IsPGroup p (tw.Dom l))
    (hBnd : ∀ q ∈ Prem, IsBoundaryClosedAny inc q.1 q.2)
    (hCW₁ : ConstWeightCosetTensor inc tw.T₁) (hCW₂ : ConstWeightCosetTensor inc tw.T₂) :
    ∃ (T'₁ T'₂ : ∀ e : E, HNTensorK K tw.Dom (inc e)),
      (∀ e y, T'₁ e y = 0 ↔ tw.T₁ e y = 0) ∧
      (∀ e y, T'₂ e y = 0 ↔ tw.T₂ e y = 0) ∧
      (∀ q ∈ Prem, evalSubTNK inc T'₁ q.1 q.2 = evalSubTNK inc T'₂ q.1 q.2) ∧
      evalFullTNK inc T'₁ ∅ ≠ evalFullTNK inc T'₂ ∅ := by
  obtain ⟨hU₁, hU₂⟩ := constWeightPGroupCoset_unambiguous tw hPGroup hBnd hCW₁ hCW₂
  exact unambiguous_lift tw hU₁ hU₂

/-- Complex specialization of `constWeightPGroupCoset_charP_lifts_to_charZero`. -/
theorem constWeightPGroupCoset_charP_lifts_to_complex
    {F : Type} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (tw : HyperTNTwinK F inc Prem)
    [∀ l, Group (tw.Dom l)] (hPGroup : ∀ l, IsPGroup p (tw.Dom l))
    (hBnd : ∀ q ∈ Prem, IsBoundaryClosedAny inc q.1 q.2)
    (hCW₁ : ConstWeightCosetTensor inc tw.T₁) (hCW₂ : ConstWeightCosetTensor inc tw.T₂) :
    ∃ (T'₁ T'₂ : ∀ e : E, HNTensorK ℂ tw.Dom (inc e)),
      (∀ e y, T'₁ e y = 0 ↔ tw.T₁ e y = 0) ∧
      (∀ e y, T'₂ e y = 0 ↔ tw.T₂ e y = 0) ∧
      (∀ q ∈ Prem, evalSubTNK inc T'₁ q.1 q.2 = evalSubTNK inc T'₂ q.1 q.2) ∧
      evalFullTNK inc T'₁ ∅ ≠ evalFullTNK inc T'₂ ∅ :=
  constWeightPGroupCoset_charP_lifts_to_charZero tw hPGroup hBnd hCW₁ hCW₂

end Part3PrimePhaseAndPGroupCoset

/-! ==========================================================================
## Part 4 — Fixed-Shape Exceptional Primes Quotient Characteristic Test
========================================================================== -/

section Part4ExceptionalPrimes

/-- Existence of a separating twin over a field `K` at a FIXED wire-domain shape `Dom`. -/
def FixedShapeTwin (K : Type) [Field K] {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (Dom : L → Type) [∀ l, Fintype (Dom l)] : Prop :=
  ∃ (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e)),
    (∀ q ∈ Prem, evalSubTNK inc T₁ q.1 q.2 = evalSubTNK inc T₂ q.1 q.2) ∧
    evalFullTNK inc T₁ ∅ ≠ evalFullTNK inc T₂ ∅

/-- Indeterminates for the normalized fixed-shape twin scheme: `none` is the Rabinowitsch variable
`u`, `some (false, ⟨e, y⟩)` is `T₁ e y`, and `some (true, ⟨e, y⟩)` is `T₂ e y`. -/
abbrev TwinVar {E L : Type} (inc : E → Finset L) (Dom : L → Type) : Type :=
  Option (Bool × Σ e : E, LegAssign Dom (inc e))

noncomputable def genT₁ {E L : Type} (inc : E → Finset L) (Dom : L → Type)
    (e : E) (y : LegAssign Dom (inc e)) : MvPolynomial (TwinVar inc Dom) ℤ :=
  MvPolynomial.X (some (false, ⟨e, y⟩))

noncomputable def genT₂ {E L : Type} (inc : E → Finset L) (Dom : L → Type)
    (e : E) (y : LegAssign Dom (inc e)) : MvPolynomial (TwinVar inc Dom) ℤ :=
  MvPolynomial.X (some (true, ⟨e, y⟩))

noncomputable def genU {E L : Type} (inc : E → Finset L) (Dom : L → Type) :
    MvPolynomial (TwinVar inc Dom) ℤ :=
  MvPolynomial.X none

noncomputable def premDiffPoly {E L : Type} [DecidableEq L]
    (inc : E → Finset L) (Dom : L → Type) [∀ l, Fintype (Dom l)]
    (A : Finset E) (O : Finset L) (x : LegAssign Dom O) : MvPolynomial (TwinVar inc Dom) ℤ :=
  evalSubTNR inc (genT₁ inc Dom) A O x - evalSubTNR inc (genT₂ inc Dom) A O x

noncomputable def targetGapPoly {E L : Type} [Fintype E] [DecidableEq L]
    (inc : E → Finset L) (Dom : L → Type) [∀ l, Fintype (Dom l)] : MvPolynomial (TwinVar inc Dom) ℤ :=
  evalSubTNR inc (genT₁ inc Dom) Finset.univ ∅ emptyLegAssign -
  evalSubTNR inc (genT₂ inc Dom) Finset.univ ∅ emptyLegAssign

noncomputable def rabinowitschPoly {E L : Type} [Fintype E] [DecidableEq L]
    (inc : E → Finset L) (Dom : L → Type) [∀ l, Fintype (Dom l)] : MvPolynomial (TwinVar inc Dom) ℤ :=
  1 - genU inc Dom * targetGapPoly inc Dom

/-- Normalized fixed-shape twin ideal `I_Prem + (1 - u * Δ)` in `ℤ[X, u]`. -/
noncomputable def shapeIdeal {E L : Type} [Fintype E] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (Dom : L → Type) [∀ l, Fintype (Dom l)] : Ideal (MvPolynomial (TwinVar inc Dom) ℤ) :=
  Ideal.span ({ rabinowitschPoly inc Dom } ∪
    { f | ∃ q ∈ Prem, ∃ x : LegAssign Dom q.2, f = premDiffPoly inc Dom q.1 q.2 x })

/-- Normalized fixed-shape twin ring `R_shape = ℤ[X, u] / (I_Prem, 1 - u * Δ)`. -/
abbrev ShapeRing {E L : Type} [Fintype E] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (Dom : L → Type) [∀ l, Fintype (Dom l)] : Type :=
  MvPolynomial (TwinVar inc Dom) ℤ ⧸ shapeIdeal inc Prem Dom

/-- **Universal Property of `ShapeRing` (`shapeRing_hom_iff_fixedShapeTwin`):** -/
theorem shapeRing_hom_iff_fixedShapeTwin (K : Type) [Field K] {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (Dom : L → Type) [∀ l, Fintype (Dom l)] :
    Nonempty (ShapeRing inc Prem Dom →+* K) ↔ FixedShapeTwin K inc Prem Dom := by
  constructor
  · rintro ⟨φ⟩
    let ψ := φ.comp (Ideal.Quotient.mk (shapeIdeal inc Prem Dom))
    have hV : ∀ f ∈ shapeIdeal inc Prem Dom, ψ f = 0 := fun f hf => by
      change φ (Ideal.Quotient.mk (shapeIdeal inc Prem Dom) f) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
    refine ⟨fun e y => ψ (genT₁ inc Dom e y), fun e y => ψ (genT₂ inc Dom e y), ?_, ?_⟩
    · intro q hq; funext x
      have h0 := hV _ (Ideal.subset_span (Or.inr ⟨q, hq, x, rfl⟩))
      unfold premDiffPoly at h0; rw [map_sub, map_evalSubTNR ψ, map_evalSubTNR ψ] at h0
      exact sub_eq_zero.mp h0
    · rw [evalFullTNK_ne_iff_empty']; intro hEq
      have h0 := hV _ (Ideal.subset_span (Or.inl rfl))
      unfold rabinowitschPoly targetGapPoly at h0
      rw [map_sub, map_one, map_mul, map_sub, map_evalSubTNR ψ, map_evalSubTNR ψ] at h0
      change 1 - ψ (genU inc Dom) * (evalFullTNK inc _ ∅ emptyLegAssign - evalFullTNK inc _ ∅ emptyLegAssign) = 0 at h0
      rw [hEq, sub_self, mul_zero, sub_zero] at h0; exact one_ne_zero h0
  · rintro ⟨T₁, T₂, hPrem, hFull⟩
    let Δ : K := evalFullTNK inc T₁ ∅ emptyLegAssign - evalFullTNK inc T₂ ∅ emptyLegAssign
    have hΔNe : Δ ≠ 0 := sub_ne_zero.mpr ((evalFullTNK_ne_iff_empty' inc T₁ T₂).mp hFull)
    let val : TwinVar inc Dom → K := fun v => match v with
      | none => Δ⁻¹ | some (false, ⟨e, y⟩) => T₁ e y | some (true, ⟨e, y⟩) => T₂ e y
    let ψ := MvPolynomial.eval₂Hom (Int.castRingHom K) val
    have hE1 : (fun e y => ψ (genT₁ inc Dom e y)) = T₁ := funext fun _ => funext fun _ => by simp [ψ, genT₁, val]
    have hE2 : (fun e y => ψ (genT₂ inc Dom e y)) = T₂ := funext fun _ => funext fun _ => by simp [ψ, genT₂, val]
    have hLe : shapeIdeal inc Prem Dom ≤ RingHom.ker ψ := by
      rw [shapeIdeal, Ideal.span_le]; intro f hf; rw [SetLike.mem_coe, RingHom.mem_ker]
      rcases hf with hRab | ⟨q, hq, x, rfl⟩
      · rw [Set.mem_singleton_iff.mp hRab]; unfold rabinowitschPoly targetGapPoly
        rw [map_sub, map_one, map_mul, map_sub, map_evalSubTNR ψ, map_evalSubTNR ψ, hE1, hE2]
        have hψU : ψ (genU inc Dom) = Δ⁻¹ := by simp [ψ, genU, val]
        rw [hψU]; change 1 - Δ⁻¹ * Δ = 0; rw [inv_mul_cancel₀ hΔNe, sub_self]
      · unfold premDiffPoly
        rw [map_sub, map_evalSubTNR ψ, map_evalSubTNR ψ, hE1, hE2, congrFun (hPrem q hq) x, sub_self]
    exact ⟨Ideal.Quotient.lift (shapeIdeal inc Prem Dom) ψ (fun f hf => hLe hf)⟩

private lemma exists_nat_mul_eq_map_int {σ : Type*} (Q : MvPolynomial σ ℚ) :
    ∃ (D : ℕ) (P : MvPolynomial σ ℤ),
      0 < D ∧ MvPolynomial.C (D : ℚ) * Q = MvPolynomial.map (Int.castRingHom ℚ) P := by
  induction Q using MvPolynomial.induction_on with
  | C q =>
    refine ⟨q.den, MvPolynomial.C q.num, q.pos, ?_⟩
    rw [← map_mul, MvPolynomial.map_C]; congr 1
    calc (q.den : ℚ) * q = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by rw [Rat.num_div_den]
      _ = (q.num : ℚ) := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.pos.ne')
  | add p₁ p₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨D₁, P₁, hD₁, h1⟩; rcases ih₂ with ⟨D₂, P₂, hD₂, h2⟩
    refine ⟨D₁ * D₂, MvPolynomial.C (D₂ : ℤ) * P₁ + MvPolynomial.C (D₁ : ℤ) * P₂, Nat.mul_pos hD₁ hD₂, ?_⟩
    rw [map_add, map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_C, ← h1, ← h2]
    simp only [Nat.cast_mul, map_mul, Int.cast_natCast, eq_intCast]; ring
  | mul_X p i ih =>
    rcases ih with ⟨D, P, hD, h⟩
    exact ⟨D, P * MvPolynomial.X i, hD, by rw [map_mul, MvPolynomial.map_X, ← h, mul_assoc]⟩

private lemma exists_pos_nat_mem_of_one_mem_map_rat {σ : Type*}
    (I : Ideal (MvPolynomial σ ℤ))
    (h1 : (1 : MvPolynomial σ ℚ) ∈ Ideal.map (MvPolynomial.map (Int.castRingHom ℚ)) I) :
    ∃ N : ℕ, 0 < N ∧ ((N : ℤ) : MvPolynomial σ ℤ) ∈ I := by
  let ιQ : MvPolynomial σ ℤ →+* MvPolynomial σ ℚ := MvPolynomial.map (Int.castRingHom ℚ)
  have hClear : ∀ x ∈ Ideal.map ιQ I,
      ∃ (D : ℕ) (y : MvPolynomial σ ℤ), 0 < D ∧ y ∈ I ∧ MvPolynomial.C (D : ℚ) * x = ιQ y := by
    intro x hx; rw [Ideal.map] at hx
    refine Submodule.span_induction (p := fun z _ =>
      ∃ (D : ℕ) (y : MvPolynomial σ ℤ), 0 < D ∧ y ∈ I ∧ MvPolynomial.C (D : ℚ) * z = ιQ y)
      ?_ ?_ ?_ ?_ hx
    · rintro z ⟨y, hy, rfl⟩; exact ⟨1, y, Nat.one_pos, hy, by simp⟩
    · exact ⟨1, 0, Nat.one_pos, I.zero_mem, by simp⟩
    · rintro z₁ z₂ _ _ ⟨D₁, y₁, hD₁, hy₁, h1⟩ ⟨D₂, y₂, hD₂, hy₂, h2⟩
      refine ⟨D₁ * D₂, MvPolynomial.C (D₂ : ℤ) * y₁ + MvPolynomial.C (D₁ : ℤ) * y₂,
        Nat.mul_pos hD₁ hD₂, I.add_mem (I.mul_mem_left _ hy₁) (I.mul_mem_left _ hy₂), ?_⟩
      rw [map_add, map_mul, map_mul]
      change MvPolynomial.C ((D₁ * D₂ : ℕ) : ℚ) * (z₁ + z₂) =
        MvPolynomial.map (Int.castRingHom ℚ) (MvPolynomial.C (D₂ : ℤ)) * ιQ y₁ +
        MvPolynomial.map (Int.castRingHom ℚ) (MvPolynomial.C (D₁ : ℤ)) * ιQ y₂
      rw [MvPolynomial.map_C, MvPolynomial.map_C, Nat.cast_mul, map_mul]
      simp only [eq_intCast, Int.cast_natCast]
      change MvPolynomial.C (D₁ : ℚ) * MvPolynomial.C (D₂ : ℚ) * (z₁ + z₂) =
        MvPolynomial.C (D₂ : ℚ) * ιQ y₁ + MvPolynomial.C (D₁ : ℚ) * ιQ y₂
      rw [← h1, ← h2]; ring
    · rintro q z _ ⟨D, y, hD, hy, hzy⟩
      rcases exists_nat_mul_eq_map_int q with ⟨Dq, pq, hDq, hq⟩
      refine ⟨Dq * D, pq * y, Nat.mul_pos hDq hD, I.mul_mem_left pq hy, ?_⟩
      change MvPolynomial.C ((Dq * D : ℕ) : ℚ) * (q * z) = ιQ (pq * y)
      rw [Nat.cast_mul, map_mul, map_mul, ← hq, ← hzy]; ring
  rcases hClear 1 h1 with ⟨D, y, hD, hy, hEq⟩
  have hYEq : y = ((D : ℤ) : MvPolynomial σ ℤ) :=
    MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      (by change ιQ y = ιQ ((D : ℤ) : MvPolynomial σ ℤ); rw [← hEq, mul_one, map_intCast, Int.cast_natCast]; rfl)
  exact ⟨D, hD, hYEq ▸ hy⟩

private lemma charP_dvd_ringChar_of_fixedShapeTwin {F : Type} [Field F] {p : ℕ} [CharP F p]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (hTwin : FixedShapeTwin F inc Prem Dom) :
    p ∣ ringChar (ShapeRing inc Prem Dom) := by
  obtain ⟨φ⟩ := (shapeRing_hom_iff_fixedShapeTwin F inc Prem Dom).mpr hTwin
  have h0 : (ringChar (ShapeRing inc Prem Dom) : F) = 0 := by
    have h := congrArg φ ((ringChar.spec (ShapeRing inc Prem Dom) _).mpr dvd_rfl)
    rw [map_natCast, map_zero] at h; exact h
  exact (CharP.cast_eq_zero_iff F p _).mp h0

/-- **Generic-Emptiness Criterion (`no_fixedShapeTwin_charZero_iff_ringChar_pos`):**
For ANY algebraically closed char-0 field `K`, `¬ FixedShapeTwin K inc Prem Dom` is equivalent to
`0 < ringChar (ShapeRing inc Prem Dom)`, and equivalent to `∃ N > 0, (N : ℤ) ∈ shapeIdeal inc Prem Dom`. -/
theorem no_fixedShapeTwin_charZero_iff_ringChar_pos
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (Dom : L → Type) [∀ l, Fintype (Dom l)] :
    (¬ FixedShapeTwin K inc Prem Dom ↔ 0 < ringChar (ShapeRing inc Prem Dom)) ∧
    (0 < ringChar (ShapeRing inc Prem Dom) ↔
      ∃ N : ℕ, 0 < N ∧ ((N : ℤ) : MvPolynomial (TwinVar inc Dom) ℤ) ∈ shapeIdeal inc Prem Dom) := by
  let R := ShapeRing inc Prem Dom
  have hEquiv2 : 0 < ringChar R ↔
      ∃ N : ℕ, 0 < N ∧ ((N : ℤ) : MvPolynomial (TwinVar inc Dom) ℤ) ∈ shapeIdeal inc Prem Dom := by
    constructor
    · intro hPos
      exact ⟨ringChar R, hPos, Ideal.Quotient.eq_zero_iff_mem.mp (by
        rw [map_intCast, Int.cast_natCast]
        exact (ringChar.spec R (ringChar R)).mpr dvd_rfl)⟩
    · rintro ⟨N, hNPos, hNMem⟩
      have hN0 : (N : R) = 0 := by
        have hMk := Ideal.Quotient.eq_zero_iff_mem.mpr hNMem
        rwa [map_intCast, Int.cast_natCast] at hMk
      exact Nat.pos_of_dvd_of_pos (ringChar.dvd hN0) hNPos
  refine ⟨⟨fun hNoTwin => ?_, fun hPos hTwin => ?_⟩, hEquiv2⟩
  · by_contra hNotPos
    let ιQ := MvPolynomial.map (σ := TwinVar inc Dom) (Int.castRingHom ℚ)
    let IQ := Ideal.map ιQ (shapeIdeal inc Prem Dom)
    have hProper : IQ ≠ ⊤ := fun hTop => by
      have h1Mem : (1 : MvPolynomial (TwinVar inc Dom) ℚ) ∈ IQ := by rw [hTop]; exact Submodule.mem_top
      obtain ⟨N, hNPos, hNMem⟩ := exists_pos_nat_mem_of_one_mem_map_rat (shapeIdeal inc Prem Dom) h1Mem
      exact hNotPos (hEquiv2.mpr ⟨N, hNPos, hNMem⟩)
    let RQ := MvPolynomial (TwinVar inc Dom) ℚ ⧸ IQ
    have : Nontrivial RQ := Ideal.Quotient.nontrivial_iff.mpr hProper
    obtain ⟨𝔪, _⟩ := Ideal.exists_maximal RQ
    let F := RQ ⧸ 𝔪
    let : Field F := Ideal.Quotient.field 𝔪
    let : Algebra ℚ RQ := Ideal.Quotient.algebra ℚ
    let : Algebra ℚ F := Ideal.Quotient.algebra ℚ
    let qMap : MvPolynomial (TwinVar inc Dom) ℚ →ₐ[ℚ] F :=
      (Ideal.Quotient.mkₐ ℚ 𝔪).comp (Ideal.Quotient.mkₐ ℚ IQ)
    have : Algebra.FiniteType ℚ F :=
      Algebra.FiniteType.of_surjective qMap (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)
    have : Module.Finite ℚ F := finite_of_finite_type_of_isJacobsonRing ℚ F
    have : Algebra.IsAlgebraic ℚ F := Algebra.IsAlgebraic.of_finite ℚ F
    let emb : F →ₐ[ℚ] K := IsAlgClosed.lift
    let ψ := emb.toRingHom.comp (qMap.toRingHom.comp ιQ)
    let φ : R →+* K := Ideal.Quotient.lift (shapeIdeal inc Prem Dom) ψ fun f hf => by
      have hMk0 : Ideal.Quotient.mk IQ (ιQ f) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem ιQ hf)
      change emb (Ideal.Quotient.mk 𝔪 (Ideal.Quotient.mk IQ (ιQ f))) = 0; rw [hMk0, map_zero, map_zero]
    exact hNoTwin ((shapeRing_hom_iff_fixedShapeTwin K inc Prem Dom).mp ⟨φ⟩)
  · obtain ⟨φ⟩ := (shapeRing_hom_iff_fixedShapeTwin K inc Prem Dom).mpr hTwin
    have h0 : (ringChar R : K) = 0 := by
      have h := congrArg φ ((ringChar.spec R (ringChar R)).mpr dvd_rfl)
      rw [map_natCast, map_zero] at h; exact h
    exact (Nat.cast_ne_zero.mpr hPos.ne') h0

/-- **Unit-Ideal Zero-Bad-Primes Criterion (`no_badPrimes_of_unit_in_quotient`):**
If `1 ∈ shapeIdeal inc Prem Dom`, then NO field `F` of ANY characteristic admits a fixed-shape twin. -/
theorem no_badPrimes_of_unit_in_quotient
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (Dom : L → Type) [∀ l, Fintype (Dom l)]
    (hUnit : (1 : MvPolynomial (TwinVar inc Dom) ℤ) ∈ shapeIdeal inc Prem Dom)
    (F : Type) [Field F] :
    ¬ FixedShapeTwin F inc Prem Dom := by
  intro hTwin
  obtain ⟨φ⟩ := (shapeRing_hom_iff_fixedShapeTwin F inc Prem Dom).mpr hTwin
  have h10 : (1 : ShapeRing inc Prem Dom) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hUnit
  have hF10 : (1 : F) = 0 := by have h := congrArg φ h10; rw [map_one, map_zero] at h; exact h
  exact one_ne_zero hF10

/-- **Annihilator Divisibility Exclusion (`no_fixedShapeTwin_of_not_dvd_annihilator`):** -/
theorem no_fixedShapeTwin_of_not_dvd_annihilator
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (Dom : L → Type) [∀ l, Fintype (Dom l)]
    {N : ℕ} (hMem : ((N : ℤ) : MvPolynomial (TwinVar inc Dom) ℤ) ∈ shapeIdeal inc Prem Dom)
    {p : ℕ} (hpNotDvd : ¬ p ∣ N) (F : Type) [Field F] [CharP F p] :
    ¬ FixedShapeTwin F inc Prem Dom := fun hTwin =>
  hpNotDvd ((charP_dvd_ringChar_of_fixedShapeTwin hTwin).trans
    (ringChar.dvd (by simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hMem)))

private lemma exists_finiteField_hom_of_dvd_ringChar
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (Dom : L → Type) [∀ l, Fintype (Dom l)]
    (hPos : 0 < ringChar (ShapeRing inc Prem Dom))
    {p : ℕ} [hp : Fact p.Prime] (hDvd : p ∣ ringChar (ShapeRing inc Prem Dom)) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F p),
      Nonempty (ShapeRing inc Prem Dom →+* F) := by
  let R := ShapeRing inc Prem Dom
  have hProper : Ideal.span {(p : R)} ≠ ⊤ := fun hTop => by
    rcases Ideal.mem_span_singleton.mp (hTop ▸ Submodule.mem_top : (1 : R) ∈ Ideal.span {(p : R)}) with ⟨r, hr⟩
    rcases hDvd with ⟨m, hm⟩
    have hmPos : 0 < m := by rcases Nat.eq_zero_or_pos m with rfl | h; rw [mul_zero] at hm; omega; exact h
    have hmLt : m < ringChar R := by have := hp.out.two_le; nlinarith
    have hm0 : (m : R) = 0 := calc
      (m : R) = (m : R) * ((p : R) * r) := by rw [← hr, mul_one]
      _ = ((p * m : ℕ) : R) * r := by rw [Nat.cast_mul]; ring
      _ = (ringChar R : R) * r := by rw [← hm]
      _ = 0 := by rw [(ringChar.spec R (ringChar R)).mpr dvd_rfl, zero_mul]
    have := Nat.le_of_dvd hmPos (ringChar.dvd hm0); omega
  obtain ⟨𝔪, _, hLe𝔪⟩ := Ideal.exists_le_maximal (Ideal.span {(p : R)}) hProper
  let F : Type := R ⧸ 𝔪
  let : Field F := Ideal.Quotient.field 𝔪
  have hp0F : (p : F) = 0 := by
    simpa [F] using Ideal.Quotient.eq_zero_iff_mem.mpr (hLe𝔪 (Ideal.subset_span (Set.mem_singleton _)))
  have hCharPF : CharP F p :=
    ringChar.eq_iff.mp (((Nat.dvd_prime hp.out).mp (ringChar.dvd hp0F)).resolve_left CharP.ringChar_ne_one)
  let : Algebra (ZMod p) F := (ZMod.castHom (dvd_refl p) F).toAlgebra
  let qHom := (Ideal.Quotient.mk 𝔪).comp (Ideal.Quotient.mk (shapeIdeal inc Prem Dom))
  let fAlg : MvPolynomial (TwinVar inc Dom) (ZMod p) →ₐ[ZMod p] F :=
    MvPolynomial.aeval (fun v => qHom (MvPolynomial.X v))
  have hSurj : Function.Surjective fAlg := fun y => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective r
    refine ⟨MvPolynomial.map (Int.castRingHom (ZMod p)) P, ?_⟩
    change fAlg (MvPolynomial.map (Int.castRingHom (ZMod p)) P) = qHom P
    induction P using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.map_C]
      change fAlg (MvPolynomial.C (a : ZMod p)) = qHom (MvPolynomial.C a)
      simp only [fAlg, eq_intCast, map_intCast]
    | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | mul_X _ _ ih => simp [map_mul, MvPolynomial.map_X, fAlg, ih]
  have : Algebra.FiniteType (ZMod p) F := Algebra.FiniteType.of_surjective fAlg hSurj
  have : Module.Finite (ZMod p) F := finite_of_finite_type_of_isJacobsonRing (ZMod p) F
  have : Finite F := Module.finite_of_finite (ZMod p)
  exact ⟨F, inferInstance, Fintype.ofFinite F, hCharPF, ⟨Ideal.Quotient.mk 𝔪⟩⟩

/-- **HEADLINE THEOREM 4A (`exceptionalPrimes_iff_dvd_char`):**
Under `0 < ringChar (ShapeRing inc Prem Dom)` (equivalently `¬ FixedShapeTwin ℂ inc Prem Dom`),
a prime `p` admits an algebraically closed char-`p` separating twin at shape `Dom` **IF AND ONLY IF**
`p ∣ ringChar (ShapeRing inc Prem Dom)`. -/
theorem exceptionalPrimes_iff_dvd_char
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (Dom : L → Type) [∀ l, Fintype (Dom l)]
    (hEmpty : 0 < ringChar (ShapeRing inc Prem Dom))
    (p : ℕ) [Fact p.Prime] :
    FixedShapeTwin (AlgebraicClosure (ZMod p)) inc Prem Dom ↔
      p ∣ ringChar (ShapeRing inc Prem Dom) := by
  refine ⟨charP_dvd_ringChar_of_fixedShapeTwin, fun hDvd => ?_⟩
  rcases exists_finiteField_hom_of_dvd_ringChar inc Prem Dom hEmpty hDvd with ⟨F, _, _, _, ⟨φ⟩⟩
  let : Algebra (ZMod p) F := (ZMod.castHom (dvd_refl p) F).toAlgebra
  have : Module.Finite (ZMod p) F := Module.Finite.of_finite
  have : Algebra.IsAlgebraic (ZMod p) F := Algebra.IsAlgebraic.of_finite (ZMod p) F
  let emb : F →ₐ[ZMod p] AlgebraicClosure (ZMod p) := IsAlgClosed.lift
  exact (shapeRing_hom_iff_fixedShapeTwin (AlgebraicClosure (ZMod p)) inc Prem Dom).mp ⟨emb.toRingHom.comp φ⟩

/-- **Finite-Field Exceptional Primes Exact Criterion (`exceptionalPrimes_finiteField_iff_dvd_char`):** -/
theorem exceptionalPrimes_finiteField_iff_dvd_char
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (Dom : L → Type) [∀ l, Fintype (Dom l)]
    (hEmpty : 0 < ringChar (ShapeRing inc Prem Dom))
    (p : ℕ) [Fact p.Prime] :
    (∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F p), FixedShapeTwin F inc Prem Dom) ↔
      p ∣ ringChar (ShapeRing inc Prem Dom) := by
  refine ⟨fun ⟨_, _, _, _, hT⟩ => charP_dvd_ringChar_of_fixedShapeTwin hT, fun hDvd => ?_⟩
  rcases exists_finiteField_hom_of_dvd_ringChar inc Prem Dom hEmpty hDvd with ⟨F, hFld, hFin, hCh, ⟨φ⟩⟩
  exact ⟨F, hFld, hFin, hCh, (shapeRing_hom_iff_fixedShapeTwin F inc Prem Dom).mp ⟨φ⟩⟩

private lemma fixedShapeTwin_of_equiv {K : Type} [Field K] {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {Dom₁ Dom₂ : L → Type} [∀ l, Fintype (Dom₁ l)] [∀ l, Fintype (Dom₂ l)]
    (eqv : ∀ l, Dom₁ l ≃ Dom₂ l) (h : FixedShapeTwin K inc Prem Dom₁) :
    FixedShapeTwin K inc Prem Dom₂ := by
  rcases h with ⟨T₁, T₂, hPrem, hFull⟩
  let pull {S : Finset L} (y : LegAssign Dom₂ S) : LegAssign Dom₁ S := fun l => (eqv l.val).symm (y l)
  let legEqv (S : Finset L) : LegAssign Dom₁ S ≃ LegAssign Dom₂ S :=
    ⟨fun y l => eqv l.val (y l), pull,
     fun y => funext fun l => (eqv l.val).symm_apply_apply (y l),
     fun y => funext fun l => (eqv l.val).apply_symm_apply (y l)⟩
  have hEval : ∀ (T : ∀ e : E, HNTensorK K Dom₁ (inc e)) (A : Finset E) (O : Finset L)
      (x : LegAssign Dom₂ O),
      evalSubTNK inc (fun e y => T e (pull y)) A O x = evalSubTNK inc T A O (pull x) := fun T A O x => by
    unfold evalSubTNK; rw [← Equiv.sum_comp (legEqv ((A.biUnion inc) \ O))]
    refine Finset.sum_congr rfl fun _ _ => Finset.prod_congr rfl fun _ _ => ?_
    dsimp only; congr 1; funext l; simp only [pull, legEqv]; split_ifs
    · rfl
    · exact (eqv l.val).symm_apply_apply _
  refine ⟨fun e y => T₁ e (pull y), fun e y => T₂ e (pull y),
    fun q hq => funext fun x => by rw [hEval T₁, hEval T₂, congrFun (hPrem q hq) (pull x)], ?_⟩
  rw [evalFullTNK_ne_iff_empty']; unfold evalFullTNK
  rw [hEval T₁, hEval T₂, show pull emptyLegAssign = emptyLegAssign from
    funext fun l => (Finset.notMem_empty l.val l.2).elim]
  exact (evalFullTNK_ne_iff_empty' inc T₁ T₂).mp hFull

/-- **Uniform Width-Cap Finite Bad-Primes Theorem (`finite_exceptionalPrimes_under_widthCap`):**
If `HyperTNEntailsK ℂ inc Prem`, then for any fixed width cap `D`, there exists `M > 0` divisible
by EVERY prime `p` admitting a char-`p` twin of wire widths `≤ D`. -/
theorem finite_exceptionalPrimes_under_widthCap
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (hEntC : HyperTNEntailsK ℂ inc Prem) (D : ℕ) :
    ∃ M : ℕ, 0 < M ∧
      ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharP F p]
        (tw : HyperTNTwinK F inc Prem),
        (∀ l : L, Fintype.card (tw.Dom l) ≤ D) → p ∣ M := by
  classical
  let shapeDom (d : L → Fin (D + 1)) (l : L) : Type := Fin (d l).val
  have hPosEach : ∀ d : L → Fin (D + 1), 0 < ringChar (ShapeRing inc Prem (shapeDom d)) := fun d =>
    (no_fixedShapeTwin_charZero_iff_ringChar_pos ℂ inc Prem (shapeDom d)).1.mp
      fun ⟨T₁, T₂, hPrem, hFull⟩ => hFull (hEntC (shapeDom d) T₁ T₂ hPrem)
  refine ⟨∏ d : L → Fin (D + 1), ringChar (ShapeRing inc Prem (shapeDom d)),
    Finset.prod_pos fun d _ => hPosEach d, fun p _ F _ _ tw hCap => ?_⟩
  let d : L → Fin (D + 1) := fun l => ⟨Fintype.card (tw.Dom l), Nat.lt_succ_of_le (hCap l)⟩
  have hDvdD : p ∣ ringChar (ShapeRing inc Prem (shapeDom d)) :=
    charP_dvd_ringChar_of_fixedShapeTwin
      (fixedShapeTwin_of_equiv (fun l => Fintype.equivFin (tw.Dom l)) ⟨tw.T₁, tw.T₂, tw.premEq, tw.fullNeq⟩)
  exact hDvdD.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ d))

end Part4ExceptionalPrimes

/-! ==========================================================================
## Part 5 — Hyperwire Trace-Dual Descent to Prime Fields `𝔽_p`
========================================================================== -/

section Part5HyperwireTraceDualDescent

/-- Assemble a descended `HyperTNTwinK k inc Prem` from any shared site scaling `cSite : E → K`
that keeps the trace-lifted full target distinct. -/
private noncomputable def mkTraceLiftTwin
    {k K : Type} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [Algebra.IsSeparable k K]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (hBnd : ∀ q ∈ Prem, IsBoundaryClosedAny inc q.1 q.2)
    (hPremConn : PremInternallyConnected inc Prem)
    (tw : HyperTNTwinK K inc Prem) (cSite : E → K)
    (hFullSep :
      let b := Module.finBasis k K
      evalFullTNK inc (traceLiftTensor (Algebra.trace k K) b b.traceDual inc cSite tw.T₁) ∅ ≠
      evalFullTNK inc (traceLiftTensor (Algebra.trace k K) b b.traceDual inc cSite tw.T₂) ∅) :
    HyperTNTwinK k inc Prem :=
  let b := Module.finBasis k K
  let tr := Algebra.trace k K
  { Dom := TraceExpandDom inc tw.Dom (Fin (Module.finrank k K))
    fin := fun _ => inferInstance
    dec := fun _ => inferInstance
    T₁ := traceLiftTensor tr b b.traceDual inc cSite tw.T₁
    T₂ := traceLiftTensor tr b b.traceDual inc cSite tw.T₂
    premEq := fun q hq => funext fun z => by
      rw [evalSubTNK_eq_prod_internalComps, evalSubTNK_eq_prod_internalComps]
      refine Finset.prod_congr rfl fun B hB => ?_
      rw [evalSubTNK_traceLift_component tr b b.traceDual (trace_dual_merge b) (trace_dual_sum_one b)
            inc cSite tw.T₁ (hBnd q hq) hB z,
          evalSubTNK_traceLift_component tr b b.traceDual (trace_dual_merge b) (trace_dual_sum_one b)
            inc cSite tw.T₂ (hBnd q hq) hB z,
          hPremConn q hq B hB, tw.premEq q hq]
    fullNeq := hFullSep }

/-- **General Finite Separable Hyperwire Trace-Dual Descent (`hyperwire_traceDual_descent_finExt`):**
Descends any `HyperTNTwinK K inc Prem` along a finite separable extension `K / k` of degree `s`
on the exact same hypergraph, multiplying arity-`h` wire sizes by `s ^ (h - 1)`. -/
theorem hyperwire_traceDual_descent_finExt
    {k K : Type} [Field k] [Field K] [Algebra k K]
    [FiniteDimensional k K] [Algebra.IsSeparable k K]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (hBnd : ∀ q ∈ Prem, IsBoundaryClosedAny inc q.1 q.2)
    (hPremConn : PremInternallyConnected inc Prem)
    (tw : HyperTNTwinK K inc Prem) :
    ∃ tw' : HyperTNTwinK k inc Prem,
      ∀ l : L, Fintype.card (tw'.Dom l) =
        Fintype.card (tw.Dom l) * (Module.finrank k K) ^ (legDeg inc l - 1) := by
  classical
  let s := Module.finrank k K
  let b : Module.Basis (Fin s) k K := Module.finBasis k K
  let tr : K →ₗ[k] k := Algebra.trace k K
  let f : Fin s → K := b.traceDual
  set 𝒞 := internalComps inc (Finset.univ : Finset E) ∅
  let rep : 𝒞 → E := fun B => (internalComps_nonempty inc B.2).choose
  have hrep_mem : ∀ B : 𝒞, rep B ∈ B.val := fun B => (internalComps_nonempty inc B.2).choose_spec
  have hrep_inj : Function.Injective rep := fun B₁ B₂ h => by
    by_contra hne
    exact Finset.disjoint_left.mp (internalComps_disjoint inc B₁.2 B₂.2 (fun heq => hne (Subtype.ext heq)))
      (hrep_mem B₁) (h ▸ hrep_mem B₂)
  let cOf : (𝒞 → Fin s) → E → K := fun idx e =>
    if h : ∃ B : 𝒞, rep B = e then b (idx (Classical.choose h)) else 1
  have hprod_c : ∀ (idx : 𝒞 → Fin s) (B : 𝒞), (∏ e ∈ B.val, cOf idx e) = b (idx B) := fun idx B => by
    rw [Finset.prod_eq_single (rep B)]
    · have hex : ∃ B' : 𝒞, rep B' = rep B := ⟨B, rfl⟩
      simp only [cOf, hex, ↓reduceDIte]; rw [hrep_inj (Classical.choose_spec hex)]
    · intro e he hne
      have hno : ¬ ∃ B' : 𝒞, rep B' = e := by
        rintro ⟨B', rfl⟩
        exact hne (congrArg rep (by
          by_contra hneB
          exact Finset.disjoint_left.mp (internalComps_disjoint inc B'.2 B.2 (fun h => hneB (Subtype.ext h)))
            (hrep_mem B') he))
      simp only [cOf, hno, ↓reduceDIte]
    · intro h; exact absurd (hrep_mem B) h
  have hFullVal : ∀ (idx : 𝒞 → Fin s) (T : ∀ e : E, HNTensorK K tw.Dom (inc e)),
      evalFullTNK inc (traceLiftTensor tr b f inc (cOf idx) T) ∅ emptyLegAssign =
        ∏ B : 𝒞, tr (evalSubTNK inc T B.val ∅ emptyLegAssign * b (idx B)) := fun idx T => by
    unfold evalFullTNK
    rw [evalSubTNK_eq_prod_internalComps, ← Finset.prod_coe_sort 𝒞]
    refine Finset.prod_congr rfl fun B _ => ?_
    rw [evalSubTNK_traceLift_component tr b f (trace_dual_merge b) (trace_dual_sum_one b)
      inc (cOf idx) T (fun _ _ e _ => Finset.mem_univ e) B.2]
    have hEmptyOpen : ∀ e : E,
        siteOpenPhase b f inc ∅ (emptyLegAssign (Dom := TraceExpandDom inc tw.Dom (Fin s))) e = 1 :=
      fun _ => Finset.prod_eq_one fun _ _ => by simp only [Finset.notMem_empty, ↓reduceDIte]
    have he0 : (fun l : (∅ : Finset L) =>
        (emptyLegAssign (Dom := TraceExpandDom inc tw.Dom (Fin s)) l).1) = emptyLegAssign :=
      funext fun l => (Finset.notMem_empty l.val l.2).elim
    simp_rw [hEmptyOpen, mul_one]; rw [hprod_c idx B, he0, mul_comm]
  have hex_idx : ∃ idx : 𝒞 → Fin s,
      evalFullTNK inc (traceLiftTensor tr b f inc (cOf idx) tw.T₁) ∅ ≠
      evalFullTNK inc (traceLiftTensor tr b f inc (cOf idx) tw.T₂) ∅ := by
    by_contra hno
    have hall : ∀ idx : 𝒞 → Fin s,
        (∏ B : 𝒞, tr (evalSubTNK inc tw.T₁ B.val ∅ emptyLegAssign * b (idx B))) =
        (∏ B : 𝒞, tr (evalSubTNK inc tw.T₂ B.val ∅ emptyLegAssign * b (idx B))) := fun idx => by
      have heq := by_contra fun hne => hno ⟨idx, hne⟩
      have hpt := congrFun heq emptyLegAssign
      rwa [hFullVal idx tw.T₁, hFullVal idx tw.T₂] at hpt
    have hrec : ∀ T : ∀ e : E, HNTensorK K tw.Dom (inc e),
        (∑ idx : 𝒞 → Fin s, (∏ B : 𝒞, tr (evalSubTNK inc T B.val ∅ emptyLegAssign * b (idx B))) •
          (∏ B : 𝒞, f (idx B))) = evalFullTNK inc T ∅ emptyLegAssign := fun T => by
      have hterm : ∀ idx : 𝒞 → Fin s,
          (∏ B : 𝒞, tr (evalSubTNK inc T B.val ∅ emptyLegAssign * b (idx B))) • (∏ B : 𝒞, f (idx B)) =
          ∏ B : 𝒞, tr (evalSubTNK inc T B.val ∅ emptyLegAssign * b (idx B)) • f (idx B) := fun _ => by
        simp only [Algebra.smul_def, map_prod, Finset.prod_mul_distrib]
      rw [Finset.sum_congr rfl (fun idx _ => hterm idx)]
      rw [← Fintype.prod_sum (fun (B : 𝒞) (i : Fin s) =>
        tr (evalSubTNK inc T B.val ∅ emptyLegAssign * b i) • f i)]
      dsimp only [tr, f]
      simp_rw [trace_basis_expand b]; unfold evalFullTNK
      rw [evalSubTNK_eq_prod_internalComps, ← Finset.prod_coe_sort 𝒞]
    exact (evalFullTNK_ne_iff_empty' inc tw.T₁ tw.T₂).mp tw.fullNeq
      (by rw [← hrec tw.T₁, ← hrec tw.T₂]; exact Finset.sum_congr rfl fun idx _ => by rw [hall idx])
  rcases hex_idx with ⟨idx, hFullSep⟩
  exact ⟨mkTraceLiftTwin hBnd hPremConn tw (cOf idx) hFullSep,
    fun l => by change Fintype.card (TraceExpandDom inc tw.Dom (Fin s) l) = _; rw [card_traceExpandDom, Fintype.card_fin]⟩

/-- **HEADLINE THEOREM 5A (`hyperwire_traceDual_descent_primeField`):**
For any prime `p` and ANY finite extension `K / ZMod p` (`𝔽_{p^k}`), every separating twin
`tw : HyperTNTwinK K inc Prem` on a hypergraph with boundary-closed, internally connected premises
descends to a prime-field twin `tw' : HyperTNTwinK (ZMod p) inc Prem` with enlarged wire widths
`Fintype.card (tw'.Dom l) = Fintype.card (tw.Dom l) * (Module.finrank (ZMod p) K) ^ (legDeg inc l - 1)`. -/
theorem hyperwire_traceDual_descent_primeField
    {p : ℕ} [Fact p.Prime]
    {K : Type} [Field K] [Algebra (ZMod p) K] [FiniteDimensional (ZMod p) K]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (hBnd : ∀ q ∈ Prem, IsBoundaryClosedAny inc q.1 q.2)
    (hPremConn : PremInternallyConnected inc Prem)
    (tw : HyperTNTwinK K inc Prem) :
    ∃ tw' : HyperTNTwinK (ZMod p) inc Prem,
      ∀ l : L, Fintype.card (tw'.Dom l) =
        Fintype.card (tw.Dom l) * (Module.finrank (ZMod p) K) ^ (legDeg inc l - 1) := by
  have : Algebra.IsAlgebraic (ZMod p) K := Algebra.IsAlgebraic.of_finite (ZMod p) K
  have : PerfectField (ZMod p) := PerfectField.ofFinite
  exact hyperwire_traceDual_descent_finExt hBnd hPremConn tw

/-- **Unit-Gap Single-Site Scaling for Internally Connected Targets (`hyperwire_traceDual_unitGap_of_connected`):**
When the full target is internally connected and nonempty, scaling one site by `c₀` with
`Tr_{K/𝔽_p}(c₀ * Δ) = 1` (valid even when `p ∣ [K : 𝔽_p]`) yields a `ZMod p`-twin with exact gap `1`. -/
theorem hyperwire_traceDual_unitGap_of_connected
    {p : ℕ} [Fact p.Prime]
    {K : Type} [Field K] [Algebra (ZMod p) K] [FiniteDimensional (ZMod p) K]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (hNE : Nonempty E)
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (hBnd : ∀ q ∈ Prem, IsBoundaryClosedAny inc q.1 q.2)
    (hPremConn : PremInternallyConnected inc Prem)
    (hFullConn : ∀ B ∈ internalComps inc (Finset.univ : Finset E) ∅, B = Finset.univ)
    (tw : HyperTNTwinK K inc Prem) :
    ∃ tw' : HyperTNTwinK (ZMod p) inc Prem,
      evalFullTNK inc tw'.T₁ ∅ emptyLegAssign - evalFullTNK inc tw'.T₂ ∅ emptyLegAssign = 1 ∧
      ∀ l : L, Fintype.card (tw'.Dom l) =
        Fintype.card (tw.Dom l) * (Module.finrank (ZMod p) K) ^ (legDeg inc l - 1) := by
  classical
  have : Algebra.IsAlgebraic (ZMod p) K := Algebra.IsAlgebraic.of_finite (ZMod p) K
  have : PerfectField (ZMod p) := PerfectField.ofFinite
  let s := Module.finrank (ZMod p) K
  let b := Module.finBasis (ZMod p) K
  let tr := Algebra.trace (ZMod p) K
  let Δ : K := evalFullTNK inc tw.T₁ ∅ emptyLegAssign - evalFullTNK inc tw.T₂ ∅ emptyLegAssign
  have hΔNe : Δ ≠ 0 := sub_ne_zero.mpr ((evalFullTNK_ne_iff_empty' inc tw.T₁ tw.T₂).mp tw.fullNeq)
  obtain ⟨u, hu⟩ := Algebra.trace_surjective (ZMod p) K (1 : ZMod p)
  let c₀ : K := u * Δ⁻¹
  let e₀ : E := Classical.arbitrary E
  let cSite : E → K := fun e => if e = e₀ then c₀ else 1
  have hUnivMem : (Finset.univ : Finset E) ∈ internalComps inc Finset.univ ∅ := by
    have hMem := Finset.mem_image_of_mem (internalComp inc Finset.univ ∅) (Finset.mem_univ e₀)
    rwa [hFullConn _ hMem] at hMem
  have hEvalFull : ∀ T : ∀ e : E, HNTensorK K tw.Dom (inc e),
      evalFullTNK inc (traceLiftTensor tr b b.traceDual inc cSite T) ∅ emptyLegAssign =
        tr (c₀ * evalFullTNK inc T ∅ emptyLegAssign) := fun T => by
    unfold evalFullTNK
    rw [evalSubTNK_traceLift_component tr b b.traceDual (trace_dual_merge b) (trace_dual_sum_one b)
      inc cSite T (fun _ _ e _ => Finset.mem_univ e) hUnivMem]
    have hEmptyOpen : ∀ e : E,
        siteOpenPhase b b.traceDual inc ∅ (emptyLegAssign (Dom := TraceExpandDom inc tw.Dom (Fin s))) e = 1 :=
      fun _ => Finset.prod_eq_one fun _ _ => by simp only [Finset.notMem_empty, ↓reduceDIte]
    have hProdC : (∏ e ∈ (Finset.univ : Finset E), cSite e) = c₀ :=
      Finset.prod_eq_single e₀ (fun _ _ h => by simp [cSite, h]) (fun h => (h (Finset.mem_univ e₀)).elim) |>.trans (by simp [cSite])
    have he0 : (fun l : (∅ : Finset L) =>
        (emptyLegAssign (Dom := TraceExpandDom inc tw.Dom (Fin s)) l).1) = emptyLegAssign :=
      funext fun l => (Finset.notMem_empty l.val l.2).elim
    simp_rw [hEmptyOpen, mul_one]; rw [hProdC, he0]
  have hGap1 :
      evalFullTNK inc (traceLiftTensor tr b b.traceDual inc cSite tw.T₁) ∅ emptyLegAssign -
      evalFullTNK inc (traceLiftTensor tr b b.traceDual inc cSite tw.T₂) ∅ emptyLegAssign = 1 := by
    rw [hEvalFull tw.T₁, hEvalFull tw.T₂, ← map_sub, ← mul_sub]
    dsimp only [c₀, tr]; rw [mul_assoc, inv_mul_cancel₀ hΔNe, mul_one]; exact hu
  exact ⟨mkTraceLiftTwin hBnd hPremConn tw cSite
      ((evalFullTNK_ne_iff_empty' _ _ _).mpr (sub_ne_zero.mp (by rw [hGap1]; exact one_ne_zero))),
    hGap1, fun l => by change Fintype.card (TraceExpandDom inc tw.Dom (Fin s) l) = _; rw [card_traceExpandDom, Fintype.card_fin]⟩

/-- **Arbitrary Char-`p` Field → Prime Field `𝔽_p` Descent (`hyperwire_traceDual_descent_primeField_of_charP`):** -/
theorem hyperwire_traceDual_descent_primeField_of_charP
    {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [CharP F p]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (hBnd : ∀ q ∈ Prem, IsBoundaryClosedAny inc q.1 q.2)
    (hPremConn : PremInternallyConnected inc Prem)
    (tw : HyperTNTwinK F inc Prem) :
    Nonempty (HyperTNTwinK (ZMod p) inc Prem) := by
  classical
  let : Algebra (ZMod p) F := (ZMod.castHom (dvd_refl p) F).toAlgebra
  let Δ : F := evalFullTNK inc tw.T₁ ∅ emptyLegAssign - evalFullTNK inc tw.T₂ ∅ emptyLegAssign
  have hΔNe : Δ ≠ 0 := sub_ne_zero.mpr ((evalFullTNK_ne_iff_empty' inc tw.T₁ tw.T₂).mp tw.fullNeq)
  let S₀ : Finset F := insert Δ⁻¹
    ((Finset.univ.biUnion fun e : E => Finset.univ.image (tw.T₁ e)) ∪
     (Finset.univ.biUnion fun e : E => Finset.univ.image (tw.T₂ e)))
  let R : Subalgebra (ZMod p) F := Algebra.adjoin (ZMod p) (S₀ : Set F)
  have : Nontrivial R := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  obtain ⟨𝔪, _⟩ := Ideal.exists_maximal R
  have : Algebra.FiniteType (ZMod p) R := (Subalgebra.fg_iff_finiteType R).mp (Subalgebra.fg_adjoin_finset S₀)
  let K : Type := R ⧸ 𝔪
  let : Field K := Ideal.Quotient.field 𝔪
  let : Algebra (ZMod p) K := Ideal.Quotient.algebra (ZMod p)
  have : Algebra.FiniteType (ZMod p) K := Algebra.FiniteType.quotient (ZMod p) 𝔪
  have : FiniteDimensional (ZMod p) K := finite_of_finite_type_of_isJacobsonRing (ZMod p) K
  let TR₁ : ∀ e : E, LegAssign tw.Dom (inc e) → R := fun e y =>
    ⟨tw.T₁ e y, Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, Finset.mem_image_of_mem _ (Finset.mem_univ y)⟩))))⟩
  let TR₂ : ∀ e : E, LegAssign tw.Dom (inc e) → R := fun e y =>
    ⟨tw.T₂ e y, Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, Finset.mem_image_of_mem _ (Finset.mem_univ y)⟩))))⟩
  let invR : R := ⟨Δ⁻¹, Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))⟩
  let qmk : R →+* K := Ideal.Quotient.mk 𝔪
  let twK : HyperTNTwinK K inc Prem :=
    { Dom := tw.Dom, fin := tw.fin, dec := tw.dec,
      T₁ := fun e y => qmk (TR₁ e y), T₂ := fun e y => qmk (TR₂ e y),
      premEq := fun q hq => funext fun x => by
        rw [← map_evalSubTNR qmk, ← map_evalSubTNR qmk]
        exact congrArg qmk (Subtype.ext (by
          change R.val.toRingHom (evalSubTNR inc TR₁ q.1 q.2 x) =
            R.val.toRingHom (evalSubTNR inc TR₂ q.1 q.2 x)
          rw [map_evalSubTNR R.val.toRingHom, map_evalSubTNR R.val.toRingHom]
          exact congrFun (tw.premEq q hq) x)),
      fullNeq := (evalFullTNK_ne_iff_empty' _ _ _).mpr fun hEq => by
        unfold evalFullTNK at hEq; rw [← map_evalSubTNR qmk, ← map_evalSubTNR qmk] at hEq
        have hUnitR : invR * (evalSubTNR inc TR₁ Finset.univ ∅ emptyLegAssign -
            evalSubTNR inc TR₂ Finset.univ ∅ emptyLegAssign) = 1 := Subtype.ext (by
          change R.val.toRingHom (invR * (evalSubTNR inc TR₁ Finset.univ ∅ emptyLegAssign -
            evalSubTNR inc TR₂ Finset.univ ∅ emptyLegAssign)) = R.val.toRingHom 1
          rw [map_mul, map_sub, map_one, map_evalSubTNR R.val.toRingHom, map_evalSubTNR R.val.toRingHom]
          exact inv_mul_cancel₀ hΔNe)
        have h1 := congrArg qmk hUnitR
        rw [map_mul, map_sub, map_one, hEq, sub_self, mul_zero] at h1
        exact zero_ne_one h1 }
  rcases hyperwire_traceDual_descent_primeField (p := p) hBnd hPremConn twK with ⟨tw', _⟩
  exact ⟨tw'⟩

/-- **Prime-Field Entailment Equivalence in Characteristic `p` (`hyperwire_allCharP_entails_iff_primeField`):** -/
theorem hyperwire_allCharP_entails_iff_primeField
    (p : ℕ) [Fact p.Prime]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (hBnd : ∀ q ∈ Prem, IsBoundaryClosedAny inc q.1 q.2)
    (hPremConn : PremInternallyConnected inc Prem) :
    HyperTNEntailsK (ZMod p) inc Prem ↔
      ∀ (F : Type) [Field F] [CharP F p], HyperTNEntailsK F inc Prem := by
  refine ⟨fun hZp F _ _ => ?_, fun hAll => hAll (ZMod p)⟩
  by_contra hNotF; unfold HyperTNEntailsK at hNotF; push Not at hNotF
  rcases hNotF with ⟨Dom, hFin, hDec, T₁, T₂, hPrem, hFull⟩
  rcases hyperwire_traceDual_descent_primeField_of_charP hBnd hPremConn
      ⟨Dom, hFin, hDec, T₁, T₂, hPrem, hFull⟩ with ⟨twZp⟩
  exact twZp.not_hyperTNEntailsK hZp

end Part5HyperwireTraceDualDescent

end Causality.R18.CharMultisumAndHyperwireDescent
