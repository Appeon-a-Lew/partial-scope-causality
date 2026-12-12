import Causality.TCPartialDepolAndDoubleTriangle

namespace Causality.TCTwoPortNoGoAndAbelianCompiler

open scoped BigOperators Classical Matrix
open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCAffRelLiftAndDiamondSpan
open Causality.TCForestDecidabilityAndBlockTransfer
open Causality.TCPartialDepolAndDoubleTriangle

/-!
# Single-Incidence Two-Port No-Go Dichotomy & Common-Frame Two-Leg Word Compiler Abelianization
(`TCTwoPortNoGoAndAbelianCompiler`)

## Part 3A — Single-Incidence Two-Port Operations & Matrix-Pair Dichotomy (any field `K`)
- `SingleIncidenceTwoPort`, `twoPortMat`, `localize_zero_outside`, `filter_open_port`,
  `connected_contract_blockSum`, `twoPort_null_pair_universal`.
- `twoPort_matrixPair_dichotomy`: either `twoPortMat T₁ = twoPortMat T₂` for every premise-satisfying
  pair, or any separating twin extends (preserving exact target difference) with arbitrary `r × r`
  appended block readouts `(X, Y)`.
- `no_nontrivial_fullImage_ratio` and `no_projective_involution_ratio`: rules out injective ratio
  decoders on `im(V')` and projective involution decoders in `PGL` (when `(2 : K) ≠ 0`).

## Part 3B — Common-Frame Two-Leg Word Compiler Abelianization & `S₃` Completeness Failure
- `commonFrameInc`, `commonFramePrem`, `commonFrameWordCompiler`.
- `twoPort_word_twin_iff_character`: over every field `K`, non-entailment holds iff there is a
  `Kˣ`-character killing every relator and non-trivial on the target word.
- `commonFrame_gate1_entails`, `commonFrame_gate2_entails`, `commonFrame_gate3_entails`,
  `commonFrame_z2_positive_twin` (7-factor `d = 2` twin and `d = 3` non-scalar squared anchor ratio),
  and `commonFrame_S3_completeness_failure`.
-/

set_option autoImplicit false

section TwoPortNoGoAndAbelianCompiler

/-! ==========================================================================
## Part 3A — Single-Incidence Two-Port Operations & Matrix-Pair Dichotomy
========================================================================== -/

/-- Equivalence between `IsExactBoundary inc A O` and `O = boundaryLegs inc A`. -/
lemma isExactBoundary_iff_eq_boundaryLegs {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (A : Finset E) (O : Finset L) :
    IsExactBoundary inc A O ↔ O = boundaryLegs inc A := by
  constructor
  · intro h
    ext l
    rw [h l]
    simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
  · rintro rfl l
    simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]

/-- Every leg assignment on `∅` equals `emptyLegAssign`. -/
lemma legAssign_empty_eq {L : Type} {Dom : L → Type} (x : LegAssign Dom (∅ : Finset L)) :
    x = emptyLegAssign := by
  funext l
  exact False.elim (Finset.notMem_empty l.val l.2)

/-- Two tensors on `∅` differ iff they differ at `emptyLegAssign`. -/
lemma hnTensorK_empty_ne_iff {K : Type} {L : Type} {Dom : L → Type}
    (f g : HNTensorK K Dom (∅ : Finset L)) :
    f ≠ g ↔ f emptyLegAssign ≠ g emptyLegAssign := by
  constructor
  · intro hne heq
    apply hne
    funext x
    rw [legAssign_empty_eq x]
    exact heq
  · intro hne heq
    exact hne (congrFun heq emptyLegAssign)

/-- A factor-connected sub-network `S` forming a single-incidence two-port across distinct
boundary legs `u ≠ v`: `S` is nonempty and factor-connected, its complement is nonempty,
`boundaryLegs inc S = {u, v}`, and inside `S` there is a unique factor incident to `u`
and a unique factor incident to `v`. -/
structure SingleIncidenceTwoPort {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (S : Finset E) (u v : L) : Prop where
  conn : IsFactorConn inc S
  out_nonempty : ∃ e : E, e ∉ S
  uv_ne : u ≠ v
  bdry_eq : boundaryLegs inc S = {u, v}
  unique_u : ∃! e : E, e ∈ S ∧ u ∈ inc e
  unique_v : ∃! e : E, e ∈ S ∧ v ∈ inc e

lemma SingleIncidenceTwoPort.u_mem_bdry {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {S : Finset E} {u v : L}
    (hTP : SingleIncidenceTwoPort inc S u v) :
    u ∈ boundaryLegs inc S := by
  rw [hTP.bdry_eq]
  exact Finset.mem_insert_self u {v}

lemma SingleIncidenceTwoPort.v_mem_bdry {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {S : Finset E} {u v : L}
    (hTP : SingleIncidenceTwoPort inc S u v) :
    v ∈ boundaryLegs inc S := by
  rw [hTP.bdry_eq]
  exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)

lemma SingleIncidenceTwoPort.u_out {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {S : Finset E} {u v : L}
    (hTP : SingleIncidenceTwoPort inc S u v) :
    ∃ e : E, e ∉ S ∧ u ∈ inc e :=
  (Finset.mem_filter.mp hTP.u_mem_bdry).2.2

lemma SingleIncidenceTwoPort.v_out {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {S : Finset E} {u v : L}
    (hTP : SingleIncidenceTwoPort inc S u v) :
    ∃ e : E, e ∉ S ∧ v ∈ inc e :=
  (Finset.mem_filter.mp hTP.v_mem_bdry).2.2

lemma SingleIncidenceTwoPort.uv_subset_biUnion {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {S : Finset E} {u v : L}
    (hTP : SingleIncidenceTwoPort inc S u v) :
    ({u, v} : Finset L) ⊆ S.biUnion inc := by
  intro l hl
  have hB : l ∈ boundaryLegs inc S := hTP.bdry_eq.symm ▸ hl
  rcases (Finset.mem_filter.mp hB).2.1 with ⟨e, heS, hle⟩
  exact Finset.mem_biUnion.mpr ⟨e, heS, hle⟩

/-- In a connected hypergraph with at least two factors (e.g., having a nonempty proper subset `S`),
every factor has at least one incident leg. -/
lemma inc_nonempty_of_conn_twoPort {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {S : Finset E} {u v : L}
    (hAllConn : IsFactorConn inc Finset.univ)
    (hTP : SingleIncidenceTwoPort inc S u v) (e : E) :
    (inc e).Nonempty := by
  rcases hTP.conn.1 with ⟨e₁, he₁⟩
  rcases hTP.out_nonempty with ⟨e₂, he₂⟩
  have hne12 : e₁ ≠ e₂ := fun h => he₂ (h ▸ he₁)
  have hex : ∃ e' : E, e' ≠ e := by
    by_cases h : e = e₁
    · exact ⟨e₂, fun h' => hne12 (h.symm.trans h'.symm)⟩
    · exact ⟨e₁, fun h' => h h'.symm⟩
  rcases hex with ⟨e', he'⟩
  have hpath := hAllConn.2 e (Finset.mem_univ e) e' (Finset.mem_univ e')
  cases hpath using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd rfl he'
  | head hstep _ =>
    rcases hstep.2.2 with ⟨l, hl⟩
    exact ⟨l, (Finset.mem_inter.mp hl).1⟩

/-- Boundary leg assignment on `{u, v}` sending `u ↦ i` and `v ↦ j` (for `u ≠ v`). -/
def twoPortAssign {L : Type} [DecidableEq L] {Dom : L → Type} {u v : L} (_huv : u ≠ v)
    (i : Dom u) (j : Dom v) : LegAssign Dom {u, v} :=
  fun l =>
    if hu : l.val = u then hu.symm ▸ i
    else
      have hv : l.val = v := by
        rcases Finset.mem_insert.mp l.2 with h1 | h2
        · exact absurd h1 hu
        · exact Finset.mem_singleton.mp h2
      hv.symm ▸ j

lemma twoPortAssign_u {L : Type} [DecidableEq L] {Dom : L → Type} {u v : L} (huv : u ≠ v)
    (i : Dom u) (j : Dom v) {hu : u ∈ ({u, v} : Finset L)} :
    twoPortAssign huv i j ⟨u, hu⟩ = i := by
  unfold twoPortAssign
  split_ifs with h
  · rfl
  · exact absurd rfl h

lemma twoPortAssign_v {L : Type} [DecidableEq L] {Dom : L → Type} {u v : L} (huv : u ≠ v)
    (i : Dom u) (j : Dom v) {hv : v ∈ ({u, v} : Finset L)} :
    twoPortAssign huv i j ⟨v, hv⟩ = j := by
  unfold twoPortAssign
  split_ifs with h
  · exact absurd h huv.symm
  · rfl

/-- Two-port readout matrix of sub-network `S` across distinct legs `u ≠ v`. -/
noncomputable def twoPortMat {K : Type} [Field K] {E L : Type} [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (S : Finset E) (u v : L) (huv : u ≠ v)
    (T : ∀ e : E, HNTensorK K Dom (inc e)) : Matrix (Dom u) (Dom v) K :=
  Matrix.of fun i j => evalSubTNK inc T S {u, v} (twoPortAssign huv i j)

/-! #### Core Operation 1: `localize_zero_outside` -/

/-- Set every factor outside `S` to `0`, leaving factors inside `S` unchanged. -/
def localizeZero {K : Type} [Field K] {E L : Type} [DecidableEq E]
    {Dom : L → Type} {inc : E → Finset L} (S : Finset E)
    (T : ∀ e : E, HNTensorK K Dom (inc e)) :
    ∀ e : E, HNTensorK K Dom (inc e) :=
  fun e x => if e ∈ S then T e x else 0

/-- **Core Operation 1 (`localize_zero_outside`):**
Zeroing all factors outside `S` preserves every sub-contraction with `A ⊆ S`, kills every
sub-contraction meeting `Sᶜ`, makes the full contraction `0` (when `S ≠ univ`), and leaves
`twoPortMat` unchanged. -/
theorem localize_zero_outside {K : Type} [Field K] {E L : Type}
    [Fintype E] [DecidableEq E] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (S : Finset E) (u v : L) (huv : u ≠ v)
    (hOut : ∃ e : E, e ∉ S)
    (T : ∀ e : E, HNTensorK K Dom (inc e)) :
    (∀ (A : Finset E) (O : Finset L), A ⊆ S →
      evalSubTNK inc (localizeZero S T) A O = evalSubTNK inc T A O) ∧
    (∀ (A : Finset E) (O : Finset L), (∃ e ∈ A, e ∉ S) →
      evalSubTNK inc (localizeZero S T) A O = 0) ∧
    evalFullTNK inc (localizeZero S T) ∅ = 0 ∧
    twoPortMat inc S u v huv (localizeZero S T) = twoPortMat inc S u v huv T := by
  have hSub : ∀ (A : Finset E) (O : Finset L), A ⊆ S →
      evalSubTNK inc (localizeZero S T) A O = evalSubTNK inc T A O := by
    intro A O hAS
    funext x
    unfold evalSubTNK
    apply Finset.sum_congr rfl; intro w _
    apply Finset.prod_congr rfl; intro e _
    simp only [localizeZero, hAS e.2, ↓reduceIte]
  have hKill : ∀ (A : Finset E) (O : Finset L), (∃ e ∈ A, e ∉ S) →
      evalSubTNK inc (localizeZero S T) A O = 0 := by
    intro A O ⟨e₀, he₀A, he₀nS⟩
    funext x
    unfold evalSubTNK
    apply Finset.sum_eq_zero; intro w _
    apply Finset.prod_eq_zero (Finset.mem_univ (⟨e₀, he₀A⟩ : A))
    simp only [localizeZero, he₀nS, ↓reduceIte]
  refine ⟨hSub, hKill, ?_, ?_⟩
  · rcases hOut with ⟨e₀, he₀⟩
    exact hKill Finset.univ ∅ ⟨e₀, Finset.mem_univ e₀, he₀⟩
  · ext i j
    simp only [twoPortMat, Matrix.of_apply]
    exact congrFun (hSub S {u, v} Finset.Subset.rfl) (twoPortAssign huv i j)

/-! #### Core Operation 2: `filter_open_port` (factored via single-port filtering) -/

/-- Replace the domain of a single leg `w` with `Dw'`. -/
def UpdateOneDom {L : Type} [DecidableEq L] (Dom : L → Type) (w : L) (Dw' : Type) (l : L) : Type :=
  if l = w then Dw' else Dom l

instance instFintypeUpdateOneDom {L : Type} [DecidableEq L] (Dom : L → Type)
    [∀ l, Fintype (Dom l)] (w : L) (Dw' : Type) [Fintype Dw'] (l : L) :
    Fintype (UpdateOneDom Dom w Dw' l) := by
  unfold UpdateOneDom; split_ifs <;> infer_instance

instance instDecidableEqUpdateOneDom {L : Type} [DecidableEq L] (Dom : L → Type)
    [∀ l, DecidableEq (Dom l)] (w : L) (Dw' : Type) [DecidableEq Dw'] (l : L) :
    DecidableEq (UpdateOneDom Dom w Dw' l) := by
  unfold UpdateOneDom; split_ifs <;> infer_instance

/-- Canonical equivalence `UpdateOneDom Dom w Dw' w ≃ Dw'`. -/
def updateOneDomSelf {L : Type} [DecidableEq L] (Dom : L → Type) (w : L) (Dw' : Type) :
    UpdateOneDom Dom w Dw' w ≃ Dw' :=
  Equiv.cast (by unfold UpdateOneDom; simp only [↓reduceIte])

/-- Canonical equivalence `UpdateOneDom Dom w Dw' l ≃ Dom l` for `l ≠ w`. -/
def updateOneDomNe {L : Type} [DecidableEq L] (Dom : L → Type) {w l : L} (Dw' : Type) (hl : l ≠ w) :
    UpdateOneDom Dom w Dw' l ≃ Dom l :=
  Equiv.cast (by unfold UpdateOneDom; simp only [hl, ↓reduceIte])

/-- Apply a linear filter `M : Matrix Dw' (Dom w) K` on leg `w` inside `S` (and zero outside `S`),
replacing leg `w`'s domain by `Dw'`. -/
noncomputable def filterSinglePort {K : Type} [Field K] {E L : Type}
    [DecidableEq E] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (S : Finset E) (w : L) (Dw' : Type)
    (M : Matrix Dw' (Dom w) K)
    (T : ∀ e : E, HNTensorK K Dom (inc e)) :
    ∀ e : E, HNTensorK K (UpdateOneDom Dom w Dw') (inc e) :=
  fun e y =>
    if _heS : e ∈ S then
      if hw : w ∈ inc e then
        ∑ i : Dom w,
          M (updateOneDomSelf Dom w Dw' (y ⟨w, hw⟩)) i *
          T e (fun l =>
            if hlw : l.val = w then hlw.symm ▸ i
            else updateOneDomNe Dom Dw' hlw (y l))
      else
        T e (fun l => updateOneDomNe Dom Dw' (fun (hlw : l.val = w) => hw (hlw ▸ l.2)) (y l))
    else 0

lemma evalSubTNK_filterSinglePort_of_not_subset {K : Type} [Field K] {E L : Type}
    [DecidableEq E] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (S : Finset E) (w : L) (Dw' : Type) [Fintype Dw']
    (M : Matrix Dw' (Dom w) K) (T : ∀ e : E, HNTensorK K Dom (inc e))
    {A : Finset E} {O : Finset L} (hOut : ∃ e ∈ A, e ∉ S) :
    evalSubTNK inc (filterSinglePort inc S w Dw' M T) A O = 0 := by
  rcases hOut with ⟨e₀, he₀A, he₀nS⟩
  funext x
  unfold evalSubTNK
  apply Finset.sum_eq_zero; intro wAss _
  apply Finset.prod_eq_zero (Finset.mem_univ (⟨e₀, he₀A⟩ : A))
  simp only [filterSinglePort, he₀nS, ↓reduceDIte]

lemma evalSubTNK_filterSinglePort_of_not_mem {K : Type} [Field K] {E L : Type}
    [DecidableEq E] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (S : Finset E) (w : L) (Dw' : Type) [Fintype Dw']
    (M : Matrix Dw' (Dom w) K) (T : ∀ e : E, HNTensorK K Dom (inc e))
    {A : Finset E} {O : Finset L} (hAS : A ⊆ S) (hOsub : O ⊆ A.biUnion inc)
    (hwNot : w ∉ A.biUnion inc) (x : LegAssign (UpdateOneDom Dom w Dw') O) :
    evalSubTNK inc (filterSinglePort inc S w Dw' M T) A O x =
      evalSubTNK inc T A O (fun l => updateOneDomNe Dom Dw'
        (fun (hlw : l.val = w) => hwNot (hlw ▸ hOsub l.2)) (x l)) := by
  unfold evalSubTNK
  let eW : LegAssign (UpdateOneDom Dom w Dw') ((A.biUnion inc) \ O) ≃
      LegAssign Dom ((A.biUnion inc) \ O) :=
    { toFun := fun wAss l =>
        updateOneDomNe Dom Dw' (fun (hlw : l.val = w) => hwNot (hlw ▸ (Finset.mem_sdiff.mp l.2).1)) (wAss l)
      invFun := fun wAss l =>
        (updateOneDomNe Dom Dw' (fun (hlw : l.val = w) => hwNot (hlw ▸ (Finset.mem_sdiff.mp l.2).1))).symm (wAss l)
      left_inv := fun wAss => by funext l; exact Equiv.symm_apply_apply _ _
      right_inv := fun wAss => by funext l; exact Equiv.apply_symm_apply _ _ }
  rw [← Equiv.sum_comp eW.symm]
  apply Finset.sum_congr rfl; intro wAss _
  apply Finset.prod_congr rfl; intro e _
  have heS : e.val ∈ S := hAS e.2
  have hwe : w ∉ inc e.val := fun h => hwNot (Finset.mem_biUnion.mpr ⟨e.val, e.2, h⟩)
  simp only [filterSinglePort, heS, hwe, ↓reduceDIte]
  apply congrArg (T e.val); funext l
  by_cases hlO : l.val ∈ O
  · simp only [hlO, ↓reduceDIte]
  · simp only [hlO, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk]
    exact Equiv.apply_symm_apply _ _

lemma evalSubTNK_filterSinglePort_of_open {K : Type} [Field K] {E L : Type}
    [DecidableEq E] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (S : Finset E) (w : L) (Dw' : Type) [Fintype Dw']
    (hUniq : ∃! e : E, e ∈ S ∧ w ∈ inc e)
    (M : Matrix Dw' (Dom w) K) (T : ∀ e : E, HNTensorK K Dom (inc e))
    {A : Finset E} {O : Finset L} (hAS : A ⊆ S)
    (hwA : w ∈ A.biUnion inc) (hwO : w ∈ O)
    (x : LegAssign (UpdateOneDom Dom w Dw') O) :
    evalSubTNK inc (filterSinglePort inc S w Dw' M T) A O x =
      ∑ i : Dom w,
        M (updateOneDomSelf Dom w Dw' (x ⟨w, hwO⟩)) i *
        evalSubTNK inc T A O (fun l =>
          if hlw : l.val = w then hlw.symm ▸ i
          else updateOneDomNe Dom Dw' hlw (x l)) := by
  rcases Finset.mem_biUnion.mp hwA with ⟨e₀, he₀A, hwe₀⟩
  have hOnly : ∀ e ∈ A, w ∈ inc e → e = e₀ := fun e heA hwe =>
    hUniq.unique ⟨hAS heA, hwe⟩ ⟨hAS he₀A, hwe₀⟩
  let eW : LegAssign (UpdateOneDom Dom w Dw') ((A.biUnion inc) \ O) ≃
      LegAssign Dom ((A.biUnion inc) \ O) :=
    { toFun := fun wAss l =>
        updateOneDomNe Dom Dw' (fun (hlw : l.val = w) => (Finset.mem_sdiff.mp l.2).2 (hlw.symm ▸ hwO)) (wAss l)
      invFun := fun wAss l =>
        (updateOneDomNe Dom Dw' (fun (hlw : l.val = w) => (Finset.mem_sdiff.mp l.2).2 (hlw.symm ▸ hwO))).symm (wAss l)
      left_inv := fun wAss => by funext l; exact Equiv.symm_apply_apply _ _
      right_inv := fun wAss => by funext l; exact Equiv.apply_symm_apply _ _ }
  unfold evalSubTNK
  rw [← Equiv.sum_comp eW.symm]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro wAss _
  let e₀Sub : A := ⟨e₀, he₀A⟩
  conv_lhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀Sub)]
  have hHead : filterSinglePort inc S w Dw' M T e₀Sub.val (fun l =>
        if h : l.val ∈ O then x ⟨l.val, h⟩
        else eW.symm wAss ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e₀Sub.val, e₀Sub.2, l.2⟩, h⟩⟩) =
      ∑ i : Dom w,
        M (updateOneDomSelf Dom w Dw' (x ⟨w, hwO⟩)) i *
        T e₀Sub.val (fun l =>
          if h : l.val ∈ O then
            (if hlw : l.val = w then hlw.symm ▸ i else updateOneDomNe Dom Dw' hlw (x ⟨l.val, h⟩))
          else wAss ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e₀Sub.val, e₀Sub.2, l.2⟩, h⟩⟩) := by
    simp only [filterSinglePort, hAS he₀A, hwe₀, ↓reduceDIte, hwO, e₀Sub]
    apply Finset.sum_congr rfl; intro i _
    congr 1
    apply congrArg (T e₀); funext l
    by_cases hlw : l.val = w
    · simp only [hlw, hwO, ↓reduceDIte]
    · by_cases hlO : l.val ∈ O
      · simp only [hlw, hlO, ↓reduceDIte]
      · simp only [hlw, hlO, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk]
        exact Equiv.apply_symm_apply _ _
  rw [hHead, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀Sub)]
  rw [mul_assoc]
  congr 1
  congr 1
  apply Finset.prod_congr rfl; intro e he
  have hne : e.val ≠ e₀ := fun h => (Finset.mem_erase.mp he).1 (Subtype.ext h)
  have hwe : w ∉ inc e.val := fun h => hne (hOnly e.val e.2 h)
  simp only [filterSinglePort, hAS e.2, hwe, ↓reduceDIte]
  apply congrArg (T e.val); funext l
  have hlw : l.val ≠ w := fun h => hwe (h ▸ l.2)
  by_cases hlO : l.val ∈ O
  · simp only [hlO, hlw, ↓reduceDIte]
  · simp only [hlO, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk]
    exact Equiv.apply_symm_apply _ _

lemma filterSinglePort_preserves_exactBoundary {K : Type} [Field K] {E L : Type}
    [DecidableEq E] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (S : Finset E) (w : L) (Dw' : Type) [Fintype Dw']
    (hUniq : ∃! e : E, e ∈ S ∧ w ∈ inc e)
    (hwOut : ∃ e : E, e ∉ S ∧ w ∈ inc e)
    (M : Matrix Dw' (Dom w) K)
    {T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e)}
    {A : Finset E} {O : Finset L}
    (hBdry : IsExactBoundary inc A O)
    (hEq : evalSubTNK inc T₁ A O = evalSubTNK inc T₂ A O) :
    evalSubTNK inc (filterSinglePort inc S w Dw' M T₁) A O =
      evalSubTNK inc (filterSinglePort inc S w Dw' M T₂) A O := by
  by_cases hAS : A ⊆ S
  · by_cases hwA : w ∈ A.biUnion inc
    · rcases hwOut with ⟨eOut, heOutnS, hweOut⟩
      have hwO : w ∈ O := (hBdry w).mpr ⟨hwA, eOut, fun h => heOutnS (hAS h), hweOut⟩
      funext x
      rw [evalSubTNK_filterSinglePort_of_open inc S w Dw' hUniq M T₁ hAS hwA hwO x,
          evalSubTNK_filterSinglePort_of_open inc S w Dw' hUniq M T₂ hAS hwA hwO x, hEq]
    · have hOsub : O ⊆ A.biUnion inc := fun l hl => ((hBdry l).mp hl).1
      funext x
      rw [evalSubTNK_filterSinglePort_of_not_mem inc S w Dw' M T₁ hAS hOsub hwA x,
          evalSubTNK_filterSinglePort_of_not_mem inc S w Dw' M T₂ hAS hOsub hwA x, hEq]
  · have hOut : ∃ e ∈ A, e ∉ S := by
      rw [Finset.subset_iff] at hAS
      push Not at hAS
      exact hAS
    rw [evalSubTNK_filterSinglePort_of_not_subset inc S w Dw' M T₁ hOut,
        evalSubTNK_filterSinglePort_of_not_subset inc S w Dw' M T₂ hOut]

lemma twoPortMat_filterSinglePort_left {K : Type} [Field K] {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    {inc : E → Finset L} {S : Finset E} {u v : L}
    (hTP : SingleIncidenceTwoPort inc S u v)
    (Du' : Type) [Fintype Du']
    (LM : Matrix Du' (Dom u) K)
    (T : ∀ e : E, HNTensorK K Dom (inc e))
    (i' : Du') (j : Dom v) :
    twoPortMat inc S u v hTP.uv_ne (filterSinglePort inc S u Du' LM T)
        ((updateOneDomSelf Dom u Du').symm i')
        ((updateOneDomNe Dom Du' hTP.uv_ne.symm).symm j) =
      (LM * twoPortMat inc S u v hTP.uv_ne T) i' j := by
  have huS : u ∈ S.biUnion inc := hTP.uv_subset_biUnion (Finset.mem_insert_self u {v})
  have huO : u ∈ ({u, v} : Finset L) := Finset.mem_insert_self u {v}
  simp only [twoPortMat, Matrix.of_apply, Matrix.mul_apply]
  rw [evalSubTNK_filterSinglePort_of_open inc S u Du' hTP.unique_u LM T Finset.Subset.rfl huS huO]
  apply Finset.sum_congr rfl; intro i _
  rw [twoPortAssign_u, Equiv.apply_symm_apply]
  congr 1
  apply congrArg (evalSubTNK inc T S {u, v}); funext ⟨lv, hlp⟩
  rcases Finset.mem_insert.mp hlp with hl | hl
  · subst hl
    simp only [↓reduceDIte]
    exact (twoPortAssign_u hTP.uv_ne i j).symm
  · have hlv : lv = v := Finset.mem_singleton.mp hl
    subst hlv
    simp only [hTP.uv_ne.symm, ↓reduceDIte]
    rw [twoPortAssign_v, Equiv.apply_symm_apply]
    exact (twoPortAssign_v hTP.uv_ne i j).symm

lemma twoPortMat_filterSinglePort_right {K : Type} [Field K] {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    {inc : E → Finset L} {S : Finset E} {u v : L}
    (hTP : SingleIncidenceTwoPort inc S u v)
    (Dv' : Type) [Fintype Dv']
    (RM : Matrix (Dom v) Dv' K)
    (T : ∀ e : E, HNTensorK K Dom (inc e))
    (i : Dom u) (j' : Dv') :
    twoPortMat inc S u v hTP.uv_ne (filterSinglePort inc S v Dv' RM.transpose T)
        ((updateOneDomNe Dom Dv' hTP.uv_ne).symm i)
        ((updateOneDomSelf Dom v Dv').symm j') =
      (twoPortMat inc S u v hTP.uv_ne T * RM) i j' := by
  have hvS : v ∈ S.biUnion inc :=
    hTP.uv_subset_biUnion (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  have hvO : v ∈ ({u, v} : Finset L) := Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  simp only [twoPortMat, Matrix.of_apply, Matrix.mul_apply]
  rw [evalSubTNK_filterSinglePort_of_open inc S v Dv' hTP.unique_v RM.transpose T Finset.Subset.rfl hvS hvO]
  apply Finset.sum_congr rfl; intro j _
  rw [twoPortAssign_v, Equiv.apply_symm_apply, Matrix.transpose_apply, mul_comm]
  congr 1
  apply congrArg (evalSubTNK inc T S {u, v}); funext ⟨lv, hlp⟩
  rcases Finset.mem_insert.mp hlp with hl | hl
  · subst hl
    simp only [hTP.uv_ne, ↓reduceDIte]
    rw [twoPortAssign_u, Equiv.apply_symm_apply]
    exact (twoPortAssign_u hTP.uv_ne i j).symm
  · have hlv : lv = v := Finset.mem_singleton.mp hl
    subst hlv
    simp only [↓reduceDIte]
    exact (twoPortAssign_v hTP.uv_ne i j).symm

/-- Updated leg domain replacing `u` by `Du'` and `v` by `Dv'`. -/
abbrev UpdateTwoDom {L : Type} [DecidableEq L] (Dom : L → Type) (u v : L) (Du' Dv' : Type) : L → Type :=
  UpdateOneDom (UpdateOneDom Dom u Du') v Dv'

/-- Equivalence `UpdateTwoDom Dom u v Du' Dv' u ≃ Du'` (when `u ≠ v`). -/
def updateTwoDomU {L : Type} [DecidableEq L] (Dom : L → Type) {u v : L} (huv : u ≠ v)
    (Du' Dv' : Type) : UpdateTwoDom Dom u v Du' Dv' u ≃ Du' :=
  (updateOneDomNe (UpdateOneDom Dom u Du') Dv' huv).trans (updateOneDomSelf Dom u Du')

/-- Equivalence `UpdateTwoDom Dom u v Du' Dv' v ≃ Dv'`. -/
def updateTwoDomV {L : Type} [DecidableEq L] (Dom : L → Type) (u v : L)
    (Du' Dv' : Type) : UpdateTwoDom Dom u v Du' Dv' v ≃ Dv' :=
  updateOneDomSelf (UpdateOneDom Dom u Du') v Dv'

/-- Two-sided open-port filter applying `LM : Matrix Du' (Dom u) K` at `u` and
`RM : Matrix (Dom v) Dv' K` at `v` inside `S`, zeroing all exterior factors. -/
noncomputable def filterOpenPort {K : Type} [Field K] {E L : Type}
    [DecidableEq E] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (S : Finset E) (u v : L) (huv : u ≠ v)
    (Du' Dv' : Type) [Fintype Du']
    (LM : Matrix Du' (Dom u) K) (RM : Matrix (Dom v) Dv' K)
    (T : ∀ e : E, HNTensorK K Dom (inc e)) :
    ∀ e : E, HNTensorK K (UpdateTwoDom Dom u v Du' Dv') (inc e) :=
  let RM' : Matrix (UpdateOneDom Dom u Du' v) Dv' K :=
    Matrix.of fun j j' => RM (updateOneDomNe Dom Du' huv.symm j) j'
  filterSinglePort inc S v Dv' RM'.transpose (filterSinglePort inc S u Du' LM T)

/-- **Core Operation 2 (`filter_open_port`):**
Applying linear filters `(LM, RM)` at the unique `u`- and `v`-incidences inside `S` (and zero
outside `S`) preserves EVERY exact-boundary premise equality, makes both full targets `0`,
and transforms `(twoPortMat T₁, twoPortMat T₂)` into `(LM * U * RM, LM * V * RM)`! -/
theorem filter_open_port {K : Type} [Field K] {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    {inc : E → Finset L} {S : Finset E} {u v : L}
    (hTP : SingleIncidenceTwoPort inc S u v)
    (Du' Dv' : Type) [Fintype Du'] [Fintype Dv']
    (LM : Matrix Du' (Dom u) K) (RM : Matrix (Dom v) Dv' K)
    (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e)) :
    (∀ (A : Finset E) (O : Finset L), IsExactBoundary inc A O →
      evalSubTNK inc T₁ A O = evalSubTNK inc T₂ A O →
      evalSubTNK inc (filterOpenPort inc S u v hTP.uv_ne Du' Dv' LM RM T₁) A O =
        evalSubTNK inc (filterOpenPort inc S u v hTP.uv_ne Du' Dv' LM RM T₂) A O) ∧
    evalFullTNK inc (filterOpenPort inc S u v hTP.uv_ne Du' Dv' LM RM T₁) ∅ = 0 ∧
    evalFullTNK inc (filterOpenPort inc S u v hTP.uv_ne Du' Dv' LM RM T₂) ∅ = 0 ∧
    (twoPortMat inc S u v hTP.uv_ne (filterOpenPort inc S u v hTP.uv_ne Du' Dv' LM RM T₁)).submatrix
      (updateTwoDomU Dom hTP.uv_ne Du' Dv').symm (updateTwoDomV Dom u v Du' Dv').symm =
      LM * twoPortMat inc S u v hTP.uv_ne T₁ * RM ∧
    (twoPortMat inc S u v hTP.uv_ne (filterOpenPort inc S u v hTP.uv_ne Du' Dv' LM RM T₂)).submatrix
      (updateTwoDomU Dom hTP.uv_ne Du' Dv').symm (updateTwoDomV Dom u v Du' Dv').symm =
      LM * twoPortMat inc S u v hTP.uv_ne T₂ * RM := by
  let RM' : Matrix (UpdateOneDom Dom u Du' v) Dv' K :=
    Matrix.of fun j j' => RM (updateOneDomNe Dom Du' hTP.uv_ne.symm j) j'
  have hMat : ∀ T : ∀ e : E, HNTensorK K Dom (inc e),
      (twoPortMat inc S u v hTP.uv_ne (filterOpenPort inc S u v hTP.uv_ne Du' Dv' LM RM T)).submatrix
        (updateTwoDomU Dom hTP.uv_ne Du' Dv').symm (updateTwoDomV Dom u v Du' Dv').symm =
        LM * twoPortMat inc S u v hTP.uv_ne T * RM := by
    intro T
    ext i' j'
    simp only [Matrix.submatrix_apply, filterOpenPort, updateTwoDomU, updateTwoDomV,
      Equiv.symm_trans_apply]
    rw [twoPortMat_filterSinglePort_right hTP Dv' RM' (filterSinglePort inc S u Du' LM T)]
    simp only [Matrix.mul_apply]
    rw [← Equiv.sum_comp (updateOneDomNe Dom Du' hTP.uv_ne.symm).symm]
    apply Finset.sum_congr rfl; intro j _
    rw [twoPortMat_filterSinglePort_left hTP Du' LM T i' j]
    simp only [RM', Matrix.of_apply, Equiv.apply_symm_apply, Matrix.mul_apply]
  have hFull : ∀ T : ∀ e : E, HNTensorK K Dom (inc e),
      evalFullTNK inc (filterOpenPort inc S u v hTP.uv_ne Du' Dv' LM RM T) ∅ = 0 := by
    intro T
    rcases hTP.out_nonempty with ⟨e₀, he₀⟩
    exact evalSubTNK_filterSinglePort_of_not_subset inc S v Dv' RM'.transpose
      (filterSinglePort inc S u Du' LM T) ⟨e₀, Finset.mem_univ e₀, he₀⟩
  refine ⟨?_, hFull T₁, hFull T₂, hMat T₁, hMat T₂⟩
  intro A O hBdry hEq
  have hMid := filterSinglePort_preserves_exactBoundary inc S u Du' hTP.unique_u hTP.u_out LM hBdry hEq
  exact filterSinglePort_preserves_exactBoundary inc S v Dv' hTP.unique_v hTP.v_out RM'.transpose hBdry hMid

/-! #### Core Operation 3: `connected_contract_blockSum` (and `blockCopy`) -/

/-- Direct-sum leg domain `Dom₁ l ⊕ Dom₂ l`. -/
abbrev DomSum {L : Type} (Dom₁ Dom₂ : L → Type) : L → Type :=
  fun l => Dom₁ l ⊕ Dom₂ l

/-- Summand tag of `α ⊕ β`: `false` for `inl`, `true` for `inr`. -/
def sumTag {α β : Type} : α ⊕ β → Bool
  | Sum.inl _ => false
  | Sum.inr _ => true

private def getInl {α β : Type} : ∀ x : α ⊕ β, sumTag x = false → α
  | Sum.inl a, _ => a
  | Sum.inr _, h => False.elim (Bool.false_ne_true.symm h)

private def getInr {α β : Type} : ∀ x : α ⊕ β, sumTag x = true → β
  | Sum.inl _, h => False.elim (Bool.false_ne_true h)
  | Sum.inr b, _ => b

private lemma inl_getInl {α β : Type} : ∀ (x : α ⊕ β) (h : sumTag x = false),
    Sum.inl (getInl x h) = x
  | Sum.inl _, _ => rfl
  | Sum.inr _, h => False.elim (Bool.false_ne_true.symm h)

private lemma inr_getInr {α β : Type} : ∀ (x : α ⊕ β) (h : sumTag x = true),
    Sum.inr (getInr x h) = x
  | Sum.inl _, h => False.elim (Bool.false_ne_true h)
  | Sum.inr _, _ => rfl

/-- Direct-sum block tensor on `DomSum Dom₁ Dom₂`: evaluates as `T₁` on pure-`inl` assignments,
as `T₂` on pure-`inr` assignments, and `0` on mixed assignments. -/
noncomputable def blockSum {K : Type} [Field K] {E L : Type} {Dom₁ Dom₂ : L → Type}
    {inc : E → Finset L}
    (T₁ : ∀ e : E, HNTensorK K Dom₁ (inc e))
    (T₂ : ∀ e : E, HNTensorK K Dom₂ (inc e)) :
    ∀ e : E, HNTensorK K (DomSum Dom₁ Dom₂) (inc e) :=
  fun e y =>
    if hL : ∀ l : inc e, sumTag (y l) = false then
      T₁ e (fun l => getInl (y l) (hL l))
    else if hR : ∀ l : inc e, sumTag (y l) = true then
      T₂ e (fun l => getInr (y l) (hR l))
    else 0

lemma blockSum_inl {K : Type} [Field K] {E L : Type} {Dom₁ Dom₂ : L → Type}
    {inc : E → Finset L}
    (T₁ : ∀ e : E, HNTensorK K Dom₁ (inc e))
    (T₂ : ∀ e : E, HNTensorK K Dom₂ (inc e))
    (e : E) (y₁ : LegAssign Dom₁ (inc e)) :
    blockSum T₁ T₂ e (fun l => Sum.inl (y₁ l)) = T₁ e y₁ := by
  unfold blockSum
  split_ifs with hL _
  · rfl
  · exact absurd (fun _ => rfl) hL
  · exact absurd (fun _ => rfl) hL

lemma blockSum_inr {K : Type} [Field K] {E L : Type} {Dom₁ Dom₂ : L → Type}
    {inc : E → Finset L}
    (T₁ : ∀ e : E, HNTensorK K Dom₁ (inc e))
    (T₂ : ∀ e : E, HNTensorK K Dom₂ (inc e))
    (e : E) (hne : (inc e).Nonempty) (y₂ : LegAssign Dom₂ (inc e)) :
    blockSum T₁ T₂ e (fun l => Sum.inr (y₂ l)) = T₂ e y₂ := by
  unfold blockSum
  rcases hne with ⟨l₀, hl₀⟩
  split_ifs with hL hR
  · exact absurd (hL ⟨l₀, hl₀⟩) Bool.false_ne_true.symm
  · rfl
  · exact absurd (fun _ => rfl) hR

lemma blockSum_ne_zero_const_tag {K : Type} [Field K] {E L : Type} {Dom₁ Dom₂ : L → Type}
    {inc : E → Finset L}
    {T₁ : ∀ e : E, HNTensorK K Dom₁ (inc e)}
    {T₂ : ∀ e : E, HNTensorK K Dom₂ (inc e)}
    {e : E} {y : LegAssign (DomSum Dom₁ Dom₂) (inc e)}
    (hne : blockSum T₁ T₂ e y ≠ 0) (l₁ l₂ : inc e) :
    sumTag (y l₁) = sumTag (y l₂) := by
  unfold blockSum at hne
  by_cases hL : ∀ l : inc e, sumTag (y l) = false
  · rw [hL l₁, hL l₂]
  · by_cases hR : ∀ l : inc e, sumTag (y l) = true
    · rw [hR l₁, hR l₂]
    · exfalso; simp only [hL, hR, ↓reduceDIte] at hne; exact hne rfl

private lemma blockSum_prod_ne_zero_const_tag {K : Type} [Field K] {E L : Type} [DecidableEq L]
    {Dom₁ Dom₂ : L → Type} {inc : E → Finset L}
    {T₁ : ∀ e : E, HNTensorK K Dom₁ (inc e)}
    {T₂ : ∀ e : E, HNTensorK K Dom₂ (inc e)}
    {A : Finset E} {O : Finset L}
    (hConn : IsFactorConn inc A) (hIncNE : ∀ e ∈ A, (inc e).Nonempty)
    (x : LegAssign (DomSum Dom₁ Dom₂) O)
    (w : LegAssign (DomSum Dom₁ Dom₂) ((A.biUnion inc) \ O))
    (hProd : (∏ e : A, blockSum T₁ T₂ e.val (fun l =>
      if h : l.val ∈ O then x ⟨l.val, h⟩
      else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) ≠ 0) :
    ∀ l₁ l₂ : A.biUnion inc,
      sumTag ((if h : l₁.val ∈ O then x ⟨l₁.val, h⟩
        else w ⟨l₁.val, Finset.mem_sdiff.mpr ⟨l₁.2, h⟩⟩) : DomSum Dom₁ Dom₂ l₁.val) =
      sumTag ((if h : l₂.val ∈ O then x ⟨l₂.val, h⟩
        else w ⟨l₂.val, Finset.mem_sdiff.mpr ⟨l₂.2, h⟩⟩) : DomSum Dom₁ Dom₂ l₂.val) := by
  let fTag : A.biUnion inc → Bool := fun l =>
    sumTag ((if h : l.val ∈ O then x ⟨l.val, h⟩
      else w ⟨l.val, Finset.mem_sdiff.mpr ⟨l.2, h⟩⟩) : DomSum Dom₁ Dom₂ l.val)
  have hFac : ∀ e : A, ∀ l₁ l₂ : inc e.val,
      fTag ⟨l₁.val, Finset.mem_biUnion.mpr ⟨e.val, e.2, l₁.2⟩⟩ =
      fTag ⟨l₂.val, Finset.mem_biUnion.mpr ⟨e.val, e.2, l₂.2⟩⟩ := by
    intro e l₁ l₂
    have hnz : blockSum T₁ T₂ e.val (fun l =>
        if h : l.val ∈ O then x ⟨l.val, h⟩
        else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) ≠ 0 := by
      intro h0
      exact hProd (Finset.prod_eq_zero (Finset.mem_univ e) h0)
    exact blockSum_ne_zero_const_tag hnz l₁ l₂
  let eTag : A → Bool := fun e =>
    fTag ⟨(hIncNE e.val e.2).choose,
      Finset.mem_biUnion.mpr ⟨e.val, e.2, (hIncNE e.val e.2).choose_spec⟩⟩
  have hMem : ∀ (e : A) (l : inc e.val),
      fTag ⟨l.val, Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩⟩ = eTag e := fun e l =>
    hFac e l ⟨(hIncNE e.val e.2).choose, (hIncNE e.val e.2).choose_spec⟩
  have hPath : ∀ {a b : E},
      Relation.ReflTransGen (fun u v => u ∈ A ∧ v ∈ A ∧ FactorAdj inc u v) a b →
      ∀ (ha : a ∈ A) (hb : b ∈ A), eTag ⟨a, ha⟩ = eTag ⟨b, hb⟩ := by
    intro a b hp
    induction hp with
    | refl => intro _ _; rfl
    | @tail u v _ huv ih =>
      intro ha hv
      rcases huv with ⟨huA, _, ⟨l₀, hl₀⟩⟩
      have hl₀u : l₀ ∈ inc u := (Finset.mem_inter.mp hl₀).1
      have hl₀v : l₀ ∈ inc v := (Finset.mem_inter.mp hl₀).2
      have h1 := ih ha huA
      have h2 := hMem ⟨u, huA⟩ ⟨l₀, hl₀u⟩
      have h3 := hMem ⟨v, hv⟩ ⟨l₀, hl₀v⟩
      exact h1.trans (h2.symm.trans h3)
  intro l₁ l₂
  rcases Finset.mem_biUnion.mp l₁.2 with ⟨e₁, he₁, hl₁⟩
  rcases Finset.mem_biUnion.mp l₂.2 with ⟨e₂, he₂, hl₂⟩
  calc fTag l₁ = eTag ⟨e₁, he₁⟩ := hMem ⟨e₁, he₁⟩ ⟨l₁.val, hl₁⟩
    _ = eTag ⟨e₂, he₂⟩ := hPath (hConn.2 e₁ he₁ e₂ he₂) he₁ he₂
    _ = fTag l₂ := (hMem ⟨e₂, he₂⟩ ⟨l₂.val, hl₂⟩).symm

/-- **Core Operation 3 (`connected_contract_blockSum`):**
For any factor-connected subset `A` whose factors each have at least one leg (`∀ e ∈ A, (inc e).Nonempty`),
`blockSum T₁ T₂` evaluates:
1. on `O = ∅` as the sum `evalSubTNK T₁ A ∅ + evalSubTNK T₂ A ∅`,
2. on `O.Nonempty` (`O ⊆ A.biUnion inc`) as `evalSubTNK T₁ A O` on pure-`inl`, `evalSubTNK T₂ A O` on
   pure-`inr`, and `0` on mixed open assignments! -/
theorem connected_contract_blockSum {K : Type} [Field K] {E L : Type} [DecidableEq L]
    {Dom₁ Dom₂ : L → Type} [∀ l, Fintype (Dom₁ l)] [∀ l, Fintype (Dom₂ l)]
    (inc : E → Finset L) (T₁ : ∀ e : E, HNTensorK K Dom₁ (inc e))
    (T₂ : ∀ e : E, HNTensorK K Dom₂ (inc e))
    (A : Finset E) (hConn : IsFactorConn inc A) (hIncNE : ∀ e ∈ A, (inc e).Nonempty) :
    (evalSubTNK inc (blockSum T₁ T₂) A ∅ emptyLegAssign =
      evalSubTNK inc T₁ A ∅ emptyLegAssign + evalSubTNK inc T₂ A ∅ emptyLegAssign) ∧
    (∀ (O : Finset L), O.Nonempty → O ⊆ A.biUnion inc →
      (∀ x₁ : LegAssign Dom₁ O,
        evalSubTNK inc (blockSum T₁ T₂) A O (fun l => Sum.inl (x₁ l)) =
          evalSubTNK inc T₁ A O x₁) ∧
      (∀ x₂ : LegAssign Dom₂ O,
        evalSubTNK inc (blockSum T₁ T₂) A O (fun l => Sum.inr (x₂ l)) =
          evalSubTNK inc T₂ A O x₂) ∧
      (∀ x : LegAssign (DomSum Dom₁ Dom₂) O,
        (∃ l₁ l₂ : O, sumTag (x l₁) ≠ sumTag (x l₂)) →
        evalSubTNK inc (blockSum T₁ T₂) A O x = 0)) := by
  have hInlInj : ∀ (W : Finset L),
      Function.Injective (fun (w₁ : LegAssign Dom₁ W) (l : W) => (Sum.inl (w₁ l) : DomSum Dom₁ Dom₂ l.val)) := by
    intro W w₁ w₂ h
    funext l
    exact Sum.inl.inj (congrFun h l)
  have hInrInj : ∀ (W : Finset L),
      Function.Injective (fun (w₂ : LegAssign Dom₂ W) (l : W) => (Sum.inr (w₂ l) : DomSum Dom₁ Dom₂ l.val)) := by
    intro W w₁ w₂ h
    funext l
    exact Sum.inr.inj (congrFun h l)
  constructor
  · -- Closed case `O = ∅`
    let W : Finset L := (A.biUnion inc) \ ∅
    have hWNE : W.Nonempty := by
      rcases hConn.1 with ⟨e₀, he₀⟩
      rcases hIncNE e₀ he₀ with ⟨l₀, hl₀⟩
      exact ⟨l₀, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e₀, he₀, hl₀⟩, Finset.notMem_empty l₀⟩⟩
    let inlW : LegAssign Dom₁ W → LegAssign (DomSum Dom₁ Dom₂) W := fun w₁ l => Sum.inl (w₁ l)
    let inrW : LegAssign Dom₂ W → LegAssign (DomSum Dom₁ Dom₂) W := fun w₂ l => Sum.inr (w₂ l)
    let S₁ : Finset (LegAssign (DomSum Dom₁ Dom₂) W) := Finset.univ.image inlW
    let S₂ : Finset (LegAssign (DomSum Dom₁ Dom₂) W) := Finset.univ.image inrW
    have hDisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rcases Finset.mem_image.mp hw1 with ⟨w₁, _, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨w₂, _, hEq⟩
      rcases hWNE with ⟨l₀, hl₀⟩
      have h0 := congrFun hEq ⟨l₀, hl₀⟩
      dsimp only [inlW, inrW] at h0
      cases h0
    unfold evalSubTNK
    rw [← Finset.sum_subset (Finset.subset_univ (S₁ ∪ S₂))]
    · rw [Finset.sum_union hDisj,
          Finset.sum_image (fun a _ b _ h => hInlInj W h),
          Finset.sum_image (fun a _ b _ h => hInrInj W h)]
      congr 1
      · apply Finset.sum_congr rfl; intro w₁ _
        apply Finset.prod_congr rfl; intro e _
        have hArg : (fun l : inc e.val =>
              if h : l.val ∈ (∅ : Finset L) then emptyLegAssign (Dom := DomSum Dom₁ Dom₂) ⟨l.val, h⟩
              else inlW w₁ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) =
            (fun l : inc e.val => (Sum.inl (
              if h : l.val ∈ (∅ : Finset L) then emptyLegAssign (Dom := Dom₁) ⟨l.val, h⟩
              else w₁ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) :
              DomSum Dom₁ Dom₂ l.val)) := by
          funext l; simp only [Finset.notMem_empty, ↓reduceDIte, inlW]
        rw [hArg, blockSum_inl]
      · apply Finset.sum_congr rfl; intro w₂ _
        apply Finset.prod_congr rfl; intro e _
        have hArg : (fun l : inc e.val =>
              if h : l.val ∈ (∅ : Finset L) then emptyLegAssign (Dom := DomSum Dom₁ Dom₂) ⟨l.val, h⟩
              else inrW w₂ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) =
            (fun l : inc e.val => (Sum.inr (
              if h : l.val ∈ (∅ : Finset L) then emptyLegAssign (Dom := Dom₂) ⟨l.val, h⟩
              else w₂ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) :
              DomSum Dom₁ Dom₂ l.val)) := by
          funext l; simp only [Finset.notMem_empty, ↓reduceDIte, inrW]
        rw [hArg, blockSum_inr T₁ T₂ e.val (hIncNE e.val e.2)]
    · intro w _ hwNot
      by_contra hnz
      have hConst := blockSum_prod_ne_zero_const_tag hConn hIncNE emptyLegAssign w hnz
      rcases hWNE with ⟨l₀, hl₀⟩
      have hl₀U : l₀ ∈ A.biUnion inc := (Finset.mem_sdiff.mp hl₀).1
      cases ht : sumTag (w ⟨l₀, hl₀⟩)
      · apply hwNot
        have hAllF : ∀ l : W, sumTag (w l) = false := fun l => by
          have hc := hConst ⟨l.val, (Finset.mem_sdiff.mp l.2).1⟩ ⟨l₀, hl₀U⟩
          simp only [Finset.notMem_empty, ↓reduceDIte] at hc
          exact hc.trans ht
        refine Finset.mem_union_left S₂ (Finset.mem_image.mpr ⟨fun l => getInl (w l) (hAllF l),
          Finset.mem_univ _, ?_⟩)
        funext l
        exact inl_getInl (w l) (hAllF l)
      · apply hwNot
        have hAllT : ∀ l : W, sumTag (w l) = true := fun l => by
          have hc := hConst ⟨l.val, (Finset.mem_sdiff.mp l.2).1⟩ ⟨l₀, hl₀U⟩
          simp only [Finset.notMem_empty, ↓reduceDIte] at hc
          exact hc.trans ht
        refine Finset.mem_union_right S₁ (Finset.mem_image.mpr ⟨fun l => getInr (w l) (hAllT l),
          Finset.mem_univ _, ?_⟩)
        funext l
        exact inr_getInr (w l) (hAllT l)
  · -- Open case `O.Nonempty`
    intro O hONE hOsub
    let W : Finset L := (A.biUnion inc) \ O
    let inlW : LegAssign Dom₁ W → LegAssign (DomSum Dom₁ Dom₂) W := fun w₁ l => Sum.inl (w₁ l)
    let inrW : LegAssign Dom₂ W → LegAssign (DomSum Dom₁ Dom₂) W := fun w₂ l => Sum.inr (w₂ l)
    refine ⟨?_, ?_, ?_⟩
    · -- Pure `inl`
      intro x₁
      unfold evalSubTNK
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image inlW))]
      · rw [Finset.sum_image (fun a _ b _ h => hInlInj W h)]
        apply Finset.sum_congr rfl; intro w₁ _
        apply Finset.prod_congr rfl; intro e _
        have hArg : (fun l : inc e.val =>
              if h : l.val ∈ O then (Sum.inl (x₁ ⟨l.val, h⟩) : DomSum Dom₁ Dom₂ l.val)
              else inlW w₁ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) =
            (fun l : inc e.val => Sum.inl (
              if h : l.val ∈ O then x₁ ⟨l.val, h⟩
              else w₁ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) := by
          funext l; by_cases h : l.val ∈ O <;> simp only [h, ↓reduceDIte, inlW]
        rw [hArg, blockSum_inl]
      · intro w _ hwNot
        by_contra hnz
        have hConst := blockSum_prod_ne_zero_const_tag hConn hIncNE (fun l => Sum.inl (x₁ l)) w hnz
        rcases hONE with ⟨l₀, hl₀O⟩
        have hAllF : ∀ l : W, sumTag (w l) = false := fun l => by
          have hc := hConst ⟨l.val, (Finset.mem_sdiff.mp l.2).1⟩ ⟨l₀, hOsub hl₀O⟩
          have hnO : l.val ∉ O := (Finset.mem_sdiff.mp l.2).2
          simp only [hnO, hl₀O, ↓reduceDIte] at hc
          exact hc
        apply hwNot
        refine Finset.mem_image.mpr ⟨fun l => getInl (w l) (hAllF l), Finset.mem_univ _, ?_⟩
        funext l
        exact inl_getInl (w l) (hAllF l)
    · -- Pure `inr`
      intro x₂
      unfold evalSubTNK
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image inrW))]
      · rw [Finset.sum_image (fun a _ b _ h => hInrInj W h)]
        apply Finset.sum_congr rfl; intro w₂ _
        apply Finset.prod_congr rfl; intro e _
        have hArg : (fun l : inc e.val =>
              if h : l.val ∈ O then (Sum.inr (x₂ ⟨l.val, h⟩) : DomSum Dom₁ Dom₂ l.val)
              else inrW w₂ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) =
            (fun l : inc e.val => Sum.inr (
              if h : l.val ∈ O then x₂ ⟨l.val, h⟩
              else w₂ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) := by
          funext l; by_cases h : l.val ∈ O <;> simp only [h, ↓reduceDIte, inrW]
        rw [hArg, blockSum_inr T₁ T₂ e.val (hIncNE e.val e.2)]
      · intro w _ hwNot
        by_contra hnz
        have hConst := blockSum_prod_ne_zero_const_tag hConn hIncNE (fun l => Sum.inr (x₂ l)) w hnz
        rcases hONE with ⟨l₀, hl₀O⟩
        have hAllT : ∀ l : W, sumTag (w l) = true := fun l => by
          have hc := hConst ⟨l.val, (Finset.mem_sdiff.mp l.2).1⟩ ⟨l₀, hOsub hl₀O⟩
          have hnO : l.val ∉ O := (Finset.mem_sdiff.mp l.2).2
          simp only [hnO, hl₀O, ↓reduceDIte] at hc
          exact hc
        apply hwNot
        refine Finset.mem_image.mpr ⟨fun l => getInr (w l) (hAllT l), Finset.mem_univ _, ?_⟩
        funext l
        exact inr_getInr (w l) (hAllT l)
    · -- Mixed open assignment
      intro x ⟨l₁, l₂, hne⟩
      unfold evalSubTNK
      apply Finset.sum_eq_zero; intro w _
      by_contra hnz
      have hConst := blockSum_prod_ne_zero_const_tag hConn hIncNE x w hnz
      have hc := hConst ⟨l₁.val, hOsub l₁.2⟩ ⟨l₂.val, hOsub l₂.2⟩
      simp only [l₁.2, l₂.2, ↓reduceDIte] at hc
      exact hne hc

/-- `blockSum` preserves agreement on every factor-connected exact-boundary premise. -/
lemma blockSum_preserves_prem {K : Type} [Field K] {E L : Type} [DecidableEq L]
    {Dom₁ Dom₂ : L → Type} [∀ l, Fintype (Dom₁ l)] [∀ l, Fintype (Dom₂ l)]
    (inc : E → Finset L)
    (T₁₁ T₂₁ : ∀ e : E, HNTensorK K Dom₁ (inc e))
    (T₁₂ T₂₂ : ∀ e : E, HNTensorK K Dom₂ (inc e))
    {A : Finset E} {O : Finset L}
    (hConn : IsFactorConn inc A) (hIncNE : ∀ e ∈ A, (inc e).Nonempty)
    (hOsub : O ⊆ A.biUnion inc)
    (hEq₁ : evalSubTNK inc T₁₁ A O = evalSubTNK inc T₂₁ A O)
    (hEq₂ : evalSubTNK inc T₁₂ A O = evalSubTNK inc T₂₂ A O) :
    evalSubTNK inc (blockSum T₁₁ T₁₂) A O = evalSubTNK inc (blockSum T₂₁ T₂₂) A O := by
  have h1 := connected_contract_blockSum inc T₁₁ T₁₂ A hConn hIncNE
  have h2 := connected_contract_blockSum inc T₂₁ T₂₂ A hConn hIncNE
  by_cases hO : O = ∅
  · subst hO
    funext x
    rw [legAssign_empty_eq x, h1.1, h2.1, congrFun hEq₁ emptyLegAssign, congrFun hEq₂ emptyLegAssign]
  · have hONE : O.Nonempty := Finset.nonempty_iff_ne_empty.mpr hO
    have h1O := h1.2 O hONE hOsub
    have h2O := h2.2 O hONE hOsub
    funext x
    by_cases hAllL : ∀ l : O, sumTag (x l) = false
    · let x₁ : LegAssign Dom₁ O := fun l => getInl (x l) (hAllL l)
      have hx : x = fun l => Sum.inl (x₁ l) := by
        funext l; exact (inl_getInl (x l) (hAllL l)).symm
      rw [hx, h1O.1 x₁, h2O.1 x₁, hEq₁]
    · by_cases hAllR : ∀ l : O, sumTag (x l) = true
      · let x₂ : LegAssign Dom₂ O := fun l => getInr (x l) (hAllR l)
        have hx : x = fun l => Sum.inr (x₂ l) := by
          funext l; exact (inr_getInr (x l) (hAllR l)).symm
        rw [hx, h1O.2.1 x₂, h2O.2.1 x₂, hEq₂]
      · push Not at hAllL hAllR
        rcases hAllL with ⟨l₁, hl₁⟩
        rcases hAllR with ⟨l₂, hl₂⟩
        have hMix : sumTag (x l₁) ≠ sumTag (x l₂) := by
          cases h1t : sumTag (x l₁) <;> cases h2t : sumTag (x l₂)
          · exact absurd h1t hl₁
          · exact Bool.false_ne_true
          · exact Bool.false_ne_true.symm
          · exact absurd h2t hl₂
        rw [h1O.2.2 x ⟨l₁, l₂, hMix⟩, h2O.2.2 x ⟨l₁, l₂, hMix⟩]

/-- `twoPortMat` of a `blockSum` is the exact block-diagonal matrix `Matrix.fromBlocks U₁ 0 0 U₂`. -/
lemma twoPortMat_blockSum {K : Type} [Field K] {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {Dom₁ Dom₂ : L → Type} [∀ l, Fintype (Dom₁ l)] [∀ l, Fintype (Dom₂ l)]
    {inc : E → Finset L} {S : Finset E} {u v : L}
    (hTP : SingleIncidenceTwoPort inc S u v)
    (hIncNE : ∀ e ∈ S, (inc e).Nonempty)
    (T₁ : ∀ e : E, HNTensorK K Dom₁ (inc e))
    (T₂ : ∀ e : E, HNTensorK K Dom₂ (inc e)) :
    twoPortMat inc S u v hTP.uv_ne (blockSum T₁ T₂) =
      Matrix.fromBlocks (twoPortMat inc S u v hTP.uv_ne T₁) 0 0
        (twoPortMat inc S u v hTP.uv_ne T₂) := by
  have hBC := (connected_contract_blockSum inc T₁ T₂ S hTP.conn hIncNE).2
    {u, v} (Finset.insert_nonempty u {v}) hTP.uv_subset_biUnion
  ext i j
  simp only [twoPortMat, Matrix.of_apply]
  cases i with
  | inl i₁ =>
    cases j with
    | inl j₁ =>
      have hArg : twoPortAssign (Dom := DomSum Dom₁ Dom₂) hTP.uv_ne (Sum.inl i₁) (Sum.inl j₁) =
          fun l => (Sum.inl (twoPortAssign (Dom := Dom₁) hTP.uv_ne i₁ j₁ l) : DomSum Dom₁ Dom₂ l.val) := by
        funext ⟨lv, hlp⟩
        rcases Finset.mem_insert.mp hlp with hl | hl
        · subst hl; simp only [twoPortAssign_u]
        · have hlv : lv = v := Finset.mem_singleton.mp hl
          subst hlv; simp only [twoPortAssign_v]
      rw [hArg, hBC.1]; rfl
    | inr j₂ =>
      have hMix : ∃ l₁ l₂ : ({u, v} : Finset L),
          sumTag (twoPortAssign (Dom := DomSum Dom₁ Dom₂) hTP.uv_ne (Sum.inl i₁) (Sum.inr j₂) l₁) ≠
          sumTag (twoPortAssign (Dom := DomSum Dom₁ Dom₂) hTP.uv_ne (Sum.inl i₁) (Sum.inr j₂) l₂) := by
        refine ⟨⟨u, Finset.mem_insert_self u {v}⟩,
          ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩, ?_⟩
        rw [twoPortAssign_u, twoPortAssign_v]
        exact Bool.false_ne_true
      rw [hBC.2.2 _ hMix]; rfl
  | inr i₂ =>
    cases j with
    | inl j₁ =>
      have hMix : ∃ l₁ l₂ : ({u, v} : Finset L),
          sumTag (twoPortAssign (Dom := DomSum Dom₁ Dom₂) hTP.uv_ne (Sum.inr i₂) (Sum.inl j₁) l₁) ≠
          sumTag (twoPortAssign (Dom := DomSum Dom₁ Dom₂) hTP.uv_ne (Sum.inr i₂) (Sum.inl j₁) l₂) := by
        refine ⟨⟨u, Finset.mem_insert_self u {v}⟩,
          ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩, ?_⟩
        rw [twoPortAssign_u, twoPortAssign_v]
        exact Bool.false_ne_true.symm
      rw [hBC.2.2 _ hMix]; rfl
    | inr j₂ =>
      have hArg : twoPortAssign (Dom := DomSum Dom₁ Dom₂) hTP.uv_ne (Sum.inr i₂) (Sum.inr j₂) =
          fun l => (Sum.inr (twoPortAssign (Dom := Dom₂) hTP.uv_ne i₂ j₂ l) : DomSum Dom₁ Dom₂ l.val) := by
        funext ⟨lv, hlp⟩
        rcases Finset.mem_insert.mp hlp with hl | hl
        · subst hl; simp only [twoPortAssign_u]
        · have hlv : lv = v := Finset.mem_singleton.mp hl
          subst hlv; simp only [twoPortAssign_v]
      rw [hArg, hBC.2.1]; rfl

/-- `N`-fold diagonal block copy on leg domain `fun l => N × Dom l`. -/
noncomputable def blockCopy {K : Type} [Field K] {E L : Type} {Dom : L → Type}
    {inc : E → Finset L} (N : Type) [DecidableEq N]
    (T : ∀ e : E, HNTensorK K Dom (inc e)) :
    ∀ e : E, HNTensorK K (fun l => N × Dom l) (inc e) :=
  fun e y =>
    if ∀ l₁ l₂ : inc e, (y l₁).1 = (y l₂).1 then T e (fun l => (y l).2) else 0

private lemma blockCopy_prod_ne_zero_const_fst {K : Type} [Field K] {E L : Type} [DecidableEq L]
    {Dom : L → Type} {inc : E → Finset L} {N : Type} [DecidableEq N]
    {T : ∀ e : E, HNTensorK K Dom (inc e)}
    {A : Finset E} {O : Finset L}
    (hConn : IsFactorConn inc A) (hIncNE : ∀ e ∈ A, (inc e).Nonempty)
    (x : LegAssign (fun l => N × Dom l) O)
    (w : LegAssign (fun l => N × Dom l) ((A.biUnion inc) \ O))
    (hProd : (∏ e : A, blockCopy N T e.val (fun l =>
      if h : l.val ∈ O then x ⟨l.val, h⟩
      else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) ≠ 0) :
    ∀ l₁ l₂ : A.biUnion inc,
      ((if h : l₁.val ∈ O then x ⟨l₁.val, h⟩
        else w ⟨l₁.val, Finset.mem_sdiff.mpr ⟨l₁.2, h⟩⟩) : N × Dom l₁.val).1 =
      ((if h : l₂.val ∈ O then x ⟨l₂.val, h⟩
        else w ⟨l₂.val, Finset.mem_sdiff.mpr ⟨l₂.2, h⟩⟩) : N × Dom l₂.val).1 := by
  let fIdx : A.biUnion inc → N := fun l =>
    ((if h : l.val ∈ O then x ⟨l.val, h⟩
      else w ⟨l.val, Finset.mem_sdiff.mpr ⟨l.2, h⟩⟩) : N × Dom l.val).1
  have hFac : ∀ e : A, ∀ l₁ l₂ : inc e.val,
      fIdx ⟨l₁.val, Finset.mem_biUnion.mpr ⟨e.val, e.2, l₁.2⟩⟩ =
      fIdx ⟨l₂.val, Finset.mem_biUnion.mpr ⟨e.val, e.2, l₂.2⟩⟩ := by
    intro e l₁ l₂
    have hnz : blockCopy N T e.val (fun l =>
        if h : l.val ∈ O then x ⟨l.val, h⟩
        else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) ≠ 0 := by
      intro h0
      exact hProd (Finset.prod_eq_zero (Finset.mem_univ e) h0)
    unfold blockCopy at hnz
    by_cases hC : ∀ a b : inc e.val,
        fIdx ⟨a.val, Finset.mem_biUnion.mpr ⟨e.val, e.2, a.2⟩⟩ =
        fIdx ⟨b.val, Finset.mem_biUnion.mpr ⟨e.val, e.2, b.2⟩⟩
    · exact hC l₁ l₂
    · exfalso; simp only [fIdx] at hC; simp only [hC, ↓reduceIte] at hnz; exact hnz rfl
  let eIdx : A → N := fun e =>
    fIdx ⟨(hIncNE e.val e.2).choose,
      Finset.mem_biUnion.mpr ⟨e.val, e.2, (hIncNE e.val e.2).choose_spec⟩⟩
  have hMem : ∀ (e : A) (l : inc e.val),
      fIdx ⟨l.val, Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩⟩ = eIdx e := fun e l =>
    hFac e l ⟨(hIncNE e.val e.2).choose, (hIncNE e.val e.2).choose_spec⟩
  have hPath : ∀ {a b : E},
      Relation.ReflTransGen (fun u v => u ∈ A ∧ v ∈ A ∧ FactorAdj inc u v) a b →
      ∀ (ha : a ∈ A) (hb : b ∈ A), eIdx ⟨a, ha⟩ = eIdx ⟨b, hb⟩ := by
    intro a b hp
    induction hp with
    | refl => intro _ _; rfl
    | @tail u v _ huv ih =>
      intro ha hv
      rcases huv with ⟨huA, _, ⟨l₀, hl₀⟩⟩
      have h1 := ih ha huA
      have h2 := hMem ⟨u, huA⟩ ⟨l₀, (Finset.mem_inter.mp hl₀).1⟩
      have h3 := hMem ⟨v, hv⟩ ⟨l₀, (Finset.mem_inter.mp hl₀).2⟩
      exact h1.trans (h2.symm.trans h3)
  intro l₁ l₂
  rcases Finset.mem_biUnion.mp l₁.2 with ⟨e₁, he₁, hl₁⟩
  rcases Finset.mem_biUnion.mp l₂.2 with ⟨e₂, he₂, hl₂⟩
  calc fIdx l₁ = eIdx ⟨e₁, he₁⟩ := hMem ⟨e₁, he₁⟩ ⟨l₁.val, hl₁⟩
    _ = eIdx ⟨e₂, he₂⟩ := hPath (hConn.2 e₁ he₁ e₂ he₂) he₁ he₂
    _ = fIdx l₂ := (hMem ⟨e₂, he₂⟩ ⟨l₂.val, hl₂⟩).symm

lemma connected_contract_blockCopy {K : Type} [Field K] {E L : Type} [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (N : Type) [Fintype N] [DecidableEq N]
    (inc : E → Finset L) (T : ∀ e : E, HNTensorK K Dom (inc e))
    (A : Finset E) (hConn : IsFactorConn inc A) (hIncNE : ∀ e ∈ A, (inc e).Nonempty) :
    (evalSubTNK inc (blockCopy N T) A ∅ emptyLegAssign =
      (Fintype.card N : K) * evalSubTNK inc T A ∅ emptyLegAssign) ∧
    (∀ (O : Finset L), O.Nonempty → O ⊆ A.biUnion inc →
      ∀ x : LegAssign (fun l => N × Dom l) O,
        evalSubTNK inc (blockCopy N T) A O x =
          if ∀ l₁ l₂ : O, (x l₁).1 = (x l₂).1 then
            evalSubTNK inc T A O (fun l => (x l).2)
          else 0) := by
  constructor
  · let W : Finset L := (A.biUnion inc) \ ∅
    have hWNE : W.Nonempty := by
      rcases hConn.1 with ⟨e₀, he₀⟩
      rcases hIncNE e₀ he₀ with ⟨l₀, hl₀⟩
      exact ⟨l₀, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e₀, he₀, hl₀⟩, Finset.notMem_empty l₀⟩⟩
    let mkW : N × LegAssign Dom W → LegAssign (fun l => N × Dom l) W :=
      fun p l => (p.1, p.2 l)
    have hInj : Function.Injective mkW := by
      rintro ⟨k₁, w₁⟩ ⟨k₂, w₂⟩ h
      rcases hWNE with ⟨l₀, hl₀⟩
      have hk : k₁ = k₂ := congrArg Prod.fst (congrFun h ⟨l₀, hl₀⟩)
      have hw : w₁ = w₂ := by funext l; exact congrArg Prod.snd (congrFun h l)
      exact Prod.ext hk hw
    unfold evalSubTNK
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mkW))]
    · rw [Finset.sum_image (fun a _ b _ h => hInj h), Fintype.sum_prod_type]
      have hInner : ∀ k : N,
          (∑ w : LegAssign Dom W,
            ∏ e : A, blockCopy N T e.val (fun l =>
              if h : l.val ∈ (∅ : Finset L) then emptyLegAssign (Dom := fun l => N × Dom l) ⟨l.val, h⟩
              else mkW (k, w) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
          ∑ w : LegAssign Dom W,
            ∏ e : A, T e.val (fun l =>
              if h : l.val ∈ (∅ : Finset L) then emptyLegAssign (Dom := Dom) ⟨l.val, h⟩
              else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) := by
        intro k
        apply Finset.sum_congr rfl; intro w _
        apply Finset.prod_congr rfl; intro e _
        unfold blockCopy
        have hEq : ∀ l₁ l₂ : inc e.val,
            ((if h : l₁.val ∈ (∅ : Finset L) then emptyLegAssign (Dom := fun l => N × Dom l) ⟨l₁.val, h⟩
              else mkW (k, w) ⟨l₁.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l₁.2⟩, h⟩⟩) :
              N × Dom l₁.val).1 =
            ((if h : l₂.val ∈ (∅ : Finset L) then emptyLegAssign (Dom := fun l => N × Dom l) ⟨l₂.val, h⟩
              else mkW (k, w) ⟨l₂.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l₂.2⟩, h⟩⟩) :
              N × Dom l₂.val).1 := by
          intro l₁ l₂; simp only [Finset.notMem_empty, ↓reduceDIte, mkW]
        split_ifs with hC
        · apply congrArg (T e.val); funext l
          simp only [Finset.notMem_empty, ↓reduceDIte, mkW]
        · exact absurd hEq hC
      simp_rw [hInner]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · intro w _ hwNot
      by_contra hnz
      have hConst := blockCopy_prod_ne_zero_const_fst hConn hIncNE emptyLegAssign w hnz
      rcases hWNE with ⟨l₀, hl₀⟩
      have hl₀U : l₀ ∈ A.biUnion inc := (Finset.mem_sdiff.mp hl₀).1
      apply hwNot
      refine Finset.mem_image.mpr ⟨((w ⟨l₀, hl₀⟩).1, fun l => (w l).2), Finset.mem_univ _, ?_⟩
      funext l
      dsimp only [mkW]
      have hc := hConst ⟨l.val, (Finset.mem_sdiff.mp l.2).1⟩ ⟨l₀, hl₀U⟩
      simp only [Finset.notMem_empty, ↓reduceDIte] at hc
      exact Prod.ext hc.symm rfl
  · intro O hONE hOsub x
    let W : Finset L := (A.biUnion inc) \ O
    split_ifs with hConstX
    · rcases hONE with ⟨l₀, hl₀O⟩
      let k₀ : N := (x ⟨l₀, hl₀O⟩).1
      let mkW : LegAssign Dom W → LegAssign (fun l => N × Dom l) W :=
        fun w l => (k₀, w l)
      have hInj : Function.Injective mkW := by
        intro w₁ w₂ h; funext l; exact congrArg Prod.snd (congrFun h l)
      unfold evalSubTNK
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mkW))]
      · rw [Finset.sum_image (fun a _ b _ h => hInj h)]
        apply Finset.sum_congr rfl; intro w _
        apply Finset.prod_congr rfl; intro e _
        unfold blockCopy
        have hEq : ∀ l₁ l₂ : inc e.val,
            ((if h : l₁.val ∈ O then x ⟨l₁.val, h⟩
              else mkW w ⟨l₁.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l₁.2⟩, h⟩⟩) :
              N × Dom l₁.val).1 =
            ((if h : l₂.val ∈ O then x ⟨l₂.val, h⟩
              else mkW w ⟨l₂.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l₂.2⟩, h⟩⟩) :
              N × Dom l₂.val).1 := by
          intro l₁ l₂
          by_cases h1 : l₁.val ∈ O <;> by_cases h2 : l₂.val ∈ O <;>
            simp only [h1, h2, ↓reduceDIte, mkW]
          · exact hConstX ⟨l₁.val, h1⟩ ⟨l₂.val, h2⟩
          · exact hConstX ⟨l₁.val, h1⟩ ⟨l₀, hl₀O⟩
          · exact (hConstX ⟨l₂.val, h2⟩ ⟨l₀, hl₀O⟩).symm
        split_ifs with hC
        · apply congrArg (T e.val); funext l
          by_cases h : l.val ∈ O <;> simp only [h, ↓reduceDIte, mkW]
        · exact absurd hEq hC
      · intro w _ hwNot
        by_contra hnz
        have hConst := blockCopy_prod_ne_zero_const_fst hConn hIncNE x w hnz
        apply hwNot
        refine Finset.mem_image.mpr ⟨fun l => (w l).2, Finset.mem_univ _, ?_⟩
        funext l
        dsimp only [mkW]
        have hc := hConst ⟨l.val, (Finset.mem_sdiff.mp l.2).1⟩ ⟨l₀, hOsub hl₀O⟩
        have hnO : l.val ∉ O := (Finset.mem_sdiff.mp l.2).2
        simp only [hnO, hl₀O, ↓reduceDIte] at hc
        exact Prod.ext hc.symm rfl
    · push Not at hConstX
      rcases hConstX with ⟨l₁, l₂, hne⟩
      unfold evalSubTNK
      apply Finset.sum_eq_zero; intro w _
      by_contra hnz
      have hConst := blockCopy_prod_ne_zero_const_fst hConn hIncNE x w hnz
      have hc := hConst ⟨l₁.val, hOsub l₁.2⟩ ⟨l₂.val, hOsub l₂.2⟩
      simp only [l₁.2, l₂.2, ↓reduceDIte] at hc
      exact hne hc

lemma blockCopy_preserves_prem {K : Type} [Field K] {E L : Type} [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (N : Type) [Fintype N] [DecidableEq N]
    (inc : E → Finset L) (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e))
    {A : Finset E} {O : Finset L}
    (hConn : IsFactorConn inc A) (hIncNE : ∀ e ∈ A, (inc e).Nonempty)
    (hOsub : O ⊆ A.biUnion inc)
    (hEq : evalSubTNK inc T₁ A O = evalSubTNK inc T₂ A O) :
    evalSubTNK inc (blockCopy N T₁) A O = evalSubTNK inc (blockCopy N T₂) A O := by
  have h1 := connected_contract_blockCopy N inc T₁ A hConn hIncNE
  have h2 := connected_contract_blockCopy N inc T₂ A hConn hIncNE
  by_cases hO : O = ∅
  · subst hO
    funext x
    rw [legAssign_empty_eq x, h1.1, h2.1, congrFun hEq emptyLegAssign]
  · have hONE : O.Nonempty := Finset.nonempty_iff_ne_empty.mpr hO
    funext x
    rw [h1.2 O hONE hOsub x, h2.2 O hONE hOsub x, hEq]

/-! #### Core Operation 4: `twoPort_null_pair_universal` -/

/-- **Core Operation 4 (`twoPort_null_pair_universal`):**
If a connected finite hypergraph `(E, L, inc)` with connected exact-boundary premises `Prem`
and a `SingleIncidenceTwoPort inc S u v` admits ANY premise-satisfying pair `(T₁, T₂)` with
`twoPortMat T₁ ≠ twoPortMat T₂`, then for EVERY `r : ℕ` and EVERY pair of matrices
`X Y : Matrix (Fin r) (Fin r) K`, there exists a finite domain `Dom'` (with `Dom' u ≃ Fin r`,
`Dom' v ≃ Fin r`) and a premise-satisfying pair `(T₁', T₂')` whose full contractions are BOTH `0`
and whose `S`-readout matrices are **EXACTLY** `X` and `Y`! -/
theorem twoPort_null_pair_universal {K : Type} [Field K] {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (S : Finset E) (u v : L)
    (hAllConn : IsFactorConn inc Finset.univ)
    (hTP : SingleIncidenceTwoPort inc S u v)
    (hPremConn : ∀ p ∈ Prem, IsFactorConn inc p.1)
    (hPremBdry : ∀ p ∈ Prem, IsExactBoundary inc p.1 p.2)
    (hDiff : ∃ (Dom₀ : L → Type) (_ : ∀ l, Fintype (Dom₀ l)) (_ : ∀ l, DecidableEq (Dom₀ l))
        (T₁₀ T₂₀ : ∀ e : E, HNTensorK K Dom₀ (inc e)),
        (∀ p ∈ Prem, evalSubTNK inc T₁₀ p.1 p.2 = evalSubTNK inc T₂₀ p.1 p.2) ∧
        twoPortMat inc S u v hTP.uv_ne T₁₀ ≠ twoPortMat inc S u v hTP.uv_ne T₂₀)
    (r : ℕ) (X Y : Matrix (Fin r) (Fin r) K) :
    ∃ (Dom' : L → Type) (_ : ∀ l, Fintype (Dom' l)) (_ : ∀ l, DecidableEq (Dom' l))
      (eu : Dom' u ≃ Fin r) (ev : Dom' v ≃ Fin r)
      (T₁' T₂' : ∀ e : E, HNTensorK K Dom' (inc e)),
      (∀ p ∈ Prem, evalSubTNK inc T₁' p.1 p.2 = evalSubTNK inc T₂' p.1 p.2) ∧
      evalFullTNK inc T₁' ∅ = 0 ∧
      evalFullTNK inc T₂' ∅ = 0 ∧
      (twoPortMat inc S u v hTP.uv_ne T₁').submatrix eu.symm ev.symm = X ∧
      (twoPortMat inc S u v hTP.uv_ne T₂').submatrix eu.symm ev.symm = Y := by
  have hIncAll : ∀ e : E, (inc e).Nonempty := inc_nonempty_of_conn_twoPort hAllConn hTP
  rcases hDiff with ⟨Dom₀, _, _, T₁₀, T₂₀, hPrem₀, hMatNe⟩
  -- Step 1: Extract a distinguishing entry `(i₀, j₀)` with `a ≠ b`.
  have hExEntry : ∃ (i₀ : Dom₀ u) (j₀ : Dom₀ v),
      twoPortMat inc S u v hTP.uv_ne T₁₀ i₀ j₀ ≠ twoPortMat inc S u v hTP.uv_ne T₂₀ i₀ j₀ := by
    by_contra hall
    push Not at hall
    apply hMatNe
    ext i j
    exact hall i j
  rcases hExEntry with ⟨i₀, j₀, hab⟩
  set a : K := twoPortMat inc S u v hTP.uv_ne T₁₀ i₀ j₀
  set b : K := twoPortMat inc S u v hTP.uv_ne T₂₀ i₀ j₀
  -- Step 2: Project `(T₁₀, T₂₀)` to `1 × 1` (`PUnit × PUnit`) realizing `(a, b)`.
  let L₁ : Matrix PUnit (Dom₀ u) K := Matrix.of fun _ i => if i = i₀ then 1 else 0
  let R₁ : Matrix (Dom₀ v) PUnit K := Matrix.of fun j _ => if j = j₀ then 1 else 0
  let Dom₁ : L → Type := UpdateTwoDom Dom₀ u v PUnit PUnit
  let T₁₁ := filterOpenPort inc S u v hTP.uv_ne PUnit PUnit L₁ R₁ T₁₀
  let T₂₁ := filterOpenPort inc S u v hTP.uv_ne PUnit PUnit L₁ R₁ T₂₀
  have hF₁ := filter_open_port hTP PUnit PUnit L₁ R₁ T₁₀ T₂₀
  have hPrem₁ : ∀ p ∈ Prem, evalSubTNK inc T₁₁ p.1 p.2 = evalSubTNK inc T₂₁ p.1 p.2 :=
    fun p hp => hF₁.1 p.1 p.2 (hPremBdry p hp) (hPrem₀ p hp)
  have hMat₁ : ∀ (T : ∀ e : E, HNTensorK K Dom₀ (inc e)),
      L₁ * twoPortMat inc S u v hTP.uv_ne T * R₁ =
        Matrix.of (fun (_ _ : PUnit) => twoPortMat inc S u v hTP.uv_ne T i₀ j₀) := by
    intro T
    ext p₁ p₂
    simp only [Matrix.mul_apply, L₁, R₁, Matrix.of_apply]
    rw [Finset.sum_eq_single j₀]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single i₀]
      · simp only [↓reduceIte, one_mul]
      · intro i _ hne; simp only [hne, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · intro j _ hne; simp only [hne, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  let eu₁ : Dom₁ u ≃ PUnit := updateTwoDomU Dom₀ hTP.uv_ne PUnit PUnit
  let ev₁ : Dom₁ v ≃ PUnit := updateTwoDomV Dom₀ u v PUnit PUnit
  -- Step 3: `blockCopy (Fin r)` on `(T₁₁, T₂₁)` gives `a • I_r` and `b • I_r`.
  let DomA : L → Type := fun l => Fin r × Dom₁ l
  let T₁A := blockCopy (Fin r) T₁₁
  let T₂A := blockCopy (Fin r) T₂₁
  let euA : DomA u ≃ Fin r := (Equiv.prodCongr (Equiv.refl (Fin r)) eu₁).trans (Equiv.prodPUnit (Fin r))
  let evA : DomA v ≃ Fin r := (Equiv.prodCongr (Equiv.refl (Fin r)) ev₁).trans (Equiv.prodPUnit (Fin r))
  have hPremA : ∀ p ∈ Prem, evalSubTNK inc T₁A p.1 p.2 = evalSubTNK inc T₂A p.1 p.2 := fun p hp =>
    blockCopy_preserves_prem (Fin r) inc T₁₁ T₂₁ (hPremConn p hp) (fun e _ => hIncAll e)
      (fun l hl => ((hPremBdry p hp l).mp hl).1) (hPrem₁ p hp)
  have hMatA : ∀ (T : ∀ e : E, HNTensorK K Dom₁ (inc e)) (c : K),
      (twoPortMat inc S u v hTP.uv_ne T).submatrix eu₁.symm ev₁.symm = Matrix.of (fun _ _ => c) →
      (twoPortMat inc S u v hTP.uv_ne (blockCopy (Fin r) T)).submatrix euA.symm evA.symm =
        c • (1 : Matrix (Fin r) (Fin r) K) := by
    intro T c hTc
    ext i j
    simp only [Matrix.submatrix_apply, twoPortMat, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [(connected_contract_blockCopy (Fin r) inc T S hTP.conn (fun e _ => hIncAll e)).2
      {u, v} (Finset.insert_nonempty u {v}) hTP.uv_subset_biUnion]
    have hCond : (∀ l₁ l₂ : ({u, v} : Finset L),
        (twoPortAssign hTP.uv_ne (euA.symm i) (evA.symm j) l₁).1 =
        (twoPortAssign hTP.uv_ne (euA.symm i) (evA.symm j) l₂).1) ↔ i = j := by
      constructor
      · intro h
        have h1 := h ⟨u, Finset.mem_insert_self u {v}⟩
          ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
        rw [twoPortAssign_u, twoPortAssign_v] at h1
        exact h1
      · rintro rfl ⟨lv₁, hlp₁⟩ ⟨lv₂, hlp₂⟩
        rcases Finset.mem_insert.mp hlp₁ with h1 | h1 <;>
        rcases Finset.mem_insert.mp hlp₂ with h2 | h2
        · subst h1; subst h2; rfl
        · have hv2 : lv₂ = v := Finset.mem_singleton.mp h2
          subst h1; subst hv2; rw [twoPortAssign_u, twoPortAssign_v]; rfl
        · have hv1 : lv₁ = v := Finset.mem_singleton.mp h1
          subst hv1; subst h2; rw [twoPortAssign_u, twoPortAssign_v]; rfl
        · have hv1 : lv₁ = v := Finset.mem_singleton.mp h1
          have hv2 : lv₂ = v := Finset.mem_singleton.mp h2
          subst hv1; subst hv2; rfl
    by_cases hij : i = j
    · subst j
      have hAll := hCond.mpr rfl
      rw [ite_eq_left hAll]
      simp only [↓reduceIte]
      have hArg : (fun l : ({u, v} : Finset L) =>
            (twoPortAssign hTP.uv_ne (euA.symm i) (evA.symm i) l).2) =
          twoPortAssign hTP.uv_ne (eu₁.symm PUnit.unit) (ev₁.symm PUnit.unit) := by
        funext ⟨lv, hlp⟩
        rcases Finset.mem_insert.mp hlp with hl | hl
        · subst hl; rw [twoPortAssign_u, twoPortAssign_u]; rfl
        · have hlv : lv = v := Finset.mem_singleton.mp hl
          subst hlv; rw [twoPortAssign_v, twoPortAssign_v]; rfl
      rw [hArg]
      have hEval := congrFun (congrFun hTc PUnit.unit) PUnit.unit
      simpa only [Matrix.submatrix_apply, twoPortMat, Matrix.of_apply] using hEval
    · have hAll := mt hCond.mp hij
      simp only [hAll, hij, ↓reduceIte]
  have hMat₁A : (twoPortMat inc S u v hTP.uv_ne T₁A).submatrix euA.symm evA.symm =
      a • (1 : Matrix (Fin r) (Fin r) K) :=
    hMatA T₁₁ a (by rw [hF₁.2.2.2.1, hMat₁ T₁₀])
  have hMat₂A : (twoPortMat inc S u v hTP.uv_ne T₂A).submatrix euA.symm evA.symm =
      b • (1 : Matrix (Fin r) (Fin r) K) :=
    hMatA T₂₁ b (by rw [hF₁.2.2.2.2, hMat₁ T₂₀])
  -- Step 4: Symmetric network realizing `(1, 1)` on `PUnit`, then `blockCopy (Fin r)` → `(I_r, I_r)`.
  let DomSym : L → Type := fun _ => PUnit
  let TSym : ∀ e : E, HNTensorK K DomSym (inc e) := fun e _ => if e ∈ S then 1 else 0
  have hMatSym : twoPortMat inc S u v hTP.uv_ne TSym = Matrix.of (fun _ _ => (1 : K)) := by
    ext p₁ p₂
    simp only [twoPortMat, Matrix.of_apply]
    unfold evalSubTNK
    rw [Finset.sum_eq_single (fun _ => PUnit.unit)]
    · exact Finset.prod_eq_one fun e _ => by simp only [TSym, e.2, ↓reduceIte]
    · intro w _ hne; exfalso; apply hne; funext l; rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  let DomB : L → Type := fun l => Fin r × DomSym l
  let TB := blockCopy (Fin r) TSym
  let euB : DomB u ≃ Fin r := Equiv.prodPUnit (Fin r)
  let evB : DomB v ≃ Fin r := Equiv.prodPUnit (Fin r)
  have hMatB : (twoPortMat inc S u v hTP.uv_ne TB).submatrix euB.symm evB.symm =
      (1 : Matrix (Fin r) (Fin r) K) := by
    ext i j
    simp only [Matrix.submatrix_apply, twoPortMat, Matrix.of_apply, Matrix.one_apply]
    rw [(connected_contract_blockCopy (Fin r) inc TSym S hTP.conn (fun e _ => hIncAll e)).2
      {u, v} (Finset.insert_nonempty u {v}) hTP.uv_subset_biUnion]
    have hCond : (∀ l₁ l₂ : ({u, v} : Finset L),
        (twoPortAssign hTP.uv_ne (euB.symm i) (evB.symm j) l₁).1 =
        (twoPortAssign hTP.uv_ne (euB.symm i) (evB.symm j) l₂).1) ↔ i = j := by
      constructor
      · intro h
        have h1 := h ⟨u, Finset.mem_insert_self u {v}⟩
          ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
        rw [twoPortAssign_u, twoPortAssign_v] at h1
        exact h1
      · rintro rfl ⟨lv₁, hlp₁⟩ ⟨lv₂, hlp₂⟩
        rcases Finset.mem_insert.mp hlp₁ with h1 | h1 <;>
        rcases Finset.mem_insert.mp hlp₂ with h2 | h2
        · subst h1; subst h2; rfl
        · have hv2 : lv₂ = v := Finset.mem_singleton.mp h2
          subst h1; subst hv2; rw [twoPortAssign_u, twoPortAssign_v]
        · have hv1 : lv₁ = v := Finset.mem_singleton.mp h1
          subst hv1; subst h2; rw [twoPortAssign_u, twoPortAssign_v]
        · have hv1 : lv₁ = v := Finset.mem_singleton.mp h1
          have hv2 : lv₂ = v := Finset.mem_singleton.mp h2
          subst hv1; subst hv2; rfl
    by_cases hij : i = j
    · subst j
      have hAll := hCond.mpr rfl
      rw [ite_eq_left hAll]
      simp only [↓reduceIte]
      have hArg : (fun l : ({u, v} : Finset L) =>
            (twoPortAssign hTP.uv_ne (euB.symm i) (evB.symm i) l).2) =
          twoPortAssign hTP.uv_ne PUnit.unit PUnit.unit := by
        funext l; rfl
      rw [hArg]
      have hEval := congrFun (congrFun hMatSym PUnit.unit) PUnit.unit
      simpa only [twoPortMat, Matrix.of_apply] using hEval
    · have hAll := mt hCond.mp hij
      simp only [hAll, hij, ↓reduceIte]
  -- Step 5: `blockSum` of `(T₁A, TB)` and `(T₂A, TB)` gives `diag(a I_r, I_r)` and `diag(b I_r, I_r)`.
  let DomAB : L → Type := DomSum DomA DomB
  let T₁AB := blockSum T₁A TB
  let T₂AB := blockSum T₂A TB
  let euAB : DomAB u ≃ Fin r ⊕ Fin r := Equiv.sumCongr euA euB
  let evAB : DomAB v ≃ Fin r ⊕ Fin r := Equiv.sumCongr evA evB
  have hPremAB : ∀ p ∈ Prem, evalSubTNK inc T₁AB p.1 p.2 = evalSubTNK inc T₂AB p.1 p.2 := fun p hp =>
    blockSum_preserves_prem inc T₁A T₂A TB TB (hPremConn p hp) (fun e _ => hIncAll e)
      (fun l hl => ((hPremBdry p hp l).mp hl).1) (hPremA p hp) rfl
  -- Step 6: Apply `filterOpenPort` with `[A_mat | B_mat]` and `[I_r ; I_r]` to hit `(X, Y)` exactly!
  have hd : a - b ≠ 0 := sub_ne_zero.mpr hab
  let Amat : Matrix (Fin r) (Fin r) K := Matrix.of fun i j => (a - b)⁻¹ * (X i j - Y i j)
  let Bmat : Matrix (Fin r) (Fin r) K := Matrix.of fun i j => (a - b)⁻¹ * (a * Y i j - b * X i j)
  let LM : Matrix (Fin r) (DomAB u) K := Matrix.of fun i k =>
    match euAB k with
    | Sum.inl m => Amat i m
    | Sum.inr m => Bmat i m
  let RM : Matrix (DomAB v) (Fin r) K := Matrix.of fun k j =>
    match evAB k with
    | Sum.inl m => if m = j then 1 else 0
    | Sum.inr m => if m = j then 1 else 0
  let Dom' : L → Type := UpdateTwoDom DomAB u v (Fin r) (Fin r)
  let T₁' := filterOpenPort inc S u v hTP.uv_ne (Fin r) (Fin r) LM RM T₁AB
  let T₂' := filterOpenPort inc S u v hTP.uv_ne (Fin r) (Fin r) LM RM T₂AB
  let eu' : Dom' u ≃ Fin r := updateTwoDomU DomAB hTP.uv_ne (Fin r) (Fin r)
  let ev' : Dom' v ≃ Fin r := updateTwoDomV DomAB u v (Fin r) (Fin r)
  have hF' := filter_open_port hTP (Fin r) (Fin r) LM RM T₁AB T₂AB
  have hCalc : ∀ (TA : ∀ e : E, HNTensorK K DomA (inc e)) (c : K),
      (twoPortMat inc S u v hTP.uv_ne TA).submatrix euA.symm evA.symm = c • (1 : Matrix (Fin r) (Fin r) K) →
      LM * twoPortMat inc S u v hTP.uv_ne (blockSum TA TB) * RM =
        Matrix.of (fun i j => Amat i j * c + Bmat i j) := by
    intro TA c hTA
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [← Equiv.sum_comp evAB.symm]
    have hInner : ∀ k : Fin r ⊕ Fin r,
        (∑ l : DomAB u, LM i l * twoPortMat inc S u v hTP.uv_ne (blockSum TA TB) l (evAB.symm k)) =
        match k with
        | Sum.inl m => Amat i m * c
        | Sum.inr m => Bmat i m := by
      intro k
      rw [← Equiv.sum_comp euAB.symm, twoPortMat_blockSum hTP (fun e _ => hIncAll e) TA TB]
      rw [Fintype.sum_sum_type]
      cases k with
      | inl m =>
        have hS1 : (∑ m' : Fin r, LM i (euAB.symm (Sum.inl m')) *
            Matrix.fromBlocks (twoPortMat inc S u v hTP.uv_ne TA) 0 0 (twoPortMat inc S u v hTP.uv_ne TB)
              (euAB.symm (Sum.inl m')) (evAB.symm (Sum.inl m))) = Amat i m * c := by
          have hT : ∀ m' : Fin r,
              LM i (euAB.symm (Sum.inl m')) *
              Matrix.fromBlocks (twoPortMat inc S u v hTP.uv_ne TA) 0 0 (twoPortMat inc S u v hTP.uv_ne TB)
                (euAB.symm (Sum.inl m')) (evAB.symm (Sum.inl m)) =
              Amat i m' * (if m' = m then c else 0) := by
            intro m'
            have hL : LM i (euAB.symm (Sum.inl m')) = Amat i m' := by
              simp only [LM, Matrix.of_apply, Equiv.apply_symm_apply]
            have hM : Matrix.fromBlocks (twoPortMat inc S u v hTP.uv_ne TA) 0 0
                (twoPortMat inc S u v hTP.uv_ne TB) (euAB.symm (Sum.inl m')) (evAB.symm (Sum.inl m)) =
                if m' = m then c else 0 := by
              have hEq := congrFun (congrFun hTA m') m
              simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
                smul_eq_mul, mul_ite, mul_one, mul_zero] at hEq
              exact hEq
            rw [hL, hM]
          simp_rw [hT]
          rw [Finset.sum_eq_single m]
          · simp only [↓reduceIte]
          · intro m' _ hne; simp only [hne, ↓reduceIte, mul_zero]
          · intro h; exact absurd (Finset.mem_univ m) h
        have hS2 : (∑ m' : Fin r, LM i (euAB.symm (Sum.inr m')) *
            Matrix.fromBlocks (twoPortMat inc S u v hTP.uv_ne TA) 0 0 (twoPortMat inc S u v hTP.uv_ne TB)
              (euAB.symm (Sum.inr m')) (evAB.symm (Sum.inl m))) = 0 := by
          apply Finset.sum_eq_zero; intro m' _
          change LM i _ * (0 : K) = 0
          exact mul_zero _
        rw [hS1, hS2, add_zero]
      | inr m =>
        have hS1 : (∑ m' : Fin r, LM i (euAB.symm (Sum.inl m')) *
            Matrix.fromBlocks (twoPortMat inc S u v hTP.uv_ne TA) 0 0 (twoPortMat inc S u v hTP.uv_ne TB)
              (euAB.symm (Sum.inl m')) (evAB.symm (Sum.inr m))) = 0 := by
          apply Finset.sum_eq_zero; intro m' _
          change LM i _ * (0 : K) = 0
          exact mul_zero _
        have hS2 : (∑ m' : Fin r, LM i (euAB.symm (Sum.inr m')) *
            Matrix.fromBlocks (twoPortMat inc S u v hTP.uv_ne TA) 0 0 (twoPortMat inc S u v hTP.uv_ne TB)
              (euAB.symm (Sum.inr m')) (evAB.symm (Sum.inr m))) = Bmat i m := by
          have hT : ∀ m' : Fin r,
              LM i (euAB.symm (Sum.inr m')) *
              Matrix.fromBlocks (twoPortMat inc S u v hTP.uv_ne TA) 0 0 (twoPortMat inc S u v hTP.uv_ne TB)
                (euAB.symm (Sum.inr m')) (evAB.symm (Sum.inr m)) =
              Bmat i m' * (if m' = m then 1 else 0) := by
            intro m'
            have hL : LM i (euAB.symm (Sum.inr m')) = Bmat i m' := by
              simp only [LM, Matrix.of_apply, Equiv.apply_symm_apply]
            have hM : Matrix.fromBlocks (twoPortMat inc S u v hTP.uv_ne TA) 0 0
                (twoPortMat inc S u v hTP.uv_ne TB) (euAB.symm (Sum.inr m')) (evAB.symm (Sum.inr m)) =
                if m' = m then 1 else 0 := by
              have hEq := congrFun (congrFun hMatB m') m
              simp only [Matrix.submatrix_apply, Matrix.one_apply] at hEq
              exact hEq
            rw [hL, hM]
          simp_rw [hT]
          rw [Finset.sum_eq_single m]
          · simp only [↓reduceIte, mul_one]
          · intro m' _ hne; simp only [hne, ↓reduceIte, mul_zero]
          · intro h; exact absurd (Finset.mem_univ m) h
        rw [hS1, hS2, zero_add]
    simp_rw [hInner]
    rw [Fintype.sum_sum_type]
    have hR1 : (∑ m : Fin r, (Amat i m * c) * RM (evAB.symm (Sum.inl m)) j) = Amat i j * c := by
      have hTerm : ∀ m : Fin r, (Amat i m * c) * RM (evAB.symm (Sum.inl m)) j =
          (Amat i m * c) * (if m = j then 1 else 0) := fun m => by
        simp only [RM, Matrix.of_apply, Equiv.apply_symm_apply]
      simp_rw [hTerm]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, mul_one]
      · intro m _ hne; simp only [hne, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hR2 : (∑ m : Fin r, Bmat i m * RM (evAB.symm (Sum.inr m)) j) = Bmat i j := by
      have hTerm : ∀ m : Fin r, Bmat i m * RM (evAB.symm (Sum.inr m)) j =
          Bmat i m * (if m = j then 1 else 0) := fun m => by
        simp only [RM, Matrix.of_apply, Equiv.apply_symm_apply]
      simp_rw [hTerm]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, mul_one]
      · intro m _ hne; simp only [hne, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hR1, hR2]
  refine ⟨Dom', inferInstance, inferInstance, eu', ev', T₁', T₂',
    fun p hp => hF'.1 p.1 p.2 (hPremBdry p hp) (hPremAB p hp), hF'.2.1, hF'.2.2.1, ?_, ?_⟩
  · rw [hF'.2.2.2.1, hCalc T₁A a hMat₁A]
    ext i j
    simp only [Matrix.of_apply, Amat, Bmat]
    calc (a - b)⁻¹ * (X i j - Y i j) * a + (a - b)⁻¹ * (a * Y i j - b * X i j)
        = (a - b)⁻¹ * (a - b) * X i j := by ring
      _ = 1 * X i j := by rw [inv_mul_cancel₀ hd]
      _ = X i j := one_mul _
  · rw [hF'.2.2.2.2, hCalc T₂A b hMat₂A]
    ext i j
    simp only [Matrix.of_apply, Amat, Bmat]
    calc (a - b)⁻¹ * (X i j - Y i j) * b + (a - b)⁻¹ * (a * Y i j - b * X i j)
        = (a - b)⁻¹ * (a - b) * Y i j := by ring
      _ = 1 * Y i j := by rw [inv_mul_cancel₀ hd]
      _ = Y i j := one_mul _

/-! #### Headline Theorem 3A: `twoPort_matrixPair_dichotomy` -/

/-- **HEADLINE THEOREM 3A (`twoPort_matrixPair_dichotomy`):**
Over **ANY field `K`** (in particular `ℝ` and `ℂ`), for any connected finite hypergraph
`(E, L, inc)` with connected exact-boundary premises `Prem` and any single-incidence two-port
`SingleIncidenceTwoPort inc S u v`, **EITHER**:
1. Every premise-satisfying pair `(T₁, T₂)` satisfies `twoPortMat T₁ = twoPortMat T₂`, **OR**
2. For every `r : ℕ`, every pair of matrices `X Y : Matrix (Fin r) (Fin r) K`, and every
   premise-satisfying separating twin `(Dom, T₁, T₂)` (`evalFullTNK T₁ ∅ ≠ evalFullTNK T₂ ∅`),
   there exists an enlarged-domain premise-satisfying separating twin `(Dom', T₁', T₂')` with
   the **EXACT same target difference**
   `evalFullTNK T₁' ∅ emptyLegAssign - evalFullTNK T₂' ∅ emptyLegAssign = evalFullTNK T₁ ∅ emptyLegAssign - evalFullTNK T₂ ∅ emptyLegAssign ≠ 0`
   whose `S`-readout matrices are `Matrix.fromBlocks (twoPortMat T₁) 0 0 X` and
   `Matrix.fromBlocks (twoPortMat T₂) 0 0 Y`! -/
theorem twoPort_matrixPair_dichotomy {K : Type} [Field K] {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (S : Finset E) (u v : L)
    (hAllConn : IsFactorConn inc Finset.univ)
    (hTP : SingleIncidenceTwoPort inc S u v)
    (hPremConn : ∀ p ∈ Prem, IsFactorConn inc p.1)
    (hPremBdry : ∀ p ∈ Prem, IsExactBoundary inc p.1 p.2) :
    (∀ (Dom : L → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
        (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e)),
        (∀ p ∈ Prem, evalSubTNK inc T₁ p.1 p.2 = evalSubTNK inc T₂ p.1 p.2) →
        twoPortMat inc S u v hTP.uv_ne T₁ = twoPortMat inc S u v hTP.uv_ne T₂) ∨
    (∀ (r : ℕ) (X Y : Matrix (Fin r) (Fin r) K)
        (Dom : L → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
        (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e)),
        (∀ p ∈ Prem, evalSubTNK inc T₁ p.1 p.2 = evalSubTNK inc T₂ p.1 p.2) →
        evalFullTNK inc T₁ ∅ ≠ evalFullTNK inc T₂ ∅ →
        ∃ (Dom' : L → Type) (_ : ∀ l, Fintype (Dom' l)) (_ : ∀ l, DecidableEq (Dom' l))
          (eu : Dom' u ≃ Dom u ⊕ Fin r) (ev : Dom' v ≃ Dom v ⊕ Fin r)
          (T₁' T₂' : ∀ e : E, HNTensorK K Dom' (inc e)),
          (∀ p ∈ Prem, evalSubTNK inc T₁' p.1 p.2 = evalSubTNK inc T₂' p.1 p.2) ∧
          evalFullTNK inc T₁' ∅ emptyLegAssign - evalFullTNK inc T₂' ∅ emptyLegAssign =
            evalFullTNK inc T₁ ∅ emptyLegAssign - evalFullTNK inc T₂ ∅ emptyLegAssign ∧
          evalFullTNK inc T₁' ∅ ≠ evalFullTNK inc T₂' ∅ ∧
          (twoPortMat inc S u v hTP.uv_ne T₁').submatrix eu.symm ev.symm =
            Matrix.fromBlocks (twoPortMat inc S u v hTP.uv_ne T₁) 0 0 X ∧
          (twoPortMat inc S u v hTP.uv_ne T₂').submatrix eu.symm ev.symm =
            Matrix.fromBlocks (twoPortMat inc S u v hTP.uv_ne T₂) 0 0 Y) := by
  by_cases hAllEq :
      ∀ (Dom : L → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
        (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e)),
        (∀ p ∈ Prem, evalSubTNK inc T₁ p.1 p.2 = evalSubTNK inc T₂ p.1 p.2) →
        twoPortMat inc S u v hTP.uv_ne T₁ = twoPortMat inc S u v hTP.uv_ne T₂
  · exact Or.inl hAllEq
  · right
    have hDiff : ∃ (Dom₀ : L → Type) (_ : ∀ l, Fintype (Dom₀ l)) (_ : ∀ l, DecidableEq (Dom₀ l))
        (T₁₀ T₂₀ : ∀ e : E, HNTensorK K Dom₀ (inc e)),
        (∀ p ∈ Prem, evalSubTNK inc T₁₀ p.1 p.2 = evalSubTNK inc T₂₀ p.1 p.2) ∧
        twoPortMat inc S u v hTP.uv_ne T₁₀ ≠ twoPortMat inc S u v hTP.uv_ne T₂₀ := by
      push Not at hAllEq
      exact hAllEq
    have hIncAll : ∀ e : E, (inc e).Nonempty := inc_nonempty_of_conn_twoPort hAllConn hTP
    intro r X Y Dom _ _ T₁ T₂ hPrem hSep
    rcases twoPort_null_pair_universal inc Prem S u v hAllConn hTP hPremConn hPremBdry hDiff r X Y with
      ⟨DomN, _, _, euN, evN, T₁N, T₂N, hPremN, hFull₁N, hFull₂N, hMat₁N, hMat₂N⟩
    let Dom' : L → Type := DomSum Dom DomN
    let T₁' := blockSum T₁ T₁N
    let T₂' := blockSum T₂ T₂N
    let eu : Dom' u ≃ Dom u ⊕ Fin r := Equiv.sumCongr (Equiv.refl (Dom u)) euN
    let ev : Dom' v ≃ Dom v ⊕ Fin r := Equiv.sumCongr (Equiv.refl (Dom v)) evN
    have hF1 : evalFullTNK inc T₁' ∅ emptyLegAssign = evalFullTNK inc T₁ ∅ emptyLegAssign := by
      unfold evalFullTNK
      rw [(connected_contract_blockSum inc T₁ T₁N Finset.univ hAllConn (fun e _ => hIncAll e)).1]
      have h0 : evalSubTNK inc T₁N Finset.univ ∅ emptyLegAssign = 0 := congrFun hFull₁N emptyLegAssign
      rw [h0, add_zero]
    have hF2 : evalFullTNK inc T₂' ∅ emptyLegAssign = evalFullTNK inc T₂ ∅ emptyLegAssign := by
      unfold evalFullTNK
      rw [(connected_contract_blockSum inc T₂ T₂N Finset.univ hAllConn (fun e _ => hIncAll e)).1]
      have h0 : evalSubTNK inc T₂N Finset.univ ∅ emptyLegAssign = 0 := congrFun hFull₂N emptyLegAssign
      rw [h0, add_zero]
    refine ⟨Dom', inferInstance, inferInstance, eu, ev, T₁', T₂',
      fun p hp => blockSum_preserves_prem inc T₁ T₂ T₁N T₂N (hPremConn p hp)
        (fun e _ => hIncAll e) (fun l hl => ((hPremBdry p hp l).mp hl).1) (hPrem p hp) (hPremN p hp),
      by rw [hF1, hF2],
      (hnTensorK_empty_ne_iff _ _).mpr (by rw [hF1, hF2]; exact (hnTensorK_empty_ne_iff _ _).mp hSep),
      ?_, ?_⟩
    · ext i j
      simp only [Matrix.submatrix_apply, T₁', eu, ev,
        twoPortMat_blockSum hTP (fun e _ => hIncAll e) T₁ T₁N]
      cases i with
      | inl _ =>
        cases j with
        | inl _ => rfl
        | inr _ => rfl
      | inr i₂ =>
        cases j with
        | inl _ => rfl
        | inr j₂ =>
          exact congrFun (congrFun hMat₁N i₂) j₂
    · ext i j
      simp only [Matrix.submatrix_apply, T₂', eu, ev,
        twoPortMat_blockSum hTP (fun e _ => hIncAll e) T₂ T₂N]
      cases i with
      | inl _ =>
        cases j with
        | inl _ => rfl
        | inr _ => rfl
      | inr i₂ =>
        cases j with
        | inl _ => rfl
        | inr j₂ =>
          exact congrFun (congrFun hMat₂N i₂) j₂

/-! #### Headline Theorem 3B: `no_nontrivial_fullImage_ratio` & `no_projective_involution_ratio` -/

/-- Helper: action of `Matrix.toLin' M` on a standard basis vector `Pi.single j 1`. -/
private lemma toLin'_single_one {K : Type} [Field K] {m n : Type}
    [Fintype n] [DecidableEq n] (M : Matrix m n K) (j : n) (i : m) :
    Matrix.toLin' M (Pi.single j (1 : K)) i = M i j := by
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j]
  · simp only [Pi.single_eq_same, mul_one]
  · intro k _ hne; simp only [Pi.single_eq_of_ne hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- **HEADLINE THEOREM 3B(i) (`no_nontrivial_fullImage_ratio`):**
Whenever Alternative 2 of `twoPort_matrixPair_dichotomy` holds and a separating twin exists,
appending `(X, Y) = (0, 1 : Matrix (Fin 1) (Fin 1) K)` produces a separating twin `(T₁', T₂')`
for which NO matrix `D` with `ker(D) ∩ im(V') = ⊥` (and in particular NO invertible `D`)
can satisfy `twoPortMat T₁' = D * twoPortMat T₂'`! -/
theorem no_nontrivial_fullImage_ratio {K : Type} [Field K] {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (S : Finset E) (u v : L)
    (hAllConn : IsFactorConn inc Finset.univ)
    (hTP : SingleIncidenceTwoPort inc S u v)
    (hPremConn : ∀ p ∈ Prem, IsFactorConn inc p.1)
    (hPremBdry : ∀ p ∈ Prem, IsExactBoundary inc p.1 p.2)
    (hDiff : ∃ (Dom₀ : L → Type) (_ : ∀ l, Fintype (Dom₀ l)) (_ : ∀ l, DecidableEq (Dom₀ l))
        (T₁₀ T₂₀ : ∀ e : E, HNTensorK K Dom₀ (inc e)),
        (∀ p ∈ Prem, evalSubTNK inc T₁₀ p.1 p.2 = evalSubTNK inc T₂₀ p.1 p.2) ∧
        twoPortMat inc S u v hTP.uv_ne T₁₀ ≠ twoPortMat inc S u v hTP.uv_ne T₂₀)
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e))
    (hPrem : ∀ p ∈ Prem, evalSubTNK inc T₁ p.1 p.2 = evalSubTNK inc T₂ p.1 p.2)
    (hSep : evalFullTNK inc T₁ ∅ ≠ evalFullTNK inc T₂ ∅) :
    ∃ (Dom' : L → Type) (_ : ∀ l, Fintype (Dom' l)) (_ : ∀ l, DecidableEq (Dom' l))
      (T₁' T₂' : ∀ e : E, HNTensorK K Dom' (inc e)),
      (∀ p ∈ Prem, evalSubTNK inc T₁' p.1 p.2 = evalSubTNK inc T₂' p.1 p.2) ∧
      evalFullTNK inc T₁' ∅ ≠ evalFullTNK inc T₂' ∅ ∧
      ∀ D : Matrix (Dom' u) (Dom' u) K,
        twoPortMat inc S u v hTP.uv_ne T₁' = D * twoPortMat inc S u v hTP.uv_ne T₂' →
        LinearMap.ker (Matrix.toLin' D) ⊓
          LinearMap.range (Matrix.toLin' (twoPortMat inc S u v hTP.uv_ne T₂')) ≠ ⊥ := by
  have hDich := twoPort_matrixPair_dichotomy (K := K) inc Prem S u v hAllConn hTP hPremConn hPremBdry
  have hAlt2 := hDich.resolve_left (fun hAll => by
    rcases hDiff with ⟨Dom₀, _, _, T₁₀, T₂₀, hP₀, hNe⟩
    exact hNe (hAll Dom₀ T₁₀ T₂₀ hP₀))
  rcases hAlt2 1 (0 : Matrix (Fin 1) (Fin 1) K) (1 : Matrix (Fin 1) (Fin 1) K) Dom T₁ T₂ hPrem hSep with
    ⟨Dom', _, _, eu, ev, T₁', T₂', hPrem', _, hSep', hMat₁', hMat₂'⟩
  refine ⟨Dom', inferInstance, inferInstance, T₁', T₂', hPrem', hSep', fun D hD hBot => ?_⟩
  let u₀ : Dom' u := eu.symm (Sum.inr (0 : Fin 1))
  let v₀ : Dom' v := ev.symm (Sum.inr (0 : Fin 1))
  let w : Dom' u → K := Pi.single u₀ (1 : K)
  have hVw : Matrix.toLin' (twoPortMat inc S u v hTP.uv_ne T₂') (Pi.single v₀ (1 : K)) = w := by
    funext i
    rw [toLin'_single_one]
    have hEntry := congrFun (congrFun hMat₂' (eu i)) (Sum.inr (0 : Fin 1))
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply] at hEntry
    rw [show twoPortMat inc S u v hTP.uv_ne T₂' i v₀ =
        Matrix.fromBlocks (twoPortMat inc S u v hTP.uv_ne T₂) 0 0 (1 : Matrix (Fin 1) (Fin 1) K)
          (eu i) (Sum.inr 0) from hEntry]
    dsimp only [w]
    by_cases hi : i = u₀
    · subst hi
      simp only [u₀, Equiv.apply_symm_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq,
        Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hi]
      cases hEui : eu i with
      | inl _ => simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      | inr b =>
        exfalso
        apply hi
        have hb : b = (0 : Fin 1) := Subsingleton.elim b 0
        subst hb
        exact (eu.eq_symm_apply).mpr hEui
  have hU0 : Matrix.toLin' (twoPortMat inc S u v hTP.uv_ne T₁') (Pi.single v₀ (1 : K)) = 0 := by
    funext i
    rw [toLin'_single_one]
    have hEntry := congrFun (congrFun hMat₁' (eu i)) (Sum.inr (0 : Fin 1))
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply] at hEntry
    rw [show twoPortMat inc S u v hTP.uv_ne T₁' i v₀ =
        Matrix.fromBlocks (twoPortMat inc S u v hTP.uv_ne T₁) 0 0 (0 : Matrix (Fin 1) (Fin 1) K)
          (eu i) (Sum.inr 0) from hEntry]
    cases eu i <;> simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      Pi.zero_apply]
  have hwRange : w ∈ LinearMap.range (Matrix.toLin' (twoPortMat inc S u v hTP.uv_ne T₂')) :=
    ⟨Pi.single v₀ (1 : K), hVw⟩
  have hwKer : w ∈ LinearMap.ker (Matrix.toLin' D) := by
    rw [LinearMap.mem_ker, ← hVw, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, ← hD, hU0]
  have hwMem : w ∈ LinearMap.ker (Matrix.toLin' D) ⊓
      LinearMap.range (Matrix.toLin' (twoPortMat inc S u v hTP.uv_ne T₂')) := ⟨hwKer, hwRange⟩
  rw [hBot, Submodule.mem_bot] at hwMem
  have h10 := congrFun hwMem u₀
  simp only [w, Pi.single_eq_same, Pi.zero_apply] at h10
  exact one_ne_zero h10

/-- **HEADLINE THEOREM 3B(ii) (`no_projective_involution_ratio`):**
Over ANY field `K` with `(2 : K) ≠ 0` (in particular `ℝ` and `ℂ`), whenever Alternative 2 holds
and a separating twin exists, appending the `2 × 2` shear `(I₂ + E₀₁, I₂)` produces a separating
twin `(T₁', T₂')` such that for EVERY matrix `D` with `twoPortMat T₁' = D * twoPortMat T₂'`
and EVERY scalar `c : K`, `D * D` does NOT act as `c • I` on `im(twoPortMat T₂')` (blocking
even projective involution decoders in `PGL`)! -/
theorem no_projective_involution_ratio {K : Type} [Field K] (hTwo : (2 : K) ≠ 0) {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (S : Finset E) (u v : L)
    (hAllConn : IsFactorConn inc Finset.univ)
    (hTP : SingleIncidenceTwoPort inc S u v)
    (hPremConn : ∀ p ∈ Prem, IsFactorConn inc p.1)
    (hPremBdry : ∀ p ∈ Prem, IsExactBoundary inc p.1 p.2)
    (hDiff : ∃ (Dom₀ : L → Type) (_ : ∀ l, Fintype (Dom₀ l)) (_ : ∀ l, DecidableEq (Dom₀ l))
        (T₁₀ T₂₀ : ∀ e : E, HNTensorK K Dom₀ (inc e)),
        (∀ p ∈ Prem, evalSubTNK inc T₁₀ p.1 p.2 = evalSubTNK inc T₂₀ p.1 p.2) ∧
        twoPortMat inc S u v hTP.uv_ne T₁₀ ≠ twoPortMat inc S u v hTP.uv_ne T₂₀)
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e))
    (hPrem : ∀ p ∈ Prem, evalSubTNK inc T₁ p.1 p.2 = evalSubTNK inc T₂ p.1 p.2)
    (hSep : evalFullTNK inc T₁ ∅ ≠ evalFullTNK inc T₂ ∅) :
    ∃ (Dom' : L → Type) (_ : ∀ l, Fintype (Dom' l)) (_ : ∀ l, DecidableEq (Dom' l))
      (T₁' T₂' : ∀ e : E, HNTensorK K Dom' (inc e)),
      (∀ p ∈ Prem, evalSubTNK inc T₁' p.1 p.2 = evalSubTNK inc T₂' p.1 p.2) ∧
      evalFullTNK inc T₁' ∅ ≠ evalFullTNK inc T₂' ∅ ∧
      ∀ (D : Matrix (Dom' u) (Dom' u) K),
        twoPortMat inc S u v hTP.uv_ne T₁' = D * twoPortMat inc S u v hTP.uv_ne T₂' →
        ∀ c : K, ∃ w ∈ LinearMap.range (Matrix.toLin' (twoPortMat inc S u v hTP.uv_ne T₂')),
          Matrix.toLin' (D * D) w ≠ c • w := by
  have hDich := twoPort_matrixPair_dichotomy (K := K) inc Prem S u v hAllConn hTP hPremConn hPremBdry
  have hAlt2 := hDich.resolve_left (fun hAll => by
    rcases hDiff with ⟨Dom₀, _, _, T₁₀, T₂₀, hP₀, hNe⟩
    exact hNe (hAll Dom₀ T₁₀ T₂₀ hP₀))
  let Xshear : Matrix (Fin 2) (Fin 2) K :=
    Matrix.of fun i j => if i = j ∨ (i = 0 ∧ j = 1) then 1 else 0
  let Yid : Matrix (Fin 2) (Fin 2) K := (1 : Matrix (Fin 2) (Fin 2) K)
  rcases hAlt2 2 Xshear Yid Dom T₁ T₂ hPrem hSep with
    ⟨Dom', _, _, eu, ev, T₁', T₂', hPrem', _, hSep', hMat₁', hMat₂'⟩
  refine ⟨Dom', inferInstance, inferInstance, T₁', T₂', hPrem', hSep', fun D hD c => ?_⟩
  let u₀ : Dom' u := eu.symm (Sum.inr (0 : Fin 2))
  let u₁ : Dom' u := eu.symm (Sum.inr (1 : Fin 2))
  let v₀ : Dom' v := ev.symm (Sum.inr (0 : Fin 2))
  let v₁ : Dom' v := ev.symm (Sum.inr (1 : Fin 2))
  let w₀ : Dom' u → K := Pi.single u₀ (1 : K)
  let w₁ : Dom' u → K := Pi.single u₁ (1 : K)
  have hu01 : u₀ ≠ u₁ := fun h => by
    have h' := congrArg eu h
    simp only [u₀, u₁, Equiv.apply_symm_apply] at h'
    exact absurd (Sum.inr.inj h') (by decide)
  have hV_col : ∀ k : Fin 2,
      Matrix.toLin' (twoPortMat inc S u v hTP.uv_ne T₂')
        (Pi.single (ev.symm (Sum.inr k)) (1 : K)) =
      Pi.single (eu.symm (Sum.inr k)) (1 : K) := by
    intro k
    funext i
    rw [toLin'_single_one]
    have hEntry := congrFun (congrFun hMat₂' (eu i)) (Sum.inr k)
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply] at hEntry
    rw [show twoPortMat inc S u v hTP.uv_ne T₂' i (ev.symm (Sum.inr k)) =
        Matrix.fromBlocks (twoPortMat inc S u v hTP.uv_ne T₂) 0 0 Yid (eu i) (Sum.inr k) from hEntry]
    by_cases hi : i = eu.symm (Sum.inr k)
    · subst hi
      simp only [Equiv.apply_symm_apply, Matrix.fromBlocks_apply₂₂, Yid, Matrix.one_apply_eq,
        Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hi]
      cases hEui : eu i with
      | inl _ => simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      | inr b =>
        have hbk : b ≠ k := fun h => hi ((eu.eq_symm_apply).mpr (h ▸ hEui))
        simp only [Matrix.fromBlocks_apply₂₂, Yid, Matrix.one_apply_ne hbk]
  have hU_col0 : Matrix.toLin' (twoPortMat inc S u v hTP.uv_ne T₁') (Pi.single v₀ (1 : K)) = w₀ := by
    funext i
    rw [toLin'_single_one]
    have hEntry := congrFun (congrFun hMat₁' (eu i)) (Sum.inr (0 : Fin 2))
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply] at hEntry
    rw [show twoPortMat inc S u v hTP.uv_ne T₁' i v₀ =
        Matrix.fromBlocks (twoPortMat inc S u v hTP.uv_ne T₁) 0 0 Xshear (eu i) (Sum.inr 0) from hEntry]
    dsimp only [w₀]
    by_cases hi : i = u₀
    · subst hi
      simp only [u₀, Equiv.apply_symm_apply, Matrix.fromBlocks_apply₂₂, Xshear, Matrix.of_apply,
        true_or, ↓reduceIte, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hi]
      cases hEui : eu i with
      | inl _ => simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      | inr b =>
        have hb0 : b ≠ (0 : Fin 2) := fun h => hi ((eu.eq_symm_apply).mpr (h ▸ hEui))
        simp only [Matrix.fromBlocks_apply₂₂, Xshear, Matrix.of_apply, hb0, false_and, or_self,
          ↓reduceIte]
  have hU_col1 : Matrix.toLin' (twoPortMat inc S u v hTP.uv_ne T₁') (Pi.single v₁ (1 : K)) = w₀ + w₁ := by
    funext i
    rw [toLin'_single_one, Pi.add_apply]
    have hEntry := congrFun (congrFun hMat₁' (eu i)) (Sum.inr (1 : Fin 2))
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply] at hEntry
    rw [show twoPortMat inc S u v hTP.uv_ne T₁' i v₁ =
        Matrix.fromBlocks (twoPortMat inc S u v hTP.uv_ne T₁) 0 0 Xshear (eu i) (Sum.inr 1) from hEntry]
    dsimp only [w₀, w₁]
    cases hEui : eu i with
    | inl _ =>
      have hi0 : i ≠ u₀ := fun h => by
        have h' := congrArg eu h; rw [hEui] at h'
        simp only [u₀, Equiv.apply_symm_apply] at h'; cases h'
      have hi1 : i ≠ u₁ := fun h => by
        have h' := congrArg eu h; rw [hEui] at h'
        simp only [u₁, Equiv.apply_symm_apply] at h'; cases h'
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Pi.single_eq_of_ne hi0,
        Pi.single_eq_of_ne hi1, add_zero]
    | inr b =>
      have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
      rcases hb with rfl | rfl
      · have hi0 : i = u₀ := (eu.eq_symm_apply).mpr hEui
        subst hi0
        simp only [Matrix.fromBlocks_apply₂₂, Xshear, Matrix.of_apply, and_self, or_true, ↓reduceIte,
          Pi.single_eq_same, Pi.single_eq_of_ne hu01, add_zero]
      · have hi1 : i = u₁ := (eu.eq_symm_apply).mpr hEui
        subst hi1
        simp only [Matrix.fromBlocks_apply₂₂, Xshear, Matrix.of_apply, true_or, ↓reduceIte,
          Pi.single_eq_same, Pi.single_eq_of_ne hu01.symm, zero_add]
  have hDw0 : Matrix.toLin' D w₀ = w₀ := by
    have h := hV_col 0
    change Matrix.toLin' (twoPortMat inc S u v hTP.uv_ne T₂') (Pi.single v₀ (1 : K)) = w₀ at h
    conv_lhs => rw [← h]
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, ← hD, hU_col0]
  have hDw1 : Matrix.toLin' D w₁ = w₀ + w₁ := by
    have h := hV_col 1
    change Matrix.toLin' (twoPortMat inc S u v hTP.uv_ne T₂') (Pi.single v₁ (1 : K)) = w₁ at h
    conv_lhs => rw [← h]
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, ← hD, hU_col1]
  have hDDw1 : Matrix.toLin' (D * D) w₁ = w₀ + (w₀ + w₁) := by
    rw [Matrix.toLin'_mul, LinearMap.comp_apply, hDw1, map_add, hDw0, hDw1]
  refine ⟨w₁, ⟨Pi.single v₁ (1 : K), hV_col 1⟩, fun hEq => ?_⟩
  rw [hDDw1] at hEq
  have h0 := congrFun hEq u₀
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w₀, w₁, Pi.single_eq_same,
    Pi.single_eq_of_ne hu01, add_zero, mul_zero] at h0
  rw [one_add_one_eq_two] at h0
  exact hTwo h0

/-! ==========================================================================
## Part 3B — Common-Frame Two-Leg Word Compiler Abelianization & S₃ Failure
========================================================================== -/

/-- A signed letter in a group presentation over generator type `Gen`:
`true` represents `g`, `false` represents `g⁻¹`. -/
abbrev SignedLetter (Gen : Type) := Gen × Bool

/-- A word over `Gen` is a finite list of signed letters. -/
abbrev Word (Gen : Type) := List (SignedLetter Gen)

/-- A finite group presentation `(rels, target)` over generator type `Gen`. -/
structure WordPresentation (Gen : Type) where
  rels : List (Word Gen)
  target : Word Gen

/-- Evaluate a word in any group `G` along a generator assignment `φ : Gen → G`. -/
def evalWordGroup {Gen G : Type} [Group G] (φ : Gen → G) (w : Word Gen) : G :=
  (w.map fun l => if l.2 then φ l.1 else (φ l.1)⁻¹).prod

private lemma list_map_prod_eq_fin_prod {α M : Type} [CommMonoid M] (f : α → M) (w : List α) :
    (w.map f).prod = ∏ i : Fin w.length, f (w[i.1]'i.2) := by
  induction w with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Fin.prod_univ_succ,
      Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    rw [ih]

private lemma units_val_prod {K ι : Type} [CommMonoid K] [DecidableEq ι]
    (s : Finset ι) (f : ι → Kˣ) :
    ((∏ i ∈ s, f i : Kˣ) : K) = ∏ i ∈ s, ((f i : Kˣ) : K) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Units.val_mul, ih]

/-- Factor index type of the common-frame two-leg word compiler for `pres`:
- `cfAnchorPos s`: positive anchor `p_s`,
- `cfAnchorNeg s`: negative anchor `n_s`,
- `cfRelOcc k i`: `i`-th signed letter occurrence in relator `k`,
- `cfTgtOcc j`: `j`-th signed letter occurrence in `pres.target`. -/
abbrev CFEdge {Gen : Type} (pres : WordPresentation Gen) : Type :=
  (Gen ⊕ Gen) ⊕
    ((Σ k : Fin pres.rels.length, Fin (pres.rels[k.1]'k.2).length) ⊕ Fin pres.target.length)

def cfAnchorPos {Gen : Type} {pres : WordPresentation Gen} (s : Gen) : CFEdge pres :=
  Sum.inl (Sum.inl s)

def cfAnchorNeg {Gen : Type} {pres : WordPresentation Gen} (s : Gen) : CFEdge pres :=
  Sum.inl (Sum.inr s)

def cfRelOcc {Gen : Type} {pres : WordPresentation Gen}
    (k : Fin pres.rels.length) (i : Fin (pres.rels[k.1]'k.2).length) : CFEdge pres :=
  Sum.inr (Sum.inl ⟨k, i⟩)

def cfTgtOcc {Gen : Type} {pres : WordPresentation Gen}
    (j : Fin pres.target.length) : CFEdge pres :=
  Sum.inr (Sum.inr j)

/-- Common-frame two-leg hypergraph incidence: every factor touches BOTH legs `{0, 1}`. -/
abbrev commonFrameInc {E : Type} : E → Finset (Fin 2) :=
  fun _ => {0, 1}

/-- Premise family of the common-frame two-leg word compiler for `pres`:
1. Anchor pairs `{p_s, n_s}` for each generator `s : Gen`;
2. Letter-pairing premises `{e, n_s}` for positive occurrences of `s` and `{e, p_s}` for negative
   occurrences of `s` in every relator and in `pres.target`;
3. Relator scope premises `{cfRelOcc k i | i}` for every relator `k`. -/
noncomputable def commonFramePrem {Gen : Type} [Fintype Gen] [DecidableEq Gen]
    (pres : WordPresentation Gen) : Finset (Finset (CFEdge pres) × Finset (Fin 2)) :=
  let O : Finset (Fin 2) := {0, 1}
  let pAnc := Finset.univ.image fun s : Gen =>
    ({cfAnchorPos (pres := pres) s, cfAnchorNeg (pres := pres) s}, O)
  let pRelPair := Finset.univ.image fun
      (p : Σ k : Fin pres.rels.length, Fin (pres.rels[k.1]'k.2).length) =>
    let l := (pres.rels[p.1.1]'p.1.2)[p.2.1]'p.2.2
    ({cfRelOcc (pres := pres) p.1 p.2,
      if l.2 then cfAnchorNeg (pres := pres) l.1 else cfAnchorPos (pres := pres) l.1}, O)
  let pTgtPair := Finset.univ.image fun j : Fin pres.target.length =>
    let l := pres.target[j.1]'j.2
    ({cfTgtOcc (pres := pres) j,
      if l.2 then cfAnchorNeg (pres := pres) l.1 else cfAnchorPos (pres := pres) l.1}, O)
  let pRelScope := Finset.univ.image fun k : Fin pres.rels.length =>
    (Finset.univ.image fun i : Fin (pres.rels[k.1]'k.2).length => cfRelOcc (pres := pres) k i, O)
  pAnc ∪ pRelPair ∪ pTgtPair ∪ pRelScope

/-- Bundled common-frame two-leg word-presentation compiler `(inc, Prem)`. -/
noncomputable def commonFrameWordCompiler {Gen : Type} [Fintype Gen] [DecidableEq Gen]
    (pres : WordPresentation Gen) :
    (CFEdge pres → Finset (Fin 2)) × Finset (Finset (CFEdge pres) × Finset (Fin 2)) :=
  (commonFrameInc, commonFramePrem pres)

/-- In a common-frame two-leg hypergraph, every sub-contraction with open legs `{0, 1}` is the
entrywise product `∏ e ∈ A, T e x`. -/
lemma evalSubTNK_commonFrame {K : Type} [Field K] {E : Type} [DecidableEq E]
    {Dom : Fin 2 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : E, HNTensorK K Dom (commonFrameInc e))
    (A : Finset E) (x : LegAssign Dom ({0, 1} : Finset (Fin 2))) :
    evalSubTNK commonFrameInc T A {0, 1} x = ∏ e ∈ A, T e x := by
  have hEmpty : (A.biUnion commonFrameInc) \ ({0, 1} : Finset (Fin 2)) = ∅ := by
    ext l
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, commonFrameInc, Finset.notMem_empty,
      iff_false, not_and]
    rintro ⟨_, _, hl⟩
    exact not_not.mpr hl
  let w₀ : LegAssign Dom ((A.biUnion commonFrameInc) \ ({0, 1} : Finset (Fin 2))) :=
    fun l => False.elim (Finset.notMem_empty l.val (hEmpty ▸ l.2))
  unfold evalSubTNK
  rw [Finset.sum_eq_single w₀]
  · rw [← Finset.prod_coe_sort A (fun e => T e x)]
    apply Finset.prod_congr rfl; intro e _
    apply congrArg (T e.val); funext l
    have hl : l.val ∈ ({0, 1} : Finset (Fin 2)) := l.2
    simp only [hl, ↓reduceDIte]
  · intro w _ hne; exfalso; apply hne; funext l
    exact False.elim (Finset.notMem_empty l.val (hEmpty ▸ l.2))
  · intro h; exact absurd (Finset.mem_univ w₀) h

/-- In a nonempty common-frame two-leg hypergraph, the full scalar contraction is
`∑ i : Dom 0, ∑ j : Dom 1, ∏ e : E, T e (twoPortAssign _ i j)`. -/
lemma evalFullTNK_commonFrame {K : Type} [Field K] {E : Type} [Fintype E] [Nonempty E]
    {Dom : Fin 2 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : E, HNTensorK K Dom (commonFrameInc e)) :
    evalFullTNK commonFrameInc T ∅ emptyLegAssign =
      ∑ i : Dom 0, ∑ j : Dom 1,
        ∏ e : E, T e (twoPortAssign (by decide : (0 : Fin 2) ≠ 1) i j) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hU : ((Finset.univ : Finset E).biUnion commonFrameInc) \ ∅ = ({0, 1} : Finset (Fin 2)) := by
    ext l
    simp only [Finset.sdiff_empty, Finset.mem_biUnion, Finset.mem_univ, true_and, commonFrameInc]
    exact ⟨fun ⟨_, hl⟩ => hl, fun hl => ⟨Classical.arbitrary E, hl⟩⟩
  let eW : Dom 0 × Dom 1 ≃ LegAssign Dom (((Finset.univ : Finset E).biUnion commonFrameInc) \ ∅) :=
    { toFun := fun p l => twoPortAssign h01 p.1 p.2 ⟨l.val, hU ▸ l.2⟩
      invFun := fun w => (w ⟨0, hU.symm ▸ Finset.mem_insert_self 0 {1}⟩,
                          w ⟨1, hU.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)⟩)
      left_inv := fun ⟨i, j⟩ =>
        Prod.ext (by dsimp only; exact twoPortAssign_u h01 i j)
          (by dsimp only; exact twoPortAssign_v h01 i j)
      right_inv := fun w => by
        funext ⟨lv, lp⟩
        have hl : lv ∈ ({0, 1} : Finset (Fin 2)) := hU ▸ lp
        rcases Finset.mem_insert.mp hl with h0 | h1
        · subst h0; exact twoPortAssign_u h01 _ _
        · have hv : lv = 1 := Finset.mem_singleton.mp h1
          subst hv; exact twoPortAssign_v h01 _ _ }
  unfold evalFullTNK evalSubTNK
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [← Equiv.prod_comp (Equiv.subtypeUnivEquiv (fun _ : E => Finset.mem_univ _)).symm]
  apply Finset.prod_congr rfl; intro e _
  apply congrArg (T e); funext l
  simp only [Finset.notMem_empty, ↓reduceDIte, eW, Equiv.coe_fn_mk]

/-- Helper: splitting `∏ e : CFEdge pres, f e` into anchors, relators, and target. -/
private lemma prod_cfEdge {Gen M : Type} [Fintype Gen] [CommMonoid M]
    (pres : WordPresentation Gen) (f : CFEdge pres → M) :
    (∏ e : CFEdge pres, f e) =
      (∏ s : Gen, f (cfAnchorPos s) * f (cfAnchorNeg s)) *
      (∏ k : Fin pres.rels.length, ∏ i : Fin (pres.rels[k.1]'k.2).length, f (cfRelOcc k i)) *
      (∏ j : Fin pres.target.length, f (cfTgtOcc j)) := by
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sigma,
    ← Finset.prod_mul_distrib, mul_assoc]
  rfl

/-- **HEADLINE THEOREM 3C (`twoPort_word_twin_iff_character` — Common-Frame Two-Leg Abelianization):**
Over **ANY field `K`** (no characteristic assumption!), for ANY finite group presentation
`(Gen, pres)`, the compiled common-frame two-leg hypergraph FAILS entailment over `K`
**IF AND ONLY IF** there exists a multiplicative character `χ : Gen → Kˣ` killing every relator
(`∀ r ∈ pres.rels, evalWordGroup χ r = 1`) such that `evalWordGroup χ pres.target ≠ 1`! -/
theorem twoPort_word_twin_iff_character {K : Type} [Field K] {Gen : Type}
    [Fintype Gen] [DecidableEq Gen] (pres : WordPresentation Gen) :
    ¬ HyperTNEntailsK K (commonFrameInc (E := CFEdge pres)) (commonFramePrem pres) ↔
      ∃ χ : Gen → Kˣ,
        (∀ r ∈ pres.rels, evalWordGroup χ r = 1) ∧
        evalWordGroup χ pres.target ≠ 1 := by
  constructor
  · -- Direction (→): any separating `K`-twin extracts a distinguishing `Kˣ`-character!
    intro hNotEnt
    unfold HyperTNEntailsK at hNotEnt
    push Not at hNotEnt
    rcases hNotEnt with ⟨Dom, _, _, T₁, T₂, hPrem, hFullNe⟩
    by_cases hEne : Nonempty (CFEdge pres)
    · have h01 : (0 : Fin 2) ≠ 1 := by decide
      have hScalarNe :
          (∑ i : Dom 0, ∑ j : Dom 1, ∏ e : CFEdge pres, T₁ e (twoPortAssign h01 i j)) ≠
          (∑ i : Dom 0, ∑ j : Dom 1, ∏ e : CFEdge pres, T₂ e (twoPortAssign h01 i j)) := by
        rw [← evalFullTNK_commonFrame T₁, ← evalFullTNK_commonFrame T₂]
        exact (hnTensorK_empty_ne_iff _ _).mp hFullNe
      have hExEntry : ∃ (i₀ : Dom 0) (j₀ : Dom 1),
          (∏ e : CFEdge pres, T₁ e (twoPortAssign h01 i₀ j₀)) ≠
          (∏ e : CFEdge pres, T₂ e (twoPortAssign h01 i₀ j₀)) := by
        by_contra hall
        push Not at hall
        apply hScalarNe
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        exact hall i j
      rcases hExEntry with ⟨i₀, j₀, hProdNe⟩
      let x₀ : LegAssign Dom ({0, 1} : Finset (Fin 2)) := twoPortAssign h01 i₀ j₀
      have hExtract : ∀ (a b : CFEdge pres → K),
          (∀ A : Finset (CFEdge pres), (A, ({0, 1} : Finset (Fin 2))) ∈ commonFramePrem pres →
            (∏ e ∈ A, a e) = ∏ e ∈ A, b e) →
          (∏ e : CFEdge pres, a e) ≠ 0 →
          (∏ e : CFEdge pres, a e) ≠ (∏ e : CFEdge pres, b e) →
          ∃ χ : Gen → Kˣ,
            (∀ r ∈ pres.rels, evalWordGroup χ r = 1) ∧ evalWordGroup χ pres.target ≠ 1 := by
        intro a b hP hAnz hNe
        have ha_nz : ∀ e : CFEdge pres, a e ≠ 0 := fun e h0 =>
          hAnz (Finset.prod_eq_zero (Finset.mem_univ e) h0)
        have hAncEq : ∀ s : Gen, a (cfAnchorPos s) * a (cfAnchorNeg s) =
            b (cfAnchorPos s) * b (cfAnchorNeg s) := by
          intro s
          have hmem : ({cfAnchorPos (pres := pres) s, cfAnchorNeg (pres := pres) s},
              ({0, 1} : Finset (Fin 2))) ∈ commonFramePrem pres := by
            unfold commonFramePrem
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩)))
          have h := hP _ hmem
          have hne : cfAnchorPos (pres := pres) s ≠ cfAnchorNeg (pres := pres) s := by
            simp [cfAnchorPos, cfAnchorNeg]
          rwa [Finset.prod_pair hne, Finset.prod_pair hne] at h
        have hbp_nz : ∀ s : Gen, b (cfAnchorPos s) ≠ 0 := by
          intro s h0
          have h := hAncEq s
          rw [h0, zero_mul] at h
          exact mul_ne_zero (ha_nz _) (ha_nz _) h
        let χ : Gen → Kˣ := fun s =>
          Units.mk0 (b (cfAnchorPos s) / a (cfAnchorPos s))
            (div_ne_zero (hbp_nz s) (ha_nz _))
        have hNegRatio : ∀ s : Gen, b (cfAnchorNeg s) / a (cfAnchorNeg s) = ((χ s)⁻¹ : Kˣ) := by
          intro s
          have hProd : (b (cfAnchorPos s) / a (cfAnchorPos s)) *
              (b (cfAnchorNeg s) / a (cfAnchorNeg s)) = 1 := by
            rw [div_mul_div_comm, ← hAncEq s, div_self (mul_ne_zero (ha_nz _) (ha_nz _))]
          have hChi : ((χ s : Kˣ) : K) * (b (cfAnchorNeg s) / a (cfAnchorNeg s)) = 1 := hProd
          calc b (cfAnchorNeg s) / a (cfAnchorNeg s)
              = (((χ s)⁻¹ : Kˣ) : K) * (((χ s : Kˣ) : K) * (b (cfAnchorNeg s) / a (cfAnchorNeg s))) := by
                rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
            _ = (((χ s)⁻¹ : Kˣ) : K) * 1 := by rw [hChi]
            _ = (((χ s)⁻¹ : Kˣ) : K) := mul_one _
        have hLetterRatio : ∀ (e : CFEdge pres) (l : SignedLetter Gen),
            a e * a (if l.2 then cfAnchorNeg l.1 else cfAnchorPos l.1) =
              b e * b (if l.2 then cfAnchorNeg l.1 else cfAnchorPos l.1) →
            b e / a e = ((if l.2 then χ l.1 else (χ l.1)⁻¹ : Kˣ) : K) := by
          intro e l hEq
          cases hl2 : l.2 with
          | true =>
            simp only [hl2, ↓reduceIte] at hEq ⊢
            have hProd : (b e / a e) * (b (cfAnchorNeg l.1) / a (cfAnchorNeg l.1)) = 1 := by
              rw [div_mul_div_comm, ← hEq, div_self (mul_ne_zero (ha_nz _) (ha_nz _))]
            rw [hNegRatio l.1] at hProd
            calc b e / a e
                = ((b e / a e) * (((χ l.1)⁻¹ : Kˣ) : K)) * ((χ l.1 : Kˣ) : K) := by
                  rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
              _ = 1 * ((χ l.1 : Kˣ) : K) := by rw [hProd]
              _ = ((χ l.1 : Kˣ) : K) := one_mul _
          | false =>
            simp only [hl2, Bool.false_eq_true, ↓reduceIte] at hEq ⊢
            have hProd : (b e / a e) * (b (cfAnchorPos l.1) / a (cfAnchorPos l.1)) = 1 := by
              rw [div_mul_div_comm, ← hEq, div_self (mul_ne_zero (ha_nz _) (ha_nz _))]
            have hChi : (b e / a e) * ((χ l.1 : Kˣ) : K) = 1 := hProd
            calc b e / a e
                = ((b e / a e) * ((χ l.1 : Kˣ) : K)) * (((χ l.1)⁻¹ : Kˣ) : K) := by
                  rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
              _ = 1 * (((χ l.1)⁻¹ : Kˣ) : K) := by rw [hChi]
              _ = (((χ l.1)⁻¹ : Kˣ) : K) := one_mul _
        have hRelRatio : ∀ (k : Fin pres.rels.length) (i : Fin (pres.rels[k.1]'k.2).length),
            b (cfRelOcc k i) / a (cfRelOcc k i) =
              ((if ((pres.rels[k.1]'k.2)[i.1]'i.2).2 then χ ((pres.rels[k.1]'k.2)[i.1]'i.2).1
                else (χ ((pres.rels[k.1]'k.2)[i.1]'i.2).1)⁻¹ : Kˣ) : K) := by
          intro k i
          apply hLetterRatio (cfRelOcc k i) ((pres.rels[k.1]'k.2)[i.1]'i.2)
          have hmem : ({cfRelOcc (pres := pres) k i,
              if ((pres.rels[k.1]'k.2)[i.1]'i.2).2 then cfAnchorNeg ((pres.rels[k.1]'k.2)[i.1]'i.2).1
              else cfAnchorPos ((pres.rels[k.1]'k.2)[i.1]'i.2).1}, ({0, 1} : Finset (Fin 2))) ∈
              commonFramePrem pres := by
            unfold commonFramePrem
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨⟨k, i⟩, Finset.mem_univ _, rfl⟩)))
          have h := hP _ hmem
          have hne : cfRelOcc (pres := pres) k i ≠
              if ((pres.rels[k.1]'k.2)[i.1]'i.2).2 then cfAnchorNeg ((pres.rels[k.1]'k.2)[i.1]'i.2).1
              else cfAnchorPos ((pres.rels[k.1]'k.2)[i.1]'i.2).1 := by
            split_ifs <;> simp [cfRelOcc, cfAnchorNeg, cfAnchorPos]
          rwa [Finset.prod_pair hne, Finset.prod_pair hne] at h
        have hTgtRatio : ∀ j : Fin pres.target.length,
            b (cfTgtOcc j) / a (cfTgtOcc j) =
              ((if (pres.target[j.1]'j.2).2 then χ (pres.target[j.1]'j.2).1
                else (χ (pres.target[j.1]'j.2).1)⁻¹ : Kˣ) : K) := by
          intro j
          apply hLetterRatio (cfTgtOcc j) (pres.target[j.1]'j.2)
          have hmem : ({cfTgtOcc (pres := pres) j,
              if (pres.target[j.1]'j.2).2 then cfAnchorNeg (pres.target[j.1]'j.2).1
              else cfAnchorPos (pres.target[j.1]'j.2).1}, ({0, 1} : Finset (Fin 2))) ∈
              commonFramePrem pres := by
            unfold commonFramePrem
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
          have h := hP _ hmem
          have hne : cfTgtOcc (pres := pres) j ≠
              if (pres.target[j.1]'j.2).2 then cfAnchorNeg (pres.target[j.1]'j.2).1
              else cfAnchorPos (pres.target[j.1]'j.2).1 := by
            split_ifs <;> simp [cfTgtOcc, cfAnchorNeg, cfAnchorPos]
          rwa [Finset.prod_pair hne, Finset.prod_pair hne] at h
        have hRelProd : ∀ k : Fin pres.rels.length,
            (∏ i : Fin (pres.rels[k.1]'k.2).length, a (cfRelOcc k i)) =
            (∏ i : Fin (pres.rels[k.1]'k.2).length, b (cfRelOcc k i)) := by
          intro k
          have hmem : (Finset.univ.image (fun i : Fin (pres.rels[k.1]'k.2).length =>
              cfRelOcc (pres := pres) k i), ({0, 1} : Finset (Fin 2))) ∈ commonFramePrem pres := by
            unfold commonFramePrem
            exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
          have h := hP _ hmem
          have hInj : ∀ i₁ ∈ (Finset.univ : Finset (Fin (pres.rels[k.1]'k.2).length)),
              ∀ i₂ ∈ (Finset.univ : Finset (Fin (pres.rels[k.1]'k.2).length)),
              cfRelOcc (pres := pres) k i₁ = cfRelOcc (pres := pres) k i₂ → i₁ = i₂ := by
            intro i₁ _ i₂ _ hEq
            simp only [cfRelOcc, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq,
              true_and] at hEq
            exact hEq
          rwa [Finset.prod_image hInj, Finset.prod_image hInj] at h
        refine ⟨χ, ?_, ?_⟩
        · intro r hr
          rcases List.mem_iff_getElem.mp hr with ⟨idx, hlt, rfl⟩
          let k : Fin pres.rels.length := ⟨idx, hlt⟩
          apply Units.ext
          rw [Units.val_one]
          unfold evalWordGroup
          rw [list_map_prod_eq_fin_prod, units_val_prod]
          have hStep : (∏ i : Fin (pres.rels[k.1]'k.2).length,
              ((if ((pres.rels[k.1]'k.2)[i.1]'i.2).2 then χ ((pres.rels[k.1]'k.2)[i.1]'i.2).1
                else (χ ((pres.rels[k.1]'k.2)[i.1]'i.2).1)⁻¹ : Kˣ) : K)) =
              ∏ i : Fin (pres.rels[k.1]'k.2).length, b (cfRelOcc k i) / a (cfRelOcc k i) :=
            Finset.prod_congr rfl fun i _ => (hRelRatio k i).symm
          rw [hStep, Finset.prod_div_distrib, ← hRelProd k]
          exact div_self (Finset.prod_ne_zero_iff.mpr fun i _ => ha_nz _)
        · intro hTgt1
          have hVal1 : ((evalWordGroup χ pres.target : Kˣ) : K) = 1 := by
            rw [hTgt1, Units.val_one]
          unfold evalWordGroup at hVal1
          rw [list_map_prod_eq_fin_prod, units_val_prod] at hVal1
          have hTgtDiv : (∏ j : Fin pres.target.length, b (cfTgtOcc j) / a (cfTgtOcc j)) = 1 := by
            rw [← hVal1]
            exact Finset.prod_congr rfl fun j _ => hTgtRatio j
          have hAllDiv : (∏ e : CFEdge pres, b e) / (∏ e : CFEdge pres, a e) = 1 := by
            rw [← Finset.prod_div_distrib, prod_cfEdge pres (fun e => b e / a e)]
            have h1 : (∏ s : Gen, (b (cfAnchorPos s) / a (cfAnchorPos s)) *
                (b (cfAnchorNeg s) / a (cfAnchorNeg s))) = 1 :=
              Finset.prod_eq_one fun s _ => by
                rw [div_mul_div_comm, ← hAncEq s, div_self (mul_ne_zero (ha_nz _) (ha_nz _))]
            have h2 : (∏ k : Fin pres.rels.length,
                ∏ i : Fin (pres.rels[k.1]'k.2).length, b (cfRelOcc k i) / a (cfRelOcc k i)) = 1 :=
              Finset.prod_eq_one fun k _ => by
                rw [Finset.prod_div_distrib, ← hRelProd k,
                  div_self (Finset.prod_ne_zero_iff.mpr fun i _ => ha_nz _)]
            rw [h1, h2, hTgtDiv, one_mul, one_mul]
          have hEq : (∏ e : CFEdge pres, b e) = ∏ e : CFEdge pres, a e := by
            calc ∏ e : CFEdge pres, b e
                = ((∏ e : CFEdge pres, b e) / (∏ e : CFEdge pres, a e)) * (∏ e : CFEdge pres, a e) :=
                  (div_mul_cancel₀ _ hAnz).symm
              _ = 1 * (∏ e : CFEdge pres, a e) := by rw [hAllDiv]
              _ = ∏ e : CFEdge pres, a e := one_mul _
          exact hNe hEq.symm
      have hP12 : ∀ A : Finset (CFEdge pres),
          (A, ({0, 1} : Finset (Fin 2))) ∈ commonFramePrem pres →
          (∏ e ∈ A, T₁ e x₀) = ∏ e ∈ A, T₂ e x₀ := by
        intro A hA
        have h := congrFun (hPrem (A, {0, 1}) hA) x₀
        rwa [evalSubTNK_commonFrame, evalSubTNK_commonFrame] at h
      by_cases h1nz : (∏ e : CFEdge pres, T₁ e x₀) ≠ 0
      · exact hExtract (fun e => T₁ e x₀) (fun e => T₂ e x₀) hP12 h1nz hProdNe
      · push Not at h1nz
        have h2nz : (∏ e : CFEdge pres, T₂ e x₀) ≠ 0 := fun h2z => hProdNe (h1nz.trans h2z.symm)
        exact hExtract (fun e => T₂ e x₀) (fun e => T₁ e x₀)
          (fun A hA => (hP12 A hA).symm) h2nz hProdNe.symm
    · -- Empty `CFEdge pres`: `evalFullTNK` is identically `1` for both, contradicting `hFullNe`!
      exfalso
      have : IsEmpty (CFEdge pres) := not_nonempty_iff.mp hEne
      apply hFullNe
      funext x
      unfold evalFullTNK evalSubTNK
      apply Finset.sum_congr rfl; intro w _
      have hEmptyA : ∀ (T : ∀ e : CFEdge pres, HNTensorK K Dom (commonFrameInc e)),
          (∏ e : (Finset.univ : Finset (CFEdge pres)), T e.val (fun l =>
            if h : l.val ∈ (∅ : Finset (Fin 2)) then x ⟨l.val, h⟩
            else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) = 1 :=
        fun _ => Finset.prod_eq_one fun e _ => False.elim (IsEmpty.false e.val)
      rw [hEmptyA T₁, hEmptyA T₂]
  · -- Direction (←): any distinguishing `Kˣ`-character builds a dimension-1 twin!
    rintro ⟨χ, hRels, hTgtNe⟩ hEnt
    let Dom : Fin 2 → Type := fun _ => PUnit
    let T₁ : ∀ e : CFEdge pres, HNTensorK K Dom (commonFrameInc e) := fun _ _ => 1
    let val₂ : CFEdge pres → K
      | Sum.inl (Sum.inl s) => (χ s : K)
      | Sum.inl (Sum.inr s) => ((χ s)⁻¹ : Kˣ)
      | Sum.inr (Sum.inl ⟨k, i⟩) =>
          let l := (pres.rels[k.1]'k.2)[i.1]'i.2
          if l.2 then (χ l.1 : K) else ((χ l.1)⁻¹ : Kˣ)
      | Sum.inr (Sum.inr j) =>
          let l := pres.target[j.1]'j.2
          if l.2 then (χ l.1 : K) else ((χ l.1)⁻¹ : Kˣ)
    let T₂ : ∀ e : CFEdge pres, HNTensorK K Dom (commonFrameInc e) := fun e _ => val₂ e
    have hPrem : ∀ p ∈ commonFramePrem pres,
        evalSubTNK commonFrameInc T₁ p.1 p.2 = evalSubTNK commonFrameInc T₂ p.1 p.2 := by
      intro p hp
      unfold commonFramePrem at hp
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp
      rcases hp with (((⟨s, rfl⟩ | ⟨⟨k, i⟩, rfl⟩) | ⟨j, rfl⟩) | ⟨k, rfl⟩)
      · funext x
        rw [evalSubTNK_commonFrame, evalSubTNK_commonFrame]
        have hne : cfAnchorPos (pres := pres) s ≠ cfAnchorNeg (pres := pres) s := by
          simp [cfAnchorPos, cfAnchorNeg]
        rw [Finset.prod_pair hne, Finset.prod_pair hne]
        dsimp only [T₁, T₂, val₂, cfAnchorPos, cfAnchorNeg]
        rw [one_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      · funext x
        rw [evalSubTNK_commonFrame, evalSubTNK_commonFrame]
        have hne : cfRelOcc (pres := pres) k i ≠
            if ((pres.rels[k.1]'k.2)[i.1]'i.2).2 then cfAnchorNeg ((pres.rels[k.1]'k.2)[i.1]'i.2).1
            else cfAnchorPos ((pres.rels[k.1]'k.2)[i.1]'i.2).1 := by
          split_ifs <;> simp [cfRelOcc, cfAnchorNeg, cfAnchorPos]
        rw [Finset.prod_pair hne, Finset.prod_pair hne]
        dsimp only [T₁, T₂, val₂, cfRelOcc]
        rw [one_mul]
        cases ((pres.rels[k.1]'k.2)[i.1]'i.2).2
        · simp only [Bool.false_eq_true, ↓reduceIte, cfAnchorPos]
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        · simp only [↓reduceIte, cfAnchorNeg]
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      · funext x
        rw [evalSubTNK_commonFrame, evalSubTNK_commonFrame]
        have hne : cfTgtOcc (pres := pres) j ≠
            if (pres.target[j.1]'j.2).2 then cfAnchorNeg (pres.target[j.1]'j.2).1
            else cfAnchorPos (pres.target[j.1]'j.2).1 := by
          split_ifs <;> simp [cfTgtOcc, cfAnchorNeg, cfAnchorPos]
        rw [Finset.prod_pair hne, Finset.prod_pair hne]
        dsimp only [T₁, T₂, val₂, cfTgtOcc]
        rw [one_mul]
        cases (pres.target[j.1]'j.2).2
        · simp only [Bool.false_eq_true, ↓reduceIte, cfAnchorPos]
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        · simp only [↓reduceIte, cfAnchorNeg]
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      · funext x
        rw [evalSubTNK_commonFrame, evalSubTNK_commonFrame]
        have hInj : ∀ i₁ ∈ (Finset.univ : Finset (Fin (pres.rels[k.1]'k.2).length)),
            ∀ i₂ ∈ (Finset.univ : Finset (Fin (pres.rels[k.1]'k.2).length)),
            cfRelOcc (pres := pres) k i₁ = cfRelOcc (pres := pres) k i₂ → i₁ = i₂ := by
          intro i₁ _ i₂ _ hEq
          simp only [cfRelOcc, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq,
            true_and] at hEq
          exact hEq
        rw [Finset.prod_image hInj, Finset.prod_image hInj]
        dsimp only [T₁, T₂]
        rw [Finset.prod_const_one]
        have hR : evalWordGroup χ (pres.rels[k.1]'k.2) = 1 :=
          hRels _ (List.mem_iff_getElem.mpr ⟨k.1, k.2, rfl⟩)
        have hRval : ((evalWordGroup χ (pres.rels[k.1]'k.2) : Kˣ) : K) = 1 := by
          rw [hR, Units.val_one]
        unfold evalWordGroup at hRval
        rw [list_map_prod_eq_fin_prod, units_val_prod] at hRval
        rw [← hRval]
        apply Finset.prod_congr rfl; intro i _
        dsimp only [val₂, cfRelOcc]
        cases ((pres.rels[k.1]'k.2)[i.1]'i.2).2 <;> rfl
    have : Nonempty (CFEdge pres) := by
      by_cases hT : pres.target.length = 0
      · exfalso
        have ht : pres.target = [] := List.eq_nil_of_length_eq_zero hT
        rw [ht] at hTgtNe
        exact hTgtNe rfl
      · exact ⟨cfTgtOcc ⟨0, Nat.pos_of_ne_zero hT⟩⟩
    have hFull := congrFun (hEnt Dom T₁ T₂ hPrem) emptyLegAssign
    rw [evalFullTNK_commonFrame T₁, evalFullTNK_commonFrame T₂] at hFull
    simp only [Fintype.sum_unique, T₁, T₂, Finset.prod_const_one] at hFull
    rw [prod_cfEdge pres val₂] at hFull
    have hAnc1 : (∏ s : Gen, val₂ (cfAnchorPos s) * val₂ (cfAnchorNeg s)) = 1 :=
      Finset.prod_eq_one fun s _ => by
        dsimp only [val₂, cfAnchorPos, cfAnchorNeg]
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hRel1 : (∏ k : Fin pres.rels.length,
        ∏ i : Fin (pres.rels[k.1]'k.2).length, val₂ (cfRelOcc k i)) = 1 :=
      Finset.prod_eq_one fun k _ => by
        have hR : evalWordGroup χ (pres.rels[k.1]'k.2) = 1 :=
          hRels _ (List.mem_iff_getElem.mpr ⟨k.1, k.2, rfl⟩)
        have hRval : ((evalWordGroup χ (pres.rels[k.1]'k.2) : Kˣ) : K) = 1 := by
          rw [hR, Units.val_one]
        unfold evalWordGroup at hRval
        rw [list_map_prod_eq_fin_prod, units_val_prod] at hRval
        rw [← hRval]
        apply Finset.prod_congr rfl; intro i _
        dsimp only [val₂, cfRelOcc]
        cases ((pres.rels[k.1]'k.2)[i.1]'i.2).2 <;> rfl
    have hTgtEq : (∏ j : Fin pres.target.length, val₂ (cfTgtOcc j)) =
        ((evalWordGroup χ pres.target : Kˣ) : K) := by
      unfold evalWordGroup
      rw [list_map_prod_eq_fin_prod, units_val_prod]
      apply Finset.prod_congr rfl; intro j _
      dsimp only [val₂, cfTgtOcc]
      cases (pres.target[j.1]'j.2).2 <;> rfl
    rw [hAnc1, hRel1, one_mul, one_mul, hTgtEq] at hFull
    exact hTgtNe (Units.ext hFull.symm)

/-! #### Concrete Instantiations: Gates 1–3, `Z₂` Twin & `d = 3` Anchor-Ratio Counterexample, and `S₃` Failure -/

/-- Gate 1 presentation: `⟨g | g = 1⟩`, target `w = g²`. -/
def gate1Pres : WordPresentation Unit :=
  ⟨[[((), true)]], [((), true), ((), true)]⟩

/-- Gate 2 presentation: `⟨g | g² = 1⟩`, target `w = g²`. -/
def gate2Pres : WordPresentation Unit :=
  ⟨[[((), true), ((), true)]], [((), true), ((), true)]⟩

/-- Gate 3 presentation: `⟨g, h | g² = h² = (gh)² = 1⟩`, target `w = [g, h]`. -/
def gate3Pres : WordPresentation (Fin 2) :=
  ⟨[[(0, true), (0, true)],
    [(1, true), (1, true)],
    [(0, true), (1, true), (0, true), (1, true)]],
   [(0, true), (1, true), (0, false), (1, false)]⟩

/-- **Gate 1 (`⟨g | g = 1⟩, w = g²`) entails over EVERY field `K`.** -/
theorem commonFrame_gate1_entails (K : Type) [Field K] :
    HyperTNEntailsK K (commonFrameInc (E := CFEdge gate1Pres)) (commonFramePrem gate1Pres) := by
  by_contra hNot
  rcases (twoPort_word_twin_iff_character (K := K) gate1Pres).mp hNot with ⟨χ, hRels, hTgt⟩
  have hg : evalWordGroup χ [((), true)] = 1 := hRels _ (by simp [gate1Pres])
  simp only [evalWordGroup, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    ↓reduceIte, mul_one] at hg
  apply hTgt
  simp only [gate1Pres, evalWordGroup, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    ↓reduceIte, mul_one, hg]

/-- **Gate 2 (`⟨g | g² = 1⟩, w = g²`) entails over EVERY field `K`.** -/
theorem commonFrame_gate2_entails (K : Type) [Field K] :
    HyperTNEntailsK K (commonFrameInc (E := CFEdge gate2Pres)) (commonFramePrem gate2Pres) := by
  by_contra hNot
  rcases (twoPort_word_twin_iff_character (K := K) gate2Pres).mp hNot with ⟨χ, hRels, hTgt⟩
  have hg2 : evalWordGroup χ [((), true), ((), true)] = 1 := hRels _ (by simp [gate2Pres])
  exact hTgt hg2

/-- **Gate 3 (`⟨g, h | g² = h² = (gh)² = 1⟩, w = [g, h]`) entails over EVERY field `K`.** -/
theorem commonFrame_gate3_entails (K : Type) [Field K] :
    HyperTNEntailsK K (commonFrameInc (E := CFEdge gate3Pres)) (commonFramePrem gate3Pres) := by
  by_contra hNot
  rcases (twoPort_word_twin_iff_character (K := K) gate3Pres).mp hNot with ⟨χ, _, hTgt⟩
  apply hTgt
  simp only [gate3Pres, evalWordGroup, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    ↓reduceIte, Bool.false_eq_true, mul_one]
  rw [mul_left_comm (χ 0) (χ 1), ← mul_assoc (χ 0), mul_inv_cancel, one_mul, mul_inv_cancel]

/-- 7-factor `Z₂` presentation `⟨g | g² = 1⟩, w = g` (relator padded as `g g g g⁻¹`, giving
`2 + 4 + 1 = 7` factors). -/
def z2Pres : WordPresentation Unit :=
  ⟨[[((), true), ((), true), ((), true), ((), false)]], [((), true)]⟩

lemma card_cfEdge_z2Pres : Fintype.card (CFEdge z2Pres) = 7 := rfl

/-- Diagonal entries `(1, 1, 4)` of the squared anchor ratio in the `d = 3` counterexample. -/
def z2SqDiag : Fin 3 → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => 4

/-- **Concrete `Z₂` Positive Twin & `d = 3` Anchor-Ratio Counterexample (`commonFrame_z2_positive_twin`):**
On the 7-factor compiled hypergraph for `⟨g | g² = 1⟩, w = g`:
1. Explicit `d = 2` separating twin (`diag(1, -1)` vs `I₂` on all 7 factors) satisfies every
   premise with full targets `0 ≠ 2`, refuting `HyperTNEntailsK ℝ`;
2. Explicit `d = 3` separating twin (`diag(1, -1, 2)` vs `I₃` at anchor `p_g`, `diag(1, -1, 0)` vs
   `diag(1, 1, 0)` on the other 6 factors) satisfies every premise with full targets `0 ≠ 2`, and
   its `p_g`-readout ratio `D` satisfies `D * D = diag(1, 1, 4)`, which is NOT a scalar multiple
   of `I₃`! -/
theorem commonFrame_z2_positive_twin :
    Fintype.card (CFEdge z2Pres) = 7 ∧
    (∃ (T₁ T₂ : ∀ e : CFEdge z2Pres, HNTensorK ℝ (fun _ : Fin 2 => Fin 2) (commonFrameInc e)),
      (∀ p ∈ commonFramePrem z2Pres,
        evalSubTNK commonFrameInc T₁ p.1 p.2 = evalSubTNK commonFrameInc T₂ p.1 p.2) ∧
      evalFullTNK commonFrameInc T₁ ∅ emptyLegAssign = 0 ∧
      evalFullTNK commonFrameInc T₂ ∅ emptyLegAssign = 2 ∧
      ¬ HyperTNEntailsK ℝ (commonFrameInc (E := CFEdge z2Pres)) (commonFramePrem z2Pres)) ∧
    (∃ (T₁ T₂ : ∀ e : CFEdge z2Pres, HNTensorK ℝ (fun _ : Fin 2 => Fin 3) (commonFrameInc e)),
      (∀ p ∈ commonFramePrem z2Pres,
        evalSubTNK commonFrameInc T₁ p.1 p.2 = evalSubTNK commonFrameInc T₂ p.1 p.2) ∧
      evalFullTNK commonFrameInc T₁ ∅ emptyLegAssign = 0 ∧
      evalFullTNK commonFrameInc T₂ ∅ emptyLegAssign = 2 ∧
      ∀ D : Matrix (Fin 3) (Fin 3) ℝ,
        twoPortMat commonFrameInc {cfAnchorPos (pres := z2Pres) ()} 0 1 (by decide) T₁ =
          D * twoPortMat commonFrameInc {cfAnchorPos (pres := z2Pres) ()} 0 1 (by decide) T₂ →
        D * D = Matrix.diagonal z2SqDiag ∧
        ∀ c : ℝ, D * D ≠ c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  refine ⟨card_cfEdge_z2Pres, ?_, ?_⟩
  · -- Part 1: Explicit `d = 2` twin (`diag(1, -1)` vs `I₂` on all 7 factors).
    let d1 : Fin 2 → ℝ := fun | 0 => 1 | 1 => -1
    let d2 : Fin 2 → ℝ := fun | 0 => 1 | 1 => 1
    let T₁ : CFEdge z2Pres → HNTensorK ℝ (fun _ : Fin 2 => Fin 2) ({0, 1} : Finset (Fin 2)) :=
      fun _ x =>
        if x ⟨0, Finset.mem_insert_self 0 {1}⟩ =
           x ⟨1, Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)⟩
        then d1 (x ⟨0, Finset.mem_insert_self 0 {1}⟩) else 0
    let T₂ : CFEdge z2Pres → HNTensorK ℝ (fun _ : Fin 2 => Fin 2) ({0, 1} : Finset (Fin 2)) :=
      fun _ x =>
        if x ⟨0, Finset.mem_insert_self 0 {1}⟩ =
           x ⟨1, Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)⟩
        then d2 (x ⟨0, Finset.mem_insert_self 0 {1}⟩) else 0
    have hEven : ∀ (A : Finset (CFEdge z2Pres)), Even A.card →
        evalSubTNK commonFrameInc T₁ A {0, 1} = evalSubTNK commonFrameInc T₂ A {0, 1} := by
      intro A ⟨k, hk⟩
      funext x
      rw [evalSubTNK_commonFrame, evalSubTNK_commonFrame]
      dsimp only [T₁, T₂]
      rw [Finset.prod_const, Finset.prod_const, hk]
      by_cases hEq : x ⟨0, Finset.mem_insert_self 0 {1}⟩ =
          x ⟨1, Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)⟩
      · simp only [hEq, ↓reduceIte]
        have hv : ∀ v : Fin 2, v = 0 ∨ v = 1 := fun v => by fin_cases v <;> simp
        rcases hv (x ⟨1, Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)⟩) with h0 | h1
        · rw [h0]
        · rw [h1]; dsimp only [d1, d2]
          rw [← two_mul, pow_mul]; norm_num
      · simp only [hEq, ↓reduceIte]
    have hPrem : ∀ p ∈ commonFramePrem z2Pres,
        evalSubTNK commonFrameInc T₁ p.1 p.2 = evalSubTNK commonFrameInc T₂ p.1 p.2 := by
      intro p hp
      unfold commonFramePrem at hp
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp
      rcases hp with (((⟨s, rfl⟩ | ⟨⟨k, i⟩, rfl⟩) | ⟨j, rfl⟩) | ⟨k, rfl⟩)
      · apply hEven
        have hne : cfAnchorPos (pres := z2Pres) s ≠ cfAnchorNeg (pres := z2Pres) s := by
          simp [cfAnchorPos, cfAnchorNeg]
        rw [Finset.card_pair hne]; exact ⟨1, rfl⟩
      · apply hEven
        have hne : cfRelOcc (pres := z2Pres) k i ≠
            if ((z2Pres.rels[k.1]'k.2)[i.1]'i.2).2 then cfAnchorNeg ((z2Pres.rels[k.1]'k.2)[i.1]'i.2).1
            else cfAnchorPos ((z2Pres.rels[k.1]'k.2)[i.1]'i.2).1 := by
          split_ifs <;> simp [cfRelOcc, cfAnchorNeg, cfAnchorPos]
        rw [Finset.card_pair hne]; exact ⟨1, rfl⟩
      · apply hEven
        have hne : cfTgtOcc (pres := z2Pres) j ≠
            if (z2Pres.target[j.1]'j.2).2 then cfAnchorNeg (z2Pres.target[j.1]'j.2).1
            else cfAnchorPos (z2Pres.target[j.1]'j.2).1 := by
          split_ifs <;> simp [cfTgtOcc, cfAnchorNeg, cfAnchorPos]
        rw [Finset.card_pair hne]; exact ⟨1, rfl⟩
      · apply hEven
        dsimp only
        rcases k with ⟨kv, hkv⟩
        have hkv0 : kv = 0 := Nat.lt_one_iff.mp hkv
        subst hkv0
        have hInj : Set.InjOn
            (fun i : Fin (z2Pres.rels[0]'hkv).length => cfRelOcc (pres := z2Pres) ⟨0, hkv⟩ i)
            (Finset.univ : Finset (Fin (z2Pres.rels[0]'hkv).length)) := fun i₁ _ i₂ _ hEq =>
          eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Sum.inr.inj hEq))).2
        rw [Finset.card_image_of_injOn hInj, Finset.card_fin]
        exact ⟨2, rfl⟩
    have hT₁_at : ∀ (e : CFEdge z2Pres) (i j : Fin 2),
        T₁ e (twoPortAssign h01 i j) = if i = j then d1 i else 0 := fun _ i j => by
      dsimp only [T₁]
      rw [twoPortAssign_u, twoPortAssign_v]
    have hT₂_at : ∀ (e : CFEdge z2Pres) (i j : Fin 2),
        T₂ e (twoPortAssign h01 i j) = if i = j then d2 i else 0 := fun _ i j => by
      dsimp only [T₂]
      rw [twoPortAssign_u, twoPortAssign_v]
    have hSumDiag2 : ∀ (df : Fin 2 → ℝ),
        (∑ i : Fin 2, ∑ j : Fin 2, (if i = j then df i else 0) ^ 7) =
        df 0 ^ 7 + df 1 ^ 7 := by
      intro df
      have hRow : ∀ i : Fin 2, (∑ j : Fin 2, (if i = j then df i else 0) ^ 7) = df i ^ 7 := by
        intro i
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte]
        · intro j _ hne; simp only [hne.symm, ↓reduceIte]; norm_num
        · intro h; exact absurd (Finset.mem_univ i) h
      simp_rw [hRow, Fin.sum_univ_two]
    have hFull1 : evalFullTNK commonFrameInc T₁ ∅ emptyLegAssign = 0 := by
      rw [evalFullTNK_commonFrame T₁]
      simp_rw [hT₁_at]
      simp only [Finset.prod_const, Finset.card_univ, card_cfEdge_z2Pres, hSumDiag2]
      dsimp only [d1]; norm_num
    have hFull2 : evalFullTNK commonFrameInc T₂ ∅ emptyLegAssign = 2 := by
      rw [evalFullTNK_commonFrame T₂]
      simp_rw [hT₂_at]
      simp only [Finset.prod_const, Finset.card_univ, card_cfEdge_z2Pres, hSumDiag2]
      dsimp only [d2]; norm_num
    refine ⟨T₁, T₂, hPrem, hFull1, hFull2, fun hEnt => ?_⟩
    have hEq := congrFun (hEnt (fun _ => Fin 2) T₁ T₂ hPrem) emptyLegAssign
    rw [hFull1, hFull2] at hEq
    norm_num at hEq
  · -- Part 2: Explicit `d = 3` anchor-ratio counterexample (`diag(1, -1, 2)` vs `I₃` at `p_g`).
    let a1 : Fin 3 → ℝ := fun | 0 => 1 | 1 => -1 | 2 => 2
    let a2 : Fin 3 → ℝ := fun | 0 => 1 | 1 => 1 | 2 => 1
    let o1 : Fin 3 → ℝ := fun | 0 => 1 | 1 => -1 | 2 => 0
    let o2 : Fin 3 → ℝ := fun | 0 => 1 | 1 => 1 | 2 => 0
    let T₁ : CFEdge z2Pres → HNTensorK ℝ (fun _ : Fin 2 => Fin 3) ({0, 1} : Finset (Fin 2)) :=
      fun e x =>
        if x ⟨0, Finset.mem_insert_self 0 {1}⟩ =
           x ⟨1, Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)⟩ then
          if e = cfAnchorPos (pres := z2Pres) () then a1 (x ⟨0, Finset.mem_insert_self 0 {1}⟩)
          else o1 (x ⟨0, Finset.mem_insert_self 0 {1}⟩)
        else 0
    let T₂ : CFEdge z2Pres → HNTensorK ℝ (fun _ : Fin 2 => Fin 3) ({0, 1} : Finset (Fin 2)) :=
      fun e x =>
        if x ⟨0, Finset.mem_insert_self 0 {1}⟩ =
           x ⟨1, Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)⟩ then
          if e = cfAnchorPos (pres := z2Pres) () then a2 (x ⟨0, Finset.mem_insert_self 0 {1}⟩)
          else o2 (x ⟨0, Finset.mem_insert_self 0 {1}⟩)
        else 0
    have hPairEq : ∀ (e₁ e₂ : CFEdge z2Pres), e₁ ≠ e₂ →
        evalSubTNK commonFrameInc T₁ {e₁, e₂} {0, 1} =
          evalSubTNK commonFrameInc T₂ {e₁, e₂} {0, 1} := by
      intro e₁ e₂ hne
      funext x
      rw [evalSubTNK_commonFrame, evalSubTNK_commonFrame, Finset.prod_pair hne, Finset.prod_pair hne]
      dsimp only [T₁, T₂]
      by_cases hEq : x ⟨0, Finset.mem_insert_self 0 {1}⟩ =
          x ⟨1, Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)⟩
      · simp only [hEq, ↓reduceIte]
        have hv : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2 := fun v => by fin_cases v <;> simp
        have hi := hv (x ⟨1, Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)⟩)
        by_cases h1 : e₁ = cfAnchorPos () <;> by_cases h2 : e₂ = cfAnchorPos ()
        · exact absurd (h1.trans h2.symm) hne
        · simp only [h1, h2, ↓reduceIte]
          rcases hi with h0 | h0 | h0 <;> rw [h0] <;> dsimp only [a1, a2, o1, o2] <;> norm_num
        · simp only [h1, h2, ↓reduceIte]
          rcases hi with h0 | h0 | h0 <;> rw [h0] <;> dsimp only [a1, a2, o1, o2] <;> norm_num
        · simp only [h1, h2, ↓reduceIte]
          rcases hi with h0 | h0 | h0
          · rw [h0]
          · rw [h0]; dsimp only [o1, o2]; norm_num
          · rw [h0]
      · simp only [hEq, ↓reduceIte, mul_zero]
    have hPrem : ∀ p ∈ commonFramePrem z2Pres,
        evalSubTNK commonFrameInc T₁ p.1 p.2 = evalSubTNK commonFrameInc T₂ p.1 p.2 := by
      intro p hp
      unfold commonFramePrem at hp
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp
      rcases hp with (((⟨s, rfl⟩ | ⟨⟨k, i⟩, rfl⟩) | ⟨j, rfl⟩) | ⟨k, rfl⟩)
      · apply hPairEq
        simp [cfAnchorPos, cfAnchorNeg]
      · apply hPairEq
        split_ifs <;> simp [cfRelOcc, cfAnchorNeg, cfAnchorPos]
      · apply hPairEq
        split_ifs <;> simp [cfTgtOcc, cfAnchorNeg, cfAnchorPos]
      · funext x
        rw [evalSubTNK_commonFrame, evalSubTNK_commonFrame]
        dsimp only
        rcases k with ⟨kv, hkv⟩
        have hkv0 : kv = 0 := Nat.lt_one_iff.mp hkv
        subst hkv0
        have hInj : ∀ i₁ ∈ (Finset.univ : Finset (Fin (z2Pres.rels[0]'hkv).length)),
            ∀ i₂ ∈ (Finset.univ : Finset (Fin (z2Pres.rels[0]'hkv).length)),
            cfRelOcc (pres := z2Pres) ⟨0, hkv⟩ i₁ =
              cfRelOcc (pres := z2Pres) ⟨0, hkv⟩ i₂ → i₁ = i₂ := fun i₁ _ i₂ _ hEq =>
          eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Sum.inr.inj hEq))).2
        rw [Finset.prod_image hInj, Finset.prod_image hInj]
        have hNeP : ∀ i : Fin (z2Pres.rels[0]'hkv).length,
            cfRelOcc (pres := z2Pres) ⟨0, hkv⟩ i ≠ cfAnchorPos () :=
          fun _ => by simp [cfRelOcc, cfAnchorPos]
        simp only [T₁, T₂, hNeP, ↓reduceIte, Finset.prod_const, Finset.card_fin]
        have hLen : (z2Pres.rels[0]'hkv).length = 4 := rfl
        rw [hLen]
        by_cases hEq : x ⟨0, Finset.mem_insert_self 0 {1}⟩ =
            x ⟨1, Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)⟩
        · simp only [hEq, ↓reduceIte]
          have hv : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2 := fun v => by fin_cases v <;> simp
          rcases hv (x ⟨1, Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)⟩) with h0 | h0 | h0
          · rw [h0]
          · rw [h0]; dsimp only [o1, o2]; norm_num
          · rw [h0]
        · simp only [hEq, ↓reduceIte]
    have hT₁_at : ∀ (e : CFEdge z2Pres) (i j : Fin 3),
        T₁ e (twoPortAssign h01 i j) =
          if i = j then (if e = cfAnchorPos (pres := z2Pres) () then a1 i else o1 i) else 0 :=
      fun _ i j => by
        dsimp only [T₁]
        rw [twoPortAssign_u, twoPortAssign_v]
    have hT₂_at : ∀ (e : CFEdge z2Pres) (i j : Fin 3),
        T₂ e (twoPortAssign h01 i j) =
          if i = j then (if e = cfAnchorPos (pres := z2Pres) () then a2 i else o2 i) else 0 :=
      fun _ i j => by
        dsimp only [T₂]
        rw [twoPortAssign_u, twoPortAssign_v]
    have hEvalDiag : ∀ (af of_ : Fin 3 → ℝ) (i j : Fin 3),
        (∏ e : CFEdge z2Pres,
          if i = j then (if e = cfAnchorPos (pres := z2Pres) () then af i else of_ i) else 0) =
        if i = j then af i * (of_ i) ^ 6 else 0 := by
      intro af of_ i j
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (cfAnchorPos (pres := z2Pres) ()))]
        simp only [↓reduceIte]
        congr 1
        have hOther : ∀ e ∈ (Finset.univ : Finset (CFEdge z2Pres)).erase (cfAnchorPos ()),
            (if e = cfAnchorPos (pres := z2Pres) () then af j else of_ j) = of_ j := fun e he => by
          simp only [(Finset.mem_erase.mp he).1, ↓reduceIte]
        rw [Finset.prod_congr rfl hOther, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_cfEdge_z2Pres]
      · simp only [hij, ↓reduceIte, Finset.prod_const, Finset.card_univ, card_cfEdge_z2Pres]
        norm_num
    have hSumDiag3 : ∀ (af of_ : Fin 3 → ℝ),
        (∑ i : Fin 3, ∑ j : Fin 3, if i = j then af i * of_ i ^ 6 else 0) =
        af 0 * of_ 0 ^ 6 + af 1 * of_ 1 ^ 6 + af 2 * of_ 2 ^ 6 := by
      intro af of_
      have hRow : ∀ i : Fin 3, (∑ j : Fin 3, if i = j then af i * of_ i ^ 6 else 0) = af i * of_ i ^ 6 := by
        intro i
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte]
        · intro j _ hne; simp only [hne.symm, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ i) h
      simp_rw [hRow, Fin.sum_univ_three]
    have hFull1 : evalFullTNK commonFrameInc T₁ ∅ emptyLegAssign = 0 := by
      rw [evalFullTNK_commonFrame T₁]
      simp_rw [hT₁_at]
      simp only [hEvalDiag, hSumDiag3]
      dsimp only [a1, o1]; norm_num
    have hFull2 : evalFullTNK commonFrameInc T₂ ∅ emptyLegAssign = 2 := by
      rw [evalFullTNK_commonFrame T₂]
      simp_rw [hT₂_at]
      simp only [hEvalDiag, hSumDiag3]
      dsimp only [a2, o2]; norm_num
    have hMat1 : twoPortMat commonFrameInc {cfAnchorPos (pres := z2Pres) ()} 0 1 h01 T₁ =
        Matrix.diagonal a1 := by
      ext i j
      simp only [twoPortMat, Matrix.of_apply, evalSubTNK_commonFrame, Finset.prod_singleton,
        hT₁_at, ↓reduceIte, Matrix.diagonal_apply]
    have hMat2 : twoPortMat commonFrameInc {cfAnchorPos (pres := z2Pres) ()} 0 1 h01 T₂ =
        (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j
      simp only [twoPortMat, Matrix.of_apply, evalSubTNK_commonFrame, Finset.prod_singleton,
        hT₂_at, ↓reduceIte, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        fin_cases i <;> rfl
      · simp only [hij, ↓reduceIte]
    refine ⟨T₁, T₂, hPrem, hFull1, hFull2, fun D hD => ?_⟩
    rw [hMat1, hMat2, mul_one] at hD
    have hSq : D * D = Matrix.diagonal z2SqDiag := by
      rw [← hD, Matrix.diagonal_mul_diagonal]
      congr 1; funext i; fin_cases i <;> dsimp only [a1, z2SqDiag] <;> norm_num
    refine ⟨hSq, fun c hc => ?_⟩
    rw [hSq] at hc
    have h0 := congrFun (congrFun hc 0) 0
    have h2 := congrFun (congrFun hc 2) 2
    simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      ↓reduceIte, z2SqDiag] at h0 h2
    linarith

/-- Symmetric group `S₃` presentation `⟨g, h | g² = h² = (gh)³ = 1⟩`, target `w = [g, h]`. -/
def s3Pres : WordPresentation (Fin 2) :=
  ⟨[[(0, true), (0, true)],
    [(1, true), (1, true)],
    [(0, true), (1, true), (0, true), (1, true), (0, true), (1, true)]],
   [(0, true), (1, true), (0, false), (1, false)]⟩

/-- **HEADLINE THEOREM 3D (`commonFrame_S3_completeness_failure`):**
For the `S₃` presentation `G = ⟨g, h | g² = h² = (gh)³ = 1⟩` with commutator target `w = [g, h]`:
1. There exists a finite-group representation `φ : Fin 2 → Equiv.Perm (Fin 3)` (`g ↦ swap 0 1`,
   `h ↦ swap 1 2`) killing every relator of `s3Pres` with `evalWordGroup φ s3Pres.target ≠ 1`
   (so `w ≠ 1` in the presented group `S₃`);
2. YET over **EVERY field `K`** (in particular `ℝ` and `ℂ`), `HyperTNEntailsK K` **HOLDS** on
   the compiled common-frame two-leg hypergraph (every `Kˣ`-character kills `[g, h]`)! -/
theorem commonFrame_S3_completeness_failure :
    (∃ φ : Fin 2 → Equiv.Perm (Fin 3),
      (∀ r ∈ s3Pres.rels, evalWordGroup φ r = 1) ∧
      evalWordGroup φ s3Pres.target ≠ 1) ∧
    (∀ (K : Type) [Field K],
      HyperTNEntailsK K (commonFrameInc (E := CFEdge s3Pres)) (commonFramePrem s3Pres)) := by
  constructor
  · let φ : Fin 2 → Equiv.Perm (Fin 3)
      | 0 => Equiv.swap (0 : Fin 3) 1
      | 1 => Equiv.swap (1 : Fin 3) 2
    refine ⟨φ, ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · simp only [evalWordGroup, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          ↓reduceIte, mul_one, φ, Equiv.swap_mul_self]
      · rcases List.mem_cons.mp hr with rfl | hr
        · simp only [evalWordGroup, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
            ↓reduceIte, mul_one, φ, Equiv.swap_mul_self]
        · rcases List.mem_cons.mp hr with rfl | hr
          · ext x
            fin_cases x <;>
              simp only [evalWordGroup, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
                ↓reduceIte, mul_one, φ, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
                Equiv.swap_apply_def] <;>
              decide
          · cases hr
    · intro hEq
      have h0 := congrArg (fun π : Equiv.Perm (Fin 3) => π 0) hEq
      have hsw0 : (Equiv.swap (0 : Fin 3) 1)⁻¹ = Equiv.swap 0 1 := Equiv.symm_swap 0 1
      have hsw1 : (Equiv.swap (1 : Fin 3) 2)⁻¹ = Equiv.swap 1 2 := Equiv.symm_swap 1 2
      simp only [s3Pres, evalWordGroup, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        ↓reduceIte, Bool.false_eq_true, mul_one] at h0
      dsimp only [φ] at h0
      rw [hsw0, hsw1] at h0
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.swap_apply_def] at h0
      exact absurd h0 (by decide)
  · intro K _
    by_contra hNot
    rcases (twoPort_word_twin_iff_character (K := K) s3Pres).mp hNot with ⟨χ, _, hTgt⟩
    apply hTgt
    simp only [s3Pres, evalWordGroup, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      ↓reduceIte, Bool.false_eq_true, mul_one]
    rw [mul_left_comm (χ 0) (χ 1), ← mul_assoc (χ 0), mul_inv_cancel, one_mul, mul_inv_cancel]

end TwoPortNoGoAndAbelianCompiler

end Causality.TCTwoPortNoGoAndAbelianCompiler
