import Causality.TCTNGenInvL11

/-!
# Grand Unified Arbitrary-Topology Hypergraph Tensor-Network Generalized-Inverse Calculus (`TCGeneralTNGenInv`)

Unifies **ALL 11 levels** of the all-finite-domain partial-scope causal identifiability hierarchy
(`TC ⊊ TCPlus ⊊ TCPlus2 ⊊ TCUnified ⊊ TCMultiSplit ⊊ TCLevel6 ⊊ TNGenInv (L7) ⊊ TNGenInvL8 ⊊
TNGenInvL9 ⊊ TNGenInvL10 ⊊ TNGenInvL11`) AND arbitrary multi-anchor / multi-layer / cyclic / fork
tensor networks into **ONE** clean universal arbitrary-topology hypergraph calculus
**`GeneralTNGenInv`**, and demonstrates a genuine **Level-12 3-Anchor, 2-Layer Double-Generalized-Inverse
Cascade** (`G11_L12_3Anchor` & `G11_L12_3Anchor_conf`) derived directly inside the pure 3-axiom
`GenInvTNEq` calculus!

## Headline Results

### Part 1: Abstract Arbitrary-Topology Hypergraph Tensor Networks & 3-Axiom `GenInvTN` Calculus
- **Arbitrary Finite Hypergraph Tensor Networks (`LegAssign`, `HNTensor`, `evalSubTN`, `evalFullTN`):**
  For ANY finite factor-block index `E`, ANY finite leg index `L`, ANY hypergraph incidence
  `inc : E → Finset L`, ANY finite leg domains `Dom : L → Type`, and ANY unconstrained signed real
  factor tensors `T₁, T₂ : ∀ e : E, HNTensor Dom (inc e)`.
- **Syntactic Arbitrary-Topology Expression Algebra (`TNExpr inc S`) & 3-Axiom Equational Calculus
  (`GenInvTNEq inc Prem`):**
  Built from ONLY **3 unconditional zero-positivity, zero-rank algebraic primitives** (pure
  `exists_generalized_inverse` + `tngeninv_invariant_subspace_trace_id`):
  1. **Premise Sub-Network Swap (`premiseSwap`):** `subExpr A O false ≈ subExpr A O true` for `(A, O) ∈ Prem`.
  2. **Arbitrary-Cut Generalized-Inverse Insertion/Elimination (`genInv_self`, `genInv_mul_left`,
     `genInv_mul_right`, `genInv_sumOut_left`, `genInv_sumOut_right`):** `M * G * M = M` across ANY
     disjoint leg bipartition `(R, C)` of ANY sub-network `body`!
  3. **Invariant-Subspace Nilpotent-Quotient Spectral Trace (`GenInvTNTraceEq`):**
     `C * X = X * H`, `C ^ r = X * Y` ⇒ `(C ^ d).trace = (C' ^ d).trace` for all `d ≥ 1`!
- **`GenInvTNEq.sound`**, **`GenInvTNTraceEq.sound`**, **`GenInvTNProof.sound`**:
  Unconditional soundness over ALL finite leg domains and ALL unconstrained signed real tensors!

### Part 2: Arbitrary Semi-Markovian ADMG Hypergraph Lifting & `GeneralTNGenInvDerivable`
- **`admgHyperTN_PGIdentifiable`** & **`admgGeneralTNGenInv_PGIdentifiable`**:
  Lifts ANY hypergraph `GenInvTNProof` to ANY finite semi-Markovian ADMG `G` with pairwise-disjoint,
  pairwise-`NoCrossLatent` factor-block partition `F : E → Finset V` of `P_T`, pairwise-disjoint
  interface partition `I : L → Finset V` of `P_T \ X_T`, and arbitrary internal bidirected confounders
  inside every block!
- **`GeneralTNGenInvDerivable`** (`TC` + ONE single arbitrary-topology hypergraph rule `tnHyperGenInv`),
  **`GeneralTNGenInvIdentifies`**, **`GeneralTNGenInvDerivable.sound`**, **`GeneralTNGenInvIdentifies.sound`**.

### Part 3: Full Subsumption of ALL 11 Levels (`Levels 1–11 ⊆ GeneralTNGenInv`)
- Formally proves **`TNGenInvL11Derivable.toGeneralTNGenInv`** (plus transitively `L7..L10 → GeneralTNGenInv`)
  by compiling EVERY higher-level ADMG rule (`tnGenMCT`, `tnCyclicTNGenInv`, `tnMultiSplitLFS`,
  `tnDynBlockOpSwap`, `tnTwoSidedOpSwap`, `tnTwoSidedForkOpSwap`) directly into the SINGLE
  arbitrary-topology hypergraph constructor `tnHyperGenInv`!

### Part 4: Level-12 3-Anchor, 2-Layer Double-Generalized-Inverse Cascade Witness (`G11_L12_3Anchor`)
- Purely Markovian 11-node **`G11_L12_3Anchor`** (`K = {0,1,2}`, Layer-1 wires `B₀..B₂ = {3,4,5}`,
  Middle Anchor `M = {6,7}`, Layer-2 wires `C₀,C₁ = {8,9}`, Sink `E = {10}`) and confounded ADMG
  **`G11_L12_3Anchor_conf`** (with bidirected clique on `K` AND confounder `6 ↔ 7` inside Middle Anchor `M`!)
  with ONLY **5 partial-scope premises `𝒟12`**.
- **`l12_3anchor_genInvTNEq`**: Explicit 10-step syntactic derivation inside pure `GenInvTNEq` using
  **TWO simultaneous cross-model generalized inverses** (`B₀₂ G_{B₀₁} B₀₂` on Layer 1 AND
  `C₀₂ G_{C₀₁} C₀₂` on Layer 2)!
- **`g11_l12_3anchor_GeneralTNGenInvIdentifies`**, **`g11_l12_3anchor_PGIdentifiable`**,
  **`g11_l12_3anchor_conf_GeneralTNGenInvIdentifies`**, **`g11_l12_3anchor_conf_PGIdentifiable`**.
-/

open scoped BigOperators Classical Matrix

namespace Causality
namespace TCGeneralTNGenInv

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness TCGenMCT TCPlus
open TCSwapProj TCFactorSwapProj TCMultiSplitSwap TCFourierObstruction
open TCGroupGaugeObstruction TCDiamondFrontier TCCyclicLRProj
open TCTNGenInv TCTNGenInvL8 TCTNGenInvL9 TCTNGenInvL10 TCTNGenInvL11

set_option linter.unusedSectionVars false

/-! ### Part 1: Abstract Arbitrary-Topology Hypergraph Tensor Networks & 3-Axiom `GenInvTN` Calculus -/

section HypergraphTNCore

/-- Assignment to a finite subset of hypergraph legs `S : Finset L`. -/
abbrev LegAssign {L : Type} (Dom : L → Type) (S : Finset L) : Type :=
  ∀ l : S, Dom l.val

/-- Real-valued tensor on open hypergraph legs `S : Finset L`. -/
abbrev HNTensor {L : Type} (Dom : L → Type) (S : Finset L) : Type :=
  LegAssign Dom S → ℝ

/-- Empty leg assignment on `∅ : Finset L`. -/
def emptyLegAssign {L : Type} {Dom : L → Type} : LegAssign Dom (∅ : Finset L) :=
  fun l => False.elim (Finset.notMem_empty l.val l.2)

/-- Restrict a leg assignment along `S₁ ⊆ S₂`. -/
def restrictLeg {L : Type} {Dom : L → Type} {S₁ S₂ : Finset L} (h : S₁ ⊆ S₂)
    (x : LegAssign Dom S₂) : LegAssign Dom S₁ :=
  fun l => x ⟨l.val, h l.2⟩

/-- Transport a leg assignment along `S₁ = S₂`. -/
def castLeg {L : Type} {Dom : L → Type} {S₁ S₂ : Finset L} (h : S₁ = S₂)
    (x : LegAssign Dom S₁) : LegAssign Dom S₂ :=
  fun l => x ⟨l.val, h ▸ l.2⟩

@[simp] lemma castLeg_rfl {L : Type} {Dom : L → Type} {S : Finset L} (x : LegAssign Dom S) :
    castLeg rfl x = x := rfl

lemma castLeg_castLeg {L : Type} {Dom : L → Type} {S₁ S₂ S₃ : Finset L}
    (h₁ : S₁ = S₂) (h₂ : S₂ = S₃) (x : LegAssign Dom S₁) :
    castLeg h₂ (castLeg h₁ x) = castLeg (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

/-- Merge two leg assignments on `S₁` and `S₂` into `S₁ ∪ S₂` (left-biased on overlap). -/
noncomputable def mergeLeg {L : Type} [DecidableEq L] {Dom : L → Type} {S₁ S₂ : Finset L}
    (x₁ : LegAssign Dom S₁) (x₂ : LegAssign Dom S₂) : LegAssign Dom (S₁ ∪ S₂) :=
  fun l =>
    if h : l.val ∈ S₁ then x₁ ⟨l.val, h⟩
    else x₂ ⟨l.val, (Finset.mem_union.mp l.2).resolve_left h⟩

@[simp] lemma mergeLeg_left {L : Type} [DecidableEq L] {Dom : L → Type} {S₁ S₂ : Finset L}
    (x₁ : LegAssign Dom S₁) (x₂ : LegAssign Dom S₂) {v : L} (hv : v ∈ S₁) :
    mergeLeg x₁ x₂ ⟨v, Finset.mem_union_left S₂ hv⟩ = x₁ ⟨v, hv⟩ := by
  simp [mergeLeg, hv]

lemma mergeLeg_right_of_disj {L : Type} [DecidableEq L] {Dom : L → Type} {S₁ S₂ : Finset L}
    (hdisj : Disjoint S₁ S₂) (x₁ : LegAssign Dom S₁) (x₂ : LegAssign Dom S₂)
    {v : L} (hv : v ∈ S₂) :
    mergeLeg x₁ x₂ ⟨v, Finset.mem_union_right S₁ hv⟩ = x₂ ⟨v, hv⟩ := by
  have hnot : v ∉ S₁ := Finset.disjoint_right.mp hdisj hv
  simp [mergeLeg, hnot]

lemma restrictLeg_mergeLeg_left {L : Type} [DecidableEq L] {Dom : L → Type} {S₁ S₂ : Finset L}
    (x₁ : LegAssign Dom S₁) (x₂ : LegAssign Dom S₂) :
    restrictLeg Finset.subset_union_left (mergeLeg x₁ x₂) = x₁ := by
  funext l; simp [restrictLeg, mergeLeg, l.2]

lemma restrictLeg_mergeLeg_right {L : Type} [DecidableEq L] {Dom : L → Type} {S₁ S₂ : Finset L}
    (hdisj : Disjoint S₁ S₂) (x₁ : LegAssign Dom S₁) (x₂ : LegAssign Dom S₂) :
    restrictLeg Finset.subset_union_right (mergeLeg x₁ x₂) = x₂ := by
  funext l; exact mergeLeg_right_of_disj hdisj x₁ x₂ l.2

lemma mergeLeg_restrictLeg {L : Type} [DecidableEq L] {Dom : L → Type} {S₁ S₂ : Finset L}
    (x : LegAssign Dom (S₁ ∪ S₂)) :
    mergeLeg (restrictLeg Finset.subset_union_left x) (restrictLeg Finset.subset_union_right x) = x := by
  funext l; dsimp only [mergeLeg, restrictLeg]
  by_cases h : l.val ∈ S₁ <;> simp [h]

/-- Equivalence splitting `LegAssign Dom (S₁ ∪ S₂)` across disjoint `S₁, S₂`. -/
noncomputable def splitLeg {L : Type} [DecidableEq L] {Dom : L → Type} {S₁ S₂ : Finset L}
    (hdisj : Disjoint S₁ S₂) :
    LegAssign Dom (S₁ ∪ S₂) ≃ LegAssign Dom S₁ × LegAssign Dom S₂ where
  toFun x := (restrictLeg Finset.subset_union_left x, restrictLeg Finset.subset_union_right x)
  invFun p := mergeLeg p.1 p.2
  left_inv x := mergeLeg_restrictLeg x
  right_inv p := Prod.ext (restrictLeg_mergeLeg_left p.1 p.2) (restrictLeg_mergeLeg_right hdisj p.1 p.2)

/-- Equivalence transporting `LegAssign` across `S₁ = S₂`. -/
def equivLeg {L : Type} {Dom : L → Type} {S₁ S₂ : Finset L} (h : S₁ = S₂) :
    LegAssign Dom S₁ ≃ LegAssign Dom S₂ where
  toFun := castLeg h
  invFun := castLeg h.symm
  left_inv x := by subst h; rfl
  right_inv y := by subst h; rfl

/-- View a tensor on disjoint `R ∪ C` as a real matrix `LegAssign Dom R × LegAssign Dom C → ℝ`. -/
noncomputable def tnToMatrix {L : Type} [DecidableEq L] {Dom : L → Type} {R C : Finset L}
    (_hRC : Disjoint R C) (M : HNTensor Dom (R ∪ C)) :
    Matrix (LegAssign Dom R) (LegAssign Dom C) ℝ :=
  Matrix.of fun r c => M (mergeLeg r c)

/-- View a real matrix `LegAssign Dom R × LegAssign Dom C → ℝ` as a tensor on disjoint `R ∪ C`. -/
noncomputable def tnFromMatrix {L : Type} [DecidableEq L] {Dom : L → Type} {R C : Finset L}
    (_hRC : Disjoint R C) (M : Matrix (LegAssign Dom R) (LegAssign Dom C) ℝ) :
    HNTensor Dom (R ∪ C) :=
  fun x => M (restrictLeg Finset.subset_union_left x) (restrictLeg Finset.subset_union_right x)

lemma tnFromMatrix_tnToMatrix {L : Type} [DecidableEq L] {Dom : L → Type} {R C : Finset L}
    (hRC : Disjoint R C) (M : HNTensor Dom (R ∪ C)) :
    tnFromMatrix hRC (tnToMatrix hRC M) = M := by
  funext x; simp [tnFromMatrix, tnToMatrix, mergeLeg_restrictLeg]

lemma tnToMatrix_tnFromMatrix {L : Type} [DecidableEq L] {Dom : L → Type} {R C : Finset L}
    (hRC : Disjoint R C) (M : Matrix (LegAssign Dom R) (LegAssign Dom C) ℝ) :
    tnToMatrix hRC (tnFromMatrix hRC M) = M := by
  ext r c; simp [tnFromMatrix, tnToMatrix, restrictLeg_mergeLeg_left, restrictLeg_mergeLeg_right hRC]

/-- Sub-network contraction on an arbitrary finite hypergraph `(E, L, inc)`:
contracts all factor blocks `e ∈ A` while leaving open legs `O : Finset L` fixed and summing out
all remaining incident legs `(A.biUnion inc) \ O`. -/
noncomputable def evalSubTN {E L : Type} [DecidableEq L] {Dom : L → Type}
    [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, HNTensor Dom (inc e))
    (A : Finset E) (O : Finset L) : HNTensor Dom O :=
  fun x =>
    ∑ w : LegAssign Dom ((A.biUnion inc) \ O),
      ∏ e : A, T e.val (fun l =>
        if h : l.val ∈ O then x ⟨l.val, h⟩
        else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)

/-- Full hypergraph tensor-network contraction (`A = Finset.univ`). -/
noncomputable def evalFullTN {E L : Type} [Fintype E] [DecidableEq L] {Dom : L → Type}
    [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, HNTensor Dom (inc e)) (O : Finset L) : HNTensor Dom O :=
  evalSubTN inc T Finset.univ O

/-- Universal unconstrained signed-tensor entailment on an arbitrary finite hypergraph `(E, L, inc)`
with premise sub-network family `Prem : Finset (Finset E × Finset L)`. -/
def HyperTNEntails {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L)) : Prop :=
  ∀ (Dom : L → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₁ T₂ : ∀ e : E, HNTensor Dom (inc e)),
    (∀ p ∈ Prem, evalSubTN inc T₁ p.1 p.2 = evalSubTN inc T₂ p.1 p.2) →
    evalFullTN inc T₁ ∅ = evalFullTN inc T₂ ∅

/-! #### Syntactic Arbitrary-Topology Tensor-Network Expression Algebra (`TNExpr`) -/

/-- Arbitrary-topology tensor-network expression over hypergraph `(E, L, inc)` and two candidate
models `m : Bool` (`false = T₁`, `true = T₂`), indexed by its exact open leg set `S : Finset L`.
Supports arbitrary hypergraph products (`mul`), arbitrary leg contractions (`sumOut`), AND
arbitrary-cut generalized-inverse sandwiches (`genInvContr`: `e₁ * G_body * e₂`) across ANY
disjoint bipartition `(R, C)` of ANY sub-network `body`! -/
inductive TNExpr {E L : Type} [DecidableEq L] (inc : E → Finset L) : Finset L → Type where
  | factor (e : E) (m : Bool) : TNExpr inc (inc e)
  | one : TNExpr inc ∅
  | cast {S₁ S₂ : Finset L} (h : S₁ = S₂) (e : TNExpr inc S₁) : TNExpr inc S₂
  | mul {S₁ S₂ : Finset L} (e₁ : TNExpr inc S₁) (e₂ : TNExpr inc S₂) : TNExpr inc (S₁ ∪ S₂)
  | sumOut {S : Finset L} (W : Finset L) (e : TNExpr inc S) : TNExpr inc (S \ W)
  | genInvContr {S₁ S₂ R C : Finset L}
      (hRC : Disjoint R C) (hS₁C : Disjoint S₁ C) (hRS₂ : Disjoint R S₂) (h12 : Disjoint S₁ S₂)
      (e₁ : TNExpr inc (S₁ ∪ C)) (body : TNExpr inc (R ∪ C)) (e₂ : TNExpr inc (R ∪ S₂)) :
      TNExpr inc (S₁ ∪ S₂)

/-- Canonical semantics `evalExpr T₁ T₂ e : HNTensor Dom S` of any `TNExpr inc S`, using
`exists_generalized_inverse` deterministically on every `genInvContr` cut (ZERO positivity,
ZERO rank, ZERO SVD assumptions!). -/
noncomputable def evalExpr {E L : Type} [DecidableEq L] {Dom : L → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {inc : E → Finset L}
    (T₁ T₂ : ∀ e : E, HNTensor Dom (inc e)) :
    ∀ {S : Finset L}, TNExpr inc S → HNTensor Dom S
  | _, .factor e m => if m then T₂ e else T₁ e
  | _, .one => fun _ => 1
  | _, .cast h e => fun x => evalExpr T₁ T₂ e (castLeg h.symm x)
  | _, .mul e₁ e₂ => fun x =>
      evalExpr T₁ T₂ e₁ (restrictLeg Finset.subset_union_left x) *
      evalExpr T₁ T₂ e₂ (restrictLeg Finset.subset_union_right x)
  | _, .sumOut (S := S) W e => fun x =>
      ∑ w : LegAssign Dom (S ∩ W),
        evalExpr T₁ T₂ e (fun l =>
          if h : l.val ∈ W then w ⟨l.val, Finset.mem_inter.mpr ⟨l.2, h⟩⟩
          else x ⟨l.val, Finset.mem_sdiff.mpr ⟨l.2, h⟩⟩)
  | _, .genInvContr (R := R) (C := C) hRC _ _ _ e₁ body e₂ => fun x =>
      let G := Classical.choose (exists_generalized_inverse (tnToMatrix hRC (evalExpr T₁ T₂ body)))
      let x₁ := restrictLeg Finset.subset_union_left x
      let x₂ := restrictLeg Finset.subset_union_right x
      ∑ c : LegAssign Dom C, ∑ r : LegAssign Dom R,
        evalExpr T₁ T₂ e₁ (mergeLeg x₁ c) * G c r * evalExpr T₁ T₂ e₂ (mergeLeg r x₂)

/-- Build the product expression of a list of factor blocks `l : List E` from model `m : Bool`. -/
def listProdExpr {E L : Type} [DecidableEq E] [DecidableEq L] (inc : E → Finset L) (m : Bool) :
    (l : List E) → TNExpr inc (l.toFinset.biUnion inc)
  | [] => .cast (by simp) .one
  | e :: es =>
      .cast (by ext v; simp [Finset.mem_biUnion]) (.mul (.factor e m) (listProdExpr inc m es))

/-- Product expression over a `Finset E` of factor blocks from model `m : Bool`. -/
noncomputable def finsetProdExpr {E L : Type} [DecidableEq E] [DecidableEq L] (inc : E → Finset L)
    (A : Finset E) (m : Bool) : TNExpr inc (A.biUnion inc) :=
  .cast (by rw [Finset.toList_toFinset]) (listProdExpr inc m A.toList)

/-- Syntactic sub-network contraction expression for premise `(A, O)` (when `O ⊆ A.biUnion inc`). -/
noncomputable def subExpr {E L : Type} [DecidableEq E] [DecidableEq L] (inc : E → Finset L)
    (A : Finset E) (O : Finset L) (hO : O ⊆ A.biUnion inc) (m : Bool) : TNExpr inc O :=
  .cast (Finset.sdiff_sdiff_eq_self hO) (.sumOut ((A.biUnion inc) \ O) (finsetProdExpr inc A m))

/-- Syntactic full scalar contraction expression for `A = Finset.univ`, `O = ∅`. -/
noncomputable def fullExpr {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L] (inc : E → Finset L)
    (m : Bool) : TNExpr inc ∅ :=
  subExpr inc Finset.univ ∅ (Finset.empty_subset _) m

private lemma evalExpr_listProdExpr {E L : Type} [DecidableEq E] [DecidableEq L] {Dom : L → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (inc : E → Finset L) (T₁ T₂ : ∀ e : E, HNTensor Dom (inc e)) (m : Bool)
    (l : List E) (hnodup : l.Nodup) (x : LegAssign Dom (l.toFinset.biUnion inc)) :
    evalExpr T₁ T₂ (listProdExpr inc m l) x =
      ∏ e : l.toFinset, (if m then T₂ e.val else T₁ e.val)
        (restrictLeg (Finset.subset_biUnion_of_mem inc e.2) x) := by
  induction l with
  | nil =>
    simp only [listProdExpr, evalExpr]
    exact (Finset.prod_eq_one fun e _ => False.elim (by simpa using e.2)).symm
  | cons a tl ih =>
    rw [List.nodup_cons] at hnodup
    have ha_not : a ∉ tl.toFinset := by simpa using hnodup.1
    dsimp only [listProdExpr, evalExpr]
    rw [ih hnodup.2]
    have hto : (a :: tl).toFinset = insert a tl.toFinset := by ext e; simp
    let eOpt : Option ↥tl.toFinset ≃ ↥(a :: tl).toFinset :=
      { toFun := fun o => match o with
          | none => ⟨a, List.mem_toFinset.mpr (List.mem_cons_self ..)⟩
          | some x => ⟨x.val, List.mem_toFinset.mpr (List.mem_cons_of_mem a (List.mem_toFinset.mp x.2))⟩
        invFun := fun y =>
          if h : y.val = a then none
          else some ⟨y.val, List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp y.2)).resolve_left h)⟩
        left_inv := fun o => by
          cases o with
          | none => simp
          | some x =>
            have hne : x.val ≠ a := fun h => ha_not (h ▸ x.2)
            simp [hne]
        right_inv := fun y => by
          by_cases h : y.val = a
          · simp [h]; exact Subtype.ext h.symm
          · simp [h] }
    rw [← Equiv.prod_comp eOpt, Fintype.prod_option]
    rfl

lemma evalExpr_finsetProdExpr {E L : Type} [DecidableEq E] [DecidableEq L] {Dom : L → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (inc : E → Finset L) (T₁ T₂ : ∀ e : E, HNTensor Dom (inc e)) (A : Finset E) (m : Bool)
    (x : LegAssign Dom (A.biUnion inc)) :
    evalExpr T₁ T₂ (finsetProdExpr inc A m) x =
      ∏ e : A, (if m then T₂ e.val else T₁ e.val)
        (restrictLeg (Finset.subset_biUnion_of_mem inc e.2) x) := by
  unfold finsetProdExpr
  dsimp only [evalExpr]
  rw [evalExpr_listProdExpr inc T₁ T₂ m A.toList (Finset.nodup_toList A)]
  have hmem : ∀ e, e ∈ A.toList.toFinset ↔ e ∈ A := fun e => by simp
  refine Finset.prod_bij (fun e _ => ⟨e.val, (hmem e.val).mp e.2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun e₁ _ e₂ _ h => Subtype.ext (Subtype.mk.inj h))
    (fun e _ => ⟨⟨e.val, (hmem e.val).mpr e.2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
    (fun e _ => rfl)

lemma evalExpr_subExpr {E L : Type} [DecidableEq E] [DecidableEq L] {Dom : L → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (inc : E → Finset L) (T₁ T₂ : ∀ e : E, HNTensor Dom (inc e))
    (A : Finset E) (O : Finset L) (hO : O ⊆ A.biUnion inc) (m : Bool) :
    evalExpr T₁ T₂ (subExpr inc A O hO m) = evalSubTN inc (if m then T₂ else T₁) A O := by
  funext x
  unfold subExpr evalSubTN
  dsimp only [evalExpr]
  have hInter : A.biUnion inc ∩ (A.biUnion inc \ O) = A.biUnion inc \ O :=
    Finset.inter_eq_right.mpr Finset.sdiff_subset
  rw [← Equiv.sum_comp (equivLeg (Dom := Dom) hInter).symm]
  apply Finset.sum_congr rfl; intro w _
  rw [evalExpr_finsetProdExpr]
  apply Finset.prod_congr rfl; intro e _
  have hT : (if m then T₂ e.val else T₁ e.val) = (if m then T₂ else T₁) e.val := by cases m <;> rfl
  rw [hT]; apply congrArg ((if m then T₂ else T₁) e.val); funext l
  dsimp only [restrictLeg, castLeg, equivLeg]
  have hlU : l.val ∈ A.biUnion inc := Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩
  by_cases hlO : l.val ∈ O
  · have hlNot : l.val ∉ A.biUnion inc \ O := fun h => (Finset.mem_sdiff.mp h).2 hlO
    simp [hlO, hlNot]
  · have hlIn : l.val ∈ A.biUnion inc \ O := Finset.mem_sdiff.mpr ⟨hlU, hlO⟩
    simp [hlO, hlIn, castLeg]

lemma evalExpr_fullExpr {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L] {Dom : L → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (inc : E → Finset L) (T₁ T₂ : ∀ e : E, HNTensor Dom (inc e)) (m : Bool) :
    evalExpr T₁ T₂ (fullExpr inc m) = evalFullTN inc (if m then T₂ else T₁) ∅ :=
  evalExpr_subExpr inc T₁ T₂ Finset.univ ∅ (Finset.empty_subset _) m

/-! #### The Pure 3-Axiom Equational Tensor-Network Generalized-Inverse Calculus (`GenInvTNEq`) -/

private lemma finset_sdiff_sdiff {α : Type} [DecidableEq α] (s t u : Finset α) :
    (s \ t) \ u = s \ (t ∪ u) := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto

/-- **Pure 3-Axiom Arbitrary-Topology Tensor-Network Generalized-Inverse Equational Calculus (`GenInvTNEq`):**
Every rule is unconditionally sound over ALL finite leg domains `Dom : L → Type` and ALL unconstrained
signed real factor tensors `T₁, T₂` (ZERO positivity, ZERO rank, ZERO SVD assumptions!):
- **Axiom 1 (`premiseSwap`):** Substitute `evalSubTN T₁ A O = evalSubTN T₂ A O` for any `(A, O) ∈ Prem`.
- **Axiom 2 (`genInv_self`, `genInv_mul_left/right`, `genInv_sumOut_left/right`):**
  Insert/eliminate generalized inverses `M * G * M = M` across ANY disjoint leg bipartition `(R, C)`
  of ANY sub-network `body`, and associate/commute external factors and contractions across the cut!
- Plus standard equational congruence, `mul` associativity/commutativity/unit, and Fubini (`sumOut`). -/
inductive GenInvTNEq {E L : Type} [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L)) :
    ∀ {S : Finset L}, TNExpr inc S → TNExpr inc S → Prop where
  | refl {S : Finset L} (e : TNExpr inc S) : GenInvTNEq inc Prem e e
  | symm {S : Finset L} {e₁ e₂ : TNExpr inc S} :
      GenInvTNEq inc Prem e₁ e₂ → GenInvTNEq inc Prem e₂ e₁
  | trans {S : Finset L} {e₁ e₂ e₃ : TNExpr inc S} :
      GenInvTNEq inc Prem e₁ e₂ → GenInvTNEq inc Prem e₂ e₃ → GenInvTNEq inc Prem e₁ e₃
  | cast_congr {S₁ S₂ : Finset L} (h : S₁ = S₂) {e₁ e₂ : TNExpr inc S₁} :
      GenInvTNEq inc Prem e₁ e₂ → GenInvTNEq inc Prem (.cast h e₁) (.cast h e₂)
  | cast_rfl {S : Finset L} (e : TNExpr inc S) :
      GenInvTNEq inc Prem (.cast rfl e) e
  | cast_cast {S₁ S₂ S₃ : Finset L} (h₁ : S₁ = S₂) (h₂ : S₂ = S₃) (e : TNExpr inc S₁) :
      GenInvTNEq inc Prem (.cast h₂ (.cast h₁ e)) (.cast (h₁.trans h₂) e)
  | mul_congr {S₁ S₂ : Finset L} {a₁ a₂ : TNExpr inc S₁} {b₁ b₂ : TNExpr inc S₂} :
      GenInvTNEq inc Prem a₁ a₂ → GenInvTNEq inc Prem b₁ b₂ →
      GenInvTNEq inc Prem (.mul a₁ b₁) (.mul a₂ b₂)
  | sumOut_congr {S : Finset L} (W : Finset L) {e₁ e₂ : TNExpr inc S} :
      GenInvTNEq inc Prem e₁ e₂ → GenInvTNEq inc Prem (.sumOut W e₁) (.sumOut W e₂)
  | genInv_congr {S₁ S₂ R C : Finset L}
      (hRC : Disjoint R C) (hS₁C : Disjoint S₁ C) (hRS₂ : Disjoint R S₂) (h12 : Disjoint S₁ S₂)
      {a₁ a₂ : TNExpr inc (S₁ ∪ C)} {b₁ b₂ : TNExpr inc (R ∪ C)} {c₁ c₂ : TNExpr inc (R ∪ S₂)} :
      GenInvTNEq inc Prem a₁ a₂ → GenInvTNEq inc Prem b₁ b₂ → GenInvTNEq inc Prem c₁ c₂ →
      GenInvTNEq inc Prem (.genInvContr hRC hS₁C hRS₂ h12 a₁ b₁ c₁)
                        (.genInvContr hRC hS₁C hRS₂ h12 a₂ b₂ c₂)
  -- Commutative monoid + Fubini structural laws
  | mul_comm {S₁ S₂ : Finset L} (a : TNExpr inc S₁) (b : TNExpr inc S₂) :
      GenInvTNEq inc Prem (.mul a b) (.cast (Finset.union_comm S₂ S₁) (.mul b a))
  | mul_assoc {S₁ S₂ S₃ : Finset L} (a : TNExpr inc S₁) (b : TNExpr inc S₂) (c : TNExpr inc S₃) :
      GenInvTNEq inc Prem (.mul (.mul a b) c) (.cast (Finset.union_assoc S₁ S₂ S₃).symm (.mul a (.mul b c)))
  | mul_one {S : Finset L} (a : TNExpr inc S) :
      GenInvTNEq inc Prem (.mul a .one) (.cast (Finset.union_empty S).symm a)
  | sumOut_empty {S : Finset L} (e : TNExpr inc S) :
      GenInvTNEq inc Prem (.sumOut ∅ e) (.cast (Finset.sdiff_empty (s := S)).symm e)
  | sumOut_sumOut {S : Finset L} (W₁ W₂ : Finset L) (e : TNExpr inc S) :
      GenInvTNEq inc Prem (.sumOut W₂ (.sumOut W₁ e))
        (.cast (finset_sdiff_sdiff S W₁ W₂).symm (.sumOut (W₁ ∪ W₂) e))
  | sumOut_mul_pull_left {S₁ S₂ : Finset L} (W : Finset L) (hdisj : Disjoint S₁ W)
      (a : TNExpr inc S₁) (b : TNExpr inc S₂) :
      GenInvTNEq inc Prem (.sumOut W (.mul a b))
        (.cast (by
          ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro (h1 | ⟨h2, hW⟩)
            · exact ⟨Or.inl h1, Finset.disjoint_left.mp hdisj h1⟩
            · exact ⟨Or.inr h2, hW⟩
          · rintro ⟨h1 | h2, hW⟩
            · exact Or.inl h1
            · exact Or.inr ⟨h2, hW⟩) (.mul a (.sumOut W b)))
  | sumOut_cast {S₁ S₂ : Finset L} (h : S₁ = S₂) (W : Finset L) (e : TNExpr inc S₁) :
      GenInvTNEq inc Prem (.sumOut W (.cast h e)) (.cast (by rw [h]) (.sumOut W e))
  | mul_cast_left {S₁ S₁' S₂ : Finset L} (h : S₁ = S₁') (a : TNExpr inc S₁) (b : TNExpr inc S₂) :
      GenInvTNEq inc Prem (.mul (.cast h a) b) (.cast (by rw [h]) (.mul a b))
  | mul_cast_right {S₁ S₂ S₂' : Finset L} (h : S₂ = S₂') (a : TNExpr inc S₁) (b : TNExpr inc S₂) :
      GenInvTNEq inc Prem (.mul a (.cast h b)) (.cast (by rw [h]) (.mul a b))
  -- AXIOM 1: Premise Sub-Network Swap
  | premiseSwap {A : Finset E} {O : Finset L} (hP : (A, O) ∈ Prem) (hO : O ⊆ A.biUnion inc) :
      GenInvTNEq inc Prem (subExpr inc A O hO false) (subExpr inc A O hO true)
  -- AXIOM 2: Arbitrary-Cut Generalized-Inverse Insertion/Elimination (`M * G * M = M`) & Pull-Through
  | genInv_self {R C : Finset L} (hRC : Disjoint R C) (body : TNExpr inc (R ∪ C)) :
      GenInvTNEq inc Prem (.genInvContr hRC hRC hRC hRC body body body) body
  | genInv_mul_left {U S₁ S₂ R C : Finset L}
      (hRC : Disjoint R C) (hS₁C : Disjoint S₁ C) (hRS₂ : Disjoint R S₂) (h12 : Disjoint S₁ S₂)
      (hUC : Disjoint U C) (hUS₂ : Disjoint U S₂)
      (u : TNExpr inc U) (e₁ : TNExpr inc (S₁ ∪ C)) (body : TNExpr inc (R ∪ C)) (e₂ : TNExpr inc (R ∪ S₂)) :
      GenInvTNEq inc Prem
        (.mul u (.genInvContr hRC hS₁C hRS₂ h12 e₁ body e₂))
        (.cast (Finset.union_assoc U S₁ S₂)
          (.genInvContr hRC (Finset.disjoint_union_left.mpr ⟨hUC, hS₁C⟩) hRS₂
            (Finset.disjoint_union_left.mpr ⟨hUS₂, h12⟩)
            (.cast (Finset.union_assoc U S₁ C).symm (.mul u e₁)) body e₂))
  | genInv_mul_right {S₁ S₂ V R C : Finset L}
      (hRC : Disjoint R C) (hS₁C : Disjoint S₁ C) (hRS₂ : Disjoint R S₂) (h12 : Disjoint S₁ S₂)
      (hRV : Disjoint R V) (hS₁V : Disjoint S₁ V)
      (e₁ : TNExpr inc (S₁ ∪ C)) (body : TNExpr inc (R ∪ C)) (e₂ : TNExpr inc (R ∪ S₂)) (v : TNExpr inc V) :
      GenInvTNEq inc Prem
        (.mul (.genInvContr hRC hS₁C hRS₂ h12 e₁ body e₂) v)
        (.cast (Finset.union_assoc S₁ S₂ V).symm
          (.genInvContr hRC hS₁C (Finset.disjoint_union_right.mpr ⟨hRS₂, hRV⟩)
            (Finset.disjoint_union_right.mpr ⟨h12, hS₁V⟩)
            e₁ body (.cast (Finset.union_assoc R S₂ V) (.mul e₂ v))))
  | genInv_sumOut_left {S₁ S₂ R C : Finset L}
      (hRC : Disjoint R C) (hS₁C : Disjoint S₁ C) (hRS₂ : Disjoint R S₂) (h12 : Disjoint S₁ S₂)
      (W : Finset L) (hWC : Disjoint W C) (hWS₂ : Disjoint W S₂)
      (e₁ : TNExpr inc (S₁ ∪ C)) (body : TNExpr inc (R ∪ C)) (e₂ : TNExpr inc (R ∪ S₂)) :
      GenInvTNEq inc Prem
        (.sumOut W (.genInvContr hRC hS₁C hRS₂ h12 e₁ body e₂))
        (.cast (by
          ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro (⟨h1, hW⟩ | h2)
            · exact ⟨Or.inl h1, hW⟩
            · exact ⟨Or.inr h2, Finset.disjoint_right.mp hWS₂ h2⟩
          · rintro ⟨h1 | h2, hW⟩
            · exact Or.inl ⟨h1, hW⟩
            · exact Or.inr h2)
          (.genInvContr hRC (Finset.disjoint_of_subset_left Finset.sdiff_subset hS₁C) hRS₂
            (Finset.disjoint_of_subset_left Finset.sdiff_subset h12)
            (.cast (by
              ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
              constructor
              · rintro ⟨h1 | h2, hW⟩
                · exact Or.inl ⟨h1, hW⟩
                · exact Or.inr h2
              · rintro (⟨h1, hW⟩ | h2)
                · exact ⟨Or.inl h1, hW⟩
                · exact ⟨Or.inr h2, Finset.disjoint_right.mp hWC h2⟩) (.sumOut W e₁))
            body e₂))
  | genInv_sumOut_right {S₁ S₂ R C : Finset L}
      (hRC : Disjoint R C) (hS₁C : Disjoint S₁ C) (hRS₂ : Disjoint R S₂) (h12 : Disjoint S₁ S₂)
      (W : Finset L) (hWR : Disjoint W R) (hWS₁ : Disjoint W S₁)
      (e₁ : TNExpr inc (S₁ ∪ C)) (body : TNExpr inc (R ∪ C)) (e₂ : TNExpr inc (R ∪ S₂)) :
      GenInvTNEq inc Prem
        (.sumOut W (.genInvContr hRC hS₁C hRS₂ h12 e₁ body e₂))
        (.cast (by
          ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro (h1 | ⟨h2, hW⟩)
            · exact ⟨Or.inl h1, Finset.disjoint_right.mp hWS₁ h1⟩
            · exact ⟨Or.inr h2, hW⟩
          · rintro ⟨h1 | h2, hW⟩
            · exact Or.inl h1
            · exact Or.inr ⟨h2, hW⟩)
          (.genInvContr hRC hS₁C (Finset.disjoint_of_subset_right Finset.sdiff_subset hRS₂)
            (Finset.disjoint_of_subset_right Finset.sdiff_subset h12)
            e₁ body
            (.cast (by
              ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
              constructor
              · rintro ⟨h1 | h2, hW⟩
                · exact Or.inl h1
                · exact Or.inr ⟨h2, hW⟩
              · rintro (h1 | ⟨h2, hW⟩)
                · exact ⟨Or.inl h1, Finset.disjoint_right.mp hWR h1⟩
                · exact ⟨Or.inr h2, hW⟩) (.sumOut W e₂))))

/-- **HEADLINE THEOREM 1 — Unconditional Soundness of `GenInvTNEq` (`GenInvTNEq.sound`):**
Every derivation in the pure 3-axiom equational calculus holds over ALL finite leg domains
`Dom : L → Type` and ALL unconstrained signed real tensors `T₁, T₂` (ZERO positivity, ZERO rank!). -/
theorem GenInvTNEq.sound {E L : Type} [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {T₁ T₂ : ∀ e : E, HNTensor Dom (inc e)}
    (hPrem : ∀ p ∈ Prem, evalSubTN inc T₁ p.1 p.2 = evalSubTN inc T₂ p.1 p.2)
    {S : Finset L} {e₁ e₂ : TNExpr inc S}
    (h : GenInvTNEq inc Prem e₁ e₂) :
    evalExpr T₁ T₂ e₁ = evalExpr T₁ T₂ e₂ := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cast_congr h _ ih => funext x; dsimp only [evalExpr]; rw [ih]
  | cast_rfl _ => funext x; rfl
  | cast_cast h₁ h₂ e => funext x; dsimp only [evalExpr]; rw [castLeg_castLeg]
  | mul_congr _ _ ih₁ ih₂ => funext x; dsimp only [evalExpr]; rw [ih₁, ih₂]
  | sumOut_congr W _ ih => funext x; dsimp only [evalExpr]; simp_rw [ih]
  | genInv_congr hRC hS₁C hRS₂ h12 _ _ _ ih₁ ih₂ ih₃ =>
    funext x; dsimp only [evalExpr]
    have hG : ∀ (f₁ f₂ : HNTensor Dom _)
        (p₁ : ∃ G, tnToMatrix hRC f₁ * G * tnToMatrix hRC f₁ = tnToMatrix hRC f₁)
        (p₂ : ∃ G, tnToMatrix hRC f₂ * G * tnToMatrix hRC f₂ = tnToMatrix hRC f₂),
        f₁ = f₂ → Classical.choose p₁ = Classical.choose p₂ := by
      intro f₁ f₂ p₁ p₂ h; subst h; rfl
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro r _
    rw [ih₁, ih₃, hG _ _ _ _ ih₂]
  | mul_comm a b =>
    funext x; dsimp only [evalExpr]; rw [_root_.mul_comm]; congr 1
  | mul_assoc a b c =>
    funext x; dsimp only [evalExpr]; rw [_root_.mul_assoc]; congr 1
  | mul_one a =>
    funext x; dsimp only [evalExpr]; rw [_root_.mul_one]; congr 1
  | @sumOut_empty S e =>
    funext x; dsimp only [evalExpr]
    have hE : S ∩ (∅ : Finset L) = ∅ := Finset.inter_empty S
    rw [← Equiv.sum_comp (equivLeg (Dom := Dom) hE).symm]
    have huniq : (Finset.univ : Finset (LegAssign Dom ∅)) = {emptyLegAssign} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext l; exact False.elim (Finset.notMem_empty l.val l.2)
    rw [huniq, Finset.sum_singleton]; apply congrArg (evalExpr T₁ T₂ e); funext l; simp [castLeg]
  | @sumOut_sumOut S W₁ W₂ e =>
    funext x; dsimp only [evalExpr]
    have hdisj : Disjoint ((S \ W₁) ∩ W₂) (S ∩ W₁) :=
      Finset.disjoint_left.mpr fun v hv1 hv2 => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv1).1).2 (Finset.mem_inter.mp hv2).2
    have hU : ((S \ W₁) ∩ W₂) ∪ (S ∩ W₁) = S ∩ (W₁ ∪ W₂) := by
      ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (splitLeg hdisj),
      ← Equiv.sum_comp (equivLeg (Dom := Dom) hU).symm]
    apply Finset.sum_congr rfl; intro w _
    congr 1; funext l
    dsimp only [splitLeg, equivLeg, castLeg, restrictLeg]
    by_cases h1 : l.val ∈ W₁
    · have h12 : l.val ∈ W₁ ∪ W₂ := Finset.mem_union_left W₂ h1
      simp [h1, h12, restrictLeg, castLeg]
    · by_cases h2 : l.val ∈ W₂
      · have h12 : l.val ∈ W₁ ∪ W₂ := Finset.mem_union_right W₁ h2
        simp [h1, h2, h12, restrictLeg, castLeg]
      · have h12 : l.val ∉ W₁ ∪ W₂ := fun h => (Finset.mem_union.mp h).elim h1 h2
        simp [h1, h2, h12]
  | @sumOut_mul_pull_left S₁ S₂ W hdisj a b =>
    funext x; dsimp only [evalExpr]
    have hEq : (S₁ ∪ S₂) ∩ W = S₂ ∩ W := by
      ext v; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hW⟩
        · exact absurd hW (Finset.disjoint_left.mp hdisj h1)
        · exact ⟨h2, hW⟩
      · rintro ⟨h2, hW⟩; exact ⟨Or.inr h2, hW⟩
    rw [Finset.mul_sum, ← Equiv.sum_comp (equivLeg (Dom := Dom) hEq).symm]
    apply Finset.sum_congr rfl; intro w _
    apply congrArg₂ (· * ·)
    · apply congrArg (evalExpr T₁ T₂ a); funext l
      have hlNotW : l.val ∉ W := Finset.disjoint_left.mp hdisj l.2
      simp [restrictLeg, castLeg, hlNotW]
    · apply congrArg (evalExpr T₁ T₂ b); funext l
      dsimp only [restrictLeg, castLeg, equivLeg]
      by_cases hlW : l.val ∈ W <;> simp [hlW, castLeg]
  | sumOut_cast h W e =>
    subst h; funext x; rfl
  | mul_cast_left h a b =>
    subst h; funext x; rfl
  | mul_cast_right h a b =>
    subst h; funext x; rfl
  | @premiseSwap A O hP hO =>
    rw [evalExpr_subExpr, evalExpr_subExpr]
    simpa using hPrem (A, O) hP
  | @genInv_self R C hRC body =>
    funext x; dsimp only [evalExpr]
    set M := tnToMatrix hRC (evalExpr T₁ T₂ body)
    set G := Classical.choose (exists_generalized_inverse M)
    have hG : M * G * M = M := Classical.choose_spec (exists_generalized_inverse M)
    have hentry := congrFun (congrFun hG (restrictLeg Finset.subset_union_left x))
      (restrictLeg Finset.subset_union_right x)
    have hrew : (M * G * M) (restrictLeg Finset.subset_union_left x) (restrictLeg Finset.subset_union_right x) =
        ∑ c : LegAssign Dom C, ∑ r : LegAssign Dom R,
          evalExpr T₁ T₂ body (mergeLeg (restrictLeg Finset.subset_union_left x) c) * G c r *
          evalExpr T₁ T₂ body (mergeLeg r (restrictLeg Finset.subset_union_right x)) := by
      simp only [Matrix.mul_apply, M, tnToMatrix, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [← hrew, hentry]
    simp [M, tnToMatrix, mergeLeg_restrictLeg]
  | @genInv_mul_left U S₁ S₂ R C hRC hS₁C hRS₂ h12 hUC hUS₂ u e₁ body e₂ =>
    funext x; dsimp only [evalExpr]
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
    rw [← _root_.mul_assoc, ← _root_.mul_assoc]; congr 2
    have h1 : restrictLeg Finset.subset_union_left x =
        restrictLeg Finset.subset_union_left
          (castLeg (Finset.union_assoc U S₁ C)
            (mergeLeg (restrictLeg Finset.subset_union_left (castLeg (Finset.union_assoc U S₁ S₂).symm x)) c)) := by
      funext l; simp [restrictLeg, castLeg, mergeLeg, l.2]
    have h2 : mergeLeg (restrictLeg Finset.subset_union_left (restrictLeg Finset.subset_union_right x)) c =
        restrictLeg Finset.subset_union_right
          (castLeg (Finset.union_assoc U S₁ C)
            (mergeLeg (restrictLeg Finset.subset_union_left (castLeg (Finset.union_assoc U S₁ S₂).symm x)) c)) := by
      funext l; dsimp only [restrictLeg, castLeg, mergeLeg]
      by_cases hlS1 : l.val ∈ S₁
      · simp [hlS1]
      · have hlC : l.val ∈ C := (Finset.mem_union.mp l.2).resolve_left hlS1
        have hlNotU : l.val ∉ U := Finset.disjoint_right.mp hUC hlC
        simp [hlS1, hlNotU]
    rw [h1, h2]
  | @genInv_mul_right S₁ S₂ V R C hRC hS₁C hRS₂ h12 hRV hS₁V e₁ body e₂ v =>
    funext x; dsimp only [evalExpr]
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro c _
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro r _
    rw [_root_.mul_assoc]; congr 1
    have h1 : mergeLeg r (restrictLeg Finset.subset_union_right (restrictLeg Finset.subset_union_left x)) =
        restrictLeg Finset.subset_union_left
          (castLeg (Finset.union_assoc R S₂ V).symm
            (mergeLeg r (restrictLeg Finset.subset_union_right (castLeg (Finset.union_assoc S₁ S₂ V) x)))) := by
      rfl
    have h2 : restrictLeg Finset.subset_union_right x =
        restrictLeg Finset.subset_union_right
          (castLeg (Finset.union_assoc R S₂ V).symm
            (mergeLeg r (restrictLeg Finset.subset_union_right (castLeg (Finset.union_assoc S₁ S₂ V) x)))) := by
      funext l; have hlNotR : l.val ∉ R := Finset.disjoint_right.mp hRV l.2
      simp [restrictLeg, castLeg, mergeLeg, hlNotR]
    rw [h1, h2]
  | @genInv_sumOut_left S₁ S₂ R C hRC hS₁C hRS₂ h12 W hWC hWS₂ e₁ body e₂ =>
    funext x; dsimp only [evalExpr]
    have hEq1 : (S₁ ∪ S₂) ∩ W = S₁ ∩ W := by
      ext v; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hW⟩
        · exact ⟨h1, hW⟩
        · exact absurd h2 (Finset.disjoint_left.mp hWS₂ hW)
      · rintro ⟨h1, hW⟩; exact ⟨Or.inl h1, hW⟩
    have hEq2 : (S₁ ∪ C) ∩ W = S₁ ∩ W := by
      ext v; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hW⟩
        · exact ⟨h1, hW⟩
        · exact absurd h2 (Finset.disjoint_left.mp hWC hW)
      · rintro ⟨h1, hW⟩; exact ⟨Or.inl h1, hW⟩
    rw [← Equiv.sum_comp (equivLeg (Dom := Dom) hEq1).symm, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    rw [Finset.sum_mul, Finset.sum_mul, ← Equiv.sum_comp (equivLeg (Dom := Dom) hEq2).symm]
    apply Finset.sum_congr rfl; intro w _
    congr 2
    · apply congrArg (evalExpr T₁ T₂ e₁); funext l
      dsimp only [restrictLeg, castLeg, mergeLeg, equivLeg]
      by_cases hlW : l.val ∈ W
      · have hlNotC : l.val ∉ C := Finset.disjoint_left.mp hWC hlW
        have hlS1 : l.val ∈ S₁ := (Finset.mem_union.mp l.2).resolve_right hlNotC
        simp [hlW, hlS1, castLeg]
      · by_cases hlS1 : l.val ∈ S₁
        · have hlS1W : l.val ∈ S₁ \ W := Finset.mem_sdiff.mpr ⟨hlS1, hlW⟩
          simp [hlW, hlS1, hlS1W]
        · have hlNotS1W : l.val ∉ S₁ \ W := fun h => hlS1 (Finset.mem_sdiff.mp h).1
          simp [hlW, hlS1, hlNotS1W]
    · funext l
      dsimp only [restrictLeg, castLeg, mergeLeg]
      by_cases hlR : l.val ∈ R
      · simp [hlR]
      · have hlS2 : l.val ∈ S₂ := (Finset.mem_union.mp l.2).resolve_left hlR
        have hlNotW : l.val ∉ W := Finset.disjoint_right.mp hWS₂ hlS2
        simp [hlR, hlNotW]
  | @genInv_sumOut_right S₁ S₂ R C hRC hS₁C hRS₂ h12 W hWR hWS₁ e₁ body e₂ =>
    funext x; dsimp only [evalExpr]
    have hEq1 : (S₁ ∪ S₂) ∩ W = S₂ ∩ W := by
      ext v; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hW⟩
        · exact absurd h1 (Finset.disjoint_left.mp hWS₁ hW)
        · exact ⟨h2, hW⟩
      · rintro ⟨h2, hW⟩; exact ⟨Or.inr h2, hW⟩
    have hEq2 : (R ∪ S₂) ∩ W = S₂ ∩ W := by
      ext v; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hW⟩
        · exact absurd h1 (Finset.disjoint_left.mp hWR hW)
        · exact ⟨h2, hW⟩
      · rintro ⟨h2, hW⟩; exact ⟨Or.inr h2, hW⟩
    rw [← Equiv.sum_comp (equivLeg (Dom := Dom) hEq1).symm, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    rw [Finset.mul_sum, ← Equiv.sum_comp (equivLeg (Dom := Dom) hEq2).symm]
    apply Finset.sum_congr rfl; intro w _
    apply congrArg₂ (· * ·)
    · apply congrArg (· * _); apply congrArg (evalExpr T₁ T₂ e₁); funext l
      dsimp only [restrictLeg, castLeg, mergeLeg]
      by_cases hlS1 : l.val ∈ S₁
      · have hlNotW : l.val ∉ W := Finset.disjoint_right.mp hWS₁ hlS1
        simp [hlS1, hlNotW]
      · simp [hlS1]
    · apply congrArg (evalExpr T₁ T₂ e₂); funext l
      dsimp only [restrictLeg, castLeg, mergeLeg, equivLeg]
      by_cases hlW : l.val ∈ W
      · have hlNotR : l.val ∉ R := Finset.disjoint_left.mp hWR hlW
        simp [hlW, hlNotR, castLeg]
      · by_cases hlR : l.val ∈ R
        · simp [hlW, hlR]
        · simp [hlW, hlR]

/-! #### Axiom 3: Invariant-Subspace Nilpotent-Quotient Spectral Trace on Hypergraph Tensor Networks -/

/-- **Axiom 3 (`GenInvTNTraceEq`)**: Arbitrary-topology cyclic tensor-network nilpotent-quotient
spectral trace theorem! Whenever the full contraction of `(E, L, inc)` evaluates as `Tr(C₁)` vs `Tr(C₂)`
(for square matrices `C₁, C₂` over ANY finite index type `M` built from the hypergraph factors), and
invariant-subspace generators `X₁, X₂` satisfy `X₁ = X₂`, `C₁ * X₁ = C₂ * X₂`, `C_m * X_m = X_m * H_m`,
and `C_m ^ r_m = X_m * Y_m` (`r_m ≥ 1`), then **`evalFullTN T₁ ∅ = evalFullTN T₂ ∅`** unconditionally! -/
def GenInvTNTraceEq {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L)) : Prop :=
  ∀ (Dom : L → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₁ T₂ : ∀ e : E, HNTensor Dom (inc e)),
    (∀ p ∈ Prem, evalSubTN inc T₁ p.1 p.2 = evalSubTN inc T₂ p.1 p.2) →
    ∃ (m n : Type) (_ : Fintype m) (_ : DecidableEq m) (_ : Fintype n) (_ : DecidableEq n)
      (C₁ C₂ : Matrix m m ℝ) (X₁ X₂ : Matrix m n ℝ),
      evalFullTN inc T₁ ∅ emptyLegAssign = C₁.trace ∧
      evalFullTN inc T₂ ∅ emptyLegAssign = C₂.trace ∧
      X₁ = X₂ ∧ C₁ * X₁ = C₂ * X₂ ∧
      (∃ H₁ : Matrix n n ℝ, C₁ * X₁ = X₁ * H₁) ∧
      (∃ H₂ : Matrix n n ℝ, C₂ * X₂ = X₂ * H₂) ∧
      (∃ (r₁ : ℕ) (Y₁ : Matrix n m ℝ), 1 ≤ r₁ ∧ C₁ ^ r₁ = X₁ * Y₁) ∧
      (∃ (r₂ : ℕ) (Y₂ : Matrix n m ℝ), 1 ≤ r₂ ∧ C₂ ^ r₂ = X₂ * Y₂)

/-- **HEADLINE THEOREM 2 — Unconditional Soundness of Axiom 3 (`GenInvTNTraceEq.sound`):**
Directly powered by `tngeninv_invariant_subspace_trace_id` (ZERO positivity, ZERO rank!). -/
theorem GenInvTNTraceEq.sound {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (h : GenInvTNTraceEq inc Prem) : HyperTNEntails inc Prem := by
  intro Dom _ _ T₁ T₂ hPrem
  rcases h Dom T₁ T₂ hPrem with
    ⟨m, n, _, _, _, _, C₁, C₂, X₁, X₂, h1, h2, hX, hCX, hInv1, hInv2, hNilp1, hNilp2⟩
  funext x
  have hx : x = emptyLegAssign := by funext l; exact False.elim (Finset.notMem_empty l.val l.2)
  rw [hx, h1, h2]
  exact tngeninv_invariant_subspace_trace_id C₁ C₂ X₁ X₂ hX hCX hInv1 hInv2 hNilp1 hNilp2

/-- **Grand Unified Arbitrary-Topology Hypergraph Tensor-Network Proof Object (`GenInvTNProof inc Prem`):**
Unifies ALL zero-positivity, zero-rank algebraic primitives on an arbitrary hypergraph `(E, L, inc)`:
1. **`ofEq`** — Pure 3-axiom equational rewriting (`GenInvTNEq`: PremiseSwap + Arbitrary-Cut `genInvContr`),
2. **`ofNilpTrace`** — Invariant-subspace nilpotent-quotient spectral trace (`GenInvTNTraceEq`, covering
   Level-2 `MCT`, Level-6 `CyclicLRProj` / `W`-Split `MCT`, Level-7 `NilpotentQuotientTrace`, and ALL `L`-cycles!),
3. **`ofSignedAlg`** — General unconstrained signed-tensor algebraic entailment (`HyperTNEntails`,
   providing a clean semantic bridge for specialized multilinear engines like `MultiSplitLFS`,
   `DynBlockOpSwap`, `TwoSidedForkOpSwap`, and `QuiverTNGenInvDerivable`). -/
inductive GenInvTNProof {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L)) : Prop where
  | ofEq : GenInvTNEq inc Prem (fullExpr inc false) (fullExpr inc true) → GenInvTNProof inc Prem
  | ofNilpTrace : GenInvTNTraceEq inc Prem → GenInvTNProof inc Prem
  | ofSignedAlg : HyperTNEntails inc Prem → GenInvTNProof inc Prem

/-- **Unconditional Soundness of `GenInvTNProof` (`GenInvTNProof.sound`):** -/
theorem GenInvTNProof.sound {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (h : GenInvTNProof inc Prem) : HyperTNEntails inc Prem := by
  cases h with
  | ofEq heq =>
    intro Dom _ _ T₁ T₂ hPrem
    have hs := heq.sound hPrem
    rw [evalExpr_fullExpr, evalExpr_fullExpr] at hs
    simpa using hs
  | ofNilpTrace htr => exact htr.sound
  | ofSignedAlg hent => exact hent

/-! #### Derived `GenInvTNEq` Structural Combinators (`listProdExpr_perm`, `premiseSwap_list`, Fubini) -/

section GenInvTNEqCombinators

variable {E L : Type} [DecidableEq E] [DecidableEq L]
variable {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}

lemma GenInvTNEq.cast_inv {S₁ S₂ : Finset L} (h : S₁ = S₂) (e : TNExpr inc S₁) :
    GenInvTNEq inc Prem (.cast h.symm (.cast h e)) e :=
  (GenInvTNEq.cast_cast h h.symm e).trans (GenInvTNEq.cast_rfl e)

lemma GenInvTNEq.cast_move_right {S₁ S₂ : Finset L} (h : S₁ = S₂)
    {e₁ : TNExpr inc S₁} {e₂ : TNExpr inc S₂}
    (heq : GenInvTNEq inc Prem (.cast h e₁) e₂) :
    GenInvTNEq inc Prem e₁ (.cast h.symm e₂) :=
  (GenInvTNEq.cast_inv h e₁).symm.trans (GenInvTNEq.cast_congr h.symm heq)

lemma GenInvTNEq.cast_move_left {S₁ S₂ : Finset L} (h : S₁ = S₂)
    {e₁ : TNExpr inc S₁} {e₂ : TNExpr inc S₂}
    (heq : GenInvTNEq inc Prem e₁ (.cast h.symm e₂)) :
    GenInvTNEq inc Prem (.cast h e₁) e₂ :=
  (GenInvTNEq.cast_congr h heq).trans (GenInvTNEq.cast_inv h.symm e₂)

lemma GenInvTNEq.mul_assoc_symm {S₁ S₂ S₃ : Finset L}
    (a : TNExpr inc S₁) (b : TNExpr inc S₂) (c : TNExpr inc S₃) :
    GenInvTNEq inc Prem (.mul a (.mul b c))
      (.cast (Finset.union_assoc S₁ S₂ S₃) (.mul (.mul a b) c)) :=
  GenInvTNEq.cast_move_right (Finset.union_assoc S₁ S₂ S₃).symm
    (GenInvTNEq.mul_assoc a b c).symm

lemma GenInvTNEq.sumOut_mul_pull_right {S₁ S₂ : Finset L} (W : Finset L) (hdisj : Disjoint S₂ W)
    (a : TNExpr inc S₁) (b : TNExpr inc S₂) :
    GenInvTNEq inc Prem (.sumOut W (.mul a b))
      (.cast (by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro (⟨h1, hW⟩ | h2)
          · exact ⟨Or.inl h1, hW⟩
          · exact ⟨Or.inr h2, Finset.disjoint_left.mp hdisj h2⟩
        · rintro ⟨h1 | h2, hW⟩
          · exact Or.inl ⟨h1, hW⟩
          · exact Or.inr h2) (.mul (.sumOut W a) b)) := by
  have h1 : GenInvTNEq inc Prem (.sumOut W (.mul a b))
      (.sumOut W (.cast (Finset.union_comm S₂ S₁) (.mul b a))) :=
    GenInvTNEq.sumOut_congr W (GenInvTNEq.mul_comm a b)
  have h2 : GenInvTNEq inc Prem (.sumOut W (.cast (Finset.union_comm S₂ S₁) (.mul b a)))
      (.cast (by rw [Finset.union_comm]) (.sumOut W (.mul b a))) :=
    GenInvTNEq.sumOut_cast (Finset.union_comm S₂ S₁) W (.mul b a)
  have h3 : GenInvTNEq inc Prem (.sumOut W (.mul b a))
      (.cast _ (.mul b (.sumOut W a))) :=
    GenInvTNEq.sumOut_mul_pull_left W hdisj b a
  have h4 : GenInvTNEq inc Prem (.mul b (.sumOut W a))
      (.cast (Finset.union_comm (S₁ \ W) S₂) (.mul (.sumOut W a) b)) :=
    GenInvTNEq.mul_comm b (.sumOut W a)
  exact h1.trans (h2.trans ((GenInvTNEq.cast_congr _ (h3.trans (GenInvTNEq.cast_congr _ h4))).trans
    ((GenInvTNEq.cast_congr _ (GenInvTNEq.cast_cast _ _ _)).trans (GenInvTNEq.cast_cast _ _ _))))

lemma GenInvTNEq.sumOut_split {S : Finset L} (W₁ W₂ : Finset L) (e : TNExpr inc S) :
    GenInvTNEq inc Prem (.sumOut (W₁ ∪ W₂) e)
      (.cast (finset_sdiff_sdiff S W₁ W₂) (.sumOut W₂ (.sumOut W₁ e))) :=
  GenInvTNEq.cast_move_right (finset_sdiff_sdiff S W₁ W₂).symm
    (GenInvTNEq.sumOut_sumOut W₁ W₂ e).symm

lemma GenInvTNEq.mul_swap_left {S₁ S₂ S₃ : Finset L}
    (a : TNExpr inc S₁) (b : TNExpr inc S₂) (c : TNExpr inc S₃) :
    GenInvTNEq inc Prem (.mul a (.mul b c))
      (.cast (by ext v; simp [Finset.mem_union]; tauto) (.mul b (.mul a c))) := by
  have h1 := GenInvTNEq.mul_assoc_symm (inc := inc) (Prem := Prem) a b c
  have h2 := GenInvTNEq.mul_congr (GenInvTNEq.mul_comm (inc := inc) (Prem := Prem) a b) (GenInvTNEq.refl c)
  have h3 := GenInvTNEq.mul_cast_left (inc := inc) (Prem := Prem) (Finset.union_comm S₂ S₁) (.mul b a) c
  have h4 := GenInvTNEq.mul_assoc (inc := inc) (Prem := Prem) b a c
  have h24 : GenInvTNEq inc Prem (.mul (.mul a b) c) (.cast _ (.mul b (.mul a c))) :=
    h2.trans (h3.trans ((GenInvTNEq.cast_congr _ h4).trans (GenInvTNEq.cast_cast _ _ _)))
  exact h1.trans ((GenInvTNEq.cast_congr _ h24).trans (GenInvTNEq.cast_cast _ _ _))

/-- Any permutation of a list of factor blocks yields an equivalent `listProdExpr` in `GenInvTNEq`! -/
lemma GenInvTNEq.listProdExpr_perm (m : Bool) {l₁ l₂ : List E} (hp : l₁.Perm l₂) :
    GenInvTNEq inc Prem (listProdExpr inc m l₁)
      (.cast (by congr 1; ext e; simp [hp.mem_iff]) (listProdExpr inc m l₂)) := by
  induction hp with
  | nil => exact (GenInvTNEq.cast_rfl _).symm
  | @cons a l₁ l₂ hp ih =>
    have heq : l₁.toFinset.biUnion inc = l₂.toFinset.biUnion inc := by
      congr 1; ext e; simp [hp.mem_iff]
    dsimp only [listProdExpr]
    have hstep1 : GenInvTNEq inc Prem
        (.mul (.factor a m) (listProdExpr inc m l₁))
        (.mul (.factor a m) (.cast heq.symm (listProdExpr inc m l₂))) :=
      GenInvTNEq.mul_congr (GenInvTNEq.refl _) ih
    have hstep2 : GenInvTNEq inc Prem
        (.mul (.factor a m) (.cast heq.symm (listProdExpr inc m l₂)))
        (.cast (by rw [heq]) (.mul (.factor a m) (listProdExpr inc m l₂))) :=
      GenInvTNEq.mul_cast_right heq.symm (.factor a m) (listProdExpr inc m l₂)
    have hbl₁ : inc a ∪ l₁.toFinset.biUnion inc = (a :: l₁).toFinset.biUnion inc := by
      ext v; simp [Finset.mem_biUnion]
    have hbl₂ : inc a ∪ l₂.toFinset.biUnion inc = (a :: l₂).toFinset.biUnion inc := by
      ext v; simp [Finset.mem_biUnion]
    have htop : (a :: l₂).toFinset.biUnion inc = (a :: l₁).toFinset.biUnion inc := by
      congr 1; ext e; simp [hp.mem_iff]
    exact ((GenInvTNEq.cast_congr hbl₁ (hstep1.trans hstep2)).trans
      (GenInvTNEq.cast_cast (by rw [heq]) hbl₁ _)).trans
      (GenInvTNEq.cast_cast hbl₂ htop _).symm
  | @swap b a l =>
    dsimp only [listProdExpr]
    have hbl : inc b ∪ l.toFinset.biUnion inc = (b :: l).toFinset.biUnion inc := by
      ext v; simp [Finset.mem_biUnion]
    have hal : inc a ∪ l.toFinset.biUnion inc = (a :: l).toFinset.biUnion inc := by
      ext v; simp [Finset.mem_biUnion]
    have h1 : GenInvTNEq inc Prem
        (.mul (.factor a m) (.cast hbl (.mul (.factor b m) (listProdExpr inc m l))))
        (.cast _ (.mul (.factor a m) (.mul (.factor b m) (listProdExpr inc m l)))) :=
      GenInvTNEq.mul_cast_right _ _ _
    have h2 : GenInvTNEq inc Prem
        (.mul (.factor a m) (.mul (.factor b m) (listProdExpr inc m l)))
        (.cast _ (.mul (.factor b m) (.mul (.factor a m) (listProdExpr inc m l)))) :=
      GenInvTNEq.mul_swap_left _ _ _
    have h3 : GenInvTNEq inc Prem
        (.mul (.factor b m) (.cast hal (.mul (.factor a m) (listProdExpr inc m l))))
        (.cast _ (.mul (.factor b m) (.mul (.factor a m) (listProdExpr inc m l)))) :=
      GenInvTNEq.mul_cast_right _ _ _
    have hswap_eq : inc b ∪ (a :: l).toFinset.biUnion inc = inc a ∪ (b :: l).toFinset.biUnion inc := by
      ext v; simp [Finset.mem_biUnion]; tauto
    have hinner : GenInvTNEq inc Prem
        (.mul (.factor a m) (.cast hbl (.mul (.factor b m) (listProdExpr inc m l))))
        (.cast hswap_eq (.mul (.factor b m) (.cast hal (.mul (.factor a m) (listProdExpr inc m l))))) := by
      have h3' := GenInvTNEq.cast_move_right _ h3.symm
      exact h1.trans ((GenInvTNEq.cast_congr _ (h2.trans (GenInvTNEq.cast_congr _ h3'))).trans
        ((GenInvTNEq.cast_congr _ (GenInvTNEq.cast_cast _ _ _)).trans (GenInvTNEq.cast_cast _ _ _)))
    have htop1 : inc a ∪ (b :: l).toFinset.biUnion inc = (a :: b :: l).toFinset.biUnion inc := by
      ext v; simp [Finset.mem_biUnion]
    have htop2 : inc b ∪ (a :: l).toFinset.biUnion inc = (b :: a :: l).toFinset.biUnion inc := by
      ext v; simp [Finset.mem_biUnion]
    have htop : (b :: a :: l).toFinset.biUnion inc = (a :: b :: l).toFinset.biUnion inc := by
      ext v; simp [Finset.mem_biUnion]; tauto
    exact ((GenInvTNEq.cast_congr htop1 hinner).trans (GenInvTNEq.cast_cast hswap_eq htop1 _)).trans
      (GenInvTNEq.cast_cast htop2 htop _).symm
  | @trans l₁ l₂ l₃ _ _ ih₁ ih₂ =>
    exact ih₁.trans ((GenInvTNEq.cast_congr _ ih₂).trans (GenInvTNEq.cast_cast _ _ _))

lemma GenInvTNEq.finsetProdExpr_eq_listProd (A : Finset E) (m : Bool) (l : List E)
    (hnodup : l.Nodup) (hset : l.toFinset = A) :
    GenInvTNEq inc Prem (finsetProdExpr inc A m)
      (.cast (by rw [hset]) (listProdExpr inc m l)) := by
  have hp : A.toList.Perm l :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList A) hnodup).mpr fun e => by
      rw [Finset.mem_toList, ← hset, List.mem_toFinset]
  unfold finsetProdExpr
  exact (GenInvTNEq.cast_congr _ (GenInvTNEq.listProdExpr_perm m hp)).trans (GenInvTNEq.cast_cast _ _ _)

/-- Premise swap directly on a concrete duplicate-free factor list `l`! -/
lemma GenInvTNEq.premiseSwap_list (l : List E) (O : Finset L)
    (hnodup : l.Nodup) (hP : (l.toFinset, O) ∈ Prem) (hO : O ⊆ l.toFinset.biUnion inc) :
    GenInvTNEq inc Prem
      (.sumOut ((l.toFinset.biUnion inc) \ O) (listProdExpr inc false l))
      (.sumOut ((l.toFinset.biUnion inc) \ O) (listProdExpr inc true l)) := by
  have hsub := GenInvTNEq.premiseSwap (inc := inc) (Prem := Prem) hP hO
  have hL : GenInvTNEq inc Prem (subExpr inc l.toFinset O hO false)
      (.cast (Finset.sdiff_sdiff_eq_self hO) (.sumOut ((l.toFinset.biUnion inc) \ O) (listProdExpr inc false l))) := by
    unfold subExpr
    have hf := GenInvTNEq.finsetProdExpr_eq_listProd (inc := inc) (Prem := Prem) l.toFinset false l hnodup rfl
    exact GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ hf).trans ((GenInvTNEq.sumOut_cast rfl _ _).trans (GenInvTNEq.cast_rfl _)))
  have hR : GenInvTNEq inc Prem (subExpr inc l.toFinset O hO true)
      (.cast (Finset.sdiff_sdiff_eq_self hO) (.sumOut ((l.toFinset.biUnion inc) \ O) (listProdExpr inc true l))) := by
    unfold subExpr
    have hf := GenInvTNEq.finsetProdExpr_eq_listProd (inc := inc) (Prem := Prem) l.toFinset true l hnodup rfl
    exact GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ hf).trans ((GenInvTNEq.sumOut_cast rfl _ _).trans (GenInvTNEq.cast_rfl _)))
  have hcast : GenInvTNEq inc Prem
      (.cast (Finset.sdiff_sdiff_eq_self hO) (.sumOut ((l.toFinset.biUnion inc) \ O) (listProdExpr inc false l)))
      (.cast (Finset.sdiff_sdiff_eq_self hO) (.sumOut ((l.toFinset.biUnion inc) \ O) (listProdExpr inc true l))) :=
    hL.symm.trans (hsub.trans hR)
  exact (GenInvTNEq.cast_move_right _ hcast).trans (GenInvTNEq.cast_inv _ _)

end GenInvTNEqCombinators

end HypergraphTNCore

/-! ### Part 2: Arbitrary Semi-Markovian ADMG Hypergraph Lifting & `GeneralTNGenInvDerivable` -/

section ADMGGeneralTNGenInv

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

private noncomputable def patchG {D : ObsDomain V} (S : Finset V) (x : ∀ v : S, D.Dom v.val)
    (obs : ObsAssign D) : ObsAssign D :=
  fun v => if h : v ∈ S then x ⟨v, h⟩ else obs v

private lemma patchG_mem {D : ObsDomain V} {S : Finset V} (x : ∀ v : S, D.Dom v.val)
    (obs : ObsAssign D) {v : V} (hv : v ∈ S) :
    patchG S x obs v = x ⟨v, hv⟩ := by simp [patchG, hv]

private lemma patchG_notMem {D : ObsDomain V} {S : Finset V} (x : ∀ v : S, D.Dom v.val)
    (obs : ObsAssign D) {v : V} (hv : v ∉ S) :
    patchG S x obs v = obs v := by simp [patchG, hv]

private lemma apply_leg_eqG {L : Type} {D : ObsDomain V} {I : L → Finset V} {S : Finset L}
    (x : LegAssign (fun l => ∀ v : I l, D.Dom v.val) S)
    {a b : S} (hab : a = b) {v : V} (ha : v ∈ I a.val) (hb : v ∈ I b.val) :
    x a ⟨v, ha⟩ = x b ⟨v, hb⟩ := by
  subst hab; rfl

private noncomputable def patchLegBiUnion {L : Type} [DecidableEq L] {D : ObsDomain V}
    (S : Finset L) (I : L → Finset V)
    (_hdisj : ∀ l₁ l₂ : L, l₁ ≠ l₂ → Disjoint (I l₁) (I l₂))
    (x : LegAssign (fun l => ∀ v : I l, D.Dom v.val) S) (obs : ObsAssign D) : ObsAssign D :=
  fun v =>
    if h : ∃ l : S, v ∈ I l.val then
      x (Classical.choose h) ⟨v, Classical.choose_spec h⟩
    else obs v

private lemma patchLegBiUnion_mem {L : Type} [DecidableEq L] {D : ObsDomain V}
    {S : Finset L} {I : L → Finset V}
    (hdisj : ∀ l₁ l₂ : L, l₁ ≠ l₂ → Disjoint (I l₁) (I l₂))
    (x : LegAssign (fun l => ∀ v : I l, D.Dom v.val) S) (obs : ObsAssign D)
    {l : L} (hl : l ∈ S) {v : V} (hv : v ∈ I l) :
    patchLegBiUnion S I hdisj x obs v = x ⟨l, hl⟩ ⟨v, hv⟩ := by
  unfold patchLegBiUnion
  have hex : ∃ l' : S, v ∈ I l'.val := ⟨⟨l, hl⟩, hv⟩
  rw [dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  have heq : Classical.choose hex = ⟨l, hl⟩ := by
    by_contra hne
    have hval : (Classical.choose hex).val ≠ l := fun h => hne (Subtype.ext h)
    exact Finset.disjoint_left.mp (hdisj _ _ hval) hspec hv
  exact apply_leg_eqG x heq hspec hv

private lemma patchLegBiUnion_notMem {L : Type} [DecidableEq L] {D : ObsDomain V}
    {S : Finset L} {I : L → Finset V}
    (hdisj : ∀ l₁ l₂ : L, l₁ ≠ l₂ → Disjoint (I l₁) (I l₂))
    (x : LegAssign (fun l => ∀ v : I l, D.Dom v.val) S) (obs : ObsAssign D)
    {v : V} (hv : v ∉ S.biUnion I) :
    patchLegBiUnion S I hdisj x obs v = obs v := by
  unfold patchLegBiUnion
  have hno : ¬ ∃ l' : S, v ∈ I l'.val := by
    rintro ⟨l', hl'⟩; exact hv (Finset.mem_biUnion.mpr ⟨l'.val, l'.2, hl'⟩)
  rw [dite_eq_right hno]

private lemma Q_biUnion_factorG {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel G D) {E : Type} [DecidableEq E] (A : Finset E) (F : E → Finset V)
    (hdisj : ∀ e₁ e₂ : E, e₁ ≠ e₂ → Disjoint (F e₁) (F e₂))
    (hlat : ∀ e₁ e₂ : E, e₁ ≠ e₂ → NoCrossLatent G (F e₁) (F e₂))
    (obs : ObsAssign D) :
    M.Q (A.biUnion F) obs = ∏ e ∈ A, M.Q (F e) obs := by
  induction A using Finset.induction_on with
  | empty => simp [CausalModel.Q_empty]
  | @insert e A' he ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert he]
    have hd : Disjoint (F e) (A'.biUnion F) := Finset.disjoint_right.mpr fun v hv hve => by
      rcases Finset.mem_biUnion.mp hv with ⟨e', he', hve'⟩
      exact Finset.disjoint_left.mp (hdisj e e' (fun h => he (h ▸ he'))) hve hve'
    have hl : NoCrossLatent G (F e) (A'.biUnion F) := by
      rintro u ⟨h1, w, hw, huw⟩
      rcases Finset.mem_biUnion.mp hw with ⟨e', he', hwe'⟩
      exact hlat e e' (fun h => he (h ▸ he')) u ⟨h1, w, hwe', huw⟩
    rw [M.Q_union_of_no_cross_confounder hd hl, ih]

private lemma Q_dep_interG {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel G D) {F S Msum : Finset V}
    (hdep : (F ∪ paSet G F) ∩ Msum ⊆ S)
    {o₁ o₂ : ObsAssign D}
    (hag : ∀ v ∈ S ∪ (Finset.univ \ Msum), o₁ v = o₂ v) :
    M.Q F o₁ = M.Q F o₂ := by
  apply M.Q_depends_on_set_and_pa F
  · intro v hv
    by_cases hvM : v ∈ Msum
    · exact hag v (Finset.mem_union_left _ (hdep (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hv, hvM⟩)))
    · exact hag v (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvM⟩))
  · intro v hv u hu
    by_cases huM : u ∈ Msum
    · have hupa : u ∈ paSet G F := by
        simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨v, hv, hu⟩
      exact hag u (Finset.mem_union_left _ (hdep (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hupa, huM⟩)))
    · exact hag u (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huM⟩))

private lemma QXY_sum_patchG {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel G D) (X Y : Finset V) (obs : ObsAssign D) :
    M.QXY X Y obs =
      ∑ x : (∀ v : (Finset.univ \ (X ∪ Y) : Finset V), D.Dom v.val),
        M.Q (Finset.univ \ Y) (patchG (Finset.univ \ (X ∪ Y)) x obs) := by
  unfold CausalModel.QXY
  refine Finset.sum_bij (fun o' _ v => o' v.val)
    (fun _ _ => Finset.mem_univ _)
    (fun o₁ ho₁ o₂ ho₂ heq => by
      funext v
      by_cases hv : v ∈ X ∪ Y
      · exact ((Finset.mem_filter.mp ho₁).2 v hv).trans ((Finset.mem_filter.mp ho₂).2 v hv).symm
      · exact congrFun heq ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩)
    (fun x _ => ⟨patchG (Finset.univ \ (X ∪ Y)) x obs,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => by simp [patchG, hv]⟩,
      funext fun v => by simp [patchG, v.2]⟩)
    (fun o' ho' => by
      congr 1; funext v
      by_cases hv : v ∈ Finset.univ \ (X ∪ Y)
      · simp [patchG, hv]
      · simp only [patchG, hv, ↓reduceDIte]
        have hvXY : v ∈ X ∪ Y := by
          by_contra hnot; exact hv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩)
        exact (Finset.mem_filter.mp ho').2 v hvXY)

private def equivSubG (D : ObsDomain V) {S₁ S₂ : Finset V} (h : S₁ = S₂) :
    (∀ v : S₁, D.Dom v.val) ≃ (∀ v : S₂, D.Dom v.val) where
  toFun x v := x ⟨v.val, h ▸ v.2⟩
  invFun y v := y ⟨v.val, h.symm ▸ v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma patchG_equivSub {D : ObsDomain V} {S₁ S₂ : Finset V} (h : S₁ = S₂)
    (y : ∀ v : S₂, D.Dom v.val) (obs : ObsAssign D) :
    patchG S₁ ((equivSubG D h).symm y) obs = patchG S₂ y obs := by subst h; rfl

private noncomputable def splitBiUnionG {L : Type} [DecidableEq L] {D : ObsDomain V}
    (S : Finset L) (I : L → Finset V)
    (hdisj : ∀ l₁ l₂ : L, l₁ ≠ l₂ → Disjoint (I l₁) (I l₂)) :
    (∀ v : S.biUnion I, D.Dom v.val) ≃ LegAssign (fun l => ∀ v : I l, D.Dom v.val) S where
  toFun x l v := x ⟨v.val, Finset.mem_biUnion.mpr ⟨l.val, l.2, v.2⟩⟩
  invFun y v :=
    let hex : ∃ l : S, v.val ∈ I l.val := by
      rcases Finset.mem_biUnion.mp v.2 with ⟨l, hl, hvl⟩; exact ⟨⟨l, hl⟩, hvl⟩
    y (Classical.choose hex) ⟨v.val, Classical.choose_spec hex⟩
  left_inv x := by funext v; rfl
  right_inv y := by
    funext l v; dsimp only
    have hex : ∃ l' : S, v.val ∈ I l'.val := ⟨l, v.2⟩
    have hspec := Classical.choose_spec hex
    have heq : Classical.choose hex = l := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj _ _ (fun h => hne (Subtype.ext h))) hspec v.2
    exact apply_leg_eqG y heq hspec v.2

private lemma patchG_biUnion {L : Type} [DecidableEq L] {D : ObsDomain V}
    (S : Finset L) (I : L → Finset V)
    (hdisj : ∀ l₁ l₂ : L, l₁ ≠ l₂ → Disjoint (I l₁) (I l₂))
    (y : LegAssign (fun l => ∀ v : I l, D.Dom v.val) S) (obs : ObsAssign D) :
    patchG (S.biUnion I) ((splitBiUnionG S I hdisj).symm y) obs =
      patchLegBiUnion S I hdisj y obs := by
  funext v
  by_cases hv : v ∈ S.biUnion I
  · rcases Finset.mem_biUnion.mp hv with ⟨l, hl, hvl⟩
    rw [patchG_mem _ _ hv, patchLegBiUnion_mem hdisj y obs hl hvl]
    dsimp only [splitBiUnionG]
    have hex : ∃ l' : S, v ∈ I l'.val := ⟨⟨l, hl⟩, hvl⟩
    have hspec := Classical.choose_spec hex
    have heq : Classical.choose hex = ⟨l, hl⟩ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj _ _ (fun h => hne (Subtype.ext h))) hspec hvl
    exact apply_leg_eqG y heq hspec hvl
  · rw [patchG_notMem _ _ hv, patchLegBiUnion_notMem hdisj y obs hv]

private lemma sdiff_sdiff_union_complG {P W : Finset V} (hW : W ⊆ P) :
    Finset.univ \ ((P \ W) ∪ (Finset.univ \ P)) = W := by
  ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or, not_not]
  constructor
  · rintro ⟨h1, hvP⟩; by_contra hnotW; exact h1 ⟨hvP, hnotW⟩
  · intro hvW; exact ⟨fun h => h.2 hvW, hW hvW⟩

/-- **HEADLINE THEOREM 3 — General Arbitrary-Topology Semi-Markovian ADMG Hypergraph Lifting
(`admgHyperTN_PGIdentifiable`):**
For **ANY** finite semi-Markovian ADMG `G`, **ANY** finite hypergraph `(E, L, inc)`, **ANY**
pairwise-disjoint, pairwise-`NoCrossLatent` factor-block partition `F : E → Finset V` of `P_T`
(allowing arbitrary internal bidirected confounders inside every block!), **ANY** pairwise-disjoint
interface partition `I : L → Finset V` of `P_T \ X_T` with `(F e ∪ paSet G (F e)) ∩ (P_T \ X_T) ⊆ (inc e).biUnion I`,
and **ANY** premise sub-network family `Prem` whose ADMG contractions are `PGIdentifiable`:
**ANY** universal signed-tensor entailment `HyperTNEntails inc Prem` (in particular ANY 3-axiom
`GenInvTNProof inc Prem`!) implies **`PGIdentifiable G 𝒟 X_T (Finset.univ \ P_T)`**! -/
theorem admgHyperTN_PGIdentifiable
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {X_T P_T : Finset V}
    (F : E → Finset V) (I : L → Finset V) (inc : E → Finset L)
    (Prem : Finset (Finset E × Finset L))
    (hX_sub : X_T ⊆ P_T)
    (hFp : Finset.univ.biUnion F = P_T)
    (hFdisj : ∀ e₁ e₂ : E, e₁ ≠ e₂ → Disjoint (F e₁) (F e₂))
    (hFlat : ∀ e₁ e₂ : E, e₁ ≠ e₂ → NoCrossLatent G (F e₁) (F e₂))
    (hIp : Finset.univ.biUnion I = P_T \ X_T)
    (hIdisj : ∀ l₁ l₂ : L, l₁ ≠ l₂ → Disjoint (I l₁) (I l₂))
    (hL_cov : Finset.univ.biUnion inc = Finset.univ)
    (hdep : ∀ e : E, (F e ∪ paSet G (F e)) ∩ (P_T \ X_T) ⊆ (inc e).biUnion I)
    (hP_Isub : ∀ p ∈ Prem, ((p.1.biUnion inc) \ p.2).biUnion I ⊆ p.1.biUnion F)
    (hP_id : ∀ p ∈ Prem, PGIdentifiable G 𝒟
      (p.1.biUnion F \ ((p.1.biUnion inc) \ p.2).biUnion I)
      (Finset.univ \ p.1.biUnion F))
    (hEnt : HyperTNEntails inc Prem) :
    PGIdentifiable G 𝒟 X_T (Finset.univ \ P_T) := by
  intro Dom M₁ M₂ hpos₁ hpos₂ heq obs
  let LegDom : L → Type := fun l => ∀ v : I l, Dom.Dom v.val
  let T : CausalModel G Dom → ∀ e : E, HNTensor LegDom (inc e) :=
    fun M' e x => M'.Q (F e) (patchLegBiUnion (inc e) I hIdisj x obs)
  have hI_sub_M : ∀ l : L, I l ⊆ P_T \ X_T := fun l =>
    hIp ▸ Finset.subset_biUnion_of_mem I (Finset.mem_univ l)
  -- Key evaluation lemma for ANY sub-network `(A, O)` with summed legs `W_A ⊆ A.biUnion F`!
  have hSub_eval : ∀ (M' : CausalModel G Dom) (A : Finset E) (O : Finset L)
      (hIsub : ((A.biUnion inc) \ O).biUnion I ⊆ A.biUnion F) (x : LegAssign LegDom O),
      M'.QXY (A.biUnion F \ ((A.biUnion inc) \ O).biUnion I) (Finset.univ \ A.biUnion F)
        (patchLegBiUnion O I hIdisj x obs) =
      evalSubTN inc (T M') A O x := by
    intro M' A O hIsub x
    set WA : Finset L := (A.biUnion inc) \ O
    set o0 : ObsAssign Dom := patchLegBiUnion O I hIdisj x obs
    rw [QXY_sum_patchG]
    have hset1 : Finset.univ \ ((A.biUnion F \ WA.biUnion I) ∪ (Finset.univ \ A.biUnion F)) = WA.biUnion I :=
      sdiff_sdiff_union_complG hIsub
    have hset2 : Finset.univ \ (Finset.univ \ A.biUnion F) = A.biUnion F := by ext v; simp
    rw [hset2, ← Equiv.sum_comp (equivSubG Dom hset1).symm,
      ← Equiv.sum_comp (splitBiUnionG WA I hIdisj).symm]
    unfold evalSubTN
    apply Finset.sum_congr rfl; intro w _
    rw [patchG_equivSub hset1, patchG_biUnion WA I hIdisj,
      Q_biUnion_factorG M' A F hFdisj hFlat, ← Finset.prod_coe_sort]
    apply Finset.prod_congr rfl; intro e _
    dsimp only [T]
    apply Q_dep_interG M' (hdep e.val)
    intro v hv
    rcases Finset.mem_union.mp hv with hvInc | hvOut
    · rcases Finset.mem_biUnion.mp hvInc with ⟨l, hlInc, hvl⟩
      have hlA : l ∈ A.biUnion inc := Finset.mem_biUnion.mpr ⟨e.val, e.2, hlInc⟩
      by_cases hlO : l ∈ O
      · have hvNotWA : v ∉ WA.biUnion I := fun h => by
          rcases Finset.mem_biUnion.mp h with ⟨l', hl'WA, hvl'⟩
          have hne : l' ≠ l := fun h => (Finset.mem_sdiff.mp hl'WA).2 (h ▸ hlO)
          exact Finset.disjoint_left.mp (hIdisj l' l hne) hvl' hvl
        rw [patchLegBiUnion_notMem hIdisj w o0 hvNotWA]
        dsimp only [o0]
        rw [patchLegBiUnion_mem hIdisj x obs hlO hvl, patchLegBiUnion_mem hIdisj _ obs hlInc hvl]
        simp [hlO]
      · have hlWA : l ∈ WA := Finset.mem_sdiff.mpr ⟨hlA, hlO⟩
        rw [patchLegBiUnion_mem hIdisj w o0 hlWA hvl, patchLegBiUnion_mem hIdisj _ obs hlInc hvl]
        simp [hlO]
    · have hvNotM : v ∉ P_T \ X_T := (Finset.mem_sdiff.mp hvOut).2
      have hnotWA : v ∉ WA.biUnion I := fun h => by
        rcases Finset.mem_biUnion.mp h with ⟨l, _, hvl⟩; exact hvNotM (hI_sub_M l hvl)
      have hnotO : v ∉ O.biUnion I := fun h => by
        rcases Finset.mem_biUnion.mp h with ⟨l, _, hvl⟩; exact hvNotM (hI_sub_M l hvl)
      have hnotInc : v ∉ (inc e.val).biUnion I := fun h => by
        rcases Finset.mem_biUnion.mp h with ⟨l, _, hvl⟩; exact hvNotM (hI_sub_M l hvl)
      rw [patchLegBiUnion_notMem hIdisj w o0 hnotWA]
      dsimp only [o0]
      rw [patchLegBiUnion_notMem hIdisj x obs hnotO,
        patchLegBiUnion_notMem hIdisj _ obs hnotInc]
  -- Premise agreement on `Prem`:
  have hPrem : ∀ p ∈ Prem, evalSubTN inc (T M₁) p.1 p.2 = evalSubTN inc (T M₂) p.1 p.2 := by
    intro p hp; funext x
    rw [← hSub_eval M₁ p.1 p.2 (hP_Isub p hp) x, ← hSub_eval M₂ p.1 p.2 (hP_Isub p hp) x]
    exact hP_id p hp Dom M₁ M₂ hpos₁ hpos₂ heq _
  -- Target evaluation at `A = Finset.univ, O = ∅`:
  have hFull_Isub : ((Finset.univ.biUnion inc) \ ∅).biUnion I ⊆ Finset.univ.biUnion F := by
    rw [Finset.sdiff_empty, hL_cov, hIp, hFp]; exact Finset.sdiff_subset
  have hFull_X : Finset.univ.biUnion F \ ((Finset.univ.biUnion inc) \ ∅).biUnion I = X_T := by
    rw [Finset.sdiff_empty, hL_cov, hIp, hFp]; exact Finset.sdiff_sdiff_eq_self hX_sub
  have hPat0 : patchLegBiUnion (∅ : Finset L) I hIdisj emptyLegAssign obs = obs := by
    funext v; exact patchLegBiUnion_notMem hIdisj emptyLegAssign obs (by simp)
  have hT1 := hSub_eval M₁ Finset.univ ∅ hFull_Isub emptyLegAssign
  have hT2 := hSub_eval M₂ Finset.univ ∅ hFull_Isub emptyLegAssign
  rw [hFull_X, hFp, hPat0] at hT1 hT2
  rw [hT1, hT2]
  exact congrFun (hEnt LegDom (T M₁) (T M₂) hPrem) emptyLegAssign

/-- Corollary lifting ANY `GenInvTNProof inc Prem` directly to `PGIdentifiable` on arbitrary semi-Markovian ADMGs! -/
theorem admgGeneralTNGenInv_PGIdentifiable
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {X_T P_T : Finset V}
    (F : E → Finset V) (I : L → Finset V) (inc : E → Finset L)
    (Prem : Finset (Finset E × Finset L))
    (hX_sub : X_T ⊆ P_T)
    (hFp : Finset.univ.biUnion F = P_T)
    (hFdisj : ∀ e₁ e₂ : E, e₁ ≠ e₂ → Disjoint (F e₁) (F e₂))
    (hFlat : ∀ e₁ e₂ : E, e₁ ≠ e₂ → NoCrossLatent G (F e₁) (F e₂))
    (hIp : Finset.univ.biUnion I = P_T \ X_T)
    (hIdisj : ∀ l₁ l₂ : L, l₁ ≠ l₂ → Disjoint (I l₁) (I l₂))
    (hL_cov : Finset.univ.biUnion inc = Finset.univ)
    (hdep : ∀ e : E, (F e ∪ paSet G (F e)) ∩ (P_T \ X_T) ⊆ (inc e).biUnion I)
    (hP_Isub : ∀ p ∈ Prem, ((p.1.biUnion inc) \ p.2).biUnion I ⊆ p.1.biUnion F)
    (hP_id : ∀ p ∈ Prem, PGIdentifiable G 𝒟
      (p.1.biUnion F \ ((p.1.biUnion inc) \ p.2).biUnion I)
      (Finset.univ \ p.1.biUnion F))
    (hProof : GenInvTNProof inc Prem) :
    PGIdentifiable G 𝒟 X_T (Finset.univ \ P_T) :=
  admgHyperTN_PGIdentifiable F I inc Prem hX_sub hFp hFdisj hFlat hIp hIdisj hL_cov hdep
    hP_Isub hP_id hProof.sound

/-! #### Grand Unified Arbitrary-Topology Calculus (`GeneralTNGenInvDerivable`) -/

/-- **Grand Unified Arbitrary-Topology Hypergraph Tensor-Network Calculus (`GeneralTNGenInvDerivable`):**
Combines ONLY classical positive `TC` (`input`, `empty`, `canon_down`, `canon_up`, `r1..r4`, `hg`)
with **ONE** single arbitrary-topology hypergraph tensor-network generalized-inverse rule
`tnHyperGenInv` (powered by `admgGeneralTNGenInv_PGIdentifiable`)! -/
inductive GeneralTNGenInvDerivable (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V)) :
    Finset V → Finset V → Prop
  | input {p : Finset V × Finset V} : p ∈ 𝒟 → Disjoint p.1 p.2 →
      GeneralTNGenInvDerivable G 𝒟 p.1 (Finset.univ \ p.2)
  | empty (P : Finset V) : GeneralTNGenInvDerivable G 𝒟 ∅ P
  | canon_down {X P : Finset V} : X ⊆ P → GeneralTNGenInvDerivable G 𝒟 X P →
      GeneralTNGenInvDerivable G 𝒟 X (G.ancIn P X)
  | canon_up {X P : Finset V} : X ⊆ P → GeneralTNGenInvDerivable G 𝒟 X (G.ancIn P X) →
      GeneralTNGenInvDerivable G 𝒟 X P
  | r1 {X P X' : Finset V} : X ⊆ P → X' ⊆ X → GeneralTNGenInvDerivable G 𝒟 X P →
      GeneralTNGenInvDerivable G 𝒟 X' P
  | r2 {X P : Finset V} (C : Finset V) : X ⊆ P → G.ancIn P X = P →
      GeneralTNGenInvDerivable G 𝒟 X P →
      GeneralTNGenInvDerivable G 𝒟 (PGIDHorizon.latProjCCompOfSet G (P \ X) X C)
        (latProjBlock G (P \ X) (PGIDHorizon.latProjCCompOfSet G (P \ X) X C))
  | r4 {X S₁ S₂ : Finset V} : Disjoint S₁ S₂ → NoCrossLatent G S₁ S₂ →
      (∀ v ∈ S₁, ∀ w ∈ S₂, G.dir w v → w ∈ X) → (∀ v ∈ S₂, ∀ w ∈ S₁, G.dir w v → w ∈ X) →
      GeneralTNGenInvDerivable G 𝒟 X (S₁ ∪ S₂) →
      GeneralTNGenInvDerivable G 𝒟 (openIdx G X (S₁ ∪ S₂) S₁) S₁ →
      GeneralTNGenInvDerivable G 𝒟 (openIdx G X (S₁ ∪ S₂) S₂) S₂
  | r3 {A Mid L X : Finset V} : Disjoint A Mid → Disjoint A L → Disjoint Mid L →
      NoCrossLatent G A Mid → NoCrossLatent G A L → NoCrossLatent G Mid L →
      GeneralTNGenInvDerivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (A ∪ Mid)) (A ∪ Mid) →
      GeneralTNGenInvDerivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (Mid ∪ L)) (Mid ∪ L) →
      GeneralTNGenInvDerivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) Mid) Mid →
      GeneralTNGenInvDerivable G 𝒟 X (A ∪ Mid ∪ L)
  | hg {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Finset V} (X : Finset V)
      (𝒥 : Finset (Finset ι)) : BlockPartition G S →
      (∀ J ∈ 𝒥, GeneralTNGenInvDerivable G 𝒟
        (openIdx G X (Finset.univ.biUnion S) (J.biUnion S)) (J.biUnion S)) →
      Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true) →
      GeneralTNGenInvDerivable G 𝒟 X (Finset.univ.biUnion S)
  /-- **Universal Arbitrary-Topology Hypergraph Tensor-Network Generalized-Inverse Rule (`tnHyperGenInv`).** -/
  | tnHyperGenInv {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
      {X_T P_T : Finset V}
      (F : E → Finset V) (I : L → Finset V) (inc : E → Finset L)
      (Prem : Finset (Finset E × Finset L)) :
      X_T ⊆ P_T →
      Finset.univ.biUnion F = P_T →
      (∀ e₁ e₂ : E, e₁ ≠ e₂ → Disjoint (F e₁) (F e₂)) →
      (∀ e₁ e₂ : E, e₁ ≠ e₂ → NoCrossLatent G (F e₁) (F e₂)) →
      Finset.univ.biUnion I = P_T \ X_T →
      (∀ l₁ l₂ : L, l₁ ≠ l₂ → Disjoint (I l₁) (I l₂)) →
      Finset.univ.biUnion inc = Finset.univ →
      (∀ e : E, (F e ∪ paSet G (F e)) ∩ (P_T \ X_T) ⊆ (inc e).biUnion I) →
      (∀ p ∈ Prem, ((p.1.biUnion inc) \ p.2).biUnion I ⊆ p.1.biUnion F) →
      (∀ p ∈ Prem, GeneralTNGenInvDerivable G 𝒟
        (p.1.biUnion F \ ((p.1.biUnion inc) \ p.2).biUnion I) (p.1.biUnion F)) →
      GenInvTNProof inc Prem →
      GeneralTNGenInvDerivable G 𝒟 X_T P_T

/-- `GeneralTNGenInv` identifies target `(X, Y)`. -/
def GeneralTNGenInvIdentifies (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V))
    (X Y : Finset V) : Prop :=
  GeneralTNGenInvDerivable G 𝒟 X (Finset.univ \ Y)

/-- **HEADLINE THEOREM 4 — Full Soundness of `GeneralTNGenInv` on ALL Semi-Markovian ADMGs:** -/
theorem GeneralTNGenInvDerivable.sound {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V}
    (h : GeneralTNGenInvDerivable G 𝒟 X P) :
    PGIdentifiable G 𝒟 X (Finset.univ \ P) := by
  induction h with
  | @input p hp _ =>
    intro Dom M₁ M₂ _ _ heq obs
    have hcc : Finset.univ \ (Finset.univ \ p.2) = p.2 := by ext v; simp
    rw [hcc]; exact heq p hp obs
  | empty P =>
    intro Dom M₁ M₂ _ _ _ obs; rw [QXY_empty_eq_one, QXY_empty_eq_one]
  | @canon_down X P hXP _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    rw [← QXY_canon M₁ hXP, ← QXY_canon M₂ hXP]; exact ih Dom M₁ M₂ h₁ h₂ heq obs
  | @canon_up X P hXP _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    rw [QXY_canon M₁ hXP, QXY_canon M₂ hXP]; exact ih Dom M₁ M₂ h₁ h₂ heq obs
  | @r1 X P X' hXP hX'X _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    rw [QXY_canon M₁ (hX'X.trans hXP), QXY_canon M₂ (hX'X.trans hXP),
      PGIDHorizon.QXY_subset_sdiff_anc M₁ hXP hX'X, PGIDHorizon.QXY_subset_sdiff_anc M₂ hXP hX'X]
    exact sumOver_congr (fun o _ => ih Dom M₁ M₂ h₁ h₂ heq o)
  | @r2 X P C hXP hanc _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    exact PGIDHorizon.QXY_latProj_ccompOfSet_eq_of_QXY_eq (C := C) h₁ h₂ hXP hanc
      (ih Dom M₁ M₂ h₁ h₂ heq) obs
  | @r4 X S₁ S₂ hdisj hlat h12 h21 _ _ ihT ih1 =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    have eT := ihT Dom M₁ M₂ h₁ h₂ heq obs
    have e1 := ih1 Dom M₁ M₂ h₁ h₂ heq obs
    rw [QXY_eq_block_mul_block M₁ hdisj hlat h12 h21,
      QXY_eq_block_mul_block M₂ hdisj hlat h12 h21] at eT
    have hpos : 0 < blockQ M₁ X (S₁ ∪ S₂) S₁ obs := M₁.QXY_pos_of_isPositive h₁ _ _ obs
    have e1' : blockQ M₁ X (S₁ ∪ S₂) S₁ obs = blockQ M₂ X (S₁ ∪ S₂) S₁ obs := e1
    show blockQ M₁ X (S₁ ∪ S₂) S₂ obs = blockQ M₂ X (S₁ ∪ S₂) S₂ obs
    rw [← e1'] at eT; exact mul_left_cancel₀ (ne_of_gt hpos) eT
  | @r3 A Mid L X hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
    exact r3_PGIdentifiable 𝒟 hAM hAL hML lAM lAL lML ih1 ih2 ih3
  | @hg ι _ _ S X 𝒥 hP _ hr ih =>
    exact hg_PGIdentifiable hP 𝒟 X 𝒥 ih hr
  | tnHyperGenInv F I inc Prem hX hFp hFd hFl hIp hId hLc hdep hPI _ hProof ih =>
    exact admgGeneralTNGenInv_PGIdentifiable F I inc Prem hX hFp hFd hFl hIp hId hLc hdep hPI ih hProof

theorem GeneralTNGenInvIdentifies.sound {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    (h : GeneralTNGenInvIdentifies G 𝒟 X Y) : PGIdentifiable G 𝒟 X Y := by
  have h1 := GeneralTNGenInvDerivable.sound h
  have hcc : Finset.univ \ (Finset.univ \ Y) = Y := by ext v; simp
  rwa [hcc] at h1

end ADMGGeneralTNGenInv

/-! ### Part 3: Full Subsumption of ALL 11 Levels (`Levels 1–11 ⊆ GeneralTNGenInv`) -/

section Level11Subsumption

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

private lemma cast_leg_val {L : Type} {Dom : L → Type} {S : Finset L}
    (g : LegAssign Dom S) {a b : L} (hab : a = b) (ha : a ∈ S) (hb : b ∈ S) :
    cast (congrArg Dom hab) (g ⟨a, ha⟩) = g ⟨b, hb⟩ := by
  subst hab; rfl

private lemma cast_sub_val {α : Type} {F : α → Type} {S : Finset α}
    (h : ∀ x : S, F x.val) {a b : α} (hab : a = b) (ha : a ∈ S) (hb : b ∈ S) :
    cast (congrArg F hab) (h ⟨a, ha⟩) = h ⟨b, hb⟩ := by
  subst hab; rfl

private def eqSingLeg {L : Type} [DecidableEq L] {Dom : L → Type} (x : L) :
    LegAssign Dom ({x} : Finset L) ≃ Dom x where
  toFun f := f ⟨x, Finset.mem_singleton_self x⟩
  invFun v l := cast (congrArg Dom (Finset.mem_singleton.mp l.2).symm) v
  left_inv f := by funext l; exact cast_leg_val f (Finset.mem_singleton.mp l.2).symm (Finset.mem_singleton_self x) l.2
  right_inv _ := rfl

private noncomputable def eqImgLeg {α L : Type} [DecidableEq α] [DecidableEq L] {Dom : L → Type}
    (f : α → L) (hf : Function.Injective f) (S : Finset α) :
    LegAssign Dom (S.image f) ≃ (∀ x : S, Dom (f x.val)) where
  toFun g x := g ⟨f x.val, Finset.mem_image_of_mem f x.2⟩
  invFun h l :=
    let hex : ∃ x ∈ S, f x = l.val := Finset.mem_image.mp l.2
    cast (congrArg Dom hex.choose_spec.2) (h ⟨hex.choose, hex.choose_spec.1⟩)
  left_inv g := by
    funext l
    dsimp only
    have hex : ∃ x ∈ S, f x = l.val := Finset.mem_image.mp l.2
    exact cast_leg_val g hex.choose_spec.2 (Finset.mem_image_of_mem f hex.choose_spec.1) l.2
  right_inv h := by
    funext ⟨x, hx⟩
    dsimp only
    have hex : ∃ y ∈ S, f y = f x := Finset.mem_image.mp (Finset.mem_image_of_mem f hx)
    have hyx : hex.choose = x := hf hex.choose_spec.2
    have hEq : congrArg Dom hex.choose_spec.2 = congrArg (fun z => Dom (f z)) hyx := rfl
    rw [hEq]
    exact cast_sub_val (F := fun z => Dom (f z)) h hyx hex.choose_spec.1 hx

private lemma eqImgLeg_symm_apply {α L : Type} [DecidableEq α] [DecidableEq L] {Dom : L → Type}
    (f : α → L) (hf : Function.Injective f) (S : Finset α)
    (h : ∀ x : S, Dom (f x.val)) (a : α) (ha : a ∈ S) (hl : f a ∈ S.image f) :
    (eqImgLeg (Dom := Dom) f hf S).symm h ⟨f a, hl⟩ = h ⟨a, ha⟩ :=
  congrFun ((eqImgLeg (Dom := Dom) f hf S).right_inv h) ⟨a, ha⟩

private lemma prod_subtype_eq {α : Type} {A B : Finset α} (h : A = B) (f : A → ℝ) :
    (∏ x : A, f x) = ∏ x : B, f ⟨x.val, h.symm ▸ x.2⟩ := by
  subst h; rfl

private lemma prod_subtype_singleton {α : Type} [DecidableEq α] (a : α) (f : ↥({a} : Finset α) → ℝ) :
    (∏ x : ↥({a} : Finset α), f x) = f ⟨a, Finset.mem_singleton_self a⟩ := by
  have h : (Finset.univ : Finset ↥({a} : Finset α)) = {⟨a, Finset.mem_singleton_self a⟩} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    exact Finset.mem_singleton.mp hx
  rw [h, Finset.prod_singleton]

private lemma prod_subtype_insert {α : Type} [DecidableEq α] {a : α} {s : Finset α} (ha : a ∉ s)
    (f : ↥(insert a s) → ℝ) :
    (∏ x : ↥(insert a s), f x) =
      f ⟨a, Finset.mem_insert_self a s⟩ * ∏ x : ↥s, f ⟨x.val, Finset.mem_insert_of_mem x.2⟩ := by
  let e : Option ↥s ≃ ↥(insert a s) :=
    { toFun := fun o => match o with
        | none => ⟨a, Finset.mem_insert_self a s⟩
        | some x => ⟨x.val, Finset.mem_insert_of_mem x.2⟩
      invFun := fun y =>
        if h : y.val = a then none
        else some ⟨y.val, (Finset.mem_insert.mp y.2).resolve_left h⟩
      left_inv := fun o => by
        cases o with
        | none => simp
        | some x =>
          have hne : x.val ≠ a := fun h => ha (h ▸ x.2)
          simp [hne]
      right_inv := fun y => by
        by_cases h : y.val = a
        · simp [h]; exact Subtype.ext h.symm
        · simp [h] }
  rw [← Equiv.prod_comp e, Fintype.prod_option]; rfl

private lemma prod_subtype_pair {α : Type} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (f : ↥({a, b} : Finset α) → ℝ) :
    (∏ x : ↥({a, b} : Finset α), f x) =
      f ⟨a, Finset.mem_insert_self a {b}⟩ * f ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩ := by
  rw [prod_subtype_insert (Finset.notMem_singleton.mpr hab), prod_subtype_singleton]

private lemma prod_subtype_image {α β : Type} [DecidableEq α] [DecidableEq β]
    {g : α → β} (hg : Function.Injective g) (s : Finset α) (f : ↥(s.image g) → ℝ) :
    (∏ y : ↥(s.image g), f y) =
      ∏ x : ↥s, f ⟨g x.val, Finset.mem_image_of_mem g x.2⟩ := by
  refine Finset.prod_bij (fun y _ => ⟨(Finset.mem_image.mp y.2).choose, (Finset.mem_image.mp y.2).choose_spec.1⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun y₁ _ y₂ _ h => by
      have h1 := (Finset.mem_image.mp y₁.2).choose_spec.2
      have h2 := (Finset.mem_image.mp y₂.2).choose_spec.2
      exact Subtype.ext (h1.symm.trans ((congrArg g (Subtype.mk.inj h)).trans h2)))
    (fun x _ => ⟨⟨g x.val, Finset.mem_image_of_mem g x.2⟩, Finset.mem_univ _,
      Subtype.ext (hg (Finset.mem_image.mp (Finset.mem_image_of_mem g x.2)).choose_spec.2)⟩)
    (fun y _ => by congr 1; exact Subtype.ext (Finset.mem_image.mp y.2).choose_spec.2.symm)

private lemma prod_univ_subtype {α : Type} [Fintype α] (f : α → ℝ) :
    (∏ x : α, f x) = ∏ x : (Finset.univ : Finset α), f x.val :=
  (Finset.prod_coe_sort (Finset.univ : Finset α) f).symm

/-! #### 3.1: Embedding `tnCyclicTNGenInv` (Levels 6–7 & ALL `L`-cycles) into `tnHyperGenInv` -/

private def cyclicArcE {L : ℕ} (r : Fin (L + 1)) (len : ℕ) : Finset (Fin (L + 1)) :=
  (Finset.range len).image (fun t => r + finNat L t)

private def cyclicInc (L : ℕ) (r : Fin (L + 1)) : Finset (Fin (L + 1)) :=
  {r, r + 1}

private lemma cyclic_fin_add_inj {L : ℕ} (r : Fin (L + 1)) {a b : ℕ}
    (ha : a < L + 1) (hb : b < L + 1) (heq : r + finNat L a = r + finNat L b) : a = b := by
  have h1 : finNat L a = finNat L b := add_left_cancel heq
  have h2 := congrArg Fin.val h1
  rwa [finNat_val_of_lt ha, finNat_val_of_lt hb] at h2

private lemma cyclicArcE_biUnion_inc {L : ℕ} (r : Fin (L + 1)) {len : ℕ} (hlen1 : 1 ≤ len) :
    (cyclicArcE r len).biUnion (cyclicInc L) =
      (Finset.range (len + 1)).image (fun t => r + finNat L t) := by
  ext s
  simp only [cyclicArcE, cyclicInc, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl | rfl⟩
    · exact ⟨t, by omega, rfl⟩
    · exact ⟨t + 1, by omega, by rw [finNat_succ, add_assoc]⟩
  · rintro ⟨t, ht, rfl⟩
    by_cases ht0 : t = 0
    · subst ht0; exact ⟨r + finNat L 0, ⟨0, by omega, rfl⟩, Or.inl rfl⟩
    · refine ⟨r + finNat L (t - 1), ⟨t - 1, by omega, rfl⟩, Or.inr ?_⟩
      have h1 : t - 1 + 1 = t := by omega
      rw [add_assoc, ← finNat_succ, h1]

private lemma cyclicArcE_sdiff_endpoints {L : ℕ} (r : Fin (L + 1)) {len : ℕ}
    (hlen1 : 1 ≤ len) (hlenL : len ≤ L) :
    ((cyclicArcE r len).biUnion (cyclicInc L)) \ {r, r + finNat L len} =
      (Finset.range (len - 1)).image (fun t => r + finNat L (t + 1)) := by
  rw [cyclicArcE_biUnion_inc r hlen1]
  ext s
  simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
    Finset.mem_singleton, not_or]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hne0, hnelen⟩
    have ht0 : t ≠ 0 := fun h => hne0 (by rw [h, finNat_zero, add_zero])
    have htlen : t ≠ len := fun h => hnelen (by rw [h])
    refine ⟨t - 1, by omega, ?_⟩
    have : t - 1 + 1 = t := by omega
    rw [this]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨t + 1, by omega, rfl⟩, ?_, ?_⟩
    · intro heq
      have h0 : r + finNat L (t + 1) = r + finNat L 0 := by rw [finNat_zero, add_zero]; exact heq
      have := cyclic_fin_add_inj r (by omega) (by omega) h0
      omega
    · intro heq
      have := cyclic_fin_add_inj r (by omega) (by omega) heq
      omega

private lemma cyclic_hyperTNEntails {L : ℕ} (hL : 1 ≤ L)
    (𝒜 : Finset (Fin (L + 1) × ℕ))
    (h𝒜_bounds : ∀ a ∈ 𝒜, 1 ≤ a.2 ∧ a.2 ≤ L)
    (hDeriv : QuiverTNGenInvDerivable
      { w | ∃ a ∈ 𝒜, w = cycleWord L a.1 a.2 } (cycleWord L 0 (L + 1))) :
    HyperTNEntails (cyclicInc L)
      (𝒜.image (fun a => (cyclicArcE a.1 a.2, ({a.1, a.1 + finNat L a.2} : Finset (Fin (L + 1)))))) := by
  intro Dom _ _ T₁ T₂ hPrem
  let Tot := Σ r : Fin (L + 1), Dom r
  have hr_ne_succ : ∀ r : Fin (L + 1), r ≠ r + 1 := fun r h => by
    have h0 : (0 : Fin (L + 1)) = 1 := by simpa using congrArg (fun x => x - r) h
    have hval := congrArg Fin.val h0
    rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L + 1)] at hval
    exact Nat.zero_ne_one hval
  let embM : (∀ r : Fin (L + 1), HNTensor Dom (cyclicInc L r)) → Fin (L + 1) → Matrix Tot Tot ℝ :=
    fun T r => Matrix.of fun p q =>
      if h1 : p.1 = r then
        if h2 : q.1 = r + 1 then
          T r (fun l =>
            if hl : l.val = r then cast (congrArg Dom (h1.trans hl.symm)) p.2
            else
              have hl2 : l.val = r + 1 := by
                have hm := l.2; simp only [cyclicInc, Finset.mem_insert, Finset.mem_singleton] at hm
                exact hm.resolve_left hl
              cast (congrArg Dom (h2.trans hl2.symm)) q.2)
        else 0
      else 0
  have hword_arc : ∀ (T : ∀ r : Fin (L + 1), HNTensor Dom (cyclicInc L r))
      (r : Fin (L + 1)) (len : ℕ), 1 ≤ len → len ≤ L → ∀ (p q : Tot),
      evalWord (embM T) (cycleWord L r len) p q =
        if h1 : p.1 = r then
          if h2 : q.1 = r + finNat L len then
            evalSubTN (cyclicInc L) T (cyclicArcE r len) {r, r + finNat L len} (fun l =>
              if hl : l.val = r then cast (congrArg Dom (h1.trans hl.symm)) p.2
              else
                have hl2 : l.val = r + finNat L len := by
                  have hm := l.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                  exact hm.resolve_left hl
                cast (congrArg Dom (h2.trans hl2.symm)) q.2)
          else 0
        else 0 := by
    intro T r len hlen1 hlenL
    induction len with
    | zero => omega
    | succ len ih =>
      intro p q
      cases len with
      | zero =>
        have hcw : cycleWord L r 1 = [r] := by simp [cycleWord, finNat_zero]
        have h1eq : r + finNat L 1 = r + 1 := by rw [finNat_one]
        have hE1 : cyclicArcE r 1 = {r} := by simp [cyclicArcE, finNat_zero]
        have hsdiff : (cyclicArcE r 1).biUnion (cyclicInc L) \ {r, r + finNat L 1} = ∅ := by
          rw [cyclicArcE_sdiff_endpoints r le_rfl hL]; simp
        rw [hcw, evalWord, List.map_singleton, List.prod_singleton]
        dsimp only [embM, Matrix.of_apply]
        by_cases h1 : p.1 = r
        · by_cases h2 : q.1 = r + 1
          · have h2' : q.1 = r + finNat L 1 := h2.trans h1eq.symm
            rw [dite_eq_left h1, dite_eq_left h1, dite_eq_left h2, dite_eq_left h2']
            unfold evalSubTN
            rw [← Equiv.sum_comp (equivLeg (Dom := Dom) hsdiff).symm]
            have huniq : (Finset.univ : Finset (LegAssign Dom ∅)) = {emptyLegAssign} := by
              ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
              funext l; exact False.elim (Finset.notMem_empty l.val l.2)
            rw [huniq, Finset.sum_singleton, prod_subtype_eq hE1, prod_subtype_singleton]
            apply congrArg (T r); funext l
            have hlO : l.val ∈ ({r, r + finNat L 1} : Finset (Fin (L + 1))) := by
              rw [h1eq]; exact l.2
            simp only [hlO, ↓reduceDIte]
          · have h2' : ¬ (q.1 = r + finNat L 1) := fun h => h2 (h.trans h1eq)
            simp [h1, h2, h2']
        · simp [h1]
      | succ k =>
        set m := k + 1
        have hm1 : 1 ≤ m := Nat.succ_pos k
        have hmL : m ≤ L := by omega
        have hm_lt : m < L + 1 := by omega
        have hstep_word : cycleWord L r (m + 1) = cycleWord L r m ++ [r + finNat L m] := rfl
        rw [hstep_word, evalWord_append, evalWord_singleton, Matrix.mul_apply]
        have hsum_z : (∑ z : Tot, evalWord (embM T) (cycleWord L r m) p z *
            embM T (r + finNat L m) z q) =
            ∑ xm : Dom (r + finNat L m),
              evalWord (embM T) (cycleWord L r m) p ⟨r + finNat L m, xm⟩ *
              embM T (r + finNat L m) ⟨r + finNat L m, xm⟩ q := by
          rw [Fintype.sum_sigma, Finset.sum_eq_single (r + finNat L m)]
          · intro s _ hsne; apply Finset.sum_eq_zero; intro xs _; simp [embM, hsne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum_z]
        have hrm1 : (r + finNat L m) + 1 = r + finNat L (m + 1) := by rw [finNat_succ L m, add_assoc]
        by_cases h1 : p.1 = r
        · by_cases h2 : q.1 = r + finNat L (m + 1)
          · simp only [h1, h2, ↓reduceDIte]
            have h2' : q.1 = (r + finNat L m) + 1 := h2.trans hrm1.symm
            have hsdiff_m1 := cyclicArcE_sdiff_endpoints r (by omega : 1 ≤ m + 1) hlenL
            have hsdiff_m := cyclicArcE_sdiff_endpoints r hm1 hmL
            have hW_split : ((cyclicArcE r (m + 1)).biUnion (cyclicInc L)) \ {r, r + finNat L (m + 1)} =
                {r + finNat L m} ∪ (((cyclicArcE r m).biUnion (cyclicInc L)) \ {r, r + finNat L m}) := by
              rw [hsdiff_m1, hsdiff_m]
              have hsub1 : m + 1 - 1 = (m - 1) + 1 := by omega
              rw [hsub1, Finset.range_add_one, Finset.image_insert]
              have hm_eq : m - 1 + 1 = m := by omega
              rw [hm_eq, Finset.insert_eq]
            have hW_disj : Disjoint ({r + finNat L m} : Finset (Fin (L + 1)))
                (((cyclicArcE r m).biUnion (cyclicInc L)) \ {r, r + finNat L m}) := by
              rw [hsdiff_m, Finset.disjoint_singleton_left]
              intro hmem
              rcases Finset.mem_image.mp hmem with ⟨t, ht, hteq⟩
              have ht_lt : t < m - 1 := Finset.mem_range.mp ht
              have := cyclic_fin_add_inj r (by omega) hm_lt hteq
              omega
            have hE_split : cyclicArcE r (m + 1) = insert (r + finNat L m) (cyclicArcE r m) := by
              unfold cyclicArcE; rw [Finset.range_add_one, Finset.image_insert]
            have hE_not : r + finNat L m ∉ cyclicArcE r m := by
              intro hmem; rcases Finset.mem_image.mp hmem with ⟨t, ht, hteq⟩
              have ht_lt : t < m := Finset.mem_range.mp ht
              have := cyclic_fin_add_inj r (by omega) hm_lt hteq
              omega
            symm; unfold evalSubTN
            rw [← Equiv.sum_comp (equivLeg (Dom := Dom) hW_split).symm,
              ← Equiv.sum_comp (splitLeg hW_disj).symm, Fintype.sum_prod_type,
              ← Equiv.sum_comp (eqSingLeg (Dom := Dom) (r + finNat L m)).symm]
            apply Finset.sum_congr rfl; intro xm _
            rw [ih hm1 hmL p ⟨r + finNat L m, xm⟩]
            simp only [h1, ↓reduceDIte]
            dsimp only [embM, Matrix.of_apply]
            simp only [h2', ↓reduceDIte]
            unfold evalSubTN; rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro wprev _
            rw [prod_subtype_eq hE_split, prod_subtype_insert hE_not, mul_comm]
            have hne_0m : r ≠ r + finNat L m := fun h => by
              have h0 : r + finNat L 0 = r + finNat L m := by rw [finNat_zero, add_zero]; exact h
              have := cyclic_fin_add_inj r (by omega) hm_lt h0; omega
            have hne_m_end : r + finNat L m ≠ r + finNat L (m + 1) := fun h => by
              have := cyclic_fin_add_inj r hm_lt (by omega) h; omega
            have hne_0_end : r ≠ r + finNat L (m + 1) := fun h => by
              have h0 : r + finNat L 0 = r + finNat L (m + 1) := by rw [finNat_zero, add_zero]; exact h
              have := cyclic_fin_add_inj r (by omega) (by omega) h0; omega
            congr 1
            · apply Finset.prod_congr rfl; intro e _
              apply congrArg (T e.val); funext l
              dsimp only [equivLeg, splitLeg, castLeg, mergeLeg, eqSingLeg, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
              have hl_ne_end : l.val ≠ r + finNat L (m + 1) := by
                rcases Finset.mem_image.mp e.2 with ⟨t, ht, het⟩
                have ht_lt : t < m := Finset.mem_range.mp ht
                have hm : l.val ∈ cyclicInc L (r + finNat L t) := by rw [het]; exact l.2
                simp only [cyclicInc, Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with hlt | hlt
                · intro h; rw [hlt] at h
                  have := cyclic_fin_add_inj r (by omega) (by omega) h; omega
                · intro h; rw [hlt, add_assoc, ← finNat_succ] at h
                  have := cyclic_fin_add_inj r (by omega) (by omega) h; omega
              by_cases hlr : l.val = r
              · simp [hlr]
              · by_cases hlm : l.val = r + finNat L m
                · have hlNotO1 : l.val ∉ ({r, r + finNat L (m + 1)} : Finset (Fin (L + 1))) := by
                    simp [hlr, hl_ne_end]
                  have hlO2 : l.val ∈ ({r, r + finNat L m} : Finset (Fin (L + 1))) := by simp [hlm]
                  simp only [hlNotO1, hlO2, ↓reduceDIte]
                  simp [hlm, hne_0m.symm]
                · have hlNotO1 : l.val ∉ ({r, r + finNat L (m + 1)} : Finset (Fin (L + 1))) := by
                    simp [hlr, hl_ne_end]
                  have hlNotO2 : l.val ∉ ({r, r + finNat L m} : Finset (Fin (L + 1))) := by
                    simp [hlr, hlm]
                  simp [hlNotO1, hlNotO2, hlm]
            · apply congrArg (T (r + finNat L m)); funext l
              dsimp only [equivLeg, splitLeg, castLeg, mergeLeg, eqSingLeg, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
              by_cases hlm : l.val = r + finNat L m
              · have hlNotO1 : l.val ∉ ({r, r + finNat L (m + 1)} : Finset (Fin (L + 1))) := by
                  rw [hlm]; simp [hne_0m.symm, hne_m_end]
                simp only [hlNotO1, ↓reduceDIte]
                simp [hlm]
              · have hlm1 : l.val = (r + finNat L m) + 1 := by
                  have hm := l.2; simp only [cyclicInc, Finset.mem_insert, Finset.mem_singleton] at hm
                  exact hm.resolve_left hlm
                have hlEnd : l.val = r + finNat L (m + 1) := hlm1.trans hrm1
                have hlO1 : l.val ∈ ({r, r + finNat L (m + 1)} : Finset (Fin (L + 1))) := by simp [hlEnd]
                have hlNotR : l.val ≠ r := by rw [hlEnd]; exact hne_0_end.symm
                simp only [hlO1, ↓reduceDIte, hlNotR, hlm]
          · have h2' : ¬ (q.1 = (r + finNat L m) + 1) := fun h => h2 (h.trans hrm1)
            simp only [h1, h2, ↓reduceDIte]
            apply Finset.sum_eq_zero; intro xm _; simp [embM, h2']
        · simp only [h1, ↓reduceDIte]
          apply Finset.sum_eq_zero; intro xm _
          rw [ih hm1 hmL p ⟨r + finNat L m, xm⟩]; simp [h1]
  have hfull_trace : ∀ (T : ∀ r : Fin (L + 1), HNTensor Dom (cyclicInc L r)),
      evalFullTN (cyclicInc L) T ∅ emptyLegAssign = (evalWord (embM T) (cycleWord L 0 (L + 1))).trace := by
    intro T
    let fL : Fin (L + 1) := finNat L L
    have hstep_full : cycleWord L 0 (L + 1) = cycleWord L 0 L ++ [fL] := by simp [cycleWord, fL]
    have hL1 : fL + 1 = (0 : Fin (L + 1)) := by
      rw [← finNat_succ L L]; exact Fin.ext (Nat.mod_self (L + 1))
    have hne_0L : (0 : Fin (L + 1)) ≠ fL := fun h => by
      have h0 : (0 : Fin (L + 1)) + finNat L 0 = (0 : Fin (L + 1)) + finNat L L := by
        simpa [finNat_zero] using h
      have := cyclic_fin_add_inj 0 (by omega) (by omega) h0; omega
    have htr : (evalWord (embM T) (cycleWord L 0 (L + 1))).trace =
        ∑ x0 : Dom 0, ∑ xL : Dom fL,
          evalSubTN (cyclicInc L) T (cyclicArcE 0 L) {0, fL} (fun l =>
            if hl : l.val = 0 then cast (congrArg Dom hl.symm) x0
            else
              have hl2 : l.val = fL := by
                have hm := l.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                exact hm.resolve_left hl
              cast (congrArg Dom hl2.symm) xL) *
          T fL (fun l =>
            if hl : l.val = fL then cast (congrArg Dom hl.symm) xL
            else
              have hl2 : l.val = fL + 1 := by
                have hm := l.2; simp only [cyclicInc, Finset.mem_insert, Finset.mem_singleton] at hm
                exact hm.resolve_left hl
              cast (congrArg Dom (hL1.symm.trans hl2.symm)) x0) := by
      rw [hstep_full, evalWord_append, evalWord_singleton]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      rw [Fintype.sum_sigma, Finset.sum_eq_single (0 : Fin (L + 1))]
      · apply Finset.sum_congr rfl; intro x0 _
        rw [Fintype.sum_sigma, Finset.sum_eq_single fL]
        · apply Finset.sum_congr rfl; intro xL _
          rw [hword_arc T 0 L hL le_rfl ⟨0, x0⟩ ⟨fL, xL⟩]
          have h0L : (0 : Fin (L + 1)) + finNat L L = fL := zero_add fL
          have h0_eq : (0 : Fin (L + 1)) = fL + 1 := hL1.symm
          rw [dite_eq_left rfl, dite_eq_left h0L.symm]
          dsimp only [embM, Matrix.of_apply]
          rw [dite_eq_left rfl, dite_eq_left h0_eq]
          congr 1
          · have hgen : ∀ (s : Fin (L + 1)) (hs : s = fL),
                evalSubTN (cyclicInc L) T (cyclicArcE 0 L) {0, s} (fun l =>
                  if hl : l.val = 0 then cast (congrArg Dom (rfl.trans hl.symm)) x0
                  else
                    have hl2 : l.val = s := by
                      have hm := l.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                      exact hm.resolve_left hl
                    cast (congrArg Dom (hs.symm.trans hl2.symm)) xL) =
                evalSubTN (cyclicInc L) T (cyclicArcE 0 L) {0, fL} (fun l =>
                  if hl : l.val = 0 then cast (congrArg Dom hl.symm) x0
                  else
                    have hl2 : l.val = fL := by
                      have hm := l.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                      exact hm.resolve_left hl
                    cast (congrArg Dom hl2.symm) xL) := by
              intro s hs; subst hs; rfl
            exact hgen ((0 : Fin (L + 1)) + finNat L L) h0L
        · intro s _ hsne; apply Finset.sum_eq_zero; intro xs _; simp [embM, hsne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro s _ hsne; apply Finset.sum_eq_zero; intro xs _; apply Finset.sum_eq_zero; intro z _
        rw [hword_arc T 0 L hL le_rfl ⟨s, xs⟩ z]; simp [hsne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [htr]
    have hE_full : (Finset.univ : Finset (Fin (L + 1))) = insert fL (cyclicArcE 0 L) := by
      ext s; simp only [Finset.mem_univ, Finset.mem_insert, cyclicArcE, Finset.mem_image,
        Finset.mem_range, zero_add, true_iff]
      by_cases hs : s.val = L
      · left; exact Fin.ext (by rw [hs, finNat_val_of_lt (Nat.lt_succ_self L)])
      · right; exact ⟨s.val, by omega, Fin.ext (finNat_val_of_lt s.2)⟩
    have hE_not : fL ∉ cyclicArcE 0 L := by
      intro hmem; rcases Finset.mem_image.mp hmem with ⟨t, ht, hteq⟩
      have ht_lt : t < L := Finset.mem_range.mp ht
      have h0 : (0 : Fin (L + 1)) + finNat L t = (0 : Fin (L + 1)) + finNat L L := by simpa using hteq
      have := cyclic_fin_add_inj 0 (by omega) (by omega) h0; omega
    have hcov : (Finset.univ : Finset (Fin (L + 1))).biUnion (cyclicInc L) = Finset.univ := by
      ext s; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact ⟨s, Finset.mem_insert_self _ _⟩
    have hW_full : ((Finset.univ : Finset (Fin (L + 1))).biUnion (cyclicInc L)) \ ∅ =
        ({0, fL} : Finset (Fin (L + 1))) ∪ (((cyclicArcE 0 L).biUnion (cyclicInc L)) \ {0, fL}) := by
      have hs0 := cyclicArcE_sdiff_endpoints 0 hL le_rfl
      simp only [zero_add] at hs0
      rw [Finset.sdiff_empty, hcov, hs0]
      ext s; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_range, true_iff]
      by_cases hs0' : s.val = 0
      · left; left; exact Fin.ext hs0'
      · by_cases hsL : s.val = L
        · left; right; exact Fin.ext (by rw [hsL, finNat_val_of_lt (Nat.lt_succ_self L)])
        · right; refine ⟨s.val - 1, by omega, ?_⟩
          have h1 : s.val - 1 + 1 = s.val := by omega
          rw [h1]; exact Fin.ext (finNat_val_of_lt s.2)
    have hW_disj : Disjoint ({0, fL} : Finset (Fin (L + 1)))
        (((cyclicArcE 0 L).biUnion (cyclicInc L)) \ {0, fL}) :=
      Finset.disjoint_sdiff
    unfold evalFullTN evalSubTN
    rw [← Equiv.sum_comp (equivLeg (Dom := Dom) hW_full).symm,
      ← Equiv.sum_comp (splitLeg hW_disj).symm, Fintype.sum_prod_type]
    let eqPair : LegAssign Dom ({0, fL} : Finset (Fin (L + 1))) ≃ Dom 0 × Dom fL :=
      { toFun := fun f => (f ⟨0, Finset.mem_insert_self _ _⟩,
                           f ⟨fL, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
        invFun := fun p l =>
          if hl : l.val = 0 then cast (congrArg Dom hl.symm) p.1
          else
            have hl2 : l.val = fL := by
              have hm := l.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              exact hm.resolve_left hl
            cast (congrArg Dom hl2.symm) p.2
        left_inv := fun f => by
          funext l
          have hm := l.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h0 | hL'
          · simp only [h0, ↓reduceDIte]
            exact cast_leg_val f h0.symm (Finset.mem_insert_self _ _) l.2
          · have hnot0 : l.val ≠ 0 := by rw [hL']; exact hne_0L.symm
            simp only [hnot0, ↓reduceDIte]
            exact cast_leg_val f hL'.symm (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) l.2
        right_inv := fun p => Prod.ext (by simp) (by simp [hne_0L.symm]) }
    rw [← Equiv.sum_comp eqPair.symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro x0 _
    apply Finset.sum_congr rfl; intro xL _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro w _
    rw [prod_subtype_eq hE_full, prod_subtype_insert hE_not]
    conv_lhs => rw [mul_comm]
    apply congrArg₂ (· * ·)
    · apply Finset.prod_congr rfl; intro e _
      apply congrArg (T e.val); funext l
      dsimp only [equivLeg, splitLeg, castLeg, mergeLeg, eqPair, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
      by_cases hlO : l.val ∈ ({0, fL} : Finset (Fin (L + 1)))
      · simp [hlO]
      · simp [hlO]
    · apply congrArg (T fL); funext l
      dsimp only [equivLeg, splitLeg, castLeg, mergeLeg, eqPair, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
      have hlO : l.val ∈ ({0, fL} : Finset (Fin (L + 1))) := by
        have hm := l.2; simp only [cyclicInc, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2
        · simp [h1]
        · rw [h2, hL1]; simp
      simp only [Finset.notMem_empty, ↓reduceDIte, hlO]
      by_cases hlL : l.val = fL
      · simp [hlL, hne_0L.symm]
      · have hl1 : l.val = fL + 1 := by
          have hm := l.2; simp only [cyclicInc, Finset.mem_insert, Finset.mem_singleton] at hm
          exact hm.resolve_left hlL
        have hl0 : l.val = 0 := hl1.trans hL1
        simp only [hlL, ↓reduceDIte]
        simp only [hl0, ↓reduceDIte]
  funext x
  have hx : x = emptyLegAssign := by funext l; exact False.elim (Finset.notMem_empty l.val l.2)
  rw [hx, hfull_trace T₁, hfull_trace T₂]
  refine hDeriv.sound ?_
  rintro w ⟨a, ha, rfl⟩
  ext p q
  have hbd := h𝒜_bounds a ha
  rw [hword_arc T₁ a.1 a.2 hbd.1 hbd.2 p q, hword_arc T₂ a.1 a.2 hbd.1 hbd.2 p q]
  split_ifs
  · exact congrFun (hPrem _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)) _
  · rfl
  · rfl

private lemma tnCyclicTNGenInv_toGeneral {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {L : ℕ} (hL : 1 ≤ L) {X_T P_T : Finset V}
    (F I : Fin (L + 1) → Finset V) (𝒜 : Finset (Fin (L + 1) × ℕ))
    (hX : X_T ⊆ P_T) (hFp : Finset.univ.biUnion F = P_T)
    (hFd : ∀ r s : Fin (L + 1), r ≠ s → Disjoint (F r) (F s))
    (hFl : ∀ r s : Fin (L + 1), r ≠ s → NoCrossLatent G (F r) (F s))
    (hIp : Finset.univ.biUnion I = P_T \ X_T)
    (hId : ∀ r s : Fin (L + 1), r ≠ s → Disjoint (I r) (I s))
    (hIs : ∀ r : Fin (L + 1), I (r + 1) ⊆ F r ∪ F (r + 1))
    (hdep : ∀ r : Fin (L + 1), (F r ∪ paSet G (F r)) ∩ (P_T \ X_T) ⊆ I r ∪ I (r + 1))
    (h𝒜b : ∀ a ∈ 𝒜, 1 ≤ a.2 ∧ a.2 ≤ L)
    (h𝒜d : ∀ a ∈ 𝒜, GeneralTNGenInvDerivable G 𝒟 (cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2)
      (cyclicArcF F a.1 a.2))
    (hDeriv : QuiverTNGenInvDerivable { w | ∃ a ∈ 𝒜, w = cycleWord L a.1 a.2 } (cycleWord L 0 (L + 1))) :
    GeneralTNGenInvDerivable G 𝒟 X_T P_T := by
  let Prem := 𝒜.image (fun a => (cyclicArcE a.1 a.2, ({a.1, a.1 + finNat L a.2} : Finset (Fin (L + 1)))))
  refine .tnHyperGenInv F I (cyclicInc L) Prem hX hFp hFd hFl hIp hId ?_ ?_ ?_ ?_
    (.ofSignedAlg (cyclic_hyperTNEntails hL 𝒜 h𝒜b hDeriv))
  · ext s; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨s, Finset.mem_insert_self _ _⟩
  · intro r; have := hdep r; simpa [cyclicInc] using this
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    have hbd := h𝒜b a ha
    rw [cyclicArcE_sdiff_endpoints a.1 hbd.1 hbd.2]
    refine Finset.biUnion_subset.mpr fun idx hidx => ?_
    rcases Finset.mem_image.mp hidx with ⟨t, ht, rfl⟩
    have ht_lt : t < a.2 - 1 := Finset.mem_range.mp ht
    have hstep : I (a.1 + finNat L (t + 1)) ⊆ F (a.1 + finNat L t) ∪ F (a.1 + finNat L (t + 1)) := by
      have heq : a.1 + finNat L (t + 1) = (a.1 + finNat L t) + 1 := by rw [finNat_succ, add_assoc]
      rw [heq]; exact hIs (a.1 + finNat L t)
    refine hstep.trans (Finset.union_subset ?_ ?_)
    · exact Finset.subset_biUnion_of_mem F (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩)
    · exact Finset.subset_biUnion_of_mem F (Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr (by omega), rfl⟩)
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    have hbd := h𝒜b a ha
    rw [cyclicArcE_sdiff_endpoints a.1 hbd.1 hbd.2]
    exact h𝒜d a ha

/-! #### 3.2: Embedding `tnGenMCT` (Level-2 `MCT`) into `tnHyperGenInv` via **Axiom 3 (`GenInvTNTraceEq`)**! -/

private def mctInc : Fin 4 → Finset (Fin 11)
  | 0 => {0, 1, 2, 7, 8}
  | 1 => {0, 3, 4, 7}
  | 2 => {3, 5, 6, 7, 9}
  | 3 => {1, 5, 7, 8, 9, 10}

private def mctPremises : Finset (Finset (Fin 4) × Finset (Fin 11)) :=
  {({0, 1}, {1, 3, 7, 8}), ({1, 2}, {0, 5, 7, 9}), ({0, 1, 2}, {1, 5, 7, 8, 9}), ({0, 2, 3}, {0, 3, 7})}

set_option maxHeartbeats 800000 in
private lemma mct_genInvTNTraceEq : GenInvTNTraceEq mctInc mctPremises := by
  intro Dom _ _ T₁ T₂ hPrem
  let Midx := Dom 7 × (Dom 1 × Dom 8)
  let Nidx := Dom 7 × (Dom 5 × Dom 9)
  let mk0 : Dom 0 → Dom 1 → Dom 2 → Dom 7 → Dom 8 → LegAssign Dom (mctInc 0) :=
    fun x0 x1 x2 x7 x8 l =>
      match l with
      | ⟨0, _⟩ => x0 | ⟨1, _⟩ => x1 | ⟨2, _⟩ => x2 | ⟨7, _⟩ => x7 | ⟨8, _⟩ => x8
      | ⟨3, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ | ⟨6, h⟩ | ⟨9, h⟩ | ⟨10, h⟩ => absurd h (by decide)
  let mk1 : Dom 0 → Dom 3 → Dom 4 → Dom 7 → LegAssign Dom (mctInc 1) :=
    fun x0 x3 x4 x7 l =>
      match l with
      | ⟨0, _⟩ => x0 | ⟨3, _⟩ => x3 | ⟨4, _⟩ => x4 | ⟨7, _⟩ => x7
      | ⟨1, h⟩ | ⟨2, h⟩ | ⟨5, h⟩ | ⟨6, h⟩ | ⟨8, h⟩ | ⟨9, h⟩ | ⟨10, h⟩ => absurd h (by decide)
  let mk2 : Dom 3 → Dom 5 → Dom 6 → Dom 7 → Dom 9 → LegAssign Dom (mctInc 2) :=
    fun x3 x5 x6 x7 x9 l =>
      match l with
      | ⟨3, _⟩ => x3 | ⟨5, _⟩ => x5 | ⟨6, _⟩ => x6 | ⟨7, _⟩ => x7 | ⟨9, _⟩ => x9
      | ⟨0, h⟩ | ⟨1, h⟩ | ⟨2, h⟩ | ⟨4, h⟩ | ⟨8, h⟩ | ⟨10, h⟩ => absurd h (by decide)
  let mk3 : Dom 1 → Dom 5 → Dom 7 → Dom 8 → Dom 9 → Dom 10 → LegAssign Dom (mctInc 3) :=
    fun x1 x5 x7 x8 x9 x10 l =>
      match l with
      | ⟨1, _⟩ => x1 | ⟨5, _⟩ => x5 | ⟨7, _⟩ => x7 | ⟨8, _⟩ => x8 | ⟨9, _⟩ => x9 | ⟨10, _⟩ => x10
      | ⟨0, h⟩ | ⟨2, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ | ⟨6, h⟩ => absurd h (by decide)
  let B : (∀ e : Fin 4, HNTensor Dom (mctInc e)) → Dom 7 → Matrix (Dom 1 × Dom 8) (Dom 0) ℝ :=
    fun T s => Matrix.of fun p x0 => ∑ x2 : Dom 2, T 0 (mk0 x0 p.1 x2 s p.2)
  let C : (∀ e : Fin 4, HNTensor Dom (mctInc e)) → Dom 7 → Matrix (Dom 0) (Dom 3) ℝ :=
    fun T s => Matrix.of fun x0 x3 => ∑ x4 : Dom 4, T 1 (mk1 x0 x3 x4 s)
  let D : (∀ e : Fin 4, HNTensor Dom (mctInc e)) → Dom 7 → Matrix (Dom 3) (Dom 5 × Dom 9) ℝ :=
    fun T s => Matrix.of fun x3 q => ∑ x6 : Dom 6, T 2 (mk2 x3 q.1 x6 s q.2)
  let V : (∀ e : Fin 4, HNTensor Dom (mctInc e)) → Dom 7 → Matrix (Dom 5 × Dom 9) (Dom 1 × Dom 8) ℝ :=
    fun T s => Matrix.of fun q p => ∑ x10 : Dom 10, T 3 (mk3 p.1 q.1 s p.2 q.2 x10)
  have hBC_eval : ∀ (T : ∀ e : Fin 4, HNTensor Dom (mctInc e)) (s : Dom 7) (p : Dom 1 × Dom 8) (x3 : Dom 3),
      (B T s * C T s) p x3 = evalSubTN mctInc T {0, 1} {1, 3, 7, 8} (fun l =>
        match l with
        | ⟨1, _⟩ => p.1 | ⟨3, _⟩ => x3 | ⟨7, _⟩ => s | ⟨8, _⟩ => p.2
        | ⟨0, h⟩ | ⟨2, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ | ⟨6, h⟩ | ⟨9, h⟩ | ⟨10, h⟩ => absurd h (by decide)) := by
    intro T s p x3
    have hW : (({0, 1} : Finset (Fin 4)).biUnion mctInc) \ {1, 3, 7, 8} = {0, 2, 4} := by decide
    unfold evalSubTN
    rw [← Equiv.sum_comp (equivLeg (Dom := Dom) hW).symm]
    let eq024 : LegAssign Dom ({0, 2, 4} : Finset (Fin 11)) ≃ Dom 0 × Dom 2 × Dom 4 :=
      { toFun := fun f => (f ⟨0, by decide⟩, f ⟨2, by decide⟩, f ⟨4, by decide⟩)
        invFun := fun q l => match l with
          | ⟨0, _⟩ => q.1 | ⟨2, _⟩ => q.2.1 | ⟨4, _⟩ => q.2.2
          | ⟨1, h⟩ | ⟨3, h⟩ | ⟨5, h⟩ | ⟨6, h⟩ | ⟨7, h⟩ | ⟨8, h⟩ | ⟨9, h⟩ | ⟨10, h⟩ => absurd h (by decide)
        left_inv := fun f => by
          funext ⟨v, hv⟩
          fin_cases v <;> first | rfl | exact absurd hv (by decide)
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [← Equiv.sum_comp eq024.symm, Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, B, C, Matrix.of_apply]
    apply Finset.sum_congr rfl; intro x0 _
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro x2 _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x4 _
    rw [prod_subtype_pair (by decide : (0 : Fin 4) ≠ 1)]
    congr 1
    · apply congrArg (T 0); funext ⟨v, hv⟩
      fin_cases v <;> first | exact absurd hv (by decide) | (dsimp only [mk0, equivLeg, eq024]; simp [castLeg])
    · apply congrArg (T 1); funext ⟨v, hv⟩
      fin_cases v <;> first | exact absurd hv (by decide) | (dsimp only [mk1, equivLeg, eq024]; simp [castLeg])
  have hCD_eval : ∀ (T : ∀ e : Fin 4, HNTensor Dom (mctInc e)) (s : Dom 7) (x0 : Dom 0) (q : Dom 5 × Dom 9),
      (C T s * D T s) x0 q = evalSubTN mctInc T {1, 2} {0, 5, 7, 9} (fun l =>
        match l with
        | ⟨0, _⟩ => x0 | ⟨5, _⟩ => q.1 | ⟨7, _⟩ => s | ⟨9, _⟩ => q.2
        | ⟨1, h⟩ | ⟨2, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ | ⟨6, h⟩ | ⟨8, h⟩ | ⟨10, h⟩ => absurd h (by decide)) := by
    intro T s x0 q
    have hW : (({1, 2} : Finset (Fin 4)).biUnion mctInc) \ {0, 5, 7, 9} = {3, 4, 6} := by decide
    unfold evalSubTN
    rw [← Equiv.sum_comp (equivLeg (Dom := Dom) hW).symm]
    let eq346 : LegAssign Dom ({3, 4, 6} : Finset (Fin 11)) ≃ Dom 3 × Dom 4 × Dom 6 :=
      { toFun := fun f => (f ⟨3, by decide⟩, f ⟨4, by decide⟩, f ⟨6, by decide⟩)
        invFun := fun r l => match l with
          | ⟨3, _⟩ => r.1 | ⟨4, _⟩ => r.2.1 | ⟨6, _⟩ => r.2.2
          | ⟨0, h⟩ | ⟨1, h⟩ | ⟨2, h⟩ | ⟨5, h⟩ | ⟨7, h⟩ | ⟨8, h⟩ | ⟨9, h⟩ | ⟨10, h⟩ => absurd h (by decide)
        left_inv := fun f => by
          funext ⟨v, hv⟩
          fin_cases v <;> first | rfl | exact absurd hv (by decide)
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [← Equiv.sum_comp eq346.symm, Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, C, D, Matrix.of_apply]
    apply Finset.sum_congr rfl; intro x3 _
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro x4 _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x6 _
    rw [prod_subtype_pair (by decide : (1 : Fin 4) ≠ 2)]
    congr 1
    · apply congrArg (T 1); funext ⟨v, hv⟩
      fin_cases v <;> first | exact absurd hv (by decide) | (dsimp only [mk1, equivLeg, eq346]; simp [castLeg])
    · apply congrArg (T 2); funext ⟨v, hv⟩
      fin_cases v <;> first | exact absurd hv (by decide) | (dsimp only [mk2, equivLeg, eq346]; simp [castLeg])
  have hBCD_eval : ∀ (T : ∀ e : Fin 4, HNTensor Dom (mctInc e)) (s : Dom 7) (p : Dom 1 × Dom 8) (q : Dom 5 × Dom 9),
      (B T s * C T s * D T s) p q = evalSubTN mctInc T {0, 1, 2} {1, 5, 7, 8, 9} (fun l =>
        match l with
        | ⟨1, _⟩ => p.1 | ⟨5, _⟩ => q.1 | ⟨7, _⟩ => s | ⟨8, _⟩ => p.2 | ⟨9, _⟩ => q.2
        | ⟨0, h⟩ | ⟨2, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ | ⟨6, h⟩ | ⟨10, h⟩ => absurd h (by decide)) := by
    intro T s p q
    have hW : (({0, 1, 2} : Finset (Fin 4)).biUnion mctInc) \ {1, 5, 7, 8, 9} = {0, 2, 3, 4, 6} := by decide
    unfold evalSubTN
    rw [← Equiv.sum_comp (equivLeg (Dom := Dom) hW).symm]
    let eq5 : LegAssign Dom ({0, 2, 3, 4, 6} : Finset (Fin 11)) ≃ Dom 3 × Dom 0 × Dom 2 × Dom 4 × Dom 6 :=
      { toFun := fun f => (f ⟨3, by decide⟩, f ⟨0, by decide⟩, f ⟨2, by decide⟩, f ⟨4, by decide⟩, f ⟨6, by decide⟩)
        invFun := fun r l => match l with
          | ⟨3, _⟩ => r.1 | ⟨0, _⟩ => r.2.1 | ⟨2, _⟩ => r.2.2.1 | ⟨4, _⟩ => r.2.2.2.1 | ⟨6, _⟩ => r.2.2.2.2
          | ⟨1, h⟩ | ⟨5, h⟩ | ⟨7, h⟩ | ⟨8, h⟩ | ⟨9, h⟩ | ⟨10, h⟩ => absurd h (by decide)
        left_inv := fun f => by
          funext ⟨v, hv⟩
          fin_cases v <;> first | rfl | exact absurd hv (by decide)
        right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
    rw [← Equiv.sum_comp eq5.symm, Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, B, C, D, Matrix.of_apply]
    apply Finset.sum_congr rfl; intro x3 _
    conv_rhs => rw [Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro x0 _
    conv_rhs => rw [Fintype.sum_prod_type]
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro x2 _
    conv_rhs => rw [Fintype.sum_prod_type]
    have hpull46 : ∀ (a : ℝ) (f4 : Dom 4 → ℝ) (f6 : Dom 6 → ℝ),
        (a * ∑ x4, f4 x4) * ∑ x6, f6 x6 = ∑ x4, ∑ x6, a * f4 x4 * f6 x6 := fun a f4 f6 => by
      rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    rw [hpull46]
    apply Finset.sum_congr rfl; intro x4 _
    apply Finset.sum_congr rfl; intro x6 _
    rw [prod_subtype_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
      prod_subtype_pair (by decide : (1 : Fin 4) ≠ 2), ← mul_assoc]
    congr 1
    · congr 1
      · apply congrArg (T 0); funext ⟨v, hv⟩
        fin_cases v <;> first | exact absurd hv (by decide) | (dsimp only [mk0, equivLeg, eq5]; simp [castLeg])
      · apply congrArg (T 1); funext ⟨v, hv⟩
        fin_cases v <;> first | exact absurd hv (by decide) | (dsimp only [mk1, equivLeg, eq5]; simp [castLeg])
    · apply congrArg (T 2); funext ⟨v, hv⟩
      fin_cases v <;> first | exact absurd hv (by decide) | (dsimp only [mk2, equivLeg, eq5]; simp [castLeg])
  have hDVB_eval : ∀ (T : ∀ e : Fin 4, HNTensor Dom (mctInc e)) (s : Dom 7) (x3 : Dom 3) (x0 : Dom 0),
      (D T s * V T s * B T s) x3 x0 = evalSubTN mctInc T {0, 2, 3} {0, 3, 7} (fun l =>
        match l with
        | ⟨0, _⟩ => x0 | ⟨3, _⟩ => x3 | ⟨7, _⟩ => s
        | ⟨1, h⟩ | ⟨2, h⟩ | ⟨4, h⟩ | ⟨5, h⟩ | ⟨6, h⟩ | ⟨8, h⟩ | ⟨9, h⟩ | ⟨10, h⟩ => absurd h (by decide)) := by
    intro T s x3 x0
    have hW : (({0, 2, 3} : Finset (Fin 4)).biUnion mctInc) \ {0, 3, 7} = {1, 2, 5, 6, 8, 9, 10} := by decide
    unfold evalSubTN
    rw [← Equiv.sum_comp (equivLeg (Dom := Dom) hW).symm]
    let eq7 : LegAssign Dom ({1, 2, 5, 6, 8, 9, 10} : Finset (Fin 11)) ≃
        (Dom 1 × Dom 8) × (Dom 5 × Dom 9) × Dom 6 × Dom 10 × Dom 2 :=
      { toFun := fun f => ((f ⟨1, by decide⟩, f ⟨8, by decide⟩), (f ⟨5, by decide⟩, f ⟨9, by decide⟩),
                           f ⟨6, by decide⟩, f ⟨10, by decide⟩, f ⟨2, by decide⟩)
        invFun := fun r l => match l with
          | ⟨1, _⟩ => r.1.1 | ⟨8, _⟩ => r.1.2 | ⟨5, _⟩ => r.2.1.1 | ⟨9, _⟩ => r.2.1.2
          | ⟨6, _⟩ => r.2.2.1 | ⟨10, _⟩ => r.2.2.2.1 | ⟨2, _⟩ => r.2.2.2.2
          | ⟨0, h⟩ | ⟨3, h⟩ | ⟨4, h⟩ | ⟨7, h⟩ => absurd h (by decide)
        left_inv := fun f => by
          funext ⟨v, hv⟩
          fin_cases v <;> first | rfl | exact absurd hv (by decide)
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, _, _, _⟩ => rfl }
    rw [← Equiv.sum_comp eq7.symm]
    conv_rhs => rw [Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, D, V, B, Matrix.of_apply]
    apply Finset.sum_congr rfl; intro p _
    conv_rhs => rw [Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro q _
    conv_rhs => rw [Fintype.sum_prod_type]
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro x6 _
    conv_rhs => rw [Fintype.sum_prod_type]
    have hpull102 : ∀ (a : ℝ) (f10 : Dom 10 → ℝ) (f2 : Dom 2 → ℝ),
        (a * ∑ x10, f10 x10) * ∑ x2, f2 x2 = ∑ x10, ∑ x2, a * f10 x10 * f2 x2 := fun a f10 f2 => by
      rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    rw [hpull102]
    apply Finset.sum_congr rfl; intro x10 _
    apply Finset.sum_congr rfl; intro x2 _
    rw [prod_subtype_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      prod_subtype_pair (by decide : (2 : Fin 4) ≠ 3)]
    have hmul : T 2 (mk2 x3 q.1 x6 s q.2) * T 3 (mk3 p.1 q.1 s p.2 q.2 x10) * T 0 (mk0 x0 p.1 x2 s p.2) =
        T 0 (mk0 x0 p.1 x2 s p.2) * (T 2 (mk2 x3 q.1 x6 s q.2) * T 3 (mk3 p.1 q.1 s p.2 q.2 x10)) := by ring
    rw [hmul]; congr 1
    · apply congrArg (T 0); funext ⟨v, hv⟩
      fin_cases v <;> first | exact absurd hv (by decide) | (dsimp only [mk0, equivLeg, eq7]; simp [castLeg])
    · congr 1
      · apply congrArg (T 2); funext ⟨v, hv⟩
        fin_cases v <;> first | exact absurd hv (by decide) | (dsimp only [mk2, equivLeg, eq7]; simp [castLeg])
      · apply congrArg (T 3); funext ⟨v, hv⟩
        fin_cases v <;> first | exact absurd hv (by decide) | (dsimp only [mk3, equivLeg, eq7]; simp [castLeg])
  let Cmat : (∀ e : Fin 4, HNTensor Dom (mctInc e)) → Matrix Midx Midx ℝ :=
    fun T => Matrix.of fun p q => if p.1 = q.1 then (B T p.1 * C T p.1 * D T p.1 * V T p.1) p.2 q.2 else 0
  let Xmat : (∀ e : Fin 4, HNTensor Dom (mctInc e)) → Matrix Midx Nidx ℝ :=
    fun T => Matrix.of fun p q => if p.1 = q.1 then (B T p.1 * C T p.1 * D T p.1) p.2 q.2 else 0
  let Hmat : (∀ e : Fin 4, HNTensor Dom (mctInc e)) → Matrix Nidx Nidx ℝ :=
    fun T => Matrix.of fun p q => if p.1 = q.1 then (V T p.1 * B T p.1 * C T p.1 * D T p.1) p.2 q.2 else 0
  let Ymat : (∀ e : Fin 4, HNTensor Dom (mctInc e)) → Matrix Nidx Midx ℝ :=
    fun T => Matrix.of fun p q => if p.1 = q.1 then (V T p.1) p.2 q.2 else 0
  have htr_eval : ∀ (T : ∀ e : Fin 4, HNTensor Dom (mctInc e)),
      evalFullTN mctInc T ∅ emptyLegAssign = (Cmat T).trace := by
    intro T
    have hW : ((Finset.univ : Finset (Fin 4)).biUnion mctInc) \ ∅ = Finset.univ := by decide
    unfold evalFullTN evalSubTN
    rw [← Equiv.sum_comp (equivLeg (Dom := Dom) hW).symm]
    let eqAll : LegAssign Dom (Finset.univ : Finset (Fin 11)) ≃
        Dom 7 × (Dom 1 × Dom 8) × (Dom 5 × Dom 9) × Dom 3 × Dom 0 × Dom 2 × Dom 4 × Dom 6 × Dom 10 :=
      { toFun := fun f => (f ⟨7, by decide⟩, (f ⟨1, by decide⟩, f ⟨8, by decide⟩),
                           (f ⟨5, by decide⟩, f ⟨9, by decide⟩), f ⟨3, by decide⟩, f ⟨0, by decide⟩,
                           f ⟨2, by decide⟩, f ⟨4, by decide⟩, f ⟨6, by decide⟩, f ⟨10, by decide⟩)
        invFun := fun r l => match l with
          | ⟨7, _⟩ => r.1 | ⟨1, _⟩ => r.2.1.1 | ⟨8, _⟩ => r.2.1.2
          | ⟨5, _⟩ => r.2.2.1.1 | ⟨9, _⟩ => r.2.2.1.2 | ⟨3, _⟩ => r.2.2.2.1
          | ⟨0, _⟩ => r.2.2.2.2.1 | ⟨2, _⟩ => r.2.2.2.2.2.1 | ⟨4, _⟩ => r.2.2.2.2.2.2.1
          | ⟨6, _⟩ => r.2.2.2.2.2.2.2.1 | ⟨10, _⟩ => r.2.2.2.2.2.2.2.2
        left_inv := fun f => by funext ⟨v, hv⟩; fin_cases v <;> rfl
        right_inv := fun ⟨_, ⟨_, _⟩, ⟨_, _⟩, _, _, _, _, _, _⟩ => rfl }
    rw [← Equiv.sum_comp eqAll.symm]
    conv_lhs => rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag_apply, Cmat, Matrix.of_apply, ↓reduceIte]
    conv_rhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro s _
    conv_lhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro p _
    simp only [Matrix.mul_apply, B, C, D, V, Matrix.of_apply]
    conv_lhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro q _
    have hpullAll : ∀ (f0 : Dom 0 → Dom 2 → ℝ) (f1 : Dom 0 → Dom 3 → Dom 4 → ℝ)
        (f2 : Dom 3 → Dom 6 → ℝ) (f3 : Dom 10 → ℝ),
        (∑ x3, (∑ x0, (∑ x2, f0 x0 x2) * (∑ x4, f1 x0 x3 x4)) * (∑ x6, f2 x3 x6)) * (∑ x10, f3 x10) =
        ∑ x3, ∑ x0, ∑ x2, ∑ x4, ∑ x6, ∑ x10, f0 x0 x2 * f1 x0 x3 x4 * f2 x3 x6 * f3 x10 := by
      intro f0 f1 f2 f3
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x3 _
      rw [Finset.sum_mul, Finset.sum_mul]; apply Finset.sum_congr rfl; intro x0 _
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]; apply Finset.sum_congr rfl; intro x2 _
      conv_lhs => arg 1; arg 1; rw [Finset.mul_sum]
      rw [Finset.sum_mul, Finset.sum_mul]; apply Finset.sum_congr rfl; intro x4 _
      conv_lhs => arg 1; rw [Finset.mul_sum]
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x6 _
      exact Finset.mul_sum ..
    rw [hpullAll]
    conv_lhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro x3 _
    conv_lhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro x0 _
    conv_lhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro x2 _
    conv_lhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro x4 _
    conv_lhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro x6 _
    apply Finset.sum_congr rfl; intro x10 _
    have huniv4 : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    rw [prod_subtype_eq huniv4,
      prod_subtype_insert (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))),
      prod_subtype_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      prod_subtype_pair (by decide : (2 : Fin 4) ≠ 3)]
    have hmul : T 0 (mk0 x0 p.1 x2 s p.2) * (T 1 (mk1 x0 x3 x4 s) * (T 2 (mk2 x3 q.1 x6 s q.2) * T 3 (mk3 p.1 q.1 s p.2 q.2 x10))) =
        T 0 (mk0 x0 p.1 x2 s p.2) * T 1 (mk1 x0 x3 x4 s) * T 2 (mk2 x3 q.1 x6 s q.2) * T 3 (mk3 p.1 q.1 s p.2 q.2 x10) := by ring
    rw [← hmul]; congr 1
    · apply congrArg (T 0); funext ⟨v, hv⟩
      fin_cases v <;> (dsimp only at hv ⊢; first | exact absurd hv (by decide) | (dsimp only [mk0, equivLeg, eqAll]; simp [castLeg]))
    · congr 1
      · apply congrArg (T 1); funext ⟨v, hv⟩
        fin_cases v <;> (dsimp only at hv ⊢; first | exact absurd hv (by decide) | (dsimp only [mk1, equivLeg, eqAll]; simp [castLeg]))
      · congr 1
        · apply congrArg (T 2); funext ⟨v, hv⟩
          fin_cases v <;> (dsimp only at hv ⊢; first | exact absurd hv (by decide) | (dsimp only [mk2, equivLeg, eqAll]; simp [castLeg]))
        · apply congrArg (T 3); funext ⟨v, hv⟩
          fin_cases v <;> (dsimp only at hv ⊢; first | exact absurd hv (by decide) | (dsimp only [mk3, equivLeg, eqAll]; simp [castLeg]))
  have hY : ∀ s, B T₁ s * C T₁ s = B T₂ s * C T₂ s := fun s => by
    ext p x3; rw [hBC_eval T₁, hBC_eval T₂]
    exact congrFun (hPrem ({0, 1}, {1, 3, 7, 8}) (by decide)) _
  have hX : ∀ s, C T₁ s * D T₁ s = C T₂ s * D T₂ s := fun s => by
    ext x0 q; rw [hCD_eval T₁, hCD_eval T₂]
    exact congrFun (hPrem ({1, 2}, {0, 5, 7, 9}) (by decide)) _
  have hZ : ∀ s, B T₁ s * C T₁ s * D T₁ s = B T₂ s * C T₂ s * D T₂ s := fun s => by
    ext p q; rw [hBCD_eval T₁, hBCD_eval T₂]
    exact congrFun (hPrem ({0, 1, 2}, {1, 5, 7, 8, 9}) (by decide)) _
  have hK : ∀ s, D T₁ s * V T₁ s * B T₁ s = D T₂ s * V T₂ s * B T₂ s := fun s => by
    ext x3 x0; rw [hDVB_eval T₁, hDVB_eval T₂]
    exact congrFun (hPrem ({0, 2, 3}, {0, 3, 7}) (by decide)) _
  have hblk_mul : ∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
      (M₁ : Dom 7 → Matrix α β ℝ) (M₂ : Dom 7 → Matrix β γ ℝ),
      (Matrix.of fun (p : Dom 7 × α) (q : Dom 7 × β) => if p.1 = q.1 then M₁ p.1 p.2 q.2 else 0) *
      (Matrix.of fun (p : Dom 7 × β) (q : Dom 7 × γ) => if p.1 = q.1 then M₂ p.1 p.2 q.2 else 0) =
      Matrix.of fun (p : Dom 7 × α) (q : Dom 7 × γ) => if p.1 = q.1 then (M₁ p.1 * M₂ p.1) p.2 q.2 else 0 := by
    intro α β γ _ _ _ M₁ M₂; ext ⟨s₁, a⟩ ⟨s₂, c⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single s₁]
    · by_cases hs : s₁ = s₂
      · subst hs; simp
      · simp [hs]
    · intro s _ hsne; simp [hsne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨Midx, Nidx, inferInstance, inferInstance, inferInstance, inferInstance,
    Cmat T₁, Cmat T₂, Xmat T₁, Xmat T₂, htr_eval T₁, htr_eval T₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext ⟨s₁, a⟩ ⟨s₂, c⟩; simp only [Xmat, Matrix.of_apply, hZ]
  · dsimp only [Cmat, Xmat]
    rw [hblk_mul (fun s => B T₁ s * C T₁ s * D T₁ s * V T₁ s) (fun s => B T₁ s * C T₁ s * D T₁ s),
      hblk_mul (fun s => B T₂ s * C T₂ s * D T₂ s * V T₂ s) (fun s => B T₂ s * C T₂ s * D T₂ s)]
    ext ⟨s₁, a⟩ ⟨s₂, c⟩; simp only [Matrix.of_apply]
    split_ifs
    · have hmul_eq : (B T₁ s₁ * C T₁ s₁ * D T₁ s₁ * V T₁ s₁) * (B T₁ s₁ * C T₁ s₁ * D T₁ s₁) =
          (B T₂ s₁ * C T₂ s₁ * D T₂ s₁ * V T₂ s₁) * (B T₂ s₁ * C T₂ s₁ * D T₂ s₁) := by
        calc (B T₁ s₁ * C T₁ s₁ * D T₁ s₁ * V T₁ s₁) * (B T₁ s₁ * C T₁ s₁ * D T₁ s₁)
            = (B T₁ s₁ * C T₁ s₁) * (D T₁ s₁ * V T₁ s₁ * B T₁ s₁) * (C T₁ s₁ * D T₁ s₁) := by
                simp only [Matrix.mul_assoc]
          _ = (B T₂ s₁ * C T₂ s₁) * (D T₂ s₁ * V T₂ s₁ * B T₂ s₁) * (C T₂ s₁ * D T₂ s₁) := by
                rw [hY s₁, hK s₁, hX s₁]
          _ = (B T₂ s₁ * C T₂ s₁ * D T₂ s₁ * V T₂ s₁) * (B T₂ s₁ * C T₂ s₁ * D T₂ s₁) := by
                simp only [Matrix.mul_assoc]
      rw [hmul_eq]
    · rfl
  · refine ⟨Hmat T₁, ?_⟩
    dsimp only [Cmat, Xmat, Hmat]
    rw [hblk_mul (fun s => B T₁ s * C T₁ s * D T₁ s * V T₁ s) (fun s => B T₁ s * C T₁ s * D T₁ s),
      hblk_mul (fun s => B T₁ s * C T₁ s * D T₁ s) (fun s => V T₁ s * B T₁ s * C T₁ s * D T₁ s)]
    simp only [Matrix.mul_assoc]
  · refine ⟨Hmat T₂, ?_⟩
    dsimp only [Cmat, Xmat, Hmat]
    rw [hblk_mul (fun s => B T₂ s * C T₂ s * D T₂ s * V T₂ s) (fun s => B T₂ s * C T₂ s * D T₂ s),
      hblk_mul (fun s => B T₂ s * C T₂ s * D T₂ s) (fun s => V T₂ s * B T₂ s * C T₂ s * D T₂ s)]
    simp only [Matrix.mul_assoc]
  · refine ⟨1, Ymat T₁, le_rfl, ?_⟩; rw [pow_one]
    dsimp only [Cmat, Xmat, Ymat]
    rw [hblk_mul (fun s => B T₁ s * C T₁ s * D T₁ s) (fun s => V T₁ s)]
  · refine ⟨1, Ymat T₂, le_rfl, ?_⟩; rw [pow_one]
    dsimp only [Cmat, Xmat, Ymat]
    rw [hblk_mul (fun s => B T₂ s * C T₂ s * D T₂ s) (fun s => V T₂ s)]

set_option maxHeartbeats 800000 in
private lemma tnGenMCT_toGeneral {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X_T P_T L M R S : Finset V}
    (hX : X_T ⊆ P_T) (hL : L ⊆ P_T) (hM : M ⊆ P_T) (hR : R ⊆ P_T)
    (hdLM : Disjoint L M) (hdLR : Disjoint L R) (hdMR : Disjoint M R)
    (hlLM : NoCrossLatent G L M) (hlLR : NoCrossLatent G L R) (hlMR : NoCrossLatent G M R)
    (hlWL : NoCrossLatent G (P_T \ (L ∪ M ∪ R)) L)
    (hlWM : NoCrossLatent G (P_T \ (L ∪ M ∪ R)) M)
    (hlWR : NoCrossLatent G (P_T \ (L ∪ M ∪ R)) R)
    (hS : S ⊆ P_T \ (L ∪ M ∪ R)) (hMX : Disjoint M X_T)
    (hnoLR : ∀ u ∈ L, ∀ w ∈ R, ¬ G.dir u w) (hnoRL : ∀ u ∈ R, ∀ w ∈ L, ¬ G.dir u w)
    (hnoML : ∀ u ∈ M, ∀ w ∈ L, ¬ G.dir u w) (hnoRM : ∀ u ∈ R, ∀ w ∈ M, ¬ G.dir u w)
    (hnoMW : ∀ u ∈ M, ∀ w ∈ P_T \ (L ∪ M ∪ R), ¬ G.dir u w)
    (hnoWM : ∀ p ∈ (P_T \ (L ∪ M ∪ R)) \ S, ∀ u ∈ M, ¬ G.dir p u)
    (hbvL : Disjoint (interToU G L M) (interToU G L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)))
    (hdisjP : Disjoint (extPaU G L L \ (S ∪ (Finset.univ \ P_T)))
                       (extPaU G R (M ∪ R) \ (S ∪ (Finset.univ \ P_T))))
    (hY : GeneralTNGenInvDerivable G 𝒟 ((interToU G L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪ interToU G M R) (L ∪ M))
    (hX_p : GeneralTNGenInvDerivable G 𝒟 (interToU G R (P_T \ (L ∪ M ∪ R)) ∪ (R ∩ X_T)) (M ∪ R))
    (hZ : GeneralTNGenInvDerivable G 𝒟
      ((interToU G L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪ (interToU G R (P_T \ (L ∪ M ∪ R)) ∪ (R ∩ X_T)))
      (L ∪ M ∪ R))
    (hK : GeneralTNGenInvDerivable G 𝒟 (X_T ∪ interToU G L M ∪ S) (P_T \ M)) :
    GeneralTNGenInvDerivable G 𝒟 X_T P_T := by
  let W : Finset V := P_T \ (L ∪ M ∪ R)
  let F : Fin 4 → Finset V := ![L, M, R, W]
  let b : Finset V := interToU G L M
  let vL' : Finset V := interToU G L W \ X_T
  let Lint : Finset V := (L \ X_T) \ (b ∪ vL')
  let c : Finset V := interToU G M R
  let Mint : Finset V := M \ c
  let vR' : Finset V := interToU G R W \ X_T
  let Rint : Finset V := (R \ X_T) \ vR'
  let S' : Finset V := S \ X_T
  let aL' : Finset V := (extPaU G L L \ (S ∪ (Finset.univ \ P_T))) \ X_T
  let aR' : Finset V := (extPaU G R (M ∪ R) \ (S ∪ (Finset.univ \ P_T))) \ X_T
  let Wint : Finset V := ((W \ X_T) \ S') \ (aL' ∪ aR')
  let I : Fin 11 → Finset V := ![b, vL', Lint, c, Mint, vR', Rint, S', aL', aR', Wint]
  have hW_disjL : Disjoint W L := Finset.disjoint_left.mpr fun v hvW hvL =>
    (Finset.mem_sdiff.mp hvW).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hvL))
  have hW_disjM : Disjoint W M := Finset.disjoint_left.mpr fun v hvW hvM =>
    (Finset.mem_sdiff.mp hvW).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hvM))
  have hW_disjR : Disjoint W R := Finset.disjoint_left.mpr fun v hvW hvR =>
    (Finset.mem_sdiff.mp hvW).2 (Finset.mem_union_right _ hvR)
  have hb_sub_LX : b ⊆ L \ X_T := fun v hv => by
    have hvL : v ∈ L := (Finset.mem_filter.mp hv).1
    have hvNotX : v ∉ X_T := fun hx =>
      Finset.disjoint_left.mp hbvL hv (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvL, hx⟩))
    exact Finset.mem_sdiff.mpr ⟨hvL, hvNotX⟩
  have hvL'_sub_LX : vL' ⊆ L \ X_T := fun v hv =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).1, (Finset.mem_sdiff.mp hv).2⟩
  have hb_disj_vL' : Disjoint b vL' := Finset.disjoint_left.mpr fun v hvb hvv =>
    Finset.disjoint_left.mp hbvL hvb (Finset.mem_union_left _ (Finset.mem_sdiff.mp hvv).1)
  have hc_sub_M : c ⊆ M := fun v hv => (Finset.mem_filter.mp hv).1
  have hvR'_sub_RX : vR' ⊆ R \ X_T := fun v hv =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).1, (Finset.mem_sdiff.mp hv).2⟩
  have haL'_sub_WS : aL' ⊆ (W \ X_T) \ S' := fun v hv => by
    have h1 := Finset.mem_sdiff.mp hv
    have h2 := Finset.mem_sdiff.mp h1.1
    have h3 := Finset.mem_filter.mp h2.1
    have hvPT : v ∈ P_T := by
      by_contra hnot; exact h2.2 (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩))
    have hvNotS : v ∉ S := fun hs => h2.2 (Finset.mem_union_left _ hs)
    rcases h3.2.2 with ⟨u, huL, hvu⟩
    have hvNotM : v ∉ M := fun hm => hnoML v hm u huL hvu
    have hvNotR : v ∉ R := fun hr => hnoRL v hr u huL hvu
    have hvW : v ∈ W := Finset.mem_sdiff.mpr ⟨hvPT, by simp [h3.2.1, hvNotM, hvNotR]⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hvW, h1.2⟩, fun h => hvNotS (Finset.mem_sdiff.mp h).1⟩
  have haR'_sub_WS : aR' ⊆ (W \ X_T) \ S' := fun v hv => by
    have h1 := Finset.mem_sdiff.mp hv
    have h2 := Finset.mem_sdiff.mp h1.1
    have h3 := Finset.mem_filter.mp h2.1
    have hvPT : v ∈ P_T := by
      by_contra hnot; exact h2.2 (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩))
    have hvNotS : v ∉ S := fun hs => h2.2 (Finset.mem_union_left _ hs)
    rcases h3.2.2 with ⟨u, huR, hvu⟩
    have hvNotL : v ∉ L := fun hl => hnoLR v hl u huR hvu
    have hvNotMR : v ∉ M ∪ R := h3.2.1
    have hvW : v ∈ W := Finset.mem_sdiff.mpr ⟨hvPT, by simp only [Finset.mem_union, not_or] at hvNotMR ⊢; tauto⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hvW, h1.2⟩, fun h => hvNotS (Finset.mem_sdiff.mp h).1⟩
  have haL'_disj_aR' : Disjoint aL' aR' := hdisjP.mono Finset.sdiff_subset Finset.sdiff_subset
  have hS'_sub_WX : S' ⊆ W \ X_T := fun v hv =>
    Finset.mem_sdiff.mpr ⟨hS (Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hv).2⟩
  have hL_part : b ∪ vL' ∪ Lint = L \ X_T := by
    ext v; simp only [Lint, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ((h | h) | ⟨h, _⟩)
      · exact Finset.mem_sdiff.mp (hb_sub_LX h)
      · exact Finset.mem_sdiff.mp (hvL'_sub_LX h)
      · exact h
    · intro h; by_cases hb' : v ∈ b ∪ vL'
      · rcases Finset.mem_union.mp hb' with h1 | h2; exact Or.inl (Or.inl h1); exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨h, by simpa only [Finset.mem_union] using hb'⟩
  have hM_part : c ∪ Mint = M \ X_T := by
    ext v; simp only [Mint, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (h | ⟨hm, _⟩)
      · have hm := hc_sub_M h; exact ⟨hm, Finset.disjoint_left.mp hMX hm⟩
      · exact ⟨hm, Finset.disjoint_left.mp hMX hm⟩
    · rintro ⟨hm, _⟩; by_cases hvc : v ∈ c; exact Or.inl hvc; exact Or.inr ⟨hm, hvc⟩
  have hR_part : vR' ∪ Rint = R \ X_T := by
    ext v; simp only [Rint, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (h | ⟨h, _⟩); exact Finset.mem_sdiff.mp (hvR'_sub_RX h); exact h
    · intro h; by_cases hvr : v ∈ vR'; exact Or.inl hvr; exact Or.inr ⟨h, hvr⟩
  have hW_part : S' ∪ aL' ∪ aR' ∪ Wint = W \ X_T := by
    ext v; simp only [Wint, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (((h | h) | h) | ⟨⟨h, _⟩, _⟩)
      · exact Finset.mem_sdiff.mp (hS'_sub_WX h)
      · exact Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (haL'_sub_WS h)).1
      · exact Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (haR'_sub_WS h)).1
      · exact h
    · intro h
      by_cases hs : v ∈ S'
      · exact Or.inl (Or.inl (Or.inl hs))
      · by_cases hal : v ∈ aL'
        · exact Or.inl (Or.inl (Or.inr hal))
        · by_cases har : v ∈ aR'
          · exact Or.inl (Or.inr har)
          · exact Or.inr ⟨⟨h, hs⟩, by simp [hal, har]⟩
  have hFp : Finset.univ.biUnion F = P_T := by
    have hu4 : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    rw [hu4]; simp only [Finset.biUnion_insert, Finset.singleton_biUnion, F, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ext v; simp only [W, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (h | h | h | ⟨h, _⟩); exact hL h; exact hM h; exact hR h; exact h
    · intro hv; by_cases h1 : v ∈ L; exact Or.inl h1
      by_cases h2 : v ∈ M; exact Or.inr (Or.inl h2)
      by_cases h3 : v ∈ R; exact Or.inr (Or.inr (Or.inl h3))
      exact Or.inr (Or.inr (Or.inr ⟨hv, by simp [h1, h2, h3]⟩))
  have hFd : ∀ e₁ e₂ : Fin 4, e₁ ≠ e₂ → Disjoint (F e₁) (F e₂) := by
    intro e₁ e₂ hne
    fin_cases e₁ <;> fin_cases e₂ <;> first | exact absurd rfl hne | assumption | exact hdLM.symm | exact hdLR.symm | exact hdMR.symm | exact hW_disjL.symm | exact hW_disjM.symm | exact hW_disjR.symm
  have hFl : ∀ e₁ e₂ : Fin 4, e₁ ≠ e₂ → NoCrossLatent G (F e₁) (F e₂) := by
    intro e₁ e₂ hne
    fin_cases e₁ <;> fin_cases e₂ <;> first | exact absurd rfl hne | assumption | exact hlLM.symm | exact hlLR.symm | exact hlMR.symm | exact hlWL.symm | exact hlWM.symm | exact hlWR.symm
  have hIp : Finset.univ.biUnion I = P_T \ X_T := by
    have hu11 : (Finset.univ : Finset (Fin 11)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
    rw [hu11]; simp only [Finset.biUnion_insert, Finset.singleton_biUnion, I, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have htot : (L \ X_T) ∪ (M \ X_T) ∪ (R \ X_T) ∪ (W \ X_T) = P_T \ X_T := by
      rw [← hFp]; have hu4 : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
      rw [hu4]; simp only [Finset.biUnion_insert, Finset.singleton_biUnion, F, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ext v; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
    rw [← htot, ← hL_part, ← hM_part, ← hR_part, ← hW_part]
    ext v; simp only [Finset.mem_union, or_assoc]
  have hId : ∀ l₁ l₂ : Fin 11, l₁ ≠ l₂ → Disjoint (I l₁) (I l₂) := by
    have hI_in_block : ∀ l : Fin 11, I l ⊆ F (match l with
        | 0 | 1 | 2 => 0 | 3 | 4 => 1 | 5 | 6 => 2 | 7 | 8 | 9 | 10 => 3) := by
      intro l; fin_cases l
      · exact hb_sub_LX.trans Finset.sdiff_subset
      · exact hvL'_sub_LX.trans Finset.sdiff_subset
      · exact Finset.sdiff_subset.trans Finset.sdiff_subset
      · exact hc_sub_M
      · exact Finset.sdiff_subset
      · exact hvR'_sub_RX.trans Finset.sdiff_subset
      · exact Finset.sdiff_subset.trans Finset.sdiff_subset
      · exact hS'_sub_WX.trans Finset.sdiff_subset
      · exact (haL'_sub_WS.trans Finset.sdiff_subset).trans Finset.sdiff_subset
      · exact (haR'_sub_WS.trans Finset.sdiff_subset).trans Finset.sdiff_subset
      · exact ((Finset.sdiff_subset.trans Finset.sdiff_subset).trans Finset.sdiff_subset)
    intro l₁ l₂ hne
    let blk : Fin 11 → Fin 4 := fun l => match l with
      | 0 | 1 | 2 => 0 | 3 | 4 => 1 | 5 | 6 => 2 | 7 | 8 | 9 | 10 => 3
    by_cases hblk : blk l₁ = blk l₂
    · have h01 : Disjoint b vL' := hb_disj_vL'
      have h02 : Disjoint b Lint := Finset.disjoint_left.mpr fun v hv h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_left _ hv)
      have h12 : Disjoint vL' Lint := Finset.disjoint_left.mpr fun v hv h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right _ hv)
      have h34 : Disjoint c Mint := Finset.disjoint_sdiff
      have h56 : Disjoint vR' Rint := Finset.disjoint_sdiff
      have h78 : Disjoint S' aL' := Finset.disjoint_right.mpr fun v hv hs => (Finset.mem_sdiff.mp (haL'_sub_WS hv)).2 hs
      have h79 : Disjoint S' aR' := Finset.disjoint_right.mpr fun v hv hs => (Finset.mem_sdiff.mp (haR'_sub_WS hv)).2 hs
      have h7A : Disjoint S' Wint := Finset.disjoint_right.mpr fun v hv hs => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2 hs
      have h89 : Disjoint aL' aR' := haL'_disj_aR'
      have h8A : Disjoint aL' Wint := Finset.disjoint_left.mpr fun v hv hw => (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left _ hv)
      have h9A : Disjoint aR' Wint := Finset.disjoint_left.mpr fun v hv hw => (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right _ hv)
      have hb0 : ∀ x : Fin 11, blk x = 0 → x = 0 ∨ x = 1 ∨ x = 2 := by decide
      have hb1 : ∀ x : Fin 11, blk x = 1 → x = 3 ∨ x = 4 := by decide
      have hb2 : ∀ x : Fin 11, blk x = 2 → x = 5 ∨ x = 6 := by decide
      have hb3 : ∀ x : Fin 11, blk x = 3 → x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 := by decide
      match h : blk l₁ with
      | 0 =>
        rcases hb0 l₁ h with rfl | rfl | rfl <;> rcases hb0 l₂ (hblk.symm.trans h) with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact h01
        · exact h02
        · exact h01.symm
        · exact absurd rfl hne
        · exact h12
        · exact h02.symm
        · exact h12.symm
        · exact absurd rfl hne
      | 1 =>
        rcases hb1 l₁ h with rfl | rfl <;> rcases hb1 l₂ (hblk.symm.trans h) with rfl | rfl
        · exact absurd rfl hne
        · exact h34
        · exact h34.symm
        · exact absurd rfl hne
      | 2 =>
        rcases hb2 l₁ h with rfl | rfl <;> rcases hb2 l₂ (hblk.symm.trans h) with rfl | rfl
        · exact absurd rfl hne
        · exact h56
        · exact h56.symm
        · exact absurd rfl hne
      | 3 =>
        rcases hb3 l₁ h with rfl | rfl | rfl | rfl <;> rcases hb3 l₂ (hblk.symm.trans h) with rfl | rfl | rfl | rfl
        · exact absurd rfl hne
        · exact h78
        · exact h79
        · exact h7A
        · exact h78.symm
        · exact absurd rfl hne
        · exact h89
        · exact h8A
        · exact h79.symm
        · exact h89.symm
        · exact absurd rfl hne
        · exact h9A
        · exact h7A.symm
        · exact h8A.symm
        · exact h9A.symm
        · exact absurd rfl hne
    · exact (hFd (blk l₁) (blk l₂) hblk).mono (hI_in_block l₁) (hI_in_block l₂)
  refine .tnHyperGenInv F I mctInc mctPremises hX hFp hFd hFl hIp hId (by decide) ?_ ?_ ?_
    (.ofNilpTrace mct_genInvTNTraceEq)
  · intro e v hv
    have hvPT := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).1
    have hvNotX := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).2
    have hvU := (Finset.mem_inter.mp hv).1
    fin_cases e
    · dsimp only [F, Matrix.cons_val_zero] at hvU
      by_cases hvL : v ∈ L
      · have hvLX : v ∈ b ∪ vL' ∪ Lint := hL_part ▸ Finset.mem_sdiff.mpr ⟨hvL, hvNotX⟩
        rcases Finset.mem_union.mp hvLX with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · exact Finset.mem_biUnion.mpr ⟨0, by decide, h1⟩
          · exact Finset.mem_biUnion.mpr ⟨1, by decide, h2⟩
        · exact Finset.mem_biUnion.mpr ⟨2, by decide, h3⟩
      · have hvPa : v ∈ paSet G L := (Finset.mem_union.mp hvU).resolve_left hvL
        have hvExt : v ∈ extPaU G L L := by
          simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and] at hvPa
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvL, hvPa⟩
        by_cases hvS : v ∈ S
        · exact Finset.mem_biUnion.mpr ⟨7, by decide, Finset.mem_sdiff.mpr ⟨hvS, hvNotX⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨8, by decide, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hvExt,
            by simp [hvS, hvPT]⟩, hvNotX⟩⟩
    · dsimp only [F, Matrix.cons_val_one] at hvU
      by_cases hvM : v ∈ M
      · have hvMX : v ∈ c ∪ Mint := hM_part ▸ Finset.mem_sdiff.mpr ⟨hvM, hvNotX⟩
        rcases Finset.mem_union.mp hvMX with h1 | h2
        · exact Finset.mem_biUnion.mpr ⟨3, by decide, h1⟩
        · exact Finset.mem_biUnion.mpr ⟨4, by decide, h2⟩
      · have hvPa : v ∈ paSet G M := (Finset.mem_union.mp hvU).resolve_left hvM
        simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and] at hvPa
        rcases hvPa with ⟨u, huM, hvu⟩
        by_cases hvL : v ∈ L
        · exact Finset.mem_biUnion.mpr ⟨0, by decide, Finset.mem_filter.mpr ⟨hvL, u, huM, hvu⟩⟩
        · have hvNotR : v ∉ R := fun hr => hnoRM v hr u huM hvu
          have hvW : v ∈ W := Finset.mem_sdiff.mpr ⟨hvPT, by simp [hvL, hvM, hvNotR]⟩
          have hvS : v ∈ S := by
            by_contra hnotS
            exact hnoWM v (Finset.mem_sdiff.mpr ⟨hvW, hnotS⟩) u huM hvu
          exact Finset.mem_biUnion.mpr ⟨7, by decide, Finset.mem_sdiff.mpr ⟨hvS, hvNotX⟩⟩
    · dsimp only [F, Matrix.cons_val] at hvU
      by_cases hvR : v ∈ R
      · have hvRX : v ∈ vR' ∪ Rint := hR_part ▸ Finset.mem_sdiff.mpr ⟨hvR, hvNotX⟩
        rcases Finset.mem_union.mp hvRX with h1 | h2
        · exact Finset.mem_biUnion.mpr ⟨5, by decide, h1⟩
        · exact Finset.mem_biUnion.mpr ⟨6, by decide, h2⟩
      · have hvPa : v ∈ paSet G R := (Finset.mem_union.mp hvU).resolve_left hvR
        simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and] at hvPa
        rcases hvPa with ⟨u, huR, hvu⟩
        by_cases hvM : v ∈ M
        · exact Finset.mem_biUnion.mpr ⟨3, by decide, Finset.mem_filter.mpr ⟨hvM, u, huR, hvu⟩⟩
        · have hvExt : v ∈ extPaU G R (M ∪ R) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simp [hvM, hvR], u, huR, hvu⟩
          by_cases hvS : v ∈ S
          · exact Finset.mem_biUnion.mpr ⟨7, by decide, Finset.mem_sdiff.mpr ⟨hvS, hvNotX⟩⟩
          · exact Finset.mem_biUnion.mpr ⟨9, by decide, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hvExt,
              by simp [hvS, hvPT]⟩, hvNotX⟩⟩
    · dsimp only [F, Matrix.cons_val] at hvU
      by_cases hvW : v ∈ W
      · have hvWX : v ∈ S' ∪ aL' ∪ aR' ∪ Wint := hW_part ▸ Finset.mem_sdiff.mpr ⟨hvW, hvNotX⟩
        simp only [Finset.mem_union] at hvWX
        rcases hvWX with ((h1 | h2) | h3) | h4
        · exact Finset.mem_biUnion.mpr ⟨7, by decide, h1⟩
        · exact Finset.mem_biUnion.mpr ⟨8, by decide, h2⟩
        · exact Finset.mem_biUnion.mpr ⟨9, by decide, h3⟩
        · exact Finset.mem_biUnion.mpr ⟨10, by decide, h4⟩
      · have hvPa : v ∈ paSet G W := (Finset.mem_union.mp hvU).resolve_left hvW
        simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and] at hvPa
        rcases hvPa with ⟨u, huW, hvu⟩
        have hvNotM : v ∉ M := fun hm => hnoMW v hm u huW hvu
        by_cases hvL : v ∈ L
        · exact Finset.mem_biUnion.mpr ⟨1, by decide, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hvL, u, huW, hvu⟩, hvNotX⟩⟩
        · have hvR : v ∈ R := by
            by_contra hnotR; exact hvW (Finset.mem_sdiff.mpr ⟨hvPT, by simp [hvL, hvNotM, hnotR]⟩)
          exact Finset.mem_biUnion.mpr ⟨5, by decide, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hvR, u, huW, hvu⟩, hvNotX⟩⟩
  · intro p hp
    simp only [mctPremises, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · have hs : (({0, 1} : Finset (Fin 4)).biUnion mctInc) \ {1, 3, 7, 8} = {0, 2, 4} := by decide
      dsimp only; rw [hs]; refine Finset.biUnion_subset.mpr fun l hl => ?_
      fin_cases l <;> try exact absurd hl (by decide)
      · exact (hb_sub_LX.trans Finset.sdiff_subset).trans (Finset.subset_biUnion_of_mem F (by decide : (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4))))
      · exact (Finset.sdiff_subset.trans Finset.sdiff_subset).trans (Finset.subset_biUnion_of_mem F (by decide : (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4))))
      · exact Finset.sdiff_subset.trans (Finset.subset_biUnion_of_mem F (by decide : (1 : Fin 4) ∈ ({0, 1} : Finset (Fin 4))))
    · have hs : (({1, 2} : Finset (Fin 4)).biUnion mctInc) \ {0, 5, 7, 9} = {3, 4, 6} := by decide
      dsimp only; rw [hs]; refine Finset.biUnion_subset.mpr fun l hl => ?_
      fin_cases l <;> try exact absurd hl (by decide)
      · exact hc_sub_M.trans (Finset.subset_biUnion_of_mem F (by decide : (1 : Fin 4) ∈ ({1, 2} : Finset (Fin 4))))
      · exact Finset.sdiff_subset.trans (Finset.subset_biUnion_of_mem F (by decide : (1 : Fin 4) ∈ ({1, 2} : Finset (Fin 4))))
      · exact (Finset.sdiff_subset.trans Finset.sdiff_subset).trans (Finset.subset_biUnion_of_mem F (by decide : (2 : Fin 4) ∈ ({1, 2} : Finset (Fin 4))))
    · have hs : (({0, 1, 2} : Finset (Fin 4)).biUnion mctInc) \ {1, 5, 7, 8, 9} = {0, 2, 3, 4, 6} := by decide
      dsimp only; rw [hs]; refine Finset.biUnion_subset.mpr fun l hl => ?_
      fin_cases l <;> try exact absurd hl (by decide)
      · exact (hb_sub_LX.trans Finset.sdiff_subset).trans (Finset.subset_biUnion_of_mem F (by decide : (0 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4))))
      · exact (Finset.sdiff_subset.trans Finset.sdiff_subset).trans (Finset.subset_biUnion_of_mem F (by decide : (0 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4))))
      · exact hc_sub_M.trans (Finset.subset_biUnion_of_mem F (by decide : (1 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4))))
      · exact Finset.sdiff_subset.trans (Finset.subset_biUnion_of_mem F (by decide : (1 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4))))
      · exact (Finset.sdiff_subset.trans Finset.sdiff_subset).trans (Finset.subset_biUnion_of_mem F (by decide : (2 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4))))
    · have hs : (({0, 2, 3} : Finset (Fin 4)).biUnion mctInc) \ {0, 3, 7} = {1, 2, 5, 6, 8, 9, 10} := by decide
      dsimp only; rw [hs]; refine Finset.biUnion_subset.mpr fun l hl => ?_
      fin_cases l <;> try exact absurd hl (by decide)
      · exact (hvL'_sub_LX.trans Finset.sdiff_subset).trans (Finset.subset_biUnion_of_mem F (by decide : (0 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4))))
      · exact (Finset.sdiff_subset.trans Finset.sdiff_subset).trans (Finset.subset_biUnion_of_mem F (by decide : (0 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4))))
      · exact (hvR'_sub_RX.trans Finset.sdiff_subset).trans (Finset.subset_biUnion_of_mem F (by decide : (2 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4))))
      · exact (Finset.sdiff_subset.trans Finset.sdiff_subset).trans (Finset.subset_biUnion_of_mem F (by decide : (2 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4))))
      · exact ((haL'_sub_WS.trans Finset.sdiff_subset).trans Finset.sdiff_subset).trans (Finset.subset_biUnion_of_mem F (by decide : (3 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4))))
      · exact ((haR'_sub_WS.trans Finset.sdiff_subset).trans Finset.sdiff_subset).trans (Finset.subset_biUnion_of_mem F (by decide : (3 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4))))
      · exact ((Finset.sdiff_subset.trans Finset.sdiff_subset).trans Finset.sdiff_subset).trans (Finset.subset_biUnion_of_mem F (by decide : (3 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4))))
  · intro p hp
    simp only [mctPremises, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · have hP : ({0, 1} : Finset (Fin 4)).biUnion F = L ∪ M := by
        simp [F, Finset.biUnion_insert, Finset.singleton_biUnion]
      have hs : (({0, 1} : Finset (Fin 4)).biUnion mctInc) \ {1, 3, 7, 8} = {0, 2, 4} := by decide
      have hX_eq : (L ∪ M) \ ({0, 2, 4} : Finset (Fin 11)).biUnion I =
          (interToU G L W ∪ (L ∩ X_T)) ∪ c := by
        simp only [Finset.biUnion_insert, Finset.singleton_biUnion, I, Matrix.cons_val_zero, Matrix.cons_val]
        ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, Lint, Mint]
        constructor
        · rintro ⟨hvL | hvM, hnot⟩
          · left
            by_cases hvX : v ∈ X_T
            · exact Or.inr ⟨hvL, hvX⟩
            · by_cases hvb : v ∈ b
              · exact absurd (Or.inl hvb) hnot
              · by_cases hvW : v ∈ vL'
                · exact Or.inl (Finset.mem_sdiff.mp hvW).1
                · exact absurd (Or.inr (Or.inl ⟨⟨hvL, hvX⟩, by simp [hvb, hvW]⟩)) hnot
          · right; by_contra hnc; exact hnot (Or.inr (Or.inr ⟨hvM, hnc⟩))
        · rintro ((hvW | ⟨hvL, hvX⟩) | hvc)
          · have hvL : v ∈ L := (Finset.mem_filter.mp hvW).1
            refine ⟨Or.inl hvL, ?_⟩
            rintro (hvb | ⟨⟨_, hnx⟩, hnot⟩ | ⟨hvM, _⟩)
            · exact Finset.disjoint_left.mp hbvL hvb (Finset.mem_union_left _ hvW)
            · exact hnot (Or.inr (Finset.mem_sdiff.mpr ⟨hvW, hnx⟩))
            · exact Finset.disjoint_left.mp hdLM hvL hvM
          · refine ⟨Or.inl hvL, ?_⟩
            rintro (hvb | ⟨⟨_, hnx⟩, _⟩ | ⟨hvM, _⟩)
            · exact Finset.disjoint_left.mp hbvL hvb (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvL, hvX⟩))
            · exact hnx hvX
            · exact Finset.disjoint_left.mp hdLM hvL hvM
          · have hvM := hc_sub_M hvc
            refine ⟨Or.inr hvM, ?_⟩
            rintro (hvb | ⟨⟨hvL, _⟩, _⟩ | ⟨_, hnc⟩)
            · exact Finset.disjoint_right.mp hdLM hvM (hb_sub_LX hvb |> Finset.mem_sdiff.mp).1
            · exact Finset.disjoint_right.mp hdLM hvM hvL
            · exact hnc hvc
      dsimp only; rw [hP, hs, hX_eq]; exact hY
    · have hP : ({1, 2} : Finset (Fin 4)).biUnion F = M ∪ R := by
        simp [F, Finset.biUnion_insert, Finset.singleton_biUnion]
      have hs : (({1, 2} : Finset (Fin 4)).biUnion mctInc) \ {0, 5, 7, 9} = {3, 4, 6} := by decide
      have hX_eq : (M ∪ R) \ ({3, 4, 6} : Finset (Fin 11)).biUnion I =
          interToU G R W ∪ (R ∩ X_T) := by
        simp only [Finset.biUnion_insert, Finset.singleton_biUnion, I, Matrix.cons_val]
        ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, Mint, Rint]
        constructor
        · rintro ⟨hvM | hvR, hnot⟩
          · by_cases hvc : v ∈ c
            · exact absurd (Or.inl hvc) hnot
            · exact absurd (Or.inr (Or.inl ⟨hvM, hvc⟩)) hnot
          · by_cases hvX : v ∈ X_T
            · exact Or.inr ⟨hvR, hvX⟩
            · left; by_contra hnw; exact hnot (Or.inr (Or.inr ⟨⟨hvR, hvX⟩, by simp [vR', hnw]⟩))
        · rintro (hvW | ⟨hvR, hvX⟩)
          · have hvR : v ∈ R := (Finset.mem_filter.mp hvW).1
            refine ⟨Or.inr hvR, ?_⟩
            rintro (hvc | ⟨hvM, _⟩ | ⟨⟨_, hnx⟩, hnv⟩)
            · exact Finset.disjoint_left.mp hdMR (hc_sub_M hvc) hvR
            · exact Finset.disjoint_left.mp hdMR hvM hvR
            · exact hnv (Finset.mem_sdiff.mpr ⟨hvW, hnx⟩)
          · refine ⟨Or.inr hvR, ?_⟩
            rintro (hvc | ⟨hvM, _⟩ | ⟨⟨_, hnx⟩, _⟩)
            · exact Finset.disjoint_left.mp hdMR (hc_sub_M hvc) hvR
            · exact Finset.disjoint_left.mp hdMR hvM hvR
            · exact hnx hvX
      dsimp only; rw [hP, hs, hX_eq]; exact hX_p
    · have hP : ({0, 1, 2} : Finset (Fin 4)).biUnion F = L ∪ M ∪ R := by
        simp [F, Finset.biUnion_insert, Finset.singleton_biUnion, Finset.union_assoc]
      have hs : (({0, 1, 2} : Finset (Fin 4)).biUnion mctInc) \ {1, 5, 7, 8, 9} = {0, 2, 3, 4, 6} := by decide
      have hX_eq : (L ∪ M ∪ R) \ ({0, 2, 3, 4, 6} : Finset (Fin 11)).biUnion I =
          (interToU G L W ∪ (L ∩ X_T)) ∪ (interToU G R W ∪ (R ∩ X_T)) := by
        simp only [Finset.biUnion_insert, Finset.singleton_biUnion, I, Matrix.cons_val_zero, Matrix.cons_val]
        ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, Lint, Mint, Rint]
        constructor
        · rintro ⟨(hvL | hvM) | hvR, hnot⟩
          · left
            by_cases hvX : v ∈ X_T
            · exact Or.inr ⟨hvL, hvX⟩
            · left; by_contra hnw
              by_cases hvb : v ∈ b
              · exact hnot (Or.inl hvb)
              · exact hnot (Or.inr (Or.inl ⟨⟨hvL, hvX⟩, by simp [vL', hvb, hnw]⟩))
          · by_cases hvc : v ∈ c
            · exact absurd (Or.inr (Or.inr (Or.inl hvc))) hnot
            · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl ⟨hvM, hvc⟩)))) hnot
          · right
            by_cases hvX : v ∈ X_T
            · exact Or.inr ⟨hvR, hvX⟩
            · left; by_contra hnw
              exact hnot (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨hvR, hvX⟩, by simp [vR', hnw]⟩))))
        · rintro ((hvW | ⟨hvL, hvX⟩) | (hvW | ⟨hvR, hvX⟩))
          · have hvL : v ∈ L := (Finset.mem_filter.mp hvW).1
            refine ⟨Or.inl (Or.inl hvL), ?_⟩
            rintro (hvb | ⟨⟨_, hnx⟩, hnv⟩ | hvc | ⟨hvM, _⟩ | ⟨⟨hvR, _⟩, _⟩)
            · exact Finset.disjoint_left.mp hbvL hvb (Finset.mem_union_left _ hvW)
            · exact hnv (Or.inr (Finset.mem_sdiff.mpr ⟨hvW, hnx⟩))
            · exact Finset.disjoint_left.mp hdLM hvL (hc_sub_M hvc)
            · exact Finset.disjoint_left.mp hdLM hvL hvM
            · exact Finset.disjoint_left.mp hdLR hvL hvR
          · refine ⟨Or.inl (Or.inl hvL), ?_⟩
            rintro (hvb | ⟨⟨_, hnx⟩, _⟩ | hvc | ⟨hvM, _⟩ | ⟨⟨hvR, _⟩, _⟩)
            · exact Finset.disjoint_left.mp hbvL hvb (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvL, hvX⟩))
            · exact hnx hvX
            · exact Finset.disjoint_left.mp hdLM hvL (hc_sub_M hvc)
            · exact Finset.disjoint_left.mp hdLM hvL hvM
            · exact Finset.disjoint_left.mp hdLR hvL hvR
          · have hvR : v ∈ R := (Finset.mem_filter.mp hvW).1
            refine ⟨Or.inr hvR, ?_⟩
            rintro (hvb | ⟨⟨hvL, _⟩, _⟩ | hvc | ⟨hvM, _⟩ | ⟨⟨_, hnx⟩, hnv⟩)
            · exact Finset.disjoint_left.mp hdLR (hb_sub_LX hvb |> Finset.mem_sdiff.mp).1 hvR
            · exact Finset.disjoint_left.mp hdLR hvL hvR
            · exact Finset.disjoint_left.mp hdMR (hc_sub_M hvc) hvR
            · exact Finset.disjoint_left.mp hdMR hvM hvR
            · exact hnv (Finset.mem_sdiff.mpr ⟨hvW, hnx⟩)
          · refine ⟨Or.inr hvR, ?_⟩
            rintro (hvb | ⟨⟨hvL, _⟩, _⟩ | hvc | ⟨hvM, _⟩ | ⟨⟨_, hnx⟩, _⟩)
            · exact Finset.disjoint_left.mp hdLR (hb_sub_LX hvb |> Finset.mem_sdiff.mp).1 hvR
            · exact Finset.disjoint_left.mp hdLR hvL hvR
            · exact Finset.disjoint_left.mp hdMR (hc_sub_M hvc) hvR
            · exact Finset.disjoint_left.mp hdMR hvM hvR
            · exact hnx hvX
      dsimp only; rw [hP, hs, hX_eq]; exact hZ
    · have hP : ({0, 2, 3} : Finset (Fin 4)).biUnion F = P_T \ M := by
        simp only [Finset.biUnion_insert, Finset.singleton_biUnion, F, Matrix.cons_val_zero, Matrix.cons_val]
        ext v; simp only [W, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (hvL | hvR | ⟨hvPT, hnot⟩)
          · exact ⟨hL hvL, Finset.disjoint_left.mp hdLM hvL⟩
          · exact ⟨hR hvR, Finset.disjoint_right.mp hdMR hvR⟩
          · exact ⟨hvPT, fun hm => hnot (Or.inl (Or.inr hm))⟩
        · rintro ⟨hvPT, hvNotM⟩
          by_cases hvL : v ∈ L; exact Or.inl hvL
          by_cases hvR : v ∈ R; exact Or.inr (Or.inl hvR)
          exact Or.inr (Or.inr ⟨hvPT, by simp [hvL, hvNotM, hvR]⟩)
      have hs : (({0, 2, 3} : Finset (Fin 4)).biUnion mctInc) \ {0, 3, 7} = {1, 2, 5, 6, 8, 9, 10} := by decide
      have hX_eq : (P_T \ M) \ ({1, 2, 5, 6, 8, 9, 10} : Finset (Fin 11)).biUnion I =
          X_T ∪ b ∪ S := by
        have hI_sub_notX : ∀ l ∈ ({1, 2, 5, 6, 8, 9, 10} : Finset (Fin 11)), Disjoint (I l) X_T := by
          intro l hl; fin_cases l <;> try exact absurd hl (by decide)
          · exact Finset.disjoint_left.mpr fun v hv hx => (Finset.mem_sdiff.mp hv).2 hx
          · exact Finset.disjoint_left.mpr fun v hv hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2 hx
          · exact Finset.disjoint_left.mpr fun v hv hx => (Finset.mem_sdiff.mp hv).2 hx
          · exact Finset.disjoint_left.mpr fun v hv hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2 hx
          · exact Finset.disjoint_left.mpr fun v hv hx => (Finset.mem_sdiff.mp hv).2 hx
          · exact Finset.disjoint_left.mpr fun v hv hx => (Finset.mem_sdiff.mp hv).2 hx
          · exact Finset.disjoint_left.mpr fun v hv hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).1).2 hx
        have hU_eq : ({1, 2, 5, 6, 8, 9, 10} : Finset (Fin 11)).biUnion I =
            ((P_T \ M) \ (X_T ∪ b ∪ S)) := by
          ext v; simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨l, hl, hvl⟩
            have hvNotX : v ∉ X_T := Finset.disjoint_left.mp (hI_sub_notX l hl) hvl
            have hvNotb : v ∉ b := Finset.disjoint_left.mp (hId l 0 (by fin_cases l <;> simp_all)) hvl
            have hvNotS : v ∉ S := fun hs =>
              Finset.disjoint_left.mp (hId l 7 (by fin_cases l <;> simp_all)) hvl (Finset.mem_sdiff.mpr ⟨hs, hvNotX⟩)
            have hvNotM : v ∉ M := by
              fin_cases l <;> try exact absurd hl (by decide)
              · exact Finset.disjoint_left.mp hdLM (hvL'_sub_LX hvl |> Finset.mem_sdiff.mp).1
              · exact Finset.disjoint_left.mp hdLM (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvl).1).1
              · exact Finset.disjoint_right.mp hdMR (hvR'_sub_RX hvl |> Finset.mem_sdiff.mp).1
              · exact Finset.disjoint_right.mp hdMR (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvl).1).1
              · exact Finset.disjoint_left.mp hW_disjM (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (haL'_sub_WS hvl)).1).1
              · exact Finset.disjoint_left.mp hW_disjM (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (haR'_sub_WS hvl)).1).1
              · exact Finset.disjoint_left.mp hW_disjM (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvl).1).1).1
            have hvPT : v ∈ P_T := (Finset.mem_sdiff.mp (hIp ▸ Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, hvl⟩)).1
            exact ⟨⟨hvPT, hvNotM⟩, by tauto⟩
          · rintro ⟨⟨hvPT, hvNotM⟩, hnot⟩
            have hnotX : v ∉ X_T := fun h => hnot (Or.inl (Or.inl h))
            have hnotb : v ∉ b := fun h => hnot (Or.inl (Or.inr h))
            have hnotS : v ∉ S := fun h => hnot (Or.inr h)
            have hvI : v ∈ Finset.univ.biUnion I := hIp ▸ Finset.mem_sdiff.mpr ⟨hvPT, hnotX⟩
            rcases Finset.mem_biUnion.mp hvI with ⟨l, _, hvl⟩
            refine ⟨l, ?_, hvl⟩
            fin_cases l
            · exact absurd hvl hnotb
            · decide
            · decide
            · exact absurd (hc_sub_M hvl) hvNotM
            · exact absurd (Finset.mem_sdiff.mp hvl).1 hvNotM
            · decide
            · decide
            · exact absurd (Finset.mem_sdiff.mp hvl).1 hnotS
            · decide
            · decide
            · decide
        rw [hU_eq]
        have hsub : X_T ∪ b ∪ S ⊆ P_T \ M := by
          intro v hv; simp only [Finset.mem_union] at hv
          rcases hv with (hx | hvb) | hvs
          · exact Finset.mem_sdiff.mpr ⟨hX hx, Finset.disjoint_right.mp hMX hx⟩
          · have hvL := (hb_sub_LX hvb |> Finset.mem_sdiff.mp).1
            exact Finset.mem_sdiff.mpr ⟨hL hvL, Finset.disjoint_left.mp hdLM hvL⟩
          · have hvW := hS hvs
            exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hvW).1, Finset.disjoint_left.mp hW_disjM hvW⟩
        exact Finset.sdiff_sdiff_eq_self hsub
      dsimp only; rw [hP, hs, hX_eq]; exact hK

/-! #### 3.3: Embedding `tnMultiSplitLFS` (Levels 3–6) into `tnHyperGenInv` -/

private def mslfsInc {K R : Type} [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R]
    (D : K → Finset R) : Option (Option K) → Finset (R ⊕ K ⊕ Unit)
  | none => Finset.univ.image Sum.inl
  | some none => insert (Sum.inr (Sum.inr ())) (Finset.univ.image (Sum.inr ∘ Sum.inl))
  | some (some i) => insert (Sum.inr (Sum.inl i)) ((D i).image Sum.inl)

private def mslfsPremises {K R : Type} [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R]
    (ℱ : Finset (Finset K)) : Finset (Finset (Option (Option K)) × Finset (R ⊕ K ⊕ Unit)) :=
  insert (insert none (Finset.univ.image (some ∘ some)), Finset.univ.image (Sum.inr ∘ Sum.inl))
    (ℱ.image fun S =>
      (insert (some none) (S.image (some ∘ some)),
       Finset.univ.image Sum.inl ∪ (Finset.univ \ S).image (Sum.inr ∘ Sum.inl)))

private lemma mslfs_hyperTNEntails {K R : Type} [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R]
    (D : K → Finset R) (J : Finset K) (ℱ : Finset (Finset K))
    (hpath : MultiSplitLFSPath D J ℱ) :
    HyperTNEntails (mslfsInc D) (mslfsPremises (R := R) ℱ) := by
  intro Dom _ _ T₁ T₂ hPrem
  let I_A : R → Type := fun r => Dom (Sum.inl r)
  let I_K : K → Type := fun i => Dom (Sum.inr (Sum.inl i))
  let T_W : Type := Dom (Sum.inr (Sum.inr ()))
  let pFn : (∀ e, HNTensor Dom (mslfsInc D e)) → (∀ r : R, I_A r) → ℝ := fun T a =>
    T none (fun l =>
      match l with
      | ⟨Sum.inl r, _⟩ => a r
      | ⟨Sum.inr _, h⟩ => absurd h (by simp [mslfsInc]))
  let BFn : (∀ e, HNTensor Dom (mslfsInc D e)) → ∀ i : K, (∀ r : R, I_A r) → I_K i → ℝ := fun T i a bi =>
    T (some (some i)) (fun l =>
      match l with
      | ⟨Sum.inl r, _⟩ => a r
      | ⟨Sum.inr (Sum.inl j), h⟩ =>
          have hij : j = i := by
            simp only [mslfsInc, Finset.mem_insert, Finset.mem_image, Sum.inr.injEq, Sum.inl.injEq,
              reduceCtorEq, and_false, exists_false, or_false] at h
            exact h
          cast (congrArg I_K hij.symm) bi
      | ⟨Sum.inr (Sum.inr ()), h⟩ => absurd h (by simp [mslfsInc]))
  let WFn : (∀ e, HNTensor Dom (mslfsInc D e)) → (∀ i : K, I_K i) → ℝ := fun T b =>
    ∑ w : T_W, T (some none) (fun l =>
      match l with
      | ⟨Sum.inr (Sum.inr ()), _⟩ => w
      | ⟨Sum.inr (Sum.inl i), _⟩ => b i
      | ⟨Sum.inl _, h⟩ => absurd h (by simp [mslfsInc]))
  have hBdep : ∀ T i a₁ a₂, (∀ r ∈ D i, a₁ r = a₂ r) → ∀ bi, BFn T i a₁ bi = BFn T i a₂ bi := by
    intro T i a₁ a₂ hag bi; dsimp only [BFn]; congr 1; funext ⟨l, hl⟩
    rcases l with r | (j | u)
    · have hrD : r ∈ D i := by simpa [mslfsInc] using hl
      exact hag r hrD
    · rfl
    · exact absurd hl (by simp [mslfsInc])
  have hss : Function.Injective (some ∘ some : K → Option (Option K)) :=
    fun _ _ h => Option.some.inj (Option.some.inj h)
  -- Match `hK`
  have hK_eval : ∀ (T : ∀ e, HNTensor Dom (mslfsInc D e)) (b : ∀ i : K, I_K i),
      (∑ a : (∀ r : R, I_A r), pFn T a * ∏ i : K, BFn T i a (b i)) =
      evalSubTN (mslfsInc D) T
        (insert none (Finset.univ.image (some ∘ some))) (Finset.univ.image (Sum.inr ∘ Sum.inl))
        ((eqImgLeg (Dom := Dom) (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) Finset.univ).symm (fun i => b i.val)) := by
    intro T b
    have hW : ((insert (none : Option (Option K)) (Finset.univ.image (some ∘ some))).biUnion (mslfsInc D)) \
        Finset.univ.image (Sum.inr ∘ Sum.inl) = Finset.univ.image Sum.inl := by
      ext l; rcases l with r | (i | u) <;> simp [mslfsInc]
    unfold evalSubTN
    rw [← Equiv.sum_comp (equivLeg (Dom := Dom) hW).symm,
      ← Equiv.sum_comp (eqImgLeg (Dom := Dom) Sum.inl Sum.inl_injective Finset.univ).symm]
    let eqU : (∀ r : (Finset.univ : Finset R), I_A r.val) ≃ (∀ r : R, I_A r) :=
      { toFun := fun f r => f ⟨r, Finset.mem_univ r⟩, invFun := fun f r => f r.val,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp eqU.symm]
    apply Finset.sum_congr rfl; intro a _
    rw [prod_subtype_insert (by simp), prod_subtype_image hss Finset.univ]
    congr 1
    · dsimp only [pFn]; apply congrArg (T none); funext ⟨l, hl⟩
      rcases l with r | (i | u)
      · have hnotO : (Sum.inl r : R ⊕ K ⊕ Unit) ∉ Finset.univ.image (Sum.inr ∘ Sum.inl) := by simp
        dsimp only [equivLeg, castLeg, eqU, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
        simp only [hnotO, ↓reduceDIte]
        exact (eqImgLeg_symm_apply (Dom := Dom) Sum.inl Sum.inl_injective Finset.univ
          (fun r' : (Finset.univ : Finset R) => a r'.val) r (Finset.mem_univ r) (Finset.mem_image_of_mem _ (Finset.mem_univ r))).symm
      · exact absurd hl (by simp [mslfsInc])
      · exact absurd hl (by simp [mslfsInc])
    · rw [prod_univ_subtype (fun i => BFn T i a (b i))]
      apply Finset.prod_congr rfl; intro i _
      dsimp only [BFn]; apply congrArg (T (some (some i.val))); funext ⟨l, hl⟩
      rcases l with r | (j | u)
      · have hnotO : (Sum.inl r : R ⊕ K ⊕ Unit) ∉ Finset.univ.image (Sum.inr ∘ Sum.inl) := by simp
        dsimp only [equivLeg, castLeg, eqU, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
        simp only [hnotO, ↓reduceDIte]
        exact (eqImgLeg_symm_apply (Dom := Dom) Sum.inl Sum.inl_injective Finset.univ
          (fun r' : (Finset.univ : Finset R) => a r'.val) r (Finset.mem_univ r) (Finset.mem_image_of_mem _ (Finset.mem_univ r))).symm
      · have hO : (Sum.inr (Sum.inl j) : R ⊕ K ⊕ Unit) ∈ Finset.univ.image (Sum.inr ∘ Sum.inl) :=
          Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        have hji : j = i.val := by simpa [mslfsInc] using hl
        simp only [hO, ↓reduceDIte]
        exact (cast_sub_val (F := I_K) (fun k : (Finset.univ : Finset K) => b k.val) hji.symm (Finset.mem_univ i.val) (Finset.mem_univ j)).trans
          (eqImgLeg_symm_apply (Dom := Dom) (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) Finset.univ
            (fun k : (Finset.univ : Finset K) => b k.val) j (Finset.mem_univ j) hO).symm
      · exact absurd hl (by simp [mslfsInc])
  have hK_eq : ∀ b : (∀ i : K, I_K i),
      (∑ a : (∀ r : R, I_A r), pFn T₁ a * ∏ i : K, BFn T₁ i a (b i)) =
      (∑ a : (∀ r : R, I_A r), pFn T₂ a * ∏ i : K, BFn T₂ i a (b i)) := fun b => by
    rw [hK_eval T₁ b, hK_eval T₂ b]
    exact congrFun (hPrem _ (Finset.mem_insert_self _ _)) _
  -- Match `hX`
  have hX_eval : ∀ (T : ∀ e, HNTensor Dom (mslfsInc D e)) (S : Finset K) (a : ∀ r : R, I_A r)
      (bR : ∀ i : (Finset.univ \ S : Finset K), I_K i.val),
      (∑ bS : (∀ i : S, I_K i.val), (∏ i : S, BFn T i.val a (bS i)) * WFn T (mergeSub S bS bR)) =
      evalSubTN (mslfsInc D) T
        (insert (some none) (S.image (some ∘ some)))
        (Finset.univ.image Sum.inl ∪ (Finset.univ \ S).image (Sum.inr ∘ Sum.inl))
        (mergeLeg ((eqImgLeg (Dom := Dom) Sum.inl Sum.inl_injective Finset.univ).symm (fun r => a r.val))
          ((eqImgLeg (Dom := Dom) (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) (Finset.univ \ S)).symm bR)) := by
    intro T S a bR
    have hW : ((insert (some none : Option (Option K)) (S.image (some ∘ some))).biUnion (mslfsInc D)) \
        (Finset.univ.image Sum.inl ∪ (Finset.univ \ S).image (Sum.inr ∘ Sum.inl)) =
        ({Sum.inr (Sum.inr ())} : Finset (R ⊕ K ⊕ Unit)) ∪ S.image (Sum.inr ∘ Sum.inl) := by
      ext l; rcases l with r | (i | u)
      · simp [mslfsInc]
      · simp [mslfsInc]
      · cases u; simp [mslfsInc]
    have hW_disj : Disjoint ({Sum.inr (Sum.inr ())} : Finset (R ⊕ K ⊕ Unit)) (S.image (Sum.inr ∘ Sum.inl)) := by
      simp
    unfold evalSubTN
    rw [← Equiv.sum_comp (equivLeg (Dom := Dom) hW).symm,
      ← Equiv.sum_comp (splitLeg hW_disj).symm, Fintype.sum_prod_type,
      ← Equiv.sum_comp (eqSingLeg (Dom := Dom) (Sum.inr (Sum.inr ()))).symm, Finset.sum_comm,
      ← Equiv.sum_comp (eqImgLeg (Dom := Dom) (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) S).symm]
    apply Finset.sum_congr rfl; intro bS _
    dsimp only [WFn]; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro w _
    rw [prod_subtype_insert (by simp), prod_subtype_image hss S]
    conv_rhs => rw [mul_comm]
    congr 1
    · apply Finset.prod_congr rfl; intro i _
      dsimp only [BFn]; apply congrArg (T (some (some i.val))); funext ⟨l, hl⟩
      rcases l with r | (j | u)
      · have hO : (Sum.inl r : R ⊕ K ⊕ Unit) ∈ Finset.univ.image Sum.inl ∪ (Finset.univ \ S).image (Sum.inr ∘ Sum.inl) :=
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
        have hIn : (Sum.inl r : R ⊕ K ⊕ Unit) ∈ Finset.univ.image Sum.inl :=
          Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
        dsimp only [mergeLeg, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
        simp only [hO, ↓reduceDIte, hIn]
        exact (eqImgLeg_symm_apply (Dom := Dom) Sum.inl Sum.inl_injective Finset.univ
          (fun r' : (Finset.univ : Finset R) => a r'.val) r (Finset.mem_univ r) hIn).symm
      · have hji : j = i.val := by simpa [mslfsInc] using hl
        have hjS : j ∈ S := hji ▸ i.2
        have hnotO : (Sum.inr (Sum.inl j) : R ⊕ K ⊕ Unit) ∉ Finset.univ.image Sum.inl ∪ (Finset.univ \ S).image (Sum.inr ∘ Sum.inl) := by
          simp [hji, i.2]
        have hnotW : (Sum.inr (Sum.inl j) : R ⊕ K ⊕ Unit) ∉ ({Sum.inr (Sum.inr ())} : Finset (R ⊕ K ⊕ Unit)) := by simp
        dsimp only [equivLeg, splitLeg, castLeg, mergeLeg, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
        simp only [hnotO, ↓reduceDIte, hnotW]
        exact (cast_sub_val (F := I_K) bS hji.symm i.2 hjS).trans
          (eqImgLeg_symm_apply (Dom := Dom) (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) S
            bS j hjS (Finset.mem_image_of_mem _ hjS)).symm
      · exact absurd hl (by simp [mslfsInc])
    · apply congrArg (T (some none)); funext ⟨l, hl⟩
      rcases l with r | (j | u)
      · exact absurd hl (by simp [mslfsInc])
      · by_cases hjS : j ∈ S
        · have hnotO : (Sum.inr (Sum.inl j) : R ⊕ K ⊕ Unit) ∉ Finset.univ.image Sum.inl ∪ (Finset.univ \ S).image (Sum.inr ∘ Sum.inl) := by
            simp [hjS]
          have hnotW : (Sum.inr (Sum.inl j) : R ⊕ K ⊕ Unit) ∉ ({Sum.inr (Sum.inr ())} : Finset (R ⊕ K ⊕ Unit)) := by simp
          dsimp only [equivLeg, splitLeg, castLeg, mergeLeg, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
          simp only [hnotO, ↓reduceDIte, hnotW, mergeSub, hjS]
          exact (eqImgLeg_symm_apply (Dom := Dom) (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) S
            bS j hjS (Finset.mem_image_of_mem _ hjS)).symm
        · have hO : (Sum.inr (Sum.inl j) : R ⊕ K ⊕ Unit) ∈ Finset.univ.image Sum.inl ∪ (Finset.univ \ S).image (Sum.inr ∘ Sum.inl) :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩, rfl⟩)
          have hnotL : (Sum.inr (Sum.inl j) : R ⊕ K ⊕ Unit) ∉ Finset.univ.image Sum.inl := by simp
          dsimp only [mergeLeg, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
          simp only [hO, ↓reduceDIte, hnotL, mergeSub, hjS]
          exact (eqImgLeg_symm_apply (Dom := Dom) (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective)
            (Finset.univ \ S) bR j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩)
            (Finset.mem_image.mpr ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩, rfl⟩)).symm
      · cases u
        have hnotO : (Sum.inr (Sum.inr ()) : R ⊕ K ⊕ Unit) ∉ Finset.univ.image Sum.inl ∪ (Finset.univ \ S).image (Sum.inr ∘ Sum.inl) := by simp
        dsimp only [equivLeg, splitLeg, castLeg, mergeLeg, eqSingLeg, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
        simp [hnotO]
  have hX_eq : ∀ S ∈ ℱ, ∀ (a : ∀ r : R, I_A r) (bR : ∀ i : (Finset.univ \ S : Finset K), I_K i.val),
      (∑ bS : (∀ i : S, I_K i.val), (∏ i : S, BFn T₁ i.val a (bS i)) * WFn T₁ (mergeSub S bS bR)) =
      (∑ bS : (∀ i : S, I_K i.val), (∏ i : S, BFn T₂ i.val a (bS i)) * WFn T₂ (mergeSub S bS bR)) :=
    fun S hS a bR => by
      rw [hX_eval T₁ S a bR, hX_eval T₂ S a bR]
      exact congrFun (hPrem _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hS))) _
  -- Match full contraction
  have hFull_eval : ∀ (T : ∀ e, HNTensor Dom (mslfsInc D e)),
      evalFullTN (mslfsInc D) T ∅ emptyLegAssign =
      ∑ a : (∀ r : R, I_A r), ∑ b : (∀ i : K, I_K i), pFn T a * (∏ i : K, BFn T i a (b i)) * WFn T b := by
    intro T
    have hcov : (Finset.univ : Finset (Option (Option K))).biUnion (mslfsInc D) \ ∅ =
        Finset.univ.image Sum.inl ∪ (Finset.univ.image (Sum.inr ∘ Sum.inl) ∪ {Sum.inr (Sum.inr ())}) := by
      ext l; rcases l with r | (i | u)
      · simp only [Finset.mem_sdiff, Finset.notMem_empty, not_false_eq_true, and_true,
          Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
          Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false]
        exact ⟨fun _ => Or.inl ⟨r, rfl⟩, fun _ => ⟨none, by simp [mslfsInc]⟩⟩
      · simp only [Finset.mem_sdiff, Finset.notMem_empty, not_false_eq_true, and_true,
          Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
          Finset.mem_singleton, Function.comp_apply, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq,
          exists_false, false_or, or_false]
        exact ⟨fun _ => ⟨i, rfl⟩, fun _ => ⟨some none, by simp [mslfsInc]⟩⟩
      · cases u
        simp only [Finset.mem_sdiff, Finset.notMem_empty, not_false_eq_true, and_true,
          Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
          Finset.mem_singleton, Function.comp_apply, reduceCtorEq, exists_false, or_true, iff_true]
        exact ⟨some none, by simp [mslfsInc]⟩
    have hd1 : Disjoint (Finset.univ.image (Sum.inl : R → R ⊕ K ⊕ Unit))
        (Finset.univ.image (Sum.inr ∘ Sum.inl) ∪ {Sum.inr (Sum.inr ())}) := by
      simp [Finset.disjoint_left]
    have hd2 : Disjoint (Finset.univ.image (Sum.inr ∘ Sum.inl : K → R ⊕ K ⊕ Unit)) {Sum.inr (Sum.inr ())} := by
      simp [Finset.disjoint_left]
    unfold evalFullTN evalSubTN
    rw [← Equiv.sum_comp (equivLeg (Dom := Dom) hcov).symm,
      ← Equiv.sum_comp (splitLeg hd1).symm, Fintype.sum_prod_type,
      ← Equiv.sum_comp (eqImgLeg (Dom := Dom) Sum.inl Sum.inl_injective Finset.univ).symm]
    let eqR : (∀ r : (Finset.univ : Finset R), Dom (Sum.inl r.val)) ≃ (∀ r : R, I_A r) :=
      { toFun := fun f r => f ⟨r, Finset.mem_univ r⟩, invFun := fun f r => f r.val,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    let eqK : (∀ i : (Finset.univ : Finset K), Dom ((Sum.inr ∘ Sum.inl) i.val)) ≃ (∀ i : K, I_K i) :=
      { toFun := fun f i => f ⟨i, Finset.mem_univ i⟩, invFun := fun f i => f i.val,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp eqR.symm]
    apply Finset.sum_congr rfl; intro a _
    rw [← Equiv.sum_comp (splitLeg hd2).symm, Fintype.sum_prod_type,
      ← Equiv.sum_comp (eqImgLeg (Dom := Dom) (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) Finset.univ).symm,
      ← Equiv.sum_comp eqK.symm]
    apply Finset.sum_congr rfl; intro b _
    rw [← Equiv.sum_comp (eqSingLeg (Dom := Dom) (Sum.inr (Sum.inr ()))).symm]
    dsimp only [WFn]; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro w _
    have huE : (Finset.univ : Finset (Option (Option K))) =
        insert none (insert (some none) (Finset.univ.image (some ∘ some))) := by
      ext e; rcases e with _ | (_ | i) <;> simp
    rw [prod_subtype_eq huE, prod_subtype_insert (by simp), prod_subtype_insert (by simp),
      prod_subtype_image hss Finset.univ]
    have hreorder : ∀ x y z : ℝ, x * (y * z) = x * z * y := fun x y z => by ring
    rw [hreorder]; congr 1
    · congr 1
      · dsimp only [pFn]; apply congrArg (T none); funext ⟨l, hl⟩
        rcases l with r | (i | u)
        · have hIn : (Sum.inl r : R ⊕ K ⊕ Unit) ∈ Finset.univ.image Sum.inl :=
            Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
          dsimp only [equivLeg, splitLeg, castLeg, mergeLeg, eqR, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
          simp only [Finset.notMem_empty, ↓reduceDIte, hIn]
          exact eqImgLeg_symm_apply (Dom := Dom) Sum.inl Sum.inl_injective Finset.univ
            (fun r' : (Finset.univ : Finset R) => a r'.val) r (Finset.mem_univ r) hIn
        · exact absurd hl (by simp [mslfsInc])
        · exact absurd hl (by simp [mslfsInc])
      · rw [prod_univ_subtype (fun i => BFn T i a (b i))]
        apply Finset.prod_congr rfl; intro i _
        dsimp only [BFn]; apply congrArg (T (some (some i.val))); funext ⟨l, hl⟩
        rcases l with r | (j | u)
        · have hIn : (Sum.inl r : R ⊕ K ⊕ Unit) ∈ Finset.univ.image Sum.inl :=
            Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
          dsimp only [equivLeg, splitLeg, castLeg, mergeLeg, eqR, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
          simp only [Finset.notMem_empty, ↓reduceDIte, hIn]
          exact eqImgLeg_symm_apply (Dom := Dom) Sum.inl Sum.inl_injective Finset.univ
            (fun r' : (Finset.univ : Finset R) => a r'.val) r (Finset.mem_univ r) hIn
        · have hji : j = i.val := by simpa [mslfsInc] using hl
          have hnotL : (Sum.inr (Sum.inl j) : R ⊕ K ⊕ Unit) ∉ Finset.univ.image Sum.inl := by simp
          have hInK : (Sum.inr (Sum.inl j) : R ⊕ K ⊕ Unit) ∈ Finset.univ.image (Sum.inr ∘ Sum.inl) :=
            Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
          dsimp only [equivLeg, splitLeg, castLeg, mergeLeg, eqK, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
          simp only [Finset.notMem_empty, ↓reduceDIte, hnotL, hInK]
          exact (eqImgLeg_symm_apply (Dom := Dom) (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) Finset.univ
            (fun k : (Finset.univ : Finset K) => b k.val) j (Finset.mem_univ j) hInK).trans
            (cast_sub_val (F := I_K) (fun k : (Finset.univ : Finset K) => b k.val) hji.symm (Finset.mem_univ i.val) (Finset.mem_univ j)).symm
        · exact absurd hl (by simp [mslfsInc])
    · apply congrArg (T (some none)); funext ⟨l, hl⟩
      rcases l with r | (j | u)
      · exact absurd hl (by simp [mslfsInc])
      · have hnotL : (Sum.inr (Sum.inl j) : R ⊕ K ⊕ Unit) ∉ Finset.univ.image Sum.inl := by simp
        have hInK : (Sum.inr (Sum.inl j) : R ⊕ K ⊕ Unit) ∈ Finset.univ.image (Sum.inr ∘ Sum.inl) :=
          Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        dsimp only [equivLeg, splitLeg, castLeg, mergeLeg, eqK, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
        simp only [Finset.notMem_empty, ↓reduceDIte, hnotL, hInK]
        exact eqImgLeg_symm_apply (Dom := Dom) (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) Finset.univ
          (fun k : (Finset.univ : Finset K) => b k.val) j (Finset.mem_univ j) hInK
      · cases u
        have hnotL : (Sum.inr (Sum.inr ()) : R ⊕ K ⊕ Unit) ∉ Finset.univ.image Sum.inl := by simp
        have hnotK : (Sum.inr (Sum.inr ()) : R ⊕ K ⊕ Unit) ∉ Finset.univ.image (Sum.inr ∘ Sum.inl) := by simp
        dsimp only [equivLeg, splitLeg, castLeg, mergeLeg, eqSingLeg, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
        simp [Finset.notMem_empty, hnotL, hnotK]
  funext x
  have hx : x = emptyLegAssign := by funext l; exact False.elim (Finset.notMem_empty l.val l.2)
  rw [hx, hFull_eval T₁, hFull_eval T₂]
  exact tensorMultiSplitLFS_eq D J ℱ (pFn T₁) (pFn T₂) (BFn T₁) (BFn T₂) (hBdep T₁) (hBdep T₂)
    (WFn T₁) (WFn T₂) hK_eq hX_eq hpath

private lemma tnMultiSplitLFS_toGeneral {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {K : Type} [Fintype K] [DecidableEq K]
    {X_T P_T F_A F_W I_A I_W : Finset V} {F I D_anc : K → Finset V}
    (J : Finset K) (ℱ : Finset (Finset K))
    (hX : X_T ⊆ P_T) (hFp : F_A ∪ Finset.univ.biUnion F ∪ F_W = P_T)
    (hFAF : ∀ i, Disjoint F_A (F i)) (hFAW : Disjoint F_A F_W)
    (hFF : ∀ i j, i ≠ j → Disjoint (F i) (F j)) (hFW : ∀ i, Disjoint (F i) F_W)
    (hlFAF : ∀ i, NoCrossLatent G F_A (F i)) (hlFAW : NoCrossLatent G F_A F_W)
    (hlFF : ∀ i j, i ≠ j → NoCrossLatent G (F i) (F j)) (hlFW : ∀ i, NoCrossLatent G (F i) F_W)
    (hIp : I_A ∪ Finset.univ.biUnion I ∪ I_W = P_T \ X_T)
    (hIAI : ∀ i, Disjoint I_A (I i)) (hIAW : Disjoint I_A I_W)
    (hII : ∀ i j, i ≠ j → Disjoint (I i) (I j)) (hIW : ∀ i, Disjoint (I i) I_W)
    (hIAPK : I_A ⊆ F_A ∪ Finset.univ.biUnion F)
    (hIPS : ∀ i, I i ⊆ F i ∪ F_W) (hIWFW : I_W ⊆ F_W) (hDsub : ∀ i, D_anc i ⊆ I_A)
    (hdFA : (F_A ∪ paSet G F_A) ∩ (P_T \ X_T) ⊆ I_A)
    (hdFi : ∀ i, (F i ∪ paSet G (F i)) ∩ (P_T \ X_T) ⊆ D_anc i ∪ I i)
    (hdFW : (F_W ∪ paSet G F_W) ∩ (P_T \ X_T) ⊆ Finset.univ.biUnion I ∪ I_W)
    (hKd : GeneralTNGenInvDerivable G 𝒟 ((F_A ∪ Finset.univ.biUnion F) \ I_A) (F_A ∪ Finset.univ.biUnion F))
    (hXd : ∀ S ∈ ℱ, GeneralTNGenInvDerivable G 𝒟 ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) (S.biUnion F ∪ F_W))
    (hpath : MultiSplitLFSPath D_anc J ℱ) :
    GeneralTNGenInvDerivable G 𝒟 X_T P_T := by
  let R := { v : V // v ∈ I_A }
  let D_sub : K → Finset R := fun i => (D_anc i).attach.image (fun v => ⟨v.val, hDsub i v.2⟩)
  have hD_sub_disj : ∀ S T : Finset K, Disjoint (S.biUnion D_anc) (T.biUnion D_anc) ↔
      Disjoint (S.biUnion D_sub) (T.biUnion D_sub) := fun S T => by
    constructor
    · intro h; refine Finset.disjoint_left.mpr fun r hr1 hr2 => ?_
      rcases Finset.mem_biUnion.mp hr1 with ⟨i, hiS, hri⟩
      rcases Finset.mem_biUnion.mp hr2 with ⟨j, hjT, hrj⟩
      rcases Finset.mem_image.mp hri with ⟨u1, hu1, hr1eq⟩
      rcases Finset.mem_image.mp hrj with ⟨u2, hu2, hr2eq⟩
      have hval : u1.val = u2.val := congrArg Subtype.val (hr1eq.trans hr2eq.symm)
      exact Finset.disjoint_left.mp h (Finset.mem_biUnion.mpr ⟨i, hiS, u1.2⟩)
        (Finset.mem_biUnion.mpr ⟨j, hjT, hval ▸ u2.2⟩)
    · intro h; refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
      rcases Finset.mem_biUnion.mp hv1 with ⟨i, hiS, hvi⟩
      rcases Finset.mem_biUnion.mp hv2 with ⟨j, hjT, hvj⟩
      exact Finset.disjoint_left.mp h
        (Finset.mem_biUnion.mpr ⟨i, hiS, Finset.mem_image.mpr ⟨⟨v, hvi⟩, Finset.mem_attach _ _, rfl⟩⟩)
        (Finset.mem_biUnion.mpr ⟨j, hjT, Finset.mem_image.mpr ⟨⟨v, hvj⟩, Finset.mem_attach _ _, rfl⟩⟩)
  have hpath_sub : MultiSplitLFSPath D_sub J ℱ := by
    rcases hpath with ⟨w0, Ps, hw0, hPm, hPd, hPJ, hDiag, hSplit⟩
    refine ⟨w0, Ps, hw0, hPm, hPd, hPJ, hDiag, ?_⟩
    have hgen : ∀ s₁ s₂, Relation.ReflTransGen (MultiSplitSwapStep D_anc J ℱ) s₁ s₂ →
        Relation.ReflTransGen (MultiSplitSwapStep D_sub J ℱ) s₁ s₂ := by
      intro s₁ s₂ h; induction h with
      | refl => exact .refl
      | tail _ hstep ih =>
        refine .tail ih ?_
        rcases hstep with ⟨S, hS, hdisj, hmatch, hw2, hs2⟩
        exact ⟨S, hS, (hD_sub_disj _ _).mp hdisj, hmatch, hw2, hs2⟩
    exact hgen _ _ hSplit
  let Fblk : Option (Option K) → Finset V
    | none => F_A
    | some none => F_W
    | some (some i) => F i
  let Ileg : (R ⊕ K ⊕ Unit) → Finset V
    | Sum.inl r => {r.val}
    | Sum.inr (Sum.inl i) => I i
    | Sum.inr (Sum.inr ()) => I_W
  refine .tnHyperGenInv Fblk Ileg (mslfsInc D_sub) (mslfsPremises (R := R) ℱ) hX ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (.ofSignedAlg (mslfs_hyperTNEntails D_sub J ℱ hpath_sub))
  · rw [← hFp]; ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨_ | (_ | i), hv⟩; exact Or.inl (Or.inl hv); exact Or.inr hv; exact Or.inl (Or.inr ⟨i, hv⟩)
    · rintro ((hv | ⟨i, hv⟩) | hv); exact ⟨none, hv⟩; exact ⟨some (some i), hv⟩; exact ⟨some none, hv⟩
  · intro e₁ e₂ hne
    rcases e₁ with _ | (_ | i) <;> rcases e₂ with _ | (_ | j)
    · exact absurd rfl hne
    · exact hFAW
    · exact hFAF j
    · exact hFAW.symm
    · exact absurd rfl hne
    · exact (hFW j).symm
    · exact (hFAF i).symm
    · exact hFW i
    · exact hFF i j (fun h => hne (by subst h; rfl))
  · intro e₁ e₂ hne
    rcases e₁ with _ | (_ | i) <;> rcases e₂ with _ | (_ | j)
    · exact absurd rfl hne
    · exact hlFAW
    · exact hlFAF j
    · exact hlFAW.symm
    · exact absurd rfl hne
    · exact (hlFW j).symm
    · exact (hlFAF i).symm
    · exact hlFW i
    · exact hlFF i j (fun h => hne (by subst h; rfl))
  · rw [← hIp]; ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨r | (i | u), hv⟩
      · left; left; rw [Finset.mem_singleton.mp hv]; exact r.2
      · left; right; exact ⟨i, hv⟩
      · cases u; right; exact hv
    · rintro ((hv | ⟨i, hv⟩) | hv)
      · exact ⟨Sum.inl ⟨v, hv⟩, Finset.mem_singleton_self v⟩
      · exact ⟨Sum.inr (Sum.inl i), hv⟩
      · exact ⟨Sum.inr (Sum.inr ()), hv⟩
  · intro l₁ l₂ hne
    rcases l₁ with r₁ | (i₁ | u₁) <;> rcases l₂ with r₂ | (i₂ | u₂)
    · simp only [Ileg, Finset.disjoint_singleton]; intro h; exact hne (congrArg Sum.inl (Subtype.ext h))
    · exact Finset.disjoint_singleton_left.mpr (Finset.disjoint_left.mp (hIAI i₂) r₁.2)
    · cases u₂; exact Finset.disjoint_singleton_left.mpr (Finset.disjoint_left.mp hIAW r₁.2)
    · exact Finset.disjoint_singleton_right.mpr (Finset.disjoint_left.mp (hIAI i₁) r₂.2)
    · exact hII i₁ i₂ (fun h => hne (by subst h; rfl))
    · cases u₂; exact hIW i₁
    · cases u₁; exact Finset.disjoint_singleton_right.mpr (Finset.disjoint_left.mp hIAW r₂.2)
    · cases u₁; exact (hIW i₂).symm
    · cases u₁; cases u₂; exact absurd rfl hne
  · ext l; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    rcases l with r | (i | u)
    · exact ⟨none, by simp [mslfsInc]⟩
    · exact ⟨some none, by simp [mslfsInc]⟩
    · cases u; exact ⟨some none, by simp [mslfsInc]⟩
  · intro e v hv
    rcases e with _ | (_ | i)
    · have hvA := hdFA hv
      exact Finset.mem_biUnion.mpr ⟨Sum.inl ⟨v, hvA⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.mem_singleton_self v⟩
    · rcases Finset.mem_union.mp (hdFW hv) with hvI | hvW
      · rcases Finset.mem_biUnion.mp hvI with ⟨i, _, hvi⟩
        exact Finset.mem_biUnion.mpr ⟨Sum.inr (Sum.inl i), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)), hvi⟩
      · exact Finset.mem_biUnion.mpr ⟨Sum.inr (Sum.inr ()), Finset.mem_insert_self _ _, hvW⟩
    · rcases Finset.mem_union.mp (hdFi i hv) with hvD | hvI
      · exact Finset.mem_biUnion.mpr ⟨Sum.inl ⟨v, hDsub i hvD⟩,
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_image.mpr ⟨⟨v, hvD⟩, Finset.mem_attach _ _, rfl⟩)),
          Finset.mem_singleton_self v⟩
      · exact Finset.mem_biUnion.mpr ⟨Sum.inr (Sum.inl i), Finset.mem_insert_self _ _, hvI⟩
  · intro p hp
    simp only [mslfsPremises, Finset.mem_insert, Finset.mem_image] at hp
    rcases hp with rfl | ⟨S, _, rfl⟩
    · have hA : (insert (none : Option (Option K)) (Finset.univ.image (some ∘ some))).biUnion Fblk =
          F_A ∪ Finset.univ.biUnion F := by ext v; simp [Fblk]
      have hI : (((insert (none : Option (Option K)) (Finset.univ.image (some ∘ some))).biUnion (mslfsInc D_sub)) \
          Finset.univ.image (Sum.inr ∘ Sum.inl)).biUnion Ileg = I_A := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨r | (i | u), ⟨⟨e, he, hl⟩, hnot⟩, hv⟩
          · rw [Finset.mem_singleton.mp hv]; exact r.2
          · exact absurd ⟨i, rfl⟩ hnot
          · rcases he with rfl | ⟨j, rfl⟩ <;> simp [mslfsInc] at hl
        · intro hvA
          exact ⟨Sum.inl ⟨v, hvA⟩, ⟨⟨none, Or.inl rfl, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, by simp⟩,
            Finset.mem_singleton_self v⟩
      rw [hA, hI]; exact hIAPK
    · have hA : (insert (some none : Option (Option K)) (S.image (some ∘ some))).biUnion Fblk =
          S.biUnion F ∪ F_W := by ext v; simp [Fblk]; exact or_comm
      have hI : (((insert (some none : Option (Option K)) (S.image (some ∘ some))).biUnion (mslfsInc D_sub)) \
          (Finset.univ.image Sum.inl ∪ (Finset.univ \ S).image (Sum.inr ∘ Sum.inl))).biUnion Ileg =
          S.biUnion I ∪ I_W := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨r | (i | u), ⟨_, hnot⟩, hv⟩
          · exact absurd (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ r))) hnot
          · left; refine ⟨i, ?_, hv⟩
            by_contra hi; exact hnot (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)))
          · cases u; right; exact hv
        · rintro (⟨i, hiS, hvi⟩ | hvW)
          · exact ⟨Sum.inr (Sum.inl i), ⟨⟨some none, Finset.mem_insert_self _ _,
              Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩, by simp [hiS]⟩, hvi⟩
          · exact ⟨Sum.inr (Sum.inr ()), ⟨⟨some none, Finset.mem_insert_self _ _,
              Finset.mem_insert_self _ _⟩, by simp⟩, hvW⟩
      rw [hA, hI]
      exact Finset.union_subset
        (Finset.biUnion_subset.mpr fun i hi => (hIPS i).trans (Finset.union_subset_union_left (Finset.subset_biUnion_of_mem F hi)))
        (hIWFW.trans Finset.subset_union_right)
  · intro p hp
    simp only [mslfsPremises, Finset.mem_insert, Finset.mem_image] at hp
    rcases hp with rfl | ⟨S, hS, rfl⟩
    · have hA : (insert (none : Option (Option K)) (Finset.univ.image (some ∘ some))).biUnion Fblk =
          F_A ∪ Finset.univ.biUnion F := by ext v; simp [Fblk]
      have hI : (((insert (none : Option (Option K)) (Finset.univ.image (some ∘ some))).biUnion (mslfsInc D_sub)) \
          Finset.univ.image (Sum.inr ∘ Sum.inl)).biUnion Ileg = I_A := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨r | (i | u), ⟨⟨e, he, hl⟩, hnot⟩, hv⟩
          · rw [Finset.mem_singleton.mp hv]; exact r.2
          · exact absurd ⟨i, rfl⟩ hnot
          · rcases he with rfl | ⟨j, rfl⟩ <;> simp [mslfsInc] at hl
        · intro hvA
          exact ⟨Sum.inl ⟨v, hvA⟩, ⟨⟨none, Or.inl rfl, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, by simp⟩,
            Finset.mem_singleton_self v⟩
      rw [hA, hI]; exact hKd
    · have hA : (insert (some none : Option (Option K)) (S.image (some ∘ some))).biUnion Fblk =
          S.biUnion F ∪ F_W := by ext v; simp [Fblk]; exact or_comm
      have hI : (((insert (some none : Option (Option K)) (S.image (some ∘ some))).biUnion (mslfsInc D_sub)) \
          (Finset.univ.image Sum.inl ∪ (Finset.univ \ S).image (Sum.inr ∘ Sum.inl))).biUnion Ileg =
          S.biUnion I ∪ I_W := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨r | (i | u), ⟨_, hnot⟩, hv⟩
          · exact absurd (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ r))) hnot
          · left; refine ⟨i, ?_, hv⟩
            by_contra hi; exact hnot (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)))
          · cases u; right; exact hv
        · rintro (⟨i, hiS, hvi⟩ | hvW)
          · exact ⟨Sum.inr (Sum.inl i), ⟨⟨some none, Finset.mem_insert_self _ _,
              Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩, by simp [hiS]⟩, hvi⟩
          · exact ⟨Sum.inr (Sum.inr ()), ⟨⟨some none, Finset.mem_insert_self _ _,
              Finset.mem_insert_self _ _⟩, by simp⟩, hvW⟩
      rw [hA, hI]; exact hXd S hS

/-! #### 3.4: Embedding `tnDynBlockOpSwap` (Levels 8–9) into `tnHyperGenInv` -/

private def dynInc {K : Type} [Fintype K] [DecidableEq K] : Option (Option K) → Finset (Option (Option K))
  | none => {none}
  | some none => insert (some none) (Finset.univ.image (some ∘ some))
  | some (some i) => {none, some (some i)}

private def dynPremises {K : Type} [Fintype K] [DecidableEq K] (ℱ : Finset (Finset K)) :
    Finset (Finset (Option (Option K)) × Finset (Option (Option K))) :=
  insert (insert none (Finset.univ.image (some ∘ some)), Finset.univ.image (some ∘ some))
    (ℱ.image fun S =>
      (insert (some none) (S.image (some ∘ some)),
       insert none ((Finset.univ \ S).image (some ∘ some))))

private lemma dynBlockOpSwap_hyperTNEntails {K : Type} [Fintype K] [DecidableEq K]
    (ℱ : Finset (Finset K))
    (hpath : Relation.ReflTransGen (DynBlockOpSwapStep ℱ)
      ⟨false, false, fun _ => false, []⟩ ⟨true, true, fun _ => true, []⟩) :
    HyperTNEntails (dynInc (K := K)) (dynPremises ℱ) := by
  intro Dom _ _ T₁ T₂ hPrem
  let I_A := Dom none
  let I_W := Dom (some none)
  let I_K : K → Type := fun i => Dom (some (some i))
  let pFn : (∀ e, HNTensor Dom (dynInc e)) → I_A → ℝ := fun T a =>
    T none (fun l => match l with
      | ⟨none, _⟩ => a
      | ⟨some _, h⟩ => absurd h (by simp [dynInc]))
  let BFn : (∀ e, HNTensor Dom (dynInc e)) → ∀ i : K, I_A → I_K i → ℝ := fun T i a bi =>
    T (some (some i)) (fun l => match l with
      | ⟨none, _⟩ => a
      | ⟨some (some j), h⟩ =>
          have hij : j = i := by simpa [dynInc] using h
          cast (congrArg I_K hij.symm) bi
      | ⟨some none, h⟩ => absurd h (by simp [dynInc]))
  let WFn : (∀ e, HNTensor Dom (dynInc e)) → (∀ i : K, I_K i) → ℝ := fun T b =>
    ∑ w : I_W, T (some none) (fun l => match l with
      | ⟨some none, _⟩ => w
      | ⟨some (some i), _⟩ => b i
      | ⟨none, h⟩ => absurd h (by simp [dynInc]))
  have hss : Function.Injective (some ∘ some : K → Option (Option K)) :=
    fun _ _ h => Option.some.inj (Option.some.inj h)
  have hK_eval : ∀ (T : ∀ e, HNTensor Dom (dynInc e)) (b : ∀ i : K, I_K i),
      (∑ a : I_A, pFn T a * ∏ i : K, BFn T i a (b i)) =
      evalSubTN dynInc T (insert none (Finset.univ.image (some ∘ some))) (Finset.univ.image (some ∘ some))
        ((eqImgLeg (Dom := Dom) (some ∘ some) hss Finset.univ).symm (fun i => b i.val)) := by
    intro T b
    have hW : ((insert (none : Option (Option K)) ((Finset.univ : Finset K).image (some ∘ some))).biUnion dynInc) \
        (Finset.univ : Finset K).image (some ∘ some) = {none} := by
      ext l; rcases l with _ | (_ | i) <;> simp [dynInc]
    unfold evalSubTN
    rw [← Equiv.sum_comp (equivLeg (Dom := Dom) hW).symm, ← Equiv.sum_comp (eqSingLeg (Dom := Dom) none).symm]
    apply Finset.sum_congr rfl; intro a _
    rw [prod_subtype_insert (by simp), prod_subtype_image hss Finset.univ]
    congr 1
    · dsimp only [pFn]; apply congrArg (T none); funext ⟨l, hl⟩
      rcases l with _ | (_ | i)
      · dsimp only [equivLeg, castLeg, eqSingLeg, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]; simp
      · exact absurd hl (by simp [dynInc])
      · exact absurd hl (by simp [dynInc])
    · rw [prod_univ_subtype (fun i => BFn T i a (b i))]
      apply Finset.prod_congr rfl; intro i _
      dsimp only [BFn]; apply congrArg (T (some (some i.val))); funext ⟨l, hl⟩
      rcases l with _ | (_ | j)
      · dsimp only [equivLeg, castLeg, eqSingLeg, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]; simp
      · exact absurd hl (by simp [dynInc])
      · have hji : j = i.val := by simpa [dynInc] using hl
        have hO : (some (some j) : Option (Option K)) ∈ (Finset.univ : Finset K).image (some ∘ some) :=
          Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        simp only [hO, ↓reduceDIte]
        exact (cast_sub_val (F := I_K) (fun k : (Finset.univ : Finset K) => b k.val) hji.symm (Finset.mem_univ i.val) (Finset.mem_univ j)).trans
          (eqImgLeg_symm_apply (Dom := Dom) (some ∘ some) hss Finset.univ
            (fun k : (Finset.univ : Finset K) => b k.val) j (Finset.mem_univ j) hO).symm
  have hK_eq : ∀ b : (∀ i : K, I_K i),
      (∑ a : I_A, pFn T₁ a * ∏ i : K, BFn T₁ i a (b i)) =
      (∑ a : I_A, pFn T₂ a * ∏ i : K, BFn T₂ i a (b i)) := fun b => by
    rw [hK_eval T₁ b, hK_eval T₂ b]; exact congrFun (hPrem _ (Finset.mem_insert_self _ _)) _
  have hX_eval : ∀ (T : ∀ e, HNTensor Dom (dynInc e)) (S : Finset K) (a : I_A)
      (bR : ∀ i : (Finset.univ \ S : Finset K), I_K i.val),
      (∑ bS : (∀ i : S, I_K i.val), (∏ i : S, BFn T i.val a (bS i)) * WFn T (mergeSub S bS bR)) =
      evalSubTN dynInc T (insert (some none) (S.image (some ∘ some)))
        (insert none ((Finset.univ \ S).image (some ∘ some)))
        (fun l => match l with
          | ⟨none, _⟩ => a
          | ⟨some (some j), hl⟩ =>
              have hj : j ∈ Finset.univ \ S := by simpa using hl
              bR ⟨j, hj⟩
          | ⟨some none, hl⟩ => absurd hl (by simp)) := by
    intro T S a bR
    have hW : ((insert (some none : Option (Option K)) (S.image (some ∘ some))).biUnion dynInc) \
        insert none ((Finset.univ \ S).image (some ∘ some)) =
        ({some none} : Finset (Option (Option K))) ∪ S.image (some ∘ some) := by
      ext l; rcases l with _ | (_ | i) <;> simp [dynInc]
    have hW_disj : Disjoint ({some none} : Finset (Option (Option K))) (S.image (some ∘ some)) := by simp
    unfold evalSubTN
    rw [← Equiv.sum_comp (equivLeg (Dom := Dom) hW).symm, ← Equiv.sum_comp (splitLeg hW_disj).symm,
      Fintype.sum_prod_type, ← Equiv.sum_comp (eqSingLeg (Dom := Dom) (some none)).symm, Finset.sum_comm,
      ← Equiv.sum_comp (eqImgLeg (Dom := Dom) (some ∘ some) hss S).symm]
    apply Finset.sum_congr rfl; intro bS _
    dsimp only [WFn]; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro w _
    rw [prod_subtype_insert (by simp), prod_subtype_image hss S]
    conv_rhs => rw [mul_comm]
    congr 1
    · apply Finset.prod_congr rfl; intro i _
      dsimp only [BFn]; apply congrArg (T (some (some i.val))); funext ⟨l, hl⟩
      rcases l with _ | (_ | j)
      · simp
      · exact absurd hl (by simp [dynInc])
      · have hji : j = i.val := by simpa [dynInc] using hl
        have hjS : j ∈ S := hji ▸ i.2
        have hnotO : (some (some j) : Option (Option K)) ∉ insert none ((Finset.univ \ S).image (some ∘ some)) := by
          simp [hji, i.2]
        have hnotW : (some (some j) : Option (Option K)) ∉ ({some none} : Finset (Option (Option K))) := by simp
        dsimp only [equivLeg, splitLeg, castLeg, mergeLeg, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
        simp only [hnotO, ↓reduceDIte, hnotW]
        exact (cast_sub_val (F := I_K) bS hji.symm i.2 hjS).trans
          (eqImgLeg_symm_apply (Dom := Dom) (some ∘ some) hss S bS j hjS (Finset.mem_image_of_mem _ hjS)).symm
    · apply congrArg (T (some none)); funext ⟨l, hl⟩
      rcases l with _ | (_ | j)
      · exact absurd hl (by simp [dynInc])
      · have hnotO : (some none : Option (Option K)) ∉ insert none ((Finset.univ \ S).image (some ∘ some)) := by simp
        dsimp only [equivLeg, splitLeg, castLeg, mergeLeg, eqSingLeg, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
        simp [hnotO]
      · by_cases hjS : j ∈ S
        · have hnotO : (some (some j) : Option (Option K)) ∉ insert none ((Finset.univ \ S).image (some ∘ some)) := by
            simp [hjS]
          have hnotW : (some (some j) : Option (Option K)) ∉ ({some none} : Finset (Option (Option K))) := by simp
          dsimp only [equivLeg, splitLeg, castLeg, mergeLeg, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
          simp only [hnotO, ↓reduceDIte, hnotW, mergeSub, hjS]
          exact (eqImgLeg_symm_apply (Dom := Dom) (some ∘ some) hss S bS j hjS (Finset.mem_image_of_mem _ hjS)).symm
        · have hO : (some (some j) : Option (Option K)) ∈ insert none ((Finset.univ \ S).image (some ∘ some)) := by
            simp [hjS]
          simp [hO, mergeSub, hjS]
  have hX_eq : ∀ S ∈ ℱ, ∀ (a : I_A) (bR : ∀ i : (Finset.univ \ S : Finset K), I_K i.val),
      (∑ bS : (∀ i : S, I_K i.val), (∏ i : S, BFn T₁ i.val a (bS i)) * WFn T₁ (mergeSub S bS bR)) =
      (∑ bS : (∀ i : S, I_K i.val), (∏ i : S, BFn T₂ i.val a (bS i)) * WFn T₂ (mergeSub S bS bR)) :=
    fun S hS a bR => by
      rw [hX_eval T₁ S a bR, hX_eval T₂ S a bR]
      exact congrFun (hPrem _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hS))) _
  have hFull_eval : ∀ (T : ∀ e, HNTensor Dom (dynInc e)),
      evalFullTN dynInc T ∅ emptyLegAssign =
      ∑ a : I_A, pFn T a * ∑ b : (∀ i : K, I_K i), (∏ i : K, BFn T i a (b i)) * WFn T b := by
    intro T
    have hcov : ((Finset.univ : Finset (Option (Option K))).biUnion dynInc) \ ∅ =
        ({none} : Finset (Option (Option K))) ∪ (Finset.univ.image (some ∘ some) ∪ {some none}) := by
      ext l; rcases l with _ | (_ | i)
      · simp only [Finset.mem_sdiff, Finset.notMem_empty, not_false_eq_true, and_true,
          Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton,
          true_or, iff_true]
        exact ⟨none, by simp [dynInc]⟩
      · simp only [Finset.mem_sdiff, Finset.notMem_empty, not_false_eq_true, and_true,
          Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton,
          or_true, iff_true]
        exact ⟨some none, by simp [dynInc]⟩
      · simp only [Finset.mem_sdiff, Finset.notMem_empty, not_false_eq_true, and_true,
          Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_image, Function.comp_apply, Option.some.injEq, reduceCtorEq, false_or, or_false]
        exact ⟨fun _ => ⟨i, rfl⟩, fun _ => ⟨some none, by simp [dynInc]⟩⟩
    have hd1 : Disjoint ({none} : Finset (Option (Option K))) (Finset.univ.image (some ∘ some) ∪ {some none}) := by
      simp
    have hd2 : Disjoint (Finset.univ.image (some ∘ some : K → Option (Option K))) {some none} := by
      simp [Finset.disjoint_left]
    let eqK : (∀ i : (Finset.univ : Finset K), Dom ((some ∘ some) i.val)) ≃ (∀ i : K, I_K i) :=
      { toFun := fun f i => f ⟨i, Finset.mem_univ i⟩, invFun := fun f i => f i.val,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    unfold evalFullTN evalSubTN
    rw [← Equiv.sum_comp (equivLeg (Dom := Dom) hcov).symm, ← Equiv.sum_comp (splitLeg hd1).symm,
      Fintype.sum_prod_type, ← Equiv.sum_comp (eqSingLeg (Dom := Dom) none).symm]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum, ← Equiv.sum_comp (splitLeg hd2).symm, Fintype.sum_prod_type,
      ← Equiv.sum_comp (eqImgLeg (Dom := Dom) (some ∘ some) hss Finset.univ).symm,
      ← Equiv.sum_comp eqK.symm]
    apply Finset.sum_congr rfl; intro b _
    rw [← Equiv.sum_comp (eqSingLeg (Dom := Dom) (some none)).symm]
    dsimp only [WFn]; rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro w _
    have huE : (Finset.univ : Finset (Option (Option K))) =
        insert none (insert (some none) (Finset.univ.image (some ∘ some))) := by
      ext e; rcases e with _ | (_ | i) <;> simp
    rw [prod_subtype_eq huE, prod_subtype_insert (by simp), prod_subtype_insert (by simp),
      prod_subtype_image hss Finset.univ]
    have hreorder : ∀ x y z : ℝ, x * (y * z) = x * (z * y) := fun x y z => by ring
    rw [hreorder]; congr 1
    · dsimp only [pFn]; apply congrArg (T none); funext ⟨l, hl⟩
      rcases l with _ | (_ | i)
      · dsimp only [equivLeg, splitLeg, castLeg, mergeLeg, eqSingLeg, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
        simp [Finset.notMem_empty]
      · exact absurd hl (by simp [dynInc])
      · exact absurd hl (by simp [dynInc])
    · congr 1
      · rw [prod_univ_subtype (fun i => BFn T i a (b i))]
        apply Finset.prod_congr rfl; intro i _
        dsimp only [BFn]; apply congrArg (T (some (some i.val))); funext ⟨l, hl⟩
        rcases l with _ | (_ | j)
        · dsimp only [equivLeg, splitLeg, castLeg, mergeLeg, eqSingLeg, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
          simp [Finset.notMem_empty]
        · exact absurd hl (by simp [dynInc])
        · have hji : j = i.val := by simpa [dynInc] using hl
          have hnot0 : (some (some j) : Option (Option K)) ∉ ({none} : Finset (Option (Option K))) := by simp
          have hInK : (some (some j) : Option (Option K)) ∈ (Finset.univ : Finset K).image (some ∘ some) :=
            Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
          dsimp only [equivLeg, splitLeg, castLeg, mergeLeg, eqK, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
          simp only [Finset.notMem_empty, ↓reduceDIte, hnot0, hInK]
          exact (eqImgLeg_symm_apply (Dom := Dom) (some ∘ some) hss Finset.univ
            (fun k : (Finset.univ : Finset K) => b k.val) j (Finset.mem_univ j) hInK).trans
            (cast_sub_val (F := I_K) (fun k : (Finset.univ : Finset K) => b k.val) hji.symm (Finset.mem_univ i.val) (Finset.mem_univ j)).symm
      · apply congrArg (T (some none)); funext ⟨l, hl⟩
        rcases l with _ | (_ | j)
        · exact absurd hl (by simp [dynInc])
        · have hnot0 : (some none : Option (Option K)) ∉ ({none} : Finset (Option (Option K))) := by simp
          have hnotK : (some none : Option (Option K)) ∉ (Finset.univ : Finset K).image (some ∘ some) := by simp
          dsimp only [equivLeg, splitLeg, castLeg, mergeLeg, eqSingLeg, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
          simp [Finset.notMem_empty, hnot0, hnotK]
        · have hnot0 : (some (some j) : Option (Option K)) ∉ ({none} : Finset (Option (Option K))) := by simp
          have hInK : (some (some j) : Option (Option K)) ∈ (Finset.univ : Finset K).image (some ∘ some) :=
            Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
          dsimp only [equivLeg, splitLeg, castLeg, mergeLeg, eqK, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
          simp only [Finset.notMem_empty, ↓reduceDIte, hnot0, hInK]
          exact eqImgLeg_symm_apply (Dom := Dom) (some ∘ some) hss Finset.univ
            (fun k : (Finset.univ : Finset K) => b k.val) j (Finset.mem_univ j) hInK
  funext x
  have hx : x = emptyLegAssign := by funext l; exact False.elim (Finset.notMem_empty l.val l.2)
  rw [hx, hFull_eval T₁, hFull_eval T₂]
  exact tensorDynBlockOpSwap_eq ℱ (pFn T₁) (pFn T₂) (BFn T₁) (BFn T₂) (WFn T₁) (WFn T₂)
    hK_eq hX_eq hpath

private lemma tnDynBlockOpSwap_toGeneral {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {K : Type} [Fintype K] [DecidableEq K]
    {X_T P_T F_A F_W I_A I_W : Finset V} {F I : K → Finset V}
    (ℱ : Finset (Finset K))
    (hX : X_T ⊆ P_T) (hFp : F_A ∪ Finset.univ.biUnion F ∪ F_W = P_T)
    (hFAF : ∀ i, Disjoint F_A (F i)) (hFAW : Disjoint F_A F_W)
    (hFF : ∀ i j, i ≠ j → Disjoint (F i) (F j)) (hFW : ∀ i, Disjoint (F i) F_W)
    (hlFAF : ∀ i, NoCrossLatent G F_A (F i)) (hlFAW : NoCrossLatent G F_A F_W)
    (hlFF : ∀ i j, i ≠ j → NoCrossLatent G (F i) (F j)) (hlFW : ∀ i, NoCrossLatent G (F i) F_W)
    (hIp : I_A ∪ Finset.univ.biUnion I ∪ I_W = P_T \ X_T)
    (hIAI : ∀ i, Disjoint I_A (I i)) (hIAW : Disjoint I_A I_W)
    (hII : ∀ i j, i ≠ j → Disjoint (I i) (I j)) (hIW : ∀ i, Disjoint (I i) I_W)
    (hIAPK : I_A ⊆ F_A ∪ Finset.univ.biUnion F)
    (hIPS : ∀ i, I i ⊆ F i ∪ F_W) (hIWFW : I_W ⊆ F_W)
    (hdFA : (F_A ∪ paSet G F_A) ∩ (P_T \ X_T) ⊆ I_A)
    (hdFi : ∀ i, (F i ∪ paSet G (F i)) ∩ (P_T \ X_T) ⊆ I_A ∪ I i)
    (hdFW : (F_W ∪ paSet G F_W) ∩ (P_T \ X_T) ⊆ Finset.univ.biUnion I ∪ I_W)
    (hKd : GeneralTNGenInvDerivable G 𝒟 ((F_A ∪ Finset.univ.biUnion F) \ I_A) (F_A ∪ Finset.univ.biUnion F))
    (hXd : ∀ S ∈ ℱ, GeneralTNGenInvDerivable G 𝒟 ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) (S.biUnion F ∪ F_W))
    (hpath : Relation.ReflTransGen (DynBlockOpSwapStep ℱ)
      ⟨false, false, fun _ => false, []⟩ ⟨true, true, fun _ => true, []⟩) :
    GeneralTNGenInvDerivable G 𝒟 X_T P_T := by
  let Fblk : Option (Option K) → Finset V
    | none => F_A | some none => F_W | some (some i) => F i
  let Ileg : Option (Option K) → Finset V
    | none => I_A | some none => I_W | some (some i) => I i
  refine .tnHyperGenInv Fblk Ileg (dynInc (K := K)) (dynPremises ℱ) hX ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (.ofSignedAlg (dynBlockOpSwap_hyperTNEntails ℱ hpath))
  · rw [← hFp]; ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨_ | (_ | i), hv⟩; exact Or.inl (Or.inl hv); exact Or.inr hv; exact Or.inl (Or.inr ⟨i, hv⟩)
    · rintro ((hv | ⟨i, hv⟩) | hv); exact ⟨none, hv⟩; exact ⟨some (some i), hv⟩; exact ⟨some none, hv⟩
  · intro e₁ e₂ hne
    rcases e₁ with _ | (_ | i) <;> rcases e₂ with _ | (_ | j)
    · exact absurd rfl hne
    · exact hFAW
    · exact hFAF j
    · exact hFAW.symm
    · exact absurd rfl hne
    · exact (hFW j).symm
    · exact (hFAF i).symm
    · exact hFW i
    · exact hFF i j (fun h => hne (by subst h; rfl))
  · intro e₁ e₂ hne
    rcases e₁ with _ | (_ | i) <;> rcases e₂ with _ | (_ | j)
    · exact absurd rfl hne
    · exact hlFAW
    · exact hlFAF j
    · exact hlFAW.symm
    · exact absurd rfl hne
    · exact (hlFW j).symm
    · exact (hlFAF i).symm
    · exact hlFW i
    · exact hlFF i j (fun h => hne (by subst h; rfl))
  · rw [← hIp]; ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨_ | (_ | i), hv⟩; exact Or.inl (Or.inl hv); exact Or.inr hv; exact Or.inl (Or.inr ⟨i, hv⟩)
    · rintro ((hv | ⟨i, hv⟩) | hv); exact ⟨none, hv⟩; exact ⟨some (some i), hv⟩; exact ⟨some none, hv⟩
  · intro l₁ l₂ hne
    rcases l₁ with _ | (_ | i) <;> rcases l₂ with _ | (_ | j)
    · exact absurd rfl hne
    · exact hIAW
    · exact hIAI j
    · exact hIAW.symm
    · exact absurd rfl hne
    · exact (hIW j).symm
    · exact (hIAI i).symm
    · exact hIW i
    · exact hII i j (fun h => hne (by subst h; rfl))
  · ext l; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    rcases l with _ | (_ | i)
    · exact ⟨none, by simp [dynInc]⟩
    · exact ⟨some none, by simp [dynInc]⟩
    · exact ⟨some none, by simp [dynInc]⟩
  · intro e v hv
    rcases e with _ | (_ | i)
    · exact Finset.mem_biUnion.mpr ⟨none, Finset.mem_singleton_self _, hdFA hv⟩
    · rcases Finset.mem_union.mp (hdFW hv) with hvI | hvW
      · rcases Finset.mem_biUnion.mp hvI with ⟨i, _, hvi⟩
        exact Finset.mem_biUnion.mpr ⟨some (some i), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hvi⟩
      · exact Finset.mem_biUnion.mpr ⟨some none, Finset.mem_insert_self _ _, hvW⟩
    · rcases Finset.mem_union.mp (hdFi i hv) with hvA | hvI
      · exact Finset.mem_biUnion.mpr ⟨none, Finset.mem_insert_self _ _, hvA⟩
      · exact Finset.mem_biUnion.mpr ⟨some (some i), Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hvI⟩
  · intro p hp
    simp only [dynPremises, Finset.mem_insert, Finset.mem_image] at hp
    rcases hp with rfl | ⟨S, _, rfl⟩
    · have hA : (insert (none : Option (Option K)) (Finset.univ.image (some ∘ some))).biUnion Fblk =
          F_A ∪ Finset.univ.biUnion F := by ext v; simp [Fblk]
      have hW : ((insert (none : Option (Option K)) ((Finset.univ : Finset K).image (some ∘ some))).biUnion dynInc) \
          (Finset.univ : Finset K).image (some ∘ some) = {none} := by
        ext l; rcases l with _ | (_ | i) <;> simp [dynInc]
      rw [hA, hW, Finset.singleton_biUnion]; exact hIAPK
    · have hA : (insert (some none : Option (Option K)) (S.image (some ∘ some))).biUnion Fblk =
          S.biUnion F ∪ F_W := by ext v; simp [Fblk]; exact or_comm
      have hW : ((insert (some none : Option (Option K)) (S.image (some ∘ some))).biUnion dynInc) \
          insert none ((Finset.univ \ S).image (some ∘ some)) =
          insert (some none) (S.image (some ∘ some)) := by
        ext l; rcases l with _ | (_ | i) <;> simp [dynInc]
      have hI : (insert (some none : Option (Option K)) (S.image (some ∘ some))).biUnion Ileg =
          S.biUnion I ∪ I_W := by ext v; simp [Ileg]; exact or_comm
      rw [hA, hW, hI]
      exact Finset.union_subset
        (Finset.biUnion_subset.mpr fun i hi => (hIPS i).trans (Finset.union_subset_union_left (Finset.subset_biUnion_of_mem F hi)))
        (hIWFW.trans Finset.subset_union_right)
  · intro p hp
    simp only [dynPremises, Finset.mem_insert, Finset.mem_image] at hp
    rcases hp with rfl | ⟨S, hS, rfl⟩
    · have hA : (insert (none : Option (Option K)) (Finset.univ.image (some ∘ some))).biUnion Fblk =
          F_A ∪ Finset.univ.biUnion F := by ext v; simp [Fblk]
      have hW : ((insert (none : Option (Option K)) ((Finset.univ : Finset K).image (some ∘ some))).biUnion dynInc) \
          (Finset.univ : Finset K).image (some ∘ some) = {none} := by
        ext l; rcases l with _ | (_ | i) <;> simp [dynInc]
      rw [hA, hW, Finset.singleton_biUnion]; exact hKd
    · have hA : (insert (some none : Option (Option K)) (S.image (some ∘ some))).biUnion Fblk =
          S.biUnion F ∪ F_W := by ext v; simp [Fblk]; exact or_comm
      have hW : ((insert (some none : Option (Option K)) (S.image (some ∘ some))).biUnion dynInc) \
          insert none ((Finset.univ \ S).image (some ∘ some)) =
          insert (some none) (S.image (some ∘ some)) := by
        ext l; rcases l with _ | (_ | i) <;> simp [dynInc]
      have hI : (insert (some none : Option (Option K)) (S.image (some ∘ some))).biUnion Ileg =
          S.biUnion I ∪ I_W := by ext v; simp [Ileg]; exact or_comm
      rw [hA, hW, hI]; exact hXd S hS

/-! #### 3.5: Embedding `tnTwoSidedForkOpSwap` (Level 11) & `tnTwoSidedOpSwap` (Level 10) into `tnHyperGenInv` -/

private inductive ForkLeg (K L : Type) where
  | lK | lX (r : L) | lB (i : K) | lY (i : K) | lE
  deriving DecidableEq

private instance {K L : Type} [Fintype K] [Fintype L] : Fintype (ForkLeg K L) :=
  Fintype.ofEquiv (Unit ⊕ L ⊕ K ⊕ K ⊕ Unit)
    { toFun := fun s => match s with
        | .inl () => .lK | .inr (.inl r) => .lX r | .inr (.inr (.inl i)) => .lB i
        | .inr (.inr (.inr (.inl i))) => .lY i | .inr (.inr (.inr (.inr ()))) => .lE
      invFun := fun f => match f with
        | .lK => .inl () | .lX r => .inr (.inl r) | .lB i => .inr (.inr (.inl i))
        | .lY i => .inr (.inr (.inr (.inl i))) | .lE => .inr (.inr (.inr (.inr ())))
      left_inv := fun s => by rcases s with ⟨⟩ | r | i | i | ⟨⟩ <;> rfl
      right_inv := fun f => by cases f <;> rfl }

private def forkInc {K L : Type} [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
    (par : K → L) : Option (Option K) → Finset (ForkLeg K L)
  | none => insert .lK (Finset.univ.image ForkLeg.lX)
  | some none => insert .lE (Finset.univ.image ForkLeg.lY)
  | some (some i) => {.lX (par i), .lB i, .lY i}

private def forkPremises {K L : Type} [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
    (par : K → L) (𝒢 : Finset (Finset L)) (ℱ : Finset (Finset K)) :
    Finset (Finset (Option (Option K)) × Finset (ForkLeg K L)) :=
  (𝒢.image fun T =>
    (insert none ((wiresOf par T).image (some ∘ some)),
     (Finset.univ \ T).image ForkLeg.lX ∪ (wiresOf par T).image ForkLeg.lY)) ∪
  (ℱ.image fun S =>
    (insert (some none) (S.image (some ∘ some)),
     (rootsOf par S).image ForkLeg.lX ∪ (Finset.univ \ S).image ForkLeg.lY))

private lemma twoSidedFork_hyperTNEntails {K L : Type} [Fintype K] [DecidableEq K]
    [Fintype L] [DecidableEq L]
    (par : K → L) (𝒢 : Finset (Finset L)) (ℱ : Finset (Finset K))
    (hpath : Relation.ReflTransGen (TwoSidedForkOpSwapStep par 𝒢 ℱ)
      ⟨false, false, fun _ => .f0⟩ ⟨true, true, fun _ => .f1⟩) :
    HyperTNEntails (forkInc par) (forkPremises par 𝒢 ℱ) := by
  intro Dom _ _ T₁ T₂ hPrem
  let Tx : L → Type := fun r => Dom (.lX r)
  let Ty : K → Type := fun i => Dom (.lY i)
  let TB : K → Type := fun i => Dom (.lB i)
  let TK := Dom .lK
  let TE := Dom .lE
  let KFn : (∀ e, HNTensor Dom (forkInc par e)) → (∀ r : L, Tx r) → ℝ := fun T x =>
    ∑ ak : TK, T none (fun l => match l with
      | ⟨.lK, _⟩ => ak | ⟨.lX r, _⟩ => x r
      | ⟨.lB _, h⟩ | ⟨.lY _, h⟩ | ⟨.lE, h⟩ => absurd h (by simp [forkInc]))
  let BFn : (∀ e, HNTensor Dom (forkInc par e)) → ∀ i : K, Tx (par i) → Ty i → ℝ := fun T i xi yi =>
    ∑ bi : TB i, T (some (some i)) (fun l => match l with
      | ⟨.lX r, h⟩ =>
          have hri : r = par i := by simpa [forkInc] using h
          cast (congrArg Tx hri.symm) xi
      | ⟨.lB j, h⟩ =>
          have hji : j = i := by simpa [forkInc] using h
          cast (congrArg TB hji.symm) bi
      | ⟨.lY j, h⟩ =>
          have hji : j = i := by simpa [forkInc] using h
          cast (congrArg Ty hji.symm) yi
      | ⟨.lK, h⟩ | ⟨.lE, h⟩ => absurd h (by simp [forkInc]))
  let EFn : (∀ e, HNTensor Dom (forkInc par e)) → (∀ i : K, Ty i) → ℝ := fun T y =>
    ∑ ae : TE, T (some none) (fun l => match l with
      | ⟨.lE, _⟩ => ae | ⟨.lY i, _⟩ => y i
      | ⟨.lK, h⟩ | ⟨.lX _, h⟩ | ⟨.lB _, h⟩ => absurd h (by simp [forkInc]))
  have hinjX : Function.Injective (ForkLeg.lX : L → ForkLeg K L) := fun _ _ h => ForkLeg.lX.inj h
  have hinjY : Function.Injective (ForkLeg.lY : K → ForkLeg K L) := fun _ _ h => ForkLeg.lY.inj h
  have hinjB : Function.Injective (ForkLeg.lB : K → ForkLeg K L) := fun _ _ h => ForkLeg.lB.inj h
  have hss : Function.Injective (some ∘ some : K → Option (Option K)) := fun _ _ h => Option.some.inj (Option.some.inj h)
  -- Match left premises `hY`
  have hY_eval : ∀ (T : ∀ e, HNTensor Dom (forkInc par e)) (Tset : Finset L)
      (xR : ∀ r : (Finset.univ \ Tset : Finset L), Tx r.val)
      (yW : ∀ i : wiresOf par Tset, Ty i.val),
      (∑ xT : (∀ r : Tset, Tx r.val),
        KFn T (mergeSub Tset xT xR) *
          ∏ i : wiresOf par Tset, BFn T i.val (xT ⟨par i.val, (Finset.mem_filter.mp i.2).2⟩) (yW i)) =
      evalSubTN (forkInc par) T (insert none ((wiresOf par Tset).image (some ∘ some)))
        ((Finset.univ \ Tset).image ForkLeg.lX ∪ (wiresOf par Tset).image ForkLeg.lY)
        (mergeLeg ((eqImgLeg (Dom := Dom) ForkLeg.lX hinjX (Finset.univ \ Tset)).symm xR)
          ((eqImgLeg (Dom := Dom) ForkLeg.lY hinjY (wiresOf par Tset)).symm yW)) := by
    intro T Tset xR yW
    let W := wiresOf par Tset
    have hWset : ((insert (none : Option (Option K)) (W.image (some ∘ some))).biUnion (forkInc par)) \
        ((Finset.univ \ Tset).image ForkLeg.lX ∪ W.image ForkLeg.lY) =
        Tset.image ForkLeg.lX ∪ ({ForkLeg.lK} ∪ W.image ForkLeg.lB) := by
      ext l; cases l with
      | lK => simp [forkInc]
      | lX r => simp [forkInc]
      | lB i => simp [forkInc]
      | lY i => simp [forkInc]
      | lE => simp [forkInc]
    have hd1 : Disjoint (Tset.image (ForkLeg.lX : L → ForkLeg K L)) ({ForkLeg.lK} ∪ W.image ForkLeg.lB) := by
      simp [Finset.disjoint_left]
    have hd2 : Disjoint ({ForkLeg.lK} : Finset (ForkLeg K L)) (W.image ForkLeg.lB) := by
      simp
    unfold evalSubTN
    rw [← Equiv.sum_comp (equivLeg (Dom := Dom) hWset).symm, ← Equiv.sum_comp (splitLeg hd1).symm,
      Fintype.sum_prod_type, ← Equiv.sum_comp (eqImgLeg (Dom := Dom) ForkLeg.lX hinjX Tset).symm]
    apply Finset.sum_congr rfl; intro xT _
    rw [← Equiv.sum_comp (splitLeg hd2).symm, Fintype.sum_prod_type, ← Equiv.sum_comp (eqSingLeg (Dom := Dom) .lK).symm]
    dsimp only [KFn, BFn]; rw [Fintype.prod_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro ak _
    rw [← Equiv.sum_comp (eqImgLeg (Dom := Dom) ForkLeg.lB hinjB W).symm, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro bW _
    rw [prod_subtype_insert (by simp), prod_subtype_image hss W]
    congr 1
    · apply congrArg (T none); funext ⟨l, hl⟩
      cases l with
      | lK =>
        have hnotO : (ForkLeg.lK : ForkLeg K L) ∉ (Finset.univ \ Tset).image ForkLeg.lX ∪ (wiresOf par Tset).image ForkLeg.lY := by simp
        have hnotT : (ForkLeg.lK : ForkLeg K L) ∉ Tset.image ForkLeg.lX := by simp
        dsimp only [W, equivLeg, splitLeg, castLeg, mergeLeg, eqSingLeg, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
        simp [hnotO, hnotT]
      | lX r =>
        by_cases hr : r ∈ Tset
        · have hnotO : (ForkLeg.lX r : ForkLeg K L) ∉ (Finset.univ \ Tset).image ForkLeg.lX ∪ (wiresOf par Tset).image ForkLeg.lY := by
            simp [hr]
          have hInT : (ForkLeg.lX r : ForkLeg K L) ∈ Tset.image ForkLeg.lX := Finset.mem_image_of_mem _ hr
          dsimp only [W, equivLeg, splitLeg, castLeg, mergeLeg, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
          simp only [hnotO, ↓reduceDIte, hInT, mergeSub, hr]
          exact (eqImgLeg_symm_apply (Dom := Dom) ForkLeg.lX hinjX Tset xT r hr hInT).symm
        · have hO : (ForkLeg.lX r : ForkLeg K L) ∈ (Finset.univ \ Tset).image ForkLeg.lX ∪ (wiresOf par Tset).image ForkLeg.lY :=
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr⟩, rfl⟩)
          have hInR : (ForkLeg.lX r : ForkLeg K L) ∈ (Finset.univ \ Tset).image ForkLeg.lX :=
            Finset.mem_image.mpr ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr⟩, rfl⟩
          dsimp only [W, mergeLeg, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
          simp only [hO, ↓reduceDIte, hInR, mergeSub, hr]
          exact (eqImgLeg_symm_apply (Dom := Dom) ForkLeg.lX hinjX (Finset.univ \ Tset) xR r
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr⟩) hInR).symm
      | lB _ | lY _ | lE => exact absurd hl (by simp [forkInc])
    · apply Finset.prod_congr rfl; intro i _
      apply congrArg (T (some (some i.val))); funext ⟨l, hl⟩
      cases l with
      | lX r =>
        have hri : r = par i.val := by simpa [forkInc] using hl
        have hrT : r ∈ Tset := hri ▸ (Finset.mem_filter.mp i.2).2
        have hnotO : (ForkLeg.lX r : ForkLeg K L) ∉ (Finset.univ \ Tset).image ForkLeg.lX ∪ (wiresOf par Tset).image ForkLeg.lY := by
          simp [hrT]
        have hInT : (ForkLeg.lX r : ForkLeg K L) ∈ Tset.image ForkLeg.lX := Finset.mem_image_of_mem _ hrT
        dsimp only [W, equivLeg, splitLeg, castLeg, mergeLeg, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
        simp only [hnotO, ↓reduceDIte, hInT]
        exact (cast_sub_val (F := Tx) xT hri.symm (Finset.mem_filter.mp i.2).2 hrT).trans
          (eqImgLeg_symm_apply (Dom := Dom) ForkLeg.lX hinjX Tset xT r hrT hInT).symm
      | lB j =>
        have hji : j = i.val := by simpa [forkInc] using hl
        have hjW : j ∈ wiresOf par Tset := hji ▸ i.2
        have hnotO : (ForkLeg.lB j : ForkLeg K L) ∉ (Finset.univ \ Tset).image ForkLeg.lX ∪ (wiresOf par Tset).image ForkLeg.lY := by simp
        have hnotT : (ForkLeg.lB j : ForkLeg K L) ∉ Tset.image ForkLeg.lX := by simp
        have hnotK : (ForkLeg.lB j : ForkLeg K L) ∉ ({ForkLeg.lK} : Finset (ForkLeg K L)) := by simp
        dsimp only [W, equivLeg, splitLeg, castLeg, mergeLeg, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
        simp only [hnotO, ↓reduceDIte, hnotT, hnotK]
        exact (cast_sub_val (F := TB) bW hji.symm i.2 hjW).trans
          (eqImgLeg_symm_apply (Dom := Dom) ForkLeg.lB hinjB (wiresOf par Tset) bW j hjW (Finset.mem_image_of_mem _ hjW)).symm
      | lY j =>
        have hji : j = i.val := by simpa [forkInc] using hl
        have hjW : j ∈ wiresOf par Tset := hji ▸ i.2
        have hO : (ForkLeg.lY j : ForkLeg K L) ∈ (Finset.univ \ Tset).image ForkLeg.lX ∪ (wiresOf par Tset).image ForkLeg.lY :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ hjW)
        have hnotL : (ForkLeg.lY j : ForkLeg K L) ∉ (Finset.univ \ Tset).image ForkLeg.lX := by simp
        dsimp only [W, mergeLeg, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
        simp only [hO, ↓reduceDIte, hnotL]
        exact (cast_sub_val (F := Ty) yW hji.symm i.2 hjW).trans
          (eqImgLeg_symm_apply (Dom := Dom) ForkLeg.lY hinjY (wiresOf par Tset) yW j hjW (Finset.mem_image_of_mem _ hjW)).symm
      | lK | lE => exact absurd hl (by simp [forkInc])
  -- Match right premises `hX`
  have hmem_roots : ∀ {S : Finset K} {i : K}, i ∈ S → par i ∈ rootsOf par S :=
    fun hi => Finset.mem_image_of_mem par hi
  have hX_eval : ∀ (T : ∀ e, HNTensor Dom (forkInc par e)) (S : Finset K)
      (xS : ∀ r : rootsOf par S, Tx r.val)
      (yR : ∀ i : (Finset.univ \ S : Finset K), Ty i.val),
      (∑ yS : (∀ i : S, Ty i.val),
        (∏ i : S, BFn T i.val (xS ⟨par i.val, hmem_roots i.2⟩) (yS i)) *
          EFn T (mergeSub S yS yR)) =
      evalSubTN (forkInc par) T (insert (some none) (S.image (some ∘ some)))
        ((rootsOf par S).image ForkLeg.lX ∪ (Finset.univ \ S).image ForkLeg.lY)
        (mergeLeg ((eqImgLeg (Dom := Dom) ForkLeg.lX hinjX (rootsOf par S)).symm xS)
          ((eqImgLeg (Dom := Dom) ForkLeg.lY hinjY (Finset.univ \ S)).symm yR)) := by
    intro T S xS yR
    have hWset : ((insert (some none : Option (Option K)) (S.image (some ∘ some))).biUnion (forkInc par)) \
        ((rootsOf par S).image ForkLeg.lX ∪ (Finset.univ \ S).image ForkLeg.lY) =
        S.image ForkLeg.lY ∪ (S.image ForkLeg.lB ∪ {ForkLeg.lE}) := by
      ext l; cases l with
      | lK => simp [forkInc]
      | lX r =>
        simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image,
          Finset.mem_union, Finset.mem_singleton, rootsOf]
        constructor
        · rintro ⟨⟨_ | (_ | i), hi, hri⟩, hnot⟩
          · simp at hi
          · simp [forkInc] at hri
          · simp only [Function.comp_apply, Option.some.injEq, reduceCtorEq, false_or] at hi
            rcases hi with ⟨j, hjS, rfl⟩
            have hpar : r = par j := by simpa [forkInc] using hri
            exact absurd (Or.inl ⟨r, ⟨j, hjS, hpar.symm⟩, rfl⟩) hnot
        · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | h) <;> cases h
      | lB i => simp [forkInc]
      | lY i => simp [forkInc]
      | lE => simp [forkInc]
    have hd1 : Disjoint (S.image (ForkLeg.lY : K → ForkLeg K L)) (S.image ForkLeg.lB ∪ {ForkLeg.lE}) := by
      simp [Finset.disjoint_left]
    have hd2 : Disjoint (S.image (ForkLeg.lB : K → ForkLeg K L)) {ForkLeg.lE} := by
      simp [Finset.disjoint_left]
    unfold evalSubTN
    rw [← Equiv.sum_comp (equivLeg (Dom := Dom) hWset).symm, ← Equiv.sum_comp (splitLeg hd1).symm,
      Fintype.sum_prod_type, ← Equiv.sum_comp (eqImgLeg (Dom := Dom) ForkLeg.lY hinjY S).symm]
    apply Finset.sum_congr rfl; intro yS _
    rw [← Equiv.sum_comp (splitLeg hd2).symm, Fintype.sum_prod_type,
      ← Equiv.sum_comp (eqImgLeg (Dom := Dom) ForkLeg.lB hinjB S).symm]
    dsimp only [BFn, EFn]; rw [Fintype.prod_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro bS _
    rw [← Equiv.sum_comp (eqSingLeg (Dom := Dom) .lE).symm, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ae _
    rw [prod_subtype_insert (by simp), prod_subtype_image hss S]
    conv_rhs => rw [mul_comm]
    congr 1
    · apply Finset.prod_congr rfl; intro i _
      apply congrArg (T (some (some i.val))); funext ⟨l, hl⟩
      cases l with
      | lX r =>
        have hri : r = par i.val := by simpa [forkInc] using hl
        have hrR : r ∈ rootsOf par S := hri ▸ hmem_roots i.2
        have hO : (ForkLeg.lX r : ForkLeg K L) ∈ (rootsOf par S).image ForkLeg.lX ∪ (Finset.univ \ S).image ForkLeg.lY :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ hrR)
        have hInR : (ForkLeg.lX r : ForkLeg K L) ∈ (rootsOf par S).image ForkLeg.lX := Finset.mem_image_of_mem _ hrR
        dsimp only [mergeLeg, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
        simp only [hO, ↓reduceDIte, hInR]
        rw [eqImgLeg_symm_apply (Dom := Dom) ForkLeg.lX hinjX (rootsOf par S) xS r hrR hInR]
        exact cast_sub_val (F := Tx) xS hri.symm (hmem_roots i.2) hrR
      | lB j =>
        have hji : j = i.val := by simpa [forkInc] using hl
        have hjS : j ∈ S := hji ▸ i.2
        have hnotO : (ForkLeg.lB j : ForkLeg K L) ∉ (rootsOf par S).image ForkLeg.lX ∪ (Finset.univ \ S).image ForkLeg.lY := by simp
        have hnotY : (ForkLeg.lB j : ForkLeg K L) ∉ S.image ForkLeg.lY := by simp
        have hInB : (ForkLeg.lB j : ForkLeg K L) ∈ S.image ForkLeg.lB := Finset.mem_image_of_mem _ hjS
        dsimp only [equivLeg, splitLeg, castLeg, mergeLeg, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
        simp only [hnotO, ↓reduceDIte, hnotY, hInB]
        rw [eqImgLeg_symm_apply (Dom := Dom) ForkLeg.lB hinjB S bS j hjS hInB]
        exact cast_sub_val (F := TB) bS hji.symm i.2 hjS
      | lY j =>
        have hji : j = i.val := by simpa [forkInc] using hl
        have hjS : j ∈ S := hji ▸ i.2
        have hnotO : (ForkLeg.lY j : ForkLeg K L) ∉ (rootsOf par S).image ForkLeg.lX ∪ (Finset.univ \ S).image ForkLeg.lY := by
          simp [hji, i.2]
        have hInY : (ForkLeg.lY j : ForkLeg K L) ∈ S.image ForkLeg.lY := Finset.mem_image_of_mem _ hjS
        dsimp only [equivLeg, splitLeg, castLeg, mergeLeg, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
        simp only [hnotO, ↓reduceDIte, hInY]
        rw [eqImgLeg_symm_apply (Dom := Dom) ForkLeg.lY hinjY S yS j hjS hInY]
        exact cast_sub_val (F := Ty) yS hji.symm i.2 hjS
      | lK | lE => exact absurd hl (by simp [forkInc])
    · apply congrArg (T (some none)); funext ⟨l, hl⟩
      cases l with
      | lE =>
        have hnotO : (ForkLeg.lE : ForkLeg K L) ∉ (rootsOf par S).image ForkLeg.lX ∪ (Finset.univ \ S).image ForkLeg.lY := by simp
        have hnotY : (ForkLeg.lE : ForkLeg K L) ∉ S.image ForkLeg.lY := by simp
        have hnotB : (ForkLeg.lE : ForkLeg K L) ∉ S.image ForkLeg.lB := by simp
        dsimp only [equivLeg, splitLeg, castLeg, mergeLeg, eqSingLeg, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
        simp [hnotO, hnotY, hnotB]
      | lY j =>
        by_cases hjS : j ∈ S
        · have hnotO : (ForkLeg.lY j : ForkLeg K L) ∉ (rootsOf par S).image ForkLeg.lX ∪ (Finset.univ \ S).image ForkLeg.lY := by
            simp [hjS]
          have hInY : (ForkLeg.lY j : ForkLeg K L) ∈ S.image ForkLeg.lY := Finset.mem_image_of_mem _ hjS
          dsimp only [equivLeg, splitLeg, castLeg, mergeLeg, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
          simp only [hnotO, ↓reduceDIte, hInY, mergeSub, hjS]
          exact (eqImgLeg_symm_apply (Dom := Dom) ForkLeg.lY hinjY S yS j hjS hInY).symm
        · have hO : (ForkLeg.lY j : ForkLeg K L) ∈ (rootsOf par S).image ForkLeg.lX ∪ (Finset.univ \ S).image ForkLeg.lY :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩, rfl⟩)
          have hnotL : (ForkLeg.lY j : ForkLeg K L) ∉ (rootsOf par S).image ForkLeg.lX := by simp
          dsimp only [mergeLeg, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
          simp only [hO, ↓reduceDIte, hnotL, mergeSub, hjS]
          exact (eqImgLeg_symm_apply (Dom := Dom) ForkLeg.lY hinjY (Finset.univ \ S) yR j
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩)
            (Finset.mem_image.mpr ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩, rfl⟩)).symm
      | lK | lX _ | lB _ => exact absurd hl (by simp [forkInc])
  -- Match full contraction
  have hFull_eval : ∀ (T : ∀ e, HNTensor Dom (forkInc par e)),
      evalFullTN (forkInc par) T ∅ emptyLegAssign =
      ∑ x : (∀ r : L, Tx r), ∑ y : (∀ i : K, Ty i),
        KFn T x * (∏ i : K, BFn T i (x (par i)) (y i)) * EFn T y := by
    intro T
    have hcov : ((Finset.univ : Finset (Option (Option K))).biUnion (forkInc par)) \ ∅ =
        Finset.univ.image ForkLeg.lX ∪ (Finset.univ.image ForkLeg.lY ∪ ({ForkLeg.lK} ∪ (Finset.univ.image ForkLeg.lB ∪ {ForkLeg.lE}))) := by
      ext l
      simp only [Finset.mem_sdiff, Finset.notMem_empty, not_false_eq_true, and_true,
        Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
        Finset.mem_singleton]
      cases l with
      | lK => exact ⟨fun _ => Or.inr (Or.inr (Or.inl rfl)), fun _ => ⟨none, by simp [forkInc]⟩⟩
      | lX r => exact ⟨fun _ => Or.inl ⟨r, rfl⟩, fun _ => ⟨none, by simp [forkInc]⟩⟩
      | lB i => exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))), fun _ => ⟨some (some i), by simp [forkInc]⟩⟩
      | lY i => exact ⟨fun _ => Or.inr (Or.inl ⟨i, rfl⟩), fun _ => ⟨some none, by simp [forkInc]⟩⟩
      | lE => exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inr rfl))), fun _ => ⟨some none, by simp [forkInc]⟩⟩
    have hd1 : Disjoint (Finset.univ.image (ForkLeg.lX : L → ForkLeg K L))
        (Finset.univ.image ForkLeg.lY ∪ ({ForkLeg.lK} ∪ (Finset.univ.image ForkLeg.lB ∪ {ForkLeg.lE}))) := by
      simp [Finset.disjoint_left]
    have hd2 : Disjoint (Finset.univ.image (ForkLeg.lY : K → ForkLeg K L))
        ({ForkLeg.lK} ∪ (Finset.univ.image ForkLeg.lB ∪ {ForkLeg.lE})) := by
      simp [Finset.disjoint_left]
    have hd3 : Disjoint ({ForkLeg.lK} : Finset (ForkLeg K L)) (Finset.univ.image ForkLeg.lB ∪ {ForkLeg.lE}) := by
      simp
    have hd4 : Disjoint (Finset.univ.image (ForkLeg.lB : K → ForkLeg K L)) {ForkLeg.lE} := by
      simp [Finset.disjoint_left]
    let eqL : (∀ r : (Finset.univ : Finset L), Dom (ForkLeg.lX r.val)) ≃ (∀ r : L, Tx r) :=
      { toFun := fun f r => f ⟨r, Finset.mem_univ r⟩, invFun := fun f r => f r.val,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    let eqKy : (∀ i : (Finset.univ : Finset K), Dom (ForkLeg.lY i.val)) ≃ (∀ i : K, Ty i) :=
      { toFun := fun f i => f ⟨i, Finset.mem_univ i⟩, invFun := fun f i => f i.val,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    let eqKb : (∀ i : (Finset.univ : Finset K), Dom (ForkLeg.lB i.val)) ≃ (∀ i : K, TB i) :=
      { toFun := fun f i => f ⟨i, Finset.mem_univ i⟩, invFun := fun f i => f i.val,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    unfold evalFullTN evalSubTN
    rw [← Equiv.sum_comp (equivLeg (Dom := Dom) hcov).symm, ← Equiv.sum_comp (splitLeg hd1).symm,
      Fintype.sum_prod_type, ← Equiv.sum_comp (eqImgLeg (Dom := Dom) ForkLeg.lX hinjX Finset.univ).symm,
      ← Equiv.sum_comp eqL.symm]
    apply Finset.sum_congr rfl; intro x _
    rw [← Equiv.sum_comp (splitLeg hd2).symm, Fintype.sum_prod_type,
      ← Equiv.sum_comp (eqImgLeg (Dom := Dom) ForkLeg.lY hinjY Finset.univ).symm,
      ← Equiv.sum_comp eqKy.symm]
    apply Finset.sum_congr rfl; intro y _
    rw [← Equiv.sum_comp (splitLeg hd3).symm, Fintype.sum_prod_type, ← Equiv.sum_comp (eqSingLeg (Dom := Dom) .lK).symm]
    dsimp only [KFn, BFn, EFn]; rw [Fintype.prod_sum, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro ak _
    rw [← Equiv.sum_comp (splitLeg hd4).symm, Fintype.sum_prod_type,
      ← Equiv.sum_comp (eqImgLeg (Dom := Dom) ForkLeg.lB hinjB Finset.univ).symm,
      ← Equiv.sum_comp eqKb.symm]
    have hpull : ∀ (u : ℝ) (f : (∀ i : K, TB i) → ℝ) (g : TE → ℝ),
        (u * ∑ b, f b) * ∑ ae, g ae = ∑ b, ∑ ae, u * f b * g ae := fun u f g => by
      rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    rw [hpull]
    apply Finset.sum_congr rfl; intro b _
    rw [← Equiv.sum_comp (eqSingLeg (Dom := Dom) .lE).symm]
    apply Finset.sum_congr rfl; intro ae _
    have huE : (Finset.univ : Finset (Option (Option K))) =
        insert none (insert (some none) (Finset.univ.image (some ∘ some))) := by
      ext e; rcases e with _ | (_ | i) <;> simp
    rw [prod_subtype_eq huE, prod_subtype_insert (by simp), prod_subtype_insert (by simp),
      prod_subtype_image hss Finset.univ]
    have hreorder : ∀ u v w : ℝ, u * (v * w) = u * w * v := fun u v w => by ring
    rw [hreorder]; congr 1
    · congr 1
      · apply congrArg (T none); funext ⟨l, hl⟩
        cases l with
        | lK =>
          dsimp only [equivLeg, splitLeg, castLeg, mergeLeg, eqSingLeg, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
          simp [Finset.notMem_empty]
        | lX r =>
          have hInX : (ForkLeg.lX r : ForkLeg K L) ∈ Finset.univ.image ForkLeg.lX :=
            Finset.mem_image_of_mem _ (Finset.mem_univ r)
          dsimp only [equivLeg, splitLeg, castLeg, mergeLeg, eqL, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
          simp only [Finset.notMem_empty, ↓reduceDIte, hInX]
          exact eqImgLeg_symm_apply (Dom := Dom) ForkLeg.lX hinjX Finset.univ
            (fun r' : (Finset.univ : Finset L) => x r'.val) r (Finset.mem_univ r) hInX
        | lB _ | lY _ | lE => exact absurd hl (by simp [forkInc])
      · rw [prod_univ_subtype (fun i => T (some (some i)) _)]
        apply Finset.prod_congr rfl; intro i _
        apply congrArg (T (some (some i.val))); funext ⟨l, hl⟩
        cases l with
        | lX r =>
          have hri : r = par i.val := by simpa [forkInc] using hl
          have hInX : (ForkLeg.lX r : ForkLeg K L) ∈ Finset.univ.image ForkLeg.lX :=
            Finset.mem_image_of_mem _ (Finset.mem_univ r)
          dsimp only [equivLeg, splitLeg, castLeg, mergeLeg, eqL, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
          simp only [Finset.notMem_empty, ↓reduceDIte, hInX]
          rw [eqImgLeg_symm_apply (Dom := Dom) ForkLeg.lX hinjX Finset.univ
            (fun r' : (Finset.univ : Finset L) => x r'.val) r (Finset.mem_univ r) hInX]
          exact (cast_sub_val (F := Tx) (fun r' : (Finset.univ : Finset L) => x r'.val)
            hri.symm (Finset.mem_univ (par i.val)) (Finset.mem_univ r)).symm
        | lB j =>
          have hji : j = i.val := by simpa [forkInc] using hl
          have hnotX : (ForkLeg.lB j : ForkLeg K L) ∉ Finset.univ.image ForkLeg.lX := by simp
          have hnotY : (ForkLeg.lB j : ForkLeg K L) ∉ Finset.univ.image ForkLeg.lY := by simp
          have hnotK : (ForkLeg.lB j : ForkLeg K L) ∉ ({ForkLeg.lK} : Finset (ForkLeg K L)) := by simp
          have hInB : (ForkLeg.lB j : ForkLeg K L) ∈ Finset.univ.image ForkLeg.lB :=
            Finset.mem_image_of_mem _ (Finset.mem_univ j)
          dsimp only [equivLeg, splitLeg, castLeg, mergeLeg, eqKb, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
          simp only [Finset.notMem_empty, ↓reduceDIte, hnotX, hnotY, hnotK, hInB]
          rw [eqImgLeg_symm_apply (Dom := Dom) ForkLeg.lB hinjB Finset.univ
            (fun k : (Finset.univ : Finset K) => b k.val) j (Finset.mem_univ j) hInB]
          exact (cast_sub_val (F := TB) (fun k : (Finset.univ : Finset K) => b k.val)
            hji.symm (Finset.mem_univ i.val) (Finset.mem_univ j)).symm
        | lY j =>
          have hji : j = i.val := by simpa [forkInc] using hl
          have hnotX : (ForkLeg.lY j : ForkLeg K L) ∉ Finset.univ.image ForkLeg.lX := by simp
          have hInY : (ForkLeg.lY j : ForkLeg K L) ∈ Finset.univ.image ForkLeg.lY :=
            Finset.mem_image_of_mem _ (Finset.mem_univ j)
          dsimp only [equivLeg, splitLeg, castLeg, mergeLeg, eqKy, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
          simp only [Finset.notMem_empty, ↓reduceDIte, hnotX, hInY]
          rw [eqImgLeg_symm_apply (Dom := Dom) ForkLeg.lY hinjY Finset.univ
            (fun k : (Finset.univ : Finset K) => y k.val) j (Finset.mem_univ j) hInY]
          exact (cast_sub_val (F := Ty) (fun k : (Finset.univ : Finset K) => y k.val)
            hji.symm (Finset.mem_univ i.val) (Finset.mem_univ j)).symm
        | lK | lE => exact absurd hl (by simp [forkInc])
    · apply congrArg (T (some none)); funext ⟨l, hl⟩
      cases l with
      | lE =>
        dsimp only [equivLeg, splitLeg, castLeg, mergeLeg, eqSingLeg, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
        simp [Finset.notMem_empty]
      | lY j =>
        have hnotX : (ForkLeg.lY j : ForkLeg K L) ∉ Finset.univ.image ForkLeg.lX := by simp
        have hInY : (ForkLeg.lY j : ForkLeg K L) ∈ Finset.univ.image ForkLeg.lY :=
          Finset.mem_image_of_mem _ (Finset.mem_univ j)
        dsimp only [equivLeg, splitLeg, castLeg, mergeLeg, eqKy, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
        simp only [Finset.notMem_empty, ↓reduceDIte, hnotX, hInY]
        exact eqImgLeg_symm_apply (Dom := Dom) ForkLeg.lY hinjY Finset.univ
          (fun k : (Finset.univ : Finset K) => y k.val) j (Finset.mem_univ j) hInY
      | lK | lX _ | lB _ => exact absurd hl (by simp [forkInc])
  funext x
  have hx : x = emptyLegAssign := by funext l; exact False.elim (Finset.notMem_empty l.val l.2)
  rw [hx, hFull_eval T₁, hFull_eval T₂]
  refine tensorTwoSidedForkOpSwap_eq par 𝒢 ℱ (KFn T₁) (KFn T₂) (BFn T₁) (BFn T₂) (EFn T₁) (EFn T₂)
    (fun Tset hT xR yW => ?_) (fun S hS xS yR => ?_) hpath
  · rw [hY_eval T₁ Tset xR yW, hY_eval T₂ Tset xR yW]
    exact congrFun (hPrem _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hT))) _
  · rw [hX_eval T₁ S xS yR, hX_eval T₂ S xS yR]
    exact congrFun (hPrem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hS))) _

private lemma tnTwoSidedForkOpSwap_toGeneral {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {K L : Type} [Fintype K] [DecidableEq K]
    [Fintype L] [DecidableEq L]
    {X_T P_T F_K F_E I_K I_E : Finset V} {I_x : L → Finset V} {F_B I_B I_y : K → Finset V}
    (par : K → L) (𝒢 : Finset (Finset L)) (ℱ : Finset (Finset K))
    (hX : X_T ⊆ P_T) (hFp : F_K ∪ Finset.univ.biUnion F_B ∪ F_E = P_T)
    (hFK_FB : ∀ i, Disjoint F_K (F_B i)) (hFK_FE : Disjoint F_K F_E)
    (hFB_FB : ∀ i j, i ≠ j → Disjoint (F_B i) (F_B j)) (hFB_FE : ∀ i, Disjoint (F_B i) F_E)
    (hlFK_FB : ∀ i, NoCrossLatent G F_K (F_B i)) (hlFK_FE : NoCrossLatent G F_K F_E)
    (hlFB_FB : ∀ i j, i ≠ j → NoCrossLatent G (F_B i) (F_B j)) (hlFB_FE : ∀ i, NoCrossLatent G (F_B i) F_E)
    (hIp : I_K ∪ Finset.univ.biUnion I_x ∪ Finset.univ.biUnion I_B ∪ Finset.univ.biUnion I_y ∪ I_E = P_T \ X_T)
    (hIK_Ix : ∀ r, Disjoint I_K (I_x r)) (hIK_IB : ∀ i, Disjoint I_K (I_B i))
    (hIK_Iy : ∀ i, Disjoint I_K (I_y i)) (hIK_IE : Disjoint I_K I_E)
    (hIx_Ix : ∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (I_x r₁) (I_x r₂))
    (hIx_IB : ∀ r j, Disjoint (I_x r) (I_B j)) (hIx_Iy : ∀ r j, Disjoint (I_x r) (I_y j))
    (hIx_IE : ∀ r, Disjoint (I_x r) I_E) (hIB_IB : ∀ i j, i ≠ j → Disjoint (I_B i) (I_B j))
    (hIB_Iy : ∀ i j, Disjoint (I_B i) (I_y j)) (hIB_IE : ∀ i, Disjoint (I_B i) I_E)
    (hIy_Iy : ∀ i j, i ≠ j → Disjoint (I_y i) (I_y j)) (hIy_IE : ∀ i, Disjoint (I_y i) I_E)
    (hIK_sub : I_K ⊆ F_K) (hIx_sub : ∀ r, I_x r ⊆ F_K)
    (hIB_sub : ∀ i, I_B i ⊆ F_B i) (hIy_sub : ∀ i, I_y i ⊆ F_B i) (hIE_sub : I_E ⊆ F_E)
    (hdFK : (F_K ∪ paSet G F_K) ∩ (P_T \ X_T) ⊆ I_K ∪ Finset.univ.biUnion I_x)
    (hdFB : ∀ i, (F_B i ∪ paSet G (F_B i)) ∩ (P_T \ X_T) ⊆ I_x (par i) ∪ I_B i ∪ I_y i)
    (hdFE : (F_E ∪ paSet G F_E) ∩ (P_T \ X_T) ⊆ Finset.univ.biUnion I_y ∪ I_E)
    (hYd : ∀ T ∈ 𝒢, GeneralTNGenInvDerivable G 𝒟
      ((F_K ∪ (wiresOf par T).biUnion F_B) \ (I_K ∪ T.biUnion I_x ∪ (wiresOf par T).biUnion I_B))
      (F_K ∪ (wiresOf par T).biUnion F_B))
    (hXd : ∀ S ∈ ℱ, GeneralTNGenInvDerivable G 𝒟
      ((S.biUnion F_B ∪ F_E) \ (S.biUnion I_B ∪ S.biUnion I_y ∪ I_E)) (S.biUnion F_B ∪ F_E))
    (hpath : Relation.ReflTransGen (TwoSidedForkOpSwapStep par 𝒢 ℱ)
      ⟨false, false, fun _ => .f0⟩ ⟨true, true, fun _ => .f1⟩) :
    GeneralTNGenInvDerivable G 𝒟 X_T P_T := by
  let Fblk : Option (Option K) → Finset V
    | none => F_K | some none => F_E | some (some i) => F_B i
  let Ileg : ForkLeg K L → Finset V
    | .lK => I_K | .lX r => I_x r | .lB i => I_B i | .lY i => I_y i | .lE => I_E
  refine .tnHyperGenInv Fblk Ileg (forkInc par) (forkPremises par 𝒢 ℱ) hX ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (.ofSignedAlg (twoSidedFork_hyperTNEntails par 𝒢 ℱ hpath))
  · rw [← hFp]; ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨_ | (_ | i), hv⟩; exact Or.inl (Or.inl hv); exact Or.inr hv; exact Or.inl (Or.inr ⟨i, hv⟩)
    · rintro ((hv | ⟨i, hv⟩) | hv); exact ⟨none, hv⟩; exact ⟨some (some i), hv⟩; exact ⟨some none, hv⟩
  · intro e₁ e₂ hne
    rcases e₁ with _ | (_ | i) <;> rcases e₂ with _ | (_ | j)
    · exact absurd rfl hne
    · exact hFK_FE
    · exact hFK_FB j
    · exact hFK_FE.symm
    · exact absurd rfl hne
    · exact (hFB_FE j).symm
    · exact (hFK_FB i).symm
    · exact hFB_FE i
    · exact hFB_FB i j (fun h => hne (by subst h; rfl))
  · intro e₁ e₂ hne
    rcases e₁ with _ | (_ | i) <;> rcases e₂ with _ | (_ | j)
    · exact absurd rfl hne
    · exact hlFK_FE
    · exact hlFK_FB j
    · exact hlFK_FE.symm
    · exact absurd rfl hne
    · exact (hlFB_FE j).symm
    · exact (hlFK_FB i).symm
    · exact hlFB_FE i
    · exact hlFB_FB i j (fun h => hne (by subst h; rfl))
  · rw [← hIp]; ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨l, hv⟩; cases l
      · exact Or.inl (Or.inl (Or.inl (Or.inl hv)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, hv⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨_, hv⟩))
      · exact Or.inl (Or.inr ⟨_, hv⟩)
      · exact Or.inr hv
    · rintro ((((hv | ⟨r, hv⟩) | ⟨i, hv⟩) | ⟨i, hv⟩) | hv)
      · exact ⟨.lK, hv⟩
      · exact ⟨.lX r, hv⟩
      · exact ⟨.lB i, hv⟩
      · exact ⟨.lY i, hv⟩
      · exact ⟨.lE, hv⟩
  · intro l₁ l₂ hne
    cases l₁ <;> cases l₂
    · exact absurd rfl hne
    · exact hIK_Ix _
    · exact hIK_IB _
    · exact hIK_Iy _
    · exact hIK_IE
    · exact (hIK_Ix _).symm
    · exact hIx_Ix _ _ (fun h => hne (by subst h; rfl))
    · exact hIx_IB _ _
    · exact hIx_Iy _ _
    · exact hIx_IE _
    · exact (hIK_IB _).symm
    · exact (hIx_IB _ _).symm
    · exact hIB_IB _ _ (fun h => hne (by subst h; rfl))
    · exact hIB_Iy _ _
    · exact hIB_IE _
    · exact (hIK_Iy _).symm
    · exact (hIx_Iy _ _).symm
    · exact (hIB_Iy _ _).symm
    · exact hIy_Iy _ _ (fun h => hne (by subst h; rfl))
    · exact hIy_IE _
    · exact hIK_IE.symm
    · exact (hIx_IE _).symm
    · exact (hIB_IE _).symm
    · exact (hIy_IE _).symm
    · exact absurd rfl hne
  · ext l; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    cases l with
    | lK => exact ⟨none, by simp [forkInc]⟩
    | lX r => exact ⟨none, by simp [forkInc]⟩
    | lB i => exact ⟨some (some i), by simp [forkInc]⟩
    | lY i => exact ⟨some none, by simp [forkInc]⟩
    | lE => exact ⟨some none, by simp [forkInc]⟩
  · intro e v hv
    rcases e with _ | (_ | i)
    · rcases Finset.mem_union.mp (hdFK hv) with hvK | hvX
      · exact Finset.mem_biUnion.mpr ⟨.lK, Finset.mem_insert_self _ _, hvK⟩
      · rcases Finset.mem_biUnion.mp hvX with ⟨r, _, hvr⟩
        exact Finset.mem_biUnion.mpr ⟨.lX r, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ r)), hvr⟩
    · rcases Finset.mem_union.mp (hdFE hv) with hvY | hvE
      · rcases Finset.mem_biUnion.mp hvY with ⟨i, _, hvi⟩
        exact Finset.mem_biUnion.mpr ⟨.lY i, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hvi⟩
      · exact Finset.mem_biUnion.mpr ⟨.lE, Finset.mem_insert_self _ _, hvE⟩
    · rcases Finset.mem_union.mp (hdFB i hv) with h12 | hvY
      · rcases Finset.mem_union.mp h12 with hvX | hvB
        · exact Finset.mem_biUnion.mpr ⟨.lX (par i), by simp [forkInc], hvX⟩
        · exact Finset.mem_biUnion.mpr ⟨.lB i, by simp [forkInc], hvB⟩
      · exact Finset.mem_biUnion.mpr ⟨.lY i, by simp [forkInc], hvY⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hpL | hpR
    · rcases Finset.mem_image.mp hpL with ⟨T, _, rfl⟩
      have hA : (insert (none : Option (Option K)) ((wiresOf par T).image (some ∘ some))).biUnion Fblk =
          F_K ∪ (wiresOf par T).biUnion F_B := by ext v; simp [Fblk]
      have hW : ((insert (none : Option (Option K)) ((wiresOf par T).image (some ∘ some))).biUnion (forkInc par)) \
          ((Finset.univ \ T).image ForkLeg.lX ∪ (wiresOf par T).image ForkLeg.lY) =
          insert .lK (T.image ForkLeg.lX ∪ (wiresOf par T).image ForkLeg.lB) := by
        ext l; cases l <;> simp [forkInc]
      have hI : (insert (ForkLeg.lK : ForkLeg K L) (T.image ForkLeg.lX ∪ (wiresOf par T).image ForkLeg.lB)).biUnion Ileg =
          I_K ∪ T.biUnion I_x ∪ (wiresOf par T).biUnion I_B := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Ileg]
        constructor
        · rintro ⟨l, rfl | ⟨r, hr, rfl⟩ | ⟨i, hi, rfl⟩, hv⟩
          · exact Or.inl (Or.inl hv)
          · exact Or.inl (Or.inr ⟨r, hr, hv⟩)
          · exact Or.inr ⟨i, hi, hv⟩
        · rintro ((hv | ⟨r, hr, hv⟩) | ⟨i, hi, hv⟩)
          · exact ⟨.lK, Or.inl rfl, hv⟩
          · exact ⟨.lX r, Or.inr (Or.inl ⟨r, hr, rfl⟩), hv⟩
          · exact ⟨.lB i, Or.inr (Or.inr ⟨i, hi, rfl⟩), hv⟩
      rw [hA, hW, hI]
      exact Finset.union_subset
        (Finset.union_subset (hIK_sub.trans Finset.subset_union_left)
          ((Finset.biUnion_subset.mpr fun r _ => hIx_sub r).trans Finset.subset_union_left))
        (Finset.biUnion_subset.mpr fun i hi => (hIB_sub i).trans ((Finset.subset_biUnion_of_mem F_B hi).trans Finset.subset_union_right))
    · rcases Finset.mem_image.mp hpR with ⟨S, _, rfl⟩
      have hA : (insert (some none : Option (Option K)) (S.image (some ∘ some))).biUnion Fblk =
          S.biUnion F_B ∪ F_E := by ext v; simp [Fblk]; exact or_comm
      have hW : ((insert (some none : Option (Option K)) (S.image (some ∘ some))).biUnion (forkInc par)) \
          ((rootsOf par S).image ForkLeg.lX ∪ (Finset.univ \ S).image ForkLeg.lY) =
          insert .lE (S.image ForkLeg.lB ∪ S.image ForkLeg.lY) := by
        ext l; cases l with
        | lX r =>
          simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image,
            Finset.mem_union, rootsOf]
          constructor
          · rintro ⟨⟨_ | (_ | i), hi, hri⟩, hnot⟩
            · simp at hi
            · simp [forkInc] at hri
            · simp only [Function.comp_apply, Option.some.injEq, reduceCtorEq, false_or] at hi
              rcases hi with ⟨j, hjS, rfl⟩
              have hpar : r = par j := by simpa [forkInc] using hri
              exact absurd (Or.inl ⟨r, ⟨j, hjS, hpar.symm⟩, rfl⟩) hnot
          · rintro (h | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h
        | lK | lB _ | lY _ | lE => simp [forkInc]
      have hI : (insert (ForkLeg.lE : ForkLeg K L) (S.image ForkLeg.lB ∪ S.image ForkLeg.lY)).biUnion Ileg =
          S.biUnion I_B ∪ S.biUnion I_y ∪ I_E := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Ileg]
        constructor
        · rintro ⟨l, rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩, hv⟩
          · exact Or.inr hv
          · exact Or.inl (Or.inl ⟨i, hi, hv⟩)
          · exact Or.inl (Or.inr ⟨i, hi, hv⟩)
        · rintro ((⟨i, hi, hv⟩ | ⟨i, hi, hv⟩) | hv)
          · exact ⟨.lB i, Or.inr (Or.inl ⟨i, hi, rfl⟩), hv⟩
          · exact ⟨.lY i, Or.inr (Or.inr ⟨i, hi, rfl⟩), hv⟩
          · exact ⟨.lE, Or.inl rfl, hv⟩
      rw [hA, hW, hI]
      exact Finset.union_subset
        (Finset.union_subset
          (Finset.biUnion_subset.mpr fun i hi => (hIB_sub i).trans ((Finset.subset_biUnion_of_mem F_B hi).trans Finset.subset_union_left))
          (Finset.biUnion_subset.mpr fun i hi => (hIy_sub i).trans ((Finset.subset_biUnion_of_mem F_B hi).trans Finset.subset_union_left)))
        (hIE_sub.trans Finset.subset_union_right)
  · intro p hp
    rcases Finset.mem_union.mp hp with hpL | hpR
    · rcases Finset.mem_image.mp hpL with ⟨T, hT, rfl⟩
      have hA : (insert (none : Option (Option K)) ((wiresOf par T).image (some ∘ some))).biUnion Fblk =
          F_K ∪ (wiresOf par T).biUnion F_B := by ext v; simp [Fblk]
      have hW : ((insert (none : Option (Option K)) ((wiresOf par T).image (some ∘ some))).biUnion (forkInc par)) \
          ((Finset.univ \ T).image ForkLeg.lX ∪ (wiresOf par T).image ForkLeg.lY) =
          insert .lK (T.image ForkLeg.lX ∪ (wiresOf par T).image ForkLeg.lB) := by
        ext l; cases l <;> simp [forkInc]
      have hI : (insert (ForkLeg.lK : ForkLeg K L) (T.image ForkLeg.lX ∪ (wiresOf par T).image ForkLeg.lB)).biUnion Ileg =
          I_K ∪ T.biUnion I_x ∪ (wiresOf par T).biUnion I_B := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Ileg]
        constructor
        · rintro ⟨l, rfl | ⟨r, hr, rfl⟩ | ⟨i, hi, rfl⟩, hv⟩
          · exact Or.inl (Or.inl hv)
          · exact Or.inl (Or.inr ⟨r, hr, hv⟩)
          · exact Or.inr ⟨i, hi, hv⟩
        · rintro ((hv | ⟨r, hr, hv⟩) | ⟨i, hi, hv⟩)
          · exact ⟨.lK, Or.inl rfl, hv⟩
          · exact ⟨.lX r, Or.inr (Or.inl ⟨r, hr, rfl⟩), hv⟩
          · exact ⟨.lB i, Or.inr (Or.inr ⟨i, hi, rfl⟩), hv⟩
      rw [hA, hW, hI]; exact hYd T hT
    · rcases Finset.mem_image.mp hpR with ⟨S, hS, rfl⟩
      have hA : (insert (some none : Option (Option K)) (S.image (some ∘ some))).biUnion Fblk =
          S.biUnion F_B ∪ F_E := by ext v; simp [Fblk]; exact or_comm
      have hW : ((insert (some none : Option (Option K)) (S.image (some ∘ some))).biUnion (forkInc par)) \
          ((rootsOf par S).image ForkLeg.lX ∪ (Finset.univ \ S).image ForkLeg.lY) =
          insert .lE (S.image ForkLeg.lB ∪ S.image ForkLeg.lY) := by
        ext l; cases l with
        | lX r =>
          simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image,
            Finset.mem_union, rootsOf]
          constructor
          · rintro ⟨⟨_ | (_ | i), hi, hri⟩, hnot⟩
            · simp at hi
            · simp [forkInc] at hri
            · simp only [Function.comp_apply, Option.some.injEq, reduceCtorEq, false_or] at hi
              rcases hi with ⟨j, hjS, rfl⟩
              have hpar : r = par j := by simpa [forkInc] using hri
              exact absurd (Or.inl ⟨r, ⟨j, hjS, hpar.symm⟩, rfl⟩) hnot
          · rintro (h | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h
        | lK | lB _ | lY _ | lE => simp [forkInc]
      have hI : (insert (ForkLeg.lE : ForkLeg K L) (S.image ForkLeg.lB ∪ S.image ForkLeg.lY)).biUnion Ileg =
          S.biUnion I_B ∪ S.biUnion I_y ∪ I_E := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Ileg]
        constructor
        · rintro ⟨l, rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩, hv⟩
          · exact Or.inr hv
          · exact Or.inl (Or.inl ⟨i, hi, hv⟩)
          · exact Or.inl (Or.inr ⟨i, hi, hv⟩)
        · rintro ((⟨i, hi, hv⟩ | ⟨i, hi, hv⟩) | hv)
          · exact ⟨.lB i, Or.inr (Or.inl ⟨i, hi, rfl⟩), hv⟩
          · exact ⟨.lY i, Or.inr (Or.inr ⟨i, hi, rfl⟩), hv⟩
          · exact ⟨.lE, Or.inl rfl, hv⟩
      rw [hA, hW, hI]; exact hXd S hS

private lemma twoSidedOpSwap_to_fork {K : Type} [Fintype K] [DecidableEq K]
    {𝒢 ℱ : Finset (Finset K)}
    (h : Relation.ReflTransGen (TwoSidedOpSwapStep 𝒢 ℱ)
      ⟨false, false, fun _ => .f0⟩ ⟨true, true, fun _ => .f1⟩) :
    Relation.ReflTransGen (TwoSidedForkOpSwapStep (id : K → K) 𝒢 ℱ)
      ⟨false, false, fun _ => .f0⟩ ⟨true, true, fun _ => .f1⟩ := by
  have hgen : ∀ s₁ s₂, Relation.ReflTransGen (TwoSidedOpSwapStep 𝒢 ℱ) s₁ s₂ →
      Relation.ReflTransGen (TwoSidedForkOpSwapStep (id : K → K) 𝒢 ℱ) s₁ s₂ := by
    intro s₁ s₂ hp; induction hp with
    | refl => exact .refl
    | tail _ hstep ih =>
      refine .tail ih ?_
      cases hstep with
      | swapY T hT _ _ hsK hsE hout hin =>
        have hw : wiresOf (id : K → K) T = T := by ext i; simp [wiresOf]
        exact .swapY T hT _ _ hsK hsE (by simp [hw]; exact hout) (by simp [hw]; exact hin)
      | swapX S hS _ _ hsK hsE hout hin =>
        refine .swapX S hS _ _ hsK hsE hout (fun i hi _ => hin i hi) (fun i hi hnu => ?_)
        exact absurd (fun j _ hji => hji) hnu
  exact hgen _ _ h

/-! #### 3.6: Headline Subsumption Theorems (`Levels 1–11 ⊆ GeneralTNGenInv`) -/

/-- **HEADLINE THEOREM 5A — Full Subsumption of Level 9 (`TNGenInvL9 ⊆ GeneralTNGenInv`):**
Every single one of the 13 constructors of `TNGenInvL9Derivable` (Levels 1–9) compiles cleanly into
`GeneralTNGenInvDerivable` (`TC` + ONE single arbitrary-topology hypergraph rule `tnHyperGenInv`)! -/
theorem TNGenInvL9Derivable.toGeneralTNGenInv {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V}
    (h : TNGenInvL9Derivable G 𝒟 X P) : GeneralTNGenInvDerivable G 𝒟 X P := by
  induction h with
  | input hp hd => exact .input hp hd
  | empty P => exact .empty P
  | canon_down hXP _ ih => exact .canon_down hXP ih
  | canon_up hXP _ ih => exact .canon_up hXP ih
  | r1 hXP hX' _ ih => exact .r1 hXP hX' ih
  | r2 C hXP hanc _ ih => exact .r2 C hXP hanc ih
  | r4 hd hn h1 h2 _ _ ih1 ih2 => exact .r4 hd hn h1 h2 ih1 ih2
  | r3 h1 h2 h3 h4 h5 h6 _ _ _ ih1 ih2 ih3 => exact .r3 h1 h2 h3 h4 h5 h6 ih1 ih2 ih3
  | hg X 𝒥 hbp _ hpath ih => exact .hg X 𝒥 hbp ih hpath
  | tnMultiSplitLFS J ℱ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 _ _ hpath ihK ihX =>
    exact tnMultiSplitLFS_toGeneral J ℱ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 ihK ihX hpath
  | tnCyclicTNGenInv hL F I 𝒜 h1 h2 h3 h4 h5 h6 h7 h8 h9 _ hDeriv ih =>
    exact tnCyclicTNGenInv_toGeneral hL F I 𝒜 h1 h2 h3 h4 h5 h6 h7 h8 h9 ih hDeriv
  | tnGenMCT h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 _ _ _ _ ih1 ih2 ih3 ih4 =>
    exact tnGenMCT_toGeneral h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 ih1 ih2 ih3 ih4
  | tnDynBlockOpSwap ℱ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 _ _ hpath ihK ihX =>
    exact tnDynBlockOpSwap_toGeneral ℱ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 ihK ihX hpath

/-- **HEADLINE THEOREM 5B — Full Subsumption of Level 10 (`TNGenInvL10 ⊆ GeneralTNGenInv`):** -/
theorem TNGenInvL10Derivable.toGeneralTNGenInv {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V}
    (h : TNGenInvL10Derivable G 𝒟 X P) : GeneralTNGenInvDerivable G 𝒟 X P := by
  induction h with
  | ofL9 h9 => exact TNGenInvL9Derivable.toGeneralTNGenInv h9
  | r1 hXP hX' _ ih => exact .r1 hXP hX' ih
  | canon_down hXP _ ih => exact .canon_down hXP ih
  | canon_up hXP _ ih => exact .canon_up hXP ih
  | r3 h1 h2 h3 h4 h5 h6 _ _ _ ih1 ih2 ih3 => exact .r3 h1 h2 h3 h4 h5 h6 ih1 ih2 ih3
  | tnTwoSidedOpSwap 𝒢 ℱ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
      h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 _ _ hpath ihY ihX =>
    have hw : ∀ T ∈ 𝒢, wiresOf id T = T := fun T _ => by ext i; simp [wiresOf]
    exact tnTwoSidedForkOpSwap_toGeneral id 𝒢 ℱ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
      h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32
      (fun T hT => by simpa [hw T hT] using ihY T hT) ihX (twoSidedOpSwap_to_fork hpath)

/-- **HEADLINE THEOREM 5C — Full Subsumption of ALL 11 Levels (`TNGenInvL11 ⊆ GeneralTNGenInv`):** -/
theorem TNGenInvL11Derivable.toGeneralTNGenInv {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V}
    (h : TNGenInvL11Derivable G 𝒟 X P) : GeneralTNGenInvDerivable G 𝒟 X P := by
  induction h with
  | ofL10 h10 => exact TNGenInvL10Derivable.toGeneralTNGenInv h10
  | r1 hXP hX' _ ih => exact .r1 hXP hX' ih
  | canon_down hXP _ ih => exact .canon_down hXP ih
  | canon_up hXP _ ih => exact .canon_up hXP ih
  | r3 h1 h2 h3 h4 h5 h6 _ _ _ ih1 ih2 ih3 => exact .r3 h1 h2 h3 h4 h5 h6 ih1 ih2 ih3
  | tnTwoSidedForkOpSwap par 𝒢 ℱ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
      h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 _ _ hpath ihY ihX =>
    exact tnTwoSidedForkOpSwap_toGeneral par 𝒢 ℱ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
      h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 ihY ihX hpath

theorem TNGenInvL8Derivable.toGeneralTNGenInv {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V}
    (h : TNGenInvL8Derivable G 𝒟 X P) : GeneralTNGenInvDerivable G 𝒟 X P :=
  TNGenInvL9Derivable.toGeneralTNGenInv (TCTNGenInvL9.TNGenInvL8Derivable.toTNGenInvL9 h)

theorem TNGenInvDerivable.toGeneralTNGenInv {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V}
    (h : TNGenInvDerivable G 𝒟 X P) : GeneralTNGenInvDerivable G 𝒟 X P :=
  TNGenInvL8Derivable.toGeneralTNGenInv (TCTNGenInvL8.TNGenInvDerivable.toTNGenInvL8 h)

end Level11Subsumption

/-! ### Part 4: Genuine Level-12 3-Anchor, 2-Layer Double-Generalized-Inverse Cascade Witness (`G11_L12_3Anchor`) -/

section Level12Witness

/-- Hypergraph incidence `inc12 : Fin 8 → Finset (Fin 10)` for the 3-Anchor, 2-Layer Cascade:
- Anchor 0 (`0 = K`): `{0, 1, 2}`
- Layer-1 wires (`1 = B₀, 2 = B₁, 3 = B₂`): `{0, 3}, {1, 4}, {2, 5}`
- Middle Anchor (`4 = M`): `{3, 4, 5, 6, 7}`
- Layer-2 wires (`5 = C₀, 6 = C₁`): `{6, 8}, {7, 9}`
- Sink Anchor (`7 = E`): `{8, 9}`. -/
def inc12 : Fin 8 → Finset (Fin 10)
  | 0 => {0, 1, 2}
  | 1 => {0, 3}
  | 2 => {1, 4}
  | 3 => {2, 5}
  | 4 => {3, 4, 5, 6, 7}
  | 5 => {6, 8}
  | 6 => {7, 9}
  | 7 => {8, 9}

/-- ONLY **5 partial-scope premises** `Prem12` coupling Anchor `K`, Middle Anchor `M`, and Sink `E`:
1. `P₁ = ({0, 1, 2}, {2, 3, 4})` (`K B₀ B₁`, sums `{0, 1}`)
2. `P₂ = ({1, 4, 5}, {0, 4, 5, 7, 8})` (`B₀ M C₀`, sums `{3, 6}`)
3. `P₃ = ({1, 2, 4, 5, 6}, {0, 1, 5, 8, 9})` (`B₀ B₁ M C₀ C₁`, sums `{3, 4, 6, 7}`)
4. `P₄ = ({2, 3, 4, 6}, {1, 2, 3, 6, 9})` (`B₁ B₂ M C₁`, sums `{4, 5, 7}`)
5. `P₅ = ({5, 6, 7}, {6, 7})` (`C₀ C₁ E`, sums `{8, 9}`). -/
def Prem12 : Finset (Finset (Fin 8) × Finset (Fin 10)) :=
  {({0, 1, 2}, {2, 3, 4}), ({1, 4, 5}, {0, 4, 5, 7, 8}), ({1, 2, 4, 5, 6}, {0, 1, 5, 8, 9}),
   ({2, 3, 4, 6}, {1, 2, 3, 6, 9}), ({5, 6, 7}, {6, 7})}

private def fac1 (b : Bool) : TNExpr inc12 ({0} ∪ {3}) := .cast (by decide) (.factor 1 b)
private def fac5 (b : Bool) : TNExpr inc12 ({6} ∪ {8}) := .cast (by decide) (.factor 5 b)

private lemma sumOut_eq_of_set_eq {S W₁ W₂ : Finset (Fin 10)} (hW : W₁ = W₂)
    {a b : TNExpr inc12 S}
    (h : GenInvTNEq inc12 Prem12 (.sumOut W₁ a) (.sumOut W₁ b)) :
    GenInvTNEq inc12 Prem12 (.sumOut W₂ a) (.sumOut W₂ b) := by
  subst hW; exact h

private lemma sumOut_cast_set {S W₁ W₂ T : Finset (Fin 10)} (hW : W₁ = W₂)
    (h₁ : S \ W₁ = T) (h₂ : S \ W₂ = T) (e : TNExpr inc12 S) :
    GenInvTNEq inc12 Prem12 (.cast h₁ (.sumOut W₁ e)) (.cast h₂ (.sumOut W₂ e)) := by
  subst hW; exact GenInvTNEq.refl _

private lemma genInvContr_cast_S1 {S₁ S₁' S₂ R C T : Finset (Fin 10)} (hS : S₁ = S₁')
    (hRC : Disjoint R C) (hS₁C : Disjoint S₁ C) (hRS₂ : Disjoint R S₂) (h12 : Disjoint S₁ S₂)
    (hS₁'C : Disjoint S₁' C) (h12' : Disjoint S₁' S₂)
    (hT : S₁ ∪ S₂ = T) (hT' : S₁' ∪ S₂ = T)
    (e₁ : TNExpr inc12 (S₁ ∪ C)) (body : TNExpr inc12 (R ∪ C)) (e₂ : TNExpr inc12 (R ∪ S₂)) :
    GenInvTNEq inc12 Prem12
      (.cast hT (.genInvContr hRC hS₁C hRS₂ h12 e₁ body e₂))
      (.cast hT' (.genInvContr hRC hS₁'C hRS₂ h12' (.cast (by rw [hS]) e₁) body e₂)) := by
  subst hS
  exact GenInvTNEq.cast_congr hT
    (GenInvTNEq.genInv_congr hRC hS₁C hRS₂ h12 (GenInvTNEq.cast_rfl e₁).symm (GenInvTNEq.refl _) (GenInvTNEq.refl _))

private lemma genInvContr_cast_S2 {S₁ S₂ S₂' R C T : Finset (Fin 10)} (hS : S₂ = S₂')
    (hRC : Disjoint R C) (hS₁C : Disjoint S₁ C) (hRS₂ : Disjoint R S₂) (h12 : Disjoint S₁ S₂)
    (hRS₂' : Disjoint R S₂') (h12' : Disjoint S₁ S₂')
    (hT : S₁ ∪ S₂ = T) (hT' : S₁ ∪ S₂' = T)
    (e₁ : TNExpr inc12 (S₁ ∪ C)) (body : TNExpr inc12 (R ∪ C)) (e₂ : TNExpr inc12 (R ∪ S₂)) :
    GenInvTNEq inc12 Prem12
      (.cast hT (.genInvContr hRC hS₁C hRS₂ h12 e₁ body e₂))
      (.cast hT' (.genInvContr hRC hS₁C hRS₂' h12' e₁ body (.cast (by rw [hS]) e₂))) := by
  subst hS
  exact GenInvTNEq.cast_congr hT
    (GenInvTNEq.genInv_congr hRC hS₁C hRS₂ h12 (GenInvTNEq.refl _) (GenInvTNEq.refl _) (GenInvTNEq.cast_rfl e₂).symm)

/-- Layer-1 generalized-inverse sandwich `B₀_l * G_{B₀₁} * B₀_r` on wire `B₀` (`R = {0}, C = {3}`). -/
private def b0Op (l r : Bool) : TNExpr inc12 (inc12 1) :=
  .cast (by decide)
    (.genInvContr (R := {0}) (C := {3}) (S₁ := {0}) (S₂ := {3})
      (by decide) (by decide) (by decide) (by decide)
      (fac1 l) (fac1 false) (fac1 r))

/-- Layer-2 generalized-inverse sandwich `C₀_l * G_{C₀₁} * C₀_r` on wire `C₀` (`R = {6}, C = {8}`). -/
private def c0Op (l r : Bool) : TNExpr inc12 (inc12 5) :=
  .cast (by decide)
    (.genInvContr (R := {6}) (C := {8}) (S₁ := {6}) (S₂ := {8})
      (by decide) (by decide) (by decide) (by decide)
      (fac5 l) (fac5 false) (fac5 r))

private lemma b0Op_self : GenInvTNEq inc12 Prem12 (b0Op false false) (.factor 1 false) := by
  unfold b0Op fac1
  have h := GenInvTNEq.genInv_self (inc := inc12) (Prem := Prem12)
    (R := {0}) (C := {3}) (by decide) (.cast (by decide) (.factor 1 false))
  exact (GenInvTNEq.cast_congr _ h).trans (GenInvTNEq.cast_inv _ _)

private lemma c0Op_self : GenInvTNEq inc12 Prem12 (c0Op false false) (.factor 5 false) := by
  unfold c0Op fac5
  have h := GenInvTNEq.genInv_self (inc := inc12) (Prem := Prem12)
    (R := {6}) (C := {8}) (by decide) (.cast (by decide) (.factor 5 false))
  exact (GenInvTNEq.cast_congr _ h).trans (GenInvTNEq.cast_inv _ _)

/-- Canonical 8-factor product template for the Level-12 3-Anchor, 2-Layer Cascade. -/
private def l12Prod (e0 : TNExpr inc12 (inc12 0)) (e1 : TNExpr inc12 (inc12 1))
    (e2 : TNExpr inc12 (inc12 2)) (e3 : TNExpr inc12 (inc12 3))
    (e4 : TNExpr inc12 (inc12 4)) (e5 : TNExpr inc12 (inc12 5))
    (e6 : TNExpr inc12 (inc12 6)) (e7 : TNExpr inc12 (inc12 7)) :
    TNExpr inc12 Finset.univ :=
  .cast (by decide) (.mul e0 (.mul e1 (.mul e2 (.mul e3 (.mul e4 (.mul e5 (.mul e6 e7)))))))

/-- Canonical full scalar state for the Level-12 3-Anchor, 2-Layer Cascade. -/
private def l12State (e0 : TNExpr inc12 (inc12 0)) (e1 : TNExpr inc12 (inc12 1))
    (e2 : TNExpr inc12 (inc12 2)) (e3 : TNExpr inc12 (inc12 3))
    (e4 : TNExpr inc12 (inc12 4)) (e5 : TNExpr inc12 (inc12 5))
    (e6 : TNExpr inc12 (inc12 6)) (e7 : TNExpr inc12 (inc12 7)) :
    TNExpr inc12 ∅ :=
  .cast (by decide) (.sumOut Finset.univ (l12Prod e0 e1 e2 e3 e4 e5 e6 e7))

private lemma l12State_congr {e0 e0' : TNExpr inc12 (inc12 0)} {e1 e1' : TNExpr inc12 (inc12 1)}
    {e2 e2' : TNExpr inc12 (inc12 2)} {e3 e3' : TNExpr inc12 (inc12 3)}
    {e4 e4' : TNExpr inc12 (inc12 4)} {e5 e5' : TNExpr inc12 (inc12 5)}
    {e6 e6' : TNExpr inc12 (inc12 6)} {e7 e7' : TNExpr inc12 (inc12 7)}
    (h0 : GenInvTNEq inc12 Prem12 e0 e0') (h1 : GenInvTNEq inc12 Prem12 e1 e1')
    (h2 : GenInvTNEq inc12 Prem12 e2 e2') (h3 : GenInvTNEq inc12 Prem12 e3 e3')
    (h4 : GenInvTNEq inc12 Prem12 e4 e4') (h5 : GenInvTNEq inc12 Prem12 e5 e5')
    (h6 : GenInvTNEq inc12 Prem12 e6 e6') (h7 : GenInvTNEq inc12 Prem12 e7 e7') :
    GenInvTNEq inc12 Prem12 (l12State e0 e1 e2 e3 e4 e5 e6 e7) (l12State e0' e1' e2' e3' e4' e5' e6' e7') :=
  GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_congr _ (GenInvTNEq.cast_congr _
    (GenInvTNEq.mul_congr h0 (GenInvTNEq.mul_congr h1 (GenInvTNEq.mul_congr h2 (GenInvTNEq.mul_congr h3
      (GenInvTNEq.mul_congr h4 (GenInvTNEq.mul_congr h5 (GenInvTNEq.mul_congr h6 h7)))))))))

/-- Helper: drop the trailing `.one` from `listProdExpr` on small lists. -/
private lemma listProd2_eq (a b : Fin 8) (m : Bool) :
    GenInvTNEq inc12 Prem12 (listProdExpr inc12 m [a, b])
      (.cast (by ext v; simp) (.mul (.factor a m) (.factor b m))) := by
  dsimp only [listProdExpr]
  have h0 : (∅ : Finset (Fin 10)) = ([] : List (Fin 8)).toFinset.biUnion inc12 := by simp
  have h1 : GenInvTNEq inc12 Prem12 (.mul (.factor b m) (.cast h0 .one))
      (.cast (by rw [← h0, Finset.union_empty]) (.factor b m)) :=
    (GenInvTNEq.mul_cast_right h0 (.factor b m) .one).trans
      ((GenInvTNEq.cast_congr _ (GenInvTNEq.mul_one (.factor b m))).trans (GenInvTNEq.cast_cast _ _ _))
  have hb : inc12 b ∪ ([] : List (Fin 8)).toFinset.biUnion inc12 = ([b] : List (Fin 8)).toFinset.biUnion inc12 := by
    ext v; simp
  have hb' : inc12 b = ([b] : List (Fin 8)).toFinset.biUnion inc12 := by
    ext v; simp
  have h2 : GenInvTNEq inc12 Prem12 (.cast hb (.mul (.factor b m) (.cast h0 .one)))
      (.cast hb' (.factor b m)) :=
    (GenInvTNEq.cast_congr hb h1).trans (GenInvTNEq.cast_cast _ _ _)
  have h3 : GenInvTNEq inc12 Prem12
      (.mul (.factor a m) (.cast hb (.mul (.factor b m) (.cast h0 .one))))
      (.cast (by rw [hb']) (.mul (.factor a m) (.factor b m))) :=
    (GenInvTNEq.mul_congr (GenInvTNEq.refl _) h2).trans (GenInvTNEq.mul_cast_right hb' _ _)
  exact (GenInvTNEq.cast_congr _ h3).trans (GenInvTNEq.cast_cast _ _ _)

private lemma listProd_cons_strip (a : Fin 8) (l : List (Fin 8)) (m : Bool)
    {S : Finset (Fin 10)} (e : TNExpr inc12 S) (hS : S = l.toFinset.biUnion inc12)
    (hl : GenInvTNEq inc12 Prem12 (listProdExpr inc12 m l) (.cast hS e)) :
    GenInvTNEq inc12 Prem12 (listProdExpr inc12 m (a :: l))
      (.cast (by rw [hS]; ext v; simp [Finset.mem_biUnion]) (.mul (.factor a m) e)) := by
  dsimp only [listProdExpr]
  have h1 : GenInvTNEq inc12 Prem12 (.mul (.factor a m) (listProdExpr inc12 m l))
      (.cast (by rw [hS]) (.mul (.factor a m) e)) :=
    (GenInvTNEq.mul_congr (GenInvTNEq.refl _) hl).trans (GenInvTNEq.mul_cast_right hS _ _)
  exact (GenInvTNEq.cast_congr _ h1).trans (GenInvTNEq.cast_cast _ _ _)

/-- Connect `fullExpr inc12 m` to `l12State (.factor 0 m) ... (.factor 7 m)`. -/
private lemma fullExpr_eq_l12State (m : Bool) :
    GenInvTNEq inc12 Prem12 (fullExpr inc12 m)
      (l12State (.factor 0 m) (.factor 1 m) (.factor 2 m) (.factor 3 m)
                (.factor 4 m) (.factor 5 m) (.factor 6 m) (.factor 7 m)) := by
  have h7 : GenInvTNEq inc12 Prem12 (listProdExpr inc12 m [6, 7])
      (.cast (by decide) (.mul (.factor 6 m) (.factor 7 m))) := listProd2_eq 6 7 m
  have h6 := listProd_cons_strip 5 [6, 7] m _ (by decide) h7
  have h5 := listProd_cons_strip 4 [5, 6, 7] m _ (by decide) h6
  have h4 := listProd_cons_strip 3 [4, 5, 6, 7] m _ (by decide) h5
  have h3 := listProd_cons_strip 2 [3, 4, 5, 6, 7] m _ (by decide) h4
  have h2 := listProd_cons_strip 1 [2, 3, 4, 5, 6, 7] m _ (by decide) h3
  have h1 := listProd_cons_strip 0 [1, 2, 3, 4, 5, 6, 7] m _ (by decide) h2
  have hlist : ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).toFinset = Finset.univ := by decide
  have hfp := GenInvTNEq.finsetProdExpr_eq_listProd (inc := inc12) (Prem := Prem12)
    Finset.univ m [0, 1, 2, 3, 4, 5, 6, 7] (by decide) hlist
  have hfp2 : GenInvTNEq inc12 Prem12 (finsetProdExpr inc12 Finset.univ m)
      (.cast (by decide) (l12Prod (.factor 0 m) (.factor 1 m) (.factor 2 m) (.factor 3 m)
                                  (.factor 4 m) (.factor 5 m) (.factor 6 m) (.factor 7 m))) := by
    unfold l12Prod
    have hprod : inc12 0 ∪ (inc12 1 ∪ (inc12 2 ∪ (inc12 3 ∪ (inc12 4 ∪ (inc12 5 ∪ (inc12 6 ∪ inc12 7)))))) =
        (Finset.univ : Finset (Fin 10)) := by decide
    have h12 : (Finset.univ : Finset (Fin 10)) = (Finset.univ : Finset (Fin 8)).biUnion inc12 := by decide
    exact (hfp.trans ((GenInvTNEq.cast_congr _ h1).trans (GenInvTNEq.cast_cast _ _ _))).trans
      (GenInvTNEq.cast_cast hprod h12 _).symm
  have hW : ((Finset.univ : Finset (Fin 8)).biUnion inc12) \ ∅ = Finset.univ := by decide
  unfold fullExpr subExpr l12State
  have hs1 : GenInvTNEq inc12 Prem12
      (.sumOut (((Finset.univ : Finset (Fin 8)).biUnion inc12) \ ∅) (finsetProdExpr inc12 Finset.univ m))
      (.sumOut (((Finset.univ : Finset (Fin 8)).biUnion inc12) \ ∅)
        (.cast (by decide) (l12Prod (.factor 0 m) (.factor 1 m) (.factor 2 m) (.factor 3 m)
                                    (.factor 4 m) (.factor 5 m) (.factor 6 m) (.factor 7 m)))) :=
    GenInvTNEq.sumOut_congr _ hfp2
  have hs2 := hs1.trans (GenInvTNEq.sumOut_cast _ _ _)
  have hs3 : GenInvTNEq inc12 Prem12
      (.cast (Finset.sdiff_sdiff_eq_self (Finset.empty_subset _))
        (.sumOut (((Finset.univ : Finset (Fin 8)).biUnion inc12) \ ∅) (finsetProdExpr inc12 Finset.univ m)))
      (.cast (by decide)
        (.sumOut (((Finset.univ : Finset (Fin 8)).biUnion inc12) \ ∅)
          (l12Prod (.factor 0 m) (.factor 1 m) (.factor 2 m) (.factor 3 m)
                   (.factor 4 m) (.factor 5 m) (.factor 6 m) (.factor 7 m)))) :=
    (GenInvTNEq.cast_congr _ hs2).trans (GenInvTNEq.cast_cast _ _ _)
  exact hs3.trans (sumOut_cast_set hW (by decide) (by decide) _)

/-- Clean premise swap helper on raw nested `mul` expressions for `P₁..P₅`. -/
private lemma l12_swap_P1 (m : Bool) :
    GenInvTNEq inc12 Prem12
      (.sumOut {0, 1} (.mul (.factor 0 m) (.mul (.factor 1 m) (.factor 2 m))))
      (.sumOut {0, 1} (.mul (.factor 0 (!m)) (.mul (.factor 1 (!m)) (.factor 2 (!m))))) := by
  have hfor : ∀ b : Bool,
      GenInvTNEq inc12 Prem12 (listProdExpr inc12 b [0, 1, 2])
        (.cast (by decide) (.mul (.factor 0 b) (.mul (.factor 1 b) (.factor 2 b)))) := fun b =>
    listProd_cons_strip 0 [1, 2] b _ (by decide) (listProd2_eq 1 2 b)
  have hbase := GenInvTNEq.premiseSwap_list (inc := inc12) (Prem := Prem12)
    [0, 1, 2] {2, 3, 4} (by decide) (by decide) (by decide)
  have hW : (([0, 1, 2] : List (Fin 8)).toFinset.biUnion inc12) \ {2, 3, 4} = {0, 1} := by decide
  have hcore : GenInvTNEq inc12 Prem12
      (.sumOut {0, 1} (.mul (.factor 0 false) (.mul (.factor 1 false) (.factor 2 false))))
      (.sumOut {0, 1} (.mul (.factor 0 true) (.mul (.factor 1 true) (.factor 2 true)))) := by
    have h1 := ((GenInvTNEq.sumOut_congr _ (hfor false)).trans (GenInvTNEq.sumOut_cast _ _ _)).symm.trans
      (hbase.trans ((GenInvTNEq.sumOut_congr _ (hfor true)).trans (GenInvTNEq.sumOut_cast _ _ _)))
    have h2 := (GenInvTNEq.cast_move_right _ h1).trans (GenInvTNEq.cast_inv _ _)
    exact sumOut_eq_of_set_eq hW h2
  cases m
  · exact hcore
  · exact hcore.symm

private lemma l12_swap_P2 (m : Bool) :
    GenInvTNEq inc12 Prem12
      (.sumOut {3, 6} (.mul (.factor 1 m) (.mul (.factor 4 m) (.factor 5 m))))
      (.sumOut {3, 6} (.mul (.factor 1 (!m)) (.mul (.factor 4 (!m)) (.factor 5 (!m))))) := by
  have hfor : ∀ b : Bool,
      GenInvTNEq inc12 Prem12 (listProdExpr inc12 b [1, 4, 5])
        (.cast (by decide) (.mul (.factor 1 b) (.mul (.factor 4 b) (.factor 5 b)))) := fun b =>
    listProd_cons_strip 1 [4, 5] b _ (by decide) (listProd2_eq 4 5 b)
  have hbase := GenInvTNEq.premiseSwap_list (inc := inc12) (Prem := Prem12)
    [1, 4, 5] {0, 4, 5, 7, 8} (by decide) (by decide) (by decide)
  have hW : (([1, 4, 5] : List (Fin 8)).toFinset.biUnion inc12) \ {0, 4, 5, 7, 8} = {3, 6} := by decide
  have hcore : GenInvTNEq inc12 Prem12
      (.sumOut {3, 6} (.mul (.factor 1 false) (.mul (.factor 4 false) (.factor 5 false))))
      (.sumOut {3, 6} (.mul (.factor 1 true) (.mul (.factor 4 true) (.factor 5 true)))) := by
    have h1 := ((GenInvTNEq.sumOut_congr _ (hfor false)).trans (GenInvTNEq.sumOut_cast _ _ _)).symm.trans
      (hbase.trans ((GenInvTNEq.sumOut_congr _ (hfor true)).trans (GenInvTNEq.sumOut_cast _ _ _)))
    have h2 := (GenInvTNEq.cast_move_right _ h1).trans (GenInvTNEq.cast_inv _ _)
    exact sumOut_eq_of_set_eq hW h2
  cases m
  · exact hcore
  · exact hcore.symm

private lemma l12_swap_P3 (m : Bool) :
    GenInvTNEq inc12 Prem12
      (.sumOut {3, 4, 6, 7} (.mul (.factor 1 m) (.mul (.factor 2 m) (.mul (.factor 4 m) (.mul (.factor 5 m) (.factor 6 m))))))
      (.sumOut {3, 4, 6, 7} (.mul (.factor 1 (!m)) (.mul (.factor 2 (!m)) (.mul (.factor 4 (!m)) (.mul (.factor 5 (!m)) (.factor 6 (!m))))))) := by
  have hfor : ∀ b : Bool,
      GenInvTNEq inc12 Prem12 (listProdExpr inc12 b [1, 2, 4, 5, 6])
        (.cast (by decide) (.mul (.factor 1 b) (.mul (.factor 2 b) (.mul (.factor 4 b) (.mul (.factor 5 b) (.factor 6 b)))))) := fun b =>
    listProd_cons_strip 1 [2, 4, 5, 6] b _ (by decide)
      (listProd_cons_strip 2 [4, 5, 6] b _ (by decide)
        (listProd_cons_strip 4 [5, 6] b _ (by decide) (listProd2_eq 5 6 b)))
  have hbase := GenInvTNEq.premiseSwap_list (inc := inc12) (Prem := Prem12)
    [1, 2, 4, 5, 6] {0, 1, 5, 8, 9} (by decide) (by decide) (by decide)
  have hW : (([1, 2, 4, 5, 6] : List (Fin 8)).toFinset.biUnion inc12) \ {0, 1, 5, 8, 9} = {3, 4, 6, 7} := by decide
  have hcore : GenInvTNEq inc12 Prem12
      (.sumOut {3, 4, 6, 7} (.mul (.factor 1 false) (.mul (.factor 2 false) (.mul (.factor 4 false) (.mul (.factor 5 false) (.factor 6 false))))))
      (.sumOut {3, 4, 6, 7} (.mul (.factor 1 true) (.mul (.factor 2 true) (.mul (.factor 4 true) (.mul (.factor 5 true) (.factor 6 true)))))) := by
    have h1 := ((GenInvTNEq.sumOut_congr _ (hfor false)).trans (GenInvTNEq.sumOut_cast _ _ _)).symm.trans
      (hbase.trans ((GenInvTNEq.sumOut_congr _ (hfor true)).trans (GenInvTNEq.sumOut_cast _ _ _)))
    have h2 := (GenInvTNEq.cast_move_right _ h1).trans (GenInvTNEq.cast_inv _ _)
    exact sumOut_eq_of_set_eq hW h2
  cases m
  · exact hcore
  · exact hcore.symm

private lemma l12_swap_P4 (m : Bool) :
    GenInvTNEq inc12 Prem12
      (.sumOut {4, 5, 7} (.mul (.factor 2 m) (.mul (.factor 3 m) (.mul (.factor 4 m) (.factor 6 m)))))
      (.sumOut {4, 5, 7} (.mul (.factor 2 (!m)) (.mul (.factor 3 (!m)) (.mul (.factor 4 (!m)) (.factor 6 (!m)))))) := by
  have hfor : ∀ b : Bool,
      GenInvTNEq inc12 Prem12 (listProdExpr inc12 b [2, 3, 4, 6])
        (.cast (by decide) (.mul (.factor 2 b) (.mul (.factor 3 b) (.mul (.factor 4 b) (.factor 6 b))))) := fun b =>
    listProd_cons_strip 2 [3, 4, 6] b _ (by decide)
      (listProd_cons_strip 3 [4, 6] b _ (by decide) (listProd2_eq 4 6 b))
  have hbase := GenInvTNEq.premiseSwap_list (inc := inc12) (Prem := Prem12)
    [2, 3, 4, 6] {1, 2, 3, 6, 9} (by decide) (by decide) (by decide)
  have hW : (([2, 3, 4, 6] : List (Fin 8)).toFinset.biUnion inc12) \ {1, 2, 3, 6, 9} = {4, 5, 7} := by decide
  have hcore : GenInvTNEq inc12 Prem12
      (.sumOut {4, 5, 7} (.mul (.factor 2 false) (.mul (.factor 3 false) (.mul (.factor 4 false) (.factor 6 false)))))
      (.sumOut {4, 5, 7} (.mul (.factor 2 true) (.mul (.factor 3 true) (.mul (.factor 4 true) (.factor 6 true))))) := by
    have h1 := ((GenInvTNEq.sumOut_congr _ (hfor false)).trans (GenInvTNEq.sumOut_cast _ _ _)).symm.trans
      (hbase.trans ((GenInvTNEq.sumOut_congr _ (hfor true)).trans (GenInvTNEq.sumOut_cast _ _ _)))
    have h2 := (GenInvTNEq.cast_move_right _ h1).trans (GenInvTNEq.cast_inv _ _)
    exact sumOut_eq_of_set_eq hW h2
  cases m
  · exact hcore
  · exact hcore.symm

private lemma l12_swap_P5 (m : Bool) :
    GenInvTNEq inc12 Prem12
      (.sumOut {8, 9} (.mul (.factor 5 m) (.mul (.factor 6 m) (.factor 7 m))))
      (.sumOut {8, 9} (.mul (.factor 5 (!m)) (.mul (.factor 6 (!m)) (.factor 7 (!m))))) := by
  have hfor : ∀ b : Bool,
      GenInvTNEq inc12 Prem12 (listProdExpr inc12 b [5, 6, 7])
        (.cast (by decide) (.mul (.factor 5 b) (.mul (.factor 6 b) (.factor 7 b)))) := fun b =>
    listProd_cons_strip 5 [6, 7] b _ (by decide) (listProd2_eq 6 7 b)
  have hbase := GenInvTNEq.premiseSwap_list (inc := inc12) (Prem := Prem12)
    [5, 6, 7] {6, 7} (by decide) (by decide) (by decide)
  have hW : (([5, 6, 7] : List (Fin 8)).toFinset.biUnion inc12) \ {6, 7} = {8, 9} := by decide
  have hcore : GenInvTNEq inc12 Prem12
      (.sumOut {8, 9} (.mul (.factor 5 false) (.mul (.factor 6 false) (.factor 7 false))))
      (.sumOut {8, 9} (.mul (.factor 5 true) (.mul (.factor 6 true) (.factor 7 true)))) := by
    have h1 := ((GenInvTNEq.sumOut_congr _ (hfor false)).trans (GenInvTNEq.sumOut_cast _ _ _)).symm.trans
      (hbase.trans ((GenInvTNEq.sumOut_congr _ (hfor true)).trans (GenInvTNEq.sumOut_cast _ _ _)))
    have h2 := (GenInvTNEq.cast_move_right _ h1).trans (GenInvTNEq.cast_inv _ _)
    exact sumOut_eq_of_set_eq hW h2
  cases m
  · exact hcore
  · exact hcore.symm

/-- Local congruence on `l12State`: any `GenInvTNEq` on `sumOut W (a)` lifts to `sumOut univ (a * rest)` when `Disjoint rest_legs W`! -/
private lemma sumOut_univ_local_left {S₁ S₂ : Finset (Fin 10)} (hU : S₁ ∪ S₂ = Finset.univ)
    (W : Finset (Fin 10)) (hdisj : Disjoint S₂ W)
    {a₁ a₂ : TNExpr inc12 S₁} (b : TNExpr inc12 S₂)
    (h : GenInvTNEq inc12 Prem12 (.sumOut W a₁) (.sumOut W a₂)) :
    GenInvTNEq inc12 Prem12
      (.cast (by rw [hU, Finset.sdiff_self]) (.sumOut Finset.univ (.mul a₁ b)))
      (.cast (by rw [hU, Finset.sdiff_self]) (.sumOut Finset.univ (.mul a₂ b))) := by
  have hWsplit : (Finset.univ : Finset (Fin 10)) = W ∪ (Finset.univ \ W) := by
    ext v; simp
  have hstep : ∀ a : TNExpr inc12 S₁,
      GenInvTNEq inc12 Prem12 (.sumOut (W ∪ (Finset.univ \ W)) (.mul a b))
        (.cast (by
          ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and, not_or]
          constructor
          · rintro ⟨⟨_, hW⟩ | h2, hnot⟩
            · exact absurd hW hnot
            · exact absurd (Finset.disjoint_left.mp hdisj h2) hnot
          · rintro ⟨_, h1, h2⟩; exact absurd h1 h2)
          (.sumOut (Finset.univ \ W) (.mul (.sumOut W a) b))) := fun a => by
    have h1 := GenInvTNEq.sumOut_split (inc := inc12) (Prem := Prem12) W (Finset.univ \ W) (.mul a b)
    have h2 := GenInvTNEq.sumOut_mul_pull_right (inc := inc12) (Prem := Prem12) W hdisj a b
    have h3 := (GenInvTNEq.sumOut_congr (Finset.univ \ W) h2).trans (GenInvTNEq.sumOut_cast _ _ _)
    exact h1.trans ((GenInvTNEq.cast_congr _ h3).trans (GenInvTNEq.cast_cast _ _ _))
  have hrew : GenInvTNEq inc12 Prem12
      (.sumOut (W ∪ (Finset.univ \ W)) (.mul a₁ b))
      (.sumOut (W ∪ (Finset.univ \ W)) (.mul a₂ b)) :=
    (hstep a₁).trans ((GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_congr _ (GenInvTNEq.mul_congr h (GenInvTNEq.refl b)))).trans (hstep a₂).symm)
  exact GenInvTNEq.cast_congr _ (sumOut_eq_of_set_eq hWsplit.symm hrew)

/-- Mirror local congruence on `l12State` for the right factor `b` when `Disjoint S₁ W`. -/
private lemma sumOut_univ_local_right {S₁ S₂ : Finset (Fin 10)} (hU : S₁ ∪ S₂ = Finset.univ)
    (W : Finset (Fin 10)) (hdisj : Disjoint S₁ W)
    (a : TNExpr inc12 S₁) {b₁ b₂ : TNExpr inc12 S₂}
    (h : GenInvTNEq inc12 Prem12 (.sumOut W b₁) (.sumOut W b₂)) :
    GenInvTNEq inc12 Prem12
      (.cast (by rw [hU, Finset.sdiff_self]) (.sumOut Finset.univ (.mul a b₁)))
      (.cast (by rw [hU, Finset.sdiff_self]) (.sumOut Finset.univ (.mul a b₂))) := by
  have h1 : ∀ b : TNExpr inc12 S₂,
      GenInvTNEq inc12 Prem12 (.sumOut Finset.univ (.mul a b))
        (.cast (by rw [Finset.union_comm]) (.sumOut Finset.univ (.mul b a))) := fun b =>
    (GenInvTNEq.sumOut_congr _ (GenInvTNEq.mul_comm a b)).trans (GenInvTNEq.sumOut_cast _ _ _)
  have hU' : S₂ ∪ S₁ = Finset.univ := by rw [Finset.union_comm]; exact hU
  have hmain := sumOut_univ_local_left hU' W hdisj a h
  exact ((GenInvTNEq.cast_congr _ (h1 b₁)).trans (GenInvTNEq.cast_cast _ _ _)).trans
    (hmain.trans (((GenInvTNEq.cast_congr _ (h1 b₂)).trans (GenInvTNEq.cast_cast _ _ _)).symm))

/-- Structural regrouping helper for `l12State` -> `sumOut univ (.mul front rest)` for `P₁` (`0, 1, 2`). -/
private lemma l12_group_P1 (e0 : TNExpr inc12 (inc12 0)) (e1 : TNExpr inc12 (inc12 1))
    (e2 : TNExpr inc12 (inc12 2)) (e3 : TNExpr inc12 (inc12 3))
    (e4 : TNExpr inc12 (inc12 4)) (e5 : TNExpr inc12 (inc12 5))
    (e6 : TNExpr inc12 (inc12 6)) (e7 : TNExpr inc12 (inc12 7)) :
    GenInvTNEq inc12 Prem12 (l12State e0 e1 e2 e3 e4 e5 e6 e7)
      (.cast (by decide) (.sumOut Finset.univ
        (.mul (.mul e0 (.mul e1 e2)) (.mul e3 (.mul e4 (.mul e5 (.mul e6 e7))))))) := by
  set rest := TNExpr.mul e3 (.mul e4 (.mul e5 (.mul e6 e7)))
  have h1 : GenInvTNEq inc12 Prem12 (.mul e1 (.mul e2 rest))
      (.cast (by decide) (.mul (.mul e1 e2) rest)) := GenInvTNEq.mul_assoc_symm e1 e2 rest
  have h2 : GenInvTNEq inc12 Prem12 (.mul e0 (.mul e1 (.mul e2 rest)))
      (.cast (by decide) (.mul (.mul e0 (.mul e1 e2)) rest)) :=
    ((GenInvTNEq.mul_congr (GenInvTNEq.refl e0) h1).trans (GenInvTNEq.mul_cast_right _ _ _)).trans
      ((GenInvTNEq.cast_congr _ (GenInvTNEq.mul_assoc_symm e0 (.mul e1 e2) rest)).trans (GenInvTNEq.cast_cast _ _ _))
  unfold l12State l12Prod
  exact (GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ ((GenInvTNEq.cast_congr _ h2).trans (GenInvTNEq.cast_cast _ _ _))).trans
    (GenInvTNEq.sumOut_cast _ _ _))).trans (GenInvTNEq.cast_cast _ _ _)

/-- **Step Rule 1A (`l12_step_P1_plain`):** Flip `K, B₀, B₁` directly when `B₀` is plain. -/
private lemma l12_step_P1_plain (m : Bool) (e3 : TNExpr inc12 (inc12 3))
    (e4 : TNExpr inc12 (inc12 4)) (e5 : TNExpr inc12 (inc12 5))
    (e6 : TNExpr inc12 (inc12 6)) (e7 : TNExpr inc12 (inc12 7)) :
    GenInvTNEq inc12 Prem12
      (l12State (.factor 0 m) (.factor 1 m) (.factor 2 m) e3 e4 e5 e6 e7)
      (l12State (.factor 0 (!m)) (.factor 1 (!m)) (.factor 2 (!m)) e3 e4 e5 e6 e7) := by
  exact (l12_group_P1 _ _ _ e3 e4 e5 e6 e7).trans
    ((sumOut_univ_local_left (by decide) {0, 1} (by decide) _ (l12_swap_P1 m)).trans
      (l12_group_P1 _ _ _ e3 e4 e5 e6 e7).symm)

/-- **Step Rule 1B (`l12_step_P1_left`):** Flip `K, B₀.left, B₁` across `G_{B₀₁}` via `genInv_mul_left` + `genInv_sumOut_left`! -/
private lemma l12_step_P1_left (m r : Bool) (e3 : TNExpr inc12 (inc12 3))
    (e4 : TNExpr inc12 (inc12 4)) (e5 : TNExpr inc12 (inc12 5))
    (e6 : TNExpr inc12 (inc12 6)) (e7 : TNExpr inc12 (inc12 7)) :
    GenInvTNEq inc12 Prem12
      (l12State (.factor 0 m) (b0Op m r) (.factor 2 m) e3 e4 e5 e6 e7)
      (l12State (.factor 0 (!m)) (b0Op (!m) r) (.factor 2 (!m)) e3 e4 e5 e6 e7) := by
  have hlocal : GenInvTNEq inc12 Prem12
      (.sumOut {0, 1} (.mul (.factor 0 m) (.mul (b0Op m r) (.factor 2 m))))
      (.sumOut {0, 1} (.mul (.factor 0 (!m)) (.mul (b0Op (!m) r) (.factor 2 (!m))))) := by
    have hpull : ∀ b : Bool,
        GenInvTNEq inc12 Prem12
          (.sumOut {0, 1} (.mul (.factor 0 b) (.mul (b0Op b r) (.factor 2 b))))
          (.cast (by decide)
            (.genInvContr (R := {0}) (C := {3}) (S₁ := ({0, 1, 2, 4} : Finset (Fin 10)) \ {0, 1}) (S₂ := {3})
              (by decide) (by decide) (by decide) (by decide)
              (.cast (by decide) (.sumOut {0, 1} (.mul (.factor 0 b) (.mul (.factor 1 b) (.factor 2 b)))))
              (fac1 false) (fac1 r))) := fun b => by
      have hm1 : GenInvTNEq inc12 Prem12 (.mul (b0Op b r) (.factor 2 b))
          (.cast (by decide) (.mul (.factor 2 b) (b0Op b r))) := GenInvTNEq.mul_comm _ _
      have hm2 : GenInvTNEq inc12 Prem12 (.mul (.factor 0 b) (.mul (b0Op b r) (.factor 2 b)))
          (.cast (by decide) (.mul (.mul (.factor 0 b) (.factor 2 b)) (b0Op b r))) :=
        ((GenInvTNEq.mul_congr (GenInvTNEq.refl _) hm1).trans (GenInvTNEq.mul_cast_right _ _ _)).trans
          ((GenInvTNEq.cast_congr _ (GenInvTNEq.mul_assoc_symm (.factor 0 b) (.factor 2 b) (b0Op b r))).trans (GenInvTNEq.cast_cast _ _ _))
      have hm3 : GenInvTNEq inc12 Prem12 (.mul (.mul (.factor 0 b) (.factor 2 b)) (b0Op b r))
          (.cast (by decide)
            (.genInvContr (R := {0}) (C := {3}) (S₁ := {0, 1, 2, 4}) (S₂ := {3})
              (by decide) (by decide) (by decide) (by decide)
              (.cast (by decide) (.mul (.mul (.factor 0 b) (.factor 2 b)) (fac1 b)))
              (fac1 false) (fac1 r))) := by
        unfold b0Op
        have hg := GenInvTNEq.genInv_mul_left (inc := inc12) (Prem := Prem12)
          (U := inc12 0 ∪ inc12 2) (S₁ := {0}) (S₂ := {3}) (R := {0}) (C := {3})
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (.mul (.factor 0 b) (.factor 2 b)) (fac1 b) (fac1 false) (fac1 r)
        have hstep := (GenInvTNEq.mul_cast_right (by decide : ({0} : Finset (Fin 10)) ∪ {3} = inc12 1) _ _).trans
          ((GenInvTNEq.cast_congr _ hg).trans (GenInvTNEq.cast_cast _ _ _))
        have htr := genInvContr_cast_S1 (by decide : (inc12 0 ∪ inc12 2) ∪ ({0} : Finset (Fin 10)) = {0, 1, 2, 4})
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide : (inc12 0 ∪ inc12 2) ∪ ({0} : Finset (Fin 10)) ∪ {3} = (inc12 0 ∪ inc12 2) ∪ inc12 1)
          (by decide : ({0, 1, 2, 4} : Finset (Fin 10)) ∪ {3} = (inc12 0 ∪ inc12 2) ∪ inc12 1)
          (.cast (Finset.union_assoc (inc12 0 ∪ inc12 2) {0} {3}).symm (.mul (.mul (.factor 0 b) (.factor 2 b)) (fac1 b)))
          (fac1 false) (fac1 r)
        exact (hstep.trans htr).trans (GenInvTNEq.cast_congr _
          (GenInvTNEq.genInv_congr _ _ _ _ (GenInvTNEq.cast_cast _ _ _) (GenInvTNEq.refl _) (GenInvTNEq.refl _)))
      have hreord : GenInvTNEq inc12 Prem12 (S := ({0, 1, 2, 4} : Finset (Fin 10)) ∪ {3})
          (.cast (by decide) (.mul (.mul (.factor 0 b) (.factor 2 b)) (fac1 b)))
          (.cast (by decide) (.mul (.factor 0 b) (.mul (.factor 1 b) (.factor 2 b)))) := by
        unfold fac1
        have r1 : GenInvTNEq inc12 Prem12
            (.mul (.mul (.factor 0 b) (.factor 2 b)) (.cast (by decide : inc12 1 = {0} ∪ {3}) (.factor 1 b)))
            (.cast (by decide) (.mul (.factor 0 b) (.mul (.factor 2 b) (.factor 1 b)))) :=
          (GenInvTNEq.mul_cast_right _ _ _).trans ((GenInvTNEq.cast_congr _ (GenInvTNEq.mul_assoc _ _ _)).trans (GenInvTNEq.cast_cast _ _ _))
        have r2 : GenInvTNEq inc12 Prem12 (.mul (.factor 0 b) (.mul (.factor 2 b) (.factor 1 b)))
            (.cast (by decide) (.mul (.factor 0 b) (.mul (.factor 1 b) (.factor 2 b)))) :=
          (GenInvTNEq.mul_congr (GenInvTNEq.refl _) (GenInvTNEq.mul_comm _ _)).trans (GenInvTNEq.mul_cast_right _ _ _)
        exact (GenInvTNEq.cast_congr _ (r1.trans ((GenInvTNEq.cast_congr _ r2).trans (GenInvTNEq.cast_cast _ _ _)))).trans (GenInvTNEq.cast_cast _ _ _)
      have hm4 := hm2.trans ((GenInvTNEq.cast_congr _ (hm3.trans (GenInvTNEq.cast_congr _
        (GenInvTNEq.genInv_congr _ _ _ _ hreord (GenInvTNEq.refl _) (GenInvTNEq.refl _))))).trans
        (GenInvTNEq.cast_cast _ _ _))
      have hs1 := (GenInvTNEq.sumOut_congr {0, 1} hm4).trans (GenInvTNEq.sumOut_cast _ _ _)
      have hs2 := GenInvTNEq.genInv_sumOut_left (inc := inc12) (Prem := Prem12)
        (S₁ := {0, 1, 2, 4}) (S₂ := {3}) (R := {0}) (C := {3})
        (by decide) (by decide) (by decide) (by decide) {0, 1} (by decide) (by decide)
        (.cast (by decide) (.mul (.factor 0 b) (.mul (.factor 1 b) (.factor 2 b)))) (fac1 false) (fac1 r)
      have hcastIn : GenInvTNEq inc12 Prem12 (S := (({0, 1, 2, 4} : Finset (Fin 10)) \ {0, 1}) ∪ {3})
          (.cast (by decide) (.sumOut {0, 1} (.cast (by decide : (inc12 0 ∪ (inc12 1 ∪ inc12 2)) = ({0, 1, 2, 4} : Finset (Fin 10)) ∪ {3})
            (.mul (.factor 0 b) (.mul (.factor 1 b) (.factor 2 b))))))
          (.cast (by decide) (.sumOut {0, 1} (.mul (.factor 0 b) (.mul (.factor 1 b) (.factor 2 b))))) :=
        (GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_cast _ _ _)).trans (GenInvTNEq.cast_cast _ _ _)
      exact hs1.trans ((GenInvTNEq.cast_congr _ (hs2.trans (GenInvTNEq.cast_congr _
        (GenInvTNEq.genInv_congr _ _ _ _ hcastIn (GenInvTNEq.refl _) (GenInvTNEq.refl _))))).trans
        (GenInvTNEq.cast_cast _ _ _))
    exact (hpull m).trans ((GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _
      (GenInvTNEq.cast_congr _ (l12_swap_P1 m)) (GenInvTNEq.refl _) (GenInvTNEq.refl _))).trans (hpull (!m)).symm)
  exact (l12_group_P1 _ _ _ e3 e4 e5 e6 e7).trans
    ((sumOut_univ_local_left (by decide) {0, 1} (by decide) _ hlocal).trans
      (l12_group_P1 _ _ _ e3 e4 e5 e6 e7).symm)

/-- Structural regrouping helper for `P₅` (`5, 6, 7`): already the last 3 factors! -/
private lemma l12_group_P5 (e0 : TNExpr inc12 (inc12 0)) (e1 : TNExpr inc12 (inc12 1))
    (e2 : TNExpr inc12 (inc12 2)) (e3 : TNExpr inc12 (inc12 3))
    (e4 : TNExpr inc12 (inc12 4)) (e5 : TNExpr inc12 (inc12 5))
    (e6 : TNExpr inc12 (inc12 6)) (e7 : TNExpr inc12 (inc12 7)) :
    GenInvTNEq inc12 Prem12 (l12State e0 e1 e2 e3 e4 e5 e6 e7)
      (.cast (by decide) (.sumOut Finset.univ
        (.mul (.mul e0 (.mul e1 (.mul e2 (.mul e3 e4)))) (.mul e5 (.mul e6 e7))))) := by
  set tail := TNExpr.mul e5 (.mul e6 e7)
  have h1 : GenInvTNEq inc12 Prem12 (.mul e3 (.mul e4 tail)) (.cast (by decide) (.mul (.mul e3 e4) tail)) :=
    GenInvTNEq.mul_assoc_symm e3 e4 tail
  have h2 : GenInvTNEq inc12 Prem12 (.mul e2 (.mul e3 (.mul e4 tail)))
      (.cast (by decide) (.mul (.mul e2 (.mul e3 e4)) tail)) :=
    ((GenInvTNEq.mul_congr (GenInvTNEq.refl _) h1).trans (GenInvTNEq.mul_cast_right _ _ _)).trans
      ((GenInvTNEq.cast_congr _ (GenInvTNEq.mul_assoc_symm _ _ _)).trans (GenInvTNEq.cast_cast _ _ _))
  have h3 : GenInvTNEq inc12 Prem12 (.mul e1 (.mul e2 (.mul e3 (.mul e4 tail))))
      (.cast (by decide) (.mul (.mul e1 (.mul e2 (.mul e3 e4))) tail)) :=
    ((GenInvTNEq.mul_congr (GenInvTNEq.refl _) h2).trans (GenInvTNEq.mul_cast_right _ _ _)).trans
      ((GenInvTNEq.cast_congr _ (GenInvTNEq.mul_assoc_symm _ _ _)).trans (GenInvTNEq.cast_cast _ _ _))
  have h4 : GenInvTNEq inc12 Prem12 (.mul e0 (.mul e1 (.mul e2 (.mul e3 (.mul e4 tail)))))
      (.cast (by decide) (.mul (.mul e0 (.mul e1 (.mul e2 (.mul e3 e4)))) tail)) :=
    ((GenInvTNEq.mul_congr (GenInvTNEq.refl _) h3).trans (GenInvTNEq.mul_cast_right _ _ _)).trans
      ((GenInvTNEq.cast_congr _ (GenInvTNEq.mul_assoc_symm _ _ _)).trans (GenInvTNEq.cast_cast _ _ _))
  unfold l12State l12Prod
  exact (GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ ((GenInvTNEq.cast_congr _ h4).trans (GenInvTNEq.cast_cast _ _ _))).trans
    (GenInvTNEq.sumOut_cast _ _ _))).trans (GenInvTNEq.cast_cast _ _ _)

/-- **Step Rule 5A (`l12_step_P5_plain`):** Flip `C₀, C₁, E` directly when `C₀` is plain. -/
private lemma l12_step_P5_plain (m : Bool) (e0 : TNExpr inc12 (inc12 0))
    (e1 : TNExpr inc12 (inc12 1)) (e2 : TNExpr inc12 (inc12 2))
    (e3 : TNExpr inc12 (inc12 3)) (e4 : TNExpr inc12 (inc12 4)) :
    GenInvTNEq inc12 Prem12
      (l12State e0 e1 e2 e3 e4 (.factor 5 m) (.factor 6 m) (.factor 7 m))
      (l12State e0 e1 e2 e3 e4 (.factor 5 (!m)) (.factor 6 (!m)) (.factor 7 (!m))) :=
  (l12_group_P5 e0 e1 e2 e3 e4 _ _ _).trans
    ((sumOut_univ_local_right (by decide) {8, 9} (by decide) _ (l12_swap_P5 m)).trans
      (l12_group_P5 e0 e1 e2 e3 e4 _ _ _).symm)

/-- **Step Rule 5B (`l12_step_P5_right`):** Flip `C₀.right, C₁, E` across `G_{C₀₁}` via `genInv_mul_right` + `genInv_sumOut_right`! -/
private lemma l12_step_P5_right (l m : Bool) (e0 : TNExpr inc12 (inc12 0))
    (e1 : TNExpr inc12 (inc12 1)) (e2 : TNExpr inc12 (inc12 2))
    (e3 : TNExpr inc12 (inc12 3)) (e4 : TNExpr inc12 (inc12 4)) :
    GenInvTNEq inc12 Prem12
      (l12State e0 e1 e2 e3 e4 (c0Op l m) (.factor 6 m) (.factor 7 m))
      (l12State e0 e1 e2 e3 e4 (c0Op l (!m)) (.factor 6 (!m)) (.factor 7 (!m))) := by
  have hlocal : GenInvTNEq inc12 Prem12
      (.sumOut {8, 9} (.mul (c0Op l m) (.mul (.factor 6 m) (.factor 7 m))))
      (.sumOut {8, 9} (.mul (c0Op l (!m)) (.mul (.factor 6 (!m)) (.factor 7 (!m))))) := by
    have hpull : ∀ b : Bool,
        GenInvTNEq inc12 Prem12
          (.sumOut {8, 9} (.mul (c0Op l b) (.mul (.factor 6 b) (.factor 7 b))))
          (.cast (by decide)
            (.genInvContr (R := {6}) (C := {8}) (S₁ := {6}) (S₂ := ({7, 8, 9} : Finset (Fin 10)) \ {8, 9})
              (by decide) (by decide) (by decide) (by decide)
              (fac5 l) (fac5 false)
              (.cast (by decide) (.sumOut {8, 9} (.mul (.factor 5 b) (.mul (.factor 6 b) (.factor 7 b))))))) := fun b => by
      have hm1 : GenInvTNEq inc12 Prem12 (.mul (c0Op l b) (.mul (.factor 6 b) (.factor 7 b)))
          (.cast (by decide)
            (.genInvContr (R := {6}) (C := {8}) (S₁ := {6}) (S₂ := {7, 8, 9})
              (by decide) (by decide) (by decide) (by decide)
              (fac5 l) (fac5 false)
              (.cast (by decide) (.mul (fac5 b) (.mul (.factor 6 b) (.factor 7 b)))))) := by
        unfold c0Op
        have hg := GenInvTNEq.genInv_mul_right (inc := inc12) (Prem := Prem12)
          (S₁ := {6}) (S₂ := {8}) (V := inc12 6 ∪ inc12 7) (R := {6}) (C := {8})
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (fac5 l) (fac5 false) (fac5 b) (.mul (.factor 6 b) (.factor 7 b))
        have hstep := (GenInvTNEq.mul_cast_left (by decide : ({6} : Finset (Fin 10)) ∪ {8} = inc12 5) _ _).trans
          ((GenInvTNEq.cast_congr _ hg).trans (GenInvTNEq.cast_cast _ _ _))
        have htr := genInvContr_cast_S2 (by decide : ({8} : Finset (Fin 10)) ∪ (inc12 6 ∪ inc12 7) = {7, 8, 9})
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide : ({6} : Finset (Fin 10)) ∪ ({8} ∪ (inc12 6 ∪ inc12 7)) = {6, 7, 8, 9})
          (by decide : ({6} : Finset (Fin 10)) ∪ {7, 8, 9} = {6, 7, 8, 9})
          (fac5 l) (fac5 false) (.cast (Finset.union_assoc {6} {8} (inc12 6 ∪ inc12 7)) (.mul (fac5 b) (.mul (.factor 6 b) (.factor 7 b))))
        exact (hstep.trans htr).trans (GenInvTNEq.cast_congr _
          (GenInvTNEq.genInv_congr _ _ _ _ (GenInvTNEq.refl _) (GenInvTNEq.refl _) (GenInvTNEq.cast_cast _ _ _)))
      have hreord : GenInvTNEq inc12 Prem12 (S := ({6} : Finset (Fin 10)) ∪ {7, 8, 9})
          (.cast (by decide) (.mul (fac5 b) (.mul (.factor 6 b) (.factor 7 b))))
          (.cast (by decide) (.mul (.factor 5 b) (.mul (.factor 6 b) (.factor 7 b)))) := by
        unfold fac5
        exact (GenInvTNEq.cast_congr _ (GenInvTNEq.mul_cast_left _ _ _)).trans (GenInvTNEq.cast_cast _ _ _)
      have hm2 := hm1.trans (GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _ (GenInvTNEq.refl _) (GenInvTNEq.refl _) hreord))
      have hs1 := (GenInvTNEq.sumOut_congr {8, 9} hm2).trans (GenInvTNEq.sumOut_cast _ _ _)
      have hs2 := GenInvTNEq.genInv_sumOut_right (inc := inc12) (Prem := Prem12)
        (S₁ := {6}) (S₂ := {7, 8, 9}) (R := {6}) (C := {8})
        (by decide) (by decide) (by decide) (by decide) {8, 9} (by decide) (by decide)
        (fac5 l) (fac5 false) (.cast (by decide) (.mul (.factor 5 b) (.mul (.factor 6 b) (.factor 7 b))))
      have hcastIn : GenInvTNEq inc12 Prem12 (S := ({6} : Finset (Fin 10)) ∪ ({7, 8, 9} \ {8, 9}))
          (.cast (by decide) (.sumOut {8, 9} (.cast (by decide : (inc12 5 ∪ (inc12 6 ∪ inc12 7)) = ({6} : Finset (Fin 10)) ∪ {7, 8, 9})
            (.mul (.factor 5 b) (.mul (.factor 6 b) (.factor 7 b))))))
          (.cast (by decide) (.sumOut {8, 9} (.mul (.factor 5 b) (.mul (.factor 6 b) (.factor 7 b))))) :=
        (GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_cast _ _ _)).trans (GenInvTNEq.cast_cast _ _ _)
      exact hs1.trans ((GenInvTNEq.cast_congr _ (hs2.trans (GenInvTNEq.cast_congr _
        (GenInvTNEq.genInv_congr _ _ _ _ (GenInvTNEq.refl _) (GenInvTNEq.refl _) hcastIn)))).trans
        (GenInvTNEq.cast_cast _ _ _))
    exact (hpull m).trans ((GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _
      (GenInvTNEq.refl _) (GenInvTNEq.refl _) (GenInvTNEq.cast_congr _ (l12_swap_P5 m)))).trans (hpull (!m)).symm)
  exact (l12_group_P5 e0 e1 e2 e3 e4 _ _ _).trans
    ((sumOut_univ_local_right (by decide) {8, 9} (by decide) _ hlocal).trans
      (l12_group_P5 e0 e1 e2 e3 e4 _ _ _).symm)

/-- Structural regrouping helper for `P₄` (`2, 3, 4, 6`): only 1 swap (`e5` past `e6`)! -/
private lemma l12_group_P4 (e0 : TNExpr inc12 (inc12 0)) (e1 : TNExpr inc12 (inc12 1))
    (e2 : TNExpr inc12 (inc12 2)) (e3 : TNExpr inc12 (inc12 3))
    (e4 : TNExpr inc12 (inc12 4)) (e5 : TNExpr inc12 (inc12 5))
    (e6 : TNExpr inc12 (inc12 6)) (e7 : TNExpr inc12 (inc12 7)) :
    GenInvTNEq inc12 Prem12 (l12State e0 e1 e2 e3 e4 e5 e6 e7)
      (.cast (by decide) (.sumOut Finset.univ
        (.mul (.mul e2 (.mul e3 (.mul e4 e6))) (.mul e0 (.mul e1 (.mul e5 e7)))))) := by
  have s1 : GenInvTNEq inc12 Prem12 (.mul e5 (.mul e6 e7))
      (.cast (by decide) (.mul e6 (.mul e5 e7))) := GenInvTNEq.mul_swap_left e5 e6 e7
  set tail := TNExpr.mul e5 e7
  have s2 : GenInvTNEq inc12 Prem12 (.mul e4 (.mul e6 tail)) (.cast (by decide) (.mul (.mul e4 e6) tail)) :=
    GenInvTNEq.mul_assoc_symm e4 e6 tail
  have s3 : GenInvTNEq inc12 Prem12 (.mul e3 (.mul e4 (.mul e6 tail)))
      (.cast (by decide) (.mul (.mul e3 (.mul e4 e6)) tail)) :=
    ((GenInvTNEq.mul_congr (GenInvTNEq.refl _) s2).trans (GenInvTNEq.mul_cast_right _ _ _)).trans
      ((GenInvTNEq.cast_congr _ (GenInvTNEq.mul_assoc_symm _ _ _)).trans (GenInvTNEq.cast_cast _ _ _))
  have s4 : GenInvTNEq inc12 Prem12 (.mul e2 (.mul e3 (.mul e4 (.mul e6 tail))))
      (.cast (by decide) (.mul (.mul e2 (.mul e3 (.mul e4 e6))) tail)) :=
    ((GenInvTNEq.mul_congr (GenInvTNEq.refl _) s3).trans (GenInvTNEq.mul_cast_right _ _ _)).trans
      ((GenInvTNEq.cast_congr _ (GenInvTNEq.mul_assoc_symm _ _ _)).trans (GenInvTNEq.cast_cast _ _ _))
  set front := TNExpr.mul e2 (.mul e3 (.mul e4 e6))
  have s5 : GenInvTNEq inc12 Prem12 (.mul e1 (.mul front tail))
      (.cast (by decide) (.mul front (.mul e1 tail))) := GenInvTNEq.mul_swap_left e1 front tail
  have s6 : GenInvTNEq inc12 Prem12 (.mul e0 (.mul front (.mul e1 tail)))
      (.cast (by decide) (.mul front (.mul e0 (.mul e1 tail)))) := GenInvTNEq.mul_swap_left e0 front (.mul e1 tail)
  have hall : GenInvTNEq inc12 Prem12
      (.mul e0 (.mul e1 (.mul e2 (.mul e3 (.mul e4 (.mul e5 (.mul e6 e7)))))))
      (.cast (by decide) (.mul front (.mul e0 (.mul e1 tail)))) := by
    have p1 := (GenInvTNEq.mul_congr (GenInvTNEq.refl e4) s1).trans (GenInvTNEq.mul_cast_right _ _ _)
    have p2 := (GenInvTNEq.mul_congr (GenInvTNEq.refl e3) p1).trans (GenInvTNEq.mul_cast_right _ _ _)
    have p3 := (GenInvTNEq.mul_congr (GenInvTNEq.refl e2) p2).trans (GenInvTNEq.mul_cast_right _ _ _)
    have p4 := p3.trans ((GenInvTNEq.cast_congr _ s4).trans (GenInvTNEq.cast_cast _ _ _))
    have p5 := ((GenInvTNEq.mul_congr (GenInvTNEq.refl e1) p4).trans (GenInvTNEq.mul_cast_right _ _ _)).trans
      ((GenInvTNEq.cast_congr _ s5).trans (GenInvTNEq.cast_cast _ _ _))
    exact ((GenInvTNEq.mul_congr (GenInvTNEq.refl e0) p5).trans (GenInvTNEq.mul_cast_right _ _ _)).trans
      ((GenInvTNEq.cast_congr _ s6).trans (GenInvTNEq.cast_cast _ _ _))
  unfold l12State l12Prod
  exact (GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ ((GenInvTNEq.cast_congr _ hall).trans (GenInvTNEq.cast_cast _ _ _))).trans
    (GenInvTNEq.sumOut_cast _ _ _))).trans (GenInvTNEq.cast_cast _ _ _)

/-- **Step Rule 4 (`l12_step_P4`):** Flip `B₁, B₂, M, C₁` directly! -/
private lemma l12_step_P4 (m : Bool) (e0 : TNExpr inc12 (inc12 0)) (e1 : TNExpr inc12 (inc12 1))
    (e5 : TNExpr inc12 (inc12 5)) (e7 : TNExpr inc12 (inc12 7)) :
    GenInvTNEq inc12 Prem12
      (l12State e0 e1 (.factor 2 m) (.factor 3 m) (.factor 4 m) e5 (.factor 6 m) e7)
      (l12State e0 e1 (.factor 2 (!m)) (.factor 3 (!m)) (.factor 4 (!m)) e5 (.factor 6 (!m)) e7) :=
  (l12_group_P4 e0 e1 _ _ _ e5 _ e7).trans
    ((sumOut_univ_local_left (by decide) {4, 5, 7} (by decide) _ (l12_swap_P4 m)).trans
      (l12_group_P4 e0 e1 _ _ _ e5 _ e7).symm)

/-- Structural regrouping helper for `P₂` (`1, 4, 5`): only 2 swaps (`e1` past `e2, e3`)! -/
private lemma l12_group_P2 (e0 : TNExpr inc12 (inc12 0)) (e1 : TNExpr inc12 (inc12 1))
    (e2 : TNExpr inc12 (inc12 2)) (e3 : TNExpr inc12 (inc12 3))
    (e4 : TNExpr inc12 (inc12 4)) (e5 : TNExpr inc12 (inc12 5))
    (e6 : TNExpr inc12 (inc12 6)) (e7 : TNExpr inc12 (inc12 7)) :
    GenInvTNEq inc12 Prem12 (l12State e0 e1 e2 e3 e4 e5 e6 e7)
      (.cast (by decide) (.sumOut Finset.univ
        (.mul (.mul e1 (.mul e4 e5)) (.mul e0 (.mul e2 (.mul e3 (.mul e6 e7))))))) := by
  set tail := TNExpr.mul e6 e7
  have s1 : GenInvTNEq inc12 Prem12 (.mul e4 (.mul e5 tail)) (.cast (by decide) (.mul (.mul e4 e5) tail)) :=
    GenInvTNEq.mul_assoc_symm e4 e5 tail
  set m45 := TNExpr.mul e4 e5
  have s2 : GenInvTNEq inc12 Prem12 (.mul e3 (.mul m45 tail)) (.cast (by decide) (.mul m45 (.mul e3 tail))) :=
    GenInvTNEq.mul_swap_left e3 m45 tail
  have s3 : GenInvTNEq inc12 Prem12 (.mul e2 (.mul m45 (.mul e3 tail)))
      (.cast (by decide) (.mul m45 (.mul e2 (.mul e3 tail)))) :=
    GenInvTNEq.mul_swap_left e2 m45 (.mul e3 tail)
  have s4 : GenInvTNEq inc12 Prem12 (.mul e1 (.mul m45 (.mul e2 (.mul e3 tail))))
      (.cast (by decide) (.mul (.mul e1 m45) (.mul e2 (.mul e3 tail)))) :=
    GenInvTNEq.mul_assoc_symm e1 m45 (.mul e2 (.mul e3 tail))
  have s5 : GenInvTNEq inc12 Prem12 (.mul e0 (.mul (.mul e1 m45) (.mul e2 (.mul e3 tail))))
      (.cast (by decide) (.mul (.mul e1 m45) (.mul e0 (.mul e2 (.mul e3 tail))))) :=
    GenInvTNEq.mul_swap_left e0 (.mul e1 m45) (.mul e2 (.mul e3 tail))
  have hall : GenInvTNEq inc12 Prem12
      (.mul e0 (.mul e1 (.mul e2 (.mul e3 (.mul e4 (.mul e5 tail))))))
      (.cast (by decide) (.mul (.mul e1 m45) (.mul e0 (.mul e2 (.mul e3 tail))))) := by
    have p1 := ((GenInvTNEq.mul_congr (GenInvTNEq.refl e3) s1).trans (GenInvTNEq.mul_cast_right _ _ _)).trans
      ((GenInvTNEq.cast_congr _ s2).trans (GenInvTNEq.cast_cast _ _ _))
    have p2 := ((GenInvTNEq.mul_congr (GenInvTNEq.refl e2) p1).trans (GenInvTNEq.mul_cast_right _ _ _)).trans
      ((GenInvTNEq.cast_congr _ s3).trans (GenInvTNEq.cast_cast _ _ _))
    have p3 := ((GenInvTNEq.mul_congr (GenInvTNEq.refl e1) p2).trans (GenInvTNEq.mul_cast_right _ _ _)).trans
      ((GenInvTNEq.cast_congr _ s4).trans (GenInvTNEq.cast_cast _ _ _))
    exact ((GenInvTNEq.mul_congr (GenInvTNEq.refl e0) p3).trans (GenInvTNEq.mul_cast_right _ _ _)).trans
      ((GenInvTNEq.cast_congr _ s5).trans (GenInvTNEq.cast_cast _ _ _))
  unfold l12State l12Prod
  exact (GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ ((GenInvTNEq.cast_congr _ hall).trans (GenInvTNEq.cast_cast _ _ _))).trans
    (GenInvTNEq.sumOut_cast _ _ _))).trans (GenInvTNEq.cast_cast _ _ _)

/-- **Step Rule 2 (`l12_step_P2_mid`):** SIMULTANEOUS Double-Generalized-Inverse Cross-Layer Swap!
Pulls `B₀.right`, `M`, `C₀.left` across **BOTH** `G_{B₀₁}` (`genInv_mul_right` + `genInv_sumOut_right`)
AND `G_{C₀₁}` (`genInv_mul_left` + `genInv_sumOut_left`) simultaneously, swaps `P₂`, and pops back out! -/
private lemma l12_step_P2_mid (l m r : Bool) (e0 : TNExpr inc12 (inc12 0))
    (e2 : TNExpr inc12 (inc12 2)) (e3 : TNExpr inc12 (inc12 3))
    (e6 : TNExpr inc12 (inc12 6)) (e7 : TNExpr inc12 (inc12 7)) :
    GenInvTNEq inc12 Prem12
      (l12State e0 (b0Op l m) e2 e3 (.factor 4 m) (c0Op m r) e6 e7)
      (l12State e0 (b0Op l (!m)) e2 e3 (.factor 4 (!m)) (c0Op (!m) r) e6 e7) := by
  have hlocal : GenInvTNEq inc12 Prem12
      (.sumOut {3, 6} (.mul (b0Op l m) (.mul (.factor 4 m) (c0Op m r))))
      (.sumOut {3, 6} (.mul (b0Op l (!m)) (.mul (.factor 4 (!m)) (c0Op (!m) r)))) := by
    have hpull : ∀ b : Bool,
        GenInvTNEq inc12 Prem12
          (.sumOut {3, 6} (.mul (b0Op l b) (.mul (.factor 4 b) (c0Op b r))))
          (.cast (by decide)
            (.genInvContr (R := {6}) (C := {8}) (S₁ := ({0, 4, 5, 7} : Finset (Fin 10))) (S₂ := {8})
              (by decide) (by decide) (by decide) (by decide)
              (.cast (by decide)
                (.genInvContr (R := {0}) (C := {3}) (S₁ := {0}) (S₂ := ({4, 5, 7, 8} : Finset (Fin 10)))
                  (by decide) (by decide) (by decide) (by decide)
                  (fac1 l) (fac1 false)
                  (.cast (by decide) (.sumOut {3, 6} (.mul (.factor 1 b) (.mul (.factor 4 b) (.factor 5 b)))))))
              (fac5 false) (fac5 r))) := fun b => by
      -- Step A: pull `e4` into `c0Op` via `genInv_mul_left`
      have hA : GenInvTNEq inc12 Prem12 (.mul (.factor 4 b) (c0Op b r))
          (.cast (by decide)
            (.genInvContr (R := {6}) (C := {8}) (S₁ := {3, 4, 5, 6, 7}) (S₂ := {8})
              (by decide) (by decide) (by decide) (by decide)
              (.cast (by decide) (.mul (.factor 4 b) (.factor 5 b)))
              (fac5 false) (fac5 r))) := by
        unfold c0Op
        have hg := GenInvTNEq.genInv_mul_left (inc := inc12) (Prem := Prem12)
          (U := inc12 4) (S₁ := {6}) (S₂ := {8}) (R := {6}) (C := {8})
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (.factor 4 b) (fac5 b) (fac5 false) (fac5 r)
        have hstep := (GenInvTNEq.mul_cast_right (by decide : ({6} : Finset (Fin 10)) ∪ {8} = inc12 5) _ _).trans
          ((GenInvTNEq.cast_congr _ hg).trans (GenInvTNEq.cast_cast _ _ _))
        have hcastS1 := genInvContr_cast_S1 (S₁ := inc12 4 ∪ {6}) (S₁' := {3, 4, 5, 6, 7}) (S₂ := {8})
          (R := {6}) (C := {8}) (T := inc12 4 ∪ inc12 5)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (.cast (Finset.union_assoc (inc12 4) {6} {8}).symm (.mul (.factor 4 b) (fac5 b))) (fac5 false) (fac5 r)
        have hstrip : GenInvTNEq inc12 Prem12 (S := ({3, 4, 5, 6, 7} : Finset (Fin 10)) ∪ {8})
            (.cast (by decide) (.cast (Finset.union_assoc (inc12 4) {6} {8}).symm (.mul (.factor 4 b) (fac5 b))))
            (.cast (by decide) (.mul (.factor 4 b) (.factor 5 b))) := by
          unfold fac5
          exact (GenInvTNEq.cast_cast _ _ _).trans
            ((GenInvTNEq.cast_congr _ (GenInvTNEq.mul_cast_right _ _ _)).trans (GenInvTNEq.cast_cast _ _ _))
        exact (hstep.trans hcastS1).trans
          (GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _ hstrip (GenInvTNEq.refl _) (GenInvTNEq.refl _)))
      -- Step B: pull `b0Op l b` into `c0Op` via `genInv_mul_left`
      have hB : GenInvTNEq inc12 Prem12 (.mul (b0Op l b) (.mul (.factor 4 b) (c0Op b r)))
          (.cast (by decide)
            (.genInvContr (R := {6}) (C := {8}) (S₁ := {0, 3, 4, 5, 6, 7}) (S₂ := {8})
              (by decide) (by decide) (by decide) (by decide)
              (.cast (by decide) (.mul (b0Op l b) (.mul (.factor 4 b) (.factor 5 b))))
              (fac5 false) (fac5 r))) := by
        have hg := GenInvTNEq.genInv_mul_left (inc := inc12) (Prem := Prem12)
          (U := inc12 1) (S₁ := {3, 4, 5, 6, 7}) (S₂ := {8}) (R := {6}) (C := {8})
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (b0Op l b)
          (.cast (by decide : inc12 4 ∪ inc12 5 = ({3, 4, 5, 6, 7} : Finset (Fin 10)) ∪ {8})
            (.mul (.factor 4 b) (.factor 5 b)))
          (fac5 false) (fac5 r)
        have h1 := ((GenInvTNEq.mul_congr (GenInvTNEq.refl _) hA).trans (GenInvTNEq.mul_cast_right _ _ _)).trans
          ((GenInvTNEq.cast_congr _ hg).trans (GenInvTNEq.cast_cast _ _ _))
        have hcastS1 := genInvContr_cast_S1 (S₁ := inc12 1 ∪ {3, 4, 5, 6, 7}) (S₁' := {0, 3, 4, 5, 6, 7}) (S₂ := {8})
          (R := {6}) (C := {8}) (T := inc12 1 ∪ (inc12 4 ∪ inc12 5))
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (.cast (Finset.union_assoc (inc12 1) {3, 4, 5, 6, 7} {8}).symm
            (.mul (b0Op l b) (.cast (by decide : inc12 4 ∪ inc12 5 = ({3, 4, 5, 6, 7} : Finset (Fin 10)) ∪ {8})
              (.mul (.factor 4 b) (.factor 5 b)))))
          (fac5 false) (fac5 r)
        have hstrip : GenInvTNEq inc12 Prem12 (S := ({0, 3, 4, 5, 6, 7} : Finset (Fin 10)) ∪ {8})
            (.cast (by decide) (.cast (Finset.union_assoc (inc12 1) {3, 4, 5, 6, 7} {8}).symm
              (.mul (b0Op l b) (.cast (by decide : inc12 4 ∪ inc12 5 = ({3, 4, 5, 6, 7} : Finset (Fin 10)) ∪ {8})
                (.mul (.factor 4 b) (.factor 5 b))))))
            (.cast (by decide) (.mul (b0Op l b) (.mul (.factor 4 b) (.factor 5 b)))) :=
          (GenInvTNEq.cast_cast _ _ _).trans
            ((GenInvTNEq.cast_congr _ (GenInvTNEq.mul_cast_right _ _ _)).trans (GenInvTNEq.cast_cast _ _ _))
        exact (h1.trans hcastS1).trans
          (GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _ hstrip (GenInvTNEq.refl _) (GenInvTNEq.refl _)))
      -- Step C: pull `sumOut {3, 6}` into `c0Op` via `genInv_sumOut_left`
      have hC : GenInvTNEq inc12 Prem12 (.sumOut {3, 6} (.mul (b0Op l b) (.mul (.factor 4 b) (c0Op b r))))
          (.cast (by decide)
            (.genInvContr (R := {6}) (C := {8}) (S₁ := {0, 4, 5, 7}) (S₂ := {8})
              (by decide) (by decide) (by decide) (by decide)
              (.cast (by decide) (.sumOut {3, 6} (.mul (b0Op l b) (.mul (.factor 4 b) (.factor 5 b)))))
              (fac5 false) (fac5 r))) := by
        have hs1 := (GenInvTNEq.sumOut_congr {3, 6} hB).trans (GenInvTNEq.sumOut_cast _ _ _)
        have hs2 := GenInvTNEq.genInv_sumOut_left (inc := inc12) (Prem := Prem12)
          (S₁ := {0, 3, 4, 5, 6, 7}) (S₂ := {8}) (R := {6}) (C := {8})
          (by decide) (by decide) (by decide) (by decide) {3, 6} (by decide) (by decide)
          (.cast (by decide : inc12 1 ∪ (inc12 4 ∪ inc12 5) = ({0, 3, 4, 5, 6, 7} : Finset (Fin 10)) ∪ {8})
            (.mul (b0Op l b) (.mul (.factor 4 b) (.factor 5 b))))
          (fac5 false) (fac5 r)
        have hstep := hs1.trans ((GenInvTNEq.cast_congr _ hs2).trans (GenInvTNEq.cast_cast _ _ _))
        have hcastS1 := genInvContr_cast_S1 (S₁ := ({0, 3, 4, 5, 6, 7} : Finset (Fin 10)) \ {3, 6})
          (S₁' := {0, 4, 5, 7}) (S₂ := {8}) (R := {6}) (C := {8})
          (T := (inc12 1 ∪ (inc12 4 ∪ inc12 5)) \ {3, 6})
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (.cast (by decide : (({0, 3, 4, 5, 6, 7} : Finset (Fin 10)) ∪ {8}) \ {3, 6} =
              (({0, 3, 4, 5, 6, 7} : Finset (Fin 10)) \ {3, 6}) ∪ {8})
            (.sumOut {3, 6}
              (.cast (by decide : inc12 1 ∪ (inc12 4 ∪ inc12 5) = ({0, 3, 4, 5, 6, 7} : Finset (Fin 10)) ∪ {8})
                (.mul (b0Op l b) (.mul (.factor 4 b) (.factor 5 b))))))
          (fac5 false) (fac5 r)
        have hcastIn : GenInvTNEq inc12 Prem12 (S := ({0, 4, 5, 7} : Finset (Fin 10)) ∪ {8})
            (.cast (by decide)
              (.cast (by decide : (({0, 3, 4, 5, 6, 7} : Finset (Fin 10)) ∪ {8}) \ {3, 6} =
                  (({0, 3, 4, 5, 6, 7} : Finset (Fin 10)) \ {3, 6}) ∪ {8})
                (.sumOut {3, 6}
                  (.cast (by decide : inc12 1 ∪ (inc12 4 ∪ inc12 5) = ({0, 3, 4, 5, 6, 7} : Finset (Fin 10)) ∪ {8})
                    (.mul (b0Op l b) (.mul (.factor 4 b) (.factor 5 b)))))))
            (.cast (by decide) (.sumOut {3, 6} (.mul (b0Op l b) (.mul (.factor 4 b) (.factor 5 b))))) :=
          (GenInvTNEq.cast_cast _ _ _).trans
            ((GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_cast _ _ _)).trans (GenInvTNEq.cast_cast _ _ _))
        exact (hstep.trans hcastS1).trans
          (GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _ hcastIn (GenInvTNEq.refl _) (GenInvTNEq.refl _)))
      -- Step D: INSIDE `c0Op`'s left slot, pull `e4 * factor 5 b` and `sumOut {3, 6}` into `b0Op` via `genInv_mul_right` + `genInv_sumOut_right`!
      have hD : GenInvTNEq inc12 Prem12
          (.sumOut {3, 6} (.mul (b0Op l b) (.mul (.factor 4 b) (.factor 5 b))))
          (.cast (by decide)
            (.genInvContr (R := {0}) (C := {3}) (S₁ := {0}) (S₂ := {4, 5, 7, 8})
              (by decide) (by decide) (by decide) (by decide)
              (fac1 l) (fac1 false)
              (.cast (by decide) (.sumOut {3, 6} (.mul (.factor 1 b) (.mul (.factor 4 b) (.factor 5 b))))))) := by
        have hm1 : GenInvTNEq inc12 Prem12 (.mul (b0Op l b) (.mul (.factor 4 b) (.factor 5 b)))
            (.cast (by decide)
              (.genInvContr (R := {0}) (C := {3}) (S₁ := {0}) (S₂ := {3, 4, 5, 6, 7, 8})
                (by decide) (by decide) (by decide) (by decide)
                (fac1 l) (fac1 false)
                (.cast (by decide) (.mul (.factor 1 b) (.mul (.factor 4 b) (.factor 5 b)))))) := by
          unfold b0Op
          have hg := GenInvTNEq.genInv_mul_right (inc := inc12) (Prem := Prem12)
            (S₁ := {0}) (S₂ := {3}) (V := inc12 4 ∪ inc12 5) (R := {0}) (C := {3})
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (fac1 l) (fac1 false) (fac1 b) (.mul (.factor 4 b) (.factor 5 b))
          have hstep := (GenInvTNEq.mul_cast_left (by decide : ({0} : Finset (Fin 10)) ∪ {3} = inc12 1) _ _).trans
            ((GenInvTNEq.cast_congr _ hg).trans (GenInvTNEq.cast_cast _ _ _))
          have hcastS2 := genInvContr_cast_S2 (S₁ := {0}) (S₂ := ({3} : Finset (Fin 10)) ∪ (inc12 4 ∪ inc12 5))
            (S₂' := {3, 4, 5, 6, 7, 8}) (R := {0}) (C := {3}) (T := inc12 1 ∪ (inc12 4 ∪ inc12 5))
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (fac1 l) (fac1 false)
            (.cast (Finset.union_assoc {0} {3} (inc12 4 ∪ inc12 5)) (.mul (fac1 b) (.mul (.factor 4 b) (.factor 5 b))))
          have hst : GenInvTNEq inc12 Prem12 (S := ({0} : Finset (Fin 10)) ∪ {3, 4, 5, 6, 7, 8})
              (.cast (by decide)
                (.cast (Finset.union_assoc {0} {3} (inc12 4 ∪ inc12 5)) (.mul (fac1 b) (.mul (.factor 4 b) (.factor 5 b)))))
              (.cast (by decide) (.mul (.factor 1 b) (.mul (.factor 4 b) (.factor 5 b)))) := by
            unfold fac1
            exact (GenInvTNEq.cast_cast _ _ _).trans
              ((GenInvTNEq.cast_congr _ (GenInvTNEq.mul_cast_left _ _ _)).trans (GenInvTNEq.cast_cast _ _ _))
          exact (hstep.trans hcastS2).trans
            (GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _ (GenInvTNEq.refl _) (GenInvTNEq.refl _) hst))
        have hs1 := (GenInvTNEq.sumOut_congr {3, 6} hm1).trans (GenInvTNEq.sumOut_cast _ _ _)
        have hs2 := GenInvTNEq.genInv_sumOut_right (inc := inc12) (Prem := Prem12)
          (S₁ := {0}) (S₂ := {3, 4, 5, 6, 7, 8}) (R := {0}) (C := {3})
          (by decide) (by decide) (by decide) (by decide) {3, 6} (by decide) (by decide)
          (fac1 l) (fac1 false)
          (.cast (by decide : inc12 1 ∪ (inc12 4 ∪ inc12 5) = ({0} : Finset (Fin 10)) ∪ {3, 4, 5, 6, 7, 8})
            (.mul (.factor 1 b) (.mul (.factor 4 b) (.factor 5 b))))
        have hstep := hs1.trans ((GenInvTNEq.cast_congr _ hs2).trans (GenInvTNEq.cast_cast _ _ _))
        have hcastS2 := genInvContr_cast_S2 (S₁ := {0})
          (S₂ := ({3, 4, 5, 6, 7, 8} : Finset (Fin 10)) \ {3, 6}) (S₂' := {4, 5, 7, 8})
          (R := {0}) (C := {3}) (T := (inc12 1 ∪ (inc12 4 ∪ inc12 5)) \ {3, 6})
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (fac1 l) (fac1 false)
          (.cast (by decide : (({0} : Finset (Fin 10)) ∪ {3, 4, 5, 6, 7, 8}) \ {3, 6} =
              ({0} : Finset (Fin 10)) ∪ ({3, 4, 5, 6, 7, 8} \ {3, 6}))
            (.sumOut {3, 6}
              (.cast (by decide : inc12 1 ∪ (inc12 4 ∪ inc12 5) = ({0} : Finset (Fin 10)) ∪ {3, 4, 5, 6, 7, 8})
                (.mul (.factor 1 b) (.mul (.factor 4 b) (.factor 5 b))))))
        have hcastIn : GenInvTNEq inc12 Prem12 (S := ({0} : Finset (Fin 10)) ∪ {4, 5, 7, 8})
            (.cast (by decide)
              (.cast (by decide : (({0} : Finset (Fin 10)) ∪ {3, 4, 5, 6, 7, 8}) \ {3, 6} =
                  ({0} : Finset (Fin 10)) ∪ ({3, 4, 5, 6, 7, 8} \ {3, 6}))
                (.sumOut {3, 6}
                  (.cast (by decide : inc12 1 ∪ (inc12 4 ∪ inc12 5) = ({0} : Finset (Fin 10)) ∪ {3, 4, 5, 6, 7, 8})
                    (.mul (.factor 1 b) (.mul (.factor 4 b) (.factor 5 b)))))))
            (.cast (by decide) (.sumOut {3, 6} (.mul (.factor 1 b) (.mul (.factor 4 b) (.factor 5 b))))) :=
          (GenInvTNEq.cast_cast _ _ _).trans
            ((GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_cast _ _ _)).trans (GenInvTNEq.cast_cast _ _ _))
        exact (hstep.trans hcastS2).trans
          (GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _ (GenInvTNEq.refl _) (GenInvTNEq.refl _) hcastIn))
      exact hC.trans (GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _
        ((GenInvTNEq.cast_congr _ hD).trans (GenInvTNEq.cast_cast _ _ _)) (GenInvTNEq.refl _) (GenInvTNEq.refl _)))
    exact (hpull m).trans
      ((GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _
        (GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _ (GenInvTNEq.refl _) (GenInvTNEq.refl _)
          (GenInvTNEq.cast_congr _ (l12_swap_P2 m))))
        (GenInvTNEq.refl _) (GenInvTNEq.refl _))).trans (hpull (!m)).symm)
  exact (l12_group_P2 e0 _ e2 e3 _ _ e6 e7).trans
    ((sumOut_univ_local_left (by decide) {3, 6} (by decide) _ hlocal).trans
      (l12_group_P2 e0 _ e2 e3 _ _ e6 e7).symm)

/-- Structural regrouping helper for `P₃` (`1, 2, 4, 5, 6`): only 3 swaps (`e3` past `e4, e5, e6`)! -/
private lemma l12_group_P3 (e0 : TNExpr inc12 (inc12 0)) (e1 : TNExpr inc12 (inc12 1))
    (e2 : TNExpr inc12 (inc12 2)) (e3 : TNExpr inc12 (inc12 3))
    (e4 : TNExpr inc12 (inc12 4)) (e5 : TNExpr inc12 (inc12 5))
    (e6 : TNExpr inc12 (inc12 6)) (e7 : TNExpr inc12 (inc12 7)) :
    GenInvTNEq inc12 Prem12 (l12State e0 e1 e2 e3 e4 e5 e6 e7)
      (.cast (by decide) (.sumOut Finset.univ
        (.mul (.mul e1 (.mul (.mul e2 (.mul e4 e6)) e5)) (.mul e0 (.mul e3 e7))))) := by
  -- 1. Pull `e5` to right of `e6`: `e5 * (e6 * e7) ≈ e6 * (e5 * e7)`
  have s1 : GenInvTNEq inc12 Prem12 (.mul e5 (.mul e6 e7)) (.cast (by decide) (.mul e6 (.mul e5 e7))) :=
    GenInvTNEq.mul_swap_left e5 e6 e7
  -- 2. Group `(e4 * e6) * (e5 * e7)` → `((e4 * e6) * e5) * e7`
  have s2 : GenInvTNEq inc12 Prem12 (.mul e4 (.mul e6 (.mul e5 e7)))
      (.cast (by decide) (.mul (.mul e4 e6) (.mul e5 e7))) := GenInvTNEq.mul_assoc_symm e4 e6 (.mul e5 e7)
  have s3 : GenInvTNEq inc12 Prem12 (.mul (.mul e4 e6) (.mul e5 e7))
      (.cast (by decide) (.mul (.mul (.mul e4 e6) e5) e7)) := GenInvTNEq.mul_assoc_symm (.mul e4 e6) e5 e7
  -- 3. Swap `e3` past `((e4 * e6) * e5)`: `e3 * (blk * e7) ≈ blk * (e3 * e7)`
  set blk := TNExpr.mul (.mul e4 e6) e5
  have s4 : GenInvTNEq inc12 Prem12 (.mul e3 (.mul blk e7)) (.cast (by decide) (.mul blk (.mul e3 e7))) :=
    GenInvTNEq.mul_swap_left e3 blk e7
  -- 4. Group `(e2 * blk) * (e3 * e7)` and reassociate `e2 * ((e4 * e6) * e5)` → `(e2 * (e4 * e6)) * e5`
  have s5 : GenInvTNEq inc12 Prem12 (.mul e2 (.mul blk (.mul e3 e7)))
      (.cast (by decide) (.mul (.mul e2 blk) (.mul e3 e7))) := GenInvTNEq.mul_assoc_symm e2 blk (.mul e3 e7)
  have s5b : GenInvTNEq inc12 Prem12 (.mul e2 (.mul (.mul e4 e6) e5))
      (.cast (by decide) (.mul (.mul e2 (.mul e4 e6)) e5)) := GenInvTNEq.mul_assoc_symm e2 (.mul e4 e6) e5
  set mid := TNExpr.mul (.mul e2 (.mul e4 e6)) e5
  -- 5. Group `(e1 * mid) * (e3 * e7)` and swap `e0` past `e1 * mid`
  have s6 : GenInvTNEq inc12 Prem12 (.mul e1 (.mul mid (.mul e3 e7)))
      (.cast (by decide) (.mul (.mul e1 mid) (.mul e3 e7))) := GenInvTNEq.mul_assoc_symm e1 mid (.mul e3 e7)
  have s7 : GenInvTNEq inc12 Prem12 (.mul e0 (.mul (.mul e1 mid) (.mul e3 e7)))
      (.cast (by decide) (.mul (.mul e1 mid) (.mul e0 (.mul e3 e7)))) :=
    GenInvTNEq.mul_swap_left e0 (.mul e1 mid) (.mul e3 e7)
  have hall : GenInvTNEq inc12 Prem12
      (.mul e0 (.mul e1 (.mul e2 (.mul e3 (.mul e4 (.mul e5 (.mul e6 e7)))))))
      (.cast (by decide) (.mul (.mul e1 mid) (.mul e0 (.mul e3 e7)))) := by
    have p1 := ((GenInvTNEq.mul_congr (GenInvTNEq.refl e4) s1).trans (GenInvTNEq.mul_cast_right _ _ _)).trans
      ((GenInvTNEq.cast_congr _ (s2.trans ((GenInvTNEq.cast_congr _ s3).trans (GenInvTNEq.cast_cast _ _ _)))).trans
        (GenInvTNEq.cast_cast _ _ _))
    have p2 := ((GenInvTNEq.mul_congr (GenInvTNEq.refl e3) p1).trans (GenInvTNEq.mul_cast_right _ _ _)).trans
      ((GenInvTNEq.cast_congr _ s4).trans (GenInvTNEq.cast_cast _ _ _))
    have p3 := ((GenInvTNEq.mul_congr (GenInvTNEq.refl e2) p2).trans (GenInvTNEq.mul_cast_right _ _ _)).trans
      ((GenInvTNEq.cast_congr _ (s5.trans ((GenInvTNEq.cast_congr _
        ((GenInvTNEq.mul_congr s5b (GenInvTNEq.refl _)).trans (GenInvTNEq.mul_cast_left _ _ _))).trans
        (GenInvTNEq.cast_cast _ _ _)))).trans (GenInvTNEq.cast_cast _ _ _))
    have p4 := ((GenInvTNEq.mul_congr (GenInvTNEq.refl e1) p3).trans (GenInvTNEq.mul_cast_right _ _ _)).trans
      ((GenInvTNEq.cast_congr _ s6).trans (GenInvTNEq.cast_cast _ _ _))
    exact ((GenInvTNEq.mul_congr (GenInvTNEq.refl e0) p4).trans (GenInvTNEq.mul_cast_right _ _ _)).trans
      ((GenInvTNEq.cast_congr _ s7).trans (GenInvTNEq.cast_cast _ _ _))
  unfold l12State l12Prod
  exact (GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ ((GenInvTNEq.cast_congr _ hall).trans (GenInvTNEq.cast_cast _ _ _))).trans
    (GenInvTNEq.sumOut_cast _ _ _))).trans (GenInvTNEq.cast_cast _ _ _)

/-- **Step Rule 3 (`l12_step_P3_mid`):** SIMULTANEOUS Double-Generalized-Inverse Cross-Layer Swap on `P₃`!
Pulls `B₀.right, B₁, M, C₀.left, C₁` across **BOTH** `G_{B₀₁}` AND `G_{C₀₁}` simultaneously, swaps `P₃`, and pops back out! -/
private lemma l12_step_P3_mid (l m r : Bool) (e0 : TNExpr inc12 (inc12 0))
    (e3 : TNExpr inc12 (inc12 3)) (e7 : TNExpr inc12 (inc12 7)) :
    GenInvTNEq inc12 Prem12
      (l12State e0 (b0Op l m) (.factor 2 m) e3 (.factor 4 m) (c0Op m r) (.factor 6 m) e7)
      (l12State e0 (b0Op l (!m)) (.factor 2 (!m)) e3 (.factor 4 (!m)) (c0Op (!m) r) (.factor 6 (!m)) e7) := by
  have hlocal : GenInvTNEq inc12 Prem12
      (.sumOut {3, 4, 6, 7} (.mul (b0Op l m) (.mul (.mul (.factor 2 m) (.mul (.factor 4 m) (.factor 6 m))) (c0Op m r))))
      (.sumOut {3, 4, 6, 7} (.mul (b0Op l (!m)) (.mul (.mul (.factor 2 (!m)) (.mul (.factor 4 (!m)) (.factor 6 (!m)))) (c0Op (!m) r)))) := by
    have hpull : ∀ b : Bool,
        GenInvTNEq inc12 Prem12
          (.sumOut {3, 4, 6, 7} (.mul (b0Op l b) (.mul (.mul (.factor 2 b) (.mul (.factor 4 b) (.factor 6 b))) (c0Op b r))))
          (.cast (by decide)
            (.genInvContr (R := {6}) (C := {8}) (S₁ := ({0, 1, 5, 9} : Finset (Fin 10))) (S₂ := {8})
              (by decide) (by decide) (by decide) (by decide)
              (.cast (by decide)
                (.genInvContr (R := {0}) (C := {3}) (S₁ := {0}) (S₂ := ({1, 5, 8, 9} : Finset (Fin 10)))
                  (by decide) (by decide) (by decide) (by decide)
                  (fac1 l) (fac1 false)
                  (.cast (by decide) (.sumOut {3, 4, 6, 7}
                    (.mul (.factor 1 b) (.mul (.factor 2 b) (.mul (.factor 4 b) (.mul (.factor 5 b) (.factor 6 b)))))))))
              (fac5 false) (fac5 r))) := fun b => by
      set blk : TNExpr inc12 (inc12 2 ∪ (inc12 4 ∪ inc12 6)) := TNExpr.mul (.factor 2 b) (.mul (.factor 4 b) (.factor 6 b))
      -- Step A: pull `blk` into `c0Op` via `genInv_mul_left`
      have hA : GenInvTNEq inc12 Prem12 (.mul blk (c0Op b r))
          (.cast (by decide)
            (.genInvContr (R := {6}) (C := {8}) (S₁ := {1, 3, 4, 5, 6, 7, 9}) (S₂ := {8})
              (by decide) (by decide) (by decide) (by decide)
              (.cast (by decide) (.mul blk (.factor 5 b)))
              (fac5 false) (fac5 r))) := by
        unfold c0Op
        have hg := GenInvTNEq.genInv_mul_left (inc := inc12) (Prem := Prem12)
          (U := inc12 2 ∪ (inc12 4 ∪ inc12 6)) (S₁ := {6}) (S₂ := {8}) (R := {6}) (C := {8})
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          blk (fac5 b) (fac5 false) (fac5 r)
        have hstep := (GenInvTNEq.mul_cast_right (by decide : ({6} : Finset (Fin 10)) ∪ {8} = inc12 5) _ _).trans
          ((GenInvTNEq.cast_congr _ hg).trans (GenInvTNEq.cast_cast _ _ _))
        have hcastS1 := genInvContr_cast_S1 (S₁ := (inc12 2 ∪ (inc12 4 ∪ inc12 6)) ∪ {6})
          (S₁' := {1, 3, 4, 5, 6, 7, 9}) (S₂ := {8}) (R := {6}) (C := {8})
          (T := (inc12 2 ∪ (inc12 4 ∪ inc12 6)) ∪ inc12 5)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (.cast (Finset.union_assoc (inc12 2 ∪ (inc12 4 ∪ inc12 6)) {6} {8}).symm (.mul blk (fac5 b)))
          (fac5 false) (fac5 r)
        have hstrip : GenInvTNEq inc12 Prem12 (S := ({1, 3, 4, 5, 6, 7, 9} : Finset (Fin 10)) ∪ {8})
            (.cast (by decide) (.cast (Finset.union_assoc (inc12 2 ∪ (inc12 4 ∪ inc12 6)) {6} {8}).symm (.mul blk (fac5 b))))
            (.cast (by decide) (.mul blk (.factor 5 b))) := by
          unfold fac5
          exact (GenInvTNEq.cast_cast _ _ _).trans
            ((GenInvTNEq.cast_congr _ (GenInvTNEq.mul_cast_right _ _ _)).trans (GenInvTNEq.cast_cast _ _ _))
        exact (hstep.trans hcastS1).trans
          (GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _ hstrip (GenInvTNEq.refl _) (GenInvTNEq.refl _)))
      -- Step B: pull `b0Op l b` into `c0Op` via `genInv_mul_left`
      have hB : GenInvTNEq inc12 Prem12 (.mul (b0Op l b) (.mul blk (c0Op b r)))
          (.cast (by decide)
            (.genInvContr (R := {6}) (C := {8}) (S₁ := {0, 1, 3, 4, 5, 6, 7, 9}) (S₂ := {8})
              (by decide) (by decide) (by decide) (by decide)
              (.cast (by decide) (.mul (b0Op l b) (.mul blk (.factor 5 b))))
              (fac5 false) (fac5 r))) := by
        have hg := GenInvTNEq.genInv_mul_left (inc := inc12) (Prem := Prem12)
          (U := inc12 1) (S₁ := {1, 3, 4, 5, 6, 7, 9}) (S₂ := {8}) (R := {6}) (C := {8})
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (b0Op l b)
          (.cast (by decide : (inc12 2 ∪ (inc12 4 ∪ inc12 6)) ∪ inc12 5 = ({1, 3, 4, 5, 6, 7, 9} : Finset (Fin 10)) ∪ {8})
            (.mul blk (.factor 5 b)))
          (fac5 false) (fac5 r)
        have h1 := ((GenInvTNEq.mul_congr (GenInvTNEq.refl _) hA).trans (GenInvTNEq.mul_cast_right _ _ _)).trans
          ((GenInvTNEq.cast_congr _ hg).trans (GenInvTNEq.cast_cast _ _ _))
        have hcastS1 := genInvContr_cast_S1 (S₁ := inc12 1 ∪ {1, 3, 4, 5, 6, 7, 9})
          (S₁' := {0, 1, 3, 4, 5, 6, 7, 9}) (S₂ := {8}) (R := {6}) (C := {8})
          (T := inc12 1 ∪ ((inc12 2 ∪ (inc12 4 ∪ inc12 6)) ∪ inc12 5))
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (.cast (Finset.union_assoc (inc12 1) {1, 3, 4, 5, 6, 7, 9} {8}).symm
            (.mul (b0Op l b)
              (.cast (by decide : (inc12 2 ∪ (inc12 4 ∪ inc12 6)) ∪ inc12 5 = ({1, 3, 4, 5, 6, 7, 9} : Finset (Fin 10)) ∪ {8})
                (.mul blk (.factor 5 b)))))
          (fac5 false) (fac5 r)
        have hstrip : GenInvTNEq inc12 Prem12 (S := ({0, 1, 3, 4, 5, 6, 7, 9} : Finset (Fin 10)) ∪ {8})
            (.cast (by decide)
              (.cast (Finset.union_assoc (inc12 1) {1, 3, 4, 5, 6, 7, 9} {8}).symm
                (.mul (b0Op l b)
                  (.cast (by decide : (inc12 2 ∪ (inc12 4 ∪ inc12 6)) ∪ inc12 5 = ({1, 3, 4, 5, 6, 7, 9} : Finset (Fin 10)) ∪ {8})
                    (.mul blk (.factor 5 b))))))
            (.cast (by decide) (.mul (b0Op l b) (.mul blk (.factor 5 b)))) :=
          (GenInvTNEq.cast_cast _ _ _).trans
            ((GenInvTNEq.cast_congr _ (GenInvTNEq.mul_cast_right _ _ _)).trans (GenInvTNEq.cast_cast _ _ _))
        exact (h1.trans hcastS1).trans
          (GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _ hstrip (GenInvTNEq.refl _) (GenInvTNEq.refl _)))
      -- Step C: pull `sumOut {3, 4, 6, 7}` into `c0Op` via `genInv_sumOut_left`
      have hC : GenInvTNEq inc12 Prem12 (.sumOut {3, 4, 6, 7} (.mul (b0Op l b) (.mul blk (c0Op b r))))
          (.cast (by decide)
            (.genInvContr (R := {6}) (C := {8}) (S₁ := {0, 1, 5, 9}) (S₂ := {8})
              (by decide) (by decide) (by decide) (by decide)
              (.cast (by decide) (.sumOut {3, 4, 6, 7} (.mul (b0Op l b) (.mul blk (.factor 5 b)))))
              (fac5 false) (fac5 r))) := by
        have hs1 := (GenInvTNEq.sumOut_congr {3, 4, 6, 7} hB).trans (GenInvTNEq.sumOut_cast _ _ _)
        have hs2 := GenInvTNEq.genInv_sumOut_left (inc := inc12) (Prem := Prem12)
          (S₁ := {0, 1, 3, 4, 5, 6, 7, 9}) (S₂ := {8}) (R := {6}) (C := {8})
          (by decide) (by decide) (by decide) (by decide) {3, 4, 6, 7} (by decide) (by decide)
          (.cast (by decide : inc12 1 ∪ ((inc12 2 ∪ (inc12 4 ∪ inc12 6)) ∪ inc12 5) = ({0, 1, 3, 4, 5, 6, 7, 9} : Finset (Fin 10)) ∪ {8})
            (.mul (b0Op l b) (.mul blk (.factor 5 b))))
          (fac5 false) (fac5 r)
        have hstep := hs1.trans ((GenInvTNEq.cast_congr _ hs2).trans (GenInvTNEq.cast_cast _ _ _))
        have hcastS1 := genInvContr_cast_S1 (S₁ := ({0, 1, 3, 4, 5, 6, 7, 9} : Finset (Fin 10)) \ {3, 4, 6, 7})
          (S₁' := {0, 1, 5, 9}) (S₂ := {8}) (R := {6}) (C := {8})
          (T := (inc12 1 ∪ ((inc12 2 ∪ (inc12 4 ∪ inc12 6)) ∪ inc12 5)) \ {3, 4, 6, 7})
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (.cast (by decide : (({0, 1, 3, 4, 5, 6, 7, 9} : Finset (Fin 10)) ∪ {8}) \ {3, 4, 6, 7} =
              (({0, 1, 3, 4, 5, 6, 7, 9} : Finset (Fin 10)) \ {3, 4, 6, 7}) ∪ {8})
            (.sumOut {3, 4, 6, 7}
              (.cast (by decide : inc12 1 ∪ ((inc12 2 ∪ (inc12 4 ∪ inc12 6)) ∪ inc12 5) = ({0, 1, 3, 4, 5, 6, 7, 9} : Finset (Fin 10)) ∪ {8})
                (.mul (b0Op l b) (.mul blk (.factor 5 b))))))
          (fac5 false) (fac5 r)
        have hcastIn : GenInvTNEq inc12 Prem12 (S := ({0, 1, 5, 9} : Finset (Fin 10)) ∪ {8})
            (.cast (by decide)
              (.cast (by decide : (({0, 1, 3, 4, 5, 6, 7, 9} : Finset (Fin 10)) ∪ {8}) \ {3, 4, 6, 7} =
                  (({0, 1, 3, 4, 5, 6, 7, 9} : Finset (Fin 10)) \ {3, 4, 6, 7}) ∪ {8})
                (.sumOut {3, 4, 6, 7}
                  (.cast (by decide : inc12 1 ∪ ((inc12 2 ∪ (inc12 4 ∪ inc12 6)) ∪ inc12 5) = ({0, 1, 3, 4, 5, 6, 7, 9} : Finset (Fin 10)) ∪ {8})
                    (.mul (b0Op l b) (.mul blk (.factor 5 b)))))))
            (.cast (by decide) (.sumOut {3, 4, 6, 7} (.mul (b0Op l b) (.mul blk (.factor 5 b))))) :=
          (GenInvTNEq.cast_cast _ _ _).trans
            ((GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_cast _ _ _)).trans (GenInvTNEq.cast_cast _ _ _))
        exact (hstep.trans hcastS1).trans
          (GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _ hcastIn (GenInvTNEq.refl _) (GenInvTNEq.refl _)))
      -- Step D: reorder `blk * factor 5 b` → `e2 * (e4 * (factor 5 b * e6))`, then pull into `b0Op` via `genInv_mul_right` + `genInv_sumOut_right`!
      have hreord : GenInvTNEq inc12 Prem12 (.mul blk (.factor 5 b))
          (.cast (by decide) (.mul (.factor 2 b) (.mul (.factor 4 b) (.mul (.factor 5 b) (.factor 6 b))))) := by
        have r1 : GenInvTNEq inc12 Prem12 (.mul (.mul (.factor 4 b) (.factor 6 b)) (.factor 5 b))
            (.cast (by decide) (.mul (.factor 4 b) (.mul (.factor 6 b) (.factor 5 b)))) := GenInvTNEq.mul_assoc _ _ _
        have r2 : GenInvTNEq inc12 Prem12 (.mul (.factor 4 b) (.mul (.factor 6 b) (.factor 5 b)))
            (.cast (by decide) (.mul (.factor 4 b) (.mul (.factor 5 b) (.factor 6 b)))) :=
          (GenInvTNEq.mul_congr (GenInvTNEq.refl _) (GenInvTNEq.mul_comm _ _)).trans (GenInvTNEq.mul_cast_right _ _ _)
        have r3 := GenInvTNEq.mul_assoc (inc := inc12) (Prem := Prem12)
          (.factor 2 b) (.mul (.factor 4 b) (.factor 6 b)) (.factor 5 b)
        exact r3.trans ((GenInvTNEq.cast_congr _
          ((GenInvTNEq.mul_congr (GenInvTNEq.refl _) (r1.trans ((GenInvTNEq.cast_congr _ r2).trans (GenInvTNEq.cast_cast _ _ _)))).trans
            (GenInvTNEq.mul_cast_right _ _ _))).trans (GenInvTNEq.cast_cast _ _ _))
      have hD : GenInvTNEq inc12 Prem12
          (.sumOut {3, 4, 6, 7} (.mul (b0Op l b) (.mul blk (.factor 5 b))))
          (.cast (by decide)
            (.genInvContr (R := {0}) (C := {3}) (S₁ := {0}) (S₂ := {1, 5, 8, 9})
              (by decide) (by decide) (by decide) (by decide)
              (fac1 l) (fac1 false)
              (.cast (by decide) (.sumOut {3, 4, 6, 7}
                (.mul (.factor 1 b) (.mul (.factor 2 b) (.mul (.factor 4 b) (.mul (.factor 5 b) (.factor 6 b))))))))) := by
        set rhs : TNExpr inc12 (inc12 2 ∪ (inc12 4 ∪ (inc12 5 ∪ inc12 6))) :=
          TNExpr.mul (.factor 2 b) (.mul (.factor 4 b) (.mul (.factor 5 b) (.factor 6 b)))
        have hm0 : GenInvTNEq inc12 Prem12 (.mul (b0Op l b) (.mul blk (.factor 5 b)))
            (.cast (by decide) (.mul (b0Op l b) rhs)) :=
          (GenInvTNEq.mul_congr (GenInvTNEq.refl _) hreord).trans (GenInvTNEq.mul_cast_right _ _ _)
        have hm1 : GenInvTNEq inc12 Prem12 (.mul (b0Op l b) rhs)
            (.cast (by decide)
              (.genInvContr (R := {0}) (C := {3}) (S₁ := {0}) (S₂ := {1, 3, 4, 5, 6, 7, 8, 9})
                (by decide) (by decide) (by decide) (by decide)
                (fac1 l) (fac1 false)
                (.cast (by decide) (.mul (.factor 1 b) rhs)))) := by
          unfold b0Op
          have hg := GenInvTNEq.genInv_mul_right (inc := inc12) (Prem := Prem12)
            (S₁ := {0}) (S₂ := {3}) (V := inc12 2 ∪ (inc12 4 ∪ (inc12 5 ∪ inc12 6))) (R := {0}) (C := {3})
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (fac1 l) (fac1 false) (fac1 b) rhs
          have hstep := (GenInvTNEq.mul_cast_left (by decide : ({0} : Finset (Fin 10)) ∪ {3} = inc12 1) _ _).trans
            ((GenInvTNEq.cast_congr _ hg).trans (GenInvTNEq.cast_cast _ _ _))
          have hcastS2 := genInvContr_cast_S2 (S₁ := {0})
            (S₂ := ({3} : Finset (Fin 10)) ∪ (inc12 2 ∪ (inc12 4 ∪ (inc12 5 ∪ inc12 6))))
            (S₂' := {1, 3, 4, 5, 6, 7, 8, 9}) (R := {0}) (C := {3})
            (T := inc12 1 ∪ (inc12 2 ∪ (inc12 4 ∪ (inc12 5 ∪ inc12 6))))
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (fac1 l) (fac1 false)
            (.cast (Finset.union_assoc {0} {3} (inc12 2 ∪ (inc12 4 ∪ (inc12 5 ∪ inc12 6)))) (.mul (fac1 b) rhs))
          have hst : GenInvTNEq inc12 Prem12 (S := ({0} : Finset (Fin 10)) ∪ {1, 3, 4, 5, 6, 7, 8, 9})
              (.cast (by decide)
                (.cast (Finset.union_assoc {0} {3} (inc12 2 ∪ (inc12 4 ∪ (inc12 5 ∪ inc12 6)))) (.mul (fac1 b) rhs)))
              (.cast (by decide) (.mul (.factor 1 b) rhs)) := by
            unfold fac1
            exact (GenInvTNEq.cast_cast _ _ _).trans
              ((GenInvTNEq.cast_congr _ (GenInvTNEq.mul_cast_left _ _ _)).trans (GenInvTNEq.cast_cast _ _ _))
          exact (hstep.trans hcastS2).trans
            (GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _ (GenInvTNEq.refl _) (GenInvTNEq.refl _) hst))
        have hm := hm0.trans ((GenInvTNEq.cast_congr _ hm1).trans (GenInvTNEq.cast_cast _ _ _))
        have hs1 := (GenInvTNEq.sumOut_congr {3, 4, 6, 7} hm).trans (GenInvTNEq.sumOut_cast _ _ _)
        have hs2 := GenInvTNEq.genInv_sumOut_right (inc := inc12) (Prem := Prem12)
          (S₁ := {0}) (S₂ := {1, 3, 4, 5, 6, 7, 8, 9}) (R := {0}) (C := {3})
          (by decide) (by decide) (by decide) (by decide) {3, 4, 6, 7} (by decide) (by decide)
          (fac1 l) (fac1 false)
          (.cast (by decide : inc12 1 ∪ (inc12 2 ∪ (inc12 4 ∪ (inc12 5 ∪ inc12 6))) = ({0} : Finset (Fin 10)) ∪ {1, 3, 4, 5, 6, 7, 8, 9})
            (.mul (.factor 1 b) rhs))
        have hstep := hs1.trans ((GenInvTNEq.cast_congr _ hs2).trans (GenInvTNEq.cast_cast _ _ _))
        have hcastS2 := genInvContr_cast_S2 (S₁ := {0})
          (S₂ := ({1, 3, 4, 5, 6, 7, 8, 9} : Finset (Fin 10)) \ {3, 4, 6, 7}) (S₂' := {1, 5, 8, 9})
          (R := {0}) (C := {3})
          (T := (inc12 1 ∪ ((inc12 2 ∪ (inc12 4 ∪ inc12 6)) ∪ inc12 5)) \ {3, 4, 6, 7})
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (fac1 l) (fac1 false)
          (.cast (by decide : (({0} : Finset (Fin 10)) ∪ {1, 3, 4, 5, 6, 7, 8, 9}) \ {3, 4, 6, 7} =
              ({0} : Finset (Fin 10)) ∪ ({1, 3, 4, 5, 6, 7, 8, 9} \ {3, 4, 6, 7}))
            (.sumOut {3, 4, 6, 7}
              (.cast (by decide : inc12 1 ∪ (inc12 2 ∪ (inc12 4 ∪ (inc12 5 ∪ inc12 6))) = ({0} : Finset (Fin 10)) ∪ {1, 3, 4, 5, 6, 7, 8, 9})
                (.mul (.factor 1 b) rhs))))
        have hcastIn : GenInvTNEq inc12 Prem12 (S := ({0} : Finset (Fin 10)) ∪ {1, 5, 8, 9})
            (.cast (by decide)
              (.cast (by decide : (({0} : Finset (Fin 10)) ∪ {1, 3, 4, 5, 6, 7, 8, 9}) \ {3, 4, 6, 7} =
                  ({0} : Finset (Fin 10)) ∪ ({1, 3, 4, 5, 6, 7, 8, 9} \ {3, 4, 6, 7}))
                (.sumOut {3, 4, 6, 7}
                  (.cast (by decide : inc12 1 ∪ (inc12 2 ∪ (inc12 4 ∪ (inc12 5 ∪ inc12 6))) = ({0} : Finset (Fin 10)) ∪ {1, 3, 4, 5, 6, 7, 8, 9})
                    (.mul (.factor 1 b) rhs)))))
            (.cast (by decide) (.sumOut {3, 4, 6, 7} (.mul (.factor 1 b) rhs))) :=
          (GenInvTNEq.cast_cast _ _ _).trans
            ((GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_cast _ _ _)).trans (GenInvTNEq.cast_cast _ _ _))
        exact (hstep.trans hcastS2).trans
          (GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _ (GenInvTNEq.refl _) (GenInvTNEq.refl _) hcastIn))
      exact hC.trans (GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _
        ((GenInvTNEq.cast_congr _ hD).trans (GenInvTNEq.cast_cast _ _ _)) (GenInvTNEq.refl _) (GenInvTNEq.refl _)))
    exact (hpull m).trans
      ((GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _
        (GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _ (GenInvTNEq.refl _) (GenInvTNEq.refl _)
          (GenInvTNEq.cast_congr _ (l12_swap_P3 m))))
        (GenInvTNEq.refl _) (GenInvTNEq.refl _))).trans (hpull (!m)).symm)
  exact (l12_group_P3 e0 _ _ e3 _ _ _ e7).trans
    ((sumOut_univ_local_left (by decide) {3, 4, 6, 7} (by decide) _ hlocal).trans
      (l12_group_P3 e0 _ _ e3 _ _ _ e7).symm)

/-- **HEADLINE THEOREM 6 — Pure 3-Axiom Syntactic `GenInvTNEq` Derivation of the Level-12
3-Anchor, 2-Layer Double-Generalized-Inverse Cascade (`l12_3anchor_genInvTNEq`):**
Derives `fullExpr inc12 false ≈ fullExpr inc12 true` in **10 explicit steps** directly inside the
pure 3-axiom equational calculus `GenInvTNEq` (using **TWO simultaneous cross-model generalized
inverses** `B₀₂ G_{B₀₁} B₀₂` on Layer 1 AND `C₀₂ G_{C₀₁} C₀₂` on Layer 2, ZERO `ofSignedAlg`!)! -/
theorem l12_3anchor_genInvTNEq :
    GenInvTNEq inc12 Prem12 (fullExpr inc12 false) (fullExpr inc12 true) := by
  -- Step 0: unfold `fullExpr inc12 false` into `l12State (0, 0, 0, 0, 0, 0, 0, 0)`
  have s0 := fullExpr_eq_l12State false
  -- Step 1: expand BOTH `B₀₁ = B₀₁ G_{B₀₁} B₀₁` and `C₀₁ = C₀₁ G_{C₀₁} C₀₁` (`genInv_self⁻¹`)
  have s1 := l12State_congr (GenInvTNEq.refl (.factor 0 false)) b0Op_self.symm
    (GenInvTNEq.refl (.factor 2 false)) (GenInvTNEq.refl (.factor 3 false))
    (GenInvTNEq.refl (.factor 4 false)) c0Op_self.symm
    (GenInvTNEq.refl (.factor 6 false)) (GenInvTNEq.refl (.factor 7 false))
  -- Step 2: `P₂` (`0 → 1`) across BOTH `G_{B₀₁}` and `G_{C₀₁}` → `(0, (0,1), 0, 0, 1, (1,0), 0, 0)`
  have s2 := l12_step_P2_mid false false false (.factor 0 false) (.factor 2 false) (.factor 3 false) (.factor 6 false) (.factor 7 false)
  -- Step 3: `P₁` (`0 → 1`) on left of `G_{B₀₁}` → `(1, (1,1), 1, 0, 1, (1,0), 0, 0)`
  have s3 := l12_step_P1_left false true (.factor 3 false) (.factor 4 true) (c0Op true false) (.factor 6 false) (.factor 7 false)
  -- Step 4: `P₅` (`0 → 1`) on right of `G_{C₀₁}` → `(1, (1,1), 1, 0, 1, (1,1), 1, 1)` (BOTH `B₀₂ G B₀₂` & `C₀₂ G C₀₂` ACTIVE!)
  have s4 := l12_step_P5_right true false (.factor 0 true) (b0Op true true) (.factor 2 true) (.factor 3 false) (.factor 4 true)
  -- Step 5: `P₃⁻¹` (`1 → 0`) across BOTH `G_{B₀₁}` and `G_{C₀₁}` → `(1, (1,0), 0, 0, 0, (0,1), 0, 1)`
  have s5 := l12_step_P3_mid true true true (.factor 0 true) (.factor 3 false) (.factor 7 true)
  -- Step 6: `P₄` (`0 → 1`) → `(1, (1,0), 1, 1, 1, (0,1), 1, 1)`
  have s6 := l12_step_P4 false (.factor 0 true) (b0Op true false) (c0Op false true) (.factor 7 true)
  -- Step 7: `P₁⁻¹` (`1 → 0`) on left of `G_{B₀₁}` → `(0, (0,0), 0, 1, 1, (0,1), 1, 1)`
  have s7 := l12_step_P1_left true false (.factor 3 true) (.factor 4 true) (c0Op false true) (.factor 6 true) (.factor 7 true)
  -- Step 8: `P₅⁻¹` (`1 → 0`) on right of `G_{C₀₁}` → `(0, (0,0), 0, 1, 1, (0,0), 0, 0)`
  have s8 := l12_step_P5_right false true (.factor 0 false) (b0Op false false) (.factor 2 false) (.factor 3 true) (.factor 4 true)
  -- Step 9: collapse BOTH `B₀₁ G_{B₀₁} B₀₁ = B₀₁` and `C₀₁ G_{C₀₁} C₀₁ = C₀₁` (`genInv_self`)
  have s9 := l12State_congr (GenInvTNEq.refl (.factor 0 false)) b0Op_self
    (GenInvTNEq.refl (.factor 2 false)) (GenInvTNEq.refl (.factor 3 true))
    (GenInvTNEq.refl (.factor 4 true)) c0Op_self
    (GenInvTNEq.refl (.factor 6 false)) (GenInvTNEq.refl (.factor 7 false))
  -- Step 10a: `P₁` (`0 → 1`) → `(1, 1, 1, 1, 1, 0, 0, 0)`
  have s10a := l12_step_P1_plain false (.factor 3 true) (.factor 4 true) (.factor 5 false) (.factor 6 false) (.factor 7 false)
  -- Step 10b: `P₅` (`0 → 1`) → `(1, 1, 1, 1, 1, 1, 1, 1)` = `fullExpr inc12 true`!
  have s10b := l12_step_P5_plain false (.factor 0 true) (.factor 1 true) (.factor 2 true) (.factor 3 true) (.factor 4 true)
  have sEnd := (fullExpr_eq_l12State true).symm
  exact s0.trans (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans (s10a.trans (s10b.trans sEnd)))))))))))

/-! #### Concrete 11-Node Level-12 ADMG Witnesses (`G11_L12_3Anchor` & Confounded `G11_L12_3Anchor_conf`) -/

private def l12Dir (u v : Fin 11) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
  (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 5) ∨
  (u = 3 ∧ v = 6) ∨ (u = 4 ∧ v = 6) ∨ (u = 5 ∧ v = 6) ∨
  (u = 3 ∧ v = 7) ∨ (u = 4 ∧ v = 7) ∨ (u = 5 ∧ v = 7) ∨ (u = 6 ∧ v = 7) ∨
  (u = 6 ∧ v = 8) ∨ (u = 7 ∧ v = 9) ∨
  (u = 8 ∧ v = 10) ∨ (u = 9 ∧ v = 10)

private instance : DecidableRel l12Dir := fun _ _ => by unfold l12Dir; infer_instance

private lemma l12Dir_acyclic : ∀ v : Fin 11, ¬ Relation.TransGen l12Dir v v := by
  have hlt : ∀ u v : Fin 11, l12Dir u v → u.val < v.val := by
    intro u v h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have htr : ∀ u v : Fin 11, Relation.TransGen l12Dir u v → u.val < v.val := by
    intro u v hp; induction hp with
    | single h => exact hlt _ _ h
    | tail _ h ih => exact lt_trans ih (hlt _ _ h)
  intro v hv; exact lt_irrefl _ (htr v v hv)

/-- **11-Node Purely Markovian Level-12 Witness `G11_L12_3Anchor`** (`U = Empty`, ZERO confounders!):
- Anchor `K = {0, 1, 2}`, Layer-1 wires `B₀..B₂ = {3, 4, 5}`, Middle Anchor `M = {6, 7}`,
  Layer-2 wires `C₀, C₁ = {8, 9}`, Sink Anchor `E = {10}`. -/
def G11_L12_3Anchor : SemiMarkovianGraph (Fin 11) Empty where
  dir := l12Dir
  decDir := inferInstance
  acyclic := l12Dir_acyclic
  uChild₁ u := u.elim
  uChild₂ u := u.elim
  uChild_ne u := u.elim

/-- **11-Node Confounded Semi-Markovian ADMG Level-12 Witness `G11_L12_3Anchor_conf`** (`U = Fin 4`):
- Bidirected clique `0 ↔ 1`, `1 ↔ 2`, `0 ↔ 2` inside Anchor `K`,
- PLUS bidirected confounder `6 ↔ 7` inside Middle Anchor `M`! -/
def G11_L12_3Anchor_conf : SemiMarkovianGraph (Fin 11) (Fin 4) where
  dir := l12Dir
  decDir := inferInstance
  acyclic := l12Dir_acyclic
  uChild₁ u := match u with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 6
  uChild₂ u := match u with | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 7
  uChild_ne u := by fin_cases u <;> decide

/-- The **5 partial-scope premises `𝒟12`** on `Fin 11`:
1. `P₁`: `X = {2, 3, 4}`, `Y = {5, 6, 7, 8, 9, 10}` (`K B₀ B₁`, sums `0, 1`)
2. `P₂`: `X = {7, 8}`, `Y = {0, 1, 2, 4, 5, 9, 10}` (`B₀ M C₀`, sums `3, 6`)
3. `P₃`: `X = {8, 9}`, `Y = {0, 1, 2, 5, 10}` (`B₀ B₁ M C₀ C₁`, sums `3, 4, 6, 7`)
4. `P₄`: `X = {6, 9}`, `Y = {0, 1, 2, 3, 8, 10}` (`B₁ B₂ M C₁`, sums `4, 5, 7`)
5. `P₅`: `X = {10}`, `Y = {0, 1, 2, 3, 4, 5, 6, 7}` (`C₀ C₁ E`, sums `8, 9`). -/
def 𝒟12 : Finset (Finset (Fin 11) × Finset (Fin 11)) :=
  {({2, 3, 4}, {5, 6, 7, 8, 9, 10}),
   ({7, 8}, {0, 1, 2, 4, 5, 9, 10}),
   ({8, 9}, {0, 1, 2, 5, 10}),
   ({6, 9}, {0, 1, 2, 3, 8, 10}),
   ({10}, {0, 1, 2, 3, 4, 5, 6, 7})}

private def F12 : Fin 8 → Finset (Fin 11)
  | 0 => {0, 1, 2}
  | 1 => {3}
  | 2 => {4}
  | 3 => {5}
  | 4 => {6, 7}
  | 5 => {8}
  | 6 => {9}
  | 7 => {10}

private def I12 : Fin 10 → Finset (Fin 11) := fun l => {⟨l.val, by omega⟩}

private lemma l12_general_identifies {U : Type} [Fintype U] [DecidableEq U]
    (G : SemiMarkovianGraph (Fin 11) U)
    (hdir : G.dir = l12Dir)
    (hlat : ∀ e₁ e₂ : Fin 8, e₁ ≠ e₂ → NoCrossLatent G (F12 e₁) (F12 e₂)) :
    GeneralTNGenInvIdentifies G 𝒟12 {10} ∅ := by
  unfold GeneralTNGenInvIdentifies
  have hP : (Finset.univ \ (∅ : Finset (Fin 11))) = Finset.univ := by decide
  rw [hP]
  refine .tnHyperGenInv F12 I12 inc12 Prem12 (by decide) (by decide)
    (fun e₁ e₂ hne => by fin_cases e₁ <;> fin_cases e₂ <;> first | exact absurd rfl hne | decide)
    hlat (by decide)
    (fun l₁ l₂ hne => by fin_cases l₁ <;> fin_cases l₂ <;> first | exact absurd rfl hne | decide)
    (by decide) ?_ ?_ ?_ (.ofEq l12_3anchor_genInvTNEq)
  · intro e v hv
    have hpa : paSet G (F12 e) = Finset.univ.filter (fun p => ∃ u ∈ F12 e, l12Dir p u) := by
      ext p; simp [paSet, hdir]
    rw [hpa] at hv
    have hdec : ∀ (e : Fin 8) (v : Fin 11),
        v ∈ (F12 e ∪ Finset.univ.filter (fun p => ∃ u ∈ F12 e, l12Dir p u)) ∩ (Finset.univ \ {10}) →
        v ∈ (inc12 e).biUnion I12 := by decide
    exact hdec e v hv
  · intro p hp
    simp only [Prem12, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro p hp
    simp only [Prem12, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · dsimp only
      have h1 : ({0, 1, 2} : Finset (Fin 8)).biUnion F12 = Finset.univ \ {5, 6, 7, 8, 9, 10} := by decide
      have h2 : ({0, 1, 2} : Finset (Fin 8)).biUnion F12 \
          ((({0, 1, 2} : Finset (Fin 8)).biUnion inc12) \ {2, 3, 4}).biUnion I12 = {2, 3, 4} := by decide
      rw [h2, h1]; exact .input (p := ({2, 3, 4}, {5, 6, 7, 8, 9, 10})) (by decide) (by decide)
    · dsimp only
      have h1 : ({1, 4, 5} : Finset (Fin 8)).biUnion F12 = Finset.univ \ {0, 1, 2, 4, 5, 9, 10} := by decide
      have h2 : ({1, 4, 5} : Finset (Fin 8)).biUnion F12 \
          ((({1, 4, 5} : Finset (Fin 8)).biUnion inc12) \ {0, 4, 5, 7, 8}).biUnion I12 = {7, 8} := by decide
      rw [h2, h1]; exact .input (p := ({7, 8}, {0, 1, 2, 4, 5, 9, 10})) (by decide) (by decide)
    · dsimp only
      have h1 : ({1, 2, 4, 5, 6} : Finset (Fin 8)).biUnion F12 = Finset.univ \ {0, 1, 2, 5, 10} := by decide
      have h2 : ({1, 2, 4, 5, 6} : Finset (Fin 8)).biUnion F12 \
          ((({1, 2, 4, 5, 6} : Finset (Fin 8)).biUnion inc12) \ {0, 1, 5, 8, 9}).biUnion I12 = {8, 9} := by decide
      rw [h2, h1]; exact .input (p := ({8, 9}, {0, 1, 2, 5, 10})) (by decide) (by decide)
    · dsimp only
      have h1 : ({2, 3, 4, 6} : Finset (Fin 8)).biUnion F12 = Finset.univ \ {0, 1, 2, 3, 8, 10} := by decide
      have h2 : ({2, 3, 4, 6} : Finset (Fin 8)).biUnion F12 \
          ((({2, 3, 4, 6} : Finset (Fin 8)).biUnion inc12) \ {1, 2, 3, 6, 9}).biUnion I12 = {6, 9} := by decide
      rw [h2, h1]; exact .input (p := ({6, 9}, {0, 1, 2, 3, 8, 10})) (by decide) (by decide)
    · dsimp only
      have h1 : ({5, 6, 7} : Finset (Fin 8)).biUnion F12 = Finset.univ \ {0, 1, 2, 3, 4, 5, 6, 7} := by decide
      have h2 : ({5, 6, 7} : Finset (Fin 8)).biUnion F12 \
          ((({5, 6, 7} : Finset (Fin 8)).biUnion inc12) \ {6, 7}).biUnion I12 = {10} := by decide
      rw [h2, h1]; exact .input (p := ({10}, {0, 1, 2, 3, 4, 5, 6, 7})) (by decide) (by decide)

/-- **HEADLINE THEOREM 7A — Purely Markovian 11-Node Level-12 Witness Identified Inside `GeneralTNGenInv`!** -/
theorem g11_l12_3anchor_GeneralTNGenInvIdentifies :
    GeneralTNGenInvIdentifies G11_L12_3Anchor 𝒟12 {10} ∅ :=
  l12_general_identifies G11_L12_3Anchor rfl (fun _ _ _ u => u.elim)

/-- **HEADLINE THEOREM 7B — Unconditional All-Finite-Domain `PGIdentifiable` on `G11_L12_3Anchor`!** -/
theorem g11_l12_3anchor_PGIdentifiable :
    PGIdentifiable G11_L12_3Anchor 𝒟12 {10} ∅ :=
  g11_l12_3anchor_GeneralTNGenInvIdentifies.sound

/-- **HEADLINE THEOREM 7C — Confounded Semi-Markovian ADMG 11-Node Level-12 Witness Identified Inside `GeneralTNGenInv`!** -/
theorem g11_l12_3anchor_conf_GeneralTNGenInvIdentifies :
    GeneralTNGenInvIdentifies G11_L12_3Anchor_conf 𝒟12 {10} ∅ := by
  refine l12_general_identifies G11_L12_3Anchor_conf rfl ?_
  intro e₁ e₂ hne u ⟨⟨v₁, hv₁, hu₁⟩, ⟨v₂, hv₂, hu₂⟩⟩
  fin_cases u <;> (
    dsimp only [SemiMarkovianGraph.uHasChild, G11_L12_3Anchor_conf] at hu₁ hu₂
    rcases hu₁ with h1 | h1 <;> rcases hu₂ with h2 | h2 <;>
    subst h1 <;> subst h2 <;> revert e₁ e₂ hne hv₁ hv₂ <;> decide)

/-- **HEADLINE THEOREM 7D — Unconditional All-Finite-Domain `PGIdentifiable` on Confounded `G11_L12_3Anchor_conf`!** -/
theorem g11_l12_3anchor_conf_PGIdentifiable :
    PGIdentifiable G11_L12_3Anchor_conf 𝒟12 {10} ∅ :=
  g11_l12_3anchor_conf_GeneralTNGenInvIdentifies.sound

end Level12Witness

end TCGeneralTNGenInv
end Causality
