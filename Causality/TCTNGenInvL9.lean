import Causality.TCTNGenInvL8
import Mathlib.Data.ZMod.Basic

/-!
# Dynamic-Partition Block Operator-Swap (`TNGenInvL9`) & Strict 9-Level Separation (`TNGenInvL8 ⊊ TNGenInvL9`)

This module introduces **Level 9** of the all-finite-domains partial-scope causal identifiability
hierarchy: **Dynamic-Partition Block Operator-Swap (`DynBlockOpSwap`)**, which strictly generalizes
Level-8 static disjoint-block `BlockOpSwap` (`Causality.TCTNGenInvL8`) by allowing generalized-inverse
block projectors `P_S = G₁_S B₁_S` and `Q_S = G₂_S B₂_S` (and their factor-swap images `L_S, R_S`)
to be **dynamically formed on any currently free block `S ∈ ℱ`, carried across `swapK`, and then
dissolved back into individual free wires** so subsequent rounds can split or re-group wires across
**overlapping** premise blocks!

## Main Results
1. **Dynamic-Partition Tensor Operator-Swap (`DynBlockOpSwapStep`, `tensorDynBlockOpSwap_eq`):**
   Pure multilinear tensor identity (zero rank, positivity, or stochasticity assumptions) generalizing
   `tensorBlockOpSwap_eq` via an active list of pairwise-disjoint block operators with `swapAdj`,
   `swapK12`/`swapK21`, `swapSet`, `insProj1`/`remProj1`, `insProj2`/`remProj2`,
   `swapP1L`/`swapLP1`, and `swapQ2R`/`swapRQ2`.
2. **Semi-Markovian ADMG Lifting (`admgDynBlockOpSwap_PGIdentifiable`) & Grand Unified Level-9
   Calculus (`TNGenInvL9Derivable`, `TNGenInvL9Derivable.sound`, `TNGenInvL8Derivable.toTNGenInvL9`):**
   Lifts `tensorDynBlockOpSwap_eq` to arbitrary finite semi-Markovian ADMGs and embeds all of
   `TNGenInvL8` (Levels 1–8) into `TNGenInvL9`.
3. **Minimal 8-Node Level-9 Witnesses (`diamond6_L9`, confounded `G8_Dia6_L9_conf`):**
   On `diamondGraph 6` (`n = 8` vertices!) with the 8-premise hypergraph
   `F6_L9 = {{0,3}, {4}, {1,2}, {1,5}, {0,1,3}, {0,2,5}, {1,3,5}, univ}`:
   - `diamond6_L9_TNGenInvL9Identifies`, `diamond6_L9_PGIdentifiable` (28-step dynamic re-grouping
     path that forms `{0,3}` as a 2-block `P_{03} → L_{03}`, carries it across `swapK`, dissolves
     `{0,3}` back into free wires `0` and `3`, and splits them apart via `{0,2,5}` and `{1,3,5}`!),
   - `diamond6_L9_conf_TNGenInvL9Identifies`, `diamond6_L9_conf_PGIdentifiable` (8-node confounded
     semi-Markovian ADMG with `vA 6 ↔ vE 6`).
4. **Formal 9th Strict Separation (`TNGenInvL8 ⊊ TNGenInvL9`):**
   Proves `TNGenInvL8Derivable_preserves_Inv9` across **all 14 constructors** of `TNGenInvL8Derivable`
   (including `tnBlockOpSwap`, blocked on all static partitions via our universal `ZMod d` weight
   obstruction `not_blockOpSwap_of_zmod_weight` for all 15 merged pairs + 1,280-state collapsed
   automaton for the discrete partition!), yielding `diamond6_L9_not_TNGenInvL8Identifies`,
   `tngeninvL8_incomplete_general`, and `tngeninvL9_strictly_stronger_than_tngeninvL8`.
-/

open scoped BigOperators Classical Matrix

namespace Causality
namespace TCTNGenInvL9

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness TCPlus
open TCSwapProj TCFactorSwapProj TCMultiSplitSwap TCCyclicLRProj TCDiamondFrontier
open TCCyclic5Separation TCGroupGaugeObstruction TCFourierObstruction TCTNGenInv TCTNGenInvL8

set_option linter.unusedSectionVars false

/-! ### Part 1: Dynamic-Partition Block Operator-Swap (`DynBlockOpSwapStep`) -/

section DynBlockOpSwap

/-- State of a dynamic-partition block operator-swap derivation on index type `K`.
`active` is a list of currently active pairwise-disjoint block operators `(S, kind)`. -/
structure DynBlockOpState (K : Type) where
  sK : Bool
  sW : Bool
  mask : K → Bool
  active : List (Finset K × BlockOpKind)

/-- Every active block in `l` is disjoint from `S`. -/
def ActiveDisjointFrom {K : Type} (S : Finset K) (l : List (Finset K × BlockOpKind)) : Prop :=
  ∀ p ∈ l, Disjoint S p.1

/-- Single-step relation of the dynamic-partition block operator-swap calculus. -/
inductive DynBlockOpSwapStep {K : Type} [Fintype K] [DecidableEq K]
    (ℱ : Finset (Finset K)) : DynBlockOpState K → DynBlockOpState K → Prop where
  | swapK12 (sW : Bool) (act : List (Finset K × BlockOpKind)) :
      DynBlockOpSwapStep ℱ ⟨false, sW, fun _ => false, act⟩ ⟨true, sW, fun _ => true, act⟩
  | swapK21 (sW : Bool) (act : List (Finset K × BlockOpKind)) :
      DynBlockOpSwapStep ℱ ⟨true, sW, fun _ => true, act⟩ ⟨false, sW, fun _ => false, act⟩
  | swapAdj (sK sW : Bool) (mask : K → Bool)
      (pre : List (Finset K × BlockOpKind))
      (S T : Finset K) (k₁ k₂ : BlockOpKind) (rest : List (Finset K × BlockOpKind))
      (hdisj : Disjoint S T) :
      DynBlockOpSwapStep ℱ ⟨sK, sW, mask, pre ++ (S, k₁) :: (T, k₂) :: rest⟩
        ⟨sK, sW, mask, pre ++ (T, k₂) :: (S, k₁) :: rest⟩
  | swapSet (sK sW : Bool) (mask : K → Bool) (act : List (Finset K × BlockOpKind))
      (S : Finset K) (hS : S ∈ ℱ) (hdisj : ActiveDisjointFrom S act)
      (hmask : ∀ i ∈ S, mask i = sW) :
      DynBlockOpSwapStep ℱ ⟨sK, sW, mask, act⟩
        ⟨sK, !sW, fun i => if i ∈ S then !sW else mask i, act⟩
  | insProj1 (sK sW : Bool) (mask : K → Bool) (act : List (Finset K × BlockOpKind))
      (S : Finset K) (hdisj : ActiveDisjointFrom S act)
      (hmask : ∀ i ∈ S, mask i = false) :
      DynBlockOpSwapStep ℱ ⟨sK, sW, mask, act⟩ ⟨sK, sW, mask, (S, .proj1) :: act⟩
  | remProj1 (sK sW : Bool) (mask : K → Bool) (act : List (Finset K × BlockOpKind))
      (S : Finset K) (hdisj : ActiveDisjointFrom S act)
      (hmask : ∀ i ∈ S, mask i = false) :
      DynBlockOpSwapStep ℱ ⟨sK, sW, mask, (S, .proj1) :: act⟩ ⟨sK, sW, mask, act⟩
  | insProj2 (sK sW : Bool) (mask : K → Bool) (act : List (Finset K × BlockOpKind))
      (S : Finset K) (hdisj : ActiveDisjointFrom S act)
      (hmask : ∀ i ∈ S, mask i = true) :
      DynBlockOpSwapStep ℱ ⟨sK, sW, mask, act⟩ ⟨sK, sW, mask, (S, .proj2) :: act⟩
  | remProj2 (sK sW : Bool) (mask : K → Bool) (act : List (Finset K × BlockOpKind))
      (S : Finset K) (hdisj : ActiveDisjointFrom S act)
      (hmask : ∀ i ∈ S, mask i = true) :
      DynBlockOpSwapStep ℱ ⟨sK, sW, mask, (S, .proj2) :: act⟩ ⟨sK, sW, mask, act⟩
  | swapP1L (sK : Bool) (mask : K → Bool) (act : List (Finset K × BlockOpKind))
      (S : Finset K) (hS : S ∈ ℱ) (hdisj : ActiveDisjointFrom S act) :
      DynBlockOpSwapStep ℱ ⟨sK, false, mask, (S, .proj1) :: act⟩
        ⟨sK, true, mask, (S, .leftFact) :: act⟩
  | swapLP1 (sK : Bool) (mask : K → Bool) (act : List (Finset K × BlockOpKind))
      (S : Finset K) (hS : S ∈ ℱ) (hdisj : ActiveDisjointFrom S act) :
      DynBlockOpSwapStep ℱ ⟨sK, true, mask, (S, .leftFact) :: act⟩
        ⟨sK, false, mask, (S, .proj1) :: act⟩
  | swapQ2R (sK : Bool) (mask : K → Bool) (act : List (Finset K × BlockOpKind))
      (S : Finset K) (hS : S ∈ ℱ) (hdisj : ActiveDisjointFrom S act) :
      DynBlockOpSwapStep ℱ ⟨sK, true, mask, (S, .proj2) :: act⟩
        ⟨sK, false, mask, (S, .rightFact) :: act⟩
  | swapRQ2 (sK : Bool) (mask : K → Bool) (act : List (Finset K × BlockOpKind))
      (S : Finset K) (hS : S ∈ ℱ) (hdisj : ActiveDisjointFrom S act) :
      DynBlockOpSwapStep ℱ ⟨sK, false, mask, (S, .rightFact) :: act⟩
        ⟨sK, true, mask, (S, .proj2) :: act⟩

section DynEval

variable {K : Type} [Fintype K] [DecidableEq K]
variable {I_A : Type} [Fintype I_A] [DecidableEq I_A]
variable {I : K → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

/-- Khatri–Rao block matrix `B_S(a, x) = ∏_{i ∈ S} B_i(a, x_i)` on subset `S ⊆ K`. -/
def blockMatS (B : ∀ i : K, I_A → I i → ℝ) (S : Finset K)
    (a : I_A) (x : ∀ i : S, I i) : ℝ :=
  ∏ i : S, B i.val a (x i)

/-- Patch coordinates in `S` of a full assignment `b` with `y : ∀ i : S, I i`. -/
def patchS (S : Finset K) (y : ∀ i : S, I i) (b : ∀ i : K, I i) : ∀ i : K, I i :=
  fun j => if hj : j ∈ S then y ⟨j, hj⟩ else b j

/-- Matrix of `BlockOpKind` acting on the joint wire space `∀ i : S, I i`. -/
def dynOpMat (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    (kind : BlockOpKind) (S : Finset K) (x y : ∀ i : S, I i) : ℝ :=
  match kind with
  | .free      => if x = y then 1 else 0
  | .proj1     => ∑ a : I_A, G₁ S x a * blockMatS B₁ S a y
  | .proj2     => ∑ a : I_A, G₂ S x a * blockMatS B₂ S a y
  | .leftFact  => ∑ a : I_A, G₁ S x a * blockMatS B₂ S a y
  | .rightFact => ∑ a : I_A, G₂ S x a * blockMatS B₁ S a y

/-- Apply a single block operator `(S, kind)` to a tensor `W`. -/
def applyOneBlockOp (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    (S : Finset K) (kind : BlockOpKind) (W : (∀ i : K, I i) → ℝ)
    (b : ∀ i : K, I i) : ℝ :=
  ∑ y : (∀ i : S, I i),
    dynOpMat B₁ B₂ G₁ G₂ kind S (fun i => b i.val) y * W (patchS S y b)

/-- Apply a list of block operators sequentially to a tensor `W`. -/
def applyDynOps (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ) :
    List (Finset K × BlockOpKind) → ((∀ i : K, I i) → ℝ) → ((∀ i : K, I i) → ℝ)
  | [], W => W
  | (S, kind) :: rest, W =>
      applyOneBlockOp B₁ B₂ G₁ G₂ S kind (applyDynOps B₁ B₂ G₁ G₂ rest W)

/-- Scalar contraction value of a `DynBlockOpState`. -/
def evalDynBlockOpState (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    (W₁ W₂ : (∀ i : K, I i) → ℝ) (st : DynBlockOpState K) : ℝ :=
  ∑ a : I_A, (if st.sK then p₂ a else p₁ a) *
    ∑ b : (∀ i : K, I i),
      (∏ i : K, (if st.mask i then B₂ i else B₁ i) a (b i)) *
      applyDynOps B₁ B₂ G₁ G₂ st.active (if st.sW then W₂ else W₁) b

private lemma patchS_comm {S T : Finset K} (hdisj : Disjoint S T)
    (yS : ∀ i : S, I i) (yT : ∀ i : T, I i) (b : ∀ i : K, I i) :
    patchS T yT (patchS S yS b) = patchS S yS (patchS T yT b) := by
  funext j
  unfold patchS
  by_cases hjS : j ∈ S
  · have hjT : j ∉ T := Finset.disjoint_left.mp hdisj hjS
    simp [hjS, hjT]
  · by_cases hjT : j ∈ T <;> simp [hjS, hjT]

private lemma restrict_patchS_disj {S T : Finset K} (hdisj : Disjoint S T)
    (yS : ∀ i : S, I i) (b : ∀ i : K, I i) :
    (fun i : T => patchS S yS b i.val) = (fun i : T => b i.val) := by
  funext i
  have hi : i.val ∉ S := Finset.disjoint_right.mp hdisj i.2
  simp [patchS, hi]

private lemma applyOneBlockOp_comm (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    {S T : Finset K} (hdisj : Disjoint S T) (k₁ k₂ : BlockOpKind)
    (W : (∀ i : K, I i) → ℝ) (b : ∀ i : K, I i) :
    applyOneBlockOp B₁ B₂ G₁ G₂ S k₁ (applyOneBlockOp B₁ B₂ G₁ G₂ T k₂ W) b =
    applyOneBlockOp B₁ B₂ G₁ G₂ T k₂ (applyOneBlockOp B₁ B₂ G₁ G₂ S k₁ W) b := by
  unfold applyOneBlockOp
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro yT _
  apply Finset.sum_congr rfl; intro yS _
  rw [restrict_patchS_disj hdisj yS b, restrict_patchS_disj hdisj.symm yT b,
      patchS_comm hdisj yS yT b]
  ring

/-- Splitting a sum over `b : ∀ i : K, I i` into `(bS : ∀ i : S, I i)` and
`(bR : ∀ i : (Finset.univ \ S), I i)`. -/
private def splitEquivS (S : Finset K) :
    (∀ i : K, I i) ≃ (∀ i : S, I i) × (∀ i : (Finset.univ \ S : Finset K), I i) where
  toFun b := (fun i => b i.val, fun i => b i.val)
  invFun p j :=
    if hj : j ∈ S then p.1 ⟨j, hj⟩
    else p.2 ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
  left_inv b := by
    funext j; by_cases hj : j ∈ S <;> simp [hj]
  right_inv p := by
    ext i
    · simp [i.2]
    · have hi : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2
      simp [hi]

private lemma sum_splitS (S : Finset K) (f : (∀ i : K, I i) → ℝ) :
    (∑ b : (∀ i : K, I i), f b) =
    ∑ bR : (∀ i : (Finset.univ \ S : Finset K), I i),
      ∑ bS : (∀ i : S, I i), f ((splitEquivS S).symm (bS, bR)) := by
  rw [← Equiv.sum_comp (splitEquivS S).symm]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

private lemma patchS_splitEquivS_symm (S : Finset K)
    (y bS : ∀ i : S, I i) (bR : ∀ i : (Finset.univ \ S : Finset K), I i) :
    patchS S y ((splitEquivS S).symm (bS, bR)) = (splitEquivS S).symm (y, bR) := by
  funext j
  unfold patchS splitEquivS
  by_cases hj : j ∈ S <;> simp [hj]

private lemma restrict_splitEquivS_symm (S : Finset K)
    (bS : ∀ i : S, I i) (bR : ∀ i : (Finset.univ \ S : Finset K), I i) :
    (fun i : S => (splitEquivS S).symm (bS, bR) i.val) = bS := by
  funext i; simp [splitEquivS, i.2]

private lemma prod_splitS (S : Finset K) (g : ∀ i : K, I i → ℝ)
    (bS : ∀ i : S, I i) (bR : ∀ i : (Finset.univ \ S : Finset K), I i) :
    (∏ i : K, g i ((splitEquivS S).symm (bS, bR) i)) =
    (∏ i : S, g i.val (bS i)) *
      (∏ i : (Finset.univ \ S : Finset K), g i.val (bR i)) := by
  have h1 : (∏ i : K, g i ((splitEquivS S).symm (bS, bR) i)) =
      (∏ i ∈ S, g i ((splitEquivS S).symm (bS, bR) i)) *
      (∏ i ∈ (Finset.univ \ S : Finset K), g i ((splitEquivS S).symm (bS, bR) i)) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff]
    have hu : S ∪ (Finset.univ \ S : Finset K) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
    rw [hu]
  rw [h1]
  congr 1
  · rw [← Finset.prod_coe_sort S]
    apply Finset.prod_congr rfl; intro i _; simp [splitEquivS, i.2]
  · rw [← Finset.prod_coe_sort (Finset.univ \ S)]
    apply Finset.prod_congr rfl; intro i _
    have hi : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2
    simp [splitEquivS, hi]

/-- Any `applyDynOps` whose active blocks are all disjoint from `S` commutes with linear
contraction on `S`! -/
private lemma sum_blockMat_applyDynOps_eq (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    (S : Finset K) (act : List (Finset K × BlockOpKind))
    (hdisj : ActiveDisjointFrom S act)
    (W₁ W₂ : (∀ i : K, I i) → ℝ)
    (hX : ∀ (a : I_A) (b : ∀ i : K, I i),
      (∑ y : (∀ i : S, I i), blockMatS B₁ S a y * W₁ (patchS S y b)) =
      (∑ y : (∀ i : S, I i), blockMatS B₂ S a y * W₂ (patchS S y b))) :
    ∀ (a : I_A) (b : ∀ i : K, I i),
      (∑ y : (∀ i : S, I i), blockMatS B₁ S a y * applyDynOps B₁ B₂ G₁ G₂ act W₁ (patchS S y b)) =
      (∑ y : (∀ i : S, I i), blockMatS B₂ S a y * applyDynOps B₁ B₂ G₁ G₂ act W₂ (patchS S y b)) := by
  induction act with
  | nil => exact hX
  | cons hd tl ih =>
    rcases hd with ⟨T, kind⟩
    have hST : Disjoint S T := hdisj (T, kind) (List.mem_cons_self ..)
    have htl : ActiveDisjointFrom S tl := fun p hp => hdisj p (List.mem_cons_of_mem _ hp)
    intro a b
    simp only [applyDynOps, applyOneBlockOp, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro yT _
    have hL : (∑ y : (∀ i : S, I i),
        blockMatS B₁ S a y * (dynOpMat B₁ B₂ G₁ G₂ kind T (fun i => patchS S y b i.val) yT *
          applyDynOps B₁ B₂ G₁ G₂ tl W₁ (patchS T yT (patchS S y b)))) =
      dynOpMat B₁ B₂ G₁ G₂ kind T (fun i => b i.val) yT *
        ∑ y : (∀ i : S, I i),
          blockMatS B₁ S a y * applyDynOps B₁ B₂ G₁ G₂ tl W₁ (patchS S y (patchS T yT b)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _
      rw [restrict_patchS_disj hST y b, patchS_comm hST y yT b]; ring
    have hR : (∑ y : (∀ i : S, I i),
        blockMatS B₂ S a y * (dynOpMat B₁ B₂ G₁ G₂ kind T (fun i => patchS S y b i.val) yT *
          applyDynOps B₁ B₂ G₁ G₂ tl W₂ (patchS T yT (patchS S y b)))) =
      dynOpMat B₁ B₂ G₁ G₂ kind T (fun i => b i.val) yT *
        ∑ y : (∀ i : S, I i),
          blockMatS B₂ S a y * applyDynOps B₁ B₂ G₁ G₂ tl W₂ (patchS S y (patchS T yT b)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _
      rw [restrict_patchS_disj hST y b, patchS_comm hST y yT b]; ring
    rw [hL, hR, ih htl a (patchS T yT b)]

/-- Generalized-inverse absorption on a block `S`: `∑_x B_S(a, x) * P_S(x, y) = B_S(a, y)`. -/
private lemma sum_blockMat_proj (B : ∀ i : K, I_A → I i → ℝ) (S : Finset K)
    (G : Matrix (∀ i : S, I i) I_A ℝ)
    (hG : Matrix.of (blockMatS B S) * G * Matrix.of (blockMatS B S) = Matrix.of (blockMatS B S))
    (a : I_A) (y : ∀ i : S, I i) :
    (∑ x : (∀ i : S, I i), blockMatS B S a x * (∑ a' : I_A, G x a' * blockMatS B S a' y)) =
    blockMatS B S a y := by
  have h := congrFun (congrFun hG a) y
  simp only [Matrix.mul_apply, Matrix.of_apply] at h
  calc (∑ x : (∀ i : S, I i), blockMatS B S a x * (∑ a' : I_A, G x a' * blockMatS B S a' y))
      = ∑ a' : I_A, (∑ x : (∀ i : S, I i), blockMatS B S a x * G x a') * blockMatS B S a' y := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro a' _
          apply Finset.sum_congr rfl; intro x _; ring
    _ = blockMatS B S a y := h

set_option maxHeartbeats 600000 in
/-- **Core Soundness Lemma for `DynBlockOpSwapStep`:** every single dynamic-partition step
preserves `evalDynBlockOpState`! -/
lemma evalDynBlockOpState_step {ℱ : Finset (Finset K)}
    (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    (W₁ W₂ : (∀ i : K, I i) → ℝ)
    (hG₁ : ∀ S, Matrix.of (blockMatS B₁ S) * G₁ S * Matrix.of (blockMatS B₁ S) = Matrix.of (blockMatS B₁ S))
    (hG₂ : ∀ S, Matrix.of (blockMatS B₂ S) * G₂ S * Matrix.of (blockMatS B₂ S) = Matrix.of (blockMatS B₂ S))
    (hK : ∀ b : (∀ i : K, I i),
      (∑ a : I_A, p₁ a * ∏ i : K, B₁ i a (b i)) =
      (∑ a : I_A, p₂ a * ∏ i : K, B₂ i a (b i)))
    (hX : ∀ S ∈ ℱ, ∀ (a : I_A) (bR : ∀ i : (Finset.univ \ S : Finset K), I i),
      (∑ bS : (∀ i : S, I i), (∏ i : S, B₁ i.val a (bS i)) * W₁ (mergeSub (I := I) S bS bR)) =
      (∑ bS : (∀ i : S, I i), (∏ i : S, B₂ i.val a (bS i)) * W₂ (mergeSub (I := I) S bS bR)))
    {st₁ st₂ : DynBlockOpState K} (hstep : DynBlockOpSwapStep ℱ st₁ st₂) :
    evalDynBlockOpState p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ st₁ =
    evalDynBlockOpState p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ st₂ := by
  have hX_patch : ∀ S ∈ ℱ, ∀ (a : I_A) (b : ∀ i : K, I i),
      (∑ y : (∀ i : S, I i), blockMatS B₁ S a y * W₁ (patchS S y b)) =
      (∑ y : (∀ i : S, I i), blockMatS B₂ S a y * W₂ (patchS S y b)) := by
    intro S hS a b
    let bR : ∀ i : (Finset.univ \ S : Finset K), I i := fun i => b i.val
    have h := hX S hS a bR
    have hm : ∀ y : (∀ i : S, I i), mergeSub (I := I) S y bR = patchS S y b := by
      intro y; funext j; unfold mergeSub patchS; by_cases hj : j ∈ S <;> simp [hj, bR]
    simpa [blockMatS, hm] using h
  cases hstep with
  | swapK12 sW act =>
    unfold evalDynBlockOpState
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.mul_sum]
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    have h1 : (∑ a : I_A, p₁ a * ((∏ i : K, B₁ i a (b i)) *
        applyDynOps B₁ B₂ G₁ G₂ act (if sW then W₂ else W₁) b)) =
      (∑ a : I_A, p₁ a * ∏ i : K, B₁ i a (b i)) *
        applyDynOps B₁ B₂ G₁ G₂ act (if sW then W₂ else W₁) b := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; ring
    have h2 : (∑ a : I_A, p₂ a * ((∏ i : K, B₂ i a (b i)) *
        applyDynOps B₁ B₂ G₁ G₂ act (if sW then W₂ else W₁) b)) =
      (∑ a : I_A, p₂ a * ∏ i : K, B₂ i a (b i)) *
        applyDynOps B₁ B₂ G₁ G₂ act (if sW then W₂ else W₁) b := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; ring
    rw [h1, h2, hK b]
  | swapK21 sW act =>
    unfold evalDynBlockOpState
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.mul_sum]
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    have h1 : (∑ a : I_A, p₂ a * ((∏ i : K, B₂ i a (b i)) *
        applyDynOps B₁ B₂ G₁ G₂ act (if sW then W₂ else W₁) b)) =
      (∑ a : I_A, p₂ a * ∏ i : K, B₂ i a (b i)) *
        applyDynOps B₁ B₂ G₁ G₂ act (if sW then W₂ else W₁) b := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; ring
    have h2 : (∑ a : I_A, p₁ a * ((∏ i : K, B₁ i a (b i)) *
        applyDynOps B₁ B₂ G₁ G₂ act (if sW then W₂ else W₁) b)) =
      (∑ a : I_A, p₁ a * ∏ i : K, B₁ i a (b i)) *
        applyDynOps B₁ B₂ G₁ G₂ act (if sW then W₂ else W₁) b := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; ring
    rw [h1, h2, hK b]
  | swapAdj sK sW mask pre S T k₁ k₂ rest hdisj =>
    unfold evalDynBlockOpState
    apply Finset.sum_congr rfl; intro a _
    congr 1
    apply Finset.sum_congr rfl; intro b _
    congr 1
    have hpre : ∀ (l : List (Finset K × BlockOpKind)) (W₁' W₂' : (∀ i : K, I i) → ℝ),
        (∀ x, W₁' x = W₂' x) → ∀ x, applyDynOps B₁ B₂ G₁ G₂ l W₁' x = applyDynOps B₁ B₂ G₁ G₂ l W₂' x := by
      intro l
      induction l with
      | nil => intro W₁' W₂' hW x; exact hW x
      | cons hd tl ih =>
        rcases hd with ⟨U, kU⟩
        intro W₁' W₂' hW x
        simp only [applyDynOps, applyOneBlockOp]
        apply Finset.sum_congr rfl; intro y _
        rw [ih W₁' W₂' hW]
    have hcomm : ∀ x,
        applyDynOps B₁ B₂ G₁ G₂ ((S, k₁) :: (T, k₂) :: rest) (if sW then W₂ else W₁) x =
        applyDynOps B₁ B₂ G₁ G₂ ((T, k₂) :: (S, k₁) :: rest) (if sW then W₂ else W₁) x :=
      fun x => applyOneBlockOp_comm B₁ B₂ G₁ G₂ hdisj k₁ k₂
        (applyDynOps B₁ B₂ G₁ G₂ rest (if sW then W₂ else W₁)) x
    have happ : ∀ (l₁ l₂ : List (Finset K × BlockOpKind)) (W : (∀ i : K, I i) → ℝ) (x : ∀ i : K, I i),
        applyDynOps B₁ B₂ G₁ G₂ (l₁ ++ l₂) W x =
        applyDynOps B₁ B₂ G₁ G₂ l₁ (applyDynOps B₁ B₂ G₁ G₂ l₂ W) x := by
      intro l₁
      induction l₁ with
      | nil => intro l₂ W x; rfl
      | cons hd tl ih =>
        rcases hd with ⟨U, kU⟩
        intro l₂ W x
        simp only [List.cons_append, applyDynOps, applyOneBlockOp]
        apply Finset.sum_congr rfl; intro y _
        rw [ih l₂ W]
    rw [happ pre _ _ b, happ pre _ _ b]
    exact hpre pre _ _ hcomm b
  | swapSet sK sW mask act S hS hdisj hmask =>
    unfold evalDynBlockOpState
    apply Finset.sum_congr rfl; intro a _
    congr 1
    rw [sum_splitS S, sum_splitS S]
    apply Finset.sum_congr rfl; intro bR _
    have h_l : ∀ bS : (∀ i : S, I i),
        (∏ i : K, (if mask i then B₂ i else B₁ i) a ((splitEquivS S).symm (bS, bR) i)) =
        (∏ i : S, (if sW then B₂ i.val else B₁ i.val) a (bS i)) *
        (∏ i : (Finset.univ \ S : Finset K), (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) := by
      intro bS
      rw [prod_splitS S (fun i x => (if mask i then B₂ i else B₁ i) a x) bS bR]
      congr 1; apply Finset.prod_congr rfl; intro i _; rw [hmask i.val i.2]
    have h_r : ∀ bS : (∀ i : S, I i),
        (∏ i : K, (if (if i ∈ S then !sW else mask i) then B₂ i else B₁ i) a ((splitEquivS S).symm (bS, bR) i)) =
        (∏ i : S, (if !sW then B₂ i.val else B₁ i.val) a (bS i)) *
        (∏ i : (Finset.univ \ S : Finset K), (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) := by
      intro bS
      rw [prod_splitS S (fun i x => (if (if i ∈ S then !sW else mask i) then B₂ i else B₁ i) a x) bS bR]
      congr 1
      · apply Finset.prod_congr rfl; intro i _; simp [i.2]
      · apply Finset.prod_congr rfl; intro i _
        have hi : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2
        simp [hi]
    simp_rw [h_l, h_r]
    have hpullL : (∑ bS : (∀ i : S, I i),
        (∏ i : S, (if sW then B₂ i.val else B₁ i.val) a (bS i)) *
        (∏ i : (Finset.univ \ S : Finset K), (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) *
        applyDynOps B₁ B₂ G₁ G₂ act (if sW then W₂ else W₁) ((splitEquivS S).symm (bS, bR))) =
      (∏ i : (Finset.univ \ S : Finset K), (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) *
      (∑ bS : (∀ i : S, I i),
        (∏ i : S, (if sW then B₂ i.val else B₁ i.val) a (bS i)) *
        applyDynOps B₁ B₂ G₁ G₂ act (if sW then W₂ else W₁) ((splitEquivS S).symm (bS, bR))) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro bS _; ring
    have hpullR : (∑ bS : (∀ i : S, I i),
        (∏ i : S, (if !sW then B₂ i.val else B₁ i.val) a (bS i)) *
        (∏ i : (Finset.univ \ S : Finset K), (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) *
        applyDynOps B₁ B₂ G₁ G₂ act (if !sW then W₂ else W₁) ((splitEquivS S).symm (bS, bR))) =
      (∏ i : (Finset.univ \ S : Finset K), (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) *
      (∑ bS : (∀ i : S, I i),
        (∏ i : S, (if !sW then B₂ i.val else B₁ i.val) a (bS i)) *
        applyDynOps B₁ B₂ G₁ G₂ act (if !sW then W₂ else W₁) ((splitEquivS S).symm (bS, bR))) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro bS _; ring
    rw [hpullL, hpullR]; congr 1
    by_cases hne : Nonempty (∀ i : S, I i)
    · rcases hne with ⟨y₀⟩
      have hpe : ∀ bS : (∀ i : S, I i), (splitEquivS S).symm (bS, bR) = patchS S bS ((splitEquivS S).symm (y₀, bR)) :=
        fun bS => (patchS_splitEquivS_symm S bS y₀ bR).symm
      have hcomm := sum_blockMat_applyDynOps_eq B₁ B₂ G₁ G₂ S act hdisj W₁ W₂ (hX_patch S hS) a ((splitEquivS S).symm (y₀, bR))
      cases sW
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        calc (∑ bS : (∀ i : S, I i), (∏ i : S, B₁ i.val a (bS i)) *
                applyDynOps B₁ B₂ G₁ G₂ act W₁ ((splitEquivS S).symm (bS, bR)))
            = ∑ bS : (∀ i : S, I i), blockMatS B₁ S a bS *
                applyDynOps B₁ B₂ G₁ G₂ act W₁ (patchS S bS ((splitEquivS S).symm (y₀, bR))) :=
                Finset.sum_congr rfl fun bS _ => by rw [hpe bS]; rfl
          _ = ∑ bS : (∀ i : S, I i), blockMatS B₂ S a bS *
                applyDynOps B₁ B₂ G₁ G₂ act W₂ (patchS S bS ((splitEquivS S).symm (y₀, bR))) := hcomm
          _ = ∑ bS : (∀ i : S, I i), (∏ i : S, B₂ i.val a (bS i)) *
                applyDynOps B₁ B₂ G₁ G₂ act W₂ ((splitEquivS S).symm (bS, bR)) :=
                Finset.sum_congr rfl fun bS _ => by rw [hpe bS]; rfl
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        calc (∑ bS : (∀ i : S, I i), (∏ i : S, B₂ i.val a (bS i)) *
                applyDynOps B₁ B₂ G₁ G₂ act W₂ ((splitEquivS S).symm (bS, bR)))
            = ∑ bS : (∀ i : S, I i), blockMatS B₂ S a bS *
                applyDynOps B₁ B₂ G₁ G₂ act W₂ (patchS S bS ((splitEquivS S).symm (y₀, bR))) :=
                Finset.sum_congr rfl fun bS _ => by rw [hpe bS]; rfl
          _ = ∑ bS : (∀ i : S, I i), blockMatS B₁ S a bS *
                applyDynOps B₁ B₂ G₁ G₂ act W₁ (patchS S bS ((splitEquivS S).symm (y₀, bR))) := hcomm.symm
          _ = ∑ bS : (∀ i : S, I i), (∏ i : S, B₁ i.val a (bS i)) *
                applyDynOps B₁ B₂ G₁ G₂ act W₁ ((splitEquivS S).symm (bS, bR)) :=
                Finset.sum_congr rfl fun bS _ => by rw [hpe bS]; rfl
    · haveI : IsEmpty (∀ i : S, I i) := not_nonempty_iff.mp hne
      rw [Fintype.sum_empty, Fintype.sum_empty]
  | insProj1 sK sW mask act S _hdisj hmask =>
    unfold evalDynBlockOpState
    apply Finset.sum_congr rfl; intro a _
    congr 1
    rw [sum_splitS S, sum_splitS S]
    apply Finset.sum_congr rfl; intro bR _
    have hfac : ∀ bS : (∀ i : S, I i),
        (∏ i : K, (if mask i then B₂ i else B₁ i) a ((splitEquivS S).symm (bS, bR) i)) =
        blockMatS B₁ S a bS *
        (∏ i : (Finset.univ \ S : Finset K), (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) := by
      intro bS
      rw [prod_splitS S (fun i x => (if mask i then B₂ i else B₁ i) a x) bS bR]
      congr 1; unfold blockMatS; apply Finset.prod_congr rfl; intro i _; simp [hmask i.val i.2]
    simp_rw [hfac, applyDynOps, applyOneBlockOp, restrict_splitEquivS_symm, patchS_splitEquivS_symm]
    symm
    calc (∑ bS : (∀ i : S, I i),
            blockMatS B₁ S a bS * (∏ i : (Finset.univ \ S : Finset K), (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) *
            ∑ y : (∀ i : S, I i), dynOpMat B₁ B₂ G₁ G₂ .proj1 S bS y *
              applyDynOps B₁ B₂ G₁ G₂ act (if sW then W₂ else W₁) ((splitEquivS S).symm (y, bR)))
        = ∑ y : (∀ i : S, I i),
            (∑ bS : (∀ i : S, I i), blockMatS B₁ S a bS * dynOpMat B₁ B₂ G₁ G₂ .proj1 S bS y) *
            (∏ i : (Finset.univ \ S : Finset K), (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) *
            applyDynOps B₁ B₂ G₁ G₂ act (if sW then W₂ else W₁) ((splitEquivS S).symm (y, bR)) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro y _
            apply Finset.sum_congr rfl; intro bS _; ring
      _ = ∑ y : (∀ i : S, I i),
            blockMatS B₁ S a y *
            (∏ i : (Finset.univ \ S : Finset K), (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) *
            applyDynOps B₁ B₂ G₁ G₂ act (if sW then W₂ else W₁) ((splitEquivS S).symm (y, bR)) := by
            apply Finset.sum_congr rfl; intro y _
            rw [show (∑ bS : (∀ i : S, I i), blockMatS B₁ S a bS * dynOpMat B₁ B₂ G₁ G₂ .proj1 S bS y) =
                blockMatS B₁ S a y from sum_blockMat_proj B₁ S (G₁ S) (hG₁ S) a y]
  | remProj1 sK sW mask act S _hdisj hmask =>
    unfold evalDynBlockOpState
    apply Finset.sum_congr rfl; intro a _
    congr 1
    rw [sum_splitS S, sum_splitS S]
    apply Finset.sum_congr rfl; intro bR _
    have hfac : ∀ bS : (∀ i : S, I i),
        (∏ i : K, (if mask i then B₂ i else B₁ i) a ((splitEquivS S).symm (bS, bR) i)) =
        blockMatS B₁ S a bS *
        (∏ i : (Finset.univ \ S : Finset K), (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) := by
      intro bS
      rw [prod_splitS S (fun i x => (if mask i then B₂ i else B₁ i) a x) bS bR]
      congr 1; unfold blockMatS; apply Finset.prod_congr rfl; intro i _; simp [hmask i.val i.2]
    simp_rw [hfac, applyDynOps, applyOneBlockOp, restrict_splitEquivS_symm, patchS_splitEquivS_symm]
    calc (∑ bS : (∀ i : S, I i),
            blockMatS B₁ S a bS * (∏ i : (Finset.univ \ S : Finset K), (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) *
            ∑ y : (∀ i : S, I i), dynOpMat B₁ B₂ G₁ G₂ .proj1 S bS y *
              applyDynOps B₁ B₂ G₁ G₂ act (if sW then W₂ else W₁) ((splitEquivS S).symm (y, bR)))
        = ∑ y : (∀ i : S, I i),
            (∑ bS : (∀ i : S, I i), blockMatS B₁ S a bS * dynOpMat B₁ B₂ G₁ G₂ .proj1 S bS y) *
            (∏ i : (Finset.univ \ S : Finset K), (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) *
            applyDynOps B₁ B₂ G₁ G₂ act (if sW then W₂ else W₁) ((splitEquivS S).symm (y, bR)) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro y _
            apply Finset.sum_congr rfl; intro bS _; ring
      _ = ∑ y : (∀ i : S, I i),
            blockMatS B₁ S a y *
            (∏ i : (Finset.univ \ S : Finset K), (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) *
            applyDynOps B₁ B₂ G₁ G₂ act (if sW then W₂ else W₁) ((splitEquivS S).symm (y, bR)) := by
            apply Finset.sum_congr rfl; intro y _
            rw [show (∑ bS : (∀ i : S, I i), blockMatS B₁ S a bS * dynOpMat B₁ B₂ G₁ G₂ .proj1 S bS y) =
                blockMatS B₁ S a y from sum_blockMat_proj B₁ S (G₁ S) (hG₁ S) a y]
  | insProj2 sK sW mask act S _hdisj hmask =>
    unfold evalDynBlockOpState
    apply Finset.sum_congr rfl; intro a _
    congr 1
    rw [sum_splitS S, sum_splitS S]
    apply Finset.sum_congr rfl; intro bR _
    have hfac : ∀ bS : (∀ i : S, I i),
        (∏ i : K, (if mask i then B₂ i else B₁ i) a ((splitEquivS S).symm (bS, bR) i)) =
        blockMatS B₂ S a bS *
        (∏ i : (Finset.univ \ S : Finset K), (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) := by
      intro bS
      rw [prod_splitS S (fun i x => (if mask i then B₂ i else B₁ i) a x) bS bR]
      congr 1; unfold blockMatS; apply Finset.prod_congr rfl; intro i _; simp [hmask i.val i.2]
    simp_rw [hfac, applyDynOps, applyOneBlockOp, restrict_splitEquivS_symm, patchS_splitEquivS_symm]
    symm
    calc (∑ bS : (∀ i : S, I i),
            blockMatS B₂ S a bS * (∏ i : (Finset.univ \ S : Finset K), (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) *
            ∑ y : (∀ i : S, I i), dynOpMat B₁ B₂ G₁ G₂ .proj2 S bS y *
              applyDynOps B₁ B₂ G₁ G₂ act (if sW then W₂ else W₁) ((splitEquivS S).symm (y, bR)))
        = ∑ y : (∀ i : S, I i),
            (∑ bS : (∀ i : S, I i), blockMatS B₂ S a bS * dynOpMat B₁ B₂ G₁ G₂ .proj2 S bS y) *
            (∏ i : (Finset.univ \ S : Finset K), (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) *
            applyDynOps B₁ B₂ G₁ G₂ act (if sW then W₂ else W₁) ((splitEquivS S).symm (y, bR)) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro y _
            apply Finset.sum_congr rfl; intro bS _; ring
      _ = ∑ y : (∀ i : S, I i),
            blockMatS B₂ S a y *
            (∏ i : (Finset.univ \ S : Finset K), (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) *
            applyDynOps B₁ B₂ G₁ G₂ act (if sW then W₂ else W₁) ((splitEquivS S).symm (y, bR)) := by
            apply Finset.sum_congr rfl; intro y _
            rw [show (∑ bS : (∀ i : S, I i), blockMatS B₂ S a bS * dynOpMat B₁ B₂ G₁ G₂ .proj2 S bS y) =
                blockMatS B₂ S a y from sum_blockMat_proj B₂ S (G₂ S) (hG₂ S) a y]
  | remProj2 sK sW mask act S _hdisj hmask =>
    unfold evalDynBlockOpState
    apply Finset.sum_congr rfl; intro a _
    congr 1
    rw [sum_splitS S, sum_splitS S]
    apply Finset.sum_congr rfl; intro bR _
    have hfac : ∀ bS : (∀ i : S, I i),
        (∏ i : K, (if mask i then B₂ i else B₁ i) a ((splitEquivS S).symm (bS, bR) i)) =
        blockMatS B₂ S a bS *
        (∏ i : (Finset.univ \ S : Finset K), (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) := by
      intro bS
      rw [prod_splitS S (fun i x => (if mask i then B₂ i else B₁ i) a x) bS bR]
      congr 1; unfold blockMatS; apply Finset.prod_congr rfl; intro i _; simp [hmask i.val i.2]
    simp_rw [hfac, applyDynOps, applyOneBlockOp, restrict_splitEquivS_symm, patchS_splitEquivS_symm]
    calc (∑ bS : (∀ i : S, I i),
            blockMatS B₂ S a bS * (∏ i : (Finset.univ \ S : Finset K), (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) *
            ∑ y : (∀ i : S, I i), dynOpMat B₁ B₂ G₁ G₂ .proj2 S bS y *
              applyDynOps B₁ B₂ G₁ G₂ act (if sW then W₂ else W₁) ((splitEquivS S).symm (y, bR)))
        = ∑ y : (∀ i : S, I i),
            (∑ bS : (∀ i : S, I i), blockMatS B₂ S a bS * dynOpMat B₁ B₂ G₁ G₂ .proj2 S bS y) *
            (∏ i : (Finset.univ \ S : Finset K), (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) *
            applyDynOps B₁ B₂ G₁ G₂ act (if sW then W₂ else W₁) ((splitEquivS S).symm (y, bR)) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro y _
            apply Finset.sum_congr rfl; intro bS _; ring
      _ = ∑ y : (∀ i : S, I i),
            blockMatS B₂ S a y *
            (∏ i : (Finset.univ \ S : Finset K), (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) *
            applyDynOps B₁ B₂ G₁ G₂ act (if sW then W₂ else W₁) ((splitEquivS S).symm (y, bR)) := by
            apply Finset.sum_congr rfl; intro y _
            rw [show (∑ bS : (∀ i : S, I i), blockMatS B₂ S a bS * dynOpMat B₁ B₂ G₁ G₂ .proj2 S bS y) =
                blockMatS B₂ S a y from sum_blockMat_proj B₂ S (G₂ S) (hG₂ S) a y]
  | swapP1L sK mask act S hS hdisj =>
    unfold evalDynBlockOpState
    apply Finset.sum_congr rfl; intro a _
    congr 1; apply Finset.sum_congr rfl; intro b _
    congr 1
    simp only [Bool.false_eq_true, ↓reduceIte, applyDynOps, applyOneBlockOp, dynOpMat]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a' _
    have hL : (∑ y : (∀ i : S, I i),
        G₁ S (fun i => b i.val) a' * blockMatS B₁ S a' y *
        applyDynOps B₁ B₂ G₁ G₂ act W₁ (patchS S y b)) =
      G₁ S (fun i => b i.val) a' *
        ∑ y : (∀ i : S, I i), blockMatS B₁ S a' y * applyDynOps B₁ B₂ G₁ G₂ act W₁ (patchS S y b) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
    have hR : (∑ y : (∀ i : S, I i),
        G₁ S (fun i => b i.val) a' * blockMatS B₂ S a' y *
        applyDynOps B₁ B₂ G₁ G₂ act W₂ (patchS S y b)) =
      G₁ S (fun i => b i.val) a' *
        ∑ y : (∀ i : S, I i), blockMatS B₂ S a' y * applyDynOps B₁ B₂ G₁ G₂ act W₂ (patchS S y b) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
    rw [hL, hR, sum_blockMat_applyDynOps_eq B₁ B₂ G₁ G₂ S act hdisj W₁ W₂ (hX_patch S hS) a' b]
  | swapLP1 sK mask act S hS hdisj =>
    unfold evalDynBlockOpState
    apply Finset.sum_congr rfl; intro a _
    congr 1; apply Finset.sum_congr rfl; intro b _
    congr 1
    simp only [Bool.false_eq_true, ↓reduceIte, applyDynOps, applyOneBlockOp, dynOpMat]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a' _
    have hL : (∑ y : (∀ i : S, I i),
        G₁ S (fun i => b i.val) a' * blockMatS B₂ S a' y *
        applyDynOps B₁ B₂ G₁ G₂ act W₂ (patchS S y b)) =
      G₁ S (fun i => b i.val) a' *
        ∑ y : (∀ i : S, I i), blockMatS B₂ S a' y * applyDynOps B₁ B₂ G₁ G₂ act W₂ (patchS S y b) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
    have hR : (∑ y : (∀ i : S, I i),
        G₁ S (fun i => b i.val) a' * blockMatS B₁ S a' y *
        applyDynOps B₁ B₂ G₁ G₂ act W₁ (patchS S y b)) =
      G₁ S (fun i => b i.val) a' *
        ∑ y : (∀ i : S, I i), blockMatS B₁ S a' y * applyDynOps B₁ B₂ G₁ G₂ act W₁ (patchS S y b) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
    rw [hL, hR, (sum_blockMat_applyDynOps_eq B₁ B₂ G₁ G₂ S act hdisj W₁ W₂ (hX_patch S hS) a' b).symm]
  | swapQ2R sK mask act S hS hdisj =>
    unfold evalDynBlockOpState
    apply Finset.sum_congr rfl; intro a _
    congr 1; apply Finset.sum_congr rfl; intro b _
    congr 1
    simp only [Bool.false_eq_true, ↓reduceIte, applyDynOps, applyOneBlockOp, dynOpMat]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a' _
    have hL : (∑ y : (∀ i : S, I i),
        G₂ S (fun i => b i.val) a' * blockMatS B₂ S a' y *
        applyDynOps B₁ B₂ G₁ G₂ act W₂ (patchS S y b)) =
      G₂ S (fun i => b i.val) a' *
        ∑ y : (∀ i : S, I i), blockMatS B₂ S a' y * applyDynOps B₁ B₂ G₁ G₂ act W₂ (patchS S y b) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
    have hR : (∑ y : (∀ i : S, I i),
        G₂ S (fun i => b i.val) a' * blockMatS B₁ S a' y *
        applyDynOps B₁ B₂ G₁ G₂ act W₁ (patchS S y b)) =
      G₂ S (fun i => b i.val) a' *
        ∑ y : (∀ i : S, I i), blockMatS B₁ S a' y * applyDynOps B₁ B₂ G₁ G₂ act W₁ (patchS S y b) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
    rw [hL, hR, (sum_blockMat_applyDynOps_eq B₁ B₂ G₁ G₂ S act hdisj W₁ W₂ (hX_patch S hS) a' b).symm]
  | swapRQ2 sK mask act S hS hdisj =>
    unfold evalDynBlockOpState
    apply Finset.sum_congr rfl; intro a _
    congr 1; apply Finset.sum_congr rfl; intro b _
    congr 1
    simp only [Bool.false_eq_true, ↓reduceIte, applyDynOps, applyOneBlockOp, dynOpMat]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a' _
    have hL : (∑ y : (∀ i : S, I i),
        G₂ S (fun i => b i.val) a' * blockMatS B₁ S a' y *
        applyDynOps B₁ B₂ G₁ G₂ act W₁ (patchS S y b)) =
      G₂ S (fun i => b i.val) a' *
        ∑ y : (∀ i : S, I i), blockMatS B₁ S a' y * applyDynOps B₁ B₂ G₁ G₂ act W₁ (patchS S y b) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
    have hR : (∑ y : (∀ i : S, I i),
        G₂ S (fun i => b i.val) a' * blockMatS B₂ S a' y *
        applyDynOps B₁ B₂ G₁ G₂ act W₂ (patchS S y b)) =
      G₂ S (fun i => b i.val) a' *
        ∑ y : (∀ i : S, I i), blockMatS B₂ S a' y * applyDynOps B₁ B₂ G₁ G₂ act W₂ (patchS S y b) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
    rw [hL, hR, sum_blockMat_applyDynOps_eq B₁ B₂ G₁ G₂ S act hdisj W₁ W₂ (hX_patch S hS) a' b]

/-- **HEADLINE THEOREM 1 — Pure Multilinear Dynamic-Partition Block Operator-Swap
(`tensorDynBlockOpSwap_eq`):**
Zero rank, positivity, or stochasticity assumptions! -/
theorem tensorDynBlockOpSwap_eq (ℱ : Finset (Finset K))
    (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (W₁ W₂ : (∀ i : K, I i) → ℝ)
    (hK : ∀ b : (∀ i : K, I i),
      (∑ a : I_A, p₁ a * ∏ i : K, B₁ i a (b i)) =
      (∑ a : I_A, p₂ a * ∏ i : K, B₂ i a (b i)))
    (hX : ∀ S ∈ ℱ, ∀ (a : I_A) (bR : ∀ i : (Finset.univ \ S : Finset K), I i),
      (∑ bS : (∀ i : S, I i), (∏ i : S, B₁ i.val a (bS i)) * W₁ (mergeSub (I := I) S bS bR)) =
      (∑ bS : (∀ i : S, I i), (∏ i : S, B₂ i.val a (bS i)) * W₂ (mergeSub (I := I) S bS bR)))
    (hpath : Relation.ReflTransGen (DynBlockOpSwapStep ℱ)
      ⟨false, false, fun _ => false, []⟩
      ⟨true, true, fun _ => true, []⟩) :
    (∑ a : I_A, p₁ a * ∑ b : (∀ i : K, I i), (∏ i : K, B₁ i a (b i)) * W₁ b) =
    (∑ a : I_A, p₂ a * ∑ b : (∀ i : K, I i), (∏ i : K, B₂ i a (b i)) * W₂ b) := by
  have hG₁_ex : ∀ S : Finset K, ∃ G : Matrix (∀ i : S, I i) I_A ℝ,
      Matrix.of (blockMatS B₁ S) * G * Matrix.of (blockMatS B₁ S) = Matrix.of (blockMatS B₁ S) :=
    fun S => exists_generalized_inverse (Matrix.of (blockMatS B₁ S))
  have hG₂_ex : ∀ S : Finset K, ∃ G : Matrix (∀ i : S, I i) I_A ℝ,
      Matrix.of (blockMatS B₂ S) * G * Matrix.of (blockMatS B₂ S) = Matrix.of (blockMatS B₂ S) :=
    fun S => exists_generalized_inverse (Matrix.of (blockMatS B₂ S))
  let G₁ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ := fun S => (hG₁_ex S).choose
  let G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ := fun S => (hG₂_ex S).choose
  have hG₁ : ∀ S, Matrix.of (blockMatS B₁ S) * G₁ S * Matrix.of (blockMatS B₁ S) = Matrix.of (blockMatS B₁ S) :=
    fun S => (hG₁_ex S).choose_spec
  have hG₂ : ∀ S, Matrix.of (blockMatS B₂ S) * G₂ S * Matrix.of (blockMatS B₂ S) = Matrix.of (blockMatS B₂ S) :=
    fun S => (hG₂_ex S).choose_spec
  have hev : ∀ {s₁ s₂ : DynBlockOpState K},
      Relation.ReflTransGen (DynBlockOpSwapStep ℱ) s₁ s₂ →
      evalDynBlockOpState p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ s₁ =
      evalDynBlockOpState p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ s₂ := by
    intro s₁ s₂ hp
    induction hp with
    | refl => rfl
    | tail _ hstep ih =>
      exact ih.trans (evalDynBlockOpState_step p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ hG₁ hG₂ hK hX hstep)
  simpa [evalDynBlockOpState, applyDynOps] using hev hpath

end DynEval

/-! ### Part 1B: Exact Embedding of Static `BlockOpSwapStep` into `DynBlockOpSwapStep` -/

section EmbedStatic

variable {K : Type} [Fintype K] [DecidableEq K]

private lemma dyn_bubble_to_head {ℱ : Finset (Finset K)} {sK sW : Bool} {mask : K → Bool}
    {S : Finset K} {k : BlockOpKind}
    (l₁ l₂ : List (Finset K × BlockOpKind))
    (hdisj : ActiveDisjointFrom S l₁) :
    Relation.ReflTransGen (DynBlockOpSwapStep ℱ)
      ⟨sK, sW, mask, l₁ ++ (S, k) :: l₂⟩
      ⟨sK, sW, mask, (S, k) :: (l₁ ++ l₂)⟩ := by
  revert l₂
  induction l₁ using List.reverseRecOn with
  | nil => intro l₂; exact Relation.ReflTransGen.refl
  | append_singleton pre hd ih =>
    intro l₂
    rcases hd with ⟨T, kT⟩
    have hST : Disjoint S T := hdisj (T, kT) (by simp)
    have hpre : ActiveDisjointFrom S pre := fun p hp => hdisj p (by simp [hp])
    have h1 : DynBlockOpSwapStep ℱ
        ⟨sK, sW, mask, pre ++ (T, kT) :: (S, k) :: l₂⟩
        ⟨sK, sW, mask, pre ++ (S, k) :: (T, kT) :: l₂⟩ :=
      DynBlockOpSwapStep.swapAdj sK sW mask pre T S kT k l₂ hST.symm
    have h2 := ih hpre ((T, kT) :: l₂)
    have heq1 : (pre ++ [(T, kT)]) ++ (S, k) :: l₂ = pre ++ (T, kT) :: (S, k) :: l₂ := by simp
    have heq2 : (S, k) :: ((pre ++ [(T, kT)]) ++ l₂) = (S, k) :: (pre ++ (T, kT) :: l₂) := by simp
    rw [heq1, heq2]
    exact Relation.ReflTransGen.head h1 h2

private lemma dyn_bubble_from_head {ℱ : Finset (Finset K)} {sK sW : Bool} {mask : K → Bool}
    {S : Finset K} {k : BlockOpKind}
    (l₁ l₂ : List (Finset K × BlockOpKind))
    (hdisj : ActiveDisjointFrom S l₁) :
    Relation.ReflTransGen (DynBlockOpSwapStep ℱ)
      ⟨sK, sW, mask, (S, k) :: (l₁ ++ l₂)⟩
      ⟨sK, sW, mask, l₁ ++ (S, k) :: l₂⟩ := by
  revert l₂
  induction l₁ using List.reverseRecOn with
  | nil => intro l₂; exact Relation.ReflTransGen.refl
  | append_singleton pre hd ih =>
    intro l₂
    rcases hd with ⟨T, kT⟩
    have hST : Disjoint S T := hdisj (T, kT) (by simp)
    have hpre : ActiveDisjointFrom S pre := fun p hp => hdisj p (by simp [hp])
    have hprev := ih hpre ((T, kT) :: l₂)
    have hstep : DynBlockOpSwapStep ℱ
        ⟨sK, sW, mask, pre ++ (S, k) :: (T, kT) :: l₂⟩
        ⟨sK, sW, mask, pre ++ (T, kT) :: (S, k) :: l₂⟩ :=
      DynBlockOpSwapStep.swapAdj sK sW mask pre S T k kT l₂ hST
    have heq1 : (S, k) :: ((pre ++ [(T, kT)]) ++ l₂) = (S, k) :: (pre ++ (T, kT) :: l₂) := by simp
    have heq2 : (pre ++ [(T, kT)]) ++ (S, k) :: l₂ = pre ++ (T, kT) :: (S, k) :: l₂ := by simp
    rw [heq1, heq2]
    exact Relation.ReflTransGen.tail hprev hstep

/-- Canonical encoding of a static `BlockOpState K` into `DynBlockOpState K` using a fixed
duplicate-free enumeration `order : List K` of all elements of `K`. -/
def encodeStaticAct (order : List K) (op : K → BlockOpKind) : List (Finset K × BlockOpKind) :=
  order.filterMap fun i => if op i = .free then none else some ({i}, op i)

private lemma activeDisjointFrom_encodeStaticAct {order : List K} {op : K → BlockOpKind}
    {S : Finset K} (hfree : ∀ i ∈ S, op i = .free) :
    ActiveDisjointFrom S (encodeStaticAct order op) := by
  intro p hp
  unfold encodeStaticAct at hp
  rw [List.mem_filterMap] at hp
  rcases hp with ⟨i, _, hi⟩
  split_ifs at hi with hif
  cases hi
  dsimp only
  rw [Finset.disjoint_singleton_right]
  intro hiS
  exact hif (hfree i hiS)

private lemma encodeStaticAct_split {l₁ l₂ : List K} {i₀ : K} (op : K → BlockOpKind) :
    encodeStaticAct (l₁ ++ i₀ :: l₂) op =
    encodeStaticAct l₁ op ++
      (if op i₀ = .free then [] else [({i₀}, op i₀)]) ++
      encodeStaticAct l₂ op := by
  unfold encodeStaticAct
  simp [List.filterMap_append, List.filterMap_cons]
  split_ifs <;> simp

private lemma encodeStaticAct_update_notMem {l : List K} {i₀ : K} (hi₀ : i₀ ∉ l)
    (op : K → BlockOpKind) (k : BlockOpKind) :
    encodeStaticAct l (Function.update op i₀ k) = encodeStaticAct l op := by
  unfold encodeStaticAct
  apply List.filterMap_congr
  intro i hi
  have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
  simp [Function.update, hne]

private lemma activeDisjointFrom_singleton_of_notMem {l : List K} {i₀ : K} (hi₀ : i₀ ∉ l)
    (op : K → BlockOpKind) :
    ActiveDisjointFrom ({i₀} : Finset K) (encodeStaticAct l op) := by
  intro p hp
  unfold encodeStaticAct at hp
  rw [List.mem_filterMap] at hp
  rcases hp with ⟨i, hi, heq⟩
  split_ifs at heq with hif
  cases heq
  dsimp only
  rw [Finset.disjoint_singleton]
  exact fun h => hi₀ (h ▸ hi)

/-- Every static `BlockOpSwapStep ℱ` simulates cleanly in `ReflTransGen (DynBlockOpSwapStep ℱ)`! -/
theorem blockOpSwap_to_dynBlockOpSwap {ℱ : Finset (Finset K)}
    (hpath : Relation.ReflTransGen (BlockOpSwapStep ℱ)
      ⟨false, false, fun _ => false, fun _ => .free⟩
      ⟨true, true, fun _ => true, fun _ => .free⟩) :
    Relation.ReflTransGen (DynBlockOpSwapStep ℱ)
      ⟨false, false, fun _ => false, []⟩
      ⟨true, true, fun _ => true, []⟩ := by
  let order : List K := (Finset.univ : Finset K).toList
  have hnd : order.Nodup := Finset.nodup_toList Finset.univ
  have hmem : ∀ i : K, i ∈ order := fun i => Finset.mem_toList.mpr (Finset.mem_univ i)
  let enc : BlockOpState K → DynBlockOpState K :=
    fun st => ⟨st.sK, st.sW, st.mask, encodeStaticAct order st.op⟩
  have hfree_nil : encodeStaticAct order (fun _ => .free) = [] := by
    unfold encodeStaticAct; simp
  have hstep_sim : ∀ {st₁ st₂ : BlockOpState K},
      BlockOpSwapStep ℱ st₁ st₂ →
      Relation.ReflTransGen (DynBlockOpSwapStep ℱ) (enc st₁) (enc st₂) := by
    intro st₁ st₂ hstep
    cases hstep with
    | swapK12 sW op => exact Relation.ReflTransGen.single (DynBlockOpSwapStep.swapK12 sW _)
    | swapK21 sW op => exact Relation.ReflTransGen.single (DynBlockOpSwapStep.swapK21 sW _)
    | swapSet sK sW mask op S hS hmask hop =>
      exact Relation.ReflTransGen.single
        (DynBlockOpSwapStep.swapSet sK sW mask _ S hS (activeDisjointFrom_encodeStaticAct hop) hmask)
    | insProj1 sK sW mask op i₀ hm ho =>
      rcases List.append_of_mem (hmem i₀) with ⟨l₁, l₂, hord⟩
      have hnd' : (l₁ ++ i₀ :: l₂).Nodup := hord ▸ hnd
      have hi₁ : i₀ ∉ l₁ := fun h =>
        (List.nodup_append.mp hnd').2.2 i₀ h i₀ (List.mem_cons_self ..) rfl
      have hi₂ : i₀ ∉ l₂ := (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).1
      have hd1 := activeDisjointFrom_singleton_of_notMem hi₁ op
      have hd2 := activeDisjointFrom_singleton_of_notMem hi₂ op
      have hd12 : ActiveDisjointFrom ({i₀} : Finset K) (encodeStaticAct l₁ op ++ encodeStaticAct l₂ op) :=
        fun p hp => by rcases List.mem_append.mp hp with h | h; exact hd1 p h; exact hd2 p h
      have he1 : encodeStaticAct order op = encodeStaticAct l₁ op ++ encodeStaticAct l₂ op := by
        rw [hord, encodeStaticAct_split, if_pos ho]; simp
      have he2 : encodeStaticAct order (Function.update op i₀ .proj1) =
          encodeStaticAct l₁ op ++ ({i₀}, .proj1) :: encodeStaticAct l₂ op := by
        rw [hord, encodeStaticAct_split, encodeStaticAct_update_notMem hi₁,
          encodeStaticAct_update_notMem hi₂]; simp [Function.update]
      dsimp only [enc]; rw [he1, he2]
      exact Relation.ReflTransGen.head
        (DynBlockOpSwapStep.insProj1 sK sW mask _ {i₀} hd12 (fun i hi => by rw [Finset.mem_singleton.mp hi]; exact hm))
        (dyn_bubble_from_head (encodeStaticAct l₁ op) (encodeStaticAct l₂ op) hd1)
    | remProj1 sK sW mask op i₀ hm ho =>
      rcases List.append_of_mem (hmem i₀) with ⟨l₁, l₂, hord⟩
      have hnd' : (l₁ ++ i₀ :: l₂).Nodup := hord ▸ hnd
      have hi₁ : i₀ ∉ l₁ := fun h =>
        (List.nodup_append.mp hnd').2.2 i₀ h i₀ (List.mem_cons_self ..) rfl
      have hi₂ : i₀ ∉ l₂ := (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).1
      have hd1 := activeDisjointFrom_singleton_of_notMem hi₁ op
      have hd2 := activeDisjointFrom_singleton_of_notMem hi₂ op
      have hd12 : ActiveDisjointFrom ({i₀} : Finset K) (encodeStaticAct l₁ op ++ encodeStaticAct l₂ op) :=
        fun p hp => by rcases List.mem_append.mp hp with h | h; exact hd1 p h; exact hd2 p h
      have he1 : encodeStaticAct order op =
          encodeStaticAct l₁ op ++ ({i₀}, .proj1) :: encodeStaticAct l₂ op := by
        rw [hord, encodeStaticAct_split, ho]; simp
      have he2 : encodeStaticAct order (Function.update op i₀ .free) =
          encodeStaticAct l₁ op ++ encodeStaticAct l₂ op := by
        rw [hord, encodeStaticAct_split, encodeStaticAct_update_notMem hi₁,
          encodeStaticAct_update_notMem hi₂]; simp [Function.update]
      dsimp only [enc]; rw [he1, he2]
      exact Relation.ReflTransGen.tail
        (dyn_bubble_to_head (encodeStaticAct l₁ op) (encodeStaticAct l₂ op) hd1)
        (DynBlockOpSwapStep.remProj1 sK sW mask _ {i₀} hd12 (fun i hi => by rw [Finset.mem_singleton.mp hi]; exact hm))
    | insProj2 sK sW mask op i₀ hm ho =>
      rcases List.append_of_mem (hmem i₀) with ⟨l₁, l₂, hord⟩
      have hnd' : (l₁ ++ i₀ :: l₂).Nodup := hord ▸ hnd
      have hi₁ : i₀ ∉ l₁ := fun h =>
        (List.nodup_append.mp hnd').2.2 i₀ h i₀ (List.mem_cons_self ..) rfl
      have hi₂ : i₀ ∉ l₂ := (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).1
      have hd1 := activeDisjointFrom_singleton_of_notMem hi₁ op
      have hd2 := activeDisjointFrom_singleton_of_notMem hi₂ op
      have hd12 : ActiveDisjointFrom ({i₀} : Finset K) (encodeStaticAct l₁ op ++ encodeStaticAct l₂ op) :=
        fun p hp => by rcases List.mem_append.mp hp with h | h; exact hd1 p h; exact hd2 p h
      have he1 : encodeStaticAct order op = encodeStaticAct l₁ op ++ encodeStaticAct l₂ op := by
        rw [hord, encodeStaticAct_split, if_pos ho]; simp
      have he2 : encodeStaticAct order (Function.update op i₀ .proj2) =
          encodeStaticAct l₁ op ++ ({i₀}, .proj2) :: encodeStaticAct l₂ op := by
        rw [hord, encodeStaticAct_split, encodeStaticAct_update_notMem hi₁,
          encodeStaticAct_update_notMem hi₂]; simp [Function.update]
      dsimp only [enc]; rw [he1, he2]
      exact Relation.ReflTransGen.head
        (DynBlockOpSwapStep.insProj2 sK sW mask _ {i₀} hd12 (fun i hi => by rw [Finset.mem_singleton.mp hi]; exact hm))
        (dyn_bubble_from_head (encodeStaticAct l₁ op) (encodeStaticAct l₂ op) hd1)
    | remProj2 sK sW mask op i₀ hm ho =>
      rcases List.append_of_mem (hmem i₀) with ⟨l₁, l₂, hord⟩
      have hnd' : (l₁ ++ i₀ :: l₂).Nodup := hord ▸ hnd
      have hi₁ : i₀ ∉ l₁ := fun h =>
        (List.nodup_append.mp hnd').2.2 i₀ h i₀ (List.mem_cons_self ..) rfl
      have hi₂ : i₀ ∉ l₂ := (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).1
      have hd1 := activeDisjointFrom_singleton_of_notMem hi₁ op
      have hd2 := activeDisjointFrom_singleton_of_notMem hi₂ op
      have hd12 : ActiveDisjointFrom ({i₀} : Finset K) (encodeStaticAct l₁ op ++ encodeStaticAct l₂ op) :=
        fun p hp => by rcases List.mem_append.mp hp with h | h; exact hd1 p h; exact hd2 p h
      have he1 : encodeStaticAct order op =
          encodeStaticAct l₁ op ++ ({i₀}, .proj2) :: encodeStaticAct l₂ op := by
        rw [hord, encodeStaticAct_split, ho]; simp
      have he2 : encodeStaticAct order (Function.update op i₀ .free) =
          encodeStaticAct l₁ op ++ encodeStaticAct l₂ op := by
        rw [hord, encodeStaticAct_split, encodeStaticAct_update_notMem hi₁,
          encodeStaticAct_update_notMem hi₂]; simp [Function.update]
      dsimp only [enc]; rw [he1, he2]
      exact Relation.ReflTransGen.tail
        (dyn_bubble_to_head (encodeStaticAct l₁ op) (encodeStaticAct l₂ op) hd1)
        (DynBlockOpSwapStep.remProj2 sK sW mask _ {i₀} hd12 (fun i hi => by rw [Finset.mem_singleton.mp hi]; exact hm))
    | swapP1L sK mask op i₀ hi₀ ho =>
      rcases List.append_of_mem (hmem i₀) with ⟨l₁, l₂, hord⟩
      have hnd' : (l₁ ++ i₀ :: l₂).Nodup := hord ▸ hnd
      have hi₁ : i₀ ∉ l₁ := fun h =>
        (List.nodup_append.mp hnd').2.2 i₀ h i₀ (List.mem_cons_self ..) rfl
      have hi₂ : i₀ ∉ l₂ := (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).1
      have hd1 := activeDisjointFrom_singleton_of_notMem hi₁ op
      have hd2 := activeDisjointFrom_singleton_of_notMem hi₂ op
      have hd12 : ActiveDisjointFrom ({i₀} : Finset K) (encodeStaticAct l₁ op ++ encodeStaticAct l₂ op) :=
        fun p hp => by rcases List.mem_append.mp hp with h | h; exact hd1 p h; exact hd2 p h
      have he1 : encodeStaticAct order op =
          encodeStaticAct l₁ op ++ ({i₀}, .proj1) :: encodeStaticAct l₂ op := by
        rw [hord, encodeStaticAct_split, ho]; simp
      have he2 : encodeStaticAct order (Function.update op i₀ .leftFact) =
          encodeStaticAct l₁ op ++ ({i₀}, .leftFact) :: encodeStaticAct l₂ op := by
        rw [hord, encodeStaticAct_split, encodeStaticAct_update_notMem hi₁,
          encodeStaticAct_update_notMem hi₂]; simp [Function.update]
      dsimp only [enc]; rw [he1, he2]
      exact (dyn_bubble_to_head (encodeStaticAct l₁ op) (encodeStaticAct l₂ op) hd1).trans
        (Relation.ReflTransGen.head (DynBlockOpSwapStep.swapP1L sK mask _ {i₀} hi₀ hd12)
          (dyn_bubble_from_head (encodeStaticAct l₁ op) (encodeStaticAct l₂ op) hd1))
    | swapLP1 sK mask op i₀ hi₀ ho =>
      rcases List.append_of_mem (hmem i₀) with ⟨l₁, l₂, hord⟩
      have hnd' : (l₁ ++ i₀ :: l₂).Nodup := hord ▸ hnd
      have hi₁ : i₀ ∉ l₁ := fun h =>
        (List.nodup_append.mp hnd').2.2 i₀ h i₀ (List.mem_cons_self ..) rfl
      have hi₂ : i₀ ∉ l₂ := (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).1
      have hd1 := activeDisjointFrom_singleton_of_notMem hi₁ op
      have hd2 := activeDisjointFrom_singleton_of_notMem hi₂ op
      have hd12 : ActiveDisjointFrom ({i₀} : Finset K) (encodeStaticAct l₁ op ++ encodeStaticAct l₂ op) :=
        fun p hp => by rcases List.mem_append.mp hp with h | h; exact hd1 p h; exact hd2 p h
      have he1 : encodeStaticAct order op =
          encodeStaticAct l₁ op ++ ({i₀}, .leftFact) :: encodeStaticAct l₂ op := by
        rw [hord, encodeStaticAct_split, ho]; simp
      have he2 : encodeStaticAct order (Function.update op i₀ .proj1) =
          encodeStaticAct l₁ op ++ ({i₀}, .proj1) :: encodeStaticAct l₂ op := by
        rw [hord, encodeStaticAct_split, encodeStaticAct_update_notMem hi₁,
          encodeStaticAct_update_notMem hi₂]; simp [Function.update]
      dsimp only [enc]; rw [he1, he2]
      exact (dyn_bubble_to_head (encodeStaticAct l₁ op) (encodeStaticAct l₂ op) hd1).trans
        (Relation.ReflTransGen.head (DynBlockOpSwapStep.swapLP1 sK mask _ {i₀} hi₀ hd12)
          (dyn_bubble_from_head (encodeStaticAct l₁ op) (encodeStaticAct l₂ op) hd1))
    | swapQ2R sK mask op i₀ hi₀ ho =>
      rcases List.append_of_mem (hmem i₀) with ⟨l₁, l₂, hord⟩
      have hnd' : (l₁ ++ i₀ :: l₂).Nodup := hord ▸ hnd
      have hi₁ : i₀ ∉ l₁ := fun h =>
        (List.nodup_append.mp hnd').2.2 i₀ h i₀ (List.mem_cons_self ..) rfl
      have hi₂ : i₀ ∉ l₂ := (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).1
      have hd1 := activeDisjointFrom_singleton_of_notMem hi₁ op
      have hd2 := activeDisjointFrom_singleton_of_notMem hi₂ op
      have hd12 : ActiveDisjointFrom ({i₀} : Finset K) (encodeStaticAct l₁ op ++ encodeStaticAct l₂ op) :=
        fun p hp => by rcases List.mem_append.mp hp with h | h; exact hd1 p h; exact hd2 p h
      have he1 : encodeStaticAct order op =
          encodeStaticAct l₁ op ++ ({i₀}, .proj2) :: encodeStaticAct l₂ op := by
        rw [hord, encodeStaticAct_split, ho]; simp
      have he2 : encodeStaticAct order (Function.update op i₀ .rightFact) =
          encodeStaticAct l₁ op ++ ({i₀}, .rightFact) :: encodeStaticAct l₂ op := by
        rw [hord, encodeStaticAct_split, encodeStaticAct_update_notMem hi₁,
          encodeStaticAct_update_notMem hi₂]; simp [Function.update]
      dsimp only [enc]; rw [he1, he2]
      exact (dyn_bubble_to_head (encodeStaticAct l₁ op) (encodeStaticAct l₂ op) hd1).trans
        (Relation.ReflTransGen.head (DynBlockOpSwapStep.swapQ2R sK mask _ {i₀} hi₀ hd12)
          (dyn_bubble_from_head (encodeStaticAct l₁ op) (encodeStaticAct l₂ op) hd1))
    | swapRQ2 sK mask op i₀ hi₀ ho =>
      rcases List.append_of_mem (hmem i₀) with ⟨l₁, l₂, hord⟩
      have hnd' : (l₁ ++ i₀ :: l₂).Nodup := hord ▸ hnd
      have hi₁ : i₀ ∉ l₁ := fun h =>
        (List.nodup_append.mp hnd').2.2 i₀ h i₀ (List.mem_cons_self ..) rfl
      have hi₂ : i₀ ∉ l₂ := (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).1
      have hd1 := activeDisjointFrom_singleton_of_notMem hi₁ op
      have hd2 := activeDisjointFrom_singleton_of_notMem hi₂ op
      have hd12 : ActiveDisjointFrom ({i₀} : Finset K) (encodeStaticAct l₁ op ++ encodeStaticAct l₂ op) :=
        fun p hp => by rcases List.mem_append.mp hp with h | h; exact hd1 p h; exact hd2 p h
      have he1 : encodeStaticAct order op =
          encodeStaticAct l₁ op ++ ({i₀}, .rightFact) :: encodeStaticAct l₂ op := by
        rw [hord, encodeStaticAct_split, ho]; simp
      have he2 : encodeStaticAct order (Function.update op i₀ .proj2) =
          encodeStaticAct l₁ op ++ ({i₀}, .proj2) :: encodeStaticAct l₂ op := by
        rw [hord, encodeStaticAct_split, encodeStaticAct_update_notMem hi₁,
          encodeStaticAct_update_notMem hi₂]; simp [Function.update]
      dsimp only [enc]; rw [he1, he2]
      exact (dyn_bubble_to_head (encodeStaticAct l₁ op) (encodeStaticAct l₂ op) hd1).trans
        (Relation.ReflTransGen.head (DynBlockOpSwapStep.swapRQ2 sK mask _ {i₀} hi₀ hd12)
          (dyn_bubble_from_head (encodeStaticAct l₁ op) (encodeStaticAct l₂ op) hd1))
  have hmain : ∀ {st₁ st₂ : BlockOpState K},
      Relation.ReflTransGen (BlockOpSwapStep ℱ) st₁ st₂ →
      Relation.ReflTransGen (DynBlockOpSwapStep ℱ) (enc st₁) (enc st₂) := by
    intro st₁ st₂ hp
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact ih.trans (hstep_sim hs)
  simpa [enc, hfree_nil] using hmain hpath

end EmbedStatic

end DynBlockOpSwap

/-! ### Part 2: Semi-Markovian ADMG Lifting & Grand Unified Level-9 Calculus (`TNGenInvL9Derivable`) -/

section ADMGDynBlockOpSwap

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

private def patchD {D : ObsDomain V} (S : Finset V) (x : ∀ v : S, D.Dom v.val)
    (obs : ObsAssign D) : ObsAssign D :=
  fun v => if h : v ∈ S then x ⟨v, h⟩ else obs v

private lemma patchD_notMem {D : ObsDomain V} {S : Finset V}
    (x : ∀ v : S, D.Dom v.val) (obs : ObsAssign D) {w : V} (hw : w ∉ S) :
    patchD S x obs w = obs w := by simp [patchD, hw]

private lemma apply_dep_eqD {D : ObsDomain V} {K : Type} {S : Finset K} {I : K → Finset V}
    (x : ∀ i : S, ∀ v : I i.val, D.Dom v.val) {v : V} {j i : S}
    (heq : j = i) (hj : v ∈ I j.val) (hi : v ∈ I i.val) :
    x j ⟨v, hj⟩ = x i ⟨v, hi⟩ := by subst heq; rfl

private noncomputable def patchBiUnionD {D : ObsDomain V} {K : Type} [DecidableEq K]
    (S : Finset K) (I : K → Finset V)
    (_hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I i) (I j))
    (x : ∀ i : S, ∀ v : I i.val, D.Dom v.val) (obs : ObsAssign D) : ObsAssign D :=
  fun v =>
    if h : ∃ i : S, v ∈ I i.val then
      x (Classical.choose h) ⟨v, Classical.choose_spec h⟩
    else obs v

private lemma patchBiUnionD_mem {D : ObsDomain V} {K : Type} [DecidableEq K]
    {S : Finset K} {I : K → Finset V}
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I i) (I j))
    (x : ∀ i : S, ∀ v : I i.val, D.Dom v.val) (obs : ObsAssign D)
    {i : K} (hi : i ∈ S) {v : V} (hv : v ∈ I i) :
    patchBiUnionD S I hdisj x obs v = x ⟨i, hi⟩ ⟨v, hv⟩ := by
  unfold patchBiUnionD
  have hex : ∃ j : S, v ∈ I j.val := ⟨⟨i, hi⟩, hv⟩
  rw [dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  have heq : Classical.choose hex = ⟨i, hi⟩ := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj _ (Classical.choose hex).2 _ hi (fun h => hne (Subtype.ext h))) hspec hv
  exact apply_dep_eqD x heq hspec hv

private lemma patchBiUnionD_notMem {D : ObsDomain V} {K : Type} [DecidableEq K]
    {S : Finset K} {I : K → Finset V}
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I i) (I j))
    (x : ∀ i : S, ∀ v : I i.val, D.Dom v.val) (obs : ObsAssign D)
    {v : V} (hv : v ∉ S.biUnion I) :
    patchBiUnionD S I hdisj x obs v = obs v := by
  unfold patchBiUnionD
  have hno : ¬ ∃ j : S, v ∈ I j.val := by
    rintro ⟨j, hj⟩; exact hv (Finset.mem_biUnion.mpr ⟨j.val, j.2, hj⟩)
  rw [dite_eq_right hno]

private lemma QXY_sum_patchD {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel G D) (X Y : Finset V) (obs : ObsAssign D) :
    M.QXY X Y obs =
      ∑ x : (∀ v : (Finset.univ \ (X ∪ Y) : Finset V), D.Dom v.val),
        M.Q (Finset.univ \ Y) (patchD (Finset.univ \ (X ∪ Y)) x obs) := by
  unfold CausalModel.QXY
  refine Finset.sum_bij (fun o' _ v => o' v.val) (fun _ _ => Finset.mem_univ _)
    (fun o₁ ho₁ o₂ ho₂ heq => by
      funext v; by_cases hv : v ∈ X ∪ Y
      · exact ((Finset.mem_filter.mp ho₁).2 v hv).trans ((Finset.mem_filter.mp ho₂).2 v hv).symm
      · exact congrFun heq ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩)
    (fun x _ => ⟨patchD (Finset.univ \ (X ∪ Y)) x obs,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => by simp [patchD, hv]⟩,
      funext fun v => by simp [patchD, v.2]⟩)
    (fun o' ho' => by
      congr 1; funext v; by_cases hv : v ∈ Finset.univ \ (X ∪ Y)
      · simp [patchD, hv]
      · simp only [patchD, hv, ↓reduceDIte]
        have hvXY : v ∈ X ∪ Y := by
          by_contra hnot; exact hv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩)
        exact (Finset.mem_filter.mp ho').2 v hvXY)

private def equivSubD (D : ObsDomain V) {S₁ S₂ : Finset V} (h : S₁ = S₂) :
    (∀ v : S₁, D.Dom v.val) ≃ (∀ v : S₂, D.Dom v.val) where
  toFun x v := x ⟨v.val, h ▸ v.2⟩
  invFun y v := y ⟨v.val, h.symm ▸ v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma patchD_equivSub {D : ObsDomain V} {S₁ S₂ : Finset V} (h : S₁ = S₂)
    (y : ∀ v : S₂, D.Dom v.val) (obs : ObsAssign D) :
    patchD S₁ ((equivSubD D h).symm y) obs = patchD S₂ y obs := by subst h; rfl

private def splitDisjD {D : ObsDomain V} {A B : Finset V} (hAB : Disjoint A B) :
    (∀ v : (A ∪ B : Finset V), D.Dom v.val) ≃
      (∀ v : A, D.Dom v.val) × (∀ v : B, D.Dom v.val) where
  toFun x := (fun v => x ⟨v.val, Finset.mem_union_left B v.2⟩,
              fun v => x ⟨v.val, Finset.mem_union_right A v.2⟩)
  invFun p v := if h : v.val ∈ A then p.1 ⟨v.val, h⟩
                else p.2 ⟨v.val, (Finset.mem_union.mp v.2).resolve_left h⟩
  left_inv x := by funext v; dsimp only; by_cases h : v.val ∈ A <;> simp [h]
  right_inv p := by
    apply Prod.ext
    · funext v; simp [v.2]
    · funext v; have h : v.val ∉ A := Finset.disjoint_right.mp hAB v.2; simp [h]

private lemma patchD_union {D : ObsDomain V} {A B : Finset V} (hAB : Disjoint A B)
    (xA : ∀ v : A, D.Dom v.val) (xB : ∀ v : B, D.Dom v.val) (obs : ObsAssign D) :
    patchD (A ∪ B) ((splitDisjD hAB).symm (xA, xB)) obs = patchD A xA (patchD B xB obs) := by
  funext v; by_cases hvA : v ∈ A
  · simp [patchD, splitDisjD, hvA]
  · by_cases hvB : v ∈ B <;> simp [patchD, splitDisjD, hvA, hvB]

private noncomputable def splitBiUnionD {D : ObsDomain V} {K : Type} [DecidableEq K]
    (S : Finset K) (I : K → Finset V)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I i) (I j)) :
    (∀ v : (S.biUnion I : Finset V), D.Dom v.val) ≃
      (∀ i : S, ∀ v : I i.val, D.Dom v.val) where
  toFun x i v := x ⟨v.val, Finset.mem_biUnion.mpr ⟨i.val, i.2, v.2⟩⟩
  invFun y v :=
    let hex : ∃ i : S, v.val ∈ I i.val := by
      rcases Finset.mem_biUnion.mp v.2 with ⟨i, hi, hv⟩; exact ⟨⟨i, hi⟩, hv⟩
    y (Classical.choose hex) ⟨v.val, Classical.choose_spec hex⟩
  left_inv _ := by funext v; rfl
  right_inv y := by
    funext i v; dsimp only
    have hex : ∃ j : S, v.val ∈ I j.val := ⟨i, v.2⟩
    have hspec := Classical.choose_spec hex
    have heq : Classical.choose hex = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj _ (Classical.choose hex).2 _ i.2 (fun h => hne (Subtype.ext h))) hspec v.2
    exact apply_dep_eqD y heq hspec v.2

private lemma patchD_biUnion {D : ObsDomain V} {K : Type} [DecidableEq K]
    (S : Finset K) (I : K → Finset V)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I i) (I j))
    (y : ∀ i : S, ∀ v : I i.val, D.Dom v.val) (obs : ObsAssign D) :
    patchD (S.biUnion I) ((splitBiUnionD S I hdisj).symm y) obs = patchBiUnionD S I hdisj y obs := by
  funext v; by_cases hv : v ∈ S.biUnion I
  · rcases Finset.mem_biUnion.mp hv with ⟨i, hi, hvi⟩
    rw [patchBiUnionD_mem hdisj y obs hi hvi]
    simp only [patchD, hv, ↓reduceDIte, splitBiUnionD]
    have hex : ∃ j : S, v ∈ I j.val := ⟨⟨i, hi⟩, hvi⟩
    have hspec := Classical.choose_spec hex
    have heq : Classical.choose hex = ⟨i, hi⟩ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj _ (Classical.choose hex).2 _ hi (fun h => hne (Subtype.ext h))) hspec hvi
    exact apply_dep_eqD y heq hspec hvi
  · rw [patchBiUnionD_notMem hdisj y obs hv]; simp [patchD, hv]

private lemma Q_biUnion_pairwiseD {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {K : Type} [DecidableEq K] (M : CausalModel G D) (S : Finset K) (F : K → Finset V)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (F i) (F j))
    (hlat : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → NoCrossLatent G (F i) (F j))
    (obs : ObsAssign D) :
    M.Q (S.biUnion F) obs = ∏ i ∈ S, M.Q (F i) obs := by
  induction S using Finset.induction_on with
  | empty => simp [M.Q_empty]
  | @insert a S ha ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert ha]
    have hd : Disjoint (F a) (S.biUnion F) :=
      Finset.disjoint_left.mpr fun v hva hvS => by
        rcases Finset.mem_biUnion.mp hvS with ⟨j, hj, hvj⟩
        exact Finset.disjoint_left.mp (hdisj a (Finset.mem_insert_self a S) j
          (Finset.mem_insert_of_mem hj) (fun h => ha (h ▸ hj))) hva hvj
    have hl : NoCrossLatent G (F a) (S.biUnion F) := by
      rintro u ⟨h1, w, hw, huw⟩
      rcases Finset.mem_biUnion.mp hw with ⟨j, hj, hwj⟩
      exact hlat a (Finset.mem_insert_self a S) j (Finset.mem_insert_of_mem hj)
        (fun h => ha (h ▸ hj)) u ⟨h1, w, hwj, huw⟩
    rw [M.Q_union_of_no_cross_confounder hd hl,
      ih (fun i hi j hj => hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
        (fun i hi j hj => hlat i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))]

private lemma Q_dep_interD {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel G D) {B Msum R : Finset V}
    (hsub : (B ∪ paSet G B) ∩ Msum ⊆ R) {o₁ o₂ : ObsAssign D}
    (hag : AgreeOn (R ∪ (Finset.univ \ Msum)) o₁ o₂) :
    M.Q B o₁ = M.Q B o₂ := by
  apply Q_dep M B o₁ o₂; intro v hv
  by_cases hvM : v ∈ Msum
  · exact hag v (Finset.mem_union_left _ (hsub (Finset.mem_inter.mpr ⟨hv, hvM⟩)))
  · exact hag v (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvM⟩))

private lemma sdiff_sdiff_union_complD {A B : Finset V} (h : A ⊆ B) :
    Finset.univ \ ((B \ A) ∪ (Finset.univ \ B)) = A := by
  ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or, not_not]
  constructor
  · rintro ⟨h1, hvB⟩; by_contra hvA; exact h1 ⟨hvB, hvA⟩
  · intro hvA; exact ⟨fun h1 => h1.2 hvA, h hvA⟩

set_option maxHeartbeats 600000 in
/-- **HEADLINE THEOREM 2 — Semi-Markovian ADMG Dynamic-Partition Block Operator-Swap
(`admgDynBlockOpSwap_PGIdentifiable`):**
Lifts `tensorDynBlockOpSwap_eq` to ANY finite semi-Markovian ADMG `G`! -/
theorem admgDynBlockOpSwap_PGIdentifiable
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {K : Type} [Fintype K] [DecidableEq K]
    {X_T P_T F_A F_W I_A I_W : Finset V} {F I : K → Finset V}
    (ℱ : Finset (Finset K))
    (_hX_sub : X_T ⊆ P_T)
    (hF_part : F_A ∪ Finset.univ.biUnion F ∪ F_W = P_T)
    (hFA_F : ∀ i, Disjoint F_A (F i))
    (hFA_FW : Disjoint F_A F_W)
    (hF_F : ∀ i j, i ≠ j → Disjoint (F i) (F j))
    (hF_FW : ∀ i, Disjoint (F i) F_W)
    (hlat_FA_F : ∀ i, NoCrossLatent G F_A (F i))
    (hlat_FA_FW : NoCrossLatent G F_A F_W)
    (hlat_F_F : ∀ i j, i ≠ j → NoCrossLatent G (F i) (F j))
    (hlat_F_FW : ∀ i, NoCrossLatent G (F i) F_W)
    (hI_part : I_A ∪ Finset.univ.biUnion I ∪ I_W = P_T \ X_T)
    (hIA_I : ∀ i, Disjoint I_A (I i))
    (hIA_IW : Disjoint I_A I_W)
    (hI_I : ∀ i j, i ≠ j → Disjoint (I i) (I j))
    (hI_IW : ∀ i, Disjoint (I i) I_W)
    (hIA_sub_PK : I_A ⊆ F_A ∪ Finset.univ.biUnion F)
    (hI_sub_PS : ∀ i, I i ⊆ F i ∪ F_W)
    (hIW_sub_FW : I_W ⊆ F_W)
    (hdep_FA : (F_A ∪ paSet G F_A) ∩ (P_T \ X_T) ⊆ I_A)
    (hdep_Fi : ∀ i, (F i ∪ paSet G (F i)) ∩ (P_T \ X_T) ⊆ I_A ∪ I i)
    (hdep_FW : (F_W ∪ paSet G F_W) ∩ (P_T \ X_T) ⊆ Finset.univ.biUnion I ∪ I_W)
    (hK_id : PGIdentifiable G 𝒟 ((F_A ∪ Finset.univ.biUnion F) \ I_A)
      (Finset.univ \ (F_A ∪ Finset.univ.biUnion F)))
    (hX_id : ∀ S ∈ ℱ, PGIdentifiable G 𝒟 ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W))
      (Finset.univ \ (S.biUnion F ∪ F_W)))
    (hpath : Relation.ReflTransGen (DynBlockOpSwapStep ℱ)
      ⟨false, false, fun _ => false, []⟩
      ⟨true, true, fun _ => true, []⟩) :
    PGIdentifiable G 𝒟 X_T (Finset.univ \ P_T) := by
  set Fall : Finset V := Finset.univ.biUnion F
  set Iall : Finset V := Finset.univ.biUnion I
  set Msum : Finset V := P_T \ X_T
  have hFA_disj_Fall : Disjoint F_A Fall :=
    Finset.disjoint_right.mpr fun v hv hvA => by
      rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
      exact Finset.disjoint_left.mp (hFA_F i) hvA hvi
  have hFall_disj_FW : Disjoint Fall F_W :=
    Finset.disjoint_left.mpr fun v hv hvW => by
      rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
      exact Finset.disjoint_left.mp (hF_FW i) hvi hvW
  have hIA_disj_Iall : Disjoint I_A Iall :=
    Finset.disjoint_right.mpr fun v hv hvA => by
      rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
      exact Finset.disjoint_left.mp (hIA_I i) hvA hvi
  have hIall_disj_IW : Disjoint Iall I_W :=
    Finset.disjoint_left.mpr fun v hv hvW => by
      rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
      exact Finset.disjoint_left.mp (hI_IW i) hvi hvW
  have hIA_sub_M : I_A ⊆ Msum := by
    rw [← hI_part]; exact Finset.subset_union_left.trans Finset.subset_union_left
  have hIall_sub_M : Iall ⊆ Msum := by
    rw [← hI_part]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have hI_sub_M : ∀ i, I i ⊆ Msum := fun i =>
    (Finset.subset_biUnion_of_mem I (Finset.mem_univ i)).trans hIall_sub_M
  have hIW_sub_M : I_W ⊆ Msum := by rw [← hI_part]; exact Finset.subset_union_right
  have hII_disj' : ∀ i ∈ (Finset.univ : Finset K), ∀ j ∈ (Finset.univ : Finset K),
      i ≠ j → Disjoint (I i) (I j) := fun i _ j _ h => hI_I i j h
  have hQ_PK : ∀ {Dom : ObsDomain V} (M' : CausalModel G Dom) (o : ObsAssign Dom),
      M'.Q (F_A ∪ Fall) o = M'.Q F_A o * ∏ i : K, M'.Q (F i) o := by
    intro Dom M' o
    have hl : NoCrossLatent G F_A Fall := by
      rintro u ⟨h1, w, hw, huw⟩
      rcases Finset.mem_biUnion.mp hw with ⟨i, _, hwi⟩
      exact hlat_FA_F i u ⟨h1, w, hwi, huw⟩
    rw [M'.Q_union_of_no_cross_confounder hFA_disj_Fall hl,
      Q_biUnion_pairwiseD M' Finset.univ F (fun i _ j _ h => hF_F i j h)
        (fun i _ j _ h => hlat_F_F i j h)]
  have hQ_PT : ∀ {Dom : ObsDomain V} (M' : CausalModel G Dom) (o : ObsAssign Dom),
      M'.Q P_T o = (M'.Q F_A o * ∏ i : K, M'.Q (F i) o) * M'.Q F_W o := by
    intro Dom M' o
    rw [← hF_part]
    have hd : Disjoint (F_A ∪ Fall) F_W := Finset.disjoint_union_left.mpr ⟨hFA_FW, hFall_disj_FW⟩
    have hl : NoCrossLatent G (F_A ∪ Fall) F_W := by
      rintro u ⟨⟨a, ha, hua⟩, h2⟩
      rcases Finset.mem_union.mp ha with haA | haF
      · exact hlat_FA_FW u ⟨⟨a, haA, hua⟩, h2⟩
      · rcases Finset.mem_biUnion.mp haF with ⟨i, _, hai⟩
        exact hlat_F_FW i u ⟨⟨a, hai, hua⟩, h2⟩
    rw [M'.Q_union_of_no_cross_confounder hd hl, hQ_PK]
  have hQ_PS : ∀ {Dom : ObsDomain V} (M' : CausalModel G Dom) (S : Finset K) (o : ObsAssign Dom),
      M'.Q (S.biUnion F ∪ F_W) o = (∏ i ∈ S, M'.Q (F i) o) * M'.Q F_W o := by
    intro Dom M' S o
    have hd : Disjoint (S.biUnion F) F_W :=
      Finset.disjoint_left.mpr fun v hv hvW => by
        rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
        exact Finset.disjoint_left.mp (hF_FW i) hvi hvW
    have hl : NoCrossLatent G (S.biUnion F) F_W := by
      rintro u ⟨⟨a, ha, hua⟩, h2⟩
      rcases Finset.mem_biUnion.mp ha with ⟨i, _, hai⟩
      exact hlat_F_FW i u ⟨⟨a, hai, hua⟩, h2⟩
    rw [M'.Q_union_of_no_cross_confounder hd hl,
      Q_biUnion_pairwiseD M' S F (fun i _ j _ h => hF_F i j h) (fun i _ j _ h => hlat_F_F i j h)]
  intro Dom M₁ M₂ hpos₁ hpos₂ heq obs
  let T_A := ∀ v : I_A, Dom.Dom v.val
  let T_I : K → Type := fun i => ∀ v : I i, Dom.Dom v.val
  let T_W := ∀ v : I_W, Dom.Dom v.val
  let patchI : (∀ i : K, T_I i) → ObsAssign Dom → ObsAssign Dom :=
    fun b o => patchBiUnionD Finset.univ I hII_disj' (fun i => b i.val) o
  let p_fn : CausalModel G Dom → T_A → ℝ := fun M' a => M'.Q F_A (patchD I_A a obs)
  let B_fn : CausalModel G Dom → ∀ i : K, T_A → T_I i → ℝ :=
    fun M' i a bi => M'.Q (F i) (patchD I_A a (patchD (I i) bi obs))
  let W_fn : CausalModel G Dom → (∀ i : K, T_I i) → ℝ :=
    fun M' b => ∑ xw : T_W, M'.Q F_W (patchD I_W xw (patchI b obs))
  have hK_sem := hK_id Dom M₁ M₂ hpos₁ hpos₂ heq
  have hK_eq : ∀ b : (∀ i : K, T_I i),
      (∑ a : T_A, p_fn M₁ a * ∏ i : K, B_fn M₁ i a (b i)) =
      (∑ a : T_A, p_fn M₂ a * ∏ i : K, B_fn M₂ i a (b i)) := by
    intro b
    have hK_eval : ∀ (M' : CausalModel G Dom),
        M'.QXY ((F_A ∪ Fall) \ I_A) (Finset.univ \ (F_A ∪ Fall)) (patchI b obs) =
        ∑ a : T_A, p_fn M' a * ∏ i : K, B_fn M' i a (b i) := by
      intro M'
      rw [QXY_sum_patchD]
      have hset1 : Finset.univ \ (((F_A ∪ Fall) \ I_A) ∪ (Finset.univ \ (F_A ∪ Fall))) = I_A :=
        sdiff_sdiff_union_complD hIA_sub_PK
      have hset2 : Finset.univ \ (Finset.univ \ (F_A ∪ Fall)) = F_A ∪ Fall := by ext v; simp
      rw [hset2, ← Equiv.sum_comp (equivSubD Dom hset1).symm]
      apply Finset.sum_congr rfl; intro a _
      rw [patchD_equivSub hset1, hQ_PK]
      have hA_e : M'.Q F_A (patchD I_A a (patchI b obs)) = p_fn M' a := by
        apply Q_dep_interD M' hdep_FA; intro v hv
        rcases Finset.mem_union.mp hv with hvA | hvOut
        · simp [patchD, hvA]
        · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
          have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
          have hvNotI : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
          simp [patchD, hvNotA, patchI, patchBiUnionD_notMem _ _ _ hvNotI]
      have hB_e : ∀ i : K, M'.Q (F i) (patchD I_A a (patchI b obs)) = B_fn M' i a (b i) := by
        intro i; apply Q_dep_interD M' (hdep_Fi i); intro v hv
        rcases Finset.mem_union.mp hv with hvAI | hvOut
        · rcases Finset.mem_union.mp hvAI with hvA | hvIi
          · simp [patchD, hvA]
          · have hvNotA : v ∉ I_A := Finset.disjoint_right.mp (hIA_I i) hvIi
            rw [patchD_notMem _ _ hvNotA]; simp only [patchD, hvNotA, hvIi, ↓reduceDIte]
            exact patchBiUnionD_mem hII_disj' (fun j => b j.val) obs (Finset.mem_univ i) hvIi
        · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
          have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
          have hvNotIi : v ∉ I i := fun h => hvNotM (hI_sub_M i h)
          have hvNotI : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
          simp [patchD, hvNotA, hvNotIi, patchI, patchBiUnionD_notMem _ _ _ hvNotI]
      rw [hA_e]; congr 1; apply Finset.prod_congr rfl; intro i _; exact hB_e i
    rw [← hK_eval M₁, ← hK_eval M₂]; exact hK_sem (patchI b obs)
  have hX_eq : ∀ S ∈ ℱ, ∀ (a : T_A) (bR : ∀ i : (Finset.univ \ S : Finset K), T_I i),
      ∑ bS : (∀ i : S, T_I i), (∏ i : S, B_fn M₁ i.val a (bS i)) * W_fn M₁ (mergeSub S bS bR) =
      ∑ bS : (∀ i : S, T_I i), (∏ i : S, B_fn M₂ i.val a (bS i)) * W_fn M₂ (mergeSub S bS bR) := by
    intro S hS a bR
    have hX_sem := hX_id S hS Dom M₁ M₂ hpos₁ hpos₂ heq
    have hS_disj' : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I i) (I j) := fun i _ j _ h => hI_I i j h
    have hR_disj' : ∀ i ∈ (Finset.univ \ S : Finset K), ∀ j ∈ (Finset.univ \ S : Finset K),
        i ≠ j → Disjoint (I i) (I j) := fun i _ j _ h => hI_I i j h
    let o0 : ObsAssign Dom := patchD I_A a (patchBiUnionD (Finset.univ \ S) I hR_disj' bR obs)
    have hX_eval : ∀ (M' : CausalModel G Dom),
        M'.QXY ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) (Finset.univ \ (S.biUnion F ∪ F_W)) o0 =
        ∑ bS : (∀ i : S, T_I i), (∏ i : S, B_fn M' i.val a (bS i)) * W_fn M' (mergeSub S bS bR) := by
      intro M'
      rw [QXY_sum_patchD]
      have hSI_sub : S.biUnion I ∪ I_W ⊆ S.biUnion F ∪ F_W := by
        refine Finset.union_subset (Finset.biUnion_subset.mpr fun i hi => ?_)
          (hIW_sub_FW.trans Finset.subset_union_right)
        exact (hI_sub_PS i).trans (Finset.union_subset_union (Finset.subset_biUnion_of_mem F hi) le_rfl)
      have hset1 : Finset.univ \ (((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) ∪
          (Finset.univ \ (S.biUnion F ∪ F_W))) = S.biUnion I ∪ I_W :=
        sdiff_sdiff_union_complD hSI_sub
      have hset2 : Finset.univ \ (Finset.univ \ (S.biUnion F ∪ F_W)) = S.biUnion F ∪ F_W := by ext v; simp
      have hd_SI_IW : Disjoint (S.biUnion I) I_W :=
        Finset.disjoint_left.mpr fun v hvS hvW => by
          rcases Finset.mem_biUnion.mp hvS with ⟨i, _, hvi⟩
          exact Finset.disjoint_left.mp (hI_IW i) hvi hvW
      rw [hset2, ← Equiv.sum_comp (equivSubD Dom hset1).symm,
        ← Equiv.sum_comp (splitDisjD hd_SI_IW).symm, Fintype.sum_prod_type,
        ← Equiv.sum_comp (splitBiUnionD S I hS_disj').symm]
      apply Finset.sum_congr rfl; intro bS _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro xw _
      rw [patchD_equivSub hset1, patchD_union hd_SI_IW, patchD_biUnion S I hS_disj', hQ_PS,
        ← Finset.prod_coe_sort]
      have hB_e : ∀ i : S,
          M'.Q (F i.val) (patchBiUnionD S I hS_disj' bS (patchD I_W xw o0)) =
          B_fn M' i.val a (bS i) := by
        intro i; apply Q_dep_interD M' (hdep_Fi i.val); intro v hv
        rcases Finset.mem_union.mp hv with hvAI | hvOut
        · rcases Finset.mem_union.mp hvAI with hvA | hvIi
          · have hvNotSI : v ∉ S.biUnion I := fun h => by
              rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩
              exact Finset.disjoint_left.mp (hIA_I j) hvA hj
            have hvNotIW : v ∉ I_W := Finset.disjoint_left.mp hIA_IW hvA
            rw [patchBiUnionD_notMem _ _ _ hvNotSI, patchD_notMem _ _ hvNotIW]
            simp [o0, patchD, hvA]
          · have hvNotA : v ∉ I_A := Finset.disjoint_right.mp (hIA_I i.val) hvIi
            rw [patchBiUnionD_mem hS_disj' bS _ i.2 hvIi]
            simp [patchD, hvNotA, hvIi]
        · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
          have hvNotSI : v ∉ S.biUnion I := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hI_sub_M j hj)
          have hvNotIW : v ∉ I_W := fun h => hvNotM (hIW_sub_M h)
          have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
          have hvNotRI : v ∉ (Finset.univ \ S).biUnion I := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hI_sub_M j hj)
          have hvNotIi : v ∉ I i.val := fun h => hvNotM (hI_sub_M i.val h)
          rw [patchBiUnionD_notMem _ _ _ hvNotSI, patchD_notMem _ _ hvNotIW]
          simp [o0, patchD, hvNotA, hvNotIi, patchBiUnionD_notMem _ _ _ hvNotRI]
      have hW_e :
          M'.Q F_W (patchBiUnionD S I hS_disj' bS (patchD I_W xw o0)) =
          M'.Q F_W (patchD I_W xw (patchI (mergeSub S bS bR) obs)) := by
        apply Q_dep_interD M' hdep_FW; intro v hv
        rcases Finset.mem_union.mp hv with hvIW | hvOut
        · rcases Finset.mem_union.mp hvIW with hvIall | hvIW'
          · rcases Finset.mem_biUnion.mp hvIall with ⟨i, _, hvi⟩
            have hvNotIW : v ∉ I_W := Finset.disjoint_left.mp (hI_IW i) hvi
            have hvNotA : v ∉ I_A := Finset.disjoint_right.mp (hIA_I i) hvi
            rw [patchD_notMem _ _ hvNotIW]; dsimp only [patchI]
            rw [patchBiUnionD_mem hII_disj' _ obs (Finset.mem_univ i) hvi]
            by_cases hiS : i ∈ S
            · rw [patchBiUnionD_mem hS_disj' bS _ hiS hvi]; simp [mergeSub, hiS]
            · have hvNotSI : v ∉ S.biUnion I := fun h => by
                rcases Finset.mem_biUnion.mp h with ⟨j, hjS, hvj⟩
                exact Finset.disjoint_left.mp (hI_I j i (fun h => hiS (h ▸ hjS))) hvj hvi
              rw [patchBiUnionD_notMem _ _ _ hvNotSI, patchD_notMem _ _ hvNotIW]
              simp only [o0, patchD, hvNotA, ↓reduceDIte]
              have hiR : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩
              rw [patchBiUnionD_mem hR_disj' bR obs hiR hvi]; simp [mergeSub, hiS]
          · have hvNotSI : v ∉ S.biUnion I := fun h => by
              rcases Finset.mem_biUnion.mp h with ⟨j, _, hvj⟩
              exact Finset.disjoint_left.mp (hI_IW j) hvj hvIW'
            rw [patchBiUnionD_notMem _ _ _ hvNotSI]; simp [patchD, hvIW']
        · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
          have hvNotSI : v ∉ S.biUnion I := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hI_sub_M j hj)
          have hvNotIW : v ∉ I_W := fun h => hvNotM (hIW_sub_M h)
          have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
          have hvNotRI : v ∉ (Finset.univ \ S).biUnion I := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hI_sub_M j hj)
          have hvNotIall : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
          rw [patchBiUnionD_notMem _ _ _ hvNotSI, patchD_notMem _ _ hvNotIW]
          simp [o0, patchD, hvNotA, hvNotIW, patchI, patchBiUnionD_notMem _ _ _ hvNotRI,
            patchBiUnionD_notMem _ _ _ hvNotIall]
      rw [hW_e]; congr 1; apply Finset.prod_congr rfl; intro i _; exact hB_e i
    rw [← hX_eval M₁, ← hX_eval M₂]; exact hX_sem o0
  have hT_eval : ∀ (M' : CausalModel G Dom),
      M'.QXY X_T (Finset.univ \ P_T) obs =
      ∑ a : T_A, p_fn M' a * ∑ b : (∀ i : K, T_I i), (∏ i : K, B_fn M' i a (b i)) * W_fn M' b := by
    intro M'
    rw [QXY_sum_patchD]
    have hset1 : Finset.univ \ (X_T ∪ (Finset.univ \ P_T)) = I_A ∪ Iall ∪ I_W := by
      rw [hI_part]; ext v
      simp only [Msum, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or, not_not]
      tauto
    have hset2 : Finset.univ \ (Finset.univ \ P_T) = P_T := by ext v; simp
    have hd_AI_W : Disjoint (I_A ∪ Iall) I_W :=
      Finset.disjoint_union_left.mpr ⟨hIA_IW, hIall_disj_IW⟩
    rw [hset2, ← Equiv.sum_comp (equivSubD Dom hset1).symm,
      ← Equiv.sum_comp (splitDisjD hd_AI_W).symm, Fintype.sum_prod_type,
      ← Equiv.sum_comp (splitDisjD hIA_disj_Iall).symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    rw [← Equiv.sum_comp (splitBiUnionD Finset.univ I hII_disj').symm]
    let eU : (∀ i : K, T_I i) ≃ (∀ i : (Finset.univ : Finset K), T_I i.val) :=
      { toFun := fun b i => b i.val, invFun := fun b i => b ⟨i, Finset.mem_univ i⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp eU, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    dsimp only [W_fn]; rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro xw _
    rw [patchD_equivSub hset1, patchD_union hd_AI_W, patchD_union hIA_disj_Iall,
      patchD_biUnion Finset.univ I hII_disj', hQ_PT]
    have hA_e : M'.Q F_A (patchD I_A a (patchBiUnionD Finset.univ I hII_disj' (eU b) (patchD I_W xw obs))) =
        p_fn M' a := by
      apply Q_dep_interD M' hdep_FA; intro v hv
      rcases Finset.mem_union.mp hv with hvA | hvOut
      · simp [patchD, hvA]
      · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
        have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
        have hvNotI : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
        have hvNotW : v ∉ I_W := fun h => hvNotM (hIW_sub_M h)
        simp [patchD, hvNotA, hvNotW, patchBiUnionD_notMem _ _ _ hvNotI]
    have hB_e : ∀ i : K,
        M'.Q (F i) (patchD I_A a (patchBiUnionD Finset.univ I hII_disj' (eU b) (patchD I_W xw obs))) =
        B_fn M' i a (b i) := by
      intro i; apply Q_dep_interD M' (hdep_Fi i); intro v hv
      rcases Finset.mem_union.mp hv with hvAI | hvOut
      · rcases Finset.mem_union.mp hvAI with hvA | hvIi
        · simp [patchD, hvA]
        · have hvNotA : v ∉ I_A := Finset.disjoint_right.mp (hIA_I i) hvIi
          rw [patchD_notMem _ _ hvNotA]; simp only [patchD, hvNotA, hvIi, ↓reduceDIte]
          exact patchBiUnionD_mem hII_disj' (eU b) _ (Finset.mem_univ i) hvIi
      · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
        have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
        have hvNotIi : v ∉ I i := fun h => hvNotM (hI_sub_M i h)
        have hvNotI : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
        have hvNotW : v ∉ I_W := fun h => hvNotM (hIW_sub_M h)
        simp [patchD, hvNotA, hvNotIi, hvNotW, patchBiUnionD_notMem _ _ _ hvNotI]
    have hW_e :
        M'.Q F_W (patchD I_A a (patchBiUnionD Finset.univ I hII_disj' (eU b) (patchD I_W xw obs))) =
        M'.Q F_W (patchD I_W xw (patchI b obs)) := by
      apply Q_dep_interD M' hdep_FW; intro v hv
      rcases Finset.mem_union.mp hv with hvIW | hvOut
      · rcases Finset.mem_union.mp hvIW with hvIall | hvIW'
        · rcases Finset.mem_biUnion.mp hvIall with ⟨i, _, hvi⟩
          have hvNotA : v ∉ I_A := Finset.disjoint_right.mp (hIA_I i) hvi
          have hvNotW : v ∉ I_W := Finset.disjoint_left.mp (hI_IW i) hvi
          rw [patchD_notMem _ _ hvNotA, patchD_notMem _ _ hvNotW]
          rw [patchBiUnionD_mem hII_disj' (eU b) _ (Finset.mem_univ i) hvi]
          exact (patchBiUnionD_mem hII_disj' (fun j => b j.val) obs (Finset.mem_univ i) hvi).symm
        · have hvNotA : v ∉ I_A := Finset.disjoint_right.mp hIA_IW hvIW'
          have hvNotI : v ∉ Iall := Finset.disjoint_right.mp hIall_disj_IW hvIW'
          rw [patchD_notMem _ _ hvNotA, patchBiUnionD_notMem _ _ _ hvNotI]
          simp [patchD, hvIW']
      · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
        have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
        have hvNotI : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
        have hvNotW : v ∉ I_W := fun h => hvNotM (hIW_sub_M h)
        simp [patchD, hvNotA, hvNotW, patchI, patchBiUnionD_notMem _ _ _ hvNotI]
    rw [hA_e, hW_e]; rw [mul_assoc]; congr 1; congr 1; apply Finset.prod_congr rfl; intro i _; exact hB_e i
  rw [hT_eval M₁, hT_eval M₂]
  exact tensorDynBlockOpSwap_eq ℱ (p_fn M₁) (p_fn M₂) (B_fn M₁) (B_fn M₂) (W_fn M₁) (W_fn M₂)
    hK_eq hX_eq hpath

end ADMGDynBlockOpSwap

section GrandUnifiedL9

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- **Grand Unified Level-9 All-Models Calculus (`TNGenInvL9Derivable`):**
Extends `TNGenInvL8Derivable` (Levels 1–8) with **`tnDynBlockOpSwap`** (dynamic-partition
re-grouping generalized-inverse block operator swap on arbitrary semi-Markovian ADMGs)! -/
inductive TNGenInvL9Derivable (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V)) :
    Finset V → Finset V → Prop
  | input {p : Finset V × Finset V} : p ∈ 𝒟 → Disjoint p.1 p.2 →
      TNGenInvL9Derivable G 𝒟 p.1 (Finset.univ \ p.2)
  | empty (P : Finset V) : TNGenInvL9Derivable G 𝒟 ∅ P
  | canon_down {X P : Finset V} : X ⊆ P → TNGenInvL9Derivable G 𝒟 X P →
      TNGenInvL9Derivable G 𝒟 X (G.ancIn P X)
  | canon_up {X P : Finset V} : X ⊆ P → TNGenInvL9Derivable G 𝒟 X (G.ancIn P X) →
      TNGenInvL9Derivable G 𝒟 X P
  | r1 {X P X' : Finset V} : X ⊆ P → X' ⊆ X → TNGenInvL9Derivable G 𝒟 X P →
      TNGenInvL9Derivable G 𝒟 X' P
  | r2 {X P : Finset V} (C : Finset V) : X ⊆ P → G.ancIn P X = P → TNGenInvL9Derivable G 𝒟 X P →
      TNGenInvL9Derivable G 𝒟 (PGIDHorizon.latProjCCompOfSet G (P \ X) X C)
        (latProjBlock G (P \ X) (PGIDHorizon.latProjCCompOfSet G (P \ X) X C))
  | r4 {X S₁ S₂ : Finset V} : Disjoint S₁ S₂ → NoCrossLatent G S₁ S₂ →
      (∀ v ∈ S₁, ∀ w ∈ S₂, G.dir w v → w ∈ X) → (∀ v ∈ S₂, ∀ w ∈ S₁, G.dir w v → w ∈ X) →
      TNGenInvL9Derivable G 𝒟 X (S₁ ∪ S₂) →
      TNGenInvL9Derivable G 𝒟 (openIdx G X (S₁ ∪ S₂) S₁) S₁ →
      TNGenInvL9Derivable G 𝒟 (openIdx G X (S₁ ∪ S₂) S₂) S₂
  | r3 {A Mid L X : Finset V} : Disjoint A Mid → Disjoint A L → Disjoint Mid L →
      NoCrossLatent G A Mid → NoCrossLatent G A L → NoCrossLatent G Mid L →
      TNGenInvL9Derivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (A ∪ Mid)) (A ∪ Mid) →
      TNGenInvL9Derivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (Mid ∪ L)) (Mid ∪ L) →
      TNGenInvL9Derivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) Mid) Mid →
      TNGenInvL9Derivable G 𝒟 X (A ∪ Mid ∪ L)
  | hg {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Finset V} (X : Finset V)
      (𝒥 : Finset (Finset ι)) : BlockPartition G S →
      (∀ J ∈ 𝒥, TNGenInvL9Derivable G 𝒟 (openIdx G X (Finset.univ.biUnion S) (J.biUnion S))
        (J.biUnion S)) →
      Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true) →
      TNGenInvL9Derivable G 𝒟 X (Finset.univ.biUnion S)
  | tnMultiSplitLFS {K : Type} [Fintype K] [DecidableEq K]
      {X_T P_T F_A F_W I_A I_W : Finset V} {F I D_anc : K → Finset V}
      (J : Finset K) (ℱ : Finset (Finset K)) :
      X_T ⊆ P_T → F_A ∪ Finset.univ.biUnion F ∪ F_W = P_T →
      (∀ i, Disjoint F_A (F i)) → Disjoint F_A F_W →
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) → (∀ i, Disjoint (F i) F_W) →
      (∀ i, NoCrossLatent G F_A (F i)) → NoCrossLatent G F_A F_W →
      (∀ i j, i ≠ j → NoCrossLatent G (F i) (F j)) → (∀ i, NoCrossLatent G (F i) F_W) →
      I_A ∪ Finset.univ.biUnion I ∪ I_W = P_T \ X_T →
      (∀ i, Disjoint I_A (I i)) → Disjoint I_A I_W →
      (∀ i j, i ≠ j → Disjoint (I i) (I j)) → (∀ i, Disjoint (I i) I_W) →
      I_A ⊆ F_A ∪ Finset.univ.biUnion F →
      (∀ i, I i ⊆ F i ∪ F_W) → I_W ⊆ F_W → (∀ i, D_anc i ⊆ I_A) →
      (F_A ∪ paSet G F_A) ∩ (P_T \ X_T) ⊆ I_A →
      (∀ i, (F i ∪ paSet G (F i)) ∩ (P_T \ X_T) ⊆ D_anc i ∪ I i) →
      (F_W ∪ paSet G F_W) ∩ (P_T \ X_T) ⊆ Finset.univ.biUnion I ∪ I_W →
      TNGenInvL9Derivable G 𝒟 ((F_A ∪ Finset.univ.biUnion F) \ I_A) (F_A ∪ Finset.univ.biUnion F) →
      (∀ S ∈ ℱ, TNGenInvL9Derivable G 𝒟 ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) (S.biUnion F ∪ F_W)) →
      MultiSplitLFSPath D_anc J ℱ →
      TNGenInvL9Derivable G 𝒟 X_T P_T
  | tnCyclicTNGenInv {L : ℕ} (hL : 1 ≤ L) {X_T P_T : Finset V}
      (F I : Fin (L + 1) → Finset V) (𝒜 : Finset (Fin (L + 1) × ℕ)) :
      X_T ⊆ P_T → Finset.univ.biUnion F = P_T →
      (∀ r s : Fin (L + 1), r ≠ s → Disjoint (F r) (F s)) →
      (∀ r s : Fin (L + 1), r ≠ s → NoCrossLatent G (F r) (F s)) →
      Finset.univ.biUnion I = P_T \ X_T →
      (∀ r s : Fin (L + 1), r ≠ s → Disjoint (I r) (I s)) →
      (∀ r : Fin (L + 1), I (r + 1) ⊆ F r ∪ F (r + 1)) →
      (∀ r : Fin (L + 1), (F r ∪ paSet G (F r)) ∩ (P_T \ X_T) ⊆ I r ∪ I (r + 1)) →
      (∀ a ∈ 𝒜, 1 ≤ a.2 ∧ a.2 ≤ L) →
      (∀ a ∈ 𝒜, TNGenInvL9Derivable G 𝒟 (cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2)
        (cyclicArcF F a.1 a.2)) →
      QuiverTNGenInvDerivable { w | ∃ a ∈ 𝒜, w = cycleWord L a.1 a.2 } (cycleWord L 0 (L + 1)) →
      TNGenInvL9Derivable G 𝒟 X_T P_T
  | tnGenMCT {X_T P_T L M R S : Finset V} :
      X_T ⊆ P_T → L ⊆ P_T → M ⊆ P_T → R ⊆ P_T →
      Disjoint L M → Disjoint L R → Disjoint M R →
      NoCrossLatent G L M → NoCrossLatent G L R → NoCrossLatent G M R →
      NoCrossLatent G (P_T \ (L ∪ M ∪ R)) L →
      NoCrossLatent G (P_T \ (L ∪ M ∪ R)) M →
      NoCrossLatent G (P_T \ (L ∪ M ∪ R)) R →
      S ⊆ P_T \ (L ∪ M ∪ R) → Disjoint M X_T →
      (∀ u ∈ L, ∀ w ∈ R, ¬ G.dir u w) → (∀ u ∈ R, ∀ w ∈ L, ¬ G.dir u w) →
      (∀ u ∈ M, ∀ w ∈ L, ¬ G.dir u w) → (∀ u ∈ R, ∀ w ∈ M, ¬ G.dir u w) →
      (∀ u ∈ M, ∀ w ∈ P_T \ (L ∪ M ∪ R), ¬ G.dir u w) →
      (∀ p ∈ (P_T \ (L ∪ M ∪ R)) \ S, ∀ u ∈ M, ¬ G.dir p u) →
      Disjoint (interToU G L M) (interToU G L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) →
      Disjoint (extPaU G L L \ (S ∪ (Finset.univ \ P_T)))
               (extPaU G R (M ∪ R) \ (S ∪ (Finset.univ \ P_T))) →
      TNGenInvL9Derivable G 𝒟 ((interToU G L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪ interToU G M R) (L ∪ M) →
      TNGenInvL9Derivable G 𝒟 (interToU G R (P_T \ (L ∪ M ∪ R)) ∪ (R ∩ X_T)) (M ∪ R) →
      TNGenInvL9Derivable G 𝒟
        ((interToU G L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪ (interToU G R (P_T \ (L ∪ M ∪ R)) ∪ (R ∩ X_T)))
        (L ∪ M ∪ R) →
      TNGenInvL9Derivable G 𝒟 (X_T ∪ interToU G L M ∪ S) (P_T \ M) →
      TNGenInvL9Derivable G 𝒟 X_T P_T
  /-- **Level-9 Dynamic-Partition Block Operator-Swap (`tnDynBlockOpSwap`).** -/
  | tnDynBlockOpSwap {K : Type} [Fintype K] [DecidableEq K]
      {X_T P_T F_A F_W I_A I_W : Finset V} {F I : K → Finset V}
      (ℱ : Finset (Finset K)) :
      X_T ⊆ P_T → F_A ∪ Finset.univ.biUnion F ∪ F_W = P_T →
      (∀ i, Disjoint F_A (F i)) → Disjoint F_A F_W →
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) → (∀ i, Disjoint (F i) F_W) →
      (∀ i, NoCrossLatent G F_A (F i)) → NoCrossLatent G F_A F_W →
      (∀ i j, i ≠ j → NoCrossLatent G (F i) (F j)) → (∀ i, NoCrossLatent G (F i) F_W) →
      I_A ∪ Finset.univ.biUnion I ∪ I_W = P_T \ X_T →
      (∀ i, Disjoint I_A (I i)) → Disjoint I_A I_W →
      (∀ i j, i ≠ j → Disjoint (I i) (I j)) → (∀ i, Disjoint (I i) I_W) →
      I_A ⊆ F_A ∪ Finset.univ.biUnion F →
      (∀ i, I i ⊆ F i ∪ F_W) → I_W ⊆ F_W →
      (F_A ∪ paSet G F_A) ∩ (P_T \ X_T) ⊆ I_A →
      (∀ i, (F i ∪ paSet G (F i)) ∩ (P_T \ X_T) ⊆ I_A ∪ I i) →
      (F_W ∪ paSet G F_W) ∩ (P_T \ X_T) ⊆ Finset.univ.biUnion I ∪ I_W →
      TNGenInvL9Derivable G 𝒟 ((F_A ∪ Finset.univ.biUnion F) \ I_A) (F_A ∪ Finset.univ.biUnion F) →
      (∀ S ∈ ℱ, TNGenInvL9Derivable G 𝒟 ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) (S.biUnion F ∪ F_W)) →
      Relation.ReflTransGen (DynBlockOpSwapStep ℱ)
        ⟨false, false, fun _ => false, []⟩
        ⟨true, true, fun _ => true, []⟩ →
      TNGenInvL9Derivable G 𝒟 X_T P_T

/-- `TNGenInvL9` identifies target `(X, Y)`. -/
def TNGenInvL9Identifies (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V))
    (X Y : Finset V) : Prop :=
  TNGenInvL9Derivable G 𝒟 X (Finset.univ \ Y)

/-- **HEADLINE THEOREM 3 — Full Soundness of `TNGenInvL9` on ALL Semi-Markovian ADMGs:** -/
theorem TNGenInvL9Derivable.sound {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X P : Finset V} (h : TNGenInvL9Derivable G 𝒟 X P) :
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
  | tnMultiSplitLFS J ℱ hX hFp hFAF hFAW hFF hFW hlFAF hlFAW hlFF hlFW hIp hIAI hIAW hII hIW
      hIAPK hIPS hIWFW hDanc hdepFA hdepFi hdepFW _ _ hpath ihK ihX =>
    exact admgMultiSplitLFS_PGIdentifiable J ℱ hX hFp hFAF hFAW hFF hFW hlFAF hlFAW hlFF hlFW
      hIp hIAI hIAW hII hIW hIAPK hIPS hIWFW hDanc hdepFA hdepFi hdepFW ihK ihX hpath
  | tnCyclicTNGenInv hL F I 𝒜 hX hFp hFd hFl hIp hId hIs hdep ha _ hpath ih =>
    exact admgCyclicTNGenInv_PGIdentifiable hL F I hX hFp hFd hFl hIp hId hIs hdep 𝒜 ha ih hpath
  | tnGenMCT hX hL hM hR hdLM hdLR hdMR hlLM hlLR hlMR hlPL hlPM hlPR hS hMX
      h1 h2 h3 h4 h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 =>
    exact admgGenMCT_PGIdentifiable hX hL hM hR hdLM hdLR hdMR hlLM hlLR hlMR hlPL hlPM hlPR
      hS hMX h1 h2 h3 h4 h5 h6 h7 h8 ih1 ih2 ih3 ih4
  | tnDynBlockOpSwap ℱ hX hFp hFAF hFAW hFF hFW hlFAF hlFAW hlFF hlFW hIp hIAI hIAW hII hIW
      hIAPK hIPS hIWFW hdepFA hdepFi hdepFW _ _ hpath ihK ihX =>
    exact admgDynBlockOpSwap_PGIdentifiable ℱ hX hFp hFAF hFAW hFF hFW hlFAF hlFAW hlFF hlFW
      hIp hIAI hIAW hII hIW hIAPK hIPS hIWFW hdepFA hdepFi hdepFW ihK ihX hpath

theorem TNGenInvL9Identifies.sound {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X Y : Finset V} (h : TNGenInvL9Identifies G 𝒟 X Y) : PGIdentifiable G 𝒟 X Y := by
  have h1 := TNGenInvL9Derivable.sound h
  have hcc : Finset.univ \ (Finset.univ \ Y) = Y := by ext v; simp
  rwa [hcc] at h1

/-- Full subsumption: every `TNGenInvL8` derivation embeds into `TNGenInvL9` (Levels 1–8 ⊆ Level 9)! -/
theorem TNGenInvL8Derivable.toTNGenInvL9 {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V}
    (h : TNGenInvL8Derivable G 𝒟 X P) : TNGenInvL9Derivable G 𝒟 X P := by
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
    exact .tnMultiSplitLFS J ℱ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 ihK ihX hpath
  | tnCyclicTNGenInv hL F I 𝒜 h1 h2 h3 h4 h5 h6 h7 h8 h9 _ hpath ih =>
    exact .tnCyclicTNGenInv hL F I 𝒜 h1 h2 h3 h4 h5 h6 h7 h8 h9 ih hpath
  | tnGenMCT h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 _ _ _ _ ih1 ih2 ih3 ih4 =>
    exact .tnGenMCT h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 ih1 ih2 ih3 ih4
  | tnBlockOpSwap ℱ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 _ _ hpath ihK ihX =>
    exact .tnDynBlockOpSwap ℱ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 ihK ihX
      (blockOpSwap_to_dynBlockOpSwap hpath)

end GrandUnifiedL9

/-! ### Part 3: Minimal 10-Node Level-9 Witnesses (`diamond8_L9` & Confounded `G11_Dia8_L9_conf`) -/

section Level9Witnesses

/-- The minimal 12-premise `hg`-closed hypergraph on `Fin 8` witnessing the strict Level-9 separation
`TNGenInvL8 ⊊ TNGenInvL9`:
`F8_L9 = {{1}, {2}, {0,3}, {3,5}, {4,5}, {5,6}, {3,7}, {0,3,4,6,7}, {0,3,5,6,7}, univ\{2}, univ\{1}, univ}`.
Every proper set has `ZMod 3` weight `1` under `w = (2, 1, 1, 2, 2, 2, 2, 2)` while `univ` has weight `2`,
killing `MultiSplitLFS` (`TNGenInvL7`), while dynamic re-grouping solves it and ALL 4,139 static partitions fail! -/
def F8_L9 : Finset (Finset (Fin 8)) :=
  {{1}, {2}, {0, 3}, {3, 5}, {4, 5}, {5, 6}, {3, 7},
    {0, 3, 4, 6, 7}, {0, 3, 5, 6, 7},
    {0, 1, 3, 4, 5, 6, 7}, {0, 2, 3, 4, 5, 6, 7}, Finset.univ}

private lemma actDisj_of_dec (S : Finset (Fin 8)) (act : List (Finset (Fin 8) × BlockOpKind))
    (h : act.all (fun p => decide (Disjoint S p.1)) = true) :
    ActiveDisjointFrom S act := by
  intro p hp
  have h1 := (List.all_eq_true.mp h) p hp
  exact of_decide_eq_true h1

private lemma d8_add {sK : Bool} (S T : Finset (Fin 8)) (act : List (Finset (Fin 8) × BlockOpKind))
    (hT : T ∈ F8_L9) (hdisj : ActiveDisjointFrom T act) (hST : Disjoint S T) :
    DynBlockOpSwapStep F8_L9
      ⟨sK, false, fun i => decide (i ∈ S), act⟩
      ⟨sK, true, fun i => decide (i ∈ S ∪ T), act⟩ := by
  have hstep := DynBlockOpSwapStep.swapSet (ℱ := F8_L9) sK false (fun i => decide (i ∈ S)) act T hT hdisj
    (fun i hi => by simp [Finset.disjoint_right.mp hST hi])
  have heq : (fun i : Fin 8 => if i ∈ T then !false else decide (i ∈ S)) =
      (fun i : Fin 8 => decide (i ∈ S ∪ T)) := by
    funext i; by_cases hi : i ∈ T <;> simp [hi, Finset.mem_union]
  rwa [heq] at hstep

private lemma d8_sub {sK : Bool} (S T : Finset (Fin 8)) (act : List (Finset (Fin 8) × BlockOpKind))
    (hT : T ∈ F8_L9) (hdisj : ActiveDisjointFrom T act) (hTS : T ⊆ S) :
    DynBlockOpSwapStep F8_L9
      ⟨sK, true, fun i => decide (i ∈ S), act⟩
      ⟨sK, false, fun i => decide (i ∈ S \ T), act⟩ := by
  have hstep := DynBlockOpSwapStep.swapSet (ℱ := F8_L9) sK true (fun i => decide (i ∈ S)) act T hT hdisj
    (fun i hi => by simp [hTS hi])
  have heq : (fun i : Fin 8 => if i ∈ T then !true else decide (i ∈ S)) =
      (fun i : Fin 8 => decide (i ∈ S \ T)) := by
    funext i; by_cases hi : i ∈ T <;> simp [hi, Finset.mem_sdiff]
  rwa [heq] at hstep

set_option maxHeartbeats 600000 in
/-- Exact dynamic-partition `DynBlockOpSwapStep` derivation on `F8_L9`:
uses `{0,3,4,6,7}` and `{0,3,5,6,7}` (splitting `4` from `5`!) while `{1}, {2}` are held as
`L`-factors across `swapK12`, THEN dynamically forms the 2-block `Q({4,5}) → R({4,5})`, carries it
across `swapK21` and `swapK12`, and dissolves it to reach `goal`! -/
theorem dynBlockOpSwapPath_8_L9 :
    Relation.ReflTransGen (DynBlockOpSwapStep F8_L9)
      ⟨false, false, fun _ => false, []⟩
      ⟨true, true, fun _ => true, []⟩ := by
  have h_start : (fun _ : Fin 8 => false) = fun i => decide (i ∈ (∅ : Finset (Fin 8))) := by
    funext i; simp
  have h_end : (fun _ : Fin 8 => true) = fun i => decide (i ∈ (Finset.univ : Finset (Fin 8))) := by
    funext i; simp
  rw [h_start, h_end]
  have s1 : DynBlockOpSwapStep F8_L9
      ⟨false, false, fun i => decide (i ∈ (∅ : Finset (Fin 8))), []⟩
      ⟨false, true, fun i => decide (i ∈ Finset.univ), []⟩ := by
    have heq : (∅ : Finset (Fin 8)) ∪ Finset.univ = Finset.univ := by decide
    simpa [heq] using d8_add (∅ : Finset (Fin 8)) Finset.univ [] (by decide) (actDisj_of_dec _ _ (by decide)) (by decide)
  have s2 : DynBlockOpSwapStep F8_L9
      ⟨false, true, fun i => decide (i ∈ Finset.univ), []⟩
      ⟨false, false, fun i => decide (i ∈ ({0, 2, 3, 4, 5, 6, 7} : Finset (Fin 8))), []⟩ := by
    have heq : Finset.univ \ ({1} : Finset (Fin 8)) = ({0, 2, 3, 4, 5, 6, 7} : Finset (Fin 8)) := by decide
    simpa [heq] using d8_sub Finset.univ ({1} : Finset (Fin 8)) [] (by decide) (actDisj_of_dec _ _ (by decide)) (by decide)
  have s3 : DynBlockOpSwapStep F8_L9
      ⟨false, false, fun i => decide (i ∈ ({0, 2, 3, 4, 5, 6, 7} : Finset (Fin 8))), []⟩
      ⟨false, false, fun i => decide (i ∈ ({0, 2, 3, 4, 5, 6, 7} : Finset (Fin 8))), [(({1} : Finset (Fin 8)), .proj1)]⟩ := DynBlockOpSwapStep.insProj1 false false _ [] ({1} : Finset (Fin 8)) (actDisj_of_dec _ _ (by decide)) (by decide)
  have s4 : DynBlockOpSwapStep F8_L9
      ⟨false, false, fun i => decide (i ∈ ({0, 2, 3, 4, 5, 6, 7} : Finset (Fin 8))), [(({1} : Finset (Fin 8)), .proj1)]⟩
      ⟨false, true, fun i => decide (i ∈ ({0, 2, 3, 4, 5, 6, 7} : Finset (Fin 8))), [(({1} : Finset (Fin 8)), .leftFact)]⟩ := DynBlockOpSwapStep.swapP1L false _ [] ({1} : Finset (Fin 8)) (by decide) (actDisj_of_dec _ _ (by decide))
  have s5 : DynBlockOpSwapStep F8_L9
      ⟨false, true, fun i => decide (i ∈ ({0, 2, 3, 4, 5, 6, 7} : Finset (Fin 8))), [(({1} : Finset (Fin 8)), .leftFact)]⟩
      ⟨false, false, fun i => decide (i ∈ (∅ : Finset (Fin 8))), [(({1} : Finset (Fin 8)), .leftFact)]⟩ := by
    have heq : ({0, 2, 3, 4, 5, 6, 7} : Finset (Fin 8)) \ ({0, 2, 3, 4, 5, 6, 7} : Finset (Fin 8)) = (∅ : Finset (Fin 8)) := by decide
    simpa [heq] using d8_sub ({0, 2, 3, 4, 5, 6, 7} : Finset (Fin 8)) ({0, 2, 3, 4, 5, 6, 7} : Finset (Fin 8)) [(({1} : Finset (Fin 8)), .leftFact)] (by decide) (actDisj_of_dec _ _ (by decide)) (by decide)
  have s6 : DynBlockOpSwapStep F8_L9
      ⟨false, false, fun i => decide (i ∈ (∅ : Finset (Fin 8))), [(({1} : Finset (Fin 8)), .leftFact)]⟩
      ⟨false, false, fun i => decide (i ∈ (∅ : Finset (Fin 8))), [(({2} : Finset (Fin 8)), .proj1), (({1} : Finset (Fin 8)), .leftFact)]⟩ := DynBlockOpSwapStep.insProj1 false false _ [(({1} : Finset (Fin 8)), .leftFact)] ({2} : Finset (Fin 8)) (actDisj_of_dec _ _ (by decide)) (by decide)
  have s7 : DynBlockOpSwapStep F8_L9
      ⟨false, false, fun i => decide (i ∈ (∅ : Finset (Fin 8))), [(({2} : Finset (Fin 8)), .proj1), (({1} : Finset (Fin 8)), .leftFact)]⟩
      ⟨true, false, fun i => decide (i ∈ Finset.univ), [(({2} : Finset (Fin 8)), .proj1), (({1} : Finset (Fin 8)), .leftFact)]⟩ := by
    simpa [h_start, h_end] using DynBlockOpSwapStep.swapK12 (ℱ := F8_L9) false [(({2} : Finset (Fin 8)), .proj1), (({1} : Finset (Fin 8)), .leftFact)]
  have s8 : DynBlockOpSwapStep F8_L9
      ⟨true, false, fun i => decide (i ∈ Finset.univ), [(({2} : Finset (Fin 8)), .proj1), (({1} : Finset (Fin 8)), .leftFact)]⟩
      ⟨true, true, fun i => decide (i ∈ Finset.univ), [(({2} : Finset (Fin 8)), .leftFact), (({1} : Finset (Fin 8)), .leftFact)]⟩ := DynBlockOpSwapStep.swapP1L true _ [(({1} : Finset (Fin 8)), .leftFact)] ({2} : Finset (Fin 8)) (by decide) (actDisj_of_dec _ _ (by decide))
  have s9 : DynBlockOpSwapStep F8_L9
      ⟨true, true, fun i => decide (i ∈ Finset.univ), [(({2} : Finset (Fin 8)), .leftFact), (({1} : Finset (Fin 8)), .leftFact)]⟩
      ⟨true, false, fun i => decide (i ∈ ({1, 2, 5} : Finset (Fin 8))), [(({2} : Finset (Fin 8)), .leftFact), (({1} : Finset (Fin 8)), .leftFact)]⟩ := by
    have heq : Finset.univ \ ({0, 3, 4, 6, 7} : Finset (Fin 8)) = ({1, 2, 5} : Finset (Fin 8)) := by decide
    simpa [heq] using d8_sub Finset.univ ({0, 3, 4, 6, 7} : Finset (Fin 8)) [(({2} : Finset (Fin 8)), .leftFact), (({1} : Finset (Fin 8)), .leftFact)] (by decide) (actDisj_of_dec _ _ (by decide)) (by decide)
  have s10 : DynBlockOpSwapStep F8_L9
      ⟨true, false, fun i => decide (i ∈ ({1, 2, 5} : Finset (Fin 8))), [(({2} : Finset (Fin 8)), .leftFact), (({1} : Finset (Fin 8)), .leftFact)]⟩
      ⟨true, true, fun i => decide (i ∈ ({0, 1, 2, 3, 5} : Finset (Fin 8))), [(({2} : Finset (Fin 8)), .leftFact), (({1} : Finset (Fin 8)), .leftFact)]⟩ := by
    have heq : ({1, 2, 5} : Finset (Fin 8)) ∪ ({0, 3} : Finset (Fin 8)) = ({0, 1, 2, 3, 5} : Finset (Fin 8)) := by decide
    simpa [heq] using d8_add ({1, 2, 5} : Finset (Fin 8)) ({0, 3} : Finset (Fin 8)) [(({2} : Finset (Fin 8)), .leftFact), (({1} : Finset (Fin 8)), .leftFact)] (by decide) (actDisj_of_dec _ _ (by decide)) (by decide)
  have s11 : DynBlockOpSwapStep F8_L9
      ⟨true, true, fun i => decide (i ∈ ({0, 1, 2, 3, 5} : Finset (Fin 8))), [(({2} : Finset (Fin 8)), .leftFact), (({1} : Finset (Fin 8)), .leftFact)]⟩
      ⟨true, false, fun i => decide (i ∈ ({0, 1, 2} : Finset (Fin 8))), [(({2} : Finset (Fin 8)), .leftFact), (({1} : Finset (Fin 8)), .leftFact)]⟩ := by
    have heq : ({0, 1, 2, 3, 5} : Finset (Fin 8)) \ ({3, 5} : Finset (Fin 8)) = ({0, 1, 2} : Finset (Fin 8)) := by decide
    simpa [heq] using d8_sub ({0, 1, 2, 3, 5} : Finset (Fin 8)) ({3, 5} : Finset (Fin 8)) [(({2} : Finset (Fin 8)), .leftFact), (({1} : Finset (Fin 8)), .leftFact)] (by decide) (actDisj_of_dec _ _ (by decide)) (by decide)
  have s12 : DynBlockOpSwapStep F8_L9
      ⟨true, false, fun i => decide (i ∈ ({0, 1, 2} : Finset (Fin 8))), [(({2} : Finset (Fin 8)), .leftFact), (({1} : Finset (Fin 8)), .leftFact)]⟩
      ⟨true, true, fun i => decide (i ∈ ({0, 1, 2, 5, 6} : Finset (Fin 8))), [(({2} : Finset (Fin 8)), .leftFact), (({1} : Finset (Fin 8)), .leftFact)]⟩ := by
    have heq : ({0, 1, 2} : Finset (Fin 8)) ∪ ({5, 6} : Finset (Fin 8)) = ({0, 1, 2, 5, 6} : Finset (Fin 8)) := by decide
    simpa [heq] using d8_add ({0, 1, 2} : Finset (Fin 8)) ({5, 6} : Finset (Fin 8)) [(({2} : Finset (Fin 8)), .leftFact), (({1} : Finset (Fin 8)), .leftFact)] (by decide) (actDisj_of_dec _ _ (by decide)) (by decide)
  have s13 : DynBlockOpSwapStep F8_L9
      ⟨true, true, fun i => decide (i ∈ ({0, 1, 2, 5, 6} : Finset (Fin 8))), [(({2} : Finset (Fin 8)), .leftFact), (({1} : Finset (Fin 8)), .leftFact)]⟩
      ⟨true, true, fun i => decide (i ∈ ({0, 1, 2, 5, 6} : Finset (Fin 8))), [(({1} : Finset (Fin 8)), .leftFact), (({2} : Finset (Fin 8)), .leftFact)]⟩ := DynBlockOpSwapStep.swapAdj true true _ [] ({2} : Finset (Fin 8)) ({1} : Finset (Fin 8)) .leftFact .leftFact [] (by decide)
  have s14 : DynBlockOpSwapStep F8_L9
      ⟨true, true, fun i => decide (i ∈ ({0, 1, 2, 5, 6} : Finset (Fin 8))), [(({1} : Finset (Fin 8)), .leftFact), (({2} : Finset (Fin 8)), .leftFact)]⟩
      ⟨true, false, fun i => decide (i ∈ ({0, 1, 2, 5, 6} : Finset (Fin 8))), [(({1} : Finset (Fin 8)), .proj1), (({2} : Finset (Fin 8)), .leftFact)]⟩ := DynBlockOpSwapStep.swapLP1 true _ [(({2} : Finset (Fin 8)), .leftFact)] ({1} : Finset (Fin 8)) (by decide) (actDisj_of_dec _ _ (by decide))
  have s15 : DynBlockOpSwapStep F8_L9
      ⟨true, false, fun i => decide (i ∈ ({0, 1, 2, 5, 6} : Finset (Fin 8))), [(({1} : Finset (Fin 8)), .proj1), (({2} : Finset (Fin 8)), .leftFact)]⟩
      ⟨true, true, fun i => decide (i ∈ ({0, 1, 2, 3, 5, 6, 7} : Finset (Fin 8))), [(({1} : Finset (Fin 8)), .proj1), (({2} : Finset (Fin 8)), .leftFact)]⟩ := by
    have heq : ({0, 1, 2, 5, 6} : Finset (Fin 8)) ∪ ({3, 7} : Finset (Fin 8)) = ({0, 1, 2, 3, 5, 6, 7} : Finset (Fin 8)) := by decide
    simpa [heq] using d8_add ({0, 1, 2, 5, 6} : Finset (Fin 8)) ({3, 7} : Finset (Fin 8)) [(({1} : Finset (Fin 8)), .proj1), (({2} : Finset (Fin 8)), .leftFact)] (by decide) (actDisj_of_dec _ _ (by decide)) (by decide)
  have s16 : DynBlockOpSwapStep F8_L9
      ⟨true, true, fun i => decide (i ∈ ({0, 1, 2, 3, 5, 6, 7} : Finset (Fin 8))), [(({1} : Finset (Fin 8)), .proj1), (({2} : Finset (Fin 8)), .leftFact)]⟩
      ⟨true, false, fun i => decide (i ∈ ({1, 2} : Finset (Fin 8))), [(({1} : Finset (Fin 8)), .proj1), (({2} : Finset (Fin 8)), .leftFact)]⟩ := by
    have heq : ({0, 1, 2, 3, 5, 6, 7} : Finset (Fin 8)) \ ({0, 3, 5, 6, 7} : Finset (Fin 8)) = ({1, 2} : Finset (Fin 8)) := by decide
    simpa [heq] using d8_sub ({0, 1, 2, 3, 5, 6, 7} : Finset (Fin 8)) ({0, 3, 5, 6, 7} : Finset (Fin 8)) [(({1} : Finset (Fin 8)), .proj1), (({2} : Finset (Fin 8)), .leftFact)] (by decide) (actDisj_of_dec _ _ (by decide)) (by decide)
  have s17 : DynBlockOpSwapStep F8_L9
      ⟨true, false, fun i => decide (i ∈ ({1, 2} : Finset (Fin 8))), [(({1} : Finset (Fin 8)), .proj1), (({2} : Finset (Fin 8)), .leftFact)]⟩
      ⟨true, true, fun i => decide (i ∈ ({0, 1, 2, 3} : Finset (Fin 8))), [(({1} : Finset (Fin 8)), .proj1), (({2} : Finset (Fin 8)), .leftFact)]⟩ := by
    have heq : ({1, 2} : Finset (Fin 8)) ∪ ({0, 3} : Finset (Fin 8)) = ({0, 1, 2, 3} : Finset (Fin 8)) := by decide
    simpa [heq] using d8_add ({1, 2} : Finset (Fin 8)) ({0, 3} : Finset (Fin 8)) [(({1} : Finset (Fin 8)), .proj1), (({2} : Finset (Fin 8)), .leftFact)] (by decide) (actDisj_of_dec _ _ (by decide)) (by decide)
  have s18 : DynBlockOpSwapStep F8_L9
      ⟨true, true, fun i => decide (i ∈ ({0, 1, 2, 3} : Finset (Fin 8))), [(({1} : Finset (Fin 8)), .proj1), (({2} : Finset (Fin 8)), .leftFact)]⟩
      ⟨true, true, fun i => decide (i ∈ ({0, 1, 2, 3} : Finset (Fin 8))), [(({2} : Finset (Fin 8)), .leftFact), (({1} : Finset (Fin 8)), .proj1)]⟩ := DynBlockOpSwapStep.swapAdj true true _ [] ({1} : Finset (Fin 8)) ({2} : Finset (Fin 8)) .proj1 .leftFact [] (by decide)
  have s19 : DynBlockOpSwapStep F8_L9
      ⟨true, true, fun i => decide (i ∈ ({0, 1, 2, 3} : Finset (Fin 8))), [(({2} : Finset (Fin 8)), .leftFact), (({1} : Finset (Fin 8)), .proj1)]⟩
      ⟨true, false, fun i => decide (i ∈ ({0, 1, 2, 3} : Finset (Fin 8))), [(({2} : Finset (Fin 8)), .proj1), (({1} : Finset (Fin 8)), .proj1)]⟩ := DynBlockOpSwapStep.swapLP1 true _ [(({1} : Finset (Fin 8)), .proj1)] ({2} : Finset (Fin 8)) (by decide) (actDisj_of_dec _ _ (by decide))
  have s20 : DynBlockOpSwapStep F8_L9
      ⟨true, false, fun i => decide (i ∈ ({0, 1, 2, 3} : Finset (Fin 8))), [(({2} : Finset (Fin 8)), .proj1), (({1} : Finset (Fin 8)), .proj1)]⟩
      ⟨true, true, fun i => decide (i ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 8))), [(({2} : Finset (Fin 8)), .proj1), (({1} : Finset (Fin 8)), .proj1)]⟩ := by
    have heq : ({0, 1, 2, 3} : Finset (Fin 8)) ∪ ({4, 5} : Finset (Fin 8)) = ({0, 1, 2, 3, 4, 5} : Finset (Fin 8)) := by decide
    simpa [heq] using d8_add ({0, 1, 2, 3} : Finset (Fin 8)) ({4, 5} : Finset (Fin 8)) [(({2} : Finset (Fin 8)), .proj1), (({1} : Finset (Fin 8)), .proj1)] (by decide) (actDisj_of_dec _ _ (by decide)) (by decide)
  have s21 : DynBlockOpSwapStep F8_L9
      ⟨true, true, fun i => decide (i ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 8))), [(({2} : Finset (Fin 8)), .proj1), (({1} : Finset (Fin 8)), .proj1)]⟩
      ⟨true, false, fun i => decide (i ∈ ({0, 1, 2, 4} : Finset (Fin 8))), [(({2} : Finset (Fin 8)), .proj1), (({1} : Finset (Fin 8)), .proj1)]⟩ := by
    have heq : ({0, 1, 2, 3, 4, 5} : Finset (Fin 8)) \ ({3, 5} : Finset (Fin 8)) = ({0, 1, 2, 4} : Finset (Fin 8)) := by decide
    simpa [heq] using d8_sub ({0, 1, 2, 3, 4, 5} : Finset (Fin 8)) ({3, 5} : Finset (Fin 8)) [(({2} : Finset (Fin 8)), .proj1), (({1} : Finset (Fin 8)), .proj1)] (by decide) (actDisj_of_dec _ _ (by decide)) (by decide)
  have s22 : DynBlockOpSwapStep F8_L9
      ⟨true, false, fun i => decide (i ∈ ({0, 1, 2, 4} : Finset (Fin 8))), [(({2} : Finset (Fin 8)), .proj1), (({1} : Finset (Fin 8)), .proj1)]⟩
      ⟨true, true, fun i => decide (i ∈ ({0, 1, 2, 4, 5, 6} : Finset (Fin 8))), [(({2} : Finset (Fin 8)), .proj1), (({1} : Finset (Fin 8)), .proj1)]⟩ := by
    have heq : ({0, 1, 2, 4} : Finset (Fin 8)) ∪ ({5, 6} : Finset (Fin 8)) = ({0, 1, 2, 4, 5, 6} : Finset (Fin 8)) := by decide
    simpa [heq] using d8_add ({0, 1, 2, 4} : Finset (Fin 8)) ({5, 6} : Finset (Fin 8)) [(({2} : Finset (Fin 8)), .proj1), (({1} : Finset (Fin 8)), .proj1)] (by decide) (actDisj_of_dec _ _ (by decide)) (by decide)
  have s23 : DynBlockOpSwapStep F8_L9
      ⟨true, true, fun i => decide (i ∈ ({0, 1, 2, 4, 5, 6} : Finset (Fin 8))), [(({2} : Finset (Fin 8)), .proj1), (({1} : Finset (Fin 8)), .proj1)]⟩
      ⟨true, true, fun i => decide (i ∈ ({0, 1, 2, 4, 5, 6} : Finset (Fin 8))), [(({4, 5} : Finset (Fin 8)), .proj2), (({2} : Finset (Fin 8)), .proj1), (({1} : Finset (Fin 8)), .proj1)]⟩ := DynBlockOpSwapStep.insProj2 true true _ [(({2} : Finset (Fin 8)), .proj1), (({1} : Finset (Fin 8)), .proj1)] ({4, 5} : Finset (Fin 8)) (actDisj_of_dec _ _ (by decide)) (by decide)
  have s24 : DynBlockOpSwapStep F8_L9
      ⟨true, true, fun i => decide (i ∈ ({0, 1, 2, 4, 5, 6} : Finset (Fin 8))), [(({4, 5} : Finset (Fin 8)), .proj2), (({2} : Finset (Fin 8)), .proj1), (({1} : Finset (Fin 8)), .proj1)]⟩
      ⟨true, false, fun i => decide (i ∈ ({0, 1, 2, 4, 5, 6} : Finset (Fin 8))), [(({4, 5} : Finset (Fin 8)), .rightFact), (({2} : Finset (Fin 8)), .proj1), (({1} : Finset (Fin 8)), .proj1)]⟩ := DynBlockOpSwapStep.swapQ2R true _ [(({2} : Finset (Fin 8)), .proj1), (({1} : Finset (Fin 8)), .proj1)] ({4, 5} : Finset (Fin 8)) (by decide) (actDisj_of_dec _ _ (by decide))
  have s25 : DynBlockOpSwapStep F8_L9
      ⟨true, false, fun i => decide (i ∈ ({0, 1, 2, 4, 5, 6} : Finset (Fin 8))), [(({4, 5} : Finset (Fin 8)), .rightFact), (({2} : Finset (Fin 8)), .proj1), (({1} : Finset (Fin 8)), .proj1)]⟩
      ⟨true, true, fun i => decide (i ∈ Finset.univ), [(({4, 5} : Finset (Fin 8)), .rightFact), (({2} : Finset (Fin 8)), .proj1), (({1} : Finset (Fin 8)), .proj1)]⟩ := by
    have heq : ({0, 1, 2, 4, 5, 6} : Finset (Fin 8)) ∪ ({3, 7} : Finset (Fin 8)) = Finset.univ := by decide
    simpa [heq] using d8_add ({0, 1, 2, 4, 5, 6} : Finset (Fin 8)) ({3, 7} : Finset (Fin 8)) [(({4, 5} : Finset (Fin 8)), .rightFact), (({2} : Finset (Fin 8)), .proj1), (({1} : Finset (Fin 8)), .proj1)] (by decide) (actDisj_of_dec _ _ (by decide)) (by decide)
  have s26 : DynBlockOpSwapStep F8_L9
      ⟨true, true, fun i => decide (i ∈ Finset.univ), [(({4, 5} : Finset (Fin 8)), .rightFact), (({2} : Finset (Fin 8)), .proj1), (({1} : Finset (Fin 8)), .proj1)]⟩
      ⟨false, true, fun i => decide (i ∈ (∅ : Finset (Fin 8))), [(({4, 5} : Finset (Fin 8)), .rightFact), (({2} : Finset (Fin 8)), .proj1), (({1} : Finset (Fin 8)), .proj1)]⟩ := by
    simpa [h_start, h_end] using DynBlockOpSwapStep.swapK21 (ℱ := F8_L9) true [(({4, 5} : Finset (Fin 8)), .rightFact), (({2} : Finset (Fin 8)), .proj1), (({1} : Finset (Fin 8)), .proj1)]
  have s27 : DynBlockOpSwapStep F8_L9
      ⟨false, true, fun i => decide (i ∈ (∅ : Finset (Fin 8))), [(({4, 5} : Finset (Fin 8)), .rightFact), (({2} : Finset (Fin 8)), .proj1), (({1} : Finset (Fin 8)), .proj1)]⟩
      ⟨false, true, fun i => decide (i ∈ (∅ : Finset (Fin 8))), [(({4, 5} : Finset (Fin 8)), .rightFact), (({1} : Finset (Fin 8)), .proj1), (({2} : Finset (Fin 8)), .proj1)]⟩ := DynBlockOpSwapStep.swapAdj false true _ [(({4, 5} : Finset (Fin 8)), .rightFact)] ({2} : Finset (Fin 8)) ({1} : Finset (Fin 8)) .proj1 .proj1 [] (by decide)
  have s28 : DynBlockOpSwapStep F8_L9
      ⟨false, true, fun i => decide (i ∈ (∅ : Finset (Fin 8))), [(({4, 5} : Finset (Fin 8)), .rightFact), (({1} : Finset (Fin 8)), .proj1), (({2} : Finset (Fin 8)), .proj1)]⟩
      ⟨false, true, fun i => decide (i ∈ (∅ : Finset (Fin 8))), [(({1} : Finset (Fin 8)), .proj1), (({4, 5} : Finset (Fin 8)), .rightFact), (({2} : Finset (Fin 8)), .proj1)]⟩ := DynBlockOpSwapStep.swapAdj false true _ [] ({4, 5} : Finset (Fin 8)) ({1} : Finset (Fin 8)) .rightFact .proj1 [(({2} : Finset (Fin 8)), .proj1)] (by decide)
  have s29 : DynBlockOpSwapStep F8_L9
      ⟨false, true, fun i => decide (i ∈ (∅ : Finset (Fin 8))), [(({1} : Finset (Fin 8)), .proj1), (({4, 5} : Finset (Fin 8)), .rightFact), (({2} : Finset (Fin 8)), .proj1)]⟩
      ⟨false, true, fun i => decide (i ∈ (∅ : Finset (Fin 8))), [(({4, 5} : Finset (Fin 8)), .rightFact), (({2} : Finset (Fin 8)), .proj1)]⟩ := DynBlockOpSwapStep.remProj1 false true _ [(({4, 5} : Finset (Fin 8)), .rightFact), (({2} : Finset (Fin 8)), .proj1)] ({1} : Finset (Fin 8)) (actDisj_of_dec _ _ (by decide)) (by decide)
  have s30 : DynBlockOpSwapStep F8_L9
      ⟨false, true, fun i => decide (i ∈ (∅ : Finset (Fin 8))), [(({4, 5} : Finset (Fin 8)), .rightFact), (({2} : Finset (Fin 8)), .proj1)]⟩
      ⟨false, true, fun i => decide (i ∈ (∅ : Finset (Fin 8))), [(({2} : Finset (Fin 8)), .proj1), (({4, 5} : Finset (Fin 8)), .rightFact)]⟩ := DynBlockOpSwapStep.swapAdj false true _ [] ({4, 5} : Finset (Fin 8)) ({2} : Finset (Fin 8)) .rightFact .proj1 [] (by decide)
  have s31 : DynBlockOpSwapStep F8_L9
      ⟨false, true, fun i => decide (i ∈ (∅ : Finset (Fin 8))), [(({2} : Finset (Fin 8)), .proj1), (({4, 5} : Finset (Fin 8)), .rightFact)]⟩
      ⟨false, true, fun i => decide (i ∈ (∅ : Finset (Fin 8))), [(({4, 5} : Finset (Fin 8)), .rightFact)]⟩ := DynBlockOpSwapStep.remProj1 false true _ [(({4, 5} : Finset (Fin 8)), .rightFact)] ({2} : Finset (Fin 8)) (actDisj_of_dec _ _ (by decide)) (by decide)
  have s32 : DynBlockOpSwapStep F8_L9
      ⟨false, true, fun i => decide (i ∈ (∅ : Finset (Fin 8))), [(({4, 5} : Finset (Fin 8)), .rightFact)]⟩
      ⟨true, true, fun i => decide (i ∈ Finset.univ), [(({4, 5} : Finset (Fin 8)), .rightFact)]⟩ := by
    simpa [h_start, h_end] using DynBlockOpSwapStep.swapK12 (ℱ := F8_L9) true [(({4, 5} : Finset (Fin 8)), .rightFact)]
  have s33 : DynBlockOpSwapStep F8_L9
      ⟨true, true, fun i => decide (i ∈ Finset.univ), [(({4, 5} : Finset (Fin 8)), .rightFact)]⟩
      ⟨true, false, fun i => decide (i ∈ ({0, 2, 3, 4, 5, 6, 7} : Finset (Fin 8))), [(({4, 5} : Finset (Fin 8)), .rightFact)]⟩ := by
    have heq : Finset.univ \ ({1} : Finset (Fin 8)) = ({0, 2, 3, 4, 5, 6, 7} : Finset (Fin 8)) := by decide
    simpa [heq] using d8_sub Finset.univ ({1} : Finset (Fin 8)) [(({4, 5} : Finset (Fin 8)), .rightFact)] (by decide) (actDisj_of_dec _ _ (by decide)) (by decide)
  have s34 : DynBlockOpSwapStep F8_L9
      ⟨true, false, fun i => decide (i ∈ ({0, 2, 3, 4, 5, 6, 7} : Finset (Fin 8))), [(({4, 5} : Finset (Fin 8)), .rightFact)]⟩
      ⟨true, true, fun i => decide (i ∈ ({0, 2, 3, 4, 5, 6, 7} : Finset (Fin 8))), [(({4, 5} : Finset (Fin 8)), .proj2)]⟩ := DynBlockOpSwapStep.swapRQ2 true _ [] ({4, 5} : Finset (Fin 8)) (by decide) (actDisj_of_dec _ _ (by decide))
  have s35 : DynBlockOpSwapStep F8_L9
      ⟨true, true, fun i => decide (i ∈ ({0, 2, 3, 4, 5, 6, 7} : Finset (Fin 8))), [(({4, 5} : Finset (Fin 8)), .proj2)]⟩
      ⟨true, true, fun i => decide (i ∈ ({0, 2, 3, 4, 5, 6, 7} : Finset (Fin 8))), []⟩ := DynBlockOpSwapStep.remProj2 true true _ [] ({4, 5} : Finset (Fin 8)) (actDisj_of_dec _ _ (by decide)) (by decide)
  have s36 : DynBlockOpSwapStep F8_L9
      ⟨true, true, fun i => decide (i ∈ ({0, 2, 3, 4, 5, 6, 7} : Finset (Fin 8))), []⟩
      ⟨true, false, fun i => decide (i ∈ (∅ : Finset (Fin 8))), []⟩ := by
    have heq : ({0, 2, 3, 4, 5, 6, 7} : Finset (Fin 8)) \ ({0, 2, 3, 4, 5, 6, 7} : Finset (Fin 8)) = (∅ : Finset (Fin 8)) := by decide
    simpa [heq] using d8_sub ({0, 2, 3, 4, 5, 6, 7} : Finset (Fin 8)) ({0, 2, 3, 4, 5, 6, 7} : Finset (Fin 8)) [] (by decide) (actDisj_of_dec _ _ (by decide)) (by decide)
  have s37 : DynBlockOpSwapStep F8_L9
      ⟨true, false, fun i => decide (i ∈ (∅ : Finset (Fin 8))), []⟩
      ⟨true, true, fun i => decide (i ∈ Finset.univ), []⟩ := by
    have heq : (∅ : Finset (Fin 8)) ∪ Finset.univ = Finset.univ := by decide
    simpa [heq] using d8_add (∅ : Finset (Fin 8)) Finset.univ [] (by decide) (actDisj_of_dec _ _ (by decide)) (by decide)
  exact .head s1 (.head s2 (.head s3 (.head s4 (.head s5 (.head s6 (.head s7 (.head s8 (.head s9 (.head s10 (.head s11 (.head s12 (.head s13 (.head s14 (.head s15 (.head s16 (.head s17 (.head s18 (.head s19 (.head s20 (.head s21 (.head s22 (.head s23 (.head s24 (.head s25 (.head s26 (.head s27 (.head s28 (.head s29 (.head s30 (.head s31 (.head s32 (.head s33 (.head s34 (.head s35 (.head s36 (.single s37))))))))))))))))))))))))))))))))))))

/-- **HEADLINE WITNESS 1 — 10-Node Markovian Level-9 Witness (`diamond8_L9_TNGenInvL9Identifies`):** -/
theorem diamond8_L9_TNGenInvL9Identifies :
    TNGenInvL9Identifies (diamondGraph 8) (diamondPremises 8 F8_L9) {vE 8} ∅ := by
  unfold TNGenInvL9Identifies
  have hu : (Finset.univ \ (∅ : Finset (Fin 10))) = Finset.univ := by simp
  rw [hu]
  let F_A : Finset (Fin 10) := {vA 8}
  let F_W : Finset (Fin 10) := {vE 8}
  let F : Fin 8 → Finset (Fin 10) := fun i => {vB i}
  let I_A : Finset (Fin 10) := {vA 8}
  let I_W : Finset (Fin 10) := ∅
  let I : Fin 8 → Finset (Fin 10) := fun i => {vB i}
  refine TNGenInvL9Derivable.tnDynBlockOpSwap (K := Fin 8) (F_A := F_A) (F_W := F_W)
    (I_A := I_A) (I_W := I_W) (F := F) (I := I) F8_L9
    (by decide) (by decide)
    (fun i => by fin_cases i <;> decide) (by decide)
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all <;> decide)
    (fun i => by fin_cases i <;> decide)
    (fun i u hu => Empty.elim u) (fun u hu => Empty.elim u)
    (fun i j _ u hu => Empty.elim u) (fun i u hu => Empty.elim u)
    (by decide)
    (fun i => by fin_cases i <;> decide) (by decide)
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all <;> decide)
    (fun i => by fin_cases i <;> decide)
    (by decide) (fun i => by fin_cases i <;> decide) (by decide)
    (by decide) (fun i => by fin_cases i <;> decide) (by decide)
    ?_ ?_ dynBlockOpSwapPath_8_L9
  · have h1 : (F_A ∪ Finset.univ.biUnion F) \ I_A = branchSet 8 := by decide
    have h2 : F_A ∪ Finset.univ.biUnion F = Finset.univ \ ({vE 8} : Finset (Fin 10)) := by decide
    rw [h1, h2]
    exact TNGenInvL9Derivable.input (p := (branchSet 8, {vE 8})) (by decide) (by decide)
  · intro S hS
    have h1 : (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) = {vE 8} := by
      ext v; simp only [F, I, F_W, I_W, Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_singleton, Finset.notMem_empty, or_false]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩ | rfl, hnot⟩
        · exact absurd ⟨i, hi, rfl⟩ hnot
        · rfl
      · rintro rfl; refine ⟨Or.inr rfl, ?_⟩
        rintro ⟨i, _, hi⟩; fin_cases i <;> exact absurd hi (by decide)
    have h2 : S.biUnion F ∪ F_W = Finset.univ \ (Finset.univ \ (S.image (vB (k := 8)) ∪ {vE 8})) := by
      ext v; simp only [F, F_W, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_union,
        Finset.mem_biUnion, Finset.mem_singleton, Finset.mem_image]
      constructor
      · rintro (⟨a, ha, rfl⟩ | rfl); exact Or.inl ⟨a, ha, rfl⟩; exact Or.inr rfl
      · rintro (⟨a, ha, rfl⟩ | rfl); exact Or.inl ⟨a, ha, rfl⟩; exact Or.inr rfl
    rw [h1, h2]
    exact TNGenInvL9Derivable.input (p := ({vE 8}, Finset.univ \ (S.image (vB (k := 8)) ∪ {vE 8})))
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨S, hS, rfl⟩))
      (Finset.disjoint_left.mpr fun v hvE hvY => by
        rw [Finset.mem_singleton.mp hvE] at hvY
        exact (Finset.mem_sdiff.mp hvY).2 (Finset.mem_union_right _ (Finset.mem_singleton_self _)))

theorem diamond8_L9_PGIdentifiable :
    PGIdentifiable (diamondGraph 8) (diamondPremises 8 F8_L9) {vE 8} ∅ :=
  TNGenInvL9Identifies.sound diamond8_L9_TNGenInvL9Identifies

/-- 11-node confounded semi-Markovian ADMG `G11_Dia8_L9_conf`:
`A = {0, 1}` (`0 → 1` with bidirected confounder `0 ↔ 1` inside `F_A`), branches `B₀..B₇ = 2..9`
(`0, 1 → B_i → 10`), sink `E = 10`, demonstrating `TNGenInvL9` on genuinely confounded ADMGs! -/
def g11Dia8Dir (u v : Fin 11) : Bool :=
  (u.val == 0 && v.val == 1) ||
  ((u.val == 0 || u.val == 1) && 2 ≤ v.val && v.val ≤ 9) ||
  (2 ≤ u.val && u.val ≤ 9 && v.val == 10)

def G11_Dia8_L9_conf : SemiMarkovianGraph (Fin 11) Unit where
  dir u v := g11Dia8Dir u v = true
  decDir u v := inferInstanceAs (Decidable (g11Dia8Dir u v = true))
  acyclic := by
    intro v h
    have hstep : ∀ a b : Fin 11, g11Dia8Dir a b = true → a.val < b.val := by decide
    have hlt : ∀ u w : Fin 11, Relation.TransGen (fun a b => g11Dia8Dir a b = true) u w → u.val < w.val := by
      intro u w hr; induction hr with
      | single hab => exact hstep _ _ hab
      | tail _ hab ih => exact lt_trans ih (hstep _ _ hab)
    exact lt_irrefl _ (hlt v v h)
  uChild₁ _ := 0
  uChild₂ _ := 1
  uChild_ne _ := by decide

def vB11 (i : Fin 8) : Fin 11 := ⟨i.val + 2, by omega⟩

def S11_Dia8_L9_conf : Finset (Finset (Fin 11) × Finset (Fin 11)) :=
  insert ({2, 3, 4, 5, 6, 7, 8, 9}, {10})
    (F8_L9.image fun S => ({10}, Finset.univ \ (S.image vB11 ∪ {10})))

/-- **HEADLINE WITNESS 2 — Confounded 11-Node Semi-Markovian ADMG Level-9 Witness:** -/
theorem diamond8_L9_conf_TNGenInvL9Identifies :
    TNGenInvL9Identifies G11_Dia8_L9_conf S11_Dia8_L9_conf {10} ∅ := by
  unfold TNGenInvL9Identifies
  have hu : (Finset.univ \ (∅ : Finset (Fin 11))) = Finset.univ := by simp
  rw [hu]
  let F_A : Finset (Fin 11) := {0, 1}
  let F_W : Finset (Fin 11) := {10}
  let F : Fin 8 → Finset (Fin 11) := fun i => {vB11 i}
  let I_A : Finset (Fin 11) := {0, 1}
  let I_W : Finset (Fin 11) := ∅
  let I : Fin 8 → Finset (Fin 11) := fun i => {vB11 i}
  refine TNGenInvL9Derivable.tnDynBlockOpSwap (K := Fin 8) (F_A := F_A) (F_W := F_W)
    (I_A := I_A) (I_W := I_W) (F := F) (I := I) F8_L9
    (by decide) (by decide)
    (fun i => by fin_cases i <;> decide) (by decide)
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all <;> decide)
    (fun i => by fin_cases i <;> decide)
    (fun i => by
      rintro ⟨⟩ ⟨_, ⟨b, hb, hub⟩⟩
      simp only [F, Finset.mem_singleton] at hb; subst hb
      simp only [SemiMarkovianGraph.uHasChild, G11_Dia8_L9_conf] at hub
      fin_cases i <;> exact absurd hub (by decide))
    (by
      rintro ⟨⟩ ⟨_, ⟨b, hb, hub⟩⟩
      simp only [F_W, Finset.mem_singleton] at hb; subst hb
      simp only [SemiMarkovianGraph.uHasChild, G11_Dia8_L9_conf] at hub
      exact absurd hub (by decide))
    (fun i j _ => by
      rintro ⟨⟩ ⟨⟨b, hb, hub⟩, _⟩
      simp only [F, Finset.mem_singleton] at hb; subst hb
      simp only [SemiMarkovianGraph.uHasChild, G11_Dia8_L9_conf] at hub
      fin_cases i <;> exact absurd hub (by decide))
    (fun i => by
      rintro ⟨⟩ ⟨⟨b, hb, hub⟩, _⟩
      simp only [F, Finset.mem_singleton] at hb; subst hb
      simp only [SemiMarkovianGraph.uHasChild, G11_Dia8_L9_conf] at hub
      fin_cases i <;> exact absurd hub (by decide))
    (by decide)
    (fun i => by fin_cases i <;> decide) (by decide)
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all <;> decide)
    (fun i => by fin_cases i <;> decide)
    (by decide) (fun i => by fin_cases i <;> decide) (by decide)
    (by decide) (fun i => by fin_cases i <;> decide) (by decide)
    ?_ ?_ dynBlockOpSwapPath_8_L9
  · have h1 : (F_A ∪ Finset.univ.biUnion F) \ I_A = ({2, 3, 4, 5, 6, 7, 8, 9} : Finset (Fin 11)) := by decide
    have h2 : F_A ∪ Finset.univ.biUnion F = Finset.univ \ ({10} : Finset (Fin 11)) := by decide
    rw [h1, h2]
    exact TNGenInvL9Derivable.input (p := ({2, 3, 4, 5, 6, 7, 8, 9}, {10})) (by decide) (by decide)
  · intro S hS
    have h1 : (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) = {10} := by
      ext v; simp only [F, I, F_W, I_W, Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_singleton, Finset.notMem_empty, or_false]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩ | rfl, hnot⟩
        · exact absurd ⟨i, hi, rfl⟩ hnot
        · rfl
      · rintro rfl; refine ⟨Or.inr rfl, ?_⟩
        rintro ⟨i, _, hi⟩; fin_cases i <;> exact absurd hi (by decide)
    have h2 : S.biUnion F ∪ F_W = Finset.univ \ (Finset.univ \ (S.image vB11 ∪ {10})) := by
      ext v; simp only [F, F_W, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_union,
        Finset.mem_biUnion, Finset.mem_singleton, Finset.mem_image]
      constructor
      · rintro (⟨a, ha, rfl⟩ | rfl); exact Or.inl ⟨a, ha, rfl⟩; exact Or.inr rfl
      · rintro (⟨a, ha, rfl⟩ | rfl); exact Or.inl ⟨a, ha, rfl⟩; exact Or.inr rfl
    rw [h1, h2]
    exact TNGenInvL9Derivable.input (p := ({10}, Finset.univ \ (S.image vB11 ∪ {10})))
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨S, hS, rfl⟩))
      (Finset.disjoint_left.mpr fun v hvE hvY => by
        rw [Finset.mem_singleton.mp hvE] at hvY
        exact (Finset.mem_sdiff.mp hvY).2 (Finset.mem_union_right _ (Finset.mem_singleton_self _)))

theorem diamond8_L9_conf_PGIdentifiable :
    PGIdentifiable G11_Dia8_L9_conf S11_Dia8_L9_conf {10} ∅ :=
  TNGenInvL9Identifies.sound diamond8_L9_conf_TNGenInvL9Identifies

end Level9Witnesses

/-! ### Part 4A: Universal Static `BlockOpSwap` Obstruction on `F8_L9` -/

section StaticObstruction

/-- Universal `ZMod d` weighted potential on `BlockOpState K`. -/
def zmodPhi {K : Type} [Fintype K] {d : ℕ} (w : K → ZMod d) (st : BlockOpState K) : ZMod d :=
  (∑ i : K, if st.mask i then w i else 0)
  - (if st.sK then ∑ i : K, w i else 0)
  - (if st.sW then 1 else 0)
  + (∑ i : K, if st.op i = .leftFact then (1 : ZMod d) else 0)
  - (∑ i : K, if st.op i = .rightFact then (1 : ZMod d) else 0)

private lemma zmodPhi_step {K : Type} [Fintype K] [DecidableEq K] {d : ℕ}
    {ℱ : Finset (Finset K)} (w : K → ZMod d)
    (hw : ∀ S ∈ ℱ, (∑ i ∈ S, w i) = 1)
    {st₁ st₂ : BlockOpState K} (hstep : BlockOpSwapStep ℱ st₁ st₂) :
    zmodPhi w st₁ = zmodPhi w st₂ := by
  cases hstep with
  | swapK12 sW op =>
    unfold zmodPhi; simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero]; ring
  | swapK21 sW op =>
    unfold zmodPhi; simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero]; ring
  | swapSet sK sW mask op S hS hmask _ =>
    unfold zmodPhi
    have hsplit : (∑ i : K, if (if i ∈ S then !sW else mask i) then w i else 0) -
        (∑ i : K, if mask i then w i else 0) =
        if sW then -(∑ i ∈ S, w i) else (∑ i ∈ S, w i) := by
      rw [← Finset.sum_sub_distrib]
      have hsub : (∑ i : K, ((if (if i ∈ S then !sW else mask i) then w i else 0) -
          (if mask i then w i else 0))) =
        ∑ i ∈ S, ((if !sW then w i else 0) - (if sW then w i else 0)) := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · apply Finset.sum_congr rfl; intro i hi; simp [hi, hmask i hi]
        · intro i _ hi; simp [hi]
      rw [hsub]
      cases sW <;> simp [Finset.sum_neg_distrib]
    have h1 : (∑ i : K, if (if i ∈ S then !sW else mask i) then w i else 0) =
        (∑ i : K, if mask i then w i else 0) + (if sW then -(1 : ZMod d) else 1) := by
      rw [hw S hS] at hsplit
      have h' := eq_add_of_sub_eq hsplit
      rw [add_comm] at h'
      exact h'
    rw [h1]; cases sW <;> simp <;> ring
  | insProj1 sK sW mask op i₀ _ ho =>
    unfold zmodPhi
    have hL : (∑ i : K, if Function.update op i₀ .proj1 i = .leftFact then (1 : ZMod d) else 0) =
        ∑ i : K, if op i = .leftFact then (1 : ZMod d) else 0 :=
      Finset.sum_congr rfl fun i _ => by
        by_cases hi : i = i₀
        · subst hi; simp [Function.update, ho]
        · simp [Function.update, hi]
    have hR : (∑ i : K, if Function.update op i₀ .proj1 i = .rightFact then (1 : ZMod d) else 0) =
        ∑ i : K, if op i = .rightFact then (1 : ZMod d) else 0 :=
      Finset.sum_congr rfl fun i _ => by
        by_cases hi : i = i₀
        · subst hi; simp [Function.update, ho]
        · simp [Function.update, hi]
    rw [hL, hR]
  | remProj1 sK sW mask op i₀ _ ho =>
    unfold zmodPhi
    have hL : (∑ i : K, if Function.update op i₀ .free i = .leftFact then (1 : ZMod d) else 0) =
        ∑ i : K, if op i = .leftFact then (1 : ZMod d) else 0 :=
      Finset.sum_congr rfl fun i _ => by
        by_cases hi : i = i₀
        · subst hi; simp [Function.update, ho]
        · simp [Function.update, hi]
    have hR : (∑ i : K, if Function.update op i₀ .free i = .rightFact then (1 : ZMod d) else 0) =
        ∑ i : K, if op i = .rightFact then (1 : ZMod d) else 0 :=
      Finset.sum_congr rfl fun i _ => by
        by_cases hi : i = i₀
        · subst hi; simp [Function.update, ho]
        · simp [Function.update, hi]
    rw [hL, hR]
  | insProj2 sK sW mask op i₀ _ ho =>
    unfold zmodPhi
    have hL : (∑ i : K, if Function.update op i₀ .proj2 i = .leftFact then (1 : ZMod d) else 0) =
        ∑ i : K, if op i = .leftFact then (1 : ZMod d) else 0 :=
      Finset.sum_congr rfl fun i _ => by
        by_cases hi : i = i₀
        · subst hi; simp [Function.update, ho]
        · simp [Function.update, hi]
    have hR : (∑ i : K, if Function.update op i₀ .proj2 i = .rightFact then (1 : ZMod d) else 0) =
        ∑ i : K, if op i = .rightFact then (1 : ZMod d) else 0 :=
      Finset.sum_congr rfl fun i _ => by
        by_cases hi : i = i₀
        · subst hi; simp [Function.update, ho]
        · simp [Function.update, hi]
    rw [hL, hR]
  | remProj2 sK sW mask op i₀ _ ho =>
    unfold zmodPhi
    have hL : (∑ i : K, if Function.update op i₀ .free i = .leftFact then (1 : ZMod d) else 0) =
        ∑ i : K, if op i = .leftFact then (1 : ZMod d) else 0 :=
      Finset.sum_congr rfl fun i _ => by
        by_cases hi : i = i₀
        · subst hi; simp [Function.update, ho]
        · simp [Function.update, hi]
    have hR : (∑ i : K, if Function.update op i₀ .free i = .rightFact then (1 : ZMod d) else 0) =
        ∑ i : K, if op i = .rightFact then (1 : ZMod d) else 0 :=
      Finset.sum_congr rfl fun i _ => by
        by_cases hi : i = i₀
        · subst hi; simp [Function.update, ho]
        · simp [Function.update, hi]
    rw [hL, hR]
  | swapP1L sK mask op i₀ _ ho =>
    unfold zmodPhi
    have hL : (∑ i : K, if Function.update op i₀ .leftFact i = .leftFact then (1 : ZMod d) else 0) =
        (∑ i : K, if op i = .leftFact then (1 : ZMod d) else 0) + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hrest : (∑ i ∈ Finset.univ.erase i₀,
          if Function.update op i₀ .leftFact i = .leftFact then (1 : ZMod d) else 0) =
        ∑ i ∈ Finset.univ.erase i₀, if op i = .leftFact then (1 : ZMod d) else 0 :=
        Finset.sum_congr rfl fun i hi => by simp [Function.update, (Finset.mem_erase.mp hi).1]
      rw [hrest]; simp [Function.update, ho]; ring
    have hR : (∑ i : K, if Function.update op i₀ .leftFact i = .rightFact then (1 : ZMod d) else 0) =
        ∑ i : K, if op i = .rightFact then (1 : ZMod d) else 0 :=
      Finset.sum_congr rfl fun i _ => by
        by_cases hi : i = i₀
        · subst hi; simp [Function.update, ho]
        · simp [Function.update, hi]
    rw [hL, hR]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
  | swapLP1 sK mask op i₀ _ ho =>
    unfold zmodPhi
    have hL : (∑ i : K, if Function.update op i₀ .proj1 i = .leftFact then (1 : ZMod d) else 0) + 1 =
        ∑ i : K, if op i = .leftFact then (1 : ZMod d) else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hrest : (∑ i ∈ Finset.univ.erase i₀,
          if Function.update op i₀ .proj1 i = .leftFact then (1 : ZMod d) else 0) =
        ∑ i ∈ Finset.univ.erase i₀, if op i = .leftFact then (1 : ZMod d) else 0 :=
        Finset.sum_congr rfl fun i hi => by simp [Function.update, (Finset.mem_erase.mp hi).1]
      rw [hrest]; simp [Function.update, ho]; ring
    have hR : (∑ i : K, if Function.update op i₀ .proj1 i = .rightFact then (1 : ZMod d) else 0) =
        ∑ i : K, if op i = .rightFact then (1 : ZMod d) else 0 :=
      Finset.sum_congr rfl fun i _ => by
        by_cases hi : i = i₀
        · subst hi; simp [Function.update, ho]
        · simp [Function.update, hi]
    rw [← hL, hR]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
  | swapQ2R sK mask op i₀ _ ho =>
    unfold zmodPhi
    have hL : (∑ i : K, if Function.update op i₀ .rightFact i = .leftFact then (1 : ZMod d) else 0) =
        ∑ i : K, if op i = .leftFact then (1 : ZMod d) else 0 :=
      Finset.sum_congr rfl fun i _ => by
        by_cases hi : i = i₀
        · subst hi; simp [Function.update, ho]
        · simp [Function.update, hi]
    have hR : (∑ i : K, if Function.update op i₀ .rightFact i = .rightFact then (1 : ZMod d) else 0) =
        (∑ i : K, if op i = .rightFact then (1 : ZMod d) else 0) + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hrest : (∑ i ∈ Finset.univ.erase i₀,
          if Function.update op i₀ .rightFact i = .rightFact then (1 : ZMod d) else 0) =
        ∑ i ∈ Finset.univ.erase i₀, if op i = .rightFact then (1 : ZMod d) else 0 :=
        Finset.sum_congr rfl fun i hi => by simp [Function.update, (Finset.mem_erase.mp hi).1]
      rw [hrest]; simp [Function.update, ho]; ring
    rw [hL, hR]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
  | swapRQ2 sK mask op i₀ _ ho =>
    unfold zmodPhi
    have hL : (∑ i : K, if Function.update op i₀ .proj2 i = .leftFact then (1 : ZMod d) else 0) =
        ∑ i : K, if op i = .leftFact then (1 : ZMod d) else 0 :=
      Finset.sum_congr rfl fun i _ => by
        by_cases hi : i = i₀
        · subst hi; simp [Function.update, ho]
        · simp [Function.update, hi]
    have hR : (∑ i : K, if Function.update op i₀ .proj2 i = .rightFact then (1 : ZMod d) else 0) + 1 =
        ∑ i : K, if op i = .rightFact then (1 : ZMod d) else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hrest : (∑ i ∈ Finset.univ.erase i₀,
          if Function.update op i₀ .proj2 i = .rightFact then (1 : ZMod d) else 0) =
        ∑ i ∈ Finset.univ.erase i₀, if op i = .rightFact then (1 : ZMod d) else 0 :=
        Finset.sum_congr rfl fun i hi => by simp [Function.update, (Finset.mem_erase.mp hi).1]
      rw [hrest]; simp [Function.update, ho]; ring
    rw [hL, ← hR]; simp only [Bool.false_eq_true, ↓reduceIte]; ring

/-- **Universal `ZMod d` Obstruction to `BlockOpSwapStep`:** if `d ≥ 2` and `w : K → ZMod d`
gives `∑_{i ∈ S} w i = 1` for every `S ∈ ℱ`, then `BlockOpSwapStep ℱ` can NEVER reach `goal`! -/
theorem not_blockOpSwap_of_zmod_weight {K : Type} [Fintype K] [DecidableEq K]
    (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    {ℱ : Finset (Finset K)} (w : K → ZMod d)
    (hw : ∀ S ∈ ℱ, (∑ i ∈ S, w i) = 1) :
    ¬ Relation.ReflTransGen (BlockOpSwapStep ℱ)
      ⟨false, false, fun _ => false, fun _ => .free⟩
      ⟨true, true, fun _ => true, fun _ => .free⟩ := by
  intro hp
  have hpres : ∀ {s₁ s₂ : BlockOpState K},
      Relation.ReflTransGen (BlockOpSwapStep ℱ) s₁ s₂ →
      zmodPhi w s₁ = zmodPhi w s₂ := by
    intro s₁ s₂ hr
    induction hr with
    | refl => rfl
    | tail _ hst ih => exact ih.trans (zmodPhi_step w hw hst)
  have heq := hpres hp
  unfold zmodPhi at heq
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, sub_zero, add_zero, sub_self,
    zero_sub, reduceCtorEq] at heq
  have h10 : (1 : ZMod d) = 0 := by
    have h0 : (0 : ZMod d) = -1 := by simpa using heq
    exact neg_eq_zero.mp h0.symm
  haveI : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr (by omega)
  exact one_ne_zero h10

/-- Universal integer potential on `BlockOpState K` tracking only active singleton blocks `{i} ∈ ℱ`. -/
def intPhi {K : Type} [Fintype K] [DecidableEq K]
    (ℱ : Finset (Finset K)) (w : K → ℤ) (st : BlockOpState K) : ℤ :=
  (∑ i : K, if st.mask i then w i else 0)
  - (if st.sK then ∑ i : K, w i else 0)
  - (if st.sW then 1 else 0)
  + (∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ st.op i = .leftFact then (1 : ℤ) else 0)
  - (∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ st.op i = .rightFact then (1 : ℤ) else 0)

/-- **Universal Integer Weight-2 Obstruction to `BlockOpSwapStep` (`not_blockOpSwap_of_int_weight_two`):**
If `w : K → ℤ` has total weight `2` and every `S ∈ ℱ` either has weight `1` or covers every nonzero-weight
and every singleton-premise block, then `intPhi ℱ w st ∈ {0, 1}` is an EXACT invariant of `BlockOpSwapStep ℱ`,
while `intPhi ℱ w goal = -1`! This kills 11 of the 14 singleton configurations on `F8_L9` purely algebraically! -/
theorem not_blockOpSwap_of_int_weight_two {K : Type} [Fintype K] [DecidableEq K]
    {ℱ : Finset (Finset K)} (w : K → ℤ)
    (htot : (∑ i : K, w i) = 2)
    (hw : ∀ S ∈ ℱ, (∑ i ∈ S, w i) = 1 ∨
      ((∀ i : K, w i ≠ 0 → i ∈ S) ∧ (∀ i : K, ({i} : Finset K) ∈ ℱ → i ∈ S))) :
    ¬ Relation.ReflTransGen (BlockOpSwapStep ℱ)
      ⟨false, false, fun _ => false, fun _ => .free⟩
      ⟨true, true, fun _ => true, fun _ => .free⟩ := by
  have hstep : ∀ {s₁ s₂ : BlockOpState K}, BlockOpSwapStep ℱ s₁ s₂ →
      (intPhi ℱ w s₁ = 0 ∨ intPhi ℱ w s₁ = 1) →
      (intPhi ℱ w s₂ = 0 ∨ intPhi ℱ w s₂ = 1) := by
    intro s₁ s₂ hs h01
    cases hs with
    | swapK12 sW op =>
      have heq : intPhi ℱ w ⟨true, sW, fun _ => true, op⟩ = intPhi ℱ w ⟨false, sW, fun _ => false, op⟩ := by
        unfold intPhi; simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero]; ring
      rwa [heq]
    | swapK21 sW op =>
      have heq : intPhi ℱ w ⟨false, sW, fun _ => false, op⟩ = intPhi ℱ w ⟨true, sW, fun _ => true, op⟩ := by
        unfold intPhi; simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero]; ring
      rwa [heq]
    | swapSet sK sW mask op S hS hmask hop =>
      rcases hw S hS with h1 | ⟨hcov_w, hcov_sing⟩
      · have heq : intPhi ℱ w ⟨sK, !sW, fun i => if i ∈ S then !sW else mask i, op⟩ =
            intPhi ℱ w ⟨sK, sW, mask, op⟩ := by
          unfold intPhi
          have hsplit : (∑ i : K, if (if i ∈ S then !sW else mask i) then w i else 0) -
              (∑ i : K, if mask i then w i else 0) =
              if sW then -(∑ i ∈ S, w i) else (∑ i ∈ S, w i) := by
            rw [← Finset.sum_sub_distrib]
            have hsub : (∑ i : K, ((if (if i ∈ S then !sW else mask i) then w i else 0) -
                (if mask i then w i else 0))) =
              ∑ i ∈ S, ((if !sW then w i else 0) - (if sW then w i else 0)) := by
              rw [← Finset.sum_subset (Finset.subset_univ S)]
              · apply Finset.sum_congr rfl; intro i hi; simp [hi, hmask i hi]
              · intro i _ hi; simp [hi]
            rw [hsub]; cases sW <;> simp [Finset.sum_neg_distrib]
          rw [h1] at hsplit
          have hsum : (∑ i : K, if (if i ∈ S then !sW else mask i) then w i else 0) =
              (∑ i : K, if mask i then w i else 0) + (if sW then (-1 : ℤ) else 1) := by
            cases sW <;> simp at hsplit ⊢ <;> linarith
          rw [hsum]; cases sW <;> simp <;> ring
        rwa [heq]
      · have hL0 : (∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ op i = .leftFact then (1 : ℤ) else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => by
            by_cases hi : ({i} : Finset K) ∈ ℱ
            · simp [hi, hop i (hcov_sing i hi)]
            · simp [hi]
        have hR0 : (∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ op i = .rightFact then (1 : ℤ) else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => by
            by_cases hi : ({i} : Finset K) ∈ ℱ
            · simp [hi, hop i (hcov_sing i hi)]
            · simp [hi]
        have hsum1 : (∑ i : K, if mask i then w i else 0) = if sW then 2 else 0 := by
          have : (∑ i : K, if mask i then w i else 0) = ∑ i : K, if sW then w i else 0 :=
            Finset.sum_congr rfl fun i _ => by
              by_cases hw0 : w i = 0
              · simp [hw0]
              · simp [hmask i (hcov_w i hw0)]
          rw [this]; cases sW <;> simp [htot]
        have hsum2 : (∑ i : K, if (if i ∈ S then !sW else mask i) then w i else 0) =
            if !sW then 2 else 0 := by
          have : (∑ i : K, if (if i ∈ S then !sW else mask i) then w i else 0) =
              ∑ i : K, if !sW then w i else 0 :=
            Finset.sum_congr rfl fun i _ => by
              by_cases hw0 : w i = 0
              · simp [hw0]
              · simp [hcov_w i hw0]
          rw [this]; cases sW <;> simp [htot]
        unfold intPhi at h01 ⊢
        rw [hL0, hR0, htot, hsum1] at h01
        rw [hL0, hR0, htot, hsum2]
        cases sK <;> cases sW <;> simp_all
    | insProj1 sK sW mask op i₀ _ ho =>
      have heq : intPhi ℱ w ⟨sK, sW, mask, Function.update op i₀ .proj1⟩ = intPhi ℱ w ⟨sK, sW, mask, op⟩ := by
        unfold intPhi
        have hL : (∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ Function.update op i₀ .proj1 i = .leftFact then (1 : ℤ) else 0) =
            ∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ op i = .leftFact then (1 : ℤ) else 0 :=
          Finset.sum_congr rfl fun i _ => by
            by_cases hi : i = i₀
            · subst hi; simp [Function.update, ho]
            · simp [Function.update, hi]
        have hR : (∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ Function.update op i₀ .proj1 i = .rightFact then (1 : ℤ) else 0) =
            ∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ op i = .rightFact then (1 : ℤ) else 0 :=
          Finset.sum_congr rfl fun i _ => by
            by_cases hi : i = i₀
            · subst hi; simp [Function.update, ho]
            · simp [Function.update, hi]
        rw [hL, hR]
      rwa [heq]
    | remProj1 sK sW mask op i₀ _ ho =>
      have heq : intPhi ℱ w ⟨sK, sW, mask, Function.update op i₀ .free⟩ = intPhi ℱ w ⟨sK, sW, mask, op⟩ := by
        unfold intPhi
        have hL : (∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ Function.update op i₀ .free i = .leftFact then (1 : ℤ) else 0) =
            ∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ op i = .leftFact then (1 : ℤ) else 0 :=
          Finset.sum_congr rfl fun i _ => by
            by_cases hi : i = i₀
            · subst hi; simp [Function.update, ho]
            · simp [Function.update, hi]
        have hR : (∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ Function.update op i₀ .free i = .rightFact then (1 : ℤ) else 0) =
            ∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ op i = .rightFact then (1 : ℤ) else 0 :=
          Finset.sum_congr rfl fun i _ => by
            by_cases hi : i = i₀
            · subst hi; simp [Function.update, ho]
            · simp [Function.update, hi]
        rw [hL, hR]
      rwa [heq]
    | insProj2 sK sW mask op i₀ _ ho =>
      have heq : intPhi ℱ w ⟨sK, sW, mask, Function.update op i₀ .proj2⟩ = intPhi ℱ w ⟨sK, sW, mask, op⟩ := by
        unfold intPhi
        have hL : (∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ Function.update op i₀ .proj2 i = .leftFact then (1 : ℤ) else 0) =
            ∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ op i = .leftFact then (1 : ℤ) else 0 :=
          Finset.sum_congr rfl fun i _ => by
            by_cases hi : i = i₀
            · subst hi; simp [Function.update, ho]
            · simp [Function.update, hi]
        have hR : (∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ Function.update op i₀ .proj2 i = .rightFact then (1 : ℤ) else 0) =
            ∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ op i = .rightFact then (1 : ℤ) else 0 :=
          Finset.sum_congr rfl fun i _ => by
            by_cases hi : i = i₀
            · subst hi; simp [Function.update, ho]
            · simp [Function.update, hi]
        rw [hL, hR]
      rwa [heq]
    | remProj2 sK sW mask op i₀ _ ho =>
      have heq : intPhi ℱ w ⟨sK, sW, mask, Function.update op i₀ .free⟩ = intPhi ℱ w ⟨sK, sW, mask, op⟩ := by
        unfold intPhi
        have hL : (∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ Function.update op i₀ .free i = .leftFact then (1 : ℤ) else 0) =
            ∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ op i = .leftFact then (1 : ℤ) else 0 :=
          Finset.sum_congr rfl fun i _ => by
            by_cases hi : i = i₀
            · subst hi; simp [Function.update, ho]
            · simp [Function.update, hi]
        have hR : (∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ Function.update op i₀ .free i = .rightFact then (1 : ℤ) else 0) =
            ∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ op i = .rightFact then (1 : ℤ) else 0 :=
          Finset.sum_congr rfl fun i _ => by
            by_cases hi : i = i₀
            · subst hi; simp [Function.update, ho]
            · simp [Function.update, hi]
        rw [hL, hR]
      rwa [heq]
    | swapP1L sK mask op i₀ hi₀ ho =>
      have heq : intPhi ℱ w ⟨sK, true, mask, Function.update op i₀ .leftFact⟩ = intPhi ℱ w ⟨sK, false, mask, op⟩ := by
        unfold intPhi
        have hL : (∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ Function.update op i₀ .leftFact i = .leftFact then (1 : ℤ) else 0) =
            (∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ op i = .leftFact then (1 : ℤ) else 0) + 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          have hrest : (∑ i ∈ Finset.univ.erase i₀,
              if ({i} : Finset K) ∈ ℱ ∧ Function.update op i₀ .leftFact i = .leftFact then (1 : ℤ) else 0) =
            ∑ i ∈ Finset.univ.erase i₀, if ({i} : Finset K) ∈ ℱ ∧ op i = .leftFact then (1 : ℤ) else 0 :=
            Finset.sum_congr rfl fun i hi => by simp [Function.update, (Finset.mem_erase.mp hi).1]
          rw [hrest]; simp [Function.update, hi₀, ho]; ring
        have hR : (∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ Function.update op i₀ .leftFact i = .rightFact then (1 : ℤ) else 0) =
            ∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ op i = .rightFact then (1 : ℤ) else 0 :=
          Finset.sum_congr rfl fun i _ => by
            by_cases hi : i = i₀
            · subst hi; simp [Function.update, ho]
            · simp [Function.update, hi]
        rw [hL, hR]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
      rwa [heq]
    | swapLP1 sK mask op i₀ hi₀ ho =>
      have heq : intPhi ℱ w ⟨sK, false, mask, Function.update op i₀ .proj1⟩ = intPhi ℱ w ⟨sK, true, mask, op⟩ := by
        unfold intPhi
        have hL : (∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ Function.update op i₀ .proj1 i = .leftFact then (1 : ℤ) else 0) + 1 =
            ∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ op i = .leftFact then (1 : ℤ) else 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          have hrest : (∑ i ∈ Finset.univ.erase i₀,
              if ({i} : Finset K) ∈ ℱ ∧ Function.update op i₀ .proj1 i = .leftFact then (1 : ℤ) else 0) =
            ∑ i ∈ Finset.univ.erase i₀, if ({i} : Finset K) ∈ ℱ ∧ op i = .leftFact then (1 : ℤ) else 0 :=
            Finset.sum_congr rfl fun i hi => by simp [Function.update, (Finset.mem_erase.mp hi).1]
          rw [hrest]; simp [Function.update, hi₀, ho]; ring
        have hR : (∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ Function.update op i₀ .proj1 i = .rightFact then (1 : ℤ) else 0) =
            ∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ op i = .rightFact then (1 : ℤ) else 0 :=
          Finset.sum_congr rfl fun i _ => by
            by_cases hi : i = i₀
            · subst hi; simp [Function.update, ho]
            · simp [Function.update, hi]
        rw [← hL, hR]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
      rwa [heq]
    | swapQ2R sK mask op i₀ hi₀ ho =>
      have heq : intPhi ℱ w ⟨sK, false, mask, Function.update op i₀ .rightFact⟩ = intPhi ℱ w ⟨sK, true, mask, op⟩ := by
        unfold intPhi
        have hL : (∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ Function.update op i₀ .rightFact i = .leftFact then (1 : ℤ) else 0) =
            ∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ op i = .leftFact then (1 : ℤ) else 0 :=
          Finset.sum_congr rfl fun i _ => by
            by_cases hi : i = i₀
            · subst hi; simp [Function.update, ho]
            · simp [Function.update, hi]
        have hR : (∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ Function.update op i₀ .rightFact i = .rightFact then (1 : ℤ) else 0) =
            (∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ op i = .rightFact then (1 : ℤ) else 0) + 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          have hrest : (∑ i ∈ Finset.univ.erase i₀,
              if ({i} : Finset K) ∈ ℱ ∧ Function.update op i₀ .rightFact i = .rightFact then (1 : ℤ) else 0) =
            ∑ i ∈ Finset.univ.erase i₀, if ({i} : Finset K) ∈ ℱ ∧ op i = .rightFact then (1 : ℤ) else 0 :=
            Finset.sum_congr rfl fun i hi => by simp [Function.update, (Finset.mem_erase.mp hi).1]
          rw [hrest]; simp [Function.update, hi₀, ho]; ring
        rw [hL, hR]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
      rwa [heq]
    | swapRQ2 sK mask op i₀ hi₀ ho =>
      have heq : intPhi ℱ w ⟨sK, true, mask, Function.update op i₀ .proj2⟩ = intPhi ℱ w ⟨sK, false, mask, op⟩ := by
        unfold intPhi
        have hL : (∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ Function.update op i₀ .proj2 i = .leftFact then (1 : ℤ) else 0) =
            ∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ op i = .leftFact then (1 : ℤ) else 0 :=
          Finset.sum_congr rfl fun i _ => by
            by_cases hi : i = i₀
            · subst hi; simp [Function.update, ho]
            · simp [Function.update, hi]
        have hR : (∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ Function.update op i₀ .proj2 i = .rightFact then (1 : ℤ) else 0) + 1 =
            ∑ i : K, if ({i} : Finset K) ∈ ℱ ∧ op i = .rightFact then (1 : ℤ) else 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          have hrest : (∑ i ∈ Finset.univ.erase i₀,
              if ({i} : Finset K) ∈ ℱ ∧ Function.update op i₀ .proj2 i = .rightFact then (1 : ℤ) else 0) =
            ∑ i ∈ Finset.univ.erase i₀, if ({i} : Finset K) ∈ ℱ ∧ op i = .rightFact then (1 : ℤ) else 0 :=
            Finset.sum_congr rfl fun i hi => by simp [Function.update, (Finset.mem_erase.mp hi).1]
          rw [hrest]; simp [Function.update, hi₀, ho]; ring
        rw [hL, ← hR]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
      rwa [heq]
  intro hp
  have hpres : ∀ {s₁ s₂ : BlockOpState K},
      Relation.ReflTransGen (BlockOpSwapStep ℱ) s₁ s₂ →
      (intPhi ℱ w s₁ = 0 ∨ intPhi ℱ w s₁ = 1) →
      (intPhi ℱ w s₂ = 0 ∨ intPhi ℱ w s₂ = 1) := by
    intro s₁ s₂ hr
    induction hr with
    | refl => exact id
    | tail _ hs ih => exact fun h => hstep hs (ih h)
  have h0 : intPhi ℱ w ⟨false, false, fun _ => false, fun _ => .free⟩ = 0 := by
    unfold intPhi; simp
  have hgoal := hpres hp (Or.inl h0)
  have hg : intPhi ℱ w ⟨true, true, fun _ => true, fun _ => .free⟩ = -1 := by
    unfold intPhi; simp [htot]
  rw [hg] at hgoal; omega

/-- Primary `ZMod 3` weight `w8 = (2, 1, 1, 2, 2, 2, 2, 2)` on `Fin 8`. -/
def w8Mod3 (j : Fin 8) : ZMod 3 :=
  if j = 1 ∨ j = 2 then 1 else 2

lemma w8Mod3_proper : ∀ S ∈ F8_L9, S ≠ Finset.univ → (∑ j ∈ S, w8Mod3 j) = 1 := by
  intro S hS hne
  simp only [F8_L9, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | decide
lemma w8Mod3_univ : (∑ j : Fin 8, w8Mod3 j) = 2 := by decide

/-- The 7 exact integer weight-2 vectors killing all 7 non-`{0,3}/{3,7}` non-singleton configs! -/
private def wInt7 (idx : Fin 7) (j : Fin 8) : ℤ :=
  match idx.val, j.val with
  | 0, 0 => 0  | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 1 | 0, 4 => -1 | 0, 5 => 0 | 0, 6 => 0  | 0, _ => 0
  | 1, 0 => 0  | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => 1  | 1, 5 => 0 | 1, 6 => -2 | 1, _ => 0
  | 2, 0 => -1 | 2, 1 => 1 | 2, 2 => 1 | 2, 3 => 2 | 2, 4 => -1 | 2, 5 => 1 | 2, 6 => 0  | 2, _ => -1
  | 3, 0 => 1  | 3, 1 => 1 | 3, 2 => 1 | 3, 3 => 0 | 3, 4 => 0  | 3, 5 => -1| 3, 6 => 0  | 3, _ => 0
  | 4, 0 => 1  | 4, 1 => 1 | 4, 2 => 1 | 4, 3 => 0 | 4, 4 => -1 | 4, 5 => 0 | 4, 6 => 0  | 4, _ => 0
  | 5, 0 => 1  | 5, 1 => 0 | 5, 2 => 1 | 5, 3 => 0 | 5, 4 => 0  | 5, 5 => 0 | 5, 6 => 0  | 5, _ => 0
  | _, 0 => 1  | _, 1 => 1 | _, 2 => 0 | _, 3 => 0 | _, 4 => 0  | _, 5 => 0 | _, 6 => 0  | _, _ => 0

private def killerSet7 (idx : Fin 7) : Finset (Fin 8) :=
  match idx.val with
  | 0 => {3, 5}
  | 1 => {4, 5}
  | 2 => {5, 6}
  | 3 => {0, 3, 4, 6, 7}
  | 4 => {0, 3, 5, 6, 7}
  | 5 => {0, 1, 3, 4, 5, 6, 7}
  | _ => {0, 2, 3, 4, 5, 6, 7}

private lemma wInt7_tot : ∀ idx : Fin 7, (∑ j : Fin 8, wInt7 idx j) = 2 := by decide

private lemma wInt7_proper : ∀ idx : Fin 7, ∀ T ∈ F8_L9, T ≠ Finset.univ →
    (∀ u ∈ killerSet7 idx, ∀ v ∈ killerSet7 idx, u ∈ T ↔ v ∈ T) →
    (∑ j ∈ T, wInt7 idx j) = 1 := by
  intro idx T hT hne hres
  simp only [F8_L9, Finset.mem_insert, Finset.mem_singleton] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · revert idx hres; decide
  · revert idx hres; decide
  · revert idx hres; decide
  · revert idx hres; decide
  · revert idx hres; decide
  · revert idx hres; decide
  · revert idx hres; decide
  · revert idx hres; decide
  · revert idx hres; decide
  · revert idx hres; decide
  · revert idx hres; decide
  · exact absurd rfl hne

/-- Bit-parallel reachability tables for the ONLY 2 remaining static configurations (up to `0 ↔ 7` symmetry):
`reachA8_mask` (`Sings ⊆ {{1}, {2}}`, 86 non-zero rows of 256-bit `Nat`) and
`reachB8_mask` (`Sings ⊆ {{0,3}, {1}, {2}}`, 428 non-zero rows of 128-bit `Nat`). -/
def reachA8_mask (sK sW : Bool) (o1 o2 : BlockOpKind) : Nat :=
  match sK, sW, o1, o2 with
  | false, false, .free     , .free      => 19601553741518584212116111409199178880297125620969363056763617048490103199421
  | false, false, .free     , .proj1     => 4986083962298408089758692225702880153870832262878331599315996343046458705421
  | false, false, .free     , .proj2     => 15983023345867065942776287177461139138001106102032403015938025679359684564669
  | false, false, .free     , .leftFact  => 913466861201261007647338698968518670401643334880689466090476294090227780875
  | false, false, .free     , .rightFact => 85676921774174756974444172552909983219144235367712300658935028784275544304598
  | false, false, .proj1    , .free      => 15862877637564531056977917226101458409578304711463727759507982053588075680305
  | false, false, .proj1    , .proj1     => 1360486070543033767352283892236687401968341446683199545918667772865919713793
  | false, false, .proj1    , .proj2     => 15862877637564531056977917226101458409578304711463727759507982053588075680305
  | false, false, .proj1    , .leftFact  => 906399472938843580601602083366548187975622704048783013349332142545134747907
  | false, false, .proj1    , .rightFact => 22225411223916632746532503648504149580831016521857389620903100569923241583378
  | false, false, .proj2    , .free      => 5127432158912511134756814482247019911113047545221522893461251571968428660413
  | false, false, .proj2    , .proj1     => 4986083962298408089758692225702880153870832262878331599315996343046458705421
  | false, false, .proj2    , .proj2     => 148415719678318760847019965190541550337073131878212457670326394922489664701
  | false, false, .proj2    , .leftFact  => 8834262288381440312382641034008734827638455146449455884078451807623122187
  | false, false, .proj2    , .rightFact => 85675148025362805833371532770986477251471818051566410482117488497401673706196
  | false, false, .leftFact , .free      => 934669025988513288784548545774430117679705227376408824313908748725506879779
  | false, false, .leftFact , .proj1     => 906399472938843580601602083366548187975622704048783013349332142545134747907
  | false, false, .leftFact , .proj2     => 30036427075633721449592487839920182105700347642168814107510906442902221091
  | false, false, .leftFact , .leftFact  => 1766847065604356761434153900492620606505157707976613185286037886273258242
  | false, false, .leftFact , .rightFact => 15862877637564531056977917226101458409578304711463727759507982053588075680305
  | false, false, .rightFact, .free      => 85676921774174756974444172552909983219144235367712300658935028784275544304598
  | false, false, .rightFact, .proj1     => 5899578377400227538305096941663900757210919161658995069879087295532205017862
  | false, false, .rightFact, .proj2     => 85675148025362805833371532770986477251471818051566410482117488497401673706196
  | false, false, .rightFact, .leftFact  => 4986083962298408089758692225702880153870832262878331599315996343046458705421
  | false, false, .rightFact, .rightFact => 96225564168127961629538036339414522680397337402394598839700601831663255534954
  | false, true , .free     , .free      => 85676921774173934215888410214502202669631686371708062875662869061861137476308
  | false, true , .free     , .proj1     => 5899578377399404779749334603256120207698370165654757286606927573117798189572
  | false, true , .free     , .proj2     => 85676921774174756974444172552909983219144235367712300658935028784275544304598
  | false, true , .free     , .leftFact  => 4986083962298408089758692225702880153870832262878331599315996343046458705421
  | false, true , .free     , .rightFact => 97130189892240455791202606851028053752110582566768393307003896177387295779912
  | false, true , .proj1    , .free      => 22225411223915809987976741310096369031318467525853151837630940847508834755088
  | false, true , .proj1    , .proj1     => 457634095227269710340199034309370599825004378921959102932256481654119334400
  | false, true , .proj1    , .proj2     => 22225411223916632746532503648504149580831016521857389620903100569923241583378
  | false, true , .proj1    , .leftFact  => 1360486070543033767352283892236687401968341446683199545918667772865919713793
  | false, true , .proj1    , .rightFact => 8228544996573924805072592257011455428786516479338834823391493897694329446400
  | false, true , .proj2    , .free      => 85676921774174756974444172552909983219144235367712300658935028784275544304598
  | false, true , .proj2    , .proj1     => 5899578377400227538305096941663900757210919161658995069879087295532205017862
  | false, true , .proj2    , .proj2     => 85675148025362805833371532770986477251471818051566410482117488497401673706196
  | false, true , .proj2    , .leftFact  => 4986083962298408089758692225702880153870832262878331599315996343046458705421
  | false, true , .proj2    , .rightFact => 96225564168127961629538036339414522680397337402394598839700601831663255534954
  | false, true , .leftFact , .free      => 15862877637564531056977917226101458409578304711463727759507982053588075680305
  | false, true , .leftFact , .proj1     => 1360486070543033767352283892236687401968341446683199545918667772865919713793
  | false, true , .leftFact , .proj2     => 15862877637564531056977917226101458409578304711463727759507982053588075680305
  | false, true , .leftFact , .leftFact  => 906399472938843580601602083366548187975622704048783013349332142545134747907
  | false, true , .leftFact , .rightFact => 22225411223916632746532503648504149580831016521857389620903100569923241583378
  | false, true , .rightFact, .free      => 97130189892250328893871754911921420346261170518819246706269812846360177719392
  | false, true , .rightFact, .proj1     => 2736935853846688280990203845299008230886463932275325588204416117844897433600
  | false, true , .rightFact, .proj2     => 96225564168127961629538036339414522680397337402394598839700601831663255534954
  | false, true , .rightFact, .leftFact  => 5899578377400227538305096941663900757210919161658995069879087295532205017862
  | false, true , .rightFact, .rightFact => 48321197277423931305196320886189332369374798725370194948244706696228035919872
  | true , false, .free     , .free      => 57896044618658097711785492504343953926634992332820282019728792003956564819968
  | true , false, .free     , .proj1     => 65189811886779377375026732745053025006047321766270048888224693438075394596928
  | true , false, .free     , .proj2     => 57896044618658097711785492504343953926634992332820282019728792003956564819968
  | true , false, .free     , .leftFact  => 72483134416887055175246164112315155461933079949678973944371883154673158340752
  | true , false, .proj1    , .free      => 59719487729785681441146873655529282826065689060906368375582182431739527825472
  | true , false, .proj1    , .proj1     => 96188315443076987667012600919020897359276573763330905126532255807311972968512
  | true , false, .proj1    , .proj2     => 57896046344121116129853587292354702099405144825785141538034678762960905568320
  | true , false, .proj1    , .leftFact  => 76102080750623837949081779364319928436503960817179969584993094236313906856148
  | true , false, .proj1    , .rightFact => 29175062170633044980692581810793291626568707761939629400760058700457956114432
  | true , false, .proj2    , .free      => 57896044618658097711785492504343953926634992332820282019728792003956564819968
  | true , false, .proj2    , .proj1     => 57896046344121116129853587292354702099405144825785141538034678762960905568320
  | true , false, .proj2    , .proj2     => 57896044618658097711785492504343953926634992332820282019728792003956564819968
  | true , false, .proj2    , .leftFact  => 58009122830856776142782767289226479937081793743232688559863213463932931948672
  | true , false, .leftFact , .free      => 61627625727364345900898616494998648818294615294844259905990380886617988546692
  | true , false, .leftFact , .proj1     => 76102080750623837949081779364319928436503960817179969584993094236313906856148
  | true , false, .leftFact , .proj2     => 58009122830856776142782767289226479937081793743232688559863213463932931948672
  | true , false, .leftFact , .leftFact  => 148415153510765842418434219907317097080955534064380287650313130964103255208
  | true , false, .leftFact , .rightFact => 57896046344121116129853587292354702099405144825785141538034678762960905568320
  | true , false, .rightFact, .proj1     => 29175062170633044980692581810793291626568707761939629400760058700457956114432
  | true , false, .rightFact, .leftFact  => 57896046344121116129853587292354702099405144825785141538034678762960905568320
  | true , true , .free     , .proj1     => 29203442151611099201396248673232147350422408145498994927206493027376732078080
  | true , true , .free     , .leftFact  => 65189811886779377375026732745053025006047321766270048888224693438075394596928
  | true , true , .proj1    , .free      => 29182157165877558535868498526403005557532132857829470782371667282187650105344
  | true , true , .proj1    , .proj1     => 29324057070767829237652321773848288043617405730454589495722457734512107356160
  | true , true , .proj1    , .proj2     => 29175062170633044980692581810793291626568707761939629400760058700457956114432
  | true , true , .proj1    , .leftFact  => 96188315443076987667012600919020897359276573763330905126532255807311972968512
  | true , true , .proj1    , .rightFact => 113519923912216882814667449755422895414801534237462105785737307675103854592
  | true , true , .proj2    , .proj1     => 29175062170633044980692581810793291626568707761939629400760058700457956114432
  | true , true , .proj2    , .leftFact  => 57896046344121116129853587292354702099405144825785141538034678762960905568320
  | true , true , .leftFact , .free      => 59719487729785681441146873655529282826065689060906368375582182431739527825472
  | true , true , .leftFact , .proj1     => 96188315443076987667012600919020897359276573763330905126532255807311972968512
  | true , true , .leftFact , .proj2     => 57896046344121116129853587292354702099405144825785141538034678762960905568320
  | true , true , .leftFact , .leftFact  => 76102080750623837949081779364319928436503960817179969584993094236313906856148
  | true , true , .leftFact , .rightFact => 29175062170633044980692581810793291626568707761939629400760058700457956114432
  | true , true , .rightFact, .proj1     => 113519923912216882814667449755422895414801534237462105785737307675103854592
  | true , true , .rightFact, .leftFact  => 29175062170633044980692581810793291626568707761939629400760058700457956114432
  | _, _, _, _ => 0

def reachB8_mask (sK sW : Bool) (o03 o1 o2 : BlockOpKind) : Nat :=
  match sK, sW, o03, o1, o2 with
  | false, false, .free     , .free     , .free      => 167602635180119541459944285804674579991
  | false, false, .free     , .free     , .proj1     => 18645680631857524796301060860898315783
  | false, false, .free     , .free     , .proj2     => 156968811213840214476281483723843991063
  | false, false, .free     , .free     , .leftFact  => 9309809659266376041477701558986016513
  | false, false, .free     , .free     , .rightFact => 309037690190086452719739891942108489854
  | false, false, .free     , .proj1    , .free      => 66560441336521992434368878231814287891
  | false, false, .free     , .proj1    , .proj1     => 2674093730302702250278455070592991747
  | false, false, .free     , .proj1    , .proj2     => 66560441336521992434224763043738432019
  | false, false, .free     , .proj1    , .leftFact  => 3992896725388705636505651447576331009
  | false, false, .free     , .proj1    , .rightFact => 42795924843998482982840839767154761778
  | false, false, .free     , .proj2    , .free      => 125067339315002233525725423045579791895
  | false, false, .free     , .proj2    , .proj1     => 18645680631857524796156945672822459911
  | false, false, .free     , .proj2    , .proj2     => 111764634197997827818086465405025801239
  | false, false, .free     , .proj2    , .leftFact  => 6651353667696544295598029835797333249
  | false, false, .free     , .proj2    , .rightFact => 309037690190086452717289933744818940030
  | false, false, .free     , .leftFact , .free      => 25260548460899387256393851893215073025
  | false, false, .free     , .leftFact , .proj1     => 3992896725388705636505651447576331009
  | false, false, .free     , .leftFact , .proj2     => 22602092469329555510514180170026389761
  | false, false, .free     , .leftFact , .leftFact  => 1329228233469417601243012527852421376
  | false, false, .free     , .leftFact , .rightFact => 66560441336521992434224763043738432019
  | false, false, .free     , .rightFact, .free      => 309037690190086452718010509685198219390
  | false, false, .free     , .rightFact, .proj1     => 10706800080366055979499378920038860814
  | false, false, .free     , .rightFact, .proj2     => 309037690190086452717289933744818940030
  | false, false, .free     , .rightFact, .leftFact  => 18645680631857524796156945672822459911
  | false, false, .free     , .rightFact, .rightFact => 171350501922477883585532860221276324072
  | false, false, .proj1    , .free     , .free      => 111764620887665731290858585968241562645
  | false, false, .proj1    , .free     , .proj1     => 5342974881027781011364271559849280517
  | false, false, .proj1    , .free     , .proj2     => 111764620887665731290570355592089850901
  | false, false, .proj1    , .free     , .leftFact  => 6651352875414871892468394650524517633
  | false, false, .proj1    , .free     , .rightFact => 85508448414754990138599180757928788052
  | false, false, .proj1    , .proj1    , .free      => 21356261785378253577879170495387013137
  | false, false, .proj1    , .proj1    , .proj1     => 5212579577623489192638581336702977
  | false, false, .proj1    , .proj1    , .proj2     => 21356261785378253577879170495387013137
  | false, false, .proj1    , .proj1    , .leftFact  => 1334440575362539380542908244628144385
  | false, false, .proj1    , .proj1    , .rightFact => 83401273241975827082498776380735504
  | false, false, .proj1    , .proj2    , .free      => 111764620887665731289705664463634715669
  | false, false, .proj1    , .proj2    , .proj1     => 5342974881027781011364271559849280517
  | false, false, .proj1    , .proj2    , .proj2     => 111764620887665731289345376493445075989
  | false, false, .proj1    , .proj2    , .leftFact  => 6651352875414871892396337056486589697
  | false, false, .proj1    , .proj2    , .rightFact => 85508448414754990138599180757928788052
  | false, false, .proj1    , .leftFact , .free      => 22602089775571869428244853868213637377
  | false, false, .proj1    , .leftFact , .proj1     => 1334440575362539380542908244628144385
  | false, false, .proj1    , .leftFact , .proj2     => 22602089775571869428172796274175709441
  | false, false, .proj1    , .leftFact , .leftFact  => 1329228075013083127981371601474093312
  | false, false, .proj1    , .leftFact , .rightFact => 21356261785378253577879170495387013137
  | false, false, .proj1    , .rightFact, .free      => 85508448414754990138599180757928788052
  | false, false, .proj1    , .rightFact, .proj1     => 20850318310493956770835800340299780
  | false, false, .proj1    , .rightFact, .proj2     => 85508448414754990138599180757928788052
  | false, false, .proj1    , .rightFact, .leftFact  => 5342974881027781011364271559849280517
  | false, false, .proj1    , .rightFact, .rightFact => 333605092967903308334498705418747968
  | false, false, .proj2    , .free     , .free      => 55838014292453810169085981311426505239
  | false, false, .proj2    , .free     , .proj1     => 13302705750829743784937070776042523143
  | false, false, .proj2    , .free     , .proj2     => 45204190326174483185711409606747628055
  | false, false, .proj2    , .free     , .leftFact  => 2658456783851504149009306908461498881
  | false, false, .proj2    , .free     , .rightFact => 223529241775331462581146622159042947198
  | false, false, .proj2    , .proj1    , .free      => 45204179551143738856489989211420762643
  | false, false, .proj2    , .proj1    , .proj1     => 2668881150725078761086097964249776643
  | false, false, .proj2    , .proj1    , .proj2     => 45204179551143738856345874023344906771
  | false, false, .proj2    , .proj1    , .leftFact  => 2658456150026166255962743202948186625
  | false, false, .proj2    , .proj1    , .rightFact => 42712523570756507155763126065663320114
  | false, false, .proj2    , .proj2    , .free      => 13302718427336502236020040056938564119
  | false, false, .proj2    , .proj2    , .proj1     => 13302705750829743784792955587966667271
  | false, false, .proj2    , .proj2    , .proj2     => 13310332096528741088911580725271
  | false, false, .proj2    , .proj2    , .leftFact  => 792281672403201692779310743553
  | false, false, .proj2    , .proj2    , .rightFact => 223529241775331462578696663961753397374
  | false, false, .proj2    , .leftFact , .free      => 2658458685327517828148998025001435649
  | false, false, .proj2    , .leftFact , .proj1     => 2658456150026166255962743202948186625
  | false, false, .proj2    , .leftFact , .proj2     => 2693757686082341383895850680321
  | false, false, .proj2    , .leftFact , .leftFact  => 158456334473261640926378328064
  | false, false, .proj2    , .leftFact , .rightFact => 45204179551143738856345874023344906771
  | false, false, .proj2    , .rightFact, .free      => 223529241775331462579417239902132676734
  | false, false, .proj2    , .rightFact, .proj1     => 10685949762055562022729950494666000398
  | false, false, .proj2    , .rightFact, .proj2     => 223529241775331462578696663961753397374
  | false, false, .proj2    , .rightFact, .leftFact  => 13302705750829743784792955587966667271
  | false, false, .proj2    , .rightFact, .rightFact => 171016896829509980277222005415310557416
  | false, false, .leftFact , .free     , .free      => 27919007146226905084542849918216508673
  | false, false, .leftFact , .free     , .proj1     => 6651352875414871892468394650524517633
  | false, false, .leftFact , .free     , .proj2     => 22602095163087241592855564065877070081
  | false, false, .leftFact , .free     , .leftFact  => 1329228391925752074504653454230749440
  | false, false, .leftFact , .free     , .rightFact => 111764620887665731290570355592089850901
  | false, false, .leftFact , .proj1    , .free      => 22602089775571869428244853868213637377
  | false, false, .leftFact , .proj1    , .proj1     => 1334440575362539380542908244628144385
  | false, false, .leftFact , .proj1    , .proj2     => 22602089775571869428172796274175709441
  | false, false, .leftFact , .proj1    , .leftFact  => 1329228075013083127981371601474093312
  | false, false, .leftFact , .proj1    , .rightFact => 21356261785378253577879170495387013137
  | false, false, .leftFact , .proj2    , .free      => 6651359213668251118009879290972538113
  | false, false, .leftFact , .proj2    , .proj1     => 6651352875414871892396337056486589697
  | false, false, .leftFact , .proj2    , .proj2     => 6655166048264370544455790362625
  | false, false, .leftFact , .proj2    , .leftFact  => 396140836201600846389655371776
  | false, false, .leftFact , .proj2    , .rightFact => 111764620887665731289345376493445075989
  | false, false, .leftFact , .leftFact , .free      => 1329229342663758914074499012500717824
  | false, false, .leftFact , .leftFact , .proj1     => 1329228075013083127981371601474093312
  | false, false, .leftFact , .leftFact , .proj2     => 1346878843041170691947925340160
  | false, false, .leftFact , .leftFact , .leftFact  => 79228167236630820463189164032
  | false, false, .leftFact , .leftFact , .rightFact => 22602089775571869428172796274175709441
  | false, false, .leftFact , .rightFact, .free      => 111764620887665731289705664463634715669
  | false, false, .leftFact , .rightFact, .proj1     => 5342974881027781011364271559849280517
  | false, false, .leftFact , .rightFact, .proj2     => 111764620887665731289345376493445075989
  | false, false, .leftFact , .rightFact, .leftFact  => 6651352875414871892396337056486589697
  | false, false, .leftFact , .rightFact, .rightFact => 85508448414754990138599180757928788052
  | false, false, .rightFact, .free     , .free      => 223529241775331462581723082911346370686
  | false, false, .rightFact, .free     , .proj1     => 10685949762055562022729950494666000398
  | false, false, .rightFact, .free     , .proj2     => 223529241775331462581146622159042947198
  | false, false, .rightFact, .free     , .leftFact  => 13302705750829743784937070776042523143
  | false, false, .rightFact, .free     , .rightFact => 171016896829509980277222005415310557416
  | false, false, .rightFact, .proj1    , .free      => 42712523570756507155763126065663320114
  | false, false, .rightFact, .proj1    , .proj1     => 10425159155246978385558637666893826
  | false, false, .rightFact, .proj1    , .proj2     => 42712523570756507155763126065663320114
  | false, false, .rightFact, .proj1    , .leftFact  => 2668881150725078761086097964249776643
  | false, false, .rightFact, .proj1    , .rightFact => 166802546483951654169501152657276960
  | false, false, .rightFact, .proj2    , .free      => 223529241775331462579417239902132676734
  | false, false, .rightFact, .proj2    , .proj1     => 10685949762055562022729950494666000398
  | false, false, .rightFact, .proj2    , .proj2     => 223529241775331462578696663961753397374
  | false, false, .rightFact, .proj2    , .leftFact  => 13302705750829743784792955587966667271
  | false, false, .rightFact, .proj2    , .rightFact => 171016896829509980277222005415310557416
  | false, false, .rightFact, .leftFact , .free      => 45204179551143738856489989211420762643
  | false, false, .rightFact, .leftFact , .proj1     => 2668881150725078761086097964249776643
  | false, false, .rightFact, .leftFact , .proj2     => 45204179551143738856345874023344906771
  | false, false, .rightFact, .leftFact , .leftFact  => 2658456150026166255962743202948186625
  | false, false, .rightFact, .leftFact , .rightFact => 42712523570756507155763126065663320114
  | false, false, .rightFact, .rightFact, .free      => 171016896829509980277222005415310557416
  | false, false, .rightFact, .rightFact, .proj1     => 41700636620987913542797500654551048
  | false, false, .rightFact, .rightFact, .proj2     => 171016896829509980277222005415310557416
  | false, false, .rightFact, .rightFact, .leftFact  => 10685949762055562022729950494666000398
  | false, false, .rightFact, .rightFact, .rightFact => 667210185935806616687011810420719744
  | false, true , .free     , .free     , .free      => 309037690190086452720316352694411913342
  | false, true , .free     , .free     , .proj1     => 10706800080366055979499378920038860814
  | false, true , .free     , .free     , .proj2     => 309037690190086452719739891942108489854
  | false, true , .free     , .free     , .leftFact  => 18645680631857524796301060860898315783
  | false, true , .free     , .free     , .rightFact => 171350501922477883585532860221276324072
  | false, true , .free     , .proj1    , .free      => 42795924843998482982840839767154761778
  | false, true , .free     , .proj1    , .proj1     => 10425159155246978385558637666893826
  | false, true , .free     , .proj1    , .proj2     => 42795924843998482982840839767154761778
  | false, true , .free     , .proj1    , .leftFact  => 2674093730302702250278455070592991747
  | false, true , .free     , .proj1    , .rightFact => 166802546483951654169501152657276960
  | false, true , .free     , .proj2    , .free      => 309037690190086452718010509685198219390
  | false, true , .free     , .proj2    , .proj1     => 10706800080366055979499378920038860814
  | false, true , .free     , .proj2    , .proj2     => 309037690190086452717289933744818940030
  | false, true , .free     , .proj2    , .leftFact  => 18645680631857524796156945672822459911
  | false, true , .free     , .proj2    , .rightFact => 171350501922477883585532860221276324072
  | false, true , .free     , .leftFact , .free      => 66560441336521992434368878231814287891
  | false, true , .free     , .leftFact , .proj1     => 2674093730302702250278455070592991747
  | false, true , .free     , .leftFact , .proj2     => 66560441336521992434224763043738432019
  | false, true , .free     , .leftFact , .leftFact  => 3992896725388705636505651447576331009
  | false, true , .free     , .leftFact , .rightFact => 42795924843998482982840839767154761778
  | false, true , .free     , .rightFact, .free      => 171350501922477883585532860221276324072
  | false, true , .free     , .rightFact, .proj1     => 41700636620987913542797500654551048
  | false, true , .free     , .rightFact, .proj2     => 171350501922477883585532860221276324072
  | false, true , .free     , .rightFact, .leftFact  => 10706800080366055979499378920038860814
  | false, true , .free     , .rightFact, .rightFact => 667210185935806616687011810420719744
  | false, true , .proj1    , .free     , .free      => 85508448414754990138599180757928788052
  | false, true , .proj1    , .free     , .proj1     => 20850318310493956770835800340299780
  | false, true , .proj1    , .free     , .proj2     => 85508448414754990138599180757928788052
  | false, true , .proj1    , .free     , .leftFact  => 5342974881027781011364271559849280517
  | false, true , .proj1    , .free     , .rightFact => 333605092967903308334498705418747968
  | false, true , .proj1    , .proj1    , .free      => 83401273241975827082498776380735504
  | false, true , .proj1    , .proj1    , .proj1     => 281474993487872
  | false, true , .proj1    , .proj1    , .proj2     => 83401273241975827082498776380735504
  | false, true , .proj1    , .proj1    , .leftFact  => 5212579577623489192638581336702977
  | false, true , .proj1    , .proj1    , .rightFact => 4503599895805952
  | false, true , .proj1    , .proj2    , .free      => 85508448414754990138599180757928788052
  | false, true , .proj1    , .proj2    , .proj1     => 20850318310493956770835800340299780
  | false, true , .proj1    , .proj2    , .proj2     => 85508448414754990138599180757928788052
  | false, true , .proj1    , .proj2    , .leftFact  => 5342974881027781011364271559849280517
  | false, true , .proj1    , .proj2    , .rightFact => 333605092967903308334498705418747968
  | false, true , .proj1    , .leftFact , .free      => 21356261785378253577879170495387013137
  | false, true , .proj1    , .leftFact , .proj1     => 5212579577623489192638581336702977
  | false, true , .proj1    , .leftFact , .proj2     => 21356261785378253577879170495387013137
  | false, true , .proj1    , .leftFact , .leftFact  => 1334440575362539380542908244628144385
  | false, true , .proj1    , .leftFact , .rightFact => 83401273241975827082498776380735504
  | false, true , .proj1    , .rightFact, .free      => 333605092967903308334498705418747968
  | false, true , .proj1    , .rightFact, .proj1     => 1125899973951488
  | false, true , .proj1    , .rightFact, .proj2     => 333605092967903308334498705418747968
  | false, true , .proj1    , .rightFact, .leftFact  => 20850318310493956770835800340299780
  | false, true , .proj1    , .rightFact, .rightFact => 18014399583223808
  | false, true , .proj2    , .free     , .free      => 223529241775331462581723082911346370686
  | false, true , .proj2    , .free     , .proj1     => 10685949762055562022729950494666000398
  | false, true , .proj2    , .free     , .proj2     => 223529241775331462581146622159042947198
  | false, true , .proj2    , .free     , .leftFact  => 13302705750829743784937070776042523143
  | false, true , .proj2    , .free     , .rightFact => 171016896829509980277222005415310557416
  | false, true , .proj2    , .proj1    , .free      => 42712523570756507155763126065663320114
  | false, true , .proj2    , .proj1    , .proj1     => 10425159155246978385558637666893826
  | false, true , .proj2    , .proj1    , .proj2     => 42712523570756507155763126065663320114
  | false, true , .proj2    , .proj1    , .leftFact  => 2668881150725078761086097964249776643
  | false, true , .proj2    , .proj1    , .rightFact => 166802546483951654169501152657276960
  | false, true , .proj2    , .proj2    , .free      => 223529241775331462579417239902132676734
  | false, true , .proj2    , .proj2    , .proj1     => 10685949762055562022729950494666000398
  | false, true , .proj2    , .proj2    , .proj2     => 223529241775331462578696663961753397374
  | false, true , .proj2    , .proj2    , .leftFact  => 13302705750829743784792955587966667271
  | false, true , .proj2    , .proj2    , .rightFact => 171016896829509980277222005415310557416
  | false, true , .proj2    , .leftFact , .free      => 45204179551143738856489989211420762643
  | false, true , .proj2    , .leftFact , .proj1     => 2668881150725078761086097964249776643
  | false, true , .proj2    , .leftFact , .proj2     => 45204179551143738856345874023344906771
  | false, true , .proj2    , .leftFact , .leftFact  => 2658456150026166255962743202948186625
  | false, true , .proj2    , .leftFact , .rightFact => 42712523570756507155763126065663320114
  | false, true , .proj2    , .rightFact, .free      => 171016896829509980277222005415310557416
  | false, true , .proj2    , .rightFact, .proj1     => 41700636620987913542797500654551048
  | false, true , .proj2    , .rightFact, .proj2     => 171016896829509980277222005415310557416
  | false, true , .proj2    , .rightFact, .leftFact  => 10685949762055562022729950494666000398
  | false, true , .proj2    , .rightFact, .rightFact => 667210185935806616687011810420719744
  | false, true , .leftFact , .free     , .free      => 111764620887665731290858585968241562645
  | false, true , .leftFact , .free     , .proj1     => 5342974881027781011364271559849280517
  | false, true , .leftFact , .free     , .proj2     => 111764620887665731290570355592089850901
  | false, true , .leftFact , .free     , .leftFact  => 6651352875414871892468394650524517633
  | false, true , .leftFact , .free     , .rightFact => 85508448414754990138599180757928788052
  | false, true , .leftFact , .proj1    , .free      => 21356261785378253577879170495387013137
  | false, true , .leftFact , .proj1    , .proj1     => 5212579577623489192638581336702977
  | false, true , .leftFact , .proj1    , .proj2     => 21356261785378253577879170495387013137
  | false, true , .leftFact , .proj1    , .leftFact  => 1334440575362539380542908244628144385
  | false, true , .leftFact , .proj1    , .rightFact => 83401273241975827082498776380735504
  | false, true , .leftFact , .proj2    , .free      => 111764620887665731289705664463634715669
  | false, true , .leftFact , .proj2    , .proj1     => 5342974881027781011364271559849280517
  | false, true , .leftFact , .proj2    , .proj2     => 111764620887665731289345376493445075989
  | false, true , .leftFact , .proj2    , .leftFact  => 6651352875414871892396337056486589697
  | false, true , .leftFact , .proj2    , .rightFact => 85508448414754990138599180757928788052
  | false, true , .leftFact , .leftFact , .free      => 22602089775571869428244853868213637377
  | false, true , .leftFact , .leftFact , .proj1     => 1334440575362539380542908244628144385
  | false, true , .leftFact , .leftFact , .proj2     => 22602089775571869428172796274175709441
  | false, true , .leftFact , .leftFact , .leftFact  => 1329228075013083127981371601474093312
  | false, true , .leftFact , .leftFact , .rightFact => 21356261785378253577879170495387013137
  | false, true , .leftFact , .rightFact, .free      => 85508448414754990138599180757928788052
  | false, true , .leftFact , .rightFact, .proj1     => 20850318310493956770835800340299780
  | false, true , .leftFact , .rightFact, .proj2     => 85508448414754990138599180757928788052
  | false, true , .leftFact , .rightFact, .leftFact  => 5342974881027781011364271559849280517
  | false, true , .leftFact , .rightFact, .rightFact => 333605092967903308334498705418747968
  | false, true , .rightFact, .free     , .free      => 171016896829509980277222005415310557416
  | false, true , .rightFact, .free     , .proj1     => 41700636620987913542797500654551048
  | false, true , .rightFact, .free     , .proj2     => 171016896829509980277222005415310557416
  | false, true , .rightFact, .free     , .leftFact  => 10685949762055562022729950494666000398
  | false, true , .rightFact, .free     , .rightFact => 667210185935806616687011810420719744
  | false, true , .rightFact, .proj1    , .free      => 166802546483951654169501152657276960
  | false, true , .rightFact, .proj1    , .proj1     => 562949986975744
  | false, true , .rightFact, .proj1    , .proj2     => 166802546483951654169501152657276960
  | false, true , .rightFact, .proj1    , .leftFact  => 10425159155246978385558637666893826
  | false, true , .rightFact, .proj1    , .rightFact => 9007199791611904
  | false, true , .rightFact, .proj2    , .free      => 171016896829509980277222005415310557416
  | false, true , .rightFact, .proj2    , .proj1     => 41700636620987913542797500654551048
  | false, true , .rightFact, .proj2    , .proj2     => 171016896829509980277222005415310557416
  | false, true , .rightFact, .proj2    , .leftFact  => 10685949762055562022729950494666000398
  | false, true , .rightFact, .proj2    , .rightFact => 667210185935806616687011810420719744
  | false, true , .rightFact, .leftFact , .free      => 42712523570756507155763126065663320114
  | false, true , .rightFact, .leftFact , .proj1     => 10425159155246978385558637666893826
  | false, true , .rightFact, .leftFact , .proj2     => 42712523570756507155763126065663320114
  | false, true , .rightFact, .leftFact , .leftFact  => 2668881150725078761086097964249776643
  | false, true , .rightFact, .leftFact , .rightFact => 166802546483951654169501152657276960
  | false, true , .rightFact, .rightFact, .free      => 667210185935806616687011810420719744
  | false, true , .rightFact, .rightFact, .proj1     => 2251799947902976
  | false, true , .rightFact, .rightFact, .proj2     => 667210185935806616687011810420719744
  | false, true , .rightFact, .rightFact, .leftFact  => 41700636620987913542797500654551048
  | false, true , .rightFact, .rightFact, .rightFact => 36028799166447616
  | true , false, .free     , .free     , .free      => 170141183460469231731687303715884105728
  | true , false, .free     , .free     , .proj1     => 170641591099921089055341331509315403872
  | true , false, .free     , .free     , .proj2     => 170141183460469231731687303715884105728
  | true , false, .free     , .free     , .leftFact  => 297830482470268539417162945980941754384
  | true , false, .free     , .proj1    , .free      => 170516489190058125314721383257156386888
  | true , false, .free     , .proj1    , .proj1     => 170349686643574171313222276074528866344
  | true , false, .free     , .proj1    , .proj2     => 170474788553437137401181400506436714560
  | true , false, .free     , .proj1    , .leftFact  => 308485156754858359328756849363374368788
  | true , false, .free     , .proj1    , .rightFact => 667210185935806616639724011514757248
  | true , false, .free     , .proj2    , .free      => 170141183460469231731687303715884105728
  | true , false, .free     , .proj2    , .proj1     => 170474788553437137401181400506436714560
  | true , false, .free     , .proj2    , .proj2     => 170141183460469231731687303715884105728
  | true , false, .free     , .proj2    , .leftFact  => 255211785331909255066867595854332575744
  | true , false, .free     , .leftFact , .free      => 265866459616499076154441433385984870404
  | true , false, .free     , .leftFact , .proj1     => 308485156754858359328756849363374368788
  | true , false, .free     , .leftFact , .proj2     => 255211785331909255066867595854332575744
  | true , false, .free     , .leftFact , .leftFact  => 111655170026867732591205022358408811520
  | true , false, .free     , .leftFact , .rightFact => 170474788553437137401181400506436714560
  | true , false, .free     , .rightFact, .proj1     => 667210185935806616639724011514757248
  | true , false, .free     , .rightFact, .leftFact  => 170474788553437137401181400506436714560
  | true , false, .proj1    , .free     , .free      => 170141183460469231731687303715884105728
  | true , false, .proj1    , .free     , .proj1     => 170474788553437135040002662121745678400
  | true , false, .proj1    , .free     , .proj2     => 170141183460469231731687303715884105728
  | true , false, .proj1    , .free     , .leftFact  => 308464306436547865810097591967037800464
  | true , false, .proj1    , .proj1    , .free      => 170474788553437135039999284421823823936
  | true , false, .proj1    , .proj1    , .proj1     => 170141183460469231736304619234181251072
  | true , false, .proj1    , .proj1    , .proj2     => 170474788553437135039998158521849872448
  | true , false, .proj1    , .proj1    , .leftFact  => 308485156754858358590887085693426745364
  | true , false, .proj1    , .proj1    , .rightFact => 18014399583223808
  | true , false, .proj1    , .proj2    , .free      => 170141183460469231731687303715884105728
  | true , false, .proj1    , .proj2    , .proj1     => 170474788553437135039998158521849872448
  | true , false, .proj1    , .proj2    , .proj2     => 170141183460469231731687303715884105728
  | true , false, .proj1    , .proj2    , .leftFact  => 265845609298188582050098052336575332352
  | true , false, .proj1    , .leftFact , .free      => 308401755481616383939789306690919219204
  | true , false, .proj1    , .leftFact , .proj1     => 308485156754858358590887085693426745364
  | true , false, .proj1    , .leftFact , .proj2     => 297747081197026562999789421783303602176
  | true , false, .proj1    , .leftFact , .leftFact  => 167482745849834199253164918890183283712
  | true , false, .proj1    , .leftFact , .rightFact => 170474788553437135039998158521849872448
  | true , false, .proj1    , .rightFact, .proj1     => 18014399583223808
  | true , false, .proj1    , .rightFact, .leftFact  => 170474788553437135039998158521849872448
  | true , false, .proj2    , .free     , .free      => 170141183460469231731687303715884105728
  | true , false, .proj2    , .free     , .proj1     => 170307986006953185747025973103453831200
  | true , false, .proj2    , .free     , .proj2     => 170141183460469231731687303715884105728
  | true , false, .proj2    , .free     , .leftFact  => 212676489466791946543649959429214838784
  | true , false, .proj2    , .proj1    , .free      => 170182884097090222006409402551216668680
  | true , false, .proj2    , .proj1    , .proj1     => 170349686643574171308604960556231721000
  | true , false, .proj2    , .proj1    , .proj2     => 170141183460469234092870545700470947840
  | true , false, .proj2    , .proj1    , .leftFact  => 223310313433071273674454369085258508288
  | true , false, .proj2    , .proj1    , .rightFact => 667210185935806616621709611931533440
  | true , false, .proj2    , .proj2    , .free      => 170141183460469231731687303715884105728
  | true , false, .proj2    , .proj2    , .proj1     => 170141183460469234092870545700470947840
  | true , false, .proj2    , .proj2    , .proj2     => 170141183460469231731687303715884105728
  | true , false, .proj2    , .proj2    , .leftFact  => 170141193601674638020432323004097101824
  | true , false, .proj2    , .leftFact , .free      => 180775017567953965151236732110376536064
  | true , false, .proj2    , .leftFact , .proj1     => 223310313433071273674454369085258508288
  | true , false, .proj2    , .leftFact , .proj2     => 170141193601674638020432323004097101824
  | true , false, .proj2    , .leftFact , .leftFact  => 13310332095753977837815779557376
  | true , false, .proj2    , .leftFact , .rightFact => 170141183460469234092870545700470947840
  | true , false, .proj2    , .rightFact, .proj1     => 667210185935806616621709611931533440
  | true , false, .proj2    , .rightFact, .leftFact  => 170141183460469234092870545700470947840
  | true , false, .leftFact , .free     , .free      => 223310313433071272936584605415310884864
  | true , false, .leftFact , .free     , .proj1     => 308464306436547865810097591967037800464
  | true , false, .leftFact , .free     , .proj2     => 212676489466791945953354148933068128256
  | true , false, .leftFact , .free     , .leftFact  => 66461418170180592838688605721976639488
  | true , false, .leftFact , .free     , .rightFact => 170141183460469231731687303715884105728
  | true , false, .leftFact , .proj1    , .free      => 308401755481616383939789306690919219204
  | true , false, .leftFact , .proj1    , .proj1     => 308485156754858358590887085693426745364
  | true , false, .leftFact , .proj1    , .proj2     => 297747081197026562999789421783303602176
  | true , false, .leftFact , .proj1    , .leftFact  => 167482745849834199253164918890183283712
  | true , false, .leftFact , .proj1    , .rightFact => 170474788553437135039998158521849872448
  | true , false, .leftFact , .proj2    , .free      => 180775017567953965003662779486339858432
  | true , false, .leftFact , .proj2    , .proj1     => 265845609298188582050098052336575332352
  | true , false, .leftFact , .proj2    , .proj2     => 170141193601674638020432323004097101824
  | true , false, .leftFact , .proj2    , .leftFact  => 15845633447326164092637832806400
  | true , false, .leftFact , .proj2    , .rightFact => 170141183460469231731687303715884105728
  | true , false, .leftFact , .leftFact , .free      => 18609210321923621192790622615829218304
  | true , false, .leftFact , .leftFact , .proj1     => 167482745849834199253164918890183283712
  | true , false, .leftFact , .leftFact , .proj2     => 17747109461005303783754372743168
  | true , false, .leftFact , .leftFact , .leftFact  => 9982749071815483378361834668032
  | true , false, .leftFact , .leftFact , .rightFact => 297747081197026562999789421783303602176
  | true , false, .leftFact , .rightFact, .free      => 170141183460469231731687303715884105728
  | true , false, .leftFact , .rightFact, .proj1     => 170474788553437135039998158521849872448
  | true , false, .leftFact , .rightFact, .proj2     => 170141183460469231731687303715884105728
  | true , false, .leftFact , .rightFact, .leftFact  => 265845609298188582050098052336575332352
  | true , false, .rightFact, .free     , .proj1     => 667210185935806616630716811723145344
  | true , false, .rightFact, .free     , .leftFact  => 170307986006953185747025973103453831200
  | true , false, .rightFact, .proj1    , .free      => 667210185935806616623961411879436416
  | true , false, .rightFact, .proj1    , .proj1     => 9234631036594290688
  | true , false, .rightFact, .proj1    , .proj2     => 667210185935806616621709611931533440
  | true , false, .rightFact, .proj1    , .leftFact  => 170349686643574171308604960556231721000
  | true , false, .rightFact, .proj1    , .rightFact => 36028799166447616
  | true , false, .rightFact, .proj2    , .proj1     => 667210185935806616621709611931533440
  | true , false, .rightFact, .proj2    , .leftFact  => 170141183460469234092870545700470947840
  | true , false, .rightFact, .leftFact , .free      => 170182884097090222006409402551216668680
  | true , false, .rightFact, .leftFact , .proj1     => 170349686643574171308604960556231721000
  | true , false, .rightFact, .leftFact , .proj2     => 170141183460469234092870545700470947840
  | true , false, .rightFact, .leftFact , .leftFact  => 223310313433071273674454369085258508288
  | true , false, .rightFact, .leftFact , .rightFact => 667210185935806616621709611931533440
  | true , false, .rightFact, .rightFact, .proj1     => 36028799166447616
  | true , false, .rightFact, .rightFact, .leftFact  => 667210185935806616621709611931533440
  | true , true , .free     , .free     , .proj1     => 667210185935806616648731211306369152
  | true , true , .free     , .free     , .leftFact  => 170641591099921089055341331509315403872
  | true , true , .free     , .proj1    , .free      => 667210185935806616641975811462660224
  | true , true , .free     , .proj1    , .proj1     => 9234631036594290688
  | true , true , .free     , .proj1    , .proj2     => 667210185935806616639724011514757248
  | true , true , .free     , .proj1    , .leftFact  => 170349686643574171313222276074528866344
  | true , true , .free     , .proj1    , .rightFact => 36028799166447616
  | true , true , .free     , .proj2    , .proj1     => 667210185935806616639724011514757248
  | true , true , .free     , .proj2    , .leftFact  => 170474788553437137401181400506436714560
  | true , true , .free     , .leftFact , .free      => 170516489190058125314721383257156386888
  | true , true , .free     , .leftFact , .proj1     => 170349686643574171313222276074528866344
  | true , true , .free     , .leftFact , .proj2     => 170474788553437137401181400506436714560
  | true , true , .free     , .leftFact , .leftFact  => 308485156754858359328756849363374368788
  | true , true , .free     , .leftFact , .rightFact => 667210185935806616639724011514757248
  | true , true , .free     , .rightFact, .proj1     => 36028799166447616
  | true , true , .free     , .rightFact, .leftFact  => 667210185935806616639724011514757248
  | true , true , .proj1    , .free     , .proj1     => 18014399583223808
  | true , true , .proj1    , .free     , .leftFact  => 170474788553437135040002662121745678400
  | true , true , .proj1    , .proj1    , .free      => 18014399583223808
  | true , true , .proj1    , .proj1    , .proj2     => 18014399583223808
  | true , true , .proj1    , .proj1    , .leftFact  => 170141183460469231736304619234181251072
  | true , true , .proj1    , .proj2    , .proj1     => 18014399583223808
  | true , true , .proj1    , .proj2    , .leftFact  => 170474788553437135039998158521849872448
  | true , true , .proj1    , .leftFact , .free      => 170474788553437135039999284421823823936
  | true , true , .proj1    , .leftFact , .proj1     => 170141183460469231736304619234181251072
  | true , true , .proj1    , .leftFact , .proj2     => 170474788553437135039998158521849872448
  | true , true , .proj1    , .leftFact , .leftFact  => 308485156754858358590887085693426745364
  | true , true , .proj1    , .leftFact , .rightFact => 18014399583223808
  | true , true , .proj1    , .rightFact, .leftFact  => 18014399583223808
  | true , true , .proj2    , .free     , .proj1     => 667210185935806616630716811723145344
  | true , true , .proj2    , .free     , .leftFact  => 170307986006953185747025973103453831200
  | true , true , .proj2    , .proj1    , .free      => 667210185935806616623961411879436416
  | true , true , .proj2    , .proj1    , .proj1     => 9234631036594290688
  | true , true , .proj2    , .proj1    , .proj2     => 667210185935806616621709611931533440
  | true , true , .proj2    , .proj1    , .leftFact  => 170349686643574171308604960556231721000
  | true , true , .proj2    , .proj1    , .rightFact => 36028799166447616
  | true , true , .proj2    , .proj2    , .proj1     => 667210185935806616621709611931533440
  | true , true , .proj2    , .proj2    , .leftFact  => 170141183460469234092870545700470947840
  | true , true , .proj2    , .leftFact , .free      => 170182884097090222006409402551216668680
  | true , true , .proj2    , .leftFact , .proj1     => 170349686643574171308604960556231721000
  | true , true , .proj2    , .leftFact , .proj2     => 170141183460469234092870545700470947840
  | true , true , .proj2    , .leftFact , .leftFact  => 223310313433071273674454369085258508288
  | true , true , .proj2    , .leftFact , .rightFact => 667210185935806616621709611931533440
  | true , true , .proj2    , .rightFact, .proj1     => 36028799166447616
  | true , true , .proj2    , .rightFact, .leftFact  => 667210185935806616621709611931533440
  | true , true , .leftFact , .free     , .free      => 170141183460469231731687303715884105728
  | true , true , .leftFact , .free     , .proj1     => 170474788553437135040002662121745678400
  | true , true , .leftFact , .free     , .proj2     => 170141183460469231731687303715884105728
  | true , true , .leftFact , .free     , .leftFact  => 308464306436547865810097591967037800464
  | true , true , .leftFact , .proj1    , .free      => 170474788553437135039999284421823823936
  | true , true , .leftFact , .proj1    , .proj1     => 170141183460469231736304619234181251072
  | true , true , .leftFact , .proj1    , .proj2     => 170474788553437135039998158521849872448
  | true , true , .leftFact , .proj1    , .leftFact  => 308485156754858358590887085693426745364
  | true , true , .leftFact , .proj1    , .rightFact => 18014399583223808
  | true , true , .leftFact , .proj2    , .free      => 170141183460469231731687303715884105728
  | true , true , .leftFact , .proj2    , .proj1     => 170474788553437135039998158521849872448
  | true , true , .leftFact , .proj2    , .proj2     => 170141183460469231731687303715884105728
  | true , true , .leftFact , .proj2    , .leftFact  => 265845609298188582050098052336575332352
  | true , true , .leftFact , .leftFact , .free      => 308401755481616383939789306690919219204
  | true , true , .leftFact , .leftFact , .proj1     => 308485156754858358590887085693426745364
  | true , true , .leftFact , .leftFact , .proj2     => 297747081197026562999789421783303602176
  | true , true , .leftFact , .leftFact , .leftFact  => 167482745849834199253164918890183283712
  | true , true , .leftFact , .leftFact , .rightFact => 170474788553437135039998158521849872448
  | true , true , .leftFact , .rightFact, .proj1     => 18014399583223808
  | true , true , .leftFact , .rightFact, .leftFact  => 170474788553437135039998158521849872448
  | true , true , .rightFact, .free     , .proj1     => 36028799166447616
  | true , true , .rightFact, .free     , .leftFact  => 667210185935806616630716811723145344
  | true , true , .rightFact, .proj1    , .free      => 36028799166447616
  | true , true , .rightFact, .proj1    , .proj2     => 36028799166447616
  | true , true , .rightFact, .proj1    , .leftFact  => 9234631036594290688
  | true , true , .rightFact, .proj2    , .proj1     => 36028799166447616
  | true , true , .rightFact, .proj2    , .leftFact  => 667210185935806616621709611931533440
  | true , true , .rightFact, .leftFact , .free      => 667210185935806616623961411879436416
  | true , true , .rightFact, .leftFact , .proj1     => 9234631036594290688
  | true , true , .rightFact, .leftFact , .proj2     => 667210185935806616621709611931533440
  | true , true , .rightFact, .leftFact , .leftFact  => 170349686643574171308604960556231721000
  | true , true , .rightFact, .leftFact , .rightFact => 36028799166447616
  | true , true , .rightFact, .rightFact, .leftFact  => 36028799166447616
  | _, _, _, _, _ => 0

private def zMask8 (sm : Nat) : Nat := match sm with
  | 2 => 23158417847463239084714197001737581570653996933128112807891516801582625927987
  | 4 => 6811299366900952671974763824040465167839410862684739061144563765171360567055
  | 9 => 150184292136596881223827477313473291638482470383450796419529940347487846485
  | 40 => 104902516190169408796660840311962886388293589642750751137695990015
  | 48 => 411369862228566123880278864766078120783549026323861987005628415
  | 96 => 1461501636990620551282746369252908412228459298815
  | 136 => 1324055902416102970674609367438786815
  | 217 => 365072220245
  | 233 => 5570645
  | 251 => 17
  | 253 => 5
  | 255 => 1
  | _ => 0

private def oMask8 (sm : Nat) : Nat := match sm with
  | 2 => 92633671389852956338856788006950326282615987732512451231566067206330503711948
  | 4 => 108980789870415242751596221184647442685430573802955824978313020242741769072880
  | 9 => 76894357573937603186599668384498325318903024836326807766799329457913777400320
  | 40 => 115341536334051360635216133924802312858492038339087052701654801895620492656640
  | 48 => 115790322390251417045518407665602541580876576382886237870932034214514906890240
  | 96 => 115792089210356248756420345214020892766590636358845129917866121796647743651840
  | 136 => 115341536360906404779899502576747487978015578943471689289706294188806336675840
  | 217 => 76893184277058375607119828970977878515036072686239103275545650793487678832640
  | 233 => 76894357556034240419308971140828400903139015880552206023166679509372858531840
  | 251 => 61514547407324228818772085785865451047049679353621549645961841504203850121216
  | 253 => 72370055773322622139731865630429942408293740416025352524660990004945706024960
  | 255 => 57896044618658097711785492504343953926634992332820282019728792003956564819968
  | _ => 0

private def zMask7 (sm : Nat) : Nat := match sm with
  | 1 => 113427455640312821154458202477256070485
  | 2 => 68056473384187692692674921486353642291
  | 4 => 20016609818878733144904388672456953615
  | 24 => 20203181445841325826244859658495
  | 48 => 1208907372870555465220095
  | 105 => 5570645
  | 113 => 21845
  | 123 => 17
  | 125 => 5
  | 127 => 1
  | _ => 0

private def oMask7 (sm : Nat) : Nat := match sm with
  | 1 => 226854911280625642308916404954512140970
  | 2 => 272225893536750770770699685945414569164
  | 4 => 320265757102059730318470218759311257840
  | 24 => 338953139004072225113288479380256849920
  | 48 => 340277174624079928654192539534171832320
  | 105 => 225972207293068319177619271280377200640
  | 113 => 226851449749386619090497384623625994240
  | 123 => 180775007426748558714917760198126862336
  | 125 => 212676479325586539664609129644855132160
  | 127 => 170141183460469231731687303715884105728
  | _ => 0

private def f8L9_natList : List Nat := [2, 4, 9, 40, 48, 96, 136, 217, 233, 251, 253, 255]
private def f8B7_natList : List Nat := [2, 4, 1, 24, 48, 105, 113, 123, 125, 127]
private def allOpKinds : List BlockOpKind := [.free, .proj1, .proj2, .leftFact, .rightFact]
private def subMask (a b : Nat) : Bool := (a &&& b) == a

private lemma mem_allOpKinds (o : BlockOpKind) : o ∈ allOpKinds := by
  cases o <;> simp [allOpKinds]

private lemma subMask_testBit {a b n : Nat} (h : subMask a b = true) (ha : a.testBit n = true) :
    b.testBit n = true := by
  have heq : (a &&& b) = a := beq_iff_eq.mp h
  have ht : (a &&& b).testBit n = a.testBit n := congrArg (fun x => x.testBit n) heq
  rw [Nat.testBit_and, ha] at ht
  simpa using ht

private lemma subMask_and_testBit {a c b n : Nat} (h : subMask (a &&& c) b = true)
    (ha : a.testBit n = true) (hc : c.testBit n = true) : b.testBit n = true :=
  subMask_testBit h (by rw [Nat.testBit_and, ha, hc]; rfl)

private lemma testBit_shiftLeft_add (a k n : Nat) :
    (a <<< k).testBit (n + k) = a.testBit n := by
  rw [Nat.testBit_shiftLeft]
  have h1 : k ≤ n + k := Nat.le_add_left k n
  have h2 : n + k - k = n := Nat.add_sub_cancel n k
  simp [h1, h2]

private lemma xor_eq_add_of_and_zero : ∀ {a b : Nat}, (a &&& b) = 0 → a ^^^ b = a + b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b h
    by_cases ha : a = 0
    · subst ha; simp
    · have h0 : (a.testBit 0 && b.testBit 0) = false := by
        have := congrArg (fun x => x.testBit 0) h
        simpa [Nat.testBit_and] using this
      have hdiv : ((a / 2) &&& (b / 2)) = 0 := by
        apply Nat.eq_of_testBit_eq; intro n
        have ht := congrArg (fun x => x.testBit (n + 1)) h
        rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_succ, Nat.testBit_succ] at ht
        rw [Nat.testBit_and, Nat.zero_testBit]; exact ht
      have hrec := ih (a / 2) (Nat.div_lt_self (by omega) (by omega)) hdiv
      have hdiv_xor : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro n
        have h1 : ((a ^^^ b) / 2).testBit n = (a ^^^ b).testBit (n + 1) := (Nat.testBit_succ _ _).symm
        have h2 : ((a / 2) ^^^ (b / 2)).testBit n = (a ^^^ b).testBit (n + 1) := by
          rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ]
        rw [h1, h2]
      have hmod_xor : (a ^^^ b) % 2 = a % 2 + b % 2 := by
        have hx0 := Nat.testBit_xor a b 0
        simp only [Nat.testBit_zero] at hx0 h0
        have ha2 : a % 2 < 2 := Nat.mod_lt a (by omega)
        have hb2 : b % 2 < 2 := Nat.mod_lt b (by omega)
        have hx2 : (a ^^^ b) % 2 < 2 := Nat.mod_lt _ (by omega)
        rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with ha0 | ha1 <;>
          rcases (show b % 2 = 0 ∨ b % 2 = 1 by omega) with hb0 | hb1 <;>
          rcases (show (a ^^^ b) % 2 = 0 ∨ (a ^^^ b) % 2 = 1 by omega) with hx0' | hx1' <;>
          simp_all
      omega

private lemma xor_eq_sub_of_and_eq {a b : Nat} (h : (a &&& b) = b) :
    b ≤ a ∧ a ^^^ b = a - b := by
  have hba : (a ^^^ b) &&& b = 0 := by
    apply Nat.eq_of_testBit_eq; intro n
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    have ht := congrArg (fun x => x.testBit n) h
    rw [Nat.testBit_and] at ht
    cases h1 : a.testBit n <;> cases h2 : b.testBit n <;> simp_all
  have hadd : (a ^^^ b) + b = a := by
    have h1 := xor_eq_add_of_and_zero hba
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h1
    exact h1.symm
  exact ⟨by omega, by omega⟩

private lemma zMask8_spec_lo : ∀ sm ∈ f8L9_natList, ∀ wm : Fin 128,
    (zMask8 sm).testBit wm.val = ((wm.val &&& sm) == 0) := by decide
private lemma zMask8_spec_hi : ∀ sm ∈ f8L9_natList, ∀ wm : Fin 128,
    (zMask8 sm).testBit (wm.val + 128) = (((wm.val + 128) &&& sm) == 0) := by decide
private lemma oMask8_spec_lo : ∀ sm ∈ f8L9_natList, ∀ wm : Fin 128,
    (oMask8 sm).testBit wm.val = ((wm.val &&& sm) == sm) := by decide
private lemma oMask8_spec_hi : ∀ sm ∈ f8L9_natList, ∀ wm : Fin 128,
    (oMask8 sm).testBit (wm.val + 128) = (((wm.val + 128) &&& sm) == sm) := by decide
private lemma zMask7_spec : ∀ sm ∈ f8B7_natList, ∀ wm : Fin 128,
    (zMask7 sm).testBit wm.val = ((wm.val &&& sm) == 0) := by decide
private lemma oMask7_spec : ∀ sm ∈ f8B7_natList, ∀ wm : Fin 128,
    (oMask7 sm).testBit wm.val = ((wm.val &&& sm) == sm) := by decide

private lemma zMask8_spec {sm : Nat} (hsm : sm ∈ f8L9_natList) (wm : Fin 256) :
    (zMask8 sm).testBit wm.val = ((wm.val &&& sm) == 0) := by
  by_cases h : wm.val < 128
  · exact zMask8_spec_lo sm hsm ⟨wm.val, h⟩
  · have h2 : wm.val - 128 < 128 := by omega
    have h3 : (wm.val - 128) + 128 = wm.val := by omega
    simpa [h3] using zMask8_spec_hi sm hsm ⟨wm.val - 128, h2⟩

private lemma oMask8_spec {sm : Nat} (hsm : sm ∈ f8L9_natList) (wm : Fin 256) :
    (oMask8 sm).testBit wm.val = ((wm.val &&& sm) == sm) := by
  by_cases h : wm.val < 128
  · exact oMask8_spec_lo sm hsm ⟨wm.val, h⟩
  · have h2 : wm.val - 128 < 128 := by omega
    have h3 : (wm.val - 128) + 128 = wm.val := by omega
    simpa [h3] using oMask8_spec_hi sm hsm ⟨wm.val - 128, h2⟩

private lemma testBit_two_pow_one {n : Nat} (hn : n ≠ 1) : (2 : Nat).testBit n = false := by
  rcases (show n = 0 ∨ 2 ≤ n by omega) with rfl | hge
  · rfl
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by omega) hge))

private lemma testBit_two_pow_two {n : Nat} (hn : n ≠ 2) : (4 : Nat).testBit n = false := by
  rcases (show n = 0 ∨ n = 1 ∨ 3 ≤ n by omega) with rfl | rfl | hge
  · rfl
  · rfl
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 4 < 2 ^ 3) (Nat.pow_le_pow_right (by omega) hge))

private lemma testBit_one_ne {n : Nat} (hn : n ≠ 0) : (1 : Nat).testBit n = false := by
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega)))

private def checkSwapA : Bool :=
  ([false, true]).all fun sK =>
    ([false, true]).all fun sW =>
      allOpKinds.all fun o1 =>
        allOpKinds.all fun o2 =>
          let m1 := reachA8_mask sK sW o1 o2
          let m2 := reachA8_mask sK (!sW) o1 o2
          f8L9_natList.all fun sm =>
            if (!sm.testBit 1 || decide (o1 = .free)) && (!sm.testBit 2 || decide (o2 = .free)) then
              if sW then subMask ((m1 &&& oMask8 sm) >>> sm) m2
              else subMask ((m1 &&& zMask8 sm) <<< sm) m2
            else true

private lemma checkSwapA_ok : checkSwapA = true := by decide

private def checkOpsA : Bool :=
  ([false, true]).all fun sK =>
    ([false, true]).all fun sW =>
      allOpKinds.all fun o =>
        subMask (reachA8_mask sK sW .free o &&& zMask8 2) (reachA8_mask sK sW .proj1 o) &&
        subMask (reachA8_mask sK sW .proj1 o &&& zMask8 2) (reachA8_mask sK sW .free o) &&
        subMask (reachA8_mask sK sW .free o &&& oMask8 2) (reachA8_mask sK sW .proj2 o) &&
        subMask (reachA8_mask sK sW .proj2 o &&& oMask8 2) (reachA8_mask sK sW .free o) &&
        subMask (reachA8_mask sK sW o .free &&& zMask8 4) (reachA8_mask sK sW o .proj1) &&
        subMask (reachA8_mask sK sW o .proj1 &&& zMask8 4) (reachA8_mask sK sW o .free) &&
        subMask (reachA8_mask sK sW o .free &&& oMask8 4) (reachA8_mask sK sW o .proj2) &&
        subMask (reachA8_mask sK sW o .proj2 &&& oMask8 4) (reachA8_mask sK sW o .free)

private lemma checkOpsA_ok : checkOpsA = true := by decide

private lemma checkOpsA_at (sK sW : Bool) (o : BlockOpKind) :
    (((((((subMask (reachA8_mask sK sW .free o &&& zMask8 2) (reachA8_mask sK sW .proj1 o) = true ∧
     subMask (reachA8_mask sK sW .proj1 o &&& zMask8 2) (reachA8_mask sK sW .free o) = true) ∧
     subMask (reachA8_mask sK sW .free o &&& oMask8 2) (reachA8_mask sK sW .proj2 o) = true) ∧
     subMask (reachA8_mask sK sW .proj2 o &&& oMask8 2) (reachA8_mask sK sW .free o) = true) ∧
     subMask (reachA8_mask sK sW o .free &&& zMask8 4) (reachA8_mask sK sW o .proj1) = true) ∧
     subMask (reachA8_mask sK sW o .proj1 &&& zMask8 4) (reachA8_mask sK sW o .free) = true) ∧
     subMask (reachA8_mask sK sW o .free &&& oMask8 4) (reachA8_mask sK sW o .proj2) = true) ∧
     subMask (reachA8_mask sK sW o .proj2 &&& oMask8 4) (reachA8_mask sK sW o .free) = true) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checkOpsA_ok
    sK (by cases sK <;> simp)) sW (by cases sW <;> simp)) o (mem_allOpKinds o)
  simpa only [Bool.and_eq_true] using h

private def checkFactsA : Bool :=
  ([false, true]).all fun sK =>
    allOpKinds.all fun o =>
      subMask (reachA8_mask sK false .proj1 o) (reachA8_mask sK true .leftFact o) &&
      subMask (reachA8_mask sK true .leftFact o) (reachA8_mask sK false .proj1 o) &&
      subMask (reachA8_mask sK true .proj2 o) (reachA8_mask sK false .rightFact o) &&
      subMask (reachA8_mask sK false .rightFact o) (reachA8_mask sK true .proj2 o) &&
      subMask (reachA8_mask sK false o .proj1) (reachA8_mask sK true o .leftFact) &&
      subMask (reachA8_mask sK true o .leftFact) (reachA8_mask sK false o .proj1) &&
      subMask (reachA8_mask sK true o .proj2) (reachA8_mask sK false o .rightFact) &&
      subMask (reachA8_mask sK false o .rightFact) (reachA8_mask sK true o .proj2)

private lemma checkFactsA_ok : checkFactsA = true := by decide

private lemma checkFactsA_at (sK : Bool) (o : BlockOpKind) :
    (((((((subMask (reachA8_mask sK false .proj1 o) (reachA8_mask sK true .leftFact o) = true ∧
     subMask (reachA8_mask sK true .leftFact o) (reachA8_mask sK false .proj1 o) = true) ∧
     subMask (reachA8_mask sK true .proj2 o) (reachA8_mask sK false .rightFact o) = true) ∧
     subMask (reachA8_mask sK false .rightFact o) (reachA8_mask sK true .proj2 o) = true) ∧
     subMask (reachA8_mask sK false o .proj1) (reachA8_mask sK true o .leftFact) = true) ∧
     subMask (reachA8_mask sK true o .leftFact) (reachA8_mask sK false o .proj1) = true) ∧
     subMask (reachA8_mask sK true o .proj2) (reachA8_mask sK false o .rightFact) = true) ∧
     subMask (reachA8_mask sK false o .rightFact) (reachA8_mask sK true o .proj2) = true) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp checkFactsA_ok sK (by cases sK <;> simp)) o (mem_allOpKinds o)
  simpa only [Bool.and_eq_true] using h

private lemma checkK_A : ∀ sW o1 o2,
    ((reachA8_mask false sW o1 o2).testBit 0 → (reachA8_mask true sW o1 o2).testBit 255) ∧
    ((reachA8_mask true sW o1 o2).testBit 255 → (reachA8_mask false sW o1 o2).testBit 0) := by
  intro sW o1 o2; cases sW <;> cases o1 <;> cases o2 <;> decide

private def checkSwapB : Bool :=
  ([false, true]).all fun sK =>
    ([false, true]).all fun sW =>
      allOpKinds.all fun o0 =>
        allOpKinds.all fun o1 =>
          allOpKinds.all fun o2 =>
            let m1 := reachB8_mask sK sW o0 o1 o2
            let m2 := reachB8_mask sK (!sW) o0 o1 o2
            f8B7_natList.all fun sm =>
              if (!sm.testBit 0 || decide (o0 = .free)) &&
                 (!sm.testBit 1 || decide (o1 = .free)) &&
                 (!sm.testBit 2 || decide (o2 = .free)) then
                if sW then subMask ((m1 &&& oMask7 sm) >>> sm) m2
                else subMask ((m1 &&& zMask7 sm) <<< sm) m2
              else true

private lemma checkSwapB_ok : checkSwapB = true := by decide

private def checkOpsB : Bool :=
  ([false, true]).all fun sK =>
    ([false, true]).all fun sW =>
      allOpKinds.all fun oa =>
        allOpKinds.all fun ob =>
          subMask (reachB8_mask sK sW .free oa ob &&& zMask7 1) (reachB8_mask sK sW .proj1 oa ob) &&
          subMask (reachB8_mask sK sW .proj1 oa ob &&& zMask7 1) (reachB8_mask sK sW .free oa ob) &&
          subMask (reachB8_mask sK sW .free oa ob &&& oMask7 1) (reachB8_mask sK sW .proj2 oa ob) &&
          subMask (reachB8_mask sK sW .proj2 oa ob &&& oMask7 1) (reachB8_mask sK sW .free oa ob) &&
          subMask (reachB8_mask sK sW oa .free ob &&& zMask7 2) (reachB8_mask sK sW oa .proj1 ob) &&
          subMask (reachB8_mask sK sW oa .proj1 ob &&& zMask7 2) (reachB8_mask sK sW oa .free ob) &&
          subMask (reachB8_mask sK sW oa .free ob &&& oMask7 2) (reachB8_mask sK sW oa .proj2 ob) &&
          subMask (reachB8_mask sK sW oa .proj2 ob &&& oMask7 2) (reachB8_mask sK sW oa .free ob) &&
          subMask (reachB8_mask sK sW oa ob .free &&& zMask7 4) (reachB8_mask sK sW oa ob .proj1) &&
          subMask (reachB8_mask sK sW oa ob .proj1 &&& zMask7 4) (reachB8_mask sK sW oa ob .free) &&
          subMask (reachB8_mask sK sW oa ob .free &&& oMask7 4) (reachB8_mask sK sW oa ob .proj2) &&
          subMask (reachB8_mask sK sW oa ob .proj2 &&& oMask7 4) (reachB8_mask sK sW oa ob .free)

private lemma checkOpsB_ok : checkOpsB = true := by decide

private lemma checkOpsB_at (sK sW : Bool) (oa ob : BlockOpKind) :
    (((((((((((subMask (reachB8_mask sK sW .free oa ob &&& zMask7 1) (reachB8_mask sK sW .proj1 oa ob) = true ∧
     subMask (reachB8_mask sK sW .proj1 oa ob &&& zMask7 1) (reachB8_mask sK sW .free oa ob) = true) ∧
     subMask (reachB8_mask sK sW .free oa ob &&& oMask7 1) (reachB8_mask sK sW .proj2 oa ob) = true) ∧
     subMask (reachB8_mask sK sW .proj2 oa ob &&& oMask7 1) (reachB8_mask sK sW .free oa ob) = true) ∧
     subMask (reachB8_mask sK sW oa .free ob &&& zMask7 2) (reachB8_mask sK sW oa .proj1 ob) = true) ∧
     subMask (reachB8_mask sK sW oa .proj1 ob &&& zMask7 2) (reachB8_mask sK sW oa .free ob) = true) ∧
     subMask (reachB8_mask sK sW oa .free ob &&& oMask7 2) (reachB8_mask sK sW oa .proj2 ob) = true) ∧
     subMask (reachB8_mask sK sW oa .proj2 ob &&& oMask7 2) (reachB8_mask sK sW oa .free ob) = true) ∧
     subMask (reachB8_mask sK sW oa ob .free &&& zMask7 4) (reachB8_mask sK sW oa ob .proj1) = true) ∧
     subMask (reachB8_mask sK sW oa ob .proj1 &&& zMask7 4) (reachB8_mask sK sW oa ob .free) = true) ∧
     subMask (reachB8_mask sK sW oa ob .free &&& oMask7 4) (reachB8_mask sK sW oa ob .proj2) = true) ∧
     subMask (reachB8_mask sK sW oa ob .proj2 &&& oMask7 4) (reachB8_mask sK sW oa ob .free) = true) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checkOpsB_ok
    sK (by cases sK <;> simp)) sW (by cases sW <;> simp)) oa (mem_allOpKinds oa)) ob (mem_allOpKinds ob)
  simpa only [Bool.and_eq_true] using h

private def checkFactsB : Bool :=
  ([false, true]).all fun sK =>
    allOpKinds.all fun oa =>
      allOpKinds.all fun ob =>
        subMask (reachB8_mask sK false .proj1 oa ob) (reachB8_mask sK true .leftFact oa ob) &&
        subMask (reachB8_mask sK true .leftFact oa ob) (reachB8_mask sK false .proj1 oa ob) &&
        subMask (reachB8_mask sK true .proj2 oa ob) (reachB8_mask sK false .rightFact oa ob) &&
        subMask (reachB8_mask sK false .rightFact oa ob) (reachB8_mask sK true .proj2 oa ob) &&
        subMask (reachB8_mask sK false oa .proj1 ob) (reachB8_mask sK true oa .leftFact ob) &&
        subMask (reachB8_mask sK true oa .leftFact ob) (reachB8_mask sK false oa .proj1 ob) &&
        subMask (reachB8_mask sK true oa .proj2 ob) (reachB8_mask sK false oa .rightFact ob) &&
        subMask (reachB8_mask sK false oa .rightFact ob) (reachB8_mask sK true oa .proj2 ob) &&
        subMask (reachB8_mask sK false oa ob .proj1) (reachB8_mask sK true oa ob .leftFact) &&
        subMask (reachB8_mask sK true oa ob .leftFact) (reachB8_mask sK false oa ob .proj1) &&
        subMask (reachB8_mask sK true oa ob .proj2) (reachB8_mask sK false oa ob .rightFact) &&
        subMask (reachB8_mask sK false oa ob .rightFact) (reachB8_mask sK true oa ob .proj2)

private lemma checkFactsB_ok : checkFactsB = true := by decide

private lemma checkFactsB_at (sK : Bool) (oa ob : BlockOpKind) :
    (((((((((((subMask (reachB8_mask sK false .proj1 oa ob) (reachB8_mask sK true .leftFact oa ob) = true ∧
     subMask (reachB8_mask sK true .leftFact oa ob) (reachB8_mask sK false .proj1 oa ob) = true) ∧
     subMask (reachB8_mask sK true .proj2 oa ob) (reachB8_mask sK false .rightFact oa ob) = true) ∧
     subMask (reachB8_mask sK false .rightFact oa ob) (reachB8_mask sK true .proj2 oa ob) = true) ∧
     subMask (reachB8_mask sK false oa .proj1 ob) (reachB8_mask sK true oa .leftFact ob) = true) ∧
     subMask (reachB8_mask sK true oa .leftFact ob) (reachB8_mask sK false oa .proj1 ob) = true) ∧
     subMask (reachB8_mask sK true oa .proj2 ob) (reachB8_mask sK false oa .rightFact ob) = true) ∧
     subMask (reachB8_mask sK false oa .rightFact ob) (reachB8_mask sK true oa .proj2 ob) = true) ∧
     subMask (reachB8_mask sK false oa ob .proj1) (reachB8_mask sK true oa ob .leftFact) = true) ∧
     subMask (reachB8_mask sK true oa ob .leftFact) (reachB8_mask sK false oa ob .proj1) = true) ∧
     subMask (reachB8_mask sK true oa ob .proj2) (reachB8_mask sK false oa ob .rightFact) = true) ∧
     subMask (reachB8_mask sK false oa ob .rightFact) (reachB8_mask sK true oa ob .proj2) = true) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checkFactsB_ok
    sK (by cases sK <;> simp)) oa (mem_allOpKinds oa)) ob (mem_allOpKinds ob)
  simpa only [Bool.and_eq_true] using h

private lemma checkK_B : ∀ sW o0 o1 o2,
    ((reachB8_mask false sW o0 o1 o2).testBit 0 → (reachB8_mask true sW o0 o1 o2).testBit 127) ∧
    ((reachB8_mask true sW o0 o1 o2).testBit 127 → (reachB8_mask false sW o0 o1 o2).testBit 0) := by
  intro sW o0 o1 o2; cases sW <;> cases o0 <;> cases o1 <;> cases o2 <;> decide

/-- 8-bit and 7-bit packing helpers for `Fin 8 → Bool`. -/
def mask8ToNat (f : Fin 8 → Bool) : Nat :=
  (if f 0 then 1 else 0) + (if f 1 then 2 else 0) + (if f 2 then 4 else 0) +
  (if f 3 then 8 else 0) + (if f 4 then 16 else 0) + (if f 5 then 32 else 0) +
  (if f 6 then 64 else 0) + (if f 7 then 128 else 0)

lemma mask8ToNat_lt (f : Fin 8 → Bool) : mask8ToNat f < 256 := by
  unfold mask8ToNat; split_ifs <;> omega

private lemma mask8ToNat_testBit_of_ge (f : Fin 8 → Bool) {n : Nat} (hn : 8 ≤ n) :
    (mask8ToNat f).testBit n = false := by
  have h1 : mask8ToNat f < 2 ^ 8 := mask8ToNat_lt f
  have h2 : 2 ^ 8 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 h2)

private lemma testBit_bit_add_two_mul_zero (b : Bool) (n : Nat) :
    ((if b then 1 else 0) + 2 * n).testBit 0 = b := by
  rw [Nat.testBit_zero]; cases b <;> simp [Nat.add_mod]

private lemma testBit_bit_add_two_mul_succ (b : Bool) (n k : Nat) :
    ((if b then 1 else 0) + 2 * n).testBit (k + 1) = n.testBit k := by
  rw [Nat.testBit_succ]; congr 1; cases b <;> simp; omega

private lemma ite_mul_const_nat (b : Bool) (c : Nat) :
    (if b then c else 0) = (if b then 1 else 0) * c := by
  cases b <;> simp

private lemma mask8ToNat_testBit (f : Fin 8 → Bool) (j : Fin 8) :
    (mask8ToNat f).testBit j.val = f j := by
  have heq : mask8ToNat f =
      (if f 0 then 1 else 0) + 2 * ((if f 1 then 1 else 0) + 2 * ((if f 2 then 1 else 0) + 2 *
      ((if f 3 then 1 else 0) + 2 * ((if f 4 then 1 else 0) + 2 * ((if f 5 then 1 else 0) + 2 *
      ((if f 6 then 1 else 0) + 2 * ((if f 7 then 1 else 0) + 2 * 0))))))) := by
    unfold mask8ToNat
    simp only [ite_mul_const_nat (f 1) 2, ite_mul_const_nat (f 2) 4, ite_mul_const_nat (f 3) 8,
      ite_mul_const_nat (f 4) 16, ite_mul_const_nat (f 5) 32, ite_mul_const_nat (f 6) 64,
      ite_mul_const_nat (f 7) 128]
    ring
  rw [heq]
  rcases j with ⟨j, hj⟩
  interval_cases j
  · exact testBit_bit_add_two_mul_zero (f 0) _
  · exact (testBit_bit_add_two_mul_succ (f 0) _ 0).trans (testBit_bit_add_two_mul_zero (f 1) _)
  · exact (testBit_bit_add_two_mul_succ (f 0) _ 1).trans ((testBit_bit_add_two_mul_succ (f 1) _ 0).trans (testBit_bit_add_two_mul_zero (f 2) _))
  · exact (testBit_bit_add_two_mul_succ (f 0) _ 2).trans ((testBit_bit_add_two_mul_succ (f 1) _ 1).trans ((testBit_bit_add_two_mul_succ (f 2) _ 0).trans (testBit_bit_add_two_mul_zero (f 3) _)))
  · exact (testBit_bit_add_two_mul_succ (f 0) _ 3).trans ((testBit_bit_add_two_mul_succ (f 1) _ 2).trans ((testBit_bit_add_two_mul_succ (f 2) _ 1).trans ((testBit_bit_add_two_mul_succ (f 3) _ 0).trans (testBit_bit_add_two_mul_zero (f 4) _))))
  · exact (testBit_bit_add_two_mul_succ (f 0) _ 4).trans ((testBit_bit_add_two_mul_succ (f 1) _ 3).trans ((testBit_bit_add_two_mul_succ (f 2) _ 2).trans ((testBit_bit_add_two_mul_succ (f 3) _ 1).trans ((testBit_bit_add_two_mul_succ (f 4) _ 0).trans (testBit_bit_add_two_mul_zero (f 5) _)))))
  · exact (testBit_bit_add_two_mul_succ (f 0) _ 5).trans ((testBit_bit_add_two_mul_succ (f 1) _ 4).trans ((testBit_bit_add_two_mul_succ (f 2) _ 3).trans ((testBit_bit_add_two_mul_succ (f 3) _ 2).trans ((testBit_bit_add_two_mul_succ (f 4) _ 1).trans ((testBit_bit_add_two_mul_succ (f 5) _ 0).trans (testBit_bit_add_two_mul_zero (f 6) _))))))
  · exact (testBit_bit_add_two_mul_succ (f 0) _ 6).trans ((testBit_bit_add_two_mul_succ (f 1) _ 5).trans ((testBit_bit_add_two_mul_succ (f 2) _ 4).trans ((testBit_bit_add_two_mul_succ (f 3) _ 3).trans ((testBit_bit_add_two_mul_succ (f 4) _ 2).trans ((testBit_bit_add_two_mul_succ (f 5) _ 1).trans ((testBit_bit_add_two_mul_succ (f 6) _ 0).trans (testBit_bit_add_two_mul_zero (f 7) _)))))))

private lemma mask8ToNat_xor (f g : Fin 8 → Bool) :
    mask8ToNat (fun j => xor (f j) (g j)) = mask8ToNat f ^^^ mask8ToNat g := by
  apply Nat.eq_of_testBit_eq; intro n; rw [Nat.testBit_xor]
  by_cases hn : n < 8
  · let j : Fin 8 := ⟨n, hn⟩
    rw [show n = j.val from rfl, mask8ToNat_testBit, mask8ToNat_testBit, mask8ToNat_testBit]
  · rw [mask8ToNat_testBit_of_ge _ (by omega), mask8ToNat_testBit_of_ge _ (by omega),
        mask8ToNat_testBit_of_ge _ (by omega)]; rfl

def finset8ToNat (S : Finset (Fin 8)) : Nat := mask8ToNat (fun j => decide (j ∈ S))

private lemma finset8ToNat_mem_list {S : Finset (Fin 8)} (hS : S ∈ F8_L9) :
    finset8ToNat S ∈ f8L9_natList := by
  simp only [F8_L9, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def mask7ToNat (f : Fin 7 → Bool) : Nat :=
  (if f 0 then 1 else 0) + (if f 1 then 2 else 0) + (if f 2 then 4 else 0) +
  (if f 3 then 8 else 0) + (if f 4 then 16 else 0) + (if f 5 then 32 else 0) +
  (if f 6 then 64 else 0)

lemma mask7ToNat_lt (f : Fin 7 → Bool) : mask7ToNat f < 128 := by
  unfold mask7ToNat; split_ifs <;> omega

private lemma mask7ToNat_eq_mask8 (f : Fin 7 → Bool) :
    mask7ToNat f = mask8ToNat (fun j : Fin 8 => if h : j.val < 7 then f ⟨j.val, h⟩ else false) := by
  unfold mask7ToNat mask8ToNat; simp

private lemma mask7ToNat_testBit (f : Fin 7 → Bool) (j : Fin 7) :
    (mask7ToNat f).testBit j.val = f j := by
  rw [mask7ToNat_eq_mask8]
  have h := mask8ToNat_testBit (fun i : Fin 8 => if h : i.val < 7 then f ⟨i.val, h⟩ else false) ⟨j.val, by omega⟩
  simpa [j.isLt] using h

private lemma mask7ToNat_testBit_of_ge (f : Fin 7 → Bool) {n : Nat} (hn : 7 ≤ n) :
    (mask7ToNat f).testBit n = false := by
  have h1 : mask7ToNat f < 2 ^ 7 := mask7ToNat_lt f
  have h2 : 2 ^ 7 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 h2)

private lemma mask7ToNat_xor (f g : Fin 7 → Bool) :
    mask7ToNat (fun j => xor (f j) (g j)) = mask7ToNat f ^^^ mask7ToNat g := by
  apply Nat.eq_of_testBit_eq; intro n; rw [Nat.testBit_xor]
  by_cases hn : n < 7
  · let j : Fin 7 := ⟨n, hn⟩
    rw [show n = j.val from rfl, mask7ToNat_testBit, mask7ToNat_testBit, mask7ToNat_testBit]
  · rw [mask7ToNat_testBit_of_ge _ (by omega), mask7ToNat_testBit_of_ge _ (by omega),
        mask7ToNat_testBit_of_ge _ (by omega)]; rfl

private def wire7Of (j : Fin 7) : Fin 8 :=
  match j.val with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 5 | 5 => 6 | _ => 7

private def finset8ToNat7 (S : Finset (Fin 8)) : Nat :=
  mask7ToNat (fun j => decide (wire7Of j ∈ S))

private lemma finset8ToNat7_mem_list {S : Finset (Fin 8)} (hS : S ∈ F8_L9) (h03 : (0 : Fin 8) ∈ S ↔ (3 : Fin 8) ∈ S) :
    finset8ToNat7 S ∈ f8B7_natList := by
  simp only [F8_L9, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert h03 <;> decide

private def swap07 (j : Fin 8) : Fin 8 :=
  if j = 0 then 7 else if j = 7 then 0 else j

private lemma swap07_invol (j : Fin 8) : swap07 (swap07 j) = j := by fin_cases j <;> rfl

private lemma swap07_inj : Function.Injective swap07 :=
  Function.LeftInverse.injective swap07_invol

private lemma F8_L9_swap07 {S : Finset (Fin 8)} (hS : S ∈ F8_L9) :
    S.image swap07 ∈ F8_L9 := by
  simp only [F8_L9, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Subcase 3a (`Sings ⊆ {{1}, {2}}`): collapsed 256-bit table `reachA8_mask`. -/
private theorem not_blockOpSwap_F8_L9_caseA {K : Type} [Fintype K] [DecidableEq K]
    (Bblock : K → Finset (Fin 8))
    (hdisj : ∀ i j : K, i ≠ j → Disjoint (Bblock i) (Bblock j))
    (hcov : ∀ j : Fin 8, j ∈ Finset.univ.biUnion Bblock)
    (ℱ : Finset (Finset K))
    (hℱ : ∀ S ∈ ℱ, S.biUnion Bblock ∈ F8_L9)
    (hsing : ∀ i : K, ({i} : Finset K) ∈ ℱ → Bblock i = {1} ∨ Bblock i = {2}) :
    ¬ Relation.ReflTransGen (BlockOpSwapStep ℱ)
      ⟨false, false, fun _ => false, fun _ => .free⟩
      ⟨true, true, fun _ => true, fun _ => .free⟩ := by
  have hex : ∀ j : Fin 8, ∃ i : K, j ∈ Bblock i := fun j => by
    rcases Finset.mem_biUnion.mp (hcov j) with ⟨i, _, hi⟩; exact ⟨i, hi⟩
  let blk : Fin 8 → K := fun j => Classical.choose (hex j)
  have hblk_mem : ∀ j : Fin 8, j ∈ Bblock (blk j) := fun j => Classical.choose_spec (hex j)
  have hblk_uniq : ∀ (j : Fin 8) (i : K), j ∈ Bblock i → i = blk j := fun j i hi => by
    by_contra hne; exact Finset.disjoint_left.mp (hdisj i (blk j) hne) hi (hblk_mem j)
  have hmem_biUnion : ∀ (S : Finset K) (j : Fin 8), j ∈ S.biUnion Bblock ↔ blk j ∈ S := fun S j => by
    constructor
    · intro h; rcases Finset.mem_biUnion.mp h with ⟨i, hiS, hji⟩; rwa [← hblk_uniq j i hji]
    · intro h; exact Finset.mem_biUnion.mpr ⟨blk j, h, hblk_mem j⟩
  let pOp (st : BlockOpState K) (j : Fin 8) : BlockOpKind :=
    if ({blk j} : Finset K) ∈ ℱ then st.op (blk j) else .free
  have hsing_idx : ∀ i : K, ({i} : Finset K) ∈ ℱ → i = blk 1 ∨ i = blk 2 := fun i hi => by
    rcases hsing i hi with h1 | h2
    · left; exact hblk_uniq 1 i (by rw [h1]; simp)
    · right; exact hblk_uniq 2 i (by rw [h2]; simp)
  have hblk12_ne : ({blk 1} : Finset K) ∈ ℱ → ({blk 2} : Finset K) ∈ ℱ → blk 1 ≠ blk 2 := by
    intro h1 h2 heq
    have hB1 : Bblock (blk 1) = {1} := by
      rcases hsing (blk 1) h1 with ha | hb
      · exact ha
      · exfalso; have := hblk_mem 1; rw [hb, Finset.mem_singleton] at this; exact absurd this (by decide)
    have h2in := hblk_mem 2; rw [← heq, hB1, Finset.mem_singleton] at h2in; exact absurd h2in (by decide)
  have hz8_bit : ∀ (f : Fin 8 → Bool) (idx : Fin 8) (sm : Nat), sm ∈ f8L9_natList →
      (∀ n, sm.testBit n = decide (n = idx.val)) → f idx = false →
      (zMask8 sm).testBit (mask8ToNat f) = true := by
    intro f idx sm hsm hbits hf
    have hsp := zMask8_spec hsm ⟨mask8ToNat f, mask8ToNat_lt f⟩
    rw [hsp]; simp only [beq_iff_eq]
    apply Nat.eq_of_testBit_eq; intro n; rw [Nat.testBit_and, Nat.zero_testBit, hbits n]
    by_cases hn : n = idx.val
    · subst hn; rw [mask8ToNat_testBit, hf]; rfl
    · simp [hn]
  have ho8_bit : ∀ (f : Fin 8 → Bool) (idx : Fin 8) (sm : Nat), sm ∈ f8L9_natList →
      (∀ n, sm.testBit n = decide (n = idx.val)) → f idx = true →
      (oMask8 sm).testBit (mask8ToNat f) = true := by
    intro f idx sm hsm hbits hf
    have hsp := oMask8_spec hsm ⟨mask8ToNat f, mask8ToNat_lt f⟩
    rw [hsp]; simp only [beq_iff_eq]
    apply Nat.eq_of_testBit_eq; intro n; rw [Nat.testBit_and, hbits n]
    by_cases hn : n = idx.val
    · subst hn; rw [mask8ToNat_testBit, hf]; rfl
    · simp [hn]
  have hbits2 : ∀ n, (2 : Nat).testBit n = decide (n = (1 : Fin 8).val) := fun n => by
    by_cases hn : n = 1
    · subst hn; rfl
    · simp [hn, testBit_two_pow_one hn]
  have hbits4 : ∀ n, (4 : Nat).testBit n = decide (n = (2 : Fin 8).val) := fun n => by
    by_cases hn : n = 2
    · subst hn; rfl
    · simp [hn, testBit_two_pow_two hn]
  have hpres : ∀ {st₁ st₂ : BlockOpState K},
      Relation.ReflTransGen (BlockOpSwapStep ℱ) st₁ st₂ →
      (reachA8_mask st₁.sK st₁.sW (pOp st₁ 1) (pOp st₁ 2)).testBit (mask8ToNat (fun j => st₁.mask (blk j))) = true →
      (reachA8_mask st₂.sK st₂.sW (pOp st₂ 1) (pOp st₂ 2)).testBit (mask8ToNat (fun j => st₂.mask (blk j))) = true := by
    intro st₁ st₂ hp
    induction hp with
    | refl => exact id
    | tail _ hst ih =>
      intro h0; have h1 := ih h0
      cases hst with
      | swapK12 sW op =>
        have hf : mask8ToNat (fun _ : Fin 8 => false) = 0 := by decide
        have ht : mask8ToNat (fun _ : Fin 8 => true) = 255 := by decide
        dsimp only [pOp] at h1 ⊢; rw [hf] at h1; rw [ht]
        exact (checkK_A sW _ _).1 h1
      | swapK21 sW op =>
        have hf : mask8ToNat (fun _ : Fin 8 => false) = 0 := by decide
        have ht : mask8ToNat (fun _ : Fin 8 => true) = 255 := by decide
        dsimp only [pOp] at h1 ⊢; rw [ht] at h1; rw [hf]
        exact (checkK_A sW _ _).2 h1
      | swapSet sK sW mask op S hS hmask hop =>
        set Sraw : Finset (Fin 8) := S.biUnion Bblock
        have hSraw : Sraw ∈ F8_L9 := hℱ S hS
        have hsm : finset8ToNat Sraw ∈ f8L9_natList := finset8ToNat_mem_list hSraw
        set wm : Nat := mask8ToNat (fun j => mask (blk j))
        set sm : Nat := finset8ToNat Sraw
        have hwm_lt : wm < 256 := mask8ToNat_lt _
        have hxor : mask8ToNat (fun j => if blk j ∈ S then !sW else mask (blk j)) = wm ^^^ sm := by
          dsimp only [wm, sm, finset8ToNat]
          rw [← mask8ToNat_xor]; congr 1; funext j
          by_cases hj : blk j ∈ S
          · have hjr : j ∈ Sraw := (hmem_biUnion S j).mpr hj; simp [hj, hjr, hmask (blk j) hj]
          · have hjr : j ∉ Sraw := fun h => hj ((hmem_biUnion S j).mp h); simp [hj, hjr]
        dsimp only [pOp] at h1 ⊢
        rw [hxor]
        set o1 := if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free
        set o2 := if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free
        have hall := checkSwapA_ok
        unfold checkSwapA at hall
        have hc := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
          (List.all_eq_true.mp (List.all_eq_true.mp hall sK (by cases sK <;> simp))
            sW (by cases sW <;> simp)) o1 (mem_allOpKinds o1)) o2 (mem_allOpKinds o2)) sm hsm
        have hfree1 : (!sm.testBit 1 || decide (o1 = .free)) = true := by
          cases hb : sm.testBit 1
          · simp
          · have h1m : (1 : Fin 8) ∈ Sraw := of_decide_eq_true (by
              have ht := mask8ToNat_testBit (fun j => decide (j ∈ Sraw)) 1
              rw [← ht]; exact hb)
            have hfree : op (blk 1) = .free := hop (blk 1) ((hmem_biUnion S 1).mp h1m)
            simp [o1, hfree]
        have hfree2 : (!sm.testBit 2 || decide (o2 = .free)) = true := by
          cases hb : sm.testBit 2
          · simp
          · have h2m : (2 : Fin 8) ∈ Sraw := of_decide_eq_true (by
              have ht := mask8ToNat_testBit (fun j => decide (j ∈ Sraw)) 2
              rw [← ht]; exact hb)
            have hfree : op (blk 2) = .free := hop (blk 2) ((hmem_biUnion S 2).mp h2m)
            simp [o2, hfree]
        simp only [hfree1, hfree2, Bool.and_self, ↓reduceIte] at hc
        cases sW
        · simp only [Bool.false_eq_true, ↓reduceIte] at hc
          have hand0 : (wm &&& sm) = 0 := by
            apply Nat.eq_of_testBit_eq; intro n; rw [Nat.testBit_and, Nat.zero_testBit]
            dsimp only [wm, sm, finset8ToNat]
            by_cases hn : n < 8
            · let j : Fin 8 := ⟨n, hn⟩
              rw [show n = j.val from rfl, mask8ToNat_testBit, mask8ToNat_testBit]
              by_cases hj : j ∈ Sraw
              · simp [hj, hmask (blk j) ((hmem_biUnion S j).mp hj)]
              · simp [hj]
            · rw [mask8ToNat_testBit_of_ge _ (by omega)]; simp
          have hzm : (zMask8 sm).testBit wm = true := by
            simpa [hand0] using zMask8_spec hsm ⟨wm, hwm_lt⟩
          have hbit : ((reachA8_mask sK false o1 o2 &&& zMask8 sm) <<< sm).testBit (wm + sm) = true := by
            rw [testBit_shiftLeft_add, Nat.testBit_and, h1, hzm]; rfl
          rw [xor_eq_add_of_and_zero hand0]
          exact subMask_testBit hc hbit
        · simp only [↓reduceIte] at hc
          have hand1 : (wm &&& sm) = sm := by
            apply Nat.eq_of_testBit_eq; intro n; rw [Nat.testBit_and]
            dsimp only [wm, sm, finset8ToNat]
            by_cases hn : n < 8
            · let j : Fin 8 := ⟨n, hn⟩
              rw [show n = j.val from rfl, mask8ToNat_testBit, mask8ToNat_testBit]
              by_cases hj : j ∈ Sraw
              · simp [hj, hmask (blk j) ((hmem_biUnion S j).mp hj)]
              · simp [hj]
            · rw [mask8ToNat_testBit_of_ge _ (by omega), mask8ToNat_testBit_of_ge _ (by omega)]; rfl
          have hom : (oMask8 sm).testBit wm = true := by
            simpa [hand1] using oMask8_spec hsm ⟨wm, hwm_lt⟩
          obtain ⟨hle, hsub⟩ := xor_eq_sub_of_and_eq hand1
          have hbit : ((reachA8_mask sK true o1 o2 &&& oMask8 sm) >>> sm).testBit (wm - sm) = true := by
            rw [Nat.testBit_shiftRight, show sm + (wm - sm) = wm by omega, Nat.testBit_and, h1, hom]; rfl
          rw [hsub]
          exact subMask_testBit hc hbit
      | insProj1 sK sW mask op i₀ hm ho =>
        dsimp only [pOp] at h1 ⊢
        by_cases h1eq : i₀ = blk 1 ∧ ({blk 1} : Finset K) ∈ ℱ
        · rcases h1eq with ⟨rfl, hf1⟩
          have hp2 : (if ({blk 2} : Finset K) ∈ ℱ then Function.update op (blk 1) .proj1 (blk 2) else .free) =
              (if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free) := by
            by_cases hf2 : ({blk 2} : Finset K) ∈ ℱ
            · simp [hf2, Function.update, Ne.symm (hblk12_ne hf1 hf2)]
            · simp [hf2]
          simp only [hf1, ↓reduceIte, Function.update_self, hp2] at h1 ⊢; rw [ho] at h1
          exact subMask_and_testBit ((checkOpsA_at sK sW _).1.1.1.1.1.1.1) h1 (hz8_bit (fun j => mask (blk j)) 1 2 (by decide) hbits2 hm)
        · by_cases h2eq : i₀ = blk 2 ∧ ({blk 2} : Finset K) ∈ ℱ
          · rcases h2eq with ⟨rfl, hf2⟩
            have hp1 : (if ({blk 1} : Finset K) ∈ ℱ then Function.update op (blk 2) .proj1 (blk 1) else .free) =
                (if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free) := by
              by_cases hf1 : ({blk 1} : Finset K) ∈ ℱ
              · simp [hf1, Function.update, hblk12_ne hf1 hf2]
              · simp [hf1]
            simp only [hf2, ↓reduceIte, Function.update_self, hp1] at h1 ⊢; rw [ho] at h1
            exact subMask_and_testBit ((checkOpsA_at sK sW _).1.1.1.2) h1 (hz8_bit (fun j => mask (blk j)) 2 4 (by decide) hbits4 hm)
          · have hp1 : (if ({blk 1} : Finset K) ∈ ℱ then Function.update op i₀ .proj1 (blk 1) else .free) =
                (if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free) := by
              by_cases hf1 : ({blk 1} : Finset K) ∈ ℱ
              · simp [hf1, Function.update, show blk 1 ≠ i₀ from fun h => h1eq ⟨h.symm, hf1⟩]
              · simp [hf1]
            have hp2 : (if ({blk 2} : Finset K) ∈ ℱ then Function.update op i₀ .proj1 (blk 2) else .free) =
                (if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free) := by
              by_cases hf2 : ({blk 2} : Finset K) ∈ ℱ
              · simp [hf2, Function.update, show blk 2 ≠ i₀ from fun h => h2eq ⟨h.symm, hf2⟩]
              · simp [hf2]
            rwa [hp1, hp2]
      | remProj1 sK sW mask op i₀ hm ho =>
        dsimp only [pOp] at h1 ⊢
        by_cases h1eq : i₀ = blk 1 ∧ ({blk 1} : Finset K) ∈ ℱ
        · rcases h1eq with ⟨rfl, hf1⟩
          have hp2 : (if ({blk 2} : Finset K) ∈ ℱ then Function.update op (blk 1) .free (blk 2) else .free) =
              (if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free) := by
            by_cases hf2 : ({blk 2} : Finset K) ∈ ℱ
            · simp [hf2, Function.update, Ne.symm (hblk12_ne hf1 hf2)]
            · simp [hf2]
          simp only [hf1, ↓reduceIte, Function.update_self, hp2] at h1 ⊢; rw [ho] at h1
          exact subMask_and_testBit ((checkOpsA_at sK sW _).1.1.1.1.1.1.2) h1 (hz8_bit (fun j => mask (blk j)) 1 2 (by decide) hbits2 hm)
        · by_cases h2eq : i₀ = blk 2 ∧ ({blk 2} : Finset K) ∈ ℱ
          · rcases h2eq with ⟨rfl, hf2⟩
            have hp1 : (if ({blk 1} : Finset K) ∈ ℱ then Function.update op (blk 2) .free (blk 1) else .free) =
                (if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free) := by
              by_cases hf1 : ({blk 1} : Finset K) ∈ ℱ
              · simp [hf1, Function.update, hblk12_ne hf1 hf2]
              · simp [hf1]
            simp only [hf2, ↓reduceIte, Function.update_self, hp1] at h1 ⊢; rw [ho] at h1
            exact subMask_and_testBit ((checkOpsA_at sK sW _).1.1.2) h1 (hz8_bit (fun j => mask (blk j)) 2 4 (by decide) hbits4 hm)
          · have hp1 : (if ({blk 1} : Finset K) ∈ ℱ then Function.update op i₀ .free (blk 1) else .free) =
                (if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free) := by
              by_cases hf1 : ({blk 1} : Finset K) ∈ ℱ
              · simp [hf1, Function.update, show blk 1 ≠ i₀ from fun h => h1eq ⟨h.symm, hf1⟩]
              · simp [hf1]
            have hp2 : (if ({blk 2} : Finset K) ∈ ℱ then Function.update op i₀ .free (blk 2) else .free) =
                (if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free) := by
              by_cases hf2 : ({blk 2} : Finset K) ∈ ℱ
              · simp [hf2, Function.update, show blk 2 ≠ i₀ from fun h => h2eq ⟨h.symm, hf2⟩]
              · simp [hf2]
            rwa [hp1, hp2]
      | insProj2 sK sW mask op i₀ hm ho =>
        dsimp only [pOp] at h1 ⊢
        by_cases h1eq : i₀ = blk 1 ∧ ({blk 1} : Finset K) ∈ ℱ
        · rcases h1eq with ⟨rfl, hf1⟩
          have hp2 : (if ({blk 2} : Finset K) ∈ ℱ then Function.update op (blk 1) .proj2 (blk 2) else .free) =
              (if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free) := by
            by_cases hf2 : ({blk 2} : Finset K) ∈ ℱ
            · simp [hf2, Function.update, Ne.symm (hblk12_ne hf1 hf2)]
            · simp [hf2]
          simp only [hf1, ↓reduceIte, Function.update_self, hp2] at h1 ⊢; rw [ho] at h1
          exact subMask_and_testBit ((checkOpsA_at sK sW _).1.1.1.1.1.2) h1 (ho8_bit (fun j => mask (blk j)) 1 2 (by decide) hbits2 hm)
        · by_cases h2eq : i₀ = blk 2 ∧ ({blk 2} : Finset K) ∈ ℱ
          · rcases h2eq with ⟨rfl, hf2⟩
            have hp1 : (if ({blk 1} : Finset K) ∈ ℱ then Function.update op (blk 2) .proj2 (blk 1) else .free) =
                (if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free) := by
              by_cases hf1 : ({blk 1} : Finset K) ∈ ℱ
              · simp [hf1, Function.update, hblk12_ne hf1 hf2]
              · simp [hf1]
            simp only [hf2, ↓reduceIte, Function.update_self, hp1] at h1 ⊢; rw [ho] at h1
            exact subMask_and_testBit ((checkOpsA_at sK sW _).1.2) h1 (ho8_bit (fun j => mask (blk j)) 2 4 (by decide) hbits4 hm)
          · have hp1 : (if ({blk 1} : Finset K) ∈ ℱ then Function.update op i₀ .proj2 (blk 1) else .free) =
                (if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free) := by
              by_cases hf1 : ({blk 1} : Finset K) ∈ ℱ
              · simp [hf1, Function.update, show blk 1 ≠ i₀ from fun h => h1eq ⟨h.symm, hf1⟩]
              · simp [hf1]
            have hp2 : (if ({blk 2} : Finset K) ∈ ℱ then Function.update op i₀ .proj2 (blk 2) else .free) =
                (if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free) := by
              by_cases hf2 : ({blk 2} : Finset K) ∈ ℱ
              · simp [hf2, Function.update, show blk 2 ≠ i₀ from fun h => h2eq ⟨h.symm, hf2⟩]
              · simp [hf2]
            rwa [hp1, hp2]
      | remProj2 sK sW mask op i₀ hm ho =>
        dsimp only [pOp] at h1 ⊢
        by_cases h1eq : i₀ = blk 1 ∧ ({blk 1} : Finset K) ∈ ℱ
        · rcases h1eq with ⟨rfl, hf1⟩
          have hp2 : (if ({blk 2} : Finset K) ∈ ℱ then Function.update op (blk 1) .free (blk 2) else .free) =
              (if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free) := by
            by_cases hf2 : ({blk 2} : Finset K) ∈ ℱ
            · simp [hf2, Function.update, Ne.symm (hblk12_ne hf1 hf2)]
            · simp [hf2]
          simp only [hf1, ↓reduceIte, Function.update_self, hp2] at h1 ⊢; rw [ho] at h1
          exact subMask_and_testBit ((checkOpsA_at sK sW _).1.1.1.1.2) h1 (ho8_bit (fun j => mask (blk j)) 1 2 (by decide) hbits2 hm)
        · by_cases h2eq : i₀ = blk 2 ∧ ({blk 2} : Finset K) ∈ ℱ
          · rcases h2eq with ⟨rfl, hf2⟩
            have hp1 : (if ({blk 1} : Finset K) ∈ ℱ then Function.update op (blk 2) .free (blk 1) else .free) =
                (if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free) := by
              by_cases hf1 : ({blk 1} : Finset K) ∈ ℱ
              · simp [hf1, Function.update, hblk12_ne hf1 hf2]
              · simp [hf1]
            simp only [hf2, ↓reduceIte, Function.update_self, hp1] at h1 ⊢; rw [ho] at h1
            exact subMask_and_testBit ((checkOpsA_at sK sW _).2) h1 (ho8_bit (fun j => mask (blk j)) 2 4 (by decide) hbits4 hm)
          · have hp1 : (if ({blk 1} : Finset K) ∈ ℱ then Function.update op i₀ .free (blk 1) else .free) =
                (if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free) := by
              by_cases hf1 : ({blk 1} : Finset K) ∈ ℱ
              · simp [hf1, Function.update, show blk 1 ≠ i₀ from fun h => h1eq ⟨h.symm, hf1⟩]
              · simp [hf1]
            have hp2 : (if ({blk 2} : Finset K) ∈ ℱ then Function.update op i₀ .free (blk 2) else .free) =
                (if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free) := by
              by_cases hf2 : ({blk 2} : Finset K) ∈ ℱ
              · simp [hf2, Function.update, show blk 2 ≠ i₀ from fun h => h2eq ⟨h.symm, hf2⟩]
              · simp [hf2]
            rwa [hp1, hp2]
      | swapP1L sK mask op i₀ hi₀ ho =>
        dsimp only [pOp] at h1 ⊢
        rcases hsing_idx i₀ hi₀ with rfl | rfl
        · have hp2 : (if ({blk 2} : Finset K) ∈ ℱ then Function.update op (blk 1) .leftFact (blk 2) else .free) =
              (if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free) := by
            by_cases hf2 : ({blk 2} : Finset K) ∈ ℱ
            · simp [hf2, Function.update, Ne.symm (hblk12_ne hi₀ hf2)]
            · simp [hf2]
          simp only [hi₀, ↓reduceIte, Function.update_self, hp2] at h1 ⊢; rw [ho] at h1
          exact subMask_testBit ((checkFactsA_at sK _).1.1.1.1.1.1.1) h1
        · have hp1 : (if ({blk 1} : Finset K) ∈ ℱ then Function.update op (blk 2) .leftFact (blk 1) else .free) =
              (if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free) := by
            by_cases hf1 : ({blk 1} : Finset K) ∈ ℱ
            · simp [hf1, Function.update, hblk12_ne hf1 hi₀]
            · simp [hf1]
          simp only [hi₀, ↓reduceIte, Function.update_self, hp1] at h1 ⊢; rw [ho] at h1
          exact subMask_testBit ((checkFactsA_at sK _).1.1.1.2) h1
      | swapLP1 sK mask op i₀ hi₀ ho =>
        dsimp only [pOp] at h1 ⊢
        rcases hsing_idx i₀ hi₀ with rfl | rfl
        · have hp2 : (if ({blk 2} : Finset K) ∈ ℱ then Function.update op (blk 1) .proj1 (blk 2) else .free) =
              (if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free) := by
            by_cases hf2 : ({blk 2} : Finset K) ∈ ℱ
            · simp [hf2, Function.update, Ne.symm (hblk12_ne hi₀ hf2)]
            · simp [hf2]
          simp only [hi₀, ↓reduceIte, Function.update_self, hp2] at h1 ⊢; rw [ho] at h1
          exact subMask_testBit ((checkFactsA_at sK _).1.1.1.1.1.1.2) h1
        · have hp1 : (if ({blk 1} : Finset K) ∈ ℱ then Function.update op (blk 2) .proj1 (blk 1) else .free) =
              (if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free) := by
            by_cases hf1 : ({blk 1} : Finset K) ∈ ℱ
            · simp [hf1, Function.update, hblk12_ne hf1 hi₀]
            · simp [hf1]
          simp only [hi₀, ↓reduceIte, Function.update_self, hp1] at h1 ⊢; rw [ho] at h1
          exact subMask_testBit ((checkFactsA_at sK _).1.1.2) h1
      | swapQ2R sK mask op i₀ hi₀ ho =>
        dsimp only [pOp] at h1 ⊢
        rcases hsing_idx i₀ hi₀ with rfl | rfl
        · have hp2 : (if ({blk 2} : Finset K) ∈ ℱ then Function.update op (blk 1) .rightFact (blk 2) else .free) =
              (if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free) := by
            by_cases hf2 : ({blk 2} : Finset K) ∈ ℱ
            · simp [hf2, Function.update, Ne.symm (hblk12_ne hi₀ hf2)]
            · simp [hf2]
          simp only [hi₀, ↓reduceIte, Function.update_self, hp2] at h1 ⊢; rw [ho] at h1
          exact subMask_testBit ((checkFactsA_at sK _).1.1.1.1.1.2) h1
        · have hp1 : (if ({blk 1} : Finset K) ∈ ℱ then Function.update op (blk 2) .rightFact (blk 1) else .free) =
              (if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free) := by
            by_cases hf1 : ({blk 1} : Finset K) ∈ ℱ
            · simp [hf1, Function.update, hblk12_ne hf1 hi₀]
            · simp [hf1]
          simp only [hi₀, ↓reduceIte, Function.update_self, hp1] at h1 ⊢; rw [ho] at h1
          exact subMask_testBit ((checkFactsA_at sK _).1.2) h1
      | swapRQ2 sK mask op i₀ hi₀ ho =>
        dsimp only [pOp] at h1 ⊢
        rcases hsing_idx i₀ hi₀ with rfl | rfl
        · have hp2 : (if ({blk 2} : Finset K) ∈ ℱ then Function.update op (blk 1) .proj2 (blk 2) else .free) =
              (if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free) := by
            by_cases hf2 : ({blk 2} : Finset K) ∈ ℱ
            · simp [hf2, Function.update, Ne.symm (hblk12_ne hi₀ hf2)]
            · simp [hf2]
          simp only [hi₀, ↓reduceIte, Function.update_self, hp2] at h1 ⊢; rw [ho] at h1
          exact subMask_testBit ((checkFactsA_at sK _).1.1.1.1.2) h1
        · have hp1 : (if ({blk 1} : Finset K) ∈ ℱ then Function.update op (blk 2) .proj2 (blk 1) else .free) =
              (if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free) := by
            by_cases hf1 : ({blk 1} : Finset K) ∈ ℱ
            · simp [hf1, Function.update, hblk12_ne hf1 hi₀]
            · simp [hf1]
          simp only [hi₀, ↓reduceIte, Function.update_self, hp1] at h1 ⊢; rw [ho] at h1
          exact subMask_testBit ((checkFactsA_at sK _).2) h1
  intro hp
  have hst : (reachA8_mask false false .free .free).testBit (mask8ToNat (fun _ => false)) = true := by decide
  have hgoal := hpres hp (by simpa [pOp] using hst)
  have hbad : (reachA8_mask true true .free .free).testBit (mask8ToNat (fun _ => true)) = false := by decide
  have hgoal' : (reachA8_mask true true .free .free).testBit (mask8ToNat (fun _ => true)) = true := by
    simpa [pOp] using hgoal
  rw [hbad] at hgoal'; exact Bool.false_ne_true hgoal'

/-- Subcase 3b (`Sings ⊆ {{0, 3}, {1}, {2}}` with `{0, 3}` a block): collapsed 128-bit table `reachB8_mask`. -/
private theorem not_blockOpSwap_F8_L9_caseB {K : Type} [Fintype K] [DecidableEq K]
    (Bblock : K → Finset (Fin 8))
    (hdisj : ∀ i j : K, i ≠ j → Disjoint (Bblock i) (Bblock j))
    (hcov : ∀ j : Fin 8, j ∈ Finset.univ.biUnion Bblock)
    (ℱ : Finset (Finset K))
    (hℱ : ∀ S ∈ ℱ, S.biUnion Bblock ∈ F8_L9)
    (i03 : K) (_hi03_mem : ({i03} : Finset K) ∈ ℱ) (hi03_eq : Bblock i03 = {0, 3})
    (hsing : ∀ i : K, ({i} : Finset K) ∈ ℱ → Bblock i = {0, 3} ∨ Bblock i = {1} ∨ Bblock i = {2}) :
    ¬ Relation.ReflTransGen (BlockOpSwapStep ℱ)
      ⟨false, false, fun _ => false, fun _ => .free⟩
      ⟨true, true, fun _ => true, fun _ => .free⟩ := by
  have hex : ∀ j : Fin 8, ∃ i : K, j ∈ Bblock i := fun j => by
    rcases Finset.mem_biUnion.mp (hcov j) with ⟨i, _, hi⟩; exact ⟨i, hi⟩
  let blk : Fin 8 → K := fun j => Classical.choose (hex j)
  have hblk_mem : ∀ j : Fin 8, j ∈ Bblock (blk j) := fun j => Classical.choose_spec (hex j)
  have hblk_uniq : ∀ (j : Fin 8) (i : K), j ∈ Bblock i → i = blk j := fun j i hi => by
    by_contra hne; exact Finset.disjoint_left.mp (hdisj i (blk j) hne) hi (hblk_mem j)
  have hmem_biUnion : ∀ (S : Finset K) (j : Fin 8), j ∈ S.biUnion Bblock ↔ blk j ∈ S := fun S j => by
    constructor
    · intro h; rcases Finset.mem_biUnion.mp h with ⟨i, hiS, hji⟩; rwa [← hblk_uniq j i hji]
    · intro h; exact Finset.mem_biUnion.mpr ⟨blk j, h, hblk_mem j⟩
  have hblk0 : blk 0 = i03 := (hblk_uniq 0 i03 (by rw [hi03_eq]; simp)).symm
  have hblk3 : blk 3 = i03 := (hblk_uniq 3 i03 (by rw [hi03_eq]; simp)).symm
  have hi03_ne1 : i03 ≠ blk 1 := fun h => by
    have := hblk_mem 1; rw [← h, hi03_eq] at this; exact absurd this (by decide)
  have hi03_ne2 : i03 ≠ blk 2 := fun h => by
    have := hblk_mem 2; rw [← h, hi03_eq] at this; exact absurd this (by decide)
  have hblk12_ne : ({blk 1} : Finset K) ∈ ℱ → ({blk 2} : Finset K) ∈ ℱ → blk 1 ≠ blk 2 := by
    intro h1 h2 heq
    have hB1 : Bblock (blk 1) = {1} := by
      rcases hsing (blk 1) h1 with h0 | ha | hb
      · exfalso; have := hblk_mem 1; rw [h0] at this; exact absurd this (by decide)
      · exact ha
      · exfalso; have := hblk_mem 1; rw [hb] at this; exact absurd this (by decide)
    have h2in := hblk_mem 2; rw [← heq, hB1] at h2in; exact absurd h2in (by decide)
  have hsing_idx : ∀ i : K, ({i} : Finset K) ∈ ℱ → i = i03 ∨ i = blk 1 ∨ i = blk 2 := fun i hi => by
    rcases hsing i hi with h0 | h1 | h2
    · left; rw [← hblk0]; exact hblk_uniq 0 i (by rw [h0]; simp)
    · right; left; exact hblk_uniq 1 i (by rw [h1]; simp)
    · right; right; exact hblk_uniq 2 i (by rw [h2]; simp)
  let pOp (st : BlockOpState K) (j : Fin 8) : BlockOpKind :=
    if ({blk j} : Finset K) ∈ ℱ then st.op (blk j) else .free
  have hz7_bit : ∀ (f : Fin 7 → Bool) (idx : Fin 7) (sm : Nat), sm ∈ f8B7_natList →
      (∀ n, sm.testBit n = decide (n = idx.val)) → f idx = false →
      (zMask7 sm).testBit (mask7ToNat f) = true := by
    intro f idx sm hsm hbits hf
    have hsp := zMask7_spec sm hsm ⟨mask7ToNat f, mask7ToNat_lt f⟩
    rw [hsp]; simp only [beq_iff_eq]
    apply Nat.eq_of_testBit_eq; intro n; rw [Nat.testBit_and, Nat.zero_testBit, hbits n]
    by_cases hn : n = idx.val
    · subst hn; rw [mask7ToNat_testBit, hf]; rfl
    · simp [hn]
  have ho7_bit : ∀ (f : Fin 7 → Bool) (idx : Fin 7) (sm : Nat), sm ∈ f8B7_natList →
      (∀ n, sm.testBit n = decide (n = idx.val)) → f idx = true →
      (oMask7 sm).testBit (mask7ToNat f) = true := by
    intro f idx sm hsm hbits hf
    have hsp := oMask7_spec sm hsm ⟨mask7ToNat f, mask7ToNat_lt f⟩
    rw [hsp]; simp only [beq_iff_eq]
    apply Nat.eq_of_testBit_eq; intro n; rw [Nat.testBit_and, hbits n]
    by_cases hn : n = idx.val
    · subst hn; rw [mask7ToNat_testBit, hf]; rfl
    · simp [hn]
  have hbits1 : ∀ n, (1 : Nat).testBit n = decide (n = (0 : Fin 7).val) := fun n => by
    by_cases hn : n = 0
    · subst hn; rfl
    · simp [hn, testBit_one_ne hn]
  have hbits2 : ∀ n, (2 : Nat).testBit n = decide (n = (1 : Fin 7).val) := fun n => by
    by_cases hn : n = 1
    · subst hn; rfl
    · simp [hn, testBit_two_pow_one hn]
  have hbits4 : ∀ n, (4 : Nat).testBit n = decide (n = (2 : Fin 7).val) := fun n => by
    by_cases hn : n = 2
    · subst hn; rfl
    · simp [hn, testBit_two_pow_two hn]
  have hpres : ∀ {st₁ st₂ : BlockOpState K},
      Relation.ReflTransGen (BlockOpSwapStep ℱ) st₁ st₂ →
      (reachB8_mask st₁.sK st₁.sW (st₁.op i03) (pOp st₁ 1) (pOp st₁ 2)).testBit
        (mask7ToNat (fun j => st₁.mask (blk (wire7Of j)))) = true →
      (reachB8_mask st₂.sK st₂.sW (st₂.op i03) (pOp st₂ 1) (pOp st₂ 2)).testBit
        (mask7ToNat (fun j => st₂.mask (blk (wire7Of j)))) = true := by
    intro st₁ st₂ hp
    induction hp with
    | refl => exact id
    | tail _ hst ih =>
      intro h0; have h1 := ih h0
      cases hst with
      | swapK12 sW op =>
        have hf : mask7ToNat (fun _ : Fin 7 => false) = 0 := by decide
        have ht : mask7ToNat (fun _ : Fin 7 => true) = 127 := by decide
        dsimp only [pOp] at h1 ⊢; rw [hf] at h1; rw [ht]
        exact (checkK_B sW _ _ _).1 h1
      | swapK21 sW op =>
        have hf : mask7ToNat (fun _ : Fin 7 => false) = 0 := by decide
        have ht : mask7ToNat (fun _ : Fin 7 => true) = 127 := by decide
        dsimp only [pOp] at h1 ⊢; rw [ht] at h1; rw [hf]
        exact (checkK_B sW _ _ _).2 h1
      | swapSet sK sW mask op S hS hmask hop =>
        set Sraw : Finset (Fin 8) := S.biUnion Bblock
        have hSraw : Sraw ∈ F8_L9 := hℱ S hS
        have h03 : (0 : Fin 8) ∈ Sraw ↔ (3 : Fin 8) ∈ Sraw := by
          rw [hmem_biUnion, hmem_biUnion, hblk0, hblk3]
        have hsm : finset8ToNat7 Sraw ∈ f8B7_natList := finset8ToNat7_mem_list hSraw h03
        set wm : Nat := mask7ToNat (fun j => mask (blk (wire7Of j)))
        set sm : Nat := finset8ToNat7 Sraw
        have hwm_lt : wm < 128 := mask7ToNat_lt _
        have hxor : mask7ToNat (fun j => if blk (wire7Of j) ∈ S then !sW else mask (blk (wire7Of j))) = wm ^^^ sm := by
          dsimp only [wm, sm, finset8ToNat7]
          rw [← mask7ToNat_xor]; congr 1; funext j
          by_cases hj : blk (wire7Of j) ∈ S
          · have hjr : wire7Of j ∈ Sraw := (hmem_biUnion S (wire7Of j)).mpr hj; simp [hj, hjr, hmask _ hj]
          · have hjr : wire7Of j ∉ Sraw := fun h => hj ((hmem_biUnion S (wire7Of j)).mp h); simp [hj, hjr]
        dsimp only [pOp] at h1 ⊢
        rw [hxor]
        set o0 := op i03
        set o1 := if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free
        set o2 := if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free
        have hall := checkSwapB_ok
        unfold checkSwapB at hall
        have hc := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
          (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hall
            sK (by cases sK <;> simp)) sW (by cases sW <;> simp))
            o0 (mem_allOpKinds o0)) o1 (mem_allOpKinds o1)) o2 (mem_allOpKinds o2)) sm hsm
        have hfree0 : (!sm.testBit 0 || decide (o0 = .free)) = true := by
          cases hb : sm.testBit 0
          · simp
          · have h0m : (0 : Fin 8) ∈ Sraw := of_decide_eq_true (by
              have ht := mask7ToNat_testBit (fun j => decide (wire7Of j ∈ Sraw)) 0
              rw [show wire7Of 0 = 0 from rfl] at ht; rw [← ht]; exact hb)
            have hfree : op i03 = .free := hblk0 ▸ hop (blk 0) ((hmem_biUnion S 0).mp h0m)
            simp [o0, hfree]
        have hfree1 : (!sm.testBit 1 || decide (o1 = .free)) = true := by
          cases hb : sm.testBit 1
          · simp
          · have h1m : (1 : Fin 8) ∈ Sraw := of_decide_eq_true (by
              have ht := mask7ToNat_testBit (fun j => decide (wire7Of j ∈ Sraw)) 1
              rw [show wire7Of 1 = 1 from rfl] at ht; rw [← ht]; exact hb)
            have hfree : op (blk 1) = .free := hop (blk 1) ((hmem_biUnion S 1).mp h1m)
            simp [o1, hfree]
        have hfree2 : (!sm.testBit 2 || decide (o2 = .free)) = true := by
          cases hb : sm.testBit 2
          · simp
          · have h2m : (2 : Fin 8) ∈ Sraw := of_decide_eq_true (by
              have ht := mask7ToNat_testBit (fun j => decide (wire7Of j ∈ Sraw)) 2
              rw [show wire7Of 2 = 2 from rfl] at ht; rw [← ht]; exact hb)
            have hfree : op (blk 2) = .free := hop (blk 2) ((hmem_biUnion S 2).mp h2m)
            simp [o2, hfree]
        simp only [hfree0, hfree1, hfree2, Bool.and_self, ↓reduceIte] at hc
        cases sW
        · simp only [Bool.false_eq_true, ↓reduceIte] at hc
          have hand0 : (wm &&& sm) = 0 := by
            apply Nat.eq_of_testBit_eq; intro n; rw [Nat.testBit_and, Nat.zero_testBit]
            dsimp only [wm, sm, finset8ToNat7]
            by_cases hn : n < 7
            · let j : Fin 7 := ⟨n, hn⟩
              rw [show n = j.val from rfl, mask7ToNat_testBit, mask7ToNat_testBit]
              by_cases hj : wire7Of j ∈ Sraw
              · simp [hj, hmask (blk (wire7Of j)) ((hmem_biUnion S (wire7Of j)).mp hj)]
              · simp [hj]
            · rw [mask7ToNat_testBit_of_ge _ (by omega)]; simp
          have hzm : (zMask7 sm).testBit wm = true := by
            simpa [hand0] using zMask7_spec sm hsm ⟨wm, hwm_lt⟩
          have hbit : ((reachB8_mask sK false o0 o1 o2 &&& zMask7 sm) <<< sm).testBit (wm + sm) = true := by
            rw [testBit_shiftLeft_add, Nat.testBit_and, h1, hzm]; rfl
          rw [xor_eq_add_of_and_zero hand0]
          exact subMask_testBit hc hbit
        · simp only [↓reduceIte] at hc
          have hand1 : (wm &&& sm) = sm := by
            apply Nat.eq_of_testBit_eq; intro n; rw [Nat.testBit_and]
            dsimp only [wm, sm, finset8ToNat7]
            by_cases hn : n < 7
            · let j : Fin 7 := ⟨n, hn⟩
              rw [show n = j.val from rfl, mask7ToNat_testBit, mask7ToNat_testBit]
              by_cases hj : wire7Of j ∈ Sraw
              · simp [hj, hmask (blk (wire7Of j)) ((hmem_biUnion S (wire7Of j)).mp hj)]
              · simp [hj]
            · rw [mask7ToNat_testBit_of_ge _ (by omega), mask7ToNat_testBit_of_ge _ (by omega)]; rfl
          have hom : (oMask7 sm).testBit wm = true := by
            simpa [hand1] using oMask7_spec sm hsm ⟨wm, hwm_lt⟩
          obtain ⟨hle, hsub⟩ := xor_eq_sub_of_and_eq hand1
          have hbit : ((reachB8_mask sK true o0 o1 o2 &&& oMask7 sm) >>> sm).testBit (wm - sm) = true := by
            rw [Nat.testBit_shiftRight, show sm + (wm - sm) = wm by omega, Nat.testBit_and, h1, hom]; rfl
          rw [hsub]
          exact subMask_testBit hc hbit
      | insProj1 sK sW mask op i₀ hm ho =>
        dsimp only [pOp] at h1 ⊢
        by_cases h0eq : i₀ = i03
        · subst i₀
          have hp1 : (if ({blk 1} : Finset K) ∈ ℱ then Function.update op i03 .proj1 (blk 1) else .free) =
              (if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free) := by
            simp [Function.update, Ne.symm hi03_ne1]
          have hp2 : (if ({blk 2} : Finset K) ∈ ℱ then Function.update op i03 .proj1 (blk 2) else .free) =
              (if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free) := by
            simp [Function.update, Ne.symm hi03_ne2]
          simp only [Function.update_self, hp1, hp2] at h1 ⊢; rw [ho] at h1
          exact subMask_and_testBit ((checkOpsB_at sK sW _ _).1.1.1.1.1.1.1.1.1.1.1) h1 (hz7_bit (fun j => mask (blk (wire7Of j))) 0 1 (by decide) hbits1 (by simpa [wire7Of, hblk0] using hm))
        · by_cases h1eq : i₀ = blk 1 ∧ ({blk 1} : Finset K) ∈ ℱ
          · rcases h1eq with ⟨rfl, hf1⟩
            have hp0 : Function.update op (blk 1) .proj1 i03 = op i03 := by simp [Function.update, hi03_ne1]
            have hp2 : (if ({blk 2} : Finset K) ∈ ℱ then Function.update op (blk 1) .proj1 (blk 2) else .free) =
                (if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free) := by
              by_cases hf2 : ({blk 2} : Finset K) ∈ ℱ
              · simp [hf2, Function.update, Ne.symm (hblk12_ne hf1 hf2)]
              · simp [hf2]
            simp only [hf1, ↓reduceIte, Function.update_self, hp0, hp2] at h1 ⊢; rw [ho] at h1
            exact subMask_and_testBit ((checkOpsB_at sK sW _ _).1.1.1.1.1.1.1.2) h1 (hz7_bit (fun j => mask (blk (wire7Of j))) 1 2 (by decide) hbits2 (by simpa [wire7Of] using hm))
          · by_cases h2eq : i₀ = blk 2 ∧ ({blk 2} : Finset K) ∈ ℱ
            · rcases h2eq with ⟨rfl, hf2⟩
              have hp0 : Function.update op (blk 2) .proj1 i03 = op i03 := by simp [Function.update, hi03_ne2]
              have hp1 : (if ({blk 1} : Finset K) ∈ ℱ then Function.update op (blk 2) .proj1 (blk 1) else .free) =
                  (if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free) := by
                by_cases hf1 : ({blk 1} : Finset K) ∈ ℱ
                · simp [hf1, Function.update, hblk12_ne hf1 hf2]
                · simp [hf1]
              simp only [hf2, ↓reduceIte, Function.update_self, hp0, hp1] at h1 ⊢; rw [ho] at h1
              exact subMask_and_testBit ((checkOpsB_at sK sW _ _).1.1.1.2) h1 (hz7_bit (fun j => mask (blk (wire7Of j))) 2 4 (by decide) hbits4 (by simpa [wire7Of] using hm))
            · have hp0 : Function.update op i₀ .proj1 i03 = op i03 := by simp [Function.update, Ne.symm h0eq]
              have hp1 : (if ({blk 1} : Finset K) ∈ ℱ then Function.update op i₀ .proj1 (blk 1) else .free) =
                  (if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free) := by
                by_cases hf1 : ({blk 1} : Finset K) ∈ ℱ
                · simp [hf1, Function.update, show blk 1 ≠ i₀ from fun h => h1eq ⟨h.symm, hf1⟩]
                · simp [hf1]
              have hp2 : (if ({blk 2} : Finset K) ∈ ℱ then Function.update op i₀ .proj1 (blk 2) else .free) =
                  (if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free) := by
                by_cases hf2 : ({blk 2} : Finset K) ∈ ℱ
                · simp [hf2, Function.update, show blk 2 ≠ i₀ from fun h => h2eq ⟨h.symm, hf2⟩]
                · simp [hf2]
              rwa [hp0, hp1, hp2]
      | remProj1 sK sW mask op i₀ hm ho =>
        dsimp only [pOp] at h1 ⊢
        by_cases h0eq : i₀ = i03
        · subst i₀
          have hp1 : (if ({blk 1} : Finset K) ∈ ℱ then Function.update op i03 .free (blk 1) else .free) =
              (if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free) := by
            simp [Function.update, Ne.symm hi03_ne1]
          have hp2 : (if ({blk 2} : Finset K) ∈ ℱ then Function.update op i03 .free (blk 2) else .free) =
              (if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free) := by
            simp [Function.update, Ne.symm hi03_ne2]
          simp only [Function.update_self, hp1, hp2] at h1 ⊢; rw [ho] at h1
          exact subMask_and_testBit ((checkOpsB_at sK sW _ _).1.1.1.1.1.1.1.1.1.1.2) h1 (hz7_bit (fun j => mask (blk (wire7Of j))) 0 1 (by decide) hbits1 (by simpa [wire7Of, hblk0] using hm))
        · by_cases h1eq : i₀ = blk 1 ∧ ({blk 1} : Finset K) ∈ ℱ
          · rcases h1eq with ⟨rfl, hf1⟩
            have hp0 : Function.update op (blk 1) .free i03 = op i03 := by simp [Function.update, hi03_ne1]
            have hp2 : (if ({blk 2} : Finset K) ∈ ℱ then Function.update op (blk 1) .free (blk 2) else .free) =
                (if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free) := by
              by_cases hf2 : ({blk 2} : Finset K) ∈ ℱ
              · simp [hf2, Function.update, Ne.symm (hblk12_ne hf1 hf2)]
              · simp [hf2]
            simp only [hf1, ↓reduceIte, Function.update_self, hp0, hp2] at h1 ⊢; rw [ho] at h1
            exact subMask_and_testBit ((checkOpsB_at sK sW _ _).1.1.1.1.1.1.2) h1 (hz7_bit (fun j => mask (blk (wire7Of j))) 1 2 (by decide) hbits2 (by simpa [wire7Of] using hm))
          · by_cases h2eq : i₀ = blk 2 ∧ ({blk 2} : Finset K) ∈ ℱ
            · rcases h2eq with ⟨rfl, hf2⟩
              have hp0 : Function.update op (blk 2) .free i03 = op i03 := by simp [Function.update, hi03_ne2]
              have hp1 : (if ({blk 1} : Finset K) ∈ ℱ then Function.update op (blk 2) .free (blk 1) else .free) =
                  (if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free) := by
                by_cases hf1 : ({blk 1} : Finset K) ∈ ℱ
                · simp [hf1, Function.update, hblk12_ne hf1 hf2]
                · simp [hf1]
              simp only [hf2, ↓reduceIte, Function.update_self, hp0, hp1] at h1 ⊢; rw [ho] at h1
              exact subMask_and_testBit ((checkOpsB_at sK sW _ _).1.1.2) h1 (hz7_bit (fun j => mask (blk (wire7Of j))) 2 4 (by decide) hbits4 (by simpa [wire7Of] using hm))
            · have hp0 : Function.update op i₀ .free i03 = op i03 := by simp [Function.update, Ne.symm h0eq]
              have hp1 : (if ({blk 1} : Finset K) ∈ ℱ then Function.update op i₀ .free (blk 1) else .free) =
                  (if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free) := by
                by_cases hf1 : ({blk 1} : Finset K) ∈ ℱ
                · simp [hf1, Function.update, show blk 1 ≠ i₀ from fun h => h1eq ⟨h.symm, hf1⟩]
                · simp [hf1]
              have hp2 : (if ({blk 2} : Finset K) ∈ ℱ then Function.update op i₀ .free (blk 2) else .free) =
                  (if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free) := by
                by_cases hf2 : ({blk 2} : Finset K) ∈ ℱ
                · simp [hf2, Function.update, show blk 2 ≠ i₀ from fun h => h2eq ⟨h.symm, hf2⟩]
                · simp [hf2]
              rwa [hp0, hp1, hp2]
      | insProj2 sK sW mask op i₀ hm ho =>
        dsimp only [pOp] at h1 ⊢
        by_cases h0eq : i₀ = i03
        · subst i₀
          have hp1 : (if ({blk 1} : Finset K) ∈ ℱ then Function.update op i03 .proj2 (blk 1) else .free) =
              (if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free) := by
            simp [Function.update, Ne.symm hi03_ne1]
          have hp2 : (if ({blk 2} : Finset K) ∈ ℱ then Function.update op i03 .proj2 (blk 2) else .free) =
              (if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free) := by
            simp [Function.update, Ne.symm hi03_ne2]
          simp only [Function.update_self, hp1, hp2] at h1 ⊢; rw [ho] at h1
          exact subMask_and_testBit ((checkOpsB_at sK sW _ _).1.1.1.1.1.1.1.1.1.2) h1 (ho7_bit (fun j => mask (blk (wire7Of j))) 0 1 (by decide) hbits1 (by simpa [wire7Of, hblk0] using hm))
        · by_cases h1eq : i₀ = blk 1 ∧ ({blk 1} : Finset K) ∈ ℱ
          · rcases h1eq with ⟨rfl, hf1⟩
            have hp0 : Function.update op (blk 1) .proj2 i03 = op i03 := by simp [Function.update, hi03_ne1]
            have hp2 : (if ({blk 2} : Finset K) ∈ ℱ then Function.update op (blk 1) .proj2 (blk 2) else .free) =
                (if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free) := by
              by_cases hf2 : ({blk 2} : Finset K) ∈ ℱ
              · simp [hf2, Function.update, Ne.symm (hblk12_ne hf1 hf2)]
              · simp [hf2]
            simp only [hf1, ↓reduceIte, Function.update_self, hp0, hp2] at h1 ⊢; rw [ho] at h1
            exact subMask_and_testBit ((checkOpsB_at sK sW _ _).1.1.1.1.1.2) h1 (ho7_bit (fun j => mask (blk (wire7Of j))) 1 2 (by decide) hbits2 (by simpa [wire7Of] using hm))
          · by_cases h2eq : i₀ = blk 2 ∧ ({blk 2} : Finset K) ∈ ℱ
            · rcases h2eq with ⟨rfl, hf2⟩
              have hp0 : Function.update op (blk 2) .proj2 i03 = op i03 := by simp [Function.update, hi03_ne2]
              have hp1 : (if ({blk 1} : Finset K) ∈ ℱ then Function.update op (blk 2) .proj2 (blk 1) else .free) =
                  (if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free) := by
                by_cases hf1 : ({blk 1} : Finset K) ∈ ℱ
                · simp [hf1, Function.update, hblk12_ne hf1 hf2]
                · simp [hf1]
              simp only [hf2, ↓reduceIte, Function.update_self, hp0, hp1] at h1 ⊢; rw [ho] at h1
              exact subMask_and_testBit ((checkOpsB_at sK sW _ _).1.2) h1 (ho7_bit (fun j => mask (blk (wire7Of j))) 2 4 (by decide) hbits4 (by simpa [wire7Of] using hm))
            · have hp0 : Function.update op i₀ .proj2 i03 = op i03 := by simp [Function.update, Ne.symm h0eq]
              have hp1 : (if ({blk 1} : Finset K) ∈ ℱ then Function.update op i₀ .proj2 (blk 1) else .free) =
                  (if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free) := by
                by_cases hf1 : ({blk 1} : Finset K) ∈ ℱ
                · simp [hf1, Function.update, show blk 1 ≠ i₀ from fun h => h1eq ⟨h.symm, hf1⟩]
                · simp [hf1]
              have hp2 : (if ({blk 2} : Finset K) ∈ ℱ then Function.update op i₀ .proj2 (blk 2) else .free) =
                  (if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free) := by
                by_cases hf2 : ({blk 2} : Finset K) ∈ ℱ
                · simp [hf2, Function.update, show blk 2 ≠ i₀ from fun h => h2eq ⟨h.symm, hf2⟩]
                · simp [hf2]
              rwa [hp0, hp1, hp2]
      | remProj2 sK sW mask op i₀ hm ho =>
        dsimp only [pOp] at h1 ⊢
        by_cases h0eq : i₀ = i03
        · subst i₀
          have hp1 : (if ({blk 1} : Finset K) ∈ ℱ then Function.update op i03 .free (blk 1) else .free) =
              (if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free) := by
            simp [Function.update, Ne.symm hi03_ne1]
          have hp2 : (if ({blk 2} : Finset K) ∈ ℱ then Function.update op i03 .free (blk 2) else .free) =
              (if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free) := by
            simp [Function.update, Ne.symm hi03_ne2]
          simp only [Function.update_self, hp1, hp2] at h1 ⊢; rw [ho] at h1
          exact subMask_and_testBit ((checkOpsB_at sK sW _ _).1.1.1.1.1.1.1.1.2) h1 (ho7_bit (fun j => mask (blk (wire7Of j))) 0 1 (by decide) hbits1 (by simpa [wire7Of, hblk0] using hm))
        · by_cases h1eq : i₀ = blk 1 ∧ ({blk 1} : Finset K) ∈ ℱ
          · rcases h1eq with ⟨rfl, hf1⟩
            have hp0 : Function.update op (blk 1) .free i03 = op i03 := by simp [Function.update, hi03_ne1]
            have hp2 : (if ({blk 2} : Finset K) ∈ ℱ then Function.update op (blk 1) .free (blk 2) else .free) =
                (if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free) := by
              by_cases hf2 : ({blk 2} : Finset K) ∈ ℱ
              · simp [hf2, Function.update, Ne.symm (hblk12_ne hf1 hf2)]
              · simp [hf2]
            simp only [hf1, ↓reduceIte, Function.update_self, hp0, hp2] at h1 ⊢; rw [ho] at h1
            exact subMask_and_testBit ((checkOpsB_at sK sW _ _).1.1.1.1.2) h1 (ho7_bit (fun j => mask (blk (wire7Of j))) 1 2 (by decide) hbits2 (by simpa [wire7Of] using hm))
          · by_cases h2eq : i₀ = blk 2 ∧ ({blk 2} : Finset K) ∈ ℱ
            · rcases h2eq with ⟨rfl, hf2⟩
              have hp0 : Function.update op (blk 2) .free i03 = op i03 := by simp [Function.update, hi03_ne2]
              have hp1 : (if ({blk 1} : Finset K) ∈ ℱ then Function.update op (blk 2) .free (blk 1) else .free) =
                  (if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free) := by
                by_cases hf1 : ({blk 1} : Finset K) ∈ ℱ
                · simp [hf1, Function.update, hblk12_ne hf1 hf2]
                · simp [hf1]
              simp only [hf2, ↓reduceIte, Function.update_self, hp0, hp1] at h1 ⊢; rw [ho] at h1
              exact subMask_and_testBit ((checkOpsB_at sK sW _ _).2) h1 (ho7_bit (fun j => mask (blk (wire7Of j))) 2 4 (by decide) hbits4 (by simpa [wire7Of] using hm))
            · have hp0 : Function.update op i₀ .free i03 = op i03 := by simp [Function.update, Ne.symm h0eq]
              have hp1 : (if ({blk 1} : Finset K) ∈ ℱ then Function.update op i₀ .free (blk 1) else .free) =
                  (if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free) := by
                by_cases hf1 : ({blk 1} : Finset K) ∈ ℱ
                · simp [hf1, Function.update, show blk 1 ≠ i₀ from fun h => h1eq ⟨h.symm, hf1⟩]
                · simp [hf1]
              have hp2 : (if ({blk 2} : Finset K) ∈ ℱ then Function.update op i₀ .free (blk 2) else .free) =
                  (if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free) := by
                by_cases hf2 : ({blk 2} : Finset K) ∈ ℱ
                · simp [hf2, Function.update, show blk 2 ≠ i₀ from fun h => h2eq ⟨h.symm, hf2⟩]
                · simp [hf2]
              rwa [hp0, hp1, hp2]
      | swapP1L sK mask op i₀ hi₀ ho =>
        dsimp only [pOp] at h1 ⊢
        rcases hsing_idx i₀ hi₀ with h0eq | rfl | rfl
        · subst i₀; have hp1 : (if ({blk 1} : Finset K) ∈ ℱ then Function.update op i03 .leftFact (blk 1) else .free) =
              (if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free) := by simp [Function.update, Ne.symm hi03_ne1]
          have hp2 : (if ({blk 2} : Finset K) ∈ ℱ then Function.update op i03 .leftFact (blk 2) else .free) =
              (if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free) := by simp [Function.update, Ne.symm hi03_ne2]
          simp only [Function.update_self, hp1, hp2] at h1 ⊢; rw [ho] at h1
          exact subMask_testBit ((checkFactsB_at sK _ _).1.1.1.1.1.1.1.1.1.1.1) h1
        · have hp0 : Function.update op (blk 1) .leftFact i03 = op i03 := by simp [Function.update, hi03_ne1]
          have hp2 : (if ({blk 2} : Finset K) ∈ ℱ then Function.update op (blk 1) .leftFact (blk 2) else .free) =
              (if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free) := by
            by_cases hf2 : ({blk 2} : Finset K) ∈ ℱ
            · simp [hf2, Function.update, Ne.symm (hblk12_ne hi₀ hf2)]
            · simp [hf2]
          simp only [hi₀, ↓reduceIte, Function.update_self, hp0, hp2] at h1 ⊢; rw [ho] at h1
          exact subMask_testBit ((checkFactsB_at sK _ _).1.1.1.1.1.1.1.2) h1
        · have hp0 : Function.update op (blk 2) .leftFact i03 = op i03 := by simp [Function.update, hi03_ne2]
          have hp1 : (if ({blk 1} : Finset K) ∈ ℱ then Function.update op (blk 2) .leftFact (blk 1) else .free) =
              (if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free) := by
            by_cases hf1 : ({blk 1} : Finset K) ∈ ℱ
            · simp [hf1, Function.update, hblk12_ne hf1 hi₀]
            · simp [hf1]
          simp only [hi₀, ↓reduceIte, Function.update_self, hp0, hp1] at h1 ⊢; rw [ho] at h1
          exact subMask_testBit ((checkFactsB_at sK _ _).1.1.1.2) h1
      | swapLP1 sK mask op i₀ hi₀ ho =>
        dsimp only [pOp] at h1 ⊢
        rcases hsing_idx i₀ hi₀ with h0eq | rfl | rfl
        · subst i₀; have hp1 : (if ({blk 1} : Finset K) ∈ ℱ then Function.update op i03 .proj1 (blk 1) else .free) =
              (if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free) := by simp [Function.update, Ne.symm hi03_ne1]
          have hp2 : (if ({blk 2} : Finset K) ∈ ℱ then Function.update op i03 .proj1 (blk 2) else .free) =
              (if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free) := by simp [Function.update, Ne.symm hi03_ne2]
          simp only [Function.update_self, hp1, hp2] at h1 ⊢; rw [ho] at h1
          exact subMask_testBit ((checkFactsB_at sK _ _).1.1.1.1.1.1.1.1.1.1.2) h1
        · have hp0 : Function.update op (blk 1) .proj1 i03 = op i03 := by simp [Function.update, hi03_ne1]
          have hp2 : (if ({blk 2} : Finset K) ∈ ℱ then Function.update op (blk 1) .proj1 (blk 2) else .free) =
              (if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free) := by
            by_cases hf2 : ({blk 2} : Finset K) ∈ ℱ
            · simp [hf2, Function.update, Ne.symm (hblk12_ne hi₀ hf2)]
            · simp [hf2]
          simp only [hi₀, ↓reduceIte, Function.update_self, hp0, hp2] at h1 ⊢; rw [ho] at h1
          exact subMask_testBit ((checkFactsB_at sK _ _).1.1.1.1.1.1.2) h1
        · have hp0 : Function.update op (blk 2) .proj1 i03 = op i03 := by simp [Function.update, hi03_ne2]
          have hp1 : (if ({blk 1} : Finset K) ∈ ℱ then Function.update op (blk 2) .proj1 (blk 1) else .free) =
              (if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free) := by
            by_cases hf1 : ({blk 1} : Finset K) ∈ ℱ
            · simp [hf1, Function.update, hblk12_ne hf1 hi₀]
            · simp [hf1]
          simp only [hi₀, ↓reduceIte, Function.update_self, hp0, hp1] at h1 ⊢; rw [ho] at h1
          exact subMask_testBit ((checkFactsB_at sK _ _).1.1.2) h1
      | swapQ2R sK mask op i₀ hi₀ ho =>
        dsimp only [pOp] at h1 ⊢
        rcases hsing_idx i₀ hi₀ with h0eq | rfl | rfl
        · subst i₀; have hp1 : (if ({blk 1} : Finset K) ∈ ℱ then Function.update op i03 .rightFact (blk 1) else .free) =
              (if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free) := by simp [Function.update, Ne.symm hi03_ne1]
          have hp2 : (if ({blk 2} : Finset K) ∈ ℱ then Function.update op i03 .rightFact (blk 2) else .free) =
              (if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free) := by simp [Function.update, Ne.symm hi03_ne2]
          simp only [Function.update_self, hp1, hp2] at h1 ⊢; rw [ho] at h1
          exact subMask_testBit ((checkFactsB_at sK _ _).1.1.1.1.1.1.1.1.1.2) h1
        · have hp0 : Function.update op (blk 1) .rightFact i03 = op i03 := by simp [Function.update, hi03_ne1]
          have hp2 : (if ({blk 2} : Finset K) ∈ ℱ then Function.update op (blk 1) .rightFact (blk 2) else .free) =
              (if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free) := by
            by_cases hf2 : ({blk 2} : Finset K) ∈ ℱ
            · simp [hf2, Function.update, Ne.symm (hblk12_ne hi₀ hf2)]
            · simp [hf2]
          simp only [hi₀, ↓reduceIte, Function.update_self, hp0, hp2] at h1 ⊢; rw [ho] at h1
          exact subMask_testBit ((checkFactsB_at sK _ _).1.1.1.1.1.2) h1
        · have hp0 : Function.update op (blk 2) .rightFact i03 = op i03 := by simp [Function.update, hi03_ne2]
          have hp1 : (if ({blk 1} : Finset K) ∈ ℱ then Function.update op (blk 2) .rightFact (blk 1) else .free) =
              (if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free) := by
            by_cases hf1 : ({blk 1} : Finset K) ∈ ℱ
            · simp [hf1, Function.update, hblk12_ne hf1 hi₀]
            · simp [hf1]
          simp only [hi₀, ↓reduceIte, Function.update_self, hp0, hp1] at h1 ⊢; rw [ho] at h1
          exact subMask_testBit ((checkFactsB_at sK _ _).1.2) h1
      | swapRQ2 sK mask op i₀ hi₀ ho =>
        dsimp only [pOp] at h1 ⊢
        rcases hsing_idx i₀ hi₀ with h0eq | rfl | rfl
        · subst i₀; have hp1 : (if ({blk 1} : Finset K) ∈ ℱ then Function.update op i03 .proj2 (blk 1) else .free) =
              (if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free) := by simp [Function.update, Ne.symm hi03_ne1]
          have hp2 : (if ({blk 2} : Finset K) ∈ ℱ then Function.update op i03 .proj2 (blk 2) else .free) =
              (if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free) := by simp [Function.update, Ne.symm hi03_ne2]
          simp only [Function.update_self, hp1, hp2] at h1 ⊢; rw [ho] at h1
          exact subMask_testBit ((checkFactsB_at sK _ _).1.1.1.1.1.1.1.1.2) h1
        · have hp0 : Function.update op (blk 1) .proj2 i03 = op i03 := by simp [Function.update, hi03_ne1]
          have hp2 : (if ({blk 2} : Finset K) ∈ ℱ then Function.update op (blk 1) .proj2 (blk 2) else .free) =
              (if ({blk 2} : Finset K) ∈ ℱ then op (blk 2) else .free) := by
            by_cases hf2 : ({blk 2} : Finset K) ∈ ℱ
            · simp [hf2, Function.update, Ne.symm (hblk12_ne hi₀ hf2)]
            · simp [hf2]
          simp only [hi₀, ↓reduceIte, Function.update_self, hp0, hp2] at h1 ⊢; rw [ho] at h1
          exact subMask_testBit ((checkFactsB_at sK _ _).1.1.1.1.2) h1
        · have hp0 : Function.update op (blk 2) .proj2 i03 = op i03 := by simp [Function.update, hi03_ne2]
          have hp1 : (if ({blk 1} : Finset K) ∈ ℱ then Function.update op (blk 2) .proj2 (blk 1) else .free) =
              (if ({blk 1} : Finset K) ∈ ℱ then op (blk 1) else .free) := by
            by_cases hf1 : ({blk 1} : Finset K) ∈ ℱ
            · simp [hf1, Function.update, hblk12_ne hf1 hi₀]
            · simp [hf1]
          simp only [hi₀, ↓reduceIte, Function.update_self, hp0, hp1] at h1 ⊢; rw [ho] at h1
          exact subMask_testBit ((checkFactsB_at sK _ _).2) h1
  intro hp
  have hst : (reachB8_mask false false .free .free .free).testBit (mask7ToNat (fun _ => false)) = true := by decide
  have hgoal := hpres hp (by simpa [pOp] using hst)
  have hbad : (reachB8_mask true true .free .free .free).testBit (mask7ToNat (fun _ => true)) = false := by decide
  have hgoal' : (reachB8_mask true true .free .free .free).testBit (mask7ToNat (fun _ => true)) = true := by
    simpa [pOp] using hgoal
  rw [hbad] at hgoal'; exact Bool.false_ne_true hgoal'

/-- **MASTER STATIC OBSTRUCTION ON `F8_L9` (`not_blockOpSwap_F8_L9_general`):**
For ANY finite type `K`, ANY pairwise-disjoint `Bblock : K → Finset (Fin 8)`, and ANY
`ℱ : Finset (Finset K)` whose block-unions all lie in `F8_L9`, static `BlockOpSwapStep ℱ`
can NEVER reach `goal` from `start`! -/
theorem not_blockOpSwap_F8_L9_general {K : Type} [Fintype K] [DecidableEq K]
    (Bblock : K → Finset (Fin 8))
    (hdisj : ∀ i j : K, i ≠ j → Disjoint (Bblock i) (Bblock j))
    (ℱ : Finset (Finset K))
    (hℱ : ∀ S ∈ ℱ, S.biUnion Bblock ∈ F8_L9) :
    ¬ Relation.ReflTransGen (BlockOpSwapStep ℱ)
      ⟨false, false, fun _ => false, fun _ => .free⟩
      ⟨true, true, fun _ => true, fun _ => .free⟩ := by
  by_cases hcov : ∃ u : Fin 8, u ∉ Finset.univ.biUnion Bblock
  · -- Case 1: some wire `u : Fin 8` is missing -> `w8Mod3` kills ALL `S ∈ ℱ` in one shot!
    rcases hcov with ⟨u, hu⟩
    refine not_blockOpSwap_of_zmod_weight 3 (by omega) (fun i => ∑ j ∈ Bblock i, w8Mod3 j) ?_
    intro S hS
    rw [← Finset.sum_biUnion (fun i _ j _ hij => hdisj i j hij)]
    have hne : S.biUnion Bblock ≠ Finset.univ := fun heq =>
      hu (Finset.biUnion_subset_biUnion_of_subset_left Bblock (Finset.subset_univ S) (heq ▸ Finset.mem_univ u))
    exact w8Mod3_proper (S.biUnion Bblock) (hℱ S hS) hne
  · push Not at hcov
    have hex : ∀ j : Fin 8, ∃ i : K, j ∈ Bblock i := fun j => by
      rcases Finset.mem_biUnion.mp (hcov j) with ⟨i, _, hi⟩; exact ⟨i, hi⟩
    let blk : Fin 8 → K := fun j => Classical.choose (hex j)
    have hblk_mem : ∀ j : Fin 8, j ∈ Bblock (blk j) := fun j => Classical.choose_spec (hex j)
    have hblk_uniq : ∀ (j : Fin 8) (i : K), j ∈ Bblock i → i = blk j := fun j i hi => by
      by_contra hne; exact Finset.disjoint_left.mp (hdisj i (blk j) hne) hi (hblk_mem j)
    have hmem_biUnion : ∀ (S : Finset K) (j : Fin 8), j ∈ S.biUnion Bblock ↔ blk j ∈ S := fun S j => by
      constructor
      · intro h; rcases Finset.mem_biUnion.mp h with ⟨i, hiS, hji⟩; rwa [← hblk_uniq j i hji]
      · intro h; exact Finset.mem_biUnion.mpr ⟨blk j, h, hblk_mem j⟩
    -- Check if `univ` itself is a single block `Bblock i`:
    by_cases huniv : ∃ i : K, ({i} : Finset K) ∈ ℱ ∧ Bblock i = Finset.univ
    · rcases huniv with ⟨i0, _, hi0⟩
      refine not_blockOpSwap_of_zmod_weight 2 (by omega) (fun i => if i = i0 then 1 else 0) ?_
      intro S hS
      have hne : (S.biUnion Bblock).Nonempty := by
        have hm := hℱ S hS
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; rw [he] at hm; exact absurd hm (by decide)
      rcases hne with ⟨j, hj⟩
      have hi0S : i0 ∈ S := by
        have hbi : blk j = i0 := (hblk_uniq j i0 (hi0 ▸ Finset.mem_univ j)).symm
        exact hbi ▸ (hmem_biUnion S j).mp hj
      simp [hi0S]
    · -- Check if any of the 7 killer sets is a singleton block `Bblock i`:
      by_cases hkill : ∃ (idx : Fin 7) (i : K), ({i} : Finset K) ∈ ℱ ∧ Bblock i = killerSet7 idx
      · rcases hkill with ⟨idx, i0, _, hi0⟩
        let w : K → ℤ := fun i => ∑ j ∈ Bblock i, wInt7 idx j
        have htot : (∑ i : K, w i) = 2 := by
          dsimp only [w]
          rw [← Finset.sum_biUnion (fun i _ j _ hij => hdisj i j hij)]
          have hu : Finset.univ.biUnion Bblock = Finset.univ := Finset.eq_univ_iff_forall.mpr hcov
          rw [hu]; exact wInt7_tot idx
        refine not_blockOpSwap_of_int_weight_two w htot ?_
        intro S hS
        by_cases hSu : S.biUnion Bblock = Finset.univ
        · right; constructor
          · intro i hwi
            have hne : (Bblock i).Nonempty := by
              by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
              exact hwi (by simp [w, he])
            rcases hne with ⟨j, hj⟩
            have hjS : j ∈ S.biUnion Bblock := hSu ▸ Finset.mem_univ j
            exact (hblk_uniq j i hj).symm ▸ (hmem_biUnion S j).mp hjS
          · intro i hiF
            have hm := hℱ {i} hiF
            rw [Finset.singleton_biUnion] at hm
            have hne : (Bblock i).Nonempty := by
              by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
              rw [he] at hm; exact absurd hm (by decide)
            rcases hne with ⟨j, hj⟩
            have hjS : j ∈ S.biUnion Bblock := hSu ▸ Finset.mem_univ j
            exact (hblk_uniq j i hj).symm ▸ (hmem_biUnion S j).mp hjS
        · left
          dsimp only [w]
          rw [← Finset.sum_biUnion (fun i _ j _ hij => hdisj i j hij)]
          refine wInt7_proper idx (S.biUnion Bblock) (hℱ S hS) hSu ?_
          intro u hu v hv
          have hbu : blk u = i0 := (hblk_uniq u i0 (hi0 ▸ hu)).symm
          have hbv : blk v = i0 := (hblk_uniq v i0 (hi0 ▸ hv)).symm
          rw [hmem_biUnion, hmem_biUnion, hbu, hbv]
      · -- Only possible singleton blocks are `{1}, {2}, {0, 3}, {3, 7}`!
        have hsing4 : ∀ i : K, ({i} : Finset K) ∈ ℱ →
            Bblock i = {1} ∨ Bblock i = {2} ∨ Bblock i = {0, 3} ∨ Bblock i = {3, 7} := by
          intro i hi
          have hm := hℱ {i} hi
          rw [Finset.singleton_biUnion] at hm
          simp only [F8_L9, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h | h | h | h | h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact absurd ⟨0, i, hi, h⟩ hkill
          · exact absurd ⟨1, i, hi, h⟩ hkill
          · exact absurd ⟨2, i, hi, h⟩ hkill
          · exact Or.inr (Or.inr (Or.inr h))
          · exact absurd ⟨3, i, hi, h⟩ hkill
          · exact absurd ⟨4, i, hi, h⟩ hkill
          · exact absurd ⟨5, i, hi, h⟩ hkill
          · exact absurd ⟨6, i, hi, h⟩ hkill
          · exact absurd ⟨i, hi, h⟩ huniv
        by_cases h03 : ∃ i0 : K, ({i0} : Finset K) ∈ ℱ ∧ Bblock i0 = {0, 3}
        · rcases h03 with ⟨i0, hi0F, hi0eq⟩
          refine not_blockOpSwap_F8_L9_caseB Bblock hdisj hcov ℱ hℱ i0 hi0F hi0eq ?_
          intro i hi
          rcases hsing4 i hi with h1 | h2 | h3 | h4
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
          · exact Or.inl h3
          · exfalso
            have h3i0 : (3 : Fin 8) ∈ Bblock i0 := by rw [hi0eq]; simp
            have h3i : (3 : Fin 8) ∈ Bblock i := by rw [h4]; simp
            have heq : i = i0 := (hblk_uniq 3 i h3i).trans (hblk_uniq 3 i0 h3i0).symm
            rw [heq, hi0eq] at h4; exact absurd h4 (by decide)
        · by_cases h37 : ∃ i0 : K, ({i0} : Finset K) ∈ ℱ ∧ Bblock i0 = {3, 7}
          · rcases h37 with ⟨i0, hi0F, hi0eq⟩
            -- Reduce `{3, 7}` to `{0, 3}` in 5 lines via `swap07` symmetry!
            let B' : K → Finset (Fin 8) := fun i => (Bblock i).image swap07
            have hdisj' : ∀ i j : K, i ≠ j → Disjoint (B' i) (B' j) := fun i j hij =>
              Finset.disjoint_left.mpr fun x hxi hxj => by
                rcases Finset.mem_image.mp hxi with ⟨a, ha, rfl⟩
                rcases Finset.mem_image.mp hxj with ⟨b, hb, hab⟩
                exact Finset.disjoint_left.mp (hdisj i j hij) ha (swap07_inj hab ▸ hb)
            have hcov' : ∀ j : Fin 8, j ∈ Finset.univ.biUnion B' := fun j => by
              rcases Finset.mem_biUnion.mp (hcov (swap07 j)) with ⟨i, hi, hji⟩
              exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨swap07 j, hji, swap07_invol j⟩⟩
            have hℱ' : ∀ S ∈ ℱ, S.biUnion B' ∈ F8_L9 := fun S hS => by
              have heq : S.biUnion B' = (S.biUnion Bblock).image swap07 := by
                ext x; simp only [B', Finset.mem_biUnion, Finset.mem_image]
                constructor
                · rintro ⟨i, hi, y, hy, rfl⟩; exact ⟨y, ⟨i, hi, hy⟩, rfl⟩
                · rintro ⟨y, ⟨i, hi, hy⟩, rfl⟩; exact ⟨i, hi, y, hy, rfl⟩
              rw [heq]; exact F8_L9_swap07 (hℱ S hS)
            have hi0eq' : B' i0 = {0, 3} := by dsimp only [B']; rw [hi0eq]; decide
            refine not_blockOpSwap_F8_L9_caseB B' hdisj' hcov' ℱ hℱ' i0 hi0F hi0eq' ?_
            intro i hi
            rcases hsing4 i hi with h1 | h2 | h3 | h4
            · exact Or.inr (Or.inl (by dsimp only [B']; rw [h1]; decide))
            · exact Or.inr (Or.inr (by dsimp only [B']; rw [h2]; decide))
            · exact absurd ⟨i, hi, h3⟩ h03
            · exact Or.inl (by dsimp only [B']; rw [h4]; decide)
          · refine not_blockOpSwap_F8_L9_caseA Bblock hdisj hcov ℱ hℱ ?_
            intro i hi
            rcases hsing4 i hi with h1 | h2 | h3 | h4
            · exact Or.inl h1
            · exact Or.inr h2
            · exact absurd ⟨i, hi, h3⟩ h03
            · exact absurd ⟨i, hi, h4⟩ h37

/-- Any `BlockOpSwapStep ℱ` path from `start` to `goal` has at least one premise not containing `i₀`
(1-line proof via `not_blockOpSwap_of_zmod_weight 2`!). -/
private lemma not_all_mem_of_blockOpSwapPath {K : Type} [Fintype K] [DecidableEq K]
    {ℱ : Finset (Finset K)}
    (hpath : Relation.ReflTransGen (BlockOpSwapStep ℱ)
      ⟨false, false, fun _ => false, fun _ => .free⟩
      ⟨true, true, fun _ => true, fun _ => .free⟩)
    (i₀ : K) : ¬ (∀ S ∈ ℱ, i₀ ∈ S) := by
  intro hall
  exact not_blockOpSwap_of_zmod_weight 2 (by omega) (fun i => if i = i₀ then 1 else 0)
    (fun S hS => by simp [hall S hS]) hpath

/-- Any `BlockOpSwapStep ℱ` path from `start` to `goal` implies `ℱ` is nonempty! -/
private lemma blockOpSwap_has_premise {K : Type} [Fintype K] [DecidableEq K]
    {ℱ : Finset (Finset K)}
    (hpath : Relation.ReflTransGen (BlockOpSwapStep ℱ)
      ⟨false, false, fun _ => false, fun _ => .free⟩
      ⟨true, true, fun _ => true, fun _ => .free⟩) :
    ∃ S ∈ ℱ, True := by
  by_contra h
  push Not at h
  exact not_blockOpSwap_of_zmod_weight 2 (by omega) (fun _ => 0)
    (fun S hS => False.elim (h S hS)) hpath

end StaticObstruction


/-! ### Part 4B: 3-Clause `Inv9` & Formal 9th Strict Separation (`TNGenInvL8 ⊊ TNGenInvL9`) -/

section Level9Separation

/-- **3-Clause Inductive Invariant `Inv9` for `TNGenInvL8Derivable (diamondGraph 8) (diamondPremises 8 F8_L9)`:**
1. `X ∩ P = ∅`; OR
2. `vA 8 ∉ X ∩ P`, `vE 8 ∉ X ∩ P`, and `vA 8 ∈ (diamondGraph 8).ancIn P (X ∩ P)`; OR
3. `X ∩ P = {vE 8}`, `vA 8 ∉ P`, and `Bset8 P ∈ F8_L9`. -/
def Inv9 (X P : Finset (Fin 10)) : Prop :=
  (X ∩ P = ∅) ∨
  (vA 8 ∉ X ∩ P ∧ vE 8 ∉ X ∩ P ∧ vA 8 ∈ (diamondGraph 8).ancIn P (X ∩ P)) ∨
  (X ∩ P = {vE 8} ∧ vA 8 ∉ P ∧ Bset8 P ∈ F8_L9)

private lemma d8_dir_iff9 (u v : Fin 10) :
    (diamondGraph 8).dir u v ↔
      (u = vA 8 ∧ ∃ i : Fin 8, v = vB i) ∨ ((∃ i : Fin 8, u = vB i) ∧ v = vE 8) := by
  fin_cases u <;> fin_cases v <;> decide

private lemma vA8_not_mem_of_Inv9 {X P : Finset (Fin 10)} (h : Inv9 X P) : vA 8 ∉ X ∩ P := by
  rcases h with h1 | ⟨hA, _, _⟩ | ⟨h3, _, _⟩
  · rw [h1]; simp
  · exact hA
  · rw [h3]; decide

private lemma d8_ancIn_vE_of_notA9 {P : Finset (Fin 10)} (hE : vE 8 ∈ P) (hnotA : vA 8 ∉ P) :
    (diamondGraph 8).ancIn P {vE 8} = P := by
  ext v; constructor
  · exact fun hv => (diamondGraph 8).ancIn_subset P {vE 8} hv
  · intro hvP
    rw [(diamondGraph 8).mem_ancIn_iff]
    refine ⟨vE 8, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, hE⟩, hvP, ?_⟩
    by_cases hvE : v = vE 8
    · subst hvE; exact Relation.ReflTransGen.refl
    · have hvA : v ≠ vA 8 := fun h => hnotA (h ▸ hvP)
      have hdir : (diamondGraph 8).dir v (vE 8) := by
        fin_cases v <;> first | exact absurd rfl hvA | exact absurd rfl hvE | decide
      exact Relation.ReflTransGen.single ⟨hvP, hE, hdir⟩

private lemma d8_Bset8_nonempty_of_F8_L9 {P : Finset (Fin 10)} (h : Bset8 P ∈ F8_L9) :
    ∃ i : Fin 8, vB i ∈ P := by
  have hne : (Bset8 P).Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
    rw [he] at h; exact absurd h (by decide)
  obtain ⟨i, hi⟩ := hne
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

private lemma d8_vA_mem_ancIn_of_vB9 {P X : Finset (Fin 10)} {i : Fin 8}
    (hA : vA 8 ∈ P) (hB : vB i ∈ X ∩ P) : vA 8 ∈ (diamondGraph 8).ancIn P (X ∩ P) := by
  rw [(diamondGraph 8).mem_ancIn_iff]
  refine ⟨vB i, Finset.mem_inter.mpr ⟨hB, (Finset.mem_inter.mp hB).2⟩, hA, ?_⟩
  refine Relation.ReflTransGen.single ⟨hA, (Finset.mem_inter.mp hB).2, ?_⟩
  exact (d8_dir_iff9 (vA 8) (vB i)).mpr (Or.inl ⟨rfl, i, rfl⟩)

private lemma d8_vA_mem_P_of_ancIn9 {P X : Finset (Fin 10)}
    (h : vA 8 ∈ (diamondGraph 8).ancIn P X) : vA 8 ∈ P :=
  (diamondGraph 8).ancIn_subset P X h

private lemma d8_mem_of_ne_AE9 {v : Fin 10} (hA : v ≠ vA 8) (hE : v ≠ vE 8) :
    ∃ i : Fin 8, v = vB i := by
  fin_cases v <;>
    (first | exact absurd rfl hA | exact absurd rfl hE |
      exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩ |
      exact ⟨4, by decide⟩ | exact ⟨5, by decide⟩ | exact ⟨6, by decide⟩ | exact ⟨7, by decide⟩)

private lemma exists_mem_of_flipPath9 {ι : Type} [DecidableEq ι] {𝒥 : Finset (Finset ι)}
    (hr : Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true)) (i₀ : ι) :
    ∃ J ∈ 𝒥, i₀ ∈ J := by
  by_contra hno
  push Not at hno
  have hconst : ∀ st₁ st₂, Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) st₁ st₂ → st₁ i₀ = st₂ i₀ := by
    intro st₁ st₂ hp
    induction hp with
    | refl => rfl
    | @tail b c _ hstep ih =>
      rcases hstep with ⟨J, fl, hJ, _, rfl⟩
      exact ih.trans (by simp [flipOn, hno J hJ])
  exact Bool.false_ne_true (hconst _ _ hr)

private lemma F8_L9_inc_exc {A B : Finset (Fin 8)} (hA : A ∈ F8_L9) (hB : B ∈ F8_L9)
    (hI : A ∩ B ∈ F8_L9) : A ∪ B ∈ F8_L9 := by
  simp only [F8_L9, Finset.mem_insert, Finset.mem_singleton] at hA hB
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | decide | exact absurd hI (by decide)

/-! #### 4-Weight Pure-Algebraic `hg`-Closure Certificate for `F8_L9` -/

private def w8HgNat (j : Fin 8) : Nat :=
  match j.val with | 1 | 2 => 1 | _ => 2

private def wHg3aNat (j : Fin 8) : Nat :=
  match j.val with | 1 | 2 | 3 | 4 | 6 => 1 | _ => 0

private def wHg3bNat (j : Fin 8) : Nat :=
  match j.val with | 1 | 2 | 3 | 5 => 1 | _ => 0

private def wHg2aNat (j : Fin 8) : Nat :=
  match j.val with | 1 | 2 | 3 | 4 | 6 => 1 | _ => 0

private def wHg3a (j : Fin 8) : ZMod 3 := (wHg3aNat j : ZMod 3)
private def wHg3b (j : Fin 8) : ZMod 3 := (wHg3bNat j : ZMod 3)
private def wHg2a (j : Fin 8) : ZMod 2 := (wHg2aNat j : ZMod 2)

private lemma w8Mod3_eq_cast (j : Fin 8) : w8Mod3 j = (w8HgNat j : ZMod 3) := by
  fin_cases j <;> decide

private def f8L9_masks : List Nat :=
  [2, 4, 9, 40, 48, 96, 136, 217, 233, 251, 253, 255]

private def ofNat8 (n : Nat) : Finset (Fin 8) :=
  Finset.univ.filter (fun j => n.testBit j.val)

private lemma ofNat8_finset8ToNat (B : Finset (Fin 8)) : ofNat8 (finset8ToNat B) = B := by
  ext j
  simp only [ofNat8, finset8ToNat, Finset.mem_filter, Finset.mem_univ, true_and, mask8ToNat_testBit]
  simp

private lemma mem_F8_L9_of_mask {B : Finset (Fin 8)} (h : finset8ToNat B ∈ f8L9_masks) :
    B ∈ F8_L9 := by
  have hB : B = ofNat8 (finset8ToNat B) := (ofNat8_finset8ToNat B).symm
  rw [hB]
  simp only [f8L9_masks, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

private lemma finset8ToNat_mem_masks {T : Finset (Fin 8)} (hT : T ∈ F8_L9) :
    finset8ToNat T ∈ f8L9_masks := by
  simp only [F8_L9, Finset.mem_insert, Finset.mem_singleton] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma mask_sub_of_subset {T B : Finset (Fin 8)} (h : T ⊆ B) :
    (finset8ToNat T &&& finset8ToNat B) = finset8ToNat T := by
  apply Nat.eq_of_testBit_eq; intro n
  rw [Nat.testBit_and]
  by_cases hn : n < 8
  · let j : Fin 8 := ⟨n, hn⟩
    have hj : n = j.val := rfl
    rw [hj, finset8ToNat, finset8ToNat, mask8ToNat_testBit, mask8ToNat_testBit]
    by_cases hT : j ∈ T
    · simp [hT, h hT]
    · simp [hT]
  · rw [finset8ToNat, mask8ToNat_testBit_of_ge _ (by omega)]; simp

private def wSumMask (w : Fin 8 → Nat) (m : Nat) : Nat :=
  (if m.testBit 0 then w 0 else 0) + (if m.testBit 1 then w 1 else 0) +
  (if m.testBit 2 then w 2 else 0) + (if m.testBit 3 then w 3 else 0) +
  (if m.testBit 4 then w 4 else 0) + (if m.testBit 5 then w 5 else 0) +
  (if m.testBit 6 then w 6 else 0) + (if m.testBit 7 then w 7 else 0)

private lemma natCast_ite_zero {d : Nat} (p : Prop) [Decidable p] (a : Nat) :
    ((if p then a else 0 : Nat) : ZMod d) = if p then (a : ZMod d) else 0 := by
  split_ifs <;> simp

private lemma wSumMask_zmod {d : Nat} (w : Fin 8 → Nat) (B : Finset (Fin 8)) :
    ((wSumMask w (finset8ToNat B) : Nat) : ZMod d) = ∑ j ∈ B, ((w j : Nat) : ZMod d) := by
  have hsum : ∑ j ∈ B, ((w j : Nat) : ZMod d) =
      ∑ j : Fin 8, if j ∈ B then ((w j : Nat) : ZMod d) else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have h0 : (finset8ToNat B).testBit 0 = decide ((0 : Fin 8) ∈ B) := mask8ToNat_testBit _ 0
  have h1 : (finset8ToNat B).testBit 1 = decide ((1 : Fin 8) ∈ B) := mask8ToNat_testBit _ 1
  have h2 : (finset8ToNat B).testBit 2 = decide ((2 : Fin 8) ∈ B) := mask8ToNat_testBit _ 2
  have h3 : (finset8ToNat B).testBit 3 = decide ((3 : Fin 8) ∈ B) := mask8ToNat_testBit _ 3
  have h4 : (finset8ToNat B).testBit 4 = decide ((4 : Fin 8) ∈ B) := mask8ToNat_testBit _ 4
  have h5 : (finset8ToNat B).testBit 5 = decide ((5 : Fin 8) ∈ B) := mask8ToNat_testBit _ 5
  have h6 : (finset8ToNat B).testBit 6 = decide ((6 : Fin 8) ∈ B) := mask8ToNat_testBit _ 6
  have h7 : (finset8ToNat B).testBit 7 = decide ((7 : Fin 8) ∈ B) := mask8ToNat_testBit _ 7
  rw [hsum, Fin.sum_univ_eight]
  simp only [wSumMask, Nat.cast_add, h0, h1, h2, h3, h4, h5, h6, h7, decide_eq_true_eq,
    natCast_ite_zero]

private lemma zmod_eq_one_of_mod_eq_one {d : Nat} [NeZero d] {n : Nat} (h : n % d = 1) :
    (n : ZMod d) = 1 := by
  have h1 : (n : ZMod d) = ((n % d : Nat) : ZMod d) := (ZMod.natCast_mod n d).symm
  rw [h1, h]; simp

private lemma zmod_ne_one_of_mod_ne_one {d : Nat} [NeZero d] (hd : 1 < d) {n : Nat} (h : n % d ≠ 1) :
    (n : ZMod d) ≠ 1 := by
  haveI : Fact (1 < d) := ⟨hd⟩
  intro heq
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast, ZMod.val_one] at hval
  exact h hval

private def hgCertOk (m : Nat) : Bool :=
  (f8L9_masks.any (fun tm => tm == m)) ||
  (f8L9_masks.all (fun tm => ((tm &&& m) != tm) || (wSumMask w8HgNat tm % 3 == 1)) && (wSumMask w8HgNat m % 3 != 1)) ||
  (f8L9_masks.all (fun tm => ((tm &&& m) != tm) || (wSumMask wHg3aNat tm % 3 == 1)) && (wSumMask wHg3aNat m % 3 != 1)) ||
  (f8L9_masks.all (fun tm => ((tm &&& m) != tm) || (wSumMask wHg3bNat tm % 3 == 1)) && (wSumMask wHg3bNat m % 3 != 1)) ||
  (f8L9_masks.all (fun tm => ((tm &&& m) != tm) || (wSumMask wHg2aNat tm % 2 == 1)) && (wSumMask wHg2aNat m % 2 != 1))

private lemma hgCertOk_lo : ∀ m : Fin 128, hgCertOk m.val = true := by decide
private lemma hgCertOk_hi : ∀ m : Fin 128, hgCertOk (m.val + 128) = true := by decide

private lemma hgCertOk_all (B : Finset (Fin 8)) : hgCertOk (finset8ToNat B) = true := by
  have hlt : finset8ToNat B < 256 := mask8ToNat_lt _
  by_cases h : finset8ToNat B < 128
  · exact hgCertOk_lo ⟨finset8ToNat B, h⟩
  · have h2 : finset8ToNat B - 128 < 128 := by omega
    have h3 : (finset8ToNat B - 128) + 128 = finset8ToNat B := by omega
    simpa [h3] using hgCertOk_hi ⟨finset8ToNat B - 128, h2⟩

/-- Universal `ZMod d` obstruction for `FlipStep`: if every `iE`-containing premise has weight `1`
and every `iE`-free premise has empty `Bset8`, then the full union `Bset8 P` MUST have weight `1`! -/
private lemma hg_zmod_must_eq_one {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : ι → Finset (Fin 10)} (hBP : BlockPartition (diamondGraph 8) S)
    {𝒥 : Finset (Finset ι)} {iE : ι}
    {d : ℕ} (w : Fin 8 → ZMod d)
    (hJE : ∀ J ∈ 𝒥, iE ∈ J → (∑ b ∈ Bset8 (J.biUnion S), w b) = 1)
    (hJnE : ∀ J ∈ 𝒥, iE ∉ J → Bset8 (J.biUnion S) = ∅)
    (hr : Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true)) :
    (∑ b ∈ Bset8 (Finset.univ.biUnion S), w b) = 1 := by
  set P := Finset.univ.biUnion S
  have hblk_ex : ∀ b : Fin 8, b ∈ Bset8 P → ∃ i : ι, vB b ∈ S i := fun b hb => by
    rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hb).2 with ⟨i, _, hi⟩; exact ⟨i, hi⟩
  let blk : Fin 8 → ι := fun b => if h : b ∈ Bset8 P then Classical.choose (hblk_ex b h) else iE
  have hblk_mem : ∀ b (hb : b ∈ Bset8 P), vB b ∈ S (blk b) := fun b hb => by
    simp only [blk, hb, ↓reduceDIte]; exact Classical.choose_spec (hblk_ex b hb)
  have hblk_iff : ∀ (J : Finset ι) (b : Fin 8), b ∈ Bset8 P → (blk b ∈ J ↔ b ∈ Bset8 (J.biUnion S)) := fun J b hb => by
    simp only [Bset8, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hJ; exact ⟨blk b, hJ, hblk_mem b hb⟩
    · rintro ⟨j, hjJ, hbj⟩
      have heq : blk b = j := by
        by_contra hne; exact Finset.disjoint_left.mp (hBP.1 (blk b) j hne) (hblk_mem b hb) hbj
      exact heq ▸ hjJ
  let Φ : (ι → Bool) → ZMod d := fun st =>
    (∑ b ∈ Bset8 P, if st (blk b) then w b else 0) - (if st iE then 1 else 0)
  have hstep : ∀ st₁ st₂, FlipStep (· ∈ 𝒥) st₁ st₂ → Φ st₁ = Φ st₂ := by
    rintro st₁ st₂ ⟨J, fl, hJ, hmatch, rfl⟩
    by_cases hiE : iE ∈ J
    · have hsub : Bset8 (J.biUnion S) ⊆ Bset8 P := fun b hb =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ b,
          Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J) (Finset.mem_filter.mp hb).2⟩
      have hdiff : (∑ b ∈ Bset8 P, if flipOn st₁ J (blk b) then w b else 0) -
          (∑ b ∈ Bset8 P, if st₁ (blk b) then w b else 0) =
          if fl then -(∑ b ∈ Bset8 (J.biUnion S), w b) else (∑ b ∈ Bset8 (J.biUnion S), w b) := by
        rw [← Finset.sum_sub_distrib]
        have h1 : (∑ b ∈ Bset8 P, ((if flipOn st₁ J (blk b) then w b else 0) - (if st₁ (blk b) then w b else 0))) =
            ∑ b ∈ Bset8 (J.biUnion S), ((if !fl then w b else 0) - (if fl then w b else 0)) := by
          rw [← Finset.sum_subset hsub]
          · apply Finset.sum_congr rfl; intro b hb
            have hbi : blk b ∈ J := (hblk_iff J b (hsub hb)).mpr hb
            simp [flipOn, hbi, hmatch (blk b) hbi]
          · intro b hb hnot
            have hbi : blk b ∉ J := fun h => hnot ((hblk_iff J b hb).mp h)
            simp [flipOn, hbi]
        rw [h1]; cases fl <;> simp [Finset.sum_neg_distrib]
      rw [hJE J hJ hiE] at hdiff
      have hsum : (∑ b ∈ Bset8 P, if flipOn st₁ J (blk b) then w b else 0) =
          (∑ b ∈ Bset8 P, if st₁ (blk b) then w b else 0) + (if fl then -(1 : ZMod d) else 1) := by
        have h' := eq_add_of_sub_eq hdiff; rw [add_comm] at h'; exact h'
      dsimp only [Φ]
      rw [hsum, show flipOn st₁ J iE = !fl by simp [flipOn, hiE, hmatch iE hiE], hmatch iE hiE]
      cases fl <;> simp <;> ring
    · have hnoB : ∀ b ∈ Bset8 P, blk b ∉ J := fun b hb hJ' => by
        have := (hblk_iff J b hb).mp hJ'
        rw [hJnE J hJ hiE] at this; exact Finset.notMem_empty b this
      dsimp only [Φ]
      have h1 : (∑ b ∈ Bset8 P, if flipOn st₁ J (blk b) then w b else 0) =
          ∑ b ∈ Bset8 P, if st₁ (blk b) then w b else 0 :=
        Finset.sum_congr rfl fun b hb => by simp [flipOn, hnoB b hb]
      rw [h1, show flipOn st₁ J iE = st₁ iE by simp [flipOn, hiE]]
  have hgen : ∀ st₁ st₂, Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) st₁ st₂ → Φ st₁ = Φ st₂ := by
    intro st₁ st₂ hp; induction hp with
    | refl => rfl
    | tail _ hs ih => exact ih.trans (hstep _ _ hs)
  have heq := hgen _ _ hr
  dsimp only [Φ] at heq
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, sub_self] at heq
  exact sub_eq_zero.mp heq.symm

/-- **Exact `hg`-Closure of `F8_L9` (4-Weight Algebraic Certificate):** -/
private lemma hg_closed_F8_L9 {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : ι → Finset (Fin 10)} (hBP : BlockPartition (diamondGraph 8) S)
    {𝒥 : Finset (Finset ι)} {iE : ι}
    (hJE : ∀ J ∈ 𝒥, iE ∈ J → Bset8 (J.biUnion S) ∈ F8_L9)
    (hJnE : ∀ J ∈ 𝒥, iE ∉ J → Bset8 (J.biUnion S) = ∅)
    (hr : Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true)) :
    Bset8 (Finset.univ.biUnion S) ∈ F8_L9 := by
  set B := Bset8 (Finset.univ.biUnion S)
  have hsubJ : ∀ J : Finset ι, Bset8 (J.biUnion S) ⊆ B := fun J b hb =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ b,
      Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J) (Finset.mem_filter.mp hb).2⟩
  have hcert := hgCertOk_all B
  unfold hgCertOk at hcert
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    beq_iff_eq, bne_iff_ne] at hcert
  rcases hcert with (((⟨tm, htm, hteq⟩ | ⟨hw, hne⟩) | ⟨hw, hne⟩) | ⟨hw, hne⟩) | ⟨hw, hne⟩
  · exact mem_F8_L9_of_mask (hteq ▸ htm)
  · exfalso
    have hneq : (∑ j ∈ B, w8Mod3 j) ≠ 1 := by
      have h1 : (∑ j ∈ B, w8Mod3 j) = ((wSumMask w8HgNat (finset8ToNat B) : Nat) : ZMod 3) := by
        rw [wSumMask_zmod]; exact Finset.sum_congr rfl fun j _ => w8Mod3_eq_cast j
      rw [h1]; exact zmod_ne_one_of_mod_ne_one (by omega) hne
    apply hneq
    refine hg_zmod_must_eq_one hBP w8Mod3 (fun J hJ hiE => ?_) hJnE hr
    have h1 := (hw (finset8ToNat (Bset8 (J.biUnion S))) (finset8ToNat_mem_masks (hJE J hJ hiE))).resolve_left
      (not_not.mpr (mask_sub_of_subset (hsubJ J)))
    have h2 : (∑ j ∈ Bset8 (J.biUnion S), w8Mod3 j) =
        ((wSumMask w8HgNat (finset8ToNat (Bset8 (J.biUnion S))) : Nat) : ZMod 3) := by
      rw [wSumMask_zmod]; exact Finset.sum_congr rfl fun j _ => w8Mod3_eq_cast j
    rw [h2]; exact zmod_eq_one_of_mod_eq_one h1
  · exfalso
    have hneq : (∑ j ∈ B, wHg3a j) ≠ 1 := by
      rw [show (∑ j ∈ B, wHg3a j) = ((wSumMask wHg3aNat (finset8ToNat B) : Nat) : ZMod 3) from
        (wSumMask_zmod wHg3aNat B).symm]
      exact zmod_ne_one_of_mod_ne_one (by omega) hne
    apply hneq
    refine hg_zmod_must_eq_one hBP wHg3a (fun J hJ hiE => ?_) hJnE hr
    have h1 := (hw (finset8ToNat (Bset8 (J.biUnion S))) (finset8ToNat_mem_masks (hJE J hJ hiE))).resolve_left
      (not_not.mpr (mask_sub_of_subset (hsubJ J)))
    rw [show (∑ j ∈ Bset8 (J.biUnion S), wHg3a j) =
        ((wSumMask wHg3aNat (finset8ToNat (Bset8 (J.biUnion S))) : Nat) : ZMod 3) from
      (wSumMask_zmod wHg3aNat _).symm]
    exact zmod_eq_one_of_mod_eq_one h1
  · exfalso
    have hneq : (∑ j ∈ B, wHg3b j) ≠ 1 := by
      rw [show (∑ j ∈ B, wHg3b j) = ((wSumMask wHg3bNat (finset8ToNat B) : Nat) : ZMod 3) from
        (wSumMask_zmod wHg3bNat B).symm]
      exact zmod_ne_one_of_mod_ne_one (by omega) hne
    apply hneq
    refine hg_zmod_must_eq_one hBP wHg3b (fun J hJ hiE => ?_) hJnE hr
    have h1 := (hw (finset8ToNat (Bset8 (J.biUnion S))) (finset8ToNat_mem_masks (hJE J hJ hiE))).resolve_left
      (not_not.mpr (mask_sub_of_subset (hsubJ J)))
    rw [show (∑ j ∈ Bset8 (J.biUnion S), wHg3b j) =
        ((wSumMask wHg3bNat (finset8ToNat (Bset8 (J.biUnion S))) : Nat) : ZMod 3) from
      (wSumMask_zmod wHg3bNat _).symm]
    exact zmod_eq_one_of_mod_eq_one h1
  · exfalso
    have hneq : (∑ j ∈ B, wHg2a j) ≠ 1 := by
      rw [show (∑ j ∈ B, wHg2a j) = ((wSumMask wHg2aNat (finset8ToNat B) : Nat) : ZMod 2) from
        (wSumMask_zmod wHg2aNat B).symm]
      exact zmod_ne_one_of_mod_ne_one (by omega) hne
    apply hneq
    refine hg_zmod_must_eq_one hBP wHg2a (fun J hJ hiE => ?_) hJnE hr
    have h1 := (hw (finset8ToNat (Bset8 (J.biUnion S))) (finset8ToNat_mem_masks (hJE J hJ hiE))).resolve_left
      (not_not.mpr (mask_sub_of_subset (hsubJ J)))
    rw [show (∑ j ∈ Bset8 (J.biUnion S), wHg2a j) =
        ((wSumMask wHg2aNat (finset8ToNat (Bset8 (J.biUnion S))) : Nat) : ZMod 2) from
      (wSumMask_zmod wHg2aNat _).symm]
    exact zmod_eq_one_of_mod_eq_one h1

/-- Helper: `Inv9` is preserved by ANY `hg` hypergraph flip derivation on `diamondGraph 8`
(handles BOTH `hg` AND `r3` as a 3-block special case!). -/
private theorem Inv9_of_hg {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : ι → Finset (Fin 10)} (X : Finset (Fin 10)) (𝒥 : Finset (Finset ι))
    (hBP : BlockPartition (diamondGraph 8) S)
    (ih : ∀ J ∈ 𝒥, Inv9 (openIdx (diamondGraph 8) X (Finset.univ.biUnion S) (J.biUnion S)) (J.biUnion S))
    (hr : Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true)) :
    Inv9 X (Finset.univ.biUnion S) := by
  set P := Finset.univ.biUnion S
  have hOpenSub : ∀ (T : Finset (Fin 10)),
      openIdx (diamondGraph 8) X P T ∩ T = openIdx (diamondGraph 8) X P T :=
    fun T => Finset.inter_eq_left.mpr Finset.inter_subset_left
  have hAnot : vA 8 ∉ X ∩ P := by
    intro hA
    rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp hA).2 with ⟨iA, _, hiA⟩
    obtain ⟨J, hJ, hiAJ⟩ := exists_mem_of_flipPath9 hr iA
    have hA_in_J : vA 8 ∈ J.biUnion S := Finset.mem_biUnion.mpr ⟨iA, hiAJ, hiA⟩
    have hAo : vA 8 ∈ openIdx (diamondGraph 8) X P (J.biUnion S) :=
      Finset.mem_inter.mpr ⟨hA_in_J, Finset.mem_union_left _ (Finset.mem_inter.mp hA).1⟩
    exact vA8_not_mem_of_Inv9 (ih J hJ) (by rw [hOpenSub]; exact hAo)
  by_cases hX0 : X ∩ P = ∅
  · exact Or.inl hX0
  · by_cases hE : vE 8 ∈ X ∩ P
    · have hEX : vE 8 ∈ X := (Finset.mem_inter.mp hE).1
      have hEP : vE 8 ∈ P := (Finset.mem_inter.mp hE).2
      rcases Finset.mem_biUnion.mp hEP with ⟨iE, _, hiE⟩
      have hblk_ex : ∀ b : Fin 8, b ∈ Bset8 P → ∃ i : ι, vB b ∈ S i := fun b hb => by
        rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hb).2 with ⟨i, _, hi⟩
        exact ⟨i, hi⟩
      let blk : Fin 8 → ι := fun b =>
        if h : b ∈ Bset8 P then Classical.choose (hblk_ex b h) else iE
      have hblk_mem : ∀ b (hb : b ∈ Bset8 P), vB b ∈ S (blk b) := fun b hb => by
        simp only [blk, hb, ↓reduceDIte]; exact Classical.choose_spec (hblk_ex b hb)
      have hblk_iff_J : ∀ (J : Finset ι) (b : Fin 8), b ∈ Bset8 P →
          (blk b ∈ J ↔ b ∈ Bset8 (J.biUnion S)) := fun J b hb => by
        simp only [Bset8, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · intro hJ; exact ⟨blk b, hJ, hblk_mem b hb⟩
        · rintro ⟨j, hjJ, hbj⟩
          have heq : blk b = j := by
            by_contra hne; exact Finset.disjoint_left.mp (hBP.1 (blk b) j hne) (hblk_mem b hb) hbj
          exact heq ▸ hjJ
      have hiE_mem_J : ∀ (J : Finset ι), vE 8 ∈ J.biUnion S ↔ iE ∈ J := fun J => by
        simp only [Finset.mem_biUnion]
        constructor
        · rintro ⟨j, hjJ, hjE⟩
          have heq : j = iE := by
            by_contra hne; exact Finset.disjoint_left.mp (hBP.1 j iE hne) hjE hiE
          exact heq ▸ hjJ
        · intro hJ; exact ⟨iE, hJ, hiE⟩
      have hJ_E : ∀ J ∈ 𝒥, iE ∈ J →
          openIdx (diamondGraph 8) X P (J.biUnion S) = {vE 8} ∧
          vA 8 ∉ J.biUnion S ∧ Bset8 (J.biUnion S) ∈ F8_L9 := by
        intro J hJ hiEJ
        have hih := ih J hJ
        unfold Inv9 at hih; rw [hOpenSub] at hih
        have hEo : vE 8 ∈ openIdx (diamondGraph 8) X P (J.biUnion S) :=
          Finset.mem_inter.mpr ⟨(hiE_mem_J J).mpr hiEJ, Finset.mem_union_left _ hEX⟩
        rcases hih with h1 | ⟨_, hEno, _⟩ | h3
        · rw [h1] at hEo; exact False.elim (Finset.notMem_empty _ hEo)
        · exact False.elim (hEno hEo)
        · exact h3
      have hNotAP : vA 8 ∉ P := by
        intro hAP
        rcases Finset.mem_biUnion.mp hAP with ⟨iA, _, hiA⟩
        have hiA_mem_J : ∀ (J : Finset ι), vA 8 ∈ J.biUnion S ↔ iA ∈ J := fun J => by
          simp only [Finset.mem_biUnion]
          constructor
          · rintro ⟨j, hjJ, hjA⟩
            have heq : j = iA := by
              by_contra hne; exact Finset.disjoint_left.mp (hBP.1 j iA hne) hjA hiA
            exact heq ▸ hjJ
          · intro hJ; exact ⟨iA, hJ, hiA⟩
        have hJ_notBoth : ∀ J ∈ 𝒥, iE ∈ J → iA ∉ J := fun J hJ hiEJ hiAJ =>
          (hJ_E J hJ hiEJ).2.1 ((hiA_mem_J J).mpr hiAJ)
        have hJ_A_allB : ∀ J ∈ 𝒥, iA ∈ J → ∀ b ∈ Bset8 P, blk b ∈ J := by
          intro J hJ hiAJ b hb
          rw [hblk_iff_J J b hb]
          by_contra hbNotJ
          have hbNotJS : vB b ∉ J.biUnion S := by
            simpa only [Bset8, Finset.mem_filter, Finset.mem_univ, true_and] using hbNotJ
          have hAo : vA 8 ∈ openIdx (diamondGraph 8) X P (J.biUnion S) := by
            refine Finset.mem_inter.mpr ⟨(hiA_mem_J J).mpr hiAJ, Finset.mem_union_right _ ?_⟩
            simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨vB b, Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hb).2, hbNotJS⟩,
              (d8_dir_iff9 (vA 8) (vB b)).mpr (Or.inl ⟨rfl, b, rfl⟩)⟩
          exact vA8_not_mem_of_Inv9 (ih J hJ) (by rw [hOpenSub]; exact hAo)
        have hJ_neither : ∀ J ∈ 𝒥, iA ∉ J → iE ∉ J → ∀ b ∈ Bset8 P, blk b ∉ J := by
          intro J hJ hiAnJ hiEnJ b hb hblkJ
          have hbJS : vB b ∈ J.biUnion S := (Finset.mem_filter.mp ((hblk_iff_J J b hb).mp hblkJ)).2
          have hEnotJS : vE 8 ∉ J.biUnion S := fun h => hiEnJ ((hiE_mem_J J).mp h)
          have hBo : vB b ∈ openIdx (diamondGraph 8) X P (J.biUnion S) := by
            refine Finset.mem_inter.mpr ⟨hbJS, Finset.mem_union_right _ ?_⟩
            simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨vE 8, Finset.mem_sdiff.mpr ⟨hEP, hEnotJS⟩,
              (d8_dir_iff9 (vB b) (vE 8)).mpr (Or.inr ⟨⟨b, rfl⟩, rfl⟩)⟩
          have hih := ih J hJ; unfold Inv9 at hih; rw [hOpenSub] at hih
          rcases hih with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
          · rw [h1] at hBo; exact Finset.notMem_empty _ hBo
          · exact hiAnJ ((hiA_mem_J J).mp (d8_vA_mem_P_of_ancIn9 hanc))
          · rw [h3, Finset.mem_singleton] at hBo; fin_cases b <;> exact absurd hBo (by decide)
        let Rh : (ι → Bool) → Prop := fun st =>
          (st iA = false ∧ (st iE = false ∨ ∃ b ∈ Bset8 P, st (blk b) = true)) ∨
          (st iA = true ∧ st iE = false ∧ ∀ b ∈ Bset8 P, st (blk b) = true)
        have hR_step : ∀ st₁ st₂, FlipStep (· ∈ 𝒥) st₁ st₂ → Rh st₁ → Rh st₂ := by
          rintro st₁ st₂ ⟨J, fl, hJ, hmatch, rfl⟩ hR1
          by_cases hiAJ : iA ∈ J
          · have hiEnJ : iE ∉ J := fun h => hJ_notBoth J hJ h hiAJ
            have hallB := hJ_A_allB J hJ hiAJ
            rcases hR1 with ⟨hAf, hEv⟩ | ⟨hAt, hEf, _⟩
            · have hfl : fl = false := (hmatch iA hiAJ).symm.trans hAf
              have hallf : ∀ b ∈ Bset8 P, st₁ (blk b) = false := fun b hb =>
                (hmatch (blk b) (hallB b hb)).trans hfl
              have hEf : st₁ iE = false := hEv.resolve_right fun ⟨b, hb, hbt⟩ =>
                Bool.false_ne_true ((hallf b hb).symm.trans hbt)
              right
              exact ⟨by simp [flipOn, hiAJ, hAf], by simp [flipOn, hiEnJ, hEf],
                fun b hb => by simp [flipOn, hallB b hb, hallf b hb]⟩
            · left; exact ⟨by simp [flipOn, hiAJ, hAt], Or.inl (by simp [flipOn, hiEnJ, hEf])⟩
          · by_cases hiEJ : iE ∈ J
            · obtain ⟨b₀, hb₀JS⟩ := d8_Bset8_nonempty_of_F8_L9 (hJ_E J hJ hiEJ).2.2
              have hb₀P : b₀ ∈ Bset8 P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J) hb₀JS⟩
              have hblk₀J : blk b₀ ∈ J := (hblk_iff_J J b₀ hb₀P).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₀JS⟩)
              rcases hR1 with ⟨hAf, _⟩ | ⟨_, hEf, hallt⟩
              · left; refine ⟨by simp [flipOn, hiAJ, hAf], ?_⟩
                cases hfl : fl
                · right; have hb₀f : st₁ (blk b₀) = false := (hmatch (blk b₀) hblk₀J).trans hfl
                  exact ⟨b₀, hb₀P, by simp [flipOn, hblk₀J, hb₀f]⟩
                · left; have hiEt : st₁ iE = true := (hmatch iE hiEJ).trans hfl
                  simp [flipOn, hiEJ, hiEt]
              · exfalso
                have h1 : fl = false := (hmatch iE hiEJ).symm.trans hEf
                have h2 : fl = true := (hmatch (blk b₀) hblk₀J).symm.trans (hallt b₀ hb₀P)
                exact Bool.false_ne_true (h1.symm.trans h2)
            · have hnoB := hJ_neither J hJ hiAJ hiEJ
              rcases hR1 with ⟨hAf, hEv⟩ | ⟨hAt, hEf, hallt⟩
              · left; refine ⟨by simp [flipOn, hiAJ, hAf], ?_⟩
                rcases hEv with hEf | ⟨b, hb, hbt⟩
                · left; simp [flipOn, hiEJ, hEf]
                · right; exact ⟨b, hb, by simp [flipOn, hnoB b hb, hbt]⟩
              · right; exact ⟨by simp [flipOn, hiAJ, hAt], by simp [flipOn, hiEJ, hEf],
                  fun b hb => by simp [flipOn, hnoB b hb, hallt b hb]⟩
        have hR_end : Rh (fun _ => true) := by
          have hR_gen : ∀ st₁ st₂, Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) st₁ st₂ → Rh st₁ → Rh st₂ := by
            intro st₁ st₂ hp; induction hp with
            | refl => exact id
            | tail _ hst ih' => exact fun h => hR_step _ _ hst (ih' h)
          exact hR_gen _ _ hr (Or.inl ⟨rfl, Or.inl rfl⟩)
        rcases hR_end with ⟨hAf, _⟩ | ⟨_, hEf, _⟩
        · exact Bool.false_ne_true hAf.symm
        · exact Bool.false_ne_true hEf.symm
      -- Now `vA 8 ∉ P`: show `X ∩ P = {vE 8}` and `Bset8 P ∈ F8_L9` via `hg_closed_F8_L9`!
      have hJnE : ∀ J ∈ 𝒥, iE ∉ J → Bset8 (J.biUnion S) = ∅ := by
        intro J hJ hiEnJ
        ext b; simp only [Bset8, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hbJS
        have hEnotJS : vE 8 ∉ J.biUnion S := fun h => hiEnJ ((hiE_mem_J J).mp h)
        have hBo : vB b ∈ openIdx (diamondGraph 8) X P (J.biUnion S) := by
          refine Finset.mem_inter.mpr ⟨hbJS, Finset.mem_union_right _ ?_⟩
          simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨vE 8, Finset.mem_sdiff.mpr ⟨hEP, hEnotJS⟩,
            (d8_dir_iff9 (vB b) (vE 8)).mpr (Or.inr ⟨⟨b, rfl⟩, rfl⟩)⟩
        have hih := ih J hJ; unfold Inv9 at hih; rw [hOpenSub] at hih
        rcases hih with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
        · rw [h1] at hBo; exact Finset.notMem_empty _ hBo
        · exact hNotAP (Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J) (d8_vA_mem_P_of_ancIn9 hanc))
        · rw [h3, Finset.mem_singleton] at hBo; fin_cases b <;> exact absurd hBo (by decide)
      have hX_eq : X ∩ P = {vE 8} := by
        ext v; simp only [Finset.mem_singleton]
        constructor
        · intro hv
          by_contra hvE
          have hvP : v ∈ P := (Finset.mem_inter.mp hv).2
          have hvA : v ≠ vA 8 := fun h => hNotAP (h ▸ hvP)
          obtain ⟨b, rfl⟩ := d8_mem_of_ne_AE9 hvA hvE
          rcases Finset.mem_biUnion.mp hvP with ⟨ib, _, hib⟩
          obtain ⟨J, hJ, hibJ⟩ := exists_mem_of_flipPath9 hr ib
          have hbJS : vB b ∈ J.biUnion S := Finset.mem_biUnion.mpr ⟨ib, hibJ, hib⟩
          have hBo : vB b ∈ openIdx (diamondGraph 8) X P (J.biUnion S) :=
            Finset.mem_inter.mpr ⟨hbJS, Finset.mem_union_left _ (Finset.mem_inter.mp hv).1⟩
          have hih := ih J hJ; unfold Inv9 at hih; rw [hOpenSub] at hih
          rcases hih with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
          · rw [h1] at hBo; exact Finset.notMem_empty _ hBo
          · exact hNotAP (Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J) (d8_vA_mem_P_of_ancIn9 hanc))
          · rw [h3, Finset.mem_singleton] at hBo; fin_cases b <;> exact absurd hBo (by decide)
        · rintro rfl; exact hE
      right; right
      exact ⟨hX_eq, hNotAP, hg_closed_F8_L9 hBP (fun J hJ hiEJ => (hJ_E J hJ hiEJ).2.2) hJnE hr⟩
    · -- `vE 8 ∉ X ∩ P`, `vA 8 ∉ X ∩ P`, `X ∩ P ≠ ∅`
      right; left; refine ⟨hAnot, hE, ?_⟩
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hX0
      obtain ⟨b, rfl⟩ := d8_mem_of_ne_AE9 (fun h => hAnot (h ▸ hx)) (fun h => hE (h ▸ hx))
      rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp hx).2 with ⟨ib, _, hib⟩
      obtain ⟨J, hJ, hibJ⟩ := exists_mem_of_flipPath9 hr ib
      have hbJS : vB b ∈ J.biUnion S := Finset.mem_biUnion.mpr ⟨ib, hibJ, hib⟩
      have hBo : vB b ∈ openIdx (diamondGraph 8) X P (J.biUnion S) :=
        Finset.mem_inter.mpr ⟨hbJS, Finset.mem_union_left _ (Finset.mem_inter.mp hx).1⟩
      have hih := ih J hJ; unfold Inv9 at hih; rw [hOpenSub] at hih
      have hAP : vA 8 ∈ P := by
        rcases hih with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
        · rw [h1] at hBo; exact False.elim (Finset.notMem_empty _ hBo)
        · exact Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J) (d8_vA_mem_P_of_ancIn9 hanc)
        · rw [h3, Finset.mem_singleton] at hBo; fin_cases b <;> exact absurd hBo (by decide)
      exact d8_vA_mem_ancIn_of_vB9 hAP hx

/-! #### Cyclic & MultiSplitLFS Blockers for `Inv9` -/

private def arcIndices9 (L : ℕ) (r : Fin (L + 1)) (len : ℕ) : Finset (Fin (L + 1)) :=
  (Finset.range len).image (fun t => r + finNat L t)

private lemma evalWord_unit_cycleWord9 {L : ℕ} (f : Fin (L + 1) → ℝ) (r : Fin (L + 1)) (len : ℕ) :
    evalWord (fun s => Matrix.of (fun (_ _ : Unit) => f s)) (cycleWord L r len) () () =
      ∏ t ∈ Finset.range len, f (r + finNat L t) := by
  induction len with
  | zero => simp [cycleWord, evalWord]
  | succ k ih =>
    have hstep : cycleWord L r (k + 1) = cycleWord L r k ++ [r + finNat L k] := rfl
    rw [hstep, evalWord_append, evalWord_singleton, Matrix.mul_apply, Fintype.sum_unique,
      ih, Finset.prod_range_succ]; rfl

private lemma cycleDeriv_scalar_prod9 {L : ℕ} {𝒜 : Finset (Fin (L + 1) × ℕ)}
    (hDeriv : QuiverTNGenInvDerivable
      { w | ∃ a ∈ 𝒜, w = cycleWord L a.1 a.2 } (cycleWord L 0 (L + 1)))
    (f : Fin (L + 1) → ℝ)
    (hPrem : ∀ a ∈ 𝒜, ∏ t ∈ Finset.range a.2, f (a.1 + finNat L t) = 1) :
    ∏ s : Fin (L + 1), f s = 1 := by
  let M1 : Fin (L + 1) → Matrix Unit Unit ℝ := fun _ => Matrix.of (fun _ _ => (1 : ℝ))
  let M2 : Fin (L + 1) → Matrix Unit Unit ℝ := fun s => Matrix.of (fun _ _ => f s)
  have hsound := hDeriv.sound (M := M1) (M' := M2) (by
    rintro w ⟨a, ha, rfl⟩; ext ⟨⟩ ⟨⟩
    rw [evalWord_unit_cycleWord9 (fun _ => 1), evalWord_unit_cycleWord9 f,
      Finset.prod_const_one, hPrem a ha])
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_unique] at hsound
  rw [evalWord_unit_cycleWord9 (fun _ => 1), evalWord_unit_cycleWord9 f, Finset.prod_const_one] at hsound
  have hbij : (∏ t ∈ Finset.range (L + 1), f ((0 : Fin (L + 1)) + finNat L t)) = ∏ s : Fin (L + 1), f s := by
    refine Finset.prod_bij (fun t _ => (0 : Fin (L + 1)) + finNat L t)
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb heq => by
        have h1 : (finNat L a).val = (finNat L b).val := congrArg Fin.val (add_left_cancel heq)
        rwa [finNat_val_of_lt (Finset.mem_range.mp ha), finNat_val_of_lt (Finset.mem_range.mp hb)] at h1)
      (fun s _ => ⟨s.val, Finset.mem_range.mpr s.2, by rw [zero_add]; exact Fin.ext (finNat_val_of_lt s.2)⟩)
      (fun _ _ => rfl)
  rw [hbij] at hsound; exact hsound.symm

private lemma prod_range_sign_eq9 {L : ℕ} (U : Finset (Fin (L + 1))) (r : Fin (L + 1)) {len : ℕ}
    (hlen : len ≤ L) :
    (∏ t ∈ Finset.range len, (if r + finNat L t ∈ U then (-1 : ℝ) else 1)) =
      (-1 : ℝ) ^ (U ∩ arcIndices9 L r len).card := by
  have hinj : Set.InjOn (fun t => r + finNat L t) (Finset.range len : Set ℕ) := by
    intro a ha b hb heq
    have h1 : (finNat L a).val = (finNat L b).val := congrArg Fin.val (add_left_cancel heq)
    have ha' : a < L + 1 := Nat.lt_of_lt_of_le (Finset.mem_range.mp ha) (Nat.le_succ_of_le hlen)
    have hb' : b < L + 1 := Nat.lt_of_lt_of_le (Finset.mem_range.mp hb) (Nat.le_succ_of_le hlen)
    rwa [finNat_val_of_lt ha', finNat_val_of_lt hb'] at h1
  have hprod : (∏ s ∈ arcIndices9 L r len, (if s ∈ U then (-1 : ℝ) else 1)) =
      ∏ t ∈ Finset.range len, (if r + finNat L t ∈ U then (-1 : ℝ) else 1) :=
    Finset.prod_image (fun a ha b hb heq => hinj ha hb heq)
  rw [← hprod, ← Finset.prod_filter, Finset.prod_const]
  congr 1; congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_inter]; tauto

private lemma cycleDeriv_exists_odd_inter9 {L : ℕ} {𝒜 : Finset (Fin (L + 1) × ℕ)}
    (h𝒜_bounds : ∀ a ∈ 𝒜, 1 ≤ a.2 ∧ a.2 ≤ L)
    (hDeriv : QuiverTNGenInvDerivable
      { w | ∃ a ∈ 𝒜, w = cycleWord L a.1 a.2 } (cycleWord L 0 (L + 1)))
    (U : Finset (Fin (L + 1))) (hUodd : Odd U.card) :
    ∃ a ∈ 𝒜, Odd (U ∩ arcIndices9 L a.1 a.2).card := by
  by_contra hno; push Not at hno
  have hprod := cycleDeriv_scalar_prod9 hDeriv (fun s => if s ∈ U then (-1 : ℝ) else 1) (fun a ha => by
    rw [prod_range_sign_eq9 U a.1 (h𝒜_bounds a ha).2]; exact (hno a ha).neg_one_pow)
  have hfull : (∏ s : Fin (L + 1), (if s ∈ U then (-1 : ℝ) else 1)) = (-1 : ℝ) ^ U.card := by
    rw [← Finset.prod_filter, Finset.prod_const]; congr 1; congr 1; ext s; simp
  rw [hfull, hUodd.neg_one_pow] at hprod; norm_num at hprod

private lemma cycleDeriv_exists_mem9 {L : ℕ} {𝒜 : Finset (Fin (L + 1) × ℕ)}
    (h𝒜_bounds : ∀ a ∈ 𝒜, 1 ≤ a.2 ∧ a.2 ≤ L)
    (hDeriv : QuiverTNGenInvDerivable
      { w | ∃ a ∈ 𝒜, w = cycleWord L a.1 a.2 } (cycleWord L 0 (L + 1)))
    (s : Fin (L + 1)) : ∃ a ∈ 𝒜, s ∈ arcIndices9 L a.1 a.2 := by
  obtain ⟨a, ha, hodd⟩ := cycleDeriv_exists_odd_inter9 h𝒜_bounds hDeriv {s} (by simp)
  refine ⟨a, ha, ?_⟩
  by_contra hnot
  have he : ({s} ∩ arcIndices9 L a.1 a.2) = ∅ := by ext x; simp [hnot]
  rw [he, Finset.card_empty] at hodd; exact Nat.not_odd_zero hodd

private lemma mem_arcIndices_of_internal9 {L : ℕ} {r q : Fin (L + 1)} {len : ℕ}
    (hq : q ∈ (Finset.range (len - 1)).image (fun t => r + finNat L (t + 1))) :
    q - 1 ∈ arcIndices9 L r len ∧ q ∈ arcIndices9 L r len := by
  rcases Finset.mem_image.mp hq with ⟨t, ht, rfl⟩
  have ht' : t < len - 1 := Finset.mem_range.mp ht
  constructor
  · refine Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), ?_⟩
    rw [finNat_succ, ← add_assoc, add_sub_cancel_right]
  · exact Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr (by omega), rfl⟩

private lemma multiSplit_to_fullStep9 {K R : Type} [DecidableEq K] [DecidableEq R]
    {D : K → Finset R} {J : Finset K} {ℱ : Finset (Finset K)}
    {st₁ st₂ : (K → Bool) × Bool} (h : MultiSplitSwapStep D J ℱ st₁ st₂) :
    FullSwapStep ℱ st₁ st₂ := by
  rcases h with ⟨S, hS, _, hmatch, hw2, hs2⟩; exact ⟨S, hS, hmatch, hw2, hs2⟩

private lemma fullPath_of_multiSplitPath9 {K R : Type} [DecidableEq K] [DecidableEq R]
    {D : K → Finset R} {J : Finset K} {ℱ : Finset (Finset K)}
    {st₁ st₂ : (K → Bool) × Bool} (h : Relation.ReflTransGen (MultiSplitSwapStep D J ℱ) st₁ st₂) :
    Relation.ReflTransGen (FullSwapStep ℱ) st₁ st₂ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact Relation.ReflTransGen.tail ih (multiSplit_to_fullStep9 hst)

private lemma multiSplitLFS_has_premise9 {K R : Type} [DecidableEq K] [DecidableEq R]
    {D : K → Finset R} {J : Finset K} {ℱ : Finset (Finset K)}
    (hpath : MultiSplitLFSPath D J ℱ) : ∃ S ∈ ℱ, True := by
  rcases hpath with ⟨w₀, Ps, _, _, _, _, hFull, hMS⟩
  have hflip : ∀ {st₁ st₂ : (K → Bool) × Bool},
      Relation.ReflTransGen (FullSwapStep ℱ) st₁ st₂ → st₁.2 ≠ st₂.2 → ∃ S ∈ ℱ, True := by
    intro st₁ st₂ hp hne
    induction hp with
    | refl => exact absurd rfl hne
    | @tail b c _ hst _ => rcases hst with ⟨S, hS, _, _, _⟩; exact ⟨S, hS, trivial⟩
  cases w₀
  · exact hflip (fullPath_of_multiSplitPath9 hMS) Bool.false_ne_true
  · exact hflip hFull Bool.false_ne_true

private lemma not_all_mem_of_multiSplitLFSPath9 {K R : Type} [DecidableEq K] [DecidableEq R]
    {D : K → Finset R} {J : Finset K} {ℱ : Finset (Finset K)}
    (hpath : MultiSplitLFSPath D J ℱ) (i₀ : K) : ¬ (∀ S ∈ ℱ, i₀ ∈ S) := by
  intro hall
  rcases hpath with ⟨w₀, Ps, hw₀, _, _, hPsJ, hFull, hMS⟩
  have hxor_inv : ∀ {st₁ st₂ : (K → Bool) × Bool},
      Relation.ReflTransGen (FullSwapStep ℱ) st₁ st₂ → xor (st₁.1 i₀) st₁.2 = xor (st₂.1 i₀) st₂.2 := by
    intro st₁ st₂ hp
    induction hp with
    | refl => rfl
    | @tail b c _ hst ih =>
      rcases hst with ⟨S, hS, hmatch, hw2, hs2⟩
      have hiS : i₀ ∈ S := hall S hS
      have hbm : b.1 i₀ = b.2 := hmatch i₀ hiS
      exact ih.trans (by rw [hw2, hs2]; simp only [hiS, ↓reduceIte, hbm]; cases b.2 <;> decide)
  cases w₀
  · have hPsE : Ps = ∅ := hw₀ rfl
    have h1 := hxor_inv (fullPath_of_multiSplitPath9 hMS)
    simp only [hPsE, Finset.biUnion_empty, Finset.empty_union] at h1
    cases h : decide (i₀ ∈ J) <;> simp [h] at h1
  · have h1 := hxor_inv hFull
    have hiPs : i₀ ∈ Ps.biUnion id := by
      simp only [Bool.xor_false, Bool.xor_true] at h1
      by_contra hnot; simp [hnot] at h1
    have hiNotJ : i₀ ∉ J := by
      rcases Finset.mem_biUnion.mp hiPs with ⟨S, hSPs, hiS⟩
      exact Finset.disjoint_left.mp (hPsJ S hSPs) hiS
    have h2 := hxor_inv (fullPath_of_multiSplitPath9 hMS)
    simp [Finset.mem_union_left J hiPs, hiNotJ] at h2

private def w8Nat (j : Fin 8) : ℕ := if j = 1 ∨ j = 2 then 1 else 2

private lemma w8Nat_proper : ∀ S ∈ F8_L9, S ≠ Finset.univ → (∑ j ∈ S, w8Nat j) % 3 = 1 := by
  intro S hS hne
  simp only [F8_L9, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | decide

private lemma w8Nat_univ : (∑ j : Fin 8, w8Nat j) = 14 := by decide

set_option maxHeartbeats 2500000 in
/-- **Main Inductive Preservation Theorem (`TNGenInvL8Derivable_preserves_Inv9`):**
EVERY single one of the **14 constructors** of `TNGenInvL8Derivable` (including static
`tnBlockOpSwap`, `tnMultiSplitLFS`, `tnCyclicTNGenInv`, `tnGenMCT`, `hg`, `r3`, `r4`, `r2`, `r1`,
`canon_up`, `canon_down`, `empty`, `input`) preserves `Inv9` on
`(diamondGraph 8, diamondPremises 8 F8_L9)`! -/
theorem TNGenInvL8Derivable_preserves_Inv9 {X P : Finset (Fin 10)}
    (h : TNGenInvL8Derivable (diamondGraph 8) (diamondPremises 8 F8_L9) X P) :
    Inv9 X P := by
  induction h with
  | @input p hp _ =>
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · right; left
      have h1 : branchSet 8 ∩ (Finset.univ \ ({vE 8} : Finset (Fin 10))) = branchSet 8 := by decide
      rw [h1]; refine ⟨by decide, by decide, ?_⟩
      have h0 : vB (0 : Fin 8) ∈ branchSet 8 ∩ (Finset.univ \ ({vE 8} : Finset (Fin 10))) := by rw [h1]; decide
      have hanc := d8_vA_mem_ancIn_of_vB9 (P := Finset.univ \ ({vE 8} : Finset (Fin 10)))
        (X := branchSet 8) (i := 0) (by decide) h0
      rwa [h1] at hanc
    · rcases Finset.mem_image.mp hp' with ⟨S, hS, rfl⟩
      right; right
      have hP : Finset.univ \ (Finset.univ \ (S.image (vB (k := 8)) ∪ {vE 8})) =
          S.image (vB (k := 8)) ∪ {vE 8} := by ext v; simp
      rw [hP]
      have hInt : {vE 8} ∩ (S.image (vB (k := 8)) ∪ {vE 8}) = {vE 8} := by ext v; simp
      have hnotA : vA 8 ∉ S.image (vB (k := 8)) ∪ {vE 8} := by
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton, not_or]
        refine ⟨?_, by decide⟩
        rintro ⟨i, _, hi⟩; fin_cases i <;> exact absurd hi (by decide)
      have hBS : Bset8 (S.image (vB (k := 8)) ∪ {vE 8}) = S := by
        ext i; simp only [Bset8, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro (⟨j, hj, hji⟩ | hE)
          · have : j = i := by fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hji (by decide)
            exact this ▸ hj
          · fin_cases i <;> exact absurd hE (by decide)
        · intro hi; exact Or.inl ⟨i, hi, rfl⟩
      exact ⟨hInt, hnotA, by rw [hBS]; exact hS⟩
  | empty P => left; simp
  | @canon_down X P hXP _ ih =>
    have hXsub : X ⊆ (diamondGraph 8).ancIn P X := fun v hv => by
      rw [(diamondGraph 8).mem_ancIn_iff]
      exact ⟨v, Finset.mem_inter.mpr ⟨hv, hXP hv⟩, hXP hv, Relation.ReflTransGen.refl⟩
    have hIntP : X ∩ P = X := Finset.inter_eq_left.mpr hXP
    have hIntA : X ∩ (diamondGraph 8).ancIn P X = X := Finset.inter_eq_left.mpr hXsub
    unfold Inv9 at ih ⊢; rw [hIntP] at ih; rw [hIntA]
    rcases ih with h1 | ⟨hA, hE, hanc⟩ | ⟨h3, hnotA, hF⟩
    · exact Or.inl h1
    · right; left; refine ⟨hA, hE, ?_⟩
      have hAne : X.Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        rw [he] at hanc; rw [(diamondGraph 8).mem_ancIn_iff] at hanc
        rcases hanc with ⟨y, hy, _⟩; exact Finset.notMem_empty y (Finset.mem_inter.mp hy).1
      obtain ⟨x, hx⟩ := hAne
      obtain ⟨i, rfl⟩ := d8_mem_of_ne_AE9 (fun h => hA (h ▸ hx)) (fun h => hE (h ▸ hx))
      simpa [hIntA] using d8_vA_mem_ancIn_of_vB9 (P := (diamondGraph 8).ancIn P X) (X := X) (i := i)
        hanc (Finset.mem_inter.mpr ⟨hx, hXsub hx⟩)
    · subst h3
      rw [d8_ancIn_vE_of_notA9 (hXP (Finset.mem_singleton_self _)) hnotA]
      exact Or.inr (Or.inr ⟨rfl, hnotA, hF⟩)
  | @canon_up X P hXP _ ih =>
    have hXsub : X ⊆ (diamondGraph 8).ancIn P X := fun v hv => by
      rw [(diamondGraph 8).mem_ancIn_iff]
      exact ⟨v, Finset.mem_inter.mpr ⟨hv, hXP hv⟩, hXP hv, Relation.ReflTransGen.refl⟩
    have hIntP : X ∩ P = X := Finset.inter_eq_left.mpr hXP
    have hIntA : X ∩ (diamondGraph 8).ancIn P X = X := Finset.inter_eq_left.mpr hXsub
    unfold Inv9 at ih ⊢; rw [hIntA] at ih; rw [hIntP]
    rcases ih with h1 | ⟨hA, hE, hanc⟩ | ⟨h3, hnotA, hF⟩
    · exact Or.inl h1
    · right; left; refine ⟨hA, hE, ?_⟩
      have hA_in : vA 8 ∈ P := (diamondGraph 8).ancIn_subset P X ((diamondGraph 8).ancIn_subset _ _ hanc)
      have hAne : X.Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        rw [he] at hanc; rw [(diamondGraph 8).mem_ancIn_iff] at hanc
        rcases hanc with ⟨y, hy, _⟩; exact Finset.notMem_empty y (Finset.mem_inter.mp hy).1
      obtain ⟨x, hx⟩ := hAne
      obtain ⟨i, rfl⟩ := d8_mem_of_ne_AE9 (fun h => hA (h ▸ hx)) (fun h => hE (h ▸ hx))
      simpa [hIntP] using d8_vA_mem_ancIn_of_vB9 (P := P) (X := X) (i := i) hA_in (Finset.mem_inter.mpr ⟨hx, hXP hx⟩)
    · subst h3
      have hE : vE 8 ∈ P := hXP (Finset.mem_singleton_self _)
      have hnotAP : vA 8 ∉ P := by
        intro hAP
        obtain ⟨i, hiA⟩ := d8_Bset8_nonempty_of_F8_L9 hF
        have hiP : vB i ∈ P := (diamondGraph 8).ancIn_subset P {vE 8} hiA
        have hAanc : vA 8 ∈ (diamondGraph 8).ancIn P {vE 8} := by
          rw [(diamondGraph 8).mem_ancIn_iff]
          refine ⟨vE 8, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, hE⟩, hAP, ?_⟩
          exact Relation.ReflTransGen.head
            ⟨hAP, hiP, (d8_dir_iff9 (vA 8) (vB i)).mpr (Or.inl ⟨rfl, i, rfl⟩)⟩
            (Relation.ReflTransGen.single ⟨hiP, hE, (d8_dir_iff9 (vB i) (vE 8)).mpr (Or.inr ⟨⟨i, rfl⟩, rfl⟩)⟩)
        exact hnotA hAanc
      rw [d8_ancIn_vE_of_notA9 hE hnotAP] at hF
      exact Or.inr (Or.inr ⟨rfl, hnotAP, hF⟩)
  | @r1 X P X' hXP hX'X _ ih =>
    have hInt : X ∩ P = X := Finset.inter_eq_left.mpr hXP
    have hInt' : X' ∩ P = X' := Finset.inter_eq_left.mpr (hX'X.trans hXP)
    unfold Inv9 at ih ⊢; rw [hInt] at ih; rw [hInt']
    by_cases hX'0 : X' = ∅
    · exact Or.inl hX'0
    · rcases ih with h1 | ⟨hA, hE, hanc⟩ | ⟨h3, hnotA, hF⟩
      · exact Or.inl (Finset.subset_empty.mp (h1 ▸ hX'X))
      · right; left
        have hA' : vA 8 ∉ X' := fun h => hA (hX'X h)
        have hE' : vE 8 ∉ X' := fun h => hE (hX'X h)
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hX'0
        obtain ⟨i, rfl⟩ := d8_mem_of_ne_AE9 (fun h => hA' (h ▸ hx)) (fun h => hE' (h ▸ hx))
        exact ⟨hA', hE', by
          simpa [hInt'] using d8_vA_mem_ancIn_of_vB9 (P := P) (X := X') (i := i)
            (d8_vA_mem_P_of_ancIn9 hanc) (Finset.mem_inter.mpr ⟨hx, (hX'X.trans hXP) hx⟩)⟩
      · subst h3
        exact Or.inr (Or.inr ⟨(Finset.subset_singleton_iff.mp hX'X).resolve_left hX'0, hnotA, hF⟩)
  | @r2 X P C hXP _ _ ih =>
    set X' := PGIDHorizon.latProjCCompOfSet (diamondGraph 8) (P \ X) X C
    set P' := latProjBlock (diamondGraph 8) (P \ X) X'
    have hX'X : X' ⊆ X := PGIDHorizon.latProjCCompOfSet_subset (diamondGraph 8) (P \ X) X C
    have hX'P' : X' ⊆ P' := Finset.subset_union_left
    have hP'P : P' ⊆ P := fun v hv => by
      simp only [P', latProjBlock, Finset.mem_union, Finset.mem_filter] at hv
      rcases hv with hvX' | ⟨hvM, _⟩
      · exact hXP (hX'X hvX')
      · exact (Finset.mem_sdiff.mp hvM).1
    have hInt : X ∩ P = X := Finset.inter_eq_left.mpr hXP
    have hInt' : X' ∩ P' = X' := Finset.inter_eq_left.mpr hX'P'
    unfold Inv9 at ih ⊢; rw [hInt] at ih; rw [hInt']
    by_cases hX'0 : X' = ∅
    · exact Or.inl hX'0
    · rcases ih with h1 | ⟨hA, hE, hancA⟩ | ⟨h3, hnotA, hF⟩
      · exact Or.inl (Finset.subset_empty.mp (h1 ▸ hX'X))
      · right; left
        have hA' : vA 8 ∉ X' := fun h => hA (hX'X h)
        have hE' : vE 8 ∉ X' := fun h => hE (hX'X h)
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hX'0
        obtain ⟨i, rfl⟩ := d8_mem_of_ne_AE9 (fun h => hA' (h ▸ hx)) (fun h => hE' (h ▸ hx))
        have hA_in_M : vA 8 ∈ P \ X := Finset.mem_sdiff.mpr ⟨d8_vA_mem_P_of_ancIn9 hancA, hA⟩
        have hA_in_P' : vA 8 ∈ P' := by
          simp only [P', latProjBlock, Finset.mem_union, Finset.mem_filter]
          refine Or.inr ⟨hA_in_M, vB i, hx, Relation.ReflTransGen.single ⟨hA_in_M, ?_⟩⟩
          exact (d8_dir_iff9 (vA 8) (vB i)).mpr (Or.inl ⟨rfl, i, rfl⟩)
        exact ⟨hA', hE', by
          simpa [hInt'] using d8_vA_mem_ancIn_of_vB9 (P := P') (X := X') (i := i)
            hA_in_P' (Finset.mem_inter.mpr ⟨hx, hX'P' hx⟩)⟩
      · subst h3
        have hEq : X' = {vE 8} := (Finset.subset_singleton_iff.mp hX'X).resolve_left hX'0
        have hP'eq : P' = P := by
          apply Finset.Subset.antisymm hP'P; intro v hvP
          by_cases hvE : v = vE 8
          · subst hvE; exact hX'P' (by rw [hEq]; simp)
          · have hvM : v ∈ P \ {vE 8} := Finset.mem_sdiff.mpr ⟨hvP, by simpa using hvE⟩
            obtain ⟨i, rfl⟩ := d8_mem_of_ne_AE9 (fun h => hnotA (h ▸ hvP)) hvE
            simp only [P', latProjBlock, Finset.mem_union, Finset.mem_filter]
            refine Or.inr ⟨hvM, vE 8, by rw [hEq]; simp, Relation.ReflTransGen.single ⟨hvM, ?_⟩⟩
            exact (d8_dir_iff9 (vB i) (vE 8)).mpr (Or.inr ⟨⟨i, rfl⟩, rfl⟩)
        rw [hP'eq]; exact Or.inr (Or.inr ⟨hEq, hnotA, hF⟩)
  | @r4 X S₁ S₂ _ _ h12 h21 _ _ ihT _ =>
    set O₂ := openIdx (diamondGraph 8) X (S₁ ∪ S₂) S₂
    have hO₂sub : O₂ ⊆ S₂ := Finset.inter_subset_left
    have hInt2 : O₂ ∩ S₂ = O₂ := Finset.inter_eq_left.mpr hO₂sub
    unfold Inv9; rw [hInt2]
    by_cases hO₂0 : O₂ = ∅
    · exact Or.inl hO₂0
    · rcases ihT with h1 | ⟨hA, hE, hancA⟩ | ⟨h3, hnotA, hF⟩
      · exfalso
        obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hO₂0
        have hvS2 : v ∈ S₂ := (Finset.mem_inter.mp hv).1
        rcases Finset.mem_union.mp (Finset.mem_inter.mp hv).2 with hvX | hpa
        · exact Finset.notMem_empty v (h1 ▸ Finset.mem_inter.mpr ⟨hvX, Finset.mem_union_right S₁ hvS2⟩)
        · simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and] at hpa
          rcases hpa with ⟨u, hu, hvu⟩
          have huS1 : u ∈ S₁ := (Finset.mem_union.mp (Finset.mem_sdiff.mp hu).1).resolve_right (Finset.mem_sdiff.mp hu).2
          exact Finset.notMem_empty v (h1 ▸ Finset.mem_inter.mpr ⟨h12 u huS1 v hvS2 hvu, Finset.mem_union_right S₁ hvS2⟩)
      · right; left
        have hA2 : vA 8 ∉ O₂ := by
          intro h; have hS2 := (Finset.mem_inter.mp h).1
          rcases Finset.mem_union.mp (Finset.mem_inter.mp h).2 with hvX | hpa
          · exact hA (Finset.mem_inter.mpr ⟨hvX, Finset.mem_union_right S₁ hS2⟩)
          · simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and] at hpa
            rcases hpa with ⟨u, hu, hvu⟩
            have huS1 : u ∈ S₁ := (Finset.mem_union.mp (Finset.mem_sdiff.mp hu).1).resolve_right (Finset.mem_sdiff.mp hu).2
            exact hA (Finset.mem_inter.mpr ⟨h12 u huS1 _ hS2 hvu, Finset.mem_union_right S₁ hS2⟩)
        have hE2 : vE 8 ∉ O₂ := by
          intro h; have hS2 := (Finset.mem_inter.mp h).1
          rcases Finset.mem_union.mp (Finset.mem_inter.mp h).2 with hvX | hpa
          · exact hE (Finset.mem_inter.mpr ⟨hvX, Finset.mem_union_right S₁ hS2⟩)
          · simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and] at hpa
            rcases hpa with ⟨u, _, hvu⟩
            rcases (d8_dir_iff9 (vE 8) u).mp hvu with ⟨h0, _⟩ | ⟨⟨i, hi⟩, _⟩
            · exact absurd h0 (by decide)
            · fin_cases i <;> exact absurd hi (by decide)
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hO₂0
        obtain ⟨i, rfl⟩ := d8_mem_of_ne_AE9 (fun h => hA2 (h ▸ hx)) (fun h => hE2 (h ▸ hx))
        have hA_in_S2 : vA 8 ∈ S₂ := by
          rcases Finset.mem_union.mp (d8_vA_mem_P_of_ancIn9 hancA) with hA1 | hA2'
          · exfalso
            exact hA (Finset.mem_inter.mpr ⟨h21 (vB i) (hO₂sub hx) (vA 8) hA1
              ((d8_dir_iff9 (vA 8) (vB i)).mpr (Or.inl ⟨rfl, i, rfl⟩)), Finset.mem_union_left S₂ hA1⟩)
          · exact hA2'
        exact ⟨hA2, hE2, by
          simpa [hInt2] using d8_vA_mem_ancIn_of_vB9 (P := S₂) (X := O₂) (i := i)
            hA_in_S2 (Finset.mem_inter.mpr ⟨hx, hO₂sub hx⟩)⟩
      · have hno_cross : ∀ u ∈ S₁, ∀ w ∈ S₂, ¬ (diamondGraph 8).dir w u := fun u hu w hw hwu => by
          have hwX : w ∈ X ∩ (S₁ ∪ S₂) := Finset.mem_inter.mpr ⟨h12 u hu w hw hwu, Finset.mem_union_right S₁ hw⟩
          rw [h3, Finset.mem_singleton] at hwX; subst hwX
          rcases (d8_dir_iff9 (vE 8) u).mp hwu with ⟨h0, _⟩ | ⟨⟨i, hi⟩, _⟩
          · exact absurd h0 (by decide)
          · fin_cases i <;> exact absurd hi (by decide)
        have hno_cross' : ∀ u ∈ S₂, ∀ w ∈ S₁, ¬ (diamondGraph 8).dir w u := fun u hu w hw hwu => by
          have hwX : w ∈ X ∩ (S₁ ∪ S₂) := Finset.mem_inter.mpr ⟨h21 u hu w hw hwu, Finset.mem_union_left S₂ hw⟩
          rw [h3, Finset.mem_singleton] at hwX; subst hwX
          rcases (d8_dir_iff9 (vE 8) u).mp hwu with ⟨h0, _⟩ | ⟨⟨i, hi⟩, _⟩
          · exact absurd h0 (by decide)
          · fin_cases i <;> exact absurd hi (by decide)
        have hO₂_eq : O₂ = X ∩ S₂ := by
          ext v; simp only [O₂, openIdx, Finset.mem_inter, Finset.mem_union, paSet, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_sdiff]
          constructor
          · rintro ⟨hvS2, hvX | ⟨u, ⟨huU, huN2⟩, hvu⟩⟩
            · exact ⟨hvX, hvS2⟩
            · exact absurd hvu (hno_cross u (huU.resolve_right huN2) v hvS2)
          · rintro ⟨hvX, hvS2⟩; exact ⟨hvS2, Or.inl hvX⟩
        have hE_in_S2 : vE 8 ∈ S₂ := by
          obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hO₂0; rw [hO₂_eq] at hv
          have hv' : v ∈ X ∩ (S₁ ∪ S₂) := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, Finset.mem_union_right S₁ (Finset.mem_inter.mp hv).2⟩
          rw [h3, Finset.mem_singleton] at hv'; subst hv'; exact (Finset.mem_inter.mp hv).2
        have hS1_noB : ∀ i : Fin 8, vB i ∉ S₁ := fun i hi =>
          hno_cross' (vE 8) hE_in_S2 (vB i) hi ((d8_dir_iff9 (vB i) (vE 8)).mpr (Or.inr ⟨⟨i, rfl⟩, rfl⟩))
        have hBS : Bset8 S₂ = Bset8 (S₁ ∪ S₂) := by
          ext i; simp only [Bset8, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          exact ⟨Or.inr, fun h => h.resolve_left (hS1_noB i)⟩
        have hO₂_vE : O₂ = {vE 8} := by
          rw [hO₂_eq]; ext v; simp only [Finset.mem_inter, Finset.mem_singleton]
          constructor
          · rintro ⟨hvX, hvS2⟩
            have : v ∈ X ∩ (S₁ ∪ S₂) := Finset.mem_inter.mpr ⟨hvX, Finset.mem_union_right S₁ hvS2⟩
            rwa [h3, Finset.mem_singleton] at this
          · rintro rfl
            have hE_in : vE 8 ∈ X ∩ (S₁ ∪ S₂) := by rw [h3]; simp
            exact ⟨(Finset.mem_inter.mp hE_in).1, hE_in_S2⟩
        right; right; exact ⟨hO₂_vE, fun h => hnotA (Finset.mem_union_right S₁ h), by rw [hBS]; exact hF⟩
  | @r3 A Mid L X hAM hAL hML _ _ _ _ _ _ ih1 ih2 ih3 =>
    let S3 : Fin 3 → Finset (Fin 10) := ![A, Mid, L]
    have hBP : BlockPartition (diamondGraph 8) S3 := by
      refine ⟨fun i j hij => ?_, fun _ _ _ u => u.elim⟩
      fin_cases i <;> fin_cases j <;> simp only [S3] at * <;>
        (first | exact absurd rfl hij | exact hAM | exact hAL | exact hML |
          exact hAM.symm | exact hAL.symm | exact hML.symm)
    have hU : Finset.univ.biUnion S3 = A ∪ Mid ∪ L := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨i, hi⟩; fin_cases i
        · exact Or.inl (Or.inl hi)
        · exact Or.inl (Or.inr hi)
        · exact Or.inr hi
      · rintro ((hA | hM) | hL)
        · exact ⟨0, hA⟩
        · exact ⟨1, hM⟩
        · exact ⟨2, hL⟩
    let 𝒥3 : Finset (Finset (Fin 3)) := { {0, 1}, {1, 2}, {1} }
    have hih : ∀ J ∈ 𝒥3, Inv9 (openIdx (diamondGraph 8) X (Finset.univ.biUnion S3) (J.biUnion S3)) (J.biUnion S3) := by
      intro J hJ; rw [hU]
      simp only [𝒥3, Finset.mem_insert, Finset.mem_singleton] at hJ
      rcases hJ with rfl | rfl | rfl
      · have hJ01 : ({0, 1} : Finset (Fin 3)).biUnion S3 = A ∪ Mid := by ext v; simp [S3]
        rw [hJ01]; exact ih1
      · have hJ12 : ({1, 2} : Finset (Fin 3)).biUnion S3 = Mid ∪ L := by ext v; simp [S3]
        rw [hJ12]; exact ih2
      · have hJ1 : ({1} : Finset (Fin 3)).biUnion S3 = Mid := by ext v; simp [S3]
        rw [hJ1]; exact ih3
    have hpath3 : Relation.ReflTransGen (FlipStep (· ∈ 𝒥3)) (fun _ : Fin 3 => false) (fun _ => true) := by
      let w1 : Fin 3 → Bool := ![true, true, false]
      let w2 : Fin 3 → Bool := ![true, false, false]
      have s1 : FlipStep (· ∈ 𝒥3) (fun _ => false) w1 :=
        ⟨{0, 1}, false, by decide, fun _ _ => rfl, by funext i; fin_cases i <;> decide⟩
      have s2 : FlipStep (· ∈ 𝒥3) w1 w2 :=
        ⟨{1}, true, by decide, fun i hi => by have : i = 1 := Finset.mem_singleton.mp hi; subst this; rfl,
          by funext i; fin_cases i <;> decide⟩
      have s3 : FlipStep (· ∈ 𝒥3) w2 (fun _ => true) :=
        ⟨{1, 2}, false, by decide, fun i hi => by fin_cases i <;> simp_all [w2],
          by funext i; fin_cases i <;> decide⟩
      exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.single s1) s2) s3
    have hres := Inv9_of_hg X 𝒥3 hBP hih hpath3
    rwa [hU] at hres
  | @hg ι _ _ S X 𝒥 hBP _ hr ih =>
    exact Inv9_of_hg X 𝒥 hBP ih hr
  | @tnMultiSplitLFS K _ _ X_T P_T F_A F_W I_A I_W F I D_anc J ℱ
      hX_sub hF_part hFA_F hFA_FW hF_F hF_FW _ _ _ _
      hI_part hIA_I hIA_IW hI_I hI_IW hIA_sub_PK hI_sub_PS hIW_sub_FW
      hD_sub hdep_FA hdep_Fi hdep_FW _ _ hpath ihK ihX =>
    set PK := F_A ∪ Finset.univ.biUnion F
    set Iall := Finset.univ.biUnion I
    have hIntT : X_T ∩ P_T = X_T := Finset.inter_eq_left.mpr hX_sub
    have hIntK : (PK \ I_A) ∩ PK = PK \ I_A := Finset.inter_eq_left.mpr Finset.sdiff_subset
    have hIntX : ∀ S : Finset K,
        ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) ∩ (S.biUnion F ∪ F_W) =
        (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) := fun _ => Finset.inter_eq_left.mpr Finset.sdiff_subset
    have ihK0 := ihK
    unfold Inv9 at ihK ⊢; rw [hIntK] at ihK; rw [hIntT]
    have hPK_disj_FW : Disjoint PK F_W :=
      Finset.disjoint_union_left.mpr ⟨hFA_FW, Finset.disjoint_left.mpr fun v hv hvW => by
        rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩; exact Finset.disjoint_left.mp (hF_FW i) hvi hvW⟩
    have hIA_disj_Iall : Disjoint I_A Iall :=
      Finset.disjoint_right.mpr fun v hv hvA => by
        rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩; exact Finset.disjoint_left.mp (hIA_I i) hvA hvi
    have hIA_sub_M : I_A ⊆ P_T \ X_T := by rw [← hI_part]; exact Finset.subset_union_left.trans Finset.subset_union_left
    have hIall_sub_M : Iall ⊆ P_T \ X_T := by rw [← hI_part]; exact Finset.subset_union_right.trans Finset.subset_union_left
    have hIW_sub_M : I_W ⊆ P_T \ X_T := by rw [← hI_part]; exact Finset.subset_union_right
    have hX_not_IA : ∀ v ∈ X_T, v ∉ I_A := fun v hv h => (Finset.mem_sdiff.mp (hIA_sub_M h)).2 hv
    have hX_not_SIW : ∀ (S : Finset K) v, v ∈ X_T → v ∉ S.biUnion I ∪ I_W := fun S v hv h => by
      rcases Finset.mem_union.mp h with hSI | hIW
      · rcases Finset.mem_biUnion.mp hSI with ⟨i, _, hvi⟩
        exact (Finset.mem_sdiff.mp (hIall_sub_M (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvi⟩))).2 hv
      · exact (Finset.mem_sdiff.mp (hIW_sub_M hIW)).2 hv
    obtain ⟨S₀, hS₀, _⟩ := multiSplitLFS_has_premise9 hpath
    have hAnot : vA 8 ∉ X_T := by
      intro hAX
      rcases Finset.mem_union.mp (hF_part.symm ▸ hX_sub hAX) with hAPK | hAFW
      · exact vA8_not_mem_of_Inv9 ihK0 (by rw [hIntK]; exact Finset.mem_sdiff.mpr ⟨hAPK, hX_not_IA _ hAX⟩)
      · exact vA8_not_mem_of_Inv9 (ihX S₀ hS₀) (by rw [hIntX]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hAFW, hX_not_SIW S₀ _ hAX⟩)
    by_cases hX0 : X_T = ∅
    · exact Or.inl hX0
    · by_cases hE : vE 8 ∈ X_T
      · rcases Finset.mem_union.mp (hF_part.symm ▸ hX_sub hE) with hEPK | hEFW
        · have hE_K : vE 8 ∈ PK \ I_A := Finset.mem_sdiff.mpr ⟨hEPK, hX_not_IA _ hE⟩
          rcases ihK with h1 | ⟨_, hEno, _⟩ | ⟨h3K, hnotAPK, hFK⟩
          · rw [h1] at hE_K; exact False.elim (Finset.notMem_empty _ hE_K)
          · exact False.elim (hEno hE_K)
          · have hNotAP : vA 8 ∉ P_T := by
              intro hAP
              have hAFW : vA 8 ∈ F_W := (Finset.mem_union.mp (hF_part.symm ▸ hAP)).resolve_left hnotAPK
              obtain ⟨b₀, hb₀PK⟩ := d8_Bset8_nonempty_of_F8_L9 hFK
              have hAM : vA 8 ∈ P_T \ X_T := Finset.mem_sdiff.mpr ⟨hAP, hAnot⟩
              rcases Finset.mem_union.mp hb₀PK with hbFA | hbFall
              · have hAIA : vA 8 ∈ I_A := hdep_FA (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
                  simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨vB b₀, hbFA, (d8_dir_iff9 (vA 8) (vB b₀)).mpr (Or.inl ⟨rfl, b₀, rfl⟩)⟩), hAM⟩)
                exact hnotAPK (hIA_sub_PK hAIA)
              · rcases Finset.mem_biUnion.mp hbFall with ⟨i₀, _, hbFi⟩
                have hADi : vA 8 ∈ D_anc i₀ ∪ I i₀ := hdep_Fi i₀ (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
                  simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨vB b₀, hbFi, (d8_dir_iff9 (vA 8) (vB b₀)).mpr (Or.inl ⟨rfl, b₀, rfl⟩)⟩), hAM⟩)
                have hAIi : vA 8 ∈ I i₀ := (Finset.mem_union.mp hADi).resolve_left fun hD => hnotAPK (hIA_sub_PK (hD_sub i₀ hD))
                have hall : ∀ S ∈ ℱ, i₀ ∈ S := fun S hS => by
                  by_contra hiNotS
                  have hnotSIW : vA 8 ∉ S.biUnion I ∪ I_W := by
                    simp only [Finset.mem_union, Finset.mem_biUnion, not_or]
                    refine ⟨?_, Finset.disjoint_left.mp (hI_IW i₀) hAIi⟩
                    rintro ⟨j, hjS, hAj⟩
                    exact Finset.disjoint_left.mp (hI_I i₀ j (fun h => hiNotS (h ▸ hjS))) hAIi hAj
                  exact vA8_not_mem_of_Inv9 (ihX S hS) (by rw [hIntX]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hAFW, hnotSIW⟩)
                exact not_all_mem_of_multiSplitLFSPath9 hpath i₀ hall
            have hX_eq : X_T = {vE 8} := by
              ext v; simp only [Finset.mem_singleton]
              constructor
              · intro hv; by_contra hvE
                obtain ⟨b, rfl⟩ := d8_mem_of_ne_AE9 (fun h => hNotAP (h ▸ hX_sub hv)) hvE
                rcases Finset.mem_union.mp (hF_part.symm ▸ hX_sub hv) with hbPK | hbFW
                · have hmem : vB b ∈ PK \ I_A := Finset.mem_sdiff.mpr ⟨hbPK, hX_not_IA _ hv⟩
                  rw [h3K, Finset.mem_singleton] at hmem; fin_cases b <;> exact absurd hmem (by decide)
                · have hih := ihX S₀ hS₀; unfold Inv9 at hih; rw [hIntX] at hih
                  have hmem : vB b ∈ (S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W) :=
                    Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hbFW, hX_not_SIW S₀ _ hv⟩
                  rcases hih with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
                  · rw [h1] at hmem; exact Finset.notMem_empty _ hmem
                  · exact hNotAP (hF_part ▸ by
                      rcases Finset.mem_union.mp (d8_vA_mem_P_of_ancIn9 hanc) with hSF | hFW
                      · exact Finset.mem_union_left F_W (Finset.mem_union_right F_A
                          (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S₀) hSF))
                      · exact Finset.mem_union_right _ hFW)
                  · rw [h3, Finset.mem_singleton] at hmem; fin_cases b <;> exact absurd hmem (by decide)
              · rintro rfl; exact hE
            have hBFW_empty : ∀ b : Fin 8, vB b ∉ F_W := fun b hbFW => by
              have hbM : vB b ∈ P_T \ X_T := Finset.mem_sdiff.mpr ⟨hF_part ▸ Finset.mem_union_right _ hbFW, by
                rw [hX_eq, Finset.mem_singleton]; fin_cases b <;> decide⟩
              rcases Finset.mem_union.mp hEPK with hEFA | hEFall
              · have hbIA : vB b ∈ I_A := hdep_FA (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
                  simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨vE 8, hEFA, (d8_dir_iff9 (vB b) (vE 8)).mpr (Or.inr ⟨⟨b, rfl⟩, rfl⟩)⟩), hbM⟩)
                exact Finset.disjoint_left.mp hPK_disj_FW (hIA_sub_PK hbIA) hbFW
              · rcases Finset.mem_biUnion.mp hEFall with ⟨i₀, _, hEFi⟩
                have hbDi : vB b ∈ D_anc i₀ ∪ I i₀ := hdep_Fi i₀ (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
                  simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨vE 8, hEFi, (d8_dir_iff9 (vB b) (vE 8)).mpr (Or.inr ⟨⟨b, rfl⟩, rfl⟩)⟩), hbM⟩)
                have hbIi : vB b ∈ I i₀ := (Finset.mem_union.mp hbDi).resolve_left fun hD =>
                  Finset.disjoint_left.mp hPK_disj_FW (hIA_sub_PK (hD_sub i₀ hD)) hbFW
                have hall : ∀ S ∈ ℱ, i₀ ∈ S := fun S hS => by
                  by_contra hiNotS
                  have hnotSIW : vB b ∉ S.biUnion I ∪ I_W := by
                    simp only [Finset.mem_union, Finset.mem_biUnion, not_or]
                    refine ⟨?_, Finset.disjoint_left.mp (hI_IW i₀) hbIi⟩
                    rintro ⟨j, hjS, hbj⟩
                    exact Finset.disjoint_left.mp (hI_I i₀ j (fun h => hiNotS (h ▸ hjS))) hbIi hbj
                  have hih := ihX S hS; unfold Inv9 at hih; rw [hIntX] at hih
                  have hmem : vB b ∈ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) :=
                    Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hbFW, hnotSIW⟩
                  rcases hih with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
                  · rw [h1] at hmem; exact Finset.notMem_empty _ hmem
                  · exact hNotAP (hF_part ▸ by
                      rcases Finset.mem_union.mp (d8_vA_mem_P_of_ancIn9 hanc) with hSF | hFW
                      · exact Finset.mem_union_left F_W (Finset.mem_union_right F_A
                          (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S) hSF))
                      · exact Finset.mem_union_right _ hFW)
                  · rw [h3, Finset.mem_singleton] at hmem; fin_cases b <;> exact absurd hmem (by decide)
                exact not_all_mem_of_multiSplitLFSPath9 hpath i₀ hall
            have hBP_eq : Bset8 P_T = Bset8 PK := by
              ext b; simp only [Bset8, Finset.mem_filter, Finset.mem_univ, true_and, ← hF_part, Finset.mem_union]
              exact ⟨fun h => h.resolve_right (hBFW_empty b), Or.inl⟩
            right; right; exact ⟨hX_eq, hNotAP, by rw [hBP_eq]; exact hFK⟩
        · -- Subcase 4.2: `vE 8 ∈ F_W` (weighted `val3` invariant!)
          have hS_cl3 : ∀ S ∈ ℱ,
              (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) = {vE 8} ∧
              vA 8 ∉ S.biUnion F ∪ F_W ∧ Bset8 (S.biUnion F ∪ F_W) ∈ F8_L9 := by
            intro S hS
            have hih := ihX S hS; unfold Inv9 at hih; rw [hIntX] at hih
            have hES : vE 8 ∈ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hEFW, hX_not_SIW S _ hE⟩
            rcases hih with h1 | ⟨_, hEno, _⟩ | h3
            · rw [h1] at hES; exact False.elim (Finset.notMem_empty _ hES)
            · exact False.elim (hEno hES)
            · exact h3
          have hNotAFW : vA 8 ∉ F_W := fun h => (hS_cl3 S₀ hS₀).2.1 (Finset.mem_union_right _ h)
          have hNotAP : vA 8 ∉ P_T := by
            intro hAP
            have hAPK : vA 8 ∈ PK := (Finset.mem_union.mp (hF_part.symm ▸ hAP)).resolve_right hNotAFW
            have hAIA : vA 8 ∈ I_A := by
              by_contra hnotIA
              exact vA8_not_mem_of_Inv9 ihK0 (by rw [hIntK]; exact Finset.mem_sdiff.mpr ⟨hAPK, hnotIA⟩)
            have hAM : vA 8 ∈ P_T \ X_T := hIA_sub_M hAIA
            have hBFW_empty : ∀ b : Fin 8, vB b ∉ F_W := fun b hbFW => by
              have hmem : vA 8 ∈ Iall ∪ I_W := hdep_FW (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
                simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨vB b, hbFW, (d8_dir_iff9 (vA 8) (vB b)).mpr (Or.inl ⟨rfl, b, rfl⟩)⟩), hAM⟩)
              rcases Finset.mem_union.mp hmem with hIall | hIW
              · exact Finset.disjoint_left.mp hIA_disj_Iall hAIA hIall
              · exact Finset.disjoint_left.mp hIA_IW hAIA hIW
            have hBS_eq : ∀ S : Finset K, Bset8 (S.biUnion F ∪ F_W) = S.biUnion (fun i => Bset8 (F i)) := by
              intro S; ext b; simp only [Bset8, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_biUnion]
              exact ⟨fun h => h.resolve_right (hBFW_empty b), Or.inl⟩
            have hA_in_D : ∀ i : K, (Bset8 (F i)).Nonempty → vA 8 ∈ D_anc i := by
              rintro i ⟨b, hb⟩
              have hbFi : vB b ∈ F i := (Finset.mem_filter.mp hb).2
              have hmem : vA 8 ∈ D_anc i ∪ I i := hdep_Fi i (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
                simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨vB b, hbFi, (d8_dir_iff9 (vA 8) (vB b)).mpr (Or.inl ⟨rfl, b, rfl⟩)⟩), hAM⟩)
              exact (Finset.mem_union.mp hmem).resolve_right (Finset.disjoint_left.mp (hIA_I i) hAIA)
            let B_true : ((K → Bool) × Bool) → Finset (Fin 8) := fun st =>
              (Finset.univ.filter (fun i => st.1 i = true)).biUnion (fun i => Bset8 (F i))
            let val3 : ((K → Bool) × Bool) → ℕ := fun st =>
              ((∑ b ∈ B_true st, w8Nat b) + if st.2 then 2 else 0) % 3
            have hB_disj : ∀ i j : K, i ≠ j → Disjoint (Bset8 (F i)) (Bset8 (F j)) := fun i j hij =>
              Finset.disjoint_left.mpr fun b hbi hbj =>
                Finset.disjoint_left.mp (hF_F i j hij) (Finset.mem_filter.mp hbi).2 (Finset.mem_filter.mp hbj).2
            have hval3_step : ∀ {st₁ st₂}, FullSwapStep ℱ st₁ st₂ → (val3 st₁ = 2 ↔ val3 st₂ = 2) := by
              rintro st₁ st₂ ⟨S, hS, hmatch, hw2, hs2⟩
              set BS := S.biUnion (fun i => Bset8 (F i))
              have hBSF : BS ∈ F8_L9 := by simpa [BS, hBS_eq S] using (hS_cl3 S hS).2.2
              by_cases hBSuniv : BS = Finset.univ
              · cases hst2 : st₁.2
                · have hB1 : B_true st₁ = ∅ := by
                    ext b; simp only [B_true, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
                    rintro ⟨i, hi1, hbi⟩
                    rcases Finset.mem_biUnion.mp (hBSuniv ▸ Finset.mem_univ b) with ⟨j, hjS, hbj⟩
                    have hij : i = j := by by_contra hne; exact Finset.disjoint_left.mp (hB_disj i j hne) hbi hbj
                    subst hij; exact Bool.false_ne_true (((hmatch i hjS).trans hst2).symm.trans hi1)
                  have hB2 : B_true st₂ = Finset.univ := Finset.eq_univ_iff_forall.mpr fun b => by
                    rcases Finset.mem_biUnion.mp (hBSuniv ▸ Finset.mem_univ b) with ⟨i, hiS, hbi⟩
                    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [hs2]; simp [hiS, hst2]⟩, hbi⟩
                  have hv1 : val3 st₁ = 0 := by dsimp only [val3]; rw [hB1, hst2]; simp
                  have hv2 : val3 st₂ = 1 := by dsimp only [val3]; rw [hB2, hw2, hst2, w8Nat_univ]; decide
                  rw [hv1, hv2]; decide
                · have hB1 : B_true st₁ = Finset.univ := Finset.eq_univ_iff_forall.mpr fun b => by
                    rcases Finset.mem_biUnion.mp (hBSuniv ▸ Finset.mem_univ b) with ⟨i, hiS, hbi⟩
                    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hmatch i hiS).trans hst2⟩, hbi⟩
                  have hB2 : B_true st₂ = ∅ := by
                    ext b; simp only [B_true, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
                    rintro ⟨i, hi2, hbi⟩
                    rcases Finset.mem_biUnion.mp (hBSuniv ▸ Finset.mem_univ b) with ⟨j, hjS, hbj⟩
                    have hij : i = j := by by_contra hne; exact Finset.disjoint_left.mp (hB_disj i j hne) hbi hbj
                    subst hij; rw [hs2] at hi2; simp [hjS, hst2] at hi2
                  have hv1 : val3 st₁ = 1 := by dsimp only [val3]; rw [hB1, hst2, w8Nat_univ]; decide
                  have hv2 : val3 st₂ = 0 := by dsimp only [val3]; rw [hB2, hw2, hst2]; simp
                  rw [hv1, hv2]; decide
              · have hmod1 : (∑ b ∈ BS, w8Nat b) % 3 = 1 := w8Nat_proper BS hBSF hBSuniv
                have heq : val3 st₁ = val3 st₂ := by
                  cases hst2 : st₁.2
                  · have hset : B_true st₂ = B_true st₁ ∪ BS := by
                      ext b; simp only [B_true, BS, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
                      constructor
                      · rintro ⟨i, hi2, hbi⟩; rw [hs2] at hi2
                        by_cases hiS : i ∈ S
                        · exact Or.inr ⟨i, hiS, hbi⟩
                        · simp only [hiS, ↓reduceIte] at hi2; exact Or.inl ⟨i, hi2, hbi⟩
                      · rintro (⟨i, hi1, hbi⟩ | ⟨i, hiS, hbi⟩)
                        · refine ⟨i, ?_, hbi⟩; rw [hs2]; by_cases hiS : i ∈ S <;> simp [hiS, hst2, hi1]
                        · exact ⟨i, by rw [hs2]; simp [hiS, hst2], hbi⟩
                    have hdj : Disjoint (B_true st₁) BS := Finset.disjoint_left.mpr fun b hb1 hbS => by
                      rcases Finset.mem_biUnion.mp hb1 with ⟨i, hi1, hbi⟩
                      rcases Finset.mem_biUnion.mp hbS with ⟨j, hjS, hbj⟩
                      have hij : i = j := by by_contra hne; exact Finset.disjoint_left.mp (hB_disj i j hne) hbi hbj
                      subst hij; exact Bool.false_ne_true (((hmatch i hjS).trans hst2).symm.trans (Finset.mem_filter.mp hi1).2)
                    dsimp only [val3]; rw [hset, Finset.sum_union hdj, hw2, hst2]
                    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]; omega
                  · have hsub : BS ⊆ B_true st₁ := fun b hbS => by
                      rcases Finset.mem_biUnion.mp hbS with ⟨i, hiS, hbi⟩
                      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hmatch i hiS).trans hst2⟩, hbi⟩
                    have hset : B_true st₂ = B_true st₁ \ BS := by
                      ext b; simp only [B_true, BS, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
                      constructor
                      · rintro ⟨i, hi2, hbi⟩; rw [hs2] at hi2
                        by_cases hiS : i ∈ S
                        · simp [hiS, hst2] at hi2
                        · simp only [hiS, ↓reduceIte] at hi2
                          refine ⟨⟨i, hi2, hbi⟩, ?_⟩
                          rintro ⟨j, hjS, hbj⟩
                          have hij : i = j := by by_contra hne; exact Finset.disjoint_left.mp (hB_disj i j hne) hbi hbj
                          exact hiS (hij ▸ hjS)
                      · rintro ⟨⟨i, hi1, hbi⟩, hnotS⟩
                        exact ⟨i, by rw [hs2]; simp [show i ∉ S from fun hiS => hnotS ⟨i, hiS, hbi⟩, hi1], hbi⟩
                    have hsum_add : (∑ b ∈ B_true st₁ \ BS, w8Nat b) + (∑ b ∈ BS, w8Nat b) = ∑ b ∈ B_true st₁, w8Nat b :=
                      Finset.sum_sdiff hsub
                    dsimp only [val3]; rw [hset, hw2, hst2]
                    simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]; omega
                rw [heq]
            have hval3_ne2_gen : ∀ {st₁ st₂}, Relation.ReflTransGen (FullSwapStep ℱ) st₁ st₂ →
                (val3 st₁ = 2 ↔ val3 st₂ = 2) := by
              intro st₁ st₂ hp; induction hp with
              | refl => rfl
              | tail _ hst ih' => exact ih'.trans (hval3_step hst)
            rcases hpath with ⟨w₀, Ps, _, _, _, hPsJ, hFull, hMS⟩
            have hFull_ne2 : val3 (fun i => decide (i ∈ Ps.biUnion id), w₀) ≠ 2 := by
              have h0 : val3 (fun _ => false, false) = 0 := by
                have hBe : B_true (fun _ => false, false) = ∅ := by ext b; simp [B_true]
                simp [val3, hBe]
              intro h2; have := (hval3_ne2_gen hFull).mpr h2; rw [h0] at this; exact absurd this (by decide)
            set BJ := J.biUnion (fun i => Bset8 (F i))
            set BPs := (Ps.biUnion id).biUnion (fun i => Bset8 (F i))
            have hB_dec : ∀ (T : Finset K) (w : Bool),
                B_true (fun i => decide (i ∈ T), w) = T.biUnion (fun i => Bset8 (F i)) := fun T w => by ext b; simp [B_true]
            by_cases hBJ0 : BJ = ∅
            · have hB_eq : B_true (fun i => decide (i ∈ Ps.biUnion id ∪ J), w₀) =
                  B_true (fun i => decide (i ∈ Ps.biUnion id), w₀) := by
                rw [hB_dec, hB_dec, Finset.union_biUnion, show J.biUnion (fun i => Bset8 (F i)) = ∅ from hBJ0, Finset.union_empty]
              have hstart_ne2 : val3 (fun i => decide (i ∈ Ps.biUnion id ∪ J), w₀) ≠ 2 := by
                simpa only [val3, hB_eq] using hFull_ne2
              have hend_ne2 : val3 (fun i => decide (i ∈ J), true) ≠ 2 :=
                fun h2 => hstart_ne2 ((hval3_ne2_gen (fullPath_of_multiSplitPath9 hMS)).mpr h2)
              have hend_eq2 : val3 (fun i => decide (i ∈ J), true) = 2 := by
                dsimp only [val3]; rw [hB_dec, show J.biUnion (fun i => Bset8 (F i)) = ∅ from hBJ0]; simp
              exact hend_ne2 hend_eq2
            · by_cases hBJuniv : BJ = Finset.univ
              · have hBPs0 : BPs = ∅ := by
                  ext b; simp only [BPs, Finset.mem_biUnion, Finset.notMem_empty, iff_false]
                  rintro ⟨i, hiPs, hbi⟩
                  rcases Finset.mem_biUnion.mp (hBJuniv ▸ Finset.mem_univ b) with ⟨j, hjJ, hbj⟩
                  have hij : i = j := by by_contra hne; exact Finset.disjoint_left.mp (hB_disj i j hne) hbi hbj
                  subst hij; rcases hiPs with ⟨S, hSPs, hiS⟩
                  exact Finset.disjoint_left.mp (hPsJ S hSPs) hiS hjJ
                cases w₀
                · have hstart_eq2 : val3 (fun i => decide (i ∈ Ps.biUnion id ∪ J), false) = 2 := by
                    have hBu : B_true (fun i => decide (i ∈ Ps.biUnion id ∪ J), false) = Finset.univ := by
                      rw [hB_dec, Finset.union_biUnion, show J.biUnion (fun i => Bset8 (F i)) = Finset.univ from hBJuniv,
                        Finset.union_eq_right.mpr (Finset.subset_univ _)]
                    dsimp only [val3]; rw [hBu, w8Nat_univ]; simp
                  have hend_eq2 := (hval3_ne2_gen (fullPath_of_multiSplitPath9 hMS)).mp hstart_eq2
                  have hend_eq1 : val3 (fun i => decide (i ∈ J), true) = 1 := by
                    dsimp only [val3]; rw [hB_dec, show J.biUnion (fun i => Bset8 (F i)) = Finset.univ from hBJuniv, w8Nat_univ]; simp
                  rw [hend_eq1] at hend_eq2; exact absurd hend_eq2 (by decide)
                · exact hFull_ne2 (by dsimp only [val3]; rw [hB_dec, show (Ps.biUnion id).biUnion (fun i => Bset8 (F i)) = ∅ from hBPs0]; simp)
              · have hMS_const : ∀ {st₁ st₂}, Relation.ReflTransGen (MultiSplitSwapStep D_anc J ℱ) st₁ st₂ →
                    val3 st₁ = val3 st₂ := by
                  intro st₁ st₂ hp; induction hp with
                  | refl => rfl
                  | @tail b c _ hst ih' =>
                    rcases hst with ⟨S, hS, hcompat, hmatch, hw2, hs2⟩
                    have hnotUniv : S.biUnion (fun i => Bset8 (F i)) ≠ Finset.univ := by
                      intro hSu
                      obtain ⟨b1, hb1⟩ := Finset.nonempty_iff_ne_empty.mpr hBJ0
                      rcases Finset.mem_biUnion.mp hb1 with ⟨i1, hi1J, hbi1⟩
                      rcases Finset.mem_biUnion.mp (hSu ▸ Finset.mem_univ b1) with ⟨i1', hi1'S, hbi1'⟩
                      have heq1 : i1 = i1' := by by_contra hne; exact Finset.disjoint_left.mp (hB_disj i1 i1' hne) hbi1 hbi1'
                      subst heq1
                      have hne2 : (Finset.univ \ BJ).Nonempty := by
                        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
                        apply hBJuniv; ext x; simp only [Finset.mem_univ, iff_true]
                        by_contra hnb; exact Finset.notMem_empty x (he ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnb⟩)
                      obtain ⟨b2, hb2⟩ := hne2
                      have hb2NotJ : b2 ∉ BJ := (Finset.mem_sdiff.mp hb2).2
                      rcases Finset.mem_biUnion.mp (hSu ▸ Finset.mem_univ b2) with ⟨i2, hi2S, hbi2⟩
                      have hi2NotJ : i2 ∉ J := fun h => hb2NotJ (Finset.mem_biUnion.mpr ⟨i2, h, hbi2⟩)
                      have hA1 : vA 8 ∈ (S ∩ J).biUnion D_anc :=
                        Finset.mem_biUnion.mpr ⟨i1, Finset.mem_inter.mpr ⟨hi1'S, hi1J⟩, hA_in_D i1 ⟨b1, hbi1⟩⟩
                      have hA2 : vA 8 ∈ (S \ J).biUnion D_anc :=
                        Finset.mem_biUnion.mpr ⟨i2, Finset.mem_sdiff.mpr ⟨hi2S, hi2NotJ⟩, hA_in_D i2 ⟨b2, hbi2⟩⟩
                      exact Finset.disjoint_left.mp hcompat hA1 hA2
                    have hmod1 : (∑ x ∈ S.biUnion (fun i => Bset8 (F i)), w8Nat x) % 3 = 1 :=
                      w8Nat_proper _ (by simpa [hBS_eq S] using (hS_cl3 S hS).2.2) hnotUniv
                    have hstep : val3 b = val3 c := by
                      cases hst2 : b.2
                      · have hset : B_true c = B_true b ∪ S.biUnion (fun i => Bset8 (F i)) := by
                          ext x; simp only [B_true, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
                          constructor
                          · rintro ⟨i, hi2, hbi⟩; rw [hs2] at hi2
                            by_cases hiS : i ∈ S
                            · exact Or.inr ⟨i, hiS, hbi⟩
                            · simp only [hiS, ↓reduceIte] at hi2; exact Or.inl ⟨i, hi2, hbi⟩
                          · rintro (⟨i, hi1, hbi⟩ | ⟨i, hiS, hbi⟩)
                            · refine ⟨i, ?_, hbi⟩; rw [hs2]; by_cases hiS : i ∈ S <;> simp [hiS, hst2, hi1]
                            · exact ⟨i, by rw [hs2]; simp [hiS, hst2], hbi⟩
                        have hdj : Disjoint (B_true b) (S.biUnion (fun i => Bset8 (F i))) := Finset.disjoint_left.mpr fun x hx1 hxS => by
                          rcases Finset.mem_biUnion.mp hx1 with ⟨i, hi1, hbi⟩
                          rcases Finset.mem_biUnion.mp hxS with ⟨j, hjS, hbj⟩
                          have hij : i = j := by by_contra hne; exact Finset.disjoint_left.mp (hB_disj i j hne) hbi hbj
                          subst hij; exact Bool.false_ne_true (((hmatch i hjS).trans hst2).symm.trans (Finset.mem_filter.mp hi1).2)
                        dsimp only [val3]; rw [hset, Finset.sum_union hdj, hw2, hst2]
                        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]; omega
                      · have hsub : S.biUnion (fun i => Bset8 (F i)) ⊆ B_true b := fun x hxS => by
                          rcases Finset.mem_biUnion.mp hxS with ⟨i, hiS, hbi⟩
                          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hmatch i hiS).trans hst2⟩, hbi⟩
                        have hset : B_true c = B_true b \ S.biUnion (fun i => Bset8 (F i)) := by
                          ext x; simp only [B_true, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
                          constructor
                          · rintro ⟨i, hi2, hbi⟩; rw [hs2] at hi2
                            by_cases hiS : i ∈ S
                            · simp [hiS, hst2] at hi2
                            · simp only [hiS, ↓reduceIte] at hi2
                              refine ⟨⟨i, hi2, hbi⟩, ?_⟩
                              rintro ⟨j, hjS, hbj⟩
                              have hij : i = j := by by_contra hne; exact Finset.disjoint_left.mp (hB_disj i j hne) hbi hbj
                              exact hiS (hij ▸ hjS)
                          · rintro ⟨⟨i, hi1, hbi⟩, hnotS⟩
                            exact ⟨i, by rw [hs2]; simp [show i ∉ S from fun hiS => hnotS ⟨i, hiS, hbi⟩, hi1], hbi⟩
                        have hsum_add : (∑ x ∈ B_true b \ S.biUnion (fun i => Bset8 (F i)), w8Nat x) +
                            (∑ x ∈ S.biUnion (fun i => Bset8 (F i)), w8Nat x) = ∑ x ∈ B_true b, w8Nat x :=
                          Finset.sum_sdiff hsub
                        dsimp only [val3]; rw [hset, hw2, hst2]
                        simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]; omega
                    exact ih'.trans hstep
                have hms_eq := hMS_const hMS
                have hdj_Ps_J : Disjoint BPs BJ := Finset.disjoint_left.mpr fun b hb1 hb2 => by
                  rcases Finset.mem_biUnion.mp hb1 with ⟨i, hiPs, hbi⟩
                  rcases Finset.mem_biUnion.mp hb2 with ⟨j, hjJ, hbj⟩
                  have hij : i = j := by by_contra hne; exact Finset.disjoint_left.mp (hB_disj i j hne) hbi hbj
                  subst hij; rcases Finset.mem_biUnion.mp hiPs with ⟨S, hSPs, hiS⟩
                  exact Finset.disjoint_left.mp (hPsJ S hSPs) hiS hjJ
                have hsum_u : (∑ b ∈ B_true (fun i => decide (i ∈ Ps.biUnion id ∪ J), w₀), w8Nat b) =
                    (∑ b ∈ BPs, w8Nat b) + (∑ b ∈ BJ, w8Nat b) := by
                  rw [hB_dec, Finset.union_biUnion]; exact Finset.sum_union hdj_Ps_J
                have hval_Ps : val3 (fun i => decide (i ∈ Ps.biUnion id), w₀) = 2 := by
                  dsimp only [val3] at hms_eq ⊢
                  rw [hsum_u, hB_dec J true] at hms_eq
                  rw [hB_dec (Ps.biUnion id) w₀]
                  dsimp only [BPs, BJ] at hms_eq
                  simp only [↓reduceIte] at hms_eq
                  omega
                exact hFull_ne2 hval_Ps
          have hX_eq : X_T = {vE 8} := by
            ext v; simp only [Finset.mem_singleton]
            constructor
            · intro hv; by_contra hvE
              obtain ⟨b, rfl⟩ := d8_mem_of_ne_AE9 (fun h => hNotAP (h ▸ hX_sub hv)) hvE
              rcases Finset.mem_union.mp (hF_part.symm ▸ hX_sub hv) with hbPK | hbFW
              · have hmem : vB b ∈ PK \ I_A := Finset.mem_sdiff.mpr ⟨hbPK, hX_not_IA _ hv⟩
                rcases ihK with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
                · rw [h1] at hmem; exact Finset.notMem_empty _ hmem
                · exact hNotAP (hF_part ▸ Finset.mem_union_left F_W (d8_vA_mem_P_of_ancIn9 hanc))
                · rw [h3, Finset.mem_singleton] at hmem; fin_cases b <;> exact absurd hmem (by decide)
              · have hmem : vB b ∈ (S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W) :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hbFW, hX_not_SIW S₀ _ hv⟩
                rw [(hS_cl3 S₀ hS₀).1, Finset.mem_singleton] at hmem; fin_cases b <;> exact absurd hmem (by decide)
            · rintro rfl; exact hE
          have hBPK_empty : ∀ b : Fin 8, vB b ∉ PK := fun b hbPK => by
            have hEnotPK : vE 8 ∉ PK := Finset.disjoint_right.mp hPK_disj_FW hEFW
            have hPK_sub_IA : PK \ I_A = ∅ := by
              rcases ihK with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
              · exact h1
              · exact False.elim (hNotAP (hF_part ▸ Finset.mem_union_left F_W (d8_vA_mem_P_of_ancIn9 hanc)))
              · exfalso; have : vE 8 ∈ PK \ I_A := by rw [h3]; simp
                exact hEnotPK (Finset.mem_sdiff.mp this).1
            have hbIA : vB b ∈ I_A := by
              by_contra hnotIA; exact Finset.notMem_empty (vB b) (hPK_sub_IA ▸ Finset.mem_sdiff.mpr ⟨hbPK, hnotIA⟩)
            have hmem : vB b ∈ Iall ∪ I_W := hdep_FW (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
              simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨vE 8, hEFW, (d8_dir_iff9 (vB b) (vE 8)).mpr (Or.inr ⟨⟨b, rfl⟩, rfl⟩)⟩), hIA_sub_M hbIA⟩)
            rcases Finset.mem_union.mp hmem with hIall | hIW
            · exact Finset.disjoint_left.mp hIA_disj_Iall hbIA hIall
            · exact Finset.disjoint_left.mp hIA_IW hbIA hIW
          have hBP_eq : Bset8 P_T = Bset8 (S₀.biUnion F ∪ F_W) := by
            ext b; simp only [Bset8, Finset.mem_filter, Finset.mem_univ, true_and, ← hF_part, Finset.mem_union]
            constructor
            · rintro (hbPK | hbFW)
              · exact absurd hbPK (hBPK_empty b)
              · exact Or.inr hbFW
            · rintro (hbSF | hbFW)
              · exact Or.inl (Finset.mem_union_right F_A
                  (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S₀) hbSF))
              · exact Or.inr hbFW
          right; right; exact ⟨hX_eq, hNotAP, by rw [hBP_eq]; exact (hS_cl3 S₀ hS₀).2.2⟩
      · right; left; refine ⟨hAnot, hE, ?_⟩
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hX0
        obtain ⟨b, rfl⟩ := d8_mem_of_ne_AE9 (fun h => hAnot (h ▸ hx)) (fun h => hE (h ▸ hx))
        have hAP : vA 8 ∈ P_T := by
          rcases Finset.mem_union.mp (hF_part.symm ▸ hX_sub hx) with hbPK | hbFW
          · have hmem : vB b ∈ PK \ I_A := Finset.mem_sdiff.mpr ⟨hbPK, hX_not_IA _ hx⟩
            rcases ihK with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
            · rw [h1] at hmem; exact False.elim (Finset.notMem_empty _ hmem)
            · exact hF_part ▸ Finset.mem_union_left F_W (d8_vA_mem_P_of_ancIn9 hanc)
            · rw [h3, Finset.mem_singleton] at hmem; fin_cases b <;> exact absurd hmem (by decide)
          · have hih := ihX S₀ hS₀; unfold Inv9 at hih; rw [hIntX] at hih
            have hmem : vB b ∈ (S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W) :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hbFW, hX_not_SIW S₀ _ hx⟩
            rcases hih with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
            · rw [h1] at hmem; exact False.elim (Finset.notMem_empty _ hmem)
            · exact hF_part ▸ by
                rcases Finset.mem_union.mp (d8_vA_mem_P_of_ancIn9 hanc) with hSF | hFW
                · exact Finset.mem_union_left F_W (Finset.mem_union_right F_A
                    (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S₀) hSF))
                · exact Finset.mem_union_right _ hFW
            · rw [h3, Finset.mem_singleton] at hmem; fin_cases b <;> exact absurd hmem (by decide)
        simpa [hIntT] using d8_vA_mem_ancIn_of_vB9 hAP (Finset.mem_inter.mpr ⟨hx, hX_sub hx⟩)
  | @tnCyclicTNGenInv L hL X_T P_T F I 𝒜 hX_sub hFp hFdisj _ hIp hIdisj hIsub hDep h𝒜_bounds _ hDeriv ihA =>
    have hIntT : X_T ∩ P_T = X_T := Finset.inter_eq_left.mpr hX_sub
    unfold Inv9; rw [hIntT]
    have hIntA : ∀ a : Fin (L + 1) × ℕ,
        (cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2) ∩ cyclicArcF F a.1 a.2 =
        cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2 := fun _ => Finset.inter_eq_left.mpr Finset.sdiff_subset
    have hArcF_eq : ∀ a : Fin (L + 1) × ℕ, cyclicArcF F a.1 a.2 = (arcIndices9 L a.1 a.2).biUnion F := fun _ => rfl
    have hArcF_sub : ∀ a : Fin (L + 1) × ℕ, cyclicArcF F a.1 a.2 ⊆ P_T := fun a =>
      hFp ▸ Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ _)
    have hmem_Xa : ∀ {a : Fin (L + 1) × ℕ} {v : Fin 10} {s : Fin (L + 1)},
        v ∈ X_T → v ∈ F s → s ∈ arcIndices9 L a.1 a.2 →
        v ∈ cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2 := fun hvX hvs hsA =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨_, hsA, hvs⟩, fun hvI => by
        rcases Finset.mem_biUnion.mp hvI with ⟨q, _, hvq⟩
        exact (Finset.mem_sdiff.mp (hIp ▸ Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, hvq⟩)).2 hvX⟩
    have hne_succ : ∀ s : Fin (L + 1), s ≠ s + 1 := fun s h => by
      have h0 : (0 : Fin (L + 1)) = 1 := by simpa using congrArg (fun x => x - s) h
      have hval := congrArg Fin.val h0
      have h1 : (1 : Fin (L + 1)).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L + 1)]
      rw [Fin.val_zero, h1] at hval; exact Nat.zero_ne_one hval
    have hne_sub1 : ∀ s : Fin (L + 1), s - 1 ≠ s := fun s h => hne_succ (s - 1) (by rw [sub_add_cancel]; exact h)
    have hAnot : vA 8 ∉ X_T := by
      intro hAX
      rcases Finset.mem_biUnion.mp (hFp.symm ▸ hX_sub hAX) with ⟨sA, _, hsA⟩
      obtain ⟨a, ha, hsAa⟩ := cycleDeriv_exists_mem9 h𝒜_bounds hDeriv sA
      exact vA8_not_mem_of_Inv9 (ihA a ha) (by rw [hIntA]; exact hmem_Xa hAX hsA hsAa)
    by_cases hX0 : X_T = ∅
    · exact Or.inl hX0
    · by_cases hE : vE 8 ∈ X_T
      · rcases Finset.mem_biUnion.mp (hFp.symm ▸ hX_sub hE) with ⟨rE, _, hrE⟩
        have hArc_rE_cl3 : ∀ a ∈ 𝒜, rE ∈ arcIndices9 L a.1 a.2 →
            cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2 = {vE 8} ∧
            vA 8 ∉ cyclicArcF F a.1 a.2 ∧ Bset8 (cyclicArcF F a.1 a.2) ∈ F8_L9 := by
          intro a ha hrEa
          have hih := ihA a ha; unfold Inv9 at hih; rw [hIntA] at hih
          have hEa := hmem_Xa hE hrE hrEa
          rcases hih with h1 | ⟨_, hEno, _⟩ | h3
          · rw [h1] at hEa; exact False.elim (Finset.notMem_empty _ hEa)
          · exact False.elim (hEno hEa)
          · exact h3
        have hNotAP : vA 8 ∉ P_T := by
          intro hAP
          rcases Finset.mem_biUnion.mp (hFp.symm ▸ hAP) with ⟨sA, _, hsA⟩
          have hsA_uniq : ∀ s, vA 8 ∈ F s → s = sA := fun s hs => by
            by_contra hne; exact Finset.disjoint_left.mp (hFdisj s sA hne) hs hsA
          have hAM : vA 8 ∈ P_T \ X_T := Finset.mem_sdiff.mpr ⟨hAP, hAnot⟩
          rcases Finset.mem_biUnion.mp (hIp.symm ▸ hAM) with ⟨q, _, hAq⟩
          have hq_uniq : ∀ q', vA 8 ∈ I q' → q' = q := fun q' hq' => by
            by_contra hne; exact Finset.disjoint_left.mp (hIdisj q' q hne) hq' hAq
          have hsub_q : I q ⊆ F (q - 1) ∪ F q := by have := hIsub (q - 1); rwa [sub_add_cancel] at this
          have hsA_q : sA = q - 1 ∨ sA = q := by
            rcases Finset.mem_union.mp (hsub_q hAq) with h1 | h2
            · exact Or.inl (hsA_uniq (q - 1) h1).symm
            · exact Or.inr (hsA_uniq q h2).symm
          let s_other : Fin (L + 1) := if sA = q then q - 1 else q
          have hsA_ne_other : sA ≠ s_other := by
            rcases hsA_q with h1 | h2
            · simp [s_other, show sA ≠ q from h1 ▸ hne_sub1 q]
            · simp only [s_other, h2, ↓reduceIte]; exact (hne_sub1 q).symm
          have hpair_eq : ∀ s : Fin (L + 1), (s = q - 1 ∨ s = q) ↔ (s = sA ∨ s = s_other) := fun s => by
            rcases hsA_q with h1 | h2
            · have hso : s_other = q := by simp [s_other, show sA ≠ q from h1 ▸ hne_sub1 q]
              rw [h1, hso]
            · simp only [s_other, h2, ↓reduceIte]; tauto
          have hFactA : ∀ a ∈ 𝒜, rE ∈ arcIndices9 L a.1 a.2 →
              sA ∉ arcIndices9 L a.1 a.2 ∧ s_other ∈ arcIndices9 L a.1 a.2 ∧
              ∃ b₁ : Fin 8, vB b₁ ∈ F s_other ∧ vB b₁ ∉ X_T := by
            intro a ha hrEa
            have hcl3 := hArc_rE_cl3 a ha hrEa
            have hsAn : sA ∉ arcIndices9 L a.1 a.2 := fun hsAa => hcl3.2.1 (Finset.mem_biUnion.mpr ⟨sA, hsAa, hsA⟩)
            obtain ⟨b₁, hb₁Pa⟩ := d8_Bset8_nonempty_of_F8_L9 hcl3.2.2
            rcases Finset.mem_biUnion.mp hb₁Pa with ⟨u₁, hu₁a, hb₁u₁⟩
            have hAq_dep : vA 8 ∈ I u₁ ∪ I (u₁ + 1) := hDep u₁ (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
              simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨vB b₁, hb₁u₁, (d8_dir_iff9 (vA 8) (vB b₁)).mpr (Or.inl ⟨rfl, b₁, rfl⟩)⟩), hAM⟩)
            have hu₁_pair : u₁ = q - 1 ∨ u₁ = q := by
              rcases Finset.mem_union.mp hAq_dep with h1 | h2
              · exact Or.inr (hq_uniq u₁ h1)
              · exact Or.inl (by rw [← hq_uniq (u₁ + 1) h2, add_sub_cancel_right])
            have hu₁_eq : u₁ = s_other := ((hpair_eq u₁).mp hu₁_pair).resolve_left fun h => hsAn (h ▸ hu₁a)
            subst hu₁_eq
            have hb₁NotX : vB b₁ ∉ X_T := fun hX => by
              have hmem := hmem_Xa hX hb₁u₁ hu₁a
              rw [hcl3.1, Finset.mem_singleton] at hmem; fin_cases b₁ <;> exact absurd hmem (by decide)
            exact ⟨hsAn, hu₁a, b₁, hb₁u₁, hb₁NotX⟩
          have hFactB : ∀ a ∈ 𝒜, sA ∈ arcIndices9 L a.1 a.2 →
              s_other ∈ arcIndices9 L a.1 a.2 ∧ rE ∉ arcIndices9 L a.1 a.2 := by
            intro a ha hsAa
            have hAPa : vA 8 ∈ cyclicArcF F a.1 a.2 := Finset.mem_biUnion.mpr ⟨sA, hsAa, hsA⟩
            have hAIa : vA 8 ∈ cyclicArcI I a.1 a.2 := by
              by_contra hnotI; exact vA8_not_mem_of_Inv9 (ihA a ha) (by rw [hIntA]; exact Finset.mem_sdiff.mpr ⟨hAPa, hnotI⟩)
            rcases Finset.mem_biUnion.mp hAIa with ⟨q', hq'int, hAq'⟩
            have hq'eq : q' = q := hq_uniq q' hAq'; subst hq'eq
            have ⟨hq1, hq2⟩ := mem_arcIndices_of_internal9 hq'int
            have hoth : s_other ∈ arcIndices9 L a.1 a.2 := by
              rcases (hpair_eq s_other).mpr (Or.inr rfl) with h1 | h2
              · exact h1 ▸ hq1
              · exact h2 ▸ hq2
            exact ⟨hoth, fun hrEa => (hFactA a ha hrEa).1 hsAa⟩
          obtain ⟨a_sA, ha_sA, hsA_in⟩ := cycleDeriv_exists_mem9 h𝒜_bounds hDeriv sA
          have hsA_ne_rE : sA ≠ rE := fun h => (hFactB a_sA ha_sA hsA_in).2 (h ▸ hsA_in)
          have hoth_ne_rE : s_other ≠ rE := fun h => (hFactB a_sA ha_sA hsA_in).2 (h ▸ (hFactB a_sA ha_sA hsA_in).1)
          obtain ⟨a_rE, ha_rE, hrE_in⟩ := cycleDeriv_exists_mem9 h𝒜_bounds hDeriv rE
          obtain ⟨_, _, b₁, hb₁oth, hb₁NotX⟩ := hFactA a_rE ha_rE hrE_in
          have hb₁M : vB b₁ ∈ P_T \ X_T :=
            Finset.mem_sdiff.mpr ⟨hFp ▸ Finset.mem_biUnion.mpr ⟨s_other, Finset.mem_univ _, hb₁oth⟩, hb₁NotX⟩
          rcases Finset.mem_biUnion.mp (hIp.symm ▸ hb₁M) with ⟨qB, _, hb₁qB⟩
          have hqB_uniq : ∀ q', vB b₁ ∈ I q' → q' = qB := fun q' hq' => by
            by_contra hne; exact Finset.disjoint_left.mp (hIdisj q' qB hne) hq' hb₁qB
          have hqB_rE : qB = rE ∨ qB = rE + 1 := by
            have hdep := hDep rE (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
              simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨vE 8, hrE, (d8_dir_iff9 (vB b₁) (vE 8)).mpr (Or.inr ⟨⟨b₁, rfl⟩, rfl⟩)⟩), hb₁M⟩)
            rcases Finset.mem_union.mp hdep with h1 | h2
            · exact Or.inl (hqB_uniq rE h1).symm
            · exact Or.inr (hqB_uniq (rE + 1) h2).symm
          have hFactC : ∀ a ∈ 𝒜, s_other ∈ arcIndices9 L a.1 a.2 →
              sA ∈ arcIndices9 L a.1 a.2 ∨ rE ∈ arcIndices9 L a.1 a.2 := by
            intro a ha hotha; by_contra hnor; push Not at hnor
            have hb₁Pa : vB b₁ ∈ cyclicArcF F a.1 a.2 := Finset.mem_biUnion.mpr ⟨s_other, hotha, hb₁oth⟩
            have hb₁Ia : vB b₁ ∈ cyclicArcI I a.1 a.2 := by
              by_contra hnotI
              have hih := ihA a ha; unfold Inv9 at hih; rw [hIntA] at hih
              have hmem := Finset.mem_sdiff.mpr ⟨hb₁Pa, hnotI⟩
              rcases hih with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
              · rw [h1] at hmem; exact Finset.notMem_empty _ hmem
              · rcases Finset.mem_biUnion.mp (d8_vA_mem_P_of_ancIn9 hanc) with ⟨s', hs'a, hAs'⟩
                exact hnor.1 (hsA_uniq s' hAs' ▸ hs'a)
              · rw [h3, Finset.mem_singleton] at hmem; fin_cases b₁ <;> exact absurd hmem (by decide)
            rcases Finset.mem_biUnion.mp hb₁Ia with ⟨q', hq'int, hb₁q'⟩
            have hq'eq : q' = qB := hqB_uniq q' hb₁q'; subst hq'eq
            have ⟨hqB1, hqB2⟩ := mem_arcIndices_of_internal9 hq'int
            rcases hqB_rE with rfl | rfl
            · exact hnor.2 hqB2
            · exact hnor.2 (by simpa using hqB1)
          let U3 : Finset (Fin (L + 1)) := {sA, s_other, rE}
          have hU3card : U3.card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hoth_ne_rE]
            · simp [hsA_ne_other, hsA_ne_rE]
          obtain ⟨a, ha, hodd⟩ := cycleDeriv_exists_odd_inter9 h𝒜_bounds hDeriv U3 (by rw [hU3card]; decide)
          set W := U3 ∩ arcIndices9 L a.1 a.2
          by_cases h1 : sA ∈ arcIndices9 L a.1 a.2
          · have ⟨h2, h3⟩ := hFactB a ha h1
            have hW : W = {sA, s_other} := by
              ext x; simp only [W, U3, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl, hx⟩; exact Or.inl rfl; exact Or.inr rfl; exact absurd hx h3
              · rintro (rfl | rfl); exact ⟨Or.inl rfl, h1⟩; exact ⟨Or.inr (Or.inl rfl), h2⟩
            rw [hW, Finset.card_pair hsA_ne_other] at hodd; exact absurd hodd (by decide)
          · by_cases h3 : rE ∈ arcIndices9 L a.1 a.2
            · have h2 := (hFactA a ha h3).2.1
              have hW : W = {s_other, rE} := by
                ext x; simp only [W, U3, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl | rfl, hx⟩; exact absurd hx h1; exact Or.inl rfl; exact Or.inr rfl
                · rintro (rfl | rfl); exact ⟨Or.inr (Or.inl rfl), h2⟩; exact ⟨Or.inr (Or.inr rfl), h3⟩
              rw [hW, Finset.card_pair hoth_ne_rE] at hodd; exact absurd hodd (by decide)
            · have h2 : s_other ∉ arcIndices9 L a.1 a.2 := fun h => by
                rcases hFactC a ha h with hA' | hE'; exact h1 hA'; exact h3 hE'
              have hW : W = ∅ := by
                ext x; simp only [W, U3, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
                rintro ⟨rfl | rfl | rfl, hx⟩; exact h1 hx; exact h2 hx; exact h3 hx
              rw [hW, Finset.card_empty] at hodd; exact Nat.not_odd_zero hodd
        have hX_eq : X_T = {vE 8} := by
          ext v; simp only [Finset.mem_singleton]
          constructor
          · intro hv; by_contra hvE
            obtain ⟨b, rfl⟩ := d8_mem_of_ne_AE9 (fun h => hNotAP (h ▸ hX_sub hv)) hvE
            rcases Finset.mem_biUnion.mp (hFp.symm ▸ hX_sub hv) with ⟨sb, _, hsb⟩
            obtain ⟨a, ha, hsba⟩ := cycleDeriv_exists_mem9 h𝒜_bounds hDeriv sb
            have hih := ihA a ha; unfold Inv9 at hih; rw [hIntA] at hih
            have hmem := hmem_Xa hv hsb hsba
            rcases hih with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
            · rw [h1] at hmem; exact Finset.notMem_empty _ hmem
            · exact hNotAP (hArcF_sub a (d8_vA_mem_P_of_ancIn9 hanc))
            · rw [h3, Finset.mem_singleton] at hmem; fin_cases b <;> exact absurd hmem (by decide)
          · rintro rfl; exact hE
        have hB_near : ∀ (b : Fin 8) (s : Fin (L + 1)), vB b ∈ F s → s = rE - 1 ∨ s = rE ∨ s = rE + 1 := by
          intro b s hbs
          have hbM : vB b ∈ P_T \ X_T := Finset.mem_sdiff.mpr ⟨hFp ▸ Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hbs⟩, by
            rw [hX_eq, Finset.mem_singleton]; fin_cases b <;> decide⟩
          have hdep := hDep rE (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
            simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨vE 8, hrE, (d8_dir_iff9 (vB b) (vE 8)).mpr (Or.inr ⟨⟨b, rfl⟩, rfl⟩)⟩), hbM⟩)
          have hsub1 : I rE ⊆ F (rE - 1) ∪ F rE := by have := hIsub (rE - 1); rwa [sub_add_cancel] at this
          have huniq : ∀ t, vB b ∈ F t → s = t := fun t ht => by
            by_contra hne; exact Finset.disjoint_left.mp (hFdisj s t hne) hbs ht
          rcases Finset.mem_union.mp hdep with h1 | h2
          · rcases Finset.mem_union.mp (hsub1 h1) with h11 | h12
            · exact Or.inl (huniq _ h11)
            · exact Or.inr (Or.inl (huniq _ h12))
          · rcases Finset.mem_union.mp (hIsub rE h2) with h21 | h22
            · exact Or.inr (Or.inl (huniq _ h21))
            · exact Or.inr (Or.inr (huniq _ h22))
        have hNoB_without_rE : ∀ a ∈ 𝒜, rE ∉ arcIndices9 L a.1 a.2 → Bset8 (cyclicArcF F a.1 a.2) = ∅ := by
          intro a ha hrEn
          ext b; simp only [Bset8, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro hbPa
          have hbM : vB b ∈ P_T \ X_T := Finset.mem_sdiff.mpr ⟨hArcF_sub a hbPa, by
            rw [hX_eq, Finset.mem_singleton]; fin_cases b <;> decide⟩
          have hbIa : vB b ∈ cyclicArcI I a.1 a.2 := by
            by_contra hnotI
            have hih := ihA a ha; unfold Inv9 at hih; rw [hIntA] at hih
            have hmem := Finset.mem_sdiff.mpr ⟨hbPa, hnotI⟩
            rcases hih with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
            · rw [h1] at hmem; exact Finset.notMem_empty _ hmem
            · exact hNotAP (hArcF_sub a (d8_vA_mem_P_of_ancIn9 hanc))
            · rw [h3, Finset.mem_singleton] at hmem; fin_cases b <;> exact absurd hmem (by decide)
          rcases Finset.mem_biUnion.mp hbIa with ⟨q', hq'int, hbq'⟩
          have hdep := hDep rE (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
            simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨vE 8, hrE, (d8_dir_iff9 (vB b) (vE 8)).mpr (Or.inr ⟨⟨b, rfl⟩, rfl⟩)⟩), hbM⟩)
          have hq'rE : q' = rE ∨ q' = rE + 1 := by
            rcases Finset.mem_union.mp hdep with h1 | h2
            · left; by_contra hne; exact Finset.disjoint_left.mp (hIdisj q' rE hne) hbq' h1
            · right; by_contra hne; exact Finset.disjoint_left.mp (hIdisj q' (rE + 1) hne) hbq' h2
          have ⟨hq1, hq2⟩ := mem_arcIndices_of_internal9 hq'int
          rcases hq'rE with rfl | rfl
          · exact hrEn hq2
          · exact hrEn (by simpa using hq1)
        right; right; refine ⟨hX_eq, hNotAP, ?_⟩
        have hB_PT_union : Bset8 P_T = Bset8 (F (rE - 1)) ∪ Bset8 (F rE) ∪ Bset8 (F (rE + 1)) := by
          ext b; simp only [Bset8, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, ← hFp, Finset.mem_biUnion]
          constructor
          · rintro ⟨s, hbs⟩; rcases hB_near b s hbs with rfl | rfl | rfl
            · exact Or.inl (Or.inl hbs)
            · exact Or.inl (Or.inr hbs)
            · exact Or.inr hbs
          · rintro ((h1 | h2) | h3); exact ⟨rE - 1, h1⟩; exact ⟨rE, h2⟩; exact ⟨rE + 1, h3⟩
        have hB_arc_eq : ∀ a : Fin (L + 1) × ℕ,
            Bset8 (cyclicArcF F a.1 a.2) =
              (if rE - 1 ∈ arcIndices9 L a.1 a.2 then Bset8 (F (rE - 1)) else ∅) ∪
              (if rE ∈ arcIndices9 L a.1 a.2 then Bset8 (F rE) else ∅) ∪
              (if rE + 1 ∈ arcIndices9 L a.1 a.2 then Bset8 (F (rE + 1)) else ∅) := by
          intro a; ext b; simp only [Bset8, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hArcF_eq, Finset.mem_biUnion]
          constructor
          · rintro ⟨s, hsa, hbs⟩; rcases hB_near b s hbs with rfl | rfl | rfl
            · exact Or.inl (Or.inl (by simp [hsa, hbs]))
            · exact Or.inl (Or.inr (by simp [hsa, hbs]))
            · exact Or.inr (by simp [hsa, hbs])
          · rintro ((h1 | h2) | h3)
            · by_cases hm : rE - 1 ∈ arcIndices9 L a.1 a.2
              · simp only [hm, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at h1; exact ⟨rE - 1, hm, h1⟩
              · simp [hm] at h1
            · by_cases hm : rE ∈ arcIndices9 L a.1 a.2
              · simp only [hm, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at h2; exact ⟨rE, hm, h2⟩
              · simp [hm] at h2
            · by_cases hm : rE + 1 ∈ arcIndices9 L a.1 a.2
              · simp only [hm, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at h3; exact ⟨rE + 1, hm, h3⟩
              · simp [hm] at h3
        by_cases hBm : Bset8 (F (rE - 1)) = ∅
        · by_cases hBp : Bset8 (F (rE + 1)) = ∅
          · obtain ⟨a, ha, hrEa⟩ := cycleDeriv_exists_mem9 h𝒜_bounds hDeriv rE
            have hBeq : Bset8 P_T = Bset8 (cyclicArcF F a.1 a.2) := by rw [hB_PT_union, hB_arc_eq a, hBm, hBp]; simp [hrEa]
            rw [hBeq]; exact (hArc_rE_cl3 a ha hrEa).2.2
          · obtain ⟨a, ha, hpa⟩ := cycleDeriv_exists_mem9 h𝒜_bounds hDeriv (rE + 1)
            have hrEa : rE ∈ arcIndices9 L a.1 a.2 := by
              by_contra hrEn; obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hBp
              have hb' : b ∈ Bset8 (cyclicArcF F a.1 a.2) := by rw [hB_arc_eq a]; exact Finset.mem_union_right _ (by simp [hpa, hb])
              rw [hNoB_without_rE a ha hrEn] at hb'; exact Finset.notMem_empty b hb'
            have hBeq : Bset8 P_T = Bset8 (cyclicArcF F a.1 a.2) := by rw [hB_PT_union, hB_arc_eq a, hBm]; simp [hrEa, hpa]
            rw [hBeq]; exact (hArc_rE_cl3 a ha hrEa).2.2
        · by_cases hBp : Bset8 (F (rE + 1)) = ∅
          · obtain ⟨a, ha, hma⟩ := cycleDeriv_exists_mem9 h𝒜_bounds hDeriv (rE - 1)
            have hrEa : rE ∈ arcIndices9 L a.1 a.2 := by
              by_contra hrEn; obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hBm
              have hb' : b ∈ Bset8 (cyclicArcF F a.1 a.2) := by
                rw [hB_arc_eq a]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [hma, hb]))
              rw [hNoB_without_rE a ha hrEn] at hb'; exact Finset.notMem_empty b hb'
            have hBeq : Bset8 P_T = Bset8 (cyclicArcF F a.1 a.2) := by rw [hB_PT_union, hB_arc_eq a, hBp]; simp [hrEa, hma]
            rw [hBeq]; exact (hArc_rE_cl3 a ha hrEa).2.2
          · by_cases hAll3 : ∃ a ∈ 𝒜, rE - 1 ∈ arcIndices9 L a.1 a.2 ∧ rE ∈ arcIndices9 L a.1 a.2 ∧
                rE + 1 ∈ arcIndices9 L a.1 a.2
            · rcases hAll3 with ⟨a, ha, hm, h0, hp⟩
              have hBeq : Bset8 P_T = Bset8 (cyclicArcF F a.1 a.2) := by rw [hB_PT_union, hB_arc_eq a]; simp [hm, h0, hp]
              rw [hBeq]; exact (hArc_rE_cl3 a ha h0).2.2
            · have hm_has_rE : ∀ a ∈ 𝒜, rE - 1 ∈ arcIndices9 L a.1 a.2 → rE ∈ arcIndices9 L a.1 a.2 := by
                intro a ha hma; by_contra hrEn; obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hBm
                have hb' : b ∈ Bset8 (cyclicArcF F a.1 a.2) := by
                  rw [hB_arc_eq a]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [hma, hb]))
                rw [hNoB_without_rE a ha hrEn] at hb'; exact Finset.notMem_empty b hb'
              have hp_has_rE : ∀ a ∈ 𝒜, rE + 1 ∈ arcIndices9 L a.1 a.2 → rE ∈ arcIndices9 L a.1 a.2 := by
                intro a ha hpa; by_contra hrEn; obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hBp
                have hb' : b ∈ Bset8 (cyclicArcF F a.1 a.2) := by rw [hB_arc_eq a]; exact Finset.mem_union_right _ (by simp [hpa, hb])
                rw [hNoB_without_rE a ha hrEn] at hb'; exact Finset.notMem_empty b hb'
              obtain ⟨a₁, ha₁, hm₁⟩ := cycleDeriv_exists_mem9 h𝒜_bounds hDeriv (rE - 1)
              have h0₁ := hm_has_rE a₁ ha₁ hm₁
              have hmp_ne : rE - 1 ≠ rE + 1 := fun h => hAll3 ⟨a₁, ha₁, hm₁, h0₁, h ▸ hm₁⟩
              have hp₁_not : rE + 1 ∉ arcIndices9 L a₁.1 a₁.2 := fun hp => hAll3 ⟨a₁, ha₁, hm₁, h0₁, hp⟩
              obtain ⟨a₂, ha₂, hp₂⟩ := cycleDeriv_exists_mem9 h𝒜_bounds hDeriv (rE + 1)
              have h0₂ := hp_has_rE a₂ ha₂ hp₂
              have hm₂_not : rE - 1 ∉ arcIndices9 L a₂.1 a₂.2 := fun hm => hAll3 ⟨a₂, ha₂, hm, h0₂, hp₂⟩
              let U3 : Finset (Fin (L + 1)) := {rE - 1, rE, rE + 1}
              have hU3card : U3.card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
                · simp [hne_succ rE]
                · simp [hne_sub1 rE, hmp_ne]
              obtain ⟨a₀, ha₀, hodd₀⟩ := cycleDeriv_exists_odd_inter9 h𝒜_bounds hDeriv U3 (by rw [hU3card]; decide)
              have h0₀ : rE ∈ arcIndices9 L a₀.1 a₀.2 := by
                by_contra hrEn
                have hW : U3 ∩ arcIndices9 L a₀.1 a₀.2 = ∅ := by
                  ext x; simp only [U3, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
                  rintro ⟨rfl | rfl | rfl, hx⟩; exact hrEn (hm_has_rE a₀ ha₀ hx); exact hrEn hx; exact hrEn (hp_has_rE a₀ ha₀ hx)
                rw [hW, Finset.card_empty] at hodd₀; exact Nat.not_odd_zero hodd₀
              have hm₀_not : rE - 1 ∉ arcIndices9 L a₀.1 a₀.2 := fun hm => by
                have hp_not : rE + 1 ∉ arcIndices9 L a₀.1 a₀.2 := fun hp => hAll3 ⟨a₀, ha₀, hm, h0₀, hp⟩
                have hW : U3 ∩ arcIndices9 L a₀.1 a₀.2 = {rE - 1, rE} := by
                  ext x; simp only [U3, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl | rfl, hx⟩; exact Or.inl rfl; exact Or.inr rfl; exact absurd hx hp_not
                  · rintro (rfl | rfl); exact ⟨Or.inl rfl, hm⟩; exact ⟨Or.inr (Or.inl rfl), h0₀⟩
                rw [hW, Finset.card_pair (hne_sub1 rE)] at hodd₀; exact absurd hodd₀ (by decide)
              have hp₀_not : rE + 1 ∉ arcIndices9 L a₀.1 a₀.2 := fun hp => by
                have hW : U3 ∩ arcIndices9 L a₀.1 a₀.2 = {rE, rE + 1} := by
                  ext x; simp only [U3, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl | rfl, hx⟩; exact absurd hx hm₀_not; exact Or.inl rfl; exact Or.inr rfl
                  · rintro (rfl | rfl); exact ⟨Or.inr (Or.inl rfl), h0₀⟩; exact ⟨Or.inr (Or.inr rfl), hp⟩
                rw [hW, Finset.card_pair (hne_succ rE)] at hodd₀; exact absurd hodd₀ (by decide)
              have hBa0 : Bset8 (cyclicArcF F a₀.1 a₀.2) = Bset8 (F rE) := by rw [hB_arc_eq a₀]; simp [hm₀_not, h0₀, hp₀_not]
              have hBa1 : Bset8 (cyclicArcF F a₁.1 a₁.2) = Bset8 (F (rE - 1)) ∪ Bset8 (F rE) := by rw [hB_arc_eq a₁]; simp [hm₁, h0₁, hp₁_not]
              have hBa2 : Bset8 (cyclicArcF F a₂.1 a₂.2) = Bset8 (F rE) ∪ Bset8 (F (rE + 1)) := by rw [hB_arc_eq a₂]; simp [hm₂_not, h0₂, hp₂]
              have hcl0 : Bset8 (F rE) ∈ F8_L9 := hBa0 ▸ (hArc_rE_cl3 a₀ ha₀ h0₀).2.2
              have hcl1 : Bset8 (F (rE - 1)) ∪ Bset8 (F rE) ∈ F8_L9 := hBa1 ▸ (hArc_rE_cl3 a₁ ha₁ h0₁).2.2
              have hcl2 : Bset8 (F rE) ∪ Bset8 (F (rE + 1)) ∈ F8_L9 := hBa2 ▸ (hArc_rE_cl3 a₂ ha₂ h0₂).2.2
              have hdisj_mp : Disjoint (Bset8 (F (rE - 1))) (Bset8 (F (rE + 1))) :=
                Finset.disjoint_left.mpr fun b h1 h2 =>
                  Finset.disjoint_left.mp (hFdisj _ _ hmp_ne) (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
              have hU_eq : (Bset8 (F (rE - 1)) ∪ Bset8 (F rE)) ∪ (Bset8 (F rE) ∪ Bset8 (F (rE + 1))) = Bset8 P_T := by
                rw [hB_PT_union]; ext b; simp only [Finset.mem_union]; tauto
              have hI_eq : (Bset8 (F (rE - 1)) ∪ Bset8 (F rE)) ∩ (Bset8 (F rE) ∪ Bset8 (F (rE + 1))) = Bset8 (F rE) := by
                ext b; simp only [Finset.mem_inter, Finset.mem_union]
                constructor
                · rintro ⟨h1 | h2, h3 | h4⟩
                  · exact h3
                  · exact absurd h4 (Finset.disjoint_left.mp hdisj_mp h1)
                  · exact h2
                  · exact h2
                · intro h; exact ⟨Or.inr h, Or.inl h⟩
              rw [← hU_eq]; exact F8_L9_inc_exc hcl1 hcl2 (by rw [hI_eq]; exact hcl0)
      · right; left; refine ⟨hAnot, hE, ?_⟩
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hX0
        obtain ⟨b, rfl⟩ := d8_mem_of_ne_AE9 (fun h => hAnot (h ▸ hx)) (fun h => hE (h ▸ hx))
        rcases Finset.mem_biUnion.mp (hFp.symm ▸ hX_sub hx) with ⟨sb, _, hsb⟩
        obtain ⟨a, ha, hsba⟩ := cycleDeriv_exists_mem9 h𝒜_bounds hDeriv sb
        have hih := ihA a ha; unfold Inv9 at hih; rw [hIntA] at hih
        have hmem := hmem_Xa hx hsb hsba
        have hAP : vA 8 ∈ P_T := by
          rcases hih with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
          · rw [h1] at hmem; exact False.elim (Finset.notMem_empty _ hmem)
          · exact hArcF_sub a (d8_vA_mem_P_of_ancIn9 hanc)
          · rw [h3, Finset.mem_singleton] at hmem; fin_cases b <;> exact absurd hmem (by decide)
        simpa [hIntT] using d8_vA_mem_ancIn_of_vB9 hAP (Finset.mem_inter.mpr ⟨hx, hX_sub hx⟩)
  | @tnGenMCT X_T P_T L M R S hX_sub hL_sub hM_sub _
      _ _ _ _ _ _ _ _ _ _ hMX _ _ hnoML _ hnoMW _ _ _ _ _ _ _ ihY ihX _ ihK =>
    have hIntT : X_T ∩ P_T = X_T := Finset.inter_eq_left.mpr hX_sub
    unfold Inv9; rw [hIntT]
    have hX_sub_PM : X_T ⊆ P_T \ M := fun v hv => Finset.mem_sdiff.mpr ⟨hX_sub hv, Finset.disjoint_right.mp hMX hv⟩
    have hX_in_K : ∀ v ∈ X_T, v ∈ (X_T ∪ interToU (diamondGraph 8) L M ∪ S) ∩ (P_T \ M) := fun v hv =>
      Finset.mem_inter.mpr ⟨Finset.mem_union_left S (Finset.mem_union_left _ hv), hX_sub_PM hv⟩
    have hAnot : vA 8 ∉ X_T := fun hA => vA8_not_mem_of_Inv9 ihK (hX_in_K _ hA)
    by_cases hX0 : X_T = ∅
    · exact Or.inl hX0
    · by_cases hE : vE 8 ∈ X_T
      · have hE_K := hX_in_K (vE 8) hE
        rcases ihK with h1 | ⟨_, hEno, _⟩ | ⟨h3K, hnotA_PM, hFK⟩
        · rw [h1] at hE_K; exact False.elim (Finset.notMem_empty _ hE_K)
        · exact False.elim (hEno hE_K)
        · have hX_eq : X_T = {vE 8} := by
            ext v; simp only [Finset.mem_singleton]
            constructor
            · intro hv; have := hX_in_K v hv; rwa [h3K, Finset.mem_singleton] at this
            · rintro rfl; exact hE
          have hNotAP : vA 8 ∉ P_T := by
            intro hAP
            have hAM : vA 8 ∈ M := by by_contra hnotM; exact hnotA_PM (Finset.mem_sdiff.mpr ⟨hAP, hnotM⟩)
            by_cases hEL : vE 8 ∈ L
            · have hE_Y : vE 8 ∈ ((interToU (diamondGraph 8) L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪
                  interToU (diamondGraph 8) M R) ∩ (L ∪ M) :=
                Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_inter.mpr ⟨hEL, hE⟩)), Finset.mem_union_left M hEL⟩
              rcases ihY with h1 | ⟨_, hEno, _⟩ | ⟨_, hnotA_LM, _⟩
              · rw [h1] at hE_Y; exact Finset.notMem_empty _ hE_Y
              · exact hEno hE_Y
              · exact hnotA_LM (Finset.mem_union_right L hAM)
            · by_cases hER : vE 8 ∈ R
              · have hE_X : vE 8 ∈ (interToU (diamondGraph 8) R (P_T \ (L ∪ M ∪ R)) ∪ (R ∩ X_T)) ∩ (M ∪ R) :=
                  Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hER, hE⟩), Finset.mem_union_right M hER⟩
                rcases ihX with h1 | ⟨_, hEno, _⟩ | ⟨_, hnotA_MR, _⟩
                · rw [h1] at hE_X; exact Finset.notMem_empty _ hE_X
                · exact hEno hE_X
                · exact hnotA_MR (Finset.mem_union_left R hAM)
              · obtain ⟨i, hi_PM⟩ := d8_Bset8_nonempty_of_F8_L9 hFK
                have hiP : vB i ∈ P_T := (Finset.mem_sdiff.mp hi_PM).1
                have hiNotM : vB i ∉ M := (Finset.mem_sdiff.mp hi_PM).2
                have hdir := (d8_dir_iff9 (vA 8) (vB i)).mpr (Or.inl ⟨rfl, i, rfl⟩)
                by_cases hiL : vB i ∈ L
                · exact hnoML (vA 8) hAM (vB i) hiL hdir
                · by_cases hiR : vB i ∈ R
                  · have hA_MR : vA 8 ∈ interToU (diamondGraph 8) M R := by
                      simp only [interToU, Finset.mem_filter]; exact ⟨hAM, vB i, hiR, hdir⟩
                    exact vA8_not_mem_of_Inv9 ihY (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hA_MR, Finset.mem_union_right L hAM⟩)
                  · exact hnoMW (vA 8) hAM (vB i) (Finset.mem_sdiff.mpr ⟨hiP, by simp [hiL, hiNotM, hiR]⟩) hdir
          have hBM_empty : ∀ i : Fin 8, vB i ∉ M := fun i hiM => by
            have hdir := (d8_dir_iff9 (vB i) (vE 8)).mpr (Or.inr ⟨⟨i, rfl⟩, rfl⟩)
            have hEnotM : vE 8 ∉ M := Finset.disjoint_right.mp hMX hE
            by_cases hEL : vE 8 ∈ L
            · exact hnoML (vB i) hiM (vE 8) hEL hdir
            · by_cases hER : vE 8 ∈ R
              · have hB_MR : vB i ∈ interToU (diamondGraph 8) M R := by
                  simp only [interToU, Finset.mem_filter]; exact ⟨hiM, vE 8, hER, hdir⟩
                have hB_Y : vB i ∈ ((interToU (diamondGraph 8) L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪
                    interToU (diamondGraph 8) M R) ∩ (L ∪ M) :=
                  Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hB_MR, Finset.mem_union_right L hiM⟩
                rcases ihY with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
                · rw [h1] at hB_Y; exact Finset.notMem_empty _ hB_Y
                · exact hNotAP (Finset.union_subset hL_sub hM_sub (d8_vA_mem_P_of_ancIn9 hanc))
                · rw [h3, Finset.mem_singleton] at hB_Y; fin_cases i <;> exact absurd hB_Y (by decide)
              · exact hnoMW (vB i) hiM (vE 8) (Finset.mem_sdiff.mpr ⟨hX_sub hE, by simp [hEL, hEnotM, hER]⟩) hdir
          have hBP_eq : Bset8 P_T = Bset8 (P_T \ M) := by
            ext i; simp only [Bset8, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
            exact ⟨fun h => ⟨h, hBM_empty i⟩, fun h => h.1⟩
          right; right; exact ⟨hX_eq, hNotAP, by rw [hBP_eq]; exact hFK⟩
      · right; left; refine ⟨hAnot, hE, ?_⟩
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hX0
        obtain ⟨i, rfl⟩ := d8_mem_of_ne_AE9 (fun h => hAnot (h ▸ hx)) (fun h => hE (h ▸ hx))
        have hmem := hX_in_K (vB i) hx
        have hAP : vA 8 ∈ P_T := by
          rcases ihK with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
          · rw [h1] at hmem; exact False.elim (Finset.notMem_empty _ hmem)
          · exact Finset.sdiff_subset (d8_vA_mem_P_of_ancIn9 hanc)
          · rw [h3, Finset.mem_singleton] at hmem; fin_cases i <;> exact absurd hmem (by decide)
        simpa [hIntT] using d8_vA_mem_ancIn_of_vB9 hAP (Finset.mem_inter.mpr ⟨hx, hX_sub hx⟩)
  | @tnBlockOpSwap K _ _ X_T P_T F_A F_W I_A I_W F I ℱ
      hX_sub hF_part hFA_F hFA_FW hF_F hF_FW _ _ _ _
      hI_part hIA_I hIA_IW hI_I hI_IW hIA_sub_PK hI_sub_PS hIW_sub_FW
      hdep_FA hdep_Fi hdep_FW _ _ hpath ihK ihX =>
    -- **LEVEL-8 STATIC `tnBlockOpSwap` CONSTRUCTOR — KILLED BY `not_blockOpSwap_F8_L9_general`!**
    set PK := F_A ∪ Finset.univ.biUnion F
    set Iall := Finset.univ.biUnion I
    have hIntT : X_T ∩ P_T = X_T := Finset.inter_eq_left.mpr hX_sub
    have hIntK : (PK \ I_A) ∩ PK = PK \ I_A := Finset.inter_eq_left.mpr Finset.sdiff_subset
    have hIntX : ∀ S : Finset K,
        ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) ∩ (S.biUnion F ∪ F_W) =
        (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) := fun _ => Finset.inter_eq_left.mpr Finset.sdiff_subset
    have ihK0 := ihK
    unfold Inv9 at ihK ⊢; rw [hIntK] at ihK; rw [hIntT]
    have hPK_disj_FW : Disjoint PK F_W :=
      Finset.disjoint_union_left.mpr ⟨hFA_FW, Finset.disjoint_left.mpr fun v hv hvW => by
        rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩; exact Finset.disjoint_left.mp (hF_FW i) hvi hvW⟩
    have hIA_disj_Iall : Disjoint I_A Iall :=
      Finset.disjoint_right.mpr fun v hv hvA => by
        rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩; exact Finset.disjoint_left.mp (hIA_I i) hvA hvi
    have hIA_sub_M : I_A ⊆ P_T \ X_T := by rw [← hI_part]; exact Finset.subset_union_left.trans Finset.subset_union_left
    have hIall_sub_M : Iall ⊆ P_T \ X_T := by rw [← hI_part]; exact Finset.subset_union_right.trans Finset.subset_union_left
    have hIW_sub_M : I_W ⊆ P_T \ X_T := by rw [← hI_part]; exact Finset.subset_union_right
    have hX_not_IA : ∀ v ∈ X_T, v ∉ I_A := fun v hv h => (Finset.mem_sdiff.mp (hIA_sub_M h)).2 hv
    have hX_not_SIW : ∀ (S : Finset K) v, v ∈ X_T → v ∉ S.biUnion I ∪ I_W := fun S v hv h => by
      rcases Finset.mem_union.mp h with hSI | hIW
      · rcases Finset.mem_biUnion.mp hSI with ⟨i, _, hvi⟩
        exact (Finset.mem_sdiff.mp (hIall_sub_M (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvi⟩))).2 hv
      · exact (Finset.mem_sdiff.mp (hIW_sub_M hIW)).2 hv
    obtain ⟨S₀, hS₀, _⟩ := blockOpSwap_has_premise hpath
    have hAnot : vA 8 ∉ X_T := by
      intro hAX
      rcases Finset.mem_union.mp (hF_part.symm ▸ hX_sub hAX) with hAPK | hAFW
      · exact vA8_not_mem_of_Inv9 ihK0 (by rw [hIntK]; exact Finset.mem_sdiff.mpr ⟨hAPK, hX_not_IA _ hAX⟩)
      · exact vA8_not_mem_of_Inv9 (ihX S₀ hS₀) (by rw [hIntX]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hAFW, hX_not_SIW S₀ _ hAX⟩)
    by_cases hX0 : X_T = ∅
    · exact Or.inl hX0
    · by_cases hE : vE 8 ∈ X_T
      · rcases Finset.mem_union.mp (hF_part.symm ▸ hX_sub hE) with hEPK | hEFW
        · have hE_K : vE 8 ∈ PK \ I_A := Finset.mem_sdiff.mpr ⟨hEPK, hX_not_IA _ hE⟩
          rcases ihK with h1 | ⟨_, hEno, _⟩ | ⟨h3K, hnotAPK, hFK⟩
          · rw [h1] at hE_K; exact False.elim (Finset.notMem_empty _ hE_K)
          · exact False.elim (hEno hE_K)
          · have hNotAP : vA 8 ∉ P_T := by
              intro hAP
              have hAFW : vA 8 ∈ F_W := (Finset.mem_union.mp (hF_part.symm ▸ hAP)).resolve_left hnotAPK
              obtain ⟨b₀, hb₀PK⟩ := d8_Bset8_nonempty_of_F8_L9 hFK
              have hAM : vA 8 ∈ P_T \ X_T := Finset.mem_sdiff.mpr ⟨hAP, hAnot⟩
              rcases Finset.mem_union.mp hb₀PK with hbFA | hbFall
              · have hAIA : vA 8 ∈ I_A := hdep_FA (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
                  simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨vB b₀, hbFA, (d8_dir_iff9 (vA 8) (vB b₀)).mpr (Or.inl ⟨rfl, b₀, rfl⟩)⟩), hAM⟩)
                exact hnotAPK (hIA_sub_PK hAIA)
              · rcases Finset.mem_biUnion.mp hbFall with ⟨i₀, _, hbFi⟩
                have hADi : vA 8 ∈ I_A ∪ I i₀ := hdep_Fi i₀ (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
                  simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨vB b₀, hbFi, (d8_dir_iff9 (vA 8) (vB b₀)).mpr (Or.inl ⟨rfl, b₀, rfl⟩)⟩), hAM⟩)
                have hAIi : vA 8 ∈ I i₀ := (Finset.mem_union.mp hADi).resolve_left fun hIA => hnotAPK (hIA_sub_PK hIA)
                have hall : ∀ S ∈ ℱ, i₀ ∈ S := fun S hS => by
                  by_contra hiNotS
                  have hnotSIW : vA 8 ∉ S.biUnion I ∪ I_W := by
                    simp only [Finset.mem_union, Finset.mem_biUnion, not_or]
                    refine ⟨?_, Finset.disjoint_left.mp (hI_IW i₀) hAIi⟩
                    rintro ⟨j, hjS, hAj⟩
                    exact Finset.disjoint_left.mp (hI_I i₀ j (fun h => hiNotS (h ▸ hjS))) hAIi hAj
                  exact vA8_not_mem_of_Inv9 (ihX S hS) (by rw [hIntX]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hAFW, hnotSIW⟩)
                exact not_all_mem_of_blockOpSwapPath hpath i₀ hall
            have hX_eq : X_T = {vE 8} := by
              ext v; simp only [Finset.mem_singleton]
              constructor
              · intro hv; by_contra hvE
                obtain ⟨b, rfl⟩ := d8_mem_of_ne_AE9 (fun h => hNotAP (h ▸ hX_sub hv)) hvE
                rcases Finset.mem_union.mp (hF_part.symm ▸ hX_sub hv) with hbPK | hbFW
                · have hmem : vB b ∈ PK \ I_A := Finset.mem_sdiff.mpr ⟨hbPK, hX_not_IA _ hv⟩
                  rw [h3K, Finset.mem_singleton] at hmem; fin_cases b <;> exact absurd hmem (by decide)
                · have hih := ihX S₀ hS₀; unfold Inv9 at hih; rw [hIntX] at hih
                  have hmem : vB b ∈ (S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W) :=
                    Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hbFW, hX_not_SIW S₀ _ hv⟩
                  rcases hih with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
                  · rw [h1] at hmem; exact Finset.notMem_empty _ hmem
                  · exact hNotAP (hF_part ▸ by
                      rcases Finset.mem_union.mp (d8_vA_mem_P_of_ancIn9 hanc) with hSF | hFW
                      · exact Finset.mem_union_left F_W (Finset.mem_union_right F_A
                          (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S₀) hSF))
                      · exact Finset.mem_union_right _ hFW)
                  · rw [h3, Finset.mem_singleton] at hmem; fin_cases b <;> exact absurd hmem (by decide)
              · rintro rfl; exact hE
            have hBFW_empty : ∀ b : Fin 8, vB b ∉ F_W := fun b hbFW => by
              have hbM : vB b ∈ P_T \ X_T := Finset.mem_sdiff.mpr ⟨hF_part ▸ Finset.mem_union_right _ hbFW, by
                rw [hX_eq, Finset.mem_singleton]; fin_cases b <;> decide⟩
              rcases Finset.mem_union.mp hEPK with hEFA | hEFall
              · have hbIA : vB b ∈ I_A := hdep_FA (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
                  simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨vE 8, hEFA, (d8_dir_iff9 (vB b) (vE 8)).mpr (Or.inr ⟨⟨b, rfl⟩, rfl⟩)⟩), hbM⟩)
                exact Finset.disjoint_left.mp hPK_disj_FW (hIA_sub_PK hbIA) hbFW
              · rcases Finset.mem_biUnion.mp hEFall with ⟨i₀, _, hEFi⟩
                have hbDi : vB b ∈ I_A ∪ I i₀ := hdep_Fi i₀ (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
                  simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨vE 8, hEFi, (d8_dir_iff9 (vB b) (vE 8)).mpr (Or.inr ⟨⟨b, rfl⟩, rfl⟩)⟩), hbM⟩)
                have hbIi : vB b ∈ I i₀ := (Finset.mem_union.mp hbDi).resolve_left fun hIA =>
                  Finset.disjoint_left.mp hPK_disj_FW (hIA_sub_PK hIA) hbFW
                have hall : ∀ S ∈ ℱ, i₀ ∈ S := fun S hS => by
                  by_contra hiNotS
                  have hnotSIW : vB b ∉ S.biUnion I ∪ I_W := by
                    simp only [Finset.mem_union, Finset.mem_biUnion, not_or]
                    refine ⟨?_, Finset.disjoint_left.mp (hI_IW i₀) hbIi⟩
                    rintro ⟨j, hjS, hbj⟩
                    exact Finset.disjoint_left.mp (hI_I i₀ j (fun h => hiNotS (h ▸ hjS))) hbIi hbj
                  have hih := ihX S hS; unfold Inv9 at hih; rw [hIntX] at hih
                  have hmem : vB b ∈ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) :=
                    Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hbFW, hnotSIW⟩
                  rcases hih with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
                  · rw [h1] at hmem; exact Finset.notMem_empty _ hmem
                  · exact hNotAP (hF_part ▸ by
                      rcases Finset.mem_union.mp (d8_vA_mem_P_of_ancIn9 hanc) with hSF | hFW
                      · exact Finset.mem_union_left F_W (Finset.mem_union_right F_A
                          (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S) hSF))
                      · exact Finset.mem_union_right _ hFW)
                  · rw [h3, Finset.mem_singleton] at hmem; fin_cases b <;> exact absurd hmem (by decide)
                exact not_all_mem_of_blockOpSwapPath hpath i₀ hall
            have hBP_eq : Bset8 P_T = Bset8 PK := by
              ext b; simp only [Bset8, Finset.mem_filter, Finset.mem_univ, true_and, ← hF_part, Finset.mem_union]
              exact ⟨fun h => h.resolve_right (hBFW_empty b), Or.inl⟩
            right; right; exact ⟨hX_eq, hNotAP, by rw [hBP_eq]; exact hFK⟩
        · -- Subcase 4.2: `vE 8 ∈ F_W` — DIRECTLY KILLED BY `not_blockOpSwap_F8_L9_general`!
          have hS_cl3 : ∀ S ∈ ℱ,
              (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) = {vE 8} ∧
              vA 8 ∉ S.biUnion F ∪ F_W ∧ Bset8 (S.biUnion F ∪ F_W) ∈ F8_L9 := by
            intro S hS
            have hih := ihX S hS; unfold Inv9 at hih; rw [hIntX] at hih
            have hES : vE 8 ∈ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hEFW, hX_not_SIW S _ hE⟩
            rcases hih with h1 | ⟨_, hEno, _⟩ | h3
            · rw [h1] at hES; exact False.elim (Finset.notMem_empty _ hES)
            · exact False.elim (hEno hES)
            · exact h3
          have hNotAFW : vA 8 ∉ F_W := fun h => (hS_cl3 S₀ hS₀).2.1 (Finset.mem_union_right _ h)
          have hNotAP : vA 8 ∉ P_T := by
            intro hAP
            have hAPK : vA 8 ∈ PK := (Finset.mem_union.mp (hF_part.symm ▸ hAP)).resolve_right hNotAFW
            have hAIA : vA 8 ∈ I_A := by
              by_contra hnotIA
              exact vA8_not_mem_of_Inv9 ihK0 (by rw [hIntK]; exact Finset.mem_sdiff.mpr ⟨hAPK, hnotIA⟩)
            have hAM : vA 8 ∈ P_T \ X_T := hIA_sub_M hAIA
            have hBFW_empty : ∀ b : Fin 8, vB b ∉ F_W := fun b hbFW => by
              have hmem : vA 8 ∈ Iall ∪ I_W := hdep_FW (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
                simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨vB b, hbFW, (d8_dir_iff9 (vA 8) (vB b)).mpr (Or.inl ⟨rfl, b, rfl⟩)⟩), hAM⟩)
              rcases Finset.mem_union.mp hmem with hIall | hIW
              · exact Finset.disjoint_left.mp hIA_disj_Iall hAIA hIall
              · exact Finset.disjoint_left.mp hIA_IW hAIA hIW
            have hBS_eq : ∀ S : Finset K, Bset8 (S.biUnion F ∪ F_W) = S.biUnion (fun i => Bset8 (F i)) := fun S => by
              ext b; simp only [Bset8, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_biUnion]
              exact ⟨fun h => h.resolve_right (hBFW_empty b), Or.inl⟩
            have hB_disj : ∀ i j : K, i ≠ j → Disjoint (Bset8 (F i)) (Bset8 (F j)) := fun i j hij =>
              Finset.disjoint_left.mpr fun b hbi hbj =>
                Finset.disjoint_left.mp (hF_F i j hij) (Finset.mem_filter.mp hbi).2 (Finset.mem_filter.mp hbj).2
            exact not_blockOpSwap_F8_L9_general (fun i => Bset8 (F i)) hB_disj ℱ
              (fun S hS => by simpa [hBS_eq S] using (hS_cl3 S hS).2.2) hpath
          have hX_eq : X_T = {vE 8} := by
            ext v; simp only [Finset.mem_singleton]
            constructor
            · intro hv; by_contra hvE
              obtain ⟨b, rfl⟩ := d8_mem_of_ne_AE9 (fun h => hNotAP (h ▸ hX_sub hv)) hvE
              rcases Finset.mem_union.mp (hF_part.symm ▸ hX_sub hv) with hbPK | hbFW
              · have hmem : vB b ∈ PK \ I_A := Finset.mem_sdiff.mpr ⟨hbPK, hX_not_IA _ hv⟩
                rcases ihK with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
                · rw [h1] at hmem; exact Finset.notMem_empty _ hmem
                · exact hNotAP (hF_part ▸ Finset.mem_union_left F_W (d8_vA_mem_P_of_ancIn9 hanc))
                · rw [h3, Finset.mem_singleton] at hmem; fin_cases b <;> exact absurd hmem (by decide)
              · have hmem : vB b ∈ (S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W) :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hbFW, hX_not_SIW S₀ _ hv⟩
                rw [(hS_cl3 S₀ hS₀).1, Finset.mem_singleton] at hmem; fin_cases b <;> exact absurd hmem (by decide)
            · rintro rfl; exact hE
          have hBPK_empty : ∀ b : Fin 8, vB b ∉ PK := fun b hbPK => by
            have hEnotPK : vE 8 ∉ PK := Finset.disjoint_right.mp hPK_disj_FW hEFW
            have hPK_sub_IA : PK \ I_A = ∅ := by
              rcases ihK with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
              · exact h1
              · exact False.elim (hNotAP (hF_part ▸ Finset.mem_union_left F_W (d8_vA_mem_P_of_ancIn9 hanc)))
              · exfalso; have : vE 8 ∈ PK \ I_A := by rw [h3]; simp
                exact hEnotPK (Finset.mem_sdiff.mp this).1
            have hbIA : vB b ∈ I_A := by
              by_contra hnotIA; exact Finset.notMem_empty (vB b) (hPK_sub_IA ▸ Finset.mem_sdiff.mpr ⟨hbPK, hnotIA⟩)
            have hmem : vB b ∈ Iall ∪ I_W := hdep_FW (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
              simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨vE 8, hEFW, (d8_dir_iff9 (vB b) (vE 8)).mpr (Or.inr ⟨⟨b, rfl⟩, rfl⟩)⟩), hIA_sub_M hbIA⟩)
            rcases Finset.mem_union.mp hmem with hIall | hIW
            · exact Finset.disjoint_left.mp hIA_disj_Iall hbIA hIall
            · exact Finset.disjoint_left.mp hIA_IW hbIA hIW
          have hBP_eq : Bset8 P_T = Bset8 (S₀.biUnion F ∪ F_W) := by
            ext b; simp only [Bset8, Finset.mem_filter, Finset.mem_univ, true_and, ← hF_part, Finset.mem_union]
            constructor
            · rintro (hbPK | hbFW)
              · exact absurd hbPK (hBPK_empty b)
              · exact Or.inr hbFW
            · rintro (hbSF | hbFW)
              · exact Or.inl (Finset.mem_union_right F_A
                  (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S₀) hbSF))
              · exact Or.inr hbFW
          right; right; exact ⟨hX_eq, hNotAP, by rw [hBP_eq]; exact (hS_cl3 S₀ hS₀).2.2⟩
      · right; left; refine ⟨hAnot, hE, ?_⟩
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hX0
        obtain ⟨b, rfl⟩ := d8_mem_of_ne_AE9 (fun h => hAnot (h ▸ hx)) (fun h => hE (h ▸ hx))
        have hAP : vA 8 ∈ P_T := by
          rcases Finset.mem_union.mp (hF_part.symm ▸ hX_sub hx) with hbPK | hbFW
          · have hmem : vB b ∈ PK \ I_A := Finset.mem_sdiff.mpr ⟨hbPK, hX_not_IA _ hx⟩
            rcases ihK with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
            · rw [h1] at hmem; exact False.elim (Finset.notMem_empty _ hmem)
            · exact hF_part ▸ Finset.mem_union_left F_W (d8_vA_mem_P_of_ancIn9 hanc)
            · rw [h3, Finset.mem_singleton] at hmem; fin_cases b <;> exact absurd hmem (by decide)
          · have hih := ihX S₀ hS₀; unfold Inv9 at hih; rw [hIntX] at hih
            have hmem : vB b ∈ (S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W) :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hbFW, hX_not_SIW S₀ _ hx⟩
            rcases hih with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
            · rw [h1] at hmem; exact False.elim (Finset.notMem_empty _ hmem)
            · exact hF_part ▸ by
                rcases Finset.mem_union.mp (d8_vA_mem_P_of_ancIn9 hanc) with hSF | hFW
                · exact Finset.mem_union_left F_W (Finset.mem_union_right F_A
                    (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S₀) hSF))
                · exact Finset.mem_union_right _ hFW
            · rw [h3, Finset.mem_singleton] at hmem; fin_cases b <;> exact absurd hmem (by decide)
        simpa [hIntT] using d8_vA_mem_ancIn_of_vB9 hAP (Finset.mem_inter.mpr ⟨hx, hX_sub hx⟩)

/-- **HEADLINE COROLLARY 1 (`diamond8_L9_not_TNGenInvL8Identifies`):**
`(diamondGraph 8, diamondPremises 8 F8_L9)` is **NOT** identifiable by the entire Levels 1–8
`TNGenInvL8` calculus (including static `tnBlockOpSwap` across all partitions)! -/
theorem diamond8_L9_not_TNGenInvL8Identifies :
    ¬ TNGenInvL8Identifies (diamondGraph 8) (diamondPremises 8 F8_L9) {vE 8} ∅ := by
  intro h
  have hinv := TNGenInvL8Derivable_preserves_Inv9 h
  rcases hinv with h1 | ⟨_, hE, _⟩ | ⟨_, hnotA, _⟩
  · have hmem : vE 8 ∈ ({vE 8} : Finset (Fin 10)) ∩ (Finset.univ \ ∅) := by decide
    rw [h1] at hmem; exact Finset.notMem_empty _ hmem
  · exact hE (by decide)
  · exact hnotA (by decide)

/-- **HEADLINE COROLLARY 2 (`tngeninvL8_incomplete_general`):**
The Levels 1–8 `TNGenInvL8` calculus is strictly incomplete for general all-finite-domain
`PGIdentifiable` on Markovian DAGs! -/
theorem tngeninvL8_incomplete_general :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SemiMarkovianGraph V Empty)
      (𝒟 : Finset (Finset V × Finset V))
      (X Y : Finset V),
      PGIdentifiable G 𝒟 X Y ∧ ¬ TNGenInvL8Identifies G 𝒟 X Y :=
  ⟨Fin 10, inferInstance, inferInstance,
    diamondGraph 8, diamondPremises 8 F8_L9, {vE 8}, ∅,
    diamond8_L9_PGIdentifiable, diamond8_L9_not_TNGenInvL8Identifies⟩

/-- **HEADLINE THEOREM — 9th Formal Strict Separation (`tngeninvL9_strictly_stronger_than_tngeninvL8`):**
`TNGenInvL8 ⊊ TNGenInvL9`, establishing the **9-level strict hierarchy** of all-finite-domain
partial-scope causal identifiability:
`TC ⊊ TCPlus ⊊ TCPlus2 ⊊ TCUnified ⊊ TCMultiSplit ⊊ TCLevel6 ⊊ TCLevel7 / TNGenInv ⊊ TNGenInvL8 ⊊ TNGenInvL9`! -/
theorem tngeninvL9_strictly_stronger_than_tngeninvL8 :
    (∀ {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
        (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V),
        TNGenInvL8Identifies G 𝒟 X Y → TNGenInvL9Identifies G 𝒟 X Y) ∧
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SemiMarkovianGraph V Empty)
      (𝒟 : Finset (Finset V × Finset V))
      (X Y : Finset V),
      TNGenInvL9Identifies G 𝒟 X Y ∧ ¬ TNGenInvL8Identifies G 𝒟 X Y) :=
  ⟨fun _ _ _ _ h => TNGenInvL8Derivable.toTNGenInvL9 h,
    Fin 10, inferInstance, inferInstance,
    diamondGraph 8, diamondPremises 8 F8_L9, {vE 8}, ∅,
    diamond8_L9_TNGenInvL9Identifies, diamond8_L9_not_TNGenInvL8Identifies⟩

end Level9Separation

end TCTNGenInvL9
end Causality
