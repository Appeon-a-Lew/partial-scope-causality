import Causality.TCTNGenInv

/-!
# Grand Unified Level-8 Tensor-Network Calculus (`TNGenInvL8`) & Formal 8-Level Strict Hierarchy

Extends `TCTNGenInv` (Levels 1–7 + 100% of ALL `L`-cycles) with the genuinely new **Level-8**
multi-round commuting generalized-inverse operator-swap rule **`BlockOpSwap`** on **ARBITRARY
semi-Markovian ADMGs** (generalizing `@diamond-complete`'s singleton `OpSwap` on `diamondGraph k`
to arbitrary disjoint blocks `F : K → Finset V`, arbitrary multi-anchors `F_A`, arbitrary sink
blocks `F_W`, and arbitrary internal bidirected confounders inside each block!), and proves the
**8th Formal Strict Separation** `TNGenInv ⊊ TNGenInvL8`!

## Headline Results
1. **Part 1 — General Disjoint-Block Operator-Swap Calculus (`BlockOpKind`, `BlockOpState`,
   `BlockOpSwapStep`, `tensorBlockOpSwap_eq`):**
   For ANY finite index type `K`, ANY finite anchor type `I_A`, ANY finite leg types `I : K → Type`,
   and ANY unconstrained signed real tensors `(p₁, B₁, W₁)` vs `(p₂, B₂, W₂)` (ZERO positivity,
   ZERO full-rank assumptions — uses only `exists_generalized_inverse`): any `BlockOpSwapStep ℱ`
   path from `(false, false, fun _ => false, fun _ => .free)` to
   `(true, true, fun _ => true, fun _ => .free)` proves `T₁ = T₂`!
2. **Part 2 — Arbitrary Semi-Markovian ADMG Lifting (`admgBlockOpSwap_PGIdentifiable`):**
   Lifts `tensorBlockOpSwap_eq` to ANY finite semi-Markovian ADMG `G` with arbitrary block
   partition `F_A ∪ ⋃ F ∪ F_W = P_T` and arbitrary internal bidirected confounders per block!
3. **Part 3 — Grand Unified Level-8 Calculus (`TNGenInvL8Derivable`):**
   Combines `TC` + `tnGenMCT` + `tnCyclicTNGenInv` + `tnMultiSplitLFS` + **`tnBlockOpSwap`**:
   - **`TNGenInvL8Derivable.sound`** & **`TNGenInvL8Identifies.sound`** (all semi-Markovian ADMGs),
   - **`TNGenInvDerivable.toTNGenInvL8`** (subsuming ALL Levels 1–7 + ALL `L`-cycles `L ≥ 2`!).
4. **Part 4 — Explicit 36-Step Level-8 Witnesses (`blockOpSwapPath_8_4`):**
   - **`diamond8_148_TNGenInvL8Identifies`** & **`diamond8_148_PGIdentifiable`** (`k = 8, m = 4`,
     even with a SINGLE `4`-set `{0,1,2,3}`!),
   - **`diamond16_2816_TNGenInvL8Identifies`** & **`diamond16_2816_PGIdentifiable`** (**ZERO
     SINGLETONS** on `diamondGraph 16`: `8` disjoint pairs `P_0..P_7`, one `8`-set, and `univ` —
     strictly beyond BOTH Level-6 `LFS` AND singleton `OpSwap`!),
   - **`diamond8_148_conf_TNGenInvL8Identifies`** & **`diamond8_148_conf_PGIdentifiable`**
     (11-node **confounded semi-Markovian ADMG** with hidden confounder `A₀ ↔ A₁` inside `F_A`!).
5. **Part 5 — Formal 8th Strict Separation `TNGenInv ⊊ TNGenInvL8`:**
   - 3-clause mod-3 inductive invariant **`Inv8`** on `diamondGraph 8` (`F8_148`),
   - **`TNGenInvDerivable_preserves_Inv8`** across ALL 13 constructors of `TNGenInvDerivable`
     (including `hg`, `tnGenMCT`, `tnCyclicTNGenInv` for ALL `L ≥ 1` via a 1×1 scalar sign-triple
     `{s_A, u_B, r_E}` proof, and `tnMultiSplitLFS` via the weighted mod-3 invariant!),
   - **`diamond8_148_not_TNGenInvIdentifies`**, **`tngeninv_incomplete_general`**, and
   - **`tngeninvL8_strictly_stronger_than_tngeninv`** — completing the **8-level strict hierarchy**:
     `TC ⊊ TCPlus ⊊ TCPlus2 ⊊ TCUnified ⊊ TCMultiSplit ⊊ TCLevel6 ⊊ TCLevel7 / TNGenInv ⊊ TNGenInvL8`!
-/

open scoped BigOperators Classical Matrix

namespace Causality
namespace TCTNGenInvL8

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness
open TCMCTIncompleteness TCGenMCT TCPlus TCT3MCT TCSwapProj TCFactorSwapProj
open TCMultiSplitSwap TCCyclicLRProj TCCyclic5Separation TCFourierObstruction
open TCDiamondFrontier TCGroupGaugeObstruction TCTNGenInv

set_option linter.unusedSectionVars false

/-! ### Part 1: General Finite-Type Block Operator-Swap Calculus (`BlockOpSwap`) -/

section BlockOpSwapEngine

/-- Per-block commuting generalized-inverse operator kind on coordinate `i : K`. -/
inductive BlockOpKind : Type where
  | free      -- identity `I`
  | proj1     -- `P_i = G₁_i * B₁_i` (`B₁_i * P_i = B₁_i`)
  | proj2     -- `Q_i = G₂_i * B₂_i` (`B₂_i * Q_i = B₂_i`)
  | leftFact  -- `L_i = G₁_i * B₂_i` (`P_i W₁ ↔ L_i W₂` via `{i} ∈ ℱ`)
  | rightFact -- `R_i = G₂_i * B₁_i` (`Q_i W₂ ↔ R_i W₁` via `{i} ∈ ℱ`)
  deriving DecidableEq, Repr

/-- State of a `BlockOpSwap` derivation over arbitrary finite block index type `K`. -/
structure BlockOpState (K : Type) where
  sK : Bool
  sW : Bool
  mask : K → Bool
  op : K → BlockOpKind

/-- Single-step relation of the multi-round commuting block operator-swap calculus. -/
inductive BlockOpSwapStep {K : Type} [Fintype K] [DecidableEq K]
    (ℱ : Finset (Finset K)) : BlockOpState K → BlockOpState K → Prop where
  | swapK12 (sW : Bool) (op : K → BlockOpKind) :
      BlockOpSwapStep ℱ ⟨false, sW, fun _ => false, op⟩ ⟨true, sW, fun _ => true, op⟩
  | swapK21 (sW : Bool) (op : K → BlockOpKind) :
      BlockOpSwapStep ℱ ⟨true, sW, fun _ => true, op⟩ ⟨false, sW, fun _ => false, op⟩
  | swapSet (sK sW : Bool) (mask : K → Bool) (op : K → BlockOpKind)
      (S : Finset K) (hS : S ∈ ℱ)
      (hmask : ∀ i ∈ S, mask i = sW) (hop : ∀ i ∈ S, op i = .free) :
      BlockOpSwapStep ℱ ⟨sK, sW, mask, op⟩
        ⟨sK, !sW, fun i => if i ∈ S then !sW else mask i, op⟩
  | insProj1 (sK sW : Bool) (mask : K → Bool) (op : K → BlockOpKind)
      (i₀ : K) (hm : mask i₀ = false) (ho : op i₀ = .free) :
      BlockOpSwapStep ℱ ⟨sK, sW, mask, op⟩ ⟨sK, sW, mask, Function.update op i₀ .proj1⟩
  | remProj1 (sK sW : Bool) (mask : K → Bool) (op : K → BlockOpKind)
      (i₀ : K) (hm : mask i₀ = false) (ho : op i₀ = .proj1) :
      BlockOpSwapStep ℱ ⟨sK, sW, mask, op⟩ ⟨sK, sW, mask, Function.update op i₀ .free⟩
  | insProj2 (sK sW : Bool) (mask : K → Bool) (op : K → BlockOpKind)
      (i₀ : K) (hm : mask i₀ = true) (ho : op i₀ = .free) :
      BlockOpSwapStep ℱ ⟨sK, sW, mask, op⟩ ⟨sK, sW, mask, Function.update op i₀ .proj2⟩
  | remProj2 (sK sW : Bool) (mask : K → Bool) (op : K → BlockOpKind)
      (i₀ : K) (hm : mask i₀ = true) (ho : op i₀ = .proj2) :
      BlockOpSwapStep ℱ ⟨sK, sW, mask, op⟩ ⟨sK, sW, mask, Function.update op i₀ .free⟩
  | swapP1L (sK : Bool) (mask : K → Bool) (op : K → BlockOpKind)
      (i₀ : K) (hi₀ : ({i₀} : Finset K) ∈ ℱ) (ho : op i₀ = .proj1) :
      BlockOpSwapStep ℱ ⟨sK, false, mask, op⟩ ⟨sK, true, mask, Function.update op i₀ .leftFact⟩
  | swapLP1 (sK : Bool) (mask : K → Bool) (op : K → BlockOpKind)
      (i₀ : K) (hi₀ : ({i₀} : Finset K) ∈ ℱ) (ho : op i₀ = .leftFact) :
      BlockOpSwapStep ℱ ⟨sK, true, mask, op⟩ ⟨sK, false, mask, Function.update op i₀ .proj1⟩
  | swapQ2R (sK : Bool) (mask : K → Bool) (op : K → BlockOpKind)
      (i₀ : K) (hi₀ : ({i₀} : Finset K) ∈ ℱ) (ho : op i₀ = .proj2) :
      BlockOpSwapStep ℱ ⟨sK, true, mask, op⟩ ⟨sK, false, mask, Function.update op i₀ .rightFact⟩
  | swapRQ2 (sK : Bool) (mask : K → Bool) (op : K → BlockOpKind)
      (i₀ : K) (hi₀ : ({i₀} : Finset K) ∈ ℱ) (ho : op i₀ = .rightFact) :
      BlockOpSwapStep ℱ ⟨sK, false, mask, op⟩ ⟨sK, true, mask, Function.update op i₀ .proj2⟩

section BlockOpSoundness

variable {K : Type} [Fintype K] [DecidableEq K]
variable {I_A : Type} [Fintype I_A] [DecidableEq I_A]
variable {I : K → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

/-- Per-block operator matrix built from generalized inverses `G₁ i` of `B₁ i` and `G₂ i` of `B₂ i`. -/
def blockOpMat (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ i : K, Matrix (I i) I_A ℝ)
    (kind : BlockOpKind) (i : K) (b b' : I i) : ℝ :=
  match kind with
  | .free      => if b = b' then 1 else 0
  | .proj1     => ∑ a : I_A, G₁ i b a * B₁ i a b'
  | .proj2     => ∑ a : I_A, G₂ i b a * B₂ i a b'
  | .leftFact  => ∑ a : I_A, G₁ i b a * B₂ i a b'
  | .rightFact => ∑ a : I_A, G₂ i b a * B₁ i a b'

/-- Apply a tuple of commuting per-block operators to a tensor `W`. -/
def applyBlockOps (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ i : K, Matrix (I i) I_A ℝ)
    (op : K → BlockOpKind) (W : (∀ i : K, I i) → ℝ)
    (b : ∀ i : K, I i) : ℝ :=
  ∑ b' : (∀ i : K, I i),
    (∏ i : K, blockOpMat B₁ B₂ G₁ G₂ (op i) i (b i) (b' i)) * W b'

/-- Scalar contraction value of a `BlockOpState`. -/
def evalBlockOpState (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ i : K, Matrix (I i) I_A ℝ)
    (W₁ W₂ : (∀ i : K, I i) → ℝ) (st : BlockOpState K) : ℝ :=
  ∑ a : I_A, (if st.sK then p₂ a else p₁ a) *
    ∑ b : (∀ i : K, I i),
      (∏ i : K, (if st.mask i then B₂ i else B₁ i) a (b i)) *
      applyBlockOps B₁ B₂ G₁ G₂ st.op (if st.sW then W₂ else W₁) b

private lemma applyBlockOps_free (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ i : K, Matrix (I i) I_A ℝ)
    (W : (∀ i : K, I i) → ℝ) (b : ∀ i : K, I i) :
    applyBlockOps B₁ B₂ G₁ G₂ (fun _ => .free) W b = W b := by
  unfold applyBlockOps
  rw [Finset.sum_eq_single b]
  · simp [blockOpMat]
  · intro b' _ hne
    have hex : ∃ i, b i ≠ b' i := by
      by_contra hall; push Not at hall; exact hne (funext hall).symm
    rcases hex with ⟨i, hi⟩
    have hprod : (∏ j : K, blockOpMat B₁ B₂ G₁ G₂ .free j (b j) (b' j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [blockOpMat, hi])
    rw [hprod, zero_mul]
  · intro hb; exact absurd (Finset.mem_univ b) hb

private lemma sum_pi_update_splitK (i₀ : K) (f : (∀ i : K, I i) → ℝ) :
    (∑ b : (∀ i : K, I i), f b) =
    ∑ bR : (∀ i : (Finset.univ \ ({i₀} : Finset K) : Finset K), I i),
      ∑ x : I i₀, f (Function.update
        (fun j => if hj : j = i₀ then cast (congrArg I hj.symm) x
          else bR ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, by simpa using hj⟩⟩) i₀ x) := by
  let e : (∀ i : (Finset.univ \ ({i₀} : Finset K) : Finset K), I i) × I i₀ ≃
      (∀ i : K, I i) :=
    { toFun := fun ⟨bR, x⟩ j =>
        if hj : j = i₀ then cast (congrArg I hj.symm) x
        else bR ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, by simpa using hj⟩⟩
      invFun := fun b => (fun i => b i.val, b i₀)
      left_inv := fun ⟨bR, x⟩ => by
        refine Prod.ext ?_ ?_
        · funext ⟨j, hj⟩
          have hne : j ≠ i₀ := by simpa using (Finset.mem_sdiff.mp hj).2
          simp [hne]
        · simp
      right_inv := fun b => by
        funext j; by_cases hj : j = i₀
        · subst hj; simp
        · simp [hj] }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro bR _
  apply Finset.sum_congr rfl; intro x _
  congr 1; funext j; by_cases hj : j = i₀
  · subst hj; simp [e, Function.update]
  · simp [e, Function.update, hj]

private lemma singleton_update_eqK (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (W₁ W₂ : (∀ i : K, I i) → ℝ) (i₀ : K)
    (hX : ∀ (a : I_A) (bR : ∀ i : (Finset.univ \ ({i₀} : Finset K) : Finset K), I i),
      ∑ bS : (∀ i : ({i₀} : Finset K), I i),
        (∏ i : ({i₀} : Finset K), B₁ i.val a (bS i)) * W₁ (mergeSub (I := I) {i₀} bS bR) =
      ∑ bS : (∀ i : ({i₀} : Finset K), I i),
        (∏ i : ({i₀} : Finset K), B₂ i.val a (bS i)) * W₂ (mergeSub (I := I) {i₀} bS bR))
    (a : I_A) (b : ∀ i : K, I i) :
    (∑ x : I i₀, B₁ i₀ a x * W₁ (Function.update b i₀ x)) =
    (∑ x : I i₀, B₂ i₀ a x * W₂ (Function.update b i₀ x)) := by
  let bR : ∀ i : (Finset.univ \ ({i₀} : Finset K) : Finset K), I i := fun i => b i.val
  have h := hX a bR
  let e : I i₀ ≃ (∀ i : ({i₀} : Finset K), I i) :=
    { toFun := fun x i => cast (congrArg I (Finset.mem_singleton.mp i.2).symm) x
      invFun := fun f => f ⟨i₀, Finset.mem_singleton_self i₀⟩
      left_inv := fun _ => rfl
      right_inv := fun f => by
        funext ⟨j, hj⟩; have hji : j = i₀ := Finset.mem_singleton.mp hj; subst hji; rfl }
  have hrew : ∀ (B : ∀ i : K, I_A → I i → ℝ) (W : (∀ i : K, I i) → ℝ),
      (∑ bS : (∀ i : ({i₀} : Finset K), I i),
        (∏ i : ({i₀} : Finset K), B i.val a (bS i)) * W (mergeSub (I := I) {i₀} bS bR)) =
      ∑ x : I i₀, B i₀ a x * W (Function.update b i₀ x) := fun B W => by
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl; intro x _
    have hprod : (∏ i : ({i₀} : Finset K), B i.val a (e x i)) = B i₀ a x := by
      rw [Finset.prod_eq_single ⟨i₀, Finset.mem_singleton_self i₀⟩]
      · rfl
      · intro ⟨j, hj⟩ _ hne; exact absurd (Subtype.ext (Finset.mem_singleton.mp hj)) hne
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hmerge : mergeSub (I := I) {i₀} (e x) bR = Function.update b i₀ x := by
      funext j; by_cases hj : j = i₀
      · subst hj; simp [mergeSub, e, Function.update]
      · have hjnot : j ∉ ({i₀} : Finset K) := by simpa using hj
        simp [mergeSub, hjnot, bR, Function.update, hj]
    rw [hprod, hmerge]
  rw [← hrew B₁ W₁, ← hrew B₂ W₂]; exact h

private lemma sum_B_blockOpMat_proj {i₀ : K} (B : I_A → I i₀ → ℝ) (G : Matrix (I i₀) I_A ℝ)
    (hG : Matrix.of B * G * Matrix.of B = Matrix.of B) (a : I_A) (x : I i₀) :
    (∑ b : I i₀, B a b * (∑ a' : I_A, G b a' * B a' x)) = B a x := by
  have hEntry := congrFun (congrFun hG a) x
  calc (∑ b : I i₀, B a b * (∑ a' : I_A, G b a' * B a' x))
      = ∑ b : I i₀, ∑ a' : I_A, (B a b * G b a') * B a' x := by
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a' _; ring
    _ = ∑ a' : I_A, (∑ b : I i₀, B a b * G b a') * B a' x := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a' _; rw [Finset.sum_mul]
    _ = B a x := by simpa [Matrix.mul_apply] using hEntry

private lemma applyBlockOps_swap_coord (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ i : K, Matrix (I i) I_A ℝ)
    (W₁ W₂ : (∀ i : K, I i) → ℝ)
    (op : K → BlockOpKind) (i₀ : K)
    (hX : ∀ (a : I_A) (bR : ∀ i : (Finset.univ \ ({i₀} : Finset K) : Finset K), I i),
      ∑ bS : (∀ i : ({i₀} : Finset K), I i),
        (∏ i : ({i₀} : Finset K), B₁ i.val a (bS i)) * W₁ (mergeSub (I := I) {i₀} bS bR) =
      ∑ bS : (∀ i : ({i₀} : Finset K), I i),
        (∏ i : ({i₀} : Finset K), B₂ i.val a (bS i)) * W₂ (mergeSub (I := I) {i₀} bS bR))
    (k₁ k₂ : BlockOpKind)
    (hpair : (k₁ = .proj1 ∧ k₂ = .leftFact) ∨ (k₁ = .rightFact ∧ k₂ = .proj2))
    (b : ∀ i : K, I i) :
    applyBlockOps B₁ B₂ G₁ G₂ (Function.update op i₀ k₁) W₁ b =
    applyBlockOps B₁ B₂ G₁ G₂ (Function.update op i₀ k₂) W₂ b := by
  unfold applyBlockOps
  rw [sum_pi_update_splitK i₀, sum_pi_update_splitK i₀]
  apply Finset.sum_congr rfl; intro bR _
  let base : ∀ i : K, I i := fun j =>
    if hj : j = i₀ then cast (congrArg I hj.symm) (b i₀)
    else bR ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, by simpa using hj⟩⟩
  have hupd_eq : ∀ x : I i₀,
      Function.update
        (fun j => if hj : j = i₀ then cast (congrArg I hj.symm) x
          else bR ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, by simpa using hj⟩⟩) i₀ x =
      Function.update base i₀ x := fun x => by
    funext j; by_cases hj : j = i₀
    · subst hj; simp [Function.update]
    · simp [Function.update, base, hj]
  simp_rw [hupd_eq]
  have hfac : ∀ (kk : BlockOpKind) (W : (∀ i : K, I i) → ℝ) (x : I i₀),
      (∏ i : K, blockOpMat B₁ B₂ G₁ G₂ (Function.update op i₀ kk i) i (b i)
        (Function.update base i₀ x i)) * W (Function.update base i₀ x) =
      (∏ i ∈ Finset.univ.erase i₀, blockOpMat B₁ B₂ G₁ G₂ (op i) i (b i) (base i)) *
      (blockOpMat B₁ B₂ G₁ G₂ kk i₀ (b i₀) x * W (Function.update base i₀ x)) := fun kk W x => by
    have hprod : (∏ i : K, blockOpMat B₁ B₂ G₁ G₂ (Function.update op i₀ kk i) i (b i)
          (Function.update base i₀ x i)) =
        blockOpMat B₁ B₂ G₁ G₂ kk i₀ (b i₀) x *
        ∏ i ∈ Finset.univ.erase i₀, blockOpMat B₁ B₂ G₁ G₂ (op i) i (b i) (base i) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      congr 1
      · simp [Function.update]
      · apply Finset.prod_congr rfl; intro j hj
        simp [Function.update, Finset.ne_of_mem_erase hj]
    rw [hprod]; ring
  simp_rw [hfac, ← Finset.mul_sum]
  congr 1
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [blockOpMat, Finset.sum_mul]
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1; exact singleton_update_eqK B₁ B₂ W₁ W₂ i₀ hX a base
  · simp only [blockOpMat, Finset.sum_mul]
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1; exact singleton_update_eqK B₁ B₂ W₁ W₂ i₀ hX a base

/-- Single-step invariance of `evalBlockOpState` under `BlockOpSwapStep`. -/
lemma evalBlockOpState_step {ℱ : Finset (Finset K)}
    (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ i : K, Matrix (I i) I_A ℝ)
    (W₁ W₂ : (∀ i : K, I i) → ℝ)
    (hG₁ : ∀ i : K, Matrix.of (B₁ i) * G₁ i * Matrix.of (B₁ i) = Matrix.of (B₁ i))
    (hG₂ : ∀ i : K, Matrix.of (B₂ i) * G₂ i * Matrix.of (B₂ i) = Matrix.of (B₂ i))
    (hK : ∀ b : (∀ i : K, I i),
      (∑ a : I_A, p₁ a * ∏ i : K, B₁ i a (b i)) =
      (∑ a : I_A, p₂ a * ∏ i : K, B₂ i a (b i)))
    (hX : ∀ S ∈ ℱ, ∀ (a : I_A) (bR : ∀ i : (Finset.univ \ S : Finset K), I i),
      ∑ bS : (∀ i : S, I i), (∏ i : S, B₁ i.val a (bS i)) * W₁ (mergeSub (I := I) S bS bR) =
      ∑ bS : (∀ i : S, I i), (∏ i : S, B₂ i.val a (bS i)) * W₂ (mergeSub (I := I) S bS bR))
    {st₁ st₂ : BlockOpState K} (hst : BlockOpSwapStep ℱ st₁ st₂) :
    evalBlockOpState p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ st₁ =
    evalBlockOpState p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ st₂ := by
  have hProjStep : ∀ (sK sW : Bool) (mask : K → Bool) (op : K → BlockOpKind) (i₀ : K)
      (bFlag : Bool) (pk : BlockOpKind) (hm : mask i₀ = bFlag) (ho : op i₀ = .free)
      (hpk : (bFlag = false ∧ pk = .proj1) ∨ (bFlag = true ∧ pk = .proj2)),
      evalBlockOpState p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ ⟨sK, sW, mask, op⟩ =
      evalBlockOpState p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ ⟨sK, sW, mask, Function.update op i₀ pk⟩ := by
    intro sK sW mask op i₀ bFlag pk hm ho hpk
    unfold evalBlockOpState
    apply Finset.sum_congr rfl; intro a _; congr 1
    unfold applyBlockOps
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b' _
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    congr 1
    rw [sum_pi_update_splitK i₀, sum_pi_update_splitK i₀]
    apply Finset.sum_congr rfl; intro bR _
    let base : ∀ i : K, I i := fun j =>
      if hj : j = i₀ then cast (congrArg I hj.symm) (b' i₀)
      else bR ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, by simpa using hj⟩⟩
    have hupd_eq : ∀ x : I i₀,
        Function.update
          (fun j => if hj : j = i₀ then cast (congrArg I hj.symm) x
            else bR ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, by simpa using hj⟩⟩) i₀ x =
        Function.update base i₀ x := fun x => by
      funext j; by_cases hj : j = i₀
      · subst hj; simp [Function.update]
      · simp [Function.update, base, hj]
    simp_rw [hupd_eq]
    have hfac : ∀ (kk : BlockOpKind) (x : I i₀),
        (∏ i : K, (if mask i then B₂ i else B₁ i) a (Function.update base i₀ x i)) *
        (∏ i : K, blockOpMat B₁ B₂ G₁ G₂ (Function.update op i₀ kk i) i
          (Function.update base i₀ x i) (b' i)) =
        ((∏ i ∈ Finset.univ.erase i₀, (if mask i then B₂ i else B₁ i) a (base i)) *
         (∏ i ∈ Finset.univ.erase i₀, blockOpMat B₁ B₂ G₁ G₂ (op i) i (base i) (b' i))) *
        ((if bFlag then B₂ i₀ else B₁ i₀) a x * blockOpMat B₁ B₂ G₁ G₂ kk i₀ x (b' i₀)) := fun kk x => by
      have h1 : (∏ i : K, (if mask i then B₂ i else B₁ i) a (Function.update base i₀ x i)) =
          (if bFlag then B₂ i₀ else B₁ i₀) a x *
          ∏ i ∈ Finset.univ.erase i₀, (if mask i then B₂ i else B₁ i) a (base i) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        congr 1
        · simp [Function.update, hm]
        · apply Finset.prod_congr rfl; intro j hj; simp [Function.update, Finset.ne_of_mem_erase hj]
      have h2 : (∏ i : K, blockOpMat B₁ B₂ G₁ G₂ (Function.update op i₀ kk i) i
            (Function.update base i₀ x i) (b' i)) =
          blockOpMat B₁ B₂ G₁ G₂ kk i₀ x (b' i₀) *
          ∏ i ∈ Finset.univ.erase i₀, blockOpMat B₁ B₂ G₁ G₂ (op i) i (base i) (b' i) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        congr 1
        · simp [Function.update]
        · apply Finset.prod_congr rfl; intro j hj; simp [Function.update, Finset.ne_of_mem_erase hj]
      rw [h1, h2]; ring
    have hL : ∀ x : I i₀,
        (∏ i : K, (if mask i then B₂ i else B₁ i) a (Function.update base i₀ x i)) *
        (∏ i : K, blockOpMat B₁ B₂ G₁ G₂ (op i) i (Function.update base i₀ x i) (b' i)) =
        ((∏ i ∈ Finset.univ.erase i₀, (if mask i then B₂ i else B₁ i) a (base i)) *
         (∏ i ∈ Finset.univ.erase i₀, blockOpMat B₁ B₂ G₁ G₂ (op i) i (base i) (b' i))) *
        ((if bFlag then B₂ i₀ else B₁ i₀) a x * blockOpMat B₁ B₂ G₁ G₂ .free i₀ x (b' i₀)) := fun x => by
      have heq : Function.update op i₀ .free = op := by
        funext j; by_cases hj : j = i₀
        · subst hj; simp [Function.update, ho]
        · simp [Function.update, hj]
      simpa [heq] using hfac .free x
    simp_rw [hL, hfac pk, ← Finset.mul_sum]
    congr 1
    rcases hpk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [blockOpMat, Bool.false_eq_true, ↓reduceIte]
      rw [Finset.sum_eq_single (b' i₀)]
      · simp only [↓reduceIte, mul_one]
        exact (sum_B_blockOpMat_proj (B₁ i₀) (G₁ i₀) (hG₁ i₀) a (b' i₀)).symm
      · intro x _ hne; simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [blockOpMat, ↓reduceIte]
      rw [Finset.sum_eq_single (b' i₀)]
      · simp only [↓reduceIte, mul_one]
        exact (sum_B_blockOpMat_proj (B₂ i₀) (G₂ i₀) (hG₂ i₀) a (b' i₀)).symm
      · intro x _ hne; simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  cases hst with
  | swapK12 sW op =>
    unfold evalBlockOpState
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.mul_sum]
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    congr 1; exact hK b
  | swapK21 sW op =>
    unfold evalBlockOpState
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.mul_sum]
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    congr 1; exact (hK b).symm
  | swapSet sK sW mask op S hS hmask hop =>
    unfold evalBlockOpState
    apply Finset.sum_congr rfl; intro a _; congr 1
    have hspS : ∀ bS bR, (splitPi (I := I) S).symm (bS, bR) = mergeSub (I := I) S bS bR := fun _ _ => rfl
    have hSide : ∀ (s : Bool) (m' : K → Bool),
        (∀ i ∈ S, m' i = s) → (∀ i ∉ S, m' i = mask i) →
        (∑ b : (∀ i : K, I i),
          (∏ i : K, (if m' i then B₂ i else B₁ i) a (b i)) *
          applyBlockOps B₁ B₂ G₁ G₂ op (if s then W₂ else W₁) b) =
        ∑ bR : (∀ i : (Finset.univ \ S : Finset K), I i),
          (∏ i : (Finset.univ \ S : Finset K), (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) *
          ∑ bR' : (∀ i : (Finset.univ \ S : Finset K), I i),
            (∏ i : (Finset.univ \ S : Finset K),
              blockOpMat B₁ B₂ G₁ G₂ (op i.val) i.val (bR i) (bR' i)) *
            (∑ bS : (∀ i : S, I i),
              (∏ i : S, (if s then B₂ i.val else B₁ i.val) a (bS i)) *
              (if s then W₂ else W₁) (mergeSub (I := I) S bS bR')) := by
      intro s m' hmS hmC
      rw [← Equiv.sum_comp (splitPi (I := I) S).symm, Fintype.sum_prod_type]
      simp_rw [hspS]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro bR _
      have hterm : ∀ bS : (∀ i : S, I i),
          (∏ i : K, (if m' i then B₂ i else B₁ i) a (mergeSub (I := I) S bS bR i)) *
          applyBlockOps B₁ B₂ G₁ G₂ op (if s then W₂ else W₁) (mergeSub (I := I) S bS bR) =
          (∏ i : (Finset.univ \ S : Finset K), (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) *
          ∑ bR' : (∀ i : (Finset.univ \ S : Finset K), I i),
            (∏ i : (Finset.univ \ S : Finset K),
              blockOpMat B₁ B₂ G₁ G₂ (op i.val) i.val (bR i) (bR' i)) *
            ((∏ i : S, (if s then B₂ i.val else B₁ i.val) a (bS i)) *
              (if s then W₂ else W₁) (mergeSub (I := I) S bS bR')) := fun bS => by
        have hBprod : (∏ i : K, (if m' i then B₂ i else B₁ i) a (mergeSub (I := I) S bS bR i)) =
            (∏ i : (Finset.univ \ S : Finset K), (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) *
            (∏ i : S, (if s then B₂ i.val else B₁ i.val) a (bS i)) := by
          rw [← Finset.prod_sdiff (Finset.subset_univ S)]
          congr 1
          · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _
            have hi : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2
            simp [mergeSub, hi, hmC i.val hi]
          · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _
            simp [mergeSub, i.2, hmS i.val i.2]
        have hAp : applyBlockOps B₁ B₂ G₁ G₂ op (if s then W₂ else W₁) (mergeSub (I := I) S bS bR) =
            ∑ bR' : (∀ i : (Finset.univ \ S : Finset K), I i),
              (∏ i : (Finset.univ \ S : Finset K),
                blockOpMat B₁ B₂ G₁ G₂ (op i.val) i.val (bR i) (bR' i)) *
              (if s then W₂ else W₁) (mergeSub (I := I) S bS bR') := by
          unfold applyBlockOps
          rw [← Equiv.sum_comp (splitPi (I := I) S).symm, Fintype.sum_prod_type]
          simp_rw [hspS]
          rw [Finset.sum_eq_single bS]
          · apply Finset.sum_congr rfl; intro bR' _
            congr 1
            rw [← Finset.prod_sdiff (Finset.subset_univ S)]
            have h1 : (∏ i ∈ S, blockOpMat B₁ B₂ G₁ G₂ (op i) i
                (mergeSub (I := I) S bS bR i) (mergeSub (I := I) S bS bR' i)) = 1 :=
              Finset.prod_eq_one fun i hi => by simp [mergeSub, hi, hop i hi, blockOpMat]
            rw [h1, mul_one, ← Finset.prod_coe_sort]
            apply Finset.prod_congr rfl; intro i _
            have hi : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2; simp [mergeSub, hi]
          · intro bS' _ hne
            apply Finset.sum_eq_zero; intro bR' _
            have hex : ∃ i : S, bS i ≠ bS' i := by
              by_contra hall; push Not at hall; exact hne (funext hall).symm
            rcases hex with ⟨i, hi⟩
            have h0 : (∏ j : K, blockOpMat B₁ B₂ G₁ G₂ (op j) j
                (mergeSub (I := I) S bS bR j) (mergeSub (I := I) S bS' bR' j)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i.val) (by
                simp [mergeSub, i.2, hop i.val i.2, blockOpMat, hi])
            rw [h0, zero_mul]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hBprod, hAp, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro bR' _; ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro bR' _
      simp_rw [← Finset.mul_sum]
    rw [hSide sW mask hmask (fun _ _ => rfl),
        hSide (!sW) (fun i => if i ∈ S then !sW else mask i)
          (fun i hi => by simp [hi]) (fun i hi => by simp [hi])]
    apply Finset.sum_congr rfl; intro bR _; congr 1
    apply Finset.sum_congr rfl; intro bR' _; congr 1
    cases sW
    · simpa using hX S hS a bR'
    · simpa using (hX S hS a bR').symm
  | insProj1 sK sW mask op i₀ hm ho =>
    exact hProjStep sK sW mask op i₀ false .proj1 hm ho (Or.inl ⟨rfl, rfl⟩)
  | remProj1 sK sW mask op i₀ hm ho =>
    have hrev := hProjStep sK sW mask (Function.update op i₀ .free) i₀ false .proj1 hm
      (by simp [Function.update]) (Or.inl ⟨rfl, rfl⟩)
    have hupd : Function.update (Function.update op i₀ .free) i₀ .proj1 = op := by
      funext j; by_cases hj : j = i₀
      · subst hj; simp [Function.update, ho]
      · simp [Function.update, hj]
    rw [hupd] at hrev; exact hrev.symm
  | insProj2 sK sW mask op i₀ hm ho =>
    exact hProjStep sK sW mask op i₀ true .proj2 hm ho (Or.inr ⟨rfl, rfl⟩)
  | remProj2 sK sW mask op i₀ hm ho =>
    have hrev := hProjStep sK sW mask (Function.update op i₀ .free) i₀ true .proj2 hm
      (by simp [Function.update]) (Or.inr ⟨rfl, rfl⟩)
    have hupd : Function.update (Function.update op i₀ .free) i₀ .proj2 = op := by
      funext j; by_cases hj : j = i₀
      · subst hj; simp [Function.update, ho]
      · simp [Function.update, hj]
    rw [hupd] at hrev; exact hrev.symm
  | swapP1L sK mask op i₀ hi₀ ho =>
    unfold evalBlockOpState
    apply Finset.sum_congr rfl; intro a _; congr 1
    apply Finset.sum_congr rfl; intro b _; congr 1
    have hop : Function.update op i₀ .proj1 = op := by
      funext j; by_cases hj : j = i₀
      · subst hj; simp [Function.update, ho]
      · simp [Function.update, hj]
    simpa [hop] using applyBlockOps_swap_coord B₁ B₂ G₁ G₂ W₁ W₂ op i₀ (hX {i₀} hi₀)
      .proj1 .leftFact (Or.inl ⟨rfl, rfl⟩) b
  | swapLP1 sK mask op i₀ hi₀ ho =>
    unfold evalBlockOpState
    apply Finset.sum_congr rfl; intro a _; congr 1
    apply Finset.sum_congr rfl; intro b _; congr 1
    have hop : Function.update op i₀ .leftFact = op := by
      funext j; by_cases hj : j = i₀
      · subst hj; simp [Function.update, ho]
      · simp [Function.update, hj]
    simpa [hop] using (applyBlockOps_swap_coord B₁ B₂ G₁ G₂ W₁ W₂ op i₀ (hX {i₀} hi₀)
      .proj1 .leftFact (Or.inl ⟨rfl, rfl⟩) b).symm
  | swapQ2R sK mask op i₀ hi₀ ho =>
    unfold evalBlockOpState
    apply Finset.sum_congr rfl; intro a _; congr 1
    apply Finset.sum_congr rfl; intro b _; congr 1
    have hop : Function.update op i₀ .proj2 = op := by
      funext j; by_cases hj : j = i₀
      · subst hj; simp [Function.update, ho]
      · simp [Function.update, hj]
    simpa [hop] using (applyBlockOps_swap_coord B₁ B₂ G₁ G₂ W₁ W₂ op i₀ (hX {i₀} hi₀)
      .rightFact .proj2 (Or.inr ⟨rfl, rfl⟩) b).symm
  | swapRQ2 sK mask op i₀ hi₀ ho =>
    unfold evalBlockOpState
    apply Finset.sum_congr rfl; intro a _; congr 1
    apply Finset.sum_congr rfl; intro b _; congr 1
    have hop : Function.update op i₀ .rightFact = op := by
      funext j; by_cases hj : j = i₀
      · subst hj; simp [Function.update, ho]
      · simp [Function.update, hj]
    simpa [hop] using applyBlockOps_swap_coord B₁ B₂ G₁ G₂ W₁ W₂ op i₀ (hX {i₀} hi₀)
      .rightFact .proj2 (Or.inr ⟨rfl, rfl⟩) b

/-- **HEADLINE THEOREM 1 — General Disjoint-Block `BlockOpSwap` Tensor Soundness (`tensorBlockOpSwap_eq`):**
For ANY finite index type `K`, ANY finite anchor type `I_A`, ANY finite leg types `I : K → Type`,
and ANY unconstrained signed real tensors `(p₁, B₁, W₁)` vs `(p₂, B₂, W₂)` (ZERO positivity, ZERO
full-rank assumptions!): any `BlockOpSwapStep ℱ` path from `(false, false, false^K, free^K)` to
`(true, true, true^K, free^K)` implies `T₁ = T₂`! -/
theorem tensorBlockOpSwap_eq (ℱ : Finset (Finset K))
    (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (W₁ W₂ : (∀ i : K, I i) → ℝ)
    (hK : ∀ b : (∀ i : K, I i),
      (∑ a : I_A, p₁ a * ∏ i : K, B₁ i a (b i)) =
      (∑ a : I_A, p₂ a * ∏ i : K, B₂ i a (b i)))
    (hX : ∀ S ∈ ℱ, ∀ (a : I_A) (bR : ∀ i : (Finset.univ \ S : Finset K), I i),
      ∑ bS : (∀ i : S, I i), (∏ i : S, B₁ i.val a (bS i)) * W₁ (mergeSub (I := I) S bS bR) =
      ∑ bS : (∀ i : S, I i), (∏ i : S, B₂ i.val a (bS i)) * W₂ (mergeSub (I := I) S bS bR))
    (hpath : Relation.ReflTransGen (BlockOpSwapStep ℱ)
      ⟨false, false, fun _ => false, fun _ => .free⟩
      ⟨true, true, fun _ => true, fun _ => .free⟩) :
    (∑ a : I_A, ∑ b : (∀ i : K, I i), p₁ a * (∏ i : K, B₁ i a (b i)) * W₁ b) =
    (∑ a : I_A, ∑ b : (∀ i : K, I i), p₂ a * (∏ i : K, B₂ i a (b i)) * W₂ b) := by
  have hG₁_ex : ∀ i : K, ∃ G : Matrix (I i) I_A ℝ,
      Matrix.of (B₁ i) * G * Matrix.of (B₁ i) = Matrix.of (B₁ i) :=
    fun i => exists_generalized_inverse (Matrix.of (B₁ i))
  have hG₂_ex : ∀ i : K, ∃ G : Matrix (I i) I_A ℝ,
      Matrix.of (B₂ i) * G * Matrix.of (B₂ i) = Matrix.of (B₂ i) :=
    fun i => exists_generalized_inverse (Matrix.of (B₂ i))
  let G₁ : ∀ i : K, Matrix (I i) I_A ℝ := fun i => Classical.choose (hG₁_ex i)
  let G₂ : ∀ i : K, Matrix (I i) I_A ℝ := fun i => Classical.choose (hG₂_ex i)
  have hG₁ : ∀ i : K, Matrix.of (B₁ i) * G₁ i * Matrix.of (B₁ i) = Matrix.of (B₁ i) :=
    fun i => Classical.choose_spec (hG₁_ex i)
  have hG₂ : ∀ i : K, Matrix.of (B₂ i) * G₂ i * Matrix.of (B₂ i) = Matrix.of (B₂ i) :=
    fun i => Classical.choose_spec (hG₂_ex i)
  have hgen : ∀ st₁ st₂, Relation.ReflTransGen (BlockOpSwapStep ℱ) st₁ st₂ →
      evalBlockOpState p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ st₁ =
      evalBlockOpState p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ st₂ := by
    intro st₁ st₂ hp
    induction hp with
    | refl => rfl
    | tail _ hst ih => exact ih.trans (evalBlockOpState_step p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ hG₁ hG₂ hK hX hst)
  have heq := hgen _ _ hpath
  unfold evalBlockOpState at heq
  simp only [Bool.false_eq_true, ↓reduceIte, applyBlockOps_free, Finset.mul_sum] at heq
  simpa only [mul_assoc] using heq

end BlockOpSoundness

end BlockOpSwapEngine

/-! ### Part 2: Arbitrary Semi-Markovian ADMG Lifting of `BlockOpSwap` -/

section ADMGBlockOpSwap

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

private def patchB {D : ObsDomain V} (S : Finset V) (x : ∀ v : S, D.Dom v.val)
    (obs : ObsAssign D) : ObsAssign D :=
  fun v => if h : v ∈ S then x ⟨v, h⟩ else obs v

private lemma patchB_notMem {D : ObsDomain V} {S : Finset V}
    (x : ∀ v : S, D.Dom v.val) (obs : ObsAssign D) {w : V} (hw : w ∉ S) :
    patchB S x obs w = obs w := by simp [patchB, hw]

private lemma apply_dep_eqB {D : ObsDomain V} {K : Type} {S : Finset K} {I : K → Finset V}
    (x : ∀ i : S, ∀ v : I i.val, D.Dom v.val) {v : V} {j i : S}
    (heq : j = i) (hj : v ∈ I j.val) (hi : v ∈ I i.val) :
    x j ⟨v, hj⟩ = x i ⟨v, hi⟩ := by subst heq; rfl

private noncomputable def patchBiUnionB {D : ObsDomain V} {K : Type} [DecidableEq K]
    (S : Finset K) (I : K → Finset V)
    (_hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I i) (I j))
    (x : ∀ i : S, ∀ v : I i.val, D.Dom v.val) (obs : ObsAssign D) : ObsAssign D :=
  fun v =>
    if h : ∃ i : S, v ∈ I i.val then
      x (Classical.choose h) ⟨v, Classical.choose_spec h⟩
    else obs v

private lemma patchBiUnionB_mem {D : ObsDomain V} {K : Type} [DecidableEq K]
    {S : Finset K} {I : K → Finset V}
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I i) (I j))
    (x : ∀ i : S, ∀ v : I i.val, D.Dom v.val) (obs : ObsAssign D)
    {i : K} (hi : i ∈ S) {v : V} (hv : v ∈ I i) :
    patchBiUnionB S I hdisj x obs v = x ⟨i, hi⟩ ⟨v, hv⟩ := by
  unfold patchBiUnionB
  have hex : ∃ j : S, v ∈ I j.val := ⟨⟨i, hi⟩, hv⟩
  rw [dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  have heq : Classical.choose hex = ⟨i, hi⟩ := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj _ (Classical.choose hex).2 _ hi (fun h => hne (Subtype.ext h))) hspec hv
  exact apply_dep_eqB x heq hspec hv

private lemma patchBiUnionB_notMem {D : ObsDomain V} {K : Type} [DecidableEq K]
    {S : Finset K} {I : K → Finset V}
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I i) (I j))
    (x : ∀ i : S, ∀ v : I i.val, D.Dom v.val) (obs : ObsAssign D)
    {v : V} (hv : v ∉ S.biUnion I) :
    patchBiUnionB S I hdisj x obs v = obs v := by
  unfold patchBiUnionB
  have hno : ¬ ∃ j : S, v ∈ I j.val := by
    rintro ⟨j, hj⟩; exact hv (Finset.mem_biUnion.mpr ⟨j.val, j.2, hj⟩)
  rw [dite_eq_right hno]

private lemma QXY_sum_patchB {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel G D) (X Y : Finset V) (obs : ObsAssign D) :
    M.QXY X Y obs =
      ∑ x : (∀ v : (Finset.univ \ (X ∪ Y) : Finset V), D.Dom v.val),
        M.Q (Finset.univ \ Y) (patchB (Finset.univ \ (X ∪ Y)) x obs) := by
  unfold CausalModel.QXY
  refine Finset.sum_bij (fun o' _ v => o' v.val) (fun _ _ => Finset.mem_univ _)
    (fun o₁ ho₁ o₂ ho₂ heq => by
      funext v; by_cases hv : v ∈ X ∪ Y
      · exact ((Finset.mem_filter.mp ho₁).2 v hv).trans ((Finset.mem_filter.mp ho₂).2 v hv).symm
      · exact congrFun heq ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩)
    (fun x _ => ⟨patchB (Finset.univ \ (X ∪ Y)) x obs,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => by simp [patchB, hv]⟩,
      funext fun v => by simp [patchB, v.2]⟩)
    (fun o' ho' => by
      congr 1; funext v; by_cases hv : v ∈ Finset.univ \ (X ∪ Y)
      · simp [patchB, hv]
      · simp only [patchB, hv, ↓reduceDIte]
        have hvXY : v ∈ X ∪ Y := by
          by_contra hnot; exact hv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩)
        exact (Finset.mem_filter.mp ho').2 v hvXY)

private def equivSubB (D : ObsDomain V) {S₁ S₂ : Finset V} (h : S₁ = S₂) :
    (∀ v : S₁, D.Dom v.val) ≃ (∀ v : S₂, D.Dom v.val) where
  toFun x v := x ⟨v.val, h ▸ v.2⟩
  invFun y v := y ⟨v.val, h.symm ▸ v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma patchB_equivSub {D : ObsDomain V} {S₁ S₂ : Finset V} (h : S₁ = S₂)
    (y : ∀ v : S₂, D.Dom v.val) (obs : ObsAssign D) :
    patchB S₁ ((equivSubB D h).symm y) obs = patchB S₂ y obs := by subst h; rfl

private def splitDisjB {D : ObsDomain V} {A B : Finset V} (hAB : Disjoint A B) :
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

private lemma patchB_union {D : ObsDomain V} {A B : Finset V} (hAB : Disjoint A B)
    (xA : ∀ v : A, D.Dom v.val) (xB : ∀ v : B, D.Dom v.val) (obs : ObsAssign D) :
    patchB (A ∪ B) ((splitDisjB hAB).symm (xA, xB)) obs = patchB A xA (patchB B xB obs) := by
  funext v; by_cases hvA : v ∈ A
  · simp [patchB, splitDisjB, hvA]
  · by_cases hvB : v ∈ B <;> simp [patchB, splitDisjB, hvA, hvB]

private noncomputable def splitBiUnionB {D : ObsDomain V} {K : Type} [DecidableEq K]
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
    exact apply_dep_eqB y heq hspec v.2

private lemma patchB_biUnion {D : ObsDomain V} {K : Type} [DecidableEq K]
    (S : Finset K) (I : K → Finset V)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I i) (I j))
    (y : ∀ i : S, ∀ v : I i.val, D.Dom v.val) (obs : ObsAssign D) :
    patchB (S.biUnion I) ((splitBiUnionB S I hdisj).symm y) obs = patchBiUnionB S I hdisj y obs := by
  funext v; by_cases hv : v ∈ S.biUnion I
  · rcases Finset.mem_biUnion.mp hv with ⟨i, hi, hvi⟩
    rw [patchBiUnionB_mem hdisj y obs hi hvi]
    simp only [patchB, hv, ↓reduceDIte, splitBiUnionB]
    have hex : ∃ j : S, v ∈ I j.val := ⟨⟨i, hi⟩, hvi⟩
    have hspec := Classical.choose_spec hex
    have heq : Classical.choose hex = ⟨i, hi⟩ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj _ (Classical.choose hex).2 _ hi (fun h => hne (Subtype.ext h))) hspec hvi
    exact apply_dep_eqB y heq hspec hvi
  · rw [patchBiUnionB_notMem hdisj y obs hv]; simp [patchB, hv]

private lemma Q_biUnion_pairwiseB {G : SemiMarkovianGraph V U} {D : ObsDomain V}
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

private lemma Q_dep_interB {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel G D) {B Msum R : Finset V}
    (hsub : (B ∪ paSet G B) ∩ Msum ⊆ R) {o₁ o₂ : ObsAssign D}
    (hag : AgreeOn (R ∪ (Finset.univ \ Msum)) o₁ o₂) :
    M.Q B o₁ = M.Q B o₂ := by
  apply Q_dep M B o₁ o₂; intro v hv
  by_cases hvM : v ∈ Msum
  · exact hag v (Finset.mem_union_left _ (hsub (Finset.mem_inter.mpr ⟨hv, hvM⟩)))
  · exact hag v (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvM⟩))

private lemma sdiff_sdiff_union_complB {A B : Finset V} (h : A ⊆ B) :
    Finset.univ \ ((B \ A) ∪ (Finset.univ \ B)) = A := by
  ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or, not_not]
  constructor
  · rintro ⟨h1, hvB⟩; by_contra hvA; exact h1 ⟨hvB, hvA⟩
  · intro hvA; exact ⟨fun h1 => h1.2 hvA, h hvA⟩

/-- **HEADLINE THEOREM 2 — Semi-Markovian ADMG Block Operator-Swap Theorem (`admgBlockOpSwap_PGIdentifiable`):**
Lifts `tensorBlockOpSwap_eq` to ANY finite semi-Markovian ADMG `G` with arbitrary multi-anchor
block `F_A`, arbitrary branch blocks `F : K → Finset V`, arbitrary sink block `F_W`, and arbitrary
internal bidirected confounders inside each block! -/
theorem admgBlockOpSwap_PGIdentifiable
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
    (hpath : Relation.ReflTransGen (BlockOpSwapStep ℱ)
      ⟨false, false, fun _ => false, fun _ => .free⟩
      ⟨true, true, fun _ => true, fun _ => .free⟩) :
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
      Q_biUnion_pairwiseB M' Finset.univ F (fun i _ j _ h => hF_F i j h)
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
      Q_biUnion_pairwiseB M' S F (fun i _ j _ h => hF_F i j h) (fun i _ j _ h => hlat_F_F i j h)]
  intro Dom M₁ M₂ hpos₁ hpos₂ heq obs
  let T_A := ∀ v : I_A, Dom.Dom v.val
  let T_I : K → Type := fun i => ∀ v : I i, Dom.Dom v.val
  let T_W := ∀ v : I_W, Dom.Dom v.val
  let patchI : (∀ i : K, T_I i) → ObsAssign Dom → ObsAssign Dom :=
    fun b o => patchBiUnionB Finset.univ I hII_disj' (fun i => b i.val) o
  let p_fn : CausalModel G Dom → T_A → ℝ := fun M' a => M'.Q F_A (patchB I_A a obs)
  let B_fn : CausalModel G Dom → ∀ i : K, T_A → T_I i → ℝ :=
    fun M' i a bi => M'.Q (F i) (patchB I_A a (patchB (I i) bi obs))
  let W_fn : CausalModel G Dom → (∀ i : K, T_I i) → ℝ :=
    fun M' b => ∑ xw : T_W, M'.Q F_W (patchB I_W xw (patchI b obs))
  have hK_sem := hK_id Dom M₁ M₂ hpos₁ hpos₂ heq
  have hK_eq : ∀ b : (∀ i : K, T_I i),
      (∑ a : T_A, p_fn M₁ a * ∏ i : K, B_fn M₁ i a (b i)) =
      (∑ a : T_A, p_fn M₂ a * ∏ i : K, B_fn M₂ i a (b i)) := by
    intro b
    have hK_eval : ∀ (M' : CausalModel G Dom),
        M'.QXY ((F_A ∪ Fall) \ I_A) (Finset.univ \ (F_A ∪ Fall)) (patchI b obs) =
        ∑ a : T_A, p_fn M' a * ∏ i : K, B_fn M' i a (b i) := by
      intro M'
      rw [QXY_sum_patchB]
      have hset1 : Finset.univ \ (((F_A ∪ Fall) \ I_A) ∪ (Finset.univ \ (F_A ∪ Fall))) = I_A :=
        sdiff_sdiff_union_complB hIA_sub_PK
      have hset2 : Finset.univ \ (Finset.univ \ (F_A ∪ Fall)) = F_A ∪ Fall := by ext v; simp
      rw [hset2, ← Equiv.sum_comp (equivSubB Dom hset1).symm]
      apply Finset.sum_congr rfl; intro a _
      rw [patchB_equivSub hset1, hQ_PK]
      have hA_e : M'.Q F_A (patchB I_A a (patchI b obs)) = p_fn M' a := by
        apply Q_dep_interB M' hdep_FA; intro v hv
        rcases Finset.mem_union.mp hv with hvA | hvOut
        · simp [patchB, hvA]
        · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
          have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
          have hvNotI : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
          simp [patchB, hvNotA, patchI, patchBiUnionB_notMem _ _ _ hvNotI]
      have hB_e : ∀ i : K, M'.Q (F i) (patchB I_A a (patchI b obs)) = B_fn M' i a (b i) := by
        intro i; apply Q_dep_interB M' (hdep_Fi i); intro v hv
        rcases Finset.mem_union.mp hv with hvAI | hvOut
        · rcases Finset.mem_union.mp hvAI with hvA | hvIi
          · simp [patchB, hvA]
          · have hvNotA : v ∉ I_A := Finset.disjoint_right.mp (hIA_I i) hvIi
            rw [patchB_notMem _ _ hvNotA]; simp only [patchB, hvNotA, hvIi, ↓reduceDIte]
            exact patchBiUnionB_mem hII_disj' (fun j => b j.val) obs (Finset.mem_univ i) hvIi
        · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
          have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
          have hvNotIi : v ∉ I i := fun h => hvNotM (hI_sub_M i h)
          have hvNotI : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
          simp [patchB, hvNotA, hvNotIi, patchI, patchBiUnionB_notMem _ _ _ hvNotI]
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
    let o0 : ObsAssign Dom := patchB I_A a (patchBiUnionB (Finset.univ \ S) I hR_disj' bR obs)
    have hX_eval : ∀ (M' : CausalModel G Dom),
        M'.QXY ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) (Finset.univ \ (S.biUnion F ∪ F_W)) o0 =
        ∑ bS : (∀ i : S, T_I i), (∏ i : S, B_fn M' i.val a (bS i)) * W_fn M' (mergeSub S bS bR) := by
      intro M'
      rw [QXY_sum_patchB]
      have hSI_sub : S.biUnion I ∪ I_W ⊆ S.biUnion F ∪ F_W := by
        refine Finset.union_subset (Finset.biUnion_subset.mpr fun i hi => ?_)
          (hIW_sub_FW.trans Finset.subset_union_right)
        exact (hI_sub_PS i).trans (Finset.union_subset_union (Finset.subset_biUnion_of_mem F hi) le_rfl)
      have hset1 : Finset.univ \ (((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) ∪
          (Finset.univ \ (S.biUnion F ∪ F_W))) = S.biUnion I ∪ I_W :=
        sdiff_sdiff_union_complB hSI_sub
      have hset2 : Finset.univ \ (Finset.univ \ (S.biUnion F ∪ F_W)) = S.biUnion F ∪ F_W := by ext v; simp
      have hd_SI_IW : Disjoint (S.biUnion I) I_W :=
        Finset.disjoint_left.mpr fun v hvS hvW => by
          rcases Finset.mem_biUnion.mp hvS with ⟨i, _, hvi⟩
          exact Finset.disjoint_left.mp (hI_IW i) hvi hvW
      rw [hset2, ← Equiv.sum_comp (equivSubB Dom hset1).symm,
        ← Equiv.sum_comp (splitDisjB hd_SI_IW).symm, Fintype.sum_prod_type,
        ← Equiv.sum_comp (splitBiUnionB S I hS_disj').symm]
      apply Finset.sum_congr rfl; intro bS _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro xw _
      rw [patchB_equivSub hset1, patchB_union hd_SI_IW, patchB_biUnion S I hS_disj', hQ_PS,
        ← Finset.prod_coe_sort]
      have hB_e : ∀ i : S,
          M'.Q (F i.val) (patchBiUnionB S I hS_disj' bS (patchB I_W xw o0)) =
          B_fn M' i.val a (bS i) := by
        intro i; apply Q_dep_interB M' (hdep_Fi i.val); intro v hv
        rcases Finset.mem_union.mp hv with hvAI | hvOut
        · rcases Finset.mem_union.mp hvAI with hvA | hvIi
          · have hvNotSI : v ∉ S.biUnion I := fun h => by
              rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩
              exact Finset.disjoint_left.mp (hIA_I j) hvA hj
            have hvNotIW : v ∉ I_W := Finset.disjoint_left.mp hIA_IW hvA
            rw [patchBiUnionB_notMem _ _ _ hvNotSI, patchB_notMem _ _ hvNotIW]
            simp [o0, patchB, hvA]
          · have hvNotA : v ∉ I_A := Finset.disjoint_right.mp (hIA_I i.val) hvIi
            rw [patchBiUnionB_mem hS_disj' bS _ i.2 hvIi]
            simp [patchB, hvNotA, hvIi]
        · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
          have hvNotSI : v ∉ S.biUnion I := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hI_sub_M j hj)
          have hvNotIW : v ∉ I_W := fun h => hvNotM (hIW_sub_M h)
          have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
          have hvNotRI : v ∉ (Finset.univ \ S).biUnion I := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hI_sub_M j hj)
          have hvNotIi : v ∉ I i.val := fun h => hvNotM (hI_sub_M i.val h)
          rw [patchBiUnionB_notMem _ _ _ hvNotSI, patchB_notMem _ _ hvNotIW]
          simp [o0, patchB, hvNotA, hvNotIi, patchBiUnionB_notMem _ _ _ hvNotRI]
      have hW_e :
          M'.Q F_W (patchBiUnionB S I hS_disj' bS (patchB I_W xw o0)) =
          M'.Q F_W (patchB I_W xw (patchI (mergeSub S bS bR) obs)) := by
        apply Q_dep_interB M' hdep_FW; intro v hv
        rcases Finset.mem_union.mp hv with hvIW | hvOut
        · rcases Finset.mem_union.mp hvIW with hvIall | hvIW'
          · rcases Finset.mem_biUnion.mp hvIall with ⟨i, _, hvi⟩
            have hvNotIW : v ∉ I_W := Finset.disjoint_left.mp (hI_IW i) hvi
            have hvNotA : v ∉ I_A := Finset.disjoint_right.mp (hIA_I i) hvi
            rw [patchB_notMem _ _ hvNotIW]; dsimp only [patchI]
            rw [patchBiUnionB_mem hII_disj' _ obs (Finset.mem_univ i) hvi]
            by_cases hiS : i ∈ S
            · rw [patchBiUnionB_mem hS_disj' bS _ hiS hvi]; simp [mergeSub, hiS]
            · have hvNotSI : v ∉ S.biUnion I := fun h => by
                rcases Finset.mem_biUnion.mp h with ⟨j, hjS, hvj⟩
                exact Finset.disjoint_left.mp (hI_I j i (fun h => hiS (h ▸ hjS))) hvj hvi
              rw [patchBiUnionB_notMem _ _ _ hvNotSI, patchB_notMem _ _ hvNotIW]
              simp only [o0, patchB, hvNotA, ↓reduceDIte]
              have hiR : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩
              rw [patchBiUnionB_mem hR_disj' bR obs hiR hvi]; simp [mergeSub, hiS]
          · have hvNotSI : v ∉ S.biUnion I := fun h => by
              rcases Finset.mem_biUnion.mp h with ⟨j, _, hvj⟩
              exact Finset.disjoint_left.mp (hI_IW j) hvj hvIW'
            rw [patchBiUnionB_notMem _ _ _ hvNotSI]; simp [patchB, hvIW']
        · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
          have hvNotSI : v ∉ S.biUnion I := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hI_sub_M j hj)
          have hvNotIW : v ∉ I_W := fun h => hvNotM (hIW_sub_M h)
          have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
          have hvNotRI : v ∉ (Finset.univ \ S).biUnion I := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hI_sub_M j hj)
          have hvNotIall : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
          rw [patchBiUnionB_notMem _ _ _ hvNotSI, patchB_notMem _ _ hvNotIW]
          simp [o0, patchB, hvNotA, hvNotIW, patchI, patchBiUnionB_notMem _ _ _ hvNotRI,
            patchBiUnionB_notMem _ _ _ hvNotIall]
      rw [hW_e]; congr 1; apply Finset.prod_congr rfl; intro i _; exact hB_e i
    rw [← hX_eval M₁, ← hX_eval M₂]; exact hX_sem o0
  have hT_eval : ∀ (M' : CausalModel G Dom),
      M'.QXY X_T (Finset.univ \ P_T) obs =
      ∑ a : T_A, ∑ b : (∀ i : K, T_I i), p_fn M' a * (∏ i : K, B_fn M' i a (b i)) * W_fn M' b := by
    intro M'
    rw [QXY_sum_patchB]
    have hset1 : Finset.univ \ (X_T ∪ (Finset.univ \ P_T)) = I_A ∪ Iall ∪ I_W := by
      rw [hI_part]; ext v
      simp only [Msum, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or, not_not]
      tauto
    have hset2 : Finset.univ \ (Finset.univ \ P_T) = P_T := by ext v; simp
    have hd_AI_W : Disjoint (I_A ∪ Iall) I_W :=
      Finset.disjoint_union_left.mpr ⟨hIA_IW, hIall_disj_IW⟩
    rw [hset2, ← Equiv.sum_comp (equivSubB Dom hset1).symm,
      ← Equiv.sum_comp (splitDisjB hd_AI_W).symm, Fintype.sum_prod_type,
      ← Equiv.sum_comp (splitDisjB hIA_disj_Iall).symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    rw [← Equiv.sum_comp (splitBiUnionB Finset.univ I hII_disj').symm]
    let eU : (∀ i : K, T_I i) ≃ (∀ i : (Finset.univ : Finset K), T_I i.val) :=
      { toFun := fun b i => b i.val, invFun := fun b i => b ⟨i, Finset.mem_univ i⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp eU]
    apply Finset.sum_congr rfl; intro b _
    dsimp only [W_fn]; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro xw _
    rw [patchB_equivSub hset1, patchB_union hd_AI_W, patchB_union hIA_disj_Iall,
      patchB_biUnion Finset.univ I hII_disj', hQ_PT]
    have hA_e : M'.Q F_A (patchB I_A a (patchBiUnionB Finset.univ I hII_disj' (eU b) (patchB I_W xw obs))) =
        p_fn M' a := by
      apply Q_dep_interB M' hdep_FA; intro v hv
      rcases Finset.mem_union.mp hv with hvA | hvOut
      · simp [patchB, hvA]
      · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
        have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
        have hvNotI : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
        have hvNotW : v ∉ I_W := fun h => hvNotM (hIW_sub_M h)
        simp [patchB, hvNotA, hvNotW, patchBiUnionB_notMem _ _ _ hvNotI]
    have hB_e : ∀ i : K,
        M'.Q (F i) (patchB I_A a (patchBiUnionB Finset.univ I hII_disj' (eU b) (patchB I_W xw obs))) =
        B_fn M' i a (b i) := by
      intro i; apply Q_dep_interB M' (hdep_Fi i); intro v hv
      rcases Finset.mem_union.mp hv with hvAI | hvOut
      · rcases Finset.mem_union.mp hvAI with hvA | hvIi
        · simp [patchB, hvA]
        · have hvNotA : v ∉ I_A := Finset.disjoint_right.mp (hIA_I i) hvIi
          rw [patchB_notMem _ _ hvNotA]; simp only [patchB, hvNotA, hvIi, ↓reduceDIte]
          exact patchBiUnionB_mem hII_disj' (eU b) _ (Finset.mem_univ i) hvIi
      · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
        have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
        have hvNotIi : v ∉ I i := fun h => hvNotM (hI_sub_M i h)
        have hvNotI : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
        have hvNotW : v ∉ I_W := fun h => hvNotM (hIW_sub_M h)
        simp [patchB, hvNotA, hvNotIi, hvNotW, patchBiUnionB_notMem _ _ _ hvNotI]
    have hW_e :
        M'.Q F_W (patchB I_A a (patchBiUnionB Finset.univ I hII_disj' (eU b) (patchB I_W xw obs))) =
        M'.Q F_W (patchB I_W xw (patchI b obs)) := by
      apply Q_dep_interB M' hdep_FW; intro v hv
      rcases Finset.mem_union.mp hv with hvIW | hvOut
      · rcases Finset.mem_union.mp hvIW with hvIall | hvIW'
        · rcases Finset.mem_biUnion.mp hvIall with ⟨i, _, hvi⟩
          have hvNotA : v ∉ I_A := Finset.disjoint_right.mp (hIA_I i) hvi
          have hvNotW : v ∉ I_W := Finset.disjoint_left.mp (hI_IW i) hvi
          rw [patchB_notMem _ _ hvNotA, patchB_notMem _ _ hvNotW]
          rw [patchBiUnionB_mem hII_disj' (eU b) _ (Finset.mem_univ i) hvi]
          exact (patchBiUnionB_mem hII_disj' (fun j => b j.val) obs (Finset.mem_univ i) hvi).symm
        · have hvNotA : v ∉ I_A := Finset.disjoint_right.mp hIA_IW hvIW'
          have hvNotI : v ∉ Iall := Finset.disjoint_right.mp hIall_disj_IW hvIW'
          rw [patchB_notMem _ _ hvNotA, patchBiUnionB_notMem _ _ _ hvNotI]
          simp [patchB, hvIW']
      · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
        have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
        have hvNotI : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
        have hvNotW : v ∉ I_W := fun h => hvNotM (hIW_sub_M h)
        simp [patchB, hvNotA, hvNotW, patchI, patchBiUnionB_notMem _ _ _ hvNotI]
    rw [hA_e, hW_e]; congr 1; congr 1; apply Finset.prod_congr rfl; intro i _; exact hB_e i
  rw [hT_eval M₁, hT_eval M₂]
  exact tensorBlockOpSwap_eq ℱ (p_fn M₁) (p_fn M₂) (B_fn M₁) (B_fn M₂) (W_fn M₁) (W_fn M₂)
    hK_eq hX_eq hpath

end ADMGBlockOpSwap

/-! ### Part 3: Grand Unified Level-8 Calculus `TNGenInvL8Derivable` -/

section GrandUnifiedL8

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- **Grand Unified Level-8 All-Models Calculus (`TNGenInvL8Derivable`):**
Extends `TNGenInvDerivable` (`TC` + `tnGenMCT` + `tnCyclicTNGenInv` + `tnMultiSplitLFS`) with
**`tnBlockOpSwap`** (multi-round commuting disjoint-block generalized-inverse operator swap on
arbitrary semi-Markovian ADMGs)! -/
inductive TNGenInvL8Derivable (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V)) :
    Finset V → Finset V → Prop
  | input {p : Finset V × Finset V} : p ∈ 𝒟 → Disjoint p.1 p.2 →
      TNGenInvL8Derivable G 𝒟 p.1 (Finset.univ \ p.2)
  | empty (P : Finset V) : TNGenInvL8Derivable G 𝒟 ∅ P
  | canon_down {X P : Finset V} : X ⊆ P → TNGenInvL8Derivable G 𝒟 X P →
      TNGenInvL8Derivable G 𝒟 X (G.ancIn P X)
  | canon_up {X P : Finset V} : X ⊆ P → TNGenInvL8Derivable G 𝒟 X (G.ancIn P X) →
      TNGenInvL8Derivable G 𝒟 X P
  | r1 {X P X' : Finset V} : X ⊆ P → X' ⊆ X → TNGenInvL8Derivable G 𝒟 X P →
      TNGenInvL8Derivable G 𝒟 X' P
  | r2 {X P : Finset V} (C : Finset V) : X ⊆ P → G.ancIn P X = P → TNGenInvL8Derivable G 𝒟 X P →
      TNGenInvL8Derivable G 𝒟 (PGIDHorizon.latProjCCompOfSet G (P \ X) X C)
        (latProjBlock G (P \ X) (PGIDHorizon.latProjCCompOfSet G (P \ X) X C))
  | r4 {X S₁ S₂ : Finset V} : Disjoint S₁ S₂ → NoCrossLatent G S₁ S₂ →
      (∀ v ∈ S₁, ∀ w ∈ S₂, G.dir w v → w ∈ X) → (∀ v ∈ S₂, ∀ w ∈ S₁, G.dir w v → w ∈ X) →
      TNGenInvL8Derivable G 𝒟 X (S₁ ∪ S₂) →
      TNGenInvL8Derivable G 𝒟 (openIdx G X (S₁ ∪ S₂) S₁) S₁ →
      TNGenInvL8Derivable G 𝒟 (openIdx G X (S₁ ∪ S₂) S₂) S₂
  | r3 {A Mid L X : Finset V} : Disjoint A Mid → Disjoint A L → Disjoint Mid L →
      NoCrossLatent G A Mid → NoCrossLatent G A L → NoCrossLatent G Mid L →
      TNGenInvL8Derivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (A ∪ Mid)) (A ∪ Mid) →
      TNGenInvL8Derivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (Mid ∪ L)) (Mid ∪ L) →
      TNGenInvL8Derivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) Mid) Mid →
      TNGenInvL8Derivable G 𝒟 X (A ∪ Mid ∪ L)
  | hg {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Finset V} (X : Finset V)
      (𝒥 : Finset (Finset ι)) : BlockPartition G S →
      (∀ J ∈ 𝒥, TNGenInvL8Derivable G 𝒟 (openIdx G X (Finset.univ.biUnion S) (J.biUnion S))
        (J.biUnion S)) →
      Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true) →
      TNGenInvL8Derivable G 𝒟 X (Finset.univ.biUnion S)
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
      TNGenInvL8Derivable G 𝒟 ((F_A ∪ Finset.univ.biUnion F) \ I_A) (F_A ∪ Finset.univ.biUnion F) →
      (∀ S ∈ ℱ, TNGenInvL8Derivable G 𝒟 ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) (S.biUnion F ∪ F_W)) →
      MultiSplitLFSPath D_anc J ℱ →
      TNGenInvL8Derivable G 𝒟 X_T P_T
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
      (∀ a ∈ 𝒜, TNGenInvL8Derivable G 𝒟 (cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2)
        (cyclicArcF F a.1 a.2)) →
      QuiverTNGenInvDerivable { w | ∃ a ∈ 𝒜, w = cycleWord L a.1 a.2 } (cycleWord L 0 (L + 1)) →
      TNGenInvL8Derivable G 𝒟 X_T P_T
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
      TNGenInvL8Derivable G 𝒟 ((interToU G L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪ interToU G M R) (L ∪ M) →
      TNGenInvL8Derivable G 𝒟 (interToU G R (P_T \ (L ∪ M ∪ R)) ∪ (R ∩ X_T)) (M ∪ R) →
      TNGenInvL8Derivable G 𝒟
        ((interToU G L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪ (interToU G R (P_T \ (L ∪ M ∪ R)) ∪ (R ∩ X_T)))
        (L ∪ M ∪ R) →
      TNGenInvL8Derivable G 𝒟 (X_T ∪ interToU G L M ∪ S) (P_T \ M) →
      TNGenInvL8Derivable G 𝒟 X_T P_T
  /-- **Level-8 Multi-Round Disjoint-Block Operator-Swap (`tnBlockOpSwap`).** -/
  | tnBlockOpSwap {K : Type} [Fintype K] [DecidableEq K]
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
      TNGenInvL8Derivable G 𝒟 ((F_A ∪ Finset.univ.biUnion F) \ I_A) (F_A ∪ Finset.univ.biUnion F) →
      (∀ S ∈ ℱ, TNGenInvL8Derivable G 𝒟 ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) (S.biUnion F ∪ F_W)) →
      Relation.ReflTransGen (BlockOpSwapStep ℱ)
        ⟨false, false, fun _ => false, fun _ => .free⟩
        ⟨true, true, fun _ => true, fun _ => .free⟩ →
      TNGenInvL8Derivable G 𝒟 X_T P_T

/-- `TNGenInvL8` identifies target `(X, Y)`. -/
def TNGenInvL8Identifies (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V))
    (X Y : Finset V) : Prop :=
  TNGenInvL8Derivable G 𝒟 X (Finset.univ \ Y)

/-- **HEADLINE THEOREM 3 — Full Soundness of `TNGenInvL8` on ALL Semi-Markovian ADMGs:** -/
theorem TNGenInvL8Derivable.sound {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X P : Finset V} (h : TNGenInvL8Derivable G 𝒟 X P) :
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
  | tnMultiSplitLFS J ℱ hX hFp hFAF hFAFW hFF hFFW lFAF lFAFW lFF lFFW
      hIp hIAI hIAIW hII hIIW hIAPK hIPS hIWFW hDsub hdFA hdFi hdFW _ _ hpath ihK ihX =>
    exact admgMultiSplitLFS_PGIdentifiable J ℱ hX hFp hFAF hFAFW hFF hFFW
      lFAF lFAFW lFF lFFW hIp hIAI hIAIW hII hIIW hIAPK hIPS hIWFW hDsub hdFA hdFi hdFW
      ihK ihX hpath
  | tnCyclicTNGenInv hL F I 𝒜 hXT hFp hFdisj hFlat hIp hIdisj hIsub hDep h𝒜b _ hDeriv ih𝒜 =>
    exact admgCyclicTNGenInv_PGIdentifiable hL F I hXT hFp hFdisj hFlat hIp hIdisj hIsub hDep
      𝒜 h𝒜b ih𝒜 hDeriv
  | tnGenMCT hX hL hM hR hLM hLR hMR lLM lLR lMR lWL lWM lWR
      hS hMX hnoLR hnoRL hnoML hnoRM hnoMW hnoWM hbvL hdisjP _ _ _ _ ihY ihX ihZ ihK =>
    exact admgGenMCT_PGIdentifiable hX hL hM hR hLM hLR hMR lLM lLR lMR lWL lWM lWR
      hS hMX hnoLR hnoRL hnoML hnoRM hnoMW hnoWM hbvL hdisjP ihY ihX ihZ ihK
  | tnBlockOpSwap ℱ hX hFp hFAF hFAFW hFF hFFW lFAF lFAFW lFF lFFW
      hIp hIAI hIAIW hII hIIW hIAPK hIPS hIWFW hdFA hdFi hdFW _ _ hpath ihK ihX =>
    exact admgBlockOpSwap_PGIdentifiable ℱ hX hFp hFAF hFAFW hFF hFFW
      lFAF lFAFW lFF lFFW hIp hIAI hIAIW hII hIIW hIAPK hIPS hIWFW hdFA hdFi hdFW
      ihK ihX hpath

theorem TNGenInvL8Identifies.sound {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X Y : Finset V} (h : TNGenInvL8Identifies G 𝒟 X Y) : PGIdentifiable G 𝒟 X Y := by
  have := TNGenInvL8Derivable.sound h
  have hcc : Finset.univ \ (Finset.univ \ Y) = Y := by ext v; simp
  rwa [hcc] at this

/-- Every `TNGenInv` (Levels 1–7 + ALL `L`-cycles!) derivation embeds into `TNGenInvL8`. -/
theorem TNGenInvDerivable.toTNGenInvL8 {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V} (h : TNGenInvDerivable G 𝒟 X P) :
    TNGenInvL8Derivable G 𝒟 X P := by
  induction h with
  | input hp hd => exact TNGenInvL8Derivable.input hp hd
  | empty P => exact TNGenInvL8Derivable.empty P
  | canon_down hXP _ ih => exact TNGenInvL8Derivable.canon_down hXP ih
  | canon_up hXP _ ih => exact TNGenInvL8Derivable.canon_up hXP ih
  | r1 hXP hX'X _ ih => exact TNGenInvL8Derivable.r1 hXP hX'X ih
  | r2 C hXP hanc _ ih => exact TNGenInvL8Derivable.r2 C hXP hanc ih
  | r4 hd hl h12 h21 _ _ ihT ih1 => exact TNGenInvL8Derivable.r4 hd hl h12 h21 ihT ih1
  | r3 hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
    exact TNGenInvL8Derivable.r3 hAM hAL hML lAM lAL lML ih1 ih2 ih3
  | hg X 𝒥 hP _ hr ih => exact TNGenInvL8Derivable.hg X 𝒥 hP ih hr
  | tnMultiSplitLFS J ℱ hX hFp hFAF hFAFW hFF hFFW lFAF lFAFW lFF lFFW
      hIp hIAI hIAIW hII hIIW hIAPK hIPS hIWFW hDsub hdFA hdFi hdFW _ _ hpath ihK ihX =>
    exact TNGenInvL8Derivable.tnMultiSplitLFS J ℱ hX hFp hFAF hFAFW hFF hFFW
      lFAF lFAFW lFF lFFW hIp hIAI hIAIW hII hIIW hIAPK hIPS hIWFW hDsub hdFA hdFi hdFW
      ihK ihX hpath
  | tnCyclicTNGenInv hL F I 𝒜 hXT hFp hFdisj hFlat hIp hIdisj hIsub hDep h𝒜b _ hDeriv ih𝒜 =>
    exact TNGenInvL8Derivable.tnCyclicTNGenInv hL F I 𝒜 hXT hFp hFdisj hFlat hIp hIdisj hIsub hDep
      h𝒜b ih𝒜 hDeriv
  | tnGenMCT hX hL hM hR hLM hLR hMR lLM lLR lMR lWL lWM lWR
      hS hMX hnoLR hnoRL hnoML hnoRM hnoMW hnoWM hbvL hdisjP _ _ _ _ ihY ihX ihZ ihK =>
    exact TNGenInvL8Derivable.tnGenMCT hX hL hM hR hLM hLR hMR lLM lLR lMR lWL lWM lWR
      hS hMX hnoLR hnoRL hnoML hnoRM hnoMW hnoWM hbvL hdisjP ihY ihX ihZ ihK

end GrandUnifiedL8

/-! ### Part 4: Explicit 36-Step Level-8 Witnesses (`diamond8_148`, `diamond16_2816` Zero-Singleton, `diamond8_148_conf` ADMG) -/

section Level8Witnesses

/-- Minimal `k = 8, m = 4` hypergraph: all 8 singletons, ONE 4-set `{0,1,2,3}`, and `univ`. -/
def F8_148 : Finset (Finset (Fin 8)) :=
  { {0}, {1}, {2}, {3}, {4}, {5}, {6}, {7}, {0, 1, 2, 3}, Finset.univ }

private def mkB8 (sK sW : Bool) (S : Finset (Fin 8)) (op : Fin 8 → BlockOpKind) : BlockOpState (Fin 8) :=
  ⟨sK, sW, fun i => decide (i ∈ S), op⟩

private lemma b8_add {sK : Bool} {S T : Finset (Fin 8)} {op : Fin 8 → BlockOpKind}
    (hT : T ∈ F8_148) (hdisj : Disjoint T S) (hop : ∀ i ∈ T, op i = .free) :
    BlockOpSwapStep F8_148 (mkB8 sK false S op) (mkB8 sK true (S ∪ T) op) := by
  have h := BlockOpSwapStep.swapSet (ℱ := F8_148) sK false (fun i => decide (i ∈ S)) op T hT
    (fun i hi => by simp [Finset.disjoint_left.mp hdisj hi]) hop
  have heq : (⟨sK, !false, fun i => if i ∈ T then !false else decide (i ∈ S), op⟩ : BlockOpState (Fin 8)) =
      mkB8 sK true (S ∪ T) op := by
    dsimp only [mkB8]; simp only [Bool.not_false]; congr 1
    funext i; by_cases hi : i ∈ T <;> simp [hi]
  rw [← heq]; exact h

private lemma b8_sub {sK : Bool} {S T : Finset (Fin 8)} {op : Fin 8 → BlockOpKind}
    (hT : T ∈ F8_148) (hsub : T ⊆ S) (hop : ∀ i ∈ T, op i = .free) :
    BlockOpSwapStep F8_148 (mkB8 sK true S op) (mkB8 sK false (S \ T) op) := by
  have h := BlockOpSwapStep.swapSet (ℱ := F8_148) sK true (fun i => decide (i ∈ S)) op T hT
    (fun i hi => by simp [hsub hi]) hop
  have heq : (⟨sK, !true, fun i => if i ∈ T then !true else decide (i ∈ S), op⟩ : BlockOpState (Fin 8)) =
      mkB8 sK false (S \ T) op := by
    dsimp only [mkB8]; simp only [Bool.not_true]; congr 1
    funext i; by_cases hi : i ∈ T <;> simp [hi]
  rw [← heq]; exact h

/-- **Explicit 36-Step Multi-Round `BlockOpSwap` Path on `F8_148` (`blockOpSwapPath_8_4`):**
Powers ALL THREE Level-8 witnesses simultaneously (`diamond8_148`, missing-singleton
`diamond16_2816`, and confounded ADMG `diamond8_148_conf`)! -/
theorem blockOpSwapPath_8_4 :
    Relation.ReflTransGen (BlockOpSwapStep F8_148)
      ⟨false, false, fun _ => false, fun _ => .free⟩
      ⟨true, true, fun _ => true, fun _ => .free⟩ := by
  let op0 : Fin 8 → BlockOpKind := fun _ => .free
  let opP4 : Fin 8 → BlockOpKind := Function.update op0 4 .proj1
  let opL4 : Fin 8 → BlockOpKind := Function.update opP4 4 .leftFact
  let opL4P7 : Fin 8 → BlockOpKind := Function.update opL4 7 .proj1
  let opL4P7Q6 : Fin 8 → BlockOpKind := Function.update opL4P7 6 .proj2
  let opL4L7Q6 : Fin 8 → BlockOpKind := Function.update opL4P7Q6 7 .leftFact
  let opP4L7Q6 : Fin 8 → BlockOpKind := Function.update opL4L7Q6 4 .proj1
  let opP4P7Q6 : Fin 8 → BlockOpKind := Function.update opP4L7Q6 7 .proj1
  let opP4P7R6 : Fin 8 → BlockOpKind := Function.update opP4P7Q6 6 .rightFact
  let opP7R6 : Fin 8 → BlockOpKind := Function.update opP4P7R6 4 .free
  let opR6 : Fin 8 → BlockOpKind := Function.update opP7R6 7 .free
  let opQ6 : Fin 8 → BlockOpKind := Function.update opR6 6 .proj2
  let opEnd : Fin 8 → BlockOpKind := Function.update opQ6 6 .free
  have hStart : (⟨false, false, fun _ => false, fun _ => .free⟩ : BlockOpState (Fin 8)) =
      mkB8 false false ∅ op0 := rfl
  have hGoal : mkB8 true true Finset.univ opEnd =
      ⟨true, true, fun _ => true, fun _ => .free⟩ := by
    dsimp [mkB8, opEnd, opQ6, opR6, opP7R6, opP4P7R6, opP4P7Q6, opP4L7Q6, opL4L7Q6,
      opL4P7Q6, opL4P7, opL4, opP4, op0]
    congr 1
    · funext i; simp
    · funext i; fin_cases i <;> rfl
  rw [hStart, ← hGoal]
  -- Phase 1: `(0,0,∅,op0) →* (0,0,∅,opL4P7)`
  have s1 : BlockOpSwapStep F8_148 (mkB8 false false ∅ op0) (mkB8 false true Finset.univ op0) := by
    simpa using b8_add (sK := false) (S := ∅) (T := Finset.univ) (op := op0) (by decide) (by decide) (fun _ _ => rfl)
  have s2 : BlockOpSwapStep F8_148 (mkB8 false true Finset.univ op0) (mkB8 false false {4,5,6,7} op0) := by
    have h := b8_sub (sK := false) (S := Finset.univ) (T := {0,1,2,3}) (op := op0) (by decide) (by decide) (fun _ _ => rfl)
    have hs : (Finset.univ : Finset (Fin 8)) \ {0,1,2,3} = {4,5,6,7} := by decide
    rw [hs] at h; exact h
  have s3 := b8_add (sK := false) (S := {4,5,6,7}) (T := {0}) (op := op0) (by decide) (by decide) (fun _ _ => rfl)
  have s4 := b8_sub (sK := false) (S := {4,5,6,7} ∪ {0}) (T := {4}) (op := op0) (by decide) (by decide) (fun _ _ => rfl)
  have s5 := b8_add (sK := false) (S := ({4,5,6,7} ∪ {0}) \ {4}) (T := {1}) (op := op0) (by decide) (by decide) (fun _ _ => rfl)
  have s6 := b8_sub (sK := false) (S := (({4,5,6,7} ∪ {0}) \ {4}) ∪ {1}) (T := {5}) (op := op0) (by decide) (by decide) (fun _ _ => rfl)
  have s7 := b8_add (sK := false) (S := ((({4,5,6,7} ∪ {0}) \ {4}) ∪ {1}) \ {5}) (T := {2}) (op := op0) (by decide) (by decide) (fun _ _ => rfl)
  have s8 := b8_sub (sK := false) (S := (((({4,5,6,7} ∪ {0}) \ {4}) ∪ {1}) \ {5}) ∪ {2}) (T := {6}) (op := op0) (by decide) (by decide) (fun _ _ => rfl)
  have s9 := b8_add (sK := false) (S := ((((({4,5,6,7} ∪ {0}) \ {4}) ∪ {1}) \ {5}) ∪ {2}) \ {6}) (T := {3}) (op := op0) (by decide) (by decide) (fun _ _ => rfl)
  have s10 : BlockOpSwapStep F8_148
      (mkB8 false true (((((({4,5,6,7} ∪ {0}) \ {4}) ∪ {1}) \ {5}) ∪ {2}) \ {6} ∪ {3}) op0)
      (mkB8 false false {7} op0) := by
    have h := b8_sub (sK := false) (S := (((((({4,5,6,7} ∪ {0}) \ {4}) ∪ {1}) \ {5}) ∪ {2}) \ {6}) ∪ {3})
      (T := {0,1,2,3}) (op := op0) (by decide) (by decide) (fun _ _ => rfl)
    have hs : ((((((({4,5,6,7} : Finset (Fin 8)) ∪ {0}) \ {4}) ∪ {1}) \ {5}) ∪ {2}) \ {6} ∪ {3}) \ {0,1,2,3} = {7} := by decide
    rw [hs] at h; exact h
  have s11 : BlockOpSwapStep F8_148 (mkB8 false false {7} op0) (mkB8 false false {7} opP4) :=
    BlockOpSwapStep.insProj1 false false _ op0 4 (by decide) rfl
  have s12 : BlockOpSwapStep F8_148 (mkB8 false false {7} opP4) (mkB8 false true {7} opL4) :=
    BlockOpSwapStep.swapP1L false _ opP4 4 (by decide) (by simp [opP4])
  have s13 : BlockOpSwapStep F8_148 (mkB8 false true {7} opL4) (mkB8 false false ∅ opL4) := by
    have h := b8_sub (sK := false) (S := {7}) (T := {7}) (op := opL4) (by decide) (by decide)
      (by intro i hi; rw [Finset.mem_singleton.mp hi]; rfl)
    simpa using h
  have s14 : BlockOpSwapStep F8_148 (mkB8 false false ∅ opL4) (mkB8 false false ∅ opL4P7) :=
    BlockOpSwapStep.insProj1 false false _ opL4 7 (by decide) rfl
  -- Phase 2: `swapK12` → `insProj2 6` → `swapP1L 7` → `swapSet {0,1,2,3}` → drain `{0,1,2,3}` → `(1,1,univ,opP4P7R6)`
  have s15 : BlockOpSwapStep F8_148 (mkB8 false false ∅ opL4P7) (mkB8 true false Finset.univ opL4P7) := by
    have h := BlockOpSwapStep.swapK12 (ℱ := F8_148) false opL4P7
    have h1 : (⟨false, false, fun _ => false, opL4P7⟩ : BlockOpState (Fin 8)) = mkB8 false false ∅ opL4P7 := rfl
    have h2 : (⟨true, false, fun _ => true, opL4P7⟩ : BlockOpState (Fin 8)) = mkB8 true false Finset.univ opL4P7 := by
      dsimp [mkB8]; congr 1; funext i; simp
    rw [← h1, ← h2]; exact h
  have s16 : BlockOpSwapStep F8_148 (mkB8 true false Finset.univ opL4P7) (mkB8 true false Finset.univ opL4P7Q6) :=
    BlockOpSwapStep.insProj2 true false _ opL4P7 6 (by decide) rfl
  have s17 : BlockOpSwapStep F8_148 (mkB8 true false Finset.univ opL4P7Q6) (mkB8 true true Finset.univ opL4L7Q6) :=
    BlockOpSwapStep.swapP1L true _ opL4P7Q6 7 (by decide) rfl
  have s18 : BlockOpSwapStep F8_148 (mkB8 true true Finset.univ opL4L7Q6) (mkB8 true false {4,5,6,7} opL4L7Q6) := by
    have h := b8_sub (sK := true) (S := Finset.univ) (T := {0,1,2,3}) (op := opL4L7Q6) (by decide) (by decide)
      (by intro i hi; fin_cases i <;> simp_all [opL4L7Q6, opL4P7Q6, opL4P7, opL4, opP4, op0])
    have hs : (Finset.univ : Finset (Fin 8)) \ {0,1,2,3} = {4,5,6,7} := by decide
    rw [hs] at h; exact h
  have s19 := b8_add (sK := true) (S := {4,5,6,7}) (T := {0}) (op := opL4L7Q6) (by decide) (by decide)
    (by intro i hi; rw [Finset.mem_singleton.mp hi]; rfl)
  have s20 : BlockOpSwapStep F8_148 (mkB8 true true ({4,5,6,7} ∪ {0}) opL4L7Q6)
      (mkB8 true false ({4,5,6,7} ∪ {0}) opP4L7Q6) :=
    BlockOpSwapStep.swapLP1 true _ opL4L7Q6 4 (by decide) rfl
  have s21 := b8_add (sK := true) (S := {4,5,6,7} ∪ {0}) (T := {1}) (op := opP4L7Q6) (by decide) (by decide)
    (by intro i hi; rw [Finset.mem_singleton.mp hi]; rfl)
  have s22 : BlockOpSwapStep F8_148 (mkB8 true true (({4,5,6,7} ∪ {0}) ∪ {1}) opP4L7Q6)
      (mkB8 true false (({4,5,6,7} ∪ {0}) ∪ {1}) opP4P7Q6) :=
    BlockOpSwapStep.swapLP1 true _ opP4L7Q6 7 (by decide) rfl
  have s23 := b8_add (sK := true) (S := ({4,5,6,7} ∪ {0}) ∪ {1}) (T := {2}) (op := opP4P7Q6) (by decide) (by decide)
    (by intro i hi; rw [Finset.mem_singleton.mp hi]; rfl)
  have s24 : BlockOpSwapStep F8_148 (mkB8 true true ((({4,5,6,7} ∪ {0}) ∪ {1}) ∪ {2}) opP4P7Q6)
      (mkB8 true false ((({4,5,6,7} ∪ {0}) ∪ {1}) ∪ {2}) opP4P7R6) :=
    BlockOpSwapStep.swapQ2R true _ opP4P7Q6 6 (by decide) rfl
  have s25 : BlockOpSwapStep F8_148 (mkB8 true false ((({4,5,6,7} ∪ {0}) ∪ {1}) ∪ {2}) opP4P7R6)
      (mkB8 true true Finset.univ opP4P7R6) := by
    have h := b8_add (sK := true) (S := ((({4,5,6,7} ∪ {0}) ∪ {1}) ∪ {2})) (T := {3}) (op := opP4P7R6)
      (by decide) (by decide) (by intro i hi; rw [Finset.mem_singleton.mp hi]; rfl)
    have hs : ((((({4,5,6,7} : Finset (Fin 8)) ∪ {0}) ∪ {1}) ∪ {2}) ∪ {3}) = Finset.univ := by decide
    rw [hs] at h; exact h
  -- Phase 3: `swapK21` → `remProj1 4` → `remProj1 7` → `swapK12` → `(1,1,univ,opR6)`
  have s26 : BlockOpSwapStep F8_148 (mkB8 true true Finset.univ opP4P7R6) (mkB8 false true ∅ opP4P7R6) := by
    have h := BlockOpSwapStep.swapK21 (ℱ := F8_148) true opP4P7R6
    have h1 : (⟨true, true, fun _ => true, opP4P7R6⟩ : BlockOpState (Fin 8)) = mkB8 true true Finset.univ opP4P7R6 := by
      dsimp [mkB8]; congr 1; funext i; simp
    have h2 : (⟨false, true, fun _ => false, opP4P7R6⟩ : BlockOpState (Fin 8)) = mkB8 false true ∅ opP4P7R6 := rfl
    rw [← h1, ← h2]; exact h
  have s27 : BlockOpSwapStep F8_148 (mkB8 false true ∅ opP4P7R6) (mkB8 false true ∅ opP7R6) :=
    BlockOpSwapStep.remProj1 false true _ opP4P7R6 4 (by decide) rfl
  have s28 : BlockOpSwapStep F8_148 (mkB8 false true ∅ opP7R6) (mkB8 false true ∅ opR6) :=
    BlockOpSwapStep.remProj1 false true _ opP7R6 7 (by decide) rfl
  have s29 : BlockOpSwapStep F8_148 (mkB8 false true ∅ opR6) (mkB8 true true Finset.univ opR6) := by
    have h := BlockOpSwapStep.swapK12 (ℱ := F8_148) true opR6
    have h1 : (⟨false, true, fun _ => false, opR6⟩ : BlockOpState (Fin 8)) = mkB8 false true ∅ opR6 := rfl
    have h2 : (⟨true, true, fun _ => true, opR6⟩ : BlockOpState (Fin 8)) = mkB8 true true Finset.univ opR6 := by
      dsimp [mkB8]; congr 1; funext i; simp
    rw [← h1, ← h2]; exact h
  -- Phase 4: `swapSet {0,1,2,3}` → `swapRQ2 6` → `remProj2 6` → `swapSet {6}` → transfer `{4,5,7}→{0,1,2}` → `{3}` → `{0,1,2,3}` → `univ`!
  have s30 : BlockOpSwapStep F8_148 (mkB8 true true Finset.univ opR6) (mkB8 true false {4,5,6,7} opR6) := by
    have h := b8_sub (sK := true) (S := Finset.univ) (T := {0,1,2,3}) (op := opR6) (by decide) (by decide)
      (by intro i hi; fin_cases i <;> first | rfl | exact absurd hi (by decide))
    have hs : (Finset.univ : Finset (Fin 8)) \ {0,1,2,3} = {4,5,6,7} := by decide
    rw [hs] at h; exact h
  have s31 : BlockOpSwapStep F8_148 (mkB8 true false {4,5,6,7} opR6) (mkB8 true true {4,5,6,7} opQ6) :=
    BlockOpSwapStep.swapRQ2 true _ opR6 6 (by decide) rfl
  have s32 : BlockOpSwapStep F8_148 (mkB8 true true {4,5,6,7} opQ6) (mkB8 true true {4,5,6,7} opEnd) :=
    BlockOpSwapStep.remProj2 true true _ opQ6 6 (by decide) rfl
  have hopEnd : ∀ i : Fin 8, opEnd i = .free := fun i => by fin_cases i <;> rfl
  have s33 := b8_sub (sK := true) (S := {4,5,6,7}) (T := {6}) (op := opEnd) (by decide) (by decide) (fun i _ => hopEnd i)
  have s34 := b8_add (sK := true) (S := ({4,5,6,7} : Finset (Fin 8)) \ {6}) (T := {0}) (op := opEnd) (by decide) (by decide) (fun i _ => hopEnd i)
  have s35 := b8_sub (sK := true) (S := (({4,5,6,7} : Finset (Fin 8)) \ {6}) ∪ {0}) (T := {4}) (op := opEnd) (by decide) (by decide) (fun i _ => hopEnd i)
  have s36 := b8_add (sK := true) (S := ((({4,5,6,7} : Finset (Fin 8)) \ {6}) ∪ {0}) \ {4}) (T := {1}) (op := opEnd) (by decide) (by decide) (fun i _ => hopEnd i)
  have s37 := b8_sub (sK := true) (S := (((({4,5,6,7} : Finset (Fin 8)) \ {6}) ∪ {0}) \ {4}) ∪ {1}) (T := {5}) (op := opEnd) (by decide) (by decide) (fun i _ => hopEnd i)
  have s38 := b8_add (sK := true) (S := ((((({4,5,6,7} : Finset (Fin 8)) \ {6}) ∪ {0}) \ {4}) ∪ {1}) \ {5}) (T := {2}) (op := opEnd) (by decide) (by decide) (fun i _ => hopEnd i)
  have s39 := b8_sub (sK := true) (S := (((((({4,5,6,7} : Finset (Fin 8)) \ {6}) ∪ {0}) \ {4}) ∪ {1}) \ {5}) ∪ {2}) (T := {7}) (op := opEnd) (by decide) (by decide) (fun i _ => hopEnd i)
  have s40 : BlockOpSwapStep F8_148
      (mkB8 true false (((((((({4,5,6,7} : Finset (Fin 8)) \ {6}) ∪ {0}) \ {4}) ∪ {1}) \ {5}) ∪ {2}) \ {7}) opEnd)
      (mkB8 true true {0,1,2,3} opEnd) := by
    let S39 : Finset (Fin 8) := ((((((({4,5,6,7} : Finset (Fin 8)) \ {6}) ∪ {0}) \ {4}) ∪ {1}) \ {5}) ∪ {2}) \ {7}
    have h := b8_add (sK := true) (S := S39) (T := {3}) (op := opEnd) (by decide) (by decide) (fun i _ => hopEnd i)
    have hs : S39 ∪ {3} = {0,1,2,3} := by decide
    rw [hs] at h; exact h
  have s41 : BlockOpSwapStep F8_148 (mkB8 true true {0,1,2,3} opEnd) (mkB8 true false ∅ opEnd) := by
    have h := b8_sub (sK := true) (S := {0,1,2,3}) (T := {0,1,2,3}) (op := opEnd) (by decide) (by decide) (fun i _ => hopEnd i)
    simpa using h
  have s42 : BlockOpSwapStep F8_148 (mkB8 true false ∅ opEnd) (mkB8 true true Finset.univ opEnd) := by
    simpa using b8_add (sK := true) (S := ∅) (T := Finset.univ) (op := opEnd) (by decide) (by decide) (fun i _ => hopEnd i)
  have p1 := (((((((((((((Relation.ReflTransGen.single s1).tail s2).tail s3).tail s4).tail s5).tail s6).tail s7).tail s8).tail s9).tail s10).tail s11).tail s12).tail s13).tail s14
  have p2 := ((((((((((Relation.ReflTransGen.single s15).tail s16).tail s17).tail s18).tail s19).tail s20).tail s21).tail s22).tail s23).tail s24).tail s25
  have p3 := (((Relation.ReflTransGen.single s26).tail s27).tail s28).tail s29
  have p4 := ((((((((((((Relation.ReflTransGen.single s30).tail s31).tail s32).tail s33).tail s34).tail s35).tail s36).tail s37).tail s38).tail s39).tail s40).tail s41).tail s42
  exact ((p1.trans p2).trans p3).trans p4

/-- **Level-8 Witness 1 (`diamond8_148_TNGenInvL8Identifies`):**
`diamondGraph 8` with `F8_148` (`{singletons, {0,1,2,3}, univ}`) is derivable in `TNGenInvL8`! -/
theorem diamond8_148_TNGenInvL8Identifies :
    TNGenInvL8Identifies (diamondGraph 8) (diamondPremises 8 F8_148) {vE 8} ∅ := by
  unfold TNGenInvL8Identifies
  have hU : Finset.univ \ (∅ : Finset (Fin 10)) = Finset.univ := by simp
  rw [hU]
  let F : Fin 8 → Finset (Fin 10) := fun i => {vB i}
  refine TNGenInvL8Derivable.tnBlockOpSwap (F_A := {vA 8}) (F_W := {vE 8})
    (I_A := {vA 8}) (I_W := ∅) (F := F) (I := F) F8_148
    (by decide) (by decide)
    (fun i => by fin_cases i <;> decide) (by decide)
    (fun i j hne => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide)
    (fun i => by fin_cases i <;> decide)
    (fun _ u => u.elim) (fun u => u.elim) (fun _ _ _ u => u.elim) (fun _ u => u.elim)
    (by decide) (fun i => by fin_cases i <;> decide) (by decide)
    (fun i j hne => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide)
    (fun i => by fin_cases i <;> decide)
    (by decide) (fun i => by fin_cases i <;> decide) (by decide)
    (by decide) (fun i => by fin_cases i <;> decide) (by decide)
    ?_ ?_ blockOpSwapPath_8_4
  · have h1 : ({vA 8} ∪ Finset.univ.biUnion F) \ {vA 8} = branchSet 8 := by decide
    have h2 : {vA 8} ∪ Finset.univ.biUnion F = Finset.univ \ ({vE 8} : Finset (Fin 10)) := by decide
    rw [h1, h2]
    exact TNGenInvL8Derivable.input (p := (branchSet 8, {vE 8})) (by decide) (by decide)
  · intro S hS
    have h1 : (S.biUnion F ∪ {vE 8}) \ (S.biUnion F ∪ ∅) = {vE 8} := by
      ext v; simp only [F, Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_singleton,
        Finset.notMem_empty, or_false]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩ | rfl, hnot⟩
        · exact absurd ⟨i, hi, rfl⟩ hnot
        · rfl
      · rintro rfl; refine ⟨Or.inr rfl, ?_⟩
        rintro ⟨i, _, hi⟩; fin_cases i <;> exact absurd hi (by decide)
    have h2 : S.biUnion F ∪ {vE 8} = Finset.univ \ (Finset.univ \ (S.image (vB (k := 8)) ∪ {vE 8})) := by
      ext v; simp only [F, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_union,
        Finset.mem_biUnion, Finset.mem_singleton, Finset.mem_image]
      constructor
      · rintro (⟨a, ha, rfl⟩ | rfl); exact Or.inl ⟨a, ha, rfl⟩; exact Or.inr rfl
      · rintro (⟨a, ha, rfl⟩ | rfl); exact Or.inl ⟨a, ha, rfl⟩; exact Or.inr rfl
    rw [h1, h2]
    exact TNGenInvL8Derivable.input (p := ({vE 8}, Finset.univ \ (S.image (vB (k := 8)) ∪ {vE 8})))
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨S, hS, rfl⟩))
      (Finset.disjoint_left.mpr fun v hvE hvY => by
        rw [Finset.mem_singleton.mp hvE] at hvY
        exact (Finset.mem_sdiff.mp hvY).2 (Finset.mem_union_right _ (Finset.mem_singleton_self _)))

theorem diamond8_148_PGIdentifiable :
    PGIdentifiable (diamondGraph 8) (diamondPremises 8 F8_148) {vE 8} ∅ :=
  TNGenInvL8Identifies.sound diamond8_148_TNGenInvL8Identifies

/-- Pair block `P_i = {2i, 2i+1} ⊆ Fin 16` for `i : Fin 8`. -/
def pairBlock16 (i : Fin 8) : Finset (Fin 16) :=
  { ⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩ }

/-- **ZERO-SINGLETON** `k = 16` hypergraph `F16_2816`: 8 disjoint pairs, one 8-set, and `univ`!
Strictly outside BOTH Level-6 `LFS` AND singleton `OpSwap`! -/
def F16_2816 : Finset (Finset (Fin 16)) :=
  F8_148.image (fun S => S.biUnion pairBlock16)

/-- **Level-8 Witness 2 — Zero-Singleton Missing-Singleton `BlockOpSwap` (`diamond16_2816_TNGenInvL8Identifies`):**
Demonstrates that `tnBlockOpSwap` strictly generalizes BOTH Level-6 `LFS` AND singleton `OpSwap`
by solving a `k = 16` hypergraph with **ZERO singletons** (`{2, 8, 16}`) in ONE step! -/
theorem diamond16_2816_TNGenInvL8Identifies :
    TNGenInvL8Identifies (diamondGraph 16) (diamondPremises 16 F16_2816) {vE 16} ∅ := by
  unfold TNGenInvL8Identifies
  have hU : Finset.univ \ (∅ : Finset (Fin 18)) = Finset.univ := by simp
  rw [hU]
  let F : Fin 8 → Finset (Fin 18) := fun i => (pairBlock16 i).image (vB (k := 16))
  have hvB_ne_A : ∀ j : Fin 16, vA 16 ≠ vB j := fun j h => by
    have := congrArg Fin.val h; simp [vA, vB] at this
  have hvB_ne_E : ∀ j : Fin 16, vB j ≠ vE 16 := fun j h => by
    have := congrArg Fin.val h; simp [vB, vE] at this; omega
  have hvB_inj : ∀ j₁ j₂ : Fin 16, j₁ ≠ j₂ → vB j₁ ≠ vB j₂ := fun j₁ j₂ hne h => by
    have := congrArg Fin.val h; simp [vB] at this; exact hne (Fin.ext this)
  have hF_bi : Finset.univ.biUnion F = branchSet 16 := by
    ext v; simp only [F, branchSet, pairBlock16, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, j, _, rfl⟩; exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      refine ⟨⟨j.val / 2, by omega⟩, j, ?_, rfl⟩
      by_cases hpar : j.val % 2 = 0
      · left; apply Fin.ext; dsimp; omega
      · right; apply Fin.ext; dsimp; omega
  have hF_disj : ∀ i j : Fin 8, i ≠ j → Disjoint (F i) (F j) := by
    intro i j hne; rw [Finset.disjoint_left]; intro v hvi hvj
    rcases Finset.mem_image.mp hvi with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hvj with ⟨b, hb, hba⟩
    have hab : b = a := by by_contra h; exact hvB_inj b a h hba
    subst hab
    simp only [pairBlock16, Finset.mem_insert, Finset.mem_singleton] at ha hb
    have hval : i.val = j.val := by
      rcases ha with rfl | rfl <;> rcases hb with hb' | hb' <;>
        have := congrArg Fin.val hb' <;> dsimp at this <;> omega
    exact hne (Fin.ext hval)
  have hFA_F : ∀ i : Fin 8, Disjoint ({vA 16} : Finset (Fin 18)) (F i) := fun i =>
    Finset.disjoint_singleton_left.mpr fun h => by
      rcases Finset.mem_image.mp h with ⟨j, _, hj⟩; exact hvB_ne_A j hj.symm
  have hF_FW : ∀ i : Fin 8, Disjoint (F i) ({vE 16} : Finset (Fin 18)) := fun i =>
    Finset.disjoint_singleton_right.mpr fun h => by
      rcases Finset.mem_image.mp h with ⟨j, _, hj⟩; exact hvB_ne_E j hj
  have hF_part : {vA 16} ∪ Finset.univ.biUnion F ∪ {vE 16} = Finset.univ := by
    rw [hF_bi]; ext v; simp only [branchSet, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    by_cases h0 : v.val = 0
    · left; left; exact Fin.ext h0
    · by_cases hE : v.val = 17
      · right; exact Fin.ext hE
      · left; right; exact ⟨⟨v.val - 1, by omega⟩, Fin.ext (by simp [vB]; omega)⟩
  have hI_part : {vA 16} ∪ Finset.univ.biUnion F ∪ ∅ = Finset.univ \ {vE 16} := by
    rw [hF_bi]; ext v; simp only [branchSet, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and, Finset.notMem_empty, or_false, Finset.mem_sdiff]
    constructor
    · rintro (rfl | ⟨j, rfl⟩)
      · decide
      · exact hvB_ne_E j
    · intro hne
      by_cases h0 : v.val = 0
      · left; exact Fin.ext h0
      · right
        have h17 : v.val ≠ 17 := fun h => hne (Fin.ext h)
        exact ⟨⟨v.val - 1, by omega⟩, Fin.ext (by simp [vB]; omega)⟩
  refine TNGenInvL8Derivable.tnBlockOpSwap (F_A := {vA 16}) (F_W := {vE 16})
    (I_A := {vA 16}) (I_W := ∅) (F := F) (I := F) F8_148
    (Finset.subset_univ _) hF_part hFA_F (by decide) hF_disj hF_FW
    (fun _ u => u.elim) (fun u => u.elim) (fun _ _ _ u => u.elim) (fun _ u => u.elim)
    hI_part hFA_F (Finset.disjoint_empty_right _) hF_disj (fun _ => Finset.disjoint_empty_right _)
    Finset.subset_union_left (fun _ => Finset.subset_union_left) (Finset.empty_subset _)
    ?_ ?_ ?_ ?_ ?_ blockOpSwapPath_8_4
  · intro v hv
    rcases Finset.mem_union.mp (Finset.mem_inter.mp hv).1 with h1 | h2
    · exact h1
    · simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      rcases h2 with ⟨u, hu, hdir⟩; rw [Finset.mem_singleton.mp hu] at hdir
      simp only [diamondGraph, diamondDir, vA, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hdir; omega
  · intro i v hv
    rcases Finset.mem_union.mp (Finset.mem_inter.mp hv).1 with h1 | h2
    · exact Finset.mem_union_right _ h1
    · simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      rcases h2 with ⟨u, hu, hdir⟩
      rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
      simp only [diamondGraph, diamondDir, vB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hdir
      have hv0 : v.val = 0 := by omega
      exact Finset.mem_union_left _ (Finset.mem_singleton.mpr (Fin.ext hv0))
  · intro v hv
    have hvNotE : v ≠ vE 16 := by
      have h1 := (Finset.mem_inter.mp hv).2; simpa using (Finset.mem_sdiff.mp h1).2
    rcases Finset.mem_union.mp (Finset.mem_inter.mp hv).1 with h1 | h2
    · exact absurd (Finset.mem_singleton.mp h1) hvNotE
    · simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      rcases h2 with ⟨u, hu, hdir⟩; rw [Finset.mem_singleton.mp hu] at hdir
      simp only [diamondGraph, diamondDir, vE, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hdir
      have hlo : 1 ≤ v.val := by omega
      have hhi : v.val ≤ 16 := by omega
      let j : Fin 16 := ⟨v.val - 1, by omega⟩
      rw [hF_bi]; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j,
        Fin.ext (by simp [vB, j]; omega)⟩)
  · have h1 : ({vA 16} ∪ Finset.univ.biUnion F) \ {vA 16} = branchSet 16 := by
      rw [hF_bi]; ext v; simp only [branchSet, Finset.mem_sdiff, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨rfl | ⟨j, rfl⟩, hne⟩
        · exact absurd rfl hne
        · exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩; exact ⟨Or.inr ⟨j, rfl⟩, (hvB_ne_A j).symm⟩
    have h2 : {vA 16} ∪ Finset.univ.biUnion F = Finset.univ \ ({vE 16} : Finset (Fin 18)) := by
      rw [← hI_part, Finset.union_empty]
    rw [h1, h2]
    exact TNGenInvL8Derivable.input (p := (branchSet 16, {vE 16})) (Finset.mem_insert_self _ _)
      (Finset.disjoint_right.mpr fun v hvE hvB => by
        rw [Finset.mem_singleton.mp hvE] at hvB
        rcases Finset.mem_image.mp hvB with ⟨j, _, hj⟩; exact hvB_ne_E j hj)
  · intro S hS
    let S16 : Finset (Fin 16) := S.biUnion pairBlock16
    have hS16_mem : S16 ∈ F16_2816 := Finset.mem_image.mpr ⟨S, hS, rfl⟩
    have hSF : S.biUnion F = S16.image (vB (k := 16)) := by
      ext v; simp only [F, S16, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨i, hi, j, hj, rfl⟩; exact ⟨j, ⟨i, hi, hj⟩, rfl⟩
      · rintro ⟨j, ⟨i, hi, hj⟩, rfl⟩; exact ⟨i, hi, j, hj, rfl⟩
    have h1 : (S.biUnion F ∪ {vE 16}) \ (S.biUnion F ∪ ∅) = {vE 16} := by
      rw [hSF]; ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image,
        Finset.mem_singleton, Finset.notMem_empty, or_false]
      constructor
      · rintro ⟨⟨j, hj, rfl⟩ | rfl, hnot⟩
        · exact absurd ⟨j, hj, rfl⟩ hnot
        · rfl
      · rintro rfl; refine ⟨Or.inr rfl, ?_⟩
        rintro ⟨j, _, hj⟩; exact hvB_ne_E j hj
    have h2 : S.biUnion F ∪ {vE 16} = Finset.univ \ (Finset.univ \ (S16.image (vB (k := 16)) ∪ {vE 16})) := by
      rw [hSF]; ext v; simp
    rw [h1, h2]
    exact TNGenInvL8Derivable.input (p := ({vE 16}, Finset.univ \ (S16.image (vB (k := 16)) ∪ {vE 16})))
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨S16, hS16_mem, rfl⟩))
      (Finset.disjoint_left.mpr fun v hvE hvY => by
        rw [Finset.mem_singleton.mp hvE] at hvY
        exact (Finset.mem_sdiff.mp hvY).2 (Finset.mem_union_right _ (Finset.mem_singleton_self _)))

theorem diamond16_2816_PGIdentifiable :
    PGIdentifiable (diamondGraph 16) (diamondPremises 16 F16_2816) {vE 16} ∅ :=
  TNGenInvL8Identifies.sound diamond16_2816_TNGenInvL8Identifies

/-- **Confounded 11-Node Semi-Markovian ADMG (`G11_Dia8_conf`):**
2-vertex confounded anchor `{0, 1}` with hidden confounder `0 ↔ 1`, directed edges
`0 → 2..9`, `1 → 2..9`, and `2..9 → 10` (`E = 10`)! -/
def g11Dia8Dir (u v : Fin 11) : Bool :=
  ((u.val == 0 || u.val == 1) && 2 ≤ v.val && v.val ≤ 9) ||
  (2 ≤ u.val && u.val ≤ 9 && v.val == 10)

def G11_Dia8_conf : SemiMarkovianGraph (Fin 11) Unit where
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

def S11_Dia8_conf : Finset (Finset (Fin 11) × Finset (Fin 11)) :=
  insert ({2, 3, 4, 5, 6, 7, 8, 9}, {10})
    (F8_148.image (fun S => ({10}, Finset.univ \ (S.image vB11 ∪ {10}))))

/-- **Level-8 Witness 3 — Confounded Semi-Markovian ADMG (`diamond8_148_conf_TNGenInvL8Identifies`):**
With hidden confounder `0 ↔ 1` inside the anchor block `F_A = {0, 1}`, `TNGenInvL8` derives `P(10)`
unconditionally over ALL finite semi-Markovian models! -/
theorem diamond8_148_conf_TNGenInvL8Identifies :
    TNGenInvL8Identifies G11_Dia8_conf S11_Dia8_conf {10} ∅ := by
  unfold TNGenInvL8Identifies
  have hU : Finset.univ \ (∅ : Finset (Fin 11)) = Finset.univ := by simp
  rw [hU]
  let F : Fin 8 → Finset (Fin 11) := fun i => {vB11 i}
  have hnoLatFA : ∀ i : Fin 8, NoCrossLatent G11_Dia8_conf {0, 1} (F i) := by
    intro i; rintro ⟨⟩ ⟨_, ⟨b, hb, hub⟩⟩
    simp only [F, Finset.mem_singleton] at hb; subst hb
    simp only [SemiMarkovianGraph.uHasChild, G11_Dia8_conf] at hub
    fin_cases i <;> exact absurd hub (by decide)
  have hnoLatFAW : NoCrossLatent G11_Dia8_conf {0, 1} {10} := by
    rintro ⟨⟩ ⟨_, ⟨b, hb, hub⟩⟩
    rw [Finset.mem_singleton.mp hb] at hub
    simp only [SemiMarkovianGraph.uHasChild, G11_Dia8_conf] at hub
    exact absurd hub (by decide)
  have hnoLatFF : ∀ i j : Fin 8, i ≠ j → NoCrossLatent G11_Dia8_conf (F i) (F j) := by
    intro i _ _; rintro ⟨⟩ ⟨⟨a, ha, hua⟩, _⟩
    simp only [F, Finset.mem_singleton] at ha; subst ha
    simp only [SemiMarkovianGraph.uHasChild, G11_Dia8_conf] at hua
    fin_cases i <;> exact absurd hua (by decide)
  have hnoLatFW : ∀ i : Fin 8, NoCrossLatent G11_Dia8_conf (F i) {10} := by
    intro i; rintro ⟨⟩ ⟨⟨a, ha, hua⟩, _⟩
    simp only [F, Finset.mem_singleton] at ha; subst ha
    simp only [SemiMarkovianGraph.uHasChild, G11_Dia8_conf] at hua
    fin_cases i <;> exact absurd hua (by decide)
  refine TNGenInvL8Derivable.tnBlockOpSwap (F_A := {0, 1}) (F_W := {10})
    (I_A := {0, 1}) (I_W := ∅) (F := F) (I := F) F8_148
    (by decide) (by decide)
    (fun i => by fin_cases i <;> decide) (by decide)
    (fun i j hne => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide)
    (fun i => by fin_cases i <;> decide)
    hnoLatFA hnoLatFAW hnoLatFF hnoLatFW
    (by decide) (fun i => by fin_cases i <;> decide) (by decide)
    (fun i j hne => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide)
    (fun i => by fin_cases i <;> decide)
    (by decide) (fun i => by fin_cases i <;> decide) (by decide)
    (by decide) (fun i => by fin_cases i <;> decide) (by decide)
    ?_ ?_ blockOpSwapPath_8_4
  · have h1 : ({0, 1} ∪ Finset.univ.biUnion F) \ {0, 1} = ({2, 3, 4, 5, 6, 7, 8, 9} : Finset (Fin 11)) := by decide
    have h2 : {0, 1} ∪ Finset.univ.biUnion F = Finset.univ \ ({10} : Finset (Fin 11)) := by decide
    rw [h1, h2]
    exact TNGenInvL8Derivable.input (p := ({2, 3, 4, 5, 6, 7, 8, 9}, {10}))
      (Finset.mem_insert_self _ _) (by decide)
  · intro S hS
    have h1 : (S.biUnion F ∪ {10}) \ (S.biUnion F ∪ ∅) = {10} := by
      ext v; simp only [F, Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_singleton,
        Finset.notMem_empty, or_false]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩ | rfl, hnot⟩
        · exact absurd ⟨i, hi, rfl⟩ hnot
        · rfl
      · rintro rfl; refine ⟨Or.inr rfl, ?_⟩
        rintro ⟨i, _, hi⟩; fin_cases i <;> exact absurd hi (by decide)
    have h2 : S.biUnion F ∪ {10} = Finset.univ \ (Finset.univ \ (S.image vB11 ∪ {10})) := by
      ext v; simp only [F, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_union,
        Finset.mem_biUnion, Finset.mem_singleton, Finset.mem_image]
      constructor
      · rintro (⟨a, ha, rfl⟩ | rfl); exact Or.inl ⟨a, ha, rfl⟩; exact Or.inr rfl
      · rintro (⟨a, ha, rfl⟩ | rfl); exact Or.inl ⟨a, ha, rfl⟩; exact Or.inr rfl
    rw [h1, h2]
    exact TNGenInvL8Derivable.input (p := ({10}, Finset.univ \ (S.image vB11 ∪ {10})))
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨S, hS, rfl⟩))
      (Finset.disjoint_left.mpr fun v hvE hvY => by
        rw [Finset.mem_singleton.mp hvE] at hvY
        exact (Finset.mem_sdiff.mp hvY).2 (Finset.mem_union_right _ (Finset.mem_singleton_self _)))

theorem diamond8_148_conf_PGIdentifiable :
    PGIdentifiable G11_Dia8_conf S11_Dia8_conf {10} ∅ :=
  TNGenInvL8Identifies.sound diamond8_148_conf_TNGenInvL8Identifies

end Level8Witnesses

/-! ### Part 5: Formal 8th Strict Separation `TNGenInv ⊊ TNGenInvL8` (`diamond8_148`) -/

section Level8Separation

/-- Branch projection `Bset P := { i : Fin 8 | vB i ∈ P }` on `diamondGraph 8`. -/
def Bset8 (P : Finset (Fin 10)) : Finset (Fin 8) :=
  Finset.univ.filter (fun i => vB i ∈ P)

/-- **3-Clause Mod-3 Inductive Invariant `Inv8` for `TNGenInvDerivable (diamondGraph 8) (diamondPremises 8 F8_148)`:**
1. `X ∩ P = ∅`; OR
2. `vA 8 ∉ X ∩ P`, `vE 8 ∉ X ∩ P`, and `vA 8 ∈ (diamondGraph 8).ancIn P (X ∩ P)`; OR
3. `X ∩ P = {vE 8}`, `vA 8 ∉ P`, and `(Bset8 P).card % 3 = 1 ∨ Bset8 P = Finset.univ`. -/
def Inv8 (X P : Finset (Fin 10)) : Prop :=
  (X ∩ P = ∅) ∨
  (vA 8 ∉ X ∩ P ∧ vE 8 ∉ X ∩ P ∧ vA 8 ∈ (diamondGraph 8).ancIn P (X ∩ P)) ∨
  (X ∩ P = {vE 8} ∧ vA 8 ∉ P ∧ ((Bset8 P).card % 3 = 1 ∨ Bset8 P = Finset.univ))

private lemma d8_dir_iff (u v : Fin 10) :
    (diamondGraph 8).dir u v ↔
      (u = vA 8 ∧ ∃ i : Fin 8, v = vB i) ∨ ((∃ i : Fin 8, u = vB i) ∧ v = vE 8) := by
  fin_cases u <;> fin_cases v <;> decide

private lemma vA8_not_mem_of_Inv8 {X P : Finset (Fin 10)} (h : Inv8 X P) : vA 8 ∉ X ∩ P := by
  rcases h with h1 | ⟨hA, _, _⟩ | ⟨h3, _, _⟩
  · rw [h1]; simp
  · exact hA
  · rw [h3]; decide

private lemma d8_ancIn_vE_of_notA {P : Finset (Fin 10)} (hE : vE 8 ∈ P) (hnotA : vA 8 ∉ P) :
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

private lemma d8_Bset8_nonempty_of_mod {P : Finset (Fin 10)}
    (h : (Bset8 P).card % 3 = 1 ∨ Bset8 P = Finset.univ) : ∃ i : Fin 8, vB i ∈ P := by
  have hpos : 0 < (Bset8 P).card := by
    rcases h with hm | hu
    · omega
    · rw [hu]; decide
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

private lemma d8_vA_mem_ancIn_of_vB {P X : Finset (Fin 10)} {i : Fin 8}
    (hA : vA 8 ∈ P) (hB : vB i ∈ X ∩ P) : vA 8 ∈ (diamondGraph 8).ancIn P (X ∩ P) := by
  rw [(diamondGraph 8).mem_ancIn_iff]
  refine ⟨vB i, Finset.mem_inter.mpr ⟨hB, (Finset.mem_inter.mp hB).2⟩, hA, ?_⟩
  refine Relation.ReflTransGen.single ⟨hA, (Finset.mem_inter.mp hB).2, ?_⟩
  exact (d8_dir_iff (vA 8) (vB i)).mpr (Or.inl ⟨rfl, i, rfl⟩)

private lemma d8_vA_mem_P_of_ancIn {P X : Finset (Fin 10)}
    (h : vA 8 ∈ (diamondGraph 8).ancIn P X) : vA 8 ∈ P :=
  (diamondGraph 8).ancIn_subset P X h

private lemma d8_mem_of_ne_AE {v : Fin 10} (hA : v ≠ vA 8) (hE : v ≠ vE 8) :
    ∃ i : Fin 8, v = vB i := by
  fin_cases v <;>
    (first | exact absurd rfl hA | exact absurd rfl hE |
      exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩ |
      exact ⟨4, by decide⟩ | exact ⟨5, by decide⟩ | exact ⟨6, by decide⟩ | exact ⟨7, by decide⟩)

private lemma exists_mem_of_flipPath {ι : Type} [DecidableEq ι] {𝒥 : Finset (Finset ι)}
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
  have := hconst _ _ hr
  exact Bool.false_ne_true this

/-- Helper: `Inv8` is preserved by ANY `hg` hypergraph flip derivation on `diamondGraph 8`
(handles BOTH `hg` AND `r3` as a 3-block special case!). -/
private theorem Inv8_of_hg {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : ι → Finset (Fin 10)} (X : Finset (Fin 10)) (𝒥 : Finset (Finset ι))
    (hBP : BlockPartition (diamondGraph 8) S)
    (ih : ∀ J ∈ 𝒥, Inv8 (openIdx (diamondGraph 8) X (Finset.univ.biUnion S) (J.biUnion S)) (J.biUnion S))
    (hr : Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true)) :
    Inv8 X (Finset.univ.biUnion S) := by
  set P := Finset.univ.biUnion S
  have hOpenSub : ∀ (T : Finset (Fin 10)),
      openIdx (diamondGraph 8) X P T ∩ T = openIdx (diamondGraph 8) X P T :=
    fun T => Finset.inter_eq_left.mpr Finset.inter_subset_left
  have hAnot : vA 8 ∉ X ∩ P := by
    intro hA
    rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp hA).2 with ⟨iA, _, hiA⟩
    obtain ⟨J, hJ, hiAJ⟩ := exists_mem_of_flipPath hr iA
    have hA_in_J : vA 8 ∈ J.biUnion S := Finset.mem_biUnion.mpr ⟨iA, hiAJ, hiA⟩
    have hAo : vA 8 ∈ openIdx (diamondGraph 8) X P (J.biUnion S) :=
      Finset.mem_inter.mpr ⟨hA_in_J, Finset.mem_union_left _ (Finset.mem_inter.mp hA).1⟩
    exact vA8_not_mem_of_Inv8 (ih J hJ) (by rw [hOpenSub]; exact hAo)
  by_cases hX0 : X ∩ P = ∅
  · exact Or.inl hX0
  · by_cases hE : vE 8 ∈ X ∩ P
    · have hEX : vE 8 ∈ X := (Finset.mem_inter.mp hE).1
      have hEP : vE 8 ∈ P := (Finset.mem_inter.mp hE).2
      rcases Finset.mem_biUnion.mp hEP with ⟨iE, _, hiE⟩
      -- Unique block index `blk b` for every `b ∈ Bset8 P`
      have hblk_ex : ∀ b : Fin 8, b ∈ Bset8 P → ∃ i : ι, vB b ∈ S i := fun b hb => by
        rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hb).2 with ⟨i, _, hi⟩
        exact ⟨i, hi⟩
      let blk : Fin 8 → ι := fun b =>
        if h : b ∈ Bset8 P then Classical.choose (hblk_ex b h) else iE
      have hblk_mem : ∀ b (hb : b ∈ Bset8 P), vB b ∈ S (blk b) := fun b hb => by
        simp only [blk, hb, ↓reduceDIte]
        exact Classical.choose_spec (hblk_ex b hb)
      have hblk_iff_J : ∀ (J : Finset ι) (b : Fin 8), b ∈ Bset8 P →
          (blk b ∈ J ↔ b ∈ Bset8 (J.biUnion S)) := fun J b hb => by
        simp only [Bset8, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · intro hJ; exact ⟨blk b, hJ, hblk_mem b hb⟩
        · rintro ⟨j, hjJ, hbj⟩
          have heq : blk b = j := by
            by_contra hne
            exact Finset.disjoint_left.mp (hBP.1 (blk b) j hne) (hblk_mem b hb) hbj
          exact heq ▸ hjJ
      have hiE_mem_J : ∀ (J : Finset ι), vE 8 ∈ J.biUnion S ↔ iE ∈ J := fun J => by
        simp only [Finset.mem_biUnion]
        constructor
        · rintro ⟨j, hjJ, hjE⟩
          have heq : j = iE := by
            by_contra hne
            exact Finset.disjoint_left.mp (hBP.1 j iE hne) hjE hiE
          exact heq ▸ hjJ
        · intro hJ; exact ⟨iE, hJ, hiE⟩
      -- Every `J ∈ 𝒥` with `iE ∈ J` satisfies Clause 3!
      have hJ_E : ∀ J ∈ 𝒥, iE ∈ J →
          openIdx (diamondGraph 8) X P (J.biUnion S) = {vE 8} ∧
          vA 8 ∉ J.biUnion S ∧
          ((Bset8 (J.biUnion S)).card % 3 = 1 ∨ Bset8 (J.biUnion S) = Finset.univ) := by
        intro J hJ hiEJ
        have hih := ih J hJ
        unfold Inv8 at hih; rw [hOpenSub] at hih
        have hEo : vE 8 ∈ openIdx (diamondGraph 8) X P (J.biUnion S) :=
          Finset.mem_inter.mpr ⟨(hiE_mem_J J).mpr hiEJ, Finset.mem_union_left _ hEX⟩
        rcases hih with h1 | ⟨_, hEno, _⟩ | h3
        · rw [h1] at hEo; exact False.elim (Finset.notMem_empty _ hEo)
        · exact False.elim (hEno hEo)
        · exact h3
      -- First rule out `vA 8 ∈ P` via the 2-clause invariant `R_hg`!
      have hNotAP : vA 8 ∉ P := by
        intro hAP
        rcases Finset.mem_biUnion.mp hAP with ⟨iA, _, hiA⟩
        have hiA_mem_J : ∀ (J : Finset ι), vA 8 ∈ J.biUnion S ↔ iA ∈ J := fun J => by
          simp only [Finset.mem_biUnion]
          constructor
          · rintro ⟨j, hjJ, hjA⟩
            have heq : j = iA := by
              by_contra hne
              exact Finset.disjoint_left.mp (hBP.1 j iA hne) hjA hiA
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
              (d8_dir_iff (vA 8) (vB b)).mpr (Or.inl ⟨rfl, b, rfl⟩)⟩
          exact vA8_not_mem_of_Inv8 (ih J hJ) (by rw [hOpenSub]; exact hAo)
        have hJ_neither : ∀ J ∈ 𝒥, iA ∉ J → iE ∉ J → ∀ b ∈ Bset8 P, blk b ∉ J := by
          intro J hJ hiAnJ hiEnJ b hb hblkJ
          have hbJS : vB b ∈ J.biUnion S := by
            have := (hblk_iff_J J b hb).mp hblkJ
            exact (Finset.mem_filter.mp this).2
          have hEnotJS : vE 8 ∉ J.biUnion S := fun h => hiEnJ ((hiE_mem_J J).mp h)
          have hBo : vB b ∈ openIdx (diamondGraph 8) X P (J.biUnion S) := by
            refine Finset.mem_inter.mpr ⟨hbJS, Finset.mem_union_right _ ?_⟩
            simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨vE 8, Finset.mem_sdiff.mpr ⟨hEP, hEnotJS⟩,
              (d8_dir_iff (vB b) (vE 8)).mpr (Or.inr ⟨⟨b, rfl⟩, rfl⟩)⟩
          have hih := ih J hJ
          unfold Inv8 at hih; rw [hOpenSub] at hih
          rcases hih with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
          · rw [h1] at hBo; exact Finset.notMem_empty _ hBo
          · exact hiAnJ ((hiA_mem_J J).mp (d8_vA_mem_P_of_ancIn hanc))
          · rw [h3, Finset.mem_singleton] at hBo
            fin_cases b <;> exact absurd hBo (by decide)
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
              refine ⟨by simp [flipOn, hiAJ, hAf], by simp [flipOn, hiEnJ, hEf], fun b hb => by
                simp [flipOn, hallB b hb, hallf b hb]⟩
            · have hfl : fl = true := (hmatch iA hiAJ).symm.trans hAt
              left
              exact ⟨by simp [flipOn, hiAJ, hAt], Or.inl (by simp [flipOn, hiEnJ, hEf])⟩
          · by_cases hiEJ : iE ∈ J
            · obtain ⟨b₀, hb₀JS⟩ := d8_Bset8_nonempty_of_mod (hJ_E J hJ hiEJ).2.2
              have hb₀P : b₀ ∈ Bset8 P := by
                simp only [Bset8, Finset.mem_filter, Finset.mem_univ, true_and]
                exact Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J) hb₀JS
              have hblk₀J : blk b₀ ∈ J := (hblk_iff_J J b₀ hb₀P).mpr
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₀JS⟩)
              rcases hR1 with ⟨hAf, _⟩ | ⟨_, hEf, hallt⟩
              · left
                refine ⟨by simp [flipOn, hiAJ, hAf], ?_⟩
                cases hfl : fl
                · right
                  have hb₀f : st₁ (blk b₀) = false := (hmatch (blk b₀) hblk₀J).trans hfl
                  exact ⟨b₀, hb₀P, by simp [flipOn, hblk₀J, hb₀f]⟩
                · left
                  have hiEt : st₁ iE = true := (hmatch iE hiEJ).trans hfl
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
              · right; refine ⟨by simp [flipOn, hiAJ, hAt], by simp [flipOn, hiEJ, hEf], fun b hb => by
                  simp [flipOn, hnoB b hb, hallt b hb]⟩
        have hR_end : Rh (fun _ => true) := by
          have hR_gen : ∀ st₁ st₂, Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) st₁ st₂ → Rh st₁ → Rh st₂ := by
            intro st₁ st₂ hp; induction hp with
            | refl => exact id
            | tail _ hst ih' => exact fun h => hR_step _ _ hst (ih' h)
          exact hR_gen _ _ hr (Or.inl ⟨rfl, Or.inl rfl⟩)
        rcases hR_end with ⟨hAf, _⟩ | ⟨_, hEf, _⟩
        · exact Bool.false_ne_true hAf.symm
        · exact Bool.false_ne_true hEf.symm
      -- Now `vA 8 ∉ P`! Prove Clause 3 on `(X, P)`!
      right; right
      have hXP_eq : X ∩ P = {vE 8} := by
        ext v; simp only [Finset.mem_singleton]
        constructor
        · intro hv
          by_contra hvE
          have hvA : v ≠ vA 8 := fun h => hNotAP (h ▸ (Finset.mem_inter.mp hv).2)
          obtain ⟨b, rfl⟩ := d8_mem_of_ne_AE hvA hvE
          have hbP : b ∈ Bset8 P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hv).2⟩
          obtain ⟨J, hJ, hblkJ⟩ := exists_mem_of_flipPath hr (blk b)
          have hbJS : vB b ∈ J.biUnion S := Finset.mem_biUnion.mpr ⟨blk b, hblkJ, hblk_mem b hbP⟩
          have hBo : vB b ∈ openIdx (diamondGraph 8) X P (J.biUnion S) :=
            Finset.mem_inter.mpr ⟨hbJS, Finset.mem_union_left _ (Finset.mem_inter.mp hv).1⟩
          have hih := ih J hJ
          unfold Inv8 at hih; rw [hOpenSub] at hih
          rcases hih with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
          · rw [h1] at hBo; exact Finset.notMem_empty _ hBo
          · exact hNotAP (Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J)
              (d8_vA_mem_P_of_ancIn hanc))
          · rw [h3, Finset.mem_singleton] at hBo
            fin_cases b <;> exact absurd hBo (by decide)
        · rintro rfl; exact hE
      refine ⟨hXP_eq, hNotAP, ?_⟩
      -- If some `J ∈ 𝒥` has `Bset8 (J.biUnion S) = Finset.univ`, then `Bset8 P = Finset.univ`!
      by_cases hUniv : ∃ J ∈ 𝒥, Bset8 (J.biUnion S) = Finset.univ
      · right
        rcases hUniv with ⟨J, _, hJU⟩
        apply Finset.eq_univ_iff_forall.mpr; intro b
        have hbJ : b ∈ Bset8 (J.biUnion S) := by rw [hJU]; exact Finset.mem_univ b
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ b,
          Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J) (Finset.mem_filter.mp hbJ).2⟩
      · left
        push Not at hUniv
        -- For every `J ∈ 𝒥`: if `iE ∈ J` then `(Bset8 (J.biUnion S)).card % 3 = 1`;
        -- if `iE ∉ J` then `Bset8 (J.biUnion S) = ∅`!
        have hJ_notE_empty : ∀ J ∈ 𝒥, iE ∉ J → ∀ b ∈ Bset8 P, blk b ∉ J := by
          intro J hJ hiEnJ b hb hblkJ
          have hbJS : vB b ∈ J.biUnion S := Finset.mem_biUnion.mpr ⟨blk b, hblkJ, hblk_mem b hb⟩
          have hEnotJS : vE 8 ∉ J.biUnion S := fun h => hiEnJ ((hiE_mem_J J).mp h)
          have hBo : vB b ∈ openIdx (diamondGraph 8) X P (J.biUnion S) := by
            refine Finset.mem_inter.mpr ⟨hbJS, Finset.mem_union_right _ ?_⟩
            simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨vE 8, Finset.mem_sdiff.mpr ⟨hEP, hEnotJS⟩,
              (d8_dir_iff (vB b) (vE 8)).mpr (Or.inr ⟨⟨b, rfl⟩, rfl⟩)⟩
          have hih := ih J hJ; unfold Inv8 at hih; rw [hOpenSub] at hih
          rcases hih with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
          · rw [h1] at hBo; exact Finset.notMem_empty _ hBo
          · exact hNotAP (Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J)
              (d8_vA_mem_P_of_ancIn hanc))
          · rw [h3, Finset.mem_singleton] at hBo; fin_cases b <;> exact absurd hBo (by decide)
        let f3 : (ι → Bool) → ℕ := fun st =>
          (((Bset8 P).filter (fun b => st (blk b) = true)).card + (if st iE then 2 else 0)) % 3
        have hf3_step : ∀ st₁ st₂, FlipStep (· ∈ 𝒥) st₁ st₂ → f3 st₁ = f3 st₂ := by
          rintro st₁ st₂ ⟨J, fl, hJ, hmatch, rfl⟩
          by_cases hiEJ : iE ∈ J
          · have hmod1 : (Bset8 (J.biUnion S)).card % 3 = 1 :=
              (hJ_E J hJ hiEJ).2.2.resolve_right (hUniv J hJ)
            have hBJ_sub : Bset8 (J.biUnion S) ⊆ Bset8 P := fun b hb =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ b,
                Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J) (Finset.mem_filter.mp hb).2⟩
            cases hfl : fl
            · -- `fl = false`: filtered set gains `Bset8 (J.biUnion S)` (disjoint!) and `iE` goes `false → true`!
              have hset : (Bset8 P).filter (fun b => flipOn st₁ J (blk b) = true) =
                  (Bset8 P).filter (fun b => st₁ (blk b) = true) ∪ Bset8 (J.biUnion S) := by
                ext b; simp only [Finset.mem_filter, Finset.mem_union]
                constructor
                · rintro ⟨hbP, hst⟩
                  simp only [flipOn] at hst
                  by_cases hblkJ : blk b ∈ J
                  · exact Or.inr ((hblk_iff_J J b hbP).mp hblkJ)
                  · simp only [hblkJ, ↓reduceIte] at hst; exact Or.inl ⟨hbP, hst⟩
                · rintro (⟨hbP, hst⟩ | hbJ)
                  · refine ⟨hbP, ?_⟩
                    simp only [flipOn]
                    by_cases hblkJ : blk b ∈ J
                    · have h1 := (hmatch (blk b) hblkJ).trans hfl
                      exact absurd (hst.symm.trans h1) Bool.false_ne_true.symm
                    · simp [hblkJ, hst]
                  · have hbP := hBJ_sub hbJ
                    have hblkJ := (hblk_iff_J J b hbP).mpr hbJ
                    have h1 := (hmatch (blk b) hblkJ).trans hfl
                    exact ⟨hbP, by simp [flipOn, hblkJ, h1]⟩
              have hdisj : Disjoint ((Bset8 P).filter (fun b => st₁ (blk b) = true)) (Bset8 (J.biUnion S)) :=
                Finset.disjoint_left.mpr fun b hb1 hbJ => by
                  have hbP := (Finset.mem_filter.mp hb1).1
                  have h1 := (Finset.mem_filter.mp hb1).2
                  have h2 := (hmatch (blk b) ((hblk_iff_J J b hbP).mpr hbJ)).trans hfl
                  exact Bool.false_ne_true (h2.symm.trans h1)
              have hcard := Finset.card_union_of_disjoint hdisj
              have hiE1 : st₁ iE = false := (hmatch iE hiEJ).trans hfl
              dsimp only [f3]; rw [hset, hcard]
              simp only [flipOn, hiE1, hiEJ, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
              omega
            · -- `fl = true`: filtered set loses `Bset8 (J.biUnion S)` (subset!) and `iE` goes `true → false`!
              have hsub : Bset8 (J.biUnion S) ⊆ (Bset8 P).filter (fun b => st₁ (blk b) = true) :=
                fun b hbJ => by
                  have hbP := hBJ_sub hbJ
                  exact Finset.mem_filter.mpr ⟨hbP, (hmatch (blk b) ((hblk_iff_J J b hbP).mpr hbJ)).trans hfl⟩
              have hset : (Bset8 P).filter (fun b => flipOn st₁ J (blk b) = true) =
                  (Bset8 P).filter (fun b => st₁ (blk b) = true) \ Bset8 (J.biUnion S) := by
                ext b; simp only [Finset.mem_filter, Finset.mem_sdiff]
                constructor
                · rintro ⟨hbP, hst⟩
                  simp only [flipOn] at hst
                  by_cases hblkJ : blk b ∈ J
                  · have h1 := (hmatch (blk b) hblkJ).trans hfl
                    simp [hblkJ, h1] at hst
                  · simp only [hblkJ, ↓reduceIte] at hst
                    exact ⟨⟨hbP, hst⟩, fun hbJ => hblkJ ((hblk_iff_J J b hbP).mpr hbJ)⟩
                · rintro ⟨⟨hbP, hst⟩, hbNotJ⟩
                  have hblkNotJ : blk b ∉ J := fun h => hbNotJ ((hblk_iff_J J b hbP).mp h)
                  exact ⟨hbP, by simp [flipOn, hblkNotJ, hst]⟩
              have hcard := Finset.card_sdiff_of_subset hsub
              have hle := Finset.card_le_card hsub
              have hiE1 : st₁ iE = true := (hmatch iE hiEJ).trans hfl
              dsimp only [f3]; rw [hset, hcard]
              simp only [flipOn, hiE1, hiEJ, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
              omega
          · have hnoB := hJ_notE_empty J hJ hiEJ
            have hset : (Bset8 P).filter (fun b => flipOn st₁ J (blk b) = true) =
                (Bset8 P).filter (fun b => st₁ (blk b) = true) := by
              ext b; simp only [Finset.mem_filter]
              constructor
              · rintro ⟨hbP, hst⟩; exact ⟨hbP, by simpa [flipOn, hnoB b hbP] using hst⟩
              · rintro ⟨hbP, hst⟩; exact ⟨hbP, by simp [flipOn, hnoB b hbP, hst]⟩
            dsimp only [f3]; rw [hset]; simp [flipOn, hiEJ]
        have hf3_eq : f3 (fun _ => false) = f3 (fun _ => true) := by
          have hgen : ∀ st₁ st₂, Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) st₁ st₂ → f3 st₁ = f3 st₂ := by
            intro st₁ st₂ hp; induction hp with
            | refl => rfl
            | tail _ hst ih' => exact ih'.trans (hf3_step _ _ hst)
          exact hgen _ _ hr
        have h0 : f3 (fun _ => false) = 0 := by simp [f3]
        have h1 : f3 (fun _ => true) = ((Bset8 P).card + 2) % 3 := by simp [f3]
        rw [h0, h1] at hf3_eq
        omega
    · -- `vE 8 ∉ X ∩ P`, `vA 8 ∉ X ∩ P`, `X ∩ P ≠ ∅`
      right; left; refine ⟨hAnot, hE, ?_⟩
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hX0
      obtain ⟨b, rfl⟩ := d8_mem_of_ne_AE (fun h => hAnot (h ▸ hx)) (fun h => hE (h ▸ hx))
      rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp hx).2 with ⟨ib, _, hib⟩
      obtain ⟨J, hJ, hibJ⟩ := exists_mem_of_flipPath hr ib
      have hBo : vB b ∈ openIdx (diamondGraph 8) X P (J.biUnion S) :=
        Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨ib, hibJ, hib⟩, Finset.mem_union_left _ (Finset.mem_inter.mp hx).1⟩
      have hih := ih J hJ; unfold Inv8 at hih; rw [hOpenSub] at hih
      have hA_in_P : vA 8 ∈ P := by
        rcases hih with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
        · rw [h1] at hBo; exact False.elim (Finset.notMem_empty _ hBo)
        · exact Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J)
            (d8_vA_mem_P_of_ancIn hanc)
        · rw [h3, Finset.mem_singleton] at hBo; fin_cases b <;> exact absurd hBo (by decide)
      exact d8_vA_mem_ancIn_of_vB hA_in_P hx

/-! #### Cyclic `QuiverTNGenInvDerivable` 1×1 Scalar Blockers for `Inv8` -/

private def arcIndices (L : ℕ) (r : Fin (L + 1)) (len : ℕ) : Finset (Fin (L + 1)) :=
  (Finset.range len).image (fun t => r + finNat L t)

private lemma evalWord_unit_cycleWord {L : ℕ} (f : Fin (L + 1) → ℝ) (r : Fin (L + 1)) (len : ℕ) :
    evalWord (fun s => Matrix.of (fun (_ _ : Unit) => f s)) (cycleWord L r len) () () =
      ∏ t ∈ Finset.range len, f (r + finNat L t) := by
  induction len with
  | zero => simp [cycleWord, evalWord]
  | succ k ih =>
    have hstep : cycleWord L r (k + 1) = cycleWord L r k ++ [r + finNat L k] := rfl
    rw [hstep, evalWord_append, evalWord_singleton, Matrix.mul_apply, Fintype.sum_unique,
      ih, Finset.prod_range_succ]
    rfl

private lemma cycleDeriv_scalar_prod {L : ℕ} {𝒜 : Finset (Fin (L + 1) × ℕ)}
    (hDeriv : QuiverTNGenInvDerivable
      { w | ∃ a ∈ 𝒜, w = cycleWord L a.1 a.2 } (cycleWord L 0 (L + 1)))
    (f : Fin (L + 1) → ℝ)
    (hPrem : ∀ a ∈ 𝒜, ∏ t ∈ Finset.range a.2, f (a.1 + finNat L t) = 1) :
    ∏ s : Fin (L + 1), f s = 1 := by
  let M1 : Fin (L + 1) → Matrix Unit Unit ℝ := fun _ => Matrix.of (fun _ _ => (1 : ℝ))
  let M2 : Fin (L + 1) → Matrix Unit Unit ℝ := fun s => Matrix.of (fun _ _ => f s)
  have hsound := hDeriv.sound (M := M1) (M' := M2) (by
    rintro w ⟨a, ha, rfl⟩
    ext ⟨⟩ ⟨⟩
    rw [evalWord_unit_cycleWord (fun _ => 1), evalWord_unit_cycleWord f,
      Finset.prod_const_one, hPrem a ha])
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_unique] at hsound
  rw [evalWord_unit_cycleWord (fun _ => 1), evalWord_unit_cycleWord f, Finset.prod_const_one] at hsound
  have hbij : (∏ t ∈ Finset.range (L + 1), f ((0 : Fin (L + 1)) + finNat L t)) = ∏ s : Fin (L + 1), f s := by
    refine Finset.prod_bij (fun t _ => (0 : Fin (L + 1)) + finNat L t)
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb heq => by
        have h1 : (finNat L a).val = (finNat L b).val := by
          have := congrArg Fin.val (add_left_cancel heq); exact this
        rw [finNat_val_of_lt (Finset.mem_range.mp ha), finNat_val_of_lt (Finset.mem_range.mp hb)] at h1
        exact h1)
      (fun s _ => ⟨s.val, Finset.mem_range.mpr s.2, by
        rw [zero_add]; exact Fin.ext (finNat_val_of_lt s.2)⟩)
      (fun _ _ => rfl)
  rw [hbij] at hsound
  exact hsound.symm

private lemma prod_range_sign_eq {L : ℕ} (U : Finset (Fin (L + 1))) (r : Fin (L + 1)) {len : ℕ}
    (hlen : len ≤ L) :
    (∏ t ∈ Finset.range len, (if r + finNat L t ∈ U then (-1 : ℝ) else 1)) =
      (-1 : ℝ) ^ (U ∩ arcIndices L r len).card := by
  have hinj : Set.InjOn (fun t => r + finNat L t) (Finset.range len : Set ℕ) := by
    intro a ha b hb heq
    have h1 : (finNat L a).val = (finNat L b).val := congrArg Fin.val (add_left_cancel heq)
    have ha' : a < L + 1 := Nat.lt_of_lt_of_le (Finset.mem_range.mp ha) (Nat.le_succ_of_le hlen)
    have hb' : b < L + 1 := Nat.lt_of_lt_of_le (Finset.mem_range.mp hb) (Nat.le_succ_of_le hlen)
    rwa [finNat_val_of_lt ha', finNat_val_of_lt hb'] at h1
  have hprod : (∏ s ∈ arcIndices L r len, (if s ∈ U then (-1 : ℝ) else 1)) =
      ∏ t ∈ Finset.range len, (if r + finNat L t ∈ U then (-1 : ℝ) else 1) :=
    Finset.prod_image (fun a ha b hb heq => hinj ha hb heq)
  rw [← hprod, ← Finset.prod_filter, Finset.prod_const]
  congr 1; congr 1
  ext s; simp only [Finset.mem_filter, Finset.mem_inter]; tauto

private lemma cycleDeriv_exists_odd_inter {L : ℕ} {𝒜 : Finset (Fin (L + 1) × ℕ)}
    (h𝒜_bounds : ∀ a ∈ 𝒜, 1 ≤ a.2 ∧ a.2 ≤ L)
    (hDeriv : QuiverTNGenInvDerivable
      { w | ∃ a ∈ 𝒜, w = cycleWord L a.1 a.2 } (cycleWord L 0 (L + 1)))
    (U : Finset (Fin (L + 1))) (hUodd : Odd U.card) :
    ∃ a ∈ 𝒜, Odd (U ∩ arcIndices L a.1 a.2).card := by
  by_contra hno
  push Not at hno
  have hprod := cycleDeriv_scalar_prod hDeriv (fun s => if s ∈ U then (-1 : ℝ) else 1) (fun a ha => by
    rw [prod_range_sign_eq U a.1 (h𝒜_bounds a ha).2]
    exact (hno a ha).neg_one_pow)
  have hfull : (∏ s : Fin (L + 1), (if s ∈ U then (-1 : ℝ) else 1)) = (-1 : ℝ) ^ U.card := by
    rw [← Finset.prod_filter, Finset.prod_const]
    congr 1; congr 1; ext s; simp
  rw [hfull, hUodd.neg_one_pow] at hprod
  norm_num at hprod

private lemma cycleDeriv_exists_mem {L : ℕ} {𝒜 : Finset (Fin (L + 1) × ℕ)}
    (h𝒜_bounds : ∀ a ∈ 𝒜, 1 ≤ a.2 ∧ a.2 ≤ L)
    (hDeriv : QuiverTNGenInvDerivable
      { w | ∃ a ∈ 𝒜, w = cycleWord L a.1 a.2 } (cycleWord L 0 (L + 1)))
    (s : Fin (L + 1)) :
    ∃ a ∈ 𝒜, s ∈ arcIndices L a.1 a.2 := by
  obtain ⟨a, ha, hodd⟩ := cycleDeriv_exists_odd_inter h𝒜_bounds hDeriv {s} (by simp)
  refine ⟨a, ha, ?_⟩
  by_contra hnot
  have he : ({s} ∩ arcIndices L a.1 a.2) = ∅ := by ext x; simp [hnot]
  rw [he, Finset.card_empty] at hodd
  exact Nat.not_odd_zero hodd

private lemma mem_arcIndices_of_internal {L : ℕ} {r q : Fin (L + 1)} {len : ℕ}
    (hq : q ∈ (Finset.range (len - 1)).image (fun t => r + finNat L (t + 1))) :
    q - 1 ∈ arcIndices L r len ∧ q ∈ arcIndices L r len := by
  rcases Finset.mem_image.mp hq with ⟨t, ht, rfl⟩
  have ht' : t < len - 1 := Finset.mem_range.mp ht
  constructor
  · refine Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), ?_⟩
    rw [finNat_succ, ← add_assoc, add_sub_cancel_right]
  · exact Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr (by omega), rfl⟩

/-! #### `MultiSplitLFSPath` Combinatorial Blockers for `Inv8` -/

private lemma multiSplit_to_fullStep {K R : Type} [DecidableEq K] [DecidableEq R]
    {D : K → Finset R} {J : Finset K} {ℱ : Finset (Finset K)}
    {st₁ st₂ : (K → Bool) × Bool} (h : MultiSplitSwapStep D J ℱ st₁ st₂) :
    FullSwapStep ℱ st₁ st₂ := by
  rcases h with ⟨S, hS, _, hmatch, hw2, hs2⟩
  exact ⟨S, hS, hmatch, hw2, hs2⟩

private lemma fullPath_of_multiSplitPath {K R : Type} [DecidableEq K] [DecidableEq R]
    {D : K → Finset R} {J : Finset K} {ℱ : Finset (Finset K)}
    {st₁ st₂ : (K → Bool) × Bool} (h : Relation.ReflTransGen (MultiSplitSwapStep D J ℱ) st₁ st₂) :
    Relation.ReflTransGen (FullSwapStep ℱ) st₁ st₂ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact Relation.ReflTransGen.tail ih (multiSplit_to_fullStep hst)

private lemma multiSplitLFS_has_premise {K R : Type} [DecidableEq K] [DecidableEq R]
    {D : K → Finset R} {J : Finset K} {ℱ : Finset (Finset K)}
    (hpath : MultiSplitLFSPath D J ℱ) : ∃ S ∈ ℱ, True := by
  rcases hpath with ⟨w₀, Ps, _, _, _, _, hFull, hMS⟩
  have hflip : ∀ {st₁ st₂ : (K → Bool) × Bool},
      Relation.ReflTransGen (FullSwapStep ℱ) st₁ st₂ → st₁.2 ≠ st₂.2 → ∃ S ∈ ℱ, True := by
    intro st₁ st₂ hp hne
    induction hp with
    | refl => exact absurd rfl hne
    | @tail b c _ hst ih =>
      rcases hst with ⟨S, hS, _, _, _⟩
      exact ⟨S, hS, trivial⟩
  cases w₀
  · exact hflip (fullPath_of_multiSplitPath hMS) Bool.false_ne_true
  · exact hflip hFull Bool.false_ne_true

private lemma not_all_mem_of_multiSplitLFSPath {K R : Type} [DecidableEq K] [DecidableEq R]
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
      have hstep : xor (b.1 i₀) b.2 = xor (c.1 i₀) c.2 := by
        rw [hw2, hs2]; simp only [hiS, ↓reduceIte, hbm]
        cases b.2 <;> decide
      exact ih.trans hstep
  cases w₀
  · have hPsE : Ps = ∅ := hw₀ rfl
    have h1 := hxor_inv (fullPath_of_multiSplitPath hMS)
    simp only [hPsE, Finset.biUnion_empty, Finset.empty_union] at h1
    cases h : decide (i₀ ∈ J) <;> simp [h] at h1
  · have h1 := hxor_inv hFull
    have hiPs : i₀ ∈ Ps.biUnion id := by
      simp only [Bool.xor_false, Bool.xor_true] at h1
      by_contra hnot
      simp [hnot] at h1
    have hiNotJ : i₀ ∉ J := by
      rcases Finset.mem_biUnion.mp hiPs with ⟨S, hSPs, hiS⟩
      exact Finset.disjoint_left.mp (hPsJ S hSPs) hiS
    have h2 := hxor_inv (fullPath_of_multiSplitPath hMS)
    have hiU : i₀ ∈ Ps.biUnion id ∪ J := Finset.mem_union_left J hiPs
    simp [hiU, hiNotJ] at h2

set_option maxHeartbeats 2000000 in
/-- **Main Inductive Preservation Theorem (`TNGenInvDerivable_preserves_Inv8`):**
EVERY single one of the 13 constructors of `TNGenInvDerivable` preserves `Inv8` on
`(diamondGraph 8, diamondPremises 8 F8_148)`! -/
theorem TNGenInvDerivable_preserves_Inv8 {X P : Finset (Fin 10)}
    (h : TNGenInvDerivable (diamondGraph 8) (diamondPremises 8 F8_148) X P) :
    Inv8 X P := by
  induction h with
  | @input p hp _ =>
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · right; left
      have h1 : branchSet 8 ∩ (Finset.univ \ ({vE 8} : Finset (Fin 10))) = branchSet 8 := by decide
      rw [h1]
      refine ⟨by decide, by decide, ?_⟩
      have h0 : vB (0 : Fin 8) ∈ branchSet 8 ∩ (Finset.univ \ ({vE 8} : Finset (Fin 10))) := by
        rw [h1]; decide
      have hanc := d8_vA_mem_ancIn_of_vB (P := Finset.univ \ ({vE 8} : Finset (Fin 10)))
        (X := branchSet 8) (i := 0) (by decide) h0
      rwa [h1] at hanc
    · rcases Finset.mem_image.mp hp' with ⟨S, hS, rfl⟩
      right; right
      have hP : Finset.univ \ (Finset.univ \ (S.image (vB (k := 8)) ∪ {vE 8})) =
          S.image (vB (k := 8)) ∪ {vE 8} := by ext v; simp
      rw [hP]
      have hInt : {vE 8} ∩ (S.image (vB (k := 8)) ∪ {vE 8}) = {vE 8} := by
        ext v; simp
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
      refine ⟨hInt, hnotA, ?_⟩
      rw [hBS]
      simp only [F8_148, Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · left; decide
      · left; decide
      · left; decide
      · left; decide
      · left; decide
      · left; decide
      · left; decide
      · left; decide
      · left; decide
      · right; rfl
  | empty P => left; simp
  | @canon_down X P hXP _ ih =>
    have hXsub : X ⊆ (diamondGraph 8).ancIn P X := fun v hv => by
      rw [(diamondGraph 8).mem_ancIn_iff]
      exact ⟨v, Finset.mem_inter.mpr ⟨hv, hXP hv⟩, hXP hv, Relation.ReflTransGen.refl⟩
    have hIntP : X ∩ P = X := Finset.inter_eq_left.mpr hXP
    have hIntA : X ∩ (diamondGraph 8).ancIn P X = X := Finset.inter_eq_left.mpr hXsub
    unfold Inv8 at ih ⊢; rw [hIntP] at ih; rw [hIntA]
    rcases ih with h1 | ⟨hA, hE, hanc⟩ | ⟨h3, hnotA, hmod⟩
    · exact Or.inl h1
    · right; left; refine ⟨hA, hE, ?_⟩
      have hAne : X.Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        rw [he] at hanc; rw [(diamondGraph 8).mem_ancIn_iff] at hanc
        rcases hanc with ⟨y, hy, _⟩; exact Finset.notMem_empty y (Finset.mem_inter.mp hy).1
      obtain ⟨x, hx⟩ := hAne
      obtain ⟨i, rfl⟩ := d8_mem_of_ne_AE (fun h => hA (h ▸ hx)) (fun h => hE (h ▸ hx))
      have hAi := d8_vA_mem_ancIn_of_vB (P := (diamondGraph 8).ancIn P X) (X := X) (i := i)
        hanc (Finset.mem_inter.mpr ⟨hx, hXsub hx⟩)
      simpa [hIntA] using hAi
    · subst h3
      have hE : vE 8 ∈ P := hXP (Finset.mem_singleton_self _)
      rw [d8_ancIn_vE_of_notA hE hnotA]
      exact Or.inr (Or.inr ⟨rfl, hnotA, hmod⟩)
  | @canon_up X P hXP _ ih =>
    have hXsub : X ⊆ (diamondGraph 8).ancIn P X := fun v hv => by
      rw [(diamondGraph 8).mem_ancIn_iff]
      exact ⟨v, Finset.mem_inter.mpr ⟨hv, hXP hv⟩, hXP hv, Relation.ReflTransGen.refl⟩
    have hIntP : X ∩ P = X := Finset.inter_eq_left.mpr hXP
    have hIntA : X ∩ (diamondGraph 8).ancIn P X = X := Finset.inter_eq_left.mpr hXsub
    unfold Inv8 at ih ⊢; rw [hIntA] at ih; rw [hIntP]
    rcases ih with h1 | ⟨hA, hE, hanc⟩ | ⟨h3, hnotA, hmod⟩
    · exact Or.inl h1
    · right; left; refine ⟨hA, hE, ?_⟩
      have hA_in : vA 8 ∈ P := (diamondGraph 8).ancIn_subset P X ((diamondGraph 8).ancIn_subset _ _ hanc)
      have hAne : X.Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        rw [he] at hanc; rw [(diamondGraph 8).mem_ancIn_iff] at hanc
        rcases hanc with ⟨y, hy, _⟩; exact Finset.notMem_empty y (Finset.mem_inter.mp hy).1
      obtain ⟨x, hx⟩ := hAne
      obtain ⟨i, rfl⟩ := d8_mem_of_ne_AE (fun h => hA (h ▸ hx)) (fun h => hE (h ▸ hx))
      have hAi := d8_vA_mem_ancIn_of_vB (P := P) (X := X) (i := i) hA_in (Finset.mem_inter.mpr ⟨hx, hXP hx⟩)
      simpa [hIntP] using hAi
    · subst h3
      have hE : vE 8 ∈ P := hXP (Finset.mem_singleton_self _)
      have hnotAP : vA 8 ∉ P := by
        intro hAP
        obtain ⟨i, hiA⟩ := d8_Bset8_nonempty_of_mod hmod
        have hiP : vB i ∈ P := (diamondGraph 8).ancIn_subset P {vE 8} hiA
        have hAanc : vA 8 ∈ (diamondGraph 8).ancIn P {vE 8} := by
          rw [(diamondGraph 8).mem_ancIn_iff]
          refine ⟨vE 8, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, hE⟩, hAP, ?_⟩
          exact Relation.ReflTransGen.head
            ⟨hAP, hiP, (d8_dir_iff (vA 8) (vB i)).mpr (Or.inl ⟨rfl, i, rfl⟩)⟩
            (Relation.ReflTransGen.single ⟨hiP, hE, (d8_dir_iff (vB i) (vE 8)).mpr (Or.inr ⟨⟨i, rfl⟩, rfl⟩)⟩)
        exact hnotA hAanc
      rw [d8_ancIn_vE_of_notA hE hnotAP] at hmod
      exact Or.inr (Or.inr ⟨rfl, hnotAP, hmod⟩)
  | @r1 X P X' hXP hX'X _ ih =>
    have hInt : X ∩ P = X := Finset.inter_eq_left.mpr hXP
    have hInt' : X' ∩ P = X' := Finset.inter_eq_left.mpr (hX'X.trans hXP)
    unfold Inv8 at ih ⊢; rw [hInt] at ih; rw [hInt']
    by_cases hX'0 : X' = ∅
    · exact Or.inl hX'0
    · rcases ih with h1 | ⟨hA, hE, hanc⟩ | ⟨h3, hnotA, hmod⟩
      · exact Or.inl (Finset.subset_empty.mp (h1 ▸ hX'X))
      · right; left
        have hA' : vA 8 ∉ X' := fun h => hA (hX'X h)
        have hE' : vE 8 ∉ X' := fun h => hE (hX'X h)
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hX'0
        obtain ⟨i, rfl⟩ := d8_mem_of_ne_AE (fun h => hA' (h ▸ hx)) (fun h => hE' (h ▸ hx))
        have hAi := d8_vA_mem_ancIn_of_vB (P := P) (X := X') (i := i) (d8_vA_mem_P_of_ancIn hanc)
          (Finset.mem_inter.mpr ⟨hx, (hX'X.trans hXP) hx⟩)
        exact ⟨hA', hE', by simpa [hInt'] using hAi⟩
      · subst h3
        have hEq : X' = {vE 8} := (Finset.subset_singleton_iff.mp hX'X).resolve_left hX'0
        exact Or.inr (Or.inr ⟨hEq, hnotA, hmod⟩)
  | @r2 X P C hXP hanc _ ih =>
    set X' := PGIDHorizon.latProjCCompOfSet (diamondGraph 8) (P \ X) X C
    set P' := latProjBlock (diamondGraph 8) (P \ X) X'
    have hX'X : X' ⊆ X := PGIDHorizon.latProjCCompOfSet_subset (diamondGraph 8) (P \ X) X C
    have hX'P' : X' ⊆ P' := Finset.subset_union_left
    have hP'P : P' ⊆ P := by
      intro v hv
      simp only [P', latProjBlock, Finset.mem_union, Finset.mem_filter] at hv
      rcases hv with hvX' | ⟨hvM, _⟩
      · exact hXP (hX'X hvX')
      · exact (Finset.mem_sdiff.mp hvM).1
    have hInt : X ∩ P = X := Finset.inter_eq_left.mpr hXP
    have hInt' : X' ∩ P' = X' := Finset.inter_eq_left.mpr hX'P'
    unfold Inv8 at ih ⊢; rw [hInt] at ih; rw [hInt']
    by_cases hX'0 : X' = ∅
    · exact Or.inl hX'0
    · rcases ih with h1 | ⟨hA, hE, hancA⟩ | ⟨h3, hnotA, hmod⟩
      · exact Or.inl (Finset.subset_empty.mp (h1 ▸ hX'X))
      · right; left
        have hA' : vA 8 ∉ X' := fun h => hA (hX'X h)
        have hE' : vE 8 ∉ X' := fun h => hE (hX'X h)
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hX'0
        obtain ⟨i, rfl⟩ := d8_mem_of_ne_AE (fun h => hA' (h ▸ hx)) (fun h => hE' (h ▸ hx))
        have hA_in_M : vA 8 ∈ P \ X := Finset.mem_sdiff.mpr ⟨d8_vA_mem_P_of_ancIn hancA, hA⟩
        have hA_in_P' : vA 8 ∈ P' := by
          simp only [P', latProjBlock, Finset.mem_union, Finset.mem_filter]
          refine Or.inr ⟨hA_in_M, vB i, hx, Relation.ReflTransGen.single ⟨hA_in_M, ?_⟩⟩
          exact (d8_dir_iff (vA 8) (vB i)).mpr (Or.inl ⟨rfl, i, rfl⟩)
        have hAi := d8_vA_mem_ancIn_of_vB (P := P') (X := X') (i := i) hA_in_P'
          (Finset.mem_inter.mpr ⟨hx, hX'P' hx⟩)
        exact ⟨hA', hE', by simpa [hInt'] using hAi⟩
      · subst h3
        have hEq : X' = {vE 8} := (Finset.subset_singleton_iff.mp hX'X).resolve_left hX'0
        have hP'eq : P' = P := by
          apply Finset.Subset.antisymm hP'P
          intro v hvP
          by_cases hvE : v = vE 8
          · subst hvE; exact hX'P' (by rw [hEq]; simp)
          · have hvM : v ∈ P \ {vE 8} := Finset.mem_sdiff.mpr ⟨hvP, by simpa using hvE⟩
            have hvA : v ≠ vA 8 := fun h => hnotA (h ▸ hvP)
            obtain ⟨i, rfl⟩ := d8_mem_of_ne_AE hvA hvE
            simp only [P', latProjBlock, Finset.mem_union, Finset.mem_filter]
            refine Or.inr ⟨hvM, vE 8, by rw [hEq]; simp, Relation.ReflTransGen.single ⟨hvM, ?_⟩⟩
            exact (d8_dir_iff (vB i) (vE 8)).mpr (Or.inr ⟨⟨i, rfl⟩, rfl⟩)
        rw [hP'eq]; exact Or.inr (Or.inr ⟨hEq, hnotA, hmod⟩)
  | @r4 X S₁ S₂ hdisj _ h12 h21 _ _ ihT _ =>
    set O₂ := openIdx (diamondGraph 8) X (S₁ ∪ S₂) S₂
    have hO₂sub : O₂ ⊆ S₂ := Finset.inter_subset_left
    have hInt2 : O₂ ∩ S₂ = O₂ := Finset.inter_eq_left.mpr hO₂sub
    unfold Inv8; rw [hInt2]
    by_cases hO₂0 : O₂ = ∅
    · exact Or.inl hO₂0
    · rcases ihT with h1 | ⟨hA, hE, hancA⟩ | ⟨h3, hnotA, hmod⟩
      · exfalso
        obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hO₂0
        have hvS2 : v ∈ S₂ := (Finset.mem_inter.mp hv).1
        rcases Finset.mem_union.mp (Finset.mem_inter.mp hv).2 with hvX | hpa
        · exact Finset.notMem_empty v (h1 ▸ Finset.mem_inter.mpr ⟨hvX, Finset.mem_union_right S₁ hvS2⟩)
        · simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and] at hpa
          rcases hpa with ⟨u, hu, hvu⟩
          have huS1 : u ∈ S₁ := by
            have h1' := Finset.mem_sdiff.mp hu
            exact (Finset.mem_union.mp h1'.1).resolve_right h1'.2
          exact Finset.notMem_empty v (h1 ▸ Finset.mem_inter.mpr
            ⟨h12 u huS1 v hvS2 hvu, Finset.mem_union_right S₁ hvS2⟩)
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
            rcases (d8_dir_iff (vE 8) u).mp hvu with ⟨h0, _⟩ | ⟨⟨i, hi⟩, _⟩
            · exact absurd h0 (by decide)
            · fin_cases i <;> exact absurd hi (by decide)
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hO₂0
        obtain ⟨i, rfl⟩ := d8_mem_of_ne_AE (fun h => hA2 (h ▸ hx)) (fun h => hE2 (h ▸ hx))
        have hA_in_S2 : vA 8 ∈ S₂ := by
          have hA_in : vA 8 ∈ S₁ ∪ S₂ := d8_vA_mem_P_of_ancIn hancA
          rcases Finset.mem_union.mp hA_in with hA1 | hA2'
          · exfalso
            have hdir := (d8_dir_iff (vA 8) (vB i)).mpr (Or.inl ⟨rfl, i, rfl⟩)
            exact hA (Finset.mem_inter.mpr ⟨h21 (vB i) (hO₂sub hx) (vA 8) hA1 hdir, Finset.mem_union_left S₂ hA1⟩)
          · exact hA2'
        have hAi := d8_vA_mem_ancIn_of_vB (P := S₂) (X := O₂) (i := i) hA_in_S2
          (Finset.mem_inter.mpr ⟨hx, hO₂sub hx⟩)
        exact ⟨hA2, hE2, by simpa [hInt2] using hAi⟩
      · have hno_cross : ∀ u ∈ S₁, ∀ w ∈ S₂, ¬ (diamondGraph 8).dir w u := fun u hu w hw hwu => by
          have hwX : w ∈ X ∩ (S₁ ∪ S₂) := Finset.mem_inter.mpr ⟨h12 u hu w hw hwu, Finset.mem_union_right S₁ hw⟩
          rw [h3, Finset.mem_singleton] at hwX; subst hwX
          rcases (d8_dir_iff (vE 8) u).mp hwu with ⟨h0, _⟩ | ⟨⟨i, hi⟩, _⟩
          · exact absurd h0 (by decide)
          · fin_cases i <;> exact absurd hi (by decide)
        have hno_cross' : ∀ u ∈ S₂, ∀ w ∈ S₁, ¬ (diamondGraph 8).dir w u := fun u hu w hw hwu => by
          have hwX : w ∈ X ∩ (S₁ ∪ S₂) := Finset.mem_inter.mpr ⟨h21 u hu w hw hwu, Finset.mem_union_left S₂ hw⟩
          rw [h3, Finset.mem_singleton] at hwX; subst hwX
          rcases (d8_dir_iff (vE 8) u).mp hwu with ⟨h0, _⟩ | ⟨⟨i, hi⟩, _⟩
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
          obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hO₂0
          rw [hO₂_eq] at hv
          have hv' : v ∈ X ∩ (S₁ ∪ S₂) := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, Finset.mem_union_right S₁ (Finset.mem_inter.mp hv).2⟩
          rw [h3, Finset.mem_singleton] at hv'; subst hv'; exact (Finset.mem_inter.mp hv).2
        have hS1_noB : ∀ i : Fin 8, vB i ∉ S₁ := fun i hi =>
          hno_cross' (vE 8) hE_in_S2 (vB i) hi ((d8_dir_iff (vB i) (vE 8)).mpr (Or.inr ⟨⟨i, rfl⟩, rfl⟩))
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
        right; right
        exact ⟨hO₂_vE, fun h => hnotA (Finset.mem_union_right S₁ h), by rw [hBS]; exact hmod⟩
  | @r3 A Mid L X hAM hAL hML _ _ _ _ _ _ ih1 ih2 ih3 =>
    let S3 : Fin 3 → Finset (Fin 10) := ![A, Mid, L]
    have hBP : BlockPartition (diamondGraph 8) S3 := by
      refine ⟨fun i j hij => ?_, fun _ _ _ u => u.elim⟩
      fin_cases i <;> fin_cases j <;>
        simp only [S3] at * <;>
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
    have hih : ∀ J ∈ 𝒥3, Inv8 (openIdx (diamondGraph 8) X (Finset.univ.biUnion S3) (J.biUnion S3)) (J.biUnion S3) := by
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
        ⟨{1}, true, by decide, fun i hi => by
          have : i = 1 := Finset.mem_singleton.mp hi; subst this; rfl, by
          funext i; fin_cases i <;> decide⟩
      have s3 : FlipStep (· ∈ 𝒥3) w2 (fun _ => true) :=
        ⟨{1, 2}, false, by decide, fun i hi => by fin_cases i <;> simp_all [w2], by
          funext i; fin_cases i <;> decide⟩
      exact Relation.ReflTransGen.tail
        (Relation.ReflTransGen.tail (Relation.ReflTransGen.single s1) s2) s3
    have hres := Inv8_of_hg X 𝒥3 hBP hih hpath3
    rwa [hU] at hres
  | @hg ι _ _ S X 𝒥 hBP _ hr ih =>
    exact Inv8_of_hg X 𝒥 hBP ih hr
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
        (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) :=
      fun _ => Finset.inter_eq_left.mpr Finset.sdiff_subset
    have ihK0 := ihK
    unfold Inv8 at ihK ⊢; rw [hIntK] at ihK; rw [hIntT]
    have hPK_disj_FW : Disjoint PK F_W :=
      Finset.disjoint_union_left.mpr ⟨hFA_FW, Finset.disjoint_left.mpr fun v hv hvW => by
        rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
        exact Finset.disjoint_left.mp (hF_FW i) hvi hvW⟩
    have hIA_disj_Iall : Disjoint I_A Iall :=
      Finset.disjoint_right.mpr fun v hv hvA => by
        rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
        exact Finset.disjoint_left.mp (hIA_I i) hvA hvi
    have hIA_sub_M : I_A ⊆ P_T \ X_T := by
      rw [← hI_part]; exact Finset.subset_union_left.trans Finset.subset_union_left
    have hIall_sub_M : Iall ⊆ P_T \ X_T := by
      rw [← hI_part]; exact Finset.subset_union_right.trans Finset.subset_union_left
    have hIW_sub_M : I_W ⊆ P_T \ X_T := by rw [← hI_part]; exact Finset.subset_union_right
    have hX_not_IA : ∀ v ∈ X_T, v ∉ I_A := fun v hv h => (Finset.mem_sdiff.mp (hIA_sub_M h)).2 hv
    have hX_not_SIW : ∀ (S : Finset K) v, v ∈ X_T → v ∉ S.biUnion I ∪ I_W := fun S v hv h => by
      rcases Finset.mem_union.mp h with hSI | hIW
      · rcases Finset.mem_biUnion.mp hSI with ⟨i, _, hvi⟩
        exact (Finset.mem_sdiff.mp (hIall_sub_M (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvi⟩))).2 hv
      · exact (Finset.mem_sdiff.mp (hIW_sub_M hIW)).2 hv
    obtain ⟨S₀, hS₀, _⟩ := multiSplitLFS_has_premise hpath
    have hAnot : vA 8 ∉ X_T := by
      intro hAX
      have hAP : vA 8 ∈ PK ∪ F_W := hF_part.symm ▸ hX_sub hAX
      rcases Finset.mem_union.mp hAP with hAPK | hAFW
      · exact vA8_not_mem_of_Inv8 ihK0 (by rw [hIntK]; exact Finset.mem_sdiff.mpr ⟨hAPK, hX_not_IA _ hAX⟩)
      · exact vA8_not_mem_of_Inv8 (ihX S₀ hS₀) (by
          rw [hIntX]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hAFW, hX_not_SIW S₀ _ hAX⟩)
    by_cases hX0 : X_T = ∅
    · exact Or.inl hX0
    · by_cases hE : vE 8 ∈ X_T
      · have hEP : vE 8 ∈ PK ∪ F_W := hF_part.symm ▸ hX_sub hE
        rcases Finset.mem_union.mp hEP with hEPK | hEFW
        · -- Subcase 4.1: `vE 8 ∈ PK`
          have hE_K : vE 8 ∈ PK \ I_A := Finset.mem_sdiff.mpr ⟨hEPK, hX_not_IA _ hE⟩
          rcases ihK with h1 | ⟨_, hEno, _⟩ | ⟨h3K, hnotAPK, hmodK⟩
          · rw [h1] at hE_K; exact False.elim (Finset.notMem_empty _ hE_K)
          · exact False.elim (hEno hE_K)
          · have hNotAP : vA 8 ∉ P_T := by
              intro hAP
              have hAFW : vA 8 ∈ F_W := (Finset.mem_union.mp (hF_part.symm ▸ hAP)).resolve_left hnotAPK
              obtain ⟨b₀, hb₀PK⟩ := d8_Bset8_nonempty_of_mod hmodK
              have hAM : vA 8 ∈ P_T \ X_T := Finset.mem_sdiff.mpr ⟨hAP, hAnot⟩
              rcases Finset.mem_union.mp hb₀PK with hbFA | hbFall
              · have hAIA : vA 8 ∈ I_A := hdep_FA (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
                  simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨vB b₀, hbFA, (d8_dir_iff (vA 8) (vB b₀)).mpr (Or.inl ⟨rfl, b₀, rfl⟩)⟩), hAM⟩)
                exact hnotAPK (hIA_sub_PK hAIA)
              · rcases Finset.mem_biUnion.mp hbFall with ⟨i₀, _, hbFi⟩
                have hADi : vA 8 ∈ D_anc i₀ ∪ I i₀ := hdep_Fi i₀ (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
                  simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨vB b₀, hbFi, (d8_dir_iff (vA 8) (vB b₀)).mpr (Or.inl ⟨rfl, b₀, rfl⟩)⟩), hAM⟩)
                have hAIi : vA 8 ∈ I i₀ := (Finset.mem_union.mp hADi).resolve_left fun hD => hnotAPK (hIA_sub_PK (hD_sub i₀ hD))
                have hall : ∀ S ∈ ℱ, i₀ ∈ S := fun S hS => by
                  by_contra hiNotS
                  have hnotSIW : vA 8 ∉ S.biUnion I ∪ I_W := by
                    simp only [Finset.mem_union, Finset.mem_biUnion, not_or]
                    refine ⟨?_, Finset.disjoint_left.mp (hI_IW i₀) hAIi⟩
                    rintro ⟨j, hjS, hAj⟩
                    exact Finset.disjoint_left.mp (hI_I i₀ j (fun h => hiNotS (h ▸ hjS))) hAIi hAj
                  exact vA8_not_mem_of_Inv8 (ihX S hS) (by
                    rw [hIntX]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hAFW, hnotSIW⟩)
                exact not_all_mem_of_multiSplitLFSPath hpath i₀ hall
            have hX_eq : X_T = {vE 8} := by
              ext v; simp only [Finset.mem_singleton]
              constructor
              · intro hv
                by_contra hvE
                have hvA : v ≠ vA 8 := fun h => hNotAP (h ▸ hX_sub hv)
                obtain ⟨b, rfl⟩ := d8_mem_of_ne_AE hvA hvE
                rcases Finset.mem_union.mp (hF_part.symm ▸ hX_sub hv) with hbPK | hbFW
                · have hmem : vB b ∈ PK \ I_A := Finset.mem_sdiff.mpr ⟨hbPK, hX_not_IA _ hv⟩
                  rw [h3K, Finset.mem_singleton] at hmem
                  fin_cases b <;> exact absurd hmem (by decide)
                · have hih := ihX S₀ hS₀; unfold Inv8 at hih; rw [hIntX] at hih
                  have hmem : vB b ∈ (S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W) :=
                    Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hbFW, hX_not_SIW S₀ _ hv⟩
                  rcases hih with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
                  · rw [h1] at hmem; exact Finset.notMem_empty _ hmem
                  · exact hNotAP (hF_part ▸ by
                      rcases Finset.mem_union.mp (d8_vA_mem_P_of_ancIn hanc) with hSF | hFW
                      · exact Finset.mem_union_left F_W (Finset.mem_union_right F_A
                          (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S₀) hSF))
                      · exact Finset.mem_union_right _ hFW)
                  · rw [h3, Finset.mem_singleton] at hmem
                    fin_cases b <;> exact absurd hmem (by decide)
              · rintro rfl; exact hE
            have hBFW_empty : ∀ b : Fin 8, vB b ∉ F_W := by
              intro b hbFW
              have hbP : vB b ∈ P_T := hF_part ▸ Finset.mem_union_right _ hbFW
              have hbM : vB b ∈ P_T \ X_T := Finset.mem_sdiff.mpr ⟨hbP, by
                rw [hX_eq, Finset.mem_singleton]; fin_cases b <;> decide⟩
              rcases Finset.mem_union.mp hEPK with hEFA | hEFall
              · have hbIA : vB b ∈ I_A := hdep_FA (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
                  simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨vE 8, hEFA, (d8_dir_iff (vB b) (vE 8)).mpr (Or.inr ⟨⟨b, rfl⟩, rfl⟩)⟩), hbM⟩)
                exact Finset.disjoint_left.mp hPK_disj_FW (hIA_sub_PK hbIA) hbFW
              · rcases Finset.mem_biUnion.mp hEFall with ⟨i₀, _, hEFi⟩
                have hbDi : vB b ∈ D_anc i₀ ∪ I i₀ := hdep_Fi i₀ (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
                  simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨vE 8, hEFi, (d8_dir_iff (vB b) (vE 8)).mpr (Or.inr ⟨⟨b, rfl⟩, rfl⟩)⟩), hbM⟩)
                have hbIi : vB b ∈ I i₀ := (Finset.mem_union.mp hbDi).resolve_left fun hD =>
                  Finset.disjoint_left.mp hPK_disj_FW (hIA_sub_PK (hD_sub i₀ hD)) hbFW
                have hall : ∀ S ∈ ℱ, i₀ ∈ S := fun S hS => by
                  by_contra hiNotS
                  have hnotSIW : vB b ∉ S.biUnion I ∪ I_W := by
                    simp only [Finset.mem_union, Finset.mem_biUnion, not_or]
                    refine ⟨?_, Finset.disjoint_left.mp (hI_IW i₀) hbIi⟩
                    rintro ⟨j, hjS, hbj⟩
                    exact Finset.disjoint_left.mp (hI_I i₀ j (fun h => hiNotS (h ▸ hjS))) hbIi hbj
                  have hih := ihX S hS; unfold Inv8 at hih; rw [hIntX] at hih
                  have hmem : vB b ∈ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) :=
                    Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hbFW, hnotSIW⟩
                  rcases hih with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
                  · rw [h1] at hmem; exact Finset.notMem_empty _ hmem
                  · exact hNotAP (hF_part ▸ by
                      rcases Finset.mem_union.mp (d8_vA_mem_P_of_ancIn hanc) with hSF | hFW
                      · exact Finset.mem_union_left F_W (Finset.mem_union_right F_A
                          (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S) hSF))
                      · exact Finset.mem_union_right _ hFW)
                  · rw [h3, Finset.mem_singleton] at hmem; fin_cases b <;> exact absurd hmem (by decide)
                exact not_all_mem_of_multiSplitLFSPath hpath i₀ hall
            have hBP_eq : Bset8 P_T = Bset8 PK := by
              ext b; simp only [Bset8, Finset.mem_filter, Finset.mem_univ, true_and, ← hF_part, Finset.mem_union]
              exact ⟨fun h => h.resolve_right (hBFW_empty b), Or.inl⟩
            right; right; exact ⟨hX_eq, hNotAP, by rw [hBP_eq]; exact hmodK⟩
        · -- Subcase 4.2: `vE 8 ∈ F_W` (the main diamond / MultiSplitLFS case!)
          have hS_cl3 : ∀ S ∈ ℱ,
              (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) = {vE 8} ∧
              vA 8 ∉ S.biUnion F ∪ F_W ∧
              ((Bset8 (S.biUnion F ∪ F_W)).card % 3 = 1 ∨ Bset8 (S.biUnion F ∪ F_W) = Finset.univ) := by
            intro S hS
            have hih := ihX S hS; unfold Inv8 at hih; rw [hIntX] at hih
            have hES : vE 8 ∈ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hEFW, hX_not_SIW S _ hE⟩
            rcases hih with h1 | ⟨_, hEno, _⟩ | h3
            · rw [h1] at hES; exact False.elim (Finset.notMem_empty _ hES)
            · exact False.elim (hEno hES)
            · exact h3
          have hNotAFW : vA 8 ∉ F_W := fun h => (hS_cl3 S₀ hS₀).2.1 (Finset.mem_union_right _ h)
          -- Prove `vA 8 ∉ P_T` via the exact `val3 ≠ 2` invariant!
          have hNotAP : vA 8 ∉ P_T := by
            intro hAP
            have hAPK : vA 8 ∈ PK := (Finset.mem_union.mp (hF_part.symm ▸ hAP)).resolve_right hNotAFW
            have hAIA : vA 8 ∈ I_A := by
              by_contra hnotIA
              exact vA8_not_mem_of_Inv8 ihK0 (by rw [hIntK]; exact Finset.mem_sdiff.mpr ⟨hAPK, hnotIA⟩)
            have hAM : vA 8 ∈ P_T \ X_T := hIA_sub_M hAIA
            -- `vA 8 ∈ I_A` forces `Bset8 F_W = ∅`!
            have hBFW_empty : ∀ b : Fin 8, vB b ∉ F_W := fun b hbFW => by
              have hmem : vA 8 ∈ Iall ∪ I_W := hdep_FW (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
                simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨vB b, hbFW, (d8_dir_iff (vA 8) (vB b)).mpr (Or.inl ⟨rfl, b, rfl⟩)⟩), hAM⟩)
              rcases Finset.mem_union.mp hmem with hIall | hIW
              · exact Finset.disjoint_left.mp hIA_disj_Iall hAIA hIall
              · exact Finset.disjoint_left.mp hIA_IW hAIA hIW
            have hBS_eq : ∀ S : Finset K, Bset8 (S.biUnion F ∪ F_W) = S.biUnion (fun i => Bset8 (F i)) := by
              intro S; ext b
              simp only [Bset8, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_biUnion]
              exact ⟨fun h => h.resolve_right (hBFW_empty b), Or.inl⟩
            -- Every `i : K` with `Bset8 (F i)` nonempty has `vA 8 ∈ D_anc i`!
            have hA_in_D : ∀ i : K, (Bset8 (F i)).Nonempty → vA 8 ∈ D_anc i := by
              rintro i ⟨b, hb⟩
              have hbFi : vB b ∈ F i := (Finset.mem_filter.mp hb).2
              have hmem : vA 8 ∈ D_anc i ∪ I i := hdep_Fi i (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
                simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨vB b, hbFi, (d8_dir_iff (vA 8) (vB b)).mpr (Or.inl ⟨rfl, b, rfl⟩)⟩), hAM⟩)
              exact (Finset.mem_union.mp hmem).resolve_right (Finset.disjoint_left.mp (hIA_I i) hAIA)
            -- Define `B_true(st)` and `val3(st) := ((B_true st).card + if st.2 then 2 else 0) % 3`!
            let B_true : ((K → Bool) × Bool) → Finset (Fin 8) := fun st =>
              (Finset.univ.filter (fun i => st.1 i = true)).biUnion (fun i => Bset8 (F i))
            let val3 : ((K → Bool) × Bool) → ℕ := fun st =>
              ((B_true st).card + if st.2 then 2 else 0) % 3
            have hB_disj : ∀ i j : K, i ≠ j → Disjoint (Bset8 (F i)) (Bset8 (F j)) := fun i j hij =>
              Finset.disjoint_left.mpr fun b hbi hbj =>
                Finset.disjoint_left.mp (hF_F i j hij) (Finset.mem_filter.mp hbi).2 (Finset.mem_filter.mp hbj).2
            -- Key step lemma: under `FullSwapStep ℱ`, `val3 st₁ = 2 ↔ val3 st₂ = 2`!
            have hval3_step : ∀ {st₁ st₂}, FullSwapStep ℱ st₁ st₂ →
                (val3 st₁ = 2 ↔ val3 st₂ = 2) ∧
                ((∀ S ∈ ℱ, S.biUnion (fun i => Bset8 (F i)) ≠ Finset.univ) → val3 st₁ = val3 st₂) := by
              rintro st₁ st₂ ⟨S, hS, hmatch, hw2, hs2⟩
              set BS := S.biUnion (fun i => Bset8 (F i))
              have hmodS : BS.card % 3 = 1 ∨ BS = Finset.univ := by
                simpa [BS, hBS_eq S] using (hS_cl3 S hS).2.2
              have hcase_mod1 : BS.card % 3 = 1 → val3 st₁ = val3 st₂ := by
                intro hcard1
                cases hst2 : st₁.2
                · have hset : B_true st₂ = B_true st₁ ∪ BS := by
                    ext b; simp only [B_true, BS, Finset.mem_biUnion, Finset.mem_filter,
                      Finset.mem_univ, true_and, Finset.mem_union]
                    constructor
                    · rintro ⟨i, hi2, hbi⟩
                      rw [hs2] at hi2
                      by_cases hiS : i ∈ S
                      · exact Or.inr ⟨i, hiS, hbi⟩
                      · simp only [hiS, ↓reduceIte] at hi2; exact Or.inl ⟨i, hi2, hbi⟩
                    · rintro (⟨i, hi1, hbi⟩ | ⟨i, hiS, hbi⟩)
                      · refine ⟨i, ?_, hbi⟩; rw [hs2]
                        by_cases hiS : i ∈ S
                        · simp [hiS, hst2]
                        · simp [hiS, hi1]
                      · exact ⟨i, by rw [hs2]; simp [hiS, hst2], hbi⟩
                  have hdj : Disjoint (B_true st₁) BS := Finset.disjoint_left.mpr fun b hb1 hbS => by
                    rcases Finset.mem_biUnion.mp hb1 with ⟨i, hi1, hbi⟩
                    rcases Finset.mem_biUnion.mp hbS with ⟨j, hjS, hbj⟩
                    have hij : i = j := by
                      by_contra hne; exact Finset.disjoint_left.mp (hB_disj i j hne) hbi hbj
                    subst hij
                    have h1 : st₁.1 i = true := (Finset.mem_filter.mp hi1).2
                    have h2 : st₁.1 i = false := (hmatch i hjS).trans hst2
                    exact Bool.false_ne_true (h2.symm.trans h1)
                  dsimp only [val3]; rw [hset, Finset.card_union_of_disjoint hdj, hw2, hst2]
                  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
                  omega
                · have hsub : BS ⊆ B_true st₁ := fun b hbS => by
                    rcases Finset.mem_biUnion.mp hbS with ⟨i, hiS, hbi⟩
                    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
                      (hmatch i hiS).trans hst2⟩, hbi⟩
                  have hset : B_true st₂ = B_true st₁ \ BS := by
                    ext b; simp only [B_true, BS, Finset.mem_biUnion, Finset.mem_filter,
                      Finset.mem_univ, true_and, Finset.mem_sdiff]
                    constructor
                    · rintro ⟨i, hi2, hbi⟩
                      rw [hs2] at hi2
                      by_cases hiS : i ∈ S
                      · simp [hiS, hst2] at hi2
                      · simp only [hiS, ↓reduceIte] at hi2
                        refine ⟨⟨i, hi2, hbi⟩, ?_⟩
                        rintro ⟨j, hjS, hbj⟩
                        have hij : i = j := by
                          by_contra hne; exact Finset.disjoint_left.mp (hB_disj i j hne) hbi hbj
                        exact hiS (hij ▸ hjS)
                    · rintro ⟨⟨i, hi1, hbi⟩, hnotS⟩
                      have hiNotS : i ∉ S := fun hiS => hnotS ⟨i, hiS, hbi⟩
                      exact ⟨i, by rw [hs2]; simp [hiNotS, hi1], hbi⟩
                  have hle := Finset.card_le_card hsub
                  dsimp only [val3]; rw [hset, Finset.card_sdiff_of_subset hsub, hw2, hst2]
                  simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
                  omega
              rcases hmodS with hcard1 | hBSuniv
              · have heq := hcase_mod1 hcard1
                exact ⟨by rw [heq], fun _ => heq⟩
              · refine ⟨?_, fun hno => absurd hBSuniv (hno S hS)⟩
                cases hst2 : st₁.2
                · have hB1 : B_true st₁ = ∅ := by
                    ext b; simp only [B_true, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
                      true_and, Finset.notMem_empty, iff_false]
                    rintro ⟨i, hi1, hbi⟩
                    have hbS : b ∈ BS := by rw [hBSuniv]; exact Finset.mem_univ b
                    rcases Finset.mem_biUnion.mp hbS with ⟨j, hjS, hbj⟩
                    have hij : i = j := by
                      by_contra hne; exact Finset.disjoint_left.mp (hB_disj i j hne) hbi hbj
                    subst hij
                    exact Bool.false_ne_true (((hmatch i hjS).trans hst2).symm.trans hi1)
                  have hB2 : B_true st₂ = Finset.univ := by
                    apply Finset.eq_univ_iff_forall.mpr; intro b
                    have hbS : b ∈ BS := by rw [hBSuniv]; exact Finset.mem_univ b
                    rcases Finset.mem_biUnion.mp hbS with ⟨i, hiS, hbi⟩
                    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
                      by rw [hs2]; simp [hiS, hst2]⟩, hbi⟩
                  have hv1 : val3 st₁ = 0 := by dsimp only [val3]; rw [hB1, hst2]; decide
                  have hv2 : val3 st₂ = 1 := by dsimp only [val3]; rw [hB2, hw2, hst2]; decide
                  rw [hv1, hv2]; decide
                · have hB1 : B_true st₁ = Finset.univ := by
                    apply Finset.eq_univ_iff_forall.mpr; intro b
                    have hbS : b ∈ BS := by rw [hBSuniv]; exact Finset.mem_univ b
                    rcases Finset.mem_biUnion.mp hbS with ⟨i, hiS, hbi⟩
                    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
                      (hmatch i hiS).trans hst2⟩, hbi⟩
                  have hB2 : B_true st₂ = ∅ := by
                    ext b; simp only [B_true, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
                      true_and, Finset.notMem_empty, iff_false]
                    rintro ⟨i, hi2, hbi⟩
                    have hbS : b ∈ BS := by rw [hBSuniv]; exact Finset.mem_univ b
                    rcases Finset.mem_biUnion.mp hbS with ⟨j, hjS, hbj⟩
                    have hij : i = j := by
                      by_contra hne; exact Finset.disjoint_left.mp (hB_disj i j hne) hbi hbj
                    subst hij
                    rw [hs2] at hi2; simp [hjS, hst2] at hi2
                  have hv1 : val3 st₁ = 1 := by dsimp only [val3]; rw [hB1, hst2]; decide
                  have hv2 : val3 st₂ = 0 := by dsimp only [val3]; rw [hB2, hw2, hst2]; decide
                  rw [hv1, hv2]; decide
            have hval3_ne2_gen : ∀ {st₁ st₂}, Relation.ReflTransGen (FullSwapStep ℱ) st₁ st₂ →
                (val3 st₁ = 2 ↔ val3 st₂ = 2) := by
              intro st₁ st₂ hp
              induction hp with
              | refl => rfl
              | tail _ hst ih' => exact ih'.trans (hval3_step hst).1
            rcases hpath with ⟨w₀, Ps, hw₀, _, _, hPsJ, hFull, hMS⟩
            have hFull_ne2 : val3 (fun i => decide (i ∈ Ps.biUnion id), w₀) ≠ 2 := by
              have h0 : val3 (fun _ => false, false) = 0 := by
                have hBe : B_true (fun _ => false, false) = ∅ := by ext b; simp [B_true]
                simp [val3, hBe]
              intro h2
              have := (hval3_ne2_gen hFull).mpr h2
              rw [h0] at this; exact absurd this (by decide)
            set BJ := J.biUnion (fun i => Bset8 (F i))
            set BPs := (Ps.biUnion id).biUnion (fun i => Bset8 (F i))
            have hB_dec : ∀ (T : Finset K) (w : Bool),
                B_true (fun i => decide (i ∈ T), w) = T.biUnion (fun i => Bset8 (F i)) := by
              intro T w; ext b; simp [B_true]
            by_cases hBJ0 : BJ = ∅
            · have hB_eq : B_true (fun i => decide (i ∈ Ps.biUnion id ∪ J), w₀) =
                  B_true (fun i => decide (i ∈ Ps.biUnion id), w₀) := by
                rw [hB_dec, hB_dec, Finset.union_biUnion, show J.biUnion (fun i => Bset8 (F i)) = ∅ from hBJ0, Finset.union_empty]
              have hstart_ne2 : val3 (fun i => decide (i ∈ Ps.biUnion id ∪ J), w₀) ≠ 2 := by
                simpa only [val3, hB_eq] using hFull_ne2
              have hend_ne2 : val3 (fun i => decide (i ∈ J), true) ≠ 2 :=
                fun h2 => hstart_ne2 ((hval3_ne2_gen (fullPath_of_multiSplitPath hMS)).mpr h2)
              have hend_eq2 : val3 (fun i => decide (i ∈ J), true) = 2 := by
                dsimp only [val3]; rw [hB_dec, show J.biUnion (fun i => Bset8 (F i)) = ∅ from hBJ0]
                simp
              exact hend_ne2 hend_eq2
            · by_cases hBJuniv : BJ = Finset.univ
              · have hBPs0 : BPs = ∅ := by
                  ext b; simp only [BPs, Finset.mem_biUnion, Finset.notMem_empty, iff_false]
                  rintro ⟨i, hiPs, hbi⟩
                  have hbJ : b ∈ BJ := by rw [hBJuniv]; exact Finset.mem_univ b
                  rcases Finset.mem_biUnion.mp hbJ with ⟨j, hjJ, hbj⟩
                  have hij : i = j := by
                    by_contra hne; exact Finset.disjoint_left.mp (hB_disj i j hne) hbi hbj
                  subst hij
                  rcases hiPs with ⟨S, hSPs, hiS⟩
                  exact Finset.disjoint_left.mp (hPsJ S hSPs) hiS hjJ
                cases w₀
                · have hstart_eq2 : val3 (fun i => decide (i ∈ Ps.biUnion id ∪ J), false) = 2 := by
                    have hBu : B_true (fun i => decide (i ∈ Ps.biUnion id ∪ J), false) = Finset.univ := by
                      rw [hB_dec, Finset.union_biUnion, show J.biUnion (fun i => Bset8 (F i)) = Finset.univ from hBJuniv, Finset.union_eq_right.mpr (Finset.subset_univ _)]
                    dsimp only [val3]; rw [hBu]; simp
                  have hend_eq2 : val3 (fun i => decide (i ∈ J), true) = 2 :=
                    (hval3_ne2_gen (fullPath_of_multiSplitPath hMS)).mp hstart_eq2
                  have hend_eq1 : val3 (fun i => decide (i ∈ J), true) = 1 := by
                    dsimp only [val3]; rw [hB_dec, show J.biUnion (fun i => Bset8 (F i)) = Finset.univ from hBJuniv]; simp
                  rw [hend_eq1] at hend_eq2; exact absurd hend_eq2 (by decide)
                · have hPs_eq2 : val3 (fun i => decide (i ∈ Ps.biUnion id), true) = 2 := by
                    dsimp only [val3]; rw [hB_dec, show (Ps.biUnion id).biUnion (fun i => Bset8 (F i)) = ∅ from hBPs0]; simp
                  exact hFull_ne2 hPs_eq2
              · -- Strict partial `∅ ⊊ BJ ⊊ univ`: NO `MultiSplitSwapStep` can use a `BS = univ` set!
                have hMS_const : ∀ {st₁ st₂}, Relation.ReflTransGen (MultiSplitSwapStep D_anc J ℱ) st₁ st₂ →
                    val3 st₁ = val3 st₂ := by
                  intro st₁ st₂ hp
                  induction hp with
                  | refl => rfl
                  | @tail b c _ hst ih' =>
                    rcases hst with ⟨S, hS, hcompat, hmatch, hw2, hs2⟩
                    have hnotUniv : S.biUnion (fun i => Bset8 (F i)) ≠ Finset.univ := by
                      intro hSu
                      obtain ⟨b1, hb1⟩ := Finset.nonempty_iff_ne_empty.mpr hBJ0
                      rcases Finset.mem_biUnion.mp hb1 with ⟨i1, hi1J, hbi1⟩
                      have hb1S : b1 ∈ S.biUnion (fun i => Bset8 (F i)) := by rw [hSu]; exact Finset.mem_univ b1
                      rcases Finset.mem_biUnion.mp hb1S with ⟨i1', hi1'S, hbi1'⟩
                      have heq1 : i1 = i1' := by
                        by_contra hne; exact Finset.disjoint_left.mp (hB_disj i1 i1' hne) hbi1 hbi1'
                      subst heq1
                      have hne2 : (Finset.univ \ BJ).Nonempty := by
                        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
                        apply hBJuniv; ext b; simp only [Finset.mem_univ, iff_true]
                        by_contra hnb
                        exact Finset.notMem_empty b (he ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hnb⟩)
                      obtain ⟨b2, hb2⟩ := hne2
                      have hb2NotJ : b2 ∉ BJ := (Finset.mem_sdiff.mp hb2).2
                      have hb2S : b2 ∈ S.biUnion (fun i => Bset8 (F i)) := by rw [hSu]; exact Finset.mem_univ b2
                      rcases Finset.mem_biUnion.mp hb2S with ⟨i2, hi2S, hbi2⟩
                      have hi2NotJ : i2 ∉ J := fun h => hb2NotJ (Finset.mem_biUnion.mpr ⟨i2, h, hbi2⟩)
                      have hA1 : vA 8 ∈ (S ∩ J).biUnion D_anc :=
                        Finset.mem_biUnion.mpr ⟨i1, Finset.mem_inter.mpr ⟨hi1'S, hi1J⟩, hA_in_D i1 ⟨b1, hbi1⟩⟩
                      have hA2 : vA 8 ∈ (S \ J).biUnion D_anc :=
                        Finset.mem_biUnion.mpr ⟨i2, Finset.mem_sdiff.mpr ⟨hi2S, hi2NotJ⟩, hA_in_D i2 ⟨b2, hbi2⟩⟩
                      exact Finset.disjoint_left.mp hcompat hA1 hA2
                    -- Since `BS ≠ univ`, `BS.card % 3 = 1`, so `val3 b = val3 c`!
                    have hS_or : (S.biUnion (fun i => Bset8 (F i))).card % 3 = 1 ∨
                        S.biUnion (fun i => Bset8 (F i)) = Finset.univ := by
                      simpa [hBS_eq S] using (hS_cl3 S hS).2.2
                    have hmod1 : (S.biUnion (fun i => Bset8 (F i))).card % 3 = 1 :=
                      hS_or.resolve_right hnotUniv
                    have hstep : val3 b = val3 c := by
                      cases hst2 : b.2
                      · have hset : B_true c = B_true b ∪ S.biUnion (fun i => Bset8 (F i)) := by
                          ext x; simp only [B_true, Finset.mem_biUnion, Finset.mem_filter,
                            Finset.mem_univ, true_and, Finset.mem_union]
                          constructor
                          · rintro ⟨i, hi2, hbi⟩; rw [hs2] at hi2
                            by_cases hiS : i ∈ S
                            · exact Or.inr ⟨i, hiS, hbi⟩
                            · simp only [hiS, ↓reduceIte] at hi2; exact Or.inl ⟨i, hi2, hbi⟩
                          · rintro (⟨i, hi1, hbi⟩ | ⟨i, hiS, hbi⟩)
                            · refine ⟨i, ?_, hbi⟩; rw [hs2]
                              by_cases hiS : i ∈ S <;> simp [hiS, hst2, hi1]
                            · exact ⟨i, by rw [hs2]; simp [hiS, hst2], hbi⟩
                        have hdj : Disjoint (B_true b) (S.biUnion (fun i => Bset8 (F i))) :=
                          Finset.disjoint_left.mpr fun x hx1 hxS => by
                            rcases Finset.mem_biUnion.mp hx1 with ⟨i, hi1, hbi⟩
                            rcases Finset.mem_biUnion.mp hxS with ⟨j, hjS, hbj⟩
                            have hij : i = j := by
                              by_contra hne; exact Finset.disjoint_left.mp (hB_disj i j hne) hbi hbj
                            subst hij
                            exact Bool.false_ne_true (((hmatch i hjS).trans hst2).symm.trans (Finset.mem_filter.mp hi1).2)
                        dsimp only [val3]; rw [hset, Finset.card_union_of_disjoint hdj, hw2, hst2]
                        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]; omega
                      · have hsub : S.biUnion (fun i => Bset8 (F i)) ⊆ B_true b := fun x hxS => by
                          rcases Finset.mem_biUnion.mp hxS with ⟨i, hiS, hbi⟩
                          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
                            (hmatch i hiS).trans hst2⟩, hbi⟩
                        have hset : B_true c = B_true b \ S.biUnion (fun i => Bset8 (F i)) := by
                          ext x; simp only [B_true, Finset.mem_biUnion, Finset.mem_filter,
                            Finset.mem_univ, true_and, Finset.mem_sdiff]
                          constructor
                          · rintro ⟨i, hi2, hbi⟩; rw [hs2] at hi2
                            by_cases hiS : i ∈ S
                            · simp [hiS, hst2] at hi2
                            · simp only [hiS, ↓reduceIte] at hi2
                              refine ⟨⟨i, hi2, hbi⟩, ?_⟩
                              rintro ⟨j, hjS, hbj⟩
                              have hij : i = j := by
                                by_contra hne; exact Finset.disjoint_left.mp (hB_disj i j hne) hbi hbj
                              exact hiS (hij ▸ hjS)
                          · rintro ⟨⟨i, hi1, hbi⟩, hnotS⟩
                            have hiNotS : i ∉ S := fun hiS => hnotS ⟨i, hiS, hbi⟩
                            exact ⟨i, by rw [hs2]; simp [hiNotS, hi1], hbi⟩
                        have hle := Finset.card_le_card hsub
                        dsimp only [val3]; rw [hset, Finset.card_sdiff_of_subset hsub, hw2, hst2]
                        simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]; omega
                    exact ih'.trans hstep
                have hms_eq := hMS_const hMS
                have hdj_Ps_J : Disjoint BPs BJ := Finset.disjoint_left.mpr fun b hb1 hb2 => by
                  rcases Finset.mem_biUnion.mp hb1 with ⟨i, hiPs, hbi⟩
                  rcases Finset.mem_biUnion.mp hb2 with ⟨j, hjJ, hbj⟩
                  have hij : i = j := by
                    by_contra hne; exact Finset.disjoint_left.mp (hB_disj i j hne) hbi hbj
                  subst hij
                  rcases Finset.mem_biUnion.mp hiPs with ⟨S, hSPs, hiS⟩
                  exact Finset.disjoint_left.mp (hPsJ S hSPs) hiS hjJ
                have hcard_u : (B_true (fun i => decide (i ∈ Ps.biUnion id ∪ J), w₀)).card =
                    BPs.card + BJ.card := by
                  rw [hB_dec, Finset.union_biUnion]; exact Finset.card_union_of_disjoint hdj_Ps_J
                have hval_Ps : val3 (fun i => decide (i ∈ Ps.biUnion id), w₀) = 2 := by
                  dsimp only [val3] at hms_eq ⊢
                  rw [hcard_u, hB_dec J true] at hms_eq
                  rw [hB_dec (Ps.biUnion id) w₀]
                  simp only [↓reduceIte] at hms_eq
                  change (BPs.card + if w₀ then 2 else 0) % 3 = 2
                  change (BPs.card + BJ.card + if w₀ then 2 else 0) % 3 = (BJ.card + 2) % 3 at hms_eq
                  omega
                exact hFull_ne2 hval_Ps
          -- Now `vA 8 ∉ P_T` and `vE 8 ∈ F_W`! Show `X_T = {vE 8}` and `Bset8 PK = ∅`!
          have hX_eq : X_T = {vE 8} := by
            ext v; simp only [Finset.mem_singleton]
            constructor
            · intro hv
              by_contra hvE
              have hvA : v ≠ vA 8 := fun h => hNotAP (h ▸ hX_sub hv)
              obtain ⟨b, rfl⟩ := d8_mem_of_ne_AE hvA hvE
              rcases Finset.mem_union.mp (hF_part.symm ▸ hX_sub hv) with hbPK | hbFW
              · have hmem : vB b ∈ PK \ I_A := Finset.mem_sdiff.mpr ⟨hbPK, hX_not_IA _ hv⟩
                rcases ihK with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
                · rw [h1] at hmem; exact Finset.notMem_empty _ hmem
                · exact hNotAP (hF_part ▸ Finset.mem_union_left F_W (d8_vA_mem_P_of_ancIn hanc))
                · rw [h3, Finset.mem_singleton] at hmem; fin_cases b <;> exact absurd hmem (by decide)
              · have hmem : vB b ∈ (S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W) :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hbFW, hX_not_SIW S₀ _ hv⟩
                rw [(hS_cl3 S₀ hS₀).1, Finset.mem_singleton] at hmem
                fin_cases b <;> exact absurd hmem (by decide)
            · rintro rfl; exact hE
          have hBPK_empty : ∀ b : Fin 8, vB b ∉ PK := by
            intro b hbPK
            have hEnotPK : vE 8 ∉ PK := Finset.disjoint_right.mp hPK_disj_FW hEFW
            have hPK_sub_IA : PK \ I_A = ∅ := by
              rcases ihK with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
              · exact h1
              · exact False.elim (hNotAP (hF_part ▸ Finset.mem_union_left F_W (d8_vA_mem_P_of_ancIn hanc)))
              · exfalso
                have : vE 8 ∈ PK \ I_A := by rw [h3]; simp
                exact hEnotPK (Finset.mem_sdiff.mp this).1
            have hbIA : vB b ∈ I_A := by
              by_contra hnotIA
              exact Finset.notMem_empty (vB b) (hPK_sub_IA ▸ Finset.mem_sdiff.mpr ⟨hbPK, hnotIA⟩)
            have hmem : vB b ∈ Iall ∪ I_W := hdep_FW (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
              simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨vE 8, hEFW, (d8_dir_iff (vB b) (vE 8)).mpr (Or.inr ⟨⟨b, rfl⟩, rfl⟩)⟩), hIA_sub_M hbIA⟩)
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
      · -- `vA 8 ∉ X_T`, `vE 8 ∉ X_T`, `X_T ≠ ∅`
        right; left; refine ⟨hAnot, hE, ?_⟩
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hX0
        obtain ⟨b, rfl⟩ := d8_mem_of_ne_AE (fun h => hAnot (h ▸ hx)) (fun h => hE (h ▸ hx))
        have hAP : vA 8 ∈ P_T := by
          rcases Finset.mem_union.mp (hF_part.symm ▸ hX_sub hx) with hbPK | hbFW
          · have hmem : vB b ∈ PK \ I_A := Finset.mem_sdiff.mpr ⟨hbPK, hX_not_IA _ hx⟩
            rcases ihK with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
            · rw [h1] at hmem; exact False.elim (Finset.notMem_empty _ hmem)
            · exact hF_part ▸ Finset.mem_union_left F_W (d8_vA_mem_P_of_ancIn hanc)
            · rw [h3, Finset.mem_singleton] at hmem; fin_cases b <;> exact absurd hmem (by decide)
          · have hih := ihX S₀ hS₀; unfold Inv8 at hih; rw [hIntX] at hih
            have hmem : vB b ∈ (S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W) :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hbFW, hX_not_SIW S₀ _ hx⟩
            rcases hih with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
            · rw [h1] at hmem; exact False.elim (Finset.notMem_empty _ hmem)
            · exact hF_part ▸ by
                rcases Finset.mem_union.mp (d8_vA_mem_P_of_ancIn hanc) with hSF | hFW
                · exact Finset.mem_union_left F_W (Finset.mem_union_right F_A
                    (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S₀) hSF))
                · exact Finset.mem_union_right _ hFW
            · rw [h3, Finset.mem_singleton] at hmem; fin_cases b <;> exact absurd hmem (by decide)
        simpa [hIntT] using d8_vA_mem_ancIn_of_vB hAP (Finset.mem_inter.mpr ⟨hx, hX_sub hx⟩)
  | @tnCyclicTNGenInv L hL X_T P_T F I 𝒜 hX_sub hFp hFdisj _ hIp hIdisj hIsub hDep h𝒜_bounds _ hDeriv ihA =>
    have hIntT : X_T ∩ P_T = X_T := Finset.inter_eq_left.mpr hX_sub
    unfold Inv8; rw [hIntT]
    have hIntA : ∀ a : Fin (L + 1) × ℕ,
        (cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2) ∩ cyclicArcF F a.1 a.2 =
        cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2 :=
      fun _ => Finset.inter_eq_left.mpr Finset.sdiff_subset
    have hArcF_eq : ∀ a : Fin (L + 1) × ℕ, cyclicArcF F a.1 a.2 = (arcIndices L a.1 a.2).biUnion F :=
      fun _ => rfl
    have hArcF_sub : ∀ a : Fin (L + 1) × ℕ, cyclicArcF F a.1 a.2 ⊆ P_T := fun a =>
      hFp ▸ Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ _)
    have hmem_Xa : ∀ {a : Fin (L + 1) × ℕ} {v : Fin 10} {s : Fin (L + 1)},
        v ∈ X_T → v ∈ F s → s ∈ arcIndices L a.1 a.2 →
        v ∈ cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2 := by
      intro a v s hvX hvs hsA
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨s, hsA, hvs⟩, fun hvI => ?_⟩
      rcases Finset.mem_biUnion.mp hvI with ⟨q, _, hvq⟩
      have hvM : v ∈ P_T \ X_T := hIp ▸ Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, hvq⟩
      exact (Finset.mem_sdiff.mp hvM).2 hvX
    have hne_succ : ∀ s : Fin (L + 1), s ≠ s + 1 := fun s h => by
      have h0 : (0 : Fin (L + 1)) = 1 := by simpa using congrArg (fun x => x - s) h
      have hval := congrArg Fin.val h0
      have h1 : (1 : Fin (L + 1)).val = 1 := by
        rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L + 1)]
      rw [Fin.val_zero, h1] at hval; exact Nat.zero_ne_one hval
    have hne_sub1 : ∀ s : Fin (L + 1), s - 1 ≠ s := fun s h =>
      hne_succ (s - 1) (by rw [sub_add_cancel]; exact h)
    have hAnot : vA 8 ∉ X_T := by
      intro hAX
      rcases Finset.mem_biUnion.mp (hFp.symm ▸ hX_sub hAX) with ⟨sA, _, hsA⟩
      obtain ⟨a, ha, hsAa⟩ := cycleDeriv_exists_mem h𝒜_bounds hDeriv sA
      exact vA8_not_mem_of_Inv8 (ihA a ha) (by rw [hIntA]; exact hmem_Xa hAX hsA hsAa)
    by_cases hX0 : X_T = ∅
    · exact Or.inl hX0
    · by_cases hE : vE 8 ∈ X_T
      · rcases Finset.mem_biUnion.mp (hFp.symm ▸ hX_sub hE) with ⟨rE, _, hrE⟩
        have hrE_uniq : ∀ s, vE 8 ∈ F s → s = rE := fun s hs => by
          by_contra hne; exact Finset.disjoint_left.mp (hFdisj s rE hne) hs hrE
        have hArc_rE_cl3 : ∀ a ∈ 𝒜, rE ∈ arcIndices L a.1 a.2 →
            cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2 = {vE 8} ∧
            vA 8 ∉ cyclicArcF F a.1 a.2 ∧
            ((Bset8 (cyclicArcF F a.1 a.2)).card % 3 = 1 ∨ Bset8 (cyclicArcF F a.1 a.2) = Finset.univ) := by
          intro a ha hrEa
          have hih := ihA a ha; unfold Inv8 at hih; rw [hIntA] at hih
          have hEa := hmem_Xa hE hrE hrEa
          rcases hih with h1 | ⟨_, hEno, _⟩ | h3
          · rw [h1] at hEa; exact False.elim (Finset.notMem_empty _ hEa)
          · exact False.elim (hEno hEa)
          · exact h3
        -- Prove `vA 8 ∉ P_T` via the 1×1 scalar sign-triple `{sA, s_other, rE}`!
        have hNotAP : vA 8 ∉ P_T := by
          intro hAP
          rcases Finset.mem_biUnion.mp (hFp.symm ▸ hAP) with ⟨sA, _, hsA⟩
          have hsA_uniq : ∀ s, vA 8 ∈ F s → s = sA := fun s hs => by
            by_contra hne; exact Finset.disjoint_left.mp (hFdisj s sA hne) hs hsA
          have hAM : vA 8 ∈ P_T \ X_T := Finset.mem_sdiff.mpr ⟨hAP, hAnot⟩
          rcases Finset.mem_biUnion.mp (hIp.symm ▸ hAM) with ⟨q, _, hAq⟩
          have hq_uniq : ∀ q', vA 8 ∈ I q' → q' = q := fun q' hq' => by
            by_contra hne; exact Finset.disjoint_left.mp (hIdisj q' q hne) hq' hAq
          have hsub_q : I q ⊆ F (q - 1) ∪ F q := by
            have := hIsub (q - 1); rwa [sub_add_cancel] at this
          have hsA_q : sA = q - 1 ∨ sA = q := by
            rcases Finset.mem_union.mp (hsub_q hAq) with h1 | h2
            · exact Or.inl (hsA_uniq (q - 1) h1).symm
            · exact Or.inr (hsA_uniq q h2).symm
          let s_other : Fin (L + 1) := if sA = q then q - 1 else q
          have hsA_ne_other : sA ≠ s_other := by
            rcases hsA_q with h1 | h2
            · have hne : sA ≠ q := h1 ▸ hne_sub1 q
              simp [s_other, hne]
            · simp only [s_other, h2, ↓reduceIte]; exact (hne_sub1 q).symm
          have hpair_eq : ∀ s : Fin (L + 1), (s = q - 1 ∨ s = q) ↔ (s = sA ∨ s = s_other) := by
            intro s; rcases hsA_q with h1 | h2
            · have hne : sA ≠ q := h1 ▸ hne_sub1 q
              have hso : s_other = q := by simp [s_other, hne]
              rw [h1, hso]
            · simp only [s_other, h2, ↓reduceIte]; tauto
          -- Fact A: Any `a ∈ 𝒜` with `rE ∈ arcIndices a` has `sA ∉ arcIndices a` and `s_other ∈ arcIndices a`!
          have hFactA : ∀ a ∈ 𝒜, rE ∈ arcIndices L a.1 a.2 →
              sA ∉ arcIndices L a.1 a.2 ∧ s_other ∈ arcIndices L a.1 a.2 ∧
              ∃ b₁ : Fin 8, vB b₁ ∈ F s_other ∧ vB b₁ ∉ X_T := by
            intro a ha hrEa
            have hcl3 := hArc_rE_cl3 a ha hrEa
            have hsAn : sA ∉ arcIndices L a.1 a.2 := fun hsAa =>
              hcl3.2.1 (Finset.mem_biUnion.mpr ⟨sA, hsAa, hsA⟩)
            obtain ⟨b₁, hb₁Pa⟩ := d8_Bset8_nonempty_of_mod hcl3.2.2
            rcases Finset.mem_biUnion.mp hb₁Pa with ⟨u₁, hu₁a, hb₁u₁⟩
            have hAq_dep : vA 8 ∈ I u₁ ∪ I (u₁ + 1) := hDep u₁ (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
              simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨vB b₁, hb₁u₁, (d8_dir_iff (vA 8) (vB b₁)).mpr (Or.inl ⟨rfl, b₁, rfl⟩)⟩), hAM⟩)
            have hu₁_pair : u₁ = q - 1 ∨ u₁ = q := by
              rcases Finset.mem_union.mp hAq_dep with h1 | h2
              · exact Or.inr (hq_uniq u₁ h1)
              · have := hq_uniq (u₁ + 1) h2; exact Or.inl (by rw [← this, add_sub_cancel_right])
            have hu₁_eq : u₁ = s_other := ((hpair_eq u₁).mp hu₁_pair).resolve_left fun h => hsAn (h ▸ hu₁a)
            subst hu₁_eq
            have hb₁NotX : vB b₁ ∉ X_T := fun hX => by
              have hmem := hmem_Xa hX hb₁u₁ hu₁a
              rw [hcl3.1, Finset.mem_singleton] at hmem
              fin_cases b₁ <;> exact absurd hmem (by decide)
            exact ⟨hsAn, hu₁a, b₁, hb₁u₁, hb₁NotX⟩
          -- Fact B: Any `a ∈ 𝒜` with `sA ∈ arcIndices a` has `s_other ∈ arcIndices a` and `rE ∉ arcIndices a`!
          have hFactB : ∀ a ∈ 𝒜, sA ∈ arcIndices L a.1 a.2 →
              s_other ∈ arcIndices L a.1 a.2 ∧ rE ∉ arcIndices L a.1 a.2 := by
            intro a ha hsAa
            have hAPa : vA 8 ∈ cyclicArcF F a.1 a.2 := Finset.mem_biUnion.mpr ⟨sA, hsAa, hsA⟩
            have hAIa : vA 8 ∈ cyclicArcI I a.1 a.2 := by
              by_contra hnotI
              exact vA8_not_mem_of_Inv8 (ihA a ha) (by rw [hIntA]; exact Finset.mem_sdiff.mpr ⟨hAPa, hnotI⟩)
            rcases Finset.mem_biUnion.mp hAIa with ⟨q', hq'int, hAq'⟩
            have hq'eq : q' = q := hq_uniq q' hAq'
            subst hq'eq
            have ⟨hq1, hq2⟩ := mem_arcIndices_of_internal hq'int
            have hoth : s_other ∈ arcIndices L a.1 a.2 := by
              rcases (hpair_eq s_other).mpr (Or.inr rfl) with h1 | h2
              · exact h1 ▸ hq1
              · exact h2 ▸ hq2
            exact ⟨hoth, fun hrEa => (hFactA a ha hrEa).1 hsAa⟩
          -- All 3 indices `{sA, s_other, rE}` are pairwise distinct!
          obtain ⟨a_sA, ha_sA, hsA_in⟩ := cycleDeriv_exists_mem h𝒜_bounds hDeriv sA
          have hsA_ne_rE : sA ≠ rE := fun h => (hFactB a_sA ha_sA hsA_in).2 (h ▸ hsA_in)
          have hoth_ne_rE : s_other ≠ rE := fun h => (hFactB a_sA ha_sA hsA_in).2 (h ▸ (hFactB a_sA ha_sA hsA_in).1)
          -- Fact C: Any `a ∈ 𝒜` with `s_other ∈ arcIndices a` has `sA ∈ arcIndices a ∨ rE ∈ arcIndices a`!
          obtain ⟨a_rE, ha_rE, hrE_in⟩ := cycleDeriv_exists_mem h𝒜_bounds hDeriv rE
          obtain ⟨_, _, b₁, hb₁oth, hb₁NotX⟩ := hFactA a_rE ha_rE hrE_in
          have hb₁M : vB b₁ ∈ P_T \ X_T :=
            Finset.mem_sdiff.mpr ⟨hFp ▸ Finset.mem_biUnion.mpr ⟨s_other, Finset.mem_univ _, hb₁oth⟩, hb₁NotX⟩
          rcases Finset.mem_biUnion.mp (hIp.symm ▸ hb₁M) with ⟨qB, _, hb₁qB⟩
          have hqB_uniq : ∀ q', vB b₁ ∈ I q' → q' = qB := fun q' hq' => by
            by_contra hne; exact Finset.disjoint_left.mp (hIdisj q' qB hne) hq' hb₁qB
          have hqB_rE : qB = rE ∨ qB = rE + 1 := by
            have hdep := hDep rE (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
              simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨vE 8, hrE, (d8_dir_iff (vB b₁) (vE 8)).mpr (Or.inr ⟨⟨b₁, rfl⟩, rfl⟩)⟩), hb₁M⟩)
            rcases Finset.mem_union.mp hdep with h1 | h2
            · exact Or.inl (hqB_uniq rE h1).symm
            · exact Or.inr (hqB_uniq (rE + 1) h2).symm
          have hFactC : ∀ a ∈ 𝒜, s_other ∈ arcIndices L a.1 a.2 →
              sA ∈ arcIndices L a.1 a.2 ∨ rE ∈ arcIndices L a.1 a.2 := by
            intro a ha hotha
            by_contra hnor
            push Not at hnor
            have hb₁Pa : vB b₁ ∈ cyclicArcF F a.1 a.2 := Finset.mem_biUnion.mpr ⟨s_other, hotha, hb₁oth⟩
            have hb₁Ia : vB b₁ ∈ cyclicArcI I a.1 a.2 := by
              by_contra hnotI
              have hih := ihA a ha; unfold Inv8 at hih; rw [hIntA] at hih
              have hmem := Finset.mem_sdiff.mpr ⟨hb₁Pa, hnotI⟩
              rcases hih with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
              · rw [h1] at hmem; exact Finset.notMem_empty _ hmem
              · rcases Finset.mem_biUnion.mp (d8_vA_mem_P_of_ancIn hanc) with ⟨s', hs'a, hAs'⟩
                exact hnor.1 (hsA_uniq s' hAs' ▸ hs'a)
              · rw [h3, Finset.mem_singleton] at hmem; fin_cases b₁ <;> exact absurd hmem (by decide)
            rcases Finset.mem_biUnion.mp hb₁Ia with ⟨q', hq'int, hb₁q'⟩
            have hq'eq : q' = qB := hqB_uniq q' hb₁q'
            subst hq'eq
            have ⟨hqB1, hqB2⟩ := mem_arcIndices_of_internal hq'int
            rcases hqB_rE with rfl | rfl
            · exact hnor.2 hqB2
            · exact hnor.2 (by simpa using hqB1)
          -- Apply Triple Corollary on `{sA, s_other, rE}`!
          let U3 : Finset (Fin (L + 1)) := {sA, s_other, rE}
          have hU3card : U3.card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hoth_ne_rE]
            · simp [hsA_ne_other, hsA_ne_rE]
          obtain ⟨a, ha, hodd⟩ := cycleDeriv_exists_odd_inter h𝒜_bounds hDeriv U3 (by rw [hU3card]; decide)
          set W := U3 ∩ arcIndices L a.1 a.2
          by_cases h1 : sA ∈ arcIndices L a.1 a.2
          · have ⟨h2, h3⟩ := hFactB a ha h1
            have hW : W = {sA, s_other} := by
              ext x; simp only [W, U3, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl, hx⟩
                · exact Or.inl rfl
                · exact Or.inr rfl
                · exact absurd hx h3
              · rintro (rfl | rfl)
                · exact ⟨Or.inl rfl, h1⟩
                · exact ⟨Or.inr (Or.inl rfl), h2⟩
            rw [hW, Finset.card_pair hsA_ne_other] at hodd
            exact absurd hodd (by decide)
          · by_cases h3 : rE ∈ arcIndices L a.1 a.2
            · have h2 := (hFactA a ha h3).2.1
              have hW : W = {s_other, rE} := by
                ext x; simp only [W, U3, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl | rfl, hx⟩
                  · exact absurd hx h1
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                · rintro (rfl | rfl)
                  · exact ⟨Or.inr (Or.inl rfl), h2⟩
                  · exact ⟨Or.inr (Or.inr rfl), h3⟩
              rw [hW, Finset.card_pair hoth_ne_rE] at hodd
              exact absurd hodd (by decide)
            · have h2 : s_other ∉ arcIndices L a.1 a.2 := fun h => by
                rcases hFactC a ha h with hA' | hE'
                · exact h1 hA'
                · exact h3 hE'
              have hW : W = ∅ := by
                ext x; simp only [W, U3, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
                  Finset.notMem_empty, iff_false]
                rintro ⟨rfl | rfl | rfl, hx⟩
                · exact h1 hx
                · exact h2 hx
                · exact h3 hx
              rw [hW, Finset.card_empty] at hodd
              exact Nat.not_odd_zero hodd
        -- Now `vA 8 ∉ P_T`! Prove Clause 3 on `(X_T, P_T)`!
        have hX_eq : X_T = {vE 8} := by
          ext v; simp only [Finset.mem_singleton]
          constructor
          · intro hv
            by_contra hvE
            have hvA : v ≠ vA 8 := fun h => hNotAP (h ▸ hX_sub hv)
            obtain ⟨b, rfl⟩ := d8_mem_of_ne_AE hvA hvE
            rcases Finset.mem_biUnion.mp (hFp.symm ▸ hX_sub hv) with ⟨sb, _, hsb⟩
            obtain ⟨a, ha, hsba⟩ := cycleDeriv_exists_mem h𝒜_bounds hDeriv sb
            have hih := ihA a ha; unfold Inv8 at hih; rw [hIntA] at hih
            have hmem := hmem_Xa hv hsb hsba
            rcases hih with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
            · rw [h1] at hmem; exact Finset.notMem_empty _ hmem
            · exact hNotAP (hArcF_sub a (d8_vA_mem_P_of_ancIn hanc))
            · rw [h3, Finset.mem_singleton] at hmem; fin_cases b <;> exact absurd hmem (by decide)
          · rintro rfl; exact hE
        -- Every `b ∈ Bset8 P_T` lives in `F (rE - 1) ∪ F rE ∪ F (rE + 1)`, and any arc without `rE` has `Bset8 = ∅`!
        have hB_near : ∀ (b : Fin 8) (s : Fin (L + 1)), vB b ∈ F s → s = rE - 1 ∨ s = rE ∨ s = rE + 1 := by
          intro b s hbs
          have hbP : vB b ∈ P_T := hFp ▸ Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hbs⟩
          have hbM : vB b ∈ P_T \ X_T := Finset.mem_sdiff.mpr ⟨hbP, by
            rw [hX_eq, Finset.mem_singleton]; fin_cases b <;> decide⟩
          have hdep := hDep rE (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
            simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨vE 8, hrE, (d8_dir_iff (vB b) (vE 8)).mpr (Or.inr ⟨⟨b, rfl⟩, rfl⟩)⟩), hbM⟩)
          have hsub1 : I rE ⊆ F (rE - 1) ∪ F rE := by have := hIsub (rE - 1); rwa [sub_add_cancel] at this
          have hsub2 : I (rE + 1) ⊆ F rE ∪ F (rE + 1) := hIsub rE
          have huniq : ∀ t, vB b ∈ F t → s = t := fun t ht => by
            by_contra hne; exact Finset.disjoint_left.mp (hFdisj s t hne) hbs ht
          rcases Finset.mem_union.mp hdep with h1 | h2
          · rcases Finset.mem_union.mp (hsub1 h1) with h11 | h12
            · exact Or.inl (huniq _ h11)
            · exact Or.inr (Or.inl (huniq _ h12))
          · rcases Finset.mem_union.mp (hsub2 h2) with h21 | h22
            · exact Or.inr (Or.inl (huniq _ h21))
            · exact Or.inr (Or.inr (huniq _ h22))
        have hNoB_without_rE : ∀ a ∈ 𝒜, rE ∉ arcIndices L a.1 a.2 → Bset8 (cyclicArcF F a.1 a.2) = ∅ := by
          intro a ha hrEn
          ext b; simp only [Bset8, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro hbPa
          have hbM : vB b ∈ P_T \ X_T := Finset.mem_sdiff.mpr ⟨hArcF_sub a hbPa, by
            rw [hX_eq, Finset.mem_singleton]; fin_cases b <;> decide⟩
          have hbIa : vB b ∈ cyclicArcI I a.1 a.2 := by
            by_contra hnotI
            have hih := ihA a ha; unfold Inv8 at hih; rw [hIntA] at hih
            have hmem := Finset.mem_sdiff.mpr ⟨hbPa, hnotI⟩
            rcases hih with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
            · rw [h1] at hmem; exact Finset.notMem_empty _ hmem
            · exact hNotAP (hArcF_sub a (d8_vA_mem_P_of_ancIn hanc))
            · rw [h3, Finset.mem_singleton] at hmem; fin_cases b <;> exact absurd hmem (by decide)
          rcases Finset.mem_biUnion.mp hbIa with ⟨q', hq'int, hbq'⟩
          have hdep := hDep rE (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
            simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨vE 8, hrE, (d8_dir_iff (vB b) (vE 8)).mpr (Or.inr ⟨⟨b, rfl⟩, rfl⟩)⟩), hbM⟩)
          have hq'rE : q' = rE ∨ q' = rE + 1 := by
            rcases Finset.mem_union.mp hdep with h1 | h2
            · left; by_contra hne; exact Finset.disjoint_left.mp (hIdisj q' rE hne) hbq' h1
            · right; by_contra hne; exact Finset.disjoint_left.mp (hIdisj q' (rE + 1) hne) hbq' h2
          have ⟨hq1, hq2⟩ := mem_arcIndices_of_internal hq'int
          rcases hq'rE with rfl | rfl
          · exact hrEn hq2
          · exact hrEn (by simpa using hq1)
        right; right; refine ⟨hX_eq, hNotAP, ?_⟩
        -- Active blocks among `{rE - 1, rE, rE + 1}`
        have hB_PT_union : Bset8 P_T = Bset8 (F (rE - 1)) ∪ Bset8 (F rE) ∪ Bset8 (F (rE + 1)) := by
          ext b; simp only [Bset8, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            ← hFp, Finset.mem_biUnion]
          constructor
          · rintro ⟨s, hbs⟩
            rcases hB_near b s hbs with rfl | rfl | rfl
            · exact Or.inl (Or.inl hbs)
            · exact Or.inl (Or.inr hbs)
            · exact Or.inr hbs
          · rintro ((h1 | h2) | h3)
            · exact ⟨rE - 1, h1⟩
            · exact ⟨rE, h2⟩
            · exact ⟨rE + 1, h3⟩
        have hB_arc_eq : ∀ a : Fin (L + 1) × ℕ,
            Bset8 (cyclicArcF F a.1 a.2) =
              (if rE - 1 ∈ arcIndices L a.1 a.2 then Bset8 (F (rE - 1)) else ∅) ∪
              (if rE ∈ arcIndices L a.1 a.2 then Bset8 (F rE) else ∅) ∪
              (if rE + 1 ∈ arcIndices L a.1 a.2 then Bset8 (F (rE + 1)) else ∅) := by
          intro a; ext b
          simp only [Bset8, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            hArcF_eq, Finset.mem_biUnion]
          constructor
          · rintro ⟨s, hsa, hbs⟩
            rcases hB_near b s hbs with rfl | rfl | rfl
            · exact Or.inl (Or.inl (by simp [hsa, hbs]))
            · exact Or.inl (Or.inr (by simp [hsa, hbs]))
            · exact Or.inr (by simp [hsa, hbs])
          · rintro ((h1 | h2) | h3)
            · by_cases hm : rE - 1 ∈ arcIndices L a.1 a.2
              · simp only [hm, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at h1
                exact ⟨rE - 1, hm, h1⟩
              · simp [hm] at h1
            · by_cases hm : rE ∈ arcIndices L a.1 a.2
              · simp only [hm, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at h2
                exact ⟨rE, hm, h2⟩
              · simp [hm] at h2
            · by_cases hm : rE + 1 ∈ arcIndices L a.1 a.2
              · simp only [hm, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at h3
                exact ⟨rE + 1, hm, h3⟩
              · simp [hm] at h3
        -- Case split on whether `Bset8 (F (rE - 1))` and `Bset8 (F (rE + 1))` are empty!
        by_cases hBm : Bset8 (F (rE - 1)) = ∅
        · by_cases hBp : Bset8 (F (rE + 1)) = ∅
          · obtain ⟨a, ha, hrEa⟩ := cycleDeriv_exists_mem h𝒜_bounds hDeriv rE
            have hBeq : Bset8 P_T = Bset8 (cyclicArcF F a.1 a.2) := by
              rw [hB_PT_union, hB_arc_eq a, hBm, hBp]; simp [hrEa]
            rw [hBeq]; exact (hArc_rE_cl3 a ha hrEa).2.2
          · obtain ⟨a, ha, hpa⟩ := cycleDeriv_exists_mem h𝒜_bounds hDeriv (rE + 1)
            have hrEa : rE ∈ arcIndices L a.1 a.2 := by
              by_contra hrEn
              have he := hNoB_without_rE a ha hrEn
              obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hBp
              have hb' : b ∈ Bset8 (cyclicArcF F a.1 a.2) := by
                rw [hB_arc_eq a]; exact Finset.mem_union_right _ (by simp [hpa, hb])
              rw [he] at hb'; exact Finset.notMem_empty b hb'
            have hBeq : Bset8 P_T = Bset8 (cyclicArcF F a.1 a.2) := by
              rw [hB_PT_union, hB_arc_eq a, hBm]; simp [hrEa, hpa]
            rw [hBeq]; exact (hArc_rE_cl3 a ha hrEa).2.2
        · by_cases hBp : Bset8 (F (rE + 1)) = ∅
          · obtain ⟨a, ha, hma⟩ := cycleDeriv_exists_mem h𝒜_bounds hDeriv (rE - 1)
            have hrEa : rE ∈ arcIndices L a.1 a.2 := by
              by_contra hrEn
              have he := hNoB_without_rE a ha hrEn
              obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hBm
              have hb' : b ∈ Bset8 (cyclicArcF F a.1 a.2) := by
                rw [hB_arc_eq a]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [hma, hb]))
              rw [he] at hb'; exact Finset.notMem_empty b hb'
            have hBeq : Bset8 P_T = Bset8 (cyclicArcF F a.1 a.2) := by
              rw [hB_PT_union, hB_arc_eq a, hBp]; simp [hrEa, hma]
            rw [hBeq]; exact (hArc_rE_cl3 a ha hrEa).2.2
          · -- BOTH `Bset8 (F (rE - 1))` and `Bset8 (F (rE + 1))` are nonempty!
            by_cases hAll3 : ∃ a ∈ 𝒜, rE - 1 ∈ arcIndices L a.1 a.2 ∧ rE ∈ arcIndices L a.1 a.2 ∧
                rE + 1 ∈ arcIndices L a.1 a.2
            · rcases hAll3 with ⟨a, ha, hm, h0, hp⟩
              have hBeq : Bset8 P_T = Bset8 (cyclicArcF F a.1 a.2) := by
                rw [hB_PT_union, hB_arc_eq a]; simp [hm, h0, hp]
              rw [hBeq]; exact (hArc_rE_cl3 a ha h0).2.2
            · -- No arc contains all three of `{rE - 1, rE, rE + 1}`!
              -- Also note `rE - 1 ≠ rE + 1` (if equal, any arc with `rE - 1` has all 3!)
              have hm_has_rE : ∀ a ∈ 𝒜, rE - 1 ∈ arcIndices L a.1 a.2 → rE ∈ arcIndices L a.1 a.2 := by
                intro a ha hma; by_contra hrEn
                obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hBm
                have hb' : b ∈ Bset8 (cyclicArcF F a.1 a.2) := by
                  rw [hB_arc_eq a]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [hma, hb]))
                rw [hNoB_without_rE a ha hrEn] at hb'; exact Finset.notMem_empty b hb'
              have hp_has_rE : ∀ a ∈ 𝒜, rE + 1 ∈ arcIndices L a.1 a.2 → rE ∈ arcIndices L a.1 a.2 := by
                intro a ha hpa; by_contra hrEn
                obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hBp
                have hb' : b ∈ Bset8 (cyclicArcF F a.1 a.2) := by
                  rw [hB_arc_eq a]; exact Finset.mem_union_right _ (by simp [hpa, hb])
                rw [hNoB_without_rE a ha hrEn] at hb'; exact Finset.notMem_empty b hb'
              obtain ⟨a₁, ha₁, hm₁⟩ := cycleDeriv_exists_mem h𝒜_bounds hDeriv (rE - 1)
              have h0₁ := hm_has_rE a₁ ha₁ hm₁
              have hmp_ne : rE - 1 ≠ rE + 1 := fun h => hAll3 ⟨a₁, ha₁, hm₁, h0₁, h ▸ hm₁⟩
              have hp₁_not : rE + 1 ∉ arcIndices L a₁.1 a₁.2 := fun hp => hAll3 ⟨a₁, ha₁, hm₁, h0₁, hp⟩
              obtain ⟨a₂, ha₂, hp₂⟩ := cycleDeriv_exists_mem h𝒜_bounds hDeriv (rE + 1)
              have h0₂ := hp_has_rE a₂ ha₂ hp₂
              have hm₂_not : rE - 1 ∉ arcIndices L a₂.1 a₂.2 := fun hm => hAll3 ⟨a₂, ha₂, hm, h0₂, hp₂⟩
              -- Triple Corollary on `{rE - 1, rE, rE + 1}` gives `a₀` with ONLY `rE`!
              let U3 : Finset (Fin (L + 1)) := {rE - 1, rE, rE + 1}
              have hU3card : U3.card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
                · simp [hne_succ rE]
                · simp [hne_sub1 rE, hmp_ne]
              obtain ⟨a₀, ha₀, hodd₀⟩ := cycleDeriv_exists_odd_inter h𝒜_bounds hDeriv U3 (by rw [hU3card]; decide)
              have h0₀ : rE ∈ arcIndices L a₀.1 a₀.2 := by
                by_contra hrEn
                have hW : U3 ∩ arcIndices L a₀.1 a₀.2 = ∅ := by
                  ext x; simp only [U3, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
                    Finset.notMem_empty, iff_false]
                  rintro ⟨rfl | rfl | rfl, hx⟩
                  · exact hrEn (hm_has_rE a₀ ha₀ hx)
                  · exact hrEn hx
                  · exact hrEn (hp_has_rE a₀ ha₀ hx)
                rw [hW, Finset.card_empty] at hodd₀; exact Nat.not_odd_zero hodd₀
              have hm₀_not : rE - 1 ∉ arcIndices L a₀.1 a₀.2 := fun hm => by
                have hp_not : rE + 1 ∉ arcIndices L a₀.1 a₀.2 := fun hp => hAll3 ⟨a₀, ha₀, hm, h0₀, hp⟩
                have hW : U3 ∩ arcIndices L a₀.1 a₀.2 = {rE - 1, rE} := by
                  ext x; simp only [U3, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl | rfl, hx⟩
                    · exact Or.inl rfl
                    · exact Or.inr rfl
                    · exact absurd hx hp_not
                  · rintro (rfl | rfl)
                    · exact ⟨Or.inl rfl, hm⟩
                    · exact ⟨Or.inr (Or.inl rfl), h0₀⟩
                rw [hW, Finset.card_pair (hne_sub1 rE)] at hodd₀; exact absurd hodd₀ (by decide)
              have hp₀_not : rE + 1 ∉ arcIndices L a₀.1 a₀.2 := fun hp => by
                have hW : U3 ∩ arcIndices L a₀.1 a₀.2 = {rE, rE + 1} := by
                  ext x; simp only [U3, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl | rfl, hx⟩
                    · exact absurd hx hm₀_not
                    · exact Or.inl rfl
                    · exact Or.inr rfl
                  · rintro (rfl | rfl)
                    · exact ⟨Or.inr (Or.inl rfl), h0₀⟩
                    · exact ⟨Or.inr (Or.inr rfl), hp⟩
                rw [hW, Finset.card_pair (hne_succ rE)] at hodd₀; exact absurd hodd₀ (by decide)
              -- Inclusion-exclusion on `a₁`, `a₂`, `a₀`!
              have hBa0 : Bset8 (cyclicArcF F a₀.1 a₀.2) = Bset8 (F rE) := by
                rw [hB_arc_eq a₀]; simp [hm₀_not, h0₀, hp₀_not]
              have hBa1 : Bset8 (cyclicArcF F a₁.1 a₁.2) = Bset8 (F (rE - 1)) ∪ Bset8 (F rE) := by
                rw [hB_arc_eq a₁]; simp [hm₁, h0₁, hp₁_not]
              have hBa2 : Bset8 (cyclicArcF F a₂.1 a₂.2) = Bset8 (F rE) ∪ Bset8 (F (rE + 1)) := by
                rw [hB_arc_eq a₂]; simp [hm₂_not, h0₂, hp₂]
              have hcl0 := (hArc_rE_cl3 a₀ ha₀ h0₀).2.2
              have hcl1 := (hArc_rE_cl3 a₁ ha₁ h0₁).2.2
              have hcl2 := (hArc_rE_cl3 a₂ ha₂ h0₂).2.2
              rw [hBa0] at hcl0; rw [hBa1] at hcl1; rw [hBa2] at hcl2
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
              rcases hcl1 with hm1 | hu1
              · rcases hcl2 with hm2 | hu2
                · rcases hcl0 with hm0 | hu0
                  · left
                    have hinc := Finset.card_union_add_card_inter
                      (Bset8 (F (rE - 1)) ∪ Bset8 (F rE)) (Bset8 (F rE) ∪ Bset8 (F (rE + 1)))
                    rw [hU_eq, hI_eq] at hinc
                    omega
                  · right; rw [← hU_eq, hu0]; simp
                · right; rw [← hU_eq, hu2]; simp
              · right; rw [← hU_eq, hu1]; simp
      · -- `vE 8 ∉ X_T`, `vA 8 ∉ X_T`, `X_T ≠ ∅`
        right; left; refine ⟨hAnot, hE, ?_⟩
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hX0
        obtain ⟨b, rfl⟩ := d8_mem_of_ne_AE (fun h => hAnot (h ▸ hx)) (fun h => hE (h ▸ hx))
        rcases Finset.mem_biUnion.mp (hFp.symm ▸ hX_sub hx) with ⟨sb, _, hsb⟩
        obtain ⟨a, ha, hsba⟩ := cycleDeriv_exists_mem h𝒜_bounds hDeriv sb
        have hih := ihA a ha; unfold Inv8 at hih; rw [hIntA] at hih
        have hmem := hmem_Xa hx hsb hsba
        have hAP : vA 8 ∈ P_T := by
          rcases hih with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
          · rw [h1] at hmem; exact False.elim (Finset.notMem_empty _ hmem)
          · exact hArcF_sub a (d8_vA_mem_P_of_ancIn hanc)
          · rw [h3, Finset.mem_singleton] at hmem; fin_cases b <;> exact absurd hmem (by decide)
        simpa [hIntT] using d8_vA_mem_ancIn_of_vB hAP (Finset.mem_inter.mpr ⟨hx, hX_sub hx⟩)
  | @tnGenMCT X_T P_T L M R S hX_sub hL_sub hM_sub hR_sub
      hLM hLR hMR _ _ _ _ _ _ hS_sub hMX _ _ hnoML _ hnoMW _ _ _ _ _ _ _ ihY ihX _ ihK =>
    have hIntT : X_T ∩ P_T = X_T := Finset.inter_eq_left.mpr hX_sub
    unfold Inv8; rw [hIntT]
    have hX_sub_PM : X_T ⊆ P_T \ M := fun v hv =>
      Finset.mem_sdiff.mpr ⟨hX_sub hv, Finset.disjoint_right.mp hMX hv⟩
    have hX_in_K : ∀ v ∈ X_T, v ∈ (X_T ∪ interToU (diamondGraph 8) L M ∪ S) ∩ (P_T \ M) := fun v hv =>
      Finset.mem_inter.mpr ⟨Finset.mem_union_left S (Finset.mem_union_left _ hv), hX_sub_PM hv⟩
    have hAnot : vA 8 ∉ X_T := fun hA => vA8_not_mem_of_Inv8 ihK (hX_in_K _ hA)
    by_cases hX0 : X_T = ∅
    · exact Or.inl hX0
    · by_cases hE : vE 8 ∈ X_T
      · have hE_K := hX_in_K (vE 8) hE
        rcases ihK with h1 | ⟨_, hEno, _⟩ | ⟨h3K, hnotA_PM, hmodK⟩
        · rw [h1] at hE_K; exact False.elim (Finset.notMem_empty _ hE_K)
        · exact False.elim (hEno hE_K)
        · have hX_eq : X_T = {vE 8} := by
            ext v; simp only [Finset.mem_singleton]
            constructor
            · intro hv; have := hX_in_K v hv; rwa [h3K, Finset.mem_singleton] at this
            · rintro rfl; exact hE
          have hNotAP : vA 8 ∉ P_T := by
            intro hAP
            have hAM : vA 8 ∈ M := by
              by_contra hnotM; exact hnotA_PM (Finset.mem_sdiff.mpr ⟨hAP, hnotM⟩)
            have hE_PM : vE 8 ∈ P_T \ M := hX_sub_PM hE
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
                  Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hER, hE⟩),
                    Finset.mem_union_right M hER⟩
                rcases ihX with h1 | ⟨_, hEno, _⟩ | ⟨_, hnotA_MR, _⟩
                · rw [h1] at hE_X; exact Finset.notMem_empty _ hE_X
                · exact hEno hE_X
                · exact hnotA_MR (Finset.mem_union_left R hAM)
              · -- `vE 8 ∈ W = P_T \ (L ∪ M ∪ R)`: pick `vB i ∈ P_T \ M`!
                obtain ⟨i, hi_PM⟩ := d8_Bset8_nonempty_of_mod hmodK
                have hiP : vB i ∈ P_T := (Finset.mem_sdiff.mp hi_PM).1
                have hiNotM : vB i ∉ M := (Finset.mem_sdiff.mp hi_PM).2
                have hdir := (d8_dir_iff (vA 8) (vB i)).mpr (Or.inl ⟨rfl, i, rfl⟩)
                by_cases hiL : vB i ∈ L
                · exact hnoML (vA 8) hAM (vB i) hiL hdir
                · by_cases hiR : vB i ∈ R
                  · have hA_MR : vA 8 ∈ interToU (diamondGraph 8) M R := by
                      simp only [interToU, Finset.mem_filter]
                      exact ⟨hAM, vB i, hiR, hdir⟩
                    exact vA8_not_mem_of_Inv8 ihY (Finset.mem_inter.mpr
                      ⟨Finset.mem_union_right _ hA_MR, Finset.mem_union_right L hAM⟩)
                  · have hiW : vB i ∈ P_T \ (L ∪ M ∪ R) := Finset.mem_sdiff.mpr ⟨hiP, by
                      simp [hiL, hiNotM, hiR]⟩
                    exact hnoMW (vA 8) hAM (vB i) hiW hdir
          -- Show `Bset8 M = ∅`, hence `Bset8 P_T = Bset8 (P_T \ M)`!
          have hBM_empty : ∀ i : Fin 8, vB i ∉ M := by
            intro i hiM
            have hdir := (d8_dir_iff (vB i) (vE 8)).mpr (Or.inr ⟨⟨i, rfl⟩, rfl⟩)
            have hEnotM : vE 8 ∉ M := Finset.disjoint_right.mp hMX hE
            by_cases hEL : vE 8 ∈ L
            · exact hnoML (vB i) hiM (vE 8) hEL hdir
            · by_cases hER : vE 8 ∈ R
              · have hB_MR : vB i ∈ interToU (diamondGraph 8) M R := by
                  simp only [interToU, Finset.mem_filter]
                  exact ⟨hiM, vE 8, hER, hdir⟩
                have hB_Y : vB i ∈ ((interToU (diamondGraph 8) L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪
                    interToU (diamondGraph 8) M R) ∩ (L ∪ M) :=
                  Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hB_MR, Finset.mem_union_right L hiM⟩
                rcases ihY with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
                · rw [h1] at hB_Y; exact Finset.notMem_empty _ hB_Y
                · exact hNotAP (Finset.union_subset hL_sub hM_sub (d8_vA_mem_P_of_ancIn hanc))
                · rw [h3, Finset.mem_singleton] at hB_Y; fin_cases i <;> exact absurd hB_Y (by decide)
              · have hEW : vE 8 ∈ P_T \ (L ∪ M ∪ R) := Finset.mem_sdiff.mpr ⟨hX_sub hE, by
                  simp [hEL, hEnotM, hER]⟩
                exact hnoMW (vB i) hiM (vE 8) hEW hdir
          have hBP_eq : Bset8 P_T = Bset8 (P_T \ M) := by
            ext i; simp only [Bset8, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
            exact ⟨fun h => ⟨h, hBM_empty i⟩, fun h => h.1⟩
          right; right; exact ⟨hX_eq, hNotAP, by rw [hBP_eq]; exact hmodK⟩
      · right; left; refine ⟨hAnot, hE, ?_⟩
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hX0
        obtain ⟨i, rfl⟩ := d8_mem_of_ne_AE (fun h => hAnot (h ▸ hx)) (fun h => hE (h ▸ hx))
        have hmem := hX_in_K (vB i) hx
        have hAP : vA 8 ∈ P_T := by
          rcases ihK with h1 | ⟨_, _, hanc⟩ | ⟨h3, _, _⟩
          · rw [h1] at hmem; exact False.elim (Finset.notMem_empty _ hmem)
          · exact Finset.sdiff_subset (d8_vA_mem_P_of_ancIn hanc)
          · rw [h3, Finset.mem_singleton] at hmem; fin_cases i <;> exact absurd hmem (by decide)
        simpa [hIntT] using d8_vA_mem_ancIn_of_vB hAP (Finset.mem_inter.mpr ⟨hx, hX_sub hx⟩)

/-- **HEADLINE COROLLARY 1 (`diamond8_148_not_TNGenInvIdentifies`):**
`(diamondGraph 8, diamondPremises 8 F8_148)` is **NOT** identifiable by the entire Levels 1–7
`TNGenInv` calculus! -/
theorem diamond8_148_not_TNGenInvIdentifies :
    ¬ TNGenInvIdentifies (diamondGraph 8) (diamondPremises 8 F8_148) {vE 8} ∅ := by
  intro h
  have hinv := TNGenInvDerivable_preserves_Inv8 h
  rcases hinv with h1 | ⟨_, hE, _⟩ | ⟨_, hnotA, _⟩
  · have hmem : vE 8 ∈ ({vE 8} : Finset (Fin 10)) ∩ (Finset.univ \ ∅) := by decide
    rw [h1] at hmem; exact Finset.notMem_empty _ hmem
  · exact hE (by decide)
  · exact hnotA (by decide)

/-- **HEADLINE COROLLARY 2 (`tngeninv_incomplete_general`):**
The Levels 1–7 `TNGenInv` calculus is strictly incomplete for general all-finite-domain
`PGIdentifiable` on Markovian DAGs! -/
theorem tngeninv_incomplete_general :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SemiMarkovianGraph V Empty)
      (𝒟 : Finset (Finset V × Finset V))
      (X Y : Finset V),
      PGIdentifiable G 𝒟 X Y ∧ ¬ TNGenInvIdentifies G 𝒟 X Y :=
  ⟨Fin 10, inferInstance, inferInstance,
    diamondGraph 8, diamondPremises 8 F8_148, {vE 8}, ∅,
    diamond8_148_PGIdentifiable, diamond8_148_not_TNGenInvIdentifies⟩

/-- **HEADLINE THEOREM — 8th Formal Strict Separation (`tngeninvL8_strictly_stronger_than_tngeninv`):**
`TNGenInv ⊊ TNGenInvL8`, completing the **8-level strict hierarchy** of all-finite-domain
partial-scope causal identifiability:
`TC ⊊ TCPlus ⊊ TCPlus2 ⊊ TCUnified ⊊ TCMultiSplit ⊊ TCLevel6 ⊊ TCLevel7 / TNGenInv ⊊ TNGenInvL8`! -/
theorem tngeninvL8_strictly_stronger_than_tngeninv :
    (∀ {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
        (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V),
        TNGenInvIdentifies G 𝒟 X Y → TNGenInvL8Identifies G 𝒟 X Y) ∧
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SemiMarkovianGraph V Empty)
      (𝒟 : Finset (Finset V × Finset V))
      (X Y : Finset V),
      TNGenInvL8Identifies G 𝒟 X Y ∧ ¬ TNGenInvIdentifies G 𝒟 X Y) :=
  ⟨fun _ _ _ _ h => TNGenInvDerivable.toTNGenInvL8 h,
    Fin 10, inferInstance, inferInstance,
    diamondGraph 8, diamondPremises 8 F8_148, {vE 8}, ∅,
    diamond8_148_TNGenInvL8Identifies, diamond8_148_not_TNGenInvIdentifies⟩

end Level8Separation

end TCTNGenInvL8
end Causality
