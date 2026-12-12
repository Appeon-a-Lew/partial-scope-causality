import Causality.TCTNGenInv

/-!
# Complete Arbitrary-Hypergraph Diamond Characterization (`TCDiamondComplete`)

Closes the remaining all-finite-domain partial-scope causal identifiability frontier on
`k`-branch diamond networks (`diamondGraph k`, `k ≥ 1`) in three parts:

## Part 1: Multi-Round Disjoint-Singleton Operator-Swap Calculus (`OpSwap`)
Generalizes Level-6 single-round `LFS` (`TCDiamondFrontier.tensorFactorSwapProj_eq`) to an
arbitrary-depth, multi-`K`-transition, commuting disjoint-singleton generalized-inverse operator
calculus (`OpKind := free | proj1 | proj2 | leftFact | rightFact`, `OpSwapStep ℱ`):
- **`opSwap_signedTensor_eq`**: unconditional soundness over ALL finite dimensions and ALL
  unconstrained signed real tensors (ZERO positivity, ZERO full-rank assumptions).
- **`diamond_PGIdentifiable_of_OpSwap`**: lifts directly to `PGIdentifiable (diamondGraph k)`
  via `TCGroupGaugeObstruction.diamond_PGIdentifiable_iff_signedTensorID`.

## Part 2: Complete Exact `{1, m, k}` Arithmetic Dichotomy for ALL `k ≥ 3, 2 ≤ m < k`
For EVERY `k ≥ 3`, EVERY `2 ≤ m < k`, and EVERY premise hypergraph `ℱ` containing all singletons,
at least one `m`-set `A`, and `univ`, and containing ONLY sets of cardinality `1, m, k`:
- **`diamond_1mk_PGIdentifiable_of_dvd_k`**: `(m - 1) ∣ k → PGIdentifiable` (single `m`-set via `LFS`).
- **`diamond_1mk_PGIdentifiable_of_dvd_2k_sub_1`**: `(m - 1) ∣ (2 * k - 1) ∧ 3 * m < 2 * k + 2 → PGIdentifiable`
  (single `m`-set via 4-phase multi-round `OpSwap`!).
- **`diamond_1mk_PGIdentifiable_iff`**:
  `PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ ↔`
  `(m - 1) ∣ k ∨ ((m - 1) ∣ (2 * k - 1) ∧ 3 * m < 2 * k + 2)`!
- Settles headline open cases `k = 8, m = 4`, `k = 11, m = 4`, `k = 13, m = 6` (even with a
  SINGLE `m`-set!) as instant corollaries.

## Part 3: 100.00% (`1,992 / 1,992`) Resolution of ALL Arbitrary `k = 4` Diamond Hypergraphs
Resolves ALL 3 remaining minimal/maximal missing-singleton families (`O1 ⊆ M2`, `O2 ⊆ M1`,
`O3 ⊆ M3` — all 13 remaining open non-isomorphic `k = 4` hypergraphs) as **STRICTLY NON-IDENTIFIABLE**
via exact integer Both-Sided `SplitBox` (`M2`) and `V₄ × ℤ₂`-equivariant Parity-Ghost `SplitBox`
(`M1`, `M3`), lifted to strictly positive `CausalModel`s via `signed_twin_to_positive_diamond`:
- **`diamond_not_PGIdentifiable_mono`** (monotonicity in `ℱ`)
- **`M2_not_PGIdentifiable`** & **`O1_not_PGIdentifiable`**
- **`M1_not_PGIdentifiable`** & **`O2_not_PGIdentifiable`**
- **`M3_not_PGIdentifiable`** & **`O3_not_PGIdentifiable`**
-/

open scoped BigOperators Classical Matrix

namespace Causality
namespace TCDiamondComplete

open CausalModel GeneralizedQ PartialScope TCSwapProj TCFactorSwapProj
open TCCyclicLRProj TCFourierObstruction TCGroupGaugeObstruction TCDiamondFrontier

set_option linter.unusedSectionVars false

/-! ### Part 1: Multi-Round Disjoint-Singleton Operator-Swap Calculus (`OpSwap`) -/

section OpSwapCalculus

/-- Per-branch commuting operator kind on coordinate `i : Fin k`. -/
inductive OpKind : Type where
  | free      -- identity `I`
  | proj1     -- `P_i = G₁_i * B₁_i` (satisfies `B₁_i * P_i = B₁_i`)
  | proj2     -- `Q_i = G₂_i * B₂_i` (satisfies `B₂_i * Q_i = B₂_i`)
  | leftFact  -- `L_i = G₁_i * B₂_i` (swaps `P_i W₁ ↔ L_i W₂` via `{i} ∈ ℱ`)
  | rightFact -- `R_i = G₂_i * B₁_i` (swaps `Q_i W₂ ↔ R_i W₁` via `{i} ∈ ℱ`)
  deriving DecidableEq, Repr

/-- State of an `OpSwap` derivation on `diamondGraph k`.
`sK = false` means `p₁`, `true` means `p₂`; `sW = false` means `W₁`, `true` means `W₂`;
`mask i = false` means `B₁ i`, `true` means `B₂ i`. -/
structure OpState (k : ℕ) where
  sK : Bool
  sW : Bool
  mask : Fin k → Bool
  op : Fin k → OpKind

/-- Single-step relation of the multi-round disjoint-singleton operator-swap calculus. -/
inductive OpSwapStep {k : ℕ} (ℱ : Finset (Finset (Fin k))) :
    OpState k → OpState k → Prop where
  | swapK12 (sW : Bool) (op : Fin k → OpKind) :
      OpSwapStep ℱ ⟨false, sW, fun _ => false, op⟩ ⟨true, sW, fun _ => true, op⟩
  | swapK21 (sW : Bool) (op : Fin k → OpKind) :
      OpSwapStep ℱ ⟨true, sW, fun _ => true, op⟩ ⟨false, sW, fun _ => false, op⟩
  | swapSet (sK sW : Bool) (mask : Fin k → Bool) (op : Fin k → OpKind)
      (S : Finset (Fin k)) (hS : S ∈ ℱ)
      (hmask : ∀ i ∈ S, mask i = sW) (hop : ∀ i ∈ S, op i = .free) :
      OpSwapStep ℱ ⟨sK, sW, mask, op⟩
        ⟨sK, !sW, fun i => if i ∈ S then !sW else mask i, op⟩
  | insProj1 (sK sW : Bool) (mask : Fin k → Bool) (op : Fin k → OpKind)
      (i₀ : Fin k) (hm : mask i₀ = false) (ho : op i₀ = .free) :
      OpSwapStep ℱ ⟨sK, sW, mask, op⟩ ⟨sK, sW, mask, Function.update op i₀ .proj1⟩
  | remProj1 (sK sW : Bool) (mask : Fin k → Bool) (op : Fin k → OpKind)
      (i₀ : Fin k) (hm : mask i₀ = false) (ho : op i₀ = .proj1) :
      OpSwapStep ℱ ⟨sK, sW, mask, op⟩ ⟨sK, sW, mask, Function.update op i₀ .free⟩
  | insProj2 (sK sW : Bool) (mask : Fin k → Bool) (op : Fin k → OpKind)
      (i₀ : Fin k) (hm : mask i₀ = true) (ho : op i₀ = .free) :
      OpSwapStep ℱ ⟨sK, sW, mask, op⟩ ⟨sK, sW, mask, Function.update op i₀ .proj2⟩
  | remProj2 (sK sW : Bool) (mask : Fin k → Bool) (op : Fin k → OpKind)
      (i₀ : Fin k) (hm : mask i₀ = true) (ho : op i₀ = .proj2) :
      OpSwapStep ℱ ⟨sK, sW, mask, op⟩ ⟨sK, sW, mask, Function.update op i₀ .free⟩
  | swapP1L (sK : Bool) (mask : Fin k → Bool) (op : Fin k → OpKind)
      (i₀ : Fin k) (hi₀ : ({i₀} : Finset (Fin k)) ∈ ℱ) (ho : op i₀ = .proj1) :
      OpSwapStep ℱ ⟨sK, false, mask, op⟩ ⟨sK, true, mask, Function.update op i₀ .leftFact⟩
  | swapLP1 (sK : Bool) (mask : Fin k → Bool) (op : Fin k → OpKind)
      (i₀ : Fin k) (hi₀ : ({i₀} : Finset (Fin k)) ∈ ℱ) (ho : op i₀ = .leftFact) :
      OpSwapStep ℱ ⟨sK, true, mask, op⟩ ⟨sK, false, mask, Function.update op i₀ .proj1⟩
  | swapQ2R (sK : Bool) (mask : Fin k → Bool) (op : Fin k → OpKind)
      (i₀ : Fin k) (hi₀ : ({i₀} : Finset (Fin k)) ∈ ℱ) (ho : op i₀ = .proj2) :
      OpSwapStep ℱ ⟨sK, true, mask, op⟩ ⟨sK, false, mask, Function.update op i₀ .rightFact⟩
  | swapRQ2 (sK : Bool) (mask : Fin k → Bool) (op : Fin k → OpKind)
      (i₀ : Fin k) (hi₀ : ({i₀} : Finset (Fin k)) ∈ ℱ) (ho : op i₀ = .rightFact) :
      OpSwapStep ℱ ⟨sK, false, mask, op⟩ ⟨sK, true, mask, Function.update op i₀ .proj2⟩

section OpEval

variable {k : ℕ} {I_A : Type} [Fintype I_A] [DecidableEq I_A]
variable {I : Fin k → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

/-- Matrix of `OpKind` on branch `i`, built from generalized inverses `G₁ i` of `B₁ i` and
`G₂ i` of `B₂ i`. -/
def opMat (B₁ B₂ : ∀ i : Fin k, I_A → I i → ℝ)
    (G₁ G₂ : ∀ i : Fin k, Matrix (I i) I_A ℝ)
    (kind : OpKind) (i : Fin k) (b b' : I i) : ℝ :=
  match kind with
  | .free      => if b = b' then 1 else 0
  | .proj1     => ∑ a : I_A, G₁ i b a * B₁ i a b'
  | .proj2     => ∑ a : I_A, G₂ i b a * B₂ i a b'
  | .leftFact  => ∑ a : I_A, G₁ i b a * B₂ i a b'
  | .rightFact => ∑ a : I_A, G₂ i b a * B₁ i a b'

/-- Apply a tuple of commuting per-branch operators to a tensor `W`. -/
def applyOps (B₁ B₂ : ∀ i : Fin k, I_A → I i → ℝ)
    (G₁ G₂ : ∀ i : Fin k, Matrix (I i) I_A ℝ)
    (op : Fin k → OpKind) (W : (∀ i : Fin k, I i) → ℝ)
    (b : ∀ i : Fin k, I i) : ℝ :=
  ∑ b' : (∀ i : Fin k, I i),
    (∏ i : Fin k, opMat B₁ B₂ G₁ G₂ (op i) i (b i) (b' i)) * W b'

/-- Scalar contraction value of an `OpState`. -/
def evalOpState (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : Fin k, I_A → I i → ℝ)
    (G₁ G₂ : ∀ i : Fin k, Matrix (I i) I_A ℝ)
    (W₁ W₂ : (∀ i : Fin k, I i) → ℝ) (st : OpState k) : ℝ :=
  ∑ a : I_A, (if st.sK then p₂ a else p₁ a) *
    ∑ b : (∀ i : Fin k, I i),
      (∏ i : Fin k, (if st.mask i then B₂ i else B₁ i) a (b i)) *
      applyOps B₁ B₂ G₁ G₂ st.op (if st.sW then W₂ else W₁) b

lemma applyOps_free (B₁ B₂ : ∀ i : Fin k, I_A → I i → ℝ)
    (G₁ G₂ : ∀ i : Fin k, Matrix (I i) I_A ℝ)
    (W : (∀ i : Fin k, I i) → ℝ) (b : ∀ i : Fin k, I i) :
    applyOps B₁ B₂ G₁ G₂ (fun _ => .free) W b = W b := by
  unfold applyOps
  rw [Finset.sum_eq_single b]
  · simp [opMat]
  · intro b' _ hne
    have hex : ∃ i, b i ≠ b' i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall).symm
    rcases hex with ⟨i, hi⟩
    have hprod : (∏ j : Fin k, opMat B₁ B₂ G₁ G₂ .free j (b j) (b' j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [opMat, hi])
    rw [hprod, zero_mul]
  · intro hb; exact absurd (Finset.mem_univ b) hb

/-- Singleton premise `{i₀} ∈ ℱ` in `Function.update` form. -/
lemma singleton_update_eq (B₁ B₂ : ∀ i : Fin k, I_A → I i → ℝ)
    (W₁ W₂ : (∀ i : Fin k, I i) → ℝ)
    (i₀ : Fin k) (hX : ∀ a bR, signedXS B₁ W₁ {i₀} a bR = signedXS B₂ W₂ {i₀} a bR)
    (a : I_A) (b : ∀ i : Fin k, I i) :
    (∑ x : I i₀, B₁ i₀ a x * W₁ (Function.update b i₀ x)) =
    (∑ x : I i₀, B₂ i₀ a x * W₂ (Function.update b i₀ x)) := by
  let bR : ∀ i : (Finset.univ \ ({i₀} : Finset (Fin k)) : Finset (Fin k)), I i :=
    fun i => b i.val
  have h := hX a bR
  unfold signedXS at h
  let e : I i₀ ≃ (∀ i : ({i₀} : Finset (Fin k)), I i) :=
    { toFun := fun x i => cast (congrArg I (Finset.mem_singleton.mp i.2).symm) x
      invFun := fun f => f ⟨i₀, Finset.mem_singleton_self i₀⟩
      left_inv := fun x => rfl
      right_inv := fun f => by
        funext ⟨j, hj⟩
        have hji : j = i₀ := Finset.mem_singleton.mp hj
        subst hji; rfl }
  have hrew : ∀ (B : ∀ i : Fin k, I_A → I i → ℝ) (W : (∀ i : Fin k, I i) → ℝ),
      (∑ bS : (∀ i : ({i₀} : Finset (Fin k)), I i),
        (∏ i : ({i₀} : Finset (Fin k)), B i.val a (bS i)) *
          W (mergeSub (I := I) {i₀} bS bR)) =
      ∑ x : I i₀, B i₀ a x * W (Function.update b i₀ x) := fun B W => by
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl; intro x _
    have hprod : (∏ i : ({i₀} : Finset (Fin k)), B i.val a (e x i)) = B i₀ a x := by
      rw [Finset.prod_eq_single ⟨i₀, Finset.mem_singleton_self i₀⟩]
      · rfl
      · intro ⟨j, hj⟩ _ hne
        exact absurd (Subtype.ext (Finset.mem_singleton.mp hj)) hne
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hmerge : mergeSub (I := I) {i₀} (e x) bR = Function.update b i₀ x := by
      funext j
      by_cases hj : j = i₀
      · subst hj
        simp [mergeSub, e, Function.update]
      · have hjnot : j ∉ ({i₀} : Finset (Fin k)) := by simpa using hj
        simp [mergeSub, hjnot, bR, Function.update, hj]
    rw [hprod, hmerge]
  rw [← hrew B₁ W₁, ← hrew B₂ W₂]
  exact h

/-- Splitting a sum over `b : ∀ i, I i` along a single coordinate `i₀ : Fin k`. -/
lemma sum_pi_update_split (i₀ : Fin k) (f : (∀ i : Fin k, I i) → ℝ) :
    (∑ b : (∀ i : Fin k, I i), f b) =
    ∑ bR : (∀ i : (Finset.univ \ ({i₀} : Finset (Fin k)) : Finset (Fin k)), I i),
      ∑ x : I i₀, f (Function.update
        (fun j => if hj : j = i₀ then cast (congrArg I hj.symm) x
          else bR ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, by simpa using hj⟩⟩) i₀ x) := by
  let e : (∀ i : (Finset.univ \ ({i₀} : Finset (Fin k)) : Finset (Fin k)), I i) × I i₀ ≃
      (∀ i : Fin k, I i) :=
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
        funext j
        by_cases hj : j = i₀
        · subst hj; simp
        · simp [hj] }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro bR _
  apply Finset.sum_congr rfl; intro x _
  congr 1; funext j
  by_cases hj : j = i₀
  · subst hj; simp [e, Function.update]
  · simp [e, Function.update, hj]

private lemma splitPi_symm_eq (S : Finset (Fin k))
    (p : (∀ i : S, I i) × (∀ i : (Finset.univ \ S : Finset (Fin k)), I i)) :
    (splitPi (I := I) S).symm p = mergeSub (I := I) S p.1 p.2 := rfl

/-- Helper for inserting/removing a projector `proj1` or `proj2` on a single coordinate `i₀`. -/
lemma sum_B_opMat_proj {i₀ : Fin k} (B : I_A → I i₀ → ℝ) (G : Matrix (I i₀) I_A ℝ)
    (hG : Matrix.of B * G * Matrix.of B = Matrix.of B) (a : I_A) (x : I i₀) :
    (∑ b : I i₀, B a b * (∑ a' : I_A, G b a' * B a' x)) = B a x := by
  have hEntry := congrFun (congrFun hG a) x
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul, mul_assoc] at hEntry
  calc (∑ b : I i₀, B a b * (∑ a' : I_A, G b a' * B a' x))
      = ∑ b : I i₀, ∑ a' : I_A, B a b * (G b a' * B a' x) := by
        apply Finset.sum_congr rfl; intro b _; rw [Finset.mul_sum]
    _ = ∑ a' : I_A, ∑ b : I i₀, B a b * (G b a' * B a' x) := Finset.sum_comm
    _ = B a x := hEntry

/-- Helper for swapping `op i₀` between `proj1`/`leftFact` (or `proj2`/`rightFact`) on `applyOps`. -/
lemma applyOps_swap_coord (B₁ B₂ : ∀ i : Fin k, I_A → I i → ℝ)
    (G₁ G₂ : ∀ i : Fin k, Matrix (I i) I_A ℝ)
    (W₁ W₂ : (∀ i : Fin k, I i) → ℝ)
    (op : Fin k → OpKind) (i₀ : Fin k)
    (hX : ∀ a bR, signedXS B₁ W₁ {i₀} a bR = signedXS B₂ W₂ {i₀} a bR)
    (k₁ k₂ : OpKind) (hpair : (k₁ = .proj1 ∧ k₂ = .leftFact) ∨ (k₁ = .rightFact ∧ k₂ = .proj2))
    (b : ∀ i : Fin k, I i) :
    applyOps B₁ B₂ G₁ G₂ (Function.update op i₀ k₁) W₁ b =
    applyOps B₁ B₂ G₁ G₂ (Function.update op i₀ k₂) W₂ b := by
  unfold applyOps
  rw [sum_pi_update_split i₀, sum_pi_update_split i₀]
  apply Finset.sum_congr rfl; intro bR _
  let base : ∀ i : Fin k, I i := fun j =>
    if hj : j = i₀ then cast (congrArg I hj.symm) (b i₀)
    else bR ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, by simpa using hj⟩⟩
  have hupd_eq : ∀ x : I i₀,
      Function.update
        (fun j => if hj : j = i₀ then cast (congrArg I hj.symm) x
          else bR ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, by simpa using hj⟩⟩) i₀ x =
      Function.update base i₀ x := fun x => by
    funext j
    by_cases hj : j = i₀
    · subst hj; simp [Function.update]
    · simp [Function.update, base, hj]
  simp_rw [hupd_eq]
  have hprod_split : ∀ (kk : OpKind) (x : I i₀),
      (∏ i : Fin k, opMat B₁ B₂ G₁ G₂ (Function.update op i₀ kk i) i (b i)
        (Function.update base i₀ x i)) =
      (∏ i ∈ Finset.univ.erase i₀, opMat B₁ B₂ G₁ G₂ (op i) i (b i) (base i)) *
        opMat B₁ B₂ G₁ G₂ kk i₀ (b i₀) x := fun kk x => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), mul_comm]
    congr 1
    · apply Finset.prod_congr rfl; intro j hj
      have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
      simp [Function.update, hne]
    · simp [Function.update]
  simp_rw [hprod_split, mul_assoc, ← Finset.mul_sum]
  congr 1
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [opMat, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    exact singleton_update_eq B₁ B₂ W₁ W₂ i₀ hX a base
  · simp only [opMat, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    exact singleton_update_eq B₁ B₂ W₁ W₂ i₀ hX a base

/-- Single-step invariance of `evalOpState` under `OpSwapStep`. -/
lemma evalOpState_step (ℱ : Finset (Finset (Fin k)))
    (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : Fin k, I_A → I i → ℝ)
    (G₁ G₂ : ∀ i : Fin k, Matrix (I i) I_A ℝ)
    (hG₁ : ∀ i, Matrix.of (B₁ i) * G₁ i * Matrix.of (B₁ i) = Matrix.of (B₁ i))
    (hG₂ : ∀ i, Matrix.of (B₂ i) * G₂ i * Matrix.of (B₂ i) = Matrix.of (B₂ i))
    (W₁ W₂ : (∀ i : Fin k, I i) → ℝ)
    (hK : ∀ b, signedK p₁ B₁ b = signedK p₂ B₂ b)
    (hX : ∀ S ∈ ℱ, ∀ a bR, signedXS B₁ W₁ S a bR = signedXS B₂ W₂ S a bR)
    {st₁ st₂ : OpState k} (hstep : OpSwapStep ℱ st₁ st₂) :
    evalOpState p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ st₁ =
    evalOpState p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ st₂ := by
  cases hstep with
  | swapK12 sW op =>
    unfold evalOpState
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.mul_sum]
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    congr 1
    exact hK b
  | swapK21 sW op =>
    unfold evalOpState
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.mul_sum]
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    congr 1
    exact (hK b).symm
  | swapSet sK sW mask op S hS hmask hop =>
    unfold evalOpState
    apply Finset.sum_congr rfl; intro a _
    congr 1
    -- Split `b` and `b'` along `S` vs `univ \ S`; for `i ∈ S`, `op i = .free` forces `b i = b' i`!
    have hSide : ∀ (s : Bool) (m : Fin k → Bool),
        (∀ i ∈ S, m i = s) →
        (∀ i ∉ S, m i = mask i) →
        (∑ b : (∀ i : Fin k, I i),
          (∏ i : Fin k, (if m i then B₂ i else B₁ i) a (b i)) *
          applyOps B₁ B₂ G₁ G₂ op (if s then W₂ else W₁) b) =
        ∑ bR : (∀ i : (Finset.univ \ S : Finset (Fin k)), I i),
          (∏ i : (Finset.univ \ S : Finset (Fin k)),
            (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) *
          ∑ bR' : (∀ i : (Finset.univ \ S : Finset (Fin k)), I i),
            (∏ i : (Finset.univ \ S : Finset (Fin k)),
              opMat B₁ B₂ G₁ G₂ (op i.val) i.val (bR i) (bR' i)) *
            signedXS (if s then B₂ else B₁) (if s then W₂ else W₁) S a bR' := by
      intro s m hmS hmSc
      unfold applyOps
      simp_rw [Finset.mul_sum]
      rw [← Equiv.sum_comp (splitPi (I := I) S).symm, Fintype.sum_prod_type]
      simp_rw [splitPi_symm_eq]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro bR _
      have hsplit_inner : ∀ bS : (∀ i : S, I i),
          (∑ b' : (∀ i : Fin k, I i),
            (∏ i : Fin k, (if m i then B₂ i else B₁ i) a (mergeSub (I := I) S bS bR i)) *
            ((∏ i : Fin k, opMat B₁ B₂ G₁ G₂ (op i) i (mergeSub (I := I) S bS bR i) (b' i)) *
              (if s then W₂ else W₁) (b'))) =
          ∑ bS' : (∀ i : S, I i), ∑ bR' : (∀ i : (Finset.univ \ S : Finset (Fin k)), I i),
            (∏ i : Fin k, (if m i then B₂ i else B₁ i) a (mergeSub (I := I) S bS bR i)) *
            ((∏ i : Fin k, opMat B₁ B₂ G₁ G₂ (op i) i
              (mergeSub (I := I) S bS bR i) (mergeSub (I := I) S bS' bR' i)) *
              (if s then W₂ else W₁) (mergeSub (I := I) S bS' bR')) := fun bS => by
        rw [← Equiv.sum_comp (splitPi (I := I) S).symm, Fintype.sum_prod_type]
        simp_rw [splitPi_symm_eq]
      simp_rw [hsplit_inner]
      have hswap2 :
          (∑ bS : (∀ i : S, I i), ∑ bS' : (∀ i : S, I i), ∑ bR' : (∀ i : (Finset.univ \ S : Finset (Fin k)), I i),
            (∏ i : Fin k, (if m i then B₂ i else B₁ i) a (mergeSub (I := I) S bS bR i)) *
            ((∏ i : Fin k, opMat B₁ B₂ G₁ G₂ (op i) i
              (mergeSub (I := I) S bS bR i) (mergeSub (I := I) S bS' bR' i)) *
              (if s then W₂ else W₁) (mergeSub (I := I) S bS' bR'))) =
          ∑ bR' : (∀ i : (Finset.univ \ S : Finset (Fin k)), I i),
            ∑ bS : (∀ i : S, I i), ∑ bS' : (∀ i : S, I i),
              (∏ i : Fin k, (if m i then B₂ i else B₁ i) a (mergeSub (I := I) S bS bR i)) *
              ((∏ i : Fin k, opMat B₁ B₂ G₁ G₂ (op i) i
                (mergeSub (I := I) S bS bR i) (mergeSub (I := I) S bS' bR' i)) *
                (if s then W₂ else W₁) (mergeSub (I := I) S bS' bR')) := by
        conv_lhs => arg 2; ext bS; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      rw [hswap2]
      apply Finset.sum_congr rfl; intro bR' _
      -- On the LHS, the inner sum over `bS'` collapses to `bS' = bS` because `op i = .free` on `S`!
      have hcoll : ∀ bS : (∀ i : S, I i),
          (∑ bS' : (∀ i : S, I i),
            (∏ i : Fin k, (if m i then B₂ i else B₁ i) a (mergeSub (I := I) S bS bR i)) *
            ((∏ i : Fin k, opMat B₁ B₂ G₁ G₂ (op i) i
              (mergeSub (I := I) S bS bR i) (mergeSub (I := I) S bS' bR' i)) *
              (if s then W₂ else W₁) (mergeSub (I := I) S bS' bR'))) =
          (∏ i : (Finset.univ \ S : Finset (Fin k)),
              (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) *
            ((∏ i : (Finset.univ \ S : Finset (Fin k)),
                opMat B₁ B₂ G₁ G₂ (op i.val) i.val (bR i) (bR' i)) *
              ((∏ i : S, (if s then B₂ i.val else B₁ i.val) a (bS i)) *
                (if s then W₂ else W₁) (mergeSub (I := I) S bS bR'))) := by
        intro bS
        rw [Finset.sum_eq_single bS]
        · have hprodB :
              (∏ i : Fin k, (if m i then B₂ i else B₁ i) a (mergeSub (I := I) S bS bR i)) =
              (∏ i : S, (if s then B₂ i.val else B₁ i.val) a (bS i)) *
              (∏ i : (Finset.univ \ S : Finset (Fin k)),
                (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) := by
            rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
            congr 1
            · rw [← Finset.prod_coe_sort]
              apply Finset.prod_congr rfl; intro i _
              simp [mergeSub, i.2, hmS i.val i.2]
            · rw [← Finset.prod_coe_sort]
              apply Finset.prod_congr rfl; intro i _
              have hi : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2
              simp [mergeSub, hi, hmSc i.val hi]
          have hprodOp :
              (∏ i : Fin k, opMat B₁ B₂ G₁ G₂ (op i) i
                (mergeSub (I := I) S bS bR i) (mergeSub (I := I) S bS bR' i)) =
              ∏ i : (Finset.univ \ S : Finset (Fin k)),
                opMat B₁ B₂ G₁ G₂ (op i.val) i.val (bR i) (bR' i) := by
            rw [← Finset.prod_sdiff (Finset.subset_univ S)]
            have hS1 : (∏ i ∈ S, opMat B₁ B₂ G₁ G₂ (op i) i
                (mergeSub (I := I) S bS bR i) (mergeSub (I := I) S bS bR' i)) = 1 := by
              apply Finset.prod_eq_one; intro i hi
              simp [mergeSub, hi, hop i hi, opMat]
            rw [hS1, mul_one, ← Finset.prod_coe_sort]
            apply Finset.prod_congr rfl; intro i _
            have hi : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2
            simp [mergeSub, hi]
          rw [hprodB, hprodOp]; ring
        · intro bS' _ hne
          have hex : ∃ i : S, bS i ≠ bS' i := by
            by_contra hall; push Not at hall; exact hne (funext hall).symm
          rcases hex with ⟨i, hi⟩
          have hzero : (∏ j : Fin k, opMat B₁ B₂ G₁ G₂ (op j) j
              (mergeSub (I := I) S bS bR j) (mergeSub (I := I) S bS' bR' j)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i.val) (by
              simp [mergeSub, i.2, hop i.val i.2, opMat, hi])
          rw [hzero, zero_mul, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ bS) hmem
      -- Swap sum over `bS` and `bS'` on LHS and apply `hcoll`
      calc (∑ bS : (∀ i : S, I i), ∑ bS' : (∀ i : S, I i),
              (∏ i : Fin k, (if m i then B₂ i else B₁ i) a (mergeSub (I := I) S bS bR i)) *
              ((∏ i : Fin k, opMat B₁ B₂ G₁ G₂ (op i) i
                (mergeSub (I := I) S bS bR i) (mergeSub (I := I) S bS' bR' i)) *
                (if s then W₂ else W₁) (mergeSub (I := I) S bS' bR')))
          = ∑ bS : (∀ i : S, I i),
              (∏ i : (Finset.univ \ S : Finset (Fin k)),
                (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) *
              ((∏ i : (Finset.univ \ S : Finset (Fin k)),
                  opMat B₁ B₂ G₁ G₂ (op i.val) i.val (bR i) (bR' i)) *
                ((∏ i : S, (if s then B₂ i.val else B₁ i.val) a (bS i)) *
                  (if s then W₂ else W₁) (mergeSub (I := I) S bS bR'))) := by
            apply Finset.sum_congr rfl; intro bS _; exact hcoll bS
        _ = (∏ i : (Finset.univ \ S : Finset (Fin k)),
              (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) *
            ((∏ i : (Finset.univ \ S : Finset (Fin k)),
                opMat B₁ B₂ G₁ G₂ (op i.val) i.val (bR i) (bR' i)) *
              signedXS (if s then B₂ else B₁) (if s then W₂ else W₁) S a bR') := by
            unfold signedXS
            simp_rw [← Finset.mul_sum]
            congr 1; congr 1
            apply Finset.sum_congr rfl; intro bS _
            congr 1
            cases s <;> rfl
    rw [hSide sW mask hmask (fun _ _ => rfl),
        hSide (!sW) (fun i => if i ∈ S then !sW else mask i)
          (fun i hi => by simp [hi]) (fun i hi => by simp [hi])]
    apply Finset.sum_congr rfl; intro bR _; congr 1
    apply Finset.sum_congr rfl; intro bR' _; congr 1
    cases sW
    · simpa using hX S hS a bR'
    · simpa using (hX S hS a bR').symm
  | insProj1 sK sW mask op i₀ hm ho =>
    unfold evalOpState
    apply Finset.sum_congr rfl; intro a _; congr 1
    -- Split `b` on `i₀`, move `∑ b_{i₀}` inside `applyOps` and use `B₁ i₀ * P₁ i₀ = B₁ i₀`!
    unfold applyOps
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b' _
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    congr 1
    rw [sum_pi_update_split i₀, sum_pi_update_split i₀]
    apply Finset.sum_congr rfl; intro bR _
    let base : ∀ i : Fin k, I i := fun j =>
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
    have hfac : ∀ (kk : OpKind) (x : I i₀),
        (∏ i : Fin k, (if mask i then B₂ i else B₁ i) a (Function.update base i₀ x i)) *
        (∏ i : Fin k, opMat B₁ B₂ G₁ G₂ (Function.update op i₀ kk i) i
          (Function.update base i₀ x i) (b' i)) =
        ((∏ i ∈ Finset.univ.erase i₀, (if mask i then B₂ i else B₁ i) a (base i)) *
         (∏ i ∈ Finset.univ.erase i₀, opMat B₁ B₂ G₁ G₂ (op i) i (base i) (b' i))) *
        (B₁ i₀ a x * opMat B₁ B₂ G₁ G₂ kk i₀ x (b' i₀)) := fun kk x => by
      have h1 : (∏ i : Fin k, (if mask i then B₂ i else B₁ i) a (Function.update base i₀ x i)) =
          B₁ i₀ a x * ∏ i ∈ Finset.univ.erase i₀, (if mask i then B₂ i else B₁ i) a (base i) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        congr 1
        · simp [Function.update, hm]
        · apply Finset.prod_congr rfl; intro j hj
          simp [Function.update, Finset.ne_of_mem_erase hj]
      have h2 : (∏ i : Fin k, opMat B₁ B₂ G₁ G₂ (Function.update op i₀ kk i) i
            (Function.update base i₀ x i) (b' i)) =
          opMat B₁ B₂ G₁ G₂ kk i₀ x (b' i₀) *
          ∏ i ∈ Finset.univ.erase i₀, opMat B₁ B₂ G₁ G₂ (op i) i (base i) (b' i) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        congr 1
        · simp [Function.update]
        · apply Finset.prod_congr rfl; intro j hj
          simp [Function.update, Finset.ne_of_mem_erase hj]
      rw [h1, h2]; ring
    have hL : ∀ x : I i₀,
        (∏ i : Fin k, (if mask i then B₂ i else B₁ i) a (Function.update base i₀ x i)) *
        (∏ i : Fin k, opMat B₁ B₂ G₁ G₂ (op i) i (Function.update base i₀ x i) (b' i)) =
        ((∏ i ∈ Finset.univ.erase i₀, (if mask i then B₂ i else B₁ i) a (base i)) *
         (∏ i ∈ Finset.univ.erase i₀, opMat B₁ B₂ G₁ G₂ (op i) i (base i) (b' i))) *
        (B₁ i₀ a x * opMat B₁ B₂ G₁ G₂ .free i₀ x (b' i₀)) := fun x => by
      have heq : Function.update op i₀ .free = op := by
        funext j; by_cases hj : j = i₀
        · subst hj; simp [Function.update, ho]
        · simp [Function.update, hj]
      simpa [heq] using hfac .free x
    simp_rw [hL, hfac .proj1, ← Finset.mul_sum]
    congr 1
    simp only [opMat]
    rw [Finset.sum_eq_single (b' i₀)]
    · simp only [↓reduceIte, mul_one]
      exact (sum_B_opMat_proj (B₁ i₀) (G₁ i₀) (hG₁ i₀) a (b' i₀)).symm
    · intro x _ hne; simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  | remProj1 sK sW mask op i₀ hm ho =>
    unfold evalOpState
    apply Finset.sum_congr rfl; intro a _; congr 1
    unfold applyOps
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b' _
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    congr 1
    rw [sum_pi_update_split i₀, sum_pi_update_split i₀]
    apply Finset.sum_congr rfl; intro bR _
    let base : ∀ i : Fin k, I i := fun j =>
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
    have hfac : ∀ (kk : OpKind) (x : I i₀),
        (∏ i : Fin k, (if mask i then B₂ i else B₁ i) a (Function.update base i₀ x i)) *
        (∏ i : Fin k, opMat B₁ B₂ G₁ G₂ (Function.update op i₀ kk i) i
          (Function.update base i₀ x i) (b' i)) =
        ((∏ i ∈ Finset.univ.erase i₀, (if mask i then B₂ i else B₁ i) a (base i)) *
         (∏ i ∈ Finset.univ.erase i₀, opMat B₁ B₂ G₁ G₂ (op i) i (base i) (b' i))) *
        (B₁ i₀ a x * opMat B₁ B₂ G₁ G₂ kk i₀ x (b' i₀)) := fun kk x => by
      have h1 : (∏ i : Fin k, (if mask i then B₂ i else B₁ i) a (Function.update base i₀ x i)) =
          B₁ i₀ a x * ∏ i ∈ Finset.univ.erase i₀, (if mask i then B₂ i else B₁ i) a (base i) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        congr 1
        · simp [Function.update, hm]
        · apply Finset.prod_congr rfl; intro j hj
          simp [Function.update, Finset.ne_of_mem_erase hj]
      have h2 : (∏ i : Fin k, opMat B₁ B₂ G₁ G₂ (Function.update op i₀ kk i) i
            (Function.update base i₀ x i) (b' i)) =
          opMat B₁ B₂ G₁ G₂ kk i₀ x (b' i₀) *
          ∏ i ∈ Finset.univ.erase i₀, opMat B₁ B₂ G₁ G₂ (op i) i (base i) (b' i) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        congr 1
        · simp [Function.update]
        · apply Finset.prod_congr rfl; intro j hj
          simp [Function.update, Finset.ne_of_mem_erase hj]
      rw [h1, h2]; ring
    have hL : ∀ x : I i₀,
        (∏ i : Fin k, (if mask i then B₂ i else B₁ i) a (Function.update base i₀ x i)) *
        (∏ i : Fin k, opMat B₁ B₂ G₁ G₂ (op i) i (Function.update base i₀ x i) (b' i)) =
        ((∏ i ∈ Finset.univ.erase i₀, (if mask i then B₂ i else B₁ i) a (base i)) *
         (∏ i ∈ Finset.univ.erase i₀, opMat B₁ B₂ G₁ G₂ (op i) i (base i) (b' i))) *
        (B₁ i₀ a x * opMat B₁ B₂ G₁ G₂ .proj1 i₀ x (b' i₀)) := fun x => by
      have heq : Function.update op i₀ .proj1 = op := by
        funext j; by_cases hj : j = i₀
        · subst hj; simp [Function.update, ho]
        · simp [Function.update, hj]
      simpa [heq] using hfac .proj1 x
    simp_rw [hL, hfac .free, ← Finset.mul_sum]
    congr 1
    simp only [opMat]
    have hR : (∑ x : I i₀, B₁ i₀ a x * if x = b' i₀ then 1 else 0) = B₁ i₀ a (b' i₀) := by
      rw [Finset.sum_eq_single (b' i₀)]
      · simp
      · intro x _ hne; simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hR]
    exact sum_B_opMat_proj (B₁ i₀) (G₁ i₀) (hG₁ i₀) a (b' i₀)
  | insProj2 sK sW mask op i₀ hm ho =>
    unfold evalOpState
    apply Finset.sum_congr rfl; intro a _; congr 1
    unfold applyOps
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b' _
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    congr 1
    rw [sum_pi_update_split i₀, sum_pi_update_split i₀]
    apply Finset.sum_congr rfl; intro bR _
    let base : ∀ i : Fin k, I i := fun j =>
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
    have hfac : ∀ (kk : OpKind) (x : I i₀),
        (∏ i : Fin k, (if mask i then B₂ i else B₁ i) a (Function.update base i₀ x i)) *
        (∏ i : Fin k, opMat B₁ B₂ G₁ G₂ (Function.update op i₀ kk i) i
          (Function.update base i₀ x i) (b' i)) =
        ((∏ i ∈ Finset.univ.erase i₀, (if mask i then B₂ i else B₁ i) a (base i)) *
         (∏ i ∈ Finset.univ.erase i₀, opMat B₁ B₂ G₁ G₂ (op i) i (base i) (b' i))) *
        (B₂ i₀ a x * opMat B₁ B₂ G₁ G₂ kk i₀ x (b' i₀)) := fun kk x => by
      have h1 : (∏ i : Fin k, (if mask i then B₂ i else B₁ i) a (Function.update base i₀ x i)) =
          B₂ i₀ a x * ∏ i ∈ Finset.univ.erase i₀, (if mask i then B₂ i else B₁ i) a (base i) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        congr 1
        · simp [Function.update, hm]
        · apply Finset.prod_congr rfl; intro j hj
          simp [Function.update, Finset.ne_of_mem_erase hj]
      have h2 : (∏ i : Fin k, opMat B₁ B₂ G₁ G₂ (Function.update op i₀ kk i) i
            (Function.update base i₀ x i) (b' i)) =
          opMat B₁ B₂ G₁ G₂ kk i₀ x (b' i₀) *
          ∏ i ∈ Finset.univ.erase i₀, opMat B₁ B₂ G₁ G₂ (op i) i (base i) (b' i) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        congr 1
        · simp [Function.update]
        · apply Finset.prod_congr rfl; intro j hj
          simp [Function.update, Finset.ne_of_mem_erase hj]
      rw [h1, h2]; ring
    have hL : ∀ x : I i₀,
        (∏ i : Fin k, (if mask i then B₂ i else B₁ i) a (Function.update base i₀ x i)) *
        (∏ i : Fin k, opMat B₁ B₂ G₁ G₂ (op i) i (Function.update base i₀ x i) (b' i)) =
        ((∏ i ∈ Finset.univ.erase i₀, (if mask i then B₂ i else B₁ i) a (base i)) *
         (∏ i ∈ Finset.univ.erase i₀, opMat B₁ B₂ G₁ G₂ (op i) i (base i) (b' i))) *
        (B₂ i₀ a x * opMat B₁ B₂ G₁ G₂ .free i₀ x (b' i₀)) := fun x => by
      have heq : Function.update op i₀ .free = op := by
        funext j; by_cases hj : j = i₀
        · subst hj; simp [Function.update, ho]
        · simp [Function.update, hj]
      simpa [heq] using hfac .free x
    simp_rw [hL, hfac .proj2, ← Finset.mul_sum]
    congr 1
    simp only [opMat]
    rw [Finset.sum_eq_single (b' i₀)]
    · simp only [↓reduceIte, mul_one]
      exact (sum_B_opMat_proj (B₂ i₀) (G₂ i₀) (hG₂ i₀) a (b' i₀)).symm
    · intro x _ hne; simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  | remProj2 sK sW mask op i₀ hm ho =>
    unfold evalOpState
    apply Finset.sum_congr rfl; intro a _; congr 1
    unfold applyOps
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b' _
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    congr 1
    rw [sum_pi_update_split i₀, sum_pi_update_split i₀]
    apply Finset.sum_congr rfl; intro bR _
    let base : ∀ i : Fin k, I i := fun j =>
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
    have hfac : ∀ (kk : OpKind) (x : I i₀),
        (∏ i : Fin k, (if mask i then B₂ i else B₁ i) a (Function.update base i₀ x i)) *
        (∏ i : Fin k, opMat B₁ B₂ G₁ G₂ (Function.update op i₀ kk i) i
          (Function.update base i₀ x i) (b' i)) =
        ((∏ i ∈ Finset.univ.erase i₀, (if mask i then B₂ i else B₁ i) a (base i)) *
         (∏ i ∈ Finset.univ.erase i₀, opMat B₁ B₂ G₁ G₂ (op i) i (base i) (b' i))) *
        (B₂ i₀ a x * opMat B₁ B₂ G₁ G₂ kk i₀ x (b' i₀)) := fun kk x => by
      have h1 : (∏ i : Fin k, (if mask i then B₂ i else B₁ i) a (Function.update base i₀ x i)) =
          B₂ i₀ a x * ∏ i ∈ Finset.univ.erase i₀, (if mask i then B₂ i else B₁ i) a (base i) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        congr 1
        · simp [Function.update, hm]
        · apply Finset.prod_congr rfl; intro j hj
          simp [Function.update, Finset.ne_of_mem_erase hj]
      have h2 : (∏ i : Fin k, opMat B₁ B₂ G₁ G₂ (Function.update op i₀ kk i) i
            (Function.update base i₀ x i) (b' i)) =
          opMat B₁ B₂ G₁ G₂ kk i₀ x (b' i₀) *
          ∏ i ∈ Finset.univ.erase i₀, opMat B₁ B₂ G₁ G₂ (op i) i (base i) (b' i) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        congr 1
        · simp [Function.update]
        · apply Finset.prod_congr rfl; intro j hj
          simp [Function.update, Finset.ne_of_mem_erase hj]
      rw [h1, h2]; ring
    have hL : ∀ x : I i₀,
        (∏ i : Fin k, (if mask i then B₂ i else B₁ i) a (Function.update base i₀ x i)) *
        (∏ i : Fin k, opMat B₁ B₂ G₁ G₂ (op i) i (Function.update base i₀ x i) (b' i)) =
        ((∏ i ∈ Finset.univ.erase i₀, (if mask i then B₂ i else B₁ i) a (base i)) *
         (∏ i ∈ Finset.univ.erase i₀, opMat B₁ B₂ G₁ G₂ (op i) i (base i) (b' i))) *
        (B₂ i₀ a x * opMat B₁ B₂ G₁ G₂ .proj2 i₀ x (b' i₀)) := fun x => by
      have heq : Function.update op i₀ .proj2 = op := by
        funext j; by_cases hj : j = i₀
        · subst hj; simp [Function.update, ho]
        · simp [Function.update, hj]
      simpa [heq] using hfac .proj2 x
    simp_rw [hL, hfac .free, ← Finset.mul_sum]
    congr 1
    simp only [opMat]
    have hR : (∑ x : I i₀, B₂ i₀ a x * if x = b' i₀ then 1 else 0) = B₂ i₀ a (b' i₀) := by
      rw [Finset.sum_eq_single (b' i₀)]
      · simp
      · intro x _ hne; simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hR]
    exact sum_B_opMat_proj (B₂ i₀) (G₂ i₀) (hG₂ i₀) a (b' i₀)
  | swapP1L sK mask op i₀ hi₀ ho =>
    unfold evalOpState
    apply Finset.sum_congr rfl; intro a _; congr 1
    apply Finset.sum_congr rfl; intro b _; congr 1
    have heq : Function.update op i₀ .proj1 = op := by
      funext j; by_cases hj : j = i₀
      · subst hj; simp [Function.update, ho]
      · simp [Function.update, hj]
    simpa [heq] using
      applyOps_swap_coord B₁ B₂ G₁ G₂ W₁ W₂ op i₀ (hX {i₀} hi₀) .proj1 .leftFact (Or.inl ⟨rfl, rfl⟩) b
  | swapLP1 sK mask op i₀ hi₀ ho =>
    unfold evalOpState
    apply Finset.sum_congr rfl; intro a _; congr 1
    apply Finset.sum_congr rfl; intro b _; congr 1
    have heq : Function.update op i₀ .leftFact = op := by
      funext j; by_cases hj : j = i₀
      · subst hj; simp [Function.update, ho]
      · simp [Function.update, hj]
    simpa [heq] using
      (applyOps_swap_coord B₁ B₂ G₁ G₂ W₁ W₂ op i₀ (hX {i₀} hi₀) .proj1 .leftFact (Or.inl ⟨rfl, rfl⟩) b).symm
  | swapQ2R sK mask op i₀ hi₀ ho =>
    unfold evalOpState
    apply Finset.sum_congr rfl; intro a _; congr 1
    apply Finset.sum_congr rfl; intro b _; congr 1
    have heq : Function.update op i₀ .proj2 = op := by
      funext j; by_cases hj : j = i₀
      · subst hj; simp [Function.update, ho]
      · simp [Function.update, hj]
    simpa [heq] using
      (applyOps_swap_coord B₁ B₂ G₁ G₂ W₁ W₂ op i₀ (hX {i₀} hi₀) .rightFact .proj2 (Or.inr ⟨rfl, rfl⟩) b).symm
  | swapRQ2 sK mask op i₀ hi₀ ho =>
    unfold evalOpState
    apply Finset.sum_congr rfl; intro a _; congr 1
    apply Finset.sum_congr rfl; intro b _; congr 1
    have heq : Function.update op i₀ .rightFact = op := by
      funext j; by_cases hj : j = i₀
      · subst hj; simp [Function.update, ho]
      · simp [Function.update, hj]
    simpa [heq] using
      applyOps_swap_coord B₁ B₂ G₁ G₂ W₁ W₂ op i₀ (hX {i₀} hi₀) .rightFact .proj2 (Or.inr ⟨rfl, rfl⟩) b

/-- **Unconditional Soundness of Multi-Round `OpSwap` on Signed Real Tensors (`opSwap_signedTensor_eq`):**
Zero positivity, zero full-rank assumptions — uses ONLY `exists_generalized_inverse` on each `B₁ i`, `B₂ i`! -/
theorem opSwap_signedTensor_eq (ℱ : Finset (Finset (Fin k)))
    (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : Fin k, I_A → I i → ℝ)
    (W₁ W₂ : (∀ i : Fin k, I i) → ℝ)
    (hK : ∀ b, signedK p₁ B₁ b = signedK p₂ B₂ b)
    (hX : ∀ S ∈ ℱ, ∀ a bR, signedXS B₁ W₁ S a bR = signedXS B₂ W₂ S a bR)
    (hpath : Relation.ReflTransGen (OpSwapStep ℱ)
      ⟨false, false, fun _ => false, fun _ => .free⟩
      ⟨true, true, fun _ => true, fun _ => .free⟩) :
    signedT p₁ B₁ W₁ = signedT p₂ B₂ W₂ := by
  have hG₁_ex : ∀ i : Fin k, ∃ G : Matrix (I i) I_A ℝ,
      Matrix.of (B₁ i) * G * Matrix.of (B₁ i) = Matrix.of (B₁ i) :=
    fun i => exists_generalized_inverse (Matrix.of (B₁ i))
  have hG₂_ex : ∀ i : Fin k, ∃ G : Matrix (I i) I_A ℝ,
      Matrix.of (B₂ i) * G * Matrix.of (B₂ i) = Matrix.of (B₂ i) :=
    fun i => exists_generalized_inverse (Matrix.of (B₂ i))
  choose G₁ hG₁ using hG₁_ex
  choose G₂ hG₂ using hG₂_ex
  have heval_gen : ∀ st₁ st₂ : OpState k,
      Relation.ReflTransGen (OpSwapStep ℱ) st₁ st₂ →
      evalOpState p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ st₁ =
      evalOpState p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ st₂ := by
    intro st₁ st₂ hp
    induction hp with
    | refl => rfl
    | tail _ hstep ih =>
      exact ih.trans (evalOpState_step ℱ p₁ p₂ B₁ B₂ G₁ G₂ hG₁ hG₂ W₁ W₂ hK hX hstep)
  have heval := heval_gen _ _ hpath
  have hL : evalOpState p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ ⟨false, false, fun _ => false, fun _ => .free⟩ =
      signedT p₁ B₁ W₁ := by
    unfold evalOpState signedT
    simp only [Bool.false_eq_true, ↓reduceIte, applyOps_free, Finset.mul_sum, mul_assoc]
  have hR : evalOpState p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ ⟨true, true, fun _ => true, fun _ => .free⟩ =
      signedT p₂ B₂ W₂ := by
    unfold evalOpState signedT
    simp only [↓reduceIte, applyOps_free, Finset.mul_sum, mul_assoc]
  rw [← hL, ← hR]
  exact heval

end OpEval

/-- **Diamond Identifiability via Multi-Round `OpSwap` (`diamond_PGIdentifiable_of_OpSwap`):** -/
theorem diamond_PGIdentifiable_of_OpSwap {k : ℕ} (hk : 1 ≤ k)
    (ℱ : Finset (Finset (Fin k)))
    (hpath : Relation.ReflTransGen (OpSwapStep ℱ)
      ⟨false, false, fun _ => false, fun _ => .free⟩
      ⟨true, true, fun _ => true, fun _ => .free⟩) :
    PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ := by
  rw [diamond_PGIdentifiable_iff_signedTensorID hk ℱ]
  intro I_A _ _ I _ _ p₁ p₂ B₁ B₂ W₁ W₂ hK hX
  exact opSwap_signedTensor_eq ℱ p₁ p₂ B₁ B₂ W₁ W₂ hK hX hpath

end OpSwapCalculus

/-! ### Part 2: Complete Exact `{1, m, k}` Arithmetic Dichotomy for ALL `k ≥ 3, 2 ≤ m < k` -/

section ArithmeticDichotomy1mk

/-- Indicator `Fin k → Bool` of a `Finset (Fin k)`. -/
private def indB {k : ℕ} (S : Finset (Fin k)) : Fin k → Bool :=
  fun i => decide (i ∈ S)

private lemma indB_empty {k : ℕ} : indB (∅ : Finset (Fin k)) = fun _ => false := by
  funext i; simp [indB]

private lemma indB_univ {k : ℕ} : indB (Finset.univ : Finset (Fin k)) = fun _ => true := by
  funext i; simp [indB]

/-- Helper: `FullSwapStep` transferring `Y ⊆ S` to `X` disjoint from `S` when `X.card = Y.card`
using only singletons. -/
private lemma fullSwapStep_transfer_eq_card {k : ℕ} (ℱ : Finset (Finset (Fin k)))
    (hSingle : ∀ i : Fin k, ({i} : Finset (Fin k)) ∈ ℱ) :
    ∀ n : ℕ, ∀ (S X Y : Finset (Fin k)),
      X.card = n → Y.card = n → Y ⊆ S → Disjoint X S →
      Relation.ReflTransGen (FullSwapStep ℱ) (indB S, false) (indB ((S \ Y) ∪ X), false) := by
  intro n
  induction n with
  | zero =>
    intro S X Y hX hY _ _
    rw [Finset.card_eq_zero.mp hX, Finset.card_eq_zero.mp hY]
    simp; exact Relation.ReflTransGen.refl
  | succ m ih =>
    intro S X Y hX hY hYS hXS
    obtain ⟨x, hxX⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
    obtain ⟨y, hyY⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
    have hx_card : (X.erase x).card = m := by rw [Finset.card_erase_of_mem hxX, hX]; rfl
    have hy_card : (Y.erase y).card = m := by rw [Finset.card_erase_of_mem hyY, hY]; rfl
    have hxS : x ∉ S := Finset.disjoint_left.mp hXS hxX
    have hyS : y ∈ S := hYS hyY
    have hxy : x ≠ y := fun h => hxS (h ▸ hyS)
    have hstep1 : FullSwapStep ℱ (indB S, false) (indB (insert x S), true) := by
      refine ⟨{x}, hSingle x, ?_, rfl, ?_⟩
      · intro i hi
        have hix : i = x := Finset.mem_singleton.mp hi
        subst hix; simp [indB, hxS]
      · funext i
        by_cases hix : i = x
        · subst hix; simp [indB]
        · simp [indB, hix]
    have hstep2 : FullSwapStep ℱ (indB (insert x S), true) (indB ((insert x S).erase y), false) := by
      refine ⟨{y}, hSingle y, ?_, rfl, ?_⟩
      · intro i hi
        have hiy : i = y := Finset.mem_singleton.mp hi
        subst hiy; simp [indB, hyS]
      · funext i
        by_cases hiy : i = y
        · subst hiy; simp [indB]
        · simp [indB, hiy]
    have hYS' : Y.erase y ⊆ (insert x S).erase y := by
      intro z hz
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1,
        Finset.mem_insert_of_mem (hYS (Finset.mem_erase.mp hz).2)⟩
    have hXS' : Disjoint (X.erase x) ((insert x S).erase y) := by
      rw [Finset.disjoint_left]
      intro z hzX hzS
      have hzx : z ≠ x := (Finset.mem_erase.mp hzX).1
      have hzX' : z ∈ X := (Finset.mem_erase.mp hzX).2
      have hzS' : z ∈ insert x S := (Finset.mem_erase.mp hzS).2
      rcases Finset.mem_insert.mp hzS' with rfl | hzS''
      · exact hzx rfl
      · exact Finset.disjoint_left.mp hXS hzX' hzS''
    have htail := ih ((insert x S).erase y) (X.erase x) (Y.erase y) hx_card hy_card hYS' hXS'
    have hsetEq : (((insert x S).erase y \ Y.erase y) ∪ X.erase x) = (S \ Y) ∪ X := by
      ext z
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      by_cases hzx : z = x
      · rw [hzx]
        have hxnotY : x ∉ Y := fun h => hxS (hYS h)
        simp [hxX, hxy, hxnotY]
      · by_cases hzy : z = y
        · rw [hzy]
          have hynotX : y ∉ X := fun h => Finset.disjoint_left.mp hXS h hyS
          simp [hyY, hynotX, hxy.symm]
        · simp [hzx, hzy]
    rw [hsetEq] at htail
    exact ((Relation.ReflTransGen.single hstep1).tail hstep2).trans htail

/-- Single-`m`-set `A`-pump macro for `FullSwapStep`: drains `d = m - 1` elements `D ⊆ S` (where
`Disjoint A S`) using ONLY singletons and the SINGLE `m`-set `A`. -/
private lemma fullSwapStep_pumpA {k : ℕ} (ℱ : Finset (Finset (Fin k)))
    (A : Finset (Fin k)) (hA : A ∈ ℱ) (hAne : A.Nonempty)
    (hSingle : ∀ i : Fin k, ({i} : Finset (Fin k)) ∈ ℱ)
    (S D : Finset (Fin k)) (hDS : D ⊆ S) (hAS : Disjoint A S) (hDcard : D.card = A.card - 1) :
    Relation.ReflTransGen (FullSwapStep ℱ) (indB S, false) (indB (S \ D), false) := by
  obtain ⟨a₀, ha₀⟩ := hAne
  have hA'card : (A.erase a₀).card = A.card - 1 := Finset.card_erase_of_mem ha₀
  have hA'disj : Disjoint (A.erase a₀) S :=
    Finset.disjoint_of_subset_left (Finset.erase_subset a₀ A) hAS
  have h1 := fullSwapStep_transfer_eq_card ℱ hSingle (A.card - 1) S (A.erase a₀) D
    hA'card hDcard hDS hA'disj
  have ha₀not : a₀ ∉ (S \ D) ∪ A.erase a₀ := by
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, not_or]
    exact ⟨fun h => Finset.disjoint_left.mp hAS ha₀ h.1, fun h => h.1 rfl⟩
  have hstep2 : FullSwapStep ℱ (indB ((S \ D) ∪ A.erase a₀), false)
      (indB ((S \ D) ∪ A), true) := by
    refine ⟨{a₀}, hSingle a₀, ?_, rfl, ?_⟩
    · intro i hi
      have hia : i = a₀ := Finset.mem_singleton.mp hi
      subst hia; simp [indB, ha₀not]
    · funext i
      by_cases hia : i = a₀
      · subst hia; simp [indB, ha₀]
      · simp [indB, hia]
  have hstep3 : FullSwapStep ℱ (indB ((S \ D) ∪ A), true) (indB (S \ D), false) := by
    refine ⟨A, hA, ?_, rfl, ?_⟩
    · intro i hi; simp [indB, hi]
    · funext i
      by_cases hiA : i ∈ A
      · have hiS : i ∉ S := Finset.disjoint_left.mp hAS hiA
        simp [indB, hiA, hiS]
      · simp [indB, hiA]
  exact (h1.tail hstep2).tail hstep3

/-- Iterated `A`-pump: drains `t * (A.card - 1)` elements from `S` (disjoint from `A`). -/
private lemma fullSwapStep_pumpA_iter {k : ℕ} (ℱ : Finset (Finset (Fin k)))
    (A : Finset (Fin k)) (hA : A ∈ ℱ) (hAne : A.Nonempty)
    (hSingle : ∀ i : Fin k, ({i} : Finset (Fin k)) ∈ ℱ) :
    ∀ t : ℕ, ∀ S : Finset (Fin k), Disjoint A S → t * (A.card - 1) ≤ S.card →
      ∃ S' : Finset (Fin k), S' ⊆ S ∧ S'.card = S.card - t * (A.card - 1) ∧
        Relation.ReflTransGen (FullSwapStep ℱ) (indB S, false) (indB S', false) := by
  intro t
  induction t with
  | zero =>
    intro S _ _
    exact ⟨S, Finset.Subset.refl S, by simp, Relation.ReflTransGen.refl⟩
  | succ t ih =>
    intro S hAS hle
    have hle1 : A.card - 1 ≤ S.card := by
      have : A.card - 1 ≤ (t + 1) * (A.card - 1) := by nlinarith
      omega
    obtain ⟨D, hDS, hDcard⟩ := Finset.exists_subset_card_eq hle1
    have hpump := fullSwapStep_pumpA ℱ A hA hAne hSingle S D hDS hAS hDcard
    have hS1card : (S \ D).card = S.card - (A.card - 1) := by
      rw [Finset.card_sdiff_of_subset hDS, hDcard]
    have hAS1 : Disjoint A (S \ D) := Finset.disjoint_of_subset_right Finset.sdiff_subset hAS
    have hle' : t * (A.card - 1) ≤ (S \ D).card := by
      rw [hS1card]; have : (t + 1) * (A.card - 1) = t * (A.card - 1) + (A.card - 1) := by ring
      omega
    obtain ⟨S', hS'sub, hS'card, hpath2⟩ := ih (S \ D) hAS1 hle'
    refine ⟨S', hS'sub.trans Finset.sdiff_subset, ?_, hpump.trans hpath2⟩
    rw [hS'card, hS1card]
    have : (t + 1) * (A.card - 1) = t * (A.card - 1) + (A.card - 1) := by ring
    omega

/-- **General `(m - 1) ∣ k` Identifiability with ONLY ONE `m`-Set (`diamond_1mk_PGIdentifiable_of_dvd_k`):**
For EVERY `k ≥ 3`, `2 ≤ m < k` with `(m - 1) ∣ k`, and EVERY `ℱ` containing all singletons,
a single `m`-set `A`, and `univ`, `diamondPremises k ℱ` is unconditionally `PGIdentifiable`
via 1-round `LFS` (`diamond_PGIdentifiable_of_LFS`)! -/
theorem diamond_1mk_PGIdentifiable_of_dvd_k (k m : ℕ) (hk : 3 ≤ k) (hm2 : 2 ≤ m) (hmk : m < k)
    (hdvd : (m - 1) ∣ k) (ℱ : Finset (Finset (Fin k)))
    (A : Finset (Fin k)) (hAcard : A.card = m) (hA : A ∈ ℱ)
    (hSingle : ∀ i : Fin k, ({i} : Finset (Fin k)) ∈ ℱ)
    (hUniv : (Finset.univ : Finset (Fin k)) ∈ ℱ) :
    PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ := by
  let d := m - 1
  have hd_pos : 1 ≤ d := by omega
  obtain ⟨q, hkq⟩ := hdvd
  have hq2 : 2 ≤ q := by
    by_contra hlt
    have hqle : q ≤ 1 := by omega
    have : k ≤ d := by nlinarith
    omega
  let B : Finset (Fin k) := Finset.univ \ A
  have hBcard : B.card = k - m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin, hAcard]
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j₀, hj₀B⟩ := hBne
  have hj₀notA : j₀ ∉ A := (Finset.mem_sdiff.mp hj₀B).2
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a₀, ha₀A⟩ := hAne
  let M : Finset (Fin k) := A.erase a₀
  have hMcard : M.card = d := by rw [Finset.card_erase_of_mem ha₀A, hAcard]
  have hMne : M.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a₁, ha₁M⟩ := hMne
  let J : Finset (Fin k) := {j₀}
  let Ps : Finset (Finset (Fin k)) := M.image (fun i => ({i} : Finset (Fin k)))
  have hPs_biUnion : Ps.biUnion id = M := by
    ext x; simp [Ps]
  have hPs_mem : ∀ S ∈ Ps, S ∈ ℱ := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩
    exact hSingle i
  have hPs_disj : (Ps : Set (Finset (Fin k))).PairwiseDisjoint id := by
    intro S₁ hS₁ S₂ hS₂ hne
    rcases Finset.mem_image.mp hS₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hS₂ with ⟨i₂, _, rfl⟩
    have hi : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
    exact Finset.disjoint_singleton.mpr hi
  have hPs_J : ∀ S ∈ Ps, Disjoint S J := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨i, hiM, rfl⟩
    have hiA : i ∈ A := Finset.mem_of_mem_erase hiM
    exact Finset.disjoint_singleton.mpr (fun h => hj₀notA (h ▸ hiA))
  refine diamond_PGIdentifiable_of_LFS (by omega) J ℱ Ps hPs_mem hPs_disj hPs_J ?_ ?_
  · -- `hDiag`: `(∅, false) ⟶* (M, true)`
    rw [hPs_biUnion]
    have hstep01 : FullSwapStep ℱ (indB (∅ : Finset (Fin k)), false)
        (indB (Finset.univ : Finset (Fin k)), true) :=
      ⟨Finset.univ, hUniv, fun _ _ => rfl, rfl, by funext i; simp [indB]⟩
    have hstep12 : FullSwapStep ℱ (indB (Finset.univ : Finset (Fin k)), true) (indB B, false) :=
      ⟨A, hA, fun _ _ => by simp [indB], rfl, by
        funext i; by_cases hi : i ∈ A <;> simp [indB, B, hi]⟩
    have hABdisj : Disjoint A B := Finset.disjoint_sdiff
    have hAne' : A.Nonempty := Finset.card_pos.mp (by omega)
    have hle_pump : (q - 2) * (A.card - 1) ≤ B.card := by
      rw [hBcard, hAcard]
      have hq' : q = (q - 2) + 2 := by omega
      have hk2 : k = (q - 2) * d + 2 * d := by
        calc k = d * q := hkq
          _ = q * d := mul_comm d q
          _ = ((q - 2) + 2) * d := by rw [← hq']
          _ = (q - 2) * d + 2 * d := by ring
      dsimp only [d] at hk2 ⊢
      omega
    obtain ⟨Brem, hBrem_sub, hBrem_card, hpump⟩ :=
      fullSwapStep_pumpA_iter ℱ A hA hAne' hSingle (q - 2) B hABdisj hle_pump
    have hBrem_eq : Brem.card = d - 1 := by
      rw [hBrem_card, hBcard, hAcard]
      have hq' : q = (q - 2) + 2 := by omega
      have hk2 : k = (q - 2) * d + 2 * d := by
        calc k = d * q := hkq
          _ = q * d := mul_comm d q
          _ = ((q - 2) + 2) * d := by rw [← hq']
          _ = (q - 2) * d + 2 * d := by ring
      dsimp only [d] at hk2 ⊢
      omega
    have hM'card : (M.erase a₁).card = d - 1 := by rw [Finset.card_erase_of_mem ha₁M, hMcard]
    have hM'disj : Disjoint (M.erase a₁) Brem :=
      Finset.disjoint_of_subset_left
        ((Finset.erase_subset a₁ M).trans (Finset.erase_subset a₀ A))
        (Finset.disjoint_of_subset_right hBrem_sub hABdisj)
    have htrans := fullSwapStep_transfer_eq_card ℱ hSingle (d - 1) Brem (M.erase a₁) Brem
      hM'card hBrem_eq (Finset.Subset.refl Brem) hM'disj
    rw [Finset.sdiff_self, Finset.empty_union] at htrans
    have hlast : FullSwapStep ℱ (indB (M.erase a₁), false) (indB M, true) := by
      refine ⟨{a₁}, hSingle a₁, ?_, rfl, ?_⟩
      · intro i hi
        have hia : i = a₁ := Finset.mem_singleton.mp hi
        subst hia; simp [indB]
      · funext i
        by_cases hia : i = a₁
        · subst hia; simp [indB, ha₁M]
        · simp [indB, hia]
    have hfull := (((Relation.ReflTransGen.single hstep01).tail hstep12).trans hpump).trans
      (htrans.tail hlast)
    rw [indB_empty] at hfull
    exact hfull
  · -- `hSplit`: 4 steps `(M ∪ {j₀}, true) → (M, false) → (A, true) → (∅, false) → ({j₀}, true)`
    rw [hPs_biUnion]
    have ht1 : SwapStep J ℱ (indB (M ∪ J), true) (indB M, false) := by
      refine ⟨J, hSingle j₀, Or.inl (Finset.Subset.refl J), ?_, rfl, ?_⟩
      · intro i hi; simp [indB, hi]
      · funext i
        by_cases hij : i = j₀
        · rw [hij]
          have hjnotM : j₀ ∉ M := fun h => hj₀notA (Finset.mem_of_mem_erase h)
          simp [indB, J, hjnotM]
        · simp [indB, J, hij]
    have ht2 : SwapStep J ℱ (indB M, false) (indB A, true) := by
      refine ⟨{a₀}, hSingle a₀, Or.inr (Finset.disjoint_singleton.mpr (fun h => hj₀notA (h ▸ ha₀A))),
        ?_, rfl, ?_⟩
      · intro i hi
        have hia : i = a₀ := Finset.mem_singleton.mp hi
        subst hia; simp [indB, M]
      · funext i
        by_cases hia : i = a₀
        · subst hia; simp [indB, ha₀A]
        · simp [indB, M, hia]
    have ht3 : SwapStep J ℱ (indB A, true) (indB (∅ : Finset (Fin k)), false) := by
      refine ⟨A, hA, Or.inr (Finset.disjoint_singleton_right.mpr hj₀notA), ?_, rfl, ?_⟩
      · intro i hi; simp [indB, hi]
      · funext i; by_cases hi : i ∈ A <;> simp [indB, hi]
    have ht4 : SwapStep J ℱ (indB (∅ : Finset (Fin k)), false) (indB J, true) := by
      refine ⟨J, hSingle j₀, Or.inl (Finset.Subset.refl J), fun _ _ => rfl, rfl, ?_⟩
      funext i; by_cases hi : i ∈ J <;> simp [indB, hi]
    exact (((Relation.ReflTransGen.single ht1).tail ht2).tail ht3).tail ht4

/-! #### 4-Phase Multi-Round `OpSwap` Macros for `(m - 1) ∣ (2 * k - 1) ∧ 3 * m < 2 * k + 2` -/

/-- `OpState` built from a `Finset` mask `S`. -/
private def mkOp {k : ℕ} (sK sW : Bool) (S : Finset (Fin k)) (op : Fin k → OpKind) : OpState k :=
  ⟨sK, sW, indB S, op⟩

/-- Lift a single `swapSet` on a `Finset` mask `S`. -/
private lemma opStep_addSet {k : ℕ} (ℱ : Finset (Finset (Fin k)))
    (sK : Bool) (S T : Finset (Fin k)) (op : Fin k → OpKind)
    (hT : T ∈ ℱ) (hdisj : Disjoint T S) (hop : ∀ i ∈ T, op i = .free) :
    OpSwapStep ℱ (mkOp sK false S op) (mkOp sK true (S ∪ T) op) := by
  have h := OpSwapStep.swapSet (ℱ := ℱ) sK false (indB S) op T hT
    (fun i hi => by simp [indB, Finset.disjoint_left.mp hdisj hi]) hop
  have heq : (⟨sK, !false, fun i => if i ∈ T then !false else indB S i, op⟩ : OpState k) =
      mkOp sK true (S ∪ T) op := by
    dsimp only [mkOp]; simp only [Bool.not_false]; congr 1
    funext i; by_cases hi : i ∈ T <;> simp [indB, hi]
  rw [← heq]; exact h

private lemma opStep_subSet {k : ℕ} (ℱ : Finset (Finset (Fin k)))
    (sK : Bool) (S T : Finset (Fin k)) (op : Fin k → OpKind)
    (hT : T ∈ ℱ) (hsub : T ⊆ S) (hop : ∀ i ∈ T, op i = .free) :
    OpSwapStep ℱ (mkOp sK true S op) (mkOp sK false (S \ T) op) := by
  have h := OpSwapStep.swapSet (ℱ := ℱ) sK true (indB S) op T hT
    (fun i hi => by simp [indB, hsub hi]) hop
  have heq : (⟨sK, !true, fun i => if i ∈ T then !true else indB S i, op⟩ : OpState k) =
      mkOp sK false (S \ T) op := by
    dsimp only [mkOp]; simp only [Bool.not_true]; congr 1
    funext i; by_cases hi : i ∈ T <;> simp [indB, hi]
  rw [← heq]; exact h

/-- Transfer `Y ⊆ S` to `X` (disjoint from `S`), both `free`, keeping `sK` and `op` fixed. -/
private lemma opSwap_transfer_eq_card {k : ℕ} (ℱ : Finset (Finset (Fin k)))
    (hSingle : ∀ i : Fin k, ({i} : Finset (Fin k)) ∈ ℱ) (sK : Bool) (op : Fin k → OpKind) :
    ∀ n : ℕ, ∀ (S X Y : Finset (Fin k)),
      X.card = n → Y.card = n → Y ⊆ S → Disjoint X S →
      (∀ i ∈ X, op i = .free) → (∀ i ∈ Y, op i = .free) →
      Relation.ReflTransGen (OpSwapStep ℱ)
        (mkOp sK false S op) (mkOp sK false ((S \ Y) ∪ X) op) := by
  intro n
  induction n with
  | zero =>
    intro S X Y hX hY _ _ _ _
    rw [Finset.card_eq_zero.mp hX, Finset.card_eq_zero.mp hY]; simp; exact Relation.ReflTransGen.refl
  | succ m ih =>
    intro S X Y hX hY hYS hXS hopX hopY
    obtain ⟨x, hxX⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
    obtain ⟨y, hyY⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
    have hx_card : (X.erase x).card = m := by rw [Finset.card_erase_of_mem hxX, hX]; rfl
    have hy_card : (Y.erase y).card = m := by rw [Finset.card_erase_of_mem hyY, hY]; rfl
    have hxS : x ∉ S := Finset.disjoint_left.mp hXS hxX
    have hyS : y ∈ S := hYS hyY
    have hxy : x ≠ y := fun h => hxS (h ▸ hyS)
    have h1 := opStep_addSet ℱ sK S {x} op (hSingle x)
      (Finset.disjoint_singleton_left.mpr hxS) (by simpa using hopX x hxX)
    have h2 := opStep_subSet ℱ sK (S ∪ {x}) {y} op (hSingle y)
      (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ hyS)) (by simpa using hopY y hyY)
    have hYS' : Y.erase y ⊆ (S ∪ {x}) \ {y} := by
      intro z hz
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (hYS (Finset.mem_erase.mp hz).2),
        by simp [(Finset.mem_erase.mp hz).1]⟩
    have hXS' : Disjoint (X.erase x) ((S ∪ {x}) \ {y}) := by
      rw [Finset.disjoint_left]
      intro z hzX hzS
      have hzx : z ≠ x := (Finset.mem_erase.mp hzX).1
      have hzX' : z ∈ X := (Finset.mem_erase.mp hzX).2
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hzS).1 with hzS' | hzx'
      · exact Finset.disjoint_left.mp hXS hzX' hzS'
      · exact hzx (Finset.mem_singleton.mp hzx')
    have htail := ih ((S ∪ {x}) \ {y}) (X.erase x) (Y.erase y) hx_card hy_card hYS' hXS'
      (fun i hi => hopX i (Finset.mem_of_mem_erase hi))
      (fun i hi => hopY i (Finset.mem_of_mem_erase hi))
    have hsetEq : (((S ∪ {x}) \ {y}) \ Y.erase y) ∪ X.erase x = (S \ Y) ∪ X := by
      ext z
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
      by_cases hzx : z = x
      · rw [hzx]
        have hxnotY : x ∉ Y := fun h => hxS (hYS h)
        simp [hxX, hxy, hxnotY]
      · by_cases hzy : z = y
        · rw [hzy]
          have hynotX : y ∉ X := fun h => Finset.disjoint_left.mp hXS h hyS
          simp [hyY, hynotX, hxy.symm]
        · simp [hzx, hzy]
    rw [hsetEq] at htail
    exact ((Relation.ReflTransGen.single h1).tail h2).trans htail

/-- Transfer `Y ⊆ S` to `X` (disjoint from `S`) starting and ending at `sW = true`. -/
private lemma opSwap_transfer_eq_card_true {k : ℕ} (ℱ : Finset (Finset (Fin k)))
    (hSingle : ∀ i : Fin k, ({i} : Finset (Fin k)) ∈ ℱ) (sK : Bool) (op : Fin k → OpKind) :
    ∀ n : ℕ, ∀ (S X Y : Finset (Fin k)),
      X.card = n → Y.card = n → Y ⊆ S → Disjoint X S →
      (∀ i ∈ X, op i = .free) → (∀ i ∈ Y, op i = .free) →
      Relation.ReflTransGen (OpSwapStep ℱ)
        (mkOp sK true S op) (mkOp sK true ((S \ Y) ∪ X) op) := by
  intro n
  induction n with
  | zero =>
    intro S X Y hX hY _ _ _ _
    rw [Finset.card_eq_zero.mp hX, Finset.card_eq_zero.mp hY]; simp; exact Relation.ReflTransGen.refl
  | succ m ih =>
    intro S X Y hX hY hYS hXS hopX hopY
    obtain ⟨x, hxX⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
    obtain ⟨y, hyY⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
    have hx_card : (X.erase x).card = m := by rw [Finset.card_erase_of_mem hxX, hX]; rfl
    have hy_card : (Y.erase y).card = m := by rw [Finset.card_erase_of_mem hyY, hY]; rfl
    have hxS : x ∉ S := Finset.disjoint_left.mp hXS hxX
    have hyS : y ∈ S := hYS hyY
    have hxy : x ≠ y := fun h => hxS (h ▸ hyS)
    have h1 := opStep_subSet ℱ sK S {y} op (hSingle y)
      (Finset.singleton_subset_iff.mpr hyS) (by simpa using hopY y hyY)
    have h2 := opStep_addSet ℱ sK (S \ {y}) {x} op (hSingle x)
      (Finset.disjoint_singleton_left.mpr (fun h => hxS (Finset.mem_sdiff.mp h).1))
      (by simpa using hopX x hxX)
    have hYS' : Y.erase y ⊆ (S \ {y}) ∪ {x} := by
      intro z hz
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hYS (Finset.mem_erase.mp hz).2,
        by simp [(Finset.mem_erase.mp hz).1]⟩)
    have hXS' : Disjoint (X.erase x) ((S \ {y}) ∪ {x}) := by
      rw [Finset.disjoint_left]
      intro z hzX hzS
      have hzx : z ≠ x := (Finset.mem_erase.mp hzX).1
      have hzX' : z ∈ X := (Finset.mem_erase.mp hzX).2
      rcases Finset.mem_union.mp hzS with hzS' | hzx'
      · exact Finset.disjoint_left.mp hXS hzX' (Finset.mem_sdiff.mp hzS').1
      · exact hzx (Finset.mem_singleton.mp hzx')
    have htail := ih ((S \ {y}) ∪ {x}) (X.erase x) (Y.erase y) hx_card hy_card hYS' hXS'
      (fun i hi => hopX i (Finset.mem_of_mem_erase hi))
      (fun i hi => hopY i (Finset.mem_of_mem_erase hi))
    have hsetEq : (((S \ {y}) ∪ {x}) \ Y.erase y) ∪ X.erase x = (S \ Y) ∪ X := by
      ext z
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
      by_cases hzx : z = x
      · rw [hzx]
        have hxnotY : x ∉ Y := fun h => hxS (hYS h)
        simp [hxX, hxy, hxnotY]
      · by_cases hzy : z = y
        · rw [hzy]
          have hynotX : y ∉ X := fun h => Finset.disjoint_left.mp hXS h hyS
          simp [hyY, hynotX, hxy.symm]
        · simp [hzx, hzy]
    rw [hsetEq] at htail
    exact ((Relation.ReflTransGen.single h1).tail h2).trans htail

/-- `OpSwap` `A`-pump macro: drains `d = A.card - 1` `free` elements `D ⊆ S` (disjoint from `A`). -/
private lemma opSwap_pumpA {k : ℕ} (ℱ : Finset (Finset (Fin k)))
    (A : Finset (Fin k)) (hA : A ∈ ℱ) (hAne : A.Nonempty)
    (hSingle : ∀ i : Fin k, ({i} : Finset (Fin k)) ∈ ℱ)
    (sK : Bool) (op : Fin k → OpKind) (hopA : ∀ i ∈ A, op i = .free)
    (S D : Finset (Fin k)) (hDS : D ⊆ S) (hAS : Disjoint A S) (hDcard : D.card = A.card - 1)
    (hopD : ∀ i ∈ D, op i = .free) :
    Relation.ReflTransGen (OpSwapStep ℱ) (mkOp sK false S op) (mkOp sK false (S \ D) op) := by
  obtain ⟨a₀, ha₀⟩ := hAne
  have h1 := opSwap_transfer_eq_card ℱ hSingle sK op (A.card - 1) S (A.erase a₀) D
    (Finset.card_erase_of_mem ha₀) hDcard hDS
    (Finset.disjoint_of_subset_left (Finset.erase_subset a₀ A) hAS)
    (fun i hi => hopA i (Finset.mem_of_mem_erase hi)) hopD
  have ha₀not : a₀ ∉ (S \ D) ∪ A.erase a₀ := by
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, not_or]
    exact ⟨fun h => Finset.disjoint_left.mp hAS ha₀ h.1, fun h => h.1 rfl⟩
  have h2 := opStep_addSet ℱ sK ((S \ D) ∪ A.erase a₀) {a₀} op (hSingle a₀)
    (Finset.disjoint_singleton_left.mpr ha₀not) (by simpa using hopA a₀ ha₀)
  have hunion : ((S \ D) ∪ A.erase a₀) ∪ {a₀} = (S \ D) ∪ A := by
    ext x; by_cases hx : x = a₀ <;> simp [hx, ha₀]
  rw [hunion] at h2
  have h3 := opStep_subSet ℱ sK ((S \ D) ∪ A) A op hA Finset.subset_union_right hopA
  have hsdiff : ((S \ D) ∪ A) \ A = S \ D := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    by_cases hxA : x ∈ A
    · have hxS : x ∉ S := Finset.disjoint_left.mp hAS hxA
      simp [hxA, hxS]
    · simp [hxA]
  rw [hsdiff] at h3
  exact (h1.tail h2).tail h3

/-- Iterated `OpSwap` `A`-pump draining `t * (A.card - 1)` `free` elements from a subset `F ⊆ S`. -/
private lemma opSwap_pumpA_iter {k : ℕ} (ℱ : Finset (Finset (Fin k)))
    (A : Finset (Fin k)) (hA : A ∈ ℱ) (hAne : A.Nonempty)
    (hSingle : ∀ i : Fin k, ({i} : Finset (Fin k)) ∈ ℱ)
    (sK : Bool) (op : Fin k → OpKind) (hopA : ∀ i ∈ A, op i = .free) :
    ∀ t : ℕ, ∀ (S F : Finset (Fin k)), F ⊆ S → Disjoint A S →
      (∀ i ∈ F, op i = .free) → t * (A.card - 1) ≤ F.card →
      ∃ F' : Finset (Fin k), F' ⊆ F ∧ F'.card = F.card - t * (A.card - 1) ∧
        Relation.ReflTransGen (OpSwapStep ℱ)
          (mkOp sK false S op) (mkOp sK false ((S \ F) ∪ F') op) := by
  intro t
  induction t with
  | zero =>
    intro S F hFS _ _ _
    have heq : (S \ F) ∪ F = S := Finset.sdiff_union_of_subset hFS
    exact ⟨F, Finset.Subset.refl F, by simp, by rw [heq]⟩
  | succ t ih =>
    intro S F hFS hAS hopF hle
    have hle1 : A.card - 1 ≤ F.card := by
      have : A.card - 1 ≤ (t + 1) * (A.card - 1) := by nlinarith
      omega
    obtain ⟨D, hDF, hDcard⟩ := Finset.exists_subset_card_eq hle1
    have hDS : D ⊆ S := hDF.trans hFS
    have hpump := opSwap_pumpA ℱ A hA hAne hSingle sK op hopA S D hDS hAS hDcard
      (fun i hi => hopF i (hDF hi))
    have hF1sub : F \ D ⊆ S \ D := Finset.sdiff_subset_sdiff hFS (Finset.Subset.refl D)
    have hF1card : (F \ D).card = F.card - (A.card - 1) := by
      rw [Finset.card_sdiff_of_subset hDF, hDcard]
    have hle' : t * (A.card - 1) ≤ (F \ D).card := by
      rw [hF1card]; have : (t + 1) * (A.card - 1) = t * (A.card - 1) + (A.card - 1) := by ring
      omega
    obtain ⟨F', hF'sub, hF'card, hpath2⟩ := ih (S \ D) (F \ D) hF1sub
      (Finset.disjoint_of_subset_right Finset.sdiff_subset hAS)
      (fun i hi => hopF i (Finset.mem_sdiff.mp hi).1) hle'
    have hsetEq : ((S \ D) \ (F \ D)) ∪ F' = (S \ F) ∪ F' := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      by_cases hxD : x ∈ D
      · have hxF : x ∈ F := hDF hxD
        have hxF' : x ∉ F' := fun h => (Finset.mem_sdiff.mp (hF'sub h)).2 hxD
        simp [hxD, hxF, hxF']
      · simp [hxD]
    rw [hsetEq] at hpath2
    refine ⟨F', hF'sub.trans Finset.sdiff_subset, ?_, hpump.trans hpath2⟩
    rw [hF'card, hF1card]
    have : (t + 1) * (A.card - 1) = t * (A.card - 1) + (A.card - 1) := by ring
    omega

/-- Phase 1 helper: drain `R` from `S1` while moving `proj1` from `cur` through `R`, leaving
`leftFact` on `R ∪ {cur} \ {cur'}` and `proj1` on `cur'`. -/
private lemma opSwap_drain_to_leftFact {k : ℕ} (ℱ : Finset (Finset (Fin k)))
    (hSingle : ∀ i : Fin k, ({i} : Finset (Fin k)) ∈ ℱ) :
    ∀ R : Finset (Fin k), ∀ (cur : Fin k) (op : Fin k → OpKind),
      cur ∉ R → op cur = .proj1 → (∀ i ∈ R, op i = .free) →
      ∃ cur' : Fin k, cur' ∈ insert cur R ∧
        Relation.ReflTransGen (OpSwapStep ℱ) (mkOp false false R op)
          (mkOp false false ∅
            (fun i => if i = cur' then .proj1
              else if i ∈ insert cur R then .leftFact else op i)) := by
  intro R
  induction R using Finset.induction_on with
  | empty =>
    intro cur op _ hcur _
    refine ⟨cur, Finset.mem_singleton_self cur, ?_⟩
    have heq : (fun i => if i = cur then .proj1
        else if i ∈ insert cur (∅ : Finset (Fin k)) then .leftFact else op i) = op := by
      funext i; by_cases hi : i = cur
      · subst hi; simp [hcur]
      · simp [hi]
    rw [heq]
  | @insert x R hxR ih =>
    intro cur op hcur hcur_op hRfree
    have hcurx : cur ≠ x := fun h => hcur (h ▸ Finset.mem_insert_self x R)
    have hcurR : cur ∉ R := fun h => hcur (Finset.mem_insert_of_mem h)
    have h1 : OpSwapStep ℱ (mkOp false false (insert x R) op)
        (mkOp false true (insert x R) (Function.update op cur .leftFact)) :=
      OpSwapStep.swapP1L false (indB (insert x R)) op cur (hSingle cur) hcur_op
    have h2 : OpSwapStep ℱ (mkOp false true (insert x R) (Function.update op cur .leftFact))
        (mkOp false false R (Function.update op cur .leftFact)) := by
      have h := opStep_subSet ℱ false (insert x R) {x} (Function.update op cur .leftFact)
        (hSingle x) (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x R))
        (by intro i hi; rw [Finset.mem_singleton.mp hi]
            simp [Function.update, hcurx.symm, hRfree x (Finset.mem_insert_self x R)])
      have hs : insert x R \ {x} = R := by
        ext z; by_cases hz : z = x <;> simp [hz, hxR]
      rw [hs] at h; exact h
    have h3 : OpSwapStep ℱ (mkOp false false R (Function.update op cur .leftFact))
        (mkOp false false R (Function.update (Function.update op cur .leftFact) x .proj1)) :=
      OpSwapStep.insProj1 false false (indB R) (Function.update op cur .leftFact) x
        (by simp [indB, hxR]) (by simp [Function.update, hcurx.symm, hRfree x (Finset.mem_insert_self x R)])
    let op' := Function.update (Function.update op cur .leftFact) x .proj1
    obtain ⟨cur', hcur'_mem, htail⟩ := ih x op' hxR (by simp [op'])
      (fun i hi => by
        have hix : i ≠ x := fun h => hxR (h ▸ hi)
        have hic : i ≠ cur := fun h => hcurR (h ▸ hi)
        simp [op', Function.update, hix, hic, hRfree i (Finset.mem_insert_of_mem hi)])
    refine ⟨cur', ?_, (((Relation.ReflTransGen.single h1).tail h2).tail h3).trans ?_⟩
    · rcases Finset.mem_insert.mp hcur'_mem with h1' | hR'
      · rw [h1']; exact Finset.mem_insert_of_mem (Finset.mem_insert_self x R)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hR')
    · convert htail using 1
      dsimp only [mkOp]; congr 1
      funext i
      by_cases hi1 : i = cur'
      · simp [hi1]
      · by_cases hi2 : i = cur
        · rw [hi2]
          simp [op', Function.update, hcurx]
        · by_cases hi3 : i ∈ insert x R
          · simp [hi1, hi2, hi3]
          · have hix : i ≠ x := fun h => hi3 (h ▸ Finset.mem_insert_self x R)
            simp [hi1, hi2, hi3, op', Function.update, hix]

/-- Insert `proj2` on all elements of `Q` when `mask = univ`. -/
private lemma opSwap_insProj2_set {k : ℕ} (ℱ : Finset (Finset (Fin k)))
    (sK sW : Bool) :
    ∀ Q : Finset (Fin k), ∀ op : Fin k → OpKind,
      (∀ i ∈ Q, op i = .free) →
      Relation.ReflTransGen (OpSwapStep ℱ)
        (mkOp sK sW Finset.univ op)
        (mkOp sK sW Finset.univ (fun i => if i ∈ Q then .proj2 else op i)) := by
  intro Q
  induction Q using Finset.induction_on with
  | empty => intro op _; simp; exact Relation.ReflTransGen.refl
  | @insert x Q hxQ ih =>
    intro op hopQ
    have h1 : OpSwapStep ℱ (mkOp sK sW Finset.univ op)
        (mkOp sK sW Finset.univ (Function.update op x .proj2)) :=
      OpSwapStep.insProj2 sK sW (indB Finset.univ) op x (by simp [indB])
        (hopQ x (Finset.mem_insert_self x Q))
    have h2 := ih (Function.update op x .proj2) (fun i hi => by
      have hix : i ≠ x := fun h => hxQ (h ▸ hi)
      simp [Function.update, hix, hopQ i (Finset.mem_insert_of_mem hi)])
    refine (Relation.ReflTransGen.single h1).trans ?_
    convert h2 using 1
    dsimp only [mkOp]; congr 1
    funext i; by_cases hix : i = x
    · subst hix; simp [hxQ, Function.update]
    · by_cases hiQ : i ∈ Q <;> simp [hix, hiQ, Function.update]

/-- Remove `proj1` on all elements of `L` when `mask = ∅`. -/
private lemma opSwap_remProj1_set {k : ℕ} (ℱ : Finset (Finset (Fin k)))
    (sK sW : Bool) :
    ∀ L : Finset (Fin k), ∀ op : Fin k → OpKind,
      (∀ i ∈ L, op i = .proj1) →
      Relation.ReflTransGen (OpSwapStep ℱ)
        (mkOp sK sW ∅ op)
        (mkOp sK sW ∅ (fun i => if i ∈ L then .free else op i)) := by
  intro L
  induction L using Finset.induction_on with
  | empty => intro op _; simp; exact Relation.ReflTransGen.refl
  | @insert x L hxL ih =>
    intro op hopL
    have h1 : OpSwapStep ℱ (mkOp sK sW ∅ op)
        (mkOp sK sW ∅ (Function.update op x .free)) :=
      OpSwapStep.remProj1 sK sW (indB ∅) op x (by simp [indB])
        (hopL x (Finset.mem_insert_self x L))
    have h2 := ih (Function.update op x .free) (fun i hi => by
      have hix : i ≠ x := fun h => hxL (h ▸ hi)
      simp [Function.update, hix, hopL i (Finset.mem_insert_of_mem hi)])
    refine (Relation.ReflTransGen.single h1).trans ?_
    convert h2 using 1
    dsimp only [mkOp]; congr 1
    funext i; by_cases hix : i = x
    · subst hix; simp [hxL, Function.update]
    · by_cases hiL : i ∈ L <;> simp [hix, hiL, Function.update]

/-- Phase 2 helper: pair `X` (disjoint from `S`, all `free`) with `Y` (`leftFact → proj1` or
`proj2 → rightFact`) of equal cardinality, adding `X` to `S` while converting `Y`. -/
private lemma opSwap_pair_add_convert {k : ℕ} (ℱ : Finset (Finset (Fin k)))
    (hSingle : ∀ i : Fin k, ({i} : Finset (Fin k)) ∈ ℱ) (sK : Bool)
    (k₁ k₂ : OpKind) (hpair : (k₁ = .leftFact ∧ k₂ = .proj1) ∨ (k₁ = .proj2 ∧ k₂ = .rightFact)) :
    ∀ n : ℕ, ∀ (S X Y : Finset (Fin k)) (op : Fin k → OpKind),
      X.card = n → Y.card = n → Disjoint X S → Disjoint X Y →
      (∀ i ∈ X, op i = .free) → (∀ i ∈ Y, op i = k₁) →
      Relation.ReflTransGen (OpSwapStep ℱ)
        (mkOp sK false S op)
        (mkOp sK false (S ∪ X) (fun i => if i ∈ Y then k₂ else op i)) := by
  intro n
  induction n with
  | zero =>
    intro S X Y op hX hY _ _ _ _
    rw [Finset.card_eq_zero.mp hX, Finset.card_eq_zero.mp hY]; simp; exact Relation.ReflTransGen.refl
  | succ m ih =>
    intro S X Y op hX hY hXS hXY hopX hopY
    obtain ⟨x, hxX⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
    obtain ⟨y, hyY⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
    have hx_card : (X.erase x).card = m := by rw [Finset.card_erase_of_mem hxX, hX]; rfl
    have hy_card : (Y.erase y).card = m := by rw [Finset.card_erase_of_mem hyY, hY]; rfl
    have hxS : x ∉ S := Finset.disjoint_left.mp hXS hxX
    have h1 := opStep_addSet ℱ sK S {x} op (hSingle x)
      (Finset.disjoint_singleton_left.mpr hxS) (by simpa using hopX x hxX)
    have h2 : OpSwapStep ℱ (mkOp sK true (S ∪ {x}) op)
        (mkOp sK false (S ∪ {x}) (Function.update op y k₂)) := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact OpSwapStep.swapLP1 sK (indB (S ∪ {x})) op y (hSingle y) (hopY y hyY)
      · exact OpSwapStep.swapQ2R sK (indB (S ∪ {x})) op y (hSingle y) (hopY y hyY)
    have hXS' : Disjoint (X.erase x) (S ∪ {x}) := by
      rw [Finset.disjoint_left]; intro z hzX hzS
      rcases Finset.mem_union.mp hzS with hzS' | hzx
      · exact Finset.disjoint_left.mp hXS (Finset.mem_of_mem_erase hzX) hzS'
      · exact (Finset.mem_erase.mp hzX).1 (Finset.mem_singleton.mp hzx)
    have hXY' : Disjoint (X.erase x) (Y.erase y) :=
      Finset.disjoint_of_subset_left (Finset.erase_subset x X)
        (Finset.disjoint_of_subset_right (Finset.erase_subset y Y) hXY)
    have htail := ih (S ∪ {x}) (X.erase x) (Y.erase y) (Function.update op y k₂)
      hx_card hy_card hXS' hXY'
      (fun i hi => by
        have hiy : i ≠ y := fun h => Finset.disjoint_left.mp hXY (Finset.mem_of_mem_erase hi) (h ▸ hyY)
        simp [Function.update, hiy, hopX i (Finset.mem_of_mem_erase hi)])
      (fun i hi => by
        have hiy : i ≠ y := (Finset.mem_erase.mp hi).1
        simp [Function.update, hiy, hopY i (Finset.mem_of_mem_erase hi)])
    refine ((Relation.ReflTransGen.single h1).tail h2).trans ?_
    convert htail using 1
    dsimp only [mkOp]
    congr 1
    · congr 1; ext z; by_cases hzx : z = x
      · rw [hzx]; simp [hxX]
      · simp [hzx]
    · funext i; by_cases hiy : i = y
      · rw [hiy]; simp [hyY, Function.update]
      · by_cases hiY : i ∈ Y <;> simp [hiy, hiY, Function.update]

/-- Phase 4 helper: unwind `Q ⊆ S` of `rightFact` operators, removing `Q` from `S` and
restoring them to `free`! -/
private lemma opSwap_unwind_rightFact {k : ℕ} (ℱ : Finset (Finset (Fin k)))
    (hSingle : ∀ i : Fin k, ({i} : Finset (Fin k)) ∈ ℱ) (sK : Bool) :
    ∀ Q : Finset (Fin k), ∀ (S : Finset (Fin k)) (op : Fin k → OpKind),
      Q ⊆ S → (∀ i ∈ Q, op i = .rightFact) →
      Relation.ReflTransGen (OpSwapStep ℱ)
        (mkOp sK false S op)
        (mkOp sK false (S \ Q) (fun i => if i ∈ Q then .free else op i)) := by
  intro Q
  induction Q using Finset.induction_on with
  | empty => intro S op _ _; simp; exact Relation.ReflTransGen.refl
  | @insert x Q hxQ ih =>
    intro S op hQS hopQ
    have hxS : x ∈ S := hQS (Finset.mem_insert_self x Q)
    have h1 : OpSwapStep ℱ (mkOp sK false S op)
        (mkOp sK true S (Function.update op x .proj2)) :=
      OpSwapStep.swapRQ2 sK (indB S) op x (hSingle x) (hopQ x (Finset.mem_insert_self x Q))
    have h2 : OpSwapStep ℱ (mkOp sK true S (Function.update op x .proj2))
        (mkOp sK true S (Function.update op x .free)) := by
      have h := OpSwapStep.remProj2 (ℱ := ℱ) sK true (indB S) (Function.update op x .proj2) x
        (by simp [indB, hxS]) (by simp [Function.update])
      dsimp only [mkOp]
      simpa [Function.update_idem] using h
    have h3 := opStep_subSet ℱ sK S {x} (Function.update op x .free) (hSingle x)
      (Finset.singleton_subset_iff.mpr hxS) (by simp [Function.update])
    have hQS' : Q ⊆ S \ {x} := fun z hz =>
      Finset.mem_sdiff.mpr ⟨hQS (Finset.mem_insert_of_mem hz),
        by rw [Finset.mem_singleton]; exact fun h => hxQ (h ▸ hz)⟩
    have htail := ih (S \ {x}) (Function.update op x .free) hQS' (fun i hi => by
      have hix : i ≠ x := fun h => hxQ (h ▸ hi)
      simp [Function.update, hix, hopQ i (Finset.mem_insert_of_mem hi)])
    refine (((Relation.ReflTransGen.single h1).tail h2).tail h3).trans ?_
    convert htail using 1
    dsimp only [mkOp]
    congr 1
    · congr 1; ext z; by_cases hzx : z = x <;> simp [hzx]
    · funext i; by_cases hix : i = x
      · subst hix; simp [hxQ, Function.update]
      · by_cases hiQ : i ∈ Q <;> simp [hix, hiQ, Function.update]

/-- **HEADLINE GENERAL MULTI-ROUND `OpSwap` THEOREM (`diamond_1mk_PGIdentifiable_of_dvd_2k_sub_1`):**
For EVERY `k ≥ 3`, EVERY `3 ≤ m < k` with `(m - 1) ∣ (2 * k - 1)` and `3 * m < 2 * k + 2`,
and EVERY `ℱ` containing all singletons, **even JUST ONE `m`-set `A`**, and `univ`:
`diamondPremises k ℱ` is unconditionally `PGIdentifiable` via our 4-phase multi-round `OpSwap`
proof! -/
theorem diamond_1mk_PGIdentifiable_of_dvd_2k_sub_1 (k m : ℕ) (hk : 3 ≤ k) (hm3 : 3 ≤ m)
    (hmk : m < k) (hdvd : (m - 1) ∣ (2 * k - 1)) (h3m : 3 * m < 2 * k + 2)
    (ℱ : Finset (Finset (Fin k)))
    (A : Finset (Fin k)) (hAcard : A.card = m) (hA : A ∈ ℱ)
    (hSingle : ∀ i : Fin k, ({i} : Finset (Fin k)) ∈ ℱ)
    (hUniv : (Finset.univ : Finset (Fin k)) ∈ ℱ) :
    PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ := by
  let d := m - 1
  have hd2 : 2 ≤ d := by omega
  obtain ⟨q, h2k1⟩ := hdvd
  -- Since `2k - 1 = d * q` is odd, both `d` and `q` are odd!
  have hodd_prod : (d * q) % 2 = 1 := by rw [← h2k1]; omega
  have hd_odd : d % 2 = 1 := by
    by_contra h
    have hd_even : d % 2 = 0 := by omega
    have : (d * q) % 2 = 0 := by rw [Nat.mul_mod, hd_even]; simp
    omega
  have hq_odd : q % 2 = 1 := by
    by_contra h
    have hq_even : q % 2 = 0 := by omega
    have : (d * q) % 2 = 0 := by rw [Nat.mul_mod, hq_even]; simp
    omega
  let r := (d - 1) / 2
  have hd_eq : d = 2 * r + 1 := by omega
  have hr1 : 1 ≤ r := by omega
  have hm_eq : m = 2 * r + 2 := by omega
  have hq5 : 5 ≤ q := by
    have hlt : 3 * d < d * q := by rw [← h2k1]; dsimp only [d]; omega
    have hq4 : 4 ≤ q := by nlinarith
    omega
  let u := (q - 1) / 2
  have hq_eq : q = 2 * u + 1 := by omega
  have hu2 : 2 ≤ u := by omega
  have hk_eq : k = u * d + r + 1 := by
    have h1 : 2 * k - 1 = d * (2 * u + 1) := by rw [h2k1, hq_eq]
    have h2 : d * (2 * u + 1) = 2 * (u * d) + (2 * r + 1) := by
      calc d * (2 * u + 1) = 2 * (u * d) + d := by ring
        _ = 2 * (u * d) + (2 * r + 1) := by rw [hd_eq]
    omega
  -- Partition `Finset.univ` into `A` (card `m = 2r + 2`) and `B = univ \ A` (card `(u - 1) * d + r`).
  let B : Finset (Fin k) := Finset.univ \ A
  have hBcard : B.card = (u - 1) * d + r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin, hAcard]
    have : u * d = (u - 1) * d + d := by
      have hu' : u = (u - 1) + 1 := by omega
      calc u * d = ((u - 1) + 1) * d := by rw [← hu']
        _ = (u - 1) * d + d := by ring
    omega
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hABdisj : Disjoint A B := Finset.disjoint_sdiff
  refine diamond_PGIdentifiable_of_OpSwap (by omega) ℱ ?_
  -- Phase 1: `(false, false, ∅, free) →* (false, false, ∅, op1)`
  have hStep01 : OpSwapStep ℱ (mkOp false false ∅ (fun _ => .free))
      (mkOp false true Finset.univ (fun _ => .free)) := by
    simpa using opStep_addSet ℱ false ∅ Finset.univ (fun _ => .free) hUniv
      (Finset.disjoint_empty_right _) (fun _ _ => rfl)
  have hStep12 : OpSwapStep ℱ (mkOp false true Finset.univ (fun _ => .free))
      (mkOp false false B (fun _ => .free)) :=
    opStep_subSet ℱ false Finset.univ A (fun _ => .free) hA (Finset.subset_univ A) (fun _ _ => rfl)
  have hle_p1 : (u - 1) * (A.card - 1) ≤ B.card := by rw [hBcard, hAcard]; dsimp only [d]; omega
  obtain ⟨Br, hBr_sub, hBr_card, hp1_pump⟩ :=
    opSwap_pumpA_iter ℱ A hA hAne hSingle false (fun _ => .free) (fun _ _ => rfl)
      (u - 1) B B (Finset.Subset.refl B) hABdisj (fun _ _ => rfl) hle_p1
  rw [Finset.sdiff_self, Finset.empty_union] at hp1_pump
  have hBr_eq : Br.card = r := by rw [hBr_card, hBcard, hAcard]; dsimp only [d]; omega
  have hBdiff_card : (B \ Br).card = (u - 1) * d := by
    rw [Finset.card_sdiff_of_subset hBr_sub, hBcard, hBr_eq]; omega
  have hBdiff_ne : (B \ Br).Nonempty := Finset.card_pos.mp (by
    rw [hBdiff_card]; exact Nat.mul_pos (by omega) (by omega))
  obtain ⟨p₀, hp₀_mem⟩ := hBdiff_ne
  have hp₀B : p₀ ∈ B := (Finset.mem_sdiff.mp hp₀_mem).1
  have hp₀notBr : p₀ ∉ Br := (Finset.mem_sdiff.mp hp₀_mem).2
  have hInsP0 : OpSwapStep ℱ (mkOp false false Br (fun _ => .free))
      (mkOp false false Br (Function.update (fun _ => .free) p₀ .proj1)) :=
    OpSwapStep.insProj1 false false (indB Br) (fun _ => .free) p₀
      (by simp [indB, hp₀notBr]) rfl
  obtain ⟨cur, hcur_mem, hDrain⟩ := opSwap_drain_to_leftFact ℱ hSingle Br p₀
    (Function.update (fun _ => .free) p₀ .proj1) hp₀notBr (by simp [Function.update])
    (fun i hi => by
      have hip : i ≠ p₀ := fun h => hp₀notBr (h ▸ hi)
      simp [Function.update, hip])
  let Lset : Finset (Fin k) := insert p₀ Br
  have hLset_sub : Lset ⊆ B := Finset.insert_subset hp₀B hBr_sub
  have hLset_card : Lset.card = r + 1 := by rw [Finset.card_insert_of_notMem hp₀notBr, hBr_eq]
  let op1 : Fin k → OpKind := fun i =>
    if i = cur then .proj1 else if i ∈ Lset then .leftFact else .free
  have hop1_eq : (fun i : Fin k => if i = cur then OpKind.proj1
      else if i ∈ insert p₀ Br then OpKind.leftFact
      else Function.update (fun _ => OpKind.free) p₀ OpKind.proj1 i) = op1 := by
    funext i
    by_cases h1 : i = cur
    · simp [op1, h1]
    · by_cases h2 : i ∈ Lset
      · have h2' : i ∈ insert p₀ Br := h2
        simp [op1, h1, h2, h2']
      · have h2' : i ∉ insert p₀ Br := h2
        have hip : i ≠ p₀ := fun h => h2 (h ▸ Finset.mem_insert_self p₀ Br)
        simp [op1, h1, h2, h2', Function.update, hip]
  rw [hop1_eq] at hDrain
  have hPhase1 : Relation.ReflTransGen (OpSwapStep ℱ)
      (mkOp false false ∅ (fun _ => .free)) (mkOp false false ∅ op1) :=
    (((Relation.ReflTransGen.single hStep01).tail hStep12).trans hp1_pump).trans
      ((Relation.ReflTransGen.single hInsP0).trans hDrain)
  -- Phase 2: `K1→K2`, insert `r` copies of `proj2` on `Qset ⊆ B \ Lset`, `cur: proj1 → leftFact`,
  -- `swapSet A`, drain `A` (`2r + 2 = (r + 1) + r + 1`) to reach `(true, true, univ, op4)`!
  have hK12 : OpSwapStep ℱ (mkOp false false ∅ op1) (mkOp true false Finset.univ op1) := by
    simpa [mkOp, indB_empty, indB_univ] using OpSwapStep.swapK12 (ℱ := ℱ) false op1
  have hBL_card : (B \ Lset).card = (u - 1) * d - 1 := by
    rw [Finset.card_sdiff_of_subset hLset_sub, hBcard, hLset_card]; omega
  have hr_le_BL : r ≤ (B \ Lset).card := by
    rw [hBL_card]; have : 1 * d ≤ (u - 1) * d := Nat.mul_le_mul_right d (by omega); omega
  obtain ⟨Qset, hQsub, hQcard⟩ := Finset.exists_subset_card_eq hr_le_BL
  have hQB : Qset ⊆ B := hQsub.trans Finset.sdiff_subset
  have hQL_disj : Disjoint Qset Lset :=
    Finset.disjoint_of_subset_left hQsub Finset.sdiff_disjoint
  have hop1_Q : ∀ i ∈ Qset, op1 i = .free := fun i hi => by
    have hinotL : i ∉ Lset := Finset.disjoint_left.mp hQL_disj hi
    have hinotc : i ≠ cur := fun h => hinotL (h ▸ hcur_mem)
    simp [op1, hinotL, hinotc]
  have hInsQ := opSwap_insProj2_set ℱ true false Qset op1 hop1_Q
  let op2 : Fin k → OpKind := fun i => if i ∈ Qset then .proj2 else op1 i
  have hop2_cur : op2 cur = .proj1 := by
    have hcnotQ : cur ∉ Qset := Finset.disjoint_right.mp hQL_disj hcur_mem
    simp [op2, op1, hcnotQ]
  have hCurL : OpSwapStep ℱ (mkOp true false Finset.univ op2)
      (mkOp true true Finset.univ (Function.update op2 cur .leftFact)) :=
    OpSwapStep.swapP1L true (indB Finset.univ) op2 cur (hSingle cur) hop2_cur
  let op3 : Fin k → OpKind := fun i =>
    if i ∈ Qset then .proj2 else if i ∈ Lset then .leftFact else .free
  have hop3_eq : Function.update op2 cur .leftFact = op3 := by
    funext i
    by_cases h1 : i = cur
    · rw [h1]
      have hcnotQ : cur ∉ Qset := Finset.disjoint_right.mp hQL_disj hcur_mem
      have hcL : cur ∈ Lset := hcur_mem
      simp [op3, Function.update, hcnotQ, hcL]
    · simp [op2, op1, op3, Function.update, h1]
  rw [hop3_eq] at hCurL
  have hop3_A : ∀ i ∈ A, op3 i = .free := fun i hiA => by
    have hinotB : i ∉ B := Finset.disjoint_left.mp hABdisj hiA
    have hinotQ : i ∉ Qset := fun h => hinotB (hQB h)
    have hinotL : i ∉ Lset := fun h => hinotB (hLset_sub h)
    simp [op3, hinotQ, hinotL]
  have hSwapA2 : OpSwapStep ℱ (mkOp true true Finset.univ op3) (mkOp true false B op3) :=
    opStep_subSet ℱ true Finset.univ A op3 hA (Finset.subset_univ A) hop3_A
  -- Partition `A` (card `2r + 2`) into `A_L` (card `r + 1`), `A_Q` (card `r`), `{a_last}` (card `1`)!
  obtain ⟨AL, hAL_sub, hAL_card⟩ :=
    Finset.exists_subset_card_eq (s := A) (n := r + 1) (by omega)
  have hAdiff_card : (A \ AL).card = r + 1 := by
    rw [Finset.card_sdiff_of_subset hAL_sub, hAcard, hAL_card]; omega
  obtain ⟨AQ, hAQ_sub, hAQ_card⟩ :=
    Finset.exists_subset_card_eq (s := A \ AL) (n := r) (by omega)
  have hAlast_card : ((A \ AL) \ AQ).card = 1 := by
    rw [Finset.card_sdiff_of_subset hAQ_sub, hAdiff_card, hAQ_card]; omega
  obtain ⟨a_last, ha_last_eq⟩ := Finset.card_eq_one.mp hAlast_card
  have ha_last_mem : a_last ∈ (A \ AL) \ AQ := by rw [ha_last_eq]; simp
  have ha_last_A : a_last ∈ A := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha_last_mem).1).1
  have ha_last_notAL : a_last ∉ AL := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha_last_mem).1).2
  have ha_last_notAQ : a_last ∉ AQ := (Finset.mem_sdiff.mp ha_last_mem).2
  have hAL_B : Disjoint AL B := Finset.disjoint_of_subset_left hAL_sub hABdisj
  have hAL_L : Disjoint AL Lset := Finset.disjoint_of_subset_right hLset_sub hAL_B
  have hPairL := opSwap_pair_add_convert ℱ hSingle true .leftFact .proj1 (Or.inl ⟨rfl, rfl⟩)
    (r + 1) B AL Lset op3 hAL_card hLset_card hAL_B hAL_L
    (fun i hi => hop3_A i (hAL_sub hi))
    (fun i hi => by
      have hinotQ : i ∉ Qset := Finset.disjoint_right.mp hQL_disj hi
      simp [op3, hi, hinotQ])
  let op3b : Fin k → OpKind := fun i => if i ∈ Lset then .proj1 else op3 i
  have hAQ_subA : AQ ⊆ A := hAQ_sub.trans Finset.sdiff_subset
  have hAQ_disj_BAL : Disjoint AQ (B ∪ AL) := by
    rw [Finset.disjoint_union_right]
    exact ⟨Finset.disjoint_of_subset_left hAQ_subA hABdisj,
      Finset.disjoint_of_subset_left hAQ_sub Finset.sdiff_disjoint⟩
  have hAQ_disj_Q : Disjoint AQ Qset :=
    Finset.disjoint_of_subset_right hQB (Finset.disjoint_of_subset_left hAQ_subA hABdisj)
  have hPairQ := opSwap_pair_add_convert ℱ hSingle true .proj2 .rightFact (Or.inr ⟨rfl, rfl⟩)
    r (B ∪ AL) AQ Qset op3b hAQ_card hQcard hAQ_disj_BAL hAQ_disj_Q
    (fun i hi => by
      have hiA : i ∈ A := hAQ_subA hi
      have hinotL : i ∉ Lset := fun h => Finset.disjoint_left.mp hABdisj hiA (hLset_sub h)
      simp [op3b, hinotL, hop3_A i hiA])
    (fun i hi => by
      have hinotL : i ∉ Lset := Finset.disjoint_left.mp hQL_disj hi
      simp [op3b, hinotL, op3, hi])
  let op4 : Fin k → OpKind := fun i =>
    if i ∈ Qset then .rightFact else if i ∈ Lset then .proj1 else .free
  have hop4_eq : (fun i => if i ∈ Qset then .rightFact else op3b i) = op4 := by
    funext i
    by_cases h1 : i ∈ Qset
    · simp [op4, h1]
    · by_cases h2 : i ∈ Lset <;> simp [op4, op3b, op3, h1, h2]
  rw [hop4_eq] at hPairQ
  have ha_last_not : a_last ∉ (B ∪ AL) ∪ AQ := by
    simp only [Finset.mem_union, not_or]
    exact ⟨⟨Finset.disjoint_left.mp hABdisj ha_last_A, ha_last_notAL⟩, ha_last_notAQ⟩
  have hop4_last : op4 a_last = .free := by
    have hinotB : a_last ∉ B := Finset.disjoint_left.mp hABdisj ha_last_A
    have hnotQ : a_last ∉ Qset := fun h => hinotB (hQB h)
    have hnotL : a_last ∉ Lset := fun h => hinotB (hLset_sub h)
    simp [op4, hnotQ, hnotL]
  have hAddLast := opStep_addSet ℱ true ((B ∪ AL) ∪ AQ) {a_last} op4 (hSingle a_last)
    (Finset.disjoint_singleton_left.mpr ha_last_not) (by simpa using hop4_last)
  have huniv_eq : ((B ∪ AL) ∪ AQ) ∪ {a_last} = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_univ, iff_true]
    by_cases hxA : x ∈ A
    · by_cases hxAL : x ∈ AL
      · exact Or.inl (Or.inl (Or.inr hxAL))
      · by_cases hxAQ : x ∈ AQ
        · exact Or.inl (Or.inr hxAQ)
        · have hxmem : x ∈ (A \ AL) \ AQ :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxA, hxAL⟩, hxAQ⟩
          rw [ha_last_eq, Finset.mem_singleton] at hxmem
          exact Or.inr hxmem
    · exact Or.inl (Or.inl (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxA⟩)))
  rw [huniv_eq] at hAddLast
  have hPhase2 : Relation.ReflTransGen (OpSwapStep ℱ)
      (mkOp false false ∅ op1) (mkOp true true Finset.univ op4) :=
    ((((Relation.ReflTransGen.single hK12).trans hInsQ).tail hCurL).tail hSwapA2).trans
      ((hPairL.trans hPairQ).tail hAddLast)
  -- Phase 3: `K2→K1`, remove all `proj1` on `Lset`, `K1→K2` → `(true, true, univ, op5)`!
  have hK21 : OpSwapStep ℱ (mkOp true true Finset.univ op4) (mkOp false true ∅ op4) := by
    simpa [mkOp, indB_empty, indB_univ] using OpSwapStep.swapK21 (ℱ := ℱ) true op4
  have hRemL := opSwap_remProj1_set ℱ false true Lset op4 (fun i hi => by
    have hinotQ : i ∉ Qset := Finset.disjoint_right.mp hQL_disj hi
    simp [op4, hi, hinotQ])
  let op5 : Fin k → OpKind := fun i => if i ∈ Qset then .rightFact else .free
  have hop5_eq : (fun i => if i ∈ Lset then .free else op4 i) = op5 := by
    funext i
    by_cases h1 : i ∈ Qset
    · have hinotL : i ∉ Lset := Finset.disjoint_left.mp hQL_disj h1
      simp [op4, op5, h1, hinotL]
    · by_cases h2 : i ∈ Lset <;> simp [op4, op5, h1, h2]
  rw [hop5_eq] at hRemL
  have hK12b : OpSwapStep ℱ (mkOp false true ∅ op5) (mkOp true true Finset.univ op5) := by
    simpa [mkOp, indB_empty, indB_univ] using OpSwapStep.swapK12 (ℱ := ℱ) true op5
  have hPhase3 : Relation.ReflTransGen (OpSwapStep ℱ)
      (mkOp true true Finset.univ op4) (mkOp true true Finset.univ op5) :=
    ((Relation.ReflTransGen.single hK21).trans hRemL).tail hK12b
  -- Phase 4: `swapSet A`, unwind `r - 1` of `Qset`, pump `(u - 2)` times on `B \ Qset`,
  -- unwind last `q_last`, drain final `m` elements of `B` into `A`, `swapSet A`, `swapSet univ`!
  have hop5_A : ∀ i ∈ A, op5 i = .free := fun i hiA => by
    have hinotQ : i ∉ Qset := fun h => Finset.disjoint_left.mp hABdisj hiA (hQB h)
    simp [op5, hinotQ]
  have hSwapA4 : OpSwapStep ℱ (mkOp true true Finset.univ op5) (mkOp true false B op5) :=
    opStep_subSet ℱ true Finset.univ A op5 hA (Finset.subset_univ A) hop5_A
  have hQne : Qset.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨q_last, hqlast_mem⟩ := hQne
  let Qinit : Finset (Fin k) := Qset.erase q_last
  have hQinit_sub : Qinit ⊆ B := (Finset.erase_subset q_last Qset).trans hQB
  have hUnwind := opSwap_unwind_rightFact ℱ hSingle true Qinit B op5 hQinit_sub
    (fun i hi => by simp [op5, Finset.mem_of_mem_erase hi])
  let op6 : Fin k → OpKind := fun i => if i = q_last then .rightFact else .free
  have hop6_eq : (fun i => if i ∈ Qinit then .free else op5 i) = op6 := by
    funext i
    by_cases h1 : i = q_last
    · subst h1; simp [op5, op6, Qinit, hqlast_mem]
    · by_cases h2 : i ∈ Qset <;> simp [op5, op6, Qinit, h1, h2]
  rw [hop6_eq] at hUnwind
  let Bfree : Finset (Fin k) := B \ Qset
  have hBfree_sub : Bfree ⊆ B \ Qinit := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1,
      fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_of_mem_erase h)⟩
  have hBfree_card : Bfree.card = (u - 1) * d := by
    rw [Finset.card_sdiff_of_subset hQB, hBcard, hQcard]; omega
  have hop6_A : ∀ i ∈ A, op6 i = .free := fun i hiA => by
    have hne : i ≠ q_last := fun h => Finset.disjoint_left.mp hABdisj hiA (h ▸ hQB hqlast_mem)
    simp [op6, hne]
  have hop6_Bfree : ∀ i ∈ Bfree, op6 i = .free := fun i hi => by
    have hne : i ≠ q_last := fun h => (Finset.mem_sdiff.mp hi).2 (h ▸ hqlast_mem)
    simp [op6, hne]
  have hle_p4 : (u - 2) * (A.card - 1) ≤ Bfree.card := by
    rw [hBfree_card, hAcard]; exact Nat.mul_le_mul_right d (by omega)
  obtain ⟨Frem, hFrem_sub, hFrem_card, hp4_pump⟩ :=
    opSwap_pumpA_iter ℱ A hA hAne hSingle true op6 hop6_A (u - 2) (B \ Qinit) Bfree
      hBfree_sub (Finset.disjoint_of_subset_right Finset.sdiff_subset hABdisj) hop6_Bfree hle_p4
  have hFrem_eq : Frem.card = d := by
    rw [hFrem_card, hBfree_card, hAcard]
    have hsplit : (u - 1) * d = (u - 2) * d + d := by
      have hu' : u - 1 = (u - 2) + 1 := by omega
      calc (u - 1) * d = ((u - 2) + 1) * d := by rw [← hu']
        _ = (u - 2) * d + d := by ring
    dsimp only [d] at hsplit ⊢
    omega
  have hsdiff_q : (B \ Qinit) \ Bfree = {q_last} := by
    ext x
    simp only [Bfree, Qinit, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hxB, hnot⟩, hnot2⟩
      have hxQ : x ∈ Qset := by by_contra hn; exact hnot2 ⟨hxB, hn⟩
      by_contra hne
      exact hnot ⟨hne, hxQ⟩
    · rintro rfl
      exact ⟨⟨hQB hqlast_mem, fun h => h.1 rfl⟩, fun h => h.2 hqlast_mem⟩
  rw [hsdiff_q] at hp4_pump
  have hqlast_notFrem : q_last ∉ Frem := fun h => (Finset.mem_sdiff.mp (hFrem_sub h)).2 hqlast_mem
  have hRQ_last : OpSwapStep ℱ (mkOp true false ({q_last} ∪ Frem) op6)
      (mkOp true true ({q_last} ∪ Frem) (Function.update op6 q_last .proj2)) :=
    OpSwapStep.swapRQ2 true (indB ({q_last} ∪ Frem)) op6 q_last (hSingle q_last) (by simp [op6])
  have hRemQ_last : OpSwapStep ℱ (mkOp true true ({q_last} ∪ Frem) (Function.update op6 q_last .proj2))
      (mkOp true true ({q_last} ∪ Frem) (fun _ => .free)) := by
    have h := OpSwapStep.remProj2 (ℱ := ℱ) true true (indB ({q_last} ∪ Frem))
      (Function.update op6 q_last .proj2) q_last (by simp [indB]) (by simp [Function.update])
    convert h using 1
    dsimp only [mkOp]; congr 1
    funext i; by_cases h1 : i = q_last <;> simp [op6, Function.update, h1]
  have hLastSet_card : ({q_last} ∪ Frem).card = m := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.mpr hqlast_notFrem),
      Finset.card_singleton, hFrem_eq]; omega
  have hLastSet_disj : Disjoint A ({q_last} ∪ Frem) := by
    rw [Finset.disjoint_union_right]
    exact ⟨Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp hABdisj (hQB hqlast_mem)),
      Finset.disjoint_of_subset_right (hFrem_sub.trans Finset.sdiff_subset) hABdisj⟩
  have hDrainLast := opSwap_transfer_eq_card_true ℱ hSingle true (fun _ => .free) m
    ({q_last} ∪ Frem) A ({q_last} ∪ Frem) hAcard hLastSet_card
    (Finset.Subset.refl _) hLastSet_disj (fun _ _ => rfl) (fun _ _ => rfl)
  rw [Finset.sdiff_self, Finset.empty_union] at hDrainLast
  have hSubA_end : OpSwapStep ℱ (mkOp true true A (fun _ => .free))
      (mkOp true false ∅ (fun _ => .free)) := by
    simpa [Finset.sdiff_self] using
      opStep_subSet ℱ true A A (fun _ => .free) hA (Finset.Subset.refl A) (fun _ _ => rfl)
  have hAddU_end : OpSwapStep ℱ (mkOp true false ∅ (fun _ => .free))
      (mkOp true true Finset.univ (fun _ => .free)) := by
    simpa using opStep_addSet ℱ true ∅ Finset.univ (fun _ => .free) hUniv
      (Finset.disjoint_empty_right _) (fun _ _ => rfl)
  have hPhase4 : Relation.ReflTransGen (OpSwapStep ℱ)
      (mkOp true true Finset.univ op5) (mkOp true true Finset.univ (fun _ => .free)) :=
    ((((((Relation.ReflTransGen.single hSwapA4).trans hUnwind).trans hp4_pump).tail hRQ_last).tail
      hRemQ_last).trans hDrainLast).tail hSubA_end |>.tail hAddU_end
  have hAll := ((hPhase1.trans hPhase2).trans hPhase3).trans hPhase4
  simpa [mkOp, indB_empty, indB_univ] using hAll

/-- **GRAND HEADLINE THEOREM — Complete Exact `{1, m, k}` Arithmetic Dichotomy for ALL
`k ≥ 3, 2 ≤ m < k` (`diamond_1mk_PGIdentifiable_iff`):**
For EVERY `k ≥ 3`, EVERY `2 ≤ m < k`, and EVERY premise hypergraph `ℱ` on `Fin k` containing all
singletons, at least one `m`-set `A`, and `univ`, and containing ONLY sets of cardinality `1, m, k`:
`PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ ↔`
`(m - 1) ∣ k ∨ ((m - 1) ∣ (2 * k - 1) ∧ 3 * m < 2 * k + 2)`!

Simultaneously sharp at BOTH extremes:
- Every positive case holds with **ONLY ONE `m`-set `A`**!
- Every negative case fails even with **ALL `C(k, m)` `m`-sets**! -/
theorem diamond_1mk_PGIdentifiable_iff (k m : ℕ) (hk : 3 ≤ k) (hm2 : 2 ≤ m) (hmk : m < k)
    (ℱ : Finset (Finset (Fin k)))
    (A : Finset (Fin k)) (hAcard : A.card = m) (hA : A ∈ ℱ)
    (hSingle : ∀ i : Fin k, ({i} : Finset (Fin k)) ∈ ℱ)
    (hUniv : (Finset.univ : Finset (Fin k)) ∈ ℱ)
    (hSub : ∀ S ∈ ℱ, S.card = 1 ∨ S.card = m ∨ S.card = k) :
    PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ ↔
      (m - 1) ∣ k ∨ ((m - 1) ∣ (2 * k - 1) ∧ 3 * m < 2 * k + 2) := by
  constructor
  · intro hid
    by_contra hneg
    push Not at hneg
    rcases hneg with ⟨hnd1, hrest⟩
    have hd2 : 2 ≤ m - 1 := by
      by_contra hlt
      have hm_eq : m - 1 = 1 := by omega
      exact hnd1 (by rw [hm_eq]; exact one_dvd k)
    by_cases hd2k1 : (m - 1) ∣ (2 * k - 1)
    · have h3m : 2 * k + 2 ≤ 3 * m := hrest hd2k1
      exact diamond_large_m_univ_not_PGIdentifiable k m hmk h3m ℱ hSub hid
    · refine diamond_mod_univ_not_PGIdentifiable k (m - 1) (by omega) hd2 hnd1 hd2k1 ℱ ?_ hid
      intro S hS
      rcases hSub S hS with h1 | hmS | hkS
      · exact Or.inl (by rw [h1])
      · refine Or.inl ?_
        rw [hmS]
        have hm_mod : m % (m - 1) = ((m - 1) + 1) % (m - 1) := by congr 1; omega
        rw [hm_mod, Nat.add_mod_left]
      · exact Or.inr hkS
  · rintro (hdvd_k | ⟨hdvd_2k1, h3m⟩)
    · exact diamond_1mk_PGIdentifiable_of_dvd_k k m hk hm2 hmk hdvd_k ℱ A hAcard hA hSingle hUniv
    · by_cases hm3 : 3 ≤ m
      · exact diamond_1mk_PGIdentifiable_of_dvd_2k_sub_1 k m hk hm3 hmk hdvd_2k1 h3m
          ℱ A hAcard hA hSingle hUniv
      · have hm_eq : m = 2 := by omega
        subst hm_eq
        exact diamond_1mk_PGIdentifiable_of_dvd_k k 2 hk (by omega) hmk (by simp)
          ℱ A hAcard hA hSingle hUniv

/-- **Headline Resolution of `k = 8, m = 4` (Single 4-Set `{0,1,2,3}`):** -/
theorem diamond8_148_single_PGIdentifiable :
    let ℱ : Finset (Finset (Fin 8)) :=
      (Finset.univ.image (fun i : Fin 8 => ({i} : Finset (Fin 8)))) ∪
      {{0, 1, 2, 3}, Finset.univ}
    PGIdentifiable (diamondGraph 8) (diamondPremises 8 ℱ) {vE 8} ∅ := by
  intro ℱ
  exact diamond_1mk_PGIdentifiable_of_dvd_2k_sub_1 8 4 (by omega) (by omega) (by omega)
    ⟨5, by norm_num⟩ (by omega) ℱ {0, 1, 2, 3} (by decide) (by decide)
    (fun i => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
    (by decide)

/-- **Headline Resolution of `k = 8, m = 4` (ALL 4-Sets):** -/
theorem diamond8_148_all_PGIdentifiable :
    let ℱ : Finset (Finset (Fin 8)) :=
      (Finset.univ : Finset (Finset (Fin 8))).filter
        (fun S => S.card = 1 ∨ S.card = 4 ∨ S.card = 8)
    PGIdentifiable (diamondGraph 8) (diamondPremises 8 ℱ) {vE 8} ∅ := by
  intro ℱ
  exact diamond_1mk_PGIdentifiable_of_dvd_2k_sub_1 8 4 (by omega) (by omega) (by omega)
    ⟨5, by norm_num⟩ (by omega) ℱ {0, 1, 2, 3} (by decide)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl (by decide))⟩)
    (fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.card_singleton i)⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr (by simp))⟩)

/-- **Headline Resolution of `k = 11, m = 4` (Single 4-Set):** -/
theorem diamond11_1411_single_PGIdentifiable :
    let ℱ : Finset (Finset (Fin 11)) :=
      (Finset.univ.image (fun i : Fin 11 => ({i} : Finset (Fin 11)))) ∪
      {{0, 1, 2, 3}, Finset.univ}
    PGIdentifiable (diamondGraph 11) (diamondPremises 11 ℱ) {vE 11} ∅ := by
  intro ℱ
  exact diamond_1mk_PGIdentifiable_of_dvd_2k_sub_1 11 4 (by omega) (by omega) (by omega)
    ⟨7, by norm_num⟩ (by omega) ℱ {0, 1, 2, 3} (by decide) (by decide)
    (fun i => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
    (by decide)

/-- **Headline Resolution of `k = 13, m = 6` (Single 6-Set):** -/
theorem diamond13_1613_single_PGIdentifiable :
    let ℱ : Finset (Finset (Fin 13)) :=
      (Finset.univ.image (fun i : Fin 13 => ({i} : Finset (Fin 13)))) ∪
      {{0, 1, 2, 3, 4, 5}, Finset.univ}
    PGIdentifiable (diamondGraph 13) (diamondPremises 13 ℱ) {vE 13} ∅ := by
  intro ℱ
  exact diamond_1mk_PGIdentifiable_of_dvd_2k_sub_1 13 6 (by omega) (by omega) (by omega)
    ⟨5, by norm_num⟩ (by omega) ℱ {0, 1, 2, 3, 4, 5} (by decide) (by decide)
    (fun i => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
    (by decide)

end ArithmeticDichotomy1mk

/-! ### Part 3: 100.00% (`1,992 / 1,992`) Resolution of ALL Arbitrary `k = 4` Diamond Hypergraphs -/

section ArbitraryK4Complete

/-- **Monotonicity of Diamond Non-Identifiability (`diamond_not_PGIdentifiable_mono`):**
If `ℱ₁ ⊆ ℱ₂` and `ℱ₂` fails to identify `P(E)`, then `ℱ₁` also fails to identify `P(E)`. -/
theorem diamond_not_PGIdentifiable_mono {k : ℕ} (hk : 1 ≤ k)
    {ℱ₁ ℱ₂ : Finset (Finset (Fin k))} (hsub : ℱ₁ ⊆ ℱ₂)
    (hnot : ¬ PGIdentifiable (diamondGraph k) (diamondPremises k ℱ₂) {vE k} ∅) :
    ¬ PGIdentifiable (diamondGraph k) (diamondPremises k ℱ₁) {vE k} ∅ := by
  intro hid₁
  apply hnot
  rw [diamond_PGIdentifiable_iff_signedTensorID hk ℱ₂]
  rw [diamond_PGIdentifiable_iff_signedTensorID hk ℱ₁] at hid₁
  intro I_A _ _ I _ _ p₁ p₂ B₁ B₂ W₁ W₂ hK hX
  exact hid₁ I_A I p₁ p₂ B₁ B₂ W₁ W₂ hK (fun S hS => hX S (hsub hS))

/-- Dimension vector for a 4-branch diamond witness. -/
private abbrev dims4 (d0 d1 d2 d3 : ℕ) : Fin 4 → ℕ
  | 0 => d0
  | 1 => d1
  | 2 => d2
  | 3 => d3

/-- Generic 4-branch signed-integer twin helper: lifts integer `(p, B, W)` directly to
`¬ PGIdentifiable (diamondGraph 4) (diamondPremises 4 ℱ) {vE 4} ∅`. -/
private def intB4 {dA d0 d1 d2 d3 : ℕ}
    (B0 : Fin dA → Fin d0 → ℤ) (B1 : Fin dA → Fin d1 → ℤ)
    (B2 : Fin dA → Fin d2 → ℤ) (B3 : Fin dA → Fin d3 → ℤ) :
    ∀ i : Fin 4, Fin dA → Fin (dims4 d0 d1 d2 d3 i) → ℝ
  | 0, a, b => (B0 a b : ℝ)
  | 1, a, b => (B1 a b : ℝ)
  | 2, a, b => (B2 a b : ℝ)
  | 3, a, b => (B3 a b : ℝ)

private def intW4 {d0 d1 d2 d3 : ℕ} (W : Fin d0 → Fin d1 → Fin d2 → Fin d3 → ℤ) :
    (∀ i : Fin 4, Fin (dims4 d0 d1 d2 d3 i)) → ℝ :=
  fun b => (W (b 0) (b 1) (b 2) (b 3) : ℝ)

/-- Evaluate `signedK` of an integer 4-branch tensor. -/
private lemma signedK_int4 {dA d0 d1 d2 d3 : ℕ}
    (p : Fin dA → ℤ)
    (B0 : Fin dA → Fin d0 → ℤ) (B1 : Fin dA → Fin d1 → ℤ)
    (B2 : Fin dA → Fin d2 → ℤ) (B3 : Fin dA → Fin d3 → ℤ)
    (b : ∀ i : Fin 4, Fin (dims4 d0 d1 d2 d3 i)) :
    signedK (fun a => (p a : ℝ)) (intB4 B0 B1 B2 B3) b =
    ((∑ a : Fin dA, p a * (B0 a (b 0) * B1 a (b 1) * B2 a (b 2) * B3 a (b 3)) : ℤ) : ℝ) := by
  unfold signedK
  push_cast
  apply Finset.sum_congr rfl; intro a _
  rw [Fin.prod_univ_four]
  simp [intB4, mul_assoc]

/-- Direct integer `X_S` contraction on a 4-branch diamond for any `S : Finset (Fin 4)`. -/
private def intXS4 {dA d0 d1 d2 d3 : ℕ}
    (B0 : Fin dA → Fin d0 → ℤ) (B1 : Fin dA → Fin d1 → ℤ)
    (B2 : Fin dA → Fin d2 → ℤ) (B3 : Fin dA → Fin d3 → ℤ)
    (W : Fin d0 → Fin d1 → Fin d2 → Fin d3 → ℤ)
    (S : Finset (Fin 4)) (a : Fin dA)
    (c0 : Fin d0) (c1 : Fin d1) (c2 : Fin d2) (c3 : Fin d3) : ℤ :=
  ∑ x0 : Fin d0, ∑ x1 : Fin d1, ∑ x2 : Fin d2, ∑ x3 : Fin d3,
    (if (0 : Fin 4) ∈ S then B0 a x0 else if x0 = c0 then 1 else 0) *
    (if (1 : Fin 4) ∈ S then B1 a x1 else if x1 = c1 then 1 else 0) *
    (if (2 : Fin 4) ∈ S then B2 a x2 else if x2 = c2 then 1 else 0) *
    (if (3 : Fin 4) ∈ S then B3 a x3 else if x3 = c3 then 1 else 0) *
    W x0 x1 x2 x3

/-- Exact bridge from `signedXS` on `ℝ` to `intXS4` on `ℤ`! -/
private lemma signedXS_eq_intXS4 {dA d0 d1 d2 d3 : ℕ}
    (B0 : Fin dA → Fin d0 → ℤ) (B1 : Fin dA → Fin d1 → ℤ)
    (B2 : Fin dA → Fin d2 → ℤ) (B3 : Fin dA → Fin d3 → ℤ)
    (W : Fin d0 → Fin d1 → Fin d2 → Fin d3 → ℤ)
    (S : Finset (Fin 4)) (a : Fin dA)
    (bR : ∀ i : (Finset.univ \ S : Finset (Fin 4)), Fin (dims4 d0 d1 d2 d3 i.val))
    (c0 : Fin d0) (c1 : Fin d1) (c2 : Fin d2) (c3 : Fin d3)
    (hc0 : ∀ h : (0 : Fin 4) ∉ S, c0 = bR ⟨0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩)
    (hc1 : ∀ h : (1 : Fin 4) ∉ S, c1 = bR ⟨1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩)
    (hc2 : ∀ h : (2 : Fin 4) ∉ S, c2 = bR ⟨2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩)
    (hc3 : ∀ h : (3 : Fin 4) ∉ S, c3 = bR ⟨3, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) :
    signedXS (intB4 B0 B1 B2 B3) (intW4 W) S a bR =
    (intXS4 B0 B1 B2 B3 W S a c0 c1 c2 c3 : ℝ) := by
  let I : Fin 4 → Type := fun i => Fin (dims4 d0 d1 d2 d3 i)
  let c : ∀ i : Fin 4, I i := fun i =>
    match i with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3
  have hc_match : ∀ i : Fin 4, ∀ hi : i ∉ S,
      c i = bR ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩ := by
    intro i hi; fin_cases i
    · exact hc0 hi
    · exact hc1 hi
    · exact hc2 hi
    · exact hc3 hi
  -- Rewrite the 4-fold sum as a sum over `x : ∀ i : Fin 4, I i`, then split via `splitPi S`!
  let e4 : (Fin d0 × Fin d1 × Fin d2 × Fin d3) ≃ (∀ i : Fin 4, I i) :=
    { toFun := fun t i => match i with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | 3 => t.2.2.2
      invFun := fun f => (f 0, f 1, f 2, f 3)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun f => by funext i; fin_cases i <;> rfl }
  have hRHS : (intXS4 B0 B1 B2 B3 W S a c0 c1 c2 c3 : ℝ) =
      ∑ x : (∀ i : Fin 4, I i),
        (∏ i : Fin 4, if i ∈ S then intB4 B0 B1 B2 B3 i a (x i)
          else if x i = c i then (1 : ℝ) else 0) * intW4 W x := by
    rw [← Equiv.sum_comp e4]
    simp only [Fintype.sum_prod_type, intXS4, Int.cast_sum, Int.cast_mul]
    apply Finset.sum_congr rfl; intro x0 _
    apply Finset.sum_congr rfl; intro x1 _
    apply Finset.sum_congr rfl; intro x2 _
    apply Finset.sum_congr rfl; intro x3 _
    rw [Fin.prod_univ_four]
    have he0 : e4 (x0, x1, x2, x3) 0 = x0 := rfl
    have he1 : e4 (x0, x1, x2, x3) 1 = x1 := rfl
    have he2 : e4 (x0, x1, x2, x3) 2 = x2 := rfl
    have he3 : e4 (x0, x1, x2, x3) 3 = x3 := rfl
    have hc0' : c 0 = c0 := rfl
    have hc1' : c 1 = c1 := rfl
    have hc2' : c 2 = c2 := rfl
    have hc3' : c 3 = c3 := rfl
    have hw : intW4 W (e4 (x0, x1, x2, x3)) = (W x0 x1 x2 x3 : ℝ) := rfl
    rw [hw, he0, he1, he2, he3, hc0', hc1', hc2', hc3']
    have hite : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (z : ℤ),
        ((if P then z else if Q then (1 : ℤ) else 0 : ℤ) : ℝ) =
        if P then (z : ℝ) else if Q then (1 : ℝ) else 0 := by
      intro P Q _ _ z; split_ifs <;> simp
    simp only [intB4, hite]
  rw [hRHS, ← Equiv.sum_comp (splitPi (I := I) S).symm, Fintype.sum_prod_type]
  unfold signedXS
  apply Finset.sum_congr rfl; intro bS _
  rw [Finset.sum_eq_single bR]
  · rw [← Finset.prod_sdiff (Finset.subset_univ S)]
    have hSc1 : (∏ i ∈ Finset.univ \ S,
        if i ∈ S then intB4 B0 B1 B2 B3 i a ((splitPi (I := I) S).symm (bS, bR) i)
        else if (splitPi (I := I) S).symm (bS, bR) i = c i then (1 : ℝ) else 0) = 1 := by
      apply Finset.prod_eq_one; intro i hi
      have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
      have hval : (splitPi (I := I) S).symm (bS, bR) i = c i := by
        change mergeSub (I := I) S bS bR i = c i
        simp [hiS, mergeSub, hc_match i hiS]
      simp [hiS, hval]
    rw [hSc1, one_mul]
    have hW : intW4 W ((splitPi (I := I) S).symm (bS, bR)) = intW4 W (mergeSub (I := I) S bS bR) := rfl
    rw [hW]
    congr 1
    rw [← Finset.prod_coe_sort S]
    apply Finset.prod_congr rfl; intro i _
    have hval : (splitPi (I := I) S).symm (bS, bR) i.1 = bS i := by
      change mergeSub (I := I) S bS bR i.1 = bS i
      simp [i.2, mergeSub]
    simp [i.2, hval]
  · intro bR' _ hne
    have hex : ∃ i : (Finset.univ \ S : Finset (Fin 4)), bR' i ≠ bR i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rcases hex with ⟨i, hi⟩
    have hiS : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2
    have hzero : (∏ j : Fin 4, if j ∈ S then intB4 B0 B1 B2 B3 j a ((splitPi (I := I) S).symm (bS, bR') j)
        else if (splitPi (I := I) S).symm (bS, bR') j = c j then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i.val) (by
        have hne' : (splitPi (I := I) S).symm (bS, bR') i.val ≠ c i.val := by
          change mergeSub (I := I) S bS bR' i.val ≠ c i.val
          simp only [mergeSub, hiS, ↓reduceDIte, hc_match i.val hiS]
          exact hi
        simp [hiS, hne'])
    rw [hzero, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ bR) hmem

/-- **Master 4-Branch Integer-Twin Obstruction Lemma (`not_PGIdentifiable_of_intTwin4`):** -/
private theorem not_PGIdentifiable_of_intTwin4 {dA d0 d1 d2 d3 : ℕ}
    [NeZero d0] [NeZero d1] [NeZero d2] [NeZero d3]
    (ℱ : Finset (Finset (Fin 4)))
    (p₁ p₂ : Fin dA → ℤ)
    (B1₀ B2₀ : Fin dA → Fin d0 → ℤ) (B1₁ B2₁ : Fin dA → Fin d1 → ℤ)
    (B1₂ B2₂ : Fin dA → Fin d2 → ℤ) (B1₃ B2₃ : Fin dA → Fin d3 → ℤ)
    (W₁ W₂ : Fin d0 → Fin d1 → Fin d2 → Fin d3 → ℤ)
    (hK : ∀ b0 b1 b2 b3,
      (∑ a : Fin dA, p₁ a * (B1₀ a b0 * B1₁ a b1 * B1₂ a b2 * B1₃ a b3)) =
      (∑ a : Fin dA, p₂ a * (B2₀ a b0 * B2₁ a b1 * B2₂ a b2 * B2₃ a b3)))
    (hX : ∀ S ∈ ℱ, ∀ a c0 c1 c2 c3,
      intXS4 B1₀ B1₁ B1₂ B1₃ W₁ S a c0 c1 c2 c3 =
      intXS4 B2₀ B2₁ B2₂ B2₃ W₂ S a c0 c1 c2 c3)
    (hT : (∑ b0 : Fin d0, ∑ b1 : Fin d1, ∑ b2 : Fin d2, ∑ b3 : Fin d3,
        (∑ a : Fin dA, p₁ a * (B1₀ a b0 * B1₁ a b1 * B1₂ a b2 * B1₃ a b3)) * W₁ b0 b1 b2 b3) ≠
      (∑ b0 : Fin d0, ∑ b1 : Fin d1, ∑ b2 : Fin d2, ∑ b3 : Fin d3,
        (∑ a : Fin dA, p₂ a * (B2₀ a b0 * B2₁ a b1 * B2₂ a b2 * B2₃ a b3)) * W₂ b0 b1 b2 b3)) :
    ¬ PGIdentifiable (diamondGraph 4) (diamondPremises 4 ℱ) {vE 4} ∅ := by
  let I : Fin 4 → Type := fun i => Fin (dims4 d0 d1 d2 d3 i)
  refine signed_twin_to_positive_diamond (k := 4) (by omega) ℱ
    (I_A := Fin dA) (I := I)
    (fun a => (p₁ a : ℝ)) (fun a => (p₂ a : ℝ))
    (intB4 B1₀ B1₁ B1₂ B1₃) (intB4 B2₀ B2₁ B2₂ B2₃)
    (intW4 W₁) (intW4 W₂) ?_ ?_ ?_
  · intro b
    rw [signedK_int4, signedK_int4]
    exact_mod_cast hK (b 0) (b 1) (b 2) (b 3)
  · intro S hS a bR
    let c0 : Fin d0 := if h : (0 : Fin 4) ∉ S then bR ⟨0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ else 0
    let c1 : Fin d1 := if h : (1 : Fin 4) ∉ S then bR ⟨1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ else 0
    let c2 : Fin d2 := if h : (2 : Fin 4) ∉ S then bR ⟨2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ else 0
    let c3 : Fin d3 := if h : (3 : Fin 4) ∉ S then bR ⟨3, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ else 0
    have hc0 : ∀ h : (0 : Fin 4) ∉ S, c0 = bR ⟨0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ :=
      fun h => by simp [c0, h]
    have hc1 : ∀ h : (1 : Fin 4) ∉ S, c1 = bR ⟨1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ :=
      fun h => by simp [c1, h]
    have hc2 : ∀ h : (2 : Fin 4) ∉ S, c2 = bR ⟨2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ :=
      fun h => by simp [c2, h]
    have hc3 : ∀ h : (3 : Fin 4) ∉ S, c3 = bR ⟨3, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ :=
      fun h => by simp [c3, h]
    rw [signedXS_eq_intXS4 B1₀ B1₁ B1₂ B1₃ W₁ S a bR c0 c1 c2 c3 hc0 hc1 hc2 hc3,
        signedXS_eq_intXS4 B2₀ B2₁ B2₂ B2₃ W₂ S a bR c0 c1 c2 c3 hc0 hc1 hc2 hc3]
    exact_mod_cast hX S hS a c0 c1 c2 c3
  · rw [signedT_eq_sum_K, signedT_eq_sum_K]
    let e4 : (Fin d0 × Fin d1 × Fin d2 × Fin d3) ≃ (∀ i : Fin 4, I i) :=
      { toFun := fun t i => match i with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | 3 => t.2.2.2
        invFun := fun f => (f 0, f 1, f 2, f 3)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun f => by funext i; fin_cases i <;> rfl }
    rw [← Equiv.sum_comp e4, ← Equiv.sum_comp e4]
    simp only [Fintype.sum_prod_type]
    have hL : ∀ b0 b1 b2 b3,
        signedK (fun a => (p₁ a : ℝ)) (intB4 B1₀ B1₁ B1₂ B1₃) (e4 (b0, b1, b2, b3)) *
          intW4 W₁ (e4 (b0, b1, b2, b3)) =
        (((∑ a : Fin dA, p₁ a * (B1₀ a b0 * B1₁ a b1 * B1₂ a b2 * B1₃ a b3)) * W₁ b0 b1 b2 b3 : ℤ) : ℝ) := by
      intro b0 b1 b2 b3
      rw [signedK_int4]; simp [intW4, e4]
    have hR : ∀ b0 b1 b2 b3,
        signedK (fun a => (p₂ a : ℝ)) (intB4 B2₀ B2₁ B2₂ B2₃) (e4 (b0, b1, b2, b3)) *
          intW4 W₂ (e4 (b0, b1, b2, b3)) =
        (((∑ a : Fin dA, p₂ a * (B2₀ a b0 * B2₁ a b1 * B2₂ a b2 * B2₃ a b3)) * W₂ b0 b1 b2 b3 : ℤ) : ℝ) := by
      intro b0 b1 b2 b3
      rw [signedK_int4]; simp [intW4, e4]
    simp_rw [hL, hR, ← Int.cast_sum]
    intro heq
    exact hT (Int.cast_injective heq)

/-! #### Part 3A: Both-Sided `SplitBox` Witness for `M2` (`O1 ⊆ M2`) -/

/-- Open minimal family `O1 = {{0}, {1}, {0,2}, {1,3}, {2,3}}`. -/
def F4_O1 : Finset (Finset (Fin 4)) :=
  {{0}, {1}, {0, 2}, {1, 3}, {2, 3}}

/-- Maximal open superset `M2` of `O1`: `{{0}, {1}, {0,2}, {0,1,2}, {1,3}, {0,1,3}, {2,3}, {0,1,2,3}}`. -/
def F4_M2 : Finset (Finset (Fin 4)) :=
  {{0}, {1}, {0, 2}, {0, 1, 2}, {1, 3}, {0, 1, 3}, {2, 3}, {0, 1, 2, 3}}

private def m2P1 : Fin 4 → ℤ | 0 => 1 | 1 => 1 | 2 => 0 | 3 => 0
private def m2P2 : Fin 4 → ℤ | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1

private def m2B1₀ : Fin 4 → Fin 7 → ℤ
  | 0, 0 => 1 | 0, 1 => 1 | 1, 1 => -1 | 2, 3 => 1 | 3, 4 => 1 | _, _ => 0

private def m2B2₀ : Fin 4 → Fin 7 → ℤ
  | 0, 5 => 1 | 1, 6 => 1 | 2, 0 => 1 | 2, 2 => 1 | 3, 2 => -1 | _, _ => 0

private def m2B1₁ : Fin 4 → Fin 3 → ℤ
  | 0, 0 => 1 | 1, 0 => 1 | 2, 1 => 1 | 3, 1 => 1 | _, _ => 0

private def m2B2₁ : Fin 4 → Fin 3 → ℤ
  | 0, 2 => 1 | 1, 2 => 1 | 2, 0 => 1 | 3, 0 => 1 | _, _ => 0

private def m2B1₂ : Fin 4 → Fin 5 → ℤ
  | 0, 0 => 1 | 1, 0 => 1 | 2, 1 => 1 | 3, 2 => 1 | _, _ => 0

private def m2B2₂ : Fin 4 → Fin 5 → ℤ
  | 0, 3 => 1 | 1, 4 => 1 | 2, 0 => 1 | 3, 0 => 1 | _, _ => 0

private def m2Pat (p : Fin 12) (b2 b3 : Fin 5) : ℤ :=
  match p.val with
  | 1 => match b2.val with
    | 1 => match b3.val with | 0 => -1 | 1 => -1 | 2 => -1 | 3 => -1 | 4 => -1 | _ => 0
    | 2 => match b3.val with | 0 => -1 | 1 => -1 | 2 => -1 | 3 => -1 | 4 => -1 | _ => 0
    | _ => 0
  | 2 => match b2.val with
    | 0 => match b3.val with | 0 => -1 | 1 => -1 | 2 => -1 | 3 => -1 | 4 => -1 | _ => 0
    | 1 => match b3.val with | 0 => -1 | 1 => -1 | 2 => -1 | 3 => -1 | 4 => -1 | _ => 0
    | 2 => match b3.val with | 0 => -1 | 1 => -1 | 2 => -1 | 3 => -1 | 4 => -1 | _ => 0
    | _ => 0
  | 3 => match b2.val with
    | 1 => match b3.val with | 0 => -1 | 3 => -1 | 4 => -1 | _ => 0
    | 2 => match b3.val with | 0 => -1 | 3 => -1 | 4 => -1 | _ => 0
    | _ => 0
  | 4 => match b2.val with
    | 0 => match b3.val with | 3 => 1 | _ => 0
    | 3 => match b3.val with | 0 => -1 | 1 => -1 | 2 => -1 | 4 => -1 | _ => 0
    | 4 => match b3.val with | 3 => 1 | _ => 0
    | _ => 0
  | 5 => match b2.val with
    | 0 => match b3.val with | 1 => -1 | _ => 0
    | 1 => match b3.val with | 0 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | _ => 0
    | 2 => match b3.val with | 1 => -1 | _ => 0
    | _ => 0
  | 6 => match b2.val with
    | 0 => match b3.val with | 0 => -1 | 1 => -1 | 2 => -1 | 3 => -1 | 4 => -1 | _ => 0
    | 1 => match b3.val with | 0 => -1 | 1 => -1 | 2 => -1 | 3 => -1 | 4 => -1 | _ => 0
    | 2 => match b3.val with | 0 => -1 | 1 => -1 | 2 => -1 | _ => 0
    | 3 => match b3.val with | 3 => -1 | _ => 0
    | 4 => match b3.val with | 4 => -1 | _ => 0
    | _ => 0
  | 7 => match b2.val with
    | 0 => match b3.val with | 1 => -1 | _ => 0
    | 1 => match b3.val with | 1 => -1 | _ => 0
    | 2 => match b3.val with | 0 => -1 | 1 => -2 | 2 => -1 | 3 => -1 | 4 => -1 | _ => 0
    | _ => 0
  | 8 => match b2.val with
    | 0 => match b3.val with | 1 => 1 | _ => 0
    | 1 => match b3.val with | 0 => -1 | 2 => -1 | 3 => -1 | 4 => -1 | _ => 0
    | 2 => match b3.val with | 1 => 1 | _ => 0
    | _ => 0
  | 9 => match b2.val with
    | 0 => match b3.val with | 0 => -1 | _ => 0
    | 3 => match b3.val with | 3 => -1 | _ => 0
    | 4 => match b3.val with | 4 => -1 | _ => 0
    | _ => 0
  | 10 => match b2.val with
    | 0 => match b3.val with | 0 => -1 | 1 => -1 | 2 => -1 | 4 => -1 | _ => 0
    | 1 => match b3.val with | 0 => -1 | 1 => -1 | 2 => -1 | 3 => -1 | 4 => -1 | _ => 0
    | 2 => match b3.val with | 0 => -1 | 1 => -1 | 2 => -1 | 3 => -1 | 4 => -1 | _ => 0
    | 3 => match b3.val with | 0 => -1 | 1 => -1 | 2 => -1 | 4 => -1 | _ => 0
    | 4 => match b3.val with | 3 => 1 | _ => 0
    | _ => 0
  | 11 => match b2.val with
    | 0 => match b3.val with | 3 => -1 | _ => 0
    | 3 => match b3.val with | 0 => 1 | 1 => 1 | 2 => 1 | 4 => 1 | _ => 0
    | 4 => match b3.val with | 3 => -1 | _ => 0
    | _ => 0
  | _ => 0

private def m2W1Idx (b0 : Fin 7) (b1 : Fin 3) : Fin 12 :=
  match b0.val, b1.val with
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3 | 1, 1 => 4 | 2, 0 => 5
  | 3, 0 => 2 | 3, 1 => 6 | 3, 2 => 7 | 4, 2 => 8 | 5, 0 => 3 | 5, 1 => 1 | _, _ => 0

private def m2W2Idx (b0 : Fin 7) (b1 : Fin 3) : Fin 12 :=
  match b0.val, b1.val with
  | 0, 0 => 2 | 0, 1 => 6 | 0, 2 => 1 | 1, 0 => 4 | 2, 2 => 5
  | 3, 0 => 6 | 3, 1 => 9 | 3, 2 => 2 | 5, 0 => 1 | 5, 1 => 10 | 5, 2 => 3 | 6, 1 => 11
  | _, _ => 0

private def m2W1 (b0 : Fin 7) (b1 : Fin 3) (b2 b3 : Fin 5) : ℤ := m2Pat (m2W1Idx b0 b1) b2 b3
private def m2W2 (b0 : Fin 7) (b1 : Fin 3) (b2 b3 : Fin 5) : ℤ := m2Pat (m2W2Idx b0 b1) b2 b3

/-- Fast sparse evaluator for `m2` branch contractions (collapses each sum to 1–2 terms). -/
private def m2Eval0 (side : Bool) (a : Fin 4) (f : Fin 7 → ℤ) : ℤ :=
  match side, a.val with
  | false, 0 => f 0 + f 1 | false, 1 => -f 1 | false, 2 => f 3 | false, 3 => f 4
  | true,  0 => f 5 | true,  1 => f 6 | true,  2 => f 0 + f 2 | true,  3 => -f 2
  | _, _ => 0

private def m2Eval1 (side : Bool) (a : Fin 4) (f : Fin 3 → ℤ) : ℤ :=
  match side, a.val with
  | false, 0 => f 0 | false, 1 => f 0 | false, 2 => f 1 | false, 3 => f 1
  | true,  0 => f 2 | true,  1 => f 2 | true,  2 => f 0 | true,  3 => f 0
  | _, _ => 0

private def m2Eval2 (side : Bool) (a : Fin 4) (f : Fin 5 → ℤ) : ℤ :=
  match side, a.val with
  | false, 0 => f 0 | false, 1 => f 0 | false, 2 => f 1 | false, 3 => f 2
  | true,  0 => f 3 | true,  1 => f 4 | true,  2 => f 0 | true,  3 => f 0
  | _, _ => 0

private lemma sum_m2B0 (side : Bool) (a : Fin 4) (f : Fin 7 → ℤ) :
    (∑ x : Fin 7, (if side then m2B2₀ else m2B1₀) a x * f x) = m2Eval0 side a f := by
  cases side <;> fin_cases a <;>
    simp [Fin.sum_univ_succ, m2B1₀, m2B2₀, m2Eval0]

private lemma sum_m2B1 (side : Bool) (a : Fin 4) (f : Fin 3 → ℤ) :
    (∑ x : Fin 3, (if side then m2B2₁ else m2B1₁) a x * f x) = m2Eval1 side a f := by
  cases side <;> fin_cases a <;>
    simp [Fin.sum_univ_succ, m2B1₁, m2B2₁, m2Eval1]

private lemma sum_m2B2 (side : Bool) (a : Fin 4) (f : Fin 5 → ℤ) :
    (∑ x : Fin 5, (if side then m2B2₂ else m2B1₂) a x * f x) = m2Eval2 side a f := by
  cases side <;> fin_cases a <;>
    simp [Fin.sum_univ_succ, m2B1₂, m2B2₂, m2Eval2]

/-- Fast sparse evaluator for `intXS4` on the `M2` SplitBox. -/
private def m2XS (side : Bool) (S : Finset (Fin 4)) (a : Fin 4)
    (c0 : Fin 7) (c1 : Fin 3) (c2 c3 : Fin 5) : ℤ :=
  let W := if side then m2W2 else m2W1
  let e3 : Fin 7 → Fin 3 → Fin 5 → ℤ := fun x0 x1 x2 =>
    if (3 : Fin 4) ∈ S then m2Eval2 side a (fun x3 => W x0 x1 x2 x3) else W x0 x1 x2 c3
  let e2 : Fin 7 → Fin 3 → ℤ := fun x0 x1 =>
    if (2 : Fin 4) ∈ S then m2Eval2 side a (fun x2 => e3 x0 x1 x2) else e3 x0 x1 c2
  let e1 : Fin 7 → ℤ := fun x0 =>
    if (1 : Fin 4) ∈ S then m2Eval1 side a (fun x1 => e2 x0 x1) else e2 x0 c1
  if (0 : Fin 4) ∈ S then m2Eval0 side a e1 else e1 c0

private lemma intXS4_eq_m2XS (side : Bool) (S : Finset (Fin 4)) (a : Fin 4)
    (c0 : Fin 7) (c1 : Fin 3) (c2 c3 : Fin 5) :
    intXS4 (if side then m2B2₀ else m2B1₀) (if side then m2B2₁ else m2B1₁)
      (if side then m2B2₂ else m2B1₂) (if side then m2B2₂ else m2B1₂)
      (if side then m2W2 else m2W1) S a c0 c1 c2 c3 =
    m2XS side S a c0 c1 c2 c3 := by
  unfold intXS4 m2XS
  have hsum_step : ∀ {n : ℕ} (P : Prop) [Decidable P] (B : Fin n → ℤ) (c : Fin n) (g : Fin n → ℤ),
      (∑ x : Fin n, (if P then B x else if x = c then 1 else 0) * g x) =
      if P then ∑ x : Fin n, B x * g x else g c := by
    intro n P _ B c g
    by_cases hP : P
    · simp [hP]
    · simp only [hP, ↓reduceIte]
      rw [Finset.sum_eq_single c]
      · simp
      · intro x _ hne; simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ c) hmem
  have hreorg : ∀ (f0 : Fin 7 → ℤ) (f1 : Fin 3 → ℤ) (f2 : Fin 5 → ℤ) (f3 : Fin 5 → ℤ)
      (W : Fin 7 → Fin 3 → Fin 5 → Fin 5 → ℤ),
      (∑ x0 : Fin 7, ∑ x1 : Fin 3, ∑ x2 : Fin 5, ∑ x3 : Fin 5,
        f0 x0 * f1 x1 * f2 x2 * f3 x3 * W x0 x1 x2 x3) =
      ∑ x0 : Fin 7, f0 x0 *
        (∑ x1 : Fin 3, f1 x1 *
          (∑ x2 : Fin 5, f2 x2 *
            (∑ x3 : Fin 5, f3 x3 * W x0 x1 x2 x3))) := by
    intro f0 f1 f2 f3 W
    apply Finset.sum_congr rfl; intro x0 _
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x1 _
    apply Finset.sum_congr rfl; intro x2 _
    apply Finset.sum_congr rfl; intro x3 _; ring
  rw [hreorg]
  simp_rw [hsum_step, sum_m2B2, sum_m2B1, sum_m2B0]

private lemma m2K_eq (b0 : Fin 7) (b1 : Fin 3) (b2 b3 : Fin 5) :
    (∑ a : Fin 4, m2P1 a * (m2B1₀ a b0 * m2B1₁ a b1 * m2B1₂ a b2 * m2B1₂ a b3)) =
      (if b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 then 1 else 0) ∧
    (∑ a : Fin 4, m2P2 a * (m2B2₀ a b0 * m2B2₁ a b1 * m2B2₂ a b2 * m2B2₂ a b3)) =
      (if b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 then 1 else 0) := by
  revert b0 b1 b2 b3; decide

/-- **HEADLINE `k = 4` RESOLUTION 1 (`M2_not_PGIdentifiable` & `O1_not_PGIdentifiable`):**
`M2 = {{0}, {1}, {0,2}, {0,1,2}, {1,3}, {0,1,3}, {2,3}, {0,1,2,3}}` (and hence `O1` and all
8 open `k = 4` hypergraphs below `M2`) is STRICTLY NON-IDENTIFIABLE via Both-Sided `SplitBox`! -/
theorem M2_not_PGIdentifiable :
    ¬ PGIdentifiable (diamondGraph 4) (diamondPremises 4 F4_M2) {vE 4} ∅ := by
  refine not_PGIdentifiable_of_intTwin4 F4_M2 m2P1 m2P2 m2B1₀ m2B2₀ m2B1₁ m2B2₁
    m2B1₂ m2B2₂ m2B1₂ m2B2₂ m2W1 m2W2 ?_ ?_ ?_
  · intro b0 b1 b2 b3
    rw [(m2K_eq b0 b1 b2 b3).1, (m2K_eq b0 b1 b2 b3).2]
  · intro S hS a c0 c1 c2 c3
    have hL := intXS4_eq_m2XS false S a c0 c1 c2 c3
    have hR := intXS4_eq_m2XS true S a c0 c1 c2 c3
    simp only [Bool.false_eq_true, ↓reduceIte] at hL hR
    rw [hL, hR]; clear hL hR
    simp only [F4_M2, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [m2XS, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton,
        show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide]
      revert a c1 c2 c3; decide
    · simp only [m2XS, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton,
        show (0 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 1 by decide]
      revert a c0 c2 c3; decide
    · simp only [m2XS, Bool.false_eq_true, ↓reduceIte,
        show (0 : Fin 4) ∈ ({0, 2} : Finset (Fin 4)) by decide,
        show (1 : Fin 4) ∉ ({0, 2} : Finset (Fin 4)) by decide,
        show (2 : Fin 4) ∈ ({0, 2} : Finset (Fin 4)) by decide,
        show (3 : Fin 4) ∉ ({0, 2} : Finset (Fin 4)) by decide]
      revert a c1 c3; decide
    · simp only [m2XS, Bool.false_eq_true, ↓reduceIte,
        show (0 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) by decide,
        show (1 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) by decide,
        show (2 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) by decide,
        show (3 : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4)) by decide]
      revert a c3; decide
    · simp only [m2XS, Bool.false_eq_true, ↓reduceIte,
        show (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4)) by decide,
        show (1 : Fin 4) ∈ ({1, 3} : Finset (Fin 4)) by decide,
        show (2 : Fin 4) ∉ ({1, 3} : Finset (Fin 4)) by decide,
        show (3 : Fin 4) ∈ ({1, 3} : Finset (Fin 4)) by decide]
      revert a c0 c2; decide
    · simp only [m2XS, Bool.false_eq_true, ↓reduceIte,
        show (0 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)) by decide,
        show (1 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)) by decide,
        show (2 : Fin 4) ∉ ({0, 1, 3} : Finset (Fin 4)) by decide,
        show (3 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)) by decide]
      revert a c2; decide
    · simp only [m2XS, Bool.false_eq_true, ↓reduceIte,
        show (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) by decide,
        show (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) by decide,
        show (2 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)) by decide,
        show (3 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)) by decide]
      revert a c0 c1; decide
    · simp only [m2XS, Bool.false_eq_true, ↓reduceIte,
        show (0 : Fin 4) ∈ ({0, 1, 2, 3} : Finset (Fin 4)) by decide,
        show (1 : Fin 4) ∈ ({0, 1, 2, 3} : Finset (Fin 4)) by decide,
        show (2 : Fin 4) ∈ ({0, 1, 2, 3} : Finset (Fin 4)) by decide,
        show (3 : Fin 4) ∈ ({0, 1, 2, 3} : Finset (Fin 4)) by decide]
      revert a; decide
  · have hsum1 : (∑ b0 : Fin 7, ∑ b1 : Fin 3, ∑ b2 : Fin 5, ∑ b3 : Fin 5,
        (∑ a : Fin 4, m2P1 a * (m2B1₀ a b0 * m2B1₁ a b1 * m2B1₂ a b2 * m2B1₂ a b3)) *
          m2W1 b0 b1 b2 b3) = m2W1 0 0 0 0 := by
      simp_rw [fun b0 b1 b2 b3 => (m2K_eq b0 b1 b2 b3).1]
      rw [Finset.sum_eq_single (0 : Fin 7)]
      · rw [Finset.sum_eq_single (0 : Fin 3)]
        · rw [Finset.sum_eq_single (0 : Fin 5)]
          · rw [Finset.sum_eq_single (0 : Fin 5)]
            · simp
            · intro b3 _ h; simp [h]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro b2 _ h; simp [h]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b1 _ h; simp [h]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b0 _ h; simp [h]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum2 : (∑ b0 : Fin 7, ∑ b1 : Fin 3, ∑ b2 : Fin 5, ∑ b3 : Fin 5,
        (∑ a : Fin 4, m2P2 a * (m2B2₀ a b0 * m2B2₁ a b1 * m2B2₂ a b2 * m2B2₂ a b3)) *
          m2W2 b0 b1 b2 b3) = m2W2 0 0 0 0 := by
      simp_rw [fun b0 b1 b2 b3 => (m2K_eq b0 b1 b2 b3).2]
      rw [Finset.sum_eq_single (0 : Fin 7)]
      · rw [Finset.sum_eq_single (0 : Fin 3)]
        · rw [Finset.sum_eq_single (0 : Fin 5)]
          · rw [Finset.sum_eq_single (0 : Fin 5)]
            · simp
            · intro b3 _ h; simp [h]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro b2 _ h; simp [h]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b1 _ h; simp [h]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b0 _ h; simp [h]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum1, hsum2]
    decide

theorem O1_not_PGIdentifiable :
    ¬ PGIdentifiable (diamondGraph 4) (diamondPremises 4 F4_O1) {vE 4} ∅ :=
  diamond_not_PGIdentifiable_mono (by omega) (by decide : F4_O1 ⊆ F4_M2) M2_not_PGIdentifiable

/-! #### Part 3B: `V₄ × ℤ₂`-Equivariant Parity-Ghost `SplitBox` Engine (`PG3`) for `M1` & `M3` -/

/-- Klein 4-group multiplication (`XOR` on `Fin 4`). -/
private def v4Mul (g h : Fin 4) : Fin 4 :=
  match g.val, h.val with
  | 0, x => ⟨x % 4, Nat.mod_lt _ (by omega)⟩
  | x, 0 => ⟨x % 4, Nat.mod_lt _ (by omega)⟩
  | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
  | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
  | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0
  | _, _ => 0

/-- Parity sign characters `(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)`. -/
private def v4Sign (g : Fin 4) (i : Fin 3) : ℤ :=
  match g.val, i.val with
  | 0, _ => 1
  | 1, 0 => 1  | 1, 1 => -1 | 1, 2 => -1
  | 2, 0 => -1 | 2, 1 => 1  | 2, 2 => -1
  | 3, 0 => -1 | 3, 1 => -1 | 3, 2 => 1
  | _, _ => 1

/-- `V₄` action on ghost-branch coordinates `Fin 13`. -/
private def v4Act13 (g : Fin 4) (b : Fin 13) : Fin 13 :=
  match b.val with
  | 3 => ⟨3 + (v4Mul g 0).val, by omega⟩
  | 4 => ⟨3 + (v4Mul g 1).val, by omega⟩
  | 5 => ⟨3 + (v4Mul g 2).val, by omega⟩
  | 6 => ⟨3 + (v4Mul g 3).val, by omega⟩
  | 8 => ⟨8 + (v4Mul g 0).val, by omega⟩
  | 9 => ⟨8 + (v4Mul g 1).val, by omega⟩
  | 10 => ⟨8 + (v4Mul g 2).val, by omega⟩
  | 11 => ⟨8 + (v4Mul g 3).val, by omega⟩
  | _ => b

/-- `V₄` sign factor on ghost-branch coordinate `i : Fin 3`, `b : Fin 13`. -/
private def v4Sgn13 (g : Fin 4) (i : Fin 3) (b : Fin 13) : ℤ :=
  match b.val with
  | 1 => v4Sign g i | 2 => v4Sign g i | 7 => v4Sign g i | 12 => v4Sign g i
  | _ => 1

/-- `V₄` action on non-ghost branch 3 coordinates `Fin 11`. -/
private def v4Act11 (g : Fin 4) (b : Fin 11) : Fin 11 :=
  match b.val with
  | 1 => ⟨1 + (v4Mul g 0).val, by omega⟩
  | 2 => ⟨1 + (v4Mul g 1).val, by omega⟩
  | 3 => ⟨1 + (v4Mul g 2).val, by omega⟩
  | 4 => ⟨1 + (v4Mul g 3).val, by omega⟩
  | 6 => ⟨6 + (v4Mul g 0).val, by omega⟩
  | 7 => ⟨6 + (v4Mul g 1).val, by omega⟩
  | 8 => ⟨6 + (v4Mul g 2).val, by omega⟩
  | 9 => ⟨6 + (v4Mul g 3).val, by omega⟩
  | _ => b

/-- Side-swap involution `ℤ₂` on `Fin 13` (`gL ↔ gR`, `m_a ↔ p_a`). -/
private def pg3Swap13 (b : Fin 13) : Fin 13 :=
  match b.val with
  | 0 => 0 | 1 => 2 | 2 => 1
  | 3 => 8 | 4 => 9 | 5 => 10 | 6 => 11 | 7 => 12
  | 8 => 3 | 9 => 4 | 10 => 5 | 11 => 6 | 12 => 7
  | _ => 0

/-- Side-swap involution `ℤ₂` on `Fin 11` (`m_a ↔ p_a`). -/
private def pg3Swap11 (b : Fin 11) : Fin 11 :=
  match b.val with
  | 0 => 0
  | 1 => 6 | 2 => 7 | 3 => 8 | 4 => 9 | 5 => 10
  | 6 => 1 | 7 => 2 | 8 => 3 | 9 => 4 | 10 => 5
  | _ => 0

/-- Extract optional `V₄`-label of a `Fin 13` coordinate. -/
private def v4Label13 (b : Fin 13) : Option (Fin 4) :=
  match b.val with
  | 3 => some 0 | 4 => some 1 | 5 => some 2 | 6 => some 3
  | 8 => some 0 | 9 => some 1 | 10 => some 2 | 11 => some 3
  | _ => none

/-- Extract optional `V₄`-label of a `Fin 11` coordinate. -/
private def v4Label11 (b : Fin 11) : Option (Fin 4) :=
  match b.val with
  | 1 => some 0 | 2 => some 1 | 3 => some 2 | 4 => some 3
  | 6 => some 0 | 7 => some 1 | 8 => some 2 | 9 => some 3
  | _ => none

/-- O(1) `V₄`-equivariant lift from any canonical-orbit base table `base` to all `24,167` tuples. -/
private def pg3LiftV4 (base : Fin 13 → Fin 13 → Fin 13 → Fin 11 → ℤ)
    (b0 b1 b2 : Fin 13) (b3 : Fin 11) : ℤ :=
  let opt := (v4Label13 b0).orElse (fun _ =>
    (v4Label13 b1).orElse (fun _ =>
      (v4Label13 b2).orElse (fun _ => v4Label11 b3)))
  match opt with
  | some e =>
    v4Sgn13 e 0 b0 * v4Sgn13 e 1 b1 * v4Sgn13 e 2 b2 *
      base (v4Act13 e b0) (v4Act13 e b1) (v4Act13 e b2) (v4Act11 e b3)
  | none =>
    if v4Sgn13 1 0 b0 * v4Sgn13 1 1 b1 * v4Sgn13 1 2 b2 = 1 ∧
       v4Sgn13 2 0 b0 * v4Sgn13 2 1 b1 * v4Sgn13 2 2 b2 = 1 then
      base b0 b1 b2 b3
    else 0

/-- `ℤ₂`-antisymmetric partner `W₂` of `W₁`. -/
private def pg3W2 (W1 : Fin 13 → Fin 13 → Fin 13 → Fin 11 → ℤ)
    (b0 b1 b2 : Fin 13) (b3 : Fin 11) : ℤ :=
  -W1 (pg3Swap13 b0) (pg3Swap13 b1) (pg3Swap13 b2) (pg3Swap11 b3)

-- Tiny 1D algebraic lemmas on `V₄` (each over ≤ 208 cases, verified instantaneously by `decide`).
private lemma v4Act13_mul (g h : Fin 4) (b : Fin 13) :
    v4Act13 g (v4Act13 h b) = v4Act13 (v4Mul g h) b := by revert g h b; decide

private lemma v4Act11_mul (g h : Fin 4) (b : Fin 11) :
    v4Act11 g (v4Act11 h b) = v4Act11 (v4Mul g h) b := by revert g h b; decide

private lemma v4Mul_self_left (g h : Fin 4) : v4Mul (v4Mul g h) g = h := by revert g h; decide

private lemma v4Sgn13_cocycle (g h : Fin 4) (i : Fin 3) (b : Fin 13) :
    v4Sgn13 (v4Mul g h) i (v4Act13 g b) = v4Sgn13 g i b * v4Sgn13 h i b := by
  revert g h i b; decide

private lemma v4Label13_act (g : Fin 4) (b : Fin 13) :
    v4Label13 (v4Act13 g b) = (v4Label13 b).map (v4Mul g) := by revert g b; decide

private lemma v4Label11_act (g : Fin 4) (b : Fin 11) :
    v4Label11 (v4Act11 g b) = (v4Label11 b).map (v4Mul g) := by revert g b; decide

private lemma v4Act13_fixed_of_none (g : Fin 4) (b : Fin 13) (h : v4Label13 b = none) :
    v4Act13 g b = b := by revert g b h; decide

private lemma v4Act11_fixed_of_none (g : Fin 4) (b : Fin 11) (h : v4Label11 b = none) :
    v4Act11 g b = b := by revert g b h; decide

private lemma v4Sgn13_mul (g h : Fin 4) (i : Fin 3) (b : Fin 13) :
    v4Sgn13 (v4Mul g h) i b = v4Sgn13 g i b * v4Sgn13 h i b := by revert g h i b; decide

private lemma v4Sgn13_sq (g : Fin 4) (i : Fin 3) (b : Fin 13) :
    v4Sgn13 g i b * v4Sgn13 g i b = 1 := by revert g i b; decide

private lemma v4Sgn13_0 (i : Fin 3) (b : Fin 13) : v4Sgn13 0 i b = 1 := by revert i b; decide

private lemma v4Sgn13_3 (i : Fin 3) (b : Fin 13) :
    v4Sgn13 3 i b = v4Sgn13 1 i b * v4Sgn13 2 i b := by revert i b; decide

private lemma pg3Swap13_v4Act (g : Fin 4) (b : Fin 13) :
    pg3Swap13 (v4Act13 g b) = v4Act13 g (pg3Swap13 b) := by revert g b; decide

private lemma pg3Swap11_v4Act (g : Fin 4) (b : Fin 11) :
    pg3Swap11 (v4Act11 g b) = v4Act11 g (pg3Swap11 b) := by revert g b; decide

private lemma pg3Swap13_v4Sgn (g : Fin 4) (i : Fin 3) (b : Fin 13) :
    v4Sgn13 g i (pg3Swap13 b) = v4Sgn13 g i b := by revert g i b; decide

private lemma pg3Swap13_invol (b : Fin 13) : pg3Swap13 (pg3Swap13 b) = b := by revert b; decide
private lemma pg3Swap11_invol (b : Fin 11) : pg3Swap11 (pg3Swap11 b) = b := by revert b; decide

/-- **Pure Algebraic `V₄`-Equivariance of `pg3LiftV4` (ZERO enumeration of `24,167` tuples!):** -/
private lemma pg3LiftV4_equiv (base : Fin 13 → Fin 13 → Fin 13 → Fin 11 → ℤ)
    (g : Fin 4) (b0 b1 b2 : Fin 13) (b3 : Fin 11) :
    pg3LiftV4 base (v4Act13 g b0) (v4Act13 g b1) (v4Act13 g b2) (v4Act11 g b3) =
    v4Sgn13 g 0 b0 * v4Sgn13 g 1 b1 * v4Sgn13 g 2 b2 * pg3LiftV4 base b0 b1 b2 b3 := by
  unfold pg3LiftV4
  have hor : ∀ (o1 o2 : Option (Fin 4)),
      (o1.map (v4Mul g)).orElse (fun _ => o2.map (v4Mul g)) = (o1.orElse (fun _ => o2)).map (v4Mul g) := by
    intro o1 o2; cases o1 <;> rfl
  simp only [v4Label13_act, v4Label11_act, hor]
  set opt := (v4Label13 b0).orElse (fun _ =>
    (v4Label13 b1).orElse (fun _ =>
      (v4Label13 b2).orElse (fun _ => v4Label11 b3))) with hopt
  cases hcase : opt with
  | some e =>
    simp only [Option.map_some, v4Act13_mul, v4Act11_mul, v4Mul_self_left, v4Sgn13_cocycle]
    ring
  | none =>
    simp only [Option.map_none]
    rw [hopt] at hcase
    have h0 : v4Label13 b0 = none := by
      cases h : v4Label13 b0
      · rfl
      · simp [h, Option.orElse] at hcase
    have h1 : v4Label13 b1 = none := by
      cases h : v4Label13 b1
      · rfl
      · simp [h0, h, Option.orElse] at hcase
    have h2 : v4Label13 b2 = none := by
      cases h : v4Label13 b2
      · rfl
      · simp [h0, h1, h, Option.orElse] at hcase
    have h3 : v4Label11 b3 = none := by
      cases h : v4Label11 b3
      · rfl
      · simp [h0, h1, h2, h, Option.orElse] at hcase
    rw [v4Act13_fixed_of_none g b0 h0, v4Act13_fixed_of_none g b1 h1,
        v4Act13_fixed_of_none g b2 h2, v4Act11_fixed_of_none g b3 h3]
    by_cases hok : v4Sgn13 1 0 b0 * v4Sgn13 1 1 b1 * v4Sgn13 1 2 b2 = 1 ∧
        v4Sgn13 2 0 b0 * v4Sgn13 2 1 b1 * v4Sgn13 2 2 b2 = 1
    · simp only [hok, and_self, ↓reduceIte]
      have hsg : v4Sgn13 g 0 b0 * v4Sgn13 g 1 b1 * v4Sgn13 g 2 b2 = 1 := by
        fin_cases g
        · simp [v4Sgn13_0]
        · exact hok.1
        · exact hok.2
        · change v4Sgn13 3 0 b0 * v4Sgn13 3 1 b1 * v4Sgn13 3 2 b2 = 1
          simp only [v4Sgn13_3]
          calc v4Sgn13 1 0 b0 * v4Sgn13 2 0 b0 * (v4Sgn13 1 1 b1 * v4Sgn13 2 1 b1) *
                (v4Sgn13 1 2 b2 * v4Sgn13 2 2 b2)
              = (v4Sgn13 1 0 b0 * v4Sgn13 1 1 b1 * v4Sgn13 1 2 b2) *
                (v4Sgn13 2 0 b0 * v4Sgn13 2 1 b1 * v4Sgn13 2 2 b2) := by ring
            _ = 1 * 1 := by rw [hok.1, hok.2]
            _ = 1 := by ring
      rw [hsg, one_mul]
    · simp [hok]

private lemma pg3W2_equiv (base : Fin 13 → Fin 13 → Fin 13 → Fin 11 → ℤ)
    (g : Fin 4) (b0 b1 b2 : Fin 13) (b3 : Fin 11) :
    pg3W2 (pg3LiftV4 base) (v4Act13 g b0) (v4Act13 g b1) (v4Act13 g b2) (v4Act11 g b3) =
    v4Sgn13 g 0 b0 * v4Sgn13 g 1 b1 * v4Sgn13 g 2 b2 *
      pg3W2 (pg3LiftV4 base) b0 b1 b2 b3 := by
  unfold pg3W2
  rw [pg3Swap13_v4Act, pg3Swap13_v4Act, pg3Swap13_v4Act, pg3Swap11_v4Act,
      pg3LiftV4_equiv, pg3Swap13_v4Sgn, pg3Swap13_v4Sgn, pg3Swap13_v4Sgn]
  ring

/-- `PG3` weights `p₁ = [1,1,1,1,-4, 0,0,0,0,0]`, `p₂ = [0,0,0,0,0, 1,1,1,1,-4]`. -/
private def pg3P1 : Fin 10 → ℤ
  | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => -4 | _ => 0

private def pg3P2 : Fin 10 → ℤ
  | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1 | 9 => -4 | _ => 0

/-- `PG3` branch matrices on `i : Fin 3` (`d = 13`) and branch `3` (`d = 11`). -/
private def pg3B1i (i : Fin 3) (a : Fin 10) (b : Fin 13) : ℤ :=
  match a.val, b.val with
  | 0, 0 => 1 | 0, 1 => v4Sign 0 i
  | 1, 0 => 1 | 1, 1 => v4Sign 1 i
  | 2, 0 => 1 | 2, 1 => v4Sign 2 i
  | 3, 0 => 1 | 3, 1 => v4Sign 3 i
  | 4, 1 => 1
  | 5, 3 => 1 | 6, 4 => 1 | 7, 5 => 1 | 8, 6 => 1 | 9, 7 => 1
  | _, _ => 0

private def pg3B2i (i : Fin 3) (a : Fin 10) (b : Fin 13) : ℤ :=
  match a.val, b.val with
  | 0, 8 => 1 | 1, 9 => 1 | 2, 10 => 1 | 3, 11 => 1 | 4, 12 => 1
  | 5, 0 => 1 | 5, 2 => v4Sign 0 i
  | 6, 0 => 1 | 6, 2 => v4Sign 1 i
  | 7, 0 => 1 | 7, 2 => v4Sign 2 i
  | 8, 0 => 1 | 8, 2 => v4Sign 3 i
  | 9, 2 => 1
  | _, _ => 0

private def pg3B1₃ (a : Fin 10) (b : Fin 11) : ℤ :=
  match a.val, b.val with
  | 0, 0 => 1 | 1, 0 => 1 | 2, 0 => 1 | 3, 0 => 1 | 4, 0 => 1
  | 5, 1 => 1 | 6, 2 => 1 | 7, 3 => 1 | 8, 4 => 1 | 9, 5 => 1
  | _, _ => 0

private def pg3B2₃ (a : Fin 10) (b : Fin 11) : ℤ :=
  match a.val, b.val with
  | 0, 6 => 1 | 1, 7 => 1 | 2, 8 => 1 | 3, 9 => 1 | 4, 10 => 1
  | 5, 0 => 1 | 6, 0 => 1 | 7, 0 => 1 | 8, 0 => 1 | 9, 0 => 1
  | _, _ => 0

private lemma pg3B_swap13 (i : Fin 3) (a : Fin 5) (b : Fin 13) :
    pg3B1i i ⟨a.val + 5, by omega⟩ (pg3Swap13 b) = pg3B2i i ⟨a.val, by omega⟩ b ∧
    pg3B2i i ⟨a.val + 5, by omega⟩ (pg3Swap13 b) = pg3B1i i ⟨a.val, by omega⟩ b := by
  revert i a b; decide

private lemma pg3B_swap11 (a : Fin 5) (b : Fin 11) :
    pg3B1₃ ⟨a.val + 5, by omega⟩ (pg3Swap11 b) = pg3B2₃ ⟨a.val, by omega⟩ b ∧
    pg3B2₃ ⟨a.val + 5, by omega⟩ (pg3Swap11 b) = pg3B1₃ ⟨a.val, by omega⟩ b := by
  revert a b; decide

private lemma pg3B_v4_13 (i : Fin 3) (g : Fin 4) (b : Fin 13) :
    pg3B1i i ⟨g.val, by omega⟩ (v4Act13 g b) = v4Sgn13 g i b * pg3B1i i 0 b ∧
    pg3B2i i ⟨g.val, by omega⟩ (v4Act13 g b) = v4Sgn13 g i b * pg3B2i i 0 b := by
  revert i g b; decide

private lemma pg3B_v4_11 (g : Fin 4) (b : Fin 11) :
    pg3B1₃ ⟨g.val, by omega⟩ (v4Act11 g b) = pg3B1₃ 0 b ∧
    pg3B2₃ ⟨g.val, by omega⟩ (v4Act11 g b) = pg3B2₃ 0 b := by
  revert g b; decide

/-- `K₁ = K₂ = 4 · e₀^⊗4` on `PG3` (proved algebraically by collapsing the `10`-term sum!). -/
private lemma pg3K_eq (b0 b1 b2 : Fin 13) (b3 : Fin 11) :
    (∑ a : Fin 10, pg3P1 a * (pg3B1i 0 a b0 * pg3B1i 1 a b1 * pg3B1i 2 a b2 * pg3B1₃ a b3)) =
      (if b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 then 4 else 0) ∧
    (∑ a : Fin 10, pg3P2 a * (pg3B2i 0 a b0 * pg3B2i 1 a b1 * pg3B2i 2 a b2 * pg3B2₃ a b3)) =
      (if b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 then 4 else 0) := by
  have h1 : ∀ (x0 x1 x2 : Fin 13) (x3 : Fin 11),
      (∑ a : Fin 10, pg3P1 a * (pg3B1i 0 a x0 * pg3B1i 1 a x1 * pg3B1i 2 a x2 * pg3B1₃ a x3)) =
      (if x3 = 0 then
        pg3B1i 0 0 x0 * pg3B1i 1 0 x1 * pg3B1i 2 0 x2 +
        pg3B1i 0 1 x0 * pg3B1i 1 1 x1 * pg3B1i 2 1 x2 +
        pg3B1i 0 2 x0 * pg3B1i 1 2 x1 * pg3B1i 2 2 x2 +
        pg3B1i 0 3 x0 * pg3B1i 1 3 x1 * pg3B1i 2 3 x2 -
        4 * (pg3B1i 0 4 x0 * pg3B1i 1 4 x1 * pg3B1i 2 4 x2)
      else 0) := by
    intro x0 x1 x2 x3
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_one]
    fin_cases x3 <;> simp [pg3P1, pg3B1₃]
    ring
  have h2 : ∀ (x0 x1 x2 : Fin 13) (x3 : Fin 11),
      (∑ a : Fin 10, pg3P2 a * (pg3B2i 0 a x0 * pg3B2i 1 a x1 * pg3B2i 2 a x2 * pg3B2₃ a x3)) =
      (if x3 = 0 then
        pg3B2i 0 5 x0 * pg3B2i 1 5 x1 * pg3B2i 2 5 x2 +
        pg3B2i 0 6 x0 * pg3B2i 1 6 x1 * pg3B2i 2 6 x2 +
        pg3B2i 0 7 x0 * pg3B2i 1 7 x1 * pg3B2i 2 7 x2 +
        pg3B2i 0 8 x0 * pg3B2i 1 8 x1 * pg3B2i 2 8 x2 -
        4 * (pg3B2i 0 9 x0 * pg3B2i 1 9 x1 * pg3B2i 2 9 x2)
      else 0) := by
    intro x0 x1 x2 x3
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_one]
    fin_cases x3 <;> simp [pg3P2, pg3B2₃]
    ring
  rw [h1, h2]
  have hcore1 : ∀ x0 x1 x2 : Fin 13,
      pg3B1i 0 0 x0 * pg3B1i 1 0 x1 * pg3B1i 2 0 x2 +
      pg3B1i 0 1 x0 * pg3B1i 1 1 x1 * pg3B1i 2 1 x2 +
      pg3B1i 0 2 x0 * pg3B1i 1 2 x1 * pg3B1i 2 2 x2 +
      pg3B1i 0 3 x0 * pg3B1i 1 3 x1 * pg3B1i 2 3 x2 -
      4 * (pg3B1i 0 4 x0 * pg3B1i 1 4 x1 * pg3B1i 2 4 x2) =
      if x0 = 0 ∧ x1 = 0 ∧ x2 = 0 then 4 else 0 := by
    intro x0 x1 x2
    have hzero : ∀ (i : Fin 3) (x : Fin 13), ¬ x.val < 2 →
        pg3B1i i 0 x = 0 ∧ pg3B1i i 1 x = 0 ∧ pg3B1i i 2 x = 0 ∧ pg3B1i i 3 x = 0 ∧ pg3B1i i 4 x = 0 := by
      intro i x; revert i x; decide
    by_cases h0 : x0.val < 2
    · by_cases h1' : x1.val < 2
      · by_cases h2' : x2.val < 2
        · revert x0 x1 x2 h0 h1' h2'; decide
        · obtain ⟨z0, z1, z2, z3, z4⟩ := hzero 2 x2 h2'
          have hne : x2 ≠ 0 := fun h => h2' (by subst h; omega)
          simp [z0, z1, z2, z3, z4, hne]
      · obtain ⟨z0, z1, z2, z3, z4⟩ := hzero 1 x1 h1'
        have hne : x1 ≠ 0 := fun h => h1' (by subst h; omega)
        simp [z0, z1, z2, z3, z4, hne]
    · obtain ⟨z0, z1, z2, z3, z4⟩ := hzero 0 x0 h0
      have hne : x0 ≠ 0 := fun h => h0 (by subst h; omega)
      simp [z0, z1, z2, z3, z4, hne]
  have hcore2 : ∀ x0 x1 x2 : Fin 13,
      pg3B2i 0 5 x0 * pg3B2i 1 5 x1 * pg3B2i 2 5 x2 +
      pg3B2i 0 6 x0 * pg3B2i 1 6 x1 * pg3B2i 2 6 x2 +
      pg3B2i 0 7 x0 * pg3B2i 1 7 x1 * pg3B2i 2 7 x2 +
      pg3B2i 0 8 x0 * pg3B2i 1 8 x1 * pg3B2i 2 8 x2 -
      4 * (pg3B2i 0 9 x0 * pg3B2i 1 9 x1 * pg3B2i 2 9 x2) =
      if x0 = 0 ∧ x1 = 0 ∧ x2 = 0 then 4 else 0 := by
    intro x0 x1 x2
    have hsw5 : ∀ (i : Fin 3) (x : Fin 13), pg3B2i i 5 x = pg3B1i i 0 (pg3Swap13 x) := by intro i x; revert i x; decide
    have hsw6 : ∀ (i : Fin 3) (x : Fin 13), pg3B2i i 6 x = pg3B1i i 1 (pg3Swap13 x) := by intro i x; revert i x; decide
    have hsw7 : ∀ (i : Fin 3) (x : Fin 13), pg3B2i i 7 x = pg3B1i i 2 (pg3Swap13 x) := by intro i x; revert i x; decide
    have hsw8 : ∀ (i : Fin 3) (x : Fin 13), pg3B2i i 8 x = pg3B1i i 3 (pg3Swap13 x) := by intro i x; revert i x; decide
    have hsw9 : ∀ (i : Fin 3) (x : Fin 13), pg3B2i i 9 x = pg3B1i i 4 (pg3Swap13 x) := by intro i x; revert i x; decide
    simp_rw [hsw5, hsw6, hsw7, hsw8, hsw9]
    rw [hcore1 (pg3Swap13 x0) (pg3Swap13 x1) (pg3Swap13 x2)]
    have h0 : ∀ x : Fin 13, pg3Swap13 x = 0 ↔ x = 0 := by intro x; revert x; decide
    simp [h0]
  rw [hcore1, hcore2]
  by_cases h3 : b3 = 0 <;> simp [h3]

/-- Fast sparse evaluator for `PG3` at `a = 0` and `a = 4` (ZERO `Fin 13` inner sums!). -/
private def pg3XS_a0 (side : Bool) (W1 : Fin 13 → Fin 13 → Fin 13 → Fin 11 → ℤ)
    (S : Finset (Fin 4)) (c0 c1 c2 : Fin 13) (c3 : Fin 11) : ℤ :=
  if !side then
    let e3 : Fin 13 → Fin 13 → Fin 13 → ℤ := fun x0 x1 x2 =>
      if (3 : Fin 4) ∈ S then W1 x0 x1 x2 0 else W1 x0 x1 x2 c3
    let e2 : Fin 13 → Fin 13 → ℤ := fun x0 x1 =>
      if (2 : Fin 4) ∈ S then e3 x0 x1 0 + e3 x0 x1 1 else e3 x0 x1 c2
    let e1 : Fin 13 → ℤ := fun x0 =>
      if (1 : Fin 4) ∈ S then e2 x0 0 + e2 x0 1 else e2 x0 c1
    if (0 : Fin 4) ∈ S then e1 0 + e1 1 else e1 c0
  else
    let W2 := pg3W2 W1
    W2 (if (0 : Fin 4) ∈ S then 8 else c0) (if (1 : Fin 4) ∈ S then 8 else c1)
       (if (2 : Fin 4) ∈ S then 8 else c2) (if (3 : Fin 4) ∈ S then 6 else c3)

private def pg3XS_a4 (side : Bool) (W1 : Fin 13 → Fin 13 → Fin 13 → Fin 11 → ℤ)
    (S : Finset (Fin 4)) (c0 c1 c2 : Fin 13) (c3 : Fin 11) : ℤ :=
  if !side then
    W1 (if (0 : Fin 4) ∈ S then 1 else c0) (if (1 : Fin 4) ∈ S then 1 else c1)
       (if (2 : Fin 4) ∈ S then 1 else c2) (if (3 : Fin 4) ∈ S then 0 else c3)
  else
    let W2 := pg3W2 W1
    W2 (if (0 : Fin 4) ∈ S then 12 else c0) (if (1 : Fin 4) ∈ S then 12 else c1)
       (if (2 : Fin 4) ∈ S then 12 else c2) (if (3 : Fin 4) ∈ S then 10 else c3)

private lemma intXS4_pg3_a0 (side : Bool) (W1 : Fin 13 → Fin 13 → Fin 13 → Fin 11 → ℤ)
    (S : Finset (Fin 4)) (c0 c1 c2 : Fin 13) (c3 : Fin 11) :
    intXS4 (if side then pg3B2i 0 else pg3B1i 0) (if side then pg3B2i 1 else pg3B1i 1)
      (if side then pg3B2i 2 else pg3B1i 2) (if side then pg3B2₃ else pg3B1₃)
      (if side then pg3W2 W1 else W1) S 0 c0 c1 c2 c3 =
    pg3XS_a0 side W1 S c0 c1 c2 c3 := by
  unfold intXS4 pg3XS_a0
  have hreorg : ∀ (f0 f1 f2 : Fin 13 → ℤ) (f3 : Fin 11 → ℤ) (W : Fin 13 → Fin 13 → Fin 13 → Fin 11 → ℤ),
      (∑ x0 : Fin 13, ∑ x1 : Fin 13, ∑ x2 : Fin 13, ∑ x3 : Fin 11,
        f0 x0 * f1 x1 * f2 x2 * f3 x3 * W x0 x1 x2 x3) =
      ∑ x0 : Fin 13, f0 x0 *
        (∑ x1 : Fin 13, f1 x1 *
          (∑ x2 : Fin 13, f2 x2 * (∑ x3 : Fin 11, f3 x3 * W x0 x1 x2 x3))) := by
    intro f0 f1 f2 f3 W
    apply Finset.sum_congr rfl; intro x0 _
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x1 _
    apply Finset.sum_congr rfl; intro x2 _
    apply Finset.sum_congr rfl; intro x3 _; ring
  rw [hreorg]
  have hstep : ∀ {n : ℕ} (P : Prop) [Decidable P] (B : Fin n → ℤ) (c : Fin n) (g : Fin n → ℤ),
      (∑ x : Fin n, (if P then B x else if x = c then 1 else 0) * g x) =
      if P then ∑ x : Fin n, B x * g x else g c := by
    intro n P _ B c g
    by_cases hP : P
    · simp [hP]
    · simp only [hP, ↓reduceIte]
      rw [Finset.sum_eq_single c]; · simp
      · intro x _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ c) h
  have h1i : ∀ (i : Fin 3) (g : Fin 13 → ℤ), (∑ x : Fin 13, pg3B1i i 0 x * g x) = g 0 + g 1 := by
    intro i g; fin_cases i <;> simp [Fin.sum_univ_succ, pg3B1i, v4Sign]
  have h2i : ∀ (i : Fin 3) (g : Fin 13 → ℤ), (∑ x : Fin 13, pg3B2i i 0 x * g x) = g 8 := by
    intro i g; fin_cases i <;> simp [Fin.sum_univ_succ, pg3B2i]
  have h13 : ∀ g : Fin 11 → ℤ, (∑ x : Fin 11, pg3B1₃ 0 x * g x) = g 0 := by
    intro g; simp [Fin.sum_univ_succ, pg3B1₃]
  have h23 : ∀ g : Fin 11 → ℤ, (∑ x : Fin 11, pg3B2₃ 0 x * g x) = g 6 := by
    intro g; simp [Fin.sum_univ_succ, pg3B2₃]
  cases side
  · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, hstep, h13, h1i]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hstep, h23, h2i]
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [h0, h1, h2, h3]

private lemma intXS4_pg3_a4 (side : Bool) (W1 : Fin 13 → Fin 13 → Fin 13 → Fin 11 → ℤ)
    (S : Finset (Fin 4)) (c0 c1 c2 : Fin 13) (c3 : Fin 11) :
    intXS4 (if side then pg3B2i 0 else pg3B1i 0) (if side then pg3B2i 1 else pg3B1i 1)
      (if side then pg3B2i 2 else pg3B1i 2) (if side then pg3B2₃ else pg3B1₃)
      (if side then pg3W2 W1 else W1) S 4 c0 c1 c2 c3 =
    pg3XS_a4 side W1 S c0 c1 c2 c3 := by
  unfold intXS4 pg3XS_a4
  have hreorg : ∀ (f0 f1 f2 : Fin 13 → ℤ) (f3 : Fin 11 → ℤ) (W : Fin 13 → Fin 13 → Fin 13 → Fin 11 → ℤ),
      (∑ x0 : Fin 13, ∑ x1 : Fin 13, ∑ x2 : Fin 13, ∑ x3 : Fin 11,
        f0 x0 * f1 x1 * f2 x2 * f3 x3 * W x0 x1 x2 x3) =
      ∑ x0 : Fin 13, f0 x0 *
        (∑ x1 : Fin 13, f1 x1 *
          (∑ x2 : Fin 13, f2 x2 * (∑ x3 : Fin 11, f3 x3 * W x0 x1 x2 x3))) := by
    intro f0 f1 f2 f3 W
    apply Finset.sum_congr rfl; intro x0 _
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x1 _
    apply Finset.sum_congr rfl; intro x2 _
    apply Finset.sum_congr rfl; intro x3 _; ring
  rw [hreorg]
  have hstep : ∀ {n : ℕ} (P : Prop) [Decidable P] (B : Fin n → ℤ) (c : Fin n) (g : Fin n → ℤ),
      (∑ x : Fin n, (if P then B x else if x = c then 1 else 0) * g x) =
      if P then ∑ x : Fin n, B x * g x else g c := by
    intro n P _ B c g
    by_cases hP : P
    · simp [hP]
    · simp only [hP, ↓reduceIte]
      rw [Finset.sum_eq_single c]; · simp
      · intro x _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ c) h
  have h1i : ∀ (i : Fin 3) (g : Fin 13 → ℤ), (∑ x : Fin 13, pg3B1i i 4 x * g x) = g 1 := by
    intro i g; fin_cases i <;> simp [Fin.sum_univ_succ, pg3B1i]
  have h2i : ∀ (i : Fin 3) (g : Fin 13 → ℤ), (∑ x : Fin 13, pg3B2i i 4 x * g x) = g 12 := by
    intro i g; fin_cases i <;> simp [Fin.sum_univ_succ, pg3B2i]
  have h13 : ∀ g : Fin 11 → ℤ, (∑ x : Fin 11, pg3B1₃ 4 x * g x) = g 0 := by
    intro g; simp [Fin.sum_univ_succ, pg3B1₃]
  have h23 : ∀ g : Fin 11 → ℤ, (∑ x : Fin 11, pg3B2₃ 4 x * g x) = g 10 := by
    intro g; simp [Fin.sum_univ_succ, pg3B2₃]
  cases side
  · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, hstep, h13, h1i]
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [h0, h1, h2, h3]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hstep, h23, h2i]
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [h0, h1, h2, h3]

private lemma v4Act13_invol (g : Fin 4) (x : Fin 13) : v4Act13 g (v4Act13 g x) = x := by
  revert g x; decide

private lemma v4Act11_invol (g : Fin 4) (x : Fin 11) : v4Act11 g (v4Act11 g x) = x := by
  revert g x; decide

/-- **Master `V₄ × ℤ₂`-Equivariant `PG3` Obstruction Engine (`pg3_not_PGIdentifiable_of_reduced`):**
Reduces ALL `10` values of `a` to ONLY `a = 0` and `a = 4` (with sparse O(1) evaluators `pg3XS_a0`
and `pg3XS_a4`) via pure algebraic `V₄ × ℤ₂` symmetry! -/
private theorem pg3_not_PGIdentifiable_of_reduced (ℱ : Finset (Finset (Fin 4)))
    (base : Fin 13 → Fin 13 → Fin 13 → Fin 11 → ℤ)
    (hbase0 : base 0 0 0 0 ≠ 0)
    (hA0 : ∀ S ∈ ℱ, ∀ c0 c1 c2 c3,
      pg3XS_a0 false (pg3LiftV4 base) S c0 c1 c2 c3 = pg3XS_a0 true (pg3LiftV4 base) S c0 c1 c2 c3)
    (hA4 : ∀ S ∈ ℱ, ∀ c0 c1 c2 c3,
      pg3XS_a4 false (pg3LiftV4 base) S c0 c1 c2 c3 = pg3XS_a4 true (pg3LiftV4 base) S c0 c1 c2 c3) :
    ¬ PGIdentifiable (diamondGraph 4) (diamondPremises 4 ℱ) {vE 4} ∅ := by
  let W1 := pg3LiftV4 base
  let W2 := pg3W2 W1
  refine not_PGIdentifiable_of_intTwin4 ℱ pg3P1 pg3P2
    (pg3B1i 0) (pg3B2i 0) (pg3B1i 1) (pg3B2i 1) (pg3B1i 2) (pg3B2i 2) pg3B1₃ pg3B2₃ W1 W2
    (fun b0 b1 b2 b3 => by rw [(pg3K_eq b0 b1 b2 b3).1, (pg3K_eq b0 b1 b2 b3).2]) ?_ ?_
  · -- First show `a < 5` holds for all `S ∈ ℱ, c0..c3` using `hA0`, `hA4`, and `V₄`-equivariance!
    have hLt5 : ∀ S ∈ ℱ, ∀ (a : Fin 5) (c0 c1 c2 : Fin 13) (c3 : Fin 11),
        intXS4 (pg3B1i 0) (pg3B1i 1) (pg3B1i 2) pg3B1₃ W1 S ⟨a.val, by omega⟩ c0 c1 c2 c3 =
        intXS4 (pg3B2i 0) (pg3B2i 1) (pg3B2i 2) pg3B2₃ W2 S ⟨a.val, by omega⟩ c0 c1 c2 c3 := by
      intro S hS a c0 c1 c2 c3
      by_cases ha4 : a.val = 4
      · have haeq : (⟨a.val, by omega⟩ : Fin 10) = 4 := Fin.ext ha4
        rw [haeq]
        have hL := intXS4_pg3_a4 false W1 S c0 c1 c2 c3
        have hR := intXS4_pg3_a4 true W1 S c0 c1 c2 c3
        simp only [Bool.false_eq_true, ↓reduceIte] at hL hR
        dsimp only [W2]
        rw [hL, hR]; exact hA4 S hS c0 c1 c2 c3
      · let g : Fin 4 := ⟨a.val, by omega⟩
        have haeq : (⟨a.val, by omega⟩ : Fin 10) = ⟨g.val, by omega⟩ := rfl
        rw [haeq]
        -- Change variables `x_i ↦ v4Act g x_i` (bijection since `v4Act g` is an involution!)
        let e13 : Fin 13 ≃ Fin 13 :=
          { toFun := v4Act13 g, invFun := v4Act13 g, left_inv := v4Act13_invol g, right_inv := v4Act13_invol g }
        let e11 : Fin 11 ≃ Fin 11 :=
          { toFun := v4Act11 g, invFun := v4Act11 g, left_inv := v4Act11_invol g, right_inv := v4Act11_invol g }
        have hv4_eq : ∀ (side : Bool),
            intXS4 (if side then pg3B2i 0 else pg3B1i 0) (if side then pg3B2i 1 else pg3B1i 1)
              (if side then pg3B2i 2 else pg3B1i 2) (if side then pg3B2₃ else pg3B1₃)
              (if side then W2 else W1) S ⟨g.val, by omega⟩ c0 c1 c2 c3 =
            (if (0 : Fin 4) ∈ S then 1 else v4Sgn13 g 0 (v4Act13 g c0)) *
            (if (1 : Fin 4) ∈ S then 1 else v4Sgn13 g 1 (v4Act13 g c1)) *
            (if (2 : Fin 4) ∈ S then 1 else v4Sgn13 g 2 (v4Act13 g c2)) *
            intXS4 (if side then pg3B2i 0 else pg3B1i 0) (if side then pg3B2i 1 else pg3B1i 1)
              (if side then pg3B2i 2 else pg3B1i 2) (if side then pg3B2₃ else pg3B1₃)
              (if side then W2 else W1) S 0
              (v4Act13 g c0) (v4Act13 g c1) (v4Act13 g c2) (v4Act11 g c3) := by
          intro side
          unfold intXS4
          simp_rw [Finset.mul_sum]
          rw [← Equiv.sum_comp e13]; apply Finset.sum_congr rfl; intro x0 _
          rw [← Equiv.sum_comp e13]; apply Finset.sum_congr rfl; intro x1 _
          rw [← Equiv.sum_comp e13]; apply Finset.sum_congr rfl; intro x2 _
          rw [← Equiv.sum_comp e11]; apply Finset.sum_congr rfl; intro x3 _
          have hW : (if side then W2 else W1) (v4Act13 g x0) (v4Act13 g x1) (v4Act13 g x2) (v4Act11 g x3) =
              v4Sgn13 g 0 x0 * v4Sgn13 g 1 x1 * v4Sgn13 g 2 x2 * (if side then W2 else W1) x0 x1 x2 x3 := by
            cases side
            · simpa using pg3LiftV4_equiv base g x0 x1 x2 x3
            · simpa using pg3W2_equiv base g x0 x1 x2 x3
          have hB13 : ∀ (i : Fin 3) (x : Fin 13),
              (if side then pg3B2i i else pg3B1i i) ⟨g.val, by omega⟩ (v4Act13 g x) =
              v4Sgn13 g i x * (if side then pg3B2i i else pg3B1i i) 0 x := by
            intro i x; cases side
            · exact (pg3B_v4_13 i g x).1
            · exact (pg3B_v4_13 i g x).2
          have hB11 : ∀ (x : Fin 11),
              (if side then pg3B2₃ else pg3B1₃) ⟨g.val, by omega⟩ (v4Act11 g x) =
              (if side then pg3B2₃ else pg3B1₃) 0 x := by
            intro x; cases side
            · exact (pg3B_v4_11 g x).1
            · exact (pg3B_v4_11 g x).2
          have heq13 : ∀ (x c : Fin 13), (v4Act13 g x = c) ↔ (x = v4Act13 g c) := fun x c =>
            ⟨fun h => by rw [← h, v4Act13_invol], fun h => by rw [h, v4Act13_invol]⟩
          have heq11 : ∀ (x c : Fin 11), (v4Act11 g x = c) ↔ (x = v4Act11 g c) := fun x c =>
            ⟨fun h => by rw [← h, v4Act11_invol], fun h => by rw [h, v4Act11_invol]⟩
          simp only [e13, e11, Equiv.coe_fn_mk, hW, hB13, hB11, heq13, heq11]
          have hfac : ∀ (P : Prop) [Decidable P] (i : Fin 3) (Bval : ℤ) (x c : Fin 13),
              (if P then v4Sgn13 g i x * Bval else if x = v4Act13 g c then 1 else 0) * v4Sgn13 g i x =
              (if P then 1 else v4Sgn13 g i (v4Act13 g c)) *
              (if P then Bval else if x = v4Act13 g c then 1 else 0) := by
            intro P _ i Bval x c
            by_cases hP : P
            · simp only [hP, ↓reduceIte, one_mul]
              calc v4Sgn13 g i x * Bval * v4Sgn13 g i x = (v4Sgn13 g i x * v4Sgn13 g i x) * Bval := by ring
                _ = 1 * Bval := by rw [v4Sgn13_sq]
                _ = Bval := one_mul _
            · by_cases hxc : x = v4Act13 g c
              · subst hxc; simp [hP]
              · simp [hP, hxc]
          calc (if (0 : Fin 4) ∈ S then v4Sgn13 g 0 x0 * (if side then pg3B2i 0 else pg3B1i 0) 0 x0
                  else if x0 = v4Act13 g c0 then 1 else 0) *
                (if (1 : Fin 4) ∈ S then v4Sgn13 g 1 x1 * (if side then pg3B2i 1 else pg3B1i 1) 0 x1
                  else if x1 = v4Act13 g c1 then 1 else 0) *
                (if (2 : Fin 4) ∈ S then v4Sgn13 g 2 x2 * (if side then pg3B2i 2 else pg3B1i 2) 0 x2
                  else if x2 = v4Act13 g c2 then 1 else 0) *
                (if (3 : Fin 4) ∈ S then (if side then pg3B2₃ else pg3B1₃) 0 x3
                  else if x3 = v4Act11 g c3 then 1 else 0) *
                (v4Sgn13 g 0 x0 * v4Sgn13 g 1 x1 * v4Sgn13 g 2 x2 * (if side then W2 else W1) x0 x1 x2 x3)
              = ((if (0 : Fin 4) ∈ S then v4Sgn13 g 0 x0 * (if side then pg3B2i 0 else pg3B1i 0) 0 x0
                    else if x0 = v4Act13 g c0 then 1 else 0) * v4Sgn13 g 0 x0) *
                ((if (1 : Fin 4) ∈ S then v4Sgn13 g 1 x1 * (if side then pg3B2i 1 else pg3B1i 1) 0 x1
                    else if x1 = v4Act13 g c1 then 1 else 0) * v4Sgn13 g 1 x1) *
                ((if (2 : Fin 4) ∈ S then v4Sgn13 g 2 x2 * (if side then pg3B2i 2 else pg3B1i 2) 0 x2
                    else if x2 = v4Act13 g c2 then 1 else 0) * v4Sgn13 g 2 x2) *
                (if (3 : Fin 4) ∈ S then (if side then pg3B2₃ else pg3B1₃) 0 x3
                  else if x3 = v4Act11 g c3 then 1 else 0) *
                (if side then W2 else W1) x0 x1 x2 x3 := by ring
            _ = _ := by
                rw [hfac ((0 : Fin 4) ∈ S) 0 _ x0 c0,
                    hfac ((1 : Fin 4) ∈ S) 1 _ x1 c1,
                    hfac ((2 : Fin 4) ∈ S) 2 _ x2 c2]
                ring
        have hL := hv4_eq false
        have hR := hv4_eq true
        simp only [Bool.false_eq_true, ↓reduceIte] at hL hR
        have h0L := intXS4_pg3_a0 false W1 S (v4Act13 g c0) (v4Act13 g c1) (v4Act13 g c2) (v4Act11 g c3)
        have h0R := intXS4_pg3_a0 true W1 S (v4Act13 g c0) (v4Act13 g c1) (v4Act13 g c2) (v4Act11 g c3)
        simp only [Bool.false_eq_true, ↓reduceIte] at h0L h0R
        dsimp only [W2] at hR ⊢
        rw [hL, hR, h0L, h0R]
        dsimp only [W1]
        rw [hA0 S hS (v4Act13 g c0) (v4Act13 g c1) (v4Act13 g c2) (v4Act11 g c3)]
    -- Now handle ALL `a : Fin 10` via `ℤ₂` side-swap!
    intro S hS a c0 c1 c2 c3
    by_cases ha5 : a.val < 5
    · exact hLt5 S hS ⟨a.val, ha5⟩ c0 c1 c2 c3
    · let a' : Fin 5 := ⟨a.val - 5, by omega⟩
      have haeq : a = ⟨a'.val + 5, by omega⟩ := Fin.ext (by dsimp [a']; omega)
      rw [haeq]
      let e13 : Fin 13 ≃ Fin 13 :=
        { toFun := pg3Swap13, invFun := pg3Swap13, left_inv := pg3Swap13_invol, right_inv := pg3Swap13_invol }
      let e11 : Fin 11 ≃ Fin 11 :=
        { toFun := pg3Swap11, invFun := pg3Swap11, left_inv := pg3Swap11_invol, right_inv := pg3Swap11_invol }
      have hsw_lhs :
          intXS4 (pg3B1i 0) (pg3B1i 1) (pg3B1i 2) pg3B1₃ W1 S ⟨a'.val + 5, by omega⟩ c0 c1 c2 c3 =
          -intXS4 (pg3B2i 0) (pg3B2i 1) (pg3B2i 2) pg3B2₃ W2 S ⟨a'.val, by omega⟩
            (pg3Swap13 c0) (pg3Swap13 c1) (pg3Swap13 c2) (pg3Swap11 c3) := by
        unfold intXS4
        simp_rw [← Finset.sum_neg_distrib]
        rw [← Equiv.sum_comp e13]; apply Finset.sum_congr rfl; intro x0 _
        rw [← Equiv.sum_comp e13]; apply Finset.sum_congr rfl; intro x1 _
        rw [← Equiv.sum_comp e13]; apply Finset.sum_congr rfl; intro x2 _
        rw [← Equiv.sum_comp e11]; apply Finset.sum_congr rfl; intro x3 _
        have hW : W1 (pg3Swap13 x0) (pg3Swap13 x1) (pg3Swap13 x2) (pg3Swap11 x3) = -W2 x0 x1 x2 x3 := by
          simp [W2, pg3W2]
        have heq13 : ∀ (x c : Fin 13), (pg3Swap13 x = c) ↔ (x = pg3Swap13 c) := fun x c =>
          ⟨fun h => by rw [← h, pg3Swap13_invol], fun h => by rw [h, pg3Swap13_invol]⟩
        have heq11 : ∀ (x c : Fin 11), (pg3Swap11 x = c) ↔ (x = pg3Swap11 c) := fun x c =>
          ⟨fun h => by rw [← h, pg3Swap11_invol], fun h => by rw [h, pg3Swap11_invol]⟩
        simp only [e13, e11, Equiv.coe_fn_mk, (pg3B_swap13 0 a' x0).1, (pg3B_swap13 1 a' x1).1,
          (pg3B_swap13 2 a' x2).1, (pg3B_swap11 a' x3).1, hW, heq13, heq11]
        ring
      have hsw_rhs :
          intXS4 (pg3B2i 0) (pg3B2i 1) (pg3B2i 2) pg3B2₃ W2 S ⟨a'.val + 5, by omega⟩ c0 c1 c2 c3 =
          -intXS4 (pg3B1i 0) (pg3B1i 1) (pg3B1i 2) pg3B1₃ W1 S ⟨a'.val, by omega⟩
            (pg3Swap13 c0) (pg3Swap13 c1) (pg3Swap13 c2) (pg3Swap11 c3) := by
        unfold intXS4
        simp_rw [← Finset.sum_neg_distrib]
        rw [← Equiv.sum_comp e13]; apply Finset.sum_congr rfl; intro x0 _
        rw [← Equiv.sum_comp e13]; apply Finset.sum_congr rfl; intro x1 _
        rw [← Equiv.sum_comp e13]; apply Finset.sum_congr rfl; intro x2 _
        rw [← Equiv.sum_comp e11]; apply Finset.sum_congr rfl; intro x3 _
        have hW : W2 (pg3Swap13 x0) (pg3Swap13 x1) (pg3Swap13 x2) (pg3Swap11 x3) = -W1 x0 x1 x2 x3 := by
          simp [W2, pg3W2, pg3Swap13_invol, pg3Swap11_invol]
        have heq13 : ∀ (x c : Fin 13), (pg3Swap13 x = c) ↔ (x = pg3Swap13 c) := fun x c =>
          ⟨fun h => by rw [← h, pg3Swap13_invol], fun h => by rw [h, pg3Swap13_invol]⟩
        have heq11 : ∀ (x c : Fin 11), (pg3Swap11 x = c) ↔ (x = pg3Swap11 c) := fun x c =>
          ⟨fun h => by rw [← h, pg3Swap11_invol], fun h => by rw [h, pg3Swap11_invol]⟩
        simp only [e13, e11, Equiv.coe_fn_mk, (pg3B_swap13 0 a' x0).2, (pg3B_swap13 1 a' x1).2,
          (pg3B_swap13 2 a' x2).2, (pg3B_swap11 a' x3).2, hW, heq13, heq11]
        ring
      rw [hsw_lhs, hsw_rhs]
      exact congrArg Neg.neg (hLt5 S hS a' (pg3Swap13 c0) (pg3Swap13 c1) (pg3Swap13 c2) (pg3Swap11 c3)).symm
  · -- Target separation: `T1 = 4 * base 0 0 0 0 ≠ -4 * base 0 0 0 0 = T2`!
    have hsum1 : (∑ b0 : Fin 13, ∑ b1 : Fin 13, ∑ b2 : Fin 13, ∑ b3 : Fin 11,
        (∑ a : Fin 10, pg3P1 a * (pg3B1i 0 a b0 * pg3B1i 1 a b1 * pg3B1i 2 a b2 * pg3B1₃ a b3)) *
          W1 b0 b1 b2 b3) = 4 * W1 0 0 0 0 := by
      simp_rw [fun b0 b1 b2 b3 => (pg3K_eq b0 b1 b2 b3).1]
      rw [Finset.sum_eq_single (0 : Fin 13)]
      · rw [Finset.sum_eq_single (0 : Fin 13)]
        · rw [Finset.sum_eq_single (0 : Fin 13)]
          · rw [Finset.sum_eq_single (0 : Fin 11)]
            · simp
            · intro b3 _ h; simp [h]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro b2 _ h; simp [h]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b1 _ h; simp [h]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b0 _ h; simp [h]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum2 : (∑ b0 : Fin 13, ∑ b1 : Fin 13, ∑ b2 : Fin 13, ∑ b3 : Fin 11,
        (∑ a : Fin 10, pg3P2 a * (pg3B2i 0 a b0 * pg3B2i 1 a b1 * pg3B2i 2 a b2 * pg3B2₃ a b3)) *
          W2 b0 b1 b2 b3) = 4 * W2 0 0 0 0 := by
      simp_rw [fun b0 b1 b2 b3 => (pg3K_eq b0 b1 b2 b3).2]
      rw [Finset.sum_eq_single (0 : Fin 13)]
      · rw [Finset.sum_eq_single (0 : Fin 13)]
        · rw [Finset.sum_eq_single (0 : Fin 13)]
          · rw [Finset.sum_eq_single (0 : Fin 11)]
            · simp
            · intro b3 _ h; simp [h]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro b2 _ h; simp [h]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b1 _ h; simp [h]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b0 _ h; simp [h]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hW10 : W1 0 0 0 0 = base 0 0 0 0 := by
      simp [W1, pg3LiftV4, v4Label13, v4Label11, v4Sgn13]
    have hW20 : W2 0 0 0 0 = -base 0 0 0 0 := by
      simp [W2, pg3W2, pg3Swap13, pg3Swap11, hW10]
    rw [hsum1, hsum2, hW10, hW20]
    omega

/-! #### Part 3C: `M3` (`O3 ⊆ M3`) Non-Identifiability via `PG3` -/

/-- Open minimal family `O3 = {{0}, {1}, {2}, {0,1,2}, {0,1,3}, {0,1,2,3}}`. -/
def F4_O3 : Finset (Finset (Fin 4)) :=
  {{0}, {1}, {2}, {0, 1, 2}, {0, 1, 3}, {0, 1, 2, 3}}

/-- Maximal open superset `M3` of `O3`: `{{0}, {1}, {2}, {0,1,2}, {0,1,3}, {0,2,3}, {1,2,3}, {0,1,2,3}}`. -/
def F4_M3 : Finset (Finset (Fin 4)) :=
  {{0}, {1}, {2}, {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}}

private def m3W1Base (b0 b1 b2 : Fin 13) (b3 : Fin 11) : ℤ :=
  match b0.val with
  | 0 => match b1.val with
    | 0 => match b2.val with
      | 0 => match b3.val with | 0 => 4 | 6 => -3 | _ => 0
      | 1 => match b3.val with | 6 => -1 | _ => 0
      | 3 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 2 | 3 => 2 | 4 => 4 | _ => 0
      | 7 => match b3.val with | 1 => 1 | _ => 0
      | 8 => match b3.val with | 0 => 4 | 6 => 2 | 9 => 2 | _ => 0
      | 12 => match b3.val with | 6 => 1 | _ => 0
      | _ => 0
    | 1 => match b2.val with
      | 0 => match b3.val with | 6 => -1 | _ => 0
      | 1 => match b3.val with | 6 => 1 | _ => 0
      | 8 => match b3.val with | 6 => 2 | 9 => -2 | _ => 0
      | 12 => match b3.val with | 6 => 1 | _ => 0
      | _ => 0
    | 2 => match b2.val with
      | 3 => match b3.val with | 2 => -2 | 3 => 2 | _ => 0
      | 7 => match b3.val with | 1 => -1 | _ => 0
      | _ => 0
    | 3 => match b2.val with
      | 0 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 2 | 3 => 4 | 4 => 2 | _ => 0
      | 2 => match b3.val with | 2 => -2 | 4 => 2 | _ => 0
      | 3 => match b3.val with | 0 => -4 | 1 => -4 | _ => 0
      | 4 => match b3.val with | 0 => -4 | 3 => -4 | _ => 0
      | 5 => match b3.val with | 0 => -4 | 3 => -4 | _ => 0
      | 6 => match b3.val with | 0 => -4 | 1 => -4 | _ => 0
      | 7 => match b3.val with | 1 => -2 | 3 => 2 | _ => 0
      | 8 => match b3.val with | 0 => 4 | 6 => -4 | 7 => -2 | 8 => -2 | 9 => -4 | _ => 0
      | 9 => match b3.val with | 0 => 4 | 6 => -2 | 7 => -4 | 8 => -4 | 9 => -2 | _ => 0
      | 10 => match b3.val with | 0 => 4 | 6 => -2 | 7 => -4 | 8 => -4 | 9 => -2 | _ => 0
      | 11 => match b3.val with | 0 => 4 | 6 => -4 | 7 => -2 | 8 => -2 | 9 => -4 | _ => 0
      | 12 => match b3.val with | 6 => -1 | 7 => 1 | 8 => 1 | 9 => -1 | _ => 0
      | _ => 0
    | 7 => match b2.val with
      | 0 => match b3.val with | 1 => 1 | _ => 0
      | 2 => match b3.val with | 1 => -1 | _ => 0
      | 3 => match b3.val with | 1 => -2 | 4 => 2 | _ => 0
      | 7 => match b3.val with | 1 => -1 | _ => 0
      | _ => 0
    | 8 => match b2.val with
      | 0 => match b3.val with | 0 => 4 | 6 => 2 | 8 => 2 | _ => 0
      | 1 => match b3.val with | 6 => 2 | 8 => -2 | _ => 0
      | 3 => match b3.val with | 0 => 4 | 6 => -4 | 7 => -2 | 8 => -4 | 9 => -2 | _ => 0
      | 4 => match b3.val with | 0 => 4 | 6 => -4 | 7 => -2 | 8 => -4 | 9 => -2 | _ => 0
      | 5 => match b3.val with | 0 => 4 | 6 => -4 | 7 => -2 | 8 => -4 | 9 => -2 | _ => 0
      | 6 => match b3.val with | 0 => 4 | 6 => -4 | 7 => -2 | 8 => -4 | 9 => -2 | _ => 0
      | 8 => match b3.val with | 0 => 4 | 6 => 4 | 7 => -24 | 8 => 4 | 9 => 4 | _ => 0
      | 9 => match b3.val with | 0 => 4 | 6 => 4 | 7 => 4 | 8 => 4 | 9 => -24 | _ => 0
      | 10 => match b3.val with | 0 => 4 | 6 => 4 | 7 => 4 | 8 => 4 | 9 => -24 | _ => 0
      | 11 => match b3.val with | 0 => 4 | 6 => 4 | 7 => -24 | 8 => 4 | 9 => 4 | _ => 0
      | 12 => match b3.val with | 7 => -14 | 9 => 14 | _ => 0
      | _ => 0
    | 12 => match b2.val with
      | 0 => match b3.val with | 6 => 1 | _ => 0
      | 1 => match b3.val with | 6 => 1 | _ => 0
      | 3 => match b3.val with | 6 => -1 | 7 => 1 | 8 => -1 | 9 => 1 | _ => 0
      | 8 => match b3.val with | 7 => -14 | 8 => 14 | _ => 0
      | 12 => match b3.val with | 6 => -7 | _ => 0
      | _ => 0
    | _ => 0
  | 1 => match b1.val with
    | 0 => match b2.val with
      | 0 => match b3.val with | 6 => -1 | _ => 0
      | 1 => match b3.val with | 6 => 1 | _ => 0
      | 8 => match b3.val with | 6 => 2 | 9 => -2 | _ => 0
      | 12 => match b3.val with | 6 => 1 | _ => 0
      | _ => 0
    | 1 => match b2.val with
      | 0 => match b3.val with | 6 => 1 | _ => 0
      | 1 => match b3.val with | 6 => 7 | _ => 0
      | 8 => match b3.val with | 6 => -2 | 7 => -4 | 8 => -4 | 9 => -2 | _ => 0
      | 12 => match b3.val with | 6 => -3 | _ => 0
      | _ => 0
    | 3 => match b2.val with
      | 8 => match b3.val with | 7 => -2 | 8 => 2 | _ => 0
      | 9 => match b3.val with | 6 => -2 | 9 => 2 | _ => 0
      | 10 => match b3.val with | 6 => -2 | 9 => 2 | _ => 0
      | 11 => match b3.val with | 7 => -2 | 8 => 2 | _ => 0
      | 12 => match b3.val with | 6 => 1 | 7 => -1 | 8 => 1 | 9 => -1 | _ => 0
      | _ => 0
    | 8 => match b2.val with
      | 0 => match b3.val with | 6 => 2 | 8 => -2 | _ => 0
      | 1 => match b3.val with | 6 => -2 | 7 => -4 | 8 => -2 | 9 => -4 | _ => 0
      | 3 => match b3.val with | 7 => -2 | 9 => 2 | _ => 0
      | 4 => match b3.val with | 7 => -2 | 9 => 2 | _ => 0
      | 5 => match b3.val with | 7 => -2 | 9 => 2 | _ => 0
      | 6 => match b3.val with | 7 => -2 | 9 => 2 | _ => 0
      | 8 => match b3.val with | 7 => 28 | _ => 0
      | 9 => match b3.val with | 9 => -28 | _ => 0
      | 10 => match b3.val with | 9 => -28 | _ => 0
      | 11 => match b3.val with | 7 => 28 | _ => 0
      | 12 => match b3.val with | 7 => 14 | 9 => 14 | _ => 0
      | _ => 0
    | 12 => match b2.val with
      | 0 => match b3.val with | 6 => 1 | _ => 0
      | 1 => match b3.val with | 6 => -3 | _ => 0
      | 3 => match b3.val with | 6 => 1 | 7 => -1 | 8 => -1 | 9 => 1 | _ => 0
      | 8 => match b3.val with | 7 => 14 | 8 => 14 | _ => 0
      | 12 => match b3.val with | 6 => 7 | _ => 0
      | _ => 0
    | _ => 0
  | 2 => match b1.val with
    | 0 => match b2.val with
      | 3 => match b3.val with | 2 => 2 | 3 => -2 | _ => 0
      | 7 => match b3.val with | 1 => -1 | _ => 0
      | _ => 0
    | 2 => match b2.val with
      | 3 => match b3.val with | 1 => -8 | 2 => -6 | 3 => -6 | 4 => -8 | _ => 0
      | 7 => match b3.val with | 1 => -7 | _ => 0
      | _ => 0
    | 3 => match b2.val with
      | 0 => match b3.val with | 2 => 2 | 4 => -2 | _ => 0
      | 2 => match b3.val with | 1 => -8 | 2 => -6 | 3 => -8 | 4 => -6 | _ => 0
      | 3 => match b3.val with | 2 => 4 | 3 => 4 | 4 => 4 | _ => 0
      | 4 => match b3.val with | 1 => -4 | 2 => -4 | 4 => -4 | _ => 0
      | 5 => match b3.val with | 1 => -4 | 2 => -4 | 4 => -4 | _ => 0
      | 6 => match b3.val with | 2 => 4 | 3 => 4 | 4 => 4 | _ => 0
      | 7 => match b3.val with | 1 => 2 | 2 => 4 | 3 => 2 | 4 => 4 | _ => 0
      | _ => 0
    | 7 => match b2.val with
      | 0 => match b3.val with | 1 => -1 | _ => 0
      | 2 => match b3.val with | 1 => -7 | _ => 0
      | 3 => match b3.val with | 1 => 2 | 2 => 4 | 3 => 4 | 4 => 2 | _ => 0
      | 7 => match b3.val with | 1 => 3 | _ => 0
      | _ => 0
    | _ => 0
  | 3 => match b1.val with
    | 0 => match b2.val with
      | 0 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 3 => 2 | 4 => 2 | _ => 0
      | 2 => match b3.val with | 3 => -2 | 4 => 2 | _ => 0
      | 3 => match b3.val with | 0 => -4 | 1 => -4 | _ => 0
      | 4 => match b3.val with | 0 => -4 | 2 => -4 | _ => 0
      | 5 => match b3.val with | 0 => -4 | 2 => -4 | _ => 0
      | 6 => match b3.val with | 0 => -4 | 1 => -4 | _ => 0
      | 7 => match b3.val with | 1 => -2 | 2 => 2 | _ => 0
      | 8 => match b3.val with | 0 => 4 | 6 => -4 | 7 => -2 | 8 => -2 | 9 => -4 | _ => 0
      | 9 => match b3.val with | 0 => 4 | 6 => -2 | 7 => -4 | 8 => -4 | 9 => -2 | _ => 0
      | 10 => match b3.val with | 0 => 4 | 6 => -2 | 7 => -4 | 8 => -4 | 9 => -2 | _ => 0
      | 11 => match b3.val with | 0 => 4 | 6 => -4 | 7 => -2 | 8 => -2 | 9 => -4 | _ => 0
      | 12 => match b3.val with | 6 => -1 | 7 => 1 | 8 => 1 | 9 => -1 | _ => 0
      | _ => 0
    | 1 => match b2.val with
      | 8 => match b3.val with | 7 => 2 | 8 => -2 | _ => 0
      | 9 => match b3.val with | 6 => -2 | 9 => 2 | _ => 0
      | 10 => match b3.val with | 6 => -2 | 9 => 2 | _ => 0
      | 11 => match b3.val with | 7 => 2 | 8 => -2 | _ => 0
      | 12 => match b3.val with | 6 => 1 | 7 => 1 | 8 => -1 | 9 => -1 | _ => 0
      | _ => 0
    | 2 => match b2.val with
      | 0 => match b3.val with | 3 => 2 | 4 => -2 | _ => 0
      | 2 => match b3.val with | 1 => -8 | 2 => -8 | 3 => -6 | 4 => -6 | _ => 0
      | 3 => match b3.val with | 2 => 4 | 3 => 4 | 4 => 4 | _ => 0
      | 4 => match b3.val with | 1 => -4 | 3 => -4 | 4 => -4 | _ => 0
      | 5 => match b3.val with | 1 => -4 | 3 => -4 | 4 => -4 | _ => 0
      | 6 => match b3.val with | 2 => 4 | 3 => 4 | 4 => 4 | _ => 0
      | 7 => match b3.val with | 1 => 2 | 2 => 2 | 3 => 4 | 4 => 4 | _ => 0
      | _ => 0
    | 3 => match b2.val with
      | 0 => match b3.val with | 0 => -4 | 1 => -4 | _ => 0
      | 2 => match b3.val with | 2 => 4 | 3 => 4 | 4 => 4 | _ => 0
      | 3 => match b3.val with | 0 => -4 | 1 => -4 | 2 => -4 | 3 => -4 | 4 => -4 | _ => 0
      | 4 => match b3.val with | 0 => -4 | 1 => -4 | 2 => -4 | 3 => -4 | 4 => 52 | _ => 0
      | 5 => match b3.val with | 0 => -4 | 1 => -4 | 2 => -4 | 3 => -4 | 4 => 52 | _ => 0
      | 6 => match b3.val with | 0 => -4 | 1 => -4 | 2 => -4 | 3 => -4 | 4 => -4 | _ => 0
      | 7 => match b3.val with | 4 => -28 | _ => 0
      | 8 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 3 => 4 | _ => 0
      | 9 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 3 => 4 | _ => 0
      | 10 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 3 => 4 | _ => 0
      | 11 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 3 => 4 | _ => 0
      | _ => 0
    | 4 => match b2.val with
      | 0 => match b3.val with | 0 => -4 | 2 => -4 | _ => 0
      | 2 => match b3.val with | 1 => -4 | 3 => -4 | 4 => -4 | _ => 0
      | 3 => match b3.val with | 0 => -4 | 1 => -4 | 2 => -4 | 3 => 52 | 4 => -4 | _ => 0
      | 4 => match b3.val with | 0 => -4 | 1 => -4 | 2 => -4 | 3 => -4 | 4 => -4 | _ => 0
      | 5 => match b3.val with | 0 => -4 | 1 => -4 | 2 => -4 | 3 => -4 | 4 => -4 | _ => 0
      | 6 => match b3.val with | 0 => -4 | 1 => -4 | 2 => -4 | 3 => 52 | 4 => -4 | _ => 0
      | 7 => match b3.val with | 3 => 28 | _ => 0
      | 8 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 4 => 4 | _ => 0
      | 9 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 4 => 4 | _ => 0
      | 10 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 4 => 4 | _ => 0
      | 11 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 4 => 4 | _ => 0
      | _ => 0
    | 5 => match b2.val with
      | 0 => match b3.val with | 0 => -4 | 1 => -4 | _ => 0
      | 2 => match b3.val with | 2 => 4 | 3 => 4 | 4 => 4 | _ => 0
      | 3 => match b3.val with | 0 => -4 | 1 => -4 | 2 => -4 | 3 => -4 | 4 => -4 | _ => 0
      | 4 => match b3.val with | 0 => -4 | 1 => -4 | 2 => -4 | 3 => -4 | 4 => 52 | _ => 0
      | 5 => match b3.val with | 0 => -4 | 1 => -4 | 2 => -4 | 3 => -4 | 4 => 52 | _ => 0
      | 6 => match b3.val with | 0 => -4 | 1 => -4 | 2 => -4 | 3 => -4 | 4 => -4 | _ => 0
      | 7 => match b3.val with | 4 => -28 | _ => 0
      | 8 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 3 => 4 | _ => 0
      | 9 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 3 => 4 | _ => 0
      | 10 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 3 => 4 | _ => 0
      | 11 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 3 => 4 | _ => 0
      | _ => 0
    | 6 => match b2.val with
      | 0 => match b3.val with | 0 => -4 | 2 => -4 | _ => 0
      | 2 => match b3.val with | 1 => -4 | 3 => -4 | 4 => -4 | _ => 0
      | 3 => match b3.val with | 0 => -4 | 1 => -4 | 2 => -4 | 3 => 52 | 4 => -4 | _ => 0
      | 4 => match b3.val with | 0 => -4 | 1 => -4 | 2 => -4 | 3 => -4 | 4 => -4 | _ => 0
      | 5 => match b3.val with | 0 => -4 | 1 => -4 | 2 => -4 | 3 => -4 | 4 => -4 | _ => 0
      | 6 => match b3.val with | 0 => -4 | 1 => -4 | 2 => -4 | 3 => 52 | 4 => -4 | _ => 0
      | 7 => match b3.val with | 3 => 28 | _ => 0
      | 8 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 4 => 4 | _ => 0
      | 9 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 4 => 4 | _ => 0
      | 10 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 4 => 4 | _ => 0
      | 11 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 4 => 4 | _ => 0
      | _ => 0
    | 7 => match b2.val with
      | 0 => match b3.val with | 1 => -2 | 2 => 2 | _ => 0
      | 2 => match b3.val with | 1 => 2 | 2 => 2 | 3 => 4 | 4 => 4 | _ => 0
      | 3 => match b3.val with | 3 => -28 | _ => 0
      | 4 => match b3.val with | 4 => 28 | _ => 0
      | 5 => match b3.val with | 4 => 28 | _ => 0
      | 6 => match b3.val with | 3 => -28 | _ => 0
      | 7 => match b3.val with | 3 => -14 | 4 => -14 | _ => 0
      | 8 => match b3.val with | 3 => 2 | 4 => -2 | _ => 0
      | 9 => match b3.val with | 3 => 2 | 4 => -2 | _ => 0
      | 10 => match b3.val with | 3 => 2 | 4 => -2 | _ => 0
      | 11 => match b3.val with | 3 => 2 | 4 => -2 | _ => 0
      | _ => 0
    | 8 => match b2.val with
      | 0 => match b3.val with | 0 => 4 | 6 => -4 | 7 => -2 | 8 => -4 | 9 => -2 | _ => 0
      | 1 => match b3.val with | 7 => 2 | 9 => -2 | _ => 0
      | 3 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 4 => 4 | _ => 0
      | 4 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 3 => 4 | _ => 0
      | 5 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 3 => 4 | _ => 0
      | 6 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 4 => 4 | _ => 0
      | 7 => match b3.val with | 3 => -2 | 4 => 2 | _ => 0
      | 8 => match b3.val with | 0 => 4 | 6 => 4 | _ => 0
      | 9 => match b3.val with | 0 => 4 | 8 => 4 | _ => 0
      | 10 => match b3.val with | 0 => 4 | 8 => 4 | _ => 0
      | 11 => match b3.val with | 0 => 4 | 6 => 4 | _ => 0
      | 12 => match b3.val with | 6 => 2 | 8 => -2 | _ => 0
      | _ => 0
    | 9 => match b2.val with
      | 0 => match b3.val with | 0 => 4 | 6 => -2 | 7 => -4 | 8 => -2 | 9 => -4 | _ => 0
      | 1 => match b3.val with | 6 => -2 | 8 => 2 | _ => 0
      | 3 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 4 => 4 | _ => 0
      | 4 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 3 => 4 | _ => 0
      | 5 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 3 => 4 | _ => 0
      | 6 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 4 => 4 | _ => 0
      | 7 => match b3.val with | 3 => -2 | 4 => 2 | _ => 0
      | 8 => match b3.val with | 0 => 4 | 9 => 4 | _ => 0
      | 9 => match b3.val with | 0 => 4 | 7 => 4 | _ => 0
      | 10 => match b3.val with | 0 => 4 | 7 => 4 | _ => 0
      | 11 => match b3.val with | 0 => 4 | 9 => 4 | _ => 0
      | 12 => match b3.val with | 7 => -2 | 9 => 2 | _ => 0
      | _ => 0
    | 10 => match b2.val with
      | 0 => match b3.val with | 0 => 4 | 6 => -4 | 7 => -2 | 8 => -4 | 9 => -2 | _ => 0
      | 1 => match b3.val with | 7 => 2 | 9 => -2 | _ => 0
      | 3 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 4 => 4 | _ => 0
      | 4 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 3 => 4 | _ => 0
      | 5 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 3 => 4 | _ => 0
      | 6 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 4 => 4 | _ => 0
      | 7 => match b3.val with | 3 => -2 | 4 => 2 | _ => 0
      | 8 => match b3.val with | 0 => 4 | 6 => 4 | _ => 0
      | 9 => match b3.val with | 0 => 4 | 8 => 4 | _ => 0
      | 10 => match b3.val with | 0 => 4 | 8 => 4 | _ => 0
      | 11 => match b3.val with | 0 => 4 | 6 => 4 | _ => 0
      | 12 => match b3.val with | 6 => 2 | 8 => -2 | _ => 0
      | _ => 0
    | 11 => match b2.val with
      | 0 => match b3.val with | 0 => 4 | 6 => -2 | 7 => -4 | 8 => -2 | 9 => -4 | _ => 0
      | 1 => match b3.val with | 6 => -2 | 8 => 2 | _ => 0
      | 3 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 4 => 4 | _ => 0
      | 4 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 3 => 4 | _ => 0
      | 5 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 3 => 4 | _ => 0
      | 6 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 4 => 4 | _ => 0
      | 7 => match b3.val with | 3 => -2 | 4 => 2 | _ => 0
      | 8 => match b3.val with | 0 => 4 | 9 => 4 | _ => 0
      | 9 => match b3.val with | 0 => 4 | 7 => 4 | _ => 0
      | 10 => match b3.val with | 0 => 4 | 7 => 4 | _ => 0
      | 11 => match b3.val with | 0 => 4 | 9 => 4 | _ => 0
      | 12 => match b3.val with | 7 => -2 | 9 => 2 | _ => 0
      | _ => 0
    | 12 => match b2.val with
      | 0 => match b3.val with | 6 => -1 | 7 => 1 | 8 => -1 | 9 => 1 | _ => 0
      | 1 => match b3.val with | 6 => 1 | 7 => 1 | 8 => -1 | 9 => -1 | _ => 0
      | 8 => match b3.val with | 6 => 2 | 9 => -2 | _ => 0
      | 9 => match b3.val with | 7 => -2 | 8 => 2 | _ => 0
      | 10 => match b3.val with | 7 => -2 | 8 => 2 | _ => 0
      | 11 => match b3.val with | 6 => 2 | 9 => -2 | _ => 0
      | 12 => match b3.val with | 6 => 1 | 7 => 1 | 8 => -1 | 9 => -1 | _ => 0
      | _ => 0
    | _ => 0
  | 7 => match b1.val with
    | 0 => match b2.val with
      | 0 => match b3.val with | 1 => 1 | _ => 0
      | 2 => match b3.val with | 1 => -1 | _ => 0
      | 3 => match b3.val with | 1 => -2 | 4 => 2 | _ => 0
      | 7 => match b3.val with | 1 => -1 | _ => 0
      | _ => 0
    | 2 => match b2.val with
      | 0 => match b3.val with | 1 => -1 | _ => 0
      | 2 => match b3.val with | 1 => -7 | _ => 0
      | 3 => match b3.val with | 1 => 2 | 2 => 4 | 3 => 4 | 4 => 2 | _ => 0
      | 7 => match b3.val with | 1 => 3 | _ => 0
      | _ => 0
    | 3 => match b2.val with
      | 0 => match b3.val with | 1 => -2 | 3 => 2 | _ => 0
      | 2 => match b3.val with | 1 => 2 | 2 => 4 | 3 => 2 | 4 => 4 | _ => 0
      | 3 => match b3.val with | 2 => -28 | _ => 0
      | 4 => match b3.val with | 4 => 28 | _ => 0
      | 5 => match b3.val with | 4 => 28 | _ => 0
      | 6 => match b3.val with | 2 => -28 | _ => 0
      | 7 => match b3.val with | 2 => -14 | 4 => -14 | _ => 0
      | 8 => match b3.val with | 2 => 2 | 4 => -2 | _ => 0
      | 9 => match b3.val with | 2 => 2 | 4 => -2 | _ => 0
      | 10 => match b3.val with | 2 => 2 | 4 => -2 | _ => 0
      | 11 => match b3.val with | 2 => 2 | 4 => -2 | _ => 0
      | _ => 0
    | 7 => match b2.val with
      | 0 => match b3.val with | 1 => -1 | _ => 0
      | 2 => match b3.val with | 1 => 3 | _ => 0
      | 3 => match b3.val with | 2 => -14 | 3 => -14 | _ => 0
      | 7 => match b3.val with | 1 => -7 | _ => 0
      | 8 => match b3.val with | 1 => -1 | 2 => 1 | 3 => 1 | 4 => -1 | _ => 0
      | _ => 0
    | 8 => match b2.val with
      | 3 => match b3.val with | 2 => 2 | 3 => -2 | _ => 0
      | 4 => match b3.val with | 1 => 2 | 4 => -2 | _ => 0
      | 5 => match b3.val with | 1 => 2 | 4 => -2 | _ => 0
      | 6 => match b3.val with | 2 => 2 | 3 => -2 | _ => 0
      | 7 => match b3.val with | 1 => -1 | 2 => 1 | 3 => -1 | 4 => 1 | _ => 0
      | _ => 0
    | _ => 0
  | 8 => match b1.val with
    | 0 => match b2.val with
      | 0 => match b3.val with | 0 => 4 | 6 => 2 | 7 => 2 | _ => 0
      | 1 => match b3.val with | 6 => 2 | 7 => -2 | _ => 0
      | 3 => match b3.val with | 0 => 4 | 6 => -4 | 7 => -4 | 8 => -2 | 9 => -2 | _ => 0
      | 4 => match b3.val with | 0 => 4 | 6 => -4 | 7 => -4 | 8 => -2 | 9 => -2 | _ => 0
      | 5 => match b3.val with | 0 => 4 | 6 => -4 | 7 => -4 | 8 => -2 | 9 => -2 | _ => 0
      | 6 => match b3.val with | 0 => 4 | 6 => -4 | 7 => -4 | 8 => -2 | 9 => -2 | _ => 0
      | 8 => match b3.val with | 0 => 4 | 6 => 4 | 7 => 4 | 8 => -24 | 9 => 4 | _ => 0
      | 9 => match b3.val with | 0 => 4 | 6 => 4 | 7 => 4 | 8 => 4 | 9 => -24 | _ => 0
      | 10 => match b3.val with | 0 => 4 | 6 => 4 | 7 => 4 | 8 => 4 | 9 => -24 | _ => 0
      | 11 => match b3.val with | 0 => 4 | 6 => 4 | 7 => 4 | 8 => -24 | 9 => 4 | _ => 0
      | 12 => match b3.val with | 8 => -14 | 9 => 14 | _ => 0
      | _ => 0
    | 1 => match b2.val with
      | 0 => match b3.val with | 6 => 2 | 7 => -2 | _ => 0
      | 1 => match b3.val with | 6 => -2 | 7 => -2 | 8 => -4 | 9 => -4 | _ => 0
      | 3 => match b3.val with | 8 => -2 | 9 => 2 | _ => 0
      | 4 => match b3.val with | 8 => -2 | 9 => 2 | _ => 0
      | 5 => match b3.val with | 8 => -2 | 9 => 2 | _ => 0
      | 6 => match b3.val with | 8 => -2 | 9 => 2 | _ => 0
      | 8 => match b3.val with | 8 => 28 | _ => 0
      | 9 => match b3.val with | 9 => -28 | _ => 0
      | 10 => match b3.val with | 9 => -28 | _ => 0
      | 11 => match b3.val with | 8 => 28 | _ => 0
      | 12 => match b3.val with | 8 => 14 | 9 => 14 | _ => 0
      | _ => 0
    | 3 => match b2.val with
      | 0 => match b3.val with | 0 => 4 | 6 => -4 | 7 => -4 | 8 => -2 | 9 => -2 | _ => 0
      | 1 => match b3.val with | 8 => 2 | 9 => -2 | _ => 0
      | 3 => match b3.val with | 0 => -4 | 1 => 4 | 3 => 4 | 4 => 4 | _ => 0
      | 4 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 3 => 4 | _ => 0
      | 5 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 3 => 4 | _ => 0
      | 6 => match b3.val with | 0 => -4 | 1 => 4 | 3 => 4 | 4 => 4 | _ => 0
      | 7 => match b3.val with | 2 => -2 | 4 => 2 | _ => 0
      | 8 => match b3.val with | 0 => 4 | 6 => 4 | _ => 0
      | 9 => match b3.val with | 0 => 4 | 7 => 4 | _ => 0
      | 10 => match b3.val with | 0 => 4 | 7 => 4 | _ => 0
      | 11 => match b3.val with | 0 => 4 | 6 => 4 | _ => 0
      | 12 => match b3.val with | 6 => 2 | 7 => -2 | _ => 0
      | _ => 0
    | 4 => match b2.val with
      | 0 => match b3.val with | 0 => 4 | 6 => -4 | 7 => -4 | 8 => -2 | 9 => -2 | _ => 0
      | 1 => match b3.val with | 8 => 2 | 9 => -2 | _ => 0
      | 3 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 4 => 4 | _ => 0
      | 4 => match b3.val with | 0 => -4 | 2 => 4 | 3 => 4 | 4 => 4 | _ => 0
      | 5 => match b3.val with | 0 => -4 | 2 => 4 | 3 => 4 | 4 => 4 | _ => 0
      | 6 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 4 => 4 | _ => 0
      | 7 => match b3.val with | 1 => 2 | 3 => -2 | _ => 0
      | 8 => match b3.val with | 0 => 4 | 6 => 4 | _ => 0
      | 9 => match b3.val with | 0 => 4 | 7 => 4 | _ => 0
      | 10 => match b3.val with | 0 => 4 | 7 => 4 | _ => 0
      | 11 => match b3.val with | 0 => 4 | 6 => 4 | _ => 0
      | 12 => match b3.val with | 6 => 2 | 7 => -2 | _ => 0
      | _ => 0
    | 5 => match b2.val with
      | 0 => match b3.val with | 0 => 4 | 6 => -4 | 7 => -4 | 8 => -2 | 9 => -2 | _ => 0
      | 1 => match b3.val with | 8 => 2 | 9 => -2 | _ => 0
      | 3 => match b3.val with | 0 => -4 | 1 => 4 | 3 => 4 | 4 => 4 | _ => 0
      | 4 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 3 => 4 | _ => 0
      | 5 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 3 => 4 | _ => 0
      | 6 => match b3.val with | 0 => -4 | 1 => 4 | 3 => 4 | 4 => 4 | _ => 0
      | 7 => match b3.val with | 2 => -2 | 4 => 2 | _ => 0
      | 8 => match b3.val with | 0 => 4 | 6 => 4 | _ => 0
      | 9 => match b3.val with | 0 => 4 | 7 => 4 | _ => 0
      | 10 => match b3.val with | 0 => 4 | 7 => 4 | _ => 0
      | 11 => match b3.val with | 0 => 4 | 6 => 4 | _ => 0
      | 12 => match b3.val with | 6 => 2 | 7 => -2 | _ => 0
      | _ => 0
    | 6 => match b2.val with
      | 0 => match b3.val with | 0 => 4 | 6 => -4 | 7 => -4 | 8 => -2 | 9 => -2 | _ => 0
      | 1 => match b3.val with | 8 => 2 | 9 => -2 | _ => 0
      | 3 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 4 => 4 | _ => 0
      | 4 => match b3.val with | 0 => -4 | 2 => 4 | 3 => 4 | 4 => 4 | _ => 0
      | 5 => match b3.val with | 0 => -4 | 2 => 4 | 3 => 4 | 4 => 4 | _ => 0
      | 6 => match b3.val with | 0 => -4 | 1 => 4 | 2 => 4 | 4 => 4 | _ => 0
      | 7 => match b3.val with | 1 => 2 | 3 => -2 | _ => 0
      | 8 => match b3.val with | 0 => 4 | 6 => 4 | _ => 0
      | 9 => match b3.val with | 0 => 4 | 7 => 4 | _ => 0
      | 10 => match b3.val with | 0 => 4 | 7 => 4 | _ => 0
      | 11 => match b3.val with | 0 => 4 | 6 => 4 | _ => 0
      | 12 => match b3.val with | 6 => 2 | 7 => -2 | _ => 0
      | _ => 0
    | 7 => match b2.val with
      | 3 => match b3.val with | 2 => -2 | 3 => 2 | _ => 0
      | 4 => match b3.val with | 1 => 2 | 4 => -2 | _ => 0
      | 5 => match b3.val with | 1 => 2 | 4 => -2 | _ => 0
      | 6 => match b3.val with | 2 => -2 | 3 => 2 | _ => 0
      | 7 => match b3.val with | 1 => -1 | 2 => -1 | 3 => 1 | 4 => 1 | _ => 0
      | _ => 0
    | 8 => match b2.val with
      | 0 => match b3.val with | 0 => 4 | 6 => 4 | 7 => 4 | 8 => 4 | 9 => -24 | _ => 0
      | 1 => match b3.val with | 9 => 28 | _ => 0
      | 3 => match b3.val with | 0 => 4 | 6 => 4 | _ => 0
      | 4 => match b3.val with | 0 => 4 | 6 => 4 | _ => 0
      | 5 => match b3.val with | 0 => 4 | 6 => 4 | _ => 0
      | 6 => match b3.val with | 0 => 4 | 6 => 4 | _ => 0
      | _ => 0
    | 9 => match b2.val with
      | 0 => match b3.val with | 0 => 4 | 6 => 4 | 7 => 4 | 8 => -24 | 9 => 4 | _ => 0
      | 1 => match b3.val with | 8 => -28 | _ => 0
      | 3 => match b3.val with | 0 => 4 | 7 => 4 | _ => 0
      | 4 => match b3.val with | 0 => 4 | 7 => 4 | _ => 0
      | 5 => match b3.val with | 0 => 4 | 7 => 4 | _ => 0
      | 6 => match b3.val with | 0 => 4 | 7 => 4 | _ => 0
      | _ => 0
    | 10 => match b2.val with
      | 0 => match b3.val with | 0 => 4 | 6 => 4 | 7 => 4 | 8 => 4 | 9 => -24 | _ => 0
      | 1 => match b3.val with | 9 => 28 | _ => 0
      | 3 => match b3.val with | 0 => 4 | 6 => 4 | _ => 0
      | 4 => match b3.val with | 0 => 4 | 6 => 4 | _ => 0
      | 5 => match b3.val with | 0 => 4 | 6 => 4 | _ => 0
      | 6 => match b3.val with | 0 => 4 | 6 => 4 | _ => 0
      | _ => 0
    | 11 => match b2.val with
      | 0 => match b3.val with | 0 => 4 | 6 => 4 | 7 => 4 | 8 => -24 | 9 => 4 | _ => 0
      | 1 => match b3.val with | 8 => -28 | _ => 0
      | 3 => match b3.val with | 0 => 4 | 7 => 4 | _ => 0
      | 4 => match b3.val with | 0 => 4 | 7 => 4 | _ => 0
      | 5 => match b3.val with | 0 => 4 | 7 => 4 | _ => 0
      | 6 => match b3.val with | 0 => 4 | 7 => 4 | _ => 0
      | _ => 0
    | 12 => match b2.val with
      | 0 => match b3.val with | 8 => 14 | 9 => -14 | _ => 0
      | 1 => match b3.val with | 8 => 14 | 9 => 14 | _ => 0
      | 3 => match b3.val with | 6 => 2 | 7 => -2 | _ => 0
      | 4 => match b3.val with | 6 => 2 | 7 => -2 | _ => 0
      | 5 => match b3.val with | 6 => 2 | 7 => -2 | _ => 0
      | 6 => match b3.val with | 6 => 2 | 7 => -2 | _ => 0
      | _ => 0
    | _ => 0
  | 12 => match b1.val with
    | 0 => match b2.val with
      | 0 => match b3.val with | 6 => 1 | _ => 0
      | 1 => match b3.val with | 6 => 1 | _ => 0
      | 3 => match b3.val with | 6 => -1 | 7 => -1 | 8 => 1 | 9 => 1 | _ => 0
      | 8 => match b3.val with | 7 => 14 | 8 => -14 | _ => 0
      | 12 => match b3.val with | 6 => -7 | _ => 0
      | _ => 0
    | 1 => match b2.val with
      | 0 => match b3.val with | 6 => 1 | _ => 0
      | 1 => match b3.val with | 6 => -3 | _ => 0
      | 3 => match b3.val with | 6 => 1 | 7 => -1 | 8 => -1 | 9 => 1 | _ => 0
      | 8 => match b3.val with | 7 => 14 | 8 => 14 | _ => 0
      | 12 => match b3.val with | 6 => 7 | _ => 0
      | _ => 0
    | 3 => match b2.val with
      | 0 => match b3.val with | 6 => -1 | 7 => -1 | 8 => 1 | 9 => 1 | _ => 0
      | 1 => match b3.val with | 6 => 1 | 7 => -1 | 8 => 1 | 9 => -1 | _ => 0
      | 8 => match b3.val with | 6 => 2 | 9 => -2 | _ => 0
      | 9 => match b3.val with | 7 => 2 | 8 => -2 | _ => 0
      | 10 => match b3.val with | 7 => 2 | 8 => -2 | _ => 0
      | 11 => match b3.val with | 6 => 2 | 9 => -2 | _ => 0
      | 12 => match b3.val with | 6 => 1 | 7 => -1 | 8 => 1 | 9 => -1 | _ => 0
      | _ => 0
    | 8 => match b2.val with
      | 0 => match b3.val with | 7 => 14 | 9 => -14 | _ => 0
      | 1 => match b3.val with | 7 => 14 | 9 => 14 | _ => 0
      | 3 => match b3.val with | 6 => 2 | 8 => -2 | _ => 0
      | 4 => match b3.val with | 6 => 2 | 8 => -2 | _ => 0
      | 5 => match b3.val with | 6 => 2 | 8 => -2 | _ => 0
      | 6 => match b3.val with | 6 => 2 | 8 => -2 | _ => 0
      | _ => 0
    | 12 => match b2.val with
      | 0 => match b3.val with | 6 => -7 | _ => 0
      | 1 => match b3.val with | 6 => 7 | _ => 0
      | 3 => match b3.val with | 6 => 1 | 7 => -1 | 8 => -1 | 9 => 1 | _ => 0
      | _ => 0
    | _ => 0
  | _ => 0

set_option maxHeartbeats 1600000 in
/-- **HEADLINE `k = 4` RESOLUTION 2 (`M3_not_PGIdentifiable` & `O3_not_PGIdentifiable`):**
`M3 = {{0}, {1}, {2}, {0,1,2}, {0,1,3}, {0,2,3}, {1,2,3}, {0,1,2,3}}` (and hence `O3`!)
is STRICTLY NON-IDENTIFIABLE via `V₄ × ℤ₂`-equivariant Parity-Ghost `SplitBox`! -/
theorem M3_not_PGIdentifiable :
    ¬ PGIdentifiable (diamondGraph 4) (diamondPremises 4 F4_M3) {vE 4} ∅ := by
  refine pg3_not_PGIdentifiable_of_reduced F4_M3 m3W1Base (by decide) ?_ ?_
  · intro S hS c0 c1 c2 c3
    simp only [F4_M3, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [pg3XS_a0, Bool.not_false, Bool.not_true, Bool.false_eq_true, Finset.mem_singleton, ↓reduceIte,
        show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide]
      fin_cases c1 <;> (revert c2 c3; decide)
    · simp only [pg3XS_a0, Bool.not_false, Bool.not_true, Bool.false_eq_true, Finset.mem_singleton, ↓reduceIte,
        show (0 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 1 by decide]
      fin_cases c0 <;> (revert c2 c3; decide)
    · simp only [pg3XS_a0, Bool.not_false, Bool.not_true, Bool.false_eq_true, Finset.mem_singleton, ↓reduceIte,
        show (0 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 2 by decide, show (3 : Fin 4) ≠ 2 by decide]
      fin_cases c0 <;> (revert c1 c3; decide)
    · simp only [pg3XS_a0, Bool.not_false, Bool.not_true, Bool.false_eq_true, show (0 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) by decide,
        show (1 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) by decide,
        show (2 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) by decide,
        show (3 : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4)) by decide, ↓reduceIte]
      revert c3; decide
    · simp only [pg3XS_a0, Bool.not_false, Bool.not_true, Bool.false_eq_true, show (0 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)) by decide,
        show (1 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)) by decide,
        show (2 : Fin 4) ∉ ({0, 1, 3} : Finset (Fin 4)) by decide,
        show (3 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)) by decide, ↓reduceIte]
      revert c2; decide
    · simp only [pg3XS_a0, Bool.not_false, Bool.not_true, Bool.false_eq_true, show (0 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)) by decide,
        show (1 : Fin 4) ∉ ({0, 2, 3} : Finset (Fin 4)) by decide,
        show (2 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)) by decide,
        show (3 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)) by decide, ↓reduceIte]
      revert c1; decide
    · simp only [pg3XS_a0, Bool.not_false, Bool.not_true, Bool.false_eq_true, show (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4)) by decide,
        show (1 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)) by decide,
        show (2 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)) by decide,
        show (3 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)) by decide, ↓reduceIte]
      revert c0; decide
    · simp only [pg3XS_a0, Bool.not_false, Bool.not_true, Bool.false_eq_true, show (0 : Fin 4) ∈ ({0, 1, 2, 3} : Finset (Fin 4)) by decide,
        show (1 : Fin 4) ∈ ({0, 1, 2, 3} : Finset (Fin 4)) by decide,
        show (2 : Fin 4) ∈ ({0, 1, 2, 3} : Finset (Fin 4)) by decide,
        show (3 : Fin 4) ∈ ({0, 1, 2, 3} : Finset (Fin 4)) by decide, ↓reduceIte]
      decide
  · intro S hS c0 c1 c2 c3
    simp only [F4_M3, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [pg3XS_a4, Bool.not_false, Bool.not_true, Bool.false_eq_true, Finset.mem_singleton, ↓reduceIte,
        show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide]
      fin_cases c1 <;> (revert c2 c3; decide)
    · simp only [pg3XS_a4, Bool.not_false, Bool.not_true, Bool.false_eq_true, Finset.mem_singleton, ↓reduceIte,
        show (0 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 1 by decide]
      fin_cases c0 <;> (revert c2 c3; decide)
    · simp only [pg3XS_a4, Bool.not_false, Bool.not_true, Bool.false_eq_true, Finset.mem_singleton, ↓reduceIte,
        show (0 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 2 by decide, show (3 : Fin 4) ≠ 2 by decide]
      fin_cases c0 <;> (revert c1 c3; decide)
    · simp only [pg3XS_a4, Bool.not_false, Bool.not_true, Bool.false_eq_true, show (0 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) by decide,
        show (1 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) by decide,
        show (2 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) by decide,
        show (3 : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4)) by decide, ↓reduceIte]
      revert c3; decide
    · simp only [pg3XS_a4, Bool.not_false, Bool.not_true, Bool.false_eq_true, show (0 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)) by decide,
        show (1 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)) by decide,
        show (2 : Fin 4) ∉ ({0, 1, 3} : Finset (Fin 4)) by decide,
        show (3 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)) by decide, ↓reduceIte]
      revert c2; decide
    · simp only [pg3XS_a4, Bool.not_false, Bool.not_true, Bool.false_eq_true, show (0 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)) by decide,
        show (1 : Fin 4) ∉ ({0, 2, 3} : Finset (Fin 4)) by decide,
        show (2 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)) by decide,
        show (3 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)) by decide, ↓reduceIte]
      revert c1; decide
    · simp only [pg3XS_a4, Bool.not_false, Bool.not_true, Bool.false_eq_true, show (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4)) by decide,
        show (1 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)) by decide,
        show (2 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)) by decide,
        show (3 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)) by decide, ↓reduceIte]
      revert c0; decide
    · simp only [pg3XS_a4, Bool.not_false, Bool.not_true, Bool.false_eq_true, show (0 : Fin 4) ∈ ({0, 1, 2, 3} : Finset (Fin 4)) by decide,
        show (1 : Fin 4) ∈ ({0, 1, 2, 3} : Finset (Fin 4)) by decide,
        show (2 : Fin 4) ∈ ({0, 1, 2, 3} : Finset (Fin 4)) by decide,
        show (3 : Fin 4) ∈ ({0, 1, 2, 3} : Finset (Fin 4)) by decide, ↓reduceIte]
      decide

theorem O3_not_PGIdentifiable :
    ¬ PGIdentifiable (diamondGraph 4) (diamondPremises 4 F4_O3) {vE 4} ∅ :=
  diamond_not_PGIdentifiable_mono (by omega) (by decide : F4_O3 ⊆ F4_M3) M3_not_PGIdentifiable

/-! #### Part 3D: `M1` (`O2 ⊆ M1`) Non-Identifiability via `PG3` -/

/-- Open minimal family `O2 = {{0}, {1}, {2}, {0,3}, {1,2,3}}`. -/
def F4_O2 : Finset (Finset (Fin 4)) :=
  {{0}, {1}, {2}, {0, 3}, {1, 2, 3}}

/-- Maximal open superset `M1` of `O2`: `{{0}, {1}, {2}, {0,1,2}, {0,3}, {1,2,3}, {0,1,2,3}}`. -/
def F4_M1 : Finset (Finset (Fin 4)) :=
  {{0}, {1}, {2}, {0, 1, 2}, {0, 3}, {1, 2, 3}, {0, 1, 2, 3}}

private def m1W1Base (b0 b1 b2 : Fin 13) (b3 : Fin 11) : ℤ :=
  match b0.val with
  | 0 => match b1.val with
    | 0 => match b2.val with
      | 0 => match b3.val with | 0 => 8 | 6 => 1 | _ => 0
      | 1 => match b3.val with | 6 => -3 | _ => 0
      | 3 => match b3.val with | 0 => -8 | 1 => 2 | 2 => -4 | 3 => -4 | 4 => 2 | _ => 0
      | 7 => match b3.val with | 1 => 3 | _ => 0
      | 8 => match b3.val with | 0 => 8 | 6 => 6 | 7 => 4 | 8 => 4 | 9 => 6 | _ => 0
      | 12 => match b3.val with | 6 => 1 | _ => 0
      | _ => 0
    | 1 => match b2.val with
      | 0 => match b3.val with | 6 => -3 | _ => 0
      | 1 => match b3.val with | 6 => -3 | _ => 0
      | 8 => match b3.val with | 6 => 2 | 9 => -2 | _ => 0
      | 12 => match b3.val with | 6 => 1 | _ => 0
      | _ => 0
    | 2 => match b2.val with
      | 3 => match b3.val with | 1 => 6 | 4 => -6 | _ => 0
      | 7 => match b3.val with | 1 => 3 | _ => 0
      | _ => 0
    | 3 => match b2.val with
      | 0 => match b3.val with | 0 => -8 | 1 => 2 | 2 => -4 | 3 => 2 | 4 => -4 | _ => 0
      | 2 => match b3.val with | 1 => 6 | 3 => -6 | _ => 0
      | 3 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -4 | 3 => -4 | 4 => -4 | _ => 0
      | 4 => match b3.val with | 0 => -8 | 1 => -4 | 2 => -4 | 3 => -8 | 4 => -4 | _ => 0
      | 5 => match b3.val with | 0 => -8 | 1 => -4 | 2 => -4 | 3 => -8 | 4 => -4 | _ => 0
      | 6 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -4 | 3 => -4 | 4 => -4 | _ => 0
      | 7 => match b3.val with | 1 => -2 | 3 => 2 | _ => 0
      | 8 => match b3.val with | 0 => 8 | 6 => -2 | 7 => 4 | 8 => 4 | 9 => -2 | _ => 0
      | 9 => match b3.val with | 0 => 8 | 6 => 4 | 7 => -2 | 8 => -2 | 9 => 4 | _ => 0
      | 10 => match b3.val with | 0 => 8 | 6 => 4 | 7 => -2 | 8 => -2 | 9 => 4 | _ => 0
      | 11 => match b3.val with | 0 => 8 | 6 => -2 | 7 => 4 | 8 => 4 | 9 => -2 | _ => 0
      | 12 => match b3.val with | 6 => -3 | 7 => 3 | 8 => 3 | 9 => -3 | _ => 0
      | _ => 0
    | 7 => match b2.val with
      | 0 => match b3.val with | 1 => 3 | _ => 0
      | 2 => match b3.val with | 1 => 3 | _ => 0
      | 3 => match b3.val with | 1 => -2 | 4 => 2 | _ => 0
      | 7 => match b3.val with | 1 => -1 | _ => 0
      | _ => 0
    | 8 => match b2.val with
      | 0 => match b3.val with | 0 => 8 | 6 => 6 | 7 => 4 | 8 => 6 | 9 => 4 | _ => 0
      | 1 => match b3.val with | 6 => 2 | 8 => -2 | _ => 0
      | 3 => match b3.val with | 0 => 8 | 6 => -2 | 7 => 4 | 8 => -2 | 9 => 4 | _ => 0
      | 4 => match b3.val with | 0 => 8 | 6 => -2 | 7 => 4 | 8 => -2 | 9 => 4 | _ => 0
      | 5 => match b3.val with | 0 => 8 | 6 => -2 | 7 => 4 | 8 => -2 | 9 => 4 | _ => 0
      | 6 => match b3.val with | 0 => 8 | 6 => -2 | 7 => 4 | 8 => -2 | 9 => 4 | _ => 0
      | 8 => match b3.val with | 0 => 8 | 6 => 8 | 7 => -12 | 8 => 4 | 9 => 4 | _ => 0
      | 9 => match b3.val with | 0 => 8 | 6 => 4 | 7 => 4 | 8 => 8 | 9 => -12 | _ => 0
      | 10 => match b3.val with | 0 => 8 | 6 => 4 | 7 => 4 | 8 => 8 | 9 => -12 | _ => 0
      | 11 => match b3.val with | 0 => 8 | 6 => 8 | 7 => -12 | 8 => 4 | 9 => 4 | _ => 0
      | 12 => match b3.val with | 6 => 2 | 7 => -8 | 8 => -2 | 9 => 8 | _ => 0
      | _ => 0
    | 12 => match b2.val with
      | 0 => match b3.val with | 6 => 1 | _ => 0
      | 1 => match b3.val with | 6 => 1 | _ => 0
      | 3 => match b3.val with | 6 => -3 | 7 => 3 | 8 => -3 | 9 => 3 | _ => 0
      | 8 => match b3.val with | 6 => 2 | 7 => -8 | 8 => 8 | 9 => -2 | _ => 0
      | 12 => match b3.val with | 6 => -3 | _ => 0
      | _ => 0
    | _ => 0
  | 1 => match b1.val with
    | 0 => match b2.val with
      | 0 => match b3.val with | 6 => 7 | _ => 0
      | 1 => match b3.val with | 6 => 3 | _ => 0
      | 3 => match b3.val with | 6 => -8 | 7 => -8 | 8 => 8 | 9 => 8 | _ => 0
      | 8 => match b3.val with | 6 => 2 | 7 => 4 | 8 => -4 | 9 => -2 | _ => 0
      | 12 => match b3.val with | 6 => -1 | _ => 0
      | _ => 0
    | 1 => match b2.val with
      | 0 => match b3.val with | 6 => 3 | _ => 0
      | 1 => match b3.val with | 6 => 3 | _ => 0
      | 8 => match b3.val with | 6 => -2 | 9 => -2 | _ => 0
      | 12 => match b3.val with | 6 => -1 | _ => 0
      | _ => 0
    | 3 => match b2.val with
      | 0 => match b3.val with | 6 => -8 | 7 => -8 | 8 => 8 | 9 => 8 | _ => 0
      | 3 => match b3.val with | 6 => -8 | 7 => -8 | 8 => 8 | 9 => 8 | _ => 0
      | 4 => match b3.val with | 6 => -8 | 7 => -8 | 8 => 8 | 9 => 8 | _ => 0
      | 5 => match b3.val with | 6 => -8 | 7 => -8 | 8 => 8 | 9 => 8 | _ => 0
      | 6 => match b3.val with | 6 => -8 | 7 => -8 | 8 => 8 | 9 => 8 | _ => 0
      | 8 => match b3.val with | 6 => 10 | 7 => 4 | 8 => -4 | 9 => -10 | _ => 0
      | 9 => match b3.val with | 6 => 4 | 7 => 10 | 8 => -10 | 9 => -4 | _ => 0
      | 10 => match b3.val with | 6 => 4 | 7 => 10 | 8 => -10 | 9 => -4 | _ => 0
      | 11 => match b3.val with | 6 => 10 | 7 => 4 | 8 => -4 | 9 => -10 | _ => 0
      | 12 => match b3.val with | 6 => 3 | 7 => -3 | 8 => 3 | 9 => -3 | _ => 0
      | _ => 0
    | 8 => match b2.val with
      | 0 => match b3.val with | 6 => 2 | 7 => 4 | 8 => -2 | 9 => -4 | _ => 0
      | 1 => match b3.val with | 6 => -2 | 8 => -2 | _ => 0
      | 3 => match b3.val with | 6 => 10 | 7 => 4 | 8 => -10 | 9 => -4 | _ => 0
      | 4 => match b3.val with | 6 => 10 | 7 => 4 | 8 => -10 | 9 => -4 | _ => 0
      | 5 => match b3.val with | 6 => 10 | 7 => 4 | 8 => -10 | 9 => -4 | _ => 0
      | 6 => match b3.val with | 6 => 10 | 7 => 4 | 8 => -10 | 9 => -4 | _ => 0
      | 8 => match b3.val with | 7 => 20 | 8 => -4 | 9 => -4 | _ => 0
      | 9 => match b3.val with | 6 => 4 | 7 => 4 | 9 => -20 | _ => 0
      | 10 => match b3.val with | 6 => 4 | 7 => 4 | 9 => -20 | _ => 0
      | 11 => match b3.val with | 7 => 20 | 8 => -4 | 9 => -4 | _ => 0
      | 12 => match b3.val with | 6 => -2 | 7 => 8 | 8 => -2 | 9 => 8 | _ => 0
      | _ => 0
    | 12 => match b2.val with
      | 0 => match b3.val with | 6 => -1 | _ => 0
      | 1 => match b3.val with | 6 => -1 | _ => 0
      | 3 => match b3.val with | 6 => 3 | 7 => -3 | 8 => -3 | 9 => 3 | _ => 0
      | 8 => match b3.val with | 6 => -2 | 7 => 8 | 8 => 8 | 9 => -2 | _ => 0
      | 12 => match b3.val with | 6 => 3 | _ => 0
      | _ => 0
    | _ => 0
  | 2 => match b1.val with
    | 0 => match b2.val with
      | 0 => match b3.val with | 1 => 8 | _ => 0
      | 3 => match b3.val with | 1 => -10 | 2 => -4 | 3 => 4 | 4 => 10 | _ => 0
      | 7 => match b3.val with | 1 => -3 | _ => 0
      | 8 => match b3.val with | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | _ => 0
      | _ => 0
    | 2 => match b2.val with
      | 3 => match b3.val with | 1 => -6 | 4 => -6 | _ => 0
      | 7 => match b3.val with | 1 => -3 | _ => 0
      | _ => 0
    | 3 => match b2.val with
      | 0 => match b3.val with | 1 => -10 | 2 => -4 | 3 => 10 | 4 => 4 | _ => 0
      | 2 => match b3.val with | 1 => -6 | 3 => -6 | _ => 0
      | 3 => match b3.val with | 2 => -4 | 3 => 4 | 4 => 4 | _ => 0
      | 4 => match b3.val with | 1 => -4 | 2 => -4 | 4 => 4 | _ => 0
      | 5 => match b3.val with | 1 => -4 | 2 => -4 | 4 => 4 | _ => 0
      | 6 => match b3.val with | 2 => -4 | 3 => 4 | 4 => 4 | _ => 0
      | 7 => match b3.val with | 1 => 2 | 3 => 2 | _ => 0
      | 8 => match b3.val with | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | _ => 0
      | 9 => match b3.val with | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | _ => 0
      | 10 => match b3.val with | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | _ => 0
      | 11 => match b3.val with | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | _ => 0
      | _ => 0
    | 7 => match b2.val with
      | 0 => match b3.val with | 1 => -3 | _ => 0
      | 2 => match b3.val with | 1 => -3 | _ => 0
      | 3 => match b3.val with | 1 => 2 | 4 => 2 | _ => 0
      | 7 => match b3.val with | 1 => 1 | _ => 0
      | _ => 0
    | 8 => match b2.val with
      | 0 => match b3.val with | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | _ => 0
      | 3 => match b3.val with | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | _ => 0
      | 4 => match b3.val with | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | _ => 0
      | 5 => match b3.val with | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | _ => 0
      | 6 => match b3.val with | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | _ => 0
      | _ => 0
    | _ => 0
  | 3 => match b1.val with
    | 0 => match b2.val with
      | 0 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 3 => 6 | 4 => 6 | _ => 0
      | 2 => match b3.val with | 3 => -6 | 4 => 6 | _ => 0
      | 3 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 4 => -4 | _ => 0
      | 4 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 3 => -4 | _ => 0
      | 5 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 3 => -4 | _ => 0
      | 6 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 4 => -4 | _ => 0
      | 7 => match b3.val with | 3 => 2 | 4 => -2 | _ => 0
      | 8 => match b3.val with | 0 => 8 | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | 6 => -2 | 7 => 4 | 8 => 4 | 9 => -2 | _ => 0
      | 9 => match b3.val with | 0 => 8 | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | 6 => 4 | 7 => -2 | 8 => -2 | 9 => 4 | _ => 0
      | 10 => match b3.val with | 0 => 8 | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | 6 => 4 | 7 => -2 | 8 => -2 | 9 => 4 | _ => 0
      | 11 => match b3.val with | 0 => 8 | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | 6 => -2 | 7 => 4 | 8 => 4 | 9 => -2 | _ => 0
      | 12 => match b3.val with | 6 => -3 | 7 => 3 | 8 => 3 | 9 => -3 | _ => 0
      | _ => 0
    | 1 => match b2.val with
      | 8 => match b3.val with | 6 => -6 | 9 => 6 | _ => 0
      | 9 => match b3.val with | 7 => 6 | 8 => -6 | _ => 0
      | 10 => match b3.val with | 7 => 6 | 8 => -6 | _ => 0
      | 11 => match b3.val with | 6 => -6 | 9 => 6 | _ => 0
      | 12 => match b3.val with | 6 => -3 | 7 => -3 | 8 => 3 | 9 => 3 | _ => 0
      | _ => 0
    | 2 => match b2.val with
      | 0 => match b3.val with | 3 => 6 | 4 => -6 | _ => 0
      | 2 => match b3.val with | 3 => -6 | 4 => -6 | _ => 0
      | 3 => match b3.val with | 4 => 4 | _ => 0
      | 4 => match b3.val with | 3 => -4 | _ => 0
      | 5 => match b3.val with | 3 => -4 | _ => 0
      | 6 => match b3.val with | 4 => 4 | _ => 0
      | 7 => match b3.val with | 3 => 2 | 4 => 2 | _ => 0
      | _ => 0
    | 3 => match b2.val with
      | 0 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 3 => -4 | _ => 0
      | 2 => match b3.val with | 3 => 4 | _ => 0
      | 3 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | _ => 0
      | 4 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 3 => -8 | 4 => 32 | _ => 0
      | 5 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 3 => -8 | 4 => 32 | _ => 0
      | 6 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | _ => 0
      | 7 => match b3.val with | 3 => 4 | 4 => -16 | _ => 0
      | 8 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 3 => 12 | _ => 0
      | 9 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 3 => 12 | _ => 0
      | 10 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 3 => 12 | _ => 0
      | 11 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 3 => 12 | _ => 0
      | _ => 0
    | 4 => match b2.val with
      | 0 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 4 => -4 | _ => 0
      | 2 => match b3.val with | 4 => -4 | _ => 0
      | 3 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 3 => 32 | 4 => -8 | _ => 0
      | 4 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | _ => 0
      | 5 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | _ => 0
      | 6 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 3 => 32 | 4 => -8 | _ => 0
      | 7 => match b3.val with | 3 => 16 | 4 => -4 | _ => 0
      | 8 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 4 => 12 | _ => 0
      | 9 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 4 => 12 | _ => 0
      | 10 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 4 => 12 | _ => 0
      | 11 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 4 => 12 | _ => 0
      | _ => 0
    | 5 => match b2.val with
      | 0 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 3 => -4 | _ => 0
      | 2 => match b3.val with | 3 => 4 | _ => 0
      | 3 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | _ => 0
      | 4 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 3 => -8 | 4 => 32 | _ => 0
      | 5 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 3 => -8 | 4 => 32 | _ => 0
      | 6 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | _ => 0
      | 7 => match b3.val with | 3 => 4 | 4 => -16 | _ => 0
      | 8 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 3 => 12 | _ => 0
      | 9 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 3 => 12 | _ => 0
      | 10 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 3 => 12 | _ => 0
      | 11 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 3 => 12 | _ => 0
      | _ => 0
    | 6 => match b2.val with
      | 0 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 4 => -4 | _ => 0
      | 2 => match b3.val with | 4 => -4 | _ => 0
      | 3 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 3 => 32 | 4 => -8 | _ => 0
      | 4 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | _ => 0
      | 5 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | _ => 0
      | 6 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 3 => 32 | 4 => -8 | _ => 0
      | 7 => match b3.val with | 3 => 16 | 4 => -4 | _ => 0
      | 8 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 4 => 12 | _ => 0
      | 9 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 4 => 12 | _ => 0
      | 10 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 4 => 12 | _ => 0
      | 11 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 4 => 12 | _ => 0
      | _ => 0
    | 7 => match b2.val with
      | 0 => match b3.val with | 3 => -2 | 4 => 2 | _ => 0
      | 2 => match b3.val with | 3 => 2 | 4 => 2 | _ => 0
      | 3 => match b3.val with | 3 => -16 | 4 => 4 | _ => 0
      | 4 => match b3.val with | 3 => -4 | 4 => 16 | _ => 0
      | 5 => match b3.val with | 3 => -4 | 4 => 16 | _ => 0
      | 6 => match b3.val with | 3 => -16 | 4 => 4 | _ => 0
      | 7 => match b3.val with | 3 => -6 | 4 => -6 | _ => 0
      | 8 => match b3.val with | 3 => 6 | 4 => -6 | _ => 0
      | 9 => match b3.val with | 3 => 6 | 4 => -6 | _ => 0
      | 10 => match b3.val with | 3 => 6 | 4 => -6 | _ => 0
      | 11 => match b3.val with | 3 => 6 | 4 => -6 | _ => 0
      | _ => 0
    | 8 => match b2.val with
      | 0 => match b3.val with | 0 => 8 | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | 6 => -2 | 7 => 4 | 8 => -2 | 9 => 4 | _ => 0
      | 1 => match b3.val with | 6 => -6 | 8 => 6 | _ => 0
      | 3 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 4 => 12 | _ => 0
      | 4 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 3 => 12 | _ => 0
      | 5 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 3 => 12 | _ => 0
      | 6 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 4 => 12 | _ => 0
      | 7 => match b3.val with | 3 => -6 | 4 => 6 | _ => 0
      | 8 => match b3.val with | 0 => 8 | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | 6 => 8 | 7 => 4 | 8 => 4 | 9 => 4 | _ => 0
      | 9 => match b3.val with | 0 => 8 | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | 6 => 4 | 7 => 4 | 8 => 8 | 9 => 4 | _ => 0
      | 10 => match b3.val with | 0 => 8 | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | 6 => 4 | 7 => 4 | 8 => 8 | 9 => 4 | _ => 0
      | 11 => match b3.val with | 0 => 8 | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | 6 => 8 | 7 => 4 | 8 => 4 | 9 => 4 | _ => 0
      | 12 => match b3.val with | 6 => 2 | 8 => -2 | _ => 0
      | _ => 0
    | 9 => match b2.val with
      | 0 => match b3.val with | 0 => 8 | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | 6 => 4 | 7 => -2 | 8 => 4 | 9 => -2 | _ => 0
      | 1 => match b3.val with | 7 => 6 | 9 => -6 | _ => 0
      | 3 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 4 => 12 | _ => 0
      | 4 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 3 => 12 | _ => 0
      | 5 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 3 => 12 | _ => 0
      | 6 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 4 => 12 | _ => 0
      | 7 => match b3.val with | 3 => -6 | 4 => 6 | _ => 0
      | 8 => match b3.val with | 0 => 8 | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | 6 => 4 | 7 => 4 | 8 => 4 | 9 => 8 | _ => 0
      | 9 => match b3.val with | 0 => 8 | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | 6 => 4 | 7 => 8 | 8 => 4 | 9 => 4 | _ => 0
      | 10 => match b3.val with | 0 => 8 | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | 6 => 4 | 7 => 8 | 8 => 4 | 9 => 4 | _ => 0
      | 11 => match b3.val with | 0 => 8 | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | 6 => 4 | 7 => 4 | 8 => 4 | 9 => 8 | _ => 0
      | 12 => match b3.val with | 7 => -2 | 9 => 2 | _ => 0
      | _ => 0
    | 10 => match b2.val with
      | 0 => match b3.val with | 0 => 8 | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | 6 => -2 | 7 => 4 | 8 => -2 | 9 => 4 | _ => 0
      | 1 => match b3.val with | 6 => -6 | 8 => 6 | _ => 0
      | 3 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 4 => 12 | _ => 0
      | 4 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 3 => 12 | _ => 0
      | 5 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 3 => 12 | _ => 0
      | 6 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 4 => 12 | _ => 0
      | 7 => match b3.val with | 3 => -6 | 4 => 6 | _ => 0
      | 8 => match b3.val with | 0 => 8 | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | 6 => 8 | 7 => 4 | 8 => 4 | 9 => 4 | _ => 0
      | 9 => match b3.val with | 0 => 8 | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | 6 => 4 | 7 => 4 | 8 => 8 | 9 => 4 | _ => 0
      | 10 => match b3.val with | 0 => 8 | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | 6 => 4 | 7 => 4 | 8 => 8 | 9 => 4 | _ => 0
      | 11 => match b3.val with | 0 => 8 | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | 6 => 8 | 7 => 4 | 8 => 4 | 9 => 4 | _ => 0
      | 12 => match b3.val with | 6 => 2 | 8 => -2 | _ => 0
      | _ => 0
    | 11 => match b2.val with
      | 0 => match b3.val with | 0 => 8 | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | 6 => 4 | 7 => -2 | 8 => 4 | 9 => -2 | _ => 0
      | 1 => match b3.val with | 7 => 6 | 9 => -6 | _ => 0
      | 3 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 4 => 12 | _ => 0
      | 4 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 3 => 12 | _ => 0
      | 5 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 3 => 12 | _ => 0
      | 6 => match b3.val with | 0 => -8 | 1 => -8 | 2 => -8 | 4 => 12 | _ => 0
      | 7 => match b3.val with | 3 => -6 | 4 => 6 | _ => 0
      | 8 => match b3.val with | 0 => 8 | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | 6 => 4 | 7 => 4 | 8 => 4 | 9 => 8 | _ => 0
      | 9 => match b3.val with | 0 => 8 | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | 6 => 4 | 7 => 8 | 8 => 4 | 9 => 4 | _ => 0
      | 10 => match b3.val with | 0 => 8 | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | 6 => 4 | 7 => 8 | 8 => 4 | 9 => 4 | _ => 0
      | 11 => match b3.val with | 0 => 8 | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | 6 => 4 | 7 => 4 | 8 => 4 | 9 => 8 | _ => 0
      | 12 => match b3.val with | 7 => -2 | 9 => 2 | _ => 0
      | _ => 0
    | 12 => match b2.val with
      | 0 => match b3.val with | 6 => -3 | 7 => 3 | 8 => -3 | 9 => 3 | _ => 0
      | 1 => match b3.val with | 6 => -3 | 7 => -3 | 8 => 3 | 9 => 3 | _ => 0
      | 8 => match b3.val with | 6 => 2 | 9 => -2 | _ => 0
      | 9 => match b3.val with | 7 => -2 | 8 => 2 | _ => 0
      | 10 => match b3.val with | 7 => -2 | 8 => 2 | _ => 0
      | 11 => match b3.val with | 6 => 2 | 9 => -2 | _ => 0
      | 12 => match b3.val with | 6 => 1 | 7 => 1 | 8 => -1 | 9 => -1 | _ => 0
      | _ => 0
    | _ => 0
  | 7 => match b1.val with
    | 0 => match b2.val with
      | 0 => match b3.val with | 1 => -7 | _ => 0
      | 2 => match b3.val with | 1 => -3 | _ => 0
      | 3 => match b3.val with | 1 => -2 | 2 => -4 | 3 => 4 | 4 => 2 | _ => 0
      | 7 => match b3.val with | 1 => 1 | _ => 0
      | 8 => match b3.val with | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | _ => 0
      | _ => 0
    | 2 => match b2.val with
      | 0 => match b3.val with | 1 => -3 | _ => 0
      | 2 => match b3.val with | 1 => -3 | _ => 0
      | 3 => match b3.val with | 1 => 2 | 4 => 2 | _ => 0
      | 7 => match b3.val with | 1 => 1 | _ => 0
      | _ => 0
    | 3 => match b2.val with
      | 0 => match b3.val with | 1 => -2 | 2 => -4 | 3 => 2 | 4 => 4 | _ => 0
      | 2 => match b3.val with | 1 => 2 | 3 => 2 | _ => 0
      | 3 => match b3.val with | 2 => -20 | 3 => 4 | 4 => 4 | _ => 0
      | 4 => match b3.val with | 1 => -4 | 2 => -4 | 4 => 20 | _ => 0
      | 5 => match b3.val with | 1 => -4 | 2 => -4 | 4 => 20 | _ => 0
      | 6 => match b3.val with | 2 => -20 | 3 => 4 | 4 => 4 | _ => 0
      | 7 => match b3.val with | 1 => 2 | 2 => -8 | 3 => 2 | 4 => -8 | _ => 0
      | 8 => match b3.val with | 1 => -10 | 2 => -4 | 3 => 10 | 4 => 4 | _ => 0
      | 9 => match b3.val with | 1 => -10 | 2 => -4 | 3 => 10 | 4 => 4 | _ => 0
      | 10 => match b3.val with | 1 => -10 | 2 => -4 | 3 => 10 | 4 => 4 | _ => 0
      | 11 => match b3.val with | 1 => -10 | 2 => -4 | 3 => 10 | 4 => 4 | _ => 0
      | _ => 0
    | 7 => match b2.val with
      | 0 => match b3.val with | 1 => 1 | _ => 0
      | 2 => match b3.val with | 1 => 1 | _ => 0
      | 3 => match b3.val with | 1 => 2 | 2 => -8 | 3 => -8 | 4 => 2 | _ => 0
      | 7 => match b3.val with | 1 => -3 | _ => 0
      | 8 => match b3.val with | 1 => -3 | 2 => 3 | 3 => 3 | 4 => -3 | _ => 0
      | _ => 0
    | 8 => match b2.val with
      | 0 => match b3.val with | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | _ => 0
      | 3 => match b3.val with | 1 => -10 | 2 => -4 | 3 => 4 | 4 => 10 | _ => 0
      | 4 => match b3.val with | 1 => -4 | 2 => -10 | 3 => 10 | 4 => 4 | _ => 0
      | 5 => match b3.val with | 1 => -4 | 2 => -10 | 3 => 10 | 4 => 4 | _ => 0
      | 6 => match b3.val with | 1 => -10 | 2 => -4 | 3 => 4 | 4 => 10 | _ => 0
      | 7 => match b3.val with | 1 => -3 | 2 => 3 | 3 => -3 | 4 => 3 | _ => 0
      | 8 => match b3.val with | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | _ => 0
      | 9 => match b3.val with | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | _ => 0
      | 10 => match b3.val with | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | _ => 0
      | 11 => match b3.val with | 1 => 8 | 2 => 8 | 3 => -8 | 4 => -8 | _ => 0
      | _ => 0
    | _ => 0
  | 8 => match b1.val with
    | 0 => match b2.val with
      | 0 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 8 => 2 | 9 => 2 | _ => 0
      | 1 => match b3.val with | 8 => -2 | 9 => 2 | _ => 0
      | 3 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 8 => -6 | 9 => -6 | _ => 0
      | 4 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 8 => -6 | 9 => -6 | _ => 0
      | 5 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 8 => -6 | 9 => -6 | _ => 0
      | 6 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 8 => -6 | 9 => -6 | _ => 0
      | 8 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 8 => -16 | 9 => 4 | _ => 0
      | 9 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 8 => 4 | 9 => -16 | _ => 0
      | 10 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 8 => 4 | 9 => -16 | _ => 0
      | 11 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 8 => -16 | 9 => 4 | _ => 0
      | 12 => match b3.val with | 8 => -10 | 9 => 10 | _ => 0
      | _ => 0
    | 1 => match b2.val with
      | 0 => match b3.val with | 8 => 2 | 9 => -2 | _ => 0
      | 1 => match b3.val with | 8 => -2 | 9 => -2 | _ => 0
      | 3 => match b3.val with | 8 => -6 | 9 => 6 | _ => 0
      | 4 => match b3.val with | 8 => -6 | 9 => 6 | _ => 0
      | 5 => match b3.val with | 8 => -6 | 9 => 6 | _ => 0
      | 6 => match b3.val with | 8 => -6 | 9 => 6 | _ => 0
      | 8 => match b3.val with | 8 => 16 | 9 => -4 | _ => 0
      | 9 => match b3.val with | 8 => 4 | 9 => -16 | _ => 0
      | 10 => match b3.val with | 8 => 4 | 9 => -16 | _ => 0
      | 11 => match b3.val with | 8 => 16 | 9 => -4 | _ => 0
      | 12 => match b3.val with | 8 => 6 | 9 => 6 | _ => 0
      | _ => 0
    | 3 => match b2.val with
      | 0 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 8 => -6 | 9 => -6 | _ => 0
      | 1 => match b3.val with | 8 => 6 | 9 => -6 | _ => 0
      | 3 => match b3.val with | 0 => -8 | 1 => 8 | 2 => -4 | 3 => -4 | 4 => -4 | 6 => -8 | 7 => -8 | 8 => 8 | 9 => 8 | _ => 0
      | 4 => match b3.val with | 0 => -8 | 1 => -4 | 2 => -4 | 3 => 8 | 4 => -4 | 6 => -8 | 7 => -8 | 8 => 8 | 9 => 8 | _ => 0
      | 5 => match b3.val with | 0 => -8 | 1 => -4 | 2 => -4 | 3 => 8 | 4 => -4 | 6 => -8 | 7 => -8 | 8 => 8 | 9 => 8 | _ => 0
      | 6 => match b3.val with | 0 => -8 | 1 => 8 | 2 => -4 | 3 => -4 | 4 => -4 | 6 => -8 | 7 => -8 | 8 => 8 | 9 => 8 | _ => 0
      | 7 => match b3.val with | 1 => 6 | 3 => -6 | _ => 0
      | 8 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 9 => 4 | _ => 0
      | 9 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 8 => 4 | _ => 0
      | 10 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 8 => 4 | _ => 0
      | 11 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 9 => 4 | _ => 0
      | 12 => match b3.val with | 8 => -2 | 9 => 2 | _ => 0
      | _ => 0
    | 4 => match b2.val with
      | 0 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 8 => -6 | 9 => -6 | _ => 0
      | 1 => match b3.val with | 8 => 6 | 9 => -6 | _ => 0
      | 3 => match b3.val with | 0 => -8 | 1 => -4 | 2 => -4 | 3 => -4 | 4 => 8 | 6 => -8 | 7 => -8 | 8 => 8 | 9 => 8 | _ => 0
      | 4 => match b3.val with | 0 => -8 | 1 => -4 | 2 => 8 | 3 => -4 | 4 => -4 | 6 => -8 | 7 => -8 | 8 => 8 | 9 => 8 | _ => 0
      | 5 => match b3.val with | 0 => -8 | 1 => -4 | 2 => 8 | 3 => -4 | 4 => -4 | 6 => -8 | 7 => -8 | 8 => 8 | 9 => 8 | _ => 0
      | 6 => match b3.val with | 0 => -8 | 1 => -4 | 2 => -4 | 3 => -4 | 4 => 8 | 6 => -8 | 7 => -8 | 8 => 8 | 9 => 8 | _ => 0
      | 7 => match b3.val with | 2 => -6 | 4 => 6 | _ => 0
      | 8 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 9 => 4 | _ => 0
      | 9 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 8 => 4 | _ => 0
      | 10 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 8 => 4 | _ => 0
      | 11 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 9 => 4 | _ => 0
      | 12 => match b3.val with | 8 => -2 | 9 => 2 | _ => 0
      | _ => 0
    | 5 => match b2.val with
      | 0 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 8 => -6 | 9 => -6 | _ => 0
      | 1 => match b3.val with | 8 => 6 | 9 => -6 | _ => 0
      | 3 => match b3.val with | 0 => -8 | 1 => 8 | 2 => -4 | 3 => -4 | 4 => -4 | 6 => -8 | 7 => -8 | 8 => 8 | 9 => 8 | _ => 0
      | 4 => match b3.val with | 0 => -8 | 1 => -4 | 2 => -4 | 3 => 8 | 4 => -4 | 6 => -8 | 7 => -8 | 8 => 8 | 9 => 8 | _ => 0
      | 5 => match b3.val with | 0 => -8 | 1 => -4 | 2 => -4 | 3 => 8 | 4 => -4 | 6 => -8 | 7 => -8 | 8 => 8 | 9 => 8 | _ => 0
      | 6 => match b3.val with | 0 => -8 | 1 => 8 | 2 => -4 | 3 => -4 | 4 => -4 | 6 => -8 | 7 => -8 | 8 => 8 | 9 => 8 | _ => 0
      | 7 => match b3.val with | 1 => 6 | 3 => -6 | _ => 0
      | 8 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 9 => 4 | _ => 0
      | 9 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 8 => 4 | _ => 0
      | 10 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 8 => 4 | _ => 0
      | 11 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 9 => 4 | _ => 0
      | 12 => match b3.val with | 8 => -2 | 9 => 2 | _ => 0
      | _ => 0
    | 6 => match b2.val with
      | 0 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 8 => -6 | 9 => -6 | _ => 0
      | 1 => match b3.val with | 8 => 6 | 9 => -6 | _ => 0
      | 3 => match b3.val with | 0 => -8 | 1 => -4 | 2 => -4 | 3 => -4 | 4 => 8 | 6 => -8 | 7 => -8 | 8 => 8 | 9 => 8 | _ => 0
      | 4 => match b3.val with | 0 => -8 | 1 => -4 | 2 => 8 | 3 => -4 | 4 => -4 | 6 => -8 | 7 => -8 | 8 => 8 | 9 => 8 | _ => 0
      | 5 => match b3.val with | 0 => -8 | 1 => -4 | 2 => 8 | 3 => -4 | 4 => -4 | 6 => -8 | 7 => -8 | 8 => 8 | 9 => 8 | _ => 0
      | 6 => match b3.val with | 0 => -8 | 1 => -4 | 2 => -4 | 3 => -4 | 4 => 8 | 6 => -8 | 7 => -8 | 8 => 8 | 9 => 8 | _ => 0
      | 7 => match b3.val with | 2 => -6 | 4 => 6 | _ => 0
      | 8 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 9 => 4 | _ => 0
      | 9 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 8 => 4 | _ => 0
      | 10 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 8 => 4 | _ => 0
      | 11 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 9 => 4 | _ => 0
      | 12 => match b3.val with | 8 => -2 | 9 => 2 | _ => 0
      | _ => 0
    | 7 => match b2.val with
      | 3 => match b3.val with | 1 => 6 | 4 => -6 | _ => 0
      | 4 => match b3.val with | 2 => -6 | 3 => 6 | _ => 0
      | 5 => match b3.val with | 2 => -6 | 3 => 6 | _ => 0
      | 6 => match b3.val with | 1 => 6 | 4 => -6 | _ => 0
      | 7 => match b3.val with | 1 => 3 | 2 => 3 | 3 => -3 | 4 => -3 | _ => 0
      | _ => 0
    | 8 => match b2.val with
      | 0 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 8 => 4 | 9 => -16 | _ => 0
      | 1 => match b3.val with | 8 => -4 | 9 => 16 | _ => 0
      | 3 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 8 => 4 | _ => 0
      | 4 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 8 => 4 | _ => 0
      | 5 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 8 => 4 | _ => 0
      | 6 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 8 => 4 | _ => 0
      | _ => 0
    | 9 => match b2.val with
      | 0 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 8 => -16 | 9 => 4 | _ => 0
      | 1 => match b3.val with | 8 => -16 | 9 => 4 | _ => 0
      | 3 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 9 => 4 | _ => 0
      | 4 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 9 => 4 | _ => 0
      | 5 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 9 => 4 | _ => 0
      | 6 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 9 => 4 | _ => 0
      | _ => 0
    | 10 => match b2.val with
      | 0 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 8 => 4 | 9 => -16 | _ => 0
      | 1 => match b3.val with | 8 => -4 | 9 => 16 | _ => 0
      | 3 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 8 => 4 | _ => 0
      | 4 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 8 => 4 | _ => 0
      | 5 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 8 => 4 | _ => 0
      | 6 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 8 => 4 | _ => 0
      | _ => 0
    | 11 => match b2.val with
      | 0 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 8 => -16 | 9 => 4 | _ => 0
      | 1 => match b3.val with | 8 => -16 | 9 => 4 | _ => 0
      | 3 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 9 => 4 | _ => 0
      | 4 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 9 => 4 | _ => 0
      | 5 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 9 => 4 | _ => 0
      | 6 => match b3.val with | 0 => 8 | 6 => 8 | 7 => 8 | 9 => 4 | _ => 0
      | _ => 0
    | 12 => match b2.val with
      | 0 => match b3.val with | 8 => 10 | 9 => -10 | _ => 0
      | 1 => match b3.val with | 8 => 6 | 9 => 6 | _ => 0
      | 3 => match b3.val with | 8 => 2 | 9 => -2 | _ => 0
      | 4 => match b3.val with | 8 => 2 | 9 => -2 | _ => 0
      | 5 => match b3.val with | 8 => 2 | 9 => -2 | _ => 0
      | 6 => match b3.val with | 8 => 2 | 9 => -2 | _ => 0
      | _ => 0
    | _ => 0
  | 12 => match b1.val with
    | 0 => match b2.val with
      | 0 => match b3.val with | 6 => 3 | _ => 0
      | 1 => match b3.val with | 6 => -1 | _ => 0
      | 3 => match b3.val with | 6 => 7 | 7 => 7 | 8 => -7 | 9 => -7 | _ => 0
      | 8 => match b3.val with | 6 => 2 | 7 => 12 | 8 => -12 | 9 => -2 | _ => 0
      | 12 => match b3.val with | 6 => -5 | _ => 0
      | _ => 0
    | 1 => match b2.val with
      | 0 => match b3.val with | 6 => -1 | _ => 0
      | 1 => match b3.val with | 6 => -1 | _ => 0
      | 3 => match b3.val with | 6 => 3 | 7 => -3 | 8 => -3 | 9 => 3 | _ => 0
      | 8 => match b3.val with | 6 => -2 | 7 => 8 | 8 => 8 | 9 => -2 | _ => 0
      | 12 => match b3.val with | 6 => 3 | _ => 0
      | _ => 0
    | 3 => match b2.val with
      | 0 => match b3.val with | 6 => 7 | 7 => 7 | 8 => -7 | 9 => -7 | _ => 0
      | 1 => match b3.val with | 6 => 3 | 7 => -3 | 8 => 3 | 9 => -3 | _ => 0
      | 3 => match b3.val with | 6 => -8 | 7 => -8 | 8 => 8 | 9 => 8 | _ => 0
      | 4 => match b3.val with | 6 => -8 | 7 => -8 | 8 => 8 | 9 => 8 | _ => 0
      | 5 => match b3.val with | 6 => -8 | 7 => -8 | 8 => 8 | 9 => 8 | _ => 0
      | 6 => match b3.val with | 6 => -8 | 7 => -8 | 8 => 8 | 9 => 8 | _ => 0
      | 8 => match b3.val with | 6 => 2 | 7 => 4 | 8 => -4 | 9 => -2 | _ => 0
      | 9 => match b3.val with | 6 => 4 | 7 => 2 | 8 => -2 | 9 => -4 | _ => 0
      | 10 => match b3.val with | 6 => 4 | 7 => 2 | 8 => -2 | 9 => -4 | _ => 0
      | 11 => match b3.val with | 6 => 2 | 7 => 4 | 8 => -4 | 9 => -2 | _ => 0
      | 12 => match b3.val with | 6 => -1 | 7 => 1 | 8 => -1 | 9 => 1 | _ => 0
      | _ => 0
    | 8 => match b2.val with
      | 0 => match b3.val with | 6 => 2 | 7 => 12 | 8 => -2 | 9 => -12 | _ => 0
      | 1 => match b3.val with | 6 => -2 | 7 => 8 | 8 => -2 | 9 => 8 | _ => 0
      | 3 => match b3.val with | 6 => 2 | 7 => 4 | 8 => -2 | 9 => -4 | _ => 0
      | 4 => match b3.val with | 6 => 2 | 7 => 4 | 8 => -2 | 9 => -4 | _ => 0
      | 5 => match b3.val with | 6 => 2 | 7 => 4 | 8 => -2 | 9 => -4 | _ => 0
      | 6 => match b3.val with | 6 => 2 | 7 => 4 | 8 => -2 | 9 => -4 | _ => 0
      | _ => 0
    | 12 => match b2.val with
      | 0 => match b3.val with | 6 => -5 | _ => 0
      | 1 => match b3.val with | 6 => 3 | _ => 0
      | 3 => match b3.val with | 6 => -1 | 7 => 1 | 8 => 1 | 9 => -1 | _ => 0
      | _ => 0
    | _ => 0
  | _ => 0

set_option maxHeartbeats 1600000 in
/-- **HEADLINE `k = 4` RESOLUTION 3 (`M1_not_PGIdentifiable` & `O2_not_PGIdentifiable`):**
`M1 = {{0}, {1}, {2}, {0,1,2}, {0,3}, {1,2,3}, {0,1,2,3}}` (and hence `O2`!)
is STRICTLY NON-IDENTIFIABLE via `V₄ × ℤ₂`-equivariant Parity-Ghost `SplitBox`, completing
**100.00% (`1,992 / 1,992`) of ALL arbitrary `k = 4` diamond hypergraphs**! -/
theorem M1_not_PGIdentifiable :
    ¬ PGIdentifiable (diamondGraph 4) (diamondPremises 4 F4_M1) {vE 4} ∅ := by
  refine pg3_not_PGIdentifiable_of_reduced F4_M1 m1W1Base (by decide) ?_ ?_
  · intro S hS c0 c1 c2 c3
    simp only [F4_M1, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [pg3XS_a0, Bool.not_false, Bool.not_true, Bool.false_eq_true, Finset.mem_singleton, ↓reduceIte,
        show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide]
      fin_cases c1 <;> (revert c2 c3; decide)
    · simp only [pg3XS_a0, Bool.not_false, Bool.not_true, Bool.false_eq_true, Finset.mem_singleton, ↓reduceIte,
        show (0 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 1 by decide]
      fin_cases c0 <;> (revert c2 c3; decide)
    · simp only [pg3XS_a0, Bool.not_false, Bool.not_true, Bool.false_eq_true, Finset.mem_singleton, ↓reduceIte,
        show (0 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 2 by decide, show (3 : Fin 4) ≠ 2 by decide]
      fin_cases c0 <;> (revert c1 c3; decide)
    · simp only [pg3XS_a0, Bool.not_false, Bool.not_true, Bool.false_eq_true, show (0 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) by decide,
        show (1 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) by decide,
        show (2 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) by decide,
        show (3 : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4)) by decide, ↓reduceIte]
      revert c3; decide
    · simp only [pg3XS_a0, Bool.not_false, Bool.not_true, Bool.false_eq_true, show (0 : Fin 4) ∈ ({0, 3} : Finset (Fin 4)) by decide,
        show (1 : Fin 4) ∉ ({0, 3} : Finset (Fin 4)) by decide,
        show (2 : Fin 4) ∉ ({0, 3} : Finset (Fin 4)) by decide,
        show (3 : Fin 4) ∈ ({0, 3} : Finset (Fin 4)) by decide, ↓reduceIte]
      revert c1 c2; decide
    · simp only [pg3XS_a0, Bool.not_false, Bool.not_true, Bool.false_eq_true, show (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4)) by decide,
        show (1 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)) by decide,
        show (2 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)) by decide,
        show (3 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)) by decide, ↓reduceIte]
      revert c0; decide
    · simp only [pg3XS_a0, Bool.not_false, Bool.not_true, Bool.false_eq_true, show (0 : Fin 4) ∈ ({0, 1, 2, 3} : Finset (Fin 4)) by decide,
        show (1 : Fin 4) ∈ ({0, 1, 2, 3} : Finset (Fin 4)) by decide,
        show (2 : Fin 4) ∈ ({0, 1, 2, 3} : Finset (Fin 4)) by decide,
        show (3 : Fin 4) ∈ ({0, 1, 2, 3} : Finset (Fin 4)) by decide, ↓reduceIte]
      decide
  · intro S hS c0 c1 c2 c3
    simp only [F4_M1, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [pg3XS_a4, Bool.not_false, Bool.not_true, Bool.false_eq_true, Finset.mem_singleton, ↓reduceIte,
        show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide]
      fin_cases c1 <;> (revert c2 c3; decide)
    · simp only [pg3XS_a4, Bool.not_false, Bool.not_true, Bool.false_eq_true, Finset.mem_singleton, ↓reduceIte,
        show (0 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 1 by decide]
      fin_cases c0 <;> (revert c2 c3; decide)
    · simp only [pg3XS_a4, Bool.not_false, Bool.not_true, Bool.false_eq_true, Finset.mem_singleton, ↓reduceIte,
        show (0 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 2 by decide, show (3 : Fin 4) ≠ 2 by decide]
      fin_cases c0 <;> (revert c1 c3; decide)
    · simp only [pg3XS_a4, Bool.not_false, Bool.not_true, Bool.false_eq_true, show (0 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) by decide,
        show (1 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) by decide,
        show (2 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) by decide,
        show (3 : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4)) by decide, ↓reduceIte]
      revert c3; decide
    · simp only [pg3XS_a4, Bool.not_false, Bool.not_true, Bool.false_eq_true, show (0 : Fin 4) ∈ ({0, 3} : Finset (Fin 4)) by decide,
        show (1 : Fin 4) ∉ ({0, 3} : Finset (Fin 4)) by decide,
        show (2 : Fin 4) ∉ ({0, 3} : Finset (Fin 4)) by decide,
        show (3 : Fin 4) ∈ ({0, 3} : Finset (Fin 4)) by decide, ↓reduceIte]
      revert c1 c2; decide
    · simp only [pg3XS_a4, Bool.not_false, Bool.not_true, Bool.false_eq_true, show (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4)) by decide,
        show (1 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)) by decide,
        show (2 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)) by decide,
        show (3 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)) by decide, ↓reduceIte]
      revert c0; decide
    · simp only [pg3XS_a4, Bool.not_false, Bool.not_true, Bool.false_eq_true, show (0 : Fin 4) ∈ ({0, 1, 2, 3} : Finset (Fin 4)) by decide,
        show (1 : Fin 4) ∈ ({0, 1, 2, 3} : Finset (Fin 4)) by decide,
        show (2 : Fin 4) ∈ ({0, 1, 2, 3} : Finset (Fin 4)) by decide,
        show (3 : Fin 4) ∈ ({0, 1, 2, 3} : Finset (Fin 4)) by decide, ↓reduceIte]
      decide

theorem O2_not_PGIdentifiable :
    ¬ PGIdentifiable (diamondGraph 4) (diamondPremises 4 F4_O2) {vE 4} ∅ :=
  diamond_not_PGIdentifiable_mono (by omega) (by decide : F4_O2 ⊆ F4_M1) M1_not_PGIdentifiable

end ArbitraryK4Complete

end TCDiamondComplete
end Causality
