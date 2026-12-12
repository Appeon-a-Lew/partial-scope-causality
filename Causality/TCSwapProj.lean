import Causality.TCT3MCT

/-!
# Generalized Tensor-Network Swap-and-Projection (`TensorSwapProj`) & Infinite Arity Hierarchy

This module establishes the **universal arbitrary-arity multilinear Swap-and-Projection theorem**
(`tensorSwapProj_eq`) and proves that NO fixed-arity block-tensor extension of `TC` (including
`TCPlus2 := TC + ADMG Gen-MCT + ADMG Block T3MCT`) is complete for general partial-scope
identifiability over all finite domains.

## Main Results
1. **Universal Arbitrary-Arity Multilinear Engine (`tensorSwapProj_eq`):**
   Over ANY finite branch index type `K`, ANY finite domains `I_A` and `I : K → Type`, and ANY
   real functions `p₁, p₂`, `B₁, B₂`, `W₁, W₂` (zero positivity, zero rank assumptions), if a
   distinguished subset `J ⊆ K` and a premise family `ℱ ⊆ 2^K` admit a `SwapStep` path from
   `(· ∈ J, false)` to `(· ∈ J, true)`, then the full contraction agrees between the two models.
2. **Infinite Coprime-Block Family (`coprimeSwapPath`, `coprime_diamond_trace_eq`):**
   For EVERY integer `p ≥ 2` (`k = 2p + 1` branches, `n = 2p + 3` nodes), the `(2p + 4)`-premise
   family `{K, X₀, …, X_{2p}, X_J, X_{J̄}}` (`|J| = p`, `|J̄| = p + 1`) admits an explicit
   constructive `SwapStep` path of length `O(p²)` and identifies `P(E)` over ALL finite models.
3. **Semi-Markovian ADMG Block Lifting (`admgSwapProj_PGIdentifiable`, `admgBlockT3MCT_PGIdentifiable`):**
   Lifts `tensorSwapProj_eq` to arbitrary semi-Markovian ADMGs with arbitrary internal directed
   and bidirected confounders inside the anchor block `A`, inside every branch block `B i`, and
   inside the sink block `W`. Includes the confounded 6-node ADMG witness `G9_confB` (`B1 ↔ B2`).
4. **Strict 4-Level All-Models Hierarchy (`TC ⊊ TCPlus ⊊ TCPlus2 ⊊ TCUniversal`):**
   - `TCPlus2 := TC + ADMG Gen-MCT + ADMG Block T3MCT` (strictly stronger than `TCPlus` at `n = 5`,
     via `g9_target_TCPlus2Identifies`).
   - `TCUniversal := TC + ADMG Gen-MCT + ADMG SwapProj` (sound on all semi-Markovian ADMGs,
     subsumes `TCPlus2` and the entire infinite coprime hierarchy).
   - **Disproof of Completeness of `TCPlus2` (`tcPlus2_incomplete_general`):**
     At `n = 9` (`p = 3, k = 7`, `G_diamond7`, 10 premises `S7_9`), `P(E)` is `TCUniversal`-identifiable
     (and hence `PGIdentifiable`) via `coprimeSwapPath 3`, yet a clean 3-clause inductive invariant
     `Inv9` proves `¬ TCPlus2Identifies G_diamond7 S7_9 {8} ∅`!
-/

open scoped BigOperators Classical

namespace Causality
namespace TCSwapProj

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness
open TCMCTIncompleteness TCPlus TCT3MCT

/-! ### Part 1: Universal Arbitrary-Arity Multilinear Swap-and-Projection (`tensorSwapProj_eq`) -/

section TensorAlgebra

/-- Merge a sub-assignment on `S ⊆ K` with the complementary assignment on `univ \ S`. -/
def mergeSub {K : Type} [DecidableEq K] [Fintype K] {I : K → Type} (S : Finset K)
    (xS : ∀ i : S, I i) (xR : ∀ i : (Finset.univ \ S : Finset K), I i) : ∀ i : K, I i :=
  fun i => if hi : i ∈ S then xS ⟨i, hi⟩
    else xR ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- Equivalence splitting a dependent assignment `∀ i : K, I i` across `S` and `univ \ S`. -/
def splitPi {K : Type} [DecidableEq K] [Fintype K] {I : K → Type} (S : Finset K) :
    (∀ i : K, I i) ≃ ((∀ i : S, I i) × (∀ i : (Finset.univ \ S : Finset K), I i)) where
  toFun b := (fun i => b i.val, fun i => b i.val)
  invFun p := mergeSub S p.1 p.2
  left_inv b := by
    funext i; by_cases hi : i ∈ S <;> simp [mergeSub, hi]
  right_inv := fun ⟨p1, p2⟩ => by
    ext i
    · simp [mergeSub, i.2]
    · have hi : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2
      simp [mergeSub, hi]

/-- One elementary alternating swap step in the branch-subset hypergraph `(K, J, ℱ)`.
A subset `S ∈ ℱ` (lying entirely inside `J` or entirely outside `J`) simultaneously flips
all `s i` (`i ∈ S`) and `w` whenever every `i ∈ S` currently matches `w`. -/
def SwapStep {K : Type} [DecidableEq K] (J : Finset K) (ℱ : Finset (Finset K))
    (st₁ st₂ : (K → Bool) × Bool) : Prop :=
  ∃ S ∈ ℱ, (S ⊆ J ∨ Disjoint S J) ∧ (∀ i ∈ S, st₁.1 i = st₁.2) ∧
    st₂.2 = !st₁.2 ∧ st₂.1 = fun i => if i ∈ S then !st₁.2 else st₁.1 i

/-- **Universal Arbitrary-Arity Tensor-Network Swap-and-Projection Theorem (`tensorSwapProj_eq`):**
Over ANY finite index type `K`, ANY finite types `I_A` and `I : K → Type`, and ANY real functions
(ZERO positivity, ZERO rank assumptions!), a `SwapStep` path from `(· ∈ J, false)` to
`(· ∈ J, true)` together with the joint `K`-identity and the `ℱ`-contraction identities forces
the full contraction to agree between the two models! -/
theorem tensorSwapProj_eq
    {K : Type} [Fintype K] [DecidableEq K]
    {I_A : Type} [Fintype I_A] [DecidableEq I_A]
    {I : K → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (J : Finset K) (ℱ : Finset (Finset K))
    (p1 p2 : I_A → ℝ)
    (B1 B2 : ∀ i : K, I_A → I i → ℝ)
    (W1 W2 : (∀ i : K, I i) → ℝ)
    (hK : ∀ b : (∀ i : K, I i),
      ∑ a : I_A, p1 a * (∏ i : K, B1 i a (b i)) =
      ∑ a : I_A, p2 a * (∏ i : K, B2 i a (b i)))
    (hX : ∀ S ∈ ℱ, ∀ (a : I_A) (bR : ∀ i : (Finset.univ \ S : Finset K), I i),
      ∑ bS : (∀ i : S, I i), (∏ i : S, B1 i.val a (bS i)) * W1 (mergeSub S bS bR) =
      ∑ bS : (∀ i : S, I i), (∏ i : S, B2 i.val a (bS i)) * W2 (mergeSub S bS bR))
    (hpath : Relation.ReflTransGen (SwapStep J ℱ)
      (fun i => decide (i ∈ J), false) (fun i => decide (i ∈ J), true)) :
    ∑ a : I_A, ∑ b : (∀ i : K, I i), p1 a * (∏ i : K, B1 i a (b i)) * W1 b =
    ∑ a : I_A, ∑ b : (∀ i : K, I i), p2 a * (∏ i : K, B2 i a (b i)) * W2 b := by
  -- Evaluate a swap-graph state `(s, w)` at fixed `(a, a') : I_A × I_A`.
  let evalSt : I_A → I_A → ((K → Bool) × Bool) → ℝ := fun a a' st =>
    ∑ b : (∀ i : K, I i),
      (∏ i : K, (if st.1 i then B2 i else B1 i) (if i ∈ J then a' else a) (b i)) *
      (if st.2 then W2 b else W1 b)
  -- Step 1: Every `SwapStep` preserves `evalSt a a'`.
  have hstep : ∀ (a a' : I_A) {st₁ st₂}, SwapStep J ℱ st₁ st₂ →
      evalSt a a' st₁ = evalSt a a' st₂ := by
    intro a a' st₁ st₂ ⟨S, hS, hSJ, hmatch, hw2, hs2⟩
    let a_use : I_A := if S ⊆ J then a' else a
    have ha_use : ∀ i ∈ S, (if i ∈ J then a' else a) = a_use := by
      intro i hi
      rcases hSJ with hsub | hdisj
      · simp [a_use, hsub, hsub hi]
      · have hnot : i ∉ J := Finset.disjoint_left.mp hdisj hi
        by_cases hsub : S ⊆ J
        · exact absurd (hsub hi) hnot
        · simp [a_use, hsub, hnot]
    have hsplit : ∀ (st : (K → Bool) × Bool),
        evalSt a a' st =
        ∑ bR : (∀ i : (Finset.univ \ S : Finset K), I i),
          (∏ i : (Finset.univ \ S : Finset K),
            (if st.1 i.val then B2 i.val else B1 i.val) (if i.val ∈ J then a' else a) (bR i)) *
          (∑ bS : (∀ i : S, I i),
            (∏ i : S,
              (if st.1 i.val then B2 i.val else B1 i.val) (if i.val ∈ J then a' else a) (bS i)) *
            (if st.2 then W2 (mergeSub S bS bR) else W1 (mergeSub S bS bR))) := by
      intro st
      dsimp only [evalSt]
      rw [← Equiv.sum_comp (splitPi S).symm, Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl; intro bR _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro bS _
      have hprod : (∏ i : K,
            (if st.1 i then B2 i else B1 i) (if i ∈ J then a' else a) (mergeSub S bS bR i)) =
          (∏ i : (Finset.univ \ S : Finset K),
            (if st.1 i.val then B2 i.val else B1 i.val) (if i.val ∈ J then a' else a) (bR i)) *
          (∏ i : S,
            (if st.1 i.val then B2 i.val else B1 i.val) (if i.val ∈ J then a' else a) (bS i)) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ S)]
        congr 1
        · rw [← Finset.prod_coe_sort]
          apply Finset.prod_congr rfl; intro i _
          have hi : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2
          simp [mergeSub, hi]
        · rw [← Finset.prod_coe_sort]
          apply Finset.prod_congr rfl; intro i _
          simp [mergeSub, i.2]
      change (∏ i : K, (if st.1 i then B2 i else B1 i) (if i ∈ J then a' else a)
        (mergeSub S bS bR i)) * (if st.2 then W2 (mergeSub S bS bR) else W1 (mergeSub S bS bR)) = _
      rw [hprod, mul_assoc]
    rw [hsplit st₁, hsplit st₂]
    apply Finset.sum_congr rfl; intro bR _
    have hout :
        (∏ i : (Finset.univ \ S : Finset K),
          (if st₁.1 i.val then B2 i.val else B1 i.val) (if i.val ∈ J then a' else a) (bR i)) =
        (∏ i : (Finset.univ \ S : Finset K),
          (if st₂.1 i.val then B2 i.val else B1 i.val) (if i.val ∈ J then a' else a) (bR i)) := by
      apply Finset.prod_congr rfl; intro i _
      have hi : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2
      rw [hs2]; simp [hi]
    rw [hout]; congr 1
    have hin1 : ∀ bS : (∀ i : S, I i),
        (∏ i : S, (if st₁.1 i.val then B2 i.val else B1 i.val) (if i.val ∈ J then a' else a) (bS i)) =
        (∏ i : S, (if st₁.2 then B2 i.val else B1 i.val) a_use (bS i)) := by
      intro bS; apply Finset.prod_congr rfl; intro i _
      rw [hmatch i.val i.2, ha_use i.val i.2]
    have hin2 : ∀ bS : (∀ i : S, I i),
        (∏ i : S, (if st₂.1 i.val then B2 i.val else B1 i.val) (if i.val ∈ J then a' else a) (bS i)) =
        (∏ i : S, (if !st₁.2 then B2 i.val else B1 i.val) a_use (bS i)) := by
      intro bS; apply Finset.prod_congr rfl; intro i _
      rw [hs2, ha_use i.val i.2]; simp [i.2]
    simp_rw [hin1, hin2, hw2]
    cases hst : st₁.2
    · simpa [hst] using hX S hS a_use bR
    · simpa [hst] using (hX S hS a_use bR).symm
  -- Step 2: Induction along `hpath` gives the swap identity for ALL `a, a' : I_A`!
  have hswap : ∀ a a' : I_A,
      ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset K), I i),
        (∏ i : J, B2 i.val a' (bJ i)) *
        (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) *
        W1 (mergeSub J bJ bR) =
      ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset K), I i),
        (∏ i : J, B2 i.val a' (bJ i)) *
        (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) *
        W2 (mergeSub J bJ bR) := by
    intro a a'
    have heq_gen : ∀ st, Relation.ReflTransGen (SwapStep J ℱ) (fun i => decide (i ∈ J), false) st →
        evalSt a a' (fun i => decide (i ∈ J), false) = evalSt a a' st := by
      intro st hp
      induction hp with
      | refl => rfl
      | tail _ hst ih => exact ih.trans (hstep a a' hst)
    have heq : evalSt a a' (fun i => decide (i ∈ J), false) =
        evalSt a a' (fun i => decide (i ∈ J), true) := heq_gen _ hpath
    have hrewrite : ∀ (W : (∀ i : K, I i) → ℝ) (w : Bool) (hW : (if w then W2 else W1) = W),
        evalSt a a' (fun i => decide (i ∈ J), w) =
        ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset K), I i),
          (∏ i : J, B2 i.val a' (bJ i)) *
          (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) *
          W (mergeSub J bJ bR) := by
      intro W w hW
      dsimp only [evalSt]
      rw [← Equiv.sum_comp (splitPi J).symm, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro bJ _
      apply Finset.sum_congr rfl; intro bR _
      have hprod :
          (∏ i : K, (if decide (i ∈ J) then B2 i else B1 i) (if i ∈ J then a' else a)
            (mergeSub J bJ bR i)) =
          (∏ i : J, B2 i.val a' (bJ i)) *
          (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ J), mul_comm]
        congr 1
        · rw [← Finset.prod_coe_sort]
          apply Finset.prod_congr rfl; intro i _
          simp [mergeSub, i.2]
        · rw [← Finset.prod_coe_sort]
          apply Finset.prod_congr rfl; intro i _
          have hi : i.val ∉ J := (Finset.mem_sdiff.mp i.2).2
          simp [mergeSub, hi]
      have hWval : (if w then W2 (mergeSub J bJ bR) else W1 (mergeSub J bJ bR)) =
          W (mergeSub J bJ bR) := by
        cases w <;> simpa using congrFun hW (mergeSub J bJ bR)
      change (∏ i : K, (if decide (i ∈ J) then B2 i else B1 i) (if i ∈ J then a' else a)
        (mergeSub J bJ bR i)) * (if w then W2 (mergeSub J bJ bR) else W1 (mergeSub J bJ bR)) = _
      rw [hprod, hWval]
    rw [← hrewrite W1 false rfl, ← hrewrite W2 true rfl]
    exact heq
  -- Step 3: Extend by linearity to all `y ∈ V := span ℝ { bJ ↦ ∏ i : J, B2 i a' (bJ i) }`!
  let gen : I_A → (∀ i : J, I i) → ℝ := fun a' bJ => ∏ i : J, B2 i.val a' (bJ i)
  let V : Submodule ℝ ((∀ i : J, I i) → ℝ) := Submodule.span ℝ (Set.range gen)
  have hspan : ∀ (a : I_A) (y : (∀ i : J, I i) → ℝ), y ∈ V →
      ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset K), I i),
        y bJ * (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) * W1 (mergeSub J bJ bR) =
      ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset K), I i),
        y bJ * (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) * W2 (mergeSub J bJ bR) := by
    intro a y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨a', rfl⟩
      exact hswap a a'
    | zero => simp
    | add x z _ _ ihx ihz =>
      have hl : ∀ W : (∀ i : K, I i) → ℝ,
          (∑ bJ, ∑ bR, (x + z) bJ * (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) *
            W (mergeSub J bJ bR)) =
          (∑ bJ, ∑ bR, x bJ * (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) *
            W (mergeSub J bJ bR)) +
          (∑ bJ, ∑ bR, z bJ * (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) *
            W (mergeSub J bJ bR)) := fun W => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      rw [hl W1, hl W2, ihx, ihz]
    | smul r x _ ihx =>
      have hl : ∀ W : (∀ i : K, I i) → ℝ,
          (∑ bJ, ∑ bR, (r • x) bJ * (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) *
            W (mergeSub J bJ bR)) =
          r * (∑ bJ, ∑ bR, x bJ * (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) *
            W (mergeSub J bJ bR)) := fun W => by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro bJ _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro bR _
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [hl W1, hl W2, ihx]
  -- Step 4: Linear projection `π : ((∀ i : J, I i) → ℝ) →ₗ[ℝ] V` preserves every `bJ`-fiber of `K`!
  obtain ⟨V', hcompl⟩ := Submodule.exists_isCompl V
  let π : ((∀ i : J, I i) → ℝ) →ₗ[ℝ] V := Submodule.projectionOnto V V' hcompl
  let Mπ : (∀ i : J, I i) → (∀ i : J, I i) → ℝ :=
    fun bJ bJ' => (π (Pi.single bJ' (1 : ℝ))).val bJ
  have hπ_eval : ∀ (f : (∀ i : J, I i) → ℝ) (bJ : ∀ i : J, I i),
      (π f).val bJ = ∑ bJ', Mπ bJ bJ' * f bJ' := by
    intro f bJ
    have hf : f = ∑ bJ' : (∀ i : J, I i), f bJ' • Pi.single bJ' (1 : ℝ) := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    conv_lhs => rw [hf]
    rw [map_sum, Submodule.coe_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl; intro bJ' _
    rw [map_smul, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hprod_split : ∀ (B : ∀ i : K, I_A → I i → ℝ) (a : I_A)
      (bJ : ∀ i : J, I i) (bR : ∀ i : (Finset.univ \ J : Finset K), I i),
      (∏ i : K, B i a (mergeSub J bJ bR i)) =
      (∏ i : J, B i.val a (bJ i)) *
      (∏ i : (Finset.univ \ J : Finset K), B i.val a (bR i)) := by
    intro B a bJ bR
    rw [← Finset.prod_sdiff (Finset.subset_univ J), mul_comm]
    congr 1
    · rw [← Finset.prod_coe_sort]
      apply Finset.prod_congr rfl; intro i _; simp [mergeSub, i.2]
    · rw [← Finset.prod_coe_sort]
      apply Finset.prod_congr rfl; intro i _
      have hi : i.val ∉ J := (Finset.mem_sdiff.mp i.2).2; simp [mergeSub, hi]
  have hK_mem : ∀ (bR : ∀ i : (Finset.univ \ J : Finset K), I i),
      (fun bJ => ∑ a : I_A, p2 a * (∏ i : K, B2 i a (mergeSub J bJ bR i))) ∈ V := by
    intro bR
    have heq : (fun bJ => ∑ a : I_A, p2 a * (∏ i : K, B2 i a (mergeSub J bJ bR i))) =
        ∑ a : I_A, (p2 a * ∏ i : (Finset.univ \ J : Finset K), B2 i.val a (bR i)) • gen a := by
      funext bJ
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gen, hprod_split]
      apply Finset.sum_congr rfl; intro a _; ring
    rw [heq]
    exact Submodule.sum_mem V fun a _ => Submodule.smul_mem V _ (Submodule.subset_span ⟨a, rfl⟩)
  let B1J : I_A → (∀ i : J, I i) → ℝ := fun a bJ => ∏ i : J, B1 i.val a (bJ i)
  have hK_proj : ∀ (bJ : ∀ i : J, I i) (bR : ∀ i : (Finset.univ \ J : Finset K), I i),
      ∑ a : I_A, p1 a * (∏ i : K, B1 i a (mergeSub J bJ bR i)) =
      ∑ a : I_A, p1 a * (π (B1J a)).val bJ *
        (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) := by
    intro bJ bR
    have hfix : (π (fun bJ' => ∑ a : I_A, p2 a * (∏ i : K, B2 i a (mergeSub J bJ' bR i)))).val bJ =
        ∑ a : I_A, p2 a * (∏ i : K, B2 i a (mergeSub J bJ bR i)) :=
      congrArg (fun (v : V) => v.val bJ)
        (Submodule.projectionOnto_apply_left hcompl ⟨_, hK_mem bR⟩)
    calc
      ∑ a : I_A, p1 a * (∏ i : K, B1 i a (mergeSub J bJ bR i))
          = ∑ a : I_A, p2 a * (∏ i : K, B2 i a (mergeSub J bJ bR i)) := hK (mergeSub J bJ bR)
      _ = (π (fun bJ' => ∑ a : I_A, p2 a * (∏ i : K, B2 i a (mergeSub J bJ' bR i)))).val bJ :=
            hfix.symm
      _ = ∑ bJ', Mπ bJ bJ' * (∑ a : I_A, p2 a * (∏ i : K, B2 i a (mergeSub J bJ' bR i))) :=
            hπ_eval _ bJ
      _ = ∑ bJ', Mπ bJ bJ' * (∑ a : I_A, p1 a * (∏ i : K, B1 i a (mergeSub J bJ' bR i))) := by
            apply Finset.sum_congr rfl; intro bJ' _; rw [← hK (mergeSub J bJ' bR)]
      _ = ∑ a : I_A, ∑ bJ', p1 a * (Mπ bJ bJ' * B1J a bJ') *
            (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) := by
            have h1 : ∀ bJ', Mπ bJ bJ' * (∑ a : I_A, p1 a * (∏ i : K, B1 i a (mergeSub J bJ' bR i))) =
                ∑ a : I_A, p1 a * (Mπ bJ bJ' * B1J a bJ') *
                  (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) := fun bJ' => by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
              rw [hprod_split]; dsimp only [B1J]; ring
            simp_rw [h1]; rw [Finset.sum_comm]
      _ = ∑ a : I_A, p1 a * (π (B1J a)).val bJ *
            (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) := by
            apply Finset.sum_congr rfl; intro a _
            rw [hπ_eval (B1J a) bJ, Finset.mul_sum, Finset.sum_mul]
  -- Step 5: Contract `K` against `W1` vs `W2` using `hK_proj` and `hspan`!
  have hcontract : ∀ (W : (∀ i : K, I i) → ℝ),
      (∑ b : (∀ i : K, I i), (∑ a : I_A, p1 a * (∏ i : K, B1 i a (b i))) * W b) =
      ∑ a : I_A, p1 a *
        (∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset K), I i),
          (π (B1J a)).val bJ *
          (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) *
          W (mergeSub J bJ bR)) := by
    intro W
    rw [← Equiv.sum_comp (splitPi J).symm, Fintype.sum_prod_type]
    calc
      ∑ bJ, ∑ bR, (∑ a, p1 a * (∏ i, B1 i a (mergeSub J bJ bR i))) * W (mergeSub J bJ bR)
          = ∑ bJ, ∑ bR, (∑ a, p1 a * (π (B1J a)).val bJ *
              (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i))) * W (mergeSub J bJ bR) := by
            apply Finset.sum_congr rfl; intro bJ _
            apply Finset.sum_congr rfl; intro bR _; rw [hK_proj bJ bR]
      _ = ∑ bJ, ∑ bR, ∑ a, p1 a * ((π (B1J a)).val bJ *
              (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) * W (mergeSub J bJ bR)) := by
            apply Finset.sum_congr rfl; intro bJ _
            apply Finset.sum_congr rfl; intro bR _
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; ring
      _ = ∑ a, p1 a * (∑ bJ, ∑ bR, (π (B1J a)).val bJ *
              (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) * W (mergeSub J bJ bR)) := by
            conv_lhs => arg 2; ext bJ; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro bJ _
            rw [Finset.mul_sum]
  calc
    ∑ a, ∑ b, p1 a * (∏ i, B1 i a (b i)) * W1 b
        = ∑ b, (∑ a, p1 a * (∏ i, B1 i a (b i))) * W1 b := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _; rw [Finset.sum_mul]
    _ = ∑ a, p1 a * (∑ bJ, ∑ bR, (π (B1J a)).val bJ *
          (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) * W1 (mergeSub J bJ bR)) :=
          hcontract W1
    _ = ∑ a, p1 a * (∑ bJ, ∑ bR, (π (B1J a)).val bJ *
          (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) * W2 (mergeSub J bJ bR)) := by
          apply Finset.sum_congr rfl; intro a _
          rw [hspan a (π (B1J a)).val (π (B1J a)).2]
    _ = ∑ b, (∑ a, p1 a * (∏ i, B1 i a (b i))) * W2 b := (hcontract W2).symm
    _ = ∑ b, (∑ a, p2 a * (∏ i, B2 i a (b i))) * W2 b := by
          apply Finset.sum_congr rfl; intro b _; rw [hK b]
    _ = ∑ a, ∑ b, p2 a * (∏ i, B2 i a (b i)) * W2 b := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _; rw [Finset.sum_mul]

/-! ### Part 1B: Infinite Coprime-Block Family (`coprimeSwapPath` for EVERY `p ≥ 2`) -/

/-- The `p`-element projection subset `{0, …, p - 1} ⊆ Fin (2p + 1)`. -/
def JCop (p : ℕ) : Finset (Fin (2 * p + 1)) :=
  Finset.univ.filter (fun i : Fin (2 * p + 1) => i.val < p)

/-- The complementary `(p + 1)`-element subset `{p, …, 2p} ⊆ Fin (2p + 1)`. -/
def JBarCop (p : ℕ) : Finset (Fin (2 * p + 1)) :=
  Finset.univ.filter (fun i : Fin (2 * p + 1) => p ≤ i.val)

/-- The `(2p + 3)`-element subset family `{ {0}, …, {2p}, JCop p, JBarCop p }`. -/
def FCop (p : ℕ) : Finset (Finset (Fin (2 * p + 1))) :=
  (Finset.univ.image (fun i : Fin (2 * p + 1) => ({i} : Finset (Fin (2 * p + 1))))) ∪
    {JCop p, JBarCop p}

/-- Singleton-swap invariant `invNat (s, w) = #{i | s i = true} + (if w then 0 else 1)`. -/
def invNat {K : Type} [Fintype K] [DecidableEq K] (st : (K → Bool) × Bool) : ℕ :=
  (Finset.univ.filter (fun i : K => st.1 i = true)).card + (if st.2 then 0 else 1)

private lemma singleSwap_step {K : Type} [Fintype K] [DecidableEq K]
    (J : Finset K) (ℱ : Finset (Finset K))
    (hsingle : ∀ i : K, ({i} : Finset K) ∈ ℱ)
    (s : K → Bool) (w : Bool) (i : K) (hi : s i = w) :
    SwapStep J ℱ (s, w) (fun j => if j = i then !w else s j, !w) := by
  refine ⟨{i}, hsingle i, ?_, ?_, rfl, ?_⟩
  · by_cases hij : i ∈ J
    · exact Or.inl (Finset.singleton_subset_iff.mpr hij)
    · exact Or.inr (Finset.disjoint_singleton_left.mpr hij)
  · intro j hj; rw [Finset.mem_singleton.mp hj]; exact hi
  · funext j; by_cases hj : j = i <;> simp [hj]

/-- **Singleton-Swap Connectivity Lemma:** Whenever `ℱ` contains all singletons `{i}`, any two
states with the same invariant `invNat st₁ = invNat st₂` are connected by a `SwapStep` path! -/
theorem singleSwap_reach {K : Type} [Fintype K] [DecidableEq K]
    (J : Finset K) (ℱ : Finset (Finset K))
    (hsingle : ∀ i : K, ({i} : Finset K) ∈ ℱ)
    (st₁ st₂ : (K → Bool) × Bool) (hinv : invNat st₁ = invNat st₂) :
    Relation.ReflTransGen (SwapStep J ℱ) st₁ st₂ := by
  suffices h : ∀ d : ℕ, ∀ st₁ st₂ : (K → Bool) × Bool,
      (Finset.univ.filter (fun i : K => st₁.1 i ≠ st₂.1 i)).card = d →
      invNat st₁ = invNat st₂ →
      Relation.ReflTransGen (SwapStep J ℱ) st₁ st₂ from
    h _ st₁ st₂ rfl hinv
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro ⟨s₁, w₁⟩ ⟨s₂, w₂⟩ hd hinv
    set T₁ := Finset.univ.filter (fun i : K => s₁ i = true)
    set T₂ := Finset.univ.filter (fun i : K => s₂ i = true)
    have hcard_inv : T₁.card + (if w₁ then 0 else 1) = T₂.card + (if w₂ then 0 else 1) := hinv
    cases w₁ <;> cases w₂
    · -- `w₁ = false, w₂ = false`: `T₁.card = T₂.card`
      have hce : T₁.card = T₂.card := by simpa using hcard_inv
      by_cases heq : s₁ = s₂
      · subst heq; exact Relation.ReflTransGen.refl
      · have hne : T₁ ≠ T₂ := by
          intro hT; apply heq; funext i
          have : i ∈ T₁ ↔ i ∈ T₂ := by rw [hT]
          simp only [T₁, T₂, Finset.mem_filter, Finset.mem_univ, true_and] at this
          cases h1 : s₁ i <;> cases h2 : s₂ i <;> simp_all
        have h2not1 : (T₂ \ T₁).Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
          exact hne (Finset.eq_of_subset_of_card_le hemp (le_of_eq hce)).symm
        have h1not2 : (T₁ \ T₂).Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
          exact hne (Finset.eq_of_subset_of_card_le hemp (le_of_eq hce.symm))
        obtain ⟨i, hi⟩ := h2not1
        obtain ⟨j, hj⟩ := h1not2
        have hi2 : s₂ i = true := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
        have hi1 : s₁ i = false := by
          have := (Finset.mem_sdiff.mp hi).2
          simp only [T₁, Finset.mem_filter, Finset.mem_univ, true_and] at this
          cases h1 : s₁ i <;> simp_all
        have hj1 : s₁ j = true := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
        have hj2 : s₂ j = false := by
          have := (Finset.mem_sdiff.mp hj).2
          simp only [T₂, Finset.mem_filter, Finset.mem_univ, true_and] at this
          cases h2 : s₂ j <;> simp_all
        have hij : j ≠ i := fun h => by rw [h, hi1] at hj1; exact Bool.false_ne_true hj1
        let s₁' : K → Bool := fun x => if x = i then true else s₁ x
        let s₁'' : K → Bool := fun x => if x = j then false else s₁' x
        have hstep1 : SwapStep J ℱ (s₁, false) (s₁', true) :=
          singleSwap_step J ℱ hsingle s₁ false i hi1
        have hs1'j : s₁' j = true := by simp [s₁', hij, hj1]
        have hstep2 : SwapStep J ℱ (s₁', true) (s₁'', false) :=
          singleSwap_step J ℱ hsingle s₁' true j hs1'j
        have hfilt : Finset.univ.filter (fun x : K => s₁'' x ≠ s₂ x) ⊂
            Finset.univ.filter (fun x : K => s₁ x ≠ s₂ x) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx => ?_, fun heqF => ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            by_cases hxj : x = j
            · subst hxj; simp [s₁'', hj2] at hx
            · by_cases hxi : x = i
              · subst hxi; simp [s₁'', s₁', hij.symm, hi2] at hx
              · simpa [s₁'', s₁', hxj, hxi] using hx
          · have hiIn : i ∈ Finset.univ.filter (fun x : K => s₁ x ≠ s₂ x) := by
              simp [hi1, hi2]
            rw [← heqF] at hiIn
            simp [s₁'', s₁', hij.symm, hi2] at hiIn
        have hlt : (Finset.univ.filter (fun x : K => s₁'' x ≠ s₂ x)).card < d := by
          rw [← hd]; exact Finset.card_lt_card hfilt
        have hinv'' : invNat (s₁'', false) = invNat (s₂, false) := by
          have hT'' : Finset.univ.filter (fun x : K => s₁'' x = true) = (insert i T₁).erase j := by
            ext x; simp only [T₁, s₁'', s₁', Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_erase, Finset.mem_insert]
            by_cases hxj : x = j
            · subst hxj; simp
            · by_cases hxi : x = i
              · subst hxi; simp [hij.symm]
              · simp [hxj, hxi]
          have hiNotT1 : i ∉ T₁ := (Finset.mem_sdiff.mp hi).2
          have hjInIns : j ∈ insert i T₁ := Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hj).1
          have hcard'' : (Finset.univ.filter (fun x : K => s₁'' x = true)).card = T₁.card := by
            rw [hT'', Finset.card_erase_of_mem hjInIns, Finset.card_insert_of_notMem hiNotT1]; omega
          simp only [invNat, hcard'', hce]; rfl
        exact Relation.ReflTransGen.head hstep1
          (Relation.ReflTransGen.head hstep2 (ih _ hlt (s₁'', false) (s₂, false) rfl hinv''))
    · -- `w₁ = false, w₂ = true`: `T₁.card + 1 = T₂.card`
      have hce : T₁.card + 1 = T₂.card := by simpa using hcard_inv
      have h2not1 : (T₂ \ T₁).Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        have := Finset.card_le_card hemp; omega
      obtain ⟨i, hi⟩ := h2not1
      have hi2 : s₂ i = true := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
      have hi1 : s₁ i = false := by
        have := (Finset.mem_sdiff.mp hi).2
        simp only [T₁, Finset.mem_filter, Finset.mem_univ, true_and] at this
        cases h1 : s₁ i <;> simp_all
      let s₁' : K → Bool := fun x => if x = i then true else s₁ x
      have hstep1 : SwapStep J ℱ (s₁, false) (s₁', true) :=
        singleSwap_step J ℱ hsingle s₁ false i hi1
      have hfilt : Finset.univ.filter (fun x : K => s₁' x ≠ s₂ x) ⊂
          Finset.univ.filter (fun x : K => s₁ x ≠ s₂ x) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => ?_, fun heqF => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          by_cases hxi : x = i
          · subst hxi; simp [s₁', hi2] at hx
          · simpa [s₁', hxi] using hx
        · have hiIn : i ∈ Finset.univ.filter (fun x : K => s₁ x ≠ s₂ x) := by simp [hi1, hi2]
          rw [← heqF] at hiIn; simp [s₁', hi2] at hiIn
      have hlt : (Finset.univ.filter (fun x : K => s₁' x ≠ s₂ x)).card < d := by
        rw [← hd]; exact Finset.card_lt_card hfilt
      have hinv' : invNat (s₁', true) = invNat (s₂, true) := by
        have hT' : Finset.univ.filter (fun x : K => s₁' x = true) = insert i T₁ := by
          ext x; simp only [T₁, s₁', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hxi : x = i <;> simp [hxi]
        have hiNotT1 : i ∉ T₁ := (Finset.mem_sdiff.mp hi).2
        simp only [invNat, hT', Finset.card_insert_of_notMem hiNotT1, ↓reduceIte, add_zero]
        exact hce
      exact Relation.ReflTransGen.head hstep1 (ih _ hlt (s₁', true) (s₂, true) rfl hinv')
    · -- `w₁ = true, w₂ = false`: `T₁.card = T₂.card + 1`
      have hce : T₁.card = T₂.card + 1 := by simpa using hcard_inv
      have h1not2 : (T₁ \ T₂).Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        have := Finset.card_le_card hemp; omega
      obtain ⟨i, hi⟩ := h1not2
      have hi1 : s₁ i = true := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
      have hi2 : s₂ i = false := by
        have := (Finset.mem_sdiff.mp hi).2
        simp only [T₂, Finset.mem_filter, Finset.mem_univ, true_and] at this
        cases h2 : s₂ i <;> simp_all
      let s₁' : K → Bool := fun x => if x = i then false else s₁ x
      have hstep1 : SwapStep J ℱ (s₁, true) (s₁', false) :=
        singleSwap_step J ℱ hsingle s₁ true i hi1
      have hfilt : Finset.univ.filter (fun x : K => s₁' x ≠ s₂ x) ⊂
          Finset.univ.filter (fun x : K => s₁ x ≠ s₂ x) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => ?_, fun heqF => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          by_cases hxi : x = i
          · subst hxi; simp [s₁', hi2] at hx
          · simpa [s₁', hxi] using hx
        · have hiIn : i ∈ Finset.univ.filter (fun x : K => s₁ x ≠ s₂ x) := by simp [hi1, hi2]
          rw [← heqF] at hiIn; simp [s₁', hi2] at hiIn
      have hlt : (Finset.univ.filter (fun x : K => s₁' x ≠ s₂ x)).card < d := by
        rw [← hd]; exact Finset.card_lt_card hfilt
      have hinv' : invNat (s₁', false) = invNat (s₂, false) := by
        have hT' : Finset.univ.filter (fun x : K => s₁' x = true) = T₁.erase i := by
          ext x; simp only [T₁, s₁', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hxi : x = i <;> simp [hxi]
        have hiInT1 : i ∈ T₁ := (Finset.mem_sdiff.mp hi).1
        have hce' : T₁.card - 1 = T₂.card := by omega
        simp only [invNat, hT', Finset.card_erase_of_mem hiInT1, hce']; rfl
      exact Relation.ReflTransGen.head hstep1 (ih _ hlt (s₁', false) (s₂, false) rfl hinv')
    · -- `w₁ = true, w₂ = true`: `T₁.card = T₂.card`
      have hce : T₁.card = T₂.card := by simpa using hcard_inv
      by_cases heq : s₁ = s₂
      · subst heq; exact Relation.ReflTransGen.refl
      · have hne : T₁ ≠ T₂ := by
          intro hT; apply heq; funext i
          have : i ∈ T₁ ↔ i ∈ T₂ := by rw [hT]
          simp only [T₁, T₂, Finset.mem_filter, Finset.mem_univ, true_and] at this
          cases h1 : s₁ i <;> cases h2 : s₂ i <;> simp_all
        have h1not2 : (T₁ \ T₂).Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
          exact hne (Finset.eq_of_subset_of_card_le hemp (le_of_eq hce.symm))
        have h2not1 : (T₂ \ T₁).Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
          exact hne (Finset.eq_of_subset_of_card_le hemp (le_of_eq hce)).symm
        obtain ⟨i, hi⟩ := h1not2
        obtain ⟨j, hj⟩ := h2not1
        have hi1 : s₁ i = true := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
        have hi2 : s₂ i = false := by
          have := (Finset.mem_sdiff.mp hi).2
          simp only [T₂, Finset.mem_filter, Finset.mem_univ, true_and] at this
          cases h2 : s₂ i <;> simp_all
        have hj2 : s₂ j = true := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
        have hj1 : s₁ j = false := by
          have := (Finset.mem_sdiff.mp hj).2
          simp only [T₁, Finset.mem_filter, Finset.mem_univ, true_and] at this
          cases h1 : s₁ j <;> simp_all
        have hij : j ≠ i := fun h => by rw [h, hi1] at hj1; exact Bool.false_ne_true hj1.symm
        let s₁' : K → Bool := fun x => if x = i then false else s₁ x
        let s₁'' : K → Bool := fun x => if x = j then true else s₁' x
        have hstep1 : SwapStep J ℱ (s₁, true) (s₁', false) :=
          singleSwap_step J ℱ hsingle s₁ true i hi1
        have hs1'j : s₁' j = false := by simp [s₁', hij, hj1]
        have hstep2 : SwapStep J ℱ (s₁', false) (s₁'', true) :=
          singleSwap_step J ℱ hsingle s₁' false j hs1'j
        have hfilt : Finset.univ.filter (fun x : K => s₁'' x ≠ s₂ x) ⊂
            Finset.univ.filter (fun x : K => s₁ x ≠ s₂ x) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx => ?_, fun heqF => ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            by_cases hxj : x = j
            · subst hxj; simp [s₁'', hj2] at hx
            · by_cases hxi : x = i
              · subst hxi; simp [s₁'', s₁', hij.symm, hi2] at hx
              · simpa [s₁'', s₁', hxj, hxi] using hx
          · have hiIn : i ∈ Finset.univ.filter (fun x : K => s₁ x ≠ s₂ x) := by
              simp [hi1, hi2]
            rw [← heqF] at hiIn
            simp [s₁'', s₁', hij.symm, hi2] at hiIn
        have hlt : (Finset.univ.filter (fun x : K => s₁'' x ≠ s₂ x)).card < d := by
          rw [← hd]; exact Finset.card_lt_card hfilt
        have hinv'' : invNat (s₁'', true) = invNat (s₂, true) := by
          have hT'' : Finset.univ.filter (fun x : K => s₁'' x = true) = insert j (T₁.erase i) := by
            ext x; simp only [T₁, s₁'', s₁', Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_erase]
            by_cases hxj : x = j
            · subst hxj; simp
            · by_cases hxi : x = i
              · subst hxi; simp [hij.symm]
              · simp [hxj, hxi]
          have hiInT1 : i ∈ T₁ := (Finset.mem_sdiff.mp hi).1
          have hjNotEr : j ∉ T₁.erase i := fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_of_mem_erase h)
          have hpos : 1 ≤ T₁.card := Finset.card_pos.mpr ⟨i, hiInT1⟩
          have hcard'' : (Finset.univ.filter (fun x : K => s₁'' x = true)).card = T₁.card := by
            rw [hT'', Finset.card_insert_of_notMem hjNotEr, Finset.card_erase_of_mem hiInT1]; omega
          simp only [invNat, hcard'', hce]; rfl
        exact Relation.ReflTransGen.head hstep1
          (Relation.ReflTransGen.head hstep2 (ih _ hlt (s₁'', true) (s₂, true) rfl hinv''))

private lemma card_filter_lt_fin (n c : ℕ) (hc : c ≤ n) :
    (Finset.univ.filter (fun i : Fin n => decide (i.val < c) = true)).card = c := by
  have hbij : Finset.univ.filter (fun i : Fin n => decide (i.val < c) = true) =
      (Finset.range c).attach.image (fun x => ⟨x.val, lt_of_lt_of_le (Finset.mem_range.mp x.2) hc⟩) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · intro hi; exact ⟨i.val, Finset.mem_range.mpr hi, rfl⟩
    · rintro ⟨m, hm, hmi⟩; rw [← hmi]; exact Finset.mem_range.mp hm
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro x y h; ext; exact congrArg Fin.val h

private lemma card_filter_ge_fin (p : ℕ) :
    (JBarCop p).card = p + 1 := by
  have hcomp : JBarCop p = Finset.univ \ JCop p := by
    ext i; simp only [JBarCop, JCop, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
      true_and, not_lt]
  have hJcard : (JCop p).card = p := by
    simpa [JCop] using card_filter_lt_fin (2 * p + 1) p (by omega)
  rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hJcard]
  omega

/-- **Infinite Coprime-Block Swap Path (`coprimeSwapPath`):**
For EVERY `p ≥ 2`, on `2p + 1` branches with `J = {0, …, p - 1}`, `J̄ = {p, …, 2p}`, and
`ℱ = { singletons, J, J̄ }`, there is a constructive `SwapStep` path from `(· ∈ J, false)`
to `(· ∈ J, true)`! -/
theorem coprimeSwapPath (p : ℕ) (hp : 2 ≤ p) :
    Relation.ReflTransGen (SwapStep (JCop p) (FCop p))
      (fun i => decide (i ∈ JCop p), false) (fun i => decide (i ∈ JCop p), true) := by
  have hsingle : ∀ i : Fin (2 * p + 1), ({i} : Finset (Fin (2 * p + 1))) ∈ FCop p := fun i =>
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have hJmem : JCop p ∈ FCop p := Finset.mem_union_right _ (by simp)
  have hJbarmem : JBarCop p ∈ FCop p := Finset.mem_union_right _ (by simp)
  have hdisj : Disjoint (JBarCop p) (JCop p) := Finset.disjoint_left.mpr fun i h1 h2 => by
    simp only [JBarCop, JCop, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  -- Macro-step DOWN: any state with `invNat = c` (`p + 1 ≤ c ≤ 2 * p`) reaches a state with `invNat = c - (p - 1)`.
  have hdown : ∀ (c : ℕ), p + 1 ≤ c → c ≤ 2 * p →
      ∀ st, invNat st = c →
      ∃ st', invNat st' = c - (p - 1) ∧ Relation.ReflTransGen (SwapStep (JCop p) (FCop p)) st st' := by
    intro c hc1 hc2 st hst
    let s0 : Fin (2 * p + 1) → Bool := fun i => decide (i.val < c)
    have hinv0 : invNat (s0, true) = c := by
      simp only [invNat, s0, ↓reduceIte, add_zero]
      exact card_filter_lt_fin (2 * p + 1) c (by omega)
    have hp1 : Relation.ReflTransGen (SwapStep (JCop p) (FCop p)) st (s0, true) :=
      singleSwap_reach (JCop p) (FCop p) hsingle st (s0, true) (hst.trans hinv0.symm)
    let s1 : Fin (2 * p + 1) → Bool := fun i => if i ∈ JCop p then false else s0 i
    have hstepJ : SwapStep (JCop p) (FCop p) (s0, true) (s1, false) := by
      refine ⟨JCop p, hJmem, Or.inl le_rfl, ?_, rfl, rfl⟩
      intro i hi
      simp only [JCop, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [s0, decide_eq_true_eq]; omega
    have hinv1 : invNat (s1, false) = c - (p - 1) := by
      have hsub : JCop p ⊆ Finset.univ.filter (fun i : Fin (2 * p + 1) => s0 i = true) := by
        intro i hi
        simp only [JCop, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simp only [s0, decide_eq_true_eq]; omega
      have hfilt : Finset.univ.filter (fun i : Fin (2 * p + 1) => s1 i = true) =
          (Finset.univ.filter (fun i : Fin (2 * p + 1) => s0 i = true)) \ JCop p := by
        ext i; simp only [s1, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        by_cases hi : i ∈ JCop p <;> simp [hi]
      have hJcard : (JCop p).card = p := by
        simpa [JCop] using card_filter_lt_fin (2 * p + 1) p (by omega)
      have hs0card : (Finset.univ.filter (fun i : Fin (2 * p + 1) => s0 i = true)).card = c :=
        card_filter_lt_fin (2 * p + 1) c (by omega)
      simp only [invNat, hfilt, Finset.card_sdiff_of_subset hsub, hs0card, hJcard, Bool.false_eq_true, ↓reduceIte]
      omega
    exact ⟨(s1, false), hinv1, hp1.tail hstepJ⟩
  -- Macro-step UP: any state with `invNat = c` (`1 ≤ c ≤ p`) reaches a state with `invNat = c + p`.
  have hup : ∀ (c : ℕ), 1 ≤ c → c ≤ p →
      ∀ st, invNat st = c →
      ∃ st', invNat st' = c + p ∧ Relation.ReflTransGen (SwapStep (JCop p) (FCop p)) st st' := by
    intro c hc1 hc2 st hst
    let s0 : Fin (2 * p + 1) → Bool := fun i => decide (i.val < c - 1)
    have hinv0 : invNat (s0, false) = c := by
      simp only [invNat, s0, Bool.false_eq_true, ↓reduceIte]
      rw [card_filter_lt_fin (2 * p + 1) (c - 1) (by omega)]; omega
    have hp1 : Relation.ReflTransGen (SwapStep (JCop p) (FCop p)) st (s0, false) :=
      singleSwap_reach (JCop p) (FCop p) hsingle st (s0, false) (hst.trans hinv0.symm)
    let s1 : Fin (2 * p + 1) → Bool := fun i => if i ∈ JBarCop p then true else s0 i
    have hstepJb : SwapStep (JCop p) (FCop p) (s0, false) (s1, true) := by
      refine ⟨JBarCop p, hJbarmem, Or.inr hdisj, ?_, rfl, rfl⟩
      intro i hi
      simp only [JBarCop, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [s0, decide_eq_false_iff_not, not_lt]; omega
    have hinv1 : invNat (s1, true) = c + p := by
      have hfilt : Finset.univ.filter (fun i : Fin (2 * p + 1) => s1 i = true) =
          JBarCop p ∪ Finset.univ.filter (fun i : Fin (2 * p + 1) => s0 i = true) := by
        ext i; simp only [s1, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
        by_cases hi : i ∈ JBarCop p <;> simp [hi]
      have hd' : Disjoint (JBarCop p) (Finset.univ.filter (fun i : Fin (2 * p + 1) => s0 i = true)) :=
        Finset.disjoint_left.mpr fun i h1 h2 => by
          simp only [JBarCop, s0, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at h1 h2
          omega
      have hs0card : (Finset.univ.filter (fun i : Fin (2 * p + 1) => s0 i = true)).card = c - 1 :=
        card_filter_lt_fin (2 * p + 1) (c - 1) (by omega)
      simp only [invNat, hfilt, Finset.card_union_of_disjoint hd', card_filter_ge_fin p, hs0card, ↓reduceIte, add_zero]
      omega
    exact ⟨(s1, true), hinv1, hp1.tail hstepJb⟩
  -- Chain: `invNat = p + 1` → `2` → `3` → … → `p`!
  let stStart : (Fin (2 * p + 1) → Bool) × Bool := (fun i => decide (i ∈ JCop p), false)
  let stGoal : (Fin (2 * p + 1) → Bool) × Bool := (fun i => decide (i ∈ JCop p), true)
  have hinvStart : invNat stStart = p + 1 := by
    have hJcard : (JCop p).card = p := by
      simpa [JCop] using card_filter_lt_fin (2 * p + 1) p (by omega)
    simp [invNat, stStart, hJcard]
  have hinvGoal : invNat stGoal = p := by
    have hJcard : (JCop p).card = p := by
      simpa [JCop] using card_filter_lt_fin (2 * p + 1) p (by omega)
    simp [invNat, stGoal, hJcard]
  obtain ⟨st2, hst2_inv, hpath2⟩ := hdown (p + 1) le_rfl (by omega) stStart hinvStart
  have hst2_eq : invNat st2 = 2 := by rw [hst2_inv]; omega
  -- Induction on `r ≤ p - 2` reaching `invNat = 2 + r`!
  have hind : ∀ r : ℕ, r ≤ p - 2 →
      ∃ st, invNat st = 2 + r ∧ Relation.ReflTransGen (SwapStep (JCop p) (FCop p)) stStart st := by
    intro r
    induction r with
    | zero => intro _; exact ⟨st2, hst2_eq, hpath2⟩
    | succ r ihr =>
      intro hr
      obtain ⟨st, hinv_st, hp_st⟩ := ihr (by omega)
      obtain ⟨stU, hinv_U, hp_U⟩ := hup (2 + r) (by omega) (by omega) st hinv_st
      obtain ⟨stD, hinv_D, hp_D⟩ := hdown (2 + r + p) (by omega) (by omega) stU hinv_U
      refine ⟨stD, ?_, hp_st.trans (hp_U.trans hp_D)⟩
      rw [hinv_D]; omega
  obtain ⟨stEnd, hinvEnd, hpathEnd⟩ := hind (p - 2) le_rfl
  have hinvEnd_p : invNat stEnd = p := by rw [hinvEnd]; omega
  exact hpathEnd.trans
    (singleSwap_reach (JCop p) (FCop p) hsingle stEnd stGoal (hinvEnd_p.trans hinvGoal.symm))

/-- **Infinite Coprime-Block Multilinear Trace Theorem (`coprime_diamond_trace_eq`):**
For EVERY integer `p ≥ 2`, the `(2p + 4)`-premise coprime-block tensor system identifies the full
`(2p + 1)`-branch contraction over ALL finite domains with zero positivity and zero rank assumptions! -/
theorem coprime_diamond_trace_eq (p : ℕ) (hp : 2 ≤ p)
    {I_A : Type} [Fintype I_A] [DecidableEq I_A]
    {I : Fin (2 * p + 1) → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (p1 p2 : I_A → ℝ)
    (B1 B2 : ∀ i : Fin (2 * p + 1), I_A → I i → ℝ)
    (W1 W2 : (∀ i : Fin (2 * p + 1), I i) → ℝ)
    (hK : ∀ b : (∀ i : Fin (2 * p + 1), I i),
      ∑ a : I_A, p1 a * (∏ i, B1 i a (b i)) = ∑ a : I_A, p2 a * (∏ i, B2 i a (b i)))
    (hX : ∀ S ∈ FCop p, ∀ (a : I_A) (bR : ∀ i : (Finset.univ \ S : Finset (Fin (2 * p + 1))), I i),
      ∑ bS : (∀ i : S, I i), (∏ i : S, B1 i.val a (bS i)) * W1 (mergeSub S bS bR) =
      ∑ bS : (∀ i : S, I i), (∏ i : S, B2 i.val a (bS i)) * W2 (mergeSub S bS bR)) :
    ∑ a : I_A, ∑ b : (∀ i : Fin (2 * p + 1), I i), p1 a * (∏ i, B1 i a (b i)) * W1 b =
    ∑ a : I_A, ∑ b : (∀ i : Fin (2 * p + 1), I i), p2 a * (∏ i, B2 i a (b i)) * W2 b :=
  tensorSwapProj_eq (JCop p) (FCop p) p1 p2 B1 B2 W1 W2 hK hX (coprimeSwapPath p hp)

end TensorAlgebra

/-! ### Part 2: Semi-Markovian ADMG Block Lifting (`admgSwapProj_PGIdentifiable`) -/

section ADMGLifting

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

private def splitSub' {D : ObsDomain V} (A : Finset V) :
    ObsAssign D ≃ ((∀ v : A, D.Dom v.val) × (∀ v : (Finset.univ \ A : Finset V), D.Dom v.val)) where
  toFun o := (fun v => o v.val, fun v => o v.val)
  invFun p w :=
    if hw : w ∈ A then p.1 ⟨w, hw⟩
    else p.2 ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩⟩
  left_inv o := by funext w; by_cases hw : w ∈ A <;> simp [hw]
  right_inv := fun ⟨p1, p2⟩ => by
    ext v
    · simp [v.2]
    · have hv : v.val ∉ A := (Finset.mem_sdiff.mp v.2).2; simp [hv]

private def patchOn' {D : ObsDomain V} (A : Finset V) (x : ∀ v : A, D.Dom v.val)
    (o : ObsAssign D) : ObsAssign D :=
  fun w => if hw : w ∈ A then x ⟨w, hw⟩ else o w

private lemma patchOn'_notMem {D : ObsDomain V} {A : Finset V} (x : ∀ v : A, D.Dom v.val)
    (o : ObsAssign D) {w : V} (hw : w ∉ A) : patchOn' A x o w = o w := by
  simp [patchOn', hw]

private def splitDisjUnion' {D : ObsDomain V} {A B : Finset V} (hAB : Disjoint A B) :
    (∀ v : (A ∪ B : Finset V), D.Dom v.val) ≃
      ((∀ v : A, D.Dom v.val) × (∀ v : B, D.Dom v.val)) where
  toFun f := (fun v => f ⟨v.val, Finset.mem_union_left B v.2⟩,
              fun v => f ⟨v.val, Finset.mem_union_right A v.2⟩)
  invFun p v :=
    if hv : v.val ∈ A then p.1 ⟨v.val, hv⟩
    else p.2 ⟨v.val, (Finset.mem_union.mp v.2).resolve_left hv⟩
  left_inv f := by funext ⟨w, hw⟩; by_cases hA : w ∈ A <;> simp [hA]
  right_inv := fun ⟨p1, p2⟩ => by
    ext v
    · simp [v.2]
    · have hv : v.val ∉ A := Finset.disjoint_right.mp hAB v.2; simp [hv]

private lemma patchOn'_union {D : ObsDomain V} {A B : Finset V} (hAB : Disjoint A B)
    (xA : ∀ v : A, D.Dom v.val) (xB : ∀ v : B, D.Dom v.val) (o : ObsAssign D) :
    patchOn' (A ∪ B) ((splitDisjUnion' hAB).symm (xA, xB)) o =
      patchOn' A xA (patchOn' B xB o) := by
  funext w
  by_cases hwA : w ∈ A
  · have hwU : w ∈ A ∪ B := Finset.mem_union_left B hwA
    simp [patchOn', splitDisjUnion', hwA, hwU]
  · by_cases hwB : w ∈ B
    · have hwU : w ∈ A ∪ B := Finset.mem_union_right A hwB
      simp [patchOn', splitDisjUnion', hwA, hwB, hwU]
    · have hwU : w ∉ A ∪ B := by simp [hwA, hwB]
      simp [patchOn', hwA, hwB, hwU]

private def equivSubEq' (D : ObsDomain V) {A B : Finset V} (hAB : A = B) :
    (∀ v : A, D.Dom v.val) ≃ (∀ v : B, D.Dom v.val) where
  toFun f v := f ⟨v.val, hAB.symm ▸ v.2⟩
  invFun g v := g ⟨v.val, hAB ▸ v.2⟩
  left_inv _ := funext fun ⟨_, _⟩ => rfl
  right_inv _ := funext fun ⟨_, _⟩ => rfl

private lemma patchOn'_equivSubEq {D : ObsDomain V} {A B : Finset V} (hAB : A = B)
    (x : ∀ v : B, D.Dom v.val) (o : ObsAssign D) :
    patchOn' A ((equivSubEq' D hAB).symm x) o = patchOn' B x o := by
  subst hAB; funext w; by_cases hw : w ∈ A <;> simp [patchOn', equivSubEq', hw]

private lemma QXY_sum_patch' {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel G D) (X Y : Finset V) (obs : ObsAssign D) :
    M.QXY X Y obs =
      ∑ x : ∀ v : (Finset.univ \ (X ∪ Y) : Finset V), D.Dom v.val,
        M.Q (Finset.univ \ Y) (patchOn' (Finset.univ \ (X ∪ Y)) x obs) := by
  set Uset := X ∪ Y
  set Comp := Finset.univ \ Uset
  unfold CausalModel.QXY
  rw [Finset.sum_filter, ← Equiv.sum_comp (splitSub' Comp).symm, Fintype.sum_prod_type_right]
  have hcomp_iff : ∀ w, w ∉ Comp ↔ w ∈ Uset := fun w => by simp [Comp]
  let oOut0 : ∀ v : (Finset.univ \ Comp : Finset V), D.Dom v.val := fun v => obs v.val
  rw [Finset.sum_eq_single oOut0]
  · apply Finset.sum_congr rfl; intro x _
    have heq : (splitSub' Comp).symm (x, oOut0) = patchOn' Comp x obs := by
      funext w; by_cases hw : w ∈ Comp <;> simp [splitSub', patchOn', oOut0, hw]
    have hag : AgreeOn Uset (patchOn' Comp x obs) obs := fun w hw =>
      patchOn'_notMem x obs ((hcomp_iff w).mpr hw)
    rw [heq, ite_eq_left_iff.mpr (fun h => absurd hag h)]
  · intro oOut _ hne
    apply Finset.sum_eq_zero; intro x _
    have hnot : ¬ AgreeOn Uset ((splitSub' Comp).symm (x, oOut)) obs := by
      intro hag; apply hne; funext ⟨w, hw⟩
      have hwNotC : w ∉ Comp := (Finset.mem_sdiff.mp hw).2
      have hwU : w ∈ Uset := (hcomp_iff w).mp hwNotC
      simpa [splitSub', oOut0, hwNotC] using hag w hwU
    exact ite_eq_right_iff.mpr (fun h => absurd h hnot)
  · intro h; exact absurd (Finset.mem_univ oOut0) h

private lemma noCrossLatent_biUnion_left {G : SemiMarkovianGraph V U} {K : Type} [DecidableEq K]
    (S : Finset K) (B : K → Finset V) (C : Finset V)
    (h : ∀ i ∈ S, NoCrossLatent G (B i) C) :
    NoCrossLatent G (S.biUnion B) C := by
  rintro u ⟨⟨a, ha, hua⟩, hc⟩
  rcases Finset.mem_biUnion.mp ha with ⟨i, hi, hai⟩
  exact h i hi u ⟨⟨a, hai, hua⟩, hc⟩

private lemma Q_biUnion_of_pairwise {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {K : Type} [DecidableEq K] (M : CausalModel G D) (S : Finset K) (B : K → Finset V)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (B i) (B j))
    (hlat : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → NoCrossLatent G (B i) (B j))
    (o : ObsAssign D) :
    M.Q (S.biUnion B) o = ∏ i ∈ S, M.Q (B i) o := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.biUnion_empty, Finset.prod_empty, CausalModel.Q, Finset.prod_empty, one_mul]
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun u _ => M.pU_sum_one u
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert ha]
    have hd_as : Disjoint (B a) (s.biUnion B) :=
      Finset.disjoint_left.mpr fun v hvA hvS => by
        rcases Finset.mem_biUnion.mp hvS with ⟨j, hj, hvj⟩
        exact Finset.disjoint_left.mp
          (hdisj a (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) (fun h => ha (h ▸ hj)))
          hvA hvj
    have hlat_as : NoCrossLatent G (B a) (s.biUnion B) :=
      (noCrossLatent_biUnion_left s B (B a) fun j hj =>
        (hlat a (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
          (fun h => ha (h ▸ hj))).symm).symm
    rw [M.Q_union_of_no_cross_confounder hd_as hlat_as o, ih]
    · intro i hi j hj hne
      exact hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne
    · intro i hi j hj hne
      exact hlat i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne

/-- Equivalence splitting an assignment on a pairwise-disjoint `S.biUnion B` into per-block assignments. -/
private noncomputable def splitBiUnion {D : ObsDomain V} {K : Type} [DecidableEq K]
    (S : Finset K) (B : K → Finset V)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (B i) (B j)) :
    (∀ v : (S.biUnion B : Finset V), D.Dom v.val) ≃ (∀ i : S, ∀ v : B i.val, D.Dom v.val) where
  toFun f i v := f ⟨v.val, Finset.mem_biUnion.mpr ⟨i.val, i.2, v.2⟩⟩
  invFun g v :=
    let h := Finset.mem_biUnion.mp v.2
    g ⟨Classical.choose h, (Classical.choose_spec h).1⟩ ⟨v.val, (Classical.choose_spec h).2⟩
  left_inv f := by
    funext ⟨w, hw⟩; simp
  right_inv g := by
    funext ⟨i, hi⟩ ⟨w, hw⟩
    dsimp only
    have h : ∃ j ∈ S, w ∈ B j := ⟨i, hi, hw⟩
    set j := Classical.choose h
    have hjS : j ∈ S := (Classical.choose_spec h).1
    have hwj : w ∈ B j := (Classical.choose_spec h).2
    have hji : j = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj j hjS i hi hne) hwj hw
    subst hji; rfl

/-- Patch an assignment simultaneously on all blocks `B i` (`i ∈ S`). -/
private noncomputable def patchBiUnion {D : ObsDomain V} {K : Type} [DecidableEq K]
    (S : Finset K) (B : K → Finset V)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (B i) (B j))
    (x : ∀ i : S, ∀ v : B i.val, D.Dom v.val) (o : ObsAssign D) : ObsAssign D :=
  patchOn' (S.biUnion B) ((splitBiUnion S B hdisj).symm x) o

private lemma patchBiUnion_mem {D : ObsDomain V} {K : Type} [DecidableEq K]
    {S : Finset K} {B : K → Finset V}
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (B i) (B j))
    (x : ∀ i : S, ∀ v : B i.val, D.Dom v.val) (o : ObsAssign D)
    {i : K} (hi : i ∈ S) {w : V} (hw : w ∈ B i) :
    patchBiUnion S B hdisj x o w = x ⟨i, hi⟩ ⟨w, hw⟩ := by
  have hwU : w ∈ S.biUnion B := Finset.mem_biUnion.mpr ⟨i, hi, hw⟩
  simp only [patchBiUnion, patchOn', hwU, ↓reduceDIte, splitBiUnion, Equiv.coe_fn_symm_mk]
  have h : ∃ j ∈ S, w ∈ B j := ⟨i, hi, hw⟩
  set j := Classical.choose h
  have hjS : j ∈ S := (Classical.choose_spec h).1
  have hwj : w ∈ B j := (Classical.choose_spec h).2
  have hji : j = i := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj j hjS i hi hne) hwj hw
  subst hji; rfl

private lemma patchBiUnion_notMem {D : ObsDomain V} {K : Type} [DecidableEq K]
    {S : Finset K} {B : K → Finset V}
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (B i) (B j))
    (x : ∀ i : S, ∀ v : B i.val, D.Dom v.val) (o : ObsAssign D)
    {w : V} (hw : w ∉ S.biUnion B) :
    patchBiUnion S B hdisj x o w = o w := by
  simp [patchBiUnion, patchOn', hw]

/-- **General Semi-Markovian ADMG Block Swap-and-Projection Rule (`admgSwapProj_PGIdentifiable`):**
Works on ANY finite semi-Markovian ADMG `G : SemiMarkovianGraph V U` with anchor block `A`,
`K`-indexed pairwise-disjoint branch blocks `B i`, and sink block `W := P_T \ (A ∪ ⋃_i B i)`.
Arbitrary internal directed & bidirected edges inside `A`, inside every `B i`, and inside `W`
are unrestricted! -/
theorem admgSwapProj_PGIdentifiable
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {K : Type} [Fintype K] [DecidableEq K]
    {X_T P_T A : Finset V} {B : K → Finset V}
    (J : Finset K) (ℱ : Finset (Finset K))
    (hX_sub : X_T ⊆ P_T \ (A ∪ Finset.univ.biUnion B))
    (hA_sub : A ⊆ P_T)
    (hB_sub : ∀ i : K, B i ⊆ P_T)
    (hAB_disj : ∀ i : K, Disjoint A (B i))
    (hBB_disj : ∀ i j : K, i ≠ j → Disjoint (B i) (B j))
    (hlatAB : ∀ i : K, NoCrossLatent G A (B i))
    (hlatAW : NoCrossLatent G A (P_T \ (A ∪ Finset.univ.biUnion B)))
    (hlatBB : ∀ i j : K, i ≠ j → NoCrossLatent G (B i) (B j))
    (hlatBW : ∀ i : K, NoCrossLatent G (B i) (P_T \ (A ∪ Finset.univ.biUnion B)))
    (hno_BA : ∀ i : K, ∀ u ∈ B i, ∀ a ∈ A, ¬ G.dir u a)
    (hno_WA : ∀ w ∈ P_T \ (A ∪ Finset.univ.biUnion B), ∀ a ∈ A, ¬ G.dir w a)
    (hno_AW : ∀ a ∈ A, ∀ w ∈ P_T \ (A ∪ Finset.univ.biUnion B), ¬ G.dir a w)
    (hno_BB : ∀ i j : K, i ≠ j → ∀ u ∈ B i, ∀ v ∈ B j, ¬ G.dir u v)
    (hno_WB : ∀ i : K, ∀ w ∈ P_T \ (A ∪ Finset.univ.biUnion B), ∀ u ∈ B i, ¬ G.dir w u)
    (hK_id : PGIdentifiable G 𝒟 (Finset.univ.biUnion B) (Finset.univ \ (A ∪ Finset.univ.biUnion B)))
    (hX_id : ∀ S ∈ ℱ, PGIdentifiable G 𝒟 X_T
      (Finset.univ \ (S.biUnion B ∪ (P_T \ (A ∪ Finset.univ.biUnion B)))))
    (hpath : Relation.ReflTransGen (SwapStep J ℱ)
      (fun i => decide (i ∈ J), false) (fun i => decide (i ∈ J), true)) :
    PGIdentifiable G 𝒟 X_T (Finset.univ \ P_T) := by
  set Ball : Finset V := Finset.univ.biUnion B
  set W : Finset V := P_T \ (A ∪ Ball)
  have hBall_sub : Ball ⊆ P_T := Finset.biUnion_subset.mpr fun i _ => hB_sub i
  have hW_sub : W ⊆ P_T := Finset.sdiff_subset
  have hA_disj_Ball : Disjoint A Ball :=
    Finset.disjoint_left.mpr fun v hvA hvB => by
      rcases Finset.mem_biUnion.mp hvB with ⟨i, _, hvi⟩
      exact Finset.disjoint_left.mp (hAB_disj i) hvA hvi
  have hW_disj_A : Disjoint W A :=
    Finset.disjoint_left.mpr fun v hv hA => (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ hA)
  have hW_disj_Ball : Disjoint W Ball :=
    Finset.disjoint_left.mpr fun v hv hB => (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ hB)
  have hW_disj_B : ∀ i : K, Disjoint W (B i) := fun i =>
    hW_disj_Ball.mono le_rfl (Finset.subset_biUnion_of_mem B (Finset.mem_univ i))
  have hPT_eq : A ∪ Ball ∪ W = P_T := by
    ext v; simp only [W, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ((hA | hB) | ⟨hP, _⟩)
      · exact hA_sub hA
      · exact hBall_sub hB
      · exact hP
    · intro hP; by_cases hA : v ∈ A
      · exact Or.inl (Or.inl hA)
      · by_cases hB : v ∈ Ball
        · exact Or.inl (Or.inr hB)
        · exact Or.inr ⟨hP, by simp [hA, hB]⟩
  have hBB_disj' : ∀ i ∈ (Finset.univ : Finset K), ∀ j ∈ (Finset.univ : Finset K),
      i ≠ j → Disjoint (B i) (B j) := fun i _ j _ h => hBB_disj i j h
  have hBB_lat' : ∀ i ∈ (Finset.univ : Finset K), ∀ j ∈ (Finset.univ : Finset K),
      i ≠ j → NoCrossLatent G (B i) (B j) := fun i _ j _ h => hlatBB i j h
  intro D M₁ M₂ hpos₁ hpos₂ heq obs
  -- Locality of `M.Q A`, `M.Q (B i)`, and `M.Q W` via `Q_dep`!
  have hA_dep : ∀ (M' : CausalModel G D) (o₁ o₂ : ObsAssign D),
      AgreeOn (A ∪ (Finset.univ \ P_T)) o₁ o₂ → M'.Q A o₁ = M'.Q A o₂ := by
    intro M' o₁ o₂ hag
    apply Q_dep M' A o₁ o₂
    intro p hp; apply hag p
    rcases Finset.mem_union.mp hp with hpA | hpa
    · exact Finset.mem_union_left _ hpA
    · obtain ⟨_, a, haA, hpa⟩ := Finset.mem_filter.mp hpa
      by_cases hpP : p ∈ P_T
      · rw [← hPT_eq] at hpP
        rcases Finset.mem_union.mp hpP with hpAB | hpW
        · rcases Finset.mem_union.mp hpAB with hpA | hpBall
          · exact Finset.mem_union_left _ hpA
          · rcases Finset.mem_biUnion.mp hpBall with ⟨i, _, hpi⟩
            exact absurd hpa (hno_BA i p hpi a haA)
        · exact absurd hpa (hno_WA p hpW a haA)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpP⟩)
  have hB_dep : ∀ (M' : CausalModel G D) (i : K) (o₁ o₂ : ObsAssign D),
      AgreeOn (A ∪ B i ∪ (Finset.univ \ P_T)) o₁ o₂ → M'.Q (B i) o₁ = M'.Q (B i) o₂ := by
    intro M' i o₁ o₂ hag
    apply Q_dep M' (B i) o₁ o₂
    intro p hp; apply hag p
    rcases Finset.mem_union.mp hp with hpBi | hpa
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hpBi)
    · obtain ⟨_, u, huBi, hpu⟩ := Finset.mem_filter.mp hpa
      by_cases hpP : p ∈ P_T
      · rw [← hPT_eq] at hpP
        rcases Finset.mem_union.mp hpP with hpAB | hpW
        · rcases Finset.mem_union.mp hpAB with hpA | hpBall
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hpA)
          · rcases Finset.mem_biUnion.mp hpBall with ⟨j, _, hpj⟩
            by_cases hji : j = i
            · subst hji; exact Finset.mem_union_left _ (Finset.mem_union_right _ hpj)
            · exact absurd hpu (hno_BB j i hji p hpj u huBi)
        · exact absurd hpu (hno_WB i p hpW u huBi)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpP⟩)
  have hW_dep : ∀ (M' : CausalModel G D) (o₁ o₂ : ObsAssign D),
      AgreeOn (Ball ∪ W ∪ (Finset.univ \ P_T)) o₁ o₂ → M'.Q W o₁ = M'.Q W o₂ := by
    intro M' o₁ o₂ hag
    apply Q_dep M' W o₁ o₂
    intro p hp; apply hag p
    rcases Finset.mem_union.mp hp with hpW | hpa
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hpW)
    · obtain ⟨_, w, hwW, hpw⟩ := Finset.mem_filter.mp hpa
      by_cases hpP : p ∈ P_T
      · rw [← hPT_eq] at hpP
        rcases Finset.mem_union.mp hpP with hpAB | hpW
        · rcases Finset.mem_union.mp hpAB with hpA | hpBall
          · exact absurd hpw (hno_AW p hpA w hwW)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hpBall)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hpW)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpP⟩)
  -- Block c-factor factorizations!
  have hQ_AB : ∀ (M' : CausalModel G D) o,
      M'.Q (A ∪ Ball) o = M'.Q A o * ∏ i : K, M'.Q (B i) o := by
    intro M' o
    have hlatABall : NoCrossLatent G A Ball :=
      (noCrossLatent_biUnion_left Finset.univ B A fun i _ => (hlatAB i).symm).symm
    rw [M'.Q_union_of_no_cross_confounder hA_disj_Ball hlatABall o,
      Q_biUnion_of_pairwise M' Finset.univ B hBB_disj' hBB_lat' o]
  have hQ_PT : ∀ (M' : CausalModel G D) o,
      M'.Q P_T o = M'.Q A o * (∏ i : K, M'.Q (B i) o) * M'.Q W o := by
    intro M' o
    have hlatABW : NoCrossLatent G (A ∪ Ball) W := by
      rintro u ⟨⟨a, ha, hua⟩, hw⟩
      rcases Finset.mem_union.mp ha with hA | hBall
      · exact hlatAW u ⟨⟨a, hA, hua⟩, hw⟩
      · rcases Finset.mem_biUnion.mp hBall with ⟨i, _, hi⟩
        exact hlatBW i u ⟨⟨a, hi, hua⟩, hw⟩
    rw [← hPT_eq, M'.Q_union_of_no_cross_confounder
      (Finset.disjoint_union_left.mpr ⟨hW_disj_A.symm, hW_disj_Ball.symm⟩) hlatABW o, hQ_AB]
  have hQ_SW : ∀ (M' : CausalModel G D) (S : Finset K) o,
      M'.Q (S.biUnion B ∪ W) o = (∏ i ∈ S, M'.Q (B i) o) * M'.Q W o := by
    intro M' S o
    have hdSW : Disjoint (S.biUnion B) W :=
      Finset.disjoint_left.mpr fun v hvS hvW => by
        rcases Finset.mem_biUnion.mp hvS with ⟨i, _, hvi⟩
        exact Finset.disjoint_left.mp (hW_disj_B i) hvW hvi
    have hlatSW : NoCrossLatent G (S.biUnion B) W :=
      noCrossLatent_biUnion_left S B W fun i _ => hlatBW i
    rw [M'.Q_union_of_no_cross_confounder hdSW hlatSW o,
      Q_biUnion_of_pairwise M' S B
        (fun i _ j _ h => hBB_disj i j h) (fun i _ j _ h => hlatBB i j h) o]
  -- Define tensor components for `tensorSwapProj_eq`!
  let I_A := ∀ v : A, D.Dom v.val
  let I : K → Type := fun i => ∀ v : B i, D.Dom v.val
  let patchB : (∀ i : K, I i) → ObsAssign D → ObsAssign D := fun b o =>
    patchBiUnion Finset.univ B hBB_disj' (fun i => b i.val) o
  let p_fn : CausalModel G D → I_A → ℝ := fun M' a =>
    M'.Q A (patchOn' A a obs)
  let B_fn : CausalModel G D → ∀ i : K, I_A → I i → ℝ := fun M' i a bi =>
    M'.Q (B i) (patchOn' (B i) bi (patchOn' A a obs))
  let W_fn : CausalModel G D → (∀ i : K, I i) → ℝ := fun M' b =>
    ∑ xw : (∀ v : (W \ X_T : Finset V), D.Dom v.val),
      M'.Q W (patchOn' (W \ X_T) xw (patchB b obs))
  -- Verify `hK` for `tensorSwapProj_eq`!
  have hK_sem : ∀ o,
      M₁.QXY Ball (Finset.univ \ (A ∪ Ball)) o = M₂.QXY Ball (Finset.univ \ (A ∪ Ball)) o :=
    hK_id D M₁ M₂ hpos₁ hpos₂ heq
  have hK_eq : ∀ b : (∀ i : K, I i),
      ∑ a : I_A, p_fn M₁ a * (∏ i : K, B_fn M₁ i a (b i)) =
      ∑ a : I_A, p_fn M₂ a * (∏ i : K, B_fn M₂ i a (b i)) := by
    intro b
    have hK_eval : ∀ (M' : CausalModel G D),
        M'.QXY Ball (Finset.univ \ (A ∪ Ball)) (patchB b obs) =
        ∑ a : I_A, p_fn M' a * (∏ i : K, B_fn M' i a (b i)) := by
      intro M'
      rw [QXY_sum_patch']
      have hset1 : Finset.univ \ (Ball ∪ (Finset.univ \ (A ∪ Ball))) = A := by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro h; by_contra hnotA
          apply h; by_cases hB : v ∈ Ball
          · exact Or.inl hB
          · exact Or.inr (by simp [hnotA, hB])
        · intro hA h; rcases h with hB | hnotAB
          · exact Finset.disjoint_left.mp hA_disj_Ball hA hB
          · exact hnotAB (Or.inl hA)
      have hset2 : Finset.univ \ (Finset.univ \ (A ∪ Ball)) = A ∪ Ball := by ext v; simp
      rw [hset2, ← Equiv.sum_comp (equivSubEq' D hset1).symm]
      apply Finset.sum_congr rfl; intro a _
      rw [patchOn'_equivSubEq hset1, hQ_AB]
      have hA_e : M'.Q A (patchOn' A a (patchB b obs)) = p_fn M' a := by
        apply hA_dep; intro v hv
        rcases Finset.mem_union.mp hv with hvA | hvOut
        · simp [patchOn', hvA]
        · have hvNotA : v ∉ A := fun h => (Finset.mem_sdiff.mp hvOut).2 (hA_sub h)
          have hvNotBall : v ∉ Ball := fun h => (Finset.mem_sdiff.mp hvOut).2 (hBall_sub h)
          simp [patchOn', hvNotA, patchB, patchBiUnion_notMem _ _ _ hvNotBall]
      have hB_e : ∀ i : K, M'.Q (B i) (patchOn' A a (patchB b obs)) = B_fn M' i a (b i) := by
        intro i; apply hB_dep; intro v hv
        rcases Finset.mem_union.mp hv with hvABi | hvOut
        · rcases Finset.mem_union.mp hvABi with hvA | hvBi
          · have hvNotBi : v ∉ B i := Finset.disjoint_left.mp (hAB_disj i) hvA
            simp [patchOn', hvA, hvNotBi]
          · have hvNotA : v ∉ A := Finset.disjoint_right.mp (hAB_disj i) hvBi
            rw [patchOn'_notMem _ _ hvNotA, patchOn', dif_pos hvBi]
            exact patchBiUnion_mem hBB_disj' (fun j => b j.val) obs (Finset.mem_univ i) hvBi
        · have hvNotA : v ∉ A := fun h => (Finset.mem_sdiff.mp hvOut).2 (hA_sub h)
          have hvNotBi : v ∉ B i := fun h => (Finset.mem_sdiff.mp hvOut).2 (hB_sub i h)
          have hvNotBall : v ∉ Ball := fun h => (Finset.mem_sdiff.mp hvOut).2 (hBall_sub h)
          simp [patchOn', hvNotA, hvNotBi, patchB, patchBiUnion_notMem _ _ _ hvNotBall]
      rw [hA_e]; congr 1; apply Finset.prod_congr rfl; intro i _; exact hB_e i
    rw [← hK_eval M₁, ← hK_eval M₂]
    exact hK_sem (patchB b obs)
  -- Verify `hX` for `tensorSwapProj_eq`!
  have hX_eq : ∀ S ∈ ℱ, ∀ (a : I_A) (bR : ∀ i : (Finset.univ \ S : Finset K), I i),
      ∑ bS : (∀ i : S, I i), (∏ i : S, B_fn M₁ i.val a (bS i)) * W_fn M₁ (mergeSub S bS bR) =
      ∑ bS : (∀ i : S, I i), (∏ i : S, B_fn M₂ i.val a (bS i)) * W_fn M₂ (mergeSub S bS bR) := by
    intro S hS a bR
    have hX_sem : ∀ o, M₁.QXY X_T (Finset.univ \ (S.biUnion B ∪ W)) o =
        M₂.QXY X_T (Finset.univ \ (S.biUnion B ∪ W)) o :=
      hX_id S hS D M₁ M₂ hpos₁ hpos₂ heq
    have hS_disj' : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (B i) (B j) := fun i _ j _ h => hBB_disj i j h
    have hR_disj' : ∀ i ∈ (Finset.univ \ S : Finset K), ∀ j ∈ (Finset.univ \ S : Finset K),
        i ≠ j → Disjoint (B i) (B j) := fun i _ j _ h => hBB_disj i j h
    let o0 : ObsAssign D :=
      patchOn' A a (patchBiUnion (Finset.univ \ S) B hR_disj' bR obs)
    have hX_eval : ∀ (M' : CausalModel G D),
        M'.QXY X_T (Finset.univ \ (S.biUnion B ∪ W)) o0 =
        ∑ bS : (∀ i : S, I i), (∏ i : S, B_fn M' i.val a (bS i)) * W_fn M' (mergeSub S bS bR) := by
      intro M'
      rw [QXY_sum_patch']
      have hset1 : Finset.univ \ (X_T ∪ (Finset.univ \ (S.biUnion B ∪ W))) = S.biUnion B ∪ (W \ X_T) := by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro h
          have hnotX : v ∉ X_T := fun hX => h (Or.inl hX)
          have hSW : v ∈ S.biUnion B ∨ v ∈ W := by
            by_contra hnot; exact h (Or.inr hnot)
          rcases hSW with hSB | hW
          · exact Or.inl hSB
          · exact Or.inr ⟨hW, hnotX⟩
        · rintro (hSB | ⟨hW, hnotX⟩) h
          · rcases h with hX | hnotSW
            · rcases Finset.mem_biUnion.mp hSB with ⟨i, _, hvi⟩
              exact Finset.disjoint_left.mp (hW_disj_B i) (hX_sub hX) hvi
            · exact hnotSW (Or.inl hSB)
          · rcases h with hX | hnotSW
            · exact hnotX hX
            · exact hnotSW (Or.inr hW)
      have hset2 : Finset.univ \ (Finset.univ \ (S.biUnion B ∪ W)) = S.biUnion B ∪ W := by ext v; simp
      have hd_SB_WX : Disjoint (S.biUnion B) (W \ X_T) :=
        Finset.disjoint_left.mpr fun v hvS hvW => by
          rcases Finset.mem_biUnion.mp hvS with ⟨i, _, hvi⟩
          exact Finset.disjoint_left.mp (hW_disj_B i) (Finset.mem_sdiff.mp hvW).1 hvi
      rw [hset2, ← Equiv.sum_comp (equivSubEq' D hset1).symm,
        ← Equiv.sum_comp (splitDisjUnion' hd_SB_WX).symm, Fintype.sum_prod_type,
        ← Equiv.sum_comp (splitBiUnion S B hS_disj').symm]
      apply Finset.sum_congr rfl; intro bS _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro xw _
      rw [patchOn'_equivSubEq hset1, patchOn'_union hd_SB_WX, hQ_SW, ← Finset.prod_coe_sort]
      have hB_e : ∀ i : S,
          M'.Q (B i.val) (patchBiUnion S B hS_disj' bS (patchOn' (W \ X_T) xw o0)) =
          B_fn M' i.val a (bS i) := by
        intro i; apply hB_dep; intro v hv
        rcases Finset.mem_union.mp hv with hvABi | hvOut
        · rcases Finset.mem_union.mp hvABi with hvA | hvBi
          · have hvNotSB : v ∉ S.biUnion B := fun h => by
              rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩
              exact Finset.disjoint_left.mp (hAB_disj j) hvA hj
            have hvNotW : v ∉ W \ X_T := fun h => Finset.disjoint_left.mp hW_disj_A (Finset.mem_sdiff.mp h).1 hvA
            have hvNotBi : v ∉ B i.val := Finset.disjoint_left.mp (hAB_disj i.val) hvA
            rw [patchBiUnion_notMem _ _ _ hvNotSB, patchOn'_notMem _ _ hvNotW]
            simp [o0, patchOn', hvA, hvNotBi]
          · rw [patchBiUnion_mem hS_disj' bS _ i.2 hvBi, patchOn', dif_pos hvBi]
        · have hvNotSB : v ∉ S.biUnion B := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩
            exact (Finset.mem_sdiff.mp hvOut).2 (hB_sub j hj)
          have hvNotW : v ∉ W \ X_T := fun h => (Finset.mem_sdiff.mp hvOut).2 (hW_sub (Finset.mem_sdiff.mp h).1)
          have hvNotA : v ∉ A := fun h => (Finset.mem_sdiff.mp hvOut).2 (hA_sub h)
          have hvNotRB : v ∉ (Finset.univ \ S).biUnion B := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩
            exact (Finset.mem_sdiff.mp hvOut).2 (hB_sub j hj)
          have hvNotBi : v ∉ B i.val := fun h => (Finset.mem_sdiff.mp hvOut).2 (hB_sub i.val h)
          rw [patchBiUnion_notMem _ _ _ hvNotSB, patchOn'_notMem _ _ hvNotW]
          simp [o0, patchOn', hvNotA, hvNotBi, patchBiUnion_notMem _ _ _ hvNotRB]
      have hW_e :
          M'.Q W (patchBiUnion S B hS_disj' bS (patchOn' (W \ X_T) xw o0)) =
          M'.Q W (patchOn' (W \ X_T) xw (patchB (mergeSub S bS bR) obs)) := by
        apply hW_dep; intro v hv
        rcases Finset.mem_union.mp hv with hvBW | hvOut
        · rcases Finset.mem_union.mp hvBW with hvBall | hvW
          · rcases Finset.mem_biUnion.mp hvBall with ⟨j, _, hvBj⟩
            have hvNotWX : v ∉ W \ X_T := fun h =>
              Finset.disjoint_left.mp (hW_disj_B j) (Finset.mem_sdiff.mp h).1 hvBj
            rw [patchOn'_notMem _ _ hvNotWX]
            dsimp only [patchB]
            rw [patchBiUnion_mem hBB_disj' (fun k => mergeSub S bS bR k.val) obs (Finset.mem_univ j) hvBj]
            by_cases hjS : j ∈ S
            · rw [patchBiUnion_mem hS_disj' bS _ hjS hvBj]
              simp [mergeSub, hjS]
            · have hvNotSB : v ∉ S.biUnion B := fun h => by
                rcases Finset.mem_biUnion.mp h with ⟨k, hkS, hvk⟩
                have hkj : k ≠ j := fun h => hjS (h ▸ hkS)
                exact Finset.disjoint_left.mp (hBB_disj k j hkj) hvk hvBj
              have hvNotA : v ∉ A := Finset.disjoint_right.mp (hAB_disj j) hvBj
              have hjR : j ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjS⟩
              rw [patchBiUnion_notMem _ _ _ hvNotSB, patchOn'_notMem _ _ hvNotWX]
              dsimp only [o0]
              rw [patchOn'_notMem _ _ hvNotA, patchBiUnion_mem hR_disj' bR obs hjR hvBj]
              simp [mergeSub, hjS]
          · have hvNotSB : v ∉ S.biUnion B := fun h => by
              rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩
              exact Finset.disjoint_left.mp (hW_disj_B j) hvW hj
            rw [patchBiUnion_notMem _ _ _ hvNotSB]
            by_cases hvX : v ∈ X_T
            · have hvNotWX : v ∉ W \ X_T := fun h => (Finset.mem_sdiff.mp h).2 hvX
              have hvNotA : v ∉ A := Finset.disjoint_left.mp hW_disj_A hvW
              have hvNotRB : v ∉ (Finset.univ \ S).biUnion B := fun h => by
                rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩
                exact Finset.disjoint_left.mp (hW_disj_B j) hvW hj
              have hvNotBall : v ∉ Ball := Finset.disjoint_left.mp hW_disj_Ball hvW
              rw [patchOn'_notMem _ _ hvNotWX, patchOn'_notMem _ _ hvNotWX]
              simp [o0, patchOn', hvNotA, patchBiUnion_notMem _ _ _ hvNotRB,
                patchB, patchBiUnion_notMem _ _ _ hvNotBall]
            · have hvWX : v ∈ W \ X_T := Finset.mem_sdiff.mpr ⟨hvW, hvX⟩
              simp [patchOn', hvWX]
        · have hvNotSB : v ∉ S.biUnion B := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩
            exact (Finset.mem_sdiff.mp hvOut).2 (hB_sub j hj)
          have hvNotWX : v ∉ W \ X_T := fun h => (Finset.mem_sdiff.mp hvOut).2 (hW_sub (Finset.mem_sdiff.mp h).1)
          have hvNotA : v ∉ A := fun h => (Finset.mem_sdiff.mp hvOut).2 (hA_sub h)
          have hvNotRB : v ∉ (Finset.univ \ S).biUnion B := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩
            exact (Finset.mem_sdiff.mp hvOut).2 (hB_sub j hj)
          have hvNotBall : v ∉ Ball := fun h => (Finset.mem_sdiff.mp hvOut).2 (hBall_sub h)
          rw [patchBiUnion_notMem _ _ _ hvNotSB, patchOn'_notMem _ _ hvNotWX,
            patchOn'_notMem _ _ hvNotWX]
          simp [o0, patchOn', hvNotA, patchBiUnion_notMem _ _ _ hvNotRB,
            patchB, patchBiUnion_notMem _ _ _ hvNotBall]
      change (∏ i : S, M'.Q (B i.val) (patchBiUnion S B hS_disj' bS (patchOn' (W \ X_T) xw o0))) *
        M'.Q W (patchBiUnion S B hS_disj' bS (patchOn' (W \ X_T) xw o0)) = _
      rw [hW_e]; congr 1; apply Finset.prod_congr rfl; intro i _; exact hB_e i
    rw [← hX_eval M₁, ← hX_eval M₂]
    exact hX_sem o0
  -- Evaluate the target `M.QXY X_T (univ \ P_T) obs` and apply `tensorSwapProj_eq`!
  have hT_eval : ∀ (M' : CausalModel G D),
      M'.QXY X_T (Finset.univ \ P_T) obs =
      ∑ a : I_A, ∑ b : (∀ i : K, I i),
        p_fn M' a * (∏ i : K, B_fn M' i a (b i)) * W_fn M' b := by
    intro M'
    rw [QXY_sum_patch']
    have hset1 : Finset.univ \ (X_T ∪ (Finset.univ \ P_T)) = A ∪ (Ball ∪ (W \ X_T)) := by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro h
        have hnotX : v ∉ X_T := fun hX => h (Or.inl hX)
        have hP : v ∈ P_T := by by_contra hnotP; exact h (Or.inr hnotP)
        rw [← hPT_eq] at hP
        rcases Finset.mem_union.mp hP with hAB | hW
        · rcases Finset.mem_union.mp hAB with hA | hB
          · exact Or.inl hA
          · exact Or.inr (Or.inl hB)
        · exact Or.inr (Or.inr ⟨hW, hnotX⟩)
      · rintro (hA | hB | ⟨hW, hnotX⟩) h
        · rcases h with hX | hnotP
          · exact Finset.disjoint_left.mp hW_disj_A (hX_sub hX) hA
          · exact hnotP (hA_sub hA)
        · rcases h with hX | hnotP
          · exact Finset.disjoint_left.mp hW_disj_Ball (hX_sub hX) hB
          · exact hnotP (hBall_sub hB)
        · rcases h with hX | hnotP
          · exact hnotX hX
          · exact hnotP (hW_sub hW)
    have hset2 : Finset.univ \ (Finset.univ \ P_T) = P_T := by ext v; simp
    have hd_BW : Disjoint Ball (W \ X_T) := hW_disj_Ball.symm.mono le_rfl Finset.sdiff_subset
    have hd_ABW : Disjoint A (Ball ∪ (W \ X_T)) :=
      Finset.disjoint_union_right.mpr ⟨hA_disj_Ball, hW_disj_A.symm.mono le_rfl Finset.sdiff_subset⟩
    let eAll : (∀ v : Ball, D.Dom v.val) ≃ (∀ i : K, I i) :=
      (splitBiUnion Finset.univ B hBB_disj').trans
        { toFun := fun f i => f ⟨i, Finset.mem_univ i⟩
          invFun := fun g i => g i.val
          left_inv := fun f => funext fun ⟨_, _⟩ => rfl
          right_inv := fun g => funext fun _ => rfl }
    rw [hset2, ← Equiv.sum_comp (equivSubEq' D hset1).symm,
      ← Equiv.sum_comp (splitDisjUnion' hd_ABW).symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    rw [← Equiv.sum_comp (splitDisjUnion' hd_BW).symm, Fintype.sum_prod_type,
      ← Equiv.sum_comp eAll.symm]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro xw _
    rw [patchOn'_equivSubEq hset1, patchOn'_union hd_ABW, patchOn'_union hd_BW, hQ_PT]
    have heAll_patch : ∀ o, patchOn' Ball (eAll.symm b) o = patchB b o := fun _ => rfl
    rw [heAll_patch]
    have hA_e : M'.Q A (patchOn' A a (patchB b (patchOn' (W \ X_T) xw obs))) = p_fn M' a := by
      apply hA_dep; intro v hv
      rcases Finset.mem_union.mp hv with hvA | hvOut
      · simp [patchOn', hvA]
      · have hvNotA : v ∉ A := fun h => (Finset.mem_sdiff.mp hvOut).2 (hA_sub h)
        have hvNotBall : v ∉ Ball := fun h => (Finset.mem_sdiff.mp hvOut).2 (hBall_sub h)
        have hvNotWX : v ∉ W \ X_T := fun h => (Finset.mem_sdiff.mp hvOut).2 (hW_sub (Finset.mem_sdiff.mp h).1)
        simp [patchOn', hvNotA, hvNotWX, patchB, patchBiUnion_notMem _ _ _ hvNotBall]
    have hB_e : ∀ i : K,
        M'.Q (B i) (patchOn' A a (patchB b (patchOn' (W \ X_T) xw obs))) = B_fn M' i a (b i) := by
      intro i; apply hB_dep; intro v hv
      rcases Finset.mem_union.mp hv with hvABi | hvOut
      · rcases Finset.mem_union.mp hvABi with hvA | hvBi
        · have hvNotBi : v ∉ B i := Finset.disjoint_left.mp (hAB_disj i) hvA
          simp [patchOn', hvA, hvNotBi]
        · have hvNotA : v ∉ A := Finset.disjoint_right.mp (hAB_disj i) hvBi
          rw [patchOn'_notMem _ _ hvNotA, patchOn', dif_pos hvBi]
          exact patchBiUnion_mem hBB_disj' (fun j => b j.val) _ (Finset.mem_univ i) hvBi
      · have hvNotA : v ∉ A := fun h => (Finset.mem_sdiff.mp hvOut).2 (hA_sub h)
        have hvNotBi : v ∉ B i := fun h => (Finset.mem_sdiff.mp hvOut).2 (hB_sub i h)
        have hvNotBall : v ∉ Ball := fun h => (Finset.mem_sdiff.mp hvOut).2 (hBall_sub h)
        have hvNotWX : v ∉ W \ X_T := fun h => (Finset.mem_sdiff.mp hvOut).2 (hW_sub (Finset.mem_sdiff.mp h).1)
        simp [patchOn', hvNotA, hvNotBi, hvNotWX, patchB, patchBiUnion_notMem _ _ _ hvNotBall]
    have hW_e :
        M'.Q W (patchOn' A a (patchB b (patchOn' (W \ X_T) xw obs))) =
        M'.Q W (patchOn' (W \ X_T) xw (patchB b obs)) := by
      apply hW_dep; intro v hv
      rcases Finset.mem_union.mp hv with hvBW | hvOut
      · rcases Finset.mem_union.mp hvBW with hvBall | hvW
        · rcases Finset.mem_biUnion.mp hvBall with ⟨j, _, hvBj⟩
          have hvNotA : v ∉ A := Finset.disjoint_right.mp (hAB_disj j) hvBj
          have hvNotWX : v ∉ W \ X_T := fun h =>
            Finset.disjoint_left.mp (hW_disj_B j) (Finset.mem_sdiff.mp h).1 hvBj
          rw [patchOn'_notMem _ _ hvNotA, patchOn'_notMem _ _ hvNotWX]
          dsimp only [patchB]
          rw [patchBiUnion_mem hBB_disj' (fun k => b k.val) _ (Finset.mem_univ j) hvBj,
            patchBiUnion_mem hBB_disj' (fun k => b k.val) _ (Finset.mem_univ j) hvBj]
        · have hvNotA : v ∉ A := Finset.disjoint_left.mp hW_disj_A hvW
          have hvNotBall : v ∉ Ball := Finset.disjoint_left.mp hW_disj_Ball hvW
          rw [patchOn'_notMem _ _ hvNotA]
          dsimp only [patchB]
          rw [patchBiUnion_notMem _ _ _ hvNotBall]
          by_cases hvWX : v ∈ W \ X_T
          · simp [patchOn', hvWX]
          · rw [patchOn'_notMem _ _ hvWX, patchOn'_notMem _ _ hvWX, patchBiUnion_notMem _ _ _ hvNotBall]
      · have hvNotA : v ∉ A := fun h => (Finset.mem_sdiff.mp hvOut).2 (hA_sub h)
        have hvNotBall : v ∉ Ball := fun h => (Finset.mem_sdiff.mp hvOut).2 (hBall_sub h)
        have hvNotWX : v ∉ W \ X_T := fun h => (Finset.mem_sdiff.mp hvOut).2 (hW_sub (Finset.mem_sdiff.mp h).1)
        simp [patchOn', hvNotA, hvNotWX, patchB, patchBiUnion_notMem _ _ _ hvNotBall]
    rw [hA_e, hW_e]; congr 2; apply Finset.prod_congr rfl; intro i _; exact hB_e i
  rw [hT_eval M₁, hT_eval M₂]
  exact tensorSwapProj_eq J ℱ (p_fn M₁) (p_fn M₂) (B_fn M₁) (B_fn M₂) (W_fn M₁) (W_fn M₂)
    hK_eq hX_eq hpath

/-- **Explicit 5-step `SwapStep` path for 3-block `T3MCT`** (`K = Fin 3`, `J = {1}`,
`ℱ = {{0}, {1}, {2}, {0, 2}}`). -/
theorem t3mctSwapPath :
    Relation.ReflTransGen (SwapStep ({1} : Finset (Fin 3))
      ({({0} : Finset (Fin 3)), {1}, {2}, {0, 2}} : Finset (Finset (Fin 3))))
      (fun i => decide (i ∈ ({1} : Finset (Fin 3))), false)
      (fun i => decide (i ∈ ({1} : Finset (Fin 3))), true) := by
  let J : Finset (Fin 3) := {1}
  let ℱ : Finset (Finset (Fin 3)) := {{0}, {1}, {2}, {0, 2}}
  let s0 : Fin 3 → Bool := fun i => decide (i ∈ J)
  let s1 : Fin 3 → Bool := fun i => if i = 0 then true else s0 i
  let s2 : Fin 3 → Bool := fun i => if i = 1 then false else s1 i
  let s3 : Fin 3 → Bool := fun i => if i = 2 then true else s2 i
  let s4 : Fin 3 → Bool := fun i => if i ∈ ({0, 2} : Finset (Fin 3)) then false else s3 i
  have h1 : SwapStep J ℱ (s0, false) (s1, true) :=
    ⟨{0}, by simp [ℱ], Or.inr (by decide), by intro i hi; fin_cases i <;> simp_all [s0, J], rfl,
      by funext i; fin_cases i <;> simp [s0, s1, J]⟩
  have h2 : SwapStep J ℱ (s1, true) (s2, false) :=
    ⟨{1}, by simp [ℱ], Or.inl le_rfl, by intro i hi; fin_cases i <;> simp_all [s0, s1, J], rfl,
      by funext i; fin_cases i <;> simp [s0, s1, s2, J]⟩
  have h3 : SwapStep J ℱ (s2, false) (s3, true) :=
    ⟨{2}, by simp [ℱ], Or.inr (by decide), by intro i hi; fin_cases i <;> simp_all [s0, s1, s2, J], rfl,
      by funext i; fin_cases i <;> simp [s0, s1, s2, s3, J]⟩
  have h4 : SwapStep J ℱ (s3, true) (s4, false) :=
    ⟨{0, 2}, by simp [ℱ], Or.inr (by decide),
      by intro i hi; fin_cases i <;> simp_all [s0, s1, s2, s3, J], rfl,
      by funext i; fin_cases i <;> simp [s0, s1, s2, s3, s4, J]⟩
  have h5 : SwapStep J ℱ (s4, false) (s0, true) :=
    ⟨{1}, by simp [ℱ], Or.inl le_rfl,
      by intro i hi; fin_cases i <;> simp_all [s0, s1, s2, s3, s4, J], rfl,
      by funext i; fin_cases i <;> simp [s0, s1, s2, s3, s4, J]⟩
  exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.head h2
    (Relation.ReflTransGen.head h3 (Relation.ReflTransGen.head h4
      (Relation.ReflTransGen.single h5))))

/-- **Semi-Markovian ADMG Block `T3MCT` Rule (`admgBlockT3MCT_PGIdentifiable`):**
Specialization of `admgSwapProj_PGIdentifiable` to 3 blocks `(B, C, D)` with anchor `A` and
sink `W := P_T \ (A ∪ B ∪ C ∪ D)` (arbitrary internal directed & bidirected edges inside
`A, B, C, D, W` are unrestricted!). -/
theorem admgBlockT3MCT_PGIdentifiable
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X_T P_T A B C D : Finset V}
    (hX_sub : X_T ⊆ P_T \ (A ∪ B ∪ C ∪ D))
    (hA_sub : A ⊆ P_T) (hB_sub : B ⊆ P_T) (hC_sub : C ⊆ P_T) (hD_sub : D ⊆ P_T)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D)
    (hlatAB : NoCrossLatent G A B) (hlatAC : NoCrossLatent G A C) (hlatAD : NoCrossLatent G A D)
    (hlatAW : NoCrossLatent G A (P_T \ (A ∪ B ∪ C ∪ D)))
    (hlatBC : NoCrossLatent G B C) (hlatBD : NoCrossLatent G B D) (hlatCD : NoCrossLatent G C D)
    (hlatBW : NoCrossLatent G B (P_T \ (A ∪ B ∪ C ∪ D)))
    (hlatCW : NoCrossLatent G C (P_T \ (A ∪ B ∪ C ∪ D)))
    (hlatDW : NoCrossLatent G D (P_T \ (A ∪ B ∪ C ∪ D)))
    (hno_BA : ∀ u ∈ B, ∀ a ∈ A, ¬ G.dir u a) (hno_CA : ∀ u ∈ C, ∀ a ∈ A, ¬ G.dir u a)
    (hno_DA : ∀ u ∈ D, ∀ a ∈ A, ¬ G.dir u a)
    (hno_WA : ∀ w ∈ P_T \ (A ∪ B ∪ C ∪ D), ∀ a ∈ A, ¬ G.dir w a)
    (hno_AW : ∀ a ∈ A, ∀ w ∈ P_T \ (A ∪ B ∪ C ∪ D), ¬ G.dir a w)
    (hno_BC : ∀ u ∈ B, ∀ v ∈ C, ¬ G.dir u v) (hno_CB : ∀ u ∈ C, ∀ v ∈ B, ¬ G.dir u v)
    (hno_BD : ∀ u ∈ B, ∀ v ∈ D, ¬ G.dir u v) (hno_DB : ∀ u ∈ D, ∀ v ∈ B, ¬ G.dir u v)
    (hno_CD : ∀ u ∈ C, ∀ v ∈ D, ¬ G.dir u v) (hno_DC : ∀ u ∈ D, ∀ v ∈ C, ¬ G.dir u v)
    (hno_WB : ∀ w ∈ P_T \ (A ∪ B ∪ C ∪ D), ∀ u ∈ B, ¬ G.dir w u)
    (hno_WC : ∀ w ∈ P_T \ (A ∪ B ∪ C ∪ D), ∀ u ∈ C, ¬ G.dir w u)
    (hno_WD : ∀ w ∈ P_T \ (A ∪ B ∪ C ∪ D), ∀ u ∈ D, ¬ G.dir w u)
    (hK_id : PGIdentifiable G 𝒟 (B ∪ C ∪ D) (Finset.univ \ (A ∪ B ∪ C ∪ D)))
    (hX1_id : PGIdentifiable G 𝒟 X_T (Finset.univ \ (B ∪ (P_T \ (A ∪ B ∪ C ∪ D)))))
    (hX2_id : PGIdentifiable G 𝒟 X_T (Finset.univ \ (C ∪ (P_T \ (A ∪ B ∪ C ∪ D)))))
    (hX3_id : PGIdentifiable G 𝒟 X_T (Finset.univ \ (D ∪ (P_T \ (A ∪ B ∪ C ∪ D)))))
    (hX13_id : PGIdentifiable G 𝒟 X_T (Finset.univ \ ((B ∪ D) ∪ (P_T \ (A ∪ B ∪ C ∪ D))))) :
    PGIdentifiable G 𝒟 X_T (Finset.univ \ P_T) := by
  let blk : Fin 3 → Finset V := ![B, C, D]
  have hBall : (Finset.univ : Finset (Fin 3)).biUnion blk = B ∪ C ∪ D := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨i, hi⟩; fin_cases i <;> simp [blk] at hi <;> tauto
    · rintro ((h | h) | h)
      · exact ⟨0, by simpa [blk] using h⟩
      · exact ⟨1, by simpa [blk] using h⟩
      · exact ⟨2, by simpa [blk] using h⟩
  have hAUBall : A ∪ (Finset.univ : Finset (Fin 3)).biUnion blk = A ∪ B ∪ C ∪ D := by
    rw [hBall]; ext v; simp only [Finset.mem_union]; tauto
  refine admgSwapProj_PGIdentifiable (B := blk) ({1} : Finset (Fin 3))
    ({({0} : Finset (Fin 3)), {1}, {2}, {0, 2}}) ?_ hA_sub ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t3mctSwapPath
  · rwa [hAUBall]
  · intro i; fin_cases i
    · exact hB_sub
    · exact hC_sub
    · exact hD_sub
  · intro i; fin_cases i
    · exact hAB
    · exact hAC
    · exact hAD
  · intro i j hne; fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hne | exact hBC | exact hBD | exact hCD | exact hBC.symm | exact hBD.symm | exact hCD.symm
  · intro i; fin_cases i
    · exact hlatAB
    · exact hlatAC
    · exact hlatAD
  · rwa [hAUBall]
  · intro i j hne; fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hne | exact hlatBC | exact hlatBD | exact hlatCD | exact hlatBC.symm | exact hlatBD.symm | exact hlatCD.symm
  · intro i; rw [hAUBall]; fin_cases i
    · exact hlatBW
    · exact hlatCW
    · exact hlatDW
  · intro i; fin_cases i
    · exact hno_BA
    · exact hno_CA
    · exact hno_DA
  · rwa [hAUBall]
  · rwa [hAUBall]
  · intro i j hne; fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hne | exact hno_BC | exact hno_CB | exact hno_BD | exact hno_DB | exact hno_CD | exact hno_DC
  · intro i; rw [hAUBall]; fin_cases i
    · exact hno_WB
    · exact hno_WC
    · exact hno_WD
  · rwa [hAUBall, hBall]
  · intro S hS
    rw [hAUBall]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · simpa [blk] using hX1_id
    · simpa [blk] using hX2_id
    · simpa [blk] using hX3_id
    · have h02 : ({0, 2} : Finset (Fin 3)).biUnion blk = B ∪ D := by
        ext v; simp [blk]
      rwa [h02]

end ADMGLifting

/-! ### Part 3: Strict 4-Level Hierarchy (`TCPlus2` vs `TCUniversal`) & Confounded 6-Node ADMG Witness -/

section Calculi

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- **Level-3 Calculus `TCPlus2 := TC + ADMG Gen-MCT + ADMG Block T3MCT`.** -/
inductive TCPlus2Derivable (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V)) :
    Finset V → Finset V → Prop
  | input {p : Finset V × Finset V} : p ∈ 𝒟 → Disjoint p.1 p.2 →
      TCPlus2Derivable G 𝒟 p.1 (Finset.univ \ p.2)
  | empty (P : Finset V) : TCPlus2Derivable G 𝒟 ∅ P
  | canon_down {X P : Finset V} : X ⊆ P → TCPlus2Derivable G 𝒟 X P →
      TCPlus2Derivable G 𝒟 X (G.ancIn P X)
  | canon_up {X P : Finset V} : X ⊆ P → TCPlus2Derivable G 𝒟 X (G.ancIn P X) →
      TCPlus2Derivable G 𝒟 X P
  | r1 {X P X' : Finset V} : X ⊆ P → X' ⊆ X → TCPlus2Derivable G 𝒟 X P → TCPlus2Derivable G 𝒟 X' P
  | r2 {X P : Finset V} (C : Finset V) : X ⊆ P → G.ancIn P X = P → TCPlus2Derivable G 𝒟 X P →
      TCPlus2Derivable G 𝒟 (PGIDHorizon.latProjCCompOfSet G (P \ X) X C)
        (latProjBlock G (P \ X) (PGIDHorizon.latProjCCompOfSet G (P \ X) X C))
  | r4 {X S₁ S₂ : Finset V} : Disjoint S₁ S₂ → NoCrossLatent G S₁ S₂ →
      (∀ v ∈ S₁, ∀ w ∈ S₂, G.dir w v → w ∈ X) → (∀ v ∈ S₂, ∀ w ∈ S₁, G.dir w v → w ∈ X) →
      TCPlus2Derivable G 𝒟 X (S₁ ∪ S₂) →
      TCPlus2Derivable G 𝒟 (openIdx G X (S₁ ∪ S₂) S₁) S₁ →
      TCPlus2Derivable G 𝒟 (openIdx G X (S₁ ∪ S₂) S₂) S₂
  | r3 {A Mid L X : Finset V} : Disjoint A Mid → Disjoint A L → Disjoint Mid L →
      NoCrossLatent G A Mid → NoCrossLatent G A L → NoCrossLatent G Mid L →
      TCPlus2Derivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (A ∪ Mid)) (A ∪ Mid) →
      TCPlus2Derivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (Mid ∪ L)) (Mid ∪ L) →
      TCPlus2Derivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) Mid) Mid →
      TCPlus2Derivable G 𝒟 X (A ∪ Mid ∪ L)
  | hg {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Finset V} (X : Finset V)
      (𝒥 : Finset (Finset ι)) : BlockPartition G S →
      (∀ J ∈ 𝒥, TCPlus2Derivable G 𝒟 (openIdx G X (Finset.univ.biUnion S) (J.biUnion S))
        (J.biUnion S)) →
      Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true) →
      TCPlus2Derivable G 𝒟 X (Finset.univ.biUnion S)
  | genMCT {X_T P_T L M R S : Finset V} :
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
      TCPlus2Derivable G 𝒟 ((interToU G L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪ interToU G M R) (L ∪ M) →
      TCPlus2Derivable G 𝒟 (interToU G R (P_T \ (L ∪ M ∪ R)) ∪ (R ∩ X_T)) (M ∪ R) →
      TCPlus2Derivable G 𝒟
        ((interToU G L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪ (interToU G R (P_T \ (L ∪ M ∪ R)) ∪ (R ∩ X_T)))
        (L ∪ M ∪ R) →
      TCPlus2Derivable G 𝒟 (X_T ∪ interToU G L M ∪ S) (P_T \ M) →
      TCPlus2Derivable G 𝒟 X_T P_T
  | blockT3MCT {X_T P_T A B C D : Finset V} :
      X_T ⊆ P_T \ (A ∪ B ∪ C ∪ D) →
      A ⊆ P_T → B ⊆ P_T → C ⊆ P_T → D ⊆ P_T →
      Disjoint A B → Disjoint A C → Disjoint A D →
      Disjoint B C → Disjoint B D → Disjoint C D →
      NoCrossLatent G A B → NoCrossLatent G A C → NoCrossLatent G A D →
      NoCrossLatent G A (P_T \ (A ∪ B ∪ C ∪ D)) →
      NoCrossLatent G B C → NoCrossLatent G B D → NoCrossLatent G C D →
      NoCrossLatent G B (P_T \ (A ∪ B ∪ C ∪ D)) →
      NoCrossLatent G C (P_T \ (A ∪ B ∪ C ∪ D)) →
      NoCrossLatent G D (P_T \ (A ∪ B ∪ C ∪ D)) →
      (∀ u ∈ B, ∀ a ∈ A, ¬ G.dir u a) → (∀ u ∈ C, ∀ a ∈ A, ¬ G.dir u a) →
      (∀ u ∈ D, ∀ a ∈ A, ¬ G.dir u a) →
      (∀ w ∈ P_T \ (A ∪ B ∪ C ∪ D), ∀ a ∈ A, ¬ G.dir w a) →
      (∀ a ∈ A, ∀ w ∈ P_T \ (A ∪ B ∪ C ∪ D), ¬ G.dir a w) →
      (∀ u ∈ B, ∀ v ∈ C, ¬ G.dir u v) → (∀ u ∈ C, ∀ v ∈ B, ¬ G.dir u v) →
      (∀ u ∈ B, ∀ v ∈ D, ¬ G.dir u v) → (∀ u ∈ D, ∀ v ∈ B, ¬ G.dir u v) →
      (∀ u ∈ C, ∀ v ∈ D, ¬ G.dir u v) → (∀ u ∈ D, ∀ v ∈ C, ¬ G.dir u v) →
      (∀ w ∈ P_T \ (A ∪ B ∪ C ∪ D), ∀ u ∈ B, ¬ G.dir w u) →
      (∀ w ∈ P_T \ (A ∪ B ∪ C ∪ D), ∀ u ∈ C, ¬ G.dir w u) →
      (∀ w ∈ P_T \ (A ∪ B ∪ C ∪ D), ∀ u ∈ D, ¬ G.dir w u) →
      TCPlus2Derivable G 𝒟 (B ∪ C ∪ D) (A ∪ B ∪ C ∪ D) →
      TCPlus2Derivable G 𝒟 X_T (B ∪ (P_T \ (A ∪ B ∪ C ∪ D))) →
      TCPlus2Derivable G 𝒟 X_T (C ∪ (P_T \ (A ∪ B ∪ C ∪ D))) →
      TCPlus2Derivable G 𝒟 X_T (D ∪ (P_T \ (A ∪ B ∪ C ∪ D))) →
      TCPlus2Derivable G 𝒟 X_T ((B ∪ D) ∪ (P_T \ (A ∪ B ∪ C ∪ D))) →
      TCPlus2Derivable G 𝒟 X_T P_T

/-- Target-level predicate for `TCPlus2 := TC + ADMG Gen-MCT + ADMG Block T3MCT`. -/
def TCPlus2Identifies (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V))
    (X Y : Finset V) : Prop :=
  TCPlus2Derivable G 𝒟 X (Finset.univ \ Y)

/-- **Soundness of `TCPlus2` on all semi-Markovian ADMGs.** -/
theorem TCPlus2Derivable.sound {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X P : Finset V} (h : TCPlus2Derivable G 𝒟 X P) : PGIdentifiable G 𝒟 X (Finset.univ \ P) := by
  induction h with
  | @input p hp _ =>
    intro Dom M₁ M₂ _ _ heq obs; rw [compl_compl']; exact heq p hp obs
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
  | @genMCT X_T P_T L M R S hX hL hM hR hLM hLR hMR lLM lLR lMR lWL lWM lWR
      hS hMX hnoLR hnoRL hnoML hnoRM hnoMW hnoWM hbvL hdisjP _ _ _ _ ihY ihX ihZ ihK =>
    exact admgGenMCT_PGIdentifiable hX hL hM hR hLM hLR hMR lLM lLR lMR lWL lWM lWR
      hS hMX hnoLR hnoRL hnoML hnoRM hnoMW hnoWM hbvL hdisjP ihY ihX ihZ ihK
  | @blockT3MCT X_T P_T A B C D hX hA hB hC hD hAB hAC hAD hBC hBD hCD
      lAB lAC lAD lAW lBC lBD lCD lBW lCW lDW
      nBA nCA nDA nWA nAW nBC nCB nBD nDB nCD nDC nWB nWC nWD _ _ _ _ _ ihK ih1 ih2 ih3 ih13 =>
    exact admgBlockT3MCT_PGIdentifiable hX hA hB hC hD hAB hAC hAD hBC hBD hCD
      lAB lAC lAD lAW lBC lBD lCD lBW lCW lDW
      nBA nCA nDA nWA nAW nBC nCB nBD nDB nCD nDC nWB nWC nWD ihK ih1 ih2 ih3 ih13

theorem TCPlus2Identifies.sound {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X Y : Finset V} (h : TCPlus2Identifies G 𝒟 X Y) : PGIdentifiable G 𝒟 X Y := by
  have := TCPlus2Derivable.sound h; rwa [compl_compl'] at this

/-- Every `TCPlus`-derivable atom is `TCPlus2`-derivable. -/
theorem TCPlusDerivable.toTCPlus2 {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X P : Finset V} (h : TCPlusDerivable G 𝒟 X P) : TCPlus2Derivable G 𝒟 X P := by
  induction h with
  | input hp hd => exact TCPlus2Derivable.input hp hd
  | empty P => exact TCPlus2Derivable.empty P
  | canon_down hXP _ ih => exact TCPlus2Derivable.canon_down hXP ih
  | canon_up hXP _ ih => exact TCPlus2Derivable.canon_up hXP ih
  | r1 hXP hX'X _ ih => exact TCPlus2Derivable.r1 hXP hX'X ih
  | r2 C hXP hanc _ ih => exact TCPlus2Derivable.r2 C hXP hanc ih
  | r4 hd hl h12 h21 _ _ ihT ih1 => exact TCPlus2Derivable.r4 hd hl h12 h21 ihT ih1
  | r3 hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
    exact TCPlus2Derivable.r3 hAM hAL hML lAM lAL lML ih1 ih2 ih3
  | hg X 𝒥 hP _ hr ih => exact TCPlus2Derivable.hg X 𝒥 hP ih hr
  | genMCT hX hL hM hR hLM hLR hMR lLM lLR lMR lWL lWM lWR
      hS hMX hnoLR hnoRL hnoML hnoRM hnoMW hnoWM hbvL hdisjP _ _ _ _ ihY ihX ihZ ihK =>
    exact TCPlus2Derivable.genMCT hX hL hM hR hLM hLR hMR lLM lLR lMR lWL lWM lWR
      hS hMX hnoLR hnoRL hnoML hnoRM hnoMW hnoWM hbvL hdisjP ihY ihX ihZ ihK

/-- **Level-4 Calculus `TCUniversal := TC + ADMG Gen-MCT + ADMG SwapProj`:**
Unifies `TC`, `ADMG Gen-MCT`, `ADMG Block T3MCT`, AND the entire infinite coprime-block hierarchy
in ONE single arbitrary-arity inductive calculus! -/
inductive TCUniversalDerivable (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V)) :
    Finset V → Finset V → Prop
  | input {p : Finset V × Finset V} : p ∈ 𝒟 → Disjoint p.1 p.2 →
      TCUniversalDerivable G 𝒟 p.1 (Finset.univ \ p.2)
  | empty (P : Finset V) : TCUniversalDerivable G 𝒟 ∅ P
  | canon_down {X P : Finset V} : X ⊆ P → TCUniversalDerivable G 𝒟 X P →
      TCUniversalDerivable G 𝒟 X (G.ancIn P X)
  | canon_up {X P : Finset V} : X ⊆ P → TCUniversalDerivable G 𝒟 X (G.ancIn P X) →
      TCUniversalDerivable G 𝒟 X P
  | r1 {X P X' : Finset V} : X ⊆ P → X' ⊆ X → TCUniversalDerivable G 𝒟 X P →
      TCUniversalDerivable G 𝒟 X' P
  | r2 {X P : Finset V} (C : Finset V) : X ⊆ P → G.ancIn P X = P → TCUniversalDerivable G 𝒟 X P →
      TCUniversalDerivable G 𝒟 (PGIDHorizon.latProjCCompOfSet G (P \ X) X C)
        (latProjBlock G (P \ X) (PGIDHorizon.latProjCCompOfSet G (P \ X) X C))
  | r4 {X S₁ S₂ : Finset V} : Disjoint S₁ S₂ → NoCrossLatent G S₁ S₂ →
      (∀ v ∈ S₁, ∀ w ∈ S₂, G.dir w v → w ∈ X) → (∀ v ∈ S₂, ∀ w ∈ S₁, G.dir w v → w ∈ X) →
      TCUniversalDerivable G 𝒟 X (S₁ ∪ S₂) →
      TCUniversalDerivable G 𝒟 (openIdx G X (S₁ ∪ S₂) S₁) S₁ →
      TCUniversalDerivable G 𝒟 (openIdx G X (S₁ ∪ S₂) S₂) S₂
  | r3 {A Mid L X : Finset V} : Disjoint A Mid → Disjoint A L → Disjoint Mid L →
      NoCrossLatent G A Mid → NoCrossLatent G A L → NoCrossLatent G Mid L →
      TCUniversalDerivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (A ∪ Mid)) (A ∪ Mid) →
      TCUniversalDerivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (Mid ∪ L)) (Mid ∪ L) →
      TCUniversalDerivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) Mid) Mid →
      TCUniversalDerivable G 𝒟 X (A ∪ Mid ∪ L)
  | hg {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Finset V} (X : Finset V)
      (𝒥 : Finset (Finset ι)) : BlockPartition G S →
      (∀ J ∈ 𝒥, TCUniversalDerivable G 𝒟 (openIdx G X (Finset.univ.biUnion S) (J.biUnion S))
        (J.biUnion S)) →
      Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true) →
      TCUniversalDerivable G 𝒟 X (Finset.univ.biUnion S)
  | genMCT {X_T P_T L M R S : Finset V} :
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
      TCUniversalDerivable G 𝒟 ((interToU G L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪ interToU G M R) (L ∪ M) →
      TCUniversalDerivable G 𝒟 (interToU G R (P_T \ (L ∪ M ∪ R)) ∪ (R ∩ X_T)) (M ∪ R) →
      TCUniversalDerivable G 𝒟
        ((interToU G L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪ (interToU G R (P_T \ (L ∪ M ∪ R)) ∪ (R ∩ X_T)))
        (L ∪ M ∪ R) →
      TCUniversalDerivable G 𝒟 (X_T ∪ interToU G L M ∪ S) (P_T \ M) →
      TCUniversalDerivable G 𝒟 X_T P_T
  | swapProj {K : Type} [Fintype K] [DecidableEq K]
      {X_T P_T A : Finset V} {B : K → Finset V}
      (J : Finset K) (ℱ : Finset (Finset K)) :
      X_T ⊆ P_T \ (A ∪ Finset.univ.biUnion B) →
      A ⊆ P_T → (∀ i : K, B i ⊆ P_T) →
      (∀ i : K, Disjoint A (B i)) → (∀ i j : K, i ≠ j → Disjoint (B i) (B j)) →
      (∀ i : K, NoCrossLatent G A (B i)) →
      NoCrossLatent G A (P_T \ (A ∪ Finset.univ.biUnion B)) →
      (∀ i j : K, i ≠ j → NoCrossLatent G (B i) (B j)) →
      (∀ i : K, NoCrossLatent G (B i) (P_T \ (A ∪ Finset.univ.biUnion B))) →
      (∀ i : K, ∀ u ∈ B i, ∀ a ∈ A, ¬ G.dir u a) →
      (∀ w ∈ P_T \ (A ∪ Finset.univ.biUnion B), ∀ a ∈ A, ¬ G.dir w a) →
      (∀ a ∈ A, ∀ w ∈ P_T \ (A ∪ Finset.univ.biUnion B), ¬ G.dir a w) →
      (∀ i j : K, i ≠ j → ∀ u ∈ B i, ∀ v ∈ B j, ¬ G.dir u v) →
      (∀ i : K, ∀ w ∈ P_T \ (A ∪ Finset.univ.biUnion B), ∀ u ∈ B i, ¬ G.dir w u) →
      TCUniversalDerivable G 𝒟 (Finset.univ.biUnion B) (A ∪ Finset.univ.biUnion B) →
      (∀ S ∈ ℱ, TCUniversalDerivable G 𝒟 X_T
        (S.biUnion B ∪ (P_T \ (A ∪ Finset.univ.biUnion B)))) →
      Relation.ReflTransGen (SwapStep J ℱ)
        (fun i => decide (i ∈ J), false) (fun i => decide (i ∈ J), true) →
      TCUniversalDerivable G 𝒟 X_T P_T

/-- Target-level predicate for `TCUniversal := TC + ADMG Gen-MCT + ADMG SwapProj`. -/
def TCUniversalIdentifies (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V))
    (X Y : Finset V) : Prop :=
  TCUniversalDerivable G 𝒟 X (Finset.univ \ Y)

/-- **Soundness of `TCUniversal` on all semi-Markovian ADMGs.** -/
theorem TCUniversalDerivable.sound {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X P : Finset V} (h : TCUniversalDerivable G 𝒟 X P) : PGIdentifiable G 𝒟 X (Finset.univ \ P) := by
  induction h with
  | @input p hp _ =>
    intro Dom M₁ M₂ _ _ heq obs; rw [compl_compl']; exact heq p hp obs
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
  | @genMCT X_T P_T L M R S hX hL hM hR hLM hLR hMR lLM lLR lMR lWL lWM lWR
      hS hMX hnoLR hnoRL hnoML hnoRM hnoMW hnoWM hbvL hdisjP _ _ _ _ ihY ihX ihZ ihK =>
    exact admgGenMCT_PGIdentifiable hX hL hM hR hLM hLR hMR lLM lLR lMR lWL lWM lWR
      hS hMX hnoLR hnoRL hnoML hnoRM hnoMW hnoWM hbvL hdisjP ihY ihX ihZ ihK
  | @swapProj K _ _ X_T P_T A B J ℱ hX hA hB hAB hBB lAB lAW lBB lBW
      nBA nWA nAW nBB nWB _ _ hpath ihK ihX =>
    exact admgSwapProj_PGIdentifiable J ℱ hX hA hB hAB hBB lAB lAW lBB lBW
      nBA nWA nAW nBB nWB ihK ihX hpath

theorem TCUniversalIdentifies.sound {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X Y : Finset V} (h : TCUniversalIdentifies G 𝒟 X Y) : PGIdentifiable G 𝒟 X Y := by
  have := TCUniversalDerivable.sound h; rwa [compl_compl'] at this

/-- Every `TCPlus2`-derivable atom is `TCUniversal`-derivable. -/
theorem TCPlus2Derivable.toTCUniversal {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X P : Finset V} (h : TCPlus2Derivable G 𝒟 X P) : TCUniversalDerivable G 𝒟 X P := by
  induction h with
  | input hp hd => exact TCUniversalDerivable.input hp hd
  | empty P => exact TCUniversalDerivable.empty P
  | canon_down hXP _ ih => exact TCUniversalDerivable.canon_down hXP ih
  | canon_up hXP _ ih => exact TCUniversalDerivable.canon_up hXP ih
  | r1 hXP hX'X _ ih => exact TCUniversalDerivable.r1 hXP hX'X ih
  | r2 C hXP hanc _ ih => exact TCUniversalDerivable.r2 C hXP hanc ih
  | r4 hd hl h12 h21 _ _ ihT ih1 => exact TCUniversalDerivable.r4 hd hl h12 h21 ihT ih1
  | r3 hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
    exact TCUniversalDerivable.r3 hAM hAL hML lAM lAL lML ih1 ih2 ih3
  | hg X 𝒥 hP _ hr ih => exact TCUniversalDerivable.hg X 𝒥 hP ih hr
  | genMCT hX hL hM hR hLM hLR hMR lLM lLR lMR lWL lWM lWR
      hS hMX hnoLR hnoRL hnoML hnoRM hnoMW hnoWM hbvL hdisjP _ _ _ _ ihY ihX ihZ ihK =>
    exact TCUniversalDerivable.genMCT hX hL hM hR hLM hLR hMR lLM lLR lMR lWL lWM lWR
      hS hMX hnoLR hnoRL hnoML hnoRM hnoMW hnoWM hbvL hdisjP ihY ihX ihZ ihK
  | @blockT3MCT X_T P_T A B C D hX hA hB hC hD hAB hAC hAD hBC hBD hCD
      lAB lAC lAD lAW lBC lBD lCD lBW lCW lDW
      nBA nCA nDA nWA nAW nBC nCB nBD nDB nCD nDC nWB nWC nWD _ _ _ _ _ ihK ih1 ih2 ih3 ih13 =>
    let blk : Fin 3 → Finset V := ![B, C, D]
    have hBall : (Finset.univ : Finset (Fin 3)).biUnion blk = B ∪ C ∪ D := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨i, hi⟩; fin_cases i <;> simp [blk] at hi <;> tauto
      · rintro ((h | h) | h)
        · exact ⟨0, by simpa [blk] using h⟩
        · exact ⟨1, by simpa [blk] using h⟩
        · exact ⟨2, by simpa [blk] using h⟩
    have hAUBall : A ∪ (Finset.univ : Finset (Fin 3)).biUnion blk = A ∪ B ∪ C ∪ D := by
      rw [hBall]; ext v; simp only [Finset.mem_union]; tauto
    refine TCUniversalDerivable.swapProj (B := blk) ({1} : Finset (Fin 3))
      ({({0} : Finset (Fin 3)), {1}, {2}, {0, 2}}) ?_ hA ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t3mctSwapPath
    · rwa [hAUBall]
    · intro i; fin_cases i
      · exact hB
      · exact hC
      · exact hD
    · intro i; fin_cases i
      · exact hAB
      · exact hAC
      · exact hAD
    · intro i j hne; fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hne | exact hBC | exact hBD | exact hCD | exact hBC.symm | exact hBD.symm | exact hCD.symm
    · intro i; fin_cases i
      · exact lAB
      · exact lAC
      · exact lAD
    · rwa [hAUBall]
    · intro i j hne; fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hne | exact lBC | exact lBD | exact lCD | exact lBC.symm | exact lBD.symm | exact lCD.symm
    · intro i; rw [hAUBall]; fin_cases i
      · exact lBW
      · exact lCW
      · exact lDW
    · intro i; fin_cases i
      · exact nBA
      · exact nCA
      · exact nDA
    · rwa [hAUBall]
    · rwa [hAUBall]
    · intro i j hne; fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hne | exact nBC | exact nCB | exact nBD | exact nDB | exact nCD | exact nDC
    · intro i; rw [hAUBall]; fin_cases i
      · exact nWB
      · exact nWC
      · exact nWD
    · rwa [hAUBall, hBall]
    · intro S hS; rw [hAUBall]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl | rfl
      · simpa [blk] using ih1
      · simpa [blk] using ih2
      · simpa [blk] using ih3
      · have h02 : ({0, 2} : Finset (Fin 3)).biUnion blk = B ∪ D := by ext v; simp [blk]
        rwa [h02]

/-- `G9` (`1-idx [9]`) is `TCPlus2`-identifiable! -/
theorem g9_target_TCPlus2Identifies : TCPlus2Identifies G9 S5_9 {4} ∅ := by
  have h1 : TCPlus2Derivable G9 S5_9 ({1, 2, 3} : Finset (Fin 5)) ({0, 1, 2, 3} : Finset (Fin 5)) := by
    have h := TCPlus2Derivable.input (G := G9) (𝒟 := S5_9) (p := ({1, 2, 3}, {4}))
      (by simp [S5_9]) (by decide)
    convert h using 1; decide
  have h2 : TCPlus2Derivable G9 S5_9 ({4} : Finset (Fin 5)) ({1, 4} : Finset (Fin 5)) := by
    have h := TCPlus2Derivable.input (G := G9) (𝒟 := S5_9) (p := ({4}, {0, 2, 3}))
      (by simp [S5_9]) (by decide)
    convert h using 1; decide
  have h3 : TCPlus2Derivable G9 S5_9 ({4} : Finset (Fin 5)) ({2, 4} : Finset (Fin 5)) := by
    have h := TCPlus2Derivable.input (G := G9) (𝒟 := S5_9) (p := ({4}, {0, 1, 3}))
      (by simp [S5_9]) (by decide)
    convert h using 1; decide
  have h4 : TCPlus2Derivable G9 S5_9 ({4} : Finset (Fin 5)) ({3, 4} : Finset (Fin 5)) := by
    have h := TCPlus2Derivable.input (G := G9) (𝒟 := S5_9) (p := ({4}, {0, 1, 2}))
      (by simp [S5_9]) (by decide)
    convert h using 1; decide
  have h5 : TCPlus2Derivable G9 S5_9 ({4} : Finset (Fin 5)) ({1, 3, 4} : Finset (Fin 5)) := by
    have h := TCPlus2Derivable.input (G := G9) (𝒟 := S5_9) (p := ({4}, {0, 2}))
      (by simp [S5_9]) (by decide)
    convert h using 1; decide
  show TCPlus2Derivable G9 S5_9 {4} (Finset.univ \ ∅)
  refine TCPlus2Derivable.blockT3MCT (A := {0}) (B := {1}) (C := {2}) (D := {3})
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun u => u.elim) (fun u => u.elim) (fun u => u.elim) (fun u => u.elim)
    (fun u => u.elim) (fun u => u.elim) (fun u => u.elim)
    (fun u => u.elim) (fun u => u.elim) (fun u => u.elim)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_
  · convert h1 using 1 <;> decide
  · convert h2 using 1; decide
  · convert h3 using 1; decide
  · convert h4 using 1; decide
  · convert h5 using 1; decide

/-- **Strict Separation Level 2 ⊊ Level 3 (`TCPlus ⊊ TCPlus2`):**
`TCPlus2` is strictly stronger than `TCPlus` (witnessed by `G9`, `S5_9`, `P(E)`). -/
theorem tcPlus2_strictly_stronger_than_tcPlus :
    (∀ {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
      (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V),
      TCPlusIdentifies G 𝒟 X Y → TCPlus2Identifies G 𝒟 X Y) ∧
    (∃ (G : SemiMarkovianGraph (Fin 5) Empty) (𝒟 : Finset (Finset (Fin 5) × Finset (Fin 5)))
      (X Y : Finset (Fin 5)),
      TCPlus2Identifies G 𝒟 X Y ∧ ¬ TCPlusIdentifies G 𝒟 X Y) :=
  ⟨fun _ _ _ _ h => TCPlusDerivable.toTCPlus2 h,
   ⟨G9, S5_9, {4}, ∅, g9_target_TCPlus2Identifies, g9_target_not_TCPlusIdentifies⟩⟩

private def g9ConfBDir (u v : Fin 6) : Bool :=
  (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) ||
  ((u == 1 || u == 2 || u == 3 || u == 4) && v == 5)

/-- **Confounded 6-Node ADMG `G9_confB`:** `A → B1, B2, C, D → E` **plus bidirected `B1 ↔ B2`**.
Vertices: `0 = A`, `1 = B1`, `2 = B2`, `3 = C`, `4 = D`, `5 = E`, latent `0 ↔ {1, 2}`. -/
def G9_confB : SemiMarkovianGraph (Fin 6) Unit where
  dir u v := g9ConfBDir u v = true
  decDir u v := inferInstanceAs (Decidable (g9ConfBDir u v = true))
  acyclic := by
    intro v h
    have hdir_lt : ∀ a b : Fin 6, g9ConfBDir a b = true → a.val < b.val := by
      intro a b hab
      simp only [g9ConfBDir, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hab
      rcases hab with ⟨rfl, h⟩ | ⟨h, rfl⟩ <;> rcases h with ((rfl | rfl) | rfl) | rfl <;> decide
    have hlt : ∀ u w : Fin 6, Relation.TransGen (fun a b => g9ConfBDir a b = true) u w → u.val < w.val := by
      intro u w hr; induction hr with
      | single hab => exact hdir_lt _ _ hab
      | tail _ hab ih => exact lt_trans ih (hdir_lt _ _ hab)
    exact lt_irrefl _ (hlt v v h)
  uChild₁ _ := 1
  uChild₂ _ := 2
  uChild_ne _ := by decide

/-- The 5-premise input set on confounded 6-node ADMG `G9_confB` (`B = {1, 2}` is a 2-node c-component!). -/
def S5_G9_confB : Finset (Finset (Fin 6) × Finset (Fin 6)) :=
  { ({1, 2, 3, 4}, {5}),
    ({5}, {0, 3, 4}),
    ({5}, {0, 1, 2, 4}),
    ({5}, {0, 1, 2, 3}),
    ({5}, {0, 3}) }

/-- **Confounded 6-Node ADMG `Block T3MCT` Witness (`g9_confB_target_TCPlus2Identifies`):**
Even with bidirected confounder `B1 ↔ B2` inside branch `B = {1, 2}`, `ADMG Block T3MCT`
identifies `P(E)` over ALL finite domains! -/
theorem g9_confB_target_TCPlus2Identifies : TCPlus2Identifies G9_confB S5_G9_confB {5} ∅ := by
  have h1 : TCPlus2Derivable G9_confB S5_G9_confB ({1, 2, 3, 4} : Finset (Fin 6)) ({0, 1, 2, 3, 4} : Finset (Fin 6)) := by
    have h := TCPlus2Derivable.input (G := G9_confB) (𝒟 := S5_G9_confB) (p := ({1, 2, 3, 4}, {5}))
      (by simp [S5_G9_confB]) (by decide)
    convert h using 1; decide
  have h2 : TCPlus2Derivable G9_confB S5_G9_confB ({5} : Finset (Fin 6)) ({1, 2, 5} : Finset (Fin 6)) := by
    have h := TCPlus2Derivable.input (G := G9_confB) (𝒟 := S5_G9_confB) (p := ({5}, {0, 3, 4}))
      (by simp [S5_G9_confB]) (by decide)
    convert h using 1; decide
  have h3 : TCPlus2Derivable G9_confB S5_G9_confB ({5} : Finset (Fin 6)) ({3, 5} : Finset (Fin 6)) := by
    have h := TCPlus2Derivable.input (G := G9_confB) (𝒟 := S5_G9_confB) (p := ({5}, {0, 1, 2, 4}))
      (by simp [S5_G9_confB]) (by decide)
    convert h using 1; decide
  have h4 : TCPlus2Derivable G9_confB S5_G9_confB ({5} : Finset (Fin 6)) ({4, 5} : Finset (Fin 6)) := by
    have h := TCPlus2Derivable.input (G := G9_confB) (𝒟 := S5_G9_confB) (p := ({5}, {0, 1, 2, 3}))
      (by simp [S5_G9_confB]) (by decide)
    convert h using 1; decide
  have h5 : TCPlus2Derivable G9_confB S5_G9_confB ({5} : Finset (Fin 6)) ({1, 2, 4, 5} : Finset (Fin 6)) := by
    have h := TCPlus2Derivable.input (G := G9_confB) (𝒟 := S5_G9_confB) (p := ({5}, {0, 3}))
      (by simp [S5_G9_confB]) (by decide)
    convert h using 1; decide
  have hncl : ∀ (S T : Finset (Fin 6)),
      ((1 ∉ S ∧ 2 ∉ S) ∨ (1 ∉ T ∧ 2 ∉ T)) → NoCrossLatent G9_confB S T := by
    intro S T h u ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩
    simp only [G9_confB] at hua hub
    rcases h with ⟨h1S, h2S⟩ | ⟨h1T, h2T⟩
    · rcases hua with rfl | rfl
      · exact h1S ha
      · exact h2S ha
    · rcases hub with rfl | rfl
      · exact h1T hb
      · exact h2T hb
  show TCPlus2Derivable G9_confB S5_G9_confB {5} (Finset.univ \ ∅)
  refine TCPlus2Derivable.blockT3MCT (A := {0}) (B := {1, 2}) (C := {3}) (D := {4})
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (hncl _ _ (Or.inl (by decide))) (hncl _ _ (Or.inl (by decide)))
    (hncl _ _ (Or.inl (by decide))) (hncl _ _ (Or.inl (by decide)))
    (hncl _ _ (Or.inr (by decide))) (hncl _ _ (Or.inr (by decide)))
    (hncl _ _ (Or.inl (by decide))) (hncl _ _ (Or.inr (by decide)))
    (hncl _ _ (Or.inl (by decide))) (hncl _ _ (Or.inl (by decide)))
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_
  · convert h1 using 1 <;> decide
  · convert h2 using 1; decide
  · convert h3 using 1; decide
  · convert h4 using 1; decide
  · convert h5 using 1; decide

theorem g9_confB_target_PGIdentifiable : PGIdentifiable G9_confB S5_G9_confB {5} ∅ :=
  g9_confB_target_TCPlus2Identifies.sound

end Calculi

/-! ### Part 4: Strict Incompleteness of `TCPlus2` at `n = 9` (`p = 3, k = 7`, `G_diamond7`) -/

section Separation9Node

private def gDiamond7Dir (u v : Fin 9) : Bool :=
  (u.val == 0 && 1 ≤ v.val && v.val ≤ 7) || (1 ≤ u.val && u.val ≤ 7 && v.val == 8)

/-- **9-Node 7-Branch Diamond DAG `G_diamond7` (`p = 3, k = 7`):**
Vertices: `0 = A`, `1..7 = B₀..B₆`, `8 = E`. Directed edges: `0 → 1..7`, `1..7 → 8`. -/
def G_diamond7 : SemiMarkovianGraph (Fin 9) Empty where
  dir u v := gDiamond7Dir u v = true
  decDir u v := inferInstanceAs (Decidable (gDiamond7Dir u v = true))
  acyclic := by
    intro v h
    have hlt : ∀ u w : Fin 9, Relation.TransGen (fun a b => gDiamond7Dir a b = true) u w → u.val < w.val := by
      intro u w hr; induction hr with
      | single hab =>
        simp only [gDiamond7Dir, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hab
        rcases hab with ⟨⟨h0, h1⟩, _⟩ | ⟨⟨_, h2⟩, h8⟩ <;> omega
      | tail _ hab ih =>
        simp only [gDiamond7Dir, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hab
        rcases hab with ⟨⟨h0, h1⟩, _⟩ | ⟨⟨_, h2⟩, h8⟩ <;> omega
    exact lt_irrefl _ (hlt v v h)
  uChild₁ u := u.elim
  uChild₂ u := u.elim
  uChild_ne u := u.elim

/-- The 7 branch vertices `{1, 2, 3, 4, 5, 6, 7} ⊆ Fin 9`. -/
def B7 : Finset (Fin 9) := {1, 2, 3, 4, 5, 6, 7}

/-- The 9 allowed active-branch subsets `ℱ_7 = {{1}, …, {7}, {1, 2, 3}, {4, 5, 6, 7}}`. -/
def F7 : Finset (Finset (Fin 9)) :=
  { {1}, {2}, {3}, {4}, {5}, {6}, {7}, {1, 2, 3}, {4, 5, 6, 7} }

/-- The 10-premise input set `S7_9` on `G_diamond7`: `K = P_E(B₀..B₆)` plus `X_S` for each `S ∈ F7`. -/
def S7_9 : Finset (Finset (Fin 9) × Finset (Fin 9)) :=
  insert (B7, {8}) (F7.image (fun S => ({8}, Finset.univ \ (S ∪ {8}))))

/-- **`G_diamond7` is `TCUniversal`-Identifiable (via `coprimeSwapPath 3`, 15-step swap)!** -/
theorem g_diamond7_target_TCUniversalIdentifies : TCUniversalIdentifies G_diamond7 S7_9 {8} ∅ := by
  let blk : Fin 7 → Finset (Fin 9) := fun i => {⟨i.val + 1, by omega⟩}
  have hBall : (Finset.univ : Finset (Fin 7)).biUnion blk = B7 := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, blk, Finset.mem_singleton, B7]
    fin_cases v <;> decide
  have hAUB7 : ({0} : Finset (Fin 9)) ∪ B7 = Finset.univ \ {8} := by decide
  have hAUBall : ({0} : Finset (Fin 9)) ∪ (Finset.univ : Finset (Fin 7)).biUnion blk =
      Finset.univ \ {8} := by rw [hBall, hAUB7]
  have hW : (Finset.univ \ (∅ : Finset (Fin 9))) \
      (({0} : Finset (Fin 9)) ∪ (Finset.univ : Finset (Fin 7)).biUnion blk) = {8} := by
    rw [hAUBall]; decide
  have hK : TCUniversalDerivable G_diamond7 S7_9
      ((Finset.univ : Finset (Fin 7)).biUnion blk)
      (({0} : Finset (Fin 9)) ∪ (Finset.univ : Finset (Fin 7)).biUnion blk) := by
    rw [hBall, hAUB7]
    exact TCUniversalDerivable.input (p := (B7, {8}))
      (Finset.mem_insert_self _ _) (by decide)
  have hX : ∀ S ∈ FCop 3, TCUniversalDerivable G_diamond7 S7_9 {8}
      (S.biUnion blk ∪ ((Finset.univ \ (∅ : Finset (Fin 9))) \
        (({0} : Finset (Fin 9)) ∪ (Finset.univ : Finset (Fin 7)).biUnion blk))) := by
    intro S hS
    rw [hW]
    have hSin : S.biUnion blk ∈ F7 := by
      simp only [FCop, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with ⟨i, rfl⟩ | rfl | rfl
      · fin_cases i <;> decide
      · decide
      · decide
    have hmem : ({8}, Finset.univ \ (S.biUnion blk ∪ {8})) ∈ S7_9 :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨S.biUnion blk, hSin, rfl⟩)
    have hdisj : Disjoint ({8} : Finset (Fin 9)) (Finset.univ \ (S.biUnion blk ∪ {8})) :=
      Finset.disjoint_left.mpr fun v hv1 hv2 => (Finset.mem_sdiff.mp hv2).2 (Finset.mem_union_right _ hv1)
    have h := TCUniversalDerivable.input (G := G_diamond7) (𝒟 := S7_9) hmem hdisj
    rwa [compl_compl'] at h
  show TCUniversalDerivable G_diamond7 S7_9 {8} (Finset.univ \ ∅)
  refine TCUniversalDerivable.swapProj (B := blk) (JCop 3) (FCop 3)
    (by rw [hW]) (by decide)
    (fun i => by simp [blk])
    (fun i => by fin_cases i <;> decide)
    (fun i j hne => by fin_cases i <;> fin_cases j <;> simp_all [blk])
    (fun _ u => u.elim) (fun u => u.elim) (fun _ _ _ u => u.elim) (fun _ u => u.elim)
    (fun i u hu a ha => by fin_cases i <;> simp_all [blk, G_diamond7, gDiamond7Dir])
    (fun w hw a ha => by rw [hW] at hw; simp_all [G_diamond7, gDiamond7Dir])
    (fun a ha w hw => by rw [hW] at hw; simp_all [G_diamond7, gDiamond7Dir])
    (fun i j _ u hu v hv => by fin_cases i <;> fin_cases j <;> simp_all [blk, G_diamond7, gDiamond7Dir])
    (fun i w hw u hu => by rw [hW] at hw; fin_cases i <;> simp_all [blk, G_diamond7, gDiamond7Dir])
    hK hX (coprimeSwapPath 3 (by omega))

/-- **`G_diamond7` is all-models `PGIdentifiable` from `S7_9`!** -/
theorem g_diamond7_target_PGIdentifiable : PGIdentifiable G_diamond7 S7_9 {8} ∅ :=
  g_diamond7_target_TCUniversalIdentifies.sound

/-- The 16-set `r3`/`hg`-closed extension `F7Ext` of `F7`:
`S ⊆ B7`, nonempty, and either `S = B7`, `{1,2,3} ⊆ S` with odd size, `S = {4,5,6,7}`, or `|S| = 1`. -/
def F7Ext (S : Finset (Fin 9)) : Prop :=
  S ⊆ B7 ∧ S.Nonempty ∧
    (({1, 2, 3} ⊆ S ∧ {4, 5, 6, 7} ⊆ S) ∨
     ({1, 2, 3} ⊆ S ∧ S.card % 2 = 1) ∨
     ({4, 5, 6, 7} ⊆ S ∧ S.card = 4) ∨
     S.card = 1)

/-- **3-Clause Inductive Invariant `Inv9` on `G_diamond7`:**
Every `TCPlus2`-derivable atom `(X, P)` from `S7_9` on `G_diamond7` satisfies (for `X' := X ∩ P`):
1. Trivial (`X ∩ P = ∅`), or
2. `K`-type (`0 ∉ X ∩ P ∧ 8 ∉ X ∩ P ∧ 0 ∈ P`), or
3. `X_S`-type (`X ∩ P = {8} ∧ 0 ∉ P ∧ F7Ext (P ∩ B7)`). -/
def Inv9 (X P : Finset (Fin 9)) : Prop :=
  X ∩ P = ∅ ∨ (0 ∉ X ∩ P ∧ 8 ∉ X ∩ P ∧ 0 ∈ P) ∨ (X ∩ P = {8} ∧ 0 ∉ P ∧ F7Ext (P ∩ B7))

private lemma F7_sub_B7 {S : Finset (Fin 9)} (hS : S ∈ F7) : S ⊆ B7 := by
  simp only [F7, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma F7_to_F7Ext {S : Finset (Fin 9)} (hS : S ∈ F7) : F7Ext S := by
  simp only [F7, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by decide, by decide, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (by decide)))
  · exact Or.inr (Or.inr (Or.inr (by decide)))
  · exact Or.inr (Or.inr (Or.inr (by decide)))
  · exact Or.inr (Or.inr (Or.inr (by decide)))
  · exact Or.inr (Or.inr (Or.inr (by decide)))
  · exact Or.inr (Or.inr (Or.inr (by decide)))
  · exact Or.inr (Or.inr (Or.inr (by decide)))
  · exact Or.inr (Or.inl ⟨by decide, by decide⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩))

private lemma B7_eq_union : B7 = ({1, 2, 3} : Finset (Fin 9)) ∪ {4, 5, 6, 7} := by decide

private lemma B7_card : B7.card = 7 := by decide

private lemma J123_disj_J4567 : Disjoint ({1, 2, 3} : Finset (Fin 9)) {4, 5, 6, 7} := by decide

private lemma mem_1_J123 : (1 : Fin 9) ∈ ({1, 2, 3} : Finset (Fin 9)) := by decide

private lemma notMem_1_J4567 : (1 : Fin 9) ∉ ({4, 5, 6, 7} : Finset (Fin 9)) := by decide

private lemma F7Ext_eq_B7 {S : Finset (Fin 9)} (hsub : S ⊆ B7)
    (h1 : ({1, 2, 3} : Finset (Fin 9)) ⊆ S) (h2 : ({4, 5, 6, 7} : Finset (Fin 9)) ⊆ S) :
    S = B7 :=
  Finset.Subset.antisymm hsub (by rw [B7_eq_union]; exact Finset.union_subset h1 h2)

private lemma F7Ext_eq_J4567 {S : Finset (Fin 9)}
    (h2 : ({4, 5, 6, 7} : Finset (Fin 9)) ⊆ S) (hc : S.card = 4) :
    S = {4, 5, 6, 7} :=
  (Finset.eq_of_subset_of_card_le h2 (by rw [hc]; decide)).symm

private lemma F7Ext_r3 {S₁ S₂ : Finset (Fin 9)}
    (h1 : F7Ext S₁) (h2 : F7Ext S₂) (h12 : F7Ext (S₁ ∩ S₂)) : F7Ext (S₁ ∪ S₂) := by
  refine ⟨Finset.union_subset h1.1 h2.1, h1.2.1.mono Finset.subset_union_left, ?_⟩
  have h12_ne : (S₁ ∩ S₂).Nonempty := h12.2.1
  -- Handle `S₁ = B7` or `S₂ = B7`
  rcases h1.2.2 with ⟨h1a, h1b⟩ | ⟨h1a, h1odd⟩ | ⟨h1b, h1c4⟩ | h1c1
  · exact Or.inl ⟨h1a.trans Finset.subset_union_left, h1b.trans Finset.subset_union_left⟩
  · rcases h2.2.2 with ⟨h2a, h2b⟩ | ⟨h2a, h2odd⟩ | ⟨h2b, h2c4⟩ | h2c1
    · exact Or.inl ⟨h2a.trans Finset.subset_union_right, h2b.trans Finset.subset_union_right⟩
    · -- Both contain `{1,2,3}` and have odd card; `S₁ ∩ S₂` contains `{1,2,3}` so also odd!
      have h12a : ({1, 2, 3} : Finset (Fin 9)) ⊆ S₁ ∩ S₂ := Finset.subset_inter h1a h2a
      have h12odd : (S₁ ∩ S₂).card % 2 = 1 := by
        rcases h12.2.2 with ⟨_, hb⟩ | ⟨_, hodd⟩ | ⟨hb, hc4⟩ | hc1
        · have heq := F7Ext_eq_B7 h12.1 h12a hb; rw [heq, B7_card]
        · exact hodd
        · have heq := F7Ext_eq_J4567 hb hc4
          rw [heq] at h12a; exact False.elim (notMem_1_J4567 (h12a mem_1_J123))
        · have := Finset.card_le_card h12a; have hc3 : ({1, 2, 3} : Finset (Fin 9)).card = 3 := by decide
          omega
      have hadd := Finset.card_union_add_card_inter S₁ S₂
      exact Or.inr (Or.inl ⟨h1a.trans Finset.subset_union_left, by omega⟩)
    · -- `S₁ ⊇ {1,2,3}` odd, `S₂ = {4,5,6,7}`
      have hS2eq := F7Ext_eq_J4567 h2b h2c4
      by_cases h1b : ({4, 5, 6, 7} : Finset (Fin 9)) ⊆ S₁
      · exact Or.inl ⟨h1a.trans Finset.subset_union_left, h1b.trans Finset.subset_union_left⟩
      · -- `S₁ ∩ {4,5,6,7}` is a proper subset of `{4,5,6,7}` with EVEN card (`|S₁| - 3`)!
        have hS1_eq : S₁ = {1, 2, 3} ∪ (S₁ ∩ {4, 5, 6, 7}) := by
          ext v; simp only [Finset.mem_union, Finset.mem_inter]
          constructor
          · intro hv
            have hvB := h1.1 hv; rw [B7_eq_union, Finset.mem_union] at hvB
            rcases hvB with hv1 | hv2
            · exact Or.inl hv1
            · exact Or.inr ⟨hv, hv2⟩
          · rintro (hv1 | ⟨hv, _⟩); exact h1a hv1; exact hv
        have hd : Disjoint ({1, 2, 3} : Finset (Fin 9)) (S₁ ∩ {4, 5, 6, 7}) :=
          J123_disj_J4567.mono le_rfl Finset.inter_subset_right
        have hcard1 : S₁.card = 3 + (S₁ ∩ {4, 5, 6, 7}).card := by
          conv_lhs => rw [hS1_eq]
          rw [Finset.card_union_of_disjoint hd]; rfl
        have h12even : (S₁ ∩ S₂).card % 2 = 0 := by rw [hS2eq]; omega
        have h12sub4 : S₁ ∩ S₂ ⊆ {4, 5, 6, 7} := by rw [hS2eq]; exact Finset.inter_subset_right
        rcases h12.2.2 with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨hb, hc4⟩ | hc1
        · exact False.elim (notMem_1_J4567 (h12sub4 (ha mem_1_J123)))
        · exact False.elim (notMem_1_J4567 (h12sub4 (ha mem_1_J123)))
        · exact absurd (hb.trans Finset.inter_subset_left) h1b
        · omega
    · -- `|S₂| = 1`: since `S₁ ∩ S₂` nonempty, `S₂ ⊆ S₁`, so `S₁ ∪ S₂ = S₁`!
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h2c1
      obtain ⟨y, hy⟩ := h12_ne
      have hyx : y = x := by rw [hx] at hy; exact Finset.mem_singleton.mp (Finset.mem_inter.mp hy).2
      have hS2sub : S₂ ⊆ S₁ := by rw [hx, Finset.singleton_subset_iff, ← hyx]; exact (Finset.mem_inter.mp hy).1
      rw [Finset.union_eq_left.mpr hS2sub]; exact Or.inr (Or.inl ⟨h1a, h1odd⟩)
  · have hS1eq := F7Ext_eq_J4567 h1b h1c4
    rcases h2.2.2 with ⟨h2a, h2b⟩ | ⟨h2a, h2odd⟩ | ⟨h2b, h2c4⟩ | h2c1
    · exact Or.inl ⟨h2a.trans Finset.subset_union_right, h2b.trans Finset.subset_union_right⟩
    · by_cases h2b : ({4, 5, 6, 7} : Finset (Fin 9)) ⊆ S₂
      · exact Or.inl ⟨h2a.trans Finset.subset_union_right, h2b.trans Finset.subset_union_right⟩
      · have hS2_eq : S₂ = {1, 2, 3} ∪ (S₂ ∩ {4, 5, 6, 7}) := by
          ext v; simp only [Finset.mem_union, Finset.mem_inter]
          constructor
          · intro hv
            have hvB := h2.1 hv; rw [B7_eq_union, Finset.mem_union] at hvB
            rcases hvB with hv1 | hv2
            · exact Or.inl hv1
            · exact Or.inr ⟨hv, hv2⟩
          · rintro (hv1 | ⟨hv, _⟩); exact h2a hv1; exact hv
        have hd : Disjoint ({1, 2, 3} : Finset (Fin 9)) (S₂ ∩ {4, 5, 6, 7}) :=
          J123_disj_J4567.mono le_rfl Finset.inter_subset_right
        have hcard2 : S₂.card = 3 + (S₂ ∩ {4, 5, 6, 7}).card := by
          conv_lhs => rw [hS2_eq]
          rw [Finset.card_union_of_disjoint hd]; rfl
        have h12even : (S₁ ∩ S₂).card % 2 = 0 := by rw [hS1eq, Finset.inter_comm]; omega
        have h12sub4 : S₁ ∩ S₂ ⊆ {4, 5, 6, 7} := by rw [hS1eq]; exact Finset.inter_subset_left
        rcases h12.2.2 with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨hb, _⟩ | hc1
        · exact False.elim (notMem_1_J4567 (h12sub4 (ha mem_1_J123)))
        · exact False.elim (notMem_1_J4567 (h12sub4 (ha mem_1_J123)))
        · exact absurd (hb.trans Finset.inter_subset_right) h2b
        · omega
    · have hS2eq := F7Ext_eq_J4567 h2b h2c4
      rw [hS1eq, hS2eq, Finset.union_idempotent]; exact Or.inr (Or.inr (Or.inl ⟨le_rfl, by decide⟩))
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h2c1
      obtain ⟨y, hy⟩ := h12_ne
      have hyx : y = x := by rw [hx] at hy; exact Finset.mem_singleton.mp (Finset.mem_inter.mp hy).2
      have hS2sub : S₂ ⊆ S₁ := by rw [hx, Finset.singleton_subset_iff, ← hyx]; exact (Finset.mem_inter.mp hy).1
      rw [Finset.union_eq_left.mpr hS2sub]; exact Or.inr (Or.inr (Or.inl ⟨h1b, h1c4⟩))
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1c1
    obtain ⟨y, hy⟩ := h12_ne
    have hyx : y = x := by rw [hx] at hy; exact Finset.mem_singleton.mp (Finset.mem_inter.mp hy).1
    have hS1sub : S₁ ⊆ S₂ := by rw [hx, Finset.singleton_subset_iff, ← hyx]; exact (Finset.mem_inter.mp hy).2
    rw [Finset.union_eq_right.mpr hS1sub]; exact h2.2.2

private lemma F7Ext_no_blockT3MCT {B C D : Finset (Fin 9)}
    (hB : F7Ext B) (hC : F7Ext C) (hD : F7Ext D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) :
    ¬ F7Ext (B ∪ D) := by
  intro hU
  have hBpos : 1 ≤ B.card := Finset.card_pos.mpr hB.2.1
  have hCpos : 1 ≤ C.card := Finset.card_pos.mpr hC.2.1
  have hDpos : 1 ≤ D.card := Finset.card_pos.mpr hD.2.1
  have hUcard : (B ∪ D).card = B.card + D.card := Finset.card_union_of_disjoint hBD
  have hUC_disj : Disjoint (B ∪ D) C := Finset.disjoint_union_left.mpr ⟨hBC, hCD.symm⟩
  have hUC_sub : (B ∪ D) ∪ C ⊆ B7 := Finset.union_subset hU.1 hC.1
  have htot : (B ∪ D).card + C.card ≤ 7 := by
    rw [← Finset.card_union_of_disjoint hUC_disj, ← B7_card]; exact Finset.card_le_card hUC_sub
  have hUle6 : (B ∪ D).card ≤ 6 := by omega
  rcases hU.2.2 with ⟨hUa, hUb⟩ | ⟨hUa, hUodd⟩ | ⟨hUb, hUc4⟩ | hUc1
  · have := F7Ext_eq_B7 hU.1 hUa hUb; rw [this, B7_card] at hUle6; omega
  · -- `{1, 2, 3} ⊆ B ∪ D`, `(B ∪ D).card` odd, `≤ 6` (so `3` or `5`)!
    rcases hB.2.2 with ⟨hBa, hBb⟩ | ⟨hBa, hBodd⟩ | ⟨hBb, hBc4⟩ | hBc1
    · have hBc7 : B.card = 7 := by rw [F7Ext_eq_B7 hB.1 hBa hBb, B7_card]
      omega
    · -- `{1, 2, 3} ⊆ B`, `B.card` odd (`≥ 3`), so `D` is disjoint from `{1, 2, 3}` and `D.card ≤ 3`!
      have hDle3 : D.card ≤ 3 := by
        have := Finset.card_le_card hBa; have hc3 : ({1, 2, 3} : Finset (Fin 9)).card = 3 := by decide
        omega
      rcases hD.2.2 with ⟨hDa, _⟩ | ⟨hDa, _⟩ | ⟨_, hDc4⟩ | hDc1
      · exact Finset.disjoint_left.mp hBD (hBa mem_1_J123) (hDa mem_1_J123)
      · exact Finset.disjoint_left.mp hBD (hBa mem_1_J123) (hDa mem_1_J123)
      · omega
      · omega
    · -- `B = {4, 5, 6, 7}` (`B.card = 4`), so `D.card ≤ 2`!
      have hBeq := F7Ext_eq_J4567 hBb hBc4
      have hDle2 : D.card ≤ 2 := by omega
      have h123_sub_D : ({1, 2, 3} : Finset (Fin 9)) ⊆ D := by
        intro v hv
        rcases Finset.mem_union.mp (hUa hv) with hvB | hvD
        · rw [hBeq] at hvB; exact absurd hvB (Finset.disjoint_left.mp J123_disj_J4567 hv)
        · exact hvD
      have := Finset.card_le_card h123_sub_D
      have hc3 : ({1, 2, 3} : Finset (Fin 9)).card = 3 := by decide
      omega
    · -- `B.card = 1`: symmetric case split on `D`!
      rcases hD.2.2 with ⟨hDa, hDb⟩ | ⟨hDa, hDodd⟩ | ⟨hDb, hDc4⟩ | hDc1
      · have hDc7 : D.card = 7 := by rw [F7Ext_eq_B7 hD.1 hDa hDb, B7_card]
        omega
      · omega
      · have hDeq := F7Ext_eq_J4567 hDb hDc4
        have h123_sub_B : ({1, 2, 3} : Finset (Fin 9)) ⊆ B := by
          intro v hv
          rcases Finset.mem_union.mp (hUa hv) with hvB | hvD
          · exact hvB
          · rw [hDeq] at hvD; exact absurd hvD (Finset.disjoint_left.mp J123_disj_J4567 hv)
        have := Finset.card_le_card h123_sub_B
        have hc3 : ({1, 2, 3} : Finset (Fin 9)).card = 3 := by decide
        omega
      · omega
  · -- `B ∪ D = {4, 5, 6, 7}` (`card = 4`): both `B, D` are proper subsets of `{4, 5, 6, 7}`!
    have hUeq := F7Ext_eq_J4567 hUb hUc4
    have hBsub4 : B ⊆ {4, 5, 6, 7} := Finset.subset_union_left.trans (by rw [hUeq])
    have hDsub4 : D ⊆ {4, 5, 6, 7} := Finset.subset_union_right.trans (by rw [hUeq])
    have hBc1 : B.card = 1 := by
      rcases hB.2.2 with ⟨hBa, _⟩ | ⟨hBa, _⟩ | ⟨_, hBc4⟩ | hc1
      · exact absurd (hBsub4 (hBa mem_1_J123)) notMem_1_J4567
      · exact absurd (hBsub4 (hBa mem_1_J123)) notMem_1_J4567
      · omega
      · exact hc1
    have hDc1 : D.card = 1 := by
      rcases hD.2.2 with ⟨hDa, _⟩ | ⟨hDa, _⟩ | ⟨_, hDc4⟩ | hc1
      · exact absurd (hDsub4 (hDa mem_1_J123)) notMem_1_J4567
      · exact absurd (hDsub4 (hDa mem_1_J123)) notMem_1_J4567
      · omega
      · exact hc1
    omega
  · omega

private lemma mem_B7_iff (v : Fin 9) : v ∈ B7 ↔ 1 ≤ v.val ∧ v.val ≤ 7 := by
  fin_cases v <;> decide

private lemma mem_B7_of_ne_0_8 {v : Fin 9} (h0 : v ≠ 0) (h8 : v ≠ 8) : v ∈ B7 := by
  rw [mem_B7_iff]
  have hv := v.isLt
  have h0' : v.val ≠ 0 := fun h => h0 (Fin.ext h)
  have h8' : v.val ≠ 8 := fun h => h8 (Fin.ext h)
  omega

private lemma zero_notMem_inter_of_Inv9 {X P : Finset (Fin 9)} (h : Inv9 X P) :
    (0 : Fin 9) ∉ X ∩ P := by
  rcases h with h1 | ⟨h0, _, _⟩ | ⟨h3, _, _⟩
  · rw [h1]; simp
  · exact h0
  · rw [h3]; decide

private lemma mem_openIdx_iff' {X P S : Finset (Fin 9)} {v : Fin 9} :
    v ∈ openIdx G_diamond7 X P S ↔ v ∈ S ∧ (v ∈ X ∨ ∃ w ∈ P \ S, G_diamond7.dir v w) := by
  simp [openIdx, paSet]

private lemma openIdx_sub_S {X P S : Finset (Fin 9)} : openIdx G_diamond7 X P S ⊆ S :=
  fun _ hv => (mem_openIdx_iff'.mp hv).1

private lemma openIdx_inter_self {X P S : Finset (Fin 9)} :
    openIdx G_diamond7 X P S ∩ S = openIdx G_diamond7 X P S :=
  Finset.inter_eq_left.mpr openIdx_sub_S

private lemma zero_notMem_openIdx_of_Inv9 {X P S : Finset (Fin 9)}
    (h : Inv9 (openIdx G_diamond7 X P S) S) : (0 : Fin 9) ∉ openIdx G_diamond7 X P S := by
  have := zero_notMem_inter_of_Inv9 h
  rwa [openIdx_inter_self] at this

private lemma inv9_dir_0_of_B7 {b : Fin 9} (hb : b ∈ B7) : G_diamond7.dir 0 b := by
  have := (mem_B7_iff b).mp hb
  simp [G_diamond7, gDiamond7Dir, this.1, this.2]

private lemma inv9_dir_B7_8 {b : Fin 9} (hb : b ∈ B7) : G_diamond7.dir b 8 := by
  have := (mem_B7_iff b).mp hb
  simp [G_diamond7, gDiamond7Dir, this.1, this.2]

private lemma mem_openIdx_of_mem {X P S : Finset (Fin 9)} {v : Fin 9}
    (hvX : v ∈ X) (hvS : v ∈ S) : v ∈ openIdx G_diamond7 X P S :=
  mem_openIdx_iff'.mpr ⟨hvS, Or.inl hvX⟩

private lemma mem_openIdx_of_dir {X P S : Finset (Fin 9)} {v w : Fin 9}
    (hvS : v ∈ S) (hwP : w ∈ P) (hwNotS : w ∉ S) (hdir : G_diamond7.dir v w) :
    v ∈ openIdx G_diamond7 X P S :=
  mem_openIdx_iff'.mpr ⟨hvS, Or.inr ⟨w, Finset.mem_sdiff.mpr ⟨hwP, hwNotS⟩, hdir⟩⟩

private lemma openIdx_sub_of_r4 {X S₁ S₂ : Finset (Fin 9)}
    (h12 : ∀ v ∈ S₁, ∀ w ∈ S₂, G_diamond7.dir w v → w ∈ X) :
    openIdx G_diamond7 X (S₁ ∪ S₂) S₂ ⊆ X ∩ S₂ := by
  intro w hw
  rcases mem_openIdx_iff'.mp hw with ⟨hwS2, hwX | ⟨v, hv, hdir⟩⟩
  · exact Finset.mem_inter.mpr ⟨hwX, hwS2⟩
  · have hvS1 : v ∈ S₁ := (Finset.mem_union.mp (Finset.mem_sdiff.mp hv).1).resolve_right (Finset.mem_sdiff.mp hv).2
    exact Finset.mem_inter.mpr ⟨h12 v hvS1 w hwS2 hdir, hwS2⟩

private lemma ancIn_G_diamond7_8 {P : Finset (Fin 9)} (h8 : (8 : Fin 9) ∈ P) (h0 : (0 : Fin 9) ∉ P) :
    G_diamond7.ancIn P {8} = (P ∩ B7) ∪ {8} := by
  ext v; rw [G_diamond7.mem_ancIn_iff]
  simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_union]
  constructor
  · rintro ⟨y, ⟨rfl, _⟩, hvP, _⟩
    by_cases hv8 : v = 8
    · exact Or.inr hv8
    · have hvNot0 : v ≠ 0 := fun h => h0 (h ▸ hvP)
      have hvB7 : v ∈ B7 := mem_B7_of_ne_0_8 hvNot0 hv8
      exact Or.inl ⟨hvP, hvB7⟩
  · rintro (⟨hvP, hvB7⟩ | rfl)
    · exact ⟨8, ⟨rfl, h8⟩, hvP, Relation.ReflTransGen.single ⟨hvP, h8, inv9_dir_B7_8 hvB7⟩⟩
    · exact ⟨8, ⟨rfl, h8⟩, h8, Relation.ReflTransGen.refl⟩

private lemma mem_interToU_iff' {A B : Finset (Fin 9)} {v : Fin 9} :
    v ∈ interToU G_diamond7 A B ↔ v ∈ A ∧ ∃ w ∈ B, G_diamond7.dir v w := by
  simp [interToU]

private lemma exists_mem_of_flip_all {ι : Type} [Fintype ι] [DecidableEq ι]
    {𝒥 : Finset (Finset ι)}
    (hr : Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true))
    (i : ι) : ∃ J ∈ 𝒥, i ∈ J := by
  by_contra h
  push Not at h
  have hinv : ∀ f, Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) f → f i = false := by
    intro f hf
    induction hf with
    | refl => rfl
    | @tail b c _ hstep ih =>
      rcases hstep with ⟨J, _, hJ, _, hc⟩
      rw [hc]; simp [flipOn, h J hJ, ih]
  exact Bool.false_ne_true (hinv (fun _ => true) hr).symm

/-- Modular cardinality invariant for `hg` (`FlipStep`) when every branch-touching `J ∈ 𝒥` contains `i₈`. -/
private lemma flipStep_wcard_mod {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : ι → Finset (Fin 9)} (hP : BlockPartition G_diamond7 S)
    {𝒥 : Finset (Finset ι)} {i₈ : ι} (m : ℕ)
    (hJ_prop : ∀ J ∈ 𝒥, (i₈ ∉ J → Disjoint (J.biUnion S) B7) ∧
      (i₈ ∈ J → ((J.biUnion S) ∩ B7).card % m = 1 % m))
    (hr : Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true)) :
    ((Finset.univ.biUnion S) ∩ B7).card % m = 1 % m := by
  let wcard : (ι → Bool) → ℕ := fun f =>
    (((Finset.univ.filter (fun i : ι => f i = true)).biUnion S) ∩ B7).card + (if f i₈ then 0 else 1)
  have hstep : ∀ f f', FlipStep (· ∈ 𝒥) f f' → wcard f % m = wcard f' % m := by
    intro f f' ⟨J, bval, hJ, hconst, hf'⟩
    by_cases hi8 : i₈ ∈ J
    · have hk : ((J.biUnion S) ∩ B7).card % m = 1 % m := (hJ_prop J hJ).2 hi8
      have hdisj_blk : ∀ (A B : Finset ι), Disjoint A B → Disjoint (A.biUnion S) (B.biUnion S) := by
        intro A B hAB
        exact Finset.disjoint_left.mpr fun v hvA hvB => by
          rcases Finset.mem_biUnion.mp hvA with ⟨a, ha, hva⟩
          rcases Finset.mem_biUnion.mp hvB with ⟨b, hb, hvb⟩
          exact Finset.disjoint_left.mp
            (hP.disj a b (fun h => Finset.disjoint_left.mp hAB ha (h ▸ hb))) hva hvb
      cases hval : f i₈
      · have hbf : bval = false := (hconst i₈ hi8).symm.trans hval
        have hJfalse : ∀ i ∈ J, f i = false := fun i hi => (hconst i hi).trans hbf
        have hfilt' : Finset.univ.filter (fun i : ι => f' i = true) =
            Finset.univ.filter (fun i : ι => f i = true) ∪ J := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          rw [hf']; unfold flipOn
          by_cases hi : i ∈ J
          · simp [hi, hJfalse i hi]
          · simp [hi]
        have hd : Disjoint (Finset.univ.filter (fun i : ι => f i = true)) J :=
          Finset.disjoint_left.mpr fun i hi1 hi2 => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1
            rw [hJfalse i hi2] at hi1; exact Bool.false_ne_true hi1
        have hbiU : ((Finset.univ.filter (fun i : ι => f' i = true)).biUnion S) ∩ B7 =
            (((Finset.univ.filter (fun i : ι => f i = true)).biUnion S) ∩ B7) ∪ ((J.biUnion S) ∩ B7) := by
          rw [hfilt', Finset.union_biUnion, Finset.union_inter_distrib_right]
        have hdB : Disjoint (((Finset.univ.filter (fun i : ι => f i = true)).biUnion S) ∩ B7) ((J.biUnion S) ∩ B7) :=
          (hdisj_blk _ _ hd).mono Finset.inter_subset_left Finset.inter_subset_left
        have hfi8' : f' i₈ = true := by rw [hf']; simp [flipOn, hi8, hval]
        simp only [wcard, hbiU, Finset.card_union_of_disjoint hdB, hval, hfi8',
          Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [Nat.add_mod, Nat.add_mod _ (((J.biUnion S) ∩ B7).card), hk]
      · have hbt : bval = true := (hconst i₈ hi8).symm.trans hval
        have hJtrue : ∀ i ∈ J, f i = true := fun i hi => (hconst i hi).trans hbt
        have hfilt : Finset.univ.filter (fun i : ι => f i = true) =
            Finset.univ.filter (fun i : ι => f' i = true) ∪ J := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          rw [hf']; unfold flipOn
          by_cases hi : i ∈ J
          · simp [hi, hJtrue i hi]
          · simp [hi]
        have hd : Disjoint (Finset.univ.filter (fun i : ι => f' i = true)) J :=
          Finset.disjoint_left.mpr fun i hi1 hi2 => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1
            rw [hf'] at hi1; simp [flipOn, hi2, hJtrue i hi2] at hi1
        have hbiU : ((Finset.univ.filter (fun i : ι => f i = true)).biUnion S) ∩ B7 =
            (((Finset.univ.filter (fun i : ι => f' i = true)).biUnion S) ∩ B7) ∪ ((J.biUnion S) ∩ B7) := by
          rw [hfilt, Finset.union_biUnion, Finset.union_inter_distrib_right]
        have hdB : Disjoint (((Finset.univ.filter (fun i : ι => f' i = true)).biUnion S) ∩ B7) ((J.biUnion S) ∩ B7) :=
          (hdisj_blk _ _ hd).mono Finset.inter_subset_left Finset.inter_subset_left
        have hfi8' : f' i₈ = false := by rw [hf']; simp [flipOn, hi8, hval]
        simp only [wcard, hbiU, Finset.card_union_of_disjoint hdB, hval, hfi8',
          Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [Nat.add_mod, Nat.add_mod _ 1, hk]
    · have hdisjB : Disjoint (J.biUnion S) B7 := (hJ_prop J hJ).1 hi8
      have hfi8' : f' i₈ = f i₈ := by rw [hf']; simp [flipOn, hi8]
      have hEq : ((Finset.univ.filter (fun i : ι => f' i = true)).biUnion S) ∩ B7 =
          ((Finset.univ.filter (fun i : ι => f i = true)).biUnion S) ∩ B7 := by
        ext v; simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨i, hfi', hvi⟩, hvB⟩
          have hiNotJ : i ∉ J := fun hiJ =>
            Finset.disjoint_left.mp hdisjB (Finset.mem_biUnion.mpr ⟨i, hiJ, hvi⟩) hvB
          rw [hf'] at hfi'; simp [flipOn, hiNotJ] at hfi'
          exact ⟨⟨i, hfi', hvi⟩, hvB⟩
        · rintro ⟨⟨i, hfi, hvi⟩, hvB⟩
          have hiNotJ : i ∉ J := fun hiJ =>
            Finset.disjoint_left.mp hdisjB (Finset.mem_biUnion.mpr ⟨i, hiJ, hvi⟩) hvB
          exact ⟨⟨i, by rw [hf']; simp [flipOn, hiNotJ, hfi], hvi⟩, hvB⟩
      simp only [wcard, hEq, hfi8']
  have hreach_gen : ∀ f, Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) f →
      wcard (fun _ => false) % m = wcard f % m := by
    intro f hf
    induction hf with
    | refl => rfl
    | tail _ hs ih => exact ih.trans (hstep _ _ hs)
  have hreach : wcard (fun _ => false) % m = wcard (fun _ => true) % m := hreach_gen _ hr
  have hstart : wcard (fun _ => false) = 1 := by simp [wcard]
  have hend : wcard (fun _ => true) = ((Finset.univ.biUnion S) ∩ B7).card := by simp [wcard]
  rw [hstart, hend] at hreach
  exact hreach.symm

private lemma mem_latProjBlock_iff' {L X' : Finset (Fin 9)} {v : Fin 9} :
    v ∈ latProjBlock G_diamond7 L X' ↔ v ∈ X' ∨ (v ∈ L ∧ ∃ c ∈ X', reachVia G_diamond7 L v c) := by
  simp [latProjBlock]

set_option maxHeartbeats 600000 in
/-- **Inductive Closure Theorem (`TCPlus2Derivable_preserves_Inv9`):**
Every atom derivable by `TCPlus2` (`TC + ADMG Gen-MCT + ADMG Block T3MCT`) from `S7_9` on
`G_diamond7` satisfies `Inv9`! -/
theorem TCPlus2Derivable_preserves_Inv9 {X P : Finset (Fin 9)}
    (h : TCPlus2Derivable G_diamond7 S7_9 X P) : Inv9 X P := by
  induction h with
  | @input p hp hdisj =>
    have hsub : p.1 ⊆ Finset.univ \ p.2 := fun v hv =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisj hv⟩
    have hinter : p.1 ∩ (Finset.univ \ p.2) = p.1 := Finset.inter_eq_left.mpr hsub
    simp only [S7_9, Finset.mem_insert, Finset.mem_image] at hp
    rcases hp with rfl | ⟨S, hSF, rfl⟩
    · exact Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)
    · refine Or.inr (Or.inr ⟨by rw [hinter], ?_, ?_⟩)
      · rw [compl_compl']; intro h0
        simp only [Finset.mem_union, Finset.mem_singleton] at h0
        rcases h0 with h0S | h08
        · exact (by decide : (0 : Fin 9) ∉ B7) (F7_sub_B7 hSF h0S)
        · exact (by decide : (0 : Fin 9) ≠ 8) h08
      · rw [compl_compl']
        have hEq : (S ∪ {8}) ∩ B7 = S := by
          ext v; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro ⟨hS | rfl, hvB⟩
            · exact hS
            · exact absurd hvB (by decide)
          · intro hvS; exact ⟨Or.inl hvS, F7_sub_B7 hSF hvS⟩
        rw [hEq]; exact F7_to_F7Ext hSF
  | empty P => exact Or.inl (by simp)
  | @canon_down X P hXP _ ih =>
    have hXsubA : X ⊆ G_diamond7.ancIn P X := fun v hv => by
      rw [G_diamond7.mem_ancIn_iff]
      exact ⟨v, Finset.mem_inter.mpr ⟨hv, hXP hv⟩, hXP hv, Relation.ReflTransGen.refl⟩
    have hinterP : X ∩ P = X := Finset.inter_eq_left.mpr hXP
    have hinterA : X ∩ G_diamond7.ancIn P X = X := Finset.inter_eq_left.mpr hXsubA
    simp only [Inv9, hinterP] at ih
    simp only [Inv9, hinterA]
    rcases ih with rfl | ⟨h0X, h8X, h0P⟩ | ⟨rfl, h0P, hPB⟩
    · exact Or.inl rfl
    · by_cases hemp : X = ∅
      · exact Or.inl hemp
      · obtain ⟨b, hbX⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hbP : b ∈ P := hXP hbX
        have hbB7 : b ∈ B7 := by
          have hne0 : b ≠ 0 := fun h => h0X (h ▸ hbX)
          have hne8 : b ≠ 8 := fun h => h8X (h ▸ hbX)
          exact mem_B7_of_ne_0_8 hne0 hne8
        have h0anc : (0 : Fin 9) ∈ G_diamond7.ancIn P X := by
          rw [G_diamond7.mem_ancIn_iff]
          exact ⟨b, Finset.mem_inter.mpr ⟨hbX, hbP⟩, h0P,
            Relation.ReflTransGen.single ⟨h0P, hbP, inv9_dir_0_of_B7 hbB7⟩⟩
        exact Or.inr (Or.inl ⟨h0X, h8X, h0anc⟩)
    · have h8P : (8 : Fin 9) ∈ P := hXP (Finset.mem_singleton_self 8)
      rw [ancIn_G_diamond7_8 h8P h0P]
      refine Or.inr (Or.inr ⟨rfl, by simp [h0P], ?_⟩)
      have hEq : ((P ∩ B7) ∪ {8}) ∩ B7 = P ∩ B7 := by
        ext v; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨h1, h2⟩ | rfl, hvB⟩; exact ⟨h1, h2⟩; exact absurd hvB (by decide)
        · rintro ⟨h1, h2⟩; exact ⟨Or.inl ⟨h1, h2⟩, h2⟩
      rw [hEq]; exact hPB
  | @canon_up X P hXP _ ih =>
    have hXsubA : X ⊆ G_diamond7.ancIn P X := fun v hv => by
      rw [G_diamond7.mem_ancIn_iff]
      exact ⟨v, Finset.mem_inter.mpr ⟨hv, hXP hv⟩, hXP hv, Relation.ReflTransGen.refl⟩
    have hinterP : X ∩ P = X := Finset.inter_eq_left.mpr hXP
    have hinterA : X ∩ G_diamond7.ancIn P X = X := Finset.inter_eq_left.mpr hXsubA
    simp only [Inv9, hinterA] at ih
    simp only [Inv9, hinterP]
    rcases ih with rfl | ⟨h0X, h8X, h0anc⟩ | ⟨rfl, h0anc, hPB⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨h0X, h8X, G_diamond7.ancIn_subset P X h0anc⟩)
    · have h8P : (8 : Fin 9) ∈ P := hXP (Finset.mem_singleton_self 8)
      have h0notP : (0 : Fin 9) ∉ P := by
        intro h0P
        obtain ⟨b, hb⟩ := hPB.2.1
        have hbP : b ∈ P := G_diamond7.ancIn_subset P {8} (Finset.mem_inter.mp hb).1
        have hbB7 : b ∈ B7 := (Finset.mem_inter.mp hb).2
        apply h0anc
        rw [G_diamond7.mem_ancIn_iff]
        exact ⟨8, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self 8, h8P⟩, h0P,
          Relation.ReflTransGen.head ⟨h0P, hbP, inv9_dir_0_of_B7 hbB7⟩
            (Relation.ReflTransGen.single ⟨hbP, h8P, inv9_dir_B7_8 hbB7⟩)⟩
      rw [ancIn_G_diamond7_8 h8P h0notP] at hPB
      have hEq : ((P ∩ B7) ∪ {8}) ∩ B7 = P ∩ B7 := by
        ext v; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨h1, h2⟩ | rfl, hvB⟩; exact ⟨h1, h2⟩; exact absurd hvB (by decide)
        · rintro ⟨h1, h2⟩; exact ⟨Or.inl ⟨h1, h2⟩, h2⟩
      rw [hEq] at hPB
      exact Or.inr (Or.inr ⟨rfl, h0notP, hPB⟩)
  | @r1 X P X' hXP hX'X _ ih =>
    have hinterP : X ∩ P = X := Finset.inter_eq_left.mpr hXP
    have hinterP' : X' ∩ P = X' := Finset.inter_eq_left.mpr (hX'X.trans hXP)
    simp only [Inv9, hinterP] at ih
    simp only [Inv9, hinterP']
    rcases ih with rfl | ⟨h0X, h8X, h0P⟩ | ⟨rfl, h0P, hPB⟩
    · exact Or.inl (Finset.subset_empty.mp hX'X)
    · exact Or.inr (Or.inl ⟨fun h => h0X (hX'X h), fun h => h8X (hX'X h), h0P⟩)
    · rcases Finset.subset_singleton_iff.mp hX'X with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨rfl, h0P, hPB⟩)
  | @r2 X P C hXP hanc _ ih =>
    set X' := PGIDHorizon.latProjCCompOfSet G_diamond7 (P \ X) X C
    have hX'sub : X' ⊆ X := PGIDHorizon.latProjCCompOfSet_subset G_diamond7 (P \ X) X C
    have hX'subBlk : X' ⊆ latProjBlock G_diamond7 (P \ X) X' := Finset.subset_union_left
    have hinterP : X ∩ P = X := Finset.inter_eq_left.mpr hXP
    have hinterBlk : X' ∩ latProjBlock G_diamond7 (P \ X) X' = X' :=
      Finset.inter_eq_left.mpr hX'subBlk
    simp only [Inv9, hinterP] at ih
    simp only [Inv9, hinterBlk]
    rcases ih with rfl | ⟨h0X, h8X, h0P⟩ | ⟨rfl, h0P, hPB⟩
    · exact Or.inl (Finset.subset_empty.mp hX'sub)
    · by_cases hemp : X' = ∅
      · exact Or.inl hemp
      · obtain ⟨b, hbX'⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hbX : b ∈ X := hX'sub hbX'
        have hbB7 : b ∈ B7 := by
          have hne0 : b ≠ 0 := fun h => h0X (h ▸ hbX)
          have hne8 : b ≠ 8 := fun h => h8X (h ▸ hbX)
          exact mem_B7_of_ne_0_8 hne0 hne8
        have h0inBlock : (0 : Fin 9) ∈ latProjBlock G_diamond7 (P \ X) X' :=
          mem_latProjBlock_iff'.mpr (Or.inr ⟨Finset.mem_sdiff.mpr ⟨h0P, h0X⟩,
            b, hbX', Relation.ReflTransGen.single ⟨Finset.mem_sdiff.mpr ⟨h0P, h0X⟩, inv9_dir_0_of_B7 hbB7⟩⟩)
        exact Or.inr (Or.inl ⟨fun h => h0X (hX'sub h), fun h => h8X (hX'sub h), h0inBlock⟩)
    · rcases Finset.subset_singleton_iff.mp hX'sub with hE | h8
      · exact Or.inl hE
      · refine Or.inr (Or.inr ⟨h8, ?_, ?_⟩)
        · intro h0in
          have hsub : latProjBlock G_diamond7 (P \ {8}) X' ⊆ P := by
            intro v hv
            rcases mem_latProjBlock_iff'.mp hv with hvX' | ⟨hvL, _⟩
            · exact hXP (hX'sub hvX')
            · exact (Finset.mem_sdiff.mp hvL).1
          exact h0P (hsub h0in)
        · have hBlkEq : latProjBlock G_diamond7 (P \ {8}) X' ∩ B7 = P ∩ B7 := by
            ext v; simp only [Finset.mem_inter]
            constructor
            · rintro ⟨hv, hvB⟩
              rcases mem_latProjBlock_iff'.mp hv with hvX' | ⟨hvL, _⟩
              · exact ⟨hXP (hX'sub hvX'), hvB⟩
              · exact ⟨(Finset.mem_sdiff.mp hvL).1, hvB⟩
            · rintro ⟨hvP, hvB⟩
              refine ⟨?_, hvB⟩
              have hvNot8 : v ≠ 8 := fun h => (by decide : (8 : Fin 9) ∉ B7) (h ▸ hvB)
              have hvPX : v ∈ P \ {8} := Finset.mem_sdiff.mpr ⟨hvP, Finset.notMem_singleton.mpr hvNot8⟩
              refine mem_latProjBlock_iff'.mpr (Or.inr ⟨hvPX, 8, ?_, ?_⟩)
              · rw [h8]; exact Finset.mem_singleton_self 8
              · exact Relation.ReflTransGen.single ⟨hvPX, inv9_dir_B7_8 hvB⟩
          rw [hBlkEq]; exact hPB
  | @r4 X S₁ S₂ hdisj _ h12 h21 _ _ ihT _ =>
    have hsub : openIdx G_diamond7 X (S₁ ∪ S₂) S₂ ⊆ X ∩ S₂ := openIdx_sub_of_r4 h12
    have hsubU : X ∩ S₂ ⊆ X ∩ (S₁ ∪ S₂) :=
      Finset.inter_subset_inter_left Finset.subset_union_right
    simp only [Inv9, openIdx_inter_self]
    rcases ihT with hE | ⟨h0X, h8X, h0U⟩ | ⟨h8U, h0U, hUB⟩
    · exact Or.inl (Finset.subset_empty.mp ((hsub.trans hsubU).trans (by rw [hE])))
    · by_cases hemp : openIdx G_diamond7 X (S₁ ∪ S₂) S₂ = ∅
      · exact Or.inl hemp
      · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hbXU : b ∈ X ∩ (S₁ ∪ S₂) := hsubU (hsub hb)
        have hbS2 : b ∈ S₂ := (Finset.mem_inter.mp (hsub hb)).2
        have hbB7 : b ∈ B7 := by
          have hne0 : b ≠ 0 := fun h => h0X (h ▸ hbXU)
          have hne8 : b ≠ 8 := fun h => h8X (h ▸ hbXU)
          exact mem_B7_of_ne_0_8 hne0 hne8
        have h0S2 : (0 : Fin 9) ∈ S₂ := by
          rcases Finset.mem_union.mp h0U with h0S1 | h0S2
          · have h0X' : (0 : Fin 9) ∈ X := h21 b hbS2 0 h0S1 (inv9_dir_0_of_B7 hbB7)
            exact absurd (Finset.mem_inter.mpr ⟨h0X', h0U⟩) h0X
          · exact h0S2
        exact Or.inr (Or.inl ⟨fun h => h0X (hsubU (hsub h)),
          fun h => h8X (hsubU (hsub h)), h0S2⟩)
    · by_cases h8S2 : (8 : Fin 9) ∈ S₂
      · have h8X : (8 : Fin 9) ∈ X := (Finset.mem_inter.mp (by rw [h8U]; exact Finset.mem_singleton_self 8)).1
        have hopenEq : openIdx G_diamond7 X (S₁ ∪ S₂) S₂ = {8} := by
          apply Finset.Subset.antisymm
          · exact (hsub.trans hsubU).trans (by rw [h8U])
          · exact Finset.singleton_subset_iff.mpr (mem_openIdx_of_mem h8X h8S2)
        have h0NotS2 : (0 : Fin 9) ∉ S₂ := fun h => h0U (Finset.mem_union_right _ h)
        have hS1B : ∀ b ∈ S₁, b ∉ B7 := fun b hbS1 hbB => by
          have hbX : b ∈ X := h21 8 h8S2 b hbS1 (inv9_dir_B7_8 hbB)
          have hbIn : b ∈ X ∩ (S₁ ∪ S₂) := Finset.mem_inter.mpr ⟨hbX, Finset.mem_union_left _ hbS1⟩
          rw [h8U, Finset.mem_singleton] at hbIn
          exact (by decide : (8 : Fin 9) ∉ B7) (hbIn ▸ hbB)
        have hS2B : S₂ ∩ B7 = (S₁ ∪ S₂) ∩ B7 := by
          ext v; simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
          · rintro ⟨h1 | h1, h2⟩
            · exact absurd h2 (hS1B v h1)
            · exact ⟨h1, h2⟩
        rw [hopenEq, hS2B]
        exact Or.inr (Or.inr ⟨rfl, h0NotS2, hUB⟩)
      · have hE : openIdx G_diamond7 X (S₁ ∪ S₂) S₂ = ∅ := by
          apply Finset.subset_empty.mp
          intro v hv
          have hvU : v ∈ X ∩ (S₁ ∪ S₂) := hsubU (hsub hv)
          rw [h8U, Finset.mem_singleton] at hvU
          exact absurd (hvU ▸ (Finset.mem_inter.mp (hsub hv)).2) h8S2
        exact Or.inl hE
  | @r3 A Mid L X hAM hAL hML _ _ _ _ _ _ ih1 ih2 ih3 =>
    set P := A ∪ Mid ∪ L
    have h0NotXP : (0 : Fin 9) ∉ X ∩ P := by
      intro h0
      have ⟨h0X, h0P⟩ := Finset.mem_inter.mp h0
      rcases Finset.mem_union.mp h0P with h0AM | h0L
      · exact zero_notMem_openIdx_of_Inv9 ih1 (mem_openIdx_of_mem h0X h0AM)
      · exact zero_notMem_openIdx_of_Inv9 ih2 (mem_openIdx_of_mem h0X (Finset.mem_union_right _ h0L))
    by_cases hE : X ∩ P = ∅
    · exact Or.inl hE
    · by_cases h8XP : (8 : Fin 9) ∈ X ∩ P
      · have ⟨h8X, h8P⟩ := Finset.mem_inter.mp h8XP
        have hsym : ∀ (S₁ S₂ : Finset (Fin 9)), S₁ ∪ S₂ = P → S₁ ∩ S₂ = Mid → (8 : Fin 9) ∈ S₁ →
            Inv9 (openIdx G_diamond7 X P S₁) S₁ →
            Inv9 (openIdx G_diamond7 X P S₂) S₂ →
            Inv9 (openIdx G_diamond7 X P Mid) Mid → Inv9 X P := by
          intro S₁ S₂ hU hInter h8S1 ihS1 ihS2 ihMid
          have h8open1 : (8 : Fin 9) ∈ openIdx G_diamond7 X P S₁ := mem_openIdx_of_mem h8X h8S1
          simp only [Inv9, openIdx_inter_self] at ihS1 ihS2 ihMid
          have ⟨hopen1_eq, h0NotS1, hS1B⟩ :
              openIdx G_diamond7 X P S₁ = {8} ∧ (0 : Fin 9) ∉ S₁ ∧ F7Ext (S₁ ∩ B7) := by
            rcases ihS1 with h | ⟨_, h8', _⟩ | h3
            · rw [h] at h8open1; simp at h8open1
            · exact absurd h8open1 h8'
            · exact h3
          -- First: `0 ∉ S₂`!
          have h0NotS2 : (0 : Fin 9) ∉ S₂ := by
            intro h0S2
            obtain ⟨b, hb⟩ := hS1B.2.1
            have hbS1 : b ∈ S₁ := (Finset.mem_inter.mp hb).1
            have hbB7 : b ∈ B7 := (Finset.mem_inter.mp hb).2
            by_cases hbS2 : b ∈ S₂
            · by_cases h8S2 : (8 : Fin 9) ∈ S₂
              · have h8open2 : (8 : Fin 9) ∈ openIdx G_diamond7 X P S₂ := mem_openIdx_of_mem h8X h8S2
                rcases ihS2 with h | ⟨_, h8', _⟩ | ⟨_, h0', _⟩
                · rw [h] at h8open2; simp at h8open2
                · exact absurd h8open2 h8'
                · exact h0' h0S2
              · have hbMid : b ∈ Mid := hInter ▸ Finset.mem_inter.mpr ⟨hbS1, hbS2⟩
                have h8NotMid : (8 : Fin 9) ∉ Mid := fun h => h8S2 (Finset.mem_inter.mp (hInter.symm ▸ h)).2
                have hbopenM : b ∈ openIdx G_diamond7 X P Mid :=
                  mem_openIdx_of_dir hbMid h8P h8NotMid (inv9_dir_B7_8 hbB7)
                have hne8 : b ≠ 8 := fun h => (by decide : (8 : Fin 9) ∉ B7) (h ▸ hbB7)
                rcases ihMid with h | ⟨_, _, h0M⟩ | ⟨h3, _, _⟩
                · rw [h] at hbopenM; simp at hbopenM
                · exact h0NotS1 (Finset.mem_inter.mp (hInter.symm ▸ h0M)).1
                · rw [h3, Finset.mem_singleton] at hbopenM; exact absurd hbopenM hne8
            · have hbP : b ∈ P := hU ▸ Finset.mem_union_left _ hbS1
              have h0o2 : (0 : Fin 9) ∈ openIdx G_diamond7 X P S₂ :=
                mem_openIdx_of_dir h0S2 hbP hbS2 (inv9_dir_0_of_B7 hbB7)
              rcases ihS2 with h | ⟨h0', _, _⟩ | ⟨h3, _, _⟩
              · rw [h] at h0o2; simp at h0o2
              · exact h0' h0o2
              · rw [h3, Finset.mem_singleton] at h0o2; exact absurd h0o2 (by decide)
          have h0NotP : (0 : Fin 9) ∉ P := by
            rw [← hU, Finset.mem_union]; push_neg; exact ⟨h0NotS1, h0NotS2⟩
          -- Second: Check `8 ∈ S₂` vs `8 ∉ S₂`!
          by_cases h8S2 : (8 : Fin 9) ∈ S₂
          · have h8Mid : (8 : Fin 9) ∈ Mid := hInter ▸ Finset.mem_inter.mpr ⟨h8S1, h8S2⟩
            have h8o2 : (8 : Fin 9) ∈ openIdx G_diamond7 X P S₂ := mem_openIdx_of_mem h8X h8S2
            have h8oM : (8 : Fin 9) ∈ openIdx G_diamond7 X P Mid := mem_openIdx_of_mem h8X h8Mid
            have ⟨hopen2_eq, _, hS2B⟩ :
                openIdx G_diamond7 X P S₂ = {8} ∧ (0 : Fin 9) ∉ S₂ ∧ F7Ext (S₂ ∩ B7) := by
              rcases ihS2 with h | ⟨_, h8', _⟩ | h3
              · rw [h] at h8o2; simp at h8o2
              · exact absurd h8o2 h8'
              · exact h3
            have ⟨_, _, hMidB⟩ :
                openIdx G_diamond7 X P Mid = {8} ∧ (0 : Fin 9) ∉ Mid ∧ F7Ext (Mid ∩ B7) := by
              rcases ihMid with h | ⟨_, h8', _⟩ | h3
              · rw [h] at h8oM; simp at h8oM
              · exact absurd h8oM h8'
              · exact h3
            have hInterB : (S₁ ∩ B7) ∩ (S₂ ∩ B7) = Mid ∩ B7 := by
              rw [← hInter]; ext v; simp only [Finset.mem_inter]; tauto
            have hUnionB : P ∩ B7 = (S₁ ∩ B7) ∪ (S₂ ∩ B7) := by
              rw [← hU, Finset.union_inter_distrib_right]
            have hXP_eq : X ∩ P = {8} := by
              apply Finset.Subset.antisymm
              · intro v hv
                have ⟨hvX, hvP⟩ := Finset.mem_inter.mp hv
                rw [← hU, Finset.mem_union] at hvP
                rcases hvP with hv1 | hv2
                · have := mem_openIdx_of_mem (P := P) hvX hv1; rwa [hopen1_eq] at this
                · have := mem_openIdx_of_mem (P := P) hvX hv2; rwa [hopen2_eq] at this
              · exact Finset.singleton_subset_iff.mpr h8XP
            exact Or.inr (Or.inr ⟨hXP_eq, h0NotP,
              by rw [hUnionB]; exact F7Ext_r3 hS1B hS2B (by rwa [hInterB])⟩)
          · -- `8 ∉ S₂`: then `S₂ ∩ B7 = ∅` (else `b → 8` puts `b ∈ openIdx S₂` → `0 ∈ S₂`, contradiction!)
            have hS2_noB : ∀ b ∈ S₂, b ∉ B7 := fun b hbS2 hbB => by
              have hbo : b ∈ openIdx G_diamond7 X P S₂ := mem_openIdx_of_dir hbS2 h8P h8S2 (inv9_dir_B7_8 hbB)
              have hne8 : b ≠ 8 := fun h => (by decide : (8 : Fin 9) ∉ B7) (h ▸ hbB)
              rcases ihS2 with h | ⟨_, _, h0'⟩ | ⟨h3, _, _⟩
              · rw [h] at hbo; simp at hbo
              · exact h0NotS2 h0'
              · rw [h3, Finset.mem_singleton] at hbo; exact absurd hbo hne8
            have hPB_eq : P ∩ B7 = S₁ ∩ B7 := by
              rw [← hU, Finset.union_inter_distrib_right]
              ext v; simp only [Finset.mem_union, Finset.mem_inter]
              constructor
              · rintro (h1 | ⟨hv2, hvB⟩); exact h1; exact absurd hvB (hS2_noB v hv2)
              · exact Or.inl
            have hXP_eq : X ∩ P = {8} := by
              apply Finset.Subset.antisymm
              · intro v hv
                have ⟨hvX, hvP⟩ := Finset.mem_inter.mp hv
                rw [← hU, Finset.mem_union] at hvP
                rcases hvP with hv1 | hv2
                · have := mem_openIdx_of_mem (P := P) hvX hv1; rwa [hopen1_eq] at this
                · have hvNot0 : v ≠ 0 := fun h => h0NotS2 (h ▸ hv2)
                  have hvNot8 : v ≠ 8 := fun h => h8S2 (h ▸ hv2)
                  have hvB : v ∈ B7 := mem_B7_of_ne_0_8 hvNot0 hvNot8
                  exact absurd hvB (hS2_noB v hv2)
              · exact Finset.singleton_subset_iff.mpr h8XP
            exact Or.inr (Or.inr ⟨hXP_eq, h0NotP, by rw [hPB_eq]; exact hS1B⟩)
        have hInter1 : (A ∪ Mid) ∩ (Mid ∪ L) = Mid := by
          ext v; simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hA | hM, hM' | hL⟩
            · exact hM'
            · exact absurd hL (Finset.disjoint_left.mp hAL hA)
            · exact hM
            · exact hM
          · intro hM; exact ⟨Or.inr hM, Or.inl hM⟩
        have hU1 : (A ∪ Mid) ∪ (Mid ∪ L) = P := by
          ext v; simp only [P, Finset.mem_union]; tauto
        rcases Finset.mem_union.mp h8P with h8AM | h8L
        · exact hsym (A ∪ Mid) (Mid ∪ L) hU1 hInter1 h8AM ih1 ih2 ih3
        · exact hsym (Mid ∪ L) (A ∪ Mid) (by rw [Finset.union_comm, hU1])
            (by rw [Finset.inter_comm, hInter1]) (Finset.mem_union_right _ h8L) ih2 ih1 ih3
      · obtain ⟨b, hbXP⟩ := Finset.nonempty_iff_ne_empty.mpr hE
        have ⟨hbX, hbP⟩ := Finset.mem_inter.mp hbXP
        have hbne8 : b ≠ 8 := fun h => h8XP (h ▸ hbXP)
        have h0P : (0 : Fin 9) ∈ P := by
          rcases Finset.mem_union.mp hbP with hbAM | hbL
          · have hbo : b ∈ openIdx G_diamond7 X P (A ∪ Mid) := mem_openIdx_of_mem hbX hbAM
            simp only [Inv9, openIdx_inter_self] at ih1
            rcases ih1 with h | ⟨_, _, h0⟩ | ⟨h3, _, _⟩
            · rw [h] at hbo; simp at hbo
            · exact Finset.mem_union_left _ h0
            · rw [h3, Finset.mem_singleton] at hbo; exact absurd hbo hbne8
          · have hbo : b ∈ openIdx G_diamond7 X P (Mid ∪ L) :=
              mem_openIdx_of_mem hbX (Finset.mem_union_right _ hbL)
            simp only [Inv9, openIdx_inter_self] at ih2
            rcases ih2 with h | ⟨_, _, h0⟩ | ⟨h3, _, _⟩
            · rw [h] at hbo; simp at hbo
            · rcases Finset.mem_union.mp h0 with h0M | h0L
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ h0M)
              · exact Finset.mem_union_right _ h0L
            · rw [h3, Finset.mem_singleton] at hbo; exact absurd hbo hbne8
        exact Or.inr (Or.inl ⟨h0NotXP, h8XP, h0P⟩)
  | @hg ι _ _ S X 𝒥 hP _ hr ih =>
    set P := Finset.univ.biUnion S
    have h0NotXP : (0 : Fin 9) ∉ X ∩ P := by
      intro h0
      have ⟨h0X, h0P⟩ := Finset.mem_inter.mp h0
      obtain ⟨i₀, _, h0Si⟩ := Finset.mem_biUnion.mp h0P
      obtain ⟨J, hJ, hi₀J⟩ := exists_mem_of_flip_all hr i₀
      exact zero_notMem_openIdx_of_Inv9 (ih J hJ)
        (mem_openIdx_of_mem h0X (Finset.mem_biUnion.mpr ⟨i₀, hi₀J, h0Si⟩))
    by_cases hE : X ∩ P = ∅
    · exact Or.inl hE
    · by_cases h8XP : (8 : Fin 9) ∈ X ∩ P
      · have ⟨h8X, h8P⟩ := Finset.mem_inter.mp h8XP
        obtain ⟨i₈, _, h8Si⟩ := Finset.mem_biUnion.mp h8P
        let Bidx : Finset ι := Finset.univ.filter (fun i : ι => (S i ∩ B7).Nonempty)
        -- Step 1: Rule out `0 ∈ P` using our 2-branch `FlipStep` invariant `InvHG`!
        have h0NotP : (0 : Fin 9) ∉ P := by
          intro h0P
          obtain ⟨i₀, _, h0Si⟩ := Finset.mem_biUnion.mp h0P
          have hJ8_prop : ∀ J ∈ 𝒥, i₈ ∈ J → i₀ ∉ J ∧ (J ∩ Bidx).Nonempty := by
            intro J hJ hi8J
            have h8o : (8 : Fin 9) ∈ openIdx G_diamond7 X P (J.biUnion S) :=
              mem_openIdx_of_mem h8X (Finset.mem_biUnion.mpr ⟨i₈, hi8J, h8Si⟩)
            have ihJ := ih J hJ
            simp only [Inv9, openIdx_inter_self] at ihJ
            rcases ihJ with h | ⟨_, h8', _⟩ | ⟨_, h0notJ, hJB⟩
            · rw [h] at h8o; simp at h8o
            · exact absurd h8o h8'
            · refine ⟨fun hi0J => h0notJ (Finset.mem_biUnion.mpr ⟨i₀, hi0J, h0Si⟩), ?_⟩
              obtain ⟨b, hb⟩ := hJB.2.1
              obtain ⟨i, hiJ, hbi⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hb).1
              exact ⟨i, Finset.mem_inter.mpr ⟨hiJ, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, b, Finset.mem_inter.mpr ⟨hbi, (Finset.mem_inter.mp hb).2⟩⟩⟩⟩
          have hJ0_prop : ∀ J ∈ 𝒥, i₀ ∈ J → i₈ ∉ J ∧ Bidx ⊆ J := by
            intro J hJ hi0J
            refine ⟨fun hi8J => (hJ8_prop J hJ hi8J).1 hi0J, fun i hiB => ?_⟩
            by_contra hiNotJ
            obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hiB).2
            have hbSi : b ∈ S i := (Finset.mem_inter.mp hb).1
            have hbB7 : b ∈ B7 := (Finset.mem_inter.mp hb).2
            have hbNotJ : b ∉ J.biUnion S := by
              intro hbJ
              obtain ⟨j, hjJ, hbj⟩ := Finset.mem_biUnion.mp hbJ
              have hji : j ≠ i := fun h => hiNotJ (h ▸ hjJ)
              exact Finset.disjoint_left.mp (hP.disj j i hji) hbj hbSi
            have h0inJ : (0 : Fin 9) ∈ J.biUnion S := Finset.mem_biUnion.mpr ⟨i₀, hi0J, h0Si⟩
            have hbP : b ∈ P := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hbSi⟩
            exact zero_notMem_openIdx_of_Inv9 (ih J hJ)
              (mem_openIdx_of_dir h0inJ hbP hbNotJ (inv9_dir_0_of_B7 hbB7))
          have hJneither : ∀ J ∈ 𝒥, i₀ ∉ J → i₈ ∉ J → Disjoint J Bidx := by
            intro J hJ hi0 hi8
            refine Finset.disjoint_left.mpr fun i hiJ hiB => ?_
            obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hiB).2
            have hbSi : b ∈ S i := (Finset.mem_inter.mp hb).1
            have hbB7 : b ∈ B7 := (Finset.mem_inter.mp hb).2
            have h8NotJ : (8 : Fin 9) ∉ J.biUnion S := by
              intro h8J
              obtain ⟨j, hjJ, h8j⟩ := Finset.mem_biUnion.mp h8J
              have hji : j ≠ i₈ := fun h => hi8 (h ▸ hjJ)
              exact Finset.disjoint_left.mp (hP.disj j i₈ hji) h8j h8Si
            have hbo : b ∈ openIdx G_diamond7 X P (J.biUnion S) :=
              mem_openIdx_of_dir (Finset.mem_biUnion.mpr ⟨i, hiJ, hbSi⟩) h8P h8NotJ (inv9_dir_B7_8 hbB7)
            have hne8 : b ≠ 8 := fun h => (by decide : (8 : Fin 9) ∉ B7) (h ▸ hbB7)
            have ihJ := ih J hJ
            simp only [Inv9, openIdx_inter_self] at ihJ
            rcases ihJ with h | ⟨_, _, h0J⟩ | ⟨h3, _, _⟩
            · rw [h] at hbo; simp at hbo
            · obtain ⟨j, hjJ, h0j⟩ := Finset.mem_biUnion.mp h0J
              have hji : j ≠ i₀ := fun h => hi0 (h ▸ hjJ)
              exact Finset.disjoint_left.mp (hP.disj j i₀ hji) h0j h0Si
            · rw [h3, Finset.mem_singleton] at hbo; exact absurd hbo hne8
          let InvHG : (ι → Bool) → Prop := fun f =>
            (f i₀ = false ∧ (f i₈ = true → ∃ i ∈ Bidx, f i = true)) ∨
            (f i₀ = true ∧ f i₈ = false ∧ ∀ i ∈ Bidx, f i = true)
          have hpres : ∀ f, Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) f → InvHG f := by
            intro f hf
            induction hf with
            | refl => exact Or.inl ⟨rfl, fun h => absurd h Bool.false_ne_true⟩
            | @tail f f' _ hstep ihf =>
              rcases hstep with ⟨J, bval, hJ, hconst, hf'⟩
              by_cases hi0 : i₀ ∈ J
              · obtain ⟨hi8, hBsub⟩ := hJ0_prop J hJ hi0
                rcases ihf with ⟨hf0, hf8⟩ | ⟨hf0, hf8, _⟩
                · have hbf : bval = false := (hconst i₀ hi0).symm.trans hf0
                  have hBallF : ∀ i ∈ Bidx, f i = false := fun i hi => (hconst i (hBsub hi)).trans hbf
                  have hf8F : f i₈ = false := by
                    cases h : f i₈
                    · rfl
                    · obtain ⟨i, hiB, hfi⟩ := hf8 h
                      rw [hBallF i hiB] at hfi; exact absurd hfi Bool.false_ne_true
                  refine Or.inr ⟨?_, ?_, ?_⟩
                  · rw [hf']; simp [flipOn, hi0, hf0]
                  · rw [hf']; simp [flipOn, hi8, hf8F]
                  · intro i hiB; rw [hf']; simp [flipOn, hBsub hiB, hBallF i hiB]
                · refine Or.inl ⟨?_, fun h => ?_⟩
                  · rw [hf']; simp [flipOn, hi0, hf0]
                  · rw [hf'] at h; simp [flipOn, hi8, hf8] at h
              · by_cases hi8 : i₈ ∈ J
                · obtain ⟨_, ⟨ib, hib⟩⟩ := hJ8_prop J hJ hi8
                  have hibJ : ib ∈ J := (Finset.mem_inter.mp hib).1
                  have hibB : ib ∈ Bidx := (Finset.mem_inter.mp hib).2
                  rcases ihf with ⟨hf0, _⟩ | ⟨_, hf8, hBallT⟩
                  · refine Or.inl ⟨by rw [hf']; simp [flipOn, hi0, hf0], fun h => ?_⟩
                    have hf8F : f i₈ = false := by
                      rw [hf'] at h; simp only [flipOn, hi8, ↓reduceIte, Bool.not_eq_true'] at h; exact h
                    have hbf : bval = false := (hconst i₈ hi8).symm.trans hf8F
                    have hfibF : f ib = false := (hconst ib hibJ).trans hbf
                    exact ⟨ib, hibB, by rw [hf']; simp [flipOn, hibJ, hfibF]⟩
                  · have hbf : bval = false := (hconst i₈ hi8).symm.trans hf8
                    have := (hconst ib hibJ).trans hbf
                    rw [hBallT ib hibB] at this; exact absurd this.symm Bool.false_ne_true
                · have hd := hJneither J hJ hi0 hi8
                  have hsame0 : f' i₀ = f i₀ := by rw [hf']; simp [flipOn, hi0]
                  have hsame8 : f' i₈ = f i₈ := by rw [hf']; simp [flipOn, hi8]
                  have hsameB : ∀ i ∈ Bidx, f' i = f i := fun i hiB => by
                    rw [hf']; simp [flipOn, Finset.disjoint_right.mp hd hiB]
                  rcases ihf with ⟨hf0, hf8⟩ | ⟨hf0, hf8, hBall⟩
                  · exact Or.inl ⟨hsame0.trans hf0, fun h => by
                      obtain ⟨i, hiB, hfi⟩ := hf8 (hsame8.symm.trans h)
                      exact ⟨i, hiB, (hsameB i hiB).trans hfi⟩⟩
                  · exact Or.inr ⟨hsame0.trans hf0, hsame8.trans hf8, fun i hiB => (hsameB i hiB).trans (hBall i hiB)⟩
          rcases hpres (fun _ => true) hr with ⟨h, _⟩ | ⟨_, h, _⟩ <;> exact Bool.false_ne_true h.symm
        -- Step 2: Now `0 ∉ P`! So every `J ∈ 𝒥` is Clause 1 (`openIdx = ∅`) or Clause 3 (`i₈ ∈ J`, `F7Ext`)!
        have hJ_cls : ∀ J ∈ 𝒥,
            (i₈ ∉ J → Disjoint (J.biUnion S) B7 ∧ Disjoint X (J.biUnion S)) ∧
            (i₈ ∈ J → openIdx G_diamond7 X P (J.biUnion S) = {8} ∧ F7Ext ((J.biUnion S) ∩ B7)) := by
          intro J hJ
          have ihJ := ih J hJ
          simp only [Inv9, openIdx_inter_self] at ihJ
          have h0notJ : (0 : Fin 9) ∉ J.biUnion S := fun h => h0NotP (Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J) h)
          constructor
          · intro hi8
            have h8notJ : (8 : Fin 9) ∉ J.biUnion S := fun h8J => by
              obtain ⟨j, hjJ, h8j⟩ := Finset.mem_biUnion.mp h8J
              exact Finset.disjoint_left.mp (hP.disj j i₈ (fun h => hi8 (h ▸ hjJ))) h8j h8Si
            have hopenE : openIdx G_diamond7 X P (J.biUnion S) = ∅ := by
              rcases ihJ with hE | ⟨_, _, h0J⟩ | ⟨h3, _, _⟩
              · exact hE
              · exact absurd h0J h0notJ
              · exfalso
                have h8in : (8 : Fin 9) ∈ openIdx G_diamond7 X P (J.biUnion S) := by rw [h3]; simp
                exact h8notJ (openIdx_sub_S h8in)
            refine ⟨Finset.disjoint_left.mpr fun b hbJ hbB => ?_,
              Finset.disjoint_left.mpr fun v hvX hvJ => ?_⟩
            · have := mem_openIdx_of_dir (X := X) hbJ h8P h8notJ (inv9_dir_B7_8 hbB)
              rw [hopenE] at this; simp at this
            · have := mem_openIdx_of_mem (P := P) hvX hvJ
              rw [hopenE] at this; simp at this
          · intro hi8
            have h8o : (8 : Fin 9) ∈ openIdx G_diamond7 X P (J.biUnion S) :=
              mem_openIdx_of_mem h8X (Finset.mem_biUnion.mpr ⟨i₈, hi8, h8Si⟩)
            rcases ihJ with hE | ⟨_, h8', _⟩ | ⟨h3, _, hJB⟩
            · rw [hE] at h8o; simp at h8o
            · exact absurd h8o h8'
            · exact ⟨h3, hJB⟩
        -- Step 3: Prove `X ∩ P = {8}`!
        have hXP_eq : X ∩ P = {8} := by
          apply Finset.Subset.antisymm
          · intro v hv
            have ⟨hvX, hvP⟩ := Finset.mem_inter.mp hv
            obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvP
            obtain ⟨J, hJ, hiJ⟩ := exists_mem_of_flip_all hr i
            have hvJ : v ∈ J.biUnion S := Finset.mem_biUnion.mpr ⟨i, hiJ, hvi⟩
            by_cases hi8 : i₈ ∈ J
            · have := mem_openIdx_of_mem (P := P) hvX hvJ
              rw [(hJ_cls J hJ).2 hi8 |>.1] at this; exact this
            · exact absurd hvJ (Finset.disjoint_left.mp ((hJ_cls J hJ).1 hi8).2 hvX)
          · exact Finset.singleton_subset_iff.mpr h8XP
        -- Step 4: Prove `F7Ext (P ∩ B7)` via our 3 modular invariants (`m = 0, 2, 3`)!
        have hPB_nonempty : (P ∩ B7).Nonempty := by
          obtain ⟨J, hJ, hi8⟩ := exists_mem_of_flip_all hr i₈
          obtain ⟨b, hb⟩ := ((hJ_cls J hJ).2 hi8).2.2.1
          exact ⟨b, Finset.mem_inter.mpr ⟨Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J)
            (Finset.mem_inter.mp hb).1, (Finset.mem_inter.mp hb).2⟩⟩
        have hPB_ext : F7Ext (P ∩ B7) := by
          refine ⟨Finset.inter_subset_right, hPB_nonempty, ?_⟩
          by_cases h123 : ({1, 2, 3} : Finset (Fin 9)) ⊆ P ∩ B7
          · by_cases h4567 : ({4, 5, 6, 7} : Finset (Fin 9)) ⊆ P ∩ B7
            · exact Or.inl ⟨h123, h4567⟩
            · refine Or.inr (Or.inl ⟨h123, ?_⟩)
              refine flipStep_wcard_mod hP (i₈ := i₈) 2 (fun J hJ => ⟨fun hi8 => ((hJ_cls J hJ).1 hi8).1, fun hi8 => ?_⟩) hr
              have hJB := ((hJ_cls J hJ).2 hi8).2
              have hJsub : (J.biUnion S) ∩ B7 ⊆ P ∩ B7 :=
                Finset.inter_subset_inter_right (Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J))
              rcases hJB.2.2 with ⟨_, hb⟩ | ⟨_, hodd⟩ | ⟨hb, _⟩ | hc1
              · exact absurd (hb.trans hJsub) h4567
              · exact hodd
              · exact absurd (hb.trans hJsub) h4567
              · rw [hc1]
          · by_cases h4567 : ({4, 5, 6, 7} : Finset (Fin 9)) ⊆ P ∩ B7
            · refine Or.inr (Or.inr (Or.inl ⟨h4567, ?_⟩))
              have hmod3 : (P ∩ B7).card % 3 = 1 :=
                flipStep_wcard_mod hP (i₈ := i₈) 3 (fun J hJ => ⟨fun hi8 => ((hJ_cls J hJ).1 hi8).1, fun hi8 => ?_⟩) hr
              · have hge4 : 4 ≤ (P ∩ B7).card := by
                  have hle := Finset.card_le_card h4567
                  have hc4 : ({4, 5, 6, 7} : Finset (Fin 9)).card = 4 := by decide
                  rw [hc4] at hle; exact hle
                have hlt7 : (P ∩ B7).card < 7 := by
                  have hss : P ∩ B7 ⊂ B7 := Finset.ssubset_iff_subset_ne.mpr
                    ⟨Finset.inter_subset_right, fun heq => h123 (by rw [heq]; decide)⟩
                  rw [← B7_card]; exact Finset.card_lt_card hss
                omega
              · have hJB := ((hJ_cls J hJ).2 hi8).2
                have hJsub : (J.biUnion S) ∩ B7 ⊆ P ∩ B7 :=
                  Finset.inter_subset_inter_right (Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J))
                rcases hJB.2.2 with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨_, hc4⟩ | hc1
                · exact absurd (ha.trans hJsub) h123
                · exact absurd (ha.trans hJsub) h123
                · rw [hc4]
                · rw [hc1]
            · refine Or.inr (Or.inr (Or.inr ?_))
              have hmod0 := flipStep_wcard_mod hP (i₈ := i₈) 0 (fun J hJ => ⟨fun hi8 => ((hJ_cls J hJ).1 hi8).1, fun hi8 => ?_⟩) hr
              · simpa using hmod0
              · have hJB := ((hJ_cls J hJ).2 hi8).2
                have hJsub : (J.biUnion S) ∩ B7 ⊆ P ∩ B7 :=
                  Finset.inter_subset_inter_right (Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J))
                rcases hJB.2.2 with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨hb, _⟩ | hc1
                · exact absurd (ha.trans hJsub) h123
                · exact absurd (ha.trans hJsub) h123
                · exact absurd (hb.trans hJsub) h4567
                · rw [hc1]
        exact Or.inr (Or.inr ⟨hXP_eq, h0NotP, hPB_ext⟩)
      · -- Case `8 ∉ X ∩ P`, `X ∩ P ≠ ∅`!
        obtain ⟨b, hbXP⟩ := Finset.nonempty_iff_ne_empty.mpr hE
        have ⟨hbX, hbP⟩ := Finset.mem_inter.mp hbXP
        have hbne8 : b ≠ 8 := fun h => h8XP (h ▸ hbXP)
        obtain ⟨i, _, hbi⟩ := Finset.mem_biUnion.mp hbP
        obtain ⟨J, hJ, hiJ⟩ := exists_mem_of_flip_all hr i
        have hbo : b ∈ openIdx G_diamond7 X P (J.biUnion S) :=
          mem_openIdx_of_mem hbX (Finset.mem_biUnion.mpr ⟨i, hiJ, hbi⟩)
        have ihJ := ih J hJ
        simp only [Inv9, openIdx_inter_self] at ihJ
        rcases ihJ with h | ⟨_, _, h0J⟩ | ⟨h3, _, _⟩
        · rw [h] at hbo; simp at hbo
        · exact Or.inr (Or.inl ⟨h0NotXP, h8XP,
            Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J) h0J⟩)
        · rw [h3, Finset.mem_singleton] at hbo; exact absurd hbo hbne8
  | @genMCT X_T P_T L M R S hX hL hM hR hLM hLR hMR _ _ _ _ _ _
      hS hMX hnoLR hnoRL hnoML hnoRM hnoMW _ _ _ _ _ _ _ ihY ihX ihZ ihK =>
    have hinterT : X_T ∩ P_T = X_T := Finset.inter_eq_left.mpr hX
    have hXK_sub : X_T ∪ interToU G_diamond7 L M ∪ S ⊆ P_T \ M := by
      intro v hv
      rcases Finset.mem_union.mp hv with hv1 | hvS
      · rcases Finset.mem_union.mp hv1 with hvX | hvLM
        · exact Finset.mem_sdiff.mpr ⟨hX hvX, Finset.disjoint_right.mp hMX hvX⟩
        · have hvL := (mem_interToU_iff'.mp hvLM).1
          exact Finset.mem_sdiff.mpr ⟨hL hvL, Finset.disjoint_left.mp hLM hvL⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.sdiff_subset (hS hvS),
          fun hvM => (Finset.mem_sdiff.mp (hS hvS)).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hvM))⟩
    have hinterK : (X_T ∪ interToU G_diamond7 L M ∪ S) ∩ (P_T \ M) = X_T ∪ interToU G_diamond7 L M ∪ S :=
      Finset.inter_eq_left.mpr hXK_sub
    have hXY_sub : (interToU G_diamond7 L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪ interToU G_diamond7 M R ⊆ L ∪ M := by
      intro v hv
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · rcases Finset.mem_union.mp hv1 with h1 | h2
        · exact Finset.mem_union_left _ (mem_interToU_iff'.mp h1).1
        · exact Finset.mem_union_left _ (Finset.mem_inter.mp h2).1
      · exact Finset.mem_union_right _ (mem_interToU_iff'.mp hv2).1
    have hXX_sub : interToU G_diamond7 R (P_T \ (L ∪ M ∪ R)) ∪ (R ∩ X_T) ⊆ M ∪ R := by
      intro v hv
      rcases Finset.mem_union.mp hv with h1 | h2
      · exact Finset.mem_union_right _ (mem_interToU_iff'.mp h1).1
      · exact Finset.mem_union_right _ (Finset.mem_inter.mp h2).1
    simp only [Inv9, hinterT]
    simp only [Inv9, hinterK] at ihK
    simp only [Inv9, Finset.inter_eq_left.mpr hXY_sub] at ihY
    simp only [Inv9, Finset.inter_eq_left.mpr hXX_sub] at ihX
    by_cases hE : X_T = ∅
    · exact Or.inl hE
    · by_cases h8X : (8 : Fin 9) ∈ X_T
      · have h8K : (8 : Fin 9) ∈ X_T ∪ interToU G_diamond7 L M ∪ S :=
          Finset.mem_union_left _ (Finset.mem_union_left _ h8X)
        rcases ihK with hK_E | ⟨_, h8notK, _⟩ | ⟨hK_eq, h0notPM, hK_ext⟩
        · rw [hK_E] at h8K; simp at h8K
        · exact absurd h8K h8notK
        · have hXT_eq : X_T = {8} := by
            apply Finset.Subset.antisymm
            · intro v hv; rw [← hK_eq]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hv)
            · exact Finset.singleton_subset_iff.mpr h8X
          -- First: `0 ∉ M` (hence `0 ∉ P_T`)!
          have h0notM : (0 : Fin 9) ∉ M := by
            intro h0M
            obtain ⟨b, hb⟩ := hK_ext.2.1
            have hbPM : b ∈ P_T \ M := (Finset.mem_inter.mp hb).1
            have hbB7 : b ∈ B7 := (Finset.mem_inter.mp hb).2
            have hbP : b ∈ P_T := (Finset.mem_sdiff.mp hbPM).1
            have hbNotM : b ∉ M := (Finset.mem_sdiff.mp hbPM).2
            have hbR : b ∈ R := by
              by_contra hbNotR
              by_cases hbL : b ∈ L
              · exact hnoML 0 h0M b hbL (inv9_dir_0_of_B7 hbB7)
              · exact hnoMW 0 h0M b (Finset.mem_sdiff.mpr ⟨hbP, by simp [hbL, hbNotM, hbNotR]⟩)
                  (inv9_dir_0_of_B7 hbB7)
            -- Now `0 ∈ M`, `b ∈ R`, `0 → b` → `0 ∈ interToU M R ⊆ X(Y)` — impossible!
            have h0Y : (0 : Fin 9) ∈ (interToU G_diamond7 L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪
                interToU G_diamond7 M R :=
              Finset.mem_union_right _ (mem_interToU_iff'.mpr ⟨h0M, b, hbR, inv9_dir_0_of_B7 hbB7⟩)
            rcases ihY with h | ⟨h0', _, _⟩ | ⟨h3, _, _⟩
            · rw [h] at h0Y; simp at h0Y
            · exact h0' h0Y
            · rw [h3, Finset.mem_singleton] at h0Y; exact absurd h0Y (by decide)
          have h0notPT : (0 : Fin 9) ∉ P_T := fun h0P =>
            h0notPM (Finset.mem_sdiff.mpr ⟨h0P, h0notM⟩)
          -- Second: `M ∩ B7 = ∅` (so `P_T ∩ B7 = (P_T \ M) ∩ B7`)!
          have hM_noB : ∀ b ∈ M, b ∉ B7 := fun b hbM hbB => by
            have h8P : (8 : Fin 9) ∈ P_T := hX h8X
            have h8NotM : (8 : Fin 9) ∉ M := Finset.disjoint_right.mp hMX h8X
            by_cases h8L : (8 : Fin 9) ∈ L
            · exact hnoML b hbM 8 h8L (inv9_dir_B7_8 hbB)
            · by_cases h8R : (8 : Fin 9) ∈ R
              · have hbY : b ∈ (interToU G_diamond7 L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪
                    interToU G_diamond7 M R :=
                  Finset.mem_union_right _ (mem_interToU_iff'.mpr ⟨hbM, 8, h8R, inv9_dir_B7_8 hbB⟩)
                have hne8 : b ≠ 8 := fun h => (by decide : (8 : Fin 9) ∉ B7) (h ▸ hbB)
                rcases ihY with h | ⟨_, _, h0LM⟩ | ⟨h3, _, _⟩
                · rw [h] at hbY; simp at hbY
                · exact h0notPT (Finset.union_subset hL hM h0LM)
                · rw [h3, Finset.mem_singleton] at hbY; exact absurd hbY hne8
              · exact hnoMW b hbM 8 (Finset.mem_sdiff.mpr ⟨h8P, by simp [h8L, h8NotM, h8R]⟩)
                  (inv9_dir_B7_8 hbB)
          have hPB_eq : P_T ∩ B7 = (P_T \ M) ∩ B7 := by
            ext v; simp only [Finset.mem_inter, Finset.mem_sdiff]
            constructor
            · rintro ⟨hvP, hvB⟩; exact ⟨⟨hvP, fun hvM => hM_noB v hvM hvB⟩, hvB⟩
            · rintro ⟨⟨hvP, _⟩, hvB⟩; exact ⟨hvP, hvB⟩
          exact Or.inr (Or.inr ⟨hXT_eq, h0notPT, by rw [hPB_eq]; exact hK_ext⟩)
      · -- `8 ∉ X_T`, `X_T ≠ ∅`: `K` observes `X_T` so `K` is Clause 2 (`0 ∈ P_T \ M ⊆ P_T`)!
        obtain ⟨b, hbX⟩ := Finset.nonempty_iff_ne_empty.mpr hE
        have hbK : b ∈ X_T ∪ interToU G_diamond7 L M ∪ S :=
          Finset.mem_union_left _ (Finset.mem_union_left _ hbX)
        have hbne8 : b ≠ 8 := fun h => h8X (h ▸ hbX)
        rcases ihK with h | ⟨h0K, _, h0PM⟩ | ⟨h3, _, _⟩
        · rw [h] at hbK; simp at hbK
        · exact Or.inr (Or.inl ⟨fun h => h0K (Finset.mem_union_left _ (Finset.mem_union_left _ h)),
            h8X, (Finset.mem_sdiff.mp h0PM).1⟩)
        · rw [h3, Finset.mem_singleton] at hbK; exact absurd hbK hbne8
  | @blockT3MCT X_T P_T A B C D hX hA hB hC hD hAB hAC hAD hBC hBD hCD
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ hno_AW _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihK ih1 ih2 ih3 ih13 =>
    set W := P_T \ (A ∪ B ∪ C ∪ D)
    have hX_subP : X_T ⊆ P_T := hX.trans Finset.sdiff_subset
    have hinterT : X_T ∩ P_T = X_T := Finset.inter_eq_left.mpr hX_subP
    have hX_sub1 : X_T ⊆ B ∪ W := hX.trans Finset.subset_union_right
    have hX_sub2 : X_T ⊆ C ∪ W := hX.trans Finset.subset_union_right
    have hX_sub3 : X_T ⊆ D ∪ W := hX.trans Finset.subset_union_right
    have hX_sub13 : X_T ⊆ (B ∪ D) ∪ W := hX.trans Finset.subset_union_right
    simp only [Inv9, hinterT]
    by_cases hE : X_T = ∅
    · exact Or.inl hE
    · by_cases h8X : (8 : Fin 9) ∈ X_T
      · have get3 : ∀ {S : Finset (Fin 9)}, Inv9 X_T S → X_T ⊆ S →
            X_T = {8} ∧ (0 : Fin 9) ∉ S ∧ F7Ext (S ∩ B7) := by
          intro S hS hsub
          rw [Inv9, Finset.inter_eq_left.mpr hsub] at hS
          rcases hS with h | ⟨_, h8', _⟩ | h3
          · rw [h] at h8X; simp at h8X
          · exact absurd h8X h8'
          · exact h3
        obtain ⟨hXT_eq, h0not1, h1_ext⟩ := get3 ih1 hX_sub1
        obtain ⟨_, h0not2, h2_ext⟩ := get3 ih2 hX_sub2
        obtain ⟨_, h0not3, h3_ext⟩ := get3 ih3 hX_sub3
        obtain ⟨_, _, h13_ext⟩ := get3 ih13 hX_sub13
        -- Check `0 ∈ P_T` vs `0 ∉ P_T`!
        by_cases h0A : (0 : Fin 9) ∈ A
        · -- `0 ∈ A` + `hno_AW` forces `W ∩ B7 = ∅`!
          have hW_noB : ∀ b ∈ W, b ∉ B7 := fun b hbW hbB => hno_AW 0 h0A b hbW (inv9_dir_0_of_B7 hbB)
          have hEqB : (B ∪ W) ∩ B7 = B ∩ B7 := by
            ext v; simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hv | hv, hvB⟩; exact ⟨hv, hvB⟩; exact absurd hvB (hW_noB v hv)
            · rintro ⟨hv, hvB⟩; exact ⟨Or.inl hv, hvB⟩
          have hEqC : (C ∪ W) ∩ B7 = C ∩ B7 := by
            ext v; simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hv | hv, hvB⟩; exact ⟨hv, hvB⟩; exact absurd hvB (hW_noB v hv)
            · rintro ⟨hv, hvB⟩; exact ⟨Or.inl hv, hvB⟩
          have hEqD : (D ∪ W) ∩ B7 = D ∩ B7 := by
            ext v; simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hv | hv, hvB⟩; exact ⟨hv, hvB⟩; exact absurd hvB (hW_noB v hv)
            · rintro ⟨hv, hvB⟩; exact ⟨Or.inl hv, hvB⟩
          have hEqBD : ((B ∪ D) ∪ W) ∩ B7 = (B ∩ B7) ∪ (D ∩ B7) := by
            ext v; simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨(hv | hv) | hv, hvB⟩
              · exact Or.inl ⟨hv, hvB⟩
              · exact Or.inr ⟨hv, hvB⟩
              · exact absurd hvB (hW_noB v hv)
            · rintro (⟨hv, hvB⟩ | ⟨hv, hvB⟩)
              · exact ⟨Or.inl (Or.inl hv), hvB⟩
              · exact ⟨Or.inl (Or.inr hv), hvB⟩
          rw [hEqB] at h1_ext; rw [hEqC] at h2_ext; rw [hEqD] at h3_ext; rw [hEqBD] at h13_ext
          exact absurd h13_ext (F7Ext_no_blockT3MCT h1_ext h2_ext h3_ext
            (hBC.mono Finset.inter_subset_left Finset.inter_subset_left)
            (hBD.mono Finset.inter_subset_left Finset.inter_subset_left)
            (hCD.mono Finset.inter_subset_left Finset.inter_subset_left))
        · -- `0 ∉ A` AND `0 ∉ B ∪ W, C ∪ W, D ∪ W` → `0 ∉ P_T`!
          have h0notPT : (0 : Fin 9) ∉ P_T := by
            intro h0P
            by_cases h0ABCD : (0 : Fin 9) ∈ A ∪ B ∪ C ∪ D
            · simp only [Finset.mem_union] at h0ABCD
              rcases h0ABCD with ((h | h) | h) | h
              · exact h0A h
              · exact h0not1 (Finset.mem_union_left _ h)
              · exact h0not2 (Finset.mem_union_left _ h)
              · exact h0not3 (Finset.mem_union_left _ h)
            · exact h0not1 (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h0P, h0ABCD⟩))
          -- Now `K` observes `B ∪ C ∪ D` on `A ∪ B ∪ C ∪ D` (which doesn't contain `0` or `8`!)
          have hBCD_sub : B ∪ C ∪ D ⊆ A ∪ B ∪ C ∪ D := by
            intro v hv; simp only [Finset.mem_union] at hv ⊢; tauto
          simp only [Inv9, Finset.inter_eq_left.mpr hBCD_sub] at ihK
          have h0notABCD : (0 : Fin 9) ∉ A ∪ B ∪ C ∪ D := fun h =>
            h0notPT (Finset.union_subset (Finset.union_subset (Finset.union_subset hA hB) hC) hD h)
          have h8notBCD : (8 : Fin 9) ∉ B ∪ C ∪ D := fun h =>
            (Finset.mem_sdiff.mp (hX h8X)).2 (hBCD_sub h)
          have hBCD_empty : B ∪ C ∪ D = ∅ := by
            rcases ihK with h | ⟨_, _, h0in⟩ | ⟨h3, _, _⟩
            · exact h
            · exact absurd h0in h0notABCD
            · exact absurd (by rw [h3]; exact Finset.mem_singleton_self 8) h8notBCD
          have hB_empty : B = ∅ := Finset.subset_empty.mp (hBCD_empty ▸ Finset.subset_union_left.trans Finset.subset_union_left)
          have hC_empty : C = ∅ := Finset.subset_empty.mp (hBCD_empty ▸ Finset.subset_union_right.trans Finset.subset_union_left)
          have hD_empty : D = ∅ := Finset.subset_empty.mp (hBCD_empty ▸ Finset.subset_union_right)
          -- Wait: if `B = C = D = ∅`, then `P_T \ A = W`! What if `A ∩ B7` is nonempty?
          -- Since `B = ∅`, `W ∩ B7 = (B ∪ W) ∩ B7 ∈ F7Ext`!
          -- Wait: could `A ∩ B7` be nonempty while `B = C = D = ∅`?
          -- If `a ∈ A ∩ B7`, then `a → 8` (`8 ∈ W`), VIOLATING `hno_AW`!!
          have hA_noB : ∀ a ∈ A, a ∉ B7 := fun a haA haB => hno_AW a haA 8 (hX h8X) (inv9_dir_B7_8 haB)
          have hPB_eq : P_T ∩ B7 = (B ∪ W) ∩ B7 := by
            rw [hB_empty, Finset.empty_union]
            ext v; simp only [Finset.mem_inter, W, Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨hvP, hvB⟩
              refine ⟨⟨hvP, ?_⟩, hvB⟩
              rw [hB_empty, hC_empty, hD_empty]
              simp only [Finset.notMem_empty, or_false]
              exact fun hvA => hA_noB v hvA hvB
            · rintro ⟨⟨hvP, _⟩, hvB⟩; exact ⟨hvP, hvB⟩
          exact Or.inr (Or.inr ⟨hXT_eq, h0notPT, by rw [hPB_eq]; exact h1_ext⟩)
      · -- `8 ∉ X_T`, `X_T ≠ ∅`: `X_B` is Clause 2 (`0 ∈ B ∪ W ⊆ P_T`)!
        obtain ⟨b, hbX⟩ := Finset.nonempty_iff_ne_empty.mpr hE
        have hbne8 : b ≠ 8 := fun h => h8X (h ▸ hbX)
        rw [Inv9, Finset.inter_eq_left.mpr hX_sub1] at ih1
        rcases ih1 with h | ⟨h0X, _, h0BW⟩ | ⟨h3, _, _⟩
        · rw [h] at hbX; simp at hbX
        · exact Or.inr (Or.inl ⟨h0X, h8X, Finset.union_subset hB Finset.sdiff_subset h0BW⟩)
        · rw [h3, Finset.mem_singleton] at hbX; exact absurd hbX hbne8

/-- **`G_diamond7` (`n = 9`, `p = 3`) is NOT `TCPlus2`-derivable from `S7_9`!** -/
theorem g_diamond7_target_not_TCPlus2Derivable :
    ¬ TCPlus2Derivable G_diamond7 S7_9 {8} Finset.univ := by
  intro h
  have hinv := TCPlus2Derivable_preserves_Inv9 h
  simp only [Inv9, Finset.inter_univ] at hinv
  rcases hinv with h1 | ⟨_, h8, _⟩ | ⟨_, h0, _⟩
  · exact absurd h1 (by decide)
  · exact h8 (by decide)
  · exact h0 (Finset.mem_univ 0)

theorem g_diamond7_target_not_TCPlus2Identifies :
    ¬ TCPlus2Identifies G_diamond7 S7_9 {8} ∅ := by
  intro h
  have hU : Finset.univ \ (∅ : Finset (Fin 9)) = Finset.univ := by decide
  unfold TCPlus2Identifies at h
  rw [hU] at h
  exact g_diamond7_target_not_TCPlus2Derivable h

/-- **Definitive Disproof of Completeness of `TCPlus2 := TC + ADMG Gen-MCT + ADMG Block T3MCT`:**
At `n = 9` (`G_diamond7`, 7-branch diamond with 10 premises `S7_9`), `P(E)` is all-models
identifiable (`PGIdentifiable`, via `TCUniversal` + `coprimeSwapPath 3`), yet `TCPlus2` CANNOT
derive it! -/
theorem tcPlus2_incomplete_general :
    ∃ (G : SemiMarkovianGraph (Fin 9) Empty)
      (𝒟 : Finset (Finset (Fin 9) × Finset (Fin 9)))
      (X Y : Finset (Fin 9)),
      PGIdentifiable G 𝒟 X Y ∧ ¬ TCPlus2Identifies G 𝒟 X Y :=
  ⟨G_diamond7, S7_9, {8}, ∅, g_diamond7_target_PGIdentifiable,
    g_diamond7_target_not_TCPlus2Identifies⟩

/-- **Strict 4-Level Separation (`TCPlus2 ⊊ TCUniversal`):**
`TCUniversal := TC + ADMG Gen-MCT + ADMG SwapProj` is strictly stronger than
`TCPlus2 := TC + ADMG Gen-MCT + ADMG Block T3MCT`! -/
theorem tcUniversal_strictly_stronger_than_tcPlus2 :
    (∀ {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
      (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V),
      TCPlus2Identifies G 𝒟 X Y → TCUniversalIdentifies G 𝒟 X Y) ∧
    (∃ (G : SemiMarkovianGraph (Fin 9) Empty)
      (𝒟 : Finset (Finset (Fin 9) × Finset (Fin 9)))
      (X Y : Finset (Fin 9)),
      TCUniversalIdentifies G 𝒟 X Y ∧ ¬ TCPlus2Identifies G 𝒟 X Y) :=
  ⟨fun _ _ _ _ h => h.toTCUniversal,
   ⟨G_diamond7, S7_9, {8}, ∅, g_diamond7_target_TCUniversalIdentifies,
    g_diamond7_target_not_TCPlus2Identifies⟩⟩

end Separation9Node

end TCSwapProj
end Causality
