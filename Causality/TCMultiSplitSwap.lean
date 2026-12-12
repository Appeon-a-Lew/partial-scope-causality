import Causality.TCFactorSwapProj

/-!
# General Multi-Split Anchor Subspace-Intersection Theory & Level-5 Separation (`TCMultiSplitSwap`)

This module extends `TCFactorSwapProj` (`TCUnified`) to **General Multi-Split Hypergraph-Dependency
Swap-and-Projection (`TCMultiSplit`)** and proves a **STRICT Level-5 separation
`TCUnified ⊊ TCMultiSplit`** at `n = 7` nodes (`G7_MS`, 5 premises)!

## Main Results

1. **Subspace Intersection Tensor Identity (`boxSubmodule_inf`, `boxSubmodule_mixed`):**
   Formalizes the multilinear subspace-intersection mechanism:
   $$\left(\bigotimes_{r \in R} U_r^{(1)}\right) \cap \left(\bigotimes_{r \in R} U_r^{(2)}\right)
     = \bigotimes_{r \in R} \left(U_r^{(1)} \cap U_r^{(2)}\right)
     \subseteq \bigotimes_{r \in R} U_r^{(\sigma_r)} \qquad \forall \sigma : R \to \mathrm{Bool}.$$

2. **Hypergraph-Dependency Multi-Split Swap-and-Projection (`tensorMultiSplitSwapProj_eq`):**
   Over ANY finite branch index `K`, ANY finite anchor-block index `R`, ANY anchor-dependency map
   `D : K → Finset R` (branch `i` reads only coordinates `r ∈ D i` of `a : ∀ r : R, I_A r`), ANY
   subset `J : Finset K` (not required to be block-constant!), and ANY premise family `ℱ ⊆ 2^K`:
   a subset `S ∈ ℱ` swaps cleanly in `MultiSplitSwapStep D J ℱ` whenever
   `Disjoint ((S ∩ J).biUnion D) ((S \ J).biUnion D)`.
   This **ONE** theorem strictly generalizes BOTH:
   - unsplit `TCSwapProj.tensorSwapProj_eq` (`R = Unit, D _ = {()}`),
   - 2-way split `TCFactorSwapProj.tensorSplitSwapProj_eq` (`R = Bool, D i = {decide (i ∈ J)}`),
   - `m`-way block-partition split (`ρ : K → R, D i = {ρ i}`), AND
   - hybrid split+unsplit anchors & arbitrary overlapping anchor-branch dependencies (`D : K → Finset R`),
   with **zero positivity and zero rank assumptions**.

3. **Semi-Markovian ADMG Multi-Split Lifting (`admgMultiSplitFactorSwapProj_PGIdentifiable`,
   `admgMultiSplitBlockFactorSwapProj_PGIdentifiable`) & Level-5 Calculus `TCMultiSplit`:**
   On any semi-Markovian ADMG `G`, the anchor assignment type `∀ v : I_A, D.Dom v.val` is
   **automatically** a finite product over `R = I_A`, so each branch `i : K` simply declares its
   anchor-vertex dependency subset `D i ⊆ I_A`.
   `TCMultiSplitDerivable` replaces BOTH `factorSwapProj` and `splitFactorSwapProj` of `TCUnified`
   with ONE strictly stronger `multiSplitFactorSwapProj` constructor (`TCMultiSplitDerivable.sound`,
   `TCUnifiedDerivable.toTCMultiSplit`).

4. **Strict Level-5 Separation `TCUnified ⊊ TCMultiSplit` at `n = 7` (`G7_MS`):**
   On the 7-node Markovian DAG `G7_MS` (`0 → 1`, `0 → 2, 3, 4`, `1 → 5`, `{2, 3, 4, 5} → 6`) with
   5 premises `S7_MS = {K, X_{0}, X_{1,3}, X_{2,3}, X_{0,1,3}}`:
   - `g7_ms_target_TCMultiSplitIdentifies` & `g7_ms_target_PGIdentifiable`: `P(E)` is all-models
     identifiable via an explicit 5-step `MultiSplitSwapStep` path (`J = {0, 1}`, hybrid split of `A₀`
     with straddling swaps across `A₀, A₁`).
   - `g7_ms_target_not_TCUnifiedIdentifies`: a complete inductive invariant `Inv7` preserved by ALL
     11 constructors of `TCUnifiedDerivable` proves `¬ TCUnifiedIdentifies G7_MS S7_MS {6} ∅`,
     yielding `tcUnified_incomplete_general` and `tcMultiSplit_strictly_stronger_than_tcUnified`!
-/

open scoped BigOperators Classical

namespace Causality
namespace TCMultiSplitSwap

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness
open TCMCTIncompleteness TCGenMCT TCPlus TCT3MCT TCSwapProj TCFactorSwapProj

/-! ### Part 1: Subspace Intersection Tensor Identity & Multi-Split Swap-and-Projection -/

section SubspaceIntersection

/-- The multilinear tensor subspace `⨂_{r : R} U r` inside `(∀ r : R, B r) → ℝ`,
characterized fiberwise: every 1D fiber along coordinate `r` lies in `U r`. -/
def boxSubmodule {R : Type} [DecidableEq R] {B : R → Type}
    (U : ∀ r : R, Submodule ℝ (B r → ℝ)) : Submodule ℝ ((∀ r : R, B r) → ℝ) where
  carrier := { f | ∀ (r : R) (x : ∀ s : R, B s), (fun br => f (Function.update x r br)) ∈ U r }
  zero_mem' := fun r _ => (U r).zero_mem
  add_mem' := fun hf hg r x => (U r).add_mem (hf r x) (hg r x)
  smul_mem' := fun c _ hf r x => (U r).smul_mem c (hf r x)

/-- **Subspace Intersection Tensor Identity (`boxSubmodule_inf`):**
`(⨂_r U₁ r) ∩ (⨂_r U₂ r) = ⨂_r (U₁ r ∩ U₂ r)`. -/
theorem boxSubmodule_inf {R : Type} [DecidableEq R] {B : R → Type}
    (U₁ U₂ : ∀ r : R, Submodule ℝ (B r → ℝ)) :
    boxSubmodule U₁ ⊓ boxSubmodule U₂ = boxSubmodule (fun r => U₁ r ⊓ U₂ r) := by
  ext f
  simp only [Submodule.mem_inf, boxSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2⟩ r x => ⟨h1 r x, h2 r x⟩, fun h => ⟨fun r x => (h r x).1, fun r x => (h r x).2⟩⟩

/-- **Simultaneous Mixed-Subspace Containment (`boxSubmodule_mixed`):**
Any tensor lying in BOTH `⨂_r U₁ r` and `⨂_r U₂ r` lies simultaneously in EVERY mixed tensor
subspace `⨂_r U_{σ r} r` for ALL `2^|R|` patterns `σ : R → Bool`! -/
theorem boxSubmodule_mixed {R : Type} [DecidableEq R] {B : R → Type}
    (U₁ U₂ : ∀ r : R, Submodule ℝ (B r → ℝ)) {f : (∀ r : R, B r) → ℝ}
    (hf1 : f ∈ boxSubmodule U₁) (hf2 : f ∈ boxSubmodule U₂) (σ : R → Bool) :
    f ∈ boxSubmodule (fun r => if σ r then U₂ r else U₁ r) := by
  intro r x
  cases h : σ r
  · simpa [h] using hf1 r x
  · simpa [h] using hf2 r x

/-- Any finite mixture of rank-1 tensors `∑ a, p a * ∏ r, v r a (b r)` lies in
`⨂_r span ℝ (range (v r))`. -/
theorem mixture_mem_boxSubmodule {R A : Type} [Fintype R] [DecidableEq R] [Fintype A]
    {B : R → Type} (p : A → ℝ) (v : ∀ r : R, A → B r → ℝ) :
    (fun b : (∀ r : R, B r) => ∑ a : A, p a * ∏ r : R, v r a (b r)) ∈
      boxSubmodule (fun r => Submodule.span ℝ (Set.range (v r))) := by
  intro r x
  have hfn : (fun br : B r => ∑ a : A, p a * ∏ s : R, v s a (Function.update x r br s)) =
      ∑ a : A, (p a * ∏ s ∈ Finset.univ.erase r, v s a (x s)) • v r a := by
    funext br
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl; intro a _
    rw [← Finset.mul_prod_erase Finset.univ (fun s => v s a (Function.update x r br s)) (Finset.mem_univ r)]
    have hrest : (∏ s ∈ Finset.univ.erase r, v s a (Function.update x r br s)) =
        ∏ s ∈ Finset.univ.erase r, v s a (x s) := by
      apply Finset.prod_congr rfl; intro s hs
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
    rw [Function.update_self, hrest]; ring
  rw [hfn]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

end SubspaceIntersection

section MultiSplitTensorAlgebra

/-- **Hypergraph-Dependency Multi-Split Swap Step (`MultiSplitSwapStep D J ℱ`):**
When the anchor space is a product `∀ r : R, I_A r` and branch `i : K` depends only on coordinates
`D i : Finset R`, a premise `S ∈ ℱ` may swap at state `(s, w)` whenever:
1. No single anchor coordinate `r : R` is shared between `S ∩ J` and `S \ J`:
   `Disjoint ((S ∩ J).biUnion D) ((S \ J).biUnion D)`.
2. Every `i ∈ S` currently has color `w` (`∀ i ∈ S, st₁.1 i = st₁.2`).
3. Flipping `S` and `w` produces `st₂`. -/
def MultiSplitSwapStep {K R : Type} [DecidableEq K] [DecidableEq R]
    (D : K → Finset R) (J : Finset K) (ℱ : Finset (Finset K))
    (st₁ st₂ : (K → Bool) × Bool) : Prop :=
  ∃ S ∈ ℱ, Disjoint ((S ∩ J).biUnion D) ((S \ J).biUnion D) ∧
    (∀ i ∈ S, st₁.1 i = st₁.2) ∧
    st₂.2 = !st₁.2 ∧ st₂.1 = fun i => if i ∈ S then !st₁.2 else st₁.1 i

/-- Specialization 1: Unsplit `SwapStep J ℱ` is `MultiSplitSwapStep` with `R = Unit, D _ = {()}`. -/
theorem swapStep_to_multiSplit {K : Type} [DecidableEq K]
    (J : Finset K) (ℱ : Finset (Finset K)) {st₁ st₂ : (K → Bool) × Bool}
    (h : SwapStep J ℱ st₁ st₂) :
    MultiSplitSwapStep (fun _ : K => ({()} : Finset Unit)) J ℱ st₁ st₂ := by
  rcases h with ⟨S, hS, hSJ, hmatch, hw2, hs2⟩
  refine ⟨S, hS, ?_, hmatch, hw2, hs2⟩
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  rcases Finset.mem_biUnion.mp hu1 with ⟨i, hi, _⟩
  rcases Finset.mem_biUnion.mp hu2 with ⟨j, hj, _⟩
  rcases hSJ with hsub | hdisj
  · exact (Finset.mem_sdiff.mp hj).2 (hsub (Finset.mem_sdiff.mp hj).1)
  · exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hi).1 (Finset.mem_inter.mp hi).2

/-- Monotonicity helper for `Relation.ReflTransGen`. -/
private lemma rtg_mono {α : Type} {r s : α → α → Prop}
    (h : ∀ a b, r a b → s a b) {a b : α} (hp : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen s a b := by
  induction hp with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.tail ih (h _ _ hs)

/-- Specialization 2: 2-split `FullSwapStep ℱ` is `MultiSplitSwapStep` with `R = Bool, D i = {i ∈ J}`. -/
theorem fullSwapStep_to_multiSplit {K : Type} [DecidableEq K]
    (J : Finset K) (ℱ : Finset (Finset K)) {st₁ st₂ : (K → Bool) × Bool}
    (h : FullSwapStep ℱ st₁ st₂) :
    MultiSplitSwapStep (fun i : K => ({decide (i ∈ J)} : Finset Bool)) J ℱ st₁ st₂ := by
  rcases h with ⟨S, hS, hmatch, hw2, hs2⟩
  refine ⟨S, hS, ?_, hmatch, hw2, hs2⟩
  rw [Finset.disjoint_left]
  intro b hb1 hb2
  rcases Finset.mem_biUnion.mp hb1 with ⟨i, hi, hbi⟩
  rcases Finset.mem_biUnion.mp hb2 with ⟨j, hj, hbj⟩
  have hiJ : i ∈ J := (Finset.mem_inter.mp hi).2
  have hjJ : j ∉ J := (Finset.mem_sdiff.mp hj).2
  simp only [Finset.mem_singleton, hiJ, decide_true] at hbi
  simp only [Finset.mem_singleton, hjJ, decide_false] at hbj
  rw [hbi] at hbj; exact Bool.false_ne_true hbj.symm

/-- Specialization 3: For ANY block map `ρ : K → R` and ANY pattern `σ : R → Bool`, setting
`J = {i | σ (ρ i) = true}` makes EVERY `FullSwapStep ℱ` a valid `MultiSplitSwapStep (fun i => {ρ i}) J ℱ`! -/
theorem fullSwapStep_to_blockMultiSplit {K R : Type} [Fintype K] [DecidableEq K] [DecidableEq R]
    (ρ : K → R) (σ : R → Bool) (ℱ : Finset (Finset K)) {st₁ st₂ : (K → Bool) × Bool}
    (h : FullSwapStep ℱ st₁ st₂) :
    MultiSplitSwapStep (fun i : K => ({ρ i} : Finset R))
      (Finset.univ.filter (fun i : K => σ (ρ i) = true)) ℱ st₁ st₂ := by
  rcases h with ⟨S, hS, hmatch, hw2, hs2⟩
  refine ⟨S, hS, ?_, hmatch, hw2, hs2⟩
  rw [Finset.disjoint_left]
  intro r hr1 hr2
  rcases Finset.mem_biUnion.mp hr1 with ⟨i, hi, hri⟩
  rcases Finset.mem_biUnion.mp hr2 with ⟨j, hj, hrj⟩
  rw [Finset.mem_singleton] at hri hrj
  have hiJ : σ (ρ i) = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
  have hjJ : σ (ρ j) ≠ true := by
    intro ht; exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
  rw [← hri, hrj] at hiJ
  exact hjJ hiJ

/-- **General Multi-Split Hypergraph-Dependency Swap-and-Projection Theorem (`tensorMultiSplitSwapProj_eq`):**
Over ANY finite branch index `K`, ANY finite anchor-block index `R`, ANY finite anchor-block domains
`I_A : R → Type`, ANY finite branch domains `I : K → Type`, ANY anchor-dependency map `D : K → Finset R`,
and ANY real tensors `p1, p2`, `B1, B2`, `W1, W2` (ZERO positivity, ZERO rank assumptions!), if:
- `B1 i` and `B2 i` depend only on coordinates `r ∈ D i` of `a : ∀ r : R, I_A r`,
- the joint `K`-contraction agrees (`hK`),
- every `S ∈ ℱ` contraction agrees (`hX`), and
- `MultiSplitSwapStep D J ℱ` connects `(· ∈ J, false)` to `(· ∈ J, true)`,
then the full contraction agrees between model 1 and model 2! -/
theorem tensorMultiSplitSwapProj_eq
    {K R : Type} [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R]
    {I_A : R → Type} [∀ r, Fintype (I_A r)] [∀ r, DecidableEq (I_A r)]
    {I : K → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (D : K → Finset R) (J : Finset K) (ℱ : Finset (Finset K))
    (p1 p2 : (∀ r : R, I_A r) → ℝ)
    (B1 B2 : ∀ i : K, (∀ r : R, I_A r) → I i → ℝ)
    (hdep1 : ∀ i : K, ∀ a₁ a₂ : (∀ r : R, I_A r), (∀ r ∈ D i, a₁ r = a₂ r) → ∀ bi, B1 i a₁ bi = B1 i a₂ bi)
    (hdep2 : ∀ i : K, ∀ a₁ a₂ : (∀ r : R, I_A r), (∀ r ∈ D i, a₁ r = a₂ r) → ∀ bi, B2 i a₁ bi = B2 i a₂ bi)
    (W1 W2 : (∀ i : K, I i) → ℝ)
    (hK : ∀ b : (∀ i : K, I i),
      ∑ a : (∀ r : R, I_A r), p1 a * (∏ i : K, B1 i a (b i)) =
      ∑ a : (∀ r : R, I_A r), p2 a * (∏ i : K, B2 i a (b i)))
    (hX : ∀ S ∈ ℱ, ∀ (a : ∀ r : R, I_A r) (bR : ∀ i : (Finset.univ \ S : Finset K), I i),
      ∑ bS : (∀ i : S, I i), (∏ i : S, B1 i.val a (bS i)) * W1 (mergeSub S bS bR) =
      ∑ bS : (∀ i : S, I i), (∏ i : S, B2 i.val a (bS i)) * W2 (mergeSub S bS bR))
    (hpath : Relation.ReflTransGen (MultiSplitSwapStep D J ℱ)
      (fun i => decide (i ∈ J), false) (fun i => decide (i ∈ J), true)) :
    ∑ a : (∀ r : R, I_A r), ∑ b : (∀ i : K, I i), p1 a * (∏ i : K, B1 i a (b i)) * W1 b =
    ∑ a : (∀ r : R, I_A r), ∑ b : (∀ i : K, I i), p2 a * (∏ i : K, B2 i a (b i)) * W2 b := by
  let T_A := ∀ r : R, I_A r
  let evalSt : T_A → T_A → ((K → Bool) × Bool) → ℝ := fun a a' st =>
    ∑ b : (∀ i : K, I i),
      (∏ i : K, (if st.1 i then B2 i else B1 i) (if i ∈ J then a' else a) (b i)) *
      (if st.2 then W2 b else W1 b)
  -- Step 1: Every `MultiSplitSwapStep D J ℱ` preserves `evalSt a a'` via a combined anchor `a_use`!
  have hstep : ∀ (a a' : T_A) {st₁ st₂}, MultiSplitSwapStep D J ℱ st₁ st₂ →
      evalSt a a' st₁ = evalSt a a' st₂ := by
    intro a a' st₁ st₂ ⟨S, hS, hcompat, hmatch, hw2, hs2⟩
    let a_use : T_A := fun r => if r ∈ (S ∩ J).biUnion D then a' r else a r
    have hB_use : ∀ (flag : Bool) (i : K), i ∈ S → ∀ bi,
        (if flag then B2 i else B1 i) (if i ∈ J then a' else a) bi =
        (if flag then B2 i else B1 i) a_use bi := by
      intro flag i hiS bi
      by_cases hiJ : i ∈ J
      · have hag : ∀ r ∈ D i, a' r = a_use r := fun r hr => by
          have hrU : r ∈ (S ∩ J).biUnion D :=
            Finset.mem_biUnion.mpr ⟨i, Finset.mem_inter.mpr ⟨hiS, hiJ⟩, hr⟩
          simp only [a_use, hrU, ↓reduceIte]
        simp only [hiJ, ↓reduceIte]
        cases flag
        · exact hdep1 i a' a_use hag bi
        · exact hdep2 i a' a_use hag bi
      · have hag : ∀ r ∈ D i, a r = a_use r := fun r hr => by
          have hrR : r ∈ (S \ J).biUnion D :=
            Finset.mem_biUnion.mpr ⟨i, Finset.mem_sdiff.mpr ⟨hiS, hiJ⟩, hr⟩
          have hrNotL : r ∉ (S ∩ J).biUnion D := Finset.disjoint_right.mp hcompat hrR
          simp only [a_use, hrNotL, ↓reduceIte]
        simp only [hiJ, ↓reduceIte]
        cases flag
        · exact hdep1 i a a_use hag bi
        · exact hdep2 i a a_use hag bi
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
      rw [hmatch i.val i.2]; exact hB_use st₁.2 i.val i.2 (bS i)
    have hin2 : ∀ bS : (∀ i : S, I i),
        (∏ i : S, (if st₂.1 i.val then B2 i.val else B1 i.val) (if i.val ∈ J then a' else a) (bS i)) =
        (∏ i : S, (if !st₁.2 then B2 i.val else B1 i.val) a_use (bS i)) := by
      intro bS; apply Finset.prod_congr rfl; intro i _
      rw [hs2]; simp only [i.2, ↓reduceIte]; exact hB_use (!st₁.2) i.val i.2 (bS i)
    simp_rw [hin1, hin2, hw2]
    cases hst : st₁.2
    · simpa [hst] using hX S hS a_use bR
    · simpa [hst] using (hX S hS a_use bR).symm
  -- Step 2: Induction along `hpath` gives `hswap` for ALL `a, a' : T_A`!
  have hswap : ∀ a a' : T_A,
      ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset K), I i),
        (∏ i : J, B2 i.val a' (bJ i)) *
        (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) *
        W1 (mergeSub J bJ bR) =
      ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset K), I i),
        (∏ i : J, B2 i.val a' (bJ i)) *
        (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) *
        W2 (mergeSub J bJ bR) := by
    intro a a'
    have heq_gen : ∀ st, Relation.ReflTransGen (MultiSplitSwapStep D J ℱ)
        (fun i => decide (i ∈ J), false) st →
        evalSt a a' (fun i => decide (i ∈ J), false) = evalSt a a' st := by
      intro st hp; induction hp with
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
  -- Step 3: Extend by linearity to `V := span ℝ { bJ ↦ ∏ i : J, B2 i a' (bJ i) }`!
  let gen : T_A → (∀ i : J, I i) → ℝ := fun a' bJ => ∏ i : J, B2 i.val a' (bJ i)
  let V : Submodule ℝ ((∀ i : J, I i) → ℝ) := Submodule.span ℝ (Set.range gen)
  have hspan : ∀ (a : T_A) (y : (∀ i : J, I i) → ℝ), y ∈ V →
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
  -- Step 4: Projection onto `V` preserves every `bJ`-fiber of `K`!
  obtain ⟨V', hcompl⟩ := Submodule.exists_isCompl V
  let π : ((∀ i : J, I i) → ℝ) →ₗ[ℝ] V := Submodule.projectionOnto V V' hcompl
  let Mπ : (∀ i : J, I i) → (∀ i : J, I i) → ℝ := fun bJ bJ' => (π (Pi.single bJ' (1 : ℝ))).val bJ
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
  have hprod_split : ∀ (B : ∀ i : K, T_A → I i → ℝ) (a : T_A)
      (bJ : ∀ i : J, I i) (bR : ∀ i : (Finset.univ \ J : Finset K), I i),
      (∏ i : K, B i a (mergeSub J bJ bR i)) =
      (∏ i : J, B i.val a (bJ i)) *
      (∏ i : (Finset.univ \ J : Finset K), B i.val a (bR i)) := by
    intro B a bJ bR
    rw [← Finset.prod_sdiff (Finset.subset_univ J), mul_comm]
    congr 1
    · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _; simp [mergeSub, i.2]
    · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _
      have hi : i.val ∉ J := (Finset.mem_sdiff.mp i.2).2; simp [mergeSub, hi]
  have hK_mem : ∀ (bR : ∀ i : (Finset.univ \ J : Finset K), I i),
      (fun bJ => ∑ a : T_A, p2 a *
        (∏ i : J, B2 i.val a (bJ i)) *
        (∏ i : (Finset.univ \ J : Finset K), B2 i.val a (bR i))) ∈ V := by
    intro bR
    have heq : (fun bJ => ∑ a : T_A, p2 a *
        (∏ i : J, B2 i.val a (bJ i)) *
        (∏ i : (Finset.univ \ J : Finset K), B2 i.val a (bR i))) =
        ∑ a : T_A, (p2 a * ∏ i : (Finset.univ \ J : Finset K), B2 i.val a (bR i)) • gen a := by
      funext bJ
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gen]
      apply Finset.sum_congr rfl; intro a _; ring
    rw [heq]
    exact Submodule.sum_mem V fun a _ =>
      Submodule.smul_mem V _ (Submodule.subset_span ⟨a, rfl⟩)
  have hK_proj : ∀ (bJ : ∀ i : J, I i) (bR : ∀ i : (Finset.univ \ J : Finset K), I i),
      (∑ a : T_A, p1 a * (∏ i : K, B1 i a (mergeSub J bJ bR i))) =
      ∑ a : T_A, p1 a *
        (π (fun bJ' => ∏ i : J, B1 i.val a (bJ' i))).val bJ *
        (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) := by
    intro bJ bR
    have hK_split : ∀ bJ',
        (∑ a : T_A, p1 a * (∏ i : K, B1 i a (mergeSub J bJ' bR i))) =
        ∑ a : T_A, p2 a *
          (∏ i : J, B2 i.val a (bJ' i)) *
          (∏ i : (Finset.univ \ J : Finset K), B2 i.val a (bR i)) := fun bJ' => by
      rw [hK (mergeSub J bJ' bR)]
      apply Finset.sum_congr rfl; intro a _
      rw [hprod_split B2 a bJ' bR]; ring
    have hfix : (π (fun bJ' => ∑ a : T_A, p2 a *
        (∏ i : J, B2 i.val a (bJ' i)) *
        (∏ i : (Finset.univ \ J : Finset K), B2 i.val a (bR i)))).val bJ =
        ∑ a : T_A, p2 a *
          (∏ i : J, B2 i.val a (bJ i)) *
          (∏ i : (Finset.univ \ J : Finset K), B2 i.val a (bR i)) :=
      congrArg (fun (v : V) => v.val bJ)
        (Submodule.projectionOnto_apply_left hcompl ⟨_, hK_mem bR⟩)
    calc (∑ a : T_A, p1 a * (∏ i : K, B1 i a (mergeSub J bJ bR i)))
        = ∑ a : T_A, p2 a *
            (∏ i : J, B2 i.val a (bJ i)) *
            (∏ i : (Finset.univ \ J : Finset K), B2 i.val a (bR i)) := hK_split bJ
      _ = (π (fun bJ' => ∑ a : T_A, p2 a *
            (∏ i : J, B2 i.val a (bJ' i)) *
            (∏ i : (Finset.univ \ J : Finset K), B2 i.val a (bR i)))).val bJ := hfix.symm
      _ = ∑ bJ', Mπ bJ bJ' * (∑ a : T_A, p1 a *
            (∏ i : K, B1 i a (mergeSub J bJ' bR i))) := by
          rw [hπ_eval]; apply Finset.sum_congr rfl; intro bJ' _; rw [hK_split bJ']
      _ = ∑ a : T_A, ∑ bJ',
            p1 a * (Mπ bJ bJ' * (∏ i : J, B1 i.val a (bJ' i))) *
            (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) := by
          have h1 : ∀ bJ', Mπ bJ bJ' * (∑ a : T_A, p1 a *
              (∏ i : K, B1 i a (mergeSub J bJ' bR i))) =
              ∑ a : T_A, p1 a * (Mπ bJ bJ' * (∏ i : J, B1 i.val a (bJ' i))) *
                (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) := fun bJ' => by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
            rw [hprod_split B1 a bJ' bR]; ring
          simp_rw [h1]; exact Finset.sum_comm
      _ = ∑ a : T_A, p1 a *
            (π (fun bJ' => ∏ i : J, B1 i.val a (bJ' i))).val bJ *
            (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) := by
          apply Finset.sum_congr rfl; intro a _
          rw [hπ_eval, Finset.mul_sum, Finset.sum_mul]
  -- Step 5: Contract `K` with `W1` vs `W2` using `hK_proj` and `hspan`!
  have hcontract : ∀ (W : (∀ i : K, I i) → ℝ),
      (∑ b : (∀ i : K, I i), (∑ a : T_A, p1 a * (∏ i : K, B1 i a (b i))) * W b) =
      ∑ a : T_A, p1 a *
        (∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset K), I i),
          (π (fun bJ' => ∏ i : J, B1 i.val a (bJ' i))).val bJ *
          (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) *
          W (mergeSub J bJ bR)) := by
    intro W
    rw [← Equiv.sum_comp (splitPi J).symm, Fintype.sum_prod_type]
    dsimp only [splitPi, Equiv.coe_fn_symm_mk]
    have h1 : ∀ bJ bR,
        (∑ a : T_A, p1 a * (∏ i : K, B1 i a (mergeSub J bJ bR i))) *
          W (mergeSub J bJ bR) =
        ∑ a : T_A, p1 a *
          ((π (fun bJ' => ∏ i : J, B1 i.val a (bJ' i))).val bJ *
           (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) *
           W (mergeSub J bJ bR)) := fun bJ bR => by
      rw [hK_proj bJ bR, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a _; ring
    simp_rw [h1]
    calc (∑ bJ, ∑ bR, ∑ a : T_A, p1 a * ((π (fun bJ' => ∏ i : J, B1 i.val a (bJ' i))).val bJ *
            (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) * W (mergeSub J bJ bR)))
        = ∑ bJ, ∑ a : T_A, ∑ bR, p1 a * ((π (fun bJ' => ∏ i : J, B1 i.val a (bJ' i))).val bJ *
            (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) * W (mergeSub J bJ bR)) := by
          apply Finset.sum_congr rfl; intro bJ _; exact Finset.sum_comm
      _ = ∑ a : T_A, ∑ bJ, ∑ bR, p1 a * ((π (fun bJ' => ∏ i : J, B1 i.val a (bJ' i))).val bJ *
            (∏ i : (Finset.univ \ J : Finset K), B1 i.val a (bR i)) * W (mergeSub J bJ bR)) :=
          Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro bJ _; rw [Finset.mul_sum]
  have hL : (∑ a : T_A, ∑ b : (∀ i : K, I i), p1 a * (∏ i : K, B1 i a (b i)) * W1 b) =
      ∑ b : (∀ i : K, I i), (∑ a : T_A, p1 a * (∏ i : K, B1 i a (b i))) * W1 b := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _; rw [Finset.sum_mul]
  have hR : (∑ a : T_A, ∑ b : (∀ i : K, I i), p2 a * (∏ i : K, B2 i a (b i)) * W2 b) =
      ∑ b : (∀ i : K, I i), (∑ a : T_A, p1 a * (∏ i : K, B1 i a (b i))) * W2 b := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    rw [← Finset.sum_mul, hK b]
  rw [hL, hR, hcontract W1, hcontract W2]
  apply Finset.sum_congr rfl; intro a _
  congr 1
  exact hspan a _ (π (fun bJ' => ∏ i : J, B1 i.val a (bJ' i))).property

end MultiSplitTensorAlgebra

/-! ### Part 2: Semi-Markovian ADMG Multi-Split Lifting & Level-5 Calculus `TCMultiSplit` -/

section MultiSplitADMGLifting

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

private def patchM {D : ObsDomain V} (A : Finset V) (x : ∀ v : A, D.Dom v.val)
    (o : ObsAssign D) : ObsAssign D :=
  fun w => if hw : w ∈ A then x ⟨w, hw⟩ else o w

omit [Fintype V] in
private lemma patchM_notMem {D : ObsDomain V} {A : Finset V}
    (x : ∀ v : A, D.Dom v.val) (o : ObsAssign D) {w : V} (hw : w ∉ A) :
    patchM A x o w = o w := by
  simp [patchM, hw]

private def splitSubM {D : ObsDomain V} (A : Finset V) :
    ObsAssign D ≃ ((∀ v : A, D.Dom v.val) × (∀ v : (Finset.univ \ A : Finset V), D.Dom v.val)) where
  toFun o := (fun v => o v.val, fun v => o v.val)
  invFun p w := if hw : w ∈ A then p.1 ⟨w, hw⟩ else p.2 ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩⟩
  left_inv o := by funext w; by_cases hw : w ∈ A <;> simp [hw]
  right_inv := fun ⟨p1, p2⟩ => by
    ext v
    · simp [v.2]
    · have hv : v.val ∉ A := (Finset.mem_sdiff.mp v.2).2; simp [hv]

private def splitDisjM {D : ObsDomain V} {A B : Finset V} (hAB : Disjoint A B) :
    (∀ v : (A ∪ B : Finset V), D.Dom v.val) ≃ ((∀ v : A, D.Dom v.val) × (∀ v : B, D.Dom v.val)) where
  toFun f := (fun v => f ⟨v.val, Finset.mem_union_left B v.2⟩,
              fun v => f ⟨v.val, Finset.mem_union_right A v.2⟩)
  invFun p v := if hv : v.val ∈ A then p.1 ⟨v.val, hv⟩
                else p.2 ⟨v.val, (Finset.mem_union.mp v.2).resolve_left hv⟩
  left_inv f := by funext ⟨w, hw⟩; by_cases h : w ∈ A <;> simp [h]
  right_inv := fun ⟨p1, p2⟩ => by
    ext v
    · simp [v.2]
    · have hv : v.val ∉ A := Finset.disjoint_right.mp hAB v.2; simp [hv]

omit [Fintype V] in
private lemma patchM_union {D : ObsDomain V} {A B : Finset V} (hAB : Disjoint A B)
    (xA : ∀ v : A, D.Dom v.val) (xB : ∀ v : B, D.Dom v.val) (o : ObsAssign D) :
    patchM (A ∪ B) ((splitDisjM hAB).symm (xA, xB)) o = patchM A xA (patchM B xB o) := by
  funext w
  by_cases hwA : w ∈ A
  · have hwU : w ∈ A ∪ B := Finset.mem_union_left B hwA
    simp [patchM, splitDisjM, hwA, hwU]
  · by_cases hwB : w ∈ B
    · have hwU : w ∈ A ∪ B := Finset.mem_union_right A hwB
      simp [patchM, splitDisjM, hwA, hwB, hwU]
    · have hwU : w ∉ A ∪ B := by simp [hwA, hwB]
      simp [patchM, hwA, hwB, hwU]

private def equivSubM (D : ObsDomain V) {A B : Finset V} (hAB : A = B) :
    (∀ v : A, D.Dom v.val) ≃ (∀ v : B, D.Dom v.val) where
  toFun f v := f ⟨v.val, hAB.symm ▸ v.2⟩
  invFun g v := g ⟨v.val, hAB ▸ v.2⟩
  left_inv _ := funext fun ⟨_, _⟩ => rfl
  right_inv _ := funext fun ⟨_, _⟩ => rfl

omit [Fintype V] in
private lemma patchM_equivSub {D : ObsDomain V} {A B : Finset V} (hAB : A = B)
    (x : ∀ v : B, D.Dom v.val) (o : ObsAssign D) :
    patchM A ((equivSubM D hAB).symm x) o = patchM B x o := by
  subst hAB; funext w; by_cases hw : w ∈ A <;> simp [patchM, equivSubM, hw]

private lemma QXY_sum_patchM {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel G D) (X Y : Finset V) (obs : ObsAssign D) :
    M.QXY X Y obs =
      ∑ x : ∀ v : (Finset.univ \ (X ∪ Y) : Finset V), D.Dom v.val,
        M.Q (Finset.univ \ Y) (patchM (Finset.univ \ (X ∪ Y)) x obs) := by
  set Uset := X ∪ Y
  set Comp := Finset.univ \ Uset
  unfold CausalModel.QXY
  rw [Finset.sum_filter, ← Equiv.sum_comp (splitSubM Comp).symm, Fintype.sum_prod_type_right]
  have hcomp_iff : ∀ w, w ∉ Comp ↔ w ∈ Uset := fun w => by simp [Comp]
  let oOut0 : ∀ v : (Finset.univ \ Comp : Finset V), D.Dom v.val := fun v => obs v.val
  rw [Finset.sum_eq_single oOut0]
  · apply Finset.sum_congr rfl; intro x _
    have heq : (splitSubM Comp).symm (x, oOut0) = patchM Comp x obs := by
      funext w; by_cases hw : w ∈ Comp <;> simp [splitSubM, patchM, oOut0, hw]
    have hag : AgreeOn Uset (patchM Comp x obs) obs := by
      intro w hw; exact patchM_notMem x obs ((hcomp_iff w).mpr hw)
    rw [heq, ite_eq_left_iff.mpr (fun h => absurd hag h)]
  · intro oOut _ hne
    apply Finset.sum_eq_zero; intro x _
    have hnot : ¬ AgreeOn Uset ((splitSubM Comp).symm (x, oOut)) obs := by
      intro hag; apply hne; funext ⟨w, hw⟩
      have hwNotC : w ∉ Comp := (Finset.mem_sdiff.mp hw).2
      have hwU : w ∈ Uset := (hcomp_iff w).mp hwNotC
      have := hag w hwU
      simpa [splitSubM, oOut0, hwNotC] using this
    exact ite_eq_right_iff.mpr (fun h => absurd h hnot)
  · intro h; exact absurd (Finset.mem_univ oOut0) h

private lemma noCrossLatent_biUnion_leftM {G : SemiMarkovianGraph V U} {K : Type} [DecidableEq K]
    (S : Finset K) (B : K → Finset V) (C : Finset V)
    (h : ∀ i ∈ S, NoCrossLatent G (B i) C) :
    NoCrossLatent G (S.biUnion B) C := by
  rintro u ⟨⟨v, hv, huv⟩, huC⟩
  rcases Finset.mem_biUnion.mp hv with ⟨i, hiS, hvi⟩
  exact h i hiS u ⟨⟨v, hvi, huv⟩, huC⟩

private lemma Q_biUnion_of_pairwiseM {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel G D) {K : Type} [DecidableEq K]
    (S : Finset K) (B : K → Finset V)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (B i) (B j))
    (hlat : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → NoCrossLatent G (B i) (B j))
    (obs : ObsAssign D) :
    M.Q (S.biUnion B) obs = ∏ i ∈ S, M.Q (B i) obs := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.biUnion_empty, Finset.prod_empty]
    unfold CausalModel.Q
    simp only [Finset.prod_empty, one_mul]
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun u _ => M.pU_sum_one u
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert ha]
    have hd : Disjoint (B a) (s.biUnion B) :=
      Finset.disjoint_left.mpr fun v hva hvs => by
        rcases Finset.mem_biUnion.mp hvs with ⟨j, hj, hvj⟩
        have hne : a ≠ j := fun h => ha (h ▸ hj)
        exact Finset.disjoint_left.mp (hdisj a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj) hne) hva hvj
    have hl : NoCrossLatent G (B a) (s.biUnion B) :=
      (noCrossLatent_biUnion_leftM s B (B a) fun j hj =>
        (hlat a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj) (fun h => ha (h ▸ hj))).symm).symm
    rw [M.Q_union_of_no_cross_confounder hd hl obs,
      ih (fun i hi j hj hne => hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne)
         (fun i hi j hj hne => hlat i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne)]

private noncomputable def splitBiUnionM {D : ObsDomain V} {K : Type} [DecidableEq K]
    (S : Finset K) (B : K → Finset V)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (B i) (B j)) :
    (∀ v : S.biUnion B, D.Dom v.val) ≃ (∀ i : S, ∀ v : B i.val, D.Dom v.val) where
  toFun f i v := f ⟨v.val, Finset.mem_biUnion.mpr ⟨i.val, i.2, v.2⟩⟩
  invFun g v := by
    have h : ∃ i ∈ S, v.val ∈ B i := Finset.mem_biUnion.mp v.2
    exact g ⟨Classical.choose h, (Classical.choose_spec h).1⟩ ⟨v.val, (Classical.choose_spec h).2⟩
  left_inv f := by funext ⟨w, hw⟩; rfl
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

private noncomputable def patchBiUnionM {D : ObsDomain V} {K : Type} [DecidableEq K]
    (S : Finset K) (B : K → Finset V)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (B i) (B j))
    (x : ∀ i : S, ∀ v : B i.val, D.Dom v.val) (o : ObsAssign D) : ObsAssign D :=
  patchM (S.biUnion B) ((splitBiUnionM S B hdisj).symm x) o

omit [Fintype V] in
private lemma patchBiUnionM_mem {D : ObsDomain V} {K : Type} [DecidableEq K]
    {S : Finset K} {B : K → Finset V}
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (B i) (B j))
    (x : ∀ i : S, ∀ v : B i.val, D.Dom v.val) (o : ObsAssign D)
    {i : K} (hi : i ∈ S) {w : V} (hw : w ∈ B i) :
    patchBiUnionM S B hdisj x o w = x ⟨i, hi⟩ ⟨w, hw⟩ := by
  have hwU : w ∈ S.biUnion B := Finset.mem_biUnion.mpr ⟨i, hi, hw⟩
  simp only [patchBiUnionM, patchM, hwU, ↓reduceDIte, splitBiUnionM, Equiv.coe_fn_symm_mk]
  have h : ∃ j ∈ S, w ∈ B j := ⟨i, hi, hw⟩
  set j := Classical.choose h
  have hjS : j ∈ S := (Classical.choose_spec h).1
  have hwj : w ∈ B j := (Classical.choose_spec h).2
  have hji : j = i := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj j hjS i hi hne) hwj hw
  subst hji; rfl

omit [Fintype V] in
private lemma patchBiUnionM_notMem {D : ObsDomain V} {K : Type} [DecidableEq K]
    {S : Finset K} {B : K → Finset V}
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (B i) (B j))
    (x : ∀ i : S, ∀ v : B i.val, D.Dom v.val) (o : ObsAssign D)
    {w : V} (hw : w ∉ S.biUnion B) :
    patchBiUnionM S B hdisj x o w = o w := by
  simp [patchBiUnionM, patchM, hw]

private lemma sdiff_sdiff_union_complM {A B : Finset V} (h : B ⊆ A) :
    Finset.univ \ ((A \ B) ∪ (Finset.univ \ A)) = B := by
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · intro hv; by_contra hB
    by_cases hA : v ∈ A
    · exact hv (Or.inl ⟨hA, hB⟩)
    · exact hv (Or.inr hA)
  · intro hv h1
    rcases h1 with ⟨_, hB⟩ | hA
    · exact hB hv
    · exact hA (h hv)

private lemma Q_dep_of_inter_subsetM {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M' : CausalModel G D) {S M V_dep : Finset V}
    (hdep : (S ∪ paSet G S) ∩ M ⊆ V_dep)
    {o₁ o₂ : ObsAssign D} (hag : AgreeOn (V_dep ∪ (Finset.univ \ M)) o₁ o₂) :
    M'.Q S o₁ = M'.Q S o₂ := by
  apply Q_dep M' S o₁ o₂
  intro v hv
  apply hag v
  by_cases hvM : v ∈ M
  · exact Finset.mem_union_left _ (hdep (Finset.mem_inter.mpr ⟨hv, hvM⟩))
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvM⟩)

/-- **General Semi-Markovian ADMG Multi-Split Factor-Variable Swap-and-Projection Rule
(`admgMultiSplitFactorSwapProj_PGIdentifiable`):**
Decouples the c-component factor partition `P_T = F_A ⊔ (⋃_i F i) ⊔ F_W` from the summed-variable
partition `P_T \ X_T = I_A ⊔ (⋃_i I i) ⊔ I_W`, where each branch `i : K` declares its exact
anchor-vertex dependency subset `D i ⊆ I_A` (`(F i ∪ paSet G (F i)) ∩ (P_T \ X_T) ⊆ D i ∪ I i`).
Because `∀ v : I_A, Dom v` is automatically a product over `R = I_A`, ANY `MultiSplitSwapStep D J ℱ`
path from `(· ∈ J, false)` to `(· ∈ J, true)` forces `PGIdentifiable G 𝒟 X_T (univ \ P_T)`! -/
theorem admgMultiSplitFactorSwapProj_PGIdentifiable
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {K : Type} [Fintype K] [DecidableEq K]
    {X_T P_T F_A F_W I_A I_W : Finset V} {F I D_anc : K → Finset V}
    (J : Finset K) (ℱ : Finset (Finset K))
    (hX_sub : X_T ⊆ P_T)
    (hF_part : F_A ∪ Finset.univ.biUnion F ∪ F_W = P_T)
    (hFA_F : ∀ i : K, Disjoint F_A (F i))
    (hFA_FW : Disjoint F_A F_W)
    (hF_F : ∀ i j : K, i ≠ j → Disjoint (F i) (F j))
    (hF_FW : ∀ i : K, Disjoint (F i) F_W)
    (hlat_FA_F : ∀ i : K, NoCrossLatent G F_A (F i))
    (hlat_FA_FW : NoCrossLatent G F_A F_W)
    (hlat_F_F : ∀ i j : K, i ≠ j → NoCrossLatent G (F i) (F j))
    (hlat_F_FW : ∀ i : K, NoCrossLatent G (F i) F_W)
    (hI_part : I_A ∪ Finset.univ.biUnion I ∪ I_W = P_T \ X_T)
    (hIA_I : ∀ i : K, Disjoint I_A (I i))
    (hIA_IW : Disjoint I_A I_W)
    (hI_I : ∀ i j : K, i ≠ j → Disjoint (I i) (I j))
    (hI_IW : ∀ i : K, Disjoint (I i) I_W)
    (hIA_sub_PK : I_A ⊆ F_A ∪ Finset.univ.biUnion F)
    (hI_sub_PS : ∀ i : K, I i ⊆ F i ∪ F_W)
    (hIW_sub_FW : I_W ⊆ F_W)
    (hD_sub : ∀ i : K, D_anc i ⊆ I_A)
    (hdep_FA : (F_A ∪ paSet G F_A) ∩ (P_T \ X_T) ⊆ I_A)
    (hdep_Fi : ∀ i : K, (F i ∪ paSet G (F i)) ∩ (P_T \ X_T) ⊆ D_anc i ∪ I i)
    (hdep_FW : (F_W ∪ paSet G F_W) ∩ (P_T \ X_T) ⊆ Finset.univ.biUnion I ∪ I_W)
    (hK_id : PGIdentifiable G 𝒟 ((F_A ∪ Finset.univ.biUnion F) \ I_A)
      (Finset.univ \ (F_A ∪ Finset.univ.biUnion F)))
    (hX_id : ∀ S ∈ ℱ, PGIdentifiable G 𝒟 ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W))
      (Finset.univ \ (S.biUnion F ∪ F_W)))
    (hpath : Relation.ReflTransGen (MultiSplitSwapStep D_anc J ℱ)
      (fun i => decide (i ∈ J), false) (fun i => decide (i ∈ J), true)) :
    PGIdentifiable G 𝒟 X_T (Finset.univ \ P_T) := by
  set Fall : Finset V := Finset.univ.biUnion F
  set Iall : Finset V := Finset.univ.biUnion I
  set Msum : Finset V := P_T \ X_T
  have hdep_Fi_full : ∀ i : K, (F i ∪ paSet G (F i)) ∩ Msum ⊆ I_A ∪ I i := fun i =>
    (hdep_Fi i).trans (Finset.union_subset_union (hD_sub i) le_rfl)
  have hFA_disj_Fall : Disjoint F_A Fall :=
    Finset.disjoint_left.mpr fun v hvA hvF => by
      rcases Finset.mem_biUnion.mp hvF with ⟨i, _, hvi⟩
      exact Finset.disjoint_left.mp (hFA_F i) hvA hvi
  have hFall_disj_FW : Disjoint Fall F_W :=
    Finset.disjoint_left.mpr fun v hvF hvW => by
      rcases Finset.mem_biUnion.mp hvF with ⟨i, _, hvi⟩
      exact Finset.disjoint_left.mp (hF_FW i) hvi hvW
  have hIA_disj_Iall : Disjoint I_A Iall :=
    Finset.disjoint_left.mpr fun v hvA hvI => by
      rcases Finset.mem_biUnion.mp hvI with ⟨i, _, hvi⟩
      exact Finset.disjoint_left.mp (hIA_I i) hvA hvi
  have hIall_disj_IW : Disjoint Iall I_W :=
    Finset.disjoint_left.mpr fun v hvI hvW => by
      rcases Finset.mem_biUnion.mp hvI with ⟨i, _, hvi⟩
      exact Finset.disjoint_left.mp (hI_IW i) hvi hvW
  have hIA_sub_M : I_A ⊆ Msum := by
    rw [← hI_part]; exact Finset.subset_union_left.trans Finset.subset_union_left
  have hIall_sub_M : Iall ⊆ Msum := by
    rw [← hI_part]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have hI_sub_M : ∀ i : K, I i ⊆ Msum := fun i =>
    (Finset.subset_biUnion_of_mem I (Finset.mem_univ i)).trans hIall_sub_M
  have hIW_sub_M : I_W ⊆ Msum := by
    rw [← hI_part]; exact Finset.subset_union_right
  have hII_disj' : ∀ i ∈ (Finset.univ : Finset K), ∀ j ∈ (Finset.univ : Finset K),
      i ≠ j → Disjoint (I i) (I j) := fun i _ j _ h => hI_I i j h
  have hQ_PK : ∀ {Dom : ObsDomain V} (M' : CausalModel G Dom) o,
      M'.Q (F_A ∪ Fall) o = M'.Q F_A o * ∏ i : K, M'.Q (F i) o := by
    intro Dom M' o
    have hl : NoCrossLatent G F_A Fall :=
      (noCrossLatent_biUnion_leftM Finset.univ F F_A fun i _ => (hlat_FA_F i).symm).symm
    rw [M'.Q_union_of_no_cross_confounder hFA_disj_Fall hl o,
      Q_biUnion_of_pairwiseM M' Finset.univ F (fun i _ j _ h => hF_F i j h)
        (fun i _ j _ h => hlat_F_F i j h) o]
  have hQ_PT : ∀ {Dom : ObsDomain V} (M' : CausalModel G Dom) o,
      M'.Q P_T o = M'.Q F_A o * (∏ i : K, M'.Q (F i) o) * M'.Q F_W o := by
    intro Dom M' o
    have hl : NoCrossLatent G (F_A ∪ Fall) F_W := by
      rintro u ⟨⟨a, ha, hua⟩, hw⟩
      rcases Finset.mem_union.mp ha with hA | hF
      · exact hlat_FA_FW u ⟨⟨a, hA, hua⟩, hw⟩
      · rcases Finset.mem_biUnion.mp hF with ⟨i, _, hi⟩
        exact hlat_F_FW i u ⟨⟨a, hi, hua⟩, hw⟩
    rw [← hF_part, M'.Q_union_of_no_cross_confounder
      (Finset.disjoint_union_left.mpr ⟨hFA_FW, hFall_disj_FW⟩) hl o, hQ_PK]
  have hQ_PS : ∀ {Dom : ObsDomain V} (M' : CausalModel G Dom) (S : Finset K) o,
      M'.Q (S.biUnion F ∪ F_W) o = (∏ i ∈ S, M'.Q (F i) o) * M'.Q F_W o := by
    intro Dom M' S o
    have hd : Disjoint (S.biUnion F) F_W :=
      Finset.disjoint_left.mpr fun v hvS hvW => by
        rcases Finset.mem_biUnion.mp hvS with ⟨i, _, hvi⟩
        exact Finset.disjoint_left.mp (hF_FW i) hvi hvW
    have hl : NoCrossLatent G (S.biUnion F) F_W :=
      noCrossLatent_biUnion_leftM S F F_W fun i _ => hlat_F_FW i
    rw [M'.Q_union_of_no_cross_confounder hd hl o,
      Q_biUnion_of_pairwiseM M' S F (fun i _ j _ h => hF_F i j h)
        (fun i _ j _ h => hlat_F_F i j h) o]
  -- Lift `D_anc : K → Finset V` to `D_sub : K → Finset I_A`!
  let D_sub : K → Finset {v : V // v ∈ I_A} := fun i =>
    Finset.univ.filter (fun v : {v : V // v ∈ I_A} => v.val ∈ D_anc i)
  have hpath_sub : Relation.ReflTransGen (MultiSplitSwapStep D_sub J ℱ)
      (fun i => decide (i ∈ J), false) (fun i => decide (i ∈ J), true) := by
    refine rtg_mono (fun st₁ st₂ hst => ?_) hpath
    rcases hst with ⟨S, hS, hcompat, hmatch, hw2, hs2⟩
    refine ⟨S, hS, ?_, hmatch, hw2, hs2⟩
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_biUnion.mp hv1 with ⟨i, hi, hvi⟩
    rcases Finset.mem_biUnion.mp hv2 with ⟨j, hj, hvj⟩
    have h1 : v.val ∈ (S ∩ J).biUnion D_anc :=
      Finset.mem_biUnion.mpr ⟨i, hi, (Finset.mem_filter.mp hvi).2⟩
    have h2 : v.val ∈ (S \ J).biUnion D_anc :=
      Finset.mem_biUnion.mpr ⟨j, hj, (Finset.mem_filter.mp hvj).2⟩
    exact Finset.disjoint_left.mp hcompat h1 h2
  -- Semantic identifiability proof
  intro Dom M₁ M₂ hpos₁ hpos₂ heq obs
  let T_A := ∀ v : {v : V // v ∈ I_A}, Dom.Dom v.val
  let T_I : K → Type := fun i => ∀ v : I i, Dom.Dom v.val
  let patchI : (∀ i : K, T_I i) → ObsAssign Dom → ObsAssign Dom := fun b o =>
    patchBiUnionM Finset.univ I hII_disj' (fun i => b i.val) o
  let p_fn : CausalModel G Dom → T_A → ℝ := fun M' a =>
    M'.Q F_A (patchM I_A a obs)
  let B_fn : CausalModel G Dom → ∀ i : K, T_A → T_I i → ℝ := fun M' i a bi =>
    M'.Q (F i) (patchM (I i) bi (patchM I_A a obs))
  let W_fn : CausalModel G Dom → (∀ i : K, T_I i) → ℝ := fun M' b =>
    ∑ xw : (∀ v : I_W, Dom.Dom v.val), M'.Q F_W (patchM I_W xw (patchI b obs))
  -- Verify anchor-coordinate locality `hdep1`, `hdep2`!
  have hB_dep : ∀ (M' : CausalModel G Dom) (i : K) (a₁ a₂ : T_A),
      (∀ r ∈ D_sub i, a₁ r = a₂ r) → ∀ bi, B_fn M' i a₁ bi = B_fn M' i a₂ bi := by
    intro M' i a₁ a₂ hag bi
    apply Q_dep_of_inter_subsetM M' (hdep_Fi i); intro v hv
    rcases Finset.mem_union.mp hv with hvDI | hvOut
    · rcases Finset.mem_union.mp hvDI with hvD | hvIi
      · have hvIA : v ∈ I_A := hD_sub i hvD
        have hvNotIi : v ∉ I i := Finset.disjoint_left.mp (hIA_I i) hvIA
        have hvSub : (⟨v, hvIA⟩ : {v : V // v ∈ I_A}) ∈ D_sub i :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvD⟩
        simp only [patchM, hvNotIi, hvIA, ↓reduceDIte]
        exact hag ⟨v, hvIA⟩ hvSub
      · simp [patchM, hvIi]
    · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
      have hvNotIi : v ∉ I i := fun h => hvNotM (hI_sub_M i h)
      have hvNotIA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
      simp [patchM, hvNotIi, hvNotIA]
  -- Verify `hK`!
  have hK_sem : ∀ o, M₁.QXY ((F_A ∪ Fall) \ I_A) (Finset.univ \ (F_A ∪ Fall)) o =
      M₂.QXY ((F_A ∪ Fall) \ I_A) (Finset.univ \ (F_A ∪ Fall)) o :=
    hK_id Dom M₁ M₂ hpos₁ hpos₂ heq
  have hK_eq : ∀ b : (∀ i : K, T_I i),
      ∑ a : T_A, p_fn M₁ a * (∏ i : K, B_fn M₁ i a (b i)) =
      ∑ a : T_A, p_fn M₂ a * (∏ i : K, B_fn M₂ i a (b i)) := by
    intro b
    have hK_eval : ∀ (M' : CausalModel G Dom),
        M'.QXY ((F_A ∪ Fall) \ I_A) (Finset.univ \ (F_A ∪ Fall)) (patchI b obs) =
        ∑ a : T_A, p_fn M' a * (∏ i : K, B_fn M' i a (b i)) := by
      intro M'
      rw [QXY_sum_patchM]
      have hset1 : Finset.univ \ (((F_A ∪ Fall) \ I_A) ∪ (Finset.univ \ (F_A ∪ Fall))) = I_A :=
        sdiff_sdiff_union_complM hIA_sub_PK
      have hset2 : Finset.univ \ (Finset.univ \ (F_A ∪ Fall)) = F_A ∪ Fall := by ext v; simp
      rw [hset2, ← Equiv.sum_comp (equivSubM Dom hset1).symm]
      apply Finset.sum_congr rfl; intro a _
      rw [patchM_equivSub hset1, hQ_PK]
      have hA_e : M'.Q F_A (patchM I_A a (patchI b obs)) = p_fn M' a := by
        apply Q_dep_of_inter_subsetM M' hdep_FA; intro v hv
        rcases Finset.mem_union.mp hv with hvA | hvOut
        · simp [patchM, hvA]
        · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
          have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
          have hvNotI : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
          simp [patchM, hvNotA, patchI, patchBiUnionM_notMem _ _ _ hvNotI]
      have hB_e : ∀ i : K, M'.Q (F i) (patchM I_A a (patchI b obs)) = B_fn M' i a (b i) := by
        intro i; apply Q_dep_of_inter_subsetM M' (hdep_Fi_full i); intro v hv
        rcases Finset.mem_union.mp hv with hvAI | hvOut
        · rcases Finset.mem_union.mp hvAI with hvA | hvIi
          · have hvNotIi : v ∉ I i := Finset.disjoint_left.mp (hIA_I i) hvA
            simp [patchM, hvA, hvNotIi]
          · have hvNotA : v ∉ I_A := Finset.disjoint_right.mp (hIA_I i) hvIi
            rw [patchM_notMem _ _ hvNotA]; simp only [patchM, hvIi, ↓reduceDIte]
            exact patchBiUnionM_mem hII_disj' (fun j => b j.val) obs (Finset.mem_univ i) hvIi
        · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
          have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
          have hvNotIi : v ∉ I i := fun h => hvNotM (hI_sub_M i h)
          have hvNotI : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
          simp [patchM, hvNotA, hvNotIi, patchI, patchBiUnionM_notMem _ _ _ hvNotI]
      rw [hA_e]; congr 1; apply Finset.prod_congr rfl; intro i _; exact hB_e i
    rw [← hK_eval M₁, ← hK_eval M₂]
    exact hK_sem (patchI b obs)
  -- Verify `hX`!
  have hX_eq : ∀ S ∈ ℱ, ∀ (a : T_A) (bR : ∀ i : (Finset.univ \ S : Finset K), T_I i),
      ∑ bS : (∀ i : S, T_I i), (∏ i : S, B_fn M₁ i.val a (bS i)) * W_fn M₁ (mergeSub S bS bR) =
      ∑ bS : (∀ i : S, T_I i), (∏ i : S, B_fn M₂ i.val a (bS i)) * W_fn M₂ (mergeSub S bS bR) := by
    intro S hS a bR
    have hX_sem : ∀ o, M₁.QXY ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W))
          (Finset.univ \ (S.biUnion F ∪ F_W)) o =
        M₂.QXY ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W))
          (Finset.univ \ (S.biUnion F ∪ F_W)) o :=
      hX_id S hS Dom M₁ M₂ hpos₁ hpos₂ heq
    have hS_disj' : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I i) (I j) := fun i _ j _ h => hI_I i j h
    have hR_disj' : ∀ i ∈ (Finset.univ \ S : Finset K), ∀ j ∈ (Finset.univ \ S : Finset K),
        i ≠ j → Disjoint (I i) (I j) := fun i _ j _ h => hI_I i j h
    let o0 : ObsAssign Dom := patchM I_A a (patchBiUnionM (Finset.univ \ S) I hR_disj' bR obs)
    have hX_eval : ∀ (M' : CausalModel G Dom),
        M'.QXY ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) (Finset.univ \ (S.biUnion F ∪ F_W)) o0 =
        ∑ bS : (∀ i : S, T_I i), (∏ i : S, B_fn M' i.val a (bS i)) * W_fn M' (mergeSub S bS bR) := by
      intro M'
      rw [QXY_sum_patchM]
      have hSI_sub : S.biUnion I ∪ I_W ⊆ S.biUnion F ∪ F_W := by
        refine Finset.union_subset (Finset.biUnion_subset.mpr fun i hi => ?_)
          (hIW_sub_FW.trans Finset.subset_union_right)
        exact (hI_sub_PS i).trans (Finset.union_subset_union (Finset.subset_biUnion_of_mem F hi) le_rfl)
      have hset1 : Finset.univ \ (((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) ∪
          (Finset.univ \ (S.biUnion F ∪ F_W))) = S.biUnion I ∪ I_W :=
        sdiff_sdiff_union_complM hSI_sub
      have hset2 : Finset.univ \ (Finset.univ \ (S.biUnion F ∪ F_W)) = S.biUnion F ∪ F_W := by ext v; simp
      have hd_SI_IW : Disjoint (S.biUnion I) I_W :=
        Finset.disjoint_left.mpr fun v hvS hvW => by
          rcases Finset.mem_biUnion.mp hvS with ⟨i, _, hvi⟩
          exact Finset.disjoint_left.mp (hI_IW i) hvi hvW
      rw [hset2, ← Equiv.sum_comp (equivSubM Dom hset1).symm,
        ← Equiv.sum_comp (splitDisjM hd_SI_IW).symm, Fintype.sum_prod_type,
        ← Equiv.sum_comp (splitBiUnionM S I hS_disj').symm]
      apply Finset.sum_congr rfl; intro bS _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro xw _
      rw [patchM_equivSub hset1, patchM_union hd_SI_IW, hQ_PS, ← Finset.prod_coe_sort]
      have hB_e : ∀ i : S,
          M'.Q (F i.val) (patchBiUnionM S I hS_disj' bS (patchM I_W xw o0)) =
          B_fn M' i.val a (bS i) := by
        intro i; apply Q_dep_of_inter_subsetM M' (hdep_Fi_full i.val); intro v hv
        rcases Finset.mem_union.mp hv with hvAI | hvOut
        · rcases Finset.mem_union.mp hvAI with hvA | hvIi
          · have hvNotSI : v ∉ S.biUnion I := fun h => by
              rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩
              exact Finset.disjoint_left.mp (hIA_I j) hvA hj
            have hvNotIW : v ∉ I_W := Finset.disjoint_left.mp hIA_IW hvA
            have hvNotIi : v ∉ I i.val := Finset.disjoint_left.mp (hIA_I i.val) hvA
            rw [patchBiUnionM_notMem _ _ _ hvNotSI, patchM_notMem _ _ hvNotIW]
            simp [o0, patchM, hvA, hvNotIi]
          · rw [patchBiUnionM_mem hS_disj' bS _ i.2 hvIi]; simp only [patchM, hvIi, ↓reduceDIte]
        · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
          have hvNotSI : v ∉ S.biUnion I := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hI_sub_M j hj)
          have hvNotIW : v ∉ I_W := fun h => hvNotM (hIW_sub_M h)
          have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
          have hvNotRI : v ∉ (Finset.univ \ S).biUnion I := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hI_sub_M j hj)
          have hvNotIi : v ∉ I i.val := fun h => hvNotM (hI_sub_M i.val h)
          rw [patchBiUnionM_notMem _ _ _ hvNotSI, patchM_notMem _ _ hvNotIW]
          simp [o0, patchM, hvNotA, hvNotIi, patchBiUnionM_notMem _ _ _ hvNotRI]
      have hW_e :
          M'.Q F_W (patchBiUnionM S I hS_disj' bS (patchM I_W xw o0)) =
          M'.Q F_W (patchM I_W xw (patchI (mergeSub S bS bR) obs)) := by
        apply Q_dep_of_inter_subsetM M' hdep_FW; intro v hv
        rcases Finset.mem_union.mp hv with hvIW | hvOut
        · rcases Finset.mem_union.mp hvIW with hvIall | hvIW'
          · rcases Finset.mem_biUnion.mp hvIall with ⟨i, _, hvi⟩
            have hvNotIW : v ∉ I_W := Finset.disjoint_left.mp (hI_IW i) hvi
            have hvNotA : v ∉ I_A := Finset.disjoint_right.mp (hIA_I i) hvi
            rw [patchM_notMem _ _ hvNotIW]
            dsimp only [patchI]
            rw [patchBiUnionM_mem hII_disj' _ _ (Finset.mem_univ i) hvi]
            by_cases hiS : i ∈ S
            · rw [patchBiUnionM_mem hS_disj' bS _ hiS hvi]; simp [mergeSub, hiS]
            · have hvNotSI : v ∉ S.biUnion I := fun h => by
                rcases Finset.mem_biUnion.mp h with ⟨j, hjS, hvj⟩
                have hji : j ≠ i := fun h => hiS (h ▸ hjS)
                exact Finset.disjoint_left.mp (hI_I j i hji) hvj hvi
              have hiR : i ∈ (Finset.univ \ S : Finset K) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiS⟩
              rw [patchBiUnionM_notMem _ _ _ hvNotSI, patchM_notMem _ _ hvNotIW]
              dsimp only [o0]
              rw [patchM_notMem _ _ hvNotA, patchBiUnionM_mem hR_disj' bR _ hiR hvi]
              simp [mergeSub, hiS]
          · have hvNotSI : v ∉ S.biUnion I := fun h => by
              rcases Finset.mem_biUnion.mp h with ⟨j, _, hvj⟩
              exact Finset.disjoint_left.mp (hI_IW j) hvj hvIW'
            rw [patchBiUnionM_notMem _ _ _ hvNotSI]; simp [patchM, hvIW']
        · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
          have hvNotSI : v ∉ S.biUnion I := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hI_sub_M j hj)
          have hvNotIW : v ∉ I_W := fun h => hvNotM (hIW_sub_M h)
          have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
          have hvNotRI : v ∉ (Finset.univ \ S).biUnion I := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hI_sub_M j hj)
          have hvNotI : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
          rw [patchBiUnionM_notMem _ _ _ hvNotSI, patchM_notMem _ _ hvNotIW,
            patchM_notMem _ _ hvNotIW]
          simp [o0, patchM, hvNotA, patchI, patchBiUnionM_notMem _ _ _ hvNotRI,
            patchBiUnionM_notMem _ _ _ hvNotI]
      change (∏ i : S, M'.Q (F i.val) (patchBiUnionM S I hS_disj' bS (patchM I_W xw o0))) *
        M'.Q F_W (patchBiUnionM S I hS_disj' bS (patchM I_W xw o0)) = _
      rw [hW_e]; congr 1; apply Finset.prod_congr rfl; intro i _; exact hB_e i
    rw [← hX_eval M₁, ← hX_eval M₂]
    exact hX_sem o0
  -- Evaluate target `M'.QXY X_T (univ \ P_T) obs`!
  have hT_eval : ∀ (M' : CausalModel G Dom),
      M'.QXY X_T (Finset.univ \ P_T) obs =
      ∑ a : T_A, ∑ b : (∀ i : K, T_I i), p_fn M' a * (∏ i : K, B_fn M' i a (b i)) * W_fn M' b := by
    intro M'
    rw [QXY_sum_patchM]
    have hset1 : Finset.univ \ (X_T ∪ (Finset.univ \ P_T)) = I_A ∪ Iall ∪ I_W := by
      rw [hI_part]; ext v; simp only [Msum, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
      tauto
    have hset2 : Finset.univ \ (Finset.univ \ P_T) = P_T := by ext v; simp
    have hd_AI_IW : Disjoint (I_A ∪ Iall) I_W := Finset.disjoint_union_left.mpr ⟨hIA_IW, hIall_disj_IW⟩
    rw [hset2, ← Equiv.sum_comp (equivSubM Dom hset1).symm,
      ← Equiv.sum_comp (splitDisjM hd_AI_IW).symm, Fintype.sum_prod_type,
      ← Equiv.sum_comp (splitDisjM hIA_disj_Iall).symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    rw [← Equiv.sum_comp (splitBiUnionM Finset.univ I hII_disj').symm]
    let hbiEquiv : (∀ i : (Finset.univ : Finset K), T_I i.val) ≃ (∀ i : K, T_I i) :=
      { toFun := fun f i => f ⟨i, Finset.mem_univ i⟩
        invFun := fun g i => g i.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp hbiEquiv.symm]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro xw _
    rw [patchM_equivSub hset1, patchM_union hd_AI_IW, patchM_union hIA_disj_Iall, hQ_PT]
    have hA_e : M'.Q F_A (patchM I_A a (patchI b (patchM I_W xw obs))) = p_fn M' a := by
      apply Q_dep_of_inter_subsetM M' hdep_FA; intro v hv
      rcases Finset.mem_union.mp hv with hvA | hvOut
      · simp [patchM, hvA]
      · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
        have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
        have hvNotI : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
        have hvNotIW : v ∉ I_W := fun h => hvNotM (hIW_sub_M h)
        simp [patchM, hvNotA, hvNotIW, patchI, patchBiUnionM_notMem _ _ _ hvNotI]
    have hB_e : ∀ i : K, M'.Q (F i) (patchM I_A a (patchI b (patchM I_W xw obs))) = B_fn M' i a (b i) := by
      intro i; apply Q_dep_of_inter_subsetM M' (hdep_Fi_full i); intro v hv
      rcases Finset.mem_union.mp hv with hvAI | hvOut
      · rcases Finset.mem_union.mp hvAI with hvA | hvIi
        · have hvNotIi : v ∉ I i := Finset.disjoint_left.mp (hIA_I i) hvA
          simp [patchM, hvA, hvNotIi]
        · have hvNotA : v ∉ I_A := Finset.disjoint_right.mp (hIA_I i) hvIi
          rw [patchM_notMem _ _ hvNotA]; simp only [patchM, hvIi, ↓reduceDIte]
          exact patchBiUnionM_mem hII_disj' (fun j => b j.val) _ (Finset.mem_univ i) hvIi
      · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
        have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
        have hvNotIi : v ∉ I i := fun h => hvNotM (hI_sub_M i h)
        have hvNotI : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
        have hvNotIW : v ∉ I_W := fun h => hvNotM (hIW_sub_M h)
        simp [patchM, hvNotA, hvNotIi, hvNotIW, patchI, patchBiUnionM_notMem _ _ _ hvNotI]
    have hW_e : M'.Q F_W (patchM I_A a (patchI b (patchM I_W xw obs))) =
        M'.Q F_W (patchM I_W xw (patchI b obs)) := by
      apply Q_dep_of_inter_subsetM M' hdep_FW; intro v hv
      rcases Finset.mem_union.mp hv with hvIIW | hvOut
      · rcases Finset.mem_union.mp hvIIW with hvIall | hvIW'
        · rcases Finset.mem_biUnion.mp hvIall with ⟨i, _, hvi⟩
          have hvNotA : v ∉ I_A := Finset.disjoint_right.mp (hIA_I i) hvi
          have hvNotIW : v ∉ I_W := Finset.disjoint_left.mp (hI_IW i) hvi
          rw [patchM_notMem _ _ hvNotA, patchM_notMem _ _ hvNotIW]
          dsimp only [patchI]
          rw [patchBiUnionM_mem hII_disj' _ _ (Finset.mem_univ i) hvi,
            patchBiUnionM_mem hII_disj' _ _ (Finset.mem_univ i) hvi]
        · have hvNotA : v ∉ I_A := Finset.disjoint_right.mp hIA_IW hvIW'
          have hvNotI : v ∉ Iall := Finset.disjoint_right.mp hIall_disj_IW hvIW'
          rw [patchM_notMem _ _ hvNotA]
          dsimp only [patchI]
          rw [patchBiUnionM_notMem _ _ _ hvNotI]; simp [patchM, hvIW']
      · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
        have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
        have hvNotI : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
        have hvNotIW : v ∉ I_W := fun h => hvNotM (hIW_sub_M h)
        simp [patchM, hvNotA, hvNotIW, patchI, patchBiUnionM_notMem _ _ _ hvNotI]
    change M'.Q F_A (patchM I_A a (patchI b (patchM I_W xw obs))) *
      (∏ i : K, M'.Q (F i) (patchM I_A a (patchI b (patchM I_W xw obs)))) *
      M'.Q F_W (patchM I_A a (patchI b (patchM I_W xw obs))) = _
    rw [hA_e, hW_e]; congr 2; apply Finset.prod_congr rfl; intro i _; exact hB_e i
  rw [hT_eval M₁, hT_eval M₂]
  exact tensorMultiSplitSwapProj_eq D_sub J ℱ (p_fn M₁) (p_fn M₂) (B_fn M₁) (B_fn M₂)
    (hB_dep M₁) (hB_dep M₂) (W_fn M₁) (W_fn M₂) hK_eq hX_eq hpath_sub

/-- **Block-Partition `m`-Way ADMG Multi-Split Rule (`admgMultiSplitBlockFactorSwapProj_PGIdentifiable`):**
Direct specialization when `I_A = ⋃_{r ∈ R} I_A_blk r` (pairwise disjoint) and each branch `i : K`
depends only on anchor block `I_A_blk (ρ i)`. -/
theorem admgMultiSplitBlockFactorSwapProj_PGIdentifiable
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {K R : Type} [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R]
    {X_T P_T F_A F_W I_W : Finset V} {I_A_blk : R → Finset V} {F I : K → Finset V}
    (ρ : K → R) (J : Finset K) (ℱ : Finset (Finset K))
    (hX_sub : X_T ⊆ P_T)
    (hF_part : F_A ∪ Finset.univ.biUnion F ∪ F_W = P_T)
    (hFA_F : ∀ i : K, Disjoint F_A (F i))
    (hFA_FW : Disjoint F_A F_W)
    (hF_F : ∀ i j : K, i ≠ j → Disjoint (F i) (F j))
    (hF_FW : ∀ i : K, Disjoint (F i) F_W)
    (hlat_FA_F : ∀ i : K, NoCrossLatent G F_A (F i))
    (hlat_FA_FW : NoCrossLatent G F_A F_W)
    (hlat_F_F : ∀ i j : K, i ≠ j → NoCrossLatent G (F i) (F j))
    (hlat_F_FW : ∀ i : K, NoCrossLatent G (F i) F_W)
    (hIA_disj : ∀ r₁ r₂ : R, r₁ ≠ r₂ → Disjoint (I_A_blk r₁) (I_A_blk r₂))
    (hI_part : Finset.univ.biUnion I_A_blk ∪ Finset.univ.biUnion I ∪ I_W = P_T \ X_T)
    (hIA_I : ∀ i : K, Disjoint (Finset.univ.biUnion I_A_blk) (I i))
    (hIA_IW : Disjoint (Finset.univ.biUnion I_A_blk) I_W)
    (hI_I : ∀ i j : K, i ≠ j → Disjoint (I i) (I j))
    (hI_IW : ∀ i : K, Disjoint (I i) I_W)
    (hIA_sub_PK : Finset.univ.biUnion I_A_blk ⊆ F_A ∪ Finset.univ.biUnion F)
    (hI_sub_PS : ∀ i : K, I i ⊆ F i ∪ F_W)
    (hIW_sub_FW : I_W ⊆ F_W)
    (hdep_FA : (F_A ∪ paSet G F_A) ∩ (P_T \ X_T) ⊆ Finset.univ.biUnion I_A_blk)
    (hdep_Fi : ∀ i : K, (F i ∪ paSet G (F i)) ∩ (P_T \ X_T) ⊆ I_A_blk (ρ i) ∪ I i)
    (hdep_FW : (F_W ∪ paSet G F_W) ∩ (P_T \ X_T) ⊆ Finset.univ.biUnion I ∪ I_W)
    (hK_id : PGIdentifiable G 𝒟 ((F_A ∪ Finset.univ.biUnion F) \ Finset.univ.biUnion I_A_blk)
      (Finset.univ \ (F_A ∪ Finset.univ.biUnion F)))
    (hX_id : ∀ S ∈ ℱ, PGIdentifiable G 𝒟 ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W))
      (Finset.univ \ (S.biUnion F ∪ F_W)))
    (hpath : Relation.ReflTransGen (MultiSplitSwapStep (fun i : K => ({ρ i} : Finset R)) J ℱ)
      (fun i => decide (i ∈ J), false) (fun i => decide (i ∈ J), true)) :
    PGIdentifiable G 𝒟 X_T (Finset.univ \ P_T) := by
  have hpath' : Relation.ReflTransGen (MultiSplitSwapStep (fun i : K => I_A_blk (ρ i)) J ℱ)
      (fun i => decide (i ∈ J), false) (fun i => decide (i ∈ J), true) := by
    refine rtg_mono (fun st₁ st₂ hst => ?_) hpath
    rcases hst with ⟨S, hS, hcompat, hmatch, hw2, hs2⟩
    refine ⟨S, hS, ?_, hmatch, hw2, hs2⟩
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_biUnion.mp hv1 with ⟨i, hi, hvi⟩
    rcases Finset.mem_biUnion.mp hv2 with ⟨j, hj, hvj⟩
    have hne : ρ i ≠ ρ j := by
      intro heq
      have h1 : ρ i ∈ (S ∩ J).biUnion (fun x => ({ρ x} : Finset R)) :=
        Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_singleton_self _⟩
      have h2 : ρ i ∈ (S \ J).biUnion (fun x => ({ρ x} : Finset R)) :=
        Finset.mem_biUnion.mpr ⟨j, hj, by rw [heq]; exact Finset.mem_singleton_self _⟩
      exact Finset.disjoint_left.mp hcompat h1 h2
    exact Finset.disjoint_left.mp (hIA_disj (ρ i) (ρ j) hne) hvi hvj
  exact admgMultiSplitFactorSwapProj_PGIdentifiable (D_anc := fun i => I_A_blk (ρ i)) J ℱ
    hX_sub hF_part hFA_F hFA_FW hF_F hF_FW hlat_FA_F hlat_FA_FW hlat_F_F hlat_F_FW
    hI_part hIA_I hIA_IW hI_I hI_IW hIA_sub_PK hI_sub_PS hIW_sub_FW
    (fun i => Finset.subset_biUnion_of_mem I_A_blk (Finset.mem_univ (ρ i)))
    hdep_FA hdep_Fi hdep_FW hK_id hX_id hpath'

/-- **Level-5 All-Models Calculus `TCMultiSplit := TC + ADMG MultiSplitFactorSwapProj`:**
Replaces BOTH `factorSwapProj` and `splitFactorSwapProj` of `TCUnified` with ONE single strictly
more general hypergraph-dependency multi-split swap-and-projection rule! -/
inductive TCMultiSplitDerivable (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V)) :
    Finset V → Finset V → Prop
  | input {p : Finset V × Finset V} : p ∈ 𝒟 → Disjoint p.1 p.2 →
      TCMultiSplitDerivable G 𝒟 p.1 (Finset.univ \ p.2)
  | empty (P : Finset V) : TCMultiSplitDerivable G 𝒟 ∅ P
  | canon_down {X P : Finset V} : X ⊆ P → TCMultiSplitDerivable G 𝒟 X P →
      TCMultiSplitDerivable G 𝒟 X (G.ancIn P X)
  | canon_up {X P : Finset V} : X ⊆ P → TCMultiSplitDerivable G 𝒟 X (G.ancIn P X) →
      TCMultiSplitDerivable G 𝒟 X P
  | r1 {X P X' : Finset V} : X ⊆ P → X' ⊆ X → TCMultiSplitDerivable G 𝒟 X P →
      TCMultiSplitDerivable G 𝒟 X' P
  | r2 {X P : Finset V} (C : Finset V) : X ⊆ P → G.ancIn P X = P → TCMultiSplitDerivable G 𝒟 X P →
      TCMultiSplitDerivable G 𝒟 (PGIDHorizon.latProjCCompOfSet G (P \ X) X C)
        (latProjBlock G (P \ X) (PGIDHorizon.latProjCCompOfSet G (P \ X) X C))
  | r4 {X S₁ S₂ : Finset V} : Disjoint S₁ S₂ → NoCrossLatent G S₁ S₂ →
      (∀ v ∈ S₁, ∀ w ∈ S₂, G.dir w v → w ∈ X) → (∀ v ∈ S₂, ∀ w ∈ S₁, G.dir w v → w ∈ X) →
      TCMultiSplitDerivable G 𝒟 X (S₁ ∪ S₂) →
      TCMultiSplitDerivable G 𝒟 (openIdx G X (S₁ ∪ S₂) S₁) S₁ →
      TCMultiSplitDerivable G 𝒟 (openIdx G X (S₁ ∪ S₂) S₂) S₂
  | r3 {A Mid L X : Finset V} : Disjoint A Mid → Disjoint A L → Disjoint Mid L →
      NoCrossLatent G A Mid → NoCrossLatent G A L → NoCrossLatent G Mid L →
      TCMultiSplitDerivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (A ∪ Mid)) (A ∪ Mid) →
      TCMultiSplitDerivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (Mid ∪ L)) (Mid ∪ L) →
      TCMultiSplitDerivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) Mid) Mid →
      TCMultiSplitDerivable G 𝒟 X (A ∪ Mid ∪ L)
  | hg {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Finset V} (X : Finset V)
      (𝒥 : Finset (Finset ι)) : BlockPartition G S →
      (∀ J ∈ 𝒥, TCMultiSplitDerivable G 𝒟 (openIdx G X (Finset.univ.biUnion S) (J.biUnion S))
        (J.biUnion S)) →
      Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true) →
      TCMultiSplitDerivable G 𝒟 X (Finset.univ.biUnion S)
  | multiSplitFactorSwapProj {K : Type} [Fintype K] [DecidableEq K]
      {X_T P_T F_A F_W I_A I_W : Finset V} {F I D_anc : K → Finset V}
      (J : Finset K) (ℱ : Finset (Finset K)) :
      X_T ⊆ P_T →
      F_A ∪ Finset.univ.biUnion F ∪ F_W = P_T →
      (∀ i, Disjoint F_A (F i)) → Disjoint F_A F_W →
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) → (∀ i, Disjoint (F i) F_W) →
      (∀ i, NoCrossLatent G F_A (F i)) → NoCrossLatent G F_A F_W →
      (∀ i j, i ≠ j → NoCrossLatent G (F i) (F j)) → (∀ i, NoCrossLatent G (F i) F_W) →
      I_A ∪ Finset.univ.biUnion I ∪ I_W = P_T \ X_T →
      (∀ i, Disjoint I_A (I i)) → Disjoint I_A I_W →
      (∀ i j, i ≠ j → Disjoint (I i) (I j)) → (∀ i, Disjoint (I i) I_W) →
      I_A ⊆ F_A ∪ Finset.univ.biUnion F →
      (∀ i, I i ⊆ F i ∪ F_W) → I_W ⊆ F_W →
      (∀ i, D_anc i ⊆ I_A) →
      (F_A ∪ paSet G F_A) ∩ (P_T \ X_T) ⊆ I_A →
      (∀ i, (F i ∪ paSet G (F i)) ∩ (P_T \ X_T) ⊆ D_anc i ∪ I i) →
      (F_W ∪ paSet G F_W) ∩ (P_T \ X_T) ⊆ Finset.univ.biUnion I ∪ I_W →
      TCMultiSplitDerivable G 𝒟 ((F_A ∪ Finset.univ.biUnion F) \ I_A) (F_A ∪ Finset.univ.biUnion F) →
      (∀ S ∈ ℱ, TCMultiSplitDerivable G 𝒟 ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) (S.biUnion F ∪ F_W)) →
      Relation.ReflTransGen (MultiSplitSwapStep D_anc J ℱ)
        (fun i => decide (i ∈ J), false) (fun i => decide (i ∈ J), true) →
      TCMultiSplitDerivable G 𝒟 X_T P_T

/-- `TCMultiSplit` identifies target `(X, Y)`. -/
def TCMultiSplitIdentifies (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V))
    (X Y : Finset V) : Prop :=
  TCMultiSplitDerivable G 𝒟 X (Finset.univ \ Y)

/-- **Full Soundness of `TCMultiSplit` on ALL Semi-Markovian ADMGs (`TCMultiSplitDerivable.sound`):** -/
theorem TCMultiSplitDerivable.sound {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X P : Finset V} (h : TCMultiSplitDerivable G 𝒟 X P) :
    PGIdentifiable G 𝒟 X (Finset.univ \ P) := by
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
  | multiSplitFactorSwapProj J ℱ hX hFp hFAF hFAFW hFF hFFW lFAF lFAFW lFF lFFW
      hIp hIAI hIAIW hII hIIW hIAPK hIPS hIWFW hDsub hdFA hdFi hdFW _ _ hpath ihK ihX =>
    exact admgMultiSplitFactorSwapProj_PGIdentifiable J ℱ hX hFp hFAF hFAFW hFF hFFW
      lFAF lFAFW lFF lFFW hIp hIAI hIAIW hII hIIW hIAPK hIPS hIWFW hDsub hdFA hdFi hdFW
      ihK ihX hpath

theorem TCMultiSplitIdentifies.sound {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X Y : Finset V} (h : TCMultiSplitIdentifies G 𝒟 X Y) : PGIdentifiable G 𝒟 X Y := by
  have := TCMultiSplitDerivable.sound h; rwa [compl_compl'] at this

/-- **Every `TCUnified`-derivable atom is `TCMultiSplit`-derivable (`TCUnifiedDerivable.toTCMultiSplit`):**
Both `factorSwapProj` (`D_anc _ = I_A`) and `splitFactorSwapProj` (`D_anc i = if i ∈ J then I_AL else I_AR`)
embed directly into the single `multiSplitFactorSwapProj` constructor! -/
theorem TCUnifiedDerivable.toTCMultiSplit {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V} (h : TCUnifiedDerivable G 𝒟 X P) :
    TCMultiSplitDerivable G 𝒟 X P := by
  induction h with
  | input hp hd => exact TCMultiSplitDerivable.input hp hd
  | empty P => exact TCMultiSplitDerivable.empty P
  | canon_down hXP _ ih => exact TCMultiSplitDerivable.canon_down hXP ih
  | canon_up hXP _ ih => exact TCMultiSplitDerivable.canon_up hXP ih
  | r1 hXP hX'X _ ih => exact TCMultiSplitDerivable.r1 hXP hX'X ih
  | r2 C hXP hanc _ ih => exact TCMultiSplitDerivable.r2 C hXP hanc ih
  | r4 hd hl h12 h21 _ _ ihT ih1 => exact TCMultiSplitDerivable.r4 hd hl h12 h21 ihT ih1
  | r3 hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
    exact TCMultiSplitDerivable.r3 hAM hAL hML lAM lAL lML ih1 ih2 ih3
  | hg X 𝒥 hP _ hr ih => exact TCMultiSplitDerivable.hg X 𝒥 hP ih hr
  | @factorSwapProj K _ _ X_T P_T F_A F_W I_A I_W F I J ℱ hX hFp hFAF hFAFW hFF hFFW
      lFAF lFAFW lFF lFFW hIp hIAI hIAIW hII hIIW hIAPK hIPS hIWFW hdFA hdFi hdFW _ _ hpath ihK ihX =>
    have hpath' : Relation.ReflTransGen (MultiSplitSwapStep (fun _ : K => I_A) J ℱ)
        (fun i => decide (i ∈ J), false) (fun i => decide (i ∈ J), true) := by
      refine rtg_mono (fun st₁ st₂ hst => ?_) hpath
      rcases hst with ⟨S, hS, hSJ, hmatch, hw2, hs2⟩
      refine ⟨S, hS, ?_, hmatch, hw2, hs2⟩
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_biUnion.mp hv1 with ⟨i, hi, _⟩
      rcases Finset.mem_biUnion.mp hv2 with ⟨j, hj, _⟩
      rcases hSJ with hsub | hdisj
      · exact (Finset.mem_sdiff.mp hj).2 (hsub (Finset.mem_sdiff.mp hj).1)
      · exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hi).1 (Finset.mem_inter.mp hi).2
    exact TCMultiSplitDerivable.multiSplitFactorSwapProj (D_anc := fun _ : K => I_A) J ℱ
      hX hFp hFAF hFAFW hFF hFFW lFAF lFAFW lFF lFFW hIp hIAI hIAIW hII hIIW
      hIAPK hIPS hIWFW (fun _ => le_rfl) hdFA hdFi hdFW ihK ihX hpath'
  | @splitFactorSwapProj K _ _ X_T P_T F_A F_W I_AL I_AR I_W F I J ℱ hX hFp hFAF hFAFW hFF hFFW
      lFAF lFAFW lFF lFFW hLR hIp hIAI hIAIW hII hIIW hIAPK hIPS hIWFW hdFA hdFiL hdFiR hdFW
      _ _ hpath ihK ihX =>
    let D_anc : K → Finset V := fun i => if i ∈ J then I_AL else I_AR
    have hDsub : ∀ i : K, D_anc i ⊆ I_AL ∪ I_AR := fun i => by
      dsimp only [D_anc]; split_ifs
      · exact Finset.subset_union_left
      · exact Finset.subset_union_right
    have hdFi : ∀ i : K, (F i ∪ paSet G (F i)) ∩ (P_T \ X_T) ⊆ D_anc i ∪ I i := fun i => by
      dsimp only [D_anc]; split_ifs with hi
      · exact hdFiL i hi
      · exact hdFiR i hi
    have hpath' : Relation.ReflTransGen (MultiSplitSwapStep D_anc J ℱ)
        (fun i => decide (i ∈ J), false) (fun i => decide (i ∈ J), true) := by
      refine rtg_mono (fun st₁ st₂ hst => ?_) hpath
      rcases hst with ⟨S, hS, hmatch, hw2, hs2⟩
      refine ⟨S, hS, ?_, hmatch, hw2, hs2⟩
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_biUnion.mp hv1 with ⟨i, hi, hvi⟩
      rcases Finset.mem_biUnion.mp hv2 with ⟨j, hj, hvj⟩
      have hiJ : i ∈ J := (Finset.mem_inter.mp hi).2
      have hjJ : j ∉ J := (Finset.mem_sdiff.mp hj).2
      simp only [D_anc, hiJ, ↓reduceIte] at hvi
      simp only [D_anc, hjJ, ↓reduceIte] at hvj
      exact Finset.disjoint_left.mp hLR hvi hvj
    exact TCMultiSplitDerivable.multiSplitFactorSwapProj (D_anc := D_anc) J ℱ
      hX hFp hFAF hFAFW hFF hFFW lFAF lFAFW lFF lFFW hIp hIAI hIAIW hII hIIW
      hIAPK hIPS hIWFW hDsub hdFA hdFi hdFW ihK ihX hpath'

theorem TCUnifiedIdentifies.toTCMultiSplit {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V} (h : TCUnifiedIdentifies G 𝒟 X Y) :
    TCMultiSplitIdentifies G 𝒟 X Y :=
  TCUnifiedDerivable.toTCMultiSplit h

end MultiSplitADMGLifting

/-! ### Part 3: Strict Level-5 Separation `TCUnified ⊊ TCMultiSplit` at `n = 7` (`G7_MS`) -/

section Separation7Node

/-- Directed edges of the 7-node multi-split witness `G7_MS`:
`0 = A₀`, `1 = A₁`, `2 = B₀`, `3 = B₁`, `4 = B₂`, `5 = B₃`, `6 = E`.
Edges: `0 → 1`, `0 → 2, 3, 4`, `1 → 5`, `{2, 3, 4, 5} → 6`. -/
def g7MsDir (u v : Fin 7) : Bool :=
  (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) ||
  (u == 1 && v == 5) ||
  ((u == 2 || u == 3 || u == 4 || u == 5) && v == 6)

/-- **7-Node Hybrid Multi-Split Witness DAG `G7_MS`:**
Two correlated anchors `A₀ → A₁` (`0 → 1`), three branches `B₀, B₁, B₂` (`2, 3, 4`) under `A₀`,
one branch `B₃` (`5`) under `A₁`, and sink `E` (`6`) with parents `{2, 3, 4, 5}`. -/
def G7_MS : SemiMarkovianGraph (Fin 7) Empty where
  dir u v := g7MsDir u v = true
  decDir u v := inferInstanceAs (Decidable (g7MsDir u v = true))
  acyclic := by
    intro v h
    have hstep : ∀ a b : Fin 7, g7MsDir a b = true → a.val < b.val := by decide
    have hlt : ∀ u w : Fin 7, Relation.TransGen (fun a b => g7MsDir a b = true) u w → u.val < w.val := by
      intro u w hr; induction hr with
      | single hab => exact hstep _ _ hab
      | tail _ hab ih => exact lt_trans ih (hstep _ _ hab)
    exact lt_irrefl _ (hlt v v h)
  uChild₁ u := u.elim
  uChild₂ u := u.elim
  uChild_ne u := u.elim

/-- The 4 branch vertices `{2, 3, 4, 5} ⊆ Fin 7`. -/
def B4 : Finset (Fin 7) := {2, 3, 4, 5}

/-- The 5-premise input set `S7_MS` on `G7_MS`:
`K = P(B₀, B₁, B₂, B₃ | do(E))` plus `X_S` for `S ∈ {{0}, {1, 3}, {2, 3}, {0, 1, 3}}`. -/
def S7_MS : Finset (Finset (Fin 7) × Finset (Fin 7)) :=
  { ({2, 3, 4, 5}, {6}),
    ({6}, {0, 1, 3, 4, 5}),
    ({6}, {0, 1, 2, 4}),
    ({6}, {0, 1, 2, 3}),
    ({6}, {0, 1, 4}) }

/-- The 4-subset premise family `ℱ_MS = {{0}, {1, 3}, {2, 3}, {0, 1, 3}}` on `Fin 4`. -/
def F_MS : Finset (Finset (Fin 4)) :=
  { {0}, {1, 3}, {2, 3}, {0, 1, 3} }

/-- **Explicit 5-step `MultiSplitSwapStep` path for `G7_MS` (`J = {0, 1}`, `D = ![{0}, {0}, {0}, {1}]`):**
`(T,T,F,F; F) →[{2,3}] (T,T,T,T; T) →[{0,1,3}] (F,F,T,F; F) →[{1,3}] (F,T,T,T; T)
 →[{2,3}] (F,T,F,F; F) →[{0}] (T,T,F,F; T)`. -/
theorem g7_ms_swapPath :
    Relation.ReflTransGen
      (MultiSplitSwapStep (![({0} : Finset (Fin 7)), {0}, {0}, {1}]) ({0, 1} : Finset (Fin 4)) F_MS)
      (fun i => decide (i ∈ ({0, 1} : Finset (Fin 4))), false)
      (fun i => decide (i ∈ ({0, 1} : Finset (Fin 4))), true) := by
  let D : Fin 4 → Finset (Fin 7) := ![{0}, {0}, {0}, {1}]
  let J : Finset (Fin 4) := {0, 1}
  let s0 : Fin 4 → Bool := fun i => decide (i ∈ J)
  let s1 : Fin 4 → Bool := ![true, true, true, true]
  let s2 : Fin 4 → Bool := ![false, false, true, false]
  let s3 : Fin 4 → Bool := ![false, true, true, true]
  let s4 : Fin 4 → Bool := ![false, true, false, false]
  have h1 : MultiSplitSwapStep D J F_MS (s0, false) (s1, true) :=
    ⟨{2, 3}, by decide, by decide, by intro i hi; fin_cases i <;> simp_all [s0, J], rfl,
      by funext i; fin_cases i <;> decide⟩
  have h2 : MultiSplitSwapStep D J F_MS (s1, true) (s2, false) :=
    ⟨{0, 1, 3}, by decide, by decide, by intro i hi; fin_cases i <;> simp_all [s1], rfl,
      by funext i; fin_cases i <;> decide⟩
  have h3 : MultiSplitSwapStep D J F_MS (s2, false) (s3, true) :=
    ⟨{1, 3}, by decide, by decide, by intro i hi; fin_cases i <;> simp_all [s2], rfl,
      by funext i; fin_cases i <;> decide⟩
  have h4 : MultiSplitSwapStep D J F_MS (s3, true) (s4, false) :=
    ⟨{2, 3}, by decide, by decide, by intro i hi; fin_cases i <;> simp_all [s3], rfl,
      by funext i; fin_cases i <;> decide⟩
  have h5 : MultiSplitSwapStep D J F_MS (s4, false) (s0, true) :=
    ⟨{0}, by decide, by decide, by intro i hi; fin_cases i <;> simp_all [s4], rfl,
      by funext i; fin_cases i <;> decide⟩
  exact Relation.ReflTransGen.head h1
    (Relation.ReflTransGen.head h2
      (Relation.ReflTransGen.head h3
        (Relation.ReflTransGen.head h4 (Relation.ReflTransGen.single h5))))

/-- **`G7_MS` is `TCMultiSplit`-identifiable (`g7_ms_target_TCMultiSplitIdentifies`)!** -/
theorem g7_ms_target_TCMultiSplitIdentifies : TCMultiSplitIdentifies G7_MS S7_MS {6} ∅ := by
  unfold TCMultiSplitIdentifies
  have hP : (Finset.univ \ (∅ : Finset (Fin 7))) = Finset.univ := by decide
  rw [hP]
  let F : Fin 4 → Finset (Fin 7) := ![{2}, {3}, {4}, {5}]
  let D_anc : Fin 4 → Finset (Fin 7) := ![{0}, {0}, {0}, {1}]
  refine TCMultiSplitDerivable.multiSplitFactorSwapProj (F := F) (I := F) (D_anc := D_anc)
    (F_A := {0, 1}) (F_W := {6}) (I_A := {0, 1}) (I_W := ∅)
    ({0, 1} : Finset (Fin 4)) F_MS
    (by decide) (by decide)
    (fun i => by fin_cases i <;> decide) (by decide)
    (fun i j hne => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide)
    (fun i => by fin_cases i <;> decide)
    (fun _ u => u.elim) (fun u => u.elim) (fun _ _ _ u => u.elim) (fun _ u => u.elim)
    (by decide) (fun i => by fin_cases i <;> decide) (by decide)
    (fun i j hne => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide)
    (fun i => by fin_cases i <;> decide)
    (by decide) (fun i => by fin_cases i <;> decide) (by decide)
    (fun i => by fin_cases i <;> decide)
    (by decide) (fun i => by fin_cases i <;> decide) (by decide)
    ?_ ?_ g7_ms_swapPath
  · have h1 : ({0, 1} ∪ Finset.univ.biUnion F) \ {0, 1} = ({2, 3, 4, 5} : Finset (Fin 7)) := by decide
    have h2 : {0, 1} ∪ Finset.univ.biUnion F = Finset.univ \ ({6} : Finset (Fin 7)) := by decide
    rw [h1, h2]
    exact TCMultiSplitDerivable.input (p := ({2, 3, 4, 5}, {6})) (by decide) (by decide)
  · intro S hS
    simp only [F_MS, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · have h1 : (({0} : Finset (Fin 4)).biUnion F ∪ {6}) \ (({0} : Finset (Fin 4)).biUnion F ∪ ∅) = {6} := by decide
      have h2 : ({0} : Finset (Fin 4)).biUnion F ∪ {6} = Finset.univ \ ({0, 1, 3, 4, 5} : Finset (Fin 7)) := by decide
      rw [h1, h2]; exact TCMultiSplitDerivable.input (p := ({6}, {0, 1, 3, 4, 5})) (by decide) (by decide)
    · have h1 : (({1, 3} : Finset (Fin 4)).biUnion F ∪ {6}) \ (({1, 3} : Finset (Fin 4)).biUnion F ∪ ∅) = {6} := by decide
      have h2 : ({1, 3} : Finset (Fin 4)).biUnion F ∪ {6} = Finset.univ \ ({0, 1, 2, 4} : Finset (Fin 7)) := by decide
      rw [h1, h2]; exact TCMultiSplitDerivable.input (p := ({6}, {0, 1, 2, 4})) (by decide) (by decide)
    · have h1 : (({2, 3} : Finset (Fin 4)).biUnion F ∪ {6}) \ (({2, 3} : Finset (Fin 4)).biUnion F ∪ ∅) = {6} := by decide
      have h2 : ({2, 3} : Finset (Fin 4)).biUnion F ∪ {6} = Finset.univ \ ({0, 1, 2, 3} : Finset (Fin 7)) := by decide
      rw [h1, h2]; exact TCMultiSplitDerivable.input (p := ({6}, {0, 1, 2, 3})) (by decide) (by decide)
    · have h1 : (({0, 1, 3} : Finset (Fin 4)).biUnion F ∪ {6}) \ (({0, 1, 3} : Finset (Fin 4)).biUnion F ∪ ∅) = {6} := by decide
      have h2 : ({0, 1, 3} : Finset (Fin 4)).biUnion F ∪ {6} = Finset.univ \ ({0, 1, 4} : Finset (Fin 7)) := by decide
      rw [h1, h2]; exact TCMultiSplitDerivable.input (p := ({6}, {0, 1, 4})) (by decide) (by decide)

/-- **`G7_MS` is all-models `PGIdentifiable` (`g7_ms_target_PGIdentifiable`)!** -/
theorem g7_ms_target_PGIdentifiable : PGIdentifiable G7_MS S7_MS {6} ∅ :=
  g7_ms_target_TCMultiSplitIdentifies.sound

/-! #### Inductive Non-Derivability of `G7_MS` in `TCUnified` (`¬ TCUnifiedIdentifies G7_MS S7_MS {6} ∅`) -/

/-- The 4 allowed ancestral closures of `{6}` derivable in `TCUnified` on `G7_MS`. -/
def ALLOWED_E : Finset (Finset (Fin 7)) :=
  { {2, 6}, {3, 5, 6}, {4, 5, 6}, {2, 3, 5, 6} }

/-- **3-Clause Inductive Invariant `Inv7` for `TCUnifiedDerivable G7_MS S7_MS`:**
1. `X ∩ P = ∅`; OR
2. `0, 1, 6 ∉ X ∩ P`, `0 ∈ G7_MS.ancIn P (X ∩ P)`, and `5 ∈ X ∩ P → 1 ∈ G7_MS.ancIn P (X ∩ P)`; OR
3. `X ∩ P = {6}` and `G7_MS.ancIn P {6} ∈ ALLOWED_E`. -/
def Inv7 (X P : Finset (Fin 7)) : Prop :=
  (X ∩ P = ∅) ∨
  ((0 : Fin 7) ∉ X ∩ P ∧ (1 : Fin 7) ∉ X ∩ P ∧ (6 : Fin 7) ∉ X ∩ P ∧
    (0 : Fin 7) ∈ G7_MS.ancIn P (X ∩ P) ∧
    ((5 : Fin 7) ∈ X ∩ P → (1 : Fin 7) ∈ G7_MS.ancIn P (X ∩ P))) ∨
  (X ∩ P = {6} ∧ G7_MS.ancIn P {6} ∈ ALLOWED_E)

private lemma ancIn_idem {P X : Finset (Fin 7)} (hX : X ⊆ P) :
    G7_MS.ancIn (G7_MS.ancIn P X) X = G7_MS.ancIn P X := by
  ext v
  constructor
  · intro hv
    rw [G7_MS.mem_ancIn_iff] at hv ⊢
    rcases hv with ⟨y, hy, hvA, hpath⟩
    refine ⟨y, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1, hX (Finset.mem_inter.mp hy).1⟩,
      G7_MS.ancIn_subset P X hvA, ?_⟩
    exact rtg_mono (fun a b hab => ⟨G7_MS.ancIn_subset P X hab.1, G7_MS.ancIn_subset P X hab.2.1, hab.2.2⟩) hpath
  · intro hv
    have hv' := hv
    rw [G7_MS.mem_ancIn_iff] at hv'
    rcases hv' with ⟨y, hy, hvP, hpath⟩
    have hyX : y ∈ X := (Finset.mem_inter.mp hy).1
    have hyP : y ∈ P := (Finset.mem_inter.mp hy).2
    have hmemA : ∀ w, w ∈ P → Relation.ReflTransGen (G7_MS.dirIn P) w y → w ∈ G7_MS.ancIn P X := by
      intro w hwP hw
      rw [G7_MS.mem_ancIn_iff]
      exact ⟨y, hy, hwP, hw⟩
    have hlift : ∀ w, Relation.ReflTransGen (G7_MS.dirIn P) w y →
        Relation.ReflTransGen (G7_MS.dirIn (G7_MS.ancIn P X)) w y := by
      intro w hw
      induction hw using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | @head a b hab hrest ih =>
        exact Relation.ReflTransGen.head
          ⟨hmemA a hab.1 (Relation.ReflTransGen.head hab hrest), hmemA b hab.2.1 hrest, hab.2.2⟩ ih
    rw [G7_MS.mem_ancIn_iff]
    exact ⟨y, Finset.mem_inter.mpr ⟨hyX, hmemA y hyP Relation.ReflTransGen.refl⟩,
      hv, hlift v hpath⟩

private lemma zero_notMem_of_Inv7 {X P : Finset (Fin 7)} (h : Inv7 X P) : (0 : Fin 7) ∉ X ∩ P := by
  rcases h with h1 | ⟨h0, _, _, _, _⟩ | ⟨h3, _⟩
  · rw [h1]; simp
  · exact h0
  · rw [h3]; decide

private lemma one_notMem_of_Inv7 {X P : Finset (Fin 7)} (h : Inv7 X P) : (1 : Fin 7) ∉ X ∩ P := by
  rcases h with h1 | ⟨_, h1', _, _, _⟩ | ⟨h3, _⟩
  · rw [h1]; simp
  · exact h1'
  · rw [h3]; decide

private lemma mem_B4_of_ne_016 {v : Fin 7} (h0 : v ≠ 0) (h1 : v ≠ 1) (h6 : v ≠ 6) : v ∈ B4 := by
  fin_cases v <;> simp_all [B4]

private lemma g7_dir_0_234 {v : Fin 7} (hv : v = 2 ∨ v = 3 ∨ v = 4) : G7_MS.dir 0 v := by
  rcases hv with rfl | rfl | rfl <;> decide

private lemma g7_dir_B4_6 {v : Fin 7} (hv : v ∈ B4) : G7_MS.dir v 6 := by
  fin_cases v <;> simp_all [B4] <;> decide

private lemma allowedE_has_234 {Q : Finset (Fin 7)} (hQ : Q ∈ ALLOWED_E) :
    ∃ b ∈ Q, b = 2 ∨ b = 3 ∨ b = 4 := by
  simp only [ALLOWED_E, Finset.mem_insert, Finset.mem_singleton] at hQ
  rcases hQ with rfl | rfl | rfl | rfl
  · exact ⟨2, by decide, Or.inl rfl⟩
  · exact ⟨3, by decide, Or.inr (Or.inl rfl)⟩
  · exact ⟨4, by decide, Or.inr (Or.inr rfl)⟩
  · exact ⟨2, by decide, Or.inl rfl⟩

private lemma allowedE_not_0 {Q : Finset (Fin 7)} (hQ : Q ∈ ALLOWED_E) : (0 : Fin 7) ∉ Q := by
  simp only [ALLOWED_E, Finset.mem_insert, Finset.mem_singleton] at hQ
  rcases hQ with rfl | rfl | rfl | rfl <;> decide

private lemma allowedE_not_1 {Q : Finset (Fin 7)} (hQ : Q ∈ ALLOWED_E) : (1 : Fin 7) ∉ Q := by
  simp only [ALLOWED_E, Finset.mem_insert, Finset.mem_singleton] at hQ
  rcases hQ with rfl | rfl | rfl | rfl <;> decide

private lemma allowedE_mem_6 {Q : Finset (Fin 7)} (hQ : Q ∈ ALLOWED_E) : (6 : Fin 7) ∈ Q := by
  simp only [ALLOWED_E, Finset.mem_insert, Finset.mem_singleton] at hQ
  rcases hQ with rfl | rfl | rfl | rfl <;> decide

private lemma ancIn_G7_of_not0_of_clause3 {P : Finset (Fin 7)}
    (hQ : G7_MS.ancIn P {6} ∈ ALLOWED_E) : (0 : Fin 7) ∉ P := by
  intro h0P
  obtain ⟨b, hbQ, hb234⟩ := allowedE_has_234 hQ
  have hbP : b ∈ P := G7_MS.ancIn_subset P {6} hbQ
  have h6P : (6 : Fin 7) ∈ P := G7_MS.ancIn_subset P {6} (allowedE_mem_6 hQ)
  have h0anc : (0 : Fin 7) ∈ G7_MS.ancIn P {6} := by
    rw [G7_MS.mem_ancIn_iff]
    have hbB4 : b ∈ B4 := by rcases hb234 with rfl | rfl | rfl <;> decide
    exact ⟨6, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self 6, h6P⟩, h0P,
      Relation.ReflTransGen.head ⟨h0P, hbP, g7_dir_0_234 hb234⟩
        (Relation.ReflTransGen.single ⟨hbP, h6P, g7_dir_B4_6 hbB4⟩)⟩
  exact allowedE_not_0 hQ h0anc

private lemma g7_dir_1_eq5 {b : Fin 7} (h : G7_MS.dir 1 b) : b = 5 := by
  fin_cases b <;> simp_all [G7_MS, g7MsDir]

private lemma ancIn_G7_6_of_not0_not1 {P : Finset (Fin 7)}
    (h6P : (6 : Fin 7) ∈ P) (h0P : (0 : Fin 7) ∉ P) (h15 : (5 : Fin 7) ∈ P → (1 : Fin 7) ∉ P) :
    G7_MS.ancIn P {6} = (P ∩ B4) ∪ {6} := by
  ext v; rw [G7_MS.mem_ancIn_iff]
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton]
  constructor
  · rintro ⟨y, ⟨rfl, _⟩, hvP, hpath⟩
    by_cases hv6 : v = 6
    · exact Or.inr hv6
    · by_cases hv1 : v = 1
      · subst hv1
        exfalso
        cases hpath using Relation.ReflTransGen.head_induction_on with
        | @head a b hab _ _ =>
          have hb5 : b = 5 := g7_dir_1_eq5 hab.2.2
          subst hb5
          exact h15 hab.2.1 hvP
      · have hv0 : v ≠ 0 := fun h => h0P (h ▸ hvP)
        exact Or.inl ⟨hvP, mem_B4_of_ne_016 hv0 hv1 hv6⟩
  · rintro (⟨hvP, hvB⟩ | rfl)
    · exact ⟨6, ⟨rfl, h6P⟩, hvP,
        Relation.ReflTransGen.single ⟨hvP, h6P, g7_dir_B4_6 hvB⟩⟩
    · exact ⟨6, ⟨rfl, h6P⟩, h6P,
        Relation.ReflTransGen.refl⟩

private lemma ancIn_G7_mem0_of_B4 {X P : Finset (Fin 7)} {v : Fin 7}
    (hvX : v ∈ X) (hvP : v ∈ P) (hvB : v ∈ B4)
    (h0P : (0 : Fin 7) ∈ P) (h51 : v = 5 → (1 : Fin 7) ∈ P) :
    (0 : Fin 7) ∈ G7_MS.ancIn P (X ∩ P) := by
  rw [G7_MS.mem_ancIn_iff]
  have hvXP : v ∈ (X ∩ P) ∩ P := Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvX, hvP⟩, hvP⟩
  by_cases hv5 : v = 5
  · subst hv5
    have h1P : (1 : Fin 7) ∈ P := h51 rfl
    exact ⟨5, hvXP, h0P, Relation.ReflTransGen.head ⟨h0P, h1P, by decide⟩
      (Relation.ReflTransGen.single ⟨h1P, hvP, by decide⟩)⟩
  · have hv234 : v = 2 ∨ v = 3 ∨ v = 4 := by fin_cases v <;> simp_all [B4]
    exact ⟨v, hvXP, h0P, Relation.ReflTransGen.single ⟨h0P, hvP, g7_dir_0_234 hv234⟩⟩

private lemma ancIn_G7_mem1_of_5 {X P : Finset (Fin 7)}
    (h5X : (5 : Fin 7) ∈ X) (h5P : (5 : Fin 7) ∈ P) (h1P : (1 : Fin 7) ∈ P) :
    (1 : Fin 7) ∈ G7_MS.ancIn P (X ∩ P) := by
  rw [G7_MS.mem_ancIn_iff]
  exact ⟨5, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h5X, h5P⟩, h5P⟩, h1P,
    Relation.ReflTransGen.single ⟨h1P, h5P, by decide⟩⟩

private lemma allowedE_r3_closed {Q₁ Q₂ : Finset (Fin 7)}
    (h1 : Q₁ ∈ ALLOWED_E) (h2 : Q₂ ∈ ALLOWED_E) (h12 : Q₁ ∩ Q₂ ∈ ALLOWED_E) :
    Q₁ ∪ Q₂ ∈ ALLOWED_E := by
  simp only [ALLOWED_E, Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
    first | decide | (exfalso; revert h12; decide)

private lemma mem_234_of_B4_ne5 {v : Fin 7} (hv : v ∈ B4) (h5 : v ≠ 5) :
    v ∈ ({2, 3, 4} : Finset (Fin 7)) := by
  fin_cases v <;> simp_all [B4]

private lemma eq_234_of_B4_ne5 {v : Fin 7} (hv : v ∈ B4) (h5 : v ≠ 5) :
    v = 2 ∨ v = 3 ∨ v = 4 := by
  fin_cases v <;> simp_all [B4]

private lemma vwt1_zero_of_not_B4 {v : Fin 7} (hv : v ∉ B4) :
    (if v = 3 ∨ v = 4 then (1 : ℤ) else if v = 5 then -1 else 0) = 0 := by
  fin_cases v <;> simp_all [B4]

private lemma vwt2_zero_of_not_B4_ne6 {v : Fin 7} (hv : v ∉ B4) (h6 : v ≠ 6) :
    (if v = 2 ∨ v = 4 then (1 : ℤ) else if v = 6 then -1 else 0) = 0 := by
  fin_cases v <;> simp_all [B4]

private lemma B4_sub_of_wt1_zero {Q : Finset (Fin 7)} (hsub : Q ⊆ B4) (hne : Q.Nonempty)
    (hwt : ∑ v ∈ Q, (if v = 3 ∨ v = 4 then (1 : ℤ) else if v = 5 then -1 else 0) = 0) :
    Q ∈ ({({2} : Finset (Fin 7)), {3, 5}, {4, 5}, {2, 3, 5}, {2, 4, 5}} : Finset (Finset (Fin 7))) := by
  have hQ_eq : Q = (if (2 : Fin 7) ∈ Q then {2} else ∅) ∪
      (if (3 : Fin 7) ∈ Q then {3} else ∅) ∪
      (if (4 : Fin 7) ∈ Q then {4} else ∅) ∪
      (if (5 : Fin 7) ∈ Q then {5} else ∅) := by
    ext v
    have hvB : v ∈ Q → v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := fun hv => by
      have := hsub hv; fin_cases v <;> simp_all [B4]
    by_cases h2 : (2 : Fin 7) ∈ Q <;> by_cases h3 : (3 : Fin 7) ∈ Q <;>
      by_cases h4 : (4 : Fin 7) ∈ Q <;> by_cases h5 : (5 : Fin 7) ∈ Q <;>
      · simp only [h2, h3, h4, h5, ↓reduceIte, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false, false_or]
        constructor
        · intro hv; rcases hvB hv with rfl | rfl | rfl | rfl <;> simp_all
        · intro hv; rcases hv with (((rfl | rfl) | rfl) | rfl) <;> assumption
  by_cases h2 : (2 : Fin 7) ∈ Q <;> by_cases h3 : (3 : Fin 7) ∈ Q <;>
    by_cases h4 : (4 : Fin 7) ∈ Q <;> by_cases h5 : (5 : Fin 7) ∈ Q <;>
    · simp only [h2, h3, h4, h5, ↓reduceIte] at hQ_eq
      rw [hQ_eq] at hne hwt ⊢
      first | decide | (exfalso; revert hwt; decide) | (exfalso; revert hne; decide)

private lemma mem_openIdx7_iff {X P S : Finset (Fin 7)} {v : Fin 7} :
    v ∈ openIdx G7_MS X P S ↔ v ∈ S ∧ (v ∈ X ∨ ∃ w ∈ P \ S, G7_MS.dir v w) := by
  simp [openIdx, paSet]

private lemma openIdx7_sub_S {X P S : Finset (Fin 7)} : openIdx G7_MS X P S ⊆ S :=
  fun _ hv => (mem_openIdx7_iff.mp hv).1

private lemma openIdx7_inter_self {X P S : Finset (Fin 7)} :
    openIdx G7_MS X P S ∩ S = openIdx G7_MS X P S :=
  Finset.inter_eq_left.mpr openIdx7_sub_S

private lemma mem_openIdx7_of_mem {X P S : Finset (Fin 7)} {v : Fin 7}
    (hvX : v ∈ X) (hvS : v ∈ S) : v ∈ openIdx G7_MS X P S :=
  mem_openIdx7_iff.mpr ⟨hvS, Or.inl hvX⟩

private lemma mem_openIdx7_of_dir {X P S : Finset (Fin 7)} {v w : Fin 7}
    (hvS : v ∈ S) (hwP : w ∈ P) (hwNotS : w ∉ S) (hdir : G7_MS.dir v w) :
    v ∈ openIdx G7_MS X P S :=
  mem_openIdx7_iff.mpr ⟨hvS, Or.inr ⟨w, Finset.mem_sdiff.mpr ⟨hwP, hwNotS⟩, hdir⟩⟩

private lemma exists_mem_of_flip_all7 {ι : Type} [Fintype ι] [DecidableEq ι]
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

/-- Linear integer weight invariant for `FlipStep`: if every `J ∈ 𝒥` has weighted sum `0`,
then the total weighted sum over `univ` must be `0`! -/
private lemma flipStep_zweight_zero {ι : Type} [Fintype ι] [DecidableEq ι]
    {𝒥 : Finset (Finset ι)} (wt : ι → ℤ)
    (hJ : ∀ J ∈ 𝒥, ∑ i ∈ J, wt i = 0)
    (hr : Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true)) :
    ∑ i : ι, wt i = 0 := by
  let evalW : (ι → Bool) → ℤ := fun f => ∑ i ∈ Finset.univ.filter (fun i => f i = true), wt i
  have hstep : ∀ f f', FlipStep (· ∈ 𝒥) f f' → evalW f = evalW f' := by
    intro f f' ⟨J, bval, hJmem, hconst, hf'⟩
    cases bval
    · have hfilt' : Finset.univ.filter (fun i => f' i = true) =
          Finset.univ.filter (fun i => f i = true) ∪ J := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        rw [hf']; unfold flipOn
        by_cases hi : i ∈ J
        · simp [hi, hconst i hi]
        · simp [hi]
      have hd : Disjoint (Finset.univ.filter (fun i => f i = true)) J :=
        Finset.disjoint_left.mpr fun i hi1 hi2 => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1
          rw [hconst i hi2] at hi1; exact Bool.false_ne_true hi1
      simp only [evalW, hfilt', Finset.sum_union hd, hJ J hJmem, add_zero]
    · have hfilt : Finset.univ.filter (fun i => f i = true) =
          Finset.univ.filter (fun i => f' i = true) ∪ J := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        rw [hf']; unfold flipOn
        by_cases hi : i ∈ J
        · simp [hi, hconst i hi]
        · simp [hi]
      have hd : Disjoint (Finset.univ.filter (fun i => f' i = true)) J :=
        Finset.disjoint_left.mpr fun i hi1 hi2 => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1
          rw [hf'] at hi1; simp [flipOn, hi2, hconst i hi2] at hi1
      simp only [evalW, hfilt, Finset.sum_union hd, hJ J hJmem, add_zero]
  have hgen : ∀ f, Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) f →
      evalW (fun _ => false) = evalW f := by
    intro f hf; induction hf with
    | refl => rfl
    | tail _ hs ih => exact ih.trans (hstep _ _ hs)
  have hres := hgen (fun _ => true) hr
  have h0 : evalW (fun _ => false) = 0 := by simp [evalW]
  have h1 : evalW (fun _ => true) = ∑ i : ι, wt i := by simp [evalW]
  rw [h0, h1] at hres; exact hres.symm

/-! #### Compact Finite Projection Obstruction Lemmas for `factorSwapProj` & `splitFactorSwapProj` -/

/-- No index `i₀ : K` can belong to EVERY `S ∈ ℱ` along a `FullSwapStep` path from `(s0, false)` to `(s0, true)`. -/
private lemma no_universal_idx_full {K : Type} [DecidableEq K]
    {ℱ : Finset (Finset K)} {s0 : K → Bool}
    (hpath : Relation.ReflTransGen (FullSwapStep ℱ) (s0, false) (s0, true))
    (i₀ : K) : ∃ S ∈ ℱ, i₀ ∉ S := by
  by_contra hall
  push Not at hall
  have hinv : ∀ st, Relation.ReflTransGen (FullSwapStep ℱ) (s0, false) st →
      xor (st.1 i₀) st.2 = s0 i₀ := by
    intro st hp; induction hp with
    | refl => simp
    | @tail b c _ hst ih =>
      rcases hst with ⟨S, hS, hmatch, hw2, hs2⟩
      have hm := hmatch i₀ (hall S hS)
      rw [hs2, hw2]; simp only [hall S hS, ↓reduceIte]
      cases hb : b.2 <;> simp_all
  have := hinv (s0, true) hpath
  cases h : s0 i₀ <;> simp_all

/-- Every `SwapStep J ℱ` is a `FullSwapStep ℱ`. -/
private lemma swapStep_to_fullSwapStep {K : Type} [DecidableEq K]
    {J : Finset K} {ℱ : Finset (Finset K)} {st₁ st₂ : (K → Bool) × Bool}
    (h : SwapStep J ℱ st₁ st₂) : FullSwapStep ℱ st₁ st₂ := by
  rcases h with ⟨S, hS, _, hm, hw, hs⟩
  exact ⟨S, hS, hm, hw, hs⟩

/-- Nonempty `ℱ` from any `FullSwapStep` path `(s0, false) →* (s0, true)`. -/
private lemma exists_mem_of_fullPath {K : Type} [DecidableEq K]
    {ℱ : Finset (Finset K)} {s0 : K → Bool}
    (hpath : Relation.ReflTransGen (FullSwapStep ℱ) (s0, false) (s0, true)) :
    ∃ S, S ∈ ℱ := by
  cases hpath with
  | tail _ hst => rcases hst with ⟨S, hS, _⟩; exact ⟨S, hS⟩

/-- **Fin 3 Obstruction (`F3_no_fullPath`):**
On `ℱ₃ = {{1}, {2}, {0, 1}}`, EVERY `FullSwapStep` preserves `xor (xor (s 1) (s 2)) w`,
so NO `FullSwapStep` (nor `SwapStep`) path can EVER connect `(s0, false)` to `(s0, true)`! -/
private lemma F3_no_fullPath (s0 : Fin 3 → Bool)
    (hpath : Relation.ReflTransGen
      (FullSwapStep ({({1} : Finset (Fin 3)), {2}, {0, 1}} : Finset (Finset (Fin 3))))
      (s0, false) (s0, true)) : False := by
  have hinv : ∀ st, Relation.ReflTransGen
      (FullSwapStep ({({1} : Finset (Fin 3)), {2}, {0, 1}} : Finset (Finset (Fin 3))))
      (s0, false) st →
      xor (xor (st.1 1) (st.1 2)) st.2 = xor (s0 1) (s0 2) := by
    intro st hp; induction hp with
    | refl => simp
    | @tail b c _ hst ih =>
      rcases hst with ⟨S, hS, hmatch, hw2, hs2⟩
      rw [hs2, hw2]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl
      · have hm1 : b.1 1 = b.2 := hmatch 1 (by decide)
        have h1 : (1 : Fin 3) ∈ ({1} : Finset (Fin 3)) := by decide
        have h2 : (2 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
        simp only [h1, h2, ↓reduceIte]; cases hb : b.2 <;> cases hb2 : b.1 2 <;> simp_all
      · have hm2 : b.1 2 = b.2 := hmatch 2 (by decide)
        have h1 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
        have h2 : (2 : Fin 3) ∈ ({2} : Finset (Fin 3)) := by decide
        simp only [h1, h2, ↓reduceIte]; cases hb : b.2 <;> cases hb1 : b.1 1 <;> simp_all
      · have hm1 : b.1 1 = b.2 := hmatch 1 (by decide)
        have h1 : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by decide
        have h2 : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) := by decide
        simp only [h1, h2, ↓reduceIte]; cases hb : b.2 <;> cases hb2 : b.1 2 <;> simp_all
  have := hinv (s0, true) hpath
  cases h1 : s0 1 <;> cases h2 : s0 2 <;> simp_all

/-- **Fin 4 Obstruction for 2-Split (`F4_no_fullPath_of_same012`):**
On `F_MS = {{0}, {1, 3}, {2, 3}, {0, 1, 3}}`, NO `FullSwapStep` path can connect `(s0, false)`
to `(s0, true)` whenever `s0 0 = s0 1 ∧ s0 0 = s0 2`! -/
private lemma F4_no_fullPath_of_same012 (s0 : Fin 4 → Bool)
    (h01 : s0 0 = s0 1) (h02 : s0 0 = s0 2)
    (hpath : Relation.ReflTransGen (FullSwapStep F_MS) (s0, false) (s0, true)) : False := by
  cases hc0 : s0 0
  · cases hc3 : s0 3
    · -- `s0 = (F, F, F, F)`: 3-clause invariant `InvFull0000`!
      have hinv : ∀ st, Relation.ReflTransGen (FullSwapStep F_MS) (s0, false) st →
          st.1 3 = (st.1 1 || st.1 2) ∧ ¬(st.1 1 = true ∧ st.1 2 = true) ∧
          (st.1 0 = false → st.1 1 = false → st.1 2 = false → st.2 = false) := by
        intro st hp; induction hp with
        | refl => simp [hc0, hc3, ← h01, ← h02]
        | @tail b c _ hst ih =>
          rcases ih with ⟨h3, h12, h000⟩
          rcases hst with ⟨S, hS, hmatch, hw2, hs2⟩
          rw [hs2, hw2]
          simp only [F_MS, Finset.mem_insert, Finset.mem_singleton] at hS
          rcases hS with rfl | rfl | rfl | rfl
          · have hm0 : b.1 0 = b.2 := hmatch 0 (by decide)
            have hi0 : (0 : Fin 4) ∈ ({0} : Finset (Fin 4)) := by decide
            have hi1 : (1 : Fin 4) ∉ ({0} : Finset (Fin 4)) := by decide
            have hi2 : (2 : Fin 4) ∉ ({0} : Finset (Fin 4)) := by decide
            have hi3 : (3 : Fin 4) ∉ ({0} : Finset (Fin 4)) := by decide
            simp only [hi0, hi1, hi2, hi3, ↓reduceIte]
            cases hb : b.2 <;> simp_all
          · have hm1 : b.1 1 = b.2 := hmatch 1 (by decide)
            have hm3 : b.1 3 = b.2 := hmatch 3 (by decide)
            have hi0 : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4)) := by decide
            have hi1 : (1 : Fin 4) ∈ ({1, 3} : Finset (Fin 4)) := by decide
            have hi2 : (2 : Fin 4) ∉ ({1, 3} : Finset (Fin 4)) := by decide
            have hi3 : (3 : Fin 4) ∈ ({1, 3} : Finset (Fin 4)) := by decide
            simp only [hi0, hi1, hi2, hi3, ↓reduceIte]
            cases hb : b.2 <;> cases hb0 : b.1 0 <;> cases hb2 : b.1 2 <;> simp_all
          · have hm2 : b.1 2 = b.2 := hmatch 2 (by decide)
            have hm3 : b.1 3 = b.2 := hmatch 3 (by decide)
            have hi0 : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) := by decide
            have hi1 : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) := by decide
            have hi2 : (2 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)) := by decide
            have hi3 : (3 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)) := by decide
            simp only [hi0, hi1, hi2, hi3, ↓reduceIte]
            cases hb : b.2 <;> cases hb0 : b.1 0 <;> cases hb1 : b.1 1 <;> simp_all
          · have hm0 : b.1 0 = b.2 := hmatch 0 (by decide)
            have hm1 : b.1 1 = b.2 := hmatch 1 (by decide)
            have hm3 : b.1 3 = b.2 := hmatch 3 (by decide)
            have hi0 : (0 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)) := by decide
            have hi1 : (1 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)) := by decide
            have hi2 : (2 : Fin 4) ∉ ({0, 1, 3} : Finset (Fin 4)) := by decide
            have hi3 : (3 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)) := by decide
            simp only [hi0, hi1, hi2, hi3, ↓reduceIte]
            cases hb : b.2 <;> cases hb2 : b.1 2 <;> simp_all
      have hres := (hinv (s0, true) hpath).2.2 hc0 (h01.symm.trans hc0) (h02.symm.trans hc0)
      exact Bool.false_ne_true hres.symm
    · -- `s0 = (F, F, F, T)`: `s 1 = F ∧ s 2 = F ∧ s 3 = T ∧ s 0 = w`!
      have hinv : ∀ st, Relation.ReflTransGen (FullSwapStep F_MS) (s0, false) st →
          st.1 1 = false ∧ st.1 2 = false ∧ st.1 3 = true ∧ st.1 0 = st.2 := by
        intro st hp; induction hp with
        | refl => exact ⟨h01.symm.trans hc0, h02.symm.trans hc0, hc3, hc0⟩
        | @tail b c _ hst ih =>
          rcases ih with ⟨h1, h2, h3, h0w⟩
          rcases hst with ⟨S, hS, hmatch, hw2, hs2⟩
          rw [hs2, hw2]
          simp only [F_MS, Finset.mem_insert, Finset.mem_singleton] at hS
          rcases hS with rfl | rfl | rfl | rfl
          · have hi0 : (0 : Fin 4) ∈ ({0} : Finset (Fin 4)) := by decide
            have hi1 : (1 : Fin 4) ∉ ({0} : Finset (Fin 4)) := by decide
            have hi2 : (2 : Fin 4) ∉ ({0} : Finset (Fin 4)) := by decide
            have hi3 : (3 : Fin 4) ∉ ({0} : Finset (Fin 4)) := by decide
            exact ⟨by simp [hi1, h1], by simp [hi2, h2], by simp [hi3, h3], by simp [hi0]⟩
          · have hm1 := hmatch 1 (by decide); have hm3 := hmatch 3 (by decide)
            rw [h1] at hm1; rw [h3] at hm3; rw [← hm1] at hm3; exact False.elim (Bool.false_ne_true hm3.symm)
          · have hm2 := hmatch 2 (by decide); have hm3 := hmatch 3 (by decide)
            rw [h2] at hm2; rw [h3] at hm3; rw [← hm2] at hm3; exact False.elim (Bool.false_ne_true hm3.symm)
          · have hm1 := hmatch 1 (by decide); have hm3 := hmatch 3 (by decide)
            rw [h1] at hm1; rw [h3] at hm3; rw [← hm1] at hm3; exact False.elim (Bool.false_ne_true hm3.symm)
      have hres : s0 0 = true := (hinv (s0, true) hpath).2.2.2
      rw [hc0] at hres; exact Bool.false_ne_true hres
  · -- `s0 0 = s0 1 = s0 2 = T`: NO step can fire at `(s0, false)`!
    have hinv : ∀ st, Relation.ReflTransGen (FullSwapStep F_MS) (s0, false) st → st = (s0, false) := by
      intro st hp; induction hp with
      | refl => rfl
      | @tail b c _ hst ih =>
        subst ih
        rcases hst with ⟨S, hS, hmatch, _, _⟩
        simp only [F_MS, Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl
        · have hm : s0 0 = false := hmatch 0 (by decide); rw [hc0] at hm; exact absurd hm.symm Bool.false_ne_true
        · have hm : s0 1 = false := hmatch 1 (by decide); rw [← h01, hc0] at hm; exact absurd hm.symm Bool.false_ne_true
        · have hm : s0 2 = false := hmatch 2 (by decide); rw [← h02, hc0] at hm; exact absurd hm.symm Bool.false_ne_true
        · have hm : s0 0 = false := hmatch 0 (by decide); rw [hc0] at hm; exact absurd hm.symm Bool.false_ne_true
    have hres : true = false := congrArg Prod.snd (hinv (s0, true) hpath)
    exact Bool.false_ne_true hres.symm

/-- **Fin 4 Obstruction for Unsplit `SwapStep` (`F4_no_unsplitPath`):**
On `F_MS = {{0}, {1, 3}, {2, 3}, {0, 1, 3}}`, NO choice of `J : Finset (Fin 4)` admits an unsplit
`SwapStep J F_MS` path from `(· ∈ J, false)` to `(· ∈ J, true)`! -/
private lemma F4_no_unsplitPath (J : Finset (Fin 4))
    (hpath : Relation.ReflTransGen (SwapStep J F_MS)
      (fun i => decide (i ∈ J), false) (fun i => decide (i ∈ J), true)) : False := by
  by_cases h013 : ({0, 1, 3} : Finset (Fin 4)) ⊆ J ∨ Disjoint ({0, 1, 3} : Finset (Fin 4)) J
  · rcases h013 with hsub | hdisj
    · -- `0, 1, 3 ∈ J`: no allowed step can fire at `(s0, false)`!
      have h0J : (0 : Fin 4) ∈ J := hsub (by decide)
      have h1J : (1 : Fin 4) ∈ J := hsub (by decide)
      have h3J : (3 : Fin 4) ∈ J := hsub (by decide)
      have hinv : ∀ st, Relation.ReflTransGen (SwapStep J F_MS)
          (fun i => decide (i ∈ J), false) st → st = (fun i => decide (i ∈ J), false) := by
        intro st hp; induction hp with
        | refl => rfl
        | @tail b c _ hst ih =>
          subst ih
          rcases hst with ⟨S, hS, hSJ, hmatch, _, _⟩
          simp only [F_MS, Finset.mem_insert, Finset.mem_singleton] at hS
          rcases hS with rfl | rfl | rfl | rfl
          · have := hmatch 0 (by decide); simp [h0J] at this
          · have := hmatch 1 (by decide); simp [h1J] at this
          · have := hmatch 3 (by decide); simp [h3J] at this
          · have := hmatch 0 (by decide); simp [h0J] at this
      exact Bool.false_ne_true (congrArg Prod.snd (hinv _ hpath)).symm
    · -- `0, 1, 3 ∉ J`!
      have h0n : (0 : Fin 4) ∉ J := Finset.disjoint_left.mp hdisj (by decide)
      have h1n : (1 : Fin 4) ∉ J := Finset.disjoint_left.mp hdisj (by decide)
      have h3n : (3 : Fin 4) ∉ J := Finset.disjoint_left.mp hdisj (by decide)
      by_cases h2J : (2 : Fin 4) ∈ J
      · -- `J = {2}`: `{2, 3}` is forbidden (straddles `J`), leaving `{{0}, {1, 3}, {0, 1, 3}}`!
        have hinv : ∀ st, Relation.ReflTransGen (SwapStep J F_MS)
            (fun i => decide (i ∈ J), false) st →
            st.1 1 = st.1 3 ∧ (st.1 0 = false → st.1 1 = false → st.2 = false) := by
          intro st hp; induction hp with
          | refl => simp [h1n, h3n]
          | @tail b c _ hst ih =>
            rcases ih with ⟨h13, h01⟩
            rcases hst with ⟨S, hS, hSJ, hmatch, hw2, hs2⟩
            rw [hs2, hw2]
            simp only [F_MS, Finset.mem_insert, Finset.mem_singleton] at hS
            rcases hS with rfl | rfl | rfl | rfl
            · have hm0 : b.1 0 = b.2 := hmatch 0 (by decide)
              have hi0 : (0 : Fin 4) ∈ ({0} : Finset (Fin 4)) := by decide
              have hi1 : (1 : Fin 4) ∉ ({0} : Finset (Fin 4)) := by decide
              have hi3 : (3 : Fin 4) ∉ ({0} : Finset (Fin 4)) := by decide
              simp only [hi0, hi1, hi3, ↓reduceIte]; cases hb : b.2 <;> simp_all
            · have hm1 : b.1 1 = b.2 := hmatch 1 (by decide)
              have hi0 : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4)) := by decide
              have hi1 : (1 : Fin 4) ∈ ({1, 3} : Finset (Fin 4)) := by decide
              have hi3 : (3 : Fin 4) ∈ ({1, 3} : Finset (Fin 4)) := by decide
              simp only [hi0, hi1, hi3, ↓reduceIte]; cases hb : b.2 <;> simp_all
            · exfalso; rcases hSJ with hsub | hd
              · exact h3n (hsub (by decide))
              · exact Finset.disjoint_left.mp hd (by decide) h2J
            · have hm0 : b.1 0 = b.2 := hmatch 0 (by decide)
              have hm1 : b.1 1 = b.2 := hmatch 1 (by decide)
              have hi0 : (0 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)) := by decide
              have hi1 : (1 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)) := by decide
              have hi3 : (3 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)) := by decide
              simp only [hi0, hi1, hi3, ↓reduceIte]; cases hb : b.2 <;> simp_all
        have hres : true = false := (hinv _ hpath).2 (by simp [h0n]) (by simp [h1n])
        exact Bool.false_ne_true hres.symm
      · -- `J = ∅`: reduces to `F4_no_fullPath_of_same012`!
        exact F4_no_fullPath_of_same012 (fun i => decide (i ∈ J)) (by simp [h0n, h1n])
          (by simp [h0n, h2J]) (rtg_mono (fun _ _ h => swapStep_to_fullSwapStep h) hpath)
  · -- `{0, 1, 3}` is FORBIDDEN! Remaining sets `{{0}, {1, 3}, {2, 3}}` all preserve `xor (xor (s 0) (s 3)) w`!
    have hinv : ∀ st, Relation.ReflTransGen (SwapStep J F_MS)
        (fun i => decide (i ∈ J), false) st →
        xor (xor (st.1 0) (st.1 3)) st.2 = xor (decide ((0 : Fin 4) ∈ J)) (decide ((3 : Fin 4) ∈ J)) := by
      intro st hp; induction hp with
      | refl => simp
      | @tail b c _ hst ih =>
        rcases hst with ⟨S, hS, hSJ, hmatch, hw2, hs2⟩
        rw [hs2, hw2]
        simp only [F_MS, Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl
        · have hm0 : b.1 0 = b.2 := hmatch 0 (by decide)
          have hi0 : (0 : Fin 4) ∈ ({0} : Finset (Fin 4)) := by decide
          have hi3 : (3 : Fin 4) ∉ ({0} : Finset (Fin 4)) := by decide
          simp only [hi0, hi3, ↓reduceIte]; cases hb : b.2 <;> cases hb3 : b.1 3 <;> simp_all
        · have hm3 : b.1 3 = b.2 := hmatch 3 (by decide)
          have hi0 : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4)) := by decide
          have hi3 : (3 : Fin 4) ∈ ({1, 3} : Finset (Fin 4)) := by decide
          simp only [hi0, hi3, ↓reduceIte]; cases hb : b.2 <;> cases hb0 : b.1 0 <;> simp_all
        · have hm3 : b.1 3 = b.2 := hmatch 3 (by decide)
          have hi0 : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) := by decide
          have hi3 : (3 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)) := by decide
          simp only [hi0, hi3, ↓reduceIte]; cases hb : b.2 <;> cases hb0 : b.1 0 <;> simp_all
        · exact absurd hSJ h013
    have hres := hinv _ hpath
    cases h0 : decide ((0 : Fin 4) ∈ J) <;> cases h3 : decide ((3 : Fin 4) ∈ J) <;> simp_all

set_option maxHeartbeats 800000 in
/-- Common core proving `Inv7 X_T P_T` for BOTH `factorSwapProj` and `splitFactorSwapProj` on `G7_MS`! -/
private lemma inv7_of_swap_core
    {K : Type} [Fintype K] [DecidableEq K]
    {X_T P_T F_A F_W I_A I_W : Finset (Fin 7)} {F I : K → Finset (Fin 7)}
    (J : Finset K) (ℱ : Finset (Finset K))
    (hX_sub : X_T ⊆ P_T)
    (hF_part : F_A ∪ Finset.univ.biUnion F ∪ F_W = P_T)
    (hFA_F : ∀ i, Disjoint F_A (F i)) (hFA_FW : Disjoint F_A F_W)
    (hF_F : ∀ i j, i ≠ j → Disjoint (F i) (F j)) (hF_FW : ∀ i, Disjoint (F i) F_W)
    (hI_part : I_A ∪ Finset.univ.biUnion I ∪ I_W = P_T \ X_T)
    (hIA_I : ∀ i, Disjoint I_A (I i)) (hIA_IW : Disjoint I_A I_W)
    (hI_I : ∀ i j, i ≠ j → Disjoint (I i) (I j)) (hI_IW : ∀ i, Disjoint (I i) I_W)
    (hIA_sub_PK : I_A ⊆ F_A ∪ Finset.univ.biUnion F)
    (hI_sub_PS : ∀ i, I i ⊆ F i ∪ F_W) (hIW_sub_FW : I_W ⊆ F_W)
    (hdep_FA : (F_A ∪ paSet G7_MS F_A) ∩ (P_T \ X_T) ⊆ I_A)
    (hdep_Fi : ∀ i, (F i ∪ paSet G7_MS (F i)) ∩ (P_T \ X_T) ⊆ I_A ∪ I i)
    (hdep_FW : (F_W ∪ paSet G7_MS F_W) ∩ (P_T \ X_T) ⊆ Finset.univ.biUnion I ∪ I_W)
    (ihK : Inv7 ((F_A ∪ Finset.univ.biUnion F) \ I_A) (F_A ∪ Finset.univ.biUnion F))
    (ihX : ∀ S ∈ ℱ, Inv7 ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) (S.biUnion F ∪ F_W))
    (hpath_full : Relation.ReflTransGen (FullSwapStep ℱ)
      (fun i => decide (i ∈ J), false) (fun i => decide (i ∈ J), true))
    (hblock_F4 :
      (0 : Fin 7) ∈ I_A → F_W = {6} →
      (∀ S ∈ ℱ, S.biUnion F ∈ ({({2} : Finset (Fin 7)), {3, 5}, {4, 5}, {2, 3, 5}} : Finset (Finset (Fin 7)))) →
      False) :
    Inv7 X_T P_T := by
  set Fall : Finset (Fin 7) := Finset.univ.biUnion F
  set Iall : Finset (Fin 7) := Finset.univ.biUnion I
  set PK : Finset (Fin 7) := F_A ∪ Fall
  set Msum : Finset (Fin 7) := P_T \ X_T
  have hXP : X_T ∩ P_T = X_T := Finset.inter_eq_left.mpr hX_sub
  have hXK_inter : (PK \ I_A) ∩ PK = PK \ I_A := Finset.inter_eq_left.mpr Finset.sdiff_subset
  have hXS_inter : ∀ S : Finset K, ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) ∩ (S.biUnion F ∪ F_W) =
      (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) := fun _ => Finset.inter_eq_left.mpr Finset.sdiff_subset
  have hIA_sub_M : I_A ⊆ Msum := by
    rw [← hI_part]; exact Finset.subset_union_left.trans Finset.subset_union_left
  have hIall_sub_M : Iall ⊆ Msum := by
    rw [← hI_part]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have hIW_sub_M : I_W ⊆ Msum := by
    rw [← hI_part]; exact Finset.subset_union_right
  have hPK_disj_FW : Disjoint PK F_W := by
    refine Finset.disjoint_union_left.mpr ⟨hFA_FW, Finset.disjoint_left.mpr fun v hvF hvW => ?_⟩
    rcases Finset.mem_biUnion.mp hvF with ⟨i, _, hvi⟩
    exact Finset.disjoint_left.mp (hF_FW i) hvi hvW
  have hPK_sub_PT : PK ⊆ P_T := by rw [← hF_part]; exact Finset.subset_union_left
  have hFW_sub_PT : F_W ⊆ P_T := by rw [← hF_part]; exact Finset.subset_union_right
  have hS_sub_PT : ∀ S : Finset K, S.biUnion F ∪ F_W ⊆ P_T := fun S => by
    rw [← hF_part]
    exact Finset.union_subset
      ((Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S)).trans
        (Finset.subset_union_right.trans Finset.subset_union_left))
      Finset.subset_union_right
  obtain ⟨S₀, hS₀⟩ := exists_mem_of_fullPath hpath_full
  -- Helper: any `v ∈ X_T` is in `PK \ I_A` (if `v ∈ PK`) or in EVERY `XS` (if `v ∈ F_W`).
  have hv_in_K_or_X : ∀ v ∈ X_T, (v ∈ PK → v ∈ PK \ I_A) ∧
      (v ∈ F_W → ∀ S ∈ ℱ, v ∈ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) := by
    intro v hvX
    have hvNotM : v ∉ Msum := fun h => (Finset.mem_sdiff.mp h).2 hvX
    constructor
    · intro hvPK; exact Finset.mem_sdiff.mpr ⟨hvPK, fun h => hvNotM (hIA_sub_M h)⟩
    · intro hvFW S _
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hvFW, fun h => ?_⟩
      rcases Finset.mem_union.mp h with hSI | hIW
      · rcases Finset.mem_biUnion.mp hSI with ⟨i, _, hvi⟩
        exact hvNotM (hIall_sub_M (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hvi⟩))
      · exact hvNotM (hIW_sub_M hIW)
  have h0NotXT : (0 : Fin 7) ∉ X_T := by
    intro h0X
    have h0P : (0 : Fin 7) ∈ P_T := hX_sub h0X
    rw [← hF_part, Finset.mem_union] at h0P
    rcases h0P with h0PK | h0FW
    · have := zero_notMem_of_Inv7 ihK; rw [hXK_inter] at this
      exact this ((hv_in_K_or_X 0 h0X).1 h0PK)
    · have := zero_notMem_of_Inv7 (ihX S₀ hS₀); rw [hXS_inter] at this
      exact this ((hv_in_K_or_X 0 h0X).2 h0FW S₀ hS₀)
  have h1NotXT : (1 : Fin 7) ∉ X_T := by
    intro h1X
    have h1P : (1 : Fin 7) ∈ P_T := hX_sub h1X
    rw [← hF_part, Finset.mem_union] at h1P
    rcases h1P with h1PK | h1FW
    · have := one_notMem_of_Inv7 ihK; rw [hXK_inter] at this
      exact this ((hv_in_K_or_X 1 h1X).1 h1PK)
    · have := one_notMem_of_Inv7 (ihX S₀ hS₀); rw [hXS_inter] at this
      exact this ((hv_in_K_or_X 1 h1X).2 h1FW S₀ hS₀)
  simp only [Inv7, hXP]
  by_cases hE : X_T = ∅
  · exact Or.inl hE
  · by_cases h6X : (6 : Fin 7) ∈ X_T
    · -- `6 ∈ X_T`: split on `6 ∈ PK` vs `6 ∈ F_W`!
      have h6P : (6 : Fin 7) ∈ P_T := hX_sub h6X
      rw [← hF_part, Finset.mem_union] at h6P
      rcases h6P with h6PK | h6FW
      · -- **Subcase A: `6 ∈ PK = F_A ∪ Fall`!**
        have h6XK : (6 : Fin 7) ∈ PK \ I_A := (hv_in_K_or_X 6 h6X).1 h6PK
        simp only [Inv7, hXK_inter] at ihK
        have ⟨hXK_eq, hPK_anc⟩ : PK \ I_A = {6} ∧ G7_MS.ancIn PK {6} ∈ ALLOWED_E := by
          rcases ihK with h | ⟨_, _, h6', _, _⟩ | h3
          · rw [h] at h6XK; simp at h6XK
          · exact absurd h6XK h6'
          · exact h3
        have h6NotFW : (6 : Fin 7) ∉ F_W := Finset.disjoint_left.mp hPK_disj_FW h6PK
        have hIA_eq : I_A = PK \ {6} := by
          ext v; simp only [Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · intro hvIA
            exact ⟨hIA_sub_PK hvIA, fun hv6 => by
              subst hv6; exact (Finset.mem_sdiff.mp h6XK).2 hvIA⟩
          · rintro ⟨hvPK, hv6⟩
            by_contra hvNotIA
            have : v ∈ PK \ I_A := Finset.mem_sdiff.mpr ⟨hvPK, hvNotIA⟩
            rw [hXK_eq, Finset.mem_singleton] at this; exact hv6 this
        have h0NotPK : (0 : Fin 7) ∉ PK := ancIn_G7_of_not0_of_clause3 hPK_anc
        -- Prove `0 ∉ F_W` (because `ALLOWED_E` contains `b ∈ {2,3,4} ∩ PK`, and `0 → b` violates `hdep_FA`/`hdep_Fi`!)
        have h0NotFW : (0 : Fin 7) ∉ F_W := by
          intro h0FW
          have h0M : (0 : Fin 7) ∈ Msum := Finset.mem_sdiff.mpr ⟨hFW_sub_PT h0FW, h0NotXT⟩
          have h0NotIA : (0 : Fin 7) ∉ I_A := fun h => h0NotPK (hIA_sub_PK h)
          have h0NotIi : ∀ i : K, (0 : Fin 7) ∉ I i := by
            intro i h0Ii
            obtain ⟨S, hS, hiNotS⟩ := no_universal_idx_full hpath_full i
            have h0NotSI : (0 : Fin 7) ∉ S.biUnion I := by
              intro h; rcases Finset.mem_biUnion.mp h with ⟨j, hjS, h0Ij⟩
              have hji : j ≠ i := fun h' => hiNotS (h' ▸ hjS)
              exact Finset.disjoint_left.mp (hI_I j i hji) h0Ij h0Ii
            have h0NotIW : (0 : Fin 7) ∉ I_W := Finset.disjoint_left.mp (hI_IW i) h0Ii
            have h0XS : (0 : Fin 7) ∈ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h0FW,
                by simp [h0NotSI, h0NotIW]⟩
            have := zero_notMem_of_Inv7 (ihX S hS); rw [hXS_inter] at this; exact this h0XS
          obtain ⟨b, hbQ, hb234⟩ := allowedE_has_234 hPK_anc
          have hbPK : b ∈ PK := G7_MS.ancIn_subset PK {6} hbQ
          rcases Finset.mem_union.mp hbPK with hbFA | hbFall
          · have h0in : (0 : Fin 7) ∈ (F_A ∪ paSet G7_MS F_A) ∩ Msum :=
              Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
                simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨b, hbFA, g7_dir_0_234 hb234⟩), h0M⟩
            exact h0NotIA (hdep_FA h0in)
          · rcases Finset.mem_biUnion.mp hbFall with ⟨i, _, hbi⟩
            have h0in : (0 : Fin 7) ∈ (F i ∪ paSet G7_MS (F i)) ∩ Msum :=
              Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
                simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨b, hbi, g7_dir_0_234 hb234⟩), h0M⟩
            rcases Finset.mem_union.mp (hdep_Fi i h0in) with h0IA | h0Ii
            · exact h0NotIA h0IA
            · exact h0NotIi i h0Ii
        -- Therefore `0 ∉ S.biUnion F ∪ F_W` for all `S ∈ ℱ`, so `F_W \ (S.biUnion I ∪ I_W) = ∅`!
        have hFW_sub_IW : F_W ⊆ I_W := by
          intro v hvFW
          have hvIn_all : ∀ S ∈ ℱ, v ∈ S.biUnion I ∪ I_W := by
            intro S hS
            by_contra hvNot
            have hvXS : v ∈ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hvFW, hvNot⟩
            have h0NotSFW : (0 : Fin 7) ∉ S.biUnion F ∪ F_W := by
              intro h0
              rcases Finset.mem_union.mp h0 with h0S | h0W
              · exact h0NotPK (Finset.mem_union_right _
                  (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S) h0S))
              · exact h0NotFW h0W
            have ihS := ihX S hS
            simp only [Inv7, hXS_inter] at ihS
            rcases ihS with h | ⟨_, _, _, h0anc, _⟩ | ⟨h3, _⟩
            · rw [h] at hvXS; simp at hvXS
            · exact h0NotSFW (G7_MS.ancIn_subset _ _ h0anc)
            · rw [h3, Finset.mem_singleton] at hvXS; exact h6NotFW (hvXS ▸ hvFW)
          have hvM : v ∈ Msum := by
            have := hvIn_all S₀ hS₀
            rcases Finset.mem_union.mp this with hSI | hIW
            · rcases Finset.mem_biUnion.mp hSI with ⟨i, _, hvi⟩
              exact hIall_sub_M (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hvi⟩)
            · exact hIW_sub_M hIW
          rw [← hI_part] at hvM
          rcases Finset.mem_union.mp hvM with hvAI | hvIW
          · rcases Finset.mem_union.mp hvAI with hvIA | hvIall
            · exact absurd hvFW (Finset.disjoint_left.mp hPK_disj_FW (hIA_sub_PK hvIA))
            · rcases Finset.mem_biUnion.mp hvIall with ⟨i, _, hvi⟩
              obtain ⟨S, hS, hiNotS⟩ := no_universal_idx_full hpath_full i
              rcases Finset.mem_union.mp (hvIn_all S hS) with hSI | hIW
              · rcases Finset.mem_biUnion.mp hSI with ⟨j, hjS, hvj⟩
                have hji : j ≠ i := fun h => hiNotS (h ▸ hjS)
                exact absurd hvi (Finset.disjoint_left.mp (hI_I j i hji) hvj)
              · exact hIW
          · exact hvIW
        have hI_empty : ∀ i : K, I i = ∅ := by
          intro i; apply Finset.eq_empty_iff_forall_notMem.mpr; intro v hvi
          rcases Finset.mem_union.mp (hI_sub_PS i hvi) with hvFi | hvFW
          · have hvPK : v ∈ PK := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hvFi⟩)
            by_cases hv6 : v = 6
            · subst hv6; exact (Finset.mem_sdiff.mp (hIall_sub_M (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hvi⟩))).2 h6X
            · have hvIA : v ∈ I_A := by rw [hIA_eq]; exact Finset.mem_sdiff.mpr ⟨hvPK, Finset.notMem_singleton.mpr hv6⟩
              exact Finset.disjoint_left.mp (hIA_I i) hvIA hvi
          · exact Finset.disjoint_left.mp (hI_IW i) hvi (hFW_sub_IW hvFW)
        -- Now `F_W = I_W`, `I i = ∅`, and `F_W ⊆ {1}` (since `6 ∈ PK` has parents `{2,3,4,5}`)!
        have hFW_sub_1 : F_W ⊆ {1} := by
          intro v hvFW
          have hvNot0 : v ≠ 0 := fun h => h0NotFW (h ▸ hvFW)
          have hvNot6 : v ≠ 6 := fun h => h6NotFW (h ▸ hvFW)
          by_cases hv1 : v = 1
          · exact Finset.mem_singleton.mpr hv1
          · exfalso
            have hvB4 : v ∈ B4 := mem_B4_of_ne_016 hvNot0 hv1 hvNot6
            have hvM : v ∈ Msum := hIW_sub_M (hFW_sub_IW hvFW)
            have hvNotIA : v ∉ I_A := fun h => Finset.disjoint_left.mp hPK_disj_FW (hIA_sub_PK h) hvFW
            rcases Finset.mem_union.mp h6PK with h6FA | h6Fall
            · have : v ∈ (F_A ∪ paSet G7_MS F_A) ∩ Msum :=
                Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
                  simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨6, h6FA, g7_dir_B4_6 hvB4⟩), hvM⟩
              exact hvNotIA (hdep_FA this)
            · rcases Finset.mem_biUnion.mp h6Fall with ⟨i, _, h6Fi⟩
              have : v ∈ (F i ∪ paSet G7_MS (F i)) ∩ Msum :=
                Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
                  simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨6, h6Fi, g7_dir_B4_6 hvB4⟩), hvM⟩
              rcases Finset.mem_union.mp (hdep_Fi i this) with hIA | hIi
              · exact hvNotIA hIA
              · rw [hI_empty i] at hIi; simp at hIi
        -- Also if `1 ∈ F_W` then `5 ∉ PK`!
        have h1_not5 : (1 : Fin 7) ∈ F_W → (5 : Fin 7) ∉ PK := by
          intro h1FW h5PK
          have h1M : (1 : Fin 7) ∈ Msum := hIW_sub_M (hFW_sub_IW h1FW)
          have h1NotIA : (1 : Fin 7) ∉ I_A := fun h => Finset.disjoint_left.mp hPK_disj_FW (hIA_sub_PK h) h1FW
          rcases Finset.mem_union.mp h5PK with h5FA | h5Fall
          · have : (1 : Fin 7) ∈ (F_A ∪ paSet G7_MS F_A) ∩ Msum :=
              Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
                simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨5, h5FA, by decide⟩), h1M⟩
            exact h1NotIA (hdep_FA this)
          · rcases Finset.mem_biUnion.mp h5Fall with ⟨i, _, h5Fi⟩
            have : (1 : Fin 7) ∈ (F i ∪ paSet G7_MS (F i)) ∩ Msum :=
              Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
                simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨5, h5Fi, by decide⟩), h1M⟩
            rcases Finset.mem_union.mp (hdep_Fi i this) with hIA | hIi
            · exact h1NotIA hIA
            · rw [hI_empty i] at hIi; simp at hIi
        -- Therefore `X_T = {6}` and `ancIn P_T {6} = ancIn PK {6} ∈ ALLOWED_E`!
        have hXT_eq : X_T = {6} := by
          apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr h6X)
          intro v hvX
          have hvP : v ∈ P_T := hX_sub hvX
          rw [← hF_part, Finset.mem_union] at hvP
          rcases hvP with hvPK | hvFW
          · rw [← hXK_eq]; exact (hv_in_K_or_X v hvX).1 hvPK
          · exact absurd (hIW_sub_M (hFW_sub_IW hvFW)) (fun h => (Finset.mem_sdiff.mp h).2 hvX)
        have hanc_eq : G7_MS.ancIn P_T {6} = G7_MS.ancIn PK {6} := by
          ext v; rw [G7_MS.mem_ancIn_iff, G7_MS.mem_ancIn_iff]
          constructor
          · rintro ⟨y, hy, hvP, hp⟩
            have hy6 : y = 6 := Finset.mem_singleton.mp (Finset.mem_inter.mp hy).1
            subst hy6
            have hnoFW : ∀ w, Relation.ReflTransGen (G7_MS.dirIn P_T) w 6 →
                w ∈ PK ∧ Relation.ReflTransGen (G7_MS.dirIn PK) w 6 := by
              intro w hw; induction hw using Relation.ReflTransGen.head_induction_on with
              | refl => exact ⟨h6PK, Relation.ReflTransGen.refl⟩
              | @head a b hab _ ih =>
                have haPK : a ∈ PK := by
                  have haP := hab.1
                  rw [← hF_part, Finset.mem_union] at haP
                  rcases haP with haPK | haFW
                  · exact haPK
                  · exfalso
                    have ha1 : a = 1 := Finset.mem_singleton.mp (hFW_sub_1 haFW)
                    subst ha1
                    have hb5 : b = 5 := g7_dir_1_eq5 hab.2.2
                    subst hb5; exact h1_not5 haFW ih.1
                exact ⟨haPK, Relation.ReflTransGen.head ⟨haPK, ih.1, hab.2.2⟩ ih.2⟩
            obtain ⟨hvPK, hp'⟩ := hnoFW v hp
            exact ⟨6, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self 6, h6PK⟩, hvPK, hp'⟩
          · rintro ⟨y, hy, hvPK, hp⟩
            exact ⟨y, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1, hPK_sub_PT (Finset.mem_inter.mp hy).2⟩,
              hPK_sub_PT hvPK, rtg_mono (fun a b hab =>
                ⟨hPK_sub_PT hab.1, hPK_sub_PT hab.2.1, hab.2.2⟩) hp⟩
        exact Or.inr (Or.inr ⟨hXT_eq, by rw [hanc_eq]; exact hPK_anc⟩)
      · -- **Subcase B: `6 ∈ F_W`!**
        have h6NotPK : (6 : Fin 7) ∉ PK := Finset.disjoint_right.mp hPK_disj_FW h6FW
        have hXS_clause3 : ∀ S ∈ ℱ,
            (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) = {6} ∧
            G7_MS.ancIn (S.biUnion F ∪ F_W) {6} ∈ ALLOWED_E := by
          intro S hS
          have h6S : (6 : Fin 7) ∈ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) :=
            (hv_in_K_or_X 6 h6X).2 h6FW S hS
          have ihS := ihX S hS
          simp only [Inv7, hXS_inter] at ihS
          rcases ihS with h | ⟨_, _, h6', _, _⟩ | h3
          · rw [h] at h6S; simp at h6S
          · exact absurd h6S h6'
          · exact h3
        -- Every `v ∈ F_W \ {6}` must lie in `I_W` (by `no_universal_idx_full`)!
        have hIW_eq : I_W = F_W \ {6} := by
          ext v; simp only [Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · intro hvIW
            exact ⟨hIW_sub_FW hvIW, fun hv6 => by
              subst hv6; exact (Finset.mem_sdiff.mp (hIW_sub_M hvIW)).2 h6X⟩
          · rintro ⟨hvFW, hv6⟩
            have hvIn_all : ∀ S ∈ ℱ, v ∈ S.biUnion I ∪ I_W := by
              intro S hS
              by_contra hvNot
              have hvXS : v ∈ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hvFW, hvNot⟩
              rw [(hXS_clause3 S hS).1, Finset.mem_singleton] at hvXS
              exact hv6 hvXS
            have hvM : v ∈ Msum := by
              rcases Finset.mem_union.mp (hvIn_all S₀ hS₀) with hSI | hIW
              · rcases Finset.mem_biUnion.mp hSI with ⟨i, _, hvi⟩
                exact hIall_sub_M (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hvi⟩)
              · exact hIW_sub_M hIW
            rw [← hI_part] at hvM
            rcases Finset.mem_union.mp hvM with hvAI | hvIW
            · rcases Finset.mem_union.mp hvAI with hvIA | hvIall
              · exact absurd hvFW (Finset.disjoint_left.mp hPK_disj_FW (hIA_sub_PK hvIA))
              · rcases Finset.mem_biUnion.mp hvIall with ⟨i, _, hvi⟩
                obtain ⟨S, hS, hiNotS⟩ := no_universal_idx_full hpath_full i
                rcases Finset.mem_union.mp (hvIn_all S hS) with hSI | hIW
                · rcases Finset.mem_biUnion.mp hSI with ⟨j, hjS, hvj⟩
                  have hji : j ≠ i := fun h => hiNotS (h ▸ hjS)
                  exact absurd hvi (Finset.disjoint_left.mp (hI_I j i hji) hvj)
                · exact hIW
            · exact hvIW
        -- Hence `I i ⊆ F i` for all `i`, and for every `S ∈ ℱ`, `S.biUnion F ⊆ S.biUnion I` (so `I i = F i` for `i ∈ S`)!
        have hI_sub_F : ∀ i : K, I i ⊆ F i := by
          intro i v hvi
          rcases Finset.mem_union.mp (hI_sub_PS i hvi) with hvFi | hvFW
          · exact hvFi
          · have hv6 : v ≠ 6 := fun h => by
              subst h; exact (Finset.mem_sdiff.mp (hIall_sub_M (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hvi⟩))).2 h6X
            have hvIW : v ∈ I_W := by rw [hIW_eq]; exact Finset.mem_sdiff.mpr ⟨hvFW, Finset.notMem_singleton.mpr hv6⟩
            exact absurd hvIW (Finset.disjoint_left.mp (hI_IW i) hvi)
        have hSF_sub_SI : ∀ S ∈ ℱ, S.biUnion F ⊆ S.biUnion I := by
          intro S hS v hvSF
          have hv6 : v ≠ 6 := fun h => by
            subst h
            exact h6NotPK (Finset.mem_union_right _
              (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S) hvSF))
          by_contra hvNotSI
          have hvNotIW : v ∉ I_W := fun hvIW =>
            Finset.disjoint_left.mp hPK_disj_FW
              (Finset.mem_union_right _ (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S) hvSF))
              (hIW_sub_FW hvIW)
          have hvXS : v ∈ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hvSF, by simp [hvNotSI, hvNotIW]⟩
          rw [(hXS_clause3 S hS).1, Finset.mem_singleton] at hvXS
          exact hv6 hvXS
        -- Split on `0 ∈ PK` vs `0 ∉ PK`!
        by_cases h0PK : (0 : Fin 7) ∈ PK
        · -- `0 ∈ PK`: since `0 ∉ XK`, `0 ∈ I_A`!
          have h0NotXK : (0 : Fin 7) ∉ PK \ I_A := by
            have := zero_notMem_of_Inv7 ihK; rwa [hXK_inter] at this
          have h0IA : (0 : Fin 7) ∈ I_A := by
            by_contra h; exact h0NotXK (Finset.mem_sdiff.mpr ⟨h0PK, h⟩)
          -- From `0 ∈ I_A` and `hdep_FW`, `{0, 1, 2, 3, 4} ∩ F_W = ∅`, so `F_W ⊆ {5, 6}`!
          have hFW_sub_56 : F_W ⊆ {5, 6} := by
            intro v hvFW
            have hvNot0 : v ≠ 0 := fun h => Finset.disjoint_left.mp hPK_disj_FW h0PK (h ▸ hvFW)
            by_cases hv56 : v = 5 ∨ v = 6
            · rcases hv56 with rfl | rfl <;> decide
            · exfalso
              have h0dirv : G7_MS.dir 0 v := by
                have hv1234 : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by
                  fin_cases v <;> simp_all
                rcases hv1234 with rfl | rfl | rfl | rfl <;> decide
              have h0in : (0 : Fin 7) ∈ (F_W ∪ paSet G7_MS F_W) ∩ Msum :=
                Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
                  simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨v, hvFW, h0dirv⟩), hIA_sub_M h0IA⟩
              rcases Finset.mem_union.mp (hdep_FW h0in) with h0Iall | h0IW
              · rcases Finset.mem_biUnion.mp h0Iall with ⟨i, _, h0Ii⟩
                exact Finset.disjoint_left.mp (hIA_I i) h0IA h0Ii
              · exact Finset.disjoint_left.mp hIA_IW h0IA h0IW
          -- For every `S ∈ ℱ`, `S.biUnion F ⊆ B4` (neither `0`, `1`, nor `6`)!
          have hSF_sub_B4 : ∀ S ∈ ℱ, S.biUnion F ⊆ B4 := by
            intro S hS v hvSF
            have hvSI : v ∈ S.biUnion I := hSF_sub_SI S hS hvSF
            rcases Finset.mem_biUnion.mp hvSI with ⟨i, _, hvi⟩
            have hvNotIA : v ∉ I_A := Finset.disjoint_right.mp (hIA_I i) hvi
            have hvPK : v ∈ PK := Finset.mem_union_right _
              (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S) hvSF)
            have hvXK : v ∈ PK \ I_A := Finset.mem_sdiff.mpr ⟨hvPK, hvNotIA⟩
            have hvNot0 : v ≠ 0 := fun h => h0NotXK (h ▸ hvXK)
            have hvNot1 : v ≠ 1 := fun h => by
              have := one_notMem_of_Inv7 ihK; rw [hXK_inter] at this; exact this (h ▸ hvXK)
            have hvNot6 : v ≠ 6 := fun h => h6NotPK (h ▸ hvPK)
            exact mem_B4_of_ne_016 hvNot0 hvNot1 hvNot6
          -- Split on `5 ∈ F_W` vs `5 ∉ F_W`!
          by_cases h5FW : (5 : Fin 7) ∈ F_W
          · -- `F_W = {5, 6}`: every `S ∈ ℱ` has `S.biUnion F ∈ {{3}, {4}, {2, 3}}` → `Fin 3` obstruction!
            exfalso
            have hFW_eq : F_W = {5, 6} := by
              apply Finset.Subset.antisymm hFW_sub_56
              intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl; exact h5FW; exact h6FW
            have hSF_F3 : ∀ S ∈ ℱ, S.biUnion F ∈ ({({3} : Finset (Fin 7)), {4}, {2, 3}} : Finset (Finset (Fin 7))) := by
              intro S hS
              have hanc := (hXS_clause3 S hS).2
              have h0not : (0 : Fin 7) ∉ S.biUnion F ∪ F_W := by
                intro h0; rcases Finset.mem_union.mp h0 with h | h
                · exact (by decide : (0 : Fin 7) ∉ B4) (hSF_sub_B4 S hS h)
                · rw [hFW_eq] at h; exact absurd h (by decide)
              have h1not : (1 : Fin 7) ∉ S.biUnion F ∪ F_W := by
                intro h1; rcases Finset.mem_union.mp h1 with h | h
                · exact (by decide : (1 : Fin 7) ∉ B4) (hSF_sub_B4 S hS h)
                · rw [hFW_eq] at h; exact absurd h (by decide)
              rw [ancIn_G7_6_of_not0_not1 (Finset.mem_union_right _ h6FW) h0not (fun _ => h1not)] at hanc
              have h5notSF : (5 : Fin 7) ∉ S.biUnion F := fun h5SF =>
                Finset.disjoint_left.mp hPK_disj_FW
                  (Finset.mem_union_right _ (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S) h5SF))
                  h5FW
              have heq : ((S.biUnion F ∪ F_W) ∩ B4) ∪ {6} = S.biUnion F ∪ {5, 6} := by
                rw [hFW_eq]; ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro (⟨hSF | rfl | rfl, _⟩ | rfl)
                  · exact Or.inl hSF
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr rfl)
                  · exact Or.inr (Or.inr rfl)
                · rintro (hSF | rfl | rfl)
                  · exact Or.inl ⟨Or.inl hSF, hSF_sub_B4 S hS hSF⟩
                  · exact Or.inl ⟨Or.inr (Or.inl rfl), by decide⟩
                  · exact Or.inr rfl
              rw [heq] at hanc
              simp only [ALLOWED_E, Finset.mem_insert, Finset.mem_singleton] at hanc
              have hsub234 : S.biUnion F ⊆ {2, 3, 4} := fun v hv =>
                mem_234_of_B4_ne5 (hSF_sub_B4 S hS hv) (fun h => h5notSF (h ▸ hv))
              have hdrop56 : ∀ Q : Finset (Fin 7), (5 : Fin 7) ∉ Q → (6 : Fin 7) ∉ Q →
                  S.biUnion F ∪ {5, 6} = Q ∪ {5, 6} → S.biUnion F = Q := by
                intro Q h5Q h6Q hEq
                have h6notSF : (6 : Fin 7) ∉ S.biUnion F := fun h =>
                  (by decide : (6 : Fin 7) ∉ B4) (hSF_sub_B4 S hS h)
                ext v; constructor
                · intro hv
                  have hv' : v ∈ Q ∪ {5, 6} := hEq ▸ Finset.mem_union_left _ hv
                  rcases Finset.mem_union.mp hv' with h | h
                  · exact h
                  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
                    rcases h with rfl | rfl
                    · exact absurd hv h5notSF
                    · exact absurd hv h6notSF
                · intro hv
                  have hv' : v ∈ S.biUnion F ∪ {5, 6} := hEq.symm ▸ Finset.mem_union_left _ hv
                  rcases Finset.mem_union.mp hv' with h | h
                  · exact h
                  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
                    rcases h with rfl | rfl
                    · exact absurd hv h5Q
                    · exact absurd hv h6Q
              rcases hanc with h | h | h | h
              · exfalso
                have h5in : (5 : Fin 7) ∈ ({2, 6} : Finset (Fin 7)) := h ▸ Finset.mem_union_right _ (by decide)
                exact absurd h5in (by decide)
              · rw [hdrop56 {3} (by decide) (by decide) h]; decide
              · rw [hdrop56 {4} (by decide) (by decide) h]; decide
              · rw [hdrop56 {2, 3} (by decide) (by decide) h]; decide
            -- Project `FullSwapStep ℱ` onto `Fin 3` (`0 ↦ 2`, `1 ↦ 3`, `2 ↦ 4`)!
            let node3 : Fin 3 → Fin 7 := ![2, 3, 4]
            let proj3 : (K → Bool) → (Fin 3 → Bool) := fun s idx =>
              if h : ∃ i : K, node3 idx ∈ F i then s (Classical.choose h) else false
            have hproj_step : ∀ st₁ st₂, FullSwapStep ℱ st₁ st₂ →
                FullSwapStep ({({1} : Finset (Fin 3)), {2}, {0, 1}} : Finset (Finset (Fin 3)))
                  (proj3 st₁.1, st₁.2) (proj3 st₂.1, st₂.2) := by
              intro st₁ st₂ ⟨S, hS, hmatch, hw2, hs2⟩
              let S3 : Finset (Fin 3) := Finset.univ.filter (fun idx : Fin 3 => node3 idx ∈ S.biUnion F)
              have hS3_mem : S3 ∈ ({({1} : Finset (Fin 3)), {2}, {0, 1}} : Finset (Finset (Fin 3))) := by
                have hSF := hSF_F3 S hS
                simp only [Finset.mem_insert, Finset.mem_singleton] at hSF ⊢
                rcases hSF with h | h | h
                · left; ext idx; fin_cases idx <;> simp [S3, node3, h]
                · right; left; ext idx; fin_cases idx <;> simp [S3, node3, h]
                · right; right; ext idx; fin_cases idx <;> simp [S3, node3, h]
              refine ⟨S3, hS3_mem, ?_, hw2, ?_⟩
              · intro idx hidx
                have hmem : node3 idx ∈ S.biUnion F := (Finset.mem_filter.mp hidx).2
                rcases Finset.mem_biUnion.mp hmem with ⟨i, hiS, hni⟩
                have hex : ∃ j : K, node3 idx ∈ F j := ⟨i, hni⟩
                have hch : Classical.choose hex = i := by
                  by_contra hne
                  exact Finset.disjoint_left.mp (hF_F _ i hne) (Classical.choose_spec hex) hni
                simp only [proj3, hex, ↓reduceDIte, hch]
                exact hmatch i hiS
              · funext idx
                by_cases hidx : idx ∈ S3
                · have hmem : node3 idx ∈ S.biUnion F := (Finset.mem_filter.mp hidx).2
                  rcases Finset.mem_biUnion.mp hmem with ⟨i, hiS, hni⟩
                  have hex : ∃ j : K, node3 idx ∈ F j := ⟨i, hni⟩
                  have hch : Classical.choose hex = i := by
                    by_contra hne
                    exact Finset.disjoint_left.mp (hF_F _ i hne) (Classical.choose_spec hex) hni
                  simp only [proj3, hex, ↓reduceDIte, hch, hs2, hiS, hidx]
                · simp only [hidx, ↓reduceIte, proj3]
                  split_ifs with hex
                  · have hnotS : Classical.choose hex ∉ S := fun hiS =>
                      hidx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                        Finset.mem_biUnion.mpr ⟨_, hiS, Classical.choose_spec hex⟩⟩)
                    rw [hs2]; simp [hnotS]
                  · rfl
            have hpath3 : Relation.ReflTransGen
                (FullSwapStep ({({1} : Finset (Fin 3)), {2}, {0, 1}} : Finset (Finset (Fin 3))))
                (proj3 (fun i => decide (i ∈ J)), false) (proj3 (fun i => decide (i ∈ J)), true) := by
              have hgen : ∀ st, Relation.ReflTransGen (FullSwapStep ℱ)
                  (fun i => decide (i ∈ J), false) st →
                  Relation.ReflTransGen
                    (FullSwapStep ({({1} : Finset (Fin 3)), {2}, {0, 1}} : Finset (Finset (Fin 3))))
                    (proj3 (fun i => decide (i ∈ J)), false) (proj3 st.1, st.2) := by
                intro st hp; induction hp with
                | refl => exact Relation.ReflTransGen.refl
                | tail _ hs ih => exact Relation.ReflTransGen.tail ih (hproj_step _ _ hs)
              exact hgen _ hpath_full
            exact F3_no_fullPath _ hpath3
          · -- `F_W = {6}`: every `S ∈ ℱ` has `S.biUnion F ∈ {{2}, {3, 5}, {4, 5}, {2, 3, 5}}` → invoke `hblock_F4`!
            exfalso
            have hFW_eq : F_W = {6} := by
              apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr h6FW)
              intro v hv; have := hFW_sub_56 hv
              simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
              rcases this with rfl | rfl; exact absurd hv h5FW; rfl
            apply hblock_F4 h0IA hFW_eq
            intro S hS
            have hanc := (hXS_clause3 S hS).2
            have h0not : (0 : Fin 7) ∉ S.biUnion F ∪ F_W := by
              intro h0; rcases Finset.mem_union.mp h0 with h | h
              · exact (by decide : (0 : Fin 7) ∉ B4) (hSF_sub_B4 S hS h)
              · rw [hFW_eq] at h; exact absurd h (by decide)
            have h1not : (1 : Fin 7) ∉ S.biUnion F ∪ F_W := by
              intro h1; rcases Finset.mem_union.mp h1 with h | h
              · exact (by decide : (1 : Fin 7) ∉ B4) (hSF_sub_B4 S hS h)
              · rw [hFW_eq] at h; exact absurd h (by decide)
            rw [ancIn_G7_6_of_not0_not1 (Finset.mem_union_right _ h6FW) h0not (fun _ => h1not)] at hanc
            have heq : ((S.biUnion F ∪ F_W) ∩ B4) ∪ {6} = S.biUnion F ∪ {6} := by
              rw [hFW_eq]; ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton]
              constructor
              · rintro (⟨hSF | rfl, _⟩ | rfl)
                · exact Or.inl hSF
                · exact Or.inr rfl
                · exact Or.inr rfl
              · rintro (hSF | rfl)
                · exact Or.inl ⟨Or.inl hSF, hSF_sub_B4 S hS hSF⟩
                · exact Or.inr rfl
            rw [heq] at hanc
            have h6notSF : (6 : Fin 7) ∉ S.biUnion F := fun h =>
              (by decide : (6 : Fin 7) ∉ B4) (hSF_sub_B4 S hS h)
            simp only [ALLOWED_E, Finset.mem_insert, Finset.mem_singleton] at hanc
            have hdrop6 : ∀ Q : Finset (Fin 7), (6 : Fin 7) ∉ Q → S.biUnion F ∪ {6} = Q ∪ {6} →
                S.biUnion F = Q := by
              intro Q h6Q hEq; ext v; constructor
              · intro hv
                have hv' : v ∈ Q ∪ {6} := hEq ▸ Finset.mem_union_left _ hv
                rcases Finset.mem_union.mp hv' with h | h
                · exact h
                · exact absurd (Finset.mem_singleton.mp h ▸ hv) h6notSF
              · intro hv
                have hv' : v ∈ S.biUnion F ∪ {6} := hEq.symm ▸ Finset.mem_union_left _ hv
                rcases Finset.mem_union.mp hv' with h | h
                · exact h
                · exact absurd (Finset.mem_singleton.mp h ▸ hv) h6Q
            rcases hanc with h | h | h | h
            · rw [hdrop6 {2} (by decide) h]; decide
            · rw [hdrop6 {3, 5} (by decide) h]; decide
            · rw [hdrop6 {4, 5} (by decide) h]; decide
            · rw [hdrop6 {2, 3, 5} (by decide) h]; decide
        · -- `0 ∉ PK`: then `XK = ∅`, so `PK = I_A`, every used `F i = ∅`, `ancIn P_T {6} = ancIn F_W {6} ∈ ALLOWED_E`!
          simp only [Inv7, hXK_inter] at ihK
          have hXK_empty : PK \ I_A = ∅ := by
            rcases ihK with h | ⟨_, _, _, h0anc, _⟩ | ⟨h3, _⟩
            · exact h
            · exact absurd (G7_MS.ancIn_subset PK _ h0anc) h0PK
            · exfalso
              have h6in : (6 : Fin 7) ∈ PK \ I_A := by rw [h3]; exact Finset.mem_singleton_self 6
              exact h6NotPK (Finset.mem_sdiff.mp h6in).1
          have hPK_eq_IA : PK = I_A :=
            Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hXK_empty) hIA_sub_PK
          have hSF0_empty : S₀.biUnion F = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr; intro v hvSF
            have hvSI : v ∈ S₀.biUnion I := hSF_sub_SI S₀ hS₀ hvSF
            rcases Finset.mem_biUnion.mp hvSI with ⟨i, _, hvi⟩
            have hvIA : v ∈ I_A := by
              rw [← hPK_eq_IA]
              exact Finset.mem_union_right _
                (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S₀) hvSF)
            exact Finset.disjoint_left.mp (hIA_I i) hvIA hvi
          have hFW_anc : G7_MS.ancIn F_W {6} ∈ ALLOWED_E := by
            have := (hXS_clause3 S₀ hS₀).2
            rwa [hSF0_empty, Finset.empty_union] at this
          have hXT_eq : X_T = {6} := by
            apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr h6X)
            intro v hvX
            have hvP : v ∈ P_T := hX_sub hvX
            rw [← hF_part, Finset.mem_union] at hvP
            rcases hvP with hvPK | hvFW
            · rw [hPK_eq_IA] at hvPK
              exact absurd (hIA_sub_M hvPK) (fun h => (Finset.mem_sdiff.mp h).2 hvX)
            · by_contra hv6
              have hvIW : v ∈ I_W := by rw [hIW_eq]; exact Finset.mem_sdiff.mpr ⟨hvFW, hv6⟩
              exact (Finset.mem_sdiff.mp (hIW_sub_M hvIW)).2 hvX
          have hanc_eq : G7_MS.ancIn P_T {6} = G7_MS.ancIn F_W {6} := by
            ext v; rw [G7_MS.mem_ancIn_iff, G7_MS.mem_ancIn_iff]
            constructor
            · rintro ⟨y, hy, hvP, hp⟩
              have hy6 : y = 6 := Finset.mem_singleton.mp (Finset.mem_inter.mp hy).1
              subst hy6
              have hnoPK : ∀ w, Relation.ReflTransGen (G7_MS.dirIn P_T) w 6 →
                  w ∈ F_W ∧ Relation.ReflTransGen (G7_MS.dirIn F_W) w 6 := by
                intro w hw; induction hw using Relation.ReflTransGen.head_induction_on with
                | refl => exact ⟨h6FW, Relation.ReflTransGen.refl⟩
                | @head a b hab _ ih =>
                  have haFW : a ∈ F_W := by
                    have haP := hab.1
                    rw [← hF_part, Finset.mem_union] at haP
                    rcases haP with haPK | haFW
                    · exfalso
                      have haIA : a ∈ I_A := hPK_eq_IA ▸ haPK
                      have haIn : a ∈ (F_W ∪ paSet G7_MS F_W) ∩ Msum :=
                        Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
                          simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
                          exact ⟨b, ih.1, hab.2.2⟩), hIA_sub_M haIA⟩
                      rcases Finset.mem_union.mp (hdep_FW haIn) with haIall | haIW
                      · rcases Finset.mem_biUnion.mp haIall with ⟨i, _, hai⟩
                        exact Finset.disjoint_left.mp (hIA_I i) haIA hai
                      · exact Finset.disjoint_left.mp hIA_IW haIA haIW
                    · exact haFW
                  exact ⟨haFW, Relation.ReflTransGen.head ⟨haFW, ih.1, hab.2.2⟩ ih.2⟩
              obtain ⟨hvFW, hp'⟩ := hnoPK v hp
              exact ⟨6, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self 6, h6FW⟩, hvFW, hp'⟩
            · rintro ⟨y, hy, hvFW, hp⟩
              exact ⟨y, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1, hFW_sub_PT (Finset.mem_inter.mp hy).2⟩,
                hFW_sub_PT hvFW, rtg_mono (fun a b hab =>
                  ⟨hFW_sub_PT hab.1, hFW_sub_PT hab.2.1, hab.2.2⟩) hp⟩
          exact Or.inr (Or.inr ⟨hXT_eq, by rw [hanc_eq]; exact hFW_anc⟩)
    · -- **`6 ∉ X_T` and `X_T ≠ ∅`:** Clause 2!
      obtain ⟨v, hvX⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      have hget_anc : ∀ w ∈ X_T, (0 : Fin 7) ∈ P_T ∧ (w = 5 → (1 : Fin 7) ∈ P_T) := by
        intro w hwX
        have hwne6 : w ≠ 6 := fun h => h6X (h ▸ hwX)
        have hwP : w ∈ P_T := hX_sub hwX
        rw [← hF_part, Finset.mem_union] at hwP
        rcases hwP with hwPK | hwFW
        · have hwXK : w ∈ PK \ I_A := (hv_in_K_or_X w hwX).1 hwPK
          simp only [Inv7, hXK_inter] at ihK
          rcases ihK with h | ⟨_, _, _, h0a, h5a⟩ | ⟨h3, _⟩
          · rw [h] at hwXK; simp at hwXK
          · exact ⟨hPK_sub_PT (G7_MS.ancIn_subset _ _ h0a),
              fun hw5 => hPK_sub_PT (G7_MS.ancIn_subset _ _ (h5a (hw5 ▸ hwXK)))⟩
          · rw [h3, Finset.mem_singleton] at hwXK; exact absurd hwXK hwne6
        · have hwXS : w ∈ (S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W) :=
            (hv_in_K_or_X w hwX).2 hwFW S₀ hS₀
          have ihS := ihX S₀ hS₀
          simp only [Inv7, hXS_inter] at ihS
          rcases ihS with h | ⟨_, _, _, h0a, h5a⟩ | ⟨h3, _⟩
          · rw [h] at hwXS; simp at hwXS
          · exact ⟨hS_sub_PT S₀ (G7_MS.ancIn_subset _ _ h0a),
              fun hw5 => hS_sub_PT S₀ (G7_MS.ancIn_subset _ _ (h5a (hw5 ▸ hwXS)))⟩
          · rw [h3, Finset.mem_singleton] at hwXS; exact absurd hwXS hwne6
      have h0PT : (0 : Fin 7) ∈ P_T := (hget_anc v hvX).1
      have hvB4 : v ∈ B4 := mem_B4_of_ne_016 (fun h => h0NotXT (h ▸ hvX))
        (fun h => h1NotXT (h ▸ hvX)) (fun h => h6X (h ▸ hvX))
      have h0anc : (0 : Fin 7) ∈ G7_MS.ancIn P_T X_T := by
        rw [← hXP]
        exact ancIn_G7_mem0_of_B4 hvX (hX_sub hvX) hvB4 h0PT (hget_anc v hvX).2
      refine Or.inr (Or.inl ⟨h0NotXT, h1NotXT, h6X, h0anc, fun h5X => ?_⟩)
      rw [← hXP]
      exact ancIn_G7_mem1_of_5 h5X (hX_sub h5X) ((hget_anc 5 h5X).2 rfl)

set_option maxHeartbeats 2000000 in
/-- **Inductive Closure Theorem (`TCUnifiedDerivable_preserves_Inv7`):**
Every atom derivable by `TCUnified` (`TC + ADMG FactorSwapProj + ADMG SplitFactorSwapProj`)
from `S7_MS` on `G7_MS` satisfies `Inv7`! -/
theorem TCUnifiedDerivable_preserves_Inv7 {X P : Finset (Fin 7)}
    (h : TCUnifiedDerivable G7_MS S7_MS X P) : Inv7 X P := by
  induction h with
  | @input p hp _ =>
    simp only [S7_MS, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨by decide, by decide, by decide, by decide, fun _ => by decide⟩)
    · exact Or.inr (Or.inr ⟨by decide, by decide⟩)
    · exact Or.inr (Or.inr ⟨by decide, by decide⟩)
    · exact Or.inr (Or.inr ⟨by decide, by decide⟩)
    · exact Or.inr (Or.inr ⟨by decide, by decide⟩)
  | empty P => exact Or.inl (by simp)
  | @canon_down X P hXP _ ih =>
    have hXsubA : X ⊆ G7_MS.ancIn P X := fun v hv => by
      rw [G7_MS.mem_ancIn_iff]
      exact ⟨v, Finset.mem_inter.mpr ⟨hv, hXP hv⟩, hXP hv, Relation.ReflTransGen.refl⟩
    have hinterP : X ∩ P = X := Finset.inter_eq_left.mpr hXP
    have hinterA : X ∩ G7_MS.ancIn P X = X := Finset.inter_eq_left.mpr hXsubA
    simp only [Inv7, hinterP] at ih
    simp only [Inv7, hinterA]
    rcases ih with rfl | ⟨h0X, h1X, h6X, h0a, h5a⟩ | ⟨rfl, hanc⟩
    · exact Or.inl rfl
    · rw [ancIn_idem hXP]; exact Or.inr (Or.inl ⟨h0X, h1X, h6X, h0a, h5a⟩)
    · rw [ancIn_idem hXP]; exact Or.inr (Or.inr ⟨rfl, hanc⟩)
  | @canon_up X P hXP _ ih =>
    have hXsubA : X ⊆ G7_MS.ancIn P X := fun v hv => by
      rw [G7_MS.mem_ancIn_iff]
      exact ⟨v, Finset.mem_inter.mpr ⟨hv, hXP hv⟩, hXP hv, Relation.ReflTransGen.refl⟩
    have hinterP : X ∩ P = X := Finset.inter_eq_left.mpr hXP
    have hinterA : X ∩ G7_MS.ancIn P X = X := Finset.inter_eq_left.mpr hXsubA
    simp only [Inv7, hinterA] at ih
    simp only [Inv7, hinterP]
    rcases ih with rfl | ⟨h0X, h1X, h6X, h0a, h5a⟩ | ⟨rfl, hanc⟩
    · exact Or.inl rfl
    · rw [ancIn_idem hXP] at h0a h5a; exact Or.inr (Or.inl ⟨h0X, h1X, h6X, h0a, h5a⟩)
    · rw [ancIn_idem hXP] at hanc; exact Or.inr (Or.inr ⟨rfl, hanc⟩)
  | @r1 X P X' hXP hX'X _ ih =>
    have hinterP : X ∩ P = X := Finset.inter_eq_left.mpr hXP
    have hinterP' : X' ∩ P = X' := Finset.inter_eq_left.mpr (hX'X.trans hXP)
    simp only [Inv7, hinterP] at ih
    simp only [Inv7, hinterP']
    rcases ih with rfl | ⟨h0X, h1X, h6X, h0a, h5a⟩ | ⟨rfl, hanc⟩
    · exact Or.inl (Finset.subset_empty.mp hX'X)
    · by_cases hE : X' = ∅
      · exact Or.inl hE
      · obtain ⟨v, hvX'⟩ := Finset.nonempty_iff_ne_empty.mpr hE
        have h0P : (0 : Fin 7) ∈ P := G7_MS.ancIn_subset P X h0a
        have hvB : v ∈ B4 := mem_B4_of_ne_016 (fun h => h0X (hX'X (h ▸ hvX')))
          (fun h => h1X (hX'X (h ▸ hvX'))) (fun h => h6X (hX'X (h ▸ hvX')))
        have h0a' : (0 : Fin 7) ∈ G7_MS.ancIn P X' := by
          rw [← hinterP']
          exact ancIn_G7_mem0_of_B4 hvX' (hXP (hX'X hvX')) hvB h0P
            (fun hv5 => G7_MS.ancIn_subset P X (h5a (hX'X (hv5 ▸ hvX'))))
        refine Or.inr (Or.inl ⟨fun h => h0X (hX'X h), fun h => h1X (hX'X h),
          fun h => h6X (hX'X h), h0a', fun h5X' => ?_⟩)
        rw [← hinterP']
        exact ancIn_G7_mem1_of_5 h5X' (hXP (hX'X h5X')) (G7_MS.ancIn_subset P X (h5a (hX'X h5X')))
    · rcases Finset.subset_singleton_iff.mp hX'X with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨rfl, hanc⟩)
  | @r2 X P C hXP hanc _ ih =>
    set X' := PGIDHorizon.latProjCCompOfSet G7_MS (P \ X) X C
    set Blk := latProjBlock G7_MS (P \ X) X'
    have hX'sub : X' ⊆ X := PGIDHorizon.latProjCCompOfSet_subset G7_MS (P \ X) X C
    have hX'blk : X' ⊆ Blk := fun v hv => by simp [Blk, latProjBlock, hv]
    have hBlkSubP : Blk ⊆ P := fun v hv => by
      simp only [Blk, latProjBlock, Finset.mem_union, Finset.mem_filter] at hv
      rcases hv with h1 | ⟨h2, _⟩
      · exact hXP (hX'sub h1)
      · exact (Finset.mem_sdiff.mp h2).1
    have hinterP : X ∩ P = X := Finset.inter_eq_left.mpr hXP
    have hinterB : X' ∩ Blk = X' := Finset.inter_eq_left.mpr hX'blk
    simp only [Inv7, hinterP] at ih
    simp only [Inv7, hinterB]
    by_cases hE : X' = ∅
    · exact Or.inl hE
    · rcases ih with rfl | ⟨h0X, h1X, h6X, h0a, h5a⟩ | ⟨rfl, hP6⟩
      · exact Or.inl (Finset.subset_empty.mp hX'sub)
      · obtain ⟨v, hvX'⟩ := Finset.nonempty_iff_ne_empty.mpr hE
        have h0P : (0 : Fin 7) ∈ P := G7_MS.ancIn_subset P X h0a
        have h0PX : (0 : Fin 7) ∈ P \ X := Finset.mem_sdiff.mpr ⟨h0P, h0X⟩
        have hvB : v ∈ B4 := mem_B4_of_ne_016 (fun h => h0X (hX'sub (h ▸ hvX')))
          (fun h => h1X (hX'sub (h ▸ hvX'))) (fun h => h6X (hX'sub (h ▸ hvX')))
        have h1Blk_of_5 : (5 : Fin 7) ∈ X' → (1 : Fin 7) ∈ Blk := by
          intro h5X'
          have h1P : (1 : Fin 7) ∈ P := G7_MS.ancIn_subset P X (h5a (hX'sub h5X'))
          have h1PX : (1 : Fin 7) ∈ P \ X := Finset.mem_sdiff.mpr ⟨h1P, h1X⟩
          simp only [Blk, latProjBlock, Finset.mem_union, Finset.mem_filter]
          exact Or.inr ⟨h1PX, 5, h5X', Relation.ReflTransGen.single ⟨h1PX, by decide⟩⟩
        have h0Blk : (0 : Fin 7) ∈ Blk := by
          simp only [Blk, latProjBlock, Finset.mem_union, Finset.mem_filter]
          refine Or.inr ⟨h0PX, v, hvX', ?_⟩
          by_cases hv5 : v = 5
          · subst hv5
            have h1P : (1 : Fin 7) ∈ P := G7_MS.ancIn_subset P X (h5a (hX'sub hvX'))
            have h1PX : (1 : Fin 7) ∈ P \ X := Finset.mem_sdiff.mpr ⟨h1P, h1X⟩
            exact Relation.ReflTransGen.head ⟨h0PX, by decide⟩
              (Relation.ReflTransGen.single ⟨h1PX, by decide⟩)
          · have hv234 : v = 2 ∨ v = 3 ∨ v = 4 := by fin_cases v <;> simp_all [B4]
            exact Relation.ReflTransGen.single ⟨h0PX, g7_dir_0_234 hv234⟩
        have h0a' : (0 : Fin 7) ∈ G7_MS.ancIn Blk X' := by
          rw [← hinterB]
          exact ancIn_G7_mem0_of_B4 hvX' (hX'blk hvX') hvB h0Blk (fun hv5 => h1Blk_of_5 (hv5 ▸ hvX'))
        refine Or.inr (Or.inl ⟨fun h => h0X (hX'sub h), fun h => h1X (hX'sub h),
          fun h => h6X (hX'sub h), h0a', fun h5X' => ?_⟩)
        rw [← hinterB]
        exact ancIn_G7_mem1_of_5 h5X' (hX'blk h5X') (h1Blk_of_5 h5X')
      · have hX'eq : X' = {6} := (Finset.subset_singleton_iff.mp hX'sub).resolve_left hE
        have hBlkEq : Blk = P := by
          apply Finset.Subset.antisymm hBlkSubP
          intro v hvP
          have hvA : v ∈ G7_MS.ancIn P {6} := hanc.symm ▸ hvP
          rw [G7_MS.mem_ancIn_iff] at hvA
          rcases hvA with ⟨y, hy, _, hp⟩
          have hy6 : y = 6 := Finset.mem_singleton.mp (Finset.mem_inter.mp hy).1
          subst hy6
          by_cases hv6 : v = 6
          · subst hv6; exact hX'blk (by rw [hX'eq]; exact Finset.mem_singleton_self 6)
          · simp only [Blk, latProjBlock, Finset.mem_union, Finset.mem_filter]
            refine Or.inr ⟨Finset.mem_sdiff.mpr ⟨hvP, Finset.notMem_singleton.mpr hv6⟩, 6,
              by rw [hX'eq]; exact Finset.mem_singleton_self 6, ?_⟩
            have hlift : ∀ w, Relation.ReflTransGen (G7_MS.dirIn P) w 6 →
                reachVia G7_MS (P \ {6}) w 6 := by
              intro w hw; induction hw using Relation.ReflTransGen.head_induction_on with
              | refl => exact Relation.ReflTransGen.refl
              | @head a b hab hrest ih =>
                have haNot6 : a ≠ 6 := by
                  intro h6a; subst h6a; exact G7_MS.acyclic 6 (by
                    have : ∀ c, Relation.ReflTransGen (G7_MS.dirIn P) b c →
                        Relation.TransGen G7_MS.dir 6 c := by
                      intro c hc; induction hc with
                      | refl => exact Relation.TransGen.single hab.2.2
                      | tail _ hbc ihc => exact Relation.TransGen.tail ihc hbc.2.2
                    exact this 6 hrest)
                exact Relation.ReflTransGen.head
                  ⟨Finset.mem_sdiff.mpr ⟨hab.1, Finset.notMem_singleton.mpr haNot6⟩, hab.2.2⟩ ih
            exact hlift v hp
        rw [hX'eq, hBlkEq]; exact Or.inr (Or.inr ⟨rfl, hP6⟩)
  | @r4 X S₁ S₂ hdisj _ h12 h21 _ _ ihT _ =>
    have hsub : openIdx G7_MS X (S₁ ∪ S₂) S₂ ⊆ X ∩ S₂ := by
      intro w hw
      rcases mem_openIdx7_iff.mp hw with ⟨hwS2, hwX | ⟨v, hv, hdir⟩⟩
      · exact Finset.mem_inter.mpr ⟨hwX, hwS2⟩
      · have hvS1 : v ∈ S₁ := (Finset.mem_union.mp (Finset.mem_sdiff.mp hv).1).resolve_right (Finset.mem_sdiff.mp hv).2
        exact Finset.mem_inter.mpr ⟨h12 v hvS1 w hwS2 hdir, hwS2⟩
    have hsubU : X ∩ S₂ ⊆ X ∩ (S₁ ∪ S₂) := Finset.inter_subset_inter_left Finset.subset_union_right
    simp only [Inv7, openIdx7_inter_self]
    rcases ihT with hE | ⟨h0X, h1X, h6X, h0a, h5a⟩ | ⟨h6U, hU6⟩
    · exact Or.inl (Finset.subset_empty.mp ((hsub.trans hsubU).trans (by rw [hE])))
    · by_cases hemp : openIdx G7_MS X (S₁ ∪ S₂) S₂ = ∅
      · exact Or.inl hemp
      · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hvXU : v ∈ X ∩ (S₁ ∪ S₂) := hsubU (hsub hv)
        have hvS2 : v ∈ S₂ := (Finset.mem_inter.mp (hsub hv)).2
        have hvB : v ∈ B4 := mem_B4_of_ne_016 (fun h => h0X (h ▸ hvXU))
          (fun h => h1X (h ▸ hvXU)) (fun h => h6X (h ▸ hvXU))
        have h0U : (0 : Fin 7) ∈ S₁ ∪ S₂ := G7_MS.ancIn_subset _ _ h0a
        have h1S2_of_5 : (5 : Fin 7) ∈ openIdx G7_MS X (S₁ ∪ S₂) S₂ → (1 : Fin 7) ∈ S₂ := by
          intro h5o
          have h5XU : (5 : Fin 7) ∈ X ∩ (S₁ ∪ S₂) := hsubU (hsub h5o)
          have h5S2 : (5 : Fin 7) ∈ S₂ := (Finset.mem_inter.mp (hsub h5o)).2
          have h1U : (1 : Fin 7) ∈ S₁ ∪ S₂ := G7_MS.ancIn_subset _ _ (h5a h5XU)
          rcases Finset.mem_union.mp h1U with h1S1 | h1S2
          · exact absurd (Finset.mem_inter.mpr ⟨h21 5 h5S2 1 h1S1 (by decide), h1U⟩) h1X
          · exact h1S2
        have h0S2 : (0 : Fin 7) ∈ S₂ := by
          rcases Finset.mem_union.mp h0U with h0S1 | h0S2
          · exfalso
            by_cases hv5 : v = 5
            · subst hv5
              have h1S2 : (1 : Fin 7) ∈ S₂ := h1S2_of_5 hv
              exact h0X (Finset.mem_inter.mpr ⟨h21 1 h1S2 0 h0S1 (by decide), h0U⟩)
            · have hv234 : v = 2 ∨ v = 3 ∨ v = 4 := eq_234_of_B4_ne5 hvB hv5
              exact h0X (Finset.mem_inter.mpr ⟨h21 v hvS2 0 h0S1 (g7_dir_0_234 hv234), h0U⟩)
          · exact h0S2
        have h0a' : (0 : Fin 7) ∈ G7_MS.ancIn S₂ (openIdx G7_MS X (S₁ ∪ S₂) S₂) := by
          rw [← openIdx7_inter_self]
          exact ancIn_G7_mem0_of_B4 hv hvS2 hvB h0S2 (fun hv5 => h1S2_of_5 (hv5 ▸ hv))
        refine Or.inr (Or.inl ⟨fun h => h0X (hsubU (hsub h)), fun h => h1X (hsubU (hsub h)),
          fun h => h6X (hsubU (hsub h)), h0a', fun h5o => ?_⟩)
        rw [← openIdx7_inter_self]
        exact ancIn_G7_mem1_of_5 h5o (openIdx7_sub_S h5o) (h1S2_of_5 h5o)
    · by_cases h6S2 : (6 : Fin 7) ∈ S₂
      · have h6X : (6 : Fin 7) ∈ X := (Finset.mem_inter.mp (by rw [h6U]; exact Finset.mem_singleton_self 6)).1
        have hopenEq : openIdx G7_MS X (S₁ ∪ S₂) S₂ = {6} := by
          apply Finset.Subset.antisymm ((hsub.trans hsubU).trans (by rw [h6U]))
          exact Finset.singleton_subset_iff.mpr (mem_openIdx7_of_mem h6X h6S2)
        have hnoCross : ∀ v ∈ S₂, ∀ w ∈ S₁, ¬ G7_MS.dir w v := by
          intro v hvS2 w hwS1 hdir
          have hwX : w ∈ X := h21 v hvS2 w hwS1 hdir
          have hwIn : w ∈ X ∩ (S₁ ∪ S₂) := Finset.mem_inter.mpr ⟨hwX, Finset.mem_union_left _ hwS1⟩
          rw [h6U, Finset.mem_singleton] at hwIn
          subst hwIn; exact Finset.disjoint_left.mp hdisj hwS1 h6S2
        have hancEq : G7_MS.ancIn S₂ {6} = G7_MS.ancIn (S₁ ∪ S₂) {6} := by
          ext v; rw [G7_MS.mem_ancIn_iff, G7_MS.mem_ancIn_iff]
          constructor
          · rintro ⟨y, hy, hvS2, hp⟩
            exact ⟨y, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1, Finset.mem_union_right _ (Finset.mem_inter.mp hy).2⟩,
              Finset.mem_union_right _ hvS2,
              rtg_mono (fun a b hab =>
                ⟨Finset.mem_union_right _ hab.1, Finset.mem_union_right _ hab.2.1, hab.2.2⟩) hp⟩
          · rintro ⟨y, hy, hvU, hp⟩
            have hy6 : y = 6 := Finset.mem_singleton.mp (Finset.mem_inter.mp hy).1
            subst hy6
            have hstay : ∀ w, Relation.ReflTransGen (G7_MS.dirIn (S₁ ∪ S₂)) w 6 →
                w ∈ S₂ ∧ Relation.ReflTransGen (G7_MS.dirIn S₂) w 6 := by
              intro w hw; induction hw using Relation.ReflTransGen.head_induction_on with
              | refl => exact ⟨h6S2, Relation.ReflTransGen.refl⟩
              | @head a b hab _ ih =>
                have haS2 : a ∈ S₂ := by
                  rcases Finset.mem_union.mp hab.1 with haS1 | haS2
                  · exact absurd hab.2.2 (hnoCross b ih.1 a haS1)
                  · exact haS2
                exact ⟨haS2, Relation.ReflTransGen.head ⟨haS2, ih.1, hab.2.2⟩ ih.2⟩
            obtain ⟨hvS2, hp'⟩ := hstay v hp
            exact ⟨6, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self 6, h6S2⟩, hvS2, hp'⟩
        rw [hopenEq, hancEq]; exact Or.inr (Or.inr ⟨rfl, hU6⟩)
      · have hE : openIdx G7_MS X (S₁ ∪ S₂) S₂ = ∅ := by
          apply Finset.subset_empty.mp; intro v hv
          have hvU : v ∈ X ∩ (S₁ ∪ S₂) := hsubU (hsub hv)
          rw [h6U, Finset.mem_singleton] at hvU
          exact absurd (hvU ▸ (Finset.mem_inter.mp (hsub hv)).2) h6S2
        exact Or.inl hE
  | @r3 A Mid L X hAM hAL hML _ _ _ _ _ _ ih1 ih2 ih3 =>
    set P := A ∪ Mid ∪ L
    have h0NotXP : (0 : Fin 7) ∉ X ∩ P := by
      intro h0; have ⟨h0X, h0P⟩ := Finset.mem_inter.mp h0
      rcases Finset.mem_union.mp h0P with h0AM | h0L
      · have := zero_notMem_of_Inv7 ih1; rw [openIdx7_inter_self] at this
        exact this (mem_openIdx7_of_mem h0X h0AM)
      · have := zero_notMem_of_Inv7 ih2; rw [openIdx7_inter_self] at this
        exact this (mem_openIdx7_of_mem h0X (Finset.mem_union_right _ h0L))
    have h1NotXP : (1 : Fin 7) ∉ X ∩ P := by
      intro h1; have ⟨h1X, h1P⟩ := Finset.mem_inter.mp h1
      rcases Finset.mem_union.mp h1P with h1AM | h1L
      · have := one_notMem_of_Inv7 ih1; rw [openIdx7_inter_self] at this
        exact this (mem_openIdx7_of_mem h1X h1AM)
      · have := one_notMem_of_Inv7 ih2; rw [openIdx7_inter_self] at this
        exact this (mem_openIdx7_of_mem h1X (Finset.mem_union_right _ h1L))
    by_cases hE : X ∩ P = ∅
    · exact Or.inl hE
    · by_cases h6XP : (6 : Fin 7) ∈ X ∩ P
      · have ⟨h6X, h6P⟩ := Finset.mem_inter.mp h6XP
        have hsym : ∀ (S₁ S₂ : Finset (Fin 7)), S₁ ∪ S₂ = P → S₁ ∩ S₂ = Mid → (6 : Fin 7) ∈ S₁ →
            Inv7 (openIdx G7_MS X P S₁) S₁ →
            Inv7 (openIdx G7_MS X P S₂) S₂ →
            Inv7 (openIdx G7_MS X P Mid) Mid → Inv7 X P := by
          intro S₁ S₂ hU hInter h6S1 ihS1 ihS2 ihMid
          have h6o1 : (6 : Fin 7) ∈ openIdx G7_MS X P S₁ := mem_openIdx7_of_mem h6X h6S1
          simp only [Inv7, openIdx7_inter_self] at ihS1 ihS2 ihMid
          have ⟨hopen1_eq, hS1_anc⟩ :
              openIdx G7_MS X P S₁ = {6} ∧ G7_MS.ancIn S₁ {6} ∈ ALLOWED_E := by
            rcases ihS1 with h | ⟨_, _, h6', _, _⟩ | h3
            · rw [h] at h6o1; simp at h6o1
            · exact absurd h6o1 h6'
            · exact h3
          have h0NotS1 : (0 : Fin 7) ∉ S₁ := ancIn_G7_of_not0_of_clause3 hS1_anc
          -- Prove `0 ∉ S₂`!
          have h0NotS2 : (0 : Fin 7) ∉ S₂ := by
            intro h0S2
            obtain ⟨b, hbQ, hb234⟩ := allowedE_has_234 hS1_anc
            have hbS1 : b ∈ S₁ := G7_MS.ancIn_subset S₁ {6} hbQ
            have hbB4 : b ∈ B4 := by rcases hb234 with rfl | rfl | rfl <;> decide
            have hbne6 : b ≠ 6 := by rcases hb234 with rfl | rfl | rfl <;> decide
            by_cases hbS2 : b ∈ S₂
            · by_cases h6S2 : (6 : Fin 7) ∈ S₂
              · have h6o2 : (6 : Fin 7) ∈ openIdx G7_MS X P S₂ := mem_openIdx7_of_mem h6X h6S2
                rcases ihS2 with h | ⟨_, _, h6', _, _⟩ | ⟨_, hS2a⟩
                · rw [h] at h6o2; simp at h6o2
                · exact absurd h6o2 h6'
                · exact ancIn_G7_of_not0_of_clause3 hS2a h0S2
              · have hbMid : b ∈ Mid := hInter ▸ Finset.mem_inter.mpr ⟨hbS1, hbS2⟩
                have h6NotMid : (6 : Fin 7) ∉ Mid := fun h => h6S2 (Finset.mem_inter.mp (hInter.symm ▸ h)).2
                have hboM : b ∈ openIdx G7_MS X P Mid :=
                  mem_openIdx7_of_dir hbMid h6P h6NotMid (g7_dir_B4_6 hbB4)
                rcases ihMid with h | ⟨_, _, _, h0aM, _⟩ | ⟨h3, _⟩
                · rw [h] at hboM; simp at hboM
                · exact h0NotS1 (Finset.mem_inter.mp (hInter.symm ▸ G7_MS.ancIn_subset _ _ h0aM)).1
                · rw [h3, Finset.mem_singleton] at hboM; exact absurd hboM hbne6
            · have hbP : b ∈ P := hU ▸ Finset.mem_union_left _ hbS1
              have h0o2 : (0 : Fin 7) ∈ openIdx G7_MS X P S₂ :=
                mem_openIdx7_of_dir h0S2 hbP hbS2 (g7_dir_0_234 hb234)
              rcases ihS2 with h | ⟨h0', _, _, _, _⟩ | ⟨h3, _⟩
              · rw [h] at h0o2; simp at h0o2
              · exact h0' h0o2
              · rw [h3, Finset.mem_singleton] at h0o2; exact absurd h0o2 (by decide)
          have h0NotP : (0 : Fin 7) ∉ P := by
            rw [← hU, Finset.mem_union]; push Not; exact ⟨h0NotS1, h0NotS2⟩
          -- Prove `5 ∈ P → 1 ∉ P`!
          have h15_P : (5 : Fin 7) ∈ P → (1 : Fin 7) ∉ P := by
            intro h5P h1P
            have h1NotS : ∀ (S' : Finset (Fin 7)), Inv7 (openIdx G7_MS X P S') S' →
                (1 : Fin 7) ∈ S' → (5 : Fin 7) ∉ S' → False := by
              intro S' ihS' h1S' h5NotS'
              have h1o : (1 : Fin 7) ∈ openIdx G7_MS X P S' :=
                mem_openIdx7_of_dir h1S' h5P h5NotS' (by decide)
              have := one_notMem_of_Inv7 ihS'; rw [openIdx7_inter_self] at this; exact this h1o
            have h15NotS : ∀ (S' : Finset (Fin 7)), S' ⊆ P →
                Inv7 (openIdx G7_MS X P S') S' → (6 : Fin 7) ∈ S' → (1 : Fin 7) ∈ S' → (5 : Fin 7) ∈ S' → False := by
              intro S' _ ihS' h6S' h1S' h5S'
              have h6o : (6 : Fin 7) ∈ openIdx G7_MS X P S' := mem_openIdx7_of_mem h6X h6S'
              simp only [Inv7, openIdx7_inter_self] at ihS'
              rcases ihS' with h | ⟨_, _, h6', _, _⟩ | ⟨_, hS'a⟩
              · rw [h] at h6o; simp at h6o
              · exact absurd h6o h6'
              · have h1anc : (1 : Fin 7) ∈ G7_MS.ancIn S' {6} := by
                  rw [G7_MS.mem_ancIn_iff]
                  exact ⟨6, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self 6, h6S'⟩, h1S',
                    Relation.ReflTransGen.head ⟨h1S', h5S', by decide⟩
                      (Relation.ReflTransGen.single ⟨h5S', h6S', by decide⟩)⟩
                exact allowedE_not_1 hS'a h1anc
            rw [← hU, Finset.mem_union] at h1P
            rcases h1P with h1S1 | h1S2
            · by_cases h5S1 : (5 : Fin 7) ∈ S₁
              · exact h15NotS S₁ (by rw [← hU]; exact Finset.subset_union_left)
                  (by simp only [Inv7, openIdx7_inter_self]; exact ihS1) h6S1 h1S1 h5S1
              · exact h1NotS S₁ (by simp only [Inv7, openIdx7_inter_self]; exact ihS1) h1S1 h5S1
            · by_cases h5S2 : (5 : Fin 7) ∈ S₂
              · by_cases h6S2 : (6 : Fin 7) ∈ S₂
                · exact h15NotS S₂ (by rw [← hU]; exact Finset.subset_union_right)
                    (by simp only [Inv7, openIdx7_inter_self]; exact ihS2) h6S2 h1S2 h5S2
                · have h5o2 : (5 : Fin 7) ∈ openIdx G7_MS X P S₂ :=
                    mem_openIdx7_of_dir h5S2 h6P h6S2 (by decide)
                  rcases ihS2 with h | ⟨_, _, _, h0a2, _⟩ | ⟨h3, _⟩
                  · rw [h] at h5o2; simp at h5o2
                  · exact h0NotS2 (G7_MS.ancIn_subset _ _ h0a2)
                  · rw [h3, Finset.mem_singleton] at h5o2; exact absurd h5o2 (by decide)
              · exact h1NotS S₂ (by simp only [Inv7, openIdx7_inter_self]; exact ihS2) h1S2 h5S2
          -- Now split on `6 ∈ S₂` vs `6 ∉ S₂`!
          by_cases h6S2 : (6 : Fin 7) ∈ S₂
          · have h6Mid : (6 : Fin 7) ∈ Mid := hInter ▸ Finset.mem_inter.mpr ⟨h6S1, h6S2⟩
            have h6o2 : (6 : Fin 7) ∈ openIdx G7_MS X P S₂ := mem_openIdx7_of_mem h6X h6S2
            have h6oM : (6 : Fin 7) ∈ openIdx G7_MS X P Mid := mem_openIdx7_of_mem h6X h6Mid
            have ⟨hopen2_eq, hS2_anc⟩ : openIdx G7_MS X P S₂ = {6} ∧ G7_MS.ancIn S₂ {6} ∈ ALLOWED_E := by
              rcases ihS2 with h | ⟨_, _, h6', _, _⟩ | h3
              · rw [h] at h6o2; simp at h6o2
              · exact absurd h6o2 h6'
              · exact h3
            have ⟨_, hMid_anc⟩ : openIdx G7_MS X P Mid = {6} ∧ G7_MS.ancIn Mid {6} ∈ ALLOWED_E := by
              rcases ihMid with h | ⟨_, _, h6', _, _⟩ | h3
              · rw [h] at h6oM; simp at h6oM
              · exact absurd h6oM h6'
              · exact h3
            have hXP_eq : X ∩ P = {6} := by
              apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr h6XP)
              intro v hv; have ⟨hvX, hvP⟩ := Finset.mem_inter.mp hv
              rw [← hU, Finset.mem_union] at hvP
              rcases hvP with hv1 | hv2
              · have := mem_openIdx7_of_mem (P := P) hvX hv1; rwa [hopen1_eq] at this
              · have := mem_openIdx7_of_mem (P := P) hvX hv2; rwa [hopen2_eq] at this
            have h15_S1 : (5 : Fin 7) ∈ S₁ → (1 : Fin 7) ∉ S₁ := fun h5 h1 =>
              h15_P (hU ▸ Finset.mem_union_left _ h5) (hU ▸ Finset.mem_union_left _ h1)
            have h15_S2 : (5 : Fin 7) ∈ S₂ → (1 : Fin 7) ∉ S₂ := fun h5 h1 =>
              h15_P (hU ▸ Finset.mem_union_right _ h5) (hU ▸ Finset.mem_union_right _ h1)
            have h15_M : (5 : Fin 7) ∈ Mid → (1 : Fin 7) ∉ Mid := fun h5 h1 =>
              h15_S1 (hInter ▸ h5 |> Finset.mem_inter.mp |>.1) (hInter ▸ h1 |> Finset.mem_inter.mp |>.1)
            have h0NotM : (0 : Fin 7) ∉ Mid := fun h => h0NotS1 (hInter ▸ h |> Finset.mem_inter.mp |>.1)
            rw [ancIn_G7_6_of_not0_not1 h6S1 h0NotS1 h15_S1] at hS1_anc
            rw [ancIn_G7_6_of_not0_not1 h6S2 h0NotS2 h15_S2] at hS2_anc
            rw [ancIn_G7_6_of_not0_not1 h6Mid h0NotM h15_M] at hMid_anc
            have hP_anc_eq : G7_MS.ancIn P {6} = ((S₁ ∩ B4) ∪ {6}) ∪ ((S₂ ∩ B4) ∪ {6}) := by
              rw [ancIn_G7_6_of_not0_not1 h6P h0NotP h15_P, ← hU]
              ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton]
              constructor
              · rintro (⟨h1 | h2, hB⟩ | rfl)
                · exact Or.inl (Or.inl ⟨h1, hB⟩)
                · exact Or.inr (Or.inl ⟨h2, hB⟩)
                · exact Or.inl (Or.inr rfl)
              · rintro ((⟨h1, hB⟩ | rfl) | (⟨h2, hB⟩ | rfl))
                · exact Or.inl ⟨Or.inl h1, hB⟩
                · exact Or.inr rfl
                · exact Or.inl ⟨Or.inr h2, hB⟩
                · exact Or.inr rfl
            have hInter_eq : ((S₁ ∩ B4) ∪ {6}) ∩ ((S₂ ∩ B4) ∪ {6}) = (Mid ∩ B4) ∪ {6} := by
              rw [← hInter]; ext v; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
              constructor
              · rintro ⟨⟨h1, hB⟩ | h1, ⟨h2, _⟩ | h2⟩
                · exact Or.inl ⟨⟨h1, h2⟩, hB⟩
                · exact Or.inr h2
                · exact Or.inr h1
                · exact Or.inr h1
              · rintro (⟨⟨h1, h2⟩, hB⟩ | h6)
                · exact ⟨Or.inl ⟨h1, hB⟩, Or.inl ⟨h2, hB⟩⟩
                · exact ⟨Or.inr h6, Or.inr h6⟩
            exact Or.inr (Or.inr ⟨hXP_eq, by
              rw [hP_anc_eq]; exact allowedE_r3_closed hS1_anc hS2_anc (by rwa [hInter_eq])⟩)
          · -- `6 ∉ S₂`: then `S₂ ∩ B4 = ∅` (else `b → 6` puts `b ∈ openIdx S₂` → `0 ∈ S₂`, contradiction!)
            have hS2_noB : ∀ b ∈ S₂, b ∉ B4 := fun b hbS2 hbB => by
              have hbo : b ∈ openIdx G7_MS X P S₂ := mem_openIdx7_of_dir hbS2 h6P h6S2 (g7_dir_B4_6 hbB)
              have hne6 : b ≠ 6 := fun h => (by decide : (6 : Fin 7) ∉ B4) (h ▸ hbB)
              rcases ihS2 with h | ⟨_, _, _, h0a2, _⟩ | ⟨h3, _⟩
              · rw [h] at hbo; simp at hbo
              · exact h0NotS2 (G7_MS.ancIn_subset _ _ h0a2)
              · rw [h3, Finset.mem_singleton] at hbo; exact absurd hbo hne6
            have hXP_eq : X ∩ P = {6} := by
              apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr h6XP)
              intro v hv; have ⟨hvX, hvP⟩ := Finset.mem_inter.mp hv
              rw [← hU, Finset.mem_union] at hvP
              rcases hvP with hv1 | hv2
              · have := mem_openIdx7_of_mem (P := P) hvX hv1; rwa [hopen1_eq] at this
              · exfalso
                have hvB : v ∈ B4 := mem_B4_of_ne_016 (fun h => h0NotXP (h ▸ hv))
                  (fun h => h1NotXP (h ▸ hv)) (fun h => h6S2 (h ▸ hv2))
                exact hS2_noB v hv2 hvB
            have hPB_eq : P ∩ B4 = S₁ ∩ B4 := by
              rw [← hU, Finset.union_inter_distrib_right]
              ext v; simp only [Finset.mem_union, Finset.mem_inter]
              constructor
              · rintro (h1 | ⟨hv2, hvB⟩); exact h1; exact absurd hvB (hS2_noB v hv2)
              · exact Or.inl
            have h15_S1 : (5 : Fin 7) ∈ S₁ → (1 : Fin 7) ∉ S₁ := fun h5 h1 =>
              h15_P (hU ▸ Finset.mem_union_left _ h5) (hU ▸ Finset.mem_union_left _ h1)
            rw [ancIn_G7_6_of_not0_not1 h6S1 h0NotS1 h15_S1] at hS1_anc
            refine Or.inr (Or.inr ⟨hXP_eq, ?_⟩)
            rw [ancIn_G7_6_of_not0_not1 h6P h0NotP h15_P, hPB_eq]
            exact hS1_anc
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
          ext v; simp only [P, Finset.mem_union]
          exact ⟨fun h => by rcases h with (h | h) | (h | h); exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inl (Or.inr h); exact Or.inr h,
            fun h => by rcases h with (h | h) | h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr (Or.inr h)⟩
        rcases Finset.mem_union.mp h6P with h6AM | h6L
        · exact hsym (A ∪ Mid) (Mid ∪ L) hU1 hInter1 h6AM ih1 ih2 ih3
        · exact hsym (Mid ∪ L) (A ∪ Mid) (by rw [Finset.union_comm, hU1])
            (by rw [Finset.inter_comm, hInter1]) (Finset.mem_union_right _ h6L) ih2 ih1 ih3
      · -- `6 ∉ X ∩ P`, `X ∩ P ≠ ∅`: Clause 2!
        obtain ⟨v, hvXP⟩ := Finset.nonempty_iff_ne_empty.mpr hE
        have hget : ∀ w ∈ X ∩ P, (0 : Fin 7) ∈ P ∧ (w = 5 → (1 : Fin 7) ∈ P) := by
          intro w hwXP; have ⟨hwX, hwP⟩ := Finset.mem_inter.mp hwXP
          have hwne6 : w ≠ 6 := fun h => h6XP (h ▸ hwXP)
          rcases Finset.mem_union.mp hwP with hwAM | hwL
          · have hwo : w ∈ openIdx G7_MS X P (A ∪ Mid) := mem_openIdx7_of_mem hwX hwAM
            simp only [Inv7, openIdx7_inter_self] at ih1
            rcases ih1 with h | ⟨_, _, _, h0a, h5a⟩ | ⟨h3, _⟩
            · rw [h] at hwo; simp at hwo
            · exact ⟨Finset.mem_union_left _ (G7_MS.ancIn_subset _ _ h0a),
                fun hw5 => Finset.mem_union_left _ (G7_MS.ancIn_subset _ _ (h5a (hw5 ▸ hwo)))⟩
            · rw [h3, Finset.mem_singleton] at hwo; exact absurd hwo hwne6
          · have hwo : w ∈ openIdx G7_MS X P (Mid ∪ L) :=
              mem_openIdx7_of_mem hwX (Finset.mem_union_right _ hwL)
            simp only [Inv7, openIdx7_inter_self] at ih2
            rcases ih2 with h | ⟨_, _, _, h0a, h5a⟩ | ⟨h3, _⟩
            · rw [h] at hwo; simp at hwo
            · have hML_sub : Mid ∪ L ⊆ P := fun u hu => by
                rcases Finset.mem_union.mp hu with hM | hL
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ hM)
                · exact Finset.mem_union_right _ hL
              exact ⟨hML_sub (G7_MS.ancIn_subset _ _ h0a),
                fun hw5 => hML_sub (G7_MS.ancIn_subset _ _ (h5a (hw5 ▸ hwo)))⟩
            · rw [h3, Finset.mem_singleton] at hwo; exact absurd hwo hwne6
        have hvB : v ∈ B4 := mem_B4_of_ne_016 (fun h => h0NotXP (h ▸ hvXP))
          (fun h => h1NotXP (h ▸ hvXP)) (fun h => h6XP (h ▸ hvXP))
        have h0a' : (0 : Fin 7) ∈ G7_MS.ancIn P (X ∩ P) :=
          ancIn_G7_mem0_of_B4 (Finset.mem_inter.mp hvXP).1 (Finset.mem_inter.mp hvXP).2 hvB
            (hget v hvXP).1 (hget v hvXP).2
        refine Or.inr (Or.inl ⟨h0NotXP, h1NotXP, h6XP, h0a', fun h5XP => ?_⟩)
        exact ancIn_G7_mem1_of_5 (Finset.mem_inter.mp h5XP).1 (Finset.mem_inter.mp h5XP).2
          ((hget 5 h5XP).2 rfl)
  | @hg ι _ _ S X 𝒥 hP _ hr ih =>
    set P := Finset.univ.biUnion S
    have h0NotXP : (0 : Fin 7) ∉ X ∩ P := by
      intro h0; have ⟨h0X, h0P⟩ := Finset.mem_inter.mp h0
      obtain ⟨i₀, _, h0Si⟩ := Finset.mem_biUnion.mp h0P
      obtain ⟨J, hJ, hi₀J⟩ := exists_mem_of_flip_all7 hr i₀
      have := zero_notMem_of_Inv7 (ih J hJ); rw [openIdx7_inter_self] at this
      exact this (mem_openIdx7_of_mem h0X (Finset.mem_biUnion.mpr ⟨i₀, hi₀J, h0Si⟩))
    have h1NotXP : (1 : Fin 7) ∉ X ∩ P := by
      intro h1; have ⟨h1X, h1P⟩ := Finset.mem_inter.mp h1
      obtain ⟨i₁, _, h1Si⟩ := Finset.mem_biUnion.mp h1P
      obtain ⟨J, hJ, hi₁J⟩ := exists_mem_of_flip_all7 hr i₁
      have := one_notMem_of_Inv7 (ih J hJ); rw [openIdx7_inter_self] at this
      exact this (mem_openIdx7_of_mem h1X (Finset.mem_biUnion.mpr ⟨i₁, hi₁J, h1Si⟩))
    by_cases hE : X ∩ P = ∅
    · exact Or.inl hE
    · by_cases h6XP : (6 : Fin 7) ∈ X ∩ P
      · have ⟨h6X, h6P⟩ := Finset.mem_inter.mp h6XP
        obtain ⟨i₆, _, h6Si⟩ := Finset.mem_biUnion.mp h6P
        let B234 : Finset (Fin 7) := {2, 3, 4}
        let Bidx : Finset ι := Finset.univ.filter (fun i : ι => (S i ∩ B234).Nonempty)
        -- Step 1: Rule out `0 ∈ P` via the 2-branch `FlipStep` invariant!
        have h0NotP : (0 : Fin 7) ∉ P := by
          intro h0P
          obtain ⟨i₀, _, h0Si⟩ := Finset.mem_biUnion.mp h0P
          have hJ6_prop : ∀ J ∈ 𝒥, i₆ ∈ J → i₀ ∉ J ∧ (J ∩ Bidx).Nonempty := by
            intro J hJ hi6J
            have h6o : (6 : Fin 7) ∈ openIdx G7_MS X P (J.biUnion S) :=
              mem_openIdx7_of_mem h6X (Finset.mem_biUnion.mpr ⟨i₆, hi6J, h6Si⟩)
            have ihJ := ih J hJ; simp only [Inv7, openIdx7_inter_self] at ihJ
            rcases ihJ with h | ⟨_, _, h6', _, _⟩ | ⟨_, hJa⟩
            · rw [h] at h6o; simp at h6o
            · exact absurd h6o h6'
            · refine ⟨fun hi0J => ancIn_G7_of_not0_of_clause3 hJa
                (Finset.mem_biUnion.mpr ⟨i₀, hi0J, h0Si⟩), ?_⟩
              obtain ⟨b, hbQ, hb234⟩ := allowedE_has_234 hJa
              have hbJ : b ∈ J.biUnion S := G7_MS.ancIn_subset _ _ hbQ
              obtain ⟨i, hiJ, hbi⟩ := Finset.mem_biUnion.mp hbJ
              have hbB234 : b ∈ B234 := by rcases hb234 with rfl | rfl | rfl <;> decide
              exact ⟨i, Finset.mem_inter.mpr ⟨hiJ, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, b, Finset.mem_inter.mpr ⟨hbi, hbB234⟩⟩⟩⟩
          have hJ0_prop : ∀ J ∈ 𝒥, i₀ ∈ J → i₆ ∉ J ∧ Bidx ⊆ J := by
            intro J hJ hi0J
            refine ⟨fun hi6J => (hJ6_prop J hJ hi6J).1 hi0J, fun i hiB => ?_⟩
            by_contra hiNotJ
            obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hiB).2
            have hbSi : b ∈ S i := (Finset.mem_inter.mp hb).1
            have hb234 : b = 2 ∨ b = 3 ∨ b = 4 := by
              have := (Finset.mem_inter.mp hb).2; fin_cases b <;> simp_all [B234]
            have hbNotJ : b ∉ J.biUnion S := by
              intro hbJ; obtain ⟨j, hjJ, hbj⟩ := Finset.mem_biUnion.mp hbJ
              exact Finset.disjoint_left.mp (hP.disj j i (fun h => hiNotJ (h ▸ hjJ))) hbj hbSi
            have h0inJ : (0 : Fin 7) ∈ J.biUnion S := Finset.mem_biUnion.mpr ⟨i₀, hi0J, h0Si⟩
            have hbP : b ∈ P := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hbSi⟩
            have := zero_notMem_of_Inv7 (ih J hJ); rw [openIdx7_inter_self] at this
            exact this (mem_openIdx7_of_dir h0inJ hbP hbNotJ (g7_dir_0_234 hb234))
          have hJneither : ∀ J ∈ 𝒥, i₀ ∉ J → i₆ ∉ J → Disjoint J Bidx := by
            intro J hJ hi0 hi6
            refine Finset.disjoint_left.mpr fun i hiJ hiB => ?_
            obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hiB).2
            have hbSi : b ∈ S i := (Finset.mem_inter.mp hb).1
            have hbB4 : b ∈ B4 := by have := (Finset.mem_inter.mp hb).2; fin_cases b <;> simp_all [B234, B4]
            have h6notJ : (6 : Fin 7) ∉ J.biUnion S := fun h6J => by
              obtain ⟨j, hjJ, h6j⟩ := Finset.mem_biUnion.mp h6J
              exact Finset.disjoint_left.mp (hP.disj j i₆ (fun h => hi6 (h ▸ hjJ))) h6j h6Si
            have hbo : b ∈ openIdx G7_MS X P (J.biUnion S) :=
              mem_openIdx7_of_dir (Finset.mem_biUnion.mpr ⟨i, hiJ, hbSi⟩) h6P h6notJ (g7_dir_B4_6 hbB4)
            have h0notJ : (0 : Fin 7) ∉ J.biUnion S := fun h0J => by
              obtain ⟨j, hjJ, h0j⟩ := Finset.mem_biUnion.mp h0J
              exact Finset.disjoint_left.mp (hP.disj j i₀ (fun h => hi0 (h ▸ hjJ))) h0j h0Si
            have hbne6 : b ≠ 6 := fun h => (by decide : (6 : Fin 7) ∉ B4) (h ▸ hbB4)
            have ihJ := ih J hJ; simp only [Inv7, openIdx7_inter_self] at ihJ
            rcases ihJ with h | ⟨_, _, _, h0aJ, _⟩ | ⟨h3, _⟩
            · rw [h] at hbo; simp at hbo
            · exact h0notJ (G7_MS.ancIn_subset _ _ h0aJ)
            · rw [h3, Finset.mem_singleton] at hbo; exact absurd hbo hbne6
          let InvHG : (ι → Bool) → Prop := fun f =>
            (f i₀ = false ∧ (f i₆ = true → ∃ i ∈ Bidx, f i = true)) ∨
            (f i₀ = true ∧ f i₆ = false ∧ ∀ i ∈ Bidx, f i = true)
          have hpres : ∀ f, Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) f → InvHG f := by
            intro f hf; induction hf with
            | refl => exact Or.inl ⟨rfl, fun h => absurd h Bool.false_ne_true⟩
            | @tail f f' _ hstep ihf =>
              rcases hstep with ⟨J, bval, hJ, hconst, hf'⟩
              by_cases hi0 : i₀ ∈ J
              · obtain ⟨hi6, hBsub⟩ := hJ0_prop J hJ hi0
                rcases ihf with ⟨hf0, hf6⟩ | ⟨hf0, hf6, hBall⟩
                · have hbf : bval = false := (hconst i₀ hi0).symm.trans hf0
                  have hBallF : ∀ i ∈ Bidx, f i = false := fun i hiB => (hconst i (hBsub hiB)).trans hbf
                  have hf6F : f i₆ = false := by
                    cases h : f i₆
                    · rfl
                    · obtain ⟨i, hiB, hfi⟩ := hf6 h
                      rw [hBallF i hiB] at hfi; exact absurd hfi Bool.false_ne_true
                  refine Or.inr ⟨?_, ?_, ?_⟩
                  · rw [hf']; simp [flipOn, hi0, hf0]
                  · rw [hf']; simp [flipOn, hi6, hf6F]
                  · intro i hiB; rw [hf']; simp [flipOn, hBsub hiB, hBallF i hiB]
                · refine Or.inl ⟨?_, fun h => ?_⟩
                  · rw [hf']; simp [flipOn, hi0, hf0]
                  · rw [hf'] at h; simp [flipOn, hi6, hf6] at h
              · by_cases hi6 : i₆ ∈ J
                · obtain ⟨_, ⟨ib, hib⟩⟩ := hJ6_prop J hJ hi6
                  have hibJ : ib ∈ J := (Finset.mem_inter.mp hib).1
                  have hibB : ib ∈ Bidx := (Finset.mem_inter.mp hib).2
                  rcases ihf with ⟨hf0, _⟩ | ⟨_, hf6, hBallT⟩
                  · refine Or.inl ⟨by rw [hf']; simp [flipOn, hi0, hf0], fun h => ?_⟩
                    have hf6F : f i₆ = false := by
                      rw [hf'] at h; simp only [flipOn, hi6, ↓reduceIte, Bool.not_eq_true'] at h; exact h
                    have hbf : bval = false := (hconst i₆ hi6).symm.trans hf6F
                    have hfibF : f ib = false := (hconst ib hibJ).trans hbf
                    exact ⟨ib, hibB, by rw [hf']; simp [flipOn, hibJ, hfibF]⟩
                  · have hbf : bval = false := (hconst i₆ hi6).symm.trans hf6
                    have := (hconst ib hibJ).trans hbf
                    rw [hBallT ib hibB] at this; exact absurd this.symm Bool.false_ne_true
                · have hd := hJneither J hJ hi0 hi6
                  have hsame0 : f' i₀ = f i₀ := by rw [hf']; simp [flipOn, hi0]
                  have hsame6 : f' i₆ = f i₆ := by rw [hf']; simp [flipOn, hi6]
                  have hsameB : ∀ i ∈ Bidx, f' i = f i := fun i hiB => by
                    rw [hf']; simp [flipOn, Finset.disjoint_right.mp hd hiB]
                  rcases ihf with ⟨hf0, hf6⟩ | ⟨hf0, hf6, hBall⟩
                  · exact Or.inl ⟨hsame0.trans hf0, fun h => by
                      obtain ⟨i, hiB, hfi⟩ := hf6 (hsame6.symm.trans h)
                      exact ⟨i, hiB, (hsameB i hiB).trans hfi⟩⟩
                  · exact Or.inr ⟨hsame0.trans hf0, hsame6.trans hf6, fun i hiB => (hsameB i hiB).trans (hBall i hiB)⟩
          rcases hpres (fun _ => true) hr with ⟨h, _⟩ | ⟨_, h, _⟩ <;> exact Bool.false_ne_true h.symm
        -- Step 2: Prove `5 ∈ P → 1 ∉ P`!
        have h15_P : (5 : Fin 7) ∈ P → (1 : Fin 7) ∉ P := by
          intro h5P h1P
          obtain ⟨i₅, _, h5Si⟩ := Finset.mem_biUnion.mp h5P
          obtain ⟨i₁, _, h1Si⟩ := Finset.mem_biUnion.mp h1P
          obtain ⟨J, hJ, hi1J⟩ := exists_mem_of_flip_all7 hr i₁
          by_cases hi5J : i₅ ∈ J
          · have h5J : (5 : Fin 7) ∈ J.biUnion S := Finset.mem_biUnion.mpr ⟨i₅, hi5J, h5Si⟩
            have h1J : (1 : Fin 7) ∈ J.biUnion S := Finset.mem_biUnion.mpr ⟨i₁, hi1J, h1Si⟩
            by_cases hi6J : i₆ ∈ J
            · have h6J : (6 : Fin 7) ∈ J.biUnion S := Finset.mem_biUnion.mpr ⟨i₆, hi6J, h6Si⟩
              have h6o : (6 : Fin 7) ∈ openIdx G7_MS X P (J.biUnion S) := mem_openIdx7_of_mem h6X h6J
              have ihJ := ih J hJ; simp only [Inv7, openIdx7_inter_self] at ihJ
              rcases ihJ with h | ⟨_, _, h6', _, _⟩ | ⟨_, hJa⟩
              · rw [h] at h6o; simp at h6o
              · exact absurd h6o h6'
              · have h1anc : (1 : Fin 7) ∈ G7_MS.ancIn (J.biUnion S) {6} := by
                  rw [G7_MS.mem_ancIn_iff]
                  exact ⟨6, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self 6, h6J⟩, h1J,
                    Relation.ReflTransGen.head ⟨h1J, h5J, by decide⟩
                      (Relation.ReflTransGen.single ⟨h5J, h6J, by decide⟩)⟩
                exact allowedE_not_1 hJa h1anc
            · have h6notJ : (6 : Fin 7) ∉ J.biUnion S := fun h6J => by
                obtain ⟨j, hjJ, h6j⟩ := Finset.mem_biUnion.mp h6J
                exact Finset.disjoint_left.mp (hP.disj j i₆ (fun h => hi6J (h ▸ hjJ))) h6j h6Si
              have h5o : (5 : Fin 7) ∈ openIdx G7_MS X P (J.biUnion S) :=
                mem_openIdx7_of_dir h5J h6P h6notJ (by decide)
              have ihJ := ih J hJ; simp only [Inv7, openIdx7_inter_self] at ihJ
              rcases ihJ with h | ⟨_, _, _, h0aJ, _⟩ | ⟨h3, _⟩
              · rw [h] at h5o; simp at h5o
              · exact h0NotP (Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J)
                  (G7_MS.ancIn_subset _ _ h0aJ))
              · rw [h3, Finset.mem_singleton] at h5o; exact absurd h5o (by decide)
          · have h5notJ : (5 : Fin 7) ∉ J.biUnion S := fun h5J => by
              obtain ⟨j, hjJ, h5j⟩ := Finset.mem_biUnion.mp h5J
              exact Finset.disjoint_left.mp (hP.disj j i₅ (fun h => hi5J (h ▸ hjJ))) h5j h5Si
            have h1o : (1 : Fin 7) ∈ openIdx G7_MS X P (J.biUnion S) :=
              mem_openIdx7_of_dir (Finset.mem_biUnion.mpr ⟨i₁, hi1J, h1Si⟩) h5P h5notJ (by decide)
            have := one_notMem_of_Inv7 (ih J hJ); rw [openIdx7_inter_self] at this; exact this h1o
        -- Step 3: Classify every `J ∈ 𝒥` (`i₆ ∉ J` vs `i₆ ∈ J`)!
        have hJ_cls : ∀ J ∈ 𝒥,
            (i₆ ∉ J → Disjoint (J.biUnion S) B4 ∧ Disjoint X (J.biUnion S)) ∧
            (i₆ ∈ J → openIdx G7_MS X P (J.biUnion S) = {6} ∧
              ((J.biUnion S) ∩ B4) ∪ {6} ∈ ALLOWED_E) := by
          intro J hJ
          have ihJ := ih J hJ; simp only [Inv7, openIdx7_inter_self] at ihJ
          have h0notJ : (0 : Fin 7) ∉ J.biUnion S := fun h =>
            h0NotP (Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J) h)
          constructor
          · intro hi6
            have h6notJ : (6 : Fin 7) ∉ J.biUnion S := fun h6J => by
              obtain ⟨j, hjJ, h6j⟩ := Finset.mem_biUnion.mp h6J
              exact Finset.disjoint_left.mp (hP.disj j i₆ (fun h => hi6 (h ▸ hjJ))) h6j h6Si
            have hopenE : openIdx G7_MS X P (J.biUnion S) = ∅ := by
              rcases ihJ with hE | ⟨_, _, _, h0aJ, _⟩ | ⟨h3, _⟩
              · exact hE
              · exact absurd (G7_MS.ancIn_subset _ _ h0aJ) h0notJ
              · exfalso
                have h6in : (6 : Fin 7) ∈ openIdx G7_MS X P (J.biUnion S) := by rw [h3]; simp
                exact h6notJ (openIdx7_sub_S h6in)
            refine ⟨Finset.disjoint_left.mpr fun b hbJ hbB => ?_,
              Finset.disjoint_left.mpr fun v hvX hvJ => ?_⟩
            · have := mem_openIdx7_of_dir (X := X) hbJ h6P h6notJ (g7_dir_B4_6 hbB)
              rw [hopenE] at this; simp at this
            · have := mem_openIdx7_of_mem (P := P) hvX hvJ
              rw [hopenE] at this; simp at this
          · intro hi6
            have h6J : (6 : Fin 7) ∈ J.biUnion S := Finset.mem_biUnion.mpr ⟨i₆, hi6, h6Si⟩
            have h6o : (6 : Fin 7) ∈ openIdx G7_MS X P (J.biUnion S) := mem_openIdx7_of_mem h6X h6J
            rcases ihJ with hE | ⟨_, _, h6', _, _⟩ | ⟨h3, hJa⟩
            · rw [hE] at h6o; simp at h6o
            · exact absurd h6o h6'
            · have h15_J : (5 : Fin 7) ∈ J.biUnion S → (1 : Fin 7) ∉ J.biUnion S := fun h5 h1 =>
                h15_P (Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J) h5)
                  (Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J) h1)
              rw [ancIn_G7_6_of_not0_not1 h6J h0notJ h15_J] at hJa
              exact ⟨h3, hJa⟩
        -- Step 4: `X ∩ P = {6}` and `((P ∩ B4) ∪ {6}) ∈ ALLOWED_E` via 2 linear invariants!
        have hXP_eq : X ∩ P = {6} := by
          apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr h6XP)
          intro v hv; have ⟨hvX, hvP⟩ := Finset.mem_inter.mp hv
          obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvP
          obtain ⟨J, hJ, hiJ⟩ := exists_mem_of_flip_all7 hr i
          have hvJ : v ∈ J.biUnion S := Finset.mem_biUnion.mpr ⟨i, hiJ, hvi⟩
          by_cases hi6 : i₆ ∈ J
          · have := mem_openIdx7_of_mem (P := P) hvX hvJ
            rw [(hJ_cls J hJ).2 hi6 |>.1] at this; exact this
          · exact absurd hvJ (Finset.disjoint_left.mp ((hJ_cls J hJ).1 hi6).2 hvX)
        -- Linear invariant 1: `w(3) + w(4) - w(5) = 0`!
        let vwt1 : Fin 7 → ℤ := fun v => if v = 3 ∨ v = 4 then 1 else if v = 5 then -1 else 0
        have hsum_biUnion : ∀ (wt : Fin 7 → ℤ) (T : Finset ι),
            (∑ i ∈ T, ∑ v ∈ S i, wt v) = ∑ v ∈ T.biUnion S, wt v := by
          intro wt T
          exact (Finset.sum_biUnion (fun a _ b _ hne => hP.disj a b hne)).symm
        have hwt1_P : ∑ v ∈ P, vwt1 v = 0 := by
          rw [← hsum_biUnion vwt1 Finset.univ]
          refine flipStep_zweight_zero (fun i => ∑ v ∈ S i, vwt1 v) (fun J hJ => ?_) hr
          rw [hsum_biUnion vwt1 J]
          by_cases hi6 : i₆ ∈ J
          · have hJB := (hJ_cls J hJ).2 hi6 |>.2
            have hsum_eq : ∑ v ∈ J.biUnion S, vwt1 v = ∑ v ∈ ((J.biUnion S) ∩ B4) ∪ {6}, vwt1 v := by
              rw [← Finset.sum_subset (Finset.inter_subset_left (s₁ := J.biUnion S) (s₂ := B4))
                (fun v hvJ hvNot => vwt1_zero_of_not_B4 (fun h => hvNot (Finset.mem_inter.mpr ⟨hvJ, h⟩)))]
              rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr (by intro h; exact (by decide : (6 : Fin 7) ∉ B4) (Finset.mem_inter.mp h).2))]
              simp [vwt1]
            rw [hsum_eq]
            simp only [ALLOWED_E, Finset.mem_insert, Finset.mem_singleton] at hJB
            rcases hJB with h | h | h | h <;> rw [h] <;> decide
          · have hd := (hJ_cls J hJ).1 hi6 |>.1
            apply Finset.sum_eq_zero; intro v hv
            exact vwt1_zero_of_not_B4 (Finset.disjoint_left.mp hd hv)
        have hPB_nonempty : (P ∩ B4).Nonempty := by
          obtain ⟨J, hJ, hi6⟩ := exists_mem_of_flip_all7 hr i₆
          obtain ⟨b, hbQ, hb234⟩ := allowedE_has_234 ((hJ_cls J hJ).2 hi6 |>.2)
          have hbB4 : b ∈ B4 := by rcases hb234 with rfl | rfl | rfl <;> decide
          have hbne6 : b ≠ 6 := by rcases hb234 with rfl | rfl | rfl <;> decide
          have hbJB : b ∈ (J.biUnion S) ∩ B4 := (Finset.mem_union.mp hbQ).resolve_right (Finset.notMem_singleton.mpr hbne6)
          exact ⟨b, Finset.mem_inter.mpr ⟨Finset.biUnion_subset_biUnion_of_subset_left S
            (Finset.subset_univ J) (Finset.mem_inter.mp hbJB).1, hbB4⟩⟩
        -- Express `∑ v ∈ P, vwt1 v = ∑ v ∈ P ∩ B4, vwt1 v`!
        have hwt1_PB : ∑ v ∈ P ∩ B4, vwt1 v = 0 := by
          rw [Finset.sum_subset Finset.inter_subset_left (fun v hvP hvNot =>
            vwt1_zero_of_not_B4 (fun h => hvNot (Finset.mem_inter.mpr ⟨hvP, h⟩)))]
          exact hwt1_P
        -- Check the 5 nonempty subsets of `B4` with `∑ vwt1 = 0`: `{2}, {3,5}, {4,5}, {2,3,5}, {2,4,5}`!
        have hPB_5 : P ∩ B4 ∈ ({({2} : Finset (Fin 7)), {3, 5}, {4, 5}, {2, 3, 5}, {2, 4, 5}} : Finset (Finset (Fin 7))) :=
          B4_sub_of_wt1_zero Finset.inter_subset_right hPB_nonempty hwt1_PB
        -- Eliminate `{2, 4, 5}` using linear invariant 2 (`w'(2) + w'(4) - w'(6) = 0` when `3 ∉ P`)!
        have hnot245 : P ∩ B4 ≠ {2, 4, 5} := by
          intro h245
          have h3NotP : (3 : Fin 7) ∉ P := fun h3P => by
            have : (3 : Fin 7) ∈ P ∩ B4 := Finset.mem_inter.mpr ⟨h3P, by decide⟩
            rw [h245] at this; exact absurd this (by decide)
          let vwt2 : Fin 7 → ℤ := fun v => if v = 2 ∨ v = 4 then 1 else if v = 6 then -1 else 0
          have hwt2_P : ∑ v ∈ P, vwt2 v = 0 := by
            rw [← hsum_biUnion vwt2 Finset.univ]
            refine flipStep_zweight_zero (fun i => ∑ v ∈ S i, vwt2 v) (fun J hJ => ?_) hr
            rw [hsum_biUnion vwt2 J]
            by_cases hi6 : i₆ ∈ J
            · have hJB := (hJ_cls J hJ).2 hi6 |>.2
              have h3NotJ : (3 : Fin 7) ∉ ((J.biUnion S) ∩ B4) ∪ {6} := fun h => by
                rcases Finset.mem_union.mp h with h1 | h2
                · exact h3NotP (Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J)
                    (Finset.mem_inter.mp h1).1)
                · exact absurd h2 (by decide)
              have hsum_eq : ∑ v ∈ J.biUnion S, vwt2 v = ∑ v ∈ ((J.biUnion S) ∩ B4) ∪ {6}, vwt2 v := by
                have hsub' : ((J.biUnion S) ∩ B4) ∪ {6} ⊆ J.biUnion S :=
                  Finset.union_subset Finset.inter_subset_left
                    (Finset.singleton_subset_iff.mpr (Finset.mem_biUnion.mpr ⟨i₆, hi6, h6Si⟩))
                exact (Finset.sum_subset hsub' (fun v hvJ hvNot =>
                  vwt2_zero_of_not_B4_ne6
                    (fun h => hvNot (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvJ, h⟩)))
                    (fun h => hvNot (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))))).symm
              rw [hsum_eq]
              simp only [ALLOWED_E, Finset.mem_insert, Finset.mem_singleton] at hJB
              rcases hJB with h | h | h | h
              · rw [h]; decide
              · exfalso; rw [h] at h3NotJ; exact h3NotJ (by decide)
              · rw [h]; decide
              · exfalso; rw [h] at h3NotJ; exact h3NotJ (by decide)
            · have hd := (hJ_cls J hJ).1 hi6 |>.1
              have h6notJ : (6 : Fin 7) ∉ J.biUnion S := fun h6J => by
                obtain ⟨j, hjJ, h6j⟩ := Finset.mem_biUnion.mp h6J
                exact Finset.disjoint_left.mp (hP.disj j i₆ (fun h => hi6 (h ▸ hjJ))) h6j h6Si
              apply Finset.sum_eq_zero; intro v hv
              exact vwt2_zero_of_not_B4_ne6 (Finset.disjoint_left.mp hd hv) (fun h => h6notJ (h ▸ hv))
          have hsum_P2 : ∑ v ∈ P, vwt2 v = ∑ v ∈ (P ∩ B4) ∪ {6}, vwt2 v := by
            have hsub' : (P ∩ B4) ∪ {6} ⊆ P :=
              Finset.union_subset Finset.inter_subset_left (Finset.singleton_subset_iff.mpr h6P)
            exact (Finset.sum_subset hsub' (fun v hvP hvNot =>
              vwt2_zero_of_not_B4_ne6
                (fun h => hvNot (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvP, h⟩)))
                (fun h => hvNot (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))))).symm
          rw [hsum_P2, h245] at hwt2_P
          exact absurd hwt2_P (by decide)
        refine Or.inr (Or.inr ⟨hXP_eq, ?_⟩)
        rw [ancIn_G7_6_of_not0_not1 h6P h0NotP h15_P]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hPB_5
        rcases hPB_5 with h | h | h | h | h
        · rw [h]; decide
        · rw [h]; decide
        · rw [h]; decide
        · rw [h]; decide
        · exact absurd h hnot245
      · -- `6 ∉ X ∩ P`, `X ∩ P ≠ ∅`: Clause 2!
        obtain ⟨v, hvXP⟩ := Finset.nonempty_iff_ne_empty.mpr hE
        have hget : ∀ w ∈ X ∩ P, (0 : Fin 7) ∈ P ∧ (w = 5 → (1 : Fin 7) ∈ P) := by
          intro w hwXP; have ⟨hwX, hwP⟩ := Finset.mem_inter.mp hwXP
          have hwne6 : w ≠ 6 := fun h => h6XP (h ▸ hwXP)
          obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp hwP
          obtain ⟨J, hJ, hiJ⟩ := exists_mem_of_flip_all7 hr i
          have hwo : w ∈ openIdx G7_MS X P (J.biUnion S) :=
            mem_openIdx7_of_mem hwX (Finset.mem_biUnion.mpr ⟨i, hiJ, hwi⟩)
          have ihJ := ih J hJ; simp only [Inv7, openIdx7_inter_self] at ihJ
          rcases ihJ with h | ⟨_, _, _, h0a, h5a⟩ | ⟨h3, _⟩
          · rw [h] at hwo; simp at hwo
          · exact ⟨Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J)
              (G7_MS.ancIn_subset _ _ h0a),
              fun hw5 => Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J)
                (G7_MS.ancIn_subset _ _ (h5a (hw5 ▸ hwo)))⟩
          · rw [h3, Finset.mem_singleton] at hwo; exact absurd hwo hwne6
        have hvB : v ∈ B4 := mem_B4_of_ne_016 (fun h => h0NotXP (h ▸ hvXP))
          (fun h => h1NotXP (h ▸ hvXP)) (fun h => h6XP (h ▸ hvXP))
        have h0a' : (0 : Fin 7) ∈ G7_MS.ancIn P (X ∩ P) :=
          ancIn_G7_mem0_of_B4 (Finset.mem_inter.mp hvXP).1 (Finset.mem_inter.mp hvXP).2 hvB
            (hget v hvXP).1 (hget v hvXP).2
        refine Or.inr (Or.inl ⟨h0NotXP, h1NotXP, h6XP, h0a', fun h5XP => ?_⟩)
        exact ancIn_G7_mem1_of_5 (Finset.mem_inter.mp h5XP).1 (Finset.mem_inter.mp h5XP).2
          ((hget 5 h5XP).2 rfl)
  | @factorSwapProj K _ _ X_T P_T F_A F_W I_A I_W F I J ℱ hX hFp hFAF hFAFW hFF hFFW
      _ _ _ _ hIp hIAI hIAIW hII hIIW hIAPK hIPS hIWFW hdFA hdFi hdFW _ _ hpath ihK ihX =>
    refine inv7_of_swap_core J ℱ hX hFp hFAF hFAFW hFF hFFW hIp hIAI hIAIW hII hIIW
      hIAPK hIPS hIWFW hdFA hdFi hdFW ihK ihX
      (rtg_mono (fun _ _ h => swapStep_to_fullSwapStep h) hpath) ?_
    intro _ _ hSF_F4
    -- Project `SwapStep J ℱ` onto `Fin 4` (`0 ↦ 2, 1 ↦ 3, 2 ↦ 4, 3 ↦ 5`) → `F4_no_unsplitPath`!
    let node4 : Fin 4 → Fin 7 := ![2, 3, 4, 5]
    let proj4 : (K → Bool) → (Fin 4 → Bool) := fun s idx =>
      if h : ∃ i : K, node4 idx ∈ F i then s (Classical.choose h) else false
    let J4 : Finset (Fin 4) := Finset.univ.filter (fun idx : Fin 4 => proj4 (fun i => decide (i ∈ J)) idx = true)
    have hproj_step : ∀ st₁ st₂, SwapStep J ℱ st₁ st₂ →
        SwapStep J4 F_MS (proj4 st₁.1, st₁.2) (proj4 st₂.1, st₂.2) := by
      intro st₁ st₂ ⟨S, hS, hSJ, hmatch, hw2, hs2⟩
      let S4 : Finset (Fin 4) := Finset.univ.filter (fun idx : Fin 4 => node4 idx ∈ S.biUnion F)
      have hS4_mem : S4 ∈ F_MS := by
        have hSF := hSF_F4 S hS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hSF
        simp only [F_MS, Finset.mem_insert, Finset.mem_singleton]
        rcases hSF with h | h | h | h
        · left; ext idx; fin_cases idx <;> simp [S4, node4, h]
        · right; left; ext idx; fin_cases idx <;> simp [S4, node4, h]
        · right; right; left; ext idx; fin_cases idx <;> simp [S4, node4, h]
        · right; right; right; ext idx; fin_cases idx <;> simp [S4, node4, h]
      have hS4_J4 : S4 ⊆ J4 ∨ Disjoint S4 J4 := by
        rcases hSJ with hsub | hdisj
        · left; intro idx hidx
          have hmem : node4 idx ∈ S.biUnion F := (Finset.mem_filter.mp hidx).2
          rcases Finset.mem_biUnion.mp hmem with ⟨i, hiS, hni⟩
          have hex : ∃ j : K, node4 idx ∈ F j := ⟨i, hni⟩
          have hch : Classical.choose hex = i := by
            by_contra hne; exact Finset.disjoint_left.mp (hFF _ i hne) (Classical.choose_spec hex) hni
          simp only [J4, Finset.mem_filter, Finset.mem_univ, true_and, proj4, hex, ↓reduceDIte, hch]
          simp [hsub hiS]
        · right; refine Finset.disjoint_left.mpr fun idx hidx hidxJ => ?_
          have hmem : node4 idx ∈ S.biUnion F := (Finset.mem_filter.mp hidx).2
          rcases Finset.mem_biUnion.mp hmem with ⟨i, hiS, hni⟩
          have hex : ∃ j : K, node4 idx ∈ F j := ⟨i, hni⟩
          have hch : Classical.choose hex = i := by
            by_contra hne; exact Finset.disjoint_left.mp (hFF _ i hne) (Classical.choose_spec hex) hni
          simp only [J4, Finset.mem_filter, Finset.mem_univ, true_and, proj4, hex, ↓reduceDIte, hch,
            decide_eq_true_eq] at hidxJ
          exact Finset.disjoint_left.mp hdisj hiS hidxJ
      refine ⟨S4, hS4_mem, hS4_J4, ?_, hw2, ?_⟩
      · intro idx hidx
        have hmem : node4 idx ∈ S.biUnion F := (Finset.mem_filter.mp hidx).2
        rcases Finset.mem_biUnion.mp hmem with ⟨i, hiS, hni⟩
        have hex : ∃ j : K, node4 idx ∈ F j := ⟨i, hni⟩
        have hch : Classical.choose hex = i := by
          by_contra hne; exact Finset.disjoint_left.mp (hFF _ i hne) (Classical.choose_spec hex) hni
        simp only [proj4, hex, ↓reduceDIte, hch]; exact hmatch i hiS
      · funext idx
        by_cases hidx : idx ∈ S4
        · have hmem : node4 idx ∈ S.biUnion F := (Finset.mem_filter.mp hidx).2
          rcases Finset.mem_biUnion.mp hmem with ⟨i, hiS, hni⟩
          have hex : ∃ j : K, node4 idx ∈ F j := ⟨i, hni⟩
          have hch : Classical.choose hex = i := by
            by_contra hne; exact Finset.disjoint_left.mp (hFF _ i hne) (Classical.choose_spec hex) hni
          simp only [proj4, hex, ↓reduceDIte, hch, hs2, hiS, hidx]
        · simp only [hidx, ↓reduceIte, proj4]
          split_ifs with hex
          · have hnotS : Classical.choose hex ∉ S := fun hiS =>
              hidx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Finset.mem_biUnion.mpr ⟨_, hiS, Classical.choose_spec hex⟩⟩)
            rw [hs2]; simp [hnotS]
          · rfl
    have hinit : proj4 (fun i => decide (i ∈ J)) = fun idx => decide (idx ∈ J4) := by
      funext idx; simp [J4]
    have hpath4 : Relation.ReflTransGen (SwapStep J4 F_MS)
        (fun idx => decide (idx ∈ J4), false) (fun idx => decide (idx ∈ J4), true) := by
      rw [← hinit]
      have hgen : ∀ st, Relation.ReflTransGen (SwapStep J ℱ) (fun i => decide (i ∈ J), false) st →
          Relation.ReflTransGen (SwapStep J4 F_MS) (proj4 (fun i => decide (i ∈ J)), false) (proj4 st.1, st.2) := by
        intro st hp; induction hp with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hs ih => exact Relation.ReflTransGen.tail ih (hproj_step _ _ hs)
      exact hgen _ hpath
    exact F4_no_unsplitPath J4 hpath4
  | @splitFactorSwapProj K _ _ X_T P_T F_A F_W I_AL I_AR I_W F I J ℱ hX hFp hFAF hFAFW hFF hFFW
      _ _ _ _ hLR hIp hIAI hIAIW hII hIIW hIAPK hIPS hIWFW hdFA hdFiL hdFiR hdFW _ _ hpath ihK ihX =>
    have hdFi : ∀ i, (F i ∪ paSet G7_MS (F i)) ∩ (P_T \ X_T) ⊆ (I_AL ∪ I_AR) ∪ I i := fun i => by
      by_cases hi : i ∈ J
      · exact (hdFiL i hi).trans (Finset.union_subset_union Finset.subset_union_left le_rfl)
      · exact (hdFiR i hi).trans (Finset.union_subset_union Finset.subset_union_right le_rfl)
    refine inv7_of_swap_core J ℱ hX hFp hFAF hFAFW hFF hFFW hIp hIAI hIAIW hII hIIW
      hIAPK hIPS hIWFW hdFA hdFi hdFW ihK ihX hpath ?_
    intro h0IA _ hSF_F4
    -- Project `FullSwapStep ℱ` onto `Fin 4` with default `c0 = decide (0 ∈ I_AL)`!
    -- Since `0 → 2, 3, 4`, every branch containing `2, 3, 4` MUST have `decide (i ∈ J) = c0`!
    let c0 : Bool := decide ((0 : Fin 7) ∈ I_AL)
    let node4 : Fin 4 → Fin 7 := ![2, 3, 4, 5]
    let proj4 : (K → Bool) → (Fin 4 → Bool) := fun s idx =>
      if h : ∃ i : K, node4 idx ∈ F i then s (Classical.choose h) else c0
    have h0M : (0 : Fin 7) ∈ P_T \ X_T := by
      rw [← hIp]; exact Finset.mem_union_left _ (Finset.mem_union_left _ h0IA)
    have h234_eq_c0 : ∀ idx : Fin 4, idx = 0 ∨ idx = 1 ∨ idx = 2 →
        proj4 (fun i => decide (i ∈ J)) idx = c0 := by
      intro idx hidx
      simp only [proj4]
      split_ifs with hex
      · set i := Classical.choose hex
        have hni : node4 idx ∈ F i := Classical.choose_spec hex
        have hdir : G7_MS.dir 0 (node4 idx) := by
          rcases hidx with rfl | rfl | rfl <;> decide
        have h0dep : (0 : Fin 7) ∈ (F i ∪ paSet G7_MS (F i)) ∩ (P_T \ X_T) :=
          Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
            simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨node4 idx, hni, hdir⟩), h0M⟩
        have h0NotIi : (0 : Fin 7) ∉ I i := Finset.disjoint_left.mp (hIAI i) h0IA
        by_cases hiJ : i ∈ J
        · have h0L : (0 : Fin 7) ∈ I_AL := (Finset.mem_union.mp (hdFiL i hiJ h0dep)).resolve_right h0NotIi
          simp [hiJ, c0, h0L]
        · have h0R : (0 : Fin 7) ∈ I_AR := (Finset.mem_union.mp (hdFiR i hiJ h0dep)).resolve_right h0NotIi
          have h0NotL : (0 : Fin 7) ∉ I_AL := Finset.disjoint_right.mp hLR h0R
          simp [hiJ, c0, h0NotL]
      · rfl
    have hproj_step : ∀ st₁ st₂, FullSwapStep ℱ st₁ st₂ →
        FullSwapStep F_MS (proj4 st₁.1, st₁.2) (proj4 st₂.1, st₂.2) := by
      intro st₁ st₂ ⟨S, hS, hmatch, hw2, hs2⟩
      let S4 : Finset (Fin 4) := Finset.univ.filter (fun idx : Fin 4 => node4 idx ∈ S.biUnion F)
      have hS4_mem : S4 ∈ F_MS := by
        have hSF := hSF_F4 S hS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hSF
        simp only [F_MS, Finset.mem_insert, Finset.mem_singleton]
        rcases hSF with h | h | h | h
        · left; ext idx; fin_cases idx <;> simp [S4, node4, h]
        · right; left; ext idx; fin_cases idx <;> simp [S4, node4, h]
        · right; right; left; ext idx; fin_cases idx <;> simp [S4, node4, h]
        · right; right; right; ext idx; fin_cases idx <;> simp [S4, node4, h]
      refine ⟨S4, hS4_mem, ?_, hw2, ?_⟩
      · intro idx hidx
        have hmem : node4 idx ∈ S.biUnion F := (Finset.mem_filter.mp hidx).2
        rcases Finset.mem_biUnion.mp hmem with ⟨i, hiS, hni⟩
        have hex : ∃ j : K, node4 idx ∈ F j := ⟨i, hni⟩
        have hch : Classical.choose hex = i := by
          by_contra hne; exact Finset.disjoint_left.mp (hFF _ i hne) (Classical.choose_spec hex) hni
        simp only [proj4, hex, ↓reduceDIte, hch]; exact hmatch i hiS
      · funext idx
        by_cases hidx : idx ∈ S4
        · have hmem : node4 idx ∈ S.biUnion F := (Finset.mem_filter.mp hidx).2
          rcases Finset.mem_biUnion.mp hmem with ⟨i, hiS, hni⟩
          have hex : ∃ j : K, node4 idx ∈ F j := ⟨i, hni⟩
          have hch : Classical.choose hex = i := by
            by_contra hne; exact Finset.disjoint_left.mp (hFF _ i hne) (Classical.choose_spec hex) hni
          simp only [proj4, hex, ↓reduceDIte, hch, hs2, hiS, hidx]
        · simp only [hidx, ↓reduceIte, proj4]
          split_ifs with hex
          · have hnotS : Classical.choose hex ∉ S := fun hiS =>
              hidx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Finset.mem_biUnion.mpr ⟨_, hiS, Classical.choose_spec hex⟩⟩)
            rw [hs2]; simp [hnotS]
          · rfl
    have hpath4 : Relation.ReflTransGen (FullSwapStep F_MS)
        (proj4 (fun i => decide (i ∈ J)), false) (proj4 (fun i => decide (i ∈ J)), true) := by
      have hgen : ∀ st, Relation.ReflTransGen (FullSwapStep ℱ) (fun i => decide (i ∈ J), false) st →
          Relation.ReflTransGen (FullSwapStep F_MS) (proj4 (fun i => decide (i ∈ J)), false) (proj4 st.1, st.2) := by
        intro st hp; induction hp with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hs ih => exact Relation.ReflTransGen.tail ih (hproj_step _ _ hs)
      exact hgen _ hpath
    exact F4_no_fullPath_of_same012 (proj4 (fun i => decide (i ∈ J)))
      ((h234_eq_c0 0 (Or.inl rfl)).trans (h234_eq_c0 1 (Or.inr (Or.inl rfl))).symm)
      ((h234_eq_c0 0 (Or.inl rfl)).trans (h234_eq_c0 2 (Or.inr (Or.inr rfl))).symm)
      hpath4

/-- **`G7_MS` (`n = 7`, 5 premises) is NOT `TCUnified`-derivable from `S7_MS`!** -/
theorem g7_ms_target_not_TCUnifiedDerivable :
    ¬ TCUnifiedDerivable G7_MS S7_MS {6} Finset.univ := by
  intro h
  have hinv := TCUnifiedDerivable_preserves_Inv7 h
  simp only [Inv7, Finset.inter_univ] at hinv
  rcases hinv with h1 | ⟨_, _, h6, _, _⟩ | ⟨_, hanc⟩
  · exact absurd h1 (by decide)
  · exact h6 (by decide)
  · exact absurd hanc (by decide)

theorem g7_ms_target_not_TCUnifiedIdentifies :
    ¬ TCUnifiedIdentifies G7_MS S7_MS {6} ∅ := by
  intro h
  have hU : Finset.univ \ (∅ : Finset (Fin 7)) = Finset.univ := by decide
  unfold TCUnifiedIdentifies at h
  rw [hU] at h
  exact g7_ms_target_not_TCUnifiedDerivable h

/-- **Definitive Disproof of Completeness of `TCUnified := TC + ADMG FactorSwapProj + ADMG SplitFactorSwapProj`:**
At `n = 7` (`G7_MS`, 5 premises `S7_MS`), `P(E)` is all-models identifiable (`PGIdentifiable`, via
`TCMultiSplit` + 5-step hybrid `MultiSplitSwapStep`), yet `TCUnified` CANNOT derive it! -/
theorem tcUnified_incomplete_general :
    ∃ (G : SemiMarkovianGraph (Fin 7) Empty)
      (𝒟 : Finset (Finset (Fin 7) × Finset (Fin 7)))
      (X Y : Finset (Fin 7)),
      PGIdentifiable G 𝒟 X Y ∧ ¬ TCUnifiedIdentifies G 𝒟 X Y :=
  ⟨G7_MS, S7_MS, {6}, ∅, g7_ms_target_PGIdentifiable, g7_ms_target_not_TCUnifiedIdentifies⟩

/-- **Strict Level-5 Hierarchy Separation (`TCUnified ⊊ TCMultiSplit`):**
`TCMultiSplit := TC + ADMG MultiSplitFactorSwapProj` is strictly stronger than
`TCUnified := TC + ADMG FactorSwapProj + ADMG SplitFactorSwapProj`! -/
theorem tcMultiSplit_strictly_stronger_than_tcUnified :
    (∀ {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
      (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V),
      TCUnifiedIdentifies G 𝒟 X Y → TCMultiSplitIdentifies G 𝒟 X Y) ∧
    (∃ (G : SemiMarkovianGraph (Fin 7) Empty)
      (𝒟 : Finset (Finset (Fin 7) × Finset (Fin 7)))
      (X Y : Finset (Fin 7)),
      TCMultiSplitIdentifies G 𝒟 X Y ∧ ¬ TCUnifiedIdentifies G 𝒟 X Y) :=
  ⟨fun _ _ _ _ h => TCUnifiedIdentifies.toTCMultiSplit h,
   ⟨G7_MS, S7_MS, {6}, ∅, g7_ms_target_TCMultiSplitIdentifies,
    g7_ms_target_not_TCUnifiedIdentifies⟩⟩

end Separation7Node

end TCMultiSplitSwap
end Causality
