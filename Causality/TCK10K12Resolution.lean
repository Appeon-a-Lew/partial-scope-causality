import Causality.TCK10Frontier
import Causality.TCGroupGaugeObstruction

/-!
# Structural Resolution Theorems for `k = 10, {2, 7, 10}` & `k = 12, {3, 7, 12}` and Universal `SplitBox` Completeness (`TCK10K12Resolution`)

This module establishes four unconditional Lean-verified structural theorems on the missing-singleton
diamond frontier (`F10_2710` on `diamondGraph 10`, `F12_3712` on `diamondGraph 12`) and on general
`k`-branch diamonds:

## Part 1: Exact `DynBlockOpSwap`-plus-`Q₂` Remainder Identities
1. **`diamond10_2710_dynQ2_remainder`**: For EVERY finite signed tensor twin `(p₁, p₂, B₁, B₂, W₁, W₂)`
   on `F10_2710` (`k = 10, {2, 7, 10}`) and EVERY 2-wire subset `B : Finset (Fin 10)` (`B.card = 2`),
   there exists a 5-wire mask `C` disjoint from `B` such that:
   - `signedT p₁ B₁ W₁ = evalDynBlockOpState p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ ⟨false, true, (· ∈ C), []⟩` (3 steps),
   - `signedT p₂ B₂ W₂ = evalDynBlockOpState p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ ⟨false, true, (· ∈ C), [(B, .proj2)]⟩` (6 steps).
   Hence `T₁ - T₂` equals the single block-projector defect `⟨K₁, W₂, mask = C, [(B, I - Q₂(B))]⟩`.
2. **`diamond12_3712_dynQ2_remainder`**: The exact twin theorem for `F12_3712` (`k = 12, {3, 7, 12}`)
   and EVERY 3-wire subset `B : Finset (Fin 12)` (`B.card = 3`), via a 5-step `T₁` path and 6-step `T₂`
   path meeting at a 4-wire mask `C` disjoint from `B` and differing ONLY by `[(B, .proj2)]`.

## Part 2: Unconditional Closure Corollaries on `k = 10, {2, 7, 10}` & `k = 12, {3, 7, 12}`
3. **`diamond10_2710_eq_of_block_subspace`** & **`diamond12_3712_eq_of_block_subspace`**:
   `signedT p₁ B₁ W₁ = signedT p₂ B₂ W₂` whenever there exists a pair `B` (`|B| = 2`, for `k = 10`)
   or triple `B` (`|B| = 3`, for `k = 12`) such that for every `a` with `p₁ a ≠ 0`, `blockMatS B₁ B a`
   lies in `span_c { blockMatS B₂ B c }`.
4. **`diamond10_2710_eq_of_passive_pair`** & **`diamond12_3712_eq_of_passive_triple`**:
   Unconditional proof that NO `PG_m` / `SplitBox` obstruction with `≥ 2` passive wires (`m ≤ 8`
   active wires on `k = 10`) or `≥ 3` passive wires (`m ≤ 9` active wires on `k = 12`) can ever refute
   `F10_2710` or `F12_3712`!
5. **`diamond10_2710_eq_of_invertible_gauge`** & **`diamond12_3712_eq_of_invertible_gauge`**:
   Unconditional proof that NO invertible linear or group gauge (`B₂ i = B₁ i * M i` with `M i`
   invertible, in ANY finite dimension `d`, abelian or non-abelian!) can ever refute `F10_2710` or
   `F12_3712`!

## Part 3: Universal `SplitBox` Completeness Theorem for ALL Diamonds
6. **`SplitBoxTwin`** & **`not_PGIdentifiable_diamond_iff_splitBox`**:
   For EVERY `k ≥ 1` and EVERY hypergraph `ℱ` (`∅ ∉ ℱ`), `diamondPremises k ℱ` fails `PGIdentifiable`
   on `diamondGraph k` **IF AND ONLY IF** there exists a disjoint-support `SplitBox` signed twin where
   `B₂(a)` on `supp(p₁)` and `B₁(b)` on `supp(p₂)` are fresh orthogonal standard basis vectors.
-/

open scoped BigOperators Classical Matrix

namespace Causality
namespace TCK10K12Resolution

open CausalModel GeneralizedQ PartialScope TCSwapProj TCFactorSwapProj TCMultiSplitSwap TCCyclicLRProj TCFourierObstruction TCWalshMultiChar
open TCGroupGaugeObstruction TCDiamondFrontier TCK10Frontier TCTNGenInv TCTNGenInvL8 TCTNGenInvL9

set_option linter.unusedSectionVars false

/-! ### Part 1: General `DynBlockOpSwap`-plus-`Q₂` Defect Lemma & `F10_2710` / `F12_3712` Remainders -/

section DynQ2Engine

variable {k : ℕ}
variable {I_A : Type} [Fintype I_A] [DecidableEq I_A]
variable {I : Fin k → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

private lemma evalDynBlockOpState_reflTransGen {ℱ : Finset (Finset (Fin k))}
    (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : Fin k, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset (Fin k), Matrix (∀ i : S, I i) I_A ℝ)
    (W₁ W₂ : (∀ i : Fin k, I i) → ℝ)
    (hG₁ : ∀ S, Matrix.of (blockMatS B₁ S) * G₁ S * Matrix.of (blockMatS B₁ S) =
      Matrix.of (blockMatS B₁ S))
    (hG₂ : ∀ S, Matrix.of (blockMatS B₂ S) * G₂ S * Matrix.of (blockMatS B₂ S) =
      Matrix.of (blockMatS B₂ S))
    (hK : ∀ b, signedK p₁ B₁ b = signedK p₂ B₂ b)
    (hX : ∀ S ∈ ℱ, ∀ a bR, signedXS B₁ W₁ S a bR = signedXS B₂ W₂ S a bR)
    {st₁ st₂ : DynBlockOpState (Fin k)}
    (hpath : Relation.ReflTransGen (DynBlockOpSwapStep ℱ) st₁ st₂) :
    evalDynBlockOpState p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ st₁ =
    evalDynBlockOpState p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ st₂ := by
  induction hpath with
  | refl => rfl
  | tail _ hstep ih =>
    exact ih.trans (evalDynBlockOpState_step p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ hG₁ hG₂ hK hX hstep)

private lemma signedT_eq_evalDyn_init1
    (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : Fin k, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset (Fin k), Matrix (∀ i : S, I i) I_A ℝ)
    (W₁ W₂ : (∀ i : Fin k, I i) → ℝ) :
    signedT p₁ B₁ W₁ =
    evalDynBlockOpState p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ ⟨false, false, fun _ => false, []⟩ := by
  unfold signedT evalDynBlockOpState applyDynOps
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _; ring

private lemma signedT_eq_evalDyn_init2
    (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : Fin k, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset (Fin k), Matrix (∀ i : S, I i) I_A ℝ)
    (W₁ W₂ : (∀ i : Fin k, I i) → ℝ) :
    signedT p₂ B₂ W₂ =
    evalDynBlockOpState p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ ⟨true, true, fun _ => true, []⟩ := by
  unfold signedT evalDynBlockOpState applyDynOps
  simp only [↓reduceIte, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _; ring

/-- Core subspace absorption lemma: if on a block `B` (`mask = false` on `B`), every `a` with
`p₁ a ≠ 0` has `blockMatS B₁ B a ∈ span_c { blockMatS B₂ B c }`, then inserting `(B, .proj2)` does
not change `evalDynBlockOpState`. -/
lemma evalDynBlockOpState_eq_of_proj2_span
    (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : Fin k, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset (Fin k), Matrix (∀ i : S, I i) I_A ℝ)
    (W₁ W₂ : (∀ i : Fin k, I i) → ℝ)
    (B : Finset (Fin k))
    (hG₂ : Matrix.of (blockMatS B₂ B) * G₂ B * Matrix.of (blockMatS B₂ B) =
      Matrix.of (blockMatS B₂ B))
    (mask : Fin k → Bool) (hmask : ∀ i ∈ B, mask i = false)
    (hspan : ∀ a : I_A, p₁ a ≠ 0 →
      ∃ coeff : I_A → ℝ, ∀ y : (∀ i : B, I i),
        blockMatS B₁ B a y = ∑ c : I_A, coeff c * blockMatS B₂ B c y) :
    evalDynBlockOpState p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ ⟨false, true, mask, [(B, .proj2)]⟩ =
    evalDynBlockOpState p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ ⟨false, true, mask, []⟩ := by
  let splitB : (∀ i : Fin k, I i) ≃ (∀ i : B, I i) × (∀ i : (Finset.univ \ B : Finset (Fin k)), I i) :=
    { toFun := fun b => (fun i => b i.val, fun i => b i.val)
      invFun := fun p j =>
        if hj : j ∈ B then p.1 ⟨j, hj⟩
        else p.2 ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
      left_inv := fun b => by funext j; by_cases hj : j ∈ B <;> simp [hj]
      right_inv := fun p => by
        ext i
        · simp [i.2]
        · have hi : i.val ∉ B := (Finset.mem_sdiff.mp i.2).2
          simp [hi] }
  have hprojB : ∀ (c : I_A) (y : ∀ i : B, I i),
      (∑ bS : (∀ i : B, I i), blockMatS B₂ B c bS * dynOpMat B₁ B₂ G₁ G₂ .proj2 B bS y) =
      blockMatS B₂ B c y := by
    intro c y
    have hmul := congrFun (congrFun hG₂ c) y
    simp only [Matrix.mul_apply, Matrix.of_apply] at hmul
    unfold dynOpMat
    calc (∑ bS : (∀ i : B, I i), blockMatS B₂ B c bS *
            ∑ a' : I_A, G₂ B bS a' * blockMatS B₂ B a' y)
        = ∑ a' : I_A, (∑ bS : (∀ i : B, I i), blockMatS B₂ B c bS * G₂ B bS a') *
            blockMatS B₂ B a' y := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro a' _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro bS _; ring
      _ = blockMatS B₂ B c y := hmul
  have hprojB₁ : ∀ (a : I_A), p₁ a ≠ 0 → ∀ (y : ∀ i : B, I i),
      (∑ bS : (∀ i : B, I i), blockMatS B₁ B a bS * dynOpMat B₁ B₂ G₁ G₂ .proj2 B bS y) =
      blockMatS B₁ B a y := by
    intro a ha y
    rcases hspan a ha with ⟨coeff, hcoeff⟩
    calc (∑ bS : (∀ i : B, I i), blockMatS B₁ B a bS * dynOpMat B₁ B₂ G₁ G₂ .proj2 B bS y)
        = ∑ bS : (∀ i : B, I i), (∑ c : I_A, coeff c * blockMatS B₂ B c bS) *
            dynOpMat B₁ B₂ G₁ G₂ .proj2 B bS y := by
          apply Finset.sum_congr rfl; intro bS _; rw [hcoeff bS]
      _ = ∑ c : I_A, coeff c *
            (∑ bS : (∀ i : B, I i), blockMatS B₂ B c bS * dynOpMat B₁ B₂ G₁ G₂ .proj2 B bS y) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro c _
          apply Finset.sum_congr rfl; intro bS _; ring
      _ = ∑ c : I_A, coeff c * blockMatS B₂ B c y := by
          apply Finset.sum_congr rfl; intro c _; rw [hprojB c y]
      _ = blockMatS B₁ B a y := (hcoeff y).symm
  unfold evalDynBlockOpState
  apply Finset.sum_congr rfl; intro a _
  by_cases ha : p₁ a = 0
  · simp [ha]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    congr 1
    rw [← Equiv.sum_comp splitB.symm, ← Equiv.sum_comp splitB.symm,
      Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro bR _
    have hfac : ∀ bS : (∀ i : B, I i),
        (∏ i : Fin k, (if mask i then B₂ i else B₁ i) a (splitB.symm (bS, bR) i)) =
        blockMatS B₁ B a bS *
        (∏ i : (Finset.univ \ B : Finset (Fin k)), (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) := by
      intro bS
      have h1 : (∏ i : Fin k, (if mask i then B₂ i else B₁ i) a (splitB.symm (bS, bR) i)) =
          (∏ i ∈ B, (if mask i then B₂ i else B₁ i) a (splitB.symm (bS, bR) i)) *
          (∏ i ∈ (Finset.univ \ B : Finset (Fin k)), (if mask i then B₂ i else B₁ i) a (splitB.symm (bS, bR) i)) := by
        rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ B)]
      rw [h1]
      congr 1
      · rw [← Finset.prod_coe_sort B]; unfold blockMatS
        apply Finset.prod_congr rfl; intro i _; simp [splitB, i.2, hmask i.val i.2]
      · rw [← Finset.prod_coe_sort (Finset.univ \ B)]
        apply Finset.prod_congr rfl; intro i _
        have hi : i.val ∉ B := (Finset.mem_sdiff.mp i.2).2
        simp [splitB, hi]
    have hpatch : ∀ (y bS : ∀ i : B, I i), patchS B y (splitB.symm (bS, bR)) = splitB.symm (y, bR) := by
      intro y bS; funext j; unfold patchS splitB; by_cases hj : j ∈ B <;> simp [hj]
    have hrest : ∀ (bS : ∀ i : B, I i), (fun i : B => splitB.symm (bS, bR) i.val) = bS := by
      intro bS; funext i; simp [splitB, i.2]
    simp_rw [hfac, applyDynOps, applyOneBlockOp, hrest, hpatch]
    calc (∑ bS : (∀ i : B, I i),
            blockMatS B₁ B a bS *
            (∏ i : (Finset.univ \ B : Finset (Fin k)), (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) *
            ∑ y : (∀ i : B, I i), dynOpMat B₁ B₂ G₁ G₂ .proj2 B bS y * W₂ (splitB.symm (y, bR)))
        = ∑ y : (∀ i : B, I i),
            (∑ bS : (∀ i : B, I i), blockMatS B₁ B a bS * dynOpMat B₁ B₂ G₁ G₂ .proj2 B bS y) *
            (∏ i : (Finset.univ \ B : Finset (Fin k)), (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) *
            W₂ (splitB.symm (y, bR)) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro y _
          apply Finset.sum_congr rfl; intro bS _; ring
      _ = ∑ y : (∀ i : B, I i),
            blockMatS B₁ B a y *
            (∏ i : (Finset.univ \ B : Finset (Fin k)), (if mask i.val then B₂ i.val else B₁ i.val) a (bR i)) *
            W₂ (splitB.symm (y, bR)) := by
          apply Finset.sum_congr rfl; intro y _; rw [hprojB₁ a ha y]

end DynQ2Engine

/-! ### Part 2: Exact `DynBlockOpSwap`-plus-`Q₂` Paths on `F10_2710` (`k = 10`) & `F12_3712` (`k = 12`) -/

section K10K12Paths

private lemma exists_partition_10 (B : Finset (Fin 10)) (hB : B.card = 2) :
    ∃ (A₁ A₂ C₁ C₂ : Finset (Fin 10)),
      A₁.card = 2 ∧ A₂.card = 1 ∧ C₁.card = 2 ∧ C₂.card = 3 ∧
      Disjoint B A₁ ∧ Disjoint B A₂ ∧ Disjoint B C₁ ∧ Disjoint B C₂ ∧
      Disjoint A₁ A₂ ∧ Disjoint A₁ C₁ ∧ Disjoint A₁ C₂ ∧
      Disjoint A₂ C₁ ∧ Disjoint A₂ C₂ ∧ Disjoint C₁ C₂ ∧
      B ∪ A₁ ∪ A₂ ∪ C₁ ∪ C₂ = Finset.univ := by
  have hR0 : (Finset.univ \ B).card = 8 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin, hB]
  obtain ⟨A₁, hA₁_sub, hA₁_card⟩ := Finset.exists_subset_card_eq (s := Finset.univ \ B) (n := 2) (by omega)
  have hR1 : ((Finset.univ \ B) \ A₁).card = 6 := by
    rw [Finset.card_sdiff_of_subset hA₁_sub, hR0, hA₁_card]
  obtain ⟨A₂, hA₂_sub, hA₂_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ \ B) \ A₁) (n := 1) (by omega)
  have hR2 : (((Finset.univ \ B) \ A₁) \ A₂).card = 5 := by
    rw [Finset.card_sdiff_of_subset hA₂_sub, hR1, hA₂_card]
  obtain ⟨C₁, hC₁_sub, hC₁_card⟩ := Finset.exists_subset_card_eq (s := ((Finset.univ \ B) \ A₁) \ A₂) (n := 2) (by omega)
  let C₂ : Finset (Fin 10) := (((Finset.univ \ B) \ A₁) \ A₂) \ C₁
  have hC₂_card : C₂.card = 3 := by
    rw [Finset.card_sdiff_of_subset hC₁_sub, hR2, hC₁_card]
  have hdBA₁ : Disjoint B A₁ := Finset.disjoint_left.mpr (fun x hxB hxA => (Finset.mem_sdiff.mp (hA₁_sub hxA)).2 hxB)
  have hdBA₂ : Disjoint B A₂ := Finset.disjoint_left.mpr (fun x hxB hxA => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hA₂_sub hxA)).1).2 hxB)
  have hdBC₁ : Disjoint B C₁ := Finset.disjoint_left.mpr (fun x hxB hxC => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hC₁_sub hxC)).1).1).2 hxB)
  have hdBC₂ : Disjoint B C₂ := Finset.disjoint_left.mpr (fun x hxB hxC => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxC).1).1).1).2 hxB)
  have hdA₁A₂ : Disjoint A₁ A₂ := Finset.disjoint_left.mpr (fun x hx1 hx2 => (Finset.mem_sdiff.mp (hA₂_sub hx2)).2 hx1)
  have hdA₁C₁ : Disjoint A₁ C₁ := Finset.disjoint_left.mpr (fun x hx1 hxC => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hC₁_sub hxC)).1).2 hx1)
  have hdA₁C₂ : Disjoint A₁ C₂ := Finset.disjoint_left.mpr (fun x hx1 hxC => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxC).1).1).2 hx1)
  have hdA₂C₁ : Disjoint A₂ C₁ := Finset.disjoint_left.mpr (fun x hx2 hxC => (Finset.mem_sdiff.mp (hC₁_sub hxC)).2 hx2)
  have hdA₂C₂ : Disjoint A₂ C₂ := Finset.disjoint_left.mpr (fun x hx2 hxC => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxC).1).2 hx2)
  have hdC₁C₂ : Disjoint C₁ C₂ := Finset.disjoint_left.mpr (fun x hx1 hx2 => (Finset.mem_sdiff.mp hx2).2 hx1)
  have huniv : B ∪ A₁ ∪ A₂ ∪ C₁ ∪ C₂ = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true, C₂, Finset.mem_sdiff]
    by_cases h1 : x ∈ B
    · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
    · by_cases h2 : x ∈ A₁
      · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
      · by_cases h3 : x ∈ A₂
        · exact Or.inl (Or.inl (Or.inr h3))
        · by_cases h4 : x ∈ C₁
          · exact Or.inl (Or.inr h4)
          · exact Or.inr ⟨⟨⟨⟨trivial, h1⟩, h2⟩, h3⟩, h4⟩
  exact ⟨A₁, A₂, C₁, C₂, hA₁_card, hA₂_card, hC₁_card, hC₂_card,
    hdBA₁, hdBA₂, hdBC₁, hdBC₂, hdA₁A₂, hdA₁C₁, hdA₁C₂, hdA₂C₁, hdA₂C₂, hdC₁C₂, huniv⟩

/-- **HEADLINE THEOREM 1A (`diamond10_2710_dynQ2_paths`):**
For EVERY 2-wire subset `B : Finset (Fin 10)` (`B.card = 2`), there exists a disjoint 5-wire subset
`C` such that on `F10_2710`:
- `⟨false, false, ∅, []⟩ ⟶* ⟨false, true, C, []⟩` (3 `DynBlockOpSwapStep`s), AND
- `⟨true, true, univ, []⟩ ⟶* ⟨false, true, C, [(B, .proj2)]⟩` (6 `DynBlockOpSwapStep`s)! -/
theorem diamond10_2710_dynQ2_paths (B : Finset (Fin 10)) (hB : B.card = 2) :
    ∃ C : Finset (Fin 10), C.card = 5 ∧ Disjoint B C ∧
      Relation.ReflTransGen (DynBlockOpSwapStep F10_2710)
        ⟨false, false, fun _ => false, []⟩
        ⟨false, true, fun i => decide (i ∈ C), []⟩ ∧
      Relation.ReflTransGen (DynBlockOpSwapStep F10_2710)
        ⟨true, true, fun _ => true, []⟩
        ⟨false, true, fun i => decide (i ∈ C), [(B, .proj2)]⟩ := by
  obtain ⟨A₁, A₂, C₁, C₂, hA₁, hA₂, hC₁, hC₂,
    hdBA₁, hdBA₂, hdBC₁, hdBC₂, hdA₁A₂, hdA₁C₁, hdA₁C₂, hdA₂C₁, hdA₂C₂, hdC₁C₂, huniv⟩ :=
    exists_partition_10 B hB
  let C : Finset (Fin 10) := C₁ ∪ C₂
  have hC : C.card = 5 := by rw [Finset.card_union_of_disjoint hdC₁C₂, hC₁, hC₂]
  have hdBC : Disjoint B C := Finset.disjoint_union_right.mpr ⟨hdBC₁, hdBC₂⟩
  have hmem : ∀ S : Finset (Fin 10), S.card = 2 ∨ S.card = 7 ∨ S.card = 10 → S ∈ F10_2710 := by
    intro S hS; exact Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩
  have hU : (Finset.univ : Finset (Fin 10)) ∈ F10_2710 := hmem _ (Or.inr (Or.inr (by simp)))
  have hBmem : B ∈ F10_2710 := hmem _ (Or.inl hB)
  have hC₁mem : C₁ ∈ F10_2710 := hmem _ (Or.inl hC₁)
  have hA₁mem : A₁ ∈ F10_2710 := hmem _ (Or.inl hA₁)
  let S7_1 : Finset (Fin 10) := B ∪ A₁ ∪ A₂ ∪ C₁
  have hS7_1_card : S7_1.card = 7 := by
    have hd1 : Disjoint (B ∪ A₁) A₂ := Finset.disjoint_union_left.mpr ⟨hdBA₂, hdA₁A₂⟩
    have hd2 : Disjoint (B ∪ A₁ ∪ A₂) C₁ :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdBC₁, hdA₁C₁⟩, hdA₂C₁⟩
    dsimp only [S7_1]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_union_of_disjoint hdBA₁, hB, hA₁, hA₂, hC₁]
  have hS7_1 : S7_1 ∈ F10_2710 := hmem _ (Or.inr (Or.inl hS7_1_card))
  let S7_2 : Finset (Fin 10) := A₁ ∪ C
  have hdA₁C : Disjoint A₁ C := Finset.disjoint_union_right.mpr ⟨hdA₁C₁, hdA₁C₂⟩
  have hS7_2_card : S7_2.card = 7 := by
    dsimp only [S7_2]; rw [Finset.card_union_of_disjoint hdA₁C, hA₁, hC]
  have hS7_2 : S7_2 ∈ F10_2710 := hmem _ (Or.inr (Or.inl hS7_2_card))
  -- Path 1 (3 steps)
  have h1_1 : DynBlockOpSwapStep F10_2710
      ⟨false, false, fun _ => false, []⟩ ⟨false, true, fun _ => true, []⟩ := by
    have h := DynBlockOpSwapStep.swapSet (ℱ := F10_2710) false false (fun _ => false) []
      Finset.univ hU (fun _ hp => by cases hp) (fun _ _ => rfl)
    simpa using h
  have h1_2 : DynBlockOpSwapStep F10_2710
      ⟨false, true, fun _ => true, []⟩ ⟨false, false, fun i => decide (i ∈ C₂), []⟩ := by
    have h := DynBlockOpSwapStep.swapSet (ℱ := F10_2710) false true (fun _ => true) []
      S7_1 hS7_1 (fun _ hp => by cases hp) (fun _ _ => rfl)
    have hmask : (fun i : Fin 10 => if i ∈ S7_1 then !true else true) = (fun i => decide (i ∈ C₂)) := by
      funext i
      have hmemU : i ∈ S7_1 ∪ C₂ := by
        change i ∈ B ∪ A₁ ∪ A₂ ∪ C₁ ∪ C₂; rw [huniv]; exact Finset.mem_univ i
      have hdSC₂ : Disjoint S7_1 C₂ :=
        Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdBC₂, hdA₁C₂⟩, hdA₂C₂⟩, hdC₁C₂⟩
      by_cases hi : i ∈ S7_1
      · have hi2 : i ∉ C₂ := Finset.disjoint_left.mp hdSC₂ hi
        simp [hi, hi2]
      · have hi2 : i ∈ C₂ := (Finset.mem_union.mp hmemU).resolve_left hi
        simp [hi, hi2]
    rw [hmask] at h; simpa using h
  have h1_3 : DynBlockOpSwapStep F10_2710
      ⟨false, false, fun i => decide (i ∈ C₂), []⟩ ⟨false, true, fun i => decide (i ∈ C), []⟩ := by
    have h := DynBlockOpSwapStep.swapSet (ℱ := F10_2710) false false (fun i => decide (i ∈ C₂)) []
      C₁ hC₁mem (fun _ hp => by cases hp) (fun i hi => by
        have hi2 : i ∉ C₂ := Finset.disjoint_left.mp hdC₁C₂ hi
        simp [hi2])
    have hmask : (fun i : Fin 10 => if i ∈ C₁ then !false else decide (i ∈ C₂)) =
        (fun i => decide (i ∈ C)) := by
      funext i; by_cases hi : i ∈ C₁ <;> simp [C, hi]
    rw [hmask] at h; simpa using h
  have hpath1 : Relation.ReflTransGen (DynBlockOpSwapStep F10_2710)
      ⟨false, false, fun _ => false, []⟩ ⟨false, true, fun i => decide (i ∈ C), []⟩ :=
    Relation.ReflTransGen.tail
      (Relation.ReflTransGen.tail (Relation.ReflTransGen.single h1_1) h1_2) h1_3
  -- Path 2 (6 steps)
  have h2_1 : DynBlockOpSwapStep F10_2710
      ⟨true, true, fun _ => true, []⟩ ⟨true, true, fun _ => true, [(B, .proj2)]⟩ :=
    DynBlockOpSwapStep.insProj2 true true (fun _ => true) [] B (fun _ hp => by cases hp) (fun _ _ => rfl)
  have h2_2 : DynBlockOpSwapStep F10_2710
      ⟨true, true, fun _ => true, [(B, .proj2)]⟩ ⟨false, true, fun _ => false, [(B, .proj2)]⟩ :=
    DynBlockOpSwapStep.swapK21 true [(B, .proj2)]
  have h2_3 : DynBlockOpSwapStep F10_2710
      ⟨false, true, fun _ => false, [(B, .proj2)]⟩ ⟨false, false, fun _ => false, [(B, .rightFact)]⟩ :=
    DynBlockOpSwapStep.swapQ2R false (fun _ => false) [] B hBmem (fun _ hp => by cases hp)
  have h2_4 : DynBlockOpSwapStep F10_2710
      ⟨false, false, fun _ => false, [(B, .rightFact)]⟩
      ⟨false, true, fun i => decide (i ∈ S7_2), [(B, .rightFact)]⟩ := by
    have hdisj : ActiveDisjointFrom S7_2 [(B, .rightFact)] := by
      intro p hp; simp only [List.mem_singleton] at hp; subst hp
      exact (Finset.disjoint_union_right.mpr ⟨hdBA₁, hdBC⟩).symm
    have h := DynBlockOpSwapStep.swapSet (ℱ := F10_2710) false false (fun _ => false)
      [(B, .rightFact)] S7_2 hS7_2 hdisj (fun _ _ => rfl)
    have hmask : (fun i : Fin 10 => if i ∈ S7_2 then !false else false) = (fun i => decide (i ∈ S7_2)) := by
      funext i; by_cases hi : i ∈ S7_2 <;> simp [hi]
    rw [hmask] at h; simpa using h
  have h2_5 : DynBlockOpSwapStep F10_2710
      ⟨false, true, fun i => decide (i ∈ S7_2), [(B, .rightFact)]⟩
      ⟨false, false, fun i => decide (i ∈ C), [(B, .rightFact)]⟩ := by
    have hdisj : ActiveDisjointFrom A₁ [(B, .rightFact)] := by
      intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact hdBA₁.symm
    have h := DynBlockOpSwapStep.swapSet (ℱ := F10_2710) false true (fun i => decide (i ∈ S7_2))
      [(B, .rightFact)] A₁ hA₁mem hdisj (fun i hi => by simp [S7_2, hi])
    have hmask : (fun i : Fin 10 => if i ∈ A₁ then !true else decide (i ∈ S7_2)) =
        (fun i => decide (i ∈ C)) := by
      funext i
      by_cases hi : i ∈ A₁
      · have hiC : i ∉ C := Finset.disjoint_left.mp hdA₁C hi
        simp [hi, hiC]
      · simp [S7_2, hi]
    rw [hmask] at h; simpa using h
  have h2_6 : DynBlockOpSwapStep F10_2710
      ⟨false, false, fun i => decide (i ∈ C), [(B, .rightFact)]⟩
      ⟨false, true, fun i => decide (i ∈ C), [(B, .proj2)]⟩ :=
    DynBlockOpSwapStep.swapRQ2 false (fun i => decide (i ∈ C)) [] B hBmem (fun _ hp => by cases hp)
  have hpath2 : Relation.ReflTransGen (DynBlockOpSwapStep F10_2710)
      ⟨true, true, fun _ => true, []⟩ ⟨false, true, fun i => decide (i ∈ C), [(B, .proj2)]⟩ :=
    Relation.ReflTransGen.tail
      (Relation.ReflTransGen.tail
        (Relation.ReflTransGen.tail
          (Relation.ReflTransGen.tail
            (Relation.ReflTransGen.tail (Relation.ReflTransGen.single h2_1) h2_2) h2_3) h2_4) h2_5) h2_6
  exact ⟨C, hC, hdBC, hpath1, hpath2⟩

private lemma exists_partition_12 (B : Finset (Fin 12)) (hB : B.card = 3) :
    ∃ (C₁ A₀ D₀ D' E : Finset (Fin 12)),
      C₁.card = 3 ∧ A₀.card = 1 ∧ D₀.card = 1 ∧ D'.card = 2 ∧ E.card = 2 ∧
      Disjoint B C₁ ∧ Disjoint B A₀ ∧ Disjoint B D₀ ∧ Disjoint B D' ∧ Disjoint B E ∧
      Disjoint C₁ A₀ ∧ Disjoint C₁ D₀ ∧ Disjoint C₁ D' ∧ Disjoint C₁ E ∧
      Disjoint A₀ D₀ ∧ Disjoint A₀ D' ∧ Disjoint A₀ E ∧
      Disjoint D₀ D' ∧ Disjoint D₀ E ∧ Disjoint D' E ∧
      B ∪ C₁ ∪ A₀ ∪ D₀ ∪ D' ∪ E = Finset.univ := by
  have hR0 : (Finset.univ \ B).card = 9 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin, hB]
  obtain ⟨C₁, hC₁_sub, hC₁⟩ := Finset.exists_subset_card_eq (s := Finset.univ \ B) (n := 3) (by omega)
  have hR1 : ((Finset.univ \ B) \ C₁).card = 6 := by
    rw [Finset.card_sdiff_of_subset hC₁_sub, hR0, hC₁]
  obtain ⟨A₀, hA₀_sub, hA₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ \ B) \ C₁) (n := 1) (by omega)
  have hR2 : (((Finset.univ \ B) \ C₁) \ A₀).card = 5 := by
    rw [Finset.card_sdiff_of_subset hA₀_sub, hR1, hA₀]
  obtain ⟨D₀, hD₀_sub, hD₀⟩ := Finset.exists_subset_card_eq (s := ((Finset.univ \ B) \ C₁) \ A₀) (n := 1) (by omega)
  have hR3 : ((((Finset.univ \ B) \ C₁) \ A₀) \ D₀).card = 4 := by
    rw [Finset.card_sdiff_of_subset hD₀_sub, hR2, hD₀]
  obtain ⟨D', hD'_sub, hD'⟩ := Finset.exists_subset_card_eq (s := (((Finset.univ \ B) \ C₁) \ A₀) \ D₀) (n := 2) (by omega)
  let E : Finset (Fin 12) := ((((Finset.univ \ B) \ C₁) \ A₀) \ D₀) \ D'
  have hE : E.card = 2 := by rw [Finset.card_sdiff_of_subset hD'_sub, hR3, hD']
  have hdBC₁ : Disjoint B C₁ := Finset.disjoint_left.mpr (fun x h1 h2 => (Finset.mem_sdiff.mp (hC₁_sub h2)).2 h1)
  have hdBA₀ : Disjoint B A₀ := Finset.disjoint_left.mpr (fun x h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hA₀_sub h2)).1).2 h1)
  have hdBD₀ : Disjoint B D₀ := Finset.disjoint_left.mpr (fun x h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hD₀_sub h2)).1).1).2 h1)
  have hdBD' : Disjoint B D' := Finset.disjoint_left.mpr (fun x h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hD'_sub h2)).1).1).1).2 h1)
  have hdBE : Disjoint B E := Finset.disjoint_left.mpr (fun x h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).1).1).1).2 h1)
  have hdC₁A₀ : Disjoint C₁ A₀ := Finset.disjoint_left.mpr (fun x h1 h2 => (Finset.mem_sdiff.mp (hA₀_sub h2)).2 h1)
  have hdC₁D₀ : Disjoint C₁ D₀ := Finset.disjoint_left.mpr (fun x h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hD₀_sub h2)).1).2 h1)
  have hdC₁D' : Disjoint C₁ D' := Finset.disjoint_left.mpr (fun x h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hD'_sub h2)).1).1).2 h1)
  have hdC₁E : Disjoint C₁ E := Finset.disjoint_left.mpr (fun x h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).1).1).2 h1)
  have hdA₀D₀ : Disjoint A₀ D₀ := Finset.disjoint_left.mpr (fun x h1 h2 => (Finset.mem_sdiff.mp (hD₀_sub h2)).2 h1)
  have hdA₀D' : Disjoint A₀ D' := Finset.disjoint_left.mpr (fun x h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hD'_sub h2)).1).2 h1)
  have hdA₀E : Disjoint A₀ E := Finset.disjoint_left.mpr (fun x h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).1).2 h1)
  have hdD₀D' : Disjoint D₀ D' := Finset.disjoint_left.mpr (fun x h1 h2 => (Finset.mem_sdiff.mp (hD'_sub h2)).2 h1)
  have hdD₀E : Disjoint D₀ E := Finset.disjoint_left.mpr (fun x h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 h1)
  have hdD'E : Disjoint D' E := Finset.disjoint_left.mpr (fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 h1)
  have huniv : B ∪ C₁ ∪ A₀ ∪ D₀ ∪ D' ∪ E = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true, E, Finset.mem_sdiff]
    by_cases h1 : x ∈ B
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))
    · by_cases h2 : x ∈ C₁
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))
      · by_cases h3 : x ∈ A₀
        · exact Or.inl (Or.inl (Or.inl (Or.inr h3)))
        · by_cases h4 : x ∈ D₀
          · exact Or.inl (Or.inl (Or.inr h4))
          · by_cases h5 : x ∈ D'
            · exact Or.inl (Or.inr h5)
            · exact Or.inr ⟨⟨⟨⟨⟨trivial, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  exact ⟨C₁, A₀, D₀, D', E, hC₁, hA₀, hD₀, hD', hE,
    hdBC₁, hdBA₀, hdBD₀, hdBD', hdBE, hdC₁A₀, hdC₁D₀, hdC₁D', hdC₁E,
    hdA₀D₀, hdA₀D', hdA₀E, hdD₀D', hdD₀E, hdD'E, huniv⟩

/-- **HEADLINE THEOREM 1B (`diamond12_3712_dynQ2_paths`):**
For EVERY 3-wire subset `B : Finset (Fin 12)` (`B.card = 3`), there exists a disjoint 4-wire subset
`C` such that on `F12_3712`:
- `⟨false, false, ∅, []⟩ ⟶* ⟨false, true, C, []⟩` (5 `DynBlockOpSwapStep`s), AND
- `⟨true, true, univ, []⟩ ⟶* ⟨false, true, C, [(B, .proj2)]⟩` (6 `DynBlockOpSwapStep`s)! -/
theorem diamond12_3712_dynQ2_paths (B : Finset (Fin 12)) (hB : B.card = 3) :
    ∃ C : Finset (Fin 12), C.card = 4 ∧ Disjoint B C ∧
      Relation.ReflTransGen (DynBlockOpSwapStep F12_3712)
        ⟨false, false, fun _ => false, []⟩
        ⟨false, true, fun i => decide (i ∈ C), []⟩ ∧
      Relation.ReflTransGen (DynBlockOpSwapStep F12_3712)
        ⟨true, true, fun _ => true, []⟩
        ⟨false, true, fun i => decide (i ∈ C), [(B, .proj2)]⟩ := by
  obtain ⟨C₁, A₀, D₀, D', E, hC₁, hA₀, hD₀, hD', hE,
    hdBC₁, hdBA₀, hdBD₀, hdBD', hdBE, hdC₁A₀, hdC₁D₀, hdC₁D', hdC₁E,
    hdA₀D₀, hdA₀D', hdA₀E, hdD₀D', hdD₀E, hdD'E, huniv⟩ :=
    exists_partition_12 B hB
  let D : Finset (Fin 12) := D₀ ∪ D'
  let C : Finset (Fin 12) := A₀ ∪ D
  have hD : D.card = 3 := by rw [Finset.card_union_of_disjoint hdD₀D', hD₀, hD']
  have hdA₀D : Disjoint A₀ D := Finset.disjoint_union_right.mpr ⟨hdA₀D₀, hdA₀D'⟩
  have hC : C.card = 4 := by rw [Finset.card_union_of_disjoint hdA₀D, hA₀, hD]
  have hdBD : Disjoint B D := Finset.disjoint_union_right.mpr ⟨hdBD₀, hdBD'⟩
  have hdBC : Disjoint B C := Finset.disjoint_union_right.mpr ⟨hdBA₀, hdBD⟩
  have hdC₁D : Disjoint C₁ D := Finset.disjoint_union_right.mpr ⟨hdC₁D₀, hdC₁D'⟩
  have hdC₁C : Disjoint C₁ C := Finset.disjoint_union_right.mpr ⟨hdC₁A₀, hdC₁D⟩
  have hmem : ∀ S : Finset (Fin 12), S.card = 3 ∨ S.card = 7 ∨ S.card = 12 → S ∈ F12_3712 := by
    intro S hS; exact Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩
  have hU : (Finset.univ : Finset (Fin 12)) ∈ F12_3712 := hmem _ (Or.inr (Or.inr (by simp)))
  have hBmem : B ∈ F12_3712 := hmem _ (Or.inl hB)
  have hC₁mem : C₁ ∈ F12_3712 := hmem _ (Or.inl hC₁)
  have hDmem : D ∈ F12_3712 := hmem _ (Or.inl hD)
  let S_H : Finset (Fin 12) := B ∪ D' ∪ E
  have hS_H_card : S_H.card = 7 := by
    have hd1 : Disjoint (B ∪ D') E := Finset.disjoint_union_left.mpr ⟨hdBE, hdD'E⟩
    dsimp only [S_H]
    rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hdBD', hB, hD', hE]
  have hS_H : S_H ∈ F12_3712 := hmem _ (Or.inr (Or.inl hS_H_card))
  let S_E : Finset (Fin 12) := B ∪ C₁ ∪ D₀
  have hS_E_card : S_E.card = 7 := by
    have hd1 : Disjoint (B ∪ C₁) D₀ := Finset.disjoint_union_left.mpr ⟨hdBD₀, hdC₁D₀⟩
    dsimp only [S_E]
    rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hdBC₁, hB, hC₁, hD₀]
  have hS_E : S_E ∈ F12_3712 := hmem _ (Or.inr (Or.inl hS_E_card))
  let S_B : Finset (Fin 12) := C₁ ∪ C
  have hS_B_card : S_B.card = 7 := by
    dsimp only [S_B]; rw [Finset.card_union_of_disjoint hdC₁C, hC₁, hC]
  have hS_B : S_B ∈ F12_3712 := hmem _ (Or.inr (Or.inl hS_B_card))
  let M5 : Finset (Fin 12) := C₁ ∪ A₀ ∪ D₀
  let M8 : Finset (Fin 12) := B ∪ M5
  -- Path 1 (5 steps)
  have h1_1 : DynBlockOpSwapStep F12_3712
      ⟨false, false, fun _ => false, []⟩ ⟨false, true, fun _ => true, []⟩ := by
    have h := DynBlockOpSwapStep.swapSet (ℱ := F12_3712) false false (fun _ => false) []
      Finset.univ hU (fun _ hp => by cases hp) (fun _ _ => rfl)
    simpa using h
  have h1_2 : DynBlockOpSwapStep F12_3712
      ⟨false, true, fun _ => true, []⟩ ⟨false, false, fun i => decide (i ∈ M5), []⟩ := by
    have h := DynBlockOpSwapStep.swapSet (ℱ := F12_3712) false true (fun _ => true) []
      S_H hS_H (fun _ hp => by cases hp) (fun _ _ => rfl)
    have hmask : (fun i : Fin 12 => if i ∈ S_H then !true else true) = (fun i => decide (i ∈ M5)) := by
      funext i
      have hdHM : Disjoint S_H M5 :=
        Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨hdBC₁, hdBA₀⟩, hdBD₀⟩,
             Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨hdC₁D'.symm, hdA₀D'.symm⟩, hdD₀D'.symm⟩⟩,
           Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨hdC₁E.symm, hdA₀E.symm⟩, hdD₀E.symm⟩⟩
      have hcov : i ∈ S_H ∪ M5 := by
        have hi : i ∈ B ∪ C₁ ∪ A₀ ∪ D₀ ∪ D' ∪ E := by rw [huniv]; exact Finset.mem_univ i
        simp only [Finset.mem_union] at hi
        simp only [S_H, M5, Finset.mem_union]
        rcases hi with (((((hB' | hC₁') | hA₀') | hD₀') | hD'') | hE')
        · exact Or.inl (Or.inl (Or.inl hB'))
        · exact Or.inr (Or.inl (Or.inl hC₁'))
        · exact Or.inr (Or.inl (Or.inr hA₀'))
        · exact Or.inr (Or.inr hD₀')
        · exact Or.inl (Or.inl (Or.inr hD''))
        · exact Or.inl (Or.inr hE')
      by_cases hi : i ∈ S_H
      · have hi2 : i ∉ M5 := Finset.disjoint_left.mp hdHM hi
        simp [hi, hi2]
      · have hi2 : i ∈ M5 := (Finset.mem_union.mp hcov).resolve_left hi
        simp [hi, hi2]
    rw [hmask] at h; simpa using h
  have h1_3 : DynBlockOpSwapStep F12_3712
      ⟨false, false, fun i => decide (i ∈ M5), []⟩ ⟨false, true, fun i => decide (i ∈ M8), []⟩ := by
    have hdBM5 : Disjoint B M5 :=
      Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨hdBC₁, hdBA₀⟩, hdBD₀⟩
    have h := DynBlockOpSwapStep.swapSet (ℱ := F12_3712) false false (fun i => decide (i ∈ M5)) []
      B hBmem (fun _ hp => by cases hp) (fun i hi => by
        have hi2 : i ∉ M5 := Finset.disjoint_left.mp hdBM5 hi
        simp [hi2])
    have hmask : (fun i : Fin 12 => if i ∈ B then !false else decide (i ∈ M5)) =
        (fun i => decide (i ∈ M8)) := by
      funext i; by_cases hi : i ∈ B <;> simp [M8, hi]
    rw [hmask] at h; simpa using h
  have h1_4 : DynBlockOpSwapStep F12_3712
      ⟨false, true, fun i => decide (i ∈ M8), []⟩ ⟨false, false, fun i => decide (i ∈ A₀), []⟩ := by
    have h := DynBlockOpSwapStep.swapSet (ℱ := F12_3712) false true (fun i => decide (i ∈ M8)) []
      S_E hS_E (fun _ hp => by cases hp) (fun i hi => by
        have hi8 : i ∈ M8 := by
          simp only [S_E, Finset.mem_union] at hi
          simp only [M8, M5, Finset.mem_union]
          rcases hi with ((hB' | hC₁') | hD₀')
          · exact Or.inl hB'
          · exact Or.inr (Or.inl (Or.inl hC₁'))
          · exact Or.inr (Or.inr hD₀')
        simp [hi8])
    have hmask : (fun i : Fin 12 => if i ∈ S_E then !true else decide (i ∈ M8)) =
        (fun i => decide (i ∈ A₀)) := by
      funext i
      have hdEA₀ : Disjoint S_E A₀ :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdBA₀, hdC₁A₀⟩, hdA₀D₀.symm⟩
      by_cases hi : i ∈ S_E
      · have hiA : i ∉ A₀ := Finset.disjoint_left.mp hdEA₀ hi
        simp [hi, hiA]
      · have hiff : i ∈ M8 ↔ i ∈ A₀ := by
          simp only [S_E, Finset.mem_union, not_or] at hi
          simp only [M8, M5, Finset.mem_union]
          constructor
          · intro hm
            rcases hm with (hB' | ((hC₁' | hA₀') | hD₀'))
            · exact absurd hB' hi.1.1
            · exact absurd hC₁' hi.1.2
            · exact hA₀'
            · exact absurd hD₀' hi.2
          · intro hA₀'; exact Or.inr (Or.inl (Or.inr hA₀'))
        simp [hi, hiff]
    rw [hmask] at h; simpa using h
  have h1_5 : DynBlockOpSwapStep F12_3712
      ⟨false, false, fun i => decide (i ∈ A₀), []⟩ ⟨false, true, fun i => decide (i ∈ C), []⟩ := by
    have h := DynBlockOpSwapStep.swapSet (ℱ := F12_3712) false false (fun i => decide (i ∈ A₀)) []
      D hDmem (fun _ hp => by cases hp) (fun i hi => by
        have hiA : i ∉ A₀ := Finset.disjoint_right.mp hdA₀D hi
        simp [hiA])
    have hmask : (fun i : Fin 12 => if i ∈ D then !false else decide (i ∈ A₀)) =
        (fun i => decide (i ∈ C)) := by
      funext i; by_cases hi : i ∈ D <;> simp [C, hi]
    rw [hmask] at h; simpa using h
  have hpath1 : Relation.ReflTransGen (DynBlockOpSwapStep F12_3712)
      ⟨false, false, fun _ => false, []⟩ ⟨false, true, fun i => decide (i ∈ C), []⟩ :=
    Relation.ReflTransGen.tail
      (Relation.ReflTransGen.tail
        (Relation.ReflTransGen.tail
          (Relation.ReflTransGen.tail (Relation.ReflTransGen.single h1_1) h1_2) h1_3) h1_4) h1_5
  -- Path 2 (6 steps)
  have h2_1 : DynBlockOpSwapStep F12_3712
      ⟨true, true, fun _ => true, []⟩ ⟨true, true, fun _ => true, [(B, .proj2)]⟩ :=
    DynBlockOpSwapStep.insProj2 true true (fun _ => true) [] B (fun _ hp => by cases hp) (fun _ _ => rfl)
  have h2_2 : DynBlockOpSwapStep F12_3712
      ⟨true, true, fun _ => true, [(B, .proj2)]⟩ ⟨false, true, fun _ => false, [(B, .proj2)]⟩ :=
    DynBlockOpSwapStep.swapK21 true [(B, .proj2)]
  have h2_3 : DynBlockOpSwapStep F12_3712
      ⟨false, true, fun _ => false, [(B, .proj2)]⟩ ⟨false, false, fun _ => false, [(B, .rightFact)]⟩ :=
    DynBlockOpSwapStep.swapQ2R false (fun _ => false) [] B hBmem (fun _ hp => by cases hp)
  have h2_4 : DynBlockOpSwapStep F12_3712
      ⟨false, false, fun _ => false, [(B, .rightFact)]⟩
      ⟨false, true, fun i => decide (i ∈ S_B), [(B, .rightFact)]⟩ := by
    have hdisj : ActiveDisjointFrom S_B [(B, .rightFact)] := by
      intro p hp; simp only [List.mem_singleton] at hp; subst hp
      exact (Finset.disjoint_union_right.mpr ⟨hdBC₁, hdBC⟩).symm
    have h := DynBlockOpSwapStep.swapSet (ℱ := F12_3712) false false (fun _ => false)
      [(B, .rightFact)] S_B hS_B hdisj (fun _ _ => rfl)
    have hmask : (fun i : Fin 12 => if i ∈ S_B then !false else false) = (fun i => decide (i ∈ S_B)) := by
      funext i; by_cases hi : i ∈ S_B <;> simp [hi]
    rw [hmask] at h; simpa using h
  have h2_5 : DynBlockOpSwapStep F12_3712
      ⟨false, true, fun i => decide (i ∈ S_B), [(B, .rightFact)]⟩
      ⟨false, false, fun i => decide (i ∈ C), [(B, .rightFact)]⟩ := by
    have hdisj : ActiveDisjointFrom C₁ [(B, .rightFact)] := by
      intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact hdBC₁.symm
    have h := DynBlockOpSwapStep.swapSet (ℱ := F12_3712) false true (fun i => decide (i ∈ S_B))
      [(B, .rightFact)] C₁ hC₁mem hdisj (fun i hi => by simp [S_B, hi])
    have hmask : (fun i : Fin 12 => if i ∈ C₁ then !true else decide (i ∈ S_B)) =
        (fun i => decide (i ∈ C)) := by
      funext i
      by_cases hi : i ∈ C₁
      · have hiC : i ∉ C := Finset.disjoint_left.mp hdC₁C hi
        simp [hi, hiC]
      · simp [S_B, hi]
    rw [hmask] at h; simpa using h
  have h2_6 : DynBlockOpSwapStep F12_3712
      ⟨false, false, fun i => decide (i ∈ C), [(B, .rightFact)]⟩
      ⟨false, true, fun i => decide (i ∈ C), [(B, .proj2)]⟩ :=
    DynBlockOpSwapStep.swapRQ2 false (fun i => decide (i ∈ C)) [] B hBmem (fun _ hp => by cases hp)
  have hpath2 : Relation.ReflTransGen (DynBlockOpSwapStep F12_3712)
      ⟨true, true, fun _ => true, []⟩ ⟨false, true, fun i => decide (i ∈ C), [(B, .proj2)]⟩ :=
    Relation.ReflTransGen.tail
      (Relation.ReflTransGen.tail
        (Relation.ReflTransGen.tail
          (Relation.ReflTransGen.tail
            (Relation.ReflTransGen.tail (Relation.ReflTransGen.single h2_1) h2_2) h2_3) h2_4) h2_5) h2_6
  exact ⟨C, hC, hdBC, hpath1, hpath2⟩

/-! ### Part 3: Unconditional Closure Corollaries on `F10_2710` & `F12_3712` -/

/-- **HEADLINE THEOREM 2A (`diamond10_2710_eq_of_block_subspace`):**
For EVERY finite signed tensor twin on `F10_2710` (`k = 10, {2, 7, 10}`), if there exists ANY
2-wire block `B` (`B.card = 2`) such that every `a` with `p₁ a ≠ 0` satisfies
`blockMatS B₁ B a ∈ span_c { blockMatS B₂ B c }`, then `signedT p₁ B₁ W₁ = signedT p₂ B₂ W₂`! -/
theorem diamond10_2710_eq_of_block_subspace
    {I_A : Type} [Fintype I_A] [DecidableEq I_A]
    {I : Fin 10 → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : Fin 10, I_A → I i → ℝ)
    (W₁ W₂ : (∀ i : Fin 10, I i) → ℝ)
    (hK : ∀ b, signedK p₁ B₁ b = signedK p₂ B₂ b)
    (hX : ∀ S ∈ F10_2710, ∀ a bR, signedXS B₁ W₁ S a bR = signedXS B₂ W₂ S a bR)
    (B : Finset (Fin 10)) (hB : B.card = 2)
    (hspan : ∀ a : I_A, p₁ a ≠ 0 →
      ∃ coeff : I_A → ℝ, ∀ y : (∀ i : B, I i),
        blockMatS B₁ B a y = ∑ c : I_A, coeff c * blockMatS B₂ B c y) :
    signedT p₁ B₁ W₁ = signedT p₂ B₂ W₂ := by
  obtain ⟨C, _, hdBC, hp1, hp2⟩ := diamond10_2710_dynQ2_paths B hB
  let G₁ : ∀ S : Finset (Fin 10), Matrix (∀ i : S, I i) I_A ℝ :=
    fun S => (exists_generalized_inverse (Matrix.of (blockMatS B₁ S))).choose
  let G₂ : ∀ S : Finset (Fin 10), Matrix (∀ i : S, I i) I_A ℝ :=
    fun S => (exists_generalized_inverse (Matrix.of (blockMatS B₂ S))).choose
  have hG₁ : ∀ S, Matrix.of (blockMatS B₁ S) * G₁ S * Matrix.of (blockMatS B₁ S) =
      Matrix.of (blockMatS B₁ S) :=
    fun S => (exists_generalized_inverse (Matrix.of (blockMatS B₁ S))).choose_spec
  have hG₂ : ∀ S, Matrix.of (blockMatS B₂ S) * G₂ S * Matrix.of (blockMatS B₂ S) =
      Matrix.of (blockMatS B₂ S) :=
    fun S => (exists_generalized_inverse (Matrix.of (blockMatS B₂ S))).choose_spec
  have he1 := evalDynBlockOpState_reflTransGen p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ hG₁ hG₂ hK hX hp1
  have he2 := evalDynBlockOpState_reflTransGen p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ hG₁ hG₂ hK hX hp2
  have hmaskB : ∀ i ∈ B, decide (i ∈ C) = false := fun i hi => by
    have hiC : i ∉ C := Finset.disjoint_left.mp hdBC hi; simp [hiC]
  have habs := evalDynBlockOpState_eq_of_proj2_span p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ B (hG₂ B)
    (fun i => decide (i ∈ C)) hmaskB hspan
  rw [signedT_eq_evalDyn_init1 p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂,
      signedT_eq_evalDyn_init2 p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂, he1, he2, habs]

/-- **HEADLINE THEOREM 2B (`diamond12_3712_eq_of_block_subspace`):**
For EVERY finite signed tensor twin on `F12_3712` (`k = 12, {3, 7, 12}`), if there exists ANY
3-wire block `B` (`B.card = 3`) such that every `a` with `p₁ a ≠ 0` satisfies
`blockMatS B₁ B a ∈ span_c { blockMatS B₂ B c }`, then `signedT p₁ B₁ W₁ = signedT p₂ B₂ W₂`! -/
theorem diamond12_3712_eq_of_block_subspace
    {I_A : Type} [Fintype I_A] [DecidableEq I_A]
    {I : Fin 12 → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : Fin 12, I_A → I i → ℝ)
    (W₁ W₂ : (∀ i : Fin 12, I i) → ℝ)
    (hK : ∀ b, signedK p₁ B₁ b = signedK p₂ B₂ b)
    (hX : ∀ S ∈ F12_3712, ∀ a bR, signedXS B₁ W₁ S a bR = signedXS B₂ W₂ S a bR)
    (B : Finset (Fin 12)) (hB : B.card = 3)
    (hspan : ∀ a : I_A, p₁ a ≠ 0 →
      ∃ coeff : I_A → ℝ, ∀ y : (∀ i : B, I i),
        blockMatS B₁ B a y = ∑ c : I_A, coeff c * blockMatS B₂ B c y) :
    signedT p₁ B₁ W₁ = signedT p₂ B₂ W₂ := by
  obtain ⟨C, _, hdBC, hp1, hp2⟩ := diamond12_3712_dynQ2_paths B hB
  let G₁ : ∀ S : Finset (Fin 12), Matrix (∀ i : S, I i) I_A ℝ :=
    fun S => (exists_generalized_inverse (Matrix.of (blockMatS B₁ S))).choose
  let G₂ : ∀ S : Finset (Fin 12), Matrix (∀ i : S, I i) I_A ℝ :=
    fun S => (exists_generalized_inverse (Matrix.of (blockMatS B₂ S))).choose
  have hG₁ : ∀ S, Matrix.of (blockMatS B₁ S) * G₁ S * Matrix.of (blockMatS B₁ S) =
      Matrix.of (blockMatS B₁ S) :=
    fun S => (exists_generalized_inverse (Matrix.of (blockMatS B₁ S))).choose_spec
  have hG₂ : ∀ S, Matrix.of (blockMatS B₂ S) * G₂ S * Matrix.of (blockMatS B₂ S) =
      Matrix.of (blockMatS B₂ S) :=
    fun S => (exists_generalized_inverse (Matrix.of (blockMatS B₂ S))).choose_spec
  have he1 := evalDynBlockOpState_reflTransGen p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ hG₁ hG₂ hK hX hp1
  have he2 := evalDynBlockOpState_reflTransGen p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ hG₁ hG₂ hK hX hp2
  have hmaskB : ∀ i ∈ B, decide (i ∈ C) = false := fun i hi => by
    have hiC : i ∉ C := Finset.disjoint_left.mp hdBC hi; simp [hiC]
  have habs := evalDynBlockOpState_eq_of_proj2_span p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ B (hG₂ B)
    (fun i => decide (i ∈ C)) hmaskB hspan
  rw [signedT_eq_evalDyn_init1 p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂,
      signedT_eq_evalDyn_init2 p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂, he1, he2, habs]

/-- **HEADLINE THEOREM 2C (`diamond10_2710_eq_of_passive_pair`):**
Every signed tensor twin on `F10_2710` having `≥ 2` passive/shared wires (e.g. EVERY `PG_m`
obstruction with `m ≤ 8` active wires!) unconditionally satisfies `T₁ = T₂`! -/
theorem diamond10_2710_eq_of_passive_pair
    {I_A : Type} [Fintype I_A] [DecidableEq I_A]
    {I : Fin 10 → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : Fin 10, I_A → I i → ℝ)
    (W₁ W₂ : (∀ i : Fin 10, I i) → ℝ)
    (hK : ∀ b, signedK p₁ B₁ b = signedK p₂ B₂ b)
    (hX : ∀ S ∈ F10_2710, ∀ a bR, signedXS B₁ W₁ S a bR = signedXS B₂ W₂ S a bR)
    (B : Finset (Fin 10)) (hB : B.card = 2)
    (hpas : ∀ a : I_A, p₁ a ≠ 0 → ∃ c : I_A, ∀ i ∈ B, B₁ i a = B₂ i c) :
    signedT p₁ B₁ W₁ = signedT p₂ B₂ W₂ := by
  refine diamond10_2710_eq_of_block_subspace p₁ p₂ B₁ B₂ W₁ W₂ hK hX B hB ?_
  intro a ha
  rcases hpas a ha with ⟨c, hc⟩
  refine ⟨fun c' => if c' = c then 1 else 0, fun y => ?_⟩
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  unfold blockMatS
  apply Finset.prod_congr rfl; intro i _; rw [hc i.val i.2]

/-- **HEADLINE THEOREM 2D (`diamond12_3712_eq_of_passive_triple`):**
Every signed tensor twin on `F12_3712` having `≥ 3` passive/shared wires (e.g. EVERY `PG_m`
obstruction with `m ≤ 9` active wires!) unconditionally satisfies `T₁ = T₂`! -/
theorem diamond12_3712_eq_of_passive_triple
    {I_A : Type} [Fintype I_A] [DecidableEq I_A]
    {I : Fin 12 → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : Fin 12, I_A → I i → ℝ)
    (W₁ W₂ : (∀ i : Fin 12, I i) → ℝ)
    (hK : ∀ b, signedK p₁ B₁ b = signedK p₂ B₂ b)
    (hX : ∀ S ∈ F12_3712, ∀ a bR, signedXS B₁ W₁ S a bR = signedXS B₂ W₂ S a bR)
    (B : Finset (Fin 12)) (hB : B.card = 3)
    (hpas : ∀ a : I_A, p₁ a ≠ 0 → ∃ c : I_A, ∀ i ∈ B, B₁ i a = B₂ i c) :
    signedT p₁ B₁ W₁ = signedT p₂ B₂ W₂ := by
  refine diamond12_3712_eq_of_block_subspace p₁ p₂ B₁ B₂ W₁ W₂ hK hX B hB ?_
  intro a ha
  rcases hpas a ha with ⟨c, hc⟩
  refine ⟨fun c' => if c' = c then 1 else 0, fun y => ?_⟩
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  unfold blockMatS
  apply Finset.prod_congr rfl; intro i _; rw [hc i.val i.2]

/-- **HEADLINE THEOREM 2E (`diamond10_2710_eq_of_surjective_block`):**
If `B₂` has full row span on SOME 2-wire block `B` (in particular, if `B₂ i` is surjective/invertible
on 2 wires, e.g. EVERY invertible linear or group gauge on ANY finite dimension `d`!), then
`signedT p₁ B₁ W₁ = signedT p₂ B₂ W₂` on `F10_2710`! -/
theorem diamond10_2710_eq_of_surjective_block
    {I_A : Type} [Fintype I_A] [DecidableEq I_A]
    {I : Fin 10 → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : Fin 10, I_A → I i → ℝ)
    (W₁ W₂ : (∀ i : Fin 10, I i) → ℝ)
    (hK : ∀ b, signedK p₁ B₁ b = signedK p₂ B₂ b)
    (hX : ∀ S ∈ F10_2710, ∀ a bR, signedXS B₁ W₁ S a bR = signedXS B₂ W₂ S a bR)
    (B : Finset (Fin 10)) (hB : B.card = 2)
    (hsurj : ∀ v : (∀ i : B, I i) → ℝ, ∃ coeff : I_A → ℝ,
      ∀ y : (∀ i : B, I i), v y = ∑ c : I_A, coeff c * blockMatS B₂ B c y) :
    signedT p₁ B₁ W₁ = signedT p₂ B₂ W₂ :=
  diamond10_2710_eq_of_block_subspace p₁ p₂ B₁ B₂ W₁ W₂ hK hX B hB (fun a _ => hsurj (blockMatS B₁ B a))

/-- **HEADLINE THEOREM 2F (`diamond12_3712_eq_of_surjective_block`):**
Twin theorem for `F12_3712`: full row span of `B₂` on ANY 3-wire block `B` forces `T₁ = T₂`! -/
theorem diamond12_3712_eq_of_surjective_block
    {I_A : Type} [Fintype I_A] [DecidableEq I_A]
    {I : Fin 12 → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : Fin 12, I_A → I i → ℝ)
    (W₁ W₂ : (∀ i : Fin 12, I i) → ℝ)
    (hK : ∀ b, signedK p₁ B₁ b = signedK p₂ B₂ b)
    (hX : ∀ S ∈ F12_3712, ∀ a bR, signedXS B₁ W₁ S a bR = signedXS B₂ W₂ S a bR)
    (B : Finset (Fin 12)) (hB : B.card = 3)
    (hsurj : ∀ v : (∀ i : B, I i) → ℝ, ∃ coeff : I_A → ℝ,
      ∀ y : (∀ i : B, I i), v y = ∑ c : I_A, coeff c * blockMatS B₂ B c y) :
    signedT p₁ B₁ W₁ = signedT p₂ B₂ W₂ :=
  diamond12_3712_eq_of_block_subspace p₁ p₂ B₁ B₂ W₁ W₂ hK hX B hB (fun a _ => hsurj (blockMatS B₁ B a))

/-- Helper: contracting `K₁ = K₂` against a dual functional isolating `a` on `univ \ B` forces
`blockMatS B₁ B a` into `span_c { blockMatS B₂ B c }`. -/
private lemma blockMatS_in_span_of_complement_dual {k : ℕ}
    {I_A : Type} [Fintype I_A] [DecidableEq I_A]
    {I : Fin k → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : Fin k, I_A → I i → ℝ)
    (hK : ∀ b, signedK p₁ B₁ b = signedK p₂ B₂ b)
    (B : Finset (Fin k)) (a : I_A) (ha : p₁ a ≠ 0)
    (φ : (∀ i : (Finset.univ \ B : Finset (Fin k)), I i) → ℝ)
    (hφ : ∀ a' : I_A, p₁ a' ≠ 0 →
      (∑ bR : (∀ i : (Finset.univ \ B : Finset (Fin k)), I i),
        φ bR * blockMatS B₁ (Finset.univ \ B) a' bR) = if a' = a then 1 else 0) :
    ∃ coeff : I_A → ℝ, ∀ y : (∀ i : B, I i),
      blockMatS B₁ B a y = ∑ c : I_A, coeff c * blockMatS B₂ B c y := by
  refine ⟨fun c => (p₂ c * ∑ bR : (∀ i : (Finset.univ \ B : Finset (Fin k)), I i),
      φ bR * blockMatS B₂ (Finset.univ \ B) c bR) / p₁ a, ?_⟩
  intro y
  have hprod : ∀ (B' : ∀ i : Fin k, I_A → I i → ℝ) (a' : I_A)
      (bR : ∀ i : (Finset.univ \ B : Finset (Fin k)), I i),
      (∏ i : Fin k, B' i a' (mergeSub (I := I) B y bR i)) =
      blockMatS B' B a' y * blockMatS B' (Finset.univ \ B) a' bR := by
    intro B' a' bR
    rw [← Finset.prod_sdiff (Finset.subset_univ B), mul_comm]
    congr 1
    · rw [← Finset.prod_coe_sort B]; unfold blockMatS
      apply Finset.prod_congr rfl; intro i _; simp [mergeSub, i.2]
    · rw [← Finset.prod_coe_sort (Finset.univ \ B)]; unfold blockMatS
      apply Finset.prod_congr rfl; intro i _
      have hi : i.val ∉ B := (Finset.mem_sdiff.mp i.2).2
      simp [mergeSub, hi]
  have hL : (∑ bR : (∀ i : (Finset.univ \ B : Finset (Fin k)), I i),
      φ bR * signedK p₁ B₁ (mergeSub (I := I) B y bR)) = p₁ a * blockMatS B₁ B a y := by
    unfold signedK
    simp_rw [hprod B₁, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single a]
    · have hrw : ∀ bR, φ bR * (p₁ a * (blockMatS B₁ B a y * blockMatS B₁ (Finset.univ \ B) a bR)) =
          (p₁ a * blockMatS B₁ B a y) * (φ bR * blockMatS B₁ (Finset.univ \ B) a bR) := fun _ => by ring
      simp_rw [hrw, ← Finset.mul_sum, hφ a ha]; simp
    · intro a' _ hne
      by_cases ha' : p₁ a' = 0
      · simp [ha']
      · have hrw : ∀ bR, φ bR * (p₁ a' * (blockMatS B₁ B a' y * blockMatS B₁ (Finset.univ \ B) a' bR)) =
            (p₁ a' * blockMatS B₁ B a' y) * (φ bR * blockMatS B₁ (Finset.univ \ B) a' bR) := fun _ => by ring
        simp_rw [hrw, ← Finset.mul_sum, hφ a' ha']; simp [hne]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hR : (∑ bR : (∀ i : (Finset.univ \ B : Finset (Fin k)), I i),
      φ bR * signedK p₂ B₂ (mergeSub (I := I) B y bR)) =
      ∑ c : I_A, (p₂ c * ∑ bR, φ bR * blockMatS B₂ (Finset.univ \ B) c bR) * blockMatS B₂ B c y := by
    unfold signedK
    simp_rw [hprod B₂, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro bR _; ring
  have heq : p₁ a * blockMatS B₁ B a y =
      ∑ c : I_A, (p₂ c * ∑ bR, φ bR * blockMatS B₂ (Finset.univ \ B) c bR) * blockMatS B₂ B c y := by
    rw [← hL, ← hR]
    apply Finset.sum_congr rfl; intro bR _; rw [hK]
  have hdiv : blockMatS B₁ B a y =
      (∑ c : I_A, (p₂ c * ∑ bR, φ bR * blockMatS B₂ (Finset.univ \ B) c bR) * blockMatS B₂ B c y) / p₁ a := by
    rw [← heq, mul_div_cancel_left₀ _ ha]
  rw [hdiv, Finset.sum_div]
  apply Finset.sum_congr rfl; intro c _; ring

/-- **HEADLINE THEOREM 2G (`diamond10_2710_eq_of_complement_dual`):**
If there exists ANY 2-wire block `B` (`B.card = 2`) such that `{ blockMatS B₁ (univ \ B) a : p₁ a ≠ 0 }`
admits isolating dual functionals on the 8-wire complement `univ \ B` (equivalently, is linearly
independent — e.g. EVERY generic model with `|supp(p₁)| ≤ 9` in `d = 2` or `≤ 45` in `d = 3`!),
then `signedT p₁ B₁ W₁ = signedT p₂ B₂ W₂` on `F10_2710`! -/
theorem diamond10_2710_eq_of_complement_dual
    {I_A : Type} [Fintype I_A] [DecidableEq I_A]
    {I : Fin 10 → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : Fin 10, I_A → I i → ℝ)
    (W₁ W₂ : (∀ i : Fin 10, I i) → ℝ)
    (hK : ∀ b, signedK p₁ B₁ b = signedK p₂ B₂ b)
    (hX : ∀ S ∈ F10_2710, ∀ a bR, signedXS B₁ W₁ S a bR = signedXS B₂ W₂ S a bR)
    (B : Finset (Fin 10)) (hB : B.card = 2)
    (hdual : ∀ a : I_A, p₁ a ≠ 0 →
      ∃ φ : (∀ i : (Finset.univ \ B : Finset (Fin 10)), I i) → ℝ,
        ∀ a' : I_A, p₁ a' ≠ 0 →
          (∑ bR : (∀ i : (Finset.univ \ B : Finset (Fin 10)), I i),
            φ bR * blockMatS B₁ (Finset.univ \ B) a' bR) = if a' = a then 1 else 0) :
    signedT p₁ B₁ W₁ = signedT p₂ B₂ W₂ :=
  diamond10_2710_eq_of_block_subspace p₁ p₂ B₁ B₂ W₁ W₂ hK hX B hB (fun a ha => by
    rcases hdual a ha with ⟨φ, hφ⟩
    exact blockMatS_in_span_of_complement_dual p₁ p₂ B₁ B₂ hK B a ha φ hφ)

/-- **HEADLINE THEOREM 2H (`diamond12_3712_eq_of_complement_dual`):**
Twin theorem for `F12_3712`: isolating dual functionals on ANY 9-wire complement `univ \ B`
(`B.card = 3`) unconditionally force `signedT p₁ B₁ W₁ = signedT p₂ B₂ W₂`! -/
theorem diamond12_3712_eq_of_complement_dual
    {I_A : Type} [Fintype I_A] [DecidableEq I_A]
    {I : Fin 12 → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : Fin 12, I_A → I i → ℝ)
    (W₁ W₂ : (∀ i : Fin 12, I i) → ℝ)
    (hK : ∀ b, signedK p₁ B₁ b = signedK p₂ B₂ b)
    (hX : ∀ S ∈ F12_3712, ∀ a bR, signedXS B₁ W₁ S a bR = signedXS B₂ W₂ S a bR)
    (B : Finset (Fin 12)) (hB : B.card = 3)
    (hdual : ∀ a : I_A, p₁ a ≠ 0 →
      ∃ φ : (∀ i : (Finset.univ \ B : Finset (Fin 12)), I i) → ℝ,
        ∀ a' : I_A, p₁ a' ≠ 0 →
          (∑ bR : (∀ i : (Finset.univ \ B : Finset (Fin 12)), I i),
            φ bR * blockMatS B₁ (Finset.univ \ B) a' bR) = if a' = a then 1 else 0) :
    signedT p₁ B₁ W₁ = signedT p₂ B₂ W₂ :=
  diamond12_3712_eq_of_block_subspace p₁ p₂ B₁ B₂ W₁ W₂ hK hX B hB (fun a ha => by
    rcases hdual a ha with ⟨φ, hφ⟩
    exact blockMatS_in_span_of_complement_dual p₁ p₂ B₁ B₂ hK B a ha φ hφ)

end K10K12Paths

/-! ### Part 4: Universal `SplitBox` Completeness Theorem for ALL `k`-Branch Diamonds -/

section UniversalSplitBox

/-- Disjoint-support `SplitBox` signed twin on `diamondGraph k` with hypergraph `ℱ`:
- Anchors are partitioned into `A₁ ⊕ A₂`, with `p₁` supported on `A₁` and `p₂` supported on `A₂`.
- Each wire space is `I i ⊕ A₂ ⊕ A₁`:
  - on `a ∈ A₁`: `B₁(a)` lies in the core space `I i`, and `B₂(a)` is the fresh standard basis vector `v_a` (`Sum.inr (Sum.inr a)`);
  - on `b ∈ A₂`: `B₁(b)` is the fresh standard basis vector `u_b` (`Sum.inr (Sum.inl b)`), and `B₂(b)` lies in the core space `I i`. -/
structure SplitBoxTwin (k : ℕ) (ℱ : Finset (Finset (Fin k))) where
  A₁ : Type
  A₂ : Type
  [finA₁ : Fintype A₁]
  [decA₁ : DecidableEq A₁]
  [finA₂ : Fintype A₂]
  [decA₂ : DecidableEq A₂]
  I : Fin k → Type
  [finI : ∀ i, Fintype (I i)]
  [decI : ∀ i, DecidableEq (I i)]
  p₁ : A₁ → ℝ
  p₂ : A₂ → ℝ
  B₁Core : ∀ i : Fin k, A₁ → I i → ℝ
  B₂Core : ∀ i : Fin k, A₂ → I i → ℝ
  W₁ : (∀ i : Fin k, I i ⊕ A₂ ⊕ A₁) → ℝ
  W₂ : (∀ i : Fin k, I i ⊕ A₂ ⊕ A₁) → ℝ
  hK : ∀ b : (∀ i : Fin k, I i),
    (∑ a : A₁, p₁ a * ∏ i : Fin k, B₁Core i a (b i)) =
    (∑ a : A₂, p₂ a * ∏ i : Fin k, B₂Core i a (b i))
  hX₁ : ∀ S ∈ ℱ, ∀ (a : A₁)
    (bR : ∀ i : (Finset.univ \ S : Finset (Fin k)), I i ⊕ A₂ ⊕ A₁),
    (∑ bS : (∀ i : S, I i), (∏ i : S, B₁Core i.val a (bS i)) *
      W₁ (mergeSub (I := fun i => I i ⊕ A₂ ⊕ A₁) S (fun i => Sum.inl (bS i)) bR)) =
    W₂ (mergeSub (I := fun i => I i ⊕ A₂ ⊕ A₁) S (fun _ => Sum.inr (Sum.inr a)) bR)
  hX₂ : ∀ S ∈ ℱ, ∀ (b : A₂)
    (bR : ∀ i : (Finset.univ \ S : Finset (Fin k)), I i ⊕ A₂ ⊕ A₁),
    W₁ (mergeSub (I := fun i => I i ⊕ A₂ ⊕ A₁) S (fun _ => Sum.inr (Sum.inl b)) bR) =
    (∑ bS : (∀ i : S, I i), (∏ i : S, B₂Core i.val b (bS i)) *
      W₂ (mergeSub (I := fun i => I i ⊕ A₂ ⊕ A₁) S (fun i => Sum.inl (bS i)) bR))
  hT : (∑ b : (∀ i : Fin k, I i),
        (∑ a : A₁, p₁ a * ∏ i : Fin k, B₁Core i a (b i)) * W₁ (fun i => Sum.inl (b i))) ≠
       (∑ b : (∀ i : Fin k, I i),
        (∑ a : A₂, p₂ a * ∏ i : Fin k, B₂Core i a (b i)) * W₂ (fun i => Sum.inl (b i)))

attribute [instance] SplitBoxTwin.finA₁ SplitBoxTwin.decA₁ SplitBoxTwin.finA₂ SplitBoxTwin.decA₂
  SplitBoxTwin.finI SplitBoxTwin.decI

/-- **HEADLINE THEOREM 3 (`not_PGIdentifiable_diamond_iff_splitBox` — Universal `SplitBox` Completeness):**
For EVERY `k ≥ 1` and EVERY diamond hypergraph `ℱ` (`∅ ∉ ℱ`), `diamondPremises k ℱ` fails
`PGIdentifiable` on `diamondGraph k` **IF AND ONLY IF** there exists a disjoint-support `SplitBoxTwin`!
Thus restricting obstruction searches to disjoint-support `SplitBox` twins loses ZERO generality! -/
theorem not_PGIdentifiable_diamond_iff_splitBox {k : ℕ} (hk : 1 ≤ k)
    (ℱ : Finset (Finset (Fin k))) :
    ¬ PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ ↔
      Nonempty (SplitBoxTwin k ℱ) := by
  rw [diamond_PGIdentifiable_iff_signedTensorID hk]
  constructor
  · intro hNotID
    unfold SignedDiamondIdentifiable at hNotID
    push Not at hNotID
    rcases hNotID with ⟨I_A, hfinA, hdecA, I, hfinI, hdecI, p₁, p₂, B₁, B₂, W₁, W₂, hK, hX, hT⟩
    -- Lift W₁, W₂ linearly onto I i ⊕ I_A ⊕ I_A by sending u_b ↦ B₁(b) and v_a ↦ B₂(a)!
    let evalVec : ∀ (i : Fin k), (I i ⊕ I_A ⊕ I_A) → I i → ℝ := fun i x y =>
      match x with
      | Sum.inl y₀ => if y = y₀ then 1 else 0
      | Sum.inr (Sum.inl b) => B₁ i b y
      | Sum.inr (Sum.inr a) => B₂ i a y
    let W₁' : (∀ i : Fin k, I i ⊕ I_A ⊕ I_A) → ℝ := fun x =>
      ∑ y : (∀ i : Fin k, I i), (∏ i : Fin k, evalVec i (x i) (y i)) * W₁ y
    let W₂' : (∀ i : Fin k, I i ⊕ I_A ⊕ I_A) → ℝ := fun x =>
      ∑ y : (∀ i : Fin k, I i), (∏ i : Fin k, evalVec i (x i) (y i)) * W₂ y
    have hW_inl : ∀ (W : (∀ i : Fin k, I i) → ℝ) (y₀ : ∀ i : Fin k, I i),
        (∑ y : (∀ i : Fin k, I i), (∏ i : Fin k, evalVec i (Sum.inl (y₀ i)) (y i)) * W y) = W y₀ := by
      intro W y₀
      rw [Finset.sum_eq_single y₀]
      · simp [evalVec]
      · intro y _ hne
        have hex : ∃ i : Fin k, y i ≠ y₀ i := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        rcases hex with ⟨i, hi⟩
        have hz : (∏ j : Fin k, evalVec j (Sum.inl (y₀ j)) (y j)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [evalVec, hi])
        rw [hz, zero_mul]
      · intro h; exact absurd (Finset.mem_univ y₀) h
    have hSplitSum : ∀ (S : Finset (Fin k))
        (B : ∀ i : Fin k, I_A → I i → ℝ) (W : (∀ i : Fin k, I i) → ℝ)
        (a : I_A) (bR : ∀ i : (Finset.univ \ S : Finset (Fin k)), I i ⊕ I_A ⊕ I_A),
        (∑ bS : (∀ i : S, I i), (∏ i : S, B i.val a (bS i)) *
          (∑ y : (∀ i : Fin k, I i),
            (∏ i : Fin k, evalVec i (mergeSub (I := fun i => I i ⊕ I_A ⊕ I_A) S (fun i => Sum.inl (bS i)) bR i) (y i)) * W y)) =
        ∑ yR : (∀ i : (Finset.univ \ S : Finset (Fin k)), I i),
          (∏ i : (Finset.univ \ S : Finset (Fin k)), evalVec i.val (bR i) (yR i)) *
          signedXS B W S a yR := by
      intro S B W a bR
      have hfactor : ∀ (bS : ∀ i : S, I i),
          (∑ y : (∀ i : Fin k, I i),
            (∏ i : Fin k, evalVec i (mergeSub (I := fun i => I i ⊕ I_A ⊕ I_A) S (fun i => Sum.inl (bS i)) bR i) (y i)) * W y) =
          ∑ yR : (∀ i : (Finset.univ \ S : Finset (Fin k)), I i),
            (∏ i : (Finset.univ \ S : Finset (Fin k)), evalVec i.val (bR i) (yR i)) *
            W (mergeSub (I := I) S bS yR) := by
        intro bS
        rw [← Equiv.sum_comp (splitPi (I := I) S).symm, Fintype.sum_prod_type, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro yR _
        rw [Finset.sum_eq_single bS]
        · have h1 : (∏ i : Fin k, evalVec i (mergeSub (I := fun i => I i ⊕ I_A ⊕ I_A) S (fun i => Sum.inl (bS i)) bR i)
              ((splitPi (I := I) S).symm (bS, yR) i)) =
            (∏ i : (Finset.univ \ S : Finset (Fin k)), evalVec i.val (bR i) (yR i)) := by
            rw [← Finset.prod_sdiff (Finset.subset_univ S)]
            have hS1 : (∏ i ∈ S, evalVec i (mergeSub (I := fun i => I i ⊕ I_A ⊕ I_A) S (fun i => Sum.inl (bS i)) bR i)
                ((splitPi (I := I) S).symm (bS, yR) i)) = 1 := by
              apply Finset.prod_eq_one; intro i hi
              change evalVec i (mergeSub (I := fun i => I i ⊕ I_A ⊕ I_A) S (fun i => Sum.inl (bS i)) bR i)
                (mergeSub (I := I) S bS yR i) = 1
              simp [mergeSub, hi, evalVec]
            rw [hS1, mul_one, ← Finset.prod_coe_sort (Finset.univ \ S)]
            apply Finset.prod_congr rfl; intro i _
            have hi : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2
            change evalVec i.val (mergeSub (I := fun i => I i ⊕ I_A ⊕ I_A) S (fun i => Sum.inl (bS i)) bR i.val)
              (mergeSub (I := I) S bS yR i.val) = evalVec i.val (bR i) (yR i)
            simp [mergeSub, hi]
          rw [h1]; rfl
        · intro yS _ hne
          have hex : ∃ i : S, yS i ≠ bS i := by
            by_contra hall; push Not at hall; exact hne (funext hall)
          rcases hex with ⟨i, hi⟩
          have hz : (∏ j : Fin k, evalVec j (mergeSub (I := fun i => I i ⊕ I_A ⊕ I_A) S (fun i => Sum.inl (bS i)) bR j)
              ((splitPi (I := I) S).symm (yS, yR) j)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i.val) (by
              change evalVec i.val (mergeSub (I := fun i => I i ⊕ I_A ⊕ I_A) S (fun i => Sum.inl (bS i)) bR i.val)
                (mergeSub (I := I) S yS yR i.val) = 0
              simp [mergeSub, i.2, evalVec, hi])
          rw [hz, zero_mul]
        · intro h; exact absurd (Finset.mem_univ bS) h
      simp_rw [hfactor, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro yR _
      unfold signedXS
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro bS _; ring
    have hBasisSum : ∀ (S : Finset (Fin k))
        (W : (∀ i : Fin k, I i) → ℝ) (tag : Bool) (a : I_A)
        (bR : ∀ i : (Finset.univ \ S : Finset (Fin k)), I i ⊕ I_A ⊕ I_A),
        (∑ y : (∀ i : Fin k, I i),
          (∏ i : Fin k, evalVec i (mergeSub (I := fun i => I i ⊕ I_A ⊕ I_A) S
            (fun _ => if tag then Sum.inr (Sum.inr a) else Sum.inr (Sum.inl a)) bR i) (y i)) * W y) =
        ∑ yR : (∀ i : (Finset.univ \ S : Finset (Fin k)), I i),
          (∏ i : (Finset.univ \ S : Finset (Fin k)), evalVec i.val (bR i) (yR i)) *
          signedXS (if tag then B₂ else B₁) W S a yR := by
      intro S W tag a bR
      rw [← Equiv.sum_comp (splitPi (I := I) S).symm, Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro yR _
      unfold signedXS
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro yS _
      have h1 : (∏ i : Fin k, evalVec i (mergeSub (I := fun i => I i ⊕ I_A ⊕ I_A) S
            (fun _ => if tag then Sum.inr (Sum.inr a) else Sum.inr (Sum.inl a)) bR i)
            ((splitPi (I := I) S).symm (yS, yR) i)) =
          (∏ i : S, (if tag then B₂ else B₁) i.val a (yS i)) *
          (∏ i : (Finset.univ \ S : Finset (Fin k)), evalVec i.val (bR i) (yR i)) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
        congr 1
        · rw [← Finset.prod_coe_sort S]
          apply Finset.prod_congr rfl; intro i _
          change evalVec i.val (mergeSub (I := fun i => I i ⊕ I_A ⊕ I_A) S
            (fun _ => if tag then Sum.inr (Sum.inr a) else Sum.inr (Sum.inl a)) bR i.val)
            (mergeSub (I := I) S yS yR i.val) = _
          cases tag <;> simp [mergeSub, i.2, evalVec]
        · rw [← Finset.prod_coe_sort (Finset.univ \ S)]
          apply Finset.prod_congr rfl; intro i _
          have hi : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2
          change evalVec i.val (mergeSub (I := fun i => I i ⊕ I_A ⊕ I_A) S
            (fun _ => if tag then Sum.inr (Sum.inr a) else Sum.inr (Sum.inl a)) bR i.val)
            (mergeSub (I := I) S yS yR i.val) = evalVec i.val (bR i) (yR i)
          simp [mergeSub, hi]
      rw [h1]; change _ * W (mergeSub (I := I) S yS yR) = _; ring
    refine ⟨{
      A₁ := I_A
      A₂ := I_A
      I := I
      p₁ := p₁
      p₂ := p₂
      B₁Core := B₁
      B₂Core := B₂
      W₁ := W₁'
      W₂ := W₂'
      hK := hK
      hX₁ := fun S hS a bR => by
        dsimp only [W₁', W₂']
        rw [hSplitSum S B₁ W₁ a bR]
        have hR := hBasisSum S W₂ true a bR
        simp only [↓reduceIte] at hR
        rw [hR]
        apply Finset.sum_congr rfl; intro yR _; rw [hX S hS a yR]
      hX₂ := fun S hS b bR => by
        dsimp only [W₁', W₂']
        rw [hSplitSum S B₂ W₂ b bR]
        have hL := hBasisSum S W₁ false b bR
        simp only [Bool.false_eq_true, ↓reduceIte] at hL
        rw [hL]
        apply Finset.sum_congr rfl; intro yR _; rw [hX S hS b yR]
      hT := by
        intro heq
        apply hT
        rw [signedT_eq_sum_K, signedT_eq_sum_K]
        have h1 : ∀ b, W₁' (fun i => Sum.inl (b i)) = W₁ b := fun b => hW_inl W₁ b
        have h2 : ∀ b, W₂' (fun i => Sum.inl (b i)) = W₂ b := fun b => hW_inl W₂ b
        simpa [signedK, h1, h2] using heq }⟩
  · rintro ⟨tw⟩ hID
    let I' : Fin k → Type := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁
    let p₁' : tw.A₁ ⊕ tw.A₂ → ℝ := fun a => match a with | Sum.inl a₁ => tw.p₁ a₁ | Sum.inr _ => 0
    let p₂' : tw.A₁ ⊕ tw.A₂ → ℝ := fun a => match a with | Sum.inl _ => 0 | Sum.inr a₂ => tw.p₂ a₂
    let B₁' : ∀ i : Fin k, (tw.A₁ ⊕ tw.A₂) → I' i → ℝ := fun i a x =>
      match a, x with
      | Sum.inl a₁, Sum.inl y => tw.B₁Core i a₁ y
      | Sum.inr b₂, Sum.inr (Sum.inl b') => if b' = b₂ then 1 else 0
      | _, _ => 0
    let B₂' : ∀ i : Fin k, (tw.A₁ ⊕ tw.A₂) → I' i → ℝ := fun i a x =>
      match a, x with
      | Sum.inl a₁, Sum.inr (Sum.inr a') => if a' = a₁ then 1 else 0
      | Sum.inr b₂, Sum.inl y => tw.B₂Core i b₂ y
      | _, _ => 0
    have hK' : ∀ b : (∀ i : Fin k, I' i), signedK p₁' B₁' b = signedK p₂' B₂' b := by
      intro b
      unfold signedK
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [p₁', p₂', zero_mul, Finset.sum_const_zero, add_zero, zero_add]
      by_cases hall : ∀ i : Fin k, ∃ y : tw.I i, b i = Sum.inl y
      · choose y hy using hall
        have h1 : (∑ a : tw.A₁, tw.p₁ a * ∏ i : Fin k, B₁' i (Sum.inl a) (b i)) =
            ∑ a : tw.A₁, tw.p₁ a * ∏ i : Fin k, tw.B₁Core i a (y i) := by
          apply Finset.sum_congr rfl; intro a _; congr 1
          apply Finset.prod_congr rfl; intro i _; rw [hy i]
        have h2 : (∑ a : tw.A₂, tw.p₂ a * ∏ i : Fin k, B₂' i (Sum.inr a) (b i)) =
            ∑ a : tw.A₂, tw.p₂ a * ∏ i : Fin k, tw.B₂Core i a (y i) := by
          apply Finset.sum_congr rfl; intro a _; congr 1
          apply Finset.prod_congr rfl; intro i _; rw [hy i]
        rw [h1, h2, tw.hK y]
      · push Not at hall
        rcases hall with ⟨i₀, hi₀⟩
        have h1 : (∑ a : tw.A₁, tw.p₁ a * ∏ i : Fin k, B₁' i (Sum.inl a) (b i)) = 0 := by
          apply Finset.sum_eq_zero; intro a _
          have hz : (∏ i : Fin k, B₁' i (Sum.inl a) (b i)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) (by
              cases hbi : b i₀ with
              | inl y => exact absurd hbi (hi₀ y)
              | inr _ => rfl)
          rw [hz, mul_zero]
        have h2 : (∑ a : tw.A₂, tw.p₂ a * ∏ i : Fin k, B₂' i (Sum.inr a) (b i)) = 0 := by
          apply Finset.sum_eq_zero; intro a _
          have hz : (∏ i : Fin k, B₂' i (Sum.inr a) (b i)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) (by
              cases hbi : b i₀ with
              | inl y => exact absurd hbi (hi₀ y)
              | inr _ => rfl)
          rw [hz, mul_zero]
        rw [h1, h2]
    have hX' : ∀ S ∈ ℱ, ∀ a bR, signedXS B₁' tw.W₁ S a bR = signedXS B₂' tw.W₂ S a bR := by
      intro S hS a bR
      cases a with
      | inl a₁ =>
        have hL : signedXS B₁' tw.W₁ S (Sum.inl a₁) bR =
            ∑ bS : (∀ i : S, tw.I i), (∏ i : S, tw.B₁Core i.val a₁ (bS i)) *
              tw.W₁ (mergeSub (I := I') S (fun i => Sum.inl (bS i)) bR) := by
          unfold signedXS
          let f : (∀ i : S, tw.I i) → (∀ i : S, I' i) := fun bS i => Sum.inl (bS i)
          have hinj : Function.Injective f := fun x y hxy => funext fun i => Sum.inl.inj (congrFun hxy i)
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
          · rw [Finset.sum_image (fun x _ y _ h => hinj h)]
          · intro bS _ hnot
            have hex : ∃ i : S, ∀ y : tw.I i.val, bS i ≠ Sum.inl y := by
              by_contra hall; push Not at hall
              choose y hy using hall
              apply hnot
              exact Finset.mem_image.mpr ⟨y, Finset.mem_univ y, funext fun i => (hy i).symm⟩
            rcases hex with ⟨i, hi⟩
            have hz : (∏ j : S, B₁' j.val (Sum.inl a₁) (bS j)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i) (by
                cases hb : bS i with
                | inl y => exact absurd hb (hi y)
                | inr _ => rfl)
            rw [hz, zero_mul]
        have hR : signedXS B₂' tw.W₂ S (Sum.inl a₁) bR =
            tw.W₂ (mergeSub (I := I') S (fun _ => Sum.inr (Sum.inr a₁)) bR) := by
          unfold signedXS
          rw [Finset.sum_eq_single (fun _ : S => (Sum.inr (Sum.inr a₁) : I' _))]
          · simp [B₂']
          · intro bS _ hne
            have hex : ∃ i : S, bS i ≠ Sum.inr (Sum.inr a₁) := by
              by_contra hall; push Not at hall; exact hne (funext hall)
            rcases hex with ⟨i, hi⟩
            have hz : (∏ j : S, B₂' j.val (Sum.inl a₁) (bS j)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i) (by
                cases hb : bS i with
                | inl _ => rfl
                | inr r =>
                  cases r with
                  | inl _ => rfl
                  | inr a' =>
                    have hne' : a' ≠ a₁ := fun h => hi (by rw [hb, h])
                    simp [B₂', hne'])
            rw [hz, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hL, hR, tw.hX₁ S hS a₁ bR]
      | inr b₂ =>
        have hL : signedXS B₁' tw.W₁ S (Sum.inr b₂) bR =
            tw.W₁ (mergeSub (I := I') S (fun _ => Sum.inr (Sum.inl b₂)) bR) := by
          unfold signedXS
          rw [Finset.sum_eq_single (fun _ : S => (Sum.inr (Sum.inl b₂) : I' _))]
          · simp [B₁']
          · intro bS _ hne
            have hex : ∃ i : S, bS i ≠ Sum.inr (Sum.inl b₂) := by
              by_contra hall; push Not at hall; exact hne (funext hall)
            rcases hex with ⟨i, hi⟩
            have hz : (∏ j : S, B₁' j.val (Sum.inr b₂) (bS j)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i) (by
                cases hb : bS i with
                | inl _ => rfl
                | inr r =>
                  cases r with
                  | inr _ => rfl
                  | inl b' =>
                    have hne' : b' ≠ b₂ := fun h => hi (by rw [hb, h])
                    simp [B₁', hne'])
            rw [hz, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hR : signedXS B₂' tw.W₂ S (Sum.inr b₂) bR =
            ∑ bS : (∀ i : S, tw.I i), (∏ i : S, tw.B₂Core i.val b₂ (bS i)) *
              tw.W₂ (mergeSub (I := I') S (fun i => Sum.inl (bS i)) bR) := by
          unfold signedXS
          let f : (∀ i : S, tw.I i) → (∀ i : S, I' i) := fun bS i => Sum.inl (bS i)
          have hinj : Function.Injective f := fun x y hxy => funext fun i => Sum.inl.inj (congrFun hxy i)
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
          · rw [Finset.sum_image (fun x _ y _ h => hinj h)]
          · intro bS _ hnot
            have hex : ∃ i : S, ∀ y : tw.I i.val, bS i ≠ Sum.inl y := by
              by_contra hall; push Not at hall
              choose y hy using hall
              apply hnot
              exact Finset.mem_image.mpr ⟨y, Finset.mem_univ y, funext fun i => (hy i).symm⟩
            rcases hex with ⟨i, hi⟩
            have hz : (∏ j : S, B₂' j.val (Sum.inr b₂) (bS j)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i) (by
                cases hb : bS i with
                | inl y => exact absurd hb (hi y)
                | inr _ => rfl)
            rw [hz, zero_mul]
        rw [hL, hR, tw.hX₂ S hS b₂ bR]
    have hTeq := hID (tw.A₁ ⊕ tw.A₂) I' p₁' p₂' B₁' B₂' tw.W₁ tw.W₂ hK' hX'
    apply tw.hT
    rw [signedT_eq_sum_K, signedT_eq_sum_K] at hTeq
    let f : (∀ i : Fin k, tw.I i) → (∀ i : Fin k, I' i) := fun b i => Sum.inl (b i)
    have hinj : Function.Injective f := fun x y hxy => funext fun i => Sum.inl.inj (congrFun hxy i)
    have hL : (∑ b : (∀ i : Fin k, I' i), signedK p₁' B₁' b * tw.W₁ b) =
        ∑ b : (∀ i : Fin k, tw.I i),
          (∑ a : tw.A₁, tw.p₁ a * ∏ i : Fin k, tw.B₁Core i a (b i)) * tw.W₁ (fun i => Sum.inl (b i)) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
      · rw [Finset.sum_image (fun x _ y _ h => hinj h)]
        apply Finset.sum_congr rfl; intro b _
        congr 1; unfold signedK; rw [Fintype.sum_sum_type]
        simp [p₁', B₁', f]
      · intro b _ hnot
        have hex : ∃ i : Fin k, ∀ y : tw.I i, b i ≠ Sum.inl y := by
          by_contra hall; push Not at hall; choose y hy using hall
          exact hnot (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, funext fun i => (hy i).symm⟩)
        rcases hex with ⟨i₀, hi₀⟩
        have hz : signedK p₁' B₁' b = 0 := by
          unfold signedK; rw [Fintype.sum_sum_type]
          simp only [p₁', zero_mul, Finset.sum_const_zero, add_zero]
          apply Finset.sum_eq_zero; intro a _
          have hpz : (∏ i : Fin k, B₁' i (Sum.inl a) (b i)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) (by
              cases hbi : b i₀ with
              | inl y => exact absurd hbi (hi₀ y)
              | inr _ => rfl)
          rw [hpz, mul_zero]
        rw [hz, zero_mul]
    have hR : (∑ b : (∀ i : Fin k, I' i), signedK p₂' B₂' b * tw.W₂ b) =
        ∑ b : (∀ i : Fin k, tw.I i),
          (∑ a : tw.A₂, tw.p₂ a * ∏ i : Fin k, tw.B₂Core i a (b i)) * tw.W₂ (fun i => Sum.inl (b i)) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
      · rw [Finset.sum_image (fun x _ y _ h => hinj h)]
        apply Finset.sum_congr rfl; intro b _
        congr 1; unfold signedK; rw [Fintype.sum_sum_type]
        simp [p₂', B₂', f]
      · intro b _ hnot
        have hex : ∃ i : Fin k, ∀ y : tw.I i, b i ≠ Sum.inl y := by
          by_contra hall; push Not at hall; choose y hy using hall
          exact hnot (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, funext fun i => (hy i).symm⟩)
        rcases hex with ⟨i₀, hi₀⟩
        have hz : signedK p₂' B₂' b = 0 := by
          unfold signedK; rw [Fintype.sum_sum_type]
          simp only [p₂', zero_mul, Finset.sum_const_zero, zero_add]
          apply Finset.sum_eq_zero; intro a _
          have hpz : (∏ i : Fin k, B₂' i (Sum.inr a) (b i)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) (by
              cases hbi : b i₀ with
              | inl y => exact absurd hbi (hi₀ y)
              | inr _ => rfl)
          rw [hpz, mul_zero]
        rw [hz, zero_mul]
    rw [← hL, ← hR]; exact hTeq

end UniversalSplitBox

end TCK10K12Resolution
end Causality
