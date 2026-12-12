import Causality.TCTNGenInvL11
import Causality.TCDiamondGeneral

/-!
# The `k = 5` Coarsening `F'` & Missing-Singleton Diamond Frontier `k = 10, {2, 7, 10}` / `k = 12, {3, 7, 12}` (`TCK10Frontier`)

This module settles three key milestones on the missing-singleton diamond hypergraph frontier:

## Part 1: Wire-Permutation Invariance & Formal Resolution of `k = 5, F'`
1. **`diamond_not_PGIdentifiable_of_equiv`**: General wire-permutation invariance of
   `¬ PGIdentifiable` on `diamondGraph k` for every `k ≥ 1` and every `σ : Fin k ≃ Fin k`.
2. **`F5_prime`** & **`k5_Fprime_not_PGIdentifiable`**: Formal proof that the 6-set missing-singleton
   hypergraph `F' = {{1}, {2}, {3}, {0, 1, 2, 3}, {1, 3, 4}, {0, 1, 2, 3, 4}}` (the `(1, 2, 2, 2, 3)`
   block coarsening of `k = 10, {2, 7, 10}`) is strictly non-identifiable (`¬ PGIdentifiable`),
   proved by erasing wire `0` (`TCDiamondGeneral.diamond_not_PGIdentifiable_of_erase_branch`) onto
   `TCDiamondComplete.F4_M3` (`M3_not_PGIdentifiable`, equal to `F4_O3` up to swapping `1 ↔ 2`).

## Part 2: Universal Failure of `BoxShift_{a,b,s₀}` & All 2D `BoxShift` Models on `k = 10, {2, 7, 10}` & `k = 12, {3, 7, 12}`
3. **`diamond10_2710_twoDimBoxShift_eq`** & **`diamond10_2710_no_boxShiftGen`**:
   Explicit 7-step 2D `BoxShift` chain proving that EVERY 2-state deterministic `BoxShift` twin on
   `F10_2710` satisfies `W₁ (fun _ => 1) = W₂ (fun _ => 1)`, so NO parametric `BoxShift_{a,b,s₀}`
   (`TCBoxShiftGeneral.boxShiftGen_not_PGIdentifiable`) can ever refute `k = 10, {2, 7, 10}`!
4. **`diamond12_3712_twoDimBoxShift_eq`** & **`diamond12_3712_no_boxShiftGen`**:
   Explicit 9-step 2D `BoxShift` chain proving the exact twin theorem for `F12_3712` (`k = 12, {3, 7, 12}`),
   the ONLY other symmetric 3-size diamond `{s₁, s₂, k}` (`2 ≤ s₁ < s₂ < k ≤ 12`) in the gap between
   2D `BoxShift` and Level-9 `DynBlockOpSwap`!

## Part 3: Exact Level-9 `DynBlockOpSwap` Unreachability on `k = 10, {2, 7, 10}` & `k = 12, {3, 7, 12}`
5. Pure algebraic `(sW, dynE1, dynD)` well-formedness & invariant engine for `TCTNGenInvL9.DynBlockOpSwapStep`
   (ZERO state enumeration — pure `List`/`Finset` arithmetic + `omega`!).
6. **`diamond10_2710_not_DynBlockOpSwap`**: Formally proves that Level-9 `DynBlockOpSwap` CANNOT
   derive `k = 10, {2, 7, 10}` (combining `E1`-mod-5 charge with `D`-deficit and the non-representability
   of `{1, 3, 5}` as sums of `{2, 7, 10}`).
7. **`diamond12_3712_not_DynBlockOpSwap`**: Formally proves that Level-9 `DynBlockOpSwap` CANNOT
   derive `k = 12, {3, 7, 12}` (combining `E1`-mod-4 charge with `D`-deficit and the non-representability
   of `{1, 2, 4, 5, 8}` as sums of `{3, 7, 12}`).
-/

open scoped BigOperators Classical

namespace Causality
namespace TCK10Frontier

open CausalModel GeneralizedQ PartialScope TCSwapProj TCFourierObstruction TCWalshMultiChar
open TCGroupGaugeObstruction TCDiamondFrontier TCDiamondComplete TCDiamondGeneral TCBoxShiftGeneral
open TCTNGenInvL8 TCTNGenInvL9

set_option linter.unusedSectionVars false

/-! ### Part 1: Wire-Permutation Invariance & `k = 5, F'` Non-Identifiability -/

section WireEquivAndF5Prime

/-- General wire-permutation invariance of diamond non-identifiability: if `σ : Fin k ≃ Fin k`
maps `ℱ` to `ℱ' = ℱ.image (fun S => S.map σ.toEmbedding)` and `ℱ'` is non-identifiable, then `ℱ`
is non-identifiable on `diamondGraph k`. -/
theorem diamond_not_PGIdentifiable_of_equiv {k : ℕ} (hk : 1 ≤ k)
    (σ : Fin k ≃ Fin k) (ℱ : Finset (Finset (Fin k)))
    (hNonID : ¬ PGIdentifiable (diamondGraph k)
      (diamondPremises k (ℱ.image (fun S => S.map σ.toEmbedding))) {vE k} ∅) :
    ¬ PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ := by
  rw [diamond_PGIdentifiable_iff_signedTensorID hk] at hNonID ⊢
  intro hID
  apply hNonID
  intro I_A _ _ I _ _ p₁ p₂ B₁ B₂ W₁ W₂ hK hX
  let I' : Fin k → Type := fun i => I (σ i)
  let : ∀ i, Fintype (I' i) := fun i => inferInstanceAs (Fintype (I (σ i)))
  let : ∀ i, DecidableEq (I' i) := fun i => inferInstanceAs (DecidableEq (I (σ i)))
  let B₁' : ∀ i : Fin k, I_A → I' i → ℝ := fun i a y => B₁ (σ i) a y
  let B₂' : ∀ i : Fin k, I_A → I' i → ℝ := fun i a y => B₂ (σ i) a y
  let pushB : (∀ i : Fin k, I' i) → (∀ j : Fin k, I j) :=
    fun b j => cast (by simp [I']) (b (σ.symm j))
  let pullB : (∀ j : Fin k, I j) → (∀ i : Fin k, I' i) := fun b i => b (σ i)
  let ePi : (∀ i : Fin k, I' i) ≃ (∀ j : Fin k, I j) :=
    { toFun := pushB
      invFun := pullB
      left_inv := fun b => by
        funext i
        dsimp only [pullB, pushB]
        have hEq : ∀ (i₁ i₂ : Fin k) (hi : i₁ = i₂) (hT : I' i₁ = I (σ i₂)),
            cast hT (b i₁) = b i₂ := by
          intro i₁ i₂ hi; subst hi; intro _; rfl
        exact hEq (σ.symm (σ i)) i (σ.symm_apply_apply i) _
      right_inv := fun b => by
        funext j
        dsimp only [pushB, pullB]
        have hEq : ∀ (j₁ j₂ : Fin k) (hj : j₁ = j₂) (hT : I j₁ = I j₂),
            cast hT (b j₁) = b j₂ := by
          intro j₁ j₂ hj; subst hj; intro _; rfl
        exact hEq (σ (σ.symm j)) j (σ.apply_symm_apply j) _ }
  let W₁' : (∀ i : Fin k, I' i) → ℝ := fun b => W₁ (ePi b)
  let W₂' : (∀ i : Fin k, I' i) → ℝ := fun b => W₂ (ePi b)
  have hB_push : ∀ (B : ∀ j : Fin k, I_A → I j → ℝ) (a : I_A) (b : ∀ i : Fin k, I' i)
      (i : Fin k), B (σ i) a (b i) = B (σ i) a (ePi b (σ i)) := by
    intro B a b i
    have h1 : ePi b (σ i) = b i := by
      have := congrFun (ePi.left_inv b) i
      exact this
    rw [h1]
  have hK' : ∀ b : ∀ i : Fin k, I' i, signedK p₁ B₁' b = signedK p₂ B₂' b := by
    intro b
    have hEq : ∀ (p : I_A → ℝ) (B : ∀ j : Fin k, I_A → I j → ℝ),
        signedK p (fun i a y => B (σ i) a y) b = signedK p B (ePi b) := by
      intro p B
      unfold signedK
      apply Finset.sum_congr rfl; intro a _
      congr 1
      rw [← Equiv.prod_comp σ (fun j => B j a (ePi b j))]
      apply Finset.prod_congr rfl; intro i _
      exact hB_push B a b i
    rw [hEq p₁ B₁, hEq p₂ B₂, hK (ePi b)]
  have hX' : ∀ S ∈ ℱ, ∀ a bR, signedXS B₁' W₁' S a bR = signedXS B₂' W₂' S a bR := by
    intro S hS a bR
    let S' : Finset (Fin k) := S.map σ.toEmbedding
    have hS' : S' ∈ ℱ.image (fun T => T.map σ.toEmbedding) :=
      Finset.mem_image.mpr ⟨S, hS, rfl⟩
    let eS : S ≃ S' :=
      { toFun := fun x => ⟨σ x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y => ⟨σ.symm y.1, by
          rcases Finset.mem_map.mp y.2 with ⟨x, hx, hxy⟩
          have : σ.symm y.1 = x := by rw [← hxy]; exact σ.symm_apply_apply x
          rw [this]; exact hx⟩
        left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (σ.apply_symm_apply y.1) }
    let eR : (Finset.univ \ S : Finset (Fin k)) ≃ (Finset.univ \ S' : Finset (Fin k)) :=
      { toFun := fun x => ⟨σ x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
          intro hm
          rcases Finset.mem_map.mp hm with ⟨z, hz, hzx⟩
          have hEq : z = x.1 := σ.injective hzx
          subst hEq
          exact (Finset.mem_sdiff.mp x.2).2 hz⟩⟩
        invFun := fun y => ⟨σ.symm y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
          intro hm
          apply (Finset.mem_sdiff.mp y.2).2
          exact Finset.mem_map.mpr ⟨σ.symm y.1, hm, σ.apply_symm_apply y.1⟩⟩⟩
        left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (σ.apply_symm_apply y.1) }
    let bR' : ∀ j : (Finset.univ \ S' : Finset (Fin k)), I j.1 :=
      fun j => cast (by simp [I', eR]) (bR (eR.symm j))
    let eBS : (∀ i : S, I' i.1) ≃ (∀ j : S', I j.1) :=
      { toFun := fun f j => cast (by simp [I', eS]) (f (eS.symm j))
        invFun := fun g i => g (eS i)
        left_inv := fun f => by
          funext i
          have hEq : ∀ (x₁ x₂ : S) (hx : x₁ = x₂) (hT : I' x₁.1 = I (σ x₂.1)),
              cast hT (f x₁) = f x₂ := by
            intro x₁ x₂ hx; subst hx; intro _; rfl
          exact hEq (eS.symm (eS i)) i (eS.symm_apply_apply i) _
        right_inv := fun g => by
          funext j
          have hEq : ∀ (y₁ y₂ : S') (hy : y₁ = y₂) (hT : I y₁.1 = I y₂.1),
              cast hT (g y₁) = g y₂ := by
            intro y₁ y₂ hy; subst hy; intro _; rfl
          exact hEq (eS (eS.symm j)) j (eS.apply_symm_apply j) _ }
    have hMerge : ∀ (bS : ∀ i : S, I' i.1),
        ePi (mergeSub S bS bR) = mergeSub S' (eBS bS) bR' := by
      intro bS
      apply ePi.symm.injective
      rw [ePi.symm_apply_apply]
      funext i
      dsimp only [ePi, Equiv.symm_apply_apply, Equiv.coe_fn_symm_mk, pullB, mergeSub]
      by_cases hi : i ∈ S
      · have hi' : σ i ∈ S' := Finset.mem_map.mpr ⟨i, hi, rfl⟩
        simp only [hi, hi', ↓reduceDIte]
        have h1 : eBS bS ⟨σ i, hi'⟩ = bS ⟨i, hi⟩ := by
          have := congrFun (eBS.left_inv bS) ⟨i, hi⟩
          exact this
        exact h1.symm
      · have hi' : σ i ∉ S' := by
          intro hm
          rcases Finset.mem_map.mp hm with ⟨z, hz, hzi⟩
          exact hi (σ.injective hzi ▸ hz)
        simp only [hi, hi', ↓reduceDIte]
        have hEq : ∀ (x₁ x₂ : (Finset.univ \ S : Finset (Fin k))) (hx : x₁ = x₂)
            (hT : I' x₁.1 = I (σ x₂.1)), cast hT (bR x₁) = bR x₂ := by
          intro x₁ x₂ hx; subst hx; intro _; rfl
        exact (hEq (eR.symm (eR ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩))
          ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩
          (eR.symm_apply_apply _) _).symm
    have hXS_eq : ∀ (B : ∀ j : Fin k, I_A → I j → ℝ) (W : (∀ j : Fin k, I j) → ℝ),
        signedXS (fun i a y => B (σ i) a y) (fun b => W (ePi b)) S a bR =
        signedXS B W S' a bR' := by
      intro B W
      unfold signedXS
      rw [← Equiv.sum_comp eBS]
      apply Finset.sum_congr rfl; intro bS _
      dsimp only
      rw [hMerge bS]
      congr 1
      rw [← Equiv.prod_comp eS]
      apply Finset.prod_congr rfl; intro i _
      have h1 : eBS bS (eS i) = bS i := congrFun (eBS.left_inv bS) i
      rw [h1]
      rfl
    rw [hXS_eq B₁ W₁, hXS_eq B₂ W₂, hX S' hS' a bR']
  have hT' := hID I_A I' p₁ p₂ B₁' B₂' W₁' W₂' hK' hX'
  have hT_eq : ∀ (p : I_A → ℝ) (B : ∀ j : Fin k, I_A → I j → ℝ) (W : (∀ j : Fin k, I j) → ℝ),
      signedT p (fun i a y => B (σ i) a y) (fun b => W (ePi b)) = signedT p B W := by
    intro p B W
    unfold signedT
    apply Finset.sum_congr rfl; intro a _
    rw [← Equiv.sum_comp ePi]
    apply Finset.sum_congr rfl; intro b _
    congr 2
    rw [← Equiv.prod_comp σ (fun j => B j a (ePi b j))]
    apply Finset.prod_congr rfl; intro i _
    exact hB_push B a b i
  rw [hT_eq p₁ B₁ W₁, hT_eq p₂ B₂ W₂] at hT'
  exact hT'

/-- The 6-set missing-singleton hypergraph `F'` on `diamondGraph 5` arising as the
`(1, 2, 2, 2, 3)` block coarsening of `k = 10, {2, 7, 10}`. -/
def F5_prime : Finset (Finset (Fin 5)) :=
  {{1}, {2}, {3}, {0, 1, 2, 3}, {1, 3, 4}, {0, 1, 2, 3, 4}}

/-- Erasing wire `0` from `F5_prime` yields `{{0}, {1}, {2}, {0, 1, 2}, {0, 2, 3}, {0, 1, 2, 3}}`,
which is a subset of `TCDiamondComplete.F4_M3` (and equals `F4_O3` up to swapping wires `1 ↔ 2`). -/
lemma F5_prime_erase0_subset_M3 :
    F5_prime.image (eraseBranch (0 : Fin 5)) ⊆ F4_M3 := by
  decide

/-- **HEADLINE THEOREM 1 (`k5_Fprime_not_PGIdentifiable`):**
The `(1, 2, 2, 2, 3)` coarsening `F' = {{1}, {2}, {3}, {0,1,2,3}, {1,3,4}, {0,1,2,3,4}}` of
`k = 10, {2, 7, 10}` is strictly non-identifiable (`¬ PGIdentifiable`), proved via
`TCDiamondGeneral.diamond_not_PGIdentifiable_of_erase_branch` (erasing wire `0` onto `F4_M3`,
equivalently `F4_O3` up to swapping `1 ↔ 2`, killed by `M3_not_PGIdentifiable`). -/
theorem k5_Fprime_not_PGIdentifiable :
    ¬ PGIdentifiable (diamondGraph 5) (diamondPremises 5 F5_prime) {vE 5} ∅ :=
  diamond_not_PGIdentifiable_of_erase_branch (by omega) (0 : Fin 5) F5_prime
    (diamond_not_PGIdentifiable_mono (by omega) F5_prime_erase0_subset_M3 M3_not_PGIdentifiable)

end WireEquivAndF5Prime

/-! ### Part 2: Universal Failure of `BoxShift_{a,b,s₀}` & 2D `BoxShift` on `k = 10, {2, 7, 10}` & `k = 12, {3, 7, 12}` -/

section BoxShiftImpossibility

/-- Symmetric 3-size missing-singleton hypergraph `{2, 7, 10}` on `Fin 10`. -/
def F10_2710 : Finset (Finset (Fin 10)) :=
  Finset.univ.filter fun S : Finset (Fin 10) => S.card = 2 ∨ S.card = 7 ∨ S.card = 10

/-- Symmetric 3-size missing-singleton hypergraph `{3, 7, 12}` on `Fin 12`. -/
def F12_3712 : Finset (Finset (Fin 12)) :=
  Finset.univ.filter fun S : Finset (Fin 12) => S.card = 3 ∨ S.card = 7 ∨ S.card = 12

/-- Helper for 2D `BoxShift` (`0 ↦ -a`, `1 ↦ 0`, `2 ↦ b`): matching `X_S` on a subset `S`
gives `W₁ (patch S 1 v) = W₂ (patch S 2 v)` (at `x = false`) and
`W₁ (patch S 0 v) = W₂ (patch S 1 v)` (at `x = true`). -/
private def patchConst {k : ℕ} (S : Finset (Fin k)) (c : Fin 3) (v : Fin k → Fin 3) :
    Fin k → Fin 3 :=
  fun i => if i ∈ S then c else v i

/-- **HEADLINE THEOREM 2A (`diamond10_2710_twoDimBoxShift_eq`):**
For ANY functions `W₁, W₂ : (Fin 10 → Fin 3) → ℝ` satisfying the 2-state deterministic `BoxShift`
premise equalities on `F10_2710` (`x = false`: `1 ↦ 2` on `S`, `x = true`: `0 ↦ 1` on `S`),
we have `W₁ (fun _ => 1) = W₂ (fun _ => 1)` via an explicit **7-step** chain!
Hence NO 2-state deterministic `BoxShift` twin (even completely asymmetric in `W`!) can refute
`k = 10, {2, 7, 10}`! -/
theorem diamond10_2710_twoDimBoxShift_eq (W₁ W₂ : (Fin 10 → Fin 3) → ℝ)
    (hX0 : ∀ S ∈ F10_2710, ∀ v : Fin 10 → Fin 3,
      W₁ (patchConst S 1 v) = W₂ (patchConst S 2 v))
    (hX1 : ∀ S ∈ F10_2710, ∀ v : Fin 10 → Fin 3,
      W₁ (patchConst S 0 v) = W₂ (patchConst S 1 v)) :
    W₁ (fun _ => 1) = W₂ (fun _ => 1) := by
  let S_A : Finset (Fin 10) := {0, 1}
  let S_C : Finset (Fin 10) := {2, 3}
  let S_D : Finset (Fin 10) := {4, 5}
  let S_B : Finset (Fin 10) := {2, 3, 4, 5, 6, 7, 8}
  let S_H : Finset (Fin 10) := {0, 1, 2, 3, 4, 5, 9}
  let S_U : Finset (Fin 10) := Finset.univ
  have hA : S_A ∈ F10_2710 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have hC : S_C ∈ F10_2710 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have hD : S_D ∈ F10_2710 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have hB : S_B ∈ F10_2710 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have hH : S_H ∈ F10_2710 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have hU : S_U ∈ F10_2710 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  let v0 : Fin 10 → Fin 3 := fun _ => 1
  let v1 : Fin 10 → Fin 3 := fun i => if i.val < 2 then 2 else 1
  let v2 : Fin 10 → Fin 3 := fun i => if i.val < 2 then 2 else if i.val < 9 then 0 else 1
  let v3 : Fin 10 → Fin 3 := fun i => if i.val < 2 then 2 else if i.val < 4 then 1 else if i.val < 9 then 0 else 1
  let v4 : Fin 10 → Fin 3 := fun i => if i.val < 4 then 1 else if i.val < 9 then 0 else 1
  let v5 : Fin 10 → Fin 3 := fun i => if i.val < 6 then 1 else if i.val < 9 then 0 else 1
  let v6 : Fin 10 → Fin 3 := fun _ => 0
  have e1 : W₁ v0 = W₂ v1 := by
    have h := hX0 S_A hA v0
    have hl : patchConst S_A 1 v0 = v0 := by funext i; fin_cases i <;> decide
    have hr : patchConst S_A 2 v0 = v1 := by funext i; fin_cases i <;> decide
    rwa [hl, hr] at h
  have e2 : W₁ v2 = W₂ v1 := by
    have h := hX1 S_B hB v1
    have hl : patchConst S_B 0 v1 = v2 := by funext i; fin_cases i <;> decide
    have hr : patchConst S_B 1 v1 = v1 := by funext i; fin_cases i <;> decide
    rwa [hl, hr] at h
  have e3 : W₁ v2 = W₂ v3 := by
    have h := hX1 S_C hC v2
    have hl : patchConst S_C 0 v2 = v2 := by funext i; fin_cases i <;> decide
    have hr : patchConst S_C 1 v2 = v3 := by funext i; fin_cases i <;> decide
    rwa [hl, hr] at h
  have e4 : W₁ v4 = W₂ v3 := by
    have h := hX0 S_A hA v4
    have hl : patchConst S_A 1 v4 = v4 := by funext i; fin_cases i <;> decide
    have hr : patchConst S_A 2 v4 = v3 := by funext i; fin_cases i <;> decide
    rwa [hl, hr] at h
  have e5 : W₁ v4 = W₂ v5 := by
    have h := hX1 S_D hD v4
    have hl : patchConst S_D 0 v4 = v4 := by funext i; fin_cases i <;> decide
    have hr : patchConst S_D 1 v4 = v5 := by funext i; fin_cases i <;> decide
    rwa [hl, hr] at h
  have e6 : W₁ v6 = W₂ v5 := by
    have h := hX1 S_H hH v5
    have hl : patchConst S_H 0 v5 = v6 := by funext i; fin_cases i <;> decide
    have hr : patchConst S_H 1 v5 = v5 := by funext i; fin_cases i <;> decide
    rwa [hl, hr] at h
  have e7 : W₁ v6 = W₂ v0 := by
    have h := hX1 S_U hU v0
    have hl : patchConst S_U 0 v0 = v6 := by funext i; fin_cases i <;> decide
    have hr : patchConst S_U 1 v0 = v0 := by funext i; fin_cases i <;> decide
    rwa [hl, hr] at h
  calc W₁ (fun _ => 1) = W₁ v0 := rfl
    _ = W₂ v1 := e1
    _ = W₁ v2 := e2.symm
    _ = W₂ v3 := e3
    _ = W₁ v4 := e4.symm
    _ = W₂ v5 := e5
    _ = W₁ v6 := e6.symm
    _ = W₂ v0 := e7

/-- **HEADLINE THEOREM 2B (`diamond10_2710_no_boxShiftGen`):**
NO generalized parametric `BoxShift_{a,b,s₀}` (`TCBoxShiftGeneral.boxShiftGen_not_PGIdentifiable`)
can EVER satisfy its separation hypotheses on `k = 10, {2, 7, 10}`! -/
theorem diamond10_2710_no_boxShiftGen (a b s₀ : ℤ) (P : ℤ → Prop)
    (hP0 : P 0)
    (hInv0 : ∀ S ∈ F10_2710, ∀ r : ℤ, IsBoxSum a b (10 - S.card) r →
      (P r ↔ P (r + b * (S.card : ℤ) - s₀)))
    (hInv1 : ∀ S ∈ F10_2710, ∀ r : ℤ, IsBoxSum a b (10 - S.card) r →
      (P (r - a * (S.card : ℤ)) ↔ P (r - s₀))) :
    P (-s₀) := by
  let W₁ : (Fin 10 → Fin 3) → ℝ := fun y => if P (∑ i : Fin 10, boxValGen a b (y i)) then 1 else 0
  let W₂ : (Fin 10 → Fin 3) → ℝ := fun y => if P ((∑ i : Fin 10, boxValGen a b (y i)) - s₀) then 1 else 0
  have hsum_patch : ∀ (S : Finset (Fin 10)) (c : Fin 3) (v : Fin 10 → Fin 3),
      ∑ i : Fin 10, boxValGen a b (patchConst S c v i) =
      (S.card : ℤ) * boxValGen a b c + ∑ i ∈ (Finset.univ \ S), boxValGen a b (v i) := by
    intro S c v
    rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
    congr 1
    · trans ∑ _i ∈ S, boxValGen a b c
      · exact Finset.sum_congr rfl (fun i hi => by simp [patchConst, hi])
      · rw [Finset.sum_const, nsmul_eq_mul]
    · exact Finset.sum_congr rfl (fun i hi => by simp [patchConst, (Finset.mem_sdiff.mp hi).2])
  have hisBox : ∀ (S : Finset (Fin 10)) (v : Fin 10 → Fin 3),
      IsBoxSum a b (10 - S.card) (∑ i ∈ (Finset.univ \ S), boxValGen a b (v i)) := by
    intro S v
    have hcard : Fintype.card (Finset.univ \ S : Finset (Fin 10)) = 10 - S.card := by
      rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ, Fintype.card_fin]
    let e : Fin (10 - S.card) ≃ (Finset.univ \ S : Finset (Fin 10)) :=
      (Fintype.equivFinOfCardEq hcard).symm
    refine ⟨fun i => v (e i).val, ?_⟩
    rw [← Finset.sum_attach (Finset.univ \ S)]
    exact (Equiv.sum_comp e (fun j : (Finset.univ \ S : Finset (Fin 10)) =>
      boxValGen a b (v j.val))).symm
  have hX0 : ∀ S ∈ F10_2710, ∀ v : Fin 10 → Fin 3,
      W₁ (patchConst S 1 v) = W₂ (patchConst S 2 v) := by
    intro S hS v
    dsimp only [W₁, W₂]
    rw [hsum_patch S 1 v, hsum_patch S 2 v]
    have h1 : boxValGen a b 1 = 0 := rfl
    have h2 : boxValGen a b 2 = b := rfl
    rw [h1, h2, mul_zero, zero_add]
    have hrew : (S.card : ℤ) * b + (∑ i ∈ Finset.univ \ S, boxValGen a b (v i)) - s₀ =
        (∑ i ∈ Finset.univ \ S, boxValGen a b (v i)) + b * (S.card : ℤ) - s₀ := by ring
    rw [hrew]
    exact if_congr (hInv0 S hS _ (hisBox S v)) rfl rfl
  have hX1 : ∀ S ∈ F10_2710, ∀ v : Fin 10 → Fin 3,
      W₁ (patchConst S 0 v) = W₂ (patchConst S 1 v) := by
    intro S hS v
    dsimp only [W₁, W₂]
    rw [hsum_patch S 0 v, hsum_patch S 1 v]
    have h0 : boxValGen a b 0 = -a := rfl
    have h1 : boxValGen a b 1 = 0 := rfl
    rw [h0, h1, mul_zero, zero_add]
    have hrew : (S.card : ℤ) * (-a) + ∑ i ∈ Finset.univ \ S, boxValGen a b (v i) =
        (∑ i ∈ Finset.univ \ S, boxValGen a b (v i)) - a * (S.card : ℤ) := by ring
    rw [hrew]
    exact if_congr (hInv1 S hS _ (hisBox S v)) rfl rfl
  have heq := diamond10_2710_twoDimBoxShift_eq W₁ W₂ hX0 hX1
  dsimp only [W₁, W₂] at heq
  have hsum0 : ∑ _i : Fin 10, boxValGen a b (1 : Fin 3) = 0 := by simp [boxValGen]
  rw [hsum0, zero_sub] at heq
  simp only [hP0, ↓reduceIte] at heq
  by_contra hnot
  simp only [hnot, ↓reduceIte] at heq
  norm_num at heq

/-- **HEADLINE THEOREM 2C (`diamond12_3712_twoDimBoxShift_eq`):**
Explicit **9-step** 2D `BoxShift` chain proving that EVERY 2-state deterministic `BoxShift` twin on
`F12_3712` (`k = 12, {3, 7, 12}`) satisfies `W₁ (fun _ => 1) = W₂ (fun _ => 1)`. -/
theorem diamond12_3712_twoDimBoxShift_eq (W₁ W₂ : (Fin 12 → Fin 3) → ℝ)
    (hX0 : ∀ S ∈ F12_3712, ∀ v : Fin 12 → Fin 3,
      W₁ (patchConst S 1 v) = W₂ (patchConst S 2 v))
    (hX1 : ∀ S ∈ F12_3712, ∀ v : Fin 12 → Fin 3,
      W₁ (patchConst S 0 v) = W₂ (patchConst S 1 v)) :
    W₁ (fun _ => 1) = W₂ (fun _ => 1) := by
  let S_A : Finset (Fin 12) := {0, 1, 2}
  let S_C : Finset (Fin 12) := {3, 4, 5}
  let S_D : Finset (Fin 12) := {7, 8, 9}
  let S_B : Finset (Fin 12) := {3, 4, 5, 6, 7, 8, 9}
  let S_E : Finset (Fin 12) := {0, 1, 2, 3, 4, 5, 7}
  let S_H : Finset (Fin 12) := {0, 1, 2, 8, 9, 10, 11}
  let S_U : Finset (Fin 12) := Finset.univ
  have hA : S_A ∈ F12_3712 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have hC : S_C ∈ F12_3712 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have hD : S_D ∈ F12_3712 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have hB : S_B ∈ F12_3712 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have hE : S_E ∈ F12_3712 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have hH : S_H ∈ F12_3712 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have hU : S_U ∈ F12_3712 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  let u0 : Fin 12 → Fin 3 := fun _ => 1
  let u1 : Fin 12 → Fin 3 := fun i => if i.val < 3 then 2 else 1
  let u2 : Fin 12 → Fin 3 := fun i => if i.val < 3 then 2 else if i.val < 10 then 0 else 1
  let u3 : Fin 12 → Fin 3 := fun i => if i.val < 3 then 2 else if i.val < 6 then 1 else if i.val < 10 then 0 else 1
  let u4 : Fin 12 → Fin 3 := fun i => if i.val < 6 then 1 else if i.val < 10 then 0 else 1
  let u5 : Fin 12 → Fin 3 := fun i => if i.val = 6 then 0 else 1
  let u6 : Fin 12 → Fin 3 := fun i => if i.val < 8 then 0 else 1
  let u7 : Fin 12 → Fin 3 := fun i => if 3 ≤ i.val ∧ i.val < 8 then 0 else 1
  let u8 : Fin 12 → Fin 3 := fun _ => 0
  have e1 : W₁ u0 = W₂ u1 := by
    have h := hX0 S_A hA u0
    have hl : patchConst S_A 1 u0 = u0 := by funext i; fin_cases i <;> decide
    have hr : patchConst S_A 2 u0 = u1 := by funext i; fin_cases i <;> decide
    rwa [hl, hr] at h
  have e2 : W₁ u2 = W₂ u1 := by
    have h := hX1 S_B hB u1
    have hl : patchConst S_B 0 u1 = u2 := by funext i; fin_cases i <;> decide
    have hr : patchConst S_B 1 u1 = u1 := by funext i; fin_cases i <;> decide
    rwa [hl, hr] at h
  have e3 : W₁ u2 = W₂ u3 := by
    have h := hX1 S_C hC u2
    have hl : patchConst S_C 0 u2 = u2 := by funext i; fin_cases i <;> decide
    have hr : patchConst S_C 1 u2 = u3 := by funext i; fin_cases i <;> decide
    rwa [hl, hr] at h
  have e4 : W₁ u4 = W₂ u3 := by
    have h := hX0 S_A hA u4
    have hl : patchConst S_A 1 u4 = u4 := by funext i; fin_cases i <;> decide
    have hr : patchConst S_A 2 u4 = u3 := by funext i; fin_cases i <;> decide
    rwa [hl, hr] at h
  have e5 : W₁ u4 = W₂ u5 := by
    have h := hX1 S_D hD u4
    have hl : patchConst S_D 0 u4 = u4 := by funext i; fin_cases i <;> decide
    have hr : patchConst S_D 1 u4 = u5 := by funext i; fin_cases i <;> decide
    rwa [hl, hr] at h
  have e6 : W₁ u6 = W₂ u5 := by
    have h := hX1 S_E hE u5
    have hl : patchConst S_E 0 u5 = u6 := by funext i; fin_cases i <;> decide
    have hr : patchConst S_E 1 u5 = u5 := by funext i; fin_cases i <;> decide
    rwa [hl, hr] at h
  have e7 : W₁ u6 = W₂ u7 := by
    have h := hX1 S_A hA u6
    have hl : patchConst S_A 0 u6 = u6 := by funext i; fin_cases i <;> decide
    have hr : patchConst S_A 1 u6 = u7 := by funext i; fin_cases i <;> decide
    rwa [hl, hr] at h
  have e8 : W₁ u8 = W₂ u7 := by
    have h := hX1 S_H hH u7
    have hl : patchConst S_H 0 u7 = u8 := by funext i; fin_cases i <;> decide
    have hr : patchConst S_H 1 u7 = u7 := by funext i; fin_cases i <;> decide
    rwa [hl, hr] at h
  have e9 : W₁ u8 = W₂ u0 := by
    have h := hX1 S_U hU u0
    have hl : patchConst S_U 0 u0 = u8 := by funext i; fin_cases i <;> decide
    have hr : patchConst S_U 1 u0 = u0 := by funext i; fin_cases i <;> decide
    rwa [hl, hr] at h
  calc W₁ (fun _ => 1) = W₁ u0 := rfl
    _ = W₂ u1 := e1
    _ = W₁ u2 := e2.symm
    _ = W₂ u3 := e3
    _ = W₁ u4 := e4.symm
    _ = W₂ u5 := e5
    _ = W₁ u6 := e6.symm
    _ = W₂ u7 := e7
    _ = W₁ u8 := e8.symm
    _ = W₂ u0 := e9

/-- **HEADLINE THEOREM 2D (`diamond12_3712_no_boxShiftGen`):**
NO generalized parametric `BoxShift_{a,b,s₀}` can EVER satisfy its separation hypotheses on
`k = 12, {3, 7, 12}`! -/
theorem diamond12_3712_no_boxShiftGen (a b s₀ : ℤ) (P : ℤ → Prop)
    (hP0 : P 0)
    (hInv0 : ∀ S ∈ F12_3712, ∀ r : ℤ, IsBoxSum a b (12 - S.card) r →
      (P r ↔ P (r + b * (S.card : ℤ) - s₀)))
    (hInv1 : ∀ S ∈ F12_3712, ∀ r : ℤ, IsBoxSum a b (12 - S.card) r →
      (P (r - a * (S.card : ℤ)) ↔ P (r - s₀))) :
    P (-s₀) := by
  let W₁ : (Fin 12 → Fin 3) → ℝ := fun y => if P (∑ i : Fin 12, boxValGen a b (y i)) then 1 else 0
  let W₂ : (Fin 12 → Fin 3) → ℝ := fun y => if P ((∑ i : Fin 12, boxValGen a b (y i)) - s₀) then 1 else 0
  have hsum_patch : ∀ (S : Finset (Fin 12)) (c : Fin 3) (v : Fin 12 → Fin 3),
      ∑ i : Fin 12, boxValGen a b (patchConst S c v i) =
      (S.card : ℤ) * boxValGen a b c + ∑ i ∈ (Finset.univ \ S), boxValGen a b (v i) := by
    intro S c v
    rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
    congr 1
    · trans ∑ _i ∈ S, boxValGen a b c
      · exact Finset.sum_congr rfl (fun i hi => by simp [patchConst, hi])
      · rw [Finset.sum_const, nsmul_eq_mul]
    · exact Finset.sum_congr rfl (fun i hi => by simp [patchConst, (Finset.mem_sdiff.mp hi).2])
  have hisBox : ∀ (S : Finset (Fin 12)) (v : Fin 12 → Fin 3),
      IsBoxSum a b (12 - S.card) (∑ i ∈ (Finset.univ \ S), boxValGen a b (v i)) := by
    intro S v
    have hcard : Fintype.card (Finset.univ \ S : Finset (Fin 12)) = 12 - S.card := by
      rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ, Fintype.card_fin]
    let e : Fin (12 - S.card) ≃ (Finset.univ \ S : Finset (Fin 12)) :=
      (Fintype.equivFinOfCardEq hcard).symm
    refine ⟨fun i => v (e i).val, ?_⟩
    rw [← Finset.sum_attach (Finset.univ \ S)]
    exact (Equiv.sum_comp e (fun j : (Finset.univ \ S : Finset (Fin 12)) =>
      boxValGen a b (v j.val))).symm
  have hX0 : ∀ S ∈ F12_3712, ∀ v : Fin 12 → Fin 3,
      W₁ (patchConst S 1 v) = W₂ (patchConst S 2 v) := by
    intro S hS v
    dsimp only [W₁, W₂]
    rw [hsum_patch S 1 v, hsum_patch S 2 v]
    have h1 : boxValGen a b 1 = 0 := rfl
    have h2 : boxValGen a b 2 = b := rfl
    rw [h1, h2, mul_zero, zero_add]
    have hrew : (S.card : ℤ) * b + (∑ i ∈ Finset.univ \ S, boxValGen a b (v i)) - s₀ =
        (∑ i ∈ Finset.univ \ S, boxValGen a b (v i)) + b * (S.card : ℤ) - s₀ := by ring
    rw [hrew]
    exact if_congr (hInv0 S hS _ (hisBox S v)) rfl rfl
  have hX1 : ∀ S ∈ F12_3712, ∀ v : Fin 12 → Fin 3,
      W₁ (patchConst S 0 v) = W₂ (patchConst S 1 v) := by
    intro S hS v
    dsimp only [W₁, W₂]
    rw [hsum_patch S 0 v, hsum_patch S 1 v]
    have h0 : boxValGen a b 0 = -a := rfl
    have h1 : boxValGen a b 1 = 0 := rfl
    rw [h0, h1, mul_zero, zero_add]
    have hrew : (S.card : ℤ) * (-a) + ∑ i ∈ Finset.univ \ S, boxValGen a b (v i) =
        (∑ i ∈ Finset.univ \ S, boxValGen a b (v i)) - a * (S.card : ℤ) := by ring
    rw [hrew]
    exact if_congr (hInv1 S hS _ (hisBox S v)) rfl rfl
  have heq := diamond12_3712_twoDimBoxShift_eq W₁ W₂ hX0 hX1
  dsimp only [W₁, W₂] at heq
  have hsum0 : ∑ _i : Fin 12, boxValGen a b (1 : Fin 3) = 0 := by simp [boxValGen]
  rw [hsum0, zero_sub] at heq
  simp only [hP0, ↓reduceIte] at heq
  by_contra hnot
  simp only [hnot, ↓reduceIte] at heq
  norm_num at heq

end BoxShiftImpossibility

/-! ### Part 3: Exact Level-9 `DynBlockOpSwap` Unreachability on `k = 10, {2, 7, 10}` & `k = 12, {3, 7, 12}` -/

section DynBlockUnreachability

variable {k : ℕ}

/-- Number of wires with `mask i = true`. -/
private def maskTrueCard (mask : Fin k → Bool) : ℕ :=
  (Finset.univ.filter (fun i => mask i = true)).card

/-- Union of all active block supports in `act`. -/
private def actCover : List (Finset (Fin k) × BlockOpKind) → Finset (Fin k)
  | [] => ∅
  | p :: rest => p.1 ∪ actCover rest

/-- Sum of block sizes in `act`. -/
private def actSizeSum : List (Finset (Fin k) × BlockOpKind) → ℕ
  | [] => 0
  | p :: rest => p.1.card + actSizeSum rest

/-- Signed block-operator `E1` delta (`+S.card` for `leftFact`, `-S.card` for `rightFact`, `0` else). -/
private def blockDeltaE1 : Finset (Fin k) × BlockOpKind → ℤ
  | (S, .leftFact)  => (S.card : ℤ)
  | (S, .rightFact) => -(S.card : ℤ)
  | _               => 0

private def actDeltaE1 : List (Finset (Fin k) × BlockOpKind) → ℤ
  | [] => 0
  | p :: rest => blockDeltaE1 p + actDeltaE1 rest

/-- Active block contribution to `W`-side `B₂` wire count (`leftFact` and `proj2`). -/
private def blockW1 : Finset (Fin k) × BlockOpKind → ℕ
  | (S, .leftFact) => S.card
  | (S, .proj2)    => S.card
  | _              => 0

private def actW1Sum : List (Finset (Fin k) × BlockOpKind) → ℕ
  | [] => 0
  | p :: rest => blockW1 p + actW1Sum rest

/-- Sum of `leftFact` block sizes. -/
private def actLSum : List (Finset (Fin k) × BlockOpKind) → ℕ
  | [] => 0
  | (S, .leftFact) :: rest => S.card + actLSum rest
  | _ :: rest => actLSum rest

/-- Sum of `rightFact` block sizes. -/
private def actRSum : List (Finset (Fin k) × BlockOpKind) → ℕ
  | [] => 0
  | (S, .rightFact) :: rest => S.card + actRSum rest
  | _ :: rest => actRSum rest

/-- Sum of `proj1`/`leftFact` block sizes. -/
private def actP1Sum : List (Finset (Fin k) × BlockOpKind) → ℕ
  | [] => 0
  | (S, .proj1) :: rest    => S.card + actP1Sum rest
  | (S, .leftFact) :: rest => S.card + actP1Sum rest
  | _ :: rest              => actP1Sum rest

/-- Sum of `proj2`/`rightFact` block sizes. -/
private def actP2Sum : List (Finset (Fin k) × BlockOpKind) → ℕ
  | [] => 0
  | (S, .proj2) :: rest     => S.card + actP2Sum rest
  | (S, .rightFact) :: rest => S.card + actP2Sum rest
  | _ :: rest               => actP2Sum rest

/-- Sum of `(p.1.filter (mask = true)).card` across active blocks. -/
private def actMaskTrueSum (mask : Fin k → Bool) : List (Finset (Fin k) × BlockOpKind) → ℕ
  | [] => 0
  | p :: rest => (p.1.filter (fun i => mask i = true)).card + actMaskTrueSum mask rest

/-- Free wires with `mask = true`. -/
private def freeTrueCard (st : DynBlockOpState (Fin k)) : ℕ :=
  ((Finset.univ \ actCover st.active).filter (fun i => st.mask i = true)).card

/-- Net `E1` charge of a `DynBlockOpState (Fin k)`. -/
private def dynE1 (st : DynBlockOpState (Fin k)) : ℤ :=
  (maskTrueCard st.mask : ℤ) - (if st.sK then (k : ℤ) else 0) + actDeltaE1 st.active

/-- Total `W`-side `B₂` wire count (`freeTrue + actW1Sum`). -/
private def dynSumW1 (st : DynBlockOpState (Fin k)) : ℕ :=
  freeTrueCard st + actW1Sum st.active

/-- Nonnegative `K`-deficit `D = sum_w1 - E1`. -/
private def dynD (st : DynBlockOpState (Fin k)) : ℤ :=
  (dynSumW1 st : ℤ) - dynE1 st

/-- Structural well-formedness invariant of `DynBlockOpSwapStep ℱ`. -/
private structure DynWF (ℱ : Finset (Finset (Fin k))) (st : DynBlockOpState (Fin k)) : Prop where
  disj : st.active.Pairwise (fun p q => Disjoint p.1 q.1)
  noFree : ∀ p ∈ st.active, p.2 ≠ .free
  factMem : ∀ p ∈ st.active, (p.2 = .leftFact ∨ p.2 = .rightFact) → p.1 ∈ ℱ
  constMask : ∀ p ∈ st.active, (∀ i ∈ p.1, st.mask i = false) ∨ (∀ i ∈ p.1, st.mask i = true)
  p1False : st.sK = false → ∀ p ∈ st.active, (p.2 = .proj1 ∨ p.2 = .leftFact) →
    ∀ i ∈ p.1, st.mask i = false
  p2True : st.sK = true → ∀ p ∈ st.active, (p.2 = .proj2 ∨ p.2 = .rightFact) →
    ∀ i ∈ p.1, st.mask i = true

private lemma mem_actCover_iff {S : Fin k} {act : List (Finset (Fin k) × BlockOpKind)} :
    S ∈ actCover act ↔ ∃ p ∈ act, S ∈ p.1 := by
  induction act with
  | nil => simp [actCover]
  | cons a rest ih => simp [actCover, ih]

private lemma disjoint_actCover_of_activeDisjoint {S : Finset (Fin k)}
    {act : List (Finset (Fin k) × BlockOpKind)} (h : ActiveDisjointFrom S act) :
    Disjoint S (actCover act) := by
  rw [Finset.disjoint_left]
  intro i hiS hiC
  rcases mem_actCover_iff.mp hiC with ⟨p, hp, hip⟩
  exact Finset.disjoint_left.mp (h p hp) hiS hip

private lemma actCover_card {act : List (Finset (Fin k) × BlockOpKind)}
    (h : act.Pairwise (fun p q => Disjoint p.1 q.1)) :
    (actCover act).card = actSizeSum act := by
  induction act with
  | nil => rfl
  | cons a rest ih =>
    rw [List.pairwise_cons] at h
    have hdisj : Disjoint a.1 (actCover rest) :=
      disjoint_actCover_of_activeDisjoint (fun p hp => h.1 p hp)
    simp only [actCover, actSizeSum, Finset.card_union_of_disjoint hdisj, ih h.2]

private lemma actCover_filter_card (mask : Fin k → Bool)
    {act : List (Finset (Fin k) × BlockOpKind)}
    (h : act.Pairwise (fun p q => Disjoint p.1 q.1)) :
    ((actCover act).filter (fun i => mask i = true)).card = actMaskTrueSum mask act := by
  induction act with
  | nil => simp [actCover, actMaskTrueSum]
  | cons a rest ih =>
    rw [List.pairwise_cons] at h
    have hdisj : Disjoint a.1 (actCover rest) :=
      disjoint_actCover_of_activeDisjoint (fun p hp => h.1 p hp)
    have hdisjF : Disjoint (a.1.filter (fun i => mask i = true))
        ((actCover rest).filter (fun i => mask i = true)) :=
      Finset.disjoint_filter_filter hdisj
    simp only [actCover, actMaskTrueSum, Finset.filter_union,
      Finset.card_union_of_disjoint hdisjF, ih h.2]

private lemma maskTrueCard_eq_free_add_act (st : DynBlockOpState (Fin k))
    (hdisj : st.active.Pairwise (fun p q => Disjoint p.1 q.1)) :
    maskTrueCard st.mask = freeTrueCard st + actMaskTrueSum st.mask st.active := by
  unfold maskTrueCard freeTrueCard
  rw [← actCover_filter_card st.mask hdisj]
  have hunion : (Finset.univ \ actCover st.active) ∪ actCover st.active = Finset.univ :=
    Finset.sdiff_union_of_subset (Finset.subset_univ _)
  have hdisjU : Disjoint ((Finset.univ \ actCover st.active).filter (fun i => st.mask i = true))
      ((actCover st.active).filter (fun i => st.mask i = true)) :=
    Finset.disjoint_filter_filter disjoint_sdiff_self_left
  rw [← Finset.card_union_of_disjoint hdisjU, ← Finset.filter_union, hunion]

private lemma actW1Sum_le_actSizeSum (act : List (Finset (Fin k) × BlockOpKind)) :
    actW1Sum act ≤ actSizeSum act := by
  induction act with
  | nil => exact le_rfl
  | cons p rest ih =>
    rcases p with ⟨S, kd⟩
    cases kd <;> simp only [actW1Sum, blockW1, actSizeSum] <;> omega

private lemma actLSum_le_actP1Sum (act : List (Finset (Fin k) × BlockOpKind)) :
    actLSum act ≤ actP1Sum act := by
  induction act with
  | nil => exact le_rfl
  | cons p rest ih =>
    rcases p with ⟨S, kd⟩
    cases kd <;> simp only [actLSum, actP1Sum] <;> omega

private lemma actRSum_le_actP2Sum (act : List (Finset (Fin k) × BlockOpKind)) :
    actRSum act ≤ actP2Sum act := by
  induction act with
  | nil => exact le_rfl
  | cons p rest ih =>
    rcases p with ⟨S, kd⟩
    cases kd <;> simp only [actRSum, actP2Sum] <;> omega

private lemma actDeltaE1_eq_sub (act : List (Finset (Fin k) × BlockOpKind)) :
    actDeltaE1 act = (actLSum act : ℤ) - (actRSum act : ℤ) := by
  induction act with
  | nil => simp [actDeltaE1, actLSum, actRSum]
  | cons p rest ih =>
    rcases p with ⟨S, kd⟩
    cases kd <;> simp only [actDeltaE1, blockDeltaE1, actLSum, actRSum, ih, Nat.cast_add] <;> ring

private lemma actP1Sum_add_actP2Sum {act : List (Finset (Fin k) × BlockOpKind)}
    (hNoFree : ∀ p ∈ act, p.2 ≠ .free) :
    actP1Sum act + actP2Sum act = actSizeSum act := by
  induction act with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨S, kd⟩
    have hne : kd ≠ .free := hNoFree (S, kd) List.mem_cons_self
    have ih' := ih (fun q hq => hNoFree q (List.mem_cons_of_mem _ hq))
    cases kd with
    | free => exact absurd rfl hne
    | proj1 => simp only [actP1Sum, actP2Sum, actSizeSum]; omega
    | proj2 => simp only [actP1Sum, actP2Sum, actSizeSum]; omega
    | leftFact => simp only [actP1Sum, actP2Sum, actSizeSum]; omega
    | rightFact => simp only [actP1Sum, actP2Sum, actSizeSum]; omega

private lemma actSizeSum_le_k {act : List (Finset (Fin k) × BlockOpKind)}
    (hdisj : act.Pairwise (fun p q => Disjoint p.1 q.1)) :
    actSizeSum act ≤ k := by
  rw [← actCover_card hdisj]
  calc (actCover act).card ≤ (Finset.univ : Finset (Fin k)).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = k := Fintype.card_fin k

private lemma freeTrue_add_actSizeSum_le_k (st : DynBlockOpState (Fin k))
    (hdisj : st.active.Pairwise (fun p q => Disjoint p.1 q.1)) :
    freeTrueCard st + actSizeSum st.active ≤ k := by
  rw [← actCover_card hdisj]
  unfold freeTrueCard
  have hle : ((Finset.univ \ actCover st.active).filter (fun i => st.mask i = true)).card ≤
      (Finset.univ \ actCover st.active).card := Finset.card_filter_le _ _
  have hsum : (Finset.univ \ actCover st.active).card + (actCover st.active).card = k := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  omega

private lemma dynSumW1_le_k (st : DynBlockOpState (Fin k))
    (hdisj : st.active.Pairwise (fun p q => Disjoint p.1 q.1)) :
    dynSumW1 st ≤ k := by
  have h1 := freeTrue_add_actSizeSum_le_k st hdisj
  have h2 := actW1Sum_le_actSizeSum st.active
  unfold dynSumW1
  omega

private lemma dynD_nonneg {ℱ : Finset (Finset (Fin k))} {st : DynBlockOpState (Fin k)}
    (hwf : DynWF ℱ st) : 0 ≤ dynD st := by
  unfold dynD dynSumW1 dynE1
  rw [maskTrueCard_eq_free_add_act st hwf.disj]
  cases hsK : st.sK
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, Nat.cast_add]
    have hact : ∀ (l : List (Finset (Fin k) × BlockOpKind)),
        (∀ p ∈ l, p.2 ≠ .free) →
        (∀ p ∈ l, (∀ i ∈ p.1, st.mask i = false) ∨ (∀ i ∈ p.1, st.mask i = true)) →
        (∀ p ∈ l, (p.2 = .proj1 ∨ p.2 = .leftFact) → ∀ i ∈ p.1, st.mask i = false) →
        (actMaskTrueSum st.mask l : ℤ) + actDeltaE1 l ≤ (actW1Sum l : ℤ) := by
      intro l hnf hcm hp1
      induction l with
      | nil => simp [actMaskTrueSum, actDeltaE1, actW1Sum]
      | cons p rest ih =>
        rcases p with ⟨S, kd⟩
        have h1 := hnf (S, kd) List.mem_cons_self
        have h2 := hcm (S, kd) List.mem_cons_self
        have h3 := hp1 (S, kd) List.mem_cons_self
        have ihr := ih (fun q hq => hnf q (List.mem_cons_of_mem _ hq))
          (fun q hq => hcm q (List.mem_cons_of_mem _ hq))
          (fun q hq => hp1 q (List.mem_cons_of_mem _ hq))
        have hfilt_le : (S.filter (fun i => st.mask i = true)).card ≤ S.card :=
          Finset.card_filter_le _ _
        cases kd with
        | free => exact absurd rfl h1
        | proj1 =>
          have h0 : (S.filter (fun i => st.mask i = true)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i hi; simp [h3 (Or.inl rfl) i hi]
          simp only [actMaskTrueSum, actDeltaE1, blockDeltaE1, actW1Sum, blockW1, h0, Nat.cast_add]; omega
        | leftFact =>
          have h0 : (S.filter (fun i => st.mask i = true)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i hi; simp [h3 (Or.inr rfl) i hi]
          simp only [actMaskTrueSum, actDeltaE1, blockDeltaE1, actW1Sum, blockW1, h0, Nat.cast_add]; omega
        | proj2 =>
          simp only [actMaskTrueSum, actDeltaE1, blockDeltaE1, actW1Sum, blockW1, Nat.cast_add]; omega
        | rightFact =>
          simp only [actMaskTrueSum, actDeltaE1, blockDeltaE1, actW1Sum, blockW1, Nat.cast_add]; omega
    have hb := hact st.active hwf.noFree hwf.constMask (hwf.p1False hsK)
    omega
  · simp only [↓reduceIte, Nat.cast_add]
    have hact : ∀ (l : List (Finset (Fin k) × BlockOpKind)),
        (∀ p ∈ l, p.2 ≠ .free) →
        (∀ p ∈ l, (p.2 = .proj2 ∨ p.2 = .rightFact) → ∀ i ∈ p.1, st.mask i = true) →
        (actMaskTrueSum st.mask l : ℤ) + actDeltaE1 l - (actW1Sum l : ℤ) ≤ (actSizeSum l : ℤ) := by
      intro l hnf hp2
      induction l with
      | nil => simp [actMaskTrueSum, actDeltaE1, actW1Sum, actSizeSum]
      | cons p rest ih =>
        rcases p with ⟨S, kd⟩
        have h1 := hnf (S, kd) List.mem_cons_self
        have h3 := hp2 (S, kd) List.mem_cons_self
        have ihr := ih (fun q hq => hnf q (List.mem_cons_of_mem _ hq))
          (fun q hq => hp2 q (List.mem_cons_of_mem _ hq))
        have hfilt_le : (S.filter (fun i => st.mask i = true)).card ≤ S.card :=
          Finset.card_filter_le _ _
        cases kd with
        | free => exact absurd rfl h1
        | proj1 =>
          simp only [actMaskTrueSum, actDeltaE1, blockDeltaE1, actW1Sum, blockW1, actSizeSum, Nat.cast_add]; omega
        | leftFact =>
          simp only [actMaskTrueSum, actDeltaE1, blockDeltaE1, actW1Sum, blockW1, actSizeSum, Nat.cast_add]; omega
        | proj2 =>
          have hall : (S.filter (fun i => st.mask i = true)).card = S.card := by
            rw [Finset.filter_true_of_mem (fun i hi => h3 (Or.inl rfl) i hi)]
          simp only [actMaskTrueSum, actDeltaE1, blockDeltaE1, actW1Sum, blockW1, actSizeSum, hall, Nat.cast_add]; omega
        | rightFact =>
          have hall : (S.filter (fun i => st.mask i = true)).card = S.card := by
            rw [Finset.filter_true_of_mem (fun i hi => h3 (Or.inr rfl) i hi)]
          simp only [actMaskTrueSum, actDeltaE1, blockDeltaE1, actW1Sum, blockW1, actSizeSum, hall, Nat.cast_add]; omega
    have hb := hact st.active hwf.noFree (hwf.p2True hsK)
    have hsz := actSizeSum_le_k hwf.disj
    omega

private lemma actCover_swapAdj (pre rest : List (Finset (Fin k) × BlockOpKind))
    (S T : Finset (Fin k)) (k₁ k₂ : BlockOpKind) :
    actCover (pre ++ (S, k₁) :: (T, k₂) :: rest) =
    actCover (pre ++ (T, k₂) :: (S, k₁) :: rest) := by
  induction pre with
  | nil => simp [actCover, Finset.union_left_comm]
  | cons p ps ih => simp [actCover, ih]

private lemma actDeltaE1_swapAdj (pre rest : List (Finset (Fin k) × BlockOpKind))
    (S T : Finset (Fin k)) (k₁ k₂ : BlockOpKind) :
    actDeltaE1 (pre ++ (S, k₁) :: (T, k₂) :: rest) =
    actDeltaE1 (pre ++ (T, k₂) :: (S, k₁) :: rest) := by
  induction pre with
  | nil => simp [actDeltaE1]; ring
  | cons p ps ih => simp [actDeltaE1, ih]

private lemma actW1Sum_swapAdj (pre rest : List (Finset (Fin k) × BlockOpKind))
    (S T : Finset (Fin k)) (k₁ k₂ : BlockOpKind) :
    actW1Sum (pre ++ (S, k₁) :: (T, k₂) :: rest) =
    actW1Sum (pre ++ (T, k₂) :: (S, k₁) :: rest) := by
  induction pre with
  | nil => simp [actW1Sum]; omega
  | cons p ps ih => simp [actW1Sum, ih]

private lemma pairwise_swapAdj {α : Type*} {R : α → α → Prop}
    (hSym : ∀ x y, R x y → R y x)
    (pre rest : List α) (a b : α)
    (hp : (pre ++ a :: b :: rest).Pairwise R) :
    (pre ++ b :: a :: rest).Pairwise R := by
  induction pre with
  | nil =>
    rw [List.nil_append] at hp ⊢
    rw [List.pairwise_cons] at hp ⊢
    rcases hp with ⟨ha, hbr⟩
    rw [List.pairwise_cons] at hbr
    rcases hbr with ⟨hb, hr⟩
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_, hr⟩⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact hSym _ b (ha b List.mem_cons_self)
      · exact hb x hxr
    · intro x hxr
      exact ha x (List.mem_cons_of_mem b hxr)
  | cons p ps ih =>
    rw [List.cons_append] at hp ⊢
    rw [List.pairwise_cons] at hp ⊢
    refine ⟨?_, ih hp.2⟩
    intro x hx
    apply hp.1 x
    simp only [List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with hps | rfl | rfl | hr
    · exact Or.inl hps
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr hr))

/-- Preservation of `DynWF ℱ` under every constructor of `DynBlockOpSwapStep ℱ`. -/
private lemma dynWF_step {ℱ : Finset (Finset (Fin k))}
    {st₁ st₂ : DynBlockOpState (Fin k)}
    (hwf : DynWF ℱ st₁) (hstep : DynBlockOpSwapStep ℱ st₁ st₂) :
    DynWF ℱ st₂ := by
  cases hstep with
  | swapK12 sW act =>
    exact ⟨hwf.disj, hwf.noFree, hwf.factMem,
      fun p _ => Or.inr (fun _ _ => rfl),
      fun h => Bool.noConfusion h,
      fun _ _ _ _ _ _ => rfl⟩
  | swapK21 sW act =>
    exact ⟨hwf.disj, hwf.noFree, hwf.factMem,
      fun p _ => Or.inl (fun _ _ => rfl),
      fun _ _ _ _ _ _ => rfl,
      fun h => Bool.noConfusion h⟩
  | swapAdj sK sW mask pre S T k₁ k₂ rest hdisjST =>
    have hmem : ∀ p, p ∈ pre ++ (T, k₂) :: (S, k₁) :: rest ↔
        p ∈ pre ++ (S, k₁) :: (T, k₂) :: rest := by
      intro p; simp only [List.mem_append, List.mem_cons]; tauto
    exact ⟨pairwise_swapAdj (fun _ _ h => h.symm) pre rest _ _ hwf.disj,
      fun p hp => hwf.noFree p ((hmem p).mp hp),
      fun p hp => hwf.factMem p ((hmem p).mp hp),
      fun p hp => hwf.constMask p ((hmem p).mp hp),
      fun hs p hp => hwf.p1False hs p ((hmem p).mp hp),
      fun hs p hp => hwf.p2True hs p ((hmem p).mp hp)⟩
  | swapSet sK sW mask act S hS hdisj hmask =>
    have hnot : ∀ p ∈ act, ∀ i ∈ p.1, i ∉ S := fun p hp i hip hiS =>
      Finset.disjoint_left.mp (hdisj p hp) hiS hip
    have hmeq : ∀ p ∈ act, ∀ i ∈ p.1, (if i ∈ S then !sW else mask i) = mask i :=
      fun p hp i hip => by simp [hnot p hp i hip]
    exact ⟨hwf.disj, hwf.noFree, hwf.factMem,
      fun p hp => by
        rcases hwf.constMask p hp with hf | ht
        · exact Or.inl (fun i hi => by dsimp only; rw [hmeq p hp i hi]; exact hf i hi)
        · exact Or.inr (fun i hi => by dsimp only; rw [hmeq p hp i hi]; exact ht i hi),
      fun hs p hp hk i hi => by dsimp only; rw [hmeq p hp i hi]; exact hwf.p1False hs p hp hk i hi,
      fun hs p hp hk i hi => by dsimp only; rw [hmeq p hp i hi]; exact hwf.p2True hs p hp hk i hi⟩
  | insProj1 sK sW mask act S hdisj hmask =>
    refine ⟨List.pairwise_cons.mpr ⟨fun p hp => hdisj p hp, hwf.disj⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hpr
      · intro h; cases h
      · exact hwf.noFree p hpr
    · intro p hp hk; rcases List.mem_cons.mp hp with rfl | hpr
      · rcases hk with h | h <;> cases h
      · exact hwf.factMem p hpr hk
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hpr
      · exact Or.inl hmask
      · exact hwf.constMask p hpr
    · intro hs p hp hk; rcases List.mem_cons.mp hp with rfl | hpr
      · exact hmask
      · exact hwf.p1False hs p hpr hk
    · intro hs p hp hk; rcases List.mem_cons.mp hp with rfl | hpr
      · rcases hk with h | h <;> cases h
      · exact hwf.p2True hs p hpr hk
  | remProj1 sK sW mask act S hdisj hmask =>
    exact ⟨(List.pairwise_cons.mp hwf.disj).2,
      fun p hp => hwf.noFree p (List.mem_cons_of_mem _ hp),
      fun p hp => hwf.factMem p (List.mem_cons_of_mem _ hp),
      fun p hp => hwf.constMask p (List.mem_cons_of_mem _ hp),
      fun hs p hp => hwf.p1False hs p (List.mem_cons_of_mem _ hp),
      fun hs p hp => hwf.p2True hs p (List.mem_cons_of_mem _ hp)⟩
  | insProj2 sK sW mask act S hdisj hmask =>
    refine ⟨List.pairwise_cons.mpr ⟨fun p hp => hdisj p hp, hwf.disj⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hpr
      · intro h; cases h
      · exact hwf.noFree p hpr
    · intro p hp hk; rcases List.mem_cons.mp hp with rfl | hpr
      · rcases hk with h | h <;> cases h
      · exact hwf.factMem p hpr hk
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hpr
      · exact Or.inr hmask
      · exact hwf.constMask p hpr
    · intro hs p hp hk; rcases List.mem_cons.mp hp with rfl | hpr
      · rcases hk with h | h <;> cases h
      · exact hwf.p1False hs p hpr hk
    · intro hs p hp hk; rcases List.mem_cons.mp hp with rfl | hpr
      · exact hmask
      · exact hwf.p2True hs p hpr hk
  | remProj2 sK sW mask act S hdisj hmask =>
    exact ⟨(List.pairwise_cons.mp hwf.disj).2,
      fun p hp => hwf.noFree p (List.mem_cons_of_mem _ hp),
      fun p hp => hwf.factMem p (List.mem_cons_of_mem _ hp),
      fun p hp => hwf.constMask p (List.mem_cons_of_mem _ hp),
      fun hs p hp => hwf.p1False hs p (List.mem_cons_of_mem _ hp),
      fun hs p hp => hwf.p2True hs p (List.mem_cons_of_mem _ hp)⟩
  | swapP1L sK mask act S hS hdisj =>
    refine ⟨List.pairwise_cons.mpr ⟨fun p hp => hdisj p hp, (List.pairwise_cons.mp hwf.disj).2⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hpr
      · intro h; cases h
      · exact hwf.noFree p (List.mem_cons_of_mem _ hpr)
    · intro p hp hk; rcases List.mem_cons.mp hp with rfl | hpr
      · exact hS
      · exact hwf.factMem p (List.mem_cons_of_mem _ hpr) hk
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hpr
      · exact hwf.constMask (S, .proj1) List.mem_cons_self
      · exact hwf.constMask p (List.mem_cons_of_mem _ hpr)
    · intro hs p hp hk; rcases List.mem_cons.mp hp with rfl | hpr
      · exact hwf.p1False hs (S, .proj1) List.mem_cons_self (Or.inl rfl)
      · exact hwf.p1False hs p (List.mem_cons_of_mem _ hpr) hk
    · intro hs p hp hk; rcases List.mem_cons.mp hp with rfl | hpr
      · rcases hk with h | h <;> cases h
      · exact hwf.p2True hs p (List.mem_cons_of_mem _ hpr) hk
  | swapLP1 sK mask act S hS hdisj =>
    refine ⟨List.pairwise_cons.mpr ⟨fun p hp => hdisj p hp, (List.pairwise_cons.mp hwf.disj).2⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hpr
      · intro h; cases h
      · exact hwf.noFree p (List.mem_cons_of_mem _ hpr)
    · intro p hp hk; rcases List.mem_cons.mp hp with rfl | hpr
      · rcases hk with h | h <;> cases h
      · exact hwf.factMem p (List.mem_cons_of_mem _ hpr) hk
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hpr
      · exact hwf.constMask (S, .leftFact) List.mem_cons_self
      · exact hwf.constMask p (List.mem_cons_of_mem _ hpr)
    · intro hs p hp hk; rcases List.mem_cons.mp hp with rfl | hpr
      · exact hwf.p1False hs (S, .leftFact) List.mem_cons_self (Or.inr rfl)
      · exact hwf.p1False hs p (List.mem_cons_of_mem _ hpr) hk
    · intro hs p hp hk; rcases List.mem_cons.mp hp with rfl | hpr
      · rcases hk with h | h <;> cases h
      · exact hwf.p2True hs p (List.mem_cons_of_mem _ hpr) hk
  | swapQ2R sK mask act S hS hdisj =>
    refine ⟨List.pairwise_cons.mpr ⟨fun p hp => hdisj p hp, (List.pairwise_cons.mp hwf.disj).2⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hpr
      · intro h; cases h
      · exact hwf.noFree p (List.mem_cons_of_mem _ hpr)
    · intro p hp hk; rcases List.mem_cons.mp hp with rfl | hpr
      · exact hS
      · exact hwf.factMem p (List.mem_cons_of_mem _ hpr) hk
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hpr
      · exact hwf.constMask (S, .proj2) List.mem_cons_self
      · exact hwf.constMask p (List.mem_cons_of_mem _ hpr)
    · intro hs p hp hk; rcases List.mem_cons.mp hp with rfl | hpr
      · rcases hk with h | h <;> cases h
      · exact hwf.p1False hs p (List.mem_cons_of_mem _ hpr) hk
    · intro hs p hp hk; rcases List.mem_cons.mp hp with rfl | hpr
      · exact hwf.p2True hs (S, .proj2) List.mem_cons_self (Or.inl rfl)
      · exact hwf.p2True hs p (List.mem_cons_of_mem _ hpr) hk
  | swapRQ2 sK mask act S hS hdisj =>
    refine ⟨List.pairwise_cons.mpr ⟨fun p hp => hdisj p hp, (List.pairwise_cons.mp hwf.disj).2⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hpr
      · intro h; cases h
      · exact hwf.noFree p (List.mem_cons_of_mem _ hpr)
    · intro p hp hk; rcases List.mem_cons.mp hp with rfl | hpr
      · rcases hk with h | h <;> cases h
      · exact hwf.factMem p (List.mem_cons_of_mem _ hpr) hk
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hpr
      · exact hwf.constMask (S, .rightFact) List.mem_cons_self
      · exact hwf.constMask p (List.mem_cons_of_mem _ hpr)
    · intro hs p hp hk; rcases List.mem_cons.mp hp with rfl | hpr
      · rcases hk with h | h <;> cases h
      · exact hwf.p1False hs p (List.mem_cons_of_mem _ hpr) hk
    · intro hs p hp hk; rcases List.mem_cons.mp hp with rfl | hpr
      · exact hwf.p2True hs (S, .rightFact) List.mem_cons_self (Or.inr rfl)
      · exact hwf.p2True hs p (List.mem_cons_of_mem _ hpr) hk

/-- Helper: if `ActiveDisjointFrom Finset.univ rest`, every block in `rest` is `∅`, so `actDeltaE1 = 0`. -/
private lemma actDeltaE1_eq_zero_of_disj_univ {rest : List (Finset (Fin k) × BlockOpKind)}
    (h : ActiveDisjointFrom (Finset.univ : Finset (Fin k)) rest) :
    actDeltaE1 rest = 0 := by
  induction rest with
  | nil => rfl
  | cons p ps ih =>
    have h0 : p.1 = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (h p List.mem_cons_self) |>.symm.trans
      (Finset.univ_inter p.1) |>.symm
    have hcard : p.1.card = 0 := by rw [h0]; rfl
    have hb : blockDeltaE1 p = 0 := by
      rcases p with ⟨S, kd⟩; cases kd <;> simp [blockDeltaE1, hcard]
    simp only [actDeltaE1, hb, zero_add]
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- Helper: abstract step summary for `(sW, E1, D)` under ANY `DynBlockOpSwapStep ℱ`. -/
private inductive DynSummary (k : ℕ) (ℱ : Finset (Finset (Fin k)))
    (st₁ st₂ : DynBlockOpState (Fin k)) : Prop where
  | noop : st₂.sW = st₁.sW → dynE1 st₂ = dynE1 st₁ → dynD st₂ = dynD st₁ →
      DynSummary k ℱ st₁ st₂
  | swapUp (S : Finset (Fin k)) : S ∈ ℱ → st₁.sW = false → st₂.sW = true →
      dynE1 st₂ = dynE1 st₁ + (S.card : ℤ) → dynD st₂ = dynD st₁ →
      dynE1 st₁ + dynD st₁ + (S.card : ℤ) ≤ (k : ℤ) →
      (S.card = k → dynE1 st₁ = -(k : ℤ) ∨ dynE1 st₁ = 0 ∨ dynE1 st₁ = (k : ℤ)) →
      DynSummary k ℱ st₁ st₂
  | swapDown (S : Finset (Fin k)) : S ∈ ℱ → st₁.sW = true → st₂.sW = false →
      dynE1 st₂ = dynE1 st₁ - (S.card : ℤ) → dynD st₂ = dynD st₁ →
      (S.card : ℤ) ≤ dynE1 st₁ + dynD st₁ →
      (S.card = k → dynE1 st₁ = -(k : ℤ) ∨ dynE1 st₁ = 0 ∨ dynE1 st₁ = (k : ℤ)) →
      DynSummary k ℱ st₁ st₂
  | swapK12 (sL sR : ℕ) : st₂.sW = st₁.sW → dynE1 st₂ = dynE1 st₁ →
      (∃ L : List (Finset (Fin k)), (∀ S ∈ L, S ∈ ℱ) ∧ (L.map Finset.card).sum = sL) →
      (∃ R : List (Finset (Fin k)), (∀ S ∈ R, S ∈ ℱ) ∧ (R.map Finset.card).sum = sR) →
      dynE1 st₁ = (sL : ℤ) - (sR : ℤ) →
      (sR : ℤ) ≤ dynD st₁ →
      dynD st₁ ≤ dynD st₂ →
      dynD st₂ ≤ (k : ℤ) - (sL : ℤ) →
      DynSummary k ℱ st₁ st₂
  | swapK21 : st₂.sW = st₁.sW → dynE1 st₂ = dynE1 st₁ →
      0 ≤ dynD st₂ → dynD st₂ ≤ dynD st₁ →
      DynSummary k ℱ st₁ st₂

private lemma actLSum_exists_list {ℱ : Finset (Finset (Fin k))}
    {act : List (Finset (Fin k) × BlockOpKind)}
    (hmem : ∀ p ∈ act, (p.2 = .leftFact ∨ p.2 = .rightFact) → p.1 ∈ ℱ) :
    ∃ L : List (Finset (Fin k)), (∀ S ∈ L, S ∈ ℱ) ∧ (L.map Finset.card).sum = actLSum act := by
  induction act with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons p rest ih =>
    rcases ih (fun q hq => hmem q (List.mem_cons_of_mem _ hq)) with ⟨L, hL, hsum⟩
    rcases p with ⟨S, kd⟩
    cases kd with
    | leftFact =>
      refine ⟨S :: L, ?_, by simp [actLSum, hsum]⟩
      intro T hT; rcases List.mem_cons.mp hT with rfl | hTL
      · exact hmem (T, .leftFact) List.mem_cons_self (Or.inl rfl)
      · exact hL T hTL
    | free => exact ⟨L, hL, hsum⟩
    | proj1 => exact ⟨L, hL, hsum⟩
    | proj2 => exact ⟨L, hL, hsum⟩
    | rightFact => exact ⟨L, hL, hsum⟩

private lemma actRSum_exists_list {ℱ : Finset (Finset (Fin k))}
    {act : List (Finset (Fin k) × BlockOpKind)}
    (hmem : ∀ p ∈ act, (p.2 = .leftFact ∨ p.2 = .rightFact) → p.1 ∈ ℱ) :
    ∃ R : List (Finset (Fin k)), (∀ S ∈ R, S ∈ ℱ) ∧ (R.map Finset.card).sum = actRSum act := by
  induction act with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons p rest ih =>
    rcases ih (fun q hq => hmem q (List.mem_cons_of_mem _ hq)) with ⟨R, hR, hsum⟩
    rcases p with ⟨S, kd⟩
    cases kd with
    | rightFact =>
      refine ⟨S :: R, ?_, by simp [actRSum, hsum]⟩
      intro T hT; rcases List.mem_cons.mp hT with rfl | hTR
      · exact hmem (T, .rightFact) List.mem_cons_self (Or.inr rfl)
      · exact hR T hTR
    | free => exact ⟨R, hR, hsum⟩
    | proj1 => exact ⟨R, hR, hsum⟩
    | proj2 => exact ⟨R, hR, hsum⟩
    | leftFact => exact ⟨R, hR, hsum⟩

private lemma actW1_sub_delta_eq_P2 {act : List (Finset (Fin k) × BlockOpKind)} :
    (actW1Sum act : ℤ) - actDeltaE1 act = (actP2Sum act : ℤ) := by
  induction act with
  | nil => simp [actW1Sum, actDeltaE1, actP2Sum]
  | cons p rest ih =>
    rcases p with ⟨S, kd⟩
    cases kd <;> simp only [actW1Sum, blockW1, actDeltaE1, blockDeltaE1, actP2Sum, Nat.cast_add] <;> omega

private lemma dynStep_summary {ℱ : Finset (Finset (Fin k))}
    {st₁ st₂ : DynBlockOpState (Fin k)}
    (hwf : DynWF ℱ st₁) (hstep : DynBlockOpSwapStep ℱ st₁ st₂) :
    DynSummary k ℱ st₁ st₂ := by
  have hwf2 := dynWF_step hwf hstep
  cases hstep with
  | swapK12 sW act =>
    have hE1 : dynE1 ⟨false, sW, fun _ => false, act⟩ = actDeltaE1 act := by
      simp [dynE1, maskTrueCard]
    have hE2 : dynE1 ⟨true, sW, fun _ => true, act⟩ = actDeltaE1 act := by
      simp [dynE1, maskTrueCard, Fintype.card_fin]
    have hD1 : dynD ⟨false, sW, fun _ => false, act⟩ = (actP2Sum act : ℤ) := by
      unfold dynD dynSumW1 freeTrueCard
      rw [hE1]
      have hf : ((Finset.univ \ actCover act).filter (fun _ : Fin k => (false : Bool) = true)).card = 0 := by
        simp
      rw [hf, zero_add]
      exact actW1_sub_delta_eq_P2
    have hD2 : dynD ⟨true, sW, fun _ => true, act⟩ = (k : ℤ) - (actP1Sum act : ℤ) := by
      unfold dynD dynSumW1 freeTrueCard
      rw [hE2]
      have hf : ((Finset.univ \ actCover act).filter (fun _ : Fin k => (true : Bool) = true)).card =
          k - actSizeSum act := by
        simp only [Finset.filter_true, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin, actCover_card hwf.disj]
      rw [hf]
      have hsz := actSizeSum_le_k hwf.disj
      have hp12 := actP1Sum_add_actP2Sum hwf.noFree
      have hw := actW1_sub_delta_eq_P2 (act := act)
      dsimp only at hsz hp12 ⊢
      omega
    refine DynSummary.swapK12 (actLSum act) (actRSum act) rfl (by rw [hE1, hE2])
      (actLSum_exists_list hwf.factMem) (actRSum_exists_list hwf.factMem) ?_ ?_ ?_ ?_
    · rw [hE1, actDeltaE1_eq_sub]
    · rw [hD1]; exact_mod_cast actRSum_le_actP2Sum act
    · rw [hD1, hD2]
      have hp12 := actP1Sum_add_actP2Sum hwf.noFree
      have hsz := actSizeSum_le_k hwf.disj
      dsimp only at hp12 hsz ⊢
      omega
    · rw [hD2]
      have hle := actLSum_le_actP1Sum act
      omega
  | swapK21 sW act =>
    have hE1 : dynE1 ⟨true, sW, fun _ => true, act⟩ = actDeltaE1 act := by
      simp [dynE1, maskTrueCard, Fintype.card_fin]
    have hE2 : dynE1 ⟨false, sW, fun _ => false, act⟩ = actDeltaE1 act := by
      simp [dynE1, maskTrueCard]
    have hD1 : dynD ⟨true, sW, fun _ => true, act⟩ = (k : ℤ) - (actP1Sum act : ℤ) := by
      unfold dynD dynSumW1 freeTrueCard
      rw [hE1]
      have hf : ((Finset.univ \ actCover act).filter (fun _ : Fin k => (true : Bool) = true)).card =
          k - actSizeSum act := by
        simp only [Finset.filter_true, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin, actCover_card hwf.disj]
      rw [hf]
      have hsz := actSizeSum_le_k hwf.disj
      have hp12 := actP1Sum_add_actP2Sum hwf.noFree
      have hw := actW1_sub_delta_eq_P2 (act := act)
      dsimp only at hsz hp12 ⊢
      omega
    have hD2 : dynD ⟨false, sW, fun _ => false, act⟩ = (actP2Sum act : ℤ) := by
      unfold dynD dynSumW1 freeTrueCard
      rw [hE2]
      have hf : ((Finset.univ \ actCover act).filter (fun _ : Fin k => (false : Bool) = true)).card = 0 := by
        simp
      rw [hf, zero_add]
      exact actW1_sub_delta_eq_P2
    refine DynSummary.swapK21 rfl (by rw [hE1, hE2]) (dynD_nonneg hwf2) ?_
    rw [hD1, hD2]
    have hp12 := actP1Sum_add_actP2Sum hwf.noFree
    have hsz := actSizeSum_le_k hwf.disj
    dsimp only at hp12 hsz ⊢
    omega
  | swapAdj sK sW mask pre S T k₁ k₂ rest hdisjST =>
    have hE : dynE1 ⟨sK, sW, mask, pre ++ (T, k₂) :: (S, k₁) :: rest⟩ =
        dynE1 ⟨sK, sW, mask, pre ++ (S, k₁) :: (T, k₂) :: rest⟩ := by
      simp only [dynE1, actDeltaE1_swapAdj]
    have hW : dynSumW1 ⟨sK, sW, mask, pre ++ (T, k₂) :: (S, k₁) :: rest⟩ =
        dynSumW1 ⟨sK, sW, mask, pre ++ (S, k₁) :: (T, k₂) :: rest⟩ := by
      simp only [dynSumW1, freeTrueCard, actCover_swapAdj, actW1Sum_swapAdj]
    exact DynSummary.noop rfl hE (by simp only [dynD, hE, hW])
  | insProj1 sK sW mask act S hdisj hmask =>
    have hE : dynE1 ⟨sK, sW, mask, (S, .proj1) :: act⟩ = dynE1 ⟨sK, sW, mask, act⟩ := by
      simp [dynE1, actDeltaE1, blockDeltaE1]
    have hft : freeTrueCard ⟨sK, sW, mask, (S, .proj1) :: act⟩ = freeTrueCard ⟨sK, sW, mask, act⟩ := by
      unfold freeTrueCard
      congr 1; ext i
      simp only [actCover, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_union, not_or]
      constructor
      · rintro ⟨⟨_, hna⟩, hm⟩; exact ⟨hna, hm⟩
      · rintro ⟨hna, hm⟩
        refine ⟨⟨fun hiS => ?_, hna⟩, hm⟩
        rw [hmask i hiS] at hm; exact absurd hm (by decide)
    have hW : dynSumW1 ⟨sK, sW, mask, (S, .proj1) :: act⟩ = dynSumW1 ⟨sK, sW, mask, act⟩ := by
      simp [dynSumW1, hft, actW1Sum, blockW1]
    exact DynSummary.noop rfl hE (by simp only [dynD, hE, hW])
  | remProj1 sK sW mask act S hdisj hmask =>
    have hE : dynE1 ⟨sK, sW, mask, act⟩ = dynE1 ⟨sK, sW, mask, (S, .proj1) :: act⟩ := by
      simp [dynE1, actDeltaE1, blockDeltaE1]
    have hft : freeTrueCard ⟨sK, sW, mask, act⟩ = freeTrueCard ⟨sK, sW, mask, (S, .proj1) :: act⟩ := by
      unfold freeTrueCard
      congr 1; ext i
      simp only [actCover, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_union, not_or]
      constructor
      · rintro ⟨hna, hm⟩
        refine ⟨⟨fun hiS => ?_, hna⟩, hm⟩
        rw [hmask i hiS] at hm; exact absurd hm (by decide)
      · rintro ⟨⟨_, hna⟩, hm⟩; exact ⟨hna, hm⟩
    have hW : dynSumW1 ⟨sK, sW, mask, act⟩ = dynSumW1 ⟨sK, sW, mask, (S, .proj1) :: act⟩ := by
      simp [dynSumW1, hft, actW1Sum, blockW1]
    exact DynSummary.noop rfl hE (by simp only [dynD, hE, hW])
  | insProj2 sK sW mask act S hdisj hmask =>
    have hE : dynE1 ⟨sK, sW, mask, (S, .proj2) :: act⟩ = dynE1 ⟨sK, sW, mask, act⟩ := by
      simp [dynE1, actDeltaE1, blockDeltaE1]
    have hsub : S ⊆ (Finset.univ \ actCover act).filter (fun i => mask i = true) := by
      intro i hiS
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, hmask i hiS⟩
      exact Finset.disjoint_left.mp (disjoint_actCover_of_activeDisjoint hdisj) hiS
    have hft : freeTrueCard ⟨sK, sW, mask, (S, .proj2) :: act⟩ + S.card =
        freeTrueCard ⟨sK, sW, mask, act⟩ := by
      unfold freeTrueCard
      have hset : (Finset.univ \ actCover ((S, .proj2) :: act)).filter (fun i => mask i = true) =
          ((Finset.univ \ actCover act).filter (fun i => mask i = true)) \ S := by
        ext i; simp only [actCover, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
          true_and, Finset.mem_union, not_or]; tauto
      rw [hset, Finset.card_sdiff_add_card_eq_card hsub]
    have hW : dynSumW1 ⟨sK, sW, mask, (S, .proj2) :: act⟩ = dynSumW1 ⟨sK, sW, mask, act⟩ := by
      simp only [dynSumW1, actW1Sum, blockW1]; omega
    exact DynSummary.noop rfl hE (by simp only [dynD, hE, hW])
  | remProj2 sK sW mask act S hdisj hmask =>
    have hE : dynE1 ⟨sK, sW, mask, act⟩ = dynE1 ⟨sK, sW, mask, (S, .proj2) :: act⟩ := by
      simp [dynE1, actDeltaE1, blockDeltaE1]
    have hsub : S ⊆ (Finset.univ \ actCover act).filter (fun i => mask i = true) := by
      intro i hiS
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, hmask i hiS⟩
      exact Finset.disjoint_left.mp (disjoint_actCover_of_activeDisjoint hdisj) hiS
    have hft : freeTrueCard ⟨sK, sW, mask, (S, .proj2) :: act⟩ + S.card =
        freeTrueCard ⟨sK, sW, mask, act⟩ := by
      unfold freeTrueCard
      have hset : (Finset.univ \ actCover ((S, .proj2) :: act)).filter (fun i => mask i = true) =
          ((Finset.univ \ actCover act).filter (fun i => mask i = true)) \ S := by
        ext i; simp only [actCover, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
          true_and, Finset.mem_union, not_or]; tauto
      rw [hset, Finset.card_sdiff_add_card_eq_card hsub]
    have hW : dynSumW1 ⟨sK, sW, mask, act⟩ = dynSumW1 ⟨sK, sW, mask, (S, .proj2) :: act⟩ := by
      simp only [dynSumW1, actW1Sum, blockW1]; omega
    exact DynSummary.noop rfl hE (by simp only [dynD, hE, hW])
  | swapSet sK sW mask act S hS hdisj hmask =>
    have hdisjC : Disjoint S (actCover act) := disjoint_actCover_of_activeDisjoint hdisj
    cases sW
    · -- sW = false → true
      have hdisjF : Disjoint S (Finset.univ.filter (fun i => mask i = true)) := by
        rw [Finset.disjoint_left]
        intro i hiS hiT
        have hm := (Finset.mem_filter.mp hiT).2
        rw [hmask i hiS] at hm; exact absurd hm (by decide)
      have hM : maskTrueCard (fun i => if i ∈ S then true else mask i) =
          maskTrueCard mask + S.card := by
        unfold maskTrueCard
        have hset : Finset.univ.filter (fun i => (if i ∈ S then true else mask i) = true) =
            S ∪ Finset.univ.filter (fun i => mask i = true) := by
          ext i; by_cases hi : i ∈ S <;> simp [hi]
        rw [hset, Finset.card_union_of_disjoint hdisjF, add_comm]
      have hdisjFT : Disjoint S ((Finset.univ \ actCover act).filter (fun i => mask i = true)) :=
        Finset.disjoint_of_subset_right (Finset.filter_subset_filter _ (Finset.subset_univ _)) hdisjF
      have hFT : freeTrueCard ⟨sK, true, fun i => if i ∈ S then true else mask i, act⟩ =
          freeTrueCard ⟨sK, false, mask, act⟩ + S.card := by
        unfold freeTrueCard
        have hset : (Finset.univ \ actCover act).filter
            (fun i => (if i ∈ S then true else mask i) = true) =
            S ∪ (Finset.univ \ actCover act).filter (fun i => mask i = true) := by
          ext i
          by_cases hi : i ∈ S
          · have hnc : i ∉ actCover act := Finset.disjoint_left.mp hdisjC hi
            simp [hi, hnc]
          · simp [hi]
        rw [hset, Finset.card_union_of_disjoint hdisjFT, add_comm]
      have hE : dynE1 ⟨sK, true, fun i => if i ∈ S then true else mask i, act⟩ =
          dynE1 ⟨sK, false, mask, act⟩ + (S.card : ℤ) := by
        unfold dynE1; rw [hM]; push_cast; ring
      have hW : dynSumW1 ⟨sK, true, fun i => if i ∈ S then true else mask i, act⟩ =
          dynSumW1 ⟨sK, false, mask, act⟩ + S.card := by
        unfold dynSumW1; dsimp only; rw [hFT]; omega
      have hD : dynD ⟨sK, true, fun i => if i ∈ S then true else mask i, act⟩ =
          dynD ⟨sK, false, mask, act⟩ := by
        unfold dynD; rw [hE, hW]; push_cast; ring
      have hle : dynE1 ⟨sK, false, mask, act⟩ + dynD ⟨sK, false, mask, act⟩ + (S.card : ℤ) ≤ (k : ℤ) := by
        have hsum : dynE1 ⟨sK, false, mask, act⟩ + dynD ⟨sK, false, mask, act⟩ =
            (dynSumW1 ⟨sK, false, mask, act⟩ : ℤ) := by unfold dynD; ring
        rw [hsum]
        have hle2 := dynSumW1_le_k ⟨sK, true, fun i => if i ∈ S then true else mask i, act⟩ hwf2.disj
        rw [hW] at hle2; omega
      refine DynSummary.swapUp S hS rfl rfl hE hD hle ?_
      intro hSk
      have hSU : S = Finset.univ := Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; exact hSk)
      subst hSU
      have hact0 := actDeltaE1_eq_zero_of_disj_univ hdisj
      have hm0 : maskTrueCard mask = 0 := by
        unfold maskTrueCard
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _; simp [hmask i (Finset.mem_univ i)]
      unfold dynE1; rw [hm0, hact0]
      cases sK <;> simp
    · -- sW = true → false
      have hsubF : S ⊆ Finset.univ.filter (fun i => mask i = true) := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmask i hi⟩
      have hM : maskTrueCard (fun i => if i ∈ S then false else mask i) + S.card =
          maskTrueCard mask := by
        unfold maskTrueCard
        have hset : Finset.univ.filter (fun i => (if i ∈ S then false else mask i) = true) =
            (Finset.univ.filter (fun i => mask i = true)) \ S := by
          ext i; by_cases hi : i ∈ S <;> simp [hi]
        rw [hset, Finset.card_sdiff_add_card_eq_card hsubF]
      have hsubFT : S ⊆ (Finset.univ \ actCover act).filter (fun i => mask i = true) := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          Finset.disjoint_left.mp hdisjC hi⟩, hmask i hi⟩
      have hFT : freeTrueCard ⟨sK, false, fun i => if i ∈ S then false else mask i, act⟩ + S.card =
          freeTrueCard ⟨sK, true, mask, act⟩ := by
        unfold freeTrueCard
        have hset : (Finset.univ \ actCover act).filter
            (fun i => (if i ∈ S then false else mask i) = true) =
            ((Finset.univ \ actCover act).filter (fun i => mask i = true)) \ S := by
          ext i; by_cases hi : i ∈ S <;> simp [hi]
        rw [hset, Finset.card_sdiff_add_card_eq_card hsubFT]
      have hE : dynE1 ⟨sK, false, fun i => if i ∈ S then false else mask i, act⟩ =
          dynE1 ⟨sK, true, mask, act⟩ - (S.card : ℤ) := by
        unfold dynE1; dsimp only; omega
      have hW : dynSumW1 ⟨sK, false, fun i => if i ∈ S then false else mask i, act⟩ + S.card =
          dynSumW1 ⟨sK, true, mask, act⟩ := by
        unfold dynSumW1; dsimp only; omega
      have hD : dynD ⟨sK, false, fun i => if i ∈ S then false else mask i, act⟩ =
          dynD ⟨sK, true, mask, act⟩ := by
        unfold dynD; omega
      have hge : (S.card : ℤ) ≤ dynE1 ⟨sK, true, mask, act⟩ + dynD ⟨sK, true, mask, act⟩ := by
        have hsum : dynE1 ⟨sK, true, mask, act⟩ + dynD ⟨sK, true, mask, act⟩ =
            (dynSumW1 ⟨sK, true, mask, act⟩ : ℤ) := by unfold dynD; ring
        rw [hsum]; omega
      refine DynSummary.swapDown S hS rfl rfl hE hD hge ?_
      intro hSk
      have hSU : S = Finset.univ := Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; exact hSk)
      subst hSU
      have hact0 := actDeltaE1_eq_zero_of_disj_univ hdisj
      have hmk : maskTrueCard mask = k := by
        unfold maskTrueCard
        rw [Finset.filter_true_of_mem (fun i _ => hmask i (Finset.mem_univ i)),
          Finset.card_univ, Fintype.card_fin]
      unfold dynE1; rw [hmk, hact0]
      cases sK <;> simp
  | swapP1L sK mask act S hS hdisj =>
    have hE : dynE1 ⟨sK, true, mask, (S, .leftFact) :: act⟩ =
        dynE1 ⟨sK, false, mask, (S, .proj1) :: act⟩ + (S.card : ℤ) := by
      simp only [dynE1, actDeltaE1, blockDeltaE1]; ring
    have hW : dynSumW1 ⟨sK, true, mask, (S, .leftFact) :: act⟩ =
        dynSumW1 ⟨sK, false, mask, (S, .proj1) :: act⟩ + S.card := by
      simp only [dynSumW1, freeTrueCard, actCover, actW1Sum, blockW1]; omega
    have hD : dynD ⟨sK, true, mask, (S, .leftFact) :: act⟩ =
        dynD ⟨sK, false, mask, (S, .proj1) :: act⟩ := by
      unfold dynD; rw [hE, hW]; push_cast; ring
    have hle : dynE1 ⟨sK, false, mask, (S, .proj1) :: act⟩ + dynD ⟨sK, false, mask, (S, .proj1) :: act⟩ +
        (S.card : ℤ) ≤ (k : ℤ) := by
      have hsum : dynE1 ⟨sK, false, mask, (S, .proj1) :: act⟩ +
          dynD ⟨sK, false, mask, (S, .proj1) :: act⟩ =
          (dynSumW1 ⟨sK, false, mask, (S, .proj1) :: act⟩ : ℤ) := by unfold dynD; ring
      rw [hsum]
      have hle2 := dynSumW1_le_k ⟨sK, true, mask, (S, .leftFact) :: act⟩ hwf2.disj
      rw [hW] at hle2; omega
    refine DynSummary.swapUp S hS rfl rfl hE hD hle ?_
    intro hSk
    have hSU : S = Finset.univ := Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; exact hSk)
    subst hSU
    have hact0 := actDeltaE1_eq_zero_of_disj_univ hdisj
    have hcm := hwf.constMask (Finset.univ, .proj1) List.mem_cons_self
    unfold dynE1; simp only [actDeltaE1, blockDeltaE1, hact0, add_zero]
    rcases hcm with hf | ht
    · have hm0 : maskTrueCard mask = 0 := by
        unfold maskTrueCard; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _; simp only [Bool.not_eq_true]; exact hf i (Finset.mem_univ i)
      rw [hm0]; cases sK <;> simp
    · have hmk : maskTrueCard mask = k := by
        unfold maskTrueCard
        rw [Finset.filter_true_of_mem (fun i _ => ht i (Finset.mem_univ i)),
          Finset.card_univ, Fintype.card_fin]
      rw [hmk]; cases sK <;> simp
  | swapLP1 sK mask act S hS hdisj =>
    have hE : dynE1 ⟨sK, false, mask, (S, .proj1) :: act⟩ =
        dynE1 ⟨sK, true, mask, (S, .leftFact) :: act⟩ - (S.card : ℤ) := by
      simp only [dynE1, actDeltaE1, blockDeltaE1]; ring
    have hW : dynSumW1 ⟨sK, false, mask, (S, .proj1) :: act⟩ + S.card =
        dynSumW1 ⟨sK, true, mask, (S, .leftFact) :: act⟩ := by
      simp only [dynSumW1, freeTrueCard, actCover, actW1Sum, blockW1]; omega
    have hD : dynD ⟨sK, false, mask, (S, .proj1) :: act⟩ =
        dynD ⟨sK, true, mask, (S, .leftFact) :: act⟩ := by
      unfold dynD; omega
    have hge : (S.card : ℤ) ≤ dynE1 ⟨sK, true, mask, (S, .leftFact) :: act⟩ +
        dynD ⟨sK, true, mask, (S, .leftFact) :: act⟩ := by
      have hsum : dynE1 ⟨sK, true, mask, (S, .leftFact) :: act⟩ +
          dynD ⟨sK, true, mask, (S, .leftFact) :: act⟩ =
          (dynSumW1 ⟨sK, true, mask, (S, .leftFact) :: act⟩ : ℤ) := by unfold dynD; ring
      rw [hsum]; omega
    refine DynSummary.swapDown S hS rfl rfl hE hD hge ?_
    intro hSk
    have hSU : S = Finset.univ := Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; exact hSk)
    subst hSU
    have hact0 := actDeltaE1_eq_zero_of_disj_univ hdisj
    have hcm := hwf.constMask (Finset.univ, .leftFact) List.mem_cons_self
    unfold dynE1; simp only [actDeltaE1, blockDeltaE1, hact0, add_zero, Finset.card_univ, Fintype.card_fin]
    cases hsK : sK
    · have hf := hwf.p1False hsK (Finset.univ, .leftFact) List.mem_cons_self (Or.inr rfl)
      have hm0 : maskTrueCard mask = 0 := by
        unfold maskTrueCard; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _; simp only [Bool.not_eq_true]; exact hf i (Finset.mem_univ i)
      rw [hm0]; simp
    · rcases hcm with hf | ht
      · have hm0 : maskTrueCard mask = 0 := by
          unfold maskTrueCard; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _; simp only [Bool.not_eq_true]; exact hf i (Finset.mem_univ i)
        rw [hm0]; simp
      · have hmk : maskTrueCard mask = k := by
          unfold maskTrueCard
          rw [Finset.filter_true_of_mem (fun i _ => ht i (Finset.mem_univ i)),
            Finset.card_univ, Fintype.card_fin]
        rw [hmk]; simp
  | swapQ2R sK mask act S hS hdisj =>
    have hE : dynE1 ⟨sK, false, mask, (S, .rightFact) :: act⟩ =
        dynE1 ⟨sK, true, mask, (S, .proj2) :: act⟩ - (S.card : ℤ) := by
      simp only [dynE1, actDeltaE1, blockDeltaE1]; ring
    have hW : dynSumW1 ⟨sK, false, mask, (S, .rightFact) :: act⟩ + S.card =
        dynSumW1 ⟨sK, true, mask, (S, .proj2) :: act⟩ := by
      simp only [dynSumW1, freeTrueCard, actCover, actW1Sum, blockW1]; omega
    have hD : dynD ⟨sK, false, mask, (S, .rightFact) :: act⟩ =
        dynD ⟨sK, true, mask, (S, .proj2) :: act⟩ := by
      unfold dynD; omega
    have hge : (S.card : ℤ) ≤ dynE1 ⟨sK, true, mask, (S, .proj2) :: act⟩ +
        dynD ⟨sK, true, mask, (S, .proj2) :: act⟩ := by
      have hsum : dynE1 ⟨sK, true, mask, (S, .proj2) :: act⟩ +
          dynD ⟨sK, true, mask, (S, .proj2) :: act⟩ =
          (dynSumW1 ⟨sK, true, mask, (S, .proj2) :: act⟩ : ℤ) := by unfold dynD; ring
      rw [hsum]; omega
    refine DynSummary.swapDown S hS rfl rfl hE hD hge ?_
    intro hSk
    have hSU : S = Finset.univ := Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; exact hSk)
    subst hSU
    have hact0 := actDeltaE1_eq_zero_of_disj_univ hdisj
    have hcm := hwf.constMask (Finset.univ, .proj2) List.mem_cons_self
    unfold dynE1; simp only [actDeltaE1, blockDeltaE1, hact0, add_zero]
    rcases hcm with hf | ht
    · have hm0 : maskTrueCard mask = 0 := by
        unfold maskTrueCard; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _; simp only [Bool.not_eq_true]; exact hf i (Finset.mem_univ i)
      rw [hm0]; cases sK <;> simp
    · have hmk : maskTrueCard mask = k := by
        unfold maskTrueCard
        rw [Finset.filter_true_of_mem (fun i _ => ht i (Finset.mem_univ i)),
          Finset.card_univ, Fintype.card_fin]
      rw [hmk]; cases sK <;> simp
  | swapRQ2 sK mask act S hS hdisj =>
    have hE : dynE1 ⟨sK, true, mask, (S, .proj2) :: act⟩ =
        dynE1 ⟨sK, false, mask, (S, .rightFact) :: act⟩ + (S.card : ℤ) := by
      simp only [dynE1, actDeltaE1, blockDeltaE1]; ring
    have hW : dynSumW1 ⟨sK, true, mask, (S, .proj2) :: act⟩ =
        dynSumW1 ⟨sK, false, mask, (S, .rightFact) :: act⟩ + S.card := by
      simp only [dynSumW1, freeTrueCard, actCover, actW1Sum, blockW1]; omega
    have hD : dynD ⟨sK, true, mask, (S, .proj2) :: act⟩ =
        dynD ⟨sK, false, mask, (S, .rightFact) :: act⟩ := by
      unfold dynD; rw [hE, hW]; push_cast; ring
    have hle : dynE1 ⟨sK, false, mask, (S, .rightFact) :: act⟩ +
        dynD ⟨sK, false, mask, (S, .rightFact) :: act⟩ + (S.card : ℤ) ≤ (k : ℤ) := by
      have hsum : dynE1 ⟨sK, false, mask, (S, .rightFact) :: act⟩ +
          dynD ⟨sK, false, mask, (S, .rightFact) :: act⟩ =
          (dynSumW1 ⟨sK, false, mask, (S, .rightFact) :: act⟩ : ℤ) := by unfold dynD; ring
      rw [hsum]
      have hle2 := dynSumW1_le_k ⟨sK, true, mask, (S, .proj2) :: act⟩ hwf2.disj
      rw [hW] at hle2; omega
    refine DynSummary.swapUp S hS rfl rfl hE hD hle ?_
    intro hSk
    have hSU : S = Finset.univ := Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; exact hSk)
    subst hSU
    have hact0 := actDeltaE1_eq_zero_of_disj_univ hdisj
    have hcm := hwf.constMask (Finset.univ, .rightFact) List.mem_cons_self
    unfold dynE1; simp only [actDeltaE1, blockDeltaE1, hact0, add_zero, Finset.card_univ, Fintype.card_fin]
    cases hsK : sK
    · rcases hcm with hf | ht
      · have hm0 : maskTrueCard mask = 0 := by
          unfold maskTrueCard; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _; simp only [Bool.not_eq_true]; exact hf i (Finset.mem_univ i)
        rw [hm0]; simp
      · have hmk : maskTrueCard mask = k := by
          unfold maskTrueCard
          rw [Finset.filter_true_of_mem (fun i _ => ht i (Finset.mem_univ i)),
            Finset.card_univ, Fintype.card_fin]
        rw [hmk]; simp
    · have ht := hwf.p2True hsK (Finset.univ, .rightFact) List.mem_cons_self (Or.inr rfl)
      have hmk : maskTrueCard mask = k := by
        unfold maskTrueCard
        rw [Finset.filter_true_of_mem (fun i _ => ht i (Finset.mem_univ i)),
          Finset.card_univ, Fintype.card_fin]
      rw [hmk]; simp

/-- Non-representability of `{1, 3, 5}` as nonnegative sums of `{2, 7, 10}`. -/
private lemma sum_2710_ne (L : List ℕ) (hL : ∀ x ∈ L, x = 2 ∨ x = 7 ∨ x = 10) :
    L.sum ≠ 1 ∧ L.sum ≠ 3 ∧ L.sum ≠ 5 := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    have ha := hL a List.mem_cons_self
    have ihr := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    rcases ha with rfl | rfl | rfl <;> simp only [List.sum_cons] <;> omega

/-- Exact closed `(sW, E1, D)` invariant blocking Level-9 `DynBlockOpSwap` on `k = 10, {2, 7, 10}`. -/
private def Inv10 (sW : Bool) (E1 D : ℤ) : Prop :=
  0 ≤ D ∧ 0 ≤ E1 + D ∧ E1 + D ≤ 10 ∧
  match sW with
  | false =>
      (E1 = -5 ∧ D ≤ 8) ∨ E1 = 0 ∨ (E1 = 5 ∧ D ≤ 5) ∨
      (E1 = 3 ∧ D = 0) ∨ (E1 = 8 ∧ D ≤ 2)
  | true =>
      (E1 = -3 ∧ D ≤ 8) ∨ (E1 = 2 ∧ D ≤ 8) ∨ (E1 = 7 ∧ D ≤ 3) ∨
      (E1 = 5 ∧ D = 0) ∨ (E1 = 10 ∧ D = 0)

private lemma inv10_up_arith (e1 d1 e2 d2 : ℤ) (s : ℕ)
    (hinv : Inv10 false e1 d1) (hD2 : 0 ≤ d2) (hW2ge : 0 ≤ e2 + d2) (hW2le : e2 + d2 ≤ 10)
    (hSc : s = 2 ∨ s = 7 ∨ s = 10) (hE : e2 = e1 + (s : ℤ)) (hD : d2 = d1)
    (hle : e1 + d1 + (s : ℤ) ≤ 10) (huniv : s = 10 → e1 = -10 ∨ e1 = 0 ∨ e1 = 10) :
    Inv10 true e2 d2 := by
  rcases hinv with ⟨hD1, hW1ge, hW1le, hc⟩
  refine ⟨hD2, hW2ge, hW2le, ?_⟩
  rcases hSc with rfl | rfl | rfl
  · rcases hc with h | h | h | h | h <;> omega
  · rcases hc with h | h | h | h | h <;> omega
  · have hu := huniv rfl
    rcases hc with h | h | h | h | h <;> omega

private lemma inv10_down_arith (e1 d1 e2 d2 : ℤ) (s : ℕ)
    (hinv : Inv10 true e1 d1) (hD2 : 0 ≤ d2) (hW2ge : 0 ≤ e2 + d2) (hW2le : e2 + d2 ≤ 10)
    (hSc : s = 2 ∨ s = 7 ∨ s = 10) (hE : e2 = e1 - (s : ℤ)) (hD : d2 = d1)
    (hge : (s : ℤ) ≤ e1 + d1) (huniv : s = 10 → e1 = -10 ∨ e1 = 0 ∨ e1 = 10) :
    Inv10 false e2 d2 := by
  rcases hinv with ⟨hD1, hW1ge, hW1le, hc⟩
  refine ⟨hD2, hW2ge, hW2le, ?_⟩
  rcases hSc with rfl | rfl | rfl
  · rcases hc with h | h | h | h | h <;> omega
  · rcases hc with h | h | h | h | h <;> omega
  · have hu := huniv rfl
    rcases hc with h | h | h | h | h <;> omega

private lemma inv10_k12_arith (sW : Bool) (e1 d1 e2 d2 : ℤ) (sL sR : ℕ)
    (hinv : Inv10 sW e1 d1) (hD2 : 0 ≤ d2) (hW2ge : 0 ≤ e2 + d2) (hW2le : e2 + d2 ≤ 10)
    (hE : e2 = e1) (hELR : e1 = (sL : ℤ) - (sR : ℤ)) (hRD : (sR : ℤ) ≤ d1)
    (hDle : d1 ≤ d2) (hDL : d2 ≤ 10 - (sL : ℤ))
    (hLne : sL ≠ 1 ∧ sL ≠ 3 ∧ sL ≠ 5) (hRne : sR ≠ 1 ∧ sR ≠ 3 ∧ sR ≠ 5) :
    Inv10 sW e2 d2 := by
  rcases hinv with ⟨hD1, hW1ge, hW1le, hc⟩
  refine ⟨hD2, hW2ge, hW2le, ?_⟩
  cases sW
  · rcases hc with h | h | h | h | h <;> omega
  · rcases hc with h | h | h | h | h <;> omega

private lemma inv10_k21_arith (sW : Bool) (e1 d1 e2 d2 : ℤ)
    (hinv : Inv10 sW e1 d1) (hD2 : 0 ≤ d2) (hW2ge : 0 ≤ e2 + d2) (hW2le : e2 + d2 ≤ 10)
    (hE : e2 = e1) (hDle : d2 ≤ d1) :
    Inv10 sW e2 d2 := by
  rcases hinv with ⟨hD1, hW1ge, hW1le, hc⟩
  refine ⟨hD2, hW2ge, hW2le, ?_⟩
  cases sW
  · rcases hc with h | h | h | h | h <;> omega
  · rcases hc with h | h | h | h | h <;> omega

private lemma inv10_preserved {st₁ st₂ : DynBlockOpState (Fin 10)}
    (hwf : DynWF F10_2710 st₁) (hinv : Inv10 st₁.sW (dynE1 st₁) (dynD st₁))
    (hstep : DynBlockOpSwapStep F10_2710 st₁ st₂) :
    DynWF F10_2710 st₂ ∧ Inv10 st₂.sW (dynE1 st₂) (dynD st₂) := by
  have hwf2 := dynWF_step hwf hstep
  refine ⟨hwf2, ?_⟩
  have hD2_nonneg : 0 ≤ dynD st₂ := dynD_nonneg hwf2
  have hW2_le : dynE1 st₂ + dynD st₂ ≤ 10 := by
    have hsum : dynE1 st₂ + dynD st₂ = (dynSumW1 st₂ : ℤ) := by unfold dynD; ring
    rw [hsum]; exact_mod_cast dynSumW1_le_k st₂ hwf2.disj
  have hW2_ge : 0 ≤ dynE1 st₂ + dynD st₂ := by
    have hsum : dynE1 st₂ + dynD st₂ = (dynSumW1 st₂ : ℤ) := by unfold dynD; ring
    rw [hsum]; exact Int.natCast_nonneg _
  rcases dynStep_summary hwf hstep with
    ⟨hsW, hE, hD⟩ |
    ⟨S, hS, hsW1, hsW2, hE, hD, hle, huniv⟩ |
    ⟨S, hS, hsW1, hsW2, hE, hD, hge, huniv⟩ |
    ⟨sL, sR, hsW, hE, ⟨L, hL, hsL⟩, ⟨R, hR, hsR⟩, hELR, hRD, hDle, hDL⟩ |
    ⟨hsW, hE, _, hDle⟩
  · rwa [hsW, hE, hD]
  · rw [hsW1] at hinv; rw [hsW2]
    exact inv10_up_arith _ _ _ _ S.card hinv hD2_nonneg hW2_ge hW2_le
      (Finset.mem_filter.mp hS).2 hE hD hle huniv
  · rw [hsW1] at hinv; rw [hsW2]
    exact inv10_down_arith _ _ _ _ S.card hinv hD2_nonneg hW2_ge hW2_le
      (Finset.mem_filter.mp hS).2 hE hD hge huniv
  · have hLne := sum_2710_ne (L.map Finset.card) (fun x hx => by
      rcases List.mem_map.mp hx with ⟨T, hT, rfl⟩
      exact (Finset.mem_filter.mp (hL T hT)).2)
    have hRne := sum_2710_ne (R.map Finset.card) (fun x hx => by
      rcases List.mem_map.mp hx with ⟨T, hT, rfl⟩
      exact (Finset.mem_filter.mp (hR T hT)).2)
    rw [hsL] at hLne; rw [hsR] at hRne
    rw [hsW]
    exact inv10_k12_arith st₁.sW _ _ _ _ sL sR hinv hD2_nonneg hW2_ge hW2_le
      hE hELR hRD hDle hDL hLne hRne
  · rw [hsW]
    exact inv10_k21_arith st₁.sW _ _ _ _ hinv hD2_nonneg hW2_ge hW2_le hE hDle

/-- **HEADLINE THEOREM 3A (`diamond10_2710_not_DynBlockOpSwap`):**
Level-9 Dynamic-Partition Block Operator-Swap (`TCTNGenInvL9.DynBlockOpSwapStep`) CANNOT derive
the diamond target on `k = 10, {2, 7, 10}`! -/
theorem diamond10_2710_not_DynBlockOpSwap :
    ¬ Relation.ReflTransGen (DynBlockOpSwapStep F10_2710)
      ⟨false, false, fun _ => false, []⟩ ⟨true, true, fun _ => true, []⟩ := by
  intro hreach
  let st0 : DynBlockOpState (Fin 10) := ⟨false, false, fun _ => false, []⟩
  let st1 : DynBlockOpState (Fin 10) := ⟨true, true, fun _ => true, []⟩
  have hinit : DynWF F10_2710 st0 ∧ Inv10 st0.sW (dynE1 st0) (dynD st0) := by
    refine ⟨⟨List.Pairwise.nil, by simp [st0], by simp [st0], by simp [st0], by simp [st0], by simp [st0]⟩, ?_⟩
    simp [st0, Inv10, dynD, dynSumW1, freeTrueCard, dynE1, maskTrueCard, actCover, actW1Sum, actDeltaE1]
  have hgen : ∀ {st₁ st₂ : DynBlockOpState (Fin 10)},
      Relation.ReflTransGen (DynBlockOpSwapStep F10_2710) st₁ st₂ →
      (DynWF F10_2710 st₁ ∧ Inv10 st₁.sW (dynE1 st₁) (dynD st₁)) →
      (DynWF F10_2710 st₂ ∧ Inv10 st₂.sW (dynE1 st₂) (dynD st₂)) := by
    intro st₁ st₂ h
    induction h with
    | refl => exact id
    | tail _ hst ih => intro h0; exact inv10_preserved (ih h0).1 (ih h0).2 hst
  have hgoal : Inv10 st1.sW (dynE1 st1) (dynD st1) := (hgen hreach hinit).2
  have hE : dynE1 st1 = 0 := by
    simp [st1, dynE1, maskTrueCard, actDeltaE1]
  rw [hE] at hgoal
  simp only [st1, Inv10] at hgoal
  omega

/-- Non-representability of `{1, 2, 4, 5, 8}` as nonnegative sums of `{3, 7, 12}`. -/
private lemma sum_3712_ne (L : List ℕ) (hL : ∀ x ∈ L, x = 3 ∨ x = 7 ∨ x = 12) :
    L.sum ≠ 1 ∧ L.sum ≠ 2 ∧ L.sum ≠ 4 ∧ L.sum ≠ 5 ∧ L.sum ≠ 8 := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    have ha := hL a List.mem_cons_self
    have ihr := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    rcases ha with rfl | rfl | rfl <;> simp only [List.sum_cons] <;> omega

/-- Exact closed `(sW, E1, D)` invariant blocking Level-9 `DynBlockOpSwap` on `k = 12, {3, 7, 12}`. -/
private def Inv12 (sW : Bool) (E1 D : ℤ) : Prop :=
  0 ≤ D ∧ 0 ≤ E1 + D ∧ E1 + D ≤ 12 ∧
  match sW with
  | false =>
      (E1 = -8 ∧ D ≤ 9) ∨ (E1 = -4 ∧ D ≤ 9) ∨ E1 = 0 ∨
      (E1 = 4 ∧ D ≤ 8) ∨ (E1 = 8 ∧ D ≤ 4) ∨
      (E1 = 1 ∧ D = 0) ∨ (E1 = 5 ∧ D = 0) ∨ (E1 = 9 ∧ D ≤ 3)
  | true =>
      (E1 = -5 ∧ D ≤ 9) ∨ (E1 = -1 ∧ D ≤ 9) ∨ (E1 = 3 ∧ D ≤ 9) ∨
      (E1 = 7 ∧ D ≤ 5) ∨ (E1 = 11 ∧ D ≤ 1) ∨
      (E1 = 4 ∧ D = 0) ∨ (E1 = 8 ∧ D = 0) ∨ (E1 = 12 ∧ D = 0)

private lemma inv12_up_arith (e1 d1 e2 d2 : ℤ) (s : ℕ)
    (hinv : Inv12 false e1 d1) (hD2 : 0 ≤ d2) (hW2ge : 0 ≤ e2 + d2) (hW2le : e2 + d2 ≤ 12)
    (hSc : s = 3 ∨ s = 7 ∨ s = 12) (hE : e2 = e1 + (s : ℤ)) (hD : d2 = d1)
    (hle : e1 + d1 + (s : ℤ) ≤ 12) (huniv : s = 12 → e1 = -12 ∨ e1 = 0 ∨ e1 = 12) :
    Inv12 true e2 d2 := by
  rcases hinv with ⟨hD1, hW1ge, hW1le, hc⟩
  refine ⟨hD2, hW2ge, hW2le, ?_⟩
  rcases hSc with rfl | rfl | rfl
  · rcases hc with h | h | h | h | h | h | h | h <;> omega
  · rcases hc with h | h | h | h | h | h | h | h <;> omega
  · have hu := huniv rfl
    rcases hc with h | h | h | h | h | h | h | h <;> omega

private lemma inv12_down_arith (e1 d1 e2 d2 : ℤ) (s : ℕ)
    (hinv : Inv12 true e1 d1) (hD2 : 0 ≤ d2) (hW2ge : 0 ≤ e2 + d2) (hW2le : e2 + d2 ≤ 12)
    (hSc : s = 3 ∨ s = 7 ∨ s = 12) (hE : e2 = e1 - (s : ℤ)) (hD : d2 = d1)
    (hge : (s : ℤ) ≤ e1 + d1) (huniv : s = 12 → e1 = -12 ∨ e1 = 0 ∨ e1 = 12) :
    Inv12 false e2 d2 := by
  rcases hinv with ⟨hD1, hW1ge, hW1le, hc⟩
  refine ⟨hD2, hW2ge, hW2le, ?_⟩
  rcases hSc with rfl | rfl | rfl
  · rcases hc with h | h | h | h | h | h | h | h <;> omega
  · rcases hc with h | h | h | h | h | h | h | h <;> omega
  · have hu := huniv rfl
    rcases hc with h | h | h | h | h | h | h | h <;> omega

private lemma inv12_k12_arith (sW : Bool) (e1 d1 e2 d2 : ℤ) (sL sR : ℕ)
    (hinv : Inv12 sW e1 d1) (hD2 : 0 ≤ d2) (hW2ge : 0 ≤ e2 + d2) (hW2le : e2 + d2 ≤ 12)
    (hE : e2 = e1) (hELR : e1 = (sL : ℤ) - (sR : ℤ)) (hRD : (sR : ℤ) ≤ d1)
    (hDle : d1 ≤ d2) (hDL : d2 ≤ 12 - (sL : ℤ))
    (hLne : sL ≠ 1 ∧ sL ≠ 2 ∧ sL ≠ 4 ∧ sL ≠ 5 ∧ sL ≠ 8)
    (hRne : sR ≠ 1 ∧ sR ≠ 2 ∧ sR ≠ 4 ∧ sR ≠ 5 ∧ sR ≠ 8) :
    Inv12 sW e2 d2 := by
  rcases hinv with ⟨hD1, hW1ge, hW1le, hc⟩
  refine ⟨hD2, hW2ge, hW2le, ?_⟩
  cases sW
  · rcases hc with h | h | h | h | h | h | h | h <;> omega
  · rcases hc with h | h | h | h | h | h | h | h <;> omega

private lemma inv12_k21_arith (sW : Bool) (e1 d1 e2 d2 : ℤ)
    (hinv : Inv12 sW e1 d1) (hD2 : 0 ≤ d2) (hW2ge : 0 ≤ e2 + d2) (hW2le : e2 + d2 ≤ 12)
    (hE : e2 = e1) (hDle : d2 ≤ d1) :
    Inv12 sW e2 d2 := by
  rcases hinv with ⟨hD1, hW1ge, hW1le, hc⟩
  refine ⟨hD2, hW2ge, hW2le, ?_⟩
  cases sW
  · rcases hc with h | h | h | h | h | h | h | h <;> omega
  · rcases hc with h | h | h | h | h | h | h | h <;> omega

private lemma inv12_preserved {st₁ st₂ : DynBlockOpState (Fin 12)}
    (hwf : DynWF F12_3712 st₁) (hinv : Inv12 st₁.sW (dynE1 st₁) (dynD st₁))
    (hstep : DynBlockOpSwapStep F12_3712 st₁ st₂) :
    DynWF F12_3712 st₂ ∧ Inv12 st₂.sW (dynE1 st₂) (dynD st₂) := by
  have hwf2 := dynWF_step hwf hstep
  refine ⟨hwf2, ?_⟩
  have hD2_nonneg : 0 ≤ dynD st₂ := dynD_nonneg hwf2
  have hW2_le : dynE1 st₂ + dynD st₂ ≤ 12 := by
    have hsum : dynE1 st₂ + dynD st₂ = (dynSumW1 st₂ : ℤ) := by unfold dynD; ring
    rw [hsum]; exact_mod_cast dynSumW1_le_k st₂ hwf2.disj
  have hW2_ge : 0 ≤ dynE1 st₂ + dynD st₂ := by
    have hsum : dynE1 st₂ + dynD st₂ = (dynSumW1 st₂ : ℤ) := by unfold dynD; ring
    rw [hsum]; exact Int.natCast_nonneg _
  rcases dynStep_summary hwf hstep with
    ⟨hsW, hE, hD⟩ |
    ⟨S, hS, hsW1, hsW2, hE, hD, hle, huniv⟩ |
    ⟨S, hS, hsW1, hsW2, hE, hD, hge, huniv⟩ |
    ⟨sL, sR, hsW, hE, ⟨L, hL, hsL⟩, ⟨R, hR, hsR⟩, hELR, hRD, hDle, hDL⟩ |
    ⟨hsW, hE, _, hDle⟩
  · rwa [hsW, hE, hD]
  · rw [hsW1] at hinv; rw [hsW2]
    exact inv12_up_arith _ _ _ _ S.card hinv hD2_nonneg hW2_ge hW2_le
      (Finset.mem_filter.mp hS).2 hE hD hle huniv
  · rw [hsW1] at hinv; rw [hsW2]
    exact inv12_down_arith _ _ _ _ S.card hinv hD2_nonneg hW2_ge hW2_le
      (Finset.mem_filter.mp hS).2 hE hD hge huniv
  · have hLne := sum_3712_ne (L.map Finset.card) (fun x hx => by
      rcases List.mem_map.mp hx with ⟨T, hT, rfl⟩
      exact (Finset.mem_filter.mp (hL T hT)).2)
    have hRne := sum_3712_ne (R.map Finset.card) (fun x hx => by
      rcases List.mem_map.mp hx with ⟨T, hT, rfl⟩
      exact (Finset.mem_filter.mp (hR T hT)).2)
    rw [hsL] at hLne; rw [hsR] at hRne
    rw [hsW]
    exact inv12_k12_arith st₁.sW _ _ _ _ sL sR hinv hD2_nonneg hW2_ge hW2_le
      hE hELR hRD hDle hDL hLne hRne
  · rw [hsW]
    exact inv12_k21_arith st₁.sW _ _ _ _ hinv hD2_nonneg hW2_ge hW2_le hE hDle

/-- **HEADLINE THEOREM 3B (`diamond12_3712_not_DynBlockOpSwap`):**
Level-9 Dynamic-Partition Block Operator-Swap (`TCTNGenInvL9.DynBlockOpSwapStep`) CANNOT derive
the diamond target on `k = 12, {3, 7, 12}`! -/
theorem diamond12_3712_not_DynBlockOpSwap :
    ¬ Relation.ReflTransGen (DynBlockOpSwapStep F12_3712)
      ⟨false, false, fun _ => false, []⟩ ⟨true, true, fun _ => true, []⟩ := by
  intro hreach
  let st0 : DynBlockOpState (Fin 12) := ⟨false, false, fun _ => false, []⟩
  let st1 : DynBlockOpState (Fin 12) := ⟨true, true, fun _ => true, []⟩
  have hinit : DynWF F12_3712 st0 ∧ Inv12 st0.sW (dynE1 st0) (dynD st0) := by
    refine ⟨⟨List.Pairwise.nil, by simp [st0], by simp [st0], by simp [st0], by simp [st0], by simp [st0]⟩, ?_⟩
    simp [st0, Inv12, dynD, dynSumW1, freeTrueCard, dynE1, maskTrueCard, actCover, actW1Sum, actDeltaE1]
  have hgen : ∀ {st₁ st₂ : DynBlockOpState (Fin 12)},
      Relation.ReflTransGen (DynBlockOpSwapStep F12_3712) st₁ st₂ →
      (DynWF F12_3712 st₁ ∧ Inv12 st₁.sW (dynE1 st₁) (dynD st₁)) →
      (DynWF F12_3712 st₂ ∧ Inv12 st₂.sW (dynE1 st₂) (dynD st₂)) := by
    intro st₁ st₂ h
    induction h with
    | refl => exact id
    | tail _ hst ih => intro h0; exact inv12_preserved (ih h0).1 (ih h0).2 hst
  have hgoal : Inv12 st1.sW (dynE1 st1) (dynD st1) := (hgen hreach hinit).2
  have hE : dynE1 st1 = 0 := by
    simp [st1, dynE1, maskTrueCard, actDeltaE1]
  rw [hE] at hgoal
  simp only [st1, Inv12] at hgoal
  omega

end DynBlockUnreachability

end TCK10Frontier
end Causality
