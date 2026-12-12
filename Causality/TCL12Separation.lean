import Causality.TCTNGenInvL11

/-!
# Formal 12th Strict Separation (`TNGenInvL11 ⊊ GeneralTNGenInv`) on Both Purely Markovian DAGs & Confounded Semi-Markovian ADMGs (`G11_L12_3Anchor` & `G11_L12_3Anchor_conf`)

This module establishes the **12th formal strict separation** in the partial-scope causal
identifiability hierarchy, proving that the **entire Level-11 calculus `TNGenInvL11`**
(combining ALL Levels 1–11: `TC` + `r1`–`r4` + `hg` + `tnGenMCT` + `tnCyclicTNGenInv` +
`tnMultiSplitLFS` + `tnDynBlockOpSwap` + `tnTwoSidedOpSwap` + `tnTwoSidedForkOpSwap`)
**CANNOT** identify `P(E) = Q({10}, ∅)` on the 11-node 3-anchor 2-layer witness graphs:
- **`G11_L12_3Anchor`** (purely Markovian DAG, `U = Empty`, ZERO confounders!), AND
- **`G11_L12_3Anchor_conf`** (confounded semi-Markovian ADMG, `U = Fin 4`, bidirected clique
  `{0, 1, 2}` plus middle-anchor confounder `6 ↔ 7`),
from the 5 partial-scope premises `𝒟12`.

## Proof Architecture (Unified Parametric Invariant Over ALL `U`)
1. **Part 1 — Universal `{±1}` / `GF(2)` Parity Obstructions for ALL 6 Higher Rules:**
   Via 1-dimensional `{±1}` scalar tensors (`Unit` leg domains) plugged directly into the
   tensor soundness theorems, we obtain uniform 10-line `GF(2)` parity obstructions for ALL 6
   higher calculi simultaneously:
   - `not_flipPath_of_vertex_parity` (`hg` / `FlipStep`),
   - `not_quiverTNGenInv_of_vertex_parity` (`tnCyclicTNGenInv`),
   - `not_multiSplitLFS_of_vertex_parity` (`tnMultiSplitLFS`),
   - `not_dynBlockOpSwap_of_vertex_parity` (`tnDynBlockOpSwap`),
   - `not_twoSidedOpSwap_of_vertex_parity` (`tnTwoSidedOpSwap`),
   - **`not_twoSidedForkOpSwap_of_parity`** & **`not_twoSidedForkOpSwap_of_vertex_parity`**
     (Level-11 `tnTwoSidedForkOpSwap`!),
   plus `not_flipPath_of_barrier_inv` (universal barrier invariant for `FlipStep`).
2. **Part 2 — Exact 37-Pair Parametric Invariant `Inv12`:**
   `Inv12 X P := (X ∩ P, l12AncIn P (X ∩ P)) ∈ S37`, completely independent of the latent type `U`
   for any `G : SemiMarkovianGraph (Fin 11) U` with `G.dir = l12Dir`!
   Immediate closure under `input`, `empty`, `canon_down`, `canon_up`, `r1`, `r2` (using only
   directed-path `4 → 6`, `4 → 7 → 9` bi-reachability!), and `r4`.
3. **Part 3 — Universal Canonical Reduction & 8-Branch `GF(2)` Parity Master Theorem:**
   - Every premise `(X_B, B)` with `openIdx G X_T P_T B ⊆ X_B` reduces canonically to
     `B' = B ∩ P₀` (`P₀ = l12AncIn P_T X_T`) with `(openIdx11 X_T P₀ B', B') ∈ S37`!
   - Out of all `53,503` canonical non-`S37` pairs on `Fin 11`, `53,497` are killed by a
     singleton `{v}` or one of 7 explicit size-3 parity witnesses `W ∈ W7` via an exact
     8-branch selector (`not_S37_and_not_Sur6_exists_parity_witness`), leaving ONLY 6 surviving
     canonical pairs `Sur6`!
4. **Part 4 — Uniform Killing of the 6 Survivors `Sur6` Across ALL Remaining Rules:**
   - `hg` (and `r3` as a 12-line corollary): killed on all `Sur6` by `not_flipPath_of_barrier_inv`
     with `iA = blk(1)`, `iE = blk(6)`, `B = {blk(3), blk(4)}`!
   - `tnGenMCT`: canonical reduction to `S37 × S37`, verified exhaustively with zero escapes!
   - `tnCyclicTNGenInv`: 4 parity checks (`{0}`, `{5}`, `{0,4,5}`, `{3,4,5}`) force 4 cyclic arcs
     yielding an elementary circle-arc geometry contradiction on `{0, 3, 4, 5, 6}`!
   - **Unified `inv12_twoSided_core`**: ONE single lemma proves that EVERY valid 2-anchor
     `(F_K, F_B, F_E)` partition on `Sur6` is killed by `{0}`, `{5}`, or `{0, 4, 5}` — killing
     ALL FOUR of `tnMultiSplitLFS`, `tnDynBlockOpSwap`, `tnTwoSidedOpSwap`, AND
     `tnTwoSidedForkOpSwap` in one shot!
5. **Part 5 — Main Inductive Theorems & Headline Separations:**
   - `TNGenInvL11Derivable_preserves_Inv12` (for ANY `G : SemiMarkovianGraph (Fin 11) U` with `G.dir = l12Dir`!),
   - **`g11_l12_3anchor_not_TNGenInvL11Identifies`** (Markovian `U = Empty`),
   - **`g11_l12_3anchor_conf_not_TNGenInvL11Identifies`** (Confounded `U = Fin 4`).
-/

open scoped BigOperators Matrix

namespace Causality
namespace TCL12Separation

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness TCGenMCT TCPlus
open TCSwapProj TCFactorSwapProj TCMultiSplitSwap TCFourierObstruction
open TCGroupGaugeObstruction TCDiamondFrontier TCCyclicLRProj
open TCTNGenInv TCTNGenInvL8 TCTNGenInvL9 TCTNGenInvL10 TCTNGenInvL11 TCBoxShiftGeneral

set_option linter.unusedSectionVars false

/-! ### Part 1: Universal `{±1}` / `GF(2)` Parity Obstructions for ALL 6 Higher Rules -/

section UniversalParityObstructions

private lemma prod_negOne_pow {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ) :
    (∏ i ∈ S, (-1 : ℝ) ^ (f i)) = (-1 : ℝ) ^ (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, ih, pow_add]

private lemma card_inter_biUnion_of_pairwiseDisjoint {ι V : Type*} [DecidableEq V]
    {S : Finset ι} {F : ι → Finset V} (W : Finset V)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (F i) (F j)) :
    (S.biUnion F ∩ W).card = ∑ i ∈ S, (F i ∩ W).card := by
  have heq : S.biUnion F ∩ W = S.biUnion (fun i => F i ∩ W) := by
    ext v; simp only [Finset.mem_inter, Finset.mem_biUnion]
    exact ⟨fun ⟨⟨i, hi, hv⟩, hW⟩ => ⟨i, hi, hv, hW⟩, fun ⟨i, hi, hv, hW⟩ => ⟨⟨i, hi, hv⟩, hW⟩⟩
  rw [heq, Finset.card_biUnion]
  intro i hi j hj hij
  exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hdisj i hi j hj hij)

private lemma negOne_pow_eq_one_of_even {n : ℕ} (h : Even n) : (-1 : ℝ) ^ n = 1 :=
  h.neg_one_pow

private lemma negOne_pow_eq_neg_one_of_odd {n : ℕ} (h : Odd n) : (-1 : ℝ) ^ n = -1 :=
  h.neg_one_pow

/-- **Universal `GF(2)` Parity Obstruction for `FlipStep` (`not_flipPath_of_parity`):** -/
theorem not_flipPath_of_parity {ι : Type} [Fintype ι] [DecidableEq ι]
    {𝒥 : Finset (Finset ι)} (w : ι → ℕ)
    (hJ : ∀ J ∈ 𝒥, Even (∑ i ∈ J, w i))
    (htot : Odd (∑ i : ι, w i))
    (hpath : Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true)) : False := by
  let inv (st : ι → Bool) : ℝ := ∏ i : ι, if st i then (-1 : ℝ) ^ (w i) else 1
  have hstep : ∀ st₁ st₂, FlipStep (· ∈ 𝒥) st₁ st₂ → inv st₁ = inv st₂ := by
    intro st₁ st₂ hs
    rcases hs with ⟨J, b, hJm, hunif, rfl⟩
    dsimp only [inv]
    have hsplit : ∀ f : ι → ℝ, ∏ i : ι, f i = (∏ i ∈ Finset.univ \ J, f i) * ∏ i ∈ J, f i :=
      fun f => (Finset.prod_sdiff (Finset.subset_univ J)).symm
    rw [hsplit, hsplit]
    have hout : (∏ i ∈ Finset.univ \ J, if st₁ i then (-1 : ℝ) ^ (w i) else 1) =
        ∏ i ∈ Finset.univ \ J, if flipOn st₁ J i then (-1 : ℝ) ^ (w i) else 1 := by
      apply Finset.prod_congr rfl; intro i hi
      have hni : i ∉ J := (Finset.mem_sdiff.mp hi).2
      simp [flipOn, hni]
    rw [hout]; congr 1
    have h1 : (∏ i ∈ J, if st₁ i then (-1 : ℝ) ^ (w i) else 1) = 1 := by
      cases b
      · exact Finset.prod_eq_one fun i hi => by simp [hunif i hi]
      · calc (∏ i ∈ J, if st₁ i then (-1 : ℝ) ^ (w i) else 1)
            = ∏ i ∈ J, (-1 : ℝ) ^ (w i) := Finset.prod_congr rfl fun i hi => by simp [hunif i hi]
          _ = (-1 : ℝ) ^ (∑ i ∈ J, w i) := prod_negOne_pow J w
          _ = 1 := negOne_pow_eq_one_of_even (hJ J hJm)
    have h2 : (∏ i ∈ J, if flipOn st₁ J i then (-1 : ℝ) ^ (w i) else 1) = 1 := by
      cases b
      · calc (∏ i ∈ J, if flipOn st₁ J i then (-1 : ℝ) ^ (w i) else 1)
            = ∏ i ∈ J, (-1 : ℝ) ^ (w i) := Finset.prod_congr rfl fun i hi => by simp [flipOn, hi, hunif i hi]
          _ = (-1 : ℝ) ^ (∑ i ∈ J, w i) := prod_negOne_pow J w
          _ = 1 := negOne_pow_eq_one_of_even (hJ J hJm)
      · exact Finset.prod_eq_one fun i hi => by simp [flipOn, hi, hunif i hi]
    rw [h1, h2]
  have hpres : ∀ st₁ st₂, Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) st₁ st₂ → inv st₁ = inv st₂ := by
    intro st₁ st₂ hp; induction hp with
    | refl => rfl
    | tail _ hs ih => exact ih.trans (hstep _ _ hs)
  have heq := hpres _ _ hpath
  dsimp only [inv] at heq
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one] at heq
  rw [prod_negOne_pow Finset.univ w, negOne_pow_eq_neg_one_of_odd htot] at heq
  norm_num at heq

/-- **Universal Barrier Invariant for `FlipStep` (`not_flipPath_of_barrier_inv`):** -/
theorem not_flipPath_of_barrier_inv {ι : Type} [DecidableEq ι] {𝒥 : Finset (Finset ι)}
    (iA iE : ι) (B : Finset ι) (hBne : B.Nonempty)
    (hA : ∀ J ∈ 𝒥, iA ∈ J → (∀ b ∈ B, b ∈ J) ∧ iE ∉ J)
    (hE : ∀ J ∈ 𝒥, iE ∈ J → iA ∉ J ∧ ∃ b ∈ B, b ∈ J)
    (hB : ∀ b ∈ B, ∀ J ∈ 𝒥, b ∈ J → iA ∈ J ∨ iE ∈ J)
    (hr : Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true)) : False := by
  let Inv (st : ι → Bool) : Prop :=
    (st iA = false ∧ (st iE = false ∨ ∃ b ∈ B, st b = true)) ∨
    (st iE = false ∧ ∀ b ∈ B, st b = true)
  have hpres : ∀ st₁ st₂, Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) st₁ st₂ → Inv st₁ → Inv st₂ := by
    intro st₁ st₂ hp; induction hp with
    | refl => exact id
    | @tail st _ _ hstep ih =>
      intro h0; have hst := ih h0
      rcases hstep with ⟨J, c, hJ, hunif, rfl⟩
      by_cases hiA : iA ∈ J
      · rcases hA J hJ hiA with ⟨hBJ, hiEn⟩
        have hcA := hunif iA hiA
        rcases hst with ⟨hAf, hEor⟩ | ⟨hEf, hBt⟩
        · have hcf : c = false := hcA.symm.trans hAf
          have hEf' : st iE = false := hEor.resolve_right fun ⟨b, hbB, hbt⟩ =>
            absurd ((hunif b (hBJ b hbB)).symm.trans hbt) (by simp [hcf])
          right; refine ⟨by simp [flipOn, hiEn, hEf'], fun b hbB => ?_⟩
          simp [flipOn, hBJ b hbB, hunif b (hBJ b hbB), hcf]
        · obtain ⟨b₀, hb₀B⟩ := hBne
          have hct : c = true := (hunif b₀ (hBJ b₀ hb₀B)).symm.trans (hBt b₀ hb₀B)
          left; refine ⟨by simp [flipOn, hiA, hcA, hct], Or.inl (by simp [flipOn, hiEn, hEf])⟩
      · by_cases hiE : iE ∈ J
        · rcases hE J hJ hiE with ⟨_, b₀, hb₀B, hb₀J⟩
          have hcE := hunif iE hiE
          rcases hst with ⟨hAf, _⟩ | ⟨hEf, hBt⟩
          · left; refine ⟨by simp [flipOn, hiA, hAf], ?_⟩
            cases c
            · right; exact ⟨b₀, hb₀B, by simp [flipOn, hb₀J, hunif b₀ hb₀J]⟩
            · left; simp [flipOn, hiE, hcE]
          · have hcf : c = false := hcE.symm.trans hEf
            exact absurd ((hunif b₀ hb₀J).symm.trans (hBt b₀ hb₀B)) (by simp [hcf])
        · have hBn : ∀ b ∈ B, b ∉ J := fun b hbB hbJ => (hB b hbB J hJ hbJ).elim hiA hiE
          rcases hst with ⟨hAf, hEor⟩ | ⟨hEf, hBt⟩
          · left; refine ⟨by simp [flipOn, hiA, hAf], ?_⟩
            rcases hEor with hEf | ⟨b, hbB, hbt⟩
            · exact Or.inl (by simp [flipOn, hiE, hEf])
            · exact Or.inr ⟨b, hbB, by simp [flipOn, hBn b hbB, hbt]⟩
          · right; exact ⟨by simp [flipOn, hiE, hEf], fun b hbB => by simp [flipOn, hBn b hbB, hBt b hbB]⟩
  have hfin := hpres _ _ hr (Or.inl ⟨rfl, Or.inl rfl⟩)
  rcases hfin with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h

/-- **Universal `GF(2)` Parity Obstruction for `QuiverTNGenInvDerivable` (`not_quiverTNGenInv_of_parity`):** -/
theorem not_quiverTNGenInv_of_parity {E : Type} {𝒲 : Set (List E)} {c : List E}
    (w : E → ℕ)
    (hPrem : ∀ u ∈ 𝒲, Even (u.map w).sum)
    (hc : Odd (c.map w).sum)
    (hpath : QuiverTNGenInvDerivable 𝒲 c) : False := by
  let M : E → Matrix Unit Unit ℝ := fun _ => Matrix.of fun _ _ => 1
  let M' : E → Matrix Unit Unit ℝ := fun e => Matrix.of fun _ _ => (-1 : ℝ) ^ (w e)
  have heval1 : ∀ u : List E, evalWord M u = Matrix.of fun _ _ => (1 : ℝ) := by
    intro u; induction u with
    | nil => ext i j; simp [evalWord]
    | cons a t ih =>
      rw [evalWord, List.map_cons, List.prod_cons]
      change M a * evalWord M t = _
      rw [ih]; ext i j; simp [M, Matrix.mul_apply]
  have heval2 : ∀ u : List E, evalWord M' u = Matrix.of fun _ _ => (-1 : ℝ) ^ (u.map w).sum := by
    intro u; induction u with
    | nil => ext i j; simp [evalWord]
    | cons a t ih =>
      rw [evalWord, List.map_cons, List.prod_cons]
      change M' a * evalWord M' t = _
      rw [ih, List.map_cons, List.sum_cons, pow_add]
      ext i j; simp [M', Matrix.mul_apply]
  have heq := hpath.sound (M := M) (M' := M') fun u hu => by
    rw [heval1 u, heval2 u, negOne_pow_eq_one_of_even (hPrem u hu)]
  rw [heval1 c, heval2 c, negOne_pow_eq_neg_one_of_odd hc] at heq
  simp [Matrix.trace] at heq
  norm_num at heq

/-- **Universal `GF(2)` Parity Obstruction for `MultiSplitLFS` (`not_multiSplitLFS_of_parity`):** -/
theorem not_multiSplitLFS_of_parity {K R : Type} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R] {D : K → Finset R} {J : Finset K} {ℱ : Finset (Finset K)}
    (wA wW : ℕ) (w : K → ℕ)
    (hL : Even (wA + ∑ i : K, w i))
    (hR : ∀ S ∈ ℱ, Even ((∑ i ∈ S, w i) + wW))
    (htot : Odd (wA + (∑ i : K, w i) + wW))
    (hpath : MultiSplitLFSPath D J ℱ) : False := by
  have heq := tensorMultiSplitLFS_eq (I_A := fun _ : R => Unit) (I := fun _ => Unit) D J ℱ
    (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ) ^ wA)
    (fun _ _ _ => (1 : ℝ)) (fun i _ _ => (-1 : ℝ) ^ (w i))
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ) ^ wW)
    (fun _ => by
      simp only [Fintype.sum_unique, Finset.prod_const_one, mul_one]
      rw [prod_negOne_pow Finset.univ w, ← pow_add, negOne_pow_eq_one_of_even hL])
    (fun S hSm _ _ => by
      simp only [Fintype.sum_unique, Finset.prod_const_one, one_mul]
      rw [Finset.prod_coe_sort S (fun i => (-1 : ℝ) ^ (w i)), prod_negOne_pow S w,
        ← pow_add, negOne_pow_eq_one_of_even (hR S hSm)])
    hpath
  simp only [Fintype.sum_unique, Finset.prod_const_one, one_mul] at heq
  rw [prod_negOne_pow Finset.univ w, ← pow_add, ← pow_add, negOne_pow_eq_neg_one_of_odd htot] at heq
  norm_num at heq

/-- **Universal `GF(2)` Parity Obstruction for `DynBlockOpSwap` (`not_dynBlockOpSwap_of_parity`):** -/
theorem not_dynBlockOpSwap_of_parity {K : Type} [Fintype K] [DecidableEq K]
    {ℱ : Finset (Finset K)} (wA wW : ℕ) (w : K → ℕ)
    (hL : Even (wA + ∑ i : K, w i))
    (hR : ∀ S ∈ ℱ, Even ((∑ i ∈ S, w i) + wW))
    (htot : Odd (wA + (∑ i : K, w i) + wW))
    (hpath : Relation.ReflTransGen (DynBlockOpSwapStep ℱ)
      ⟨false, false, fun _ => false, []⟩ ⟨true, true, fun _ => true, []⟩) : False := by
  have heq := tensorDynBlockOpSwap_eq (I_A := Unit) (I := fun _ => Unit) ℱ
    (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ) ^ wA)
    (fun _ _ _ => (1 : ℝ)) (fun i _ _ => (-1 : ℝ) ^ (w i))
    (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ) ^ wW)
    (fun _ => by
      simp only [Fintype.sum_unique, Finset.prod_const_one, mul_one]
      rw [prod_negOne_pow Finset.univ w, ← pow_add, negOne_pow_eq_one_of_even hL])
    (fun S hSm _ _ => by
      simp only [Fintype.sum_unique, Finset.prod_const_one, one_mul]
      rw [Finset.prod_coe_sort S (fun i => (-1 : ℝ) ^ (w i)), prod_negOne_pow S w,
        ← pow_add, negOne_pow_eq_one_of_even (hR S hSm)])
    hpath
  simp only [Fintype.sum_unique, Finset.prod_const_one, one_mul] at heq
  rw [prod_negOne_pow Finset.univ w, ← pow_add, ← pow_add, ← add_assoc, negOne_pow_eq_neg_one_of_odd htot] at heq
  norm_num at heq

/-- **Universal `GF(2)` Parity Obstruction for `TwoSidedOpSwap` (`not_twoSidedOpSwap_of_parity_nat`):** -/
theorem not_twoSidedOpSwap_of_parity_nat {K : Type} [Fintype K] [DecidableEq K]
    {𝒢 ℱ : Finset (Finset K)} (wK wE : ℕ) (w : K → ℕ)
    (hG : ∀ T ∈ 𝒢, Even (wK + ∑ i ∈ T, w i))
    (hF : ∀ S ∈ ℱ, Even ((∑ i ∈ S, w i) + wE))
    (htot : Odd (wK + (∑ i : K, w i) + wE))
    (hpath : Relation.ReflTransGen (TwoSidedOpSwapStep 𝒢 ℱ)
      ⟨false, false, fun _ => .f0⟩ ⟨true, true, fun _ => .f1⟩) : False := by
  have heq := tensorTwoSidedOpSwap_eq (Ix := fun _ : K => Unit) (Iy := fun _ : K => Unit) 𝒢 ℱ
    (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ) ^ wK)
    (fun _ _ _ => (1 : ℝ)) (fun i _ _ => (-1 : ℝ) ^ (w i))
    (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ) ^ wE)
    (fun T hTm _ _ => by
      simp only [Fintype.sum_unique, Finset.prod_const_one, mul_one]
      rw [Finset.prod_coe_sort T (fun i => (-1 : ℝ) ^ (w i)), prod_negOne_pow T w,
        ← pow_add, negOne_pow_eq_one_of_even (hG T hTm)])
    (fun S hSm _ _ => by
      simp only [Fintype.sum_unique, Finset.prod_const_one, one_mul]
      rw [Finset.prod_coe_sort S (fun i => (-1 : ℝ) ^ (w i)), prod_negOne_pow S w,
        ← pow_add, negOne_pow_eq_one_of_even (hF S hSm)])
    hpath
  simp only [Fintype.sum_unique, Finset.prod_const_one, one_mul] at heq
  rw [prod_negOne_pow Finset.univ w, ← pow_add, ← pow_add, negOne_pow_eq_neg_one_of_odd htot] at heq
  norm_num at heq

/-- **Universal `GF(2)` Parity Obstruction for Level-11 `TwoSidedForkOpSwap`
(`not_twoSidedForkOpSwap_of_parity`):** -/
theorem not_twoSidedForkOpSwap_of_parity {K L : Type} [Fintype K] [DecidableEq K]
    [Fintype L] [DecidableEq L]
    {par : K → L} {𝒢 : Finset (Finset L)} {ℱ : Finset (Finset K)}
    (wK wE : ℕ) (w : K → ℕ)
    (hG : ∀ T ∈ 𝒢, Even (wK + ∑ i ∈ wiresOf par T, w i))
    (hF : ∀ S ∈ ℱ, Even ((∑ i ∈ S, w i) + wE))
    (htot : Odd (wK + (∑ i : K, w i) + wE))
    (hpath : Relation.ReflTransGen (TwoSidedForkOpSwapStep par 𝒢 ℱ)
      ⟨false, false, fun _ => .f0⟩ ⟨true, true, fun _ => .f1⟩) : False := by
  have heq := tensorTwoSidedForkOpSwap_eq (Ix := fun _ : L => Unit) (Iy := fun _ : K => Unit)
    par 𝒢 ℱ
    (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ) ^ wK)
    (fun _ _ _ => (1 : ℝ)) (fun i _ _ => (-1 : ℝ) ^ (w i))
    (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ) ^ wE)
    (fun T hTm _ _ => by
      simp only [Fintype.sum_unique, Finset.prod_const_one, mul_one]
      rw [Finset.prod_coe_sort (wiresOf par T) (fun i => (-1 : ℝ) ^ (w i)),
        prod_negOne_pow (wiresOf par T) w, ← pow_add, negOne_pow_eq_one_of_even (hG T hTm)])
    (fun S hSm _ _ => by
      simp only [Fintype.sum_unique, Finset.prod_const_one, one_mul]
      rw [Finset.prod_coe_sort S (fun i => (-1 : ℝ) ^ (w i)), prod_negOne_pow S w,
        ← pow_add, negOne_pow_eq_one_of_even (hF S hSm)])
    hpath
  simp only [Fintype.sum_unique, Finset.prod_const_one, one_mul] at heq
  rw [prod_negOne_pow Finset.univ w, ← pow_add, ← pow_add, negOne_pow_eq_neg_one_of_odd htot] at heq
  norm_num at heq

/-! #### Vertex-Subset Parity Lifters Across All 6 Higher Rules -/

private lemma card_inter_union_disjoint {V : Type*} [DecidableEq V]
    {A B : Finset V} (h : Disjoint A B) (W : Finset V) :
    ((A ∪ B) ∩ W).card = (A ∩ W).card + (B ∩ W).card := by
  rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint]
  exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left h

private lemma not_flipPath_of_vertex_parity {ι V : Type} [Fintype ι] [DecidableEq ι]
    [DecidableEq V] {S : ι → Finset V} {𝒥 : Finset (Finset ι)}
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (W : Finset V)
    (hJ : ∀ J ∈ 𝒥, Even ((J.biUnion S ∩ W).card))
    (htot : Odd ((Finset.univ.biUnion S ∩ W).card))
    (hpath : Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true)) : False := by
  refine not_flipPath_of_parity (fun i => (S i ∩ W).card) (fun J hJm => ?_) ?_ hpath
  · rw [← card_inter_biUnion_of_pairwiseDisjoint W (fun i _ j _ h => hdisj i j h)]
    exact hJ J hJm
  · rw [← card_inter_biUnion_of_pairwiseDisjoint W (fun i _ j _ h => hdisj i j h)]
    exact htot

private lemma not_quiverTNGenInv_of_vertex_parity {V : Type} [DecidableEq V]
    {L : ℕ} {P_T : Finset V} {F : Fin (L + 1) → Finset V}
    {𝒜 : Finset (Fin (L + 1) × ℕ)}
    (hFp : Finset.univ.biUnion F = P_T)
    (hFd : ∀ r s, r ≠ s → Disjoint (F r) (F s))
    (ha_len : ∀ a ∈ 𝒜, 1 ≤ a.2 ∧ a.2 ≤ L)
    (W : Finset V)
    (ha : ∀ a ∈ 𝒜, Even ((cyclicArcF F a.1 a.2 ∩ W).card))
    (htot : Odd ((P_T ∩ W).card))
    (hpath : QuiverTNGenInvDerivable { w | ∃ a ∈ 𝒜, w = cycleWord L a.1 a.2 } (cycleWord L 0 (L + 1))) :
    False := by
  let wb : Fin (L + 1) → ℕ := fun r => (F r ∩ W).card
  have hcycle_sum : ∀ (r : Fin (L + 1)) (len : ℕ),
      ((cycleWord L r len).map wb).sum = ∑ t ∈ Finset.range len, wb (r + finNat L t) := by
    intro r len; induction len with
    | zero => simp [cycleWord]
    | succ n ih => simp [cycleWord, ih, Finset.sum_range_succ]
  refine not_quiverTNGenInv_of_parity wb (fun u hu => ?_) ?_ hpath
  · rcases hu with ⟨a, hAm, rfl⟩
    have hlen := ha_len a hAm
    have hinj : Set.InjOn (fun t : ℕ => a.1 + finNat L t) (↑(Finset.range a.2)) := by
      intro t1 ht1 t2 ht2 heq
      have h1 : t1 < L + 1 := lt_of_lt_of_le (Finset.mem_range.mp ht1) (by omega)
      have h2 : t2 < L + 1 := lt_of_lt_of_le (Finset.mem_range.mp ht2) (by omega)
      have hv := congrArg Fin.val (add_left_cancel heq)
      simpa [finNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using hv
    rw [hcycle_sum, ← Finset.sum_image (fun x hx y hy h => hinj hx hy h),
      ← card_inter_biUnion_of_pairwiseDisjoint W (fun r _ s _ h => hFd r s h)]
    exact ha a hAm
  · have hmap : ((cycleWord L 0 (L + 1)).map wb).sum = ∑ r : Fin (L + 1), wb r := by
      rw [hcycle_sum]
      refine Finset.sum_bij (fun t ht => (⟨t, Finset.mem_range.mp ht⟩ : Fin (L + 1)))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Fin.val h)
        (fun r _ => ⟨r.val, Finset.mem_range.mpr r.isLt, rfl⟩)
        (fun t ht => by congr 1; ext; simp [finNat, Nat.mod_eq_of_lt (Finset.mem_range.mp ht)])
    rw [hmap, ← card_inter_biUnion_of_pairwiseDisjoint W (fun r _ s _ h => hFd r s h), hFp]
    exact htot

private lemma card_inter_three_part {K V : Type} [Fintype K] [DecidableEq K] [DecidableEq V]
    {F_K F_E P_T : Finset V} {F_B : K → Finset V}
    (hpart : F_K ∪ Finset.univ.biUnion F_B ∪ F_E = P_T)
    (hKB : ∀ i, Disjoint F_K (F_B i)) (hKE : Disjoint F_K F_E)
    (hBB : ∀ i j, i ≠ j → Disjoint (F_B i) (F_B j)) (hBE : ∀ i, Disjoint (F_B i) F_E)
    (W : Finset V) :
    (F_K ∩ W).card + (∑ i : K, (F_B i ∩ W).card) + (F_E ∩ W).card = (P_T ∩ W).card := by
  have hd1 : Disjoint F_K (Finset.univ.biUnion F_B) :=
    Finset.disjoint_left.mpr fun v hv hU => by
      rcases Finset.mem_biUnion.mp hU with ⟨i, _, hi⟩
      exact Finset.disjoint_left.mp (hKB i) hv hi
  have hd2 : Disjoint (F_K ∪ Finset.univ.biUnion F_B) F_E :=
    Finset.disjoint_union_left.mpr ⟨hKE, Finset.disjoint_left.mpr fun v hU hv => by
      rcases Finset.mem_biUnion.mp hU with ⟨i, _, hi⟩
      exact Finset.disjoint_left.mp (hBE i) hi hv⟩
  rw [← hpart, card_inter_union_disjoint hd2 W, card_inter_union_disjoint hd1 W,
    card_inter_biUnion_of_pairwiseDisjoint W (fun i _ j _ h => hBB i j h)]

private lemma card_inter_left_prem {K V : Type} [DecidableEq K] [DecidableEq V]
    {F_K : Finset V} {F_B : K → Finset V}
    (hKB : ∀ i, Disjoint F_K (F_B i))
    (hBB : ∀ i j, i ≠ j → Disjoint (F_B i) (F_B j))
    (S : Finset K) (W : Finset V) :
    (F_K ∩ W).card + ∑ i ∈ S, (F_B i ∩ W).card = ((F_K ∪ S.biUnion F_B) ∩ W).card := by
  have hd : Disjoint F_K (S.biUnion F_B) :=
    Finset.disjoint_left.mpr fun v hv hU => by
      rcases Finset.mem_biUnion.mp hU with ⟨i, _, hi⟩
      exact Finset.disjoint_left.mp (hKB i) hv hi
  rw [card_inter_union_disjoint hd W,
    card_inter_biUnion_of_pairwiseDisjoint W (fun i _ j _ h => hBB i j h)]

private lemma card_inter_right_prem {K V : Type} [DecidableEq K] [DecidableEq V]
    {F_E : Finset V} {F_B : K → Finset V}
    (hBB : ∀ i j, i ≠ j → Disjoint (F_B i) (F_B j))
    (hBE : ∀ i, Disjoint (F_B i) F_E)
    (S : Finset K) (W : Finset V) :
    (∑ i ∈ S, (F_B i ∩ W).card) + (F_E ∩ W).card = ((S.biUnion F_B ∪ F_E) ∩ W).card := by
  have hd : Disjoint (S.biUnion F_B) F_E :=
    Finset.disjoint_left.mpr fun v hU hv => by
      rcases Finset.mem_biUnion.mp hU with ⟨i, _, hi⟩
      exact Finset.disjoint_left.mp (hBE i) hi hv
  rw [card_inter_union_disjoint hd W,
    card_inter_biUnion_of_pairwiseDisjoint W (fun i _ j _ h => hBB i j h)]

private lemma inter_singleton_eq_empty_of_notMem {V : Type*} [DecidableEq V]
    {A : Finset V} {v : V} (hv : v ∉ A) : A ∩ {v} = ∅ := by
  ext u
  simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
  rintro hu rfl; exact hv hu

private lemma inter_singleton_card_odd_of_mem {V : Type*} [DecidableEq V]
    {A : Finset V} {v : V} (hv : v ∈ A) : Odd (A ∩ {v}).card := by
  have h : A ∩ {v} = {v} := by
    ext u; simp only [Finset.mem_inter, Finset.mem_singleton]
    exact ⟨fun a => a.2, fun a => ⟨a ▸ hv, a⟩⟩
  rw [h, Finset.card_singleton]; exact ⟨0, rfl⟩

end UniversalParityObstructions

private instance instDecidableImp' {p q : Prop} [Decidable p] [Decidable q] : Decidable (p → q) :=
  decidable_of_iff (¬ p ∨ q) imp_iff_not_or.symm

/-! ### Part 2: Concrete 11-Node Level-12 Graph Family (`G11_L12_3Anchor` & `G11_L12_3Anchor_conf`) & Exact 37-Pair Parametric Invariant `Inv12` -/

section GraphAndInv12

/-- Directed edge relation of the 11-node 3-anchor 2-layer Level-12 witness graphs. -/
def l12Dir (u v : Fin 11) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
  (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 5) ∨
  (u = 3 ∧ v = 6) ∨ (u = 4 ∧ v = 6) ∨ (u = 5 ∧ v = 6) ∨
  (u = 3 ∧ v = 7) ∨ (u = 4 ∧ v = 7) ∨ (u = 5 ∧ v = 7) ∨ (u = 6 ∧ v = 7) ∨
  (u = 6 ∧ v = 8) ∨ (u = 7 ∧ v = 9) ∨
  (u = 8 ∧ v = 10) ∨ (u = 9 ∧ v = 10)

instance : DecidableRel l12Dir := fun _ _ => by unfold l12Dir; infer_instance

lemma l12Dir_acyclic : ∀ v : Fin 11, ¬ Relation.TransGen l12Dir v v := by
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

/-- **11-Node Purely Markovian Level-12 Witness `G11_L12_3Anchor`** (`U = Empty`, ZERO confounders!). -/
def G11_L12_3Anchor : SemiMarkovianGraph (Fin 11) Empty where
  dir := l12Dir
  decDir := inferInstance
  acyclic := l12Dir_acyclic
  uChild₁ u := u.elim
  uChild₂ u := u.elim
  uChild_ne u := u.elim

/-- **11-Node Confounded Semi-Markovian ADMG Level-12 Witness `G11_L12_3Anchor_conf`** (`U = Fin 4`). -/
def G11_L12_3Anchor_conf : SemiMarkovianGraph (Fin 11) (Fin 4) where
  dir := l12Dir
  decDir := inferInstance
  acyclic := l12Dir_acyclic
  uChild₁ u := match u with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 6
  uChild₂ u := match u with | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 7
  uChild_ne u := by fin_cases u <;> decide

/-- The **5 partial-scope premises `𝒟12`** on `Fin 11`. -/
def 𝒟12 : Finset (Finset (Fin 11) × Finset (Fin 11)) :=
  {({2, 3, 4}, {5, 6, 7, 8, 9, 10}),
   ({7, 8}, {0, 1, 2, 4, 5, 9, 10}),
   ({8, 9}, {0, 1, 2, 5, 10}),
   ({6, 9}, {0, 1, 2, 3, 8, 10}),
   ({10}, {0, 1, 2, 3, 4, 5, 6, 7})}

/-! #### 11-Bit `Nat` Bitmask Engine (1000× Faster Kernel Reduction for `S37` & `Sur6`) -/

private lemma testBit_bit_eq (u v : Fin 11) (b : Bool) :
    (if b then (1 : ℕ) <<< u.val else 0).testBit v.val = (b && decide (u = v)) := by
  cases b <;> fin_cases u <;> fin_cases v <;> decide

private lemma testBit_eq_false_of_lt_2048 {n k : ℕ} (hn : n < 2048) (hk : 11 ≤ k) :
    n.testBit k = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hpow : 2048 ≤ 2 ^ k := by
    calc 2048 = 2 ^ 11 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hn hpow)]
  decide

private lemma testBit_bit_ge11 (u : Fin 11) (b : Bool) {k : ℕ} (hk : 11 ≤ k) :
    (if b then (1 : ℕ) <<< u.val else 0).testBit k = false :=
  testBit_eq_false_of_lt_2048 (by cases b <;> fin_cases u <;> decide) hk

private lemma testBit_2047_lt {k : ℕ} (hk : k < 11) : (2047 : ℕ).testBit k = true := by
  interval_cases k <;> decide

private def pack11 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool) : ℕ :=
  (if b0 then (1 : ℕ) <<< (0 : Fin 11).val else 0) |||
  (if b1 then (1 : ℕ) <<< (1 : Fin 11).val else 0) |||
  (if b2 then (1 : ℕ) <<< (2 : Fin 11).val else 0) |||
  (if b3 then (1 : ℕ) <<< (3 : Fin 11).val else 0) |||
  (if b4 then (1 : ℕ) <<< (4 : Fin 11).val else 0) |||
  (if b5 then (1 : ℕ) <<< (5 : Fin 11).val else 0) |||
  (if b6 then (1 : ℕ) <<< (6 : Fin 11).val else 0) |||
  (if b7 then (1 : ℕ) <<< (7 : Fin 11).val else 0) |||
  (if b8 then (1 : ℕ) <<< (8 : Fin 11).val else 0) |||
  (if b9 then (1 : ℕ) <<< (9 : Fin 11).val else 0) |||
  (if b10 then (1 : ℕ) <<< (10 : Fin 11).val else 0)

private lemma testBit_pack11 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool) (v : Fin 11) :
    (pack11 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10).testBit v.val =
    match v with
    | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5
    | 6 => b6 | 7 => b7 | 8 => b8 | 9 => b9 | 10 => b10 := by
  simp only [pack11, Nat.testBit_or, testBit_bit_eq]
  fin_cases v <;> simp

private lemma testBit_pack11_ge11 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool)
    {k : ℕ} (hk : 11 ≤ k) :
    (pack11 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10).testBit k = false := by
  simp only [pack11, Nat.testBit_or, testBit_bit_ge11 _ _ hk, Bool.or_false]

private def toMask (S : Finset (Fin 11)) : ℕ :=
  pack11 (decide ((0 : Fin 11) ∈ S)) (decide ((1 : Fin 11) ∈ S)) (decide ((2 : Fin 11) ∈ S))
    (decide ((3 : Fin 11) ∈ S)) (decide ((4 : Fin 11) ∈ S)) (decide ((5 : Fin 11) ∈ S))
    (decide ((6 : Fin 11) ∈ S)) (decide ((7 : Fin 11) ∈ S)) (decide ((8 : Fin 11) ∈ S))
    (decide ((9 : Fin 11) ∈ S)) (decide ((10 : Fin 11) ∈ S))

private lemma testBit_toMask (S : Finset (Fin 11)) (v : Fin 11) :
    (toMask S).testBit v.val = decide (v ∈ S) := by
  simp only [toMask, testBit_pack11]
  fin_cases v <;> rfl

private lemma mem_of_testBit_toMask {S : Finset (Fin 11)} {v : Fin 11}
    (h : (toMask S).testBit v.val = true) : v ∈ S := by
  rw [testBit_toMask] at h; exact of_decide_eq_true h

private lemma testBit_toMask_of_mem {S : Finset (Fin 11)} {v : Fin 11}
    (h : v ∈ S) : (toMask S).testBit v.val = true := by
  rw [testBit_toMask]; exact decide_eq_true h

private lemma testBit_toMask_of_notMem {S : Finset (Fin 11)} {v : Fin 11}
    (h : v ∉ S) : (toMask S).testBit v.val = false := by
  rw [testBit_toMask]; exact decide_eq_false h

private lemma testBit_toMask_ge11 (S : Finset (Fin 11)) {k : ℕ} (hk : 11 ≤ k) :
    (toMask S).testBit k = false :=
  testBit_pack11_ge11 _ _ _ _ _ _ _ _ _ _ _ hk

private lemma toMask_injective : Function.Injective toMask := by
  intro A B h
  ext v
  have hv := congrArg (fun m => m.testBit v.val) h
  simpa [testBit_toMask] using hv

private lemma toMask_empty : toMask ∅ = 0 := by decide

private lemma toMask_union (A B : Finset (Fin 11)) : toMask (A ∪ B) = toMask A ||| toMask B := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 11
  · let v : Fin 11 := ⟨k, hk⟩
    change (toMask (A ∪ B)).testBit v.val = (toMask A ||| toMask B).testBit v.val
    simp only [Nat.testBit_or, testBit_toMask, Finset.mem_union]
    by_cases hA : v ∈ A <;> by_cases hB : v ∈ B <;> simp [hA, hB]
  · have hge : 11 ≤ k := by omega
    simp [Nat.testBit_or, testBit_toMask_ge11 _ hge]

private lemma toMask_inter (A B : Finset (Fin 11)) : toMask (A ∩ B) = toMask A &&& toMask B := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 11
  · let v : Fin 11 := ⟨k, hk⟩
    change (toMask (A ∩ B)).testBit v.val = (toMask A &&& toMask B).testBit v.val
    simp only [Nat.testBit_and, testBit_toMask, Finset.mem_inter]
    by_cases hA : v ∈ A <;> by_cases hB : v ∈ B <;> simp [hA, hB]
  · have hge : 11 ≤ k := by omega
    simp [Nat.testBit_and, testBit_toMask_ge11 _ hge]

private lemma toMask_sdiff (A B : Finset (Fin 11)) :
    toMask (A \ B) = toMask A &&& (2047 ^^^ toMask B) := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 11
  · let v : Fin 11 := ⟨k, hk⟩
    change (toMask (A \ B)).testBit v.val = (toMask A &&& (2047 ^^^ toMask B)).testBit v.val
    simp only [Nat.testBit_and, Nat.testBit_xor, testBit_2047_lt v.isLt, testBit_toMask, Finset.mem_sdiff]
    by_cases hA : v ∈ A <;> by_cases hB : v ∈ B <;> simp [hA, hB]
  · have hge : 11 ≤ k := by omega
    simp [Nat.testBit_and, testBit_toMask_ge11 _ hge]

private lemma mask_disjoint_eq_zero {A B : Finset (Fin 11)} (h : Disjoint A B) :
    (toMask A &&& toMask B) = 0 := by
  rw [← toMask_inter, Finset.disjoint_iff_inter_eq_empty.mp h, toMask_empty]

/-- 1-pass reverse-topological ancestor bitmask for `l12Dir` (`11` Bool ops!). -/
private def ancMask (pm xm : ℕ) : ℕ :=
  let a10 := pm.testBit 10 && xm.testBit 10
  let a9  := pm.testBit 9  && (xm.testBit 9  || a10)
  let a8  := pm.testBit 8  && (xm.testBit 8  || a10)
  let a7  := pm.testBit 7  && (xm.testBit 7  || a9)
  let a6  := pm.testBit 6  && (xm.testBit 6  || a7 || a8)
  let a5  := pm.testBit 5  && (xm.testBit 5  || a6 || a7)
  let a4  := pm.testBit 4  && (xm.testBit 4  || a6 || a7)
  let a3  := pm.testBit 3  && (xm.testBit 3  || a6 || a7)
  let a2  := pm.testBit 2  && (xm.testBit 2  || a5)
  let a1  := pm.testBit 1  && (xm.testBit 1  || a2 || a4)
  let a0  := pm.testBit 0  && (xm.testBit 0  || a1 || a2 || a3)
  pack11 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10

/-- 1-pass `l12Dir`-parent bitmask (`u ∈ paMask bm ↔ ∃ w ∈ bm, l12Dir u w`). -/
private def paMask (bm : ℕ) : ℕ :=
  let b1 := bm.testBit 1; let b2 := bm.testBit 2; let b3 := bm.testBit 3
  let b4 := bm.testBit 4; let b5 := bm.testBit 5; let b6 := bm.testBit 6
  let b7 := bm.testBit 7; let b8 := bm.testBit 8; let b9 := bm.testBit 9
  let b10 := bm.testBit 10
  pack11 (b1 || b2 || b3) (b2 || b4) b5 (b6 || b7) (b6 || b7) (b6 || b7) (b7 || b8) b9 b10 b10 false

private lemma testBit_paMask (B : Finset (Fin 11)) (v : Fin 11) :
    (paMask (toMask B)).testBit v.val = decide (∃ w ∈ B, l12Dir v w) := by
  apply Bool.eq_iff_iff.mpr
  simp only [paMask, testBit_pack11, decide_eq_true_eq]
  fin_cases v
  all_goals
    simp only [Bool.or_eq_true, Bool.false_eq_true]
  · change (((toMask B).testBit (1 : Fin 11).val = true ∨ (toMask B).testBit (2 : Fin 11).val = true) ∨
      (toMask B).testBit (3 : Fin 11).val = true) ↔ ∃ w ∈ B, l12Dir 0 w
    simp only [testBit_toMask, decide_eq_true_eq]
    exact ⟨fun h => by rcases h with (h | h) | h; exact ⟨1, h, by decide⟩; exact ⟨2, h, by decide⟩; exact ⟨3, h, by decide⟩,
           fun ⟨w, hw, hvw⟩ => by fin_cases w <;> simp [l12Dir] at hvw <;> first | exact Or.inl (Or.inl hw) | exact Or.inl (Or.inr hw) | exact Or.inr hw⟩
  · change ((toMask B).testBit (2 : Fin 11).val = true ∨ (toMask B).testBit (4 : Fin 11).val = true) ↔ ∃ w ∈ B, l12Dir 1 w
    simp only [testBit_toMask, decide_eq_true_eq]
    exact ⟨fun h => by rcases h with h | h; exact ⟨2, h, by decide⟩; exact ⟨4, h, by decide⟩,
           fun ⟨w, hw, hvw⟩ => by fin_cases w <;> simp [l12Dir] at hvw <;> first | exact Or.inl hw | exact Or.inr hw⟩
  · change (toMask B).testBit (5 : Fin 11).val = true ↔ ∃ w ∈ B, l12Dir 2 w
    simp only [testBit_toMask, decide_eq_true_eq]
    exact ⟨fun h => ⟨5, h, by decide⟩, fun ⟨w, hw, hvw⟩ => by fin_cases w <;> simp [l12Dir] at hvw; exact hw⟩
  · change ((toMask B).testBit (6 : Fin 11).val = true ∨ (toMask B).testBit (7 : Fin 11).val = true) ↔ ∃ w ∈ B, l12Dir 3 w
    simp only [testBit_toMask, decide_eq_true_eq]
    exact ⟨fun h => by rcases h with h | h; exact ⟨6, h, by decide⟩; exact ⟨7, h, by decide⟩,
           fun ⟨w, hw, hvw⟩ => by fin_cases w <;> simp [l12Dir] at hvw <;> first | exact Or.inl hw | exact Or.inr hw⟩
  · change ((toMask B).testBit (6 : Fin 11).val = true ∨ (toMask B).testBit (7 : Fin 11).val = true) ↔ ∃ w ∈ B, l12Dir 4 w
    simp only [testBit_toMask, decide_eq_true_eq]
    exact ⟨fun h => by rcases h with h | h; exact ⟨6, h, by decide⟩; exact ⟨7, h, by decide⟩,
           fun ⟨w, hw, hvw⟩ => by fin_cases w <;> simp [l12Dir] at hvw <;> first | exact Or.inl hw | exact Or.inr hw⟩
  · change ((toMask B).testBit (6 : Fin 11).val = true ∨ (toMask B).testBit (7 : Fin 11).val = true) ↔ ∃ w ∈ B, l12Dir 5 w
    simp only [testBit_toMask, decide_eq_true_eq]
    exact ⟨fun h => by rcases h with h | h; exact ⟨6, h, by decide⟩; exact ⟨7, h, by decide⟩,
           fun ⟨w, hw, hvw⟩ => by fin_cases w <;> simp [l12Dir] at hvw <;> first | exact Or.inl hw | exact Or.inr hw⟩
  · change ((toMask B).testBit (7 : Fin 11).val = true ∨ (toMask B).testBit (8 : Fin 11).val = true) ↔ ∃ w ∈ B, l12Dir 6 w
    simp only [testBit_toMask, decide_eq_true_eq]
    exact ⟨fun h => by rcases h with h | h; exact ⟨7, h, by decide⟩; exact ⟨8, h, by decide⟩,
           fun ⟨w, hw, hvw⟩ => by fin_cases w <;> simp [l12Dir] at hvw <;> first | exact Or.inl hw | exact Or.inr hw⟩
  · change (toMask B).testBit (9 : Fin 11).val = true ↔ ∃ w ∈ B, l12Dir 7 w
    simp only [testBit_toMask, decide_eq_true_eq]
    exact ⟨fun h => ⟨9, h, by decide⟩, fun ⟨w, hw, hvw⟩ => by fin_cases w <;> simp [l12Dir] at hvw; exact hw⟩
  · change (toMask B).testBit (10 : Fin 11).val = true ↔ ∃ w ∈ B, l12Dir 8 w
    simp only [testBit_toMask, decide_eq_true_eq]
    exact ⟨fun h => ⟨10, h, by decide⟩, fun ⟨w, hw, hvw⟩ => by fin_cases w <;> simp [l12Dir] at hvw; exact hw⟩
  · change (toMask B).testBit (10 : Fin 11).val = true ↔ ∃ w ∈ B, l12Dir 9 w
    simp only [testBit_toMask, decide_eq_true_eq]
    exact ⟨fun h => ⟨10, h, by decide⟩, fun ⟨w, hw, hvw⟩ => by fin_cases w <;> simp [l12Dir] at hvw; exact hw⟩
  · exact ⟨False.elim, fun ⟨w, _, hvw⟩ => by fin_cases w <;> simp [l12Dir] at hvw⟩

private lemma mask_pa_compl_eq_zero {A B X : Finset (Fin 11)}
    (h : ∀ u ∈ A, ∀ w ∈ B, l12Dir u w → u ∈ X) :
    ((toMask A &&& paMask (toMask B)) &&& (2047 ^^^ toMask X)) = 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 11
  · let v : Fin 11 := ⟨k, hk⟩
    change (((toMask A &&& paMask (toMask B)) &&& (2047 ^^^ toMask X)).testBit v.val) = (0 : ℕ).testBit v.val
    simp only [Nat.testBit_and, Nat.testBit_xor, testBit_2047_lt v.isLt, testBit_toMask, testBit_paMask, Nat.zero_testBit]
    by_cases hA : v ∈ A
    · by_cases hE : ∃ w ∈ B, l12Dir v w
      · rcases hE with ⟨w, hw, hvw⟩
        have hvX : v ∈ X := h v hA w hw hvw
        simp [hA, hvX]
      · simp [hE]
    · simp [hA]
  · have hge : 11 ≤ k := by omega
    simp [Nat.testBit_and, testBit_toMask_ge11 A hge]

private lemma mask_no_edge_eq_zero {A B : Finset (Fin 11)}
    (h : ∀ u ∈ A, ∀ w ∈ B, ¬ l12Dir u w) :
    (toMask A &&& paMask (toMask B)) = 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 11
  · let v : Fin 11 := ⟨k, hk⟩
    change ((toMask A &&& paMask (toMask B)).testBit v.val) = (0 : ℕ).testBit v.val
    simp only [Nat.testBit_and, testBit_toMask, testBit_paMask, Nat.zero_testBit]
    by_cases hA : v ∈ A
    · have hne : ¬ ∃ w ∈ B, l12Dir v w := fun ⟨w, hw, hvw⟩ => h v hA w hw hvw
      simp [hne]
    · simp [hA]
  · have hge : 11 ≤ k := by omega
    simp [Nat.testBit_and, testBit_toMask_ge11 A hge]

private def openMask (xm pm bm : ℕ) : ℕ :=
  bm &&& (xm ||| paMask (pm &&& (2047 ^^^ bm)))

private def submasksAux : List ℕ → ℕ → List ℕ
  | [], _ => [0]
  | b :: bs, m =>
    let rest := submasksAux bs m
    if m.testBit b then rest ++ rest.map (fun s => s ||| (1 <<< b)) else rest

private def submasks (m : ℕ) : List ℕ :=
  submasksAux [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] m

private lemma mem_submasksAux (bs : List ℕ) (hbs : ∀ b ∈ bs, b < 11) (m s : ℕ)
    (hs : ∀ k, s.testBit k = true → k ∈ bs ∧ m.testBit k = true) :
    s ∈ submasksAux bs m := by
  induction bs generalizing s with
  | nil =>
    have hs0 : s = 0 := by
      apply Nat.eq_of_testBit_eq; intro k
      cases h : s.testBit k with
      | false => simp
      | true => exact False.elim (by simpa using (hs k h).1)
    simp [submasksAux, hs0]
  | cons b bs ih =>
    have hb11 : b < 11 := hbs b (by simp)
    have hbs' : ∀ x ∈ bs, x < 11 := fun x hx => hbs x (by simp [hx])
    dsimp only [submasksAux]
    cases hsb : s.testBit b with
    | false =>
      have hmem : s ∈ submasksAux bs m := ih hbs' s fun k hk => by
        have h1 := hs k hk
        refine ⟨?_, h1.2⟩
        rcases List.mem_cons.mp h1.1 with rfl | hmem'
        · rw [hsb] at hk; cases hk
        · exact hmem'
      split
      · exact List.mem_append_left _ hmem
      · exact hmem
    | true =>
      have hmb : m.testBit b = true := (hs b hsb).2
      simp only [hmb, ↓reduceIte]
      let s' : ℕ := s &&& (2047 ^^^ (1 <<< b))
      have hs'_bit : ∀ k, s'.testBit k = (s.testBit k && decide (k ≠ b)) := by
        intro k
        by_cases hk : k < 11
        · have h1 : ((1 : ℕ) <<< b).testBit k = decide (b = k) := by
            have := testBit_bit_eq ⟨b, hb11⟩ ⟨k, hk⟩ true
            simpa [Fin.ext_iff] using this
          simp only [s', Nat.testBit_and, Nat.testBit_xor, testBit_2047_lt hk, h1]
          by_cases hkb : k = b
          · subst hkb; simp
          · have hbk : b ≠ k := Ne.symm hkb; simp [hkb, hbk]
        · have hsk : s.testBit k = false := by
            cases h : s.testBit k with
            | false => rfl
            | true => exact False.elim (by have := hbs k (hs k h).1; omega)
          simp [s', Nat.testBit_and, hsk]
      have hs'_mem : s' ∈ submasksAux bs m := ih hbs' s' fun k hk => by
        rw [hs'_bit] at hk
        have h1 : s.testBit k = true := by cases h : s.testBit k <;> simp_all
        have hne : k ≠ b := by by_cases h : k = b <;> simp_all
        exact ⟨(List.mem_cons.mp (hs k h1).1).resolve_left hne, (hs k h1).2⟩
      have hs_eq : s' ||| (1 <<< b) = s := by
        apply Nat.eq_of_testBit_eq; intro k
        by_cases hk : k < 11
        · have h1 : ((1 : ℕ) <<< b).testBit k = decide (b = k) := by
            have := testBit_bit_eq ⟨b, hb11⟩ ⟨k, hk⟩ true
            simpa [Fin.ext_iff] using this
          simp only [Nat.testBit_or, hs'_bit, h1]
          by_cases hkb : k = b
          · subst hkb; simp [hsb]
          · have hbk : b ≠ k := Ne.symm hkb; simp [hkb, hbk]
        · have hge : 11 ≤ k := by omega
          have h1 : ((1 : ℕ) <<< b).testBit k = false := by
            have := testBit_bit_ge11 ⟨b, hb11⟩ true hge
            simpa using this
          have hsk : s.testBit k = false := by
            cases h : s.testBit k with
            | false => rfl
            | true => exact False.elim (by have := hbs k (hs k h).1; omega)
          simp [Nat.testBit_or, hs'_bit, h1, hsk]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨s', hs'_mem, hs_eq⟩)

private lemma mem_submasks_of_subset {A B : Finset (Fin 11)} (hAB : A ⊆ B) :
    toMask A ∈ submasks (toMask B) := by
  apply mem_submasksAux _ (by decide)
  intro k hk
  by_cases hk11 : k < 11
  · let v : Fin 11 := ⟨k, hk11⟩
    have hvA : v ∈ A := by
      have h := testBit_toMask A v; rw [hk] at h; exact of_decide_eq_true h.symm
    have hvB : (toMask B).testBit k = true := by
      change (toMask B).testBit v.val = true; rw [testBit_toMask]; exact decide_eq_true (hAB hvA)
    exact ⟨by interval_cases k <;> decide, hvB⟩
  · have hge : 11 ≤ k := by omega
    rw [testBit_toMask_ge11 A hge] at hk; cases hk

/-- Computable exact `ancIn` for `l12Dir` via 1-pass reverse-topological bitmask! -/
private def l12AncIn (P X : Finset (Fin 11)) : Finset (Fin 11) :=
  Finset.univ.filter (fun v : Fin 11 => (ancMask (toMask P) (toMask X)).testBit v.val = true)

private lemma toMask_l12AncIn (P X : Finset (Fin 11)) :
    toMask (l12AncIn P X) = ancMask (toMask P) (toMask X) := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 11
  · let v : Fin 11 := ⟨k, hk⟩
    change (toMask (l12AncIn P X)).testBit v.val = (ancMask (toMask P) (toMask X)).testBit v.val
    rw [testBit_toMask]
    simp only [l12AncIn, Finset.mem_filter, Finset.mem_univ, true_and]
    cases (ancMask (toMask P) (toMask X)).testBit v.val <;> rfl
  · have hge : 11 ≤ k := by omega
    rw [testBit_toMask_ge11 _ hge]
    exact (testBit_pack11_ge11 _ _ _ _ _ _ _ _ _ _ _ hge).symm

/-- Computable `openIdx` for `l12Dir`. -/
private def openIdx11 (X P B : Finset (Fin 11)) : Finset (Fin 11) :=
  B.filter (fun v => v ∈ X ∨ ∃ w ∈ P \ B, l12Dir v w)

private lemma toMask_openIdx11 (X P B : Finset (Fin 11)) :
    toMask (openIdx11 X P B) = openMask (toMask X) (toMask P) (toMask B) := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 11
  · let v : Fin 11 := ⟨k, hk⟩
    change (toMask (openIdx11 X P B)).testBit v.val =
      (openMask (toMask X) (toMask P) (toMask B)).testBit v.val
    rw [openMask, ← toMask_sdiff]
    simp only [Nat.testBit_and, Nat.testBit_or, testBit_toMask, testBit_paMask, openIdx11,
      Finset.mem_filter]
    by_cases hB : v ∈ B <;> by_cases hX : v ∈ X <;> by_cases hE : ∃ w ∈ P \ B, l12Dir v w <;>
      simp [hB, hX]
  · have hge : 11 ≤ k := by omega
    rw [testBit_toMask_ge11 _ hge]
    simp [openMask, Nat.testBit_and, testBit_toMask_ge11 _ hge]

private lemma ancIn_eq_l12AncIn {U : Type} [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph (Fin 11) U} (hdir : G.dir = l12Dir) (P X : Finset (Fin 11)) :
    G.ancIn P X = l12AncIn P X := by
  have hstep : ∀ v : Fin 11, v ∈ G.ancIn P X ↔ v ∈ P ∧ (v ∈ X ∨ ∃ w, l12Dir v w ∧ w ∈ G.ancIn P X) := by
    intro v; constructor
    · intro hv
      refine ⟨G.ancIn_subset P X hv, ?_⟩
      rcases G.mem_ancIn_iff.mp hv with ⟨x, hx, _, hp⟩
      rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hvw, hwx⟩
      · exact Or.inl (Finset.mem_inter.mp hx).1
      · exact Or.inr ⟨w, hdir ▸ hvw.2.2, G.mem_ancIn_iff.mpr ⟨x, hx, hvw.2.1, hwx⟩⟩
    · rintro ⟨hvP, hvX | ⟨w, hvw, hwA⟩⟩
      · exact G.inter_subset_ancIn P X (Finset.mem_inter.mpr ⟨hvX, hvP⟩)
      · exact G.ancIn_closed hvP hwA (hdir ▸ hvw)
  have hb : ∀ S (v : Fin 11), (toMask S).testBit v.val = true ↔ v ∈ S := fun S v => by
    rw [testBit_toMask, decide_eq_true_iff]
  have hb0  : ∀ S, (toMask S).testBit 0  = true ↔ (0 : Fin 11)  ∈ S := fun S => hb S 0
  have hb1  : ∀ S, (toMask S).testBit 1  = true ↔ (1 : Fin 11)  ∈ S := fun S => hb S 1
  have hb2  : ∀ S, (toMask S).testBit 2  = true ↔ (2 : Fin 11)  ∈ S := fun S => hb S 2
  have hb3  : ∀ S, (toMask S).testBit 3  = true ↔ (3 : Fin 11)  ∈ S := fun S => hb S 3
  have hb4  : ∀ S, (toMask S).testBit 4  = true ↔ (4 : Fin 11)  ∈ S := fun S => hb S 4
  have hb5  : ∀ S, (toMask S).testBit 5  = true ↔ (5 : Fin 11)  ∈ S := fun S => hb S 5
  have hb6  : ∀ S, (toMask S).testBit 6  = true ↔ (6 : Fin 11)  ∈ S := fun S => hb S 6
  have hb7  : ∀ S, (toMask S).testBit 7  = true ↔ (7 : Fin 11)  ∈ S := fun S => hb S 7
  have hb8  : ∀ S, (toMask S).testBit 8  = true ↔ (8 : Fin 11)  ∈ S := fun S => hb S 8
  have hb9  : ∀ S, (toMask S).testBit 9  = true ↔ (9 : Fin 11)  ∈ S := fun S => hb S 9
  have hb10 : ∀ S, (toMask S).testBit 10 = true ↔ (10 : Fin 11) ∈ S := fun S => hb S 10
  have hno10 : ∀ w, ¬ l12Dir 10 w := fun w h => by fin_cases w <;> simp [l12Dir] at h
  have hch9 : ∀ w, l12Dir 9 w ↔ w = 10 := fun w => by fin_cases w <;> decide
  have hch8 : ∀ w, l12Dir 8 w ↔ w = 10 := fun w => by fin_cases w <;> decide
  have hch7 : ∀ w, l12Dir 7 w ↔ w = 9 := fun w => by fin_cases w <;> decide
  have hch6 : ∀ w, l12Dir 6 w ↔ w = 7 ∨ w = 8 := fun w => by fin_cases w <;> decide
  have hch5 : ∀ w, l12Dir 5 w ↔ w = 6 ∨ w = 7 := fun w => by fin_cases w <;> decide
  have hch4 : ∀ w, l12Dir 4 w ↔ w = 6 ∨ w = 7 := fun w => by fin_cases w <;> decide
  have hch3 : ∀ w, l12Dir 3 w ↔ w = 6 ∨ w = 7 := fun w => by fin_cases w <;> decide
  have hch2 : ∀ w, l12Dir 2 w ↔ w = 5 := fun w => by fin_cases w <;> decide
  have hch1 : ∀ w, l12Dir 1 w ↔ w = 2 ∨ w = 4 := fun w => by fin_cases w <;> decide
  have hch0 : ∀ w, l12Dir 0 w ↔ w = 1 ∨ w = 2 ∨ w = 3 := fun w => by fin_cases w <;> decide
  have hex2 : ∀ (c d : Fin 11) (Q : Fin 11 → Prop),
      (∃ w, (w = c ∨ w = d) ∧ Q w) ↔ Q c ∨ Q d := fun c d Q =>
    ⟨fun ⟨_, h, hw⟩ => by rcases h with rfl | rfl; exact Or.inl hw; exact Or.inr hw,
     fun h => by rcases h with hc | hd; exact ⟨c, Or.inl rfl, hc⟩; exact ⟨d, Or.inr rfl, hd⟩⟩
  let pm := toMask P; let xm := toMask X
  let a10 := pm.testBit 10 && xm.testBit 10
  let a9  := pm.testBit 9  && (xm.testBit 9  || a10)
  let a8  := pm.testBit 8  && (xm.testBit 8  || a10)
  let a7  := pm.testBit 7  && (xm.testBit 7  || a9)
  let a6  := pm.testBit 6  && (xm.testBit 6  || a7 || a8)
  let a5  := pm.testBit 5  && (xm.testBit 5  || a6 || a7)
  let a4  := pm.testBit 4  && (xm.testBit 4  || a6 || a7)
  let a3  := pm.testBit 3  && (xm.testBit 3  || a6 || a7)
  let a2  := pm.testBit 2  && (xm.testBit 2  || a5)
  let a1  := pm.testBit 1  && (xm.testBit 1  || a2 || a4)
  let a0  := pm.testBit 0  && (xm.testBit 0  || a1 || a2 || a3)
  have hand_or2 : ∀ (p x y z : Bool),
      (p = true ∧ (x = true ∨ y = true ∨ z = true)) ↔ (p && (x || y || z)) = true := by
    intro p x y z; cases p <;> cases x <;> cases y <;> cases z <;> decide
  have hand_or3 : ∀ (p x y z w : Bool),
      (p = true ∧ (x = true ∨ y = true ∨ z = true ∨ w = true)) ↔ (p && (x || y || z || w)) = true := by
    intro p x y z w; cases p <;> cases x <;> cases y <;> cases z <;> cases w <;> decide
  have e10 : (10 : Fin 11) ∈ G.ancIn P X ↔ a10 = true := by
    simp [hstep 10, hno10, a10, pm, xm, hb10]
  have e9 : (9 : Fin 11) ∈ G.ancIn P X ↔ a9 = true := by
    simp [hstep 9, hch9, e10, a9, pm, xm, hb9]
  have e8 : (8 : Fin 11) ∈ G.ancIn P X ↔ a8 = true := by
    simp [hstep 8, hch8, e10, a8, pm, xm, hb8]
  have e7 : (7 : Fin 11) ∈ G.ancIn P X ↔ a7 = true := by
    simp [hstep 7, hch7, e9, a7, pm, xm, hb7]
  have e6 : (6 : Fin 11) ∈ G.ancIn P X ↔ a6 = true := by
    simp only [hstep 6, hch6, hex2, e7, e8, ← hb6]; exact hand_or2 _ _ _ _
  have e5 : (5 : Fin 11) ∈ G.ancIn P X ↔ a5 = true := by
    simp only [hstep 5, hch5, hex2, e6, e7, ← hb5]; exact hand_or2 _ _ _ _
  have e4 : (4 : Fin 11) ∈ G.ancIn P X ↔ a4 = true := by
    simp only [hstep 4, hch4, hex2, e6, e7, ← hb4]; exact hand_or2 _ _ _ _
  have e3 : (3 : Fin 11) ∈ G.ancIn P X ↔ a3 = true := by
    simp only [hstep 3, hch3, hex2, e6, e7, ← hb3]; exact hand_or2 _ _ _ _
  have e2 : (2 : Fin 11) ∈ G.ancIn P X ↔ a2 = true := by
    simp [hstep 2, hch2, e5, a2, pm, xm, hb2]
  have e1 : (1 : Fin 11) ∈ G.ancIn P X ↔ a1 = true := by
    simp only [hstep 1, hch1, hex2, e2, e4, ← hb1]; exact hand_or2 _ _ _ _
  have e0 : (0 : Fin 11) ∈ G.ancIn P X ↔ a0 = true := by
    simp only [hstep 0, hch0, ← hb0]
    rw [show (∃ w, (w = 1 ∨ w = 2 ∨ w = 3) ∧ w ∈ G.ancIn P X) ↔
        (1 : Fin 11) ∈ G.ancIn P X ∨ (2 : Fin 11) ∈ G.ancIn P X ∨ (3 : Fin 11) ∈ G.ancIn P X from
      ⟨fun ⟨_, h, hw⟩ => by rcases h with rfl | rfl | rfl; exact Or.inl hw; exact Or.inr (Or.inl hw); exact Or.inr (Or.inr hw),
       fun h => by rcases h with h1 | h2 | h3; exact ⟨1, Or.inl rfl, h1⟩; exact ⟨2, Or.inr (Or.inl rfl), h2⟩; exact ⟨3, Or.inr (Or.inr rfl), h3⟩⟩,
      e1, e2, e3]
    exact hand_or3 _ _ _ _ _
  ext v
  simp only [l12AncIn, Finset.mem_filter, Finset.mem_univ, true_and, ancMask, testBit_pack11]
  fin_cases v
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5
  · exact e6
  · exact e7
  · exact e8
  · exact e9
  · exact e10

private lemma openIdx_eq_openIdx11 {U : Type} [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph (Fin 11) U} (hdir : G.dir = l12Dir) (X P B : Finset (Fin 11)) :
    openIdx G X P B = openIdx11 X P B := by
  ext v; simp [openIdx, openIdx11, paSet, hdir]

private lemma l12AncIn_eq_G11 (P X : Finset (Fin 11)) :
    l12AncIn P X = G11_L12_3Anchor.ancIn P X :=
  (ancIn_eq_l12AncIn (G := G11_L12_3Anchor) rfl P X).symm

private lemma l12AncIn_subset (P X : Finset (Fin 11)) : l12AncIn P X ⊆ P := by
  rw [l12AncIn_eq_G11]; exact G11_L12_3Anchor.ancIn_subset P X

private lemma inter_subset_l12AncIn (P X : Finset (Fin 11)) : X ∩ P ⊆ l12AncIn P X := by
  rw [l12AncIn_eq_G11]; exact G11_L12_3Anchor.inter_subset_ancIn P X

private lemma subset_l12AncIn {P X : Finset (Fin 11)} (hXP : X ⊆ P) : X ⊆ l12AncIn P X := by
  rw [l12AncIn_eq_G11]; exact G11_L12_3Anchor.subset_ancIn hXP

private lemma l12AncIn_closed {P X : Finset (Fin 11)} {u v : Fin 11}
    (hu : u ∈ P) (hv : v ∈ l12AncIn P X) (huv : l12Dir u v) : u ∈ l12AncIn P X := by
  rw [l12AncIn_eq_G11] at hv ⊢; exact G11_L12_3Anchor.ancIn_closed hu hv huv

private lemma l12AncIn_ancIn_sub {P X' X : Finset (Fin 11)} (hX' : X' ⊆ X) :
    l12AncIn (l12AncIn P X) X' = l12AncIn P X' := by
  rw [l12AncIn_eq_G11, l12AncIn_eq_G11, l12AncIn_eq_G11]
  apply Finset.Subset.antisymm
  · intro u hu
    rcases G11_L12_3Anchor.mem_ancIn_iff.mp hu with ⟨v, hv, huA, hp⟩
    have hsub := G11_L12_3Anchor.ancIn_subset P X
    have hlift : ∀ a b, Relation.ReflTransGen (G11_L12_3Anchor.dirIn (G11_L12_3Anchor.ancIn P X)) a b →
        Relation.ReflTransGen (G11_L12_3Anchor.dirIn P) a b := by
      intro a b hp'; induction hp' with
      | refl => exact .refl
      | tail _ hbc ih => exact .tail ih ⟨hsub hbc.1, hsub hbc.2.1, hbc.2.2⟩
    exact G11_L12_3Anchor.mem_ancIn_iff.mpr
      ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hsub (Finset.mem_inter.mp hv).2⟩, hsub huA, hlift u v hp⟩
  · intro u hu
    rcases G11_L12_3Anchor.mem_ancIn_iff.mp hu with ⟨v, hv, _, hp⟩
    have hlift : ∀ a, Relation.ReflTransGen (G11_L12_3Anchor.dirIn P) a v →
        a ∈ G11_L12_3Anchor.ancIn P X ∧
        Relation.ReflTransGen (G11_L12_3Anchor.dirIn (G11_L12_3Anchor.ancIn P X)) a v := by
      intro a hp'; induction hp' using Relation.ReflTransGen.head_induction_on with
      | refl =>
        exact ⟨G11_L12_3Anchor.inter_subset_ancIn P X
          (Finset.mem_inter.mpr ⟨hX' (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2⟩), .refl⟩
      | @head p q hpq _ ih =>
        have hpA := G11_L12_3Anchor.ancIn_closed hpq.1 ih.1 hpq.2.2
        exact ⟨hpA, .head ⟨hpA, ih.1, hpq.2.2⟩ ih.2⟩
    rcases hlift u hp with ⟨huA, hpA⟩
    have hvA : v ∈ X' ∩ G11_L12_3Anchor.ancIn P X :=
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1,
        G11_L12_3Anchor.inter_subset_ancIn P X
          (Finset.mem_inter.mpr ⟨hX' (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2⟩)⟩
    exact G11_L12_3Anchor.mem_ancIn_iff.mpr ⟨v, hvA, huA, hpA⟩

/-- The **exact 37 canonical pairs `S37`** of the TC closure of `(G11_L12_3Anchor, 𝒟12)`. -/
private def S37 : Finset (Finset (Fin 11) × Finset (Fin 11)) :=
  { (∅, ∅),
    ({3}, {0, 3}),
    ({2}, {0, 1, 2}),
    ({4}, {0, 1, 4}),
    ({7}, {3, 6, 7}),
    ({8}, {3, 6, 8}),
    ({6}, {4, 5, 6}),
    ({10}, {8, 9, 10}),
    ({2, 3}, {0, 1, 2, 3}),
    ({2, 4}, {0, 1, 2, 4}),
    ({3, 4}, {0, 1, 3, 4}),
    ({8}, {3, 4, 6, 8}),
    ({7, 8}, {3, 6, 7, 8}),
    ({2, 3, 4}, {0, 1, 2, 3, 4}),
    ({6}, {0, 3, 4, 5, 6}),
    ({3, 6}, {0, 3, 4, 5, 6}),
    ({3, 10}, {0, 3, 8, 9, 10}),
    ({9}, {3, 4, 6, 7, 9}),
    ({9}, {4, 5, 6, 7, 9}),
    ({6, 9}, {4, 5, 6, 7, 9}),
    ({2, 10}, {0, 1, 2, 8, 9, 10}),
    ({4, 10}, {0, 1, 4, 8, 9, 10}),
    ({8, 9}, {3, 4, 6, 7, 8, 9}),
    ({10}, {4, 5, 6, 8, 9, 10}),
    ({6, 10}, {4, 5, 6, 8, 9, 10}),
    ({2, 3, 10}, {0, 1, 2, 3, 8, 9, 10}),
    ({2, 4, 10}, {0, 1, 2, 4, 8, 9, 10}),
    ({3, 4, 10}, {0, 1, 3, 4, 8, 9, 10}),
    ({9}, {0, 3, 4, 5, 6, 7, 9}),
    ({3, 9}, {0, 3, 4, 5, 6, 7, 9}),
    ({6, 9}, {0, 3, 4, 5, 6, 7, 9}),
    ({3, 6, 9}, {0, 3, 4, 5, 6, 7, 9}),
    ({2, 3, 4, 10}, {0, 1, 2, 3, 4, 8, 9, 10}),
    ({10}, {0, 3, 4, 5, 6, 8, 9, 10}),
    ({3, 10}, {0, 3, 4, 5, 6, 8, 9, 10}),
    ({6, 10}, {0, 3, 4, 5, 6, 8, 9, 10}),
    ({3, 6, 10}, {0, 3, 4, 5, 6, 8, 9, 10}) }

/-- The **exact 6 canonical non-`S37` pairs `Sur6`** that survive unconditional `GF(2)` parity! -/
private def Sur6 : Finset (Finset (Fin 11) × Finset (Fin 11)) :=
  { ({10}, {0, 1, 3, 4, 5, 6, 8, 9, 10}),
    ({10}, {0, 1, 2, 3, 4, 5, 6, 8, 9, 10}),
    ({2, 10}, {0, 1, 2, 3, 4, 5, 6, 8, 9, 10}),
    ({10}, {0, 1, 3, 4, 5, 6, 7, 8, 9, 10}),
    ({10}, {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10}),
    ({2, 10}, {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10}) }

/-- Exact 11-bit `Nat` mask list for `S37` (for instant kernel `decide`!). -/
private def S37Mask : List (ℕ × ℕ) :=
  [(0, 0), (8, 9), (4, 7), (16, 19), (128, 200), (256, 328), (64, 112), (1024, 1792),
   (12, 15), (20, 23), (24, 27), (256, 344), (384, 456), (28, 31), (64, 121), (72, 121),
   (1032, 1801), (512, 728), (512, 752), (576, 752), (1028, 1799), (1040, 1811), (768, 984),
   (1024, 1904), (1088, 1904), (1036, 1807), (1044, 1815), (1048, 1819), (512, 761), (520, 761),
   (576, 761), (584, 761), (1052, 1823), (1024, 1913), (1032, 1913), (1088, 1913), (1096, 1913)]

/-- Exact 11-bit `Nat` mask list for `Sur6`. -/
private def Sur6Mask : List (ℕ × ℕ) :=
  [(1024, 1915), (1024, 1919), (1028, 1919), (1024, 2043), (1024, 2047), (1028, 2047)]

private lemma mem_S37_iff_mask (X P : Finset (Fin 11)) :
    (X, P) ∈ S37 ↔ (toMask X, toMask P) ∈ S37Mask := by
  have hinj : ∀ A B : Finset (Fin 11), (X = A ∧ P = B) ↔ (toMask X = toMask A ∧ toMask P = toMask B) :=
    fun A B => and_congr toMask_injective.eq_iff.symm toMask_injective.eq_iff.symm
  simp only [S37, S37Mask, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq, hinj]
  have h0 : toMask (∅ : Finset (Fin 11)) = 0 := by decide
  have h1 : toMask ({3} : Finset (Fin 11)) = 8 := by decide
  have h2 : toMask ({0, 3} : Finset (Fin 11)) = 9 := by decide
  have h3 : toMask ({2} : Finset (Fin 11)) = 4 := by decide
  have h4 : toMask ({0, 1, 2} : Finset (Fin 11)) = 7 := by decide
  have h5 : toMask ({4} : Finset (Fin 11)) = 16 := by decide
  have h6 : toMask ({0, 1, 4} : Finset (Fin 11)) = 19 := by decide
  have h7 : toMask ({7} : Finset (Fin 11)) = 128 := by decide
  have h8 : toMask ({3, 6, 7} : Finset (Fin 11)) = 200 := by decide
  have h9 : toMask ({8} : Finset (Fin 11)) = 256 := by decide
  have h10 : toMask ({3, 6, 8} : Finset (Fin 11)) = 328 := by decide
  have h11 : toMask ({6} : Finset (Fin 11)) = 64 := by decide
  have h12 : toMask ({4, 5, 6} : Finset (Fin 11)) = 112 := by decide
  have h13 : toMask ({10} : Finset (Fin 11)) = 1024 := by decide
  have h14 : toMask ({8, 9, 10} : Finset (Fin 11)) = 1792 := by decide
  have h15 : toMask ({2, 3} : Finset (Fin 11)) = 12 := by decide
  have h16 : toMask ({0, 1, 2, 3} : Finset (Fin 11)) = 15 := by decide
  have h17 : toMask ({2, 4} : Finset (Fin 11)) = 20 := by decide
  have h18 : toMask ({0, 1, 2, 4} : Finset (Fin 11)) = 23 := by decide
  have h19 : toMask ({3, 4} : Finset (Fin 11)) = 24 := by decide
  have h20 : toMask ({0, 1, 3, 4} : Finset (Fin 11)) = 27 := by decide
  have h21 : toMask ({3, 4, 6, 8} : Finset (Fin 11)) = 344 := by decide
  have h22 : toMask ({7, 8} : Finset (Fin 11)) = 384 := by decide
  have h23 : toMask ({3, 6, 7, 8} : Finset (Fin 11)) = 456 := by decide
  have h24 : toMask ({2, 3, 4} : Finset (Fin 11)) = 28 := by decide
  have h25 : toMask ({0, 1, 2, 3, 4} : Finset (Fin 11)) = 31 := by decide
  have h26 : toMask ({0, 3, 4, 5, 6} : Finset (Fin 11)) = 121 := by decide
  have h27 : toMask ({3, 6} : Finset (Fin 11)) = 72 := by decide
  have h28 : toMask ({3, 10} : Finset (Fin 11)) = 1032 := by decide
  have h29 : toMask ({0, 3, 8, 9, 10} : Finset (Fin 11)) = 1801 := by decide
  have h30 : toMask ({9} : Finset (Fin 11)) = 512 := by decide
  have h31 : toMask ({3, 4, 6, 7, 9} : Finset (Fin 11)) = 728 := by decide
  have h32 : toMask ({4, 5, 6, 7, 9} : Finset (Fin 11)) = 752 := by decide
  have h33 : toMask ({6, 9} : Finset (Fin 11)) = 576 := by decide
  have h34 : toMask ({2, 10} : Finset (Fin 11)) = 1028 := by decide
  have h35 : toMask ({0, 1, 2, 8, 9, 10} : Finset (Fin 11)) = 1799 := by decide
  have h36 : toMask ({4, 10} : Finset (Fin 11)) = 1040 := by decide
  have h37 : toMask ({0, 1, 4, 8, 9, 10} : Finset (Fin 11)) = 1811 := by decide
  have h38 : toMask ({8, 9} : Finset (Fin 11)) = 768 := by decide
  have h39 : toMask ({3, 4, 6, 7, 8, 9} : Finset (Fin 11)) = 984 := by decide
  have h40 : toMask ({4, 5, 6, 8, 9, 10} : Finset (Fin 11)) = 1904 := by decide
  have h41 : toMask ({6, 10} : Finset (Fin 11)) = 1088 := by decide
  have h42 : toMask ({2, 3, 10} : Finset (Fin 11)) = 1036 := by decide
  have h43 : toMask ({0, 1, 2, 3, 8, 9, 10} : Finset (Fin 11)) = 1807 := by decide
  have h44 : toMask ({2, 4, 10} : Finset (Fin 11)) = 1044 := by decide
  have h45 : toMask ({0, 1, 2, 4, 8, 9, 10} : Finset (Fin 11)) = 1815 := by decide
  have h46 : toMask ({3, 4, 10} : Finset (Fin 11)) = 1048 := by decide
  have h47 : toMask ({0, 1, 3, 4, 8, 9, 10} : Finset (Fin 11)) = 1819 := by decide
  have h48 : toMask ({0, 3, 4, 5, 6, 7, 9} : Finset (Fin 11)) = 761 := by decide
  have h49 : toMask ({3, 9} : Finset (Fin 11)) = 520 := by decide
  have h50 : toMask ({3, 6, 9} : Finset (Fin 11)) = 584 := by decide
  have h51 : toMask ({2, 3, 4, 10} : Finset (Fin 11)) = 1052 := by decide
  have h52 : toMask ({0, 1, 2, 3, 4, 8, 9, 10} : Finset (Fin 11)) = 1823 := by decide
  have h53 : toMask ({0, 3, 4, 5, 6, 8, 9, 10} : Finset (Fin 11)) = 1913 := by decide
  have h54 : toMask ({3, 6, 10} : Finset (Fin 11)) = 1096 := by decide
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54]

private lemma mem_Sur6_iff_mask (X P : Finset (Fin 11)) :
    (X, P) ∈ Sur6 ↔ (toMask X, toMask P) ∈ Sur6Mask := by
  have hinj : ∀ A B : Finset (Fin 11), (X = A ∧ P = B) ↔ (toMask X = toMask A ∧ toMask P = toMask B) :=
    fun A B => and_congr toMask_injective.eq_iff.symm toMask_injective.eq_iff.symm
  simp only [Sur6, Sur6Mask, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq, hinj]
  have h1 : toMask ({10} : Finset (Fin 11)) = 1024 := by decide
  have h2 : toMask ({2, 10} : Finset (Fin 11)) = 1028 := by decide
  have h3 : toMask ({0, 1, 3, 4, 5, 6, 8, 9, 10} : Finset (Fin 11)) = 1915 := by decide
  have h4 : toMask ({0, 1, 2, 3, 4, 5, 6, 8, 9, 10} : Finset (Fin 11)) = 1919 := by decide
  have h5 : toMask ({0, 1, 3, 4, 5, 6, 7, 8, 9, 10} : Finset (Fin 11)) = 2043 := by decide
  have h6 : toMask ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset (Fin 11)) = 2047 := by decide
  simp only [h1, h2, h3, h4, h5, h6]

/-- **Parametric Exact Level-11 Invariant `Inv12`:** completely independent of the latent type `U`! -/
private def Inv12 (X P : Finset (Fin 11)) : Prop :=
  (X ∩ P, l12AncIn P (X ∩ P)) ∈ S37

private lemma inv12_target_false : ¬ Inv12 {10} Finset.univ := by
  unfold Inv12; rw [mem_S37_iff_mask, toMask_l12AncIn]; decide

private lemma inv12_input {p : Finset (Fin 11) × Finset (Fin 11)} (hp : p ∈ 𝒟12) :
    Inv12 p.1 (Finset.univ \ p.2) := by
  simp only [𝒟12, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    (unfold Inv12; rw [mem_S37_iff_mask, toMask_l12AncIn]; decide)

private lemma inv12_empty (P : Finset (Fin 11)) : Inv12 ∅ P := by
  unfold Inv12
  have h1 : (∅ : Finset (Fin 11)) ∩ P = ∅ := Finset.empty_inter P
  have h2 : l12AncIn P ∅ = ∅ := by
    rw [l12AncIn_eq_G11]; ext v; simp [G11_L12_3Anchor.mem_ancIn_iff]
  rw [h1, h2, mem_S37_iff_mask]; decide

private lemma inv12_canon_down {U : Type} [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph (Fin 11) U} (hdir : G.dir = l12Dir)
    {X P : Finset (Fin 11)} (hXP : X ⊆ P) (h : Inv12 X P) :
    Inv12 X (G.ancIn P X) := by
  unfold Inv12 at h ⊢
  rw [Finset.inter_eq_left.mpr hXP] at h
  rw [ancIn_eq_l12AncIn hdir, Finset.inter_eq_left.mpr (subset_l12AncIn hXP),
    l12AncIn_ancIn_sub (Finset.Subset.refl X)]
  exact h

private lemma inv12_canon_up {U : Type} [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph (Fin 11) U} (hdir : G.dir = l12Dir)
    {X P : Finset (Fin 11)} (hXP : X ⊆ P) (h : Inv12 X (G.ancIn P X)) :
    Inv12 X P := by
  unfold Inv12 at h ⊢
  rw [ancIn_eq_l12AncIn hdir, Finset.inter_eq_left.mpr (subset_l12AncIn hXP),
    l12AncIn_ancIn_sub (Finset.Subset.refl X)] at h
  rw [Finset.inter_eq_left.mpr hXP]
  exact h

private lemma inv12_r1 {X P X' : Finset (Fin 11)} (hXP : X ⊆ P) (hX'X : X' ⊆ X)
    (h : Inv12 X P) : Inv12 X' P := by
  unfold Inv12 at h ⊢
  rw [Finset.inter_eq_left.mpr hXP, mem_S37_iff_mask] at h
  rw [Finset.inter_eq_left.mpr (hX'X.trans hXP), ← l12AncIn_ancIn_sub hX'X, mem_S37_iff_mask, toMask_l12AncIn]
  have hsubM : toMask X' ∈ submasks (toMask X) := mem_submasks_of_subset hX'X
  have hcheck : S37Mask.all (fun p => (submasks p.1).all (fun ym => decide ((ym, ancMask p.2 ym) ∈ S37Mask))) = true := by
    decide
  rw [List.all_eq_true] at hcheck
  have h1 := hcheck (toMask X, toMask (l12AncIn P X)) h
  rw [List.all_eq_true] at h1
  exact of_decide_eq_true (h1 (toMask X') hsubM)

/-- When `W` and `C` are disjoint, `latProjBlock G W C = l12AncIn (W ∪ C) C`! -/
private lemma latProjBlock_eq_l12AncIn {U : Type} [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph (Fin 11) U} (hdir : G.dir = l12Dir)
    {W C : Finset (Fin 11)} (_hdisj : Disjoint W C) :
    latProjBlock G W C = l12AncIn (W ∪ C) C := by
  classical
  rw [← ancIn_eq_l12AncIn hdir]
  apply Finset.Subset.antisymm
  · intro v hv
    simp only [latProjBlock, Finset.mem_union, Finset.mem_filter] at hv
    rcases hv with hvC | ⟨hvW, c, hcC, hvc⟩
    · exact G.subset_ancIn Finset.subset_union_right hvC
    · have hlift : ∀ a, reachVia G W a c → a ∈ W → a ∈ G.ancIn (W ∪ C) C := by
        intro a hp
        refine Relation.ReflTransGen.head_induction_on hp
          (fun _ => G.subset_ancIn Finset.subset_union_right hcC) ?_
        intro p q hpq hqc ih hpW
        have hq : q ∈ G.ancIn (W ∪ C) C := by
          rcases Relation.ReflTransGen.cases_head hqc with rfl | ⟨r, hqr, _⟩
          · exact G.subset_ancIn Finset.subset_union_right hcC
          · exact ih hqr.1
        exact G.ancIn_closed (Finset.mem_union_left _ hpW) hq hpq.2
      exact hlift v hvc hvW
  · intro v hv
    simp only [latProjBlock, Finset.mem_union, Finset.mem_filter]
    by_cases hvC : v ∈ C
    · exact Or.inl hvC
    · right
      have hvW : v ∈ W := (Finset.mem_union.mp (G.ancIn_subset _ _ hv)).resolve_right hvC
      rcases G.mem_ancIn_iff.mp hv with ⟨c, hc, _, hp⟩
      have hfirst : ∀ a, Relation.ReflTransGen (G.dirIn (W ∪ C)) a c →
          ∃ c' ∈ C, reachVia G W a c' := by
        intro a hp'
        refine Relation.ReflTransGen.head_induction_on hp'
          ⟨c, (Finset.mem_inter.mp hc).1, .refl⟩ ?_
        intro p q hpq _ ih
        by_cases hpC : p ∈ C
        · exact ⟨p, hpC, .refl⟩
        · have hpW : p ∈ W := (Finset.mem_union.mp hpq.1).resolve_right hpC
          rcases ih with ⟨c', hc'C, hqc'⟩
          exact ⟨c', hc'C, .head ⟨hpW, hpq.2.2⟩ hqc'⟩
      exact ⟨hvW, hfirst v hp⟩

private lemma inv12_r2 {U : Type} [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph (Fin 11) U} (hdir : G.dir = l12Dir)
    {X P : Finset (Fin 11)} (C : Finset (Fin 11))
    (hXP : X ⊆ P) (hanc : G.ancIn P X = P) (h : Inv12 X P) :
    Inv12 (PGIDHorizon.latProjCCompOfSet G (P \ X) X C)
      (latProjBlock G (P \ X) (PGIDHorizon.latProjCCompOfSet G (P \ X) X C)) := by
  set X' := PGIDHorizon.latProjCCompOfSet G (P \ X) X C
  set P' := latProjBlock G (P \ X) X'
  have hX'X : X' ⊆ X := PGIDHorizon.latProjCCompOfSet_subset G (P \ X) X C
  have hX'P' : X' ⊆ P' := PGIDHorizon.subset_latProjBlock G (P \ X) X'
  have hdisjWX' : Disjoint (P \ X) X' :=
    Finset.disjoint_left.mpr fun v hvW hvX' => (Finset.mem_sdiff.mp hvW).2 (hX'X hvX')
  have hanc' : l12AncIn P' X' = P' := by
    rw [← ancIn_eq_l12AncIn hdir]; exact PGIDHorizon.ancIn_latProjBlock_eq_self G (P \ X) X'
  unfold Inv12 at h ⊢
  rw [Finset.inter_eq_left.mpr hXP, ← ancIn_eq_l12AncIn hdir, hanc, mem_S37_iff_mask] at h
  rw [Finset.inter_eq_left.mpr hX'P', hanc']
  change (X', latProjBlock G (P \ X) X') ∈ S37
  rw [latProjBlock_eq_l12AncIn hdir hdisjWX', mem_S37_iff_mask, toMask_l12AncIn, toMask_union, toMask_sdiff]
  -- Key graph-independent c-component lock: if `6, 9 ∈ X` and `4, 7 ∈ P \ X`, then `4 → 6` and `4 → 7 → 9`
  -- force `latProjBi G (P \ X) 9 6`, hence `9 ∈ X' → 6 ∈ X'`!
  have h69 : 6 ∈ X → 9 ∈ X → 4 ∈ P \ X → 7 ∈ P \ X → 9 ∈ X' → 6 ∈ X' := by
    intro h6X h9X h4W h7W h9X'
    have hbi : latProjBi G (P \ X) 9 6 := by
      refine ⟨by decide, Or.inl ⟨4, h4W, ?_, ?_⟩⟩
      · exact Relation.ReflTransGen.head ⟨h4W, hdir ▸ (by decide : l12Dir 4 7)⟩
          (Relation.ReflTransGen.single ⟨h7W, hdir ▸ (by decide : l12Dir 7 9)⟩)
      · exact Relation.ReflTransGen.single ⟨h4W, hdir ▸ (by decide : l12Dir 4 6)⟩
    have hstep := PGIDHorizon.latProjCCompStep_ccompOfSet G (P \ X) X C
    change 6 ∈ PGIDHorizon.latProjCCompOfSet G (P \ X) X C
    rw [← hstep]
    simp only [PGIDHorizon.latProjCCompStep, Finset.mem_union, Finset.mem_filter]
    exact Or.inr ⟨h6X, 9, h9X', (PGIDHorizon.latProjBiB_eq_true_iff G (P \ X) 9 6).mpr hbi⟩
  have hsubM : toMask X' ∈ submasks (toMask X) := mem_submasks_of_subset hX'X
  have h69m : (toMask X).testBit 6 = true → (toMask X).testBit 9 = true →
      (toMask P &&& (2047 ^^^ toMask X)).testBit 4 = true →
      (toMask P &&& (2047 ^^^ toMask X)).testBit 7 = true →
      (toMask X').testBit 9 = true → (toMask X').testBit 6 = true := by
    rw [← toMask_sdiff]
    intro h6 h9 h4 h7 h9'
    have h6' : (6 : Fin 11) ∈ X' := h69
      (mem_of_testBit_toMask (v := 6) h6)
      (mem_of_testBit_toMask (v := 9) h9)
      (mem_of_testBit_toMask (v := 4) h4)
      (mem_of_testBit_toMask (v := 7) h7)
      (mem_of_testBit_toMask (v := 9) h9')
    exact testBit_toMask_of_mem (v := 6) h6'
  have hcheck : S37Mask.all (fun p =>
      let wm := p.2 &&& (2047 ^^^ p.1)
      (submasks p.1).all (fun ym =>
        if p.1.testBit 6 && p.1.testBit 9 && wm.testBit 4 && wm.testBit 7 && ym.testBit 9 && !ym.testBit 6
        then true
        else decide ((ym, ancMask (wm ||| ym) ym) ∈ S37Mask))) = true := by decide
  rw [List.all_eq_true] at hcheck
  have h1 := hcheck (toMask X, toMask P) h
  dsimp only at h1
  rw [List.all_eq_true] at h1
  have h2 := h1 (toMask X') hsubM
  by_cases hcond : ((toMask X).testBit 6 && (toMask X).testBit 9 &&
      (toMask P &&& (2047 ^^^ toMask X)).testBit 4 && (toMask P &&& (2047 ^^^ toMask X)).testBit 7 &&
      (toMask X').testBit 9 && !(toMask X').testBit 6) = true
  · exfalso
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    have h6t := h69m hcond.1.1.1.1.1 hcond.1.1.1.1.2 hcond.1.1.1.2 hcond.1.1.2 hcond.1.2
    rw [h6t] at hcond; cases hcond.2
  · have hcf : ((toMask X).testBit 6 && (toMask X).testBit 9 &&
        (toMask P &&& (2047 ^^^ toMask X)).testBit 4 && (toMask P &&& (2047 ^^^ toMask X)).testBit 7 &&
        (toMask X').testBit 9 && !(toMask X').testBit 6) = false :=
      Bool.eq_false_iff.mpr hcond
    simp only [hcf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h2
    exact h2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 600000 in
private lemma inv12_r4 {U : Type} [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph (Fin 11) U} (hdir : G.dir = l12Dir)
    {X S₁ S₂ : Finset (Fin 11)} (_hdisj : Disjoint S₁ S₂)
    (h12 : ∀ v ∈ S₁, ∀ w ∈ S₂, G.dir w v → w ∈ X)
    (h21 : ∀ v ∈ S₂, ∀ w ∈ S₁, G.dir w v → w ∈ X)
    (hU : Inv12 X (S₁ ∪ S₂)) :
    Inv12 (openIdx G X (S₁ ∪ S₂) S₂) S₂ := by
  set X₀ := X ∩ (S₁ ∪ S₂)
  set P₀ := l12AncIn (S₁ ∪ S₂) X₀
  have hopen_eq : openIdx G X (S₁ ∪ S₂) S₂ = X₀ ∩ (S₂ ∩ P₀) := by
    ext v
    rw [openIdx_eq_openIdx11 hdir]
    simp only [openIdx11, Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hvS2, hvX | ⟨w, ⟨hwU, hwNot2⟩, hvw⟩⟩
      · have hvX0 : v ∈ X₀ := Finset.mem_inter.mpr ⟨hvX, Finset.mem_union_right _ hvS2⟩
        exact ⟨hvX0, hvS2, inter_subset_l12AncIn (S₁ ∪ S₂) X₀ (Finset.mem_inter.mpr ⟨hvX0, Finset.mem_union_right _ hvS2⟩)⟩
      · have hwS1 : w ∈ S₁ := hwU.resolve_right hwNot2
        have hvX : v ∈ X := h12 w hwS1 v hvS2 (hdir ▸ hvw)
        have hvX0 : v ∈ X₀ := Finset.mem_inter.mpr ⟨hvX, Finset.mem_union_right _ hvS2⟩
        exact ⟨hvX0, hvS2, inter_subset_l12AncIn (S₁ ∪ S₂) X₀ (Finset.mem_inter.mpr ⟨hvX0, Finset.mem_union_right _ hvS2⟩)⟩
    · rintro ⟨hvX0, hvS2, _⟩
      exact ⟨hvS2, Or.inl (Finset.mem_inter.mp hvX0).1⟩
  have hanc_eq : l12AncIn S₂ (X₀ ∩ (S₂ ∩ P₀)) = l12AncIn (S₂ ∩ P₀) (X₀ ∩ (S₂ ∩ P₀)) := by
    rw [l12AncIn_eq_G11, l12AncIn_eq_G11]
    apply Finset.Subset.antisymm
    · intro u hu
      rcases G11_L12_3Anchor.mem_ancIn_iff.mp hu with ⟨v, hv, _, hp⟩
      have hvP0 : v ∈ P₀ := (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).2).2
      have hlift : ∀ a, Relation.ReflTransGen (G11_L12_3Anchor.dirIn S₂) a v →
          a ∈ S₂ ∩ P₀ ∧ Relation.ReflTransGen (G11_L12_3Anchor.dirIn (S₂ ∩ P₀)) a v := by
        intro a hp'; induction hp' using Relation.ReflTransGen.head_induction_on with
        | refl => exact ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).2, hvP0⟩, .refl⟩
        | @head p q hpq _ ih =>
          have hpP0 : p ∈ P₀ := l12AncIn_closed (Finset.mem_union_right _ hpq.1) (Finset.mem_inter.mp ih.1).2 hpq.2.2
          have hpS2P0 : p ∈ S₂ ∩ P₀ := Finset.mem_inter.mpr ⟨hpq.1, hpP0⟩
          exact ⟨hpS2P0, .head ⟨hpS2P0, ih.1, hpq.2.2⟩ ih.2⟩
      rcases hlift u hp with ⟨huS2P0, hp'⟩
      exact G11_L12_3Anchor.mem_ancIn_iff.mpr
        ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).2, hvP0⟩⟩,
         huS2P0, hp'⟩
    · intro u hu
      rcases G11_L12_3Anchor.mem_ancIn_iff.mp hu with ⟨v, hv, huS2P0, hp⟩
      have hlift : ∀ a b, Relation.ReflTransGen (G11_L12_3Anchor.dirIn (S₂ ∩ P₀)) a b →
          Relation.ReflTransGen (G11_L12_3Anchor.dirIn S₂) a b := by
        intro a b hp'; induction hp' with
        | refl => exact .refl
        | tail _ hbc ih => exact .tail ih ⟨(Finset.mem_inter.mp hbc.1).1, (Finset.mem_inter.mp hbc.2.1).1, hbc.2.2⟩
      exact G11_L12_3Anchor.mem_ancIn_iff.mpr
        ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp (Finset.mem_inter.mp hv).2).1⟩,
         (Finset.mem_inter.mp huS2P0).1, hlift u v hp⟩
  have hS2P0_sub : S₂ ∩ P₀ ⊆ P₀ := Finset.inter_subset_right
  have hno_cross : ∀ u ∈ P₀ \ (S₂ ∩ P₀), ∀ v ∈ S₂ ∩ P₀,
      (l12Dir v u → v ∈ X₀) ∧ (l12Dir u v → u ∈ X₀) := by
    intro u hu v hv
    have huP0 : u ∈ P₀ := (Finset.mem_sdiff.mp hu).1
    have huNot2 : u ∉ S₂ := fun hu2 => (Finset.mem_sdiff.mp hu).2 (Finset.mem_inter.mpr ⟨hu2, huP0⟩)
    have huS1 : u ∈ S₁ := (Finset.mem_union.mp (l12AncIn_subset _ _ huP0)).resolve_right huNot2
    have hvS2 : v ∈ S₂ := (Finset.mem_inter.mp hv).1
    exact ⟨fun hvu => Finset.mem_inter.mpr ⟨h12 u huS1 v hvS2 (hdir ▸ hvu), Finset.mem_union_right _ hvS2⟩,
           fun huv => Finset.mem_inter.mpr ⟨h21 v hvS2 u huS1 (hdir ▸ huv), Finset.mem_union_left _ huS1⟩⟩
  unfold Inv12 at hU ⊢
  rw [mem_S37_iff_mask] at hU
  rw [hopen_eq]
  have hinter : X₀ ∩ (S₂ ∩ P₀) ∩ S₂ = X₀ ∩ (S₂ ∩ P₀) := by ext v; simp
  rw [hinter, hanc_eq, mem_S37_iff_mask, toMask_l12AncIn, toMask_inter]
  have hc1 : ((toMask (S₂ ∩ P₀) &&& paMask (toMask P₀ &&& (2047 ^^^ toMask (S₂ ∩ P₀)))) &&& (2047 ^^^ toMask X₀)) = 0 := by
    rw [← toMask_sdiff]
    exact mask_pa_compl_eq_zero fun v hv u hu hvu => (hno_cross u hu v hv).1 hvu
  have hc2 : (((toMask P₀ &&& (2047 ^^^ toMask (S₂ ∩ P₀))) &&& paMask (toMask (S₂ ∩ P₀))) &&& (2047 ^^^ toMask X₀)) = 0 := by
    rw [← toMask_sdiff]
    exact mask_pa_compl_eq_zero fun u hu v hv huv => (hno_cross u hu v hv).2 huv
  have hsubM : toMask (S₂ ∩ P₀) ∈ submasks (toMask P₀) := mem_submasks_of_subset hS2P0_sub
  have hcheck : S37Mask.all (fun p =>
      (submasks p.2).all (fun tm =>
        let um := p.2 &&& (2047 ^^^ tm)
        if (((tm &&& paMask um) &&& (2047 ^^^ p.1)) == 0) && (((um &&& paMask tm) &&& (2047 ^^^ p.1)) == 0)
        then decide ((p.1 &&& tm, ancMask tm (p.1 &&& tm)) ∈ S37Mask)
        else true)) = true := by decide
  rw [List.all_eq_true] at hcheck
  have h1 := hcheck (toMask X₀, toMask P₀) hU
  rw [List.all_eq_true] at h1
  have h2 := h1 (toMask (S₂ ∩ P₀)) hsubM
  dsimp only at h2
  simp only [hc1, hc2, beq_self_eq_true, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at h2
  exact h2

end GraphAndInv12

/-! ### Part 3: Canonical Reduction Lemma & 8-Branch `GF(2)` Parity Master Theorem -/

section CanonicalReductionAndGF2Master

/-- **Canonical Self-Ancestrality of `openIdx11`:**
If `P₀ = l12AncIn P₀ X₀` is canonical and `B ⊆ P₀`, then `l12AncIn B (openIdx11 X₀ P₀ B) = B`! -/
private lemma l12AncIn_openIdx11_eq_self {X₀ P₀ B : Finset (Fin 11)}
    (hcan : l12AncIn P₀ X₀ = P₀) (hBP : B ⊆ P₀) :
    l12AncIn B (openIdx11 X₀ P₀ B) = B := by
  apply Finset.Subset.antisymm (l12AncIn_subset B _)
  intro u huB
  have huP0 : u ∈ G11_L12_3Anchor.ancIn P₀ X₀ := by rw [← l12AncIn_eq_G11, hcan]; exact hBP huB
  rcases G11_L12_3Anchor.mem_ancIn_iff.mp huP0 with ⟨v, hv, _, hp⟩
  have hwalk : ∀ a, Relation.ReflTransGen (G11_L12_3Anchor.dirIn P₀) a v → a ∈ B →
      a ∈ l12AncIn B (openIdx11 X₀ P₀ B) := by
    intro a hp'; induction hp' using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro hvB
      have hvO : v ∈ openIdx11 X₀ P₀ B :=
        Finset.mem_filter.mpr ⟨hvB, Or.inl (Finset.mem_inter.mp hv).1⟩
      exact inter_subset_l12AncIn B _ (Finset.mem_inter.mpr ⟨hvO, hvB⟩)
    | @head p q hpq _ ih =>
      intro hpB
      by_cases hqB : q ∈ B
      · exact l12AncIn_closed hpB (ih hqB) hpq.2.2
      · have hpO : p ∈ openIdx11 X₀ P₀ B :=
          Finset.mem_filter.mpr ⟨hpB, Or.inr ⟨q, Finset.mem_sdiff.mpr ⟨hpq.2.1, hqB⟩, hpq.2.2⟩⟩
        exact inter_subset_l12AncIn B _ (Finset.mem_inter.mpr ⟨hpO, hpB⟩)
  exact hwalk u hp huB

/-- **Universal Canonical Reduction Lemma (`inv12_canon_sub_S37`):**
For ANY target `(X_T, P_T)` with `X_T ⊆ P_T`, `P₀ := l12AncIn P_T X_T`, and ANY premise `(X_B, B)`
with `B ⊆ P_T`, `X_B ⊆ B`, `openIdx11 X_T P_T B ⊆ X_B`, and `Inv12 X_B B`:
its restriction `B' := B ∩ P₀` satisfies `(openIdx11 X_T P₀ B', B') ∈ S37`! -/
private lemma inv12_canon_sub_S37 {X_T P_T X_B B : Finset (Fin 11)}
    (_hXT : X_T ⊆ P_T) (hBP : B ⊆ P_T) (hXB : X_B ⊆ B)
    (hopen : openIdx11 X_T P_T B ⊆ X_B) (hinv : Inv12 X_B B) :
    (openIdx11 X_T (l12AncIn P_T X_T) (B ∩ l12AncIn P_T X_T), B ∩ l12AncIn P_T X_T) ∈ S37 := by
  set P₀ := l12AncIn P_T X_T
  set B' := B ∩ P₀
  set O' := openIdx11 X_T P₀ B'
  have hO'_sub_O : O' ⊆ openIdx11 X_T P_T B := by
    intro v hv
    simp only [O', openIdx11, Finset.mem_filter, Finset.mem_sdiff] at hv ⊢
    rcases hv with ⟨hvB', hvX | ⟨w, ⟨hwP0, hwNotB'⟩, hvw⟩⟩
    · exact ⟨(Finset.mem_inter.mp hvB').1, Or.inl hvX⟩
    · have hwNotB : w ∉ B := fun hwB => hwNotB' (Finset.mem_inter.mpr ⟨hwB, hwP0⟩)
      exact ⟨(Finset.mem_inter.mp hvB').1, Or.inr ⟨w, ⟨l12AncIn_subset _ _ hwP0, hwNotB⟩, hvw⟩⟩
  have hO'_sub_XB : O' ⊆ X_B := hO'_sub_O.trans hopen
  have hO'_sub_B' : O' ⊆ B' := Finset.filter_subset _ _
  have hO'_sub_B : O' ⊆ B := hO'_sub_B'.trans Finset.inter_subset_left
  -- By `inv12_r1`, `(O', l12AncIn B O') ∈ S37`!
  have hr1 := inv12_r1 hXB hO'_sub_XB hinv
  unfold Inv12 at hr1
  rw [Finset.inter_eq_left.mpr hO'_sub_B] at hr1
  -- By upward-closure of `P₀` in `P_T`, `l12AncIn B O' = l12AncIn B' O' = B'`!
  have hanc_eq : l12AncIn B O' = l12AncIn B' O' := by
    rw [l12AncIn_eq_G11, l12AncIn_eq_G11]
    apply Finset.Subset.antisymm
    · intro u hu
      rcases G11_L12_3Anchor.mem_ancIn_iff.mp hu with ⟨v, hv, _, hp⟩
      have hvP0 : v ∈ P₀ := (Finset.mem_inter.mp (hO'_sub_B' (Finset.mem_inter.mp hv).1)).2
      have hlift : ∀ a, Relation.ReflTransGen (G11_L12_3Anchor.dirIn B) a v →
          a ∈ B' ∧ Relation.ReflTransGen (G11_L12_3Anchor.dirIn B') a v := by
        intro a hp'; induction hp' using Relation.ReflTransGen.head_induction_on with
        | refl => exact ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).2, hvP0⟩, .refl⟩
        | @head p q hpq _ ih =>
          have hpP0 : p ∈ P₀ := l12AncIn_closed (hBP hpq.1) (Finset.mem_inter.mp ih.1).2 hpq.2.2
          have hpB' : p ∈ B' := Finset.mem_inter.mpr ⟨hpq.1, hpP0⟩
          exact ⟨hpB', .head ⟨hpB', ih.1, hpq.2.2⟩ ih.2⟩
      rcases hlift u hp with ⟨huB', hp'⟩
      exact G11_L12_3Anchor.mem_ancIn_iff.mpr
        ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).2, hvP0⟩⟩,
         huB', hp'⟩
    · intro u hu
      rcases G11_L12_3Anchor.mem_ancIn_iff.mp hu with ⟨v, hv, huB', hp⟩
      have hlift : ∀ a b, Relation.ReflTransGen (G11_L12_3Anchor.dirIn B') a b →
          Relation.ReflTransGen (G11_L12_3Anchor.dirIn B) a b := by
        intro a b hp'; induction hp' with
        | refl => exact .refl
        | tail _ hbc ih => exact .tail ih ⟨(Finset.mem_inter.mp hbc.1).1, (Finset.mem_inter.mp hbc.2.1).1, hbc.2.2⟩
      exact G11_L12_3Anchor.mem_ancIn_iff.mpr
        ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp (Finset.mem_inter.mp hv).2).1⟩,
         (Finset.mem_inter.mp huB').1, hlift u v hp⟩
  have hcanP0 : l12AncIn P₀ X_T = P₀ := l12AncIn_ancIn_sub (Finset.Subset.refl X_T)
  rw [hanc_eq, l12AncIn_openIdx11_eq_self hcanP0 Finset.inter_subset_right] at hr1
  exact hr1

/-- Helper: every valid `p ∈ S37` with `p.2 ⊆ P₀` and `openIdx11 X₀ P₀ p.2 = p.1` obeys target
observation and exit-edge locking. -/
private lemma valid_S37_locks {X₀ P₀ : Finset (Fin 11)} {p : Finset (Fin 11) × Finset (Fin 11)}
    (_hsub : p.2 ⊆ P₀) (hopen : openIdx11 X₀ P₀ p.2 = p.1) :
    (∀ u ∈ p.2, u ∈ X₀ → u ∈ p.1) ∧
    (∀ u ∈ p.2, ∀ w ∈ P₀, l12Dir u w → w ∉ p.2 → u ∈ p.1) ∧
    (∀ u ∈ p.1, u ∈ X₀ ∨ ∃ w ∈ P₀ \ p.2, l12Dir u w) := by
  refine ⟨fun u hu huX => ?_, fun u hu w hw huv hwNot => ?_, fun u hu => ?_⟩
  · rw [← hopen]; exact Finset.mem_filter.mpr ⟨hu, Or.inl huX⟩
  · rw [← hopen]; exact Finset.mem_filter.mpr ⟨hu, Or.inr ⟨w, Finset.mem_sdiff.mpr ⟨hw, hwNot⟩, huv⟩⟩
  · rw [← hopen] at hu; exact (Finset.mem_filter.mp hu).2

/-- Helper: basic membership implications from `p ∈ S37` (bitmask-verified!). -/
private lemma s37_basic_props {p : Finset (Fin 11) × Finset (Fin 11)} (hp : p ∈ S37) :
    0 ∉ p.1 ∧ 1 ∉ p.1 ∧ 5 ∉ p.1 ∧
    (1 ∈ p.2 → 0 ∈ p.2 ∧ 5 ∉ p.2 ∧ 6 ∉ p.2 ∧ 7 ∉ p.2) ∧
    (2 ∈ p.2 → 0 ∈ p.2 ∧ 1 ∈ p.2 ∧ 2 ∈ p.1 ∧ 5 ∉ p.2 ∧ 6 ∉ p.2 ∧ 7 ∉ p.2) ∧
    (5 ∈ p.2 → 4 ∈ p.2 ∧ 4 ∉ p.1 ∧ 6 ∈ p.2 ∧ 1 ∉ p.2 ∧ 2 ∉ p.2) ∧
    (6 ∈ p.2 → 1 ∉ p.2 ∧ 2 ∉ p.2 ∧ 4 ∉ p.1) ∧
    (7 ∈ p.2 → 6 ∈ p.2 ∧ 10 ∉ p.2 ∧ 1 ∉ p.2 ∧ 2 ∉ p.2) ∧
    (10 ∈ p.2 → 8 ∈ p.2 ∧ 9 ∈ p.2 ∧ 10 ∈ p.1 ∧ 8 ∉ p.1 ∧ 9 ∉ p.1 ∧ 7 ∉ p.2) ∧
    (0 ∈ p.2 → 3 ∈ p.2 ∨ 1 ∈ p.2) ∧
    (3 ∈ p.2 → 0 ∈ p.2 ∨ 6 ∈ p.2) ∧
    (4 ∈ p.2 → 1 ∈ p.2 ∨ 6 ∈ p.2) ∧
    (6 ∈ p.2 → 3 ∈ p.2 ∨ 5 ∈ p.2) ∧
    (8 ∈ p.2 → 6 ∈ p.2 ∨ 10 ∈ p.2) ∧
    (9 ∈ p.2 → 7 ∈ p.2 ∨ 10 ∈ p.2) := by
  have hpM : (toMask p.1, toMask p.2) ∈ S37Mask := (mem_S37_iff_mask p.1 p.2).mp hp
  have hcheck : S37Mask.all (fun q =>
      !q.1.testBit 0 && !q.1.testBit 1 && !q.1.testBit 5 &&
      (!q.2.testBit 1 || (q.2.testBit 0 && !q.2.testBit 5 && !q.2.testBit 6 && !q.2.testBit 7)) &&
      (!q.2.testBit 2 || (q.2.testBit 0 && q.2.testBit 1 && q.1.testBit 2 && !q.2.testBit 5 && !q.2.testBit 6 && !q.2.testBit 7)) &&
      (!q.2.testBit 5 || (q.2.testBit 4 && !q.1.testBit 4 && q.2.testBit 6 && !q.2.testBit 1 && !q.2.testBit 2)) &&
      (!q.2.testBit 6 || (!q.2.testBit 1 && !q.2.testBit 2 && !q.1.testBit 4)) &&
      (!q.2.testBit 7 || (q.2.testBit 6 && !q.2.testBit 10 && !q.2.testBit 1 && !q.2.testBit 2)) &&
      (!q.2.testBit 10 || (q.2.testBit 8 && q.2.testBit 9 && q.1.testBit 10 && !q.1.testBit 8 && !q.1.testBit 9 && !q.2.testBit 7)) &&
      (!q.2.testBit 0 || (q.2.testBit 3 || q.2.testBit 1)) &&
      (!q.2.testBit 3 || (q.2.testBit 0 || q.2.testBit 6)) &&
      (!q.2.testBit 4 || (q.2.testBit 1 || q.2.testBit 6)) &&
      (!q.2.testBit 6 || (q.2.testBit 3 || q.2.testBit 5)) &&
      (!q.2.testBit 8 || (q.2.testBit 6 || q.2.testBit 10)) &&
      (!q.2.testBit 9 || (q.2.testBit 7 || q.2.testBit 10))) = true := by decide
  rw [List.all_eq_true] at hcheck
  have h := hcheck (toMask p.1, toMask p.2) hpM
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  have ht1 : ∀ v : Fin 11, (toMask p.1).testBit v.val = true ↔ v ∈ p.1 := fun v => by rw [testBit_toMask, decide_eq_true_iff]
  have hf1 : ∀ v : Fin 11, (toMask p.1).testBit v.val = false ↔ v ∉ p.1 := fun v => by rw [testBit_toMask, decide_eq_false_iff_not]
  have ht2 : ∀ v : Fin 11, (toMask p.2).testBit v.val = true ↔ v ∈ p.2 := fun v => by rw [testBit_toMask, decide_eq_true_iff]
  have hf2 : ∀ v : Fin 11, (toMask p.2).testBit v.val = false ↔ v ∉ p.2 := fun v => by rw [testBit_toMask, decide_eq_false_iff_not]
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c0, c1⟩, c5⟩, d1⟩, d2⟩, d5⟩, d6⟩, d7⟩, d10⟩, e0⟩, e3⟩, e4⟩, e6⟩, e8⟩, e9⟩
  refine ⟨(hf1 0).mp c0, (hf1 1).mp c1, (hf1 5).mp c5,
    fun h1 => by have r := d1.resolve_left (by rw [show (toMask p.2).testBit 1 = true from (ht2 1).mpr h1]; decide); exact ⟨(ht2 0).mp r.1.1.1, (hf2 5).mp r.1.1.2, (hf2 6).mp r.1.2, (hf2 7).mp r.2⟩,
    fun h2 => by have r := d2.resolve_left (by rw [show (toMask p.2).testBit 2 = true from (ht2 2).mpr h2]; decide); exact ⟨(ht2 0).mp r.1.1.1.1.1, (ht2 1).mp r.1.1.1.1.2, (ht1 2).mp r.1.1.1.2, (hf2 5).mp r.1.1.2, (hf2 6).mp r.1.2, (hf2 7).mp r.2⟩,
    fun h5 => by have r := d5.resolve_left (by rw [show (toMask p.2).testBit 5 = true from (ht2 5).mpr h5]; decide); exact ⟨(ht2 4).mp r.1.1.1.1, (hf1 4).mp r.1.1.1.2, (ht2 6).mp r.1.1.2, (hf2 1).mp r.1.2, (hf2 2).mp r.2⟩,
    fun h6 => by have r := d6.resolve_left (by rw [show (toMask p.2).testBit 6 = true from (ht2 6).mpr h6]; decide); exact ⟨(hf2 1).mp r.1.1, (hf2 2).mp r.1.2, (hf1 4).mp r.2⟩,
    fun h7 => by have r := d7.resolve_left (by rw [show (toMask p.2).testBit 7 = true from (ht2 7).mpr h7]; decide); exact ⟨(ht2 6).mp r.1.1.1, (hf2 10).mp r.1.1.2, (hf2 1).mp r.1.2, (hf2 2).mp r.2⟩,
    fun h10 => by have r := d10.resolve_left (by rw [show (toMask p.2).testBit 10 = true from (ht2 10).mpr h10]; decide); exact ⟨(ht2 8).mp r.1.1.1.1.1, (ht2 9).mp r.1.1.1.1.2, (ht1 10).mp r.1.1.1.2, (hf1 8).mp r.1.1.2, (hf1 9).mp r.1.2, (hf2 7).mp r.2⟩,
    fun h0 => (e0.resolve_left (by rw [show (toMask p.2).testBit 0 = true from (ht2 0).mpr h0]; decide)).imp (ht2 3).mp (ht2 1).mp,
    fun h3 => (e3.resolve_left (by rw [show (toMask p.2).testBit 3 = true from (ht2 3).mpr h3]; decide)).imp (ht2 0).mp (ht2 6).mp,
    fun h4 => (e4.resolve_left (by rw [show (toMask p.2).testBit 4 = true from (ht2 4).mpr h4]; decide)).imp (ht2 1).mp (ht2 6).mp,
    fun h6 => (e6.resolve_left (by rw [show (toMask p.2).testBit 6 = true from (ht2 6).mpr h6]; decide)).imp (ht2 3).mp (ht2 5).mp,
    fun h8 => (e8.resolve_left (by rw [show (toMask p.2).testBit 8 = true from (ht2 8).mpr h8]; decide)).imp (ht2 6).mp (ht2 10).mp,
    fun h9 => (e9.resolve_left (by rw [show (toMask p.2).testBit 9 = true from (ht2 9).mpr h9]; decide)).imp (ht2 7).mp (ht2 10).mp⟩

/-- Helper: if `p ∈ S37` has `6 ∉ p.2`, its `(p.1, p.2)` is completely determined by
`p.2 ∩ {2, 3, 4}` and whether `10 ∈ p.2`! -/
private lemma s37_of_no6 {X₀ P₀ : Finset (Fin 11)}
    (h6 : 6 ∉ P₀) (h5 : 5 ∉ P₀) (h7 : 7 ∉ P₀)
    (h0X : 0 ∉ X₀) (h1X : 1 ∉ X₀)
    (_h1P : 1 ∈ P₀ → 0 ∈ P₀) (h2P : 2 ∈ P₀ → 0 ∈ P₀ ∧ 1 ∈ P₀ ∧ 2 ∈ X₀)
    (h3P : 3 ∈ P₀ → 0 ∈ P₀ ∧ 3 ∈ X₀) (h4P : 4 ∈ P₀ → 0 ∈ P₀ ∧ 1 ∈ P₀ ∧ 4 ∈ X₀)
    (h8P : 8 ∈ P₀ → 10 ∈ P₀) (h9P : 9 ∈ P₀ → 10 ∈ P₀)
    (h10P : 10 ∈ P₀ → 8 ∈ P₀ ∧ 9 ∈ P₀ ∧ 10 ∈ X₀ ∧ 8 ∉ X₀ ∧ 9 ∉ X₀)
    (h0P : 0 ∈ P₀ → 2 ∈ P₀ ∨ 3 ∈ P₀ ∨ 4 ∈ P₀)
    (h1P' : 1 ∈ P₀ → 2 ∈ P₀ ∨ 4 ∈ P₀)
    (hsub : X₀ ⊆ P₀) : (X₀, P₀) ∈ S37 := by
  have hmemP : ∀ v : Fin 11, v ∈ P₀ ↔
      (v = 0 ∧ (2 ∈ P₀ ∨ 3 ∈ P₀ ∨ 4 ∈ P₀)) ∨
      (v = 1 ∧ (2 ∈ P₀ ∨ 4 ∈ P₀)) ∨
      (v = 2 ∧ 2 ∈ P₀) ∨ (v = 3 ∧ 3 ∈ P₀) ∨ (v = 4 ∧ 4 ∈ P₀) ∨
      ((v = 8 ∨ v = 9 ∨ v = 10) ∧ 10 ∈ P₀) := by
    intro v; fin_cases v
    · exact ⟨fun h => Or.inl ⟨rfl, h0P h⟩, fun h => by
        rcases h with ⟨_, h2 | h3 | h4⟩ | h
        · exact (h2P h2).1
        · exact (h3P h3).1
        · exact (h4P h4).1
        · simp at h⟩
    · exact ⟨fun h => Or.inr (Or.inl ⟨rfl, h1P' h⟩), fun h => by
        rcases h with h | ⟨_, h2 | h4⟩ | h
        · simp at h
        · exact (h2P h2).2.1
        · exact (h4P h4).2.1
        · simp at h⟩
    · simp
    · simp
    · simp
    · simp [h5]
    · simp [h6]
    · simp [h7]
    · exact ⟨fun h => by simp [h8P h], fun h => by simp at h; exact (h10P h).1⟩
    · exact ⟨fun h => by simp [h9P h], fun h => by simp at h; exact (h10P h).2.1⟩
    · simp
  have hnotX : ∀ v : Fin 11, v ∉ P₀ → v ∉ X₀ := fun v hv h => hv (hsub h)
  have hmemX : ∀ v : Fin 11, v ∈ X₀ ↔
      (v = 2 ∧ 2 ∈ P₀) ∨ (v = 3 ∧ 3 ∈ P₀) ∨ (v = 4 ∧ 4 ∈ P₀) ∨ (v = 10 ∧ 10 ∈ P₀) := by
    intro v; fin_cases v
    · simp [h0X]
    · simp [h1X]
    · exact ⟨fun h => Or.inl ⟨rfl, hsub h⟩, fun h => by simp at h; exact (h2P h).2.2⟩
    · exact ⟨fun h => Or.inr (Or.inl ⟨rfl, hsub h⟩), fun h => by simp at h; exact (h3P h).2⟩
    · exact ⟨fun h => Or.inr (Or.inr (Or.inl ⟨rfl, hsub h⟩)), fun h => by simp at h; exact (h4P h).2.2⟩
    · simp [hnotX 5 h5]
    · simp [hnotX 6 h6]
    · simp [hnotX 7 h7]
    · have h8nX : (8 : Fin 11) ∉ X₀ := fun h => (h10P (h8P (hsub h))).2.2.2.1 h
      simp [h8nX]
    · have h9nX : (9 : Fin 11) ∉ X₀ := fun h => (h10P (h9P (hsub h))).2.2.2.2 h
      simp [h9nX]
    · exact ⟨fun h => Or.inr (Or.inr (Or.inr ⟨rfl, hsub h⟩)), fun h => by simp at h; exact (h10P h).2.2.1⟩
  generalize hb2 : decide (2 ∈ P₀) = b2
  generalize hb3 : decide (3 ∈ P₀) = b3
  generalize hb4 : decide (4 ∈ P₀) = b4
  generalize hb10 : decide (10 ∈ P₀) = b10
  have h2 : 2 ∈ P₀ ↔ b2 = true := by rw [← hb2, decide_eq_true_iff]
  have h3 : 3 ∈ P₀ ↔ b3 = true := by rw [← hb3, decide_eq_true_iff]
  have h4 : 4 ∈ P₀ ↔ b4 = true := by rw [← hb4, decide_eq_true_iff]
  have h10 : 10 ∈ P₀ ↔ b10 = true := by rw [← hb10, decide_eq_true_iff]
  have hPeq : P₀ = (Finset.univ.filter fun v : Fin 11 =>
      (v = 0 ∧ (b2 = true ∨ b3 = true ∨ b4 = true)) ∨ (v = 1 ∧ (b2 = true ∨ b4 = true)) ∨
      (v = 2 ∧ b2 = true) ∨ (v = 3 ∧ b3 = true) ∨ (v = 4 ∧ b4 = true) ∨
      ((v = 8 ∨ v = 9 ∨ v = 10) ∧ b10 = true)) := by
    ext v; simp [hmemP v, h2, h3, h4, h10]
  have hXeq : X₀ = (Finset.univ.filter fun v : Fin 11 =>
      (v = 2 ∧ b2 = true) ∨ (v = 3 ∧ b3 = true) ∨ (v = 4 ∧ b4 = true) ∨ (v = 10 ∧ b10 = true)) := by
    ext v; simp [hmemX v, h2, h3, h4, h10]
  rw [hXeq, hPeq]
  cases b2 <;> cases b3 <;> cases b4 <;> cases b10 <;> decide

/-- Helper: for any `p ∈ S37`, if `p.2 ⊆ P₀` and `openIdx11 X₀ P₀ p.2 = p.1`, then every
vertex `u ∈ p.2 \ p.1` has ALL its `P₀`-children inside `p.2` and `u ∉ X₀`! -/
private lemma lock_child {X₀ P₀ : Finset (Fin 11)} {p : Finset (Fin 11) × Finset (Fin 11)}
    (hsub : p.2 ⊆ P₀) (hopen : openIdx11 X₀ P₀ p.2 = p.1)
    {u w : Fin 11} (hu : u ∈ p.2) (huNot : u ∉ p.1) (hw : w ∈ P₀) (huv : l12Dir u w) :
    w ∈ p.2 := by
  by_contra hwNot
  exact huNot ((valid_S37_locks hsub hopen).2.1 u hu w hw huv hwNot)

set_option maxHeartbeats 1600000 in
/-- **THE 8-BRANCH `GF(2)` PARITY MASTER THEOREM (`not_S37_and_not_Sur6_exists_parity_witness`):**
For EVERY canonical `(X₀, P₀)` on `Fin 11` NOT in `S37 ∪ Sur6`, there exists a vertex subset
`W ⊆ P₀` with `Odd (P₀ ∩ W).card` such that EVERY valid `p ∈ S37` (`p.2 ⊆ P₀` and
`openIdx11 X₀ P₀ p.2 = p.1`) has `Even (p.2 ∩ W).card`! -/
private theorem not_S37_and_not_Sur6_exists_parity_witness (X₀ P₀ : Finset (Fin 11))
    (hsub : X₀ ⊆ P₀) (hcan : l12AncIn P₀ X₀ = P₀)
    (hnotS : (X₀, P₀) ∉ S37) (hnot6 : (X₀, P₀) ∉ Sur6) :
    ∃ W : Finset (Fin 11), W ⊆ P₀ ∧ Odd (P₀ ∩ W).card ∧
      ∀ p ∈ S37, p.2 ⊆ P₀ → openIdx11 X₀ P₀ p.2 = p.1 → Even (p.2 ∩ W).card := by
  have hnotX : ∀ v : Fin 11, v ∉ P₀ → v ∉ X₀ := fun v hv h => hv (hsub h)
  -- First split on whether every vertex `v ∈ P₀` is covered by some valid `p ∈ S37`!
  by_cases hcov : ∀ v ∈ P₀, ∃ p ∈ S37, p.2 ⊆ P₀ ∧ openIdx11 X₀ P₀ p.2 = p.1 ∧ v ∈ p.2
  swap
  · push Not at hcov
    rcases hcov with ⟨v, hvP, hno⟩
    refine ⟨{v}, Finset.singleton_subset_iff.mpr hvP, inter_singleton_card_odd_of_mem hvP, fun p hp hps hpo => ?_⟩
    rw [inter_singleton_eq_empty_of_notMem (hno p hp hps hpo)]
    exact ⟨0, rfl⟩
  -- Under `hcov`, immediately deduce the basic structural facts about `(X₀, P₀)`:
  have hnotX0 : 0 ∉ X₀ := fun h0 => by
    obtain ⟨p, hp, hps, hpo, h0p⟩ := hcov 0 (hsub h0)
    exact (s37_basic_props hp).1 ((valid_S37_locks hps hpo).1 0 h0p h0)
  have hnotX1 : 1 ∉ X₀ := fun h1 => by
    obtain ⟨p, hp, hps, hpo, h1p⟩ := hcov 1 (hsub h1)
    exact (s37_basic_props hp).2.1 ((valid_S37_locks hps hpo).1 1 h1p h1)
  have hnotX5 : 5 ∉ X₀ := fun h5 => by
    obtain ⟨p, hp, hps, hpo, h5p⟩ := hcov 5 (hsub h5)
    exact (s37_basic_props hp).2.2.1 ((valid_S37_locks hps hpo).1 5 h5p h5)
  have h1_0 : 1 ∈ P₀ → 0 ∈ P₀ := fun h => by
    obtain ⟨p, hp, hps, _, hm⟩ := hcov 1 h; exact hps ((s37_basic_props hp).2.2.2.1 hm).1
  have h2_01 : 2 ∈ P₀ → 0 ∈ P₀ ∧ 1 ∈ P₀ := fun h => by
    obtain ⟨p, hp, hps, _, hm⟩ := hcov 2 h
    have hq := (s37_basic_props hp).2.2.2.2.1 hm
    exact ⟨hps hq.1, hps hq.2.1⟩
  have h5_46 : 5 ∈ P₀ → 4 ∈ P₀ ∧ 6 ∈ P₀ := fun h => by
    obtain ⟨p, hp, hps, _, hm⟩ := hcov 5 h
    have hq := (s37_basic_props hp).2.2.2.2.2.1 hm
    exact ⟨hps hq.1, hps hq.2.2.1⟩
  have h7_6 : 7 ∈ P₀ → 6 ∈ P₀ := fun h => by
    obtain ⟨p, hp, hps, _, hm⟩ := hcov 7 h
    exact hps ((s37_basic_props hp).2.2.2.2.2.2.2.1 hm).1
  have h10_props : 10 ∈ P₀ → 8 ∈ P₀ ∧ 9 ∈ P₀ ∧ 10 ∈ X₀ ∧ 8 ∉ X₀ ∧ 9 ∉ X₀ := fun h => by
    obtain ⟨p, hp, hps, hpo, hm⟩ := hcov 10 h
    have hq := (s37_basic_props hp).2.2.2.2.2.2.2.2.1 hm
    have h10X : 10 ∈ X₀ := by
      rcases (valid_S37_locks hps hpo).2.2 10 hq.2.2.1 with hX | ⟨w, _, h10w⟩
      · exact hX
      · exfalso; fin_cases w <;> simp [l12Dir] at h10w
    exact ⟨hps hq.1, hps hq.2.1, h10X,
      fun h8X => hq.2.2.2.1 ((valid_S37_locks hps hpo).1 8 hq.1 h8X),
      fun h9X => hq.2.2.2.2.1 ((valid_S37_locks hps hpo).1 9 hq.2.1 h9X)⟩
  have h8_610 : 8 ∈ P₀ → 6 ∈ P₀ ∨ 10 ∈ P₀ := fun h => by
    obtain ⟨p, hp, hps, _, hm⟩ := hcov 8 h
    exact ((s37_basic_props hp).2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm).imp (fun a => hps a) (fun a => hps a)
  have h9_710 : 9 ∈ P₀ → 7 ∈ P₀ ∨ 10 ∈ P₀ := fun h => by
    obtain ⟨p, hp, hps, _, hm⟩ := hcov 9 h
    exact ((s37_basic_props hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2 hm).imp (fun a => hps a) (fun a => hps a)
  have h3_06 : 3 ∈ P₀ → 0 ∈ P₀ ∨ 6 ∈ P₀ := fun h => by
    obtain ⟨p, hp, hps, _, hm⟩ := hcov 3 h
    exact ((s37_basic_props hp).2.2.2.2.2.2.2.2.2.2.1 hm).imp (fun a => hps a) (fun a => hps a)
  have h4_16 : 4 ∈ P₀ → 1 ∈ P₀ ∨ 6 ∈ P₀ := fun h => by
    obtain ⟨p, hp, hps, _, hm⟩ := hcov 4 h
    exact ((s37_basic_props hp).2.2.2.2.2.2.2.2.2.2.2.1 hm).imp (fun a => hps a) (fun a => hps a)
  have h6_35 : 6 ∈ P₀ → 3 ∈ P₀ ∨ 5 ∈ P₀ := fun h => by
    obtain ⟨p, hp, hps, _, hm⟩ := hcov 6 h
    exact ((s37_basic_props hp).2.2.2.2.2.2.2.2.2.2.2.2.1 hm).imp (fun a => hps a) (fun a => hps a)
  have h0_31 : 0 ∈ P₀ → 3 ∈ P₀ ∨ 1 ∈ P₀ := fun h => by
    obtain ⟨p, hp, hps, _, hm⟩ := hcov 0 h
    exact ((s37_basic_props hp).2.2.2.2.2.2.2.2.2.1 hm).imp (fun a => hps a) (fun a => hps a)
  -- Helper: canonical sink membership (`v ∈ P₀` with no `P₀`-child must be in `X₀`!).
  have hsink : ∀ v ∈ P₀, (∀ w ∈ P₀, ¬ l12Dir v w) → v ∈ X₀ := fun v hv hno => by
    have hvA : v ∈ G11_L12_3Anchor.ancIn P₀ X₀ := by rw [← l12AncIn_eq_G11, hcan]; exact hv
    rcases G11_L12_3Anchor.mem_ancIn_iff.mp hvA with ⟨x, hx, _, hp⟩
    rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, _⟩
    · exact (Finset.mem_inter.mp hx).1
    · exact False.elim (hno w hw.2.1 hw.2.2)
  -- Case 0: `6 ∉ P₀` is impossible (forces `(X₀, P₀) ∈ S37`)!
  have h6P : 6 ∈ P₀ := by
    by_contra h6n
    have h5n : 5 ∉ P₀ := fun h5 => h6n (h5_46 h5).2
    have h7n : 7 ∉ P₀ := fun h7 => h6n (h7_6 h7)
    have h2P : 2 ∈ P₀ → 0 ∈ P₀ ∧ 1 ∈ P₀ ∧ 2 ∈ X₀ := fun h2 =>
      ⟨(h2_01 h2).1, (h2_01 h2).2, hsink 2 h2 fun w hw h2w => by
        fin_cases w <;> simp [l12Dir] at h2w; exact h5n hw⟩
    have h3P : 3 ∈ P₀ → 0 ∈ P₀ ∧ 3 ∈ X₀ := fun h3 =>
      ⟨(h3_06 h3).resolve_right h6n, hsink 3 h3 fun w hw h3w => by
        fin_cases w <;> simp [l12Dir] at h3w; exact h6n hw; exact h7n hw⟩
    have h4P : 4 ∈ P₀ → 0 ∈ P₀ ∧ 1 ∈ P₀ ∧ 4 ∈ X₀ := fun h4 =>
      let h1 := (h4_16 h4).resolve_right h6n
      ⟨h1_0 h1, h1, hsink 4 h4 fun w hw h4w => by
        fin_cases w <;> simp [l12Dir] at h4w; exact h6n hw; exact h7n hw⟩
    have h1P' : 1 ∈ P₀ → 2 ∈ P₀ ∨ 4 ∈ P₀ := fun h1 => by
      have h1A : 1 ∈ G11_L12_3Anchor.ancIn P₀ X₀ := by rw [← l12AncIn_eq_G11, hcan]; exact h1
      rcases G11_L12_3Anchor.mem_ancIn_iff.mp h1A with ⟨x, hx, _, hp⟩
      rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, _⟩
      · exact False.elim (hnotX1 (Finset.mem_inter.mp hx).1)
      · have hwdir : l12Dir 1 w := hw.2.2
        fin_cases w <;> simp [l12Dir] at hwdir
        · exact Or.inl hw.2.1
        · exact Or.inr hw.2.1
    have h0P' : 0 ∈ P₀ → 2 ∈ P₀ ∨ 3 ∈ P₀ ∨ 4 ∈ P₀ := fun h0 => by
      rcases h0_31 h0 with h3 | h1
      · exact Or.inr (Or.inl h3)
      · rcases h1P' h1 with h2 | h4; exact Or.inl h2; exact Or.inr (Or.inr h4)
    exact hnotS (s37_of_no6 h6n h5n h7n hnotX0 hnotX1 h1_0 h2P h3P h4P
      (fun h8 => (h8_610 h8).resolve_left h6n) (fun h9 => (h9_710 h9).resolve_left h7n)
      h10_props h0P' h1P' hsub)
  -- Helper to verify a 3-element witness `W = {a, b, c}` cleanly:
  have hmk3 : ∀ a b c : Fin 11, a ≠ b → a ≠ c → b ≠ c →
      a ∈ P₀ → b ∈ P₀ → c ∈ P₀ →
      (∀ p ∈ S37, p.2 ⊆ P₀ → openIdx11 X₀ P₀ p.2 = p.1 → Even (p.2 ∩ {a, b, c}).card) →
      ∃ W : Finset (Fin 11), W ⊆ P₀ ∧ Odd (P₀ ∩ W).card ∧
        ∀ p ∈ S37, p.2 ⊆ P₀ → openIdx11 X₀ P₀ p.2 = p.1 → Even (p.2 ∩ W).card := by
    intro a b c hab hac hbc ha hb hc hall
    refine ⟨{a, b, c}, ?_, ?_, hall⟩
    · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    · have hsub3 : ({a, b, c} : Finset (Fin 11)) ⊆ P₀ := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      rw [Finset.inter_eq_right.mpr hsub3, Finset.card_insert_of_notMem, Finset.card_pair hbc]
      · exact ⟨1, rfl⟩
      · simp [hab, hac]
  -- Helper: from `p ∈ S37`, if `v ∈ P₀` and `v ∈ p.2`, `hlock` locks all `P₀`-children of `0, 1, 5`!
  have hlock03 : ∀ {p : Finset (Fin 11) × Finset (Fin 11)}, p ∈ S37 → p.2 ⊆ P₀ → openIdx11 X₀ P₀ p.2 = p.1 →
      0 ∈ p.2 → 3 ∈ P₀ → 3 ∈ p.2 := fun hp hps hpo h0p h3P =>
    lock_child hps hpo h0p (s37_basic_props hp).1 h3P (by decide)
  have hlock14 : ∀ {p : Finset (Fin 11) × Finset (Fin 11)}, p ∈ S37 → p.2 ⊆ P₀ → openIdx11 X₀ P₀ p.2 = p.1 →
      1 ∈ p.2 → 4 ∈ P₀ → 4 ∈ p.2 := fun hp hps hpo h1p h4P =>
    lock_child hps hpo h1p (s37_basic_props hp).2.1 h4P (by decide)
  have hlock01 : ∀ {p : Finset (Fin 11) × Finset (Fin 11)}, p ∈ S37 → p.2 ⊆ P₀ → openIdx11 X₀ P₀ p.2 = p.1 →
      0 ∈ p.2 → 1 ∈ P₀ → 1 ∈ p.2 := fun hp hps hpo h0p h1P =>
    lock_child hps hpo h0p (s37_basic_props hp).1 h1P (by decide)
  have hlock02 : ∀ {p : Finset (Fin 11) × Finset (Fin 11)}, p ∈ S37 → p.2 ⊆ P₀ → openIdx11 X₀ P₀ p.2 = p.1 →
      0 ∈ p.2 → 2 ∈ P₀ → 2 ∈ p.2 := fun hp hps hpo h0p h2P =>
    lock_child hps hpo h0p (s37_basic_props hp).1 h2P (by decide)
  -- Now the **exact 8-branch selector** (verified 0 fails across all 53,540 canonical pairs!):
  by_cases h0P : 0 ∈ P₀
  · by_cases h5P : 5 ∈ P₀
    · have h4P : 4 ∈ P₀ := (h5_46 h5P).1
      by_cases h8no10 : 8 ∈ P₀ ∧ 10 ∉ P₀
      · -- **Branch 2 (`0, 5, 6, 8 ∈ P₀, 10 ∉ P₀`):** `W = {0, 3, 8}`!
        -- Need `3 ∈ P₀` (since `8 ∈ P₀, 10 ∉ P₀`: covering `8` gives `p ∈ S37` with `8 ∈ p.2, 10 ∉ p.2`, which always has `3 ∈ p.2`!).
        have h3P : 3 ∈ P₀ := by
          obtain ⟨p, hp, hps, _, h8p⟩ := hcov 8 h8no10.1
          have h10n : 10 ∉ p.2 := fun h => h8no10.2 (hps h)
          have hchk : ∀ q ∈ S37, 8 ∈ q.2 → 10 ∉ q.2 → 3 ∈ q.2 := by
            intro q hq; simp only [S37, Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          exact hps (hchk p hp h8p h10n)
        refine hmk3 0 3 8 (by decide) (by decide) (by decide) h0P h3P h8no10.1 fun p hp hps hpo => ?_
        have h10n : 10 ∉ p.2 := fun h => h8no10.2 (hps h)
        have hl03 : 0 ∈ p.2 → 3 ∈ p.2 := fun h => hlock03 hp hps hpo h h3P
        have hl68 : 6 ∈ p.2 → 6 ∉ p.1 → 8 ∈ p.2 := fun h6 h6n => lock_child hps hpo h6 h6n h8no10.1 (by decide)
        have hl36 : 3 ∈ p.2 → 3 ∉ p.1 → 6 ∈ p.2 := fun h3 h3n => lock_child hps hpo h3 h3n h6P (by decide)
        have hchk : ∀ q ∈ S37, 10 ∉ q.2 → (0 ∈ q.2 → 3 ∈ q.2) →
            (6 ∈ q.2 → 6 ∉ q.1 → 8 ∈ q.2) → (3 ∈ q.2 → 3 ∉ q.1 → 6 ∈ q.2) →
            Even (q.2 ∩ {0, 3, 8}).card := by
          intro q hq; simp only [S37, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact hchk p hp h10n hl03 hl68 hl36
      · by_cases h9no8 : 8 ∉ P₀ ∧ 9 ∈ P₀
        · -- **Branch 3 (`0, 4, 5, 6, 9 ∈ P₀, 8 ∉ P₀`):** `W = {0, 4, 9}`!
          -- Note `10 ∉ P₀` (since `10 ∈ P₀ → 8 ∈ P₀`), `7 ∈ P₀` (since `9 ∈ P₀, 10 ∉ P₀`), and `1 ∈ P₀`?
          -- Wait: if `1 ∉ P₀`, then `P₀ ⊆ {0, 3, 4, 5, 6, 7, 9}`, which IS in `S37`!
          have h10n : 10 ∉ P₀ := fun h10 => h9no8.1 (h10_props h10).1
          have h7P : 7 ∈ P₀ := (h9_710 h9no8.2).resolve_right h10n
          have h1P : 1 ∈ P₀ := by
            by_contra h1n
            have h2n : 2 ∉ P₀ := fun h2 => h1n (h2_01 h2).2
            have h3P : 3 ∈ P₀ := (h0_31 h0P).resolve_right h1n
            have h4nX : 4 ∉ X₀ := fun h4X => by
              obtain ⟨p, hp, hps, hpo, h4p⟩ := hcov 4 h4P
              have h4p1 := (valid_S37_locks hps hpo).1 4 h4p h4X
              have hchk : ∀ q ∈ S37, 4 ∈ q.1 → 1 ∈ q.2 := by
                intro q hq; simp only [S37, Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              exact h1n (hps (hchk p hp h4p1))
            have h7nX : 7 ∉ X₀ := fun h7X => by
              obtain ⟨p, hp, hps, hpo, h7p⟩ := hcov 7 h7P
              have h7p1 := (valid_S37_locks hps hpo).1 7 h7p h7X
              have hl79 : 7 ∈ p.2 → 7 ∉ p.1 → 9 ∈ p.2 := fun a b => lock_child hps hpo a b h9no8.2 (by decide)
              have hchk : ∀ q ∈ S37, 7 ∈ q.1 → 8 ∈ q.2 ∨ (q.1 = {7} ∧ q.2 = {3, 6, 7}) := by
                intro q hq; simp only [S37, Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              rcases hchk p hp h7p1 with h8p | ⟨_, hp2⟩
              · exact h9no8.1 (hps h8p)
              · -- Wait: if `p = ({7}, {3, 6, 7})`, `7 ∈ X₀` is fine, EXCEPT `3 → 6` and `7 → 9 ∈ P₀ \ p.2` puts `7 ∈ p.1`!
                --Wait: `({7}, {3, 6, 7})` has `7 ∈ p.1`, so `7 ∈ X₀` IS covered! What about `9`?
                -- Covering `9` gives `p' ∈ S37` with `9 ∈ p'.2`: EVERY `q ∈ S37` with `9 ∈ q.2, 10 ∉ q.2` has `7 ∈ q.2 ∧ 7 ∉ q.1`!
                obtain ⟨q, hq, hqs, hqo, h9q⟩ := hcov 9 h9no8.2
                have h10nq : 10 ∉ q.2 := fun h => h10n (hqs h)
                have hchk9 : ∀ r ∈ S37, 9 ∈ r.2 → 10 ∉ r.2 → 7 ∈ r.2 ∧ 7 ∉ r.1 := by
                  intro r hr; simp only [S37, Finset.mem_insert, Finset.mem_singleton] at hr
                  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                have h7q := hchk9 q hq h9q h10nq
                exact h7q.2 ((valid_S37_locks hqs hqo).1 7 h7q.1 h7X)
            have h9X : 9 ∈ X₀ := hsink 9 h9no8.2 fun w hw h9w => by
              fin_cases w <;> simp [l12Dir] at h9w; exact h10n hw
            have hPeq : P₀ = {0, 3, 4, 5, 6, 7, 9} := by
              ext v; fin_cases v <;> simp [h0P, h1n, h2n, h3P, h4P, h5P, h6P, h7P, h9no8.1, h9no8.2, h10n]
            have hmemX : ∀ v : Fin 11, v ∈ X₀ ↔ (v = 3 ∧ 3 ∈ X₀) ∨ (v = 6 ∧ 6 ∈ X₀) ∨ v = 9 := by
              intro v; fin_cases v <;> simp [hnotX0, hnotX1, hnotX5, h4nX, h7nX, h9X,
                hnotX 2 h2n, hnotX 8 h9no8.1, hnotX 10 h10n]
            generalize hb3 : decide (3 ∈ X₀) = b3
            generalize hb6 : decide (6 ∈ X₀) = b6
            have h3x : 3 ∈ X₀ ↔ b3 = true := by rw [← hb3, decide_eq_true_iff]
            have h6x : 6 ∈ X₀ ↔ b6 = true := by rw [← hb6, decide_eq_true_iff]
            have hXeq : X₀ = Finset.univ.filter (fun v : Fin 11 => (v = 3 ∧ b3 = true) ∨ (v = 6 ∧ b6 = true) ∨ v = 9) := by
              ext v; simp [hmemX v, h3x, h6x]
            exact hnotS (by rw [hXeq, hPeq]; cases b3 <;> cases b6 <;> decide)
          refine hmk3 0 4 9 (by decide) (by decide) (by decide) h0P h4P h9no8.2 fun p hp hps hpo => ?_
          have h8n : 8 ∉ p.2 := fun h => h9no8.1 (hps h)
          have hl01 : 0 ∈ p.2 → 1 ∈ p.2 := fun h => hlock01 hp hps hpo h h1P
          have hl14 : 1 ∈ p.2 → 4 ∈ p.2 := fun h => hlock14 hp hps hpo h h4P
          have hl67 : 6 ∈ p.2 → 6 ∉ p.1 → 7 ∈ p.2 := fun h6 h6n => lock_child hps hpo h6 h6n h7P (by decide)
          have hl79 : 7 ∈ p.2 → 7 ∉ p.1 → 9 ∈ p.2 := fun h7 h7n => lock_child hps hpo h7 h7n h9no8.2 (by decide)
          -- Also `({6}, {4, 5, 6})` has `6 ∈ p.1`, so `6 ∈ X₀ ∨ 7 ∈ P₀ \ p.2`; wait if `6 ∈ p.2` and `7 ∉ p.2`, `6 ∈ p.1` is fine —
          -- wait why is `({6}, {4, 5, 6})` NOT valid when `9 ∈ P₀`? Check: in `({6}, {4, 5, 6})`, `4, 5, 6 ∈ p.2`, `7 ∈ P₀ \ p.2`!
          -- Wait: `4 → 7 ∈ P₀ \ p.2` forces **`4 ∈ p.1`**!! Contradicting `4 ∉ {6}`!!
          have hl47 : 4 ∈ p.2 → 4 ∉ p.1 → 7 ∈ p.2 := fun h4 h4n => lock_child hps hpo h4 h4n h7P (by decide)
          have hchk : ∀ q ∈ S37, 8 ∉ q.2 → (0 ∈ q.2 → 1 ∈ q.2) → (1 ∈ q.2 → 4 ∈ q.2) →
              (4 ∈ q.2 → 4 ∉ q.1 → 7 ∈ q.2) → (7 ∈ q.2 → 7 ∉ q.1 → 9 ∈ q.2) →
              Even (q.2 ∩ {0, 4, 9}).card := by
            intro q hq; simp only [S37, Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          exact hchk p hp h8n hl01 hl14 hl47 hl79
        · -- Now: `(8 ∉ P₀ ∨ 10 ∈ P₀)` AND `(8 ∈ P₀ ∨ 9 ∉ P₀)` ⇒ `(8 ∉ P₀ ∧ 9 ∉ P₀ ∧ 10 ∉ P₀) ∨ 10 ∈ P₀`!
          have h8910 : (8 ∉ P₀ ∧ 9 ∉ P₀ ∧ 10 ∉ P₀) ∨ 10 ∈ P₀ := by
            by_cases h10 : 10 ∈ P₀
            · exact Or.inr h10
            · have h8n : 8 ∉ P₀ := fun h8 => h8no10 ⟨h8, h10⟩
              have h9n : 9 ∉ P₀ := fun h9 => h9no8 ⟨h8n, h9⟩
              exact Or.inl ⟨h8n, h9n, h10⟩
          by_cases h1P : 1 ∈ P₀
          · -- **Branch 4 (`0, 1, 4, 5, 6 ∈ P₀`, and either `10 ∈ P₀` or `8, 9, 10 ∉ P₀`):** `W = {0, 4, 5}`!
            refine hmk3 0 4 5 (by decide) (by decide) (by decide) h0P h4P h5P fun p hp hps hpo => ?_
            have hl01 : 0 ∈ p.2 → 1 ∈ p.2 := fun h => hlock01 hp hps hpo h h1P
            have hl14 : 1 ∈ p.2 → 4 ∈ p.2 := fun h => hlock14 hp hps hpo h h4P
            -- Notice the ONLY odd `p ∈ S37` that isn't immediately killed by `hl01, hl14, h8910` are
            -- `({8}, {3, 4, 6, 8})` (when `7 ∉ P₀`) and `({8, 9}, {3, 4, 6, 7, 8, 9})` (when `7 ∈ P₀`),
            -- BOTH of which force `(X₀, P₀) ∈ Sur6`!
            by_contra hodd
            have hchk : ∀ q ∈ S37, (0 ∈ q.2 → 1 ∈ q.2) → (1 ∈ q.2 → 4 ∈ q.2) →
                ¬ Even (q.2 ∩ {0, 4, 5}).card →
                (q = ({8}, {3, 4, 6, 8}) ∨ q = ({9}, {3, 4, 6, 7, 9}) ∨ q = ({8, 9}, {3, 4, 6, 7, 8, 9})) := by
              intro q hq; simp only [S37, Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            have hq3 := hchk p hp hl01 hl14 hodd
            -- In all 3 cases, `8 ∈ P₀ ∨ 9 ∈ P₀`, so `10 ∈ P₀` (by `h8910`)!
            have h10P : 10 ∈ P₀ := h8910.resolve_left fun ⟨h8n, h9n, _⟩ => by
              rcases hq3 with rfl | rfl | rfl
              · exact h8n (hps (by decide))
              · exact h9n (hps (by decide))
              · exact h8n (hps (by decide))
            have h10pr := h10_props h10P
            have h3P : 3 ∈ P₀ := by rcases hq3 with rfl | rfl | rfl <;> exact hps (by decide)
            -- In fact `({9}, {3, 4, 6, 7, 9})` is impossible since `6 → 8 ∈ P₀ \ p.2` forces `6 ∈ p.1`!
            -- And `({8}, {3, 4, 6, 8})` forces `7 ∉ P₀` (since `6 → 7 ∈ P₀ \ p.2` would force `6 ∈ p.1`)!
            -- And in BOTH remaining cases, `3, 4, 6, 7 ∉ X₀`, forcing `(X₀, P₀) ∈ Sur6`!
            have h3nX : 3 ∉ X₀ := fun h3X => by
              rcases hq3 with rfl | rfl | rfl
              · exact absurd ((valid_S37_locks hps hpo).1 3 (by decide) h3X) (by decide)
              · exact absurd ((valid_S37_locks hps hpo).1 3 (by decide) h3X) (by decide)
              · exact absurd ((valid_S37_locks hps hpo).1 3 (by decide) h3X) (by decide)
            have h4nX : 4 ∉ X₀ := fun h4X => by
              rcases hq3 with rfl | rfl | rfl
              · exact absurd ((valid_S37_locks hps hpo).1 4 (by decide) h4X) (by decide)
              · exact absurd ((valid_S37_locks hps hpo).1 4 (by decide) h4X) (by decide)
              · exact absurd ((valid_S37_locks hps hpo).1 4 (by decide) h4X) (by decide)
            have h6nX : 6 ∉ X₀ := fun h6X => by
              rcases hq3 with rfl | rfl | rfl
              · exact absurd ((valid_S37_locks hps hpo).1 6 (by decide) h6X) (by decide)
              · exact absurd ((valid_S37_locks hps hpo).1 6 (by decide) h6X) (by decide)
              · exact absurd ((valid_S37_locks hps hpo).1 6 (by decide) h6X) (by decide)
            have h7nX : 7 ∉ X₀ := fun h7X => by
              rcases hq3 with rfl | rfl | rfl
              · exact absurd (lock_child (u := 6) (w := 7) hps hpo (by decide) (by decide) (hsub h7X) (by decide)) (by decide)
              · exact absurd ((valid_S37_locks hps hpo).1 7 (by decide) h7X) (by decide)
              · exact absurd ((valid_S37_locks hps hpo).1 7 (by decide) h7X) (by decide)
            have hmemX : ∀ v : Fin 11, v ∈ X₀ ↔ (v = 2 ∧ 2 ∈ X₀) ∨ v = 10 := by
              intro v; fin_cases v <;> simp [hnotX0, hnotX1, h3nX, h4nX, hnotX5, h6nX, h7nX,
                h10pr.2.2.2.1, h10pr.2.2.2.2, h10pr.2.2.1]
            generalize hb2 : decide (2 ∈ P₀) = b2
            generalize hb7 : decide (7 ∈ P₀) = b7
            generalize hb2X : decide (2 ∈ X₀) = b2X
            have h2p : 2 ∈ P₀ ↔ b2 = true := by rw [← hb2, decide_eq_true_iff]
            have h7p : 7 ∈ P₀ ↔ b7 = true := by rw [← hb7, decide_eq_true_iff]
            have h2x : 2 ∈ X₀ ↔ b2X = true := by rw [← hb2X, decide_eq_true_iff]
            have h2imp : b2X = true → b2 = true := fun h => h2p.mp (hsub (h2x.mpr h))
            have hPeq : P₀ = Finset.univ.filter (fun v : Fin 11 =>
                v ≠ 2 ∧ v ≠ 7 ∨ (v = 2 ∧ b2 = true) ∨ (v = 7 ∧ b7 = true)) := by
              ext v; fin_cases v <;> simp [h0P, h1P, h2p, h3P, h4P, h5P, h6P, h7p, h10pr.1, h10pr.2.1, h10P]
            have hXeq : X₀ = Finset.univ.filter (fun v : Fin 11 => (v = 2 ∧ b2X = true) ∨ v = 10) := by
              ext v; simp [hmemX v, h2x]
            rw [hXeq, hPeq] at hnot6
            cases b2 <;> cases b7 <;> cases b2X
            all_goals try exact absurd (h2imp rfl) (by decide)
            all_goals exact hnot6 (by decide)
          · -- **Branch 5 (`0, 4, 5, 6 ∈ P₀, 1 ∉ P₀`):** `10 ∈ P₀` and `7 ∈ P₀` (else in `S37`!), `W = {4, 9, 10}`!
            have h2n : 2 ∉ P₀ := fun h2 => h1P (h2_01 h2).2
            have h3P : 3 ∈ P₀ := (h0_31 h0P).resolve_right h1P
            have h4nX : 4 ∉ X₀ := fun h4X => by
              obtain ⟨p, hp, hps, hpo, h4p⟩ := hcov 4 h4P
              have h4p1 := (valid_S37_locks hps hpo).1 4 h4p h4X
              have hchk : ∀ q ∈ S37, 4 ∈ q.1 → 1 ∈ q.2 := by
                intro q hq; simp only [S37, Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              exact h1P (hps (hchk p hp h4p1))
            have h10P : 10 ∈ P₀ := h8910.resolve_left fun ⟨h8n, h9n, h10n⟩ => by
              have h7n : 7 ∉ P₀ := fun h7 => by
                -- If `7 ∈ P₀` and `8, 9, 10 ∉ P₀`: `7 ∈ X₀` (sink!), covering `7` gives `q ∈ S37` with `7 ∈ q.1, 8 ∉ q.2` → `q = ({7}, {3, 6, 7})`,
                -- wait: `6 ∈ P₀` with `5 ∈ P₀`, covering `5` gives `q'` with `5 ∈ q'.2`, and `7 ∈ P₀ \ q'.2` forces `6 ∈ q'.1` (`4 → 7` forces `4 ∈ q'.1`, impossible since `4 ∉ q'.1` when `5 ∈ q'.2`!).
                obtain ⟨q, hq, hqs, hqo, h5q⟩ := hcov 5 h5P
                have h4q := ((s37_basic_props hq).2.2.2.2.2.1 h5q)
                have h7q : 7 ∈ q.2 := lock_child hqs hqo h4q.1 h4q.2.1 h7 (by decide)
                have h9q : 9 ∈ q.2 := by
                  have hchk : ∀ r ∈ S37, 5 ∈ r.2 → 7 ∈ r.2 → 9 ∈ r.2 := by
                    intro r hr; simp only [S37, Finset.mem_insert, Finset.mem_singleton] at hr
                    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                  exact hchk q hq h5q h7q
                exact h9n (hqs h9q)
              have h6X : 6 ∈ X₀ := hsink 6 h6P fun w hw h6w => by
                fin_cases w <;> simp [l12Dir] at h6w; exact h7n hw; exact h8n hw
              have hPeq : P₀ = {0, 3, 4, 5, 6} := by
                ext v; fin_cases v <;> simp [h0P, h1P, h2n, h3P, h4P, h5P, h6P, h7n, h8n, h9n, h10n]
              have hmemX : ∀ v : Fin 11, v ∈ X₀ ↔ (v = 3 ∧ 3 ∈ X₀) ∨ v = 6 := by
                intro v; fin_cases v <;> simp [hnotX0, hnotX1, h4nX, hnotX5, h6X,
                  hnotX 2 h2n, hnotX 7 h7n, hnotX 8 h8n, hnotX 9 h9n, hnotX 10 h10n]
              by_cases b3 : 3 ∈ X₀
              · have hXeq : X₀ = {3, 6} := by ext v; rw [hmemX v]; fin_cases v <;> simp [b3]
                exact hnotS (by rw [hXeq, hPeq]; decide)
              · have hXeq : X₀ = {6} := by ext v; rw [hmemX v]; fin_cases v <;> simp [b3]
                exact hnotS (by rw [hXeq, hPeq]; decide)
            have h10pr := h10_props h10P
            have h7P : 7 ∈ P₀ := by
              by_contra h7n
              have hPeq : P₀ = {0, 3, 4, 5, 6, 8, 9, 10} := by
                ext v; fin_cases v <;> simp [h0P, h1P, h2n, h3P, h4P, h5P, h6P, h7n, h10pr.1, h10pr.2.1, h10P]
              have hmemX : ∀ v : Fin 11, v ∈ X₀ ↔ (v = 3 ∧ 3 ∈ X₀) ∨ (v = 6 ∧ 6 ∈ X₀) ∨ v = 10 := by
                intro v; fin_cases v <;> simp [hnotX0, hnotX1, h4nX, hnotX5, h10pr.2.2.1, h10pr.2.2.2.1, h10pr.2.2.2.2,
                  hnotX 2 h2n, hnotX 7 h7n]
              generalize hb3 : decide (3 ∈ X₀) = b3
              generalize hb6 : decide (6 ∈ X₀) = b6
              have h3x : 3 ∈ X₀ ↔ b3 = true := by rw [← hb3, decide_eq_true_iff]
              have h6x : 6 ∈ X₀ ↔ b6 = true := by rw [← hb6, decide_eq_true_iff]
              have hXeq : X₀ = Finset.univ.filter (fun v : Fin 11 => (v = 3 ∧ b3 = true) ∨ (v = 6 ∧ b6 = true) ∨ v = 10) := by
                ext v; simp [hmemX v, h3x, h6x]
              exact hnotS (by rw [hXeq, hPeq]; cases b3 <;> cases b6 <;> decide)
            refine hmk3 4 9 10 (by decide) (by decide) (by decide) h4P h10pr.2.1 h10P fun p hp hps hpo => ?_
            have h1n : 1 ∉ p.2 := fun h => h1P (hps h)
            have hl47 : 4 ∈ p.2 → 4 ∉ p.1 → 7 ∈ p.2 := fun h4 h4n => lock_child hps hpo h4 h4n h7P (by decide)
            have hl810 : 8 ∈ p.2 → 8 ∉ p.1 → 10 ∈ p.2 := fun h8 h8n => lock_child hps hpo h8 h8n h10P (by decide)
            have hl910 : 9 ∈ p.2 → 9 ∉ p.1 → 10 ∈ p.2 := fun h9 h9n => lock_child hps hpo h9 h9n h10P (by decide)
            have hchk : ∀ q ∈ S37, 1 ∉ q.2 → (4 ∈ q.2 → 4 ∉ q.1 → 7 ∈ q.2) →
                (8 ∈ q.2 → 8 ∉ q.1 → 10 ∈ q.2) → (9 ∈ q.2 → 9 ∉ q.1 → 10 ∈ q.2) →
                Even (q.2 ∩ {4, 9, 10}).card := by
              intro q hq; simp only [S37, Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            exact hchk p hp h1n hl47 hl810 hl910
    · -- **Branch 1 (`0, 6 ∈ P₀, 5 ∉ P₀`):** `3 ∈ P₀` (from `h6_35`) and `W = {0, 3, 6}`!
      have h3P : 3 ∈ P₀ := (h6_35 h6P).resolve_right h5P
      refine hmk3 0 3 6 (by decide) (by decide) (by decide) h0P h3P h6P fun p hp hps hpo => ?_
      have h5n : 5 ∉ p.2 := fun h => h5P (hps h)
      have hl03 : 0 ∈ p.2 → 3 ∈ p.2 := fun h => hlock03 hp hps hpo h h3P
      have hchk : ∀ q ∈ S37, 5 ∉ q.2 → (0 ∈ q.2 → 3 ∈ q.2) → Even (q.2 ∩ {0, 3, 6}).card := by
        intro q hq; simp only [S37, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact hchk p hp h5n hl03
  · -- Now `0 ∉ P₀` (hence `1 ∉ P₀`, `2 ∉ P₀`!).
    have h1n : 1 ∉ P₀ := fun h1 => h0P (h1_0 h1)
    have h2n : 2 ∉ P₀ := fun h2 => h0P (h2_01 h2).1
    by_cases h35 : 3 ∈ P₀ ∧ 5 ∈ P₀
    · -- **Branch 6 (`0 ∉ P₀, 3, 5, 6 ∈ P₀`):** `W = {3, 5, 6}`!
      refine hmk3 3 5 6 (by decide) (by decide) (by decide) h35.1 h35.2 h6P fun p hp hps _ => ?_
      have h0n : 0 ∉ p.2 := fun h => h0P (hps h)
      have hchk : ∀ q ∈ S37, 0 ∉ q.2 → Even (q.2 ∩ {3, 5, 6}).card := by
        intro q hq; simp only [S37, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact hchk p hp h0n
    · -- Now `0 ∉ P₀` and `(3 ∉ P₀ ∨ 5 ∉ P₀)`.
      by_cases h4710 : 4 ∈ P₀ ∧ 7 ∈ P₀ ∧ 10 ∈ P₀
      · -- **Branch 7 (`0 ∉ P₀, 4, 7, 10 ∈ P₀`):** `W = {4, 9, 10}`!
        have h10pr := h10_props h4710.2.2
        refine hmk3 4 9 10 (by decide) (by decide) (by decide) h4710.1 h10pr.2.1 h4710.2.2 fun p hp hps hpo => ?_
        have h0n : 0 ∉ p.2 := fun h => h0P (hps h)
        have hl47 : 4 ∈ p.2 → 4 ∉ p.1 → 7 ∈ p.2 := fun h4 h4n => lock_child hps hpo h4 h4n h4710.2.1 (by decide)
        have hchk : ∀ q ∈ S37, 0 ∉ q.2 → (4 ∈ q.2 → 4 ∉ q.1 → 7 ∈ q.2) → Even (q.2 ∩ {4, 9, 10}).card := by
          intro q hq; simp only [S37, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact hchk p hp h0n hl47
      · -- **Branch 8 (`0 ∉ P₀`, `3 ∉ P₀ ∨ 5 ∉ P₀`, `¬(4,7,10 ∈ P₀)`):** MUST have `3, 8, 9 ∈ P₀, 5 ∉ P₀` and `W = {3, 8, 9}`!
        -- First show `5 ∉ P₀`: if `5 ∈ P₀`, then `3 ∉ P₀` (by `h35`), `4, 6 ∈ P₀`, so `P₀ ⊆ {4, 5, 6, 7, 8, 9, 10}` with `¬(7 ∈ P₀ ∧ 10 ∈ P₀)` ⇒ `(X₀, P₀) ∈ S37`!
        have h5n : 5 ∉ P₀ := fun h5P => by
          have h3n : 3 ∉ P₀ := fun h3 => h35 ⟨h3, h5P⟩
          have h4P : 4 ∈ P₀ := (h5_46 h5P).1
          have h4nX : 4 ∉ X₀ := fun h4X => by
            obtain ⟨q, hq, hqs, hqo, h4q⟩ := hcov 4 h4P
            have hchk : ∀ r ∈ S37, 4 ∈ r.1 → 1 ∈ r.2 := by
              intro r hr; simp only [S37, Finset.mem_insert, Finset.mem_singleton] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            exact h1n (hqs (hchk q hq ((valid_S37_locks hqs hqo).1 4 h4q h4X)))
          by_cases h10P : 10 ∈ P₀
          · have h7n : 7 ∉ P₀ := fun h7 => h4710 ⟨h4P, h7, h10P⟩
            have h10pr := h10_props h10P
            have hPeq : P₀ = {4, 5, 6, 8, 9, 10} := by
              ext v; fin_cases v <;> simp [h0P, h1n, h2n, h3n, h4P, h5P, h6P, h7n, h10pr.1, h10pr.2.1, h10P]
            have hmemX : ∀ v : Fin 11, v ∈ X₀ ↔ (v = 6 ∧ 6 ∈ X₀) ∨ v = 10 := by
              intro v; fin_cases v <;> simp [hnotX0, hnotX1, h4nX, hnotX5, h10pr.2.2.1, h10pr.2.2.2.1, h10pr.2.2.2.2,
                hnotX 2 h2n, hnotX 3 h3n, hnotX 7 h7n]
            by_cases b6 : 6 ∈ X₀
            · exact hnotS (by rw [show X₀ = {6, 10} by ext v; rw [hmemX v]; fin_cases v <;> simp [b6], hPeq]; decide)
            · exact hnotS (by rw [show X₀ = {10} by ext v; rw [hmemX v]; fin_cases v <;> simp [b6], hPeq]; decide)
          · have h8n : 8 ∉ P₀ := fun h8 => by
              obtain ⟨q, hq, hqs, _, h8q⟩ := hcov 8 h8
              have hchk : ∀ r ∈ S37, 8 ∈ r.2 → 3 ∈ r.2 ∨ 10 ∈ r.2 := by
                intro r hr; simp only [S37, Finset.mem_insert, Finset.mem_singleton] at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              exact (hchk q hq h8q).elim (fun h => h3n (hqs h)) (fun h => h10P (hqs h))
            by_cases h9P : 9 ∈ P₀
            · have h7P : 7 ∈ P₀ := (h9_710 h9P).resolve_right h10P
              have h7nX : 7 ∉ X₀ := fun h7X => by
                obtain ⟨q, hq, hqs, hqo, h9q⟩ := hcov 9 h9P
                have h10nq : 10 ∉ q.2 := fun h => h10P (hqs h)
                have hchk9 : ∀ r ∈ S37, 9 ∈ r.2 → 10 ∉ r.2 → 7 ∈ r.2 ∧ 7 ∉ r.1 := by
                  intro r hr; simp only [S37, Finset.mem_insert, Finset.mem_singleton] at hr
                  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                have h7q := hchk9 q hq h9q h10nq
                exact h7q.2 ((valid_S37_locks hqs hqo).1 7 h7q.1 h7X)
              have h9X : 9 ∈ X₀ := hsink 9 h9P fun w hw h9w => by
                fin_cases w <;> simp [l12Dir] at h9w; exact h10P hw
              have hPeq : P₀ = {4, 5, 6, 7, 9} := by
                ext v; fin_cases v <;> simp [h0P, h1n, h2n, h3n, h4P, h5P, h6P, h7P, h8n, h9P, h10P]
              have hmemX : ∀ v : Fin 11, v ∈ X₀ ↔ (v = 6 ∧ 6 ∈ X₀) ∨ v = 9 := by
                intro v; fin_cases v <;> simp [hnotX0, hnotX1, h4nX, hnotX5, h7nX, h9X,
                  hnotX 2 h2n, hnotX 3 h3n, hnotX 8 h8n, hnotX 10 h10P]
              by_cases b6 : 6 ∈ X₀
              · exact hnotS (by rw [show X₀ = {6, 9} by ext v; rw [hmemX v]; fin_cases v <;> simp [b6], hPeq]; decide)
              · exact hnotS (by rw [show X₀ = {9} by ext v; rw [hmemX v]; fin_cases v <;> simp [b6], hPeq]; decide)
            · have h7n : 7 ∉ P₀ := fun h7 => by
                obtain ⟨q, hq, hqs, hqo, h5q⟩ := hcov 5 h5P
                have h4q := (s37_basic_props hq).2.2.2.2.2.1 h5q
                have h7q : 7 ∈ q.2 := lock_child hqs hqo h4q.1 h4q.2.1 h7 (by decide)
                have hchk : ∀ r ∈ S37, 5 ∈ r.2 → 7 ∈ r.2 → 9 ∈ r.2 := by
                  intro r hr; simp only [S37, Finset.mem_insert, Finset.mem_singleton] at hr
                  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                exact h9P (hqs (hchk q hq h5q h7q))
              have h6X : 6 ∈ X₀ := hsink 6 h6P fun w hw h6w => by
                fin_cases w <;> simp [l12Dir] at h6w; exact h7n hw; exact h8n hw
              have hPeq : P₀ = {4, 5, 6} := by
                ext v; fin_cases v <;> simp [h0P, h1n, h2n, h3n, h4P, h5P, h6P, h7n, h8n, h9P, h10P]
              have hXeq : X₀ = {6} := by
                ext v; fin_cases v <;> simp [hnotX0, hnotX1, h4nX, hnotX5, h6X,
                  hnotX 2 h2n, hnotX 3 h3n, hnotX 7 h7n, hnotX 8 h8n, hnotX 9 h9P, hnotX 10 h10P]
              exact hnotS (by rw [hXeq, hPeq]; decide)
        -- Now `0 ∉ P₀`, `5 ∉ P₀`, `6 ∈ P₀` ⇒ `3 ∈ P₀`, AND `10 ∈ P₀` (else `P₀ ⊆ {3, 4, 6, 7, 8, 9}` is in `S37`!)
        have h3P : 3 ∈ P₀ := (h6_35 h6P).resolve_right h5n
        have h10P : 10 ∈ P₀ := by
          by_contra h10n
          -- Every `q ∈ S37` with `0 ∉ q.2, 5 ∉ q.2, 10 ∉ q.2` is one of the 6 pairs in `{3,4,6,7,8,9}`!
          -- In particular `3 ∉ X₀`, `4 ∉ X₀`, `6 ∉ X₀`!
          have hnoX346 : 3 ∉ X₀ ∧ 4 ∉ X₀ ∧ 6 ∉ X₀ := by
            refine ⟨fun hX => ?_, fun hX => ?_, fun hX => ?_⟩
            · obtain ⟨q, hq, hqs, hqo, hmq⟩ := hcov 3 (hsub hX)
              have h0q : 0 ∉ q.2 := fun h => h0P (hqs h)
              have h5q : 5 ∉ q.2 := fun h => h5n (hqs h)
              have h3q1 := (valid_S37_locks hqs hqo).1 3 hmq hX
              have hchk : ∀ r ∈ S37, 0 ∉ r.2 → 5 ∉ r.2 → 3 ∉ r.1 := by
                intro r hr; simp only [S37, Finset.mem_insert, Finset.mem_singleton] at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              exact hchk q hq h0q h5q h3q1
            · obtain ⟨q, hq, hqs, hqo, hmq⟩ := hcov 4 (hsub hX)
              have h0q : 0 ∉ q.2 := fun h => h0P (hqs h)
              have h4q1 := (valid_S37_locks hqs hqo).1 4 hmq hX
              have hchk : ∀ r ∈ S37, 0 ∉ r.2 → 4 ∉ r.1 := by
                intro r hr; simp only [S37, Finset.mem_insert, Finset.mem_singleton] at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              exact hchk q hq h0q h4q1
            · obtain ⟨q, hq, hqs, hqo, hmq⟩ := hcov 6 (hsub hX)
              have h5q : 5 ∉ q.2 := fun h => h5n (hqs h)
              have h6q1 := (valid_S37_locks hqs hqo).1 6 hmq hX
              have hchk : ∀ r ∈ S37, 5 ∉ r.2 → 6 ∉ r.1 := by
                intro r hr; simp only [S37, Finset.mem_insert, Finset.mem_singleton] at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              exact hchk q hq h5q h6q1
          have h9_47 : 9 ∈ P₀ → 4 ∈ P₀ ∧ 7 ∈ P₀ ∧ 9 ∈ X₀ ∧ 7 ∉ X₀ := fun h9 => by
            obtain ⟨q, hq, hqs, hqo, h9q⟩ := hcov 9 h9
            have h5q : 5 ∉ q.2 := fun h => h5n (hqs h)
            have h10q : 10 ∉ q.2 := fun h => h10n (hqs h)
            have hchk : ∀ r ∈ S37, 5 ∉ r.2 → 10 ∉ r.2 → 9 ∈ r.2 → 4 ∈ r.2 ∧ 7 ∈ r.2 ∧ 7 ∉ r.1 := by
              intro r hr; simp only [S37, Finset.mem_insert, Finset.mem_singleton] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            have hr := hchk q hq h5q h10q h9q
            exact ⟨hqs hr.1, hqs hr.2.1, hsink 9 h9 fun w hw h9w => by fin_cases w <;> simp [l12Dir] at h9w; exact h10n hw,
              fun h7X => hr.2.2 ((valid_S37_locks hqs hqo).1 7 hr.2.1 h7X)⟩
          have h7_no49 : 7 ∈ X₀ → 4 ∉ P₀ ∧ 9 ∉ P₀ := fun h7X => by
            have h9n : 9 ∉ P₀ := fun h9 => (h9_47 h9).2.2.2 h7X
            have h4n : 4 ∉ P₀ := fun h4 => by
              obtain ⟨q, hq, hqs, hqo, h4q⟩ := hcov 4 h4
              have h0q : 0 ∉ q.2 := fun h => h0P (hqs h)
              have h5q : 5 ∉ q.2 := fun h => h5n (hqs h)
              have h7q : 7 ∈ q.2 := lock_child hqs hqo h4q ((s37_basic_props hq).2.2.2.2.2.2.1 (by
                have hc : ∀ r ∈ S37, 0 ∉ r.2 → 4 ∈ r.2 → 6 ∈ r.2 := by
                  intro r hr; simp only [S37, Finset.mem_insert, Finset.mem_singleton] at hr
                  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                exact hc q hq h0q h4q)).2.2 (hsub h7X) (by decide)
              have h7q1 := (valid_S37_locks hqs hqo).1 7 h7q h7X
              have hc2 : ∀ r ∈ S37, 0 ∉ r.2 → 5 ∉ r.2 → 4 ∈ r.2 → 7 ∉ r.1 := by
                intro r hr; simp only [S37, Finset.mem_insert, Finset.mem_singleton] at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              exact hc2 q hq h0q h5q h4q h7q1
            exact ⟨h4n, h9n⟩
          have h8X_of : 8 ∈ P₀ → 8 ∈ X₀ := fun h8 => hsink 8 h8 fun w hw h8w => by
            fin_cases w <;> simp [l12Dir] at h8w; exact h10n hw
          have h7_X_or_9 : 7 ∈ P₀ → 7 ∈ X₀ ∨ 9 ∈ P₀ := fun h7 => by
            by_cases h9 : 9 ∈ P₀; exact Or.inr h9
            exact Or.inl (hsink 7 h7 fun w hw h7w => by fin_cases w <;> simp [l12Dir] at h7w; exact h9 hw)
          have h6_78 : 7 ∈ P₀ ∨ 8 ∈ P₀ := by
            by_contra h78; push Not at h78
            exact hnoX346.2.2 (hsink 6 h6P fun w hw h6w => by
              fin_cases w <;> simp [l12Dir] at h6w; exact h78.1 hw; exact h78.2 hw)
          have hmemP : ∀ v : Fin 11, v ∈ P₀ ↔
              v = 3 ∨ (v = 4 ∧ 4 ∈ P₀) ∨ v = 6 ∨ (v = 7 ∧ 7 ∈ P₀) ∨ (v = 8 ∧ 8 ∈ P₀) ∨ (v = 9 ∧ 9 ∈ P₀) := by
            intro v; fin_cases v <;> simp [h0P, h1n, h2n, h3P, h5n, h6P, h10n]
          have hmemX : ∀ v : Fin 11, v ∈ X₀ ↔ (v = 7 ∧ 7 ∈ X₀) ∨ (v = 8 ∧ 8 ∈ P₀) ∨ (v = 9 ∧ 9 ∈ P₀) := by
            intro v; fin_cases v <;> simp [hnotX0, hnotX1, hnoX346.1, hnoX346.2.1, hnotX5, hnoX346.2.2,
              hnotX 2 h2n, hnotX 10 h10n]
            · exact ⟨fun h => hsub h, h8X_of⟩
            · exact ⟨fun h => hsub h, fun h => (h9_47 h).2.2.1⟩
          generalize hb4 : decide (4 ∈ P₀) = b4
          generalize hb7 : decide (7 ∈ P₀) = b7
          generalize hb8 : decide (8 ∈ P₀) = b8
          generalize hb9 : decide (9 ∈ P₀) = b9
          have h4p : 4 ∈ P₀ ↔ b4 = true := by rw [← hb4, decide_eq_true_iff]
          have h7p : 7 ∈ P₀ ↔ b7 = true := by rw [← hb7, decide_eq_true_iff]
          have h8p : 8 ∈ P₀ ↔ b8 = true := by rw [← hb8, decide_eq_true_iff]
          have h9p : 9 ∈ P₀ ↔ b9 = true := by rw [← hb9, decide_eq_true_iff]
          have h7X_val : 7 ∈ X₀ ↔ (b7 = true ∧ b9 ≠ true) := by
            constructor
            · intro h; exact ⟨h7p.mp (hsub h), fun h9t => (h7_no49 h).2 (h9p.mpr h9t)⟩
            · rintro ⟨h7t, h9f⟩; exact (h7_X_or_9 (h7p.mpr h7t)).resolve_right (fun h9 => h9f (h9p.mp h9))
          have hPeq : P₀ = Finset.univ.filter (fun v : Fin 11 =>
              v = 3 ∨ (v = 4 ∧ b4 = true) ∨ v = 6 ∨ (v = 7 ∧ b7 = true) ∨ (v = 8 ∧ b8 = true) ∨ (v = 9 ∧ b9 = true)) := by
            ext v; simp [hmemP v, h4p, h7p, h8p, h9p]
          have hXeq : X₀ = Finset.univ.filter (fun v : Fin 11 =>
              (v = 7 ∧ (b7 = true ∧ b9 ≠ true)) ∨ (v = 8 ∧ b8 = true) ∨ (v = 9 ∧ b9 = true)) := by
            ext v; simp [hmemX v, h7X_val, h8p, h9p]
          have h6_78' : b7 = true ∨ b8 = true := h6_78.imp h7p.mp h8p.mp
          have h9_47' : b9 = true → b4 = true ∧ b7 = true := fun h =>
            ⟨h4p.mp (h9_47 (h9p.mpr h)).1, h7p.mp (h9_47 (h9p.mpr h)).2.1⟩
          have h74' : b7 = true → b9 ≠ true → b4 ≠ true := fun h7t h9f h4t =>
            (h7_no49 (h7X_val.mpr ⟨h7t, h9f⟩)).1 (h4p.mpr h4t)
          rw [hXeq, hPeq] at hnotS
          cases b4 <;> cases b7 <;> cases b8 <;> cases b9
          all_goals try exact absurd (h9_47' rfl).1 (by decide)
          all_goals try exact absurd (h9_47' rfl).2 (by decide)
          all_goals try exact absurd rfl (h74' rfl (by decide))
          all_goals try exact h6_78'.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
          all_goals exact hnotS (by decide)
        -- Now `0 ∉ P₀`, `5 ∉ P₀`, `3, 6, 10 ∈ P₀`, `¬(4 ∈ P₀ ∧ 7 ∈ P₀)`! `W = {3, 8, 9}`!
        have h10pr := h10_props h10P
        have hnot47 : ¬ (4 ∈ P₀ ∧ 7 ∈ P₀) := fun ⟨h4, h7⟩ => h4710 ⟨h4, h7, h10P⟩
        refine hmk3 3 8 9 (by decide) (by decide) (by decide) h3P h10pr.1 h10pr.2.1 fun p hp hps hpo => ?_
        have h0n : 0 ∉ p.2 := fun h => h0P (hps h)
        have h5n' : 5 ∉ p.2 := fun h => h5n (hps h)
        have hn47 : ¬ (4 ∈ p.2 ∧ 7 ∈ p.2) := fun ⟨h4, h7⟩ => hnot47 ⟨hps h4, hps h7⟩
        have hl68 : 6 ∈ p.2 → 6 ∉ p.1 → 8 ∈ p.2 := fun h6 h6n => lock_child hps hpo h6 h6n h10pr.1 (by decide)
        have hchk : ∀ q ∈ S37, 0 ∉ q.2 → 5 ∉ q.2 → ¬ (4 ∈ q.2 ∧ 7 ∈ q.2) →
            (6 ∈ q.2 → 6 ∉ q.1 → 8 ∈ q.2) → Even (q.2 ∩ {3, 8, 9}).card := by
          intro q hq; simp only [S37, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact hchk p hp h0n h5n' hn47 hl68

end CanonicalReductionAndGF2Master

/-! ### Part 4: Preservation of `Inv12` Under ALL Remaining Constructors (`hg`, `r3`, `tnGenMCT`, `tnCyclicTNGenInv`, `tnMultiSplitLFS`, `tnDynBlockOpSwap`, `tnTwoSidedOpSwap`, `tnTwoSidedForkOpSwap`) -/

section HigherRulesPreservation

private lemma odd_inter3_iff_xor {A : Finset (Fin 11)} {a b c : Fin 11}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ Even (A ∩ {a, b, c}).card ↔
    xor ((toMask A).testBit a.val) (xor ((toMask A).testBit b.val) ((toMask A).testBit c.val)) = true := by
  have hcard : (A ∩ {a, b, c}).card =
      (if a ∈ A then 1 else 0) + (if b ∈ A then 1 else 0) + (if c ∈ A then 1 else 0) := by
    have h1 : A ∩ {a, b, c} = (A ∩ {a}) ∪ ((A ∩ {b}) ∪ (A ∩ {c})) := by
      ext v; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hd1 : Disjoint (A ∩ {b}) (A ∩ {c}) := Finset.disjoint_left.mpr fun v h1 h2 =>
      hbc ((Finset.mem_singleton.mp (Finset.mem_inter.mp h1).2).symm.trans (Finset.mem_singleton.mp (Finset.mem_inter.mp h2).2))
    have hd2 : Disjoint (A ∩ {a}) ((A ∩ {b}) ∪ (A ∩ {c})) := Finset.disjoint_left.mpr fun v h1 h2 => by
      have hva := Finset.mem_singleton.mp (Finset.mem_inter.mp h1).2
      rcases Finset.mem_union.mp h2 with hb | hc
      · exact hab (hva.symm.trans (Finset.mem_singleton.mp (Finset.mem_inter.mp hb).2))
      · exact hac (hva.symm.trans (Finset.mem_singleton.mp (Finset.mem_inter.mp hc).2))
    have hs : ∀ x : Fin 11, (A ∩ {x}).card = if x ∈ A then 1 else 0 := fun x => by
      by_cases hx : x ∈ A
      · rw [show A ∩ {x} = {x} by ext u; simp only [Finset.mem_inter, Finset.mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ hx, h⟩⟩, Finset.card_singleton]; simp [hx]
      · rw [inter_singleton_eq_empty_of_notMem hx, Finset.card_empty]; simp [hx]
    rw [h1, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hs a, hs b, hs c, add_assoc]
  rw [hcard, testBit_toMask, testBit_toMask, testBit_toMask]
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> by_cases hc : c ∈ A <;> simp [ha, hb, hc] <;> decide

/-- Vertex membership facts for every `(X₀, P₀) ∈ Sur6`. -/
private structure Sur6Mem (X₀ P₀ : Finset (Fin 11)) : Prop where
  p0 : 0 ∈ P₀
  p1 : 1 ∈ P₀
  p3 : 3 ∈ P₀
  p4 : 4 ∈ P₀
  p5 : 5 ∈ P₀
  p6 : 6 ∈ P₀
  p8 : 8 ∈ P₀
  p9 : 9 ∈ P₀
  p10 : 10 ∈ P₀
  nx0 : 0 ∉ X₀
  nx1 : 1 ∉ X₀
  nx3 : 3 ∉ X₀
  nx4 : 4 ∉ X₀
  nx5 : 5 ∉ X₀
  nx6 : 6 ∉ X₀
  nx7 : 7 ∉ X₀
  nx8 : 8 ∉ X₀
  nx9 : 9 ∉ X₀
  x10 : 10 ∈ X₀

private lemma sur6_mem_props {X₀ P₀ : Finset (Fin 11)} (h : (X₀, P₀) ∈ Sur6) : Sur6Mem X₀ P₀ := by
  simp only [Sur6, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Fast bitmask-verified structural properties of every valid `S37` block inside `(X₀, P₀) ∈ Sur6`. -/
private lemma sur6_block_props {X₀ P₀ : Finset (Fin 11)} (h : (X₀, P₀) ∈ Sur6)
    {p : Finset (Fin 11) × Finset (Fin 11)} (hp : p ∈ S37)
    (hsub : p.2 ⊆ P₀) (hopen : openIdx11 X₀ P₀ p.2 = p.1) :
    (1 ∈ p.2 → 3 ∈ p.2 ∧ 4 ∈ p.2 ∧ 6 ∉ p.2) ∧
    (6 ∈ p.2 → 1 ∉ p.2 ∧ (3 ∈ p.2 ∨ 4 ∈ p.2)) ∧
    ((3 ∈ p.2 ∨ 4 ∈ p.2) → 1 ∈ p.2 ∨ 6 ∈ p.2) ∧
    (0 ∈ p.2 → 4 ∈ p.2 ∧ 5 ∉ p.2 ∧ 6 ∉ p.2 ∧ 3 ∈ p.2) ∧
    (5 ∈ p.2 → 4 ∈ p.2 ∧ 0 ∉ p.2 ∧ 3 ∉ p.2 ∧ 6 ∈ p.2) ∧
    (¬ Even (p.2 ∩ {0, 4, 5}).card → 0 ∉ p.2 ∧ 1 ∉ p.2 ∧ 3 ∈ p.2 ∧ 4 ∈ p.2 ∧ 5 ∉ p.2 ∧ 6 ∈ p.2 ∧ 8 ∈ p.2 ∧ 10 ∉ p.2) ∧
    (¬ Even (p.2 ∩ {3, 4, 5}).card → 0 ∉ p.2 ∧ 3 ∈ p.2 ∧ 4 ∉ p.2 ∧ 5 ∉ p.2 ∧ 6 ∈ p.2) := by
  have hspM : (toMask X₀, toMask P₀) ∈ Sur6Mask := (mem_Sur6_iff_mask X₀ P₀).mp h
  have hpM : (toMask p.1, toMask p.2) ∈ S37Mask := (mem_S37_iff_mask p.1 p.2).mp hp
  have hsubM : (toMask p.2 &&& toMask P₀) = toMask p.2 := by
    rw [← toMask_inter, Finset.inter_eq_left.mpr hsub]
  have hopenM : openMask (toMask X₀) (toMask P₀) (toMask p.2) = toMask p.1 := by
    rw [← toMask_openIdx11, hopen]
  have hcheck : Sur6Mask.all (fun sp => S37Mask.all (fun q =>
      if ((q.2 &&& sp.2) == q.2) && (openMask sp.1 sp.2 q.2 == q.1) then
        (!q.2.testBit 1 || (q.2.testBit 3 && q.2.testBit 4 && !q.2.testBit 6)) &&
        (!q.2.testBit 6 || (!q.2.testBit 1 && (q.2.testBit 3 || q.2.testBit 4))) &&
        (!(q.2.testBit 3 || q.2.testBit 4) || (q.2.testBit 1 || q.2.testBit 6)) &&
        (!q.2.testBit 0 || (q.2.testBit 4 && !q.2.testBit 5 && !q.2.testBit 6 && q.2.testBit 3)) &&
        (!q.2.testBit 5 || (q.2.testBit 4 && !q.2.testBit 0 && !q.2.testBit 3 && q.2.testBit 6)) &&
        (!(xor (q.2.testBit 0) (xor (q.2.testBit 4) (q.2.testBit 5))) ||
          (!q.2.testBit 0 && !q.2.testBit 1 && q.2.testBit 3 && q.2.testBit 4 && !q.2.testBit 5 && q.2.testBit 6 && q.2.testBit 8 && !q.2.testBit 10)) &&
        (!(xor (q.2.testBit 3) (xor (q.2.testBit 4) (q.2.testBit 5))) ||
          (!q.2.testBit 0 && q.2.testBit 3 && !q.2.testBit 4 && !q.2.testBit 5 && q.2.testBit 6))
      else true)) = true := by decide
  rw [List.all_eq_true] at hcheck
  have h1 := hcheck (toMask X₀, toMask P₀) hspM
  rw [List.all_eq_true] at h1
  have h2 := h1 (toMask p.1, toMask p.2) hpM
  simp only [hsubM, hopenM, beq_self_eq_true, Bool.and_self, ↓reduceIte, Bool.and_eq_true] at h2
  have hb : ∀ v : Fin 11, (toMask p.2).testBit v.val = true ↔ v ∈ p.2 := fun v => by
    rw [testBit_toMask, decide_eq_true_iff]
  have hbf : ∀ v : Fin 11, (toMask p.2).testBit v.val = false ↔ v ∉ p.2 := fun v => by
    rw [testBit_toMask, decide_eq_false_iff_not]
  rw [odd_inter3_iff_xor (by decide) (by decide) (by decide),
      odd_inter3_iff_xor (by decide) (by decide) (by decide)]
  rcases h2 with ⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at c1 c2 c3 c4 c5 c6 c7
  refine ⟨fun h1 => ?_, fun h6 => ?_, fun h34 => ?_, fun h0 => ?_, fun h5 => ?_, fun h045 => ?_, fun h345 => ?_⟩
  · have := c1.resolve_left (by rw [show (toMask p.2).testBit 1 = true from (hb 1).mpr h1]; decide)
    exact ⟨(hb 3).mp this.1.1, (hb 4).mp this.1.2, (hbf 6).mp this.2⟩
  · have := c2.resolve_left (by rw [show (toMask p.2).testBit 6 = true from (hb 6).mpr h6]; decide)
    exact ⟨(hbf 1).mp this.1, this.2.imp (hb 3).mp (hb 4).mp⟩
  · have ht : ((toMask p.2).testBit 3 || (toMask p.2).testBit 4) = true :=
      Bool.or_eq_true _ _ |>.mpr (h34.imp (fun a => show (toMask p.2).testBit 3 = true from (hb 3).mpr a)
        (fun a => show (toMask p.2).testBit 4 = true from (hb 4).mpr a))
    exact (c3.resolve_left (by rw [ht]; decide)).imp (hb 1).mp (hb 6).mp
  · have := c4.resolve_left (by rw [show (toMask p.2).testBit 0 = true from (hb 0).mpr h0]; decide)
    exact ⟨(hb 4).mp this.1.1.1, (hbf 5).mp this.1.1.2, (hbf 6).mp this.1.2, (hb 3).mp this.2⟩
  · have := c5.resolve_left (by rw [show (toMask p.2).testBit 5 = true from (hb 5).mpr h5]; decide)
    exact ⟨(hb 4).mp this.1.1.1, (hbf 0).mp this.1.1.2, (hbf 3).mp this.1.2, (hb 6).mp this.2⟩
  · have h045' : xor ((toMask p.2).testBit 0) (xor ((toMask p.2).testBit 4) ((toMask p.2).testBit 5)) = true := h045
    have := c6.resolve_left (by rw [h045']; decide)
    exact ⟨(hbf 0).mp this.1.1.1.1.1.1.1, (hbf 1).mp this.1.1.1.1.1.1.2, (hb 3).mp this.1.1.1.1.1.2,
      (hb 4).mp this.1.1.1.1.2, (hbf 5).mp this.1.1.1.2, (hb 6).mp this.1.1.2, (hb 8).mp this.1.2, (hbf 10).mp this.2⟩
  · have h345' : xor ((toMask p.2).testBit 3) (xor ((toMask p.2).testBit 4) ((toMask p.2).testBit 5)) = true := h345
    have := c7.resolve_left (by rw [h345']; decide)
    exact ⟨(hbf 0).mp this.1.1.1.1, (hb 3).mp this.1.1.1.2, (hbf 4).mp this.1.1.2, (hbf 5).mp this.1.2, (hb 6).mp this.2⟩

/-- Helpers: if `W ⊆ P₀` and `P₀ ⊆ P_T`, then `B ∩ W = (B ∩ P₀) ∩ W` and `P_T ∩ W = P₀ ∩ W`. -/
private lemma inter_W_restrict_B {P₀ B W : Finset (Fin 11)} (hWP0 : W ⊆ P₀) :
    B ∩ W = (B ∩ P₀) ∩ W := by
  ext v; simp only [Finset.mem_inter]; exact ⟨fun ⟨hb, hw⟩ => ⟨⟨hb, hWP0 hw⟩, hw⟩, fun ⟨⟨hb, _⟩, hw⟩ => ⟨hb, hw⟩⟩

private lemma inter_W_restrict_P {P_T P₀ W : Finset (Fin 11)} (hP0 : P₀ ⊆ P_T) (hWP0 : W ⊆ P₀) :
    P_T ∩ W = P₀ ∩ W := by
  ext v; simp only [Finset.mem_inter]; exact ⟨fun ⟨_, hw⟩ => ⟨hWP0 hw, hw⟩, fun ⟨hp0, hw⟩ => ⟨hP0 hp0, hw⟩⟩

/-! #### 4A. Preservation under `hg` (`FlipStep`) & `r3` -/

private lemma inv12_hg {U : Type} [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph (Fin 11) U} (hdir : G.dir = l12Dir)
    {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Finset (Fin 11)}
    {X : Finset (Fin 11)} {𝒥 : Finset (Finset ι)}
    (hP : BlockPartition G S)
    (hJ_inv : ∀ J ∈ 𝒥, Inv12 (openIdx G X (Finset.univ.biUnion S) (J.biUnion S)) (J.biUnion S))
    (hr : Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true)) :
    Inv12 X (Finset.univ.biUnion S) := by
  by_contra hnotInv
  set P := Finset.univ.biUnion S
  set X₀ := X ∩ P
  set P₀ := l12AncIn P X₀
  have hX0_sub : X₀ ⊆ P := Finset.inter_subset_right
  have hX0_sub_P0 : X₀ ⊆ P₀ := subset_l12AncIn hX0_sub
  have hcanP0 : l12AncIn P₀ X₀ = P₀ := l12AncIn_ancIn_sub (Finset.Subset.refl X₀)
  have hnotS37 : (X₀, P₀) ∉ S37 := hnotInv
  have hJ_S37 : ∀ J ∈ 𝒥,
      (openIdx11 X₀ P₀ (J.biUnion S ∩ P₀), J.biUnion S ∩ P₀) ∈ S37 := by
    intro J hJm
    have hsub : J.biUnion S ⊆ P := fun v hv => by
      rcases Finset.mem_biUnion.mp hv with ⟨i, _, hi⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩
    have hopen_eq : openIdx G X P (J.biUnion S) = openIdx11 X₀ P (J.biUnion S) := by
      rw [openIdx_eq_openIdx11 hdir]
      ext v; simp only [openIdx11, X₀, Finset.mem_filter, Finset.mem_inter]
      exact ⟨fun ⟨hvJ, h⟩ => ⟨hvJ, h.imp (fun hx => ⟨hx, hsub hvJ⟩) id⟩,
             fun ⟨hvJ, h⟩ => ⟨hvJ, h.imp (fun hx => hx.1) id⟩⟩
    have hinvJ := hJ_inv J hJm
    rw [hopen_eq] at hinvJ
    exact inv12_canon_sub_S37 hX0_sub hsub (Finset.filter_subset _ _) (Finset.Subset.refl _) hinvJ
  by_cases h6 : (X₀, P₀) ∈ Sur6
  · -- Killed on ALL 6 survivors by `not_flipPath_of_barrier_inv (blk 1) (blk 6) {blk 3, blk 4}`!
    have hm := sur6_mem_props h6
    have hblk : ∀ v ∈ P₀, ∃ i : ι, v ∈ S i := fun v hv => by
      rcases Finset.mem_biUnion.mp (l12AncIn_subset _ _ hv) with ⟨i, _, hvi⟩; exact ⟨i, hvi⟩
    have hblk_uniq : ∀ {v : Fin 11} {i j : ι}, v ∈ S i → v ∈ S j → i = j := fun {v i j} hi hj => by
      by_contra hne; exact Finset.disjoint_left.mp (hP.1 i j hne) hi hj
    obtain ⟨i1, h1i⟩ := hblk 1 hm.p1
    obtain ⟨i3, h3i⟩ := hblk 3 hm.p3
    obtain ⟨i4, h4i⟩ := hblk 4 hm.p4
    obtain ⟨i6, h6i⟩ := hblk 6 hm.p6
    have hmem_iff : ∀ {v : Fin 11} {iv : ι} (hv : v ∈ S iv) (hvP0 : v ∈ P₀) (J : Finset ι),
        iv ∈ J ↔ v ∈ J.biUnion S ∩ P₀ := fun hv hvP0 J =>
      ⟨fun hJ => Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨_, hJ, hv⟩, hvP0⟩,
       fun h => by
         rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp h).1 with ⟨j, hjJ, hvj⟩
         exact (hblk_uniq hv hvj) ▸ hjJ⟩
    refine not_flipPath_of_barrier_inv i1 i6 {i3, i4} ⟨i3, by simp⟩
      (fun J hJ hi1 => ?_) (fun J hJ hi6 => ?_) (fun b hb J hJ hbJ => ?_) hr
    · have h1m := (hmem_iff h1i hm.p1 J).mp hi1
      have hp := (sur6_block_props h6 (hJ_S37 J hJ) Finset.inter_subset_right rfl).1 h1m
      refine ⟨fun b hb => ?_, fun hi6 => hp.2.2 ((hmem_iff h6i hm.p6 J).mp hi6)⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact (hmem_iff h3i hm.p3 J).mpr hp.1
      · exact (hmem_iff h4i hm.p4 J).mpr hp.2.1
    · have h6m := (hmem_iff h6i hm.p6 J).mp hi6
      have hp := (sur6_block_props h6 (hJ_S37 J hJ) Finset.inter_subset_right rfl).2.1 h6m
      refine ⟨fun hi1 => hp.1 ((hmem_iff h1i hm.p1 J).mp hi1), ?_⟩
      rcases hp.2 with h3m | h4m
      · exact ⟨i3, by simp, (hmem_iff h3i hm.p3 J).mpr h3m⟩
      · exact ⟨i4, by simp, (hmem_iff h4i hm.p4 J).mpr h4m⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      have h34 : 3 ∈ J.biUnion S ∩ P₀ ∨ 4 ∈ J.biUnion S ∩ P₀ := by
        rcases hb with rfl | rfl
        · exact Or.inl ((hmem_iff h3i hm.p3 J).mp hbJ)
        · exact Or.inr ((hmem_iff h4i hm.p4 J).mp hbJ)
      have hp := (sur6_block_props h6 (hJ_S37 J hJ) Finset.inter_subset_right rfl).2.2.1 h34
      exact hp.imp (hmem_iff h1i hm.p1 J).mpr (hmem_iff h6i hm.p6 J).mpr
  · -- Killed in 3 lines by the 8-Branch `GF(2)` Parity Master Theorem!
    obtain ⟨W, hWP0, hWodd, hWeven⟩ :=
      not_S37_and_not_Sur6_exists_parity_witness X₀ P₀ hX0_sub_P0 hcanP0 hnotS37 h6
    refine not_flipPath_of_vertex_parity hP.1 W (fun J hJm => ?_) ?_ hr
    · rw [inter_W_restrict_B hWP0]
      exact hWeven _ (hJ_S37 J hJm) Finset.inter_subset_right rfl
    · rw [inter_W_restrict_P (l12AncIn_subset P X₀) hWP0]
      exact hWodd

/-- `r3` is an immediate 15-line corollary of `inv12_hg`! -/
private lemma inv12_r3 {U : Type} [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph (Fin 11) U} (hdir : G.dir = l12Dir)
    {A Mid L X : Finset (Fin 11)}
    (hAM : Disjoint A Mid) (hAL : Disjoint A L) (hML : Disjoint Mid L)
    (lAM : NoCrossLatent G A Mid) (lAL : NoCrossLatent G A L) (lML : NoCrossLatent G Mid L)
    (h1 : Inv12 (openIdx G X (A ∪ Mid ∪ L) (A ∪ Mid)) (A ∪ Mid))
    (h2 : Inv12 (openIdx G X (A ∪ Mid ∪ L) (Mid ∪ L)) (Mid ∪ L))
    (h3 : Inv12 (openIdx G X (A ∪ Mid ∪ L) Mid) Mid) :
    Inv12 X (A ∪ Mid ∪ L) := by
  let S : Fin 3 → Finset (Fin 11) := fun i => match i with | 0 => A | 1 => Mid | 2 => L
  have hU : Finset.univ.biUnion S = A ∪ Mid ∪ L := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨i, hi⟩; fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
    · rintro ((h | h) | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
  have hP : BlockPartition G S :=
    ⟨fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [S, Disjoint.symm],
     fun i j hij u ⟨ha, hb⟩ => by
       fin_cases i <;> fin_cases j
       · exact hij rfl
       · exact lAM u ⟨ha, hb⟩
       · exact lAL u ⟨ha, hb⟩
       · exact lAM u ⟨hb, ha⟩
       · exact hij rfl
       · exact lML u ⟨ha, hb⟩
       · exact lAL u ⟨hb, ha⟩
       · exact lML u ⟨hb, ha⟩
       · exact hij rfl⟩
  let 𝒥 : Finset (Finset (Fin 3)) := {{0, 1}, {1}, {1, 2}}
  have hJ : ∀ J ∈ 𝒥, Inv12 (openIdx G X (Finset.univ.biUnion S) (J.biUnion S)) (J.biUnion S) := by
    intro J hJm; rw [hU]; simp only [𝒥, Finset.mem_insert, Finset.mem_singleton] at hJm
    rcases hJm with rfl | rfl | rfl
    · have : ({0, 1} : Finset (Fin 3)).biUnion S = A ∪ Mid := by ext v; simp [S]
      rwa [this]
    · have : ({1} : Finset (Fin 3)).biUnion S = Mid := by ext v; simp [S]
      rwa [this]
    · have : ({1, 2} : Finset (Fin 3)).biUnion S = Mid ∪ L := by ext v; simp [S]
      rwa [this]
  have hpath : Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true) := by
    let st1 : Fin 3 → Bool := fun i => match i with | 0 => true | 1 => true | 2 => false
    let st2 : Fin 3 → Bool := fun i => match i with | 0 => true | 1 => false | 2 => false
    have s1 : FlipStep (· ∈ 𝒥) (fun _ => false) st1 :=
      ⟨{0, 1}, false, by decide, fun _ _ => rfl, by funext i; fin_cases i <;> decide⟩
    have s2 : FlipStep (· ∈ 𝒥) st1 st2 :=
      ⟨{1}, true, by decide, fun i hi => by fin_cases i <;> simp_all [st1], by funext i; fin_cases i <;> decide⟩
    have s3 : FlipStep (· ∈ 𝒥) st2 (fun _ => true) :=
      ⟨{1, 2}, false, by decide, fun i hi => by fin_cases i <;> simp_all [st2], by funext i; fin_cases i <;> decide⟩
    exact .head s1 (.head s2 (.single s3))
  rw [← hU]; exact inv12_hg hdir hP hJ hpath

/-! #### 4B. Preservation under `tnGenMCT` (Canonical Reduction to `S37 × S37`) -/

private def interTo11 (A B : Finset (Fin 11)) : Finset (Fin 11) :=
  A.filter (fun u => ∃ w ∈ B, l12Dir u w)

private lemma interToU_eq_interTo11 {U : Type} [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph (Fin 11) U} (hdir : G.dir = l12Dir) (A B : Finset (Fin 11)) :
    interToU G A B = interTo11 A B := by
  ext v; simp [interToU, interTo11, hdir]

private lemma toMask_interTo11 (A B : Finset (Fin 11)) :
    toMask (interTo11 A B) = toMask A &&& paMask (toMask B) := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 11
  · let v : Fin 11 := ⟨k, hk⟩
    change (toMask (interTo11 A B)).testBit v.val = (toMask A &&& paMask (toMask B)).testBit v.val
    simp only [Nat.testBit_and, testBit_toMask, testBit_paMask, interTo11, Finset.mem_filter]
    by_cases hA : v ∈ A <;> by_cases hE : ∃ w ∈ B, l12Dir v w <;> simp [hA, hE]
  · have hge : 11 ≤ k := by omega
    rw [testBit_toMask_ge11 _ hge]
    simp [Nat.testBit_and, testBit_toMask_ge11 _ hge]

private def checkMCTPair (xm pm : ℕ) : Bool :=
  (submasks (pm &&& (2047 ^^^ xm))).all fun mm =>
    if mm == 0 then true
    else
      let rem := pm &&& (2047 ^^^ mm)
      let paM := paMask mm
      (submasks rem).all fun lm =>
        let rm := rem &&& (2047 ^^^ lm)
        if ((lm &&& paMask rm) == 0) && ((rm &&& paMask lm) == 0) &&
           ((mm &&& paMask lm) == 0) && ((rm &&& paM) == 0) &&
           (((lm &&& paM) &&& (lm &&& xm)) == 0) then
          let x1 := (lm &&& xm) ||| (mm &&& paMask rm)
          let x2 := rm &&& xm
          if decide ((x1, ancMask (lm ||| mm) x1) ∈ S37Mask) &&
             decide ((x2, ancMask (mm ||| rm) x2) ∈ S37Mask) then
            (mm == 9 && (rm &&& 112) == 112) || (mm == 112 && rm == 1792) || (mm == 121 && rm == 1792)
          else true
        else true

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
private lemma checkMCTPair_S37Mask : ∀ p ∈ S37Mask, checkMCTPair p.1 p.2 = true := by
  intro p hp
  simp only [S37Mask, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxHeartbeats 1200000 in
private lemma inv12_tnGenMCT {U : Type} [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph (Fin 11) U} (hdir : G.dir = l12Dir)
    {X_T P_T L M R S : Finset (Fin 11)}
    (hXT : X_T ⊆ P_T) (hLP : L ⊆ P_T) (hMP : M ⊆ P_T) (hRP : R ⊆ P_T)
    (hLM : Disjoint L M) (hLR : Disjoint L R) (hMR : Disjoint M R)
    (hS : S ⊆ P_T \ (L ∪ M ∪ R)) (hMX : Disjoint M X_T)
    (h_no_LR : ∀ u ∈ L, ∀ w ∈ R, ¬ G.dir u w) (h_no_RL : ∀ u ∈ R, ∀ w ∈ L, ¬ G.dir u w)
    (h_no_ML : ∀ u ∈ M, ∀ w ∈ L, ¬ G.dir u w) (h_no_RM : ∀ u ∈ R, ∀ w ∈ M, ¬ G.dir u w)
    (h_no_MO : ∀ u ∈ M, ∀ w ∈ P_T \ (L ∪ M ∪ R), ¬ G.dir u w)
    (h_no_OM : ∀ p ∈ (P_T \ (L ∪ M ∪ R)) \ S, ∀ u ∈ M, ¬ G.dir p u)
    (hdisj_L : Disjoint (interToU G L M) (interToU G L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)))
    (h1 : Inv12 ((interToU G L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪ interToU G M R) (L ∪ M))
    (h2 : Inv12 (interToU G R (P_T \ (L ∪ M ∪ R)) ∪ (R ∩ X_T)) (M ∪ R))
    (h3 : Inv12 ((interToU G L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪
                  (interToU G R (P_T \ (L ∪ M ∪ R)) ∪ (R ∩ X_T))) (L ∪ M ∪ R))
    (h4 : Inv12 (X_T ∪ interToU G L M ∪ S) (P_T \ M)) :
    Inv12 X_T P_T := by
  set P₀ := l12AncIn P_T X_T
  set L' := L ∩ P₀
  set M' := M ∩ P₀
  set R' := R ∩ P₀
  have hcanP0 : l12AncIn P₀ X_T = P₀ := l12AncIn_ancIn_sub (Finset.Subset.refl X_T)
  -- If `M' = ∅`, then `P₀ ⊆ P_T \ M`, so `h4` + `inv12_r1` gives `Inv12 X_T P_T` immediately!
  by_cases hM'e : M' = ∅
  · have hP0_sub : P₀ ⊆ P_T \ M := fun v hv =>
      Finset.mem_sdiff.mpr ⟨l12AncIn_subset _ _ hv, fun hvM =>
        Finset.notMem_empty v (hM'e ▸ Finset.mem_inter.mpr ⟨hvM, hv⟩)⟩
    have hXT_sub : X_T ⊆ X_T ∪ interToU G L M ∪ S := fun v hv => Finset.mem_union_left _ (Finset.mem_union_left _ hv)
    have hX4_sub : X_T ∪ interToU G L M ∪ S ⊆ P_T \ M := by
      intro v hv
      simp only [Finset.mem_union] at hv
      rcases hv with (hvX | hvI) | hvS
      · exact Finset.mem_sdiff.mpr ⟨hXT hvX, Finset.disjoint_right.mp hMX hvX⟩
      · rw [interToU_eq_interTo11 hdir] at hvI
        have hvL : v ∈ L := (Finset.mem_filter.mp hvI).1
        exact Finset.mem_sdiff.mpr ⟨hLP hvL, Finset.disjoint_left.mp hLM hvL⟩
      · have hvO := hS hvS
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hvO).1, fun hvM =>
          (Finset.mem_sdiff.mp hvO).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hvM))⟩
    have hr1 := inv12_r1 hX4_sub hXT_sub h4
    unfold Inv12 at hr1 ⊢
    rw [Finset.inter_eq_left.mpr (hXT_sub.trans hX4_sub)] at hr1
    rw [Finset.inter_eq_left.mpr hXT]
    have heq : l12AncIn (P_T \ M) X_T = P₀ := by
      have hP0_eq' : P₀ = G11_L12_3Anchor.ancIn P_T X_T := l12AncIn_eq_G11 P_T X_T
      apply Finset.Subset.antisymm
      · rw [l12AncIn_eq_G11, hP0_eq']
        intro u hu; rcases G11_L12_3Anchor.mem_ancIn_iff.mp hu with ⟨v, hv, huS, hp⟩
        have hlift : ∀ a b, Relation.ReflTransGen (G11_L12_3Anchor.dirIn (P_T \ M)) a b →
            Relation.ReflTransGen (G11_L12_3Anchor.dirIn P_T) a b := by
          intro a b hp'; induction hp' with
          | refl => exact .refl
          | tail _ hbc ih => exact .tail ih ⟨Finset.sdiff_subset hbc.1, Finset.sdiff_subset hbc.2.1, hbc.2.2⟩
        exact G11_L12_3Anchor.mem_ancIn_iff.mpr
          ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, Finset.sdiff_subset (Finset.mem_inter.mp hv).2⟩,
           Finset.sdiff_subset huS, hlift u v hp⟩
      · rw [← hcanP0, l12AncIn_eq_G11, l12AncIn_eq_G11]
        intro u hu; rcases G11_L12_3Anchor.mem_ancIn_iff.mp hu with ⟨v, hv, huP0, hp⟩
        have hlift : ∀ a b, Relation.ReflTransGen (G11_L12_3Anchor.dirIn P₀) a b →
            Relation.ReflTransGen (G11_L12_3Anchor.dirIn (P_T \ M)) a b := by
          intro a b hp'; induction hp' with
          | refl => exact .refl
          | tail _ hbc ih => exact .tail ih ⟨hP0_sub hbc.1, hP0_sub hbc.2.1, hbc.2.2⟩
        exact G11_L12_3Anchor.mem_ancIn_iff.mpr
          ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hP0_sub (Finset.mem_inter.mp hv).2⟩,
           hP0_sub huP0, hlift u v hp⟩
    rwa [heq] at hr1
  -- Now `M'` is nonempty! Reduce `h1, h2, h3, h4` canonically to `P₀`:
  have hB3_eq : (L ∪ M ∪ R) ∩ P₀ = L' ∪ M' ∪ R' := by
    ext v; simp [L', M', R']; tauto
  have hB4_eq : (P_T \ M) ∩ P₀ = P₀ \ M' := by
    ext v; simp only [Finset.mem_inter, Finset.mem_sdiff, M']
    exact ⟨fun ⟨⟨_, hnm⟩, hp0⟩ => ⟨hp0, fun ⟨hm, _⟩ => hnm hm⟩,
           fun ⟨hp0, hnm⟩ => ⟨⟨l12AncIn_subset _ _ hp0, fun hm => hnm ⟨hm, hp0⟩⟩, hp0⟩⟩
  have hopen3 : openIdx11 X_T P_T (L ∪ M ∪ R) ⊆
      (interToU G L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪ (interToU G R (P_T \ (L ∪ M ∪ R)) ∪ (R ∩ X_T)) := by
    intro v hv
    simp only [openIdx11, Finset.mem_filter] at hv
    rcases hv with ⟨hvU, hvX | ⟨w, hwO, hvw⟩⟩
    · rcases Finset.mem_union.mp hvU with hvLM | hvR
      · rcases Finset.mem_union.mp hvLM with hvL | hvM
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvL, hvX⟩))
        · exact False.elim (Finset.disjoint_left.mp hMX hvM hvX)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvR, hvX⟩))
    · rcases Finset.mem_union.mp hvU with hvLM | hvR
      · rcases Finset.mem_union.mp hvLM with hvL | hvM
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
          rw [interToU_eq_interTo11 hdir]; exact Finset.mem_filter.mpr ⟨hvL, w, hwO, hvw⟩
        · exact False.elim (h_no_MO v hvM w hwO (hdir ▸ hvw))
      · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
        rw [interToU_eq_interTo11 hdir]; exact Finset.mem_filter.mpr ⟨hvR, w, hwO, hvw⟩
  have hX3_sub : (interToU G L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪
      (interToU G R (P_T \ (L ∪ M ∪ R)) ∪ (R ∩ X_T)) ⊆ L ∪ M ∪ R := by
    intro v hv; simp only [Finset.mem_union, Finset.mem_inter, interToU, Finset.mem_filter] at hv
    rcases hv with (⟨hvL, _⟩ | ⟨hvL, _⟩) | (⟨hvR, _⟩ | ⟨hvR, _⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hvL)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hvL)
    · exact Finset.mem_union_right _ hvR
    · exact Finset.mem_union_right _ hvR
  have h3_S37 : (openIdx11 X_T P₀ (L' ∪ M' ∪ R'), L' ∪ M' ∪ R') ∈ S37 := by
    rw [← hB3_eq]
    exact inv12_canon_sub_S37 hXT (Finset.union_subset (Finset.union_subset hLP hMP) hRP) hX3_sub hopen3 h3
  have hopen4 : openIdx11 X_T P_T (P_T \ M) ⊆ X_T ∪ interToU G L M ∪ S := by
    intro v hv
    simp only [openIdx11, Finset.mem_filter, Finset.mem_sdiff] at hv
    rcases hv with ⟨⟨hvP, hvNotM⟩, hvX | ⟨w, ⟨hwP, hwNot⟩, hvw⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hvX)
    · have hwM : w ∈ M := by by_contra h; exact hwNot ⟨hwP, h⟩
      by_cases hvL : v ∈ L
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        rw [interToU_eq_interTo11 hdir]; exact Finset.mem_filter.mpr ⟨hvL, w, hwM, hvw⟩
      · by_cases hvR : v ∈ R
        · exact False.elim (h_no_RM v hvR w hwM (hdir ▸ hvw))
        · have hvO : v ∈ P_T \ (L ∪ M ∪ R) :=
            Finset.mem_sdiff.mpr ⟨hvP, by simp [hvL, hvNotM, hvR]⟩
          by_cases hvS : v ∈ S
          · exact Finset.mem_union_right _ hvS
          · exact False.elim (h_no_OM v (Finset.mem_sdiff.mpr ⟨hvO, hvS⟩) w hwM (hdir ▸ hvw))
  have hX4_sub : X_T ∪ interToU G L M ∪ S ⊆ P_T \ M := by
    intro v hv; simp only [Finset.mem_union] at hv
    rcases hv with (hvX | hvI) | hvS
    · exact Finset.mem_sdiff.mpr ⟨hXT hvX, Finset.disjoint_right.mp hMX hvX⟩
    · rw [interToU_eq_interTo11 hdir] at hvI
      have hvL : v ∈ L := (Finset.mem_filter.mp hvI).1
      exact Finset.mem_sdiff.mpr ⟨hLP hvL, Finset.disjoint_left.mp hLM hvL⟩
    · have hvO := hS hvS
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hvO).1, fun hvM =>
        (Finset.mem_sdiff.mp hvO).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hvM))⟩
  have h4_S37 : (openIdx11 X_T P₀ (P₀ \ M'), P₀ \ M') ∈ S37 := by
    rw [← hB4_eq]
    exact inv12_canon_sub_S37 hXT Finset.sdiff_subset hX4_sub hopen4 h4
  -- Similarly reduce `h1` (`L' ∪ M'`) and `h2` (`M' ∪ R'`):
  set X3' := openIdx11 X_T P₀ (L' ∪ M' ∪ R')
  have h1_S37 : ((L' ∩ X3') ∪ interTo11 M' R', l12AncIn (L' ∪ M') ((L' ∩ X3') ∪ interTo11 M' R')) ∈ S37 := by
    set X1' := (L' ∩ X3') ∪ interTo11 M' R'
    have hX1'_sub : X1' ⊆ (interToU G L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪ interToU G M R := by
      intro v hv; rcases Finset.mem_union.mp hv with hvL | hvM
      · rcases Finset.mem_inter.mp hvL with ⟨hvL', hvX3⟩
        have hvL1 : v ∈ L := (Finset.mem_inter.mp hvL').1
        simp only [X3', openIdx11, Finset.mem_filter, Finset.mem_sdiff] at hvX3
        rcases hvX3.2 with hvX | ⟨w, ⟨hwP0, hwNot⟩, hvw⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvL1, hvX⟩))
        · have hwNotU : w ∉ L ∪ M ∪ R := fun h => hwNot (hB3_eq ▸ Finset.mem_inter.mpr ⟨h, hwP0⟩)
          refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
          rw [interToU_eq_interTo11 hdir]
          exact Finset.mem_filter.mpr ⟨hvL1, w, Finset.mem_sdiff.mpr ⟨l12AncIn_subset _ _ hwP0, hwNotU⟩, hvw⟩
      · rcases Finset.mem_filter.mp hvM with ⟨hvM', w, hwR', hvw⟩
        refine Finset.mem_union_right _ ?_
        rw [interToU_eq_interTo11 hdir]
        exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hvM').1, w, (Finset.mem_inter.mp hwR').1, hvw⟩
    have hX1_sub : (interToU G L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪ interToU G M R ⊆ L ∪ M := by
      intro v hv; simp only [Finset.mem_union, Finset.mem_inter, interToU, Finset.mem_filter] at hv
      rcases hv with (⟨hvL, _⟩ | ⟨hvL, _⟩) | ⟨hvM, _⟩
      · exact Finset.mem_union_left _ hvL
      · exact Finset.mem_union_left _ hvL
      · exact Finset.mem_union_right _ hvM
    have hr1 := inv12_r1 hX1_sub hX1'_sub h1
    unfold Inv12 at hr1
    have hX1'_LM' : X1' ⊆ L' ∪ M' := by
      intro v hv; rcases Finset.mem_union.mp hv with h | h
      · exact Finset.mem_union_left _ (Finset.mem_inter.mp h).1
      · exact Finset.mem_union_right _ (Finset.mem_filter.mp h).1
    have hLM'_sub : L' ∪ M' ⊆ L ∪ M := Finset.union_subset_union Finset.inter_subset_left Finset.inter_subset_left
    rw [Finset.inter_eq_left.mpr (hX1'_LM'.trans hLM'_sub)] at hr1
    have hanc1 : l12AncIn (L ∪ M) X1' = l12AncIn (L' ∪ M') X1' := by
      rw [l12AncIn_eq_G11, l12AncIn_eq_G11]
      apply Finset.Subset.antisymm
      · intro u hu; rcases G11_L12_3Anchor.mem_ancIn_iff.mp hu with ⟨v, hv, _, hp⟩
        have hlift : ∀ a, Relation.ReflTransGen (G11_L12_3Anchor.dirIn (L ∪ M)) a v →
            a ∈ L' ∪ M' ∧ Relation.ReflTransGen (G11_L12_3Anchor.dirIn (L' ∪ M')) a v := by
          intro a hp'; induction hp' using Relation.ReflTransGen.head_induction_on with
          | refl => exact ⟨hX1'_LM' (Finset.mem_inter.mp hv).1, .refl⟩
          | @head p q hpq _ ih =>
            have hqP0 : q ∈ P₀ := (Finset.mem_union.mp ih.1).elim (fun h => (Finset.mem_inter.mp h).2) (fun h => (Finset.mem_inter.mp h).2)
            have hpP0 : p ∈ P₀ := l12AncIn_closed ((Finset.union_subset hLP hMP) hpq.1) hqP0 hpq.2.2
            have hpLM' : p ∈ L' ∪ M' := Finset.mem_union.mpr ((Finset.mem_union.mp hpq.1).imp
              (fun h => Finset.mem_inter.mpr ⟨h, hpP0⟩) (fun h => Finset.mem_inter.mpr ⟨h, hpP0⟩))
            exact ⟨hpLM', .head ⟨hpLM', ih.1, hpq.2.2⟩ ih.2⟩
        rcases hlift u hp with ⟨hu', hp'⟩
        exact G11_L12_3Anchor.mem_ancIn_iff.mpr
          ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hX1'_LM' (Finset.mem_inter.mp hv).1⟩, hu', hp'⟩
      · intro u hu; rcases G11_L12_3Anchor.mem_ancIn_iff.mp hu with ⟨v, hv, hu', hp⟩
        have hlift : ∀ a b, Relation.ReflTransGen (G11_L12_3Anchor.dirIn (L' ∪ M')) a b →
            Relation.ReflTransGen (G11_L12_3Anchor.dirIn (L ∪ M)) a b := by
          intro a b hp'; induction hp' with
          | refl => exact .refl
          | tail _ hbc ih => exact .tail ih ⟨hLM'_sub hbc.1, hLM'_sub hbc.2.1, hbc.2.2⟩
        exact G11_L12_3Anchor.mem_ancIn_iff.mpr
          ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hLM'_sub (Finset.mem_inter.mp hv).2⟩, hLM'_sub hu', hlift u v hp⟩
    rwa [hanc1] at hr1
  have h2_S37 : (R' ∩ X3', l12AncIn (M' ∪ R') (R' ∩ X3')) ∈ S37 := by
    set X2' := R' ∩ X3'
    have hX2'_sub : X2' ⊆ interToU G R (P_T \ (L ∪ M ∪ R)) ∪ (R ∩ X_T) := by
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hvR', hvX3⟩
      have hvR1 : v ∈ R := (Finset.mem_inter.mp hvR').1
      simp only [X3', openIdx11, Finset.mem_filter, Finset.mem_sdiff] at hvX3
      rcases hvX3.2 with hvX | ⟨w, ⟨hwP0, hwNot⟩, hvw⟩
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvR1, hvX⟩)
      · have hwNotU : w ∉ L ∪ M ∪ R := fun h => hwNot (hB3_eq ▸ Finset.mem_inter.mpr ⟨h, hwP0⟩)
        refine Finset.mem_union_left _ ?_
        rw [interToU_eq_interTo11 hdir]
        exact Finset.mem_filter.mpr ⟨hvR1, w, Finset.mem_sdiff.mpr ⟨l12AncIn_subset _ _ hwP0, hwNotU⟩, hvw⟩
    have hX2_sub : interToU G R (P_T \ (L ∪ M ∪ R)) ∪ (R ∩ X_T) ⊆ M ∪ R := by
      intro v hv; simp only [Finset.mem_union, Finset.mem_inter, interToU, Finset.mem_filter] at hv
      rcases hv with ⟨hvR, _⟩ | ⟨hvR, _⟩ <;> exact Finset.mem_union_right _ hvR
    have hr1 := inv12_r1 hX2_sub hX2'_sub h2
    unfold Inv12 at hr1
    have hX2'_MR' : X2' ⊆ M' ∪ R' := fun v hv => Finset.mem_union_right _ (Finset.mem_inter.mp hv).1
    have hMR'_sub : M' ∪ R' ⊆ M ∪ R := Finset.union_subset_union Finset.inter_subset_left Finset.inter_subset_left
    rw [Finset.inter_eq_left.mpr (hX2'_MR'.trans hMR'_sub)] at hr1
    have hanc2 : l12AncIn (M ∪ R) X2' = l12AncIn (M' ∪ R') X2' := by
      rw [l12AncIn_eq_G11, l12AncIn_eq_G11]
      apply Finset.Subset.antisymm
      · intro u hu; rcases G11_L12_3Anchor.mem_ancIn_iff.mp hu with ⟨v, hv, _, hp⟩
        have hlift : ∀ a, Relation.ReflTransGen (G11_L12_3Anchor.dirIn (M ∪ R)) a v →
            a ∈ M' ∪ R' ∧ Relation.ReflTransGen (G11_L12_3Anchor.dirIn (M' ∪ R')) a v := by
          intro a hp'; induction hp' using Relation.ReflTransGen.head_induction_on with
          | refl => exact ⟨hX2'_MR' (Finset.mem_inter.mp hv).1, .refl⟩
          | @head p q hpq _ ih =>
            have hqP0 : q ∈ P₀ := (Finset.mem_union.mp ih.1).elim (fun h => (Finset.mem_inter.mp h).2) (fun h => (Finset.mem_inter.mp h).2)
            have hpP0 : p ∈ P₀ := l12AncIn_closed ((Finset.union_subset hMP hRP) hpq.1) hqP0 hpq.2.2
            have hpMR' : p ∈ M' ∪ R' := Finset.mem_union.mpr ((Finset.mem_union.mp hpq.1).imp
              (fun h => Finset.mem_inter.mpr ⟨h, hpP0⟩) (fun h => Finset.mem_inter.mpr ⟨h, hpP0⟩))
            exact ⟨hpMR', .head ⟨hpMR', ih.1, hpq.2.2⟩ ih.2⟩
        rcases hlift u hp with ⟨hu', hp'⟩
        exact G11_L12_3Anchor.mem_ancIn_iff.mpr
          ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hX2'_MR' (Finset.mem_inter.mp hv).1⟩, hu', hp'⟩
      · intro u hu; rcases G11_L12_3Anchor.mem_ancIn_iff.mp hu with ⟨v, hv, hu', hp⟩
        have hlift : ∀ a b, Relation.ReflTransGen (G11_L12_3Anchor.dirIn (M' ∪ R')) a b →
            Relation.ReflTransGen (G11_L12_3Anchor.dirIn (M ∪ R)) a b := by
          intro a b hp'; induction hp' with
          | refl => exact .refl
          | tail _ hbc ih => exact .tail ih ⟨hMR'_sub hbc.1, hMR'_sub hbc.2.1, hbc.2.2⟩
        exact G11_L12_3Anchor.mem_ancIn_iff.mpr
          ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hMR'_sub (Finset.mem_inter.mp hv).2⟩, hMR'_sub hu', hlift u v hp⟩
    rwa [hanc2] at hr1
  -- Pin `(L', M', R')` via our fast bitmask `checkMCTPair_S37Mask`!
  have hM'_sub : M' ⊆ (L' ∪ M' ∪ R') \ X3' := fun v hv => by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hv), fun hvX3 => ?_⟩
    simp only [X3', openIdx11, Finset.mem_filter, Finset.mem_sdiff] at hvX3
    rcases hvX3.2 with hvX | ⟨w, ⟨hwP0, hwNot⟩, hvw⟩
    · exact Finset.disjoint_left.mp hMX (Finset.mem_inter.mp hv).1 hvX
    · have hwNotU : w ∉ L ∪ M ∪ R := fun h => hwNot (hB3_eq ▸ Finset.mem_inter.mpr ⟨h, hwP0⟩)
      exact h_no_MO v (Finset.mem_inter.mp hv).1 w (Finset.mem_sdiff.mpr ⟨l12AncIn_subset _ _ hwP0, hwNotU⟩) (hdir ▸ hvw)
  have hL'_sub : L' ⊆ (L' ∪ M' ∪ R') \ M' := fun v hv =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hv),
      fun hvM => Finset.disjoint_left.mp hLM (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hvM).1⟩
  have hR'_eq : R' = ((L' ∪ M' ∪ R') \ M') \ L' := by
    ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · intro hvR
      exact ⟨⟨Or.inr hvR, fun hvM => Finset.disjoint_right.mp hMR (Finset.mem_inter.mp hvR).1 (Finset.mem_inter.mp hvM).1⟩,
             fun hvL => Finset.disjoint_right.mp hLR (Finset.mem_inter.mp hvR).1 (Finset.mem_inter.mp hvL).1⟩
    · rintro ⟨⟨(hvL | hvM) | hvR, hnm⟩, hnl⟩
      · exact False.elim (hnl hvL)
      · exact False.elim (hnm hvM)
      · exact hvR
  have hdisj_L' : Disjoint (interTo11 L' M') (L' ∩ X3') := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    rcases Finset.mem_filter.mp hv1 with ⟨hvL', w, hwM', hvw⟩
    have hvI : v ∈ interToU G L M := by
      rw [interToU_eq_interTo11 hdir]; exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hvL').1, w, (Finset.mem_inter.mp hwM').1, hvw⟩
    have hvL1 : v ∈ L := (Finset.mem_inter.mp hvL').1
    have hvX3 := (Finset.mem_inter.mp hv2).2
    simp only [X3', openIdx11, Finset.mem_filter, Finset.mem_sdiff] at hvX3
    rcases hvX3.2 with hvX | ⟨z, ⟨hzP0, hzNot⟩, hvz⟩
    · exact Finset.disjoint_left.mp hdisj_L hvI (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvL1, hvX⟩))
    · have hzNotU : z ∉ L ∪ M ∪ R := fun h => hzNot (hB3_eq ▸ Finset.mem_inter.mpr ⟨h, hzP0⟩)
      refine Finset.disjoint_left.mp hdisj_L hvI (Finset.mem_union_left _ ?_)
      rw [interToU_eq_interTo11 hdir]
      exact Finset.mem_filter.mpr ⟨hvL1, z, Finset.mem_sdiff.mpr ⟨l12AncIn_subset _ _ hzP0, hzNotU⟩, hvz⟩
  have hM'_cases : (M' = {0, 3} ∧ (4 ∈ R' ∧ 5 ∈ R' ∧ 6 ∈ R')) ∨
      (M' = {4, 5, 6} ∧ R' = {8, 9, 10}) ∨
      (M' = {0, 3, 4, 5, 6} ∧ R' = {8, 9, 10}) := by
    have hchk := checkMCTPair_S37Mask (toMask X3', toMask (L' ∪ M' ∪ R')) ((mem_S37_iff_mask _ _).mp h3_S37)
    dsimp only [checkMCTPair] at hchk
    rw [List.all_eq_true] at hchk
    have hm_sub : toMask M' ∈ submasks (toMask (L' ∪ M' ∪ R') &&& (2047 ^^^ toMask X3')) := by
      rw [← toMask_sdiff]; exact mem_submasks_of_subset hM'_sub
    have hchk1 := hchk (toMask M') hm_sub
    have hm_ne : toMask M' ≠ 0 := fun h0 => hM'e (toMask_injective (h0.trans toMask_empty.symm))
    have hm_beq : (toMask M' == 0) = false := beq_eq_false_iff_ne.mpr hm_ne
    simp only [hm_beq, Bool.false_eq_true, ↓reduceIte] at hchk1
    rw [List.all_eq_true] at hchk1
    have hl_sub : toMask L' ∈ submasks (toMask (L' ∪ M' ∪ R') &&& (2047 ^^^ toMask M')) := by
      rw [← toMask_sdiff]; exact mem_submasks_of_subset hL'_sub
    have hchk2 := hchk1 (toMask L') hl_sub
    have hr_mask : (toMask (L' ∪ M' ∪ R') &&& (2047 ^^^ toMask M')) &&& (2047 ^^^ toMask L') = toMask R' := by
      rw [← toMask_sdiff, ← toMask_sdiff, ← hR'_eq]
    have he1 : (toMask L' &&& paMask (toMask R')) = 0 :=
      mask_no_edge_eq_zero fun u hu w hw h => h_no_LR u (Finset.mem_inter.mp hu).1 w (Finset.mem_inter.mp hw).1 (hdir ▸ h)
    have he2 : (toMask R' &&& paMask (toMask L')) = 0 :=
      mask_no_edge_eq_zero fun u hu w hw h => h_no_RL u (Finset.mem_inter.mp hu).1 w (Finset.mem_inter.mp hw).1 (hdir ▸ h)
    have he3 : (toMask M' &&& paMask (toMask L')) = 0 :=
      mask_no_edge_eq_zero fun u hu w hw h => h_no_ML u (Finset.mem_inter.mp hu).1 w (Finset.mem_inter.mp hw).1 (hdir ▸ h)
    have he4 : (toMask R' &&& paMask (toMask M')) = 0 :=
      mask_no_edge_eq_zero fun u hu w hw h => h_no_RM u (Finset.mem_inter.mp hu).1 w (Finset.mem_inter.mp hw).1 (hdir ▸ h)
    have he5 : ((toMask L' &&& paMask (toMask M')) &&& (toMask L' &&& toMask X3')) = 0 := by
      rw [← toMask_interTo11, ← toMask_inter]; exact mask_disjoint_eq_zero hdisj_L'
    have h1M : (((toMask L' &&& toMask X3') ||| (toMask M' &&& paMask (toMask R'))),
        ancMask (toMask L' ||| toMask M') ((toMask L' &&& toMask X3') ||| (toMask M' &&& paMask (toMask R')))) ∈ S37Mask := by
      rw [← toMask_inter, ← toMask_interTo11, ← toMask_union, ← toMask_union, ← toMask_l12AncIn]
      exact (mem_S37_iff_mask _ _).mp h1_S37
    have h2M : ((toMask R' &&& toMask X3'), ancMask (toMask M' ||| toMask R') (toMask R' &&& toMask X3')) ∈ S37Mask := by
      rw [← toMask_inter, ← toMask_union, ← toMask_l12AncIn]
      exact (mem_S37_iff_mask _ _).mp h2_S37
    rw [hr_mask, he1, he2, he3, he4, he5] at hchk2
    simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, decide_eq_true h1M, decide_eq_true h2M,
      Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hchk2
    rcases hchk2 with (⟨hm9, hr112⟩ | ⟨hm112, hr1792⟩) | ⟨hm121, hr1792⟩
    · left
      have hM_eq : M' = {0, 3} := toMask_injective (hm9.trans (by decide : 9 = toMask ({0, 3} : Finset (Fin 11))))
      have hbit : ∀ v : Fin 11, (112 : ℕ).testBit v.val = true → v ∈ R' := fun v hv => by
        have h := congrArg (fun n => n.testBit v.val) hr112
        rw [Nat.testBit_and, hv, Bool.and_true, testBit_toMask] at h
        exact of_decide_eq_true h
      exact ⟨hM_eq, hbit 4 (by decide), hbit 5 (by decide), hbit 6 (by decide)⟩
    · right; left
      exact ⟨toMask_injective (hm112.trans (by decide : 112 = toMask ({4, 5, 6} : Finset (Fin 11)))),
             toMask_injective (hr1792.trans (by decide : 1792 = toMask ({8, 9, 10} : Finset (Fin 11))))⟩
    · right; right
      exact ⟨toMask_injective (hm121.trans (by decide : 121 = toMask ({0, 3, 4, 5, 6} : Finset (Fin 11)))),
             toMask_injective (hr1792.trans (by decide : 1792 = toMask ({8, 9, 10} : Finset (Fin 11))))⟩
  -- Now finish in 3 instant bitmask checks using `h4_S37 : (X4', P₀ \ M') ∈ S37`!
  set X4' := openIdx11 X_T P₀ (P₀ \ M')
  have hP0_eq : P₀ = (P₀ \ M') ∪ M' := by
    ext v; simp only [Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun hv => by by_cases hm : v ∈ M'; exact Or.inr hm; exact Or.inl ⟨hv, hm⟩,
           fun h => h.elim (fun a => a.1) (fun hm => (Finset.mem_inter.mp hm).2)⟩
  have hXT_sub_X4' : X_T ⊆ X4' := fun v hv => by
    have hvP0 : v ∈ P₀ := subset_l12AncIn hXT hv
    have hvNotM' : v ∉ M' := fun hm => Finset.disjoint_left.mp hMX (Finset.mem_inter.mp hm).1 hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvP0, hvNotM'⟩, Or.inl hv⟩
  have h4M : (toMask X4', toMask (P₀ \ M')) ∈ S37Mask := (mem_S37_iff_mask _ _).mp h4_S37
  have hXT_subM : toMask X_T ∈ submasks (toMask X4') := mem_submasks_of_subset hXT_sub_X4'
  unfold Inv12; rw [Finset.inter_eq_left.mpr hXT, mem_S37_iff_mask]
  rcases hM'_cases with ⟨hM03, h4R, h5R, h6R⟩ | ⟨hM456, hR8910⟩ | ⟨hM03456, hR8910⟩
  · -- Case 1: `M' = {0, 3}` (mask `9`) and `4, 5, 6 ∈ P₀ \ M'`!
    have h0n : (toMask (P₀ \ M')).testBit 0 = false :=
      testBit_toMask_of_notMem (v := 0) fun h => (Finset.mem_sdiff.mp h).2 (by rw [hM03]; decide)
    have h3n : (toMask (P₀ \ M')).testBit 3 = false :=
      testBit_toMask_of_notMem (v := 3) fun h => (Finset.mem_sdiff.mp h).2 (by rw [hM03]; decide)
    have h4t : (toMask (P₀ \ M')).testBit 4 = true :=
      testBit_toMask_of_mem (v := 4) (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp h4R).2, by rw [hM03]; decide⟩)
    have h5t : (toMask (P₀ \ M')).testBit 5 = true :=
      testBit_toMask_of_mem (v := 5) (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp h5R).2, by rw [hM03]; decide⟩)
    have h6t : (toMask (P₀ \ M')).testBit 6 = true :=
      testBit_toMask_of_mem (v := 6) (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp h6R).2, by rw [hM03]; decide⟩)
    have hP0m : toMask P₀ = toMask (P₀ \ M') ||| 9 := by
      conv_lhs => rw [hP0_eq, toMask_union]
      congr 1; rw [hM03]; decide
    have hcanM : ancMask (toMask (P₀ \ M') ||| 9) (toMask X_T) = toMask (P₀ \ M') ||| 9 := by
      rw [← hP0m, ← toMask_l12AncIn, hcanP0]
    have hchk : S37Mask.all (fun q =>
        if !q.2.testBit 0 && !q.2.testBit 3 && q.2.testBit 4 && q.2.testBit 5 && q.2.testBit 6 then
          (submasks q.1).all (fun ym =>
            if ancMask (q.2 ||| 9) ym == (q.2 ||| 9) then decide ((ym, q.2 ||| 9) ∈ S37Mask) else true)
        else true) = true := by decide
    rw [List.all_eq_true] at hchk
    have h1' := hchk (toMask X4', toMask (P₀ \ M')) h4M
    simp only [h0n, h3n, h4t, h5t, h6t, Bool.not_false, Bool.and_self, ↓reduceIte, List.all_eq_true] at h1'
    have h2' := h1' (toMask X_T) hXT_subM
    simp only [hcanM, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h2'
    rwa [hP0m]
  · -- Case 2: `M' = {4, 5, 6}` (mask `112`) and `R' = {8, 9, 10}`!
    have h1n : (toMask (P₀ \ M')).testBit 1 = false :=
      testBit_toMask_of_notMem (v := 1) fun h1P4 => by
        have h1X4 : (1 : Fin 11) ∈ X4' := Finset.mem_filter.mpr
          ⟨h1P4, Or.inr ⟨4, Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (by rw [hM456]; decide : (4 : Fin 11) ∈ M')).2,
            fun h => (Finset.mem_sdiff.mp h).2 (by rw [hM456]; decide)⟩, by decide⟩⟩
        exact (s37_basic_props h4_S37).2.1 h1X4
    have h4n : (toMask (P₀ \ M')).testBit 4 = false :=
      testBit_toMask_of_notMem (v := 4) fun h => (Finset.mem_sdiff.mp h).2 (by rw [hM456]; decide)
    have h5n : (toMask (P₀ \ M')).testBit 5 = false :=
      testBit_toMask_of_notMem (v := 5) fun h => (Finset.mem_sdiff.mp h).2 (by rw [hM456]; decide)
    have h6n : (toMask (P₀ \ M')).testBit 6 = false :=
      testBit_toMask_of_notMem (v := 6) fun h => (Finset.mem_sdiff.mp h).2 (by rw [hM456]; decide)
    have h10t : (toMask (P₀ \ M')).testBit 10 = true :=
      testBit_toMask_of_mem (v := 10) (Finset.mem_sdiff.mpr
        ⟨(Finset.mem_inter.mp (by rw [hR8910]; decide : (10 : Fin 11) ∈ R')).2, by rw [hM456]; decide⟩)
    have hP0m : toMask P₀ = toMask (P₀ \ M') ||| 112 := by
      conv_lhs => rw [hP0_eq, toMask_union]
      congr 1; rw [hM456]; decide
    have hcanM : ancMask (toMask (P₀ \ M') ||| 112) (toMask X_T) = toMask (P₀ \ M') ||| 112 := by
      rw [← hP0m, ← toMask_l12AncIn, hcanP0]
    have hchk : S37Mask.all (fun q =>
        if !q.2.testBit 1 && !q.2.testBit 4 && !q.2.testBit 5 && !q.2.testBit 6 && q.2.testBit 10 then
          (submasks q.1).all (fun ym =>
            if ancMask (q.2 ||| 112) ym == (q.2 ||| 112) then decide ((ym, q.2 ||| 112) ∈ S37Mask) else true)
        else true) = true := by decide
    rw [List.all_eq_true] at hchk
    have h1' := hchk (toMask X4', toMask (P₀ \ M')) h4M
    simp only [h1n, h4n, h5n, h6n, h10t, Bool.not_false, Bool.and_self, ↓reduceIte, List.all_eq_true] at h1'
    have h2' := h1' (toMask X_T) hXT_subM
    simp only [hcanM, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h2'
    rwa [hP0m]
  · -- Case 3: `M' = {0, 3, 4, 5, 6}` (mask `121`) and `R' = {8, 9, 10}`!
    have h0n : (toMask (P₀ \ M')).testBit 0 = false :=
      testBit_toMask_of_notMem (v := 0) fun h => (Finset.mem_sdiff.mp h).2 (by rw [hM03456]; decide)
    have h3n : (toMask (P₀ \ M')).testBit 3 = false :=
      testBit_toMask_of_notMem (v := 3) fun h => (Finset.mem_sdiff.mp h).2 (by rw [hM03456]; decide)
    have h4n : (toMask (P₀ \ M')).testBit 4 = false :=
      testBit_toMask_of_notMem (v := 4) fun h => (Finset.mem_sdiff.mp h).2 (by rw [hM03456]; decide)
    have h5n : (toMask (P₀ \ M')).testBit 5 = false :=
      testBit_toMask_of_notMem (v := 5) fun h => (Finset.mem_sdiff.mp h).2 (by rw [hM03456]; decide)
    have h6n : (toMask (P₀ \ M')).testBit 6 = false :=
      testBit_toMask_of_notMem (v := 6) fun h => (Finset.mem_sdiff.mp h).2 (by rw [hM03456]; decide)
    have h10t : (toMask (P₀ \ M')).testBit 10 = true :=
      testBit_toMask_of_mem (v := 10) (Finset.mem_sdiff.mpr
        ⟨(Finset.mem_inter.mp (by rw [hR8910]; decide : (10 : Fin 11) ∈ R')).2, by rw [hM03456]; decide⟩)
    have hP0m : toMask P₀ = toMask (P₀ \ M') ||| 121 := by
      conv_lhs => rw [hP0_eq, toMask_union]
      congr 1; rw [hM03456]; decide
    have hcanM : ancMask (toMask (P₀ \ M') ||| 121) (toMask X_T) = toMask (P₀ \ M') ||| 121 := by
      rw [← hP0m, ← toMask_l12AncIn, hcanP0]
    have hchk : S37Mask.all (fun q =>
        if !q.2.testBit 0 && !q.2.testBit 3 && !q.2.testBit 4 && !q.2.testBit 5 && !q.2.testBit 6 && q.2.testBit 10 then
          (submasks q.1).all (fun ym =>
            if ancMask (q.2 ||| 121) ym == (q.2 ||| 121) then decide ((ym, q.2 ||| 121) ∈ S37Mask) else true)
        else true) = true := by decide
    rw [List.all_eq_true] at hchk
    have h1' := hchk (toMask X4', toMask (P₀ \ M')) h4M
    simp only [h0n, h3n, h4n, h5n, h6n, h10t, Bool.not_false, Bool.and_self, ↓reduceIte, List.all_eq_true] at h1'
    have h2' := h1' (toMask X_T) hXT_subM
    simp only [hcanM, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h2'
    rwa [hP0m]

/-! #### 4C. Preservation under `tnCyclicTNGenInv` (8-Branch `GF(2)` + 15-Line Circle-Arc Lemma) -/

/-- **Elementary Circle-Arc Geometry Contradiction on `Fin (L + 1)`:**
Four contiguous cyclic arcs `a₁, a₂, a₃, a₄` (each of length `≤ L`) on a circle of `L + 1` points
CANNOT satisfy the 5-point incidence matrix:
- `a₁` contains `{r0, r3, r4}` and avoids `{r5, r6}`,
- `a₂` contains `{r3, r6}` and avoids `{r0, r4, r5}`,
- `a₃` contains `{r3, r4, r6}` and avoids `{r0, r5}`,
- `a₄` contains `{r4, r5, r6}` and avoids `{r0, r3}`! -/
private lemma no_four_cyclic_arcs_pentagon {L : ℕ}
    (r0 r3 r4 r5 r6 : Fin (L + 1))
    (inArc : Fin (L + 1) × ℕ → Fin (L + 1) → Prop)
    (hinArc : ∀ a r, inArc a r ↔ ∃ t < a.2, r = a.1 + finNat L t)
    (a₁ a₂ a₃ a₄ : Fin (L + 1) × ℕ)
    (h1l : a₁.2 ≤ L) (h2l : a₂.2 ≤ L) (h3l : a₃.2 ≤ L) (h4l : a₄.2 ≤ L)
    (h1 : inArc a₁ r0 ∧ inArc a₁ r3 ∧ inArc a₁ r4 ∧ ¬ inArc a₁ r5 ∧ ¬ inArc a₁ r6)
    (h2 : ¬ inArc a₂ r0 ∧ inArc a₂ r3 ∧ ¬ inArc a₂ r4 ∧ ¬ inArc a₂ r5 ∧ inArc a₂ r6)
    (h3 : ¬ inArc a₃ r0 ∧ inArc a₃ r3 ∧ inArc a₃ r4 ∧ ¬ inArc a₃ r5 ∧ inArc a₃ r6)
    (h4 : ¬ inArc a₄ r0 ∧ ¬ inArc a₄ r3 ∧ inArc a₄ r4 ∧ inArc a₄ r5 ∧ inArc a₄ r6) : False := by
  -- Helper: measure cyclic clockwise distance `dist x y = (y - x).val < L + 1`!
  let d : Fin (L + 1) → Fin (L + 1) → ℕ := fun x y => (y - x).val
  have hval_sub_le : ∀ x y : Fin (L + 1), y.val ≤ x.val → (x - y).val = x.val - y.val := by
    intro x y hle
    have h := congrArg Fin.val (sub_add_cancel x y)
    simp only [Fin.val_add] at h
    have h1 := (x - y).isLt; have h2 := y.isLt
    by_cases hlt : (x - y).val + y.val < L + 1
    · rw [Nat.mod_eq_of_lt hlt] at h; omega
    · have hge : L + 1 ≤ (x - y).val + y.val := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at h; omega
  have hval_sub_lt : ∀ x y : Fin (L + 1), x.val < y.val → (x - y).val = L + 1 + x.val - y.val := by
    intro x y hlt'
    have h := congrArg Fin.val (sub_add_cancel x y)
    simp only [Fin.val_add] at h
    have h1 := (x - y).isLt; have h2 := y.isLt
    by_cases hlt : (x - y).val + y.val < L + 1
    · rw [Nat.mod_eq_of_lt hlt] at h; omega
    · have hge : L + 1 ≤ (x - y).val + y.val := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at h; omega
  have hmem_iff : ∀ a r, a.2 ≤ L → (inArc a r ↔ d a.1 r < a.2) := by
    intro a r hal; rw [hinArc]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hlt : t < L + 1 := lt_of_lt_of_le ht (by omega)
      have : a.1 + finNat L t - a.1 = finNat L t := add_sub_cancel_left a.1 _
      simpa [d, this, finNat, Nat.mod_eq_of_lt hlt] using ht
    · intro hlt
      refine ⟨d a.1 r, hlt, ?_⟩
      have hfin : finNat L (d a.1 r) = r - a.1 := by
        ext; simp [finNat, d, Nat.mod_eq_of_lt (r - a.1).isLt]
      rw [hfin, add_sub_cancel]
  have harc_between : ∀ a s x y z, a.2 ≤ L → ¬ inArc a s → inArc a x → inArc a y →
      ((d s x < d s z ∧ d s z < d s y) ∨ (d s y < d s z ∧ d s z < d s x)) → inArc a z := by
    intro a s x y z hal hns hx hy hbet
    rw [hmem_iff a s hal] at hns
    rw [hmem_iff a x hal] at hx
    rw [hmem_iff a y hal] at hy
    rw [hmem_iff a z hal]
    have ha_pos : 0 < a.2 := Nat.pos_of_ne_zero (by omega)
    have hsa : s ≠ a.1 := by rintro rfl; simp [d] at hns; omega
    have hsum : d s a.1 + d a.1 s = L + 1 := by
      dsimp only [d]
      by_cases hle : s.val ≤ a.1.val
      · have hlt : s.val < a.1.val := Nat.lt_of_le_of_ne hle (fun h => hsa (Fin.ext h))
        rw [hval_sub_le a.1 s hle, hval_sub_lt s a.1 hlt]; omega
      · have hlt : a.1.val < s.val := by omega
        rw [hval_sub_lt a.1 s hlt, hval_sub_le s a.1 (le_of_lt hlt)]; omega
    have hlin : ∀ w, d a.1 w < a.2 ↔ d s a.1 ≤ d s w ∧ d s w < d s a.1 + a.2 := by
      intro w
      have hadd : (w - s) = (a.1 - s) + (w - a.1) := by abel
      have hv := congrArg Fin.val hadd
      simp only [Fin.val_add] at hv
      have hlim : d s a.1 + a.2 ≤ L + 1 := by omega
      constructor
      · intro hw
        have hlt_sum : (a.1 - s).val + (w - a.1).val < L + 1 := by dsimp only [d] at hlim hw; omega
        rw [Nat.mod_eq_of_lt hlt_sum] at hv
        dsimp only [d] at *; omega
      · rintro ⟨hge, hlt⟩
        have hsub_eq : (w - a.1) = (w - s) - (a.1 - s) := by abel
        have hv2 := congrArg Fin.val hsub_eq
        rw [hval_sub_le (w - s) (a.1 - s) hge] at hv2
        dsimp only [d] at *; omega
    rw [hlin] at hx hy ⊢
    rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hne34 : d r0 r3 ≠ d r0 r4 := fun h => h2.2.2.1 (by
    have : r3 = r4 := sub_left_inj.mp (Fin.ext h)
    exact this ▸ h2.2.1)
  have hne36 : d r0 r3 ≠ d r0 r6 := fun h => h1.2.2.2.2 (by
    have : r3 = r6 := sub_left_inj.mp (Fin.ext h)
    exact this ▸ h1.2.1)
  have hne46 : d r0 r4 ≠ d r0 r6 := fun h => h1.2.2.2.2 (by
    have : r4 = r6 := sub_left_inj.mp (Fin.ext h)
    exact this ▸ h1.2.2.1)
  have hne53 : d r0 r5 ≠ d r0 r3 := fun h => h4.2.1 (by
    have : r5 = r3 := sub_left_inj.mp (Fin.ext h)
    exact this ▸ h4.2.2.2.1)
  have hne54 : d r0 r5 ≠ d r0 r4 := fun h => h1.2.2.2.1 (by
    have : r5 = r4 := sub_left_inj.mp (Fin.ext h)
    exact this ▸ h1.2.2.1)
  have hne56 : d r0 r5 ≠ d r0 r6 := fun h => h2.2.2.2.1 (by
    have : r5 = r6 := sub_left_inj.mp (Fin.ext h)
    exact this ▸ h2.2.2.2.2)
  have hnot4 : ¬ ((d r0 r3 < d r0 r4 ∧ d r0 r4 < d r0 r6) ∨ (d r0 r6 < d r0 r4 ∧ d r0 r4 < d r0 r3)) :=
    fun h => h2.2.2.1 (harc_between a₂ r0 r3 r6 r4 h2l h2.1 h2.2.1 h2.2.2.2.2 h)
  have hnot3 : ¬ ((d r0 r4 < d r0 r3 ∧ d r0 r3 < d r0 r6) ∨ (d r0 r6 < d r0 r3 ∧ d r0 r3 < d r0 r4)) :=
    fun h => h4.2.1 (harc_between a₄ r0 r4 r6 r3 h4l h4.1 h4.2.2.1 h4.2.2.2.2 h)
  have hnot5_34 : ¬ ((d r0 r3 < d r0 r5 ∧ d r0 r5 < d r0 r4) ∨ (d r0 r4 < d r0 r5 ∧ d r0 r5 < d r0 r3)) :=
    fun h => h3.2.2.2.1 (harc_between a₃ r0 r3 r4 r5 h3l h3.1 h3.2.1 h3.2.2.1 h)
  have hnot3_56 : ¬ ((d r0 r5 < d r0 r3 ∧ d r0 r3 < d r0 r6) ∨ (d r0 r6 < d r0 r3 ∧ d r0 r3 < d r0 r5)) :=
    fun h => h4.2.1 (harc_between a₄ r0 r5 r6 r3 h4l h4.1 h4.2.2.2.1 h4.2.2.2.2 h)
  have hpos : ∀ r, r ≠ r0 → 0 < d r0 r := fun r hr =>
    Nat.pos_of_ne_zero fun hz => hr (sub_eq_zero.mp (Fin.ext hz))
  have hpos5 : 0 < d r0 r5 := hpos r5 fun h => h1.2.2.2.1 (h ▸ h1.1)
  have hpos3 : 0 < d r0 r3 := hpos r3 fun h => h2.1 (h ▸ h2.2.1)
  have hpos4 : 0 < d r0 r4 := hpos r4 fun h => h3.1 (h ▸ h3.2.2.1)
  have hpos6 : 0 < d r0 r6 := hpos r6 fun h => h2.1 (h ▸ h2.2.2.2.2)
  have hrot6 : ∀ w, d r6 w = if d r0 r6 ≤ d r0 w then d r0 w - d r0 r6 else L + 1 + d r0 w - d r0 r6 := by
    intro w
    have heq : (w - r6) = (w - r0) - (r6 - r0) := by abel
    by_cases hle : d r0 r6 ≤ d r0 w
    · simp only [hle, ↓reduceIte]
      have hv := congrArg Fin.val heq
      rw [hval_sub_le (w - r0) (r6 - r0) hle] at hv
      exact hv
    · simp only [hle, ↓reduceIte]
      have hlt : (w - r0).val < (r6 - r0).val := Nat.lt_of_not_le hle
      have hv := congrArg Fin.val heq
      rw [hval_sub_lt (w - r0) (r6 - r0) hlt] at hv
      exact hv
  have hd60 : d r6 r0 = L + 1 - d r0 r6 := by
    rw [hrot6 r0]
    have h0 : d r0 r0 = 0 := by simp [d]
    have hnot : ¬ (d r0 r6 ≤ 0) := by omega
    simp only [h0, hnot, ↓reduceIte, Nat.add_zero]
  by_cases h34 : d r0 r3 < d r0 r4
  · have h364 : d r0 r3 < d r0 r6 ∧ d r0 r6 < d r0 r4 := by omega
    have h45 : d r0 r4 < d r0 r5 := by omega
    have hd64 : d r6 r4 = d r0 r4 - d r0 r6 := by
      have hle : d r0 r6 ≤ d r0 r4 := by omega
      rw [hrot6 r4]; simp only [hle, ↓reduceIte]
    have hd65 : d r6 r5 = d r0 r5 - d r0 r6 := by
      have hle : d r0 r6 ≤ d r0 r5 := by omega
      rw [hrot6 r5]; simp only [hle, ↓reduceIte]
    have h5lt : d r0 r5 < L + 1 := (r5 - r0).isLt
    exact h1.2.2.2.1 (harc_between a₁ r6 r4 r0 r5 h1l h1.2.2.2.2 h1.2.2.1 h1.1 (Or.inl ⟨by omega, by omega⟩))
  · have h463 : d r0 r4 < d r0 r6 ∧ d r0 r6 < d r0 r3 := by omega
    have h54 : d r0 r5 < d r0 r4 := by omega
    have hd64 : d r6 r4 = L + 1 + d r0 r4 - d r0 r6 := by
      have hnot : ¬ (d r0 r6 ≤ d r0 r4) := by omega
      rw [hrot6 r4]; simp only [hnot, ↓reduceIte]
    have hd65 : d r6 r5 = L + 1 + d r0 r5 - d r0 r6 := by
      have hnot : ¬ (d r0 r6 ≤ d r0 r5) := by omega
      rw [hrot6 r5]; simp only [hnot, ↓reduceIte]
    have h4lt : d r0 r4 < L + 1 := (r4 - r0).isLt
    have h6lt : d r0 r6 < L + 1 := (r6 - r0).isLt
    exact h1.2.2.2.1 (harc_between a₁ r6 r0 r4 r5 h1l h1.2.2.2.2 h1.1 h1.2.2.1 (Or.inl ⟨by omega, by omega⟩))

private lemma inv12_cyclic {U : Type} [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph (Fin 11) U} (hdir : G.dir = l12Dir)
    {L : ℕ} (hL : 1 ≤ L) {X_T P_T : Finset (Fin 11)}
    (F I : Fin (L + 1) → Finset (Fin 11)) (𝒜 : Finset (Fin (L + 1) × ℕ))
    (hXT : X_T ⊆ P_T) (hFp : Finset.univ.biUnion F = P_T)
    (hFd : ∀ r s, r ≠ s → Disjoint (F r) (F s))
    (hIp : Finset.univ.biUnion I = P_T \ X_T)
    (hId : ∀ r s, r ≠ s → Disjoint (I r) (I s))
    (hIs : ∀ r, I (r + 1) ⊆ F r ∪ F (r + 1))
    (hdep : ∀ r, (F r ∪ paSet G (F r)) ∩ (P_T \ X_T) ⊆ I r ∪ I (r + 1))
    (ha_len : ∀ a ∈ 𝒜, 1 ≤ a.2 ∧ a.2 ≤ L)
    (ha_inv : ∀ a ∈ 𝒜, Inv12 (cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2) (cyclicArcF F a.1 a.2))
    (hpath : QuiverTNGenInvDerivable { w | ∃ a ∈ 𝒜, w = cycleWord L a.1 a.2 } (cycleWord L 0 (L + 1))) :
    Inv12 X_T P_T := by
  by_contra hnotInv
  set P₀ := l12AncIn P_T X_T
  have hX0_sub_P0 : X_T ⊆ P₀ := subset_l12AncIn hXT
  have hcanP0 : l12AncIn P₀ X_T = P₀ := l12AncIn_ancIn_sub (Finset.Subset.refl X_T)
  have hnotS37 : (X_T, P₀) ∉ S37 := by
    unfold Inv12 at hnotInv; rwa [Finset.inter_eq_left.mpr hXT] at hnotInv
  have harc_sub : ∀ a : Fin (L + 1) × ℕ, cyclicArcF F a.1 a.2 ⊆ P_T := fun a v hv => by
    rcases Finset.mem_biUnion.mp hv with ⟨r, _, hvr⟩
    rw [← hFp]; exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hvr⟩
  have hI_sub_M : ∀ r, I r ⊆ P_T \ X_T := fun r v hv => by
    rw [← hIp]; exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hv⟩
  have harc_open : ∀ a ∈ 𝒜, openIdx11 X_T P_T (cyclicArcF F a.1 a.2) ⊆
      cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2 := by
    intro a ha v hv
    simp only [openIdx11, Finset.mem_filter, Finset.mem_sdiff] at hv
    refine Finset.mem_sdiff.mpr ⟨hv.1, fun hvI => ?_⟩
    rcases hv.2 with hvX | ⟨w, ⟨hwP, hwNotArc⟩, hvw⟩
    · rcases Finset.mem_biUnion.mp hvI with ⟨r, _, hvr⟩
      exact (Finset.mem_sdiff.mp (hI_sub_M r hvr)).2 hvX
    · rcases Finset.mem_biUnion.mp (hFp.symm ▸ hwP) with ⟨s, _, hws⟩
      have hsNot : s ∉ (Finset.range a.2).image (fun t => a.1 + finNat L t) := fun hs =>
        hwNotArc (Finset.mem_biUnion.mpr ⟨s, hs, hws⟩)
      rcases Finset.mem_biUnion.mp hvI with ⟨r, hr, hvr⟩
      have hvM : v ∈ P_T \ X_T := hI_sub_M r hvr
      have hvpa : v ∈ (F s ∪ paSet G (F s)) ∩ (P_T \ X_T) :=
        Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by
          simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨w, hws, hdir ▸ hvw⟩), hvM⟩
      have hvIs : v ∈ I s ∨ v ∈ I (s + 1) := Finset.mem_union.mp (hdep s hvpa)
      have hreq : r = s ∨ r = s + 1 := hvIs.imp
        (fun h => by by_contra hne; exact Finset.disjoint_left.mp (hId r s hne) hvr h)
        (fun h => by by_contra hne; exact Finset.disjoint_left.mp (hId r (s + 1) hne) hvr h)
      rcases Finset.mem_image.mp hr with ⟨t, ht, rfl⟩
      have hlen := ha_len a ha
      have ht_lt : t < a.2 - 1 := Finset.mem_range.mp ht
      rcases hreq with heq | heq
      · exact hsNot (Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr (by omega), heq⟩)
      · have hfn : finNat L (t + 1) = finNat L t + 1 := by
          ext; simp only [finNat, Fin.val_add, Fin.val_one', Nat.mod_add_mod, Nat.add_mod_mod]
        have h1 : a.1 + finNat L (t + 1) = (a.1 + finNat L t) + 1 := by rw [hfn, ← add_assoc]
        have hs_eq : s = a.1 + finNat L t := by
          rw [h1] at heq; exact add_right_cancel heq.symm
        exact hsNot (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), hs_eq.symm⟩)
  have ha_S37 : ∀ a ∈ 𝒜,
      (openIdx11 X_T P₀ (cyclicArcF F a.1 a.2 ∩ P₀), cyclicArcF F a.1 a.2 ∩ P₀) ∈ S37 := fun a ha =>
    inv12_canon_sub_S37 hXT (harc_sub a) Finset.sdiff_subset (harc_open a ha) (ha_inv a ha)
  by_cases h6 : (X_T, P₀) ∈ Sur6
  · have hm := sur6_mem_props h6
    have hkillW : ∀ W : Finset (Fin 11), W ⊆ P₀ → Odd (P₀ ∩ W).card →
        ∃ a ∈ 𝒜, ¬ Even ((cyclicArcF F a.1 a.2 ∩ P₀) ∩ W).card := by
      intro W hWP0 hWodd
      by_contra hno; push Not at hno
      refine not_quiverTNGenInv_of_vertex_parity hFp hFd ha_len W (fun a ha => ?_) ?_ hpath
      · rw [inter_W_restrict_B hWP0]; exact hno a ha
      · rw [inter_W_restrict_P (l12AncIn_subset P_T X_T) hWP0]; exact hWodd
    obtain ⟨a₁, ha₁, ha₁_odd⟩ := hkillW {0} (Finset.singleton_subset_iff.mpr hm.p0)
      (inter_singleton_card_odd_of_mem hm.p0)
    have h0_a1 : 0 ∈ cyclicArcF F a₁.1 a₁.2 ∩ P₀ := by
      by_contra h0n; exact ha₁_odd (by rw [inter_singleton_eq_empty_of_notMem h0n]; exact ⟨0, rfl⟩)
    have hp1 := (sur6_block_props h6 (ha_S37 a₁ ha₁) Finset.inter_subset_right rfl).2.2.2.1 h0_a1
    obtain ⟨a₄, ha₄, ha₄_odd⟩ := hkillW {5} (Finset.singleton_subset_iff.mpr hm.p5)
      (inter_singleton_card_odd_of_mem hm.p5)
    have h5_a4 : 5 ∈ cyclicArcF F a₄.1 a₄.2 ∩ P₀ := by
      by_contra h5n; exact ha₄_odd (by rw [inter_singleton_eq_empty_of_notMem h5n]; exact ⟨0, rfl⟩)
    have hp4 := (sur6_block_props h6 (ha_S37 a₄ ha₄) Finset.inter_subset_right rfl).2.2.2.2.1 h5_a4
    have hsub045 : ({0, 4, 5} : Finset (Fin 11)) ⊆ P₀ := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl; exact hm.p0; exact hm.p4; exact hm.p5
    obtain ⟨a₃, ha₃, ha₃_odd⟩ := hkillW {0, 4, 5} hsub045
      (by rw [Finset.inter_eq_right.mpr hsub045]; exact ⟨1, by decide⟩)
    have hp3 := (sur6_block_props h6 (ha_S37 a₃ ha₃) Finset.inter_subset_right rfl).2.2.2.2.2.1 ha₃_odd
    have hsub345 : ({3, 4, 5} : Finset (Fin 11)) ⊆ P₀ := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl; exact hm.p3; exact hm.p4; exact hm.p5
    obtain ⟨a₂, ha₂, ha₂_odd⟩ := hkillW {3, 4, 5} hsub345
      (by rw [Finset.inter_eq_right.mpr hsub345]; exact ⟨1, by decide⟩)
    have hp2 := (sur6_block_props h6 (ha_S37 a₂ ha₂) Finset.inter_subset_right rfl).2.2.2.2.2.2 ha₂_odd
    have hloc : ∀ v ∈ P₀, ∃ r : Fin (L + 1), v ∈ F r := fun v hv => by
      rcases Finset.mem_biUnion.mp (hFp.symm ▸ l12AncIn_subset P_T X_T hv) with ⟨r, _, hvr⟩; exact ⟨r, hvr⟩
    obtain ⟨r0, hr0⟩ := hloc 0 hm.p0
    obtain ⟨r3, hr3⟩ := hloc 3 hm.p3
    obtain ⟨r4, hr4⟩ := hloc 4 hm.p4
    obtain ⟨r5, hr5⟩ := hloc 5 hm.p5
    obtain ⟨r6, hr6⟩ := hloc 6 hm.p6
    let inArc : Fin (L + 1) × ℕ → Fin (L + 1) → Prop := fun a r => ∃ t < a.2, r = a.1 + finNat L t
    have hmem_arc : ∀ {v : Fin 11} {rv : Fin (L + 1)} (hv : v ∈ F rv) (hvP0 : v ∈ P₀) (a : Fin (L + 1) × ℕ),
        inArc a rv ↔ v ∈ cyclicArcF F a.1 a.2 ∩ P₀ := fun {v rv} hv hvP0 a => by
      constructor
      · rintro ⟨t, ht, rfl⟩
        refine Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨_, Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩, hv⟩, hvP0⟩
      · intro h
        rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp h).1 with ⟨s, hs, hvs⟩
        have hsr : s = rv := by by_contra hne; exact Finset.disjoint_left.mp (hFd s rv hne) hvs hv
        rcases Finset.mem_image.mp (hsr ▸ hs) with ⟨t, ht, heq⟩
        exact ⟨t, Finset.mem_range.mp ht, heq.symm⟩
    exact no_four_cyclic_arcs_pentagon r0 r3 r4 r5 r6 inArc (fun _ _ => Iff.rfl)
      a₁ a₂ a₃ a₄ (ha_len a₁ ha₁).2 (ha_len a₂ ha₂).2 (ha_len a₃ ha₃).2 (ha_len a₄ ha₄).2
      ⟨(hmem_arc hr0 hm.p0 a₁).mpr h0_a1, (hmem_arc hr3 hm.p3 a₁).mpr hp1.2.2.2,
       (hmem_arc hr4 hm.p4 a₁).mpr hp1.1, mt (hmem_arc hr5 hm.p5 a₁).mp hp1.2.1,
       mt (hmem_arc hr6 hm.p6 a₁).mp hp1.2.2.1⟩
      ⟨mt (hmem_arc hr0 hm.p0 a₂).mp hp2.1, (hmem_arc hr3 hm.p3 a₂).mpr hp2.2.1,
       mt (hmem_arc hr4 hm.p4 a₂).mp hp2.2.2.1, mt (hmem_arc hr5 hm.p5 a₂).mp hp2.2.2.2.1,
       (hmem_arc hr6 hm.p6 a₂).mpr hp2.2.2.2.2⟩
      ⟨mt (hmem_arc hr0 hm.p0 a₃).mp hp3.1, (hmem_arc hr3 hm.p3 a₃).mpr hp3.2.2.1,
       (hmem_arc hr4 hm.p4 a₃).mpr hp3.2.2.2.1, mt (hmem_arc hr5 hm.p5 a₃).mp hp3.2.2.2.2.1,
       (hmem_arc hr6 hm.p6 a₃).mpr hp3.2.2.2.2.2.1⟩
      ⟨mt (hmem_arc hr0 hm.p0 a₄).mp hp4.2.1, mt (hmem_arc hr3 hm.p3 a₄).mp hp4.2.2.1,
       (hmem_arc hr4 hm.p4 a₄).mpr hp4.1, (hmem_arc hr5 hm.p5 a₄).mpr h5_a4,
       (hmem_arc hr6 hm.p6 a₄).mpr hp4.2.2.2⟩
  · obtain ⟨W, hWP0, hWodd, hWeven⟩ :=
      not_S37_and_not_Sur6_exists_parity_witness X_T P₀ hX0_sub_P0 hcanP0 hnotS37 h6
    refine not_quiverTNGenInv_of_vertex_parity hFp hFd ha_len W (fun a ha => ?_) ?_ hpath
    · rw [inter_W_restrict_B hWP0]
      exact hWeven _ (ha_S37 a ha) Finset.inter_subset_right rfl
    · rw [inter_W_restrict_P (l12AncIn_subset P_T X_T) hWP0]
      exact hWodd

/-! #### 4D. Unified 2-Anchor Core (`inv12_twoSided_core`) Killing ALL FOUR Rules (`tnMultiSplitLFS`, `tnDynBlockOpSwap`, `tnTwoSidedOpSwap`, `tnTwoSidedForkOpSwap`)! -/

/-- **UNIFIED 2-ANCHOR PARITY CORE (`inv12_twoSided_core`):**
For ANY 2-anchor partition `F_K ∪ (⋃_{i : K} F_B i) ∪ F_E = P_T` whose marginalized edges obey:
- `F_K` upward-closed under `P_T \ X_T` edges (`w ∈ F_K ∧ u ∈ P_T \ X_T ∧ u → w → u ∈ F_K`),
- `F_E` downward-closed under `P_T \ X_T` edges (`u ∈ F_E ∩ (P_T \ X_T) ∧ w ∈ P_T ∧ u → w → w ∈ F_E`),
- no `P_T \ X_T` edge `F_K → F_E`,
- every `P_T \ X_T` edge between two wire blocks stays in the SAME wire `F_B i`,
and ANY left family `Ys` (subsets `T ⊆ K`, block `F_K ∪ T.biUnion F_B`) and right family `Xs`
(subsets `S ⊆ K`, block `S.biUnion F_B ∪ F_E`) all satisfying `Inv12` + `openIdx11 ⊆ X_B`:
if `¬ Inv12 X_T P_T`, then there exists `W ⊆ P₀` with `Odd (P_T ∩ W).card` and `Even (B ∩ W).card`
for EVERY left block `B ∈ Ys` AND EVERY right block `B ∈ Xs`! -/
private theorem inv12_twoSided_core {K : Type} [Fintype K] [DecidableEq K]
    {X_T P_T F_K F_E : Finset (Fin 11)} {F_B : K → Finset (Fin 11)}
    {Ys Xs : Finset (Finset K)}
    (hXT : X_T ⊆ P_T)
    (hpart : F_K ∪ Finset.univ.biUnion F_B ∪ F_E = P_T)
    (hKB : ∀ i, Disjoint F_K (F_B i)) (hKE : Disjoint F_K F_E)
    (hBB : ∀ i j, i ≠ j → Disjoint (F_B i) (F_B j)) (hBE : ∀ i, Disjoint (F_B i) F_E)
    (hFK_up : ∀ u w, u ∈ P_T \ X_T → w ∈ F_K → l12Dir u w → u ∈ F_K)
    (hFE_dn : ∀ u w, u ∈ F_E → u ∈ P_T \ X_T → w ∈ P_T → l12Dir u w → w ∈ F_E)
    (hno_KE : ∀ u w, u ∈ F_K → u ∈ P_T \ X_T → w ∈ F_E → ¬ l12Dir u w)
    (hFB_same : ∀ i j u w, u ∈ F_B i → u ∈ P_T \ X_T → w ∈ F_B j → l12Dir u w → i = j)
    (hY_S37 : ∀ T ∈ Ys,
      (openIdx11 X_T (l12AncIn P_T X_T) ((F_K ∪ T.biUnion F_B) ∩ l12AncIn P_T X_T),
        (F_K ∪ T.biUnion F_B) ∩ l12AncIn P_T X_T) ∈ S37)
    (hX_S37 : ∀ S ∈ Xs,
      (openIdx11 X_T (l12AncIn P_T X_T) ((S.biUnion F_B ∪ F_E) ∩ l12AncIn P_T X_T),
        (S.biUnion F_B ∪ F_E) ∩ l12AncIn P_T X_T) ∈ S37)
    (hnotInv : ¬ Inv12 X_T P_T) :
    ∃ W : Finset (Fin 11), Odd (P_T ∩ W).card ∧
      (∀ T ∈ Ys, Even ((F_K ∪ T.biUnion F_B) ∩ W).card) ∧
      (∀ S ∈ Xs, Even ((S.biUnion F_B ∪ F_E) ∩ W).card) := by
  set P₀ := l12AncIn P_T X_T
  have hP0_sub : P₀ ⊆ P_T := l12AncIn_subset P_T X_T
  have hX0_sub_P0 : X_T ⊆ P₀ := subset_l12AncIn hXT
  have hcanP0 : l12AncIn P₀ X_T = P₀ := l12AncIn_ancIn_sub (Finset.Subset.refl X_T)
  have hnotS37 : (X_T, P₀) ∉ S37 := by
    unfold Inv12 at hnotInv; rwa [Finset.inter_eq_left.mpr hXT] at hnotInv
  by_cases h6 : (X_T, P₀) ∈ Sur6
  · -- **On ALL 6 survivors `Sur6`: ONE of `{0}`, `{5}`, or `{0, 4, 5}` ALWAYS works!**
    have hm := sur6_mem_props h6
    have hM0 : 0 ∈ P_T \ X_T := Finset.mem_sdiff.mpr ⟨hP0_sub hm.p0, hm.nx0⟩
    have hM1 : 1 ∈ P_T \ X_T := Finset.mem_sdiff.mpr ⟨hP0_sub hm.p1, hm.nx1⟩
    have hM3 : 3 ∈ P_T \ X_T := Finset.mem_sdiff.mpr ⟨hP0_sub hm.p3, hm.nx3⟩
    have hM5 : 5 ∈ P_T \ X_T := Finset.mem_sdiff.mpr ⟨hP0_sub hm.p5, hm.nx5⟩
    have hM6 : 6 ∈ P_T \ X_T := Finset.mem_sdiff.mpr ⟨hP0_sub hm.p6, hm.nx6⟩
    have hM8 : 8 ∈ P_T \ X_T := Finset.mem_sdiff.mpr ⟨hP0_sub hm.p8, hm.nx8⟩
    by_cases h0_all : (∀ T ∈ Ys, 0 ∉ F_K ∪ T.biUnion F_B) ∧ (∀ S ∈ Xs, 0 ∉ S.biUnion F_B ∪ F_E)
    · refine ⟨{0}, inter_singleton_card_odd_of_mem (hP0_sub hm.p0), fun T hT => ?_, fun S hS => ?_⟩
      · rw [inter_singleton_eq_empty_of_notMem (h0_all.1 T hT)]; exact ⟨0, rfl⟩
      · rw [inter_singleton_eq_empty_of_notMem (h0_all.2 S hS)]; exact ⟨0, rfl⟩
    by_cases h5_all : (∀ T ∈ Ys, 5 ∉ F_K ∪ T.biUnion F_B) ∧ (∀ S ∈ Xs, 5 ∉ S.biUnion F_B ∪ F_E)
    · refine ⟨{5}, inter_singleton_card_odd_of_mem (hP0_sub hm.p5), fun T hT => ?_, fun S hS => ?_⟩
      · rw [inter_singleton_eq_empty_of_notMem (h5_all.1 T hT)]; exact ⟨0, rfl⟩
      · rw [inter_singleton_eq_empty_of_notMem (h5_all.2 S hS)]; exact ⟨0, rfl⟩
    have hsub045 : ({0, 4, 5} : Finset (Fin 11)) ⊆ P₀ := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl; exact hm.p0; exact hm.p4; exact hm.p5
    refine ⟨{0, 4, 5}, ?_, fun T hT => ?_, fun S hS => ?_⟩
    · rw [inter_W_restrict_P hP0_sub hsub045, Finset.inter_eq_right.mpr hsub045]; exact ⟨1, by decide⟩
    · by_contra hodd
      rw [inter_W_restrict_B hsub045] at hodd
      have hB3 := (sur6_block_props h6 (hY_S37 T hT) Finset.inter_subset_right rfl).2.2.2.2.2.1 hodd
      have hnot_B : ∀ v : Fin 11, v ∈ P₀ → v ∉ (F_K ∪ T.biUnion F_B) ∩ P₀ → v ∉ F_K ∪ T.biUnion F_B :=
        fun v hvP0 hn h => hn (Finset.mem_inter.mpr ⟨h, hvP0⟩)
      have h0nY : 0 ∉ F_K ∪ T.biUnion F_B := hnot_B 0 hm.p0 hB3.1
      have h1nY : 1 ∉ F_K ∪ T.biUnion F_B := hnot_B 1 hm.p1 hB3.2.1
      have h5nY : 5 ∉ F_K ∪ T.biUnion F_B := hnot_B 5 hm.p5 hB3.2.2.2.2.1
      have h0nFK : 0 ∉ F_K := fun h => h0nY (Finset.mem_union_left _ h)
      have h1nFK : 1 ∉ F_K := fun h => h1nY (Finset.mem_union_left _ h)
      have h5nFK : 5 ∉ F_K := fun h => h5nY (Finset.mem_union_left _ h)
      have h3nFK : 3 ∉ F_K := fun h3 => h0nFK (hFK_up 0 3 hM0 h3 (by decide))
      have h6nFK : 6 ∉ F_K := fun h6 => h5nFK (hFK_up 5 6 hM5 h6 (by decide))
      have h6Y : 6 ∈ F_K ∪ T.biUnion F_B := (Finset.mem_inter.mp hB3.2.2.2.2.2.1).1
      rcases (Finset.mem_union.mp h6Y).resolve_left h6nFK |> Finset.mem_biUnion.mp with ⟨i6, hi6T, h6i6⟩
      have h6nFE : 6 ∉ F_E := Finset.disjoint_left.mp (hBE i6) h6i6
      have h3nFE : 3 ∉ F_E := fun h3 => h6nFE (hFE_dn 3 6 h3 hM3 (hP0_sub hm.p6) (by decide))
      have h0nFE : 0 ∉ F_E := fun h0 => h3nFE (hFE_dn 0 3 h0 hM0 (hP0_sub hm.p3) (by decide))
      rcases (Finset.mem_union.mp ((Finset.mem_union.mp (hpart.symm ▸ hP0_sub hm.p0)).resolve_right h0nFE)).resolve_left h0nFK
        |> Finset.mem_biUnion.mp with ⟨i0, _, h0i0⟩
      rcases (Finset.mem_union.mp ((Finset.mem_union.mp (hpart.symm ▸ hP0_sub hm.p3)).resolve_right h3nFE)).resolve_left h3nFK
        |> Finset.mem_biUnion.mp with ⟨i3, _, h3i3⟩
      have hi03 : i0 = i3 := hFB_same i0 i3 0 3 h0i0 hM0 h3i3 (by decide)
      have hi36 : i3 = i6 := hFB_same i3 i6 3 6 h3i3 hM3 h6i6 (by decide)
      exact h0nY (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i6, hi6T, hi36 ▸ hi03 ▸ h0i0⟩))
    · by_contra hodd
      rw [inter_W_restrict_B hsub045] at hodd
      have hB3 := (sur6_block_props h6 (hX_S37 S hS) Finset.inter_subset_right rfl).2.2.2.2.2.1 hodd
      have hnot_B : ∀ v : Fin 11, v ∈ P₀ → v ∉ (S.biUnion F_B ∪ F_E) ∩ P₀ → v ∉ S.biUnion F_B ∪ F_E :=
        fun v hvP0 hn h => hn (Finset.mem_inter.mpr ⟨h, hvP0⟩)
      have h10nX : 10 ∉ S.biUnion F_B ∪ F_E := hnot_B 10 hm.p10 hB3.2.2.2.2.2.2.2
      have h10nFE : 10 ∉ F_E := fun h => h10nX (Finset.mem_union_right _ h)
      have h8nFE : 8 ∉ F_E := fun h8 => h10nFE (hFE_dn 8 10 h8 hM8 (hP0_sub hm.p10) (by decide))
      have h8X : 8 ∈ S.biUnion F_B ∪ F_E := (Finset.mem_inter.mp hB3.2.2.2.2.2.2.1).1
      rcases (Finset.mem_union.mp h8X).resolve_right h8nFE |> Finset.mem_biUnion.mp with ⟨i8, hi8S, h8i8⟩
      have h10nFK : 10 ∉ F_K := fun h10 =>
        Finset.disjoint_left.mp (hKB i8) (hFK_up 8 10 hM8 h10 (by decide)) h8i8
      rcases (Finset.mem_union.mp ((Finset.mem_union.mp (hpart.symm ▸ hP0_sub hm.p10)).resolve_right h10nFE)).resolve_left h10nFK
        |> Finset.mem_biUnion.mp with ⟨i10, _, h10i10⟩
      have hi810 : i8 = i10 := hFB_same i8 i10 8 10 h8i8 hM8 h10i10 (by decide)
      exact h10nX (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i8, hi8S, hi810 ▸ h10i10⟩))
  · obtain ⟨W, hWP0, hWodd, hWeven⟩ :=
      not_S37_and_not_Sur6_exists_parity_witness X_T P₀ hX0_sub_P0 hcanP0 hnotS37 h6
    refine ⟨W, ?_, fun T hT => ?_, fun S hS => ?_⟩
    · rw [inter_W_restrict_P hP0_sub hWP0]; exact hWodd
    · rw [inter_W_restrict_B hWP0]; exact hWeven _ (hY_S37 T hT) Finset.inter_subset_right rfl
    · rw [inter_W_restrict_B hWP0]; exact hWeven _ (hX_S37 S hS) Finset.inter_subset_right rfl

/-- **15-Line Block-Swap Parity Core (`inv12_blockSwap_core`):**
Unifies `tnMultiSplitLFS` (L8) and `tnDynBlockOpSwap` (L9) on `Inv12`! -/
private theorem inv12_blockSwap_core {K : Type} [Fintype K] [DecidableEq K]
    {X_T P_T F_A F_W : Finset (Fin 11)} {F : K → Finset (Fin 11)}
    {ℱ : Finset (Finset K)}
    (hXT : X_T ⊆ P_T)
    (hpart : F_A ∪ Finset.univ.biUnion F ∪ F_W = P_T)
    (hAF : ∀ i, Disjoint F_A (F i)) (hAW : Disjoint F_A F_W)
    (hFF : ∀ i j, i ≠ j → Disjoint (F i) (F j)) (hFW : ∀ i, Disjoint (F i) F_W)
    (hL_S37 :
      (openIdx11 X_T (l12AncIn P_T X_T) ((F_A ∪ Finset.univ.biUnion F) ∩ l12AncIn P_T X_T),
        (F_A ∪ Finset.univ.biUnion F) ∩ l12AncIn P_T X_T) ∈ S37)
    (hR_S37 : ∀ S ∈ ℱ,
      (openIdx11 X_T (l12AncIn P_T X_T) ((S.biUnion F ∪ F_W) ∩ l12AncIn P_T X_T),
        (S.biUnion F ∪ F_W) ∩ l12AncIn P_T X_T) ∈ S37)
    (hnotInv : ¬ Inv12 X_T P_T) :
    ∃ W : Finset (Fin 11), Odd (P_T ∩ W).card ∧
      Even ((F_A ∪ Finset.univ.biUnion F) ∩ W).card ∧
      (∀ S ∈ ℱ, Even ((S.biUnion F ∪ F_W) ∩ W).card) := by
  set P₀ := l12AncIn P_T X_T
  set P_L := F_A ∪ Finset.univ.biUnion F
  have hP0_sub : P₀ ⊆ P_T := l12AncIn_subset P_T X_T
  have hX0_sub_P0 : X_T ⊆ P₀ := subset_l12AncIn hXT
  have hcanP0 : l12AncIn P₀ X_T = P₀ := l12AncIn_ancIn_sub (Finset.Subset.refl X_T)
  have hnotS37 : (X_T, P₀) ∉ S37 := by
    unfold Inv12 at hnotInv; rwa [Finset.inter_eq_left.mpr hXT] at hnotInv
  by_cases h6 : (X_T, P₀) ∈ Sur6
  · have hm := sur6_mem_props h6
    have hsub045 : ({0, 4, 5} : Finset (Fin 11)) ⊆ P₀ := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl; exact hm.p0; exact hm.p4; exact hm.p5
    by_cases hLeven : Even ((P_L ∩ P₀) ∩ {0, 4, 5}).card
    · refine ⟨{0, 4, 5}, ?_, ?_, fun S hS => ?_⟩
      · rw [inter_W_restrict_P hP0_sub hsub045, Finset.inter_eq_right.mpr hsub045]; exact ⟨1, by decide⟩
      · rw [inter_W_restrict_B hsub045]; exact hLeven
      · by_contra hRodd
        rw [inter_W_restrict_B hsub045] at hRodd
        have hB3 := (sur6_block_props h6 (hR_S37 S hS) Finset.inter_subset_right rfl).2.2.2.2.2.1 hRodd
        have h0nFW : 0 ∉ F_W := fun h => hB3.1 (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ h, hm.p0⟩)
        have h5nFW : 5 ∉ F_W := fun h => hB3.2.2.2.2.1 (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ h, hm.p5⟩)
        have h0PL : 0 ∈ P_L ∩ P₀ := Finset.mem_inter.mpr ⟨(Finset.mem_union.mp (hpart.symm ▸ hP0_sub hm.p0)).resolve_right h0nFW, hm.p0⟩
        have h5PL : 5 ∈ P_L ∩ P₀ := Finset.mem_inter.mpr ⟨(Finset.mem_union.mp (hpart.symm ▸ hP0_sub hm.p5)).resolve_right h5nFW, hm.p5⟩
        exact ((sur6_block_props h6 hL_S37 Finset.inter_subset_right rfl).2.2.2.1 h0PL).2.1 h5PL
    · have hB3 := (sur6_block_props h6 hL_S37 Finset.inter_subset_right rfl).2.2.2.2.2.1 hLeven
      have h0nPL : 0 ∉ P_L := fun h => hB3.1 (Finset.mem_inter.mpr ⟨h, hm.p0⟩)
      have h5nPL : 5 ∉ P_L := fun h => hB3.2.2.2.2.1 (Finset.mem_inter.mpr ⟨h, hm.p5⟩)
      have h0FW : 0 ∈ F_W := (Finset.mem_union.mp (hpart.symm ▸ hP0_sub hm.p0)).resolve_left h0nPL
      have h5FW : 5 ∈ F_W := (Finset.mem_union.mp (hpart.symm ▸ hP0_sub hm.p5)).resolve_left h5nPL
      refine ⟨{0}, inter_singleton_card_odd_of_mem (hP0_sub hm.p0), ?_, fun S hS => False.elim ?_⟩
      · rw [inter_singleton_eq_empty_of_notMem h0nPL]; exact ⟨0, rfl⟩
      · have h0R : 0 ∈ (S.biUnion F ∪ F_W) ∩ P₀ := Finset.mem_inter.mpr ⟨Finset.mem_union_right _ h0FW, hm.p0⟩
        have h5R : 5 ∈ (S.biUnion F ∪ F_W) ∩ P₀ := Finset.mem_inter.mpr ⟨Finset.mem_union_right _ h5FW, hm.p5⟩
        exact ((sur6_block_props h6 (hR_S37 S hS) Finset.inter_subset_right rfl).2.2.2.1 h0R).2.1 h5R
  · obtain ⟨W, hWP0, hWodd, hWeven⟩ :=
      not_S37_and_not_Sur6_exists_parity_witness X_T P₀ hX0_sub_P0 hcanP0 hnotS37 h6
    refine ⟨W, ?_, ?_, fun S hS => ?_⟩
    · rw [inter_W_restrict_P hP0_sub hWP0]; exact hWodd
    · rw [inter_W_restrict_B hWP0]; exact hWeven _ hL_S37 Finset.inter_subset_right rfl
    · rw [inter_W_restrict_B hWP0]; exact hWeven _ (hR_S37 S hS) Finset.inter_subset_right rfl

private lemma inv12_blockSwap_open {U : Type} [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph (Fin 11) U} (hdir : G.dir = l12Dir)
    {K : Type} [Fintype K] [DecidableEq K]
    {X_T P_T F_A F_W I_A I_W : Finset (Fin 11)} {F I : K → Finset (Fin 11)}
    (hpart : F_A ∪ Finset.univ.biUnion F ∪ F_W = P_T)
    (hI_part : I_A ∪ Finset.univ.biUnion I ∪ I_W = P_T \ X_T)
    (hIA_I : ∀ i, Disjoint I_A (I i)) (hIA_IW : Disjoint I_A I_W)
    (hI_I : ∀ i j, i ≠ j → Disjoint (I i) (I j)) (hI_IW : ∀ i, Disjoint (I i) I_W)
    (hdep_A : (F_A ∪ paSet G F_A) ∩ (P_T \ X_T) ⊆ I_A)
    (hdep_F : ∀ i, (F i ∪ paSet G (F i)) ∩ (P_T \ X_T) ⊆ I_A ∪ I i)
    (hdep_W : (F_W ∪ paSet G F_W) ∩ (P_T \ X_T) ⊆ Finset.univ.biUnion I ∪ I_W) :
    openIdx11 X_T P_T (F_A ∪ Finset.univ.biUnion F) ⊆ (F_A ∪ Finset.univ.biUnion F) \ I_A ∧
    (∀ S : Finset K, openIdx11 X_T P_T (S.biUnion F ∪ F_W) ⊆ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) := by
  have hmem_pa : ∀ {B : Finset (Fin 11)} {u w : Fin 11}, w ∈ B → l12Dir u w → u ∈ paSet G B := fun {_ _ w} hw huv => by
    simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨w, hw, hdir ▸ huv⟩
  have hIA_M : I_A ⊆ P_T \ X_T := fun v hv => hI_part ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hv)
  have hI_M : ∀ i, I i ⊆ P_T \ X_T := fun i v hv => hI_part ▸ Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩))
  have hIW_M : I_W ⊆ P_T \ X_T := fun v hv => hI_part ▸ Finset.mem_union_right _ hv
  constructor
  · intro v hv
    simp only [openIdx11, Finset.mem_filter, Finset.mem_sdiff] at hv
    refine Finset.mem_sdiff.mpr ⟨hv.1, fun hvIA => ?_⟩
    rcases hv.2 with hvX | ⟨w, ⟨hwP, hwNot⟩, hvw⟩
    · exact (Finset.mem_sdiff.mp (hIA_M hvIA)).2 hvX
    · have hwFW : w ∈ F_W := (Finset.mem_union.mp (hpart.symm ▸ hwP)).resolve_left hwNot
      have hvdep := hdep_W (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (hmem_pa hwFW hvw), hIA_M hvIA⟩)
      rcases Finset.mem_union.mp hvdep with hvI | hvIW
      · rcases Finset.mem_biUnion.mp hvI with ⟨i, _, hvi⟩; exact Finset.disjoint_left.mp (hIA_I i) hvIA hvi
      · exact Finset.disjoint_left.mp hIA_IW hvIA hvIW
  · intro S v hv
    simp only [openIdx11, Finset.mem_filter, Finset.mem_sdiff] at hv
    refine Finset.mem_sdiff.mpr ⟨hv.1, fun hvI => ?_⟩
    have hvM : v ∈ P_T \ X_T := (Finset.mem_union.mp hvI).elim
      (fun h => by rcases Finset.mem_biUnion.mp h with ⟨i, _, hvi⟩; exact hI_M i hvi) (fun h => hIW_M h)
    rcases hv.2 with hvX | ⟨w, ⟨hwP, hwNot⟩, hvw⟩
    · exact (Finset.mem_sdiff.mp hvM).2 hvX
    · have hwNotFW : w ∉ F_W := fun h => hwNot (Finset.mem_union_right _ h)
      rcases Finset.mem_union.mp ((Finset.mem_union.mp (hpart.symm ▸ hwP)).resolve_right hwNotFW) with hwFA | hwF
      · have hvIA : v ∈ I_A := hdep_A (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (hmem_pa hwFA hvw), hvM⟩)
        rcases Finset.mem_union.mp hvI with h | h
        · rcases Finset.mem_biUnion.mp h with ⟨i, _, hvi⟩; exact Finset.disjoint_left.mp (hIA_I i) hvIA hvi
        · exact Finset.disjoint_left.mp hIA_IW hvIA h
      · rcases Finset.mem_biUnion.mp hwF with ⟨j, _, hwj⟩
        have hjNotS : j ∉ S := fun hjS => hwNot (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, hjS, hwj⟩))
        have hvdep := hdep_F j (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (hmem_pa hwj hvw), hvM⟩)
        rcases Finset.mem_union.mp hvdep with hvIA | hvIj
        · rcases Finset.mem_union.mp hvI with h | h
          · rcases Finset.mem_biUnion.mp h with ⟨i, _, hvi⟩; exact Finset.disjoint_left.mp (hIA_I i) hvIA hvi
          · exact Finset.disjoint_left.mp hIA_IW hvIA h
        · rcases Finset.mem_union.mp hvI with h | h
          · rcases Finset.mem_biUnion.mp h with ⟨i, hiS, hvi⟩
            have hij : i ≠ j := fun heq => hjNotS (heq ▸ hiS)
            exact Finset.disjoint_left.mp (hI_I i j hij) hvi hvIj
          · exact Finset.disjoint_right.mp (hI_IW j) h hvIj

private lemma inv12_tnMultiSplitLFS {U : Type} [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph (Fin 11) U} (hdir : G.dir = l12Dir)
    {K : Type} [Fintype K] [DecidableEq K]
    {X_T P_T F_A F_W I_A I_W : Finset (Fin 11)} {F I D_anc : K → Finset (Fin 11)}
    (J : Finset K) (ℱ : Finset (Finset K))
    (hXT : X_T ⊆ P_T) (hpart : F_A ∪ Finset.univ.biUnion F ∪ F_W = P_T)
    (hAF : ∀ i, Disjoint F_A (F i)) (hAW : Disjoint F_A F_W)
    (hFF : ∀ i j, i ≠ j → Disjoint (F i) (F j)) (hFW : ∀ i, Disjoint (F i) F_W)
    (hI_part : I_A ∪ Finset.univ.biUnion I ∪ I_W = P_T \ X_T)
    (hIA_I : ∀ i, Disjoint I_A (I i)) (hIA_IW : Disjoint I_A I_W)
    (hI_I : ∀ i j, i ≠ j → Disjoint (I i) (I j)) (hI_IW : ∀ i, Disjoint (I i) I_W)
    (hD_sub : ∀ i, D_anc i ⊆ I_A)
    (hdep_A : (F_A ∪ paSet G F_A) ∩ (P_T \ X_T) ⊆ I_A)
    (hdep_F : ∀ i, (F i ∪ paSet G (F i)) ∩ (P_T \ X_T) ⊆ D_anc i ∪ I i)
    (hdep_W : (F_W ∪ paSet G F_W) ∩ (P_T \ X_T) ⊆ Finset.univ.biUnion I ∪ I_W)
    (hL : Inv12 ((F_A ∪ Finset.univ.biUnion F) \ I_A) (F_A ∪ Finset.univ.biUnion F))
    (hR : ∀ S ∈ ℱ, Inv12 ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) (S.biUnion F ∪ F_W))
    (hpath : MultiSplitLFSPath D_anc J ℱ) : Inv12 X_T P_T := by
  by_contra hnotInv
  have hdep_F' : ∀ i, (F i ∪ paSet G (F i)) ∩ (P_T \ X_T) ⊆ I_A ∪ I i := fun i =>
    (hdep_F i).trans (Finset.union_subset_union_left (hD_sub i))
  have ⟨hopenL, hopenR⟩ := inv12_blockSwap_open hdir hpart hI_part hIA_I hIA_IW hI_I hI_IW hdep_A hdep_F' hdep_W
  have hPL_sub : F_A ∪ Finset.univ.biUnion F ⊆ P_T := hpart ▸ Finset.subset_union_left
  have hPR_sub : ∀ S : Finset K, S.biUnion F ∪ F_W ⊆ P_T := fun S v hv => by
    rw [← hpart]; rcases Finset.mem_union.mp hv with h | h
    · rcases Finset.mem_biUnion.mp h with ⟨i, _, hvi⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvi⟩))
    · exact Finset.mem_union_right _ h
  obtain ⟨W, hWodd, hWL, hWR⟩ := inv12_blockSwap_core hXT hpart hAF hAW hFF hFW
    (inv12_canon_sub_S37 hXT hPL_sub Finset.sdiff_subset hopenL hL)
    (fun S hS => inv12_canon_sub_S37 hXT (hPR_sub S) Finset.sdiff_subset (hopenR S) (hR S hS))
    hnotInv
  refine not_multiSplitLFS_of_parity (F_A ∩ W).card (F_W ∩ W).card (fun i => (F i ∩ W).card) ?_ (fun S hS => ?_) ?_ hpath
  · rw [card_inter_left_prem hAF hFF Finset.univ W]; exact hWL
  · rw [card_inter_right_prem hFF hFW S W]; exact hWR S hS
  · rw [card_inter_three_part hpart hAF hAW hFF hFW W]; exact hWodd

private lemma inv12_tnDynBlockOpSwap {U : Type} [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph (Fin 11) U} (hdir : G.dir = l12Dir)
    {K : Type} [Fintype K] [DecidableEq K]
    {X_T P_T F_A F_W I_A I_W : Finset (Fin 11)} {F I : K → Finset (Fin 11)}
    (ℱ : Finset (Finset K))
    (hXT : X_T ⊆ P_T) (hpart : F_A ∪ Finset.univ.biUnion F ∪ F_W = P_T)
    (hAF : ∀ i, Disjoint F_A (F i)) (hAW : Disjoint F_A F_W)
    (hFF : ∀ i j, i ≠ j → Disjoint (F i) (F j)) (hFW : ∀ i, Disjoint (F i) F_W)
    (hI_part : I_A ∪ Finset.univ.biUnion I ∪ I_W = P_T \ X_T)
    (hIA_I : ∀ i, Disjoint I_A (I i)) (hIA_IW : Disjoint I_A I_W)
    (hI_I : ∀ i j, i ≠ j → Disjoint (I i) (I j)) (hI_IW : ∀ i, Disjoint (I i) I_W)
    (hdep_A : (F_A ∪ paSet G F_A) ∩ (P_T \ X_T) ⊆ I_A)
    (hdep_F : ∀ i, (F i ∪ paSet G (F i)) ∩ (P_T \ X_T) ⊆ I_A ∪ I i)
    (hdep_W : (F_W ∪ paSet G F_W) ∩ (P_T \ X_T) ⊆ Finset.univ.biUnion I ∪ I_W)
    (hL : Inv12 ((F_A ∪ Finset.univ.biUnion F) \ I_A) (F_A ∪ Finset.univ.biUnion F))
    (hR : ∀ S ∈ ℱ, Inv12 ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) (S.biUnion F ∪ F_W))
    (hpath : Relation.ReflTransGen (DynBlockOpSwapStep ℱ)
      ⟨false, false, fun _ => false, []⟩ ⟨true, true, fun _ => true, []⟩) : Inv12 X_T P_T := by
  by_contra hnotInv
  have ⟨hopenL, hopenR⟩ := inv12_blockSwap_open hdir hpart hI_part hIA_I hIA_IW hI_I hI_IW hdep_A hdep_F hdep_W
  have hPL_sub : F_A ∪ Finset.univ.biUnion F ⊆ P_T := hpart ▸ Finset.subset_union_left
  have hPR_sub : ∀ S : Finset K, S.biUnion F ∪ F_W ⊆ P_T := fun S v hv => by
    rw [← hpart]; rcases Finset.mem_union.mp hv with h | h
    · rcases Finset.mem_biUnion.mp h with ⟨i, _, hvi⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvi⟩))
    · exact Finset.mem_union_right _ h
  obtain ⟨W, hWodd, hWL, hWR⟩ := inv12_blockSwap_core hXT hpart hAF hAW hFF hFW
    (inv12_canon_sub_S37 hXT hPL_sub Finset.sdiff_subset hopenL hL)
    (fun S hS => inv12_canon_sub_S37 hXT (hPR_sub S) Finset.sdiff_subset (hopenR S) (hR S hS))
    hnotInv
  refine not_dynBlockOpSwap_of_parity (F_A ∩ W).card (F_W ∩ W).card (fun i => (F i ∩ W).card) ?_ (fun S hS => ?_) ?_ hpath
  · rw [card_inter_left_prem hAF hFF Finset.univ W]; exact hWL
  · rw [card_inter_right_prem hFF hFW S W]; exact hWR S hS
  · rw [card_inter_three_part hpart hAF hAW hFF hFW W]; exact hWodd

/-- Helper: verify the 4 parent-dependency laws & `openIdx11 ⊆ X_B` for Level-11 `tnTwoSidedForkOpSwap`
(which also covers Level-10 `tnTwoSidedOpSwap` at `par = id`!). -/
private lemma inv12_twoSidedFork_deps {U : Type} [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph (Fin 11) U} (hdir : G.dir = l12Dir)
    {K L : Type} [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
    {X_T P_T F_K F_E I_K I_E : Finset (Fin 11)}
    {I_x : L → Finset (Fin 11)} {F_B I_B I_y : K → Finset (Fin 11)}
    (par : K → L)
    (hpart : F_K ∪ Finset.univ.biUnion F_B ∪ F_E = P_T)
    (hKB : ∀ i, Disjoint F_K (F_B i)) (hKE : Disjoint F_K F_E)
    (hBB : ∀ i j, i ≠ j → Disjoint (F_B i) (F_B j)) (hBE : ∀ i, Disjoint (F_B i) F_E)
    (hI_part : I_K ∪ Finset.univ.biUnion I_x ∪ Finset.univ.biUnion I_B ∪ Finset.univ.biUnion I_y ∪ I_E = P_T \ X_T)
    (hIK_Ix : ∀ r, Disjoint I_K (I_x r)) (hIK_IB : ∀ i, Disjoint I_K (I_B i))
    (hIK_Iy : ∀ i, Disjoint I_K (I_y i)) (hIK_IE : Disjoint I_K I_E)
    (hIx_Ix : ∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (I_x r₁) (I_x r₂))
    (hIx_IB : ∀ r j, Disjoint (I_x r) (I_B j)) (hIx_Iy : ∀ r j, Disjoint (I_x r) (I_y j))
    (hIx_IE : ∀ r, Disjoint (I_x r) I_E)
    (hIB_IB : ∀ i j, i ≠ j → Disjoint (I_B i) (I_B j))
    (hIB_Iy : ∀ i j, Disjoint (I_B i) (I_y j)) (hIB_IE : ∀ i, Disjoint (I_B i) I_E)
    (hIy_Iy : ∀ i j, i ≠ j → Disjoint (I_y i) (I_y j)) (hIy_IE : ∀ i, Disjoint (I_y i) I_E)
    (hIK_sub : I_K ⊆ F_K) (hIx_sub : ∀ r, I_x r ⊆ F_K)
    (hIB_sub : ∀ i, I_B i ⊆ F_B i) (hIy_sub : ∀ i, I_y i ⊆ F_B i) (hIE_sub : I_E ⊆ F_E)
    (hdep_K : (F_K ∪ paSet G F_K) ∩ (P_T \ X_T) ⊆ I_K ∪ Finset.univ.biUnion I_x)
    (hdep_B : ∀ i, (F_B i ∪ paSet G (F_B i)) ∩ (P_T \ X_T) ⊆ I_x (par i) ∪ I_B i ∪ I_y i)
    (hdep_E : (F_E ∪ paSet G F_E) ∩ (P_T \ X_T) ⊆ Finset.univ.biUnion I_y ∪ I_E) :
    (∀ u w, u ∈ P_T \ X_T → w ∈ F_K → l12Dir u w → u ∈ F_K) ∧
    (∀ u w, u ∈ F_E → u ∈ P_T \ X_T → w ∈ P_T → l12Dir u w → w ∈ F_E) ∧
    (∀ u w, u ∈ F_K → u ∈ P_T \ X_T → w ∈ F_E → ¬ l12Dir u w) ∧
    (∀ i j u w, u ∈ F_B i → u ∈ P_T \ X_T → w ∈ F_B j → l12Dir u w → i = j) ∧
    (∀ T : Finset L, openIdx11 X_T P_T (F_K ∪ (wiresOf par T).biUnion F_B) ⊆
      (F_K ∪ (wiresOf par T).biUnion F_B) \ (I_K ∪ T.biUnion I_x ∪ (wiresOf par T).biUnion I_B)) ∧
    (∀ S : Finset K, openIdx11 X_T P_T (S.biUnion F_B ∪ F_E) ⊆
      (S.biUnion F_B ∪ F_E) \ (S.biUnion I_B ∪ S.biUnion I_y ∪ I_E)) := by
  have hmem_pa : ∀ {B : Finset (Fin 11)} {u w : Fin 11}, w ∈ B → l12Dir u w → u ∈ paSet G B := fun {_ _ w} hw huv => by
    simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨w, hw, hdir ▸ huv⟩
  have hFK_up : ∀ u w, u ∈ P_T \ X_T → w ∈ F_K → l12Dir u w → u ∈ F_K := fun u w huM hwK huv => by
    have h := hdep_K (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (hmem_pa hwK huv), huM⟩)
    rcases Finset.mem_union.mp h with hK | hIx
    · exact hIK_sub hK
    · rcases Finset.mem_biUnion.mp hIx with ⟨r, _, hr⟩; exact hIx_sub r hr
  have hFE_dn : ∀ u w, u ∈ F_E → u ∈ P_T \ X_T → w ∈ P_T → l12Dir u w → w ∈ F_E := fun u w huE huM hwP huv => by
    rcases Finset.mem_union.mp (hpart.symm ▸ hwP) with hwKB | hwE
    · exfalso; rcases Finset.mem_union.mp hwKB with hwK | hwB
      · exact Finset.disjoint_left.mp hKE (hFK_up u w huM hwK huv) huE
      · rcases Finset.mem_biUnion.mp hwB with ⟨i, _, hwi⟩
        have h := hdep_B i (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (hmem_pa hwi huv), huM⟩)
        rcases Finset.mem_union.mp h with h1 | hIy
        · rcases Finset.mem_union.mp h1 with hIx | hIB
          · exact Finset.disjoint_left.mp hKE (hIx_sub _ hIx) huE
          · exact Finset.disjoint_left.mp (hBE i) (hIB_sub i hIB) huE
        · exact Finset.disjoint_left.mp (hBE i) (hIy_sub i hIy) huE
    · exact hwE
  have hno_KE : ∀ u w, u ∈ F_K → u ∈ P_T \ X_T → w ∈ F_E → ¬ l12Dir u w := fun u w huK huM hwE huv => by
    have h := hdep_E (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (hmem_pa hwE huv), huM⟩)
    rcases Finset.mem_union.mp h with hIy | hIE
    · rcases Finset.mem_biUnion.mp hIy with ⟨i, _, hi⟩
      exact Finset.disjoint_left.mp (hKB i) huK (hIy_sub i hi)
    · exact Finset.disjoint_left.mp hKE huK (hIE_sub hIE)
  have hFB_same : ∀ i j u w, u ∈ F_B i → u ∈ P_T \ X_T → w ∈ F_B j → l12Dir u w → i = j := fun i j u w hui huM hwj huv => by
    have h := hdep_B j (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (hmem_pa hwj huv), huM⟩)
    have huj : u ∈ F_B j := by
      rcases Finset.mem_union.mp h with h1 | hIy
      · rcases Finset.mem_union.mp h1 with hIx | hIB
        · exact False.elim (Finset.disjoint_left.mp (hKB i) (hIx_sub _ hIx) hui)
        · exact hIB_sub j hIB
      · exact hIy_sub j hIy
    by_contra hne; exact Finset.disjoint_left.mp (hBB i j hne) hui huj
  have hIK_M : I_K ⊆ P_T \ X_T := fun v hv => hI_part ▸ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv)))
  have hIx_M : ∀ r, I_x r ⊆ P_T \ X_T := fun r v hv => hI_part ▸ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hv⟩))))
  have hIB_M : ∀ i, I_B i ⊆ P_T \ X_T := fun i v hv => hI_part ▸ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩)))
  have hIy_M : ∀ i, I_y i ⊆ P_T \ X_T := fun i v hv => hI_part ▸ Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩))
  have hIE_M : I_E ⊆ P_T \ X_T := fun v hv => hI_part ▸ Finset.mem_union_right _ hv
  refine ⟨hFK_up, hFE_dn, hno_KE, hFB_same, fun T v hv => ?_, fun S v hv => ?_⟩
  · simp only [openIdx11, Finset.mem_filter, Finset.mem_sdiff] at hv
    refine Finset.mem_sdiff.mpr ⟨hv.1, fun hvI => ?_⟩
    have hvM : v ∈ P_T \ X_T := by
      rcases Finset.mem_union.mp hvI with h1 | hIB
      · rcases Finset.mem_union.mp h1 with hIK | hIx
        · exact hIK_M hIK
        · rcases Finset.mem_biUnion.mp hIx with ⟨r, _, hr⟩; exact hIx_M r hr
      · rcases Finset.mem_biUnion.mp hIB with ⟨i, _, hi⟩; exact hIB_M i hi
    rcases hv.2 with hvX | ⟨w, ⟨hwP, hwNot⟩, hvw⟩
    · exact (Finset.mem_sdiff.mp hvM).2 hvX
    · rcases Finset.mem_union.mp (hpart.symm ▸ hwP) with hwKB | hwE
      · have hwNotK : w ∉ F_K := fun h => hwNot (Finset.mem_union_left _ h)
        rcases (Finset.mem_union.mp hwKB).resolve_left hwNotK |> Finset.mem_biUnion.mp with ⟨j, _, hwj⟩
        have hjNotW : j ∉ wiresOf par T := fun h => hwNot (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, h, hwj⟩))
        have hparNotT : par j ∉ T := fun h => hjNotW (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        have hdep := hdep_B j (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (hmem_pa hwj hvw), hvM⟩)
        rcases Finset.mem_union.mp hvI with h1 | hIB
        · rcases Finset.mem_union.mp h1 with hIK | hIx
          · rcases Finset.mem_union.mp hdep with h2 | hIy
            · rcases Finset.mem_union.mp h2 with hIx' | hIB'
              · exact Finset.disjoint_left.mp (hIK_Ix _) hIK hIx'
              · exact Finset.disjoint_left.mp (hIK_IB j) hIK hIB'
            · exact Finset.disjoint_left.mp (hIK_Iy j) hIK hIy
          · rcases Finset.mem_biUnion.mp hIx with ⟨r, hrT, hvr⟩
            rcases Finset.mem_union.mp hdep with h2 | hIy
            · rcases Finset.mem_union.mp h2 with hIx' | hIB'
              · have hne : r ≠ par j := fun heq => hparNotT (heq ▸ hrT)
                exact Finset.disjoint_left.mp (hIx_Ix r (par j) hne) hvr hIx'
              · exact Finset.disjoint_left.mp (hIx_IB r j) hvr hIB'
            · exact Finset.disjoint_left.mp (hIx_Iy r j) hvr hIy
        · rcases Finset.mem_biUnion.mp hIB with ⟨i, hiW, hvi⟩
          have hij : i ≠ j := fun heq => hjNotW (heq ▸ hiW)
          rcases Finset.mem_union.mp hdep with h2 | hIy
          · rcases Finset.mem_union.mp h2 with hIx' | hIB'
            · exact Finset.disjoint_right.mp (hIx_IB (par j) i) hvi hIx'
            · exact Finset.disjoint_left.mp (hIB_IB i j hij) hvi hIB'
          · exact Finset.disjoint_left.mp (hIB_Iy i j) hvi hIy
      · have hdep := hdep_E (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (hmem_pa hwE hvw), hvM⟩)
        rcases Finset.mem_union.mp hvI with h1 | hIB
        · rcases Finset.mem_union.mp h1 with hIK | hIx
          · rcases Finset.mem_union.mp hdep with hIy | hIE
            · rcases Finset.mem_biUnion.mp hIy with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hIK_Iy i) hIK hi
            · exact Finset.disjoint_left.mp hIK_IE hIK hIE
          · rcases Finset.mem_biUnion.mp hIx with ⟨r, _, hvr⟩
            rcases Finset.mem_union.mp hdep with hIy | hIE
            · rcases Finset.mem_biUnion.mp hIy with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hIx_Iy r i) hvr hi
            · exact Finset.disjoint_left.mp (hIx_IE r) hvr hIE
        · rcases Finset.mem_biUnion.mp hIB with ⟨i, _, hvi⟩
          rcases Finset.mem_union.mp hdep with hIy | hIE
          · rcases Finset.mem_biUnion.mp hIy with ⟨j, _, hj⟩; exact Finset.disjoint_left.mp (hIB_Iy i j) hvi hj
          · exact Finset.disjoint_left.mp (hIB_IE i) hvi hIE
  · simp only [openIdx11, Finset.mem_filter, Finset.mem_sdiff] at hv
    refine Finset.mem_sdiff.mpr ⟨hv.1, fun hvI => ?_⟩
    have hvM : v ∈ P_T \ X_T := by
      rcases Finset.mem_union.mp hvI with h1 | hIE
      · rcases Finset.mem_union.mp h1 with hIB | hIy
        · rcases Finset.mem_biUnion.mp hIB with ⟨i, _, hi⟩; exact hIB_M i hi
        · rcases Finset.mem_biUnion.mp hIy with ⟨i, _, hi⟩; exact hIy_M i hi
      · exact hIE_M hIE
    rcases hv.2 with hvX | ⟨w, ⟨hwP, hwNot⟩, hvw⟩
    · exact (Finset.mem_sdiff.mp hvM).2 hvX
    · have hwNotE : w ∉ F_E := fun h => hwNot (Finset.mem_union_right _ h)
      rcases Finset.mem_union.mp ((Finset.mem_union.mp (hpart.symm ▸ hwP)).resolve_right hwNotE) with hwK | hwB
      · have hvK := hFK_up v w hvM hwK hvw
        rcases Finset.mem_union.mp hvI with h1 | hIE
        · rcases Finset.mem_union.mp h1 with hIB | hIy
          · rcases Finset.mem_biUnion.mp hIB with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hKB i) hvK (hIB_sub i hi)
          · rcases Finset.mem_biUnion.mp hIy with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hKB i) hvK (hIy_sub i hi)
        · exact Finset.disjoint_left.mp hKE hvK (hIE_sub hIE)
      · rcases Finset.mem_biUnion.mp hwB with ⟨j, _, hwj⟩
        have hjNotS : j ∉ S := fun h => hwNot (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, h, hwj⟩))
        have hdep := hdep_B j (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (hmem_pa hwj hvw), hvM⟩)
        rcases Finset.mem_union.mp hvI with h1 | hIE
        · rcases Finset.mem_union.mp h1 with hIB | hIy
          · rcases Finset.mem_biUnion.mp hIB with ⟨i, hiS, hvi⟩
            have hij : i ≠ j := fun heq => hjNotS (heq ▸ hiS)
            rcases Finset.mem_union.mp hdep with h2 | hIy'
            · rcases Finset.mem_union.mp h2 with hIx' | hIB'
              · exact Finset.disjoint_right.mp (hIx_IB (par j) i) hvi hIx'
              · exact Finset.disjoint_left.mp (hIB_IB i j hij) hvi hIB'
            · exact Finset.disjoint_left.mp (hIB_Iy i j) hvi hIy'
          · rcases Finset.mem_biUnion.mp hIy with ⟨i, hiS, hvi⟩
            have hij : i ≠ j := fun heq => hjNotS (heq ▸ hiS)
            rcases Finset.mem_union.mp hdep with h2 | hIy'
            · rcases Finset.mem_union.mp h2 with hIx' | hIB'
              · exact Finset.disjoint_right.mp (hIx_Iy (par j) i) hvi hIx'
              · exact Finset.disjoint_right.mp (hIB_Iy j i) hvi hIB'
            · exact Finset.disjoint_left.mp (hIy_Iy i j hij) hvi hIy'
        · rcases Finset.mem_union.mp hdep with h2 | hIy'
          · rcases Finset.mem_union.mp h2 with hIx' | hIB'
            · exact Finset.disjoint_right.mp (hIx_IE (par j)) hIE hIx'
            · exact Finset.disjoint_right.mp (hIB_IE j) hIE hIB'
          · exact Finset.disjoint_right.mp (hIy_IE j) hIE hIy'

private lemma inv12_tnTwoSidedOpSwap {U : Type} [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph (Fin 11) U} (hdir : G.dir = l12Dir)
    {K : Type} [Fintype K] [DecidableEq K]
    {X_T P_T F_K F_E I_K I_E : Finset (Fin 11)}
    {F_B I_x I_B I_y : K → Finset (Fin 11)}
    (𝒢 ℱ : Finset (Finset K))
    (hXT : X_T ⊆ P_T) (hpart : F_K ∪ Finset.univ.biUnion F_B ∪ F_E = P_T)
    (hKB : ∀ i, Disjoint F_K (F_B i)) (hKE : Disjoint F_K F_E)
    (hBB : ∀ i j, i ≠ j → Disjoint (F_B i) (F_B j)) (hBE : ∀ i, Disjoint (F_B i) F_E)
    (hI_part : I_K ∪ Finset.univ.biUnion I_x ∪ Finset.univ.biUnion I_B ∪ Finset.univ.biUnion I_y ∪ I_E = P_T \ X_T)
    (hIK_Ix : ∀ i, Disjoint I_K (I_x i)) (hIK_IB : ∀ i, Disjoint I_K (I_B i))
    (hIK_Iy : ∀ i, Disjoint I_K (I_y i)) (hIK_IE : Disjoint I_K I_E)
    (hIx_Ix : ∀ i j, i ≠ j → Disjoint (I_x i) (I_x j))
    (hIx_IB : ∀ i j, Disjoint (I_x i) (I_B j)) (hIx_Iy : ∀ i j, Disjoint (I_x i) (I_y j))
    (hIx_IE : ∀ i, Disjoint (I_x i) I_E)
    (hIB_IB : ∀ i j, i ≠ j → Disjoint (I_B i) (I_B j))
    (hIB_Iy : ∀ i j, Disjoint (I_B i) (I_y j)) (hIB_IE : ∀ i, Disjoint (I_B i) I_E)
    (hIy_Iy : ∀ i j, i ≠ j → Disjoint (I_y i) (I_y j)) (hIy_IE : ∀ i, Disjoint (I_y i) I_E)
    (hIK_sub : I_K ⊆ F_K) (hIx_sub : ∀ i, I_x i ⊆ F_K)
    (hIB_sub : ∀ i, I_B i ⊆ F_B i) (hIy_sub : ∀ i, I_y i ⊆ F_B i) (hIE_sub : I_E ⊆ F_E)
    (hdep_K : (F_K ∪ paSet G F_K) ∩ (P_T \ X_T) ⊆ I_K ∪ Finset.univ.biUnion I_x)
    (hdep_B : ∀ i, (F_B i ∪ paSet G (F_B i)) ∩ (P_T \ X_T) ⊆ I_x i ∪ I_B i ∪ I_y i)
    (hdep_E : (F_E ∪ paSet G F_E) ∩ (P_T \ X_T) ⊆ Finset.univ.biUnion I_y ∪ I_E)
    (hY : ∀ T ∈ 𝒢, Inv12 ((F_K ∪ T.biUnion F_B) \ (I_K ∪ T.biUnion I_x ∪ T.biUnion I_B)) (F_K ∪ T.biUnion F_B))
    (hX : ∀ S ∈ ℱ, Inv12 ((S.biUnion F_B ∪ F_E) \ (S.biUnion I_B ∪ S.biUnion I_y ∪ I_E)) (S.biUnion F_B ∪ F_E))
    (hpath : Relation.ReflTransGen (TwoSidedOpSwapStep 𝒢 ℱ)
      ⟨false, false, fun _ => .f0⟩ ⟨true, true, fun _ => .f1⟩) : Inv12 X_T P_T := by
  by_contra hnotInv
  have hdeps := inv12_twoSidedFork_deps hdir (par := id) hpart hKB hKE hBB hBE hI_part
    hIK_Ix hIK_IB hIK_Iy hIK_IE hIx_Ix hIx_IB hIx_Iy hIx_IE hIB_IB hIB_Iy hIB_IE hIy_Iy hIy_IE
    hIK_sub hIx_sub hIB_sub hIy_sub hIE_sub hdep_K hdep_B hdep_E
  have hwires_id : ∀ T : Finset K, wiresOf id T = T := fun T => by ext i; simp [wiresOf]
  have hPY_sub : ∀ T : Finset K, F_K ∪ T.biUnion F_B ⊆ P_T := fun T v hv => by
    rw [← hpart]; rcases Finset.mem_union.mp hv with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · rcases Finset.mem_biUnion.mp h with ⟨i, _, hvi⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvi⟩))
  have hPX_sub : ∀ S : Finset K, S.biUnion F_B ∪ F_E ⊆ P_T := fun S v hv => by
    rw [← hpart]; rcases Finset.mem_union.mp hv with h | h
    · rcases Finset.mem_biUnion.mp h with ⟨i, _, hvi⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvi⟩))
    · exact Finset.mem_union_right _ h
  obtain ⟨W, hWodd, hWY, hWX⟩ := inv12_twoSided_core (Ys := 𝒢) (Xs := ℱ)
    hXT hpart hKB hKE hBB hBE hdeps.1 hdeps.2.1 hdeps.2.2.1 hdeps.2.2.2.1
    (fun T hT => inv12_canon_sub_S37 hXT (hPY_sub T) Finset.sdiff_subset (by simpa [hwires_id] using hdeps.2.2.2.2.1 T) (hY T hT))
    (fun S hS => inv12_canon_sub_S37 hXT (hPX_sub S) Finset.sdiff_subset (hdeps.2.2.2.2.2 S) (hX S hS))
    hnotInv
  refine not_twoSidedOpSwap_of_parity_nat (F_K ∩ W).card (F_E ∩ W).card (fun i => (F_B i ∩ W).card)
    (fun T hT => ?_) (fun S hS => ?_) ?_ hpath
  · rw [card_inter_left_prem hKB hBB T W]; exact hWY T hT
  · rw [card_inter_right_prem hBB hBE S W]; exact hWX S hS
  · rw [card_inter_three_part hpart hKB hKE hBB hBE W]; exact hWodd

private lemma inv12_tnTwoSidedForkOpSwap {U : Type} [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph (Fin 11) U} (hdir : G.dir = l12Dir)
    {K L : Type} [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
    {X_T P_T F_K F_E I_K I_E : Finset (Fin 11)}
    {I_x : L → Finset (Fin 11)} {F_B I_B I_y : K → Finset (Fin 11)}
    (par : K → L) (𝒢 : Finset (Finset L)) (ℱ : Finset (Finset K))
    (hXT : X_T ⊆ P_T) (hpart : F_K ∪ Finset.univ.biUnion F_B ∪ F_E = P_T)
    (hKB : ∀ i, Disjoint F_K (F_B i)) (hKE : Disjoint F_K F_E)
    (hBB : ∀ i j, i ≠ j → Disjoint (F_B i) (F_B j)) (hBE : ∀ i, Disjoint (F_B i) F_E)
    (hI_part : I_K ∪ Finset.univ.biUnion I_x ∪ Finset.univ.biUnion I_B ∪ Finset.univ.biUnion I_y ∪ I_E = P_T \ X_T)
    (hIK_Ix : ∀ r, Disjoint I_K (I_x r)) (hIK_IB : ∀ i, Disjoint I_K (I_B i))
    (hIK_Iy : ∀ i, Disjoint I_K (I_y i)) (hIK_IE : Disjoint I_K I_E)
    (hIx_Ix : ∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (I_x r₁) (I_x r₂))
    (hIx_IB : ∀ r j, Disjoint (I_x r) (I_B j)) (hIx_Iy : ∀ r j, Disjoint (I_x r) (I_y j))
    (hIx_IE : ∀ r, Disjoint (I_x r) I_E)
    (hIB_IB : ∀ i j, i ≠ j → Disjoint (I_B i) (I_B j))
    (hIB_Iy : ∀ i j, Disjoint (I_B i) (I_y j)) (hIB_IE : ∀ i, Disjoint (I_B i) I_E)
    (hIy_Iy : ∀ i j, i ≠ j → Disjoint (I_y i) (I_y j)) (hIy_IE : ∀ i, Disjoint (I_y i) I_E)
    (hIK_sub : I_K ⊆ F_K) (hIx_sub : ∀ r, I_x r ⊆ F_K)
    (hIB_sub : ∀ i, I_B i ⊆ F_B i) (hIy_sub : ∀ i, I_y i ⊆ F_B i) (hIE_sub : I_E ⊆ F_E)
    (hdep_K : (F_K ∪ paSet G F_K) ∩ (P_T \ X_T) ⊆ I_K ∪ Finset.univ.biUnion I_x)
    (hdep_B : ∀ i, (F_B i ∪ paSet G (F_B i)) ∩ (P_T \ X_T) ⊆ I_x (par i) ∪ I_B i ∪ I_y i)
    (hdep_E : (F_E ∪ paSet G F_E) ∩ (P_T \ X_T) ⊆ Finset.univ.biUnion I_y ∪ I_E)
    (hY : ∀ T ∈ 𝒢, Inv12 ((F_K ∪ (wiresOf par T).biUnion F_B) \ (I_K ∪ T.biUnion I_x ∪ (wiresOf par T).biUnion I_B))
      (F_K ∪ (wiresOf par T).biUnion F_B))
    (hX : ∀ S ∈ ℱ, Inv12 ((S.biUnion F_B ∪ F_E) \ (S.biUnion I_B ∪ S.biUnion I_y ∪ I_E))
      (S.biUnion F_B ∪ F_E))
    (hpath : Relation.ReflTransGen (TwoSidedForkOpSwapStep par 𝒢 ℱ)
      ⟨false, false, fun _ => .f0⟩ ⟨true, true, fun _ => .f1⟩) : Inv12 X_T P_T := by
  by_contra hnotInv
  have hdeps := inv12_twoSidedFork_deps hdir par hpart hKB hKE hBB hBE hI_part
    hIK_Ix hIK_IB hIK_Iy hIK_IE hIx_Ix hIx_IB hIx_Iy hIx_IE hIB_IB hIB_Iy hIB_IE hIy_Iy hIy_IE
    hIK_sub hIx_sub hIB_sub hIy_sub hIE_sub hdep_K hdep_B hdep_E
  have hPY_sub : ∀ W : Finset K, F_K ∪ W.biUnion F_B ⊆ P_T := fun W v hv => by
    rw [← hpart]; rcases Finset.mem_union.mp hv with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · rcases Finset.mem_biUnion.mp h with ⟨i, _, hvi⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvi⟩))
  have hPX_sub : ∀ S : Finset K, S.biUnion F_B ∪ F_E ⊆ P_T := fun S v hv => by
    rw [← hpart]; rcases Finset.mem_union.mp hv with h | h
    · rcases Finset.mem_biUnion.mp h with ⟨i, _, hvi⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvi⟩))
    · exact Finset.mem_union_right _ h
  let Ys : Finset (Finset K) := 𝒢.image (wiresOf par)
  obtain ⟨W, hWodd, hWY, hWX⟩ := inv12_twoSided_core (Ys := Ys) (Xs := ℱ)
    hXT hpart hKB hKE hBB hBE hdeps.1 hdeps.2.1 hdeps.2.2.1 hdeps.2.2.2.1
    (fun U hU => by
      rcases Finset.mem_image.mp hU with ⟨T, hT, rfl⟩
      exact inv12_canon_sub_S37 hXT (hPY_sub (wiresOf par T)) Finset.sdiff_subset (hdeps.2.2.2.2.1 T) (hY T hT))
    (fun S hS => inv12_canon_sub_S37 hXT (hPX_sub S) Finset.sdiff_subset (hdeps.2.2.2.2.2 S) (hX S hS))
    hnotInv
  refine not_twoSidedForkOpSwap_of_parity (F_K ∩ W).card (F_E ∩ W).card (fun i => (F_B i ∩ W).card)
    (fun T hT => ?_) (fun S hS => ?_) ?_ hpath
  · rw [card_inter_left_prem hKB hBB (wiresOf par T) W]
    exact hWY (wiresOf par T) (Finset.mem_image_of_mem (wiresOf par) hT)
  · rw [card_inter_right_prem hBB hBE S W]; exact hWX S hS
  · rw [card_inter_three_part hpart hKB hKE hBB hBE W]; exact hWodd

end HigherRulesPreservation

/-! ### Part 5: Main Parametric Inductive Theorems & Headline Level-11 Non-Identifiability Theorems -/

section MainTheorems

/-- **Parametric Preservation of `Inv12` Across ALL 13 Constructors of `TNGenInvL9Derivable`:**
Holds uniformly for **ANY** semi-Markovian ADMG `G : SemiMarkovianGraph (Fin 11) U` with `G.dir = l12Dir`! -/
theorem TNGenInvL9Derivable_preserves_Inv12 {U : Type} [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph (Fin 11) U} (hdir : G.dir = l12Dir)
    {X P : Finset (Fin 11)} (h : TNGenInvL9Derivable G 𝒟12 X P) :
    Inv12 X P := by
  induction h with
  | input hp _ => exact inv12_input hp
  | empty P => exact inv12_empty P
  | canon_down hXP _ ih => exact inv12_canon_down hdir hXP ih
  | canon_up hXP _ ih => exact inv12_canon_up hdir hXP ih
  | r1 hXP hX'X _ ih => exact inv12_r1 hXP hX'X ih
  | r2 C hXP hanc _ ih => exact inv12_r2 hdir C hXP hanc ih
  | r4 hdisj _ h12 h21 _ _ ihU _ => exact inv12_r4 hdir hdisj h12 h21 ihU
  | r3 hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
    exact inv12_r3 hdir hAM hAL hML lAM lAL lML ih1 ih2 ih3
  | hg _ _ hP _ hpath ih => exact inv12_hg hdir hP ih hpath
  | tnMultiSplitLFS J ℱ hXT hpart hAF hAW hFF hFW _ _ _ _ hI_part hIA_I hIA_IW hI_I hI_IW
      _ _ _ hD_sub hdep_A hdep_F hdep_W _ _ hpath ihL ihR =>
    exact inv12_tnMultiSplitLFS hdir J ℱ hXT hpart hAF hAW hFF hFW hI_part hIA_I hIA_IW hI_I hI_IW
      hD_sub hdep_A hdep_F hdep_W ihL ihR hpath
  | tnCyclicTNGenInv hL F I 𝒜 hXT hFp hFd _ hIp hId hIs hdep ha_len _ hpath ih =>
    exact inv12_cyclic hdir hL F I 𝒜 hXT hFp hFd hIp hId hIs hdep ha_len ih hpath
  | tnGenMCT hXT hLP hMP hRP hLM hLR hMR _ _ _ _ _ _ hS hMX hLR' hRL' hML' hRM' hMO' hOM'
      hdisjL _ _ _ _ _ ih1 ih2 ih3 ih4 =>
    exact inv12_tnGenMCT hdir hXT hLP hMP hRP hLM hLR hMR hS hMX hLR' hRL' hML' hRM' hMO' hOM'
      hdisjL ih1 ih2 ih3 ih4
  | tnDynBlockOpSwap ℱ hXT hpart hAF hAW hFF hFW _ _ _ _ hI_part hIA_I hIA_IW hI_I hI_IW
      _ _ _ hdep_A hdep_F hdep_W _ _ hpath ihL ihR =>
    exact inv12_tnDynBlockOpSwap hdir ℱ hXT hpart hAF hAW hFF hFW hI_part hIA_I hIA_IW hI_I hI_IW
      hdep_A hdep_F hdep_W ihL ihR hpath

/-- **Parametric Preservation of `Inv12` Across ALL Constructors of `TNGenInvL10Derivable`:** -/
theorem TNGenInvL10Derivable_preserves_Inv12 {U : Type} [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph (Fin 11) U} (hdir : G.dir = l12Dir)
    {X P : Finset (Fin 11)} (h : TNGenInvL10Derivable G 𝒟12 X P) :
    Inv12 X P := by
  induction h with
  | ofL9 h9 => exact TNGenInvL9Derivable_preserves_Inv12 hdir h9
  | r1 hXP hX'X _ ih => exact inv12_r1 hXP hX'X ih
  | canon_down hXP _ ih => exact inv12_canon_down hdir hXP ih
  | canon_up hXP _ ih => exact inv12_canon_up hdir hXP ih
  | r3 hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
    exact inv12_r3 hdir hAM hAL hML lAM lAL lML ih1 ih2 ih3
  | tnTwoSidedOpSwap 𝒢 ℱ hXT hpart hKB hKE hBB hBE _ _ _ _ hI_part
      hIK_Ix hIK_IB hIK_Iy hIK_IE hIx_Ix hIx_IB hIx_Iy hIx_IE hIB_IB hIB_Iy hIB_IE hIy_Iy hIy_IE
      hIK_sub hIx_sub hIB_sub hIy_sub hIE_sub hdep_K hdep_B hdep_E _ _ hpath ihY ihX =>
    exact inv12_tnTwoSidedOpSwap hdir 𝒢 ℱ hXT hpart hKB hKE hBB hBE hI_part
      hIK_Ix hIK_IB hIK_Iy hIK_IE hIx_Ix hIx_IB hIx_Iy hIx_IE hIB_IB hIB_Iy hIB_IE hIy_Iy hIy_IE
      hIK_sub hIx_sub hIB_sub hIy_sub hIE_sub hdep_K hdep_B hdep_E ihY ihX hpath

/-- **HEADLINE THEOREM 1 — Parametric Preservation of `Inv12` Across ALL Constructors of
`TNGenInvL11Derivable` (`TNGenInvL11Derivable_preserves_Inv12`):**
Holds uniformly for **EVERY** semi-Markovian ADMG `G : SemiMarkovianGraph (Fin 11) U` with
`G.dir = l12Dir` (BOTH purely Markovian `U = Empty` AND arbitrary confounded `U`!). -/
theorem TNGenInvL11Derivable_preserves_Inv12 {U : Type} [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph (Fin 11) U} (hdir : G.dir = l12Dir)
    {X P : Finset (Fin 11)} (h : TNGenInvL11Derivable G 𝒟12 X P) :
    Inv12 X P := by
  induction h with
  | ofL10 h10 => exact TNGenInvL10Derivable_preserves_Inv12 hdir h10
  | r1 hXP hX'X _ ih => exact inv12_r1 hXP hX'X ih
  | canon_down hXP _ ih => exact inv12_canon_down hdir hXP ih
  | canon_up hXP _ ih => exact inv12_canon_up hdir hXP ih
  | r3 hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
    exact inv12_r3 hdir hAM hAL hML lAM lAL lML ih1 ih2 ih3
  | tnTwoSidedForkOpSwap par 𝒢 ℱ hXT hpart hKB hKE hBB hBE _ _ _ _ hI_part
      hIK_Ix hIK_IB hIK_Iy hIK_IE hIx_Ix hIx_IB hIx_Iy hIx_IE hIB_IB hIB_Iy hIB_IE hIy_Iy hIy_IE
      hIK_sub hIx_sub hIB_sub hIy_sub hIE_sub hdep_K hdep_B hdep_E _ _ hpath ihY ihX =>
    exact inv12_tnTwoSidedForkOpSwap hdir par 𝒢 ℱ hXT hpart hKB hKE hBB hBE hI_part
      hIK_Ix hIK_IB hIK_Iy hIK_IE hIx_Ix hIx_IB hIx_Iy hIx_IE hIB_IB hIB_Iy hIB_IE hIy_Iy hIy_IE
      hIK_sub hIx_sub hIB_sub hIy_sub hIE_sub hdep_K hdep_B hdep_E ihY ihX hpath

/-- **HEADLINE THEOREM 2 — `TNGenInvL11` CANNOT Identify `P(E)` on the 11-Node Purely Markovian
DAG `G11_L12_3Anchor` (`U = Empty`, ZERO confounders!):** -/
theorem g11_l12_3anchor_not_TNGenInvL11Identifies :
    ¬ TNGenInvL11Identifies G11_L12_3Anchor 𝒟12 {10} ∅ := by
  intro h
  have hinv := TNGenInvL11Derivable_preserves_Inv12 (G := G11_L12_3Anchor) rfl h
  have hU : (Finset.univ \ (∅ : Finset (Fin 11))) = Finset.univ := by simp
  rw [hU] at hinv
  exact inv12_target_false hinv

/-- **HEADLINE THEOREM 3 — `TNGenInvL11` CANNOT Identify `P(E)` on the 11-Node Confounded
Semi-Markovian ADMG `G11_L12_3Anchor_conf` (`U = Fin 4`):** -/
theorem g11_l12_3anchor_conf_not_TNGenInvL11Identifies :
    ¬ TNGenInvL11Identifies G11_L12_3Anchor_conf 𝒟12 {10} ∅ := by
  intro h
  have hinv := TNGenInvL11Derivable_preserves_Inv12 (G := G11_L12_3Anchor_conf) rfl h
  have hU : (Finset.univ \ (∅ : Finset (Fin 11))) = Finset.univ := by simp
  rw [hU] at hinv
  exact inv12_target_false hinv

end MainTheorems

end TCL12Separation
end Causality

