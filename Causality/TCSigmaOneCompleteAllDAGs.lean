import Causality.TCWalkEngine

/-!
# Complete Solution of σ = 1 Completeness and Identity Completeness on ALL Markovian DAGs

This module proves the two headline theorems:
1. **`sigma_one_complete_all_DAGs`**: For EVERY finite Markovian DAG `G` (of arbitrary size and
   topology) and EVERY vertex `v`, the transfer calculus `TC = R1 + R2 + R4 + R3 + HG` is sound
   and **complete** at `σ = 1` (`TCIdentity.SigmaOneComplete G v`).
2. **`identityComplete_all_DAGs`**: Equivalently (via `TCIdentity.identityComplete_iff_sigma_one_complete`),
   **Identity Completeness** holds at every vertex `v` of every Markovian DAG `G`
   (`TCIdentity.IdentityComplete G v`).

## Proof Architecture
1. **Multi-input reduction:** `TCSigmaOneDisjunction.sigma_one_complete_of_single_input` reduces
   full multi-input `σ = 1` completeness with zero loss to `SingleInputSigmaOneComplete G v`.
2. **Normalization:** Canonicalization (`G.ancIn`) and `R4`-reduction (`r4Comp`) preserve both
   `PGIdentifiable` and `TCDerivable`, reducing to canonical, `R4`-reduced `v`-reading `(E, T)`
   with `¬ SingleDerives G v X_E P_E X_T P_T`.
3. **Obstruction dichotomy (`TCBoundaryTheorem.boundary_obstruction_dichotomy_orig`):** yields
   one of four obstructions `(O1)–(O4)` on `B := r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v`:
   - **(O1) ∨ (O2)** (`refute_O1_or_O2`): unified clamping walk on `B` stopping at the first
     frontier vertex `u ∈ Front` with either `u ∈ X_T` (killed via `vanish_at_node_O1`) or
     `∃ u₀ ∈ P_T \ P_E, G.dir u u₀` (killed via `polynomize_step_at_u` + `u₀`-difference).
   - **(O3)** (`refute_O3`): clamping walk with `qIgnore := {q}` stopping right before `b`,
     followed by `polynomize_step_at_u` + `q`-flip involution pairing.
   - **(O4)** (`refute_O4`): **Universal Multi-Component Walsh-Parity + Private-Edge + 2-Channel
     Product**: multi-entry walk (`walk_multi_to_full`) across all of `B` with entry set
     `A_ent := P_out.filter (fun a => ∃ w ∈ W_B, G.dir w a)`, producing one uniform `α` across
     all `z : A_ent → Bool`; weighted averaging with
     `c z := 2^{-|A_ent|} * (1 - 2^{|P_out|} * ∏ a ∈ A_ent, χ(z a))` annihilates `evalNet P_E`
     identically on every row `r` by exact private-bit + Walsh orthogonality while preserving
     `evalNet P_T (obsZero) > 0` via `evalNet_pos_of_zero_barrier`.
-/

open scoped BigOperators Classical

namespace Causality
namespace TCSigmaOneCompleteAllDAGs

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness
open TCSupport TCSigmaOneDisjunction TCSingleInputSigmaOne TCBoundaryTheorem
open GenericID GenericID.Criterion GenericID.Realisability
open TCPolyEvalSpan TCTreeClamping TCWalkEngine

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-! ### Part 1: Walsh-Fourier & Zero-Preserving Finite Encoding Helpers -/

section Helpers

/-- Sign character `χ(false) = 1`, `χ(true) = -1`. -/
def chiB (b : Bool) : ℝ := if b then -1 else 1

lemma chiB_mul_self (b : Bool) : chiB b * chiB b = 1 := by
  cases b <;> simp [chiB]

lemma chiB_not (b : Bool) : chiB (!b) = -chiB b := by
  cases b <;> simp [chiB]

lemma sum_chiB_bool : ∑ b : Bool, chiB b = 0 := by
  rw [Fintype.sum_bool]; simp [chiB]

lemma abs_chiB (b : Bool) : |chiB b| = 1 := by
  cases b <;> simp [chiB]

/-- Exact Walsh orthogonality on `α → Bool`:
`∑ z : α → Bool, ∏ a ∈ S, chiB (z a)` equals `2 ^ |α|` if `S = ∅` and `0` otherwise! -/
lemma sum_prod_chiB_bool {α : Type} [Fintype α] [DecidableEq α] (S : Finset α) :
    ∑ z : α → Bool, ∏ a ∈ S, chiB (z a) =
      if S = ∅ then (2 : ℝ) ^ Fintype.card α else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp only [Finset.prod_empty, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, nsmul_eq_mul, mul_one, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hS, ↓reduceIte]
    obtain ⟨a₀, ha₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    let flip : (α → Bool) ≃ (α → Bool) :=
      { toFun := fun z => Function.update z a₀ (!z a₀)
        invFun := fun z => Function.update z a₀ (!z a₀)
        left_inv := fun z => by
          funext a; by_cases h : a = a₀
          · subst h; simp
          · simp [h]
        right_inv := fun z => by
          funext a; by_cases h : a = a₀
          · subst h; simp
          · simp [h] }
    apply MultiInputSingleCComp.sum_eq_zero_of_equiv_neg flip
    intro z
    rw [← Finset.mul_prod_erase S _ ha₀, ← Finset.mul_prod_erase S _ ha₀]
    have hrest : ∏ a ∈ S.erase a₀, chiB (flip z a) = ∏ a ∈ S.erase a₀, chiB (z a) :=
      Finset.prod_congr rfl (fun a ha => by
        simp [flip, Function.update_of_ne (Finset.ne_of_mem_erase ha)])
    rw [hrest]
    have h0 : chiB (flip z a₀) = -chiB (z a₀) := by simp [flip, chiB_not]
    rw [h0]; ring

/-- Zero-preserving equivalence `α ≃ Fin (Fintype.card α)` sending `a₀ ↦ 0`. -/
noncomputable def equivFinZero {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) :
    α ≃ Fin (Fintype.card α) :=
  let e := Fintype.equivFin α
  let z0 : Fin (Fintype.card α) := ⟨0, Fintype.card_pos_iff.mpr ⟨a₀⟩⟩
  e.trans (Equiv.swap (e a₀) z0)

lemma equivFinZero_zero {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) :
    equivFinZero a₀ a₀ = ⟨0, Fintype.card_pos_iff.mpr ⟨a₀⟩⟩ := by
  simp [equivFinZero]

lemma equivFinZero_symm_zero {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) :
    (equivFinZero a₀).symm ⟨0, Fintype.card_pos_iff.mpr ⟨a₀⟩⟩ = a₀ := by
  rw [← equivFinZero_zero a₀, Equiv.symm_apply_apply]

/-- 2-channel bijection `Fin (2 * m) ≃ Fin m × Bool` with `0 ↦ (0, false)` and
`x.val % 2 = 0 ↔ snd = false`. -/
def twoChanEquiv (m : ℕ) : Fin (2 * m) ≃ Fin m × Bool where
  toFun x := (⟨x.val / 2, by omega⟩, decide (x.val % 2 = 1))
  invFun p := ⟨2 * p.1.val + (if p.2 then 1 else 0), by
    rcases p with ⟨a, b⟩; have := a.isLt; cases b <;> simp <;> omega⟩
  left_inv x := by
    apply Fin.ext
    dsimp only
    by_cases h : x.val % 2 = 1 <;> simp [h] <;> omega
  right_inv p := by
    rcases p with ⟨a, b⟩
    cases b <;> ext <;> simp <;> omega

lemma twoChanEquiv_zero {m : ℕ} (hm : 0 < m) :
    twoChanEquiv m ⟨0, by omega⟩ = (⟨0, hm⟩, false) := by
  ext <;> simp [twoChanEquiv]

lemma twoChanEquiv_snd_false_iff {m : ℕ} (x : Fin (2 * m)) :
    (twoChanEquiv m x).2 = false ↔ x.val % 2 = 0 := by
  simp only [twoChanEquiv, Equiv.coe_fn_mk, decide_eq_false_iff_not]
  omega

/-- Product of `|f w| ≤ 1` is `≤ 1`. -/
lemma prod_abs_le_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, |f i| ≤ 1) : ∏ i ∈ s, |f i| ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hnn : 0 ≤ ∏ i ∈ s, |f i| := Finset.prod_nonneg (fun _ _ => abs_nonneg _)
    nlinarith [abs_nonneg (f a)]

/-- Product of reals `≥ c` (`0 ≤ c`) on `s` is `≥ c ^ s.card`. -/
lemma pow_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (hf : ∀ i ∈ s, c ≤ f i) : c ^ s.card ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hc_pow : 0 ≤ c ^ s.card := pow_nonneg hc _
    nlinarith

/-- Helper: `Fintype.card (RowAssign (finDom sz hsz) U_E) = ∏ w ∈ U_E, sz w`. -/
lemma card_rowAssign_finDom {sz : V → ℕ} (hsz : ∀ w, 2 ≤ sz w) (U_E : Finset V) :
    Fintype.card (RowAssign (finDom sz hsz) U_E) = ∏ w ∈ U_E, sz w := by
  unfold RowAssign
  rw [Fintype.card_pi]
  simp only [finDom, Fintype.card_fin]
  exact Finset.prod_coe_sort U_E sz

/-- Helper: `evalNet` is unchanged if `f₁` and `f₂` agree on all `w ∈ P` and all `o` with
`AgreeOn U_fix o xFix`. -/
lemma evalNet_congr_on {D : ObsDomain V} (P U_fix : Finset V) (f₁ f₂ : V → ObsAssign D → ℝ)
    (xFix : ObsAssign D)
    (h : ∀ o, AgreeOn U_fix o xFix → ∀ w ∈ P, f₁ w o = f₂ w o) :
    evalNet P U_fix f₁ xFix = evalNet P U_fix f₂ xFix := by
  unfold evalNet
  apply Finset.sum_congr rfl; intro o _
  by_cases ha : AgreeOn U_fix o xFix
  · simp only [ha, ↓reduceIte, one_mul]
    exact Finset.prod_congr rfl (fun w hw => h o ha w hw)
  · simp [ha]

/-- Helper: every `b ∈ B := r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v` is `r4Adj G (B ∩ X_E) B`-reachable
from `v` (for `WalkInv.covers_all`). -/
lemma r4Comp_inter_conn {G : SemiMarkovianGraph V U} {v : V} {X_E P_E P_T : Finset V} :
    let B := r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v
    ∀ b ∈ B, Relation.ReflTransGen (r4Adj G (B ∩ X_E) B) v b := by
  intro B b hbB
  have hpath := ((mem_r4Comp_iff G).mp hbB).2
  have hlift : ∀ a, Relation.ReflTransGen (r4Adj G (X_E ∩ P_T) (P_E ∩ P_T)) v a →
      a ∈ B → Relation.ReflTransGen (r4Adj G (B ∩ X_E) B) v a := by
    intro a hp; induction hp with
    | refl => intro _; exact Relation.ReflTransGen.refl
    | @tail c d hvc hcd ih =>
      intro hdB
      have hcB : c ∈ B := (mem_r4Comp_iff G).mpr ⟨by rcases hcd with h | h; exact h.1; exact h.2.1, hvc⟩
      have hstep : r4Adj G (B ∩ X_E) B c d := by
        rcases hcd with ⟨_, _, hcNot, hdir⟩ | ⟨_, _, hdNot, hdir⟩
        · exact Or.inl ⟨hcB, hdB, fun h => hcNot (Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp h).2, (Finset.mem_inter.mp (r4Comp_subset G _ _ _ hcB)).2⟩), hdir⟩
        · exact Or.inr ⟨hdB, hcB, fun h => hdNot (Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp h).2, (Finset.mem_inter.mp (r4Comp_subset G _ _ _ hdB)).2⟩), hdir⟩
      exact Relation.ReflTransGen.tail (ih hcB) hstep
  exact hlift b hpath hbB

end Helpers

/-! ### Part 2: Unified Refutation of Obstructions (O1) and (O2) -/

section RefuteO1O2

variable {G : SemiMarkovianGraph V U}

/-- Refute **(O1)** at a frontier vertex `u ∈ Front ∩ X_T` using `vanish_at_node_O1` +
`evalNet_pos_of_zero_barrier`! -/
theorem refute_O1_at_u {sz : V → ℕ} {hsz : ∀ w, 2 ≤ sz w}
    {v : V} {X_E P_E X_T P_T B Done Front Touched : Finset V} {u : V}
    (hBPE : B ⊆ P_E) (hBPT : B ⊆ P_T) (hcanT : G.ancIn P_T X_T = P_T)
    (hInv : WalkInv G hsz v X_E P_E X_T P_T B ∅ ∅ (fun _ _ => 0) Done Front Touched)
    (huF : u ∈ Front) (huXT : u ∈ X_T)
    (hsz_u : Fintype.card (RowAssign (finDom sz hsz) (X_E ∪ (Finset.univ \ P_E))) + 3 ≤ sz u) :
    False := by
  have huW : u ∈ B \ X_E := hInv.front_sub huF
  have huB : u ∈ B := (Finset.mem_sdiff.mp huW).1
  have huXE : u ∉ X_E := (Finset.mem_sdiff.mp huW).2
  have huPE : u ∈ P_E := hBPE huB
  have huPT : u ∈ P_T := hBPT huB
  have huUE : u ∉ X_E ∪ (Finset.univ \ P_E) := by simp [huXE, huPE]
  have huUT : u ∈ X_T ∪ (Finset.univ \ P_T) := Finset.mem_union_left _ huXT
  have hTPE : Touched ⊆ P_E := hInv.touched_sub.trans hBPE
  have hTPT : Touched ⊆ P_T := hInv.touched_sub.trans hBPT
  set chActive := (Finset.univ.filter (fun w => G.dir u w)) \ (Touched ∪ ∅)
  have hch : ∀ w ∈ chActive, G.dir u w := fun w hw =>
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
  set RowE := RowAssign (finDom sz hsz) (X_E ∪ (Finset.univ \ P_E))
  set R := Fintype.card RowE
  have hR_le : R + 3 ≤ sz u := hsz_u
  -- Pick `η > 0` small enough for BOTH `noisyAndStochTable`, `s₀ < sliceBoxHi`, and `zero_barrier`!
  set hi := sliceBoxHi sz
  have hhi_pos : 0 < hi := sliceBoxHi_pos sz
  have hhi_le1 : hi ≤ 1 := by
    unfold hi sliceBoxHi
    have hden : (0 : ℝ) < 2 * (((∑ w, sz w : ℕ) : ℝ) + 2) := by positivity
    rw [div_le_one hden]
    have hnn : (0 : ℝ) ≤ ((∑ w, sz w : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  set c_fac : ℝ := hi / 2
  have hc_fac_pos : 0 < c_fac := by positivity
  have hc_fac_le1 : c_fac ≤ 1 := by dsimp only [c_fac]; linarith
  set c₀ : ℝ := c_fac ^ P_T.card
  have hc₀_pos : 0 < c₀ := pow_pos hc_fac_pos _
  set maxSz : ℕ := Finset.univ.sup sz
  have hmaxSz_ge : ∀ w, sz w ≤ maxSz := fun w => Finset.le_sup (f := sz) (Finset.mem_univ w)
  set Nobs : ℕ := Fintype.card (ObsAssign (finDom sz hsz))
  set η : ℝ := min (hi / 4) (min (1 / (4 * (maxSz : ℝ) + 4)) (c₀ / (2 * (Nobs : ℝ) + 2)))
  have hη_pos : 0 < η := by
    apply lt_min (by positivity)
    apply lt_min (by positivity) (by positivity)
  have hη_lt_hi4 : η ≤ hi / 4 := min_le_left _ _
  have hη_lt_max : η ≤ 1 / (4 * (maxSz : ℝ) + 4) := (min_le_right _ _).trans (min_le_left _ _)
  have hη_lt_c0 : η ≤ c₀ / (2 * (Nobs : ℝ) + 2) := (min_le_right _ _).trans (min_le_right _ _)
  have hη1 : ∀ w, ((sz w : ℕ) : ℝ) * η < 1 / 2 := by
    intro w
    have hle : ((sz w : ℕ) : ℝ) ≤ (maxSz : ℝ) := by exact_mod_cast hmaxSz_ge w
    have hden : (0 : ℝ) < 4 * (maxSz : ℝ) + 4 := by positivity
    calc ((sz w : ℕ) : ℝ) * η ≤ (maxSz : ℝ) * (1 / (4 * (maxSz : ℝ) + 4)) := by
          exact mul_le_mul hle hη_lt_max (le_of_lt hη_pos) (Nat.cast_nonneg _)
      _ < 1 / 2 := by rw [mul_one_div, div_lt_iff₀ hden]; linarith
  let fBase := noisyAndStochTable G (hsz := hsz) P_T η hη_pos hη1
  let k_rest : ∀ z : Front.erase u, Fin (sz z.val - 1) :=
    fun z => ⟨0, by have := hsz z.val; omega⟩
  -- Build open-box zero-barrier slice `s₀`!
  let s₀ : SliceIdx G sz u (decide (u ∉ Touched)) chActive → ℝ := fun idx =>
    match idx with
    | .self _ pa =>
      if ∀ p : {p // G.dir p u}, p.val ∈ P_T → pa p = zeroOf hsz p.val then c_fac else η
    | .child w xw pa =>
      if xw.val = 0 ∧ (∀ p : {p // G.dir p w.val ∧ p ≠ u}, p.val ∈ P_T → pa p = zeroOf hsz p.val)
      then c_fac else η
  have hs₀_box : ∀ idx, 0 < s₀ idx ∧ s₀ idx < hi := by
    intro idx; cases idx <;> dsimp only [s₀, c_fac] <;> split_ifs <;> constructor <;> linarith
  -- Apply `vanish_at_node_O1` to show `sliceEvalNet P_T ... obsZero s₀ = 0`!
  let H_fn : RowE → (SliceIdx G sz u (decide (u ∉ Touched)) chActive → ℝ) → ℝ := fun r s =>
    sliceEvalNet G hsz P_E (X_E ∪ (Finset.univ \ P_E)) Done Front Touched ∅ ∅ u chActive
      (fun _ _ => 0) fBase.val k_rest (extRow (obsZero hsz) r) s -
    lastTermEvalNet G hsz P_E (X_E ∪ (Finset.univ \ P_E)) Done Front Touched ∅ ∅ u
      (fun _ _ => 0) fBase.val k_rest (extRow (obsZero hsz) r)
  let val : ℝ :=
    sliceEvalNet G hsz P_T (X_T ∪ (Finset.univ \ P_T)) Done Front Touched ∅ ∅ u chActive
      (fun _ _ => 0) fBase.val k_rest (obsZero hsz) s₀
  have hval_zero : val = 0 := by
    apply vanish_at_node_O1 hi hhi_pos H_fn
      (fun r => isPolyIn_sub (sliceEvalNet_isPolyIn G hsz _ _ _ _ _ _ _ _ _ _ _ _ _) (isPolyIn_const _))
      s₀ val
    intro c hc
    -- Place `s₀` at `j = 0`, `c i` at `j = i + 1` (`i : Fin R`), and `hi / 2` elsewhere!
    let cPad : Fin (sz u - 1) → SliceIdx G sz u (decide (u ∉ Touched)) chActive → ℝ :=
      fun j idx =>
        if j.val = 0 then s₀ idx
        else if hj : j.val - 1 < R then c ⟨j.val - 1, hj⟩ idx
        else hi / 2
    have hcPad : ∀ j idx, 0 < cPad j idx ∧ cPad j idx < hi := by
      intro j idx; dsimp only [cPad]; split_ifs with h1 h2
      · exact hs₀_box idx
      · exact hc ⟨j.val - 1, h2⟩ idx
      · constructor <;> linarith
    let fPat := patchMultiSlice G fBase u (decide (u ∉ Touched)) chActive hch cPad hcPad
    obtain ⟨α, hα⟩ := hInv.span fPat
    refine ⟨α, ?_, ?_⟩
    · intro i
      let j : Fin (sz u - 1) := ⟨i.val + 1, by omega⟩
      have hj0 : j.val ≠ 0 := by dsimp [j]; omega
      have hji : j.val - 1 < R := by dsimp [j]; omega
      have hcPad_j : cPad j = c i := by
        funext idx; dsimp only [cPad]; rw [if_neg hj0, dif_pos hji]
        congr 1
      have hsp := hα (extendFront k_rest j)
      -- On `P_T`: `o u = obsZero u = 0` is FIXED by `u ∈ X_T`, while `probeOf u j = i + 1 ≠ 0`!
      have hLHS0 : evalNet P_T (X_T ∪ (Finset.univ \ P_T))
          (combTable G hsz Done Front Touched ∅ ∅ (fun _ _ => 0) fPat.val (extendFront k_rest j))
          (obsZero hsz) = 0 := by
        unfold evalNet; apply Finset.sum_eq_zero; intro o _
        by_cases ha : AgreeOn (X_T ∪ (Finset.univ \ P_T)) o (obsZero hsz)
        · simp only [ha, ↓reduceIte, one_mul]
          have hou : o u = zeroOf hsz u := ha u huUT
          have hne_p : zeroOf hsz u ≠ probeOf u j := by
            intro e; have := congrArg Fin.val e; dsimp [zeroOf, probeOf, j] at this; omega
          have hne_l : zeroOf hsz u ≠ lastOf hsz u := zeroOf_ne_lastOf hsz u
          rcases hInv.front_link u huF with huT | ⟨c₀, hc₀T, huc₀⟩
          · apply Finset.prod_eq_zero huPT
            simp [combTable, huT, walkFactor, selfMask, huF, extendFront, hou, hne_p, hne_l]
          · apply Finset.prod_eq_zero (hTPT hc₀T)
            simp only [combTable, hc₀T, ↓reduceIte, walkFactor]
            apply mul_eq_zero_of_right; unfold paMask
            apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huc₀⟩)
            simp [huF, extendFront, hou, hne_p]
        · simp [ha]
      rw [hLHS0] at hsp
      trans (∑ r : RowE, α r * evalNet P_E (X_E ∪ (Finset.univ \ P_E))
        (combTable G hsz Done Front Touched ∅ ∅ (fun _ _ => 0) fPat.val (extendFront k_rest j))
        (extRow (obsZero hsz) r))
      · apply Finset.sum_congr rfl; intro r _
        congr 1
        have hR := evalNet_patchMultiSlice_eq_sub G hsz huF huPE huUE (Finset.notMem_empty u)
          hTPE hInv.disj_DF (hInv.front_link u huF) (Finset.disjoint_empty_right _)
          (fun _ _ => 0) (by intro _ h; cases h) fBase cPad hcPad k_rest j (extRow (obsZero hsz) r)
        rw [hR, hcPad_j]
      · exact hsp.symm
    · -- `j = 0`: `cPad 0 = s₀`!
      let j0 : Fin (sz u - 1) := ⟨0, by have := hsz u; omega⟩
      have hcPad_0 : cPad j0 = s₀ := by funext idx; simp [cPad, j0]
      have hsp := hα (extendFront k_rest j0)
      -- On `P_T`: `o u = 0 = probeOf u j0` is FIXED by `u ∈ X_T`, so `evalNet P_T = val`!
      have hLHS_val : evalNet P_T (X_T ∪ (Finset.univ \ P_T))
          (combTable G hsz Done Front Touched ∅ ∅ (fun _ _ => 0) fPat.val (extendFront k_rest j0))
          (obsZero hsz) = val := by
        unfold evalNet val sliceEvalNet
        apply Finset.sum_congr rfl; intro o _
        by_cases ha : AgreeOn (X_T ∪ (Finset.univ \ P_T)) o (obsZero hsz)
        · have hou : o u = zeroOf hsz u := ha u huUT
          have hou_val : (o u).val = j0.val := by rw [hou]; rfl
          simp only [ha, hou, ↓reduceIte, one_mul]
          apply Finset.prod_congr rfl; intro w _
          simp only [combTable, sliceCombTable]
          by_cases hwT : w ∈ Touched
          · simp only [hwT, ↓reduceIte]
            unfold walkFactor
            congr 1
            · unfold selfMask
              by_cases hwu : w = u
              · subst hwu; simp [huF, extendFront, hou, probeOf, zeroOf, j0]
              · have hwF_iff : w ∈ Front.erase u ↔ w ∈ Front := by simp [hwu]
                by_cases hwF : w ∈ Front
                · have hwF' : w ∈ Front.erase u := hwF_iff.mpr hwF
                  simp [hwF, hwF', extendFront, hwu]
                · have hwF' : w ∉ Front.erase u := fun h => hwF (hwF_iff.mp h)
                  have hwD_iff : w ∈ insert u Done ↔ w ∈ Done := by simp [hwu]
                  simp [hwF, hwF', hwD_iff]
            · unfold paMask
              apply Finset.prod_congr rfl; intro p _
              by_cases hpu : p = u
              · subst hpu; simp [huF, extendFront, hou, probeOf, zeroOf, j0]
              · have hpF_iff : p ∈ Front.erase u ↔ p ∈ Front := by simp [hpu]
                by_cases hpF : p ∈ Front
                · have hpF' : p ∈ Front.erase u := hpF_iff.mpr hpF
                  simp [hpF, hpF', extendFront, hpu]
                · have hpF' : p ∉ Front.erase u := fun h => hpF (hpF_iff.mp h)
                  simp [hpF, hpF']
          · simp only [hwT, Finset.notMem_empty, ↓reduceIte]
            rw [patchMultiSlice_eq_evalSliceVal G fBase u _ chActive hch cPad hcPad j0 w o hou_val,
              hcPad_0]
        · simp [ha]
      rw [hLHS_val] at hsp
      rw [hsp]
      apply Finset.sum_congr rfl; intro r _
      congr 1
      have hR := evalNet_patchMultiSlice_eq_sub G hsz huF huPE huUE (Finset.notMem_empty u)
        hTPE hInv.disj_DF (hInv.front_link u huF) (Finset.disjoint_empty_right _)
        (fun _ _ => 0) (by intro _ h; cases h) fBase cPad hcPad k_rest j0 (extRow (obsZero hsz) r)
      rw [hR, hcPad_0]
  -- Now prove `val > 0` by `evalNet_pos_of_zero_barrier`!
  let fT : V → ObsAssign (finDom sz hsz) → ℝ := fun w o =>
    if o u = zeroOf hsz u then
      sliceCombTable G hsz Done Front Touched ∅ ∅ u chActive (fun _ _ => 0) fBase.val k_rest s₀ w o
    else 0
  have hval_eq : val = evalNet P_T (X_T ∪ (Finset.univ \ P_T)) fT (obsZero hsz) := by
    unfold val sliceEvalNet evalNet
    apply Finset.sum_congr rfl; intro o _
    by_cases ha : AgreeOn (X_T ∪ (Finset.univ \ P_T)) o (obsZero hsz)
    · have hou : o u = zeroOf hsz u := ha u huUT
      simp [ha, hou, fT]
    · simp [ha]
  have hbound : ∀ w ∈ P_T, ∀ o, |fT w o| ≤ 1 := by
    intro w _ o; dsimp only [fT]
    by_cases hou : o u = zeroOf hsz u
    · simp only [hou, ↓reduceIte, sliceCombTable]
      by_cases hwT : w ∈ Touched
      · simp only [hwT, ↓reduceIte]; exact abs_walkFactor_le_one G hsz _ _ ∅ _ w o
      · simp only [hwT, Finset.notMem_empty, ↓reduceIte]
        unfold evalSliceVal
        by_cases hwu : w = u
        · subst hwu; simp only [↓reduceDIte]
          have hself : decide (w ∉ Touched) = true := decide_eq_true hwT
          simp only [hself, ↓reduceDIte]
          have hpos := (hs₀_box (.self hself (fun p => o p.val))).1
          have hlt := (hs₀_box (.self hself (fun p => o p.val))).2
          rw [abs_of_pos hpos]; linarith
        · simp only [hwu, ↓reduceDIte]
          by_cases hwm : w ∈ chActive
          · simp only [hwm, ↓reduceDIte]
            by_cases hx : (o w).val < sz w - 1
            · simp only [hx, ↓reduceDIte]
              have hpos := (hs₀_box (.child ⟨w, hwm⟩ ⟨(o w).val, hx⟩ (fun p => o p.val))).1
              have hlt := (hs₀_box (.child ⟨w, hwm⟩ ⟨(o w).val, hx⟩ (fun p => o p.val))).2
              rw [abs_of_pos hpos]; linarith
            · simp only [hx, ↓reduceDIte]
              have hsum_nn : 0 ≤ ∑ x : Fin (sz w - 1),
                  s₀ (.child ⟨w, hwm⟩ x (fun p => o p.val)) :=
                Finset.sum_nonneg (fun x _ => le_of_lt (hs₀_box (.child ⟨w, hwm⟩ x (fun p => o p.val))).1)
              have hsum_le : ∑ x : Fin (sz w - 1),
                  s₀ (.child ⟨w, hwm⟩ x (fun p => o p.val)) ≤ 1 := by
                calc ∑ x : Fin (sz w - 1), s₀ (.child ⟨w, hwm⟩ x (fun p => o p.val))
                    ≤ ∑ _x : Fin (sz w - 1), hi :=
                      Finset.sum_le_sum (fun x _ => le_of_lt (hs₀_box (.child ⟨w, hwm⟩ x (fun p => o p.val))).2)
                  _ = ((sz w - 1 : ℕ) : ℝ) * hi := by simp
                  _ ≤ 1 := by
                    unfold hi sliceBoxHi
                    have hle : ((sz w - 1 : ℕ) : ℝ) ≤ ((∑ z, sz z : ℕ) : ℝ) := by
                      exact_mod_cast (Nat.sub_le (sz w) 1).trans
                        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ w))
                    have hden : (0 : ℝ) < 2 * (((∑ z, sz z : ℕ) : ℝ) + 2) := by positivity
                    rw [mul_one_div, div_le_one hden]; linarith
              rw [abs_of_nonneg (by linarith)]; linarith
          · simp only [hwm, ↓reduceDIte]
            exact noisyAndStochTable_le_one G P_T η hη_pos hη1 w o
    · simp [hou]
  have hobs₀_fac : ∀ w ∈ P_T, c_fac ≤ fT w (obsZero hsz) := by
    intro w hwP; dsimp only [fT]
    have hu0 : obsZero hsz u = zeroOf hsz u := rfl
    simp only [hu0, ↓reduceIte]; dsimp only [sliceCombTable]
    by_cases hwT : w ∈ Touched
    · simp only [hwT, ↓reduceIte]
      rw [walkFactor_zero_obsZero]; exact hc_fac_le1
    · simp only [hwT, Finset.notMem_empty, ↓reduceIte]
      unfold evalSliceVal
      by_cases hwu : w = u
      · subst hwu; simp only [↓reduceDIte]
        have hself : decide (w ∉ Touched) = true := decide_eq_true hwT
        simp [hself, s₀, obsZero]
      · simp only [hwu, ↓reduceDIte]
        by_cases hwm : w ∈ chActive
        · simp only [hwm, ↓reduceDIte]
          have h0lt : (obsZero hsz w).val < sz w - 1 := by
            dsimp [obsZero, zeroOf]; have := hsz w; omega
          have hall0 : (obsZero hsz w).val = 0 ∧
              ∀ p : {p // G.dir p w ∧ p ≠ u}, p.val ∈ P_T → obsZero hsz p.val = zeroOf hsz p.val :=
            ⟨rfl, fun _ _ => rfl⟩
          simp only [h0lt, ↓reduceDIte, s₀]
          rw [if_pos hall0]
        · simp only [hwm, ↓reduceDIte]
          dsimp only [fBase, noisyAndStochTable]
          have hall : ∀ p ∈ P_T, G.dir p w → obsZero hsz p = ⟨0, by have := hsz p; omega⟩ :=
            fun _ _ _ => rfl
          have hw0 : obsZero hsz w = ⟨0, by have := hsz w; omega⟩ := rfl
          rw [if_pos hwP, if_pos hall, if_pos hw0]
          have h1 : ((sz w - 1 : ℕ) : ℝ) * η < 1 / 2 := by
            have hle : ((sz w - 1 : ℕ) : ℝ) ≤ ((sz w : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ 1
            nlinarith [hη1 w]
          have hcf : c_fac ≤ 1 / 2 := by dsimp only [c_fac]; linarith
          linarith
  have hgood_nn : ∀ o, AgreeOn (X_T ∪ (Finset.univ \ P_T)) o (obsZero hsz) →
      (∀ w ∈ P_T, o w = zeroOf hsz w) → 0 ≤ ∏ w ∈ P_T, fT w o := by
    intro o _ hall
    apply Finset.prod_nonneg; intro w hwP
    dsimp only [fT]
    by_cases hou : o u = zeroOf hsz u
    · simp only [hou, ↓reduceIte, sliceCombTable]
      by_cases hwT : w ∈ Touched
      · simp only [hwT, ↓reduceIte]
        have h1 : walkFactor G hsz (insert u Done) (Front.erase u) ∅ k_rest w o =
            if ∀ p, G.dir p w → o p = zeroOf hsz p then 1 else 0 := by
          unfold walkFactor
          have hs : selfMask hsz (insert u Done) (Front.erase u) k_rest w o = 1 := by
            unfold selfMask; by_cases hwF : w ∈ Front.erase u
            · simp [hwF, hall w hwP, k_rest, probeOf, zeroOf]
            · simp only [hwF, ↓reduceDIte, hall w hwP, ↓reduceIte]; split_ifs <;> rfl
          rw [hs, one_mul]; unfold paMask
          have hpr0 : ∀ (z : V) (hz : z ∈ Front.erase u), probeOf z (k_rest ⟨z, hz⟩) = zeroOf hsz z :=
            fun _ _ => Fin.ext rfl
          split_ifs with hpa
          · apply Finset.prod_eq_one; intro p hp
            have hpw : G.dir p w := (Finset.mem_filter.mp hp).2
            by_cases hpF : p ∈ Front.erase u
            · simp [hpF, hpr0 p hpF, hpa p hpw]
            · simp [hpF, hpa p hpw]
          · push Not at hpa; obtain ⟨p, hpw, hpne⟩ := hpa
            apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpw⟩)
            by_cases hpF : p ∈ Front.erase u
            · simp [hpF, hpr0 p hpF, hpne]
            · simp [hpF, hpne]
        rw [h1]; split_ifs <;> norm_num
      · simp only [hwT, Finset.notMem_empty, ↓reduceIte]
        unfold evalSliceVal
        by_cases hwu : w = u
        · subst hwu; have hself : decide (w ∉ Touched) = true := decide_eq_true hwT
          simp only [↓reduceDIte, hself]; exact le_of_lt (hs₀_box (.self hself _)).1
        · simp only [hwu, ↓reduceDIte]
          by_cases hwm : w ∈ chActive
          · simp only [hwm, ↓reduceDIte]
            have h0lt : (o w).val < sz w - 1 := by rw [hall w hwP]; dsimp [zeroOf]; have := hsz w; omega
            simp only [h0lt, ↓reduceDIte]; exact le_of_lt (hs₀_box (.child ⟨w, hwm⟩ ⟨(o w).val, h0lt⟩ _)).1
          · simp only [hwm, ↓reduceDIte]; exact le_of_lt (fBase.pos w o)
    · simp [hou]
  have hbar : ∀ w ∈ P_T, ∀ o, o w = zeroOf hsz w →
      (∃ p ∈ P_T, G.dir p w ∧ o p ≠ zeroOf hsz p) → |fT w o| ≤ η := by
    intro w hwP o how ⟨p, hpP, hpw, hpne⟩
    dsimp only [fT]
    by_cases hou : o u = zeroOf hsz u
    · simp only [hou, ↓reduceIte, sliceCombTable]
      by_cases hwT : w ∈ Touched
      · simp only [hwT, ↓reduceIte]
        rw [walkFactor_zero_eq_zero_of_pa_ne G hsz _ _ ∅ w p hpw (Finset.notMem_empty p) o hpne, abs_zero]
        exact le_of_lt hη_pos
      · simp only [hwT, Finset.notMem_empty, ↓reduceIte]
        unfold evalSliceVal
        by_cases hwu : w = u
        · subst hwu; have hself : decide (w ∉ Touched) = true := decide_eq_true hwT
          simp only [↓reduceDIte, hself, s₀]
          have hnot : ¬ ∀ q : {q // G.dir q w}, q.val ∈ P_T → o q.val = zeroOf hsz q.val :=
            fun h => hpne (h ⟨p, hpw⟩ hpP)
          simp only [hnot, ↓reduceIte, abs_of_pos hη_pos, le_rfl]
        · simp only [hwu, ↓reduceDIte]
          by_cases hwm : w ∈ chActive
          · simp only [hwm, ↓reduceDIte]
            have h0lt : (o w).val < sz w - 1 := by rw [how]; dsimp [zeroOf]; have := hsz w; omega
            simp only [h0lt, ↓reduceDIte, s₀]
            have hpu : p ≠ u := fun e => hpne (e ▸ hou)
            have hnot : ¬ ((⟨(o w).val, h0lt⟩ : Fin (sz w - 1)).val = 0 ∧
                ∀ q : {q // G.dir q w ∧ q ≠ u}, q.val ∈ P_T → o q.val = zeroOf hsz q.val) :=
              fun h => hpne (h.2 ⟨p, hpw, hpu⟩ hpP)
            simp only [hnot, ↓reduceIte, abs_of_pos hη_pos, le_rfl]
          · simp only [hwm, ↓reduceDIte]
            dsimp only [fBase, noisyAndStochTable]
            have hnot : ¬ ∀ q ∈ P_T, G.dir q w → o q = ⟨0, by have := hsz q; omega⟩ :=
              fun h => hpne (h p hpP hpw)
            have how' : o w = ⟨0, by have := hsz w; omega⟩ := how
            simp only [hwP, hnot, how', ↓reduceIte, abs_of_pos hη_pos, le_rfl]
    · simp only [hou, ↓reduceIte, abs_zero]; exact le_of_lt hη_pos
  have hpos := evalNet_pos_of_zero_barrier G hcanT (fun w x => x = zeroOf hsz w)
    (obsZero hsz) (fun _ => rfl) fT c₀ η (le_of_lt hη_pos) hbound hgood_nn
    (pow_le_prod P_T _ c_fac (le_of_lt hc_fac_pos) hobs₀_fac) hbar
  rw [← hval_eq, hval_zero] at hpos
  have hlt_c0 : (Nobs : ℝ) * η < c₀ := by
    have hden : (0 : ℝ) < 2 * (Nobs : ℝ) + 2 := by positivity
    calc (Nobs : ℝ) * η ≤ (Nobs : ℝ) * (c₀ / (2 * (Nobs : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hη_lt_c0 (Nat.cast_nonneg _)
      _ < c₀ := by rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith
  linarith

/-- Refute **(O2)** at a frontier vertex `u ∈ Front \ X_T` with a child `u₀ ∈ P_T \ P_E` using
`polynomize_step_at_u` + `u₀`-difference + `evalNet_pos_of_zero_barrier`! -/
theorem refute_O2_at_u {sz : V → ℕ} {hsz : ∀ w, 2 ≤ sz w}
    {v : V} {X_E P_E X_T P_T B Done Front Touched : Finset V} {u u₀ : V}
    (hBPE : B ⊆ P_E) (hBPT : B ⊆ P_T) (hcanT : G.ancIn P_T X_T = P_T)
    (hInv : WalkInv G hsz v X_E P_E X_T P_T B ∅ ∅ (fun _ _ => 0) Done Front Touched)
    (huF : u ∈ Front) (huXT : u ∉ X_T) (hu₀PT : u₀ ∈ P_T) (hu₀PE : u₀ ∉ P_E) (huu₀ : G.dir u u₀)
    (hsz_u : Fintype.card (RowAssign (finDom sz hsz) (X_E ∪ (Finset.univ \ P_E))) + 2 ≤ sz u) :
    False := by
  have huW : u ∈ B \ X_E := hInv.front_sub huF
  have huB : u ∈ B := (Finset.mem_sdiff.mp huW).1
  have huPT : u ∈ P_T := hBPT huB
  have hu₀NotT : u₀ ∉ Touched := fun h => hu₀PE (hBPE (hInv.touched_sub h))
  have hu₀_ne_u : u₀ ≠ u := fun e => hu₀PE (e ▸ hBPE huB)
  set chActive := (Finset.univ.filter (fun w => G.dir u w)) \ (Touched ∪ ∅)
  have hch : ∀ w ∈ chActive, G.dir u w := fun w hw =>
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
  have hu₀_chA : u₀ ∈ chActive :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, huu₀⟩, by simp [hu₀NotT]⟩
  -- Pick `η > 0` small enough for `noisyAndStochTable` and `evalNet_pos_of_zero_barrier` with `c_fac = 1/2`!
  set c_fac : ℝ := 1 / 2
  set c₀ : ℝ := c_fac ^ P_T.card
  have hc₀_pos : 0 < c₀ := by positivity
  set maxSz : ℕ := Finset.univ.sup sz
  have hmaxSz_ge : ∀ w, sz w ≤ maxSz := fun w => Finset.le_sup (f := sz) (Finset.mem_univ w)
  set Nobs : ℕ := Fintype.card (ObsAssign (finDom sz hsz))
  set η : ℝ := min (1 / (4 * (maxSz : ℝ) + 4)) (c₀ / (2 * (Nobs : ℝ) + 2))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_lt_max : η ≤ 1 / (4 * (maxSz : ℝ) + 4) := min_le_left _ _
  have hη_lt_c0 : η ≤ c₀ / (2 * (Nobs : ℝ) + 2) := min_le_right _ _
  have hη1 : ∀ w, ((sz w : ℕ) : ℝ) * η < 1 / 2 := by
    intro w
    have hle : ((sz w : ℕ) : ℝ) ≤ (maxSz : ℝ) := by exact_mod_cast hmaxSz_ge w
    have hden : (0 : ℝ) < 4 * (maxSz : ℝ) + 4 := by positivity
    calc ((sz w : ℕ) : ℝ) * η ≤ (maxSz : ℝ) * (1 / (4 * (maxSz : ℝ) + 4)) :=
          mul_le_mul hle hη_lt_max (le_of_lt hη_pos) (Nat.cast_nonneg _)
      _ < 1 / 2 := by rw [mul_one_div, div_lt_iff₀ hden]; linarith
  let fBase := noisyAndStochTable G (hsz := hsz) P_T η hη_pos hη1
  obtain ⟨α, hα⟩ := polynomize_step_at_u hBPE hBPT hInv huF huXT (Finset.notMem_empty u)
    hsz_u (Finset.disjoint_empty_right _) (by intro _ h; cases h) fBase
  let k_rest : ∀ z : Front.erase u, Fin (sz z.val - 1) :=
    fun z => ⟨0, by have := hsz z.val; omega⟩
  let sA : SliceIdx G sz u (decide (u ∉ Touched)) chActive → ℝ :=
    baseSliceOf G hsz u (decide (u ∉ Touched)) chActive fBase
  let sB : SliceIdx G sz u (decide (u ∉ Touched)) chActive → ℝ := fun idx =>
    match idx with
    | .self h pa => sA (.self h pa)
    | .child w xw pa => if w.val = u₀ then 0 else sA (.child w xw pa)
  -- On `P_E`: `u₀ ∉ P_E`, so `sliceEvalNet P_E sA = sliceEvalNet P_E sB` for EVERY row `r`!
  have hPE_eq : ∀ r : RowAssign (finDom sz hsz) (X_E ∪ (Finset.univ \ P_E)),
      sliceEvalNet G hsz P_E (X_E ∪ (Finset.univ \ P_E)) Done Front Touched ∅ ∅ u chActive
        (fun _ _ => 0) fBase.val k_rest (extRow (obsZero hsz) r) sA =
      sliceEvalNet G hsz P_E (X_E ∪ (Finset.univ \ P_E)) Done Front Touched ∅ ∅ u chActive
        (fun _ _ => 0) fBase.val k_rest (extRow (obsZero hsz) r) sB := by
    intro r; unfold sliceEvalNet
    apply Finset.sum_congr rfl; intro o _
    congr 1; apply Finset.prod_congr rfl; intro w hwP
    have hwu₀ : w ≠ u₀ := fun e => hu₀PE (e ▸ hwP)
    simp only [sliceCombTable]
    split_ifs
    · rfl
    · rfl
    · unfold evalSliceVal
      by_cases hwu : w = u
      · subst hwu; simp only [↓reduceDIte]; split_ifs <;> rfl
      · simp only [hwu, ↓reduceDIte]
        by_cases hwm : w ∈ chActive
        · simp only [hwm, ↓reduceDIte]
          split_ifs
          · simp [sB, hwu₀]
          · congr 1; apply Finset.sum_congr rfl; intro x _; simp [sB, hwu₀]
        · simp [hwm]
  have hdiff_zero :
      sliceEvalNet G hsz P_T (X_T ∪ (Finset.univ \ P_T)) Done Front Touched ∅ ∅ u chActive
        (fun _ _ => 0) fBase.val k_rest (obsZero hsz) sA -
      sliceEvalNet G hsz P_T (X_T ∪ (Finset.univ \ P_T)) Done Front Touched ∅ ∅ u chActive
        (fun _ _ => 0) fBase.val k_rest (obsZero hsz) sB = 0 := by
    have hA := hα k_rest sA
    have hB := hα k_rest sB
    have hRHS : (∑ r, α r * (sliceEvalNet G hsz P_E (X_E ∪ (Finset.univ \ P_E)) Done Front Touched
        ∅ ∅ u chActive (fun _ _ => 0) fBase.val k_rest (extRow (obsZero hsz) r) sA -
        lastTermEvalNet G hsz P_E (X_E ∪ (Finset.univ \ P_E)) Done Front Touched ∅ ∅ u
          (fun _ _ => 0) fBase.val k_rest (extRow (obsZero hsz) r))) =
        (∑ r, α r * (sliceEvalNet G hsz P_E (X_E ∪ (Finset.univ \ P_E)) Done Front Touched
        ∅ ∅ u chActive (fun _ _ => 0) fBase.val k_rest (extRow (obsZero hsz) r) sB -
        lastTermEvalNet G hsz P_E (X_E ∪ (Finset.univ \ P_E)) Done Front Touched ∅ ∅ u
          (fun _ _ => 0) fBase.val k_rest (extRow (obsZero hsz) r))) :=
      Finset.sum_congr rfl (fun r _ => by rw [hPE_eq r])
    linarith
  -- Express `sliceEvalNet sA - sliceEvalNet sB` as `evalNet P_T ... fT (obsZero)`!
  let fT : V → ObsAssign (finDom sz hsz) → ℝ := fun w o =>
    if o u = zeroOf hsz u then
      if w = u₀ then
        fBase.val u₀ o - (if (o u₀).val < sz u₀ - 1 then 0 else 1)
      else if w ∈ Touched then
        walkFactor G hsz (insert u Done) (Front.erase u) ∅ k_rest w o
      else fBase.val w o
    else 0
  have hdiff_eq :
      sliceEvalNet G hsz P_T (X_T ∪ (Finset.univ \ P_T)) Done Front Touched ∅ ∅ u chActive
        (fun _ _ => 0) fBase.val k_rest (obsZero hsz) sA -
      sliceEvalNet G hsz P_T (X_T ∪ (Finset.univ \ P_T)) Done Front Touched ∅ ∅ u chActive
        (fun _ _ => 0) fBase.val k_rest (obsZero hsz) sB =
      evalNet P_T (X_T ∪ (Finset.univ \ P_T)) fT (obsZero hsz) := by
    unfold sliceEvalNet evalNet
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro o _
    by_cases hou : o u = zeroOf hsz u
    · simp only [hou, ↓reduceIte, one_mul]
      by_cases ha : AgreeOn (X_T ∪ (Finset.univ \ P_T)) o (obsZero hsz)
      · simp only [ha, ↓reduceIte, one_mul]
        rw [← Finset.mul_prod_erase P_T _ hu₀PT, ← Finset.mul_prod_erase P_T _ hu₀PT,
          ← Finset.mul_prod_erase P_T _ hu₀PT]
        have hrest : ∀ s_idx, (∀ (idx : SliceIdx G sz u (decide (u ∉ Touched)) chActive), match idx with
            | .self h pa => s_idx (.self h pa) = sA (.self h pa)
            | .child w xw pa => w.val ≠ u₀ → s_idx (.child w xw pa) = sA (.child w xw pa)) →
            ∏ w ∈ P_T.erase u₀, sliceCombTable G hsz Done Front Touched ∅ ∅ u chActive
              (fun _ _ => 0) fBase.val k_rest s_idx w o =
            ∏ w ∈ P_T.erase u₀, fT w o := by
          intro s_idx hs_eq
          apply Finset.prod_congr rfl; intro w hw
          have hwu₀ : w ≠ u₀ := Finset.ne_of_mem_erase hw
          simp only [fT, hou, hwu₀, ↓reduceIte, sliceCombTable]
          by_cases hwT : w ∈ Touched
          · simp [hwT]
          · simp only [hwT, Finset.notMem_empty, ↓reduceIte]
            by_cases hwu : w = u
            · subst hwu
              have hself : decide (w ∉ Touched) = true := decide_eq_true hwT
              unfold evalSliceVal
              simp only [↓reduceDIte, hself, hs_eq (.self hself _), sA, baseSliceOf]
              refine fBase.local_eq w _ o (by
                have hno : ¬ G.dir w w := fun h => G.acyclic w (Relation.TransGen.single h)
                simp [hno, hou]) (fun p hpw => by simp [hpw])
            · have heq_base : evalSliceVal G u (decide (u ∉ Touched)) chActive fBase.val s_idx w o =
                  evalSliceVal G u (decide (u ∉ Touched)) chActive fBase.val sA w o := by
                unfold evalSliceVal; simp only [hwu, ↓reduceDIte]
                by_cases hwm : w ∈ chActive
                · simp only [hwm, ↓reduceDIte]
                  split_ifs
                  · exact hs_eq (.child ⟨w, hwm⟩ _ _) hwu₀
                  · congr 1; apply Finset.sum_congr rfl; intro x _
                    exact hs_eq (.child ⟨w, hwm⟩ x _) hwu₀
                · simp [hwm]
              rw [heq_base]
              exact evalSliceVal_baseSliceOf G hsz u _ chActive hch fBase w o hou hwu
        rw [hrest sA (by intro idx; cases idx <;> simp),
          hrest sB (by intro idx; cases idx with | self _ _ => rfl | child w xw pa => intro h; simp [sB, h])]
        have hu₀A : sliceCombTable G hsz Done Front Touched ∅ ∅ u chActive
            (fun _ _ => 0) fBase.val k_rest sA u₀ o = fBase.val u₀ o := by
          simp only [sliceCombTable, hu₀NotT, Finset.notMem_empty, ↓reduceIte]
          exact evalSliceVal_baseSliceOf G hsz u _ chActive hch fBase u₀ o hou hu₀_ne_u
        have hu₀B : sliceCombTable G hsz Done Front Touched ∅ ∅ u chActive
            (fun _ _ => 0) fBase.val k_rest sB u₀ o =
            if (o u₀).val < sz u₀ - 1 then 0 else 1 := by
          simp only [sliceCombTable, hu₀NotT, Finset.notMem_empty, ↓reduceIte]
          unfold evalSliceVal
          simp only [hu₀_ne_u, ↓reduceDIte, hu₀_chA, ↓reduceDIte]
          split_ifs <;> simp [sB]
        rw [hu₀A, hu₀B]
        simp only [fT, hou, ↓reduceIte]; ring
      · simp [ha]
    · simp only [hou, ↓reduceIte, zero_mul, sub_self]
      rw [Finset.prod_eq_zero huPT (by simp [fT, hou]), mul_zero]
  -- Apply `evalNet_pos_of_zero_barrier` to `fT`!
  have hbound : ∀ w ∈ P_T, ∀ o, |fT w o| ≤ 1 := by
    intro w _ o; dsimp only [fT]
    by_cases hou : o u = zeroOf hsz u
    · simp only [hou, ↓reduceIte]
      by_cases hwu₀ : w = u₀
      · subst hwu₀; simp only [↓reduceIte]
        have hpos := fBase.pos w o
        have hle1 : fBase.val w o ≤ 1 := by
          have := noisyAndStochTable_le_one G P_T η hη_pos hη1 w o
          rwa [abs_of_pos hpos] at this
        split_ifs
        · rw [sub_zero, abs_of_pos hpos]; exact hle1
        · rw [abs_le]; constructor <;> linarith
      · simp only [hwu₀, ↓reduceIte]
        by_cases hwT : w ∈ Touched
        · simp only [hwT, ↓reduceIte]; exact abs_walkFactor_le_one G hsz _ _ ∅ _ w o
        · simp only [hwT, ↓reduceIte]; exact noisyAndStochTable_le_one G P_T η hη_pos hη1 w o
    · simp [hou]
  have hobs₀_fac : ∀ w ∈ P_T, c_fac ≤ fT w (obsZero hsz) := by
    intro w hwP; dsimp only [fT]
    have hu0 : obsZero hsz u = zeroOf hsz u := rfl
    simp only [hu0, ↓reduceIte]
    have hfbase_ge : c_fac ≤ fBase.val w (obsZero hsz) := by
      dsimp only [fBase, noisyAndStochTable]
      have hall : ∀ p ∈ P_T, G.dir p w → obsZero hsz p = ⟨0, by have := hsz p; omega⟩ :=
        fun _ _ _ => rfl
      have hw0 : obsZero hsz w = ⟨0, by have := hsz w; omega⟩ := rfl
      rw [if_pos hwP, if_pos hall, if_pos hw0]
      have h1 : ((sz w - 1 : ℕ) : ℝ) * η < 1 / 2 := by
        have hle : ((sz w - 1 : ℕ) : ℝ) ≤ ((sz w : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ 1
        nlinarith [hη1 w]
      dsimp only [c_fac]; linarith
    by_cases hwu₀ : w = u₀
    · subst hwu₀
      have hlt : (obsZero hsz w).val < sz w - 1 := by dsimp [obsZero, zeroOf]; have := hsz w; omega
      simp only [↓reduceIte, hlt, sub_zero]; exact hfbase_ge
    · simp only [hwu₀, ↓reduceIte]
      by_cases hwT : w ∈ Touched
      · simp only [hwT, ↓reduceIte]; rw [walkFactor_zero_obsZero]; norm_num [c_fac]
      · simp only [hwT, ↓reduceIte]; exact hfbase_ge
  have hgood_nn : ∀ o, AgreeOn (X_T ∪ (Finset.univ \ P_T)) o (obsZero hsz) →
      (∀ w ∈ P_T, o w = zeroOf hsz w) → 0 ≤ ∏ w ∈ P_T, fT w o := by
    intro o _ hall
    apply Finset.prod_nonneg; intro w hwP
    dsimp only [fT]; rw [if_pos (hall u huPT)]
    by_cases hwu₀ : w = u₀
    · subst hwu₀
      have hlt : (o w).val < sz w - 1 := by rw [hall w hwP]; dsimp [zeroOf]; have := hsz w; omega
      simp only [↓reduceIte, hlt, sub_zero]; exact le_of_lt (fBase.pos w o)
    · simp only [hwu₀, ↓reduceIte]
      by_cases hwT : w ∈ Touched
      · simp only [hwT, ↓reduceIte]
        have h1 : walkFactor G hsz (insert u Done) (Front.erase u) ∅ k_rest w o =
            if ∀ p, G.dir p w → o p = zeroOf hsz p then 1 else 0 := by
          unfold walkFactor
          have hs : selfMask hsz (insert u Done) (Front.erase u) k_rest w o = 1 := by
            unfold selfMask; by_cases hwF : w ∈ Front.erase u
            · simp [hwF, hall w hwP, k_rest, probeOf, zeroOf]
            · simp only [hwF, ↓reduceDIte, hall w hwP, ↓reduceIte]; split_ifs <;> rfl
          rw [hs, one_mul]; unfold paMask
          have hpr0 : ∀ (z : V) (hz : z ∈ Front.erase u), probeOf z (k_rest ⟨z, hz⟩) = zeroOf hsz z :=
            fun _ _ => Fin.ext rfl
          split_ifs with hpa
          · apply Finset.prod_eq_one; intro p hp
            have hpw : G.dir p w := (Finset.mem_filter.mp hp).2
            by_cases hpF : p ∈ Front.erase u
            · simp [hpF, hpr0 p hpF, hpa p hpw]
            · simp [hpF, hpa p hpw]
          · push Not at hpa; obtain ⟨p, hpw, hpne⟩ := hpa
            apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpw⟩)
            by_cases hpF : p ∈ Front.erase u
            · simp [hpF, hpr0 p hpF, hpne]
            · simp [hpF, hpne]
        rw [h1]; split_ifs <;> norm_num
      · simp only [hwT, ↓reduceIte]; exact le_of_lt (fBase.pos w o)
  have hbar : ∀ w ∈ P_T, ∀ o, o w = zeroOf hsz w →
      (∃ p ∈ P_T, G.dir p w ∧ o p ≠ zeroOf hsz p) → |fT w o| ≤ η := by
    intro w hwP o how ⟨p, hpP, hpw, hpne⟩
    dsimp only [fT]
    by_cases hou : o u = zeroOf hsz u
    · simp only [hou, ↓reduceIte]
      have hfbase_eta : |fBase.val w o| ≤ η := by
        dsimp only [fBase, noisyAndStochTable]
        have hnot : ¬ ∀ q ∈ P_T, G.dir q w → o q = ⟨0, by have := hsz q; omega⟩ :=
          fun h => hpne (h p hpP hpw)
        have how' : o w = ⟨0, by have := hsz w; omega⟩ := how
        simp only [hwP, hnot, how', ↓reduceIte, abs_of_pos hη_pos, le_rfl]
      by_cases hwu₀ : w = u₀
      · subst hwu₀
        have hlt : (o w).val < sz w - 1 := by rw [how]; dsimp [zeroOf]; have := hsz w; omega
        simp only [↓reduceIte, hlt, sub_zero]; exact hfbase_eta
      · simp only [hwu₀, ↓reduceIte]
        by_cases hwT : w ∈ Touched
        · simp only [hwT, ↓reduceIte]
          rw [walkFactor_zero_eq_zero_of_pa_ne G hsz _ _ ∅ w p hpw (Finset.notMem_empty p) o hpne, abs_zero]
          exact le_of_lt hη_pos
        · simp only [hwT, ↓reduceIte]; exact hfbase_eta
    · simp only [hou, ↓reduceIte, abs_zero]; exact le_of_lt hη_pos
  have hpos := evalNet_pos_of_zero_barrier G hcanT (fun w x => x = zeroOf hsz w)
    (obsZero hsz) (fun _ => rfl) fT c₀ η (le_of_lt hη_pos) hbound hgood_nn
    (pow_le_prod P_T _ c_fac (by positivity) hobs₀_fac) hbar
  rw [← hdiff_eq, hdiff_zero] at hpos
  have hlt_c0 : (Nobs : ℝ) * η < c₀ := by
    have hden : (0 : ℝ) < 2 * (Nobs : ℝ) + 2 := by positivity
    calc (Nobs : ℝ) * η ≤ (Nobs : ℝ) * (c₀ / (2 * (Nobs : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hη_lt_c0 (Nat.cast_nonneg _)
      _ < c₀ := by rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith
  linarith

/-- **Unified Refutation of `(O1) ∨ (O2)` (`refute_O1_or_O2`):**
Walks `B` until hitting the first frontier vertex `u` with either `u ∈ X_T` or
`∃ u₀ ∈ P_T \ P_E, G.dir u u₀`, and fires `refute_O1_at_u` or `refute_O2_at_u`! -/
theorem refute_O1_or_O2 [IsEmpty U] {v : V} {X_E P_E X_T P_T : Finset V}
    (hvE : v ∈ P_E) (hvT : v ∈ P_T) (hcanT : G.ancIn P_T X_T = P_T)
    (hO12 : let B := r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v
      let W_B := B \ X_E
      (∃ w ∈ W_B, w ∈ X_T) ∨ (∃ w ∈ W_B, ∃ u ∈ P_T \ P_E, G.dir w u)) :
    ¬ PGIdentifiable G (insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V)))
      X_T (Finset.univ \ P_T) := by
  intro hid
  set B := r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v
  set W_B := B \ X_E
  have hvB : v ∈ B := self_mem_r4Comp G (Finset.mem_inter.mpr ⟨hvE, hvT⟩)
  have hBPE : B ⊆ P_E := (r4Comp_subset G _ _ _).trans Finset.inter_subset_left
  have hBPT : B ⊆ P_T := (r4Comp_subset G _ _ _).trans Finset.inter_subset_right
  -- Size assignment: `2` outside `W_B`, `2 ^ |V| + 3` on `W_B`!
  let sz : V → ℕ := fun w => if w ∈ W_B then 2 ^ Fintype.card V + 3 else 2
  have hsz : ∀ w, 2 ≤ sz w := fun w => by
    dsimp only [sz]; split_ifs
    · exact Nat.le_trans (by norm_num : 2 ≤ 3) (Nat.le_add_left 3 _)
    · exact le_rfl
  have hsz_W : ∀ u ∈ W_B,
      Fintype.card (RowAssign (finDom sz hsz) (X_E ∪ (Finset.univ \ P_E))) + 3 ≤ sz u := by
    intro u hu
    rw [card_rowAssign_finDom]
    have hprod : ∏ w ∈ X_E ∪ (Finset.univ \ P_E), sz w = 2 ^ (X_E ∪ (Finset.univ \ P_E)).card := by
      have h2 : ∀ w ∈ X_E ∪ (Finset.univ \ P_E), sz w = 2 := by
        intro w hw
        have hwNotW : w ∉ W_B := by
          intro hwW
          rcases Finset.mem_union.mp hw with h1 | h2
          · exact (Finset.mem_sdiff.mp hwW).2 h1
          · exact (Finset.mem_sdiff.mp h2).2 (hBPE (Finset.mem_sdiff.mp hwW).1)
        simp [sz, hwNotW]
      rw [Finset.prod_congr rfl h2, Finset.prod_const]
    rw [hprod]
    have hle : 2 ^ (X_E ∪ (Finset.univ \ P_E)).card ≤ 2 ^ Fintype.card V :=
      Nat.pow_le_pow_right (by norm_num) (Finset.card_le_univ _)
    simp only [sz, hu, ↓reduceIte]; omega
  let Inv : Finset V → Finset V → Finset V → Prop := fun Done _ _ =>
    ∀ w ∈ Done, w ∉ X_T ∧ ∀ u₀ ∈ P_T \ P_E, ¬ G.dir w u₀
  let Stop : Finset V → Finset V → Finset V → Prop := fun _ Front _ =>
    ∃ u ∈ Front, u ∈ X_T ∨ ∃ u₀ ∈ P_T \ P_E, G.dir u u₀
  have hInv₀ := init_walk (G := G) (sz := sz) (hsz := hsz) (qIgnore := ∅) (B := B) hvE hvT hvB hid
  obtain ⟨Done', Front', Touched', hInv', hAux', hEnd⟩ :=
    walk_to_stop_or_full hBPE hBPT (Finset.disjoint_empty_right _)
      (fun u hu => by have := hsz_W u hu; omega) (Finset.disjoint_empty_right _)
      (by intro _ _ _ h; cases h) Inv Stop
      (by
        intro Done Front Touched hInv hAux hNotStop hFne
        obtain ⟨u, huF⟩ := hFne
        have huGood : ¬ (u ∈ X_T ∨ ∃ u₀ ∈ P_T \ P_E, G.dir u u₀) :=
          fun h => hNotStop ⟨u, huF, h⟩
        push Not at huGood
        obtain ⟨huXT, huNoExit⟩ := huGood
        have huW : u ∈ W_B := hInv.front_sub huF
        have huB : u ∈ B := (Finset.mem_sdiff.mp huW).1
        have huXE : u ∉ X_E := (Finset.mem_sdiff.mp huW).2
        have huPT : u ∈ P_T := hBPT huB
        -- Since `u ∈ P_T = G.ancIn P_T X_T` and `u ∉ X_T`, `u` has a child `c₀ ∈ P_T`!
        obtain ⟨c₀, hc₀PT, huc₀⟩ := exists_child_of_mem_ancIn_not_mem G (hcanT.symm ▸ huPT) huXT
        have hc₀PE : c₀ ∈ P_E := by
          by_contra hc₀Not
          exact huNoExit c₀ (Finset.mem_sdiff.mpr ⟨hc₀PT, hc₀Not⟩) huc₀
        have hc₀B : c₀ ∈ B := by
          have hvu := ((mem_r4Comp_iff G).mp huB).2
          have hvc₀ : Relation.ReflTransGen (r4Adj G (X_E ∩ P_T) (P_E ∩ P_T)) v c₀ :=
            Relation.ReflTransGen.tail hvu (Or.inl ⟨Finset.mem_inter.mpr ⟨hBPE huB, huPT⟩,
              Finset.mem_inter.mpr ⟨hc₀PE, hc₀PT⟩, fun h => huXE (Finset.mem_inter.mp h).1, huc₀⟩)
          exact (mem_r4Comp_iff G).mpr ⟨Finset.mem_inter.mpr ⟨hc₀PE, hc₀PT⟩, hvc₀⟩
        refine ⟨u, huF, huXT, ⟨c₀, hc₀B, huc₀⟩, fun w hw => ?_⟩
        rcases Finset.mem_insert.mp hw with rfl | hd
        · exact ⟨huXT, huNoExit⟩
        · exact hAux w hd)
      hInv₀ (by intro _ h; cases h)
  rcases hEnd with ⟨u, huF, huXT | ⟨u₀, hu₀, huu₀⟩⟩ | hFempty
  · exact refute_O1_at_u hBPE hBPT hcanT hInv' huF huXT (hsz_W u (hInv'.front_sub huF))
  · exact refute_O2_at_u hBPE hBPT hcanT hInv' huF (by
      by_contra huXT
      exact refute_O1_at_u hBPE hBPT hcanT hInv' huF huXT (hsz_W u (hInv'.front_sub huF)))
      (Finset.mem_sdiff.mp hu₀).1 (Finset.mem_sdiff.mp hu₀).2 huu₀
      (by have := hsz_W u (hInv'.front_sub huF); omega)
  · subst hFempty
    obtain ⟨hDone, _⟩ := hInv'.covers_all hvB r4Comp_inter_conn
    rcases hO12 with ⟨w, hwW, hwXT⟩ | ⟨w, hwW, u₀, hu₀, hwu₀⟩
    · exact (hAux' w (hDone.symm ▸ hwW)).1 hwXT
    · exact (hAux' w (hDone.symm ▸ hwW)).2 u₀ hu₀ hwu₀

end RefuteO1O2

/-! ### Part 3: Refutation of Obstruction (O3) -/

section RefuteO3

variable {G : SemiMarkovianGraph V U}

/-- **General `(O3)` Refutation from a Walk Stop (`refute_O3_of_walk`):**
Works on ANY ADMG `G` and ANY `B ⊆ P_E ∩ P_T` given a walk stopping at `b ∉ Touched'` with
`u ∈ Front'` and `b = u ∨ G.dir u b`! -/
theorem refute_O3_of_walk {v q b : V} {X_E P_E X_T P_T B : Finset V}
    (hBPE : B ⊆ P_E) (hBPT : B ⊆ P_T) (hcanT : G.ancIn P_T X_T = P_T)
    (hnoO1 : ∀ w ∈ B \ X_E, w ∉ X_T)
    (hqPE : q ∈ P_E) (hqXE : q ∉ X_E) (hqPT : q ∉ P_T)
    (hbB : b ∈ B) (hqb : G.dir q b)
    (hWalk : ∀ (sz : V → ℕ) (hsz : ∀ w, 2 ≤ sz w),
      (∀ u ∈ B \ X_E, Fintype.card (RowAssign (finDom sz hsz) (X_E ∪ (Finset.univ \ P_E))) + 2 ≤ sz u) →
      ∃ Done' Front' Touched',
        WalkInv G hsz v X_E P_E X_T P_T B {q} ∅ (fun _ _ => 0) Done' Front' Touched' ∧
        b ∉ Touched' ∧ ∃ u ∈ Front', b = u ∨ G.dir u b) :
    False := by
  set W_B := B \ X_E
  have hbPT : b ∈ P_T := hBPT hbB
  have hqNotB : q ∉ B := fun h => hqPT (hBPT h)
  -- Size assignment: `2` outside `W_B` (so `sz q = 2`!), `2 ^ |V| + 2` on `W_B`!
  let sz : V → ℕ := fun w => if w ∈ W_B then 2 ^ Fintype.card V + 2 else 2
  have hsz : ∀ w, 2 ≤ sz w := fun w => by
    dsimp only [sz]; split_ifs
    · exact Nat.le_add_left 2 _
    · exact le_rfl
  have hsz_q : sz q = 2 := by
    have hqNotW : q ∉ W_B := fun h => hqNotB (Finset.mem_sdiff.mp h).1
    simp [sz, hqNotW]
  have hsz_W : ∀ u ∈ W_B,
      Fintype.card (RowAssign (finDom sz hsz) (X_E ∪ (Finset.univ \ P_E))) + 2 ≤ sz u := by
    intro u hu
    rw [card_rowAssign_finDom]
    have hprod : ∏ w ∈ X_E ∪ (Finset.univ \ P_E), sz w = 2 ^ (X_E ∪ (Finset.univ \ P_E)).card := by
      have h2 : ∀ w ∈ X_E ∪ (Finset.univ \ P_E), sz w = 2 := by
        intro w hw
        have hwNotW : w ∉ W_B := fun hwW => by
          rcases Finset.mem_union.mp hw with h1 | h2
          · exact (Finset.mem_sdiff.mp hwW).2 h1
          · exact (Finset.mem_sdiff.mp h2).2 (hBPE (Finset.mem_sdiff.mp hwW).1)
        simp [sz, hwNotW]
      rw [Finset.prod_congr rfl h2, Finset.prod_const]
    rw [hprod]
    have hle : 2 ^ (X_E ∪ (Finset.univ \ P_E)).card ≤ 2 ^ Fintype.card V :=
      Nat.pow_le_pow_right (by norm_num) (Finset.card_le_univ _)
    simp only [sz, hu, ↓reduceIte]; omega
  have hqDisjW : Disjoint W_B ({q} : Finset V) :=
    Finset.disjoint_singleton_right.mpr (fun h => hqNotB (Finset.mem_sdiff.mp h).1)
  obtain ⟨Done', Front', Touched', hInv', hbNotT, u, huF, hbu_cases⟩ := hWalk sz hsz hsz_W
  · have huW : u ∈ W_B := hInv'.front_sub huF
    have huB : u ∈ B := (Finset.mem_sdiff.mp huW).1
    have huPT : u ∈ P_T := hBPT huB
    have huXT : u ∉ X_T := hnoO1 u huW
    have huq : u ∉ ({q} : Finset V) := Finset.disjoint_left.mp hqDisjW huW
    have hqu : q ≠ u := fun e => hqNotB (e ▸ huB)
    set chActive := (Finset.univ.filter (fun w => G.dir u w)) \ (Touched' ∪ ∅)
    have hch : ∀ w ∈ chActive, G.dir u w := fun w hw =>
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
    -- Pick tiny `η > 0` for `noisyAndStochTable` and `evalNet_pos_of_zero_barrier` with `c_fac = 1/2`!
    set c_fac : ℝ := 1 / 2
    set c₀ : ℝ := c_fac ^ P_T.card
    have hc₀_pos : 0 < c₀ := by positivity
    set maxSz : ℕ := Finset.univ.sup sz
    have hmaxSz_ge : ∀ w, sz w ≤ maxSz := fun w => Finset.le_sup (f := sz) (Finset.mem_univ w)
    set Nobs : ℕ := Fintype.card (ObsAssign (finDom sz hsz))
    set η : ℝ := min (1 / (4 * (maxSz : ℝ) + 4)) (c₀ / (2 * (Nobs : ℝ) + 2))
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    have hη_lt_max : η ≤ 1 / (4 * (maxSz : ℝ) + 4) := min_le_left _ _
    have hη_lt_c0 : η ≤ c₀ / (2 * (Nobs : ℝ) + 2) := min_le_right _ _
    have hη1 : ∀ w, ((sz w : ℕ) : ℝ) * η < 1 / 2 := by
      intro w
      have hle : ((sz w : ℕ) : ℝ) ≤ (maxSz : ℝ) := by exact_mod_cast hmaxSz_ge w
      have hden : (0 : ℝ) < 4 * (maxSz : ℝ) + 4 := by positivity
      calc ((sz w : ℕ) : ℝ) * η ≤ (maxSz : ℝ) * (1 / (4 * (maxSz : ℝ) + 4)) :=
            mul_le_mul hle hη_lt_max (le_of_lt hη_pos) (Nat.cast_nonneg _)
        _ < 1 / 2 := by rw [mul_one_div, div_lt_iff₀ hden]; linarith
    let fBase := noisyAndStochTable G (hsz := hsz) P_T η hη_pos hη1
    obtain ⟨α, hα⟩ := polynomize_step_at_u hBPE hBPT hInv' huF huXT huq
      (hsz_W u huW) (Finset.disjoint_empty_right _) (by intro _ h; cases h) fBase
    let k_rest : ∀ z : Front'.erase u, Fin (sz z.val - 1) :=
      fun z => ⟨0, by have := hsz z.val; omega⟩
    let sBase := baseSliceOf G hsz u (decide (u ∉ Touched')) chActive fBase
    -- Build `sA` (`o q = 0`) and `sB` (`o q = 1`) differing ONLY at `b`!
    let sA : SliceIdx G sz u (decide (u ∉ Touched')) chActive → ℝ := fun idx =>
      match idx with
      | .self h pa =>
        if hbu : b = u then
          if pa ⟨q, hbu ▸ hqb⟩ = zeroOf hsz q ∧
              (∀ p : {p // G.dir p u}, p.val ≠ q → p.val ∈ P_T → pa p = zeroOf hsz p.val)
          then 1 else 0
        else sBase (.self h pa)
      | .child w xw pa =>
        if hwb : w.val = b then
          if xw.val = 0 ∧ pa ⟨q, hwb.symm ▸ hqb, hqu⟩ = zeroOf hsz q ∧
              (∀ p : {p // G.dir p w.val ∧ p ≠ u}, p.val ≠ q → p.val ∈ P_T → pa p = zeroOf hsz p.val)
          then 1 else 0
        else sBase (.child w xw pa)
    let sB : SliceIdx G sz u (decide (u ∉ Touched')) chActive → ℝ := fun idx =>
      match idx with
      | .self h pa =>
        if hbu : b = u then
          if pa ⟨q, hbu ▸ hqb⟩ = oneOf hsz q ∧
              (∀ p : {p // G.dir p u}, p.val ≠ q → p.val ∈ P_T → pa p = zeroOf hsz p.val)
          then 1 else 0
        else sBase (.self h pa)
      | .child w xw pa =>
        if hwb : w.val = b then
          if xw.val = 0 ∧ pa ⟨q, hwb.symm ▸ hqb, hqu⟩ = oneOf hsz q ∧
              (∀ p : {p // G.dir p w.val ∧ p ≠ u}, p.val ≠ q → p.val ∈ P_T → pa p = zeroOf hsz p.val)
          then 1 else 0
        else sBase (.child w xw pa)
    -- Involution `flipQ` swapping `o q : 0 ↔ 1` (since `sz q = 2`!)
    let swapQ : Fin (sz q) → Fin (sz q) := fun x =>
      if x = zeroOf hsz q then oneOf hsz q else zeroOf hsz q
    have hswapQ_inv : ∀ x, swapQ (swapQ x) = x := by
      intro x; dsimp only [swapQ]
      by_cases hx : x = zeroOf hsz q
      · simp [hx, (zeroOf_ne_oneOf hsz q).symm]
      · have hx1 : x = oneOf hsz q := by
          apply Fin.ext; dsimp [oneOf]
          have hne0 : x.val ≠ 0 := fun e => hx (Fin.ext e)
          have := x.isLt; omega
        simp [hx, hx1]
    let flipQ : ObsAssign (finDom sz hsz) ≃ ObsAssign (finDom sz hsz) :=
      { toFun := fun o => Function.update o q (swapQ (o q))
        invFun := fun o => Function.update o q (swapQ (o q))
        left_inv := fun o => by
          funext w; by_cases h : w = q
          · subst h; simp [hswapQ_inv]
          · simp [h]
        right_inv := fun o => by
          funext w; by_cases h : w = q
          · subst h; simp [hswapQ_inv]
          · simp [h] }
    -- Prove `sliceEvalNet P_E sA = sliceEvalNet P_E sB` for EVERY row `r` by `flipQ`!
    have hPE_eq : ∀ r : RowAssign (finDom sz hsz) (X_E ∪ (Finset.univ \ P_E)),
        sliceEvalNet G hsz P_E (X_E ∪ (Finset.univ \ P_E)) Done' Front' Touched' {q} ∅ u chActive
          (fun _ _ => 0) fBase.val k_rest (extRow (obsZero hsz) r) sA =
        sliceEvalNet G hsz P_E (X_E ∪ (Finset.univ \ P_E)) Done' Front' Touched' {q} ∅ u chActive
          (fun _ _ => 0) fBase.val k_rest (extRow (obsZero hsz) r) sB := by
      intro r; unfold sliceEvalNet
      refine Fintype.sum_equiv flipQ _ _ (fun o => ?_)
      have hu_eq : flipQ o u = o u := by simp [flipQ, hqu.symm]
      have hqNotUE : q ∉ X_E ∪ (Finset.univ \ P_E) := by simp [hqXE, hqPE]
      have hag_iff : AgreeOn (X_E ∪ (Finset.univ \ P_E)) (flipQ o) (extRow (obsZero hsz) r) ↔
          AgreeOn (X_E ∪ (Finset.univ \ P_E)) o (extRow (obsZero hsz) r) := by
        constructor <;> intro h w hw
        · have hwq : w ≠ q := fun e => hqNotUE (e ▸ hw)
          simpa [flipQ, Function.update_of_ne hwq] using h w hw
        · have hwq : w ≠ q := fun e => hqNotUE (e ▸ hw)
          simpa [flipQ, Function.update_of_ne hwq] using h w hw
      simp only [hu_eq, hag_iff]
      congr 1
      apply Finset.prod_congr rfl; intro w _
      have hfq_ne : ∀ z, z ≠ q → flipQ o z = o z := fun z hz => by simp [flipQ, hz]
      have hfBase_q : ∀ z, fBase.val z (flipQ o) = fBase.val z o := by
        intro z
        by_cases hzP : z ∈ P_T
        · have hzq : z ≠ q := fun e => hqPT (e ▸ hzP)
          dsimp only [fBase, noisyAndStochTable]
          have hpa_iff : (∀ p ∈ P_T, G.dir p z → flipQ o p = ⟨0, by have := hsz p; omega⟩) ↔
              (∀ p ∈ P_T, G.dir p z → o p = ⟨0, by have := hsz p; omega⟩) := by
            constructor <;> intro h p hp hpz
            · have hpq : p ≠ q := fun e => hqPT (e ▸ hp)
              simpa [hfq_ne p hpq] using h p hp hpz
            · have hpq : p ≠ q := fun e => hqPT (e ▸ hp)
              simpa [hfq_ne p hpq] using h p hp hpz
          simp only [hzP, hpa_iff, hfq_ne z hzq, ↓reduceIte]
        · simp [fBase, noisyAndStochTable, hzP]
      simp only [sliceCombTable]
      by_cases hwT : w ∈ Touched'
      · simp only [hwT, ↓reduceIte]
        have hwq : w ≠ q := fun e => hqNotB (e ▸ hInv'.touched_sub hwT)
        unfold walkFactor
        congr 1
        · unfold selfMask; simp [hfq_ne w hwq]
        · unfold paMask
          apply Finset.prod_congr rfl; intro p _
          by_cases hpq : p = q
          · subst hpq; simp
          · simp [hfq_ne p hpq]
      · simp only [hwT, Finset.notMem_empty, ↓reduceIte]
        have hswap_eq1 : swapQ (o q) = oneOf hsz q ↔ o q = zeroOf hsz q := by
          dsimp only [swapQ]
          by_cases hx : o q = zeroOf hsz q
          · simp [hx]
          · have hx1 : o q = oneOf hsz q := by
              apply Fin.ext; dsimp [oneOf]
              have hne0 : (o q).val ≠ 0 := fun e => hx (Fin.ext e)
              have := (o q).isLt; omega
            simp [hx, hx1, zeroOf_ne_oneOf hsz q]
        unfold evalSliceVal
        by_cases hwu : w = u
        · subst hwu; simp only [↓reduceDIte]
          by_cases hself : decide (w ∉ Touched') = true
          · simp only [hself, ↓reduceDIte, sA, sB]
            by_cases hbu : b = w
            · simp only [hbu, ↓reduceDIte]
              have hq_iff : o q = zeroOf hsz q ↔ flipQ o q = oneOf hsz q := by
                simpa [flipQ] using hswap_eq1.symm
              have hp_iff : (∀ p : {p // G.dir p w}, p.val ≠ q → p.val ∈ P_T → o p.val = zeroOf hsz p.val) ↔
                  (∀ p : {p // G.dir p w}, p.val ≠ q → p.val ∈ P_T → flipQ o p.val = zeroOf hsz p.val) := by
                constructor <;> intro h p hpq hpP
                · simpa [hfq_ne p.val hpq] using h p hpq hpP
                · simpa [hfq_ne p.val hpq] using h p hpq hpP
              simp only [hq_iff, hp_iff]
            · simp only [hbu, ↓reduceDIte, sBase, baseSliceOf]
              dsimp only [fBase, noisyAndStochTable]
              have hpa_iff : (∀ p ∈ P_T, G.dir p w →
                  (if hz : G.dir p w then o p else zeroOf hsz p) = ⟨0, by have := hsz p; omega⟩) ↔
                  (∀ p ∈ P_T, G.dir p w →
                  (if hz : G.dir p w then flipQ o p else zeroOf hsz p) = ⟨0, by have := hsz p; omega⟩) := by
                constructor <;> intro h p hp hpw
                · have hpq : p ≠ q := fun e => hqPT (e ▸ hp)
                  simpa [hpw, hfq_ne p hpq] using h p hp hpw
                · have hpq : p ≠ q := fun e => hqPT (e ▸ hp)
                  simpa [hpw, hfq_ne p hpq] using h p hp hpw
              have hno : ¬ G.dir w w := fun h => G.acyclic w (Relation.TransGen.single h)
              simp only [huPT, hpa_iff, hno, ↓reduceDIte, ↓reduceIte]
          · simp only [hself, ↓reduceDIte]; exact (hfBase_q w).symm
        · simp only [hwu, ↓reduceDIte]
          by_cases hwm : w ∈ chActive
          · simp only [hwm, ↓reduceDIte]
            by_cases hwb : w = b
            · subst hwb
              have hwq : w ≠ q := fun e => hqNotB (e ▸ hbB)
              rw [hfq_ne w hwq]
              have hq_iff : o q = zeroOf hsz q ↔ flipQ o q = oneOf hsz q := by
                simpa [flipQ] using hswap_eq1.symm
              have hp_iff : (∀ p : {p // G.dir p w ∧ p ≠ u}, p.val ≠ q → p.val ∈ P_T →
                    o p.val = zeroOf hsz p.val) ↔
                  (∀ p : {p // G.dir p w ∧ p ≠ u}, p.val ≠ q → p.val ∈ P_T →
                    flipQ o p.val = zeroOf hsz p.val) := by
                constructor <;> intro h p hpq hpP
                · simpa [hfq_ne p.val hpq] using h p hpq hpP
                · simpa [hfq_ne p.val hpq] using h p hpq hpP
              split_ifs
              · simp only [sA, sB, ↓reduceDIte, hq_iff, hp_iff]
              · congr 1; apply Finset.sum_congr rfl; intro x _
                simp only [sA, sB, ↓reduceDIte, hq_iff, hp_iff]
            · have hchild_eq : ∀ x : Fin (sz w - 1),
                  sA (.child ⟨w, hwm⟩ x (fun p => o p.val)) =
                  sB (.child ⟨w, hwm⟩ x (fun p => flipQ o p.val)) := by
                intro x
                simp only [sA, sB, hwb, ↓reduceDIte, sBase, baseSliceOf]
                dsimp only [fBase, noisyAndStochTable]
                by_cases hwP : w ∈ P_T
                · have hpa_iff : (∀ p ∈ P_T, G.dir p w →
                      (if hzw : p = w then hzw ▸ probeOf w x else if hzu : p = u then hzu ▸ zeroOf hsz u
                       else if hz : G.dir p w ∧ p ≠ u then o p else zeroOf hsz p) =
                        ⟨0, by have := hsz p; omega⟩) ↔
                      (∀ p ∈ P_T, G.dir p w →
                      (if hzw : p = w then hzw ▸ probeOf w x else if hzu : p = u then hzu ▸ zeroOf hsz u
                       else if hz : G.dir p w ∧ p ≠ u then flipQ o p else zeroOf hsz p) =
                        ⟨0, by have := hsz p; omega⟩) := by
                    constructor <;> intro h p hp hpw
                    · have hpq : p ≠ q := fun e => hqPT (e ▸ hp)
                      simpa [hfq_ne p hpq] using h p hp hpw
                    · have hpq : p ≠ q := fun e => hqPT (e ▸ hp)
                      simpa [hfq_ne p hpq] using h p hp hpw
                  rw [if_pos hwP, if_pos hwP]
                  exact if_congr hpa_iff (by simp) (by simp)
                · simp [hwP]
              by_cases hwq : w = q
              · subst hwq
                have hconstA : ∀ x pa, sA (.child ⟨w, hwm⟩ x pa) = 1 / ((sz w : ℕ) : ℝ) := fun x pa => by
                  simp [sA, hwb, sBase, baseSliceOf, fBase, noisyAndStochTable, hqPT]
                have hconstB : ∀ x pa, sB (.child ⟨w, hwm⟩ x pa) = 1 / ((sz w : ℕ) : ℝ) := fun x pa => by
                  simp [sB, hwb, sBase, baseSliceOf, fBase, noisyAndStochTable, hqPT]
                split_ifs with h1 h2 <;> simp [hconstA, hconstB, hsz_q] <;> norm_num
              · rw [hfq_ne w hwq]
                split_ifs with hx
                · exact hchild_eq ⟨(o w).val, hx⟩
                · congr 1; apply Finset.sum_congr rfl; intro x _; exact hchild_eq x
          · simp only [hwm, ↓reduceDIte]; exact (hfBase_q w).symm
    have hdiff_zero :
        sliceEvalNet G hsz P_T (X_T ∪ (Finset.univ \ P_T)) Done' Front' Touched' {q} ∅ u chActive
          (fun _ _ => 0) fBase.val k_rest (obsZero hsz) sA -
        sliceEvalNet G hsz P_T (X_T ∪ (Finset.univ \ P_T)) Done' Front' Touched' {q} ∅ u chActive
          (fun _ _ => 0) fBase.val k_rest (obsZero hsz) sB = 0 := by
      have hA := hα k_rest sA
      have hB := hα k_rest sB
      have hRHS : (∑ r, α r * (sliceEvalNet G hsz P_E (X_E ∪ (Finset.univ \ P_E)) Done' Front' Touched'
          {q} ∅ u chActive (fun _ _ => 0) fBase.val k_rest (extRow (obsZero hsz) r) sA -
          lastTermEvalNet G hsz P_E (X_E ∪ (Finset.univ \ P_E)) Done' Front' Touched' {q} ∅ u
            (fun _ _ => 0) fBase.val k_rest (extRow (obsZero hsz) r))) =
          (∑ r, α r * (sliceEvalNet G hsz P_E (X_E ∪ (Finset.univ \ P_E)) Done' Front' Touched'
          {q} ∅ u chActive (fun _ _ => 0) fBase.val k_rest (extRow (obsZero hsz) r) sB -
          lastTermEvalNet G hsz P_E (X_E ∪ (Finset.univ \ P_E)) Done' Front' Touched' {q} ∅ u
            (fun _ _ => 0) fBase.val k_rest (extRow (obsZero hsz) r))) :=
        Finset.sum_congr rfl (fun r _ => by rw [hPE_eq r])
      linarith
    -- On `P_T`: `q ∈ univ \ P_T ⊆ U_T` is FIXED to `o q = 0`!
    let fT : V → ObsAssign (finDom sz hsz) → ℝ := fun w o =>
      if o u = zeroOf hsz u then
        if w = b then
          (if b = u then (1 : ℝ)
           else if o b = zeroOf hsz b then 1 else if o b = lastOf hsz b then -1 else 0) *
          (if ∀ p ∈ P_T, G.dir p b → o p = zeroOf hsz p then 1 else 0)
        else if w ∈ Touched' then
          walkFactor G hsz (insert u Done') (Front'.erase u) {q} k_rest w o
        else fBase.val w o
      else 0
    have hdiff_eq :
        sliceEvalNet G hsz P_T (X_T ∪ (Finset.univ \ P_T)) Done' Front' Touched' {q} ∅ u chActive
          (fun _ _ => 0) fBase.val k_rest (obsZero hsz) sA -
        sliceEvalNet G hsz P_T (X_T ∪ (Finset.univ \ P_T)) Done' Front' Touched' {q} ∅ u chActive
          (fun _ _ => 0) fBase.val k_rest (obsZero hsz) sB =
        evalNet P_T (X_T ∪ (Finset.univ \ P_T)) fT (obsZero hsz) := by
      unfold sliceEvalNet evalNet
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro o _
      by_cases hou : o u = zeroOf hsz u
      · simp only [hou, ↓reduceIte, one_mul]
        by_cases ha : AgreeOn (X_T ∪ (Finset.univ \ P_T)) o (obsZero hsz)
        · have hoq : o q = zeroOf hsz q := ha q (Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hqPT⟩))
          simp only [ha, ↓reduceIte, one_mul]
          rw [← Finset.mul_prod_erase P_T _ hbPT, ← Finset.mul_prod_erase P_T _ hbPT,
            ← Finset.mul_prod_erase P_T _ hbPT]
          have hrest : ∀ s_idx, (∀ (idx : SliceIdx G sz u (decide (u ∉ Touched')) chActive), match idx with
              | .self h pa => b ≠ u → s_idx (.self h pa) = sBase (.self h pa)
              | .child w xw pa => w.val ≠ b → s_idx (.child w xw pa) = sBase (.child w xw pa)) →
              ∏ w ∈ P_T.erase b, sliceCombTable G hsz Done' Front' Touched' {q} ∅ u chActive
                (fun _ _ => 0) fBase.val k_rest s_idx w o =
              ∏ w ∈ P_T.erase b, fT w o := by
            intro s_idx hs_eq
            apply Finset.prod_congr rfl; intro w hw
            have hwb : w ≠ b := Finset.ne_of_mem_erase hw
            simp only [fT, hou, hwb, ↓reduceIte, sliceCombTable]
            by_cases hwT : w ∈ Touched'
            · simp [hwT]
            · simp only [hwT, Finset.notMem_empty, ↓reduceIte]
              by_cases hwu : w = u
              · subst hwu
                have hbu' : b ≠ w := Ne.symm hwb
                have hself : decide (w ∉ Touched') = true := decide_eq_true hwT
                unfold evalSliceVal
                simp only [↓reduceDIte, hself, hs_eq (.self hself _) hbu', sBase, baseSliceOf]
                refine fBase.local_eq w _ o (by
                  have hno : ¬ G.dir w w := fun h => G.acyclic w (Relation.TransGen.single h)
                  simp [hno, hou]) (fun p hpw => by simp [hpw])
              · have heq_base : evalSliceVal G u (decide (u ∉ Touched')) chActive fBase.val s_idx w o =
                    evalSliceVal G u (decide (u ∉ Touched')) chActive fBase.val sBase w o := by
                  unfold evalSliceVal; simp only [hwu, ↓reduceDIte]
                  by_cases hwm : w ∈ chActive
                  · simp only [hwm, ↓reduceDIte]
                    split_ifs
                    · exact hs_eq (.child ⟨w, hwm⟩ _ _) hwb
                    · congr 1; apply Finset.sum_congr rfl; intro x _
                      exact hs_eq (.child ⟨w, hwm⟩ x _) hwb
                  · simp [hwm]
                rw [heq_base]
                exact evalSliceVal_baseSliceOf G hsz u _ chActive hch fBase w o hou hwu
          rw [hrest sA (by intro idx; cases idx with | self _ _ => intro h; simp [sA, h] | child w _ _ => intro h; simp [sA, h]),
            hrest sB (by intro idx; cases idx with | self _ _ => intro h; simp [sB, h] | child w _ _ => intro h; simp [sB, h])]
          -- Compute `sliceCombTable sA b o - sliceCombTable sB b o = fT b o`!
          have hb_diff : sliceCombTable G hsz Done' Front' Touched' {q} ∅ u chActive
              (fun _ _ => 0) fBase.val k_rest sA b o -
              sliceCombTable G hsz Done' Front' Touched' {q} ∅ u chActive
              (fun _ _ => 0) fBase.val k_rest sB b o = fT b o := by
            unfold sliceCombTable
            rw [if_neg hbNotT, if_neg hbNotT, if_neg (Finset.notMem_empty b), if_neg (Finset.notMem_empty b)]
            simp only [fT, hou, ↓reduceIte]
            unfold evalSliceVal
            rcases hbu_cases with hbu | hub
            · subst hbu
              have hself : decide (b ∉ Touched') = true := decide_eq_true hbNotT
              have hiff : (∀ p : {p // G.dir p b}, p.val ≠ q → p.val ∈ P_T → o p.val = zeroOf hsz p.val) ↔
                  (∀ p ∈ P_T, G.dir p b → o p = zeroOf hsz p) := by
                constructor
                · intro h p hp hpb; exact h ⟨p, hpb⟩ (fun e => hqPT (e ▸ hp)) hp
                · intro h p _ hpP; exact h p.val hpP p.2
              have hA_self : sA (.self hself (fun p => o p.val)) =
                  if ∀ p ∈ P_T, G.dir p b → o p = zeroOf hsz p then 1 else 0 := by
                dsimp only [sA]; rw [dif_pos rfl]; simp only [hoq, true_and, hiff]
              have hB_self : sB (.self hself (fun p => o p.val)) = 0 := by
                dsimp only [sB]; rw [dif_pos rfl]; simp [hoq, zeroOf_ne_oneOf hsz q]
              simp only [↓reduceDIte, ↓reduceIte, hself, hA_self, hB_self, sub_zero, one_mul]
            · have hbu : b ≠ u := fun e => G.acyclic u (Relation.TransGen.single (e ▸ hub))
              have hb_chA : b ∈ chActive :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ b, hub⟩,
                  Finset.notMem_union.mpr ⟨hbNotT, Finset.notMem_empty b⟩⟩
              simp only [hbu, ↓reduceDIte, hb_chA, ↓reduceIte]
              have hiff : (∀ p : {p // G.dir p b ∧ p ≠ u}, p.val ≠ q → p.val ∈ P_T → o p.val = zeroOf hsz p.val) ↔
                  (∀ p ∈ P_T, G.dir p b → o p = zeroOf hsz p) := by
                constructor
                · intro h p hp hpb
                  by_cases hpu : p = u
                  · exact hpu ▸ hou
                  · exact h ⟨p, hpb, hpu⟩ (fun e => hqPT (e ▸ hp)) hp
                · intro h p _ hpP; exact h p.val hpP p.2.1
              have hsumB : ∑ x : Fin (sz b - 1), sB (.child ⟨b, hb_chA⟩ x (fun p => o p.val)) = 0 :=
                Finset.sum_eq_zero (fun x _ => by dsimp only [sB]; rw [dif_pos rfl]; simp [hoq, zeroOf_ne_oneOf hsz q])
              have hsumA : ∑ x : Fin (sz b - 1), sA (.child ⟨b, hb_chA⟩ x (fun p => o p.val)) =
                  if ∀ p ∈ P_T, G.dir p b → o p = zeroOf hsz p then 1 else 0 := by
                let x0 : Fin (sz b - 1) := ⟨0, by have := hsz b; omega⟩
                rw [Finset.sum_eq_single x0]
                · dsimp only [sA, x0]; rw [dif_pos rfl]; simp only [true_and, hoq, hiff]
                · intro x _ hne
                  have hx0 : x.val ≠ 0 := fun e => hne (Fin.ext e)
                  dsimp only [sA]; rw [dif_pos rfl]; simp [hx0]
                · intro h; exact absurd (Finset.mem_univ x0) h
              by_cases hx : (o b).val < sz b - 1
              · rw [dif_pos hx, dif_pos hx]
                have hnotLast : o b ≠ lastOf hsz b := fun e => by
                  have := congrArg Fin.val e; dsimp [lastOf] at this; omega
                have hz_iff : (o b).val = 0 ↔ o b = zeroOf hsz b :=
                  ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
                have hA_ch : sA (.child ⟨b, hb_chA⟩ ⟨(o b).val, hx⟩ (fun p => o p.val)) =
                    if o b = zeroOf hsz b ∧ ∀ p ∈ P_T, G.dir p b → o p = zeroOf hsz p then 1 else 0 := by
                  dsimp only [sA]; rw [dif_pos rfl]; simp only [hoq, true_and, hz_iff, hiff]
                have hB_ch : sB (.child ⟨b, hb_chA⟩ ⟨(o b).val, hx⟩ (fun p => o p.val)) = 0 := by
                  dsimp only [sB]; rw [dif_pos rfl]; simp [hoq, zeroOf_ne_oneOf hsz q]
                rw [hA_ch, hB_ch, sub_zero, if_neg hnotLast]
                by_cases h1 : o b = zeroOf hsz b <;> by_cases h2 : ∀ p ∈ P_T, G.dir p b → o p = zeroOf hsz p <;>
                  simp [h1, h2]
              · rw [dif_neg hx, dif_neg hx, hsumA, hsumB]
                have hLast : o b = lastOf hsz b := by
                  apply Fin.ext; dsimp [lastOf]; have := (o b).isLt; omega
                have hne0 : o b ≠ zeroOf hsz b := by rw [hLast]; exact (zeroOf_ne_lastOf hsz b).symm
                rw [if_neg hne0, if_pos hLast]
                split_ifs <;> ring
          rw [← sub_mul, hb_diff]
        · simp [ha]
      · simp only [hou, ↓reduceIte, zero_mul, sub_self]
        rw [Finset.prod_eq_zero huPT (by simp [fT, hou]), mul_zero]
    -- Apply `evalNet_pos_of_zero_barrier` to `fT`!
    have hbound : ∀ w ∈ P_T, ∀ o, |fT w o| ≤ 1 := by
      intro w _ o; dsimp only [fT]
      by_cases hou : o u = zeroOf hsz u
      · simp only [hou, ↓reduceIte]
        by_cases hwb : w = b
        · subst hwb; simp only [↓reduceIte]
          split_ifs <;> norm_num
        · simp only [hwb, ↓reduceIte]
          by_cases hwT : w ∈ Touched'
          · simp only [hwT, ↓reduceIte]; exact abs_walkFactor_le_one G hsz _ _ {q} _ w o
          · simp only [hwT, ↓reduceIte]; exact noisyAndStochTable_le_one G P_T η hη_pos hη1 w o
      · simp [hou]
    have hobs₀_fac : ∀ w ∈ P_T, c_fac ≤ fT w (obsZero hsz) := by
      intro w hwP; dsimp only [fT]
      have hu0 : obsZero hsz u = zeroOf hsz u := rfl
      simp only [hu0, ↓reduceIte]
      by_cases hwb : w = b
      · subst hwb
        have hall : ∀ p ∈ P_T, G.dir p w → obsZero hsz p = zeroOf hsz p := fun _ _ _ => rfl
        have hw0 : obsZero hsz w = zeroOf hsz w := rfl
        simp only [↓reduceIte, hall, hw0, mul_one]
        split_ifs <;> norm_num [c_fac]
      · simp only [hwb, ↓reduceIte]
        by_cases hwT : w ∈ Touched'
        · simp only [hwT, ↓reduceIte]; rw [walkFactor_zero_obsZero]; norm_num [c_fac]
        · simp only [hwT, ↓reduceIte]
          dsimp only [fBase, noisyAndStochTable]
          have hall : ∀ p ∈ P_T, G.dir p w → obsZero hsz p = ⟨0, by have := hsz p; omega⟩ :=
            fun _ _ _ => rfl
          have hw0 : obsZero hsz w = ⟨0, by have := hsz w; omega⟩ := rfl
          rw [if_pos hwP, if_pos hall, if_pos hw0]
          have h1 : ((sz w - 1 : ℕ) : ℝ) * η < 1 / 2 := by
            have hle : ((sz w - 1 : ℕ) : ℝ) ≤ ((sz w : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ 1
            nlinarith [hη1 w]
          dsimp only [c_fac]; linarith
    have hgood_nn : ∀ o, AgreeOn (X_T ∪ (Finset.univ \ P_T)) o (obsZero hsz) →
        (∀ w ∈ P_T, o w = zeroOf hsz w) → 0 ≤ ∏ w ∈ P_T, fT w o := by
      intro o _ hall
      apply Finset.prod_nonneg; intro w hwP
      dsimp only [fT]; rw [if_pos (hall u huPT)]
      by_cases hwb : w = b
      · subst hwb; simp only [↓reduceIte, hall w hwP]; split_ifs <;> norm_num
      · simp only [hwb, ↓reduceIte]
        by_cases hwT : w ∈ Touched'
        · simp only [hwT, ↓reduceIte]
          have h1 : walkFactor G hsz (insert u Done') (Front'.erase u) {q} k_rest w o =
              if ∀ p, G.dir p w → p ≠ q → o p = zeroOf hsz p then 1 else 0 := by
            unfold walkFactor
            have hs : selfMask hsz (insert u Done') (Front'.erase u) k_rest w o = 1 := by
              unfold selfMask; by_cases hwF : w ∈ Front'.erase u
              · simp [hwF, hall w hwP, k_rest, probeOf, zeroOf]
              · simp only [hwF, ↓reduceDIte, hall w hwP, ↓reduceIte]; split_ifs <;> rfl
            rw [hs, one_mul]; unfold paMask
            have hpr0 : ∀ (z : V) (hz : z ∈ Front'.erase u), probeOf z (k_rest ⟨z, hz⟩) = zeroOf hsz z :=
              fun _ _ => Fin.ext rfl
            split_ifs with hpa
            · apply Finset.prod_eq_one; intro p hp
              have hpw : G.dir p w := (Finset.mem_filter.mp hp).2
              by_cases hpq : p = q
              · simp [hpq]
              · by_cases hpF : p ∈ Front'.erase u
                · simp [hpq, hpF, hpr0 p hpF, hpa p hpw hpq]
                · simp [hpq, hpF, hpa p hpw hpq]
            · push Not at hpa; obtain ⟨p, hpw, hpq, hpne⟩ := hpa
              apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpw⟩)
              by_cases hpF : p ∈ Front'.erase u
              · simp [hpq, hpF, hpr0 p hpF, hpne]
              · simp [hpq, hpF, hpne]
          rw [h1]; split_ifs <;> norm_num
        · simp only [hwT, ↓reduceIte]; exact le_of_lt (fBase.pos w o)
    have hbar : ∀ w ∈ P_T, ∀ o, o w = zeroOf hsz w →
        (∃ p ∈ P_T, G.dir p w ∧ o p ≠ zeroOf hsz p) → |fT w o| ≤ η := by
      intro w hwP o how ⟨p, hpP, hpw, hpne⟩
      dsimp only [fT]
      by_cases hou : o u = zeroOf hsz u
      · simp only [hou, ↓reduceIte]
        by_cases hwb : w = b
        · subst hwb
          have hnot : ¬ ∀ r ∈ P_T, G.dir r w → o r = zeroOf hsz r := fun h => hpne (h p hpP hpw)
          simp only [↓reduceIte, hnot, mul_zero, abs_zero]; exact le_of_lt hη_pos
        · simp only [hwb, ↓reduceIte]
          by_cases hwT : w ∈ Touched'
          · simp only [hwT, ↓reduceIte]
            have hpq : p ∉ ({q} : Finset V) := by simp; intro e; exact hqPT (e ▸ hpP)
            rw [walkFactor_zero_eq_zero_of_pa_ne G hsz _ _ {q} w p hpw hpq o hpne, abs_zero]
            exact le_of_lt hη_pos
          · simp only [hwT, ↓reduceIte]
            dsimp only [fBase, noisyAndStochTable]
            have hnot : ¬ ∀ r ∈ P_T, G.dir r w → o r = ⟨0, by have := hsz r; omega⟩ :=
              fun h => hpne (h p hpP hpw)
            have how' : o w = ⟨0, by have := hsz w; omega⟩ := how
            simp only [hwP, hnot, how', ↓reduceIte, abs_of_pos hη_pos, le_rfl]
      · simp only [hou, ↓reduceIte, abs_zero]; exact le_of_lt hη_pos
    have hpos := evalNet_pos_of_zero_barrier G hcanT (fun w x => x = zeroOf hsz w)
      (obsZero hsz) (fun _ => rfl) fT c₀ η (le_of_lt hη_pos) hbound hgood_nn
      (pow_le_prod P_T _ c_fac (by positivity) hobs₀_fac) hbar
    rw [← hdiff_eq, hdiff_zero] at hpos
    have hlt_c0 : (Nobs : ℝ) * η < c₀ := by
      have hden : (0 : ℝ) < 2 * (Nobs : ℝ) + 2 := by positivity
      calc (Nobs : ℝ) * η ≤ (Nobs : ℝ) * (c₀ / (2 * (Nobs : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_left hη_lt_c0 (Nat.cast_nonneg _)
        _ < c₀ := by rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith
    linarith

/-- **Refutation of `(O3)` (`refute_O3`):**
Given `¬(O1)`, `¬(O2)`, and `q ∈ (P_E \ X_E) \ P_T`, `b ∈ B` with `G.dir q b`, walks `B` with
`qIgnore := {q}` until hitting `u ∈ Front` with `b = u ∨ G.dir u b`, then invokes `refute_O3_of_walk`. -/
theorem refute_O3 [IsEmpty U] {v q b : V} {X_E P_E X_T P_T : Finset V}
    (hXT : X_T ⊆ P_T) (hvE : v ∈ P_E) (hvT : v ∈ P_T) (hcanT : G.ancIn P_T X_T = P_T)
    (hnoO1 : ∀ w ∈ r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v \ X_E, w ∉ X_T)
    (hnoO2 : ∀ w ∈ r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v \ X_E, ∀ u ∈ P_T \ P_E, ¬ G.dir w u)
    (hqPE : q ∈ P_E) (hqXE : q ∉ X_E) (hqPT : q ∉ P_T)
    (hbB : b ∈ r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v) (hqb : G.dir q b) :
    ¬ PGIdentifiable G (insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V)))
      X_T (Finset.univ \ P_T) := by
  intro hid
  set B := r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v
  set W_B := B \ X_E
  have hvB : v ∈ B := self_mem_r4Comp G (Finset.mem_inter.mpr ⟨hvE, hvT⟩)
  have hBPE : B ⊆ P_E := (r4Comp_subset G _ _ _).trans Finset.inter_subset_left
  have hBPT : B ⊆ P_T := (r4Comp_subset G _ _ _).trans Finset.inter_subset_right
  have hqNotB : q ∉ B := fun h => hqPT (hBPT h)
  have hbv : b ≠ v := by
    intro h; subst h
    exact single_input_case1_all hXT hqPE hqXE (Or.inr hqb)
      (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hqPT⟩))
      (hcanT.symm ▸ hvT) hid
  refine refute_O3_of_walk (v := v) hBPE hBPT hcanT hnoO1 hqPE hqXE hqPT hbB hqb (fun sz hsz hsz_W => ?_)
  have hqDisjW : Disjoint W_B ({q} : Finset V) :=
    Finset.disjoint_singleton_right.mpr (fun h => hqNotB (Finset.mem_sdiff.mp h).1)
  let Inv : Finset V → Finset V → Finset V → Prop := fun _ _ Touched => b ∉ Touched
  let Stop : Finset V → Finset V → Finset V → Prop := fun _ Front Touched =>
    b ∉ Touched ∧ ∃ u ∈ Front, b = u ∨ G.dir u b
  have hInv₀ := init_walk (G := G) (sz := sz) (hsz := hsz) (qIgnore := {q}) (B := B) hvE hvT hvB hid
  obtain ⟨Done', Front', Touched', hInv', hbNotT, hEnd⟩ :=
    walk_to_stop_or_full hBPE hBPT hqDisjW hsz_W (Finset.disjoint_empty_right _)
      (by intro _ _ _ h; cases h) Inv Stop
      (by
        intro Done Front Touched hInv hAux hNotStop hFne
        obtain ⟨u, huF⟩ := hFne
        have huW : u ∈ W_B := hInv.front_sub huF
        have huB : u ∈ B := (Finset.mem_sdiff.mp huW).1
        have huXE : u ∉ X_E := (Finset.mem_sdiff.mp huW).2
        have huXT : u ∉ X_T := hnoO1 u huW
        obtain ⟨c₀, hc₀PT, huc₀⟩ := exists_child_of_mem_ancIn_not_mem G (hcanT.symm ▸ hBPT huB) huXT
        have hc₀PE : c₀ ∈ P_E := by
          by_contra hc₀Not
          exact hnoO2 u huW c₀ (Finset.mem_sdiff.mpr ⟨hc₀PT, hc₀Not⟩) huc₀
        have hc₀B : c₀ ∈ B := by
          have hvu := ((mem_r4Comp_iff G).mp huB).2
          have hvc₀ : Relation.ReflTransGen (r4Adj G (X_E ∩ P_T) (P_E ∩ P_T)) v c₀ :=
            Relation.ReflTransGen.tail hvu (Or.inl ⟨Finset.mem_inter.mpr ⟨hBPE huB, hBPT huB⟩,
              Finset.mem_inter.mpr ⟨hc₀PE, hc₀PT⟩, fun h => huXE (Finset.mem_inter.mp h).1, huc₀⟩)
          exact (mem_r4Comp_iff G).mpr ⟨Finset.mem_inter.mpr ⟨hc₀PE, hc₀PT⟩, hvc₀⟩
        have hbNotNew : ¬ (b = u ∨ G.dir u b) := fun h => hNotStop ⟨hAux, u, huF, h⟩
        refine ⟨u, huF, huXT, ⟨c₀, hc₀B, huc₀⟩, ?_⟩
        intro hbT'
        rcases Finset.mem_union.mp hbT' with hbT | hbL
        · exact hAux hbT
        · rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hbL).1 with h1 | h2
          · exact hbNotNew (Or.inl (Finset.mem_singleton.mp h1))
          · exact hbNotNew (Or.inr (Finset.mem_filter.mp h2).2))
      hInv₀ (by dsimp only [Inv]; simp [hbv])
  rcases hEnd with ⟨_, u, huF, hbu_cases⟩ | hFempty
  · exact ⟨Done', Front', Touched', hInv', hbNotT, u, huF, hbu_cases⟩
  · subst hFempty
    obtain ⟨_, hT⟩ := hInv'.covers_all hvB r4Comp_inter_conn
    exact absurd (hT.symm ▸ hbB) hbNotT

end RefuteO3

/-! ### Part 4: Universal Multi-Component Walsh-Parity + Private-Edge + 2-Channel (O4) Refutation -/

section RefuteO4

variable {G : SemiMarkovianGraph V U}

/-- Pure Channel-1 Walsh-Parity + Private-Edge Annihilation Lemma:
Given `P_out`, `X_out ⊆ P_out`, `W_out := P_out \ X_out`, `K ⊆ X_out`, `A_ent ⊆ P_out` (`A_ent.Nonempty`)
such that:
1. Every `u ∈ P_out \ K` has `nxt u ∈ P_out` with `G.dir u (nxt u)`,
2. Every `u ∈ P_out` is `r4Adj G X_out P_out`-connected to some `a ∈ A_ent`,
and fixed observed bits `b0_obs : V → Bool` with `∀ k ∈ K, b0_obs k = false`,
the weighted sum over `z : A_ent → Bool` with
`c z := (1 / 2^|A_ent|) * (1 - 2^|P_out| * ∏ a : A_ent, chiB (z a))`
of the Channel-1 marginal over `W_out` (with base bit `b0` + private edge bit `bE` per `u → c` in `P_out`)
equals **EXACTLY `0`**! -/
theorem channel1_annihilation
    {P_out X_out K A_ent : Finset V}
    (hXsub : X_out ⊆ P_out) (hKsub : K ⊆ X_out) (hAsub : A_ent ⊆ P_out) (hAne : A_ent.Nonempty)
    (nxt : V → V) (hnxt : ∀ u ∈ P_out \ K, nxt u ∈ P_out ∧ G.dir u (nxt u))
    (hconn : ∀ u ∈ P_out, ∃ a ∈ A_ent, Relation.ReflTransGen (r4Adj G X_out P_out) u a)
    (b0_obs : V → Bool) (hK0 : ∀ k ∈ K, b0_obs k = false) :
    let W_out := P_out \ X_out
    let chOut : V → Finset V := fun w => P_out.filter (fun c => G.dir w c)
    let in0 : V → Finset V := fun w => (P_out \ K).filter (fun p => nxt p = w)
    let paW : V → Finset V := fun w => W_out.filter (fun p => G.dir p w)
    let cW : (A_ent → Bool) → ℝ := fun z =>
      (1 / (2 : ℝ) ^ A_ent.card) * (1 - (2 : ℝ) ^ P_out.card * ∏ a : A_ent, chiB (z a))
    let StateW := ∀ u : W_out, Bool × (chOut u.val → Bool)
    let par : StateW → V → ℝ := fun o w =>
      (if hw : w ∈ W_out then chiB (o ⟨w, hw⟩).1 * ∏ c : chOut w, chiB ((o ⟨w, hw⟩).2 c)
       else chiB (b0_obs w)) *
      (∏ p ∈ in0 w, if hp : p ∈ W_out then chiB (o ⟨p, hp⟩).1 else chiB (b0_obs p)) *
      (∏ p ∈ paW w,
        if hp : p ∈ W_out then
          if hpw : w ∈ chOut p then chiB ((o ⟨p, hp⟩).2 ⟨w, hpw⟩) else 1
        else 1)
    ∑ z : A_ent → Bool, cW z *
      ∑ o : StateW, ∏ w ∈ P_out,
        (1 + (1 / 2 : ℝ) * (if hw : w ∈ A_ent then chiB (z ⟨w, hw⟩) else 1) * par o w) = 0 := by
  intro W_out chOut in0 paW cW StateW par
  -- Step 1: Expand `∏ w ∈ P_out, (1 + term w)` as `∑ T ∈ P_out.powerset, (1/2)^|T| * (∏_{w ∈ T} sign_w) * (∏_{w ∈ T} par o w)`!
  have hexpand : ∀ (z : A_ent → Bool) (o : StateW),
      ∏ w ∈ P_out, (1 + (1 / 2 : ℝ) * (if hw : w ∈ A_ent then chiB (z ⟨w, hw⟩) else 1) * par o w) =
      ∑ T ∈ P_out.powerset,
        (1 / 2 : ℝ) ^ T.card *
        (∏ a ∈ T ∩ A_ent, if ha : a ∈ A_ent then chiB (z ⟨a, ha⟩) else 1) *
        (∏ w ∈ T, par o w) := by
    intro z o
    have h1 : ∏ w ∈ P_out, (1 + (1 / 2 : ℝ) * (if hw : w ∈ A_ent then chiB (z ⟨w, hw⟩) else 1) * par o w) =
        ∑ T ∈ P_out.powerset,
          ∏ w ∈ T, ((1 / 2 : ℝ) * (if hw : w ∈ A_ent then chiB (z ⟨w, hw⟩) else 1) * par o w) := by
      have hcomm : ∏ w ∈ P_out, (1 + (1 / 2 : ℝ) * (if hw : w ∈ A_ent then chiB (z ⟨w, hw⟩) else 1) * par o w) =
          ∏ w ∈ P_out, ((1 / 2 : ℝ) * (if hw : w ∈ A_ent then chiB (z ⟨w, hw⟩) else 1) * par o w + 1) :=
        Finset.prod_congr rfl (fun _ _ => add_comm _ _)
      rw [hcomm, Finset.prod_add]
      apply Finset.sum_congr rfl; intro T _
      rw [Finset.prod_const_one, mul_one]
    rw [h1]
    apply Finset.sum_congr rfl; intro T _
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const]
    congr 2
    rw [← Finset.prod_sdiff (Finset.inter_subset_left (s₁ := T) (s₂ := A_ent))]
    have hrest : ∏ w ∈ T \ (T ∩ A_ent), (if hw : w ∈ A_ent then chiB (z ⟨w, hw⟩) else 1) = 1 :=
      Finset.prod_eq_one (fun w hw => by
        have hwNotA : w ∉ A_ent := fun h => (Finset.mem_sdiff.mp hw).2
          (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hw).1, h⟩)
        simp [hwNotA])
    rw [hrest, one_mul]
  simp_rw [hexpand]
  -- Swap `∑ z`, `∑ o`, and `∑ T`!
  have hswap :
      (∑ z : A_ent → Bool, cW z * ∑ o : StateW, ∑ T ∈ P_out.powerset,
        (1 / 2 : ℝ) ^ T.card *
        (∏ a ∈ T ∩ A_ent, if ha : a ∈ A_ent then chiB (z ⟨a, ha⟩) else 1) *
        (∏ w ∈ T, par o w)) =
      ∑ T ∈ P_out.powerset,
        (1 / 2 : ℝ) ^ T.card *
        (∑ z : A_ent → Bool, cW z * ∏ a ∈ T ∩ A_ent, if ha : a ∈ A_ent then chiB (z ⟨a, ha⟩) else 1) *
        (∑ o : StateW, ∏ w ∈ T, par o w) := by
    trans (∑ z : A_ent → Bool, ∑ T ∈ P_out.powerset, cW z *
      ((1 / 2 : ℝ) ^ T.card * (∏ a ∈ T ∩ A_ent, if ha : a ∈ A_ent then chiB (z ⟨a, ha⟩) else 1) *
       ∑ o : StateW, ∏ w ∈ T, par o w))
    · apply Finset.sum_congr rfl; intro z _
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro T _
      rw [← Finset.mul_sum]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro T _
      rw [show (1 / 2 : ℝ) ^ T.card *
            (∑ z : A_ent → Bool, cW z * ∏ a ∈ T ∩ A_ent, if ha : a ∈ A_ent then chiB (z ⟨a, ha⟩) else 1) =
            ∑ z : A_ent → Bool, (1 / 2 : ℝ) ^ T.card *
              (cW z * ∏ a ∈ T ∩ A_ent, if ha : a ∈ A_ent then chiB (z ⟨a, ha⟩) else 1)
          from Finset.mul_sum _ _ _, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro z _; ring
  rw [hswap]
  -- Step 2: For any `T ⊆ P_out` NOT closed under `r4Adj`, `∑ o : StateW, ∏ w ∈ T, par o w = 0`!
  have hkill_open : ∀ T ∈ P_out.powerset,
      (∃ u ∈ W_out, ∃ c ∈ chOut u, (u ∈ T) ≠ (c ∈ T)) →
      ∑ o : StateW, ∏ w ∈ T, par o w = 0 := by
    intro T hTP ⟨u₀, hu₀W, c₀, hc₀_ch, hne⟩
    have hc₀P : c₀ ∈ P_out := (Finset.mem_filter.mp hc₀_ch).1
    have hu₀c₀ : G.dir u₀ c₀ := (Finset.mem_filter.mp hc₀_ch).2
    have hu₀_ne_c₀ : u₀ ≠ c₀ := fun e => G.acyclic u₀ (Relation.TransGen.single (e ▸ hu₀c₀))
    -- Involution flipping the single private bit `(o u₀).2 c₀`!
    let flipBit : StateW ≃ StateW :=
      { toFun := fun o u =>
          if h : u.val = u₀ then
            ((o u).1, fun c => if c.val = c₀ then !(o u).2 c else (o u).2 c)
          else o u
        invFun := fun o u =>
          if h : u.val = u₀ then
            ((o u).1, fun c => if c.val = c₀ then !(o u).2 c else (o u).2 c)
          else o u
        left_inv := fun o => by
          funext u; by_cases h : u.val = u₀
          · simp only [h, ↓reduceDIte]; ext c
            · rfl
            · by_cases hc : c.val = c₀ <;> simp [hc]
          · simp [h]
        right_inv := fun o => by
          funext u; by_cases h : u.val = u₀
          · simp only [h, ↓reduceDIte]; ext c
            · rfl
            · by_cases hc : c.val = c₀ <;> simp [hc]
          · simp [h] }
    apply MultiInputSingleCComp.sum_eq_zero_of_equiv_neg flipBit
    intro o
    have hpar_flip : ∀ w ∈ T, par (flipBit o) w =
        (if w = u₀ then (-1 : ℝ) else 1) * (if w = c₀ then (-1 : ℝ) else 1) * par o w := by
      intro w _
      dsimp only [par]
      -- First factor: `b0` is unchanged; `bE` flips ONLY if `w = u₀` (at `c = c₀`)!
      have hF1 : (if hw : w ∈ W_out then chiB (flipBit o ⟨w, hw⟩).1 *
            ∏ c : chOut w, chiB ((flipBit o ⟨w, hw⟩).2 c) else chiB (b0_obs w)) =
          (if w = u₀ then (-1 : ℝ) else 1) *
          (if hw : w ∈ W_out then chiB (o ⟨w, hw⟩).1 *
            ∏ c : chOut w, chiB ((o ⟨w, hw⟩).2 c) else chiB (b0_obs w)) := by
        by_cases hwu : w = u₀
        · subst hwu
          simp only [hu₀W, ↓reduceDIte, ↓reduceIte, flipBit, Equiv.coe_fn_mk]
          have hprod : ∏ c : chOut w, chiB (if c.val = c₀ then !(o ⟨w, hu₀W⟩).2 c else (o ⟨w, hu₀W⟩).2 c) =
              - ∏ c : chOut w, chiB ((o ⟨w, hu₀W⟩).2 c) := by
            let c0' : chOut w := ⟨c₀, hc₀_ch⟩
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c0'),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c0')]
            have hrest : ∏ c ∈ Finset.univ.erase c0',
                chiB (if c.val = c₀ then !(o ⟨w, hu₀W⟩).2 c else (o ⟨w, hu₀W⟩).2 c) =
                ∏ c ∈ Finset.univ.erase c0', chiB ((o ⟨w, hu₀W⟩).2 c) :=
              Finset.prod_congr rfl (fun c hc => by
                have hne' : c.val ≠ c₀ := fun e => Finset.ne_of_mem_erase hc (Subtype.ext e)
                simp [hne'])
            rw [hrest]; simp [c0', chiB_not]
          rw [hprod]; ring
        · simp only [hwu, ↓reduceIte, one_mul]
          by_cases hw : w ∈ W_out
          · simp [hw, flipBit, hwu]
          · simp [hw]
      -- Second factor (`in0 w`): reads ONLY `b0`, completely unchanged!
      have hF2 : (∏ p ∈ in0 w, if hp : p ∈ W_out then chiB (flipBit o ⟨p, hp⟩).1 else chiB (b0_obs p)) =
          ∏ p ∈ in0 w, if hp : p ∈ W_out then chiB (o ⟨p, hp⟩).1 else chiB (b0_obs p) :=
        Finset.prod_congr rfl (fun p _ => by
          by_cases hp : p ∈ W_out
          · by_cases hpu : p = u₀ <;> simp [hp, flipBit, hpu]
          · simp [hp])
      -- Third factor (`paW w`): flips ONLY if `w = c₀` (at `p = u₀ ∈ paW c₀`)!
      have hF3 : (∏ p ∈ paW w, if hp : p ∈ W_out then
            if hpw : w ∈ chOut p then chiB ((flipBit o ⟨p, hp⟩).2 ⟨w, hpw⟩) else 1 else 1) =
          (if w = c₀ then (-1 : ℝ) else 1) *
          (∏ p ∈ paW w, if hp : p ∈ W_out then
            if hpw : w ∈ chOut p then chiB ((o ⟨p, hp⟩).2 ⟨w, hpw⟩) else 1 else 1) := by
        by_cases hwc : w = c₀
        · subst hwc
          have hu₀_paW : u₀ ∈ paW w := Finset.mem_filter.mpr ⟨hu₀W, hu₀c₀⟩
          rw [if_pos rfl, ← Finset.mul_prod_erase (paW w) _ hu₀_paW,
            ← Finset.mul_prod_erase (paW w) _ hu₀_paW]
          have hrest : ∏ p ∈ (paW w).erase u₀,
              (if hp : p ∈ W_out then if hpw : w ∈ chOut p then chiB ((flipBit o ⟨p, hp⟩).2 ⟨w, hpw⟩) else 1 else 1) =
              ∏ p ∈ (paW w).erase u₀,
              (if hp : p ∈ W_out then if hpw : w ∈ chOut p then chiB ((o ⟨p, hp⟩).2 ⟨w, hpw⟩) else 1 else 1) :=
            Finset.prod_congr rfl (fun p hp => by
              have hpu : p ≠ u₀ := Finset.ne_of_mem_erase hp
              by_cases hpW : p ∈ W_out <;> simp [hpW, flipBit, hpu])
          rw [hrest]; simp [hu₀W, hc₀_ch, flipBit, chiB_not]
        · rw [if_neg hwc, one_mul]
          apply Finset.prod_congr rfl; intro p _
          by_cases hpW : p ∈ W_out
          · by_cases hpu : p = u₀
            · subst hpu; simp [hpW, flipBit, hwc]
            · simp [hpW, flipBit, hpu]
          · simp [hpW]
      rw [hF1, hF2, hF3]; ring
    rw [Finset.prod_congr rfl hpar_flip, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have h1 : ∏ w ∈ T, (if w = u₀ then (-1 : ℝ) else 1) = if u₀ ∈ T then -1 else 1 := by
      by_cases huT : u₀ ∈ T
      · rw [if_pos huT, ← Finset.mul_prod_erase T _ huT, if_pos rfl,
          Finset.prod_eq_one (fun w hw => if_neg (Finset.ne_of_mem_erase hw)), mul_one]
      · rw [if_neg huT, Finset.prod_eq_one (fun w hw => if_neg (fun (e : w = u₀) => huT (e ▸ hw)))]
    have h2 : ∏ w ∈ T, (if w = c₀ then (-1 : ℝ) else 1) = if c₀ ∈ T then -1 else 1 := by
      by_cases hcT : c₀ ∈ T
      · rw [if_pos hcT, ← Finset.mul_prod_erase T _ hcT, if_pos rfl,
          Finset.prod_eq_one (fun w hw => if_neg (Finset.ne_of_mem_erase hw)), mul_one]
      · rw [if_neg hcT, Finset.prod_eq_one (fun w hw => if_neg (fun (e : w = c₀) => hcT (e ▸ hw)))]
    rw [h1, h2]
    have hneg : (if u₀ ∈ T then (-1 : ℝ) else 1) * (if c₀ ∈ T then (-1 : ℝ) else 1) = -1 := by
      by_cases ha : u₀ ∈ T <;> by_cases hb : c₀ ∈ T
      · exact absurd (eq_iff_iff.mpr ⟨fun _ => hb, fun _ => ha⟩) hne
      · simp [ha, hb]
      · simp [ha, hb]
      · exact absurd (eq_iff_iff.mpr ⟨fun h => absurd h ha, fun h => absurd h hb⟩) hne
    rw [hneg]; ring
  -- Step 3: Exact Walsh sum `∑ z, cW z * ∏_{a ∈ T ∩ A_ent} χ(z a)`!
  have hwalsh : ∀ T ∈ P_out.powerset,
      (∑ z : A_ent → Bool, cW z * ∏ a ∈ T ∩ A_ent, if ha : a ∈ A_ent then chiB (z ⟨a, ha⟩) else 1) =
      if T ∩ A_ent = ∅ then 1
      else if T ∩ A_ent = A_ent then -(2 : ℝ) ^ P_out.card
      else 0 := by
    intro T _
    let S : Finset A_ent := Finset.univ.filter (fun a : A_ent => a.val ∈ T)
    have hprod_S : ∀ z : A_ent → Bool,
        (∏ a ∈ T ∩ A_ent, if ha : a ∈ A_ent then chiB (z ⟨a, ha⟩) else 1) =
        ∏ a ∈ S, chiB (z a) := by
      intro z
      refine (Finset.prod_bij (fun a ha => ⟨a, (Finset.mem_inter.mp ha).2⟩)
        (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp ha).1⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun a ha => ⟨a.val, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, a.2⟩, rfl⟩)
        (fun a ha => by simp [(Finset.mem_inter.mp ha).2]))
    simp_rw [hprod_S]
    have h1 : (∑ z : A_ent → Bool, cW z * ∏ a ∈ S, chiB (z a)) =
        (1 / (2 : ℝ) ^ A_ent.card) *
        ((∑ z : A_ent → Bool, ∏ a ∈ S, chiB (z a)) -
         (2 : ℝ) ^ P_out.card * ∑ z : A_ent → Bool, ∏ a ∈ Finset.univ \ S, chiB (z a)) := by
      rw [mul_sub, Finset.mul_sum, ← mul_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro z _
      have hmul : (∏ a : A_ent, chiB (z a)) * (∏ a ∈ S, chiB (z a)) =
          ∏ a ∈ Finset.univ \ S, chiB (z a) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_assoc, ← Finset.prod_mul_distrib,
          Finset.prod_eq_one (fun a _ => chiB_mul_self (z a)), mul_one]
      dsimp only [cW]; linear_combination -((1 / (2 : ℝ) ^ A_ent.card) * (2 : ℝ) ^ P_out.card) * hmul
    rw [h1, sum_prod_chiB_bool S, sum_prod_chiB_bool (Finset.univ \ S)]
    have hcardA : Fintype.card A_ent = A_ent.card := Fintype.card_coe A_ent
    have h2pos : (2 : ℝ) ^ A_ent.card ≠ 0 := by positivity
    have hS_emp : S = ∅ ↔ T ∩ A_ent = ∅ := by
      constructor <;> intro h
      · rw [Finset.eq_empty_iff_forall_notMem] at h ⊢
        intro a ha; exact h ⟨a, (Finset.mem_inter.mp ha).2⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp ha).1⟩)
      · rw [Finset.eq_empty_iff_forall_notMem] at h ⊢
        intro a ha; exact h a.val (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, a.2⟩)
    have hS_univ : Finset.univ \ S = ∅ ↔ T ∩ A_ent = A_ent := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      constructor <;> intro h
      · apply Finset.Subset.antisymm Finset.inter_subset_right
        intro a ha; exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (h (Finset.mem_univ ⟨a, ha⟩))).2, ha⟩
      · intro a _
        have ha2 : a.val ∈ T ∩ A_ent := by rw [h]; exact a.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_inter.mp ha2).1⟩
    have hA_ne_emp : A_ent ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hAne
    rw [hcardA]; simp only [hS_emp, hS_univ]
    by_cases hE : T ∩ A_ent = ∅
    · have hNE : T ∩ A_ent ≠ A_ent := by rw [hE]; exact hA_ne_emp.symm
      rw [if_pos hE, if_neg hNE, if_pos hE, mul_zero, sub_zero, one_div, inv_mul_cancel₀ h2pos]
    · by_cases hF : T ∩ A_ent = A_ent
      · rw [if_neg hE, if_pos hF, if_neg hE, if_pos hF, zero_sub, one_div]
        field_simp [h2pos]
      · rw [if_neg hE, if_neg hF, if_neg hE, if_neg hF]; ring
  -- Step 4: Every `T ⊆ P_out` other than `∅` and `P_out` contributes `0`!
  have hterm_zero : ∀ T ∈ P_out.powerset, T ≠ ∅ → T ≠ P_out →
      (1 / 2 : ℝ) ^ T.card *
      (∑ z : A_ent → Bool, cW z * ∏ a ∈ T ∩ A_ent, if ha : a ∈ A_ent then chiB (z ⟨a, ha⟩) else 1) *
      (∑ o : StateW, ∏ w ∈ T, par o w) = 0 := by
    intro T hTP hTne hTneP
    have hTsub : T ⊆ P_out := Finset.mem_powerset.mp hTP
    by_cases hopen : ∃ u ∈ W_out, ∃ c ∈ chOut u, (u ∈ T) ≠ (c ∈ T)
    · rw [hkill_open T hTP hopen, mul_zero]
    · push Not at hopen
      -- `T` is closed under `r4Adj G X_out P_out`!
      have hclosed : ∀ x y, Relation.ReflTransGen (r4Adj G X_out P_out) x y → (x ∈ T ↔ y ∈ T) := by
        intro x y hp; induction hp with
        | refl => rfl
        | @tail a b _ hab ih =>
          rw [ih]
          rcases hab with ⟨haP, hbP, haNotX, hdir⟩ | ⟨hbP, haP, hbNotX, hdir⟩
          · have heq := hopen a (Finset.mem_sdiff.mpr ⟨haP, haNotX⟩) b (Finset.mem_filter.mpr ⟨hbP, hdir⟩)
            exact eq_iff_iff.mp heq
          · have heq := hopen b (Finset.mem_sdiff.mpr ⟨hbP, hbNotX⟩) a (Finset.mem_filter.mpr ⟨haP, hdir⟩)
            exact (eq_iff_iff.mp heq).symm
      -- Since `T ≠ ∅` and `T ≠ P_out`, BOTH `T ∩ A_ent ≠ ∅` AND `T ∩ A_ent ≠ A_ent`!
      have h1 : T ∩ A_ent ≠ ∅ := by
        obtain ⟨u, huT⟩ := Finset.nonempty_iff_ne_empty.mpr hTne
        obtain ⟨a, haA, hua⟩ := hconn u (hTsub huT)
        have haT : a ∈ T := (hclosed u a hua).mp huT
        exact Finset.nonempty_iff_ne_empty.mp ⟨a, Finset.mem_inter.mpr ⟨haT, haA⟩⟩
      have h2 : T ∩ A_ent ≠ A_ent := by
        intro hEq
        apply hTneP
        apply Finset.Subset.antisymm hTsub
        intro u huP
        obtain ⟨a, haA, hua⟩ := hconn u huP
        have haT : a ∈ T := (Finset.mem_inter.mp (hEq.symm ▸ haA)).1
        exact (hclosed u a hua).mpr haT
      rw [hwalsh T hTP, if_neg h1, if_neg h2, mul_zero, zero_mul]
  -- Step 5: For `T = P_out`, `∏ w ∈ P_out, par o w = 1` IDENTICALLY for EVERY `o : StateW`!
  have hprod_full : ∀ o : StateW, ∏ w ∈ P_out, par o w = 1 := by
    intro o
    dsimp only [par]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    -- Split the first product into `b0`-part and `bE`-part!
    have hF1 : ∏ w ∈ P_out, (if hw : w ∈ W_out then chiB (o ⟨w, hw⟩).1 *
          ∏ c : chOut w, chiB ((o ⟨w, hw⟩).2 c) else chiB (b0_obs w)) =
        (∏ w ∈ P_out, if hw : w ∈ W_out then chiB (o ⟨w, hw⟩).1 else chiB (b0_obs w)) *
        (∏ w : W_out, ∏ c : chOut w.val, chiB ((o w).2 c)) := by
      have hsplit : ∀ w ∈ P_out,
          (if hw : w ∈ W_out then chiB (o ⟨w, hw⟩).1 * ∏ c : chOut w, chiB ((o ⟨w, hw⟩).2 c)
           else chiB (b0_obs w)) =
          (if hw : w ∈ W_out then chiB (o ⟨w, hw⟩).1 else chiB (b0_obs w)) *
          (if hw : w ∈ W_out then ∏ c : chOut w, chiB ((o ⟨w, hw⟩).2 c) else 1) := by
        intro w _; by_cases hw : w ∈ W_out <;> simp [hw]
      rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib]
      congr 1
      have hsubW : W_out ⊆ P_out := Finset.sdiff_subset
      rw [← Finset.prod_subset hsubW (fun w _ hwNot => by simp [hwNot])]
      refine Finset.prod_bij (fun w hw => (⟨w, hw⟩ : W_out))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun w _ => ⟨w.val, w.2, rfl⟩) (fun w hw => by simp [hw])
    -- Match `∏_{w ∈ P_out} ∏_{p ∈ in0 w} f(p)` with `∏_{p ∈ P_out \ K} f(p)`!
    let fB0 : V → ℝ := fun p => if hp : p ∈ W_out then chiB (o ⟨p, hp⟩).1 else chiB (b0_obs p)
    have hF2 : ∏ w ∈ P_out, ∏ p ∈ in0 w, fB0 p = ∏ p ∈ P_out \ K, fB0 p := by
      have hbi : P_out.biUnion in0 = P_out \ K := by
        ext p; simp only [Finset.mem_biUnion, in0, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hp, _⟩ => hp, fun hp => ⟨nxt p, (hnxt p hp).1, hp, rfl⟩⟩
      have hdisj : Set.PairwiseDisjoint (P_out : Set V) in0 := by
        intro w₁ _ w₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [← hbi, Finset.prod_biUnion hdisj]
    have hB0_pair : (∏ w ∈ P_out, fB0 w) * (∏ p ∈ P_out \ K, fB0 p) = 1 := by
      have hKsubP : K ⊆ P_out := hKsub.trans hXsub
      rw [← Finset.prod_sdiff hKsubP]
      have hK1 : ∏ k ∈ K, fB0 k = 1 := Finset.prod_eq_one (fun k hk => by
        have hkNotW : k ∉ W_out := fun h => (Finset.mem_sdiff.mp h).2 (hKsub hk)
        simp [fB0, hkNotW, hK0 k hk, chiB])
      rw [hK1, mul_one, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one (fun p _ => by
        dsimp only [fB0]; split_ifs <;> exact chiB_mul_self _)
    -- Match `∏_{w ∈ P_out} ∏_{p ∈ paW w} bE(p, w)` with `∏_{p : W_out} ∏_{c : chOut p.val} bE(p, c)`!
    let fBE : V → V → ℝ := fun p w =>
      if hp : p ∈ W_out then if hpw : w ∈ chOut p then chiB ((o ⟨p, hp⟩).2 ⟨w, hpw⟩) else 1 else 1
    have hF3 : ∏ w ∈ P_out, ∏ p ∈ paW w, fBE p w = ∏ p : W_out, ∏ c : chOut p.val, chiB ((o p).2 c) := by
      have hL : ∏ w ∈ P_out, ∏ p ∈ paW w, fBE p w = ∏ w ∈ P_out, ∏ p ∈ W_out, fBE p w := by
        apply Finset.prod_congr rfl; intro w hwP
        apply Finset.prod_subset (Finset.filter_subset _ _)
        intro p hpW hpNot
        have hndir : ¬ G.dir p w := fun h => hpNot (Finset.mem_filter.mpr ⟨hpW, h⟩)
        have hnotCh : w ∉ chOut p := fun h => hndir (Finset.mem_filter.mp h).2
        simp [fBE, hpW, hnotCh]
      rw [hL, Finset.prod_comm]
      refine Finset.prod_bij (fun p hp => (⟨p, hp⟩ : W_out))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun p _ => ⟨p.val, p.2, rfl⟩) (fun p hpW => ?_)
      have hR : ∏ w ∈ P_out, fBE p w = ∏ w ∈ chOut p, fBE p w := by
        symm; apply Finset.prod_subset (Finset.filter_subset _ _)
        intro w _ hwNot
        have hwNot' : w ∉ chOut p := hwNot
        simp [fBE, hpW, hwNot']
      rw [hR]
      refine (Finset.prod_bij (fun w hw => (⟨w, hw⟩ : chOut p))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun c _ => ⟨c.val, c.2, rfl⟩) (fun w hw => by simp [fBE, hpW, hw]))
    have hBE_pair : (∏ p : W_out, ∏ c : chOut p.val, chiB ((o p).2 c)) *
        (∏ p : W_out, ∏ c : chOut p.val, chiB ((o p).2 c)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one (fun p _ => by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one (fun c _ => chiB_mul_self _))
    rw [hF1, hF2, hF3]
    calc (∏ w ∈ P_out, fB0 w) * (∏ w : W_out, ∏ c : chOut w.val, chiB ((o w).2 c)) *
          (∏ p ∈ P_out \ K, fB0 p) * (∏ p : W_out, ∏ c : chOut p.val, chiB ((o p).2 c))
        = ((∏ w ∈ P_out, fB0 w) * (∏ p ∈ P_out \ K, fB0 p)) *
          ((∏ p : W_out, ∏ c : chOut p.val, chiB ((o p).2 c)) *
           (∏ p : W_out, ∏ c : chOut p.val, chiB ((o p).2 c))) := by ring
      _ = 1 * 1 := by rw [hB0_pair, hBE_pair]
      _ = 1 := one_mul 1
  -- Step 6: Extract `T = ∅` and `T = P_out` and watch them cancel `+ |StateW| - |StateW| = 0`!
  have hPout_ne : P_out ≠ ∅ := fun h => by
    obtain ⟨a, ha⟩ := hAne
    exact Finset.notMem_empty a (h ▸ hAsub ha)
  rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset P_out)]
  have hPmem : P_out ∈ P_out.powerset.erase ∅ :=
    Finset.mem_erase.mpr ⟨hPout_ne, Finset.mem_powerset_self P_out⟩
  rw [← Finset.add_sum_erase _ _ hPmem]
  have hrest0 : ∑ T ∈ (P_out.powerset.erase ∅).erase P_out,
      (1 / 2 : ℝ) ^ T.card *
      (∑ z : A_ent → Bool, cW z * ∏ a ∈ T ∩ A_ent, if ha : a ∈ A_ent then chiB (z ⟨a, ha⟩) else 1) *
      (∑ o : StateW, ∏ w ∈ T, par o w) = 0 :=
    Finset.sum_eq_zero (fun T hT =>
      hterm_zero T (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hT))
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hT))
        (Finset.ne_of_mem_erase hT))
  rw [hrest0, add_zero]
  have hW_emp := hwalsh ∅ (Finset.empty_mem_powerset P_out)
  simp only [Finset.empty_inter, ↓reduceIte] at hW_emp
  have hW_full := hwalsh P_out (Finset.mem_powerset_self P_out)
  have hPA : P_out ∩ A_ent = A_ent := Finset.inter_eq_right.mpr hAsub
  have hAne' : A_ent ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hAne
  simp only [hPA, hAne', ↓reduceIte] at hW_full
  simp only [Finset.empty_inter, hPA]
  rw [hW_emp, hW_full]
  simp only [Finset.card_empty, pow_zero, mul_one, Finset.prod_empty]
  simp_rw [hprod_full]
  have hpow : (1 / 2 : ℝ) ^ P_out.card * -(2 : ℝ) ^ P_out.card = -1 := by
    rw [one_div, inv_pow, mul_neg, inv_mul_cancel₀ (by positivity)]
  rw [hpow]; ring

/-- **General `(O4)` Refutation from a Full Multi-Entry Walk (`refute_O4_general`):**
Works on ANY ADMG `G` and ANY `B ⊆ P_E ∩ P_T` given a full `WalkInvMulti` covering `(B \ X_E, ∅, B, A_ent)`! -/
theorem refute_O4_general {v : V} {X_E P_E X_T P_T B X' P' : Finset V}
    (hBPE : B ⊆ P_E) (hBPT : B ⊆ P_T) (hcanT : G.ancIn P_T X_T = P_T)
    (hX'P' : X' ⊆ P') (hP'PE : P' ⊆ P_E) (hX'eq : X' = X_E ∩ P')
    (hBP' : B ⊆ P')
    (hcanB : G.ancIn B (B ∩ X_E) = B)
    (hWB_sub_WT : B \ X_E ⊆ P_T \ X_T)
    (hno_WE_to_B : ∀ b ∈ B, ∀ q ∈ P_E \ X_E, G.dir q b → q ∈ B)
    (hA_ne : ((P' \ B).filter (fun a => ∃ w ∈ B \ X_E, G.dir w a)).Nonempty)
    (hdisj_PT_A : Disjoint P_T ((P' \ B).filter (fun a => ∃ w ∈ B \ X_E, G.dir w a)))
    (hchild_out : ∀ u ∈ (P' \ B) \ ((X' \ B) ∩ paSet G B), ∃ c ∈ P' \ B, G.dir u c)
    (hconn_A : ∀ u ∈ P' \ B,
      ∃ a ∈ (P' \ B).filter (fun a => ∃ w ∈ B \ X_E, G.dir w a),
        Relation.ReflTransGen (r4Adj G (X' \ B) (P' \ B)) u a)
    (hWalkFull : ∀ (sz : V → ℕ) (hsz : ∀ w, 2 ≤ sz w)
      (hsz_W : ∀ u ∈ B \ X_E,
        Fintype.card (RowAssign (finDom sz hsz) (X_E ∪ (Finset.univ \ P_E))) + 2 ≤ sz u)
      (fEnt : V → Bool → ObsAssign (finDom sz hsz) → ℝ)
      (hfEnt_local : ∀ a ∈ (P' \ B).filter (fun a => ∃ w ∈ B \ X_E, G.dir w a), ∀ b,
        ∀ o₁ o₂ : ObsAssign (finDom sz hsz),
          o₁ a = o₂ a → (∀ p, G.dir p a → p ∉ B → o₁ p = o₂ p) → fEnt a b o₁ = fEnt a b o₂)
      (hfEnt_sum : ∀ a ∈ (P' \ B).filter (fun a => ∃ w ∈ B \ X_E, G.dir w a), ∀ b,
        ∀ o : ObsAssign (finDom sz hsz),
          ∑ x : Fin (sz a), fEnt a b (Function.update o a x) = 1),
      WalkInvMulti G hsz v X_E P_E X_T P_T B
        ((P' \ B).filter (fun a => ∃ w ∈ B \ X_E, G.dir w a)) fEnt (B \ X_E) ∅ B
        ((P' \ B).filter (fun a => ∃ w ∈ B \ X_E, G.dir w a))) :
    False := by
  set W_B := B \ X_E
  set P_out := P' \ B
  set X_out := X' \ B
  set W_out := P_out \ X_out
  set K := X_out ∩ paSet G B
  set A_ent := P_out.filter (fun a => ∃ w ∈ W_B, G.dir w a)
  have hXsub : X_out ⊆ P_out := Finset.sdiff_subset_sdiff hX'P' Finset.Subset.rfl
  have hKsub : K ⊆ X_out := Finset.inter_subset_left
  have hAsub : A_ent ⊆ P_out := Finset.filter_subset _ _
  have hdisjBA : Disjoint B A_ent :=
    Finset.disjoint_right.mpr (fun a ha => (Finset.mem_sdiff.mp (hAsub ha)).2)
  have hA_cov : ∀ a ∈ A_ent, ∃ w ∈ W_B, G.dir w a := fun a ha => (Finset.mem_filter.mp ha).2
  have hWB_disj_XT : ∀ w ∈ W_B, w ∉ X_T := fun w hw => (Finset.mem_sdiff.mp (hWB_sub_WT hw)).2
  -- Tree map `nxt` on `P_out \ K`
  let chOut : V → Finset V := fun w => P_out.filter (fun c => G.dir w c)
  let nxt : V → V := fun u => if h : ∃ c ∈ P_out, G.dir u c then h.choose else u
  have hnxt : ∀ u ∈ P_out \ K, nxt u ∈ P_out ∧ G.dir u (nxt u) := by
    intro u hu; have hex := hchild_out u hu
    simp only [nxt, hex, ↓reduceDIte]; exact hex.choose_spec
  let in0 : V → Finset V := fun w => (P_out \ K).filter (fun p => nxt p = w)
  let paW : V → Finset V := fun w => W_out.filter (fun p => G.dir p w)
  -- Channel-1 sizes & cast-free equivalences `eW`, `eX`!
  let sz₁ : V → ℕ := fun w =>
    if w ∈ W_out then 2 * 2 ^ (chOut w).card
    else if w ∈ X_out then 2
    else 1
  have hsz₁_pos : ∀ w, 0 < sz₁ w := by
    intro w; dsimp only [sz₁]; split_ifs
    · positivity
    · norm_num
    · norm_num
  have hsz₁_ge2 : ∀ w ∈ P_out, 2 ≤ sz₁ w := by
    intro w hwP; dsimp only [sz₁]
    by_cases hwW : w ∈ W_out
    · simp only [hwW, ↓reduceIte]
      have h1 : 1 ≤ 2 ^ (chOut w).card := Nat.one_le_two_pow
      omega
    · have hwX : w ∈ X_out := by by_contra h; exact hwW (Finset.mem_sdiff.mpr ⟨hwP, h⟩)
      simp [hwW, hwX]
  have hcard_W : ∀ w, w ∈ W_out → Fintype.card (Bool × (chOut w → Bool)) = sz₁ w := by
    intro w hwW
    simp [sz₁, hwW, Fintype.card_prod, Fintype.card_bool]
  have hcard_X : ∀ w, w ∉ W_out → w ∈ X_out → Fintype.card Bool = sz₁ w := by
    intro w hwW hwX; simp [sz₁, hwW, hwX]
  let eW : ∀ w, w ∈ W_out → (Bool × (chOut w → Bool)) ≃ Fin (sz₁ w) := fun w hwW =>
    (equivFinZero (false, fun _ => false)).trans (finCongr (hcard_W w hwW))
  let eX : ∀ w, w ∉ W_out → w ∈ X_out → Bool ≃ Fin (sz₁ w) := fun w hwW hwX =>
    (equivFinZero false).trans (finCongr (hcard_X w hwW hwX))
  have heX_zero : ∀ w (hwW : w ∉ W_out) (hwX : w ∈ X_out),
      (eX w hwW hwX).symm ⟨0, hsz₁_pos w⟩ = false := by
    intro w hwW hwX
    dsimp only [eX, Equiv.symm_trans_apply]
    have h0 : (finCongr (hcard_X w hwW hwX)).symm ⟨0, hsz₁_pos w⟩ =
        ⟨0, Fintype.card_pos_iff.mpr ⟨false⟩⟩ := Fin.ext rfl
    rw [h0, equivFinZero_symm_zero]
  -- Full domain sizes `sz`!
  let U_E := X_E ∪ (Finset.univ \ P_E)
  let R_bound : ℕ := ∏ w ∈ U_E, (2 * sz₁ w)
  let sz : V → ℕ := fun w => if w ∈ W_B then R_bound + 2 else 2 * sz₁ w
  have hsz : ∀ w, 2 ≤ sz w := fun w => by
    dsimp only [sz]; split_ifs
    · omega
    · have := hsz₁_pos w; omega
  have hsz_W : ∀ u ∈ W_B,
      Fintype.card (RowAssign (finDom sz hsz) U_E) + 2 ≤ sz u := by
    intro u hu
    rw [card_rowAssign_finDom]
    have hprod : ∏ w ∈ U_E, sz w = R_bound := by
      apply Finset.prod_congr rfl; intro w hw
      have hwNotW : w ∉ W_B := fun hwW => by
        rcases Finset.mem_union.mp hw with h1 | h2
        · exact (Finset.mem_sdiff.mp hwW).2 h1
        · exact (Finset.mem_sdiff.mp h2).2 (hBPE (Finset.mem_sdiff.mp hwW).1)
      simp [sz, hwNotW]
    rw [hprod]; simp [sz, hu]
  -- Cast-free 2-channel equivalence `toSz : Fin (sz₁ w) × Bool ≃ (finDom sz hsz).Dom w` for `w ∉ W_B`!
  have hPout_not_WB : ∀ w ∈ P_out, w ∉ W_B := fun w hw h =>
    (Finset.mem_sdiff.mp hw).2 (Finset.mem_sdiff.mp h).1
  have hsz_not_WB : ∀ w, w ∉ W_B → sz w = 2 * sz₁ w := fun w hw => by simp [sz, hw]
  let toSz : ∀ w, w ∉ W_B → Fin (sz₁ w) × Bool ≃ (finDom sz hsz).Dom w := fun w hw =>
    (twoChanEquiv (sz₁ w)).symm.trans (finCongr (hsz_not_WB w hw).symm)
  have htoSz_zero : ∀ w (hw : w ∉ W_B),
      (toSz w hw).symm (zeroOf hsz w) = (⟨0, hsz₁_pos w⟩, false) := by
    intro w hw
    dsimp only [toSz, Equiv.symm_trans_apply, Equiv.symm_symm]
    have hc0 : (finCongr (hsz_not_WB w hw).symm).symm (zeroOf hsz w) =
        ⟨0, by have := hsz₁_pos w; omega⟩ := Fin.ext rfl
    rw [hc0, twoChanEquiv_zero (hsz₁_pos w)]
  have htoSz_mod2 : ∀ w (hw : w ∉ W_B) (a : Fin (sz₁ w)) (b2 : Bool),
      ((toSz w hw (a, b2)).val % 2 = 0) ↔ b2 = false := by
    intro w hw a b2
    have hveq : (toSz w hw (a, b2)).val = ((twoChanEquiv (sz₁ w)).symm (a, b2)).val := rfl
    rw [hveq, ← twoChanEquiv_snd_false_iff, Equiv.apply_symm_apply]
  let decCh1 : ∀ w, w ∉ W_B → (finDom sz hsz).Dom w → Fin (sz₁ w) := fun w hw x =>
    ((toSz w hw).symm x).1
  let getB0 : V → ObsAssign (finDom sz hsz) → Bool := fun w o =>
    if hwW : w ∈ W_out then
      ((eW w hwW).symm (decCh1 w (hPout_not_WB w (Finset.mem_sdiff.mp hwW).1) (o w))).1
    else if hwX : w ∈ X_out then
      (eX w hwW hwX).symm (decCh1 w (hPout_not_WB w (hXsub hwX)) (o w))
    else false
  let getBE : ∀ u c, c ∈ chOut u → ObsAssign (finDom sz hsz) → Bool := fun u c hc o =>
    if huW : u ∈ W_out then
      ((eW u huW).symm (decCh1 u (hPout_not_WB u (Finset.mem_sdiff.mp huW).1) (o u))).2 ⟨c, hc⟩
    else false
  -- Channel-1 parity `par1` and factor `f1`!
  let par1 : V → ObsAssign (finDom sz hsz) → ℝ := fun w o =>
    chiB (getB0 w o) *
    (if hwW : w ∈ W_out then ∏ c : chOut w, chiB (getBE w c.val c.2 o) else 1) *
    (∏ p ∈ in0 w, chiB (getB0 p o)) *
    (∏ p ∈ paW w, if hpw : w ∈ chOut p then chiB (getBE p w hpw o) else 1)
  have habs_par1 : ∀ w o, |par1 w o| = 1 := by
    intro w o; dsimp only [par1]
    rw [abs_mul, abs_mul, abs_mul, abs_chiB, one_mul]
    have h1 : |if hwW : w ∈ W_out then ∏ c : chOut w, chiB (getBE w c.val c.2 o) else (1 : ℝ)| = 1 := by
      split_ifs
      · rw [Finset.abs_prod]; exact Finset.prod_eq_one (fun c _ => abs_chiB _)
      · norm_num
    have h2 : |∏ p ∈ in0 w, chiB (getB0 p o)| = 1 := by
      rw [Finset.abs_prod]; exact Finset.prod_eq_one (fun p _ => abs_chiB _)
    have h3 : |∏ p ∈ paW w, if hpw : w ∈ chOut p then chiB (getBE p w hpw o) else (1 : ℝ)| = 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_eq_one (fun p _ => by split_ifs; exact abs_chiB _; norm_num)
    rw [h1, h2, h3]; norm_num
  let f1 : V → Bool → ObsAssign (finDom sz hsz) → ℝ := fun w zbit o =>
    if w ∈ P_out then (1 / (sz₁ w : ℝ)) * (1 + (1 / 2 : ℝ) * chiB zbit * par1 w o) else 1
  have hf1_pos : ∀ w zbit o, 0 < f1 w zbit o := by
    intro w zbit o; dsimp only [f1]; split_ifs with hw
    · have hden : (0 : ℝ) < (sz₁ w : ℝ) := by exact_mod_cast hsz₁_pos w
      have hpar := habs_par1 w o
      have hchi := abs_chiB zbit
      have hprod : |chiB zbit * par1 w o| = 1 := by rw [abs_mul, hchi, hpar, mul_one]
      have hge : -1 ≤ chiB zbit * par1 w o := (abs_le.mp (le_of_eq hprod)).1
      exact mul_pos (div_pos one_pos hden) (by linarith)
    · norm_num
  have hf1_le1 : ∀ w zbit o, f1 w zbit o ≤ 1 := by
    intro w zbit o; dsimp only [f1]; split_ifs with hw
    · have hsz2 : (2 : ℝ) ≤ (sz₁ w : ℝ) := by exact_mod_cast hsz₁_ge2 w hw
      have hprod : |chiB zbit * par1 w o| = 1 := by rw [abs_mul, abs_chiB, habs_par1, mul_one]
      have hle : chiB zbit * par1 w o ≤ 1 := (abs_le.mp (le_of_eq hprod)).2
      rw [one_div, inv_mul_le_iff₀ (by linarith)]; linarith
    · norm_num
  -- `f1` depends ONLY on `decCh1` at `w` and `p ∈ P_out` with `G.dir p w`!
  have hf1_local : ∀ w zbit o₁ o₂,
      (∀ z (hz : z ∈ P_out), z = w ∨ G.dir z w → decCh1 z (hPout_not_WB z hz) (o₁ z) = decCh1 z (hPout_not_WB z hz) (o₂ z)) →
      f1 w zbit o₁ = f1 w zbit o₂ := by
    intro w zbit o₁ o₂ h
    dsimp only [f1]
    split_ifs with hwP
    · apply congrArg (fun x => (1 / (sz₁ w : ℝ)) * (1 + (1 / 2 : ℝ) * chiB zbit * x))
      dsimp only [par1]
      have hb0_eq : ∀ z ∈ P_out, z = w ∨ G.dir z w → getB0 z o₁ = getB0 z o₂ := by
        intro z hzP hzw; dsimp only [getB0]
        have heq := h z hzP hzw
        by_cases hzW : z ∈ W_out
        · simp only [hzW, ↓reduceDIte, heq]
        · by_cases hzX : z ∈ X_out <;> simp [hzW, hzX, heq]
      have hbE_eq : ∀ u c (hc : c ∈ chOut u), u ∈ W_out → (u = w ∨ G.dir u w) →
          getBE u c hc o₁ = getBE u c hc o₂ := by
        intro u c hc huW huw; dsimp only [getBE]; simp only [huW, ↓reduceDIte]
        have huP : u ∈ P_out := (Finset.mem_sdiff.mp huW).1
        rw [h u huP huw]
      have hE1 : chiB (getB0 w o₁) = chiB (getB0 w o₂) :=
        congrArg chiB (hb0_eq w hwP (Or.inl rfl))
      have hE2 : (if hwW : w ∈ W_out then ∏ c : chOut w, chiB (getBE w c.val c.2 o₁) else (1 : ℝ)) =
          (if hwW : w ∈ W_out then ∏ c : chOut w, chiB (getBE w c.val c.2 o₂) else 1) := by
        by_cases hwW : w ∈ W_out
        · simp only [hwW, ↓reduceDIte]
          exact Finset.prod_congr rfl (fun c _ => congrArg chiB (hbE_eq w c.val c.2 hwW (Or.inl rfl)))
        · simp [hwW]
      have hE3 : (∏ p ∈ in0 w, chiB (getB0 p o₁)) = ∏ p ∈ in0 w, chiB (getB0 p o₂) := by
        apply Finset.prod_congr rfl; intro p hp
        obtain ⟨hpPK, hnxtp⟩ := Finset.mem_filter.mp hp
        have hpP : p ∈ P_out := (Finset.mem_sdiff.mp hpPK).1
        have hpw : G.dir p w := hnxtp ▸ (hnxt p hpPK).2
        exact congrArg chiB (hb0_eq p hpP (Or.inr hpw))
      have hE4 : (∏ p ∈ paW w, if hpw : w ∈ chOut p then chiB (getBE p w hpw o₁) else (1 : ℝ)) =
          ∏ p ∈ paW w, if hpw : w ∈ chOut p then chiB (getBE p w hpw o₂) else 1 := by
        apply Finset.prod_congr rfl; intro p hp
        obtain ⟨hpW, hpw⟩ := Finset.mem_filter.mp hp
        split_ifs with hchp
        · exact congrArg chiB (hbE_eq p w hchp hpW (Or.inr hpw))
        · rfl
      rw [hE1, hE2, hE3, hE4]
    · rfl
  -- Channel-1 sum-to-1 over `Fin (sz₁ w)` (for fixed Channel-2 bit `b2 : Bool`)!
  have hf1_sum_ch1 : ∀ w (hwNotWB : w ∉ W_B) zbit (o : ObsAssign (finDom sz hsz)) (b2 : Bool),
      ∑ a : Fin (sz₁ w), f1 w zbit (Function.update o w (toSz w hwNotWB (a, b2))) = 1 := by
    intro w hwNotWB zbit o b2
    have hdec_upd : ∀ (a : Fin (sz₁ w)),
        decCh1 w hwNotWB (Function.update o w (toSz w hwNotWB (a, b2)) w) = a := by
      intro a; rw [Function.update_self]; dsimp only [decCh1]; rw [Equiv.symm_apply_apply]
    by_cases hwP : w ∈ P_out
    · have hsum_par : ∑ a : Fin (sz₁ w),
          par1 w (Function.update o w (toSz w hwNotWB (a, b2))) = 0 := by
        by_cases hwW : w ∈ W_out
        · rw [← Equiv.sum_comp (eW w hwW)]
          let flipW : (Bool × (chOut w → Bool)) ≃ (Bool × (chOut w → Bool)) :=
            ⟨fun p => (!p.1, p.2), fun p => (!p.1, p.2), fun ⟨_, _⟩ => by simp, fun ⟨_, _⟩ => by simp⟩
          apply MultiInputSingleCComp.sum_eq_zero_of_equiv_neg flipW
          intro s
          set o1 := Function.update o w (toSz w hwNotWB (eW w hwW (flipW s), b2))
          set o2 := Function.update o w (toSz w hwNotWB (eW w hwW s, b2))
          have hd1 : decCh1 w hwNotWB (o1 w) = eW w hwW (flipW s) := hdec_upd _
          have hd2 : decCh1 w hwNotWB (o2 w) = eW w hwW s := hdec_upd _
          have hne_eq : ∀ z, z ≠ w → o1 z = o2 z := fun z hz => by simp [o1, o2, hz]
          dsimp only [par1]
          have h1 : chiB (getB0 w o1) = -chiB (getB0 w o2) := by
            simp only [getB0, hwW, ↓reduceDIte, hd1, hd2, Equiv.symm_apply_apply, flipW,
              Equiv.coe_fn_mk, chiB_not]
          have h2 : (if hwW' : w ∈ W_out then ∏ c : chOut w, chiB (getBE w c.val c.2 o1) else (1 : ℝ)) =
              (if hwW' : w ∈ W_out then ∏ c : chOut w, chiB (getBE w c.val c.2 o2) else 1) := by
            simp only [hwW, ↓reduceDIte]
            apply Finset.prod_congr rfl; intro c _
            simp only [getBE, hwW, ↓reduceDIte, hd1, hd2, Equiv.symm_apply_apply, flipW, Equiv.coe_fn_mk]
          have h3 : (∏ p ∈ in0 w, chiB (getB0 p o1)) = ∏ p ∈ in0 w, chiB (getB0 p o2) :=
            Finset.prod_congr rfl (fun p hp => by
              have hpw : G.dir p w := (Finset.mem_filter.mp hp).2 ▸ (hnxt p (Finset.mem_filter.mp hp).1).2
              have hne : p ≠ w := fun e => G.acyclic w (Relation.TransGen.single (e ▸ hpw))
              dsimp only [getB0]; split_ifs <;> simp [hne_eq p hne])
          have h4 : (∏ p ∈ paW w, if hpw : w ∈ chOut p then chiB (getBE p w hpw o1) else (1 : ℝ)) =
              ∏ p ∈ paW w, if hpw : w ∈ chOut p then chiB (getBE p w hpw o2) else 1 :=
            Finset.prod_congr rfl (fun p hp => by
              have hpw : G.dir p w := (Finset.mem_filter.mp hp).2
              have hne : p ≠ w := fun e => G.acyclic w (Relation.TransGen.single (e ▸ hpw))
              split_ifs
              · dsimp only [getBE]; split_ifs <;> simp [hne_eq p hne]
              · rfl)
          rw [h1, h2, h3, h4]; ring
        · have hwX : w ∈ X_out := by by_contra h; exact hwW (Finset.mem_sdiff.mpr ⟨hwP, h⟩)
          rw [← Equiv.sum_comp (eX w hwW hwX)]
          let flipX : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
          apply MultiInputSingleCComp.sum_eq_zero_of_equiv_neg flipX
          intro s
          set o1 := Function.update o w (toSz w hwNotWB (eX w hwW hwX (flipX s), b2))
          set o2 := Function.update o w (toSz w hwNotWB (eX w hwW hwX s, b2))
          have hd1 : decCh1 w hwNotWB (o1 w) = eX w hwW hwX (flipX s) := hdec_upd _
          have hd2 : decCh1 w hwNotWB (o2 w) = eX w hwW hwX s := hdec_upd _
          have hne_eq : ∀ z, z ≠ w → o1 z = o2 z := fun z hz => by simp [o1, o2, hz]
          dsimp only [par1]
          have h1 : chiB (getB0 w o1) = -chiB (getB0 w o2) := by
            simp only [getB0, hwW, hwX, ↓reduceDIte, hd1, hd2, Equiv.symm_apply_apply, flipX,
              Equiv.coe_fn_mk, chiB_not]
          have h2 : (if hwW' : w ∈ W_out then ∏ c : chOut w, chiB (getBE w c.val c.2 o1) else (1 : ℝ)) =
              (if hwW' : w ∈ W_out then ∏ c : chOut w, chiB (getBE w c.val c.2 o2) else 1) := by
            simp [hwW]
          have h3 : (∏ p ∈ in0 w, chiB (getB0 p o1)) = ∏ p ∈ in0 w, chiB (getB0 p o2) :=
            Finset.prod_congr rfl (fun p hp => by
              have hpw : G.dir p w := (Finset.mem_filter.mp hp).2 ▸ (hnxt p (Finset.mem_filter.mp hp).1).2
              have hne : p ≠ w := fun e => G.acyclic w (Relation.TransGen.single (e ▸ hpw))
              dsimp only [getB0]; split_ifs <;> simp [hne_eq p hne])
          have h4 : (∏ p ∈ paW w, if hpw : w ∈ chOut p then chiB (getBE p w hpw o1) else (1 : ℝ)) =
              ∏ p ∈ paW w, if hpw : w ∈ chOut p then chiB (getBE p w hpw o2) else 1 :=
            Finset.prod_congr rfl (fun p hp => by
              have hpw : G.dir p w := (Finset.mem_filter.mp hp).2
              have hne : p ≠ w := fun e => G.acyclic w (Relation.TransGen.single (e ▸ hpw))
              split_ifs
              · dsimp only [getBE]; split_ifs <;> simp [hne_eq p hne]
              · rfl)
          rw [h1, h2, h3, h4]; ring
      dsimp only [f1]; simp only [hwP, ↓reduceIte]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_par, mul_zero, add_zero]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_div]
      have hden : (sz₁ w : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hsz₁_pos w)
      exact inv_mul_cancel₀ hden
    · dsimp only [f1]; simp only [hwP, ↓reduceIte]
      have hsz1 : sz₁ w = 1 := by
        have hwNotW : w ∉ W_out := fun h => hwP (Finset.mem_sdiff.mp h).1
        have hwNotX : w ∉ X_out := fun h => hwP (hXsub h)
        simp [sz₁, hwNotW, hwNotX]
      simp [hsz1]
  -- Pick tiny `η > 0` for Channel 2!
  set maxSz₁ : ℕ := Finset.univ.sup sz₁
  have hmaxSz₁_ge : ∀ w, sz₁ w ≤ maxSz₁ := fun w => Finset.le_sup (f := sz₁) (Finset.mem_univ w)
  have hmaxSz₁_pos : 0 < maxSz₁ := lt_of_lt_of_le (hsz₁_pos v) (hmaxSz₁_ge v)
  set c_fac : ℝ := 1 / (4 * (maxSz₁ : ℝ))
  have hc_fac_pos : 0 < c_fac := by positivity
  have hc_fac_le1 : c_fac ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (maxSz₁ : ℝ) := by exact_mod_cast hmaxSz₁_pos
    rw [div_le_one (by positivity)]; linarith
  set c₀ : ℝ := c_fac ^ P_T.card
  have hc₀_pos : 0 < c₀ := pow_pos hc_fac_pos _
  set Nobs : ℕ := Fintype.card (ObsAssign (finDom sz hsz))
  set η : ℝ := min (1 / 4 : ℝ) (c₀ / (2 * (Nobs : ℝ) + 2))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le14 : η ≤ 1 / 4 := min_le_left _ _
  have hη_lt_c0 : η ≤ c₀ / (2 * (Nobs : ℝ) + 2) := min_le_right _ _
  -- Channel-2 binary noisy-AND factor `f2` (reads ONLY `o p % 2 = 0` for `p ∈ P_T`!)
  let f2 : V → ObsAssign (finDom sz hsz) → ℝ := fun w o =>
    if w ∈ P_T then
      if ∀ p ∈ P_T, G.dir p w → (o p).val % 2 = 0 then
        if (o w).val % 2 = 0 then 1 - η else η
      else
        if (o w).val % 2 = 0 then η else 1 - η
    else 1 / 2
  have hf2_pos : ∀ w o, 0 < f2 w o := by
    intro w o; dsimp only [f2]; split_ifs <;> linarith
  have hf2_le1 : ∀ w o, f2 w o ≤ 1 := by
    intro w o; dsimp only [f2]; split_ifs <;> linarith
  have hf2_sum_ch2 : ∀ w (hwNotWB : w ∉ W_B) (o : ObsAssign (finDom sz hsz)) (a : Fin (sz₁ w)),
      ∑ b2 : Bool, f2 w (Function.update o w (toSz w hwNotWB (a, b2))) = 1 := by
    intro w hwNotWB o a
    rw [Fintype.sum_bool]
    have hpa : ∀ b2 : Bool,
        (∀ p ∈ P_T, G.dir p w → (Function.update o w (toSz w hwNotWB (a, b2)) p).val % 2 = 0) ↔
        (∀ p ∈ P_T, G.dir p w → (o p).val % 2 = 0) := by
      intro b2; constructor <;> intro h p hp hpw
      · have hne : p ≠ w := fun e => G.acyclic w (Relation.TransGen.single (e ▸ hpw))
        simpa [Function.update_of_ne hne] using h p hp hpw
      · have hne : p ≠ w := fun e => G.acyclic w (Relation.TransGen.single (e ▸ hpw))
        simpa [Function.update_of_ne hne] using h p hp hpw
    dsimp only [f2]
    by_cases hwP : w ∈ P_T
    · simp only [hwP, hpa, Function.update_self, htoSz_mod2 w hwNotWB a, Bool.true_eq_false, ↓reduceIte]
      split_ifs <;> ring
    · simp [hwP]; ring
  -- Combined `f1 * f2` sum-to-1 on any `w ∉ W_B`!
  have hprod_sum_one : ∀ w (hwNotWB : w ∉ W_B) zbit (o : ObsAssign (finDom sz hsz)),
      ∑ x : (finDom sz hsz).Dom w, f1 w zbit (Function.update o w x) * f2 w (Function.update o w x) = 1 := by
    intro w hwNotWB zbit o
    rw [← Equiv.sum_comp (toSz w hwNotWB), Fintype.sum_prod_type]
    have hsplit : ∀ a : Fin (sz₁ w), ∀ b2 : Bool,
        f1 w zbit (Function.update o w (toSz w hwNotWB (a, b2))) =
        f1 w zbit (Function.update o w (toSz w hwNotWB (a, false))) := by
      intro a b2
      apply hf1_local; intro z hzP _
      by_cases hzw : z = w
      · subst hzw
        rw [Function.update_self, Function.update_self]
        dsimp only [decCh1]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      · simp [Function.update_of_ne hzw]
    have hinner : ∀ a : Fin (sz₁ w),
        ∑ b2 : Bool, f1 w zbit (Function.update o w (toSz w hwNotWB (a, b2))) *
          f2 w (Function.update o w (toSz w hwNotWB (a, b2))) =
        f1 w zbit (Function.update o w (toSz w hwNotWB (a, false))) := by
      intro a
      simp_rw [hsplit a, ← Finset.mul_sum, hf2_sum_ch2 w hwNotWB o a, mul_one]
    simp_rw [hinner]
    exact hf1_sum_ch1 w hwNotWB zbit o false
  -- Build `fEnt` and `fBase : StochTable`!
  let fEnt : V → Bool → ObsAssign (finDom sz hsz) → ℝ := fun a b o => f1 a b o * f2 a o
  let fBase : StochTable G (finDom sz hsz) :=
    { val := fun w o => if w ∈ W_B then 1 / (sz w : ℝ) else f1 w false o * f2 w o
      pos := fun w o => by
        split_ifs
        · exact div_pos one_pos (by exact_mod_cast (by have := hsz w; omega : 0 < sz w))
        · exact mul_pos (hf1_pos w false o) (hf2_pos w o)
      local_eq := fun w o₁ o₂ hw hdir => by
        split_ifs
        · rfl
        · refine congrArg₂ (· * ·) ?_ ?_
          · apply hf1_local; intro z hzP hzw
            rcases hzw with rfl | hzw
            · rw [hw]
            · rw [hdir z hzw]
          · dsimp only [f2]
            by_cases hwP : w ∈ P_T
            · simp only [hwP, hw, ↓reduceIte]
              have hiff : (∀ p ∈ P_T, G.dir p w → (o₁ p).val % 2 = 0) ↔
                  (∀ p ∈ P_T, G.dir p w → (o₂ p).val % 2 = 0) := by
                constructor <;> intro h p hp hpw
                · rw [← hdir p hpw]; exact h p hp hpw
                · rw [hdir p hpw]; exact h p hp hpw
              simp only [hiff]
            · simp [hwP]
      sum_one := fun w o => by
        by_cases hw : w ∈ W_B
        · simp only [hw, ↓reduceIte]
          change ∑ _x : Fin (sz w), 1 / (sz w : ℝ) = 1
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
          exact mul_inv_cancel₀ (by exact_mod_cast (by have := hsz w; omega : sz w ≠ 0))
        · simp only [hw, ↓reduceIte]
          exact hprod_sum_one w hw false o }
  -- Run `hWalkFull` across all of `B`!
  have hInvFull := hWalkFull sz hsz hsz_W fEnt
    (by
      intro a ha b o₁ o₂ haeq hpa
      have haPout : a ∈ P_out := hAsub ha
      have haNotPT : a ∉ P_T := Finset.disjoint_right.mp hdisj_PT_A ha
      dsimp only [fEnt]; refine congrArg₂ (· * ·) ?_ ?_
      · apply hf1_local; intro z hzP hzw
        rcases hzw with rfl | hzw
        · rw [haeq]
        · rw [hpa z hzw (Finset.mem_sdiff.mp hzP).2]
      · simp [f2, haNotPT])
    (fun a ha b o => hprod_sum_one a (hPout_not_WB a (hAsub ha)) b o)
  obtain ⟨α, hα⟩ := hInvFull.span fBase
  let k₀ : ∀ w : (∅ : Finset V), Fin (sz w.val - 1) := fun w => absurd w.2 (Finset.notMem_empty w.val)
  -- Weight function `cW z` summing to `1`!
  let cW : (A_ent → Bool) → ℝ := fun z =>
    (1 / (2 : ℝ) ^ A_ent.card) * (1 - (2 : ℝ) ^ P_out.card * ∏ a : A_ent, chiB (z a))
  have hcW_sum : ∑ z : A_ent → Bool, cW z = 1 := by
    have h1 : ∑ z : A_ent → Bool, cW z =
        (1 / (2 : ℝ) ^ A_ent.card) *
        ((∑ _z : A_ent → Bool, (1 : ℝ)) -
         (2 : ℝ) ^ P_out.card * ∑ z : A_ent → Bool, ∏ a ∈ (Finset.univ : Finset A_ent), chiB (z a)) := by
      rw [mul_sub, Finset.mul_sum, ← mul_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro z _; dsimp only [cW]; ring
    rw [h1, sum_prod_chiB_bool (Finset.univ : Finset A_ent)]
    have huniv_ne : (Finset.univ : Finset A_ent) ≠ ∅ := by
      obtain ⟨a, ha⟩ := hA_ne
      exact Finset.nonempty_iff_ne_empty.mp ⟨⟨a, ha⟩, Finset.mem_univ _⟩
    simp only [huniv_ne, ↓reduceIte, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat, one_div]
    exact inv_mul_cancel₀ (by positivity)
  -- LHS (`evalNet P_T`) is independent of `z` (since `Disjoint P_T A_ent`)!
  let valT : ℝ := evalNet P_T (X_T ∪ (Finset.univ \ P_T))
    (combTable G hsz W_B ∅ B ∅ A_ent (fExtraOf hsz fEnt A_ent (fun _ => false)) fBase.val k₀)
    (obsZero hsz)
  have hLHS_indep : ∀ z : A_ent → Bool,
      evalNet P_T (X_T ∪ (Finset.univ \ P_T))
        (combTable G hsz W_B ∅ B ∅ A_ent (fExtraOf hsz fEnt A_ent z) fBase.val k₀)
        (obsZero hsz) = valT := by
    intro z
    apply evalNet_congr_on; intro o _ w hwP
    have hwNotA : w ∉ A_ent := Finset.disjoint_left.mp hdisj_PT_A hwP
    simp [combTable, hwNotA]
  -- Now prove `∑ z, cW z * evalNet P_E (z, r) = 0` for EVERY row `r`!
  have hRHS_zero : ∀ r : RowAssign (finDom sz hsz) U_E,
      ∑ z : A_ent → Bool, cW z *
        evalNet P_E U_E
          (combTable G hsz W_B ∅ B ∅ A_ent (fExtraOf hsz fEnt A_ent z) fBase.val k₀)
          (extRow (obsZero hsz) r) = 0 := by
    intro r
    let StateW := ∀ u : W_out, Bool × (chOut u.val → Bool)
    let O_rest := (∀ u : W_out, Bool) × (∀ w : {w // w ∉ W_out}, (finDom sz hsz).Dom w.val)
    let mkObs : StateW → O_rest → ObsAssign (finDom sz hsz) := fun o1 oR w =>
      if hwW : w ∈ W_out then
        toSz w (hPout_not_WB w (Finset.mem_sdiff.mp hwW).1) (eW w hwW (o1 ⟨w, hwW⟩), oR.1 ⟨w, hwW⟩)
      else oR.2 ⟨w, hwW⟩
    let splitObs : ObsAssign (finDom sz hsz) ≃ StateW × O_rest :=
      { toFun := fun o =>
          (fun u => (eW u.val u.2).symm (decCh1 u.val (hPout_not_WB u.val (Finset.mem_sdiff.mp u.2).1) (o u.val)),
           (fun u => ((toSz u.val (hPout_not_WB u.val (Finset.mem_sdiff.mp u.2).1)).symm (o u.val)).2,
            fun w => o w.val))
        invFun := fun p => mkObs p.1 p.2
        left_inv := fun o => by
          funext w; dsimp only [mkObs]
          by_cases hwW : w ∈ W_out
          · simp only [hwW, ↓reduceDIte, decCh1, Equiv.apply_symm_apply, Prod.mk.eta]
          · simp [hwW]
        right_inv := fun ⟨o1, oR1, oR2⟩ => by
          refine Prod.ext (funext fun u => ?_) (Prod.ext (funext fun u => ?_) (funext fun u => ?_))
          · dsimp only [mkObs, decCh1]; simp only [u.2, ↓reduceDIte, Equiv.symm_apply_apply]
          · dsimp only [mkObs]; simp only [u.2, ↓reduceDIte, Equiv.symm_apply_apply]
          · dsimp only [mkObs]; simp [u.2] }
    have hWout_disj_UE : Disjoint W_out U_E := by
      rw [Finset.disjoint_left]; intro w hwW hwU
      have hwP' : w ∈ P' := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hwW).1).1
      have hwNotX' : w ∉ X' := fun h => (Finset.mem_sdiff.mp hwW).2
        (Finset.mem_sdiff.mpr ⟨h, (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hwW).1).2⟩)
      rcases Finset.mem_union.mp hwU with hXE | hNotPE
      · exact hwNotX' (hX'eq.symm ▸ Finset.mem_inter.mpr ⟨hXE, hwP'⟩)
      · exact (Finset.mem_sdiff.mp hNotPE).2 (hP'PE hwP')
    have hPout_sub_PE : P_out ⊆ P_E := (Finset.sdiff_subset).trans hP'PE
    let b0_obs : O_rest → V → Bool := fun oR w =>
      if hwW : w ∈ W_out then false
      else if hwX : w ∈ X_out then
        (eX w hwW hwX).symm (decCh1 w (hPout_not_WB w (hXsub hwX)) (oR.2 ⟨w, hwW⟩))
      else false
    let parW : O_rest → StateW → V → ℝ := fun oR o1 w =>
      (if hw : w ∈ W_out then chiB (o1 ⟨w, hw⟩).1 * ∏ c : chOut w, chiB ((o1 ⟨w, hw⟩).2 c)
       else chiB (b0_obs oR w)) *
      (∏ p ∈ in0 w, if hp : p ∈ W_out then chiB (o1 ⟨p, hp⟩).1 else chiB (b0_obs oR p)) *
      (∏ p ∈ paW w,
        if hp : p ∈ W_out then
          if hpw : w ∈ chOut p then chiB ((o1 ⟨p, hp⟩).2 ⟨w, hpw⟩) else 1
        else 1)
    let o1Zero : StateW := fun _ => (false, fun _ => false)
    let C_rest : O_rest → ℝ := fun oR =>
      (if AgreeOn U_E (mkObs o1Zero oR) (extRow (obsZero hsz) r) then (1 : ℝ) else 0) *
      (∏ w ∈ P_E \ P_out, combTable G hsz W_B ∅ B ∅ A_ent (fExtraOf hsz fEnt A_ent (fun _ => false))
        fBase.val k₀ w (mkObs o1Zero oR)) *
      (∏ w ∈ P_out, (1 / (sz₁ w : ℝ)) * f2 w (mkObs o1Zero oR))
    have hfactor : ∀ (z : A_ent → Bool) (o1 : StateW) (oR : O_rest),
        (if AgreeOn U_E (mkObs o1 oR) (extRow (obsZero hsz) r) then (1 : ℝ) else 0) *
          ∏ w ∈ P_E, combTable G hsz W_B ∅ B ∅ A_ent (fExtraOf hsz fEnt A_ent z) fBase.val k₀ w (mkObs o1 oR) =
        C_rest oR *
          ∏ w ∈ P_out, (1 + (1 / 2 : ℝ) * (if hw : w ∈ A_ent then chiB (z ⟨w, hw⟩) else 1) * parW oR o1 w) := by
      intro z o1 oR
      have hag_eq : AgreeOn U_E (mkObs o1 oR) (extRow (obsZero hsz) r) ↔
          AgreeOn U_E (mkObs o1Zero oR) (extRow (obsZero hsz) r) := by
        constructor <;> intro h w hw
        · have hwNotW : w ∉ W_out := Finset.disjoint_right.mp hWout_disj_UE hw
          simpa [mkObs, hwNotW] using h w hw
        · have hwNotW : w ∉ W_out := Finset.disjoint_right.mp hWout_disj_UE hw
          simpa [mkObs, hwNotW] using h w hw
      have hmod2_eq : ∀ w, ((mkObs o1 oR w).val % 2 = 0) ↔ ((mkObs o1Zero oR w).val % 2 = 0) := by
        intro w; dsimp only [mkObs]
        by_cases hwW : w ∈ W_out
        · simp only [hwW, ↓reduceDIte, htoSz_mod2]
        · simp [hwW]
      have hf2_eq : ∀ w, f2 w (mkObs o1 oR) = f2 w (mkObs o1Zero oR) := by
        intro w; dsimp only [f2]
        by_cases hwP : w ∈ P_T
        · simp only [hwP, hmod2_eq, ↓reduceIte]
        · simp [hwP]
      have hout_eq : ∏ w ∈ P_E \ P_out, combTable G hsz W_B ∅ B ∅ A_ent (fExtraOf hsz fEnt A_ent z)
            fBase.val k₀ w (mkObs o1 oR) =
          ∏ w ∈ P_E \ P_out, combTable G hsz W_B ∅ B ∅ A_ent (fExtraOf hsz fEnt A_ent (fun _ => false))
            fBase.val k₀ w (mkObs o1Zero oR) := by
        apply Finset.prod_congr rfl; intro w hw
        have hwNotPout : w ∉ P_out := (Finset.mem_sdiff.mp hw).2
        have hwNotA : w ∉ A_ent := fun h => hwNotPout (hAsub h)
        simp only [combTable, hwNotA, ↓reduceIte]
        by_cases hwB : w ∈ B
        · simp only [hwB, ↓reduceIte]
          have hwNotW : w ∉ W_out := fun h => hwNotPout (Finset.mem_sdiff.mp h).1
          unfold walkFactor
          congr 1
          · unfold selfMask; simp [mkObs, hwNotW]
          · unfold paMask
            apply Finset.prod_congr rfl; intro p hp
            have hpw : G.dir p w := (Finset.mem_filter.mp hp).2
            have hpNotW : p ∉ W_out := by
              intro hpW
              have hpP' : p ∈ P' := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hpW).1).1
              have hpNotB : p ∉ B := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hpW).1).2
              have hpNotXE : p ∉ X_E := fun h => (Finset.mem_sdiff.mp hpW).2
                (Finset.mem_sdiff.mpr ⟨hX'eq.symm ▸ Finset.mem_inter.mpr ⟨h, hpP'⟩, hpNotB⟩)
              exact hpNotB (hno_WE_to_B w hwB p (Finset.mem_sdiff.mpr ⟨hP'PE hpP', hpNotXE⟩) hpw)
            simp [mkObs, hpNotW]
        · simp only [hwB, ↓reduceIte]
          dsimp only [fBase]; split_ifs with hwWB
          · rfl
          · simp only [f1, hwNotPout, ↓reduceIte, one_mul, hf2_eq w]
      have hpar_eq : ∀ w ∈ P_out, par1 w (mkObs o1 oR) = parW oR o1 w := by
        intro w hwP
        have hdec_W : ∀ u (huW : u ∈ W_out),
            (eW u huW).symm (decCh1 u (hPout_not_WB u (Finset.mem_sdiff.mp huW).1) (mkObs o1 oR u)) =
            o1 ⟨u, huW⟩ := by
          intro u huW
          dsimp only [mkObs, decCh1]; simp only [huW, ↓reduceDIte, Equiv.symm_apply_apply]
        have hb0_match : ∀ u ∈ P_out,
            getB0 u (mkObs o1 oR) = if huW : u ∈ W_out then (o1 ⟨u, huW⟩).1 else b0_obs oR u := by
          intro u huP; dsimp only [getB0, b0_obs]
          by_cases huW : u ∈ W_out
          · simp only [huW, ↓reduceDIte, hdec_W u huW]
          · simp only [huW, ↓reduceDIte, mkObs]
        have hbE_match : ∀ u c (hc : c ∈ chOut u) (huW : u ∈ W_out),
            getBE u c hc (mkObs o1 oR) = (o1 ⟨u, huW⟩).2 ⟨c, hc⟩ := by
          intro u c hc huW; dsimp only [getBE]; simp only [huW, ↓reduceDIte, hdec_W u huW]
        dsimp only [par1, parW]
        congr 1; congr 1
        · by_cases hwW : w ∈ W_out
          · simp only [hwW, ↓reduceDIte, hb0_match w hwP]
            congr 1; apply Finset.prod_congr rfl; intro c _
            rw [hbE_match w c.val c.2 hwW]
          · simp only [hwW, ↓reduceDIte, hb0_match w hwP, mul_one]
        · apply Finset.prod_congr rfl; intro p hp
          have hpP : p ∈ P_out := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
          rw [hb0_match p hpP]; split_ifs <;> rfl
        · apply Finset.prod_congr rfl; intro p hp
          have hpW : p ∈ W_out := (Finset.mem_filter.mp hp).1
          simp only [hpW, ↓reduceDIte]
          split_ifs with hpw
          · rw [hbE_match p w hpw hpW]
          · rfl
      have hin_eq : ∏ w ∈ P_out, combTable G hsz W_B ∅ B ∅ A_ent (fExtraOf hsz fEnt A_ent z)
            fBase.val k₀ w (mkObs o1 oR) =
          (∏ w ∈ P_out, (1 / (sz₁ w : ℝ)) * f2 w (mkObs o1Zero oR)) *
          ∏ w ∈ P_out, (1 + (1 / 2 : ℝ) * (if hw : w ∈ A_ent then chiB (z ⟨w, hw⟩) else 1) * parW oR o1 w) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro w hwP
        have hwNotB : w ∉ B := (Finset.mem_sdiff.mp hwP).2
        have hwNotWB : w ∉ W_B := hPout_not_WB w hwP
        simp only [combTable, hwNotB, ↓reduceIte]
        by_cases hwA : w ∈ A_ent
        · simp only [hwA, ↓reduceIte, ↓reduceDIte, fExtraOf, fEnt, f1, hwP, hf2_eq w, hpar_eq w hwP]
          ring
        · simp only [hwA, ↓reduceIte, ↓reduceDIte, fBase, hwNotWB, f1, hwP, chiB, Bool.false_eq_true,
            hf2_eq w, hpar_eq w hwP]
          ring
      rw [← Finset.prod_sdiff hPout_sub_PE, hout_eq, hin_eq]
      simp only [hag_eq]
      dsimp only [C_rest]; ring
    have heval_eq : ∀ z : A_ent → Bool,
        evalNet P_E U_E
          (combTable G hsz W_B ∅ B ∅ A_ent (fExtraOf hsz fEnt A_ent z) fBase.val k₀)
          (extRow (obsZero hsz) r) =
        ∑ oR : O_rest, C_rest oR *
          ∑ o1 : StateW, ∏ w ∈ P_out,
            (1 + (1 / 2 : ℝ) * (if hw : w ∈ A_ent then chiB (z ⟨w, hw⟩) else 1) * parW oR o1 w) := by
      intro z; unfold evalNet
      rw [← Equiv.sum_comp splitObs.symm, Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl; intro oR _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro o1 _
      exact hfactor z o1 oR
    simp_rw [heval_eq]
    rw [Finset.sum_congr rfl (fun z _ => Finset.mul_sum _ _ _)]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro oR _
    by_cases hC0 : C_rest oR = 0
    · exact Finset.sum_eq_zero (fun z _ => by rw [hC0, zero_mul, mul_zero])
    · have hK0 : ∀ k ∈ K, b0_obs oR k = false := by
        intro k hkK
        obtain ⟨hkXout, hkPa⟩ := Finset.mem_inter.mp hkK
        obtain ⟨b, hbB, hkb⟩ := (Finset.mem_filter.mp hkPa).2
        have hkPout : k ∈ P_out := hXsub hkXout
        have hkNotW : k ∉ W_out := fun h => (Finset.mem_sdiff.mp h).2 hkXout
        have hbPE_notPout : b ∈ P_E \ P_out :=
          Finset.mem_sdiff.mpr ⟨hBPE hbB, fun h => (Finset.mem_sdiff.mp h).2 hbB⟩
        have hok0 : mkObs o1Zero oR k = zeroOf hsz k := by
          by_contra hne
          apply hC0; dsimp only [C_rest]
          have hwf0 : combTable G hsz W_B ∅ B ∅ A_ent (fExtraOf hsz fEnt A_ent (fun _ => false))
              fBase.val k₀ b (mkObs o1Zero oR) = 0 := by
            simp only [combTable, hbB, ↓reduceIte]
            exact walkFactor_zero_eq_zero_of_pa_ne G hsz W_B ∅ ∅ b k hkb (Finset.notMem_empty k)
              (mkObs o1Zero oR) hne
          rw [Finset.prod_eq_zero hbPE_notPout hwf0, mul_zero, zero_mul]
        have hoR0 : oR.2 ⟨k, hkNotW⟩ = zeroOf hsz k := by
          simpa [mkObs, hkNotW] using hok0
        have hkNotWB := hPout_not_WB k hkPout
        dsimp only [b0_obs]; simp only [hkNotW, hkXout, ↓reduceDIte, hoR0]
        dsimp only [decCh1]; rw [htoSz_zero k hkNotWB]
        exact heX_zero k hkNotW hkXout
      have hpull : (∑ z : A_ent → Bool, cW z * (C_rest oR *
          ∑ o1 : StateW, ∏ w ∈ P_out,
            (1 + (1 / 2 : ℝ) * (if hw : w ∈ A_ent then chiB (z ⟨w, hw⟩) else 1) * parW oR o1 w))) =
          C_rest oR * (∑ z : A_ent → Bool, cW z *
          ∑ o1 : StateW, ∏ w ∈ P_out,
            (1 + (1 / 2 : ℝ) * (if hw : w ∈ A_ent then chiB (z ⟨w, hw⟩) else 1) * parW oR o1 w)) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring
      rw [hpull, channel1_annihilation hXsub hKsub hAsub hA_ne nxt hnxt hconn_A (b0_obs oR) hK0, mul_zero]
  -- Combine: `valT = 0`!
  have hvalT_zero : valT = 0 := by
    calc valT = (∑ z : A_ent → Bool, cW z) * valT := by rw [hcW_sum, one_mul]
      _ = ∑ z : A_ent → Bool, cW z *
            evalNet P_T (X_T ∪ (Finset.univ \ P_T))
              (combTable G hsz W_B ∅ B ∅ A_ent (fExtraOf hsz fEnt A_ent z) fBase.val k₀)
              (obsZero hsz) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun z _ => by rw [hLHS_indep z])
      _ = ∑ z : A_ent → Bool, cW z *
            ∑ r, α r * evalNet P_E U_E
              (combTable G hsz W_B ∅ B ∅ A_ent (fExtraOf hsz fEnt A_ent z) fBase.val k₀)
              (extRow (obsZero hsz) r) := by
          exact Finset.sum_congr rfl (fun z _ => by rw [hα k₀ z])
      _ = ∑ r, α r * ∑ z : A_ent → Bool, cW z *
            evalNet P_E U_E
              (combTable G hsz W_B ∅ B ∅ A_ent (fExtraOf hsz fEnt A_ent z) fBase.val k₀)
              (extRow (obsZero hsz) r) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun z _ => by ring))
      _ = 0 := Finset.sum_eq_zero (fun r _ => by rw [hRHS_zero r, mul_zero])
  -- Finally, prove `valT > 0` by `evalNet_pos_of_zero_barrier` with `isZero w x := (x.val % 2 = 0)`!
  let fT := combTable G hsz W_B ∅ B ∅ A_ent (fExtraOf hsz fEnt A_ent (fun _ => false)) fBase.val k₀
  have hbound : ∀ w ∈ P_T, ∀ o, |fT w o| ≤ 1 := by
    intro w hwP o; dsimp only [fT, combTable]
    have hwNotA : w ∉ A_ent := Finset.disjoint_left.mp hdisj_PT_A hwP
    by_cases hwB : w ∈ B
    · simp only [hwB, ↓reduceIte]; exact abs_walkFactor_le_one G hsz _ _ ∅ _ w o
    · simp only [hwB, hwNotA, ↓reduceIte]
      have hwNotWB : w ∉ W_B := fun h => hwB (Finset.mem_sdiff.mp h).1
      dsimp only [fBase]; simp only [hwNotWB, ↓reduceIte]
      have hpos := mul_pos (hf1_pos w false o) (hf2_pos w o)
      rw [abs_of_pos hpos]
      nlinarith [hf1_pos w false o, hf1_le1 w false o, hf2_pos w o, hf2_le1 w o]
  have hobs₀_fac : ∀ w ∈ P_T, c_fac ≤ fT w (obsZero hsz) := by
    intro w hwP; dsimp only [fT, combTable]
    have hwNotA : w ∉ A_ent := Finset.disjoint_left.mp hdisj_PT_A hwP
    by_cases hwB : w ∈ B
    · simp only [hwB, ↓reduceIte]
      have hk_eq : k₀ = (fun z => ⟨0, by have := hsz z.val; omega⟩) :=
        funext (fun z => absurd z.2 (Finset.notMem_empty z.val))
      rw [hk_eq, walkFactor_zero_obsZero]; exact hc_fac_le1
    · simp only [hwB, hwNotA, ↓reduceIte]
      have hwNotWB : w ∉ W_B := fun h => hwB (Finset.mem_sdiff.mp h).1
      dsimp only [fBase]; simp only [hwNotWB, ↓reduceIte]
      have hf1_ge : 1 / (2 * (maxSz₁ : ℝ)) ≤ f1 w false (obsZero hsz) := by
        dsimp only [f1]; split_ifs with hwPout
        · have hden : (0 : ℝ) < (sz₁ w : ℝ) := by exact_mod_cast hsz₁_pos w
          have hle : (sz₁ w : ℝ) ≤ (maxSz₁ : ℝ) := by exact_mod_cast hmaxSz₁_ge w
          have hpar := habs_par1 w (obsZero hsz)
          have hge : -1 ≤ par1 w (obsZero hsz) := (abs_le.mp (le_of_eq hpar)).1
          have h2 : (1 / 2 : ℝ) ≤ 1 + (1 / 2 : ℝ) * chiB false * par1 w (obsZero hsz) := by
            simp only [chiB, Bool.false_eq_true, ↓reduceIte, mul_one]; linarith
          calc 1 / (2 * (maxSz₁ : ℝ))
              = (1 / (maxSz₁ : ℝ)) * (1 / 2) := by ring
            _ ≤ (1 / (sz₁ w : ℝ)) * (1 / 2) := by
                gcongr
            _ ≤ (1 / (sz₁ w : ℝ)) * (1 + (1 / 2 : ℝ) * chiB false * par1 w (obsZero hsz)) := by
                gcongr
        · have h1 : (1 : ℝ) ≤ (maxSz₁ : ℝ) := by exact_mod_cast hmaxSz₁_pos
          rw [div_le_one (by positivity)]; linarith
      have hf2_ge : (1 / 2 : ℝ) ≤ f2 w (obsZero hsz) := by
        dsimp only [f2]
        have hall : ∀ p ∈ P_T, G.dir p w → (obsZero hsz p).val % 2 = 0 := fun _ _ _ => rfl
        have hw0 : (obsZero hsz w).val % 2 = 0 := rfl
        rw [if_pos hwP, if_pos hall, if_pos hw0]; linarith
      calc c_fac = (1 / (2 * (maxSz₁ : ℝ))) * (1 / 2) := by dsimp only [c_fac]; ring
        _ ≤ f1 w false (obsZero hsz) * f2 w (obsZero hsz) :=
          mul_le_mul hf1_ge hf2_ge (by positivity) (le_of_lt (hf1_pos w false (obsZero hsz)))
  have hgood_nn : ∀ o, AgreeOn (X_T ∪ (Finset.univ \ P_T)) o (obsZero hsz) →
      (∀ w ∈ P_T, (o w).val % 2 = 0) → 0 ≤ ∏ w ∈ P_T, fT w o := by
    intro o _ hall
    apply Finset.prod_nonneg; intro w hwP
    dsimp only [fT, combTable]
    have hwNotA : w ∉ A_ent := Finset.disjoint_left.mp hdisj_PT_A hwP
    by_cases hwB : w ∈ B
    · simp only [hwB, ↓reduceIte]
      unfold walkFactor
      have hpa_nn : 0 ≤ paMask G hsz ∅ ∅ k₀ w o :=
        Finset.prod_nonneg (fun p _ => by split_ifs <;> norm_num)
      have hs_nn : 0 ≤ selfMask hsz W_B ∅ k₀ w o := by
        unfold selfMask
        by_cases hwWB : w ∈ W_B
        · simp only [Finset.notMem_empty, ↓reduceDIte, hwWB, ↓reduceIte]; split_ifs <;> norm_num
        · -- `w ∈ B \ W_B = X_B`, so `w ∉ P_out`, so `sz₁ w = 1`, so `sz w = 2`, so `lastOf w = 1` (odd!),
          -- hence `o w ≠ lastOf w` since `(o w).val % 2 = 0`!
          have hwNotPout : w ∉ P_out := fun h => (Finset.mem_sdiff.mp h).2 hwB
          have hsz1 : sz₁ w = 1 := by
            have hwNotW : w ∉ W_out := fun h => hwNotPout (Finset.mem_sdiff.mp h).1
            have hwNotX : w ∉ X_out := fun h => hwNotPout (hXsub h)
            simp [sz₁, hwNotW, hwNotX]
          have hsz2 : sz w = 2 := by simp [sz, hwWB, hsz1]
          have hneLast : o w ≠ lastOf hsz w := by
            intro e
            have hv := congrArg Fin.val e
            have hev := hall w hwP
            dsimp [lastOf] at hv; omega
          simp only [Finset.notMem_empty, ↓reduceDIte, hwWB, hneLast, ↓reduceIte]
          split_ifs <;> norm_num
      exact mul_nonneg hs_nn hpa_nn
    · simp only [hwB, hwNotA, ↓reduceIte]; exact le_of_lt (fBase.pos w o)
  have hbar : ∀ w ∈ P_T, ∀ o, (o w).val % 2 = 0 →
      (∃ p ∈ P_T, G.dir p w ∧ ¬ (o p).val % 2 = 0) → |fT w o| ≤ η := by
    intro w hwP o how ⟨p, hpP, hpw, hpne⟩
    dsimp only [fT, combTable]
    have hwNotA : w ∉ A_ent := Finset.disjoint_left.mp hdisj_PT_A hwP
    by_cases hwB : w ∈ B
    · simp only [hwB, ↓reduceIte]
      have hp_ne0 : o p ≠ zeroOf hsz p := fun e => hpne (by rw [e]; rfl)
      have hk_eq : k₀ = (fun z => ⟨0, by have := hsz z.val; omega⟩) :=
        funext (fun z => absurd z.2 (Finset.notMem_empty z.val))
      rw [hk_eq, walkFactor_zero_eq_zero_of_pa_ne G hsz W_B ∅ ∅ w p hpw (Finset.notMem_empty p) o hp_ne0,
        abs_zero]
      exact le_of_lt hη_pos
    · simp only [hwB, hwNotA, ↓reduceIte]
      have hwNotWB : w ∉ W_B := fun h => hwB (Finset.mem_sdiff.mp h).1
      dsimp only [fBase]; simp only [hwNotWB, ↓reduceIte]
      have hf2_eta : f2 w o = η := by
        dsimp only [f2]
        have hnot : ¬ ∀ r ∈ P_T, G.dir r w → (o r).val % 2 = 0 := fun h => hpne (h p hpP hpw)
        simp [hwP, hnot, how]
      rw [hf2_eta, abs_of_pos (mul_pos (hf1_pos w false o) hη_pos)]
      nlinarith [hf1_le1 w false o, hη_pos]
  have hpos := evalNet_pos_of_zero_barrier G hcanT (fun w (x : Fin (sz w)) => x.val % 2 = 0)
    (obsZero hsz) (fun _ => rfl) fT c₀ η (le_of_lt hη_pos) hbound hgood_nn
    (pow_le_prod P_T _ c_fac (le_of_lt hc_fac_pos) hobs₀_fac) hbar
  change c₀ - (Nobs : ℝ) * η ≤ valT at hpos
  rw [hvalT_zero] at hpos
  have hlt_c0 : (Nobs : ℝ) * η < c₀ := by
    have hden : (0 : ℝ) < 2 * (Nobs : ℝ) + 2 := by positivity
    calc (Nobs : ℝ) * η ≤ (Nobs : ℝ) * (c₀ / (2 * (Nobs : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hη_lt_c0 (Nat.cast_nonneg _)
      _ < c₀ := by rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith
  linarith

/-- **Refutation of `(O4)` (`refute_O4`):**
Universal Multi-Component Walsh-Parity + Private-Edge + 2-Channel Product refutation of `(O4)`
on ALL Markovian DAGs of ALL sizes! -/
theorem refute_O4 [IsEmpty U] {v : V} {X_E P_E X_T P_T X' P' : Finset V}
    (hvE : v ∈ P_E) (hvT : v ∈ P_T) (hcanT : G.ancIn P_T X_T = P_T)
    (hX'P' : X' ⊆ P') (hP'PE : P' ⊆ P_E) (hX'eq : X' = X_E ∩ P')
    (hBP' : r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v ⊆ P')
    (hcanB : G.ancIn (r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v)
      (r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v ∩ X_E) = r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v)
    (hWB_sub_WT : r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v \ X_E ⊆ P_T \ X_T)
    (hno_WE_to_B : ∀ b ∈ r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v, ∀ q ∈ P_E \ X_E,
      G.dir q b → q ∈ r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v)
    (hA_ne : ((P' \ r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v).filter
      (fun a => ∃ w ∈ r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v \ X_E, G.dir w a)).Nonempty)
    (hdisj_PT_A : Disjoint P_T ((P' \ r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v).filter
      (fun a => ∃ w ∈ r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v \ X_E, G.dir w a)))
    (hchild_out : ∀ u ∈ (P' \ r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v) \
      ((X' \ r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v) ∩
        paSet G (r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v)),
      ∃ c ∈ P' \ r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v, G.dir u c)
    (hconn_A : ∀ u ∈ P' \ r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v,
      ∃ a ∈ (P' \ r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v).filter
        (fun a => ∃ w ∈ r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v \ X_E, G.dir w a),
      Relation.ReflTransGen (r4Adj G (X' \ r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v)
        (P' \ r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v)) u a) :
    ¬ PGIdentifiable G (insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V)))
      X_T (Finset.univ \ P_T) := by
  intro hid
  set B := r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v
  set A_ent := (P' \ B).filter (fun a => ∃ w ∈ B \ X_E, G.dir w a)
  have hvB : v ∈ B := self_mem_r4Comp G (Finset.mem_inter.mpr ⟨hvE, hvT⟩)
  have hBPE : B ⊆ P_E := (r4Comp_subset G _ _ _).trans Finset.inter_subset_left
  have hBPT : B ⊆ P_T := (r4Comp_subset G _ _ _).trans Finset.inter_subset_right
  have hWB_disj_XT : ∀ w ∈ B \ X_E, w ∉ X_T := fun w hw => (Finset.mem_sdiff.mp (hWB_sub_WT hw)).2
  have hdisjBA : Disjoint B A_ent :=
    Finset.disjoint_right.mpr (fun a ha => (Finset.mem_sdiff.mp (Finset.filter_subset _ _ ha)).2)
  have hA_cov : ∀ a ∈ A_ent, ∃ w ∈ B \ X_E, G.dir w a := fun a ha => (Finset.mem_filter.mp ha).2
  exact refute_O4_general (v := v) hBPE hBPT hcanT hX'P' hP'PE hX'eq hBP' hcanB hWB_sub_WT
    hno_WE_to_B hA_ne hdisj_PT_A hchild_out hconn_A (fun sz hsz hsz_W fEnt hfEnt_local hfEnt_sum =>
      walk_multi_to_full rfl hBPE hBPT hcanB hWB_disj_XT hsz_W hdisjBA hA_cov hfEnt_local hfEnt_sum
        (init_walk_multi (G := G) (sz := sz) (hsz := hsz) (B := B) (A_ent := A_ent) fEnt hvE hvT hvB hid))

end RefuteO4

/-! ### Part 5: Normalization, Single-Input Completeness, and Headline Theorems -/

section MainTheorems

variable {G : SemiMarkovianGraph V U}

/-- Helper: `r4Comp` preserves canonicity (`G.ancIn R (X ∩ R) = R`). -/
private lemma ancIn_r4Comp_eq {X P : Finset V} {v : V} (hcan : G.ancIn P X = P) :
    G.ancIn (r4Comp G X P v) (X ∩ r4Comp G X P v) = r4Comp G X P v := by
  set R := r4Comp G X P v
  have hRP : R ⊆ P := r4Comp_subset G X P v
  apply Finset.Subset.antisymm (G.ancIn_subset _ _)
  intro w hwR
  have hwAnc : w ∈ G.ancIn P X := hcan.symm ▸ hRP hwR
  rcases G.mem_ancIn_iff.mp hwAnc with ⟨x, hx, _, hpath⟩
  have hxX : x ∈ X := (Finset.mem_inter.mp hx).1
  have hreach : ∀ a, Relation.ReflTransGen (G.dirIn P) a x → a ∈ R → a ∈ G.ancIn R (X ∩ R) := by
    intro a hp
    refine Relation.ReflTransGen.head_induction_on hp ?_ ?_
    · intro hxR
      exact G.subset_ancIn Finset.inter_subset_right (Finset.mem_inter.mpr ⟨hxX, hxR⟩)
    · intro p q hpq _ ih hpR
      by_cases hpX : p ∈ X
      · exact G.subset_ancIn Finset.inter_subset_right (Finset.mem_inter.mpr ⟨hpX, hpR⟩)
      · have hvp := ((mem_r4Comp_iff G).mp hpR).2
        have hvq : Relation.ReflTransGen (r4Adj G X P) v q :=
          Relation.ReflTransGen.tail hvp (Or.inl ⟨hpq.1, hpq.2.1, hpX, hpq.2.2⟩)
        have hqR : q ∈ R := (mem_r4Comp_iff G).mpr ⟨hpq.2.1, hvq⟩
        exact G.ancIn_closed hpR (ih hqR) hpq.2.2
  exact hreach w hpath hwR

/-- Helper: `r4Comp` is idempotent (`r4Comp G (X ∩ R) R v = R`). -/
private lemma r4Comp_idem {X P : Finset V} {v : V} :
    r4Comp G (X ∩ r4Comp G X P v) (r4Comp G X P v) v = r4Comp G X P v := by
  set R := r4Comp G X P v
  apply Finset.Subset.antisymm (r4Comp_subset G _ _ _)
  intro w hwR
  refine (mem_r4Comp_iff G).mpr ⟨hwR, ?_⟩
  have hvw := ((mem_r4Comp_iff G).mp hwR).2
  have hlift : ∀ a, Relation.ReflTransGen (r4Adj G X P) v a → a ∈ R →
      Relation.ReflTransGen (r4Adj G (X ∩ R) R) v a := by
    intro a hp; induction hp with
    | refl => intro _; exact Relation.ReflTransGen.refl
    | @tail c d hvc hcd ih =>
      intro hdR
      have hcR : c ∈ R := (mem_r4Comp_iff G).mpr ⟨by rcases hcd with h | h; exact h.1; exact h.2.1, hvc⟩
      have hstep : r4Adj G (X ∩ R) R c d := by
        rcases hcd with ⟨_, _, hcNot, hdir⟩ | ⟨_, _, hdNot, hdir⟩
        · exact Or.inl ⟨hcR, hdR, fun h => hcNot (Finset.mem_inter.mp h).1, hdir⟩
        · exact Or.inr ⟨hdR, hcR, fun h => hdNot (Finset.mem_inter.mp h).1, hdir⟩
      exact Relation.ReflTransGen.tail (ih hcR) hstep
  exact hlift w hvw hwR

/-- **Single-Input σ = 1 Completeness on ALL Markovian DAGs (`singleInput_sigmaOne_complete`):**
For EVERY Markovian DAG `G`, EVERY vertex `v`, EVERY single disjoint input `p`, and EVERY target
`(X_T, P_T)` with `X_T ⊆ P_T` and `v ∈ P_T`, non-derivability implies non-identifiability! -/
theorem singleInput_sigmaOne_complete [IsEmpty U] (G : SemiMarkovianGraph V U) (v : V) :
    SingleInputSigmaOneComplete G v := by
  intro p X_T P_T hdisj_p hXT hvPT hnotDer hid
  rcases p with ⟨X_E, Y_E⟩
  set P_E := Finset.univ \ Y_E
  have hXE : X_E ⊆ P_E := fun w hw =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, Finset.disjoint_left.mp hdisj_p hw⟩
  have hYE_eq : Y_E = Finset.univ \ P_E := (compl_compl'' Y_E).symm
  rw [hYE_eq] at hnotDer hid
  have hcpt_E : ∀ w, w ≠ v →
      TCDerivable G (insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V))) {w} {w} := by
    intro w hw
    have h0 := TCDerivable.input (G := G)
      (𝒟 := insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V)))
      (p := ({w}, Finset.univ \ {w}))
      (Finset.mem_insert_of_mem (mem_cptInputs (by simp [hw]))) (by simp)
    simpa [compl_compl''] using h0
  -- Step 1: Ensure `v ∈ G.ancIn P_T X_T` and `v ∈ G.ancIn P_E X_E`!
  by_cases hvAT : v ∈ G.ancIn P_T X_T
  · by_cases hvAE : v ∈ G.ancIn P_E X_E
    · -- Canonicalize `E` and `T`!
      set P_E1 := G.ancIn P_E X_E
      set P_T1 := G.ancIn P_T X_T
      have hXE1 : X_E ⊆ P_E1 := G.subset_ancIn hXE
      have hXT1 : X_T ⊆ P_T1 := G.subset_ancIn hXT
      have hcanE1 : G.ancIn P_E1 X_E = P_E1 := PGIDHorizon.ancIn_ancIn G P_E X_E
      have hcanT1 : G.ancIn P_T1 X_T = P_T1 := PGIDHorizon.ancIn_ancIn G P_T X_T
      -- `PGIdentifiable` transfers across `QXY_canon` for both `E` and `T`!
      have hid1 : PGIdentifiable G (insert (X_E, Finset.univ \ P_E1) (cptInputs ({v} : Finset V)))
          X_T (Finset.univ \ P_T1) := by
        intro D M₁ M₂ h₁ h₂ heq obs
        have hE0 : ∀ o, M₁.QXY X_E (Finset.univ \ P_E) o = M₂.QXY X_E (Finset.univ \ P_E) o := by
          intro o
          rw [TCCompleteness.QXY_canon M₁ hXE o, TCCompleteness.QXY_canon M₂ hXE o]
          exact heq (X_E, Finset.univ \ P_E1) (Finset.mem_insert_self _ _) o
        have hT0 := hid D M₁ M₂ h₁ h₂ (fun q hq o => by
          rcases Finset.mem_insert.mp hq with rfl | hq
          · exact hE0 o
          · exact heq q (Finset.mem_insert_of_mem hq) o) obs
        rwa [TCCompleteness.QXY_canon M₁ hXT obs, TCCompleteness.QXY_canon M₂ hXT obs] at hT0
      -- R4-reduce `E1` and `T1`!
      set P_E2 := r4Comp G X_E P_E1 v
      set X_E2 := X_E ∩ P_E2
      set P_T2 := r4Comp G X_T P_T1 v
      set X_T2 := X_T ∩ P_T2
      have hvE2 : v ∈ P_E2 := self_mem_r4Comp G hvAE
      have hvT2 : v ∈ P_T2 := self_mem_r4Comp G hvAT
      have hXE2 : X_E2 ⊆ P_E2 := Finset.inter_subset_right
      have hXT2 : X_T2 ⊆ P_T2 := Finset.inter_subset_right
      have hcanE2 : G.ancIn P_E2 X_E2 = P_E2 := ancIn_r4Comp_eq hcanE1
      have hcanT2 : G.ancIn P_T2 X_T2 = P_T2 := ancIn_r4Comp_eq hcanT1
      have hr4E2 : r4Comp G X_E2 P_E2 v = P_E2 := r4Comp_idem
      have hid2 : PGIdentifiable G (insert (X_E2, Finset.univ \ P_E2) (cptInputs ({v} : Finset V)))
          X_T2 (Finset.univ \ P_T2) :=
        (PGIdentifiable_single_iff_r4Comp_target hvAT).mp
          ((PGIdentifiable_single_iff_r4Comp_input hvAE).mp hid1)
      -- Prove `¬ SingleDerives G v X_E2 P_E2 X_T2 P_T2`!
      have hnotSingle : ¬ SingleDerives G v X_E2 P_E2 X_T2 P_T2 := by
        intro hsd
        apply hnotDer
        have hder_T2_from_E2 := hsd.to_TCDerivable
        -- Derive `(X_E2, P_E2)` from `(X_E, P_E)` + `cptInputs {v}`!
        have hder_E1 : TCDerivable G (insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V))) X_E P_E1 := by
          have h0 : TCDerivable G (insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V))) X_E P_E := by
            have h1 := TCDerivable.input (G := G)
              (𝒟 := insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V)))
              (p := (X_E, Finset.univ \ P_E)) (Finset.mem_insert_self _ _)
              (Finset.disjoint_right.mpr (fun w hw hwX => (Finset.mem_sdiff.mp hw).2 (hXE hwX)))
            simpa [compl_compl''] using h1
          exact TCDerivable.canon_down hXE h0
        have hder_E2 : TCDerivable G (insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V))) X_E2 P_E2 :=
          r4Comp_derivable G hcpt_E hvAE hder_E1
        have hder_T2 : TCDerivable G (insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V))) X_T2 P_T2 := by
          refine TCDerivable.cut (fun q hq _ => ?_) hder_T2_from_E2
          rcases Finset.mem_insert.mp hq with rfl | hq
          · simpa [compl_compl''] using hder_E2
          · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
            have hwv : w ≠ v := by simpa using (Finset.mem_sdiff.mp hw).2
            simpa [compl_compl''] using hcpt_E w hwv
        -- Lift `(X_T2, P_T2)` back to `(X_T, P_T1)` via `tcDerivable_of_block_with_v`, then to `(X_T, P_T)` via `canon_up`!
        have hopen_T2 : openIdx G X_T P_T1 P_T2 = X_T2 := by
          obtain ⟨h12, _⟩ := r4Comp_cross_open G (X := X_T) (P := P_T1) (v := v)
          ext w
          simp only [openIdx, paSet, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_sdiff, X_T2]
          constructor
          · rintro ⟨hwB, hwX | ⟨y, ⟨hyP, hyB⟩, hdir⟩⟩
            · exact ⟨hwX, hwB⟩
            · exact ⟨h12 y (Finset.mem_sdiff.mpr ⟨hyP, hyB⟩) w hwB hdir, hwB⟩
          · rintro ⟨hwX, hwB⟩; exact ⟨hwB, Or.inl hwX⟩
        have hder_T1 : TCDerivable G (insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V))) X_T P_T1 :=
          tcDerivable_of_block_with_v hcpt_E (r4Comp_subset G _ _ _) hvT2 (hopen_T2.symm ▸ hder_T2)
        exact TCDerivable.canon_up hXT hder_T1
      -- Invoke `boundary_obstruction_dichotomy_orig` and refute each of (O1)–(O4)!
      rcases boundary_obstruction_dichotomy_orig G hXE2 hXT2 hvE2 hvT2 hcanE2 hcanT2 hr4E2 hnotSingle with
        hO1 | hO2 | hO3 | hO4
      · exact refute_O1_or_O2 hvE2 hvT2 hcanT2 (Or.inl hO1) hid2
      · exact refute_O1_or_O2 hvE2 hvT2 hcanT2 (Or.inr hO2) hid2
      · -- Also handle if (O1) or (O2) happened to hold; otherwise `refute_O3`!
        set B2 := r4Comp G (X_E2 ∩ P_T2) (P_E2 ∩ P_T2) v
        by_cases h1 : ∃ w ∈ B2 \ X_E2, w ∈ X_T2
        · exact refute_O1_or_O2 hvE2 hvT2 hcanT2 (Or.inl h1) hid2
        · by_cases h2 : ∃ w ∈ B2 \ X_E2, ∃ u ∈ P_T2 \ P_E2, G.dir w u
          · exact refute_O1_or_O2 hvE2 hvT2 hcanT2 (Or.inr h2) hid2
          · push Not at h1 h2
            obtain ⟨q, hq, b, hbB, hqb⟩ := hO3
            obtain ⟨hqWE, hqPT⟩ := Finset.mem_sdiff.mp hq
            obtain ⟨hqPE, hqXE⟩ := Finset.mem_sdiff.mp hqWE
            exact refute_O3 hXT2 hvE2 hvT2 hcanT2 h1 h2 hqPE hqXE hqPT hbB hqb hid2
      · obtain ⟨X', P', hX'P', hP'PE, hX'eq, hBP', _, _, hcanB, _, hWB_sub_WT, _, hno_WE_to_B,
          _, hA_ne, hdisj_PT_A, hchild_out, hconn_A⟩ := hO4
        exact refute_O4 hvE2 hvT2 hcanT2 hX'P' hP'PE hX'eq hBP' hcanB hWB_sub_WT hno_WE_to_B
          hA_ne hdisj_PT_A hchild_out hconn_A hid2
    · -- `v ∉ G.ancIn P_E X_E`: input `E` is derivable from `cptInputs {v}` alone!
      have hcpt0 : ∀ w, w ≠ v → TCDerivable G (cptInputs ({v} : Finset V)) {w} {w} := by
        intro w hw
        have h0 := TCDerivable.input (G := G) (𝒟 := cptInputs ({v} : Finset V))
          (p := ({w}, Finset.univ \ {w})) (mem_cptInputs (by simp [hw])) (by simp)
        simpa [compl_compl''] using h0
      have hE_der0 : TCDerivable G (cptInputs ({v} : Finset V)) X_E P_E :=
        TCIdentity.tcDerivable_of_not_reads v hcpt0 hXE hvAE
      have hid0 : PGIdentifiable G (cptInputs ({v} : Finset V)) X_T (Finset.univ \ P_T) := by
        intro D M₁ M₂ h₁ h₂ heq obs
        refine hid D M₁ M₂ h₁ h₂ (fun q hq o => ?_) obs
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact TCDerivable.sound hE_der0 D M₁ M₂ h₁ h₂ heq o
        · exact heq q hq o
      exact zero_input_sigma_one_not_PGIdentifiable v hXT
        (fun hd => hnotDer (TCDerivable.mono (Finset.subset_insert _ _) hd)) hid0
  · -- `v ∉ G.ancIn P_T X_T`: target is derivable from `cptInputs {v}` alone!
    exact hnotDer (TCIdentity.tcDerivable_of_not_reads v hcpt_E hXT hvAT)

/-- **HEADLINE THEOREM 1 — Full `σ = 1` Completeness on ALL Markovian DAGs:**
For EVERY finite Markovian DAG `G` (of arbitrary size and topology) and EVERY vertex `v`,
the transfer calculus `TC = R1 + R2 + R4 + R3 + HG` is complete at `σ = 1`! -/
theorem sigma_one_complete_all_DAGs [IsEmpty U] (G : SemiMarkovianGraph V U) (v : V) :
    TCIdentity.SigmaOneComplete G v :=
  sigma_one_complete_of_single_input v (singleInput_sigmaOne_complete G v)

/-- **HEADLINE THEOREM 2 — Identity Completeness on ALL Markovian DAGs:**
For EVERY finite Markovian DAG `G` (of arbitrary size and topology) and EVERY vertex `v`,
the single-table span condition implies TC-derivability (`TCIdentity.IdentityComplete G v`)! -/
theorem identityComplete_all_DAGs [IsEmpty U] (G : SemiMarkovianGraph V U) (v : V) :
    TCIdentity.IdentityComplete G v :=
  (TCIdentity.identityComplete_iff_sigma_one_complete v).mpr (sigma_one_complete_all_DAGs G v)

end MainTheorems

end TCSigmaOneCompleteAllDAGs
end Causality
