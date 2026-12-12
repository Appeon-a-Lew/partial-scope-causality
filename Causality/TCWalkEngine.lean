import Causality.TCTreeClamping

/-!
# Universal Clamping Walk Engine (`TCWalkEngine`)

Provides the complete inductive tree-clamping walk on a connected `R4`-component `B` for
single-input `σ = 1` completeness:

1. **`noisyAndStochTable`**: constructs a strictly positive `StochTable` on `finDom sz hsz`
   implementing an `η`-noisy-AND barrier on `P_T` (ignoring any `qIgnore` disjoint from `P_T`),
   ready for `evalNet_pos_of_zero_barrier`.
2. **`walkFactor`, `combTable`, `WalkInv`**: the exact clamping state `(Done, Front, Touched)`
   and homogeneous `evalNet` row-span invariant.
3. **`init_walk`**: initializes `WalkInv` at `Done = ∅, Touched = {v}` from `PGIdentifiable`.
4. **`step_walk`**: advances `WalkInv` by popping any `u ∈ Front \ X_T` (both `L = ∅` and
   `L.Nonempty` via `polynomize_at_node` + `evalNet_blend_alternating`), and
   `step_walk_extra` (for (O4) at `w*`: simultaneously applies `μ(0) * s^{(0)} + μ(1) * s^{(1)}`
   on an external child `a₀ ∉ P_T`).
5. **`walk_covers_B`**: proves that when `Front = ∅` under `WalkInv`, we have `Done = W_B` and
   `Touched = B`!
-/

open scoped BigOperators Classical

namespace Causality
namespace TCWalkEngine

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness
open TCSupport TCSigmaOneDisjunction TCSingleInputSigmaOne TCBoundaryTheorem
open GenericID GenericID.Criterion GenericID.Realisability
open TCPolyEvalSpan TCTreeClamping

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-! ### Part 1: Noisy-AND Positive Stochastic Table -/

section NoisyAnd

variable (G : SemiMarkovianGraph V U) {sz : V → ℕ} {hsz : ∀ w, 2 ≤ sz w}

/-- Strictly positive `η`-noisy-AND stochastic table on `finDom sz hsz`:
- For `w ∈ P_T`: if all `p ∈ pa(w) ∩ P_T` have `o p = 0`, puts `1 - (sz w - 1) * η` on `o w = 0`
  and `η` on every `o w ≠ 0`; otherwise puts `η` on `o w = 0` and `(1 - η) / (sz w - 1)` on `o w ≠ 0`.
- For `w ∉ P_T`: uniform `1 / sz w` (ignores ALL parents!).
Requires `0 < η` and `∀ w, (sz w : ℝ) * η < 1 / 2`. -/
noncomputable def noisyAndStochTable (P_T : Finset V) (η : ℝ)
    (hη0 : 0 < η) (hη1 : ∀ w, ((sz w : ℕ) : ℝ) * η < 1 / 2) :
    StochTable G (finDom sz hsz) where
  val w o :=
    if w ∈ P_T then
      if ∀ p ∈ P_T, G.dir p w → o p = ⟨0, by have := hsz p; omega⟩ then
        if o w = ⟨0, by have := hsz w; omega⟩ then 1 - ((sz w - 1 : ℕ) : ℝ) * η else η
      else
        if o w = ⟨0, by have := hsz w; omega⟩ then η else (1 - η) / ((sz w - 1 : ℕ) : ℝ)
    else 1 / ((sz w : ℕ) : ℝ)
  pos w o := by
    have hw2 : 2 ≤ sz w := hsz w
    have h1 : ((sz w - 1 : ℕ) : ℝ) * η < 1 / 2 := by
      have hle : ((sz w - 1 : ℕ) : ℝ) ≤ ((sz w : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ 1
      nlinarith [hη1 w]
    have hη_lt1 : η < 1 := by
      have hge1 : (1 : ℝ) ≤ ((sz w : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ sz w)
      nlinarith [hη1 w]
    have hden : (0 : ℝ) < ((sz w - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < sz w - 1)
    have hden2 : (0 : ℝ) < ((sz w : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < sz w)
    split_ifs
    · linarith
    · exact hη0
    · exact hη0
    · exact div_pos (by linarith) hden
    · exact div_pos one_pos hden2
  local_eq w o₁ o₂ hw hdir := by
    by_cases hwP : w ∈ P_T
    · simp only [hwP, ↓reduceIte]
      have hiff : (∀ p ∈ P_T, G.dir p w → o₁ p = ⟨0, by have := hsz p; omega⟩) ↔
          (∀ p ∈ P_T, G.dir p w → o₂ p = ⟨0, by have := hsz p; omega⟩) := by
        constructor <;> intro h p hp hpw
        · rw [← hdir p hpw]; exact h p hp hpw
        · rw [hdir p hpw]; exact h p hp hpw
      simp only [hiff, hw]
    · simp only [hwP, ↓reduceIte]
  sum_one w o := by
    have hw2 : 2 ≤ sz w := hsz w
    let z0 : Fin (sz w) := ⟨0, by omega⟩
    have hcard_er : (Finset.univ.erase z0).card = sz w - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin]
    have hden : ((sz w - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : sz w - 1 ≠ 0)
    have hden2 : ((sz w : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : sz w ≠ 0)
    by_cases hwP : w ∈ P_T
    · simp only [hwP, ↓reduceIte]
      have hpa : ∀ x : Fin (sz w),
          (∀ p ∈ P_T, G.dir p w → Function.update o w x p = ⟨0, by have := hsz p; omega⟩) ↔
          (∀ p ∈ P_T, G.dir p w → o p = ⟨0, by have := hsz p; omega⟩) := by
        intro x; constructor <;> intro h p hp hpw
        · have hne : p ≠ w := fun e => G.acyclic w (Relation.TransGen.single (e ▸ hpw))
          have h1 := h p hp hpw
          rwa [Function.update_of_ne hne] at h1
        · have hne : p ≠ w := fun e => G.acyclic w (Relation.TransGen.single (e ▸ hpw))
          rw [Function.update_of_ne hne]
          exact h p hp hpw
      by_cases hall : ∀ p ∈ P_T, G.dir p w → o p = ⟨0, by have := hsz p; omega⟩
      · have hterm : ∀ x : Fin (sz w),
            (if ∀ p ∈ P_T, G.dir p w → Function.update o w x p = ⟨0, by have := hsz p; omega⟩ then
              if Function.update o w x w = ⟨0, by have := hsz w; omega⟩ then 1 - ((sz w - 1 : ℕ) : ℝ) * η else η
            else
              if Function.update o w x w = ⟨0, by have := hsz w; omega⟩ then η else (1 - η) / ((sz w - 1 : ℕ) : ℝ)) =
            if x = z0 then 1 - ((sz w - 1 : ℕ) : ℝ) * η else η := by
          intro x
          rw [if_pos ((hpa x).mpr hall), Function.update_self]
        change ∑ x : Fin (sz w), _ = 1
        rw [Finset.sum_congr rfl (fun x _ => hterm x),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ z0), if_pos rfl]
        have hrest : ∑ x ∈ Finset.univ.erase z0,
            (if x = z0 then 1 - ((sz w - 1 : ℕ) : ℝ) * η else η) =
            ((sz w - 1 : ℕ) : ℝ) * η := by
          rw [Finset.sum_congr rfl (fun x hx => if_neg (Finset.ne_of_mem_erase hx)),
            Finset.sum_const, hcard_er, nsmul_eq_mul]
        rw [hrest]; ring
      · have hterm : ∀ x : Fin (sz w),
            (if ∀ p ∈ P_T, G.dir p w → Function.update o w x p = ⟨0, by have := hsz p; omega⟩ then
              if Function.update o w x w = ⟨0, by have := hsz w; omega⟩ then 1 - ((sz w - 1 : ℕ) : ℝ) * η else η
            else
              if Function.update o w x w = ⟨0, by have := hsz w; omega⟩ then η else (1 - η) / ((sz w - 1 : ℕ) : ℝ)) =
            if x = z0 then η else (1 - η) / ((sz w - 1 : ℕ) : ℝ) := by
          intro x
          rw [if_neg (fun h => hall ((hpa x).mp h)), Function.update_self]
        change ∑ x : Fin (sz w), _ = 1
        rw [Finset.sum_congr rfl (fun x _ => hterm x),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ z0), if_pos rfl]
        have hrest : ∑ x ∈ Finset.univ.erase z0,
            (if x = z0 then η else (1 - η) / ((sz w - 1 : ℕ) : ℝ)) = 1 - η := by
          rw [Finset.sum_congr rfl (fun x hx => if_neg (Finset.ne_of_mem_erase hx)),
            Finset.sum_const, hcard_er, nsmul_eq_mul, mul_div_cancel₀ _ hden]
        rw [hrest]; ring
    · simp only [hwP, ↓reduceIte]
      change ∑ _x : Fin (sz w), 1 / ((sz w : ℕ) : ℝ) = 1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
      exact mul_inv_cancel₀ hden2

lemma noisyAndStochTable_le_one (P_T : Finset V) (η : ℝ)
    (hη0 : 0 < η) (hη1 : ∀ w, ((sz w : ℕ) : ℝ) * η < 1 / 2) (w : V) (o : ObsAssign (finDom sz hsz)) :
    |(noisyAndStochTable G P_T η hη0 hη1).val w o| ≤ 1 := by
  have hpos := (noisyAndStochTable G P_T η hη0 hη1).pos w o
  rw [abs_of_pos hpos]
  have hsum := (noisyAndStochTable G P_T η hη0 hη1).sum_one w o
  have hle : (noisyAndStochTable G P_T η hη0 hη1).val w (Function.update o w (o w)) ≤
      ∑ x : Fin (sz w), (noisyAndStochTable G P_T η hη0 hη1).val w (Function.update o w x) :=
    Finset.single_le_sum (fun x _ => le_of_lt ((noisyAndStochTable G P_T η hη0 hη1).pos w _))
      (Finset.mem_univ (o w))
  rw [Function.update_eq_self] at hle
  linarith

end NoisyAnd

/-! ### Part 2: Universal Clamping State & Factor Formulas -/

section WalkCore

variable {G : SemiMarkovianGraph V U} {sz : V → ℕ} {hsz : ∀ w, 2 ≤ sz w}

/-- Base zero state `0 : Fin (sz w)`. -/
def zeroOf (hsz : ∀ w, 2 ≤ sz w) (w : V) : Fin (sz w) :=
  ⟨0, by have := hsz w; omega⟩

/-- One state `1 : Fin (sz w)`. -/
def oneOf (hsz : ∀ w, 2 ≤ sz w) (w : V) : Fin (sz w) :=
  ⟨1, by have := hsz w; omega⟩

/-- Slack/last state `sz w - 1 : Fin (sz w)`. -/
def lastOf (hsz : ∀ w, 2 ≤ sz w) (w : V) : Fin (sz w) :=
  ⟨sz w - 1, by have := hsz w; omega⟩

/-- Embed a probe index `j : Fin (sz w - 1)` into `Fin (sz w)` (always `< sz w - 1`, hence `≠ lastOf`). -/
def probeOf (w : V) (j : Fin (sz w - 1)) : Fin (sz w) :=
  ⟨j.val, by omega⟩

lemma probeOf_ne_lastOf (hsz : ∀ w, 2 ≤ sz w) (w : V) (j : Fin (sz w - 1)) :
    probeOf w j ≠ lastOf hsz w := by
  intro h; have := congrArg Fin.val h; dsimp [probeOf, lastOf] at this; omega

lemma zeroOf_ne_oneOf (hsz : ∀ w, 2 ≤ sz w) (w : V) : zeroOf hsz w ≠ oneOf hsz w := by
  intro h; have := congrArg Fin.val h; dsimp [zeroOf, oneOf] at this; omega

lemma zeroOf_ne_lastOf (hsz : ∀ w, 2 ≤ sz w) (w : V) : zeroOf hsz w ≠ lastOf hsz w := by
  intro h; have := congrArg Fin.val h; dsimp [zeroOf, lastOf] at this
  have := hsz w; omega

/-- All-zero observation assignment on `finDom sz hsz`. -/
def obsZero (hsz : ∀ w, 2 ≤ sz w) : ObsAssign (finDom sz hsz) :=
  fun w => zeroOf hsz w

/-- Parent mask at vertex `w` under frontier `Front`, ignored parents `qIgnore`, and frontier
probe assignment `k : ∀ z : Front, Fin (sz z - 1)`. -/
noncomputable def paMask (G : SemiMarkovianGraph V U) (hsz : ∀ w, 2 ≤ sz w)
    (Front qIgnore : Finset V) (k : ∀ z : Front, Fin (sz z.val - 1))
    (w : V) (o : ObsAssign (finDom sz hsz)) : ℝ :=
  ∏ p ∈ Finset.univ.filter (fun p => G.dir p w),
    if p ∈ qIgnore then (1 : ℝ)
    else if hp : p ∈ Front then (if o p = probeOf p (k ⟨p, hp⟩) then 1 else 0)
    else (if o p = zeroOf hsz p then 1 else 0)

/-- Self mask at a touched vertex `w`:
- `w ∈ Front`: `1[o w = probeOf w (k w)] - 1[o w = lastOf w]`
- `w ∈ Done`: `1[o w = 0]`
- `w ∉ Done ∪ Front` (`w ∈ X_B`): `1[o w = 0] - 1[o w = 1]`. -/
noncomputable def selfMask (hsz : ∀ w, 2 ≤ sz w) (Done Front : Finset V)
    (k : ∀ z : Front, Fin (sz z.val - 1)) (w : V) (o : ObsAssign (finDom sz hsz)) : ℝ :=
  if hwF : w ∈ Front then
    if o w = probeOf w (k ⟨w, hwF⟩) then 1 else if o w = lastOf hsz w then -1 else 0
  else if w ∈ Done then
    if o w = zeroOf hsz w then 1 else 0
  else
    if o w = zeroOf hsz w then 1 else if o w = lastOf hsz w then -1 else 0

/-- Complete algebraic factor on `w ∈ Touched`. -/
noncomputable def walkFactor (G : SemiMarkovianGraph V U) (hsz : ∀ w, 2 ≤ sz w)
    (Done Front qIgnore : Finset V) (k : ∀ z : Front, Fin (sz z.val - 1))
    (w : V) (o : ObsAssign (finDom sz hsz)) : ℝ :=
  selfMask hsz Done Front k w o * paMask G hsz Front qIgnore k w o

/-- Combined factor table: `walkFactor` on `Touched`, `fExtra` on `SExtra`, `fBase` elsewhere. -/
noncomputable def combTable (G : SemiMarkovianGraph V U) (hsz : ∀ w, 2 ≤ sz w)
    (Done Front Touched qIgnore SExtra : Finset V)
    (fExtra : V → ObsAssign (finDom sz hsz) → ℝ)
    (fBase : V → ObsAssign (finDom sz hsz) → ℝ)
    (k : ∀ z : Front, Fin (sz z.val - 1)) :
    V → ObsAssign (finDom sz hsz) → ℝ :=
  fun w o =>
    if w ∈ Touched then walkFactor G hsz Done Front qIgnore k w o
    else if w ∈ SExtra then fExtra w o
    else fBase w o

lemma paMask_zero_obsZero (G : SemiMarkovianGraph V U) (hsz : ∀ w, 2 ≤ sz w)
    (Front qIgnore : Finset V) (w : V) :
    paMask G hsz Front qIgnore (fun z => ⟨0, by have := hsz z.val; omega⟩) w (obsZero hsz) = 1 := by
  unfold paMask
  apply Finset.prod_eq_one; intro p _
  split_ifs with h1 h2 h3 h4
  · rfl
  · rfl
  · exfalso; exact h3 rfl
  · rfl
  · exfalso; exact h4 rfl

lemma selfMask_zero_obsZero (hsz : ∀ w, 2 ≤ sz w) (Done Front : Finset V) (w : V) :
    selfMask hsz Done Front (fun z => ⟨0, by have := hsz z.val; omega⟩) w (obsZero hsz) = 1 := by
  unfold selfMask obsZero
  by_cases hwF : w ∈ Front
  · simp [hwF, probeOf, zeroOf]
  · simp only [hwF, ↓reduceDIte]
    split_ifs <;> simp [zeroOf]

lemma walkFactor_zero_obsZero (G : SemiMarkovianGraph V U) (hsz : ∀ w, 2 ≤ sz w)
    (Done Front qIgnore : Finset V) (w : V) :
    walkFactor G hsz Done Front qIgnore (fun z => ⟨0, by have := hsz z.val; omega⟩) w (obsZero hsz) = 1 := by
  unfold walkFactor; rw [selfMask_zero_obsZero, paMask_zero_obsZero, mul_one]

lemma abs_paMask_le_one (G : SemiMarkovianGraph V U) (hsz : ∀ w, 2 ≤ sz w)
    (Front qIgnore : Finset V) (k : ∀ z : Front, Fin (sz z.val - 1))
    (w : V) (o : ObsAssign (finDom sz hsz)) :
    |paMask G hsz Front qIgnore k w o| ≤ 1 := by
  unfold paMask
  rw [Finset.abs_prod]
  have hle : ∀ s : Finset V, (∀ p ∈ s, |if p ∈ qIgnore then (1 : ℝ)
      else if hp : p ∈ Front then (if o p = probeOf p (k ⟨p, hp⟩) then 1 else 0)
      else (if o p = zeroOf hsz p then 1 else 0)| ≤ 1) →
      ∏ p ∈ s, |if p ∈ qIgnore then (1 : ℝ)
      else if hp : p ∈ Front then (if o p = probeOf p (k ⟨p, hp⟩) then 1 else 0)
      else (if o p = zeroOf hsz p then 1 else 0)| ≤ 1 := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hs; rw [Finset.prod_insert ha]
      have h1 := hs a (Finset.mem_insert_self a s)
      have h2 := ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
      have hnn : (0 : ℝ) ≤ ∏ p ∈ s, |if p ∈ qIgnore then (1 : ℝ)
          else if hp : p ∈ Front then (if o p = probeOf p (k ⟨p, hp⟩) then 1 else 0)
          else (if o p = zeroOf hsz p then 1 else 0)| :=
        Finset.prod_nonneg (fun _ _ => abs_nonneg _)
      nlinarith [abs_nonneg (if a ∈ qIgnore then (1 : ℝ)
        else if hp : a ∈ Front then (if o a = probeOf a (k ⟨a, hp⟩) then 1 else 0)
        else (if o a = zeroOf hsz a then 1 else 0))]
  apply hle; intro p _
  split_ifs <;> norm_num

lemma abs_selfMask_le_one (hsz : ∀ w, 2 ≤ sz w) (Done Front : Finset V)
    (k : ∀ z : Front, Fin (sz z.val - 1)) (w : V) (o : ObsAssign (finDom sz hsz)) :
    |selfMask hsz Done Front k w o| ≤ 1 := by
  unfold selfMask; split_ifs <;> norm_num

lemma abs_walkFactor_le_one (G : SemiMarkovianGraph V U) (hsz : ∀ w, 2 ≤ sz w)
    (Done Front qIgnore : Finset V) (k : ∀ z : Front, Fin (sz z.val - 1))
    (w : V) (o : ObsAssign (finDom sz hsz)) :
    |walkFactor G hsz Done Front qIgnore k w o| ≤ 1 := by
  unfold walkFactor; rw [abs_mul]
  have h1 := abs_selfMask_le_one hsz Done Front k w o
  have h2 := abs_paMask_le_one G hsz Front qIgnore k w o
  nlinarith [abs_nonneg (selfMask hsz Done Front k w o),
    abs_nonneg (paMask G hsz Front qIgnore k w o)]

/-- Zero-barrier property of `walkFactor` at `k ≡ 0`: if ANY parent `p ∉ qIgnore` has `o p ≠ 0`,
then `walkFactor ... w o = 0`! -/
lemma walkFactor_zero_eq_zero_of_pa_ne (G : SemiMarkovianGraph V U) (hsz : ∀ w, 2 ≤ sz w)
    (Done Front qIgnore : Finset V) (w p : V) (hpw : G.dir p w) (hpq : p ∉ qIgnore)
    (o : ObsAssign (finDom sz hsz)) (hop : o p ≠ zeroOf hsz p) :
    walkFactor G hsz Done Front qIgnore (fun z => ⟨0, by have := hsz z.val; omega⟩) w o = 0 := by
  unfold walkFactor paMask
  have hmem : p ∈ Finset.univ.filter (fun p => G.dir p w) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpw⟩
  have h0 : (if p ∈ qIgnore then (1 : ℝ)
      else if hp : p ∈ Front then (if o p = probeOf p ⟨0, by have := hsz p; omega⟩ then 1 else 0)
      else (if o p = zeroOf hsz p then 1 else 0)) = 0 := by
    simp only [hpq, ↓reduceIte]
    by_cases hp : p ∈ Front
    · simp only [hp, ↓reduceDIte]
      exact if_neg hop
    · simp only [hp, ↓reduceDIte]
      exact if_neg hop
  rw [Finset.prod_eq_zero hmem h0, mul_zero]

/-- If `o w = 0` and every `p ∈ pa(w) \ qIgnore` has `o p = 0`, then `walkFactor ... (k ≡ 0) w o = 1`. -/
lemma walkFactor_zero_eq_one_of_all_zero (G : SemiMarkovianGraph V U) (hsz : ∀ w, 2 ≤ sz w)
    (Done Front qIgnore : Finset V) (w : V) (o : ObsAssign (finDom sz hsz))
    (how : o w = zeroOf hsz w)
    (hpa : ∀ p, G.dir p w → p ∉ qIgnore → o p = zeroOf hsz p) :
    walkFactor G hsz Done Front qIgnore (fun z => ⟨0, by have := hsz z.val; omega⟩) w o = 1 := by
  unfold walkFactor
  have hs : selfMask hsz Done Front (fun z => ⟨0, by have := hsz z.val; omega⟩) w o = 1 := by
    unfold selfMask
    by_cases hwF : w ∈ Front
    · simp only [hwF, ↓reduceDIte, probeOf, how, zeroOf, ↓reduceIte]
    · simp only [hwF, ↓reduceDIte, how, ↓reduceIte]
      split_ifs <;> rfl
  have hp : paMask G hsz Front qIgnore (fun z => ⟨0, by have := hsz z.val; omega⟩) w o = 1 := by
    unfold paMask
    apply Finset.prod_eq_one; intro p hp_mem
    have hpw : G.dir p w := (Finset.mem_filter.mp hp_mem).2
    by_cases hpq : p ∈ qIgnore
    · simp [hpq]
    · simp only [hpq, ↓reduceIte]
      have hop := hpa p hpw hpq
      by_cases hpF : p ∈ Front
      · simp only [hpF, ↓reduceDIte, probeOf, hop, zeroOf, ↓reduceIte]
      · simp only [hpF, ↓reduceDIte, hop, ↓reduceIte]
  rw [hs, hp, mul_one]

/-! ### Part 3: Initialization (`init_walk`) & Step Theorem (`step_walk`) -/

/-- Exact invariant of the universal clamping walk on `B`. -/
structure WalkInv (G : SemiMarkovianGraph V U) {sz : V → ℕ} (hsz : ∀ w, 2 ≤ sz w)
    (v : V) (X_E P_E X_T P_T B qIgnore SExtra : Finset V)
    (fExtra : V → ObsAssign (finDom sz hsz) → ℝ)
    (Done Front Touched : Finset V) : Prop where
  done_sub : Done ⊆ B \ X_E
  front_sub : Front ⊆ B \ X_E
  disj_DF : Disjoint Done Front
  touched_sub : Touched ⊆ B
  v_mem_T : v ∈ Touched
  done_sub_T : Done ⊆ Touched
  v_cov : v ∈ B \ X_E → v ∈ Done ∪ Front
  touched_cov : ∀ w ∈ Touched, w ∈ B \ X_E → w ∈ Done ∪ Front
  cov_pa : ∀ c ∈ Touched, ∀ p ∈ B \ X_E, G.dir p c → p ∈ Done ∪ Front
  cov_ch : ∀ u ∈ Done, ∀ c ∈ B, G.dir u c → c ∈ Touched ∧ (c ∈ B \ X_E → c ∈ Done ∪ Front)
  front_link : ∀ z ∈ Front, z ∈ Touched ∨ ∃ c ∈ Touched, G.dir z c
  span : ∀ fBase : StochTable G (finDom sz hsz),
    ∃ α : RowAssign (finDom sz hsz) (X_E ∪ (Finset.univ \ P_E)) → ℝ,
      ∀ k : ∀ z : Front, Fin (sz z.val - 1),
        evalNet P_T (X_T ∪ (Finset.univ \ P_T))
          (combTable G hsz Done Front Touched qIgnore SExtra fExtra fBase.val k) (obsZero hsz) =
        ∑ r : RowAssign (finDom sz hsz) (X_E ∪ (Finset.univ \ P_E)),
          α r * evalNet P_E (X_E ∪ (Finset.univ \ P_E))
            (combTable G hsz Done Front Touched qIgnore SExtra fExtra fBase.val k)
            (extRow (obsZero hsz) r)

/-- When `Front = ∅` in `WalkInv`, we have `Done = B \ X_E` and `Touched = B`! -/
theorem WalkInv.covers_all {G : SemiMarkovianGraph V U} {sz : V → ℕ} {hsz : ∀ w, 2 ≤ sz w}
    {v : V} {X_E P_E X_T P_T B qIgnore SExtra : Finset V}
    {fExtra : V → ObsAssign (finDom sz hsz) → ℝ} {Done Touched : Finset V}
    (hvB : v ∈ B) (hconn : ∀ b ∈ B, Relation.ReflTransGen (r4Adj G (B ∩ X_E) B) v b)
    (hInv : WalkInv G hsz v X_E P_E X_T P_T B qIgnore SExtra fExtra Done ∅ Touched) :
    Done = B \ X_E ∧ Touched = B := by
  have hreach : ∀ b, Relation.ReflTransGen (r4Adj G (B ∩ X_E) B) v b →
      b ∈ Touched ∧ (b ∈ B \ X_E → b ∈ Done) := by
    intro b hp
    induction hp with
    | refl =>
      refine ⟨hInv.v_mem_T, fun hvW => ?_⟩
      simpa using hInv.v_cov hvW
    | @tail a c _ hac ih =>
      rcases hac with ⟨haB, hcB, haNot, hacDir⟩ | ⟨hcB, haB, hcNot, hcaDir⟩
      · have haW : a ∈ B \ X_E := Finset.mem_sdiff.mpr ⟨haB, fun h => haNot (Finset.mem_inter.mpr ⟨haB, h⟩)⟩
        have haD : a ∈ Done := ih.2 haW
        obtain ⟨hcT, hcW⟩ := hInv.cov_ch a haD c hcB hacDir
        exact ⟨hcT, fun h => by simpa using hcW h⟩
      · have hcW : c ∈ B \ X_E := Finset.mem_sdiff.mpr ⟨hcB, fun h => hcNot (Finset.mem_inter.mpr ⟨hcB, h⟩)⟩
        have hcD : c ∈ Done := by simpa using hInv.cov_pa a ih.1 c hcW hcaDir
        exact ⟨hInv.done_sub_T hcD, fun _ => hcD⟩
  constructor
  · apply Finset.Subset.antisymm hInv.done_sub
    intro w hw
    exact (hreach w (hconn w (Finset.mem_sdiff.mp hw).1)).2 hw
  · apply Finset.Subset.antisymm hInv.touched_sub
    intro b hb
    exact (hreach b (hconn b hb)).1

/-- **Initialization (`init_walk`):** starts `WalkInv` at `Done = ∅, Touched = {v}` from
`PGIdentifiable`! -/
theorem init_walk [IsEmpty U] {G : SemiMarkovianGraph V U} {sz : V → ℕ} {hsz : ∀ w, 2 ≤ sz w}
    {v : V} {X_E P_E X_T P_T B qIgnore : Finset V}
    (hvE : v ∈ P_E) (hvT : v ∈ P_T) (hvB : v ∈ B)
    (hid : PGIdentifiable G (insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V)))
      X_T (Finset.univ \ P_T)) :
    let Front₀ := (if v ∈ B \ X_E then ({v} : Finset V) else ∅) ∪
      (B \ X_E).filter (fun p => G.dir p v)
    WalkInv G hsz v X_E P_E X_T P_T B qIgnore ∅ (fun _ _ => 0) ∅ Front₀ {v} := by
  intro Front₀
  refine
    { done_sub := Finset.empty_subset _
      front_sub := by
        intro z hz
        rcases Finset.mem_union.mp hz with h1 | h2
        · split_ifs at h1 with hvW
          · simpa [Finset.mem_singleton.mp h1] using hvW
          · exact absurd h1 (Finset.notMem_empty _)
        · exact (Finset.mem_filter.mp h2).1
      disj_DF := Finset.disjoint_empty_left _
      touched_sub := Finset.singleton_subset_iff.mpr hvB
      v_mem_T := Finset.mem_singleton_self v
      done_sub_T := Finset.empty_subset _
      v_cov := fun hvW => Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [hvW]))
      touched_cov := fun w hw hwW => by
        rw [Finset.mem_singleton.mp hw] at hwW ⊢
        exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [hwW]))
      cov_pa := fun c hc p hp hpc => by
        rw [Finset.mem_singleton.mp hc] at hpc
        exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hpc⟩))
      cov_ch := fun u hu => absurd hu (Finset.notMem_empty _)
      front_link := fun z hz => by
        rcases Finset.mem_union.mp hz with h1 | h2
        · split_ifs at h1 with hvW
          · left; exact h1
          · exact absurd h1 (Finset.notMem_empty _)
        · right; exact ⟨v, Finset.mem_singleton_self v, (Finset.mem_filter.mp h2).2⟩
      span := fun fBase => ?_ }
  obtain ⟨α, hα⟩ := evalNet_span_of_PGIdentifiable hvE hvT hid fBase (obsZero hsz) (obsZero hsz)
  refine ⟨α, fun k => ?_⟩
  let δ : ObsAssign (finDom sz hsz) → ℝ := walkFactor G hsz ∅ Front₀ qIgnore k v
  have hTLoc : TLoc G v δ := by
    constructor
    · intro o₁ o₂ hv hpa
      unfold δ walkFactor selfMask paMask
      congr 1
      · by_cases hvF : v ∈ Front₀ <;> simp [hvF, hv]
      · apply Finset.prod_congr rfl; intro p hp
        have hpv : G.dir p v := (Finset.mem_filter.mp hp).2
        simp only [hpa p hpv]
    · intro o
      unfold δ walkFactor
      have hpa_const : ∀ x : Fin (sz v),
          paMask G hsz Front₀ qIgnore k v (Function.update o v x) = paMask G hsz Front₀ qIgnore k v o := by
        intro x; unfold paMask
        apply Finset.prod_congr rfl; intro p hp
        have hpv : G.dir p v := (Finset.mem_filter.mp hp).2
        have hne : p ≠ v := fun e => G.acyclic v (Relation.TransGen.single (e ▸ hpv))
        simp [Function.update_of_ne hne]
      simp_rw [hpa_const, ← Finset.sum_mul]
      apply mul_eq_zero_of_left
      unfold selfMask
      by_cases hvF : v ∈ Front₀
      · simp only [hvF, ↓reduceDIte, Function.update_self]
        let a := probeOf v (k ⟨v, hvF⟩)
        let b := lastOf hsz v
        have hab : a ≠ b := probeOf_ne_lastOf hsz v _
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), if_pos rfl]
        have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
        rw [← Finset.add_sum_erase _ _ hb_mem, if_neg hab.symm, if_pos rfl]
        have hrest : ∑ x ∈ (Finset.univ.erase a).erase b,
            (if x = a then (1 : ℝ) else if x = b then -1 else 0) = 0 := by
          apply Finset.sum_eq_zero; intro x hx
          have hxb : x ≠ b := Finset.ne_of_mem_erase hx
          have hxa : x ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
          rw [if_neg hxa, if_neg hxb]
        rw [hrest]; ring
      · simp only [hvF, ↓reduceDIte, Finset.notMem_empty, ↓reduceIte, Function.update_self]
        let a := zeroOf hsz v
        let b := lastOf hsz v
        have hab : a ≠ b := zeroOf_ne_lastOf hsz v
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), if_pos rfl]
        have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
        rw [← Finset.add_sum_erase _ _ hb_mem, if_neg hab.symm, if_pos rfl]
        have hrest : ∑ x ∈ (Finset.univ.erase a).erase b,
            (if x = a then (1 : ℝ) else if x = b then -1 else 0) = 0 := by
          apply Finset.sum_eq_zero; intro x hx
          have hxb : x ≠ b := Finset.ne_of_mem_erase hx
          have hxa : x ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
          rw [if_neg hxa, if_neg hxb]
        rw [hrest]; ring
  have hcomb : combTable G hsz ∅ Front₀ {v} qIgnore ∅ (fun _ _ => 0) fBase.val k =
      Function.update fBase.val v δ := by
    funext w o
    by_cases hwv : w = v
    · subst hwv; simp [combTable, δ]
    · simp [combTable, hwv, Function.update_of_ne hwv]
  rw [hcomb]
  exact hα δ hTLoc

/-! ### Part 4: Slice Decomposition, Universal Node Polynomization, and `step_walk` -/

/-- Extend a frontier assignment `k_rest` on `Front.erase u` by setting `u ↦ j`. -/
def extendFront {sz : V → ℕ} {Front : Finset V} {u : V}
    (k_rest : ∀ z : Front.erase u, Fin (sz z.val - 1))
    (j : Fin (sz u - 1)) : ∀ z : Front, Fin (sz z.val - 1) :=
  fun z => if h : z.val = u then h ▸ j else k_rest ⟨z.val, Finset.mem_erase.mpr ⟨h, z.2⟩⟩

/-- Factor table for the `o u = 0` slice polynomial at node `u`:
- On `Touched`: `walkFactor` with `u` moved from `Front` to `Done` (so `o u = 0`!)
- On `SExtra`: `fExtra`
- Outside `Touched ∪ SExtra`: `evalSliceVal G u (decide (u ∉ Touched)) chActive fBase.val s`! -/
noncomputable def sliceCombTable (G : SemiMarkovianGraph V U) {sz : V → ℕ} (hsz : ∀ w, 2 ≤ sz w)
    (Done Front Touched qIgnore SExtra : Finset V) (u : V)
    (chActive : Finset V)
    (fExtra : V → ObsAssign (finDom sz hsz) → ℝ)
    (fBase : V → ObsAssign (finDom sz hsz) → ℝ)
    (k_rest : ∀ z : Front.erase u, Fin (sz z.val - 1))
    (s : SliceIdx G sz u (decide (u ∉ Touched)) chActive → ℝ) :
    V → ObsAssign (finDom sz hsz) → ℝ :=
  fun w o =>
    if w ∈ Touched then walkFactor G hsz (insert u Done) (Front.erase u) qIgnore k_rest w o
    else if w ∈ SExtra then fExtra w o
    else evalSliceVal G u (decide (u ∉ Touched)) chActive fBase s w o

/-- Slice evaluation restricted to `o u = 0` (the polynomial part of `evalNet` as a function of `s`). -/
noncomputable def sliceEvalNet (G : SemiMarkovianGraph V U) {sz : V → ℕ} (hsz : ∀ w, 2 ≤ sz w)
    (P U_fix Done Front Touched qIgnore SExtra : Finset V) (u : V) (chActive : Finset V)
    (fExtra fBase : V → ObsAssign (finDom sz hsz) → ℝ)
    (k_rest : ∀ z : Front.erase u, Fin (sz z.val - 1))
    (xFix : ObsAssign (finDom sz hsz))
    (s : SliceIdx G sz u (decide (u ∉ Touched)) chActive → ℝ) : ℝ :=
  ∑ o : ObsAssign (finDom sz hsz),
    (if o u = zeroOf hsz u then (1 : ℝ) else 0) *
    (if AgreeOn U_fix o xFix then (1 : ℝ) else 0) *
    ∏ w ∈ P, sliceCombTable G hsz Done Front Touched qIgnore SExtra u chActive fExtra fBase k_rest s w o

lemma sliceEvalNet_isPolyIn (G : SemiMarkovianGraph V U) {sz : V → ℕ} (hsz : ∀ w, 2 ≤ sz w)
    (P U_fix Done Front Touched qIgnore SExtra : Finset V) (u : V) (chActive : Finset V)
    (fExtra fBase : V → ObsAssign (finDom sz hsz) → ℝ)
    (k_rest : ∀ z : Front.erase u, Fin (sz z.val - 1))
    (xFix : ObsAssign (finDom sz hsz)) :
    IsPolyIn (sliceEvalNet G hsz P U_fix Done Front Touched qIgnore SExtra u chActive fExtra fBase k_rest xFix) := by
  unfold sliceEvalNet
  apply isPolyIn_sum; intro o _
  apply isPolyIn_mul (isPolyIn_const _)
  apply isPolyIn_prod; intro w _
  unfold sliceCombTable
  split_ifs
  · exact isPolyIn_const _
  · exact isPolyIn_const _
  · exact evalSliceVal_isPolyIn G u _ chActive fBase w o

/-- The `o u = lastOf u` constant term of `evalNet` (only nonzero when `u ∈ Touched` and no child
of `u` is in `Touched`). -/
noncomputable def lastTermEvalNet (G : SemiMarkovianGraph V U) {sz : V → ℕ} (hsz : ∀ w, 2 ≤ sz w)
    (P U_fix Done Front Touched qIgnore SExtra : Finset V) (u : V)
    (fExtra fBase : V → ObsAssign (finDom sz hsz) → ℝ)
    (k_rest : ∀ z : Front.erase u, Fin (sz z.val - 1))
    (xFix : ObsAssign (finDom sz hsz)) : ℝ :=
  if huT : u ∈ Touched then
    ∑ o : ObsAssign (finDom sz hsz),
      (if o u = lastOf hsz u then (1 : ℝ) else 0) *
      (if AgreeOn U_fix o xFix then (1 : ℝ) else 0) *
      ∏ w ∈ P,
        if w = u then paMask G hsz (Front.erase u) qIgnore k_rest u o
        else if w ∈ Touched then
          if G.dir u w ∧ u ∉ qIgnore then 0
          else walkFactor G hsz (insert u Done) (Front.erase u) qIgnore k_rest w o
        else if w ∈ SExtra then fExtra w o
        else fBase w o
  else 0

lemma lastTermEvalNet_eq_zero_of_child_touched (G : SemiMarkovianGraph V U) {sz : V → ℕ}
    (hsz : ∀ w, 2 ≤ sz w) {P U_fix Done Front Touched qIgnore SExtra : Finset V} {u c₀ : V}
    (hc₀P : c₀ ∈ P) (hc₀T : c₀ ∈ Touched) (huc₀ : G.dir u c₀) (huq : u ∉ qIgnore)
    (fExtra fBase : V → ObsAssign (finDom sz hsz) → ℝ)
    (k_rest : ∀ z : Front.erase u, Fin (sz z.val - 1)) (xFix : ObsAssign (finDom sz hsz)) :
    lastTermEvalNet G hsz P U_fix Done Front Touched qIgnore SExtra u fExtra fBase k_rest xFix = 0 := by
  unfold lastTermEvalNet
  split_ifs with huT
  · apply Finset.sum_eq_zero; intro o _
    have hc₀_ne_u : c₀ ≠ u := fun e => G.acyclic u (Relation.TransGen.single (e ▸ huc₀))
    have h0 : (if c₀ = u then paMask G hsz (Front.erase u) qIgnore k_rest u o
        else if c₀ ∈ Touched then
          if G.dir u c₀ ∧ u ∉ qIgnore then (0 : ℝ)
          else walkFactor G hsz (insert u Done) (Front.erase u) qIgnore k_rest c₀ o
        else if c₀ ∈ SExtra then fExtra c₀ o else fBase c₀ o) = 0 := by
      simp [hc₀_ne_u, hc₀T, huc₀, huq]
    rw [Finset.prod_eq_zero hc₀P h0, mul_zero]
  · rfl

/-- Key decomposition identity: when `u ∈ Front`, `u ∈ P`, `u ∉ U_fix`, `u ∉ qIgnore`,
`chActive = (univ.filter (G.dir u ·)) \ (Touched ∪ SExtra)`, and `fExtra` ignores `u`,
`evalNet P U_fix (combTable ... (patchMultiSlice fBase u _ chActive c) (extendFront k_rest j)) xFix`
equals `sliceEvalNet ... (c j) - lastTermEvalNet ...`! -/
theorem evalNet_patchMultiSlice_eq_sub (G : SemiMarkovianGraph V U) {sz : V → ℕ}
    (hsz : ∀ w, 2 ≤ sz w)
    {P U_fix Done Front Touched qIgnore SExtra : Finset V} {u : V}
    (huF : u ∈ Front) (huP : u ∈ P) (huU : u ∉ U_fix) (huq : u ∉ qIgnore)
    (hTsubP : Touched ⊆ P) (hdisjDF : Disjoint Done Front)
    (hlink : u ∈ Touched ∨ ∃ c ∈ Touched, G.dir u c)
    (hdisjES : Disjoint Touched SExtra)
    (fExtra : V → ObsAssign (finDom sz hsz) → ℝ)
    (hExtra_u : ∀ w ∈ SExtra, ∀ o x, fExtra w (Function.update o u x) = fExtra w o)
    (fBase : StochTable G (finDom sz hsz))
    (c : Fin (sz u - 1) → SliceIdx G sz u (decide (u ∉ Touched))
      ((Finset.univ.filter (fun w => G.dir u w)) \ (Touched ∪ SExtra)) → ℝ)
    (hc : ∀ j i, 0 < c j i ∧ c j i < sliceBoxHi sz)
    (k_rest : ∀ z : Front.erase u, Fin (sz z.val - 1)) (j : Fin (sz u - 1))
    (xFix : ObsAssign (finDom sz hsz)) :
    let chActive := (Finset.univ.filter (fun w => G.dir u w)) \ (Touched ∪ SExtra)
    have hch : ∀ w ∈ chActive, G.dir u w := fun w hw => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
    evalNet P U_fix
      (combTable G hsz Done Front Touched qIgnore SExtra fExtra
        (patchMultiSlice G fBase u (decide (u ∉ Touched)) chActive hch c hc).val
        (extendFront k_rest j)) xFix =
    sliceEvalNet G hsz P U_fix Done Front Touched qIgnore SExtra u chActive fExtra fBase.val k_rest xFix (c j) -
    lastTermEvalNet G hsz P U_fix Done Front Touched qIgnore SExtra u fExtra fBase.val k_rest xFix := by
  intro chActive hch
  set fPat := patchMultiSlice G fBase u (decide (u ∉ Touched)) chActive hch c hc
  set k := extendFront k_rest j
  have hku : k ⟨u, huF⟩ = j := by simp [k, extendFront]
  have hprobe_ne : probeOf u j ≠ lastOf hsz u := probeOf_ne_lastOf hsz u j
  -- Helper 1: for any `o` with `o u ≠ probeOf u j` AND `o u ≠ lastOf hsz u`, the product in `evalNet` is `0`!
  have hkill_other : ∀ o : ObsAssign (finDom sz hsz),
      o u ≠ probeOf u j → o u ≠ lastOf hsz u →
      ∏ w ∈ P, combTable G hsz Done Front Touched qIgnore SExtra fExtra fPat.val k w o = 0 := by
    intro o h1 h2
    rcases hlink with huT | ⟨c₀, hc₀T, huc₀⟩
    · apply Finset.prod_eq_zero huP
      simp only [combTable, huT, ↓reduceIte, walkFactor, selfMask, huF, ↓reduceDIte, hku, h1, h2,
        zero_mul]
    · apply Finset.prod_eq_zero (hTsubP hc₀T)
      simp only [combTable, hc₀T, ↓reduceIte, walkFactor]
      apply mul_eq_zero_of_right
      unfold paMask
      apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huc₀⟩)
      simp only [huq, ↓reduceIte, huF, ↓reduceDIte, hku, h1]
  -- Helper 2: swapping `o u` between `0` and `probeOf u j` via involution `swapU`!
  let swapU : ObsAssign (finDom sz hsz) ≃ ObsAssign (finDom sz hsz) :=
    { toFun := fun o =>
        if o u = zeroOf hsz u then Function.update o u (probeOf u j)
        else if o u = probeOf u j then Function.update o u (zeroOf hsz u)
        else o
      invFun := fun o =>
        if o u = zeroOf hsz u then Function.update o u (probeOf u j)
        else if o u = probeOf u j then Function.update o u (zeroOf hsz u)
        else o
      left_inv := fun o => by
        by_cases h0 : o u = zeroOf hsz u
        · by_cases h0j : probeOf u j = zeroOf hsz u
          · simp [h0, h0j, Function.update_eq_self]
          · simp [h0, h0j, Function.update_self, Function.update_idem, Function.update_eq_self]
        · by_cases hj : o u = probeOf u j
          · have hne : probeOf u j ≠ zeroOf hsz u := fun e => h0 (hj.trans e)
            simp [h0, hj, hne, hne.symm, Function.update_self, Function.update_idem, Function.update_eq_self]
          · simp [h0, hj]
      right_inv := fun o => by
        by_cases h0 : o u = zeroOf hsz u
        · by_cases h0j : probeOf u j = zeroOf hsz u
          · simp [h0, h0j, Function.update_eq_self]
          · simp [h0, h0j, Function.update_self, Function.update_idem, Function.update_eq_self]
        · by_cases hj : o u = probeOf u j
          · have hne : probeOf u j ≠ zeroOf hsz u := fun e => h0 (hj.trans e)
            simp [h0, hj, hne, hne.symm, Function.update_self, Function.update_idem, Function.update_eq_self]
          · simp [h0, hj] }
  -- Split `evalNet` into `o u = probeOf u j` + `o u = lastOf hsz u`!
  unfold evalNet
  have hsplit_sum : ∑ o : ObsAssign (finDom sz hsz),
      (if AgreeOn U_fix o xFix then (1 : ℝ) else 0) *
        ∏ w ∈ P, combTable G hsz Done Front Touched qIgnore SExtra fExtra fPat.val k w o =
      (∑ o : ObsAssign (finDom sz hsz),
        (if o u = probeOf u j then (1 : ℝ) else 0) *
        (if AgreeOn U_fix o xFix then (1 : ℝ) else 0) *
        ∏ w ∈ P, combTable G hsz Done Front Touched qIgnore SExtra fExtra fPat.val k w o) +
      (∑ o : ObsAssign (finDom sz hsz),
        (if o u = lastOf hsz u then (1 : ℝ) else 0) *
        (if AgreeOn U_fix o xFix then (1 : ℝ) else 0) *
        ∏ w ∈ P, combTable G hsz Done Front Touched qIgnore SExtra fExtra fPat.val k w o) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro o _
    by_cases h1 : o u = probeOf u j
    · have h2 : o u ≠ lastOf hsz u := h1 ▸ hprobe_ne
      simp [h1, h2, hprobe_ne]
    · by_cases h2 : o u = lastOf hsz u
      · simp [h1, h2, hprobe_ne.symm]
      · simp [h1, h2, hkill_other o h1 h2]
  rw [hsplit_sum]
  -- Part A: `o u = probeOf u j` sum equals `sliceEvalNet ... (c j)` via `swapU`!
  have hPartA : ∑ o : ObsAssign (finDom sz hsz),
      (if o u = probeOf u j then (1 : ℝ) else 0) *
      (if AgreeOn U_fix o xFix then (1 : ℝ) else 0) *
      ∏ w ∈ P, combTable G hsz Done Front Touched qIgnore SExtra fExtra fPat.val k w o =
      sliceEvalNet G hsz P U_fix Done Front Touched qIgnore SExtra u chActive fExtra fBase.val k_rest xFix (c j) := by
    rw [← Equiv.sum_comp swapU]
    unfold sliceEvalNet
    apply Finset.sum_congr rfl; intro o _
    by_cases h0 : o u = zeroOf hsz u
    · have hsw : swapU o = Function.update o u (probeOf u j) := by simp [swapU, h0]
      have hsw_u : swapU o u = probeOf u j := by rw [hsw, Function.update_self]
      have hag : AgreeOn U_fix (swapU o) xFix ↔ AgreeOn U_fix o xFix := by
        constructor <;> intro h z hz
        · have hzu : z ≠ u := fun e => huU (e ▸ hz)
          simpa [hsw, Function.update_of_ne hzu] using h z hz
        · have hzu : z ≠ u := fun e => huU (e ▸ hz)
          simpa [hsw, Function.update_of_ne hzu] using h z hz
      simp only [h0, hsw_u, ↓reduceIte, one_mul]
      by_cases ha : AgreeOn U_fix o xFix
      · rw [if_pos (hag.mpr ha), if_pos ha, one_mul, one_mul]
        apply Finset.prod_congr rfl; intro w _
        unfold combTable sliceCombTable
        by_cases hwT : w ∈ Touched
        · simp only [hwT, ↓reduceIte]
          unfold walkFactor
          congr 1
          · unfold selfMask
            by_cases hwu : w = u
            · subst hwu
              simp only [huF, ↓reduceDIte, hku, hsw_u, ↓reduceIte, Finset.notMem_erase,
                Finset.mem_insert_self, h0]
            · have hwF_iff : w ∈ Front.erase u ↔ w ∈ Front := by simp [hwu]
              have hsw_w : swapU o w = o w := by rw [hsw, Function.update_of_ne hwu]
              by_cases hwF : w ∈ Front
              · have hwF' : w ∈ Front.erase u := hwF_iff.mpr hwF
                have hkw : k ⟨w, hwF⟩ = k_rest ⟨w, hwF'⟩ := by simp [k, extendFront, hwu]
                simp only [hwF, hwF', ↓reduceDIte, hsw_w, hkw]
              · have hwF' : w ∉ Front.erase u := fun h => hwF (hwF_iff.mp h)
                have hwD_iff : w ∈ insert u Done ↔ w ∈ Done := by simp [hwu]
                simp only [hwF, hwF', ↓reduceDIte, hsw_w, hwD_iff]
          · unfold paMask
            apply Finset.prod_congr rfl; intro p hp
            by_cases hpq : p ∈ qIgnore
            · simp [hpq]
            · simp only [hpq, ↓reduceIte]
              by_cases hpu : p = u
              · subst hpu
                simp only [huF, ↓reduceDIte, hku, hsw_u, ↓reduceIte, Finset.notMem_erase, h0]
              · have hpF_iff : p ∈ Front.erase u ↔ p ∈ Front := by simp [hpu]
                have hsw_p : swapU o p = o p := by rw [hsw, Function.update_of_ne hpu]
                by_cases hpF : p ∈ Front
                · have hpF' : p ∈ Front.erase u := hpF_iff.mpr hpF
                  have hkp : k ⟨p, hpF⟩ = k_rest ⟨p, hpF'⟩ := by simp [k, extendFront, hpu]
                  simp only [hpF, hpF', ↓reduceDIte, hsw_p, hkp]
                · have hpF' : p ∉ Front.erase u := fun h => hpF (hpF_iff.mp h)
                  simp only [hpF, hpF', ↓reduceDIte, hsw_p]
        · simp only [hwT, ↓reduceIte]
          by_cases hwS : w ∈ SExtra
          · simp only [hwS, ↓reduceIte, hsw, hExtra_u w hwS o _]
          · simp only [hwS, ↓reduceIte]
            rw [patchMultiSlice_eq_evalSliceVal G fBase u _ chActive hch c hc j w (swapU o)
              (by rw [hsw_u]; rfl)]
            unfold evalSliceVal
            by_cases hwu : w = u
            · subst hwu
              simp only [↓reduceDIte]
              by_cases hs : decide (w ∉ Touched) = true
              · simp only [hs, ↓reduceDIte]
                congr 2; funext p
                have hne : p.val ≠ w := by
                  intro e; have hd := p.2; rw [e] at hd; exact G.acyclic w (Relation.TransGen.single hd)
                rw [hsw, Function.update_of_ne hne]
              · simp only [hs]; exfalso; exact hs (decide_eq_true hwT)
            · simp only [hwu, ↓reduceDIte]
              by_cases hwm : w ∈ chActive
              · simp only [hwm, ↓reduceDIte]
                have hsw_w : swapU o w = o w := by rw [hsw, Function.update_of_ne hwu]
                have hpa : (fun p : {p // G.dir p w ∧ p ≠ u} => swapU o p.val) =
                    (fun p : {p // G.dir p w ∧ p ≠ u} => o p.val) :=
                  funext (fun p => by rw [hsw, Function.update_of_ne p.2.2])
                rw [hsw_w, hpa]
              · simp only [hwm, ↓reduceDIte]
                apply fBase.local_eq w (swapU o) o (by rw [hsw, Function.update_of_ne hwu])
                intro p hpw
                have hpu : p ≠ u := by
                  intro e; subst e
                  exact hwm (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, hpw⟩,
                    by simp [hwT, hwS]⟩)
                rw [hsw, Function.update_of_ne hpu]
      · rw [if_neg (fun h => ha (hag.mp h)), if_neg ha, zero_mul, zero_mul]
    · have hsw_ne : swapU o u ≠ probeOf u j := by
        by_cases hj : o u = probeOf u j
        · have hne : probeOf u j ≠ zeroOf hsz u := fun e => h0 (hj.trans e)
          have hsw : swapU o = Function.update o u (zeroOf hsz u) := by simp [swapU, h0, hj, hne]
          rw [hsw, Function.update_self]; exact hne.symm
        · have hsw : swapU o = o := by simp [swapU, h0, hj]
          rw [hsw]; exact hj
      simp [h0, hsw_ne]
  -- Part B: `o u = lastOf hsz u` sum equals `-lastTermEvalNet`!
  have hPartB : ∑ o : ObsAssign (finDom sz hsz),
      (if o u = lastOf hsz u then (1 : ℝ) else 0) *
      (if AgreeOn U_fix o xFix then (1 : ℝ) else 0) *
      ∏ w ∈ P, combTable G hsz Done Front Touched qIgnore SExtra fExtra fPat.val k w o =
      - lastTermEvalNet G hsz P U_fix Done Front Touched qIgnore SExtra u fExtra fBase.val k_rest xFix := by
    unfold lastTermEvalNet
    by_cases huT : u ∈ Touched
    · simp only [huT, ↓reduceDIte]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro o _
      by_cases hlast : o u = lastOf hsz u
      · simp only [hlast, ↓reduceIte, one_mul]
        by_cases ha : AgreeOn U_fix o xFix
        · simp only [ha, ↓reduceIte, one_mul]
          rw [← Finset.mul_prod_erase P _ huP, ← Finset.mul_prod_erase P _ huP]
          have hself_u : combTable G hsz Done Front Touched qIgnore SExtra fExtra fPat.val k u o =
              - paMask G hsz (Front.erase u) qIgnore k_rest u o := by
            simp only [combTable, huT, ↓reduceIte, walkFactor, selfMask, huF, ↓reduceDIte, hku,
              hlast, hprobe_ne.symm, ↓reduceIte]
            have hpa_u : paMask G hsz Front qIgnore k u o =
                paMask G hsz (Front.erase u) qIgnore k_rest u o := by
              unfold paMask
              apply Finset.prod_congr rfl; intro p hp
              have hpu : p ≠ u := fun e => G.acyclic u (Relation.TransGen.single (e ▸ (Finset.mem_filter.mp hp).2))
              by_cases hpq : p ∈ qIgnore
              · simp [hpq]
              · simp only [hpq, ↓reduceIte]
                by_cases hpF : p ∈ Front
                · have hpF' : p ∈ Front.erase u := Finset.mem_erase.mpr ⟨hpu, hpF⟩
                  have hkp : k ⟨p, hpF⟩ = k_rest ⟨p, hpF'⟩ := by simp [k, extendFront, hpu]
                  simp [hpF, hpF', hkp]
                · have hpF' : p ∉ Front.erase u := fun h => hpF (Finset.mem_of_mem_erase h)
                  simp [hpF, hpF']
            rw [hpa_u]; ring
          have hrest : ∏ w ∈ P.erase u, combTable G hsz Done Front Touched qIgnore SExtra fExtra fPat.val k w o =
              ∏ w ∈ P.erase u,
                if w = u then paMask G hsz (Front.erase u) qIgnore k_rest u o
                else if w ∈ Touched then
                  if G.dir u w ∧ u ∉ qIgnore then 0
                  else walkFactor G hsz (insert u Done) (Front.erase u) qIgnore k_rest w o
                else if w ∈ SExtra then fExtra w o else fBase.val w o := by
            apply Finset.prod_congr rfl; intro w hw
            have hwu : w ≠ u := Finset.ne_of_mem_erase hw
            simp only [hwu, ↓reduceIte]
            unfold combTable
            by_cases hwT : w ∈ Touched
            · simp only [hwT, ↓reduceIte]
              by_cases hdir : G.dir u w
              · simp only [hdir, huq, and_self, ↓reduceIte]
                unfold walkFactor; apply mul_eq_zero_of_right; unfold paMask
                apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hdir⟩)
                simp [huq, huF, hku, hlast, hprobe_ne.symm]
              · simp only [hdir, false_and, ↓reduceIte]
                unfold walkFactor; congr 1
                · unfold selfMask
                  have hwF_iff : w ∈ Front.erase u ↔ w ∈ Front := by simp [hwu]
                  by_cases hwF : w ∈ Front
                  · have hwF' : w ∈ Front.erase u := hwF_iff.mpr hwF
                    have hkw : k ⟨w, hwF⟩ = k_rest ⟨w, hwF'⟩ := by simp [k, extendFront, hwu]
                    simp [hwF, hwF', hkw]
                  · have hwF' : w ∉ Front.erase u := fun h => hwF (hwF_iff.mp h)
                    have hwD_iff : w ∈ insert u Done ↔ w ∈ Done := by simp [hwu]
                    simp [hwF, hwF', hwD_iff]
                · unfold paMask
                  apply Finset.prod_congr rfl; intro p hp
                  have hpu : p ≠ u := fun e => hdir (e ▸ (Finset.mem_filter.mp hp).2)
                  by_cases hpq : p ∈ qIgnore
                  · simp [hpq]
                  · simp only [hpq, ↓reduceIte]
                    by_cases hpF : p ∈ Front
                    · have hpF' : p ∈ Front.erase u := Finset.mem_erase.mpr ⟨hpu, hpF⟩
                      have hkp : k ⟨p, hpF⟩ = k_rest ⟨p, hpF'⟩ := by simp [k, extendFront, hpu]
                      simp [hpF, hpF', hkp]
                    · have hpF' : p ∉ Front.erase u := fun h => hpF (Finset.mem_of_mem_erase h)
                      simp [hpF, hpF']
            · simp only [hwT, ↓reduceIte]
              by_cases hwS : w ∈ SExtra
              · simp [hwS]
              · simp only [hwS, ↓reduceIte]
                have hdec : decide (u ∉ Touched) = false := decide_eq_false (not_not.mpr huT)
                -- Note `fPat` has `selfActive = false` here, so `patchMultiSlice_eq_base_of_last` applies!
                have hnotlt : ¬ (o u).val < sz u - 1 := by simp [hlast, lastOf]
                simp only [fPat, patchMultiSlice, hwu, ↓reduceDIte]
                by_cases hwm : w ∈ chActive
                · simp [hwm, hnotlt]
                · simp [hwm]
          rw [hself_u, hrest, if_pos rfl]; ring
        · simp [ha]
      · simp [hlast]
    · simp only [huT, ↓reduceDIte, neg_zero]
      -- Since `u ∉ Touched`, `hlink` gives `c₀ ∈ Touched` with `G.dir u c₀`, which kills `o u = lastOf hsz u`!
      obtain ⟨c₀, hc₀T, huc₀⟩ := hlink.resolve_left huT
      apply Finset.sum_eq_zero; intro o _
      by_cases hlast : o u = lastOf hsz u
      · simp only [hlast, ↓reduceIte, one_mul]
        apply mul_eq_zero_of_right
        apply Finset.prod_eq_zero (hTsubP hc₀T)
        simp only [combTable, hc₀T, ↓reduceIte, walkFactor]
        apply mul_eq_zero_of_right; unfold paMask
        apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huc₀⟩)
        simp [huq, huF, hku, hlast, hprobe_ne.symm]
      · simp [hlast]
  rw [hPartA, hPartB]; ring

/-- **Universal Node Polynomization (`polynomize_step_at_u`):**
At ANY `u ∈ Front` with `u ∉ X_T` and `R + 2 ≤ sz u`, converts `WalkInv` into a **polynomial**
identity over ALL slice vectors `s : SliceIdx G sz u (decide (u ∉ Touched)) chActive → ℝ`,
simultaneously for EVERY `k_rest : ∀ z : Front.erase u, Fin (sz z - 1)`! -/
theorem polynomize_step_at_u {G : SemiMarkovianGraph V U} {sz : V → ℕ} {hsz : ∀ w, 2 ≤ sz w}
    {v : V} {X_E P_E X_T P_T B qIgnore SExtra : Finset V}
    {fExtra : V → ObsAssign (finDom sz hsz) → ℝ}
    {Done Front Touched : Finset V} {u : V}
    (hBPE : B ⊆ P_E) (hBPT : B ⊆ P_T)
    (hInv : WalkInv G hsz v X_E P_E X_T P_T B qIgnore SExtra fExtra Done Front Touched)
    (huF : u ∈ Front) (huXT : u ∉ X_T) (huq : u ∉ qIgnore)
    (hsz_u : Fintype.card (RowAssign (finDom sz hsz) (X_E ∪ (Finset.univ \ P_E))) + 2 ≤ sz u)
    (hdisjES : Disjoint Touched SExtra)
    (hExtra_u : ∀ w ∈ SExtra, ∀ o x, fExtra w (Function.update o u x) = fExtra w o)
    (fBase : StochTable G (finDom sz hsz)) :
    let chActive := (Finset.univ.filter (fun w => G.dir u w)) \ (Touched ∪ SExtra)
    ∃ α : RowAssign (finDom sz hsz) (X_E ∪ (Finset.univ \ P_E)) → ℝ,
      ∀ (k_rest : ∀ z : Front.erase u, Fin (sz z.val - 1))
        (s : SliceIdx G sz u (decide (u ∉ Touched)) chActive → ℝ),
        sliceEvalNet G hsz P_T (X_T ∪ (Finset.univ \ P_T)) Done Front Touched qIgnore SExtra
          u chActive fExtra fBase.val k_rest (obsZero hsz) s -
        lastTermEvalNet G hsz P_T (X_T ∪ (Finset.univ \ P_T)) Done Front Touched qIgnore SExtra
          u fExtra fBase.val k_rest (obsZero hsz) =
        ∑ r : RowAssign (finDom sz hsz) (X_E ∪ (Finset.univ \ P_E)),
          α r *
            (sliceEvalNet G hsz P_E (X_E ∪ (Finset.univ \ P_E)) Done Front Touched qIgnore SExtra
              u chActive fExtra fBase.val k_rest (extRow (obsZero hsz) r) s -
            lastTermEvalNet G hsz P_E (X_E ∪ (Finset.univ \ P_E)) Done Front Touched qIgnore SExtra
              u fExtra fBase.val k_rest (extRow (obsZero hsz) r)) := by
  intro chActive
  have huW : u ∈ B \ X_E := hInv.front_sub huF
  have huB : u ∈ B := (Finset.mem_sdiff.mp huW).1
  have huXE : u ∉ X_E := (Finset.mem_sdiff.mp huW).2
  have huPE : u ∈ P_E := hBPE huB
  have huPT : u ∈ P_T := hBPT huB
  have huUE : u ∉ X_E ∪ (Finset.univ \ P_E) := by simp [huXE, huPE]
  have huUT : u ∉ X_T ∪ (Finset.univ \ P_T) := by simp [huXT, huPT]
  have hTPE : Touched ⊆ P_E := hInv.touched_sub.trans hBPE
  have hTPT : Touched ⊆ P_T := hInv.touched_sub.trans hBPT
  have hch : ∀ w ∈ chActive, G.dir u w := fun w hw => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
  set RowE := RowAssign (finDom sz hsz) (X_E ∪ (Finset.univ \ P_E))
  let G_fn := fun (k_rest : ∀ z : Front.erase u, Fin (sz z.val - 1))
      (s : SliceIdx G sz u (decide (u ∉ Touched)) chActive → ℝ) =>
    sliceEvalNet G hsz P_T (X_T ∪ (Finset.univ \ P_T)) Done Front Touched qIgnore SExtra
      u chActive fExtra fBase.val k_rest (obsZero hsz) s -
    lastTermEvalNet G hsz P_T (X_T ∪ (Finset.univ \ P_T)) Done Front Touched qIgnore SExtra
      u fExtra fBase.val k_rest (obsZero hsz)
  let H_fn := fun (r : RowE) (k_rest : ∀ z : Front.erase u, Fin (sz z.val - 1))
      (s : SliceIdx G sz u (decide (u ∉ Touched)) chActive → ℝ) =>
    sliceEvalNet G hsz P_E (X_E ∪ (Finset.univ \ P_E)) Done Front Touched qIgnore SExtra
      u chActive fExtra fBase.val k_rest (extRow (obsZero hsz) r) s -
    lastTermEvalNet G hsz P_E (X_E ∪ (Finset.univ \ P_E)) Done Front Touched qIgnore SExtra
      u fExtra fBase.val k_rest (extRow (obsZero hsz) r)
  apply polynomize_at_node (sliceBoxHi sz) (sliceBoxHi_pos sz) G_fn H_fn
  · intro k_rest
    exact isPolyIn_sub (sliceEvalNet_isPolyIn G hsz _ _ _ _ _ _ _ _ _ _ _ _ _) (isPolyIn_const _)
  · intro r k_rest
    exact isPolyIn_sub (sliceEvalNet_isPolyIn G hsz _ _ _ _ _ _ _ _ _ _ _ _ _) (isPolyIn_const _)
  · intro c hc
    -- Pad `c : Fin (R + 1) → Slice` to `cPad : Fin (sz u - 1) → Slice`!
    let cPad : Fin (sz u - 1) → SliceIdx G sz u (decide (u ∉ Touched)) chActive → ℝ :=
      fun j i => if hj : j.val < Fintype.card RowE + 1 then c ⟨j.val, hj⟩ i else sliceBoxHi sz / 2
    have hcPad : ∀ j i, 0 < cPad j i ∧ cPad j i < sliceBoxHi sz := by
      intro j i; dsimp only [cPad]; split_ifs with hj
      · exact hc ⟨j.val, hj⟩ i
      · have hpos := sliceBoxHi_pos sz; constructor <;> linarith
    let fPat := patchMultiSlice G fBase u (decide (u ∉ Touched)) chActive hch cPad hcPad
    obtain ⟨α, hα⟩ := hInv.span fPat
    refine ⟨α, fun i k_rest => ?_⟩
    have hcard_eq : Fintype.card RowE =
        Fintype.card (RowAssign (finDom sz hsz) (X_E ∪ (Finset.univ \ P_E))) := rfl
    have hi : i.val < Fintype.card RowE + 1 := i.isLt
    let j : Fin (sz u - 1) := ⟨i.val, by omega⟩
    have hc_eq : cPad j = c i := by
      funext x; dsimp only [cPad, j]; rw [dif_pos hi]
    have hsp := hα (extendFront k_rest j)
    have hL := evalNet_patchMultiSlice_eq_sub G hsz huF huPT huUT huq hTPT hInv.disj_DF
      (hInv.front_link u huF) hdisjES fExtra hExtra_u fBase cPad hcPad k_rest j (obsZero hsz)
    rw [hL, hc_eq] at hsp
    dsimp only [G_fn, H_fn]
    rw [hsp]
    apply Finset.sum_congr rfl; intro r _
    congr 1
    have hR := evalNet_patchMultiSlice_eq_sub G hsz huF huPE huUE huq hTPE hInv.disj_DF
      (hInv.front_link u huF) hdisjES fExtra hExtra_u fBase cPad hcPad k_rest j (extRow (obsZero hsz) r)
    rw [hR, hc_eq]

/-- Helper: extract the `o u = 0` base slice of `fBase` on `chActive` (agrees with `fBase`
whenever `o u = 0`). -/
noncomputable def baseSliceOf (G : SemiMarkovianGraph V U) {sz : V → ℕ} (hsz : ∀ w, 2 ≤ sz w)
    (u : V) (selfActive : Bool) (chActive : Finset V)
    (fBase : StochTable G (finDom sz hsz)) :
    SliceIdx G sz u selfActive chActive → ℝ
  | .self _ pa =>
    fBase.val u (fun z => if hz : G.dir z u then pa ⟨z, hz⟩ else zeroOf hsz z)
  | .child w xw pa =>
    fBase.val w.val (fun z =>
      if hzw : z = w.val then hzw ▸ probeOf w.val xw
      else if hzu : z = u then hzu ▸ zeroOf hsz u
      else if hz : G.dir z w.val ∧ z ≠ u then pa ⟨z, hz⟩
      else zeroOf hsz z)

lemma evalSliceVal_baseSliceOf (G : SemiMarkovianGraph V U) {sz : V → ℕ} (hsz : ∀ w, 2 ≤ sz w)
    (u : V) (selfActive : Bool) (chActive : Finset V) (hch : ∀ w ∈ chActive, G.dir u w)
    (fBase : StochTable G (finDom sz hsz)) (w : V) (o : ObsAssign (finDom sz hsz))
    (hou : o u = zeroOf hsz u) (hw_ne_u : w ≠ u) :
    evalSliceVal G u selfActive chActive fBase.val (baseSliceOf G hsz u selfActive chActive fBase) w o =
      fBase.val w o := by
  unfold evalSliceVal
  simp only [hw_ne_u, ↓reduceDIte]
  by_cases hwm : w ∈ chActive
  · simp only [hwm, ↓reduceDIte]
    have hval_lt : ∀ xw : Fin (sz w - 1),
        baseSliceOf G hsz u selfActive chActive fBase (.child ⟨w, hwm⟩ xw (fun p => o p.val)) =
        fBase.val w (Function.update o w (probeOf w xw)) := by
      intro xw
      dsimp only [baseSliceOf]
      apply fBase.local_eq w _ _ (by simp)
      intro p hpw
      have hpw_ne : p ≠ w := fun e => G.acyclic w (Relation.TransGen.single (e ▸ hpw))
      rw [Function.update_of_ne hpw_ne]
      by_cases hpu : p = u
      · subst hpu; simp [hpw_ne, hou]
      · simp [hpw_ne, hpu, hpw]
    by_cases hx : (o w).val < sz w - 1
    · simp only [hx, ↓reduceDIte, hval_lt]
      have heq : probeOf w ⟨(o w).val, hx⟩ = o w := Fin.ext rfl
      rw [heq, Function.update_eq_self]
    · simp only [hx, ↓reduceDIte, hval_lt]
      have hlast : o w = lastOf hsz w := by
        apply Fin.ext; dsimp [lastOf]; have := (o w).isLt; omega
      have hsum := fBase.sum_one w o
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (lastOf hsz w))] at hsum
      have her : ∑ x ∈ Finset.univ.erase (lastOf hsz w), fBase.val w (Function.update o w x) =
          ∑ x : Fin (sz w - 1), fBase.val w (Function.update o w (probeOf w x)) := by
        refine Finset.sum_bij (fun x hx => ⟨x.val, by
            have hne := Finset.ne_of_mem_erase hx
            have hv : x.val ≠ sz w - 1 := fun e => hne (Fin.ext e)
            have := x.isLt; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨probeOf w j, Finset.mem_erase.mpr ⟨probeOf_ne_lastOf hsz w j, Finset.mem_univ _⟩,
            Fin.ext rfl⟩)
          (fun x hx => rfl)
      rw [her] at hsum
      rw [← hlast, Function.update_eq_self] at hsum
      linarith
  · simp only [hwm, ↓reduceDIte]

/-- Helper: fold `(if o u = 0 then 1 else 0)` inside the `w = u` factor so `sliceEvalNet` is
literally an `evalNet`. -/
lemma sliceEvalNet_eq_evalNet (G : SemiMarkovianGraph V U) {sz : V → ℕ} (hsz : ∀ w, 2 ≤ sz w)
    {P U_fix Done Front Touched qIgnore SExtra : Finset V} {u : V} (huP : u ∈ P)
    (chActive : Finset V) (fExtra fBase : V → ObsAssign (finDom sz hsz) → ℝ)
    (k_rest : ∀ z : Front.erase u, Fin (sz z.val - 1))
    (xFix : ObsAssign (finDom sz hsz))
    (s : SliceIdx G sz u (decide (u ∉ Touched)) chActive → ℝ) :
    sliceEvalNet G hsz P U_fix Done Front Touched qIgnore SExtra u chActive fExtra fBase k_rest xFix s =
      evalNet P U_fix
        (fun w o =>
          (if w = u then (if o u = zeroOf hsz u then (1 : ℝ) else 0) else 1) *
          sliceCombTable G hsz Done Front Touched qIgnore SExtra u chActive fExtra fBase k_rest s w o)
        xFix := by
  unfold sliceEvalNet evalNet
  apply Finset.sum_congr rfl; intro o _
  rw [Finset.prod_mul_distrib]
  have hpu : ∏ w ∈ P, (if w = u then (if o u = zeroOf hsz u then (1 : ℝ) else 0) else 1) =
      if o u = zeroOf hsz u then 1 else 0 := by
    rw [← Finset.mul_prod_erase P _ huP, if_pos rfl,
      Finset.prod_eq_one (fun w hw => if_neg (Finset.ne_of_mem_erase hw)), mul_one]
  rw [hpu]; ring

/-- Helper: if `u ∈ G.ancIn B X` and `u ∉ X`, then `u` has a directed child `c ∈ B`. -/
lemma exists_child_of_mem_ancIn_not_mem (G : SemiMarkovianGraph V U) {B X : Finset V} {u : V}
    (hu : u ∈ G.ancIn B X) (huX : u ∉ X) :
    ∃ c ∈ B, G.dir u c := by
  rcases G.mem_ancIn_iff.mp hu with ⟨x, hx, _, hpath⟩
  rcases Relation.ReflTransGen.cases_head hpath with rfl | ⟨c, hstep, _⟩
  · exact absurd (Finset.mem_inter.mp hx).1 huX
  · exact ⟨c, hstep.2.1, hstep.2.2⟩

/-- Helper: general step advancing `WalkInv` at any `u ∈ Front \ X_T`, optionally also inserting
an external child `a₀ ∉ B` (`a₀ ∈ P_E \ P_T`, `G.dir u a₀`) with linear combination
`μ₀ * g₀ + μ₁ * g₁` (`μ₀ + μ₁ = 1`) of two parent-free CPTs on `a₀`.
Setting `ext = none` gives standard `step_walk`; setting `ext = some ...` gives `step_walk_O4_at_wStar`! -/
private def a0Factor {sz : V → ℕ} (hsz : ∀ w, 2 ≤ sz w) (a₀ : V) (θ : Fin (sz a₀ - 1) → ℝ)
    (o : ObsAssign (finDom sz hsz)) : ℝ :=
  if hx : (o a₀).val < sz a₀ - 1 then θ ⟨(o a₀).val, hx⟩ else 1 - ∑ x : Fin (sz a₀ - 1), θ x

/-- Next frontier & touched sets when popping `u ∈ Front`. -/
abbrev nextDone (Done : Finset V) (u : V) : Finset V := insert u Done

abbrev nextL (G : SemiMarkovianGraph V U) (B Touched : Finset V) (u : V) : Finset V :=
  ({u} ∪ B.filter (fun c => G.dir u c)) \ Touched

abbrev nextTouched (G : SemiMarkovianGraph V U) (B Touched : Finset V) (u : V) : Finset V :=
  Touched ∪ nextL G B Touched u

abbrev nextFront (G : SemiMarkovianGraph V U) (X_E B Done Front Touched : Finset V) (u : V) : Finset V :=
  let L := nextL G B Touched u
  let Done' := insert u Done
  let New := (L.biUnion (fun c => (B \ X_E).filter (fun p => G.dir p c)) ∪
    (B \ X_E).filter (fun c => G.dir u c)) \ Done'
  (Front.erase u) ∪ New

private noncomputable def obsFromPa (G : SemiMarkovianGraph V U) {sz : V → ℕ} (hsz : ∀ w, 2 ≤ sz w)
    (u : V) {chActive : Finset V} (w : {w // w ∈ chActive}) (xw : Fin (sz w.val - 1))
    (pa : (p : {p // G.dir p w.val ∧ p ≠ u}) → Fin (sz p.val)) : ObsAssign (finDom sz hsz) :=
  fun z =>
    if hzw : z = w.val then hzw ▸ probeOf w.val xw
    else if hzu : z = u then hzu ▸ zeroOf hsz u
    else if hz : G.dir z w.val ∧ z ≠ u then pa ⟨z, hz⟩
    else zeroOf hsz z

private noncomputable def evalNewChild (G : SemiMarkovianGraph V U) {sz : V → ℕ} (hsz : ∀ w, 2 ≤ sz w)
    (u : V) (selfActive : Bool) (chActive : Finset V)
    (fBase : StochTable G (finDom sz hsz))
    (A_u : Finset V) (fNew : V → ObsAssign (finDom sz hsz) → ℝ)
    (w : {w // w ∈ chActive}) (xw : Fin (sz w.val - 1))
    (pa : (p : {p // G.dir p w.val ∧ p ≠ u}) → Fin (sz p.val)) : ℝ :=
  if w.val ∈ A_u then fNew w.val (obsFromPa G hsz u w xw pa)
  else baseSliceOf G hsz u selfActive chActive fBase (.child w xw pa)

/-- Core algebraic step lemma: given `polynomize_step_at_u`'s identity for `α` at `u ∈ Front`,
taking the alternating sum over `S ∈ L.powerset` (or direct evaluation when `L = ∅`) evaluates
to `evalNet` of `combTable` for `(Done', Front', Touched')`, simultaneously promoting any set
`A_u ⊆ ch(u) \ (B ∪ SExtra)` into `SExtra ∪ A_u` with factor `fNew`! -/
private lemma eval_step_slice_eq {G : SemiMarkovianGraph V U} {sz : V → ℕ} (hsz : ∀ w, 2 ≤ sz w)
    {X_E B qIgnore SExtra : Finset V}
    {fExtra : V → ObsAssign (finDom sz hsz) → ℝ}
    {Done Front Touched : Finset V} {u : V}
    (hu_ch : ∃ c₀ ∈ B, G.dir u c₀)
    (hfront_sub : Front ⊆ B \ X_E)
    (htouched_sub : Touched ⊆ B)
    (hdone_sub_T : Done ⊆ Touched)
    (htouched_cov : ∀ w ∈ Touched, w ∈ B \ X_E → w ∈ Done ∪ Front)
    (hcov_pa : ∀ c ∈ Touched, ∀ p ∈ B \ X_E, G.dir p c → p ∈ Done ∪ Front)
    (huF : u ∈ Front) (huq : u ∉ qIgnore) (hdisjBS : Disjoint B SExtra)
    (fBase : StochTable G (finDom sz hsz))
    (k' : ∀ z : nextFront G X_E B Done Front Touched u, Fin (sz z.val - 1))
    (A_u : Finset V) (fNew : V → ObsAssign (finDom sz hsz) → ℝ)
    (hAu : ∀ a ∈ A_u, G.dir u a ∧ a ∉ B ∧ a ∉ SExtra)
    (hfNew_local : ∀ a ∈ A_u, ∀ o₁ o₂ : ObsAssign (finDom sz hsz),
      o₁ a = o₂ a → (∀ p, G.dir p a → p ≠ u → o₁ p = o₂ p) → fNew a o₁ = fNew a o₂)
    (hfNew_sum : ∀ a ∈ A_u, ∀ o : ObsAssign (finDom sz hsz),
      ∑ x : Fin (sz a), fNew a (Function.update o a x) = 1) :
    let chActive := (Finset.univ.filter (fun w => G.dir u w)) \ (Touched ∪ SExtra)
    let L := nextL G B Touched u
    let Done' := nextDone Done u
    let Front' := nextFront G X_E B Done Front Touched u
    let Touched' := nextTouched G B Touched u
    let k_rest : ∀ z : Front.erase u, Fin (sz z.val - 1) :=
      fun z => k' ⟨z.val, Finset.mem_union_left _ z.2⟩
    let SExtra' : Finset V := SExtra ∪ A_u
    let fExtra' : V → ObsAssign (finDom sz hsz) → ℝ :=
      fun w o => if w ∈ A_u then fNew w o else fExtra w o
    ∃ (sFam : Finset V → SliceIdx G sz u (decide (u ∉ Touched)) chActive → ℝ),
      ∀ (P U_fix : Finset V) (_hBP : B ⊆ P) (xFix : ObsAssign (finDom sz hsz)),
        (if L.Nonempty then
          ∑ S ∈ L.powerset, ((-1 : ℝ) ^ (L \ S).card) *
            (sliceEvalNet G hsz P U_fix Done Front Touched qIgnore SExtra u chActive fExtra
              fBase.val k_rest xFix (sFam S) -
             lastTermEvalNet G hsz P U_fix Done Front Touched qIgnore SExtra u fExtra
              fBase.val k_rest xFix)
        else
          sliceEvalNet G hsz P U_fix Done Front Touched qIgnore SExtra u chActive fExtra
            fBase.val k_rest xFix (sFam ∅) -
          lastTermEvalNet G hsz P U_fix Done Front Touched qIgnore SExtra u fExtra
            fBase.val k_rest xFix) =
        evalNet P U_fix
          (combTable G hsz Done' Front' Touched' qIgnore SExtra' fExtra' fBase.val k') xFix := by
  intro chActive L Done' Front' Touched' k_rest SExtra' fExtra'
  have huW : u ∈ B \ X_E := hfront_sub huF
  have huB : u ∈ B := (Finset.mem_sdiff.mp huW).1
  have huXE : u ∉ X_E := (Finset.mem_sdiff.mp huW).2
  have hLB : L ⊆ B := by
    intro w hw
    rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hw).1 with h1 | h2
    · exact Finset.mem_singleton.mp h1 ▸ huB
    · exact (Finset.mem_filter.mp h2).1
  have hL_disj_T : Disjoint L Touched := Finset.sdiff_disjoint
  have hch : ∀ w ∈ chActive, G.dir u w := fun w hw =>
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
  have hu_not_Front' : u ∉ Front' := by
    intro h
    rcases Finset.mem_union.mp h with h1 | h2
    · exact Finset.notMem_erase u Front h1
    · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_insert_self u Done)
  -- Helper: on `w ∈ Touched`, `Front.erase u` and `Front'` agree on `w` AND all parents of `w`!
  have hFront_eq_T : ∀ w ∈ Touched, (w ∈ Front.erase u ↔ w ∈ Front') := by
    intro w hwT
    constructor
    · exact fun h => Finset.mem_union_left _ h
    · intro h
      rcases Finset.mem_union.mp h with h1 | h2
      · exact h1
      · have hwNotD' : w ∉ Done' := (Finset.mem_sdiff.mp h2).2
        have hwu : w ≠ u := fun e => hwNotD' (e ▸ Finset.mem_insert_self u Done)
        have hwD : w ∉ Done := fun hd => hwNotD' (Finset.mem_insert_of_mem hd)
        have hwW : w ∈ B \ X_E := by
          rcases Finset.mem_union.mp (Finset.mem_sdiff.mp h2).1 with ha | hb
          · obtain ⟨_, _, hc⟩ := Finset.mem_biUnion.mp ha
            exact (Finset.mem_filter.mp hc).1
          · exact (Finset.mem_filter.mp hb).1
        rcases Finset.mem_union.mp (htouched_cov w hwT hwW) with hd | hf
        · exact absurd hd hwD
        · exact Finset.mem_erase.mpr ⟨hwu, hf⟩
  have hFront_eq_paT : ∀ w ∈ Touched, ∀ p, G.dir p w → (p ∈ Front.erase u ↔ p ∈ Front') := by
    intro w hwT p hpw
    constructor
    · exact fun h => Finset.mem_union_left _ h
    · intro h
      rcases Finset.mem_union.mp h with h1 | h2
      · exact h1
      · have hpNotD' : p ∉ Done' := (Finset.mem_sdiff.mp h2).2
        have hpu : p ≠ u := fun e => hpNotD' (e ▸ Finset.mem_insert_self u Done)
        have hpD : p ∉ Done := fun hd => hpNotD' (Finset.mem_insert_of_mem hd)
        have hpW : p ∈ B \ X_E := by
          rcases Finset.mem_union.mp (Finset.mem_sdiff.mp h2).1 with ha | hb
          · obtain ⟨_, _, hc⟩ := Finset.mem_biUnion.mp ha
            exact (Finset.mem_filter.mp hc).1
          · exact (Finset.mem_filter.mp hb).1
        rcases Finset.mem_union.mp (hcov_pa w hwT p hpW hpw) with hd | hf
        · exact absurd hd hpD
        · exact Finset.mem_erase.mpr ⟨hpu, hf⟩
  have hwf_T : ∀ w ∈ Touched, ∀ o,
      walkFactor G hsz (insert u Done) (Front.erase u) qIgnore k_rest w o =
      walkFactor G hsz Done' Front' qIgnore k' w o := by
    intro w hwT o
    unfold walkFactor
    congr 1
    · unfold selfMask
      have hiff := hFront_eq_T w hwT
      by_cases hwF1 : w ∈ Front.erase u
      · have hwF2 : w ∈ Front' := hiff.mp hwF1
        simp only [hwF1, hwF2, ↓reduceDIte, k_rest]
      · have hwF2 : w ∉ Front' := fun h => hwF1 (hiff.mpr h)
        simp only [hwF1, hwF2, ↓reduceDIte, Done']
    · unfold paMask
      apply Finset.prod_congr rfl; intro p hp
      have hpw : G.dir p w := (Finset.mem_filter.mp hp).2
      have hiff := hFront_eq_paT w hwT p hpw
      by_cases hpq : p ∈ qIgnore
      · simp [hpq]
      · by_cases hpF1 : p ∈ Front.erase u
        · have hpF2 : p ∈ Front' := hiff.mp hpF1
          simp only [hpq, ↓reduceIte, hpF1, hpF2, ↓reduceDIte, k_rest]
        · have hpF2 : p ∉ Front' := fun h => hpF1 (hiff.mpr h)
          simp only [hpq, ↓reduceIte, hpF1, hpF2, ↓reduceDIte]
  -- Define target slice values for `self` (at `u`) and `child` (at `w ∈ chActive`)!
  let paMaskU : ((p : {p // G.dir p u}) → Fin (sz p.val)) → ℝ := fun pa =>
    ∏ p ∈ Finset.univ.filter (fun p => G.dir p u),
      if p ∈ qIgnore then (1 : ℝ)
      else if hp : p ∈ Front' then
        if hdir : G.dir p u then
          if pa ⟨p, hdir⟩ = probeOf p (k' ⟨p, hp⟩) then 1 else 0
        else 1
      else
        if hdir : G.dir p u then
          if pa ⟨p, hdir⟩ = zeroOf hsz p then 1 else 0
        else 1
  have hpaMaskU_eq : ∀ o, paMaskU (fun p => o p.val) = paMask G hsz Front' qIgnore k' u o := by
    intro o; unfold paMaskU paMask
    apply Finset.prod_congr rfl; intro p hp
    have hpu : G.dir p u := (Finset.mem_filter.mp hp).2
    by_cases hpq : p ∈ qIgnore
    · simp [hpq]
    · by_cases hpF : p ∈ Front' <;> simp [hpq, hpF, hpu]
  let paMaskCh : ∀ w : {w // w ∈ chActive},
      ((p : {p // G.dir p w.val ∧ p ≠ u}) → Fin (sz p.val)) → ℝ := fun w pa =>
    ∏ p ∈ (Finset.univ.filter (fun p => G.dir p w.val)).erase u,
      if p ∈ qIgnore then (1 : ℝ)
      else if hp : p ∈ Front' then
        if hdir : G.dir p w.val ∧ p ≠ u then
          if pa ⟨p, hdir⟩ = probeOf p (k' ⟨p, hp⟩) then 1 else 0
        else 1
      else
        if hdir : G.dir p w.val ∧ p ≠ u then
          if pa ⟨p, hdir⟩ = zeroOf hsz p then 1 else 0
        else 1
  have hpaMaskCh_eq : ∀ (w : {w // w ∈ chActive}) (o : ObsAssign (finDom sz hsz)),
      o u = zeroOf hsz u →
      paMaskCh w (fun p => o p.val) = paMask G hsz Front' qIgnore k' w.val o := by
    intro w o hou
    unfold paMaskCh paMask
    have hu_mem : u ∈ Finset.univ.filter (fun p => G.dir p w.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hch w.val w.2⟩
    rw [← Finset.mul_prod_erase _ _ hu_mem]
    have hu_one : (if u ∈ qIgnore then (1 : ℝ)
        else if hp : u ∈ Front' then (if o u = probeOf u (k' ⟨u, hp⟩) then 1 else 0)
        else (if o u = zeroOf hsz u then 1 else 0)) = 1 := by
      simp [huq, hu_not_Front', hou]
    rw [hu_one, one_mul]
    apply Finset.prod_congr rfl; intro p hp
    have hpu : p ≠ u := Finset.ne_of_mem_erase hp
    have hpw : G.dir p w.val := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2
    have hdir : G.dir p w.val ∧ p ≠ u := ⟨hpw, hpu⟩
    by_cases hpq : p ∈ qIgnore
    · simp [hpq]
    · by_cases hpF : p ∈ Front' <;> simp [hpq, hpF, hdir]
  let tgtCh : ∀ w : {w // w ∈ chActive}, Fin (sz w.val - 1) := fun w =>
    if hwF' : w.val ∈ Front' then k' ⟨w.val, hwF'⟩
    else ⟨0, by have := hsz w.val; omega⟩
  -- Build `sFam S`!
  let sFam : Finset V → SliceIdx G sz u (decide (u ∉ Touched)) chActive → ℝ := fun S idx =>
    match idx with
    | .self _ pa => if u ∈ S then paMaskU pa else 0
    | .child w xw pa =>
      if w.val ∈ L then
        if w.val ∈ S then (if xw = tgtCh w then 1 else 0) * paMaskCh w pa else 0
      else
        evalNewChild G hsz u (decide (u ∉ Touched)) chActive fBase A_u fNew w xw pa
  refine ⟨sFam, fun P U_fix hBP xFix => ?_⟩
  have huP : u ∈ P := hBP huB
  have hLP : L ⊆ P := hLB.trans hBP
  have hL_chActive : ∀ w ∈ L, w ≠ u → w ∈ chActive := by
    intro w hwL hwu
    have hwNotT : w ∉ Touched := (Finset.mem_sdiff.mp hwL).2
    have hwB : w ∈ B := hLB hwL
    have hwNotS : w ∉ SExtra := Finset.disjoint_left.mp hdisjBS hwB
    have hdir : G.dir u w := by
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hwL).1 with h1 | h2
      · exact absurd (Finset.mem_singleton.mp h1) hwu
      · exact (Finset.mem_filter.mp h2).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, hdir⟩,
      by simp [hwNotT, hwNotS]⟩
  -- Helper: on `w ∉ L`, `evalSliceVal ... (sFam S) w o` equals `combTable ...` when `o u = 0`!
  have houtL_eq : ∀ S w o, w ∉ L → o u = zeroOf hsz u →
      (if w = u then (if o u = zeroOf hsz u then (1 : ℝ) else 0) else 1) *
        sliceCombTable G hsz Done Front Touched qIgnore SExtra u chActive fExtra fBase.val k_rest
          (sFam S) w o =
      combTable G hsz Done' Front' Touched' qIgnore SExtra' fExtra' fBase.val k' w o := by
    intro S w o hwL hou
    have hw_not_T' : w ∈ Touched' ↔ w ∈ Touched := by
      constructor
      · intro h; rcases Finset.mem_union.mp h with hT | hL
        · exact hT
        · exact absurd hL hwL
      · exact Finset.mem_union_left _
    by_cases hwT : w ∈ Touched
    · have hwT' : w ∈ Touched' := hw_not_T'.mpr hwT
      have h1 : (if w = u then (if o u = zeroOf hsz u then (1 : ℝ) else 0) else 1) = 1 := by
        split_ifs <;> simp [hou]
      rw [h1, one_mul]
      simp only [sliceCombTable, combTable, hwT, hwT', ↓reduceIte]
      exact hwf_T w hwT o
    · have hwT' : w ∉ Touched' := fun h => hwT (hw_not_T'.mp h)
      have hwu : w ≠ u := by
        intro e; subst e
        exact hwL (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_singleton_self w), hwT⟩)
      simp only [hwu, ↓reduceIte, one_mul, sliceCombTable, combTable, hwT, hwT']
      by_cases hwS : w ∈ SExtra
      · have hwS' : w ∈ SExtra' := Finset.mem_union_left _ hwS
        have hwNotA : w ∉ A_u := fun h => (hAu w h).2.2 hwS
        simp only [hwS, hwS', ↓reduceIte, fExtra', hwNotA]
      · simp only [hwS, ↓reduceIte]
        by_cases hwA : w ∈ A_u
        · have hwS' : w ∈ SExtra' := Finset.mem_union_right _ hwA
          obtain ⟨hw_ch, hwB, _⟩ := hAu w hwA
          have hw_chA : w ∈ chActive :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_ch⟩,
              by simp [hwT, hwS]⟩
          simp only [hwS', ↓reduceIte, fExtra', hwA]
          unfold evalSliceVal
          simp only [hwu, ↓reduceDIte, hw_chA, ↓reduceDIte]
          have hval_x : ∀ (x : Fin (sz w - 1)),
              fNew w (obsFromPa G hsz u ⟨w, hw_chA⟩ x (fun p => o p.val)) =
              fNew w (Function.update o w (probeOf w x)) := by
            intro x
            refine hfNew_local w hwA _ _ ?_ ?_
            · simp [obsFromPa, Function.update_self]
            · intro p hpw hpu
              have hpne : p ≠ w := fun e => G.acyclic w (Relation.TransGen.single (e ▸ hpw))
              simp [obsFromPa, hpne, hpu, hpw, Function.update_of_ne hpne]
          by_cases hx : (o w).val < sz w - 1
          · simp only [hx, ↓reduceDIte, sFam, hwL, ↓reduceIte, evalNewChild, hwA]
            rw [hval_x ⟨(o w).val, hx⟩]
            have heq : probeOf w ⟨(o w).val, hx⟩ = o w := Fin.ext rfl
            rw [heq, Function.update_eq_self]
          · simp only [hx, ↓reduceDIte, sFam, hwL, ↓reduceIte, evalNewChild, hwA]
            simp_rw [hval_x]
            have hlast : o w = lastOf hsz w := by
              apply Fin.ext; dsimp [lastOf]; have := (o w).isLt; omega
            have hsum := hfNew_sum w hwA o
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (lastOf hsz w))] at hsum
            have her : ∑ x ∈ Finset.univ.erase (lastOf hsz w), fNew w (Function.update o w x) =
                ∑ x : Fin (sz w - 1), fNew w (Function.update o w (probeOf w x)) := by
              refine Finset.sum_bij (fun x hx => ⟨x.val, by
                  have hne := Finset.ne_of_mem_erase hx
                  have hv : x.val ≠ sz w - 1 := fun e => hne (Fin.ext e)
                  have := x.isLt; omega⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun j _ => ⟨probeOf w j,
                  Finset.mem_erase.mpr ⟨probeOf_ne_lastOf hsz w j, Finset.mem_univ _⟩, Fin.ext rfl⟩)
                (fun _ _ => rfl)
            rw [her, ← hlast, Function.update_eq_self] at hsum
            linarith
        · have hwS' : w ∉ SExtra' := by simp [SExtra', hwS, hwA]
          simp only [hwS', ↓reduceIte]
          have heq_base : evalSliceVal G u (decide (u ∉ Touched)) chActive fBase.val (sFam S) w o =
              evalSliceVal G u (decide (u ∉ Touched)) chActive fBase.val
                (baseSliceOf G hsz u (decide (u ∉ Touched)) chActive fBase) w o := by
            unfold evalSliceVal
            simp only [hwu, ↓reduceDIte]
            by_cases hwm : w ∈ chActive
            · simp only [hwm, ↓reduceDIte]
              split_ifs
              · simp [sFam, evalNewChild, hwL, hwA]
              · congr 1; apply Finset.sum_congr rfl; intro x _
                simp [sFam, evalNewChild, hwL, hwA]
            · simp [hwm]
          rw [heq_base]
          exact evalSliceVal_baseSliceOf G hsz u _ chActive hch fBase w o hou hwu
  -- Split on `L.Nonempty` vs `L = ∅`!
  by_cases hLne : L.Nonempty
  · simp only [hLne, ↓reduceIte]
    -- The `lastTermEvalNet` sum vanishes by `sum_powerset_neg_one_pow`!
    have hkill_last : ∑ S ∈ L.powerset, ((-1 : ℝ) ^ (L \ S).card) *
        (sliceEvalNet G hsz P U_fix Done Front Touched qIgnore SExtra u chActive fExtra
          fBase.val k_rest xFix (sFam S) -
         lastTermEvalNet G hsz P U_fix Done Front Touched qIgnore SExtra u fExtra
          fBase.val k_rest xFix) =
        ∑ S ∈ L.powerset, ((-1 : ℝ) ^ (L \ S).card) *
          sliceEvalNet G hsz P U_fix Done Front Touched qIgnore SExtra u chActive fExtra
            fBase.val k_rest xFix (sFam S) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        sum_powerset_neg_one_pow hLne, zero_mul, sub_zero]
    rw [hkill_last]
    -- Express each `sliceEvalNet` as `evalNet P U_fix (blend f0 fA fB L S) xFix`!
    let f0 : V → ObsAssign (finDom sz hsz) → ℝ := fun w o =>
      (if w = u then (if o u = zeroOf hsz u then (1 : ℝ) else 0) else 1) *
        sliceCombTable G hsz Done Front Touched qIgnore SExtra u chActive fExtra fBase.val k_rest
          (sFam ∅) w o
    let fA : V → ObsAssign (finDom sz hsz) → ℝ := fun w o =>
      (if w = u then (if o u = zeroOf hsz u then (1 : ℝ) else 0) else 1) *
        sliceCombTable G hsz Done Front Touched qIgnore SExtra u chActive fExtra fBase.val k_rest
          (sFam L) w o
    let fB := f0
    have hblend_eq : ∀ S ∈ L.powerset,
        sliceEvalNet G hsz P U_fix Done Front Touched qIgnore SExtra u chActive fExtra
          fBase.val k_rest xFix (sFam S) =
        evalNet P U_fix (blend f0 fA fB L S) xFix := by
      intro S hS
      rw [sliceEvalNet_eq_evalNet G hsz huP]
      unfold evalNet
      apply Finset.sum_congr rfl; intro o _
      congr 1; apply Finset.prod_congr rfl; intro w _
      have hSL : S ⊆ L := Finset.mem_powerset.mp hS
      by_cases hwL : w ∈ L
      · have hwNotT : w ∉ Touched := (Finset.mem_sdiff.mp hwL).2
        have hwNotS : w ∉ SExtra := Finset.disjoint_left.mp hdisjBS (hLB hwL)
        by_cases hwS : w ∈ S
        · simp only [blend, hwS, ↓reduceIte, fA]
          congr 1
          simp only [sliceCombTable, hwNotT, hwNotS, ↓reduceIte]
          unfold evalSliceVal
          by_cases hwu : w = u
          · subst hwu; simp [sFam, hwS, hwL]
          · have hwm := hL_chActive w hwL hwu
            simp only [hwu, ↓reduceDIte, hwm, ↓reduceDIte]
            split_ifs <;> simp [sFam, hwL, hwS]
        · simp only [blend, hwS, hwL, ↓reduceIte, fB, f0]
          congr 1
          simp only [sliceCombTable, hwNotT, hwNotS, ↓reduceIte]
          unfold evalSliceVal
          by_cases hwu : w = u
          · subst hwu; simp [sFam, hwS]
          · have hwm := hL_chActive w hwL hwu
            simp only [hwu, ↓reduceDIte, hwm, ↓reduceDIte]
            split_ifs <;> simp [sFam, hwL, hwS]
      · have hwS : w ∉ S := fun h => hwL (hSL h)
        simp only [blend, hwS, hwL, ↓reduceIte, f0]
        congr 1
        simp only [sliceCombTable]
        split_ifs with h1 h2
        · rfl
        · rfl
        · unfold evalSliceVal
          by_cases hwu : w = u
          · subst hwu
            exact absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_singleton_self w), h1⟩) hwL
          · by_cases hwm : w ∈ chActive
            · simp only [hwu, ↓reduceDIte, hwm, ↓reduceDIte]
              split_ifs <;> simp [sFam, hwL]
            · simp [hwu, hwm]
    rw [Finset.sum_congr rfl (fun S hS => by rw [hblend_eq S hS]),
      evalNet_blend_alternating hLP f0 fA fB xFix]
    -- Show `evalNet P U_fix (diffTable f0 fA fB L) xFix = evalNet P U_fix (combTable ...) xFix`!
    unfold evalNet
    apply Finset.sum_congr rfl; intro o _
    congr 1
    by_cases hou : o u = zeroOf hsz u
    · apply Finset.prod_congr rfl; intro w _
      by_cases hwL : w ∈ L
      · simp only [diffTable, hwL, ↓reduceIte]
        have hwNotT : w ∉ Touched := (Finset.mem_sdiff.mp hwL).2
        have hwT' : w ∈ Touched' := Finset.mem_union_right _ hwL
        have hwNotS : w ∉ SExtra := Finset.disjoint_left.mp hdisjBS (hLB hwL)
        simp only [combTable, hwT', ↓reduceIte]
        by_cases hwu : w = u
        · subst hwu
          have hself : decide (w ∉ Touched) = true := decide_eq_true hwNotT
          simp only [fA, fB, f0, ↓reduceIte, hou, one_mul, sliceCombTable, hwNotT, hwNotS,
            evalSliceVal, hself, ↓reduceDIte, sFam, hwL, Finset.notMem_empty, sub_zero,
            hpaMaskU_eq]
          unfold walkFactor selfMask
          simp [hu_not_Front', Done', hou]
        · have hwm := hL_chActive w hwL hwu
          have hwNotD' : w ∉ Done' := fun h => by
            rcases Finset.mem_insert.mp h with rfl | hd
            · exact hwu rfl
            · exact hwNotT (hdone_sub_T hd)
          simp only [fA, fB, f0, hwu, ↓reduceIte, one_mul, sliceCombTable, hwNotT, hwNotS,
            evalSliceVal, ↓reduceDIte, hwm, sFam, hwL, Finset.notMem_empty]
          have hpa := hpaMaskCh_eq ⟨w, hwm⟩ o hou
          by_cases hx : (o w).val < sz w - 1
          · simp only [hx, ↓reduceDIte, sub_zero]
            have hprobe_eq : (⟨(o w).val, hx⟩ = tgtCh ⟨w, hwm⟩) ↔
                o w = probeOf w (tgtCh ⟨w, hwm⟩) := by
              constructor
              · intro h; exact Fin.ext (by simpa [probeOf] using congrArg Fin.val h)
              · intro h; exact Fin.ext (by simpa [probeOf] using congrArg Fin.val h)
            have hnotLast : o w ≠ lastOf hsz w := fun h => by
              have := congrArg Fin.val h; dsimp [lastOf] at this; omega
            rw [hpa]
            unfold walkFactor selfMask
            by_cases hwF' : w ∈ Front'
            · simp only [hwF', ↓reduceDIte, hnotLast, ↓reduceIte, tgtCh] at hprobe_eq ⊢
              by_cases hmatch : o w = probeOf w (k' ⟨w, hwF'⟩)
              · simp [hmatch, probeOf]
              · simp [mt hprobe_eq.mp hmatch, hmatch]
            · simp only [hwF', ↓reduceDIte, hwNotD', hnotLast, ↓reduceIte, tgtCh] at hprobe_eq ⊢
              have hz_eq : probeOf w ⟨0, by have := hsz w; omega⟩ = zeroOf hsz w := rfl
              rw [hz_eq] at hprobe_eq
              by_cases hmatch : o w = zeroOf hsz w
              · simp [hmatch, zeroOf]
              · simp [mt hprobe_eq.mp hmatch, hmatch]
          · simp only [hx, ↓reduceDIte, Finset.sum_const_zero, sub_zero]
            have hsum_one : ∑ x : Fin (sz w - 1),
                (if x = tgtCh ⟨w, hwm⟩ then (1 : ℝ) else 0) * paMaskCh ⟨w, hwm⟩ (fun p => o p.val) =
                paMaskCh ⟨w, hwm⟩ (fun p => o p.val) := by
              rw [Finset.sum_eq_single (tgtCh ⟨w, hwm⟩)]
              · simp
              · intro x _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hsum_one, hpa]
            have hLast : o w = lastOf hsz w := by
              apply Fin.ext; dsimp [lastOf]; have := (o w).isLt; omega
            unfold walkFactor selfMask
            by_cases hwF' : w ∈ Front'
            · have hne_p : lastOf hsz w ≠ probeOf w (k' ⟨w, hwF'⟩) := (probeOf_ne_lastOf hsz w _).symm
              simp only [hwF', ↓reduceDIte, hLast, hne_p, ↓reduceIte]; ring
            · have hne_z : lastOf hsz w ≠ zeroOf hsz w := (zeroOf_ne_lastOf hsz w).symm
              simp only [hwF', ↓reduceDIte, hwNotD', hLast, hne_z, ↓reduceIte]; ring
      · simp only [diffTable, hwL, ↓reduceIte]
        exact houtL_eq ∅ w o hwL hou
    · -- `o u ≠ zeroOf hsz u`: BOTH sides vanish at `w = u ∈ P`!
      have hL0 : ∏ w ∈ P, diffTable f0 fA fB L w o = 0 := by
        apply Finset.prod_eq_zero huP
        by_cases huL : u ∈ L
        · simp [diffTable, huL, fA, fB, f0, hou]
        · simp [diffTable, huL, f0, hou]
      have hR0 : ∏ w ∈ P, combTable G hsz Done' Front' Touched' qIgnore SExtra' fExtra' fBase.val k' w o = 0 := by
        apply Finset.prod_eq_zero huP
        have huT' : u ∈ Touched' := by
          by_cases huT : u ∈ Touched
          · exact Finset.mem_union_left _ huT
          · exact Finset.mem_union_right _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_singleton_self u), huT⟩)
        simp [combTable, huT', walkFactor, selfMask, hu_not_Front', Done', hou]
      rw [hL0, hR0]
  · -- Case `L = ∅`!
    simp only [hLne, ↓reduceIte]
    have hLempty : L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hLne
    have huT : u ∈ Touched := by
      by_contra h
      have : u ∈ L := Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_singleton_self u), h⟩
      rw [hLempty] at this; exact Finset.notMem_empty u this
    obtain ⟨c₀, hc₀B, huc₀⟩ := hu_ch
    have hc₀T : c₀ ∈ Touched := by
      by_contra h
      have : c₀ ∈ L := Finset.mem_sdiff.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hc₀B, huc₀⟩), h⟩
      rw [hLempty] at this; exact Finset.notMem_empty c₀ this
    rw [lastTermEvalNet_eq_zero_of_child_touched G hsz (hBP hc₀B) hc₀T huc₀ huq, sub_zero,
      sliceEvalNet_eq_evalNet G hsz huP]
    unfold evalNet
    apply Finset.sum_congr rfl; intro o _
    congr 1
    by_cases hou : o u = zeroOf hsz u
    · apply Finset.prod_congr rfl; intro w _
      exact houtL_eq ∅ w o (by simp [hLempty]) hou
    · have hL0 : ∏ w ∈ P,
          (if w = u then (if o u = zeroOf hsz u then (1 : ℝ) else 0) else 1) *
            sliceCombTable G hsz Done Front Touched qIgnore SExtra u chActive fExtra fBase.val k_rest
              (sFam ∅) w o = 0 := by
        apply Finset.prod_eq_zero huP; simp [hou]
      have hR0 : ∏ w ∈ P, combTable G hsz Done' Front' Touched' qIgnore SExtra' fExtra' fBase.val k' w o = 0 := by
        apply Finset.prod_eq_zero huP
        have huT' : u ∈ Touched' := Finset.mem_union_left _ huT
        simp [combTable, huT', walkFactor, selfMask, hu_not_Front', Done', hou]
      rw [hL0, hR0]

/-- Combinatorial invariant preservation for `nextDone / nextFront / nextTouched`. -/
private lemma walkInv_comb_step {G : SemiMarkovianGraph V U}
    {v : V} {X_E B Done Front Touched : Finset V} {u : V}
    (hdone_sub : Done ⊆ B \ X_E)
    (hfront_sub : Front ⊆ B \ X_E)
    (hdisj_DF : Disjoint Done Front)
    (htouched_sub : Touched ⊆ B)
    (hv_mem_T : v ∈ Touched)
    (hdone_sub_T : Done ⊆ Touched)
    (hv_cov : v ∈ B \ X_E → v ∈ Done ∪ Front)
    (htouched_cov : ∀ w ∈ Touched, w ∈ B \ X_E → w ∈ Done ∪ Front)
    (hcov_pa : ∀ c ∈ Touched, ∀ p ∈ B \ X_E, G.dir p c → p ∈ Done ∪ Front)
    (hcov_ch : ∀ x ∈ Done, ∀ c ∈ B, G.dir x c → c ∈ Touched ∧ (c ∈ B \ X_E → c ∈ Done ∪ Front))
    (hfront_link : ∀ z ∈ Front, z ∈ Touched ∨ ∃ c ∈ Touched, G.dir z c)
    (huF : u ∈ Front) :
    let Done' := nextDone Done u
    let Front' := nextFront G X_E B Done Front Touched u
    let Touched' := nextTouched G B Touched u
    Done' ⊆ B \ X_E ∧ Front' ⊆ B \ X_E ∧ Disjoint Done' Front' ∧
    Touched' ⊆ B ∧ v ∈ Touched' ∧ Done' ⊆ Touched' ∧
    (v ∈ B \ X_E → v ∈ Done' ∪ Front') ∧
    (∀ w ∈ Touched', w ∈ B \ X_E → w ∈ Done' ∪ Front') ∧
    (∀ c ∈ Touched', ∀ p ∈ B \ X_E, G.dir p c → p ∈ Done' ∪ Front') ∧
    (∀ x ∈ Done', ∀ c ∈ B, G.dir x c → c ∈ Touched' ∧ (c ∈ B \ X_E → c ∈ Done' ∪ Front')) ∧
    (∀ z ∈ Front', z ∈ Touched' ∨ ∃ c ∈ Touched', G.dir z c) := by
  intro Done' Front' Touched'
  have huW : u ∈ B \ X_E := hfront_sub huF
  have huB : u ∈ B := (Finset.mem_sdiff.mp huW).1
  have hDF_sub : Done ∪ Front ⊆ Done' ∪ Front' := by
    intro w hw
    rcases Finset.mem_union.mp hw with hd | hf
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hd)
    · by_cases hwu : w = u
      · exact Finset.mem_union_left _ (hwu ▸ Finset.mem_insert_self u Done)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwu, hf⟩))
  have hLB : nextL G B Touched u ⊆ B := by
    intro w hw
    rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hw).1 with h1 | h2
    · exact Finset.mem_singleton.mp h1 ▸ huB
    · exact (Finset.mem_filter.mp h2).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.insert_subset huW hdone_sub
  · intro z hz
    rcases Finset.mem_union.mp hz with h1 | h2
    · exact hfront_sub (Finset.mem_of_mem_erase h1)
    · rcases Finset.mem_union.mp (Finset.mem_sdiff.mp h2).1 with ha | hb
      · obtain ⟨_, _, hc⟩ := Finset.mem_biUnion.mp ha
        exact (Finset.mem_filter.mp hc).1
      · exact (Finset.mem_filter.mp hb).1
  · rw [Finset.disjoint_left]; intro z hzD' hzF'
    rcases Finset.mem_union.mp hzF' with h1 | h2
    · rcases Finset.mem_insert.mp hzD' with rfl | hd
      · exact Finset.notMem_erase z Front h1
      · exact Finset.disjoint_left.mp hdisj_DF hd (Finset.mem_of_mem_erase h1)
    · exact (Finset.mem_sdiff.mp h2).2 hzD'
  · exact Finset.union_subset htouched_sub hLB
  · exact Finset.mem_union_left _ hv_mem_T
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hd
    · by_cases huT : w ∈ Touched
      · exact Finset.mem_union_left _ huT
      · exact Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_singleton_self w), huT⟩)
    · exact Finset.mem_union_left _ (hdone_sub_T hd)
  · exact fun hvW => hDF_sub (hv_cov hvW)
  · intro w hwT' hwW
    rcases Finset.mem_union.mp hwT' with hwT | hwL
    · exact hDF_sub (htouched_cov w hwT hwW)
    · rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hwL).1 with h1 | h2
      · rw [Finset.mem_singleton.mp h1]
        exact Finset.mem_union_left _ (Finset.mem_insert_self u Done)
      · by_cases hwD' : w ∈ Done'
        · exact Finset.mem_union_left _ hwD'
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hwW, (Finset.mem_filter.mp h2).2⟩), hwD'⟩))
  · intro c hcT' p hpW hpc
    rcases Finset.mem_union.mp hcT' with hcT | hcL
    · exact hDF_sub (hcov_pa c hcT p hpW hpc)
    · by_cases hpD' : p ∈ Done'
      · exact Finset.mem_union_left _ hpD'
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨c, hcL, Finset.mem_filter.mpr ⟨hpW, hpc⟩⟩), hpD'⟩))
  · intro x hxD' c hcB hxc
    rcases Finset.mem_insert.mp hxD' with rfl | hd
    · constructor
      · by_cases hcT : c ∈ Touched
        · exact Finset.mem_union_left _ hcT
        · exact Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hcB, hxc⟩), hcT⟩)
      · intro hcW
        by_cases hcD' : c ∈ Done'
        · exact Finset.mem_union_left _ hcD'
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hcW, hxc⟩), hcD'⟩))
    · obtain ⟨hcT, hcW⟩ := hcov_ch x hd c hcB hxc
      exact ⟨Finset.mem_union_left _ hcT, fun h => hDF_sub (hcW h)⟩
  · intro z hzF'
    rcases Finset.mem_union.mp hzF' with h1 | h2
    · rcases hfront_link z (Finset.mem_of_mem_erase h1) with hT | ⟨c, hcT, hzc⟩
      · exact Or.inl (Finset.mem_union_left _ hT)
      · exact Or.inr ⟨c, Finset.mem_union_left _ hcT, hzc⟩
    · rcases Finset.mem_union.mp (Finset.mem_sdiff.mp h2).1 with ha | hb
      · obtain ⟨c, hcL, hzc⟩ := Finset.mem_biUnion.mp ha
        exact Or.inr ⟨c, Finset.mem_union_right _ hcL, (Finset.mem_filter.mp hzc).2⟩
      · obtain ⟨hzW, huz⟩ := Finset.mem_filter.mp hb
        have hzB : z ∈ B := (Finset.mem_sdiff.mp hzW).1
        by_cases hzT : z ∈ Touched
        · exact Or.inl (Finset.mem_union_left _ hzT)
        · exact Or.inl (Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzB, huz⟩), hzT⟩))

/-- **Standard Walk Step (`step_walk`):** pops ANY `u ∈ Front \ X_T` and advances `WalkInv`! -/
theorem step_walk {G : SemiMarkovianGraph V U} {sz : V → ℕ} {hsz : ∀ w, 2 ≤ sz w}
    {v : V} {X_E P_E X_T P_T B qIgnore SExtra : Finset V}
    {fExtra : V → ObsAssign (finDom sz hsz) → ℝ}
    {Done Front Touched : Finset V} {u : V}
    (hBPE : B ⊆ P_E) (hBPT : B ⊆ P_T) (hu_ch : ∃ c₀ ∈ B, G.dir u c₀)
    (hInv : WalkInv G hsz v X_E P_E X_T P_T B qIgnore SExtra fExtra Done Front Touched)
    (huF : u ∈ Front) (huXT : u ∉ X_T) (huq : u ∉ qIgnore)
    (hsz_u : Fintype.card (RowAssign (finDom sz hsz) (X_E ∪ (Finset.univ \ P_E))) + 2 ≤ sz u)
    (hdisjBS : Disjoint B SExtra)
    (hExtra_u : ∀ w ∈ SExtra, ∀ o x, fExtra w (Function.update o u x) = fExtra w o) :
    WalkInv G hsz v X_E P_E X_T P_T B qIgnore SExtra fExtra
      (nextDone Done u) (nextFront G X_E B Done Front Touched u) (nextTouched G B Touched u) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    walkInv_comb_step hInv.done_sub hInv.front_sub hInv.disj_DF hInv.touched_sub hInv.v_mem_T
      hInv.done_sub_T hInv.v_cov hInv.touched_cov hInv.cov_pa hInv.cov_ch hInv.front_link huF
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, fun fBase => ?_⟩
  have hdisjTS : Disjoint Touched SExtra := Disjoint.mono_left hInv.touched_sub hdisjBS
  obtain ⟨α, hα⟩ := polynomize_step_at_u hBPE hBPT hInv huF huXT huq hsz_u hdisjTS hExtra_u fBase
  refine ⟨α, fun k' => ?_⟩
  obtain ⟨sFam, hsFam⟩ := eval_step_slice_eq hsz hu_ch hInv.front_sub hInv.touched_sub
    hInv.done_sub_T hInv.touched_cov hInv.cov_pa huF huq hdisjBS fBase k' ∅ (fun _ _ => 0)
    (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)
  have hS_eq : SExtra ∪ ∅ = SExtra := Finset.union_empty SExtra
  have hf_eq : (fun w o => if w ∈ (∅ : Finset V) then (0 : ℝ) else fExtra w o) = fExtra := by
    funext w o; simp
  rw [hS_eq, hf_eq] at hsFam
  rw [← hsFam P_T (X_T ∪ (Finset.univ \ P_T)) hBPT (obsZero hsz)]
  simp_rw [← hsFam P_E (X_E ∪ (Finset.univ \ P_E)) hBPE]
  let k_rest : ∀ z : Front.erase u, Fin (sz z.val - 1) :=
    fun z => k' ⟨z.val, Finset.mem_union_left _ z.2⟩
  split_ifs with hLne
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro S _
    rw [hα k_rest (sFam S), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _; ring
  · exact hα k_rest (sFam ∅)

/-! ### Part 7: Parameterized Multi-Entry Walk (`WalkInvMulti`) for Universal (O4) -/

/-- Parameterized `fExtra` table assigning `fEnt w (z w)` to every `w ∈ SExtra`. -/
noncomputable def fExtraOf {sz : V → ℕ} (hsz : ∀ w, 2 ≤ sz w)
    (fEnt : V → Bool → ObsAssign (finDom sz hsz) → ℝ)
    (SExtra : Finset V) (z : SExtra → Bool) : V → ObsAssign (finDom sz hsz) → ℝ :=
  fun w o => if hw : w ∈ SExtra then fEnt w (z ⟨w, hw⟩) o else 0

/-- **Multi-Entry Parameterized Walk Invariant (`WalkInvMulti`):**
Tracks the clamping walk across `B` while simultaneously promoting every external child
`a ∈ A_ent` of popped `u ∈ Done` into `SExtra`, maintaining ONE uniform row-span vector `α`
across ALL `(k : Front → ..., z : SExtra → Bool)`! -/
structure WalkInvMulti (G : SemiMarkovianGraph V U) {sz : V → ℕ} (hsz : ∀ w, 2 ≤ sz w)
    (v : V) (X_E P_E X_T P_T B A_ent : Finset V)
    (fEnt : V → Bool → ObsAssign (finDom sz hsz) → ℝ)
    (Done Front Touched SExtra : Finset V) : Prop where
  done_sub : Done ⊆ B \ X_E
  front_sub : Front ⊆ B \ X_E
  disj_DF : Disjoint Done Front
  touched_sub : Touched ⊆ B
  v_mem_T : v ∈ Touched
  done_sub_T : Done ⊆ Touched
  v_cov : v ∈ B \ X_E → v ∈ Done ∪ Front
  touched_cov : ∀ w ∈ Touched, w ∈ B \ X_E → w ∈ Done ∪ Front
  cov_pa : ∀ c ∈ Touched, ∀ p ∈ B \ X_E, G.dir p c → p ∈ Done ∪ Front
  cov_ch : ∀ x ∈ Done, ∀ c ∈ B, G.dir x c → c ∈ Touched ∧ (c ∈ B \ X_E → c ∈ Done ∪ Front)
  front_link : ∀ z ∈ Front, z ∈ Touched ∨ ∃ c ∈ Touched, G.dir z c
  sExtra_sub : SExtra ⊆ A_ent
  sExtra_cov : ∀ a ∈ A_ent, (∃ w ∈ Done, G.dir w a) → a ∈ SExtra
  span : ∀ fBase : StochTable G (finDom sz hsz),
    ∃ α : RowAssign (finDom sz hsz) (X_E ∪ (Finset.univ \ P_E)) → ℝ,
      ∀ (k : ∀ w : Front, Fin (sz w.val - 1)) (z : SExtra → Bool),
        evalNet P_T (X_T ∪ (Finset.univ \ P_T))
          (combTable G hsz Done Front Touched ∅ SExtra (fExtraOf hsz fEnt SExtra z) fBase.val k)
          (obsZero hsz) =
        ∑ r : RowAssign (finDom sz hsz) (X_E ∪ (Finset.univ \ P_E)),
          α r * evalNet P_E (X_E ∪ (Finset.univ \ P_E))
            (combTable G hsz Done Front Touched ∅ SExtra (fExtraOf hsz fEnt SExtra z) fBase.val k)
            (extRow (obsZero hsz) r)

/-- When `Front = ∅` under `WalkInvMulti`, `Done = B \ X_E`, `Touched = B`, and `SExtra = A_ent`! -/
lemma WalkInvMulti.covers_all {G : SemiMarkovianGraph V U} {sz : V → ℕ} {hsz : ∀ w, 2 ≤ sz w}
    {v : V} {X_E P_E X_T P_T B A_ent Done Touched SExtra : Finset V}
    {fEnt : V → Bool → ObsAssign (finDom sz hsz) → ℝ}
    (hB : B = r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v)
    (hA_cov : ∀ a ∈ A_ent, ∃ w ∈ B \ X_E, G.dir w a)
    (hInv : WalkInvMulti G hsz v X_E P_E X_T P_T B A_ent fEnt Done ∅ Touched SExtra) :
    Done = B \ X_E ∧ Touched = B ∧ SExtra = A_ent := by
  have h12 : Done = B \ X_E ∧ Touched = B := by
    have hvB : v ∈ B := hInv.touched_sub hInv.v_mem_T
    have hstep : ∀ w ∈ B, w ∈ Touched ∧ (w ∈ B \ X_E → w ∈ Done) := by
      intro w hwB
      have hwB' : w ∈ r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v := hB ▸ hwB
      have hpath := ((mem_r4Comp_iff G).mp hwB').2
      have hind : ∀ z, Relation.ReflTransGen (r4Adj G (X_E ∩ P_T) (P_E ∩ P_T)) v z →
          z ∈ B → z ∈ Touched ∧ (z ∈ B \ X_E → z ∈ Done) := by
        intro z hp; induction hp with
        | refl =>
          intro _
          exact ⟨hInv.v_mem_T, fun hvW => by simpa using hInv.v_cov hvW⟩
        | @tail a b hva hab ih =>
          intro hbB
          have haB : a ∈ B := hB.symm ▸ (mem_r4Comp_iff G).mpr
            ⟨by rcases hab with h | h; exact h.1; exact h.2.1, hva⟩
          obtain ⟨haT, haD⟩ := ih haB
          rcases hab with ⟨_, _, haNot, hdir⟩ | ⟨_, _, hbNot, hdir⟩
          · have haW : a ∈ B \ X_E := Finset.mem_sdiff.mpr ⟨haB, fun h => haNot
              (Finset.mem_inter.mpr ⟨h, (Finset.mem_inter.mp (r4Comp_subset G _ _ _ (hB ▸ haB))).2⟩)⟩
            obtain ⟨hbT, hbW⟩ := hInv.cov_ch a (haD haW) b hbB hdir
            exact ⟨hbT, fun h => by simpa using hbW h⟩
          · have hbW : b ∈ B \ X_E := Finset.mem_sdiff.mpr ⟨hbB, fun h => hbNot
              (Finset.mem_inter.mpr ⟨h, (Finset.mem_inter.mp (r4Comp_subset G _ _ _ (hB ▸ hbB))).2⟩)⟩
            have hbD : b ∈ Done := by simpa using hInv.cov_pa a haT b hbW hdir
            exact ⟨hInv.done_sub_T hbD, fun _ => hbD⟩
      exact hind w hpath hwB
    refine ⟨Finset.Subset.antisymm hInv.done_sub (fun w hw => (hstep w (Finset.mem_sdiff.mp hw).1).2 hw),
      Finset.Subset.antisymm hInv.touched_sub (fun w hw => (hstep w hw).1)⟩
  refine ⟨h12.1, h12.2, Finset.Subset.antisymm hInv.sExtra_sub (fun a ha => ?_)⟩
  obtain ⟨w, hwW, hwa⟩ := hA_cov a ha
  exact hInv.sExtra_cov a ha ⟨w, h12.1.symm ▸ hwW, hwa⟩

/-- Initialize `WalkInvMulti` at `Done = ∅, Touched = {v}, SExtra = ∅` from `PGIdentifiable`! -/
theorem init_walk_multi [IsEmpty U] {G : SemiMarkovianGraph V U} {sz : V → ℕ} {hsz : ∀ w, 2 ≤ sz w}
    {v : V} {X_E P_E X_T P_T B A_ent : Finset V}
    (fEnt : V → Bool → ObsAssign (finDom sz hsz) → ℝ)
    (hvE : v ∈ P_E) (hvT : v ∈ P_T) (hvB : v ∈ B)
    (hid : PGIdentifiable G (insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V)))
      X_T (Finset.univ \ P_T)) :
    let Front₀ : Finset V := (if v ∈ B \ X_E then {v} else ∅) ∪
      (B \ X_E).filter (fun p => G.dir p v)
    WalkInvMulti G hsz v X_E P_E X_T P_T B A_ent fEnt ∅ Front₀ {v} ∅ := by
  intro Front₀
  have h0 := init_walk (sz := sz) (hsz := hsz) (qIgnore := ∅) hvE hvT hvB hid
  refine ⟨h0.done_sub, h0.front_sub, h0.disj_DF, h0.touched_sub, h0.v_mem_T, h0.done_sub_T,
    h0.v_cov, h0.touched_cov, h0.cov_pa, h0.cov_ch, h0.front_link,
    Finset.empty_subset _, by rintro a _ ⟨w, hw, _⟩; exact absurd hw (Finset.notMem_empty w),
    fun fBase => ?_⟩
  obtain ⟨α, hα⟩ := h0.span fBase
  refine ⟨α, fun k z => ?_⟩
  have hfeq : fExtraOf hsz fEnt ∅ z = (fun _ _ => 0) := by
    funext w o; simp [fExtraOf]
  rw [hfeq]; exact hα k

/-- Multi-entry node polynomization: returns ONE `α` holding simultaneously for ALL
`(k_rest, z : SExtra → Bool)` and ALL slice vectors `s`! -/
private theorem polynomize_step_at_u_multi {G : SemiMarkovianGraph V U} {sz : V → ℕ}
    {hsz : ∀ w, 2 ≤ sz w}
    {v : V} {X_E P_E X_T P_T B A_ent Done Front Touched SExtra : Finset V} {u : V}
    {fEnt : V → Bool → ObsAssign (finDom sz hsz) → ℝ}
    (hBPE : B ⊆ P_E) (hBPT : B ⊆ P_T)
    (hInv : WalkInvMulti G hsz v X_E P_E X_T P_T B A_ent fEnt Done Front Touched SExtra)
    (huF : u ∈ Front) (huXT : u ∉ X_T)
    (hsz_u : Fintype.card (RowAssign (finDom sz hsz) (X_E ∪ (Finset.univ \ P_E))) + 2 ≤ sz u)
    (hdisjBA : Disjoint B A_ent)
    (hfEnt_indep : ∀ a ∈ A_ent, ∀ b, ∀ w ∈ B, ∀ o x,
      fEnt a b (Function.update o w x) = fEnt a b o)
    (fBase : StochTable G (finDom sz hsz)) :
    let chActive := (Finset.univ.filter (fun w => G.dir u w)) \ (Touched ∪ SExtra)
    ∃ α : RowAssign (finDom sz hsz) (X_E ∪ (Finset.univ \ P_E)) → ℝ,
      ∀ (k_rest : ∀ z : Front.erase u, Fin (sz z.val - 1)) (z : SExtra → Bool)
        (s : SliceIdx G sz u (decide (u ∉ Touched)) chActive → ℝ),
        sliceEvalNet G hsz P_T (X_T ∪ (Finset.univ \ P_T)) Done Front Touched ∅ SExtra
          u chActive (fExtraOf hsz fEnt SExtra z) fBase.val k_rest (obsZero hsz) s -
        lastTermEvalNet G hsz P_T (X_T ∪ (Finset.univ \ P_T)) Done Front Touched ∅ SExtra
          u (fExtraOf hsz fEnt SExtra z) fBase.val k_rest (obsZero hsz) =
        ∑ r : RowAssign (finDom sz hsz) (X_E ∪ (Finset.univ \ P_E)),
          α r *
            (sliceEvalNet G hsz P_E (X_E ∪ (Finset.univ \ P_E)) Done Front Touched ∅ SExtra
              u chActive (fExtraOf hsz fEnt SExtra z) fBase.val k_rest (extRow (obsZero hsz) r) s -
            lastTermEvalNet G hsz P_E (X_E ∪ (Finset.univ \ P_E)) Done Front Touched ∅ SExtra
              u (fExtraOf hsz fEnt SExtra z) fBase.val k_rest (extRow (obsZero hsz) r)) := by
  intro chActive
  have huW : u ∈ B \ X_E := hInv.front_sub huF
  have huB : u ∈ B := (Finset.mem_sdiff.mp huW).1
  have huXE : u ∉ X_E := (Finset.mem_sdiff.mp huW).2
  have huPE : u ∈ P_E := hBPE huB
  have huPT : u ∈ P_T := hBPT huB
  have huUE : u ∉ X_E ∪ (Finset.univ \ P_E) := by simp [huXE, huPE]
  have huUT : u ∉ X_T ∪ (Finset.univ \ P_T) := by simp [huXT, huPT]
  have huq : u ∉ (∅ : Finset V) := Finset.notMem_empty u
  have hTPE : Touched ⊆ P_E := hInv.touched_sub.trans hBPE
  have hTPT : Touched ⊆ P_T := hInv.touched_sub.trans hBPT
  have hdisjTS : Disjoint Touched SExtra :=
    Disjoint.mono hInv.touched_sub hInv.sExtra_sub hdisjBA
  have hch : ∀ w ∈ chActive, G.dir u w := fun w hw => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
  set RowE := RowAssign (finDom sz hsz) (X_E ∪ (Finset.univ \ P_E))
  let K := (∀ w : Front.erase u, Fin (sz w.val - 1)) × (SExtra → Bool)
  let G_fn := fun (kz : K) (s : SliceIdx G sz u (decide (u ∉ Touched)) chActive → ℝ) =>
    sliceEvalNet G hsz P_T (X_T ∪ (Finset.univ \ P_T)) Done Front Touched ∅ SExtra
      u chActive (fExtraOf hsz fEnt SExtra kz.2) fBase.val kz.1 (obsZero hsz) s -
    lastTermEvalNet G hsz P_T (X_T ∪ (Finset.univ \ P_T)) Done Front Touched ∅ SExtra
      u (fExtraOf hsz fEnt SExtra kz.2) fBase.val kz.1 (obsZero hsz)
  let H_fn := fun (r : RowE) (kz : K) (s : SliceIdx G sz u (decide (u ∉ Touched)) chActive → ℝ) =>
    sliceEvalNet G hsz P_E (X_E ∪ (Finset.univ \ P_E)) Done Front Touched ∅ SExtra
      u chActive (fExtraOf hsz fEnt SExtra kz.2) fBase.val kz.1 (extRow (obsZero hsz) r) s -
    lastTermEvalNet G hsz P_E (X_E ∪ (Finset.univ \ P_E)) Done Front Touched ∅ SExtra
      u (fExtraOf hsz fEnt SExtra kz.2) fBase.val kz.1 (extRow (obsZero hsz) r)
  obtain ⟨α, hα⟩ := polynomize_at_node (sliceBoxHi sz) (sliceBoxHi_pos sz) G_fn H_fn
    (fun kz => isPolyIn_sub (sliceEvalNet_isPolyIn G hsz _ _ _ _ _ _ _ _ _ _ _ _ _) (isPolyIn_const _))
    (fun r kz => isPolyIn_sub (sliceEvalNet_isPolyIn G hsz _ _ _ _ _ _ _ _ _ _ _ _ _) (isPolyIn_const _))
    (by
      intro c hc
      let cPad : Fin (sz u - 1) → SliceIdx G sz u (decide (u ∉ Touched)) chActive → ℝ :=
        fun j i => if hj : j.val < Fintype.card RowE + 1 then c ⟨j.val, hj⟩ i else sliceBoxHi sz / 2
      have hcPad : ∀ j i, 0 < cPad j i ∧ cPad j i < sliceBoxHi sz := by
        intro j i; dsimp only [cPad]; split_ifs with hj
        · exact hc ⟨j.val, hj⟩ i
        · have hpos := sliceBoxHi_pos sz; constructor <;> linarith
      let fPat := patchMultiSlice G fBase u (decide (u ∉ Touched)) chActive hch cPad hcPad
      obtain ⟨α, hα⟩ := hInv.span fPat
      refine ⟨α, fun i kz => ?_⟩
      have hcard_eq : Fintype.card RowE =
          Fintype.card (RowAssign (finDom sz hsz) (X_E ∪ (Finset.univ \ P_E))) := rfl
      have hi : i.val < Fintype.card RowE + 1 := i.isLt
      let j : Fin (sz u - 1) := ⟨i.val, by omega⟩
      have hc_eq : cPad j = c i := by
        funext x; dsimp only [cPad, j]; rw [dif_pos hi]
      have hExtra_u : ∀ w ∈ SExtra, ∀ o x,
          fExtraOf hsz fEnt SExtra kz.2 w (Function.update o u x) = fExtraOf hsz fEnt SExtra kz.2 w o := by
        intro w hw o x
        simp only [fExtraOf, hw, ↓reduceDIte]
        exact hfEnt_indep w (hInv.sExtra_sub hw) _ u huB o x
      have hsp := hα (extendFront kz.1 j) kz.2
      have hL := evalNet_patchMultiSlice_eq_sub G hsz huF huPT huUT huq hTPT hInv.disj_DF
        (hInv.front_link u huF) hdisjTS (fExtraOf hsz fEnt SExtra kz.2) hExtra_u fBase cPad hcPad kz.1 j (obsZero hsz)
      rw [hL, hc_eq] at hsp
      dsimp only [G_fn, H_fn]
      rw [hsp]
      apply Finset.sum_congr rfl; intro r _
      congr 1
      have hR := evalNet_patchMultiSlice_eq_sub G hsz huF huPE huUE huq hTPE hInv.disj_DF
        (hInv.front_link u huF) hdisjTS (fExtraOf hsz fEnt SExtra kz.2) hExtra_u fBase cPad hcPad kz.1 j (extRow (obsZero hsz) r)
      rw [hR, hc_eq])
  exact ⟨α, fun k_rest z s => hα (k_rest, z) s⟩

/-- **Multi-Entry Walk Step (`step_walk_multi`):** pops `u ∈ Front \ X_T` and promotes all new
entry children `A_u := (A_ent \ SExtra).filter (G.dir u ·)` into `SExtra ∪ A_u`! -/
theorem step_walk_multi {G : SemiMarkovianGraph V U} {sz : V → ℕ} {hsz : ∀ w, 2 ≤ sz w}
    {v : V} {X_E P_E X_T P_T B A_ent Done Front Touched SExtra : Finset V} {u : V}
    {fEnt : V → Bool → ObsAssign (finDom sz hsz) → ℝ}
    (hBPE : B ⊆ P_E) (hBPT : B ⊆ P_T) (hancB : G.ancIn B (B ∩ X_E) = B)
    (hInv : WalkInvMulti G hsz v X_E P_E X_T P_T B A_ent fEnt Done Front Touched SExtra)
    (huF : u ∈ Front) (huXT : u ∉ X_T)
    (hsz_u : Fintype.card (RowAssign (finDom sz hsz) (X_E ∪ (Finset.univ \ P_E))) + 2 ≤ sz u)
    (hdisjBA : Disjoint B A_ent)
    (hfEnt_local : ∀ a ∈ A_ent, ∀ b, ∀ o₁ o₂ : ObsAssign (finDom sz hsz),
      o₁ a = o₂ a → (∀ p, G.dir p a → p ∉ B → o₁ p = o₂ p) → fEnt a b o₁ = fEnt a b o₂)
    (hfEnt_sum : ∀ a ∈ A_ent, ∀ b, ∀ o : ObsAssign (finDom sz hsz),
      ∑ x : Fin (sz a), fEnt a b (Function.update o a x) = 1) :
    let A_u := (A_ent \ SExtra).filter (fun a => G.dir u a)
    WalkInvMulti G hsz v X_E P_E X_T P_T B A_ent fEnt
      (nextDone Done u) (nextFront G X_E B Done Front Touched u) (nextTouched G B Touched u)
      (SExtra ∪ A_u) := by
  intro A_u
  have huW : u ∈ B \ X_E := hInv.front_sub huF
  have huB : u ∈ B := (Finset.mem_sdiff.mp huW).1
  have hdisjBS : Disjoint B SExtra := Disjoint.mono_right hInv.sExtra_sub hdisjBA
  have hfEnt_indep : ∀ a ∈ A_ent, ∀ b, ∀ w ∈ B, ∀ o x,
      fEnt a b (Function.update o w x) = fEnt a b o := by
    intro a ha b w hwB o x
    have haw : a ≠ w := fun e => Finset.disjoint_left.mp hdisjBA hwB (e ▸ ha)
    refine hfEnt_local a ha b _ _ (Function.update_of_ne haw _ _) (fun p _ hpB => ?_)
    exact Function.update_of_ne (fun (e : p = w) => hpB (e ▸ hwB)) _ _
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    walkInv_comb_step hInv.done_sub hInv.front_sub hInv.disj_DF hInv.touched_sub hInv.v_mem_T
      hInv.done_sub_T hInv.v_cov hInv.touched_cov hInv.cov_pa hInv.cov_ch hInv.front_link huF
  have hsExtra_sub' : SExtra ∪ A_u ⊆ A_ent :=
    Finset.union_subset hInv.sExtra_sub (fun a ha => (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1)
  have hsExtra_cov' : ∀ a ∈ A_ent, (∃ w ∈ nextDone Done u, G.dir w a) → a ∈ SExtra ∪ A_u := by
    rintro a ha ⟨w, hw, hwa⟩
    rcases Finset.mem_insert.mp hw with rfl | hd
    · by_cases haS : a ∈ SExtra
      · exact Finset.mem_union_left _ haS
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha, haS⟩, hwa⟩)
    · exact Finset.mem_union_left _ (hInv.sExtra_cov a ha ⟨w, hd, hwa⟩)
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hsExtra_sub', hsExtra_cov', fun fBase => ?_⟩
  obtain ⟨α, hα⟩ := polynomize_step_at_u_multi hBPE hBPT hInv huF huXT hsz_u hdisjBA hfEnt_indep fBase
  refine ⟨α, fun k' z' => ?_⟩
  let z_old : SExtra → Bool := fun a => z' ⟨a.val, Finset.mem_union_left _ a.2⟩
  let fNew : V → ObsAssign (finDom sz hsz) → ℝ := fExtraOf hsz fEnt (SExtra ∪ A_u) z'
  have hAu_spec : ∀ a ∈ A_u, G.dir u a ∧ a ∉ B ∧ a ∉ SExtra := by
    intro a ha
    obtain ⟨haDiff, hdir⟩ := Finset.mem_filter.mp ha
    obtain ⟨haA, haNotS⟩ := Finset.mem_sdiff.mp haDiff
    exact ⟨hdir, fun h => Finset.disjoint_left.mp hdisjBA h haA, haNotS⟩
  have hfNew_local : ∀ a ∈ A_u, ∀ o₁ o₂ : ObsAssign (finDom sz hsz),
      o₁ a = o₂ a → (∀ p, G.dir p a → p ≠ u → o₁ p = o₂ p) → fNew a o₁ = fNew a o₂ := by
    intro a ha o₁ o₂ h1' h2'
    have haS' : a ∈ SExtra ∪ A_u := Finset.mem_union_right _ ha
    have haA : a ∈ A_ent := hsExtra_sub' haS'
    simp only [fNew, fExtraOf, haS', ↓reduceDIte]
    exact hfEnt_local a haA _ o₁ o₂ h1' (fun p hpa hpB => h2' p hpa (fun e => hpB (e ▸ huB)))
  have hfNew_sum : ∀ a ∈ A_u, ∀ o : ObsAssign (finDom sz hsz),
      ∑ x : Fin (sz a), fNew a (Function.update o a x) = 1 := by
    intro a ha o
    have haS' : a ∈ SExtra ∪ A_u := Finset.mem_union_right _ ha
    have haA : a ∈ A_ent := hsExtra_sub' haS'
    simp only [fNew, fExtraOf, haS', ↓reduceDIte]
    exact hfEnt_sum a haA _ o
  have hu_ch : ∃ c₀ ∈ B, G.dir u c₀ :=
    exists_child_of_mem_ancIn_not_mem G (hancB.symm ▸ huB)
      (fun h => (Finset.mem_sdiff.mp huW).2 (Finset.mem_inter.mp h).2)
  obtain ⟨sFam, hsFam⟩ := eval_step_slice_eq hsz hu_ch hInv.front_sub hInv.touched_sub
    hInv.done_sub_T hInv.touched_cov hInv.cov_pa huF (Finset.notMem_empty u) hdisjBS fBase k'
    A_u fNew hAu_spec hfNew_local hfNew_sum
  have hf_match : (fun w o => if w ∈ A_u then fNew w o else fExtraOf hsz fEnt SExtra z_old w o) =
      fExtraOf hsz fEnt (SExtra ∪ A_u) z' := by
    funext w o
    by_cases hwA : w ∈ A_u
    · simp [hwA, fNew]
    · simp only [hwA, ↓reduceIte, fExtraOf]
      by_cases hwS : w ∈ SExtra
      · have hwS' : w ∈ SExtra ∪ A_u := Finset.mem_union_left _ hwS
        simp [hwS, hwS', z_old]
      · have hwS' : w ∉ SExtra ∪ A_u := by simp [hwS, hwA]
        simp [hwS, hwS']
  rw [hf_match] at hsFam
  rw [← hsFam P_T (X_T ∪ (Finset.univ \ P_T)) hBPT (obsZero hsz)]
  simp_rw [← hsFam P_E (X_E ∪ (Finset.univ \ P_E)) hBPE]
  let k_rest : ∀ z : Front.erase u, Fin (sz z.val - 1) :=
    fun z => k' ⟨z.val, Finset.mem_union_left _ z.2⟩
  split_ifs with hLne
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro S _
    rw [hα k_rest z_old (sFam S), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _; ring
  · exact hα k_rest z_old (sFam ∅)

/-- **Full Multi-Entry Walk Driver (`walk_multi_to_full`):**
When `W_B := B \ X_E` is disjoint from `X_T` (`¬(O1)`), walks all the way to `Front = ∅`,
reaching `Done = B \ X_E`, `Touched = B`, `SExtra = A_ent`, with ONE uniform `α` across
ALL `z : A_ent → Bool`! -/
theorem walk_multi_to_full {G : SemiMarkovianGraph V U} {sz : V → ℕ} {hsz : ∀ w, 2 ≤ sz w}
    {v : V} {X_E P_E X_T P_T B A_ent : Finset V}
    {fEnt : V → Bool → ObsAssign (finDom sz hsz) → ℝ}
    (hB : B = r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v)
    (hBPE : B ⊆ P_E) (hBPT : B ⊆ P_T) (hancB : G.ancIn B (B ∩ X_E) = B)
    (hWB_disj_XT : ∀ w ∈ B \ X_E, w ∉ X_T)
    (hsz_W : ∀ u ∈ B \ X_E,
      Fintype.card (RowAssign (finDom sz hsz) (X_E ∪ (Finset.univ \ P_E))) + 2 ≤ sz u)
    (hdisjBA : Disjoint B A_ent)
    (hA_cov : ∀ a ∈ A_ent, ∃ w ∈ B \ X_E, G.dir w a)
    (hfEnt_local : ∀ a ∈ A_ent, ∀ b, ∀ o₁ o₂ : ObsAssign (finDom sz hsz),
      o₁ a = o₂ a → (∀ p, G.dir p a → p ∉ B → o₁ p = o₂ p) → fEnt a b o₁ = fEnt a b o₂)
    (hfEnt_sum : ∀ a ∈ A_ent, ∀ b, ∀ o : ObsAssign (finDom sz hsz),
      ∑ x : Fin (sz a), fEnt a b (Function.update o a x) = 1)
    {Done₀ Front₀ Touched₀ SExtra₀ : Finset V}
    (hInv₀ : WalkInvMulti G hsz v X_E P_E X_T P_T B A_ent fEnt Done₀ Front₀ Touched₀ SExtra₀) :
    WalkInvMulti G hsz v X_E P_E X_T P_T B A_ent fEnt (B \ X_E) ∅ B A_ent := by
  suffices h : ∀ n : ℕ, ∀ Done Front Touched SExtra,
      ((B \ X_E) \ Done).card ≤ n →
      WalkInvMulti G hsz v X_E P_E X_T P_T B A_ent fEnt Done Front Touched SExtra →
      WalkInvMulti G hsz v X_E P_E X_T P_T B A_ent fEnt (B \ X_E) ∅ B A_ent from
    h ((B \ X_E) \ Done₀).card Done₀ Front₀ Touched₀ SExtra₀ le_rfl hInv₀
  intro n
  induction n with
  | zero =>
    intro Done Front Touched SExtra hcard hInv
    have hFempty : Front = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u huF
      have huW : u ∈ B \ X_E := hInv.front_sub huF
      have huNotD : u ∉ Done := Finset.disjoint_right.mp hInv.disj_DF huF
      have hpos : 0 < ((B \ X_E) \ Done).card := Finset.card_pos.mpr ⟨u, Finset.mem_sdiff.mpr ⟨huW, huNotD⟩⟩
      omega
    subst hFempty
    obtain ⟨hD, hT, hS⟩ := hInv.covers_all hB hA_cov
    rwa [hD, hT, hS] at hInv
  | succ n ih =>
    intro Done Front Touched SExtra hcard hInv
    by_cases hFne : Front.Nonempty
    · obtain ⟨u, huF⟩ := hFne
      have huW : u ∈ B \ X_E := hInv.front_sub huF
      have huNotD : u ∉ Done := Finset.disjoint_right.mp hInv.disj_DF huF
      have hInv' := step_walk_multi hBPE hBPT hancB hInv huF (hWB_disj_XT u huW)
        (hsz_W u huW) hdisjBA hfEnt_local hfEnt_sum
      have hlt : ((B \ X_E) \ nextDone Done u).card < ((B \ X_E) \ Done).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun w hw => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw).1,
            fun hd => (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem hd)⟩, fun heq => ?_⟩
        have h1 : u ∈ (B \ X_E) \ Done := Finset.mem_sdiff.mpr ⟨huW, huNotD⟩
        rw [← heq] at h1
        exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_insert_self u Done)
      exact ih _ _ _ _ (by omega) hInv'
    · have hFempty : Front = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFne
      subst hFempty
      obtain ⟨hD, hT, hS⟩ := hInv.covers_all hB hA_cov
      rwa [hD, hT, hS] at hInv

/-- **Master Walk Driver (`walk_to_stop_or_full`):**
Starting from ANY `WalkInv` satisfying an auxiliary invariant `Inv Done Front Touched`,
iterates `step_walk` by strong induction on `((B \ X_E) \ Done).card` until EITHER
`Stop Done' Front' Touched'` holds OR `Front' = ∅`! -/
theorem walk_to_stop_or_full {G : SemiMarkovianGraph V U} {sz : V → ℕ} {hsz : ∀ w, 2 ≤ sz w}
    {v : V} {X_E P_E X_T P_T B qIgnore SExtra : Finset V}
    {fExtra : V → ObsAssign (finDom sz hsz) → ℝ}
    (hBPE : B ⊆ P_E) (hBPT : B ⊆ P_T)
    (hqDisj : Disjoint (B \ X_E) qIgnore)
    (hsz_W : ∀ u ∈ B \ X_E,
      Fintype.card (RowAssign (finDom sz hsz) (X_E ∪ (Finset.univ \ P_E))) + 2 ≤ sz u)
    (hdisjBS : Disjoint B SExtra)
    (hExtra_W : ∀ u ∈ B \ X_E, ∀ w ∈ SExtra, ∀ o x, fExtra w (Function.update o u x) = fExtra w o)
    (Inv Stop : Finset V → Finset V → Finset V → Prop)
    (hStep : ∀ Done Front Touched,
      WalkInv G hsz v X_E P_E X_T P_T B qIgnore SExtra fExtra Done Front Touched →
      Inv Done Front Touched → ¬ Stop Done Front Touched → Front.Nonempty →
      ∃ u ∈ Front, u ∉ X_T ∧ (∃ c₀ ∈ B, G.dir u c₀) ∧
        Inv (nextDone Done u) (nextFront G X_E B Done Front Touched u) (nextTouched G B Touched u))
    {Done₀ Front₀ Touched₀ : Finset V}
    (hInv₀ : WalkInv G hsz v X_E P_E X_T P_T B qIgnore SExtra fExtra Done₀ Front₀ Touched₀)
    (hAux₀ : Inv Done₀ Front₀ Touched₀) :
    ∃ Done' Front' Touched',
      WalkInv G hsz v X_E P_E X_T P_T B qIgnore SExtra fExtra Done' Front' Touched' ∧
      Inv Done' Front' Touched' ∧
      (Stop Done' Front' Touched' ∨ Front' = ∅) := by
  -- Strong induction on `n = ((B \ X_E) \ Done).card`!
  suffices h : ∀ n : ℕ, ∀ Done Front Touched,
      ((B \ X_E) \ Done).card ≤ n →
      WalkInv G hsz v X_E P_E X_T P_T B qIgnore SExtra fExtra Done Front Touched →
      Inv Done Front Touched →
      ∃ Done' Front' Touched',
        WalkInv G hsz v X_E P_E X_T P_T B qIgnore SExtra fExtra Done' Front' Touched' ∧
        Inv Done' Front' Touched' ∧
        (Stop Done' Front' Touched' ∨ Front' = ∅) from
    h ((B \ X_E) \ Done₀).card Done₀ Front₀ Touched₀ le_rfl hInv₀ hAux₀
  intro n
  induction n with
  | zero =>
    intro Done Front Touched hcard hInv hAux
    refine ⟨Done, Front, Touched, hInv, hAux, ?_⟩
    by_cases hS : Stop Done Front Touched
    · exact Or.inl hS
    · right
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u huF
      have huW : u ∈ B \ X_E := hInv.front_sub huF
      have huNotD : u ∉ Done := Finset.disjoint_right.mp hInv.disj_DF huF
      have huMem : u ∈ (B \ X_E) \ Done := Finset.mem_sdiff.mpr ⟨huW, huNotD⟩
      have hpos : 0 < ((B \ X_E) \ Done).card := Finset.card_pos.mpr ⟨u, huMem⟩
      omega
  | succ n ih =>
    intro Done Front Touched hcard hInv hAux
    by_cases hS : Stop Done Front Touched
    · exact ⟨Done, Front, Touched, hInv, hAux, Or.inl hS⟩
    · by_cases hFne : Front.Nonempty
      · obtain ⟨u, huF, huXT, hu_ch, hAux'⟩ := hStep Done Front Touched hInv hAux hS hFne
        have huW : u ∈ B \ X_E := hInv.front_sub huF
        have huNotD : u ∉ Done := Finset.disjoint_right.mp hInv.disj_DF huF
        have huq : u ∉ qIgnore := Finset.disjoint_left.mp hqDisj huW
        have hInv' := step_walk hBPE hBPT hu_ch hInv huF huXT huq (hsz_W u huW) hdisjBS
          (hExtra_W u huW)
        have hlt : ((B \ X_E) \ nextDone Done u).card < ((B \ X_E) \ Done).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro w hw
            exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw).1,
              fun hd => (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem hd)⟩
          · intro heq
            have h1 : u ∈ (B \ X_E) \ Done := Finset.mem_sdiff.mpr ⟨huW, huNotD⟩
            rw [← heq] at h1
            exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_insert_self u Done)
        exact ih _ _ _ (by omega) hInv' hAux'
      · exact ⟨Done, Front, Touched, hInv, hAux, Or.inr (Finset.not_nonempty_iff_eq_empty.mp hFne)⟩

end WalkCore

end TCWalkEngine
end Causality

