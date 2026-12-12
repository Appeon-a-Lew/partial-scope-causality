import Causality.GeneralizedQ
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp

/-!
# Resolution of Partial-Scope `Q(X, Y)` Identifiability (Cases 3 & 4)

This file resolves both open regimes identified in `Causality.GeneralizedQ`:

## Case 3 — Fixed Finite Domains (`PGIdentifiableOn G D 𝒟 X Y`)
1. `phase_identifiable_iff_card`: **Exact Domain-Cardinality Dichotomy** on `phaseGraph`
   (`W → T → S`, `W ↔ S`) with `phaseInputs = {P(T, S), P(W, T), P_W(S)}`:
     `PGIdentifiableOn phaseGraph D phaseInputs {S} {W, T}`
     `↔ |D(W)| = 1 ∨ |D(T)| ≤ 2 ∨ |D(S)| = 1`.
2. `phase_uniform_domain_transition`: Even on **uniform domains** `Dom v = Fin k`,
     `PGIdentifiableOn phaseGraph (uniformFinDom k) phaseInputs {S} {W, T} ↔ k ≤ 2`
   (true binary-vs-ternary `k = 2` vs `k ≥ 3` phase transition!).
3. `no_graphical_criterion_fixed_domains`: **Formal Refutation** — no purely graphical
   criterion `F(G, 𝒟, X, Y)` can be sound and complete for fixed-domain partial-scope
   identifiability.
4. `phase_generic_identifiable_of_left_inv` & `phase_ternary_everywhere_vs_generic`:
   **Strict Separation of Everywhere (`𝕄⁺`) vs. Generic Identifiability** — on `uniformFinDom 3`
   (`|W| = |T| = |S| = 3`), everywhere-identifiability fails yet every full-rank positive model
   (dense open / measure 1) uniquely determines `Q[{S}]`!
5. `not_QPGIdentifiableOn_bin_of_no_parent_covering`: **Universal Parent-Visibility Necessary
   Theorem** (holds even on binary domains!): for any graph `G`, single c-component `S`, and
   partial-scope family `𝒟`, if NO single input `(Xᵢ, Yᵢ) ∈ 𝒟` covers both `S ⊆ Xᵢ` and
   `pa_G(S) ⊆ Xᵢ ∪ Yᵢ`, then `Q[S]` is NOT identifiable from `𝒟` (even on binary domains).

## Case 4 — Unrestricted Finite Domains (`PGIdentifiable G 𝒟 X Y`)
6. **Latent Projection ADMG** (`latProjDir`, `latProjBi`, `latProjCCompOf`, `latProjCComps`)
   and **Projected C-Component Factorization** (`QXY_factorize_latProj`):
   for any disjoint `X, Y` and marginalized ancestors `W = Anc_{G[V \ Y]}(X) \ X`,
   `Q(X, Y)` factorizes across latent-projected c-components of `X`.
7. **Projected Tian–Pearl Telescoping** (`QXY_latProj_ccomp_eq_of_QXY_eq`) and
   **Latent-Projected `ID_Single` Soundness** (`LatProj_ID_Single_sound`):
   recovers `Q[S]` from a single non-ancestral partial-scope input `(X₁, Y₁)` whenever
   `S ⊆ X₁`, `pa_G(S) ⊆ X₁ ∪ Y₁`, and `LatProj_ID_Single G X₁ Y₁ S = true`.
8. **Multi-Source Horizon `PGID` Soundness** (`PGID_horizon_sound`):
   for any horizon `H` with `X ⊆ H ⊆ V \ Y`, if each latent-projected c-component factor of
   `Q(H, Y)` is p-g-identifiable from `𝒟`, then `Q(X, Y)` is p-g-identifiable from `𝒟` on ALL
   finite domains — strictly generalizing `GID` (recovering `chain3Graph` with `H = {B, C}`
   where ancestral reduction fails!).
-/

open scoped BigOperators

namespace Causality
namespace PartialScope

open GeneralizedQ

/-! ### Part 1: Exact Domain-Cardinality Dichotomy on `phaseGraph` (Case 3) -/

/-- Uniform finite domain `Fin (k + 1)` for every vertex. -/
abbrev uniformFinDom (V : Type) (k : ℕ) : ObsDomain V where
  Dom _ := Fin (k + 1)
  fin _ := inferInstance
  dec _ := inferInstance
  nonempty _ := ⟨0⟩

private lemma sum_fin_erase_zero {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℝ) (c : ℝ)
    (hconst : ∀ i : Fin n, i.val ≠ 0 → f i = c) :
    ∑ i : Fin n, f i = f ⟨0, by omega⟩ + ((n - 1 : ℕ) : ℝ) * c := by
  let i0 : Fin n := ⟨0, by omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  congr 1
  have h1 : ∀ i ∈ Finset.univ.erase i0, f i = c := by
    intro i hi
    apply hconst i
    intro h0
    exact (Finset.mem_erase.mp hi).1 (Fin.ext h0)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma sum_fin_erase_two {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℝ) (c : ℝ)
    (hconst : ∀ i : Fin n, i.val ≠ 0 → i.val ≠ 1 → f i = c) :
    ∑ i : Fin n, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + ((n - 2 : ℕ) : ℝ) * c := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i1 ≠ i0 := fun h => by have := congr_arg Fin.val h; simp [i0, i1] at this
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have hi1_mem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h01, Finset.mem_univ i1⟩
  rw [← Finset.add_sum_erase _ _ hi1_mem, ← add_assoc]
  congr 1
  have h1 : ∀ i ∈ (Finset.univ.erase i0).erase i1, f i = c := by
    intro i hi
    have hne1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
    have hne0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    exact hconst i (fun h => hne0 (Fin.ext h)) (fun h => hne1 (Fin.ext h))
  rw [Finset.sum_congr rfl h1, Finset.sum_const,
    Finset.card_erase_of_mem hi1_mem, Finset.card_erase_of_mem (Finset.mem_univ i0),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

private lemma sum_fin_erase_three {n : ℕ} (hn : 3 ≤ n) (f : Fin n → ℝ) (c : ℝ)
    (hconst : ∀ i : Fin n, 3 ≤ i.val → f i = c) :
    ∑ i : Fin n, f i =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + ((n - 3 : ℕ) : ℝ) * c := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h10 : i1 ≠ i0 := fun h => by have := congr_arg Fin.val h; simp [i0, i1] at this
  have h20 : i2 ≠ i0 := fun h => by have := congr_arg Fin.val h; simp [i0, i2] at this
  have h21 : i2 ≠ i1 := fun h => by have := congr_arg Fin.val h; simp [i1, i2] at this
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have hi1 : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h10, Finset.mem_univ i1⟩
  rw [← Finset.add_sum_erase _ _ hi1]
  have hi2 : i2 ∈ (Finset.univ.erase i0).erase i1 := Finset.mem_erase.mpr ⟨h21, Finset.mem_erase.mpr ⟨h20, Finset.mem_univ i2⟩⟩
  rw [← Finset.add_sum_erase _ _ hi2]
  have h1 : ∀ i ∈ ((Finset.univ.erase i0).erase i1).erase i2, f i = c := by
    intro i hi
    have hne2 : i ≠ i2 := (Finset.mem_erase.mp hi).1
    have hne1 : i ≠ i1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hne0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1
    apply hconst i
    have h0' : i.val ≠ 0 := fun h => hne0 (Fin.ext h)
    have h1' : i.val ≠ 1 := fun h => hne1 (Fin.ext h)
    have h2' : i.val ≠ 2 := fun h => hne2 (Fin.ext h)
    omega
  rw [Finset.sum_congr rfl h1, Finset.sum_const,
    Finset.card_erase_of_mem hi2, Finset.card_erase_of_mem hi1, Finset.card_erase_of_mem (Finset.mem_univ i0),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsub : n - 1 - 1 - 1 = n - 3 := by omega
  rw [hsub]; ring

/-- Helper: in `phaseGraph`, `M₁` and `M₂` agreeing on `phaseInputs` automatically agree on
    `Q[{0}]` and `Q[{1}]`, on ANY domain `D`. -/
lemma phase_agree_Q0_Q1 {D : ObsDomain (Fin 3)}
    {M₁ M₂ : CausalModel phaseGraph D}
    (hpos₂ : M₂.IsPositive)
    (heq : ∀ p ∈ phaseInputs, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs) :
    (∀ o, M₁.Q ({0} : Finset (Fin 3)) o = M₂.Q ({0} : Finset (Fin 3)) o) ∧
    (∀ o, M₁.Q ({1} : Finset (Fin 3)) o = M₂.Q ({1} : Finset (Fin 3)) o) := by
  have hQ0 : ∀ o, M₁.Q ({0} : Finset (Fin 3)) o = M₂.Q ({0} : Finset (Fin 3)) o := by
    intro o
    have hsum : ∀ (M : CausalModel phaseGraph D),
        M.Q ({0} : Finset (Fin 3)) o =
        ∑ t : D.Dom 1, M.QXY ({0, 1} : Finset (Fin 3)) ∅ (Function.update o 1 t) := by
      intro M
      have hs := M.sum_QXY_single (X := ∅) (Y := ({0, 1} : Finset (Fin 3))) (y₁ := 1) (by decide) (by simp) o
      have her : ({0, 1} : Finset (Fin 3)).erase 1 = {0} := by decide
      rw [her] at hs
      rw [hs, QXY_eq_Q_of_ancestral M (by decide) (by
        refine ⟨by decide, fun x _ y hy hdir => ?_⟩
        fin_cases x <;> fin_cases y <;> simp [phaseGraph] at hy hdir ⊢)]
    rw [hsum M₁, hsum M₂]
    apply Finset.sum_congr rfl; intro t _
    exact heq ({0, 1}, ∅) (by simp [phaseInputs]) _
  refine ⟨hQ0, fun o => ?_⟩
  have h1 := (phase_equations M₁ o).2.1
  have h2 := (phase_equations M₂ o).2.1
  have he := heq ({0, 1}, ∅) (by simp [phaseInputs]) o
  rw [h1, h2, hQ0 o] at he
  have hpos0 : M₂.Q ({0} : Finset (Fin 3)) o ≠ 0 := ne_of_gt (M₂.Q_pos_of_isPositive hpos₂ _ o)
  exact mul_left_cancel₀ hpos0 he

/-- **Exact Domain-Cardinality Dichotomy on `phaseGraph` (Complete Resolution of Case 3 on `G_phase`)**:
    For ANY finite domain assignment `D : ObsDomain (Fin 3)`,
    `Q[{S}]` is identifiable from `phaseInputs = {P(T, S), P(W, T), P_W(S)}` over `𝕄⁺(phaseGraph)`
    **if and only if** `|D(W)| = 1 ∨ |D(T)| ≤ 2 ∨ |D(S)| = 1`! -/
theorem phase_identifiable_iff_card (D : ObsDomain (Fin 3)) :
    PGIdentifiableOn phaseGraph D phaseInputs ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) ↔
    Fintype.card (D.Dom 0) = 1 ∨ Fintype.card (D.Dom 1) ≤ 2 ∨ Fintype.card (D.Dom 2) = 1 := by
  have hcompl : ({0, 1} : Finset (Fin 3)) = Finset.univ \ ({2} : Finset (Fin 3)) := by decide
  constructor
  · -- Necessity (→): contrapositive! When |W| ≥ 2, |T| ≥ 3, |S| ≥ 2, construct positive M₁, M₂ on D!
    intro hid
    by_contra hnot
    push_neg at hnot
    rcases hnot with ⟨hdW_ne, hdT_gt, hdS_ne⟩
    haveI : Nonempty (D.Dom 0) := D.nonempty 0
    haveI : Nonempty (D.Dom 1) := D.nonempty 1
    haveI : Nonempty (D.Dom 2) := D.nonempty 2
    set dW := Fintype.card (D.Dom 0)
    set dT := Fintype.card (D.Dom 1)
    set dS := Fintype.card (D.Dom 2)
    have hdW_ge : 2 ≤ dW := by have := Fintype.card_pos (α := D.Dom 0); omega
    have hdT_ge : 3 ≤ dT := by omega
    have hdS_ge : 2 ≤ dS := by have := Fintype.card_pos (α := D.Dom 2); omega
    let eW : D.Dom 0 ≃ Fin dW := Fintype.equivFin (D.Dom 0)
    let eT : D.Dom 1 ≃ Fin dT := Fintype.equivFin (D.Dom 1)
    let eS : D.Dom 2 ≃ Fin dS := Fintype.equivFin (D.Dom 2)
    -- Base probabilities embedded into arbitrary (dW ≥ 2, dT ≥ 3, dS ≥ 2)
    let pW0 (b : Bool) (u : Fin 2) : ℝ :=
      if (b = false ∧ u = 0) ∨ (b = true ∧ u = 1) then 3 / 4 else 1 / 4
    let pW (w : Fin dW) (u : Fin 2) : ℝ :=
      if w.val = 0 then pW0 false u else pW0 true u / ((dW - 1 : ℕ) : ℝ)
    let pT_base (t : ℕ) (w1 : Bool) : ℝ :=
      match w1, t with
      | false, 0 => 1 / 2
      | false, 1 => 3 / 8
      | false, 2 => 1 / 8
      | true, 0 => 1 / 4
      | true, 1 => 1 / 4
      | true, 2 => 1 / 2
      | _, _ => 0
    let pT (t : Fin dT) (w : Fin dW) : ℝ :=
      let w1 := decide (w.val ≠ 0)
      if dT = 3 then pT_base t.val w1
      else if t.val < 3 then (1 / 2) * pT_base t.val w1
      else 1 / (2 * ((dT - 3 : ℕ) : ℝ))
    let Δ_base (t : ℕ) (u : Fin 2) : ℝ :=
      match t, u.val with
      | 0, 0 => -25 / 1000
      | 0, 1 => 35 / 1000
      | 1, 0 => 63 / 1000
      | 1, 1 => -77 / 1000
      | 2, 0 => 13 / 3000
      | 2, 1 => -7 / 3000
      | _, _ => 0
    let pS (sign : ℝ) (s : Fin dS) (t : Fin dT) (u : Fin 2) : ℝ :=
      if s.val = 0 then (1 + sign * Δ_base t.val u) / (dS : ℝ)
      else if s.val = 1 then (1 - sign * Δ_base t.val u) / (dS : ℝ)
      else 1 / (dS : ℝ)
    have hdW1_pos : (0 : ℝ) < ((dW - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdS_pos : (0 : ℝ) < (dS : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpW0_pos : ∀ b u, 0 < pW0 b u := by
      intro b u; cases b <;> fin_cases u <;> norm_num [pW0]
    have hpW_pos : ∀ w u, 0 < pW w u := by
      intro w u; dsimp only [pW]; split_ifs
      · exact hpW0_pos false u
      · exact div_pos (hpW0_pos true u) hdW1_pos
    have hpW_sum : ∀ u, ∑ w : Fin dW, pW w u = 1 := by
      intro u
      rw [sum_fin_erase_zero hdW_ge (fun w => pW w u) (pW0 true u / ((dW - 1 : ℕ) : ℝ))
        (fun w hw => by dsimp only [pW]; rw [if_neg hw])]
      dsimp only [pW]; rw [if_pos rfl, mul_div_cancel₀ _ (ne_of_gt hdW1_pos)]
      fin_cases u <;> norm_num [pW0]
    have hpT_base_pos : ∀ t < 3, ∀ w1, 0 < pT_base t w1 := by
      intro t ht w1
      interval_cases t <;> cases w1 <;> norm_num [pT_base]
    have hpT_pos : ∀ t w, 0 < pT t w := by
      intro t w; dsimp only [pT]
      split_ifs with h3 ht3
      · exact hpT_base_pos t.val (by omega) _
      · exact mul_pos (by norm_num) (hpT_base_pos t.val ht3 _)
      · have hgt3 : (0 : ℝ) < ((dT - 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        exact div_pos one_pos (by linarith)
    have hpT_sum : ∀ w, ∑ t : Fin dT, pT t w = 1 := by
      intro w
      by_cases h3 : dT = 3
      · rw [sum_fin_erase_three hdT_ge (fun t => pT t w) 0 (fun t ht => by omega)]
        simp only [pT, if_pos h3, h3, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
        cases decide (w.val ≠ 0) <;> norm_num [pT_base]
      · have hgt3 : (0 : ℝ) < ((dT - 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [sum_fin_erase_three hdT_ge (fun t => pT t w) (1 / (2 * ((dT - 3 : ℕ) : ℝ)))
          (fun t ht => by dsimp only [pT]; rw [if_neg h3, if_neg (by omega)])]
        simp only [pT, if_neg h3, show (0 : ℕ) < 3 by omega, show (1 : ℕ) < 3 by omega,
          show (2 : ℕ) < 3 by omega, ↓reduceIte]
        have htail : ((dT - 3 : ℕ) : ℝ) * (1 / (2 * ((dT - 3 : ℕ) : ℝ))) = 1 / 2 := by
          field_simp [ne_of_gt hgt3]
        rw [htail]
        cases decide (w.val ≠ 0) <;> norm_num [pT_base]
    have hΔ_bound : ∀ t u, -1 / 4 < Δ_base t u ∧ Δ_base t u < 1 / 4 := by
      intro t u
      by_cases ht : t < 3
      · interval_cases t <;> fin_cases u <;> norm_num [Δ_base]
      · have h0 : Δ_base t u = 0 := by
          match t with
          | 0 | 1 | 2 => omega
          | _ + 3 => rfl
        rw [h0]; norm_num
    have hpS_pos : ∀ sign, (sign = 0 ∨ sign = 1) → ∀ s t u, 0 < pS sign s t u := by
      intro sign hs s t u
      have hb := hΔ_bound t.val u
      dsimp only [pS]
      split_ifs
      · apply div_pos _ hdS_pos; rcases hs with rfl | rfl <;> linarith
      · apply div_pos _ hdS_pos; rcases hs with rfl | rfl <;> linarith
      · exact div_pos one_pos hdS_pos
    have hpS_sum : ∀ sign t u, ∑ s : Fin dS, pS sign s t u = 1 := by
      intro sign t u
      rw [sum_fin_erase_two hdS_ge (fun s => pS sign s t u) (1 / (dS : ℝ))
        (fun s h0 h1 => by dsimp only [pS]; rw [if_neg h0, if_neg h1])]
      simp only [pS, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega]
      have hdS_eq : ((dS - 2 : ℕ) : ℝ) = (dS : ℝ) - 2 := by
        rw [Nat.cast_sub hdS_ge]; norm_num
      rw [hdS_eq]
      field_simp [ne_of_gt hdS_pos]; ring
    -- Build the two positive models M₁ (sign = 0) and M₂ (sign = 1) on D!
    let mkM (sign : ℝ) (hs : sign = 0 ∨ sign = 1) : CausalModel phaseGraph D :=
      { DomU := fun _ => Fin 2
        finU := fun _ => inferInstance
        decU := fun _ => inferInstance
        nonemptyU := fun _ => ⟨0⟩
        pU := fun _ _ => 1 / 2
        pU_nonneg := fun _ _ => by norm_num
        pU_sum_one := fun _ => by simp
        pV := fun v obs lat =>
          match v with
          | ⟨0, _⟩ => pW (eW (obs 0)) (lat ())
          | ⟨1, _⟩ => pT (eT (obs 1)) (eW (obs 0))
          | ⟨2, _⟩ => pS sign (eS (obs 2)) (eT (obs 1)) (lat ())
        pV_nonneg := fun v obs lat => by
          fin_cases v
          · exact le_of_lt (hpW_pos _ _)
          · exact le_of_lt (hpT_pos _ _)
          · exact le_of_lt (hpS_pos sign hs _ _ _)
        pV_local := fun v o₁ o₂ l₁ l₂ hv hdir hlat => by
          fin_cases v
          · have hv' : o₁ 0 = o₂ 0 := hv
            have hu := hlat () (by simp [phaseGraph, SemiMarkovianGraph.uHasChild])
            dsimp only; rw [hv', hu]
          · have hv' : o₁ 1 = o₂ 1 := hv
            have h0 := hdir 0 (by simp [phaseGraph])
            dsimp only; rw [hv', h0]
          · have hv' : o₁ 2 = o₂ 2 := hv
            have h1 := hdir 1 (by simp [phaseGraph])
            have hu := hlat () (by simp [phaseGraph, SemiMarkovianGraph.uHasChild])
            dsimp only; rw [hv', h1, hu]
        pV_sum_one := fun v obs lat => by
          fin_cases v
          · rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl]
            rw [Fintype.sum_equiv eW _ (fun w => pW w (lat ()))
              (fun x => by dsimp only; rw [Function.update_self])]
            exact hpW_sum (lat ())
          · rw [show (⟨1, by omega⟩ : Fin 3) = 1 from rfl]
            rw [Fintype.sum_equiv eT _ (fun t => pT t (eW (obs 0)))
              (fun x => by
                dsimp only; rw [Function.update_self,
                  Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)])]
            exact hpT_sum (eW (obs 0))
          · rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]
            rw [Fintype.sum_equiv eS _ (fun s => pS sign s (eT (obs 1)) (lat ()))
              (fun x => by
                dsimp only; rw [Function.update_self,
                  Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)])]
            exact hpS_sum sign (eT (obs 1)) (lat ()) }
    let M₁ := mkM 0 (Or.inl rfl)
    let M₂ := mkM 1 (Or.inr rfl)
    have hpos : ∀ s hs, (mkM s hs).IsPositive := by
      intro s hs obs; unfold CausalModel.Pobs CausalModel.Q
      apply Finset.sum_pos
      · intro lat _; apply mul_pos
        · apply Finset.prod_pos; intro v _
          fin_cases v
          · exact hpW_pos _ _
          · exact hpT_pos _ _
          · exact hpS_pos s hs _ _ _
        · apply Finset.prod_pos; intro _; norm_num
      · exact Finset.univ_nonempty
    have hsumU : ∀ f : (Unit → Fin 2) → ℝ,
        ∑ lat : (Unit → Fin 2), f lat = f (fun _ => 0) + f (fun _ => 1) := by
      intro f
      let e : (Unit → Fin 2) ≃ Fin 2 := ⟨fun g => g (), fun x _ => x, fun g => by funext ⟨⟩; rfl, fun _ => rfl⟩
      rw [Fintype.sum_equiv e f (fun x => f (e.symm x)) (fun g => congr_arg f (e.symm_apply_apply g).symm),
        Fin.sum_univ_two]
      rfl
    -- Closed forms for the 3 inputs
    have hQ1_val : ∀ s hs (o : ObsAssign D),
        (mkM s hs).Q ({1} : Finset (Fin 3)) o = pT (eT (o 1)) (eW (o 0)) := by
      intro s hs o; unfold CausalModel.Q
      simp only [Finset.prod_singleton, Fintype.prod_unique, hsumU, mkM]; ring
    have hQ02_val : ∀ s hs (o : ObsAssign D),
        (mkM s hs).Q ({0, 2} : Finset (Fin 3)) o =
          (1 / 2) * (pW (eW (o 0)) 0 * pS s (eS (o 2)) (eT (o 1)) 0 +
                     pW (eW (o 0)) 1 * pS s (eS (o 2)) (eT (o 1)) 1) := by
      intro s hs o; unfold CausalModel.Q
      simp only [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2), Fintype.prod_unique, hsumU, mkM]; ring
    have hQ2_val : ∀ s hs (o : ObsAssign D),
        (mkM s hs).Q ({2} : Finset (Fin 3)) o =
          (1 / 2) * (pS s (eS (o 2)) (eT (o 1)) 0 + pS s (eS (o 2)) (eT (o 1)) 1) := by
      intro s hs o; unfold CausalModel.Q
      simp only [Finset.prod_singleton, Fintype.prod_unique, hsumU, mkM]; ring
    -- Verify M₁ and M₂ agree on ALL 3 inputs in phaseInputs!
    have hagree : ∀ p ∈ phaseInputs, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs := by
      intro p hp obs
      simp only [phaseInputs, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · -- Input 1: P(T, S)
        rw [(phase_equations M₁ obs).2.2.1, (phase_equations M₂ obs).2.2.1]
        have hLHS : ∀ s hs,
            (∑ w : D.Dom 0, (mkM s hs).Q ({1} : Finset (Fin 3)) (Function.update obs 0 w) *
                            (mkM s hs).Q ({0, 2} : Finset (Fin 3)) (Function.update obs 0 w)) =
            (1 / 2) * ((pW0 false 0 * pT (eT (obs 1)) ⟨0, by omega⟩ +
                        pW0 true 0 * pT (eT (obs 1)) ⟨1, by omega⟩) * pS s (eS (obs 2)) (eT (obs 1)) 0 +
                       (pW0 false 1 * pT (eT (obs 1)) ⟨0, by omega⟩ +
                        pW0 true 1 * pT (eT (obs 1)) ⟨1, by omega⟩) * pS s (eS (obs 2)) (eT (obs 1)) 1) := by
          intro s hs
          simp_rw [hQ1_val s hs, hQ02_val s hs, Function.update_self,
            Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
            Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
          rw [Fintype.sum_equiv eW _ (fun w =>
              pT (eT (obs 1)) w * ((1 / 2) * (pW w 0 * pS s (eS (obs 2)) (eT (obs 1)) 0 +
                pW w 1 * pS s (eS (obs 2)) (eT (obs 1)) 1))) (fun _ => rfl)]
          have hpT_ge1 : ∀ w : Fin dW, w.val ≠ 0 → pT (eT (obs 1)) w = pT (eT (obs 1)) ⟨1, by omega⟩ := by
            intro w hw; dsimp only [pT]
            have h1 : decide (w.val ≠ 0) = true := decide_eq_true hw
            have h2 : decide ((1 : ℕ) ≠ 0) = true := by decide
            rw [h1, h2]
          rw [sum_fin_erase_zero hdW_ge _
            (pT (eT (obs 1)) ⟨1, by omega⟩ * ((1 / 2) * ((pW0 true 0 / ((dW - 1 : ℕ) : ℝ)) *
              pS s (eS (obs 2)) (eT (obs 1)) 0 +
              (pW0 true 1 / ((dW - 1 : ℕ) : ℝ)) * pS s (eS (obs 2)) (eT (obs 1)) 1)))
            (fun w hw => by rw [hpT_ge1 w hw]; simp only [pW, if_neg hw])]
          simp only [pW, ↓reduceIte]
          have hne : ((dW - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hdW1_pos
          field_simp [hne]; ring
        rw [hLHS 0 (Or.inl rfl), hLHS 1 (Or.inr rfl)]
        set t := eT (obs 1)
        set sv := eS (obs 2)
        have hdiff_pS : ∀ u, pS 1 sv t u - pS 0 sv t u =
            (if sv.val = 0 then 1 else if sv.val = 1 then -1 else 0) * (Δ_base t.val u / (dS : ℝ)) := by
          intro u; dsimp only [pS]; split_ifs <;> ring
        have hzero : (pW0 false 0 * pT t ⟨0, by omega⟩ + pW0 true 0 * pT t ⟨1, by omega⟩) *
            Δ_base t.val 0 +
            (pW0 false 1 * pT t ⟨0, by omega⟩ + pW0 true 1 * pT t ⟨1, by omega⟩) *
            Δ_base t.val 1 = 0 := by
          by_cases ht3 : t.val < 3
          · have hpT_eq : ∀ b : Bool, pT t (if b then ⟨1, by omega⟩ else ⟨0, by omega⟩) =
                (if dT = 3 then 1 else (1 : ℝ) / 2) * pT_base t.val b := by
              intro b; dsimp only [pT]
              by_cases h3 : dT = 3
              · cases b <;> simp [h3]
              · cases b <;> simp [h3, ht3]
            have h0 := hpT_eq false
            have h1 := hpT_eq true
            simp only [Bool.false_eq_true, ↓reduceIte] at h0
            simp only [↓reduceIte] at h1
            rw [h0, h1]
            have hbase : (pW0 false 0 * pT_base t.val false + pW0 true 0 * pT_base t.val true) * Δ_base t.val 0 +
                (pW0 false 1 * pT_base t.val false + pW0 true 1 * pT_base t.val true) * Δ_base t.val 1 = 0 := by
              have ht_val := ht3
              generalize t.val = tv at ht_val ⊢
              interval_cases tv <;> norm_num [pW0, pT_base, Δ_base]
            calc (pW0 false 0 * ((if dT = 3 then 1 else 1 / 2) * pT_base t.val false) +
                  pW0 true 0 * ((if dT = 3 then 1 else 1 / 2) * pT_base t.val true)) * Δ_base t.val 0 +
                 (pW0 false 1 * ((if dT = 3 then 1 else 1 / 2) * pT_base t.val false) +
                  pW0 true 1 * ((if dT = 3 then 1 else 1 / 2) * pT_base t.val true)) * Δ_base t.val 1
                = (if dT = 3 then 1 else 1 / 2) *
                  ((pW0 false 0 * pT_base t.val false + pW0 true 0 * pT_base t.val true) * Δ_base t.val 0 +
                   (pW0 false 1 * pT_base t.val false + pW0 true 1 * pT_base t.val true) * Δ_base t.val 1) := by ring
              _ = 0 := by rw [hbase, mul_zero]
          · have hΔ0 : ∀ u, Δ_base t.val u = 0 := by
              intro u; generalize t.val = tv at ht3 ⊢
              match tv with | 0 | 1 | 2 => omega | _ + 3 => rfl
            rw [hΔ0 0, hΔ0 1]; ring
        have hsub : (pW0 false 0 * pT t ⟨0, by omega⟩ + pW0 true 0 * pT t ⟨1, by omega⟩) * pS 1 sv t 0 +
            (pW0 false 1 * pT t ⟨0, by omega⟩ + pW0 true 1 * pT t ⟨1, by omega⟩) * pS 1 sv t 1 -
            ((pW0 false 0 * pT t ⟨0, by omega⟩ + pW0 true 0 * pT t ⟨1, by omega⟩) * pS 0 sv t 0 +
             (pW0 false 1 * pT t ⟨0, by omega⟩ + pW0 true 1 * pT t ⟨1, by omega⟩) * pS 0 sv t 1) = 0 := by
          have h1 := hdiff_pS 0
          have h2 := hdiff_pS 1
          calc _ = (pW0 false 0 * pT t ⟨0, by omega⟩ + pW0 true 0 * pT t ⟨1, by omega⟩) * (pS 1 sv t 0 - pS 0 sv t 0) +
                   (pW0 false 1 * pT t ⟨0, by omega⟩ + pW0 true 1 * pT t ⟨1, by omega⟩) * (pS 1 sv t 1 - pS 0 sv t 1) := by ring
            _ = (if sv.val = 0 then 1 else if sv.val = 1 then -1 else 0) / (dS : ℝ) *
                ((pW0 false 0 * pT t ⟨0, by omega⟩ + pW0 true 0 * pT t ⟨1, by omega⟩) * Δ_base t.val 0 +
                 (pW0 false 1 * pT t ⟨0, by omega⟩ + pW0 true 1 * pT t ⟨1, by omega⟩) * Δ_base t.val 1) := by
                rw [h1, h2]; ring
            _ = 0 := by rw [hzero, mul_zero]
        linarith
      · -- Input 2: P(W, T)
        rw [(phase_equations M₁ obs).2.1, (phase_equations M₂ obs).2.1]
        dsimp only [M₁, M₂, CausalModel.Q, mkM]
        rfl
      · -- Input 3: P_W(S)
        rw [(phase_equations M₁ obs).1, (phase_equations M₂ obs).1]
        dsimp only [M₁, M₂]
        simp_rw [hQ1_val, hQ2_val, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
          Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
        rw [Fintype.sum_equiv eT _ (fun t => pT t (eW (obs 0)) *
              ((1 / 2) * (pS 0 (eS (obs 2)) t 0 + pS 0 (eS (obs 2)) t 1))) (fun _ => rfl),
            Fintype.sum_equiv eT _ (fun t => pT t (eW (obs 0)) *
              ((1 / 2) * (pS 1 (eS (obs 2)) t 0 + pS 1 (eS (obs 2)) t 1))) (fun _ => rfl)]
        -- Compare term-by-term difference using sum_fin_erase_three!
        suffices hdiff0 : ∑ t : Fin dT,
            (pT t (eW (obs 0)) * ((1 / 2) * (pS 1 (eS (obs 2)) t 0 + pS 1 (eS (obs 2)) t 1)) -
             pT t (eW (obs 0)) * ((1 / 2) * (pS 0 (eS (obs 2)) t 0 + pS 0 (eS (obs 2)) t 1))) = 0 by
          rw [Finset.sum_sub_distrib] at hdiff0; linarith
        have htail0 : ∀ t : Fin dT, 3 ≤ t.val →
            pT t (eW (obs 0)) * ((1 / 2) * (pS 1 (eS (obs 2)) t 0 + pS 1 (eS (obs 2)) t 1)) -
            pT t (eW (obs 0)) * ((1 / 2) * (pS 0 (eS (obs 2)) t 0 + pS 0 (eS (obs 2)) t 1)) = 0 := by
          intro t ht
          have hΔ0 : ∀ u, Δ_base t.val u = 0 := by
            intro u; generalize t.val = tv at ht ⊢
            match tv with | 0 | 1 | 2 => omega | _ + 3 => rfl
          have hpS_eq : ∀ u, pS 1 (eS (obs 2)) t u = pS 0 (eS (obs 2)) t u := by
            intro u; dsimp only [pS]; rw [hΔ0 u]; split_ifs <;> ring
          rw [hpS_eq 0, hpS_eq 1]; ring
        rw [sum_fin_erase_three hdT_ge _ 0 htail0, mul_zero, add_zero]
        set sv := eS (obs 2)
        have hterm_eq : ∀ (k : ℕ) (hk : k < 3),
            pT ⟨k, by omega⟩ (eW (obs 0)) *
              ((1 / 2) * (pS 1 sv ⟨k, by omega⟩ 0 + pS 1 sv ⟨k, by omega⟩ 1)) -
            pT ⟨k, by omega⟩ (eW (obs 0)) *
              ((1 / 2) * (pS 0 sv ⟨k, by omega⟩ 0 + pS 0 sv ⟨k, by omega⟩ 1)) =
            ((if dT = 3 then 1 else (1 : ℝ) / 2) *
             (if sv.val = 0 then 1 else if sv.val = 1 then -1 else 0) / (2 * (dS : ℝ))) *
            (pT_base k (decide ((eW (obs 0)).val ≠ 0)) * (Δ_base k 0 + Δ_base k 1)) := by
          intro k hk
          have hpT_k : pT ⟨k, by omega⟩ (eW (obs 0)) =
              (if dT = 3 then 1 else (1 : ℝ) / 2) * pT_base k (decide ((eW (obs 0)).val ≠ 0)) := by
            dsimp only [pT]; by_cases h3 : dT = 3 <;> simp [h3, hk]
          rw [hpT_k]
          dsimp only [pS]
          split_ifs <;> ring
        rw [hterm_eq 0 (by omega), hterm_eq 1 (by omega), hterm_eq 2 (by omega)]
        have hnull : pT_base 0 (decide ((eW (obs 0)).val ≠ 0)) * (Δ_base 0 0 + Δ_base 0 1) +
            pT_base 1 (decide ((eW (obs 0)).val ≠ 0)) * (Δ_base 1 0 + Δ_base 1 1) +
            pT_base 2 (decide ((eW (obs 0)).val ≠ 0)) * (Δ_base 2 0 + Δ_base 2 1) = 0 := by
          cases decide ((eW (obs 0)).val ≠ 0) <;> norm_num [pT_base, Δ_base]
        calc _ = ((if dT = 3 then 1 else (1 : ℝ) / 2) *
              (if sv.val = 0 then 1 else if sv.val = 1 then -1 else 0) / (2 * (dS : ℝ))) *
              (pT_base 0 (decide ((eW (obs 0)).val ≠ 0)) * (Δ_base 0 0 + Δ_base 0 1) +
               pT_base 1 (decide ((eW (obs 0)).val ≠ 0)) * (Δ_base 1 0 + Δ_base 1 1) +
               pT_base 2 (decide ((eW (obs 0)).val ≠ 0)) * (Δ_base 2 0 + Δ_base 2 1)) := by ring
          _ = 0 := by rw [hnull, mul_zero]
    -- Yet M₁ and M₂ disagree on Q[{S}] at obs₀ = (eW⁻¹ 0, eT⁻¹ 0, eS⁻¹ 0)!
    let obs₀ : ObsAssign D := fun v =>
      match v with
      | ⟨0, _⟩ => eW.symm ⟨0, by omega⟩
      | ⟨1, _⟩ => eT.symm ⟨0, by omega⟩
      | ⟨2, _⟩ => eS.symm ⟨0, by omega⟩
    have hdiff := hid M₁ M₂ (hpos 0 (Or.inl rfl)) (hpos 1 (Or.inr rfl)) hagree obs₀
    rw [hcompl, M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl,
      hQ2_val 0 (Or.inl rfl) obs₀, hQ2_val 1 (Or.inr rfl) obs₀] at hdiff
    norm_num [obs₀, Equiv.apply_symm_apply, pS, Δ_base] at hdiff
    field_simp [ne_of_gt hdS_pos] at hdiff
    linarith
  · -- Sufficiency (←): |W| = 1 ∨ |T| ≤ 2 ∨ |S| = 1!
    intro hcard M₁ M₂ hpos₁ hpos₂ heq obs
    rw [hcompl, M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl]
    rcases phase_agree_Q0_Q1 hpos₂ heq with ⟨_, hQ1_eq⟩
    have hQ1_dep : ∀ (M : CausalModel phaseGraph D) (o₁ o₂ : ObsAssign D),
        o₁ 0 = o₂ 0 → o₁ 1 = o₂ 1 → M.Q ({1} : Finset (Fin 3)) o₁ = M.Q ({1} : Finset (Fin 3)) o₂ := by
      intro M o₁ o₂ h0 h1
      apply M.Q_depends_on_set_and_pa {1}
      · intro v hv; rw [Finset.mem_singleton.mp hv]; exact h1
      · intro v hv w hw
        rw [Finset.mem_singleton.mp hv] at hw
        have hw0 : w = 0 := by fin_cases w <;> simp [phaseGraph] at hw ⊢
        rw [hw0]; exact h0
    have hQ2_dep : ∀ (M : CausalModel phaseGraph D) (o₁ o₂ : ObsAssign D),
        o₁ 1 = o₂ 1 → o₁ 2 = o₂ 2 → M.Q ({2} : Finset (Fin 3)) o₁ = M.Q ({2} : Finset (Fin 3)) o₂ := by
      intro M o₁ o₂ h1 h2
      apply M.Q_depends_on_set_and_pa {2}
      · intro v hv; rw [Finset.mem_singleton.mp hv]; exact h2
      · intro v hv w hw
        rw [Finset.mem_singleton.mp hv] at hw
        have hw1 : w = 1 := by fin_cases w <;> simp [phaseGraph] at hw ⊢
        rw [hw1]; exact h1
    -- Helper: if Q[{1}](update obs 0 w) is constant in w, recover Q[{2}] from P(T, S)!
    have hfrom_const : (∀ w : D.Dom 0,
        M₁.Q ({1} : Finset (Fin 3)) (Function.update obs 0 w) = M₁.Q ({1} : Finset (Fin 3)) obs) →
        M₁.Q ({2} : Finset (Fin 3)) obs = M₂.Q ({2} : Finset (Fin 3)) obs := by
      intro hconst
      have hTS_eq := heq ({1, 2}, ∅) (by simp [phaseInputs]) obs
      rw [(phase_equations M₁ obs).2.2.1, (phase_equations M₂ obs).2.2.1] at hTS_eq
      have hfac : ∀ (M : CausalModel phaseGraph D),
          (∀ o, M.Q ({1} : Finset (Fin 3)) o = M₁.Q ({1} : Finset (Fin 3)) o) →
          ∑ w : D.Dom 0, M.Q ({1} : Finset (Fin 3)) (Function.update obs 0 w) *
                         M.Q ({0, 2} : Finset (Fin 3)) (Function.update obs 0 w) =
          M₁.Q ({1} : Finset (Fin 3)) obs * M.Q ({2} : Finset (Fin 3)) obs := by
        intro M hM
        have h1 : ∀ w, M.Q ({1} : Finset (Fin 3)) (Function.update obs 0 w) = M₁.Q ({1} : Finset (Fin 3)) obs :=
          fun w => (hM _).trans (hconst w)
        simp_rw [h1, ← Finset.mul_sum, (phase_equations M obs).2.2.2]
      rw [hfac M₁ (fun _ => rfl), hfac M₂ (fun o => (hQ1_eq o).symm)] at hTS_eq
      exact mul_left_cancel₀ (ne_of_gt (M₁.Q_pos_of_isPositive hpos₁ _ obs)) hTS_eq
    rcases hcard with hW1 | hT2 | hS1
    · -- |D(0)| = 1
      apply hfrom_const; intro w
      have hw : w = obs 0 := Fintype.card_le_one_iff.mp (le_of_eq hW1) w (obs 0)
      rw [hw, Function.update_eq_self]
    · -- |D(1)| ≤ 2
      haveI : Nonempty (D.Dom 1) := D.nonempty 1
      have hT_pos : 1 ≤ Fintype.card (D.Dom 1) := Fintype.card_pos
      rcases Nat.le_iff_lt_or_eq.mp hT2 with hT_lt | hT_eq2
      · -- |D(1)| = 1
        have hT1 : Fintype.card (D.Dom 1) = 1 := by omega
        apply hfrom_const; intro w
        have h1_one : ∀ (o : ObsAssign D), M₁.Q ({1} : Finset (Fin 3)) o = 1 := by
          intro o
          have hs := M₁.sum_Q_sink (C := ({1} : Finset (Fin 3))) (w := 1) (by decide)
            (fun c hc => by have hc1 := Finset.mem_singleton.mp hc; subst hc1; simp [phaseGraph]) o
          rw [Finset.erase_singleton, M₁.Q_empty] at hs
          rw [Finset.sum_eq_single (o 1)] at hs
          · rwa [Function.update_eq_self] at hs
          · intro t _ ht; exact absurd (Fintype.card_le_one_iff.mp (le_of_eq hT1) t (o 1)) ht
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1_one, h1_one]
      · -- |D(1)| = 2
        let eT : D.Dom 1 ≃ Bool := Fintype.equivOfCardEq (by rw [hT_eq2, Fintype.card_bool])
        let t₀ : D.Dom 1 := eT.symm false
        let t₁ : D.Dom 1 := eT.symm true
        have hsumT : ∀ f : D.Dom 1 → ℝ, ∑ t : D.Dom 1, f t = f t₀ + f t₁ := by
          intro f
          rw [Fintype.sum_equiv eT f (fun b => f (eT.symm b))
            (fun t => congr_arg f (eT.symm_apply_apply t).symm), Fintype.sum_bool, add_comm]
        have hQ1_sum : ∀ (M : CausalModel phaseGraph D) (o : ObsAssign D),
            M.Q ({1} : Finset (Fin 3)) (Function.update o 1 t₀) +
            M.Q ({1} : Finset (Fin 3)) (Function.update o 1 t₁) = 1 := by
          intro M o
          have hs := M.sum_Q_sink (C := ({1} : Finset (Fin 3))) (w := 1) (by decide)
            (fun c hc => by have hc1 := Finset.mem_singleton.mp hc; subst hc1; simp [phaseGraph]) o
          rw [Finset.erase_singleton, M.Q_empty, hsumT] at hs
          exact hs
        let o_w (w : D.Dom 0) : ObsAssign D := Function.update (Function.update obs 0 w) 1 t₀
        let p (w : D.Dom 0) : ℝ := M₁.Q ({1} : Finset (Fin 3)) (o_w w)
        by_cases hall : ∀ w : D.Dom 0, p w = p (obs 0)
        · -- Case 1: W ⊥ T!
          apply hfrom_const; intro w
          have ht_cases : obs 1 = t₀ ∨ obs 1 = t₁ := by
            cases hb : eT (obs 1) with
            | false => left; exact (eT.symm_apply_apply (obs 1)).symm.trans (congr_arg eT.symm hb)
            | true => right; exact (eT.symm_apply_apply (obs 1)).symm.trans (congr_arg eT.symm hb)
          rcases ht_cases with ht | ht
          · have h1 : M₁.Q ({1} : Finset (Fin 3)) (Function.update obs 0 w) = p w :=
              hQ1_dep M₁ _ _ (by simp [o_w]) (by simp [o_w, ht])
            have h2 : M₁.Q ({1} : Finset (Fin 3)) obs = p (obs 0) :=
              hQ1_dep M₁ _ _ (by simp [o_w]) (by simp [o_w, ht])
            rw [h1, h2, hall w]
          · have h1 : M₁.Q ({1} : Finset (Fin 3)) (Function.update obs 0 w) = 1 - p w := by
              have hs := hQ1_sum M₁ (Function.update obs 0 w)
              have heq_t : Function.update (Function.update obs 0 w) 1 t₁ = Function.update obs 0 w := by
                funext v; by_cases hv : v = 1
                · subst hv; simp [ht]
                · simp [Function.update_of_ne hv]
              rw [heq_t] at hs; linarith
            have h2 : M₁.Q ({1} : Finset (Fin 3)) obs = 1 - p (obs 0) := by
              have hs := hQ1_sum M₁ obs
              have heq_t : Function.update obs 1 t₁ = obs := by
                funext v; by_cases hv : v = 1
                · subst hv; simp [ht]
                · simp [Function.update_of_ne hv]
              have heq_0 : Function.update obs 1 t₀ = o_w (obs 0) := by
                funext v; by_cases hv : v = 1
                · subst hv; simp [o_w]
                · by_cases hv0 : v = 0
                  · subst hv0; simp [o_w]
                  · simp [o_w, Function.update_of_ne hv, Function.update_of_ne hv0]
              rw [heq_t, heq_0] at hs; linarith
            rw [h1, h2, hall w]
        · -- Case 2: ∃ w₁, p w₁ ≠ p (obs 0) → 2×2 invertible system!
          push_neg at hall
          rcases hall with ⟨w₁, hne_p⟩
          let a₁ := M₁.Q ({2} : Finset (Fin 3)) (Function.update obs 1 t₀)
          let b₁ := M₁.Q ({2} : Finset (Fin 3)) (Function.update obs 1 t₁)
          let a₂ := M₂.Q ({2} : Finset (Fin 3)) (Function.update obs 1 t₀)
          let b₂ := M₂.Q ({2} : Finset (Fin 3)) (Function.update obs 1 t₁)
          have hsys : ∀ w : D.Dom 0,
              p w * a₁ + (1 - p w) * b₁ = p w * a₂ + (1 - p w) * b₂ := by
            intro w
            have he := heq ({2}, {0}) (by simp [phaseInputs]) (Function.update obs 0 w)
            rw [(phase_equations M₁ _).1, (phase_equations M₂ _).1, hsumT, hsumT] at he
            have hq1_0 : ∀ (M : CausalModel phaseGraph D),
                M.Q ({1} : Finset (Fin 3)) (Function.update (Function.update obs 0 w) 1 t₀) =
                M.Q ({1} : Finset (Fin 3)) (o_w w) := fun _ => rfl
            have hq1_1 : ∀ (M : CausalModel phaseGraph D),
                M.Q ({1} : Finset (Fin 3)) (Function.update (Function.update obs 0 w) 1 t₁) =
                1 - M.Q ({1} : Finset (Fin 3)) (o_w w) := by
              intro M; linarith [hQ1_sum M (Function.update obs 0 w)]
            have hq2_0 : ∀ (M : CausalModel phaseGraph D),
                M.Q ({2} : Finset (Fin 3)) (Function.update (Function.update obs 0 w) 1 t₀) =
                M.Q ({2} : Finset (Fin 3)) (Function.update obs 1 t₀) := fun M =>
              hQ2_dep M _ _ (by simp) (by simp [Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
                Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)])
            have hq2_1 : ∀ (M : CausalModel phaseGraph D),
                M.Q ({2} : Finset (Fin 3)) (Function.update (Function.update obs 0 w) 1 t₁) =
                M.Q ({2} : Finset (Fin 3)) (Function.update obs 1 t₁) := fun M =>
              hQ2_dep M _ _ (by simp) (by simp [Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
                Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)])
            rw [hq1_0 M₁, hq1_1 M₁, hq1_0 M₂, hq1_1 M₂, hq2_0 M₁, hq2_1 M₁, hq2_0 M₂, hq2_1 M₂,
              ← hQ1_eq (o_w w)] at he
            exact he
          have h0 := hsys (obs 0)
          have h1 := hsys w₁
          have hdet_a : (p w₁ - p (obs 0)) * (a₁ - a₂) = 0 := by
            calc (p w₁ - p (obs 0)) * (a₁ - a₂)
                = (1 - p (obs 0)) * ((p w₁ * a₁ + (1 - p w₁) * b₁) - (p w₁ * a₂ + (1 - p w₁) * b₂)) -
                  (1 - p w₁) * ((p (obs 0) * a₁ + (1 - p (obs 0)) * b₁) -
                                (p (obs 0) * a₂ + (1 - p (obs 0)) * b₂)) := by ring
              _ = 0 := by rw [h1, h0]; ring
          have hdet_b : (p w₁ - p (obs 0)) * (b₁ - b₂) = 0 := by
            calc (p w₁ - p (obs 0)) * (b₁ - b₂)
                = p w₁ * ((p (obs 0) * a₁ + (1 - p (obs 0)) * b₁) -
                          (p (obs 0) * a₂ + (1 - p (obs 0)) * b₂)) -
                  p (obs 0) * ((p w₁ * a₁ + (1 - p w₁) * b₁) -
                               (p w₁ * a₂ + (1 - p w₁) * b₂)) := by ring
              _ = 0 := by rw [h1, h0]; ring
          have hne : p w₁ - p (obs 0) ≠ 0 := sub_ne_zero.mpr hne_p
          have ha : a₁ = a₂ := sub_eq_zero.mp ((mul_eq_zero.mp hdet_a).resolve_left hne)
          have hb : b₁ = b₂ := sub_eq_zero.mp ((mul_eq_zero.mp hdet_b).resolve_left hne)
          have ht_cases : obs 1 = t₀ ∨ obs 1 = t₁ := by
            cases hb' : eT (obs 1) with
            | false => left; exact (eT.symm_apply_apply (obs 1)).symm.trans (congr_arg eT.symm hb')
            | true => right; exact (eT.symm_apply_apply (obs 1)).symm.trans (congr_arg eT.symm hb')
          rcases ht_cases with ht | ht
          · have hupd : Function.update obs 1 t₀ = obs := by
              funext v; by_cases hv : v = 1
              · subst hv; simp [ht]
              · simp [Function.update_of_ne hv]
            dsimp only [a₁, a₂] at ha; rwa [hupd] at ha
          · have hupd : Function.update obs 1 t₁ = obs := by
              funext v; by_cases hv : v = 1
              · subst hv; simp [ht]
              · simp [Function.update_of_ne hv]
            dsimp only [b₁, b₂] at hb; rwa [hupd] at hb
    · -- |D(2)| = 1
      have h2_one : ∀ (M : CausalModel phaseGraph D), M.Q ({2} : Finset (Fin 3)) obs = 1 := by
        intro M
        have hs := M.sum_Q_sink (C := ({2} : Finset (Fin 3))) (w := 2) (by decide)
          (fun c hc => by have hc2 := Finset.mem_singleton.mp hc; subst hc2; simp [phaseGraph]) obs
        rw [Finset.erase_singleton, M.Q_empty] at hs
        rw [Finset.sum_eq_single (obs 2)] at hs
        · rwa [Function.update_eq_self] at hs
        · intro s _ hs'; exact absurd (Fintype.card_le_one_iff.mp (le_of_eq hS1) s (obs 2)) hs'
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h2_one M₁, h2_one M₂]

/-- **Corollary (Uniform-Domain Binary-vs-Ternary Phase Transition)**:
    Even when EVERY variable has the exact same cardinality `k + 1` (`uniformFinDom (Fin 3) k`),
    `Q[{S}]` is identifiable from `phaseInputs` over `𝕄⁺(phaseGraph)` iff `k + 1 ≤ 2`! -/
theorem phase_uniform_domain_transition (k : ℕ) :
    PGIdentifiableOn phaseGraph (uniformFinDom (Fin 3) k) phaseInputs
      ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) ↔ k + 1 ≤ 2 := by
  rw [phase_identifiable_iff_card]
  simp only [uniformFinDom, Fintype.card_fin]
  omega

/-- **Formal Refutation of Purely Graphical Completeness on Fixed Domains**:
    No purely graphical criterion `F(G, 𝒟, X, Y)` (independent of domain cardinalities)
    can decide fixed-domain partial-scope identifiability, even restricted to uniform
    domains `Fin (k + 1)` with `k + 1 ≥ 2`! -/
theorem no_graphical_criterion_fixed_domains :
    ¬ ∃ F : SemiMarkovianGraph (Fin 3) Unit →
            Finset (Finset (Fin 3) × Finset (Fin 3)) →
            Finset (Fin 3) → Finset (Fin 3) → Prop,
      ∀ (k : ℕ) (G : SemiMarkovianGraph (Fin 3) Unit) (𝒟 X Y),
        1 ≤ k → (F G 𝒟 X Y ↔ PGIdentifiableOn G (uniformFinDom (Fin 3) k) 𝒟 X Y) := by
  rintro ⟨F, hF⟩
  have h2 := (hF 1 phaseGraph phaseInputs {2} {0, 1} (by omega)).mpr
    ((phase_uniform_domain_transition 1).mpr (by omega))
  have h3 := (hF 2 phaseGraph phaseInputs {2} {0, 1} (by omega)).mp h2
  have h3_false := (phase_uniform_domain_transition 2).mp h3
  omega

/-! ### Part 2: Strict Separation of Everywhere (`𝕄⁺`) vs. Generic Identifiability -/

/-- **Generic Recovery via Left-Invertibility on `phaseGraph`**:
    For ANY finite domain `D` (including `Fin 3`, where everywhere-identifiability fails!),
    whenever `M₁`'s transition matrix `P(T | W)` admits a left inverse `L`, any positive `M₂`
    matching `M₁` on `phaseInputs` MUST agree with `M₁` on `Q[{S}]`! -/
theorem phase_generic_identifiable_of_left_inv {D : ObsDomain (Fin 3)}
    {M₁ M₂ : CausalModel phaseGraph D}
    (_hpos₁ : M₁.IsPositive) (hpos₂ : M₂.IsPositive)
    (heq : ∀ p ∈ phaseInputs, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs)
    (obs : ObsAssign D)
    (L : D.Dom 0 → ℝ)
    (hL : ∀ t : D.Dom 1,
      ∑ w : D.Dom 0, L w * M₁.Q ({1} : Finset (Fin 3)) (Function.update (Function.update obs 0 w) 1 t) =
      if t = obs 1 then 1 else 0) :
    M₁.Q ({2} : Finset (Fin 3)) obs = M₂.Q ({2} : Finset (Fin 3)) obs := by
  have hQ1_eq := (phase_agree_Q0_Q1 hpos₂ heq).2
  have hQ2_dep : ∀ (M : CausalModel phaseGraph D) (w : D.Dom 0) (t : D.Dom 1),
      M.Q ({2} : Finset (Fin 3)) (Function.update (Function.update obs 0 w) 1 t) =
      M.Q ({2} : Finset (Fin 3)) (Function.update obs 1 t) := by
    intro M w t
    apply M.Q_depends_on_set_and_pa {2}
    · intro v hv; rw [Finset.mem_singleton.mp hv]
      simp [Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    · intro v hv u hu
      rw [Finset.mem_singleton.mp hv] at hu
      have hu1 : u = 1 := by fin_cases u <;> simp [phaseGraph] at hu ⊢
      rw [hu1]; simp
  have hsum_eq : ∀ (M : CausalModel phaseGraph D),
      (∀ o, M.Q ({1} : Finset (Fin 3)) o = M₁.Q ({1} : Finset (Fin 3)) o) →
      (∑ w : D.Dom 0, L w * M.QXY ({2} : Finset (Fin 3)) ({0} : Finset (Fin 3)) (Function.update obs 0 w)) =
      M.Q ({2} : Finset (Fin 3)) obs := by
    intro M hM1
    have h1 : ∀ w : D.Dom 0,
        L w * M.QXY ({2} : Finset (Fin 3)) ({0} : Finset (Fin 3)) (Function.update obs 0 w) =
        ∑ t : D.Dom 1,
          (L w * M₁.Q ({1} : Finset (Fin 3)) (Function.update (Function.update obs 0 w) 1 t)) *
          M.Q ({2} : Finset (Fin 3)) (Function.update obs 1 t) := by
      intro w
      rw [(phase_equations M (Function.update obs 0 w)).1, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro t _
      rw [hM1, hQ2_dep M w t, mul_assoc]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ t : D.Dom 1,
        (∑ w : D.Dom 0,
          (L w * M₁.Q ({1} : Finset (Fin 3)) (Function.update (Function.update obs 0 w) 1 t)) *
          M.Q ({2} : Finset (Fin 3)) (Function.update obs 1 t)) =
        (if t = obs 1 then 1 else 0) * M.Q ({2} : Finset (Fin 3)) (Function.update obs 1 t) := by
      intro t; rw [← Finset.sum_mul, hL t]
    simp_rw [h2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
      Function.update_eq_self]
  have h_all : (∑ w : D.Dom 0, L w * M₁.QXY ({2} : Finset (Fin 3)) ({0} : Finset (Fin 3)) (Function.update obs 0 w)) =
      (∑ w : D.Dom 0, L w * M₂.QXY ({2} : Finset (Fin 3)) ({0} : Finset (Fin 3)) (Function.update obs 0 w)) := by
    apply Finset.sum_congr rfl; intro w _
    rw [heq ({2}, {0}) (by simp [phaseInputs]) _]
  rw [hsum_eq M₁ (fun _ => rfl), hsum_eq M₂ (fun o => (hQ1_eq o).symm)] at h_all
  exact h_all

/-- **Explicit Ternary Separation (`uniformFinDom (Fin 3) 2`, i.e., `|W| = |T| = |S| = 3`)**:
    1. Everywhere-identifiability (`PGIdentifiableOn`) FAILS on `Fin 3`,
    2. YET there exists a strictly positive ternary model `M₁` on `Fin 3` whose `Q[{S}]` IS uniquely
       determined by `phaseInputs` across ALL positive ternary models `M₂`! -/
theorem phase_ternary_everywhere_vs_generic :
    ¬ PGIdentifiableOn phaseGraph (uniformFinDom (Fin 3) 2) phaseInputs
        ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) ∧
    ∃ M₁ : CausalModel phaseGraph (uniformFinDom (Fin 3) 2),
      M₁.IsPositive ∧
      ∀ M₂ : CausalModel phaseGraph (uniformFinDom (Fin 3) 2),
        M₂.IsPositive →
        (∀ p ∈ phaseInputs, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs) →
        ∀ obs, M₁.Q ({2} : Finset (Fin 3)) obs = M₂.Q ({2} : Finset (Fin 3)) obs := by
  refine ⟨by rw [phase_uniform_domain_transition]; omega, ?_⟩
  let D := uniformFinDom (Fin 3) 2
  let M₁ : CausalModel phaseGraph D :=
    { DomU := fun _ => Fin 2, finU := fun _ => inferInstance, decU := fun _ => inferInstance, nonemptyU := fun _ => ⟨0⟩
      pU := fun _ _ => 1 / 2, pU_nonneg := fun _ _ => by norm_num, pU_sum_one := fun _ => by simp
      pV := fun v obs _ =>
        match v with
        | ⟨0, _⟩ => 1 / 3
        | ⟨1, _⟩ => if obs 1 = obs 0 then (1 : ℝ) / 2 else 1 / 4
        | ⟨2, _⟩ => 1 / 3
      pV_nonneg := fun v obs _ => by fin_cases v <;> dsimp only <;> (try split_ifs) <;> norm_num
      pV_local := fun v o₁ o₂ _ _ hv hdir _ => by
        fin_cases v
        · rfl
        · have hv' : o₁ 1 = o₂ 1 := hv
          have h0 := hdir 0 (by simp [phaseGraph]); dsimp only; rw [hv', h0]
        · rfl
      pV_sum_one := fun v obs _ => by
        fin_cases v
        · dsimp only [D, uniformFinDom]; rw [Fin.sum_univ_three]; norm_num
        · rw [show (⟨1, by omega⟩ : Fin 3) = 1 from rfl]
          dsimp only [D, uniformFinDom]
          rw [Fin.sum_univ_three]
          simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)]
          generalize obs 0 = w; fin_cases w <;> simp <;> norm_num
        · dsimp only [D, uniformFinDom]; rw [Fin.sum_univ_three]; norm_num }
  have hpos₁ : M₁.IsPositive := by
    intro obs; unfold CausalModel.Pobs CausalModel.Q
    apply Finset.sum_pos
    · intro lat _; apply mul_pos
      · apply Finset.prod_pos; intro v _
        fin_cases v <;> dsimp only [M₁] <;> (try split_ifs) <;> norm_num
      · apply Finset.prod_pos; intro _; norm_num
    · exact Finset.univ_nonempty
  refine ⟨M₁, hpos₁, fun M₂ hpos₂ heq obs => ?_⟩
  -- Explicit exact inverse of the 3×3 matrix [[1/2, 1/4, 1/4], [1/4, 1/2, 1/4], [1/4, 1/4, 1/2]]:
  -- L(w) = 3 if w = obs 1 else -1!
  apply phase_generic_identifiable_of_left_inv hpos₁ hpos₂ heq obs
    (fun w => if w = obs 1 then (3 : ℝ) else -1)
  intro t
  have hQ1 : ∀ o, M₁.Q ({1} : Finset (Fin 3)) o = if o 1 = o 0 then (1 : ℝ) / 2 else 1 / 4 := by
    intro o; unfold CausalModel.Q
    let e : (Unit → Fin 2) ≃ Fin 2 := ⟨fun g => g (), fun x _ => x, fun g => by funext ⟨⟩; rfl, fun _ => rfl⟩
    rw [Fintype.sum_equiv e _ (fun _ => (if o 1 = o 0 then (1 : ℝ) / 2 else 1 / 4) * (1 / 2))
      (fun g => by simp [M₁, Fintype.prod_unique]), Fin.sum_univ_two]
    ring
  simp_rw [hQ1, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Function.update_self]
  dsimp only [D, uniformFinDom]
  rw [Fin.sum_univ_three]
  generalize obs 1 = t₀
  fin_cases t <;> fin_cases t₀ <;>
    simp only [Fin.ext_iff, show (0 : Fin 3).val = 0 from rfl, show (1 : Fin 3).val = 1 from rfl,
      show (2 : Fin 3).val = 2 from rfl] <;> norm_num

/-! ### Part 3: Universal Parent-Visibility Necessary Theorem (Binary & Unrestricted Domains) -/

section ParentVisibility

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- The set of observed parents of `S` strictly outside `S`. -/
def paOut (G : SemiMarkovianGraph V U) (S : Finset V) : Finset V :=
  Finset.univ.filter (fun p => p ∉ S ∧ ∃ s ∈ S, G.dir p s)

/-- Uniform binary domain `Bool` for every vertex. -/
abbrev binObsDom (V : Type) : ObsDomain V where
  Dom _ := Bool
  fin _ := inferInstance
  dec _ := inferInstance
  nonempty _ := ⟨false⟩

private def chiB (b : Bool) : ℝ := if b then -1 else 1

private lemma prod_chiB_pm_one {α : Type*} [DecidableEq α] (s : Finset α) (f : α → Bool) :
    ∏ a ∈ s, chiB (f a) = 1 ∨ ∏ a ∈ s, chiB (f a) = -1 := by
  induction s using Finset.induction_on with
  | empty => left; simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rcases ih with h | h <;> rw [h] <;> cases f a <;> simp [chiB]

/-- **Universal Parent-Visibility Necessary Theorem (Cases 3 & 4)**:
    For ANY semi-Markovian graph `G`, ANY single c-component `S`, and ANY partial-scope family `𝒟`,
    if NO single input `(Xᵢ, Yᵢ) ∈ 𝒟` covers both `S ⊆ Xᵢ` AND `paOut G S ⊆ Xᵢ ∪ Yᵢ`,
    then `Q[S]` is NOT identifiable from `𝒟` — **even on binary domains** (and hence also NOT on
    unrestricted domains)! -/
theorem not_QPGIdentifiableOn_bin_of_no_parent_covering {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {S : Finset V}
    (hS : G.IsSingleCComp S)
    (hno : ∀ p ∈ 𝒟, ¬ (S ⊆ p.1 ∧ paOut G S ⊆ p.1 ∪ p.2)) :
    ¬ PGIdentifiableOn G (binObsDom V) 𝒟 S (Finset.univ \ S) := by
  classical
  intro hid
  rcases hS.1 with ⟨v₀, hv₀S⟩
  let P_S := paOut G S
  -- Assign each parent p ∈ P_S to one child childOf p ∈ S with G.dir p (childOf p)
  have hch_ex : ∀ p : V, p ∈ P_S → ∃ s ∈ S, G.dir p s :=
    fun p hp => (Finset.mem_filter.mp hp).2.2
  let childOf (p : V) : V := if hp : p ∈ P_S then (hch_ex p hp).choose else v₀
  have hchild_mem : ∀ p ∈ P_S, childOf p ∈ S := fun p hp => by
    dsimp only [childOf]; rw [dif_pos hp]; exact (hch_ex p hp).choose_spec.1
  have hchild_dir : ∀ p ∈ P_S, G.dir p (childOf p) := fun p hp => by
    dsimp only [childOf]; rw [dif_pos hp]; exact (hch_ex p hp).choose_spec.2
  let parChi (v : V) (obs : V → Bool) : ℝ :=
    ∏ p ∈ P_S.filter (fun p => childOf p = v), chiB (obs p)
  let coeff (sn : Bool) (v : V) : ℝ := if sn ∧ v = v₀ then -(1 / 2) else 1 / 2
  let mkModel (sn : Bool) : CausalModel G (binObsDom V) :=
    { DomU := fun _ => Bool, finU := fun _ => inferInstance, decU := fun _ => inferInstance, nonemptyU := fun _ => ⟨false⟩
      pU := fun _ _ => 1 / 2, pU_nonneg := fun _ _ => by norm_num, pU_sum_one := fun _ => by simp
      pV := fun v obs lat =>
        if v ∈ S then
          ((1 : ℝ) / 2) * (1 + coeff sn v * chiB (obs v) * parChi v obs *
            ∏ u ∈ (G.uIn S).filter (fun u => G.uHasChild u v), chiB (lat u))
        else (1 : ℝ) / 2
      pV_nonneg := fun v obs lat => by
        split_ifs with hv
        · have h1 := prod_chiB_pm_one ((G.uIn S).filter (fun u => G.uHasChild u v)) lat
          have h2 := prod_chiB_pm_one (P_S.filter (fun p => childOf p = v)) obs
          have hcv : coeff sn v = 1 / 2 ∨ coeff sn v = -(1 / 2) := by
            dsimp only [coeff]; split_ifs
            · exact Or.inr rfl
            · exact Or.inl rfl
          dsimp only [parChi]
          rcases h1 with hp1 | hp1 <;> rcases h2 with hp2 | hp2 <;> rcases hcv with hc | hc <;>
            · rw [hp1, hp2, hc]; cases obs v <;> norm_num [chiB]
        · norm_num
      pV_local := fun v o₁ o₂ l₁ l₂ hv hdir hlat => by
        split_ifs with hvS
        · rw [hv]
          have hpar : parChi v o₁ = parChi v o₂ := by
            apply Finset.prod_congr rfl; intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hpP, hch⟩
            have hd : G.dir p v := hch ▸ hchild_dir p hpP
            rw [hdir p hd]
          rw [hpar]
          congr 3
          apply Finset.prod_congr rfl; intro u hu
          rw [hlat u (Finset.mem_filter.mp hu).2]
        · rfl
      pV_sum_one := fun v obs lat => by
        by_cases hvS : v ∈ S
        · have hpar_upd : ∀ b : Bool, parChi v (Function.update obs v b) = parChi v obs := by
            intro b; apply Finset.prod_congr rfl; intro p hp
            have hp_notS : p ∉ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
            have hpv : p ≠ v := fun h => hp_notS (h ▸ hvS)
            rw [Function.update_of_ne hpv]
          rw [Fintype.sum_bool]
          simp only [if_pos hvS, Function.update_self, hpar_upd]
          dsimp only [chiB]; norm_num; ring
        · rw [Fintype.sum_bool]; simp only [if_neg hvS]; norm_num }
  have hpos : ∀ sn : Bool, (mkModel sn).IsPositive := by
    intro sn obs; unfold CausalModel.Pobs CausalModel.Q
    apply Finset.sum_pos
    · intro lat _; apply mul_pos
      · apply Finset.prod_pos; intro v _
        dsimp only [mkModel]; split_ifs with hv
        · have h1 := prod_chiB_pm_one ((G.uIn S).filter (fun u => G.uHasChild u v)) lat
          have h2 := prod_chiB_pm_one (P_S.filter (fun p => childOf p = v)) obs
          have hcv : coeff sn v = 1 / 2 ∨ coeff sn v = -(1 / 2) := by
            dsimp only [coeff]; split_ifs
            · exact Or.inr rfl
            · exact Or.inl rfl
          dsimp only [parChi]
          rcases h1 with hp1 | hp1 <;> rcases h2 with hp2 | hp2 <;> rcases hcv with hc | hc <;>
            · rw [hp1, hp2, hc]; cases obs v <;> norm_num [chiB]
        · norm_num
      · apply Finset.prod_pos; intro _; norm_num
    · exact Finset.univ_nonempty
  -- Walsh-Hadamard expectation lemma
  have hexp : ∀ T : Finset V, T ⊆ S →
      (∑ lat : (U → Bool),
        (∏ v ∈ T, ∏ u ∈ (G.uIn S).filter (fun u => G.uHasChild u v), chiB (lat u)) *
        (∏ _u : U, ((1 : ℝ) / 2))) =
      if T = ∅ ∨ T = S then 1 else 0 := by
    intro T hTS
    have hswap : ∀ lat : (U → Bool),
        (∏ v ∈ T, ∏ u ∈ (G.uIn S).filter (fun u => G.uHasChild u v), chiB (lat u)) =
        ∏ u : U,
          (if u ∈ G.uIn S ∧ (G.uChild₁ u ∈ T ↔ ¬ G.uChild₂ u ∈ T) then chiB (lat u) else 1) := by
      intro lat
      have hstep1 : (∏ v ∈ T, ∏ u ∈ (G.uIn S).filter (fun u => G.uHasChild u v), chiB (lat u)) =
          ∏ v ∈ T, ∏ u : U, (if u ∈ G.uIn S ∧ G.uHasChild u v then chiB (lat u) else 1) := by
        apply Finset.prod_congr rfl; intro v _
        rw [← Finset.prod_filter]; congr 1; ext u; simp
      rw [hstep1, Finset.prod_comm]
      apply Finset.prod_congr rfl; intro u _
      by_cases hu : u ∈ G.uIn S
      · have hsub_pair : (T.filter (fun v => G.uHasChild u v)) =
            ({G.uChild₁ u, G.uChild₂ u} : Finset V).filter (fun v => v ∈ T) := by
          ext v; constructor
          · intro h; rcases Finset.mem_filter.mp h with ⟨hvT, hch⟩
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_insert.mpr (hch.imp Eq.symm (fun h => Finset.mem_singleton.mpr h.symm)), hvT⟩
          · intro h; rcases Finset.mem_filter.mp h with ⟨hch, hvT⟩
            rcases Finset.mem_insert.mp hch with rfl | h2
            · exact Finset.mem_filter.mpr ⟨hvT, Or.inl rfl⟩
            · exact Finset.mem_filter.mpr ⟨hvT, Or.inr (Finset.mem_singleton.mp h2).symm⟩
        have h1 : (∏ v ∈ T, if u ∈ G.uIn S ∧ G.uHasChild u v then chiB (lat u) else 1) =
            ∏ v ∈ T.filter (fun v => G.uHasChild u v), chiB (lat u) := by
          rw [← Finset.prod_filter]; congr 1; ext v; simp [hu]
        rw [h1, hsub_pair, Finset.filter_insert, Finset.filter_singleton]
        by_cases h1T : G.uChild₁ u ∈ T <;> by_cases h2T : G.uChild₂ u ∈ T
        · simp [h1T, h2T, hu, G.uChild_ne u]; cases lat u <;> simp [chiB]
        · simp [h1T, h2T, hu]
        · simp [h1T, h2T, hu]
        · simp [h1T, h2T, hu]
      · simp [hu]
    simp_rw [hswap, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (u : U) (b : Bool) =>
      (if u ∈ G.uIn S ∧ (G.uChild₁ u ∈ T ↔ ¬ G.uChild₂ u ∈ T) then chiB b else 1) * ((1 : ℝ) / 2))]
    have hfac : ∀ u : U,
        (∑ b : Bool, (if u ∈ G.uIn S ∧ (G.uChild₁ u ∈ T ↔ ¬ G.uChild₂ u ∈ T) then chiB b else 1) *
          ((1 : ℝ) / 2)) =
        if u ∈ G.uIn S ∧ (G.uChild₁ u ∈ T ↔ ¬ G.uChild₂ u ∈ T) then 0 else 1 := by
      intro u; split_ifs
      · simp [chiB]
      · simp
    simp_rw [hfac]
    split_ifs with htriv
    · apply Finset.prod_eq_one; intro u _; rw [if_neg]; rintro ⟨hu, hcross⟩
      rcases htriv with rfl | rfl
      · simp at hcross
      · have h12 := (Finset.mem_filter.mp hu).2; simp [h12.1, h12.2] at hcross
    · push_neg at htriv
      have hTne : T.Nonempty := htriv.1
      have hSTne : (S \ T).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        exact htriv.2 (Finset.Subset.antisymm hTS (Finset.sdiff_eq_empty_iff_subset.mp hemp))
      rcases hTne with ⟨x, hxT⟩; rcases hSTne with ⟨y, hyST⟩
      have hyS : y ∈ S := (Finset.mem_sdiff.mp hyST).1
      have hyT : y ∉ T := (Finset.mem_sdiff.mp hyST).2
      have hpath := G.isConnectedBy_uIn_of_isSingleCComp hS x (hTS hxT) y hyS
      have hcross_ex : ∀ z, Relation.ReflTransGen (G.edgeAdj (G.uIn S) S) x z → z ∉ T →
          ∃ u ∈ G.uIn S, (G.uChild₁ u ∈ T ↔ ¬ G.uChild₂ u ∈ T) := by
        intro z hp
        induction hp with
        | refl => intro hxNot; exact absurd hxT hxNot
        | @tail a b _ hab ih =>
          intro hbT
          by_cases haT : a ∈ T
          · rcases hab with ⟨_, _, u, hu, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact ⟨u, hu, by simp [haT, hbT]⟩
            · exact ⟨u, hu, by simp [haT, hbT]⟩
          · exact ih haT
      rcases hcross_ex y hpath hyT with ⟨u, hu, hcross⟩
      exact Finset.prod_eq_zero (Finset.mem_univ u) (if_pos ⟨hu, hcross⟩)
  -- Product of parChi over S equals ∏ p ∈ P_S, chiB (obs p)
  have hpar_prod : ∀ obs : V → Bool, ∏ v ∈ S, parChi v obs = ∏ p ∈ P_S, chiB (obs p) := by
    intro obs
    exact Finset.prod_fiberwise_of_maps_to (fun p hp => hchild_mem p hp) (fun p => chiB (obs p))
  -- Closed-form Q[A]
  have hQ_formula : ∀ (sn : Bool) (A : Finset V) (obs : V → Bool),
      (mkModel sn).Q A obs =
        ((1 : ℝ) / 2) ^ A.card *
          (1 + if S ⊆ A then
            (∏ v ∈ S, coeff sn v * chiB (obs v)) * (∏ p ∈ P_S, chiB (obs p))
          else 0) := by
    intro sn A obs
    unfold CausalModel.Q
    have hprod_split : ∀ lat : (U → Bool),
        (∏ v ∈ A, (mkModel sn).pV v obs lat) =
        ((1 : ℝ) / 2) ^ A.card *
          ∑ T ∈ (A ∩ S).powerset,
            (∏ v ∈ T, (coeff sn v * chiB (obs v) * parChi v obs)) *
            (∏ v ∈ T, ∏ u ∈ (G.uIn S).filter (fun u => G.uHasChild u v), chiB (lat u)) := by
      intro lat
      have hpart : A = (A ∩ S) ∪ (A \ S) := by ext v; simp
      have hdisj : Disjoint (A ∩ S) (A \ S) :=
        Finset.disjoint_left.mpr (fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)
      conv_lhs => rw [hpart, Finset.prod_union hdisj]
      have hnotS : ∏ v ∈ A \ S, (mkModel sn).pV v obs lat = ((1 : ℝ) / 2) ^ (A \ S).card := by
        have h1 : ∀ v ∈ A \ S, (mkModel sn).pV v obs lat = (1 : ℝ) / 2 :=
          fun v hv => if_neg (Finset.mem_sdiff.mp hv).2
        rw [Finset.prod_congr rfl h1, Finset.prod_const]
      have hinS : ∏ v ∈ A ∩ S, (mkModel sn).pV v obs lat =
          ((1 : ℝ) / 2) ^ (A ∩ S).card *
            ∑ T ∈ (A ∩ S).powerset,
              (∏ v ∈ T, (coeff sn v * chiB (obs v) * parChi v obs)) *
              (∏ v ∈ T, ∏ u ∈ (G.uIn S).filter (fun u => G.uHasChild u v), chiB (lat u)) := by
        have h2 : ∏ v ∈ A ∩ S, (mkModel sn).pV v obs lat =
            ∏ v ∈ A ∩ S, (((1 : ℝ) / 2) *
              ((coeff sn v * chiB (obs v) * parChi v obs) *
                (∏ u ∈ (G.uIn S).filter (fun u => G.uHasChild u v), chiB (lat u)) + 1)) := by
          apply Finset.prod_congr rfl; intro v hv
          simp only [mkModel, if_pos (Finset.mem_inter.mp hv).2, add_comm]
        rw [h2, Finset.prod_mul_distrib, Finset.prod_const]
        congr 1; rw [Finset.prod_add]
        apply Finset.sum_congr rfl; intro T _
        simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib]
      rw [hnotS, hinS]
      have hcard : A.card = (A ∩ S).card + (A \ S).card := by
        conv_lhs => rw [hpart, Finset.card_union_of_disjoint hdisj]
      rw [hcard, pow_add]; ring
    have hstep_sum :
        (∑ lat : (U → Bool),
          (∏ v ∈ A, (mkModel sn).pV v obs lat) * ∏ u : U, (mkModel sn).pU u (lat u)) =
        ((1 : ℝ) / 2) ^ A.card *
          ∑ T ∈ (A ∩ S).powerset,
            ∑ lat : (U → Bool),
              (∏ v ∈ T, (coeff sn v * chiB (obs v) * parChi v obs)) *
              (∏ v ∈ T, ∏ u ∈ (G.uIn S).filter (fun u => G.uHasChild u v), chiB (lat u)) *
              ∏ _u : U, ((1 : ℝ) / 2) := by
      have h1 : ∀ lat : (U → Bool),
          (∏ v ∈ A, (mkModel sn).pV v obs lat) * ∏ u : U, (mkModel sn).pU u (lat u) =
          ((1 : ℝ) / 2) ^ A.card *
            ∑ T ∈ (A ∩ S).powerset,
              (∏ v ∈ T, (coeff sn v * chiB (obs v) * parChi v obs)) *
              (∏ v ∈ T, ∏ u ∈ (G.uIn S).filter (fun u => G.uHasChild u v), chiB (lat u)) *
              ∏ _u : U, ((1 : ℝ) / 2) := by
        intro lat; rw [hprod_split lat]; dsimp only [mkModel]
        rw [mul_assoc, Finset.sum_mul]
      rw [Finset.sum_congr rfl (fun lat _ => h1 lat), ← Finset.mul_sum, Finset.sum_comm]
    rw [hstep_sum]
    congr 1
    have hT_eval : ∀ T ∈ (A ∩ S).powerset,
        (∑ lat : (U → Bool),
          (∏ v ∈ T, coeff sn v * chiB (obs v) * parChi v obs) *
          (∏ v ∈ T, ∏ u ∈ (G.uIn S).filter (fun u => G.uHasChild u v), chiB (lat u)) *
          ∏ _u : U, ((1 : ℝ) / 2)) =
        if T = ∅ ∨ T = S then ∏ v ∈ T, (coeff sn v * chiB (obs v) * parChi v obs) else 0 := by
      intro T hT
      have hTS : T ⊆ S := Finset.Subset.trans (Finset.mem_powerset.mp hT) Finset.inter_subset_right
      have hpull : ∀ lat : (U → Bool),
          (∏ v ∈ T, coeff sn v * chiB (obs v) * parChi v obs) *
          (∏ v ∈ T, ∏ u ∈ (G.uIn S).filter (fun u => G.uHasChild u v), chiB (lat u)) *
          ∏ _u : U, ((1 : ℝ) / 2) =
          (∏ v ∈ T, coeff sn v * chiB (obs v) * parChi v obs) *
          ((∏ v ∈ T, ∏ u ∈ (G.uIn S).filter (fun u => G.uHasChild u v), chiB (lat u)) *
           ∏ _u : U, ((1 : ℝ) / 2)) := fun _ => mul_assoc _ _ _
      rw [Finset.sum_congr rfl (fun lat _ => hpull lat), ← Finset.mul_sum, hexp T hTS]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hT_eval]
    have hSne : S ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hS.1
    by_cases hSA : S ⊆ A
    · rw [if_pos hSA]
      have hAS : S ∈ (A ∩ S).powerset := Finset.mem_powerset.mpr (Finset.subset_inter hSA Finset.Subset.rfl)
      have h0 : (∅ : Finset V) ∈ (A ∩ S).powerset := Finset.empty_mem_powerset _
      rw [← Finset.add_sum_erase _ _ h0, if_pos (Or.inl rfl), Finset.prod_empty]
      have hS_er : S ∈ (A ∩ S).powerset.erase ∅ := Finset.mem_erase.mpr ⟨hSne, hAS⟩
      rw [← Finset.add_sum_erase _ _ hS_er, if_pos (Or.inr rfl)]
      have hrest : ∑ T ∈ ((A ∩ S).powerset.erase ∅).erase S,
          (if T = ∅ ∨ T = S then ∏ v ∈ T, coeff sn v * chiB (obs v) * parChi v obs else 0) = 0 := by
        apply Finset.sum_eq_zero; intro T hT
        have hneS : T ≠ S := (Finset.mem_erase.mp hT).1
        have hne0 : T ≠ ∅ := (Finset.mem_erase.mp (Finset.mem_erase.mp hT).2).1
        rw [if_neg (fun h => h.elim hne0 hneS)]
      rw [hrest, add_zero, Finset.prod_mul_distrib, hpar_prod obs]
    · rw [if_neg hSA, add_zero]
      have h0 : (∅ : Finset V) ∈ (A ∩ S).powerset := Finset.empty_mem_powerset _
      rw [Finset.sum_eq_single ∅]
      · simp
      · intro T hT hne0; rw [if_neg]; rintro (rfl | rfl)
        · exact hne0 rfl
        · exact hSA (Finset.Subset.trans (Finset.mem_powerset.mp hT) Finset.inter_subset_left)
      · intro h; exact absurd h0 h
  -- Both models agree on EVERY (X, Y) ∈ 𝒟!
  have hagree : ∀ p ∈ 𝒟, ∀ obs, (mkModel false).QXY p.1 p.2 obs = (mkModel true).QXY p.1 p.2 obs := by
    rintro ⟨X, Y⟩ hXY obs
    have hnotcov := hno (X, Y) hXY
    rw [(mkModel false).QXY_eq_sumOver, (mkModel true).QXY_eq_sumOver]
    by_cases hSY : S ⊆ Finset.univ \ Y
    · -- Either ∃ z ∈ S \ X or ∃ z ∈ P_S \ (X ∪ Y); in both cases z ∈ univ \ (X ∪ Y)!
      have hkill : ∃ z ∈ Finset.univ \ (X ∪ Y), z ∈ S ∨ z ∈ P_S := by
        by_contra hnone; push_neg at hnone
        apply hnotcov; constructor
        · intro s hs
          by_contra hsX
          have hsY : s ∉ Y := (Finset.mem_sdiff.mp (hSY hs)).2
          have hsW : s ∈ Finset.univ \ (X ∪ Y) := by simp [hsX, hsY]
          exact (hnone s hsW).1 hs
        · intro p hp
          by_contra hpXY
          have hpW : p ∈ Finset.univ \ (X ∪ Y) := by simp [hpXY]
          exact (hnone p hpW).2 hp
      rcases hkill with ⟨z, hzW, hzSP⟩
      -- Show for BOTH sn that sumOver (univ \ (X ∪ Y)) of the parity term is 0!
      have hval_const : ∀ sn : Bool,
          CausalModel.sumOver (Finset.univ \ (X ∪ Y)) ((mkModel sn).Q (Finset.univ \ Y)) obs =
          CausalModel.sumOver (Finset.univ \ (X ∪ Y)) (fun _ => ((1 : ℝ) / 2) ^ (Finset.univ \ Y).card) obs := by
        intro sn
        have hdecomp : ∀ o : V → Bool,
            (mkModel sn).Q (Finset.univ \ Y) o =
            ((1 : ℝ) / 2) ^ (Finset.univ \ Y).card +
            ((1 : ℝ) / 2) ^ (Finset.univ \ Y).card *
              ((∏ v ∈ S, coeff sn v * chiB (o v)) * (∏ p ∈ P_S, chiB (o p))) := by
          intro o; rw [hQ_formula sn (Finset.univ \ Y) o, if_pos hSY]; ring
        have hsum_add : ∀ (Z : Finset V) (f g : ObsAssign (binObsDom V) → ℝ) (o : ObsAssign (binObsDom V)),
            CausalModel.sumOver Z (fun o' => f o' + g o') o =
            CausalModel.sumOver Z f o + CausalModel.sumOver Z g o := by
          intro Z f g o; unfold CausalModel.sumOver; exact Finset.sum_add_distrib
        rw [CausalModel.sumOver_congr (fun o _ => hdecomp o), hsum_add]
        suffices h0 : CausalModel.sumOver (Finset.univ \ (X ∪ Y))
            (fun o => ((1 : ℝ) / 2) ^ (Finset.univ \ Y).card *
              ((∏ v ∈ S, coeff sn v * chiB (o v)) * (∏ p ∈ P_S, chiB (o p)))) obs = 0 by
          rw [h0, add_zero]
        have hins : Finset.univ \ (X ∪ Y) = insert z ((Finset.univ \ (X ∪ Y)).erase z) :=
          (Finset.insert_erase hzW).symm
        rw [hins, CausalModel.sumOver_insert (Finset.notMem_erase z _)]
        have hinner0 : ∀ o : V → Bool,
            (∑ b : Bool, ((1 : ℝ) / 2) ^ (Finset.univ \ Y).card *
              ((∏ v ∈ S, coeff sn v * chiB (Function.update o z b v)) *
               (∏ p ∈ P_S, chiB (Function.update o z b p)))) = 0 := by
          intro o
          rcases hzSP with hzS | hzP
          · have hzNotP : z ∉ P_S := fun h => (Finset.mem_filter.mp h).2.1 hzS
            have hP_indep : ∀ b : Bool, ∏ p ∈ P_S, chiB (Function.update o z b p) = ∏ p ∈ P_S, chiB (o p) := by
              intro b; apply Finset.prod_congr rfl; intro p hp
              rw [Function.update_of_ne (fun h : p = z => hzNotP (h ▸ hp))]
            have hS_split : ∀ b : Bool,
                ∏ v ∈ S, coeff sn v * chiB (Function.update o z b v) =
                (coeff sn z * chiB b) * ∏ v ∈ S.erase z, coeff sn v * chiB (o v) := by
              intro b
              rw [← Finset.mul_prod_erase S _ hzS, Function.update_self]
              congr 1; apply Finset.prod_congr rfl; intro v hv
              rw [Function.update_of_ne (Finset.mem_erase.mp hv).1]
            simp_rw [hP_indep, hS_split]; rw [Fintype.sum_bool]
            simp only [show chiB true = -1 from rfl, show chiB false = 1 from rfl]; ring
          · have hzNotS : z ∉ S := (Finset.mem_filter.mp hzP).2.1
            have hS_indep : ∀ b : Bool,
                ∏ v ∈ S, coeff sn v * chiB (Function.update o z b v) = ∏ v ∈ S, coeff sn v * chiB (o v) := by
              intro b; apply Finset.prod_congr rfl; intro v hv
              rw [Function.update_of_ne (fun h : v = z => hzNotS (h ▸ hv))]
            have hP_split : ∀ b : Bool,
                ∏ p ∈ P_S, chiB (Function.update o z b p) =
                chiB b * ∏ p ∈ P_S.erase z, chiB (o p) := by
              intro b
              rw [← Finset.mul_prod_erase P_S _ hzP, Function.update_self]
              congr 1; apply Finset.prod_congr rfl; intro p hp
              rw [Function.update_of_ne (Finset.mem_erase.mp hp).1]
            simp_rw [hS_indep, hP_split]; rw [Fintype.sum_bool]
            simp only [show chiB true = -1 from rfl, show chiB false = 1 from rfl]; ring
        simp_rw [hinner0]; unfold CausalModel.sumOver; simp
      rw [hval_const false, hval_const true]
    · apply CausalModel.sumOver_congr; intro o _
      rw [hQ_formula false _ o, hQ_formula true _ o, if_neg hSY, if_neg hSY]
  -- Contradict `hid` at obs₀ ≡ false!
  let obs₀ : ObsAssign (binObsDom V) := fun _ => false
  have hdiff := hid (mkModel false) (mkModel true) (hpos false) (hpos true) hagree obs₀
  rw [(mkModel false).QXY_eq_Q_of_compl, (mkModel true).QXY_eq_Q_of_compl,
    hQ_formula false S obs₀, hQ_formula true S obs₀] at hdiff
  simp only [Finset.Subset.rfl, ↓reduceIte] at hdiff
  have hpar0 : ∏ p ∈ P_S, chiB (obs₀ p) = 1 :=
    Finset.prod_eq_one (fun _ _ => rfl)
  have hprod_f : ∏ v ∈ S, coeff false v * chiB (obs₀ v) = ((1 : ℝ) / 2) ^ S.card := by
    have h1 : ∀ v ∈ S, coeff false v * chiB (obs₀ v) = (1 : ℝ) / 2 := by
      intro v _; simp [coeff, obs₀, chiB]
    rw [Finset.prod_congr rfl h1, Finset.prod_const]
  have hprod_t : ∏ v ∈ S, coeff true v * chiB (obs₀ v) = -(((1 : ℝ) / 2) ^ S.card) := by
    rw [← Finset.mul_prod_erase S _ hv₀S]
    have h0 : coeff true v₀ * chiB (obs₀ v₀) = -((1 : ℝ) / 2) := by simp [coeff, obs₀, chiB]
    have hrest : ∀ v ∈ S.erase v₀, coeff true v * chiB (obs₀ v) = (1 : ℝ) / 2 := by
      intro v hv; simp [coeff, (Finset.mem_erase.mp hv).1, obs₀, chiB]
    rw [h0, Finset.prod_congr rfl hrest, Finset.prod_const, Finset.card_erase_of_mem hv₀S]
    have hpos_card : 1 ≤ S.card := Finset.card_pos.mpr hS.1
    rw [neg_mul, ← pow_succ', Nat.sub_add_cancel hpos_card]
  rw [hpar0, mul_one, hprod_f, hprod_t] at hdiff
  have hpow_pos : (0 : ℝ) < ((1 : ℝ) / 2) ^ S.card := by positivity
  nlinarith

/-- Corollary: Parent-visibility is also necessary on unrestricted domains (Case 4). -/
theorem not_QPGIdentifiable_of_no_parent_covering {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {S : Finset V}
    (hS : G.IsSingleCComp S)
    (hno : ∀ p ∈ 𝒟, ¬ (S ⊆ p.1 ∧ paOut G S ⊆ p.1 ∪ p.2)) :
    ¬ PGIdentifiable G 𝒟 S (Finset.univ \ S) :=
  fun h => not_QPGIdentifiableOn_bin_of_no_parent_covering hS hno (h (binObsDom V))

end ParentVisibility

/-! ### Part 4: Latent Projection, Projected Factorization & Multi-Source Horizon `PGID` (Case 4) -/

section LatentProjection

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- Directed reachability from `x` to `y` where every vertex BEFORE `y` lies in `W`. -/
def reachVia (G : SemiMarkovianGraph V U) (W : Finset V) (x y : V) : Prop :=
  Relation.ReflTransGen (fun p q => p ∈ W ∧ G.dir p q) x y

/-- Latent-projected bidirected adjacency between `a` and `b` when marginalizing `W`:
    either a common ancestor fork `w ∈ W` reaching both `a` and `b` through `W`,
    or a bidirected edge `u` whose two endpoints reach `a` and `b` through `W`. -/
def latProjBi (G : SemiMarkovianGraph V U) (W : Finset V) (a b : V) : Prop :=
  a ≠ b ∧
  ((∃ w ∈ W, reachVia G W w a ∧ reachVia G W w b) ∨
   (∃ u : U,
     (reachVia G W (G.uChild₁ u) a ∧ reachVia G W (G.uChild₂ u) b) ∨
     (reachVia G W (G.uChild₂ u) a ∧ reachVia G W (G.uChild₁ u) b)))

lemma latProjBi_symm (G : SemiMarkovianGraph V U) {W : Finset V} {a b : V}
    (h : latProjBi G W a b) : latProjBi G W b a := by
  rcases h with ⟨hne, ⟨w, hw, hwa, hwb⟩ | ⟨u, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩
  · exact ⟨hne.symm, Or.inl ⟨w, hw, hwb, hwa⟩⟩
  · exact ⟨hne.symm, Or.inr ⟨u, Or.inr ⟨h2, h1⟩⟩⟩
  · exact ⟨hne.symm, Or.inr ⟨u, Or.inl ⟨h2, h1⟩⟩⟩

/-- The latent-projection partition block `P₁ = C₁ ∪ {w ∈ W | ∃ c ∈ C₁, reachVia G W w c}`
    associated with a component subset `C₁` and marginalized ancestor set `W`. -/
noncomputable def latProjBlock (G : SemiMarkovianGraph V U) (W C₁ : Finset V) : Finset V :=
  by classical exact C₁ ∪ W.filter (fun w => ∃ c ∈ C₁, reachVia G W w c)

/-- **Latent-Projected C-Component Factorization Theorem (Case 4)**:
    Let `X, Y` be disjoint and `W = Anc_{G[V \ Y]}(X) \ X` be the marginalized ancestral nodes.
    If `X = C₁ ∪ C₂` is a disjoint partition with NO latent-projected bidirected edge `latProjBi G W`
    between `C₁` and `C₂`, then defining
      `P₁ := latProjBlock G W C₁` and `P₂ := Anc_{G[V \ Y]}(X) \ P₁`,
    we have exact projected c-component factorization:
      `Q(X, Y) = Q(C₁, V \ P₁) * Q(C₂, V \ P₂)`! -/
theorem QXY_factorize_latProj {G : SemiMarkovianGraph V U} {Dom : ObsDomain V}
    (M : CausalModel G Dom) {X Y C₁ C₂ : Finset V}
    (hXY : Disjoint X Y)
    (hC_disj : Disjoint C₁ C₂)
    (hC_union : C₁ ∪ C₂ = X)
    (hno_lp : ∀ a ∈ C₁, ∀ b ∈ C₂, ¬ latProjBi G (G.ancIn (Finset.univ \ Y) X \ X) a b)
    (obs : ObsAssign Dom) :
    let D := G.ancIn (Finset.univ \ Y) X
    let W := D \ X
    let P₁ := latProjBlock G W C₁
    let P₂ := D \ P₁
    M.QXY X Y obs = M.QXY C₁ (Finset.univ \ P₁) obs * M.QXY C₂ (Finset.univ \ P₂) obs := by
  classical
  intro D W P₁ P₂
  have hmem_P1 : ∀ v, v ∈ P₁ ↔ v ∈ C₁ ∨ (v ∈ W ∧ ∃ c ∈ C₁, reachVia G W v c) := by
    intro v; simp [P₁, latProjBlock]
  have hX_sub_D : X ⊆ D := G.subset_ancIn (fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hXY hx⟩)
  have hC1_sub_X : C₁ ⊆ X := hC_union ▸ Finset.subset_union_left
  have hC2_sub_X : C₂ ⊆ X := hC_union ▸ Finset.subset_union_right
  have hP1_sub_D : P₁ ⊆ D := by
    intro v hv
    rcases (hmem_P1 v).mp hv with hv1 | ⟨hvW, _⟩
    · exact hX_sub_D (hC1_sub_X hv1)
    · exact (Finset.mem_sdiff.mp hvW).1
  have hP_disj : Disjoint P₁ P₂ := Finset.disjoint_sdiff
  have hP_union : P₁ ∪ P₂ = D := Finset.union_sdiff_of_subset hP1_sub_D
  -- Every v ∈ P₁ reaches some a ∈ C₁ via W
  have hP1_reach : ∀ v ∈ P₁, ∃ a ∈ C₁, reachVia G W v a := by
    intro v hv
    rcases (hmem_P1 v).mp hv with hv1 | ⟨_, hreach⟩
    · exact ⟨v, hv1, Relation.ReflTransGen.refl⟩
    · exact hreach
  -- Every v ∈ P₂ reaches some b ∈ C₂ via W
  have hP2_reach : ∀ v ∈ P₂, ∃ b ∈ C₂, reachVia G W v b := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hvD, hvNotP1⟩
    by_cases hvX : v ∈ X
    · rw [← hC_union] at hvX
      rcases Finset.mem_union.mp hvX with hv1 | hv2
      · exact absurd ((hmem_P1 v).mpr (Or.inl hv1)) hvNotP1
      · exact ⟨v, hv2, Relation.ReflTransGen.refl⟩
    · -- v ∈ D \ X = W; follow its path in G[V \ Y] to X and stop at the FIRST vertex in X!
      rcases G.mem_ancIn_iff.mp hvD with ⟨x_end, hx_end, _, hpath⟩
      have hx_end_X : x_end ∈ X := (Finset.mem_inter.mp hx_end).1
      have hfirst : ∀ a, Relation.ReflTransGen (G.dirIn (Finset.univ \ Y)) a x_end →
          a ∈ D → ∃ x' ∈ X, reachVia G W a x' := by
        intro a hp
        refine Relation.ReflTransGen.head_induction_on hp
          (fun _ => ⟨x_end, hx_end_X, Relation.ReflTransGen.refl⟩) ?_
        intro p q hpq hqb ih hpD
        by_cases hpX : p ∈ X
        · exact ⟨p, hpX, Relation.ReflTransGen.refl⟩
        · have hqD : q ∈ D := by
            exact G.mem_ancIn_iff.mpr ⟨x_end, hx_end, hpq.2.1, hqb⟩
          rcases ih hqD with ⟨x', hx'X, hqx'⟩
          have hpW : p ∈ W := Finset.mem_sdiff.mpr ⟨hpD, hpX⟩
          exact ⟨x', hx'X, Relation.ReflTransGen.head ⟨hpW, hpq.2.2⟩ hqx'⟩
      rcases hfirst v hpath hvD with ⟨x', hx'X, hvx'⟩
      rw [← hC_union] at hx'X
      rcases Finset.mem_union.mp hx'X with hx'1 | hx'2
      · have hvW : v ∈ W := Finset.mem_sdiff.mpr ⟨hvD, hvX⟩
        exact absurd ((hmem_P1 v).mpr (Or.inr ⟨hvW, x', hx'1, hvx'⟩)) hvNotP1
      · exact ⟨x', hx'2, hvx'⟩
  -- Check the 3 conditions of QXY_factorize_projected!
  have hno_bi : ∀ u : U, ¬ ((∃ a ∈ P₁, G.uHasChild u a) ∧ (∃ b ∈ P₂, G.uHasChild u b)) := by
    rintro u ⟨⟨p₁, hp1, hch1⟩, ⟨p₂, hp2, hch2⟩⟩
    rcases hP1_reach p₁ hp1 with ⟨a, ha1, hpa⟩
    rcases hP2_reach p₂ hp2 with ⟨b, hb2, hpb⟩
    have hab : a ≠ b := fun h => Finset.disjoint_left.mp hC_disj ha1 (h ▸ hb2)
    have hp12 : p₁ ≠ p₂ := fun h => Finset.disjoint_left.mp hP_disj hp1 (h ▸ hp2)
    apply hno_lp a ha1 b hb2
    refine ⟨hab, Or.inr ⟨u, ?_⟩⟩
    rcases hch1 with rfl | rfl <;> rcases hch2 with h2 | h2
    · exact absurd h2 hp12
    · subst h2; exact Or.inl ⟨hpa, hpb⟩
    · subst h2; exact Or.inr ⟨hpa, hpb⟩
    · exact absurd h2 hp12
  have hno_dir12 : ∀ w ∈ P₁ \ X, ∀ v ∈ P₂, ¬ G.dir w v := by
    intro w hw v hv hdir
    have hwP1 : w ∈ P₁ := (Finset.mem_sdiff.mp hw).1
    have hwNotX : w ∉ X := (Finset.mem_sdiff.mp hw).2
    have hwW : w ∈ W := Finset.mem_sdiff.mpr ⟨hP1_sub_D hwP1, hwNotX⟩
    rcases hP1_reach w hwP1 with ⟨a, ha1, hwa⟩
    rcases hP2_reach v hv with ⟨b, hb2, hvb⟩
    have hab : a ≠ b := fun h => Finset.disjoint_left.mp hC_disj ha1 (h ▸ hb2)
    exact hno_lp a ha1 b hb2 ⟨hab, Or.inl ⟨w, hwW, hwa, Relation.ReflTransGen.head ⟨hwW, hdir⟩ hvb⟩⟩
  have hno_dir21 : ∀ w ∈ P₂ \ X, ∀ v ∈ P₁, ¬ G.dir w v := by
    intro w hw v hv hdir
    have hwP2 : w ∈ P₂ := (Finset.mem_sdiff.mp hw).1
    have hwNotX : w ∉ X := (Finset.mem_sdiff.mp hw).2
    have hwD : w ∈ D := (Finset.mem_sdiff.mp hwP2).1
    have hwNotP1 : w ∉ P₁ := (Finset.mem_sdiff.mp hwP2).2
    have hwW : w ∈ W := Finset.mem_sdiff.mpr ⟨hwD, hwNotX⟩
    rcases hP1_reach v hv with ⟨a, ha1, hva⟩
    have hwa : reachVia G W w a := Relation.ReflTransGen.head ⟨hwW, hdir⟩ hva
    exact hwNotP1 ((hmem_P1 w).mpr (Or.inr ⟨hwW, a, ha1, hwa⟩))
  -- Also X ∩ P₁ = C₁ and X ∩ P₂ = C₂!
  have hXP1 : X ∩ P₁ = C₁ := by
    ext v; rw [Finset.mem_inter, hmem_P1]
    constructor
    · rintro ⟨hvX, hv1 | ⟨hvW, _⟩⟩
      · exact hv1
      · exact absurd hvX (Finset.mem_sdiff.mp hvW).2
    · intro hv1; exact ⟨hC1_sub_X hv1, Or.inl hv1⟩
  have hXP2 : X ∩ P₂ = C₂ := by
    ext v; rw [Finset.mem_inter, Finset.mem_sdiff, hmem_P1]
    constructor
    · rintro ⟨hvX, _, hvNot⟩
      rw [← hC_union] at hvX
      rcases Finset.mem_union.mp hvX with hv1 | hv2
      · exact absurd (Or.inl hv1) hvNot
      · exact hv2
    · intro hv2
      refine ⟨hC2_sub_X hv2, hX_sub_D (hC2_sub_X hv2), ?_⟩
      rintro (hv1 | ⟨hvW, _⟩)
      · exact Finset.disjoint_left.mp hC_disj hv1 hv2
      · exact (Finset.mem_sdiff.mp hvW).2 (hC2_sub_X hv2)
  have hfac := QXY_factorize_projected M hXY hP_disj hP_union hno_bi hno_dir12 hno_dir21 obs
  rwa [hXP1, hXP2] at hfac

/-- **Multi-Source Horizon `PGID` Soundness Theorem (Case 4)**:
    For ANY disjoint query `(X, Y)` and ANY intermediate horizon `H` with `X ⊆ H ⊆ V \ Y`:
    If `H` partitions into `C₁ ⊔ C₂` with no latent-projected bidirected edge crossing across
    `W_H = Anc_{G[V \ Y]}(H) \ H`, AND both projected partial-scope factors `Q(C₁, V \ P₁)` and
    `Q(C₂, V \ P₂)` are p-g-identifiable from `𝒟`, then `Q(X, Y)` IS p-g-identifiable from `𝒟`
    on ALL finite domains! -/
theorem PGID_horizon_split_sound {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X Y H C₁ C₂ : Finset V}
    (hXH : X ⊆ H)
    (hHY : Disjoint H Y)
    (hC_disj : Disjoint C₁ C₂)
    (hC_union : C₁ ∪ C₂ = H)
    (hno_lp : ∀ a ∈ C₁, ∀ b ∈ C₂, ¬ latProjBi G (G.ancIn (Finset.univ \ Y) H \ H) a b)
    (hid₁ : PGIdentifiable G 𝒟 C₁
      (Finset.univ \ latProjBlock G (G.ancIn (Finset.univ \ Y) H \ H) C₁))
    (hid₂ : PGIdentifiable G 𝒟 C₂
      (Finset.univ \ (G.ancIn (Finset.univ \ Y) H \
        latProjBlock G (G.ancIn (Finset.univ \ Y) H \ H) C₁))) :
    PGIdentifiable G 𝒟 X Y := by
  intro Dom M₁ M₂ hpos₁ hpos₂ heq obs
  have hX_eq : H \ (H \ X) = X := Finset.sdiff_sdiff_eq_self hXH
  have hm1 := QXY_marginal M₁ (Z := H \ X) Finset.sdiff_subset hHY obs
  have hm2 := QXY_marginal M₂ (Z := H \ X) Finset.sdiff_subset hHY obs
  rw [hX_eq] at hm1 hm2
  rw [← hm1, ← hm2]
  apply CausalModel.sumOver_congr
  intro o _
  rw [QXY_factorize_latProj M₁ hHY hC_disj hC_union hno_lp o,
      QXY_factorize_latProj M₂ hHY hC_disj hC_union hno_lp o,
      hid₁ Dom M₁ M₂ hpos₁ hpos₂ heq o,
      hid₂ Dom M₁ M₂ hpos₁ hpos₂ heq o]

/-- **Latent-Projected Single-Source Quotient Recovery (Case 4)**:
    Suppose `Q(A, Y₁)` is identifiable from `𝒟` (with `Disjoint A Y₁`), `A = C₁ ∪ C₂` is a disjoint
    latent-projected c-component split (`∀ a ∈ C₁, ∀ b ∈ C₂, ¬ latProjBi G W_A a b`), AND
    `Q(C₁, V \ P₁)` is identifiable from `𝒟`. Then under positivity `𝕄⁺(G)`,
    `Q(C₂, V \ P₂) = Q(A, Y₁) / Q(C₁, V \ P₁)` is identifiable from `𝒟` on ALL finite domains! -/
theorem PGID_latProj_quotient_sound {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {A Y₁ C₁ C₂ : Finset V}
    (hAY : Disjoint A Y₁)
    (hC_disj : Disjoint C₁ C₂)
    (hC_union : C₁ ∪ C₂ = A)
    (hno_lp : ∀ a ∈ C₁, ∀ b ∈ C₂, ¬ latProjBi G (G.ancIn (Finset.univ \ Y₁) A \ A) a b)
    (hidA : PGIdentifiable G 𝒟 A Y₁)
    (hid₁ : PGIdentifiable G 𝒟 C₁
      (Finset.univ \ latProjBlock G (G.ancIn (Finset.univ \ Y₁) A \ A) C₁)) :
    PGIdentifiable G 𝒟 C₂
      (Finset.univ \ (G.ancIn (Finset.univ \ Y₁) A \
        latProjBlock G (G.ancIn (Finset.univ \ Y₁) A \ A) C₁)) := by
  intro Dom M₁ M₂ hpos₁ hpos₂ heq obs
  have hA_eq := hidA Dom M₁ M₂ hpos₁ hpos₂ heq obs
  rw [QXY_factorize_latProj M₁ hAY hC_disj hC_union hno_lp obs,
      QXY_factorize_latProj M₂ hAY hC_disj hC_union hno_lp obs,
      hid₁ Dom M₁ M₂ hpos₁ hpos₂ heq obs] at hA_eq
  have hpos_fac :
      M₂.QXY C₁ (Finset.univ \ latProjBlock G (G.ancIn (Finset.univ \ Y₁) A \ A) C₁) obs ≠ 0 :=
    ne_of_gt (M₂.QXY_pos_of_isPositive hpos₂ _ _ obs)
  exact mul_left_cancel₀ hpos_fac hA_eq

/-- **Application 1 (Non-Ancestral Single Input Identifying `Q[{S}]` on `W → T → S`)**:
    In the 3-node Markovian chain `W → T → S`, the single NON-ancestral input `P(T, S) = Q({1, 2}, ∅)`
    identifies `Q[{S}] = Q({2}, {0, 1})` on ALL finite domains via `PGID_latProj_quotient_sound`
    + `QXY_marginal` (even though `{1, 2}` is NOT ancestral in `chain3Graph`!). -/
theorem chain3_nonancestral_single_input_identifies_QS :
    ¬ chain3Graph.IsAncestralIn ({1, 2} : Finset (Fin 3)) (Finset.univ \ ∅) ∧
    PGIdentifiable chain3Graph {({1, 2}, ∅)} ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) := by
  refine ⟨by
    intro hAnc
    have h0 := hAnc.2 0 (by simp) 1 (by decide) (by simp [chain3Graph])
    simp at h0, ?_⟩
  -- Use PGID_latProj_quotient_sound with A = {1, 2}, Y₁ = ∅, C₁ = {1}, C₂ = {2}!
  have hanc : chain3Graph.ancIn (Finset.univ \ ∅) ({1, 2} : Finset (Fin 3)) = {0, 1, 2} := by decide
  have hW : chain3Graph.ancIn (Finset.univ \ ∅) ({1, 2} : Finset (Fin 3)) \ ({1, 2} : Finset (Fin 3)) = {0} := by
    decide
  have hno_lp : ∀ a ∈ ({1} : Finset (Fin 3)), ∀ b ∈ ({2} : Finset (Fin 3)),
      ¬ latProjBi chain3Graph
          (chain3Graph.ancIn (Finset.univ \ ∅) ({1, 2} : Finset (Fin 3)) \ {1, 2}) a b := by
    intro a ha b hb hlp
    have ha1 : a = 1 := Finset.mem_singleton.mp ha
    have hb2 : b = 2 := Finset.mem_singleton.mp hb
    subst ha1; subst hb2
    rw [hW] at hlp
    rcases hlp with ⟨_, ⟨w, hw, _, hwb⟩ | ⟨u, _⟩⟩
    · have hw0 : w = 0 := Finset.mem_singleton.mp hw
      subst hw0
      -- 0 cannot reach 2 via {0} (its only outgoing edge is 0 → 1, and 1 ∉ {0}!)
      rcases Relation.ReflTransGen.cases_head hwb with h02 | ⟨q, ⟨_, h0q⟩, hq2⟩
      · exact absurd h02 (by decide)
      · have hq1 : q = 1 := by fin_cases q <;> simp [chain3Graph] at h0q ⊢
        subst hq1
        rcases Relation.ReflTransGen.cases_head hq2 with h12 | ⟨r, ⟨h1in, _⟩, _⟩
        · exact absurd h12 (by decide)
        · simp at h1in
    · exact u.elim
  have hP1 : latProjBlock chain3Graph
      (chain3Graph.ancIn (Finset.univ \ ∅) ({1, 2} : Finset (Fin 3)) \ {1, 2}) ({1} : Finset (Fin 3)) =
      {0, 1} := by
    ext v; rw [hW]; simp only [latProjBlock, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_insert]
    constructor
    · rintro (rfl | ⟨rfl, _⟩) <;> simp
    · rintro (rfl | rfl)
      · right; exact ⟨rfl, 1, rfl, Relation.ReflTransGen.single ⟨by simp, by simp [chain3Graph]⟩⟩
      · left; rfl
  have hidA : PGIdentifiable chain3Graph {({1, 2}, ∅)} ({1, 2} : Finset (Fin 3)) ∅ :=
    fun _ _ _ _ _ heq obs => heq ({1, 2}, ∅) (Finset.mem_singleton_self _) obs
  have hid1 : PGIdentifiable chain3Graph {({1, 2}, ∅)} ({1} : Finset (Fin 3))
      (Finset.univ \ latProjBlock chain3Graph
        (chain3Graph.ancIn (Finset.univ \ ∅) ({1, 2} : Finset (Fin 3)) \ {1, 2}) ({1} : Finset (Fin 3))) := by
    rw [hP1]
    have hcomp : Finset.univ \ ({0, 1} : Finset (Fin 3)) = insert 2 ∅ := by decide
    rw [hcomp]
    intro Dom M₁ M₂ _ _ heq obs
    -- Q({1}, {2}) = Q({1}, ∅) (irrelevant intervention 2!) = sumOver {2} Q({1, 2}, ∅)
    rw [← QXY_add_nonanc_intervention M₁ (X := {1}) (Y := ∅) (v := 2) (by decide) (by decide) obs,
        ← QXY_add_nonanc_intervention M₂ (X := {1}) (Y := ∅) (v := 2) (by decide) (by decide) obs]
    have h1 : ({1, 2} : Finset (Fin 3)) \ {2} = {1} := by decide
    rw [← h1, ← QXY_marginal M₁ (X := {1, 2}) (Y := ∅) (Z := {2}) (by decide) (by decide) obs,
        ← QXY_marginal M₂ (X := {1, 2}) (Y := ∅) (Z := {2}) (by decide) (by decide) obs]
    exact CausalModel.sumOver_congr (fun o _ => heq ({1, 2}, ∅) (Finset.mem_singleton_self _) o)
  have hres := PGID_latProj_quotient_sound (𝒟 := {({1, 2}, ∅)}) (A := {1, 2}) (Y₁ := ∅)
    (C₁ := {1}) (C₂ := {2}) (by decide) (by decide) (by decide) hno_lp hidA hid1
  rw [hP1, hanc] at hres
  have hfin : Finset.univ \ (({0, 1, 2} : Finset (Fin 3)) \ {0, 1}) = {0, 1} := by decide
  rwa [hfin] at hres

/-- **Summary Theorem — Strict 4-Level Separation Hierarchy for Partial-Scope `Q(X, Y)` Identifiability**:
    1. Classical/Ancestral `GID` ⊊ Unrestricted-domain `PGIdentifiable` (witnessed on `chain3Graph`!),
    2. Unrestricted-domain `PGIdentifiable` ⊊ Fixed Binary-domain `PGIdentifiableOn binDom3` (witnessed on `phaseGraph`!),
    3. Fixed Ternary-domain `PGIdentifiableOn (uniformFinDom 3)` ⊊ Generic Ternary-domain Identifiability
       (witnessed on `phaseGraph` with `|W| = |T| = |S| = 3`!). -/
theorem partial_scope_strict_hierarchy :
    -- Level 1: Non-ancestral single input identifies Q[{S}] on all domains (beyond ancestral GID)
    (¬ chain3Graph.IsAncestralIn ({1, 2} : Finset (Fin 3)) (Finset.univ \ ∅) ∧
     PGIdentifiable chain3Graph {({1, 2}, ∅)} ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3))) ∧
    -- Level 2: Binary-domain identifiable yet unrestricted-domain (and ternary-domain) unidentifiable
    (PGIdentifiableOn phaseGraph (uniformFinDom (Fin 3) 1) phaseInputs ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) ∧
     ¬ PGIdentifiableOn phaseGraph (uniformFinDom (Fin 3) 2) phaseInputs ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) ∧
     ¬ PGIdentifiable phaseGraph phaseInputs ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3))) ∧
    -- Level 3: Ternary everywhere-unidentifiable yet generically (full-rank) identifiable
    (∃ M₁ : CausalModel phaseGraph (uniformFinDom (Fin 3) 2),
      M₁.IsPositive ∧
      ∀ M₂ : CausalModel phaseGraph (uniformFinDom (Fin 3) 2),
        M₂.IsPositive →
        (∀ p ∈ phaseInputs, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs) →
        ∀ obs, M₁.Q ({2} : Finset (Fin 3)) obs = M₂.Q ({2} : Finset (Fin 3)) obs) :=
  ⟨chain3_nonancestral_single_input_identifies_QS,
   ⟨(phase_uniform_domain_transition 1).mpr (by omega),
    phase_ternary_everywhere_vs_generic.1,
    phase_unrestricted_unidentifiable⟩,
   phase_ternary_everywhere_vs_generic.2⟩

end LatentProjection

end PartialScope
end Causality
