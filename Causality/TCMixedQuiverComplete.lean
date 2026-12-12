import Causality.TCQuiverComplete
import Causality.TCDecidabilityCausalLift
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Complete Poly-Time Dichotomy for Mixed & Linear-Combination Quiver Trace Identifiability AND Confounded `cycleDAG_conf L` (`TCMixedQuiverComplete`)

This file extends `Causality.TCQuiverComplete` (Module #79) and integrates
`Causality.TCDecidabilityCausalLift.mixed_quiver_trace_counterexample` to establish FOUR major
machine-verified theorems with **ZERO `sorry`** and **ZERO `native_decide`**:

## Headline Results

### Part 1: Simultaneous Component-Winding + Multi-Trace `SO(2^(k+s))` Counterexample Engine
- **`exists_real_cycle_twin_of_gauge_and_traces`:** For EVERY `L ≥ 1`, EVERY component-wise gauge
  `(rep, pot, compD)` with `compD r = 0 ∨ 2 ≤ compD r`, and EVERY finite list of closed-walk
  trace-premise multipliers `mt : List ℕ` (`∀ m ∈ mt, 2 ≤ m`), constructs explicit finite-dimensional
  real matrices `M₁, M₂ : Fin L → Matrix ι ι ℝ` (`SO(2^(k+s))` half-cube representation, or `1×1`
  scaling twin when `k = s = 0`) such that:
  1. `cycleWalkProd M₁ u len = cycleWalkProd M₂ u len` for EVERY `(u, len) ∈ 𝒜` (`1 ≤ len`);
  2. `(cycleWalkProd M₁ r (m * L)).trace = (cycleWalkProd M₂ r (m * L)).trace` for EVERY `m ∈ mt`
     and EVERY `r : Fin L`;
  3. `(cycleWalkProd M₁ 0 L).trace ≠ (cycleWalkProd M₂ 0 L).trace`!

### Part 2: 100% Complete, Poly-Time Decidable Dichotomy for `MixedQuiverTraceID`
For ANY finite quiver `Q` (including multi-cycle Figure-8s and theta quivers), ANY nonempty closed
target walk `T` (`L = T.length ≥ 1`), ANY finite set of matrix walk premises `𝒲`, and ANY finite
set of scalar-trace closed-walk premises `𝒞`:
- **`mixedQuiverTraceID_iff`:**
  ```
  MixedQuiverTraceID Q v₀ T hT 𝒲 𝒞
    ↔  (∃ cp ∈ 𝒞, IsCyclicShiftOf hL cp.2.1) ∨ HasUnitWindingCycle T.length hL (subwordArcs hL 𝒲)
  ```
- **`mixedQuiverTraceID_iff_tngeninv_or_shift`:** 100% completeness of
  `{cyclic-shift trace match} ∪ {3-rule monomial QuiverTNGenInv}`!
- **`mixedQuiverTraceID_iff_bool`:** Exact equivalence with computable poly-time boolean decider
  `mixedQuiverTraceIDBool`!

### Part 3: 100% Complete Dichotomy for Arbitrary Linear Combinations of Closed-Walk Traces (`LinearMixedQuiverTraceID`)
Covers ALL multi-cycle Figure-8s, 2-branch / theta sum-of-traces targets `∑ c_j Tr(M(T_j))`,
and arbitrary linear-combination scalar-trace premises `ℒ = {∑ a_{ij} Tr(M(c_{ij}))}`:
- **`exists_isolated_trace_twin`:** For ANY closed walk `T*` not identifiable from `𝒲`, ANY finite
  list of non-cyclically-equivalent closed walks `𝒪`, and ANY prescribed real shift `δ : ℝ`,
  constructs `(M₁, M₂)` agreeing on ALL `𝒲` and ALL `c ∈ 𝒪` with
  `(walkMat M₁ T*).trace - (walkMat M₂ T*).trace = δ`!
- **`linearMixedQuiverTraceID_iff_span`:** Let `freeReps` be one representative per cyclic-shift
  equivalence class appearing in `ℒ ∪ {L_targ}` that is NOT identifiable from `𝒲`. Then
  `LinearMixedQuiverTraceID Q 𝒲 ℒ L_targ` holds **IF AND ONLY IF**
  `freeVec freeReps L_targ ∈ Submodule.span ℝ (Set.range (fun i => freeVec freeReps ℒ[i]))`!
- **`sumOfTraces_identifiable_iff_each`:** For any pure sum-of-traces target `∑_j c_j Tr(M(T_j))`
  (pairwise non-cyclically-equivalent `T_j`, `c_j ≠ 0`) with monomial premises `(𝒲, 𝒞)`, the sum
  is identifiable **IF AND ONLY IF** every `T_j` is individually identifiable!

### Part 4: 100% Complete, Poly-Time Decidable Causal Dichotomy on Confounded `cycleDAG_conf L` (`0 ↔ L`) + Cross-Block Bow Obstruction
- **`cycleDAG_conf_PGIdentifiable_iff_hasUnitWindingCycle`** &
  **`cycleDAG_conf_PGIdentifiable_iff_bool`:** For EVERY `L ≥ 2` and EVERY `𝒜 ⊆ Fin L × Fin L`
  (`∀ p ∈ 𝒜, p.1 ≠ p.2`), on the confounded semi-Markovian ADMG `cycleDAG_conf L` (with bidirected
  confounder `0 ↔ L`, generalizing `G6_Cycle5_conf` & `G7_Cycle6_conf` to all `L ≥ 2`):
  ```
  PGIdentifiable (cycleDAG_conf L) (𝒜.image (fun p => cycleBlockArcQuery L p.1 p.2)) {cycleSink L} ∅
    ↔  HasUnitWindingCycle L (arcPairsToArcs L 𝒜)
    ↔  hasUnitWindingBool arcs = true
  ```
- **`cycleDAG_crossBlock_bow_not_PGIdentifiable`:** Adding ANY cross-block bidirected edge `r ↔ L`
  (`1 ≤ r < L`) to `cycleDAG L` destroys identifiability of `P(cycleSink L)` EVEN when ALL `L`
  single-step length-1 block arcs are given — proving `0 ↔ L` is the UNIQUE maximal confounding
  edge on `cycleDAG L` preserving the exact `QuiverTraceID` dichotomy!
-/

open scoped BigOperators Classical Matrix

namespace Causality
namespace TCMixedQuiverComplete

open CausalModel GeneralizedQ PartialScope TCUniversalWalshLift TCDecidabilityFrontier
  TCDecidabilityCausalLift TCQuiverComplete

set_option linter.unusedSectionVars false

/-! ### Part 1: Simultaneous Component-Winding + Multi-Trace `SO(2^(k+s))` Counterexample Engine -/

section MultiTraceRealTwin

/-- Complex product identity:
`∑_{b : Fin m → Bool} (-1)^{|b|} * exp(i * (φ₀ + ∑_{b_j} 2π/d_j)) = ∏_j (2 sin(π / d_j))`. -/
private lemma parity_exp_sum_eq_prod {m : ℕ} (ds : Fin m → ℕ) :
    (∑ b : Fin m → Bool,
      (if bitParity b then (-1 : ℂ) else (1 : ℂ)) *
        Complex.exp (Complex.I * ((∑ j : Fin m, (Real.pi / 2 - Real.pi / (ds j : ℝ)) +
          ∑ j : Fin m, if b j then 2 * Real.pi / (ds j : ℝ) else 0 : ℝ) : ℂ))) =
    ∏ j : Fin m, ((2 * Real.sin (Real.pi / (ds j : ℝ)) : ℝ) : ℂ) := by
  let factor : Fin m → Bool → ℂ := fun j bj =>
    (if bj then (-1 : ℂ) else (1 : ℂ)) *
      Complex.exp (Complex.I * (((Real.pi / 2 - Real.pi / (ds j : ℝ)) +
        (if bj then 2 * Real.pi / (ds j : ℝ) else 0) : ℝ) : ℂ))
  have hprod_term : ∀ b : Fin m → Bool,
      (if bitParity b then (-1 : ℂ) else (1 : ℂ)) *
        Complex.exp (Complex.I * ((∑ j : Fin m, (Real.pi / 2 - Real.pi / (ds j : ℝ)) +
          ∑ j : Fin m, if b j then 2 * Real.pi / (ds j : ℝ) else 0 : ℝ) : ℂ)) =
      ∏ j : Fin m, factor j (b j) := by
    intro b
    have hsign : (if bitParity b then (-1 : ℂ) else (1 : ℂ)) =
        ∏ j : Fin m, (if b j then (-1 : ℂ) else (1 : ℂ)) := by
      have hfold : ∀ (l : List (Fin m)), l.Nodup →
          (if l.foldr (fun j acc => xor (b j) acc) false then (-1 : ℂ) else (1 : ℂ)) =
          (l.map (fun j => if b j then (-1 : ℂ) else (1 : ℂ))).prod := by
        intro l hnd
        induction l with
        | nil => simp
        | cons x tl ih =>
          obtain ⟨_, hnd_tl⟩ := List.nodup_cons.mp hnd
          simp only [List.foldr_cons, List.map_cons, List.prod_cons, ← ih hnd_tl]
          have hxor : ∀ (p q : Bool), (if xor p q then (-1 : ℂ) else (1 : ℂ)) =
              (if p then (-1 : ℂ) else (1 : ℂ)) * (if q then (-1 : ℂ) else (1 : ℂ)) := by
            intro p q; cases p <;> cases q <;> norm_num
          exact hxor (b x) _
      have h1 := hfold (List.finRange m) (List.nodup_finRange m)
      have h2 : ((List.finRange m).map (fun j => if b j then (-1 : ℂ) else (1 : ℂ))).prod =
          ∏ j : Fin m, (if b j then (-1 : ℂ) else (1 : ℂ)) := by
        rw [← Fin.prod_univ_def]
      exact h1.trans h2
    rw [Finset.prod_mul_distrib, ← hsign, ← Complex.exp_sum]
    congr 2
    rw [← Finset.mul_sum, ← Finset.sum_add_distrib]
    push_cast
    rfl
  simp_rw [hprod_term]
  rw [← Fintype.prod_sum factor]
  apply Finset.prod_congr rfl; intro j _
  rw [Fintype.sum_bool]
  dsimp only [factor]
  set θ : ℝ := Real.pi / (ds j : ℝ)
  have h1 : (Real.pi / 2 - θ + 2 * Real.pi / (ds j : ℝ)) = Real.pi / 2 + θ := by
    dsimp only [θ]; ring
  have h2 : (Real.pi / 2 - θ + 0) = Real.pi / 2 - θ := by ring
  simp only [↓reduceIte, Bool.false_eq_true, h1, h2, one_mul, neg_one_mul]
  simp_rw [mul_comm Complex.I]
  rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_add, Real.sin_add,
    Real.cos_sub, Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
  push_cast
  ring

private lemma rot2_zero_eq : TCQuiverComplete.rot2 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [TCQuiverComplete.rot2]

private lemma rot2_add_eq (a b : ℝ) :
    TCQuiverComplete.rot2 (a + b) = TCQuiverComplete.rot2 a * TCQuiverComplete.rot2 b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TCQuiverComplete.rot2, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

private lemma rot2_add_two_pi_int (a : ℝ) (k : ℤ) :
    TCQuiverComplete.rot2 (a + k * (2 * Real.pi)) = TCQuiverComplete.rot2 a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TCQuiverComplete.rot2, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private lemma cycleWalkProd_const_foldl {L : ℕ} (hL : 1 ≤ L)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Fin L → Matrix ι ι ℝ) (u : Fin L) (steps : ℕ) :
    cycleWalkProd hL (D := fun _ => ι) M u steps =
      (List.range steps).foldl (fun acc k => acc * M (advFin hL u k)) 1 := by
  induction steps with
  | zero => ext r c; simp [cycleWalkProd, Matrix.one_apply]
  | succ steps ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
    ext r c
    simp only [cycleWalkProd, Matrix.of_apply, cast_eq, advFin]

private lemma advFin_mul_self {L : ℕ} (hL : 1 ≤ L) (r : Fin L) (m : ℕ) :
    advFin hL r (m * L) = r := by
  ext; simp [advFin, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]

/-- **Simultaneous Multi-Component + Multi-Trace Real Orthogonal Twin
(`exists_real_cycle_twin_of_gauge_and_traces`):**
Extends `TCQuiverComplete.exists_real_cycle_twin_of_gauge` to ALSO match ANY finite list `mt` of
higher-winding scalar-trace exponents `m ≥ 2` (`(cycleWalkProd M₁ r (m * L)).trace =
(cycleWalkProd M₂ r (m * L)).trace` for ALL `m ∈ mt` and ALL `r : Fin L`)! -/
theorem exists_real_cycle_twin_of_gauge_and_traces {L : ℕ} (hL : 1 ≤ L)
    {𝒜 : Finset (Fin L × ℕ)}
    (rep : Fin L → Fin L) (pot : Fin L → ℤ) (compD : Fin L → ℕ)
    (hD : ∀ r, compD r = 0 ∨ 2 ≤ compD r)
    (hgauge : ∀ a ∈ 𝒜, 1 ≤ a.2 →
      rep a.1 = rep (advFin hL a.1 a.2) ∧
      ((compD (rep a.1) : ℤ) * (L : ℤ) ∣ pot a.1 + (a.2 : ℤ) - pot (advFin hL a.1 a.2)))
    (mt : List ℕ) (hmt : ∀ m ∈ mt, 2 ≤ m) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nonempty ι)
      (M₁ M₂ : Fin L → Matrix ι ι ℝ),
      (∀ a ∈ 𝒜, 1 ≤ a.2 →
        cycleWalkProd hL (D := fun _ => ι) M₁ a.1 a.2 =
        cycleWalkProd hL (D := fun _ => ι) M₂ a.1 a.2) ∧
      (∀ m ∈ mt, ∀ r : Fin L,
        (cycleWalkProd hL (D := fun _ => ι) M₁ r (m * L)).trace =
        (cycleWalkProd hL (D := fun _ => ι) M₂ r (m * L)).trace) ∧
      (cycleWalkProd hL (D := fun _ => ι) M₁ ⟨0, by omega⟩ L).trace ≠
      (cycleWalkProd hL (D := fun _ => ι) M₂ ⟨0, by omega⟩ L).trace := by
  let posFinset : Finset (Fin L) := Finset.univ.filter (fun r => 2 ≤ compD r)
  let ePos : Fin (Fintype.card posFinset) ≃ posFinset := (Fintype.equivFin posFinset).symm
  let k : ℕ := Fintype.card posFinset
  let s : ℕ := mt.length
  by_cases hks0 : k + s = 0
  · -- Neither component divisors `≥ 2` nor trace exponents `mt` exist: `1×1` scaling twin!
    have hk0 : k = 0 := by omega
    have hs0 : s = 0 := by omega
    have hmt_nil : mt = [] := List.eq_nil_of_length_eq_zero hs0
    have hall0 : ∀ r : Fin L, compD r = 0 := by
      intro r
      rcases hD r with h0 | h2
      · exact h0
      · exfalso
        have hmem : r ∈ posFinset := Finset.mem_filter.mpr ⟨Finset.mem_univ r, h2⟩
        have hpos : 0 < k := Fintype.card_pos_iff.mpr ⟨⟨r, hmem⟩⟩
        omega
    obtain ⟨ι, hfin, hdec, hne, M₁, M₂, hagree, htr_ne⟩ :=
      exists_real_cycle_twin_of_gauge hL rep pot compD hD hgauge
    refine ⟨ι, hfin, hdec, hne, M₁, M₂, hagree, ?_, htr_ne⟩
    intro m hm; rw [hmt_nil] at hm; cases hm
  · -- `m := k + s ≥ 1`: unified `SO(2^(k + s))` half-cube construction!
    let m : ℕ := k + s
    have hm_pos : 0 < m := by omega
    let ds : Fin m → ℕ := fun j =>
      if hj : j.val < k then compD (ePos ⟨j.val, hj⟩).1
      else mt[j.val - k]'(by omega)
    have hds_ge2 : ∀ j : Fin m, 2 ≤ ds j := by
      intro j; dsimp only [ds]; split_ifs with hj
      · exact (Finset.mem_filter.mp (ePos ⟨j.val, hj⟩).2).2
      · exact hmt _ (List.getElem_mem _)
    let phi0 : ℝ := ∑ j : Fin m, (Real.pi / 2 - Real.pi / (ds j : ℝ))
    let ang : (Fin m → Bool) → ℝ := fun b =>
      phi0 / (L : ℝ) + ∑ j : Fin m, if b j then 2 * Real.pi / ((ds j : ℝ) * (L : ℝ)) else 0
    let X : (p : Bool) → ℤ → Matrix (HalfCube m p × Fin 2) (HalfCube m p × Fin 2) ℝ :=
      fun p t => Matrix.of fun ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ =>
        if b₁ = b₂ then TCQuiverComplete.rot2 ((t : ℝ) * ang b₁.1) i₁ i₂ else 0
    have hX_zero : ∀ p, X p 0 = 1 := by
      intro p; ext ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
      simp only [X, Matrix.of_apply, Int.cast_zero, zero_mul, rot2_zero_eq, Matrix.one_apply, Prod.mk.injEq]
      by_cases hb : b₁ = b₂
      · subst hb; by_cases hi : i₁ = i₂ <;> simp [hi]
      · simp [hb]
    have hX_add : ∀ p (t₁ t₂ : ℤ), X p (t₁ + t₂) = X p t₁ * X p t₂ := by
      intro p t₁ t₂; ext ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [X, Matrix.of_apply]
      rw [Finset.sum_eq_single b₁]
      · simp only [↓reduceIte]
        by_cases hb : b₁ = b₂
        · subst hb; simp only [↓reduceIte]
          have hmul : (TCQuiverComplete.rot2 ((t₁ : ℝ) * ang b₁.1) *
              TCQuiverComplete.rot2 ((t₂ : ℝ) * ang b₁.1)) i₁ i₂ =
              TCQuiverComplete.rot2 (((t₁ + t₂ : ℤ) : ℝ) * ang b₁.1) i₁ i₂ := by
            rw [← rot2_add_eq]; congr 1; push_cast; ring
          rw [← hmul, Matrix.mul_apply]
        · simp only [hb, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      · intro b _ hne
        have hne' : b₁ ≠ b := Ne.symm hne
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ b₁) h
    let Q : Fin m → Matrix (HalfCube m false × Fin 2) (HalfCube m true × Fin 2) ℝ :=
      fun j => Matrix.of fun ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ =>
        if flipHalf j b₁ = b₂ ∧ i₁ = i₂ then 1 else 0
    let QT : Fin m → Matrix (HalfCube m true × Fin 2) (HalfCube m false × Fin 2) ℝ :=
      fun j => Matrix.of fun ⟨b₂, i₂⟩ ⟨b₁, i₁⟩ =>
        if flipHalf j b₁ = b₂ ∧ i₁ = i₂ then 1 else 0
    have hQTQ : ∀ j : Fin m, QT j * Q j = 1 := by
      intro j; ext ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [QT, Q, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
      rw [Finset.sum_eq_single ((flipHalf j).symm b₁)]
      · rw [Finset.sum_eq_single i₁]
        · simp only [(flipHalf j).apply_symm_apply, and_self, ↓reduceIte, one_mul]
        · intro i _ hi; simp only [hi, and_false, ↓reduceIte, zero_mul]
        · intro h; exact absurd (Finset.mem_univ i₁) h
      · intro b _ hb
        apply Finset.sum_eq_zero; intro i _
        have hne : flipHalf j b ≠ b₁ := fun h => hb (((flipHalf j).symm_apply_eq.mpr h.symm).symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hQQT : ∀ j : Fin m, Q j * QT j = 1 := by
      intro j; ext ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [QT, Q, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
      rw [Finset.sum_eq_single (flipHalf j b₁)]
      · rw [Finset.sum_eq_single i₁]
        · simp only [and_self, ↓reduceIte, one_mul]
          have hiff : flipHalf j b₂ = flipHalf j b₁ ↔ b₁ = b₂ := by
            constructor
            · intro h; exact ((flipHalf j).injective h).symm
            · rintro rfl; rfl
          by_cases h : b₁ = b₂ ∧ i₁ = i₂
          · rcases h with ⟨rfl, rfl⟩; simp
          · have hnot : ¬ (flipHalf j b₂ = flipHalf j b₁ ∧ i₂ = i₁) :=
              fun ⟨h1, h2⟩ => h ⟨hiff.mp h1, h2.symm⟩
            simp only [h, hnot, ↓reduceIte]
        · intro i _ hi; simp only [Ne.symm hi, and_false, ↓reduceIte, zero_mul]
        · intro h; exact absurd (Finset.mem_univ i₁) h
      · intro b _ hb
        apply Finset.sum_eq_zero; intro i _
        simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hQ_conj : ∀ (j : Fin m) (q : ℤ),
        Q j * X true (q * ((ds j : ℤ) * (L : ℤ))) * QT j =
        X false (q * ((ds j : ℤ) * (L : ℤ))) := by
      intro j q; ext ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [QT, Matrix.of_apply]
      rw [Finset.sum_eq_single (flipHalf j b₂)]
      · rw [Finset.sum_eq_single i₂]
        · simp only [and_self, ↓reduceIte, mul_one]
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          simp only [Q, X, Matrix.of_apply]
          rw [Finset.sum_eq_single (flipHalf j b₁)]
          · rw [Finset.sum_eq_single i₁]
            · simp only [and_self, ↓reduceIte, one_mul]
              by_cases hb : b₁ = b₂
              · subst hb; simp only [↓reduceIte]
                have hdiff : ((q * ((ds j : ℤ) * (L : ℤ)) : ℤ) : ℝ) * ang (flipHalf j b₁).1 =
                    ((q * ((ds j : ℤ) * (L : ℤ)) : ℤ) : ℝ) * ang b₁.1 +
                      (if b₁.1 j then -q else q : ℤ) * (2 * Real.pi) := by
                  have hds_ne : (ds j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hds_ge2 j; omega)
                  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                  have hang_diff : ang (flipHalf j b₁).1 - ang b₁.1 =
                      (if b₁.1 j then -(2 * Real.pi / ((ds j : ℝ) * (L : ℝ)))
                       else 2 * Real.pi / ((ds j : ℝ) * (L : ℝ))) := by
                    dsimp only [ang, flipHalf, Equiv.coe_fn_mk]
                    have hsum : (∑ l : Fin m, if Function.update b₁.1 j (!b₁.1 j) l then
                          2 * Real.pi / ((ds l : ℝ) * (L : ℝ)) else 0) -
                        (∑ l : Fin m, if b₁.1 l then 2 * Real.pi / ((ds l : ℝ) * (L : ℝ)) else 0) =
                        (if !b₁.1 j then 2 * Real.pi / ((ds j : ℝ) * (L : ℝ)) else 0) -
                        (if b₁.1 j then 2 * Real.pi / ((ds j : ℝ) * (L : ℝ)) else 0) := by
                      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
                      · simp
                      · intro l _ hlj; simp [Function.update_of_ne hlj]
                      · intro h; exact absurd (Finset.mem_univ j) h
                    have hsub : phi0 / (L : ℝ) + (∑ l : Fin m, if Function.update b₁.1 j (!b₁.1 j) l then
                          2 * Real.pi / ((ds l : ℝ) * (L : ℝ)) else 0) -
                        (phi0 / (L : ℝ) + ∑ l : Fin m, if b₁.1 l then 2 * Real.pi / ((ds l : ℝ) * (L : ℝ)) else 0) =
                        (∑ l : Fin m, if Function.update b₁.1 j (!b₁.1 j) l then
                          2 * Real.pi / ((ds l : ℝ) * (L : ℝ)) else 0) -
                        (∑ l : Fin m, if b₁.1 l then 2 * Real.pi / ((ds l : ℝ) * (L : ℝ)) else 0) := by ring
                    rw [hsub, hsum]
                    cases b₁.1 j <;> simp
                  have hcalc : ((q * ((ds j : ℤ) * (L : ℤ)) : ℤ) : ℝ) * (ang (flipHalf j b₁).1 - ang b₁.1) =
                      ((if b₁.1 j then -q else q : ℤ) : ℝ) * (2 * Real.pi) := by
                    rw [hang_diff]
                    cases b₁.1 j <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_mul,
                      Int.cast_natCast, Int.cast_neg] <;> field_simp [hds_ne, hL_ne]
                  linarith
                rw [hdiff, rot2_add_two_pi_int]
              · have hfb : flipHalf j b₁ ≠ flipHalf j b₂ := fun h => hb ((flipHalf j).injective h)
                simp [hb, hfb]
            · intro i _ hi; simp [Ne.symm hi]
            · intro h; exact absurd (Finset.mem_univ i₁) h
          · intro b _ hb; apply Finset.sum_eq_zero; intro i _; simp [Ne.symm hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hi; simp [Ne.symm hi]
        · intro h; exact absurd (Finset.mem_univ i₂) h
      · intro b _ hb; apply Finset.sum_eq_zero; intro i _; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    let jOf : Fin L → Fin m := fun u =>
      if h : rep u ∈ posFinset then ⟨(ePos.symm ⟨rep u, h⟩).val, by omega⟩ else ⟨0, hm_pos⟩
    have hjOf_rep : ∀ u v, rep u = rep v → jOf u = jOf v := by
      intro u v h; simp only [jOf, h]
    have hpar_false : bitParity (fun _ : Fin m => false) = false := by
      unfold bitParity
      have : ∀ l : List (Fin m), l.foldr (fun _ acc => xor false acc) false = false := fun l => by
        induction l with
        | nil => rfl
        | cons _ _ ih => simp
      exact this _
    have : Nonempty (HalfCube m false × Fin 2) := ⟨(⟨fun _ => false, hpar_false⟩, 0)⟩
    let M₁ : Fin L → Matrix (HalfCube m false × Fin 2) (HalfCube m false × Fin 2) ℝ :=
      fun u => X false (pot u + 1 - pot (advFin hL u 1))
    let M₂ : Fin L → Matrix (HalfCube m false × Fin 2) (HalfCube m false × Fin 2) ℝ :=
      fun u => Q (jOf u) * X true (pot u + 1 - pot (advFin hL u 1)) * QT (jOf (advFin hL u 1))
    have hM1_walk : ∀ (u : Fin L) (steps : ℕ),
        cycleWalkProd hL (D := fun _ => HalfCube m false × Fin 2) M₁ u steps =
        X false (pot u + (steps : ℤ) - pot (advFin hL u steps)) := by
      intro u steps; rw [cycleWalkProd_const_foldl]
      induction steps with
      | zero => simp [advFin_zero, hX_zero]
      | succ steps ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        dsimp only [M₁]
        rw [advFin_add]
        have hexp : pot u + (steps : ℤ) - pot (advFin hL u steps) +
            (pot (advFin hL u steps) + 1 - pot (advFin hL u (steps + 1))) =
            pot u + ((steps + 1 : ℕ) : ℤ) - pot (advFin hL u (steps + 1)) := by push_cast; ring
        rw [← hX_add, hexp]
    have hM2_walk : ∀ (u : Fin L) (steps : ℕ),
        cycleWalkProd hL (D := fun _ => HalfCube m false × Fin 2) M₂ u steps =
        Q (jOf u) * X true (pot u + (steps : ℤ) - pot (advFin hL u steps)) * QT (jOf (advFin hL u steps)) := by
      intro u steps; rw [cycleWalkProd_const_foldl]
      induction steps with
      | zero => simp [advFin_zero, hX_zero, hQQT]
      | succ steps ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        dsimp only [M₂]
        rw [advFin_add]
        calc (Q (jOf u) * X true (pot u + (steps : ℤ) - pot (advFin hL u steps)) * QT (jOf (advFin hL u steps))) *
              (Q (jOf (advFin hL u steps)) * X true (pot (advFin hL u steps) + 1 - pot (advFin hL u (steps + 1))) *
                QT (jOf (advFin hL u (steps + 1))))
            = Q (jOf u) * X true (pot u + (steps : ℤ) - pot (advFin hL u steps)) *
              (QT (jOf (advFin hL u steps)) * Q (jOf (advFin hL u steps))) *
              X true (pot (advFin hL u steps) + 1 - pot (advFin hL u (steps + 1))) *
              QT (jOf (advFin hL u (steps + 1))) := by simp only [Matrix.mul_assoc]
          _ = Q (jOf u) * (X true (pot u + (steps : ℤ) - pot (advFin hL u steps)) *
              X true (pot (advFin hL u steps) + 1 - pot (advFin hL u (steps + 1)))) *
              QT (jOf (advFin hL u (steps + 1))) := by
              rw [hQTQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Q (jOf u) * X true (pot u + ((steps + 1 : ℕ) : ℤ) - pot (advFin hL u (steps + 1))) *
              QT (jOf (advFin hL u (steps + 1))) := by
              have hexp : pot u + (steps : ℤ) - pot (advFin hL u steps) +
                  (pot (advFin hL u steps) + 1 - pot (advFin hL u (steps + 1))) =
                  pot u + ((steps + 1 : ℕ) : ℤ) - pot (advFin hL u (steps + 1)) := by push_cast; ring
              rw [← hX_add, hexp]
    refine ⟨HalfCube m false × Fin 2, inferInstance, inferInstance, inferInstance, M₁, M₂, ?_, ?_, ?_⟩
    · -- (1) Agreement on all `(u, len) ∈ 𝒜`!
      intro a ha hpos
      rw [hM1_walk, hM2_walk]
      obtain ⟨hrep, hdvd⟩ := hgauge a ha hpos
      rw [hjOf_rep (advFin hL a.1 a.2) a.1 hrep.symm]
      rcases hD (rep a.1) with h0 | h2
      · rw [h0] at hdvd
        simp only [Nat.cast_zero, zero_mul, zero_dvd_iff] at hdvd
        rw [hdvd, hX_zero, hX_zero, Matrix.mul_one, hQQT]
      · have hmem : rep a.1 ∈ posFinset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
        have hds_eq : ds (jOf a.1) = compD (rep a.1) := by
          dsimp only [jOf, ds]
          have hlt : (ePos.symm ⟨rep a.1, hmem⟩).val < k := (ePos.symm ⟨rep a.1, hmem⟩).2
          simp only [hmem, hlt, ↓reduceDIte]
          have hfin : (⟨(ePos.symm ⟨rep a.1, hmem⟩).val, hlt⟩ : Fin k) = ePos.symm ⟨rep a.1, hmem⟩ :=
            Fin.ext rfl
          rw [hfin, ePos.apply_symm_apply]
        obtain ⟨q, hq⟩ := hdvd
        have hq' : pot a.1 + (a.2 : ℤ) - pot (advFin hL a.1 a.2) = q * ((ds (jOf a.1) : ℤ) * (L : ℤ)) := by
          rw [hq, hds_eq]; ring
        rw [hq', hQ_conj (jOf a.1) q]
    · -- (2) Trace agreement on every `m_b ∈ mt` at every `r : Fin L`!
      intro mb hmb r
      obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hmb
      rw [hM1_walk, hM2_walk, advFin_mul_self]
      have hsub : pot r + ((mt[b] * L : ℕ) : ℤ) - pot r =
          (1 : ℤ) * ((ds ⟨k + b, by omega⟩ : ℤ) * (L : ℤ)) := by
        have hds_b : ds ⟨k + b, by omega⟩ = mt[b] := by
          dsimp only [ds]
          simp only [show ¬ (k + b < k) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
        rw [hds_b]; push_cast; ring
      rw [hsub]
      have htr2 : (Q (jOf r) * X true (1 * (↑(ds ⟨k + b, by omega⟩) * ↑L)) * QT (jOf r)).trace =
          (X true (1 * (↑(ds ⟨k + b, by omega⟩) * ↑L))).trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQTQ, Matrix.one_mul]
      have htr1 : (X false (1 * (↑(ds ⟨k + b, by omega⟩) * ↑L))).trace =
          (X true (1 * (↑(ds ⟨k + b, by omega⟩) * ↑L))).trace := by
        rw [← hQ_conj ⟨k + b, by omega⟩ 1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQTQ, Matrix.one_mul]
      rw [htr1, htr2]
    · -- (3) Strict trace separation at winding `1` (`Tr(M₁(0, L)) ≠ Tr(M₂(0, L))`)!
      rw [hM1_walk, hM2_walk, advFin_self]
      have hsubL : pot ⟨0, by omega⟩ + (L : ℤ) - pot ⟨0, by omega⟩ = (L : ℤ) := by ring
      rw [hsubL]
      have htr2 : (Q (jOf ⟨0, by omega⟩) * X true (L : ℤ) * QT (jOf ⟨0, by omega⟩)).trace =
          (X true (L : ℤ)).trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQTQ, Matrix.one_mul]
      rw [htr2]
      have htr_X : ∀ p : Bool, (X p (L : ℤ)).trace =
          ∑ b : HalfCube m p, 2 * Real.cos ((L : ℝ) * ang b.1) := by
        intro p
        simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, X, Matrix.of_apply, ↓reduceIte,
          Fin.sum_univ_two, TCQuiverComplete.rot2, Int.cast_natCast,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        apply Finset.sum_congr rfl; intro b _; ring
      rw [htr_X false, htr_X true]
      have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hLang : ∀ b : Fin m → Bool, (L : ℝ) * ang b =
          (∑ j : Fin m, (Real.pi / 2 - Real.pi / (ds j : ℝ))) +
          ∑ j : Fin m, if b j then 2 * Real.pi / (ds j : ℝ) else 0 := by
        intro b; dsimp only [ang, phi0]
        rw [mul_add, mul_div_cancel₀ _ hL_ne, Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro j _
        cases b j <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
        field_simp [hL_ne]
      have hcomb : (∑ b : HalfCube m false, 2 * Real.cos ((L : ℝ) * ang b.1)) -
          (∑ b : HalfCube m true, 2 * Real.cos ((L : ℝ) * ang b.1)) =
          2 * ∑ b : Fin m → Bool, (if bitParity b then (-1 : ℝ) else (1 : ℝ)) * Real.cos ((L : ℝ) * ang b) := by
        let f : (Fin m → Bool) → ℝ := fun b => 2 * Real.cos ((L : ℝ) * ang b)
        have hF : (∑ b : HalfCube m false, f b.1) =
            ∑ b : Fin m → Bool, if bitParity b = false then f b else 0 := by
          rw [← Finset.sum_filter]
          exact Finset.sum_bij (fun b _ => b.1)
            (fun b _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun b hb => ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        have hT : (∑ b : HalfCube m true, f b.1) =
            ∑ b : Fin m → Bool, if bitParity b = true then f b else 0 := by
          rw [← Finset.sum_filter]
          exact Finset.sum_bij (fun b _ => b.1)
            (fun b _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun b hb => ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        change (∑ b : HalfCube m false, f b.1) - (∑ b : HalfCube m true, f b.1) = _
        rw [hF, hT, ← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _
        cases bitParity b <;> simp [f] <;> ring
      have hre : (∑ b : Fin m → Bool, (if bitParity b then (-1 : ℝ) else (1 : ℝ)) * Real.cos ((L : ℝ) * ang b)) =
          ∏ j : Fin m, (2 * Real.sin (Real.pi / (ds j : ℝ))) := by
        have hC := congrArg Complex.re (parity_exp_sum_eq_prod ds)
        rw [Complex.re_sum] at hC
        have hlhs : (∑ b : Fin m → Bool,
            ((if bitParity b then (-1 : ℂ) else (1 : ℂ)) *
              Complex.exp (Complex.I * ((∑ j : Fin m, (Real.pi / 2 - Real.pi / (ds j : ℝ)) +
                ∑ j : Fin m, if b j then 2 * Real.pi / (ds j : ℝ) else 0 : ℝ) : ℂ))).re) =
            ∑ b : Fin m → Bool, (if bitParity b then (-1 : ℝ) else (1 : ℝ)) * Real.cos ((L : ℝ) * ang b) := by
          apply Finset.sum_congr rfl; intro b _
          rw [← hLang b, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          cases bitParity b <;>
            simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, Complex.neg_re,
              Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
              Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
        have hrhs : (∏ j : Fin m, ((2 * Real.sin (Real.pi / (ds j : ℝ)) : ℝ) : ℂ)).re =
            ∏ j : Fin m, (2 * Real.sin (Real.pi / (ds j : ℝ))) := by
          rw [← Complex.ofReal_prod, Complex.ofReal_re]
        rw [hlhs, hrhs] at hC; exact hC
      have hpos_prod : 0 < ∏ j : Fin m, (2 * Real.sin (Real.pi / (ds j : ℝ))) := by
        apply Finset.prod_pos; intro j _
        have hd2 : (2 : ℝ) ≤ (ds j : ℝ) := by exact_mod_cast hds_ge2 j
        have hlt1 : 0 < Real.pi / (ds j : ℝ) := div_pos Real.pi_pos (by linarith)
        have hlt2 : Real.pi / (ds j : ℝ) < Real.pi := by
          rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
        exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi hlt1 hlt2)
      intro hEq
      have hdiff0 : (∑ b : HalfCube m false, 2 * Real.cos ((L : ℝ) * ang b.1)) -
          (∑ b : HalfCube m true, 2 * Real.cos ((L : ℝ) * ang b.1)) = 0 := sub_eq_zero.mpr hEq
      rw [hcomb, hre] at hdiff0
      linarith

/-- Direct bridge to `TCDecidabilityCausalLift.mixed_quiver_trace_counterexample`: on a single-loop
quiver (`L = 1`), any `k` power-matrix premises `A^{dw a}` and `s` trace premises `Tr(A^{mt b})`
with `dw a, mt b ≥ 2` fail to identify `Tr(A)`. -/
theorem singleLoop_mixed_trace_counterexample
    {k s n : ℕ} (hks : k + s = n + 1)
    (dw : Fin k → ℕ) (hdw : ∀ a, 2 ≤ dw a)
    (mt : Fin s → ℕ) (hmt : ∀ b, 2 ≤ mt b) :
    ∃ (C C' : Matrix ((Fin n → Bool) × Fin 2) ((Fin n → Bool) × Fin 2) ℝ)
      (Q : Fin k → Matrix ((Fin n → Bool) × Fin 2) ((Fin n → Bool) × Fin 2) ℝ),
      (∀ a, Q a * Q a = 1) ∧
      (∀ a, Q a * C ^ (dw a) * Q a = C' ^ (dw a)) ∧
      (∀ b, (C ^ (mt b)).trace = (C' ^ (mt b)).trace) ∧
      C.trace ≠ C'.trace := by
  obtain ⟨C, C', Q, hQQ, hconj, _, htr, hne⟩ :=
    TCDecidabilityCausalLift.mixed_quiver_trace_counterexample hks dw hdw mt hmt
  exact ⟨C, C', Q, hQQ, hconj, htr, hne⟩

end MultiTraceRealTwin

/-! ### Part 2: 100% Complete, Poly-Time Decidable Dichotomy for `MixedQuiverTraceID` -/

section MixedQuiverTraceID

/-- A matrix-valued walk premise `(u, v, w, hw)` on a finite quiver `Q`. -/
abbrev WalkPrem (Q : FinQuiver) := Σ u v : Q.V, { w : List Q.E // IsWalk Q u v w }

/-- A scalar-trace closed-walk premise `(u, c, hc)` on a finite quiver `Q`. -/
abbrev ClosedWalkPrem (Q : FinQuiver) := Σ u : Q.V, { c : List Q.E // IsWalk Q u u c }

/-- **Mixed Matrix + Scalar-Trace Quiver Trace Identifiability (`MixedQuiverTraceID`):**
Does knowing `walkMat M w hw` for all `w ∈ 𝒲` AND `(walkMat M c hc).trace` for all `c ∈ 𝒞`
uniquely determine `(walkMat M T hT).trace` across ALL finite-dimensional real representations
of `Q`? -/
def MixedQuiverTraceID (Q : FinQuiver) (v₀ : Q.V) (T : List Q.E) (hT : IsWalk Q v₀ v₀ T)
    (𝒲 : Finset (WalkPrem Q)) (𝒞 : Finset (ClosedWalkPrem Q)) : Prop :=
  ∀ (D : Q.V → Type) [∀ v, Fintype (D v)] [∀ v, DecidableEq (D v)] [∀ v, Nonempty (D v)]
    (M₁ M₂ : QuiverRep Q D),
    (∀ p ∈ 𝒲, walkMat M₁ p.2.2.1 p.2.2.2 = walkMat M₂ p.2.2.1 p.2.2.2) →
    (∀ cp ∈ 𝒞, (walkMat M₁ cp.2.1 cp.2.2).trace = (walkMat M₂ cp.2.1 cp.2.2).trace) →
    (walkMat M₁ T hT).trace = (walkMat M₂ T hT).trace

/-- Predicate: closed walk `c` is a cyclic rotation of nonempty closed walk `T`. -/
def IsCyclicShiftOf {Q : FinQuiver} {T : List Q.E} (hL : 1 ≤ T.length) (c : List Q.E) : Prop :=
  ∃ r : Fin T.length, c = cyclicSubword hL r T.length

instance instDecidableIsCyclicShiftOf {Q : FinQuiver} {T : List Q.E} (hL : 1 ≤ T.length)
    (c : List Q.E) : Decidable (IsCyclicShiftOf hL c) :=
  inferInstanceAs (Decidable (∃ r : Fin T.length, c = cyclicSubword hL r T.length))

/-- Computable boolean check for whether `𝒞` contains a cyclic rotation of `T`. -/
def hasCyclicShiftBool {Q : FinQuiver} {T : List Q.E} (hL : 1 ≤ T.length)
    (𝒞 : List (ClosedWalkPrem Q)) : Bool :=
  𝒞.any (fun cp => decide (IsCyclicShiftOf hL cp.2.1))

/-- Computable poly-time boolean decider for `MixedQuiverTraceID Q v₀ T hT 𝒲 𝒞`! -/
def mixedQuiverTraceIDBool {Q : FinQuiver} {T : List Q.E} (hL : 1 ≤ T.length)
    (arcs : List (Fin T.length × ℕ)) (𝒞 : List (ClosedWalkPrem Q)) : Bool :=
  hasCyclicShiftBool hL 𝒞 || hasUnitWindingBool hL arcs

private lemma isWalk_split {Q : FinQuiver} {u v : Q.V} :
    ∀ (p q : List Q.E), IsWalk Q u v (p ++ q) →
      ∃ mid : Q.V, IsWalk Q u mid p ∧ IsWalk Q mid v q
  | [], q, h => ⟨u, rfl, h⟩
  | e :: p, q, ⟨hs, hrest⟩ => by
    obtain ⟨mid, hp, hq⟩ := isWalk_split p q hrest
    exact ⟨mid, ⟨hs, hp⟩, hq⟩

private lemma isWalk_head_src {Q : FinQuiver} {u v : Q.V} {e : Q.E} {rest : List Q.E}
    (h : IsWalk Q u v (e :: rest)) : Q.src e = u := h.1

/-- Cyclic rotation invariance of `walkMat` trace for ANY representation `M` of ANY quiver `Q`! -/
lemma trace_eq_of_isCyclicShiftOf {Q : FinQuiver} {v₀ u : Q.V} {T c : List Q.E}
    (hT : IsWalk Q v₀ v₀ T) (hL : 1 ≤ T.length) (hc : IsWalk Q u u c)
    (hshift : IsCyclicShiftOf hL c)
    {D : Q.V → Type} [∀ v, Fintype (D v)] [∀ v, DecidableEq (D v)]
    (M : QuiverRep Q D) :
    (walkMat M c hc).trace = (walkMat M T hT).trace := by
  obtain ⟨r, rfl⟩ := hshift
  let p := cyclicSubword hL ⟨0, by omega⟩ r.val
  let q := cyclicSubword hL r (T.length - r.val)
  have hadv0r : advFin hL ⟨0, by omega⟩ r.val = r := by
    ext; simp [advFin, Nat.mod_eq_of_lt r.2]
  have hadvr0 : advFin hL r (T.length - r.val) = ⟨0, by omega⟩ := by
    ext; simp only [advFin]; rw [Nat.add_sub_cancel' (le_of_lt r.2), Nat.mod_self]
  have hpq : p ++ q = T := by
    calc cyclicSubword hL ⟨0, by omega⟩ r.val ++ cyclicSubword hL r (T.length - r.val)
        = cyclicSubword hL ⟨0, by omega⟩ r.val ++
            cyclicSubword hL (advFin hL ⟨0, by omega⟩ r.val) (T.length - r.val) := by rw [hadv0r]
      _ = cyclicSubword hL ⟨0, by omega⟩ (r.val + (T.length - r.val)) :=
            (cyclicSubword_append hL ⟨0, by omega⟩ r.val (T.length - r.val)).symm
      _ = T := by rw [Nat.add_sub_cancel' (le_of_lt r.2), cyclicSubword_self]
  have hqp : q ++ p = cyclicSubword hL r T.length := by
    calc cyclicSubword hL r (T.length - r.val) ++ cyclicSubword hL ⟨0, by omega⟩ r.val
        = cyclicSubword hL r (T.length - r.val) ++
            cyclicSubword hL (advFin hL r (T.length - r.val)) r.val := by rw [hadvr0]
      _ = cyclicSubword hL r (T.length - r.val + r.val) :=
            (cyclicSubword_append hL r (T.length - r.val) r.val).symm
      _ = cyclicSubword hL r T.length := by rw [Nat.sub_add_cancel (le_of_lt r.2)]
  obtain ⟨mid, hp, hq⟩ := isWalk_split p q (hpq.symm ▸ hT)
  -- Show `mid = u` by comparing the first edge of `q` (`T[r]`) with the first edge of `q ++ p`!
  have hq_ne : q ≠ [] := by
    intro hnil
    have hlen : q.length = 0 := by rw [hnil]; rfl
    simp only [q, cyclicSubword, List.length_ofFn] at hlen
    have := r.2; omega
  obtain ⟨e₀, q', hq_cons⟩ := List.exists_cons_of_ne_nil hq_ne
  have hmid_src : Q.src e₀ = mid := isWalk_head_src (hq_cons ▸ hq)
  have hu_src : Q.src e₀ = u := by
    have hc' : IsWalk Q u u (e₀ :: (q' ++ p)) := by
      have : cyclicSubword hL r T.length = e₀ :: (q' ++ p) := by rw [← hqp, hq_cons]; rfl
      exact this ▸ hc
    exact isWalk_head_src hc'
  have hmid_u : mid = u := hmid_src.symm.trans hu_src
  subst hmid_u
  rw [walkMat_congr M hc (hq.append hp) hqp.symm, walkMat_congr M hT (hp.append hq) hpq.symm,
    walkMat_append M hq hp, walkMat_append M hp hq, Matrix.trace_mul_comm]

/-- Evaluate `(walkMat (unrollRep hL M) c hc).trace` on ANY closed walk `c`! -/
lemma trace_unrollRep_closedWalk_eq {Q : FinQuiver} {T : List Q.E} (hL : 1 ≤ T.length)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (M₁ M₂ : Fin T.length → Matrix ι ι ℝ)
    {u : Q.V} (c : List Q.E) (hc : IsWalk Q u u c)
    (hnot_shift : ¬ IsCyclicShiftOf hL c)
    (hhigher : ∀ m : ℕ, 2 ≤ m → c.length = m * T.length → ∀ r : Fin T.length,
      (cycleWalkProd hL (D := fun _ => ι) M₁ r (m * T.length)).trace =
      (cycleWalkProd hL (D := fun _ => ι) M₂ r (m * T.length)).trace) :
    (walkMat (unrollRep hL M₁) c hc).trace = (walkMat (unrollRep hL M₂) c hc).trace := by
  by_cases hlen0 : c.length = 0
  · have hc_nil : c = [] := List.eq_nil_of_length_eq_zero hlen0
    subst hc_nil; cases hc
    simp [walkMat]
  · simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
    simp_rw [walkMat_unrollRep]
    apply Finset.sum_congr rfl; intro r _
    by_cases hdiv : T.length ∣ c.length
    · obtain ⟨m, hm⟩ := hdiv
      have hm_eq : c.length = m * T.length := by rw [hm, mul_comm]
      by_cases hm0 : m = 0
      · subst hm0; simp only [zero_mul] at hm_eq; exact absurd hm_eq hlen0
      · by_cases hm1 : m = 1
        · subst hm1; simp only [one_mul] at hm_eq
          have hne : ∀ s : Fin T.length, ¬ (c = cyclicSubword hL s c.length ∧ s = advFin hL s c.length) := by
            intro s ⟨hsub, _⟩
            exact hnot_shift ⟨s, by rwa [hm_eq] at hsub⟩
          have hne_r := hne r
          apply Finset.sum_congr rfl; intro x _
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne_r),
              ite_eq_right_of_eq_false _ _ (eq_false hne_r)]
        · have hm2 : 2 ≤ m := by omega
          by_cases hcond : c = cyclicSubword hL r c.length ∧ r = advFin hL r c.length
          · trans (∑ x : ι, cycleWalkProd hL (D := fun _ => ι) M₁ r c.length x x)
            · apply Finset.sum_congr rfl; intro x _
              exact ite_eq_left_of_eq_true _ _ (eq_true hcond)
            · trans (∑ x : ι, cycleWalkProd hL (D := fun _ => ι) M₂ r c.length x x)
              · rw [hm_eq]
                have htr := hhigher m hm2 hm_eq r
                simpa only [Matrix.trace, Matrix.diag] using htr
              · apply Finset.sum_congr rfl; intro x _
                exact (ite_eq_left_of_eq_true _ _ (eq_true hcond)).symm
          · apply Finset.sum_congr rfl; intro x _
            rw [ite_eq_right_of_eq_false _ _ (eq_false hcond),
                ite_eq_right_of_eq_false _ _ (eq_false hcond)]
    · have hne_adv : r ≠ advFin hL r c.length := by
        intro hEq
        have hval := congrArg Fin.val hEq
        simp only [advFin] at hval
        have hmod : (r.val + c.length) % T.length = r.val % T.length := by
          rw [← hval, Nat.mod_eq_of_lt r.2]
        have hdvd : T.length ∣ c.length := by
          have := (Nat.modEq_iff_dvd' (Nat.le_add_right r.val c.length)).mp hmod.symm
          rwa [Nat.add_sub_cancel_left] at this
        exact hdiv hdvd
      have hcond : ¬ (c = cyclicSubword hL r c.length ∧ r = advFin hL r c.length) :=
        fun h => hne_adv h.2
      apply Finset.sum_congr rfl; intro x _
      rw [ite_eq_right_of_eq_false _ _ (eq_false hcond),
          ite_eq_right_of_eq_false _ _ (eq_false hcond)]

/-- Helper: `unrollRep` preserves every walk premise `p ∈ 𝒲` whenever `M₁, M₂` agree on `subwordArcs hL 𝒲`. -/
private lemma unrollRep_agrees_on_walkPrems {Q : FinQuiver} {T : List Q.E} (hL : 1 ≤ T.length)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (𝒲 : Finset (WalkPrem Q))
    (M₁ M₂ : Fin T.length → Matrix ι ι ℝ)
    (hagree : ∀ a ∈ subwordArcs hL 𝒲, 1 ≤ a.2 →
      cycleWalkProd hL (D := fun _ => ι) M₁ a.1 a.2 =
      cycleWalkProd hL (D := fun _ => ι) M₂ a.1 a.2) :
    ∀ p ∈ 𝒲, walkMat (unrollRep hL M₁) p.2.2.1 p.2.2.2 =
      walkMat (unrollRep hL M₂) p.2.2.1 p.2.2.2 := by
  intro p hp
  ext ⟨r, i⟩ ⟨s, j⟩
  rw [walkMat_unrollRep, walkMat_unrollRep]
  by_cases hc : p.2.2.1 = cyclicSubword hL r p.2.2.1.length ∧ s = advFin hL r p.2.2.1.length
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc)]
    by_cases hlen0 : p.2.2.1.length = 0
    · rw [hlen0, cycleWalkProd, cycleWalkProd]
    · have hpos : 1 ≤ p.2.2.1.length := by omega
      have hmemA : (r, p.2.2.1.length) ∈ subwordArcs hL 𝒲 :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ r,
          Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩, hpos, p, hp, hc.1⟩
      rw [hagree (r, p.2.2.1.length) hmemA hpos]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc)]

/-- Helper: trace of `unrollRep hL M` on `T` equals `sym(T) * (cycleWalkProd M 0 L).trace` with `sym(T) ≥ 1`! -/
lemma trace_unrollRep_target {Q : FinQuiver} {v₀ : Q.V} {T : List Q.E}
    (hT : IsWalk Q v₀ v₀ T) (hL : 1 ≤ T.length)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Fin T.length → Matrix ι ι ℝ) :
    (walkMat (unrollRep hL M) T hT).trace =
      ((Finset.univ.filter (fun r : Fin T.length => T = cyclicSubword hL r T.length)).card : ℝ) *
        (cycleWalkProd hL (D := fun _ => ι) M ⟨0, by omega⟩ T.length).trace := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
  simp_rw [walkMat_unrollRep, advFin_self, and_true]
  trans (∑ r : Fin T.length,
    if T = cyclicSubword hL r T.length then
      (cycleWalkProd hL (D := fun _ => ι) M ⟨0, by omega⟩ T.length).trace
    else 0)
  · apply Finset.sum_congr rfl; intro r _
    split_ifs with hmatch
    · exact cycleWalkProd_trace_shift hL M r
    · simp
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; rfl

/-- **HEADLINE THEOREM 1 — 100% Complete Dichotomy for `MixedQuiverTraceID`
(`mixedQuiverTraceID_iff`):**
For EVERY finite quiver `Q`, EVERY nonempty closed walk `T`, EVERY finite matrix walk-premise set
`𝒲`, and EVERY finite scalar-trace closed-walk premise set `𝒞`:
```
MixedQuiverTraceID Q v₀ T hT 𝒲 𝒞
  ↔  (∃ cp ∈ 𝒞, IsCyclicShiftOf hL cp.2.1) ∨ HasUnitWindingCycle T.length hL (subwordArcs hL 𝒲)
``` -/
theorem mixedQuiverTraceID_iff (Q : FinQuiver) (v₀ : Q.V) (T : List Q.E)
    (hT : IsWalk Q v₀ v₀ T) (hL : 1 ≤ T.length)
    (𝒲 : Finset (WalkPrem Q)) (𝒞 : Finset (ClosedWalkPrem Q)) :
    MixedQuiverTraceID Q v₀ T hT 𝒲 𝒞 ↔
      (∃ cp ∈ 𝒞, IsCyclicShiftOf hL cp.2.1) ∨ HasUnitWindingCycle T.length hL (subwordArcs hL 𝒲) := by
  let 𝒜 := subwordArcs hL 𝒲
  let arcs := 𝒜.toList
  have harcs : ∀ a, a ∈ arcs ↔ a ∈ 𝒜 := fun a => Finset.mem_toList
  constructor
  · intro hid
    by_cases hshift : ∃ cp ∈ 𝒞, IsCyclicShiftOf hL cp.2.1
    · exact Or.inl hshift
    · right
      by_cases hbool : hasUnitWindingBool hL arcs = true
      · exact hasUnitWindingCycle_of_bool hL (fun a ha => (harcs a).mp ha) hbool
      · exfalso
        have hfalse : hasUnitWindingBool hL arcs = false := Bool.eq_false_iff.mpr hbool
        obtain ⟨rep, pot, compD, hD, hgauge⟩ := component_gauge_of_bool_false hL harcs hfalse
        -- Collect all higher-winding trace multipliers `m = cp.c.length / L ≥ 2` from `𝒞`!
        let mt : List ℕ := (𝒞.toList.map (fun cp => cp.2.1.length / T.length)).filter (fun m => decide (2 ≤ m))
        have hmt : ∀ m ∈ mt, 2 ≤ m := by
          intro m hm
          exact of_decide_eq_true (List.mem_filter.mp hm).2
        obtain ⟨ι, _, _, _, M₁, M₂, hagree, htr_mt, htr_ne⟩ :=
          exists_real_cycle_twin_of_gauge_and_traces hL rep pot compD hD hgauge mt hmt
        have hpremW := unrollRep_agrees_on_walkPrems hL 𝒲 M₁ M₂ hagree
        have hpremC : ∀ cp ∈ 𝒞,
            (walkMat (unrollRep hL M₁) cp.2.1 cp.2.2).trace =
            (walkMat (unrollRep hL M₂) cp.2.1 cp.2.2).trace := by
          intro cp hcp
          refine trace_unrollRep_closedWalk_eq hL M₁ M₂ cp.2.1 cp.2.2
            (fun hs => hshift ⟨cp, hcp, hs⟩) ?_
          intro m hm2 hm_eq r
          have hm_mem : m ∈ mt := by
            refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨cp, Finset.mem_toList.mpr hcp, ?_⟩, decide_eq_true hm2⟩
            rw [hm_eq, Nat.mul_div_cancel _ (by omega)]
          exact htr_mt m hm_mem r
        have : Nonempty (Fin T.length) := ⟨⟨0, by omega⟩⟩
        have hEqT := hid (fun _ => Fin T.length × ι) (unrollRep hL M₁) (unrollRep hL M₂) hpremW hpremC
        rw [trace_unrollRep_target hT hL M₁, trace_unrollRep_target hT hL M₂] at hEqT
        have hcard_pos : 0 < (Finset.univ.filter (fun r : Fin T.length => T = cyclicSubword hL r T.length)).card :=
          Finset.card_pos.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cyclicSubword_self hL).symm⟩⟩
        exact htr_ne (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcard_pos)) hEqT)
  · rintro (⟨cp, hcp, hshift⟩ | hcyc)
    · intro D _ _ _ M₁ M₂ _ hpremC
      rw [← trace_eq_of_isCyclicShiftOf hT hL cp.2.2 hshift M₁,
          ← trace_eq_of_isCyclicShiftOf hT hL cp.2.2 hshift M₂]
      exact hpremC cp hcp
    · intro D _ _ _ M₁ M₂ hpremW _
      exact (arcTNGenInv_to_quiverTNGenInv hT hL 𝒲 (hasUnitWindingCycle_imp_arcTNGenInv hcyc)).sound
        D M₁ M₂ hpremW

/-- **HEADLINE THEOREM 2 — 100% Completeness of `{cyclic-shift trace match} ∪ QuiverTNGenInv`
(`mixedQuiverTraceID_iff_tngeninv_or_shift`):** -/
theorem mixedQuiverTraceID_iff_tngeninv_or_shift (Q : FinQuiver) (v₀ : Q.V) (T : List Q.E)
    (hT : IsWalk Q v₀ v₀ T) (hL : 1 ≤ T.length)
    (𝒲 : Finset (WalkPrem Q)) (𝒞 : Finset (ClosedWalkPrem Q)) :
    MixedQuiverTraceID Q v₀ T hT 𝒲 𝒞 ↔
      (∃ cp ∈ 𝒞, IsCyclicShiftOf hL cp.2.1) ∨ QuiverTNGenInvDerives Q v₀ T hT 𝒲 := by
  rw [mixedQuiverTraceID_iff Q v₀ T hT hL 𝒲 𝒞, ← quiverTraceID_iff_hasUnitWindingCycle Q v₀ T hT hL 𝒲,
    quiverTraceID_iff_tngeninv Q v₀ T hT hL 𝒲]

/-- **HEADLINE THEOREM 3 — Exact Equivalence with Computable Poly-Time Boolean Decider
(`mixedQuiverTraceID_iff_bool`):** -/
theorem mixedQuiverTraceID_iff_bool (Q : FinQuiver) (v₀ : Q.V) (T : List Q.E)
    (hT : IsWalk Q v₀ v₀ T) (hL : 1 ≤ T.length)
    (𝒲 : Finset (WalkPrem Q)) (𝒞 : Finset (ClosedWalkPrem Q))
    (arcs : List (Fin T.length × ℕ)) (harcs : ∀ a, a ∈ arcs ↔ a ∈ subwordArcs hL 𝒲)
    (cList : List (ClosedWalkPrem Q)) (hcList : ∀ cp, cp ∈ cList ↔ cp ∈ 𝒞) :
    MixedQuiverTraceID Q v₀ T hT 𝒲 𝒞 ↔ mixedQuiverTraceIDBool hL arcs cList = true := by
  rw [mixedQuiverTraceID_iff Q v₀ T hT hL 𝒲 𝒞,
    ← quiverTraceID_iff_hasUnitWindingCycle Q v₀ T hT hL 𝒲,
    quiverTraceID_iff_bool Q v₀ T hT hL 𝒲 arcs harcs]
  simp only [mixedQuiverTraceIDBool, Bool.or_eq_true, hasCyclicShiftBool, List.any_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro (⟨cp, hcp, hs⟩ | hW)
    · exact Or.inl ⟨cp, (hcList cp).mpr hcp, hs⟩
    · exact Or.inr hW
  · rintro (⟨cp, hcp, hs⟩ | hW)
    · exact Or.inl ⟨cp, (hcList cp).mp hcp, hs⟩
    · exact Or.inr hW

end MixedQuiverTraceID

/-! ### Part 3: Complete Exact Dichotomy for Arbitrary Linear Combinations of Closed-Walk Traces (`LinearMixedQuiverTraceID`) -/

section LinearMixedQuiverTraceID

/-- A formal real linear combination of closed-walk traces on a finite quiver `Q`:
`evalTraceForm M [(c₁, w₁), ..., (cᵣ, wᵣ)] = ∑_i c_i * Tr(walkMat M w_i)`. -/
abbrev TraceLinearForm (Q : FinQuiver) := List (ℝ × ClosedWalkPrem Q)

/-- Evaluate a `TraceLinearForm Q` on a quiver representation `M`. -/
noncomputable def evalTraceForm {Q : FinQuiver} {D : Q.V → Type}
    [∀ v, Fintype (D v)] [∀ v, DecidableEq (D v)]
    (M : QuiverRep Q D) (f : TraceLinearForm Q) : ℝ :=
  (f.map (fun p => p.1 * (walkMat M p.2.2.1 p.2.2.2).trace)).sum

/-- **Linear Mixed Quiver Trace Identifiability (`LinearMixedQuiverTraceID`):**
Does knowing matrix walks `𝒲` AND arbitrary linear-combination scalar-trace premises `ℒ`
uniquely determine a linear-combination scalar-trace target `L_targ` across all finite-dimensional
real representations of `Q`? -/
def LinearMixedQuiverTraceID (Q : FinQuiver)
    (𝒲 : Finset (WalkPrem Q)) (ℒ : List (TraceLinearForm Q)) (L_targ : TraceLinearForm Q) : Prop :=
  ∀ (D : Q.V → Type) [∀ v, Fintype (D v)] [∀ v, DecidableEq (D v)] [∀ v, Nonempty (D v)]
    (M₁ M₂ : QuiverRep Q D),
    (∀ p ∈ 𝒲, walkMat M₁ p.2.2.1 p.2.2.2 = walkMat M₂ p.2.2.1 p.2.2.2) →
    (∀ f ∈ ℒ, evalTraceForm M₁ f = evalTraceForm M₂ f) →
    evalTraceForm M₁ L_targ = evalTraceForm M₂ L_targ

/-- Cyclic-shift equivalence relation on closed walks (including empty walks). -/
def cyclicEquiv {Q : FinQuiver} (c₁ c₂ : List Q.E) : Prop :=
  (c₁ = [] ∧ c₂ = []) ∨ ∃ h1 : 1 ≤ c₁.length, IsCyclicShiftOf h1 c₂

private lemma cyclicEquiv_refl {Q : FinQuiver} (c : List Q.E) : cyclicEquiv c c := by
  by_cases h0 : c.length = 0
  · left; exact ⟨List.eq_nil_of_length_eq_zero h0, List.eq_nil_of_length_eq_zero h0⟩
  · right; exact ⟨by omega, ⟨⟨0, by omega⟩, (cyclicSubword_self (by omega)).symm⟩⟩

private lemma cyclicEquiv_symm {Q : FinQuiver} {c₁ c₂ : List Q.E}
    (h : cyclicEquiv c₁ c₂) : cyclicEquiv c₂ c₁ := by
  rcases h with ⟨rfl, rfl⟩ | ⟨h1, r, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · right
    have hlen : (cyclicSubword h1 r c₁.length).length = c₁.length := by
      simp [cyclicSubword]
    have h2 : 1 ≤ (cyclicSubword h1 r c₁.length).length := by omega
    refine ⟨h2, ⟨(c₁.length - r.val) % c₁.length, by rw [hlen]; exact Nat.mod_lt _ (by omega)⟩, ?_⟩
    apply List.ext_getElem
    · simp [cyclicSubword]
    · intro k hk1 hk2
      simp only [cyclicSubword, List.getElem_ofFn, List.length_ofFn, Fin.val_cast]
      congr 1
      have hr : r.val < c₁.length := r.2
      rw [Nat.mod_add_mod, Nat.add_mod_mod]
      have hadd : r.val + (c₁.length - r.val + k) = k + c₁.length := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hk1]

private lemma cyclicEquiv_trans {Q : FinQuiver} {c₁ c₂ c₃ : List Q.E}
    (h12 : cyclicEquiv c₁ c₂) (h23 : cyclicEquiv c₂ c₃) : cyclicEquiv c₁ c₃ := by
  rcases h12 with ⟨rfl, rfl⟩ | ⟨h1, r₁, rfl⟩
  · rcases h23 with ⟨_, rfl⟩ | ⟨h0, _⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · simp at h0
  · rcases h23 with ⟨hnil, _⟩ | ⟨h2, r₂, rfl⟩
    · have hlen0 : (cyclicSubword h1 r₁ c₁.length).length = 0 := by rw [hnil]; rfl
      have hlen : (cyclicSubword h1 r₁ c₁.length).length = c₁.length := by simp [cyclicSubword]
      omega
    · right
      have hlen : (cyclicSubword h1 r₁ c₁.length).length = c₁.length := by simp [cyclicSubword]
      refine ⟨h1, ⟨(r₁.val + r₂.val) % c₁.length, Nat.mod_lt _ (by omega)⟩, ?_⟩
      apply List.ext_getElem
      · simp [cyclicSubword]
      · intro k hk1 hk2
        simp only [cyclicSubword, List.getElem_ofFn, List.length_ofFn, Fin.val_cast]
        congr 1
        rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

private lemma trace_eq_of_cyclicEquiv {Q : FinQuiver} {u₁ u₂ : Q.V} {c₁ c₂ : List Q.E}
    (hc₁ : IsWalk Q u₁ u₁ c₁) (hc₂ : IsWalk Q u₂ u₂ c₂)
    (heq : cyclicEquiv c₁ c₂)
    {D : Q.V → Type} [∀ v, Fintype (D v)] [∀ v, DecidableEq (D v)]
    (M₁ M₂ : QuiverRep Q D) :
    (walkMat M₁ c₁ hc₁).trace - (walkMat M₂ c₁ hc₁).trace =
    (walkMat M₁ c₂ hc₂).trace - (walkMat M₂ c₂ hc₂).trace := by
  rcases heq with ⟨rfl, rfl⟩ | ⟨h1, hshift⟩
  · cases hc₁; cases hc₂; simp [walkMat]
  · rw [trace_eq_of_isCyclicShiftOf hc₁ h1 hc₂ hshift M₁,
        trace_eq_of_isCyclicShiftOf hc₁ h1 hc₂ hshift M₂]

/-- Scalar scaling of a quiver representation: `(scaleRep α M) e = α • M e`. -/
def scaleRep {Q : FinQuiver} {D : Q.V → Type} (α : ℝ) (M : QuiverRep Q D) : QuiverRep Q D :=
  fun e => α • M e

private lemma walkMat_scaleRep {Q : FinQuiver} {D : Q.V → Type}
    [∀ v, Fintype (D v)] [∀ v, DecidableEq (D v)]
    (α : ℝ) (M : QuiverRep Q D) {u v : Q.V} (w : List Q.E) (hw : IsWalk Q u v w) :
    walkMat (scaleRep α M) w hw = (α ^ w.length) • walkMat M w hw := by
  induction w generalizing u with
  | nil => cases hw; simp [walkMat]
  | cons e rest ih =>
    rcases hw with ⟨hs, hrest⟩
    subst hs
    simp only [walkMat, scaleRep, ih hrest, List.length_cons, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, pow_succ]

/-- Direct sum of a finite indexed family of quiver representations over `J`. -/
def directSumRep {Q : FinQuiver} {J : Type} [Fintype J] [DecidableEq J]
    {Ds : J → Q.V → Type} (Ms : ∀ j, QuiverRep Q (Ds j)) :
    QuiverRep Q (fun v => Σ j : J, Ds j v) :=
  fun e => Matrix.of fun p q =>
    if h : p.1 = q.1 then Ms p.1 e p.2 (h ▸ q.2) else 0

private lemma walkMat_directSumRep {Q : FinQuiver} {J : Type} [Fintype J] [DecidableEq J]
    {Ds : J → Q.V → Type} [∀ j v, Fintype (Ds j v)] [∀ j v, DecidableEq (Ds j v)]
    (Ms : ∀ j, QuiverRep Q (Ds j)) {u v : Q.V} (w : List Q.E) (hw : IsWalk Q u v w)
    (p : Σ j : J, Ds j u) (q : Σ j : J, Ds j v) :
    walkMat (directSumRep Ms) w hw p q =
      if h : p.1 = q.1 then walkMat (Ms p.1) w hw p.2 (h ▸ q.2) else 0 := by
  induction w generalizing u p with
  | nil =>
    cases hw
    rcases p with ⟨j₁, x₁⟩; rcases q with ⟨j₂, x₂⟩
    simp only [walkMat, Matrix.one_apply, Sigma.mk.injEq]
    by_cases hj : j₁ = j₂
    · subst hj; simp
    · simp [hj]
  | cons e rest ih =>
    rcases hw with ⟨hs, hrest⟩
    subst hs
    rcases p with ⟨j₁, x₁⟩; rcases q with ⟨j₂, x₂⟩
    simp only [walkMat, Matrix.mul_apply, Fintype.sum_sigma]
    rw [Finset.sum_eq_single j₁]
    · dsimp only [directSumRep, Matrix.of_apply]
      simp only [↓reduceDIte]
      by_cases hj : j₁ = j₂
      · subst hj
        simp only [↓reduceDIte]
        apply Finset.sum_congr rfl; intro y _
        rw [ih hrest ⟨j₁, y⟩]
        simp
      · simp only [hj, ↓reduceDIte]
        apply Finset.sum_eq_zero; intro y _
        rw [ih hrest ⟨j₁, y⟩]
        simp [hj]
    · intro j' _ hne
      apply Finset.sum_eq_zero; intro y _
      dsimp only [directSumRep, Matrix.of_apply]
      have hne' : j₁ ≠ j' := Ne.symm hne
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ j₁) h

private lemma trace_directSumRep {Q : FinQuiver} {J : Type} [Fintype J] [DecidableEq J]
    {Ds : J → Q.V → Type} [∀ j v, Fintype (Ds j v)] [∀ j v, DecidableEq (Ds j v)]
    (Ms : ∀ j, QuiverRep Q (Ds j)) {u : Q.V} (c : List Q.E) (hc : IsWalk Q u u c) :
    (walkMat (directSumRep Ms) c hc).trace =
      ∑ j : J, (walkMat (Ms j) c hc).trace := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sigma]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro x _
  rw [walkMat_directSumRep]; simp

/-- **Isolated Trace-Shift Perturbation Lemma (`exists_isolated_trace_twin`):**
For ANY closed walk `T` (`1 ≤ T.length`) that is NOT identifiable from `𝒲`, ANY finite list `𝒪`
of closed walks none of which is cyclically equivalent to `T`, and ANY prescribed real shift `δ : ℝ`,
there exist `(D, M₁, M₂)` agreeing on ALL `𝒲` and ALL `c ∈ 𝒪`, with
`(walkMat M₁ T hT).trace - (walkMat M₂ T hT).trace = δ`! -/
theorem exists_isolated_trace_twin (Q : FinQuiver) (v₀ : Q.V) (T : List Q.E)
    (hT : IsWalk Q v₀ v₀ T) (hL : 1 ≤ T.length)
    (𝒲 : Finset (WalkPrem Q)) (hnotID : ¬ QuiverTraceID Q v₀ T hT 𝒲)
    (𝒪 : List (ClosedWalkPrem Q)) (hdisj : ∀ cp ∈ 𝒪, ¬ cyclicEquiv T cp.2.1)
    (δ : ℝ) :
    ∃ (D : Q.V → Type) (_ : ∀ v, Fintype (D v)) (_ : ∀ v, DecidableEq (D v)) (_ : ∀ v, Nonempty (D v))
      (M₁ M₂ : QuiverRep Q D),
      (∀ p ∈ 𝒲, walkMat M₁ p.2.2.1 p.2.2.2 = walkMat M₂ p.2.2.1 p.2.2.2) ∧
      (∀ cp ∈ 𝒪, (walkMat M₁ cp.2.1 cp.2.2).trace = (walkMat M₂ cp.2.1 cp.2.2).trace) ∧
      (walkMat M₁ T hT).trace - (walkMat M₂ T hT).trace = δ := by
  by_cases hδ0 : δ = 0
  · subst hδ0
    refine ⟨fun _ => Unit, fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
      fun _ => 0, fun _ => 0, fun _ _ => rfl, fun _ _ => rfl, sub_self _⟩
  · let 𝒜 := subwordArcs hL 𝒲
    let arcs := 𝒜.toList
    have harcs : ∀ a, a ∈ arcs ↔ a ∈ 𝒜 := fun a => Finset.mem_toList
    have hfalse : hasUnitWindingBool hL arcs = false := by
      by_contra hnb
      have ht : hasUnitWindingBool hL arcs = true := Bool.eq_true_of_not_eq_false hnb
      exact hnotID ((quiverTraceID_iff_bool Q v₀ T hT hL 𝒲 arcs harcs).mpr ht)
    obtain ⟨rep, pot, compD, hD, hgauge⟩ := component_gauge_of_bool_false hL harcs hfalse
    let mt : List ℕ := (𝒪.map (fun cp => cp.2.1.length / T.length)).filter (fun m => decide (2 ≤ m))
    have hmt : ∀ m ∈ mt, 2 ≤ m := fun m hm => of_decide_eq_true (List.mem_filter.mp hm).2
    obtain ⟨ι, hfin, hdec, hne, M₁, M₂, hagree, htr_mt, htr_ne⟩ :=
      exists_real_cycle_twin_of_gauge_and_traces hL rep pot compD hD hgauge mt hmt
    have hpremW := unrollRep_agrees_on_walkPrems hL 𝒲 M₁ M₂ hagree
    have hpremO : ∀ cp ∈ 𝒪,
        (walkMat (unrollRep hL M₁) cp.2.1 cp.2.2).trace =
        (walkMat (unrollRep hL M₂) cp.2.1 cp.2.2).trace := by
      intro cp hcp
      refine trace_unrollRep_closedWalk_eq hL M₁ M₂ cp.2.1 cp.2.2
        (fun hs => hdisj cp hcp (Or.inr ⟨hL, hs⟩)) ?_
      intro m hm2 hm_eq r
      have hm_mem : m ∈ mt := by
        refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨cp, hcp, ?_⟩, decide_eq_true hm2⟩
        rw [hm_eq, Nat.mul_div_cancel _ (by omega)]
      exact htr_mt m hm_mem r
    let Δ : ℝ := (walkMat (unrollRep hL M₁) T hT).trace - (walkMat (unrollRep hL M₂) T hT).trace
    have hΔ_ne : Δ ≠ 0 := by
      intro h0
      have hEq := sub_eq_zero.mp h0
      rw [trace_unrollRep_target hT hL M₁, trace_unrollRep_target hT hL M₂] at hEq
      have hcard_pos : 0 < (Finset.univ.filter (fun r : Fin T.length => T = cyclicSubword hL r T.length)).card :=
        Finset.card_pos.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cyclicSubword_self hL).symm⟩⟩
      exact htr_ne (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcard_pos)) hEq)
    -- Swap `(M₁, M₂)` if `δ / Δ < 0`, then scale both by `α = (|δ| / |Δ|)^(1 / L) > 0`!
    let α : ℝ := (|δ| / |Δ|) ^ ((T.length : ℝ)⁻¹)
    have hratio_pos : 0 < |δ| / |Δ| := div_pos (abs_pos.mpr hδ0) (abs_pos.mpr hΔ_ne)
    have hα_pow : α ^ T.length = |δ| / |Δ| := by
      dsimp only [α]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hratio_pos),
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    have : Nonempty (Fin T.length) := ⟨⟨0, by omega⟩⟩
    by_cases hsign : 0 ≤ δ / Δ
    · refine ⟨fun _ => Fin T.length × ι, fun _ => inferInstance, fun _ => inferInstance,
        fun _ => inferInstance, scaleRep α (unrollRep hL M₁), scaleRep α (unrollRep hL M₂),
        ?_, ?_, ?_⟩
      · intro p hp; rw [walkMat_scaleRep, walkMat_scaleRep, hpremW p hp]
      · intro cp hcp
        rw [walkMat_scaleRep, walkMat_scaleRep, Matrix.trace_smul, Matrix.trace_smul, hpremO cp hcp]
      · rw [walkMat_scaleRep, walkMat_scaleRep, Matrix.trace_smul, Matrix.trace_smul,
          smul_eq_mul, smul_eq_mul, ← mul_sub, hα_pow]
        have habs : |δ| / |Δ| = δ / Δ := by
          rw [← abs_div, abs_of_nonneg hsign]
        rw [habs, div_mul_cancel₀ _ hΔ_ne]
    · refine ⟨fun _ => Fin T.length × ι, fun _ => inferInstance, fun _ => inferInstance,
        fun _ => inferInstance, scaleRep α (unrollRep hL M₂), scaleRep α (unrollRep hL M₁),
        ?_, ?_, ?_⟩
      · intro p hp; rw [walkMat_scaleRep, walkMat_scaleRep, (hpremW p hp).symm]
      · intro cp hcp
        rw [walkMat_scaleRep, walkMat_scaleRep, Matrix.trace_smul, Matrix.trace_smul, (hpremO cp hcp).symm]
      · rw [walkMat_scaleRep, walkMat_scaleRep, Matrix.trace_smul, Matrix.trace_smul,
          smul_eq_mul, smul_eq_mul, ← mul_sub, hα_pow]
        have hneg : δ / Δ < 0 := lt_of_not_ge hsign
        have habs : |δ| / |Δ| = -(δ / Δ) := by
          rw [← abs_div, abs_of_neg hneg]
        have hsub_neg : (walkMat (unrollRep hL M₂) T hT).trace -
            (walkMat (unrollRep hL M₁) T hT).trace = -Δ := by dsimp only [Δ]; ring
        rw [hsub_neg, habs]
        field_simp [hΔ_ne]

/-- Elementary Gram-Schmidt orthogonal-complement duality over `ℝ`:
if `t ∉ Submodule.span ℝ (Set.range v)`, there exists `w` orthogonal to every `v i` with `⟨t, w⟩ ≠ 0`! -/
private lemma exists_orth_of_not_mem_span {ι : Type} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (v : Fin k → (ι → ℝ)) (t : ι → ℝ)
    (hnot : t ∉ Submodule.span ℝ (Set.range v)) :
    ∃ w : ι → ℝ, (∀ i : Fin k, ∑ j : ι, v i j * w j = 0) ∧ ∑ j : ι, t j * w j ≠ 0 := by
  have horth_span : ∀ {S : Set (ι → ℝ)} {w : ι → ℝ},
      (∀ u ∈ S, ∑ j : ι, u j * w j = 0) →
      ∀ x ∈ Submodule.span ℝ S, ∑ j : ι, x j * w j = 0 := by
    intro S w hS x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro u hu; exact hS u hu
    · simp
    · intro a b _ _ ha hb
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha, hb, add_zero]
    · intro c a _ ha
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ha, mul_zero]
  have hproj : ∀ (n : ℕ) (vs : Fin n → (ι → ℝ)) (x : ι → ℝ),
      ∃ p : ι → ℝ, p ∈ Submodule.span ℝ (Set.range vs) ∧
        ∀ i : Fin n, ∑ j : ι, vs i j * (x j - p j) = 0 := by
    intro n
    induction n with
    | zero =>
      intro vs x
      refine ⟨0, Submodule.zero_mem _, fun i => i.elim0⟩
    | succ n ih =>
      intro vs x
      let vs' : Fin n → (ι → ℝ) := fun i => vs i.castSucc
      let u : ι → ℝ := vs (Fin.last n)
      have hsub : Submodule.span ℝ (Set.range vs') ≤ Submodule.span ℝ (Set.range vs) :=
        Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, rfl⟩)
      obtain ⟨px, hpx_mem, hpx_orth⟩ := ih vs' x
      obtain ⟨pu, hpu_mem, hpu_orth⟩ := ih vs' u
      let e : ι → ℝ := fun j => u j - pu j
      let n2 : ℝ := ∑ j : ι, e j * e j
      have he_mem : e ∈ Submodule.span ℝ (Set.range vs) := by
        have hu_mem : u ∈ Submodule.span ℝ (Set.range vs) :=
          Submodule.subset_span ⟨Fin.last n, rfl⟩
        exact Submodule.sub_mem _ hu_mem (hsub hpu_mem)
      by_cases hn2 : n2 = 0
      · have he0 : ∀ j : ι, e j = 0 := by
          intro j
          have hsq : e j * e j = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => mul_self_nonneg (e l))).mp hn2 j (Finset.mem_univ j)
          exact mul_self_eq_zero.mp hsq
        have hu_eq : u = pu := funext (fun j => sub_eq_zero.mp (he0 j))
        refine ⟨px, hsub hpx_mem, fun i => ?_⟩
        refine Fin.lastCases ?_ ?_ i
        · rw [show vs (Fin.last n) = pu from hu_eq]
          exact horth_span (by rintro _ ⟨l, rfl⟩; exact hpx_orth l) pu hpu_mem
        · intro l; exact hpx_orth l
      · let c : ℝ := (∑ j : ι, e j * (x j - px j)) / n2
        let p : ι → ℝ := fun j => px j + c * e j
        have hp_mem : p ∈ Submodule.span ℝ (Set.range vs) :=
          Submodule.add_mem _ (hsub hpx_mem) (Submodule.smul_mem _ c he_mem)
        refine ⟨p, hp_mem, fun i => ?_⟩
        have hstep : ∀ (a : ι → ℝ),
            ∑ j : ι, a j * (x j - p j) =
            (∑ j : ι, a j * (x j - px j)) - c * (∑ j : ι, a j * e j) := by
          intro a
          have : ∀ j, a j * (x j - p j) = a j * (x j - px j) - c * (a j * e j) := fun j => by
            dsimp only [p]; ring
          simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have horth_prev : ∀ l : Fin n, ∑ j : ι, vs' l j * (x j - p j) = 0 := by
          intro l; rw [hstep, hpx_orth l, hpu_orth l]; ring
        refine Fin.lastCases ?_ ?_ i
        · have hu_split : ∀ j, vs (Fin.last n) j = pu j + e j := fun j => by dsimp only [u, e]; ring
          have hsum_u : ∑ j : ι, vs (Fin.last n) j * (x j - p j) =
              (∑ j : ι, pu j * (x j - p j)) + (∑ j : ι, e j * (x j - p j)) := by
            simp_rw [hu_split, add_mul, Finset.sum_add_distrib]
          rw [hsum_u]
          have hpu0 : ∑ j : ι, pu j * (x j - p j) = 0 :=
            horth_span (by rintro _ ⟨l, rfl⟩; exact horth_prev l) pu hpu_mem
          have he0 : ∑ j : ι, e j * (x j - p j) = 0 := by
            rw [hstep]
            change (∑ j : ι, e j * (x j - px j)) - ((∑ j : ι, e j * (x j - px j)) / n2) * n2 = 0
            rw [div_mul_cancel₀ _ hn2, sub_self]
          rw [hpu0, he0, add_zero]
        · intro l; exact horth_prev l
  obtain ⟨p, hp_mem, hp_orth⟩ := hproj k v t
  let w : ι → ℝ := fun j => t j - p j
  refine ⟨w, hp_orth, ?_⟩
  have hw_ne : w ≠ 0 := by
    intro h0
    have htp : t = p := funext (fun j => sub_eq_zero.mp (congrFun h0 j))
    exact hnot (htp ▸ hp_mem)
  have hpos : 0 < ∑ j : ι, w j * w j := by
    have hex : ∃ j₀ : ι, w j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hw_ne (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    have hlt : 0 < w j₀ * w j₀ := mul_self_pos.mpr hj₀
    have hle : w j₀ * w j₀ ≤ ∑ j : ι, w j * w j :=
      Finset.single_le_sum (f := fun j => w j * w j) (fun j _ => mul_self_nonneg (w j)) (Finset.mem_univ j₀)
    linarith
  have hp_w : ∑ j : ι, p j * w j = 0 :=
    horth_span (by rintro _ ⟨i, rfl⟩; exact hp_orth i) p hp_mem
  have htw : ∑ j : ι, t j * w j = (∑ j : ι, p j * w j) + (∑ j : ι, w j * w j) := by
    have : ∀ j, t j * w j = p j * w j + w j * w j := fun j => by dsimp only [w]; ring
    simp_rw [this, Finset.sum_add_distrib]
  rw [htw, hp_w, zero_add]
  exact ne_of_gt hpos

/-- Coordinate projection of a `TraceLinearForm Q` onto a list of pairwise non-equivalent
free cyclic-class representatives `freeReps`. -/
noncomputable def freeVec {Q : FinQuiver} (freeReps : List (ClosedWalkPrem Q))
    (f : TraceLinearForm Q) : Fin freeReps.length → ℝ :=
  fun j => (f.map (fun p => if cyclicEquiv p.2.2.1 (freeReps[j.val]).2.1 then p.1 else 0)).sum

/-- **HEADLINE THEOREM 4 — 100% Complete Linear-Algebraic + Quiver Dichotomy for
`LinearMixedQuiverTraceID` (`linearMixedQuiverTraceID_iff_span`):**
Given ANY finite quiver `Q`, ANY matrix walk-premise set `𝒲`, ANY list of linear-combination
scalar-trace premises `ℒ`, ANY linear-combination target `L_targ`, and ANY pairwise
non-cyclically-equivalent list `freeReps` of all non-`𝒲`-identifiable cyclic classes appearing in
`ℒ ∪ {L_targ}`:
```
LinearMixedQuiverTraceID Q 𝒲 ℒ L_targ
  ↔  freeVec freeReps L_targ ∈ Submodule.span ℝ (Set.range (fun i : Fin ℒ.length => freeVec freeReps ℒ[i]))
``` -/
theorem linearMixedQuiverTraceID_iff_span (Q : FinQuiver)
    (𝒲 : Finset (WalkPrem Q)) (ℒ : List (TraceLinearForm Q)) (L_targ : TraceLinearForm Q)
    (freeReps : List (ClosedWalkPrem Q))
    (hfree_pos : ∀ cp ∈ freeReps, 1 ≤ cp.2.1.length)
    (hfree_notID : ∀ cp ∈ freeReps, ¬ QuiverTraceID Q cp.1 cp.2.1 cp.2.2 𝒲)
    (hfree_pair : ∀ (i j : Fin freeReps.length), i ≠ j →
      ¬ cyclicEquiv (freeReps[i.val]).2.1 (freeReps[j.val]).2.1)
    (hfree_cover : ∀ f ∈ L_targ :: ℒ, ∀ p ∈ f,
      (p.2.2.1.length = 0 ∨ QuiverTraceID Q p.2.1 p.2.2.1 p.2.2.2 𝒲) ∨
      ∃ j : Fin freeReps.length, cyclicEquiv p.2.2.1 (freeReps[j.val]).2.1) :
    LinearMixedQuiverTraceID Q 𝒲 ℒ L_targ ↔
      freeVec freeReps L_targ ∈
        Submodule.span ℝ (Set.range (fun i : Fin ℒ.length => freeVec freeReps ℒ[i.val])) := by
  -- Fundamental expansion: for ANY `M₁, M₂` agreeing on `𝒲` and ANY `f ∈ L_targ :: ℒ`,
  -- `evalTraceForm M₁ f - evalTraceForm M₂ f = ∑ j, freeVec freeReps f j * Δ_j`!
  have heval_diff : ∀ {D : Q.V → Type} [∀ v, Fintype (D v)] [∀ v, DecidableEq (D v)] [∀ v, Nonempty (D v)]
      (M₁ M₂ : QuiverRep Q D),
      (∀ p ∈ 𝒲, walkMat M₁ p.2.2.1 p.2.2.2 = walkMat M₂ p.2.2.1 p.2.2.2) →
      ∀ f ∈ L_targ :: ℒ,
        evalTraceForm M₁ f - evalTraceForm M₂ f =
        ∑ j : Fin freeReps.length, freeVec freeReps f j *
          ((walkMat M₁ (freeReps[j.val]).2.1 (freeReps[j.val]).2.2).trace -
           (walkMat M₂ (freeReps[j.val]).2.1 (freeReps[j.val]).2.2).trace) := by
    intro D _ _ _ M₁ M₂ hpremW f hf
    let Δ : Fin freeReps.length → ℝ := fun j =>
      (walkMat M₁ (freeReps[j.val]).2.1 (freeReps[j.val]).2.2).trace -
      (walkMat M₂ (freeReps[j.val]).2.1 (freeReps[j.val]).2.2).trace
    have hcov : ∀ p ∈ f,
        (p.2.2.1.length = 0 ∨ QuiverTraceID Q p.2.1 p.2.2.1 p.2.2.2 𝒲) ∨
        ∃ j : Fin freeReps.length, cyclicEquiv p.2.2.1 (freeReps[j.val]).2.1 := hfree_cover f hf
    clear hf hfree_cover
    induction f with
    | nil => simp [evalTraceForm, freeVec]
    | cons p tl ih =>
      have htl := ih (fun q hq => hcov q (List.mem_cons_of_mem p hq))
      have hp_cov := hcov p (List.mem_cons_self ..)
      have hstep_lhs : evalTraceForm M₁ (p :: tl) - evalTraceForm M₂ (p :: tl) =
          p.1 * ((walkMat M₁ p.2.2.1 p.2.2.2).trace - (walkMat M₂ p.2.2.1 p.2.2.2).trace) +
            (evalTraceForm M₁ tl - evalTraceForm M₂ tl) := by
        simp only [evalTraceForm, List.map_cons, List.sum_cons]; ring
      have hstep_rhs : (∑ j : Fin freeReps.length, freeVec freeReps (p :: tl) j * Δ j) =
          (∑ j : Fin freeReps.length,
            (if cyclicEquiv p.2.2.1 (freeReps[j.val]).2.1 then p.1 else 0) * Δ j) +
          (∑ j : Fin freeReps.length, freeVec freeReps tl j * Δ j) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        simp only [freeVec, List.map_cons, List.sum_cons, add_mul]
      rw [hstep_lhs, hstep_rhs, htl]
      congr 1
      rcases hp_cov with (hlen0 | hid_p) | ⟨j₀, hj₀⟩
      · -- Empty walk `p.2.2.1 = []`: trace difference is 0 AND not equivalent to any `freeReps[j]`!
        have hnil : p.2.2.1 = [] := List.eq_nil_of_length_eq_zero hlen0
        have htr0 : (walkMat M₁ p.2.2.1 p.2.2.2).trace - (walkMat M₂ p.2.2.1 p.2.2.2).trace = 0 := by
          rcases p with ⟨c, u, w, hw⟩; dsimp only at hnil; subst hnil; cases hw; simp [walkMat]
        rw [htr0, mul_zero]
        symm; apply Finset.sum_eq_zero; intro j _
        have hne : ¬ cyclicEquiv p.2.2.1 (freeReps[j.val]).2.1 := by
          intro hce
          rcases hce with ⟨_, hfj⟩ | ⟨hpos, _⟩
          · have h1 := hfree_pos (freeReps[j.val]) (List.getElem_mem _)
            rw [hfj] at h1; simp at h1
          · omega
        simp [hne]
      · -- `p` is `QuiverTraceID`: trace difference is 0 AND not equivalent to any `freeReps[j]`!
        have htr0 : (walkMat M₁ p.2.2.1 p.2.2.2).trace - (walkMat M₂ p.2.2.1 p.2.2.2).trace = 0 :=
          sub_eq_zero.mpr (hid_p D M₁ M₂ hpremW)
        rw [htr0, mul_zero]
        symm; apply Finset.sum_eq_zero; intro j _
        have hne : ¬ cyclicEquiv p.2.2.1 (freeReps[j.val]).2.1 := by
          intro hce
          apply hfree_notID (freeReps[j.val]) (List.getElem_mem _)
          intro D' _ _ _ N₁ N₂ hW'
          have h1 := hid_p D' N₁ N₂ hW'
          have h2 := trace_eq_of_cyclicEquiv p.2.2.2 (freeReps[j.val]).2.2 hce N₁ N₂
          linarith
        simp [hne]
      · -- `p` is cyclically equivalent to UNIQUE `freeReps[j₀]`!
        rw [Finset.sum_eq_single j₀]
        · simp only [hj₀, ↓reduceIte]
          congr 1
          exact trace_eq_of_cyclicEquiv p.2.2.2 (freeReps[j₀.val]).2.2 hj₀ M₁ M₂
        · intro j _ hne
          have hnot : ¬ cyclicEquiv p.2.2.1 (freeReps[j.val]).2.1 := fun h =>
            hfree_pair j₀ j (Ne.symm hne) (cyclicEquiv_trans (cyclicEquiv_symm hj₀) h)
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ j₀) h
  constructor
  · -- Necessity: contrapositive via Gram-Schmidt + direct sum of isolated trace twins!
    intro hid
    by_contra hnot
    obtain ⟨w, hw_orth, hw_targ⟩ :=
      exists_orth_of_not_mem_span (fun i : Fin ℒ.length => freeVec freeReps ℒ[i.val])
        (freeVec freeReps L_targ) hnot
    have hne_free : Nonempty (Fin freeReps.length) := by
      by_contra hempty
      have h0 : ∑ j : Fin freeReps.length, freeVec freeReps L_targ j * w j = 0 := by
        apply Finset.sum_eq_zero; intro j _; exact False.elim (hempty ⟨j⟩)
      exact hw_targ h0
    -- Build an isolated twin `(D_j, M₁_j, M₂_j)` for EACH `j : Fin freeReps.length` with shift `w j`!
    have htwin : ∀ j : Fin freeReps.length,
        ∃ (D : Q.V → Type) (_ : ∀ v, Fintype (D v)) (_ : ∀ v, DecidableEq (D v)) (_ : ∀ v, Nonempty (D v))
          (M₁ M₂ : QuiverRep Q D),
          (∀ p ∈ 𝒲, walkMat M₁ p.2.2.1 p.2.2.2 = walkMat M₂ p.2.2.1 p.2.2.2) ∧
          (∀ k : Fin freeReps.length, k ≠ j →
            (walkMat M₁ (freeReps[k.val]).2.1 (freeReps[k.val]).2.2).trace =
            (walkMat M₂ (freeReps[k.val]).2.1 (freeReps[k.val]).2.2).trace) ∧
          (walkMat M₁ (freeReps[j.val]).2.1 (freeReps[j.val]).2.2).trace -
            (walkMat M₂ (freeReps[j.val]).2.1 (freeReps[j.val]).2.2).trace = w j := by
      intro j
      let 𝒪_j : List (ClosedWalkPrem Q) :=
        ((List.finRange freeReps.length).filter (fun k => decide (k ≠ j))).map (fun k => freeReps[k.val])
      have hdisj_j : ∀ cp ∈ 𝒪_j, ¬ cyclicEquiv (freeReps[j.val]).2.1 cp.2.1 := by
        intro cp hcp
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hcp
        have hkj : k ≠ j := of_decide_eq_true (List.mem_filter.mp hk).2
        exact hfree_pair j k (Ne.symm hkj)
      obtain ⟨D, hfin, hdec, hne, M₁, M₂, hW, hO, hshift⟩ :=
        exists_isolated_trace_twin Q (freeReps[j.val]).1 (freeReps[j.val]).2.1 (freeReps[j.val]).2.2
          (hfree_pos _ (List.getElem_mem _)) 𝒲 (hfree_notID _ (List.getElem_mem _)) 𝒪_j hdisj_j (w j)
      refine ⟨D, hfin, hdec, hne, M₁, M₂, hW, ?_, hshift⟩
      intro k hkj
      apply hO (freeReps[k.val])
      exact List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, decide_eq_true hkj⟩, rfl⟩
    choose Ds hfinDs hdecDs hneDs Ms₁ Ms₂ hWs hOs hShifts using htwin
    let : ∀ j v, Fintype (Ds j v) := hfinDs
    let : ∀ j v, DecidableEq (Ds j v) := hdecDs
    have hneSigma : ∀ v : Q.V, Nonempty (Σ j : Fin freeReps.length, Ds j v) := fun v =>
      let ⟨j⟩ := hne_free
      let ⟨x⟩ := hneDs j v
      ⟨⟨j, x⟩⟩
    let M₁ := directSumRep Ms₁
    let M₂ := directSumRep Ms₂
    have hW_sum : ∀ p ∈ 𝒲, walkMat M₁ p.2.2.1 p.2.2.2 = walkMat M₂ p.2.2.1 p.2.2.2 := by
      intro p hp; ext x y
      rw [walkMat_directSumRep, walkMat_directSumRep]
      split_ifs with hxy
      · rw [hWs x.1 p hp]
      · rfl
    have hΔ_sum : ∀ j : Fin freeReps.length,
        (walkMat M₁ (freeReps[j.val]).2.1 (freeReps[j.val]).2.2).trace -
        (walkMat M₂ (freeReps[j.val]).2.1 (freeReps[j.val]).2.2).trace = w j := by
      intro j
      rw [trace_directSumRep, trace_directSumRep, ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
      · exact hShifts j
      · intro k _ hkj; exact sub_eq_zero.mpr (hOs k j (Ne.symm hkj))
      · intro h; exact absurd (Finset.mem_univ j) h
    have hL_sum : ∀ f ∈ ℒ, evalTraceForm M₁ f = evalTraceForm M₂ f := by
      intro f hf
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
      apply sub_eq_zero.mp
      rw [@heval_diff (fun v => Σ j : Fin freeReps.length, Ds j v) inferInstance inferInstance
        hneSigma M₁ M₂ hW_sum ℒ[i] (List.mem_cons_of_mem _ (List.getElem_mem _))]
      simp_rw [hΔ_sum]
      exact hw_orth ⟨i, hi⟩
    have hT_eq := @hid (fun v => Σ j : Fin freeReps.length, Ds j v) inferInstance inferInstance
      hneSigma M₁ M₂ hW_sum hL_sum
    have hT_diff := @heval_diff (fun v => Σ j : Fin freeReps.length, Ds j v) inferInstance
      inferInstance hneSigma M₁ M₂ hW_sum L_targ (List.mem_cons_self ..)
    simp_rw [hΔ_sum] at hT_diff
    rw [sub_eq_zero.mpr hT_eq] at hT_diff
    exact hw_targ hT_diff.symm
  · -- Sufficiency: linear combination in `Submodule.span ℝ`!
    intro hmem D _ _ _ M₁ M₂ hpremW hpremL
    have hlin : ∀ (v : Fin freeReps.length → ℝ),
        v ∈ Submodule.span ℝ (Set.range (fun i : Fin ℒ.length => freeVec freeReps ℒ[i.val])) →
        ∑ j : Fin freeReps.length, v j *
          ((walkMat M₁ (freeReps[j.val]).2.1 (freeReps[j.val]).2.2).trace -
           (walkMat M₂ (freeReps[j.val]).2.1 (freeReps[j.val]).2.2).trace) = 0 := by
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨i, rfl⟩
        rw [← heval_diff M₁ M₂ hpremW ℒ[i.val] (List.mem_cons_of_mem _ (List.getElem_mem _)),
          hpremL ℒ[i.val] (List.getElem_mem _), sub_self]
      · simp
      · intro a b _ _ ha hb
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha, hb, add_zero]
      · intro c a _ ha
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ha, mul_zero]
    apply sub_eq_zero.mp
    rw [heval_diff M₁ M₂ hpremW L_targ (List.mem_cons_self ..)]
    exact hlin _ hmem

/-- **COROLLARY — Theta / Sum-of-Traces Exact Decomposition (`sumOfTraces_identifiable_iff_each`):**
For ANY finite quiver `Q`, ANY matrix walk premises `𝒲`, ANY monomial trace premises `𝒞`, and ANY
linear combination `L_targ = [(c₁, T₁), ..., (cᵣ, Tᵣ)]` of pairwise non-cyclically-equivalent
nonempty closed walks with nonzero coefficients (`∀ p ∈ L_targ, p.1 ≠ 0`):
`L_targ` is identifiable from `(𝒲, 𝒞)` **IF AND ONLY IF** EVERY `T_j` is individually identifiable
from `(𝒲, 𝒞)`! (Zero hidden syzygy / Level-8 multi-walk rule exists!) -/
theorem sumOfTraces_identifiable_iff_each (Q : FinQuiver)
    (𝒲 : Finset (WalkPrem Q)) (𝒞 : Finset (ClosedWalkPrem Q))
    (L_targ : TraceLinearForm Q)
    (hcoeff : ∀ p ∈ L_targ, p.1 ≠ 0)
    (hlen : ∀ p ∈ L_targ, 1 ≤ p.2.2.1.length)
    (hpair : ∀ (i j : Fin L_targ.length), i ≠ j →
      ¬ cyclicEquiv (L_targ[i.val]).2.2.1 (L_targ[j.val]).2.2.1) :
    (∀ (D : Q.V → Type) [∀ v, Fintype (D v)] [∀ v, DecidableEq (D v)] [∀ v, Nonempty (D v)]
      (M₁ M₂ : QuiverRep Q D),
      (∀ p ∈ 𝒲, walkMat M₁ p.2.2.1 p.2.2.2 = walkMat M₂ p.2.2.1 p.2.2.2) →
      (∀ cp ∈ 𝒞, (walkMat M₁ cp.2.1 cp.2.2).trace = (walkMat M₂ cp.2.1 cp.2.2).trace) →
      evalTraceForm M₁ L_targ = evalTraceForm M₂ L_targ) ↔
    (∀ p ∈ L_targ, MixedQuiverTraceID Q p.2.1 p.2.2.1 p.2.2.2 𝒲 𝒞) := by
  constructor
  · intro hsum p hp
    by_contra hnot
    obtain ⟨idx, hidx_lt, hidx⟩ := List.mem_iff_getElem.mp hp
    have hL : 1 ≤ p.2.2.1.length := hlen p hp
    have hnot_shift : ¬ ∃ cp ∈ 𝒞, IsCyclicShiftOf hL cp.2.1 := fun hs =>
      hnot ((mixedQuiverTraceID_iff Q p.2.1 p.2.2.1 p.2.2.2 hL 𝒲 𝒞).mpr (Or.inl hs))
    have hnotW : ¬ QuiverTraceID Q p.2.1 p.2.2.1 p.2.2.2 𝒲 := fun hW =>
      hnot ((mixedQuiverTraceID_iff Q p.2.1 p.2.2.1 p.2.2.2 hL 𝒲 𝒞).mpr
        (Or.inr ((quiverTraceID_iff_hasUnitWindingCycle Q p.2.1 p.2.2.1 p.2.2.2 hL 𝒲).mp hW)))
    let otherT : List (ClosedWalkPrem Q) :=
      ((List.finRange L_targ.length).filter (fun k => decide (k.val ≠ idx))).map (fun k => (L_targ[k.val]).2)
    let 𝒪 : List (ClosedWalkPrem Q) := 𝒞.toList ++ otherT
    have hdisj : ∀ cp ∈ 𝒪, ¬ cyclicEquiv p.2.2.1 cp.2.1 := by
      intro cp hcp hce
      rcases List.mem_append.mp hcp with hC | hO
      · rcases hce with ⟨hnil, _⟩ | ⟨_, hs⟩
        · rw [hnil] at hL; simp at hL
        · exact hnot_shift ⟨cp, Finset.mem_toList.mp hC, hs⟩
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hO
        have hkne : k.val ≠ idx := of_decide_eq_true (List.mem_filter.mp hk).2
        have hki : (⟨idx, hidx_lt⟩ : Fin L_targ.length) ≠ k := fun h => hkne (congrArg Fin.val h).symm
        rw [← hidx] at hce
        exact hpair ⟨idx, hidx_lt⟩ k hki hce
    obtain ⟨D, hfin, hdec, hne, M₁, M₂, hW, hO, hshift1⟩ :=
      exists_isolated_trace_twin Q p.2.1 p.2.2.1 p.2.2.2 hL 𝒲 hnotW 𝒪 hdisj 1
    have hC : ∀ cp ∈ 𝒞, (walkMat M₁ cp.2.1 cp.2.2).trace = (walkMat M₂ cp.2.1 cp.2.2).trace :=
      fun cp hcp => hO cp (List.mem_append_left _ (Finset.mem_toList.mpr hcp))
    have hEq := hsum D M₁ M₂ hW hC
    -- Compute `evalTraceForm M₁ L_targ - evalTraceForm M₂ L_targ = p.1 * 1 ≠ 0`!
    have hdiff : evalTraceForm M₁ L_targ - evalTraceForm M₂ L_targ = p.1 := by
      have hlist_sum : ∀ (M : QuiverRep Q D),
          evalTraceForm M L_targ =
          ∑ k : Fin L_targ.length, (L_targ[k.val]).1 *
            (walkMat M (L_targ[k.val]).2.2.1 (L_targ[k.val]).2.2.2).trace := by
        intro M
        dsimp only [evalTraceForm]
        have hfin : L_targ = (List.finRange L_targ.length).map (fun k : Fin L_targ.length => L_targ[k.val]) := by
          apply List.ext_getElem <;> simp
        conv_lhs => rw [hfin, List.map_map]
        rw [Fin.sum_univ_def]; rfl
      rw [hlist_sum M₁, hlist_sum M₂, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single (⟨idx, hidx_lt⟩ : Fin L_targ.length)]
      · rw [← mul_sub, hidx, hshift1, mul_one]
      · intro k _ hne_k
        have hkne : k.val ≠ idx := fun h => hne_k (Fin.ext h)
        have hmemO : (L_targ[k.val]).2 ∈ 𝒪 := List.mem_append_right _
          (List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, decide_eq_true hkne⟩, rfl⟩)
        rw [hO _ hmemO, sub_self]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [sub_eq_zero.mpr hEq] at hdiff
    exact hcoeff p hp hdiff.symm
  · intro hall D _ _ _ M₁ M₂ hW hC
    dsimp only [evalTraceForm]
    congr 1
    apply List.map_congr_left
    intro p hp
    rw [hall p hp D M₁ M₂ hW hC]

end LinearMixedQuiverTraceID

/-! ### Part 4: 100% Complete, Poly-Time Decidable Dichotomy on Confounded `cycleDAG_conf L` (`0 ↔ L`) + Cross-Block Bow Obstruction -/

section ConfoundedCycleDAGComplete

/-- Confounded `(L + 1)`-node cycle ADMG `cycleDAG_conf L`: identical directed edges to `cycleDAG L`
(`0 → 1 → ⋯ → L` and `0 → L`), PLUS the bidirected confounder `0 ↔ L`!
Generalizes `G6_Cycle5_conf` (`L = 5`) and `G7_Cycle6_conf` (`L = 6`) to ALL `L ≥ 2`. -/
def cycleDAG_conf (L : ℕ) (hL : 1 ≤ L) : SemiMarkovianGraph (Fin (L + 1)) Unit where
  dir := (cycleDAG L hL).dir
  decDir := (cycleDAG L hL).decDir
  acyclic := (cycleDAG L hL).acyclic
  uChild₁ _ := ⟨0, by omega⟩
  uChild₂ _ := cycleSink L
  uChild_ne _ := by
    intro h; have := congrArg Fin.val h; dsimp only [cycleSink] at this; omega

/-- Trivial embedding of any Markovian `CausalModel (cycleDAG L) D` into `CausalModel (cycleDAG_conf L) D`
(with dummy confounder domain `Unit`, preserving positivity and ALL `Q` and `QXY`!). -/
abbrev markovToConf {L : ℕ} {hL : 1 ≤ L} {D : ObsDomain (Fin (L + 1))}
    (M : CausalModel (cycleDAG L hL) D) : CausalModel (cycleDAG_conf L hL) D where
  DomU _ := Unit
  finU _ := inferInstance
  decU _ := inferInstance
  nonemptyU _ := inferInstance
  pU _ _ := 1
  pU_nonneg _ _ := zero_le_one
  pU_sum_one _ := by simp
  pV v obs _ := M.pV v obs (fun u => u.elim)
  pV_nonneg v obs _ := M.pV_nonneg v obs (fun u => u.elim)
  pV_local v obs₁ obs₂ _ _ hv hpa _ :=
    M.pV_local v obs₁ obs₂ (fun u => u.elim) (fun u => u.elim) hv hpa (fun u => u.elim)
  pV_sum_one v obs _ := M.pV_sum_one v obs (fun u => u.elim)

private lemma markovToConf_Q {L : ℕ} {hL : 1 ≤ L} {D : ObsDomain (Fin (L + 1))}
    (M : CausalModel (cycleDAG L hL) D) (S : Finset (Fin (L + 1))) (obs : ObsAssign D) :
    (markovToConf M).Q S obs = M.Q S obs := by
  unfold CausalModel.Q
  dsimp only [markovToConf]
  rw [Fintype.sum_unique, Fintype.sum_unique]
  simp only [Finset.prod_const_one, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  apply Finset.prod_congr rfl; intro v _
  exact M.pV_local v obs obs (fun u => u.elim) _ rfl (fun _ _ => rfl) (fun u => u.elim)

private lemma markovToConf_QXY {L : ℕ} {hL : 1 ≤ L} {D : ObsDomain (Fin (L + 1))}
    (M : CausalModel (cycleDAG L hL) D) (X Y : Finset (Fin (L + 1))) (obs : ObsAssign D) :
    (markovToConf M).QXY X Y obs = M.QXY X Y obs := by
  unfold CausalModel.QXY
  apply Finset.sum_congr rfl; intro o' _
  exact markovToConf_Q M _ o'

private lemma markovToConf_isPositive {L : ℕ} {hL : 1 ≤ L} {D : ObsDomain (Fin (L + 1))}
    {M : CausalModel (cycleDAG L hL) D} (hpos : M.IsPositive) :
    (markovToConf M).IsPositive := by
  intro obs; unfold CausalModel.Pobs; rw [markovToConf_Q]; exact hpos obs

/-- Collapse ANY confounded `CausalModel (cycleDAG_conf L) D` to a Markovian
`SignedDAGModel (cycleDAG L) D` with `f 0 = 1`, `f r = M.Q {r}` (`1 ≤ r < L`), and
`f L = M.Q {0, L}` — preserving EVERY c-component-closed query (all `cycleBlockArcQuery L i j`
and the target `{cycleSink L}, ∅`)! -/
noncomputable def confToSignedDAG {L : ℕ} (hL : 2 ≤ L) {D : ObsDomain (Fin (L + 1))}
    (M : CausalModel (cycleDAG_conf L (by omega)) D) :
    SignedDAGModel (cycleDAG L (by omega)) D where
  f v o :=
    if v.val = 0 then 1
    else if v.val < L then M.Q {v} o
    else M.Q {⟨0, Nat.zero_lt_succ L⟩, cycleSink L} o
  f_local v o₁ o₂ hv hpa := by
    by_cases hv0 : v.val = 0
    · simp only [hv0, ↓reduceIte]
    · by_cases hvL : v.val < L
      · simp only [hv0, hvL, ↓reduceIte]
        apply M.Q_depends_on_set_and_pa
        · intro w hw; rw [Finset.mem_singleton.mp hw]; exact hv
        · intro w hw p hp; rw [Finset.mem_singleton.mp hw] at hp; exact hpa p hp
      · simp only [hv0, hvL, ↓reduceIte]
        have hv_val : v.val = L := by have := v.2; omega
        have hv_eq : v = cycleSink L := Fin.ext hv_val
        apply M.Q_depends_on_set_and_pa
        · intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hL'
          · exact hpa ⟨0, Nat.zero_lt_succ L⟩ (Or.inr ⟨rfl, hv_val⟩)
          · rw [Finset.mem_singleton.mp hL', ← hv_eq]; exact hv
        · intro w hw p hp
          rcases Finset.mem_insert.mp hw with rfl | hL'
          · dsimp only [cycleDAG_conf, cycleDAG] at hp
            rcases hp with h1 | ⟨_, h2⟩
            · dsimp only at h1; omega
            · dsimp only at h2; omega
          · rw [Finset.mem_singleton.mp hL', ← hv_eq] at hp; exact hpa p hp

private lemma confToSignedDAG_prod_eq_Q {L : ℕ} (hL : 2 ≤ L) {D : ObsDomain (Fin (L + 1))}
    (M : CausalModel (cycleDAG_conf L (by omega)) D)
    (P : Finset (Fin (L + 1)))
    (hclosed : (⟨0, by omega⟩ : Fin (L + 1)) ∈ P ↔ cycleSink L ∈ P)
    (o : ObsAssign D) :
    (∏ v ∈ P, (confToSignedDAG hL M).f v o) = M.Q P o := by
  have hmid_noLat : ∀ (S : Finset (Fin (L + 1))) (r : Fin (L + 1)),
      r.val ≠ 0 → r.val < L →
      ∀ u : Unit, ¬ ((∃ a ∈ ({r} : Finset (Fin (L + 1))), (cycleDAG_conf L (by omega)).uHasChild u a) ∧
        (∃ b ∈ S, (cycleDAG_conf L (by omega)).uHasChild u b)) := by
    intro S r hr0 hrL u ⟨⟨v, hv, hch⟩, _⟩
    rw [Finset.mem_singleton.mp hv] at hch
    rcases hch with h0 | hL'
    · have := congrArg Fin.val h0; dsimp [cycleDAG_conf] at this; exact hr0 this.symm
    · have := congrArg Fin.val hL'; dsimp [cycleDAG_conf, cycleSink] at this; omega
  have hmid_prod : ∀ (S : Finset (Fin (L + 1))),
      (∀ v ∈ S, v.val ≠ 0 ∧ v.val < L) →
      (∏ v ∈ S, (confToSignedDAG hL M).f v o) = M.Q S o := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp [M.Q_empty]
    | @insert a s ha ih =>
      intro hS
      have ha_prop := hS a (Finset.mem_insert_self a s)
      have hs_prop : ∀ v ∈ s, v.val ≠ 0 ∧ v.val < L := fun v hv => hS v (Finset.mem_insert_of_mem hv)
      rw [Finset.prod_insert ha, ih hs_prop]
      have hf_a : (confToSignedDAG hL M).f a o = M.Q {a} o := by
        dsimp only [confToSignedDAG]
        rw [ite_eq_right (fun h => absurd h ha_prop.1)]
        simp only [ha_prop.2, ↓reduceIte]
      rw [hf_a, ← Finset.singleton_union,
        M.Q_union_of_no_cross_confounder (Finset.disjoint_singleton_left.mpr ha)
          (hmid_noLat s a ha_prop.1 ha_prop.2)]
  by_cases hLP : cycleSink L ∈ P
  · have h0P : (⟨0, by omega⟩ : Fin (L + 1)) ∈ P := hclosed.mpr hLP
    have h0neL : (⟨0, by omega⟩ : Fin (L + 1)) ≠ cycleSink L := by
      intro h; have := congrArg Fin.val h; dsimp [cycleSink] at this; omega
    let R : Finset (Fin (L + 1)) := P \ {⟨0, by omega⟩, cycleSink L}
    have hP_split : P = ({⟨0, by omega⟩, cycleSink L} : Finset (Fin (L + 1))) ∪ R := by
      ext v; simp only [R, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hv; by_cases h : v = ⟨0, by omega⟩ ∨ v = cycleSink L <;> tauto
      · rintro ((rfl | rfl) | ⟨hv, _⟩)
        · exact h0P
        · exact hLP
        · exact hv
    have hdisj : Disjoint ({⟨0, by omega⟩, cycleSink L} : Finset (Fin (L + 1))) R :=
      Finset.disjoint_sdiff
    have hR_mid : ∀ v ∈ R, v.val ≠ 0 ∧ v.val < L := by
      intro v hv
      have hnot := (Finset.mem_sdiff.mp hv).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hv0 : v.val ≠ 0 := fun h => hnot.1 (Fin.ext h)
      have hvL : v.val ≠ L := fun h => hnot.2 (Fin.ext (by dsimp [cycleSink]; exact h))
      have hvle : v.val ≤ L := Nat.lt_succ_iff.mp v.2
      exact ⟨hv0, by omega⟩
    have hnoLat : ∀ u : Unit,
        ¬ ((∃ a ∈ ({⟨0, by omega⟩, cycleSink L} : Finset (Fin (L + 1))), (cycleDAG_conf L (by omega)).uHasChild u a) ∧
           (∃ b ∈ R, (cycleDAG_conf L (by omega)).uHasChild u b)) := by
      intro u ⟨_, ⟨v, hv, hch⟩⟩
      have hvm := hR_mid v hv
      rcases hch with h0 | hL'
      · have := congrArg Fin.val h0; dsimp [cycleDAG_conf] at this; exact hvm.1 this.symm
      · have := congrArg Fin.val hL'; dsimp [cycleDAG_conf, cycleSink] at this; omega
    rw [hP_split, Finset.prod_union hdisj, M.Q_union_of_no_cross_confounder hdisj hnoLat,
      hmid_prod R hR_mid, Finset.prod_pair h0neL]
    have hf0 : (confToSignedDAG hL M).f ⟨0, by omega⟩ o = 1 := by simp [confToSignedDAG]
    have hfL : (confToSignedDAG hL M).f (cycleSink L) o = M.Q {⟨0, by omega⟩, cycleSink L} o := by
      have h1 : (cycleSink L).val ≠ 0 := by dsimp [cycleSink]; omega
      have h2 : ¬ ((cycleSink L).val < L) := by dsimp [cycleSink]; omega
      dsimp only [confToSignedDAG]
      rw [ite_eq_right (fun h => absurd h h1), ite_eq_right (fun h => absurd h h2)]
    rw [hf0, hfL, one_mul]
  · have h0P : (⟨0, by omega⟩ : Fin (L + 1)) ∉ P := fun h => hLP (hclosed.mp h)
    refine hmid_prod P (fun v hv => ?_)
    have hv0 : v.val ≠ 0 := fun h => h0P (Fin.ext (show v.val = (⟨0, by omega⟩ : Fin (L + 1)).val from h) ▸ hv)
    have hvL : v.val ≠ L := fun h => hLP (Fin.ext (show v.val = (cycleSink L).val from h) ▸ hv)
    have hvle : v.val ≤ L := Nat.lt_succ_iff.mp v.2
    exact ⟨hv0, by omega⟩

private lemma confToSignedDAG_QXY_eq {L : ℕ} (hL : 2 ≤ L) {D : ObsDomain (Fin (L + 1))}
    (M : CausalModel (cycleDAG_conf L (by omega)) D)
    (X Y : Finset (Fin (L + 1)))
    (hclosed : (⟨0, by omega⟩ : Fin (L + 1)) ∈ Finset.univ \ Y ↔ cycleSink L ∈ Finset.univ \ Y)
    (o : ObsAssign D) :
    (confToSignedDAG hL M).QXY X Y o = M.QXY X Y o := by
  unfold SignedDAGModel.QXY CausalModel.QXY
  apply Finset.sum_congr rfl; intro o' _
  exact confToSignedDAG_prod_eq_Q hL M (Finset.univ \ Y) hclosed o'

/-- **HEADLINE THEOREM 5 — 100% Complete Causal Dichotomy on Confounded `cycleDAG_conf L` (`0 ↔ L`)
for ALL `L ≥ 2` (`cycleDAG_conf_PGIdentifiable_iff_hasUnitWindingCycle`):** -/
theorem cycleDAG_conf_PGIdentifiable_iff_hasUnitWindingCycle
    (L : ℕ) (hL : 2 ≤ L)
    (𝒜 : Finset (Fin L × Fin L)) (h𝒜 : ∀ p ∈ 𝒜, p.1 ≠ p.2) :
    PGIdentifiable (cycleDAG_conf L (by omega))
      (𝒜.image (fun p => cycleBlockArcQuery L p.1 p.2)) {cycleSink L} ∅ ↔
    HasUnitWindingCycle L (by omega : 1 ≤ L) (arcPairsToArcs L 𝒜) := by
  rw [← cycleDAG_PGIdentifiable_iff_hasUnitWindingCycle L hL 𝒜 h𝒜]
  constructor
  · -- Confounded ID ⇒ Markovian ID (via `markovToConf`)!
    intro hid D M₁ M₂ hpos₁ hpos₂ hPrem obs
    rw [← markovToConf_QXY M₁, ← markovToConf_QXY M₂]
    exact hid D (markovToConf M₁) (markovToConf M₂)
      (markovToConf_isPositive hpos₁) (markovToConf_isPositive hpos₂)
      (fun q hq o => by rw [markovToConf_QXY, markovToConf_QXY]; exact hPrem q hq o) obs
  · -- Markovian ID ⇒ Confounded ID (via `confToSignedDAG` + `signed_dag_twin_to_positive_general`)!
    intro hid
    have hclosed_arc : ∀ (i j : Fin L),
        (⟨0, by omega⟩ : Fin (L + 1)) ∈ Finset.univ \ (cycleBlockArcQuery L i j).2 ↔
        cycleSink L ∈ Finset.univ \ (cycleBlockArcQuery L i j).2 := by
      intro i j
      have hPP : Finset.univ \ (cycleBlockArcQuery L i j).2 = cycleBlockArcP L i j := by
        ext v; simp [cycleBlockArcQuery]
      rw [hPP]
      by_cases hlt : i.val < j.val
      · simp only [cycleBlockArcP, hlt, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, cycleSink]
        have := j.2; omega
      · simp only [cycleBlockArcP, hlt, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, cycleSink]
        have := i.2; omega
    have hclosed_targ : (⟨0, by omega⟩ : Fin (L + 1)) ∈ Finset.univ \ (∅ : Finset (Fin (L + 1))) ↔
        cycleSink L ∈ Finset.univ \ (∅ : Finset (Fin (L + 1))) := by simp
    intro D M₁ M₂ _ _ hPrem obs
    by_contra hne
    let T₁ := confToSignedDAG hL M₁
    let T₂ := confToSignedDAG hL M₂
    have hT_full : ∀ p ∈ 𝒜, ∀ o : ObsAssign D,
        T₁.QXY (cycleBlockArcQuery L p.1 p.2).1 (cycleBlockArcQuery L p.1 p.2).2 o =
        T₂.QXY (cycleBlockArcQuery L p.1 p.2).1 (cycleBlockArcQuery L p.1 p.2).2 o := by
      intro p hp o
      rw [confToSignedDAG_QXY_eq hL M₁ _ _ (hclosed_arc p.1 p.2),
          confToSignedDAG_QXY_eq hL M₂ _ _ (hclosed_arc p.1 p.2)]
      exact hPrem (cycleBlockArcQuery L p.1 p.2) (Finset.mem_image.mpr ⟨p, hp, rfl⟩) o
    have hT_valid : ∀ q ∈ 𝒜.image (fun p => cycleBlockArcQuery L p.1 p.2), ∀ A, A.Nonempty →
        CarrierValid (cycleDAG L (by omega)) q.1 (Finset.univ \ q.2) A →
        ∀ o : ObsAssign D, T₁.QXY (q.1 ∩ A) (Finset.univ \ A) o = T₂.QXY (q.1 ∩ A) (Finset.univ \ A) o := by
      intro q hq A hAne hvalA o
      rcases Finset.mem_image.mp hq with ⟨⟨i, j⟩, hij_mem, rfl⟩
      have hij : i ≠ j := h𝒜 (i, j) hij_mem
      have hPP : Finset.univ \ (cycleBlockArcQuery L i j).2 = cycleBlockArcP L i j := by
        ext v; simp [cycleBlockArcQuery]
      by_cases hj0 : ¬ (i.val < j.val) ∧ j.val = 0
      · have hnot0 : ¬ (i.val < 0) := Nat.not_lt_zero i.val
        have hP_mem : ∀ v : Fin (L + 1), v ∈ cycleBlockArcP L i j ↔ i.val < v.val ∨ v.val = 0 := by
          intro v
          simp only [cycleBlockArcP, hj0.2, hnot0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
            true_and, Nat.le_zero]
        have hX_mem : ∀ v : Fin (L + 1), v ∈ cycleBlockArcX L i j ↔ v.val = 0 ∨ v.val = L := by
          intro v
          simp only [cycleBlockArcX, hj0.2, hnot0, ↓reduceIte, Finset.mem_insert,
            Finset.mem_singleton, cycleSink, Fin.ext_iff]
        rw [hPP] at hvalA
        rcases hvalA with ⟨hAP, _, hedge⟩
        have hchain : ∀ (a b : ℕ) (hb : b ≤ L) (hab : a ≤ b),
            (∀ (k : ℕ) (_ : a ≤ k) (_ : k < b),
              (⟨k, by omega⟩ : Fin (L + 1)) ∈ cycleBlockArcP L i j \ cycleBlockArcX L i j) →
            ((⟨a, by omega⟩ : Fin (L + 1)) ∈ A ↔ (⟨b, by omega⟩ : Fin (L + 1)) ∈ A) := by
          intro a b hb hab hmem
          induction b with
          | zero =>
            have ha0 : a = 0 := by omega
            subst ha0; exact Iff.rfl
          | succ b ihb =>
            by_cases heq : a = b + 1
            · rcases heq with rfl; exact Iff.rfl
            · have h1 := ihb (by omega) (by omega) (fun k hk1 hk2 => hmem k hk1 (by omega))
              have h2 := hedge ⟨b, by omega⟩ (hmem b (by omega) (by omega)) ⟨b + 1, by omega⟩ (Or.inl rfl)
              exact h1.trans h2
        have hall_hi : ∀ v : Fin (L + 1), i.val < v.val → (v ∈ A ↔ cycleSink L ∈ A) := by
          intro v hv
          exact hchain v.val L le_rfl (Nat.lt_succ_iff.mp v.2) (fun k hk1 hk2 => by
            rw [Finset.mem_sdiff, hP_mem, hX_mem]; dsimp only
            exact ⟨Or.inl (by omega), by rintro (h1 | h2) <;> omega⟩)
        have hT1_f0 : ∀ o' : ObsAssign D, T₁.f ⟨0, by omega⟩ o' = 1 := fun _ => by simp [T₁, confToSignedDAG]
        have hT2_f0 : ∀ o' : ObsAssign D, T₂.f ⟨0, by omega⟩ o' = 1 := fun _ => by simp [T₂, confToSignedDAG]
        by_cases hLA : cycleSink L ∈ A
        · have hT_eq_full : ∀ T : SignedDAGModel (cycleDAG L (by omega)) D,
              (∀ o', T.f ⟨0, by omega⟩ o' = 1) →
              T.QXY (cycleBlockArcX L i j ∩ A) (Finset.univ \ A) o =
              T.QXY (cycleBlockArcQuery L i j).1 (cycleBlockArcQuery L i j).2 o := by
            intro T hf0
            unfold SignedDAGModel.QXY
            have hXY_eq : (cycleBlockArcX L i j ∩ A) ∪ (Finset.univ \ A) =
                (cycleBlockArcQuery L i j).1 ∪ (cycleBlockArcQuery L i j).2 := by
              ext v
              simp only [cycleBlockArcQuery, Finset.mem_union, Finset.mem_inter,
                Finset.mem_sdiff, Finset.mem_univ, true_and, hX_mem, hP_mem]
              by_cases hvi : i.val < v.val
              · have hvA : v ∈ A := (hall_hi v hvi).mpr hLA
                by_cases hvL' : v.val = L
                · simp [hvA, hvL']
                · simp [hvA, hvi, hvL']
              · by_cases hv0 : v.val = 0
                · by_cases hvA : v ∈ A <;> simp [hvA, hv0]
                · have hvnotP : v ∉ cycleBlockArcP L i j := by rw [hP_mem]; tauto
                  have hvnotA : v ∉ A := fun h => hvnotP (hAP h)
                  simp [hvnotA, hvi, hv0]
            rw [hXY_eq]
            apply Finset.sum_congr rfl; intro o' _
            have hAA : Finset.univ \ (Finset.univ \ A) = A := by ext v; simp
            rw [hAA, hPP]
            by_cases h0A : (⟨0, by omega⟩ : Fin (L + 1)) ∈ A
            · have hA_eq : A = cycleBlockArcP L i j := by
                apply Finset.Subset.antisymm hAP
                intro v hv
                rcases (hP_mem v).mp hv with hvi | hv0
                · exact (hall_hi v hvi).mpr hLA
                · have hv_eq : v = ⟨0, by omega⟩ := Fin.ext hv0; rwa [hv_eq]
              rw [hA_eq]
            · have hP_ins : cycleBlockArcP L i j = insert ⟨0, by omega⟩ A := by
                ext v; rw [hP_mem, Finset.mem_insert, Fin.ext_iff]
                constructor
                · rintro (hvi | hv0)
                  · exact Or.inr ((hall_hi v hvi).mpr hLA)
                  · exact Or.inl hv0
                · rintro (hv0 | hvA)
                  · exact Or.inr hv0
                  · exact (hP_mem v).mp (hAP hvA)
              rw [hP_ins, Finset.prod_insert h0A, hf0 o', one_mul]
          dsimp only [cycleBlockArcQuery]
          rw [hT_eq_full T₁ hT1_f0, hT_eq_full T₂ hT2_f0]
          exact hT_full (i, j) hij_mem o
        · have hA_sing : A = {⟨0, by omega⟩} := by
            obtain ⟨a₀, ha₀⟩ := hAne
            have hsub : A ⊆ {⟨0, by omega⟩} := by
              intro v hv
              rcases (hP_mem v).mp (hAP hv) with hvi | hv0
              · exact absurd ((hall_hi v hvi).mp hv) hLA
              · exact Finset.mem_singleton.mpr (Fin.ext hv0)
            have ha0_eq : a₀ = ⟨0, by omega⟩ := Finset.mem_singleton.mp (hsub ha₀)
            exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr (ha0_eq ▸ ha₀))
          rw [hA_sing]
          have h0_eval : ∀ T : SignedDAGModel (cycleDAG L (by omega)) D,
              (∀ o', T.f ⟨0, by omega⟩ o' = 1) →
              T.QXY (cycleBlockArcX L i j ∩ {⟨0, by omega⟩})
                (Finset.univ \ {⟨0, by omega⟩}) o = 1 := by
            intro T hf0
            have h0X : (⟨0, by omega⟩ : Fin (L + 1)) ∈ cycleBlockArcX L i j := (hX_mem _).mpr (Or.inl rfl)
            have hXY_u : (cycleBlockArcX L i j ∩ {⟨0, by omega⟩}) ∪ (Finset.univ \ {⟨0, by omega⟩}) = Finset.univ := by
              ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton,
                Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
              by_cases hv : v = ⟨0, by omega⟩
              · left; exact ⟨hv ▸ h0X, hv⟩
              · right; exact hv
            unfold SignedDAGModel.QXY
            rw [Finset.sum_eq_single o]
            · have hs : Finset.univ \ (Finset.univ \ ({⟨0, by omega⟩} : Finset (Fin (L + 1)))) = {⟨0, by omega⟩} := by
                ext v; simp
              rw [hs, Finset.prod_singleton, hf0 o]
            · intro o' ho' hne; exfalso; apply hne; funext v
              exact (Finset.mem_filter.mp ho').2 v (by rw [hXY_u]; exact Finset.mem_univ v)
            · intro h; exfalso; exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ o, fun _ _ => rfl⟩)
          dsimp only [cycleBlockArcQuery]
          rw [h0_eval T₁ hT1_f0, h0_eval T₂ hT2_f0]
      · have hq_eq : cycleBlockArcQuery L i j = cycleArcQuery L i j := by
          unfold cycleBlockArcQuery cycleArcQuery cycleBlockArcX cycleArcX cycleBlockArcP cycleArcP
          by_cases hlt : i.val < j.val
          · simp [hlt]
          · have hjne : j.val ≠ 0 := fun h => hj0 ⟨hlt, h⟩
            simp [hlt, hjne]
        rw [hq_eq] at hvalA ⊢
        rcases cycleDAG_arc_carrierClean L hL i j hij A hvalA with rfl | rfl
        · exact absurd hAne (by simp)
        · have hP_arc : Finset.univ \ (Finset.univ \ cycleArcP L i j) =
              Finset.univ \ (cycleArcQuery L i j).2 := rfl
          rw [hP_arc, T₁.QXY_inter_sdiff, T₂.QXY_inter_sdiff, ← hq_eq]
          exact hT_full (i, j) hij_mem o
    have htarg_ne : ∃ o₀ : ObsAssign D, T₁.QXY {cycleSink L} ∅ o₀ ≠ T₂.QXY {cycleSink L} ∅ o₀ := by
      refine ⟨obs, ?_⟩
      rw [confToSignedDAG_QXY_eq hL M₁ _ _ hclosed_targ,
          confToSignedDAG_QXY_eq hL M₂ _ _ hclosed_targ]
      exact hne
    exact signed_dag_twin_to_positive_general (cycleDAG_target_carrierValid L (by omega))
      T₁ T₂ hT_valid htarg_ne hid

/-- **HEADLINE THEOREM 6 — Computable Poly-Time Decider for Causal `PGIdentifiable` on Confounded
`cycleDAG_conf L` (`0 ↔ L`) for ALL `L ≥ 2` (`cycleDAG_conf_PGIdentifiable_iff_bool`):** -/
theorem cycleDAG_conf_PGIdentifiable_iff_bool
    (L : ℕ) (hL : 2 ≤ L)
    (𝒜 : Finset (Fin L × Fin L)) (h𝒜 : ∀ p ∈ 𝒜, p.1 ≠ p.2)
    (arcs : List (Fin L × ℕ)) (harcs : ∀ a, a ∈ arcs ↔ a ∈ arcPairsToArcs L 𝒜) :
    PGIdentifiable (cycleDAG_conf L (by omega))
      (𝒜.image (fun p => cycleBlockArcQuery L p.1 p.2)) {cycleSink L} ∅ ↔
    hasUnitWindingBool (by omega : 1 ≤ L) arcs = true := by
  rw [cycleDAG_conf_PGIdentifiable_iff_hasUnitWindingCycle L hL 𝒜 h𝒜,
      ← cycleDAG_PGIdentifiable_iff_hasUnitWindingCycle L hL 𝒜 h𝒜,
      cycleDAG_PGIdentifiable_iff_bool L hL 𝒜 h𝒜 arcs harcs]

/-! #### Cross-Block Bow Obstruction: `0 ↔ L` is the UNIQUE Maximal Confounder Preserving the Dichotomy -/

/-- `cycleDAG L` with a cross-block bidirected confounder `r ↔ L` (`1 ≤ r < L`). -/
def cycleDAG_bow (L : ℕ) (hL : 2 ≤ L) (r : Fin L) (_hr : 1 ≤ r.val) :
    SemiMarkovianGraph (Fin (L + 1)) Unit where
  dir := (cycleDAG L (by omega)).dir
  decDir := (cycleDAG L (by omega)).decDir
  acyclic := (cycleDAG L (by omega)).acyclic
  uChild₁ _ := ⟨r.val, Nat.lt_succ_of_lt r.2⟩
  uChild₂ _ := cycleSink L
  uChild_ne _ := by
    intro h; have := congrArg Fin.val h; dsimp [cycleSink] at this; have := r.2; omega

/-- Binary observation domain on `Fin (L + 1)`. -/
private abbrev boolDom (L : ℕ) : ObsDomain (Fin (L + 1)) where
  Dom _ := Bool
  fin _ := inferInstance
  dec _ := inferInstance
  nonempty _ := inferInstance

/-- Binary noisy copy kernel `P(a | b) = 3/4` if `a = b`, else `1/4`. -/
private noncomputable def kstep (a b : Bool) : ℝ := if a = b then 3 / 4 else 1 / 4

private lemma kstep_pos (a b : Bool) : 0 < kstep a b := by
  dsimp only [kstep]; split_ifs <;> norm_num

private lemma kstep_sum_left (b : Bool) : ∑ a : Bool, kstep a b = 1 := by
  rw [Fintype.sum_bool]; cases b <;> norm_num [kstep]

/-- Explicit positive binary SEM on `cycleDAG_bow L hL r hr`:
- `coupled = false`: `r` is independent of `U` (`pV r = 1/2`);
- `coupled = true`: `r` noisily copies `U` (`pV r = kstep x_r u`);
- Every `v ∈ {r+1, ..., L-1}` noisily copies `v - 1`; `L` noisily copies `(x_{L-1} == u)`. -/
private noncomputable abbrev bowModel (L : ℕ) (hL : 2 ≤ L) (r : Fin L) (hr : 1 ≤ r.val) (coupled : Bool) :
    CausalModel (cycleDAG_bow L hL r hr) (boolDom L) where
  DomU _ := Bool
  finU _ := inferInstance
  decU _ := inferInstance
  nonemptyU _ := inferInstance
  pU _ _ := 1 / 2
  pU_nonneg _ _ := by norm_num
  pU_sum_one _ := by rw [Fintype.sum_bool]; norm_num
  pV v obs lat :=
    if v.val = r.val then (if coupled then kstep (obs v) (lat ()) else 1 / 2)
    else if r.val < v.val ∧ v.val < L then kstep (obs v) (obs ⟨v.val - 1, by omega⟩)
    else if v.val = L then kstep (obs v) (obs ⟨L - 1, by omega⟩ == lat ())
    else 1 / 2
  pV_nonneg v obs lat := by
    split_ifs <;> first | exact le_of_lt (kstep_pos _ _) | norm_num
  pV_local v obs₁ obs₂ lat₁ lat₂ hv hpa hu := by
    by_cases h1 : v.val = r.val
    · simp only [h1, ↓reduceIte]
      have hlat : lat₁ () = lat₂ () :=
        hu () (Or.inl (Fin.ext (by dsimp [cycleDAG_bow]; exact h1.symm)))
      rw [hv, hlat]
    · by_cases h2 : r.val < v.val ∧ v.val < L
      · simp only [h1, h2, and_self, ↓reduceIte]
        have hprev : obs₁ ⟨v.val - 1, by omega⟩ = obs₂ ⟨v.val - 1, by omega⟩ :=
          hpa ⟨v.val - 1, by omega⟩ (Or.inl (by dsimp; omega))
        rw [hv, hprev]
      · by_cases h3 : v.val = L
        · simp only [h1, h2, ↓reduceIte]
          simp only [h3, ↓reduceIte]
          have hprev : obs₁ ⟨L - 1, by omega⟩ = obs₂ ⟨L - 1, by omega⟩ :=
            hpa ⟨L - 1, by omega⟩ (Or.inl (by dsimp; omega))
          have hlat : lat₁ () = lat₂ () :=
            hu () (Or.inr (Fin.ext (by dsimp [cycleDAG_bow, cycleSink]; exact h3.symm)))
          rw [hv, hprev, hlat]
        · simp only [h1, h2, h3, ↓reduceIte]
  pV_sum_one v obs lat := by
    by_cases h1 : v.val = r.val
    · simp only [h1, ↓reduceIte, Function.update_self]
      cases coupled
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [Fintype.sum_bool]; norm_num
      · simp only [↓reduceIte]; exact kstep_sum_left (lat ())
    · by_cases h2 : r.val < v.val ∧ v.val < L
      · simp only [h1, h2, and_self, ↓reduceIte, Function.update_self]
        have hne : (⟨v.val - 1, by omega⟩ : Fin (L + 1)) ≠ v := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp_rw [Function.update_of_ne hne]
        exact kstep_sum_left _
      · by_cases h3 : v.val = L
        · simp only [h1, h2, ↓reduceIte]
          simp only [h3, ↓reduceIte, Function.update_self]
          have hne : (⟨L - 1, by omega⟩ : Fin (L + 1)) ≠ v := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp_rw [Function.update_of_ne hne]
          exact kstep_sum_left _
        · simp only [h1, h2, h3, ↓reduceIte]; rw [Fintype.sum_bool]; norm_num

private lemma bowModel_pos (L : ℕ) (hL : 2 ≤ L) (r : Fin L) (hr : 1 ≤ r.val) (coupled : Bool) :
    (bowModel L hL r hr coupled).IsPositive := by
  intro obs
  unfold CausalModel.Pobs CausalModel.Q
  apply Finset.sum_pos
  · intro lat _
    apply mul_pos
    · apply Finset.prod_pos; intro v _
      dsimp only [bowModel]; split_ifs <;> first | exact kstep_pos _ _ | norm_num
    · apply Finset.prod_pos; intro u _; dsimp only [bowModel]; norm_num
  · exact ⟨fun _ => false, Finset.mem_univ _⟩

/-- Marginal distribution of a length-`n` prefix of the bow chain for fixed `u : Bool`:
- If `coupled = false`: every `x_k` is uniform `1/2` (independent of `u`);
- If `coupled = true` and `r ≤ k < L`: `P(x_k = b | U = u) = 1/2 ± (1/4) * (1/2)^(k - r)`. -/
private lemma bowModel_prefix_sum (L : ℕ) (hL : 2 ≤ L) (r : Fin L) (hr : 1 ≤ r.val)
    (coupled : Bool) (u : Bool) :
    ∀ (k : ℕ) (hk : k < L) (b : Bool),
      (∑ x : Fin (k + 1) → Bool,
        if x ⟨k, Nat.lt_succ_self k⟩ = b then
          ∏ t : Fin (k + 1),
            (bowModel L hL r hr coupled).pV ⟨t.val, by omega⟩
              (fun v => if hv : v.val ≤ k then x ⟨v.val, Nat.lt_succ_of_le hv⟩ else false)
              (fun _ => u)
        else 0) =
      if coupled && decide (r.val ≤ k) then
        if b = u then 1 / 2 + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k - r.val)
        else 1 / 2 - (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k - r.val)
      else 1 / 2 := by
  intro k
  induction k with
  | zero =>
    intro hk b
    have h0ne : (0 : ℕ) ≠ r.val := by omega
    have h0nlt : ¬ (r.val < 0 ∧ 0 < L) := by omega
    have h0neL : (0 : ℕ) ≠ L := by omega
    have hnotr : ¬ (r.val ≤ 0) := by omega
    simp only [hnotr, decide_false, Bool.and_false]
    let e0 : Bool ≃ (Fin 1 → Bool) :=
      { toFun := fun a _ => a
        invFun := fun f => f 0
        left_inv := fun _ => rfl
        right_inv := fun f => by funext i; fin_cases i; rfl }
    rw [← Equiv.sum_comp e0, Fintype.sum_bool]
    simp only [e0, Equiv.coe_fn_mk]
    have hp0 : ∀ a : Bool,
        (∏ t : Fin 1, (bowModel L hL r hr coupled).pV ⟨t.val, by omega⟩
          (fun v => if hv : v.val ≤ 0 then a else false) (fun _ => u)) = 1 / 2 := fun a => by
      rw [Fin.prod_univ_one]
      dsimp only [bowModel]
      simp only [Fin.val_zero, h0ne, h0nlt, h0neL, ↓reduceIte]
    simp_rw [hp0]
    cases b <;> norm_num
  | succ k ih =>
    intro hk b
    -- Split `Fin (k + 2) → Bool` into `(Fin (k + 1) → Bool) × Bool` via `Fin.snoc`!
    let e : ((Fin (k + 1) → Bool) × Bool) ≃ (Fin (k + 2) → Bool) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun f => (Fin.init f, f (Fin.last (k + 1)))
        left_inv := fun ⟨g, a⟩ => by
          dsimp only
          exact Prod.ext (Fin.init_snoc (α := fun _ => Bool) a g) (Fin.snoc_last (α := fun _ => Bool) a g)
        right_inv := fun f => Fin.snoc_init_self f }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hlast_eq : ∀ (g : Fin (k + 1) → Bool) (a : Bool),
        e (g, a) ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = a := fun g a => by
      dsimp only [e, Equiv.coe_fn_mk]
      have hidx : (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) = Fin.last (k + 1) := rfl
      rw [hidx, Fin.snoc_last]
    simp_rw [hlast_eq]
    -- Collapse the inner `∑ a : Bool` to `a = b`!
    have hinner : ∀ g : Fin (k + 1) → Bool,
        (∑ a : Bool, if a = b then
          ∏ t : Fin (k + 2),
            (bowModel L hL r hr coupled).pV ⟨t.val, by omega⟩
              (fun v => if hv : v.val ≤ k + 1 then e (g, a) ⟨v.val, Nat.lt_succ_of_le hv⟩ else false)
              (fun _ => u)
        else 0) =
        (∏ t : Fin (k + 1),
          (bowModel L hL r hr coupled).pV ⟨t.val, by omega⟩
            (fun v => if hv : v.val ≤ k then g ⟨v.val, Nat.lt_succ_of_le hv⟩ else false)
            (fun _ => u)) *
        (bowModel L hL r hr coupled).pV ⟨k + 1, by omega⟩
          (fun v => if hv : v.val ≤ k + 1 then e (g, b) ⟨v.val, Nat.lt_succ_of_le hv⟩ else false)
          (fun _ => u) := by
      intro g
      rw [Finset.sum_eq_single b]
      · simp only [↓reduceIte]
        rw [Fin.prod_univ_castSucc]
        congr 1
        apply Finset.prod_congr rfl; intro t _
        refine (bowModel L hL r hr coupled).pV_local ⟨t.val, by omega⟩
          (fun v => if hv : v.val ≤ k + 1 then e (g, b) ⟨v.val, Nat.lt_succ_of_le hv⟩ else false)
          (fun v => if hv : v.val ≤ k then g ⟨v.val, Nat.lt_succ_of_le hv⟩ else false)
          (fun _ => u) (fun _ => u) ?_ ?_ (fun _ _ => rfl)
        · have ht1 : t.val ≤ k + 1 := by omega
          have ht0 : t.val ≤ k := by omega
          simp only [ht1, ht0, ↓reduceDIte, e, Equiv.coe_fn_mk]
          have hidx : (⟨t.val, Nat.lt_succ_of_le ht1⟩ : Fin (k + 2)) = (⟨t.val, Nat.lt_succ_of_le ht0⟩ : Fin (k + 1)).castSucc := rfl
          rw [hidx, Fin.snoc_castSucc]
        · intro w hdir
          dsimp only [cycleDAG_bow, cycleDAG] at hdir
          have hwk : w.val ≤ k := by
            rcases hdir with h1 | ⟨_, h2⟩ <;> (dsimp at *; omega)
          have hwk1 : w.val ≤ k + 1 := by omega
          simp only [hwk, hwk1, ↓reduceDIte, e, Equiv.coe_fn_mk]
          have hidx : (⟨w.val, Nat.lt_succ_of_le hwk1⟩ : Fin (k + 2)) = (⟨w.val, Nat.lt_succ_of_le hwk⟩ : Fin (k + 1)).castSucc := rfl
          rw [hidx, Fin.snoc_castSucc]
      · intro a _ hab; simp [hab]
      · intro h; exact absurd (Finset.mem_univ b) h
    simp_rw [hinner]
    -- Helper: total sum over `g` of the prefix product is `1` (sum `ih` over `b = false, true`)!
    have hsum_one : (∑ g : Fin (k + 1) → Bool,
        ∏ t : Fin (k + 1),
          (bowModel L hL r hr coupled).pV ⟨t.val, by omega⟩
            (fun v => if hv : v.val ≤ k then g ⟨v.val, Nat.lt_succ_of_le hv⟩ else false)
            (fun _ => u)) = 1 := by
      have hsplit : (∑ g : Fin (k + 1) → Bool,
          ∏ t : Fin (k + 1),
            (bowModel L hL r hr coupled).pV ⟨t.val, by omega⟩
              (fun v => if hv : v.val ≤ k then g ⟨v.val, Nat.lt_succ_of_le hv⟩ else false)
              (fun _ => u)) =
          (∑ g : Fin (k + 1) → Bool, if g ⟨k, Nat.lt_succ_self k⟩ = false then
            ∏ t : Fin (k + 1),
              (bowModel L hL r hr coupled).pV ⟨t.val, by omega⟩
                (fun v => if hv : v.val ≤ k then g ⟨v.val, Nat.lt_succ_of_le hv⟩ else false)
                (fun _ => u) else 0) +
          (∑ g : Fin (k + 1) → Bool, if g ⟨k, Nat.lt_succ_self k⟩ = true then
            ∏ t : Fin (k + 1),
              (bowModel L hL r hr coupled).pV ⟨t.val, by omega⟩
                (fun v => if hv : v.val ≤ k then g ⟨v.val, Nat.lt_succ_of_le hv⟩ else false)
                (fun _ => u) else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro g _
        cases g ⟨k, Nat.lt_succ_self k⟩ <;> simp
      rw [hsplit, ih (by omega) false, ih (by omega) true]
      cases coupled <;> by_cases hrk : r.val ≤ k <;> cases u <;> simp [hrk] <;> ring
    by_cases hkr : k + 1 = r.val
    · -- Reaching `v = r`: factor `pV r` is independent of `g`!
      have hfac : ∀ g : Fin (k + 1) → Bool,
          (bowModel L hL r hr coupled).pV ⟨k + 1, by omega⟩
            (fun v => if hv : v.val ≤ k + 1 then e (g, b) ⟨v.val, Nat.lt_succ_of_le hv⟩ else false)
            (fun _ => u) =
          if coupled then kstep b u else 1 / 2 := by
        intro g
        dsimp only [bowModel]
        simp only [show k + 1 ≤ k + 1 from le_rfl, ↓reduceDIte, hlast_eq]
        simp only [hkr, ↓reduceIte]
      trans (∑ g : Fin (k + 1) → Bool,
          (∏ t : Fin (k + 1),
            (bowModel L hL r hr coupled).pV ⟨t.val, by omega⟩
              (fun v => if hv : v.val ≤ k then g ⟨v.val, Nat.lt_succ_of_le hv⟩ else false)
              (fun _ => u)) * (if coupled then kstep b u else 1 / 2))
      · exact Finset.sum_congr rfl (fun g _ => congrArg _ (hfac g))
      rw [← Finset.sum_mul, hsum_one, one_mul]
      have hge : r.val ≤ k + 1 := by omega
      have hsub : k + 1 - r.val = 0 := by omega
      cases coupled
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      · simp only [hge, decide_true, Bool.true_and, ↓reduceIte, hsub, pow_zero, mul_one]
        cases b <;> cases u <;> norm_num [kstep]
    · by_cases hgt : r.val < k + 1
      · -- Past `r` (`r < k + 1 < L`): `pV (k + 1)` depends ONLY on `g k` via `kstep b (g k)`!
        have hfac : ∀ g : Fin (k + 1) → Bool,
            (bowModel L hL r hr coupled).pV ⟨k + 1, by omega⟩
              (fun v => if hv : v.val ≤ k + 1 then e (g, b) ⟨v.val, Nat.lt_succ_of_le hv⟩ else false)
              (fun _ => u) =
            kstep b (g ⟨k, Nat.lt_succ_self k⟩) := by
          intro g
          dsimp only [bowModel]
          simp only [hkr, hgt, hk, and_self, ↓reduceIte, show k + 1 ≤ k + 1 from le_rfl,
            show k ≤ k + 1 by omega, Nat.add_sub_cancel, ↓reduceDIte, hlast_eq]
          congr 1
          dsimp only [e, Equiv.coe_fn_mk]
          have hidx : (⟨k, Nat.lt_succ_of_le (show k ≤ k + 1 by omega)⟩ : Fin (k + 2)) =
              (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc := rfl
          rw [hidx, Fin.snoc_castSucc]
        trans (∑ g : Fin (k + 1) → Bool,
            (∏ t : Fin (k + 1),
              (bowModel L hL r hr coupled).pV ⟨t.val, by omega⟩
                (fun v => if hv : v.val ≤ k then g ⟨v.val, Nat.lt_succ_of_le hv⟩ else false)
                (fun _ => u)) * kstep b (g ⟨k, Nat.lt_succ_self k⟩))
        · exact Finset.sum_congr rfl (fun g _ => congrArg _ (hfac g))
        -- Split sum over `g` by `g k = false` vs `g k = true`!
        have hsplit : (∑ g : Fin (k + 1) → Bool,
            (∏ t : Fin (k + 1),
              (bowModel L hL r hr coupled).pV ⟨t.val, by omega⟩
                (fun v => if hv : v.val ≤ k then g ⟨v.val, Nat.lt_succ_of_le hv⟩ else false)
                (fun _ => u)) * kstep b (g ⟨k, Nat.lt_succ_self k⟩)) =
            (∑ g : Fin (k + 1) → Bool, if g ⟨k, Nat.lt_succ_self k⟩ = false then
              ∏ t : Fin (k + 1),
                (bowModel L hL r hr coupled).pV ⟨t.val, by omega⟩
                  (fun v => if hv : v.val ≤ k then g ⟨v.val, Nat.lt_succ_of_le hv⟩ else false)
                  (fun _ => u) else 0) * kstep b false +
            (∑ g : Fin (k + 1) → Bool, if g ⟨k, Nat.lt_succ_self k⟩ = true then
              ∏ t : Fin (k + 1),
                (bowModel L hL r hr coupled).pV ⟨t.val, by omega⟩
                  (fun v => if hv : v.val ≤ k then g ⟨v.val, Nat.lt_succ_of_le hv⟩ else false)
                  (fun _ => u) else 0) * kstep b true := by
          simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro g _
          cases g ⟨k, Nat.lt_succ_self k⟩ <;> simp
        rw [hsplit, ih (by omega) false, ih (by omega) true]
        have hrk : r.val ≤ k := by omega
        have hrk1 : r.val ≤ k + 1 := by omega
        have hsub : k + 1 - r.val = (k - r.val) + 1 := by omega
        cases coupled
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          cases b <;> norm_num [kstep]
        · simp only [hrk, hrk1, decide_true, Bool.true_and, ↓reduceIte, hsub, pow_succ]
          cases b <;> cases u <;> norm_num [kstep] <;> ring
      · -- Before `r` (`k + 1 < r`): `pV (k + 1) = 1 / 2`!
        have hfac : ∀ g : Fin (k + 1) → Bool,
            (bowModel L hL r hr coupled).pV ⟨k + 1, by omega⟩
              (fun v => if hv : v.val ≤ k + 1 then e (g, b) ⟨v.val, Nat.lt_succ_of_le hv⟩ else false)
              (fun _ => u) = 1 / 2 := by
          intro g
          dsimp only [bowModel]
          have hneL : k + 1 ≠ L := by omega
          simp only [hkr, hgt, false_and, hneL, ↓reduceIte]
        trans (∑ g : Fin (k + 1) → Bool,
            (∏ t : Fin (k + 1),
              (bowModel L hL r hr coupled).pV ⟨t.val, by omega⟩
                (fun v => if hv : v.val ≤ k then g ⟨v.val, Nat.lt_succ_of_le hv⟩ else false)
                (fun _ => u)) * (1 / 2 : ℝ))
        · exact Finset.sum_congr rfl (fun g _ => congrArg _ (hfac g))
        rw [← Finset.sum_mul, hsum_one, one_mul]
        have hnotr : ¬ (r.val ≤ k + 1) := by omega
        simp [hnotr]

/-- **HEADLINE THEOREM 7 — Cross-Block Bow Obstruction (`cycleDAG_crossBlock_bow_not_PGIdentifiable`):**
Adding ANY cross-block bidirected edge `r ↔ L` (`1 ≤ r < L`) to `cycleDAG L` destroys
identifiability of `P(cycleSink L)` EVEN when ALL `L` single-step length-1 block arcs
`{(i, advFin i 1) | i : Fin L}` are given!
Together with Theorem 5, this proves `0 ↔ L` is the UNIQUE maximal confounding edge on `cycleDAG L`
preserving the exact `QuiverTraceID` dichotomy! -/
theorem cycleDAG_crossBlock_bow_not_PGIdentifiable
    (L : ℕ) (hL : 2 ≤ L) (r : Fin L) (hr : 1 ≤ r.val) :
    let allStep1 : Finset (Fin L × Fin L) :=
      Finset.univ.image (fun i : Fin L => (i, advFin (by omega : 1 ≤ L) i 1))
    ¬ PGIdentifiable (cycleDAG_bow L hL r hr)
        (allStep1.image (fun p => cycleBlockArcQuery L p.1 p.2)) {cycleSink L} ∅ := by
  intro allStep1 hid
  let M₁ := bowModel L hL r hr false
  let M₂ := bowModel L hL r hr true
  -- Step 1: `M₁` and `M₂` agree on EVERY length-1 block arc query!
  have hPrem : ∀ q ∈ allStep1.image (fun p => cycleBlockArcQuery L p.1 p.2),
      ∀ o : ObsAssign (boolDom L), M₁.QXY q.1 q.2 o = M₂.QXY q.1 q.2 o := by
    intro q hq o
    rcases Finset.mem_image.mp hq with ⟨⟨i, j⟩, hij, rfl⟩
    rcases Finset.mem_image.mp hij with ⟨i', _, hpair⟩
    have hi_eq : i' = i := congrArg Prod.fst hpair
    have hj_eq : j = advFin (by omega) i 1 := (congrArg Prod.snd hpair).symm.trans (by rw [hi_eq])
    subst hj_eq
    -- Since `j = advFin i 1`, `(cycleBlockArcQuery L i j).1 ∪ (cycleBlockArcQuery L i j).2 = Finset.univ`!
    have hXY_univ : (cycleBlockArcQuery L i (advFin (by omega) i 1)).1 ∪
        (cycleBlockArcQuery L i (advFin (by omega) i 1)).2 = Finset.univ := by
      ext v
      simp only [cycleBlockArcQuery, cycleBlockArcX, cycleBlockArcP, Finset.mem_union,
        Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
      by_cases hi1 : i.val + 1 < L
      · have hjval : (advFin (by omega) i 1).val = i.val + 1 := Nat.mod_eq_of_lt hi1
        have hlt : i.val < (advFin (by omega) i 1).val := by omega
        simp only [hlt, ↓reduceIte]
        simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, hjval]
        omega
      · have hiL : i.val + 1 = L := by have := i.2; omega
        have hj0 : (advFin (by omega) i 1).val = 0 := by dsimp only [advFin]; rw [hiL, Nat.mod_self]
        have hnlt : ¬ (i.val < (advFin (by omega) i 1).val) := by omega
        simp only [hnlt, ↓reduceIte]
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
          true_and, cycleSink, Fin.ext_iff, hj0]
        have hvL : v.val ≤ L := Nat.lt_succ_iff.mp v.2
        omega
    have hQXY_eq_Q : ∀ M : CausalModel (cycleDAG_bow L hL r hr) (boolDom L),
        M.QXY (cycleBlockArcQuery L i (advFin (by omega) i 1)).1
          (cycleBlockArcQuery L i (advFin (by omega) i 1)).2 o =
        M.Q (cycleBlockArcP L i (advFin (by omega) i 1)) o := by
      intro M
      unfold CausalModel.QXY
      rw [Finset.sum_eq_single o]
      · have hPP : Finset.univ \ (cycleBlockArcQuery L i (advFin (by omega) i 1)).2 =
            cycleBlockArcP L i (advFin (by omega) i 1) := by ext v; simp [cycleBlockArcQuery]
        rw [hPP]
      · intro o' ho' hne; exfalso; apply hne; funext v
        exact (Finset.mem_filter.mp ho').2 v (hXY_univ ▸ Finset.mem_univ v)
      · intro h; exfalso; exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ o, fun _ _ => rfl⟩)
    rw [hQXY_eq_Q M₁, hQXY_eq_Q M₂]
    by_cases hi1 : i.val + 1 < L
    · have hjval : (advFin (by omega) i 1).val = i.val + 1 := Nat.mod_eq_of_lt hi1
      have hlt : i.val < (advFin (by omega) i 1).val := by omega
      have hP_sing : cycleBlockArcP L i (advFin (by omega) i 1) = {⟨i.val + 1, by omega⟩} := by
        ext v
        simp only [cycleBlockArcP, hlt, ↓reduceIte]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, hjval]
        omega
      rw [hP_sing]
      unfold CausalModel.Q
      dsimp only [M₁, M₂, bowModel]
      let eU : Bool ≃ (Unit → Bool) :=
        { toFun := fun u _ => u, invFun := fun f => f (), left_inv := fun _ => rfl,
          right_inv := fun f => by funext ⟨⟩; rfl }
      rw [← Equiv.sum_comp eU, ← Equiv.sum_comp eU, Fintype.sum_bool, Fintype.sum_bool]
      simp only [eU, Equiv.coe_fn_mk, Finset.prod_singleton, Finset.univ_unique]
      by_cases hir : i.val + 1 = r.val
      · simp only [hir, ↓reduceIte, Bool.false_eq_true]
        cases o ⟨i.val + 1, by omega⟩ <;> norm_num [kstep]
      · simp only [hir, ↓reduceIte]
    · have hiL : i.val = L - 1 := by have := i.2; omega
      have hj0 : (advFin (by omega) i 1).val = 0 := by
        simp only [advFin]
        rw [show i.val + 1 = L by omega, Nat.mod_self]
      have hnlt : ¬ (i.val < (advFin (by omega) i 1).val) := by omega
      have hP_pair : cycleBlockArcP L i (advFin (by omega) i 1) = {⟨0, by omega⟩, cycleSink L} := by
        ext v
        simp only [cycleBlockArcP, hnlt, ↓reduceIte]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, cycleSink, Fin.ext_iff, hj0]
        have hvL : v.val ≤ L := Nat.lt_succ_iff.mp v.2
        omega
      rw [hP_pair]
      unfold CausalModel.Q
      apply Finset.sum_congr rfl; intro lat _
      congr 1; apply Finset.prod_congr rfl; intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hL'
      · have h0ne : (0 : ℕ) ≠ r.val := by omega
        simp [M₁, M₂, h0ne]
      · rw [Finset.mem_singleton.mp hL']
        have hLne : (cycleSink L).val ≠ r.val := by dsimp [cycleSink]; have := r.2; omega
        simp [M₁, M₂, hLne]
  -- Step 2: Evaluate `QXY {cycleSink L} ∅ (fun _ => true)` on `M₁` vs `M₂`!
  have hEval : ∀ coupled : Bool,
      (bowModel L hL r hr coupled).QXY {cycleSink L} ∅ (fun _ => true) =
      if coupled then 1 / 2 + (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (L - 1 - r.val) else 1 / 2 := by
    intro coupled
    unfold CausalModel.QXY CausalModel.Q
    simp only [Finset.union_empty, Finset.sdiff_empty]
    -- Biject `{o' | AgreeOn {cycleSink L} o' (fun _ => true)}` with `Fin L → Bool`!
    let eObs : (Fin L → Bool) ≃ { o' : ObsAssign (boolDom L) // AgreeOn {cycleSink L} o' (fun _ => true) } :=
      { toFun := fun x =>
          ⟨fun v => if hv : v.val < L then x ⟨v.val, hv⟩ else true,
           fun v hv => by
             rw [Finset.mem_singleton.mp hv]
             simp [cycleSink]⟩
        invFun := fun o' t => o'.1 ⟨t.val, Nat.lt_succ_of_lt t.2⟩
        left_inv := fun x => by funext t; simp [t.2]
        right_inv := fun ⟨o', ho'⟩ => by
          ext v; by_cases hv : v.val < L
          · simp [hv]
          · simp only [hv, ↓reduceDIte]
            have hvL : v = cycleSink L := Fin.ext (by dsimp [cycleSink]; omega)
            rw [hvL]; exact (ho' (cycleSink L) (Finset.mem_singleton_self _)).symm }
    have hsum_obs : (∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign (boolDom L) => AgreeOn {cycleSink L} o' (fun _ => true)),
        ∑ lat : Unit → Bool,
          (∏ v : Fin (L + 1), (bowModel L hL r hr coupled).pV v o' lat) *
            ∏ u : Unit, (bowModel L hL r hr coupled).pU u (lat u)) =
        ∑ lat : Unit → Bool,
          (∑ x : Fin L → Bool,
            ∏ v : Fin (L + 1), (bowModel L hL r hr coupled).pV v (eObs x).1 lat) *
          (1 / 2 : ℝ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro lat _
      have hpu : (∏ u : Unit, (bowModel L hL r hr coupled).pU u (lat u)) = 1 / 2 := by
        simp
      simp_rw [hpu, ← Finset.sum_mul]
      congr 1
      symm
      refine Finset.sum_bij (fun x _ => (eObs x).1) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eObs x).2⟩
      · intro x₁ _ x₂ _ hEq; exact eObs.injective (Subtype.ext hEq)
      · intro o' ho'
        refine ⟨eObs.symm ⟨o', (Finset.mem_filter.mp ho').2⟩, Finset.mem_univ _, ?_⟩
        exact congrArg Subtype.val (eObs.apply_symm_apply ⟨o', (Finset.mem_filter.mp ho').2⟩)
      · intro _ _; rfl
    change (∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign (boolDom L) => AgreeOn {cycleSink L} o' (fun _ => true)),
        ∑ lat : Unit → Bool,
          (∏ v : Fin (L + 1), (bowModel L hL r hr coupled).pV v o' lat) *
            ∏ u : Unit, (bowModel L hL r hr coupled).pU u (lat u)) = _
    rw [hsum_obs]
    let eU : Bool ≃ (Unit → Bool) :=
      { toFun := fun u _ => u, invFun := fun f => f (), left_inv := fun _ => rfl,
        right_inv := fun f => by funext ⟨⟩; rfl }
    rw [← Equiv.sum_comp eU]
    have hfixed_u : ∀ u : Bool,
        (∑ x : Fin L → Bool,
          ∏ v : Fin (L + 1), (bowModel L hL r hr coupled).pV v (eObs x).1 (fun _ => u)) =
        if coupled then 1 / 2 + (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (L - 1 - r.val) else 1 / 2 := by
      intro u
      have hL_eq : L = (L - 1) + 1 := by omega
      let eLen : (Fin ((L - 1) + 1) → Bool) ≃ (Fin L → Bool) :=
        Equiv.arrowCongr (Fin.castOrderIso hL_eq.symm).toEquiv (Equiv.refl Bool)
      rw [← Equiv.sum_comp eLen]
      -- Split each product over `Fin (L + 1)` into `v = L` (`kstep true (x_{L-1} == u)`) and `v < L`!
      have hterm : ∀ x : Fin ((L - 1) + 1) → Bool,
          (∏ v : Fin (L + 1), (bowModel L hL r hr coupled).pV v (eObs (eLen x)).1 (fun _ => u)) =
          (∏ t : Fin ((L - 1) + 1),
            (bowModel L hL r hr coupled).pV ⟨t.val, by omega⟩
              (fun v => if hv : v.val ≤ L - 1 then x ⟨v.val, Nat.lt_succ_of_le hv⟩ else false)
              (fun _ => u)) *
          kstep true (x ⟨L - 1, Nat.lt_succ_self (L - 1)⟩ == u) := by
        intro x
        rw [Fin.prod_univ_castSucc]
        congr 1
        · -- `v.castSucc` (`v : Fin L`) matches `t : Fin ((L - 1) + 1)`!
          refine Fintype.prod_equiv (Fin.castOrderIso hL_eq).toEquiv _ _ (fun v => ?_)
          have hvlt : v.val < L := v.2
          have hvle : v.val ≤ L - 1 := by omega
          apply (bowModel L hL r hr coupled).pV_local
          · simp only [eObs, eLen, Equiv.coe_fn_mk, Equiv.arrowCongr_apply, Fin.val_castSucc,
              hvlt, hvle, ↓reduceDIte]
            rfl
          · intro w hdir
            dsimp only [cycleDAG_bow, cycleDAG] at hdir
            have hwlt : w.val < L := by rcases hdir with h1 | ⟨_, h2⟩ <;> (dsimp at *; omega)
            have hwle : w.val ≤ L - 1 := by omega
            simp only [eObs, eLen, Equiv.coe_fn_mk, Equiv.arrowCongr_apply, hwlt, hwle, ↓reduceDIte]
            rfl
          · intro _ _; rfl
        · -- `Fin.last L` factor!
          dsimp only [bowModel]
          have hLne : L ≠ r.val := by have := r.2; omega
          simp only [Fin.val_last, hLne, lt_irrefl L, and_false, ↓reduceIte, eObs, eLen,
            Equiv.coe_fn_mk, Equiv.arrowCongr_apply, show L - 1 < L by omega, ↓reduceDIte,
            Function.comp_apply, Equiv.refl_apply]
          rfl
      simp_rw [hterm]
      -- Split sum by `x ⟨L - 1, _⟩ = false` vs `true` and apply `bowModel_prefix_sum`!
      have hsplit : (∑ x : Fin ((L - 1) + 1) → Bool,
          (∏ t : Fin ((L - 1) + 1),
            (bowModel L hL r hr coupled).pV ⟨t.val, by omega⟩
              (fun v => if hv : v.val ≤ L - 1 then x ⟨v.val, Nat.lt_succ_of_le hv⟩ else false)
              (fun _ => u)) * kstep true (x ⟨L - 1, Nat.lt_succ_self (L - 1)⟩ == u)) =
          (∑ x : Fin ((L - 1) + 1) → Bool, if x ⟨L - 1, Nat.lt_succ_self (L - 1)⟩ = false then
            ∏ t : Fin ((L - 1) + 1),
              (bowModel L hL r hr coupled).pV ⟨t.val, by omega⟩
                (fun v => if hv : v.val ≤ L - 1 then x ⟨v.val, Nat.lt_succ_of_le hv⟩ else false)
                (fun _ => u) else 0) * kstep true (false == u) +
          (∑ x : Fin ((L - 1) + 1) → Bool, if x ⟨L - 1, Nat.lt_succ_self (L - 1)⟩ = true then
            ∏ t : Fin ((L - 1) + 1),
              (bowModel L hL r hr coupled).pV ⟨t.val, by omega⟩
                (fun v => if hv : v.val ≤ L - 1 then x ⟨v.val, Nat.lt_succ_of_le hv⟩ else false)
                (fun _ => u) else 0) * kstep true (true == u) := by
        simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro x _
        cases x ⟨L - 1, Nat.lt_succ_self (L - 1)⟩ <;> simp
      rw [hsplit, bowModel_prefix_sum L hL r hr coupled u (L - 1) (by omega) false,
          bowModel_prefix_sum L hL r hr coupled u (L - 1) (by omega) true]
      have hrle : r.val ≤ L - 1 := by have := r.2; omega
      cases coupled
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; cases u <;> norm_num [kstep]
      · simp only [hrle, decide_true, Bool.true_and, ↓reduceIte]
        cases u <;> norm_num [kstep] <;> ring
    dsimp only [eU, Equiv.coe_fn_mk]
    simp_rw [hfixed_u]
    rw [Fintype.sum_bool]
    cases coupled <;> simp <;> ring
  have hEq := hid (boolDom L) M₁ M₂ (bowModel_pos L hL r hr false) (bowModel_pos L hL r hr true)
    hPrem (fun _ => true)
  dsimp only [M₁, M₂] at hEq
  rw [hEval false, hEval true] at hEq
  simp only [Bool.false_eq_true, ↓reduceIte] at hEq
  have hpos : (0 : ℝ) < (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (L - 1 - r.val) := by positivity
  linarith

end ConfoundedCycleDAGComplete

end TCMixedQuiverComplete
end Causality
