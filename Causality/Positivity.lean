import Causality.QFunction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Necessity of the Positivity Assumption (Kivva et al. 2022, Section 3)

This file formalizes Example 2 (Figure 1) from Kivva, Mokhtarian, Etesami, and Kiyavash (UAI 2022),
"Revisiting the General Identifiability Problem":

On the 4-node semi-Markovian graph `G`:
  `X₁ → Y₁`, `X₂ → Y₂`, `X₁ ↔ X₂` (via `U₁`), `Y₁ ↔ Y₂` (via `U₂`)

We prove:
1. Under positivity (`𝕄⁺(G)`), `P_{X₁, X₂}(Y₁, Y₂) = Q[{Y₁, Y₂}]` **IS** identifiable
   (in fact, `ID` / do-calculus succeeds in one step because `{Y₁, Y₂}` is a c-component of `V`).
2. Without positivity (`𝕄(G)`, as in Lee et al. 2019), `P_{X₁, X₂}(Y₁, Y₂)` is **NOT** identifiable:
   we construct two explicit binary models `M₁, M₂ ∈ 𝕄(G)` with identical observational distributions
   `P^{M₁}(V) = P^{M₂}(V)` everywhere, yet
   `P^{M₁}_{x₁=0, x₂=1}(y₁=0, y₂=0) = 2/9 ≠ 5/18 = P^{M₂}_{x₁=0, x₂=1}(y₁=0, y₂=0)`.
-/

open scoped BigOperators

namespace Causality
namespace PositivityCounterexample

/-- Vertices of Figure 1: `0 = X₁`, `1 = X₂`, `2 = Y₁`, `3 = Y₂`. -/
abbrev V4 := Fin 4
/-- Unobserved confounders of Figure 1: `0 = U₁` (`X₁ ↔ X₂`), `1 = U₂` (`Y₁ ↔ Y₂`). -/
abbrev U2 := Fin 2

/-- The causal graph `G` of Figure 1 (Example 2 of Kivva et al. 2022). -/
def fig1Graph : SemiMarkovianGraph V4 U2 where
  dir x y := (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 3)
  decDir x y := inferInstanceAs (Decidable ((x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 3)))
  uChild₁ u := if u = 0 then 0 else 2
  uChild₂ u := if u = 0 then 1 else 3
  uChild_ne u := by fin_cases u <;> decide
  acyclic v h := by
    cases h with
    | single h1 => fin_cases v <;> simp at h1
    | tail h1 h2 =>
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases h1 with
        | single h' => simp at h'
        | tail _ h' => simp at h'
      · cases h1 with
        | single h' => simp at h'
        | tail _ h' => simp at h'

/-- All 4 observed variables are binary (`Bool`). -/
abbrev binDomain4 : ObsDomain V4 where
  Dom _ := Bool
  fin _ := inferInstance
  dec _ := inferInstance
  nonempty _ := ⟨false⟩

/-- Model `M₁` of Example 2 (Kivva et al. 2022, Section 3.1). -/
noncomputable def M1 : CausalModel fig1Graph binDomain4 where
  DomU _ := Bool
  finU _ := inferInstance
  decU _ := inferInstance
  nonemptyU _ := ⟨false⟩
  pU _ _ := 1 / 2
  pU_nonneg _ _ := by norm_num
  pU_sum_one _ := by simp
  pV v obs lat :=
    match v with
    | ⟨0, _⟩ => if obs 0 = lat 0 then 1 else 0
    | ⟨1, _⟩ => if obs 1 = lat 0 then 1 else 0
    | ⟨2, _⟩ => if obs 2 = lat 1 then (1 : ℝ) / 3 else 2 / 3
    | ⟨3, _⟩ => if obs 3 = xor (lat 1) (obs 1) then (1 : ℝ) / 3 else 2 / 3
  pV_nonneg v obs lat := by
    fin_cases v <;> dsimp only <;> split_ifs <;> norm_num
  pV_local v obs₁ obs₂ lat₁ lat₂ hv hdir hlat := by
    fin_cases v
    · have h0 : lat₁ 0 = lat₂ 0 := hlat 0 (by simp [fig1Graph, SemiMarkovianGraph.uHasChild])
      have hv' : obs₁ 0 = obs₂ 0 := hv
      dsimp only; rw [hv', h0]
    · have h0 : lat₁ 0 = lat₂ 0 := hlat 0 (by simp [fig1Graph, SemiMarkovianGraph.uHasChild])
      have hv' : obs₁ 1 = obs₂ 1 := hv
      dsimp only; rw [hv', h0]
    · have h1 : lat₁ 1 = lat₂ 1 := hlat 1 (by simp [fig1Graph, SemiMarkovianGraph.uHasChild])
      have hv' : obs₁ 2 = obs₂ 2 := hv
      dsimp only; rw [hv', h1]
    · have h1 : lat₁ 1 = lat₂ 1 := hlat 1 (by simp [fig1Graph, SemiMarkovianGraph.uHasChild])
      have hx2 : obs₁ 1 = obs₂ 1 := hdir 1 (by simp [fig1Graph])
      have hv' : obs₁ 3 = obs₂ 3 := hv
      dsimp only; rw [hv', h1, hx2]
  pV_sum_one v obs lat := by
    fin_cases v
    · simp only [Fintype.sum_bool, Function.update, Fin.ext_iff]; cases lat 0 <;> norm_num
    · simp only [Fintype.sum_bool, Function.update, Fin.ext_iff]; cases lat 0 <;> norm_num
    · simp only [Fintype.sum_bool, Function.update, Fin.ext_iff]; cases lat 1 <;> norm_num
    · simp only [Fintype.sum_bool, Function.update]; cases obs 1 <;> cases lat 1 <;> norm_num

/-- Model `M₂` of Example 2 (Kivva et al. 2022, Section 3.1). -/
noncomputable def M2 : CausalModel fig1Graph binDomain4 where
  DomU _ := Bool
  finU _ := inferInstance
  decU _ := inferInstance
  nonemptyU _ := ⟨false⟩
  pU _ _ := 1 / 2
  pU_nonneg _ _ := by norm_num
  pU_sum_one _ := by simp
  pV v obs lat :=
    match v with
    | ⟨0, _⟩ => if obs 0 = lat 0 then 1 else 0
    | ⟨1, _⟩ => if obs 1 = lat 0 then 1 else 0
    | ⟨2, _⟩ => if obs 2 = xor (lat 1) (obs 0) then (2 : ℝ) / 3 else 1 / 3
    | ⟨3, _⟩ => if obs 3 = lat 1 then (2 : ℝ) / 3 else 1 / 3
  pV_nonneg v obs lat := by
    fin_cases v <;> dsimp only <;> split_ifs <;> norm_num
  pV_local v obs₁ obs₂ lat₁ lat₂ hv hdir hlat := by
    fin_cases v
    · have h0 : lat₁ 0 = lat₂ 0 := hlat 0 (by simp [fig1Graph, SemiMarkovianGraph.uHasChild])
      have hv' : obs₁ 0 = obs₂ 0 := hv
      dsimp only; rw [hv', h0]
    · have h0 : lat₁ 0 = lat₂ 0 := hlat 0 (by simp [fig1Graph, SemiMarkovianGraph.uHasChild])
      have hv' : obs₁ 1 = obs₂ 1 := hv
      dsimp only; rw [hv', h0]
    · have h1 : lat₁ 1 = lat₂ 1 := hlat 1 (by simp [fig1Graph, SemiMarkovianGraph.uHasChild])
      have hx1 : obs₁ 0 = obs₂ 0 := hdir 0 (by simp [fig1Graph])
      have hv' : obs₁ 2 = obs₂ 2 := hv
      dsimp only; rw [hv', h1, hx1]
    · have h1 : lat₁ 1 = lat₂ 1 := hlat 1 (by simp [fig1Graph, SemiMarkovianGraph.uHasChild])
      have hv' : obs₁ 3 = obs₂ 3 := hv
      dsimp only; rw [hv', h1]
  pV_sum_one v obs lat := by
    fin_cases v
    · simp only [Fintype.sum_bool, Function.update, Fin.ext_iff]; cases lat 0 <;> norm_num
    · simp only [Fintype.sum_bool, Function.update, Fin.ext_iff]; cases lat 0 <;> norm_num
    · simp only [Fintype.sum_bool, Function.update]; cases obs 0 <;> cases lat 1 <;> norm_num
    · simp only [Fintype.sum_bool, Function.update, Fin.ext_iff]; cases lat 1 <;> norm_num

private def pair2 (a b : Bool) : Fin 2 → Bool := fun i => if i = 0 then a else b

private lemma sum_fin2_bool (f : (Fin 2 → Bool) → ℝ) :
    ∑ lat : (Fin 2 → Bool), f lat =
      f (pair2 false false) + f (pair2 false true) + f (pair2 true false) + f (pair2 true true) := by
  let e : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun g => (g 0, g 1)
      invFun := fun p => pair2 p.1 p.2
      left_inv := fun g => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨a, b⟩ => rfl }
  rw [Fintype.sum_equiv e f (fun p => f (e.symm p)) (fun g => by simp)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_symm_mk]
  ring

/-- `M₁` and `M₂` have the exact same observational distribution `P(X₁, X₂, Y₁, Y₂)`. -/
theorem M1_M2_same_Pobs (obs : ObsAssign binDomain4) :
    M1.Pobs obs = M2.Pobs obs := by
  unfold CausalModel.Pobs CausalModel.Q
  change (∑ lat : Fin 2 → Bool, _) = (∑ lat : Fin 2 → Bool, _)
  rw [sum_fin2_bool, sum_fin2_bool]
  simp only [Fin.prod_univ_four, Fin.prod_univ_two, M1, M2, pair2]
  cases h0 : obs 0 <;> cases h1 : obs 1 <;> cases h2 : obs 2 <;> cases h3 : obs 3 <;> norm_num

/-- On the witness realization `(X₁ = 0, X₂ = 1, Y₁ = 0, Y₂ = 0)`,
    `P^{M₁}_{x₁=0, x₂=1}(y₁=0, y₂=0) = 2/9 ≠ 5/18 = P^{M₂}_{x₁=0, x₂=1}(y₁=0, y₂=0)`. -/
def witnessObs : ObsAssign binDomain4
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => false
  | ⟨3, _⟩ => false

theorem M1_QXY_witness :
    M1.QXY ({2, 3} : Finset V4) ({0, 1} : Finset V4) witnessObs = 2 / 9 := by
  have hcompl : ({0, 1} : Finset V4) = Finset.univ \ ({2, 3} : Finset V4) := by decide
  rw [hcompl, M1.QXY_eq_Q_of_compl]
  unfold CausalModel.Q
  change (∑ lat : Fin 2 → Bool, _) = _
  rw [sum_fin2_bool]
  have hprod : ∀ lat : (Fin 2 → Bool),
      ∏ v ∈ ({2, 3} : Finset V4), M1.pV v witnessObs lat =
        M1.pV 2 witnessObs lat * M1.pV 3 witnessObs lat := by
    intro lat
    rw [Finset.prod_pair (by decide : (2 : V4) ≠ 3)]
  simp_rw [hprod]
  simp only [Fin.prod_univ_two, M1, witnessObs, pair2]
  norm_num

theorem M2_QXY_witness :
    M2.QXY ({2, 3} : Finset V4) ({0, 1} : Finset V4) witnessObs = 5 / 18 := by
  have hcompl : ({0, 1} : Finset V4) = Finset.univ \ ({2, 3} : Finset V4) := by decide
  rw [hcompl, M2.QXY_eq_Q_of_compl]
  unfold CausalModel.Q
  change (∑ lat : Fin 2 → Bool, _) = _
  rw [sum_fin2_bool]
  have hprod : ∀ lat : (Fin 2 → Bool),
      ∏ v ∈ ({2, 3} : Finset V4), M2.pV v witnessObs lat =
        M2.pV 2 witnessObs lat * M2.pV 3 witnessObs lat := by
    intro lat
    rw [Finset.prod_pair (by decide : (2 : V4) ≠ 3)]
  simp_rw [hprod]
  simp only [Fin.prod_univ_two, M2, witnessObs, pair2]
  norm_num

/-- **Theorem (Unsoundness of ID / do-calculus without Positivity — Kivva et al. 2022, Section 3.1)**:
    Without positivity (`𝕄(G)`), `P_{X₁, X₂}(Y₁, Y₂)` is NOT identifiable in `fig1Graph`,
    even though with positivity (`𝕄⁺(G)`) it IS identifiable! -/
theorem not_identifiable_without_positivity :
    ¬ IdentifiableNoPos fig1Graph ({0, 1} : Finset V4) ({2, 3} : Finset V4) := by
  intro hid
  have heq := hid binDomain4 M1 M2 M1_M2_same_Pobs witnessObs
  rw [M1_QXY_witness, M2_QXY_witness] at heq
  norm_num at heq

/-- In contrast, WITH positivity (`𝕄⁺(G)`), `P_{X₁, X₂}(Y₁, Y₂)` IS identifiable in `fig1Graph`
    by Tian's c-component extraction (`{Y₁, Y₂}` is a c-component of `V`)! -/
theorem identifiable_with_positivity :
    Identifiable fig1Graph ({0, 1} : Finset V4) ({2, 3} : Finset V4) := by
  have hcompl : ({0, 1} : Finset V4) = Finset.univ \ ({2, 3} : Finset V4) := by decide
  rw [hcompl, ← QIdentifiable_iff_Identifiable]
  intro D M₁ M₂ hpos₁ hpos₂ heq
  have hC : ({2, 3} : Finset V4) ∈ fig1Graph.ccomps Finset.univ := by
    simp only [SemiMarkovianGraph.ccomps, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨2, ?_⟩
    decide
  exact CausalModel.Q_ccomp_eq_of_Q_eq hpos₁ hpos₂ hC heq

end PositivityCounterexample
end Causality
