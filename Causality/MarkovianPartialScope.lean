import Causality.PartialScopeCompleteness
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
# Markovian Partial-Scope Identifiability Breakdowns (Zero Hidden Confounders)

This file proves that ALL Case 3 fixed-domain partial-scope breakdowns established on the
semi-Markovian graph `phaseGraph` in `Causality.PartialScopeCompleteness` STILL hold on a
**purely Markovian DAG with ZERO hidden confounders (`U = Empty`)**, simply by treating an
observed DAG vertex `Z = 0` as omitted from the partial-scope experiments!

## Graph & Inputs
- `markovPhaseGraph : SemiMarkovianGraph (Fin 4) Empty`:
  vertices `0 = Z, 1 = W, 2 = T, 3 = S`, directed edges `0 → 1, 0 → 3, 1 → 2, 2 → 3`,
  and NO bidirected edges (`U = Empty`).
- `markovPhaseInputs := {({2, 3}, ∅), ({1, 2}, ∅), ({3}, {1})}`
  corresponding to `{P(T, S), P(W, T), P_W(S)}`.
- Target query: `Q({3}, {2}) = P_T(S) = Q({3}, {1, 2})`.

## Headline Results (Zero `sorry`, Zero Custom Axioms)
1. `markovPhase_equations`: exact structural equations for `P_T(S)`, `P_W(S)`, `P(W, T)`,
   and `P(T, S)`, together with `P_T(S) = P_{W, T}(S)`.
2. `markovPhase_identifiable_iff_card`: **Exact Domain-Cardinality Dichotomy**:
     `PGIdentifiableOn markovPhaseGraph D markovPhaseInputs {3} {2}`
     `↔ |D(0)| = 1 ∨ |D(1)| = 1 ∨ |D(2)| ≤ 2 ∨ |D(3)| = 1`.
3. `markovPhase_uniform_domain_transition`: **Uniform Binary-vs-Ternary Phase Transition**:
     `PGIdentifiableOn markovPhaseGraph (uniformFinDom (Fin 4) k) markovPhaseInputs {3} {2}`
     `↔ k + 1 ≤ 2`.
4. `no_graphical_criterion_markovian_fixed_domains`: **Formal Refutation** — no purely graphical
   criterion `F(G, 𝒟, X, Y)` over Markovian DAGs (`U = Empty`) can decide fixed-domain
   partial-scope identifiability across all domains with `|D(v)| ≥ 2`.
5. `markovPhase_generic_identifiable_of_left_inv` & `markovPhase_ternary_everywhere_vs_generic`:
   **Strict Separation of Everywhere (`𝕄⁺`) vs. Generic Identifiability** on `uniformFinDom (Fin 4) 2`
   (`|Z| = |W| = |T| = |S| = 3`).
-/

open scoped BigOperators

namespace Causality
namespace MarkovianPartialScope

open GeneralizedQ PartialScope

/-! ### Part 1: The Purely Markovian DAG `markovPhaseGraph` & Structural Equations -/

/-- Purely Markovian 4-node DAG (`0 = Z, 1 = W, 2 = T, 3 = S`) with directed edges
    `Z → W`, `Z → S`, `W → T`, `T → S` and ZERO hidden confounders (`U = Empty`). -/
def markovPhaseGraph : SemiMarkovianGraph (Fin 4) Empty where
  dir x y := (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 3) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3)
  decDir x y :=
    inferInstanceAs (Decidable ((x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 3) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3)))
  uChild₁ := Empty.elim
  uChild₂ := Empty.elim
  uChild_ne := fun u => u.elim
  acyclic v h := by
    have hlt : ∀ a b : Fin 4,
        Relation.TransGen
          (fun x y : Fin 4 => (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 3) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3))
          a b → a.val < b.val := by
      intro a b hab
      induction hab with
      | single h1 => rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ h2 ih => rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact lt_irrefl v.val (hlt v v h)

/-- The 3 partial-scope inputs `{P(T, S), P(W, T), P_W(S)}`, omitting the observed vertex `Z = 0`. -/
def markovPhaseInputs : Finset (Finset (Fin 4) × Finset (Fin 4)) :=
  {({2, 3}, ∅), ({1, 2}, ∅), ({3}, {1})}

private lemma markov_Q_union {D : ObsDomain (Fin 4)} (M : CausalModel markovPhaseGraph D)
    {A B : Finset (Fin 4)} (hAB : Disjoint A B) (o : ObsAssign D) :
    M.Q (A ∪ B) o = M.Q A o * M.Q B o :=
  M.Q_union_of_no_cross_confounder hAB (fun u => u.elim) o

private lemma markov_Q_singleton {D : ObsDomain (Fin 4)} (M : CausalModel markovPhaseGraph D)
    (v : Fin 4) (o : ObsAssign D) :
    M.Q {v} o = M.pV v o (fun u => u.elim) := by
  unfold CausalModel.Q
  rw [Finset.sum_eq_single (fun u => u.elim)]
  · simp
  · intro f _ hf; exact absurd (funext fun u => u.elim) hf
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma markov_Q0_dep {D : ObsDomain (Fin 4)} (M : CausalModel markovPhaseGraph D)
    {o₁ o₂ : ObsAssign D} (h0 : o₁ 0 = o₂ 0) :
    M.Q ({0} : Finset (Fin 4)) o₁ = M.Q ({0} : Finset (Fin 4)) o₂ := by
  apply M.Q_depends_on_set_and_pa {0}
  · intro v hv; rw [Finset.mem_singleton.mp hv]; exact h0
  · intro v hv w hw
    rw [Finset.mem_singleton.mp hv] at hw
    fin_cases w <;> simp [markovPhaseGraph] at hw

private lemma markov_Q1_dep {D : ObsDomain (Fin 4)} (M : CausalModel markovPhaseGraph D)
    {o₁ o₂ : ObsAssign D} (h0 : o₁ 0 = o₂ 0) (h1 : o₁ 1 = o₂ 1) :
    M.Q ({1} : Finset (Fin 4)) o₁ = M.Q ({1} : Finset (Fin 4)) o₂ := by
  apply M.Q_depends_on_set_and_pa {1}
  · intro v hv; rw [Finset.mem_singleton.mp hv]; exact h1
  · intro v hv w hw
    rw [Finset.mem_singleton.mp hv] at hw
    have hw0 : w = 0 := by fin_cases w <;> simp [markovPhaseGraph] at hw ⊢
    rw [hw0]; exact h0

private lemma markov_Q2_dep {D : ObsDomain (Fin 4)} (M : CausalModel markovPhaseGraph D)
    {o₁ o₂ : ObsAssign D} (h1 : o₁ 1 = o₂ 1) (h2 : o₁ 2 = o₂ 2) :
    M.Q ({2} : Finset (Fin 4)) o₁ = M.Q ({2} : Finset (Fin 4)) o₂ := by
  apply M.Q_depends_on_set_and_pa {2}
  · intro v hv; rw [Finset.mem_singleton.mp hv]; exact h2
  · intro v hv w hw
    rw [Finset.mem_singleton.mp hv] at hw
    have hw1 : w = 1 := by fin_cases w <;> simp [markovPhaseGraph] at hw ⊢
    rw [hw1]; exact h1

private lemma markov_Q3_dep {D : ObsDomain (Fin 4)} (M : CausalModel markovPhaseGraph D)
    {o₁ o₂ : ObsAssign D} (h0 : o₁ 0 = o₂ 0) (h2 : o₁ 2 = o₂ 2) (h3 : o₁ 3 = o₂ 3) :
    M.Q ({3} : Finset (Fin 4)) o₁ = M.Q ({3} : Finset (Fin 4)) o₂ := by
  apply M.Q_depends_on_set_and_pa {3}
  · intro v hv; rw [Finset.mem_singleton.mp hv]; exact h3
  · intro v hv w hw
    rw [Finset.mem_singleton.mp hv] at hw
    have hw02 : w = 0 ∨ w = 2 := by fin_cases w <;> simp [markovPhaseGraph] at hw ⊢
    rcases hw02 with rfl | rfl
    · exact h0
    · exact h2

/-- In `markovPhaseGraph`, intervening on `W = 1` in addition to `T = 2` does not change `P_T(S)`:
    `Q({3}, {2}) = Q({3}, {1, 2})`. -/
lemma markovPhase_QXY_3_2_eq_QXY_3_12 {D : ObsDomain (Fin 4)}
    (M : CausalModel markovPhaseGraph D) (obs : ObsAssign D) :
    M.QXY ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4)) obs =
    M.QXY ({3} : Finset (Fin 4)) ({1, 2} : Finset (Fin 4)) obs := by
  have hins : ({1, 2} : Finset (Fin 4)) = insert 1 {2} := by decide
  rw [hins]
  exact QXY_add_nonanc_intervention M (by decide) (by decide) obs

/-- **Key Structural Equations in `markovPhaseGraph`** for ANY model `M` on ANY domain `D`:
    1. `P_T(S) = ∑_z pZ(z) * pS(S | T, z)`
    2. `P_W(S) = ∑_t pT(t | W) * P_T(S | do(T = t))`
    3. `P(W, T) = P(W) * pT(T | W)` where `P(W) = ∑_z pZ(z) * pW(W | z)`
    4. `P(T, S) = ∑_z pZ(z) * pS(S | T, z) * (∑_w pW(w | z) * pT(T | w))`
    5. `P_T(S) = P_{W, T}(S)` -/
lemma markovPhase_equations {D : ObsDomain (Fin 4)} (M : CausalModel markovPhaseGraph D)
    (obs : ObsAssign D) :
    (M.QXY ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4)) obs =
      ∑ z : D.Dom 0, M.Q ({0} : Finset (Fin 4)) (Function.update obs 0 z) *
                      M.Q ({3} : Finset (Fin 4)) (Function.update obs 0 z)) ∧
    (M.QXY ({3} : Finset (Fin 4)) ({1} : Finset (Fin 4)) obs =
      ∑ t : D.Dom 2, M.Q ({2} : Finset (Fin 4)) (Function.update obs 2 t) *
                      M.QXY ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4)) (Function.update obs 2 t)) ∧
    (M.QXY ({1, 2} : Finset (Fin 4)) ∅ obs =
      M.QXY ({1} : Finset (Fin 4)) ∅ obs * M.Q ({2} : Finset (Fin 4)) obs) ∧
    (M.QXY ({1} : Finset (Fin 4)) ∅ obs =
      ∑ z : D.Dom 0, M.Q ({0} : Finset (Fin 4)) (Function.update obs 0 z) *
                      M.Q ({1} : Finset (Fin 4)) (Function.update obs 0 z)) ∧
    (M.QXY ({2, 3} : Finset (Fin 4)) ∅ obs =
      ∑ z : D.Dom 0,
        M.Q ({0} : Finset (Fin 4)) (Function.update obs 0 z) *
        M.Q ({3} : Finset (Fin 4)) (Function.update obs 0 z) *
        (∑ w : D.Dom 1,
          M.Q ({1} : Finset (Fin 4)) (Function.update (Function.update obs 0 z) 1 w) *
          M.Q ({2} : Finset (Fin 4)) (Function.update obs 1 w))) ∧
    (M.QXY ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4)) obs =
      M.QXY ({3} : Finset (Fin 4)) ({1, 2} : Finset (Fin 4)) obs) := by
  have hPT : ∀ o : ObsAssign D,
      M.QXY ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4)) o =
      ∑ z : D.Dom 0, M.Q ({0} : Finset (Fin 4)) (Function.update o 0 z) *
                      M.Q ({3} : Finset (Fin 4)) (Function.update o 0 z) := by
    intro o
    rw [M.QXY_eq_sumOver_anc (by decide) o]
    have hanc : markovPhaseGraph.ancIn (Finset.univ \ {2}) ({3} : Finset (Fin 4)) = {0, 3} := by decide
    have hsd : ({0, 3} : Finset (Fin 4)) \ {3} = insert 0 ∅ := by decide
    rw [hanc, hsd, CausalModel.sumOver_insert (by simp), CausalModel.sumOver_empty]
    apply Finset.sum_congr rfl; intro z _
    have hu : ({0} : Finset (Fin 4)) ∪ {3} = {0, 3} := by decide
    rw [← hu, markov_Q_union M (by decide)]
  have hPW_marg : ∀ o : ObsAssign D,
      M.QXY ({1} : Finset (Fin 4)) ∅ o =
      ∑ z : D.Dom 0, M.Q ({0} : Finset (Fin 4)) (Function.update o 0 z) *
                      M.Q ({1} : Finset (Fin 4)) (Function.update o 0 z) := by
    intro o
    rw [M.QXY_eq_sumOver_anc (by decide) o]
    have hanc : markovPhaseGraph.ancIn (Finset.univ \ ∅) ({1} : Finset (Fin 4)) = {0, 1} := by decide
    have hsd : ({0, 1} : Finset (Fin 4)) \ {1} = insert 0 ∅ := by decide
    rw [hanc, hsd, CausalModel.sumOver_insert (by simp), CausalModel.sumOver_empty]
    apply Finset.sum_congr rfl; intro z _
    have hu : ({0} : Finset (Fin 4)) ∪ {1} = {0, 1} := by decide
    rw [← hu, markov_Q_union M (by decide)]
  refine ⟨hPT obs, ?_, ?_, hPW_marg obs, ?_, markovPhase_QXY_3_2_eq_QXY_3_12 M obs⟩
  · -- P_W(S) = ∑_t Q[{2}] * P_T(S)
    rw [M.QXY_eq_sumOver_anc (by decide) obs]
    have hanc : markovPhaseGraph.ancIn (Finset.univ \ {1}) ({3} : Finset (Fin 4)) = {0, 2, 3} := by decide
    have hsd : ({0, 2, 3} : Finset (Fin 4)) \ {3} = insert 0 (insert 2 ∅) := by decide
    rw [hanc, hsd, CausalModel.sumOver_insert (by decide), CausalModel.sumOver_insert (by simp),
      CausalModel.sumOver_empty]
    apply Finset.sum_congr rfl; intro t _
    rw [hPT (Function.update obs 2 t), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro z _
    have hu1 : ({2} : Finset (Fin 4)) ∪ {0, 3} = {0, 2, 3} := by decide
    have hu2 : ({0} : Finset (Fin 4)) ∪ {3} = {0, 3} := by decide
    rw [← hu1, markov_Q_union M (by decide), ← hu2, markov_Q_union M (by decide)]
    have h2eq : M.Q ({2} : Finset (Fin 4)) (Function.update (Function.update obs 2 t) 0 z) =
        M.Q ({2} : Finset (Fin 4)) (Function.update obs 2 t) :=
      markov_Q2_dep M (by simp) (by simp)
    rw [h2eq]
  · -- P(W, T) = P(W) * Q[{2}]
    rw [M.QXY_eq_sumOver_anc (by decide) obs, hPW_marg obs, Finset.sum_mul]
    have hanc : markovPhaseGraph.ancIn (Finset.univ \ ∅) ({1, 2} : Finset (Fin 4)) = {0, 1, 2} := by decide
    have hsd : ({0, 1, 2} : Finset (Fin 4)) \ {1, 2} = insert 0 ∅ := by decide
    rw [hanc, hsd, CausalModel.sumOver_insert (by simp), CausalModel.sumOver_empty]
    apply Finset.sum_congr rfl; intro z _
    have hu1 : ({0, 1} : Finset (Fin 4)) ∪ {2} = {0, 1, 2} := by decide
    have hu2 : ({0} : Finset (Fin 4)) ∪ {1} = {0, 1} := by decide
    rw [← hu1, markov_Q_union M (by decide), ← hu2, markov_Q_union M (by decide)]
    have h2eq : M.Q ({2} : Finset (Fin 4)) (Function.update obs 0 z) = M.Q ({2} : Finset (Fin 4)) obs :=
      markov_Q2_dep M (by simp) (by simp)
    rw [h2eq]
  · -- P(T, S) = ∑_z Q[{0}] * Q[{3}] * (∑_w Q[{1}] * Q[{2}])
    rw [M.QXY_eq_sumOver]
    have hset : Finset.univ \ (({2, 3} : Finset (Fin 4)) ∪ ∅) = insert 1 (insert 0 ∅) := by decide
    rw [Finset.sdiff_empty, hset, CausalModel.sumOver_insert (by decide),
      CausalModel.sumOver_insert (by simp), CausalModel.sumOver_empty]
    apply Finset.sum_congr rfl; intro z _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro w _
    have hu1 : ({0, 3} : Finset (Fin 4)) ∪ {1, 2} = Finset.univ := by decide
    have hu2 : ({0} : Finset (Fin 4)) ∪ {3} = {0, 3} := by decide
    have hu3 : ({1} : Finset (Fin 4)) ∪ {2} = {1, 2} := by decide
    rw [← hu1, markov_Q_union M (by decide), ← hu2, markov_Q_union M (by decide),
      ← hu3, markov_Q_union M (by decide)]
    have h0eq : M.Q ({0} : Finset (Fin 4)) (Function.update (Function.update obs 0 z) 1 w) =
        M.Q ({0} : Finset (Fin 4)) (Function.update obs 0 z) :=
      markov_Q0_dep M (by simp)
    have h3eq : M.Q ({3} : Finset (Fin 4)) (Function.update (Function.update obs 0 z) 1 w) =
        M.Q ({3} : Finset (Fin 4)) (Function.update obs 0 z) :=
      markov_Q3_dep M (by simp) (by simp) (by simp)
    have h2eq : M.Q ({2} : Finset (Fin 4)) (Function.update (Function.update obs 0 z) 1 w) =
        M.Q ({2} : Finset (Fin 4)) (Function.update obs 1 w) :=
      markov_Q2_dep M (by simp) (by simp)
    rw [h0eq, h3eq, h2eq]

/-- `M.QXY {3} {2}` depends only on `(obs 2, obs 3)` (independent of `Z = 0` and `W = 1`). -/
private lemma markov_QXY_3_2_dep {D : ObsDomain (Fin 4)} (M : CausalModel markovPhaseGraph D)
    {o₁ o₂ : ObsAssign D} (h2 : o₁ 2 = o₂ 2) (h3 : o₁ 3 = o₂ 3) :
    M.QXY ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4)) o₁ =
    M.QXY ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4)) o₂ := by
  rw [(markovPhase_equations M o₁).1, (markovPhase_equations M o₂).1]
  apply Finset.sum_congr rfl; intro z _
  rw [markov_Q0_dep M (o₂ := Function.update o₂ 0 z) (by simp),
    markov_Q3_dep M (o₂ := Function.update o₂ 0 z) (by simp) (by simp [h2]) (by simp [h3])]

/-- Helper: in `markovPhaseGraph`, `M₁` and `M₂` agreeing on `markovPhaseInputs` automatically
    agree on `Q[{2}] = P(T | W)` on ANY domain `D`. -/
lemma markovPhase_agree_Q2 {D : ObsDomain (Fin 4)}
    {M₁ M₂ : CausalModel markovPhaseGraph D}
    (hpos₂ : M₂.IsPositive)
    (heq : ∀ p ∈ markovPhaseInputs, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs) :
    ∀ o, M₁.Q ({2} : Finset (Fin 4)) o = M₂.Q ({2} : Finset (Fin 4)) o := by
  have hPW_eq : ∀ o, M₁.QXY ({1} : Finset (Fin 4)) ∅ o = M₂.QXY ({1} : Finset (Fin 4)) ∅ o := by
    intro o
    have hsum : ∀ (M : CausalModel markovPhaseGraph D),
        M.QXY ({1} : Finset (Fin 4)) ∅ o =
        ∑ t : D.Dom 2, M.QXY ({1, 2} : Finset (Fin 4)) ∅ (Function.update o 2 t) := by
      intro M
      have hs := M.sum_QXY_single (X := ∅) (Y := ({1, 2} : Finset (Fin 4))) (y₁ := 2) (by decide) (by simp) o
      have her : ({1, 2} : Finset (Fin 4)).erase 2 = {1} := by decide
      rw [her] at hs
      exact hs.symm
    rw [hsum M₁, hsum M₂]
    apply Finset.sum_congr rfl; intro t _
    exact heq ({1, 2}, ∅) (by simp [markovPhaseInputs]) _
  intro o
  have h1 := (markovPhase_equations M₁ o).2.2.1
  have h2 := (markovPhase_equations M₂ o).2.2.1
  have he := heq ({1, 2}, ∅) (by simp [markovPhaseInputs]) o
  rw [h1, h2, hPW_eq o] at he
  have hposW : M₂.QXY ({1} : Finset (Fin 4)) ∅ o ≠ 0 :=
    ne_of_gt (M₂.QXY_pos_of_isPositive hpos₂ _ _ o)
  exact mul_left_cancel₀ hposW he

/-! ### Part 2: Exact Domain-Cardinality Dichotomy & Uniform Phase Transition -/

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
  have hi2 : i2 ∈ (Finset.univ.erase i0).erase i1 :=
    Finset.mem_erase.mpr ⟨h21, Finset.mem_erase.mpr ⟨h20, Finset.mem_univ i2⟩⟩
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

/-- **Exact Domain-Cardinality Dichotomy on the Purely Markovian DAG `markovPhaseGraph`**:
    For ANY finite domain assignment `D : ObsDomain (Fin 4)`, `P_T(S) = Q({3}, {2})` is
    identifiable from `{P(T, S), P(W, T), P_W(S)}` over `𝕄⁺(markovPhaseGraph)` **if and only if**
    `|D(Z)| = 1 ∨ |D(W)| = 1 ∨ |D(T)| ≤ 2 ∨ |D(S)| = 1`! -/
theorem markovPhase_identifiable_iff_card (D : ObsDomain (Fin 4)) :
    PGIdentifiableOn markovPhaseGraph D markovPhaseInputs ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4)) ↔
    Fintype.card (D.Dom 0) = 1 ∨ Fintype.card (D.Dom 1) = 1 ∨
    Fintype.card (D.Dom 2) ≤ 2 ∨ Fintype.card (D.Dom 3) = 1 := by
  constructor
  · -- Necessity (→): contrapositive! When |Z| ≥ 2, |W| ≥ 2, |T| ≥ 3, |S| ≥ 2, construct positive M₁, M₂ on D!
    intro hid
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hdZ_ne, hdW_ne, hdT_gt, hdS_ne⟩
    have : Nonempty (D.Dom 0) := D.nonempty 0
    have : Nonempty (D.Dom 1) := D.nonempty 1
    have : Nonempty (D.Dom 2) := D.nonempty 2
    have : Nonempty (D.Dom 3) := D.nonempty 3
    set dZ := Fintype.card (D.Dom 0)
    set dW := Fintype.card (D.Dom 1)
    set dT := Fintype.card (D.Dom 2)
    set dS := Fintype.card (D.Dom 3)
    have hdZ_ge : 2 ≤ dZ := by have := Fintype.card_pos (α := D.Dom 0); omega
    have hdW_ge : 2 ≤ dW := by have := Fintype.card_pos (α := D.Dom 1); omega
    have hdT_ge : 3 ≤ dT := by omega
    have hdS_ge : 2 ≤ dS := by have := Fintype.card_pos (α := D.Dom 3); omega
    let eZ : D.Dom 0 ≃ Fin dZ := Fintype.equivFin (D.Dom 0)
    let eW : D.Dom 1 ≃ Fin dW := Fintype.equivFin (D.Dom 1)
    let eT : D.Dom 2 ≃ Fin dT := Fintype.equivFin (D.Dom 2)
    let eS : D.Dom 3 ≃ Fin dS := Fintype.equivFin (D.Dom 3)
    -- Collapse Z into a binary latent role uOf(z) ∈ Fin 2
    let uOf (z : Fin dZ) : Fin 2 := if z.val = 0 then 0 else 1
    let pZ (z : Fin dZ) : ℝ :=
      if z.val = 0 then 1 / 2 else (1 / 2) / ((dZ - 1 : ℕ) : ℝ)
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
    have hdZ1_pos : (0 : ℝ) < ((dZ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdW1_pos : (0 : ℝ) < ((dW - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdS_pos : (0 : ℝ) < (dS : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpZ_pos : ∀ z, 0 < pZ z := by
      intro z; dsimp only [pZ]; split_ifs
      · norm_num
      · exact div_pos (by norm_num) hdZ1_pos
    have hpZ_avg : ∀ g : Fin 2 → ℝ,
        ∑ z : Fin dZ, pZ z * g (uOf z) = (1 / 2) * (g 0 + g 1) := by
      intro g
      rw [sum_fin_erase_zero hdZ_ge (fun z => pZ z * g (uOf z))
        (((1 / 2) / ((dZ - 1 : ℕ) : ℝ)) * g 1)
        (fun z hz => by simp only [pZ, uOf, hz, ↓reduceIte])]
      simp only [pZ, uOf, ↓reduceIte]
      have hne : ((dZ - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hdZ1_pos
      field_simp [hne]
    have hpZ_sum : ∑ z : Fin dZ, pZ z = 1 := by
      have h := hpZ_avg (fun _ => 1)
      simp only [mul_one] at h
      linarith
    have hpW0_pos : ∀ b u, 0 < pW0 b u := by
      intro b u; cases b <;> fin_cases u <;> norm_num [pW0]
    have hpW_pos : ∀ w u, 0 < pW w u := by
      intro w u; dsimp only [pW]; split_ifs
      · exact hpW0_pos false u
      · exact div_pos (hpW0_pos true u) hdW1_pos
    have hpW_sum : ∀ u, ∑ w : Fin dW, pW w u = 1 := by
      intro u
      rw [sum_fin_erase_zero hdW_ge (fun w => pW w u) (pW0 true u / ((dW - 1 : ℕ) : ℝ))
        (fun w hw => by simp only [pW, hw, ↓reduceIte])]
      simp only [pW, ↓reduceIte]
      rw [mul_div_cancel₀ _ (ne_of_gt hdW1_pos)]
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
        simp only [pT, h3, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, ↓reduceIte]
        cases decide (w.val ≠ 0) <;> norm_num [pT_base]
      · have hgt3 : (0 : ℝ) < ((dT - 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [sum_fin_erase_three hdT_ge (fun t => pT t w) (1 / (2 * ((dT - 3 : ℕ) : ℝ)))
          (fun t ht => by
            have hnot : ¬ t.val < 3 := by omega
            simp only [pT, h3, hnot, ↓reduceIte])]
        simp only [pT, h3, show (0 : ℕ) < 3 by omega, show (1 : ℕ) < 3 by omega,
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
        (fun s h0 h1 => by simp only [pS, h0, h1, ↓reduceIte])]
      simp only [pS, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega]
      have hdS_eq : ((dS - 2 : ℕ) : ℝ) = (dS : ℝ) - 2 := by
        rw [Nat.cast_sub hdS_ge]; norm_num
      rw [hdS_eq]
      field_simp [ne_of_gt hdS_pos]; ring
    -- Build the two strictly positive Markovian models M₁ (sign = 0) and M₂ (sign = 1) on D!
    let mkM (sign : ℝ) (hs : sign = 0 ∨ sign = 1) : CausalModel markovPhaseGraph D :=
      { DomU := fun _ => Unit
        finU := fun _ => inferInstance
        decU := fun _ => inferInstance
        nonemptyU := fun _ => ⟨()⟩
        pU := fun _ _ => 1
        pU_nonneg := fun _ _ => by norm_num
        pU_sum_one := fun _ => by simp
        pV := fun v obs _ =>
          match v with
          | ⟨0, _⟩ => pZ (eZ (obs 0))
          | ⟨1, _⟩ => pW (eW (obs 1)) (uOf (eZ (obs 0)))
          | ⟨2, _⟩ => pT (eT (obs 2)) (eW (obs 1))
          | ⟨3, _⟩ => pS sign (eS (obs 3)) (eT (obs 2)) (uOf (eZ (obs 0)))
        pV_nonneg := fun v obs _ => by
          fin_cases v
          · exact le_of_lt (hpZ_pos _)
          · exact le_of_lt (hpW_pos _ _)
          · exact le_of_lt (hpT_pos _ _)
          · exact le_of_lt (hpS_pos sign hs _ _ _)
        pV_local := fun v o₁ o₂ _ _ hv hdir _ => by
          fin_cases v
          · have hv' : o₁ 0 = o₂ 0 := hv
            dsimp only; rw [hv']
          · have hv' : o₁ 1 = o₂ 1 := hv
            have h0 := hdir 0 (by simp [markovPhaseGraph])
            dsimp only; rw [hv', h0]
          · have hv' : o₁ 2 = o₂ 2 := hv
            have h1 := hdir 1 (by simp [markovPhaseGraph])
            dsimp only; rw [hv', h1]
          · have hv' : o₁ 3 = o₂ 3 := hv
            have h0 := hdir 0 (by simp [markovPhaseGraph])
            have h2 := hdir 2 (by simp [markovPhaseGraph])
            dsimp only; rw [hv', h0, h2]
        pV_sum_one := fun v obs _ => by
          fin_cases v
          · rw [show (⟨0, by omega⟩ : Fin 4) = 0 from rfl]
            rw [Fintype.sum_equiv eZ _ (fun z => pZ z)
              (fun x => by dsimp only; rw [Function.update_self])]
            exact hpZ_sum
          · rw [show (⟨1, by omega⟩ : Fin 4) = 1 from rfl]
            rw [Fintype.sum_equiv eW _ (fun w => pW w (uOf (eZ (obs 0))))
              (fun x => by
                dsimp only; rw [Function.update_self,
                  Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1)])]
            exact hpW_sum (uOf (eZ (obs 0)))
          · rw [show (⟨2, by omega⟩ : Fin 4) = 2 from rfl]
            rw [Fintype.sum_equiv eT _ (fun t => pT t (eW (obs 1)))
              (fun x => by
                dsimp only; rw [Function.update_self,
                  Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)])]
            exact hpT_sum (eW (obs 1))
          · rw [show (⟨3, by omega⟩ : Fin 4) = 3 from rfl]
            rw [Fintype.sum_equiv eS _ (fun s => pS sign s (eT (obs 2)) (uOf (eZ (obs 0))))
              (fun x => by
                dsimp only; rw [Function.update_self,
                  Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
                  Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3)])]
            exact hpS_sum sign (eT (obs 2)) (uOf (eZ (obs 0))) }
    let M₁ := mkM 0 (Or.inl rfl)
    let M₂ := mkM 1 (Or.inr rfl)
    have hpos : ∀ s hs, (mkM s hs).IsPositive := by
      intro s hs obs; unfold CausalModel.Pobs CausalModel.Q
      apply Finset.sum_pos
      · intro lat _; apply mul_pos
        · apply Finset.prod_pos; intro v _
          fin_cases v
          · exact hpZ_pos _
          · exact hpW_pos _ _
          · exact hpT_pos _ _
          · exact hpS_pos s hs _ _ _
        · apply Finset.prod_pos; intro u; exact u.elim
      · exact Finset.univ_nonempty
    -- Closed forms for singletons and P_T(S)
    have hQ0_val : ∀ s hs (o : ObsAssign D),
        (mkM s hs).Q ({0} : Finset (Fin 4)) o = pZ (eZ (o 0)) := fun s hs o =>
      markov_Q_singleton (mkM s hs) 0 o
    have hQ1_val : ∀ s hs (o : ObsAssign D),
        (mkM s hs).Q ({1} : Finset (Fin 4)) o = pW (eW (o 1)) (uOf (eZ (o 0))) := fun s hs o =>
      markov_Q_singleton (mkM s hs) 1 o
    have hQ2_val : ∀ s hs (o : ObsAssign D),
        (mkM s hs).Q ({2} : Finset (Fin 4)) o = pT (eT (o 2)) (eW (o 1)) := fun s hs o =>
      markov_Q_singleton (mkM s hs) 2 o
    have hQ3_val : ∀ s hs (o : ObsAssign D),
        (mkM s hs).Q ({3} : Finset (Fin 4)) o = pS s (eS (o 3)) (eT (o 2)) (uOf (eZ (o 0))) := fun s hs o =>
      markov_Q_singleton (mkM s hs) 3 o
    have hPT_val : ∀ s hs (o : ObsAssign D),
        (mkM s hs).QXY ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4)) o =
          (1 / 2) * (pS s (eS (o 3)) (eT (o 2)) 0 + pS s (eS (o 3)) (eT (o 2)) 1) := by
      intro s hs o
      rw [(markovPhase_equations (mkM s hs) o).1]
      simp_rw [hQ0_val s hs, hQ3_val s hs, Function.update_self,
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0)]
      rw [Fintype.sum_equiv eZ _ (fun z => pZ z * pS s (eS (o 3)) (eT (o 2)) (uOf z)) (fun _ => rfl)]
      exact hpZ_avg (fun u => pS s (eS (o 3)) (eT (o 2)) u)
    -- Verify M₁ and M₂ agree on ALL 3 inputs in markovPhaseInputs!
    have hagree : ∀ p ∈ markovPhaseInputs, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs := by
      intro p hp obs
      simp only [markovPhaseInputs, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · -- Input 1: P(T, S)
        rw [(markovPhase_equations M₁ obs).2.2.2.2.1, (markovPhase_equations M₂ obs).2.2.2.2.1]
        have hW_sum : ∀ (t : Fin dT) (u : Fin 2),
            (∑ w : Fin dW, pW w u * pT t w) =
            pW0 false u * pT t ⟨0, by omega⟩ + pW0 true u * pT t ⟨1, by omega⟩ := by
          intro t u
          have hpT_ge1 : ∀ w : Fin dW, w.val ≠ 0 → pT t w = pT t ⟨1, by omega⟩ := by
            intro w hw; dsimp only [pT]
            have h1 : decide (w.val ≠ 0) = true := decide_eq_true hw
            have h2 : decide ((1 : ℕ) ≠ 0) = true := by decide
            rw [h1, h2]
          rw [sum_fin_erase_zero hdW_ge (fun w => pW w u * pT t w)
            ((pW0 true u / ((dW - 1 : ℕ) : ℝ)) * pT t ⟨1, by omega⟩)
            (fun w hw => by rw [hpT_ge1 w hw]; simp only [pW, hw, ↓reduceIte])]
          simp only [pW, ↓reduceIte]
          have hne : ((dW - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hdW1_pos
          field_simp [hne]
        have hLHS : ∀ s hs,
            (∑ z : D.Dom 0,
              (mkM s hs).Q ({0} : Finset (Fin 4)) (Function.update obs 0 z) *
              (mkM s hs).Q ({3} : Finset (Fin 4)) (Function.update obs 0 z) *
              (∑ w : D.Dom 1,
                (mkM s hs).Q ({1} : Finset (Fin 4)) (Function.update (Function.update obs 0 z) 1 w) *
                (mkM s hs).Q ({2} : Finset (Fin 4)) (Function.update obs 1 w))) =
            (1 / 2) * ((pW0 false 0 * pT (eT (obs 2)) ⟨0, by omega⟩ +
                        pW0 true 0 * pT (eT (obs 2)) ⟨1, by omega⟩) * pS s (eS (obs 3)) (eT (obs 2)) 0 +
                       (pW0 false 1 * pT (eT (obs 2)) ⟨0, by omega⟩ +
                        pW0 true 1 * pT (eT (obs 2)) ⟨1, by omega⟩) * pS s (eS (obs 3)) (eT (obs 2)) 1) := by
          intro s hs
          simp_rw [hQ0_val s hs, hQ1_val s hs, hQ2_val s hs, hQ3_val s hs,
            Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
            Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
            Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
            Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0),
            Function.update_self]
          have hinner : ∀ z : D.Dom 0,
              (∑ w : D.Dom 1, pW (eW w) (uOf (eZ z)) * pT (eT (obs 2)) (eW w)) =
              pW0 false (uOf (eZ z)) * pT (eT (obs 2)) ⟨0, by omega⟩ +
              pW0 true (uOf (eZ z)) * pT (eT (obs 2)) ⟨1, by omega⟩ := by
            intro z
            rw [Fintype.sum_equiv eW _ (fun w => pW w (uOf (eZ z)) * pT (eT (obs 2)) w) (fun _ => rfl)]
            exact hW_sum (eT (obs 2)) (uOf (eZ z))
          simp_rw [hinner]
          rw [Fintype.sum_equiv eZ _
            (fun z => pZ z * (pS s (eS (obs 3)) (eT (obs 2)) (uOf z) *
              (pW0 false (uOf z) * pT (eT (obs 2)) ⟨0, by omega⟩ +
               pW0 true (uOf z) * pT (eT (obs 2)) ⟨1, by omega⟩)))
            (fun _ => by ring)]
          rw [hpZ_avg (fun u => pS s (eS (obs 3)) (eT (obs 2)) u *
            (pW0 false u * pT (eT (obs 2)) ⟨0, by omega⟩ +
             pW0 true u * pT (eT (obs 2)) ⟨1, by omega⟩))]
          ring
        rw [hLHS 0 (Or.inl rfl), hLHS 1 (Or.inr rfl)]
        set t := eT (obs 2)
        set sv := eS (obs 3)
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
        rw [(markovPhase_equations M₁ obs).2.2.1, (markovPhase_equations M₂ obs).2.2.1,
          (markovPhase_equations M₁ obs).2.2.2.1, (markovPhase_equations M₂ obs).2.2.2.1]
        dsimp only [M₁, M₂]
        simp_rw [hQ0_val, hQ1_val, hQ2_val]
      · -- Input 3: P_W(S)
        rw [(markovPhase_equations M₁ obs).2.1, (markovPhase_equations M₂ obs).2.1]
        dsimp only [M₁, M₂]
        simp_rw [hQ2_val, hPT_val, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
          Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2)]
        rw [Fintype.sum_equiv eT _ (fun t => pT t (eW (obs 1)) *
              ((1 / 2) * (pS 0 (eS (obs 3)) t 0 + pS 0 (eS (obs 3)) t 1))) (fun _ => rfl),
            Fintype.sum_equiv eT _ (fun t => pT t (eW (obs 1)) *
              ((1 / 2) * (pS 1 (eS (obs 3)) t 0 + pS 1 (eS (obs 3)) t 1))) (fun _ => rfl)]
        suffices hdiff0 : ∑ t : Fin dT,
            (pT t (eW (obs 1)) * ((1 / 2) * (pS 1 (eS (obs 3)) t 0 + pS 1 (eS (obs 3)) t 1)) -
             pT t (eW (obs 1)) * ((1 / 2) * (pS 0 (eS (obs 3)) t 0 + pS 0 (eS (obs 3)) t 1))) = 0 by
          rw [Finset.sum_sub_distrib] at hdiff0; linarith
        have htail0 : ∀ t : Fin dT, 3 ≤ t.val →
            pT t (eW (obs 1)) * ((1 / 2) * (pS 1 (eS (obs 3)) t 0 + pS 1 (eS (obs 3)) t 1)) -
            pT t (eW (obs 1)) * ((1 / 2) * (pS 0 (eS (obs 3)) t 0 + pS 0 (eS (obs 3)) t 1)) = 0 := by
          intro t ht
          have hΔ0 : ∀ u, Δ_base t.val u = 0 := by
            intro u; generalize t.val = tv at ht ⊢
            match tv with | 0 | 1 | 2 => omega | _ + 3 => rfl
          have hpS_eq : ∀ u, pS 1 (eS (obs 3)) t u = pS 0 (eS (obs 3)) t u := by
            intro u; dsimp only [pS]; rw [hΔ0 u]; split_ifs <;> ring
          rw [hpS_eq 0, hpS_eq 1]; ring
        rw [sum_fin_erase_three hdT_ge _ 0 htail0, mul_zero, add_zero]
        set sv := eS (obs 3)
        have hterm_eq : ∀ (k : ℕ) (hk : k < 3),
            pT ⟨k, by omega⟩ (eW (obs 1)) *
              ((1 / 2) * (pS 1 sv ⟨k, by omega⟩ 0 + pS 1 sv ⟨k, by omega⟩ 1)) -
            pT ⟨k, by omega⟩ (eW (obs 1)) *
              ((1 / 2) * (pS 0 sv ⟨k, by omega⟩ 0 + pS 0 sv ⟨k, by omega⟩ 1)) =
            ((if dT = 3 then 1 else (1 : ℝ) / 2) *
             (if sv.val = 0 then 1 else if sv.val = 1 then -1 else 0) / (2 * (dS : ℝ))) *
            (pT_base k (decide ((eW (obs 1)).val ≠ 0)) * (Δ_base k 0 + Δ_base k 1)) := by
          intro k hk
          have hpT_k : pT ⟨k, by omega⟩ (eW (obs 1)) =
              (if dT = 3 then 1 else (1 : ℝ) / 2) * pT_base k (decide ((eW (obs 1)).val ≠ 0)) := by
            dsimp only [pT]; by_cases h3 : dT = 3 <;> simp [h3, hk]
          rw [hpT_k]
          dsimp only [pS]
          split_ifs <;> ring
        rw [hterm_eq 0 (by omega), hterm_eq 1 (by omega), hterm_eq 2 (by omega)]
        have hnull : pT_base 0 (decide ((eW (obs 1)).val ≠ 0)) * (Δ_base 0 0 + Δ_base 0 1) +
            pT_base 1 (decide ((eW (obs 1)).val ≠ 0)) * (Δ_base 1 0 + Δ_base 1 1) +
            pT_base 2 (decide ((eW (obs 1)).val ≠ 0)) * (Δ_base 2 0 + Δ_base 2 1) = 0 := by
          cases decide ((eW (obs 1)).val ≠ 0) <;> norm_num [pT_base, Δ_base]
        calc _ = ((if dT = 3 then 1 else (1 : ℝ) / 2) *
              (if sv.val = 0 then 1 else if sv.val = 1 then -1 else 0) / (2 * (dS : ℝ))) *
              (pT_base 0 (decide ((eW (obs 1)).val ≠ 0)) * (Δ_base 0 0 + Δ_base 0 1) +
               pT_base 1 (decide ((eW (obs 1)).val ≠ 0)) * (Δ_base 1 0 + Δ_base 1 1) +
               pT_base 2 (decide ((eW (obs 1)).val ≠ 0)) * (Δ_base 2 0 + Δ_base 2 1)) := by ring
          _ = 0 := by rw [hnull, mul_zero]
    -- Yet M₁ and M₂ disagree on P_T(S) at obs₀ = (eZ⁻¹ 0, eW⁻¹ 0, eT⁻¹ 0, eS⁻¹ 0)!
    let obs₀ : ObsAssign D := fun v =>
      match v with
      | ⟨0, _⟩ => eZ.symm ⟨0, by omega⟩
      | ⟨1, _⟩ => eW.symm ⟨0, by omega⟩
      | ⟨2, _⟩ => eT.symm ⟨0, by omega⟩
      | ⟨3, _⟩ => eS.symm ⟨0, by omega⟩
    have hdiff := hid M₁ M₂ (hpos 0 (Or.inl rfl)) (hpos 1 (Or.inr rfl)) hagree obs₀
    rw [hPT_val 0 (Or.inl rfl) obs₀, hPT_val 1 (Or.inr rfl) obs₀] at hdiff
    norm_num [obs₀, Equiv.apply_symm_apply, pS, Δ_base] at hdiff
    field_simp [ne_of_gt hdS_pos] at hdiff
    linarith
  · -- Sufficiency (←): |Z| = 1 ∨ |W| = 1 ∨ |T| ≤ 2 ∨ |S| = 1!
    intro hcard M₁ M₂ hpos₁ hpos₂ heq obs
    have hQ2_eq := markovPhase_agree_Q2 hpos₂ heq
    -- Helper: if Q[{2}](update obs 1 w) is constant in w, recover P_T(S) from P(T, S)!
    have hfrom_const : (∀ w : D.Dom 1,
        M₁.Q ({2} : Finset (Fin 4)) (Function.update obs 1 w) = M₁.Q ({2} : Finset (Fin 4)) obs) →
        M₁.QXY ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4)) obs =
        M₂.QXY ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4)) obs := by
      intro hconst
      have hTS_eq := heq ({2, 3}, ∅) (by simp [markovPhaseInputs]) obs
      rw [(markovPhase_equations M₁ obs).2.2.2.2.1, (markovPhase_equations M₂ obs).2.2.2.2.1] at hTS_eq
      have hfac : ∀ (M : CausalModel markovPhaseGraph D),
          (∀ o, M.Q ({2} : Finset (Fin 4)) o = M₁.Q ({2} : Finset (Fin 4)) o) →
          (∑ z : D.Dom 0,
            M.Q ({0} : Finset (Fin 4)) (Function.update obs 0 z) *
            M.Q ({3} : Finset (Fin 4)) (Function.update obs 0 z) *
            (∑ w : D.Dom 1,
              M.Q ({1} : Finset (Fin 4)) (Function.update (Function.update obs 0 z) 1 w) *
              M.Q ({2} : Finset (Fin 4)) (Function.update obs 1 w))) =
          M₁.Q ({2} : Finset (Fin 4)) obs * M.QXY ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4)) obs := by
        intro M hM
        have hinner : ∀ z : D.Dom 0,
            (∑ w : D.Dom 1,
              M.Q ({1} : Finset (Fin 4)) (Function.update (Function.update obs 0 z) 1 w) *
              M.Q ({2} : Finset (Fin 4)) (Function.update obs 1 w)) =
            M₁.Q ({2} : Finset (Fin 4)) obs := by
          intro z
          have h2 : ∀ w, M.Q ({2} : Finset (Fin 4)) (Function.update obs 1 w) = M₁.Q ({2} : Finset (Fin 4)) obs :=
            fun w => (hM _).trans (hconst w)
          simp_rw [h2, ← Finset.sum_mul]
          have hs := M.sum_Q_sink (C := ({1} : Finset (Fin 4))) (w := 1) (by decide)
            (fun c hc => by have hc1 := Finset.mem_singleton.mp hc; subst hc1; simp [markovPhaseGraph])
            (Function.update obs 0 z)
          rw [Finset.erase_singleton, M.Q_empty] at hs
          rw [hs, one_mul]
        simp_rw [hinner, ← Finset.sum_mul, (markovPhase_equations M obs).1]
        ring
      rw [hfac M₁ (fun _ => rfl), hfac M₂ (fun o => (hQ2_eq o).symm)] at hTS_eq
      exact mul_left_cancel₀ (ne_of_gt (M₁.Q_pos_of_isPositive hpos₁ _ obs)) hTS_eq
    rcases hcard with hZ1 | hW1 | hT2 | hS1
    · -- |D(0)| = 1: P_T(S) = Q[{3}] = P(T, S) / P(T)
      have hQ0_one : ∀ (M : CausalModel markovPhaseGraph D) (o : ObsAssign D),
          M.Q ({0} : Finset (Fin 4)) o = 1 := by
        intro M o
        have hs := M.sum_Q_sink (C := ({0} : Finset (Fin 4))) (w := 0) (by decide)
          (fun c hc => by have hc0 := Finset.mem_singleton.mp hc; subst hc0; simp [markovPhaseGraph]) o
        rw [Finset.erase_singleton, M.Q_empty] at hs
        rw [Finset.sum_eq_single (o 0)] at hs
        · rwa [Function.update_eq_self] at hs
        · intro z _ hz; exact absurd (Fintype.card_le_one_iff.mp (le_of_eq hZ1) z (o 0)) hz
        · intro h; exact absurd (Finset.mem_univ _) h
      have hPT_eq : ∀ (M : CausalModel markovPhaseGraph D),
          M.QXY ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4)) obs = M.Q ({3} : Finset (Fin 4)) obs := by
        intro M
        rw [(markovPhase_equations M obs).1, Finset.sum_eq_single (obs 0)]
        · rw [Function.update_eq_self, hQ0_one, one_mul]
        · intro z _ hz; exact absurd (Fintype.card_le_one_iff.mp (le_of_eq hZ1) z (obs 0)) hz
        · intro h; exact absurd (Finset.mem_univ _) h
      have hTS_fac : ∀ (M : CausalModel markovPhaseGraph D) (o : ObsAssign D),
          M.QXY ({2, 3} : Finset (Fin 4)) ∅ o =
          M.Q ({3} : Finset (Fin 4)) o *
            (∑ w : D.Dom 1, M.Q ({1} : Finset (Fin 4)) (Function.update o 1 w) *
                            M.Q ({2} : Finset (Fin 4)) (Function.update o 1 w)) := by
        intro M o
        rw [(markovPhase_equations M o).2.2.2.2.1, Finset.sum_eq_single (o 0)]
        · rw [Function.update_eq_self, hQ0_one, one_mul]
        · intro z _ hz; exact absurd (Fintype.card_le_one_iff.mp (le_of_eq hZ1) z (o 0)) hz
        · intro h; exact absurd (Finset.mem_univ _) h
      have hT_marg : ∀ (M : CausalModel markovPhaseGraph D),
          (∑ s : D.Dom 3, M.QXY ({2, 3} : Finset (Fin 4)) ∅ (Function.update obs 3 s)) =
          (∑ w : D.Dom 1, M.Q ({1} : Finset (Fin 4)) (Function.update obs 1 w) *
                          M.Q ({2} : Finset (Fin 4)) (Function.update obs 1 w)) := by
        intro M
        have hstep : ∀ s : D.Dom 3,
            M.QXY ({2, 3} : Finset (Fin 4)) ∅ (Function.update obs 3 s) =
            M.Q ({3} : Finset (Fin 4)) (Function.update obs 3 s) *
              (∑ w : D.Dom 1, M.Q ({1} : Finset (Fin 4)) (Function.update obs 1 w) *
                              M.Q ({2} : Finset (Fin 4)) (Function.update obs 1 w)) := by
          intro s
          rw [hTS_fac M (Function.update obs 3 s)]
          congr 1; apply Finset.sum_congr rfl; intro w _
          rw [markov_Q1_dep M (o₂ := Function.update obs 1 w) (by simp) (by simp),
            markov_Q2_dep M (o₂ := Function.update obs 1 w) (by simp) (by simp)]
        simp_rw [hstep, ← Finset.sum_mul]
        have hs := M.sum_Q_sink (C := ({3} : Finset (Fin 4))) (w := 3) (by decide)
          (fun c hc => by have hc3 := Finset.mem_singleton.mp hc; subst hc3; simp [markovPhaseGraph]) obs
        rw [Finset.erase_singleton, M.Q_empty] at hs
        rw [hs, one_mul]
      have hT_eq :
          (∑ w : D.Dom 1, M₁.Q ({1} : Finset (Fin 4)) (Function.update obs 1 w) *
                          M₁.Q ({2} : Finset (Fin 4)) (Function.update obs 1 w)) =
          (∑ w : D.Dom 1, M₂.Q ({1} : Finset (Fin 4)) (Function.update obs 1 w) *
                          M₂.Q ({2} : Finset (Fin 4)) (Function.update obs 1 w)) := by
        rw [← hT_marg M₁, ← hT_marg M₂]
        apply Finset.sum_congr rfl; intro s _
        exact heq ({2, 3}, ∅) (by simp [markovPhaseInputs]) _
      have hT_pos : (0 : ℝ) <
          ∑ w : D.Dom 1, M₂.Q ({1} : Finset (Fin 4)) (Function.update obs 1 w) *
                          M₂.Q ({2} : Finset (Fin 4)) (Function.update obs 1 w) := by
        have : Nonempty (D.Dom 1) := D.nonempty 1
        apply Finset.sum_pos
        · intro w _
          exact mul_pos (M₂.Q_pos_of_isPositive hpos₂ _ _) (M₂.Q_pos_of_isPositive hpos₂ _ _)
        · exact Finset.univ_nonempty
      have hTS_eq := heq ({2, 3}, ∅) (by simp [markovPhaseInputs]) obs
      rw [hTS_fac M₁ obs, hTS_fac M₂ obs, hT_eq] at hTS_eq
      rw [hPT_eq M₁, hPT_eq M₂]
      exact mul_right_cancel₀ (ne_of_gt hT_pos) hTS_eq
    · -- |D(1)| = 1: Q[{2}] is constant in w!
      apply hfrom_const; intro w
      have hw : w = obs 1 := Fintype.card_le_one_iff.mp (le_of_eq hW1) w (obs 1)
      rw [hw, Function.update_eq_self]
    · -- |D(2)| ≤ 2
      have : Nonempty (D.Dom 2) := D.nonempty 2
      have hT_pos : 1 ≤ Fintype.card (D.Dom 2) := Fintype.card_pos
      rcases Nat.le_iff_lt_or_eq.mp hT2 with hT_lt | hT_eq2
      · -- |D(2)| = 1
        have hT1 : Fintype.card (D.Dom 2) = 1 := by omega
        apply hfrom_const; intro w
        have h2_one : ∀ (o : ObsAssign D), M₁.Q ({2} : Finset (Fin 4)) o = 1 := by
          intro o
          have hs := M₁.sum_Q_sink (C := ({2} : Finset (Fin 4))) (w := 2) (by decide)
            (fun c hc => by have hc2 := Finset.mem_singleton.mp hc; subst hc2; simp [markovPhaseGraph]) o
          rw [Finset.erase_singleton, M₁.Q_empty] at hs
          rw [Finset.sum_eq_single (o 2)] at hs
          · rwa [Function.update_eq_self] at hs
          · intro t _ ht; exact absurd (Fintype.card_le_one_iff.mp (le_of_eq hT1) t (o 2)) ht
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h2_one, h2_one]
      · -- |D(2)| = 2
        let eT : D.Dom 2 ≃ Bool := Fintype.equivOfCardEq (by rw [hT_eq2, Fintype.card_bool])
        let t₀ : D.Dom 2 := eT.symm false
        let t₁ : D.Dom 2 := eT.symm true
        have hsumT : ∀ f : D.Dom 2 → ℝ, ∑ t : D.Dom 2, f t = f t₀ + f t₁ := by
          intro f
          rw [Fintype.sum_equiv eT f (fun b => f (eT.symm b))
            (fun t => congr_arg f (eT.symm_apply_apply t).symm), Fintype.sum_bool, add_comm]
        have hQ2_sum : ∀ (M : CausalModel markovPhaseGraph D) (o : ObsAssign D),
            M.Q ({2} : Finset (Fin 4)) (Function.update o 2 t₀) +
            M.Q ({2} : Finset (Fin 4)) (Function.update o 2 t₁) = 1 := by
          intro M o
          have hs := M.sum_Q_sink (C := ({2} : Finset (Fin 4))) (w := 2) (by decide)
            (fun c hc => by have hc2 := Finset.mem_singleton.mp hc; subst hc2; simp [markovPhaseGraph]) o
          rw [Finset.erase_singleton, M.Q_empty, hsumT] at hs
          exact hs
        let o_w (w : D.Dom 1) : ObsAssign D := Function.update (Function.update obs 1 w) 2 t₀
        let p (w : D.Dom 1) : ℝ := M₁.Q ({2} : Finset (Fin 4)) (o_w w)
        by_cases hall : ∀ w : D.Dom 1, p w = p (obs 1)
        · -- Case 1: W ⊥ T → Q[{2}] constant in w!
          apply hfrom_const; intro w
          have ht_cases : obs 2 = t₀ ∨ obs 2 = t₁ := by
            cases hb : eT (obs 2) with
            | false => left; exact (eT.symm_apply_apply (obs 2)).symm.trans (congr_arg eT.symm hb)
            | true => right; exact (eT.symm_apply_apply (obs 2)).symm.trans (congr_arg eT.symm hb)
          rcases ht_cases with ht | ht
          · have h1 : M₁.Q ({2} : Finset (Fin 4)) (Function.update obs 1 w) = p w :=
              markov_Q2_dep M₁ (by simp [o_w]) (by simp [o_w, ht])
            have h2 : M₁.Q ({2} : Finset (Fin 4)) obs = p (obs 1) :=
              markov_Q2_dep M₁ (by simp [o_w]) (by simp [o_w, ht])
            rw [h1, h2, hall w]
          · have h1 : M₁.Q ({2} : Finset (Fin 4)) (Function.update obs 1 w) = 1 - p w := by
              have hs := hQ2_sum M₁ (Function.update obs 1 w)
              have heq_t : Function.update (Function.update obs 1 w) 2 t₁ = Function.update obs 1 w := by
                funext v; by_cases hv : v = 2
                · subst hv; simp [ht]
                · simp [Function.update_of_ne hv]
              rw [heq_t] at hs; linarith
            have h2 : M₁.Q ({2} : Finset (Fin 4)) obs = 1 - p (obs 1) := by
              have hs := hQ2_sum M₁ obs
              have heq_t : Function.update obs 2 t₁ = obs := by
                funext v; by_cases hv : v = 2
                · subst hv; simp [ht]
                · simp [Function.update_of_ne hv]
              have heq_0 : Function.update obs 2 t₀ = o_w (obs 1) := by
                funext v; by_cases hv : v = 2
                · subst hv; simp [o_w]
                · by_cases hv1 : v = 1
                  · subst hv1; simp [o_w]
                  · simp [o_w, Function.update_of_ne hv, Function.update_of_ne hv1]
              rw [heq_t, heq_0] at hs; linarith
            rw [h1, h2, hall w]
        · -- Case 2: ∃ w₁, p w₁ ≠ p (obs 1) → 2×2 invertible system from P_W(S)!
          push Not at hall
          rcases hall with ⟨w₁, hne_p⟩
          let a₁ := M₁.QXY ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4)) (Function.update obs 2 t₀)
          let b₁ := M₁.QXY ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4)) (Function.update obs 2 t₁)
          let a₂ := M₂.QXY ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4)) (Function.update obs 2 t₀)
          let b₂ := M₂.QXY ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4)) (Function.update obs 2 t₁)
          have hsys : ∀ w : D.Dom 1,
              p w * a₁ + (1 - p w) * b₁ = p w * a₂ + (1 - p w) * b₂ := by
            intro w
            have he := heq ({3}, {1}) (by simp [markovPhaseInputs]) (Function.update obs 1 w)
            rw [(markovPhase_equations M₁ _).2.1, (markovPhase_equations M₂ _).2.1, hsumT, hsumT] at he
            have hq2_0 : ∀ (M : CausalModel markovPhaseGraph D),
                M.Q ({2} : Finset (Fin 4)) (Function.update (Function.update obs 1 w) 2 t₀) =
                M.Q ({2} : Finset (Fin 4)) (o_w w) := fun _ => rfl
            have hq2_1 : ∀ (M : CausalModel markovPhaseGraph D),
                M.Q ({2} : Finset (Fin 4)) (Function.update (Function.update obs 1 w) 2 t₁) =
                1 - M.Q ({2} : Finset (Fin 4)) (o_w w) := by
              intro M; linarith [hQ2_sum M (Function.update obs 1 w)]
            have hpt_0 : ∀ (M : CausalModel markovPhaseGraph D),
                M.QXY ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4))
                  (Function.update (Function.update obs 1 w) 2 t₀) =
                M.QXY ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4)) (Function.update obs 2 t₀) := fun M =>
              markov_QXY_3_2_dep M (by simp) (by simp)
            have hpt_1 : ∀ (M : CausalModel markovPhaseGraph D),
                M.QXY ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4))
                  (Function.update (Function.update obs 1 w) 2 t₁) =
                M.QXY ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4)) (Function.update obs 2 t₁) := fun M =>
              markov_QXY_3_2_dep M (by simp) (by simp)
            rw [hq2_0 M₁, hq2_1 M₁, hq2_0 M₂, hq2_1 M₂, hpt_0 M₁, hpt_1 M₁, hpt_0 M₂, hpt_1 M₂,
              ← hQ2_eq (o_w w)] at he
            exact he
          have h0 := hsys (obs 1)
          have h1 := hsys w₁
          have hdet_a : (p w₁ - p (obs 1)) * (a₁ - a₂) = 0 := by
            calc (p w₁ - p (obs 1)) * (a₁ - a₂)
                = (1 - p (obs 1)) * ((p w₁ * a₁ + (1 - p w₁) * b₁) - (p w₁ * a₂ + (1 - p w₁) * b₂)) -
                  (1 - p w₁) * ((p (obs 1) * a₁ + (1 - p (obs 1)) * b₁) -
                                (p (obs 1) * a₂ + (1 - p (obs 1)) * b₂)) := by ring
              _ = 0 := by rw [h1, h0]; ring
          have hdet_b : (p w₁ - p (obs 1)) * (b₁ - b₂) = 0 := by
            calc (p w₁ - p (obs 1)) * (b₁ - b₂)
                = p w₁ * ((p (obs 1) * a₁ + (1 - p (obs 1)) * b₁) -
                          (p (obs 1) * a₂ + (1 - p (obs 1)) * b₂)) -
                  p (obs 1) * ((p w₁ * a₁ + (1 - p w₁) * b₁) -
                               (p w₁ * a₂ + (1 - p w₁) * b₂)) := by ring
              _ = 0 := by rw [h1, h0]; ring
          have hne : p w₁ - p (obs 1) ≠ 0 := sub_ne_zero.mpr hne_p
          have ha : a₁ = a₂ := sub_eq_zero.mp ((mul_eq_zero.mp hdet_a).resolve_left hne)
          have hb : b₁ = b₂ := sub_eq_zero.mp ((mul_eq_zero.mp hdet_b).resolve_left hne)
          have ht_cases : obs 2 = t₀ ∨ obs 2 = t₁ := by
            cases hb' : eT (obs 2) with
            | false => left; exact (eT.symm_apply_apply (obs 2)).symm.trans (congr_arg eT.symm hb')
            | true => right; exact (eT.symm_apply_apply (obs 2)).symm.trans (congr_arg eT.symm hb')
          rcases ht_cases with ht | ht
          · have hupd : Function.update obs 2 t₀ = obs := by
              funext v; by_cases hv : v = 2
              · subst hv; simp [ht]
              · simp [Function.update_of_ne hv]
            dsimp only [a₁, a₂] at ha; rwa [hupd] at ha
          · have hupd : Function.update obs 2 t₁ = obs := by
              funext v; by_cases hv : v = 2
              · subst hv; simp [ht]
              · simp [Function.update_of_ne hv]
            dsimp only [b₁, b₂] at hb; rwa [hupd] at hb
    · -- |D(3)| = 1: P_T(S) = 1 identically
      have hPT_one : ∀ (M : CausalModel markovPhaseGraph D),
          M.QXY ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4)) obs = 1 := by
        intro M
        have h3_one : ∀ o : ObsAssign D, M.Q ({3} : Finset (Fin 4)) o = 1 := by
          intro o
          have hs := M.sum_Q_sink (C := ({3} : Finset (Fin 4))) (w := 3) (by decide)
            (fun c hc => by have hc3 := Finset.mem_singleton.mp hc; subst hc3; simp [markovPhaseGraph]) o
          rw [Finset.erase_singleton, M.Q_empty] at hs
          rw [Finset.sum_eq_single (o 3)] at hs
          · rwa [Function.update_eq_self] at hs
          · intro s _ hs'; exact absurd (Fintype.card_le_one_iff.mp (le_of_eq hS1) s (o 3)) hs'
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [(markovPhase_equations M obs).1]
        simp_rw [h3_one, mul_one]
        have hs := M.sum_Q_sink (C := ({0} : Finset (Fin 4))) (w := 0) (by decide)
          (fun c hc => by have hc0 := Finset.mem_singleton.mp hc; subst hc0; simp [markovPhaseGraph]) obs
        rwa [Finset.erase_singleton, M.Q_empty] at hs
      rw [hPT_one M₁, hPT_one M₂]

/-- **Corollary (Uniform-Domain Binary-vs-Ternary Phase Transition on a Purely Markovian DAG)**:
    Even when EVERY variable has the exact same cardinality `k + 1` (`uniformFinDom (Fin 4) k`)
    and there are ZERO hidden confounders (`U = Empty`), `P_T(S) = Q({3}, {2})` is identifiable
    from `markovPhaseInputs` over `𝕄⁺(markovPhaseGraph)` iff `k + 1 ≤ 2`! -/
theorem markovPhase_uniform_domain_transition (k : ℕ) :
    PGIdentifiableOn markovPhaseGraph (uniformFinDom (Fin 4) k) markovPhaseInputs
      ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4)) ↔ k + 1 ≤ 2 := by
  rw [markovPhase_identifiable_iff_card]
  simp only [uniformFinDom, Fintype.card_fin]
  omega

/-- **Formal Refutation of Purely Graphical Completeness on Fixed Domains (Purely Markovian DAGs)**:
    No purely graphical criterion `F(G, 𝒟, X, Y)` — even restricted to purely Markovian DAGs
    with ZERO hidden confounders (`U = Empty`) and non-degenerate domains `|D(v)| ≥ 2` —
    can be sound and complete for fixed-domain partial-scope identifiability! -/
theorem no_graphical_criterion_markovian_fixed_domains :
    ¬ ∃ F : ∀ {V : Type} [Fintype V] [DecidableEq V],
              SemiMarkovianGraph V Empty →
              Finset (Finset V × Finset V) →
              Finset V → Finset V → Prop,
      ∀ {V : Type} [Fintype V] [DecidableEq V]
        (G : SemiMarkovianGraph V Empty) (D : ObsDomain V)
        (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V),
        (∀ v, 2 ≤ Fintype.card (D.Dom v)) →
        (PGIdentifiableOn G D 𝒟 X Y ↔ F G 𝒟 X Y) := by
  rintro ⟨F, hF⟩
  have h2 := (hF markovPhaseGraph (uniformFinDom (Fin 4) 1) markovPhaseInputs {3} {2}
    (fun _ => by simp [uniformFinDom])).mp
    ((markovPhase_uniform_domain_transition 1).mpr (by omega))
  have h3 := (hF markovPhaseGraph (uniformFinDom (Fin 4) 2) markovPhaseInputs {3} {2}
    (fun _ => by simp [uniformFinDom])).mpr h2
  have h3_false := (markovPhase_uniform_domain_transition 2).mp h3
  omega

/-! ### Part 3: Strict Separation of Everywhere (`𝕄⁺`) vs. Generic Identifiability -/

/-- **Generic Recovery via Left-Invertibility on `markovPhaseGraph`**:
    For ANY finite domain `D` (including `Fin 3`, where everywhere-identifiability fails!),
    whenever `M₁`'s transition matrix `P(T | W)` admits a left inverse `L`, any positive `M₂`
    matching `M₁` on `markovPhaseInputs` MUST agree with `M₁` on `P_T(S) = Q({3}, {2})`! -/
theorem markovPhase_generic_identifiable_of_left_inv {D : ObsDomain (Fin 4)}
    {M₁ M₂ : CausalModel markovPhaseGraph D}
    (_hpos₁ : M₁.IsPositive) (hpos₂ : M₂.IsPositive)
    (heq : ∀ p ∈ markovPhaseInputs, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs)
    (obs : ObsAssign D)
    (L : D.Dom 1 → ℝ)
    (hL : ∀ t : D.Dom 2,
      ∑ w : D.Dom 1, L w * M₁.Q ({2} : Finset (Fin 4)) (Function.update (Function.update obs 1 w) 2 t) =
      if t = obs 2 then 1 else 0) :
    M₁.QXY ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4)) obs =
    M₂.QXY ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4)) obs := by
  have hQ2_eq := markovPhase_agree_Q2 hpos₂ heq
  have hsum_eq : ∀ (M : CausalModel markovPhaseGraph D),
      (∀ o, M.Q ({2} : Finset (Fin 4)) o = M₁.Q ({2} : Finset (Fin 4)) o) →
      (∑ w : D.Dom 1, L w * M.QXY ({3} : Finset (Fin 4)) ({1} : Finset (Fin 4)) (Function.update obs 1 w)) =
      M.QXY ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4)) obs := by
    intro M hM2
    have h1 : ∀ w : D.Dom 1,
        L w * M.QXY ({3} : Finset (Fin 4)) ({1} : Finset (Fin 4)) (Function.update obs 1 w) =
        ∑ t : D.Dom 2,
          (L w * M₁.Q ({2} : Finset (Fin 4)) (Function.update (Function.update obs 1 w) 2 t)) *
          M.QXY ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4)) (Function.update obs 2 t) := by
      intro w
      rw [(markovPhase_equations M (Function.update obs 1 w)).2.1, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro t _
      rw [hM2, markov_QXY_3_2_dep M (o₂ := Function.update obs 2 t) (by simp) (by simp), mul_assoc]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ t : D.Dom 2,
        (∑ w : D.Dom 1,
          (L w * M₁.Q ({2} : Finset (Fin 4)) (Function.update (Function.update obs 1 w) 2 t)) *
          M.QXY ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4)) (Function.update obs 2 t)) =
        (if t = obs 2 then 1 else 0) *
          M.QXY ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4)) (Function.update obs 2 t) := by
      intro t; rw [← Finset.sum_mul, hL t]
    simp_rw [h2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, Function.update_eq_self]
  have h_all :
      (∑ w : D.Dom 1, L w * M₁.QXY ({3} : Finset (Fin 4)) ({1} : Finset (Fin 4)) (Function.update obs 1 w)) =
      (∑ w : D.Dom 1, L w * M₂.QXY ({3} : Finset (Fin 4)) ({1} : Finset (Fin 4)) (Function.update obs 1 w)) := by
    apply Finset.sum_congr rfl; intro w _
    rw [heq ({3}, {1}) (by simp [markovPhaseInputs]) _]
  rw [hsum_eq M₁ (fun _ => rfl), hsum_eq M₂ (fun o => (hQ2_eq o).symm)] at h_all
  exact h_all

/-- **Explicit Ternary Separation on a Purely Markovian DAG (`uniformFinDom (Fin 4) 2`, i.e., `|Z| = |W| = |T| = |S| = 3`)**:
    1. Everywhere-`𝕄⁺` identifiability (`PGIdentifiableOn`) FAILS on `Fin 3`,
    2. YET there exists a strictly positive ternary Markovian model `M₁` on `markovPhaseGraph` whose
       `P_T(S) = Q({3}, {2})` IS uniquely determined by `markovPhaseInputs` across ALL positive
       ternary models `M₂`! -/
theorem markovPhase_ternary_everywhere_vs_generic :
    ¬ PGIdentifiableOn markovPhaseGraph (uniformFinDom (Fin 4) 2) markovPhaseInputs
        ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4)) ∧
    ∃ M₁ : CausalModel markovPhaseGraph (uniformFinDom (Fin 4) 2),
      M₁.IsPositive ∧
      ∀ M₂ : CausalModel markovPhaseGraph (uniformFinDom (Fin 4) 2),
        M₂.IsPositive →
        (∀ p ∈ markovPhaseInputs, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs) →
        ∀ obs, M₁.QXY ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4)) obs =
               M₂.QXY ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4)) obs := by
  refine ⟨by rw [markovPhase_uniform_domain_transition]; omega, ?_⟩
  let D := uniformFinDom (Fin 4) 2
  let M₁ : CausalModel markovPhaseGraph D :=
    { DomU := fun _ => Unit, finU := fun _ => inferInstance, decU := fun _ => inferInstance,
      nonemptyU := fun _ => ⟨()⟩
      pU := fun _ _ => 1, pU_nonneg := fun _ _ => by norm_num, pU_sum_one := fun _ => by simp
      pV := fun v obs _ =>
        match v with
        | ⟨0, _⟩ => 1 / 3
        | ⟨1, _⟩ => 1 / 3
        | ⟨2, _⟩ => if obs 2 = obs 1 then (1 : ℝ) / 2 else 1 / 4
        | ⟨3, _⟩ => 1 / 3
      pV_nonneg := fun v obs _ => by fin_cases v <;> dsimp only <;> (try split_ifs) <;> norm_num
      pV_local := fun v o₁ o₂ _ _ hv hdir _ => by
        fin_cases v
        · rfl
        · rfl
        · have hv' : o₁ 2 = o₂ 2 := hv
          have h1 := hdir 1 (by simp [markovPhaseGraph]); dsimp only; rw [hv', h1]
        · rfl
      pV_sum_one := fun v obs _ => by
        fin_cases v
        · dsimp only [D, uniformFinDom]; rw [Fin.sum_univ_three]; norm_num
        · dsimp only [D, uniformFinDom]; rw [Fin.sum_univ_three]; norm_num
        · rw [show (⟨2, by omega⟩ : Fin 4) = 2 from rfl]
          dsimp only [D, uniformFinDom]
          rw [Fin.sum_univ_three]
          simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)]
          generalize obs 1 = w; fin_cases w <;> simp <;> norm_num
        · dsimp only [D, uniformFinDom]; rw [Fin.sum_univ_three]; norm_num }
  have hpos₁ : M₁.IsPositive := by
    intro obs; unfold CausalModel.Pobs CausalModel.Q
    apply Finset.sum_pos
    · intro lat _; apply mul_pos
      · apply Finset.prod_pos; intro v _
        fin_cases v <;> dsimp only [M₁] <;> (try split_ifs) <;> norm_num
      · apply Finset.prod_pos; intro u; exact u.elim
    · exact Finset.univ_nonempty
  refine ⟨M₁, hpos₁, fun M₂ hpos₂ heq obs => ?_⟩
  -- Explicit exact inverse of the 3×3 matrix [[1/2, 1/4, 1/4], [1/4, 1/2, 1/4], [1/4, 1/4, 1/2]]:
  -- L(w) = 3 if w = obs 2 else -1!
  apply markovPhase_generic_identifiable_of_left_inv hpos₁ hpos₂ heq obs
    (fun w => if w = obs 2 then (3 : ℝ) else -1)
  intro t
  have hQ2 : ∀ o, M₁.Q ({2} : Finset (Fin 4)) o = if o 2 = o 1 then (1 : ℝ) / 2 else 1 / 4 :=
    fun o => markov_Q_singleton M₁ 2 o
  simp_rw [hQ2, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
    Function.update_self]
  dsimp only [D, uniformFinDom]
  rw [Fin.sum_univ_three]
  generalize obs 2 = t₀
  fin_cases t <;> fin_cases t₀ <;>
    simp only [Fin.ext_iff, show (0 : Fin 3).val = 0 from rfl, show (1 : Fin 3).val = 1 from rfl,
      show (2 : Fin 3).val = 2 from rfl] <;> norm_num

end MarkovianPartialScope
end Causality
