import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Set.Infinite

/-!
# Algebraic Primitives for Single-Input σ = 1 Completeness

This module provides completely elementary, zero-sorry polynomial primitives:

1. **`mvPolynomial_exists_eval_ne_zero_box` (Lemma A2):**
   Any nonzero multivariate polynomial `p : MvPolynomial (Fin m) ℝ` is nonzero at some point
   inside any nonempty open box `∏ i, (a i, b i)`.

2. **`exists_separating_points_span` (Gaussian Elimination Separation):**
   For any `n` families `g : Fin n → K → MvPolynomial (Fin m) ℝ`, there exist `n` points
   `pts : Fin n → Fin m → ℝ` in any nonempty open box such that any `ℝ`-linear combination of
   `g` vanishing at all `(pts i, k)` vanishes identically as a polynomial for all `k : K`.

3. **`poly_mem_span_of_eval_mem_span_pi` & `poly_mem_span_of_eval_mem_span` (Lemma A1):**
   Vector-valued and scalar Evaluation-to-Polynomial Span Lemmas.

4. **`eq_zero_of_span_vanish_box` (Obstruction-(O1) Vanishing Corollary).**
-/

open scoped BigOperators

namespace Causality
namespace TCPolyEvalSpan

/-- A point `x : Fin m → ℝ` lies in the open box `∏ i, (a i, b i)`. -/
def InBox {m : ℕ} (a b x : Fin m → ℝ) : Prop :=
  ∀ i : Fin m, a i < x i ∧ x i < b i

/-- Every nonempty open box contains its midpoint. -/
lemma midpoint_inBox {m : ℕ} {a b : Fin m → ℝ} (hab : ∀ i, a i < b i) :
    InBox a b (fun i => (a i + b i) / 2) := by
  intro i
  have h := hab i
  constructor <;> linarith

lemma eval_smul_real {m : ℕ} (x : Fin m → ℝ) (r : ℝ) (p : MvPolynomial (Fin m) ℝ) :
    MvPolynomial.eval x (r • p) = r * MvPolynomial.eval x p := by
  rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]

/-- **Lemma A2 (Polynomial Non-Vanishing on an Open Box):**
Any nonzero polynomial `p : MvPolynomial (Fin m) ℝ` is nonzero at some point in `∏ i, (a i, b i)`. -/
theorem mvPolynomial_exists_eval_ne_zero_box :
    ∀ {m : ℕ} (a b : Fin m → ℝ), (∀ i, a i < b i) →
      ∀ (p : MvPolynomial (Fin m) ℝ), p ≠ 0 →
      ∃ x : Fin m → ℝ, InBox a b x ∧ MvPolynomial.eval x p ≠ 0
  | 0, a, b, _, p, hp => by
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    intro hev
    apply hp
    have hconst : ∀ q : MvPolynomial (Fin 0) ℝ, q = MvPolynomial.C (MvPolynomial.eval Fin.elim0 q) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ ih₁ ih₂ =>
        rw [map_add, map_add, ← ih₁, ← ih₂]
      | mul_X _ i _ => exact i.elim0
    rw [hconst p, hev, map_zero]
  | m + 1, a, b, hab, p, hp => by
    let e := MvPolynomial.finSuccEquiv ℝ m
    let q : Polynomial (MvPolynomial (Fin m) ℝ) := e p
    have hq0 : q ≠ 0 := by
      intro h; apply hp; exact e.injective (by simp [q, h])
    have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
    obtain ⟨x', hx'box, hx'ne⟩ :=
      mvPolynomial_exists_eval_ne_zero_box (a ∘ Fin.succ) (b ∘ Fin.succ)
        (fun i => hab i.succ) q.leadingCoeff hlc
    let evx' : MvPolynomial (Fin m) ℝ →+* ℝ := MvPolynomial.eval x'
    let r : Polynomial ℝ := q.map evx'
    have hr0 : r ≠ 0 := by
      intro hr
      have hc : r.coeff q.natDegree = 0 := by rw [hr]; simp
      rw [Polynomial.coeff_map] at hc
      exact hx'ne hc
    have hinf : (Set.Ioo (a 0) (b 0)).Infinite := Set.Ioo_infinite (hab 0)
    have hfin : (r.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
    obtain ⟨t, htIoo, htNotRoot⟩ := (hinf.sdiff hfin).nonempty
    have hrt : r.eval t ≠ 0 := by
      intro h0
      apply htNotRoot
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hr0, Polynomial.IsRoot]
      exact h0
    refine ⟨Fin.cons t x', ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact htIoo
      · intro j; exact hx'box j
    · have heval : MvPolynomial.eval (Fin.cons t x') p = r.eval t := by
        have h := MvPolynomial.eval_eq_eval_mv_eval' x' t p
        simpa [r, q, e, evx', Polynomial.eval_map] using h
      rw [heval]
      exact hrt

/-- **Gaussian-Elimination Separating Points:**
For any `n` families `g : Fin n → K → MvPolynomial (Fin m) ℝ` and any nonempty open box,
there exist `n` points `pts : Fin n → Fin m → ℝ` in the box such that any linear combination
`∑ j, c j • g j k` vanishing on all `(pts i, k)` vanishes identically as a polynomial! -/
theorem exists_separating_points_span {m : ℕ} {K : Type*} (a b : Fin m → ℝ)
    (hab : ∀ i, a i < b i) :
    ∀ (n : ℕ) (g : Fin n → K → MvPolynomial (Fin m) ℝ),
      ∃ pts : Fin n → Fin m → ℝ, (∀ i, InBox a b (pts i)) ∧
        ∀ (c : Fin n → ℝ),
          (∀ (i : Fin n) (k : K), ∑ j : Fin n, c j * MvPolynomial.eval (pts i) (g j k) = 0) →
          ∀ k : K, ∑ j : Fin n, c j • g j k = 0
  | 0, _ => ⟨Fin.elim0, fun i => i.elim0, fun _ _ _ => by simp⟩
  | n + 1, g => by
    by_cases h0 : ∀ k : K, g 0 k = 0
    · obtain ⟨pts', hpts'box, hsep'⟩ :=
        exists_separating_points_span a b hab n (fun j => g j.succ)
      refine ⟨Fin.cons (fun t => (a t + b t) / 2) pts', ?_, ?_⟩
      · intro i; exact Fin.cases (midpoint_inBox hab) hpts'box i
      · intro c hvan k
        rw [Fin.sum_univ_succ, h0 k, smul_zero, zero_add]
        apply hsep' (fun j => c j.succ)
        intro i k'
        have hi := hvan i.succ k'
        rw [Fin.sum_univ_succ, h0 k', map_zero, mul_zero, zero_add] at hi
        simpa [Fin.cons_succ] using hi
    · push Not at h0
      obtain ⟨k₀, hk₀ne⟩ := h0
      obtain ⟨x₀, hx₀box, hx₀ne⟩ := mvPolynomial_exists_eval_ne_zero_box a b hab (g 0 k₀) hk₀ne
      let lam : ℝ := MvPolynomial.eval x₀ (g 0 k₀)
      let coeff : Fin n → ℝ := fun j => MvPolynomial.eval x₀ (g j.succ k₀) / lam
      let g' : Fin n → K → MvPolynomial (Fin m) ℝ :=
        fun j k => g j.succ k - coeff j • g 0 k
      obtain ⟨pts', hpts'box, hsep'⟩ := exists_separating_points_span a b hab n g'
      refine ⟨Fin.cons x₀ pts', ?_, ?_⟩
      · intro i; exact Fin.cases hx₀box hpts'box i
      · intro c hvan k
        -- Solve for `c 0` from `i = 0, k = k₀`!
        have hc0_eq : c 0 * lam + ∑ j : Fin n, c j.succ * MvPolynomial.eval x₀ (g j.succ k₀) = 0 := by
          have h := hvan 0 k₀
          rw [Fin.sum_univ_succ] at h
          simpa [Fin.cons_zero, lam] using h
        have hc0 : c 0 = - ∑ j : Fin n, c j.succ * coeff j := by
          have h1 : c 0 * lam = -(∑ j : Fin n, c j.succ * MvPolynomial.eval x₀ (g j.succ k₀)) := by
            linarith
          have h2 : ∑ j : Fin n, c j.succ * coeff j =
              (∑ j : Fin n, c j.succ * MvPolynomial.eval x₀ (g j.succ k₀)) / lam := by
            rw [div_eq_mul_inv, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro j _; dsimp only [coeff]; ring
          rw [h2, ← neg_div]
          exact eq_div_of_mul_eq hx₀ne h1
        -- Rewrite `∑ j : Fin (n+1), c j • g j k = ∑ j : Fin n, c j.succ • g' j k`!
        have hrew : ∀ k' : K, ∑ j : Fin (n + 1), c j • g j k' =
            ∑ j : Fin n, c j.succ • g' j k' := by
          intro k'
          rw [Fin.sum_univ_succ, hc0]
          simp only [g', smul_sub, Finset.sum_sub_distrib, smul_smul, neg_smul,
            Finset.sum_smul]
          abel
        rw [hrew k]
        apply hsep' (fun j => c j.succ)
        intro i k'
        have hi := hvan i.succ k'
        have hev : MvPolynomial.eval (pts' i) (∑ j : Fin (n + 1), c j • g j k') = 0 := by
          simp only [map_sum, eval_smul_real]
          simpa [Fin.cons_succ] using hi
        rw [hrew k', map_sum] at hev
        simpa only [eval_smul_real] using hev

/-- **Vector-Valued Lemma A1 (Evaluation-to-Polynomial Span Lemma):**
If for every tuple of `R + 1` points `c` in a nonempty open box `∏ i, (a i, b i)` there exist
scalars `α : Fin R → ℝ` with `eval (c i) (g k) = ∑ j, α j * eval (c i) (f j k)` for all `i` and
`k`, then there exist **fixed** scalars `α : Fin R → ℝ` such that `∀ k, g k = ∑ j, α j • f j k`
formally in `MvPolynomial (Fin m) ℝ`. -/
theorem poly_mem_span_of_eval_mem_span_pi {m R : ℕ} {K : Type*} (a b : Fin m → ℝ)
    (hab : ∀ i, a i < b i) (f : Fin R → K → MvPolynomial (Fin m) ℝ)
    (g : K → MvPolynomial (Fin m) ℝ)
    (heval : ∀ c : Fin (R + 1) → Fin m → ℝ, (∀ i, InBox a b (c i)) →
      ∃ α : Fin R → ℝ, ∀ (i : Fin (R + 1)) (k : K),
        MvPolynomial.eval (c i) (g k) = ∑ j : Fin R, α j * MvPolynomial.eval (c i) (f j k)) :
    ∃ α : Fin R → ℝ, ∀ k : K, g k = ∑ j : Fin R, α j • f j k := by
  let gens : Fin (R + 1) → K → MvPolynomial (Fin m) ℝ := Fin.cons g f
  obtain ⟨pts, hpts_box, hsep⟩ := exists_separating_points_span a b hab (R + 1) gens
  obtain ⟨α, hα⟩ := heval pts hpts_box
  refine ⟨α, fun k => ?_⟩
  let c : Fin (R + 1) → ℝ := Fin.cons (α := fun _ => ℝ) (1 : ℝ) (fun j => -α j)
  have hzero := hsep c (fun i k' => by
    rw [Fin.sum_univ_succ]
    simp only [c, gens, Fin.cons_zero, Fin.cons_succ, one_mul, neg_mul, Finset.sum_neg_distrib]
    linarith [hα i k']) k
  rw [Fin.sum_univ_succ] at hzero
  simp only [c, gens, Fin.cons_zero, Fin.cons_succ, one_smul, neg_smul,
    Finset.sum_neg_distrib] at hzero
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hzero)

/-- **Scalar Lemma A1 (Evaluation-to-Polynomial Span Lemma):** -/
theorem poly_mem_span_of_eval_mem_span {m R : ℕ} (a b : Fin m → ℝ) (hab : ∀ i, a i < b i)
    (f : Fin R → MvPolynomial (Fin m) ℝ) (g : MvPolynomial (Fin m) ℝ)
    (heval : ∀ c : Fin (R + 1) → Fin m → ℝ, (∀ k, InBox a b (c k)) →
      ∃ α : Fin R → ℝ, ∀ k : Fin (R + 1),
        MvPolynomial.eval (c k) g = ∑ j : Fin R, α j * MvPolynomial.eval (c k) (f j)) :
    ∃ α : Fin R → ℝ, g = ∑ j : Fin R, α j • f j := by
  obtain ⟨α, hα⟩ := poly_mem_span_of_eval_mem_span_pi (K := Unit) a b hab
    (fun j _ => f j) (fun _ => g) (fun c hc => by
      obtain ⟨α, h⟩ := heval c hc
      exact ⟨α, fun i _ => h i⟩)
  exact ⟨α, hα ()⟩

/-- **Obstruction-(O1) Vanishing Corollary:** If for every `R` points `c` in a nonempty open box
there exists `α : Fin R → ℝ` such that `∑ j, α j * eval (c i) (f j) = 0` for all `i : Fin R`
AND `val = ∑ j, α j * eval s₀ (f j)` at a fixed point `s₀`, then `val = 0`! -/
theorem eq_zero_of_span_vanish_box {m R : ℕ} (a b : Fin m → ℝ) (hab : ∀ i, a i < b i)
    (f : Fin R → MvPolynomial (Fin m) ℝ) (s₀ : Fin m → ℝ) (val : ℝ)
    (hvan : ∀ c : Fin R → Fin m → ℝ, (∀ i, InBox a b (c i)) →
      ∃ α : Fin R → ℝ,
        (∀ i : Fin R, ∑ j : Fin R, α j * MvPolynomial.eval (c i) (f j) = 0) ∧
        val = ∑ j : Fin R, α j * MvPolynomial.eval s₀ (f j)) :
    val = 0 := by
  obtain ⟨pts, hpts_box, hsep⟩ :=
    exists_separating_points_span (K := Unit) a b hab R (fun j _ => f j)
  obtain ⟨α, hα0, hval⟩ := hvan pts hpts_box
  have hpoly0 : ∑ j : Fin R, α j • f j = 0 := hsep α (fun i _ => hα0 i) ()
  rw [hval]
  have hev0 : MvPolynomial.eval s₀ (∑ j : Fin R, α j • f j) = 0 := by rw [hpoly0, map_zero]
  simpa only [map_sum, eval_smul_real] using hev0

end TCPolyEvalSpan
end Causality
