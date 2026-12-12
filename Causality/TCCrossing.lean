import Causality.TCRowSpan

/-!
# Vector-valued evaluation separation (the crossing step at σ = 1)

In the σ = 1 sink setting with a growing parent `p₁` whose status varies across atoms (crossing
patterns), the slice-supported rows of the atoms that keep `p₁` open are eliminated value by value:
`g(i, ·) = Σ_l z_{i,l} κ_l(c(i))`, where `κ(c)` is a basis of the orthogonal complement of the slice
rows at column point `c`. The remaining constraints and the target become *vector-valued*
evaluations `Σ_i ⟨z_i, ρ_r(c(i))⟩`, `Σ_i ⟨z_i, τ(c(i))⟩` (research/q5_identity_completeness.md §10).

* `exists_finset_not_mem_span_vec`: if `τ ∉ span{ρ_r}` as functions `X → (Fin k → ℝ)`, then finitely
  many points `x₁, …, x_N` of `X` (each used with all `k` coordinates) witness it. Realising them as
  `N` values of `p₁` gives an exact non-identifiability point at large `|dom p₁|`. No counting
  argument is needed.
-/

open scoped BigOperators

namespace Causality
namespace TCCrossing

open TCRowSpan

/-- **Vector-valued evaluation separation.** -/
theorem exists_finset_not_mem_span_vec {X : Type} [DecidableEq X] {k m : ℕ}
    (τ : X → Fin k → ℝ) (ρ : Fin m → X → Fin k → ℝ)
    (h : ¬ ∃ c : Fin m → ℝ, ∀ x l, τ x l = ∑ j, c j * ρ j x l) :
    ∃ S : Finset X, ¬ ∃ c : Fin m → ℝ, ∀ x ∈ S, ∀ l, τ x l = ∑ j, c j * ρ j x l := by
  obtain ⟨S', hS'⟩ := exists_finset_not_mem_span (X := X × Fin k) (fun p => τ p.1 p.2)
    (fun j p => ρ j p.1 p.2) (fun ⟨c, hc⟩ => h ⟨c, fun x l => hc (x, l)⟩)
  refine ⟨S'.image Prod.fst, fun ⟨c, hc⟩ => hS' ⟨c, fun p hp => ?_⟩⟩
  exact hc p.1 (Finset.mem_image_of_mem _ hp) p.2

end TCCrossing
end Causality
