import Causality.GenericCriterion

/-!
# Theorem 10.3 (crossing, one growing parent): the linear-algebra core

After the separating column points `c₁, …, c_N` (from `TCCrossing.exists_finset_not_mem_span_vec`)
are realised as `N` values `i` of the growing parent `p₁`, the σ = 1 kernel problem at that model
is the following finite linear-algebra problem.
* `κ i l : Ω' → ℝ` (`l < k`) span the slice kernel at value `i` (the vectors orthogonal to all
  fixed-status slice rows). Every `g` with `g i ∈ span{κ i l}` satisfies all fixed-status inputs.
* `H r i : Ω' → ℝ` are the summed-status input rows, and `Ht i` is a target row (`p₁` summed).
* The reduced functionals are `ρ_r(i, l) = ⟨H r i, κ i l⟩` and `τ(i, l) = ⟨Ht i, κ i l⟩`.

`crossing_core`: if `τ` is not in the row span of the `ρ_r` (as vectors over `(i, l)`), there is
a `g` with `g i ∈ span{κ i l}` for every `i`, killing every summed input row and moving the target.
So `g` is a single-table perturbation of `θ_v` that fixes every input and moves the target.

Together with `exists_finset_not_mem_span_vec` (separation at finitely many points), this is the
machine-checked part of Theorem 10.3 (research/q5_identity_completeness.md §10.3). What stays on
paper: realising the points as a positive `CausalModel`, and identifying its rows with `κ, H, Ht`.
-/

open scoped BigOperators

namespace Causality
namespace TCCrossingCore

/-- **Crossing core.** -/
theorem crossing_core {N k m : ℕ} {Ω' : Type} [Fintype Ω'] (κ : Fin N → Fin k → Ω' → ℝ)
    (H : Fin m → Fin N → Ω' → ℝ) (Ht : Fin N → Ω' → ℝ)
    (hsep : ¬ ∃ lam : Fin m → ℝ, ∀ i l,
      ∑ ω, Ht i ω * κ i l ω = ∑ r, lam r * ∑ ω, H r i ω * κ i l ω) :
    ∃ z : Fin N → Fin k → ℝ,
      (∀ r, ∑ i, ∑ ω, H r i ω * (∑ l, z i l * κ i l ω) = 0) ∧
      ∑ i, ∑ ω, Ht i ω * (∑ l, z i l * κ i l ω) ≠ 0 := by
  classical
  let ρ : Fin m → (Fin N × Fin k) → ℝ := fun r p => ∑ ω, H r p.1 ω * κ p.1 p.2 ω
  let τ : (Fin N × Fin k) → ℝ := fun p => ∑ ω, Ht p.1 ω * κ p.1 p.2 ω
  have hker := GenericID.Criterion.kernel_le_iff_rowspace ρ τ
  have hnot : ¬ (∀ δ : (Fin N × Fin k) → ℝ, (∀ r, ∑ p, ρ r p * δ p = 0) → ∑ p, τ p * δ p = 0) := by
    intro h
    obtain ⟨lam, hlam⟩ := hker.mp h
    exact hsep ⟨lam, fun i l => hlam (i, l)⟩
  push Not at hnot
  obtain ⟨δ, hδ, hτ⟩ := hnot
  -- rewrite the sums over `(i, l)` as iterated sums
  have expand : ∀ (F : Fin N → Ω' → ℝ),
      ∑ i, ∑ ω, F i ω * (∑ l, δ (i, l) * κ i l ω) =
        ∑ p : Fin N × Fin k, (∑ ω, F p.1 ω * κ p.1 p.2 ω) * δ p := by
    intro F
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro i _
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro l _
    apply Finset.sum_congr rfl; intro ω _
    ring
  refine ⟨fun i l => δ (i, l), fun r => ?_, ?_⟩
  · rw [expand (H r)]; exact hδ r
  · rw [expand Ht]; exact hτ

end TCCrossingCore
end Causality
