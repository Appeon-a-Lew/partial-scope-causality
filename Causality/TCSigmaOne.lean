import Causality.TCRowSpan

/-!
# σ = 1 at a sink: linear-algebra lemmas for the multi-parent bridge

Small, exact lemmas used by the σ = 1 sink analysis in `research/q5_identity_completeness.md` §9.
* `span_block`: **block decomposition of span membership.** If every input row is supported on
  one block of a partition (e.g. the slice of fixed values of `v`'s open/intervened parents) and the
  target row is supported on block `b₀`, then any representation of the target uses only the rows of
  block `b₀`. This is why parents that are open in every atom decouple.
* `nomatch_mono`: restricting to more evaluation points can only destroy matches. This justifies
  realising separating points as the *diagonal* of a product grid of parent values (the
  all-summed multi-parent bridge, §9.1).
-/

open scoped BigOperators

namespace Causality
namespace TCSigmaOne

/-- **Block decomposition.** -/
theorem span_block {Ω K ι : Type} [Fintype K] [DecidableEq ι] (β : Ω → ι) (bk : K → ι)
    (r : K → Ω → ℝ) (hr : ∀ k ω, β ω ≠ bk k → r k ω = 0) (b₀ : ι) (t : Ω → ℝ)
    (ht : ∀ ω, β ω ≠ b₀ → t ω = 0) (lam : K → ℝ) (h : ∀ ω, t ω = ∑ k, lam k * r k ω) :
    ∀ ω, t ω = ∑ k ∈ Finset.univ.filter (fun k => bk k = b₀), lam k * r k ω := by
  intro ω
  by_cases hω : β ω = b₀
  · rw [h ω, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs with hk
    · rfl
    · rw [hr k ω (fun e => hk (hω ▸ e.symm ▸ rfl)), mul_zero]
  · rw [ht ω hω]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    have hk' : bk k = b₀ := (Finset.mem_filter.mp hk).2
    rw [hr k ω (fun e => hω (e.trans hk')), mul_zero]

/-- **Monotonicity of non-matching under adding evaluation points.** -/
theorem nomatch_mono {X : Type} {m : ℕ} (f₀ : X → ℝ) (fs : Fin m → X → ℝ) {S S' : Set X}
    (hSS' : S ⊆ S') (h : ¬ ∃ c : Fin m → ℝ, ∀ x ∈ S, f₀ x = ∑ j, c j * fs j x) :
    ¬ ∃ c : Fin m → ℝ, ∀ x ∈ S', f₀ x = ∑ j, c j * fs j x :=
  fun ⟨c, hc⟩ => h ⟨c, fun x hx => hc x (hSS' hx)⟩

end TCSigmaOne
end Causality
