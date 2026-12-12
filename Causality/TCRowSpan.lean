import Causality.TCIdentity

/-!
# Evaluation separation: from pointwise span inclusion on all domains to functional identities

The large-domain step of the algebraic route to σ = 1 completeness. In the σ = 1 sink setting with
a summed parent `p` of large domain, the rows of the coefficient matrices are *evaluations*
`p ↦ F_E(c(p))` of fixed multi-affine functions `F_E` at the column points `c(p)` (the CPT entries
indexed by the value `p`: `θ_p(p | ·)` and `θ_w(· | p, ·)` for the children `w` of `p`). Enlarging
`dom p` and choosing the columns freely in a box of positive models gives the following.

## Main results
* `exists_finset_separating`: a finite-dimensional space of functions `X → ℝ` is separated by
  finitely many points.
* `exists_finset_not_mem_span`: if `f₀ ∉ span{f₁,…,fₘ}` as functions on `X`, some finite point set
  already witnesses it: no linear combination matches `f₀` on those points.
* `exists_box_points_not_mem_span` (**evaluation separation, multi-affine**): for multi-affine
  `f₀, f₁, …, fₘ` on `ι → ℝ` with `f₀ ∉ span{fⱼ}` everywhere, such a finite point set exists inside
  any box `∏ [aᵢ, bᵢ]` (`aᵢ < bᵢ`), e.g. a box of strictly positive models.

**Consequence (documented in `research/q5_identity_completeness.md` §8).** If the target is
identifiable on *all* domains, then for every value of the non-column parameters, the target's row
function `F_T` lies in the span of the inputs' row functions `F_E` *as functions of the column
variables*. That is a polynomial identity in those variables, bridging (III) and (I) for one
variable at a time. Turning such identities into TC derivations (the contraction normal form) is
not done here.
-/

open scoped BigOperators

namespace Causality
namespace TCRowSpan

open TCIdentity

section Separation

variable {X : Type}

/-- Functions of `W` vanishing on `S`. -/
def vanishOn (W : Submodule ℝ (X → ℝ)) (S : Finset X) : Submodule ℝ (X → ℝ) where
  carrier := {g | g ∈ W ∧ ∀ x ∈ S, g x = 0}
  add_mem' := by
    rintro f g ⟨hf, hf0⟩ ⟨hg, hg0⟩
    exact ⟨W.add_mem hf hg, fun x hx => by simp [hf0 x hx, hg0 x hx]⟩
  zero_mem' := ⟨W.zero_mem, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c f ⟨hf, hf0⟩
    exact ⟨W.smul_mem c hf, fun x hx => by simp [hf0 x hx]⟩

lemma vanishOn_le (W : Submodule ℝ (X → ℝ)) (S : Finset X) : vanishOn W S ≤ W :=
  fun _ h => h.1

/-- **Finite separation.** A finite-dimensional space of functions is separated by finitely many
points: some finite `S` has `g|_S = 0 → g = 0` for every `g ∈ W`. -/
theorem exists_finset_separating [DecidableEq X] (W : Submodule ℝ (X → ℝ))
    [FiniteDimensional ℝ W] :
    ∃ S : Finset X, ∀ g ∈ W, (∀ x ∈ S, g x = 0) → g = 0 := by
  have key : ∀ n : ℕ, ∀ S : Finset X, Module.finrank ℝ (vanishOn W S) ≤ n →
      ∃ S' : Finset X, ∀ g ∈ W, (∀ x ∈ S', g x = 0) → g = 0 := by
    intro n
    induction n with
    | zero =>
      intro S hS
      refine ⟨S, fun g hg hg0 => ?_⟩
      have : FiniteDimensional ℝ (vanishOn W S) :=
        Submodule.finiteDimensional_of_le (vanishOn_le W S)
      have hbot : vanishOn W S = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hS)
      have : g ∈ vanishOn W S := ⟨hg, hg0⟩
      rw [hbot] at this
      exact (Submodule.mem_bot ℝ).mp this
    | succ n ih =>
      intro S hS
      by_cases hall : ∀ g ∈ W, (∀ x ∈ S, g x = 0) → g = 0
      · exact ⟨S, hall⟩
      · push Not at hall
        obtain ⟨g, hgW, hg0, hgne⟩ := hall
        obtain ⟨x, hx⟩ : ∃ x, g x ≠ 0 := by
          by_contra h; push Not at h; exact hgne (funext h)
        apply ih (insert x S)
        have : FiniteDimensional ℝ (vanishOn W S) :=
          Submodule.finiteDimensional_of_le (vanishOn_le W S)
        have hlt : vanishOn W (insert x S) < vanishOn W S := by
          refine lt_of_le_of_ne (fun f hf => ⟨hf.1, fun y hy => hf.2 y (Finset.mem_insert_of_mem hy)⟩) ?_
          intro heq
          have hgmem : g ∈ vanishOn W S := ⟨hgW, hg0⟩
          rw [← heq] at hgmem
          exact hx (hgmem.2 x (Finset.mem_insert_self x S))
        have := Submodule.finrank_lt_finrank_of_lt hlt
        omega
  have : FiniteDimensional ℝ (vanishOn W ∅) :=
    Submodule.finiteDimensional_of_le (vanishOn_le W ∅)
  exact key _ ∅ le_rfl

/-- **Finite witness of non-membership.** If `f₀` is not a linear combination of `f₁,…,fₘ` (as
functions), then on some finite point set no linear combination matches `f₀`. -/
theorem exists_finset_not_mem_span [DecidableEq X] {m : ℕ} (f₀ : X → ℝ) (fs : Fin m → X → ℝ)
    (h : ¬ ∃ c : Fin m → ℝ, ∀ x, f₀ x = ∑ j, c j * fs j x) :
    ∃ S : Finset X, ¬ ∃ c : Fin m → ℝ, ∀ x ∈ S, f₀ x = ∑ j, c j * fs j x := by
  let W : Submodule ℝ (X → ℝ) := Submodule.span ℝ (Set.range (Fin.cons f₀ fs : Fin (m + 1) → X → ℝ))
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  obtain ⟨S, hS⟩ := exists_finset_separating W
  refine ⟨S, ?_⟩
  rintro ⟨c, hc⟩
  apply h
  refine ⟨c, fun x => ?_⟩
  set g : X → ℝ := fun y => f₀ y - ∑ j, c j * fs j y
  have hgW : g ∈ W := by
    have h0 : f₀ ∈ W := Submodule.subset_span ⟨0, by simp⟩
    have hj : ∀ j, fs j ∈ W := fun j => Submodule.subset_span ⟨j.succ, by simp⟩
    have hsum : (∑ j, c j • fs j) ∈ W := Submodule.sum_mem _ (fun j _ => W.smul_mem _ (hj j))
    have : g = f₀ - ∑ j, c j • fs j := by
      funext y; simp [g, Finset.sum_apply]
    rw [this]; exact W.sub_mem h0 hsum
  have hg0 : ∀ y ∈ S, g y = 0 := fun y hy => by simp only [g]; rw [hc y hy, sub_self]
  have := congrFun (hS g hgW hg0) x
  simp only [g, Pi.zero_apply] at this
  linarith

end Separation

section Box

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Evaluation separation for multi-affine functions, inside a box.** Let `f₀, f₁, …, fₘ` be
multi-affine on `ι → ℝ`, with `f₀` not a linear combination of the `fⱼ` (everywhere). Then for any
box `∏ᵢ [aᵢ, bᵢ]` with `aᵢ < bᵢ` there is a finite set of points of the box on which no linear
combination of the `fⱼ` matches `f₀`. -/
theorem exists_box_points_not_mem_span {m : ℕ} (f₀ : (ι → ℝ) → ℝ) (fs : Fin m → (ι → ℝ) → ℝ)
    (h₀ : MultiAffine f₀) (hfs : ∀ j, MultiAffine (fs j)) (a b : ι → ℝ) (hab : ∀ i, a i < b i)
    (h : ¬ ∃ c : Fin m → ℝ, ∀ x, f₀ x = ∑ j, c j * fs j x) :
    ∃ S : Finset {x : ι → ℝ // ∀ i, a i ≤ x i ∧ x i ≤ b i},
      ¬ ∃ c : Fin m → ℝ, ∀ x ∈ S, f₀ x.val = ∑ j, c j * fs j x.val := by
  classical
  refine exists_finset_not_mem_span (X := {x : ι → ℝ // ∀ i, a i ≤ x i ∧ x i ≤ b i})
    (fun x => f₀ x.val) (fun j x => fs j x.val) ?_
  rintro ⟨c, hc⟩
  apply h
  refine ⟨c, ?_⟩
  -- the multi-affine difference vanishes on the grid `∏ {aᵢ, bᵢ}` (inside the box), hence everywhere
  have hma : MultiAffine (fun x => f₀ x - ∑ j, c j * fs j x) := by
    intro i x
    obtain ⟨α, β, hαβ⟩ := h₀ i x
    choose α' β' hαβ' using fun j => hfs j i x
    refine ⟨α - ∑ j, c j * α' j, β - ∑ j, c j * β' j, fun t => ?_⟩
    show f₀ _ - ∑ j, c j * fs j _ = _
    rw [hαβ t]
    simp_rw [hαβ' _ t, mul_add, Finset.sum_add_distrib]
    have e : ∑ j, c j * (β' j * t) = (∑ j, c j * β' j) * t := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
    rw [e]; ring
  have hgrid : ∀ x : ι → ℝ, (∀ i, x i = a i ∨ x i = b i) →
      f₀ x - ∑ j, c j * fs j x = 0 := by
    intro x hx
    have hbox : ∀ i, a i ≤ x i ∧ x i ≤ b i := by
      intro i; rcases hx i with h | h <;> rw [h] <;> constructor <;> linarith [hab i]
    have := hc ⟨x, hbox⟩
    simp only at this
    linarith
  intro x
  have := eq_zero_of_multiAffine_on_grid hma a b (fun i => ne_of_lt (hab i)) hgrid x
  linarith

end Box

end TCRowSpan
end Causality
