import Causality.TransferCounterexamples
import Causality.GenericCriterion

/-!
# Q6: identifiability of general targets on fixed finite domains

Quadrant Q6 of `TODO_QUADRANTS.md`: `PGIdentifiableOn G D 𝒟 X Y` for a general target
`Q(X, Y) = P_Y(X)` from partial-scope inputs on a FIXED observed domain `D`.

## Part 1: relation to all-domain identifiability
* `PGIdentifiableOn_of_PGIdentifiable`, `PGIdentifiable_iff_forall_On`: all-domain identifiability
  is fixed-domain identifiability on every domain (definitional).

## Part 2: domain monotonicity (new)
* `liftModel`: given surjections `π v : D'.Dom v → D.Dom v`, a model `M` on `D` lifts to a model on
  `D'` that draws `v` from `M` and then a uniformly random preimage under `π v`.
* `liftModel_Q`, `liftModel_QXY`: every c-factor and every partial-scope query of the lift is the
  query of `M` at the projected assignment times a fixed positive fibre weight
  `∏_{v ∈ X \ Y} 1 / |π_v⁻¹(π_v x_v)|` that does not depend on `M`.
* `liftModel_isPositive`: positivity is preserved.
* `PGIdentifiableOn_of_surj` / `PGIdentifiableOn_antitone`: if `|D.Dom v| ≤ |D'.Dom v|` for all `v`,
  then identifiability on `D'` implies identifiability on `D`.  Equivalently, a non-identifiability
  witness on a small domain refutes identifiability on every larger domain
  (`not_PGIdentifiableOn_of_le`).  So for every instance the set of domains on which it is
  identifiable is a down-set, and `PGIdentifiable` is the limit of this antitone family.

## Part 3: binary witnesses lifted to all domains of size ≥ 2
* `not_QPGIdentifiableOn_of_no_parent_covering` (Q[S] parent-visibility necessity on every `D` with
  `|D_v| ≥ 2`), `g14_…_ge2`, `collider4_signflip_…_ge2`, `collider4_drop_PC_…_ge2`, `k7c5_…_ge2`,
  `class2_not_PGIdentifiableOn_ge2`, `collider_not_PGIdentifiableOn_ge` (collider refuted on every
  `d_W, d_T ≥ 2, d_S ≥ 3`, including the range where it is generically identifiable).

## Part 4: all-model (strict) certificates
* `PGIdentifiableOn_of_rowspace_everywhere`: `linear_section_transfer` at EVERY positive model.
* `scalar_mixing_transfer`, `scalar_mixing_transfer_ideal`, `PGIdentifiableOn_of_scalar_mixing`:
  one unknown scalar (a binary mixing weight); rank condition = degeneracy implication.

## Part 5: a small-domain-only identity (exact boundary)
* `forkGraph` (`A → B`, `A → C`), `forkInputs = {P_A(B,C), P(B), P(C)}`, target `P(B,C)`.
* `fork_PGIdentifiableOn`: identifiable on every domain with `|A| = 2`.
* `fork_not_PGIdentifiableOn_322`: exact rational counterexample at `(3,2,2)`.
* `fork_PGIdentifiableOn_iff`: for all `D` with `|D_v| ≥ 2`, identifiable ⟺ `|A| = 2`.
* `fork_not_PGIdentifiable`: so fixed-domain identifiability (over ALL positive models) strictly
  exceeds all-domain identifiability for general targets.

## Part 6: the general bilinear (Segre-pencil) rule
* `bil`, `bil_sub`: bilinear block systems and the pencil identity.
* `pinned_of_pencil`, `PGIdentifiableOn_of_pencil`: two blocks of unknowns entering bilinearly with
  input-determined coefficients; pinned if, for every realisable value of the other model's first block,
  the (linear) pencil map has the target difference in its row space (e.g. is injective).
* `collider_pinned_PW_via_pencil`: the collider pencil criterion of `GenericCriterion` is an instance.
* `eq_of_rabinowitsch`: algebraic soundness core of the two-copy Nullstellensatz certificate.
-/

open scoped BigOperators

namespace Causality
namespace FixedDomainGeneral

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-! ## Part 1 -/

theorem PGIdentifiableOn_of_PGIdentifiable {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V} (h : PGIdentifiable G 𝒟 X Y)
    (D : ObsDomain V) : PGIdentifiableOn G D 𝒟 X Y :=
  fun M₁ M₂ h₁ h₂ heq => h D M₁ M₂ h₁ h₂ heq

theorem PGIdentifiable_iff_forall_On {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V} :
    PGIdentifiable G 𝒟 X Y ↔ ∀ D : ObsDomain V, PGIdentifiableOn G D 𝒟 X Y :=
  ⟨fun h D => PGIdentifiableOn_of_PGIdentifiable h D, fun h D => h D⟩

/-! ## Part 2: lifting models along surjections of domains -/

section Lift

variable {G : SemiMarkovianGraph V U} {D D' : ObsDomain V}
variable (π : ∀ v, D'.Dom v → D.Dom v)

/-- Projection of a fine assignment to a coarse one. -/
def proj (obs' : ObsAssign D') : ObsAssign D := fun v => π v (obs' v)

/-- Size of the fibre of `π v` over `a`. -/
def fib (v : V) (a : D.Dom v) : ℕ := (Finset.univ.filter (fun x => π v x = a)).card

/-- Fibre weight `1 / |π_v⁻¹(π_v x)|`. -/
noncomputable def wt (v : V) (x : D'.Dom v) : ℝ := 1 / (fib π v (π v x) : ℝ)

variable {π}

lemma fib_pos (hπ : ∀ v, Function.Surjective (π v)) (v : V) (a : D.Dom v) : 0 < fib π v a := by
  obtain ⟨x, hx⟩ := hπ v a
  exact Finset.card_pos.mpr ⟨x, by simp [hx]⟩

lemma wt_pos (hπ : ∀ v, Function.Surjective (π v)) (v : V) (x : D'.Dom v) : 0 < wt π v x := by
  unfold wt
  have : (0:ℝ) < fib π v (π v x) := by exact_mod_cast fib_pos hπ v (π v x)
  exact div_pos one_pos this

/-- Summing the fibre weight over a fibre gives `1`. -/
lemma sum_wt_fibre (hπ : ∀ v, Function.Surjective (π v)) (v : V) (a : D.Dom v) :
    ∑ x : D'.Dom v, (if π v x = a then wt π v x else 0) = 1 := by
  have h1 : ∀ x : D'.Dom v, (if π v x = a then wt π v x else 0) =
      (if π v x = a then 1 / (fib π v a : ℝ) else 0) := by
    intro x
    split_ifs with hx
    · simp [wt, hx]
    · rfl
  rw [Finset.sum_congr rfl (fun x _ => h1 x), ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul]
  have hpos : (0 : ℝ) < fib π v a := by exact_mod_cast fib_pos hπ v a
  rw [mul_one_div]
  exact div_self (ne_of_gt hpos)

lemma proj_update (obs' : ObsAssign D') (v : V) (x : D'.Dom v) :
    proj π (Function.update obs' v x) = Function.update (proj π obs') v (π v x) := by
  funext w
  by_cases h : w = v
  · subst h; simp [proj]
  · simp [proj, Function.update_of_ne h]

/-- The lifted model. -/
noncomputable def liftModel (hπ : ∀ v, Function.Surjective (π v)) (M : CausalModel G D) :
    CausalModel G D' where
  DomU := M.DomU
  finU := M.finU
  decU := M.decU
  nonemptyU := M.nonemptyU
  pU := M.pU
  pU_nonneg := M.pU_nonneg
  pU_sum_one := M.pU_sum_one
  pV v obs' lat := M.pV v (proj π obs') lat * wt π v (obs' v)
  pV_nonneg v obs' lat := mul_nonneg (M.pV_nonneg _ _ _) (wt_pos hπ v _).le
  pV_local v o₁ o₂ l₁ l₂ hv hpa hu := by
    have h := M.pV_local v (proj π o₁) (proj π o₂) l₁ l₂ (by simp [proj, hv])
      (fun w hw => by simp [proj, hpa w hw]) hu
    rw [h, hv]
  pV_sum_one v obs' lat := by
    simp_rw [proj_update, Function.update_self]
    -- group the sum by the coarse value
    have key : ∀ x : D'.Dom v,
        M.pV v (Function.update (proj π obs') v (π v x)) lat * wt π v x =
        ∑ a : D.Dom v, M.pV v (Function.update (proj π obs') v a) lat *
          (if π v x = a then wt π v x else 0) := by
      intro x
      rw [Finset.sum_eq_single (π v x)]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    rw [Finset.sum_congr rfl (fun x _ => key x), Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_wt_fibre hπ, mul_one]
    exact M.pV_sum_one v (proj π obs') lat

variable (hπ : ∀ v, Function.Surjective (π v))

lemma liftModel_Q (M : CausalModel G D) (S : Finset V) (obs' : ObsAssign D') :
    (liftModel hπ M).Q S obs' = M.Q S (proj π obs') * ∏ v ∈ S, wt π v (obs' v) := by
  unfold CausalModel.Q
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro lat _
  simp only [liftModel, Finset.prod_mul_distrib]
  ring

lemma liftModel_isPositive {M : CausalModel G D} (hM : M.IsPositive) :
    (liftModel hπ M).IsPositive := by
  intro obs'
  unfold CausalModel.Pobs
  rw [liftModel_Q]
  exact mul_pos (hM _) (Finset.prod_pos (fun v _ => wt_pos hπ v _))

/-- Indicator form of `AgreeOn`. -/
lemma sum_filter_agree {D₀ : ObsDomain V} (S : Finset V) (obs : ObsAssign D₀)
    (F : ObsAssign D₀ → ℝ) :
    ∑ o ∈ Finset.univ.filter (fun o : ObsAssign D₀ => AgreeOn S o obs), F o =
      ∑ o : ObsAssign D₀, (∏ v, (if v ∈ S then (if o v = obs v then (1:ℝ) else 0) else 1)) * F o := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro o _
  by_cases h : AgreeOn S o obs
  · rw [if_pos h, Finset.prod_eq_one, one_mul]
    intro v _
    split_ifs with h1 h2
    · rfl
    · exact absurd (h v h1) h2
    · rfl
  · rw [if_neg h]
    simp only [AgreeOn, not_forall] at h
    obtain ⟨v, hv, hne⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv, hne]), zero_mul]

/-- **Query transfer along the lift.** -/
theorem liftModel_QXY (M : CausalModel G D) (X Y : Finset V) (obs' : ObsAssign D') :
    (liftModel hπ M).QXY X Y obs' =
      M.QXY X Y (proj π obs') * ∏ v ∈ X \ Y, wt π v (obs' v) := by
  classical
  unfold CausalModel.QXY
  rw [sum_filter_agree, sum_filter_agree]
  simp_rw [liftModel_Q]
  -- expand F (proj o') as a sum over coarse assignments
  have hF : ∀ o' : ObsAssign D',
      M.Q (Finset.univ \ Y) (proj π o') =
        ∑ o : ObsAssign D, (∏ v, (if π v (o' v) = o v then (1:ℝ) else 0)) *
          M.Q (Finset.univ \ Y) o := by
    intro o'
    symm
    rw [Fintype.sum_eq_single (proj π o')]
    · simp [proj]
    · intro b hb
      have : ∃ v, π v (o' v) ≠ b v := by
        by_contra hc
        push_neg at hc
        exact hb (funext fun v => (hc v).symm)
      obtain ⟨v, hv⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv]), zero_mul]
  -- coordinatewise weights, for a fixed coarse assignment `o`
  let f : ObsAssign D → ∀ v, D'.Dom v → ℝ := fun o v x =>
    (if v ∈ X ∪ Y then (if x = obs' v then (1:ℝ) else 0) else 1) *
    ((if π v x = o v then (1:ℝ) else 0) * (if v ∈ Finset.univ \ Y then wt π v x else 1))
  have hterm : ∀ o' : ObsAssign D',
      (∏ v, (if v ∈ X ∪ Y then (if o' v = obs' v then (1:ℝ) else 0) else 1)) *
        (M.Q (Finset.univ \ Y) (proj π o') * ∏ v ∈ Finset.univ \ Y, wt π v (o' v)) =
      ∑ o : ObsAssign D, (∏ v, f o v (o' v)) * M.Q (Finset.univ \ Y) o := by
    intro o'
    rw [hF o', Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro o _
    simp only [f, Finset.prod_mul_distrib, Fintype.prod_ite_mem]
    ring
  rw [Finset.sum_congr rfl (fun o' _ => hterm o'), Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro o _
  rw [← Finset.sum_mul, ← Fintype.prod_sum]
  -- per-coordinate sums
  have hcoord : ∀ v, ∑ x, f o v x =
      (if v ∈ X ∪ Y then (if o v = proj π obs' v then (1:ℝ) else 0) else 1) *
        (if v ∈ X \ Y then wt π v (obs' v) else 1) := by
    intro v
    simp only [f]
    by_cases hXY : v ∈ X ∪ Y
    · simp only [if_pos hXY]
      rw [Finset.sum_eq_single (obs' v)]
      · simp only [if_pos rfl, one_mul, proj]
        by_cases hY : v ∈ Y
        · have h1 : v ∉ Finset.univ \ Y := by simp [hY]
          have h2 : v ∉ X \ Y := by simp [hY]
          simp only [if_neg h1, if_neg h2]
          by_cases ho : π v (obs' v) = o v
          · simp [ho]
          · simp [ho, Ne.symm ho]
        · have h1 : v ∈ Finset.univ \ Y := by simp [hY]
          have h2 : v ∈ X \ Y := by
            rcases Finset.mem_union.mp hXY with h | h
            · simp [h, hY]
            · exact absurd h hY
          simp only [if_pos h1, if_pos h2]
          by_cases ho : π v (obs' v) = o v
          · simp [ho]
          · simp [ho, Ne.symm ho]
      · intro b _ hb; simp [hb]
      · simp
    · simp only [if_neg hXY, one_mul]
      have hY : v ∉ Y := fun h => hXY (Finset.mem_union_right _ h)
      have h1 : v ∈ Finset.univ \ Y := by simp [hY]
      have h2 : v ∉ X \ Y := fun h => hXY (Finset.mem_union_left _ (Finset.mem_sdiff.mp h).1)
      simp only [if_pos h1, if_neg h2, mul_one]
      refine Eq.trans (Finset.sum_congr rfl (fun x _ => ?_)) (sum_wt_fibre hπ v (o v))
      split_ifs <;> simp
  simp_rw [hcoord, Finset.prod_mul_distrib, Fintype.prod_ite_mem]
  ring

/-- A section of the projection: a fine assignment over a given coarse one. -/
noncomputable def lift_obs (obs : ObsAssign D) : ObsAssign D' := fun v => (hπ v (obs v)).choose

lemma proj_lift_obs (obs : ObsAssign D) : proj π (lift_obs hπ obs) = obs :=
  funext fun v => (hπ v (obs v)).choose_spec

include hπ in
/-- **Domain monotonicity (surjection form).**  Identifiability on the finer domain `D'` implies
identifiability on the coarser domain `D`. -/
theorem PGIdentifiableOn_of_surj {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    (h : PGIdentifiableOn G D' 𝒟 X Y) : PGIdentifiableOn G D 𝒟 X Y := by
  intro M₁ M₂ h₁ h₂ heq obs
  have hW : 0 < ∏ v ∈ X \ Y, wt π v (lift_obs hπ obs v) :=
    Finset.prod_pos (fun v _ => wt_pos hπ v _)
  have key := h (liftModel hπ M₁) (liftModel hπ M₂) (liftModel_isPositive hπ h₁)
    (liftModel_isPositive hπ h₂)
    (fun p hp o' => by rw [liftModel_QXY, liftModel_QXY, heq p hp]) (lift_obs hπ obs)
  rw [liftModel_QXY, liftModel_QXY, proj_lift_obs] at key
  exact mul_right_cancel₀ (ne_of_gt hW) key

end Lift

/-- Surjections between nonempty finite types exist as soon as the cardinalities allow. -/
lemma exists_surj_of_card_le {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (h : Fintype.card β ≤ Fintype.card α) : ∃ f : α → β, Function.Surjective f := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨Function.invFun e, Function.invFun_surjective e.injective⟩

/-- **Domain monotonicity.**  If every coarse domain is at most as large as the fine one, then
identifiability on the fine domain implies identifiability on the coarse domain.  So, for each
instance `(G, 𝒟, X, Y)`, the domains on which it is identifiable form a down-set. -/
theorem PGIdentifiableOn_antitone {G : SemiMarkovianGraph V U} {D D' : ObsDomain V}
    (hle : ∀ v, Fintype.card (D.Dom v) ≤ Fintype.card (D'.Dom v))
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    (h : PGIdentifiableOn G D' 𝒟 X Y) : PGIdentifiableOn G D 𝒟 X Y := by
  choose π hπ using fun v => exists_surj_of_card_le (α := D'.Dom v) (β := D.Dom v) (hle v)
  exact PGIdentifiableOn_of_surj hπ h

/-- Contrapositive: a non-identifiability witness on a small domain refutes identifiability on
every componentwise larger domain. -/
theorem not_PGIdentifiableOn_of_le {G : SemiMarkovianGraph V U} {D D' : ObsDomain V}
    (hle : ∀ v, Fintype.card (D.Dom v) ≤ Fintype.card (D'.Dom v))
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    (h : ¬ PGIdentifiableOn G D 𝒟 X Y) : ¬ PGIdentifiableOn G D' 𝒟 X Y :=
  fun h' => h (PGIdentifiableOn_antitone hle h')

/-- All-domain identifiability holds iff it holds on arbitrarily large domains: for every `D`
there is a componentwise larger `D'` on which the instance is identifiable. -/
theorem PGIdentifiable_iff_cofinal {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V} :
    PGIdentifiable G 𝒟 X Y ↔ ∀ D : ObsDomain V, ∃ D' : ObsDomain V,
      (∀ v, Fintype.card (D.Dom v) ≤ Fintype.card (D'.Dom v)) ∧ PGIdentifiableOn G D' 𝒟 X Y := by
  constructor
  · intro h D
    exact ⟨D, fun _ => le_rfl, PGIdentifiableOn_of_PGIdentifiable h D⟩
  · intro h D
    obtain ⟨D', hle, h'⟩ := h D
    exact PGIdentifiableOn_antitone hle h'

/-! ## Part 3: binary witnesses refute identifiability on every domain of size ≥ 2

Every exact refutation on a small domain in the library now holds on all componentwise larger
domains. -/

section Corollaries

open PartialScope

lemma card_binObsDom (v : V) : Fintype.card ((binObsDom V).Dom v) = 2 := by
  simp [binObsDom]

/-- Fixed-domain form of the parent-visibility necessity theorem: on EVERY domain with all
`|D_v| ≥ 2`, `Q[S]` is not identifiable unless one input covers `S` and its outside parents. -/
theorem not_QPGIdentifiableOn_of_no_parent_covering {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {S : Finset V} (hS : G.IsSingleCComp S)
    (hno : ∀ p ∈ 𝒟, ¬ (S ⊆ p.1 ∧ paOut G S ⊆ p.1 ∪ p.2))
    (D : ObsDomain V) (hD : ∀ v, 2 ≤ Fintype.card (D.Dom v)) :
    ¬ PGIdentifiableOn G D 𝒟 S (Finset.univ \ S) :=
  not_PGIdentifiableOn_of_le (fun v => by rw [card_binObsDom]; exact hD v)
    (not_QPGIdentifiableOn_bin_of_no_parent_covering hS hno)

open TransferCalculus TransferCounterexamples in
/-- The exact 4-node collider counterexample `g14` (TC-non-derivable, generically identifiable)
refutes identifiability on every domain with all sizes `≥ 2`. -/
theorem g14_not_PGIdentifiableOn_ge2 (D : ObsDomain (Fin 4)) (hD : ∀ v, 2 ≤ Fintype.card (D.Dom v)) :
    ¬ PGIdentifiableOn collider4Graph D g14Inputs ({3} : Finset (Fin 4)) {0} :=
  not_PGIdentifiableOn_of_le (fun v => by rw [card_binObsDom]; exact hD v) g14_not_PGIdentifiableOn

open TransferCalculus TransferCounterexamples in
theorem collider4_signflip_not_PGIdentifiableOn_ge2 (D : ObsDomain (Fin 4))
    (hD : ∀ v, 2 ≤ Fintype.card (D.Dom v)) :
    ¬ PGIdentifiableOn collider4Graph D flip_Inputs ({3} : Finset (Fin 4)) ∅ :=
  not_PGIdentifiableOn_of_le (fun v => by rw [card_binObsDom]; exact hD v)
    collider4_signflip_not_PGIdentifiableOn

open TransferCalculus TransferCounterexamples in
theorem collider4_drop_PC_not_PGIdentifiableOn_ge2 (D : ObsDomain (Fin 4))
    (hD : ∀ v, 2 ≤ Fintype.card (D.Dom v)) :
    ¬ PGIdentifiableOn collider4Graph D dropC_Inputs ({3} : Finset (Fin 4)) ∅ :=
  not_PGIdentifiableOn_of_le (fun v => by rw [card_binObsDom]; exact hD v)
    collider4_drop_PC_not_PGIdentifiableOn

open TransferCalculus TransferCounterexamples in
theorem k7c5_not_PGIdentifiableOn_ge2 (D : ObsDomain (Fin 4))
    (hD : ∀ v, 2 ≤ Fintype.card (D.Dom v)) :
    ¬ PGIdentifiableOn collider4Graph D k7c5_Inputs ({1, 3} : Finset (Fin 4)) ∅ :=
  not_PGIdentifiableOn_of_le (fun v => by rw [card_binObsDom]; exact hD v)
    k7c5_not_PGIdentifiableOn

open GeneralizedQ GenericID in
/-- phaseGraph class 2 (`{P(W,S), P(T,S), P_W(S)} ⊢? P_{W,T}(S)`), refuted on binary domains, is
non-identifiable on every domain with all sizes `≥ 2` — although it is generically identifiable at
`d_S ≥ 3`. -/
theorem class2_not_PGIdentifiableOn_ge2 (D : ObsDomain (Fin 3))
    (hD : ∀ v, 2 ≤ Fintype.card (D.Dom v)) :
    ¬ PGIdentifiableOn phaseGraph D class2Inputs ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) :=
  not_PGIdentifiableOn_of_le (fun v => by simpa using hD v) class2_not_PGIdentifiableOn_binary

open GenericID Criterion in
/-- The 3-node collider `W → S ← T` with `{P(S), P_{W,T}(S)} ⊢? P(W)`: refuted at `(2,2,3)`, hence
on every domain with `d_W, d_T ≥ 2`, `d_S ≥ 3`, including the over-determined range `d_S ≥ d_W + d_T`
where it IS generically (almost-everywhere) identifiable (`ColliderLaw`).  Fixed-domain
identifiability over all positive models is strictly stronger than generic identifiability. -/
theorem collider_not_PGIdentifiableOn_ge (D : ObsDomain (Fin 3))
    (hW : 2 ≤ Fintype.card (D.Dom 0)) (hT : 2 ≤ Fintype.card (D.Dom 1))
    (hS : 3 ≤ Fintype.card (D.Dom 2)) :
    ¬ PGIdentifiableOn colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ := by
  let D₀ : ObsDomain (Fin 3) :=
    { Dom := fun v => Fin (if v = 2 then 3 else 2), fin := fun _ => inferInstance,
      dec := fun _ => inferInstance,
      nonempty := fun v => ⟨⟨0, by split_ifs <;> norm_num⟩⟩ }
  have h0 := collider_223_not_PGIdOn D₀ (by simp [D₀]) (by simp [D₀]) (by simp [D₀])
  refine not_PGIdentifiableOn_of_le (fun v => ?_) h0
  fin_cases v <;> simp [D₀] <;> assumption

end Corollaries

/-! ## Part 4: all-model (strict) certificates on a fixed domain

`linear_section_transfer` (GenericIdentifiability) certifies pinning at ONE model `M₁` from a rank
condition at `M₁`; that is the source of the generic (a.e.) criteria LCF/LCF2.  For the strict notion
`PGIdentifiableOn` the rank condition must hold at EVERY positive model.  Two forms:
* `PGIdentifiableOn_of_rowspace_everywhere`: the target coefficient lies in the row space of the
  input-determined system at every positive model;
* `scalar_mixing_transfer` / `PGIdentifiableOn_of_scalar_mixing`: the one-unknown case
  (e.g. the mixing weight `P(a = 0)` of a BINARY variable).  The rank condition becomes the
  *degeneracy implication* "all equation coefficients vanish ⇒ the target coefficient vanishes",
  which is certifiable by an ideal-membership identity `γ = ∑ λᵢ αᵢ` (`PGIdentifiableOn_of_scalar_mixing_ideal`).
  This is the mechanism behind the small-domain-only identities of Q6 (identifiable when `|A| = 2`,
  not identifiable once `|A| ≥ 3`). -/

section Strict

open GenericID

variable {G : SemiMarkovianGraph V U} {D : ObsDomain V} {𝒟 : Finset (Finset V × Finset V)}

/-- **Everywhere linear section ⇒ fixed-domain identifiability.** -/
theorem PGIdentifiableOn_of_rowspace_everywhere {X Y : Finset V} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : CausalModel G D → ι → κ → ℝ) (b : CausalModel G D → ι → ℝ)
    (h : CausalModel G D → κ → ℝ)
    (τ : CausalModel G D → ObsAssign D → ℝ)
    (hτ : ∀ M : CausalModel G D, τ M = M.QXY X Y)
    (hC : InputDetermined G D 𝒟 C) (hb : InputDetermined G D 𝒟 b)
    (hsys : ∀ M : CausalModel G D, M.IsPositive → ∀ i, b M i = ∑ k, C M i k * h M k)
    (htgt : ∀ obs, ∃ (cc : CausalModel G D → κ → ℝ), InputDetermined G D 𝒟 cc ∧
      (∀ M : CausalModel G D, M.IsPositive → τ M obs = ∑ k, cc M k * h M k) ∧
      ∀ M : CausalModel G D, M.IsPositive → ∃ lam : ι → ℝ, ∀ k, cc M k = ∑ i, lam i * C M i k) :
    PGIdentifiableOn G D 𝒟 X Y := by
  intro M₁ M₂ h₁ h₂ heq obs
  obtain ⟨cc, hcc, htg, hrow⟩ := htgt obs
  obtain ⟨lam, hlam⟩ := hrow M₁ h₁
  have := linear_section_transfer C b h cc (fun M => τ M obs) hC hb hcc hsys htg h₁ h₂ heq lam hlam
  simpa [hτ] using this

/-- **Scalar mixing transfer.**  One unknown scalar `s` (for example `P(a = 0)` for a binary `A`)
enters every input-determined equation `bᵢ = αᵢ s + βᵢ` and the target `τ = γ s + δ` affinely, with
input-determined coefficients.  If at every positive model the vanishing of all `αᵢ` forces
`γ = 0`, then `τ` is input-determined. -/
theorem scalar_mixing_transfer {ι : Type*}
    (α β b : CausalModel G D → ι → ℝ) (γ δ s τ : CausalModel G D → ℝ)
    (hα : InputDetermined G D 𝒟 α) (hβ : InputDetermined G D 𝒟 β) (hb : InputDetermined G D 𝒟 b)
    (hγ : InputDetermined G D 𝒟 γ) (hδ : InputDetermined G D 𝒟 δ)
    (hsys : ∀ M : CausalModel G D, M.IsPositive → ∀ i, b M i = α M i * s M + β M i)
    (htgt : ∀ M : CausalModel G D, M.IsPositive → τ M = γ M * s M + δ M)
    (hdeg : ∀ M : CausalModel G D, M.IsPositive → (∀ i, α M i = 0) → γ M = 0)
    {M₁ M₂ : CausalModel G D} (h₁ : M₁.IsPositive) (h₂ : M₂.IsPositive)
    (heq : ∀ p ∈ 𝒟, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs) :
    τ M₁ = τ M₂ := by
  have eα := hα M₁ M₂ h₁ h₂ heq
  have eβ := hβ M₁ M₂ h₁ h₂ heq
  have eb := hb M₁ M₂ h₁ h₂ heq
  have eγ := hγ M₁ M₂ h₁ h₂ heq
  have eδ := hδ M₁ M₂ h₁ h₂ heq
  rw [htgt M₁ h₁, htgt M₂ h₂, eγ, eδ]
  by_cases hall : ∀ i, α M₁ i = 0
  · have := hdeg M₁ h₁ hall
    rw [← eγ, this]; ring
  · push_neg at hall
    obtain ⟨i, hi⟩ := hall
    have e1 := hsys M₁ h₁ i
    have e2 := hsys M₂ h₂ i
    rw [← eα, ← eβ, ← eb] at e2
    have : s M₁ = s M₂ := by
      have h' : α M₁ i * (s M₁ - s M₂) = 0 := by linarith
      rcases mul_eq_zero.mp h' with h0 | h0
      · exact absurd h0 hi
      · linarith
    rw [this]

/-- Ideal-membership form of the degeneracy hypothesis: `γ = ∑ λᵢ αᵢ` with arbitrary
(model-dependent) multipliers.  This is what the Python certificate checks symbolically. -/
theorem scalar_mixing_transfer_ideal {ι : Type*} [Fintype ι]
    (α β b : CausalModel G D → ι → ℝ) (γ δ s τ : CausalModel G D → ℝ) (lam : CausalModel G D → ι → ℝ)
    (hα : InputDetermined G D 𝒟 α) (hβ : InputDetermined G D 𝒟 β) (hb : InputDetermined G D 𝒟 b)
    (hγ : InputDetermined G D 𝒟 γ) (hδ : InputDetermined G D 𝒟 δ)
    (hsys : ∀ M : CausalModel G D, M.IsPositive → ∀ i, b M i = α M i * s M + β M i)
    (htgt : ∀ M : CausalModel G D, M.IsPositive → τ M = γ M * s M + δ M)
    (hid : ∀ M : CausalModel G D, M.IsPositive → γ M = ∑ i, lam M i * α M i)
    {M₁ M₂ : CausalModel G D} (h₁ : M₁.IsPositive) (h₂ : M₂.IsPositive)
    (heq : ∀ p ∈ 𝒟, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs) :
    τ M₁ = τ M₂ :=
  scalar_mixing_transfer α β b γ δ s τ hα hβ hb hγ hδ hsys htgt
    (fun M hM h0 => by rw [hid M hM]; simp [h0]) h₁ h₂ heq

/-- Packaged: if every target entry admits a scalar-mixing certificate, the target is
identifiable on the fixed domain `D`. -/
theorem PGIdentifiableOn_of_scalar_mixing {X Y : Finset V}
    (hcert : ∀ obs, ∃ (ι : Type) (α β b : CausalModel G D → ι → ℝ) (γ δ s : CausalModel G D → ℝ),
      InputDetermined G D 𝒟 α ∧ InputDetermined G D 𝒟 β ∧ InputDetermined G D 𝒟 b ∧
      InputDetermined G D 𝒟 γ ∧ InputDetermined G D 𝒟 δ ∧
      (∀ M : CausalModel G D, M.IsPositive → ∀ i, b M i = α M i * s M + β M i) ∧
      (∀ M : CausalModel G D, M.IsPositive → M.QXY X Y obs = γ M * s M + δ M) ∧
      (∀ M : CausalModel G D, M.IsPositive → (∀ i, α M i = 0) → γ M = 0)) :
    PGIdentifiableOn G D 𝒟 X Y := by
  intro M₁ M₂ h₁ h₂ heq obs
  obtain ⟨ι, α, β, b, γ, δ, s, hα, hβ, hb, hγ, hδ, hsys, htgt, hdeg⟩ := hcert obs
  exact scalar_mixing_transfer α β b γ δ s (fun M => M.QXY X Y obs) hα hβ hb hγ hδ hsys htgt hdeg
    h₁ h₂ heq

end Strict

/-! ## Part 5: a small-domain-only identity (the fork)

`A → B`, `A → C` (Markovian), inputs `{P_A(B,C), P(B), P(C)}`, target `P(B,C)`.  The transfer
calculus does not derive it, and it is not identifiable on all domains; but on every domain with
`|A| = 2` it IS identifiable over all positive models (the mixing weight `P(a₀)` is pinned by `P(B)`
or `P(C)` unless `A` has no effect on `B` and on `C`, in which case the target is `P(B) P(C)`).
At `|A| = 3` an exact rational counterexample exists, hence (antitone lemma) on every domain with
`|A| ≥ 3`.  So `fork_PGIdentifiableOn_iff`: for all domains with `|D_v| ≥ 2`, identifiable ⟺ `|A| = 2`.
This was found by the 3-node strict sweep (`research/fixed_domain_general/`), where the two-copy
Nullstellensatz certificate proves it at `(2,2,2)`. -/

section Fork

open GenericID GenericID.Criterion

variable {D : ObsDomain (Fin 3)}

/-- The fork `0 = A → 1 = B`, `0 = A → 2 = C`, no latent confounders. -/
def forkGraph : SemiMarkovianGraph (Fin 3) Empty where
  dir x y := (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2)
  decDir x y := inferInstanceAs (Decidable ((x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2)))
  uChild₁ e := e.elim
  uChild₂ e := e.elim
  uChild_ne e := e.elim
  acyclic v h := by
    have hlt : ∀ a b : Fin 3,
        Relation.TransGen (fun x y : Fin 3 => (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2)) a b →
          a.val < b.val := by
      intro a b hab
      induction hab with
      | single h1 => rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ h2 ih => rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact lt_irrefl v.val (hlt v v h)

/-- Inputs `{P_A(B,C), P(B), P(C)}`. -/
def forkInputs : Finset (Finset (Fin 3) × Finset (Fin 3)) := {({1, 2}, {0}), ({1}, ∅), ({2}, ∅)}

noncomputable def fkP (M : CausalModel forkGraph D) (a : D.Dom 0) : ℝ :=
  M.Q ({0} : Finset (Fin 3)) (phasePt a (phaseBase D 1) (phaseBase D 2))
noncomputable def fkB (M : CausalModel forkGraph D) (a : D.Dom 0) (b : D.Dom 1) : ℝ :=
  M.Q ({1} : Finset (Fin 3)) (phasePt a b (phaseBase D 2))
noncomputable def fkC (M : CausalModel forkGraph D) (a : D.Dom 0) (c : D.Dom 2) : ℝ :=
  M.Q ({2} : Finset (Fin 3)) (phasePt a (phaseBase D 1) c)

lemma fk_noconf (A B : Finset (Fin 3)) :
    ∀ u : Empty, ¬ ((∃ a ∈ A, forkGraph.uHasChild u a) ∧ (∃ b ∈ B, forkGraph.uHasChild u b)) :=
  fun u => u.elim

lemma fk_Q0_eq (M : CausalModel forkGraph D) (o : ObsAssign D) :
    M.Q ({0} : Finset (Fin 3)) o = fkP M (o 0) := by
  unfold fkP
  apply M.Q_depends_on_set_and_pa
  · intro v hv; rw [Finset.mem_singleton.mp hv, phasePt_zero]
  · intro v hv w hw
    rw [Finset.mem_singleton.mp hv] at hw
    exfalso; rcases hw with ⟨-, h⟩ | ⟨-, h⟩ <;> exact absurd h (by decide)

lemma fk_Q1_eq (M : CausalModel forkGraph D) (o : ObsAssign D) :
    M.Q ({1} : Finset (Fin 3)) o = fkB M (o 0) (o 1) := by
  unfold fkB
  apply M.Q_depends_on_set_and_pa
  · intro v hv; rw [Finset.mem_singleton.mp hv, phasePt_one]
  · intro v hv w hw
    rw [Finset.mem_singleton.mp hv] at hw
    rcases hw with ⟨rfl, -⟩ | ⟨-, h⟩
    · rw [phasePt_zero]
    · exact absurd h (by decide)

lemma fk_Q2_eq (M : CausalModel forkGraph D) (o : ObsAssign D) :
    M.Q ({2} : Finset (Fin 3)) o = fkC M (o 0) (o 2) := by
  unfold fkC
  apply M.Q_depends_on_set_and_pa
  · intro v hv; rw [Finset.mem_singleton.mp hv, phasePt_two]
  · intro v hv w hw
    rw [Finset.mem_singleton.mp hv] at hw
    rcases hw with ⟨-, h⟩ | ⟨rfl, -⟩
    · exact absurd h (by decide)
    · rw [phasePt_zero]

lemma fk_Quniv (M : CausalModel forkGraph D) (o : ObsAssign D) :
    M.Q Finset.univ o = fkP M (o 0) * fkB M (o 0) (o 1) * fkC M (o 0) (o 2) := by
  have h1 : (Finset.univ : Finset (Fin 3)) = ({0} ∪ {1}) ∪ {2} := by decide
  rw [h1, M.Q_union_of_no_cross_confounder (by decide) (fk_noconf _ _) o,
    M.Q_union_of_no_cross_confounder (by decide) (fk_noconf _ _) o, fk_Q0_eq, fk_Q1_eq, fk_Q2_eq]

lemma fk_Q12 (M : CausalModel forkGraph D) (o : ObsAssign D) :
    M.Q ({1, 2} : Finset (Fin 3)) o = fkB M (o 0) (o 1) * fkC M (o 0) (o 2) := by
  have h1 : ({1, 2} : Finset (Fin 3)) = {1} ∪ {2} := by decide
  rw [h1, M.Q_union_of_no_cross_confounder (by decide) (fk_noconf _ _) o, fk_Q1_eq, fk_Q2_eq]

lemma fk_sum_P (M : CausalModel forkGraph D) : ∑ a, fkP M a = 1 := by
  have hs := M.sum_Q_sink (C := ({0} : Finset (Fin 3))) (w := 0) (by decide)
    (fun c hc => by
      have := Finset.mem_singleton.mp hc; subst this
      simp [forkGraph]) (phaseBase D)
  rw [show ({0} : Finset (Fin 3)).erase 0 = ∅ from by decide, M.Q_empty] at hs
  simp_rw [fk_Q0_eq, Function.update_self] at hs
  exact hs

lemma fk_sum_B (M : CausalModel forkGraph D) (a : D.Dom 0) : ∑ b, fkB M a b = 1 := by
  have hs := M.sum_Q_sink (C := ({1} : Finset (Fin 3))) (w := 1) (by decide)
    (fun c hc => by
      have := Finset.mem_singleton.mp hc; subst this
      simp [forkGraph]) (phasePt a (phaseBase D 1) (phaseBase D 2))
  rw [show ({1} : Finset (Fin 3)).erase 1 = ∅ from by decide, M.Q_empty] at hs
  simp_rw [fk_Q1_eq, Function.update_self,
    Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide), phasePt_zero] at hs
  exact hs

lemma fk_sum_C (M : CausalModel forkGraph D) (a : D.Dom 0) : ∑ c, fkC M a c = 1 := by
  have hs := M.sum_Q_sink (C := ({2} : Finset (Fin 3))) (w := 2) (by decide)
    (fun c hc => by
      have := Finset.mem_singleton.mp hc; subst this
      simp [forkGraph]) (phasePt a (phaseBase D 1) (phaseBase D 2))
  rw [show ({2} : Finset (Fin 3)).erase 2 = ∅ from by decide, M.Q_empty] at hs
  simp_rw [fk_Q2_eq, Function.update_self,
    Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide), phasePt_zero] at hs
  exact hs

/-- `P_A(B, C) = P(b | a) P(c | a)`. -/
lemma fk_PdoA (M : CausalModel forkGraph D) (o : ObsAssign D) :
    M.QXY ({1, 2} : Finset (Fin 3)) ({0} : Finset (Fin 3)) o = fkB M (o 0) (o 1) * fkC M (o 0) (o 2) := by
  have hcompl : ({0} : Finset (Fin 3)) = Finset.univ \ ({1, 2} : Finset (Fin 3)) := by decide
  rw [hcompl, M.QXY_eq_Q_of_compl, fk_Q12]

/-- `P(B, C) = ∑_a P(a) P(b | a) P(c | a)`. -/
lemma fk_PBC (M : CausalModel forkGraph D) (o : ObsAssign D) :
    M.QXY ({1, 2} : Finset (Fin 3)) ∅ o = ∑ a, fkP M a * fkB M a (o 1) * fkC M a (o 2) := by
  rw [M.QXY_eq_sumOver]
  have hset : Finset.univ \ (({1, 2} : Finset (Fin 3)) ∪ ∅) = insert 0 ∅ := by decide
  rw [hset, Finset.sdiff_empty, CausalModel.sumOver_insert (by decide), CausalModel.sumOver_empty]
  simp only [fk_Quniv, Function.update_self, Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide),
    Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide)]

/-- `P(B) = ∑_a P(a) P(b | a)`. -/
lemma fk_PB (M : CausalModel forkGraph D) (o : ObsAssign D) :
    M.QXY ({1} : Finset (Fin 3)) ∅ o = ∑ a, fkP M a * fkB M a (o 1) := by
  rw [M.QXY_eq_sumOver]
  have hset : Finset.univ \ (({1} : Finset (Fin 3)) ∪ ∅) = insert 0 (insert 2 ∅) := by decide
  rw [hset, Finset.sdiff_empty, CausalModel.sumOver_insert (by decide),
    CausalModel.sumOver_insert (by decide), CausalModel.sumOver_empty]
  simp only [fk_Quniv, Function.update_self, Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide),
    Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide), Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide),
    Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide)]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, fk_sum_C, mul_one]

/-- `P(C) = ∑_a P(a) P(c | a)`. -/
lemma fk_PC (M : CausalModel forkGraph D) (o : ObsAssign D) :
    M.QXY ({2} : Finset (Fin 3)) ∅ o = ∑ a, fkP M a * fkC M a (o 2) := by
  rw [M.QXY_eq_sumOver]
  have hset : Finset.univ \ (({2} : Finset (Fin 3)) ∪ ∅) = insert 0 (insert 1 ∅) := by decide
  rw [hset, Finset.sdiff_empty, CausalModel.sumOver_insert (by decide),
    CausalModel.sumOver_insert (by decide), CausalModel.sumOver_empty]
  simp only [fk_Quniv, Function.update_self, Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide),
    Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide), Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide),
    Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide)]
  rw [Finset.sum_comm]
  have : ∀ a, ∑ b, fkP M a * fkB M a b * fkC M a (o 2) = fkP M a * fkC M a (o 2) := by
    intro a
    rw [← Finset.sum_mul, ← Finset.mul_sum, fk_sum_B, mul_one]
  simp_rw [this]

lemma sum_two_of_card {α : Type*} [Fintype α] (h : Fintype.card α = 2) :
    ∃ a₀ a₁ : α, a₀ ≠ a₁ ∧ ∀ f : α → ℝ, ∑ a, f a = f a₀ + f a₁ := by
  let e := Fintype.equivFinOfCardEq h
  refine ⟨e.symm 0, e.symm 1, fun h' => absurd (e.symm.injective h') (by decide), fun f => ?_⟩
  rw [← e.symm.sum_comp]
  simp [Fin.sum_univ_two]

/-- **Small-domain identity.**  On every domain with `|A| = 2` (any `|B|`, `|C|`), `P(B, C)` is
identifiable from `{P_A(B,C), P(B), P(C)}` over all positive models. -/
theorem fork_PGIdentifiableOn (D : ObsDomain (Fin 3)) (hA : Fintype.card (D.Dom 0) = 2) :
    PGIdentifiableOn forkGraph D forkInputs ({1, 2} : Finset (Fin 3)) ∅ := by
  intro M₁ M₂ h₁ h₂ heq o
  have hin1 : (({1, 2} : Finset (Fin 3)), ({0} : Finset (Fin 3))) ∈ forkInputs := by decide
  have hin2 : (({1} : Finset (Fin 3)), (∅ : Finset (Fin 3))) ∈ forkInputs := by decide
  have hin3 : (({2} : Finset (Fin 3)), (∅ : Finset (Fin 3))) ∈ forkInputs := by decide
  have hBC : ∀ a b c, fkB M₁ a b * fkC M₁ a c = fkB M₂ a b * fkC M₂ a c := by
    intro a b c
    have := heq _ hin1 (phasePt a b c)
    simpa [fk_PdoA] using this
  have hB : ∀ a b, fkB M₁ a b = fkB M₂ a b := by
    intro a b
    have := Finset.sum_congr rfl (fun c (_ : c ∈ Finset.univ) => hBC a b c)
    rwa [← Finset.mul_sum, ← Finset.mul_sum, fk_sum_C, fk_sum_C, mul_one, mul_one] at this
  have hC : ∀ a c, fkC M₁ a c = fkC M₂ a c := by
    intro a c
    have := Finset.sum_congr rfl (fun b (_ : b ∈ Finset.univ) => hBC a b c)
    rwa [← Finset.sum_mul, ← Finset.sum_mul, fk_sum_B, fk_sum_B, one_mul, one_mul] at this
  have hPB : ∀ b, ∑ a, fkP M₁ a * fkB M₁ a b = ∑ a, fkP M₂ a * fkB M₁ a b := by
    intro b
    have := heq _ hin2 (phasePt (phaseBase D 0) b (phaseBase D 2))
    simp only [fk_PB, phasePt_one] at this
    simpa [hB] using this
  have hPC : ∀ c, ∑ a, fkP M₁ a * fkC M₁ a c = ∑ a, fkP M₂ a * fkC M₁ a c := by
    intro c
    have := heq _ hin3 (phasePt (phaseBase D 0) (phaseBase D 1) c)
    simp only [fk_PC, phasePt_two] at this
    simpa [hC] using this
  rw [fk_PBC, fk_PBC]
  simp_rw [← hB, ← hC]
  obtain ⟨a₀, a₁, -, hsum⟩ := sum_two_of_card hA
  have hP₁ := fk_sum_P M₁
  have hP₂ := fk_sum_P M₂
  rw [hsum] at hP₁ hP₂ ⊢
  rw [hsum]
  simp_rw [hsum] at hPB hPC
  -- `p = P₁(a₀)`, `q = P₂(a₀)`
  have e₁ : fkP M₁ a₁ = 1 - fkP M₁ a₀ := by linarith
  have e₂ : fkP M₂ a₁ = 1 - fkP M₂ a₀ := by linarith
  rw [e₁, e₂] at hPB hPC ⊢
  by_cases hpq : fkP M₁ a₀ = fkP M₂ a₀
  · rw [hpq]
  · have hne : fkP M₁ a₀ - fkP M₂ a₀ ≠ 0 := sub_ne_zero.mpr hpq
    have hb : fkB M₁ a₀ (o 1) = fkB M₁ a₁ (o 1) := by
      have h := hPB (o 1)
      have : (fkP M₁ a₀ - fkP M₂ a₀) * (fkB M₁ a₀ (o 1) - fkB M₁ a₁ (o 1)) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hne
      · linarith
    have hc : fkC M₁ a₀ (o 2) = fkC M₁ a₁ (o 2) := by
      have h := hPC (o 2)
      have : (fkP M₁ a₀ - fkP M₂ a₀) * (fkC M₁ a₀ (o 2) - fkC M₁ a₁ (o 2)) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hne
      · linarith
    rw [← hb, ← hc]
    ring

/-- Bernoulli column on `Fin 2`. -/
noncomputable def bern (u : ℝ) (j : Fin 2) : ℝ := if j = 1 then u else 1 - u

lemma sum_bern (u : ℝ) : ∑ j : Fin 2, bern u j = 1 := by
  simp [Fin.sum_univ_two, bern]

/-- Fork models on a `(3, 2, 2)` domain from a prior `p` on `A` and a common Bernoulli parameter
`u a = P(B = 1 | a) = P(C = 1 | a)`. -/
noncomputable def forkModel (D : ObsDomain (Fin 3)) (eA : D.Dom 0 ≃ Fin 3) (eB : D.Dom 1 ≃ Fin 2)
    (eC : D.Dom 2 ≃ Fin 2) (p u : Fin 3 → ℝ) (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (hu0 : ∀ i, 0 < u i) (hu1 : ∀ i, u i < 1) : CausalModel forkGraph D where
  DomU := fun _ => Unit
  finU := fun _ => inferInstance
  decU := fun _ => inferInstance
  nonemptyU := fun _ => ⟨()⟩
  pU := fun _ _ => 1
  pU_nonneg := fun _ _ => zero_le_one
  pU_sum_one := fun e => e.elim
  pV := fun v obs _ => if v = 0 then p (eA (obs 0)) else if v = 1 then bern (u (eA (obs 0))) (eB (obs 1))
    else bern (u (eA (obs 0))) (eC (obs 2))
  pV_nonneg := by
    intro v obs _
    have hb : ∀ x j, 0 < x → x < 1 → 0 ≤ bern x j := by
      intro x j h0 h1; unfold bern; split_ifs <;> linarith
    split_ifs
    · exact (hp _).le
    · exact hb _ _ (hu0 _) (hu1 _)
    · exact hb _ _ (hu0 _) (hu1 _)
  pV_local := by
    intro v o₁ o₂ l₁ l₂ hv hpa _
    rcases (show v = 0 ∨ v = 1 ∨ v = 2 by fin_cases v <;> simp) with rfl | rfl | rfl
    · simp [hv]
    · have h0 := hpa 0 (Or.inl ⟨rfl, rfl⟩)
      simp [hv, h0]
    · have h0 := hpa 0 (Or.inr ⟨rfl, rfl⟩)
      simp [hv, h0]
  pV_sum_one := by
    intro v obs _
    rcases (show v = 0 ∨ v = 1 ∨ v = 2 by fin_cases v <;> simp) with rfl | rfl | rfl
    · simp [Equiv.sum_comp, hp1]
    · simp only [bern, show (1 : Fin 3) ≠ 0 by decide, if_false, ite_true, Function.update_self,
        Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide)]
      exact (eB.sum_comp (fun j : Fin 2 => if j = 1 then u (eA (obs 0)) else 1 - u (eA (obs 0)))).trans
        (by simp [Fin.sum_univ_two])
    · simp only [bern, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false,
        Function.update_self, Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide)]
      exact (eC.sum_comp (fun j : Fin 2 => if j = 1 then u (eA (obs 0)) else 1 - u (eA (obs 0)))).trans
        (by simp [Fin.sum_univ_two])

section ForkModel

variable (D : ObsDomain (Fin 3)) (eA : D.Dom 0 ≃ Fin 3) (eB : D.Dom 1 ≃ Fin 2) (eC : D.Dom 2 ≃ Fin 2)
  (p u : Fin 3 → ℝ) (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) (hu0 : ∀ i, 0 < u i) (hu1 : ∀ i, u i < 1)

lemma forkModel_Q_single (v : Fin 3) (o : ObsAssign D) :
    (forkModel D eA eB eC p u hp hp1 hu0 hu1).Q {v} o =
      (forkModel D eA eB eC p u hp hp1 hu0 hu1).pV v o (fun e => e.elim) := by
  unfold CausalModel.Q
  rw [Fintype.sum_eq_single (fun e => e.elim) (fun x hx => absurd (funext fun e => e.elim) hx)]
  simp [forkModel]

lemma forkModel_fkP (a : D.Dom 0) : fkP (forkModel D eA eB eC p u hp hp1 hu0 hu1) a = p (eA a) := by
  unfold fkP; rw [forkModel_Q_single]; simp [forkModel]

lemma forkModel_fkB (a : D.Dom 0) (b : D.Dom 1) :
    fkB (forkModel D eA eB eC p u hp hp1 hu0 hu1) a b = bern (u (eA a)) (eB b) := by
  unfold fkB; rw [forkModel_Q_single]; simp [forkModel]

lemma forkModel_fkC (a : D.Dom 0) (c : D.Dom 2) :
    fkC (forkModel D eA eB eC p u hp hp1 hu0 hu1) a c = bern (u (eA a)) (eC c) := by
  unfold fkC; rw [forkModel_Q_single]; simp [forkModel]

lemma forkModel_pos : (forkModel D eA eB eC p u hp hp1 hu0 hu1).IsPositive := by
  intro o
  unfold CausalModel.Pobs
  rw [fk_Quniv, forkModel_fkP, forkModel_fkB, forkModel_fkC]
  have hb : ∀ x j, 0 < x → x < 1 → 0 < bern x j := by
    intro x j h0 h1; unfold bern; split_ifs <;> linarith
  exact mul_pos (mul_pos (hp _) (hb _ _ (hu0 _) (hu1 _))) (hb _ _ (hu0 _) (hu1 _))

end ForkModel

/-- **The fork is not identifiable at `(3, 2, 2)`.**  Exact rational pair: `u = (1/4, 1/2, 3/4)`
for both `B` and `C`, priors `(1/3, 1/3, 1/3)` versus `(5/12, 1/6, 5/12)`: equal `P(B) = P(C)`,
equal `P_A(B, C)`, but `P(B = 1, C = 1) = 7/24` versus `29/96`. -/
theorem fork_not_PGIdentifiableOn_322 (D : ObsDomain (Fin 3)) (hA : Fintype.card (D.Dom 0) = 3)
    (hB : Fintype.card (D.Dom 1) = 2) (hC : Fintype.card (D.Dom 2) = 2) :
    ¬ PGIdentifiableOn forkGraph D forkInputs ({1, 2} : Finset (Fin 3)) ∅ := by
  intro hid
  let eA := Fintype.equivFinOfCardEq hA
  let eB := Fintype.equivFinOfCardEq hB
  let eC := Fintype.equivFinOfCardEq hC
  let u : Fin 3 → ℝ := ![1/4, 1/2, 3/4]
  let p₁ : Fin 3 → ℝ := ![1/3, 1/3, 1/3]
  let p₂ : Fin 3 → ℝ := ![5/12, 1/6, 5/12]
  have hu0 : ∀ i, 0 < u i := by intro i; fin_cases i <;> norm_num [u]
  have hu1 : ∀ i, u i < 1 := by intro i; fin_cases i <;> norm_num [u]
  have hp₁ : ∀ i, 0 < p₁ i := by intro i; fin_cases i <;> norm_num [p₁]
  have hp₂ : ∀ i, 0 < p₂ i := by intro i; fin_cases i <;> norm_num [p₂]
  have hs₁ : ∑ i, p₁ i = 1 := by simp [Fin.sum_univ_three, p₁]; norm_num
  have hs₂ : ∑ i, p₂ i = 1 := by simp [Fin.sum_univ_three, p₂]; norm_num
  let M₁ := forkModel D eA eB eC p₁ u hp₁ hs₁ hu0 hu1
  let M₂ := forkModel D eA eB eC p₂ u hp₂ hs₂ hu0 hu1
  have key : ∀ (q : Fin 3 → ℝ) (j : Fin 2), ∑ a : D.Dom 0, q (eA a) * bern (u (eA a)) j =
      ∑ i, q i * bern (u i) j := fun q j => eA.sum_comp (fun i => q i * bern (u i) j)
  have hagree : ∀ pr ∈ forkInputs, ∀ o, M₁.QXY pr.1 pr.2 o = M₂.QXY pr.1 pr.2 o := by
    intro pr hpr o
    simp only [forkInputs, Finset.mem_insert, Finset.mem_singleton] at hpr
    rcases hpr with rfl | rfl | rfl
    · simp only [fk_PdoA, M₁, M₂, forkModel_fkB, forkModel_fkC]
    · simp only [fk_PB, M₁, M₂, forkModel_fkP, forkModel_fkB]
      rw [key p₁, key p₂]
      generalize eB (o 1) = j
      fin_cases j <;> simp [Fin.sum_univ_three, bern, p₁, p₂, u] <;> norm_num
    · simp only [fk_PC, M₁, M₂, forkModel_fkP, forkModel_fkC]
      rw [key p₁, key p₂]
      generalize eC (o 2) = j
      fin_cases j <;> simp [Fin.sum_univ_three, bern, p₁, p₂, u] <;> norm_num
  have h := hid M₁ M₂ (forkModel_pos D eA eB eC p₁ u hp₁ hs₁ hu0 hu1)
    (forkModel_pos D eA eB eC p₂ u hp₂ hs₂ hu0 hu1) hagree
    (phasePt (phaseBase D 0) (eB.symm 1) (eC.symm 1))
  simp only [fk_PBC, M₁, M₂, forkModel_fkP, forkModel_fkB, forkModel_fkC, phasePt_one, phasePt_two,
    Equiv.apply_symm_apply] at h
  have k2 : ∀ q : Fin 3 → ℝ, ∑ a : D.Dom 0, q (eA a) * bern (u (eA a)) 1 * bern (u (eA a)) 1 =
      ∑ i, q i * bern (u i) 1 * bern (u i) 1 :=
    fun q => eA.sum_comp (fun i => q i * bern (u i) 1 * bern (u i) 1)
  rw [k2 p₁, k2 p₂] at h
  simp [Fin.sum_univ_three, bern, p₁, p₂, u] at h
  norm_num at h

/-- The `(3,2,2)` domain. -/
def dom322 : ObsDomain (Fin 3) where
  Dom v := Fin (if v = 0 then 3 else 2)
  fin _ := inferInstance
  dec _ := inferInstance
  nonempty v := ⟨⟨0, by split_ifs <;> norm_num⟩⟩

lemma dom322_card (v : Fin 3) : Fintype.card (dom322.Dom v) = if v = 0 then 3 else 2 :=
  Fintype.card_fin _

/-- **Exact domain characterisation of a small-domain-only identity.**  For every domain with all
`|D_v| ≥ 2`: `P(B, C)` is identifiable from `{P_A(B,C), P(B), P(C)}` on the fork iff `|A| = 2`. -/
theorem fork_PGIdentifiableOn_iff (D : ObsDomain (Fin 3)) (h2 : ∀ v, 2 ≤ Fintype.card (D.Dom v)) :
    PGIdentifiableOn forkGraph D forkInputs ({1, 2} : Finset (Fin 3)) ∅ ↔
      Fintype.card (D.Dom 0) = 2 := by
  constructor
  · intro hid
    by_contra hne
    have h3 : 3 ≤ Fintype.card (D.Dom 0) := by have := h2 0; omega
    refine not_PGIdentifiableOn_of_le (D := dom322) (fun v => ?_)
      (fork_not_PGIdentifiableOn_322 dom322 (by rw [dom322_card]; rfl) (by rw [dom322_card]; rfl)
        (by rw [dom322_card]; rfl)) hid
    rw [dom322_card]
    fin_cases v
    · simpa using h3
    · simpa using h2 1
    · simpa using h2 2
  · exact fork_PGIdentifiableOn D

/-- Hence not identifiable on all domains: fixed-domain identifiability strictly exceeds
all-domain identifiability, for general targets, over ALL positive models (not only generically). -/
theorem fork_not_PGIdentifiable :
    ¬ PGIdentifiable forkGraph forkInputs ({1, 2} : Finset (Fin 3)) ∅ := fun h =>
  fork_not_PGIdentifiableOn_322 dom322 (by rw [dom322_card]; rfl) (by rw [dom322_card]; rfl)
    (by rw [dom322_card]; rfl) (PGIdentifiableOn_of_PGIdentifiable h dom322)

end Fork

/-! ## Part 6: the general bilinear (Segre-pencil) rule

Generalises `collider_unique_of_pencil` (GenericCriterion, Part G) from the collider to an arbitrary
bilinear block system.  Every positive model `M` carries two blocks of unknowns `u M : α → ℝ`,
`w M : β → ℝ` (e.g. the atom tables of two districts, or `P(W)` and `P(T)` for the collider); the inputs
determine bilinear equations `bᵢ = ∑ Bᵢ(a, c) u_a w_c + ∑ Lᵢ(a) u_a + ∑ Rᵢ(c) w_c` and the target
`τ = ∑ T(a, c) u_a w_c + ∑ T₁(a) u_a + ∑ T₂(c) w_c`, all coefficients input-determined.

Writing a second solution as `(u₁ + δu, w₁ + δw)` and setting `u' := u₁ + δu`, the difference of the
equations is `B(δu, w₁) + B(u', δw) + L δu + R δw`: **linear in `(δu, δw)` for fixed `u'`** (a pencil
of linear maps parametrised by the other model's first block, i.e. a point of the Segre variety).
`pinned_of_pencil`: if for every `u'` that a positive model can realise the target difference lies in
the row space of this linear map (in particular, if the map is injective — the Segre-type uniqueness
condition), then the target is pinned at `M₁`.  Requiring it at every `M₁` gives fixed-domain
identifiability (`PGIdentifiableOn_of_pencil`).  For the collider the condition is the hypothesis of
`collider_unique_of_pencil`; at `|S| ≥ |W| + |T|` it holds on a dense open set of `M₁` (ColliderLaw). -/

section Pencil

open GenericID

variable {G : SemiMarkovianGraph V U} {D : ObsDomain V} {𝒟 : Finset (Finset V × Finset V)}

/-- Bilinear form with linear parts. -/
def bil {α β : Type*} [Fintype α] [Fintype β] (B : α → β → ℝ) (L : α → ℝ) (R : β → ℝ)
    (u : α → ℝ) (w : β → ℝ) : ℝ :=
  ∑ a, ∑ c, B a c * u a * w c + ∑ a, L a * u a + ∑ c, R c * w c

/-- The pencil identity: `bil(u₂, w₂) − bil(u₁, w₁) = B(u₂ − u₁, w₁) + B(u₂, w₂ − w₁) + …`. -/
lemma bil_sub {α β : Type*} [Fintype α] [Fintype β] (B : α → β → ℝ) (L : α → ℝ) (R : β → ℝ)
    (u₁ u₂ : α → ℝ) (w₁ w₂ : β → ℝ) :
    bil B L R u₂ w₂ - bil B L R u₁ w₁ =
      ∑ a, ∑ c, B a c * (u₂ a - u₁ a) * w₁ c + ∑ a, ∑ c, B a c * u₂ a * (w₂ c - w₁ c) +
        ∑ a, L a * (u₂ a - u₁ a) + ∑ c, R c * (w₂ c - w₁ c) := by
  unfold bil
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  ring

/-- **Segre-pencil rule (pinning at one model).** -/
theorem pinned_of_pencil {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    (B : CausalModel G D → ι → α → β → ℝ) (L : CausalModel G D → ι → α → ℝ)
    (R : CausalModel G D → ι → β → ℝ) (b : CausalModel G D → ι → ℝ)
    (T : CausalModel G D → α → β → ℝ) (T₁ : CausalModel G D → α → ℝ) (T₂ : CausalModel G D → β → ℝ)
    (u : CausalModel G D → α → ℝ) (w : CausalModel G D → β → ℝ) (τ : CausalModel G D → ℝ)
    (hB : InputDetermined G D 𝒟 B) (hL : InputDetermined G D 𝒟 L) (hR : InputDetermined G D 𝒟 R)
    (hb : InputDetermined G D 𝒟 b) (hT : InputDetermined G D 𝒟 T) (hT₁ : InputDetermined G D 𝒟 T₁)
    (hT₂ : InputDetermined G D 𝒟 T₂)
    (hsys : ∀ M : CausalModel G D, M.IsPositive → ∀ i, b M i = bil (B M i) (L M i) (R M i) (u M) (w M))
    (htgt : ∀ M : CausalModel G D, M.IsPositive → τ M = bil (T M) (T₁ M) (T₂ M) (u M) (w M))
    {M₁ : CausalModel G D} (hpos₁ : M₁.IsPositive)
    (hpencil : ∀ M : CausalModel G D, M.IsPositive → ∀ (du : α → ℝ) (dw : β → ℝ),
      (∀ i, ∑ a, ∑ c, B M₁ i a c * du a * w M₁ c + ∑ a, ∑ c, B M₁ i a c * u M a * dw c +
          ∑ a, L M₁ i a * du a + ∑ c, R M₁ i c * dw c = 0) →
      ∑ a, ∑ c, T M₁ a c * du a * w M₁ c + ∑ a, ∑ c, T M₁ a c * u M a * dw c +
          ∑ a, T₁ M₁ a * du a + ∑ c, T₂ M₁ c * dw c = 0) :
    ∀ M₂ : CausalModel G D, M₂.IsPositive →
      (∀ p ∈ 𝒟, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs) → τ M₁ = τ M₂ := by
  intro M₂ hpos₂ heq
  have eB := hB M₁ M₂ hpos₁ hpos₂ heq
  have eL := hL M₁ M₂ hpos₁ hpos₂ heq
  have eR := hR M₁ M₂ hpos₁ hpos₂ heq
  have eb := hb M₁ M₂ hpos₁ hpos₂ heq
  have eT := hT M₁ M₂ hpos₁ hpos₂ heq
  have eT₁ := hT₁ M₁ M₂ hpos₁ hpos₂ heq
  have eT₂ := hT₂ M₁ M₂ hpos₁ hpos₂ heq
  have key := hpencil M₂ hpos₂ (fun a => u M₂ a - u M₁ a) (fun c => w M₂ c - w M₁ c) (by
    intro i
    have h1 := hsys M₁ hpos₁ i
    have h2 := hsys M₂ hpos₂ i
    rw [← eB, ← eL, ← eR, ← eb] at h2
    have := bil_sub (B M₁ i) (L M₁ i) (R M₁ i) (u M₁) (u M₂) (w M₁) (w M₂)
    linarith)
  have h1 := htgt M₁ hpos₁
  have h2 := htgt M₂ hpos₂
  rw [← eT, ← eT₁, ← eT₂] at h2
  have := bil_sub (T M₁) (T₁ M₁) (T₂ M₁) (u M₁) (u M₂) (w M₁) (w M₂)
  linarith

/-- **Segre-pencil rule, fixed-domain form.**  If the pencil condition holds at every positive `M₁`
(for every target entry), the target is identifiable on `D` over all positive models. -/
theorem PGIdentifiableOn_of_pencil {X Y : Finset V}
    (hcert : ∀ obs, ∃ (ι α β : Type) (_ : Fintype ι) (_ : Fintype α) (_ : Fintype β)
      (B : CausalModel G D → ι → α → β → ℝ) (L : CausalModel G D → ι → α → ℝ)
      (R : CausalModel G D → ι → β → ℝ) (b : CausalModel G D → ι → ℝ)
      (T : CausalModel G D → α → β → ℝ) (T₁ : CausalModel G D → α → ℝ) (T₂ : CausalModel G D → β → ℝ)
      (u : CausalModel G D → α → ℝ) (w : CausalModel G D → β → ℝ),
      InputDetermined G D 𝒟 B ∧ InputDetermined G D 𝒟 L ∧ InputDetermined G D 𝒟 R ∧
      InputDetermined G D 𝒟 b ∧ InputDetermined G D 𝒟 T ∧ InputDetermined G D 𝒟 T₁ ∧
      InputDetermined G D 𝒟 T₂ ∧
      (∀ M : CausalModel G D, M.IsPositive → ∀ i, b M i = bil (B M i) (L M i) (R M i) (u M) (w M)) ∧
      (∀ M : CausalModel G D, M.IsPositive → M.QXY X Y obs = bil (T M) (T₁ M) (T₂ M) (u M) (w M)) ∧
      ∀ M₁ : CausalModel G D, M₁.IsPositive → ∀ M : CausalModel G D, M.IsPositive →
        ∀ (du : α → ℝ) (dw : β → ℝ),
        (∀ i, ∑ a, ∑ c, B M₁ i a c * du a * w M₁ c + ∑ a, ∑ c, B M₁ i a c * u M a * dw c +
            ∑ a, L M₁ i a * du a + ∑ c, R M₁ i c * dw c = 0) →
        ∑ a, ∑ c, T M₁ a c * du a * w M₁ c + ∑ a, ∑ c, T M₁ a c * u M a * dw c +
            ∑ a, T₁ M₁ a * du a + ∑ c, T₂ M₁ c * dw c = 0) :
    PGIdentifiableOn G D 𝒟 X Y := by
  intro M₁ M₂ h₁ h₂ heq obs
  obtain ⟨ι, α, β, _, _, _, B, L, R, b, T, T₁, T₂, u, w, hB, hL, hR, hb, hT, hT₁, hT₂, hsys, htgt,
    hpen⟩ := hcert obs
  exact pinned_of_pencil B L R b T T₁ T₂ u w (fun M => M.QXY X Y obs) hB hL hR hb hT hT₁ hT₂ hsys htgt
    h₁ (hpen M₁ h₁) M₂ h₂ heq

/-- **Abstract two-copy (Rabinowitsch) certificate.**  If a polynomial identity
`1 = ∑ₖ hₖ gₖ + H · (1 − t·Δ)` holds for every `t`, and all `gₖ` vanish, then `Δ = 0`.  This is the
soundness core of the exact two-copy Nullstellensatz certificate used by `strict_ns.py`
(`gₖ` = input differences and sink relations of two atom copies, `Δ` = target difference). -/
theorem eq_of_rabinowitsch {ι : Type*} [Fintype ι] (g : ι → ℝ) (Δ : ℝ) (h : ℝ → ι → ℝ) (H : ℝ → ℝ)
    (hid : ∀ t, 1 = ∑ k, h t k * g k + H t * (1 - t * Δ)) (hg : ∀ k, g k = 0) : Δ = 0 := by
  by_contra hΔ
  have := hid Δ⁻¹
  simp only [hg, mul_zero, Finset.sum_const_zero, zero_add, inv_mul_cancel₀ hΔ, sub_self] at this
  norm_num at this

open GenericID.Criterion in
/-- **The collider is an instance of the general pencil rule.**  Re-derivation of
`collider_pinned_PW_of_pencil` from `pinned_of_pencil`: blocks `u = P(W)`, `w = P(T)`, bilinear
equations `P(S)(s) = ∑ K(w,t,s) u_w w_t` plus the normalisation row `∑ u = 1`, target `P(W)(w₀)`. -/
theorem collider_pinned_PW_via_pencil {D : ObsDomain (Fin 3)} {M₁ : CausalModel colliderGraph D}
    (hpos₁ : M₁.IsPositive)
    (hpen : ∀ p' : D.Dom 0 → ℝ, (∀ w, 0 < p' w) → ∑ w, p' w = 1 →
      ∀ (a : D.Dom 0 → ℝ) (y : D.Dom 1 → ℝ), ∑ w, a w = 0 →
      (∀ s, ∑ w, ∑ t, colK M₁ w t s * (a w * colPT M₁ t + p' w * y t) = 0) → a = 0 ∧ y = 0) :
    PinnedAt colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ M₁ := by
  intro M₂ hpos₂ hag obs
  have hdo : ∀ {N₁ N₂ : CausalModel colliderGraph D},
      (∀ p ∈ colliderInputs, ∀ o, N₁.QXY p.1 p.2 o = N₂.QXY p.1 p.2 o) → ∀ w t s, colK N₂ w t s = colK N₁ w t s :=
    fun h => col_K_of_agree (h (({2} : Finset (Fin 3)), ({0, 1} : Finset (Fin 3))) (by simp [colliderInputs]))
  refine pinned_of_pencil (𝒟 := colliderInputs) (ι := Option (D.Dom 2)) (α := D.Dom 0) (β := D.Dom 1)
    (fun M i a c => i.elim 0 (fun s => colK M a c s)) (fun _ i _ => i.elim 1 (fun _ => 0)) (fun _ _ _ => 0)
    (fun M i => i.elim 1 (fun s => M.QXY ({2} : Finset (Fin 3)) ∅ (phasePt (phaseBase D 0) (phaseBase D 1) s)))
    (fun _ _ _ => 0) (fun _ a => if a = obs 0 then 1 else 0) (fun _ _ => 0)
    (fun M => colPW M) (fun M => colPT M) (fun M => M.QXY ({0} : Finset (Fin 3)) ∅ obs)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hpos₁ ?_ M₂ hpos₂ hag
  · intro N₁ N₂ _ _ h; funext i a c; cases i with
    | none => rfl
    | some s => exact (hdo h a c s).symm
  · intro _ _ _ _ _; rfl
  · intro _ _ _ _ _; rfl
  · intro N₁ N₂ _ _ h; funext i; cases i with
    | none => rfl
    | some s => exact h (({2} : Finset (Fin 3)), (∅ : Finset (Fin 3))) (by simp [colliderInputs]) _
  · intro _ _ _ _ _; rfl
  · intro _ _ _ _ _; rfl
  · intro _ _ _ _ _; rfl
  · intro M _ i
    cases i with
    | none => simp [bil, col_sum_PW]
    | some s =>
      simp only [Option.elim, bil, mul_zero, Finset.sum_const_zero, add_zero, zero_mul]
      rw [col_PS, phasePt_two]
      apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro c _; ring
  · intro M _
    simp only [bil, zero_mul, Finset.sum_const_zero, zero_add, add_zero, ite_mul, one_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [col_PW]
  · intro M hM du dw hrows
    have hsa : ∑ a, du a = 0 := by simpa [Option.elim] using hrows none
    have hs : ∀ s, ∑ w, ∑ t, colK M₁ w t s * (du w * colPT M₁ t + colPW M w * dw t) = 0 := by
      intro s
      have := hrows (some s)
      simp only [Option.elim, zero_mul, Finset.sum_const_zero, add_zero] at this
      rw [← this, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro c _; ring
    obtain ⟨h0, -⟩ := hpen (colPW M) (fun w => M.Q_pos_of_isPositive hM _ _) (col_sum_PW M) du dw hsa hs
    simp [h0]

end Pencil

end FixedDomainGeneral
end Causality

