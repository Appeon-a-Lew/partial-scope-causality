import Causality.MultiInputSingleCComp
import Causality.GenericIdentifiabilityCounterexamples

/-!
# Fixed-domain identifiability of a single c-component `Q[S]` (quadrants Q2 / Q4)

Main results (no `sorry`, no `native_decide`):

1. **Domain pullback / anti-monotonicity** (`PGIdentifiableOn_of_surj`, `PGIdentifiableOn_anti`):
   for ANY graph, ANY input family and ANY target `Q(X,Y)`, if `D ↠ E` vertexwise (equivalently
   `|E_v| ≤ |D_v|` for all `v`), then identifiability on `D` implies identifiability on `E`.
   Non-identifiability therefore propagates from small domains to all larger ones.
   Construction: each `v` draws its `E`-value with the `E`-kernel and then a uniform point of the
   fibre; `Q` and `Q(X,Y)` get multiplied by input-independent positive fibre factors.
2. **Case 4 is the large-domain limit of Case 3** (`PGIdentifiable_iff_forall_uniform`,
   `PGIdentifiable_iff_eventually`): `PGIdentifiable G 𝒟 X Y ↔ ∀ k, PGIdentifiableOn G (Fin (k+1))^V …`,
   and non-identifiability on one domain persists on every larger domain.
   With `PGIdentifiable_multi_iff`: no good input ⇒ non-identifiable on every sufficiently large
   domain (`not_PGIdOn_eventually_of_no_good`).
3. **Parent-visibility on every domain of size ≥ 2** (`not_PGIdOn_of_no_cover`): for ANY family.
4. **Single-input fixed-domain completeness** (`single_not_PGIdOn_of_card_ge`,
   `single_PGIdOn_iff_of_no_mediator`): a single input `(X,Y)` identifies `Q[S]` on `D` iff
   `GoodInput`, for every `D` with all `|D_v| ≥ 2` when the input has no hidden mediators
   (`An_{G[V∖Y]}(X) = X`); in general for every `D` above an explicit routing threshold on the
   hidden mediators (`liftedDom`).
5. **Edge-deletion monotonicity** (`PGIdentifiableOn_of_subgraph`): fixed-domain ID in `G` implies
   fixed-domain ID in every directed-edge subgraph (non-ID certificates from submodels).
6. **Phase graph, minimum number of inputs from the pool `phaseInputs`** (Q4), class 3 boundary
   (`phase_plusWS_PGIdOn_iff`), class 2 never ID (`class2_not_PGIdOn_ge2`).
7. **Marginal redundancy / glue** (`PGIdentifiableOn_insert_marginal`, `PGIdentifiableOn_iff_forall_pinned`).
8. **Binary hidden mediators**: mediator cutting (`single_not_PGIdOn_of_cut`), the phase-core embedding in an
   arbitrary graph (`phaseCore_not_PGIdOn`), and the combined characterisation
   `single_PGIdOn_iff_of_reducible`.
9. **The `W ↔ T` phase variant** (`phase2_not_PGIdOn`): exact binary witness agreeing on all 15 non-good inputs.
-/

open scoped BigOperators

namespace Causality
namespace FixedDomainQS

open PartialScope SingleInputLatProj MultiInputSingleCComp

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-! ### 1. Pullback of models along vertexwise surjections -/

section Pullback

variable {D E : ObsDomain V} (π : ∀ v, D.Dom v → E.Dom v)

/-- Push an assignment on `D` to `E`. -/
def piObs (o : ObsAssign D) : ObsAssign E := fun v => π v (o v)

/-- Fibre size `|π_v⁻¹(π_v x)|` as a real number. -/
noncomputable def fib (v : V) (x : D.Dom v) : ℝ :=
  ((Finset.univ.filter (fun y => π v y = π v x)).card : ℝ)

lemma fib_pos (v : V) (x : D.Dom v) : 0 < fib π v x := by
  unfold fib
  have : x ∈ Finset.univ.filter (fun y => π v y = π v x) := by simp
  exact_mod_cast Finset.card_pos.mpr ⟨x, this⟩

lemma piObs_update (o : ObsAssign D) (v : V) (x : D.Dom v) :
    piObs π (Function.update o v x) = Function.update (piObs π o) v (π v x) := by
  funext w
  by_cases h : w = v
  · subst h; simp [piObs]
  · simp [piObs, Function.update_of_ne h]

/-- Fibre-wise sum: `∑_x g(π x) / |fibre(x)| = ∑_e g e` for surjective `π_v`. -/
lemma sum_div_fib (hπ : ∀ v, Function.Surjective (π v)) (v : V) (g : E.Dom v → ℝ) :
    ∑ x : D.Dom v, g (π v x) / fib π v x = ∑ e : E.Dom v, g e := by
  rw [← Finset.sum_fiberwise Finset.univ (π v) (fun x => g (π v x) / fib π v x)]
  apply Finset.sum_congr rfl
  intro e _
  have hcard : ((Finset.univ.filter (fun y => π v y = e)).card : ℝ) ≠ 0 := by
    obtain ⟨x, hx⟩ := hπ v e
    have : x ∈ Finset.univ.filter (fun y => π v y = e) := by simp [hx]
    exact_mod_cast (Finset.card_pos.mpr ⟨x, this⟩).ne'
  have hterm : ∀ x ∈ Finset.univ.filter (fun y => π v y = e),
      g (π v x) / fib π v x = g e / ((Finset.univ.filter (fun y => π v y = e)).card : ℝ) := by
    intro x hx
    have hx' : π v x = e := (Finset.mem_filter.mp hx).2
    unfold fib
    rw [hx']
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  field_simp

variable (hπ : ∀ v, Function.Surjective (π v))
variable {G : SemiMarkovianGraph V U}

/-- The pulled-back model on `D`: `p'(x | o, l) = p(π x | π o, l) / |fibre(x)|`. -/
noncomputable def pullModel (M : CausalModel G E) : CausalModel G D where
  DomU := M.DomU
  finU := M.finU
  decU := M.decU
  nonemptyU := M.nonemptyU
  pU := M.pU
  pU_nonneg := M.pU_nonneg
  pU_sum_one := M.pU_sum_one
  pV v o l := M.pV v (piObs π o) l / fib π v (o v)
  pV_nonneg v o l := div_nonneg (M.pV_nonneg _ _ _) (fib_pos π v _).le
  pV_local v o₁ o₂ l₁ l₂ hv hpa hl := by
    have h := M.pV_local v (piObs π o₁) (piObs π o₂) l₁ l₂ (by simp [piObs, hv])
      (fun w hw => by simp [piObs, hpa w hw]) hl
    rw [h, hv]
  pV_sum_one v o l := by
    have := sum_div_fib π hπ v (fun e => M.pV v (Function.update (piObs π o) v e) l)
    simp only [piObs_update, Function.update_self] at this ⊢
    rw [this]
    exact M.pV_sum_one v (piObs π o) l

lemma pullModel_Q (M : CausalModel G E) (S : Finset V) (o : ObsAssign D) :
    (pullModel π hπ M).Q S o = M.Q S (piObs π o) / ∏ v ∈ S, fib π v (o v) := by
  unfold CausalModel.Q
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro l _
  simp only [pullModel]
  rw [Finset.prod_div_distrib]
  ring

lemma pullModel_isPositive {M : CausalModel G E} (hM : M.IsPositive) :
    (pullModel π hπ M).IsPositive := by
  intro o
  unfold CausalModel.Pobs
  rw [pullModel_Q]
  exact div_pos (hM _) (Finset.prod_pos (fun v _ => fib_pos π v _))

/-- Pi-type fibre sum with product weights. -/
lemma sum_pi_fibre (H : ObsAssign E → ℝ) (r : ∀ v, D.Dom v → ℝ) :
    ∑ o' : ObsAssign D, H (piObs π o') * ∏ v, r v (o' v) =
      ∑ e : ObsAssign E, H e * ∏ v, ∑ x ∈ Finset.univ.filter (fun y => π v y = e v), r v x := by
  rw [← Finset.sum_fiberwise Finset.univ (piObs π) (fun o' => H (piObs π o') * ∏ v, r v (o' v))]
  apply Finset.sum_congr rfl
  intro e _
  have h1 : ∀ o' ∈ Finset.univ.filter (fun o' => piObs π o' = e),
      H (piObs π o') * ∏ v, r v (o' v) = H e * ∏ v, r v (o' v) := by
    intro o' ho'
    rw [(Finset.mem_filter.mp ho').2]
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  congr 1
  rw [Finset.prod_univ_sum]
  apply Finset.sum_congr
  · ext o'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro rfl v; rfl
    · intro h; funext v; exact h v
  · intro _ _; rfl

lemma agree_indicator (A : Finset V) (o o' : ObsAssign D) :
    (if AgreeOn A o' o then (1 : ℝ) else 0) =
      ∏ v, (if v ∈ A then (if o' v = o v then (1 : ℝ) else 0) else 1) := by
  by_cases h : AgreeOn A o' o
  · rw [if_pos h]
    symm
    apply Finset.prod_eq_one
    intro v _
    by_cases hv : v ∈ A
    · rw [if_pos hv, if_pos (h v hv)]
    · rw [if_neg hv]
  · rw [if_neg h]
    symm
    unfold AgreeOn at h
    push_neg at h
    obtain ⟨v, hv, hne⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    rw [if_pos hv, if_neg hne]

lemma QXY_eq_sum_ite {G' : SemiMarkovianGraph V U} {D' : ObsDomain V} (M : CausalModel G' D')
    (X Y : Finset V) (o : ObsAssign D') :
    M.QXY X Y o = ∑ o', (if AgreeOn (X ∪ Y) o' o then (1 : ℝ) else 0) * M.Q (Finset.univ \ Y) o' := by
  unfold CausalModel.QXY
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro o' _
  split_ifs <;> simp

lemma pullModel_QXY (M : CausalModel G E) (X Y : Finset V) (o : ObsAssign D) :
    (pullModel π hπ M).QXY X Y o = M.QXY X Y (piObs π o) / ∏ v ∈ X \ Y, fib π v (o v) := by
  classical
  rw [QXY_eq_sum_ite, QXY_eq_sum_ite]
  -- weights
  let r : ∀ v, D.Dom v → ℝ := fun v x =>
    (if v ∈ X ∪ Y then (if x = o v then (1 : ℝ) else 0) else 1) *
      (if v ∈ Finset.univ \ Y then 1 / fib π v x else 1)
  have hL : ∀ o' : ObsAssign D,
      (if AgreeOn (X ∪ Y) o' o then (1 : ℝ) else 0) * (pullModel π hπ M).Q (Finset.univ \ Y) o' =
        M.Q (Finset.univ \ Y) (piObs π o') * ∏ v, r v (o' v) := by
    intro o'
    rw [pullModel_Q, agree_indicator]
    simp only [r, Finset.prod_mul_distrib]
    have hfib : (∏ v ∈ Finset.univ \ Y, fib π v (o' v))⁻¹ =
        ∏ v, (if v ∈ Finset.univ \ Y then 1 / fib π v (o' v) else 1) := by
      rw [← Finset.prod_inv_distrib, Finset.prod_ite]
      simp only [Finset.prod_const_one, mul_one, one_div]
      congr 1
      ext v; simp
    rw [div_eq_mul_inv, hfib]
    ring
  rw [Finset.sum_congr rfl (fun o' _ => hL o'), sum_pi_fibre]
  -- evaluate the inner fibre sums
  have hin : ∀ (e : ObsAssign E) (v : V),
      ∑ x ∈ Finset.univ.filter (fun y => π v y = e v), r v x =
        (if v ∈ X ∪ Y then (if π v (o v) = e v then (1 : ℝ) else 0) *
            (if v ∈ Finset.univ \ Y then 1 / fib π v (o v) else 1) else 1) := by
    intro e v
    by_cases hA : v ∈ X ∪ Y
    · simp only [r, if_pos hA, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq' (Finset.univ.filter (fun y => π v y = e v)) (o v)]
      by_cases he : π v (o v) = e v
      · simp [he]
      · simp [he]
    · have hT : v ∈ Finset.univ \ Y := by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
        intro hY; exact hA (Finset.mem_union_right _ hY)
      simp only [r, if_neg hA, if_pos hT, one_mul]
      have hfe : ∀ x ∈ Finset.univ.filter (fun y => π v y = e v),
          1 / fib π v x = 1 / ((Finset.univ.filter (fun y => π v y = e v)).card : ℝ) := by
        intro x hx
        unfold fib; rw [(Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl hfe, Finset.sum_const, nsmul_eq_mul]
      have hne : ((Finset.univ.filter (fun y => π v y = e v)).card : ℝ) ≠ 0 := by
        obtain ⟨x, hx⟩ := hπ v (e v)
        have : x ∈ Finset.univ.filter (fun y => π v y = e v) := by simp [hx]
        exact_mod_cast (Finset.card_pos.mpr ⟨x, this⟩).ne'
      field_simp
  simp_rw [hin]
  -- factor out the constant
  have hsplit : ∀ e : ObsAssign E,
      ∏ v, (if v ∈ X ∪ Y then (if π v (o v) = e v then (1 : ℝ) else 0) *
          (if v ∈ Finset.univ \ Y then 1 / fib π v (o v) else 1) else 1) =
        (if AgreeOn (X ∪ Y) e (piObs π o) then (1 : ℝ) else 0) *
          (∏ v ∈ X \ Y, fib π v (o v))⁻¹ := by
    intro e
    have hc : (∏ v ∈ X \ Y, fib π v (o v))⁻¹ =
        ∏ v, (if v ∈ X ∪ Y then (if v ∈ Finset.univ \ Y then 1 / fib π v (o v) else 1) else 1) := by
      rw [← Finset.prod_inv_distrib]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, ← Finset.prod_filter]
      apply Finset.prod_congr
      · ext v; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union]; tauto
      · intro v _; simp
    rw [hc, agree_indicator, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro v _
    by_cases hA : v ∈ X ∪ Y
    · simp only [if_pos hA, piObs]
      split_ifs <;> simp_all
    · simp only [if_neg hA, mul_one]
  simp_rw [hsplit]
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- **Pullback theorem.** Identifiability on `D` implies identifiability on `E` whenever every
`π_v : D_v → E_v` is surjective. -/
theorem PGIdentifiableOn_of_surj (π : ∀ v, D.Dom v → E.Dom v)
    (hπ : ∀ v, Function.Surjective (π v)) {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    (h : PGIdentifiableOn G D 𝒟 X Y) : PGIdentifiableOn G E 𝒟 X Y := by
  intro M₁ M₂ h₁ h₂ heq e
  let o : ObsAssign D := fun v => (hπ v (e v)).choose
  have ho : piObs π o = e := by funext v; exact (hπ v (e v)).choose_spec
  have hagree : ∀ p ∈ 𝒟, ∀ obs, (pullModel π hπ M₁).QXY p.1 p.2 obs =
      (pullModel π hπ M₂).QXY p.1 p.2 obs := by
    intro p hp obs
    rw [pullModel_QXY, pullModel_QXY, heq p hp]
  have := h (pullModel π hπ M₁) (pullModel π hπ M₂) (pullModel_isPositive π hπ h₁)
    (pullModel_isPositive π hπ h₂) hagree o
  rw [pullModel_QXY, pullModel_QXY, ho] at this
  have hpos : 0 < ∏ v ∈ X \ Y, fib π v (o v) := Finset.prod_pos (fun v _ => fib_pos π v _)
  field_simp at this
  exact this

end Pullback

/-! ### 2. Anti-monotonicity in domain sizes, and Case 4 as the large-domain limit -/

section Anti

variable {G : SemiMarkovianGraph V U}

lemma exists_surj_of_card_le {D E : ObsDomain V}
    (h : ∀ v, Fintype.card (E.Dom v) ≤ Fintype.card (D.Dom v)) :
    ∃ π : ∀ v, D.Dom v → E.Dom v, ∀ v, Function.Surjective (π v) := by
  classical
  have he : ∀ v, Nonempty (E.Dom v ↪ D.Dom v) := fun v => Function.Embedding.nonempty_of_card_le (h v)
  refine ⟨fun v => Function.invFun (he v).some, fun v => ?_⟩
  exact Function.invFun_surjective (he v).some.injective

/-- **Anti-monotonicity.** Fixed-domain identifiability is inherited by every domain that is
vertexwise no larger. -/
theorem PGIdentifiableOn_anti {D E : ObsDomain V}
    (h : ∀ v, Fintype.card (E.Dom v) ≤ Fintype.card (D.Dom v))
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    (hid : PGIdentifiableOn G D 𝒟 X Y) : PGIdentifiableOn G E 𝒟 X Y := by
  obtain ⟨π, hπ⟩ := exists_surj_of_card_le h
  exact PGIdentifiableOn_of_surj π hπ hid

/-- Contrapositive: non-identifiability propagates to every vertexwise larger domain. -/
theorem not_PGIdentifiableOn_mono {D E : ObsDomain V}
    (h : ∀ v, Fintype.card (E.Dom v) ≤ Fintype.card (D.Dom v))
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    (hn : ¬ PGIdentifiableOn G E 𝒟 X Y) : ¬ PGIdentifiableOn G D 𝒟 X Y :=
  fun hid => hn (PGIdentifiableOn_anti h hid)

/-- **Case 4 = large-domain limit of Case 3.** Identifiability on all finite domains is the same
as identifiability on every uniform domain `Fin (k+1)`. -/
theorem PGIdentifiable_iff_forall_uniform {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V} :
    PGIdentifiable G 𝒟 X Y ↔ ∀ k : ℕ, PGIdentifiableOn G (uniformFinDom V k) 𝒟 X Y := by
  constructor
  · intro h k; exact h (uniformFinDom V k)
  · intro h D
    let k : ℕ := ∑ v, Fintype.card (D.Dom v)
    apply PGIdentifiableOn_anti (D := uniformFinDom V k) _ (h k)
    intro v
    simp only [uniformFinDom, Fintype.card_fin]
    have : Fintype.card (D.Dom v) ≤ k :=
      Finset.single_le_sum (f := fun v => Fintype.card (D.Dom v)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ v)
    omega

/-- Non-identifiability on some domain persists on all sufficiently large uniform domains. -/
theorem not_PGIdentifiable_iff_eventually {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V} :
    ¬ PGIdentifiable G 𝒟 X Y ↔
      ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ¬ PGIdentifiableOn G (uniformFinDom V k) 𝒟 X Y := by
  constructor
  · intro hn
    rw [PGIdentifiable_iff_forall_uniform] at hn
    push_neg at hn
    obtain ⟨k₀, hk₀⟩ := hn
    refine ⟨k₀, fun k hk => not_PGIdentifiableOn_mono (E := uniformFinDom V k₀) ?_ hk₀⟩
    intro v; simp only [uniformFinDom, Fintype.card_fin]; omega
  · rintro ⟨k₀, hk₀⟩ h
    exact hk₀ k₀ le_rfl (h _)

/-- **No good input ⇒ non-identifiable on every sufficiently large domain** (for single
c-components; combines `PGIdentifiable_multi_iff` with anti-monotonicity). -/
theorem not_PGIdOn_eventually_of_no_good {S : Finset V} (hS : G.IsSingleCComp S)
    {𝒟 : Finset (Finset V × Finset V)} (hDisj : ∀ p ∈ 𝒟, Disjoint p.1 p.2)
    (hno : ¬ ∃ p ∈ 𝒟, GoodInput G S p) :
    ∃ N : V → ℕ, ∀ D : ObsDomain V, (∀ v, N v ≤ Fintype.card (D.Dom v)) →
      ¬ PGIdentifiableOn G D 𝒟 S (Finset.univ \ S) := by
  have hn : ¬ PGIdentifiable G 𝒟 S (Finset.univ \ S) := fun h =>
    hno ((PGIdentifiable_multi_iff hS hDisj).mp h)
  unfold PGIdentifiable at hn
  push_neg at hn
  obtain ⟨D₀, M₁, M₂, h₁, h₂, heq, obs, hne⟩ := hn
  refine ⟨fun v => Fintype.card (D₀.Dom v), fun D hD hid => ?_⟩
  exact hne (PGIdentifiableOn_anti hD hid M₁ M₂ h₁ h₂ heq obs)

/-- **Fixed-domain soundness of `GoodInput`**: a good input identifies `Q[S]` on every domain. -/
theorem PGIdOn_of_good {S : Finset V} (hS : G.IsSingleCComp S)
    {𝒟 : Finset (Finset V × Finset V)} (hDisj : ∀ p ∈ 𝒟, Disjoint p.1 p.2)
    (hgood : ∃ p ∈ 𝒟, GoodInput G S p) (D : ObsDomain V) :
    PGIdentifiableOn G D 𝒟 S (Finset.univ \ S) :=
  (PGIdentifiable_multi_iff hS hDisj).mpr hgood D

/-- **Parent visibility on every domain of size ≥ 2**, for any input family. -/
theorem not_PGIdOn_of_no_cover {S : Finset V} (hS : G.IsSingleCComp S)
    {𝒟 : Finset (Finset V × Finset V)}
    (hno : ∀ p ∈ 𝒟, ¬ (S ⊆ p.1 ∧ paOut G S ⊆ p.1 ∪ p.2))
    (D : ObsDomain V) (hD : ∀ v, 2 ≤ Fintype.card (D.Dom v)) :
    ¬ PGIdentifiableOn G D 𝒟 S (Finset.univ \ S) :=
  not_PGIdentifiableOn_mono (E := binObsDom V) (fun v => by simpa using hD v)
    (not_QPGIdentifiableOn_bin_of_no_parent_covering hS hno)

end Anti

/-! ### 3. Directed-edge subgraphs -/

section Subgraph

/-- A model of a directed-edge subgraph `G'` (same latents) is a model of `G`. -/
def superModel {G G' : SemiMarkovianGraph V U} {D : ObsDomain V}
    (hdir : ∀ a b, G'.dir a b → G.dir a b) (hu : ∀ u v, G'.uHasChild u v → G.uHasChild u v)
    (M : CausalModel G' D) : CausalModel G D where
  DomU := M.DomU
  finU := M.finU
  decU := M.decU
  nonemptyU := M.nonemptyU
  pU := M.pU
  pU_nonneg := M.pU_nonneg
  pU_sum_one := M.pU_sum_one
  pV := M.pV
  pV_nonneg := M.pV_nonneg
  pV_local v o₁ o₂ l₁ l₂ hv hpa hl :=
    M.pV_local v o₁ o₂ l₁ l₂ hv (fun w hw => hpa w (hdir w v hw)) (fun u hu' => hl u (hu u v hu'))
  pV_sum_one := M.pV_sum_one

/-- **Edge-deletion monotonicity of fixed-domain identifiability.** If `Q(X,Y)` is identifiable on
`D` in `G`, it is identifiable on `D` in every subgraph `G'` (fewer directed edges, latent children
contained in those of `G`). Contrapositive: a non-identifiability witness built from submodels
refutes identifiability in `G` (used as the `sub` certificate of the sweeps). -/
theorem PGIdentifiableOn_of_subgraph {G G' : SemiMarkovianGraph V U} {D : ObsDomain V}
    (hdir : ∀ a b, G'.dir a b → G.dir a b) (hu : ∀ u v, G'.uHasChild u v → G.uHasChild u v)
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    (hid : PGIdentifiableOn G D 𝒟 X Y) : PGIdentifiableOn G' D 𝒟 X Y := by
  intro M₁ M₂ h₁ h₂ heq obs
  exact hid (superModel hdir hu M₁) (superModel hdir hu M₂) h₁ h₂ heq obs

end Subgraph

/-! ### 4. Single input on a fixed domain -/

section SingleInput

variable {G : SemiMarkovianGraph V U}

/-- The routing domain of the hedge counterexample: binary on `X`, routing slots on the hidden
mediators `W₁ = An_{G[V∖Y]}(X) ∖ X`, singletons elsewhere. -/
noncomputable abbrev hedgeDom (G : SemiMarkovianGraph V U) (X Y : Finset V) : ObsDomain V :=
  liftedDom (hbRouteData G X Y) (binObsDom (Vlp X)) (fun _ => Bool × Bool)

/-- The class-2 hedge witness lives on `hedgeDom`. -/
theorem single_not_PGIdOn_hedgeDom {X Y S : Finset V} (hS : G.IsSingleCComp S)
    (hDisj : Disjoint X Y) (hSX : S ⊆ X) (hpa : paOut G S ⊆ X ∪ Y)
    (hfalse : ID_Single (latProjGraph G X Y) (S.subtype (· ∈ X)) = false) :
    ¬ PGIdentifiableOn G (hedgeDom G X Y) {(X, Y)} S (Finset.univ \ S) := by
  intro hid
  have hS_lp := isSingleCComp_latProj (Y₁ := Y) hS hSX
  have hcf : (latProjGraph G X Y).HasCForestWitness (S.subtype (· ∈ X)) Finset.univ :=
    exists_cforest_of_ID_Single_In_false (Finset.subset_univ _) hS_lp hfalse
  rcases exists_strictPos_counterexample_of_cforest hS_lp hcf with
    ⟨M₁_lp, M₂_lp, hDomU₁, hDomU₂, hpU₁, hpU₂, hpV₁, hpV₂, hPobs_eq, ⟨obs_lp, hQ_ne⟩⟩
  let R : RouteData G X Y := hbRouteData G X Y
  let DomU_shared : Ulp G X Y → Type := fun _ => Bool × Bool
  rcases lift_strictPos_latProj_model hDisj hSX hpa R (binObsDom (Vlp X)) DomU_shared
      M₁_lp hDomU₁ hpU₁ hpV₁ with ⟨M₁, hpos₁, hQXY₁, hQ₁⟩
  rcases lift_strictPos_latProj_model hDisj hSX hpa R (binObsDom (Vlp X)) DomU_shared
      M₂_lp hDomU₂ hpU₂ hpV₂ with ⟨M₂, hpos₂, hQXY₂, hQ₂⟩
  have hagree : ∀ p ∈ ({(X, Y)} : Finset (Finset V × Finset V)),
      ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs := by
    intro p hp obs
    rw [Finset.mem_singleton.mp hp, hQXY₁ obs, hQXY₂ obs, hPobs_eq]
  let obs : ObsAssign (liftedDom R (binObsDom (Vlp X)) DomU_shared) := extendObs obs_lp
  have hdiff := hid M₁ M₂ hpos₁ hpos₂ hagree obs
  rw [M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl, hQ₁ obs, hQ₂ obs, projObs_extendObs] at hdiff
  exact hQ_ne hdiff

/-- **Single-input fixed-domain completeness above the routing threshold.** -/
theorem single_not_PGIdOn_of_card_ge {X Y S : Finset V} (hS : G.IsSingleCComp S)
    (hDisj : Disjoint X Y) (hSX : S ⊆ X) (hpa : paOut G S ⊆ X ∪ Y)
    (hfalse : ID_Single (latProjGraph G X Y) (S.subtype (· ∈ X)) = false)
    (D : ObsDomain V)
    (hD : ∀ v, Fintype.card ((hedgeDom G X Y).Dom v) ≤ Fintype.card (D.Dom v)) :
    ¬ PGIdentifiableOn G D {(X, Y)} S (Finset.univ \ S) :=
  not_PGIdentifiableOn_mono hD (single_not_PGIdOn_hedgeDom hS hDisj hSX hpa hfalse)

lemma card_hedgeDom_mem {X Y : Finset V} {v : V} (hv : v ∈ X) :
    Fintype.card ((hedgeDom G X Y).Dom v) = 2 := by
  have h : (hedgeDom G X Y).Dom v = Bool := by simp [liftedDom, hv]
  rw [Fintype.card_congr (Equiv.cast h)]
  rfl

lemma card_hedgeDom_not_mem {X Y : Finset V} {v : V} (hv : v ∉ X)
    (hW : v ∉ G.ancIn (Finset.univ \ Y) X \ X) :
    Fintype.card ((hedgeDom G X Y).Dom v) = 1 := by
  classical
  let R := hbRouteData G X Y
  have h : (hedgeDom G X Y).Dom v =
      (RootSlot R (fun _ : Ulp G X Y => Bool × Bool) v ×
        RelaySlot R (binObsDom (Vlp X)) (fun _ : Ulp G X Y => Bool × Bool) v) := by
    simp [liftedDom, hv, R]
  rw [Fintype.card_congr (Equiv.cast h), Fintype.card_prod]
  have h1 : IsEmpty {p : Ulp G X Y // R.biRoot p = Sum.inl v} :=
    ⟨fun p => hW (R.biRoot_fork_mem p.1 v p.2)⟩
  have h2 : IsEmpty {ω : WireIdx G X Y // v ∈ R.nodes ω} :=
    ⟨fun ω => hW (R.nodes_mem ω.1 v ω.2)⟩
  simp only [RootSlot, RelaySlot, Fintype.card_pi, Finset.univ_eq_empty, Finset.prod_empty]
  norm_num

/-- **Single-input fixed-domain characterisation without hidden mediators.** If
`An_{G[V∖Y]}(X) ⊆ X` (nothing is marginalised away inside the ancestral set of `X`), then for
EVERY domain with all sizes `≥ 2`, the single input `(X,Y)` identifies `Q[S]` on `D` iff it is a
`GoodInput`. -/
theorem single_PGIdOn_iff_of_no_mediator {X Y S : Finset V} (hS : G.IsSingleCComp S)
    (hDisj : Disjoint X Y) (hW : G.ancIn (Finset.univ \ Y) X ⊆ X)
    (D : ObsDomain V) (hD : ∀ v, 2 ≤ Fintype.card (D.Dom v)) :
    PGIdentifiableOn G D {(X, Y)} S (Finset.univ \ S) ↔ GoodInput G S (X, Y) := by
  constructor
  · intro hid
    by_contra hng
    by_cases hcov : S ⊆ X ∧ paOut G S ⊆ X ∪ Y
    · have hfalse : ID_Single (latProjGraph G X Y) (S.subtype (· ∈ X)) = false := by
        unfold GoodInput at hng
        simpa [hcov.1, hcov.2] using hng
      refine single_not_PGIdOn_of_card_ge hS hDisj hcov.1 hcov.2 hfalse D (fun v => ?_) hid
      by_cases hv : v ∈ X
      · rw [card_hedgeDom_mem hv]; exact hD v
      · rw [card_hedgeDom_not_mem hv (fun h => (Finset.mem_sdiff.mp h).2 (hW (Finset.mem_sdiff.mp h).1))]
        exact le_trans (by norm_num) (hD v)
    · exact not_PGIdOn_of_no_cover hS (fun p hp => by rw [Finset.mem_singleton.mp hp]; exact hcov) D hD hid
  · intro hg
    exact PGIdOn_of_good hS (fun p hp => by rw [Finset.mem_singleton.mp hp]; exact hDisj)
      ⟨(X, Y), Finset.mem_singleton_self _, hg⟩ D

end SingleInput

/-! ### 5. Phase graph: minimum number of inputs from the pool `phaseInputs` (Q4) -/

section PhaseMin

open GeneralizedQ GenericID

variable {D : ObsDomain (Fin 3)}

/-- `P(W) = (1/2, 1/2)`. -/
noncomputable def hP : Fin 2 → ℝ := ![1/2, 1/2]
lemma hP_pos : ∀ i, 0 < hP i := by intro i; fin_cases i <;> norm_num [hP]
lemma hP_sum : ∑ i, hP i = 1 := by simp [Fin.sum_univ_two, hP]; norm_num

/-- Pair `{P(W,T), P_W(S)}`, model 1: `W ⊥ T`, `S` uniform. -/
noncomputable def pA₁ : FinTables 2 2 2 where
  P := hP
  K := fun _ _ => 1/2
  pS := binS (fun _ _ => 1/2)
  P_pos := hP_pos
  P_sum := hP_sum
  K_pos := by intro i j; norm_num
  K_sum := by intro i; simp [Fin.sum_univ_two]
  pS_pos := binS_pos (by intro i j; norm_num) (by intro i j; norm_num)
  pS_sum := binS_sum _

/-- `q(u,t) = p(S=0 | t, u)` with `q(·,0) = 3/5`, `q(·,1) = 2/5`. -/
noncomputable def qA₂ : Fin 2 → Fin 2 → ℝ := ![![3/5, 2/5], ![3/5, 2/5]]

/-- Pair `{P(W,T), P_W(S)}`, model 2: same `P(W,T)`, different `P(S | do T)`. -/
noncomputable def pA₂ : FinTables 2 2 2 where
  P := hP
  K := fun _ _ => 1/2
  pS := binS qA₂
  P_pos := hP_pos
  P_sum := hP_sum
  K_pos := by intro i j; norm_num
  K_sum := by intro i; simp [Fin.sum_univ_two]
  pS_pos := binS_pos (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [qA₂])
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [qA₂])
  pS_sum := binS_sum _

/-- `K = [[1/3, 2/3], [2/3, 1/3]]`. -/
noncomputable def hK : Fin 2 → Fin 2 → ℝ := ![![1/3, 2/3], ![2/3, 1/3]]
/-- `q(u,t)`: `q(0,0) = 7/10`, `q(0,1) = 6/10`, `q(1,0) = 4/10`, `q(1,1) = 3/10`. -/
noncomputable def qC₂ : Fin 2 → Fin 2 → ℝ := ![![7/10, 6/10], ![4/10, 3/10]]

/-- Pair `{P(T,S), P(W,T)}`, model 1: no confounding, `S` uniform. -/
noncomputable def pC₁ : FinTables 2 2 2 where
  P := hP
  K := hK
  pS := binS (fun _ _ => 1/2)
  P_pos := hP_pos
  P_sum := hP_sum
  K_pos := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [hK]
  K_sum := by intro i; fin_cases i <;> simp [Fin.sum_univ_two, hK] <;> norm_num
  pS_pos := binS_pos (by intro i j; norm_num) (by intro i j; norm_num)
  pS_sum := binS_sum _

/-- Pair `{P(T,S), P(W,T)}`, model 2: confounded perturbation invisible in `P(T,S)`. -/
noncomputable def pC₂ : FinTables 2 2 2 where
  P := hP
  K := hK
  pS := binS qC₂
  P_pos := hP_pos
  P_sum := hP_sum
  K_pos := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [hK]
  K_sum := by intro i; fin_cases i <;> simp [Fin.sum_univ_two, hK] <;> norm_num
  pS_pos := binS_pos (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [qC₂])
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [qC₂])
  pS_sum := binS_sum _

/-- The pair `{P(W,T), P_W(S)}` does not identify `Q[{S}]` when `|W| = |T| = |S| = 2`. -/
theorem phase_pairA_not_PGIdOn (hW : Fintype.card (D.Dom 0) = 2)
    (hT : Fintype.card (D.Dom 1) = 2) (hS : Fintype.card (D.Dom 2) = 2) :
    ¬ PGIdentifiableOn phaseGraph D {({0, 1}, ∅), ({2}, {0})}
      ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) := by
  let eW := Fintype.equivFinOfCardEq hW
  let eT := Fintype.equivFinOfCardEq hT
  let eS := Fintype.equivFinOfCardEq hS
  let θ₁ := PhaseParams.ofFin eW eT eS pA₁
  let θ₂ := PhaseParams.ofFin eW eT eS pA₂
  intro hid
  have hagree : ∀ p ∈ ({({0, 1}, ∅), ({2}, {0})} : Finset (Finset (Fin 3) × Finset (Fin 3))),
      ∀ obs, θ₁.model.QXY p.1 p.2 obs = θ₂.model.QXY p.1 p.2 obs := by
    intro pr hpr obs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpr
    rcases hpr with rfl | rfl
    · rw [ofFin_PWT, ofFin_PWT]; rfl
    · rw [ofFin_PdoWS, ofFin_PdoWS]
      generalize eW (obs 0) = w; generalize eS (obs 2) = s
      fin_cases w <;> fin_cases s <;>
        simp [pA₁, pA₂, Fin.sum_univ_two, hP, binS, qA₂] <;> norm_num
  have h := hid θ₁.model θ₂.model θ₁.model_isPositive θ₂.model_isPositive hagree
    (phasePtTS (eT.symm 0) (eS.symm 0))
  rw [ofFin_target, ofFin_target, phasePtTS_one, phasePtTS_two, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply] at h
  simp [pA₁, pA₂, Fin.sum_univ_two, hP, binS, qA₂] at h
  norm_num at h

/-- The pair `{P(T,S), P(W,T)}` does not identify `Q[{S}]` when `|W| = |T| = |S| = 2`. -/
theorem phase_pairC_not_PGIdOn (hW : Fintype.card (D.Dom 0) = 2)
    (hT : Fintype.card (D.Dom 1) = 2) (hS : Fintype.card (D.Dom 2) = 2) :
    ¬ PGIdentifiableOn phaseGraph D {({1, 2}, ∅), ({0, 1}, ∅)}
      ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) := by
  let eW := Fintype.equivFinOfCardEq hW
  let eT := Fintype.equivFinOfCardEq hT
  let eS := Fintype.equivFinOfCardEq hS
  let θ₁ := PhaseParams.ofFin eW eT eS pC₁
  let θ₂ := PhaseParams.ofFin eW eT eS pC₂
  intro hid
  have hagree : ∀ p ∈ ({({1, 2}, ∅), ({0, 1}, ∅)} : Finset (Finset (Fin 3) × Finset (Fin 3))),
      ∀ obs, θ₁.model.QXY p.1 p.2 obs = θ₂.model.QXY p.1 p.2 obs := by
    intro pr hpr obs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpr
    rcases hpr with rfl | rfl
    · rw [ofFin_PTS, ofFin_PTS]
      generalize eT (obs 1) = t; generalize eS (obs 2) = s
      fin_cases t <;> fin_cases s <;>
        simp [pC₁, pC₂, Fin.sum_univ_two, hP, hK, binS, qC₂] <;> norm_num
    · rw [ofFin_PWT, ofFin_PWT]; rfl
  have h := hid θ₁.model θ₂.model θ₁.model_isPositive θ₂.model_isPositive hagree
    (phasePtTS (eT.symm 0) (eS.symm 0))
  rw [ofFin_target, ofFin_target, phasePtTS_one, phasePtTS_two, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply] at h
  simp [pC₁, pC₂, Fin.sum_univ_two, hP, binS, qC₂] at h
  norm_num at h

lemma PGIdentifiableOn_family_mono {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {𝒟 𝒟' : Finset (Finset V × Finset V)} (h : 𝒟 ⊆ 𝒟') {X Y : Finset V}
    (hid : PGIdentifiableOn G D 𝒟 X Y) : PGIdentifiableOn G D 𝒟' X Y :=
  fun M₁ M₂ h₁ h₂ heq obs => hid M₁ M₂ h₁ h₂ (fun p hp => heq p (h hp)) obs

/-- Every proper subfamily of `phaseInputs` fails on the binary domain. -/
lemma phase_proper_sub_not_bin {𝒟 : Finset (Finset (Fin 3) × Finset (Fin 3))}
    (hsub : 𝒟 ⊆ phaseInputs) (hne : 𝒟 ≠ phaseInputs) :
    ¬ PGIdentifiableOn phaseGraph (uniformFinDom (Fin 3) 1) 𝒟
      ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) := by
  have hc : ∀ v, Fintype.card ((uniformFinDom (Fin 3) 1).Dom v) = 2 := fun v => by simp
  obtain ⟨x, hx, hxD⟩ : ∃ x ∈ phaseInputs, x ∉ 𝒟 := by
    by_contra h; push_neg at h; exact hne (Finset.Subset.antisymm hsub h)
  have hsub' : 𝒟 ⊆ phaseInputs.erase x := fun y hy =>
    Finset.mem_erase.mpr ⟨fun hxy => hxD (hxy ▸ hy), hsub hy⟩
  intro hid
  have hid' := PGIdentifiableOn_family_mono hsub' hid
  simp only [phaseInputs, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · have he : (phaseInputs.erase (({1, 2} : Finset (Fin 3)), (∅ : Finset (Fin 3)))) =
        {({0, 1}, ∅), ({2}, {0})} := by decide
    rw [he] at hid'
    exact phase_pairA_not_PGIdOn (hc 0) (hc 1) (hc 2) hid'
  · have he : phaseInputs.erase (({0, 1} : Finset (Fin 3)), (∅ : Finset (Fin 3))) ⊆ class2Inputs := by
      decide
    exact class2_not_PGIdentifiableOn _ (hc 0) (hc 1) (hc 2) (PGIdentifiableOn_family_mono he hid')
  · have he : (phaseInputs.erase (({2} : Finset (Fin 3)), ({0} : Finset (Fin 3)))) =
        {({1, 2}, ∅), ({0, 1}, ∅)} := by decide
    rw [he] at hid'
    exact phase_pairC_not_PGIdOn (hc 0) (hc 1) (hc 2) hid'

/-- **Q4 on the phase graph.** For every domain with `|W|, |T|, |S| ≥ 2`, a subfamily
`𝒟 ⊆ phaseInputs` identifies `Q[{S}]` iff `𝒟 = phaseInputs` and `|T| = 2`. Hence the minimum
number of inputs from this pool is `3` when `|T| = 2` and does not exist (`∞`) when `|T| ≥ 3`. -/
theorem phase_sub_PGIdOn_iff (D : ObsDomain (Fin 3)) (hW : 2 ≤ Fintype.card (D.Dom 0))
    (hT : 2 ≤ Fintype.card (D.Dom 1)) (hS : 2 ≤ Fintype.card (D.Dom 2))
    {𝒟 : Finset (Finset (Fin 3) × Finset (Fin 3))} (hsub : 𝒟 ⊆ phaseInputs) :
    PGIdentifiableOn phaseGraph D 𝒟 ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) ↔
      𝒟 = phaseInputs ∧ Fintype.card (D.Dom 1) = 2 := by
  constructor
  · intro hid
    have h𝒟 : 𝒟 = phaseInputs := by
      by_contra hne
      refine phase_proper_sub_not_bin hsub hne (PGIdentifiableOn_anti ?_ hid)
      intro v; fin_cases v <;> simpa
    refine ⟨h𝒟, ?_⟩
    subst h𝒟
    rcases (phase_identifiable_iff_card D).mp hid with h | h | h <;> omega
  · rintro ⟨rfl, hT2⟩
    exact (phase_identifiable_iff_card D).mpr (Or.inr (Or.inl hT2.le))

end PhaseMin

/-! ### 6. Class (3) at `(2,3)`: generic ID but NOT fixed-domain ID (degenerate stratum) -/

section Class3Deg

open GeneralizedQ GenericID

/-- A transition matrix `K = P(T | W)` with two proportional columns (a zero `2×2` minor). -/
noncomputable def c23K : Fin 2 → Fin 3 → ℝ := ![![1/6, 2/6, 3/6], ![2/9, 4/9, 3/9]]
/-- An invisible direction of the class-(3) joint linear system at `c23K`. -/
noncomputable def c23δ : Fin 2 → Fin 3 → ℝ := ![![8, -4, 0], ![-6, 3, 0]]

lemma c23_TS : ∀ j : Fin 3, ∑ i, c23K i j * c23δ i j = 0 := by
  intro j; fin_cases j <;> simp [Fin.sum_univ_succ, c23K, c23δ] <;> norm_num
lemma c23_WS : ∀ i : Fin 2, ∑ j, c23K i j * c23δ i j = 0 := by
  intro i; fin_cases i <;> simp [Fin.sum_univ_succ, c23K, c23δ] <;> norm_num
lemma c23_do : ∀ i : Fin 2, ∑ j, c23K i j * ∑ i', c23δ i' j = 0 := by
  intro i; fin_cases i <;> simp [Fin.sum_univ_succ, c23K, c23δ] <;> norm_num
lemma c23_ne : ∑ i, c23δ i 0 ≠ 0 := by norm_num [Fin.sum_univ_succ, c23δ]

/-- Tables of the `(2,3)` degenerate witness. -/
noncomputable def c23τ (c : ℕ) (hc : 0 < c) : FinTables 2 3 c where
  P := fun _ => 1 / 2
  K := c23K
  pS := fun _ _ _ => 1 / (c : ℝ)
  P_pos := fun _ => by norm_num
  P_sum := by simp
  K_pos := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [c23K]
  K_sum := by intro i; fin_cases i <;> simp [Fin.sum_univ_succ, c23K] <;> norm_num
  pS_pos := fun _ _ _ => div_pos one_pos (by exact_mod_cast hc)
  pS_sum := fun _ _ => by
    have : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
    simp [Finset.sum_const, Finset.card_univ]; field_simp

/-- **Class (3) at `(|W|,|T|) = (2,3)` is NOT fixed-domain identifiable**, although it is generically
(globally) identifiable there (`phase_plusWS_pinned_of_minors`): at a positive model whose `K` has a
zero `2×2` minor, the joint linear system has an invisible direction moving the target. -/
theorem phase_plusWS_not_PGIdOn_23 (D : ObsDomain (Fin 3))
    (hW : Fintype.card (D.Dom 0) = 2) (hT : Fintype.card (D.Dom 1) = 3)
    (hS : 2 ≤ Fintype.card (D.Dom 2)) :
    ¬ PGIdentifiableOn phaseGraph D phasePlusWS ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) := by
  let eW := Fintype.equivFinOfCardEq hW
  let eT := Fintype.equivFinOfCardEq hT
  let eS := Fintype.equivFin (D.Dom 2)
  let θ := PhaseParams.ofFin eW eT eS (c23τ (Fintype.card (D.Dom 2)) (by omega))
  apply not_PGIdentifiableOn_of_not_pinned θ.model_isPositive
  apply phase_plusWS_not_pinned_of_dir θ.model_isPositive hS (fun w t => c23δ (eW w) (eT t))
  · intro t
    simp only [θ, ofFin_phaseK]
    exact (eW.sum_comp (fun i => c23K i (eT t) * c23δ i (eT t))).trans (c23_TS _)
  · intro w
    simp only [θ, ofFin_phaseK]
    exact (eT.sum_comp (fun j => c23K (eW w) j * c23δ (eW w) j)).trans (c23_WS _)
  · intro w
    simp only [θ, ofFin_phaseK]
    have inner : ∀ t, ∑ w', c23δ (eW w') (eT t) = ∑ i, c23δ i (eT t) :=
      fun t => eW.sum_comp (fun i => c23δ i (eT t))
    simp_rw [inner]
    exact (eT.sum_comp (fun j => c23K (eW w) j * ∑ i, c23δ i j)).trans (c23_do _)
  · refine ⟨eT.symm 0, ?_⟩
    simp only [Equiv.apply_symm_apply]
    rw [show (∑ w, c23δ (eW w) 0) = ∑ i, c23δ i 0 from eW.sum_comp (fun i => c23δ i 0)]
    exact c23_ne

/-- **Exact fixed-domain boundary of class (3)**: for `|W|, |S| ≥ 2`,
`phaseInputs ∪ {P(W,S)}` identifies `Q[{S}]` on `D` iff `|T| ≤ 2` — in contrast with the generic
boundary `|T| ≤ |W| + [|W| = 2]`. -/
theorem phase_plusWS_PGIdOn_iff (D : ObsDomain (Fin 3)) (hW : 2 ≤ Fintype.card (D.Dom 0))
    (hS : 2 ≤ Fintype.card (D.Dom 2)) :
    PGIdentifiableOn phaseGraph D phasePlusWS ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) ↔
      Fintype.card (D.Dom 1) ≤ 2 := by
  constructor
  · intro hid
    by_contra hT
    push_neg at hT
    refine phase_plusWS_not_PGIdOn_23 (phaseFinDom 1 2 1) (phaseFinDom_card 1 2 1).1
      (phaseFinDom_card 1 2 1).2.1 (by rw [(phaseFinDom_card 1 2 1).2.2]) (PGIdentifiableOn_anti ?_ hid)
    intro v
    fin_cases v
    · exact le_trans (le_of_eq (phaseFinDom_card 1 2 1).1) hW
    · exact le_trans (le_of_eq (phaseFinDom_card 1 2 1).2.1) hT
    · exact le_trans (le_of_eq (phaseFinDom_card 1 2 1).2.2) hS
  · intro hT
    have h := (phase_identifiable_iff_card D).mpr (Or.inr (Or.inl hT))
    exact PGIdentifiableOn_family_mono (Finset.subset_insert _ _) h

end Class3Deg

/-! ### 7. Q4: marginal redundancy (antichain reduction of input families) -/

section Redundancy

variable {G : SemiMarkovianGraph V U} {D : ObsDomain V}

/-- An input that is a marginal `(X', Y)` (`X' ⊆ X`) of another input `(X, Y)` of the family is
redundant, on every fixed domain: it can be added or removed without changing identifiability.
Hence a minimum-size identifying subfamily can always be taken to be an antichain for
`(X', Y) ≤ (X, Y) :⇔ X' ⊆ X`, which bounds its size by `∑_Y C(n - |Y|, ⌊(n - |Y|)/2⌋)`. -/
theorem PGIdentifiableOn_insert_marginal {𝒟 : Finset (Finset V × Finset V)} {X X' Y : Finset V}
    (hmem : (X, Y) ∈ 𝒟) (hsub : X' ⊆ X) (hXY : Disjoint X Y) {A B : Finset V} :
    PGIdentifiableOn G D (insert (X', Y) 𝒟) A B ↔ PGIdentifiableOn G D 𝒟 A B := by
  constructor
  · intro hid M₁ M₂ h₁ h₂ heq obs
    refine hid M₁ M₂ h₁ h₂ ?_ obs
    intro p hp o
    rcases Finset.mem_insert.mp hp with rfl | hp
    · have hZ : X \ X' ⊆ X := Finset.sdiff_subset
      have hX' : X \ (X \ X') = X' := Finset.sdiff_sdiff_eq_self hsub
      have e₁ := GeneralizedQ.QXY_marginal M₁ hZ hXY o
      have e₂ := GeneralizedQ.QXY_marginal M₂ hZ hXY o
      rw [hX'] at e₁ e₂
      rw [← e₁, ← e₂]
      unfold CausalModel.sumOver
      exact Finset.sum_congr rfl (fun o' _ => heq (X, Y) hmem o')
    · exact heq p hp o
  · exact PGIdentifiableOn_family_mono (Finset.subset_insert _ _)

end Redundancy

/-! ### 8. Glue: fixed-domain identifiability = pinning at every positive model -/

section Glue

variable {G : SemiMarkovianGraph V U} {D : ObsDomain V}

/-- `PGIdentifiableOn` is exactly pointwise pinning (`GenericID.PinnedAt`) at EVERY positive model.
So pointwise certificates (left inverse, linear fibre, `pinned_iff_rowspace`, LCF2-type rules) prove
fixed-domain identifiability only if they apply at every positive `M₁`, including degenerate ones;
one non-pinned positive model (`not_pinned_of_mechDir`, explicit witnesses) refutes it. -/
theorem PGIdentifiableOn_iff_forall_pinned {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V} :
    PGIdentifiableOn G D 𝒟 X Y ↔ ∀ M₁ : CausalModel G D, M₁.IsPositive → GenericID.PinnedAt G D 𝒟 X Y M₁ :=
  ⟨fun h M₁ h₁ M₂ h₂ heq => h M₁ M₂ h₁ h₂ heq, fun h M₁ M₂ h₁ h₂ heq => h M₁ h₁ M₂ h₂ heq⟩

end Glue

/-! ### 9. Lifting the binary phase-graph witnesses to every domain of size ≥ 2 -/

section PhaseLift

open GeneralizedQ GenericID

lemma bin3_le (D : ObsDomain (Fin 3)) (hW : 2 ≤ Fintype.card (D.Dom 0))
    (hT : 2 ≤ Fintype.card (D.Dom 1)) (hS : 2 ≤ Fintype.card (D.Dom 2)) :
    ∀ v, Fintype.card ((uniformFinDom (Fin 3) 1).Dom v) ≤ Fintype.card (D.Dom v) := by
  intro v
  fin_cases v
  · exact le_trans (le_of_eq (by simp)) hW
  · exact le_trans (le_of_eq (by simp)) hT
  · exact le_trans (le_of_eq (by simp)) hS

/-- **Class (2) is never fixed-domain identifiable** (`|W|, |T|, |S| ≥ 2`), although it is
generically globally identifiable at `(2,2,≥3)` (Track 3, R-GB). -/
theorem class2_not_PGIdOn_ge2 (D : ObsDomain (Fin 3)) (hW : 2 ≤ Fintype.card (D.Dom 0))
    (hT : 2 ≤ Fintype.card (D.Dom 1)) (hS : 2 ≤ Fintype.card (D.Dom 2)) :
    ¬ PGIdentifiableOn phaseGraph D class2Inputs ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) :=
  not_PGIdentifiableOn_mono (bin3_le D hW hT hS) class2_not_PGIdentifiableOn_binary

/-- The pairs `{P(W,T), P_W(S)}` and `{P(T,S), P(W,T)}` are never fixed-domain identifying. -/
theorem phase_pairs_not_PGIdOn_ge2 (D : ObsDomain (Fin 3)) (hW : 2 ≤ Fintype.card (D.Dom 0))
    (hT : 2 ≤ Fintype.card (D.Dom 1)) (hS : 2 ≤ Fintype.card (D.Dom 2)) :
    ¬ PGIdentifiableOn phaseGraph D {({0, 1}, ∅), ({2}, {0})}
        ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) ∧
    ¬ PGIdentifiableOn phaseGraph D {({1, 2}, ∅), ({0, 1}, ∅)}
        ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) := by
  have hc : ∀ v, Fintype.card ((uniformFinDom (Fin 3) 1).Dom v) = 2 := fun v => by simp
  exact ⟨not_PGIdentifiableOn_mono (bin3_le D hW hT hS) (phase_pairA_not_PGIdOn (hc 0) (hc 1) (hc 2)),
    not_PGIdentifiableOn_mono (bin3_le D hW hT hS) (phase_pairC_not_PGIdOn (hc 0) (hc 1) (hc 2))⟩

end PhaseLift

/-! ### 10. Q1 via mediator cutting: hedges that survive deleting all edges out of the mediators -/

section Cut

/-- `G` with every directed edge leaving `W` deleted (same latents). -/
def cutGraph (G : SemiMarkovianGraph V U) (W : Finset V) : SemiMarkovianGraph V U where
  dir x y := G.dir x y ∧ x ∉ W
  decDir x y := @instDecidableAnd _ _ (G.decDir x y) inferInstance
  uChild₁ := G.uChild₁
  uChild₂ := G.uChild₂
  uChild_ne := G.uChild_ne
  acyclic v h := G.acyclic v (by
    have hlift : ∀ x y, Relation.TransGen (fun p q => G.dir p q ∧ p ∉ W) x y →
        Relation.TransGen G.dir x y := by
      intro x y hxy
      induction hxy with
      | single h' => exact Relation.TransGen.single h'.1
      | tail _ h' ih => exact Relation.TransGen.tail ih h'.1
    exact hlift v v h)

variable {G : SemiMarkovianGraph V U}

/-- The hidden mediators of the input `(X, Y)`. -/
abbrev mediators (G : SemiMarkovianGraph V U) (X Y : Finset V) : Finset V :=
  G.ancIn (Finset.univ \ Y) X \ X

lemma cut_ancIn_subset {X Y : Finset V} (hDisj : Disjoint X Y) :
    (cutGraph G (mediators G X Y)).ancIn (Finset.univ \ Y) X ⊆ X := by
  have hanc : (cutGraph G (mediators G X Y)).IsAncestralIn X (Finset.univ \ Y) := by
    refine ⟨fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hDisj hx⟩, ?_⟩
    intro x hx y hy hdir
    have hxa : x ∈ G.ancIn (Finset.univ \ Y) X :=
      G.ancIn_closed hx (G.subset_ancIn (fun z hz =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hDisj hz⟩) hy) hdir.1
    by_contra hxX
    exact hdir.2 (Finset.mem_sdiff.mpr ⟨hxa, hxX⟩)
  rw [(cutGraph G (mediators G X Y)).ancIn_eq_self_of_isAncestralIn hanc]

lemma isSingleCComp_cut {S W : Finset V} (hS : G.IsSingleCComp S) :
    (cutGraph G W).IsSingleCComp S := hS

lemma paOut_cut_subset {S W : Finset V} : paOut (cutGraph G W) S ⊆ paOut G S := by
  intro p hp
  simp only [paOut, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  obtain ⟨hpS, s, hs, hd⟩ := hp
  exact ⟨hpS, s, hs, hd.1⟩

/-- **Q1 by mediator cutting.** If the input stays non-good after deleting every directed edge out of
its hidden mediators (equivalently: a hedge of the latent projection is already present without the
mediator-induced edges), then it identifies `Q[S]` on NO domain with all sizes `≥ 2`. -/
theorem single_not_PGIdOn_of_cut {X Y S : Finset V} (hS : G.IsSingleCComp S)
    (hDisj : Disjoint X Y)
    (hng : ¬ GoodInput (cutGraph G (mediators G X Y)) S (X, Y))
    (D : ObsDomain V) (hD : ∀ v, 2 ≤ Fintype.card (D.Dom v)) :
    ¬ PGIdentifiableOn G D {(X, Y)} S (Finset.univ \ S) := by
  intro hid
  have hid' : PGIdentifiableOn (cutGraph G (mediators G X Y)) D {(X, Y)} S (Finset.univ \ S) :=
    PGIdentifiableOn_of_subgraph (G := G) (G' := cutGraph G (mediators G X Y))
      (fun a b (h : G.dir a b ∧ a ∉ mediators G X Y) => h.1) (fun u v h => h) hid
  exact hng ((single_PGIdOn_iff_of_no_mediator (isSingleCComp_cut hS) hDisj
    (cut_ancIn_subset hDisj) D hD).mp hid')

/-- **Fixed-domain single-input characterisation, cut form.** Whenever cutting the mediators does not
create a good input (true e.g. if there are no mediators), for EVERY domain with all sizes `≥ 2`:
`(X,Y)` identifies `Q[S]` on `D` iff it is a `GoodInput`. -/
theorem single_PGIdOn_iff_of_cut {X Y S : Finset V} (hS : G.IsSingleCComp S) (hDisj : Disjoint X Y)
    (hcut : GoodInput (cutGraph G (mediators G X Y)) S (X, Y) → GoodInput G S (X, Y))
    (D : ObsDomain V) (hD : ∀ v, 2 ≤ Fintype.card (D.Dom v)) :
    PGIdentifiableOn G D {(X, Y)} S (Finset.univ \ S) ↔ GoodInput G S (X, Y) := by
  constructor
  · intro hid
    by_contra hng
    exact single_not_PGIdOn_of_cut hS hDisj (fun h => hng (hcut h)) D hD hid
  · intro hg
    exact PGIdOn_of_good hS (fun p hp => by rw [Finset.mem_singleton.mp hp]; exact hDisj)
      ⟨(X, Y), Finset.mem_singleton_self _, hg⟩ D

end Cut

/-! ### 11. The `W ↔ T` variant of the phase graph: exact binary witness -/

section Phase2

open GeneralizedQ

/-- `phase2Graph`: `W → T → S` with `W ↔ T` (latent 0) and `W ↔ S` (latent 1). -/
def phase2Graph : SemiMarkovianGraph (Fin 3) (Fin 2) where
  dir x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)
  decDir x y := inferInstanceAs (Decidable ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)))
  uChild₁ _ := 0
  uChild₂ u := if u = 0 then 1 else 2
  uChild_ne u := by fin_cases u <;> decide
  acyclic v h := by
    have hlt : ∀ a b : Fin 3,
        Relation.TransGen (fun x y : Fin 3 => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)) a b → a.val < b.val := by
      intro a b hab
      induction hab with
      | single h1 => rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ h2 ih => rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact lt_irrefl v.val (hlt v v h)

/-- Binary tables for `phase2Graph`. -/
structure P2Tables where
  tW : Bool → Bool → Bool → ℝ   -- p(w | u₁, u₂)
  tT : Bool → Bool → Bool → ℝ   -- p(t | w, u₁)
  tS : Bool → Bool → Bool → ℝ   -- p(s | t, u₂)
  tW_pos : ∀ a b c, 0 < tW a b c
  tT_pos : ∀ a b c, 0 < tT a b c
  tS_pos : ∀ a b c, 0 < tS a b c
  tW_sum : ∀ b c, tW false b c + tW true b c = 1
  tT_sum : ∀ b c, tT false b c + tT true b c = 1
  tS_sum : ∀ b c, tS false b c + tS true b c = 1

namespace P2Tables

variable (τ : P2Tables)

noncomputable def model : CausalModel phase2Graph binDom3 where
  DomU := fun _ => Bool
  finU := fun _ => inferInstance
  decU := fun _ => inferInstance
  nonemptyU := fun _ => ⟨false⟩
  pU := fun _ _ => 1 / 2
  pU_nonneg := fun _ _ => by norm_num
  pU_sum_one := fun _ => by simp
  pV := fun v obs lat =>
    match v with
    | ⟨0, _⟩ => τ.tW (obs 0) (lat 0) (lat 1)
    | ⟨1, _⟩ => τ.tT (obs 1) (obs 0) (lat 0)
    | ⟨2, _⟩ => τ.tS (obs 2) (obs 1) (lat 1)
  pV_nonneg := fun v obs lat => by
    fin_cases v
    · exact (τ.tW_pos _ _ _).le
    · exact (τ.tT_pos _ _ _).le
    · exact (τ.tS_pos _ _ _).le
  pV_local := fun v o₁ o₂ l₁ l₂ hv hdir hlat => by
    fin_cases v
    · have hv' : o₁ 0 = o₂ 0 := hv
      have h0 := hlat 0 (by simp [phase2Graph, SemiMarkovianGraph.uHasChild])
      have h1 := hlat 1 (by simp [phase2Graph, SemiMarkovianGraph.uHasChild])
      dsimp only; rw [hv', h0, h1]
    · have hv' : o₁ 1 = o₂ 1 := hv
      have hw := hdir 0 (by simp [phase2Graph])
      have h0 := hlat 0 (by simp [phase2Graph, SemiMarkovianGraph.uHasChild])
      dsimp only; rw [hv', hw, h0]
    · have hv' : o₁ 2 = o₂ 2 := hv
      have ht := hdir 1 (by simp [phase2Graph])
      have h1 := hlat 1 (by simp [phase2Graph, SemiMarkovianGraph.uHasChild])
      dsimp only; rw [hv', ht, h1]
  pV_sum_one := fun v obs lat => by
    fin_cases v
    · rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl]
      simp only [Fintype.sum_bool, Function.update_self]; rw [add_comm]; exact τ.tW_sum _ _
    · rw [show (⟨1, by omega⟩ : Fin 3) = 1 from rfl]
      simp only [Fintype.sum_bool, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)]; rw [add_comm]; exact τ.tT_sum _ _
    · rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]
      simp only [Fintype.sum_bool, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]; rw [add_comm]; exact τ.tS_sum _ _

end P2Tables

/-- `(Fin 3 → Bool) ≃ Bool × Bool × Bool`. -/
def e3 : (Fin 3 → Bool) ≃ Bool × Bool × Bool where
  toFun g := (g 0, g 1, g 2)
  invFun t := ![t.1, t.2.1, t.2.2]
  left_inv g := by funext i; fin_cases i <;> rfl
  right_inv t := by rcases t with ⟨a, b, c⟩; rfl

/-- `(Fin 2 → Bool) ≃ Bool × Bool`. -/
def e2 : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun g := (g 0, g 1)
  invFun t := ![t.1, t.2]
  left_inv g := by funext i; fin_cases i <;> rfl
  right_inv t := by rcases t with ⟨a, b⟩; rfl

lemma sum_obs3 (f : (Fin 3 → Bool) → ℝ) :
    ∑ o, f o = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, f ![a, b, c] := by
  rw [Fintype.sum_equiv e3 f (fun t => f (e3.symm t)) (fun g => by rw [Equiv.symm_apply_apply])]
  rw [Fintype.sum_prod_type]; simp only [Fintype.sum_prod_type]; rfl

lemma sum_lat2 (f : (Fin 2 → Bool) → ℝ) :
    ∑ l, f l = ∑ a : Bool, ∑ b : Bool, f ![a, b] := by
  rw [Fintype.sum_equiv e2 f (fun t => f (e2.symm t)) (fun g => by rw [Equiv.symm_apply_apply])]
  rw [Fintype.sum_prod_type]; rfl

/-- Explicit form of every query of a binary `phase2Graph` model. -/
lemma P2Tables.QXY_eq (τ : P2Tables) (X Y : Finset (Fin 3)) (obs : ObsAssign binDom3) :
    τ.model.QXY X Y obs = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
      (if AgreeOn (X ∪ Y) (![a, b, c] : ObsAssign binDom3) obs then (1 : ℝ) else 0) *
      ∑ u : Bool, ∑ u' : Bool,
        (if (0 : Fin 3) ∈ Y then 1 else τ.tW a u u') * (if (1 : Fin 3) ∈ Y then 1 else τ.tT b a u) *
        (if (2 : Fin 3) ∈ Y then 1 else τ.tS c b u') * (1 / 2 * (1 / 2)) := by
  rw [QXY_eq_sum_ite]
  rw [sum_obs3]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  congr 1
  unfold CausalModel.Q
  change ∑ l : (Fin 2 → Bool), _ = _
  rw [sum_lat2]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro u' _
  have hsd : Finset.univ \ Y = Finset.univ.filter (fun v => v ∉ Y) := by ext v; simp
  rw [hsd, Finset.prod_filter, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [P2Tables.model]
  have e0 : ∀ (P : Prop) [Decidable P] (x : ℝ), (if ¬ P then x else 1) = (if P then 1 else x) := by
    intro P _ x; by_cases h : P <;> simp [h]
  simp only [e0]
  rfl


/-- `M₁`: `u₁, u₂` fair; `W = u₁ ⊕ u₂` (flip `1/10`); `T = W ⊕ u₁` (flip `3/16`); `S ~ q(t, u₂)`. -/
noncomputable def p2τ₁ : P2Tables where
  tW w u u' := if w = xor u u' then 9 / 10 else 1 / 10
  tT t w u := if t = xor w u then 13 / 16 else 3 / 16
  tS s t u' := if s = false then (if t = u' then (if t = false then 7 / 10 else 3 / 10) else 1 / 2)
    else 1 - (if t = u' then (if t = false then 7 / 10 else 3 / 10) else 1 / 2)
  tW_pos a b c := by split_ifs <;> norm_num
  tT_pos a b c := by split_ifs <;> norm_num
  tS_pos a b c := by split_ifs <;> norm_num
  tW_sum b c := by cases b <;> cases c <;> norm_num
  tT_sum b c := by cases b <;> cases c <;> norm_num
  tS_sum b c := by cases b <;> cases c <;> norm_num

/-- `M₂`: no confounding; `W, T` uniform; `S ~ F₂(t) = (13/20, 7/20)`. -/
noncomputable def p2τ₂ : P2Tables where
  tW _ _ _ := 1 / 2
  tT _ _ _ := 1 / 2
  tS s t _ := if s = false then (if t = false then 13 / 20 else 7 / 20)
    else 1 - (if t = false then 13 / 20 else 7 / 20)
  tW_pos a b c := by norm_num
  tT_pos a b c := by norm_num
  tS_pos a b c := by split_ifs <;> norm_num
  tW_sum b c := by norm_num
  tT_sum b c := by norm_num
  tS_sum b c := by cases b <;> norm_num

/-- The 15 inputs of `phase2Graph` that are not `GoodInput` for `Q[{S}]` (all `(X,Y)` except the four
that intervene on `T` or observe `T` and `S` under `do(W)`). -/
def p2NonGood : Finset (Finset (Fin 3) × Finset (Fin 3)) :=
  {({0}, ∅), ({0}, {1}), ({0}, {2}), ({0}, {1, 2}), ({1}, ∅), ({1}, {0}), ({1}, {2}), ({1}, {0, 2}),
   ({2}, ∅), ({2}, {0}), ({0, 1}, ∅), ({0, 1}, {2}), ({0, 2}, ∅), ({1, 2}, ∅), ({0, 1, 2}, ∅)}

lemma p2_agree : ∀ p ∈ p2NonGood, ∀ obs : ObsAssign binDom3,
    p2τ₁.model.QXY p.1 p.2 obs = p2τ₂.model.QXY p.1 p.2 obs := by
  intro p hp obs
  simp only [p2NonGood, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · rw [P2Tables.QXY_eq, P2Tables.QXY_eq]
    simp [AgreeOn, Fintype.sum_bool, p2τ₁, p2τ₂]
    cases obs 0 <;> cases obs 1 <;> cases obs 2 <;> norm_num

lemma p2_target_ne :
    p2τ₁.model.QXY ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) (fun _ => false) ≠
      p2τ₂.model.QXY ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) (fun _ => false) := by
  rw [P2Tables.QXY_eq, P2Tables.QXY_eq]
  simp [AgreeOn, Fintype.sum_bool, p2τ₁, p2τ₂]
  norm_num

lemma P2Tables.model_isPositive (τ : P2Tables) : τ.model.IsPositive := by
  intro obs
  unfold CausalModel.Pobs CausalModel.Q
  apply Finset.sum_pos
  · intro lat _
    apply mul_pos
    · rw [Fin.prod_univ_three]
      exact mul_pos (mul_pos (τ.tW_pos _ _ _) (τ.tT_pos _ _ _)) (τ.tS_pos _ _ _)
    · exact Finset.prod_pos (fun _ _ => by show (0 : ℝ) < 1 / 2; norm_num)
  · exact Finset.univ_nonempty

/-- **The `W ↔ T` variant of the phase mechanism is never fixed-domain identifiable.**
On `phase2Graph` (`W → T → S`, `W ↔ T`, `W ↔ S`) two positive binary models agree on ALL 15 non-good
inputs but differ on `Q[{S}] = P_T(S)` (`3/5` vs `13/20`).  In `M₁`, `P_W(T) ≡ 1/2` although `T`
carries the `S`-confounder through `W`, so the phase case split ("`K` singular ⇒ `W ⊥ T`") fails. -/
theorem phase2_not_PGIdOn_bin :
    ¬ PGIdentifiableOn phase2Graph binDom3 p2NonGood ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) :=
  fun hid => p2_target_ne (hid _ _ p2τ₁.model_isPositive p2τ₂.model_isPositive p2_agree _)

/-- ... and hence on no domain with all sizes `≥ 2`, for no subfamily of the non-good inputs. -/
theorem phase2_not_PGIdOn (D : ObsDomain (Fin 3)) (hD : ∀ v, 2 ≤ Fintype.card (D.Dom v))
    {𝒟 : Finset (Finset (Fin 3) × Finset (Fin 3))} (hsub : 𝒟 ⊆ p2NonGood) :
    ¬ PGIdentifiableOn phase2Graph D 𝒟 ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) := by
  intro hid
  refine phase2_not_PGIdOn_bin (PGIdentifiableOn_family_mono hsub (PGIdentifiableOn_anti ?_ hid))
  intro v; simpa using hD v

end Phase2

/-! ### 12. Q1 with a binary hidden mediator: the phase-core embedding (any graph) -/

section Core

/-- Phase-core kernels on binary values. -/
noncomputable def kW (a x : Bool) : ℝ := if a = x then 3 / 4 else 1 / 4
noncomputable def kT (a b : Bool) : ℝ := if a = b then 3 / 4 else 1 / 4
noncomputable def kδ (b x : Bool) : ℝ := if b = false then (if x = false then -3 / 32 else 5 / 32) else 0
noncomputable def kS (σ : ℝ) (a b x : Bool) : ℝ :=
  if a = false then 1 / 2 + σ * kδ b x else 1 - (1 / 2 + σ * kδ b x)

lemma kW_pos (a x : Bool) : 0 < kW a x := by unfold kW; split_ifs <;> norm_num
lemma kT_pos (a b : Bool) : 0 < kT a b := by unfold kT; split_ifs <;> norm_num
lemma kS_pos {σ : ℝ} (hσ : σ = 0 ∨ σ = 1) (a b x : Bool) : 0 < kS σ a b x := by
  unfold kS kδ; rcases hσ with rfl | rfl <;> cases a <;> cases b <;> cases x <;> norm_num
lemma kW_sum (x : Bool) : kW false x + kW true x = 1 := by unfold kW; cases x <;> norm_num
lemma kT_sum (b : Bool) : kT false b + kT true b = 1 := by unfold kT; cases b <;> norm_num
lemma kS_sum (σ : ℝ) (b x : Bool) : kS σ false b x + kS σ true b x = 1 := by unfold kS; simp

variable {G : SemiMarkovianGraph V U} {w t s : V} {u : U}

/-- The phase-core model embedded in an arbitrary graph: `w` noisily copies the latent `u`,
`t` noisily copies `w`, `s` uses `(t, u)`; every other vertex is a fair coin; every other latent is
ignored. -/
noncomputable def coreModel (hwt : G.dir w t) (hts : G.dir t s) (huw : G.uHasChild u w)
    (hus : G.uHasChild u s) (h1 : w ≠ t) (h2 : w ≠ s) (h3 : t ≠ s) (σ : ℝ) (hσ : σ = 0 ∨ σ = 1) :
    CausalModel G (binObsDom V) where
  DomU := fun _ => Bool
  finU := fun _ => inferInstance
  decU := fun _ => inferInstance
  nonemptyU := fun _ => ⟨false⟩
  pU := fun _ _ => 1 / 2
  pU_nonneg := fun _ _ => by norm_num
  pU_sum_one := fun _ => by simp
  pV := fun v o l =>
    if v = w then kW (o w) (l u) else if v = t then kT (o t) (o w)
    else if v = s then kS σ (o s) (o t) (l u) else 1 / 2
  pV_nonneg := fun v o l => by
    split_ifs
    · exact (kW_pos _ _).le
    · exact (kT_pos _ _).le
    · exact (kS_pos hσ _ _ _).le
    · norm_num
  pV_local := fun v o₁ o₂ l₁ l₂ hv hdir hlat => by
    by_cases hw : v = w
    · subst hw; rw [if_pos rfl, if_pos rfl, hv, hlat u huw]
    · by_cases ht : v = t
      · subst ht; rw [if_neg hw, if_neg hw, if_pos rfl, if_pos rfl, hv, hdir w hwt]
      · by_cases hs : v = s
        · subst hs
          rw [if_neg hw, if_neg hw, if_neg ht, if_neg ht, if_pos rfl, if_pos rfl, hv, hdir t hts,
            hlat u hus]
        · rw [if_neg hw, if_neg hw, if_neg ht, if_neg ht, if_neg hs, if_neg hs]
  pV_sum_one := fun v o l => by
    rw [Fintype.sum_bool]
    by_cases hw : v = w
    · subst hw; rw [if_pos rfl, if_pos rfl]; simp only [Function.update_self]; rw [add_comm]; exact kW_sum _
    · by_cases ht : v = t
      · subst ht
        rw [if_neg hw, if_neg hw, if_pos rfl, if_pos rfl]
        simp only [Function.update_self, Function.update_of_ne h1]
        rw [add_comm]; exact kT_sum _
      · by_cases hs : v = s
        · subst hs
          rw [if_neg hw, if_neg hw, if_neg ht, if_neg ht, if_pos rfl, if_pos rfl]
          simp only [Function.update_self, Function.update_of_ne h3]
          rw [add_comm]; exact kS_sum _ _ _
        · rw [if_neg hw, if_neg hw, if_neg ht, if_neg ht, if_neg hs, if_neg hs]; norm_num


lemma latSum (F : Bool → ℝ) (u : U) :
    ∑ l : (U → Bool), F (l u) * ∏ u' : U, (1 / 2 : ℝ) = ∑ x : Bool, F x * (1 / 2) := by
  have h1 : ∀ l : U → Bool, F (l u) * ∏ u' : U, (1 / 2 : ℝ) =
      ∏ u' : U, ((if u' = u then F (l u') else 1) * (1 / 2)) := by
    intro l
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ u (fun u' => F (l u'))]
    simp
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun u' x => (if u' = u then F x else 1) * (1 / 2 : ℝ))]
  rw [Finset.prod_eq_single u]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ u) h

variable (hwt : G.dir w t) (hts : G.dir t s) (huw : G.uHasChild u w) (hus : G.uHasChild u s)
  (h1 : w ≠ t) (h2 : w ≠ s) (h3 : t ≠ s) {σ : ℝ} (hσ : σ = 0 ∨ σ = 1)

lemma coreModel_pV_eq (v : V) (o : ObsAssign (binObsDom V)) (l : U → Bool) :
    (coreModel hwt hts huw hus h1 h2 h3 σ hσ).pV v o l =
      (if v = w then kW (o w) (l u) else 1) * (if v = t then kT (o t) (o w) else 1) *
        (if v = s then kS σ (o s) (o t) (l u) else 1) *
        (if v ∈ ({w, t, s} : Finset V) then 1 else 1 / 2) := by
  simp only [coreModel]
  by_cases hw : v = w
  · subst hw; simp [h1, h2]
  · by_cases ht : v = t
    · subst ht; simp [hw, h3]
    · by_cases hs : v = s
      · subst hs; simp [hw, ht]
      · simp [hw, ht, hs]

lemma coreModel_Q (T : Finset V) (o : ObsAssign (binObsDom V)) :
    (coreModel hwt hts huw hus h1 h2 h3 σ hσ).Q T o =
      (1 / 2 : ℝ) ^ (T \ {w, t, s}).card * (if t ∈ T then kT (o t) (o w) else 1) *
        ∑ x : Bool, (if w ∈ T then kW (o w) x else 1) * (if s ∈ T then kS σ (o s) (o t) x else 1) *
          (1 / 2) := by
  unfold CausalModel.Q
  change ∑ l : (U → Bool), _ = _
  have hprod : ∀ l : U → Bool, ∏ v ∈ T, (coreModel hwt hts huw hus h1 h2 h3 σ hσ).pV v o l =
      ((if w ∈ T then kW (o w) (l u) else 1) * (if s ∈ T then kS σ (o s) (o t) (l u) else 1)) *
        ((1 / 2 : ℝ) ^ (T \ {w, t, s}).card * (if t ∈ T then kT (o t) (o w) else 1)) := by
    intro l
    simp_rw [coreModel_pV_eq]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_ite_eq' T w (fun _ => kW (o w) (l u)),
      Finset.prod_ite_eq' T t (fun _ => kT (o t) (o w)),
      Finset.prod_ite_eq' T s (fun _ => kS σ (o s) (o t) (l u)), Finset.prod_ite,
      Finset.prod_const_one, one_mul, Finset.prod_const]
    have hf : (T.filter (fun v => v ∉ ({w, t, s} : Finset V))) = T \ {w, t, s} := by
      ext v; simp
    rw [hf]; ring
  simp_rw [hprod]
  have hpU : ∀ l : U → Bool, ∏ u' : U, (coreModel hwt hts huw hus h1 h2 h3 σ hσ).pU u' (l u') =
      ∏ u' : U, (1 / 2 : ℝ) := fun l => rfl
  simp_rw [hpU]
  have hre : ∀ l : U → Bool,
      ((if w ∈ T then kW (o w) (l u) else 1) * (if s ∈ T then kS σ (o s) (o t) (l u) else 1)) *
        ((1 / 2 : ℝ) ^ (T \ {w, t, s}).card * (if t ∈ T then kT (o t) (o w) else 1)) *
          ∏ u' : U, (1 / 2 : ℝ) =
      ((1 / 2 : ℝ) ^ (T \ {w, t, s}).card * (if t ∈ T then kT (o t) (o w) else 1)) *
        (((if w ∈ T then kW (o w) (l u) else 1) * (if s ∈ T then kS σ (o s) (o t) (l u) else 1)) *
          ∏ u' : U, (1 / 2 : ℝ)) := by intro l; ring
  simp_rw [hre]
  rw [← Finset.mul_sum,
    latSum (fun x => (if w ∈ T then kW (o w) x else 1) * (if s ∈ T then kS σ (o s) (o t) x else 1)) u]


/-- The `σ`-dependent core of every query that marginalises `w` and observes `t, s`. -/
noncomputable def coreΨ (σ : ℝ) (a b : Bool) : ℝ :=
  ∑ y : Bool, kT a y * ∑ x : Bool, kW y x * kS σ b a x * (1 / 2)

lemma coreModel_QXY {X Y : Finset V} (htX : t ∈ X ∪ Y) (hsX : s ∈ X ∪ Y) (hwXY : w ∉ X ∪ Y)
    (htY : t ∉ Y) (hsY : s ∉ Y) (hwY : w ∉ Y) (o : ObsAssign (binObsDom V)) :
    (coreModel hwt hts huw hus h1 h2 h3 σ hσ).QXY X Y o =
      (1 / 2 : ℝ) ^ ((Finset.univ \ Y) \ {w, t, s}).card * coreΨ σ (o t) (o s) *
        ∏ v ∈ Finset.univ.erase w, ∑ x : Bool, (if v ∈ X ∪ Y then (if x = o v then (1 : ℝ) else 0) else 1) := by
  rw [QXY_eq_sum_ite]
  have hmem : ∀ v, v ∉ Y → v ∈ Finset.univ \ Y := fun v hv => by simp [hv]
  simp_rw [coreModel_Q, if_pos (hmem t htY), if_pos (hmem w hwY), if_pos (hmem s hsY)]
  -- replace o' t, o' s by o t, o s under the indicator
  have hstep : ∀ o' : ObsAssign (binObsDom V),
      (if AgreeOn (X ∪ Y) o' o then (1 : ℝ) else 0) *
        ((1 / 2 : ℝ) ^ ((Finset.univ \ Y) \ {w, t, s}).card * kT (o' t) (o' w) *
          ∑ x : Bool, kW (o' w) x * kS σ (o' s) (o' t) x * (1 / 2)) =
      (1 / 2 : ℝ) ^ ((Finset.univ \ Y) \ {w, t, s}).card *
        ∏ v, ((if v ∈ X ∪ Y then (if o' v = o v then (1 : ℝ) else 0) else 1) *
          (if v = w then kT (o t) (o' v) * ∑ x : Bool, kW (o' v) x * kS σ (o s) (o t) x * (1 / 2)
            else 1)) := by
    intro o'
    rw [Finset.prod_mul_distrib, ← agree_indicator,
      Finset.prod_ite_eq' Finset.univ w (fun v => kT (o t) (o' v) *
        ∑ x : Bool, kW (o' v) x * kS σ (o s) (o t) x * (1 / 2))]
    by_cases hA : AgreeOn (X ∪ Y) o' o
    · rw [if_pos hA, if_pos (Finset.mem_univ w), hA t htX, hA s hsX]; ring
    · rw [if_neg hA]; ring
  simp_rw [hstep]
  rw [← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun v x => (if v ∈ X ∪ Y then (if x = o v then (1 : ℝ) else 0) else 1) *
      (if v = w then kT (o t) x * ∑ x' : Bool, kW x x' * kS σ (o s) (o t) x' * (1 / 2) else 1))]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w)]
  simp only [if_neg hwXY, one_mul, ite_true]
  have hrest : ∀ v ∈ Finset.univ.erase w,
      ∑ x : Bool, (if v ∈ X ∪ Y then (if x = o v then (1 : ℝ) else 0) else 1) *
        (if v = w then kT (o t) x * ∑ x' : Bool, kW x x' * kS σ (o s) (o t) x' * (1 / 2) else 1) =
      ∑ x : Bool, (if v ∈ X ∪ Y then (if x = o v then (1 : ℝ) else 0) else 1) := by
    intro v hv
    simp only [if_neg (Finset.ne_of_mem_erase hv), mul_one]
  rw [Finset.prod_congr rfl hrest]
  unfold coreΨ
  ring

/-- **Phase-core embedding.** Let `w → t → s` with a latent `u` whose children are `w` and `s`.  If the
input observes `t, s` and marginalises `w` (`w ∉ X ∪ Y`), and the target c-component `S` contains `s`
but not `w`, then `Q[S]` is not identifiable from `{(X, Y)}` on the binary domain. -/
theorem phaseCore_not_PGIdOn_bin (hwt : G.dir w t) (hts : G.dir t s) (huw : G.uHasChild u w)
    (hus : G.uHasChild u s) (h1 : w ≠ t) (h2 : w ≠ s) (h3 : t ≠ s) {X Y S : Finset V} (htX : t ∈ X) (hsX : s ∈ X) (hwXY : w ∉ X ∪ Y)
    (htY : t ∉ Y) (hsY : s ∉ Y) (hsS : s ∈ S) (hwS : w ∉ S) :
    ¬ PGIdentifiableOn G (binObsDom V) {(X, Y)} S (Finset.univ \ S) := by
  intro hid
  have hwY : w ∉ Y := fun h => hwXY (Finset.mem_union_right _ h)
  let M := fun (σ : ℝ) (hσ : σ = 0 ∨ σ = 1) => coreModel hwt hts huw hus h1 h2 h3 σ hσ
  have hpos : ∀ σ (hσ : σ = 0 ∨ σ = 1), (M σ hσ).IsPositive := by
    intro σ hσ o
    unfold CausalModel.Pobs
    rw [coreModel_Q]
    simp only [Finset.mem_univ, if_true]
    apply mul_pos (mul_pos (by positivity) (kT_pos _ _))
    apply Finset.sum_pos (fun x _ => mul_pos (mul_pos (kW_pos _ _) (kS_pos hσ _ _ _)) (by norm_num))
      Finset.univ_nonempty
  have hΨ : ∀ a b : Bool, coreΨ 0 a b = coreΨ 1 a b := by
    intro a b
    unfold coreΨ kT kW kS kδ
    cases a <;> cases b <;> simp [Fintype.sum_bool] <;> norm_num
  have hagree : ∀ p ∈ ({(X, Y)} : Finset (Finset V × Finset V)), ∀ obs,
      (M 0 (Or.inl rfl)).QXY p.1 p.2 obs = (M 1 (Or.inr rfl)).QXY p.1 p.2 obs := by
    intro p hp obs
    rw [Finset.mem_singleton.mp hp]
    simp only [M]
    rw [coreModel_QXY hwt hts huw hus h1 h2 h3 _ (Finset.mem_union_left _ htX)
        (Finset.mem_union_left _ hsX) hwXY htY hsY hwY,
      coreModel_QXY hwt hts huw hus h1 h2 h3 _ (Finset.mem_union_left _ htX)
        (Finset.mem_union_left _ hsX) hwXY htY hsY hwY, hΨ]
  have h := hid _ _ (hpos 0 (Or.inl rfl)) (hpos 1 (Or.inr rfl)) hagree (fun _ => false)
  simp only [M] at h
  rw [CausalModel.QXY_eq_Q_of_compl, CausalModel.QXY_eq_Q_of_compl, coreModel_Q, coreModel_Q] at h
  simp only [if_neg hwS, if_pos hsS, one_mul] at h
  have hpre : (0 : ℝ) < (1 / 2 : ℝ) ^ (S \ {w, t, s}).card * (if t ∈ S then kT false false else 1) := by
    apply mul_pos (by positivity); split_ifs
    · exact kT_pos _ _
    · norm_num
  have := mul_left_cancel₀ hpre.ne' h
  unfold kS kδ at this
  simp [Fintype.sum_bool] at this
  norm_num at this

/-- ... and on no domain with all sizes `≥ 2`. -/
theorem phaseCore_not_PGIdOn (hwt : G.dir w t) (hts : G.dir t s) (huw : G.uHasChild u w)
    (hus : G.uHasChild u s) (h1 : w ≠ t) (h2 : w ≠ s) (h3 : t ≠ s) {X Y S : Finset V} (htX : t ∈ X) (hsX : s ∈ X) (hwXY : w ∉ X ∪ Y)
    (htY : t ∉ Y) (hsY : s ∉ Y) (hsS : s ∈ S) (hwS : w ∉ S)
    (D : ObsDomain V) (hD : ∀ v, 2 ≤ Fintype.card (D.Dom v)) :
    ¬ PGIdentifiableOn G D {(X, Y)} S (Finset.univ \ S) :=
  not_PGIdentifiableOn_mono (E := binObsDom V) (fun v => by simpa using hD v)
    (phaseCore_not_PGIdOn_bin hwt hts huw hus h1 h2 h3 htX hsX hwXY htY hsY hsS hwS)

end Core

/-! ### 13. Combined fixed-domain single-input characterisation -/

section Combined

variable {G : SemiMarkovianGraph V U}

/-- A **phase core** for `(S, X, Y)`: `w → t → s`, a latent with children `w, s`, `t, s ∈ X`,
`w ∉ X ∪ Y`, `s ∈ S ∌ w`. -/
def HasPhaseCore (G : SemiMarkovianGraph V U) (S X Y : Finset V) : Prop :=
  ∃ (w t s : V) (u : U), G.dir w t ∧ G.dir t s ∧ G.uHasChild u w ∧ G.uHasChild u s ∧
    w ≠ t ∧ w ≠ s ∧ t ≠ s ∧ t ∈ X ∧ s ∈ X ∧ w ∉ X ∪ Y ∧ s ∈ S ∧ w ∉ S

/-- The non-good single inputs handled in Lean on every domain of size `≥ 2`: no cover, the hedge
survives cutting the mediators, or a phase core. -/
def Q1Reducible (G : SemiMarkovianGraph V U) (S X Y : Finset V) : Prop :=
  ¬ (S ⊆ X ∧ paOut G S ⊆ X ∪ Y) ∨ ¬ GoodInput (cutGraph G (mediators G X Y)) S (X, Y) ∨
    HasPhaseCore G S X Y

/-- **Fixed-domain single-input characterisation.** For every domain with all sizes `≥ 2`:
if every failure of `GoodInput` is `Q1Reducible`, then `(X,Y)` identifies `Q[S]` on `D` iff it is a
`GoodInput`.  (Numerically, `Q1Reducible` covers every non-good single input on 3 nodes and
3,396 of the 3,446 four-node non-good inputs with hidden mediators; all others on 3 and 4 nodes are
covered without mediators or by `not_PGIdOn_of_no_cover`.) -/
theorem single_PGIdOn_iff_of_reducible {X Y S : Finset V} (hS : G.IsSingleCComp S)
    (hDisj : Disjoint X Y) (hred : ¬ GoodInput G S (X, Y) → Q1Reducible G S X Y)
    (D : ObsDomain V) (hD : ∀ v, 2 ≤ Fintype.card (D.Dom v)) :
    PGIdentifiableOn G D {(X, Y)} S (Finset.univ \ S) ↔ GoodInput G S (X, Y) := by
  constructor
  · intro hid
    by_contra hng
    rcases hred hng with hc | hc | ⟨w, t, s, u, hwt, hts, huw, hus, h1, h2, h3, htX, hsX, hwXY, hsS, hwS⟩
    · exact not_PGIdOn_of_no_cover hS (fun p hp => by rw [Finset.mem_singleton.mp hp]; exact hc) D hD hid
    · exact single_not_PGIdOn_of_cut hS hDisj hc D hD hid
    · exact phaseCore_not_PGIdOn hwt hts huw hus h1 h2 h3 htX hsX hwXY
        (Finset.disjoint_left.mp hDisj htX) (Finset.disjoint_left.mp hDisj hsX) hsS hwS D hD hid
  · intro hg
    exact PGIdOn_of_good hS (fun p hp => by rw [Finset.mem_singleton.mp hp]; exact hDisj)
      ⟨(X, Y), Finset.mem_singleton_self _, hg⟩ D

end Combined

end FixedDomainQS
end Causality
