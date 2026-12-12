import Causality.GenericCriterion

/-!
# Track 3: graphical conditions for realisability

`GenericCriterion.pinned_iff_cfactor` (and its abstract form `pinned_iff_of_fibre`) turns pinning
at a positive model `M₁` into a linear kernel condition, **provided** every block direction `δ` in
the linear fibre is *realised* by a positive model agreeing with `M₁` on the inputs.  This file
supplies graphical sufficient conditions for that realisability hypothesis, and shows by explicit
counterexamples that it is not automatic.

## Part A: district surgery (any graph)
* `ExtReal G D C₀`: an *external realisation* on a vertex block `C₀`. It consists of a fresh
  latent alphabet `E` (any size), priors `ν u` on `E`, and local, normalised mechanisms `r v` for
  `v ∈ C₀` reading only the fresh latents.
* `surgery M C₀ R`: the model `M`, with every latent alphabet enlarged to `M.DomU u × E` and the
  mechanisms of `C₀` replaced by `R`.
  - `surgery_Q`: `Q'[S] = Q_M[S \ C₀] · Q_R[S ∩ C₀]` exactly, for every `S`.
  - So `Q[S]` is unchanged for `S ∩ C₀ = ∅`, and `Q'[C₀] = Q_R[C₀]`.
  - `surgery_isPositive`: positivity is kept whenever `Q_R[C₀] > 0`.
* `ExtRealisable M₁ C₀ T`: every `δ ∈ T` is reached as `Q_R[C₀] = Q_{M₁}[C₀] + ε δ`, `ε ≠ 0`.
* `pinned_iff_cfactor_of_ext`, **the main reduction**: for block-linear inputs/target with
  input-determined cofactors, `ExtRealisable` discharges the realisability hypothesis of
  `pinned_iff_cfactor`.  Realisability thereby becomes a property of `(G, C₀, M₁, T)` alone,
  independent of the inputs and of the target.

## Graphical realisability theorems (all unconditional at every positive `M₁`)
* Part C, singletons (any vertex `v` of any graph):
  - `extRealisable_singleton` realises `T = TLoc` (locality in `(v, pa v)` + zero sum over `v`);
  - this gives `pinned_iff_singleton`, and for a vertex without latent parents, e.g. every vertex
    of a Markovian DAG, `pinned_iff_kernel_of_noLatent` / `pinned_iff_kernel_markov`. These are
    singleton blocks only; multi-vertex Markovian blocks can fail (Part H).
* Part D, root edges `a ↔ b` with `pa a = ∅`: `extRealisable_pair` (latent copy of `a`), giving
  `pinned_iff_pair`.
* Part D', one-sided edges `a ↔ b` with `b ↛ a` and `pa a ⊆ pa b`: `extRealisable_edge` (random
  response function), giving `pinned_iff_edge`.
* Part E: `phase_pinned_iff_pair` re-derives the phase-graph iff from the root-edge theorem, and
  `phase_pair_condition_iff_fibre` checks consistency with `phase_pinned_iff_fibre`.
* Part F: `chain_pinned_iff`, a Markovian non-phase instance (`W → T → S`).
* Part G: `exists_positive_model`, for non-vacuity.
* Part H, failure (abstract fibre form `pinned_iff_of_fibre`, block `h = Q[V]`, fibre `ker(inputs)`,
  i.e. `T` = locality + normalisation only): `roots_fibre_iff_fails` and `biPath_fibre_iff_fails`.
  Linear-fibre soundness holds and the target is pinned, yet a fibre direction moves the target. So
  realisability fails, and the iff conclusion itself is false. On the bidirected path `0 ↔ 1 ↔ 2`
  the block is a single district.  (Adding the input-determined `(a,c)`-margin to `T` would restore
  the iff; the point is that `T` = locality + normalisation is not enough for a district.)
-/

open scoped BigOperators

namespace Causality
namespace GenericID
namespace Realisability

open PartialScope GeneralizedQ Criterion

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable {G : SemiMarkovianGraph V U} {D : ObsDomain V}

/-! ## Part A: district surgery -/

section Surgery

/-- An **external realisation** of a c-factor on the block `C₀`: a fresh latent alphabet `E`, a
prior `ν u` on `E` for every latent `u`, and mechanisms `r v` (for `v ∈ C₀`) that are local for `G`
(reading only `v`, its observed parents, and the fresh copies of its own latents) and normalised. -/
structure ExtReal (G : SemiMarkovianGraph V U) (D : ObsDomain V) (C₀ : Finset V) where
  E : Type
  finE : Fintype E
  decE : DecidableEq E
  neE : Nonempty E
  ν : U → E → ℝ
  ν_nonneg : ∀ u y, 0 ≤ ν u y
  ν_sum : ∀ u, ∑ y, ν u y = 1
  r : V → ObsAssign D → (U → E) → ℝ
  r_nonneg : ∀ v obs y, 0 ≤ r v obs y
  r_local : ∀ v ∈ C₀, ∀ (obs₁ obs₂ : ObsAssign D) (y₁ y₂ : U → E), obs₁ v = obs₂ v →
    (∀ w, G.dir w v → obs₁ w = obs₂ w) → (∀ u, G.uHasChild u v → y₁ u = y₂ u) →
    r v obs₁ y₁ = r v obs₂ y₂
  r_sum : ∀ v ∈ C₀, ∀ (obs : ObsAssign D) (y : U → E),
    ∑ val : D.Dom v, r v (Function.update obs v val) y = 1

attribute [instance] ExtReal.finE ExtReal.decE ExtReal.neE

namespace ExtReal

variable {C₀ : Finset V}

/-- The c-factor of the external realisation. -/
noncomputable def Q (R : ExtReal G D C₀) (S : Finset V) (obs : ObsAssign D) : ℝ :=
  ∑ y : U → R.E, (∏ v ∈ S, R.r v obs y) * ∏ u : U, R.ν u (y u)

lemma Q_empty (R : ExtReal G D C₀) (obs : ObsAssign D) : R.Q ∅ obs = 1 := by
  unfold Q
  simp only [Finset.prod_empty, one_mul]
  rw [← Fintype.prod_sum (fun u y => R.ν u y)]
  simp [R.ν_sum]

end ExtReal

/-- **District surgery.**  Enlarge every latent alphabet to `M.DomU u × E` (prior `pU ⊗ ν`), keep
the mechanisms outside `C₀` (reading the old coordinates) and replace those in `C₀` by `R` (reading
the fresh coordinates). -/
noncomputable def surgery (M : CausalModel G D) (C₀ : Finset V) (R : ExtReal G D C₀) :
    CausalModel G D where
  DomU := fun u => M.DomU u × R.E
  finU := fun _ => inferInstance
  decU := fun _ => inferInstance
  nonemptyU := fun _ => inferInstance
  pU := fun u x => M.pU u x.1 * R.ν u x.2
  pU_nonneg := fun u x => mul_nonneg (M.pU_nonneg _ _) (R.ν_nonneg _ _)
  pU_sum_one := fun u => by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, R.ν_sum, mul_one, M.pU_sum_one]
  pV := fun v obs lat =>
    if v ∈ C₀ then R.r v obs (fun u => (lat u).2) else M.pV v obs (fun u => (lat u).1)
  pV_nonneg := fun v obs lat => by
    by_cases h : v ∈ C₀
    · simp only [h, ite_true]; exact R.r_nonneg _ _ _
    · simp only [h, ite_false]; exact M.pV_nonneg _ _ _
  pV_local := fun v o₁ o₂ l₁ l₂ hv hdir hlat => by
    by_cases h : v ∈ C₀
    · simp only [h, ite_true]
      exact R.r_local v h o₁ o₂ _ _ hv hdir (fun u hu => by rw [hlat u hu])
    · simp only [h, ite_false]
      exact M.pV_local v o₁ o₂ _ _ hv hdir (fun u hu => by rw [hlat u hu])
  pV_sum_one := fun v obs lat => by
    by_cases h : v ∈ C₀
    · simp only [h, ite_true]; exact R.r_sum v h obs _
    · simp only [h, ite_false]; exact M.pV_sum_one v obs _

/-- Splitting a latent assignment into old and fresh coordinates. -/
def splitLat (A : U → Type) (E : Type) : (∀ u, A u × E) ≃ (∀ u, A u) × (U → E) where
  toFun := fun l => (fun u => (l u).1, fun u => (l u).2)
  invFun := fun p u => (p.1 u, p.2 u)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- **Exact surgery formula**: `Q'[S] = Q_M[S \ C₀] · Q_R[S ∩ C₀]` for every `S`. -/
theorem surgery_Q (M : CausalModel G D) (C₀ : Finset V) (R : ExtReal G D C₀) (S : Finset V)
    (obs : ObsAssign D) :
    (surgery M C₀ R).Q S obs = M.Q (S \ C₀) obs * R.Q (S ∩ C₀) obs := by
  unfold CausalModel.Q ExtReal.Q
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (splitLat M.DomU R.E) _ _ (fun l => ?_)
  show (∏ v ∈ S, (if v ∈ C₀ then R.r v obs (fun u => (l u).2) else
      M.pV v obs (fun u => (l u).1))) * ∏ u : U, (M.pU u (l u).1 * R.ν u (l u).2) = _
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter, ← Finset.sdiff_eq_filter,
    Finset.prod_mul_distrib]
  simp only [splitLat, Equiv.coe_fn_mk]
  ring

lemma cofSet_inter (C₀ Y : Finset V) : cofSet C₀ Y ∩ C₀ = ∅ := by
  ext x
  simp only [cofSet, visPart, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false]
  tauto

lemma cofSet_sdiff (C₀ Y : Finset V) : cofSet C₀ Y \ C₀ = cofSet C₀ Y := by
  ext x
  simp only [cofSet, visPart, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
  tauto

/-- Surgery leaves every c-factor of a set disjoint from `C₀` unchanged. -/
lemma surgery_Q_disjoint (M : CausalModel G D) {C₀ : Finset V} (R : ExtReal G D C₀) {S : Finset V}
    (hS : S ∩ C₀ = ∅) (obs : ObsAssign D) : (surgery M C₀ R).Q S obs = M.Q S obs := by
  rw [surgery_Q, hS, R.Q_empty, mul_one]
  congr 1
  ext x
  simp only [Finset.mem_sdiff]
  constructor
  · exact fun h => h.1
  · intro hx
    refine ⟨hx, fun hc => ?_⟩
    have : x ∈ S ∩ C₀ := Finset.mem_inter.mpr ⟨hx, hc⟩
    rw [hS] at this
    exact absurd this (Finset.notMem_empty x)

/-- Surgery sets the block c-factor to the external one. -/
lemma surgery_Q_block (M : CausalModel G D) {C₀ : Finset V} (R : ExtReal G D C₀)
    (obs : ObsAssign D) : (surgery M C₀ R).Q C₀ obs = R.Q C₀ obs := by
  rw [surgery_Q, Finset.sdiff_self, M.Q_empty, Finset.inter_self, one_mul]

/-- Positivity is preserved whenever the external block c-factor is positive. -/
theorem surgery_isPositive {M : CausalModel G D} (hM : M.IsPositive) {C₀ : Finset V}
    (R : ExtReal G D C₀) (hR : ∀ obs, 0 < R.Q C₀ obs) : (surgery M C₀ R).IsPositive := by
  intro obs
  unfold CausalModel.Pobs
  rw [surgery_Q, Finset.univ_inter]
  exact mul_pos (M.Q_pos_of_isPositive hM _ obs) (hR obs)

/-- Under `BlockLinear`, the surgery changes a query exactly by the block-coefficient map applied
to the block change. -/
lemma surgery_QXY {M : CausalModel G D} {C₀ X Y : Finset V} (R : ExtReal G D C₀)
    (hBL : BlockLinear G C₀ Y) (obs : ObsAssign D) :
    (surgery M C₀ R).QXY X Y obs = M.QXY X Y obs +
      ∑ o'', cfCoef (M.Q (cofSet C₀ Y)) C₀ X Y obs o'' * (R.Q C₀ o'' - M.Q C₀ o'') := by
  rw [QXY_eq_cfCoef (X := X) (surgery M C₀ R) hBL obs, QXY_eq_cfCoef (X := X) M hBL obs]
  have hcof : (surgery M C₀ R).Q (cofSet C₀ Y) = M.Q (cofSet C₀ Y) := by
    funext o; exact surgery_Q_disjoint M R (cofSet_inter C₀ Y) o
  rw [hcof]
  simp_rw [surgery_Q_block, mul_sub, Finset.sum_sub_distrib]
  ring

end Surgery

/-! ## Part B: the main reduction -/

section Main

variable {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}

/-- **External realisability** of the block directions `T` at `M₁`: every `δ ∈ T` is reached, up to
a nonzero factor, by a positive external realisation of `Q[C₀]`. -/
def ExtRealisable (M₁ : CausalModel G D) (C₀ : Finset V) (T : (ObsAssign D → ℝ) → Prop) : Prop :=
  ∀ δ, T δ → ∃ ε : ℝ, ε ≠ 0 ∧ ∃ R : ExtReal G D C₀,
    (∀ obs, 0 < R.Q C₀ obs) ∧ ∀ obs, R.Q C₀ obs = M₁.Q C₀ obs + ε * δ obs

/-- **Main reduction (any graph).**  If every input and the target are block-linear in `C₀` with
input-determined cofactors, `T` contains every block difference of agreeing positive models, and
`T` is externally realisable at `M₁`, then the target is pinned at `M₁` iff every
`δ ∈ T` killed by all input coefficient maps is killed by the target coefficient map. -/
theorem pinned_iff_cfactor_of_ext (C₀ : Finset V) {M₁ : CausalModel G D} (hpos₁ : M₁.IsPositive)
    (hBL : ∀ p ∈ 𝒟, BlockLinear G C₀ p.2) (hBLt : BlockLinear G C₀ Y)
    (hcof : ∀ p ∈ 𝒟, InputDetermined G D 𝒟 (fun M => M.Q (cofSet C₀ p.2)))
    (hcofT : InputDetermined G D 𝒟 (fun M => M.Q (cofSet C₀ Y)))
    (T : (ObsAssign D → ℝ) → Prop)
    (hT : ∀ M₂ : CausalModel G D, M₂.IsPositive → AgreeInputs 𝒟 M₁ M₂ → T (M₂.Q C₀ - M₁.Q C₀))
    (hext : ExtRealisable M₁ C₀ T) :
    PinnedAt G D 𝒟 X Y M₁ ↔ ∀ δ : ObsAssign D → ℝ, T δ →
      (∀ p ∈ 𝒟, ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet C₀ p.2)) C₀ p.1 p.2 obs o'' * δ o'' = 0) →
      ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet C₀ Y)) C₀ X Y obs o'' * δ o'' = 0 := by
  refine pinned_iff_cfactor C₀ hpos₁ hBL hBLt hcof hcofT T hT (fun δ hTδ hker => ?_)
  obtain ⟨ε, hε, R, hRpos, hRQ⟩ := hext δ hTδ
  have hdiff : ∀ o'', R.Q C₀ o'' - M₁.Q C₀ o'' = ε * δ o'' := fun o'' => by rw [hRQ]; ring
  refine ⟨surgery M₁ C₀ R, surgery_isPositive hpos₁ R hRpos, fun p hp obs => ?_, ε, hε,
    fun obs => ?_⟩
  · rw [surgery_QXY R (hBL p hp) obs]
    simp_rw [hdiff]
    have : ∑ o'', cfCoef (M₁.Q (cofSet C₀ p.2)) C₀ p.1 p.2 obs o'' * (ε * δ o'') =
        ε * ∑ o'', cfCoef (M₁.Q (cofSet C₀ p.2)) C₀ p.1 p.2 obs o'' * δ o'' := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro o'' _; ring
    rw [this, hker p hp obs, mul_zero, add_zero]
  · rw [surgery_QXY R hBLt obs]
    simp_rw [hdiff]
    rw [add_sub_cancel_left, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro o'' _; ring

end Main

/-! ## Part C: singleton blocks (any vertex of any graph; every vertex, i.e. every district, of a
Markovian DAG) -/

section Singleton

/-- The structural constraints on a change of the singleton c-factor `Q[{v}] = P(v | do(pa v))`:
locality in `(v, pa v)` and zero sum over the values of `v`. -/
def TLoc (G : SemiMarkovianGraph V U) (v : V) (δ : ObsAssign D → ℝ) : Prop :=
  (∀ obs₁ obs₂ : ObsAssign D, obs₁ v = obs₂ v → (∀ w, G.dir w v → obs₁ w = obs₂ w) →
    δ obs₁ = δ obs₂) ∧
  ∀ obs : ObsAssign D, ∑ val : D.Dom v, δ (Function.update obs v val) = 0

lemma not_dir_self (G : SemiMarkovianGraph V U) (v : V) : ¬ G.dir v v :=
  fun h => G.acyclic v (Relation.TransGen.single h)

/-- `Q[{v}]` is a normalised local kernel in every model. -/
lemma Q_single_local (M : CausalModel G D) (v : V) {obs₁ obs₂ : ObsAssign D}
    (h1 : obs₁ v = obs₂ v) (h2 : ∀ w, G.dir w v → obs₁ w = obs₂ w) :
    M.Q {v} obs₁ = M.Q {v} obs₂ :=
  M.Q_depends_on_set_and_pa {v} (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact h1)
    (fun x hx w hw => by rw [Finset.mem_singleton.mp hx] at hw; exact h2 w hw)

lemma Q_single_sum (M : CausalModel G D) (v : V) (obs : ObsAssign D) :
    ∑ val : D.Dom v, M.Q {v} (Function.update obs v val) = 1 := by
  rw [M.sum_Q_sink (Finset.mem_singleton_self v)
    (fun c hc => by rw [Finset.mem_singleton.mp hc]; exact not_dir_self G v) obs,
    Finset.erase_singleton, M.Q_empty]

/-- **Soundness of `TLoc`**: the difference of the singleton c-factors of ANY two models satisfies
`TLoc` (no input agreement needed). -/
theorem tLoc_sound (M₁ M₂ : CausalModel G D) (v : V) : TLoc G v (M₂.Q {v} - M₁.Q {v}) := by
  refine ⟨fun o₁ o₂ h1 h2 => ?_, fun obs => ?_⟩
  · show M₂.Q {v} o₁ - M₁.Q {v} o₁ = M₂.Q {v} o₂ - M₁.Q {v} o₂
    rw [Q_single_local M₁ v h1 h2, Q_single_local M₂ v h1 h2]
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib, Q_single_sum, sub_self]

/-- **Singleton realisability (any vertex of any graph).**  Every `TLoc` direction is realised by a
surgery that replaces the mechanism of `v` by the latent-free kernel `Q₁[{v}] + ε δ`. -/
theorem extRealisable_singleton {M₁ : CausalModel G D} (hpos₁ : M₁.IsPositive) (v : V) :
    ExtRealisable M₁ {v} (TLoc G v) := by
  intro δ ⟨hloc, hsum⟩
  obtain ⟨ε, hε, hεlt⟩ := exists_pos_mul_abs_lt (fun o => M₁.Q {v} o) δ
    (fun o => M₁.Q_pos_of_isPositive hpos₁ _ o)
  have hq : ∀ o, 0 < M₁.Q {v} o + ε * δ o := by
    intro o
    have h1 := hεlt o
    have h2 : -(ε * |δ o|) ≤ ε * δ o := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) hε.le
    linarith
  let R : ExtReal G D {v} :=
    { E := Unit
      finE := inferInstance
      decE := inferInstance
      neE := inferInstance
      ν := fun _ _ => 1
      ν_nonneg := fun _ _ => zero_le_one
      ν_sum := fun _ => by simp
      r := fun _ o _ => M₁.Q {v} o + ε * δ o
      r_nonneg := fun _ o _ => (hq o).le
      r_local := fun w hw o₁ o₂ _ _ h1 h2 _ => by
        rw [Finset.mem_singleton.mp hw] at h1 h2
        rw [Q_single_local M₁ v h1 h2, hloc o₁ o₂ h1 h2]
      r_sum := fun w hw o _ => by
        rw [Finset.mem_singleton.mp hw]
        rw [Finset.sum_add_distrib, Q_single_sum, ← Finset.mul_sum, hsum o, mul_zero, add_zero] }
  have hRQ : ∀ o, R.Q {v} o = M₁.Q {v} o + ε * δ o := by
    intro o
    show ∑ y : U → Unit, (∏ w ∈ ({v} : Finset V), (M₁.Q {v} o + ε * δ o)) * ∏ u : U, (1 : ℝ) = _
    rw [Fintype.sum_unique]
    simp
  exact ⟨ε, hε.ne', R, fun o => by rw [hRQ]; exact hq o, hRQ⟩

/-- A vertex without latent parents is a block-linear singleton for every query. -/
lemma blockLinear_singleton {v : V} (hv : ∀ u, ¬ G.uHasChild u v) (Y : Finset V) :
    BlockLinear G {v} Y := by
  refine ⟨⟨Finset.inter_subset_left, fun x hx y hy hxy => ?_⟩, fun u ⟨⟨a, ha, hua⟩, _⟩ => ?_⟩
  · have hxv := Finset.mem_singleton.mp hx
    have hyv := Finset.mem_singleton.mp (Finset.inter_subset_left hy)
    rw [hxv, hyv] at hxy
    exact absurd hxy (not_dir_self G v)
  · have hav := Finset.mem_singleton.mp (Finset.inter_subset_left ha)
    subst hav
    exact hv u hua

variable {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}

/-- **General singleton iff (any graph, any inputs, any target).**  If all queries are block-linear
in `{v}` and the cofactors are input-determined, then pinning at a positive `M₁` is exactly the
kernel condition on `TLoc` directions.  No realisability assumption remains. -/
theorem pinned_iff_singleton (v : V) {M₁ : CausalModel G D} (hpos₁ : M₁.IsPositive)
    (hBL : ∀ p ∈ 𝒟, BlockLinear G {v} p.2) (hBLt : BlockLinear G {v} Y)
    (hcof : ∀ p ∈ 𝒟, InputDetermined G D 𝒟 (fun M => M.Q (cofSet {v} p.2)))
    (hcofT : InputDetermined G D 𝒟 (fun M => M.Q (cofSet {v} Y))) :
    PinnedAt G D 𝒟 X Y M₁ ↔ ∀ δ : ObsAssign D → ℝ, TLoc G v δ →
      (∀ p ∈ 𝒟, ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet {v} p.2)) {v} p.1 p.2 obs o'' * δ o'' = 0) →
      ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet {v} Y)) {v} X Y obs o'' * δ o'' = 0 :=
  pinned_iff_cfactor_of_ext {v} hpos₁ hBL hBLt hcof hcofT (TLoc G v)
    (fun M₂ _ _ => tLoc_sound M₁ M₂ v) (extRealisable_singleton hpos₁ v)

/-- **Markovian kernel iff.**  For a vertex `v` with no latent parent (e.g. any vertex of a
Markovian DAG), block-linearity is automatic: with input-determined cofactors, the target is pinned
at `M₁` iff the kernel condition on `TLoc` directions holds.  This holds for every input family
and every target. -/
theorem pinned_iff_kernel_of_noLatent (v : V) (hv : ∀ u, ¬ G.uHasChild u v)
    {M₁ : CausalModel G D} (hpos₁ : M₁.IsPositive)
    (hcof : ∀ p ∈ 𝒟, InputDetermined G D 𝒟 (fun M => M.Q (cofSet {v} p.2)))
    (hcofT : InputDetermined G D 𝒟 (fun M => M.Q (cofSet {v} Y))) :
    PinnedAt G D 𝒟 X Y M₁ ↔ ∀ δ : ObsAssign D → ℝ, TLoc G v δ →
      (∀ p ∈ 𝒟, ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet {v} p.2)) {v} p.1 p.2 obs o'' * δ o'' = 0) →
      ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet {v} Y)) {v} X Y obs o'' * δ o'' = 0 :=
  pinned_iff_singleton v hpos₁ (fun p _ => blockLinear_singleton hv p.2)
    (blockLinear_singleton hv Y) hcof hcofT

/-- The Markovian case (`U` empty). -/
theorem pinned_iff_kernel_markov [IsEmpty U] (v : V) {M₁ : CausalModel G D}
    (hpos₁ : M₁.IsPositive)
    (hcof : ∀ p ∈ 𝒟, InputDetermined G D 𝒟 (fun M => M.Q (cofSet {v} p.2)))
    (hcofT : InputDetermined G D 𝒟 (fun M => M.Q (cofSet {v} Y))) :
    PinnedAt G D 𝒟 X Y M₁ ↔ ∀ δ : ObsAssign D → ℝ, TLoc G v δ →
      (∀ p ∈ 𝒟, ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet {v} p.2)) {v} p.1 p.2 obs o'' * δ o'' = 0) →
      ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet {v} Y)) {v} X Y obs o'' * δ o'' = 0 :=
  pinned_iff_kernel_of_noLatent v (fun u => isEmptyElim u) hpos₁ hcof hcofT

end Singleton

/-! ## Part D: root bidirected edges (latent copy) -/

section Pair

/-- Structural constraints on a change of the pair c-factor `Q[{a,b}]` when `a` is a root:
locality in `(a, b, pa b)` and fixed `a`-marginal (`∑_{x_b} δ = 0`). -/
def TPair (G : SemiMarkovianGraph V U) (a b : V) (δ : ObsAssign D → ℝ) : Prop :=
  (∀ obs₁ obs₂ : ObsAssign D, obs₁ a = obs₂ a → obs₁ b = obs₂ b →
    (∀ w, G.dir w b → obs₁ w = obs₂ w) → δ obs₁ = δ obs₂) ∧
  ∀ obs : ObsAssign D, ∑ val : D.Dom b, δ (Function.update obs b val) = 0

variable {a b : V}

lemma Q_pair_local (M : CausalModel G D) (ha : ∀ w, ¬ G.dir w a) {obs₁ obs₂ : ObsAssign D}
    (h1 : obs₁ a = obs₂ a) (h2 : obs₁ b = obs₂ b) (h3 : ∀ w, G.dir w b → obs₁ w = obs₂ w) :
    M.Q {a, b} obs₁ = M.Q {a, b} obs₂ :=
  M.Q_depends_on_set_and_pa {a, b}
    (fun x hx => by
      rcases Finset.mem_insert.mp hx with hx | hx
      · rw [hx]; exact h1
      · rw [Finset.mem_singleton.mp hx]; exact h2)
    (fun x hx w hw => by
      rcases Finset.mem_insert.mp hx with hx | hx
      · rw [hx] at hw; exact absurd hw (ha w)
      · rw [Finset.mem_singleton.mp hx] at hw; exact h3 w hw)

lemma Q_root_local (M : CausalModel G D) (ha : ∀ w, ¬ G.dir w a) {obs₁ obs₂ : ObsAssign D}
    (h1 : obs₁ a = obs₂ a) : M.Q {a} obs₁ = M.Q {a} obs₂ :=
  Q_single_local M a h1 (fun w hw => absurd hw (ha w))

omit [Fintype V] in
lemma pair_erase (hab : a ≠ b) : ({a, b} : Finset V).erase b = {a} := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hxb, hx | hx⟩
    · exact hx
    · exact absurd hx hxb
  · rintro rfl; exact ⟨hab, Or.inl rfl⟩

lemma Q_pair_sum (M : CausalModel G D) (hab : a ≠ b) (ha : ∀ w, ¬ G.dir w a)
    (obs : ObsAssign D) :
    ∑ val : D.Dom b, M.Q {a, b} (Function.update obs b val) = M.Q {a} obs := by
  rw [M.sum_Q_sink (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) (fun c hc => ?_) obs,
    pair_erase hab]
  rcases Finset.mem_insert.mp hc with hc | hc
  · rw [hc]; exact ha b
  · rw [Finset.mem_singleton.mp hc]; exact not_dir_self G b

/-- **Soundness of `TPair`**: if two models have the same `Q[{a}] = P(a)`, their pair c-factors
differ by a `TPair` direction. -/
theorem tPair_sound (hab : a ≠ b) (ha : ∀ w, ¬ G.dir w a) (M₁ M₂ : CausalModel G D)
    (hQa : ∀ obs, M₁.Q {a} obs = M₂.Q {a} obs) : TPair G a b (M₂.Q {a, b} - M₁.Q {a, b}) := by
  refine ⟨fun o₁ o₂ h1 h2 h3 => ?_, fun obs => ?_⟩
  · show M₂.Q {a, b} o₁ - M₁.Q {a, b} o₁ = M₂.Q {a, b} o₂ - M₁.Q {a, b} o₂
    rw [Q_pair_local M₁ ha h1 h2 h3, Q_pair_local M₂ ha h1 h2 h3]
  · show ∑ val : D.Dom b, (M₂.Q {a, b} (Function.update obs b val) -
      M₁.Q {a, b} (Function.update obs b val)) = 0
    rw [Finset.sum_sub_distrib, Q_pair_sum M₂ hab ha, Q_pair_sum M₁ hab ha, hQa, sub_self]

/-- Integrating a function of one latent coordinate against a product prior. -/
lemma sum_coord_mul_prod {E : Type} [Fintype E] [DecidableEq E] (u₀ : U) (ν : U → E → ℝ)
    (hν : ∀ u, ∑ y, ν u y = 1) (F : E → ℝ) :
    ∑ y : U → E, F (y u₀) * ∏ u : U, ν u (y u) = ∑ z, F z * ν u₀ z := by
  have h1 : ∀ y : U → E, F (y u₀) * ∏ u : U, ν u (y u) =
      ∏ u : U, (if u = u₀ then F (y u) * ν u (y u) else ν u (y u)) := by
    intro y
    have : ∀ u, (if u = u₀ then F (y u) * ν u (y u) else ν u (y u)) =
        (if u = u₀ then F (y u) else 1) * ν u (y u) := by
      intro u; split_ifs <;> ring
    rw [Finset.prod_congr rfl (fun u _ => this u), Finset.prod_mul_distrib,
      Finset.prod_ite_eq' Finset.univ u₀ (fun u => F (y u))]
    simp
  simp_rw [h1]
  trans ∏ u : U, ∑ z, (if u = u₀ then F z * ν u z else ν u z)
  · exact (Fintype.prod_sum (fun u z => if u = u₀ then F z * ν u z else ν u z)).symm
  have h2 : ∀ u, ∑ z, (if u = u₀ then F z * ν u z else ν u z) =
      if u = u₀ then ∑ z, F z * ν u₀ z else 1 := by
    intro u
    split_ifs with h
    · rw [h]
    · exact hν u
  simp_rw [h2]
  rw [Finset.prod_ite_eq' Finset.univ u₀ (fun _ => ∑ z, F z * ν u₀ z)]
  simp

/-- **Root-edge realisability (latent copy).**  Let `u₀` be a latent with children `a ≠ b` and let
`a` be a root (`pa a = ∅`).  Every `TPair` direction is realised by a surgery on `{a, b}` in
which the fresh latent is a copy of `a` drawn from `P(a)`, `a` reads it deterministically, and
`b` reads it through the kernel `(Q₁[{a,b}] + ε δ) / P(a)`.  Other latents of `a`, `b` may exist;
they are ignored by the surgery. -/
theorem extRealisable_pair {M₁ : CausalModel G D} (hpos₁ : M₁.IsPositive) (u₀ : U)
    (hab : a ≠ b) (hua : G.uHasChild u₀ a) (hub : G.uHasChild u₀ b) (ha : ∀ w, ¬ G.dir w a) :
    ExtRealisable M₁ {a, b} (TPair G a b) := by
  intro δ ⟨hloc, hsum⟩
  obtain ⟨ε, hε, hεlt⟩ := exists_pos_mul_abs_lt (fun o => M₁.Q {a, b} o) δ
    (fun o => M₁.Q_pos_of_isPositive hpos₁ _ o)
  let q : ObsAssign D → ℝ := fun o => M₁.Q {a, b} o + ε * δ o
  have hq : ∀ o, 0 < q o := by
    intro o
    have h1 := hεlt o
    have h2 : -(ε * |δ o|) ≤ ε * δ o := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) hε.le
    show 0 < M₁.Q {a, b} o + ε * δ o
    linarith
  have hqloc : ∀ o₁ o₂ : ObsAssign D, o₁ a = o₂ a → o₁ b = o₂ b →
      (∀ w, G.dir w b → o₁ w = o₂ w) → q o₁ = q o₂ := fun o₁ o₂ h1 h2 h3 => by
    show M₁.Q {a, b} o₁ + ε * δ o₁ = M₁.Q {a, b} o₂ + ε * δ o₂
    rw [Q_pair_local M₁ ha h1 h2 h3, hloc o₁ o₂ h1 h2 h3]
  have hqsum : ∀ o, ∑ val : D.Dom b, q (Function.update o b val) = M₁.Q {a} o := fun o => by
    show ∑ val : D.Dom b, (M₁.Q {a, b} (Function.update o b val) +
      ε * δ (Function.update o b val)) = _
    rw [Finset.sum_add_distrib, Q_pair_sum M₁ hab ha, ← Finset.mul_sum, hsum o, mul_zero,
      add_zero]
  let o₀ : ObsAssign D := fun v => Classical.choice (D.nonempty v)
  let qa : D.Dom a → ℝ := fun x => M₁.Q {a} (Function.update o₀ a x)
  have hqa_pos : ∀ x, 0 < qa x := fun x => M₁.Q_pos_of_isPositive hpos₁ _ _
  have hqa_eq : ∀ o : ObsAssign D, M₁.Q {a} o = qa (o a) := fun o =>
    Q_root_local M₁ ha (by simp)
  have hqa_sum : ∑ x, qa x = 1 := Q_single_sum M₁ a o₀
  have hba : b ≠ a := hab.symm
  let R : ExtReal G D {a, b} :=
    { E := D.Dom a
      finE := inferInstance
      decE := inferInstance
      neE := inferInstance
      ν := fun _ x => qa x
      ν_nonneg := fun _ x => (hqa_pos x).le
      ν_sum := fun _ => hqa_sum
      r := fun w o y => if w = a then (if o a = y u₀ then 1 else 0)
        else q (Function.update o a (y u₀)) / qa (y u₀)
      r_nonneg := fun w o y => by
        split_ifs
        · exact zero_le_one
        · exact le_refl 0
        · exact (div_pos (hq _) (hqa_pos _)).le
      r_local := fun w hw o₁ o₂ y₁ y₂ h1 h2 h3 => by
        rcases Finset.mem_insert.mp hw with rfl | hw
        · simp only [ite_true]
          rw [h1, h3 u₀ hua]
        · obtain rfl := Finset.mem_singleton.mp hw
          simp only [hba, ite_false]
          rw [h3 u₀ hub]
          congr 1
          apply hqloc
          · simp
          · rw [Function.update_of_ne hba, Function.update_of_ne hba]; exact h1
          · intro w' hw'
            by_cases hw'a : w' = a
            · rw [hw'a]; simp
            · rw [Function.update_of_ne hw'a, Function.update_of_ne hw'a]; exact h2 w' hw'
      r_sum := fun w hw o y => by
        rcases Finset.mem_insert.mp hw with rfl | hw
        · simp
        · obtain rfl := Finset.mem_singleton.mp hw
          simp only [hba, ite_false]
          rw [← Finset.sum_div]
          have hc : ∀ val : D.Dom w, Function.update (Function.update o w val) a (y u₀) =
              Function.update (Function.update o a (y u₀)) w val := fun val =>
            Function.update_comm hba val (y u₀) o
          simp_rw [hc]
          rw [hqsum, hqa_eq, Function.update_self, div_self (hqa_pos _).ne'] }
  have hRQ : ∀ o, R.Q {a, b} o = q o := by
    intro o
    show ∑ y : U → D.Dom a, (∏ w ∈ ({a, b} : Finset V),
      (if w = a then (if o a = y u₀ then (1 : ℝ) else 0)
        else q (Function.update o a (y u₀)) / qa (y u₀))) * ∏ u : U, qa (y u) = q o
    simp only [Finset.prod_pair hab, ite_true, hba, ite_false]
    rw [sum_coord_mul_prod u₀ (fun _ x => qa x) (fun _ => hqa_sum)
      (fun z => (if o a = z then (1 : ℝ) else 0) * (q (Function.update o a z) / qa z))]
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq Finset.univ (o a), if_pos (Finset.mem_univ _), Function.update_eq_self,
      div_mul_cancel₀ _ (hqa_pos _).ne']
  exact ⟨ε, hε.ne', R, fun o => by rw [hRQ]; exact hq o, hRQ⟩

variable {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}

/-- **Root-edge iff (any graph).**  Block `C₀ = {a, b}` with a latent `u₀` on `a ↔ b` and `a` a root.
If the queries are block-linear in `{a,b}`, the cofactors and `P(a) = Q[{a}]` are input-determined,
then pinning at any positive `M₁` is exactly the kernel condition on `TPair` directions. -/
theorem pinned_iff_pair (u₀ : U) (hab : a ≠ b) (hua : G.uHasChild u₀ a) (hub : G.uHasChild u₀ b)
    (ha : ∀ w, ¬ G.dir w a) {M₁ : CausalModel G D} (hpos₁ : M₁.IsPositive)
    (hBL : ∀ p ∈ 𝒟, BlockLinear G {a, b} p.2) (hBLt : BlockLinear G {a, b} Y)
    (hcof : ∀ p ∈ 𝒟, InputDetermined G D 𝒟 (fun M => M.Q (cofSet {a, b} p.2)))
    (hcofT : InputDetermined G D 𝒟 (fun M => M.Q (cofSet {a, b} Y)))
    (hQa : InputDetermined G D 𝒟 (fun M => M.Q {a})) :
    PinnedAt G D 𝒟 X Y M₁ ↔ ∀ δ : ObsAssign D → ℝ, TPair G a b δ →
      (∀ p ∈ 𝒟, ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet {a, b} p.2)) {a, b} p.1 p.2 obs o'' * δ o'' = 0) →
      ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet {a, b} Y)) {a, b} X Y obs o'' * δ o'' = 0 :=
  pinned_iff_cfactor_of_ext {a, b} hpos₁ hBL hBLt hcof hcofT (TPair G a b)
    (fun M₂ hpos₂ hag => tPair_sound hab ha M₁ M₂
      (fun obs => congrFun (hQa M₁ M₂ hpos₁ hpos₂ hag) obs))
    (extRealisable_pair hpos₁ u₀ hab hua hub ha)

end Pair

/-! ## Part D': one-sided bidirected edges (response-function latent)

The root condition of Part D generalises to **`pa(a) ⊆ pa(b)` and `b ↛ a`** ("parents on one end"):
the fresh latent is a random *response function* `f : V-assignments → Dom a`, with independent
coordinates `f(o) ~ P(a | pa a = o)`, `a := f(π o)` (where `π` keeps only the `pa a` coordinates),
and `b` reads `f(π o)` through the kernel `(Q₁[{a,b}] + ε δ) / P(a | pa a)`. -/

section Edge

variable {a b : V}

/-- Keep the `pa a` coordinates of an assignment, reset the rest to `o₀`. -/
def paProj (G : SemiMarkovianGraph V U) (a : V) (o₀ o : ObsAssign D) : ObsAssign D :=
  fun v => if G.dir v a then o v else o₀ v

lemma paProj_congr {o₀ o₁ o₂ : ObsAssign D} (h : ∀ w, G.dir w a → o₁ w = o₂ w) :
    paProj G a o₀ o₁ = paProj G a o₀ o₂ := by
  funext v; unfold paProj; split_ifs with hv
  · exact h v hv
  · rfl

lemma paProj_update {o₀ o : ObsAssign D} {c : V} (hc : ¬ G.dir c a) (x : D.Dom c) :
    paProj G a o₀ (Function.update o c x) = paProj G a o₀ o := by
  apply paProj_congr
  intro w hw
  have : w ≠ c := fun h => hc (h ▸ hw)
  exact Function.update_of_ne this x o

lemma paProj_idem (o₀ o : ObsAssign D) :
    paProj G a o₀ (paProj G a o₀ o) = paProj G a o₀ o := by
  funext v; unfold paProj; split_ifs <;> rfl

lemma Q_edge_local (M : CausalModel G D) (hpa : ∀ w, G.dir w a → G.dir w b)
    {obs₁ obs₂ : ObsAssign D}
    (h1 : obs₁ a = obs₂ a) (h2 : obs₁ b = obs₂ b) (h3 : ∀ w, G.dir w b → obs₁ w = obs₂ w) :
    M.Q {a, b} obs₁ = M.Q {a, b} obs₂ :=
  M.Q_depends_on_set_and_pa {a, b}
    (fun x hx => by
      rcases Finset.mem_insert.mp hx with hx | hx
      · rw [hx]; exact h1
      · rw [Finset.mem_singleton.mp hx]; exact h2)
    (fun x hx w hw => by
      rcases Finset.mem_insert.mp hx with hx | hx
      · rw [hx] at hw; exact h3 w (hpa w hw)
      · rw [Finset.mem_singleton.mp hx] at hw; exact h3 w hw)

lemma Q_edge_sum (M : CausalModel G D) (hab : a ≠ b) (hba : ¬ G.dir b a) (obs : ObsAssign D) :
    ∑ val : D.Dom b, M.Q {a, b} (Function.update obs b val) = M.Q {a} obs := by
  rw [M.sum_Q_sink (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) (fun c hc => ?_) obs,
    pair_erase hab]
  rcases Finset.mem_insert.mp hc with hc | hc
  · rw [hc]; exact hba
  · rw [Finset.mem_singleton.mp hc]; exact not_dir_self G b

/-- **Soundness of `TPair` for one-sided edges**: models with the same `Q[{a}] = P(a | do pa a)`
have pair c-factors differing by a `TPair` direction. -/
theorem tEdge_sound (hab : a ≠ b) (hba : ¬ G.dir b a) (hpa : ∀ w, G.dir w a → G.dir w b)
    (M₁ M₂ : CausalModel G D) (hQa : ∀ obs, M₁.Q {a} obs = M₂.Q {a} obs) :
    TPair G a b (M₂.Q {a, b} - M₁.Q {a, b}) := by
  refine ⟨fun o₁ o₂ h1 h2 h3 => ?_, fun obs => ?_⟩
  · show M₂.Q {a, b} o₁ - M₁.Q {a, b} o₁ = M₂.Q {a, b} o₂ - M₁.Q {a, b} o₂
    rw [Q_edge_local M₁ hpa h1 h2 h3, Q_edge_local M₂ hpa h1 h2 h3]
  · show ∑ val : D.Dom b, (M₂.Q {a, b} (Function.update obs b val) -
      M₁.Q {a, b} (Function.update obs b val)) = 0
    rw [Finset.sum_sub_distrib, Q_edge_sum M₂ hab hba, Q_edge_sum M₁ hab hba, hQa, sub_self]

/-- **One-sided edge realisability.**  Let `u₀` be a latent with children `a ≠ b`, `b ↛ a` and
`pa a ⊆ pa b`.  Then every `TPair` direction is realised by a surgery on `{a, b}` whose fresh
latent is a random response function for `a`. -/
theorem extRealisable_edge {M₁ : CausalModel G D} (hpos₁ : M₁.IsPositive) (u₀ : U)
    (hab : a ≠ b) (hua : G.uHasChild u₀ a) (hub : G.uHasChild u₀ b) (hba : ¬ G.dir b a)
    (hpa : ∀ w, G.dir w a → G.dir w b) :
    ExtRealisable M₁ {a, b} (TPair G a b) := by
  intro δ ⟨hloc, hsum⟩
  obtain ⟨ε, hε, hεlt⟩ := exists_pos_mul_abs_lt (fun o => M₁.Q {a, b} o) δ
    (fun o => M₁.Q_pos_of_isPositive hpos₁ _ o)
  let q : ObsAssign D → ℝ := fun o => M₁.Q {a, b} o + ε * δ o
  have hq : ∀ o, 0 < q o := by
    intro o
    have h1 := hεlt o
    have h2 : -(ε * |δ o|) ≤ ε * δ o := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) hε.le
    show 0 < M₁.Q {a, b} o + ε * δ o
    linarith
  have hqloc : ∀ o₁ o₂ : ObsAssign D, o₁ a = o₂ a → o₁ b = o₂ b →
      (∀ w, G.dir w b → o₁ w = o₂ w) → q o₁ = q o₂ := fun o₁ o₂ h1 h2 h3 => by
    show M₁.Q {a, b} o₁ + ε * δ o₁ = M₁.Q {a, b} o₂ + ε * δ o₂
    rw [Q_edge_local M₁ hpa h1 h2 h3, hloc o₁ o₂ h1 h2 h3]
  have hqsum : ∀ o, ∑ val : D.Dom b, q (Function.update o b val) = M₁.Q {a} o := fun o => by
    show ∑ val : D.Dom b, (M₁.Q {a, b} (Function.update o b val) +
      ε * δ (Function.update o b val)) = _
    rw [Finset.sum_add_distrib, Q_edge_sum M₁ hab hba, ← Finset.mul_sum, hsum o, mul_zero,
      add_zero]
  let o₀ : ObsAssign D := fun v => Classical.choice (D.nonempty v)
  let π : ObsAssign D → ObsAssign D := paProj G a o₀
  have haa : ¬ G.dir a a := not_dir_self G a
  -- `qa o x = P(a = x | pa a = o)`
  let qa : ObsAssign D → D.Dom a → ℝ := fun o x => M₁.Q {a} (Function.update (π o) a x)
  have hqa_pos : ∀ o x, 0 < qa o x := fun o x => M₁.Q_pos_of_isPositive hpos₁ _ _
  have hqa_eq : ∀ (o : ObsAssign D) (x : D.Dom a),
      M₁.Q {a} (Function.update o a x) = qa o x := fun o x => by
    apply Q_single_local M₁ a (by simp)
    intro w hw
    have hwa : w ≠ a := fun h => haa (h ▸ hw)
    rw [Function.update_of_ne hwa, Function.update_of_ne hwa]
    show o w = (if G.dir w a then o w else o₀ w)
    rw [if_pos hw]
  have hqa_sum : ∀ o, ∑ x, qa o x = 1 := fun o => Q_single_sum M₁ a (π o)
  have hqa_proj : ∀ o x, qa (π o) x = qa o x := fun o x => by
    show M₁.Q {a} (Function.update (paProj G a o₀ (paProj G a o₀ o)) a x) =
      M₁.Q {a} (Function.update (paProj G a o₀ o) a x)
    rw [paProj_idem]
  have hπb : ∀ o (x : D.Dom b), π (Function.update o b x) = π o := fun o x =>
    paProj_update hba x
  have hπa : ∀ o (x : D.Dom a), π (Function.update o a x) = π o := fun o x =>
    paProj_update haa x
  have hπloc : ∀ o₁ o₂ : ObsAssign D, (∀ w, G.dir w b → o₁ w = o₂ w) → π o₁ = π o₂ :=
    fun o₁ o₂ h => paProj_congr (fun w hw => h w (hpa w hw))
  have hba' : b ≠ a := hab.symm
  let R : ExtReal G D {a, b} :=
    { E := ObsAssign D → D.Dom a
      finE := inferInstance
      decE := inferInstance
      neE := inferInstance
      ν := fun _ f => ∏ o : ObsAssign D, qa o (f o)
      ν_nonneg := fun _ f => Finset.prod_nonneg (fun o _ => (hqa_pos o (f o)).le)
      ν_sum := fun _ => by
        rw [← Fintype.prod_sum (fun o x => qa o x)]
        simp [hqa_sum]
      r := fun w o y => if w = a then (if o a = y u₀ (π o) then 1 else 0)
        else q (Function.update o a (y u₀ (π o))) / qa o (y u₀ (π o))
      r_nonneg := fun w o y => by
        split_ifs
        · exact zero_le_one
        · exact le_refl 0
        · exact (div_pos (hq _) (hqa_pos _ _)).le
      r_local := fun w hw o₁ o₂ y₁ y₂ h1 h2 h3 => by
        rcases Finset.mem_insert.mp hw with rfl | hw
        · simp only [ite_true]
          have hp : π o₁ = π o₂ := paProj_congr h2
          rw [h1, h3 u₀ hua, hp]
        · obtain rfl := Finset.mem_singleton.mp hw
          simp only [hba', ite_false]
          have hp : π o₁ = π o₂ := hπloc o₁ o₂ h2
          rw [h3 u₀ hub, hp]
          congr 1
          · apply hqloc
            · simp
            · rw [Function.update_of_ne hba', Function.update_of_ne hba']; exact h1
            · intro w' hw'
              by_cases hw'a : w' = a
              · rw [hw'a]; simp
              · rw [Function.update_of_ne hw'a, Function.update_of_ne hw'a]; exact h2 w' hw'
          · show M₁.Q {a} (Function.update (π o₁) a _) = M₁.Q {a} (Function.update (π o₂) a _)
            rw [hp]
      r_sum := fun w hw o y => by
        rcases Finset.mem_insert.mp hw with rfl | hw
        · simp only [ite_true, Function.update_self, hπa]
          simp
        · obtain rfl := Finset.mem_singleton.mp hw
          simp only [hba', ite_false, hπb]
          have hqab : ∀ val : D.Dom w, qa (Function.update o w val) (y u₀ (π o)) =
              qa o (y u₀ (π o)) := fun val => by
            show M₁.Q {a} (Function.update (π (Function.update o w val)) a _) =
              M₁.Q {a} (Function.update (π o) a _)
            rw [hπb]
          simp_rw [hqab]
          rw [← Finset.sum_div]
          have hc : ∀ val : D.Dom w, Function.update (Function.update o w val) a (y u₀ (π o)) =
              Function.update (Function.update o a (y u₀ (π o))) w val := fun val =>
            Function.update_comm hba' val _ o
          simp_rw [hc]
          rw [hqsum, hqa_eq, div_self (hqa_pos _ _).ne'] }
  have hRQ : ∀ o, R.Q {a, b} o = q o := by
    intro o
    show ∑ y : U → (ObsAssign D → D.Dom a), (∏ w ∈ ({a, b} : Finset V),
      (if w = a then (if o a = y u₀ (π o) then (1 : ℝ) else 0)
        else q (Function.update o a (y u₀ (π o))) / qa o (y u₀ (π o)))) *
        ∏ u : U, (∏ o' : ObsAssign D, qa o' (y u o')) = q o
    simp only [Finset.prod_pair hab, ite_true, hba', ite_false]
    let G' : D.Dom a → ℝ := fun z => (if o a = z then (1 : ℝ) else 0) *
      (q (Function.update o a z) / qa o z)
    have hν1 : ∀ _u : U, ∑ f : ObsAssign D → D.Dom a, ∏ o' : ObsAssign D, qa o' (f o') = 1 :=
      fun _ => by rw [← Fintype.prod_sum (fun o x => qa o x)]; simp [hqa_sum]
    have h1 := sum_coord_mul_prod (E := ObsAssign D → D.Dom a) u₀
      (fun (_ : U) (f : ObsAssign D → D.Dom a) => ∏ o' : ObsAssign D, qa o' (f o')) hν1
      (fun f => G' (f (π o)))
    have h2 := sum_coord_mul_prod (E := D.Dom a) (π o) (fun o' x => qa o' x) hqa_sum G'
    simp only [G'] at h1 h2
    rw [h1, h2]
    simp only [ite_mul, one_mul, zero_mul, hqa_proj]
    rw [Finset.sum_ite_eq Finset.univ (o a), if_pos (Finset.mem_univ _), Function.update_eq_self,
      div_mul_cancel₀ _ (hqa_pos _ _).ne']
  exact ⟨ε, hε.ne', R, fun o => by rw [hRQ]; exact hq o, hRQ⟩

variable {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}

/-- **One-sided edge iff (any graph).**  Block `{a, b}` with a latent on `a ↔ b`, `b ↛ a` and
`pa a ⊆ pa b`.  For block-linear queries with input-determined cofactors and input-determined
`Q[{a}]`, pinning at any positive `M₁` is exactly the kernel condition on `TPair` directions. -/
theorem pinned_iff_edge (u₀ : U) (hab : a ≠ b) (hua : G.uHasChild u₀ a)
    (hub : G.uHasChild u₀ b) (hba : ¬ G.dir b a) (hpa : ∀ w, G.dir w a → G.dir w b)
    {M₁ : CausalModel G D} (hpos₁ : M₁.IsPositive)
    (hBL : ∀ p ∈ 𝒟, BlockLinear G {a, b} p.2) (hBLt : BlockLinear G {a, b} Y)
    (hcof : ∀ p ∈ 𝒟, InputDetermined G D 𝒟 (fun M => M.Q (cofSet {a, b} p.2)))
    (hcofT : InputDetermined G D 𝒟 (fun M => M.Q (cofSet {a, b} Y)))
    (hQa : InputDetermined G D 𝒟 (fun M => M.Q {a})) :
    PinnedAt G D 𝒟 X Y M₁ ↔ ∀ δ : ObsAssign D → ℝ, TPair G a b δ →
      (∀ p ∈ 𝒟, ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet {a, b} p.2)) {a, b} p.1 p.2 obs o'' * δ o'' = 0) →
      ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet {a, b} Y)) {a, b} X Y obs o'' * δ o'' = 0 :=
  pinned_iff_cfactor_of_ext {a, b} hpos₁ hBL hBLt hcof hcofT (TPair G a b)
    (fun M₂ hpos₂ hag => tEdge_sound hab hba hpa M₁ M₂
      (fun obs => congrFun (hQa M₁ M₂ hpos₁ hpos₂ hag) obs))
    (extRealisable_edge hpos₁ u₀ hab hua hub hba hpa)

end Edge

/-! ## Part E: sanity check — the phase graph as a corollary of the root-edge theorem -/

section PhaseCorollary

variable {D : ObsDomain (Fin 3)}

lemma phase_Q1_inputDetermined {𝒟 : Finset (Finset (Fin 3) × Finset (Fin 3))}
    (hWT : (({0, 1} : Finset (Fin 3)), (∅ : Finset (Fin 3))) ∈ 𝒟) :
    InputDetermined phaseGraph D 𝒟 (fun M => M.Q ({1} : Finset (Fin 3))) := by
  intro M₁ M₂ h₁ _ hag
  funext o
  dsimp only
  rw [phase_Q1_eq_K, phase_Q1_eq_K,
    (phase_KP_of_agree h₁ (hag (({0, 1} : Finset (Fin 3)), (∅ : Finset (Fin 3))) hWT)).1]

lemma phase_Q0_inputDetermined {𝒟 : Finset (Finset (Fin 3) × Finset (Fin 3))}
    (hWT : (({0, 1} : Finset (Fin 3)), (∅ : Finset (Fin 3))) ∈ 𝒟) :
    InputDetermined phaseGraph D 𝒟 (fun M => M.Q ({0} : Finset (Fin 3))) := by
  intro M₁ M₂ h₁ _ hag
  funext o
  dsimp only
  rw [phase_Q0_eq_P, phase_Q0_eq_P,
    (phase_KP_of_agree h₁ (hag (({0, 1} : Finset (Fin 3)), (∅ : Finset (Fin 3))) hWT)).2]

lemma phase_root_edge_hyps :
    (0 : Fin 3) ≠ 2 ∧ phaseGraph.uHasChild () 0 ∧ phaseGraph.uHasChild () 2 ∧
      ∀ w, ¬ phaseGraph.dir w 0 := by
  refine ⟨by decide, Or.inl rfl, Or.inr rfl, fun w => ?_⟩
  fin_cases w <;> simp [phaseGraph]

/-- **Phase graph via the graphical root-edge theorem.**  `W ↔ S` with `W` a root is a root edge,
so `pinned_iff_pair` applies to `phaseInputs` with no phase-specific realisation argument. -/
theorem phase_pinned_iff_pair {M₁ : CausalModel phaseGraph D} (hpos₁ : M₁.IsPositive) :
    PinnedAt phaseGraph D phaseInputs ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) M₁ ↔
      ∀ δ : ObsAssign D → ℝ, TPair phaseGraph 0 2 δ →
      (∀ p ∈ phaseInputs, ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet ({0, 2} : Finset (Fin 3)) p.2))
        ({0, 2} : Finset (Fin 3)) p.1 p.2 obs o'' * δ o'' = 0) →
      ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet ({0, 2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3))))
        ({0, 2} : Finset (Fin 3)) ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) obs o'' *
          δ o'' = 0 := by
  obtain ⟨hab, hua, hub, ha⟩ := phase_root_edge_hyps
  have hWT : (({0, 1} : Finset (Fin 3)), (∅ : Finset (Fin 3))) ∈ phaseInputs := by
    simp [phaseInputs]
  have hmem : ∀ p ∈ phaseInputs, p.2 = ∅ ∨ p.2 = ({0} : Finset (Fin 3)) := by
    intro p hp
    simp only [phaseInputs, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> simp
  have hc0 : cofSet ({0, 2} : Finset (Fin 3)) ∅ = {1} := by decide
  have hc1 : cofSet ({0, 2} : Finset (Fin 3)) {0} = {1} := by decide
  have hc2 : cofSet ({0, 2} : Finset (Fin 3)) {0, 1} = ∅ := by decide
  refine pinned_iff_pair () hab hua hub ha hpos₁ (fun p hp => ?_) phase_blockLinear.2.2
    (fun p hp => ?_) ?_ (phase_Q0_inputDetermined hWT)
  · rcases hmem p hp with h | h <;> rw [h]
    · exact phase_blockLinear.1
    · exact phase_blockLinear.2.1
  · rcases hmem p hp with h | h <;> rw [h]
    · rw [hc0]; exact phase_Q1_inputDetermined hWT
    · rw [hc1]; exact phase_Q1_inputDetermined hWT
  · rw [hc2]; intro M₁ M₂ _ _ _; funext o; exact (M₁.Q_empty o).trans (M₂.Q_empty o).symm

/-- Consistency with the phase-specific criterion `phase_pinned_iff_fibre` (proved earlier with
the hand-built `PhaseParams` realisation): the two kernel conditions are equivalent. -/
theorem phase_pair_condition_iff_fibre {M₁ : CausalModel phaseGraph D} (hpos₁ : M₁.IsPositive) :
    (∀ δ : ObsAssign D → ℝ, TPair phaseGraph 0 2 δ →
      (∀ p ∈ phaseInputs, ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet ({0, 2} : Finset (Fin 3)) p.2))
        ({0, 2} : Finset (Fin 3)) p.1 p.2 obs o'' * δ o'' = 0) →
      ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet ({0, 2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3))))
        ({0, 2} : Finset (Fin 3)) ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) obs o'' *
          δ o'' = 0) ↔
      ∀ δ, phaseN (phaseK M₁) δ → ∀ t s, ∑ w, δ (w, t, s) = 0 :=
  (phase_pinned_iff_pair hpos₁).symm.trans (phase_pinned_iff_fibre hpos₁)

end PhaseCorollary

/-! ## Part F: a non-phase Markovian instance — the chain `W → T → S` -/

section Chain

variable {D : ObsDomain (Fin 3)}

/-- The Markovian chain `0 = W → 1 = T → 2 = S` (no latents). -/
def chainGraph : SemiMarkovianGraph (Fin 3) Empty where
  dir x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)
  decDir x y := inferInstanceAs (Decidable ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)))
  uChild₁ u := u.elim
  uChild₂ u := u.elim
  uChild_ne u := u.elim
  acyclic v h := by
    have hlt : ∀ a b : Fin 3,
        Relation.TransGen (fun x y : Fin 3 => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)) a b →
          a.val < b.val := by
      intro a b hab
      induction hab with
      | single h1 => rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ h2 ih => rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact lt_irrefl v.val (hlt v v h)

/-- Inputs `P(W, T)` and `P(W, S)`. -/
def chainInputs : Finset (Finset (Fin 3) × Finset (Fin 3)) := {({0, 1}, ∅), ({0, 2}, ∅)}

/-- **Chain instance of the Markovian kernel iff.**  For `W → T → S` with inputs `P(W,T)`, `P(W,S)`
and target `p(s | t) = Q({S}, {W,T})`, at every positive `M₁`: pinned iff every `TLoc` direction
for `S` killed by the two input coefficient maps is killed by the target map.  (Numerically, see
`research/track3/realisability/chain_check.py`: the condition holds iff `P(W,T)` has full column
rank, i.e. generically iff `|T| ≤ |W|`.) -/
theorem chain_pinned_iff {M₁ : CausalModel chainGraph D} (hpos₁ : M₁.IsPositive) :
    PinnedAt chainGraph D chainInputs ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) M₁ ↔
      ∀ δ : ObsAssign D → ℝ, TLoc chainGraph 2 δ →
      (∀ p ∈ chainInputs, ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet ({2} : Finset (Fin 3)) p.2))
        {2} p.1 p.2 obs o'' * δ o'' = 0) →
      ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3))))
        {2} ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) obs o'' * δ o'' = 0 := by
  have hmem : ∀ p ∈ chainInputs, p.2 = ∅ := by
    intro p hp
    simp only [chainInputs, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> rfl
  have hc0 : cofSet ({2} : Finset (Fin 3)) ∅ = {0, 1} := by decide
  have hc2 : cofSet ({2} : Finset (Fin 3)) {0, 1} = ∅ := by decide
  have hWT : (({0, 1} : Finset (Fin 3)), (∅ : Finset (Fin 3))) ∈ chainInputs := by
    simp [chainInputs]
  have hanc : chainGraph.IsAncestralIn ({0, 1} : Finset (Fin 3)) (Finset.univ \ ∅) := by
    simp only [SemiMarkovianGraph.IsAncestralIn]
    refine ⟨by decide, ?_⟩
    intro x _ y hy hxy
    fin_cases x <;> fin_cases y <;> simp_all [chainGraph]
  refine pinned_iff_kernel_markov 2 hpos₁ (fun p hp => ?_) ?_
  · rw [hmem p hp, hc0]
    intro M₁ M₂ _ _ hag
    funext o
    dsimp only
    have h := hag (({0, 1} : Finset (Fin 3)), (∅ : Finset (Fin 3))) hWT o
    rwa [QXY_eq_Q_of_ancestral M₁ (Finset.disjoint_empty_right _) hanc,
      QXY_eq_Q_of_ancestral M₂ (Finset.disjoint_empty_right _) hanc] at h
  · rw [hc2]; intro M₁ M₂ _ _ _; funext o; exact (M₁.Q_empty o).trans (M₂.Q_empty o).symm

end Chain

/-! ## Part G: non-vacuity — a positive model on every graph and domain -/

section Uniform

/-- The uniform model: trivial latents, every mechanism uniform. -/
noncomputable def uniformModel (G : SemiMarkovianGraph V U) (D : ObsDomain V) : CausalModel G D where
  DomU := fun _ => Unit
  finU := fun _ => inferInstance
  decU := fun _ => inferInstance
  nonemptyU := fun _ => inferInstance
  pU := fun _ _ => 1
  pU_nonneg := fun _ _ => zero_le_one
  pU_sum_one := fun _ => by simp
  pV := fun v _ _ => 1 / (Fintype.card (D.Dom v) : ℝ)
  pV_nonneg := fun v _ _ => by
    have : (0 : ℝ) < Fintype.card (D.Dom v) := by exact_mod_cast Fintype.card_pos
    exact (div_pos one_pos this).le
  pV_local := fun _ _ _ _ _ _ _ _ => rfl
  pV_sum_one := fun v _ _ => by
    have : (0 : ℝ) < Fintype.card (D.Dom v) := by exact_mod_cast Fintype.card_pos
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp

theorem uniformModel_isPositive : (uniformModel G D).IsPositive := by
  intro obs
  unfold CausalModel.Pobs CausalModel.Q
  apply Finset.sum_pos
  · intro lat _
    apply mul_pos
    · apply Finset.prod_pos
      intro v _
      have : (0 : ℝ) < Fintype.card (D.Dom v) := by exact_mod_cast Fintype.card_pos
      exact div_pos one_pos this
    · apply Finset.prod_pos; intro u _; exact one_pos
  · exact Finset.univ_nonempty

/-- Every graph and every domain carries a positive model, so every theorem above with a positive
`M₁` hypothesis is non-vacuous. -/
theorem exists_positive_model (G : SemiMarkovianGraph V U) (D : ObsDomain V) :
    ∃ M : CausalModel G D, M.IsPositive :=
  ⟨uniformModel G D, uniformModel_isPositive⟩

end Uniform

/-! ## Part H: where realisability fails — two roots with no common latent

Let `a ≠ c` be roots with no common latent.  Then `P(a, c) = P(a) P(c)` in every model, so the inputs
`{P(a), P(c)}` pin the target `P(a, c)` at every positive model.  In the block coordinate
`h = P(V) = Q[V]` the data are linear, with constant (input-determined) coefficients: the inputs
and the target are marginals of `h`, so soundness of the linear fibre holds trivially.  But the
interaction direction `δ = 1_{00} - 1_{01} - 1_{10} + 1_{11}` (on two values of `a` and of `c`) lies in the
linear fibre and moves the target.  The *conclusion* of the fibre iff is false, so its
realisability hypothesis must fail.  Instantiated on the bidirected path `a ↔ b ↔ c`, this shows
that even a single **district** (`C₀ = V`) need not be realisable with `T` = locality +
normalisation: its c-factor obeys the nonlinear constraint `a ⊥ c`.  The statement uses the
abstract fibre form `pinned_iff_of_fibre` (no `cfCoef` reformulation is proved here). -/

section Factor

variable {a c : V}

/-- Marginal of a block function onto the coordinates `X` (the query map for `Y = ∅`). -/
noncomputable def margin (X : Finset V) (δ : ObsAssign D → ℝ) (obs : ObsAssign D) : ℝ :=
  ∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign D => AgreeOn (X ∪ ∅) o' obs), δ o'

lemma QXY_empty_eq_margin (M : CausalModel G D) (X : Finset V) (obs : ObsAssign D) :
    M.QXY X ∅ obs = margin X (M.Q (Finset.univ \ ∅)) obs := rfl

/-- For two roots with no common latent, `P(a, c) = P(a) · P(c)` in every model. -/
theorem QXY_roots_factor (M : CausalModel G D) (hac : a ≠ c) (ha : ∀ w, ¬ G.dir w a)
    (hc : ∀ w, ¬ G.dir w c) (hnc : ∀ u, ¬ (G.uHasChild u a ∧ G.uHasChild u c))
    (obs : ObsAssign D) :
    M.QXY {a, c} ∅ obs = M.QXY {a} ∅ obs * M.QXY {c} ∅ obs := by
  have hanc : ∀ S : Finset V, (∀ y ∈ S, y = a ∨ y = c) →
      G.IsAncestralIn S (Finset.univ \ ∅) := by
    intro S hS
    refine ⟨fun x _ => by simp, fun x _ y hy hxy => ?_⟩
    rcases hS y hy with rfl | rfl
    · exact absurd hxy (ha x)
    · exact absurd hxy (hc x)
  rw [QXY_eq_Q_of_ancestral M (Finset.disjoint_empty_right _)
      (hanc _ (fun y hy => by simp at hy; exact hy)) obs,
    QXY_eq_Q_of_ancestral M (Finset.disjoint_empty_right _)
      (hanc _ (fun y hy => Or.inl (Finset.mem_singleton.mp hy))) obs,
    QXY_eq_Q_of_ancestral M (Finset.disjoint_empty_right _)
      (hanc _ (fun y hy => Or.inr (Finset.mem_singleton.mp hy))) obs,
    Finset.insert_eq]
  refine M.Q_union_of_no_cross_confounder (Finset.disjoint_singleton.mpr hac) (fun u => ?_) obs
  rintro ⟨⟨x, hx, hux⟩, ⟨y, hy, huy⟩⟩
  rw [Finset.mem_singleton.mp hx] at hux
  rw [Finset.mem_singleton.mp hy] at huy
  exact hnc u ⟨hux, huy⟩

/-- The inputs `{P(a), P(c)}`. -/
def rootInputs (a c : V) : Finset (Finset V × Finset V) := {({a}, ∅), ({c}, ∅)}

/-- The linear fibre of `rootInputs` in the block coordinate `h = Q[V]`. -/
def rootN (a c : V) (δ : ObsAssign D → ℝ) : Prop :=
  (∀ obs, margin {a} δ obs = 0) ∧ ∀ obs, margin {c} δ obs = 0

/-- Indicator of a single assignment. -/
noncomputable def ind (p o : ObsAssign D) : ℝ := if o = p then 1 else 0

lemma sum_ind_filter (P : ObsAssign D → Prop) [DecidablePred P] (p : ObsAssign D) :
    ∑ o' ∈ Finset.univ.filter P, ind p o' = if P p then 1 else 0 := by
  unfold ind
  rw [Finset.sum_ite_eq']
  simp

/-- The interaction direction on two values of `a` and two values of `c`. -/
noncomputable def interDir (a c : V) (o₀ : ObsAssign D) (x₀ x₁ : D.Dom a) (z₀ z₁ : D.Dom c)
    (o : ObsAssign D) : ℝ :=
  let p := fun (x : D.Dom a) (z : D.Dom c) => Function.update (Function.update o₀ a x) c z
  ind (p x₀ z₀) o - ind (p x₀ z₁) o - ind (p x₁ z₀) o + ind (p x₁ z₁) o

lemma margin_interDir (X : Finset V) (o₀ : ObsAssign D) (x₀ x₁ : D.Dom a) (z₀ z₁ : D.Dom c)
    (obs : ObsAssign D) :
    margin X (interDir a c o₀ x₀ x₁ z₀ z₁) obs =
      (if AgreeOn (X ∪ ∅) (Function.update (Function.update o₀ a x₀) c z₀) obs then 1 else 0) -
      (if AgreeOn (X ∪ ∅) (Function.update (Function.update o₀ a x₀) c z₁) obs then 1 else 0) -
      (if AgreeOn (X ∪ ∅) (Function.update (Function.update o₀ a x₁) c z₀) obs then 1 else 0) +
      (if AgreeOn (X ∪ ∅) (Function.update (Function.update o₀ a x₁) c z₁) obs then 1 else 0) := by
  unfold margin interDir
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_ind_filter]

omit [Fintype V] in
lemma agree_a (hac : a ≠ c) (o₀ obs : ObsAssign D) (x : D.Dom a) (z : D.Dom c) :
    AgreeOn ({a} ∪ ∅) (Function.update (Function.update o₀ a x) c z) obs ↔ x = obs a := by
  simp only [AgreeOn, Finset.union_empty, Finset.mem_singleton, forall_eq,
    Function.update_of_ne hac, Function.update_self]

omit [Fintype V] in
lemma agree_c (o₀ obs : ObsAssign D) (x : D.Dom a) (z : D.Dom c) :
    AgreeOn ({c} ∪ ∅) (Function.update (Function.update o₀ a x) c z) obs ↔ z = obs c := by
  simp only [AgreeOn, Finset.union_empty, Finset.mem_singleton, forall_eq, Function.update_self]

omit [Fintype V] in
lemma agree_ac (hac : a ≠ c) (o₀ obs : ObsAssign D) (x : D.Dom a) (z : D.Dom c) :
    AgreeOn ({a, c} ∪ ∅) (Function.update (Function.update o₀ a x) c z) obs ↔
      x = obs a ∧ z = obs c := by
  simp only [AgreeOn, Finset.union_empty, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq, Function.update_of_ne hac, Function.update_self]

/-- **The interaction direction lies in the linear fibre and moves the target.** -/
theorem interDir_mem (hac : a ≠ c) (o₀ : ObsAssign D) {x₀ x₁ : D.Dom a} {z₀ z₁ : D.Dom c}
    (hx : x₀ ≠ x₁) (hz : z₀ ≠ z₁) :
    rootN a c (interDir a c o₀ x₀ x₁ z₀ z₁) ∧
      margin {a, c} (interDir a c o₀ x₀ x₁ z₀ z₁)
        (Function.update (Function.update o₀ a x₀) c z₀) = 1 := by
  refine ⟨⟨fun obs => ?_, fun obs => ?_⟩, ?_⟩
  · rw [margin_interDir]; simp only [agree_a hac]; ring
  · rw [margin_interDir]; simp only [agree_c]; ring
  · rw [margin_interDir]
    simp only [agree_ac hac, Function.update_self, Function.update_of_ne hac]
    simp [Ne.symm hx, Ne.symm hz]

variable {𝒟 : Finset (Finset V × Finset V)}

/-- **Two roots, no common latent: the linear-fibre iff fails.**
* (soundness) every pair of positive models agreeing on `{P(a), P(c)}` differs by a block vector in
  `rootN`, and the target moves by its `{a,c}`-marginal;
* (pinned) the target `P(a, c)` is pinned at every positive model;
* (fibre not killed) if `|a|, |c| ≥ 2`, some `δ ∈ rootN` moves the target;
* (realisability fails) hence, at every `M₁` (positive or not), some `δ ∈ rootN` is realised by no
  positive agreeing model, with any factor `ε ≠ 0`. -/
theorem roots_fibre_iff_fails (hac : a ≠ c) (ha : ∀ w, ¬ G.dir w a) (hc : ∀ w, ¬ G.dir w c)
    (hnc : ∀ u, ¬ (G.uHasChild u a ∧ G.uHasChild u c))
    (hda : 2 ≤ Fintype.card (D.Dom a)) (hdc : 2 ≤ Fintype.card (D.Dom c))
    (M₁ : CausalModel G D) :
    (∀ M₂ : CausalModel G D, M₂.IsPositive → AgreeInputs (rootInputs a c) M₁ M₂ →
      rootN a c (M₂.Q (Finset.univ \ ∅) - M₁.Q (Finset.univ \ ∅)) ∧
      ∀ obs, M₂.QXY {a, c} ∅ obs - M₁.QXY {a, c} ∅ obs =
        margin {a, c} (M₂.Q (Finset.univ \ ∅) - M₁.Q (Finset.univ \ ∅)) obs) ∧
    PinnedAt G D (rootInputs a c) {a, c} ∅ M₁ ∧
    (∃ δ : ObsAssign D → ℝ, rootN a c δ ∧ ∃ obs, margin {a, c} δ obs ≠ 0) ∧
    ¬ (∀ δ : ObsAssign D → ℝ, rootN a c δ → ∃ M₂ : CausalModel G D, M₂.IsPositive ∧
        AgreeInputs (rootInputs a c) M₁ M₂ ∧
        ∃ ε : ℝ, ε ≠ 0 ∧ ∀ obs, M₂.QXY {a, c} ∅ obs - M₁.QXY {a, c} ∅ obs =
          ε * margin {a, c} δ obs) := by
  have hmarg_sub : ∀ (M₂ : CausalModel G D) X obs,
      margin X (M₂.Q (Finset.univ \ ∅) - M₁.Q (Finset.univ \ ∅)) obs =
        M₂.QXY X ∅ obs - M₁.QXY X ∅ obs := by
    intro M₂ X obs
    rw [QXY_empty_eq_margin, QXY_empty_eq_margin]
    unfold margin
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]
  have ha_mem : (({a} : Finset V), (∅ : Finset V)) ∈ rootInputs a c := by simp [rootInputs]
  have hc_mem : (({c} : Finset V), (∅ : Finset V)) ∈ rootInputs a c := by simp [rootInputs]
  have hsound : ∀ M₂ : CausalModel G D, M₂.IsPositive → AgreeInputs (rootInputs a c) M₁ M₂ →
      rootN a c (M₂.Q (Finset.univ \ ∅) - M₁.Q (Finset.univ \ ∅)) ∧
      ∀ obs, M₂.QXY {a, c} ∅ obs - M₁.QXY {a, c} ∅ obs =
        margin {a, c} (M₂.Q (Finset.univ \ ∅) - M₁.Q (Finset.univ \ ∅)) obs := by
    intro M₂ _ hag
    refine ⟨⟨fun obs => ?_, fun obs => ?_⟩, fun obs => (hmarg_sub M₂ _ obs).symm⟩
    · rw [hmarg_sub, hag _ ha_mem obs, sub_self]
    · rw [hmarg_sub, hag _ hc_mem obs, sub_self]
  have hpin : PinnedAt G D (rootInputs a c) {a, c} ∅ M₁ := by
    intro M₂ _ hag obs
    rw [QXY_roots_factor M₁ hac ha hc hnc, QXY_roots_factor M₂ hac ha hc hnc,
      hag _ ha_mem obs, hag _ hc_mem obs]
  have hdir : ∃ δ : ObsAssign D → ℝ, rootN a c δ ∧ ∃ obs, margin {a, c} δ obs ≠ 0 := by
    obtain ⟨x₀, x₁, hx⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card (D.Dom a))
    obtain ⟨z₀, z₁, hz⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card (D.Dom c))
    let o₀ : ObsAssign D := fun v => Classical.choice (D.nonempty v)
    obtain ⟨hN, h1⟩ := interDir_mem hac o₀ hx hz
    exact ⟨_, hN, _, by rw [h1]; exact one_ne_zero⟩
  refine ⟨hsound, hpin, hdir, fun hreal => ?_⟩
  have key := pinned_iff_of_fibre (𝒟 := rootInputs a c) (X := {a, c}) (Y := ∅) (M₁ := M₁)
    (fun M => M.Q (Finset.univ \ ∅)) (rootN a c) (fun δ obs => margin {a, c} δ obs)
    hsound hreal
  obtain ⟨δ, hN, obs, hne⟩ := hdir
  exact hne ((key.mp hpin) δ hN obs)

end Factor

/-! ### Instance: the bidirected path `0 ↔ 1 ↔ 2` (a single district) -/

section BiPath

/-- The bidirected path `0 ↔ 1 ↔ 2` with no directed edges: latent `0` on `{0,1}`, latent `1` on
`{1,2}`.  Its only district is `V`. -/
def biPath : SemiMarkovianGraph (Fin 3) (Fin 2) where
  dir _ _ := False
  decDir _ _ := inferInstanceAs (Decidable False)
  uChild₁ u := if u = 0 then 0 else 1
  uChild₂ u := if u = 0 then 1 else 2
  uChild_ne u := by fin_cases u <;> decide
  acyclic v h := by
    cases h with
    | single h => exact h
    | tail _ h => exact h

/-- **Bidirected-path counterexample.**  On `0 ↔ 1 ↔ 2`, take inputs `{P(0), P(2)}` and target
`P(0, 2)`, with `|0|, |2| ≥ 2` and `|1|` arbitrary.  At every model: the linear fibre is sound,
the target is pinned, a fibre direction moves the target, and realisability fails. -/
theorem biPath_fibre_iff_fails {D : ObsDomain (Fin 3)}
    (hd0 : 2 ≤ Fintype.card (D.Dom 0)) (hd2 : 2 ≤ Fintype.card (D.Dom 2))
    (M₁ : CausalModel biPath D) :
    PinnedAt biPath D (rootInputs 0 2) {0, 2} ∅ M₁ ∧
    (∃ δ : ObsAssign D → ℝ, rootN 0 2 δ ∧ ∃ obs, margin {0, 2} δ obs ≠ 0) ∧
    ¬ (∀ δ : ObsAssign D → ℝ, rootN 0 2 δ → ∃ M₂ : CausalModel biPath D, M₂.IsPositive ∧
        AgreeInputs (rootInputs 0 2) M₁ M₂ ∧
        ∃ ε : ℝ, ε ≠ 0 ∧ ∀ obs, M₂.QXY {0, 2} ∅ obs - M₁.QXY {0, 2} ∅ obs =
          ε * margin {0, 2} δ obs) := by
  obtain ⟨-, h2, h3, h4⟩ := roots_fibre_iff_fails (G := biPath) (a := 0) (c := 2) (by decide)
    (fun w h => h) (fun w h => h)
    (fun u => by fin_cases u <;> simp [biPath, SemiMarkovianGraph.uHasChild]) hd0 hd2 M₁
  exact ⟨h2, h3, h4⟩

end BiPath

end Realisability
end GenericID
end Causality
