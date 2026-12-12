import Causality.GenericIdentifiabilityCounterexamples
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Track 3: general criteria for identifiability on fixed finite domains

This file lifts the `phaseGraph`-specific results of `GenericIdentifiability` and
`GenericIdentifiabilityCounterexamples` to statements about **arbitrary** semi-Markovian graphs,
partial-scope input families and targets, and adds a first nonlinear (bilinear) criterion.
Conjecture log and support scripts: `research/track3/criterion_lean/`.

## Part A — perturbation engine (any graph `G`)
* `perturbV`: multiplicative perturbation `p(v | pa, u) ↦ p(v | pa, u) (1 + ε g)` of the mechanism of
  one observed vertex `v`, for a local direction `g` that is centered (`∑_v p(v | pa, u) g = 0`).
  - It is a valid model whenever `|ε g| ≤ 1`.
  - It is positive whenever `M` is positive and `|ε g| < 1` (`perturbV_isPositive`), so positive
    models are open along every such direction.
  - Zero entries are preserved, so deterministic mechanisms (latent copies) are fine.
* `Q_perturbV`, `QXY_perturbV`: every c-factor and every partial-scope query is **exactly affine** in
  `ε`, with explicit linear coefficient `dQ` / `dQXY`.
* `perturbU`, `Q_perturbU`, `QXY_perturbU`, `perturbU_isPositive`: the same for the prior of one
  latent.

## Part B — general kernel-direction non-identifiability (any `G`, `𝒟`, target)
* `not_pinned_of_mechDir` / `not_pinned_of_latentDir` / `not_PGIdOn_of_mechDir`: if a centered local
  direction leaves every input's change zero but not the target's, the target is not pinned.
  This generalises `phase_plusWS_not_pinned_of_dir`.
* `pinnedAt_congr`: `PinnedAt` depends on `M₁` only through its input and target values.

## Part C — general linear-fibre iff
* `pinned_iff_of_fibre`, the abstract iff:
  - hypotheses: soundness (`h₂ - h₁ ∈ N`, target moves by `τ (h₂ - h₁)`) and realisability (every
    `δ ∈ N` is realised up to `ε ≠ 0`);
  - conclusion: `PinnedAt ↔ τ|_N = 0`.
* `pinned_iff_of_fibre_mech`: realisability supplied by the Part A engine.
* `linear_fibre_sound`: soundness from `linear_section_transfer`-type data.
* `kernel_le_iff_rowspace`, `pinned_iff_ker_le`, `pinned_iff_rowspace`: matrix forms,
  `PinnedAt ↔ ker C(κ₁) ⊆ ker c_o(κ₁) ↔ c_o ∈ rowspace C(κ₁)`, i.e. the rank criterion.

## Part D/E — sanity check on `phaseGraph`
* `phase_pinned_iff_fibre`, `phase_plusWS_pinned_iff_fibre` (and the `_slice` forms): exact
  pointwise iff's, as instances of `pinned_iff_of_fibre`, at every positive model.
* Re-derived with only these iff's plus linear algebra:
  - `phase_pinned_iff_left_inv'` and `phase_generic_dichotomy'`;
  - `phase_plusWS_W2_boundary'` (the `|T| = 3` case via `joint23_core`).
* Engine test: `phase_plusWS_not_pinned_of_dir'` re-proves `phase_plusWS_not_pinned_of_dir` from
  the general `not_pinned_of_mechDir` + `pinnedAt_congr` (perturbing the mechanism of `S` at the
  latent-copy representative; `phase_dQ02_engine`).

## Part F — graphical block-linear form (any `G`)
* `BlockLinear G C₀ Y`: the condition that `C₀ \ Y` is ancestral in `G[C₀]` and confounder-free
  against the rest of `V \ Y`.
* `Q_eq_cofactor_mul`, `QXY_eq_cfCoef`: under this condition the query is linear in `Q[C₀]`, with
  coefficients from the cofactor `Q[cofSet C₀ Y]`.
* `pinned_of_cfactor`, `pinned_iff_cfactor`: the resulting criterion (sufficient; iff given a
  structural predicate `T` and realisability of `T ∩ ker`).  `phase_blockLinear`: the phase queries
  are instances.

## Part G — the collider `W → S ← T`, inputs `{P(S), P_{W,T}(S)}`
* `collider_unique_of_pencil`, `collider_pinned_PW_of_pencil`, `collider_pinned_PWT_of_pencil`: the
  **bilinear (pencil) criterion**.
  - Hypothesis: for every positive normalised `p'`, the map `(a, y) ↦ C(a qᵀ + p' yᵀ)` on `∑ a = 0`
    is injective.
  - Conclusion: the fibre is a single point.
* `collider_pencil_of_lift`, `collider_pinned_of_lift`, `collider_lift_card`: lifting (`C` injective,
  needs `|S| ≥ |W||T|`) is a special case.
* `collider_224_lift_witness`: at `(2,2,4)` the lifting hypothesis is attained on every domain.
* `collider_235_pencil_witness`: at `(2,3,5)` the pencil certifies pinning where lifting is impossible.
* `collider_223_not_PGIdOn`: at `(2,2,3)` the target is not identifiable (exact two-root witness).
-/

open scoped BigOperators

set_option linter.unusedSimpArgs false

namespace Causality
namespace GenericID
namespace Criterion

open PartialScope GeneralizedQ

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable {G : SemiMarkovianGraph V U} {D : ObsDomain V}

/-! ## Part A: the perturbation engine (arbitrary semi-Markovian graph) -/

section Engine

/-- Locality of a direction `g` for the mechanism of `v` (same dependence as `pV v`). -/
def MechLocal (M : CausalModel G D) (v : V) (g : ObsAssign D → (∀ u : U, M.DomU u) → ℝ) : Prop :=
  ∀ obs₁ obs₂ lat₁ lat₂, obs₁ v = obs₂ v → (∀ w, G.dir w v → obs₁ w = obs₂ w) →
    (∀ u, G.uHasChild u v → lat₁ u = lat₂ u) → g obs₁ lat₁ = g obs₂ lat₂

/-- `g` is centered for the mechanism of `v`: `∑_{val} p(val | pa, u) g(val, pa, u) = 0`. -/
def MechCentered (M : CausalModel G D) (v : V) (g : ObsAssign D → (∀ u : U, M.DomU u) → ℝ) : Prop :=
  ∀ obs lat, ∑ val : D.Dom v,
    M.pV v (Function.update obs v val) lat * g (Function.update obs v val) lat = 0

/-- The multiplicative factor of the perturbation (only at vertex `v`). -/
noncomputable def mfac (v : V) {L : Type} (g : ObsAssign D → L → ℝ) (ε : ℝ) (w : V)
    (obs : ObsAssign D) (lat : L) : ℝ :=
  if w = v then 1 + ε * g obs lat else 1

omit [Fintype V] in
lemma mfac_nonneg {v : V} {L : Type} {g : ObsAssign D → L → ℝ} {ε : ℝ}
    (hε : ∀ obs lat, |ε * g obs lat| ≤ 1) (w : V) (obs : ObsAssign D) (lat : L) :
    0 ≤ mfac v g ε w obs lat := by
  unfold mfac
  split_ifs
  · have h1 := hε obs lat
    have h2 := neg_abs_le (ε * g obs lat)
    linarith
  · norm_num

omit [Fintype V] in
lemma prod_mfac (v : V) {L : Type} (g : ObsAssign D → L → ℝ) (ε : ℝ) (S : Finset V)
    (obs : ObsAssign D) (lat : L) :
    ∏ w ∈ S, mfac v g ε w obs lat = if v ∈ S then 1 + ε * g obs lat else 1 := by
  unfold mfac
  exact Finset.prod_ite_eq' S v (fun _ => 1 + ε * g obs lat)

/-- **The perturbed model.**  Mechanism of `v` multiplied by `1 + ε g`; everything else unchanged. -/
noncomputable def perturbV (M : CausalModel G D) (v : V) (g : ObsAssign D → (∀ u : U, M.DomU u) → ℝ)
    (hloc : MechLocal M v g) (hcen : MechCentered M v g) (ε : ℝ)
    (hε : ∀ obs lat, |ε * g obs lat| ≤ 1) : CausalModel G D where
  DomU := M.DomU
  finU := M.finU
  decU := M.decU
  nonemptyU := M.nonemptyU
  pU := M.pU
  pU_nonneg := M.pU_nonneg
  pU_sum_one := M.pU_sum_one
  pV := fun w obs lat => M.pV w obs lat * mfac v g ε w obs lat
  pV_nonneg := fun w obs lat => mul_nonneg (M.pV_nonneg w obs lat) (mfac_nonneg hε w obs lat)
  pV_local := fun w o₁ o₂ l₁ l₂ hv hdir hlat => by
    unfold mfac
    rw [M.pV_local w o₁ o₂ l₁ l₂ hv hdir hlat]
    split_ifs with hw
    · subst hw; rw [hloc o₁ o₂ l₁ l₂ hv hdir hlat]
    · rfl
  pV_sum_one := fun w obs lat => by
    unfold mfac
    by_cases hw : w = v
    · subst hw
      simp only [ite_true, mul_add, mul_one, Finset.sum_add_distrib, M.pV_sum_one]
      have h := hcen obs lat
      have : ∑ x : D.Dom w, M.pV w (Function.update obs w x) lat *
          (ε * g (Function.update obs w x) lat) =
          ε * ∑ x : D.Dom w, M.pV w (Function.update obs w x) lat * g (Function.update obs w x) lat := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
      rw [this, h, mul_zero, add_zero]
    · simp only [hw, ite_false, mul_one]
      exact M.pV_sum_one w obs lat

/-- Change of the c-factor `Q[S]` under the perturbation of `v` (coefficient of `ε`). -/
noncomputable def dQ (M : CausalModel G D) (v : V) (g : ObsAssign D → (∀ u : U, M.DomU u) → ℝ)
    (S : Finset V) (obs : ObsAssign D) : ℝ :=
  if v ∈ S then
    ∑ lat : (∀ u : U, M.DomU u),
      g obs lat * ((∏ w ∈ S, M.pV w obs lat) * ∏ u : U, M.pU u (lat u))
  else 0

/-- Change of the partial-scope query `Q(X, Y)` under the perturbation of `v`. -/
noncomputable def dQXY (M : CausalModel G D) (v : V) (g : ObsAssign D → (∀ u : U, M.DomU u) → ℝ)
    (X Y : Finset V) (obs : ObsAssign D) : ℝ :=
  ∑ obs' ∈ Finset.univ.filter (fun obs' : ObsAssign D => AgreeOn (X ∪ Y) obs' obs),
    dQ M v g (Finset.univ \ Y) obs'

variable {M : CausalModel G D} {v : V} {g : ObsAssign D → (∀ u : U, M.DomU u) → ℝ}
  {hloc : MechLocal M v g} {hcen : MechCentered M v g} {ε : ℝ}
  {hε : ∀ obs lat, |ε * g obs lat| ≤ 1}

/-- **Exact affine dependence of c-factors.** `Q'[S] = Q[S] + ε dQ[S]`. -/
theorem Q_perturbV (S : Finset V) (obs : ObsAssign D) :
    (perturbV M v g hloc hcen ε hε).Q S obs = M.Q S obs + ε * dQ M v g S obs := by
  unfold CausalModel.Q dQ
  show ∑ lat : (∀ u : U, M.DomU u),
      (∏ w ∈ S, M.pV w obs lat * mfac v g ε w obs lat) * ∏ u : U, M.pU u (lat u) = _
  simp_rw [Finset.prod_mul_distrib, prod_mfac]
  split_ifs with hv
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro lat _; ring
  · simp

/-- **Exact affine dependence of partial-scope queries.** `Q'(X,Y) = Q(X,Y) + ε dQXY(X,Y)`. -/
theorem QXY_perturbV (X Y : Finset V) (obs : ObsAssign D) :
    (perturbV M v g hloc hcen ε hε).QXY X Y obs = M.QXY X Y obs + ε * dQXY M v g X Y obs := by
  unfold CausalModel.QXY dQXY
  simp_rw [Q_perturbV, Finset.sum_add_distrib, Finset.mul_sum]

/-- **Openness of positivity along every direction.** If `M` is positive and `|ε g| < 1`, the
perturbed model is positive. -/
theorem perturbV_isPositive (hM : M.IsPositive) (hε' : ∀ obs lat, |ε * g obs lat| < 1) :
    (perturbV M v g hloc hcen ε hε).IsPositive := by
  intro obs
  have hP := hM obs
  unfold CausalModel.Pobs CausalModel.Q at hP ⊢
  show 0 < ∑ lat : (∀ u : U, M.DomU u),
      (∏ w ∈ Finset.univ, M.pV w obs lat * mfac v g ε w obs lat) * ∏ u : U, M.pU u (lat u)
  simp_rw [Finset.prod_mul_distrib, prod_mfac, Finset.mem_univ, ite_true]
  have hterm : ∀ lat : (∀ u : U, M.DomU u),
      0 ≤ (∏ w ∈ Finset.univ, M.pV w obs lat) * ∏ u : U, M.pU u (lat u) := fun lat =>
    mul_nonneg (Finset.prod_nonneg (fun w _ => M.pV_nonneg w obs lat))
      (Finset.prod_nonneg (fun u _ => M.pU_nonneg u (lat u)))
  have hfac : ∀ lat : (∀ u : U, M.DomU u), 0 < 1 + ε * g obs lat := fun lat => by
    have h1 := hε' obs lat
    have h2 := neg_abs_le (ε * g obs lat)
    linarith
  obtain ⟨lat₀, hlat₀⟩ : ∃ lat : (∀ u : U, M.DomU u),
      0 < (∏ w ∈ Finset.univ, M.pV w obs lat) * ∏ u : U, M.pU u (lat u) := by
    by_contra hall
    simp only [not_exists, not_lt] at hall
    have := Finset.sum_nonpos (s := Finset.univ) (fun lat _ => hall lat)
    linarith
  have hre : ∀ lat : (∀ u : U, M.DomU u),
      (∏ w ∈ Finset.univ, M.pV w obs lat) * (1 + ε * g obs lat) * ∏ u : U, M.pU u (lat u) =
      ((∏ w ∈ Finset.univ, M.pV w obs lat) * ∏ u : U, M.pU u (lat u)) * (1 + ε * g obs lat) :=
    fun lat => by ring
  simp_rw [hre]
  apply Finset.sum_pos'
  · intro lat _; exact mul_nonneg (hterm lat) (hfac lat).le
  · exact ⟨lat₀, Finset.mem_univ _, mul_pos hlat₀ (hfac lat₀)⟩

/-- Small step sizes: for any direction there is `ε > 0` with `|ε g| < 1` everywhere. -/
lemma exists_eps_dir {L : Type} [Fintype L] (g : ObsAssign D → L → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ obs lat, |ε * g obs lat| < 1 := by
  obtain ⟨ε, hε, h⟩ := exists_pos_mul_abs_lt (fun _ : ObsAssign D × L => (1 : ℝ))
    (fun x => g x.1 x.2) (fun _ => one_pos)
  refine ⟨ε, hε, fun o l => ?_⟩
  rw [abs_mul, abs_of_pos hε]; exact h (o, l)

/-! ### Latent-prior perturbation -/

/-- Multiplicative perturbation of the prior of the single latent `u₀`:
`p(u₀ = x) ↦ p(u₀ = x) (1 + ε g x)` with `∑_x p(u₀ = x) g x = 0`. -/
noncomputable def perturbU (M : CausalModel G D) (u₀ : U) (g : ∀ u : U, M.DomU u → ℝ)
    (hcen : ∑ x, M.pU u₀ x * g u₀ x = 0) (ε : ℝ) (hε : ∀ x, |ε * g u₀ x| ≤ 1) :
    CausalModel G D where
  DomU := M.DomU
  finU := M.finU
  decU := M.decU
  nonemptyU := M.nonemptyU
  pU := fun u x => M.pU u x * (if u = u₀ then 1 + ε * g u x else 1)
  pU_nonneg := fun u x => by
    apply mul_nonneg (M.pU_nonneg u x)
    split_ifs with hu
    · subst hu
      have h1 := hε x
      have h2 := neg_abs_le (ε * g u x)
      linarith
    · norm_num
  pU_sum_one := fun u => by
    by_cases hu : u = u₀
    · subst hu
      simp only [ite_true, mul_add, mul_one, Finset.sum_add_distrib, M.pU_sum_one]
      have : ∑ x, M.pU u x * (ε * g u x) = ε * ∑ x, M.pU u x * g u x := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
      rw [this, hcen, mul_zero, add_zero]
    · simp only [hu, ite_false, mul_one]; exact M.pU_sum_one u
  pV := M.pV
  pV_nonneg := M.pV_nonneg
  pV_local := M.pV_local
  pV_sum_one := M.pV_sum_one

/-- Change of `Q[S]` under the latent-prior perturbation. -/
noncomputable def dQU (M : CausalModel G D) (u₀ : U) (g : ∀ u : U, M.DomU u → ℝ)
    (S : Finset V) (obs : ObsAssign D) : ℝ :=
  ∑ lat : (∀ u : U, M.DomU u),
    g u₀ (lat u₀) * ((∏ w ∈ S, M.pV w obs lat) * ∏ u : U, M.pU u (lat u))

/-- Change of `Q(X, Y)` under the latent-prior perturbation. -/
noncomputable def dQXYU (M : CausalModel G D) (u₀ : U) (g : ∀ u : U, M.DomU u → ℝ)
    (X Y : Finset V) (obs : ObsAssign D) : ℝ :=
  ∑ obs' ∈ Finset.univ.filter (fun obs' : ObsAssign D => AgreeOn (X ∪ Y) obs' obs),
    dQU M u₀ g (Finset.univ \ Y) obs'

section LatentLemmas

variable {M : CausalModel G D} {u₀ : U} {g : ∀ u : U, M.DomU u → ℝ}
  {hcen : ∑ x, M.pU u₀ x * g u₀ x = 0} {ε : ℝ} {hε : ∀ x, |ε * g u₀ x| ≤ 1}

lemma prod_pU_perturbU (lat : ∀ u : U, M.DomU u) :
    ∏ u : U, (M.pU u (lat u) * (if u = u₀ then 1 + ε * g u (lat u) else 1)) =
      (∏ u : U, M.pU u (lat u)) * (1 + ε * g u₀ (lat u₀)) := by
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ u₀ (fun u => 1 + ε * g u (lat u))]
  simp

theorem Q_perturbU (S : Finset V) (obs : ObsAssign D) :
    (perturbU M u₀ g hcen ε hε).Q S obs = M.Q S obs + ε * dQU M u₀ g S obs := by
  unfold CausalModel.Q dQU
  show ∑ lat : (∀ u : U, M.DomU u), (∏ w ∈ S, M.pV w obs lat) *
      ∏ u : U, (M.pU u (lat u) * (if u = u₀ then 1 + ε * g u (lat u) else 1)) = _
  simp_rw [prod_pU_perturbU]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro lat _; ring

theorem QXY_perturbU (X Y : Finset V) (obs : ObsAssign D) :
    (perturbU M u₀ g hcen ε hε).QXY X Y obs = M.QXY X Y obs + ε * dQXYU M u₀ g X Y obs := by
  unfold CausalModel.QXY dQXYU
  simp_rw [Q_perturbU, Finset.sum_add_distrib, Finset.mul_sum]

theorem perturbU_isPositive (hM : M.IsPositive) (hε' : ∀ x, |ε * g u₀ x| < 1) :
    (perturbU M u₀ g hcen ε hε).IsPositive := by
  intro obs
  have hP := hM obs
  unfold CausalModel.Pobs CausalModel.Q at hP ⊢
  show 0 < ∑ lat : (∀ u : U, M.DomU u), (∏ w ∈ Finset.univ, M.pV w obs lat) *
      ∏ u : U, (M.pU u (lat u) * (if u = u₀ then 1 + ε * g u (lat u) else 1))
  simp_rw [prod_pU_perturbU]
  have hterm : ∀ lat : (∀ u : U, M.DomU u),
      0 ≤ (∏ w ∈ Finset.univ, M.pV w obs lat) * ∏ u : U, M.pU u (lat u) := fun lat =>
    mul_nonneg (Finset.prod_nonneg (fun w _ => M.pV_nonneg w obs lat))
      (Finset.prod_nonneg (fun u _ => M.pU_nonneg u (lat u)))
  have hfac : ∀ lat : (∀ u : U, M.DomU u), 0 < 1 + ε * g u₀ (lat u₀) := fun lat => by
    have h1 := hε' (lat u₀)
    have h2 := neg_abs_le (ε * g u₀ (lat u₀))
    linarith
  obtain ⟨lat₀, hlat₀⟩ : ∃ lat : (∀ u : U, M.DomU u),
      0 < (∏ w ∈ Finset.univ, M.pV w obs lat) * ∏ u : U, M.pU u (lat u) := by
    by_contra hall
    simp only [not_exists, not_lt] at hall
    have := Finset.sum_nonpos (s := Finset.univ) (fun lat _ => hall lat)
    linarith
  have hre : ∀ lat : (∀ u : U, M.DomU u),
      (∏ w ∈ Finset.univ, M.pV w obs lat) * ((∏ u : U, M.pU u (lat u)) * (1 + ε * g u₀ (lat u₀))) =
      ((∏ w ∈ Finset.univ, M.pV w obs lat) * ∏ u : U, M.pU u (lat u)) * (1 + ε * g u₀ (lat u₀)) :=
    fun lat => by ring
  simp_rw [hre]
  apply Finset.sum_pos'
  · intro lat _; exact mul_nonneg (hterm lat) (hfac lat).le
  · exact ⟨lat₀, Finset.mem_univ _, mul_pos hlat₀ (hfac lat₀)⟩

end LatentLemmas

end Engine

/-! ## Part B: general kernel-direction non-identifiability -/

section NonID

variable {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}

/-- Non-pinning at a positive model refutes fixed-domain identifiability (any graph). -/
lemma not_PGIdOn_of_not_pinnedAt {M₁ : CausalModel G D} (hpos₁ : M₁.IsPositive)
    (h : ¬ PinnedAt G D 𝒟 X Y M₁) : ¬ PGIdentifiableOn G D 𝒟 X Y :=
  fun hid => h (fun M₂ hpos₂ heq => hid M₁ M₂ hpos₁ hpos₂ heq)

/-- Pinning is monotone in the input family (any graph). -/
lemma pinnedAt_mono {𝒟' : Finset (Finset V × Finset V)} (hsub : 𝒟 ⊆ 𝒟')
    {M₁ : CausalModel G D} (h : PinnedAt G D 𝒟 X Y M₁) : PinnedAt G D 𝒟' X Y M₁ :=
  fun M₂ hpos₂ heq => h M₂ hpos₂ (fun p hp => heq p (hsub hp))

/-- **Representative independence.** `PinnedAt` depends on the model only through its input and
target values; so `M₁` may be replaced by any (e.g. latent-saturated) model with the same values. -/
lemma pinnedAt_congr {M₁ M₁' : CausalModel G D}
    (hin : ∀ p ∈ 𝒟, ∀ obs, M₁.QXY p.1 p.2 obs = M₁'.QXY p.1 p.2 obs)
    (htgt : ∀ obs, M₁.QXY X Y obs = M₁'.QXY X Y obs) :
    PinnedAt G D 𝒟 X Y M₁ ↔ PinnedAt G D 𝒟 X Y M₁' := by
  constructor
  · intro h M₂ hpos₂ heq obs
    rw [← htgt obs]
    exact h M₂ hpos₂ (fun p hp o => (hin p hp o).trans (heq p hp o)) obs
  · intro h M₂ hpos₂ heq obs
    rw [htgt obs]
    exact h M₂ hpos₂ (fun p hp o => (hin p hp o).symm.trans (heq p hp o)) obs

/-- **General kernel-direction non-identifiability (vertex mechanisms; any graph, inputs, target).**
Let `M` be positive and `g` a centered local direction for the mechanism of `v`.  If every input's
change `dQXY` vanishes identically while the target's does not, the target is NOT pinned at `M`.
(The queries are exactly affine along the direction, so no higher-order terms appear.) -/
theorem not_pinned_of_mechDir {M : CausalModel G D} (hM : M.IsPositive) (v : V)
    (g : ObsAssign D → (∀ u : U, M.DomU u) → ℝ) (hloc : MechLocal M v g)
    (hcen : MechCentered M v g)
    (hin : ∀ p ∈ 𝒟, ∀ obs, dQXY M v g p.1 p.2 obs = 0)
    (htgt : ∃ obs, dQXY M v g X Y obs ≠ 0) :
    ¬ PinnedAt G D 𝒟 X Y M := by
  obtain ⟨ε, hεpos, hεlt⟩ := exists_eps_dir g
  have hε : ∀ obs lat, |ε * g obs lat| ≤ 1 := fun o l => (hεlt o l).le
  intro hpin
  have hpos₂ := perturbV_isPositive (hloc := hloc) (hcen := hcen) (hε := hε) hM hεlt
  obtain ⟨obs, hobs⟩ := htgt
  have h := hpin _ hpos₂ (fun p hp o => by rw [QXY_perturbV, hin p hp o, mul_zero, add_zero]) obs
  rw [QXY_perturbV] at h
  have h0 : ε * dQXY M v g X Y obs = 0 := by linarith
  rcases mul_eq_zero.mp h0 with h1 | h1
  · linarith
  · exact hobs h1

/-- **General kernel-direction non-identifiability (latent priors).** -/
theorem not_pinned_of_latentDir {M : CausalModel G D} (hM : M.IsPositive) (u₀ : U)
    (g : ∀ u : U, M.DomU u → ℝ) (hcen : ∑ x, M.pU u₀ x * g u₀ x = 0)
    (hin : ∀ p ∈ 𝒟, ∀ obs, dQXYU M u₀ g p.1 p.2 obs = 0)
    (htgt : ∃ obs, dQXYU M u₀ g X Y obs ≠ 0) :
    ¬ PinnedAt G D 𝒟 X Y M := by
  obtain ⟨ε, hεpos, hεlt⟩ := exists_eps_dir (D := D) (fun (_ : ObsAssign D) x => g u₀ x)
  obtain ⟨o₀⟩ : Nonempty (ObsAssign D) := inferInstance
  have hεlt' : ∀ x, |ε * g u₀ x| < 1 := fun x => hεlt o₀ x
  have hε : ∀ x, |ε * g u₀ x| ≤ 1 := fun x => (hεlt' x).le
  intro hpin
  have hpos₂ := perturbU_isPositive (hcen := hcen) (hε := hε) hM hεlt'
  obtain ⟨obs, hobs⟩ := htgt
  have h := hpin _ hpos₂ (fun p hp o => by rw [QXY_perturbU, hin p hp o, mul_zero, add_zero]) obs
  rw [QXY_perturbU] at h
  have h0 : ε * dQXYU M u₀ g X Y obs = 0 := by linarith
  rcases mul_eq_zero.mp h0 with h1 | h1
  · linarith
  · exact hobs h1

/-- Corollary: the same directions refute `PGIdentifiableOn`. -/
theorem not_PGIdOn_of_mechDir {M : CausalModel G D} (hM : M.IsPositive) (v : V)
    (g : ObsAssign D → (∀ u : U, M.DomU u) → ℝ) (hloc : MechLocal M v g)
    (hcen : MechCentered M v g)
    (hin : ∀ p ∈ 𝒟, ∀ obs, dQXY M v g p.1 p.2 obs = 0)
    (htgt : ∃ obs, dQXY M v g X Y obs ≠ 0) :
    ¬ PGIdentifiableOn G D 𝒟 X Y :=
  not_PGIdOn_of_not_pinnedAt hM (not_pinned_of_mechDir hM v g hloc hcen hin htgt)

end NonID

/-! ## Part C: the general linear-fibre iff -/

section Fibre

variable {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}

/-- Agreement of two models on all inputs. -/
def AgreeInputs (𝒟 : Finset (Finset V × Finset V)) (M₁ M₂ : CausalModel G D) : Prop :=
  ∀ p ∈ 𝒟, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs

/-- **Abstract fibre iff (any graph).**  Let `h` be a block of coordinates, `N` a set of admissible
block differences and `τ` the target difference map.
* (soundness) every positive model agreeing with `M₁` on the inputs has `N (h₂ - h₁)` and target
  difference `τ (h₂ - h₁)`;
* (realisability) every `δ ∈ N` is realised, up to a nonzero factor `ε`, by a positive agreeing model.
Then the target is pinned at `M₁` **iff** `τ` vanishes on `N`. -/
theorem pinned_iff_of_fibre {κ : Type*} {M₁ : CausalModel G D}
    (h : CausalModel G D → κ → ℝ) (N : (κ → ℝ) → Prop) (τ : (κ → ℝ) → ObsAssign D → ℝ)
    (hsound : ∀ M₂ : CausalModel G D, M₂.IsPositive → AgreeInputs 𝒟 M₁ M₂ →
      N (h M₂ - h M₁) ∧ ∀ obs, M₂.QXY X Y obs - M₁.QXY X Y obs = τ (h M₂ - h M₁) obs)
    (hreal : ∀ δ, N δ → ∃ M₂ : CausalModel G D, M₂.IsPositive ∧ AgreeInputs 𝒟 M₁ M₂ ∧
      ∃ ε : ℝ, ε ≠ 0 ∧ ∀ obs, M₂.QXY X Y obs - M₁.QXY X Y obs = ε * τ δ obs) :
    PinnedAt G D 𝒟 X Y M₁ ↔ ∀ δ, N δ → ∀ obs, τ δ obs = 0 := by
  constructor
  · intro hpin δ hδ obs
    obtain ⟨M₂, hpos₂, hag, ε, hε, hdiff⟩ := hreal δ hδ
    have := hdiff obs
    rw [← hpin M₂ hpos₂ hag obs, sub_self] at this
    rcases mul_eq_zero.mp this.symm with h1 | h1
    · exact absurd h1 hε
    · exact h1
  · intro hker M₂ hpos₂ hag obs
    obtain ⟨hN, hdiff⟩ := hsound M₂ hpos₂ hag
    have := hdiff obs
    rw [hker _ hN obs] at this
    linarith

/-- **Fibre iff with realisability by the perturbation engine.**  Realisability is supplied by
centered local vertex directions at the positive model `M₁` itself. -/
theorem pinned_iff_of_fibre_mech {κ : Type*} {M₁ : CausalModel G D} (hpos₁ : M₁.IsPositive)
    (h : CausalModel G D → κ → ℝ) (N : (κ → ℝ) → Prop) (τ : (κ → ℝ) → ObsAssign D → ℝ)
    (hsound : ∀ M₂ : CausalModel G D, M₂.IsPositive → AgreeInputs 𝒟 M₁ M₂ →
      N (h M₂ - h M₁) ∧ ∀ obs, M₂.QXY X Y obs - M₁.QXY X Y obs = τ (h M₂ - h M₁) obs)
    (hreal : ∀ δ, N δ → ∃ (v : V) (g : ObsAssign D → (∀ u : U, M₁.DomU u) → ℝ),
      MechLocal M₁ v g ∧ MechCentered M₁ v g ∧
      (∀ p ∈ 𝒟, ∀ obs, dQXY M₁ v g p.1 p.2 obs = 0) ∧
      ∀ obs, dQXY M₁ v g X Y obs = τ δ obs) :
    PinnedAt G D 𝒟 X Y M₁ ↔ ∀ δ, N δ → ∀ obs, τ δ obs = 0 := by
  refine pinned_iff_of_fibre h N τ hsound (fun δ hδ => ?_)
  obtain ⟨v, g, hloc, hcen, hin, htgt⟩ := hreal δ hδ
  obtain ⟨ε, hεpos, hεlt⟩ := exists_eps_dir g
  have hε : ∀ obs lat, |ε * g obs lat| ≤ 1 := fun o l => (hεlt o l).le
  refine ⟨perturbV M₁ v g hloc hcen ε hε,
    perturbV_isPositive (hloc := hloc) (hcen := hcen) (hε := hε) hpos₁ hεlt,
    fun p hp o => by rw [QXY_perturbV, hin p hp o, mul_zero, add_zero],
    ε, hεpos.ne', fun obs => ?_⟩
  rw [QXY_perturbV, htgt obs]; ring

/-- **Soundness from linear-section data.**  If for every positive model the inputs determine a
linear system `b = C h` and the target is `τ₀ + c · h` (with `C, b, c, τ₀` input-determined), then
every positive model agreeing with `M₁` has `C(M₁) (h₂ - h₁) = 0` and target difference
`c(M₁) · (h₂ - h₁)`. -/
theorem linear_fibre_sound {ι κ : Type*} [Fintype ι] [Fintype κ] {M₁ : CausalModel G D}
    (C : CausalModel G D → ι → κ → ℝ) (b : CausalModel G D → ι → ℝ)
    (h : CausalModel G D → κ → ℝ) (c : CausalModel G D → ObsAssign D → κ → ℝ)
    (τ₀ : CausalModel G D → ObsAssign D → ℝ)
    (hC : InputDetermined G D 𝒟 C) (hb : InputDetermined G D 𝒟 b) (hc : InputDetermined G D 𝒟 c)
    (hτ₀ : InputDetermined G D 𝒟 τ₀)
    (hsys : ∀ M : CausalModel G D, M.IsPositive → ∀ i, b M i = ∑ k, C M i k * h M k)
    (htgt : ∀ M : CausalModel G D, M.IsPositive → ∀ obs,
      M.QXY X Y obs = τ₀ M obs + ∑ k, c M obs k * h M k)
    (hpos₁ : M₁.IsPositive) :
    ∀ M₂ : CausalModel G D, M₂.IsPositive → AgreeInputs 𝒟 M₁ M₂ →
      (∀ i, ∑ k, C M₁ i k * (h M₂ - h M₁) k = 0) ∧
      ∀ obs, M₂.QXY X Y obs - M₁.QXY X Y obs = ∑ k, c M₁ obs k * (h M₂ - h M₁) k := by
  intro M₂ hpos₂ hag
  have hC' := hC M₁ M₂ hpos₁ hpos₂ hag
  have hb' := hb M₁ M₂ hpos₁ hpos₂ hag
  have hc' := hc M₁ M₂ hpos₁ hpos₂ hag
  have hτ' := hτ₀ M₁ M₂ hpos₁ hpos₂ hag
  constructor
  · intro i
    have e1 := hsys M₁ hpos₁ i
    have e2 := hsys M₂ hpos₂ i
    rw [hb', hC'] at e1
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [hC', ← e2, ← e1, sub_self]
  · intro obs
    rw [htgt M₁ hpos₁, htgt M₂ hpos₂, hτ', hc']
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring

/-- **Kernel inclusion ⟺ row space (finite-dimensional duality).**  For a real matrix `C` and a
functional `c`: `ker C ⊆ ker c` iff `c` is a linear combination of the rows of `C`. -/
theorem kernel_le_iff_rowspace {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (C : ι → κ → ℝ) (c : κ → ℝ) :
    (∀ δ : κ → ℝ, (∀ i, ∑ k, C i k * δ k = 0) → ∑ k, c k * δ k = 0) ↔
      ∃ lam : ι → ℝ, ∀ k, c k = ∑ i, lam i * C i k := by
  constructor
  · intro hker
    let f : (κ → ℝ) →ₗ[ℝ] (ι → ℝ) := Matrix.mulVecLin (Matrix.of C)
    let φ : Module.Dual ℝ (κ → ℝ) :=
      { toFun := fun δ => ∑ k, c k * δ k
        map_add' := fun x y => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r x => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k _; ring }
    have hφ : φ ∈ (LinearMap.ker f).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro δ hδ
      apply hker δ
      intro i
      have := congrFun (LinearMap.mem_ker.mp hδ) i
      simpa [f, Matrix.mulVec, dotProduct] using this
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hφ
    obtain ⟨ψ, hψ⟩ := hφ
    refine ⟨fun i => ψ (Pi.single i 1), fun k => ?_⟩
    have h1 : φ (Pi.single k 1) = c k := by
      show ∑ k', c k' * (Pi.single k (1 : ℝ) : κ → ℝ) k' = c k
      simp [Pi.single_apply]
    rw [← h1, ← hψ, LinearMap.dualMap_apply]
    have h2 : f (Pi.single k 1) = fun i => C i k := by
      funext i
      simp [f, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [h2, LinearMap.pi_apply_eq_sum_univ ψ]
    apply Finset.sum_congr rfl; intro i _
    simp only [smul_eq_mul]
    have : (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
      funext j; simp [Pi.single_apply, eq_comm]
    rw [this]; ring
  · rintro ⟨lam, hlam⟩ δ hδ
    simp_rw [hlam, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro i _
    rw [show (∑ k, lam i * C i k * δ k) = lam i * ∑ k, C i k * δ k by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring, hδ i, mul_zero]

/-- **General linear-fibre iff, kernel form.**  Linear-section data (input-determined `C, b, c, τ₀`
with `b = C h` and target `τ₀ + c · h` for every positive model) plus realisability of every kernel
vector of `C(M₁)` give: pinned at `M₁` iff `ker C(M₁) ⊆ ker c(M₁)_o` for every target coordinate
`o`. -/
theorem pinned_iff_ker_le {ι κ : Type*} [Fintype ι] [Fintype κ] {M₁ : CausalModel G D}
    (hpos₁ : M₁.IsPositive)
    (C : CausalModel G D → ι → κ → ℝ) (b : CausalModel G D → ι → ℝ)
    (h : CausalModel G D → κ → ℝ) (c : CausalModel G D → ObsAssign D → κ → ℝ)
    (τ₀ : CausalModel G D → ObsAssign D → ℝ)
    (hC : InputDetermined G D 𝒟 C) (hb : InputDetermined G D 𝒟 b) (hc : InputDetermined G D 𝒟 c)
    (hτ₀ : InputDetermined G D 𝒟 τ₀)
    (hsys : ∀ M : CausalModel G D, M.IsPositive → ∀ i, b M i = ∑ k, C M i k * h M k)
    (htgt : ∀ M : CausalModel G D, M.IsPositive → ∀ obs,
      M.QXY X Y obs = τ₀ M obs + ∑ k, c M obs k * h M k)
    (hreal : ∀ δ : κ → ℝ, (∀ i, ∑ k, C M₁ i k * δ k = 0) →
      ∃ M₂ : CausalModel G D, M₂.IsPositive ∧ AgreeInputs 𝒟 M₁ M₂ ∧
      ∃ ε : ℝ, ε ≠ 0 ∧ ∀ obs, M₂.QXY X Y obs - M₁.QXY X Y obs = ε * ∑ k, c M₁ obs k * δ k) :
    PinnedAt G D 𝒟 X Y M₁ ↔
      ∀ obs, ∀ δ : κ → ℝ, (∀ i, ∑ k, C M₁ i k * δ k = 0) → ∑ k, c M₁ obs k * δ k = 0 := by
  have := pinned_iff_of_fibre (𝒟 := 𝒟) (X := X) (Y := Y) (M₁ := M₁) h
    (fun δ => ∀ i, ∑ k, C M₁ i k * δ k = 0) (fun δ obs => ∑ k, c M₁ obs k * δ k)
    (linear_fibre_sound C b h c τ₀ hC hb hc hτ₀ hsys htgt hpos₁) hreal
  rw [this]
  exact ⟨fun H obs δ hδ => H δ hδ obs, fun H δ hδ obs => H obs δ hδ⟩

/-- **General linear-fibre iff, row-space form**: pinned at `M₁` iff every target functional
`c(M₁)_o` lies in the row space of the input coefficient matrix `C(M₁)`; equivalently
`rank C = rank [C; c_o]` (the rank criterion, evaluated at the point `κ(M₁)`). -/
theorem pinned_iff_rowspace {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {M₁ : CausalModel G D} (hpos₁ : M₁.IsPositive)
    (C : CausalModel G D → ι → κ → ℝ) (b : CausalModel G D → ι → ℝ)
    (h : CausalModel G D → κ → ℝ) (c : CausalModel G D → ObsAssign D → κ → ℝ)
    (τ₀ : CausalModel G D → ObsAssign D → ℝ)
    (hC : InputDetermined G D 𝒟 C) (hb : InputDetermined G D 𝒟 b) (hc : InputDetermined G D 𝒟 c)
    (hτ₀ : InputDetermined G D 𝒟 τ₀)
    (hsys : ∀ M : CausalModel G D, M.IsPositive → ∀ i, b M i = ∑ k, C M i k * h M k)
    (htgt : ∀ M : CausalModel G D, M.IsPositive → ∀ obs,
      M.QXY X Y obs = τ₀ M obs + ∑ k, c M obs k * h M k)
    (hreal : ∀ δ : κ → ℝ, (∀ i, ∑ k, C M₁ i k * δ k = 0) →
      ∃ M₂ : CausalModel G D, M₂.IsPositive ∧ AgreeInputs 𝒟 M₁ M₂ ∧
      ∃ ε : ℝ, ε ≠ 0 ∧ ∀ obs, M₂.QXY X Y obs - M₁.QXY X Y obs = ε * ∑ k, c M₁ obs k * δ k) :
    PinnedAt G D 𝒟 X Y M₁ ↔
      ∀ obs, ∃ lam : ι → ℝ, ∀ k, c M₁ obs k = ∑ i, lam i * C M₁ i k := by
  rw [pinned_iff_ker_le hpos₁ C b h c τ₀ hC hb hc hτ₀ hsys htgt hreal]
  exact forall_congr' fun obs => kernel_le_iff_rowspace (C M₁) (c M₁ obs)

end Fibre

/-! ## Part D: the phase classes as instances of the general fibre iff -/

section Phase

variable {D : ObsDomain (Fin 3)}

/-- A point with prescribed `W`, `T`, `S` coordinates. -/
noncomputable def phasePt (w : D.Dom 0) (t : D.Dom 1) (s : D.Dom 2) : ObsAssign D :=
  Function.update (Function.update (Function.update (phaseBase D) 0 w) 1 t) 2 s

@[simp] lemma phasePt_zero (w : D.Dom 0) (t : D.Dom 1) (s : D.Dom 2) : phasePt w t s 0 = w := by
  simp only [phasePt, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1), Function.update_self]

@[simp] lemma phasePt_one (w : D.Dom 0) (t : D.Dom 1) (s : D.Dom 2) : phasePt w t s 1 = t := by
  simp only [phasePt, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), Function.update_self]

@[simp] lemma phasePt_two (w : D.Dom 0) (t : D.Dom 1) (s : D.Dom 2) : phasePt w t s 2 = s := by
  simp only [phasePt, Function.update_self]

/-- The free block on `phaseGraph`: the cross-world c-factor `A = Q[{W,S}]`, as a vector. -/
noncomputable def phaseBlock (M : CausalModel phaseGraph D) : D.Dom 0 × D.Dom 1 × D.Dom 2 → ℝ :=
  fun x => phaseA M x.1 x.2.1 x.2.2

/-- The target difference map: `δ ↦ (∑_w δ(w, t, s))_{(t,s)}` (change of `Q[{S}]`). -/
noncomputable def phaseTau (δ : D.Dom 0 × D.Dom 1 × D.Dom 2 → ℝ) (obs : ObsAssign D) : ℝ :=
  ∑ w, δ (w, obs 1, obs 2)

/-- The fibre of `phaseInputs = {P(T,S), P(W,T), P_W(S)}` in block coordinates (for fixed
`K = P(T | W)`): zero `S`-sums (normalisation, from `P(W)`), zero `K`-weighted column sums
(`P(T,S)`), and column-sum vector in `ker K` (`P_W(S)`). -/
def phaseN (K : D.Dom 0 → D.Dom 1 → ℝ) (δ : D.Dom 0 × D.Dom 1 × D.Dom 2 → ℝ) : Prop :=
  (∀ w t, ∑ s, δ (w, t, s) = 0) ∧ (∀ t s, ∑ w, K w t * δ (w, t, s) = 0) ∧
    (∀ w s, ∑ t, K w t * ∑ w', δ (w', t, s) = 0)

/-- The fibre of `phasePlusWS = phaseInputs ∪ {P(W,S)}`: additionally zero `K`-weighted row sums. -/
def phaseNWS (K : D.Dom 0 → D.Dom 1 → ℝ) (δ : D.Dom 0 × D.Dom 1 × D.Dom 2 → ℝ) : Prop :=
  phaseN K δ ∧ ∀ w s, ∑ t, K w t * δ (w, t, s) = 0

/-- Agreement on `P(W,T)` forces equal `K = P(T | W)` and `P(W)`. -/
lemma phase_KP_of_agree {M₁ M₂ : CausalModel phaseGraph D} (hpos₁ : M₁.IsPositive)
    (hWT : ∀ o, M₁.QXY ({0, 1} : Finset (Fin 3)) ∅ o = M₂.QXY ({0, 1} : Finset (Fin 3)) ∅ o) :
    (∀ w t, phaseK M₂ w t = phaseK M₁ w t) ∧ ∀ w, phaseP M₂ w = phaseP M₁ w := by
  have hPK : ∀ w t, phaseP M₁ w * phaseK M₁ w t = phaseP M₂ w * phaseK M₂ w t := by
    intro w t
    have := hWT (phasePt w t (phaseBase D 2))
    rwa [(phase_reduced M₁ _).2.1, (phase_reduced M₂ _).2.1, phasePt_zero, phasePt_one] at this
  have hP : ∀ w, phaseP M₁ w = phaseP M₂ w := by
    intro w
    have h1 : ∑ t, phaseP M₁ w * phaseK M₁ w t = ∑ t, phaseP M₂ w * phaseK M₂ w t :=
      Finset.sum_congr rfl (fun t _ => hPK w t)
    rwa [← Finset.mul_sum, ← Finset.mul_sum, phase_sum_K, phase_sum_K, mul_one, mul_one] at h1
  refine ⟨fun w t => ?_, fun w => (hP w).symm⟩
  have hpw : phaseP M₁ w ≠ 0 := ne_of_gt (M₁.Q_pos_of_isPositive hpos₁ _ _)
  have := hPK w t
  rw [← hP w] at this
  exact (mul_left_cancel₀ hpw this).symm

/-- **Soundness on `phaseGraph`** (input by input).  For positive `M₁, M₂` agreeing on `P(W,T)`, the
block difference `δ = A₂ - A₁` has zero `S`-sums, satisfies the constraint of each further input on
which they agree, and moves the target by `phaseTau δ`. -/
lemma phase_sound {M₁ M₂ : CausalModel phaseGraph D} (hpos₁ : M₁.IsPositive)
    (hWT : ∀ o, M₁.QXY ({0, 1} : Finset (Fin 3)) ∅ o = M₂.QXY ({0, 1} : Finset (Fin 3)) ∅ o) :
    (∀ w t, ∑ s, (phaseBlock M₂ - phaseBlock M₁) (w, t, s) = 0) ∧
    ((∀ o, M₁.QXY ({1, 2} : Finset (Fin 3)) ∅ o = M₂.QXY ({1, 2} : Finset (Fin 3)) ∅ o) →
      ∀ t s, ∑ w, phaseK M₁ w t * (phaseBlock M₂ - phaseBlock M₁) (w, t, s) = 0) ∧
    ((∀ o, M₁.QXY ({2} : Finset (Fin 3)) ({0} : Finset (Fin 3)) o =
        M₂.QXY ({2} : Finset (Fin 3)) ({0} : Finset (Fin 3)) o) →
      ∀ w s, ∑ t, phaseK M₁ w t * ∑ w', (phaseBlock M₂ - phaseBlock M₁) (w', t, s) = 0) ∧
    ((∀ o, M₁.QXY ({0, 2} : Finset (Fin 3)) ∅ o = M₂.QXY ({0, 2} : Finset (Fin 3)) ∅ o) →
      ∀ w s, ∑ t, phaseK M₁ w t * (phaseBlock M₂ - phaseBlock M₁) (w, t, s) = 0) ∧
    (∀ obs, M₂.QXY ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) obs -
      M₁.QXY ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) obs =
        phaseTau (phaseBlock M₂ - phaseBlock M₁) obs) := by
  obtain ⟨hK, hP⟩ := phase_KP_of_agree hpos₁ hWT
  simp only [phaseBlock, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  refine ⟨fun w t => ?_, fun hTS t s => ?_, fun hdo w s => ?_, fun hWS w s => ?_, fun obs => ?_⟩
  · rw [phase_sum_A, phase_sum_A, hP, sub_self]
  · have := hTS (phasePt (phaseBase D 0) t s)
    rw [(phase_reduced M₁ _).2.2.1, (phase_reduced M₂ _).2.2.1, phasePt_one, phasePt_two] at this
    simp_rw [hK] at this
    rw [this, sub_self]
  · have := hdo (phasePt w (phaseBase D 1) s)
    rw [(phase_reduced M₁ _).1, (phase_reduced M₂ _).1, phasePt_zero, phasePt_two] at this
    simp_rw [hK] at this
    rw [this, sub_self]
  · have := hWS (phasePt w (phaseBase D 1) s)
    rw [phase_PWS_reduced, phase_PWS_reduced, phasePt_zero, phasePt_two] at this
    simp_rw [hK] at this
    rw [this, sub_self]
  · rw [phase_target_reduced, phase_target_reduced, phaseTau]
    simp only [phaseBlock, Pi.sub_apply, Finset.sum_sub_distrib]

/-- **Realisation on `phaseGraph`.**  Every block direction `δ` with zero `S`-sums is realised by a
latent-saturated model (`U := W`) with the same `P(W)` and `K` and block `A₁ + ε δ`, `ε > 0`. -/
lemma phase_realise {M₁ : CausalModel phaseGraph D} (hpos₁ : M₁.IsPositive)
    (δ : D.Dom 0 × D.Dom 1 × D.Dom 2 → ℝ) (hsum : ∀ w t, ∑ s, δ (w, t, s) = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ θ : PhaseParams D, (∀ w, θ.P w = phaseP M₁ w) ∧
      (∀ w t, θ.K w t = phaseK M₁ w t) ∧
      ∀ w t s, θ.P w * θ.pS s t w = phaseA M₁ w t s + ε * δ (w, t, s) := by
  have hPpos : ∀ w, 0 < phaseP M₁ w := fun w => M₁.Q_pos_of_isPositive hpos₁ _ _
  have hApos : ∀ w t s, 0 < phaseA M₁ w t s := fun w t s => M₁.Q_pos_of_isPositive hpos₁ _ _
  have hKpos : ∀ w t, 0 < phaseK M₁ w t := fun w t => M₁.Q_pos_of_isPositive hpos₁ _ _
  obtain ⟨ε, hε, hεlt⟩ := exists_pos_mul_abs_lt
    (fun x : D.Dom 0 × D.Dom 1 × D.Dom 2 => phaseA M₁ x.1 x.2.1 x.2.2) δ (fun x => hApos _ _ _)
  have hA₂ : ∀ w t s, 0 < phaseA M₁ w t s + ε * δ (w, t, s) := by
    intro w t s
    have h1 := hεlt (w, t, s)
    have h2 := neg_abs_le (ε * δ (w, t, s))
    rw [abs_mul, abs_of_pos hε] at h2
    simp only at h1
    linarith
  refine ⟨ε, hε,
    { P := phaseP M₁
      K := fun w t => phaseK M₁ w t
      pS := fun s t u => (phaseA M₁ u t s + ε * δ (u, t, s)) / phaseP M₁ u
      P_pos := hPpos
      P_sum := phase_sum_P M₁
      K_pos := hKpos
      K_sum := phase_sum_K M₁
      pS_pos := fun s t u => div_pos (hA₂ u t s) (hPpos u)
      pS_sum := fun t u => by
        rw [← Finset.sum_div, Finset.sum_add_distrib, phase_sum_A, ← Finset.mul_sum, hsum,
          mul_zero, add_zero, div_self (ne_of_gt (hPpos u))] },
    fun w => rfl, fun w t => rfl, fun w t s => ?_⟩
  show phaseP M₁ w * ((phaseA M₁ w t s + ε * δ (w, t, s)) / phaseP M₁ w) = _
  field_simp [ne_of_gt (hPpos w)]

/-- Input values of a realised model (`phase_realise`), input by input. -/
lemma phase_realise_eqs {M₁ : CausalModel phaseGraph D} (θ : PhaseParams D) (ε : ℝ)
    (δ : D.Dom 0 × D.Dom 1 × D.Dom 2 → ℝ)
    (hθP : ∀ w, θ.P w = phaseP M₁ w) (hθK : ∀ w t, θ.K w t = phaseK M₁ w t)
    (hθA : ∀ w t s, θ.P w * θ.pS s t w = phaseA M₁ w t s + ε * δ (w, t, s)) :
    (∀ o, M₁.QXY ({0, 1} : Finset (Fin 3)) ∅ o = θ.model.QXY ({0, 1} : Finset (Fin 3)) ∅ o) ∧
    ((∀ t s, ∑ w, phaseK M₁ w t * δ (w, t, s) = 0) →
      ∀ o, M₁.QXY ({1, 2} : Finset (Fin 3)) ∅ o = θ.model.QXY ({1, 2} : Finset (Fin 3)) ∅ o) ∧
    ((∀ w s, ∑ t, phaseK M₁ w t * ∑ w', δ (w', t, s) = 0) →
      ∀ o, M₁.QXY ({2} : Finset (Fin 3)) ({0} : Finset (Fin 3)) o =
        θ.model.QXY ({2} : Finset (Fin 3)) ({0} : Finset (Fin 3)) o) ∧
    ((∀ w s, ∑ t, phaseK M₁ w t * δ (w, t, s) = 0) →
      ∀ o, M₁.QXY ({0, 2} : Finset (Fin 3)) ∅ o = θ.model.QXY ({0, 2} : Finset (Fin 3)) ∅ o) ∧
    (∀ obs, θ.model.QXY ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) obs -
      M₁.QXY ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) obs = ε * phaseTau δ obs) := by
  refine ⟨fun o => ?_, fun hTS o => ?_, fun hdo o => ?_, fun hWS o => ?_, fun o => ?_⟩
  · rw [(phase_reduced M₁ o).2.1, θ.model_PWT, hθP, hθK]
  · rw [(phase_reduced M₁ o).2.2.1, θ.model_PTS]
    simp_rw [hθK, hθA, mul_add, Finset.sum_add_distrib]
    have : ∑ w, phaseK M₁ w (o 1) * (ε * δ (w, o 1, o 2)) =
        ε * ∑ w, phaseK M₁ w (o 1) * δ (w, o 1, o 2) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro w _; ring
    rw [this, hTS, mul_zero, add_zero]
  · rw [(phase_reduced M₁ o).1, θ.model_PdoWS]
    simp_rw [hθK, hθA, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
    have : ∑ t, phaseK M₁ (o 0) t * ∑ w, ε * δ (w, t, o 2) =
        ε * ∑ t, phaseK M₁ (o 0) t * ∑ w, δ (w, t, o 2) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; rw [← Finset.mul_sum]; ring
    rw [this, hdo, mul_zero, add_zero]
  · rw [phase_PWS_reduced, θ.model_PWS]
    simp_rw [hθK, hθA, mul_add, Finset.sum_add_distrib]
    have : ∑ t, phaseK M₁ (o 0) t * (ε * δ (o 0, t, o 2)) =
        ε * ∑ t, phaseK M₁ (o 0) t * δ (o 0, t, o 2) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
    rw [this, hWS, mul_zero, add_zero]
  · rw [θ.model_target, phase_target_reduced, phaseTau]
    simp_rw [hθA, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

lemma phaseTau_all_zero_iff (δ : D.Dom 0 × D.Dom 1 × D.Dom 2 → ℝ) :
    (∀ obs : ObsAssign D, phaseTau δ obs = 0) ↔ ∀ t s, ∑ w, δ (w, t, s) = 0 := by
  constructor
  · intro h t s
    have := h (phasePt (phaseBase D 0) t s)
    simpa [phaseTau] using this
  · intro h obs; exact h (obs 1) (obs 2)

/-- **Exact pointwise criterion for `phaseInputs` (instance of `pinned_iff_of_fibre`).**
At every positive `M₁` (no genericity assumption): the target `Q[{S}]` is pinned by
`{P(T,S), P(W,T), P_W(S)}` iff every block direction in the fibre `phaseN K` has zero column sums. -/
theorem phase_pinned_iff_fibre {M₁ : CausalModel phaseGraph D} (hpos₁ : M₁.IsPositive) :
    PinnedAt phaseGraph D phaseInputs ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) M₁ ↔
      ∀ δ, phaseN (phaseK M₁) δ → ∀ t s, ∑ w, δ (w, t, s) = 0 := by
  have hmem : ∀ p, p ∈ phaseInputs ↔ p = ({1, 2}, ∅) ∨ p = ({0, 1}, ∅) ∨ p = ({2}, {0}) := by
    intro p; simp [phaseInputs]
  rw [pinned_iff_of_fibre (𝒟 := phaseInputs) phaseBlock (phaseN (phaseK M₁)) phaseTau ?_ ?_]
  · exact forall_congr' fun δ => imp_congr_right fun _ => phaseTau_all_zero_iff δ
  · intro M₂ hpos₂ hag
    have hWT : ∀ o, M₁.QXY ({0, 1} : Finset (Fin 3)) ∅ o = M₂.QXY ({0, 1} : Finset (Fin 3)) ∅ o :=
      hag (({0, 1} : Finset (Fin 3)), (∅ : Finset (Fin 3))) ((hmem _).2 (Or.inr (Or.inl rfl)))
    have hTS : ∀ o, M₁.QXY ({1, 2} : Finset (Fin 3)) ∅ o = M₂.QXY ({1, 2} : Finset (Fin 3)) ∅ o :=
      hag (({1, 2} : Finset (Fin 3)), (∅ : Finset (Fin 3))) ((hmem _).2 (Or.inl rfl))
    have hdo : ∀ o, M₁.QXY ({2} : Finset (Fin 3)) ({0} : Finset (Fin 3)) o =
        M₂.QXY ({2} : Finset (Fin 3)) ({0} : Finset (Fin 3)) o :=
      hag (({2} : Finset (Fin 3)), ({0} : Finset (Fin 3))) ((hmem _).2 (Or.inr (Or.inr rfl)))
    obtain ⟨h1, h2, h3, -, h5⟩ := phase_sound hpos₁ hWT
    exact ⟨⟨h1, h2 hTS, h3 hdo⟩, h5⟩
  · rintro δ ⟨hs, hTS, hdo⟩
    obtain ⟨ε, hε, θ, hθP, hθK, hθA⟩ := phase_realise hpos₁ δ hs
    obtain ⟨e1, e2, e3, -, e5⟩ := phase_realise_eqs θ ε δ hθP hθK hθA
    refine ⟨θ.model, θ.model_isPositive, fun p hp => ?_, ε, hε.ne', e5⟩
    rcases (hmem p).1 hp with rfl | rfl | rfl
    · exact e2 hTS
    · exact e1
    · exact e3 hdo

/-- **Exact pointwise criterion for `phasePlusWS` (instance of `pinned_iff_of_fibre`).**
At every positive `M₁`: the target is pinned by `phaseInputs ∪ {P(W,S)}` iff every block direction
in the fibre `phaseNWS K` has zero column sums.  This is the converse of
`phase_plusWS_not_pinned_of_dir`, which was previously available only in one direction. -/
theorem phase_plusWS_pinned_iff_fibre {M₁ : CausalModel phaseGraph D} (hpos₁ : M₁.IsPositive) :
    PinnedAt phaseGraph D phasePlusWS ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) M₁ ↔
      ∀ δ, phaseNWS (phaseK M₁) δ → ∀ t s, ∑ w, δ (w, t, s) = 0 := by
  have hmem : ∀ p, p ∈ phasePlusWS ↔ p = ({0, 2}, ∅) ∨ p = ({1, 2}, ∅) ∨ p = ({0, 1}, ∅) ∨
      p = ({2}, {0}) := by
    intro p; simp [phasePlusWS, phaseInputs]
  rw [pinned_iff_of_fibre (𝒟 := phasePlusWS) phaseBlock (phaseNWS (phaseK M₁)) phaseTau ?_ ?_]
  · exact forall_congr' fun δ => imp_congr_right fun _ => phaseTau_all_zero_iff δ
  · intro M₂ hpos₂ hag
    have hWT : ∀ o, M₁.QXY ({0, 1} : Finset (Fin 3)) ∅ o = M₂.QXY ({0, 1} : Finset (Fin 3)) ∅ o :=
      hag (({0, 1} : Finset (Fin 3)), (∅ : Finset (Fin 3))) ((hmem _).2 (Or.inr (Or.inr (Or.inl rfl))))
    have hTS : ∀ o, M₁.QXY ({1, 2} : Finset (Fin 3)) ∅ o = M₂.QXY ({1, 2} : Finset (Fin 3)) ∅ o :=
      hag (({1, 2} : Finset (Fin 3)), (∅ : Finset (Fin 3))) ((hmem _).2 (Or.inr (Or.inl rfl)))
    have hdo : ∀ o, M₁.QXY ({2} : Finset (Fin 3)) ({0} : Finset (Fin 3)) o =
        M₂.QXY ({2} : Finset (Fin 3)) ({0} : Finset (Fin 3)) o :=
      hag (({2} : Finset (Fin 3)), ({0} : Finset (Fin 3))) ((hmem _).2 (Or.inr (Or.inr (Or.inr rfl))))
    have hWS : ∀ o, M₁.QXY ({0, 2} : Finset (Fin 3)) ∅ o = M₂.QXY ({0, 2} : Finset (Fin 3)) ∅ o :=
      hag (({0, 2} : Finset (Fin 3)), (∅ : Finset (Fin 3))) ((hmem _).2 (Or.inl rfl))
    obtain ⟨h1, h2, h3, h4, h5⟩ := phase_sound hpos₁ hWT
    exact ⟨⟨⟨h1, h2 hTS, h3 hdo⟩, h4 hWS⟩, h5⟩
  · rintro δ ⟨⟨hs, hTS, hdo⟩, hWS⟩
    obtain ⟨ε, hε, θ, hθP, hθK, hθA⟩ := phase_realise hpos₁ δ hs
    obtain ⟨e1, e2, e3, e4, e5⟩ := phase_realise_eqs θ ε δ hθP hθK hθA
    refine ⟨θ.model, θ.model_isPositive, fun p hp => ?_, ε, hε.ne', e5⟩
    rcases (hmem p).1 hp with rfl | rfl | rfl | rfl
    · exact e4 hWS
    · exact e2 hTS
    · exact e1
    · exact e3 hdo

/-- Two distinct values of `S` and a centered weight `c` with `c s₀ = 1`. -/
lemma exists_centered_weight (hS : 2 ≤ Fintype.card (D.Dom 2)) :
    ∃ (s₀ : D.Dom 2) (c : D.Dom 2 → ℝ), c s₀ = 1 ∧ ∑ s, c s = 0 := by
  obtain ⟨s₀, s₁, hs01⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card (D.Dom 2))
  refine ⟨s₀, fun s => if s = s₀ then 1 else if s = s₁ then -1 else 0, by simp, ?_⟩
  have := sum_mul_ite_two hs01 (1 : ℝ) (-1) (fun _ => (1 : ℝ))
  simp only [one_mul] at this; rw [this]; ring

/-- **Slice form for `phaseInputs`.**  With `|S| ≥ 2`: pinned iff every `δX : W → T → ℝ` with zero
`K`-weighted column sums and column-sum vector in `ker K` has zero column sums. -/
theorem phase_pinned_iff_slice {M₁ : CausalModel phaseGraph D} (hpos₁ : M₁.IsPositive)
    (hS : 2 ≤ Fintype.card (D.Dom 2)) :
    PinnedAt phaseGraph D phaseInputs ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) M₁ ↔
      ∀ δX : D.Dom 0 → D.Dom 1 → ℝ, (∀ t, ∑ w, phaseK M₁ w t * δX w t = 0) →
        (∀ w, ∑ t, phaseK M₁ w t * ∑ w', δX w' t = 0) → ∀ t, ∑ w, δX w t = 0 := by
  rw [phase_pinned_iff_fibre hpos₁]
  constructor
  · intro H δX ha hc t
    obtain ⟨s₀, c, hc0, hcs⟩ := exists_centered_weight hS
    have hN : phaseN (phaseK M₁) (fun x => c x.2.2 * δX x.1 x.2.1) := by
      refine ⟨fun w t => ?_, fun t s => ?_, fun w s => ?_⟩
      · simp only; rw [← Finset.sum_mul, hcs, zero_mul]
      · simp only
        rw [show (∑ w, phaseK M₁ w t * (c s * δX w t)) = c s * ∑ w, phaseK M₁ w t * δX w t by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro w _; ring, ha t, mul_zero]
      · simp only
        rw [show (∑ t, phaseK M₁ w t * ∑ w', c s * δX w' t) =
            c s * ∑ t, phaseK M₁ w t * ∑ w', δX w' t by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; rw [← Finset.mul_sum]; ring,
          hc w, mul_zero]
    have := H _ hN t s₀
    simp only [hc0, one_mul] at this
    exact this
  · rintro H δ ⟨-, hTS, hdo⟩ t s
    exact H (fun w t => δ (w, t, s)) (fun t => hTS t s) (fun w => hdo w s) t

/-- **Slice form for `phasePlusWS`** (with `|S| ≥ 2`). -/
theorem phase_plusWS_pinned_iff_slice {M₁ : CausalModel phaseGraph D} (hpos₁ : M₁.IsPositive)
    (hS : 2 ≤ Fintype.card (D.Dom 2)) :
    PinnedAt phaseGraph D phasePlusWS ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) M₁ ↔
      ∀ δX : D.Dom 0 → D.Dom 1 → ℝ, (∀ t, ∑ w, phaseK M₁ w t * δX w t = 0) →
        (∀ w, ∑ t, phaseK M₁ w t * δX w t = 0) →
        (∀ w, ∑ t, phaseK M₁ w t * ∑ w', δX w' t = 0) → ∀ t, ∑ w, δX w t = 0 := by
  rw [phase_plusWS_pinned_iff_fibre hpos₁]
  constructor
  · intro H δX ha hb hc t
    obtain ⟨s₀, c, hc0, hcs⟩ := exists_centered_weight hS
    have hN : phaseNWS (phaseK M₁) (fun x => c x.2.2 * δX x.1 x.2.1) := by
      refine ⟨⟨fun w t => ?_, fun t s => ?_, fun w s => ?_⟩, fun w s => ?_⟩
      · simp only; rw [← Finset.sum_mul, hcs, zero_mul]
      · simp only
        rw [show (∑ w, phaseK M₁ w t * (c s * δX w t)) = c s * ∑ w, phaseK M₁ w t * δX w t by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro w _; ring, ha t, mul_zero]
      · simp only
        rw [show (∑ t, phaseK M₁ w t * ∑ w', c s * δX w' t) =
            c s * ∑ t, phaseK M₁ w t * ∑ w', δX w' t by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; rw [← Finset.mul_sum]; ring,
          hc w, mul_zero]
      · simp only
        rw [show (∑ t, phaseK M₁ w t * (c s * δX w t)) = c s * ∑ t, phaseK M₁ w t * δX w t by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring, hb w, mul_zero]
    have := H _ hN t s₀
    simp only [hc0, one_mul] at this
    exact this
  · rintro H δ ⟨⟨-, hTS, hdo⟩, hWS⟩ t s
    exact H (fun w t => δ (w, t, s)) (fun t => hTS t s) (fun w => hWS w s) (fun w => hdo w s) t

end Phase

/-! ## Part E: sanity check — re-deriving the phase dichotomy and the `d_W = 2` boundary from the
general iff (pure linear algebra on top of `phase_pinned_iff_slice` / `phase_plusWS_pinned_iff_slice`) -/

section PhaseRederive

variable {D : ObsDomain (Fin 3)}

/-- Two-point lift: if no column of `K` is constant, every `x : T → ℝ` is the column-sum vector of
some `δX` with zero `K`-weighted column sums. -/
lemma exists_lift_colsum (K : D.Dom 0 → D.Dom 1 → ℝ)
    (hcol : ∀ t : D.Dom 1, ∃ w w' : D.Dom 0, K w t ≠ K w' t) (x : D.Dom 1 → ℝ) :
    ∃ δX : D.Dom 0 → D.Dom 1 → ℝ, (∀ t, ∑ w, K w t * δX w t = 0) ∧ ∀ t, ∑ w, δX w t = x t := by
  choose w₀ w₁ hw using hcol
  let p : D.Dom 1 → ℝ := fun t => x t * K (w₁ t) t / (K (w₁ t) t - K (w₀ t) t)
  let q : D.Dom 1 → ℝ := fun t => -(x t * K (w₀ t) t / (K (w₁ t) t - K (w₀ t) t))
  refine ⟨fun u t => if u = w₀ t then p t else if u = w₁ t then q t else 0, fun t => ?_, fun t => ?_⟩
  · have hden : K (w₁ t) t - K (w₀ t) t ≠ 0 := sub_ne_zero.mpr (Ne.symm (hw t))
    have hw01 : w₀ t ≠ w₁ t := fun he => hw t (by rw [he])
    rw [sum_mul_ite_two hw01 (p t) (q t) (fun u => K u t)]
    simp only [p, q]; field_simp [hden]; ring
  · have hden : K (w₁ t) t - K (w₀ t) t ≠ 0 := sub_ne_zero.mpr (Ne.symm (hw t))
    have hw01 : w₀ t ≠ w₁ t := fun he => hw t (by rw [he])
    have := sum_mul_ite_two hw01 (p t) (q t) (fun _ => (1 : ℝ))
    simp only [one_mul] at this
    rw [this]; simp only [p, q]; field_simp [hden]; ring

/-- **Re-derivation of `phase_pinned_iff_left_inv` from the general iff.**  For positive `M₁` with
`|S| ≥ 2` and no constant column of `K`: pinned by `phaseInputs` iff `K` is injective. -/
theorem phase_pinned_iff_injective {M₁ : CausalModel phaseGraph D} (hpos₁ : M₁.IsPositive)
    (hS : 2 ≤ Fintype.card (D.Dom 2))
    (hcol : ∀ t : D.Dom 1, ∃ w w' : D.Dom 0, phaseK M₁ w t ≠ phaseK M₁ w' t) :
    PinnedAt phaseGraph D phaseInputs ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) M₁ ↔
      ∀ x : D.Dom 1 → ℝ, (∀ w, ∑ t, phaseK M₁ w t * x t = 0) → x = 0 := by
  rw [phase_pinned_iff_slice hpos₁ hS]
  constructor
  · intro H x hx
    obtain ⟨δX, ha, hsum⟩ := exists_lift_colsum (phaseK M₁) hcol x
    funext t
    rw [← hsum t]
    exact H δX ha (fun w => by simp_rw [hsum]; exact hx w) t
  · intro H δX _ hc t
    have := H (fun t => ∑ w, δX w t) hc
    exact congrFun this t

/-- Left-invertibility form (as in `phase_pinned_iff_left_inv`), re-derived. -/
theorem phase_pinned_iff_left_inv' {M₁ : CausalModel phaseGraph D} (hpos₁ : M₁.IsPositive)
    (hS : 2 ≤ Fintype.card (D.Dom 2))
    (hcol : ∀ t : D.Dom 1, ∃ w w' : D.Dom 0, phaseK M₁ w t ≠ phaseK M₁ w' t) :
    PinnedAt phaseGraph D phaseInputs ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) M₁ ↔
      ∃ L : Matrix (D.Dom 1) (D.Dom 0) ℝ, L * phaseK M₁ = 1 := by
  rw [phase_pinned_iff_injective hpos₁ hS hcol]
  constructor
  · intro H
    exact exists_left_inv_of_ker_trivial _ (fun x hx => H x (fun w => by
      have := congrFun hx w; simpa [Matrix.mulVec, dotProduct] using this))
  · rintro ⟨L, hL⟩ x hx
    have hKx : Matrix.mulVec (phaseK M₁) x = 0 := by
      funext w; simpa [Matrix.mulVec, dotProduct] using hx w
    calc x = Matrix.mulVec (L * phaseK M₁) x := by rw [hL, Matrix.one_mulVec]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, hKx, Matrix.mulVec_zero]

/-- **Re-derivation of `phase_generic_dichotomy` from the general iff.** -/
theorem phase_generic_dichotomy' {M₁ : CausalModel phaseGraph D} (hpos₁ : M₁.IsPositive)
    (hS : 2 ≤ Fintype.card (D.Dom 2))
    (hcol : ∀ t : D.Dom 1, ∃ w w' : D.Dom 0, phaseK M₁ w t ≠ phaseK M₁ w' t) :
    (Fintype.card (D.Dom 0) < Fintype.card (D.Dom 1) →
      ¬ PinnedAt phaseGraph D phaseInputs ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) M₁) ∧
    (Fintype.card (D.Dom 1) ≤ Fintype.card (D.Dom 0) →
      (PinnedAt phaseGraph D phaseInputs ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) M₁ ↔
        ∃ L : Matrix (D.Dom 1) (D.Dom 0) ℝ, L * phaseK M₁ = 1)) ∧
    (PinnedAt phaseGraph D phaseInputs ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) M₁ →
      Fintype.card (D.Dom 1) ≤ Fintype.card (D.Dom 0)) := by
  have hiff := phase_pinned_iff_injective hpos₁ hS hcol
  refine ⟨fun hlt hpin => ?_, fun _ => phase_pinned_iff_left_inv' hpos₁ hS hcol, fun hpin => ?_⟩
  · obtain ⟨x, hx0, hx⟩ := exists_ne_zero_kernel (fun w t => phaseK M₁ w t) hlt
    exact hx0 (hiff.mp hpin x hx)
  · obtain ⟨L, hL⟩ := (phase_pinned_iff_left_inv' hpos₁ hS hcol).mp hpin
    exact phase_card_le_of_left_inv M₁ L hL

/-- **Re-derivation of the exact `d_W = 2` boundary (`phase_plusWS_W2_boundary`) from the general
iff.**  Under the same genericity hypotheses: pinned by `phaseInputs ∪ {P(W,S)}` iff `|T| ≤ 3`.
All three regimes are now read off the kernel condition of `phase_plusWS_pinned_iff_slice`:
`|T| = 2` by invertibility of `K`, `|T| = 3` by `joint23_core`, `|T| ≥ 4` by an explicit kernel
vector of a `3 × |T|` system. -/
theorem phase_plusWS_W2_boundary' {M₁ : CausalModel phaseGraph D} (hpos₁ : M₁.IsPositive)
    (hW : Fintype.card (D.Dom 0) = 2) (hS : 2 ≤ Fintype.card (D.Dom 2))
    (hcol : ∀ t : D.Dom 1, ∃ w w' : D.Dom 0, phaseK M₁ w t ≠ phaseK M₁ w' t)
    (hminor : ∀ (w w' : D.Dom 0) (t t' : D.Dom 1), w ≠ w' → t ≠ t' →
      phaseK M₁ w t * phaseK M₁ w' t' - phaseK M₁ w t' * phaseK M₁ w' t ≠ 0) :
    PinnedAt phaseGraph D phasePlusWS ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) M₁ ↔
      Fintype.card (D.Dom 1) ≤ 3 := by
  rw [phase_plusWS_pinned_iff_slice hpos₁ hS]
  obtain ⟨w₀, w₁, hw, huniv⟩ := Finset.card_eq_two.mp
    (by rw [Finset.card_univ]; exact hW : (Finset.univ : Finset (D.Dom 0)).card = 2)
  have hmem : ∀ w, w = w₀ ∨ w = w₁ := by
    intro w
    have : w ∈ ({w₀, w₁} : Finset (D.Dom 0)) := huniv ▸ Finset.mem_univ w
    simpa using this
  have hsumW : ∀ f : D.Dom 0 → ℝ, ∑ w, f w = f w₀ + f w₁ := by
    intro f; rw [huniv, Finset.sum_pair hw]
  set K := phaseK M₁ with hKdef
  have hKpos : ∀ w t, 0 < K w t := fun w t => M₁.Q_pos_of_isPositive hpos₁ _ _
  constructor
  · -- `|T| ≥ 4`: an explicit violating direction
    intro H
    by_contra hT
    have ha : ∀ t, K w₀ t ≠ 0 := fun t => ne_of_gt (hKpos _ _)
    have hb : ∀ t, K w₁ t ≠ 0 := fun t => ne_of_gt (hKpos _ _)
    have hab : ∀ t, K w₀ t ≠ K w₁ t := by
      intro t heq
      obtain ⟨w, w', hne⟩ := hcol t
      rcases hmem w with rfl | rfl <;> rcases hmem w' with rfl | rfl <;> simp_all
    obtain ⟨u, hu0, hu⟩ := exists_ne_zero_kernel
      (fun (i : Fin 3) (t : D.Dom 1) => ![(1 : ℝ), K w₀ t / K w₁ t, K w₁ t / K w₀ t] i)
      (by rw [Fintype.card_fin]; omega)
    have e0 : ∑ t, u t = 0 := by simpa using hu 0
    have e1 : ∑ t, K w₀ t / K w₁ t * u t = 0 := by simpa using hu 1
    have e2 : ∑ t, K w₁ t / K w₀ t * u t = 0 := by simpa using hu 2
    let δX : D.Dom 0 → D.Dom 1 → ℝ := fun w t => if w = w₀ then u t / K w₀ t else -(u t / K w₁ t)
    have hX0 : ∀ t, δX w₀ t = u t / K w₀ t := fun t => by simp [δX]
    have hX1 : ∀ t, δX w₁ t = -(u t / K w₁ t) := fun t => by simp [δX, Ne.symm hw]
    have hcolsum := H δX
      (fun t => by rw [hsumW, hX0, hX1]; field_simp [ha t, hb t]; ring)
      (fun w => by
        rcases hmem w with h | h <;> rw [h]
        · simp_rw [hX0]
          rw [← e0]; apply Finset.sum_congr rfl; intro t _; field_simp [ha t]
        · simp_rw [hX1]
          have : ∀ t, K w₁ t * -(u t / K w₁ t) = -u t := fun t => by field_simp [hb t]
          simp_rw [this]; rw [Finset.sum_neg_distrib, e0, neg_zero])
      (fun w => by
        simp_rw [hsumW, hX0, hX1]
        rcases hmem w with h | h <;> rw [h]
        · have : ∀ t, K w₀ t * (u t / K w₀ t + -(u t / K w₁ t)) = u t - K w₀ t / K w₁ t * u t :=
            fun t => by field_simp [ha t, hb t]; ring
          simp_rw [this]; rw [Finset.sum_sub_distrib, e0, e1, sub_zero]
        · have : ∀ t, K w₁ t * (u t / K w₀ t + -(u t / K w₁ t)) = K w₁ t / K w₀ t * u t - u t :=
            fun t => by field_simp [ha t, hb t]; ring
          simp_rw [this]; rw [Finset.sum_sub_distrib, e0, e2, sub_zero])
    obtain ⟨t, ht⟩ := Function.ne_iff.mp hu0
    have := hcolsum t
    rw [hsumW, hX0, hX1] at this
    have h' : u t / K w₀ t + -(u t / K w₁ t) = u t * (K w₁ t - K w₀ t) / (K w₀ t * K w₁ t) := by
      field_simp [ha t, hb t]; ring
    rw [h'] at this
    exact div_ne_zero (mul_ne_zero ht (sub_ne_zero.mpr (hab t).symm))
      (mul_ne_zero (ha t) (hb t)) this
  · intro hT δX ha hb hc
    have hTpos : 0 < Fintype.card (D.Dom 1) := Fintype.card_pos
    rcases (by omega : Fintype.card (D.Dom 1) = 1 ∨ Fintype.card (D.Dom 1) = 2 ∨
        Fintype.card (D.Dom 1) = 3) with h1 | h2 | h3
    · exfalso
      obtain ⟨t, ht⟩ := Fintype.card_eq_one_iff.mp h1
      have hK1 : ∀ w, K w t = 1 := by
        intro w
        have := phase_sum_K M₁ w
        rwa [Fintype.sum_eq_single t (fun t' h => absurd (ht t') h)] at this
      obtain ⟨w, w', hne⟩ := hcol t
      exact hne (by rw [hK1, hK1])
    · obtain ⟨t₀, t₁, ht, hunivT⟩ := Finset.card_eq_two.mp
        (by rw [Finset.card_univ]; exact h2 : (Finset.univ : Finset (D.Dom 1)).card = 2)
      have hmemT : ∀ t, t = t₀ ∨ t = t₁ := by
        intro t
        have : t ∈ ({t₀, t₁} : Finset (D.Dom 1)) := hunivT ▸ Finset.mem_univ t
        simpa using this
      let x : D.Dom 1 → ℝ := fun t => ∑ w, δX w t
      have e : ∀ w, K w t₀ * x t₀ + K w t₁ * x t₁ = 0 := by
        intro w; have := hc w; rwa [hunivT, Finset.sum_pair ht] at this
      have hd := hminor w₀ w₁ t₀ t₁ hw ht
      have hx0 : (K w₀ t₀ * K w₁ t₁ - K w₀ t₁ * K w₁ t₀) * x t₀ = 0 := by
        linear_combination (K w₁ t₁) * e w₀ - (K w₀ t₁) * e w₁
      have hx1 : (K w₀ t₀ * K w₁ t₁ - K w₀ t₁ * K w₁ t₀) * x t₁ = 0 := by
        linear_combination (K w₀ t₀) * e w₁ - (K w₁ t₀) * e w₀
      intro t
      rcases hmemT t with rfl | rfl
      · exact (mul_eq_zero.mp hx0).resolve_left hd
      · exact (mul_eq_zero.mp hx1).resolve_left hd
    · obtain ⟨t₀, t₁, t₂, h01, h02, h12, hunivT⟩ := Finset.card_eq_three.mp
        (by rw [Finset.card_univ]; exact h3 : (Finset.univ : Finset (D.Dom 1)).card = 3)
      have hmemT : ∀ t, t = t₀ ∨ t = t₁ ∨ t = t₂ := by
        intro t
        have : t ∈ ({t₀, t₁, t₂} : Finset (D.Dom 1)) := hunivT ▸ Finset.mem_univ t
        simpa using this
      have hsumT : ∀ f : D.Dom 1 → ℝ, ∑ t, f t = f t₀ + f t₁ + f t₂ := by
        intro f
        rw [hunivT, Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12, add_assoc]
      have E : ∀ t, K w₀ t * δX w₀ t + K w₁ t * δX w₁ t = 0 := by
        intro t; have := ha t; rwa [hsumW] at this
      have E3 : K w₀ t₀ * δX w₀ t₀ + K w₀ t₁ * δX w₀ t₁ + K w₀ t₂ * δX w₀ t₂ = 0 := by
        have := hb w₀; rwa [hsumT] at this
      have Ec : ∀ w, K w t₀ * (δX w₀ t₀ + δX w₁ t₀) + K w t₁ * (δX w₀ t₁ + δX w₁ t₁) +
          K w t₂ * (δX w₀ t₂ + δX w₁ t₂) = 0 := by
        intro w; have := hc w; simp_rw [hsumW] at this; rwa [hsumT] at this
      obtain ⟨hx0, hx1, hx2, hy0, hy1, hy2⟩ := joint23_core (K w₀ t₀) (K w₀ t₁) (K w₀ t₂)
        (K w₁ t₀) (K w₁ t₁) (K w₁ t₂) (δX w₀ t₀) (δX w₀ t₁) (δX w₀ t₂) (δX w₁ t₀) (δX w₁ t₁)
        (δX w₁ t₂) (hminor _ _ _ _ hw h01) (hminor _ _ _ _ hw h02) (hminor _ _ _ _ hw h12)
        (E t₀) (E t₁) (E t₂) E3 (Ec w₀) (Ec w₁)
      intro t
      rw [hsumW]
      rcases hmemT t with rfl | rfl | rfl
      · rw [hx0, hy0, add_zero]
      · rw [hx1, hy1, add_zero]
      · rw [hx2, hy2, add_zero]

/-! ### The engine on `phaseGraph`: re-deriving `phase_plusWS_not_pinned_of_dir` from
`not_pinned_of_mechDir` (vertex `S`, latent-saturated representative) -/

/-- The block change of the engine at the latent-copy representative: perturbing the mechanism of
`S` by `g(s,t,u) = c(s) δX(u,t) / (P(u) p(s | t, u))` moves `Q[{W,S}]` by exactly `c(s) δX(w,t)`. -/
lemma phase_dQ02_engine (θ : PhaseParams D) (c : D.Dom 2 → ℝ) (δX : D.Dom 0 → D.Dom 1 → ℝ)
    (o : ObsAssign D) :
    dQ θ.model 2 (fun obs lat => c (obs 2) * δX (lat ()) (obs 1) /
        (θ.P (lat ()) * θ.pS (obs 2) (obs 1) (lat ()))) ({0, 2} : Finset (Fin 3)) o =
      c (o 2) * δX (o 0) (o 1) := by
  unfold dQ
  rw [if_pos (by decide), θ.sum_lat]
  simp only [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2), Fintype.prod_unique, PhaseParams.model]
  simp only [mul_ite, ite_mul, mul_one, one_mul, zero_mul, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  have h1 := θ.P_pos (o 0)
  have h2 := θ.pS_pos (o 2) (o 1) (o 0)
  field_simp

/-- **Engine sanity check.**  Same statement as `phase_plusWS_not_pinned_of_dir`, proved from the
general `not_pinned_of_mechDir` + `pinnedAt_congr` (no `phaseGraph`-specific model construction
beyond the latent-copy representative of `phase_realise`). -/
theorem phase_plusWS_not_pinned_of_dir' {M₁ : CausalModel phaseGraph D} (hpos₁ : M₁.IsPositive)
    (hS : 2 ≤ Fintype.card (D.Dom 2)) (δX : D.Dom 0 → D.Dom 1 → ℝ)
    (hTS : ∀ t, ∑ w, phaseK M₁ w t * δX w t = 0)
    (hWS : ∀ w, ∑ t, phaseK M₁ w t * δX w t = 0)
    (hdo : ∀ w, ∑ t, phaseK M₁ w t * ∑ w', δX w' t = 0)
    (hne : ∃ t, ∑ w, δX w t ≠ 0) :
    ¬ PinnedAt phaseGraph D phasePlusWS ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) M₁ := by
  -- latent-saturated representative with the same inputs and target
  obtain ⟨ε₀, -, θ, hθP, hθK, hθA⟩ := phase_realise hpos₁ (fun _ => 0) (fun _ _ => by simp)
  simp only [mul_zero, add_zero] at hθA
  obtain ⟨e1, e2, e3, e4, e5⟩ := phase_realise_eqs θ ε₀ (fun _ => 0) hθP hθK
    (fun w t s => by rw [hθA]; ring)
  have hz : ∀ (w : D.Dom 0) (t : D.Dom 1) (s : D.Dom 2), (fun _ => (0 : ℝ)) (w, t, s) = 0 :=
    fun _ _ _ => rfl
  have hmem : ∀ p, p ∈ phasePlusWS ↔ p = ({0, 2}, ∅) ∨ p = ({1, 2}, ∅) ∨ p = ({0, 1}, ∅) ∨
      p = ({2}, {0}) := by
    intro p; simp [phasePlusWS, phaseInputs]
  rw [pinnedAt_congr (M₁' := θ.model)
    (fun p hp o => by
      rcases (hmem p).1 hp with rfl | rfl | rfl | rfl
      · exact e4 (fun _ _ => by simp) o
      · exact e2 (fun _ _ => by simp) o
      · exact e1 o
      · exact e3 (fun _ _ => by simp) o)
    (fun o => by have := e5 o; simp [phaseTau] at this; linarith)]
  -- the engine direction at vertex `S`
  obtain ⟨s₀, c, hc0, hcs⟩ := exists_centered_weight hS
  have hK : ∀ w t, phaseK θ.model w t = phaseK M₁ w t := fun w t => by
    rw [PhaseParams.phaseK_model, hθK]
  let g : ObsAssign D → (∀ u : Unit, θ.model.DomU u) → ℝ := fun obs lat =>
    c (obs 2) * δX (lat ()) (obs 1) / (θ.P (lat ()) * θ.pS (obs 2) (obs 1) (lat ()))
  have hloc : MechLocal θ.model 2 g := by
    intro o₁ o₂ l₁ l₂ hv hdir hlat
    have h1 := hdir 1 (by simp [phaseGraph])
    have hu := hlat () (by simp [phaseGraph, SemiMarkovianGraph.uHasChild])
    simp only [g]; rw [hv, h1, hu]
  have hcen : MechCentered θ.model 2 g := by
    intro obs lat
    show ∑ val, θ.pS (Function.update obs 2 val 2) (Function.update obs 2 val 1) (lat ()) *
      g (Function.update obs 2 val) lat = 0
    simp only [g, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    have hP := θ.P_pos (lat ())
    have : ∀ val, θ.pS val (obs 1) (lat ()) * (c val * δX (lat ()) (obs 1) /
        (θ.P (lat ()) * θ.pS val (obs 1) (lat ()))) = c val * (δX (lat ()) (obs 1) / θ.P (lat ())) :=
      fun val => by have := θ.pS_pos val (obs 1) (lat ()); field_simp
    simp_rw [this, ← Finset.sum_mul, hcs, zero_mul]
  -- exact first-order changes, read off from one admissible step
  obtain ⟨ε, hε, hεlt⟩ := exists_eps_dir g
  have hε' : ∀ obs lat, |ε * g obs lat| ≤ 1 := fun o l => (hεlt o l).le
  set M' := perturbV θ.model 2 g hloc hcen ε hε' with hM'
  have hK' : ∀ w t, phaseK M' w t = phaseK M₁ w t := fun w t => by
    rw [← hK]
    show M'.Q {1} _ = θ.model.Q {1} _
    rw [Q_perturbV]; unfold dQ; rw [if_neg (by decide)]; ring
  have hA' : ∀ w t s, phaseA M' w t s = phaseA θ.model w t s + ε * (c s * δX w t) := fun w t s => by
    show M'.Q {0, 2} (phasePt w t s) = θ.model.Q {0, 2} (phasePt w t s) + _
    rw [Q_perturbV, phase_dQ02_engine, phasePt_zero, phasePt_one, phasePt_two]
  have hstep : ∀ (X Y : Finset (Fin 3)) obs,
      ε * dQXY θ.model 2 g X Y obs = M'.QXY X Y obs - θ.model.QXY X Y obs := fun X Y obs => by
    rw [QXY_perturbV]; ring
  have hK₀ : ∀ w t, phaseK θ.model w t = phaseK M₁ w t := hK
  apply not_pinned_of_mechDir θ.model_isPositive 2 g hloc hcen
  · intro p hp obs
    have hzero : M'.QXY p.1 p.2 obs - θ.model.QXY p.1 p.2 obs = 0 := by
      rcases (hmem p).1 hp with rfl | rfl | rfl | rfl
      · simp only
        rw [phase_PWS_reduced, phase_PWS_reduced]
        simp_rw [hK', hA', hK₀, mul_add, Finset.sum_add_distrib]
        rw [show (∑ t, phaseK M₁ (obs 0) t * (ε * (c (obs 2) * δX (obs 0) t))) =
          ε * c (obs 2) * ∑ t, phaseK M₁ (obs 0) t * δX (obs 0) t by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring, hWS]
        ring
      · simp only
        rw [(phase_reduced M' obs).2.2.1, (phase_reduced θ.model obs).2.2.1]
        simp_rw [hK', hA', hK₀, mul_add, Finset.sum_add_distrib]
        rw [show (∑ w, phaseK M₁ w (obs 1) * (ε * (c (obs 2) * δX w (obs 1)))) =
          ε * c (obs 2) * ∑ w, phaseK M₁ w (obs 1) * δX w (obs 1) by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro w _; ring, hTS]
        ring
      · simp only
        rw [(phase_reduced M' obs).2.1, (phase_reduced θ.model obs).2.1, hK', hK₀]
        have hP' : phaseP M' (obs 0) = phaseP θ.model (obs 0) := by
          show M'.Q {0} _ = θ.model.Q {0} _
          rw [Q_perturbV]; unfold dQ; rw [if_neg (by decide)]; ring
        rw [hP', sub_self]
      · simp only
        rw [(phase_reduced M' obs).1, (phase_reduced θ.model obs).1]
        simp_rw [hK', hA', hK₀, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
        rw [show (∑ t, phaseK M₁ (obs 0) t * ∑ w, ε * (c (obs 2) * δX w t)) =
          ε * c (obs 2) * ∑ t, phaseK M₁ (obs 0) t * ∑ w, δX w t by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro w _; ring, hdo]
        ring
    have := hstep p.1 p.2 obs
    rw [hzero] at this
    exact (mul_eq_zero.mp this).resolve_left hε.ne'
  · obtain ⟨t, ht⟩ := hne
    refine ⟨phasePt (phaseBase D 0) t s₀, fun h0 => ?_⟩
    have := hstep {2} {0, 1} (phasePt (phaseBase D 0) t s₀)
    rw [h0, mul_zero, phase_target_reduced, phase_target_reduced, phasePt_one, phasePt_two] at this
    simp_rw [hA', Finset.sum_add_distrib, hc0, one_mul] at this
    rw [← Finset.mul_sum] at this
    have h2 : ε * ∑ w, δX w t = 0 := by linarith
    exact ht ((mul_eq_zero.mp h2).resolve_left hε.ne')

end PhaseRederive

/-! ## Part F: a graphical sufficient condition for block-linear form (any graph) -/

section CFactorForm

variable {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}

/-- No latent confounder between `A` and `B`. -/
def NoCrossConf (G : SemiMarkovianGraph V U) (A B : Finset V) : Prop :=
  ∀ u : U, ¬ ((∃ a ∈ A, G.uHasChild u a) ∧ (∃ b ∈ B, G.uHasChild u b))

/-- The part of the block set `C₀` that survives in a query intervening on `Y`. -/
def visPart (C₀ Y : Finset V) : Finset V := C₀ ∩ (Finset.univ \ Y)

/-- The cofactor set of a query intervening on `Y`: `(V \ Y) \ (C₀ \ Y)`. -/
def cofSet (C₀ Y : Finset V) : Finset V := (Finset.univ \ Y) \ visPart C₀ Y

/-- **Graphical block-linearity condition.**  A query intervening on `Y` is *block-linear in `C₀`*
if the surviving part `C₀ \ Y` is ancestral in `G[C₀]` and shares no latent confounder with the
rest of `V \ Y`.  (E.g. `C₀` a c-component and `Y` disjoint from it, or `Y ⊇ C₀`.) -/
def BlockLinear (G : SemiMarkovianGraph V U) (C₀ Y : Finset V) : Prop :=
  G.IsAncestralIn (visPart C₀ Y) C₀ ∧ NoCrossConf G (visPart C₀ Y) (cofSet C₀ Y)

/-- **Factorisation.** Under `BlockLinear`, `Q[V \ Y] = Q[cofactor] · ∑_{C₀ ∩ Y} Q[C₀]`
(c-component factorisation + ancestral marginalisation). -/
theorem Q_eq_cofactor_mul {C₀ : Finset V} (M : CausalModel G D) (hBL : BlockLinear G C₀ Y)
    (o : ObsAssign D) :
    M.Q (Finset.univ \ Y) o =
      M.Q (cofSet C₀ Y) o * CausalModel.sumOver (C₀ \ visPart C₀ Y) (M.Q C₀) o := by
  have hsub : visPart C₀ Y ⊆ Finset.univ \ Y := Finset.inter_subset_right
  have hU : visPart C₀ Y ∪ cofSet C₀ Y = Finset.univ \ Y := Finset.union_sdiff_of_subset hsub
  have hdisj : Disjoint (visPart C₀ Y) (cofSet C₀ Y) :=
    (Finset.disjoint_sdiff : Disjoint (visPart C₀ Y) ((Finset.univ \ Y) \ visPart C₀ Y))
  rw [← hU, M.Q_union_of_no_cross_confounder hdisj hBL.2 o, CausalModel.Q_marginal_ancestral M hBL.1 o]
  ring

/-- The coefficient of `Q[C₀](o'')` in the query `Q(X,Y)(obs)`, given the cofactor table `F`. -/
noncomputable def cfCoef (F : ObsAssign D → ℝ) (C₀ X Y : Finset V) (obs o'' : ObsAssign D) : ℝ :=
  ∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign D => AgreeOn (X ∪ Y) o' obs),
    if AgreeOn (Finset.univ \ (C₀ \ visPart C₀ Y)) o'' o' then F o' else 0

/-- **Block-linear form of a query.**  Under `BlockLinear`, the query is a linear function of the
block `Q[C₀]` whose coefficients only involve the cofactor `Q[cofSet C₀ Y]`. -/
theorem QXY_eq_cfCoef {C₀ : Finset V} (M : CausalModel G D) (hBL : BlockLinear G C₀ Y)
    (obs : ObsAssign D) :
    M.QXY X Y obs = ∑ o'', cfCoef (M.Q (cofSet C₀ Y)) C₀ X Y obs o'' * M.Q C₀ o'' := by
  unfold CausalModel.QXY cfCoef
  simp_rw [Q_eq_cofactor_mul M hBL, CausalModel.sumOver]
  simp only [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul, ite_mul, mul_ite, zero_mul,
    mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  split_ifs <;> simp

/-- **Block-linear iff (any graph).**  Suppose every input and the target are block-linear in
`C₀` and the cofactors are input-determined.  Let `T` be any *structural* constraint satisfied by
every block difference of agreeing positive models (e.g. normalisation / locality of `Q[C₀]`; take
`T := fun _ => True` if none is needed), and suppose every block direction in `T ∩ ker(inputs)` is
realisable.  Then pinned at `M₁` iff `T ∩ ker(input coefficient maps) ⊆ ker(target coefficient map)`.
(Without `T`, realisability typically fails for directions violating normalisation.) -/
theorem pinned_iff_cfactor (C₀ : Finset V) {M₁ : CausalModel G D} (hpos₁ : M₁.IsPositive)
    (hBL : ∀ p ∈ 𝒟, BlockLinear G C₀ p.2) (hBLt : BlockLinear G C₀ Y)
    (hcof : ∀ p ∈ 𝒟, InputDetermined G D 𝒟 (fun M => M.Q (cofSet C₀ p.2)))
    (hcofT : InputDetermined G D 𝒟 (fun M => M.Q (cofSet C₀ Y)))
    (T : (ObsAssign D → ℝ) → Prop)
    (hT : ∀ M₂ : CausalModel G D, M₂.IsPositive → AgreeInputs 𝒟 M₁ M₂ → T (M₂.Q C₀ - M₁.Q C₀))
    (hreal : ∀ δ : ObsAssign D → ℝ, T δ →
      (∀ p ∈ 𝒟, ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet C₀ p.2)) C₀ p.1 p.2 obs o'' * δ o'' = 0) →
      ∃ M₂ : CausalModel G D, M₂.IsPositive ∧ AgreeInputs 𝒟 M₁ M₂ ∧ ∃ ε : ℝ, ε ≠ 0 ∧
        ∀ obs, M₂.QXY X Y obs - M₁.QXY X Y obs =
          ε * ∑ o'', cfCoef (M₁.Q (cofSet C₀ Y)) C₀ X Y obs o'' * δ o'') :
    PinnedAt G D 𝒟 X Y M₁ ↔ ∀ δ : ObsAssign D → ℝ, T δ →
      (∀ p ∈ 𝒟, ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet C₀ p.2)) C₀ p.1 p.2 obs o'' * δ o'' = 0) →
      ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet C₀ Y)) C₀ X Y obs o'' * δ o'' = 0 := by
  have key := pinned_iff_of_fibre (𝒟 := 𝒟) (X := X) (Y := Y) (M₁ := M₁) (fun M => M.Q C₀)
    (fun δ => T δ ∧ ∀ p ∈ 𝒟, ∀ obs,
      ∑ o'', cfCoef (M₁.Q (cofSet C₀ p.2)) C₀ p.1 p.2 obs o'' * δ o'' = 0)
    (fun δ obs => ∑ o'', cfCoef (M₁.Q (cofSet C₀ Y)) C₀ X Y obs o'' * δ o'')
    (fun M₂ hpos₂ hag => ⟨⟨hT M₂ hpos₂ hag, fun p hp obs => ?_⟩, fun obs => ?_⟩)
    (fun δ ⟨hTδ, hδ⟩ => hreal δ hTδ hδ)
  · rw [key]
    exact ⟨fun H δ hTδ hδ => H δ ⟨hTδ, hδ⟩, fun H δ ⟨hTδ, hδ⟩ => H δ hTδ hδ⟩
  · have hF := hcof p hp M₁ M₂ hpos₁ hpos₂ hag
    have e1 := QXY_eq_cfCoef (X := p.1) M₁ (hBL p hp) obs
    have e2 := QXY_eq_cfCoef (X := p.1) M₂ (hBL p hp) obs
    simp only at hF
    rw [hF] at e1 ⊢
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [← e1, ← e2, hag p hp obs, sub_self]
  · have hF := hcofT M₁ M₂ hpos₁ hpos₂ hag
    have e1 := QXY_eq_cfCoef (X := X) M₁ hBLt obs
    have e2 := QXY_eq_cfCoef (X := X) M₂ hBLt obs
    simp only at hF
    rw [hF] at e1 ⊢
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [← e1, ← e2]

/-- **Block-linear sufficient condition (any graph, no realisability needed).**  If at `M₁` every
block direction killed by all input coefficient maps is killed by the target coefficient map,
the target is pinned. -/
theorem pinned_of_cfactor (C₀ : Finset V) {M₁ : CausalModel G D} (hpos₁ : M₁.IsPositive)
    (hBL : ∀ p ∈ 𝒟, BlockLinear G C₀ p.2) (hBLt : BlockLinear G C₀ Y)
    (hcof : ∀ p ∈ 𝒟, InputDetermined G D 𝒟 (fun M => M.Q (cofSet C₀ p.2)))
    (hcofT : InputDetermined G D 𝒟 (fun M => M.Q (cofSet C₀ Y)))
    (hker : ∀ δ : ObsAssign D → ℝ,
      (∀ p ∈ 𝒟, ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet C₀ p.2)) C₀ p.1 p.2 obs o'' * δ o'' = 0) →
      ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet C₀ Y)) C₀ X Y obs o'' * δ o'' = 0) :
    PinnedAt G D 𝒟 X Y M₁ := by
  intro M₂ hpos₂ hag obs
  have hFt := hcofT M₁ M₂ hpos₁ hpos₂ hag
  simp only at hFt
  have hd := hker (fun o => M₂.Q C₀ o - M₁.Q C₀ o) (fun p hp o => by
    have hF := hcof p hp M₁ M₂ hpos₁ hpos₂ hag
    simp only at hF
    have e1 := QXY_eq_cfCoef (X := p.1) M₁ (hBL p hp) o
    have e2 := QXY_eq_cfCoef (X := p.1) M₂ (hBL p hp) o
    rw [hF] at e1 ⊢
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← e1, ← e2, hag p hp o, sub_self]) obs
  have e1 := QXY_eq_cfCoef (X := X) M₁ hBLt obs
  have e2 := QXY_eq_cfCoef (X := X) M₂ hBLt obs
  rw [hFt] at e1
  simp only [mul_sub, Finset.sum_sub_distrib] at hd
  rw [e1, e2]
  rw [hFt] at hd
  linarith

/-- `BlockLinear` instances on `phaseGraph` with block `C₀ = {W, S}`: the queries intervening on
`∅` (`P(T,S)`, `P(W,S)`, `P(W,T)`), on `{W}` (`P_W(S)`) and on `{W,T}` (the target `Q[{S}]`). -/
lemma phase_blockLinear :
    BlockLinear phaseGraph ({0, 2} : Finset (Fin 3)) ∅ ∧
    BlockLinear phaseGraph ({0, 2} : Finset (Fin 3)) {0} ∧
    BlockLinear phaseGraph ({0, 2} : Finset (Fin 3)) {0, 1} := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [visPart, cofSet, NoCrossConf, SemiMarkovianGraph.IsAncestralIn] <;> decide

end CFactorForm

section ColliderPart

variable {D : ObsDomain (Fin 3)}

/-! ## Part G: the collider `W → S ← T` -/

section Collider

/-- The collider `0 = W → 2 = S ← 1 = T`, no latent confounders. -/
def colliderGraph : SemiMarkovianGraph (Fin 3) Empty where
  dir x y := (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2)
  decDir x y := inferInstanceAs (Decidable ((x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2)))
  uChild₁ e := e.elim
  uChild₂ e := e.elim
  uChild_ne e := e.elim
  acyclic v h := by
    have hlt : ∀ a b : Fin 3,
        Relation.TransGen (fun x y : Fin 3 => (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2)) a b →
          a.val < b.val := by
      intro a b hab
      induction hab with
      | single h1 => rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ h2 ih => rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact lt_irrefl v.val (hlt v v h)

/-- Inputs `{P(S), P_{W,T}(S)}`. -/
def colliderInputs : Finset (Finset (Fin 3) × Finset (Fin 3)) := {({2}, ∅), ({2}, {0, 1})}

/-- `Q(s | w, t) = Q[{S}](w, t, s)` (the interventional input `P_{W,T}(S)`). -/
noncomputable def colK (M : CausalModel colliderGraph D) (w : D.Dom 0) (t : D.Dom 1)
    (s : D.Dom 2) : ℝ :=
  M.Q ({2} : Finset (Fin 3)) (phasePt w t s)

/-- `P(W = w)`. -/
noncomputable def colPW (M : CausalModel colliderGraph D) (w : D.Dom 0) : ℝ :=
  M.Q ({0} : Finset (Fin 3)) (phasePt w (phaseBase D 1) (phaseBase D 2))

/-- `P(T = t)`. -/
noncomputable def colPT (M : CausalModel colliderGraph D) (t : D.Dom 1) : ℝ :=
  M.Q ({1} : Finset (Fin 3)) (phasePt (phaseBase D 0) t (phaseBase D 2))

lemma col_noconf (A B : Finset (Fin 3)) :
    ∀ u : Empty, ¬ ((∃ a ∈ A, colliderGraph.uHasChild u a) ∧ (∃ b ∈ B, colliderGraph.uHasChild u b)) :=
  fun u => u.elim

lemma col_Q2_eq (M : CausalModel colliderGraph D) (o : ObsAssign D) :
    M.Q ({2} : Finset (Fin 3)) o = colK M (o 0) (o 1) (o 2) := by
  unfold colK
  apply M.Q_depends_on_set_and_pa
  · intro v hv; rw [Finset.mem_singleton.mp hv, phasePt_two]
  · intro v hv w hw
    rw [Finset.mem_singleton.mp hv] at hw
    rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rw [phasePt_zero]
    · rw [phasePt_one]

lemma col_Q0_eq (M : CausalModel colliderGraph D) (o : ObsAssign D) :
    M.Q ({0} : Finset (Fin 3)) o = colPW M (o 0) := by
  unfold colPW
  apply M.Q_depends_on_set_and_pa
  · intro v hv; rw [Finset.mem_singleton.mp hv, phasePt_zero]
  · intro v hv w hw
    rw [Finset.mem_singleton.mp hv] at hw
    exfalso; rcases hw with ⟨-, h⟩ | ⟨-, h⟩ <;> exact absurd h (by decide)

lemma col_Q1_eq (M : CausalModel colliderGraph D) (o : ObsAssign D) :
    M.Q ({1} : Finset (Fin 3)) o = colPT M (o 1) := by
  unfold colPT
  apply M.Q_depends_on_set_and_pa
  · intro v hv; rw [Finset.mem_singleton.mp hv, phasePt_one]
  · intro v hv w hw
    rw [Finset.mem_singleton.mp hv] at hw
    exfalso; rcases hw with ⟨-, h⟩ | ⟨-, h⟩ <;> exact absurd h (by decide)

/-- Factorisation `P(w, t, s) = P(w) P(t) Q(s | w, t)`. -/
lemma col_Quniv (M : CausalModel colliderGraph D) (o : ObsAssign D) :
    M.Q Finset.univ o = colPW M (o 0) * colPT M (o 1) * colK M (o 0) (o 1) (o 2) := by
  have h1 : (Finset.univ : Finset (Fin 3)) = ({0} ∪ {1}) ∪ {2} := by decide
  rw [h1, M.Q_union_of_no_cross_confounder (by decide) (col_noconf _ _) o,
    M.Q_union_of_no_cross_confounder (by decide) (col_noconf _ _) o, col_Q0_eq, col_Q1_eq, col_Q2_eq]

lemma col_sum_K (M : CausalModel colliderGraph D) (w : D.Dom 0) (t : D.Dom 1) :
    ∑ s, colK M w t s = 1 := by
  have hs := M.sum_Q_sink (C := ({2} : Finset (Fin 3))) (w := 2) (by decide)
    (fun c hc => by
      have := Finset.mem_singleton.mp hc; subst this
      simp [colliderGraph]) (phasePt w t (phaseBase D 2))
  rw [show ({2} : Finset (Fin 3)).erase 2 = ∅ from by decide, M.Q_empty] at hs
  simpa [colK, phasePt] using hs

lemma col_sum_PW (M : CausalModel colliderGraph D) : ∑ w, colPW M w = 1 := by
  have hs := M.sum_Q_sink (C := ({0} : Finset (Fin 3))) (w := 0) (by decide)
    (fun c hc => by
      have := Finset.mem_singleton.mp hc; subst this
      simp [colliderGraph]) (phasePt (phaseBase D 0) (phaseBase D 1) (phaseBase D 2))
  rw [show ({0} : Finset (Fin 3)).erase 0 = ∅ from by decide, M.Q_empty] at hs
  simp_rw [col_Q0_eq, Function.update_self] at hs
  exact hs

lemma col_sum_PT (M : CausalModel colliderGraph D) : ∑ t, colPT M t = 1 := by
  have hs := M.sum_Q_sink (C := ({1} : Finset (Fin 3))) (w := 1) (by decide)
    (fun c hc => by
      have := Finset.mem_singleton.mp hc; subst this
      simp [colliderGraph]) (phasePt (phaseBase D 0) (phaseBase D 1) (phaseBase D 2))
  rw [show ({1} : Finset (Fin 3)).erase 1 = ∅ from by decide, M.Q_empty] at hs
  simp_rw [col_Q1_eq, Function.update_self] at hs
  exact hs

/-- Reduced form of `P(S)`: `P(s) = ∑_{w,t} P(w) P(t) Q(s | w, t)`. -/
lemma col_PS (M : CausalModel colliderGraph D) (o : ObsAssign D) :
    M.QXY ({2} : Finset (Fin 3)) ∅ o =
      ∑ w, ∑ t, colPW M w * colPT M t * colK M w t (o 2) := by
  rw [M.QXY_eq_sumOver]
  have hset : Finset.univ \ (({2} : Finset (Fin 3)) ∪ ∅) = insert 0 (insert 1 ∅) := by decide
  rw [hset, Finset.sdiff_empty, CausalModel.sumOver_insert (by decide),
    CausalModel.sumOver_insert (by decide), CausalModel.sumOver_empty]
  simp only [col_Quniv, Function.update_self, Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide),
    Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide), Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide),
    Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide), Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide),
    Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide), ne_eq]
  rw [Finset.sum_comm]

/-- `P_{W,T}(S) = Q(s | w, t)`. -/
lemma col_PdoS (M : CausalModel colliderGraph D) (o : ObsAssign D) :
    M.QXY ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) o = colK M (o 0) (o 1) (o 2) := by
  have hcompl : ({0, 1} : Finset (Fin 3)) = Finset.univ \ ({2} : Finset (Fin 3)) := by decide
  rw [hcompl, M.QXY_eq_Q_of_compl, col_Q2_eq]

/-- `P(W = w)` as a query. -/
lemma col_PW (M : CausalModel colliderGraph D) (o : ObsAssign D) :
    M.QXY ({0} : Finset (Fin 3)) ∅ o = colPW M (o 0) := by
  rw [M.QXY_eq_sumOver]
  have hset : Finset.univ \ (({0} : Finset (Fin 3)) ∪ ∅) = insert 1 (insert 2 ∅) := by decide
  rw [hset, Finset.sdiff_empty, CausalModel.sumOver_insert (by decide),
    CausalModel.sumOver_insert (by decide), CausalModel.sumOver_empty]
  simp only [col_Quniv, Function.update_self, Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide),
    Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide), Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide),
    Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide), Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide),
    Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide), ne_eq]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, col_sum_K, mul_one]
  rw [← Finset.mul_sum, col_sum_PT, mul_one]

/-- `P(W = w, T = t)` as a query. -/
lemma col_PWT (M : CausalModel colliderGraph D) (o : ObsAssign D) :
    M.QXY ({0, 1} : Finset (Fin 3)) ∅ o = colPW M (o 0) * colPT M (o 1) := by
  rw [M.QXY_eq_sumOver]
  have hset : Finset.univ \ (({0, 1} : Finset (Fin 3)) ∪ ∅) = insert 2 ∅ := by decide
  rw [hset, Finset.sdiff_empty, CausalModel.sumOver_insert (by decide), CausalModel.sumOver_empty]
  simp only [col_Quniv, Function.update_self, Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide),
    Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide), Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide),
    Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide), Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide),
    Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide), ne_eq]
  rw [← Finset.mul_sum, col_sum_K, mul_one]

/-- Agreement on `P_{W,T}(S)` forces equal `Q(s | w, t)`. -/
lemma col_K_of_agree {M₁ M₂ : CausalModel colliderGraph D}
    (h : ∀ o, M₁.QXY ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) o =
      M₂.QXY ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) o) :
    ∀ w t s, colK M₂ w t s = colK M₁ w t s := by
  intro w t s
  have := h (phasePt w t s)
  rw [col_PdoS, col_PdoS, phasePt_zero, phasePt_one, phasePt_two] at this
  exact this.symm

/-- **Bilinear ("pencil") criterion for the collider, any domain sizes.**  Let `q = P₁(T)`.
Suppose that for every positive normalised `p'` the linear map
`(a, y) ↦ (∑_{w,t} Q(s|w,t) (a_w q_t + p'_w y_t))_s` is injective on `{∑ a = 0}`.
Then every positive model agreeing with `M₁` on `{P(S), P_{W,T}(S)}` has the same `P(W)` and
`P(T)`.  (Two solutions differ by `p₂ q₂ᵀ - p₁ q₁ᵀ = (p₂ - p₁) q₁ᵀ + p₂ (q₂ - q₁)ᵀ`.) -/
theorem collider_unique_of_pencil {M₁ : CausalModel colliderGraph D}
    (hpen : ∀ p' : D.Dom 0 → ℝ, (∀ w, 0 < p' w) → ∑ w, p' w = 1 →
      ∀ (a : D.Dom 0 → ℝ) (y : D.Dom 1 → ℝ), ∑ w, a w = 0 →
      (∀ s, ∑ w, ∑ t, colK M₁ w t s * (a w * colPT M₁ t + p' w * y t) = 0) → a = 0 ∧ y = 0)
    {M₂ : CausalModel colliderGraph D} (hpos₂ : M₂.IsPositive)
    (hag : ∀ p ∈ colliderInputs, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs) :
    (∀ w, colPW M₂ w = colPW M₁ w) ∧ ∀ t, colPT M₂ t = colPT M₁ t := by
  have hdo : ∀ o, M₁.QXY ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) o =
      M₂.QXY ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) o :=
    hag (({2} : Finset (Fin 3)), ({0, 1} : Finset (Fin 3))) (by simp [colliderInputs])
  have hPS : ∀ o, M₁.QXY ({2} : Finset (Fin 3)) ∅ o = M₂.QXY ({2} : Finset (Fin 3)) ∅ o :=
    hag (({2} : Finset (Fin 3)), (∅ : Finset (Fin 3))) (by simp [colliderInputs])
  have hK := col_K_of_agree hdo
  set a : D.Dom 0 → ℝ := fun w => colPW M₂ w - colPW M₁ w with ha
  set y : D.Dom 1 → ℝ := fun t => colPT M₂ t - colPT M₁ t with hy
  have hsa : ∑ w, a w = 0 := by
    simp only [ha, Finset.sum_sub_distrib, col_sum_PW, sub_self]
  have heq : ∀ s, ∑ w, ∑ t, colK M₁ w t s * (a w * colPT M₁ t + colPW M₂ w * y t) = 0 := by
    intro s
    have h1 := hPS (phasePt (phaseBase D 0) (phaseBase D 1) s)
    rw [col_PS, col_PS, phasePt_two] at h1
    simp_rw [hK] at h1
    have h2 : ∀ w t, colK M₁ w t s * (a w * colPT M₁ t + colPW M₂ w * y t) =
        colPW M₂ w * colPT M₂ t * colK M₁ w t s - colPW M₁ w * colPT M₁ t * colK M₁ w t s := by
      intro w t; simp only [ha, hy]; ring
    simp_rw [h2, Finset.sum_sub_distrib]
    rw [h1, sub_self]
  obtain ⟨h0a, h0y⟩ := hpen (colPW M₂) (fun w => M₂.Q_pos_of_isPositive hpos₂ _ _) (col_sum_PW M₂)
    a y hsa heq
  refine ⟨fun w => ?_, fun t => ?_⟩
  · have := congrFun h0a w; simp only [ha, Pi.zero_apply] at this; linarith
  · have := congrFun h0y t; simp only [hy, Pi.zero_apply] at this; linarith

/-- **Collider pinning (pencil criterion)**: the target `P(W)` is pinned. -/
theorem collider_pinned_PW_of_pencil {M₁ : CausalModel colliderGraph D}
    (hpen : ∀ p' : D.Dom 0 → ℝ, (∀ w, 0 < p' w) → ∑ w, p' w = 1 →
      ∀ (a : D.Dom 0 → ℝ) (y : D.Dom 1 → ℝ), ∑ w, a w = 0 →
      (∀ s, ∑ w, ∑ t, colK M₁ w t s * (a w * colPT M₁ t + p' w * y t) = 0) → a = 0 ∧ y = 0) :
    PinnedAt colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ M₁ := by
  intro M₂ hpos₂ hag obs
  rw [col_PW, col_PW, (collider_unique_of_pencil hpen hpos₂ hag).1]

/-- **Collider pinning (pencil criterion)**: the target `P(W, T)` is pinned. -/
theorem collider_pinned_PWT_of_pencil {M₁ : CausalModel colliderGraph D}
    (hpen : ∀ p' : D.Dom 0 → ℝ, (∀ w, 0 < p' w) → ∑ w, p' w = 1 →
      ∀ (a : D.Dom 0 → ℝ) (y : D.Dom 1 → ℝ), ∑ w, a w = 0 →
      (∀ s, ∑ w, ∑ t, colK M₁ w t s * (a w * colPT M₁ t + p' w * y t) = 0) → a = 0 ∧ y = 0) :
    PinnedAt colliderGraph D colliderInputs ({0, 1} : Finset (Fin 3)) ∅ M₁ := by
  intro M₂ hpos₂ hag obs
  obtain ⟨h1, h2⟩ := collider_unique_of_pencil hpen hpos₂ hag
  rw [col_PWT, col_PWT, h1, h2]

/-- **Lifting ⟹ pencil.**  If the `|S| × (|W|·|T|)` matrix `Q(s | w, t)` is injective (full column
rank, possible only when `|S| ≥ |W|·|T|`, see `collider_lift_card`), the pencil hypothesis holds. -/
theorem collider_pencil_of_lift {M₁ : CausalModel colliderGraph D}
    (hlift : ∀ x : D.Dom 0 → D.Dom 1 → ℝ, (∀ s, ∑ w, ∑ t, colK M₁ w t s * x w t = 0) → x = 0) :
    ∀ p' : D.Dom 0 → ℝ, (∀ w, 0 < p' w) → ∑ w, p' w = 1 →
      ∀ (a : D.Dom 0 → ℝ) (y : D.Dom 1 → ℝ), ∑ w, a w = 0 →
      (∀ s, ∑ w, ∑ t, colK M₁ w t s * (a w * colPT M₁ t + p' w * y t) = 0) → a = 0 ∧ y = 0 := by
  intro p' hp' hs' a y hsa heq
  have hx := hlift (fun w t => a w * colPT M₁ t + p' w * y t) heq
  have hx' : ∀ w t, a w * colPT M₁ t + p' w * y t = 0 := fun w t => congrFun (congrFun hx w) t
  have hrow : ∀ w, a w + p' w * ∑ t, y t = 0 := by
    intro w
    have : ∑ t, (a w * colPT M₁ t + p' w * y t) = 0 := Finset.sum_eq_zero (fun t _ => hx' w t)
    rwa [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, col_sum_PT, mul_one] at this
  have hsy : ∑ t, y t = 0 := by
    have : ∑ w, (a w + p' w * ∑ t, y t) = 0 := Finset.sum_eq_zero (fun w _ => hrow w)
    rwa [Finset.sum_add_distrib, hsa, zero_add, ← Finset.sum_mul, hs', one_mul] at this
  have ha0 : a = 0 := by
    funext w; have := hrow w; rw [hsy, mul_zero, add_zero] at this; exact this
  refine ⟨ha0, ?_⟩
  funext t
  obtain ⟨w⟩ : Nonempty (D.Dom 0) := inferInstance
  have := hx' w t
  rw [ha0, Pi.zero_apply, zero_mul, zero_add] at this
  exact (mul_eq_zero.mp this).resolve_left (ne_of_gt (hp' w))

/-- Lifting needs `|W|·|T| ≤ |S|`: otherwise `Q(s | w, t)` has a nonzero kernel vector. -/
theorem collider_lift_card {M₁ : CausalModel colliderGraph D}
    (hlift : ∀ x : D.Dom 0 → D.Dom 1 → ℝ, (∀ s, ∑ w, ∑ t, colK M₁ w t s * x w t = 0) → x = 0) :
    Fintype.card (D.Dom 0) * Fintype.card (D.Dom 1) ≤ Fintype.card (D.Dom 2) := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_kernel
    (fun (s : D.Dom 2) (k : D.Dom 0 × D.Dom 1) => colK M₁ k.1 k.2 s)
    (by rw [Fintype.card_prod]; exact hlt)
  apply hx0
  have := hlift (fun w t => x (w, t)) (fun s => by
    rw [← hx s, Fintype.sum_prod_type])
  funext k
  exact congrFun (congrFun this k.1) k.2

/-- Parameters of a collider model: `P(w)`, `P(t)`, `Q(s | w, t)`, all strictly positive. -/
structure ColParams (D : ObsDomain (Fin 3)) where
  pW : D.Dom 0 → ℝ
  pT : D.Dom 1 → ℝ
  pS : D.Dom 2 → D.Dom 0 → D.Dom 1 → ℝ
  pW_pos : ∀ w, 0 < pW w
  pW_sum : ∑ w, pW w = 1
  pT_pos : ∀ t, 0 < pT t
  pT_sum : ∑ t, pT t = 1
  pS_pos : ∀ s w t, 0 < pS s w t
  pS_sum : ∀ w t, ∑ s, pS s w t = 1

namespace ColParams

variable (θ : ColParams D)

/-- The collider model of `θ` (no latents). -/
noncomputable def model : CausalModel colliderGraph D where
  DomU := fun e => e.elim
  finU := fun e => e.elim
  decU := fun e => e.elim
  nonemptyU := fun e => e.elim
  pU := fun e => e.elim
  pU_nonneg := fun e => e.elim
  pU_sum_one := fun e => e.elim
  pV := fun v obs _ =>
    match v with
    | ⟨0, _⟩ => θ.pW (obs 0)
    | ⟨1, _⟩ => θ.pT (obs 1)
    | ⟨2, _⟩ => θ.pS (obs 2) (obs 0) (obs 1)
  pV_nonneg := fun v obs _ => by
    fin_cases v
    · exact le_of_lt (θ.pW_pos _)
    · exact le_of_lt (θ.pT_pos _)
    · exact le_of_lt (θ.pS_pos _ _ _)
  pV_local := fun v o₁ o₂ _ _ hv hdir _ => by
    fin_cases v
    · have hv' : o₁ 0 = o₂ 0 := hv
      dsimp only; rw [hv']
    · have hv' : o₁ 1 = o₂ 1 := hv
      dsimp only; rw [hv']
    · have hv' : o₁ 2 = o₂ 2 := hv
      have h0 := hdir 0 (by simp [colliderGraph])
      have h1 := hdir 1 (by simp [colliderGraph])
      dsimp only; rw [hv', h0, h1]
  pV_sum_one := fun v obs _ => by
    fin_cases v
    · rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl]
      simp only [Function.update_self]
      exact θ.pW_sum
    · rw [show (⟨1, by omega⟩ : Fin 3) = 1 from rfl]
      simp only [Function.update_self]
      exact θ.pT_sum
    · rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]
      simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
      exact θ.pS_sum _ _

lemma model_Q (S : Finset (Fin 3)) (o : ObsAssign D) :
    θ.model.Q S o = ∏ v ∈ S, θ.model.pV v o (fun e => e.elim) := by
  unfold CausalModel.Q
  rw [Fintype.sum_unique]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  congr 1

lemma colK_model (w : D.Dom 0) (t : D.Dom 1) (s : D.Dom 2) : colK θ.model w t s = θ.pS s w t := by
  unfold colK; rw [model_Q, Finset.prod_singleton]
  show θ.pS (phasePt w t s 2) (phasePt w t s 0) (phasePt w t s 1) = _
  simp

lemma colPW_model (w : D.Dom 0) : colPW θ.model w = θ.pW w := by
  unfold colPW; rw [model_Q, Finset.prod_singleton]
  show θ.pW (phasePt w (phaseBase D 1) (phaseBase D 2) 0) = _
  simp

lemma colPT_model (t : D.Dom 1) : colPT θ.model t = θ.pT t := by
  unfold colPT; rw [model_Q, Finset.prod_singleton]
  show θ.pT (phasePt (phaseBase D 0) t (phaseBase D 2) 1) = _
  simp

lemma model_isPositive : θ.model.IsPositive := by
  intro o
  unfold CausalModel.Pobs
  rw [col_Quniv, colPW_model, colPT_model, colK_model]
  exact mul_pos (mul_pos (θ.pW_pos _) (θ.pT_pos _)) (θ.pS_pos _ _ _)

end ColParams

/-- `Q₄(i, j) = (1 + 3 [i = j]) / 7` (a positive stochastic `4 × 4` matrix with inverse
`(7 [i = j] - 1) / 3`). -/
noncomputable def K4 (i j : Fin 4) : ℝ := (1 + 3 * (if i = j then 1 else 0)) / 7

lemma K4_pos (i j : Fin 4) : 0 < K4 i j := by unfold K4; split_ifs <;> norm_num

lemma K4_sum (j : Fin 4) : ∑ i, K4 i j = 1 := by
  fin_cases j <;> simp [K4, Fin.sum_univ_four] <;> norm_num

lemma K4_inj (x : Fin 4 → ℝ) (h : ∀ i, ∑ j, K4 i j * x j = 0) : x = 0 := by
  have e : ∀ i, ∑ j, K4 i j * x j = 0 := h
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  simp [K4, Fin.sum_univ_four] at e0 e1 e2 e3
  funext j
  fin_cases j <;> simp <;> linarith

/-- **Non-vacuity of the lifting criterion at `(|W|,|T|,|S|) = (2,2,4)`.**  On every domain of these
sizes there is a positive collider model at which `Q(s | w, t)` is injective; hence `P(W)` and
`P(W,T)` are pinned there (`collider_pinned_of_lift`; density of `det Q ≠ 0` is not formalised). -/
theorem collider_224_lift_witness (D : ObsDomain (Fin 3)) (hW : Fintype.card (D.Dom 0) = 2)
    (hT : Fintype.card (D.Dom 1) = 2) (hS : Fintype.card (D.Dom 2) = 4) :
    ∃ M₁ : CausalModel colliderGraph D, M₁.IsPositive ∧
      (∀ x : D.Dom 0 → D.Dom 1 → ℝ, (∀ s, ∑ w, ∑ t, colK M₁ w t s * x w t = 0) → x = 0) := by
  let eK : D.Dom 0 × D.Dom 1 ≃ Fin 4 :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, hW, hT])
  let eS : D.Dom 2 ≃ Fin 4 := Fintype.equivFinOfCardEq hS
  have hW' : (∑ _w : D.Dom 0, (1 / 2 : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, hW]; norm_num
  have hT' : (∑ _t : D.Dom 1, (1 / 2 : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, hT]; norm_num
  let θ : ColParams D :=
    { pW := fun _ => 1 / 2
      pT := fun _ => 1 / 2
      pS := fun s w t => K4 (eS s) (eK (w, t))
      pW_pos := fun _ => by norm_num
      pW_sum := hW'
      pT_pos := fun _ => by norm_num
      pT_sum := hT'
      pS_pos := fun _ _ _ => K4_pos _ _
      pS_sum := fun w t => (eS.sum_comp (fun i => K4 i (eK (w, t)))).trans (K4_sum _) }
  refine ⟨θ.model, θ.model_isPositive, fun x hx => ?_⟩
  simp_rw [θ.colK_model] at hx
  have hx' : ∀ i, ∑ j, K4 i j * x (eK.symm j).1 (eK.symm j).2 = 0 := by
    intro i
    have := hx (eS.symm i)
    simp only [θ, Equiv.apply_symm_apply] at this
    rw [← Fintype.sum_prod_type'] at this
    have h2 := Equiv.sum_comp eK.symm (fun k : D.Dom 0 × D.Dom 1 => K4 i (eK k) * x k.1 k.2)
    simp only [Equiv.apply_symm_apply] at h2
    rw [h2]; simpa using this
  have h0 := K4_inj _ hx'
  funext w t
  have := congrFun h0 (eK (w, t))
  simpa using this

lemma sum_sum_equiv {α β : Type} [Fintype α] [Fintype β] {m n : ℕ} (eα : α ≃ Fin m) (eβ : β ≃ Fin n)
    (F : Fin m → Fin n → ℝ) : ∑ a, ∑ b, F (eα a) (eβ b) = ∑ i, ∑ j, F i j := by
  rw [show (∑ a, ∑ b, F (eα a) (eβ b)) = ∑ a, ∑ j, F (eα a) j from
    Finset.sum_congr rfl (fun a _ => eβ.sum_comp (F (eα a)))]
  exact eα.sum_comp (fun i => ∑ j, F i j)

/-! ### `(2,2,3)`: an exact two-root witness (local but not global identifiability) -/

/-- `Q(s | w, t)` at `(2,2,3)` (found by `research/track3/criterion_lean/collider_witness223.py`). -/
noncomputable def Q3 : Fin 3 → Fin 2 → Fin 2 → ℝ :=
  ![![![1/6, 1/5], ![4/15, 1/7]], ![![5/12, 3/10], ![2/5, 5/7]], ![![5/12, 1/2], ![1/3, 1/7]]]

lemma Q3_pos : ∀ s w t, 0 < Q3 s w t := by
  intro s w t; fin_cases s <;> fin_cases w <;> fin_cases t <;> norm_num [Q3]

lemma Q3_sum : ∀ w t, ∑ s, Q3 s w t = 1 := by
  intro w t; fin_cases w <;> fin_cases t <;> norm_num [Q3, Fin.sum_univ_three]

/-- The two roots: `(P(W=0), P(T=0)) = (4/5, 3/5)` and `(13/17, 6/25)`. -/
noncomputable def c3p₁ : Fin 2 → ℝ := ![4/5, 1/5]
noncomputable def c3q₁ : Fin 2 → ℝ := ![3/5, 2/5]
noncomputable def c3p₂ : Fin 2 → ℝ := ![13/17, 4/17]
noncomputable def c3q₂ : Fin 2 → ℝ := ![6/25, 19/25]

lemma c3_PS_eq : ∀ s : Fin 3, ∑ i, ∑ j, c3p₁ i * c3q₁ j * Q3 s i j =
    ∑ i, ∑ j, c3p₂ i * c3q₂ j * Q3 s i j := by
  intro s; fin_cases s <;> norm_num [Fin.sum_univ_two, c3p₁, c3q₁, c3p₂, c3q₂, Q3]

/-- **The collider at `(2,2,3)` is NOT identifiable** (on every domain of these sizes): two positive
models with the same `P(S)` and `P_{W,T}(S)` but `P(W=w₀) = 4/5` vs `13/17`.  The Jacobian oracle
reports generic *local* identifiability here; the fibre has two points. -/
theorem collider_223_not_PGIdOn (D : ObsDomain (Fin 3)) (hW : Fintype.card (D.Dom 0) = 2)
    (hT : Fintype.card (D.Dom 1) = 2) (hS : Fintype.card (D.Dom 2) = 3) :
    ¬ PGIdentifiableOn colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ := by
  let eW := Fintype.equivFinOfCardEq hW
  let eT := Fintype.equivFinOfCardEq hT
  let eS := Fintype.equivFinOfCardEq hS
  let mk : ∀ (p q : Fin 2 → ℝ), (∀ i, 0 < p i) → (∑ i, p i = 1) → (∀ i, 0 < q i) →
      (∑ i, q i = 1) → ColParams D := fun p q hp hps hq hqs =>
    { pW := fun w => p (eW w)
      pT := fun t => q (eT t)
      pS := fun s w t => Q3 (eS s) (eW w) (eT t)
      pW_pos := fun _ => hp _
      pW_sum := (eW.sum_comp p).trans hps
      pT_pos := fun _ => hq _
      pT_sum := (eT.sum_comp q).trans hqs
      pS_pos := fun _ _ _ => Q3_pos _ _ _
      pS_sum := fun w t => (eS.sum_comp (fun i => Q3 i (eW w) (eT t))).trans (Q3_sum _ _) }
  let θ₁ := mk c3p₁ c3q₁ (by intro i; fin_cases i <;> norm_num [c3p₁])
    (by norm_num [Fin.sum_univ_two, c3p₁]) (by intro i; fin_cases i <;> norm_num [c3q₁])
    (by norm_num [Fin.sum_univ_two, c3q₁])
  let θ₂ := mk c3p₂ c3q₂ (by intro i; fin_cases i <;> norm_num [c3p₂])
    (by norm_num [Fin.sum_univ_two, c3p₂]) (by intro i; fin_cases i <;> norm_num [c3q₂])
    (by norm_num [Fin.sum_univ_two, c3q₂])
  intro hid
  have hagree : ∀ pr ∈ colliderInputs, ∀ obs, θ₁.model.QXY pr.1 pr.2 obs = θ₂.model.QXY pr.1 pr.2 obs := by
    intro pr hpr obs
    simp only [colliderInputs, Finset.mem_insert, Finset.mem_singleton] at hpr
    rcases hpr with rfl | rfl
    · rw [col_PS, col_PS]
      simp only [ColParams.colPW_model, ColParams.colPT_model, ColParams.colK_model, θ₁, θ₂, mk]
      rw [sum_sum_equiv eW eT (fun i j => c3p₁ i * c3q₁ j * Q3 (eS (obs 2)) i j),
        sum_sum_equiv eW eT (fun i j => c3p₂ i * c3q₂ j * Q3 (eS (obs 2)) i j)]
      exact c3_PS_eq _
    · rw [col_PdoS, col_PdoS, ColParams.colK_model, ColParams.colK_model]
  have h := hid θ₁.model θ₂.model θ₁.model_isPositive θ₂.model_isPositive hagree
    (phasePt (eW.symm 0) (phaseBase D 1) (phaseBase D 2))
  rw [col_PW, col_PW, ColParams.colPW_model, ColParams.colPW_model, phasePt_zero] at h
  simp only [θ₁, θ₂, mk, Equiv.apply_symm_apply, c3p₁, c3p₂] at h
  norm_num at h

/-! ### `(2,3,5)`: the pencil criterion certifies global identifiability where lifting cannot -/

/-- `Q(s | w, t)` at `(2,3,5)` (seed 3 of `research/track3/criterion_lean/pencil235_cert.py`). -/
noncomputable def K5 : Fin 5 → Fin 2 → Fin 3 → ℝ :=
  ![![![2/17, 1/4, 1/15], ![1/10, 4/15, 4/13]], ![![5/17, 1/5, 4/15], ![1/5, 2/15, 1/13]],
    ![![5/17, 1/4, 1/5], ![1/4, 2/15, 1/13]], ![![2/17, 1/20, 1/3], ![1/4, 2/15, 2/13]],
    ![![3/17, 1/4, 2/15], ![1/5, 1/3, 5/13]]]

lemma K5_pos : ∀ s w t, 0 < K5 s w t := by
  intro s w t; fin_cases s <;> fin_cases w <;> fin_cases t <;> norm_num [K5]

lemma K5_sum : ∀ w t, ∑ s, K5 s w t = 1 := by
  intro w t; fin_cases w <;> fin_cases t <;> norm_num [K5, Fin.sum_univ_five]

/-- Algebraic core of the `(2,3,5)` pencil witness: for every `b = p'(w₀) ∈ (0,1)` the `4 × 4`
system from four of the five `S`-rows has determinant
`(-47261 b² + 45401 b + 3575) / 29835000 > 0`; certificates are adjugate rows
(`research/track3/criterion_lean/gen_lean235.py`). -/
lemma pencil235_core (b c y0 y1 y2 : ℝ) (hP0 : 0 < b) (hP0' : b < 1)
    (E0 : 3*b*y0/170 - b*y1/60 - 47*b*y2/195 - 1061*c/13260 + y0/10 + 4*y1/15 + 4*y2/13 = 0)
    (E1 : 8*b*y0/85 + b*y1/15 + 37*b*y2/195 + 1162*c/9945 + y0/5 + 2*y1/15 + y2/13 = 0)
    (E2 : 3*b*y0/68 + 7*b*y1/60 + 8*b*y2/65 + 941*c/9945 + y0/4 + 2*y1/15 + y2/13 = 0)
    (E3 : -9*b*y0/68 - b*y1/12 + 7*b*y2/39 - 8*c/663 + y0/4 + 2*y1/15 + 2*y2/13 = 0) :
    c = 0 ∧ y0 = 0 ∧ y1 = 0 ∧ y2 = 0 := by
  have hd : -47261*b^2/29835000 + 45401*b/29835000 + 11/91800 ≠ 0 := by
    have : 0 < b * (1 - b) := mul_pos hP0 (by linarith)
    apply ne_of_gt; nlinarith
  have hz0 : (-47261*b^2/29835000 + 45401*b/29835000 + 11/91800) * c = 0 := by
    linear_combination (707*b^3/198900 - 44*b^2/248625 - 7*b/58500 - 1/1950) * E0 + (499*b^3/265200 - 3851*b^2/497250 + 50683*b/3978000 + 4/975) * E1 + (253*b^3/265200 - 13679*b^2/1989000 - 3797*b/3978000 - 4/975) * E2 + (8473*b^3/3978000 + 2341*b^2/663000 - 2207*b/234000 + 1/975) * E3
  have hz1 : (-47261*b^2/29835000 + 45401*b/29835000 + 11/91800) * y0 = 0 := by
    linear_combination (-707*b^2/596700 - 7253*b/2983500 - 2/8775) * E0 + (-499*b^2/795600 - 50279*b/3978000 - 19/33150) * E1 + (-253*b^2/795600 + 857*b/61200 + 19/33150) * E2 + (-8473*b^2/11934000 + 42241*b/11934000 + 4/8775) * E3
  have hz2 : (-47261*b^2/29835000 + 45401*b/29835000 + 11/91800) * y1 = 0 := by
    linear_combination (-707*b^2/596700 + 781*b/298350 + 239/198900) * E0 + (-499*b^2/795600 + 4393*b/298350 - 4073/795600) * E1 + (-253*b^2/795600 - 17*b/1080 + 5503/795600) * E2 + (-8473*b^2/11934000 + 10669*b/5967000 - 2627/795600) * E3
  have hz3 : (-47261*b^2/29835000 + 45401*b/29835000 + 11/91800) * y2 = 0 := by
    linear_combination (-707*b^2/596700 + 4411*b/1491750 - 1061/1491750) * E0 + (-499*b^2/795600 - 6727*b/5967000 + 4244/745875) * E1 + (-253*b^2/795600 + 1231*b/351000 - 43247/5967000) * E2 + (-8473*b^2/11934000 - 6013*b/1989000 + 17783/5967000) * E3
  exact ⟨(mul_eq_zero.mp hz0).resolve_left hd, (mul_eq_zero.mp hz1).resolve_left hd,
    (mul_eq_zero.mp hz2).resolve_left hd, (mul_eq_zero.mp hz3).resolve_left hd⟩

/-- **Global identifiability beyond lifting at `(|W|,|T|,|S|) = (2,3,5)`.**  On every domain of these
sizes there is a positive collider model at which `P(W)` and `P(W,T)` are pinned by
`{P(S), P_{W,T}(S)}` (via the pencil criterion), although the lifting criterion is impossible there
(`|W|·|T| = 6 > 5 = |S|`, so `P_{W,T}(S)` has a kernel).  Numerically the pencil criterion holds at
every random model at `(2,3,5)` and the fibre is a single point (`CONJECTURES.md`, C5). -/
theorem collider_235_pencil_witness (D : ObsDomain (Fin 3)) (hW : Fintype.card (D.Dom 0) = 2)
    (hT : Fintype.card (D.Dom 1) = 3) (hS : Fintype.card (D.Dom 2) = 5) :
    ∃ M₁ : CausalModel colliderGraph D, M₁.IsPositive ∧
      PinnedAt colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ M₁ ∧
      PinnedAt colliderGraph D colliderInputs ({0, 1} : Finset (Fin 3)) ∅ M₁ ∧
      ¬ (∀ x : D.Dom 0 → D.Dom 1 → ℝ, (∀ s, ∑ w, ∑ t, colK M₁ w t s * x w t = 0) → x = 0) := by
  let eW := Fintype.equivFinOfCardEq hW
  let eT := Fintype.equivFinOfCardEq hT
  let eS := Fintype.equivFinOfCardEq hS
  have hW' : (∑ _w : D.Dom 0, (1 / 2 : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, hW]; norm_num
  have hT' : (∑ _t : D.Dom 1, (1 / 3 : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, hT]; norm_num
  let θ : ColParams D :=
    { pW := fun _ => 1 / 2
      pT := fun _ => 1 / 3
      pS := fun s w t => K5 (eS s) (eW w) (eT t)
      pW_pos := fun _ => by norm_num
      pW_sum := hW'
      pT_pos := fun _ => by norm_num
      pT_sum := hT'
      pS_pos := fun _ _ _ => K5_pos _ _ _
      pS_sum := fun w t => (eS.sum_comp (fun i => K5 i (eW w) (eT t))).trans (K5_sum _ _) }
  have hsum2 : ∀ f : D.Dom 0 → ℝ, ∑ w, f w = f (eW.symm 0) + f (eW.symm 1) := by
    intro f; rw [← eW.symm.sum_comp f, Fin.sum_univ_two]
  have hpen : ∀ p' : D.Dom 0 → ℝ, (∀ w, 0 < p' w) → ∑ w, p' w = 1 →
      ∀ (a : D.Dom 0 → ℝ) (y : D.Dom 1 → ℝ), ∑ w, a w = 0 →
      (∀ s, ∑ w, ∑ t, colK θ.model w t s * (a w * colPT θ.model t + p' w * y t) = 0) →
        a = 0 ∧ y = 0 := by
    intro p' hp' hs' a y hsa heq
    have hE : ∀ r : Fin 5, ∑ i, ∑ j, K5 r i j * (a (eW.symm i) * (1 / 3) +
        p' (eW.symm i) * y (eT.symm j)) = 0 := by
      intro r
      have h := heq (eS.symm r)
      simp only [ColParams.colK_model, ColParams.colPT_model, θ, Equiv.apply_symm_apply] at h
      rw [← sum_sum_equiv eW eT (fun i j => K5 r i j * (a (eW.symm i) * (1 / 3) +
        p' (eW.symm i) * y (eT.symm j)))]
      simpa using h
    have hA1 : a (eW.symm 1) = -a (eW.symm 0) := by rw [hsum2] at hsa; linarith
    have hP1 : p' (eW.symm 1) = 1 - p' (eW.symm 0) := by rw [hsum2] at hs'; linarith
    have hP0' : p' (eW.symm 0) < 1 := by have := hp' (eW.symm 1); linarith
    have hE' : ∀ r : Fin 5, ∑ i, ∑ j, K5 r i j * (a (eW.symm i) * (1 / 3) +
        p' (eW.symm i) * y (eT.symm j)) = 0 := hE
    have F0 := hE' 0
    have F1 := hE' 1
    have F2 := hE' 2
    have F3 := hE' 3
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, hA1, hP1] at F0 F1 F2 F3
    norm_num [K5] at F0 F1 F2 F3
    obtain ⟨h0, hy0, hy1, hy2⟩ := pencil235_core (p' (eW.symm 0)) (a (eW.symm 0))
      (y (eT.symm 0)) (y (eT.symm 1)) (y (eT.symm 2)) (hp' _) hP0'
      (by linear_combination F0) (by linear_combination F1) (by linear_combination F2)
      (by linear_combination F3)
    have hy : ∀ j, y (eT.symm j) = 0 := by
      intro j; fin_cases j
      · exact hy0
      · exact hy1
      · exact hy2
    refine ⟨funext fun w => ?_, funext fun t => ?_⟩
    · rw [← eW.symm_apply_apply w]
      simp only [Pi.zero_apply]
      have : eW w = 0 ∨ eW w = 1 := by
        rcases Fin.exists_fin_two.mp ⟨eW w, rfl⟩ with h | h <;> simp [h]
      rcases this with h | h <;> rw [h]
      · exact h0
      · rw [hA1, h0, neg_zero]
    · rw [← eT.symm_apply_apply t]
      exact hy (eT t)
  refine ⟨θ.model, θ.model_isPositive, collider_pinned_PW_of_pencil hpen,
    collider_pinned_PWT_of_pencil hpen, fun hlift => ?_⟩
  have := collider_lift_card hlift
  rw [hW, hT, hS] at this
  omega

end Collider


end ColliderPart


/-- **Collider, lifting form (generic global identifiability whenever `|S| ≥ |W|·|T|`).**  If the
`|S| × (|W|·|T|)` matrix `P_{W,T}(S)` is injective at `M₁`, the targets `P(W)` and `P(W,T)` are
pinned.  At `(2,2,4)` this is `det ≠ 0` of a square matrix (`collider_224_lift_witness` shows it is
attained on every such domain). -/
theorem collider_pinned_of_lift {D : ObsDomain (Fin 3)} {M₁ : CausalModel colliderGraph D}
    (hlift : ∀ x : D.Dom 0 → D.Dom 1 → ℝ, (∀ s, ∑ w, ∑ t, colK M₁ w t s * x w t = 0) → x = 0) :
    PinnedAt colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ M₁ ∧
    PinnedAt colliderGraph D colliderInputs ({0, 1} : Finset (Fin 3)) ∅ M₁ :=
  ⟨collider_pinned_PW_of_pencil (collider_pencil_of_lift hlift),
    collider_pinned_PWT_of_pencil (collider_pencil_of_lift hlift)⟩

end Criterion
end GenericID
end Causality
