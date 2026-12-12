import Causality.GenericCriterion
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# The collider law for fixed-domain identifiability

Graph `W → S ← T` (`colliderGraph`), inputs `{P(S), P_{W,T}(S)}` (`colliderInputs`), targets
`P(W)` and `P(W,T)`.  Write `K(w,t,s) = P_{W,T}(S = s)`, `p = P(W)`, `q = P(T)`.  Since `K` is an
input, the only unknowns are `(p, q)` and the fibre of a positive model is
`{(p', q') positive normalised : ∑_{w,t} p'_w q'_t K(w,t,·) = ∑_{w,t} p_w q_t K(w,t,·)}`,
i.e. the Segre variety `ℙᵃ × ℙᵇ` (`a = d_W - 1`, `b = d_T - 1`) cut by the affine space
`{x : K x = K (p ⊗ q)}` of codimension `n = d_S - 1` in the chart `∑ x = 1`.

## Results
* Part 1 (`pinned_PW_iff_fibre`, `pinned_PWT_iff_fibre`): exact reduction of `PinnedAt` to the fibre.
* Part 2: the sharp coupled criterion (`collider_pinned_of_sharp`) and its witness.
* Part 3 (`collider_generic_unique`, `collider_generic_pinned`): **for `d_S ≥ d_W + d_T` the set of
  parameters at which the fibre is not a single point is Lebesgue-null** in the affine chart.
* Part 4: square cells and below; boundary `min(d_W, d_T) = 1`; the packaged `collider_law`.
* Part 5 (`collider_generic_pinned_T1/W1`): a.e. pinning at the boundary threshold.
* Parts 6–7 (`persist`, `collider_square_positive_measure`): open-mapping persistence of the
  nonsingular second root; non-pinning on a set of positive measure at the square cells.
* Part 8 (`collider_band_generic_not_pinned`): a.e. non-pinning for `d_S ≤ d_W + d_T - 2`.
* `collider_law_generic`: the generic dichotomy in one statement.
-/

open scoped BigOperators
open MeasureTheory Set
open scoped NNReal ENNReal

set_option linter.unusedSimpArgs false

namespace Causality
namespace GenericID
namespace Criterion
namespace ColliderLaw

open PartialScope GeneralizedQ

variable {D : ObsDomain (Fin 3)}

/-! ## Part 1: reduction of `PinnedAt` to the fibre -/

/-- The mixture `P(S = s) = ∑_{w,t} p_w q_t K(w,t,s)`. -/
def colImg (K : D.Dom 0 → D.Dom 1 → D.Dom 2 → ℝ) (p : D.Dom 0 → ℝ) (q : D.Dom 1 → ℝ) :
    D.Dom 2 → ℝ :=
  fun s => ∑ w, ∑ t, p w * q t * K w t s

/-- A strictly positive probability vector. -/
def IsDist {α : Type} [Fintype α] (p : α → ℝ) : Prop := (∀ i, 0 < p i) ∧ ∑ i, p i = 1

lemma colPW_isDist {M : CausalModel colliderGraph D} (h : M.IsPositive) : IsDist (colPW M) :=
  ⟨fun _ => M.Q_pos_of_isPositive h _ _, col_sum_PW M⟩

lemma colPT_isDist {M : CausalModel colliderGraph D} (h : M.IsPositive) : IsDist (colPT M) :=
  ⟨fun _ => M.Q_pos_of_isPositive h _ _, col_sum_PT M⟩

lemma colK_pos {M : CausalModel colliderGraph D} (h : M.IsPositive) (w : D.Dom 0) (t : D.Dom 1)
    (s : D.Dom 2) : 0 < colK M w t s :=
  M.Q_pos_of_isPositive h _ _

/-- Two models agree on the inputs iff they have the same `K` and the same mixture. -/
lemma agree_iff (M₁ M₂ : CausalModel colliderGraph D) :
    (∀ pr ∈ colliderInputs, ∀ obs, M₁.QXY pr.1 pr.2 obs = M₂.QXY pr.1 pr.2 obs) ↔
      (∀ w t s, colK M₂ w t s = colK M₁ w t s) ∧
        colImg (colK M₁) (colPW M₂) (colPT M₂) = colImg (colK M₁) (colPW M₁) (colPT M₁) := by
  constructor
  · intro hag
    have hdo := hag (({2} : Finset (Fin 3)), ({0, 1} : Finset (Fin 3))) (by simp [colliderInputs])
    have hPS := hag (({2} : Finset (Fin 3)), (∅ : Finset (Fin 3))) (by simp [colliderInputs])
    have hK := col_K_of_agree hdo
    refine ⟨hK, funext fun s => ?_⟩
    have h1 := hPS (phasePt (phaseBase D 0) (phaseBase D 1) s)
    rw [col_PS, col_PS, phasePt_two] at h1
    simp_rw [hK] at h1
    exact h1.symm
  · rintro ⟨hK, hI⟩ pr hpr obs
    simp only [colliderInputs, Finset.mem_insert, Finset.mem_singleton] at hpr
    rcases hpr with rfl | rfl
    · rw [col_PS, col_PS]
      simp_rw [hK]
      exact (congrFun hI (obs 2)).symm
    · rw [col_PdoS, col_PdoS, hK]

/-- The collider model with prescribed `p`, `q` and `K`. -/
noncomputable def mkParams (K : D.Dom 0 → D.Dom 1 → D.Dom 2 → ℝ) (hK : ∀ w t s, 0 < K w t s)
    (hKs : ∀ w t, ∑ s, K w t s = 1) (p : D.Dom 0 → ℝ) (q : D.Dom 1 → ℝ) (hp : IsDist p)
    (hq : IsDist q) : ColParams D where
  pW := p
  pT := q
  pS := fun s w t => K w t s
  pW_pos := hp.1
  pW_sum := hp.2
  pT_pos := hq.1
  pT_sum := hq.2
  pS_pos := fun s w t => hK w t s
  pS_sum := fun w t => hKs w t

/-- `P(W)` is pinned at a positive `M₁` iff every positive normalised `(p', q')` with the same
mixture has `p' = P₁(W)`. -/
theorem pinned_PW_iff_fibre {M₁ : CausalModel colliderGraph D} (hpos : M₁.IsPositive) :
    PinnedAt colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ M₁ ↔
      ∀ p' q', IsDist p' → IsDist q' →
        colImg (colK M₁) p' q' = colImg (colK M₁) (colPW M₁) (colPT M₁) → p' = colPW M₁ := by
  constructor
  · intro hpin p' q' hp' hq' himg
    let θ := mkParams (colK M₁) (colK_pos hpos) (col_sum_K M₁) p' q' hp' hq'
    have hag : ∀ pr ∈ colliderInputs, ∀ obs, M₁.QXY pr.1 pr.2 obs = θ.model.QXY pr.1 pr.2 obs := by
      rw [agree_iff]
      refine ⟨fun w t s => ?_, ?_⟩
      · rw [ColParams.colK_model]; rfl
      · have e1 : colPW θ.model = p' := funext fun w => ColParams.colPW_model θ w
        have e2 : colPT θ.model = q' := funext fun t => ColParams.colPT_model θ t
        rw [e1, e2, himg]
    funext w
    have := hpin θ.model θ.model_isPositive hag (phasePt w (phaseBase D 1) (phaseBase D 2))
    rw [col_PW, col_PW, phasePt_zero, ColParams.colPW_model] at this
    exact this.symm
  · intro h M₂ hpos₂ hag obs
    obtain ⟨hK, hI⟩ := (agree_iff M₁ M₂).1 hag
    have := h _ _ (colPW_isDist hpos₂) (colPT_isDist hpos₂) hI
    rw [col_PW, col_PW, this]

/-- `P(W,T)` is pinned at a positive `M₁` iff the fibre is the single point `(P₁(W), P₁(T))`. -/
theorem pinned_PWT_iff_fibre {M₁ : CausalModel colliderGraph D} (hpos : M₁.IsPositive) :
    PinnedAt colliderGraph D colliderInputs ({0, 1} : Finset (Fin 3)) ∅ M₁ ↔
      ∀ p' q', IsDist p' → IsDist q' →
        colImg (colK M₁) p' q' = colImg (colK M₁) (colPW M₁) (colPT M₁) →
          p' = colPW M₁ ∧ q' = colPT M₁ := by
  constructor
  · intro hpin p' q' hp' hq' himg
    let θ := mkParams (colK M₁) (colK_pos hpos) (col_sum_K M₁) p' q' hp' hq'
    have hag : ∀ pr ∈ colliderInputs, ∀ obs, M₁.QXY pr.1 pr.2 obs = θ.model.QXY pr.1 pr.2 obs := by
      rw [agree_iff]
      refine ⟨fun w t s => ?_, ?_⟩
      · rw [ColParams.colK_model]; rfl
      · have e1 : colPW θ.model = p' := funext fun w => ColParams.colPW_model θ w
        have e2 : colPT θ.model = q' := funext fun t => ColParams.colPT_model θ t
        rw [e1, e2, himg]
    have hj : ∀ w t, colPW M₁ w * colPT M₁ t = p' w * q' t := by
      intro w t
      have := hpin θ.model θ.model_isPositive hag (phasePt w t (phaseBase D 2))
      rw [col_PWT, col_PWT, phasePt_zero, phasePt_one, ColParams.colPW_model,
        ColParams.colPT_model] at this
      exact this
    have hp : p' = colPW M₁ := funext fun w => by
      have h1 : ∑ t, colPW M₁ w * colPT M₁ t = ∑ t, p' w * q' t :=
        Finset.sum_congr rfl fun t _ => hj w t
      rw [← Finset.mul_sum, ← Finset.mul_sum, col_sum_PT, hq'.2, mul_one, mul_one] at h1
      exact h1.symm
    refine ⟨hp, funext fun t => ?_⟩
    have h1 : ∑ w, colPW M₁ w * colPT M₁ t = ∑ w, p' w * q' t :=
      Finset.sum_congr rfl fun w _ => hj w t
    rw [← Finset.sum_mul, ← Finset.sum_mul, col_sum_PW, hp'.2, one_mul, one_mul] at h1
    exact h1.symm
  · intro h M₂ hpos₂ hag obs
    obtain ⟨hK, hI⟩ := (agree_iff M₁ M₂).1 hag
    obtain ⟨h1, h2⟩ := h _ _ (colPW_isDist hpos₂) (colPT_isDist hpos₂) hI
    rw [col_PWT, col_PWT, h1, h2]

/-- Non-pinning of `P(W)` implies non-pinning of `P(W,T)`. -/
lemma not_pinned_PWT_of_not_pinned_PW {M₁ : CausalModel colliderGraph D} (hpos : M₁.IsPositive)
    (h : ¬ PinnedAt colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ M₁) :
    ¬ PinnedAt colliderGraph D colliderInputs ({0, 1} : Finset (Fin 3)) ∅ M₁ := by
  rw [pinned_PW_iff_fibre hpos] at h
  rw [pinned_PWT_iff_fibre hpos]
  intro h'
  exact h fun p' q' hp hq hi => (h' p' q' hp hq hi).1


/-! ## Part 2: the sharp coupled criterion

For a second fibre point write `α = p' - p`: then `p' q'ᵀ - p qᵀ = α q'ᵀ + p (q' - q)ᵀ`.  For each
fixed `q'` this is LINEAR in `(α, c)` (with `c = 1`), so the criterion below is a `b`-parameter family
of `d_S × (a + 1)` rank conditions.  Its failure locus has codimension `n - a` in the matrix space,
so by a heuristic dimension count (not formalised) it holds generically iff `n - a > b`, i.e.
`d_S ≥ d_W + d_T` for ALL `d_W` (the older pencil
criterion fixes `p'` instead and needs `d_S ≥ 2 d_W + d_T - 2`).  Numerically
(`research/track3/collider_law/sharp_crit_check.py`) it holds at every sampled model on
(2,2,4), (2,3,5), (3,2,5), (3,3,6), (3,3,7), (4,3,7), (3,4,7), (4,4,8), including (3,3,6) where the
pencil fails. -/

/-- **Sharp (coupled) criterion ⇒ pinned.** -/
theorem collider_pinned_of_sharp {M₁ : CausalModel colliderGraph D} (hpos : M₁.IsPositive)
    (hcrit : ∀ q' : D.Dom 1 → ℝ, IsDist q' → ∀ (α : D.Dom 0 → ℝ) (c : ℝ), ∑ w, α w = 0 →
      (∀ s, ∑ w, ∑ t, colK M₁ w t s * (α w * q' t + c * (colPW M₁ w * (q' t - colPT M₁ t))) = 0) →
        α = 0 ∧ (c = 0 ∨ q' = colPT M₁)) :
    PinnedAt colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ M₁ ∧
    PinnedAt colliderGraph D colliderInputs ({0, 1} : Finset (Fin 3)) ∅ M₁ := by
  have key : ∀ p' q', IsDist p' → IsDist q' →
      colImg (colK M₁) p' q' = colImg (colK M₁) (colPW M₁) (colPT M₁) →
        p' = colPW M₁ ∧ q' = colPT M₁ := by
    intro p' q' hp' hq' himg
    have hsa : ∑ w, (p' w - colPW M₁ w) = 0 := by
      rw [Finset.sum_sub_distrib, hp'.2, col_sum_PW, sub_self]
    have heq : ∀ s, ∑ w, ∑ t, colK M₁ w t s * ((p' w - colPW M₁ w) * q' t +
        1 * (colPW M₁ w * (q' t - colPT M₁ t))) = 0 := by
      intro s
      have h1 := congrFun himg s
      simp only [colImg] at h1
      have e : ∀ w t, colK M₁ w t s * ((p' w - colPW M₁ w) * q' t +
          1 * (colPW M₁ w * (q' t - colPT M₁ t))) =
          p' w * q' t * colK M₁ w t s - colPW M₁ w * colPT M₁ t * colK M₁ w t s :=
        fun w t => by ring
      simp_rw [e, Finset.sum_sub_distrib]
      rw [h1, sub_self]
    obtain ⟨h0, h1⟩ := hcrit q' hq' _ 1 hsa heq
    refine ⟨funext fun w => ?_, h1.resolve_left one_ne_zero⟩
    have := congrFun h0 w
    simp only [Pi.zero_apply] at this
    linarith
  exact ⟨(pinned_PW_iff_fibre hpos).2 fun p' q' hp' hq' h => (key p' q' hp' hq' h).1,
    (pinned_PWT_iff_fibre hpos).2 key⟩

/-! ## Part 3: generic uniqueness for `d_S ≥ d_W + d_T` (the bad set is Lebesgue-null)

Affine chart: drop one state of every simplex.  `ξ : ChartIdx D → ℝ` encodes the free entries
`K(w,t,s)` (`s ≠ s₀`), `p_w` (`w ≠ w₀`) and `q_t` (`t ≠ t₀`).  The bad set (some other normalised
real `(p', q')` with the same mixture) is covered by finitely many images of `C¹` maps from charts of
dimension `n(d_W d_T - 1) + 2(a + b)`, which is `< n d_W d_T + a + b` exactly when `n > a + b`. -/

section Chart

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Affine chart of the simplex: `u` gives the coordinates other than `x₀`. -/
noncomputable def dec (x₀ : α) (u : {x // x ≠ x₀} → ℝ) : α → ℝ :=
  fun x => if h : x = x₀ then 1 - ∑ y, u y else u ⟨x, h⟩

lemma dec_of_ne (x₀ : α) (u : {x // x ≠ x₀} → ℝ) (y : {x // x ≠ x₀}) : dec x₀ u y.1 = u y := by
  simp [dec, y.2]

lemma dec_sum (x₀ : α) (u : {x // x ≠ x₀} → ℝ) : ∑ x, dec x₀ u x = 1 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ x₀]
  simp only [dec_of_ne]
  simp [dec]

lemma dec_restrict (x₀ : α) (f : α → ℝ) (hf : ∑ x, f x = 1) : dec x₀ (fun y => f y.1) = f := by
  funext x
  by_cases h : x = x₀
  · subst h
    rw [Fintype.sum_eq_add_sum_subtype_ne _ x] at hf
    simp [dec]; linarith
  · simp [dec, h]

lemma contDiff_dec {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x₀ : α)
    {g : E → {x // x ≠ x₀} → ℝ} (hg : ∀ y, ContDiff ℝ 1 fun e => g e y) (x : α) :
    ContDiff ℝ 1 fun e => dec x₀ (g e) x := by
  by_cases h : x = x₀
  · subst h
    simp only [dec, dite_true]
    exact contDiff_const.sub (ContDiff.sum fun y _ => hg y)
  · simp only [dec, h, dite_false]
    exact hg _

lemma card_ne (x₀ : α) : Fintype.card {x // x ≠ x₀} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

end Chart

/-- The chart coordinates. -/
abbrev ChartIdx (D : ObsDomain (Fin 3)) : Type :=
  ({s : D.Dom 2 // s ≠ phaseBase D 2} × (D.Dom 0 × D.Dom 1)) ⊕
    ({w : D.Dom 0 // w ≠ phaseBase D 0} ⊕ {t : D.Dom 1 // t ≠ phaseBase D 1})

/-- `K` decoded from a chart point. -/
noncomputable def chK (ξ : ChartIdx D → ℝ) (w : D.Dom 0) (t : D.Dom 1) : D.Dom 2 → ℝ :=
  dec (phaseBase D 2) (fun s => ξ (Sum.inl (s, (w, t))))

/-- `p` decoded from a chart point. -/
noncomputable def chP (ξ : ChartIdx D → ℝ) : D.Dom 0 → ℝ :=
  dec (phaseBase D 0) (fun w => ξ (Sum.inr (Sum.inl w)))

/-- `q` decoded from a chart point. -/
noncomputable def chQ (ξ : ChartIdx D → ℝ) : D.Dom 1 → ℝ :=
  dec (phaseBase D 1) (fun t => ξ (Sum.inr (Sum.inr t)))

/-- The chart point of a model. -/
noncomputable def chartOf (M : CausalModel colliderGraph D) : ChartIdx D → ℝ
  | Sum.inl (s, (w, t)) => colK M w t s.1
  | Sum.inr (Sum.inl w) => colPW M w.1
  | Sum.inr (Sum.inr t) => colPT M t.1

lemma chartOf_spec (M : CausalModel colliderGraph D) :
    (∀ w t, chK (chartOf M) w t = colK M w t) ∧ chP (chartOf M) = colPW M ∧
      chQ (chartOf M) = colPT M :=
  ⟨fun w t => dec_restrict _ _ (col_sum_K M w t), dec_restrict _ _ (col_sum_PW M),
    dec_restrict _ _ (col_sum_PT M)⟩

/-- The bad set: some other normalised real `(p', q')` has the same mixture. -/
def BadSet (D : ObsDomain (Fin 3)) : Set (ChartIdx D → ℝ) :=
  {ξ | ∃ p' q', ∑ w, p' w = 1 ∧ ∑ t, q' t = 1 ∧ ¬ (p' = chP ξ ∧ q' = chQ ξ) ∧
    colImg (chK ξ) p' q' = colImg (chK ξ) (chP ξ) (chQ ξ)}

/-- Domain of the `k`-th covering map: `K` without column `k`, and `(p, q, p', q')`. -/
abbrev CovIdx (D : ObsDomain (Fin 3)) (k : D.Dom 0 × D.Dom 1) : Type :=
  ({s : D.Dom 2 // s ≠ phaseBase D 2} × {j : D.Dom 0 × D.Dom 1 // j ≠ k}) ⊕
    (({w : D.Dom 0 // w ≠ phaseBase D 0} ⊕ {t : D.Dom 1 // t ≠ phaseBase D 1}) ⊕
      ({w : D.Dom 0 // w ≠ phaseBase D 0} ⊕ {t : D.Dom 1 // t ≠ phaseBase D 1}))

section Cover

variable (k : D.Dom 0 × D.Dom 1)

noncomputable def cvP (η : CovIdx D k → ℝ) : D.Dom 0 → ℝ :=
  dec (phaseBase D 0) (fun w => η (Sum.inr (Sum.inl (Sum.inl w))))
noncomputable def cvQ (η : CovIdx D k → ℝ) : D.Dom 1 → ℝ :=
  dec (phaseBase D 1) (fun t => η (Sum.inr (Sum.inl (Sum.inr t))))
noncomputable def cvP' (η : CovIdx D k → ℝ) : D.Dom 0 → ℝ :=
  dec (phaseBase D 0) (fun w => η (Sum.inr (Sum.inr (Sum.inl w))))
noncomputable def cvQ' (η : CovIdx D k → ℝ) : D.Dom 1 → ℝ :=
  dec (phaseBase D 1) (fun t => η (Sum.inr (Sum.inr (Sum.inr t))))

/-- `Δ_j = p'_{j₁} q'_{j₂} - p_{j₁} q_{j₂}`. -/
noncomputable def cvΔ (η : CovIdx D k → ℝ) (j : D.Dom 0 × D.Dom 1) : ℝ :=
  cvP' k η j.1 * cvQ' k η j.2 - cvP k η j.1 * cvQ k η j.2

/-- The `k`-th covering map: column `k` of `K` is solved from `∑_j K(s, j) Δ_j = 0`. -/
noncomputable def cov (η : CovIdx D k → ℝ) : ChartIdx D → ℝ
  | Sum.inl (s, j) =>
      if h : j = k then -(∑ i : {j // j ≠ k}, η (Sum.inl (s, i)) * cvΔ k η i.1) / cvΔ k η k
      else η (Sum.inl (s, ⟨j, h⟩))
  | Sum.inr (Sum.inl w) => η (Sum.inr (Sum.inl (Sum.inl w)))
  | Sum.inr (Sum.inr t) => η (Sum.inr (Sum.inl (Sum.inr t)))

lemma contDiff_cvΔ (j : D.Dom 0 × D.Dom 1) : ContDiff ℝ 1 fun η => cvΔ k η j := by
  unfold cvΔ cvP cvQ cvP' cvQ'
  have h1 := contDiff_dec (phaseBase D 0)
    (g := fun (η : CovIdx D k → ℝ) w => η (Sum.inr (Sum.inr (Sum.inl w))))
    (fun y => contDiff_apply ℝ (fun _ => ℝ) _) j.1
  have h2 := contDiff_dec (phaseBase D 1)
    (g := fun (η : CovIdx D k → ℝ) t => η (Sum.inr (Sum.inr (Sum.inr t))))
    (fun y => contDiff_apply ℝ (fun _ => ℝ) _) j.2
  have h3 := contDiff_dec (phaseBase D 0)
    (g := fun (η : CovIdx D k → ℝ) w => η (Sum.inr (Sum.inl (Sum.inl w))))
    (fun y => contDiff_apply ℝ (fun _ => ℝ) _) j.1
  have h4 := contDiff_dec (phaseBase D 1)
    (g := fun (η : CovIdx D k → ℝ) t => η (Sum.inr (Sum.inl (Sum.inr t))))
    (fun y => contDiff_apply ℝ (fun _ => ℝ) _) j.2
  exact (h1.mul h2).sub (h3.mul h4)

lemma contDiffAt_cov {η : CovIdx D k → ℝ} (hη : cvΔ k η k ≠ 0) : ContDiffAt ℝ 1 (cov k) η := by
  rw [contDiffAt_pi]
  rintro (⟨s, j⟩ | w | t)
  · by_cases h : j = k
    · subst h
      simp only [cov, dite_true]
      refine ContDiffAt.div ?_ (contDiff_cvΔ j j).contDiffAt hη
      exact (ContDiff.sum fun i _ =>
        (contDiff_apply ℝ (fun _ => ℝ) _).mul (contDiff_cvΔ j i.1)).neg.contDiffAt
    · simp only [cov, h, dite_false]
      exact (contDiff_apply ℝ (fun _ => ℝ) _).contDiffAt
  · exact (contDiff_apply ℝ (fun _ => ℝ) _).contDiffAt
  · exact (contDiff_apply ℝ (fun _ => ℝ) _).contDiffAt

lemma dimH_cov_image_le :
    dimH (cov k '' {η | cvΔ k η k ≠ 0}) ≤ Fintype.card (CovIdx D k) := by
  refine (dimH_image_le_of_locally_lipschitzOn fun η hη => ?_).trans ?_
  · obtain ⟨C, t, ht, hL⟩ := (contDiffAt_cov k hη).exists_lipschitzOnWith
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩
  · exact (dimH_mono (subset_univ _)).trans (Real.dimH_univ_pi _).le

end Cover

/-- Rank-one normalised tensors are determined by their product. -/
lemma eq_of_outer_eq {p p' : D.Dom 0 → ℝ} {q q' : D.Dom 1 → ℝ} (hp : ∑ w, p w = 1)
    (hp' : ∑ w, p' w = 1) (hq : ∑ t, q t = 1) (hq' : ∑ t, q' t = 1)
    (h : ∀ w t, p' w * q' t = p w * q t) : p' = p ∧ q' = q := by
  refine ⟨funext fun w => ?_, funext fun t => ?_⟩
  · have h1 : ∑ t, p' w * q' t = ∑ t, p w * q t := Finset.sum_congr rfl fun t _ => h w t
    rwa [← Finset.mul_sum, ← Finset.mul_sum, hq, hq', mul_one, mul_one] at h1
  · have h1 : ∑ w, p' w * q' t = ∑ w, p w * q t := Finset.sum_congr rfl fun w _ => h w t
    rwa [← Finset.sum_mul, ← Finset.sum_mul, hp, hp', one_mul, one_mul] at h1

lemma badSet_subset : BadSet D ⊆ ⋃ k : D.Dom 0 × D.Dom 1, cov k '' {η | cvΔ k η k ≠ 0} := by
  rintro ξ ⟨p', q', hp', hq', hne, himg⟩
  have hex : ∃ k : D.Dom 0 × D.Dom 1, p' k.1 * q' k.2 - chP ξ k.1 * chQ ξ k.2 ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hne (eq_of_outer_eq (dec_sum _ _) hp' (dec_sum _ _) hq'
      fun w t => sub_eq_zero.mp (hall (w, t)))
  obtain ⟨k, hk⟩ := hex
  let η : CovIdx D k → ℝ
    | Sum.inl (s, i) => ξ (Sum.inl (s, i.1))
    | Sum.inr (Sum.inl (Sum.inl w)) => ξ (Sum.inr (Sum.inl w))
    | Sum.inr (Sum.inl (Sum.inr t)) => ξ (Sum.inr (Sum.inr t))
    | Sum.inr (Sum.inr (Sum.inl w)) => p' w.1
    | Sum.inr (Sum.inr (Sum.inr t)) => q' t.1
  have eP : cvP k η = chP ξ := rfl
  have eQ : cvQ k η = chQ ξ := rfl
  have eP' : cvP' k η = p' := dec_restrict _ _ hp'
  have eQ' : cvQ' k η = q' := dec_restrict _ _ hq'
  have eΔ : ∀ j, cvΔ k η j = p' j.1 * q' j.2 - chP ξ j.1 * chQ ξ j.2 := by
    intro j; simp only [cvΔ, eP, eQ, eP', eQ']
  refine mem_iUnion.2 ⟨k, η, by simp only [mem_setOf_eq, eΔ]; exact hk, ?_⟩
  funext x
  rcases x with ⟨s, j⟩ | w | t
  · by_cases h : j = k
    · subst h
      simp only [cov, dite_true, eΔ]
      -- the mixture equation at `s ≠ s₀`
      have hs := congrFun himg s.1
      simp only [colImg] at hs
      have hK : ∀ w t, chK ξ w t s.1 = ξ (Sum.inl (s, (w, t))) := fun w t => dec_of_ne _ _ s
      simp_rw [hK] at hs
      have hsum : ∑ i : D.Dom 0 × D.Dom 1,
          (p' i.1 * q' i.2 - chP ξ i.1 * chQ ξ i.2) * ξ (Sum.inl (s, i)) = 0 := by
        rw [Fintype.sum_prod_type]
        simp only [sub_mul, Finset.sum_sub_distrib]
        rw [hs, sub_self]
      rw [Fintype.sum_eq_add_sum_subtype_ne _ j] at hsum
      field_simp
      have : ∑ i : {i // i ≠ j}, ξ (Sum.inl (s, i.1)) * (p' i.1.1 * q' i.1.2 - chP ξ i.1.1 * chQ ξ i.1.2) =
          ∑ i : {i // i ≠ j}, (p' i.1.1 * q' i.1.2 - chP ξ i.1.1 * chQ ξ i.1.2) * ξ (Sum.inl (s, i.1)) :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [this]
      linarith
    · simp only [cov, h, dite_false]
      rfl
  · rfl
  · rfl

lemma card_chart :
    Fintype.card (ChartIdx D) = (Fintype.card (D.Dom 2) - 1) * (Fintype.card (D.Dom 0) *
      Fintype.card (D.Dom 1)) + ((Fintype.card (D.Dom 0) - 1) + (Fintype.card (D.Dom 1) - 1)) := by
  simp only [ChartIdx, Fintype.card_sum, Fintype.card_prod, card_ne]

lemma card_cov (k : D.Dom 0 × D.Dom 1) :
    Fintype.card (CovIdx D k) = (Fintype.card (D.Dom 2) - 1) * (Fintype.card (D.Dom 0) *
      Fintype.card (D.Dom 1) - 1) + 2 * ((Fintype.card (D.Dom 0) - 1) +
        (Fintype.card (D.Dom 1) - 1)) := by
  simp only [CovIdx, Fintype.card_sum, Fintype.card_prod, card_ne]
  ring

lemma card_cov_lt (h : Fintype.card (D.Dom 0) + Fintype.card (D.Dom 1) ≤ Fintype.card (D.Dom 2))
    (k : D.Dom 0 × D.Dom 1) : Fintype.card (CovIdx D k) < Fintype.card (ChartIdx D) := by
  rw [card_cov, card_chart]
  have hW : 1 ≤ Fintype.card (D.Dom 0) := Fintype.card_pos
  have hT : 1 ≤ Fintype.card (D.Dom 1) := Fintype.card_pos
  obtain ⟨a, ha⟩ : ∃ a, Fintype.card (D.Dom 0) = a + 1 := ⟨_, (Nat.sub_add_cancel hW).symm⟩
  obtain ⟨b, hb⟩ : ∃ b, Fintype.card (D.Dom 1) = b + 1 := ⟨_, (Nat.sub_add_cancel hT).symm⟩
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (D.Dom 2) = n + 1 :=
    ⟨_, (Nat.sub_add_cancel (le_trans (by omega) h)).symm⟩
  rw [ha, hb, hn] at h ⊢
  simp only [Nat.add_sub_cancel]
  have e : (a + 1) * (b + 1) - 1 = a * b + a + b := by
    rw [show (a + 1) * (b + 1) = a * b + a + b + 1 by ring]; omega
  rw [e, show (a + 1) * (b + 1) = a * b + a + b + 1 by ring]
  have : a + b + 1 ≤ n := by omega
  nlinarith

/-- **Main genericity theorem.**  If `d_S ≥ d_W + d_T`, the bad set is Lebesgue-null in the chart. -/
theorem volume_badSet (h : Fintype.card (D.Dom 0) + Fintype.card (D.Dom 1) ≤ Fintype.card (D.Dom 2)) :
    volume (BadSet D) = 0 := by
  have hdim : dimH (BadSet D) < Fintype.card (ChartIdx D) := by
    refine lt_of_le_of_lt (dimH_mono badSet_subset) ?_
    rw [dimH_iUnion]
    obtain ⟨k₀⟩ : Nonempty (D.Dom 0 × D.Dom 1) := inferInstance
    have hc : ∀ k : D.Dom 0 × D.Dom 1, Fintype.card (CovIdx D k) = Fintype.card (CovIdx D k₀) :=
      fun k => by rw [card_cov, card_cov]
    refine lt_of_le_of_lt (iSup_le fun k => (dimH_cov_image_le k).trans (by rw [hc k])) ?_
    exact_mod_cast card_cov_lt h k₀
  have h0 : μH[((Fintype.card (ChartIdx D) : ℝ≥0) : ℝ)] (BadSet D) = 0 :=
    hausdorffMeasure_of_dimH_lt (by rw [ENNReal.coe_natCast]; exact hdim)
  rw [NNReal.coe_natCast, hausdorffMeasure_pi_real] at h0
  exact h0

/-- **Generic uniqueness of the fibre** (`d_S ≥ d_W + d_T`): for Lebesgue-a.e. chart point, no other
normalised real `(p', q')` (positive or not) has the same mixture. -/
theorem collider_generic_unique
    (h : Fintype.card (D.Dom 0) + Fintype.card (D.Dom 1) ≤ Fintype.card (D.Dom 2)) :
    ∀ᵐ ξ ∂(volume : Measure (ChartIdx D → ℝ)), ∀ p' q', ∑ w, p' w = 1 → ∑ t, q' t = 1 →
      colImg (chK ξ) p' q' = colImg (chK ξ) (chP ξ) (chQ ξ) → p' = chP ξ ∧ q' = chQ ξ := by
  rw [ae_iff]
  refine measure_mono_null (fun ξ hξ => ?_) (volume_badSet h)
  simp only [mem_setOf_eq, not_forall] at hξ
  obtain ⟨p', q', hp', hq', himg, hne⟩ := hξ
  exact ⟨p', q', hp', hq', hne, himg⟩

/-- **Generic pinning** (`d_S ≥ d_W + d_T`): for Lebesgue-a.e. chart point `ξ`, every positive model
with parameters `ξ` has `P(W)` and `P(W,T)` pinned by `{P(S), P_{W,T}(S)}`.  Every positive model has
a chart point (`chartOf_spec`). -/
theorem collider_generic_pinned
    (h : Fintype.card (D.Dom 0) + Fintype.card (D.Dom 1) ≤ Fintype.card (D.Dom 2)) :
    ∀ᵐ ξ ∂(volume : Measure (ChartIdx D → ℝ)), ∀ M₁ : CausalModel colliderGraph D, M₁.IsPositive →
      (∀ w t, colK M₁ w t = chK ξ w t) → colPW M₁ = chP ξ → colPT M₁ = chQ ξ →
        PinnedAt colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ M₁ ∧
        PinnedAt colliderGraph D colliderInputs ({0, 1} : Finset (Fin 3)) ∅ M₁ := by
  filter_upwards [collider_generic_unique h] with ξ hξ M₁ hpos hK hp hq
  have hK' : colK M₁ = chK ξ := funext fun w => funext fun t => hK w t
  have key : ∀ p' q', IsDist p' → IsDist q' →
      colImg (colK M₁) p' q' = colImg (colK M₁) (colPW M₁) (colPT M₁) →
        p' = colPW M₁ ∧ q' = colPT M₁ := by
    intro p' q' hp' hq' himg
    rw [hK', hp, hq] at himg
    rw [hp, hq]
    exact hξ p' q' hp'.2 hq'.2 himg
  exact ⟨(pinned_PW_iff_fibre hpos).2 fun p' q' hp' hq' hi => (key p' q' hp' hq' hi).1,
    (pinned_PWT_iff_fibre hpos).2 key⟩

/-! ### The positive region of the chart has positive measure -/

/-- The chart points whose decoded parameters are all strictly positive. -/
def ChartPos (D : ObsDomain (Fin 3)) : Set (ChartIdx D → ℝ) :=
  {ξ | (∀ w t s, 0 < chK ξ w t s) ∧ (∀ w, 0 < chP ξ w) ∧ ∀ t, 0 < chQ ξ t}

lemma continuous_chK (w : D.Dom 0) (t : D.Dom 1) (s : D.Dom 2) :
    Continuous fun ξ : ChartIdx D → ℝ => chK ξ w t s :=
  (contDiff_dec (phaseBase D 2) (g := fun (ξ : ChartIdx D → ℝ) s' => ξ (Sum.inl (s', (w, t))))
    (fun _ => contDiff_apply ℝ (fun _ => ℝ) _) s).continuous

lemma continuous_chP (w : D.Dom 0) : Continuous fun ξ : ChartIdx D → ℝ => chP ξ w :=
  (contDiff_dec (phaseBase D 0) (g := fun (ξ : ChartIdx D → ℝ) w' => ξ (Sum.inr (Sum.inl w')))
    (fun _ => contDiff_apply ℝ (fun _ => ℝ) _) w).continuous

lemma continuous_chQ (t : D.Dom 1) : Continuous fun ξ : ChartIdx D → ℝ => chQ ξ t :=
  (contDiff_dec (phaseBase D 1) (g := fun (ξ : ChartIdx D → ℝ) t' => ξ (Sum.inr (Sum.inr t')))
    (fun _ => contDiff_apply ℝ (fun _ => ℝ) _) t).continuous

lemma isOpen_chartPos : IsOpen (ChartPos D) := by
  have h1 : IsOpen {ξ : ChartIdx D → ℝ | ∀ w t s, 0 < chK ξ w t s} := by
    simp only [setOf_forall]
    exact isOpen_iInter_of_finite fun w => isOpen_iInter_of_finite fun t =>
      isOpen_iInter_of_finite fun s => isOpen_lt continuous_const (continuous_chK w t s)
  have h2 : IsOpen {ξ : ChartIdx D → ℝ | ∀ w, 0 < chP ξ w} := by
    simp only [setOf_forall]
    exact isOpen_iInter_of_finite fun w => isOpen_lt continuous_const (continuous_chP w)
  have h3 : IsOpen {ξ : ChartIdx D → ℝ | ∀ t, 0 < chQ ξ t} := by
    simp only [setOf_forall]
    exact isOpen_iInter_of_finite fun t => isOpen_lt continuous_const (continuous_chQ t)
  exact h1.inter (h2.inter h3)

lemma dec_uniform {α : Type} [Fintype α] [DecidableEq α] (x₀ : α) (x : α) :
    dec x₀ (fun _ => ((Fintype.card α : ℝ))⁻¹) x = ((Fintype.card α : ℝ))⁻¹ := by
  by_cases h : x = x₀
  · subst h
    have hc : 1 ≤ Fintype.card α := Fintype.card_pos_iff.2 ⟨x⟩
    simp only [dec, dite_true, Finset.sum_const, Finset.card_univ, card_ne, nsmul_eq_mul]
    rw [Nat.cast_sub hc]
    have : (Fintype.card α : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  · simp [dec, h]

/-- The uniform chart point. -/
noncomputable def chartUnif (D : ObsDomain (Fin 3)) : ChartIdx D → ℝ
  | Sum.inl _ => ((Fintype.card (D.Dom 2) : ℝ))⁻¹
  | Sum.inr (Sum.inl _) => ((Fintype.card (D.Dom 0) : ℝ))⁻¹
  | Sum.inr (Sum.inr _) => ((Fintype.card (D.Dom 1) : ℝ))⁻¹

lemma chartUnif_mem : chartUnif D ∈ ChartPos D := by
  refine ⟨fun w t s => ?_, fun w => ?_, fun t => ?_⟩
  · show 0 < dec _ (fun _ => ((Fintype.card (D.Dom 2) : ℝ))⁻¹) s
    rw [dec_uniform]; positivity
  · show 0 < dec _ (fun _ => ((Fintype.card (D.Dom 0) : ℝ))⁻¹) w
    rw [dec_uniform]; positivity
  · show 0 < dec _ (fun _ => ((Fintype.card (D.Dom 1) : ℝ))⁻¹) t
    rw [dec_uniform]; positivity

/-- The positive region has positive Lebesgue measure, so "a.e." in `collider_generic_pinned` is not
vacuous on positive models. -/
theorem volume_chartPos_pos : 0 < volume (ChartPos D) :=
  isOpen_chartPos.measure_pos volume ⟨_, chartUnif_mem⟩

/-- Every positive model has its chart point in the positive region. -/
lemma chartOf_mem {M : CausalModel colliderGraph D} (h : M.IsPositive) : chartOf M ∈ ChartPos D := by
  obtain ⟨h1, h2, h3⟩ := chartOf_spec M
  refine ⟨fun w t s => ?_, fun w => ?_, fun t => ?_⟩
  · rw [h1]; exact colK_pos h w t s
  · rw [h2]; exact (colPW_isDist h).1 w
  · rw [h3]; exact (colPT_isDist h).1 t

/-! ## Part 4: square cells and below -/

/-- Column-stochasticity: the `s₀` row of `∑ K x` follows from the others when `∑ x = 0`. -/
lemma row_of_others (K : D.Dom 0 → D.Dom 1 → D.Dom 2 → ℝ) (hK : ∀ w t, ∑ s, K w t s = 1)
    (x : D.Dom 0 → D.Dom 1 → ℝ) (hx : ∑ w, ∑ t, x w t = 0) (s₀ : D.Dom 2)
    (h : ∀ s, s ≠ s₀ → ∑ w, ∑ t, K w t s * x w t = 0) : ∀ s, ∑ w, ∑ t, K w t s * x w t = 0 := by
  have htot : ∑ s, ∑ w, ∑ t, K w t s * x w t = 0 := by
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl fun w _ => Finset.sum_comm) ?_
    simp_rw [← Finset.sum_mul, hK, one_mul]
    exact hx
  intro s
  by_cases hs : s = s₀
  · subst hs
    rw [Fintype.sum_eq_add_sum_subtype_ne _ s] at htot
    have : ∑ i : {i // i ≠ s}, ∑ w, ∑ t, K w t i.1 * x w t = 0 :=
      Finset.sum_eq_zero fun i _ => h i.1 i.2
    linarith
  · exact h s hs

/-- First-order (Jacobian) rigidity of the fibre at `(p, q)`: the tangent map
`(α, β) ↦ K(α qᵀ + p βᵀ)` is injective on `∑ α = 0, ∑ β = 0`.  (This is the hypothesis of the
Jacobian criterion for local identifiability; the local-ID consequence itself is not formalised
here.) -/
def Rigid (K : D.Dom 0 → D.Dom 1 → D.Dom 2 → ℝ) (p : D.Dom 0 → ℝ) (q : D.Dom 1 → ℝ) : Prop :=
  ∀ (α : D.Dom 0 → ℝ) (β : D.Dom 1 → ℝ), ∑ w, α w = 0 → ∑ t, β t = 0 →
    (∀ s, ∑ w, ∑ t, K w t s * (α w * q t + p w * β t) = 0) → α = 0 ∧ β = 0

/-- **Below the square cell, no model is locally rigid** (`d_S ≤ d_W + d_T - 2`): the tangent map
has a kernel, at every model. -/
theorem not_rigid_of_le (h : Fintype.card (D.Dom 2) + 2 ≤ Fintype.card (D.Dom 0) + Fintype.card (D.Dom 1))
    (K : D.Dom 0 → D.Dom 1 → D.Dom 2 → ℝ) (hK : ∀ w t, ∑ s, K w t s = 1) (p : D.Dom 0 → ℝ)
    (q : D.Dom 1 → ℝ) (hp : ∑ w, p w = 1) (hq : ∑ t, q t = 1) : ¬ Rigid K p q := by
  intro hR
  let A : (Fin 2 ⊕ {s : D.Dom 2 // s ≠ phaseBase D 2}) → (D.Dom 0 ⊕ D.Dom 1) → ℝ
    | Sum.inl 0, Sum.inl _ => 1
    | Sum.inl 0, Sum.inr _ => 0
    | Sum.inl 1, Sum.inl _ => 0
    | Sum.inl 1, Sum.inr _ => 1
    | Sum.inr s, Sum.inl w => ∑ t, K w t s.1 * q t
    | Sum.inr s, Sum.inr t => ∑ w, K w t s.1 * p w
  have hc : Fintype.card (Fin 2 ⊕ {s : D.Dom 2 // s ≠ phaseBase D 2}) <
      Fintype.card (D.Dom 0 ⊕ D.Dom 1) := by
    simp only [Fintype.card_sum, Fintype.card_fin, card_ne]
    have : 1 ≤ Fintype.card (D.Dom 2) := Fintype.card_pos
    omega
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_kernel A hc
  have e0 := hx (Sum.inl 0)
  have e1 := hx (Sum.inl 1)
  simp only [Fintype.sum_sum_type, A, one_mul, zero_mul, Finset.sum_const_zero, add_zero,
    zero_add] at e0 e1
  have hrow : ∀ s, ∑ w, ∑ t, K w t s * (x (Sum.inl w) * q t + p w * x (Sum.inr t)) = 0 := by
    refine row_of_others K hK _ ?_ (phaseBase D 2) fun s hs => ?_
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hq, hp, mul_one,
        one_mul, e0, e1, add_zero]
    · have := hx (Sum.inr ⟨s, hs⟩)
      simp only [Fintype.sum_sum_type, A] at this
      rw [← this]
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => by ring
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun w _ => by ring
  obtain ⟨ha, hb⟩ := hR _ _ e0 e1 hrow
  apply hx0
  funext i
  rcases i with w | t
  · exact congrFun ha w
  · exact congrFun hb t

/-- A small positive step along any direction keeps a positive vector positive. -/
lemma exists_pos_step {α : Type} [Fintype α] (p v : α → ℝ) (hp : ∀ i, 0 < p i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, 0 < p i + ε * v i := by
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ∀ i, 0 < p i + ε * v i := by
    refine Filter.eventually_all.2 fun i => ?_
    have hc : Filter.Tendsto (fun ε : ℝ => p i + ε * v i) (nhds 0) (nhds (p i + 0 * v i)) :=
      tendsto_const_nhds.add (Filter.tendsto_id.mul tendsto_const_nhds)
    rw [zero_mul, add_zero] at hc
    exact nhdsWithin_le_nhds (hc.eventually (lt_mem_nhds (hp i)))
  obtain ⟨ε, h1, h2⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨ε, h2, h1⟩

/-- **Below `d_W`, `P(W)` is pinned at NO positive model** (`d_S < d_W`): a kernel direction of
`α ↦ K(α qᵀ)` moves `P(W)` inside the fibre. -/
theorem collider_not_pinned_of_lt (h : Fintype.card (D.Dom 2) < Fintype.card (D.Dom 0))
    {M₁ : CausalModel colliderGraph D} (hpos : M₁.IsPositive) :
    ¬ PinnedAt colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ M₁ := by
  set K := colK M₁
  set p := colPW M₁
  set q := colPT M₁
  let A : Option {s : D.Dom 2 // s ≠ phaseBase D 2} → D.Dom 0 → ℝ
    | none, _ => 1
    | some s, w => ∑ t, K w t s.1 * q t
  have hc : Fintype.card (Option {s : D.Dom 2 // s ≠ phaseBase D 2}) < Fintype.card (D.Dom 0) := by
    simp only [Fintype.card_option, card_ne]
    have : 1 ≤ Fintype.card (D.Dom 2) := Fintype.card_pos
    omega
  obtain ⟨α, hα0, hα⟩ := exists_ne_zero_kernel A hc
  have hsum : ∑ w, α w = 0 := by simpa [A] using hα none
  have hq1 : ∑ t, q t = 1 := (colPT_isDist hpos).2
  have hrow : ∀ s, ∑ w, ∑ t, K w t s * (α w * q t) = 0 := by
    refine row_of_others K (col_sum_K M₁) _ ?_ (phaseBase D 2) fun s hs => ?_
    · simp only [← Finset.mul_sum, hq1, mul_one, hsum]
    · have := hα (some ⟨s, hs⟩)
      simp only [A] at this
      rw [← this]
      exact Finset.sum_congr rfl fun w _ => by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun t _ => by ring
  obtain ⟨ε, hε, hpε⟩ := exists_pos_step p α (colPW_isDist hpos).1
  rw [pinned_PW_iff_fibre hpos]
  intro hfib
  have hd : IsDist (fun w => p w + ε * α w) := by
    refine ⟨hpε, ?_⟩
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, add_zero]
    exact (colPW_isDist hpos).2
  have himg : colImg K (fun w => p w + ε * α w) q = colImg K p q := by
    funext s
    simp only [colImg]
    have := hrow s
    have e : ∀ w t, (p w + ε * α w) * q t * K w t s = p w * q t * K w t s + ε * (K w t s * (α w * q t)) :=
      fun w t => by ring
    simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, this, mul_zero, add_zero]
  have := hfib _ q hd (colPT_isDist hpos) himg
  apply hα0
  funext w
  have hw := congrFun this w
  have : ε * α w = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_left hε.ne'

lemma colImg_const (k : ℝ) (p : D.Dom 0 → ℝ) (q : D.Dom 1 → ℝ) :
    colImg (fun _ _ _ => k) p q = fun _ => (∑ w, p w) * (∑ t, q t) * k := by
  funext s
  simp only [colImg]
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  simp only [Finset.sum_mul]

/-- **`PGIdentifiableOn` is the wrong notion here**: on every domain with `d_W ≥ 2` (any `d_T`, `d_S`)
it fails, witnessed by a `K` that ignores `W`.  The collider law is a statement about *generic*
models. -/
theorem collider_not_PGIdOn_of_two_le (hW : 2 ≤ Fintype.card (D.Dom 0)) :
    ¬ PGIdentifiableOn colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ := by
  obtain ⟨w₀, w₁, hne⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card (D.Dom 0))
  set c : ℝ := ((Fintype.card (D.Dom 0) : ℝ))⁻¹
  have hc : 0 < c := by positivity
  have hcs : ∑ _w : D.Dom 0, c = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c]
    have : (Fintype.card (D.Dom 0) : ℝ) ≠ 0 := by positivity
    field_simp
  let u : D.Dom 1 → ℝ := fun _ => ((Fintype.card (D.Dom 1) : ℝ))⁻¹
  have hu : IsDist u := ⟨fun _ => by positivity, by
    simp only [u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (Fintype.card (D.Dom 1) : ℝ) ≠ 0 := by positivity
    field_simp⟩
  let K : D.Dom 0 → D.Dom 1 → D.Dom 2 → ℝ := fun _ _ _ => ((Fintype.card (D.Dom 2) : ℝ))⁻¹
  have hK : ∀ w t s, 0 < K w t s := fun _ _ _ => by positivity
  have hKs : ∀ w t, ∑ s, K w t s = 1 := fun _ _ => by
    simp only [K, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (Fintype.card (D.Dom 2) : ℝ) ≠ 0 := by positivity
    field_simp
  let v : D.Dom 0 → ℝ := fun w => (if w = w₁ then c / 2 else 0) - (if w = w₀ then c / 2 else 0)
  let p' : D.Dom 0 → ℝ := fun w => c + v w
  have hp' : IsDist p' := by
    refine ⟨fun w => ?_, ?_⟩
    · simp only [p', v]; split_ifs <;> linarith
    · simp only [p', v, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, hcs]
      ring
  let θ₁ := mkParams K hK hKs (fun _ => c) u ⟨fun _ => hc, hcs⟩ hu
  let θ₂ := mkParams K hK hKs p' u hp' hu
  intro hid
  have hag : ∀ pr ∈ colliderInputs, ∀ obs, θ₁.model.QXY pr.1 pr.2 obs = θ₂.model.QXY pr.1 pr.2 obs := by
    rw [agree_iff]
    refine ⟨fun w t s => by rw [ColParams.colK_model, ColParams.colK_model]; rfl, ?_⟩
    have e1 : colPW θ₂.model = p' := funext fun w => ColParams.colPW_model θ₂ w
    have e2 : colPT θ₂.model = u := funext fun t => ColParams.colPT_model θ₂ t
    have e3 : colPW θ₁.model = fun _ => c := funext fun w => ColParams.colPW_model θ₁ w
    have e4 : colPT θ₁.model = u := funext fun t => ColParams.colPT_model θ₁ t
    have e5 : colK θ₁.model = K := funext fun w => funext fun t => funext fun s =>
      ColParams.colK_model θ₁ w t s
    rw [e1, e2, e3, e4, e5]
    rw [colImg_const, colImg_const, hp'.2, hcs]
  have := hid θ₁.model θ₂.model θ₁.model_isPositive θ₂.model_isPositive hag
    (phasePt w₁ (phaseBase D 1) (phaseBase D 2))
  rw [col_PW, col_PW, ColParams.colPW_model, ColParams.colPW_model, phasePt_zero] at this
  simp only [θ₁, θ₂, mkParams, p', v, if_pos rfl, if_neg (Ne.symm hne)] at this
  norm_num at this
  linarith

/-! ### Square cells: a locally rigid model with two positive fibre points, on every domain

Block construction.  Split `W = {w₀, w₁} ⊔ A`, `T = {t₀, t₁} ⊔ B` and inject
`Fin 3 ⊔ A ⊔ B ↪ S` (possible iff `d_S ≥ d_W + d_T - 1`).  `S` reports `a ∈ A` when `W = a`, reports
`b ∈ B` when `W ∈ {w₀,w₁}` and `T = b`, and otherwise draws from the `(2,2,3)` kernel `Q3` on
`Fin 3`; finally mix with the uniform law (which does not change any fibre).  The fibre then
reduces exactly to the `(2,2,3)` fibre, which has the two transversal roots of
`collider_223_not_PGIdOn`. -/

section Square

set_option linter.unusedSectionVars false

variable {A B S : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype S]
  [DecidableEq S]

/-- Indicator `[s = y]`. -/
def ind (s y : S) : ℝ := if s = y then 1 else 0

lemma ind_nonneg (s y : S) : 0 ≤ ind s y := by unfold ind; split_ifs <;> norm_num

lemma sum_ind (y : S) : ∑ s, ind s y = 1 := by simp [ind]

/-- The block kernel (before mixing with the uniform law). -/
noncomputable def sqQ0 (ι : Fin 3 ⊕ (A ⊕ B) ↪ S) : Fin 2 ⊕ A → Fin 2 ⊕ B → S → ℝ
  | Sum.inl i, Sum.inl j, s => ∑ r : Fin 3, Q3 r i j * ind s (ι (Sum.inl r))
  | Sum.inl _, Sum.inr b, s => ind s (ι (Sum.inr (Sum.inr b)))
  | Sum.inr a, _, s => ind s (ι (Sum.inr (Sum.inl a)))

variable (ι : Fin 3 ⊕ (A ⊕ B) ↪ S)

lemma sqQ0_nonneg (w : Fin 2 ⊕ A) (t : Fin 2 ⊕ B) (s : S) : 0 ≤ sqQ0 ι w t s := by
  rcases w with i | a <;> rcases t with j | b <;> simp only [sqQ0]
  · exact Finset.sum_nonneg fun r _ => mul_nonneg (Q3_pos r i j).le (ind_nonneg _ _)
  all_goals exact ind_nonneg _ _

lemma sqQ0_sum (w : Fin 2 ⊕ A) (t : Fin 2 ⊕ B) : ∑ s, sqQ0 ι w t s = 1 := by
  rcases w with i | a <;> rcases t with j | b <;> simp only [sqQ0, sum_ind]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_ind, mul_one]
  exact Q3_sum i j

/-- Decomposition of `∑_{w,t} Q₀(s | w,t) x(w,t)` into the three blocks. -/
lemma sqQ0_decomp (x : Fin 2 ⊕ A → Fin 2 ⊕ B → ℝ) (s : S) :
    ∑ w, ∑ t, sqQ0 ι w t s * x w t =
      ∑ r : Fin 3, ind s (ι (Sum.inl r)) * (∑ i, ∑ j, Q3 r i j * x (Sum.inl i) (Sum.inl j)) +
      ∑ b, ind s (ι (Sum.inr (Sum.inr b))) * (∑ i, x (Sum.inl i) (Sum.inr b)) +
      ∑ a, ind s (ι (Sum.inr (Sum.inl a))) * (∑ t, x (Sum.inr a) t) := by
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three, sqQ0, mul_add, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  ring

/-- Mixed (positive) block kernel. -/
noncomputable def sqK (w : Fin 2 ⊕ A) (t : Fin 2 ⊕ B) (s : S) : ℝ :=
  sqQ0 ι w t s / 2 + 1 / (2 * Fintype.card S)

omit [DecidableEq S] in
lemma card_S_pos (y : S) : (0 : ℝ) < Fintype.card S :=
  Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨y⟩)

lemma sqK_pos (w t s) : 0 < sqK ι w t s := by
  have := card_S_pos (ι (Sum.inl 0))
  unfold sqK; have := sqQ0_nonneg ι w t s; positivity

lemma sqK_sum (w t) : ∑ s, sqK ι w t s = 1 := by
  have := card_S_pos (ι (Sum.inl 0))
  simp only [sqK, Finset.sum_add_distrib, ← Finset.sum_div, sqQ0_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- For `∑ x = 0`, `∑ K x = ∑ Q₀ x / 2`. -/
lemma sqK_lin (x : Fin 2 ⊕ A → Fin 2 ⊕ B → ℝ) (hx : ∑ w, ∑ t, x w t = 0) (s : S) :
    ∑ w, ∑ t, sqK ι w t s * x w t = (∑ w, ∑ t, sqQ0 ι w t s * x w t) / 2 := by
  simp only [sqK, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hx, mul_zero, add_zero,
    Finset.sum_div]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => by ring

/-- The block probability vectors: mass `2/d` on the block (shape `v`), `1/d` elsewhere. -/
noncomputable def blk {C : Type} [Fintype C] (v : Fin 2 → ℝ) : Fin 2 ⊕ C → ℝ
  | Sum.inl i => 2 / (2 + Fintype.card C) * v i
  | Sum.inr _ => 1 / (2 + Fintype.card C)

lemma blk_sum {C : Type} [Fintype C] (v : Fin 2 → ℝ) (hv : v 0 + v 1 = 1) :
    ∑ x, blk (C := C) v x = 1 := by
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, blk, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have : (0 : ℝ) < 2 + Fintype.card C := by positivity
  rw [← mul_add, hv]
  field_simp

lemma blk_pos {C : Type} [Fintype C] (v : Fin 2 → ℝ) (hv : ∀ i, 0 < v i) (x : Fin 2 ⊕ C) :
    0 < blk v x := by
  rcases x with i | c
  · simp only [blk]; have := hv i; positivity
  · simp only [blk]; positivity

/-- The block mixture of the two `(2,2,3)` roots agree. -/
lemma sq_mix_eq (s : S) :
    ∑ w, ∑ t, blk (C := A) c3p₁ w * blk (C := B) c3q₁ t * sqK ι w t s =
      ∑ w, ∑ t, blk (C := A) c3p₂ w * blk (C := B) c3q₂ t * sqK ι w t s := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  have e : ∀ w t, blk (C := A) c3p₁ w * blk (C := B) c3q₁ t * sqK ι w t s -
      blk (C := A) c3p₂ w * blk (C := B) c3q₂ t * sqK ι w t s =
      sqK ι w t s * (blk (C := A) c3p₁ w * blk (C := B) c3q₁ t -
        blk (C := A) c3p₂ w * blk (C := B) c3q₂ t) := fun w t => by ring
  simp_rw [e]
  have h1 : c3p₁ 0 + c3p₁ 1 = 1 := by norm_num [c3p₁]
  have h2 : c3p₂ 0 + c3p₂ 1 = 1 := by norm_num [c3p₂]
  have h3 : c3q₁ 0 + c3q₁ 1 = 1 := by norm_num [c3q₁]
  have h4 : c3q₂ 0 + c3q₂ 1 = 1 := by norm_num [c3q₂]
  rw [sqK_lin]
  · rw [sqQ0_decomp]
    have hr : ∀ r : Fin 3, ∑ i, ∑ j, Q3 r i j * (blk (C := A) c3p₁ (Sum.inl i) *
        blk (C := B) c3q₁ (Sum.inl j) - blk (C := A) c3p₂ (Sum.inl i) *
          blk (C := B) c3q₂ (Sum.inl j)) = 0 := by
      intro r
      have := c3_PS_eq r
      simp only [blk, Fin.sum_univ_two] at this ⊢
      linear_combination (2 / (2 + (Fintype.card A : ℝ)) * (2 / (2 + Fintype.card B))) * this
    have hb : ∀ b : B, ∑ i, (blk (C := A) c3p₁ (Sum.inl i) * blk (C := B) c3q₁ (Sum.inr b) -
        blk (C := A) c3p₂ (Sum.inl i) * blk (C := B) c3q₂ (Sum.inr b)) = 0 := by
      intro b
      simp only [blk, Fin.sum_univ_two]
      linear_combination (2 / (2 + (Fintype.card A : ℝ)) * (1 / (2 + Fintype.card B))) * (h1 - h2)
    have ha : ∀ a : A, ∑ t, (blk (C := A) c3p₁ (Sum.inr a) * blk (C := B) c3q₁ t -
        blk (C := A) c3p₂ (Sum.inr a) * blk (C := B) c3q₂ t) = 0 := by
      intro a
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, blk_sum _ h3, blk_sum _ h4]
      simp [blk]
    simp only [hr, hb, ha, mul_zero, Finset.sum_const_zero, add_zero, zero_div]
  · simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, blk_sum _ h1,
      blk_sum _ h2, blk_sum _ h3, blk_sum _ h4, sub_self]

/-- Local rigidity of the block model at the first root. -/
lemma sq_rigid (α : Fin 2 ⊕ A → ℝ) (β : Fin 2 ⊕ B → ℝ) (hα : ∑ w, α w = 0) (hβ : ∑ t, β t = 0)
    (h : ∀ s, ∑ w, ∑ t, sqK ι w t s * (α w * blk (C := B) c3q₁ t + blk (C := A) c3p₁ w * β t) = 0) :
    α = 0 ∧ β = 0 := by
  have h3 : c3q₁ 0 + c3q₁ 1 = 1 := by norm_num [c3q₁]
  have h1 : c3p₁ 0 + c3p₁ 1 = 1 := by norm_num [c3p₁]
  have hJ : ∑ w, ∑ t, (α w * blk (C := B) c3q₁ t + blk (C := A) c3p₁ w * β t) = 0 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, blk_sum _ h3,
      blk_sum _ h1, hα, hβ, mul_one, one_mul, add_zero]
  have h0 : ∀ s, ∑ w, ∑ t, sqQ0 ι w t s * (α w * blk (C := B) c3q₁ t + blk (C := A) c3p₁ w * β t) =
      0 := by
    intro s
    have := h s
    rw [sqK_lin ι _ hJ] at this
    linarith
  have hind : ∀ y y' : Fin 3 ⊕ (A ⊕ B), ind (ι y) (ι y') = if y = y' then 1 else 0 := by
    intro y y'; simp only [ind, ι.injective.eq_iff]
  -- the `A` rows: `α_a = 0`
  have hA : ∀ a : A, α (Sum.inr a) = 0 := by
    intro a
    have := h0 (ι (Sum.inr (Sum.inl a)))
    rw [sqQ0_decomp] at this
    simp only [hind, reduceCtorEq, if_false, zero_mul, Finset.sum_const_zero, zero_add,
      Sum.inr.injEq, Sum.inl.injEq, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true] at this
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, blk_sum _ h3, hβ] at this
    simpa using this
  have hα01 : α (Sum.inl 0) + α (Sum.inl 1) = 0 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two] at hα
    simpa [hA] using hα
  -- the `B` rows: `β_b = 0`
  have hB : ∀ b : B, β (Sum.inr b) = 0 := by
    intro b
    have := h0 (ι (Sum.inr (Sum.inr b)))
    rw [sqQ0_decomp] at this
    simp only [hind, reduceCtorEq, if_false, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
      Sum.inr.injEq, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Fin.sum_univ_two, blk] at this
    have hc : (0 : ℝ) < 2 + Fintype.card A := by positivity
    have e : α (Sum.inl 0) * (1 / (2 + ↑(Fintype.card B))) +
        2 / (2 + ↑(Fintype.card A)) * c3p₁ 0 * β (Sum.inr b) +
        (α (Sum.inl 1) * (1 / (2 + ↑(Fintype.card B))) +
          2 / (2 + ↑(Fintype.card A)) * c3p₁ 1 * β (Sum.inr b)) =
        (α (Sum.inl 0) + α (Sum.inl 1)) * (1 / (2 + ↑(Fintype.card B))) +
          2 / (2 + ↑(Fintype.card A)) * (c3p₁ 0 + c3p₁ 1) * β (Sum.inr b) := by ring
    rw [e, hα01, h1, zero_mul, zero_add, mul_one] at this
    have hne : (2 : ℝ) / (2 + Fintype.card A) ≠ 0 := by positivity
    exact (mul_eq_zero.mp this).resolve_left hne
  have hβ01 : β (Sum.inl 0) + β (Sum.inl 1) = 0 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two] at hβ
    simpa [hB] using hβ
  -- two of the three `Fin 3` rows (determinant `-στ/700 ≠ 0`)
  have hr : ∀ r : Fin 3, ∑ i, ∑ j, Q3 r i j * (α (Sum.inl i) * blk (C := B) c3q₁ (Sum.inl j) +
      blk (C := A) c3p₁ (Sum.inl i) * β (Sum.inl j)) = 0 := by
    intro r
    have := h0 (ι (Sum.inl r))
    rw [sqQ0_decomp] at this
    simpa [hind] using this
  have E0 := hr 0
  have E1 := hr 1
  simp only [Fin.sum_univ_two, blk, Q3, c3p₁, c3q₁] at E0 E1
  norm_num at E0 E1
  have ha1 : α (Sum.inl 1) = -α (Sum.inl 0) := by linarith
  have hb1 : β (Sum.inl 1) = -β (Sum.inl 0) := by linarith
  rw [ha1, hb1] at E0 E1
  set X := α (Sum.inl 0) * (2 / (2 + (Fintype.card B : ℝ)))
  set Y := 2 / (2 + (Fintype.card A : ℝ)) * β (Sum.inl 0)
  have hX : X = 0 := by
    simp only [X, Y] at E0 E1 ⊢
    nlinarith
  have hY : Y = 0 := by
    simp only [X, Y] at E0 E1 ⊢
    nlinarith
  have hcA : (2 : ℝ) / (2 + Fintype.card A) ≠ 0 := by positivity
  have hcB : (2 : ℝ) / (2 + Fintype.card B) ≠ 0 := by positivity
  have ha0 : α (Sum.inl 0) = 0 := (mul_eq_zero.mp hX).resolve_right hcB
  have hb0 : β (Sum.inl 0) = 0 := (mul_eq_zero.mp hY).resolve_left hcA
  refine ⟨funext fun w => ?_, funext fun t => ?_⟩
  · rcases w with i | a
    · fin_cases i
      · exact ha0
      · simp [ha1, ha0]
    · exact hA a
  · rcases t with j | b
    · fin_cases j
      · exact hb0
      · simp [hb1, hb0]
    · exact hB b

/-- Local rigidity of the block model at the second root (the second root is nonsingular too). -/
lemma sq_rigid₂ (α : Fin 2 ⊕ A → ℝ) (β : Fin 2 ⊕ B → ℝ) (hα : ∑ w, α w = 0) (hβ : ∑ t, β t = 0)
    (h : ∀ s, ∑ w, ∑ t, sqK ι w t s * (α w * blk (C := B) c3q₂ t + blk (C := A) c3p₂ w * β t) = 0) :
    α = 0 ∧ β = 0 := by
  have h3 : c3q₂ 0 + c3q₂ 1 = 1 := by norm_num [c3q₂]
  have h1 : c3p₂ 0 + c3p₂ 1 = 1 := by norm_num [c3p₂]
  have hJ : ∑ w, ∑ t, (α w * blk (C := B) c3q₂ t + blk (C := A) c3p₂ w * β t) = 0 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, blk_sum _ h3,
      blk_sum _ h1, hα, hβ, mul_one, one_mul, add_zero]
  have h0 : ∀ s, ∑ w, ∑ t, sqQ0 ι w t s * (α w * blk (C := B) c3q₂ t + blk (C := A) c3p₂ w * β t) =
      0 := by
    intro s
    have := h s
    rw [sqK_lin ι _ hJ] at this
    linarith
  have hind : ∀ y y' : Fin 3 ⊕ (A ⊕ B), ind (ι y) (ι y') = if y = y' then 1 else 0 := by
    intro y y'; simp only [ind, ι.injective.eq_iff]
  -- the `A` rows: `α_a = 0`
  have hA : ∀ a : A, α (Sum.inr a) = 0 := by
    intro a
    have := h0 (ι (Sum.inr (Sum.inl a)))
    rw [sqQ0_decomp] at this
    simp only [hind, reduceCtorEq, if_false, zero_mul, Finset.sum_const_zero, zero_add,
      Sum.inr.injEq, Sum.inl.injEq, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true] at this
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, blk_sum _ h3, hβ] at this
    simpa using this
  have hα01 : α (Sum.inl 0) + α (Sum.inl 1) = 0 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two] at hα
    simpa [hA] using hα
  -- the `B` rows: `β_b = 0`
  have hB : ∀ b : B, β (Sum.inr b) = 0 := by
    intro b
    have := h0 (ι (Sum.inr (Sum.inr b)))
    rw [sqQ0_decomp] at this
    simp only [hind, reduceCtorEq, if_false, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
      Sum.inr.injEq, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Fin.sum_univ_two, blk] at this
    have hc : (0 : ℝ) < 2 + Fintype.card A := by positivity
    have e : α (Sum.inl 0) * (1 / (2 + ↑(Fintype.card B))) +
        2 / (2 + ↑(Fintype.card A)) * c3p₂ 0 * β (Sum.inr b) +
        (α (Sum.inl 1) * (1 / (2 + ↑(Fintype.card B))) +
          2 / (2 + ↑(Fintype.card A)) * c3p₂ 1 * β (Sum.inr b)) =
        (α (Sum.inl 0) + α (Sum.inl 1)) * (1 / (2 + ↑(Fintype.card B))) +
          2 / (2 + ↑(Fintype.card A)) * (c3p₂ 0 + c3p₂ 1) * β (Sum.inr b) := by ring
    rw [e, hα01, h1, zero_mul, zero_add, mul_one] at this
    have hne : (2 : ℝ) / (2 + Fintype.card A) ≠ 0 := by positivity
    exact (mul_eq_zero.mp this).resolve_left hne
  have hβ01 : β (Sum.inl 0) + β (Sum.inl 1) = 0 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two] at hβ
    simpa [hB] using hβ
  -- two of the three `Fin 3` rows (determinant `-στ/700 ≠ 0`)
  have hr : ∀ r : Fin 3, ∑ i, ∑ j, Q3 r i j * (α (Sum.inl i) * blk (C := B) c3q₂ (Sum.inl j) +
      blk (C := A) c3p₂ (Sum.inl i) * β (Sum.inl j)) = 0 := by
    intro r
    have := h0 (ι (Sum.inl r))
    rw [sqQ0_decomp] at this
    simpa [hind] using this
  have E0 := hr 0
  have E1 := hr 1
  simp only [Fin.sum_univ_two, blk, Q3, c3p₂, c3q₂] at E0 E1
  norm_num at E0 E1
  have ha1 : α (Sum.inl 1) = -α (Sum.inl 0) := by linarith
  have hb1 : β (Sum.inl 1) = -β (Sum.inl 0) := by linarith
  rw [ha1, hb1] at E0 E1
  set X := α (Sum.inl 0) * (2 / (2 + (Fintype.card B : ℝ)))
  set Y := 2 / (2 + (Fintype.card A : ℝ)) * β (Sum.inl 0)
  have hX : X = 0 := by
    simp only [X, Y] at E0 E1 ⊢
    nlinarith
  have hY : Y = 0 := by
    simp only [X, Y] at E0 E1 ⊢
    nlinarith
  have hcA : (2 : ℝ) / (2 + Fintype.card A) ≠ 0 := by positivity
  have hcB : (2 : ℝ) / (2 + Fintype.card B) ≠ 0 := by positivity
  have ha0 : α (Sum.inl 0) = 0 := (mul_eq_zero.mp hX).resolve_right hcB
  have hb0 : β (Sum.inl 0) = 0 := (mul_eq_zero.mp hY).resolve_left hcA
  refine ⟨funext fun w => ?_, funext fun t => ?_⟩
  · rcases w with i | a
    · fin_cases i
      · exact ha0
      · simp [ha1, ha0]
    · exact hA a
  · rcases t with j | b
    · fin_cases j
      · exact hb0
      · simp [hb1, hb0]
    · exact hB b

end Square

lemma sum_sum_equiv' {α β α' β' : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    (e₁ : α ≃ α') (e₂ : β ≃ β') (F : α' → β' → ℝ) :
    ∑ a, ∑ b, F (e₁ a) (e₂ b) = ∑ x, ∑ y, F x y := by
  rw [show (∑ a, ∑ b, F (e₁ a) (e₂ b)) = ∑ a, ∑ y, F (e₁ a) y from
    Finset.sum_congr rfl (fun a _ => e₂.sum_comp (F (e₁ a)))]
  exact e₁.sum_comp (fun x => ∑ y, F x y)

/-- **Square cells (and above): a locally rigid model that is not pinned, on every domain with
`d_W, d_T ≥ 2` and `d_S ≥ d_W + d_T - 1`.**  The tangent map is injective at `M₁` (`Rigid`), yet a
second positive model has the same `P(S)`, `P_{W,T}(S)` and a different `P(W)`.  At
`d_S = d_W + d_T - 1` this is the multi-root phenomenon of the square cells (the second root is
transversal too; that this persists on an open set of models is NOT formalised here); for
`d_S ≥ d_W + d_T` such models exist but form a Lebesgue-null set (`collider_generic_pinned`). -/
theorem collider_square_witness (hW : 2 ≤ Fintype.card (D.Dom 0)) (hT : 2 ≤ Fintype.card (D.Dom 1))
    (hS : Fintype.card (D.Dom 0) + Fintype.card (D.Dom 1) ≤ Fintype.card (D.Dom 2) + 1) :
    ∃ M₁ : CausalModel colliderGraph D, M₁.IsPositive ∧ Rigid (colK M₁) (colPW M₁) (colPT M₁) ∧
      ¬ PinnedAt colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ M₁ ∧
      ¬ PinnedAt colliderGraph D colliderInputs ({0, 1} : Finset (Fin 3)) ∅ M₁ := by
  let A := Fin (Fintype.card (D.Dom 0) - 2)
  let B := Fin (Fintype.card (D.Dom 1) - 2)
  let eW : (Fin 2 ⊕ A) ≃ D.Dom 0 := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_fin, A]; omega)
  let eT : (Fin 2 ⊕ B) ≃ D.Dom 1 := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_fin, B]; omega)
  let ι : Fin 3 ⊕ (A ⊕ B) ↪ D.Dom 2 := Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_sum, Fintype.card_fin, A, B]; omega))
  let K : D.Dom 0 → D.Dom 1 → D.Dom 2 → ℝ := fun w t s => sqK ι (eW.symm w) (eT.symm t) s
  have hK : ∀ w t s, 0 < K w t s := fun w t s => sqK_pos ι _ _ _
  have hKs : ∀ w t, ∑ s, K w t s = 1 := fun w t => sqK_sum ι _ _
  have hp1 : c3p₁ 0 + c3p₁ 1 = 1 := by norm_num [c3p₁]
  have hp2 : c3p₂ 0 + c3p₂ 1 = 1 := by norm_num [c3p₂]
  have hq1 : c3q₁ 0 + c3q₁ 1 = 1 := by norm_num [c3q₁]
  have hq2 : c3q₂ 0 + c3q₂ 1 = 1 := by norm_num [c3q₂]
  have dW : ∀ v : Fin 2 → ℝ, (∀ i, 0 < v i) → v 0 + v 1 = 1 →
      IsDist (fun w => blk (C := A) v (eW.symm w)) := fun v hv hs =>
    ⟨fun w => blk_pos v hv _, (eW.symm.sum_comp (blk (C := A) v)).trans (blk_sum v hs)⟩
  have dT : ∀ v : Fin 2 → ℝ, (∀ i, 0 < v i) → v 0 + v 1 = 1 →
      IsDist (fun t => blk (C := B) v (eT.symm t)) := fun v hv hs =>
    ⟨fun t => blk_pos v hv _, (eT.symm.sum_comp (blk (C := B) v)).trans (blk_sum v hs)⟩
  have pos1 : ∀ i, 0 < c3p₁ i := by intro i; fin_cases i <;> norm_num [c3p₁]
  have pos2 : ∀ i, 0 < c3p₂ i := by intro i; fin_cases i <;> norm_num [c3p₂]
  have pos3 : ∀ i, 0 < c3q₁ i := by intro i; fin_cases i <;> norm_num [c3q₁]
  have pos4 : ∀ i, 0 < c3q₂ i := by intro i; fin_cases i <;> norm_num [c3q₂]
  let θ := mkParams K hK hKs _ _ (dW c3p₁ pos1 hp1) (dT c3q₁ pos3 hq1)
  have eK : colK θ.model = K := funext fun w => funext fun t => funext fun s =>
    ColParams.colK_model θ w t s
  have eP : colPW θ.model = fun w => blk (C := A) c3p₁ (eW.symm w) :=
    funext fun w => ColParams.colPW_model θ w
  have eQ : colPT θ.model = fun t => blk (C := B) c3q₁ (eT.symm t) :=
    funext fun t => ColParams.colPT_model θ t
  have hnot : ¬ PinnedAt colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ θ.model := by
    rw [pinned_PW_iff_fibre θ.model_isPositive, eK, eP, eQ]
    intro hfib
    have himg : colImg K (fun w => blk (C := A) c3p₂ (eW.symm w))
        (fun t => blk (C := B) c3q₂ (eT.symm t)) =
        colImg K (fun w => blk (C := A) c3p₁ (eW.symm w)) (fun t => blk (C := B) c3q₁ (eT.symm t)) := by
      funext s
      simp only [colImg, K]
      rw [sum_sum_equiv' eW.symm eT.symm
          (fun x y => blk (C := A) c3p₂ x * blk (C := B) c3q₂ y * sqK ι x y s),
        sum_sum_equiv' eW.symm eT.symm
          (fun x y => blk (C := A) c3p₁ x * blk (C := B) c3q₁ y * sqK ι x y s)]
      exact (sq_mix_eq ι s).symm
    have := congrFun (hfib _ _ (dW c3p₂ pos2 hp2) (dT c3q₂ pos4 hq2) himg) (eW (Sum.inl 0))
    simp only [Equiv.symm_apply_apply, blk, c3p₁, c3p₂] at this
    have hc : (0 : ℝ) < 2 / (2 + Fintype.card A) := by positivity
    norm_num at this
    nlinarith
  refine ⟨θ.model, θ.model_isPositive, ?_, hnot,
    not_pinned_PWT_of_not_pinned_PW θ.model_isPositive hnot⟩
  rw [eK, eP, eQ]
  intro α β hα hβ h
  have hα' : ∑ x, α (eW x) = 0 := by rw [eW.sum_comp]; exact hα
  have hβ' : ∑ y, β (eT y) = 0 := by rw [eT.sum_comp]; exact hβ
  have h' : ∀ s, ∑ x, ∑ y, sqK ι x y s * (α (eW x) * blk (C := B) c3q₁ y +
      blk (C := A) c3p₁ x * β (eT y)) = 0 := by
    intro s
    have := h s
    rw [← sum_sum_equiv' eW.symm eT.symm (fun x y => sqK ι x y s * (α (eW x) * blk (C := B) c3q₁ y +
      blk (C := A) c3p₁ x * β (eT y)))]
    simpa only [Equiv.apply_symm_apply, K] using this
  obtain ⟨h1, h2⟩ := sq_rigid ι _ _ hα' hβ' h'
  refine ⟨funext fun w => ?_, funext fun t => ?_⟩
  · have := congrFun h1 (eW.symm w); simpa using this
  · have := congrFun h2 (eT.symm t); simpa using this

/-! ### A pinned model at every `d_S ≥ d_W + d_T - 1` (the "reporter")

`S` reports `W` (with probability `1/4`, coding `w₀` as `none`) or `T` (likewise), and is otherwise
uniform.  `P(S)` is then affine and injective in `(P(W), P(T))`, so the fibre is a point.  At the
square cells this shows that non-identifiability is not universal there: both pinned
(`collider_reporter_pinned`) and non-pinned (`collider_square_witness`) positive models exist. -/

section Reporter

/-- Report code of `w` (`w₀ ↦ none`). -/
noncomputable def rW (w : D.Dom 0) :
    Option ({w : D.Dom 0 // w ≠ phaseBase D 0} ⊕ {t : D.Dom 1 // t ≠ phaseBase D 1}) :=
  if h : w = phaseBase D 0 then none else some (Sum.inl ⟨w, h⟩)

/-- Report code of `t` (`t₀ ↦ none`). -/
noncomputable def rT (t : D.Dom 1) :
    Option ({w : D.Dom 0 // w ≠ phaseBase D 0} ⊕ {t : D.Dom 1 // t ≠ phaseBase D 1}) :=
  if h : t = phaseBase D 1 then none else some (Sum.inr ⟨t, h⟩)

lemma rW_eq_iff (w' : D.Dom 0) (w : {w : D.Dom 0 // w ≠ phaseBase D 0}) :
    rW w' = some (Sum.inl w) ↔ w' = w.1 := by
  unfold rW
  split_ifs with h
  · simp only [reduceCtorEq, false_iff]; rintro rfl; exact w.2 h
  · simp only [Option.some.injEq, Sum.inl.injEq]
    constructor
    · intro e; rw [← e]
    · intro e; subst e; rfl

lemma rT_ne_inl (t : D.Dom 1) (w : {w : D.Dom 0 // w ≠ phaseBase D 0}) :
    rT t ≠ some (Sum.inl w) := by
  unfold rT; split_ifs <;> simp

lemma rT_eq_iff (t' : D.Dom 1) (t : {t : D.Dom 1 // t ≠ phaseBase D 1}) :
    rT t' = some (Sum.inr t) ↔ t' = t.1 := by
  unfold rT
  split_ifs with h
  · simp only [reduceCtorEq, false_iff]; rintro rfl; exact t.2 h
  · simp only [Option.some.injEq, Sum.inr.injEq]
    constructor
    · intro e; rw [← e]
    · intro e; subst e; rfl

lemma rW_ne_inr (w : D.Dom 0) (t : {t : D.Dom 1 // t ≠ phaseBase D 1}) :
    rW w ≠ some (Sum.inr t) := by
  unfold rW; split_ifs <;> simp

variable (ι : Option ({w : D.Dom 0 // w ≠ phaseBase D 0} ⊕ {t : D.Dom 1 // t ≠ phaseBase D 1}) ↪
  D.Dom 2)

/-- The reporter kernel. -/
noncomputable def repK (w : D.Dom 0) (t : D.Dom 1) (s : D.Dom 2) : ℝ :=
  (ind s (ι (rW w)) + ind s (ι (rT t))) / 4 + 1 / (2 * Fintype.card (D.Dom 2))

lemma repK_pos (w t s) : 0 < repK ι w t s := by
  have := card_S_pos s
  have := ind_nonneg s (ι (rW w)); have := ind_nonneg s (ι (rT t))
  unfold repK; positivity

lemma repK_sum (w t) : ∑ s, repK ι w t s = 1 := by
  have := card_S_pos (ι none)
  simp only [repK, Finset.sum_add_distrib, ← Finset.sum_div, sum_ind, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

lemma repK_mix (p : D.Dom 0 → ℝ) (q : D.Dom 1 → ℝ) (hp : ∑ w, p w = 1) (hq : ∑ t, q t = 1)
    (s : D.Dom 2) :
    colImg (repK ι) p q s = (∑ w, p w * ind s (ι (rW w)) + ∑ t, q t * ind s (ι (rT t))) / 4 +
      1 / (2 * Fintype.card (D.Dom 2)) := by
  simp only [colImg, repK]
  have e : ∀ w t, p w * q t * ((ind s (ι (rW w)) + ind s (ι (rT t))) / 4 +
      1 / (2 * Fintype.card (D.Dom 2))) = (p w * ind s (ι (rW w))) * q t / 4 +
      p w * (q t * ind s (ι (rT t))) / 4 + p w * q t * (1 / (2 * Fintype.card (D.Dom 2))) :=
    fun w t => by ring
  have hpq : ∑ x, ∑ y, p x * q y = 1 := by simp_rw [← Finset.mul_sum, hq, mul_one, hp]
  simp_rw [e, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul, hq, hp,
    mul_one, one_mul]
  rw [hpq]
  ring

lemma repK_eval_W (p : D.Dom 0 → ℝ) (q : D.Dom 1 → ℝ) (hp : ∑ w, p w = 1) (hq : ∑ t, q t = 1)
    (w : {w : D.Dom 0 // w ≠ phaseBase D 0}) :
    colImg (repK ι) p q (ι (some (Sum.inl w))) = p w.1 / 4 + 1 / (2 * Fintype.card (D.Dom 2)) := by
  rw [repK_mix ι p q hp hq]
  have h1 : ∑ w', p w' * ind (ι (some (Sum.inl w))) (ι (rW w')) = p w.1 := by
    rw [Finset.sum_eq_single w.1]
    · simp only [ind, ι.injective.eq_iff]
      rw [if_pos ((rW_eq_iff w.1 w).2 rfl).symm, mul_one]
    · intro b _ hb
      simp only [ind, ι.injective.eq_iff]
      rw [if_neg (fun e => hb ((rW_eq_iff b w).1 e.symm)), mul_zero]
    · simp
  have h2 : ∑ t, q t * ind (ι (some (Sum.inl w))) (ι (rT t)) = 0 :=
    Finset.sum_eq_zero fun t _ => by
      simp only [ind, ι.injective.eq_iff]
      rw [if_neg (fun e => rT_ne_inl t w e.symm), mul_zero]
  rw [h1, h2, add_zero]

lemma repK_eval_T (p : D.Dom 0 → ℝ) (q : D.Dom 1 → ℝ) (hp : ∑ w, p w = 1) (hq : ∑ t, q t = 1)
    (t : {t : D.Dom 1 // t ≠ phaseBase D 1}) :
    colImg (repK ι) p q (ι (some (Sum.inr t))) = q t.1 / 4 + 1 / (2 * Fintype.card (D.Dom 2)) := by
  rw [repK_mix ι p q hp hq]
  have h1 : ∑ t', q t' * ind (ι (some (Sum.inr t))) (ι (rT t')) = q t.1 := by
    rw [Finset.sum_eq_single t.1]
    · simp only [ind, ι.injective.eq_iff]
      rw [if_pos ((rT_eq_iff t.1 t).2 rfl).symm, mul_one]
    · intro b _ hb
      simp only [ind, ι.injective.eq_iff]
      rw [if_neg (fun e => hb ((rT_eq_iff b t).1 e.symm)), mul_zero]
    · simp
  have h2 : ∑ w, p w * ind (ι (some (Sum.inr t))) (ι (rW w)) = 0 :=
    Finset.sum_eq_zero fun w _ => by
      simp only [ind, ι.injective.eq_iff]
      rw [if_neg (fun e => rW_ne_inr w t e.symm), mul_zero]
  rw [h1, h2, zero_add]

/-- Two normalised vectors agreeing off one coordinate are equal. -/
lemma eq_of_eq_off {α : Type} [Fintype α] [DecidableEq α] (x₀ : α) {f g : α → ℝ}
    (hf : ∑ x, f x = 1) (hg : ∑ x, g x = 1) (h : ∀ y : {x // x ≠ x₀}, f y.1 = g y.1) : f = g := by
  rw [← dec_restrict x₀ f hf, ← dec_restrict x₀ g hg]
  congr 1
  funext y; exact h y

/-- The reporter fibre is a single point (among all normalised real `(p', q')`). -/
lemma repK_unique (p p' : D.Dom 0 → ℝ) (q q' : D.Dom 1 → ℝ) (hp : ∑ w, p w = 1)
    (hp' : ∑ w, p' w = 1) (hq : ∑ t, q t = 1) (hq' : ∑ t, q' t = 1)
    (h : colImg (repK ι) p' q' = colImg (repK ι) p q) : p' = p ∧ q' = q := by
  refine ⟨eq_of_eq_off (phaseBase D 0) hp' hp fun w => ?_,
    eq_of_eq_off (phaseBase D 1) hq' hq fun t => ?_⟩
  · have := congrFun h (ι (some (Sum.inl w)))
    rw [repK_eval_W ι _ _ hp' hq', repK_eval_W ι _ _ hp hq] at this
    linarith
  · have := congrFun h (ι (some (Sum.inr t)))
    rw [repK_eval_T ι _ _ hp' hq', repK_eval_T ι _ _ hp hq] at this
    linarith

lemma repK_at_W (w : {w : D.Dom 0 // w ≠ phaseBase D 0}) (w' : D.Dom 0) (t : D.Dom 1) :
    repK ι w' t (ι (some (Sum.inl w))) =
      (if w' = w.1 then (1 : ℝ) / 4 else 0) + 1 / (2 * Fintype.card (D.Dom 2)) := by
  simp only [repK, ind, ι.injective.eq_iff]
  rw [if_neg (show ¬ (some (Sum.inl w) = rT t) from fun e => rT_ne_inl t w e.symm)]
  by_cases h : w' = w.1
  · rw [if_pos (show some (Sum.inl w) = rW w' from ((rW_eq_iff w' w).2 h).symm), if_pos h]; ring
  · rw [if_neg (show ¬ (some (Sum.inl w) = rW w') from fun e => h ((rW_eq_iff w' w).1 e.symm)),
      if_neg h]; ring

lemma repK_at_T (t : {t : D.Dom 1 // t ≠ phaseBase D 1}) (w : D.Dom 0) (t' : D.Dom 1) :
    repK ι w t' (ι (some (Sum.inr t))) =
      (if t' = t.1 then (1 : ℝ) / 4 else 0) + 1 / (2 * Fintype.card (D.Dom 2)) := by
  simp only [repK, ind, ι.injective.eq_iff]
  rw [if_neg (show ¬ (some (Sum.inr t) = rW w) from fun e => rW_ne_inr w t e.symm)]
  by_cases h : t' = t.1
  · rw [if_pos (show some (Sum.inr t) = rT t' from ((rT_eq_iff t' t).2 h).symm), if_pos h]; ring
  · rw [if_neg (show ¬ (some (Sum.inr t) = rT t') from fun e => h ((rT_eq_iff t' t).1 e.symm)),
      if_neg h]; ring

/-- Linear form of the reporter at a `W`-report outcome. -/
lemma repK_lin_W (x : D.Dom 0 → D.Dom 1 → ℝ) (hx : ∑ w, ∑ t, x w t = 0)
    (w : {w : D.Dom 0 // w ≠ phaseBase D 0}) :
    ∑ w', ∑ t, repK ι w' t (ι (some (Sum.inl w))) * x w' t = (∑ t, x w.1 t) / 4 := by
  have e : ∀ w' t, repK ι w' t (ι (some (Sum.inl w))) * x w' t =
      (if w' = w.1 then x w' t / 4 else 0) + 1 / (2 * Fintype.card (D.Dom 2)) * x w' t := by
    intro w' t; rw [repK_at_W ι w]; split_ifs <;> ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, hx, mul_zero, add_zero]
  rw [Finset.sum_eq_single w.1 (fun b _ hb => by simp [hb]) (by simp)]
  simp [Finset.sum_div]

/-- Linear form of the reporter at a `T`-report outcome. -/
lemma repK_lin_T (x : D.Dom 0 → D.Dom 1 → ℝ) (hx : ∑ w, ∑ t, x w t = 0)
    (t : {t : D.Dom 1 // t ≠ phaseBase D 1}) :
    ∑ w, ∑ t', repK ι w t' (ι (some (Sum.inr t))) * x w t' = (∑ w, x w t.1) / 4 := by
  have e : ∀ w t', repK ι w t' (ι (some (Sum.inr t))) * x w t' =
      (if t' = t.1 then x w t' / 4 else 0) + 1 / (2 * Fintype.card (D.Dom 2)) * x w t' := by
    intro w t'; rw [repK_at_T ι t]; split_ifs <;> ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, hx, mul_zero, add_zero]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single t.1 (fun b _ hb => by simp [hb]) (by simp)]
  simp

lemma eq_zero_of_eq_off {α : Type} [Fintype α] [DecidableEq α] (x₀ : α) {f : α → ℝ}
    (hf : ∑ x, f x = 0) (h : ∀ y : {x // x ≠ x₀}, f y.1 = 0) : f = 0 := by
  have h0 : f x₀ = 0 := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ x₀, Finset.sum_eq_zero fun y _ => h y, add_zero] at hf
    exact hf
  funext x
  by_cases hx : x = x₀
  · rw [hx, h0]; rfl
  · exact h ⟨x, hx⟩

end Reporter

/-- **A pinned positive model on every domain with `d_S ≥ d_W + d_T - 1`** (any `d_W, d_T ≥ 1`).
In particular pinning is not exceptional at the square cells, and at the boundary
`min(d_W, d_T) = 1` the threshold `d_S ≥ d_W + d_T - 1` is attained. -/
theorem collider_reporter_pinned
    (hS : Fintype.card (D.Dom 0) + Fintype.card (D.Dom 1) ≤ Fintype.card (D.Dom 2) + 1) :
    ∃ M₁ : CausalModel colliderGraph D, M₁.IsPositive ∧
      PinnedAt colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ M₁ ∧
      PinnedAt colliderGraph D colliderInputs ({0, 1} : Finset (Fin 3)) ∅ M₁ := by
  let ι : Option ({w : D.Dom 0 // w ≠ phaseBase D 0} ⊕ {t : D.Dom 1 // t ≠ phaseBase D 1}) ↪
      D.Dom 2 := Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_option, Fintype.card_sum, card_ne]
    have : 1 ≤ Fintype.card (D.Dom 0) := Fintype.card_pos
    have : 1 ≤ Fintype.card (D.Dom 1) := Fintype.card_pos
    omega))
  let u0 : D.Dom 0 → ℝ := fun _ => ((Fintype.card (D.Dom 0) : ℝ))⁻¹
  let u1 : D.Dom 1 → ℝ := fun _ => ((Fintype.card (D.Dom 1) : ℝ))⁻¹
  have hu0 : IsDist u0 := ⟨fun _ => by positivity, by
    simp only [u0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (Fintype.card (D.Dom 0) : ℝ) ≠ 0 := by positivity
    field_simp⟩
  have hu1 : IsDist u1 := ⟨fun _ => by positivity, by
    simp only [u1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (Fintype.card (D.Dom 1) : ℝ) ≠ 0 := by positivity
    field_simp⟩
  let θ := mkParams (repK ι) (repK_pos ι) (repK_sum ι) u0 u1 hu0 hu1
  have eK : colK θ.model = repK ι := funext fun w => funext fun t => funext fun s =>
    ColParams.colK_model θ w t s
  have eP : colPW θ.model = u0 := funext fun w => ColParams.colPW_model θ w
  have eQ : colPT θ.model = u1 := funext fun t => ColParams.colPT_model θ t
  have key : ∀ p' q', IsDist p' → IsDist q' →
      colImg (colK θ.model) p' q' = colImg (colK θ.model) (colPW θ.model) (colPT θ.model) →
        p' = colPW θ.model ∧ q' = colPT θ.model := by
    intro p' q' hp' hq' h
    rw [eK, eP, eQ] at h
    rw [eP, eQ]
    exact repK_unique ι _ _ _ _ hu0.2 hp'.2 hu1.2 hq'.2 h
  exact ⟨θ.model, θ.model_isPositive,
    (pinned_PW_iff_fibre θ.model_isPositive).2 fun p' q' hp' hq' h => (key p' q' hp' hq' h).1,
    (pinned_PWT_iff_fibre θ.model_isPositive).2 key⟩

/-- **Below `d_T`, `P(W,T)` is pinned at NO positive model** (`d_S < d_T`): a kernel direction of
`β ↦ K(p βᵀ)` moves `P(T)` inside the fibre. -/
theorem collider_not_pinned_PWT_of_lt_T (h : Fintype.card (D.Dom 2) < Fintype.card (D.Dom 1))
    {M₁ : CausalModel colliderGraph D} (hpos : M₁.IsPositive) :
    ¬ PinnedAt colliderGraph D colliderInputs ({0, 1} : Finset (Fin 3)) ∅ M₁ := by
  set K := colK M₁
  set p := colPW M₁
  set q := colPT M₁
  let A : Option {s : D.Dom 2 // s ≠ phaseBase D 2} → D.Dom 1 → ℝ
    | none, _ => 1
    | some s, t => ∑ w, K w t s.1 * p w
  have hc : Fintype.card (Option {s : D.Dom 2 // s ≠ phaseBase D 2}) < Fintype.card (D.Dom 1) := by
    simp only [Fintype.card_option, card_ne]
    have : 1 ≤ Fintype.card (D.Dom 2) := Fintype.card_pos
    omega
  obtain ⟨β, hβ0, hβ⟩ := exists_ne_zero_kernel A hc
  have hsum : ∑ t, β t = 0 := by simpa [A] using hβ none
  have hp1 : ∑ w, p w = 1 := (colPW_isDist hpos).2
  have hrow : ∀ s, ∑ w, ∑ t, K w t s * (p w * β t) = 0 := by
    refine row_of_others K (col_sum_K M₁) _ ?_ (phaseBase D 2) fun s hs => ?_
    · simp only [← Finset.mul_sum, hsum, mul_zero, Finset.sum_const_zero]
    · have := hβ (some ⟨s, hs⟩)
      simp only [A] at this
      rw [← this, Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ => by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun w _ => by ring
  obtain ⟨ε, hε, hqε⟩ := exists_pos_step q β (colPT_isDist hpos).1
  rw [pinned_PWT_iff_fibre hpos]
  intro hfib
  have hd : IsDist (fun t => q t + ε * β t) := by
    refine ⟨hqε, ?_⟩
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, add_zero]
    exact (colPT_isDist hpos).2
  have himg : colImg K p (fun t => q t + ε * β t) = colImg K p q := by
    funext s
    simp only [colImg]
    have := hrow s
    have e : ∀ w t, p w * (q t + ε * β t) * K w t s =
        p w * q t * K w t s + ε * (K w t s * (p w * β t)) := fun w t => by ring
    simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, this, mul_zero, add_zero]
  have := (hfib p _ (colPW_isDist hpos) hd himg).2
  apply hβ0
  funext t
  have ht := congrFun this t
  have : ε * β t = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_left hε.ne'

/-- With `d_W = 1`, `P(W)` is pinned at every positive model (trivially). -/
theorem collider_pinned_PW_of_card_one (hW : Fintype.card (D.Dom 0) = 1)
    {M₁ : CausalModel colliderGraph D} (hpos : M₁.IsPositive) :
    PinnedAt colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ M₁ := by
  rw [pinned_PW_iff_fibre hpos]
  intro p' q' hp' _ _
  refine eq_of_eq_off (phaseBase D 0) hp'.2 (col_sum_PW M₁) fun y => ?_
  exfalso
  exact y.2 (Fintype.card_le_one_iff.1 hW.le _ _)

/-! ## The collider law -/

/-- **The collider law** (`d_W, d_T ≥ 2`; write `n = d_S - 1`, `a = d_W - 1`, `b = d_T - 1`).
0. Universal fixed-domain identifiability (`PGIdentifiableOn`) fails on *every* such domain, so the
   law is about generic models.
1. `d_S ≥ d_W + d_T` (`n > a + b`): for Lebesgue-a.e. parameter point (affine chart, whose positive
   part has positive measure) `P(W)` and `P(W,T)` are pinned.
2. `d_S = d_W + d_T - 1` (square cells): there is a positive, locally rigid (Jacobian-injective)
   model at which neither `P(W)` nor `P(W,T)` is pinned (a second positive fibre point; its
   transversality is a sympy check, not formalised), and also a
   positive model at which both are pinned.
3. `d_S ≤ d_W + d_T - 2`: no model is locally rigid.
4. `d_S < d_W`: `P(W)` is pinned at no positive model (likewise `P(W,T)` for `d_S < d_T`). -/
theorem collider_law (hW : 2 ≤ Fintype.card (D.Dom 0)) (hT : 2 ≤ Fintype.card (D.Dom 1)) :
    ¬ PGIdentifiableOn colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ ∧
    (Fintype.card (D.Dom 0) + Fintype.card (D.Dom 1) ≤ Fintype.card (D.Dom 2) →
      0 < volume (ChartPos D) ∧
      ∀ᵐ ξ ∂(volume : Measure (ChartIdx D → ℝ)), ∀ M₁ : CausalModel colliderGraph D,
        M₁.IsPositive → (∀ w t, colK M₁ w t = chK ξ w t) → colPW M₁ = chP ξ → colPT M₁ = chQ ξ →
          PinnedAt colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ M₁ ∧
          PinnedAt colliderGraph D colliderInputs ({0, 1} : Finset (Fin 3)) ∅ M₁) ∧
    (Fintype.card (D.Dom 2) + 1 = Fintype.card (D.Dom 0) + Fintype.card (D.Dom 1) →
      (∃ M₁ : CausalModel colliderGraph D, M₁.IsPositive ∧ Rigid (colK M₁) (colPW M₁) (colPT M₁) ∧
        ¬ PinnedAt colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ M₁ ∧
        ¬ PinnedAt colliderGraph D colliderInputs ({0, 1} : Finset (Fin 3)) ∅ M₁) ∧
      (∃ M₁ : CausalModel colliderGraph D, M₁.IsPositive ∧
        PinnedAt colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ M₁ ∧
        PinnedAt colliderGraph D colliderInputs ({0, 1} : Finset (Fin 3)) ∅ M₁)) ∧
    (Fintype.card (D.Dom 2) + 2 ≤ Fintype.card (D.Dom 0) + Fintype.card (D.Dom 1) →
      ∀ M₁ : CausalModel colliderGraph D, ¬ Rigid (colK M₁) (colPW M₁) (colPT M₁)) ∧
    (Fintype.card (D.Dom 2) < Fintype.card (D.Dom 0) → ∀ M₁ : CausalModel colliderGraph D,
      M₁.IsPositive → ¬ PinnedAt colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ M₁) ∧
    (Fintype.card (D.Dom 2) < Fintype.card (D.Dom 1) → ∀ M₁ : CausalModel colliderGraph D,
      M₁.IsPositive → ¬ PinnedAt colliderGraph D colliderInputs ({0, 1} : Finset (Fin 3)) ∅ M₁) :=
  ⟨collider_not_PGIdOn_of_two_le hW,
    fun h => ⟨volume_chartPos_pos, collider_generic_pinned h⟩,
    fun h => ⟨collider_square_witness hW hT (by omega), collider_reporter_pinned (by omega)⟩,
    fun h M₁ => not_rigid_of_le h _ (col_sum_K M₁) _ _ (col_sum_PW M₁) (col_sum_PT M₁),
    fun h _ hpos => collider_not_pinned_of_lt h hpos,
    fun h _ hpos => collider_not_pinned_PWT_of_lt_T h hpos⟩

/-- **Boundary `min(d_W, d_T) = 1` (correction to the conjectured threshold).**  The Segre factor is
then a point (`C(a+b, a) = 1`), the system is linear, and the threshold drops to
`d_S ≥ d_W + d_T - 1`:
* `d_T = 1`: `P(W)` and `P(W,T)` are pinned at some positive model iff `d_S ≥ d_W`; for `d_S < d_W`
  at no positive model.
* `d_W = 1`: `P(W)` is pinned at every positive model; `P(W,T)` is pinned at some positive model
  when `d_S ≥ d_T`, and at none when `d_S < d_T`. -/
theorem collider_law_boundary :
    (Fintype.card (D.Dom 1) = 1 →
      (Fintype.card (D.Dom 0) ≤ Fintype.card (D.Dom 2) → ∃ M₁ : CausalModel colliderGraph D,
        M₁.IsPositive ∧ PinnedAt colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ M₁ ∧
        PinnedAt colliderGraph D colliderInputs ({0, 1} : Finset (Fin 3)) ∅ M₁) ∧
      (Fintype.card (D.Dom 2) < Fintype.card (D.Dom 0) → ∀ M₁ : CausalModel colliderGraph D,
        M₁.IsPositive → ¬ PinnedAt colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ M₁)) ∧
    (Fintype.card (D.Dom 0) = 1 →
      (∀ M₁ : CausalModel colliderGraph D, M₁.IsPositive →
        PinnedAt colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ M₁) ∧
      (Fintype.card (D.Dom 1) ≤ Fintype.card (D.Dom 2) → ∃ M₁ : CausalModel colliderGraph D,
        M₁.IsPositive ∧ PinnedAt colliderGraph D colliderInputs ({0, 1} : Finset (Fin 3)) ∅ M₁) ∧
      (Fintype.card (D.Dom 2) < Fintype.card (D.Dom 1) → ∀ M₁ : CausalModel colliderGraph D,
        M₁.IsPositive → ¬ PinnedAt colliderGraph D colliderInputs ({0, 1} : Finset (Fin 3)) ∅ M₁)) :=
  ⟨fun hT => ⟨fun h => collider_reporter_pinned (by omega),
      fun h _ hpos => collider_not_pinned_of_lt h hpos⟩,
    fun hW => ⟨fun _ hpos => collider_pinned_PW_of_card_one hW hpos,
      fun h => (collider_reporter_pinned (by omega)).imp fun _ h' => ⟨h'.1, h'.2.2⟩,
      fun h _ hpos => collider_not_pinned_PWT_of_lt_T h hpos⟩⟩

/-- Every point of the positive chart region is the chart of a positive model (so the a.e.
statement `collider_generic_pinned` is about actual models). -/
theorem chartPos_realised {ξ : ChartIdx D → ℝ} (hξ : ξ ∈ ChartPos D) :
    ∃ M₁ : CausalModel colliderGraph D, M₁.IsPositive ∧ (∀ w t, colK M₁ w t = chK ξ w t) ∧
      colPW M₁ = chP ξ ∧ colPT M₁ = chQ ξ := by
  let θ := mkParams (fun w t s => chK ξ w t s) hξ.1 (fun w t => dec_sum _ _) (chP ξ) (chQ ξ)
    ⟨hξ.2.1, dec_sum _ _⟩ ⟨hξ.2.2, dec_sum _ _⟩
  exact ⟨θ.model, θ.model_isPositive, fun w t => funext fun s => ColParams.colK_model θ w t s,
    funext fun w => ColParams.colPW_model θ w, funext fun t => ColParams.colPT_model θ t⟩

/-- **Witness for the sharp criterion and for rigidity** on every domain with `d_S ≥ d_W + d_T - 1`:
the reporter model is positive, satisfies the hypothesis of `collider_pinned_of_sharp`, and is
`Rigid`. -/
theorem collider_sharp_witness
    (hS : Fintype.card (D.Dom 0) + Fintype.card (D.Dom 1) ≤ Fintype.card (D.Dom 2) + 1) :
    ∃ M₁ : CausalModel colliderGraph D, M₁.IsPositive ∧
      (∀ q' : D.Dom 1 → ℝ, IsDist q' → ∀ (α : D.Dom 0 → ℝ) (c : ℝ), ∑ w, α w = 0 →
        (∀ s, ∑ w, ∑ t, colK M₁ w t s * (α w * q' t + c * (colPW M₁ w * (q' t - colPT M₁ t))) = 0) →
          α = 0 ∧ (c = 0 ∨ q' = colPT M₁)) ∧
      Rigid (colK M₁) (colPW M₁) (colPT M₁) := by
  let ι : Option ({w : D.Dom 0 // w ≠ phaseBase D 0} ⊕ {t : D.Dom 1 // t ≠ phaseBase D 1}) ↪
      D.Dom 2 := Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_option, Fintype.card_sum, card_ne]
    have : 1 ≤ Fintype.card (D.Dom 0) := Fintype.card_pos
    have : 1 ≤ Fintype.card (D.Dom 1) := Fintype.card_pos
    omega))
  let u0 : D.Dom 0 → ℝ := fun _ => ((Fintype.card (D.Dom 0) : ℝ))⁻¹
  let u1 : D.Dom 1 → ℝ := fun _ => ((Fintype.card (D.Dom 1) : ℝ))⁻¹
  have hu0 : IsDist u0 := ⟨fun _ => by positivity, by
    simp only [u0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (Fintype.card (D.Dom 0) : ℝ) ≠ 0 := by positivity
    field_simp⟩
  have hu1 : IsDist u1 := ⟨fun _ => by positivity, by
    simp only [u1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (Fintype.card (D.Dom 1) : ℝ) ≠ 0 := by positivity
    field_simp⟩
  let θ := mkParams (repK ι) (repK_pos ι) (repK_sum ι) u0 u1 hu0 hu1
  have eK : colK θ.model = repK ι := funext fun w => funext fun t => funext fun s =>
    ColParams.colK_model θ w t s
  have eP : colPW θ.model = u0 := funext fun w => ColParams.colPW_model θ w
  have eQ : colPT θ.model = u1 := funext fun t => ColParams.colPT_model θ t
  refine ⟨θ.model, θ.model_isPositive, ?_, ?_⟩
  · rw [eK, eP, eQ]
    intro q' hq' α c hα h
    set x : D.Dom 0 → D.Dom 1 → ℝ := fun w t => α w * q' t + c * (u0 w * (q' t - u1 t)) with hxdef
    have hrow : ∀ w, ∑ t, x w t = α w := by
      intro w
      simp only [x, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hq'.2, hu1.2,
        sub_self, mul_zero, mul_one, add_zero]
    have hcol : ∀ t, ∑ w, x w t = c * (q' t - u1 t) := by
      intro t
      simp only [x, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hα, zero_mul,
        zero_add, hu0.2, one_mul]
    have hx : ∑ w, ∑ t, x w t = 0 := by simp only [hrow, hα]
    have hα0 : α = 0 := eq_zero_of_eq_off (phaseBase D 0) hα fun w => by
      have := repK_lin_W ι x hx w
      rw [h, hrow] at this
      linarith
    refine ⟨hα0, ?_⟩
    by_cases hc : c = 0
    · exact Or.inl hc
    · refine Or.inr (eq_of_eq_off (phaseBase D 1) hq'.2 hu1.2 fun t => ?_)
      have := repK_lin_T ι x hx t
      rw [h, hcol] at this
      have : c * (q' t.1 - u1 t.1) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_left hc
      linarith
  · rw [eK, eP, eQ]
    intro α β hα hβ h
    set x : D.Dom 0 → D.Dom 1 → ℝ := fun w t => α w * u1 t + u0 w * β t with hxdef
    have hrow : ∀ w, ∑ t, x w t = α w := by
      intro w
      simp only [x, Finset.sum_add_distrib, ← Finset.mul_sum, hu1.2, hβ, mul_zero, mul_one, add_zero]
    have hcol : ∀ t, ∑ w, x w t = β t := by
      intro t
      simp only [x, Finset.sum_add_distrib, ← Finset.sum_mul, hα, hu0.2, zero_mul, one_mul, zero_add]
    have hx : ∑ w, ∑ t, x w t = 0 := by simp only [hrow, hα]
    refine ⟨eq_zero_of_eq_off (phaseBase D 0) hα fun w => ?_,
      eq_zero_of_eq_off (phaseBase D 1) hβ fun t => ?_⟩
    · have := repK_lin_W ι x hx w
      rw [h, hrow] at this
      linarith
    · have := repK_lin_T ι x hx t
      rw [h, hcol] at this
      linarith

/-- **Boundary `d_T = 1` is linear: rigidity implies pinning** (contrast `collider_square_witness`,
where for `d_W, d_T ≥ 2` a rigid model need not be pinned). -/
theorem collider_pinned_of_rigid_T1 (hT : Fintype.card (D.Dom 1) = 1)
    {M₁ : CausalModel colliderGraph D} (hpos : M₁.IsPositive)
    (hR : Rigid (colK M₁) (colPW M₁) (colPT M₁)) :
    PinnedAt colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ M₁ ∧
    PinnedAt colliderGraph D colliderInputs ({0, 1} : Finset (Fin 3)) ∅ M₁ := by
  have key : ∀ p' q', IsDist p' → IsDist q' →
      colImg (colK M₁) p' q' = colImg (colK M₁) (colPW M₁) (colPT M₁) →
        p' = colPW M₁ ∧ q' = colPT M₁ := by
    intro p' q' hp' hq' himg
    have hq : q' = colPT M₁ := eq_of_eq_off (phaseBase D 1) hq'.2 (col_sum_PT M₁) fun y =>
      absurd (Fintype.card_le_one_iff.1 hT.le _ _) y.2
    subst hq
    have hsa : ∑ w, (p' w - colPW M₁ w) = 0 := by
      rw [Finset.sum_sub_distrib, hp'.2, col_sum_PW, sub_self]
    have heq : ∀ s, ∑ w, ∑ t, colK M₁ w t s * ((p' w - colPW M₁ w) * colPT M₁ t +
        colPW M₁ w * (0 : D.Dom 1 → ℝ) t) = 0 := by
      intro s
      have h1 := congrFun himg s
      simp only [colImg] at h1
      have e : ∀ w t, colK M₁ w t s * ((p' w - colPW M₁ w) * colPT M₁ t +
          colPW M₁ w * (0 : D.Dom 1 → ℝ) t) =
          p' w * colPT M₁ t * colK M₁ w t s - colPW M₁ w * colPT M₁ t * colK M₁ w t s :=
        fun w t => by simp only [Pi.zero_apply]; ring
      simp_rw [e, Finset.sum_sub_distrib]
      rw [h1, sub_self]
    have := (hR _ 0 hsa (by simp) heq).1
    refine ⟨funext fun w => ?_, rfl⟩
    have := congrFun this w
    simp only [Pi.zero_apply] at this
    linarith
  exact ⟨(pinned_PW_iff_fibre hpos).2 fun p' q' hp' hq' h => (key p' q' hp' hq' h).1,
    (pinned_PWT_iff_fibre hpos).2 key⟩

/-- **Boundary `d_W = 1` is linear: rigidity implies pinning of `P(W,T)`.** -/
theorem collider_pinned_of_rigid_W1 (hW : Fintype.card (D.Dom 0) = 1)
    {M₁ : CausalModel colliderGraph D} (hpos : M₁.IsPositive)
    (hR : Rigid (colK M₁) (colPW M₁) (colPT M₁)) :
    PinnedAt colliderGraph D colliderInputs ({0, 1} : Finset (Fin 3)) ∅ M₁ := by
  rw [pinned_PWT_iff_fibre hpos]
  intro p' q' hp' hq' himg
  have hp : p' = colPW M₁ := eq_of_eq_off (phaseBase D 0) hp'.2 (col_sum_PW M₁) fun y =>
    absurd (Fintype.card_le_one_iff.1 hW.le _ _) y.2
  subst hp
  have hsb : ∑ t, (q' t - colPT M₁ t) = 0 := by
    rw [Finset.sum_sub_distrib, hq'.2, col_sum_PT, sub_self]
  have heq : ∀ s, ∑ w, ∑ t, colK M₁ w t s * ((0 : D.Dom 0 → ℝ) w * colPT M₁ t +
      colPW M₁ w * (q' t - colPT M₁ t)) = 0 := by
    intro s
    have h1 := congrFun himg s
    simp only [colImg] at h1
    have e : ∀ w t, colK M₁ w t s * ((0 : D.Dom 0 → ℝ) w * colPT M₁ t +
        colPW M₁ w * (q' t - colPT M₁ t)) =
        colPW M₁ w * q' t * colK M₁ w t s - colPW M₁ w * colPT M₁ t * colK M₁ w t s :=
      fun w t => by simp only [Pi.zero_apply]; ring
    simp_rw [e, Finset.sum_sub_distrib]
    rw [h1, sub_self]
  have := (hR 0 _ (by simp) hsb heq).2
  refine ⟨rfl, funext fun t => ?_⟩
  have := congrFun this t
  simp only [Pi.zero_apply] at this
  linarith

/-- **Exact universal statement**: `PGIdentifiableOn` holds for `P(W)` iff `d_W = 1`. -/
theorem collider_PGIdOn_iff :
    PGIdentifiableOn colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ ↔
      Fintype.card (D.Dom 0) = 1 := by
  constructor
  · intro h
    by_contra hne
    have : 1 ≤ Fintype.card (D.Dom 0) := Fintype.card_pos
    exact collider_not_PGIdOn_of_two_le (by omega) h
  · intro hW M₁ M₂ hpos₁ hpos₂ hag
    exact collider_pinned_PW_of_card_one hW hpos₁ M₂ hpos₂ hag

/-! ## Part 5: boundary square cells — a.e. pinning in the linear case

A general covering lemma: the set of `ξ` for which the `S' × X` coordinate block `ξ ∘ e` has a
nonzero zero-sum kernel vector is null as soon as `|X| < |S'| + 2` (normalise the kernel vector
`v_{x₁} = 1`, `v_{x₂} = -1 - …`, and solve column `x₁` from the others). -/

section LinCover

variable {ι X S' : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype S']
  [DecidableEq S'] (e : S' × X → ι)

/-- Coordinate blocks with a nonzero zero-sum kernel vector. -/
def LinBad : Set (ι → ℝ) :=
  {ξ | ∃ v : X → ℝ, v ≠ 0 ∧ ∑ x, v x = 0 ∧ ∀ s, ∑ x, ξ (e (s, x)) * v x = 0}

/-- Column `x₁` of the block. -/
def colSet (x₁ : X) : Finset ι := Finset.univ.image fun s => e (s, x₁)

/-- Domain of the covering map. -/
abbrev LinDom (x₁ x₂ : X) : Type := {i : ι // i ∉ colSet e x₁} ⊕ {x : X // x ≠ x₁ ∧ x ≠ x₂}

noncomputable def lvec (x₁ x₂ : X) (η : LinDom e x₁ x₂ → ℝ) (x : X) : ℝ :=
  if h1 : x = x₁ then 1 else if h2 : x = x₂ then -1 - ∑ y, η (Sum.inr y) else η (Sum.inr ⟨x, h1, h2⟩)

noncomputable def lbase (x₁ x₂ : X) (η : LinDom e x₁ x₂ → ℝ) (i : ι) : ℝ :=
  if h : i ∉ colSet e x₁ then η (Sum.inl ⟨i, h⟩) else 0

noncomputable def lcov (x₁ x₂ : X) (η : LinDom e x₁ x₂ → ℝ) (i : ι) : ℝ :=
  if h : ∃ s, e (s, x₁) = i then
    -∑ x : {x // x ≠ x₁}, lbase e x₁ x₂ η (e (h.choose, x.1)) * lvec e x₁ x₂ η x.1
  else lbase e x₁ x₂ η i

lemma contDiff_lvec (x₁ x₂ : X) (x : X) : ContDiff ℝ 1 fun η : LinDom e x₁ x₂ → ℝ => lvec e x₁ x₂ η x := by
  unfold lvec
  by_cases h1 : x = x₁
  · simp only [h1, dite_true]; exact contDiff_const
  · by_cases h2 : x = x₂
    · subst h2
      simp only [dif_neg h1, dite_true]
      exact contDiff_const.sub (ContDiff.sum fun (y : {y : X // y ≠ x₁ ∧ y ≠ x}) _ =>
        contDiff_apply ℝ (fun _ => ℝ) (Sum.inr y))
    · simp only [h1, h2, dite_false]; exact contDiff_apply ℝ (fun _ : LinDom e x₁ x₂ => ℝ) _

lemma contDiff_lbase (x₁ x₂ : X) (i : ι) : ContDiff ℝ 1 fun η : LinDom e x₁ x₂ → ℝ => lbase e x₁ x₂ η i := by
  by_cases h : i ∈ colSet e x₁
  · simp only [lbase, h, not_true_eq_false, dite_false]; exact contDiff_const
  · simp only [lbase, h, not_false_eq_true, dite_true]; exact contDiff_apply ℝ (fun _ => ℝ) _

lemma contDiff_lcov (x₁ x₂ : X) : ContDiff ℝ 1 (lcov e x₁ x₂) := by
  rw [contDiff_pi]
  intro i
  unfold lcov
  split_ifs
  · exact (ContDiff.sum fun x _ => (contDiff_lbase e x₁ x₂ _).mul (contDiff_lvec e x₁ x₂ _)).neg
  · exact contDiff_lbase e x₁ x₂ i

lemma linBad_subset (he : Function.Injective e) :
    LinBad e ⊆ ⋃ pr : {pr : X × X // pr.1 ≠ pr.2}, Set.range (lcov e pr.1.1 pr.1.2) := by
  rintro ξ ⟨v, hv0, hvs, hv⟩
  obtain ⟨x₁, hx₁⟩ : ∃ x, v x ≠ 0 := by
    by_contra hc; push_neg at hc; exact hv0 (funext hc)
  obtain ⟨x₂, hx₂, hx₂'⟩ : ∃ x, x ≠ x₁ ∧ v x ≠ 0 := by
    by_contra hc; push_neg at hc
    rw [Fintype.sum_eq_add_sum_subtype_ne _ x₁, Finset.sum_eq_zero fun y _ => hc y.1 y.2,
      add_zero] at hvs
    exact hx₁ hvs
  set w : X → ℝ := fun x => v x / v x₁ with hw
  have hw1 : w x₁ = 1 := by simp [w, hx₁]
  have hws : ∑ x, w x = 0 := by simp only [w, ← Finset.sum_div, hvs, zero_div]
  have hwe : ∀ s, ∑ x, ξ (e (s, x)) * w x = 0 := fun s => by
    simp only [w, mul_div_assoc', ← Finset.sum_div, hv s, zero_div]
  let η : LinDom e x₁ x₂ → ℝ
    | Sum.inl i => ξ i.1
    | Sum.inr x => w x.1
  have hlv : ∀ x, lvec e x₁ x₂ η x = w x := by
    intro x
    unfold lvec
    by_cases h1 : x = x₁
    · subst h1; simp [hw1]
    · by_cases h2 : x = x₂
      · subst h2
        simp only [h1, dite_false, dite_true]
        rw [Fintype.sum_eq_add_sum_subtype_ne _ x₁, hw1, Fintype.sum_eq_add_sum_subtype_ne _ ⟨x, h1⟩]
          at hws
        have : ∑ y : {y : X // y ≠ x₁ ∧ y ≠ x}, η (Sum.inr y) =
            ∑ y : {y : {y // y ≠ x₁} // y ≠ ⟨x, h1⟩}, w y.1.1 :=
          Fintype.sum_equiv
            ⟨fun y => ⟨⟨y.1, y.2.1⟩, fun h => y.2.2 (congrArg Subtype.val h)⟩,
              fun y => ⟨y.1.1, y.1.2, fun h => y.2 (Subtype.ext h)⟩, fun _ => rfl, fun _ => rfl⟩
            _ _ (fun _ => rfl)
        rw [this]; linarith
      · simp [h1, h2, η]
  have hlb : ∀ i, i ∉ colSet e x₁ → lbase e x₁ x₂ η i = ξ i := by
    intro i hi; simp [lbase, hi, η]
  refine Set.mem_iUnion.2 ⟨⟨(x₁, x₂), fun h => hx₂ h.symm⟩, η, funext fun i => ?_⟩
  unfold lcov
  split_ifs with h
  · conv_rhs => rw [← h.choose_spec]
    have hcol : ∀ x : {x // x ≠ x₁}, e (h.choose, x.1) ∉ colSet e x₁ := by
      intro x hx
      obtain ⟨s', -, hs'⟩ := Finset.mem_image.1 hx
      exact x.2 (congrArg Prod.snd (he hs')).symm
    simp_rw [fun x : {x // x ≠ x₁} => hlb _ (hcol x), hlv]
    have := hwe h.choose
    rw [Fintype.sum_eq_add_sum_subtype_ne _ x₁, hw1, mul_one] at this
    linarith
  · have hi : i ∉ colSet e x₁ := by
      intro hi; obtain ⟨s', -, hs'⟩ := Finset.mem_image.1 hi; exact h ⟨s', hs'⟩
    exact hlb i hi

theorem volume_linBad (he : Function.Injective e)
    (hc : Fintype.card X < Fintype.card S' + 2) : volume (LinBad e) = 0 := by
  by_cases hX2 : Fintype.card X < 2
  · have : LinBad e = ∅ := by
      ext ξ
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨v, hv0, hvs, -⟩
      apply hv0
      have hsub : ∀ x y : X, x = y := fun x y => Fintype.card_le_one_iff.1 (by omega) x y
      obtain ⟨x₀⟩ := (show Nonempty X from by
        by_contra hX; exact hv0 (funext fun x => absurd ⟨x⟩ hX))
      have hsum : ∑ x, v x = v x₀ := Fintype.sum_eq_single x₀ fun x hx => absurd (hsub x x₀) hx
      funext x; rw [hsub x x₀]; simp only [Pi.zero_apply]; linarith
    rw [this, measure_empty]
  have hcard : ∀ pr : {pr : X × X // pr.1 ≠ pr.2},
      Fintype.card (LinDom e pr.1.1 pr.1.2) < Fintype.card ι := by
    rintro ⟨⟨x₁, x₂⟩, hne⟩
    simp only [LinDom, Fintype.card_sum]
    have h1 : Fintype.card {i : ι // i ∉ colSet e x₁} = Fintype.card ι - Fintype.card S' := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, colSet,
        Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.1 (he h)).1), Finset.card_univ]
    have h2 : Fintype.card {x : X // x ≠ x₁ ∧ x ≠ x₂} = Fintype.card X - 2 := by
      have e1 : Fintype.card {x : X // x ≠ x₁ ∧ x ≠ x₂} =
          Fintype.card {x : X // ¬ (x = x₁ ∨ x = x₂)} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun x => by rw [not_or])
      have e2 : Fintype.card {x : X // x = x₁ ∨ x = x₂} = 2 := by
        rw [Fintype.card_subtype]
        have : Finset.univ.filter (fun x => x = x₁ ∨ x = x₂) = {x₁, x₂} := by ext; simp
        rw [this, Finset.card_pair hne]
      rw [e1, Fintype.card_subtype_compl, e2]
    have hS : Fintype.card S' ≤ Fintype.card ι := by
      have := Finset.card_le_univ (colSet e x₁)
      rwa [colSet, Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.1 (he h)).1),
        Finset.card_univ] at this
    have hX : 2 ≤ Fintype.card X := by
      have := Fintype.card_le_of_injective (fun b : Bool => if b then x₁ else x₂)
        (by intro a b; cases a <;> cases b <;> simp [hne, Ne.symm hne])
      simpa using this
    rw [h1, h2]; omega
  have hdim : dimH (LinBad e) < Fintype.card ι := by
    refine lt_of_le_of_lt (dimH_mono (linBad_subset e he)) ?_
    rw [dimH_iUnion]
    · obtain ⟨x₁, x₂, hne⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card X)
      have h1 := hcard ⟨(x₁, x₂), hne⟩
      refine lt_of_le_of_lt (iSup_le fun pr => ?_) (show ((Fintype.card ι - 1 : ℕ) : ℝ≥0∞) <
        Fintype.card ι by exact_mod_cast (by omega : Fintype.card ι - 1 < Fintype.card ι))
      refine (dimH_range_le_of_locally_lipschitzOn fun x =>
        ((contDiff_lcov e _ _).contDiffAt).exists_lipschitzOnWith).trans ?_
      rw [Real.dimH_univ_pi]
      have := hcard pr
      exact_mod_cast (by omega : Fintype.card (LinDom e pr.1.1 pr.1.2) ≤ Fintype.card ι - 1)
  have h0 : μH[((Fintype.card ι : ℝ≥0) : ℝ)] (LinBad e) = 0 :=
    hausdorffMeasure_of_dimH_lt (by rw [ENNReal.coe_natCast]; exact hdim)
  rw [NNReal.coe_natCast, hausdorffMeasure_pi_real] at h0
  exact h0

end LinCover

lemma eq_of_card_one {α : Type} [Fintype α] [DecidableEq α] (h : Fintype.card α = 1) (x₀ : α)
    {f g : α → ℝ} (hf : ∑ x, f x = 1) (hg : ∑ x, g x = 1) : f = g :=
  eq_of_eq_off x₀ hf hg fun y => absurd (Fintype.card_le_one_iff.1 h.le _ _) y.2

lemma sum_card_one {α : Type} [Fintype α] (h : Fintype.card α = 1) (x₀ : α) (f : α → ℝ) :
    ∑ x, f x = f x₀ :=
  Fintype.sum_eq_single x₀ fun x hx => absurd (Fintype.card_le_one_iff.1 h.le x x₀) hx

/-- **Boundary `d_T = 1`: a.e. pinning as soon as `d_S ≥ d_W`** (= `d_W + d_T - 1`). -/
theorem collider_generic_pinned_T1 (hT : Fintype.card (D.Dom 1) = 1)
    (h : Fintype.card (D.Dom 0) ≤ Fintype.card (D.Dom 2)) :
    ∀ᵐ ξ ∂(volume : Measure (ChartIdx D → ℝ)), ∀ M₁ : CausalModel colliderGraph D, M₁.IsPositive →
      (∀ w t, colK M₁ w t = chK ξ w t) → colPW M₁ = chP ξ → colPT M₁ = chQ ξ →
        PinnedAt colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ M₁ ∧
        PinnedAt colliderGraph D colliderInputs ({0, 1} : Finset (Fin 3)) ∅ M₁ := by
  let e : {s : D.Dom 2 // s ≠ phaseBase D 2} × D.Dom 0 → ChartIdx D :=
    fun x => Sum.inl (x.1, (x.2, phaseBase D 1))
  have he : Function.Injective e := by
    rintro ⟨a, b⟩ ⟨c, d⟩ hab
    simp only [e, Sum.inl.injEq, Prod.mk.injEq] at hab
    rw [hab.1, hab.2.1]
  have hc : Fintype.card (D.Dom 0) < Fintype.card {s : D.Dom 2 // s ≠ phaseBase D 2} + 2 := by
    rw [card_ne]; omega
  have hnull : ∀ᵐ ξ ∂(volume : Measure (ChartIdx D → ℝ)), ξ ∉ LinBad e := by
    rw [ae_iff]; simpa using volume_linBad e he hc
  filter_upwards [hnull] with ξ hξ M₁ hpos hK hp hq
  set t₀ := phaseBase D 1
  have key : ∀ p' q', IsDist p' → IsDist q' →
      colImg (colK M₁) p' q' = colImg (colK M₁) (colPW M₁) (colPT M₁) →
        p' = colPW M₁ ∧ q' = colPT M₁ := by
    intro p' q' hp' hq' himg
    have hqq : q' = colPT M₁ := eq_of_card_one hT t₀ hq'.2 (col_sum_PT M₁)
    refine ⟨?_, hqq⟩
    by_contra hne
    apply hξ
    refine ⟨fun w => p' w - colPW M₁ w, fun h0 => hne (funext fun w => ?_), ?_, fun s => ?_⟩
    · have := congrFun h0 w; simp only [Pi.zero_apply] at this; linarith
    · rw [Finset.sum_sub_distrib, hp'.2, col_sum_PW, sub_self]
    · have hs := congrFun himg s.1
      simp only [colImg] at hs
      simp_rw [sum_card_one hT t₀, hqq] at hs
      have hq1 : colPT M₁ t₀ = 1 := by rw [← col_sum_PT M₁, sum_card_one hT t₀]
      have hk : ∀ w, ξ (e (s, w)) = colK M₁ w t₀ s.1 := fun w => by
        rw [hK]; unfold chK; exact (dec_of_ne _ (fun s' => ξ (Sum.inl (s', (w, t₀)))) s).symm
      simp_rw [hk, hq1, mul_one] at hs ⊢
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_comm (colK M₁ _ t₀ s.1)]
      rw [hs, sub_self]
  exact ⟨(pinned_PW_iff_fibre hpos).2 fun p' q' hp' hq' h => (key p' q' hp' hq' h).1,
    (pinned_PWT_iff_fibre hpos).2 key⟩

/-- **Boundary `d_W = 1`: a.e. pinning of `P(W,T)` as soon as `d_S ≥ d_T`** (`P(W)` is always
pinned there, `collider_pinned_PW_of_card_one`). -/
theorem collider_generic_pinned_W1 (hW : Fintype.card (D.Dom 0) = 1)
    (h : Fintype.card (D.Dom 1) ≤ Fintype.card (D.Dom 2)) :
    ∀ᵐ ξ ∂(volume : Measure (ChartIdx D → ℝ)), ∀ M₁ : CausalModel colliderGraph D, M₁.IsPositive →
      (∀ w t, colK M₁ w t = chK ξ w t) → colPW M₁ = chP ξ → colPT M₁ = chQ ξ →
        PinnedAt colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ M₁ ∧
        PinnedAt colliderGraph D colliderInputs ({0, 1} : Finset (Fin 3)) ∅ M₁ := by
  let e : {s : D.Dom 2 // s ≠ phaseBase D 2} × D.Dom 1 → ChartIdx D :=
    fun x => Sum.inl (x.1, (phaseBase D 0, x.2))
  have he : Function.Injective e := by
    rintro ⟨a, b⟩ ⟨c, d⟩ hab
    simp only [e, Sum.inl.injEq, Prod.mk.injEq] at hab
    rw [hab.1, hab.2.2]
  have hc : Fintype.card (D.Dom 1) < Fintype.card {s : D.Dom 2 // s ≠ phaseBase D 2} + 2 := by
    rw [card_ne]; omega
  have hnull : ∀ᵐ ξ ∂(volume : Measure (ChartIdx D → ℝ)), ξ ∉ LinBad e := by
    rw [ae_iff]; simpa using volume_linBad e he hc
  filter_upwards [hnull] with ξ hξ M₁ hpos hK hp hq
  set w₀ := phaseBase D 0
  have key : ∀ p' q', IsDist p' → IsDist q' →
      colImg (colK M₁) p' q' = colImg (colK M₁) (colPW M₁) (colPT M₁) →
        p' = colPW M₁ ∧ q' = colPT M₁ := by
    intro p' q' hp' hq' himg
    have hpp : p' = colPW M₁ := eq_of_card_one hW w₀ hp'.2 (col_sum_PW M₁)
    refine ⟨hpp, ?_⟩
    by_contra hne
    apply hξ
    refine ⟨fun t => q' t - colPT M₁ t, fun h0 => hne (funext fun t => ?_), ?_, fun s => ?_⟩
    · have := congrFun h0 t; simp only [Pi.zero_apply] at this; linarith
    · rw [Finset.sum_sub_distrib, hq'.2, col_sum_PT, sub_self]
    · have hs := congrFun himg s.1
      simp only [colImg] at hs
      simp_rw [sum_card_one hW w₀, hpp] at hs
      have hp1 : colPW M₁ w₀ = 1 := by rw [← col_sum_PW M₁, sum_card_one hW w₀]
      have hk : ∀ t, ξ (e (s, t)) = colK M₁ w₀ t s.1 := fun t => by
        rw [hK]; unfold chK; exact (dec_of_ne _ (fun s' => ξ (Sum.inl (s', (w₀, t)))) s).symm
      simp_rw [hk, hp1, one_mul] at hs ⊢
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_comm (colK M₁ w₀ _ s.1)]
      rw [hs, sub_self]
  exact ⟨(pinned_PW_iff_fibre hpos).2 fun p' q' hp' hq' h => (key p' q' hp' hq' h).1,
    (pinned_PWT_iff_fibre hpos).2 key⟩

/-! ## Part 6: the fibre map, its derivative, and two open-mapping lemmas -/

/-- Chart coordinates of a second point `(p', q')`. -/
abbrev UIdx (D : ObsDomain (Fin 3)) : Type :=
  {w : D.Dom 0 // w ≠ phaseBase D 0} ⊕ {t : D.Dom 1 // t ≠ phaseBase D 1}

/-- The free rows `s ≠ s₀`. -/
abbrev SIdx (D : ObsDomain (Fin 3)) : Type := {s : D.Dom 2 // s ≠ phaseBase D 2}

noncomputable def uP (u : UIdx D → ℝ) : D.Dom 0 → ℝ := dec (phaseBase D 0) (fun w => u (Sum.inl w))
noncomputable def uQ (u : UIdx D → ℝ) : D.Dom 1 → ℝ := dec (phaseBase D 1) (fun t => u (Sum.inr t))

/-- The fibre map: `(ξ, u) ↦ (K(p'⊗q' - p⊗q))_{s ≠ s₀}`. -/
noncomputable def fibG (z : (ChartIdx D → ℝ) × (UIdx D → ℝ)) : SIdx D → ℝ :=
  fun s => ∑ w, ∑ t, (uP z.2 w * uQ z.2 t - chP z.1 w * chQ z.1 t) * chK z.1 w t s.1

section Lin
variable {α : Type} [Fintype α] [DecidableEq α]

/-- Linear part of the chart `dec`. -/
noncomputable def dlin (x₀ : α) (v : {x // x ≠ x₀} → ℝ) : α → ℝ :=
  fun x => if h : x = x₀ then -∑ y, v y else v ⟨x, h⟩

lemma dec_add_mul (x₀ : α) (u v : {x // x ≠ x₀} → ℝ) (r : ℝ) (x : α) :
    dec x₀ (fun y => u y + r * v y) x = dec x₀ u x + r * dlin x₀ v x := by
  unfold dec dlin
  split_ifs
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  · rfl

lemma dlin_of_ne (x₀ : α) (v : {x // x ≠ x₀} → ℝ) (y : {x // x ≠ x₀}) : dlin x₀ v y.1 = v y := by
  simp [dlin, y.2]

lemma dlin_sum (x₀ : α) (v : {x // x ≠ x₀} → ℝ) : ∑ x, dlin x₀ v x = 0 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ x₀]
  simp only [dlin_of_ne]
  simp [dlin]

end Lin

/-- The tangent map of the fibre map in `u`. -/
noncomputable def tang (ξ : ChartIdx D → ℝ) (u d : UIdx D → ℝ) : SIdx D → ℝ :=
  fun s => ∑ w, ∑ t, chK ξ w t s.1 * (dlin (phaseBase D 0) (fun w => d (Sum.inl w)) w * uQ u t +
    uP u w * dlin (phaseBase D 1) (fun t => d (Sum.inr t)) t)

lemma fibG_line (ξ : ChartIdx D → ℝ) (u d : UIdx D → ℝ) (r : ℝ) :
    fibG (ξ, u + r • d) = fibG (ξ, u) + r • tang ξ u d + r ^ 2 • (fun s : SIdx D => ∑ w, ∑ t,
      chK ξ w t s.1 * (dlin (phaseBase D 0) (fun w => d (Sum.inl w)) w *
        dlin (phaseBase D 1) (fun t => d (Sum.inr t)) t)) := by
  funext s
  simp only [fibG, tang, uP, uQ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dec_add_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => by ring

lemma contDiff_fibG : ContDiff ℝ 1 (fibG (D := D)) := by
  rw [contDiff_pi]
  intro s
  let Z := (ChartIdx D → ℝ) × (UIdx D → ℝ)
  have hP : ∀ w, ContDiff ℝ 1 fun z : (ChartIdx D → ℝ) × (UIdx D → ℝ) => uP z.2 w := fun w =>
    contDiff_dec _ (g := fun (z : Z) w' => z.2 (Sum.inl w'))
      (fun y => (contDiff_apply ℝ (fun _ => ℝ) (Sum.inl y)).comp contDiff_snd) w
  have hQ : ∀ t, ContDiff ℝ 1 fun z : (ChartIdx D → ℝ) × (UIdx D → ℝ) => uQ z.2 t := fun t =>
    contDiff_dec _ (g := fun (z : Z) t' => z.2 (Sum.inr t'))
      (fun y => (contDiff_apply ℝ (fun _ => ℝ) (Sum.inr y)).comp contDiff_snd) t
  have hP' : ∀ w, ContDiff ℝ 1 fun z : (ChartIdx D → ℝ) × (UIdx D → ℝ) => chP z.1 w := fun w =>
    contDiff_dec _ (g := fun (z : Z) w' => z.1 (Sum.inr (Sum.inl w')))
      (fun y => (contDiff_apply ℝ (fun _ => ℝ) _).comp contDiff_fst) w
  have hQ' : ∀ t, ContDiff ℝ 1 fun z : (ChartIdx D → ℝ) × (UIdx D → ℝ) => chQ z.1 t := fun t =>
    contDiff_dec _ (g := fun (z : Z) t' => z.1 (Sum.inr (Sum.inr t')))
      (fun y => (contDiff_apply ℝ (fun _ => ℝ) _).comp contDiff_fst) t
  have hK : ∀ w t, ContDiff ℝ 1 fun z : (ChartIdx D → ℝ) × (UIdx D → ℝ) => chK z.1 w t s.1 :=
    fun w t => contDiff_dec _ (g := fun (z : Z) s' => z.1 (Sum.inl (s', (w, t))))
      (fun y => (contDiff_apply ℝ (fun _ => ℝ) _).comp contDiff_fst) s.1
  have hterm : ∀ w t, ContDiff ℝ 1 fun z : Z =>
      (uP z.2 w * uQ z.2 t - chP z.1 w * chQ z.1 t) * chK z.1 w t s.1 :=
    fun w t => (((hP w).mul (hQ t)).sub ((hP' w).mul (hQ' t))).mul (hK w t)
  have hsum : ContDiff ℝ 1 fun z : Z => ∑ w, ∑ t,
      (uP z.2 w * uQ z.2 t - chP z.1 w * chQ z.1 t) * chK z.1 w t s.1 :=
    ContDiff.sum fun w _ => ContDiff.sum fun t _ => hterm w t
  exact hsum

set_option maxHeartbeats 800000 in
/-- A derivative is read off from an exact quadratic expansion along a line. -/
lemma fderiv_of_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F} {x d : E} {a b : F} (hf : HasFDerivAt f f' x)
    (h : ∀ r : ℝ, f (x + r • d) = f x + r • a + r ^ 2 • b) : f' d = a := by
  have hl : HasDerivAt (fun r : ℝ => x + r • d) d 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
    rw [one_smul] at this
    exact this
  have hf0 : HasFDerivAt f f' (x + (0 : ℝ) • d) := by rw [zero_smul, add_zero]; exact hf
  have h1 : HasDerivAt (fun r : ℝ => f (x + r • d)) (f' d) 0 := hf0.comp_hasDerivAt 0 hl
  have h2 : HasDerivAt (fun r : ℝ => f x + r • a + r ^ 2 • b) a 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).smul_const a).const_add (f x)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).smul_const b)
    convert this using 1
    · funext r; simp only [Pi.add_apply, id]
    · simp
  rw [show (fun r : ℝ => f (x + r • d)) = fun r => f x + r • a + r ^ 2 • b from funext h] at h1
  exact h1.unique h2

lemma fderiv_fibG_inr (ξ : ChartIdx D → ℝ) (u d : UIdx D → ℝ) :
    fderiv ℝ (fibG (D := D)) (ξ, u) (0, d) = tang ξ u d := by
  have e : ∀ r : ℝ, (ξ, u) + r • ((0 : ChartIdx D → ℝ), d) = (ξ, u + r • d) := fun r => by
    rw [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
  exact fderiv_of_line (contDiff_fibG.differentiable one_ne_zero _).hasFDerivAt
    (fun r => (congrArg fibG (e r)).trans (fibG_line ξ u d r))

lemma fderiv_fibG_slice (ξ : ChartIdx D → ℝ) (u d : UIdx D → ℝ) :
    fderiv ℝ (fun u' => fibG (D := D) (ξ, u')) u d = tang ξ u d := by
  have hd : ContDiff ℝ 1 fun u' : UIdx D → ℝ => fibG (D := D) (ξ, u') :=
    contDiff_fibG.comp (contDiff_const.prodMk contDiff_id)
  exact fderiv_of_line (hd.differentiable one_ne_zero _).hasFDerivAt fun r => fibG_line ξ u d r

/-- `tang` is injective when the fibre is `Rigid` at `(uP u, uQ u)`. -/
lemma tang_injective {ξ : ChartIdx D → ℝ} {u : UIdx D → ℝ}
    (hR : Rigid (chK ξ) (uP u) (uQ u)) {d : UIdx D → ℝ} (h : tang ξ u d = 0) : d = 0 := by
  set α := dlin (phaseBase D 0) (fun w => d (Sum.inl w))
  set β := dlin (phaseBase D 1) (fun t => d (Sum.inr t))
  have hrow := row_of_others (chK ξ) (fun w t => dec_sum _ _)
    (fun w t => α w * uQ u t + uP u w * β t) (by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, dec_sum, uP, uQ,
        mul_one, one_mul, α, β, dlin_sum, add_zero]) (phaseBase D 2)
      (fun s hs => by have := congrFun h ⟨s, hs⟩; simpa [tang] using this)
  obtain ⟨ha, hb⟩ := hR α β (dlin_sum _ _) (dlin_sum _ _) hrow
  funext i
  rcases i with w | t
  · have := congrFun ha w.1
    rw [Pi.zero_apply, ← dlin_of_ne (phaseBase D 0) (fun w => d (Sum.inl w)) w]; exact this
  · have := congrFun hb t.1
    rw [Pi.zero_apply, ← dlin_of_ne (phaseBase D 1) (fun t => d (Sum.inr t)) t]; exact this

section OpenMap

variable {E U V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Persistence of a nonsingular solution** (implicit function theorem via open mapping): if the
`u`-derivative of `F` at `x₁` is onto, then for all `ξ` near `x₁.1` there is a solution `u` near
`x₁.2` of `F (ξ, u) = F x₁`. -/
lemma persist (F : E × U → V) (hF : ContDiff ℝ 1 F) (x₁ : E × U)
    (hsurj : ∀ y : V, ∃ d : U, fderiv ℝ F x₁ (0, d) = y) {W : Set U} (hW : W ∈ nhds x₁.2) :
    ∀ᶠ ξ in nhds x₁.1, ∃ u ∈ W, F (ξ, u) = F x₁ := by
  set L := fderiv ℝ F x₁
  have hL : HasStrictFDerivAt F L x₁ := hF.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero
  have hΦ : HasStrictFDerivAt (fun z : E × U => (z.1, F z))
      ((ContinuousLinearMap.fst ℝ E U).prod L) x₁ := hasStrictFDerivAt_fst.prodMk hL
  have hrange : ((ContinuousLinearMap.fst ℝ E U).prod L).range = ⊤ := by
    refine LinearMap.range_eq_top.2 ?_
    rintro ⟨e, y⟩
    obtain ⟨d, hd⟩ := hsurj (y - L (e, 0))
    refine ⟨(e, d), ?_⟩
    have : L (e, d) = L (e, 0) + L (0, d) := by rw [← map_add]; simp
    simp [this, hd]
  have hmap := hΦ.map_nhds_eq_of_surj hrange
  have hS : (fun z : E × U => (z.1, F z)) '' (univ ×ˢ W) ∈ nhds (x₁.1, F x₁) := by
    rw [← hmap]; exact Filter.image_mem_map (prod_mem_nhds Filter.univ_mem hW)
  have ht : Filter.Tendsto (fun ξ : E => (ξ, F x₁)) (nhds x₁.1) (nhds (x₁.1, F x₁)) :=
    (continuous_id.prodMk continuous_const).tendsto _
  filter_upwards [ht hS] with ξ hξ
  obtain ⟨⟨ξ', u⟩, ⟨-, hu⟩, he⟩ := hξ
  simp only [Prod.mk.injEq] at he
  exact ⟨u, hu, he.1 ▸ he.2⟩

/-- **Open mapping with a moving coordinate**: if `d ↦ (f' d, ℓ d)` is onto at `u₁`, then near
`u₁` there is `u` with `f u = f u₁` and `ℓ u ≠ ℓ u₁`. -/
lemma move_in_fibre (f : U → V) (hf : ContDiff ℝ 1 f) (ℓ : U →L[ℝ] ℝ) (u₁ : U)
    (hsurj : ∀ (y : V) (r : ℝ), ∃ d : U, fderiv ℝ f u₁ d = y ∧ ℓ d = r) {W : Set U}
    (hW : W ∈ nhds u₁) : ∃ u ∈ W, f u = f u₁ ∧ ℓ u ≠ ℓ u₁ := by
  have hL : HasStrictFDerivAt f (fderiv ℝ f u₁) u₁ := hf.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero
  have hΨ : HasStrictFDerivAt (fun u => (f u, ℓ u)) ((fderiv ℝ f u₁).prod ℓ) u₁ :=
    hL.prodMk ℓ.hasStrictFDerivAt
  have hrange : ((fderiv ℝ f u₁).prod ℓ).range = ⊤ := by
    refine LinearMap.range_eq_top.2 ?_
    rintro ⟨y, r⟩
    obtain ⟨d, hd, hr⟩ := hsurj y r
    exact ⟨d, by simp [hd, hr]⟩
  have hmap := hΨ.map_nhds_eq_of_surj hrange
  have hS : (fun u => (f u, ℓ u)) '' W ∈ nhds (f u₁, ℓ u₁) := by
    rw [← hmap]; exact Filter.image_mem_map hW
  have ht : Filter.Tendsto (fun c : ℝ => (f u₁, c)) (nhdsWithin (ℓ u₁) {ℓ u₁}ᶜ)
      (nhds (f u₁, ℓ u₁)) :=
    ((continuous_const.prodMk continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ c in nhdsWithin (ℓ u₁) {ℓ u₁}ᶜ, (f u₁, c) ∈ (fun u => (f u, ℓ u)) '' W := ht hS
  obtain ⟨c, hc, hcne⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨u, hu, he⟩ := hc
  simp only [Prod.mk.injEq] at he
  exact ⟨u, hu, he.1, by rw [he.2]; exact hcne⟩

end OpenMap

/-! ## Part 7: square cells — non-pinning on a set of positive measure -/

/-- `fibG = 0` gives equality of the full mixtures. -/
lemma colImg_eq_of_fibG {ξ : ChartIdx D → ℝ} {u : UIdx D → ℝ} (h : fibG (ξ, u) = 0) :
    colImg (chK ξ) (uP u) (uQ u) = colImg (chK ξ) (chP ξ) (chQ ξ) := by
  have hx : ∑ w, ∑ t, (uP u w * uQ u t - chP ξ w * chQ ξ t) = 0 := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [show ∑ t, uQ u t = 1 from dec_sum _ _, show ∑ t, chQ ξ t = 1 from dec_sum _ _]
    simp only [mul_one]
    rw [show ∑ w, uP u w = 1 from dec_sum _ _, show ∑ w, chP ξ w = 1 from dec_sum _ _, sub_self]
  have hrow := row_of_others (chK ξ) (fun w t => dec_sum _ _)
    (fun w t => uP u w * uQ u t - chP ξ w * chQ ξ t) hx (phaseBase D 2) (fun s hs => by
      have := congrFun h ⟨s, hs⟩
      simp only [fibG, Pi.zero_apply] at this
      rw [← this]
      exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => by ring)
  funext s
  have := hrow s
  simp only [colImg]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [← this]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => by ring

/-- At a square cell, rigidity makes the `u`-derivative of the fibre map onto. -/
lemma fibG_surj_of_rigid {ξ : ChartIdx D → ℝ} {u : UIdx D → ℝ}
    (hR : Rigid (chK ξ) (uP u) (uQ u)) (hc : Fintype.card (UIdx D) = Fintype.card (SIdx D)) :
    ∀ y, ∃ d, fderiv ℝ (fibG (D := D)) (ξ, u) (0, d) = y := by
  let L : (UIdx D → ℝ) →ₗ[ℝ] (SIdx D → ℝ) := ((fderiv ℝ (fibG (D := D)) (ξ, u)).comp
    (ContinuousLinearMap.inr ℝ (ChartIdx D → ℝ) (UIdx D → ℝ))).toLinearMap
  have hL : ∀ d, L d = tang ξ u d := fun d => fderiv_fibG_inr ξ u d
  have hinj : Function.Injective L :=
    LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun d hd => by
      rw [hL] at hd; exact tang_injective hR hd)
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp only [Module.finrank_fintype_fun_eq_card, hc])).1 hinj
  intro y
  obtain ⟨d, hd⟩ := hsurj y
  exact ⟨d, hd⟩

/-- Rigidity of a block model transports along the reindexing equivalences. -/
lemma rigid_transport {A B : Type} [Fintype A] [Fintype B] (eW : (Fin 2 ⊕ A) ≃ D.Dom 0)
    (eT : (Fin 2 ⊕ B) ≃ D.Dom 1) (Kb : Fin 2 ⊕ A → Fin 2 ⊕ B → D.Dom 2 → ℝ)
    (pb : Fin 2 ⊕ A → ℝ) (qb : Fin 2 ⊕ B → ℝ)
    (hb : ∀ (α : Fin 2 ⊕ A → ℝ) (β : Fin 2 ⊕ B → ℝ), ∑ w, α w = 0 → ∑ t, β t = 0 →
      (∀ s, ∑ w, ∑ t, Kb w t s * (α w * qb t + pb w * β t) = 0) → α = 0 ∧ β = 0) :
    Rigid (fun w t s => Kb (eW.symm w) (eT.symm t) s) (fun w => pb (eW.symm w))
      (fun t => qb (eT.symm t)) := by
  intro α β hα hβ h
  have hα' : ∑ x, α (eW x) = 0 := by rw [eW.sum_comp]; exact hα
  have hβ' : ∑ y, β (eT y) = 0 := by rw [eT.sum_comp]; exact hβ
  have h' : ∀ s, ∑ x, ∑ y, Kb x y s * (α (eW x) * qb y + pb x * β (eT y)) = 0 := by
    intro s
    have := h s
    rw [← sum_sum_equiv' eW.symm eT.symm (fun x y => Kb x y s * (α (eW x) * qb y +
      pb x * β (eT y)))]
    simpa only [Equiv.apply_symm_apply] using this
  obtain ⟨h1, h2⟩ := hb _ _ hα' hβ' h'
  refine ⟨funext fun w => ?_, funext fun t => ?_⟩
  · have := congrFun h1 (eW.symm w); simpa using this
  · have := congrFun h2 (eT.symm t); simpa using this

/-- **Square cells: non-pinning on a set of positive measure.**  For `d_W, d_T ≥ 2` and
`d_S = d_W + d_T - 1`, the set of chart points in the positive region at which neither `P(W)` nor
`P(W,T)` is pinned (for every positive model with that chart point) has positive Lebesgue measure.
Proof: the block witness has a second positive root which is nonsingular (`sq_rigid₂`), so it
persists on a neighbourhood (`persist`, open mapping theorem). -/
theorem collider_square_positive_measure (hW : 2 ≤ Fintype.card (D.Dom 0))
    (hT : 2 ≤ Fintype.card (D.Dom 1))
    (hS : Fintype.card (D.Dom 2) + 1 = Fintype.card (D.Dom 0) + Fintype.card (D.Dom 1)) :
    0 < volume {ξ : ChartIdx D → ℝ | ξ ∈ ChartPos D ∧ ∀ M₁ : CausalModel colliderGraph D,
      M₁.IsPositive → (∀ w t, colK M₁ w t = chK ξ w t) → colPW M₁ = chP ξ → colPT M₁ = chQ ξ →
        ¬ PinnedAt colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ M₁ ∧
        ¬ PinnedAt colliderGraph D colliderInputs ({0, 1} : Finset (Fin 3)) ∅ M₁} := by
  let A := Fin (Fintype.card (D.Dom 0) - 2)
  let B := Fin (Fintype.card (D.Dom 1) - 2)
  let eW : (Fin 2 ⊕ A) ≃ D.Dom 0 := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_fin, A]; omega)
  let eT : (Fin 2 ⊕ B) ≃ D.Dom 1 := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_fin, B]; omega)
  let ι : Fin 3 ⊕ (A ⊕ B) ↪ D.Dom 2 := Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_sum, Fintype.card_fin, A, B]; omega))
  let K : D.Dom 0 → D.Dom 1 → D.Dom 2 → ℝ := fun w t s => sqK ι (eW.symm w) (eT.symm t) s
  have hK : ∀ w t s, 0 < K w t s := fun w t s => sqK_pos ι _ _ _
  have hKs : ∀ w t, ∑ s, K w t s = 1 := fun w t => sqK_sum ι _ _
  have hp1 : c3p₁ 0 + c3p₁ 1 = 1 := by norm_num [c3p₁]
  have hp2 : c3p₂ 0 + c3p₂ 1 = 1 := by norm_num [c3p₂]
  have hq1 : c3q₁ 0 + c3q₁ 1 = 1 := by norm_num [c3q₁]
  have hq2 : c3q₂ 0 + c3q₂ 1 = 1 := by norm_num [c3q₂]
  have pos1 : ∀ i, 0 < c3p₁ i := by intro i; fin_cases i <;> norm_num [c3p₁]
  have pos2 : ∀ i, 0 < c3p₂ i := by intro i; fin_cases i <;> norm_num [c3p₂]
  have pos3 : ∀ i, 0 < c3q₁ i := by intro i; fin_cases i <;> norm_num [c3q₁]
  have pos4 : ∀ i, 0 < c3q₂ i := by intro i; fin_cases i <;> norm_num [c3q₂]
  set p₁ : D.Dom 0 → ℝ := fun w => blk (C := A) c3p₁ (eW.symm w)
  set q₁ : D.Dom 1 → ℝ := fun t => blk (C := B) c3q₁ (eT.symm t)
  set p₂ : D.Dom 0 → ℝ := fun w => blk (C := A) c3p₂ (eW.symm w)
  set q₂ : D.Dom 1 → ℝ := fun t => blk (C := B) c3q₂ (eT.symm t)
  have hd : ∀ v : Fin 2 → ℝ, (∀ i, 0 < v i) → v 0 + v 1 = 1 →
      IsDist (fun w => blk (C := A) v (eW.symm w)) := fun v hv hs =>
    ⟨fun w => blk_pos v hv _, (eW.symm.sum_comp (blk (C := A) v)).trans (blk_sum v hs)⟩
  have hd' : ∀ v : Fin 2 → ℝ, (∀ i, 0 < v i) → v 0 + v 1 = 1 →
      IsDist (fun t => blk (C := B) v (eT.symm t)) := fun v hv hs =>
    ⟨fun t => blk_pos v hv _, (eT.symm.sum_comp (blk (C := B) v)).trans (blk_sum v hs)⟩
  let θ := mkParams K hK hKs p₁ q₁ (hd c3p₁ pos1 hp1) (hd' c3q₁ pos3 hq1)
  set ξ₁ := chartOf θ.model
  obtain ⟨cK, cP, cQ⟩ := chartOf_spec θ.model
  have eK : ∀ w t, chK ξ₁ w t = K w t := fun w t => (cK w t).trans
    (funext fun s => ColParams.colK_model θ w t s)
  have eP : chP ξ₁ = p₁ := cP.trans (funext fun w => ColParams.colPW_model θ w)
  have eQ : chQ ξ₁ = q₁ := cQ.trans (funext fun t => ColParams.colPT_model θ t)
  -- the second root as a chart point
  let u₂ : UIdx D → ℝ
    | Sum.inl w => p₂ w.1
    | Sum.inr t => q₂ t.1
  have eP₂ : uP u₂ = p₂ := dec_restrict _ _ (hd c3p₂ pos2 hp2).2
  have eQ₂ : uQ u₂ = q₂ := dec_restrict _ _ (hd' c3q₂ pos4 hq2).2
  have hzero : fibG (ξ₁, u₂) = 0 := by
    funext s
    simp only [fibG, eK, eP, eQ, eP₂, eQ₂, Pi.zero_apply, sub_mul, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    simp only [K]
    rw [sum_sum_equiv' eW.symm eT.symm
        (fun x y => blk (C := A) c3p₂ x * blk (C := B) c3q₂ y * sqK ι x y s.1),
      sum_sum_equiv' eW.symm eT.symm
        (fun x y => blk (C := A) c3p₁ x * blk (C := B) c3q₁ y * sqK ι x y s.1)]
    exact (sq_mix_eq ι s.1).symm
  have hR : Rigid (chK ξ₁) (uP u₂) (uQ u₂) := by
    have hK' : chK ξ₁ = K := funext fun w => funext fun t => eK w t
    rw [hK', eP₂, eQ₂]
    exact rigid_transport eW eT (sqK ι) _ _ (sq_rigid₂ ι)
  have hc : Fintype.card (UIdx D) = Fintype.card (SIdx D) := by
    simp only [Fintype.card_sum, card_ne]; omega
  -- the separating coordinate
  set w₁ := eW (Sum.inl 0)
  set σ : ℝ := 2 / (2 + Fintype.card A)
  have hσ : 0 < σ := by positivity
  have hp₁w : p₁ w₁ = σ * (4 / 5) := by simp [p₁, w₁, blk, c3p₁, σ]
  have hp₂w : p₂ w₁ = σ * (13 / 17) := by simp [p₂, w₁, blk, c3p₂, σ]
  set δ : ℝ := σ / 100
  have hδ : 0 < δ := by positivity
  let W : Set (UIdx D → ℝ) :=
    {u | (∀ w, 0 < uP u w) ∧ (∀ t, 0 < uQ u t) ∧ |uP u w₁ - p₂ w₁| < δ}
  have hcP : ∀ w, Continuous fun u : UIdx D → ℝ => uP u w := fun w =>
    (contDiff_dec _ (g := fun (u : UIdx D → ℝ) w' => u (Sum.inl w'))
      (fun _ => contDiff_apply ℝ (fun _ => ℝ) _) w).continuous
  have hcQ : ∀ t, Continuous fun u : UIdx D → ℝ => uQ u t := fun t =>
    (contDiff_dec _ (g := fun (u : UIdx D → ℝ) t' => u (Sum.inr t'))
      (fun _ => contDiff_apply ℝ (fun _ => ℝ) _) t).continuous
  have hWo : IsOpen W := by
    have h1 : IsOpen {u : UIdx D → ℝ | ∀ w, 0 < uP u w} := by
      simp only [setOf_forall]
      exact isOpen_iInter_of_finite fun w => isOpen_lt continuous_const (hcP w)
    have h2 : IsOpen {u : UIdx D → ℝ | ∀ t, 0 < uQ u t} := by
      simp only [setOf_forall]
      exact isOpen_iInter_of_finite fun t => isOpen_lt continuous_const (hcQ t)
    have h3 : IsOpen {u : UIdx D → ℝ | |uP u w₁ - p₂ w₁| < δ} :=
      isOpen_lt (((hcP w₁).sub continuous_const).abs) continuous_const
    exact h1.inter (h2.inter h3)
  have hu₂W : u₂ ∈ W := by
    refine ⟨fun w => ?_, fun t => ?_, ?_⟩
    · rw [eP₂]; exact (hd c3p₂ pos2 hp2).1 w
    · rw [eQ₂]; exact (hd' c3q₂ pos4 hq2).1 t
    · rw [eP₂, sub_self, abs_zero]; exact hδ
  have hev := persist (fibG (D := D)) contDiff_fibG (ξ₁, u₂) (fibG_surj_of_rigid hR hc)
    (hWo.mem_nhds hu₂W)
  have hpos : ∀ᶠ ξ in nhds ξ₁, ξ ∈ ChartPos D :=
    isOpen_chartPos.mem_nhds (chartOf_mem θ.model_isPositive)
  have hclose : ∀ᶠ ξ in nhds ξ₁, chP ξ w₁ ∈ Metric.ball (chP ξ₁ w₁) δ :=
    ((continuous_chP w₁).tendsto ξ₁).eventually (Metric.ball_mem_nhds _ hδ)
  refine Measure.measure_pos_of_mem_nhds volume (x := ξ₁) ?_
  filter_upwards [hev, hpos, hclose] with ξ ⟨u, ⟨huP, huQ, hu1⟩, hu⟩ hξ hξ1
  refine ⟨hξ, fun M₁ hpos₁ hK₁ hP₁ hQ₁ => ?_⟩
  rw [hzero] at hu
  have hnot : ¬ PinnedAt colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ M₁ := by
    rw [pinned_PW_iff_fibre hpos₁]
    intro hfib
    have hK' : colK M₁ = chK ξ := funext fun w => funext fun t => hK₁ w t
    have himg : colImg (colK M₁) (uP u) (uQ u) = colImg (colK M₁) (colPW M₁) (colPT M₁) := by
      rw [hK', hP₁, hQ₁]; exact colImg_eq_of_fibG hu
    have := congrFun (hfib _ _ ⟨huP, dec_sum _ _⟩ ⟨huQ, dec_sum _ _⟩ himg) w₁
    rw [hP₁] at this
    rw [Metric.mem_ball, Real.dist_eq, eP, hp₁w] at hξ1
    rw [hp₂w] at hu1
    rw [this] at hu1
    have h1 := abs_lt.1 hξ1
    have h2 := abs_lt.1 hu1
    simp only [δ] at h1 h2
    nlinarith
  exact ⟨hnot, not_pinned_PWT_of_not_pinned_PW hpos₁ hnot⟩

/-! ## Part 8: the band `d_S ≤ d_W + d_T - 2` — generic non-pinning

At a chart point `ξ` let `Λ d = (tang ξ u_ξ d, d_{w₁})`.  If `Λ` is onto, the open mapping theorem
moves `P(W)` inside the fibre (`band_not_pinned`).  The failure set (`BandBad`: a nonzero covector
annihilates `Λ`) is covered by images of polynomial maps from a chart of dimension
`n d_W d_T + n`, which is `< N` exactly when `n < a + b` (`volume_bandBad`). -/

/-- The chart coordinates of `(P(W), P(T))` itself. -/
def uOf (ξ : ChartIdx D → ℝ) : UIdx D → ℝ
  | Sum.inl w => ξ (Sum.inr (Sum.inl w))
  | Sum.inr t => ξ (Sum.inr (Sum.inr t))

lemma uP_uOf (ξ : ChartIdx D → ℝ) : uP (uOf ξ) = chP ξ := rfl
lemma uQ_uOf (ξ : ChartIdx D → ℝ) : uQ (uOf ξ) = chQ ξ := rfl

lemma fibG_uOf (ξ : ChartIdx D → ℝ) : fibG (ξ, uOf ξ) = 0 := by
  funext s; simp [fibG, uP_uOf, uQ_uOf]

variable (w₁ : {w : D.Dom 0 // w ≠ phaseBase D 0})

/-- Failure of the augmented submersion condition at `ξ`. -/
def BandBad : Set (ChartIdx D → ℝ) :=
  {ξ | ∃ (y : SIdx D → ℝ) (y' : ℝ), (y ≠ 0 ∨ y' ≠ 0) ∧
    ∀ d : UIdx D → ℝ, ∑ s, y s * tang ξ (uOf ξ) d s + y' * d (Sum.inl w₁) = 0}

lemma band_surj {ξ : ChartIdx D → ℝ} (hξ : ξ ∉ BandBad w₁) :
    ∀ (y : SIdx D → ℝ) (r : ℝ), ∃ d : UIdx D → ℝ,
      fderiv ℝ (fun u => fibG (D := D) (ξ, u)) (uOf ξ) d = y ∧ d (Sum.inl w₁) = r := by
  let L : (UIdx D → ℝ) →ₗ[ℝ] (SIdx D → ℝ) :=
    (fderiv ℝ (fun u => fibG (D := D) (ξ, u)) (uOf ξ)).toLinearMap
  let Λ : (UIdx D → ℝ) →ₗ[ℝ] (SIdx D → ℝ) × ℝ := L.prod (LinearMap.proj (Sum.inl w₁))
  have key : ∀ d, Λ d = (tang ξ (uOf ξ) d, d (Sum.inl w₁)) := fun d =>
    Prod.ext (fderiv_fibG_slice ξ _ d) rfl
  have hΛ : LinearMap.range Λ = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have hdec : ∀ (v : SIdx D → ℝ) (r : ℝ),
        f (v, r) = ∑ s, v s * f (Pi.single s 1, 0) + r * f (0, 1) := by
      intro v r
      have : (v, r) = ∑ s, v s • ((Pi.single s 1 : SIdx D → ℝ), (0 : ℝ)) + r • ((0 : SIdx D → ℝ), (1 : ℝ)) := by
        ext i
        · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        · simp [Prod.snd_sum]
      rw [this, map_add, map_sum]
      simp only [LinearMap.map_smul, smul_eq_mul]
    apply hξ
    refine ⟨fun s => f (Pi.single s 1, 0), f (0, 1), ?_, fun d => ?_⟩
    · by_contra hc
      push_neg at hc
      apply hf0
      refine LinearMap.ext fun x => ?_
      obtain ⟨v, r⟩ := x
      have h1 : ∀ s, f (Pi.single s 1, 0) = 0 := fun s => congrFun hc.1 s
      rw [hdec]
      simp [h1, hc.2]
    · have h1 : f (Λ d) = 0 := hf (LinearMap.mem_range_self Λ d)
      rw [key, hdec] at h1
      have hs : ∑ s, f (Pi.single s 1, 0) * tang ξ (uOf ξ) d s =
          ∑ s, tang ξ (uOf ξ) d s * f (Pi.single s 1, 0) :=
        Finset.sum_congr rfl fun s _ => mul_comm _ _
      show ∑ s, f (Pi.single s 1, 0) * tang ξ (uOf ξ) d s + f (0, 1) * d (Sum.inl w₁) = 0
      rw [hs]; linarith [h1]
  intro y r
  obtain ⟨d, hd⟩ := LinearMap.range_eq_top.1 hΛ (y, r)
  rw [key] at hd
  exact ⟨d, by rw [fderiv_fibG_slice]; exact (Prod.mk.inj hd).1, (Prod.mk.inj hd).2⟩

/-- **Off `BandBad`, `P(W)` and `P(W,T)` are not pinned** at any positive model with chart `ξ`. -/
theorem band_not_pinned {ξ : ChartIdx D → ℝ} (hξ : ξ ∉ BandBad w₁)
    {M₁ : CausalModel colliderGraph D} (hpos : M₁.IsPositive) (hK : ∀ w t, colK M₁ w t = chK ξ w t)
    (hP : colPW M₁ = chP ξ) (hQ : colPT M₁ = chQ ξ) :
    ¬ PinnedAt colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ M₁ ∧
    ¬ PinnedAt colliderGraph D colliderInputs ({0, 1} : Finset (Fin 3)) ∅ M₁ := by
  have hcP : ∀ w, Continuous fun u : UIdx D → ℝ => uP u w := fun w =>
    (contDiff_dec _ (g := fun (u : UIdx D → ℝ) w' => u (Sum.inl w'))
      (fun _ => contDiff_apply ℝ (fun _ => ℝ) _) w).continuous
  have hcQ : ∀ t, Continuous fun u : UIdx D → ℝ => uQ u t := fun t =>
    (contDiff_dec _ (g := fun (u : UIdx D → ℝ) t' => u (Sum.inr t'))
      (fun _ => contDiff_apply ℝ (fun _ => ℝ) _) t).continuous
  let W : Set (UIdx D → ℝ) := {u | (∀ w, 0 < uP u w) ∧ ∀ t, 0 < uQ u t}
  have hWo : IsOpen W := by
    have h1 : IsOpen {u : UIdx D → ℝ | ∀ w, 0 < uP u w} := by
      simp only [setOf_forall]
      exact isOpen_iInter_of_finite fun w => isOpen_lt continuous_const (hcP w)
    have h2 : IsOpen {u : UIdx D → ℝ | ∀ t, 0 < uQ u t} := by
      simp only [setOf_forall]
      exact isOpen_iInter_of_finite fun t => isOpen_lt continuous_const (hcQ t)
    exact h1.inter h2
  have hmem : uOf ξ ∈ W := ⟨fun w => by rw [uP_uOf, ← hP]; exact (colPW_isDist hpos).1 w,
    fun t => by rw [uQ_uOf, ← hQ]; exact (colPT_isDist hpos).1 t⟩
  have hd : ContDiff ℝ 1 fun u : UIdx D → ℝ => fibG (D := D) (ξ, u) :=
    contDiff_fibG.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨u, ⟨huP, huQ⟩, hu, hne⟩ := move_in_fibre (fun u => fibG (D := D) (ξ, u)) hd
    (ContinuousLinearMap.proj (Sum.inl w₁)) (uOf ξ) (band_surj w₁ hξ) (hWo.mem_nhds hmem)
  simp only [fibG_uOf, ContinuousLinearMap.proj_apply] at hu hne
  have hnot : ¬ PinnedAt colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ M₁ := by
    rw [pinned_PW_iff_fibre hpos]
    intro hfib
    have hK' : colK M₁ = chK ξ := funext fun w => funext fun t => hK w t
    have himg : colImg (colK M₁) (uP u) (uQ u) = colImg (colK M₁) (colPW M₁) (colPT M₁) := by
      rw [hK', hP, hQ]; exact colImg_eq_of_fibG hu
    have := congrFun (hfib _ _ ⟨huP, dec_sum _ _⟩ ⟨huQ, dec_sum _ _⟩ himg) w₁.1
    rw [hP, ← uP_uOf] at this
    apply hne
    have e1 := dec_of_ne (phaseBase D 0) (fun w => u (Sum.inl w)) w₁
    have e2 := dec_of_ne (phaseBase D 0) (fun w => uOf ξ (Sum.inl w)) w₁
    simp only [uP] at this
    rw [e1, e2] at this
    exact this
  exact ⟨hnot, not_pinned_PWT_of_not_pinned_PW hpos hnot⟩

section BandCover

lemma dlin_pair {α : Type} [Fintype α] [DecidableEq α] (x₀ : α) (v : {x // x ≠ x₀} → ℝ)
    (f : α → ℝ) : ∑ x, dlin x₀ v x * f x = ∑ y, v y * (f y.1 - f x₀) := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ x₀]
  simp only [dlin_of_ne]
  simp only [dlin, dite_true, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- Row-combination `R = ∑ y_s K_s` and its two margins. -/
noncomputable def bRow (ξ : ChartIdx D → ℝ) (y : SIdx D → ℝ) (w : D.Dom 0) (t : D.Dom 1) : ℝ :=
  ∑ s, y s * chK ξ w t s.1

lemma tang_pair (ξ : ChartIdx D → ℝ) (y : SIdx D → ℝ) (d : UIdx D → ℝ) :
    ∑ s, y s * tang ξ (uOf ξ) d s =
      ∑ w : {w : D.Dom 0 // w ≠ phaseBase D 0}, d (Sum.inl w) *
        ((∑ t, bRow ξ y w.1 t * chQ ξ t) - ∑ t, bRow ξ y (phaseBase D 0) t * chQ ξ t) +
      ∑ t : {t : D.Dom 1 // t ≠ phaseBase D 1}, d (Sum.inr t) *
        ((∑ w, chP ξ w * bRow ξ y w t.1) - ∑ w, chP ξ w * bRow ξ y w (phaseBase D 1)) := by
  set α := dlin (phaseBase D 0) (fun w => d (Sum.inl w))
  set β := dlin (phaseBase D 1) (fun t => d (Sum.inr t))
  have h1 : ∑ s, y s * tang ξ (uOf ξ) d s =
      ∑ w, α w * (∑ t, bRow ξ y w t * chQ ξ t) + ∑ t, β t * (∑ w, chP ξ w * bRow ξ y w t) := by
    have e1 : ∑ s, y s * tang ξ (uOf ξ) d s = ∑ w, ∑ t, ∑ s,
        y s * (chK ξ w t s.1 * (α w * chQ ξ t + chP ξ w * β t)) := by
      simp only [tang, uP_uOf, uQ_uOf, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ => Finset.sum_comm
    have e2 : ∑ w, α w * (∑ t, bRow ξ y w t * chQ ξ t) + ∑ t, β t * (∑ w, chP ξ w * bRow ξ y w t) =
        ∑ w, ∑ t, ∑ s, (α w * (y s * chK ξ w t s.1 * chQ ξ t) +
          β t * (chP ξ w * (y s * chK ξ w t s.1))) := by
      simp only [bRow, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm
    rw [e1, e2]
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun s _ => by ring
  rw [h1, dlin_pair (phaseBase D 0) (fun w => d (Sum.inl w)) (fun w => ∑ t, bRow ξ y w t * chQ ξ t),
    dlin_pair (phaseBase D 1) (fun t => d (Sum.inr t)) (fun t => ∑ w, chP ξ w * bRow ξ y w t)]

/-- Interior index set (off the cross `w = w₀` or `t = t₀`). -/
abbrev BJ (D : ObsDomain (Fin 3)) : Type :=
  {j : D.Dom 0 × D.Dom 1 // j.1 ≠ phaseBase D 0 ∧ j.2 ≠ phaseBase D 1}

/-- Domain of the band covering map (row `s₁` is solved). -/
abbrev BDom (s₁ : SIdx D) : Type :=
  ({s : SIdx D // s ≠ s₁} × (D.Dom 0 × D.Dom 1)) ⊕
    ({s : SIdx D // s ≠ s₁} ⊕ (Unit ⊕ (BJ D ⊕ (Unit ⊕ UIdx D))))

section BandMap

variable {s₁ : SIdx D}

def bY (η : BDom s₁ → ℝ) (s : {s : SIdx D // s ≠ s₁}) : ℝ := η (Sum.inr (Sum.inl s))
def bY' (η : BDom s₁ → ℝ) : ℝ := η (Sum.inr (Sum.inr (Sum.inl ())))
noncomputable def bRt (η : BDom s₁ → ℝ) (j : D.Dom 0 × D.Dom 1) : ℝ :=
  if h : j.1 ≠ phaseBase D 0 ∧ j.2 ≠ phaseBase D 1 then
    η (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, h⟩)))) else 0
def bLam (η : BDom s₁ → ℝ) : ℝ := η (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))
def bU (η : BDom s₁ → ℝ) : UIdx D → ℝ := fun i => η (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))

noncomputable def bx (η : BDom s₁ → ℝ) (w : D.Dom 0) : ℝ :=
  bLam η - bY' η * (if w = w₁.1 then 1 else 0) - ∑ t, bRt η (w, t) * uQ (bU η) t
noncomputable def bXX (η : BDom s₁ → ℝ) : ℝ := ∑ w, uP (bU η) w * bx w₁ η w
noncomputable def bz (η : BDom s₁ → ℝ) (t : D.Dom 1) : ℝ :=
  (bLam η - bY' η * uP (bU η) w₁.1) - ∑ w, uP (bU η) w * bRt η (w, t) - bXX w₁ η
noncomputable def bRf (η : BDom s₁ → ℝ) (w : D.Dom 0) (t : D.Dom 1) : ℝ :=
  bRt η (w, t) + bx w₁ η w + bz w₁ η t

/-- The band covering map. -/
noncomputable def bandCov (η : BDom s₁ → ℝ) : ChartIdx D → ℝ
  | Sum.inl (s, j) => if h : s = s₁ then
      bRf w₁ η j.1 j.2 - ∑ s' : {s : SIdx D // s ≠ s₁}, bY η s' * η (Sum.inl (s', j))
    else η (Sum.inl (⟨s, h⟩, j))
  | Sum.inr i => bU η i

lemma cd_coord (i : BDom s₁) : ContDiff ℝ 1 fun η : BDom s₁ → ℝ => η i :=
  contDiff_apply ℝ (fun _ => ℝ) i

lemma cd_bRt (j : D.Dom 0 × D.Dom 1) : ContDiff ℝ 1 fun η : BDom s₁ → ℝ => bRt η j := by
  unfold bRt; split_ifs
  · exact cd_coord _
  · exact contDiff_const

lemma cd_uP (w : D.Dom 0) : ContDiff ℝ 1 fun η : BDom s₁ → ℝ => uP (bU η) w :=
  contDiff_dec _ (g := fun (η : BDom s₁ → ℝ) w' => bU η (Sum.inl w')) (fun _ => cd_coord _) w

lemma cd_uQ (t : D.Dom 1) : ContDiff ℝ 1 fun η : BDom s₁ → ℝ => uQ (bU η) t :=
  contDiff_dec _ (g := fun (η : BDom s₁ → ℝ) t' => bU η (Sum.inr t')) (fun _ => cd_coord _) t

lemma cd_bx (w : D.Dom 0) : ContDiff ℝ 1 fun η : BDom s₁ → ℝ => bx w₁ η w :=
  ((cd_coord _).sub ((cd_coord _).mul contDiff_const)).sub
    (ContDiff.sum fun t _ => (cd_bRt _).mul (cd_uQ t))

lemma cd_bXX : ContDiff ℝ 1 fun η : BDom s₁ → ℝ => bXX w₁ η :=
  ContDiff.sum fun w _ => (cd_uP w).mul (cd_bx w₁ w)

lemma cd_bz (t : D.Dom 1) : ContDiff ℝ 1 fun η : BDom s₁ → ℝ => bz w₁ η t :=
  (((cd_coord _).sub ((cd_coord _).mul (cd_uP _))).sub
    (ContDiff.sum fun w _ => (cd_uP w).mul (cd_bRt _))).sub (cd_bXX w₁)

lemma cd_bandCov : ContDiff ℝ 1 (bandCov w₁ (s₁ := s₁)) := by
  rw [contDiff_pi]
  rintro (⟨s, j⟩ | i)
  · by_cases h : s = s₁
    · simp only [bandCov, h, dite_true]
      exact ((((cd_bRt _).add (cd_bx w₁ _)).add (cd_bz w₁ _))).sub
        (ContDiff.sum fun s' _ => (cd_coord _).mul (cd_coord _))
    · simp only [bandCov, h, dite_false]; exact cd_coord _
  · exact cd_coord _

end BandMap

lemma zero_of_margins (g : D.Dom 0 → ℝ) (h : D.Dom 1 → ℝ) (P : D.Dom 0 → ℝ) (Q : D.Dom 1 → ℝ)
    (hP : ∑ w, P w = 1) (hQ : ∑ t, Q t = 1) (h1 : ∀ w, ∑ t, (g w + h t) * Q t = 0)
    (h2 : ∀ t, ∑ w, P w * (g w + h t) = 0) : ∀ w t, g w + h t = 0 := by
  have e1 : ∀ w, g w = -∑ t, h t * Q t := fun w => by
    have := h1 w; simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hQ] at this
    linarith
  have e2 : ∀ t, h t = -∑ w, P w * g w := fun t => by
    have := h2 t; simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hP] at this
    linarith
  intro w t
  have : ∑ w, P w * g w = -∑ t, h t * Q t := by
    simp_rw [e1, ← Finset.sum_mul, hP, one_mul]
  rw [e1 w, e2 t, this]; ring

lemma bandBad_subset : BandBad w₁ ⊆ ⋃ s₁ : SIdx D, Set.range (bandCov w₁ (s₁ := s₁)) := by
  rintro ξ ⟨y, y', hne, hann⟩
  have hy : y ≠ 0 := by
    rintro rfl
    have := hann (Pi.single (Sum.inl w₁) 1)
    simp at this
    exact hne.elim (fun h => h rfl) (fun h => h this)
  obtain ⟨s₁, hs₁⟩ : ∃ s, y s ≠ 0 := by
    by_contra hc; push_neg at hc; exact hy (funext hc)
  set c := y s₁
  set ŷ : SIdx D → ℝ := fun s => y s / c
  set ŷ' := y' / c
  have hŷ1 : ŷ s₁ = 1 := div_self hs₁
  have hann' : ∀ d, ∑ s, ŷ s * tang ξ (uOf ξ) d s + ŷ' * d (Sum.inl w₁) = 0 := by
    intro d
    have := hann d
    simp only [ŷ, ŷ', div_mul_eq_mul_div, ← Finset.sum_div, ← add_div, this, zero_div]
  set R := bRow ξ ŷ
  set rr : D.Dom 0 → ℝ := fun w => ∑ t, R w t * chQ ξ t
  set cc : D.Dom 1 → ℝ := fun t => ∑ w, chP ξ w * R w t
  have M1 : ∀ w, rr w = rr (phaseBase D 0) - ŷ' * (if w = w₁.1 then 1 else 0) := by
    intro w
    by_cases hw : w = (phaseBase D 0)
    · rw [hw, if_neg (Ne.symm w₁.2)]; ring
    · have := hann' (Pi.single (Sum.inl ⟨w, hw⟩) 1)
      rw [tang_pair] at this
      simp only [Pi.single_apply, Sum.inl.injEq, reduceCtorEq, if_false, zero_mul,
        Finset.sum_const_zero, add_zero, ite_mul, one_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at this
      by_cases h1 : w = w₁.1
      · have h1' : (⟨w, hw⟩ : {w // w ≠ (phaseBase D 0)}) = w₁ := Subtype.ext h1
        rw [if_pos h1]
        rw [if_pos h1'.symm] at this
        simp only [rr]; linarith
      · have h1' : w₁ ≠ (⟨w, hw⟩ : {w // w ≠ (phaseBase D 0)}) := fun e => h1 (congrArg Subtype.val e).symm
        rw [if_neg h1]
        rw [if_neg h1'] at this
        simp only [rr]; linarith
  have M2 : ∀ t, cc t = cc (phaseBase D 1) := by
    intro t
    by_cases ht : t = (phaseBase D 1)
    · rw [ht]
    · have := hann' (Pi.single (Sum.inr ⟨t, ht⟩) 1)
      rw [tang_pair] at this
      simp only [Pi.single_apply, Sum.inr.injEq, reduceCtorEq, if_false, zero_mul,
        Finset.sum_const_zero, zero_add, mul_zero, add_zero, ite_mul, one_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at this
      simp only [cc]; linarith
  have hPs : ∑ w, chP ξ w = 1 := dec_sum _ _
  have hQs : ∑ t, chQ ξ t = 1 := dec_sum _ _
  have hPQ : ∑ t, chQ ξ t * cc t = ∑ w, chP ξ w * rr w := by
    simp only [cc, rr, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => by ring
  have hcc : ∀ t, cc t = rr (phaseBase D 0) - ŷ' * chP ξ w₁.1 := by
    intro t
    have : ∑ t, chQ ξ t * cc t = cc (phaseBase D 1) := by
      simp_rw [M2, ← Finset.sum_mul, hQs, one_mul]
    rw [M2 t, ← this, hPQ]
    have hite : ∑ w, chP ξ w * (if w = w₁.1 then (1 : ℝ) else 0) = chP ξ w₁.1 := by simp
    have e : ∀ w, chP ξ w * rr w = rr (phaseBase D 0) * chP ξ w -
        ŷ' * (chP ξ w * (if w = w₁.1 then (1 : ℝ) else 0)) := fun w => by rw [M1 w]; ring
    rw [Finset.sum_congr rfl fun w _ => e w, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hPs, hite, mul_one]
  -- the preimage point
  let η : BDom s₁ → ℝ
    | Sum.inl (s, j) => ξ (Sum.inl (s.1, j))
    | Sum.inr (Sum.inl s) => ŷ s.1
    | Sum.inr (Sum.inr (Sum.inl _)) => ŷ'
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) =>
        R j.1.1 j.1.2 - R j.1.1 (phaseBase D 1) - R (phaseBase D 0) j.1.2 + R (phaseBase D 0) (phaseBase D 1)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => rr (phaseBase D 0)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) => uOf ξ i
  have eU : bU η = uOf ξ := rfl
  have eRt : ∀ w t, bRt η (w, t) = R w t - R w (phaseBase D 1) - R (phaseBase D 0) t + R (phaseBase D 0) (phaseBase D 1) := by
    intro w t
    unfold bRt
    split_ifs with h
    · rfl
    · by_cases hw : w = (phaseBase D 0)
      · rw [hw]; ring
      · have ht : t = (phaseBase D 1) := by by_contra ht; exact h ⟨hw, ht⟩
        rw [ht]; ring
  have eL : bLam η = rr (phaseBase D 0) := rfl
  have eY' : bY' η = ŷ' := rfl
  -- uniqueness: `bRf η = R`
  have hRf : ∀ w t, bRf w₁ η w t = R w t := by
    have hz : ∑ t, bz w₁ η t * chQ ξ t = 0 := by
      simp only [bz, bXX, bx, eU, uP_uOf, uQ_uOf, sub_mul, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hQs, one_mul, mul_sub, ← Finset.mul_sum, hPs, mul_one, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have : ∑ t, (∑ w, chP ξ w * bRt η (w, t)) * chQ ξ t =
          ∑ w, chP ξ w * ∑ t, bRt η (w, t) * chQ ξ t := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => by ring
      rw [this]; ring
    have key := zero_of_margins (fun w => bx w₁ η w - R w (phaseBase D 1))
      (fun t => bz w₁ η t - R (phaseBase D 0) t + R (phaseBase D 0) (phaseBase D 1)) (chP ξ) (chQ ξ) hPs hQs
      (fun w => by
        have e : ∀ t, (bx w₁ η w - R w (phaseBase D 1) + (bz w₁ η t - R (phaseBase D 0) t + R (phaseBase D 0) (phaseBase D 1))) =
            bRf w₁ η w t - R w t := fun t => by simp only [bRf, eRt]; ring
        simp_rw [e, sub_mul, Finset.sum_sub_distrib]
        simp only [bRf, add_mul, Finset.sum_add_distrib, hz, add_zero, ← Finset.mul_sum, hQs,
          mul_one]
        have : ∑ t, R w t * chQ ξ t = rr w := rfl
        rw [this, M1 w]
        simp only [bx, eU, uQ_uOf, eL, eY']
        ring)
      (fun t => by
        have e : ∀ w, chP ξ w * (bx w₁ η w - R w (phaseBase D 1) + (bz w₁ η t - R (phaseBase D 0) t + R (phaseBase D 0) (phaseBase D 1))) =
            chP ξ w * (bRf w₁ η w t - R w t) := fun w => by simp only [bRf, eRt]; ring
        simp_rw [e, mul_sub, Finset.sum_sub_distrib]
        have : ∑ w, chP ξ w * R w t = cc t := rfl
        rw [this, hcc t]
        simp only [bRf, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hPs, one_mul]
        have hX : ∑ w, chP ξ w * bx w₁ η w = bXX w₁ η := by simp only [bXX, eU, uP_uOf]
        rw [hX]
        simp only [bz, eU, uP_uOf, eL, eY']
        ring)
    intro w t
    have := key w t
    have e : bx w₁ η w - R w (phaseBase D 1) + (bz w₁ η t - R (phaseBase D 0) t + R (phaseBase D 0) (phaseBase D 1)) = bRf w₁ η w t - R w t := by
      simp only [bRf, eRt]; ring
    linarith
  refine Set.mem_iUnion.2 ⟨s₁, η, funext fun x => ?_⟩
  rcases x with ⟨s, j⟩ | i
  · by_cases h : s = s₁
    · subst h
      simp only [bandCov, dite_true, hRf]
      have hK : ∀ s' : SIdx D, chK ξ j.1 j.2 s'.1 = ξ (Sum.inl (s', j)) := fun s' =>
        dec_of_ne _ (fun s'' => ξ (Sum.inl (s'', (j.1, j.2)))) s'
      simp only [R, bRow, hK]
      rw [Fintype.sum_eq_add_sum_subtype_ne _ s, hŷ1, one_mul]
      simp only [bY]
      ring
    · exact dif_neg h
  · rcases i with w | t <;> rfl

lemma card_bDom_lt (h : Fintype.card (D.Dom 2) + 2 ≤ Fintype.card (D.Dom 0) + Fintype.card (D.Dom 1))
    (s₁ : SIdx D) : Fintype.card (BDom s₁) < Fintype.card (ChartIdx D) := by
  have hJ : Fintype.card (BJ D) = (Fintype.card (D.Dom 0) - 1) * (Fintype.card (D.Dom 1) - 1) := by
    rw [Fintype.card_congr (Equiv.subtypeProdEquivProd (p := fun w : D.Dom 0 => w ≠ phaseBase D 0)
      (q := fun t : D.Dom 1 => t ≠ phaseBase D 1)), Fintype.card_prod, card_ne, card_ne]
  simp only [BDom, ChartIdx, UIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, hJ,
    card_ne]
  have hS : 1 ≤ Fintype.card (SIdx D) := Fintype.card_pos_iff.2 ⟨s₁⟩
  rw [card_ne] at hS
  have hW : 1 ≤ Fintype.card (D.Dom 0) := Fintype.card_pos
  have hT : 1 ≤ Fintype.card (D.Dom 1) := Fintype.card_pos
  obtain ⟨a, ha⟩ : ∃ a, Fintype.card (D.Dom 0) = a + 1 := ⟨_, (Nat.sub_add_cancel hW).symm⟩
  obtain ⟨b, hb⟩ : ∃ b, Fintype.card (D.Dom 1) = b + 1 := ⟨_, (Nat.sub_add_cancel hT).symm⟩
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card (D.Dom 2) = k + 2 := ⟨Fintype.card (D.Dom 2) - 2, by omega⟩
  rw [ha, hb, hk] at h ⊢
  simp only [Nat.add_sub_cancel, show k + 2 - 1 - 1 = k by omega, show k + 2 - 1 = k + 1 by omega]
  have : k + 2 ≤ a + b := by omega
  nlinarith

theorem volume_bandBad
    (h : Fintype.card (D.Dom 2) + 2 ≤ Fintype.card (D.Dom 0) + Fintype.card (D.Dom 1)) :
    volume (BandBad w₁) = 0 := by
  have hpos : 1 ≤ Fintype.card (ChartIdx D) := Fintype.card_pos_iff.2 ⟨Sum.inr (Sum.inl w₁)⟩
  have hdim : dimH (BandBad w₁) < Fintype.card (ChartIdx D) := by
    refine lt_of_le_of_lt (dimH_mono (bandBad_subset w₁)) ?_
    rw [dimH_iUnion]
    refine lt_of_le_of_lt (iSup_le fun s₁ => ?_) (show ((Fintype.card (ChartIdx D) - 1 : ℕ) : ℝ≥0∞) <
      Fintype.card (ChartIdx D) by exact_mod_cast (by omega : Fintype.card (ChartIdx D) - 1 <
        Fintype.card (ChartIdx D)))
    refine (dimH_range_le_of_locally_lipschitzOn fun x =>
      ((cd_bandCov w₁ (s₁ := s₁)).contDiffAt).exists_lipschitzOnWith).trans ?_
    rw [Real.dimH_univ_pi]
    have := card_bDom_lt h s₁
    exact_mod_cast (by omega : Fintype.card (BDom s₁) ≤ Fintype.card (ChartIdx D) - 1)
  have h0 : μH[((Fintype.card (ChartIdx D) : ℝ≥0) : ℝ)] (BandBad w₁) = 0 :=
    hausdorffMeasure_of_dimH_lt (by rw [ENNReal.coe_natCast]; exact hdim)
  rw [NNReal.coe_natCast, hausdorffMeasure_pi_real] at h0
  exact h0

end BandCover

/-- **The band `d_S ≤ d_W + d_T - 2` (with `d_W ≥ 2`): generic NON-pinning.**  For Lebesgue-a.e.
chart point, neither `P(W)` nor `P(W,T)` is pinned at any positive model with that chart point. -/
theorem collider_band_generic_not_pinned (hW : 2 ≤ Fintype.card (D.Dom 0))
    (h : Fintype.card (D.Dom 2) + 2 ≤ Fintype.card (D.Dom 0) + Fintype.card (D.Dom 1)) :
    ∀ᵐ ξ ∂(volume : Measure (ChartIdx D → ℝ)), ∀ M₁ : CausalModel colliderGraph D, M₁.IsPositive →
      (∀ w t, colK M₁ w t = chK ξ w t) → colPW M₁ = chP ξ → colPT M₁ = chQ ξ →
        ¬ PinnedAt colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ M₁ ∧
        ¬ PinnedAt colliderGraph D colliderInputs ({0, 1} : Finset (Fin 3)) ∅ M₁ := by
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card (D.Dom 0))
    (phaseBase D 0)
  have hnull : ∀ᵐ ξ ∂(volume : Measure (ChartIdx D → ℝ)), ξ ∉ BandBad ⟨w, hw⟩ := by
    rw [ae_iff]; simpa using volume_bandBad ⟨w, hw⟩ h
  filter_upwards [hnull] with ξ hξ M₁ hpos hK hP hQ
  exact band_not_pinned ⟨w, hw⟩ hξ hpos hK hP hQ


/-! ## The generic collider law (all domain sizes) -/

/-- **The generic collider law.**  Write `d_W, d_T, d_S` for the domain sizes and let the threshold
be `d_W + d_T` if `min(d_W, d_T) ≥ 2` and `d_W + d_T - 1` if `min(d_W, d_T) = 1`.  "a.e." is
Lebesgue measure on the affine chart (`ChartIdx D → ℝ`), whose positive part has positive measure
(`volume_chartPos_pos`) and consists of positive models (`chartPos_realised`).
1. **Above the threshold**: for a.e. chart point, `P(W)` and `P(W,T)` are pinned.
2. **Band** `d_S ≤ d_W + d_T - 2` (with `d_W ≥ 2`): for a.e. chart point, neither is pinned.
3. **Square cells** `d_S = d_W + d_T - 1`, `min(d_W, d_T) ≥ 2`: the non-pinned chart points have
   positive measure (so generic pinning fails), while pinned positive models exist.
4. **`d_W = 1`**: `P(W)` is pinned at every positive model; `P(W,T)` is pinned at no positive model
   when `d_S < d_T` (and a.e. pinned when `d_S ≥ d_T`, which is item 1). -/
theorem collider_law_generic :
    ((Fintype.card (D.Dom 0) + Fintype.card (D.Dom 1) ≤ Fintype.card (D.Dom 2) ∨
        ((Fintype.card (D.Dom 0) = 1 ∨ Fintype.card (D.Dom 1) = 1) ∧
          Fintype.card (D.Dom 0) + Fintype.card (D.Dom 1) ≤ Fintype.card (D.Dom 2) + 1)) →
      ∀ᵐ ξ ∂(volume : Measure (ChartIdx D → ℝ)), ∀ M₁ : CausalModel colliderGraph D,
        M₁.IsPositive → (∀ w t, colK M₁ w t = chK ξ w t) → colPW M₁ = chP ξ → colPT M₁ = chQ ξ →
          PinnedAt colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ M₁ ∧
          PinnedAt colliderGraph D colliderInputs ({0, 1} : Finset (Fin 3)) ∅ M₁) ∧
    (2 ≤ Fintype.card (D.Dom 0) →
      Fintype.card (D.Dom 2) + 2 ≤ Fintype.card (D.Dom 0) + Fintype.card (D.Dom 1) →
      ∀ᵐ ξ ∂(volume : Measure (ChartIdx D → ℝ)), ∀ M₁ : CausalModel colliderGraph D,
        M₁.IsPositive → (∀ w t, colK M₁ w t = chK ξ w t) → colPW M₁ = chP ξ → colPT M₁ = chQ ξ →
          ¬ PinnedAt colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ M₁ ∧
          ¬ PinnedAt colliderGraph D colliderInputs ({0, 1} : Finset (Fin 3)) ∅ M₁) ∧
    (2 ≤ Fintype.card (D.Dom 0) → 2 ≤ Fintype.card (D.Dom 1) →
      Fintype.card (D.Dom 2) + 1 = Fintype.card (D.Dom 0) + Fintype.card (D.Dom 1) →
      0 < volume {ξ : ChartIdx D → ℝ | ξ ∈ ChartPos D ∧ ∀ M₁ : CausalModel colliderGraph D,
        M₁.IsPositive → (∀ w t, colK M₁ w t = chK ξ w t) → colPW M₁ = chP ξ → colPT M₁ = chQ ξ →
          ¬ PinnedAt colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ M₁ ∧
          ¬ PinnedAt colliderGraph D colliderInputs ({0, 1} : Finset (Fin 3)) ∅ M₁} ∧
      ∃ M₁ : CausalModel colliderGraph D, M₁.IsPositive ∧
        PinnedAt colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ M₁ ∧
        PinnedAt colliderGraph D colliderInputs ({0, 1} : Finset (Fin 3)) ∅ M₁) ∧
    (Fintype.card (D.Dom 0) = 1 →
      (∀ M₁ : CausalModel colliderGraph D, M₁.IsPositive →
        PinnedAt colliderGraph D colliderInputs ({0} : Finset (Fin 3)) ∅ M₁) ∧
      (Fintype.card (D.Dom 2) < Fintype.card (D.Dom 1) → ∀ M₁ : CausalModel colliderGraph D,
        M₁.IsPositive → ¬ PinnedAt colliderGraph D colliderInputs ({0, 1} : Finset (Fin 3)) ∅ M₁)) := by
  refine ⟨fun h => ?_, fun hW h => collider_band_generic_not_pinned hW h,
    fun hW hT h => ⟨collider_square_positive_measure hW hT h, collider_reporter_pinned (by omega)⟩,
    fun hW => ⟨fun _ hpos => collider_pinned_PW_of_card_one hW hpos,
      fun h _ hpos => collider_not_pinned_PWT_of_lt_T h hpos⟩⟩
  rcases h with h | ⟨hW | hT, h⟩
  · exact collider_generic_pinned h
  · exact collider_generic_pinned_W1 hW (by omega)
  · exact collider_generic_pinned_T1 hT (by omega)

end ColliderLaw
end Criterion
end GenericID
end Causality
