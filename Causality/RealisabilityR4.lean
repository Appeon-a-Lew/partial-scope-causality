import Causality.Realisability

/-!
# Track 3: the realisability conjecture R4

Conjecture R4 (`research/track3/criterion_lean/CONJECTURES.md`) predicts, for a district `C₀` with its
outside parents fixed, when *generic linear realisability* holds. This file makes the statement
precise and proves both directions for explicit graph classes.

## Part A: the precise notion
* `linT G D C₀`: the **canonical linear constraint space**. It is the linear span of all block
  differences `M₂.Q C₀ - M₁.Q C₀` of positive models, i.e. the direction space of the affine hull of
  the realisable set of `Q[C₀]`.
  - It is the smallest linear `T` that is sound for every input family (`linT_le`).
  - Soundness (`hT` of `pinned_iff_cfactor_of_ext`) is therefore automatic (`diff_mem_linT`).
* `LinRealisable M₁ C₀ := ExtRealisable M₁ C₀ (· ∈ linT G D C₀)`. This is exact realisability, not a
  tangent notion. No latent-size bound is needed, since `ExtReal.E` is existential.
* `pinned_iff_linT`: if `LinRealisable M₁ C₀` holds, then for block-linear queries with
  input-determined cofactors, `PinnedAt ↔` the kernel condition on `linT`.
* `linT_eq_of_extRealisable`: if a sound submodule `S` is externally realisable at one positive
  model, then `linT = S`. So the affine hull of the realisable set is exactly `S` (the dimension
  statement).

**R4 in this language.**
- (⇐) Under the order condition, `LinRealisable M₁ C₀` holds on a nonempty open set of positive
  models.
- (⇒) Otherwise it fails at generic `M₁`.

## Part B: necessity, the root-pair pattern (every model, not only generic ones)
* `not_extRealisable_of_rootPair`. Hypotheses:
  - `a ≠ c` in `C₀`, neither with a parent inside `C₀`;
  - no common latent;
  - `|a|, |c| ≥ 2`.

  Then `LinRealisable M₁ C₀` fails at **every** model `M₁`. The reason: every model satisfies the
  nonlinear constraint `Q[{a,c}] = Q[{a}]·Q[{c}]`, where all three are linear marginals of `Q[C₀]`.
  A `linT` direction built from four positive product models violates it to first order.
* `not_linRealisable_of_not_clique`: with no directed edges inside `C₀`, a non-adjacent pair is a
  root pair. So for such districts, *not a clique ⟹ failure everywhere*.
* Instances: `biPath_not_linRealisable` (path, deficit 1), `biStar_not_linRealisable` (star,
  deficit 4), `biCycle4_not_linRealisable` (4-cycle, deficit 2).
* `not_linRealisable_of_splitE` / `not_linRealisable_of_ancSplitE` (**ancestral-split pattern**,
  every positive model): `A ⊇ A₁` ancestral in `G[C₀]`, `A₂ = A \ A₁`, `E ⊇ A₂` with no latent to
  `A \ E`, and a vertex `w ∈ A₁ ∪ pa(A₁)` outside `E ∪ pa(E)`.  The invariant
  `Q[A](o) Q[A₁](o') = Q[A](o') Q[A₁](o)` (Verma/ratio type: `Q[A]/Q[A₁] = Q[E]/Q[E ∩ A₁]` is local
  in `E ∪ pa E`) holds in every model, and a `linT` direction from four positive latent-free
  models breaks it.  Root pairs, ratio patterns (`a → c`, `z → a`, `z ↛ c`) and
  conditional-independence patterns are special cases.  Numerically it holds on every sampled
  district with positive tangent deficit except the classic Verma pattern (2 cases), and never on
  a district with deficit 0.
* `not_linRealisable_of_verma` (**Verma pattern**, every positive model): `b, c, d ∈ C₀`, `b` a
  root of `G[C₀]`, internal parents `pa c ∩ C₀ ⊆ {b}`, `pa d ∩ C₀ ⊆ {c}`, no latent `b–c`, `c–d`,
  and an outside `w → c`, `w ↛ d` (the classic `w → b → c → d`, `b ↔ d`).  Invariant: the nested
  constraint `Σ_b Q[{b,c,d}] Q[{b}] / Q[{b,c}] = Q[{d}]` (free of `w`); the breaking direction
  keeps `Q[{b}]`, `Q[{b,c}]` fixed, so the functional moves exactly affinely in `ε`.
  Numerically, split ∨ Verma fires on all 248 genuine positive-deficit districts and on none of
  the 255 deficit-0 ones (`r4/r4_verma_coverage.log`).
* `biPath_linT_iff_false`: on `0 ↔ 1 ↔ 2` with inputs `{P(0), P(2)}` and target `P(0,2)`, every
  hypothesis of `pinned_iff_cfactor_of_ext` except realisability holds, with the canonical `T = linT`
  and `C₀ = V`. Yet the naive iff conclusion is **false** at every positive model.

## Part C: sufficiency for the bidirected triangle (no observed parents, any finite domains)
* `triReal`, `triReal_Q`: an explicit external realisation (selector-bit latents) of every
  normalised `q` in the ball `|q - 1/N| ≤ 1/(8N)`, `N = |a||b||c|` (`tri_ball_realise`).
* `triangle_R4`: `linT = triSub` (local in `(a,b,c)`, total mass zero: the affine hull is the whole
  simplex), and `LinRealisable M₁` holds at the uniform model and at every model whose block is within
  `1/(16N)` of uniform.  `pinned_iff_triangle`: the resulting pinning iff with no realisability
  hypothesis.  No implicit-function theorem is used.
* `biTriangle_R4`: the concrete instance on `Fin 3`, for every domain.

## Part D: CHSH (any graph, any latent alphabets)
* `chsh_bound`: `E₀₀ + E₀₁ + E₁₀ - E₁₁ ≤ 2` for the correlators of `Q[{a,b}]` of every model, when
  there is no directed edge between `a` and `b` and the settings are separated.
* `not_linRealisable_of_two_facets`: a block saturating two CHSH inequalities, together with a
  `linT` direction that pushes one of them outward and the other inward, is not linearly
  realisable, for either sign of `ε`.  This is the abstract form of the exact `(3,2)` point of
  `bell_exact.py`.

## Part F (namespace `Bell`): `bell_32_not_linRealisable`
* The exact `(3,2)` Bell point of `bell_exact.py` as an explicit positive model on the concrete
  graph `z1 → a ↔ b ← z2` (`|z1| = 3`, binary `z2, a, b`): `LinRealisable` fails there, although
  the district is a bidirected clique.  So R4 (⇐) can only hold on an open set of models.

## Part G: saturation and fully-informed sinks (R4 (⇐), inductive class)
* `Saturated C₀`: every positive `q` in the affine hull is realised exactly;
  `linRealisable_of_saturated` gives `LinRealisable` at every positive model.
* `saturated_singleton`, `saturated_edge` (one-sided edges), and `saturated_sinkExtend`: adding a
  sink `c` with `S ∪ pa(S) ⊆ pa(c) ∪ {c}` (shared latents allowed) preserves saturation.
  Example `triApex_linRealisable`: triangle `0 ↔ 1 ↔ 2 ↔ 0` with `0 → 2`, `1 → 2` is linearly
  realisable at every positive model.

## Part E: one-sided edges with the canonical constraint space
* `edge_realise`: the response-function construction, with the `a`-kernel taken from the target.
* `linRealisable_edge`: for `a ↔ b`, `b ↛ a`, `pa a ⊆ pa b`, at **every** positive model,
  `LinRealisable` holds and `linT = tEdgeSub`.  `linRealisable_singleton` does the same for
  singletons.
-/

open scoped BigOperators

namespace Causality
namespace GenericID
namespace Realisability
namespace R4

open PartialScope GeneralizedQ Criterion
open CausalModel (sumOver)

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable {G : SemiMarkovianGraph V U} {D : ObsDomain V}

/-! ## Part A: the canonical linear constraint space and linear realisability -/

section Canonical

/-- All block differences `M₂.Q C₀ - M₁.Q C₀` of positive models. -/
def blockDiffs (G : SemiMarkovianGraph V U) (D : ObsDomain V) (C₀ : Finset V) :
    Set (ObsAssign D → ℝ) :=
  {f | ∃ M₁ M₂ : CausalModel G D, M₁.IsPositive ∧ M₂.IsPositive ∧ f = M₂.Q C₀ - M₁.Q C₀}

/-- **The canonical linear constraint space** of the block `C₀`: the span of all block differences
of positive models.  It is the direction space of the affine hull of the realisable set of
`Q[C₀]`. -/
noncomputable def linT (G : SemiMarkovianGraph V U) (D : ObsDomain V) (C₀ : Finset V) :
    Submodule ℝ (ObsAssign D → ℝ) :=
  Submodule.span ℝ (blockDiffs G D C₀)

lemma diff_mem_linT {M₁ M₂ : CausalModel G D} (h₁ : M₁.IsPositive) (h₂ : M₂.IsPositive)
    (C₀ : Finset V) : M₂.Q C₀ - M₁.Q C₀ ∈ linT G D C₀ :=
  Submodule.subset_span ⟨M₁, M₂, h₁, h₂, rfl⟩

/-- `linT` is the smallest submodule containing all block differences of positive models. -/
lemma linT_le {C₀ : Finset V} (S : Submodule ℝ (ObsAssign D → ℝ))
    (hS : ∀ M₁ M₂ : CausalModel G D, M₁.IsPositive → M₂.IsPositive → M₂.Q C₀ - M₁.Q C₀ ∈ S) :
    linT G D C₀ ≤ S := by
  refine Submodule.span_le.mpr ?_
  rintro f ⟨M₁, M₂, h₁, h₂, rfl⟩
  exact hS M₁ M₂ h₁ h₂

/-- **Generic linear realisability, precise form.**  Every direction of the canonical constraint
space is reached exactly, up to a nonzero factor, by a positive external realisation. -/
def LinRealisable (M₁ : CausalModel G D) (C₀ : Finset V) : Prop :=
  ExtRealisable M₁ C₀ (fun δ => δ ∈ linT G D C₀)

lemma extRealisable_mono {M₁ : CausalModel G D} {C₀ : Finset V}
    {T T' : (ObsAssign D → ℝ) → Prop} (h : ∀ δ, T' δ → T δ) (hT : ExtRealisable M₁ C₀ T) :
    ExtRealisable M₁ C₀ T' :=
  fun δ hδ => hT δ (h δ hδ)

/-- A realised direction lies in `linT`. -/
lemma mem_linT_of_realised {M₁ : CausalModel G D} (hpos₁ : M₁.IsPositive) {C₀ : Finset V}
    {δ : ObsAssign D → ℝ} {ε : ℝ} (hε : ε ≠ 0) (R : ExtReal G D C₀)
    (hRpos : ∀ obs, 0 < R.Q C₀ obs) (hRQ : ∀ obs, R.Q C₀ obs = M₁.Q C₀ obs + ε * δ obs) :
    δ ∈ linT G D C₀ := by
  have hM := diff_mem_linT hpos₁ (surgery_isPositive hpos₁ R hRpos) C₀
  have heq : (surgery M₁ C₀ R).Q C₀ - M₁.Q C₀ = ε • δ := by
    funext o
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [surgery_Q_block, hRQ]; ring
  rw [heq] at hM
  have := Submodule.smul_mem _ ε⁻¹ hM
  rwa [smul_smul, inv_mul_cancel₀ hε, one_smul] at this

/-- **Affine hull = `S` (dimension statement).**  If a submodule `S` contains every block
difference of positive models and is externally realisable at some positive model, then
`linT = S`. -/
theorem linT_eq_of_extRealisable {C₀ : Finset V} (S : Submodule ℝ (ObsAssign D → ℝ))
    (hS : ∀ M₁ M₂ : CausalModel G D, M₁.IsPositive → M₂.IsPositive → M₂.Q C₀ - M₁.Q C₀ ∈ S)
    {M₁ : CausalModel G D} (hpos₁ : M₁.IsPositive) (hext : ExtRealisable M₁ C₀ (· ∈ S)) :
    linT G D C₀ = S := by
  refine le_antisymm (linT_le S hS) (fun δ hδ => ?_)
  obtain ⟨ε, hε, R, hRpos, hRQ⟩ := hext δ hδ
  exact mem_linT_of_realised hpos₁ hε R hRpos hRQ

/-- Realisability of a sound submodule gives linear realisability. -/
lemma linRealisable_of_le {C₀ : Finset V} (S : Submodule ℝ (ObsAssign D → ℝ))
    (hS : ∀ M₁ M₂ : CausalModel G D, M₁.IsPositive → M₂.IsPositive → M₂.Q C₀ - M₁.Q C₀ ∈ S)
    {M₁ : CausalModel G D} (hext : ExtRealisable M₁ C₀ (· ∈ S)) : LinRealisable M₁ C₀ :=
  extRealisable_mono (fun δ hδ => linT_le S hS hδ) hext

variable {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}

/-- **Pinning iff with the canonical constraint space.**  Soundness is automatic, so for
block-linear inputs and target with input-determined cofactors, linear realisability at `M₁` is the
only remaining hypothesis. -/
theorem pinned_iff_linT (C₀ : Finset V) {M₁ : CausalModel G D} (hpos₁ : M₁.IsPositive)
    (hBL : ∀ p ∈ 𝒟, BlockLinear G C₀ p.2) (hBLt : BlockLinear G C₀ Y)
    (hcof : ∀ p ∈ 𝒟, InputDetermined G D 𝒟 (fun M => M.Q (cofSet C₀ p.2)))
    (hcofT : InputDetermined G D 𝒟 (fun M => M.Q (cofSet C₀ Y)))
    (hlin : LinRealisable M₁ C₀) :
    PinnedAt G D 𝒟 X Y M₁ ↔ ∀ δ : ObsAssign D → ℝ, δ ∈ linT G D C₀ →
      (∀ p ∈ 𝒟, ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet C₀ p.2)) C₀ p.1 p.2 obs o'' * δ o'' = 0) →
      ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet C₀ Y)) C₀ X Y obs o'' * δ o'' = 0 :=
  pinned_iff_cfactor_of_ext C₀ hpos₁ hBL hBLt hcof hcofT (fun δ => δ ∈ linT G D C₀)
    (fun M₂ hpos₂ _ => diff_mem_linT hpos₁ hpos₂ C₀) hlin

/-- The singleton constraint space `TLoc` as a submodule. -/
def tLocSub (G : SemiMarkovianGraph V U) (D : ObsDomain V) (v : V) :
    Submodule ℝ (ObsAssign D → ℝ) where
  carrier := {δ | TLoc G v δ}
  add_mem' := by
    rintro δ₁ δ₂ ⟨h1, s1⟩ ⟨h2, s2⟩
    refine ⟨fun o₁ o₂ ha hb => ?_, fun o => ?_⟩
    · simp only [Pi.add_apply]; rw [h1 o₁ o₂ ha hb, h2 o₁ o₂ ha hb]
    · simp only [Pi.add_apply, Finset.sum_add_distrib, s1 o, s2 o, add_zero]
  zero_mem' := ⟨fun _ _ _ _ => rfl, fun _ => by simp⟩
  smul_mem' := by
    rintro t δ ⟨h1, s1⟩
    refine ⟨fun o₁ o₂ ha hb => ?_, fun o => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; rw [h1 o₁ o₂ ha hb]
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, s1 o, mul_zero]

/-- **R4 (⇐) for singleton districts, at every positive model.**  `linT = TLoc`, and linear
realisability holds everywhere. -/
theorem linRealisable_singleton {M₁ : CausalModel G D} (hpos₁ : M₁.IsPositive) (v : V) :
    LinRealisable M₁ {v} ∧ linT G D {v} = tLocSub G D v := by
  have hS : ∀ M₁ M₂ : CausalModel G D, M₁.IsPositive → M₂.IsPositive →
      M₂.Q {v} - M₁.Q {v} ∈ tLocSub G D v := fun M₁ M₂ _ _ => tLoc_sound M₁ M₂ v
  exact ⟨linRealisable_of_le _ hS (extRealisable_singleton hpos₁ v),
    linT_eq_of_extRealisable _ hS hpos₁ (extRealisable_singleton hpos₁ v)⟩

end Canonical

/-! ## Part B: necessity, the root-pair pattern -/

section Necessity

/-- A latent-free model with local mechanisms `f v`, each reading only `obs v`. -/
noncomputable def prodModel (G : SemiMarkovianGraph V U) (D : ObsDomain V)
    (f : V → ObsAssign D → ℝ) (hloc : ∀ v (o₁ o₂ : ObsAssign D), o₁ v = o₂ v → f v o₁ = f v o₂)
    (h0 : ∀ v o, 0 ≤ f v o) (h1 : ∀ v o, ∑ x : D.Dom v, f v (Function.update o v x) = 1) :
    CausalModel G D where
  DomU := fun _ => Unit
  finU := fun _ => inferInstance
  decU := fun _ => inferInstance
  nonemptyU := fun _ => inferInstance
  pU := fun _ _ => 1
  pU_nonneg := fun _ _ => zero_le_one
  pU_sum_one := fun _ => by simp
  pV := fun v o _ => f v o
  pV_nonneg := fun v o _ => h0 v o
  pV_local := fun v o₁ o₂ _ _ hv _ _ => hloc v o₁ o₂ hv
  pV_sum_one := fun v o _ => h1 v o

lemma prodModel_Q {f : V → ObsAssign D → ℝ} {hloc h0 h1} (S : Finset V) (o : ObsAssign D) :
    (prodModel G D f hloc h0 h1).Q S o = ∏ v ∈ S, f v o := by
  show ∑ lat : (U → Unit), (∏ v ∈ S, f v o) * ∏ _u : U, (1 : ℝ) = _
  rw [Fintype.sum_unique]
  simp

lemma prodModel_isPositive {f : V → ObsAssign D → ℝ} {hloc h0 h1} (hf : ∀ v o, 0 < f v o) :
    (prodModel G D f hloc h0 h1).IsPositive := by
  intro o
  unfold CausalModel.Pobs
  rw [prodModel_Q]
  exact Finset.prod_pos (fun v _ => hf v o)

/-- Indicator as a real number. -/
noncomputable def ind' {α : Type} [DecidableEq α] (x y : α) : ℝ := if x = y then 1 else 0

lemma sum_ind' {α : Type} [Fintype α] [DecidableEq α] (y : α) : ∑ x : α, ind' x y = 1 := by
  unfold ind'; simp

lemma sum_ind'_mul {α : Type} [Fintype α] [DecidableEq α] (y : α) (g : α → ℝ) :
    ∑ x : α, ind' x y * g x = g y := by
  unfold ind'; simp

/-- The bump `𝟙[x = x₀] - 𝟙[x = x₁]`, read off at the vertex `a`. -/
noncomputable def bump (a : V) (x₀ x₁ : D.Dom a) (o : ObsAssign D) : ℝ :=
  ind' (o a) x₀ - ind' (o a) x₁

lemma abs_bump_le {a : V} {x₀ x₁ : D.Dom a} (hx : x₀ ≠ x₁) (o : ObsAssign D) :
    |bump a x₀ x₁ o| ≤ 1 := by
  unfold bump ind'
  by_cases h0 : o a = x₀
  · have h1 : o a ≠ x₁ := fun h => hx (h0.symm.trans h)
    simp [h0, hx]
  · by_cases h1 : o a = x₁ <;> simp [h0, h1, Ne.symm hx]

lemma sum_bump {a : V} (x₀ x₁ : D.Dom a) (o : ObsAssign D) :
    ∑ x : D.Dom a, bump a x₀ x₁ (Function.update o a x) = 0 := by
  unfold bump
  simp only [Function.update_self, Finset.sum_sub_distrib, sum_ind', sub_self]

/-- The two-parameter product family: uniform everywhere, plus `s · bump` at `a` and `t · bump` at
`c`. -/
noncomputable def bumpFam (a c : V) (x₀ x₁ : D.Dom a) (z₀ z₁ : D.Dom c) (s t : ℝ) :
    V → ObsAssign D → ℝ :=
  fun v o => 1 / (Fintype.card (D.Dom v) : ℝ) + (if v = a then s * bump a x₀ x₁ o else 0) +
    (if v = c then t * bump c z₀ z₁ o else 0)

section BumpFam

variable {a c : V} {x₀ x₁ : D.Dom a} {z₀ z₁ : D.Dom c} {s t : ℝ}

lemma bumpFam_local (v : V) (o₁ o₂ : ObsAssign D) (h : o₁ v = o₂ v) :
    bumpFam a c x₀ x₁ z₀ z₁ s t v o₁ = bumpFam a c x₀ x₁ z₀ z₁ s t v o₂ := by
  unfold bumpFam bump
  by_cases hva : v = a
  · subst hva
    by_cases hvc : v = c
    · subst hvc; simp only [ite_true]; rw [h]
    · simp only [ite_true, hvc, ite_false]; rw [h]
  · by_cases hvc : v = c
    · subst hvc; simp only [hva, ite_false, ite_true]; rw [h]
    · simp [hva, hvc]

lemma bumpFam_sum (v : V) (o : ObsAssign D) :
    ∑ x : D.Dom v, bumpFam a c x₀ x₁ z₀ z₁ s t v (Function.update o v x) = 1 := by
  unfold bumpFam
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hcard : (0 : ℝ) < Fintype.card (D.Dom v) := by exact_mod_cast Fintype.card_pos
  have h1 : ∑ _x : D.Dom v, 1 / (Fintype.card (D.Dom v) : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
  have h2 : ∑ x : D.Dom v, (if v = a then s * bump a x₀ x₁ (Function.update o v x) else 0) = 0 := by
    by_cases hva : v = a
    · subst hva; simp only [ite_true, ← Finset.mul_sum, sum_bump, mul_zero]
    · simp [hva]
  have h3 : ∑ x : D.Dom v, (if v = c then t * bump c z₀ z₁ (Function.update o v x) else 0) = 0 := by
    by_cases hvc : v = c
    · subst hvc; simp only [ite_true, ← Finset.mul_sum, sum_bump, mul_zero]
    · simp [hvc]
  rw [h1, h2, h3]; ring

lemma bumpFam_pos (hac : a ≠ c) (hx : x₀ ≠ x₁) (hz : z₀ ≠ z₁)
    (hs : |s| < 1 / (Fintype.card (D.Dom a) : ℝ)) (ht : |t| < 1 / (Fintype.card (D.Dom c) : ℝ))
    (v : V) (o : ObsAssign D) : 0 < bumpFam a c x₀ x₁ z₀ z₁ s t v o := by
  unfold bumpFam
  have hcard : (0 : ℝ) < Fintype.card (D.Dom v) := by exact_mod_cast Fintype.card_pos
  by_cases hva : v = a
  · subst hva
    have hvc : v ≠ c := hac
    simp only [ite_true, hvc, ite_false, add_zero]
    have hb := abs_bump_le hx o
    have : |s * bump v x₀ x₁ o| ≤ |s| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hb
    have := neg_abs_le (s * bump v x₀ x₁ o)
    linarith
  · by_cases hvc : v = c
    · subst hvc
      simp only [hva, ite_false, ite_true, add_zero, zero_add]
      have hb := abs_bump_le hz o
      have : |t * bump v z₀ z₁ o| ≤ |t| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hb
      have := neg_abs_le (t * bump v z₀ z₁ o)
      linarith
    · simp only [hva, hvc, ite_false, add_zero]
      positivity

lemma bumpFam_a (hac : a ≠ c) (o : ObsAssign D) :
    bumpFam a c x₀ x₁ z₀ z₁ s t a o =
      1 / (Fintype.card (D.Dom a) : ℝ) + s * bump a x₀ x₁ o := by
  unfold bumpFam; simp [hac]

lemma bumpFam_c (hac : a ≠ c) (o : ObsAssign D) :
    bumpFam a c x₀ x₁ z₀ z₁ s t c o =
      1 / (Fintype.card (D.Dom c) : ℝ) + t * bump c z₀ z₁ o := by
  unfold bumpFam; simp [Ne.symm hac]

end BumpFam

/-- The positive product model of the bump family (positivity assumed as a hypothesis). -/
noncomputable def bumpModel (G : SemiMarkovianGraph V U) (D : ObsDomain V) (a c : V)
    (x₀ x₁ : D.Dom a) (z₀ z₁ : D.Dom c) (s t : ℝ)
    (h0 : ∀ v o, 0 ≤ bumpFam a c x₀ x₁ z₀ z₁ s t v o) : CausalModel G D :=
  prodModel G D (bumpFam a c x₀ x₁ z₀ z₁ s t) bumpFam_local h0 bumpFam_sum

/-- Linearity of `sumOver`. -/
lemma sumOver_add_smul (Z : Finset V) (F H : ObsAssign D → ℝ) (ε : ℝ) (o : ObsAssign D) :
    sumOver Z (fun o' => F o' + ε * H o') o = sumOver Z F o + ε * sumOver Z H o := by
  unfold sumOver
  rw [Finset.sum_add_distrib, Finset.mul_sum]

lemma sumOver_sub (Z : Finset V) (F H : ObsAssign D → ℝ) (o : ObsAssign D) :
    sumOver Z (F - H) o = sumOver Z F o - sumOver Z H o := by
  unfold sumOver
  simp only [Pi.sub_apply, Finset.sum_sub_distrib]

variable {C₀ : Finset V} {a c : V}

lemma isAncestralIn_single {C₀ : Finset V} {a : V} (haC : a ∈ C₀)
    (ha : ∀ w ∈ C₀, ¬ G.dir w a) : G.IsAncestralIn {a} C₀ :=
  ⟨Finset.singleton_subset_iff.mpr haC, fun x hx y hy hxy => by
    rw [Finset.mem_singleton.mp hy] at hxy; exact absurd hxy (ha x hx)⟩

lemma isAncestralIn_pair (haC : a ∈ C₀) (hcC : c ∈ C₀)
    (ha : ∀ w ∈ C₀, ¬ G.dir w a) (hc : ∀ w ∈ C₀, ¬ G.dir w c) : G.IsAncestralIn {a, c} C₀ := by
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · rcases Finset.mem_insert.mp hx with rfl | hx
    · exact haC
    · rw [Finset.mem_singleton.mp hx]; exact hcC
  · rcases Finset.mem_insert.mp hy with rfl | hy
    · exact absurd hxy (ha x hx)
    · rw [Finset.mem_singleton.mp hy] at hxy; exact absurd hxy (hc x hx)

/-- **The root-pair constraint, valid in every model.**  The `{a,c}`-marginal of `Q[C₀]` is the
product of its `{a}`- and `{c}`-marginals. -/
theorem rootPair_identity (hac : a ≠ c) (haC : a ∈ C₀) (hcC : c ∈ C₀)
    (ha : ∀ w ∈ C₀, ¬ G.dir w a) (hc : ∀ w ∈ C₀, ¬ G.dir w c)
    (hnc : ∀ u, ¬ (G.uHasChild u a ∧ G.uHasChild u c)) (M : CausalModel G D) (o : ObsAssign D) :
    sumOver (C₀ \ {a, c}) (M.Q C₀) o =
      sumOver (C₀ \ {a}) (M.Q C₀) o * sumOver (C₀ \ {c}) (M.Q C₀) o := by
  rw [CausalModel.Q_marginal_ancestral M (isAncestralIn_pair haC hcC ha hc) o,
    CausalModel.Q_marginal_ancestral M (isAncestralIn_single haC ha) o,
    CausalModel.Q_marginal_ancestral M (isAncestralIn_single hcC hc) o, Finset.insert_eq]
  refine M.Q_union_of_no_cross_confounder (Finset.disjoint_singleton.mpr hac) (fun u => ?_) o
  rintro ⟨⟨x, hx, hux⟩, ⟨y, hy, huy⟩⟩
  rw [Finset.mem_singleton.mp hx] at hux
  rw [Finset.mem_singleton.mp hy] at huy
  exact hnc u ⟨hux, huy⟩

/-- **The violating direction.**  Under the root-pair hypotheses there is `δ ∈ linT` whose `{a}`-
and `{c}`-marginals vanish but whose `{a,c}`-marginal does not. -/
theorem rootPair_direction (hac : a ≠ c) (haC : a ∈ C₀) (hcC : c ∈ C₀)
    (ha : ∀ w ∈ C₀, ¬ G.dir w a) (hc : ∀ w ∈ C₀, ¬ G.dir w c)
    (hda : 2 ≤ Fintype.card (D.Dom a)) (hdc : 2 ≤ Fintype.card (D.Dom c)) :
    ∃ δ : ObsAssign D → ℝ, δ ∈ linT G D C₀ ∧ (∀ o, sumOver (C₀ \ {a}) δ o = 0) ∧
      (∀ o, sumOver (C₀ \ {c}) δ o = 0) ∧ ∃ o, sumOver (C₀ \ {a, c}) δ o ≠ 0 := by
  obtain ⟨x₀, x₁, hx⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card (D.Dom a))
  obtain ⟨z₀, z₁, hz⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card (D.Dom c))
  have hnA : (0 : ℝ) < Fintype.card (D.Dom a) := by exact_mod_cast Fintype.card_pos
  have hnC : (0 : ℝ) < Fintype.card (D.Dom c) := by exact_mod_cast Fintype.card_pos
  set sA : ℝ := 1 / (2 * (Fintype.card (D.Dom a) : ℝ)) with hsA
  set tC : ℝ := 1 / (2 * (Fintype.card (D.Dom c) : ℝ)) with htC
  have hsA_pos : 0 < sA := by positivity
  have htC_pos : 0 < tC := by positivity
  have hsA_lt : sA < 1 / (Fintype.card (D.Dom a) : ℝ) := by
    rw [hsA]; apply one_div_lt_one_div_of_lt hnA; linarith
  have htC_lt : tC < 1 / (Fintype.card (D.Dom c) : ℝ) := by
    rw [htC]; apply one_div_lt_one_div_of_lt hnC; linarith
  have hpos : ∀ s t : ℝ, (s = 0 ∨ s = sA) → (t = 0 ∨ t = tC) →
      ∀ v o, 0 < bumpFam a c x₀ x₁ z₀ z₁ s t v o := by
    intro s t hs ht v o
    refine bumpFam_pos hac hx hz ?_ ?_ v o
    · rcases hs with rfl | rfl
      · rw [abs_zero]; positivity
      · rw [abs_of_pos hsA_pos]; exact hsA_lt
    · rcases ht with rfl | rfl
      · rw [abs_zero]; positivity
      · rw [abs_of_pos htC_pos]; exact htC_lt
  let M := fun (s t : ℝ) (hs : s = 0 ∨ s = sA) (ht : t = 0 ∨ t = tC) =>
    bumpModel G D a c x₀ x₁ z₀ z₁ s t (fun v o => (hpos s t hs ht v o).le)
  have hMpos : ∀ s t hs ht, (M s t hs ht).IsPositive := fun s t hs ht =>
    prodModel_isPositive (hpos s t hs ht)
  let M00 := M 0 0 (Or.inl rfl) (Or.inl rfl)
  let M0t := M 0 tC (Or.inl rfl) (Or.inr rfl)
  let Ms0 := M sA 0 (Or.inr rfl) (Or.inl rfl)
  let Mst := M sA tC (Or.inr rfl) (Or.inr rfl)
  let δ : ObsAssign D → ℝ := (M00.Q C₀ - M0t.Q C₀) - (Ms0.Q C₀ - Mst.Q C₀)
  have hδ : δ ∈ linT G D C₀ :=
    Submodule.sub_mem _
      (diff_mem_linT (hMpos 0 tC (Or.inl rfl) (Or.inr rfl)) (hMpos 0 0 (Or.inl rfl) (Or.inl rfl)) C₀)
      (diff_mem_linT (hMpos sA tC (Or.inr rfl) (Or.inr rfl))
        (hMpos sA 0 (Or.inr rfl) (Or.inl rfl)) C₀)
  -- marginals of the product models
  have hmarg : ∀ (W : Finset V), G.IsAncestralIn W C₀ → ∀ s t hs ht o,
      sumOver (C₀ \ W) ((M s t hs ht).Q C₀) o = ∏ v ∈ W, bumpFam a c x₀ x₁ z₀ z₁ s t v o := by
    intro W hW s t hs ht o
    rw [CausalModel.Q_marginal_ancestral _ hW o]
    exact prodModel_Q W o
  have hmδ : ∀ (W : Finset V), G.IsAncestralIn W C₀ → ∀ o, sumOver (C₀ \ W) δ o =
      (∏ v ∈ W, bumpFam a c x₀ x₁ z₀ z₁ 0 0 v o) - (∏ v ∈ W, bumpFam a c x₀ x₁ z₀ z₁ 0 tC v o) -
      ((∏ v ∈ W, bumpFam a c x₀ x₁ z₀ z₁ sA 0 v o) -
        (∏ v ∈ W, bumpFam a c x₀ x₁ z₀ z₁ sA tC v o)) := by
    intro W hW o
    simp only [δ, sumOver_sub]
    rw [hmarg W hW, hmarg W hW, hmarg W hW, hmarg W hW]
    all_goals first | exact Or.inl rfl | exact Or.inr rfl
  refine ⟨δ, hδ, fun o => ?_, fun o => ?_, ?_⟩
  · rw [hmδ {a} (isAncestralIn_single haC ha) o]
    simp only [Finset.prod_singleton, bumpFam_a hac]
    ring
  · rw [hmδ {c} (isAncestralIn_single hcC hc) o]
    simp only [Finset.prod_singleton, bumpFam_c hac]
    ring
  · let o₀ : ObsAssign D := fun v => Classical.choice (D.nonempty v)
    let os : ObsAssign D := Function.update (Function.update o₀ a x₀) c z₀
    refine ⟨os, ?_⟩
    rw [hmδ {a, c} (isAncestralIn_pair haC hcC ha hc) os]
    simp only [Finset.prod_pair hac, bumpFam_a hac, bumpFam_c hac]
    have hba : bump a x₀ x₁ os = 1 := by
      simp [bump, ind', os, Function.update_of_ne hac, hx]
    have hbc : bump c z₀ z₁ os = 1 := by
      simp [bump, ind', os, hz]
    rw [hba, hbc]
    have : sA * tC ≠ 0 := (mul_pos hsA_pos htC_pos).ne'
    intro h; apply this; linarith

/-- **R4 (⇒), root-pair pattern, at every model.**  If `a ≠ c ∈ C₀` have no parent inside `C₀`,
no common latent, and at least two values each, then `LinRealisable M₁ C₀` fails for **every**
model `M₁` (no genericity needed). -/
theorem not_extRealisable_of_rootPair (hac : a ≠ c) (haC : a ∈ C₀) (hcC : c ∈ C₀)
    (ha : ∀ w ∈ C₀, ¬ G.dir w a) (hc : ∀ w ∈ C₀, ¬ G.dir w c)
    (hnc : ∀ u, ¬ (G.uHasChild u a ∧ G.uHasChild u c))
    (hda : 2 ≤ Fintype.card (D.Dom a)) (hdc : 2 ≤ Fintype.card (D.Dom c))
    (M₁ : CausalModel G D) : ¬ LinRealisable M₁ C₀ := by
  intro hlin
  obtain ⟨δ, hδ, hma, hmc, o, hne⟩ := rootPair_direction hac haC hcC ha hc hda hdc
  obtain ⟨ε, hε, R, _, hRQ⟩ := hlin δ hδ
  have hM' : (surgery M₁ C₀ R).Q C₀ = fun o => M₁.Q C₀ o + ε * δ o := by
    funext o; rw [surgery_Q_block, hRQ]
  have h1 := rootPair_identity hac haC hcC ha hc hnc (surgery M₁ C₀ R) o
  have h2 := rootPair_identity hac haC hcC ha hc hnc M₁ o
  rw [hM', sumOver_add_smul, sumOver_add_smul, sumOver_add_smul, hma, hmc, mul_zero, add_zero,
    add_zero, ← h2] at h1
  have : ε * sumOver (C₀ \ {a, c}) δ o = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact hε h
  · exact hne h

/-- **No internal directed edges: not a clique ⟹ failure everywhere.**  For a block `C₀` with no
directed edge inside it, any two vertices without a common latent form a root pair. -/
theorem not_linRealisable_of_not_clique (hdir : ∀ v ∈ C₀, ∀ w ∈ C₀, ¬ G.dir v w)
    (hac : a ≠ c) (haC : a ∈ C₀) (hcC : c ∈ C₀)
    (hnc : ∀ u, ¬ (G.uHasChild u a ∧ G.uHasChild u c))
    (hda : 2 ≤ Fintype.card (D.Dom a)) (hdc : 2 ≤ Fintype.card (D.Dom c))
    (M₁ : CausalModel G D) : ¬ LinRealisable M₁ C₀ :=
  not_extRealisable_of_rootPair hac haC hcC (fun w hw => hdir w hw a haC)
    (fun w hw => hdir w hw c hcC) hnc hda hdc M₁

/-! ### The ancestral-split pattern (generalises root pairs; covers ratio / conditional-independence
violations) -/

/-- A latent-free model whose mechanism `f v` reads `v` and its observed parents. -/
noncomputable def kernModel (G : SemiMarkovianGraph V U) (D : ObsDomain V)
    (f : V → ObsAssign D → ℝ)
    (hloc : ∀ v (o₁ o₂ : ObsAssign D), o₁ v = o₂ v → (∀ w, G.dir w v → o₁ w = o₂ w) →
      f v o₁ = f v o₂)
    (h0 : ∀ v o, 0 ≤ f v o) (h1 : ∀ v o, ∑ x : D.Dom v, f v (Function.update o v x) = 1) :
    CausalModel G D where
  DomU := fun _ => Unit
  finU := fun _ => inferInstance
  decU := fun _ => inferInstance
  nonemptyU := fun _ => inferInstance
  pU := fun _ _ => 1
  pU_nonneg := fun _ _ => zero_le_one
  pU_sum_one := fun _ => by simp
  pV := fun v o _ => f v o
  pV_nonneg := fun v o _ => h0 v o
  pV_local := fun v o₁ o₂ _ _ hv hp _ => hloc v o₁ o₂ hv hp
  pV_sum_one := fun v o _ => h1 v o

lemma kernModel_Q {f : V → ObsAssign D → ℝ} {hloc h0 h1} (S : Finset V) (o : ObsAssign D) :
    (kernModel G D f hloc h0 h1).Q S o = ∏ v ∈ S, f v o := by
  show ∑ lat : (U → Unit), (∏ v ∈ S, f v o) * ∏ _u : U, (1 : ℝ) = _
  rw [Fintype.sum_unique]
  simp

lemma kernModel_isPositive {f : V → ObsAssign D → ℝ} {hloc h0 h1} (hf : ∀ v o, 0 < f v o) :
    (kernModel G D f hloc h0 h1).IsPositive := by
  intro o
  unfold CausalModel.Pobs
  rw [kernModel_Q]
  exact Finset.prod_pos (fun v _ => hf v o)

/-- The split family: uniform, plus `s · g · bump` at `v₀` (with `g` reading only `pa v₀`) and
`t · bump` at `c`. -/
noncomputable def splitFam (v₀ c : V) (x₀ x₁ : D.Dom v₀) (z₀ z₁ : D.Dom c) (g : ObsAssign D → ℝ)
    (s t : ℝ) : V → ObsAssign D → ℝ :=
  fun v o => 1 / (Fintype.card (D.Dom v) : ℝ) +
    (if v = v₀ then s * (g o * bump v₀ x₀ x₁ o) else 0) + (if v = c then t * bump c z₀ z₁ o else 0)

section SplitFam

variable {v₀ c : V} {x₀ x₁ : D.Dom v₀} {z₀ z₁ : D.Dom c} {g : ObsAssign D → ℝ} {s t : ℝ}

lemma splitFam_local (hg : ∀ o₁ o₂ : ObsAssign D, (∀ w, G.dir w v₀ → o₁ w = o₂ w) → g o₁ = g o₂)
    (v : V) (o₁ o₂ : ObsAssign D) (h : o₁ v = o₂ v) (hp : ∀ w, G.dir w v → o₁ w = o₂ w) :
    splitFam v₀ c x₀ x₁ z₀ z₁ g s t v o₁ = splitFam v₀ c x₀ x₁ z₀ z₁ g s t v o₂ := by
  have hc' : v = c → o₁ c = o₂ c := fun e => by subst e; exact h
  have h0 : v = v₀ → o₁ v₀ = o₂ v₀ := fun e => by subst e; exact h
  have hg' : v = v₀ → g o₁ = g o₂ := fun e => hg o₁ o₂ (fun w hw => hp w (by subst e; exact hw))
  unfold splitFam bump
  by_cases h1 : v = v₀ <;> by_cases h2 : v = c
  · rw [if_pos h1, if_pos h2, if_pos h1, if_pos h2, hg' h1, h0 h1, hc' h2]
  · rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2, hg' h1, h0 h1]
  · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, hc' h2]
  · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]

lemma splitFam_sum (hg : ∀ o₁ o₂ : ObsAssign D, (∀ w, G.dir w v₀ → o₁ w = o₂ w) → g o₁ = g o₂)
    (v : V) (o : ObsAssign D) :
    ∑ x : D.Dom v, splitFam v₀ c x₀ x₁ z₀ z₁ g s t v (Function.update o v x) = 1 := by
  unfold splitFam
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hcard : (0 : ℝ) < Fintype.card (D.Dom v) := by exact_mod_cast Fintype.card_pos
  have h1 : ∑ _x : D.Dom v, 1 / (Fintype.card (D.Dom v) : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
  have h2 : ∑ x : D.Dom v, (if v = v₀ then s * (g (Function.update o v x) *
      bump v₀ x₀ x₁ (Function.update o v x)) else 0) = 0 := by
    by_cases hv : v = v₀
    · subst hv
      have hgu : ∀ x, g (Function.update o v x) = g o := fun x =>
        hg _ _ (fun w hw => Function.update_of_ne
          (fun h => not_dir_self G v (by rw [h] at hw; exact hw)) x o)
      simp only [ite_true, hgu, ← Finset.mul_sum, sum_bump, mul_zero]
    · simp [hv]
  have h3 : ∑ x : D.Dom v, (if v = c then t * bump c z₀ z₁ (Function.update o v x) else 0) = 0 := by
    by_cases hvc : v = c
    · subst hvc; simp only [ite_true, ← Finset.mul_sum, sum_bump, mul_zero]
    · simp [hvc]
  rw [h1, h2, h3]; ring

lemma splitFam_pos (hv₀c : v₀ ≠ c) (hx : x₀ ≠ x₁) (hz : z₀ ≠ z₁)
    (hg0 : ∀ o, 0 ≤ g o) (hg1 : ∀ o, g o ≤ 1)
    (hs : |s| < 1 / (Fintype.card (D.Dom v₀) : ℝ)) (ht : |t| < 1 / (Fintype.card (D.Dom c) : ℝ))
    (v : V) (o : ObsAssign D) : 0 < splitFam v₀ c x₀ x₁ z₀ z₁ g s t v o := by
  unfold splitFam
  have hcard : (0 : ℝ) < Fintype.card (D.Dom v) := by exact_mod_cast Fintype.card_pos
  by_cases hv : v = v₀
  · subst hv
    simp only [ite_true, hv₀c, ite_false, add_zero]
    have hb := abs_bump_le hx o
    have hgb : |g o * bump v x₀ x₁ o| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (hg0 o)]
      calc g o * |bump v x₀ x₁ o| ≤ 1 * 1 :=
            mul_le_mul (hg1 o) hb (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have : |s * (g o * bump v x₀ x₁ o)| ≤ |s| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hgb
    have := neg_abs_le (s * (g o * bump v x₀ x₁ o))
    linarith
  · by_cases hvc : v = c
    · subst hvc
      simp only [hv, ite_false, ite_true, add_zero, zero_add]
      have hb := abs_bump_le hz o
      have : |t * bump v z₀ z₁ o| ≤ |t| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hb
      have := neg_abs_le (t * bump v z₀ z₁ o)
      linarith
    · simp only [hv, hvc, ite_false, add_zero]
      positivity

end SplitFam

/-- **R4 (⇒), ancestral-split pattern, at every positive model.**  Data:
* `A` and `A₁ ⊆ A` ancestral in `G[C₀]`, no latent between `A₁` and `A₂ = A \ A₁`;
* `v₀ ∈ A₁` with two values, a weight `g ∈ [0,1]` reading only `pa v₀`, and `c ∈ A₂` with two
  values;
* two assignments `o, o'` agreeing on `A₂ ∪ pa(A₂)`, with `g·bump_{v₀} = 1` at `o`, `≤ 0` at `o'`,
  and `o c = z₀`.

Every model satisfies `Q[A](o) Q[A₁](o') = Q[A](o') Q[A₁](o)` (the `A₂`-factor of
`Q[A] = Q[A₁] Q[A₂]` is local in `A₂ ∪ pa A₂`), with `Q[A]`, `Q[A₁]` linear marginals of `Q[C₀]`,
and a `linT` direction built from four positive product models breaks it to first order. -/
theorem not_linRealisable_of_splitE {C₀ A A₁ E : Finset V} (hA : G.IsAncestralIn A C₀)
    (hA₁ : G.IsAncestralIn A₁ C₀) (hsub : A₁ ⊆ A) (hE₂ : A \ A₁ ⊆ E) (hEA : E ⊆ A)
    (hnc : ∀ u : U, ¬ ((∃ x ∈ A \ E, G.uHasChild u x) ∧ (∃ y ∈ E, G.uHasChild u y)))
    {v₀ c : V} (hv₀ : v₀ ∈ A₁) (hc : c ∈ A \ A₁) {x₀ x₁ : D.Dom v₀} (hx : x₀ ≠ x₁)
    {z₀ z₁ : D.Dom c} (hz : z₀ ≠ z₁) (g : ObsAssign D → ℝ)
    (hgl : ∀ o₁ o₂ : ObsAssign D, (∀ w, G.dir w v₀ → o₁ w = o₂ w) → g o₁ = g o₂)
    (hg0 : ∀ o, 0 ≤ g o) (hg1 : ∀ o, g o ≤ 1) (o o' : ObsAssign D)
    (hoo : ∀ v ∈ E, o v = o' v ∧ ∀ w, G.dir w v → o w = o' w)
    (hgo : g o * bump v₀ x₀ x₁ o = 1) (hgo' : g o' * bump v₀ x₀ x₁ o' ≤ 0) (hoc : o c = z₀)
    {M₁ : CausalModel G D} (hpos₁ : M₁.IsPositive) : ¬ LinRealisable M₁ C₀ := by
  have hv₀c : v₀ ≠ c := fun h => (Finset.mem_sdiff.mp hc).2 (h ▸ hv₀)
  have hunion : A₁ ∪ (A \ A₁) = A := Finset.union_sdiff_of_subset hsub
  -- the model invariant: `Q[A] = Q[A \ E] Q[E]`, `Q[A₁] = Q[A \ E] Q[E ∩ A₁]`
  have hAE : (A \ E) ∪ E = A := Finset.sdiff_union_of_subset hEA
  have hA₁E : (A \ E) ∪ (E ∩ A₁) = A₁ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro (⟨hxA, hxE⟩ | ⟨_, hx1⟩)
      · by_contra h; exact hxE (hE₂ (Finset.mem_sdiff.mpr ⟨hxA, h⟩))
      · exact hx1
    · intro hx1
      by_cases hxE : x ∈ E
      · exact Or.inr ⟨hxE, hx1⟩
      · exact Or.inl ⟨hsub hx1, hxE⟩
  have hnc' : ∀ u : U, ¬ ((∃ x ∈ A \ E, G.uHasChild u x) ∧ (∃ y ∈ E ∩ A₁, G.uHasChild u y)) :=
    fun u ⟨h1, ⟨y, hy, huy⟩⟩ => hnc u ⟨h1, ⟨y, (Finset.mem_inter.mp hy).1, huy⟩⟩
  have hinv : ∀ M : CausalModel G D,
      sumOver (C₀ \ A) (M.Q C₀) o * sumOver (C₀ \ A₁) (M.Q C₀) o' =
        sumOver (C₀ \ A) (M.Q C₀) o' * sumOver (C₀ \ A₁) (M.Q C₀) o := by
    intro M
    rw [CausalModel.Q_marginal_ancestral M hA, CausalModel.Q_marginal_ancestral M hA,
      CausalModel.Q_marginal_ancestral M hA₁, CausalModel.Q_marginal_ancestral M hA₁]
    conv_lhs => rw [← hAE, ← hA₁E]
    conv_rhs => rw [← hAE, ← hA₁E]
    rw [M.Q_union_of_no_cross_confounder Finset.sdiff_disjoint hnc,
      M.Q_union_of_no_cross_confounder Finset.sdiff_disjoint hnc,
      M.Q_union_of_no_cross_confounder
        (Finset.disjoint_of_subset_right Finset.inter_subset_left Finset.sdiff_disjoint) hnc',
      M.Q_union_of_no_cross_confounder
        (Finset.disjoint_of_subset_right Finset.inter_subset_left Finset.sdiff_disjoint) hnc']
    have h1 : M.Q E o = M.Q E o' :=
      M.Q_depends_on_set_and_pa _ (fun v hv => (hoo v hv).1) (fun v hv => (hoo v hv).2)
    have h2 : M.Q (E ∩ A₁) o = M.Q (E ∩ A₁) o' :=
      M.Q_depends_on_set_and_pa _ (fun v hv => (hoo v (Finset.mem_inter.mp hv).1).1)
        (fun v hv => (hoo v (Finset.mem_inter.mp hv).1).2)
    rw [h1, h2]; ring
  -- the four product models
  have hnA : (0 : ℝ) < Fintype.card (D.Dom v₀) := by exact_mod_cast Fintype.card_pos
  have hnC : (0 : ℝ) < Fintype.card (D.Dom c) := by exact_mod_cast Fintype.card_pos
  set sA : ℝ := 1 / (2 * (Fintype.card (D.Dom v₀) : ℝ)) with hsA
  set tC : ℝ := 1 / (2 * (Fintype.card (D.Dom c) : ℝ)) with htC
  have hsA_pos : 0 < sA := by positivity
  have htC_pos : 0 < tC := by positivity
  have hsA_lt : sA < 1 / (Fintype.card (D.Dom v₀) : ℝ) := by
    rw [hsA]; apply one_div_lt_one_div_of_lt hnA; linarith
  have htC_lt : tC < 1 / (Fintype.card (D.Dom c) : ℝ) := by
    rw [htC]; apply one_div_lt_one_div_of_lt hnC; linarith
  have hpos : ∀ s t : ℝ, (s = 0 ∨ s = sA) → (t = 0 ∨ t = tC) →
      ∀ v o, 0 < splitFam v₀ c x₀ x₁ z₀ z₁ g s t v o := by
    intro s t hs ht v o
    refine splitFam_pos hv₀c hx hz hg0 hg1 ?_ ?_ v o
    · rcases hs with rfl | rfl
      · rw [abs_zero]; positivity
      · rw [abs_of_pos hsA_pos]; exact hsA_lt
    · rcases ht with rfl | rfl
      · rw [abs_zero]; positivity
      · rw [abs_of_pos htC_pos]; exact htC_lt
  let M := fun (s t : ℝ) (hs : s = 0 ∨ s = sA) (ht : t = 0 ∨ t = tC) =>
    kernModel G D (splitFam v₀ c x₀ x₁ z₀ z₁ g s t) (splitFam_local hgl)
      (fun v o => (hpos s t hs ht v o).le) (splitFam_sum hgl)
  have hMpos : ∀ s t hs ht, (M s t hs ht).IsPositive := fun s t hs ht =>
    kernModel_isPositive (hpos s t hs ht)
  let δ : ObsAssign D → ℝ := ((M 0 0 (Or.inl rfl) (Or.inl rfl)).Q C₀ -
      (M 0 tC (Or.inl rfl) (Or.inr rfl)).Q C₀) -
    ((M sA 0 (Or.inr rfl) (Or.inl rfl)).Q C₀ - (M sA tC (Or.inr rfl) (Or.inr rfl)).Q C₀)
  have hδ : δ ∈ linT G D C₀ :=
    Submodule.sub_mem _
      (diff_mem_linT (hMpos 0 tC (Or.inl rfl) (Or.inr rfl)) (hMpos 0 0 (Or.inl rfl) (Or.inl rfl)) C₀)
      (diff_mem_linT (hMpos sA tC (Or.inr rfl) (Or.inr rfl))
        (hMpos sA 0 (Or.inr rfl) (Or.inl rfl)) C₀)
  -- marginals of the product models
  have hmarg : ∀ (W : Finset V), G.IsAncestralIn W C₀ → ∀ s t hs ht p,
      sumOver (C₀ \ W) ((M s t hs ht).Q C₀) p = ∏ v ∈ W, splitFam v₀ c x₀ x₁ z₀ z₁ g s t v p := by
    intro W hW s t hs ht p
    rw [CausalModel.Q_marginal_ancestral _ hW p]
    exact kernModel_Q W p
  -- explicit factor forms
  set K₁ : ℝ := ∏ v ∈ A₁.erase v₀, 1 / (Fintype.card (D.Dom v) : ℝ) with hK₁
  set K₂ : ℝ := ∏ v ∈ (A \ A₁).erase c, 1 / (Fintype.card (D.Dom v) : ℝ) with hK₂
  have hK₁pos : 0 < K₁ := Finset.prod_pos (fun v _ => by
    have : (0 : ℝ) < Fintype.card (D.Dom v) := by exact_mod_cast Fintype.card_pos
    positivity)
  have hK₂pos : 0 < K₂ := Finset.prod_pos (fun v _ => by
    have : (0 : ℝ) < Fintype.card (D.Dom v) := by exact_mod_cast Fintype.card_pos
    positivity)
  have hP : ∀ s t p, ∏ v ∈ A₁, splitFam v₀ c x₀ x₁ z₀ z₁ g s t v p =
      K₁ * (1 / (Fintype.card (D.Dom v₀) : ℝ) + s * (g p * bump v₀ x₀ x₁ p)) := by
    intro s t p
    rw [← Finset.mul_prod_erase A₁ _ hv₀, mul_comm]
    congr 1
    · apply Finset.prod_congr rfl; intro v hv
      have h1 : v ≠ v₀ := (Finset.mem_erase.mp hv).1
      have h2 : v ≠ c := fun h => (Finset.mem_sdiff.mp hc).2 (h ▸ (Finset.mem_erase.mp hv).2)
      simp [splitFam, h1, h2]
    · simp [splitFam, hv₀c]
  have hR : ∀ s t p, ∏ v ∈ A \ A₁, splitFam v₀ c x₀ x₁ z₀ z₁ g s t v p =
      K₂ * (1 / (Fintype.card (D.Dom c) : ℝ) + t * bump c z₀ z₁ p) := by
    intro s t p
    rw [← Finset.mul_prod_erase (A \ A₁) _ hc, mul_comm]
    congr 1
    · apply Finset.prod_congr rfl; intro v hv
      have h2 : v ≠ c := (Finset.mem_erase.mp hv).1
      have h1 : v ≠ v₀ := fun h => (Finset.mem_sdiff.mp (Finset.mem_erase.mp hv).2).2 (h ▸ hv₀)
      simp [splitFam, h1, h2]
    · simp [splitFam, hv₀c.symm]
  have hPA : ∀ s t p, ∏ v ∈ A, splitFam v₀ c x₀ x₁ z₀ z₁ g s t v p =
      (∏ v ∈ A₁, splitFam v₀ c x₀ x₁ z₀ z₁ g s t v p) *
        ∏ v ∈ A \ A₁, splitFam v₀ c x₀ x₁ z₀ z₁ g s t v p := by
    intro s t p
    rw [← Finset.prod_union Finset.disjoint_sdiff, hunion]
  have hm₁δ : ∀ p, sumOver (C₀ \ A₁) δ p = 0 := by
    intro p
    simp only [δ, sumOver_sub]
    rw [hmarg A₁ hA₁, hmarg A₁ hA₁, hmarg A₁ hA₁, hmarg A₁ hA₁]
    all_goals try (first | exact Or.inl rfl | exact Or.inr rfl)
    simp only [hP]; ring
  have hmAδ : ∀ p, sumOver (C₀ \ A) δ p =
      sA * tC * K₁ * K₂ * (g p * bump v₀ x₀ x₁ p) * bump c z₀ z₁ p := by
    intro p
    simp only [δ, sumOver_sub]
    rw [hmarg A hA, hmarg A hA, hmarg A hA, hmarg A hA]
    all_goals try (first | exact Or.inl rfl | exact Or.inr rfl)
    simp only [hPA, hP, hR]; ring
  -- the contradiction
  intro hlin
  obtain ⟨ε, hε, R, _, hRQ⟩ := hlin δ hδ
  have hM' : (surgery M₁ C₀ R).Q C₀ = fun o => M₁.Q C₀ o + ε * δ o := by
    funext o; rw [surgery_Q_block, hRQ]
  have h1 := hinv (surgery M₁ C₀ R)
  have h2 := hinv M₁
  rw [hM', sumOver_add_smul, sumOver_add_smul, sumOver_add_smul, sumOver_add_smul, hm₁δ, hm₁δ,
    mul_zero, add_zero, add_zero] at h1
  have hbc : bump c z₀ z₁ o = 1 := by simp [bump, ind', hoc, hz]
  have hbc' : bump c z₀ z₁ o' = 1 := by
    have : o' c = z₀ := ((hoo c (hE₂ hc)).1).symm.trans hoc
    simp [bump, ind', this, hz]
  rw [hmAδ, hmAδ, hbc, hbc', hgo] at h1
  have hq1 : 0 < sumOver (C₀ \ A₁) (M₁.Q C₀) o' := by
    rw [CausalModel.Q_marginal_ancestral M₁ hA₁]; exact M₁.Q_pos_of_isPositive hpos₁ _ _
  have hq2 : 0 < sumOver (C₀ \ A₁) (M₁.Q C₀) o := by
    rw [CausalModel.Q_marginal_ancestral M₁ hA₁]; exact M₁.Q_pos_of_isPositive hpos₁ _ _
  have hk : 0 < sA * tC * K₁ * K₂ := by positivity
  set k := sA * tC * K₁ * K₂
  set X := g o' * bump v₀ x₀ x₁ o'
  have key : ε * (k * (sumOver (C₀ \ A₁) (M₁.Q C₀) o' - X * sumOver (C₀ \ A₁) (M₁.Q C₀) o)) = 0 := by
    linear_combination h1 - h2
  have hpos' : 0 < k * (sumOver (C₀ \ A₁) (M₁.Q C₀) o' - X * sumOver (C₀ \ A₁) (M₁.Q C₀) o) := by
    apply mul_pos hk; nlinarith
  rcases mul_eq_zero.mp key with h | h
  · exact hε h
  · exact absurd h hpos'.ne'

/-- The special case `E = A \ A₁` (no latent between `A₁` and `A₂`). -/
theorem not_linRealisable_of_split {C₀ A A₁ : Finset V} (hA : G.IsAncestralIn A C₀)
    (hA₁ : G.IsAncestralIn A₁ C₀) (hsub : A₁ ⊆ A)
    (hnc : ∀ u : U, ¬ ((∃ x ∈ A₁, G.uHasChild u x) ∧ (∃ y ∈ A \ A₁, G.uHasChild u y)))
    {v₀ c : V} (hv₀ : v₀ ∈ A₁) (hc : c ∈ A \ A₁) {x₀ x₁ : D.Dom v₀} (hx : x₀ ≠ x₁)
    {z₀ z₁ : D.Dom c} (hz : z₀ ≠ z₁) (g : ObsAssign D → ℝ)
    (hgl : ∀ o₁ o₂ : ObsAssign D, (∀ w, G.dir w v₀ → o₁ w = o₂ w) → g o₁ = g o₂)
    (hg0 : ∀ o, 0 ≤ g o) (hg1 : ∀ o, g o ≤ 1) (o o' : ObsAssign D)
    (hoo : ∀ v ∈ A \ A₁, o v = o' v ∧ ∀ w, G.dir w v → o w = o' w)
    (hgo : g o * bump v₀ x₀ x₁ o = 1) (hgo' : g o' * bump v₀ x₀ x₁ o' ≤ 0) (hoc : o c = z₀)
    {M₁ : CausalModel G D} (hpos₁ : M₁.IsPositive) : ¬ LinRealisable M₁ C₀ := by
  have hAA : A \ (A \ A₁) = A₁ := Finset.sdiff_sdiff_eq_self hsub
  refine not_linRealisable_of_splitE hA hA₁ hsub (le_refl _) Finset.sdiff_subset
    (fun u ⟨⟨x, hx, hux⟩, h2⟩ => hnc u ⟨⟨x, hAA ▸ hx, hux⟩, h2⟩) hv₀ hc hx hz g hgl hg0 hg1 o o'
    hoo hgo hgo' hoc hpos₁

/-- **R4 (⇒), ancestral split, combinatorial form.**  Let `A ⊇ A₁` be ancestral in `G[C₀]` with no
latent between `A₁` and `A₂ = A \ A₁`, let `c ∈ A₂` have two values, and let `w` be a vertex of
`A₁`, or an observed parent outside `A₁` of some `v₀ ∈ A₁`, that is neither in `A₂` nor a parent
of `A₂` (domains of size `≥ 2`).  Then `LinRealisable` fails at every positive model.  (On all
sampled R4 violations this pattern holds 179 times out of 180: `r4/r4_pattern_coverage.py`.) -/
theorem not_linRealisable_of_ancSplit {C₀ A A₁ : Finset V} (hA : G.IsAncestralIn A C₀)
    (hA₁ : G.IsAncestralIn A₁ C₀) (hsub : A₁ ⊆ A)
    (hnc : ∀ u : U, ¬ ((∃ x ∈ A₁, G.uHasChild u x) ∧ (∃ y ∈ A \ A₁, G.uHasChild u y)))
    {c : V} (hc : c ∈ A \ A₁) (hdc : 2 ≤ Fintype.card (D.Dom c)) {w : V}
    (hw : (w ∈ A₁ ∧ 2 ≤ Fintype.card (D.Dom w)) ∨
      (∃ v₀ ∈ A₁, G.dir w v₀ ∧ w ∉ A₁ ∧ 2 ≤ Fintype.card (D.Dom v₀) ∧ 2 ≤ Fintype.card (D.Dom w)))
    (hwA₂ : w ∉ A \ A₁) (hwpa : ∀ v ∈ A \ A₁, ¬ G.dir w v)
    {M₁ : CausalModel G D} (hpos₁ : M₁.IsPositive) : ¬ LinRealisable M₁ C₀ := by
  obtain ⟨z₀, z₁, hz⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card (D.Dom c))
  let base : ObsAssign D := fun v => Classical.choice (D.nonempty v)
  have hcw : c ≠ w := fun h => hwA₂ (h ▸ hc)
  have hagree : ∀ (o : ObsAssign D) (y : D.Dom w), ∀ v ∈ A \ A₁,
      o v = Function.update o w y v ∧ ∀ w', G.dir w' v → o w' = Function.update o w y w' := by
    intro o y v hv
    have hvw : v ≠ w := fun h => hwA₂ (h ▸ hv)
    refine ⟨(Function.update_of_ne hvw y o).symm, fun w' hw' => ?_⟩
    have : w' ≠ w := fun h => hwpa v hv (h ▸ hw')
    exact (Function.update_of_ne this y o).symm
  rcases hw with ⟨hwA₁, hdw⟩ | ⟨v₀, hv₀, hdir, hwA₁, hdv, hdw⟩
  · obtain ⟨x₀, x₁, hx⟩ :=
      Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card (D.Dom w))
    let o : ObsAssign D := Function.update (Function.update base w x₀) c z₀
    have hcwo : o c = z₀ := by simp [o]
    have how : o w = x₀ := by simp [o, Function.update_of_ne hcw.symm]
    refine not_linRealisable_of_split hA hA₁ hsub hnc hwA₁ hc hx hz (fun _ => 1)
      (fun _ _ _ => rfl) (fun _ => zero_le_one) (fun _ => le_refl 1) o (Function.update o w x₁)
      (hagree o x₁) ?_ ?_ hcwo hpos₁
    · simp [bump, ind', how, hx]
    · simp [bump, ind', Ne.symm hx]
  · obtain ⟨x₀, x₁, hx⟩ :=
      Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card (D.Dom v₀))
    obtain ⟨y₀, y₁, hy⟩ :=
      Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card (D.Dom w))
    have hv₀w : v₀ ≠ w := fun h => hwA₁ (h ▸ hv₀)
    have hcv₀ : c ≠ v₀ := fun h => (Finset.mem_sdiff.mp hc).2 (h ▸ hv₀)
    let o : ObsAssign D :=
      Function.update (Function.update (Function.update base w y₀) v₀ x₀) c z₀
    have hcwo : o c = z₀ := by simp [o]
    have how : o w = y₀ := by
      simp [o, Function.update_of_ne hcw.symm, Function.update_of_ne hv₀w.symm]
    have hov : o v₀ = x₀ := by simp [o, Function.update_of_ne hcv₀.symm]
    let g : ObsAssign D → ℝ := fun p => ind' (p w) y₀
    refine not_linRealisable_of_split hA hA₁ hsub hnc hv₀ hc hx hz g
      (fun o₁ o₂ h => by simp only [g]; rw [h w hdir]) (fun p => by simp only [g, ind']; split_ifs <;> norm_num)
      (fun p => by simp only [g, ind']; split_ifs <;> norm_num) o (Function.update o w y₁)
      (hagree o y₁) ?_ ?_ hcwo hpos₁
    · simp [g, bump, ind', how, hov, hx]
    · simp [g, ind', Ne.symm hy]

/-- **R4' (⇒): the general ancestral-split pattern, at every positive model.**  As
`not_linRealisable_of_ancSplit`, but `A₂ = A \ A₁` may share latents with `A₁`: `E ⊇ A₂` is any
part of `A` with no latent to `A \ E` (e.g. the union of the districts of `G[A]` meeting `A₂`), and
`w` must avoid `E ∪ pa(E)`.  The invariant is `Q[A]·Q[A₁]' = Q[A]'·Q[A₁]` (the ratio
`Q[A]/Q[A₁] = Q[E]/Q[E ∩ A₁]` is local in `E ∪ pa E`), a Verma-type equality constraint.  On all
sampled districts this pattern holds exactly when the tangent deficit is positive
(`r4/r4_pattern_coverage.py`, `r4/r4prime_test.py`). -/
theorem not_linRealisable_of_ancSplitE {C₀ A A₁ : Finset V} (hA : G.IsAncestralIn A C₀)
    (hA₁ : G.IsAncestralIn A₁ C₀) (hsub : A₁ ⊆ A)
    {E : Finset V} (hE₂ : A \ A₁ ⊆ E) (hEA : E ⊆ A)
    (hnc : ∀ u : U, ¬ ((∃ x ∈ A \ E, G.uHasChild u x) ∧ (∃ y ∈ E, G.uHasChild u y)))
    {c : V} (hc : c ∈ A \ A₁) (hdc : 2 ≤ Fintype.card (D.Dom c)) {w : V}
    (hw : (w ∈ A₁ ∧ 2 ≤ Fintype.card (D.Dom w)) ∨
      (∃ v₀ ∈ A₁, G.dir w v₀ ∧ w ∉ A₁ ∧ 2 ≤ Fintype.card (D.Dom v₀) ∧ 2 ≤ Fintype.card (D.Dom w)))
    (hwA₂ : w ∉ E) (hwpa : ∀ v ∈ E, ¬ G.dir w v)
    {M₁ : CausalModel G D} (hpos₁ : M₁.IsPositive) : ¬ LinRealisable M₁ C₀ := by
  obtain ⟨z₀, z₁, hz⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card (D.Dom c))
  let base : ObsAssign D := fun v => Classical.choice (D.nonempty v)
  have hcw : c ≠ w := fun h => hwA₂ (h ▸ hE₂ hc)
  have hagree : ∀ (o : ObsAssign D) (y : D.Dom w), ∀ v ∈ E,
      o v = Function.update o w y v ∧ ∀ w', G.dir w' v → o w' = Function.update o w y w' := by
    intro o y v hv
    have hvw : v ≠ w := fun h => hwA₂ (h ▸ hv)
    refine ⟨(Function.update_of_ne hvw y o).symm, fun w' hw' => ?_⟩
    have : w' ≠ w := fun h => hwpa v hv (h ▸ hw')
    exact (Function.update_of_ne this y o).symm
  rcases hw with ⟨hwA₁, hdw⟩ | ⟨v₀, hv₀, hdir, hwA₁, hdv, hdw⟩
  · obtain ⟨x₀, x₁, hx⟩ :=
      Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card (D.Dom w))
    let o : ObsAssign D := Function.update (Function.update base w x₀) c z₀
    have hcwo : o c = z₀ := by simp [o]
    have how : o w = x₀ := by simp [o, Function.update_of_ne hcw.symm]
    refine not_linRealisable_of_splitE hA hA₁ hsub hE₂ hEA hnc hwA₁ hc hx hz (fun _ => 1)
      (fun _ _ _ => rfl) (fun _ => zero_le_one) (fun _ => le_refl 1) o (Function.update o w x₁)
      (hagree o x₁) ?_ ?_ hcwo hpos₁
    · simp [bump, ind', how, hx]
    · simp [bump, ind', Ne.symm hx]
  · obtain ⟨x₀, x₁, hx⟩ :=
      Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card (D.Dom v₀))
    obtain ⟨y₀, y₁, hy⟩ :=
      Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card (D.Dom w))
    have hv₀w : v₀ ≠ w := fun h => hwA₁ (h ▸ hv₀)
    have hcv₀ : c ≠ v₀ := fun h => (Finset.mem_sdiff.mp hc).2 (h ▸ hv₀)
    let o : ObsAssign D :=
      Function.update (Function.update (Function.update base w y₀) v₀ x₀) c z₀
    have hcwo : o c = z₀ := by simp [o]
    have how : o w = y₀ := by
      simp [o, Function.update_of_ne hcw.symm, Function.update_of_ne hv₀w.symm]
    have hov : o v₀ = x₀ := by simp [o, Function.update_of_ne hcv₀.symm]
    let g : ObsAssign D → ℝ := fun p => ind' (p w) y₀
    refine not_linRealisable_of_splitE hA hA₁ hsub hE₂ hEA hnc hv₀ hc hx hz g
      (fun o₁ o₂ h => by simp only [g]; rw [h w hdir]) (fun p => by simp only [g, ind']; split_ifs <;> norm_num)
      (fun p => by simp only [g, ind']; split_ifs <;> norm_num) o (Function.update o w y₁)
      (hagree o y₁) ?_ ?_ hcwo hpos₁
    · simp [g, bump, ind', how, hov, hx]
    · simp [g, ind', Ne.symm hy]

/-! ### The Verma pattern -/

/-- **R4′ (⇒), the Verma pattern, at every positive model.**  Vertices `b, c, d ∈ C₀` with
`b` a root of `G[C₀]`, the only parent of `c` inside `C₀` being `b`, the only parent of `d` inside
`C₀` being `c` (so `{b}`, `{b,c}`, `{b,c,d}` are ancestral and `b ↛ d`), no latent `b–c` or `c–d`,
and an outside vertex `w → c` with `w ↛ d` (e.g. the Verma graph `w → b → c → d`, `w → c`,
`b ↔ d`).  Every positive model satisfies the nested (Verma) constraint
`F(o) = Σ_b Q[{b,c,d}] Q[{b}] / Q[{b,c}] = Q[{d}](o)`, which does not depend on `o w`; all three
c-factors are linear marginals of `Q[C₀]`.  A `linT` direction from four positive latent-free
models (bumping `c`'s kernel at one value of `w`, and `d`'s kernel) changes `F` exactly affinely
in `ε`, at one value of `w` only.  So `LinRealisable` fails. -/
theorem not_linRealisable_of_verma {C₀ : Finset V} {vb vc vd w : V}
    (hbC : vb ∈ C₀) (hcC : vc ∈ C₀) (hdC : vd ∈ C₀) (hbc : vb ≠ vc) (hbd : vb ≠ vd)
    (hcd : vc ≠ vd) (hb : ∀ x ∈ C₀, ¬ G.dir x vb) (hc : ∀ x ∈ C₀, G.dir x vc → x = vb)
    (hd : ∀ x ∈ C₀, G.dir x vd → x = vc)
    (hlbc : ∀ u, ¬ (G.uHasChild u vb ∧ G.uHasChild u vc))
    (hlcd : ∀ u, ¬ (G.uHasChild u vc ∧ G.uHasChild u vd))
    (hwc : G.dir w vc) (hwd : ¬ G.dir w vd) (hwC : w ∉ C₀)
    (hdw : 2 ≤ Fintype.card (D.Dom w)) (hdc : 2 ≤ Fintype.card (D.Dom vc))
    (hdd : 2 ≤ Fintype.card (D.Dom vd))
    {M₁ : CausalModel G D} (hpos₁ : M₁.IsPositive) : ¬ LinRealisable M₁ C₀ := by
  have hwb : w ≠ vb := fun h => hwC (h ▸ hbC)
  have hwcv : w ≠ vc := fun h => hwC (h ▸ hcC)
  have hwdv : w ≠ vd := fun h => hwC (h ▸ hdC)
  -- ancestral sets
  have hAb : G.IsAncestralIn {vb} C₀ := isAncestralIn_single hbC hb
  have hAbc : G.IsAncestralIn {vb, vc} C₀ := by
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hbC
      · rw [Finset.mem_singleton.mp hx]; exact hcC
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact absurd hxy (hb x hx)
      · rw [Finset.mem_singleton.mp hy] at hxy
        rw [hc x hx hxy]; simp
  have hAbcd : G.IsAncestralIn {vb, vc, vd} C₀ := by
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hbC
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hcC
      · rw [Finset.mem_singleton.mp hx]; exact hdC
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact absurd hxy (hb x hx)
      rcases Finset.mem_insert.mp hy with rfl | hy
      · rw [hc x hx hxy]; simp
      · rw [Finset.mem_singleton.mp hy] at hxy
        rw [hd x hx hxy]; simp
  -- the Verma functional
  let F : (ObsAssign D → ℝ) → ObsAssign D → ℝ := fun H o => ∑ x : D.Dom vb,
    sumOver (C₀ \ {vb, vc, vd}) H (Function.update o vb x) *
      sumOver (C₀ \ {vb}) H (Function.update o vb x) /
      sumOver (C₀ \ {vb, vc}) H (Function.update o vb x)
  have hsplitA : ({vb, vc, vd} : Finset V) = {vb, vd} ∪ {vc} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]; tauto
  have hsplitB : ({vb, vc} : Finset V) = {vb} ∪ {vc} := Finset.insert_eq vb {vc}
  have hncA : ∀ u : U, ¬ ((∃ x ∈ ({vb, vd} : Finset V), G.uHasChild u x) ∧
      (∃ y ∈ ({vc} : Finset V), G.uHasChild u y)) := by
    rintro u ⟨⟨x, hx, hux⟩, ⟨y, hy, huy⟩⟩
    rw [Finset.mem_singleton.mp hy] at huy
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hlbc u ⟨hux, huy⟩
    · rw [Finset.mem_singleton.mp hx] at hux; exact hlcd u ⟨huy, hux⟩
  have hncB : ∀ u : U, ¬ ((∃ x ∈ ({vb} : Finset V), G.uHasChild u x) ∧
      (∃ y ∈ ({vc} : Finset V), G.uHasChild u y)) := by
    rintro u ⟨⟨x, hx, hux⟩, ⟨y, hy, huy⟩⟩
    rw [Finset.mem_singleton.mp hx] at hux; rw [Finset.mem_singleton.mp hy] at huy
    exact hlbc u ⟨hux, huy⟩
  have hdisjA : Disjoint ({vb, vd} : Finset V) {vc} := by
    rw [Finset.disjoint_singleton_right]; simp [hbc.symm, hcd]
  have hdisjB : Disjoint ({vb} : Finset V) {vc} := Finset.disjoint_singleton.mpr hbc
  have he : ({vb, vd} : Finset V).erase vb = {vd} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact absurd h2 h1
      · exact h2
    · rintro rfl; exact ⟨hbd.symm, Or.inr rfl⟩
  have hsink : ∀ c' ∈ ({vb, vd} : Finset V), ¬ G.dir vb c' := by
    intro c' hc'
    rcases Finset.mem_insert.mp hc' with rfl | hc'
    · exact not_dir_self G _
    · rw [Finset.mem_singleton.mp hc']; intro h; exact hbc (hd vb hbC h)
  -- the invariant for positive models
  have hinv : ∀ M : CausalModel G D, M.IsPositive → ∀ o, F (M.Q C₀) o = M.Q {vd} o := by
    intro M hM o
    simp only [F]
    have hsum := M.sum_Q_sink (Finset.mem_insert_self _ _) hsink o
    rw [he] at hsum
    rw [← hsum]
    apply Finset.sum_congr rfl; intro x _
    rw [CausalModel.Q_marginal_ancestral M hAbcd, CausalModel.Q_marginal_ancestral M hAb,
      CausalModel.Q_marginal_ancestral M hAbc, hsplitA, hsplitB,
      M.Q_union_of_no_cross_confounder hdisjA hncA, M.Q_union_of_no_cross_confounder hdisjB hncB]
    have h1 := M.Q_pos_of_isPositive hM {vb} (Function.update o vb x)
    have h2 := M.Q_pos_of_isPositive hM {vc} (Function.update o vb x)
    field_simp
  have hFw : ∀ M : CausalModel G D, M.IsPositive → ∀ (o : ObsAssign D) (y : D.Dom w),
      F (M.Q C₀) o = F (M.Q C₀) (Function.update o w y) := by
    intro M hM o y
    rw [hinv M hM, hinv M hM]
    apply Q_single_local M vd (Function.update_of_ne hwdv.symm y o).symm
    intro x hx
    have : x ≠ w := fun h => hwd (h ▸ hx)
    exact (Function.update_of_ne this y o).symm
  -- the direction
  obtain ⟨x₀, x₁, hx⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card (D.Dom vc))
  obtain ⟨z₀, z₁, hz⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card (D.Dom vd))
  obtain ⟨y₀, y₁, hy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card (D.Dom w))
  let g : ObsAssign D → ℝ := fun p => ind' (p w) y₀
  have hgl : ∀ o₁ o₂ : ObsAssign D, (∀ x, G.dir x vc → o₁ x = o₂ x) → g o₁ = g o₂ :=
    fun o₁ o₂ h => by simp only [g]; rw [h w hwc]
  have hg0 : ∀ o, 0 ≤ g o := fun p => by simp only [g, ind']; split_ifs <;> norm_num
  have hg1 : ∀ o, g o ≤ 1 := fun p => by simp only [g, ind']; split_ifs <;> norm_num
  have hnA : (0 : ℝ) < Fintype.card (D.Dom vc) := by exact_mod_cast Fintype.card_pos
  have hnC : (0 : ℝ) < Fintype.card (D.Dom vd) := by exact_mod_cast Fintype.card_pos
  have hnB : (0 : ℝ) < Fintype.card (D.Dom vb) := by exact_mod_cast Fintype.card_pos
  set sA : ℝ := 1 / (2 * (Fintype.card (D.Dom vc) : ℝ)) with hsA
  set tC : ℝ := 1 / (2 * (Fintype.card (D.Dom vd) : ℝ)) with htC
  have hsA_pos : 0 < sA := by positivity
  have htC_pos : 0 < tC := by positivity
  have hsA_lt : sA < 1 / (Fintype.card (D.Dom vc) : ℝ) := by
    rw [hsA]; apply one_div_lt_one_div_of_lt hnA; linarith
  have htC_lt : tC < 1 / (Fintype.card (D.Dom vd) : ℝ) := by
    rw [htC]; apply one_div_lt_one_div_of_lt hnC; linarith
  have hpos : ∀ s t : ℝ, (s = 0 ∨ s = sA) → (t = 0 ∨ t = tC) →
      ∀ v o, 0 < splitFam vc vd x₀ x₁ z₀ z₁ g s t v o := by
    intro s t hs ht v o
    refine splitFam_pos hcd hx hz hg0 hg1 ?_ ?_ v o
    · rcases hs with rfl | rfl
      · rw [abs_zero]; positivity
      · rw [abs_of_pos hsA_pos]; exact hsA_lt
    · rcases ht with rfl | rfl
      · rw [abs_zero]; positivity
      · rw [abs_of_pos htC_pos]; exact htC_lt
  let M := fun (s t : ℝ) (hs : s = 0 ∨ s = sA) (ht : t = 0 ∨ t = tC) =>
    kernModel G D (splitFam vc vd x₀ x₁ z₀ z₁ g s t) (splitFam_local hgl)
      (fun v o => (hpos s t hs ht v o).le) (splitFam_sum hgl)
  have hMpos : ∀ s t hs ht, (M s t hs ht).IsPositive := fun s t hs ht =>
    kernModel_isPositive (hpos s t hs ht)
  let δ : ObsAssign D → ℝ := ((M 0 0 (Or.inl rfl) (Or.inl rfl)).Q C₀ -
      (M 0 tC (Or.inl rfl) (Or.inr rfl)).Q C₀) -
    ((M sA 0 (Or.inr rfl) (Or.inl rfl)).Q C₀ - (M sA tC (Or.inr rfl) (Or.inr rfl)).Q C₀)
  have hδ : δ ∈ linT G D C₀ :=
    Submodule.sub_mem _
      (diff_mem_linT (hMpos 0 tC (Or.inl rfl) (Or.inr rfl)) (hMpos 0 0 (Or.inl rfl) (Or.inl rfl)) C₀)
      (diff_mem_linT (hMpos sA tC (Or.inr rfl) (Or.inr rfl))
        (hMpos sA 0 (Or.inr rfl) (Or.inl rfl)) C₀)
  have hmarg : ∀ (W : Finset V), G.IsAncestralIn W C₀ → ∀ s t hs ht p,
      sumOver (C₀ \ W) ((M s t hs ht).Q C₀) p = ∏ v ∈ W, splitFam vc vd x₀ x₁ z₀ z₁ g s t v p := by
    intro W hW s t hs ht p
    rw [CausalModel.Q_marginal_ancestral _ hW p]
    exact kernModel_Q W p
  have fb : ∀ s t p, splitFam vc vd x₀ x₁ z₀ z₁ g s t vb p = 1 / (Fintype.card (D.Dom vb) : ℝ) := by
    intro s t p; simp [splitFam, hbc, hbd]
  have fc : ∀ s t p, splitFam vc vd x₀ x₁ z₀ z₁ g s t vc p =
      1 / (Fintype.card (D.Dom vc) : ℝ) + s * (g p * bump vc x₀ x₁ p) := by
    intro s t p; simp [splitFam, hcd]
  have fd : ∀ s t p, splitFam vc vd x₀ x₁ z₀ z₁ g s t vd p =
      1 / (Fintype.card (D.Dom vd) : ℝ) + t * bump vd z₀ z₁ p := by
    intro s t p; simp [splitFam, hcd.symm]
  have hpb : ∀ s t p, ∏ v ∈ ({vb} : Finset V), splitFam vc vd x₀ x₁ z₀ z₁ g s t v p =
      1 / (Fintype.card (D.Dom vb) : ℝ) := by
    intro s t p; rw [Finset.prod_singleton, fb]
  have hpbc : ∀ s t p, ∏ v ∈ ({vb, vc} : Finset V), splitFam vc vd x₀ x₁ z₀ z₁ g s t v p =
      1 / (Fintype.card (D.Dom vb) : ℝ) *
        (1 / (Fintype.card (D.Dom vc) : ℝ) + s * (g p * bump vc x₀ x₁ p)) := by
    intro s t p; rw [Finset.prod_pair hbc, fb, fc]
  have hpbcd : ∀ s t p, ∏ v ∈ ({vb, vc, vd} : Finset V), splitFam vc vd x₀ x₁ z₀ z₁ g s t v p =
      1 / (Fintype.card (D.Dom vb) : ℝ) *
        ((1 / (Fintype.card (D.Dom vc) : ℝ) + s * (g p * bump vc x₀ x₁ p)) *
          (1 / (Fintype.card (D.Dom vd) : ℝ) + t * bump vd z₀ z₁ p)) := by
    intro s t p
    rw [Finset.prod_insert (by simp [hbc, hbd]), Finset.prod_pair hcd, fb, fc, fd]
  have hmb : ∀ p, sumOver (C₀ \ {vb}) δ p = 0 := by
    intro p; simp only [δ, sumOver_sub]
    rw [hmarg _ hAb, hmarg _ hAb, hmarg _ hAb, hmarg _ hAb]
    all_goals try (first | exact Or.inl rfl | exact Or.inr rfl)
    simp only [hpb]; ring
  have hmbc : ∀ p, sumOver (C₀ \ {vb, vc}) δ p = 0 := by
    intro p; simp only [δ, sumOver_sub]
    rw [hmarg _ hAbc, hmarg _ hAbc, hmarg _ hAbc, hmarg _ hAbc]
    all_goals try (first | exact Or.inl rfl | exact Or.inr rfl)
    simp only [hpbc]; ring
  have hmA : ∀ p, sumOver (C₀ \ {vb, vc, vd}) δ p = 1 / (Fintype.card (D.Dom vb) : ℝ) *
      (sA * tC * (g p * bump vc x₀ x₁ p) * bump vd z₀ z₁ p) := by
    intro p; simp only [δ, sumOver_sub]
    rw [hmarg _ hAbcd, hmarg _ hAbcd, hmarg _ hAbcd, hmarg _ hAbcd]
    all_goals try (first | exact Or.inl rfl | exact Or.inr rfl)
    simp only [hpbcd]; ring
  -- the contradiction
  intro hlin
  obtain ⟨ε, hε, R, hRpos, hRQ⟩ := hlin δ hδ
  have hM'pos := surgery_isPositive hpos₁ R hRpos
  have hM' : (surgery M₁ C₀ R).Q C₀ = fun o => M₁.Q C₀ o + ε * δ o := by
    funext o; rw [surgery_Q_block, hRQ]
  let K : ObsAssign D → ℝ := fun p => ∑ x : D.Dom vb,
    sumOver (C₀ \ {vb, vc, vd}) δ (Function.update p vb x) *
      sumOver (C₀ \ {vb}) (M₁.Q C₀) (Function.update p vb x) /
      sumOver (C₀ \ {vb, vc}) (M₁.Q C₀) (Function.update p vb x)
  have hFaff : ∀ p, F ((surgery M₁ C₀ R).Q C₀) p = F (M₁.Q C₀) p + ε * K p := by
    intro p
    simp only [F, K, hM', sumOver_add_smul, hmb, hmbc, mul_zero, add_zero, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _
    ring
  let o₀ : ObsAssign D := fun v => Classical.choice (D.nonempty v)
  let o : ObsAssign D :=
    Function.update (Function.update (Function.update o₀ w y₀) vc x₀) vd z₀
  have how : o w = y₀ := by simp [o, Function.update_of_ne hwdv, Function.update_of_ne hwcv]
  have hoc : o vc = x₀ := by simp [o, Function.update_of_ne hcd]
  have hod : o vd = z₀ := by simp [o]
  have hK' : K (Function.update o w y₁) = 0 := by
    simp only [K]
    apply Finset.sum_eq_zero; intro x _
    rw [hmA]
    have : g (Function.update (Function.update o w y₁) vb x) = 0 := by
      simp only [g, ind']
      rw [Function.update_of_ne hwb, Function.update_self, if_neg (Ne.symm hy)]
    rw [this]; ring
  have hK : 0 < K o := by
    simp only [K]
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro x _
    rw [hmA]
    have e1 : g (Function.update o vb x) = 1 := by
      simp only [g, ind']; rw [Function.update_of_ne hwb, how, if_pos rfl]
    have e2 : bump vc x₀ x₁ (Function.update o vb x) = 1 := by
      simp only [bump, ind']; rw [Function.update_of_ne hbc.symm, hoc, if_pos rfl, if_neg hx]; ring
    have e3 : bump vd z₀ z₁ (Function.update o vb x) = 1 := by
      simp only [bump, ind']; rw [Function.update_of_ne hbd.symm, hod, if_pos rfl, if_neg hz]; ring
    rw [e1, e2, e3]
    have q1 : 0 < sumOver (C₀ \ {vb}) (M₁.Q C₀) (Function.update o vb x) := by
      rw [CausalModel.Q_marginal_ancestral M₁ hAb]; exact M₁.Q_pos_of_isPositive hpos₁ _ _
    have q2 : 0 < sumOver (C₀ \ {vb, vc}) (M₁.Q C₀) (Function.update o vb x) := by
      rw [CausalModel.Q_marginal_ancestral M₁ hAbc]; exact M₁.Q_pos_of_isPositive hpos₁ _ _
    positivity
  have e1 := hFw _ hM'pos o y₁
  have e2 := hFw M₁ hpos₁ o y₁
  rw [hFaff, hFaff, hK', mul_zero, add_zero, ← e2] at e1
  have : ε * K o = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact hε h
  · exact absurd h hK.ne'

end Necessity

/-! ### Instances: path, star and 4-cycle (each the whole vertex set, a single district) -/

section Instances

/-- The bidirected star with hub `0` and leaves `1, 2, 3` (latent `i` on `{0, i+1}`). -/
def biStar : SemiMarkovianGraph (Fin 4) (Fin 3) where
  dir _ _ := False
  decDir _ _ := inferInstanceAs (Decidable False)
  uChild₁ _ := 0
  uChild₂ u := ⟨u.val + 1, by omega⟩
  uChild_ne u := by fin_cases u <;> decide
  acyclic v h := by
    cases h with
    | single h => exact h
    | tail _ h => exact h

/-- The bidirected 4-cycle `0 ↔ 1 ↔ 2 ↔ 3 ↔ 0` (latent `i` on `{i, i+1 mod 4}`). -/
def biCycle4 : SemiMarkovianGraph (Fin 4) (Fin 4) where
  dir _ _ := False
  decDir _ _ := inferInstanceAs (Decidable False)
  uChild₁ u := u
  uChild₂ u := u + 1
  uChild_ne u := by fin_cases u <;> decide
  acyclic v h := by
    cases h with
    | single h => exact h
    | tail _ h => exact h

/-- **Path `0 ↔ 1 ↔ 2`** (tangent deficit 1): linear realisability fails at every model. -/
theorem biPath_not_linRealisable {D : ObsDomain (Fin 3)}
    (hd0 : 2 ≤ Fintype.card (D.Dom 0)) (hd2 : 2 ≤ Fintype.card (D.Dom 2))
    (M₁ : CausalModel biPath D) : ¬ LinRealisable M₁ Finset.univ :=
  not_linRealisable_of_not_clique (fun _ _ _ _ h => h) (by decide) (Finset.mem_univ _)
    (Finset.mem_univ _)
    (fun u => by fin_cases u <;> simp [biPath, SemiMarkovianGraph.uHasChild]) hd0 hd2 M₁

/-- **Star with hub `0`** (tangent deficit 4): linear realisability fails at every model. -/
theorem biStar_not_linRealisable {D : ObsDomain (Fin 4)}
    (hd1 : 2 ≤ Fintype.card (D.Dom 1)) (hd2 : 2 ≤ Fintype.card (D.Dom 2))
    (M₁ : CausalModel biStar D) : ¬ LinRealisable M₁ Finset.univ :=
  not_linRealisable_of_not_clique (fun _ _ _ _ h => h) (by decide) (Finset.mem_univ _)
    (Finset.mem_univ _)
    (fun u => by fin_cases u <;> simp [biStar, SemiMarkovianGraph.uHasChild] <;> decide)
    hd1 hd2 M₁

/-- **4-cycle** (tangent deficit 2): linear realisability fails at every model. -/
theorem biCycle4_not_linRealisable {D : ObsDomain (Fin 4)}
    (hd0 : 2 ≤ Fintype.card (D.Dom 0)) (hd2 : 2 ≤ Fintype.card (D.Dom 2))
    (M₁ : CausalModel biCycle4 D) : ¬ LinRealisable M₁ Finset.univ :=
  not_linRealisable_of_not_clique (fun _ _ _ _ h => h) (by decide) (Finset.mem_univ _)
    (Finset.mem_univ _)
    (fun u => by fin_cases u <;> simp [biCycle4, SemiMarkovianGraph.uHasChild] <;> decide)
    hd0 hd2 M₁

/-- Every query `Q(X, ∅)` is block-linear in `C₀ = V` (cofactor `Q[∅] = 1`). -/
lemma blockLinear_univ_empty : BlockLinear G Finset.univ ∅ := by
  refine ⟨⟨Finset.inter_subset_left, fun x _ y _ _ => ?_⟩, fun u ⟨_, ⟨w, hw, _⟩⟩ => ?_⟩
  · simp [visPart]
  · have : cofSet (Finset.univ : Finset V) ∅ = ∅ := by ext; simp [cofSet, visPart]
    rw [this] at hw; exact absurd hw (Finset.notMem_empty w)

/-- With `C₀ = V` and `Y = ∅`, the coefficient map of `Q(X, ∅)` is the `X`-marginal. -/
lemma cfCoef_univ_empty (M : CausalModel G D) (X : Finset V) (δ : ObsAssign D → ℝ)
    (obs : ObsAssign D) :
    ∑ o'', cfCoef (M.Q (cofSet Finset.univ ∅)) Finset.univ X ∅ obs o'' * δ o'' =
      sumOver (Finset.univ \ X) δ obs := by
  have hv : visPart (Finset.univ : Finset V) ∅ = Finset.univ := by ext; simp [visPart]
  have hag : ∀ o'' o' : ObsAssign D,
      AgreeOn (Finset.univ \ (Finset.univ \ visPart Finset.univ ∅)) o'' o' ↔ o'' = o' := by
    intro o'' o'
    rw [hv, Finset.sdiff_self, Finset.sdiff_empty]
    constructor
    · intro h; funext v; exact h v (Finset.mem_univ v)
    · rintro rfl v _; rfl
  have hfil : ∀ o' : ObsAssign D, AgreeOn (X ∪ ∅) o' obs ↔
      AgreeOn (Finset.univ \ (Finset.univ \ X)) o' obs := by
    intro o'
    rw [Finset.union_empty, Finset.sdiff_sdiff_eq_self (Finset.subset_univ X)]
  have hc : cofSet (Finset.univ : Finset V) ∅ = ∅ := by ext; simp [cofSet, visPart]
  rw [hc]
  unfold cfCoef sumOver
  simp_rw [hag, M.Q_empty]
  simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr (Finset.filter_congr (fun o' _ => hfil o')) (fun _ _ => rfl)

/-- **The naive iff is false on the bidirected path, even with the canonical `T = linT`.**
On `0 ↔ 1 ↔ 2` with `C₀ = V`, inputs `{P(0), P(2)}` and target `P(0,2)`:
* the queries are block-linear in `V`, and the cofactors `Q[∅] = 1` are input-determined;
* `linT` is sound (`diff_mem_linT`);
* yet at every positive model the conclusion of `pinned_iff_linT` is false: the target is pinned,
  but a `linT` direction killed by both input maps moves it. -/
theorem biPath_linT_iff_false {D : ObsDomain (Fin 3)}
    (hd0 : 2 ≤ Fintype.card (D.Dom 0)) (hd2 : 2 ≤ Fintype.card (D.Dom 2))
    {M₁ : CausalModel biPath D} (hpos₁ : M₁.IsPositive) :
    (∀ p ∈ rootInputs (0 : Fin 3) 2, BlockLinear biPath Finset.univ p.2) ∧
    BlockLinear biPath Finset.univ ∅ ∧
    (∀ p ∈ rootInputs (0 : Fin 3) 2,
      InputDetermined biPath D (rootInputs 0 2) (fun M => M.Q (cofSet Finset.univ p.2))) ∧
    ¬ (PinnedAt biPath D (rootInputs 0 2) {0, 2} ∅ M₁ ↔
      ∀ δ : ObsAssign D → ℝ, δ ∈ linT biPath D Finset.univ →
        (∀ p ∈ rootInputs (0 : Fin 3) 2, ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet Finset.univ p.2))
          Finset.univ p.1 p.2 obs o'' * δ o'' = 0) →
        ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet Finset.univ ∅)) Finset.univ {0, 2} ∅ obs o'' *
          δ o'' = 0) := by
  have hmem : ∀ p ∈ rootInputs (0 : Fin 3) 2, p = ({0}, ∅) ∨ p = ({2}, ∅) := by
    intro p hp
    simp only [rootInputs, Finset.mem_insert, Finset.mem_singleton] at hp
    exact hp
  refine ⟨fun p hp => ?_, blockLinear_univ_empty, fun p hp => ?_, fun hiff => ?_⟩
  · rcases hmem p hp with rfl | rfl <;> exact blockLinear_univ_empty
  · intro M M' _ _ _
    rcases hmem p hp with rfl | rfl <;>
    · funext o
      have : cofSet (Finset.univ : Finset (Fin 3)) ∅ = ∅ := by ext; simp [cofSet, visPart]
      simp only [this, CausalModel.Q_empty]
  · have hpin := (biPath_fibre_iff_fails hd0 hd2 M₁).1
    obtain ⟨δ, hδ, hma, hmc, o, hne⟩ := rootPair_direction (G := biPath) (C₀ := Finset.univ)
      (a := 0) (c := 2) (by decide) (Finset.mem_univ _) (Finset.mem_univ _)
      (fun _ _ h => h) (fun _ _ h => h) hd0 hd2
    have := hiff.mp hpin δ hδ (fun p hp obs => by
      rcases hmem p hp with rfl | rfl
      · rw [cfCoef_univ_empty]; exact hma obs
      · rw [cfCoef_univ_empty]; exact hmc obs) o
    rw [cfCoef_univ_empty] at this
    exact hne this

end Instances

/-! ## Part C: sufficiency for the bidirected triangle (no parents)

The construction (checked in exact rationals by `research/track3/realisability/r4/
triangle_construction.py`).  Latents: `u_ab = α ∈ A` with prior `π_A`; `u_bc = (t, σ_b) ∈ B × Bool`
and `u_ac = (s, σ_a) ∈ A × Bool`, uniform with fair selector bits.  Mechanisms: `a = s` if `σ_a`
else `α`; `b = t` if `σ_b` else `b ~ π(α, ·)/π_A(α)`; `c ~ H(s, t, ·)` if `σ_a ∧ σ_b`, else uniform.
The distribution is the four-term mixture
`¼ [H/(nA nB) + π_B/(nA nC) + π_A/(nB nC) + π/nC]` (`tri_mixture`), and the explicit inverse
(`piA`, `piB`, `piT`, `Ht`) is nonnegative on the ball `|q - 1/N| ≤ 1/(8N)`.  So the realisable
set contains a full-dimensional ball around the uniform point: no implicit-function argument. -/

section TriangleSection

lemma sum_mul_ind' {α : Type} [Fintype α] [DecidableEq α] (y : α) (g : α → ℝ) :
    ∑ x : α, g x * ind' x y = g y := by
  unfold ind'; simp

/-- Integrating a function of three distinct latent coordinates against a product prior. -/
lemma sum_three_coords {E : Type} [Fintype E] [DecidableEq E] {u₁ u₂ u₃ : U}
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃) (ν : U → E → ℝ)
    (hν : ∀ u, ∑ e, ν u e = 1) (F : E → E → E → ℝ) :
    ∑ y : U → E, F (y u₁) (y u₂) (y u₃) * ∏ u : U, ν u (y u) =
      ∑ e₁, ∑ e₂, ∑ e₃, F e₁ e₂ e₃ * (ν u₁ e₁ * ν u₂ e₂ * ν u₃ e₃) := by
  let g : E → E → E → U → E → ℝ := fun e₁ e₂ e₃ u z =>
    (if u = u₁ then ind' z e₁ else 1) * (if u = u₂ then ind' z e₂ else 1) *
      (if u = u₃ then ind' z e₃ else 1) * ν u z
  have hprod : ∀ (y : U → E) e₁ e₂ e₃, ∏ u : U, g e₁ e₂ e₃ u (y u) =
      ind' (y u₁) e₁ * ind' (y u₂) e₂ * ind' (y u₃) e₃ * ∏ u : U, ν u (y u) := by
    intro y e₁ e₂ e₃
    simp only [g, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  have hsumz : ∀ e₁ e₂ e₃ u, ∑ z, g e₁ e₂ e₃ u z =
      (if u = u₁ then ν u₁ e₁ else 1) * (if u = u₂ then ν u₂ e₂ else 1) *
        (if u = u₃ then ν u₃ e₃ else 1) := by
    intro e₁ e₂ e₃ u
    simp only [g]
    by_cases h1 : u = u₁
    · subst h1
      simp only [ite_true, h12, h13, ite_false, mul_one, sum_ind'_mul]
    · by_cases h2 : u = u₂
      · subst h2
        simp only [h1, ite_true, h23, ite_false, one_mul, mul_one, sum_ind'_mul]
      · by_cases h3 : u = u₃
        · subst h3
          simp only [h1, h2, ite_true, ite_false, one_mul, sum_ind'_mul]
        · simp only [h1, h2, h3, ite_false, one_mul, hν u]
  have hy : ∀ y : U → E, F (y u₁) (y u₂) (y u₃) * ∏ u : U, ν u (y u) =
      ∑ e₁, ∑ e₂, ∑ e₃, F e₁ e₂ e₃ * ∏ u : U, g e₁ e₂ e₃ u (y u) := by
    intro y
    simp only [hprod]
    have : ∀ e₁ e₂ e₃, F e₁ e₂ e₃ * (ind' (y u₁) e₁ * ind' (y u₂) e₂ * ind' (y u₃) e₃ *
        ∏ u : U, ν u (y u)) = ind' (y u₁) e₁ * (ind' (y u₂) e₂ * (ind' (y u₃) e₃ *
        (F e₁ e₂ e₃ * ∏ u : U, ν u (y u)))) := fun _ _ _ => by ring
    simp only [this]
    simp only [← Finset.mul_sum]
    unfold ind'
    simp
  simp only [hy]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro e₁ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro e₂ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro e₃ _
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun u z => g e₁ e₂ e₃ u z)]
  simp only [hsumz, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

/-! ### The abstract triangle algebra -/

section TriAlg

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

/-- Domain sizes as reals. -/
noncomputable def nA (A : Type) [Fintype A] : ℝ := Fintype.card A

lemma nA_pos (A : Type) [Fintype A] [Nonempty A] : 0 < nA A := by
  unfold nA; exact_mod_cast Fintype.card_pos

lemma sum_const_inv (A : Type) [Fintype A] [Nonempty A] : ∑ _x : A, 1 / nA A = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have := nA_pos A
  unfold nA at this ⊢
  field_simp

variable (q : A → B → C → ℝ)

noncomputable def qab (x : A) (y : B) : ℝ := ∑ z, q x y z
noncomputable def qa (x : A) : ℝ := ∑ y, qab q x y
noncomputable def qb (y : B) : ℝ := ∑ x, qab q x y
noncomputable def piA (x : A) : ℝ := 2 * qa q x - 1 / nA A
noncomputable def piB (y : B) : ℝ := 2 * qb q y - 1 / nA B
noncomputable def piT (x : A) (y : B) : ℝ :=
  4 * qab q x y - 1 / (nA A * nA B) - piB q y / nA A - piA q x / nA B
noncomputable def Ht (x : A) (y : B) (z : C) : ℝ :=
  4 * nA A * nA B * (q x y z - (qab q x y - 1 / (4 * nA A * nA B)) / nA C)

variable [Nonempty A] [Nonempty B] [Nonempty C]

variable {q}

lemma sum_qa (hsum : ∑ x, ∑ y, ∑ z, q x y z = 1) : ∑ x, qa q x = 1 := hsum

lemma sum_qb (hsum : ∑ x, ∑ y, ∑ z, q x y z = 1) : ∑ y, qb q y = 1 := by
  unfold qb; rw [Finset.sum_comm]; exact hsum

lemma sum_piA (hsum : ∑ x, ∑ y, ∑ z, q x y z = 1) : ∑ x, piA q x = 1 := by
  unfold piA
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_qa hsum, sum_const_inv]; ring

lemma sum_piB (hsum : ∑ x, ∑ y, ∑ z, q x y z = 1) : ∑ y, piB q y = 1 := by
  unfold piB
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_qb hsum, sum_const_inv]; ring

lemma sum_piT_y (hsum : ∑ x, ∑ y, ∑ z, q x y z = 1) (x : A) : ∑ y, piT q x y = piA q x := by
  have hB := sum_const_inv B
  have hpB := sum_piB hsum
  have hA := nA_pos A
  have hBp := nA_pos B
  unfold piT
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.sum_div]
  rw [hpB]
  have : (Fintype.card B : ℝ) = nA B := rfl
  rw [this]
  change 4 * qa q x - _ - _ - _ = _
  unfold piA
  field_simp
  ring

lemma sum_piT_x (hsum : ∑ x, ∑ y, ∑ z, q x y z = 1) (y : B) : ∑ x, piT q x y = piB q y := by
  have hpA := sum_piA hsum
  have hA := nA_pos A
  have hBp := nA_pos B
  unfold piT
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.sum_div]
  rw [hpA]
  have : (Fintype.card A : ℝ) = nA A := rfl
  rw [this]
  change 4 * qb q y - _ - _ - _ = _
  unfold piB
  field_simp
  ring

lemma sum_Ht (x : A) (y : B) : ∑ z, Ht q x y z = 1 := by
  have hA := nA_pos A
  have hBp := nA_pos B
  have hC := nA_pos C
  unfold Ht
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have : (Fintype.card C : ℝ) = nA C := rfl
  rw [this]
  change 4 * nA A * nA B * (qab q x y - _) = _
  field_simp
  ring

/-- The four-term mixture reproduces `q`. -/
lemma tri_mixture (x : A) (y : B) (z : C) :
    (1 / 4) * (Ht q x y z / (nA A * nA B) + piB q y / (nA A * nA C) + piA q x / (nA B * nA C) +
      piT q x y / nA C) = q x y z := by
  have hA := nA_pos A
  have hBp := nA_pos B
  have hC := nA_pos C
  unfold Ht piT
  field_simp
  ring

lemma card_mul_le_sum {ι : Type} [Fintype ι] (f : ι → ℝ) (l u : ℝ) (h : ∀ i, l ≤ f i ∧ f i ≤ u) :
    (Fintype.card ι : ℝ) * l ≤ ∑ i, f i ∧ ∑ i, f i ≤ (Fintype.card ι : ℝ) * u := by
  constructor
  · have := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).1)
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this
  · have := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2)
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this

/-- The ball hypothesis: `|q - 1/N| ≤ 1/(8N)` with `N = nA nB nC`. -/
def TriBall (q : A → B → C → ℝ) : Prop :=
  ∀ x y z, 1 / (nA A * nA B * nA C) - 1 / (8 * (nA A * nA B * nA C)) ≤ q x y z ∧
    q x y z ≤ 1 / (nA A * nA B * nA C) + 1 / (8 * (nA A * nA B * nA C))

variable (hb : TriBall q)
include hb

lemma qab_bounds (x : A) (y : B) :
    nA C * (1 / (nA A * nA B * nA C) - 1 / (8 * (nA A * nA B * nA C))) ≤ qab q x y ∧
    qab q x y ≤ nA C * (1 / (nA A * nA B * nA C) + 1 / (8 * (nA A * nA B * nA C))) :=
  card_mul_le_sum _ _ _ (fun z => hb x y z)

lemma qa_bounds (x : A) :
    nA B * (nA C * (1 / (nA A * nA B * nA C) - 1 / (8 * (nA A * nA B * nA C)))) ≤ qa q x ∧
    qa q x ≤ nA B * (nA C * (1 / (nA A * nA B * nA C) + 1 / (8 * (nA A * nA B * nA C)))) :=
  card_mul_le_sum _ _ _ (fun y => qab_bounds hb x y)

lemma qb_bounds (y : B) :
    nA A * (nA C * (1 / (nA A * nA B * nA C) - 1 / (8 * (nA A * nA B * nA C)))) ≤ qb q y ∧
    qb q y ≤ nA A * (nA C * (1 / (nA A * nA B * nA C) + 1 / (8 * (nA A * nA B * nA C)))) :=
  card_mul_le_sum _ _ _ (fun x => qab_bounds hb x y)

lemma piA_pos (x : A) : 0 < piA q x := by
  have hA := nA_pos A
  have hBp := nA_pos B
  have hC := nA_pos C
  have h := (qa_bounds hb x).1
  have e : nA B * (nA C * (1 / (nA A * nA B * nA C) - 1 / (8 * (nA A * nA B * nA C)))) =
      7 / (8 * nA A) := by field_simp; ring
  rw [e] at h
  unfold piA
  have : 0 < 3 / (4 * nA A) := by positivity
  have e2 : 2 * (7 / (8 * nA A)) - 1 / nA A = 3 / (4 * nA A) := by field_simp; ring
  linarith

lemma piT_nonneg (x : A) (y : B) : 0 ≤ piT q x y := by
  have hA := nA_pos A
  have hBp := nA_pos B
  have hC := nA_pos C
  have h1 := (qab_bounds hb x y).1
  have h2 := (qa_bounds hb x).2
  have h3 := (qb_bounds hb y).2
  have e1 : nA C * (1 / (nA A * nA B * nA C) - 1 / (8 * (nA A * nA B * nA C))) =
      7 / (8 * (nA A * nA B)) := by field_simp; ring
  have e2 : nA B * (nA C * (1 / (nA A * nA B * nA C) + 1 / (8 * (nA A * nA B * nA C)))) =
      9 / (8 * nA A) := by field_simp; ring
  have e3 : nA A * (nA C * (1 / (nA A * nA B * nA C) + 1 / (8 * (nA A * nA B * nA C)))) =
      9 / (8 * nA B) := by field_simp; ring
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
  unfold piT piA piB
  have k1 : (2 * qb q y - 1 / nA B) / nA A ≤ (2 * (9 / (8 * nA B)) - 1 / nA B) / nA A :=
    div_le_div_of_nonneg_right (by linarith) hA.le
  have k2 : (2 * qa q x - 1 / nA A) / nA B ≤ (2 * (9 / (8 * nA A)) - 1 / nA A) / nA B :=
    div_le_div_of_nonneg_right (by linarith) hBp.le
  have e4 : 4 * (7 / (8 * (nA A * nA B))) - 1 / (nA A * nA B) -
      (2 * (9 / (8 * nA B)) - 1 / nA B) / nA A - (2 * (9 / (8 * nA A)) - 1 / nA A) / nA B = 0 := by
    field_simp; ring
  linarith

lemma Ht_nonneg (x : A) (y : B) (z : C) : 0 ≤ Ht q x y z := by
  have hA := nA_pos A
  have hBp := nA_pos B
  have hC := nA_pos C
  have h1 := (hb x y z).1
  have h2 := (qab_bounds hb x y).2
  unfold Ht
  have k : (qab q x y - 1 / (4 * nA A * nA B)) / nA C ≤
      (nA C * (1 / (nA A * nA B * nA C) + 1 / (8 * (nA A * nA B * nA C))) -
        1 / (4 * nA A * nA B)) / nA C :=
    div_le_div_of_nonneg_right (by linarith) hC.le
  have e : 1 / (nA A * nA B * nA C) - 1 / (8 * (nA A * nA B * nA C)) -
      (nA C * (1 / (nA A * nA B * nA C) + 1 / (8 * (nA A * nA B * nA C))) -
        1 / (4 * nA A * nA B)) / nA C = 0 := by field_simp; ring
  have : 0 ≤ q x y z - (qab q x y - 1 / (4 * nA A * nA B)) / nA C := by linarith
  positivity

end TriAlg

/-! ### Collapsing the latent sums -/

section Collapse

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

lemma collapse1 (p : A → ℝ) (y₀ : B) (g : A × B × Bool → ℝ) :
    ∑ e : A × B × Bool, p e.1 * ind' e.2.1 y₀ * ind' e.2.2 false * g e = ∑ x, p x * g (x, y₀, false) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ind']
  simp

lemma collapse2 (x₀ : A) (k : ℝ) (g : A × B × Bool → ℝ) :
    ∑ e : A × B × Bool, ind' e.1 x₀ * k * g e = k * ∑ y, (g (x₀, y, true) + g (x₀, y, false)) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x₀]
  · simp [Fintype.sum_prod_type, Fintype.sum_bool, ind', Finset.mul_sum, mul_add]
  · intro x _ hx; simp [ind', hx]
  · simp

lemma collapse3 (y₀ : B) (k : ℝ) (g : A × B × Bool → ℝ) :
    ∑ e : A × B × Bool, k * ind' e.2.1 y₀ * g e = k * ∑ x, (g (x, y₀, true) + g (x, y₀, false)) := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single y₀]
  · simp [Fintype.sum_bool, ind', mul_add]
  · intro y _ hy; simp [ind', hy]
  · simp

end Collapse

/-! ### The triangle realisation on a graph -/

section TriangleGraph

/-- Hypotheses: a bidirected triangle `a, b, c` with latents `uab, ubc, uac` and no observed parents. -/
structure TriHyp (G : SemiMarkovianGraph V U) (a b c : V) (uab ubc uac : U) : Prop where
  hab : a ≠ b
  hbc : b ≠ c
  hac : a ≠ c
  h12 : uab ≠ ubc
  h13 : uab ≠ uac
  h23 : ubc ≠ uac
  ab_a : G.uHasChild uab a
  ab_b : G.uHasChild uab b
  bc_b : G.uHasChild ubc b
  bc_c : G.uHasChild ubc c
  ac_a : G.uHasChild uac a
  ac_c : G.uHasChild uac c
  pa_a : ∀ w, ¬ G.dir w a
  pa_b : ∀ w, ¬ G.dir w b
  pa_c : ∀ w, ¬ G.dir w c

/-- Set the coordinates `a, b, c` of an assignment. -/
def upd3 (a b c : V) (o : ObsAssign D) (x : D.Dom a) (y : D.Dom b) (z : D.Dom c) : ObsAssign D :=
  Function.update (Function.update (Function.update o a x) b y) c z

variable {a b c : V} {uab ubc uac : U}

lemma upd3_a (h : TriHyp G a b c uab ubc uac) (o : ObsAssign D) x y z :
    upd3 a b c o x y z a = x := by
  simp [upd3, Function.update_of_ne h.hab, Function.update_of_ne h.hac]

lemma upd3_b (h : TriHyp G a b c uab ubc uac) (o : ObsAssign D) x y z :
    upd3 a b c o x y z b = y := by
  simp [upd3, Function.update_of_ne h.hbc]

lemma upd3_c (o : ObsAssign D) x y z : upd3 a b c o x y z c = z := by
  simp [upd3]

/-- Locality in the three coordinates. -/
def Loc3 (a b c : V) (q : ObsAssign D → ℝ) : Prop :=
  ∀ o₁ o₂ : ObsAssign D, o₁ a = o₂ a → o₁ b = o₂ b → o₁ c = o₂ c → q o₁ = q o₂

/-- The triangle realisation of a target `q` (a function of `(o a, o b, o c)` in the ball). -/
noncomputable def triReal (h : TriHyp G a b c uab ubc uac) (q₃ : D.Dom a → D.Dom b → D.Dom c → ℝ)
    (hsum : ∑ x, ∑ y, ∑ z, q₃ x y z = 1) (hb : TriBall q₃) : ExtReal G D {a, b, c} where
  E := D.Dom a × D.Dom b × Bool
  finE := inferInstance
  decE := inferInstance
  neE := inferInstance
  ν := fun u e =>
    if u = uab then piA q₃ e.1 * ind' e.2.1 (Classical.arbitrary (D.Dom b)) * ind' e.2.2 false
    else if u = ubc then ind' e.1 (Classical.arbitrary (D.Dom a)) * (1 / (2 * nA (D.Dom b)))
    else if u = uac then 1 / (2 * nA (D.Dom a)) * ind' e.2.1 (Classical.arbitrary (D.Dom b))
    else ind' e (Classical.arbitrary _)
  ν_nonneg := fun u e => by
    have hA := nA_pos (D.Dom a)
    have hB := nA_pos (D.Dom b)
    have hp := (piA_pos hb e.1).le
    unfold ind'
    split_ifs <;> positivity
  ν_sum := fun u => by
    have hA := nA_pos (D.Dom a)
    have hB := nA_pos (D.Dom b)
    split_ifs
    · have := collapse1 (piA q₃) (Classical.arbitrary (D.Dom b)) (fun _ => (1 : ℝ))
      simp only [mul_one] at this
      rw [this, sum_piA hsum]
    · have := collapse2 (B := D.Dom b) (Classical.arbitrary (D.Dom a)) (1 / (2 * nA (D.Dom b)))
        (fun _ => (1 : ℝ))
      simp only [mul_one] at this
      rw [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      unfold nA; field_simp; ring
    · have := collapse3 (A := D.Dom a) (Classical.arbitrary (D.Dom b)) (1 / (2 * nA (D.Dom a)))
        (fun _ => (1 : ℝ))
      simp only [mul_one] at this
      rw [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      unfold nA; field_simp; ring
    · unfold ind'; simp
  r := fun v o y =>
    if v = a then (if (y uac).2.2 then ind' (o a) (y uac).1 else ind' (o a) (y uab).1)
    else if v = b then (if (y ubc).2.2 then ind' (o b) (y ubc).2.1
      else piT q₃ (y uab).1 (o b) / piA q₃ (y uab).1)
    else if v = c then (if (y uac).2.2 ∧ (y ubc).2.2 then Ht q₃ (y uac).1 (y ubc).2.1 (o c)
      else 1 / nA (D.Dom c))
    else 1
  r_nonneg := fun v o y => by
    have hC := nA_pos (D.Dom c)
    have h1 := piT_nonneg hb (y uab).1 (o b)
    have h2 := piA_pos hb (y uab).1
    have h3 := Ht_nonneg hb (y uac).1 (y ubc).2.1 (o c)
    unfold ind'
    split_ifs <;> first | positivity | exact h3 | exact div_nonneg h1 h2.le
  r_local := fun v hv o₁ o₂ y₁ y₂ h1 _ h3 => by
    have hba : b ≠ a := h.hab.symm
    have hca : c ≠ a := h.hac.symm
    have hcb : c ≠ b := h.hbc.symm
    rcases Finset.mem_insert.mp hv with rfl | hv
    · simp only [ite_true]; rw [h1, h3 uac h.ac_a, h3 uab h.ab_a]
    rcases Finset.mem_insert.mp hv with rfl | hv
    · simp only [hba, ite_false, ite_true]; rw [h1, h3 ubc h.bc_b, h3 uab h.ab_b]
    · obtain rfl := Finset.mem_singleton.mp hv
      simp only [hca, hcb, ite_false, ite_true]; rw [h1, h3 uac h.ac_c, h3 ubc h.bc_c]
  r_sum := fun v hv o y => by
    have hba : b ≠ a := h.hab.symm
    have hca : c ≠ a := h.hac.symm
    have hcb : c ≠ b := h.hbc.symm
    rcases Finset.mem_insert.mp hv with rfl | hv
    · simp only [ite_true, Function.update_self]
      split_ifs <;> exact sum_ind' _
    rcases Finset.mem_insert.mp hv with rfl | hv
    · simp only [hba, ite_false, ite_true, Function.update_self]
      split_ifs
      · exact sum_ind' _
      · rw [← Finset.sum_div, sum_piT_y hsum, div_self (piA_pos hb _).ne']
    · obtain rfl := Finset.mem_singleton.mp hv
      simp only [hca, hcb, ite_false, ite_true, Function.update_self]
      split_ifs
      · exact sum_Ht _ _
      · exact sum_const_inv _

lemma sum_ind'_mul' {α : Type} [Fintype α] [DecidableEq α] (y : α) (g : α → ℝ) :
    ∑ x : α, ind' y x * g x = g y := by
  unfold ind'; simp

theorem triReal_Q (h : TriHyp G a b c uab ubc uac) (q₃ : D.Dom a → D.Dom b → D.Dom c → ℝ)
    (hsum : ∑ x, ∑ y, ∑ z, q₃ x y z = 1) (hb : TriBall q₃) (o : ObsAssign D) :
    (triReal h q₃ hsum hb).Q {a, b, c} o = q₃ (o a) (o b) (o c) := by
  have hba : b ≠ a := h.hab.symm
  have hca : c ≠ a := h.hac.symm
  have hcb : c ≠ b := h.hbc.symm
  let x₀ := Classical.arbitrary (D.Dom a)
  let y₀ := Classical.arbitrary (D.Dom b)
  let kA : ℝ := 1 / (2 * nA (D.Dom a))
  let kB : ℝ := 1 / (2 * nA (D.Dom b))
  let F : D.Dom a × D.Dom b × Bool → D.Dom a × D.Dom b × Bool → D.Dom a × D.Dom b × Bool → ℝ := fun e₁ e₂ e₃ =>
    (if e₃.2.2 then ind' (o a) e₃.1 else ind' (o a) e₁.1) *
    ((if e₂.2.2 then ind' (o b) e₂.2.1 else piT q₃ e₁.1 (o b) / piA q₃ e₁.1) *
     (if e₃.2.2 ∧ e₂.2.2 then Ht q₃ e₃.1 e₂.2.1 (o c) else 1 / nA (D.Dom c)))
  have hprod : ∀ y : U → D.Dom a × D.Dom b × Bool, (∏ v ∈ ({a, b, c} : Finset V), (triReal h q₃ hsum hb).r v o y) =
      F (y uab) (y ubc) (y uac) := by
    intro y
    have ha : a ∉ ({b, c} : Finset V) := by simp [h.hab, h.hac]
    have hb' : b ∉ ({c} : Finset V) := by simp [h.hbc]
    rw [Finset.prod_insert ha, Finset.prod_insert hb', Finset.prod_singleton]
    simp only [triReal, F, ite_true, hba, hca, hcb, ite_false]
  have hν : ∀ e₁ e₂ e₃ : D.Dom a × D.Dom b × Bool, (triReal h q₃ hsum hb).ν uab e₁ * (triReal h q₃ hsum hb).ν ubc e₂ *
      (triReal h q₃ hsum hb).ν uac e₃ =
      (piA q₃ e₁.1 * ind' e₁.2.1 y₀ * ind' e₁.2.2 false) * (ind' e₂.1 x₀ * kB) *
        (kA * ind' e₃.2.1 y₀) := by
    intro e₁ e₂ e₃
    simp only [triReal, ite_true, h.h12.symm, h.h13.symm, h.h23.symm, ite_false]
    rfl
  unfold ExtReal.Q
  show ∑ y : U → D.Dom a × D.Dom b × Bool, (∏ v ∈ ({a, b, c} : Finset V), (triReal h q₃ hsum hb).r v o y) *
    ∏ u : U, (triReal h q₃ hsum hb).ν u (y u) = _
  simp_rw [hprod]
  have hνsum : ∀ u, ∑ e : D.Dom a × D.Dom b × Bool, (triReal h q₃ hsum hb).ν u e = 1 :=
    fun u => (triReal h q₃ hsum hb).ν_sum u
  have h3 := sum_three_coords (E := D.Dom a × D.Dom b × Bool) h.h12 h.h13 h.h23
    (fun u e => (triReal h q₃ hsum hb).ν u e) hνsum F
  refine Eq.trans h3 ?_
  simp_rw [hν]
  have hre : ∀ e₁ e₂ e₃ : D.Dom a × D.Dom b × Bool, F e₁ e₂ e₃ * ((piA q₃ e₁.1 * ind' e₁.2.1 y₀ * ind' e₁.2.2 false) *
      (ind' e₂.1 x₀ * kB) * (kA * ind' e₃.2.1 y₀)) =
      piA q₃ e₁.1 * ind' e₁.2.1 y₀ * ind' e₁.2.2 false *
        (ind' e₂.1 x₀ * kB * (kA * ind' e₃.2.1 y₀ * F e₁ e₂ e₃)) := fun _ _ _ => by ring
  simp_rw [hre, ← Finset.mul_sum]
  rw [collapse1]
  simp_rw [collapse2, collapse3]
  have hnA := nA_pos (D.Dom a)
  have hnB := nA_pos (D.Dom b)
  have hnC := nA_pos (D.Dom c)
  have hcardA : (Fintype.card (D.Dom a) : ℝ) = nA (D.Dom a) := rfl
  have hcardB : (Fintype.card (D.Dom b) : ℝ) = nA (D.Dom b) := rfl
  have hx1 : ∀ x y, ∑ x', (F (x, y₀, false) (x₀, y, true) (x', y₀, true) +
      F (x, y₀, false) (x₀, y, true) (x', y₀, false)) =
      ind' (o b) y * Ht q₃ (o a) y (o c) +
        nA (D.Dom a) * (ind' (o a) x * (ind' (o b) y * (1 / nA (D.Dom c)))) := by
    intro x y
    simp only [F, ite_true, ite_false, Bool.false_eq_true, and_self, and_false, false_and, and_true, true_and]
    rw [Finset.sum_add_distrib, sum_ind'_mul' (o a) (fun x' => ind' (o b) y * Ht q₃ x' y (o c)),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardA]
  have hx2 : ∀ x y, ∑ x', (F (x, y₀, false) (x₀, y, false) (x', y₀, true) +
      F (x, y₀, false) (x₀, y, false) (x', y₀, false)) =
      piT q₃ x (o b) / piA q₃ x * (1 / nA (D.Dom c)) +
        nA (D.Dom a) * (ind' (o a) x * (piT q₃ x (o b) / piA q₃ x * (1 / nA (D.Dom c)))) := by
    intro x y
    simp only [F, ite_true, ite_false, Bool.false_eq_true, and_self, and_false, false_and, and_true, true_and]
    rw [Finset.sum_add_distrib,
      sum_ind'_mul' (o a) (fun _ => piT q₃ x (o b) / piA q₃ x * (1 / nA (D.Dom c))),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardA]
  simp_rw [hx1, hx2]
  have hy : ∀ x, ∑ y, (kA * (ind' (o b) y * Ht q₃ (o a) y (o c) +
        nA (D.Dom a) * (ind' (o a) x * (ind' (o b) y * (1 / nA (D.Dom c))))) +
      kA * (piT q₃ x (o b) / piA q₃ x * (1 / nA (D.Dom c)) +
        nA (D.Dom a) * (ind' (o a) x * (piT q₃ x (o b) / piA q₃ x * (1 / nA (D.Dom c)))))) =
      kA * (Ht q₃ (o a) (o b) (o c) + nA (D.Dom a) * (ind' (o a) x * (1 / nA (D.Dom c)))) +
      nA (D.Dom b) * (kA * (piT q₃ x (o b) / piA q₃ x * (1 / nA (D.Dom c)) +
        nA (D.Dom a) * (ind' (o a) x * (piT q₃ x (o b) / piA q₃ x * (1 / nA (D.Dom c)))))) := by
    intro x
    have : ∀ y, (kA * (ind' (o b) y * Ht q₃ (o a) y (o c) +
        nA (D.Dom a) * (ind' (o a) x * (ind' (o b) y * (1 / nA (D.Dom c))))) +
      kA * (piT q₃ x (o b) / piA q₃ x * (1 / nA (D.Dom c)) +
        nA (D.Dom a) * (ind' (o a) x * (piT q₃ x (o b) / piA q₃ x * (1 / nA (D.Dom c)))))) =
      ind' (o b) y * (kA * (Ht q₃ (o a) y (o c) +
        nA (D.Dom a) * (ind' (o a) x * (1 / nA (D.Dom c))))) +
      kA * (piT q₃ x (o b) / piA q₃ x * (1 / nA (D.Dom c)) +
        nA (D.Dom a) * (ind' (o a) x * (piT q₃ x (o b) / piA q₃ x * (1 / nA (D.Dom c))))) :=
      fun y => by ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, sum_ind'_mul' (o b)
      (fun y => kA * (Ht q₃ (o a) y (o c) + nA (D.Dom a) * (ind' (o a) x * (1 / nA (D.Dom c))))),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardB]
  simp_rw [hy]
  have hxs : ∀ x, piA q₃ x * (kB * (kA * (Ht q₃ (o a) (o b) (o c) +
        nA (D.Dom a) * (ind' (o a) x * (1 / nA (D.Dom c)))) +
      nA (D.Dom b) * (kA * (piT q₃ x (o b) / piA q₃ x * (1 / nA (D.Dom c)) +
        nA (D.Dom a) * (ind' (o a) x * (piT q₃ x (o b) / piA q₃ x * (1 / nA (D.Dom c)))))))) =
      kB * kA * Ht q₃ (o a) (o b) (o c) * piA q₃ x +
      ind' (o a) x * (kB * kA * nA (D.Dom a) / nA (D.Dom c) * piA q₃ x +
        kB * kA * nA (D.Dom b) * nA (D.Dom a) / nA (D.Dom c) * piT q₃ x (o b)) +
      kB * kA * nA (D.Dom b) / nA (D.Dom c) * piT q₃ x (o b) := by
    intro x
    have hp := (piA_pos hb x).ne'
    field_simp
    ring
  simp_rw [hxs]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_piA hsum,
    sum_ind'_mul' (o a) (fun x => kB * kA * nA (D.Dom a) / nA (D.Dom c) * piA q₃ x +
        kB * kA * nA (D.Dom b) * nA (D.Dom a) / nA (D.Dom c) * piT q₃ x (o b)),
    ← Finset.mul_sum, sum_piT_x hsum]
  rw [← tri_mixture (q := q₃) (o a) (o b) (o c)]
  simp only [kA, kB]
  field_simp
  ring

/-- The triangle constraint space: local in `(a, b, c)` with zero total mass. -/
def triSub (a b c : V) : Submodule ℝ (ObsAssign D → ℝ) where
  carrier := {δ | Loc3 a b c δ ∧ ∀ o, ∑ x, ∑ y, ∑ z, δ (upd3 a b c o x y z) = 0}
  add_mem' := by
    rintro δ₁ δ₂ ⟨h1, s1⟩ ⟨h2, s2⟩
    refine ⟨fun o₁ o₂ ha hb hc => ?_, fun o => ?_⟩
    · simp only [Pi.add_apply]; rw [h1 o₁ o₂ ha hb hc, h2 o₁ o₂ ha hb hc]
    · simp only [Pi.add_apply, Finset.sum_add_distrib, s1 o, s2 o, add_zero]
  zero_mem' := ⟨fun _ _ _ _ _ => rfl, fun _ => by simp⟩
  smul_mem' := by
    rintro t δ ⟨h1, s1⟩
    refine ⟨fun o₁ o₂ ha hb hc => ?_, fun o => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; rw [h1 o₁ o₂ ha hb hc]
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, s1 o, mul_zero]

lemma tri_noDir (h : TriHyp G a b c uab ubc uac) (w : V) :
    ∀ v ∈ ({a, b, c} : Finset V), ¬ G.dir w v := by
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact h.pa_a w
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact h.pa_b w
  · rw [Finset.mem_singleton.mp hv]; exact h.pa_c w

lemma tri_Q_loc (h : TriHyp G a b c uab ubc uac) (M : CausalModel G D) :
    Loc3 a b c (M.Q {a, b, c}) := by
  intro o₁ o₂ ha hb hc
  refine M.Q_depends_on_set_and_pa {a, b, c} (fun v hv => ?_)
    (fun v hv w hw => absurd hw (tri_noDir h w v hv))
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact ha
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact hb
  · rw [Finset.mem_singleton.mp hv]; exact hc

lemma tri_Q_sum (h : TriHyp G a b c uab ubc uac) (M : CausalModel G D) (o : ObsAssign D) :
    ∑ x, ∑ y, ∑ z, M.Q {a, b, c} (upd3 a b c o x y z) = 1 := by
  have he : ({a, b, c} : Finset V).erase c = {a, b} := by
    ext v
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2 | h2 | h2⟩
      · exact Or.inl h2
      · exact Or.inr h2
      · exact absurd h2 h1
    · rintro (rfl | rfl)
      · exact ⟨h.hac, Or.inl rfl⟩
      · exact ⟨h.hbc, Or.inr (Or.inl rfl)⟩
  have hc : ∀ x y, ∑ z, M.Q {a, b, c} (upd3 a b c o x y z) =
      M.Q {a, b} (Function.update (Function.update o a x) b y) := by
    intro x y
    unfold upd3
    rw [M.sum_Q_sink (by simp) (fun c' hc' => tri_noDir h c c' hc'), he]
  have hb : ∀ x, ∑ y, M.Q {a, b} (Function.update (Function.update o a x) b y) =
      M.Q {a} (Function.update o a x) := by
    intro x
    rw [M.sum_Q_sink (by simp) (fun c' hc' => tri_noDir h b c' (by
      rcases Finset.mem_insert.mp hc' with rfl | hc'
      · simp
      · rw [Finset.mem_singleton.mp hc']; simp)), pair_erase h.hab]
  simp_rw [hc, hb]
  exact Q_single_sum M a o

/-- Every model's block difference lies in `triSub`. -/
lemma tri_sound (h : TriHyp G a b c uab ubc uac) (M₁ M₂ : CausalModel G D) :
    M₂.Q {a, b, c} - M₁.Q {a, b, c} ∈ triSub (D := D) a b c := by
  refine ⟨fun o₁ o₂ ha hb hc => ?_, fun o => ?_⟩
  · simp only [Pi.sub_apply]; rw [tri_Q_loc h M₁ o₁ o₂ ha hb hc, tri_Q_loc h M₂ o₁ o₂ ha hb hc]
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib, tri_Q_sum h, sub_self]

/-- **Ball realisation.**  Every local, normalised `q` within `1/(8N)` of the uniform value `1/N`
(`N = |a||b||c|`) is the block c-factor of an external triangle realisation. -/
theorem tri_ball_realise (h : TriHyp G a b c uab ubc uac) (q : ObsAssign D → ℝ)
    (hloc : Loc3 a b c q) (hsum : ∀ o, ∑ x, ∑ y, ∑ z, q (upd3 a b c o x y z) = 1)
    (hball : ∀ o, |q o - 1 / (nA (D.Dom a) * nA (D.Dom b) * nA (D.Dom c))| ≤
      1 / (8 * (nA (D.Dom a) * nA (D.Dom b) * nA (D.Dom c)))) :
    ∃ R : ExtReal G D {a, b, c}, ∀ o, R.Q {a, b, c} o = q o := by
  let o₀ : ObsAssign D := fun v => Classical.choice (D.nonempty v)
  let q₃ : D.Dom a → D.Dom b → D.Dom c → ℝ := fun x y z => q (upd3 a b c o₀ x y z)
  have hb3 : TriBall q₃ := fun x y z => by
    have := abs_le.mp (hball (upd3 a b c o₀ x y z))
    constructor <;> linarith [this.1, this.2]
  have hq : ∀ o, q₃ (o a) (o b) (o c) = q o := fun o =>
    hloc _ _ (upd3_a h _ _ _ _) (upd3_b h _ _ _ _) (upd3_c _ _ _ _)
  exact ⟨triReal h q₃ (hsum o₀) hb3, fun o => by rw [triReal_Q, hq]⟩

lemma uniformModel_Q_tri (h : TriHyp G a b c uab ubc uac) (o : ObsAssign D) :
    (uniformModel G D).Q {a, b, c} o = 1 / (nA (D.Dom a) * nA (D.Dom b) * nA (D.Dom c)) := by
  show ∑ lat : (U → Unit), (∏ v ∈ ({a, b, c} : Finset V),
    1 / (Fintype.card (D.Dom v) : ℝ)) * ∏ _u : U, (1 : ℝ) = _
  have ha : a ∉ ({b, c} : Finset V) := by simp [h.hab, h.hac]
  have hb' : b ∉ ({c} : Finset V) := by simp [h.hbc]
  rw [Fintype.sum_unique, Finset.prod_insert ha, Finset.prod_insert hb', Finset.prod_singleton]
  simp only [Finset.prod_const_one, mul_one]
  have := nA_pos (D.Dom a); have := nA_pos (D.Dom b); have := nA_pos (D.Dom c)
  unfold nA at *
  field_simp

/-- **Triangle realisability on a ball.**  At every model whose block is within `1/(16N)` of
uniform, every `triSub` direction is realised. -/
theorem extRealisable_triangle (h : TriHyp G a b c uab ubc uac) (M₁ : CausalModel G D)
    (hM : ∀ o, |M₁.Q {a, b, c} o - 1 / (nA (D.Dom a) * nA (D.Dom b) * nA (D.Dom c))| ≤
      1 / (16 * (nA (D.Dom a) * nA (D.Dom b) * nA (D.Dom c)))) :
    ExtRealisable M₁ {a, b, c} (· ∈ triSub (D := D) a b c) := by
  intro δ ⟨hloc, hsum0⟩
  have hA := nA_pos (D.Dom a); have hB := nA_pos (D.Dom b); have hC := nA_pos (D.Dom c)
  set N := nA (D.Dom a) * nA (D.Dom b) * nA (D.Dom c) with hN
  have hNpos : 0 < N := by positivity
  obtain ⟨ε, hε, hεlt⟩ := exists_pos_mul_abs_lt (fun _ : ObsAssign D => 1 / (16 * N)) δ
    (fun _ => by positivity)
  let q : ObsAssign D → ℝ := fun o => M₁.Q {a, b, c} o + ε * δ o
  have hqloc : Loc3 a b c q := fun o₁ o₂ ha hb hc => by
    show M₁.Q {a, b, c} o₁ + ε * δ o₁ = M₁.Q {a, b, c} o₂ + ε * δ o₂
    rw [tri_Q_loc h M₁ o₁ o₂ ha hb hc, hloc o₁ o₂ ha hb hc]
  have hqsum : ∀ o, ∑ x, ∑ y, ∑ z, q (upd3 a b c o x y z) = 1 := fun o => by
    simp only [q, Finset.sum_add_distrib, ← Finset.mul_sum, hsum0 o, mul_zero, add_zero]
    exact tri_Q_sum h M₁ o
  have hqball : ∀ o, |q o - 1 / N| ≤ 1 / (8 * N) := fun o => by
    have h1 := hM o
    have h2 := hεlt o
    have h3 : |ε * δ o| = ε * |δ o| := by rw [abs_mul, abs_of_pos hε]
    have h4 : 1 / (16 * N) + 1 / (16 * N) = 1 / (8 * N) := by field_simp; ring
    calc |q o - 1 / N| = |(M₁.Q {a, b, c} o - 1 / N) + ε * δ o| := by
          congr 1; simp only [q]; ring
      _ ≤ |M₁.Q {a, b, c} o - 1 / N| + |ε * δ o| := abs_add_le _ _
      _ ≤ 1 / (8 * N) := by rw [h3]; linarith
  obtain ⟨R, hR⟩ := tri_ball_realise h q hqloc hqsum hqball
  refine ⟨ε, hε.ne', R, fun o => ?_, fun o => hR o⟩
  rw [hR o]
  have := abs_le.mp (hqball o)
  have h5 : 0 < 1 / N - 1 / (8 * N) := by
    have : 1 / N - 1 / (8 * N) = 7 / (8 * N) := by field_simp; ring
    rw [this]; positivity
  linarith [this.1]

/-- **R4 (⇐) for the bidirected triangle (no parents).**
* the affine hull of the realisable set is all of `triSub` (local, total mass zero);
* linear realisability holds at the uniform model, and at every positive model whose block is
  within `1/(16N)` of uniform (a nonempty open set of models in block coordinates). -/
theorem triangle_R4 (h : TriHyp G a b c uab ubc uac) :
    linT G D {a, b, c} = triSub a b c ∧ LinRealisable (uniformModel G D) {a, b, c} ∧
    ∀ M₁ : CausalModel G D,
      (∀ o, |M₁.Q {a, b, c} o - 1 / (nA (D.Dom a) * nA (D.Dom b) * nA (D.Dom c))| ≤
        1 / (16 * (nA (D.Dom a) * nA (D.Dom b) * nA (D.Dom c)))) → LinRealisable M₁ {a, b, c} := by
  have hS : ∀ M₁ M₂ : CausalModel G D, M₁.IsPositive → M₂.IsPositive →
      M₂.Q {a, b, c} - M₁.Q {a, b, c} ∈ triSub (D := D) a b c :=
    fun M₁ M₂ _ _ => tri_sound h M₁ M₂
  have hu : ∀ o, |(uniformModel G D).Q {a, b, c} o -
      1 / (nA (D.Dom a) * nA (D.Dom b) * nA (D.Dom c))| ≤
      1 / (16 * (nA (D.Dom a) * nA (D.Dom b) * nA (D.Dom c))) := fun o => by
    rw [uniformModel_Q_tri h, sub_self, abs_zero]
    have := nA_pos (D.Dom a); have := nA_pos (D.Dom b); have := nA_pos (D.Dom c)
    positivity
  have hext := extRealisable_triangle h _ hu
  refine ⟨linT_eq_of_extRealisable _ hS uniformModel_isPositive hext,
    linRealisable_of_le _ hS hext, fun M₁ hM => linRealisable_of_le _ hS
      (extRealisable_triangle h M₁ hM)⟩

variable {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V} in
/-- **Pinning iff for the triangle (no realisability hypothesis left).**  At every positive model
whose block is within `1/(16N)` of uniform, for block-linear queries with input-determined
cofactors, pinning is exactly the kernel condition on `triSub`. -/
theorem pinned_iff_triangle (h : TriHyp G a b c uab ubc uac) {M₁ : CausalModel G D}
    (hpos₁ : M₁.IsPositive)
    (hM : ∀ o, |M₁.Q {a, b, c} o - 1 / (nA (D.Dom a) * nA (D.Dom b) * nA (D.Dom c))| ≤
      1 / (16 * (nA (D.Dom a) * nA (D.Dom b) * nA (D.Dom c))))
    (hBL : ∀ p ∈ 𝒟, BlockLinear G {a, b, c} p.2) (hBLt : BlockLinear G {a, b, c} Y)
    (hcof : ∀ p ∈ 𝒟, InputDetermined G D 𝒟 (fun M => M.Q (cofSet {a, b, c} p.2)))
    (hcofT : InputDetermined G D 𝒟 (fun M => M.Q (cofSet {a, b, c} Y))) :
    PinnedAt G D 𝒟 X Y M₁ ↔ ∀ δ : ObsAssign D → ℝ, δ ∈ triSub a b c →
      (∀ p ∈ 𝒟, ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet {a, b, c} p.2)) {a, b, c} p.1 p.2 obs o'' *
        δ o'' = 0) →
      ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet {a, b, c} Y)) {a, b, c} X Y obs o'' * δ o'' = 0 := by
  have key := pinned_iff_linT (X := X) {a, b, c} hpos₁ hBL hBLt hcof hcofT
    ((triangle_R4 h).2.2 M₁ hM)
  rwa [(triangle_R4 h).1] at key

/-- The bidirected triangle on `Fin 3` (latents `0 : {0,1}`, `1 : {1,2}`, `2 : {0,2}`), no
directed edges. -/
def biTriangle : SemiMarkovianGraph (Fin 3) (Fin 3) where
  dir _ _ := False
  decDir _ _ := inferInstanceAs (Decidable False)
  uChild₁ u := if u = 1 then 1 else 0
  uChild₂ u := if u = 0 then 1 else 2
  uChild_ne u := by fin_cases u <;> decide
  acyclic v h := by
    cases h with
    | single h => exact h
    | tail _ h => exact h

lemma biTriangle_triHyp : TriHyp biTriangle (0 : Fin 3) 1 2 (0 : Fin 3) 1 2 where
  hab := by decide
  hbc := by decide
  hac := by decide
  h12 := by decide
  h13 := by decide
  h23 := by decide
  ab_a := Or.inl rfl
  ab_b := Or.inr rfl
  bc_b := Or.inl rfl
  bc_c := Or.inr rfl
  ac_a := Or.inl rfl
  ac_c := Or.inr rfl
  pa_a := fun _ h => h
  pa_b := fun _ h => h
  pa_c := fun _ h => h

/-- **Concrete triangle instance (any finite domains).**  `linT` is the whole simplex and linear
realisability holds at the uniform model.  Contrast `biPath_not_linRealisable`: on three vertices
with no directed edges, the clique is realisable and the path is not, at any model. -/
theorem biTriangle_R4 (D : ObsDomain (Fin 3)) :
    linT biTriangle D {0, 1, 2} = triSub 0 1 2 ∧
      LinRealisable (uniformModel biTriangle D) {0, 1, 2} :=
  ⟨(triangle_R4 biTriangle_triHyp).1, (triangle_R4 biTriangle_triHyp).2.1⟩

end TriangleGraph


end TriangleSection


/-! ## Part D: the CHSH bound (any graph, any latent alphabets) and the two-facet obstruction -/

section CHSH

variable {a b : V}

/-- The correlator of `Q[{a,b}]` at the setting `o`, with outcome scores `sa`, `sb`. -/
noncomputable def corr (M : CausalModel G D) (a b : V) (sa : D.Dom a → ℝ) (sb : D.Dom b → ℝ)
    (F : ObsAssign D → ℝ) (o : ObsAssign D) : ℝ :=
  ∑ x : D.Dom a, ∑ y : D.Dom b, sa x * sb y * F (Function.update (Function.update o a x) b y)

lemma corr_linear (M : CausalModel G D) (sa : D.Dom a → ℝ) (sb : D.Dom b → ℝ)
    (F H : ObsAssign D → ℝ) (ε : ℝ) (o : ObsAssign D) :
    corr M a b sa sb (fun o' => F o' + ε * H o') o = corr M a b sa sb F o + ε * corr M a b sa sb H o := by
  unfold corr
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _; ring

/-- The response of `a` (scored by `sa`) at setting `o` and latent value `lat`. -/
noncomputable def resp (M : CausalModel G D) (a : V) (sa : D.Dom a → ℝ) (o : ObsAssign D)
    (lat : ∀ u, M.DomU u) : ℝ :=
  ∑ x : D.Dom a, sa x * M.pV a (Function.update o a x) lat

lemma abs_resp_le (M : CausalModel G D) (a : V) (sa : D.Dom a → ℝ) (hsa : ∀ x, |sa x| ≤ 1)
    (o : ObsAssign D) (lat : ∀ u, M.DomU u) : |resp M a sa o lat| ≤ 1 := by
  unfold resp
  calc |∑ x : D.Dom a, sa x * M.pV a (Function.update o a x) lat|
      ≤ ∑ x : D.Dom a, |sa x * M.pV a (Function.update o a x) lat| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : D.Dom a, M.pV a (Function.update o a x) lat := by
        apply Finset.sum_le_sum; intro x _
        rw [abs_mul, abs_of_nonneg (M.pV_nonneg _ _ _)]
        exact mul_le_of_le_one_left (M.pV_nonneg _ _ _) (hsa x)
    _ = 1 := M.pV_sum_one a o lat

/-- The correlator is the latent average of the product of the two responses (Bell locality). -/
lemma corr_eq (M : CausalModel G D) (hab : a ≠ b) (hnab : ¬ G.dir a b) (hnba : ¬ G.dir b a)
    (sa : D.Dom a → ℝ) (sb : D.Dom b → ℝ) (o : ObsAssign D) :
    corr M a b sa sb (M.Q {a, b}) o =
      ∑ lat : (∀ u, M.DomU u), (∏ u : U, M.pU u (lat u)) * (resp M a sa o lat * resp M b sb o lat) := by
  have hba : b ≠ a := hab.symm
  have hA : ∀ (x : D.Dom a) (y : D.Dom b) lat, M.pV a (Function.update (Function.update o a x) b y) lat =
      M.pV a (Function.update o a x) lat := by
    intro x y lat
    apply M.pV_local
    · rw [Function.update_of_ne hab]
    · intro w hw
      have : w ≠ b := fun h => hnba (h ▸ hw)
      rw [Function.update_of_ne this]
    · intro _ _; rfl
  have hB : ∀ (x : D.Dom a) (y : D.Dom b) lat, M.pV b (Function.update (Function.update o a x) b y) lat =
      M.pV b (Function.update o b y) lat := by
    intro x y lat
    apply M.pV_local
    · simp
    · intro w hw
      have h1 : w ≠ b := fun h => (not_dir_self G b) (h ▸ hw)
      have h2 : w ≠ a := fun h => hnab (h ▸ hw)
      rw [Function.update_of_ne h1, Function.update_of_ne h1, Function.update_of_ne h2]
    · intro _ _; rfl
  unfold corr resp CausalModel.Q
  simp only [Finset.prod_pair hab, hA, hB, Finset.mul_sum, Finset.sum_mul]
  symm
  conv_lhs => arg 2; ext lat; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro lat _
  ring

lemma chsh_pointwise {A₀ A₁ B₀ B₁ : ℝ} (hA₀ : |A₀| ≤ 1) (hA₁ : |A₁| ≤ 1) (hB₀ : |B₀| ≤ 1)
    (hB₁ : |B₁| ≤ 1) : A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁ ≤ 2 := by
  have h1 : A₀ * (B₀ + B₁) ≤ |B₀ + B₁| := by
    calc A₀ * (B₀ + B₁) ≤ |A₀ * (B₀ + B₁)| := le_abs_self _
      _ = |A₀| * |B₀ + B₁| := abs_mul _ _
      _ ≤ 1 * |B₀ + B₁| := mul_le_mul_of_nonneg_right hA₀ (abs_nonneg _)
      _ = |B₀ + B₁| := one_mul _
  have h2 : A₁ * (B₀ - B₁) ≤ |B₀ - B₁| := by
    calc A₁ * (B₀ - B₁) ≤ |A₁ * (B₀ - B₁)| := le_abs_self _
      _ = |A₁| * |B₀ - B₁| := abs_mul _ _
      _ ≤ 1 * |B₀ - B₁| := mul_le_mul_of_nonneg_right hA₁ (abs_nonneg _)
      _ = |B₀ - B₁| := one_mul _
  have hb0 := abs_le.mp hB₀
  have hb1 := abs_le.mp hB₁
  have h3 : |B₀ + B₁| + |B₀ - B₁| ≤ 2 := by
    rcases le_total 0 (B₀ + B₁) with h | h <;> rcases le_total 0 (B₀ - B₁) with h' | h'
    · rw [abs_of_nonneg h, abs_of_nonneg h']; linarith
    · rw [abs_of_nonneg h, abs_of_nonpos h']; linarith
    · rw [abs_of_nonpos h, abs_of_nonneg h']; linarith
    · rw [abs_of_nonpos h, abs_of_nonpos h']; linarith
  nlinarith [h1, h2, h3]

/-- **CHSH bound, for every model of every graph.**  Let `a ≠ b` with no directed edge between
them, scores `|sa|, |sb| ≤ 1` (e.g. `±1` on binary outcomes), and four settings `o x y` such that
the parents of `a` see only `x` and the parents of `b` see only `y`.  Then
`E₀₀ + E₀₁ + E₁₀ - E₁₁ ≤ 2` for the correlators of `Q[{a,b}]`.  No bound on the latent alphabets
is assumed; all latents of `a` and `b` (shared or not) are allowed. -/
theorem chsh_bound (M : CausalModel G D) (hab : a ≠ b) (hnab : ¬ G.dir a b) (hnba : ¬ G.dir b a)
    (sa : D.Dom a → ℝ) (hsa : ∀ x, |sa x| ≤ 1) (sb : D.Dom b → ℝ) (hsb : ∀ y, |sb y| ≤ 1)
    (o : Fin 2 → Fin 2 → ObsAssign D)
    (hA : ∀ x w, G.dir w a → o x 0 w = o x 1 w) (hB : ∀ y w, G.dir w b → o 0 y w = o 1 y w) :
    corr M a b sa sb (M.Q {a, b}) (o 0 0) + corr M a b sa sb (M.Q {a, b}) (o 0 1) +
      corr M a b sa sb (M.Q {a, b}) (o 1 0) - corr M a b sa sb (M.Q {a, b}) (o 1 1) ≤ 2 := by
  have hrA : ∀ x lat, resp M a sa (o x 1) lat = resp M a sa (o x 0) lat := by
    intro x lat; unfold resp
    apply Finset.sum_congr rfl; intro v _; congr 1
    apply M.pV_local
    · simp
    · intro w hw
      have : w ≠ a := fun h => (not_dir_self G a) (h ▸ hw)
      rw [Function.update_of_ne this, Function.update_of_ne this]; exact (hA x w hw).symm
    · intro _ _; rfl
  have hrB : ∀ y lat, resp M b sb (o 1 y) lat = resp M b sb (o 0 y) lat := by
    intro y lat; unfold resp
    apply Finset.sum_congr rfl; intro v _; congr 1
    apply M.pV_local
    · simp
    · intro w hw
      have : w ≠ b := fun h => (not_dir_self G b) (h ▸ hw)
      rw [Function.update_of_ne this, Function.update_of_ne this]; exact (hB y w hw).symm
    · intro _ _; rfl
  simp only [corr_eq M hab hnab hnba, hrA, hrB]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have hw1 : ∑ lat : (∀ u, M.DomU u), ∏ u : U, M.pU u (lat u) = 1 := by
    have := M.Q_empty (o 0 0)
    unfold CausalModel.Q at this
    simpa using this
  calc ∑ lat : (∀ u, M.DomU u), ((∏ u : U, M.pU u (lat u)) *
          (resp M a sa (o 0 0) lat * resp M b sb (o 0 0) lat) +
        (∏ u : U, M.pU u (lat u)) * (resp M a sa (o 0 0) lat * resp M b sb (o 0 1) lat) +
        (∏ u : U, M.pU u (lat u)) * (resp M a sa (o 1 0) lat * resp M b sb (o 0 0) lat) -
        (∏ u : U, M.pU u (lat u)) * (resp M a sa (o 1 0) lat * resp M b sb (o 0 1) lat))
      ≤ ∑ lat : (∀ u, M.DomU u), (∏ u : U, M.pU u (lat u)) * 2 := by
        apply Finset.sum_le_sum; intro lat _
        have hw : 0 ≤ ∏ u : U, M.pU u (lat u) := Finset.prod_nonneg (fun u _ => M.pU_nonneg _ _)
        have := chsh_pointwise (abs_resp_le M a sa hsa (o 0 0) lat)
          (abs_resp_le M a sa hsa (o 1 0) lat) (abs_resp_le M b sb hsb (o 0 0) lat)
          (abs_resp_le M b sb hsb (o 0 1) lat)
        nlinarith
    _ = 2 := by rw [← Finset.sum_mul, hw1, one_mul]

/-- The CHSH expression of a block function. -/
noncomputable def chshVal (M : CausalModel G D) (a b : V) (sa : D.Dom a → ℝ) (sb : D.Dom b → ℝ)
    (o : Fin 2 → Fin 2 → ObsAssign D) (F : ObsAssign D → ℝ) : ℝ :=
  corr M a b sa sb F (o 0 0) + corr M a b sa sb F (o 0 1) + corr M a b sa sb F (o 1 0) -
    corr M a b sa sb F (o 1 1)

/-- `corr` does not depend on the model argument (it is only a label). -/
lemma corr_model_irrel (M M' : CausalModel G D) (sa : D.Dom a → ℝ) (sb : D.Dom b → ℝ)
    (F : ObsAssign D → ℝ) (o : ObsAssign D) : corr M a b sa sb F o = corr M' a b sa sb F o := rfl

/-- **Two-facet obstruction.**  Suppose `M₁`'s block `Q[{a,b}]` saturates two CHSH inequalities
(settings `o₁`, `o₂`, scores as in `chsh_bound`) and `δ ∈ linT` pushes one outward and the other
inward.  Then linear realisability fails at `M₁`: no `ε ≠ 0` of either sign is possible. -/
theorem not_linRealisable_of_two_facets (M₁ : CausalModel G D) (hab : a ≠ b) (hnab : ¬ G.dir a b)
    (hnba : ¬ G.dir b a) (sa₁ sa₂ : D.Dom a → ℝ) (sb₁ sb₂ : D.Dom b → ℝ)
    (hsa₁ : ∀ x, |sa₁ x| ≤ 1) (hsa₂ : ∀ x, |sa₂ x| ≤ 1) (hsb₁ : ∀ y, |sb₁ y| ≤ 1)
    (hsb₂ : ∀ y, |sb₂ y| ≤ 1) (o₁ o₂ : Fin 2 → Fin 2 → ObsAssign D)
    (hA₁ : ∀ x w, G.dir w a → o₁ x 0 w = o₁ x 1 w) (hB₁ : ∀ y w, G.dir w b → o₁ 0 y w = o₁ 1 y w)
    (hA₂ : ∀ x w, G.dir w a → o₂ x 0 w = o₂ x 1 w) (hB₂ : ∀ y w, G.dir w b → o₂ 0 y w = o₂ 1 y w)
    (h₁ : chshVal M₁ a b sa₁ sb₁ o₁ (M₁.Q {a, b}) = 2)
    (h₂ : chshVal M₁ a b sa₂ sb₂ o₂ (M₁.Q {a, b}) = 2)
    (δ : ObsAssign D → ℝ) (hδ : δ ∈ linT G D {a, b})
    (hg₁ : 0 < chshVal M₁ a b sa₁ sb₁ o₁ δ) (hg₂ : chshVal M₁ a b sa₂ sb₂ o₂ δ < 0) :
    ¬ LinRealisable M₁ {a, b} := by
  intro hlin
  obtain ⟨ε, hε, R, _, hRQ⟩ := hlin δ hδ
  set M' := surgery M₁ {a, b} R
  have hM' : M'.Q {a, b} = fun o => M₁.Q {a, b} o + ε * δ o := by
    funext o; rw [surgery_Q_block, hRQ]
  have hlin' : ∀ sa sb (o : Fin 2 → Fin 2 → ObsAssign D), chshVal M' a b sa sb o (M'.Q {a, b}) =
      chshVal M₁ a b sa sb o (M₁.Q {a, b}) + ε * chshVal M₁ a b sa sb o δ := by
    intro sa sb o
    unfold chshVal
    rw [hM']
    simp only [corr_linear, corr_model_irrel M' M₁]
    ring
  have c₁ := chsh_bound M' hab hnab hnba sa₁ hsa₁ sb₁ hsb₁ o₁ hA₁ hB₁
  have c₂ := chsh_bound M' hab hnab hnba sa₂ hsa₂ sb₂ hsb₂ o₂ hA₂ hB₂
  have e₁ := hlin' sa₁ sb₁ o₁
  have e₂ := hlin' sa₂ sb₂ o₂
  unfold chshVal at e₁ e₂ h₁ h₂
  rw [e₁, h₁] at c₁
  rw [e₂, h₂] at c₂
  have k₁ : ε * chshVal M₁ a b sa₁ sb₁ o₁ δ ≤ 0 := by unfold chshVal; linarith
  have k₂ : ε * chshVal M₁ a b sa₂ sb₂ o₂ δ ≤ 0 := by unfold chshVal; linarith
  rcases lt_or_gt_of_ne hε with hneg | hpos
  · nlinarith
  · nlinarith

end CHSH


/-! ## Part E: one-sided bidirected edges with the canonical constraint space

`extRealisable_edge` fixes `P(a | pa a)`, because its `TPair` keeps the `a`-marginal fixed.
Here the `a`-kernel is read off the target, which gives realisability for the full linear hull
`tEdgeSub`: locality, an `a`-marginal that is local in `(a, pa a)`, and zero total mass. -/

section EdgeLin

/-- **Exact edge realisation with a free `a`-kernel.**  The construction of `extRealisable_edge`,
with `P(a | pa a)` read off the target `q` itself instead of `M₁`. -/
theorem edge_realise {a b : V} (u₀ : U)
    (hab : a ≠ b) (hua : G.uHasChild u₀ a) (hub : G.uHasChild u₀ b) (hba : ¬ G.dir b a)
    (hpa : ∀ w, G.dir w a → G.dir w b) (q : ObsAssign D → ℝ) (hq : ∀ o, 0 < q o)
    (hqloc : ∀ o₁ o₂ : ObsAssign D, o₁ a = o₂ a → o₁ b = o₂ b →
      (∀ w, G.dir w b → o₁ w = o₂ w) → q o₁ = q o₂)
    (Qa : ObsAssign D → ℝ) (hqsum : ∀ o, ∑ val : D.Dom b, q (Function.update o b val) = Qa o)
    (hQaloc : ∀ o₁ o₂ : ObsAssign D, o₁ a = o₂ a → (∀ w, G.dir w a → o₁ w = o₂ w) → Qa o₁ = Qa o₂)
    (hQasum : ∀ o, ∑ x : D.Dom a, Qa (Function.update o a x) = 1) :
    ∃ R : ExtReal G D {a, b}, ∀ o, R.Q {a, b} o = q o := by
  let o₀ : ObsAssign D := fun v => Classical.choice (D.nonempty v)
  let π : ObsAssign D → ObsAssign D := paProj G a o₀
  have haa : ¬ G.dir a a := not_dir_self G a
  -- `qa o x = P(a = x | pa a = o)`
  let qa : ObsAssign D → D.Dom a → ℝ := fun o x => Qa (Function.update (π o) a x)
  have hqa_pos : ∀ o x, 0 < qa o x := fun o x => by show 0 < Qa _; rw [← hqsum]; exact Finset.sum_pos (fun _ _ => hq _) Finset.univ_nonempty
  have hqa_eq : ∀ (o : ObsAssign D) (x : D.Dom a),
      Qa (Function.update o a x) = qa o x := fun o x => by
    apply hQaloc _ _ (by simp)
    intro w hw
    have hwa : w ≠ a := fun h => haa (h ▸ hw)
    rw [Function.update_of_ne hwa, Function.update_of_ne hwa]
    show o w = (if G.dir w a then o w else o₀ w)
    rw [if_pos hw]
  have hqa_sum : ∀ o, ∑ x, qa o x = 1 := fun o => hQasum (π o)
  have hqa_proj : ∀ o x, qa (π o) x = qa o x := fun o x => by
    show Qa (Function.update (paProj G a o₀ (paProj G a o₀ o)) a x) =
      Qa (Function.update (paProj G a o₀ o) a x)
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
          · show Qa (Function.update (π o₁) a _) = Qa (Function.update (π o₂) a _)
            rw [hp]
      r_sum := fun w hw o y => by
        rcases Finset.mem_insert.mp hw with rfl | hw
        · simp only [ite_true, Function.update_self, hπa]
          simp
        · obtain rfl := Finset.mem_singleton.mp hw
          simp only [hba', ite_false, hπb]
          have hqab : ∀ val : D.Dom w, qa (Function.update o w val) (y u₀ (π o)) =
              qa o (y u₀ (π o)) := fun val => by
            show Qa (Function.update (π (Function.update o w val)) a _) =
              Qa (Function.update (π o) a _)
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
  exact ⟨R, hRQ⟩



/-- The linear constraint space of a one-sided edge `a ↔ b` (`pa a ⊆ pa b`, `b ↛ a`). -/
def tEdgeSub (G : SemiMarkovianGraph V U) (D : ObsDomain V) (a b : V) :
    Submodule ℝ (ObsAssign D → ℝ) where
  carrier := {δ | (∀ o₁ o₂ : ObsAssign D, o₁ a = o₂ a → o₁ b = o₂ b →
      (∀ w, G.dir w b → o₁ w = o₂ w) → δ o₁ = δ o₂) ∧
    (∀ o₁ o₂ : ObsAssign D, o₁ a = o₂ a → (∀ w, G.dir w a → o₁ w = o₂ w) →
      ∑ y : D.Dom b, δ (Function.update o₁ b y) = ∑ y : D.Dom b, δ (Function.update o₂ b y)) ∧
    ∀ o : ObsAssign D, ∑ x : D.Dom a, ∑ y : D.Dom b,
      δ (Function.update (Function.update o a x) b y) = 0}
  add_mem' := by
    rintro δ₁ δ₂ ⟨h1, m1, s1⟩ ⟨h2, m2, s2⟩
    refine ⟨fun o₁ o₂ ha hb hc => ?_, fun o₁ o₂ ha hc => ?_, fun o => ?_⟩
    · simp only [Pi.add_apply]; rw [h1 o₁ o₂ ha hb hc, h2 o₁ o₂ ha hb hc]
    · simp only [Pi.add_apply, Finset.sum_add_distrib]; rw [m1 o₁ o₂ ha hc, m2 o₁ o₂ ha hc]
    · simp only [Pi.add_apply, Finset.sum_add_distrib, s1 o, s2 o, add_zero]
  zero_mem' := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ => by simp⟩
  smul_mem' := by
    rintro t δ ⟨h1, m1, s1⟩
    refine ⟨fun o₁ o₂ ha hb hc => ?_, fun o₁ o₂ ha hc => ?_, fun o => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; rw [h1 o₁ o₂ ha hb hc]
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; rw [m1 o₁ o₂ ha hc]
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, s1 o, mul_zero]

variable {a b : V}

lemma tEdgeSub_sound (hab : a ≠ b) (hba : ¬ G.dir b a) (hpa : ∀ w, G.dir w a → G.dir w b)
    (M₁ M₂ : CausalModel G D) : M₂.Q {a, b} - M₁.Q {a, b} ∈ tEdgeSub G D a b := by
  refine ⟨fun o₁ o₂ h1 h2 h3 => ?_, fun o₁ o₂ h1 h3 => ?_, fun o => ?_⟩
  · simp only [Pi.sub_apply]
    rw [Q_edge_local M₁ hpa h1 h2 h3, Q_edge_local M₂ hpa h1 h2 h3]
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib, Q_edge_sum M₁ hab hba, Q_edge_sum M₂ hab hba]
    rw [Q_single_local M₁ a h1 h3, Q_single_local M₂ a h1 h3]
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib, Q_edge_sum M₁ hab hba, Q_edge_sum M₂ hab hba,
      Q_single_sum, sub_self]

/-- **R4 (⇐) for one-sided edges, at every positive model.**  For a latent on `a ↔ b` with
`b ↛ a` and `pa a ⊆ pa b`: linear realisability holds at every positive `M₁`, and
`linT = tEdgeSub`. -/
theorem linRealisable_edge {M₁ : CausalModel G D} (hpos₁ : M₁.IsPositive) (u₀ : U)
    (hab : a ≠ b) (hua : G.uHasChild u₀ a) (hub : G.uHasChild u₀ b) (hba : ¬ G.dir b a)
    (hpa : ∀ w, G.dir w a → G.dir w b) :
    LinRealisable M₁ {a, b} ∧ linT G D {a, b} = tEdgeSub G D a b := by
  have hS : ∀ M₁ M₂ : CausalModel G D, M₁.IsPositive → M₂.IsPositive →
      M₂.Q {a, b} - M₁.Q {a, b} ∈ tEdgeSub G D a b :=
    fun M₁ M₂ _ _ => tEdgeSub_sound hab hba hpa M₁ M₂
  have hext : ExtRealisable M₁ {a, b} (· ∈ tEdgeSub G D a b) := by
    intro δ ⟨hloc, hmarg, hsum⟩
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
    let Qa : ObsAssign D → ℝ := fun o => ∑ val : D.Dom b, q (Function.update o b val)
    have hQa : ∀ o, Qa o = M₁.Q {a} o + ε * ∑ val : D.Dom b, δ (Function.update o b val) := by
      intro o
      show ∑ val : D.Dom b, (M₁.Q {a, b} (Function.update o b val) +
        ε * δ (Function.update o b val)) = _
      rw [Finset.sum_add_distrib, Q_edge_sum M₁ hab hba, ← Finset.mul_sum]
    have hQaloc : ∀ o₁ o₂ : ObsAssign D, o₁ a = o₂ a → (∀ w, G.dir w a → o₁ w = o₂ w) →
        Qa o₁ = Qa o₂ := fun o₁ o₂ h1 h3 => by
      rw [hQa, hQa, Q_single_local M₁ a h1 h3, hmarg o₁ o₂ h1 h3]
    have hQasum : ∀ o, ∑ x : D.Dom a, Qa (Function.update o a x) = 1 := by
      intro o
      simp only [hQa, Finset.sum_add_distrib, ← Finset.mul_sum, hsum o, mul_zero, add_zero]
      exact Q_single_sum M₁ a o
    obtain ⟨R, hR⟩ := edge_realise u₀ hab hua hub hba hpa q hq hqloc Qa (fun o => rfl) hQaloc
      hQasum
    exact ⟨ε, hε.ne', R, fun o => by rw [hR]; exact hq o, hR⟩
  exact ⟨linRealisable_of_le _ hS hext, linT_eq_of_extRealisable _ hS hpos₁ hext⟩

end EdgeLin


/-! ## Part F: a concrete Bell instance of the two-facet obstruction (exact `(3,2)` point) -/

namespace Bell

/-- The Bell graph `z1 → a ↔ b ← z2` with `z1 = 0, z2 = 1, a = 2, b = 3`. -/
def bellGraph : SemiMarkovianGraph (Fin 4) Unit where
  dir x y := (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 3)
  decDir x y := inferInstanceAs (Decidable ((x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 3)))
  uChild₁ _ := 2
  uChild₂ _ := 3
  uChild_ne _ := by decide
  acyclic v h := by
    have hlt : ∀ a b : Fin 4,
        Relation.TransGen (fun x y : Fin 4 => (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 3)) a b →
          a.val < b.val := by
      intro a b hab
      induction hab with
      | single h1 => rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ h2 ih => rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact lt_irrefl v.val (hlt v v h)

/-- Domain sizes `|z1| = 3`, `|z2| = |a| = |b| = 2`. -/
def bellN : Fin 4 → ℕ := ![3, 2, 2, 2]

def bellD : ObsDomain (Fin 4) where
  Dom v := Fin (bellN v)
  fin _ := inferInstance
  dec _ := inferInstance
  nonempty v := ⟨⟨0, by fin_cases v <;> decide⟩⟩

/-- Deterministic strategies, coded by `i : Fin 8` (Alice: `a = bit x of i`) and `j : Fin 4`
(Bob: `b = bit y of j`). -/
def fa (i : Fin 8) (x : bellD.Dom 0) : bellD.Dom 2 :=
  ⟨(i.val / 2 ^ x.val) % 2, Nat.mod_lt _ (by decide)⟩
def fb (j : Fin 4) (y : bellD.Dom 1) : bellD.Dom 3 :=
  ⟨(j.val / 2 ^ y.val) % 2, Nat.mod_lt _ (by decide)⟩

abbrev Strat := Fin 8 × Fin 4

/-- The strategy-mixture model with prior `lam` on the shared latent; `z1`, `z2` uniform. -/
noncomputable def bellModel (lam : Strat → ℝ) (h0 : ∀ s, 0 ≤ lam s) (h1 : ∑ s, lam s = 1) :
    CausalModel bellGraph bellD where
  DomU _ := Strat
  finU _ := inferInstance
  decU _ := inferInstance
  nonemptyU _ := inferInstance
  pU _ s := lam s
  pU_nonneg _ s := h0 s
  pU_sum_one _ := h1
  pV v o l := if v = 0 then 1 / 3 else if v = 1 then 1 / 2 else if v = 2 then
    ind' (o 2) (fa (l ()).1 (o 0)) else ind' (o 3) (fb (l ()).2 (o 1))
  pV_nonneg v o l := by unfold ind'; split_ifs <;> norm_num
  pV_local v o₁ o₂ l₁ l₂ hv hdir hlat := by
    fin_cases v
    · rfl
    · rfl
    · simp only [Fin.reduceFinMk, Fin.isValue, show (2 : Fin 4) ≠ 0 by decide,
        show (2 : Fin 4) ≠ 1 by decide, ite_false, ite_true]
      rw [show o₁ 2 = o₂ 2 from hv, hdir 0 (Or.inl ⟨rfl, rfl⟩), hlat () (Or.inl rfl)]
    · simp only [Fin.reduceFinMk, Fin.isValue, show (3 : Fin 4) ≠ 0 by decide,
        show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide, ite_false]
      rw [show o₁ 3 = o₂ 3 from hv, hdir 1 (Or.inr ⟨rfl, rfl⟩), hlat () (Or.inr rfl)]
  pV_sum_one v o l := by
    fin_cases v
    · simp only [Fin.zero_eta, Fin.isValue, ite_true, Finset.sum_const, Finset.card_univ]
      show (Fintype.card (Fin 3) : ℕ) • (1 / 3 : ℝ) = 1
      simp
    · simp only [Fin.mk_one, Fin.isValue, show (1 : Fin 4) ≠ 0 by decide, ite_false, ite_true,
        Finset.sum_const, Finset.card_univ]
      show (Fintype.card (Fin 2) : ℕ) • (1 / 2 : ℝ) = 1
      simp
    · simp only [Fin.reduceFinMk, Fin.isValue, show (2 : Fin 4) ≠ 0 by decide,
        show (2 : Fin 4) ≠ 1 by decide, ite_false, ite_true, Function.update_self]
      have h01 : ∀ val : bellD.Dom 2, Function.update o 2 val 0 = o 0 := fun val =>
        Function.update_of_ne (by decide) val o
      simp only [h01]
      exact sum_ind' _
    · simp only [Fin.reduceFinMk, Fin.isValue, show (3 : Fin 4) ≠ 0 by decide,
        show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide, ite_false,
        Function.update_self]
      have h11 : ∀ val : bellD.Dom 3, Function.update o 3 val 1 = o 1 := fun val =>
        Function.update_of_ne (by decide) val o
      simp only [h11]
      exact sum_ind' _

section BellModel

variable {lam : Strat → ℝ} {h0 : ∀ s, 0 ≤ lam s} {h1 : ∑ s, lam s = 1}

lemma bell_sum_lat (F : Strat → ℝ) :
    ∑ l : (Unit → Strat), F (l ()) = ∑ s : Strat, F s :=
  Fintype.sum_equiv (Equiv.funUnique Unit Strat) _ _ (fun _ => rfl)

lemma bellModel_Q23 (o : ObsAssign bellD) :
    (bellModel lam h0 h1).Q {2, 3} o =
      ∑ s : Strat, lam s * (ind' (o 2) (fa s.1 (o 0)) * ind' (o 3) (fb s.2 (o 1))) := by
  unfold CausalModel.Q
  refine Fintype.sum_equiv (Equiv.funUnique Unit Strat) _ _ (fun l => ?_)
  simp only [Finset.prod_pair (show (2 : Fin 4) ≠ 3 by decide)]
  simp only [bellModel, Fintype.prod_unique, show (2 : Fin 4) ≠ 0 by decide,
    show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide, ite_false, ite_true,
    Equiv.funUnique_apply]
  ring

lemma bellModel_isPositive
    (hcov : ∀ o : ObsAssign bellD, ∃ s, 0 < lam s ∧ o 2 = fa s.1 (o 0) ∧ o 3 = fb s.2 (o 1)) :
    (bellModel lam h0 h1).IsPositive := by
  intro o
  obtain ⟨s, hs, ha, hb⟩ := hcov o
  let Gs : Strat → ℝ := fun t => 1 / 3 * (1 / 2) * ind' (o 2) (fa t.1 (o 0)) *
    ind' (o 3) (fb t.2 (o 1)) * lam t
  have key : ∀ l : (u : Unit) → (bellModel lam h0 h1).DomU u,
      (∏ v : Fin 4, (bellModel lam h0 h1).pV v o l) * ∏ u : Unit, (bellModel lam h0 h1).pU u (l u)
        = Gs (Equiv.funUnique Unit Strat l) := by
    intro l
    simp only [Fin.prod_univ_four, bellModel, Fintype.prod_unique, Gs,
      show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 0 by decide, ite_false, ite_true,
      Equiv.funUnique_apply]
  have hnn : ∀ t ∈ (Finset.univ : Finset Strat), 0 ≤ Gs t := fun t _ => by
    simp only [Gs]; unfold ind'; have := h0 t; split_ifs <;> positivity
  have hGs : 0 < Gs s := by
    have e1 : ind' (o 2) (fa s.1 (o 0)) = 1 := by unfold ind'; rw [if_pos ha]
    have e2 : ind' (o 3) (fb s.2 (o 1)) = 1 := by unfold ind'; rw [if_pos hb]
    simp only [Gs, e1, e2]
    exact mul_pos (by norm_num) hs
  unfold CausalModel.Pobs CausalModel.Q
  calc (0 : ℝ) < ∑ t : Strat, Gs t :=
        lt_of_lt_of_le hGs (Finset.single_le_sum hnn (Finset.mem_univ s))
    _ = _ := (Fintype.sum_equiv (Equiv.funUnique Unit Strat) _ _ key).symm

/-- Correlators of the mixture: `corr(o) = Σ_s λ_s sa(fa_s(z1)) sb(fb_s(z2))`. -/
lemma bellModel_corr (sa : bellD.Dom 2 → ℝ) (sb : bellD.Dom 3 → ℝ) (o : ObsAssign bellD) :
    corr (bellModel lam h0 h1) 2 3 sa sb ((bellModel lam h0 h1).Q {2, 3}) o =
      ∑ s : Strat, lam s * (sa (fa s.1 (o 0)) * sb (fb s.2 (o 1))) := by
  unfold corr
  simp only [bellModel_Q23]
  have h20 : ∀ (x : bellD.Dom 2) (y : bellD.Dom 3),
      Function.update (Function.update o 2 x) 3 y 0 = o 0 := fun x y => by
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  have h31 : ∀ (x : bellD.Dom 2) (y : bellD.Dom 3),
      Function.update (Function.update o 2 x) 3 y 1 = o 1 := fun x y => by
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  have h22 : ∀ (x : bellD.Dom 2) (y : bellD.Dom 3),
      Function.update (Function.update o 2 x) 3 y 2 = x := fun x y => by
    rw [Function.update_of_ne (by decide), Function.update_self]
  have h33 : ∀ (x : bellD.Dom 2) (y : bellD.Dom 3),
      Function.update (Function.update o 2 x) 3 y 3 = y := fun x y => Function.update_self _ _ _
  simp only [h20, h31, h22, h33, Finset.mul_sum]
  conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro t _
  unfold ind'
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

end BellModel

/-! ### The exact `(3,2)` point of `bell_exact.py` -/

def bz0 : bellD.Dom 1 := ⟨0, by decide⟩
def bz1 : bellD.Dom 1 := ⟨1, by decide⟩

/-- Outcome score `+1` on value `0`, `-1` on value `1` (integer version). -/
def saZ (v : bellD.Dom 2) : ℤ := if v.val = 0 then 1 else -1
def sbZ (v : bellD.Dom 3) : ℤ := if v.val = 0 then 1 else -1
noncomputable def sa (v : bellD.Dom 2) : ℝ := (saZ v : ℝ)
noncomputable def sb (v : bellD.Dom 3) : ℝ := (sbZ v : ℝ)

lemma abs_sa (v : bellD.Dom 2) : |sa v| ≤ 1 := by
  unfold sa saZ; split_ifs <;> norm_num
lemma abs_sb (v : bellD.Dom 3) : |sb v| ≤ 1 := by
  unfold sb sbZ; split_ifs <;> norm_num

/-- The CHSH value of a deterministic strategy, Alice settings `x0, x1`. -/
def chshZ (x0 x1 : bellD.Dom 0) (s : Strat) : ℤ :=
  saZ (fa s.1 x0) * sbZ (fb s.2 bz0) + saZ (fa s.1 x0) * sbZ (fb s.2 bz1) +
    saZ (fa s.1 x1) * sbZ (fb s.2 bz0) - saZ (fa s.1 x1) * sbZ (fb s.2 bz1)

def bellBase : ObsAssign bellD := fun v => ⟨0, by fin_cases v <;> decide⟩

/-- The assignment with `z1 = x`, `z2 = y` (other coordinates `0`). -/
def oset (x : bellD.Dom 0) (y : bellD.Dom 1) : ObsAssign bellD :=
  Function.update (Function.update bellBase 0 x) 1 y

lemma oset_0 (x : bellD.Dom 0) (y : bellD.Dom 1) : oset x y 0 = x := by
  simp [oset, Function.update_of_ne (show (0 : Fin 4) ≠ 1 by decide)]
lemma oset_1 (x : bellD.Dom 0) (y : bellD.Dom 1) : oset x y 1 = y := by
  simp [oset]

/-- CHSH settings: Alice `x ∈ {x0, x1}`, Bob `y ∈ {0, 1}`. -/
def bellSet (x0 x1 : bellD.Dom 0) : Fin 2 → Fin 2 → ObsAssign bellD :=
  fun x y => oset (if x = 0 then x0 else x1) (if y = 0 then bz0 else bz1)

lemma chshVal_bellModel {lam : Strat → ℝ} {h0 : ∀ s, 0 ≤ lam s} {h1 : ∑ s, lam s = 1}
    (x0 x1 : bellD.Dom 0) :
    chshVal (bellModel lam h0 h1) 2 3 sa sb (bellSet x0 x1) ((bellModel lam h0 h1).Q {2, 3}) =
      ∑ s : Strat, lam s * (chshZ x0 x1 s : ℝ) := by
  unfold chshVal
  simp only [bellModel_corr, bellSet, oset_0, oset_1, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro s _
  simp only [Fin.isValue, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
  unfold chshZ sa sb
  push_cast
  ring

lemma corr_sub' (M : CausalModel bellGraph bellD) (F H : ObsAssign bellD → ℝ) (o : ObsAssign bellD) :
    corr M 2 3 sa sb (F - H) o = corr M 2 3 sa sb F o - corr M 2 3 sa sb H o := by
  unfold corr
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- The 12 deterministic strategies saturating both lifted CHSH facets (settings `{0,1}` and
`{0,2}`), as in `bell_exact.py`. -/
def S12 : Finset Strat :=
  {(0, 0), (0, 2), (1, 2), (1, 3), (2, 0), (3, 3), (4, 0), (5, 3), (6, 0), (6, 1), (7, 1), (7, 3)}

def ax0 : bellD.Dom 0 := ⟨0, by decide⟩
def ax1 : bellD.Dom 0 := ⟨1, by decide⟩
def ax2 : bellD.Dom 0 := ⟨2, by decide⟩

lemma S12_chsh : (∑ s ∈ S12, chshZ ax0 ax1 s) = 24 ∧ (∑ s ∈ S12, chshZ ax0 ax2 s) = 24 ∧
    chshZ ax0 ax1 (2, 1) = 2 ∧ chshZ ax0 ax2 (2, 1) = -2 ∧
    chshZ ax0 ax1 (2, 2) = -2 ∧ chshZ ax0 ax2 (2, 2) = 2 := by
  decide

lemma S12_cover : ∀ (x : bellD.Dom 0) (y : bellD.Dom 1) (a : bellD.Dom 2) (b : bellD.Dom 3),
    ∃ s ∈ S12, a = fa s.1 x ∧ b = fb s.2 y := by
  decide

lemma S12_card : S12.card = 12 := by decide


/-- The uniform prior on `S12`, and its two tilts towards `D_j = (2,1)` and `D_i = (2,2)`. -/
noncomputable def lam₀ (s : Strat) : ℝ := if s ∈ S12 then 1 / 12 else 0
noncomputable def lamP (s : Strat) : ℝ := lam₀ s / 2 + if s = (2, 1) then 1 / 2 else 0
noncomputable def lamM (s : Strat) : ℝ := lam₀ s / 2 + if s = (2, 2) then 1 / 2 else 0

lemma sum_lam₀ (c : Strat → ℝ) : ∑ s, lam₀ s * c s = 1 / 12 * ∑ s ∈ S12, c s := by
  simp only [lam₀, ite_mul, zero_mul, Finset.mul_sum]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

lemma lam₀_nonneg (s : Strat) : 0 ≤ lam₀ s := by unfold lam₀; split_ifs <;> norm_num
lemma lam₀_sum : ∑ s, lam₀ s = 1 := by
  have := sum_lam₀ (fun _ => 1)
  simp only [mul_one] at this
  rw [this, Finset.sum_const, S12_card]; norm_num

lemma sum_lamP (c : Strat → ℝ) : ∑ s, lamP s * c s = 1 / 2 * (∑ s, lam₀ s * c s) + 1 / 2 * c (2, 1) := by
  simp only [lamP, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl; intro s _; ring
lemma sum_lamM (c : Strat → ℝ) : ∑ s, lamM s * c s = 1 / 2 * (∑ s, lam₀ s * c s) + 1 / 2 * c (2, 2) := by
  simp only [lamM, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl; intro s _; ring

lemma lamP_nonneg (s : Strat) : 0 ≤ lamP s := by
  unfold lamP; have := lam₀_nonneg s; split_ifs <;> positivity
lemma lamM_nonneg (s : Strat) : 0 ≤ lamM s := by
  unfold lamM; have := lam₀_nonneg s; split_ifs <;> positivity
lemma lamP_sum : ∑ s, lamP s = 1 := by
  have := sum_lamP (fun _ => 1); simp only [mul_one] at this; rw [this, lam₀_sum]; norm_num
lemma lamM_sum : ∑ s, lamM s = 1 := by
  have := sum_lamM (fun _ => 1); simp only [mul_one] at this; rw [this, lam₀_sum]; norm_num

lemma cover_of (lam : Strat → ℝ) (hl : ∀ s ∈ S12, 0 < lam s) (o : ObsAssign bellD) :
    ∃ s, 0 < lam s ∧ o 2 = fa s.1 (o 0) ∧ o 3 = fb s.2 (o 1) := by
  obtain ⟨s, hs, h2, h3⟩ := S12_cover (o 0) (o 1) (o 2) (o 3)
  exact ⟨s, hl s hs, h2, h3⟩

/-- The Bell model at the exact point `p` of `bell_exact.py` (uniform mixture of `S12`). -/
noncomputable def bellM₁ : CausalModel bellGraph bellD := bellModel lam₀ lam₀_nonneg lam₀_sum
noncomputable def bellMP : CausalModel bellGraph bellD := bellModel lamP lamP_nonneg lamP_sum
noncomputable def bellMM : CausalModel bellGraph bellD := bellModel lamM lamM_nonneg lamM_sum

lemma bellM₁_pos : bellM₁.IsPositive :=
  bellModel_isPositive (cover_of _ (fun s hs => by simp [lam₀, hs]))
lemma bellMP_pos : bellMP.IsPositive :=
  bellModel_isPositive (cover_of _ (fun s hs => by
    have : 0 < lam₀ s := by simp [lam₀, hs]
    have h2 : 0 ≤ (if s = ((2 : Fin 8), (1 : Fin 4)) then (1 : ℝ) / 2 else 0) := by
      split_ifs <;> norm_num
    unfold lamP; linarith))
lemma bellMM_pos : bellMM.IsPositive :=
  bellModel_isPositive (cover_of _ (fun s hs => by
    have : 0 < lam₀ s := by simp [lam₀, hs]
    have h2 : 0 ≤ (if s = ((2 : Fin 8), (2 : Fin 4)) then (1 : ℝ) / 2 else 0) := by
      split_ifs <;> norm_num
    unfold lamM; linarith))

lemma bellSet_A (x0 x1 : bellD.Dom 0) (x : Fin 2) (w : Fin 4) (hw : bellGraph.dir w 2) :
    bellSet x0 x1 x 0 w = bellSet x0 x1 x 1 w := by
  have : w = 0 := by
    rcases hw with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · exact absurd h (by decide)
  subst this
  simp only [bellSet, oset_0]
lemma bellSet_B (x0 x1 : bellD.Dom 0) (y : Fin 2) (w : Fin 4) (hw : bellGraph.dir w 3) :
    bellSet x0 x1 0 y w = bellSet x0 x1 1 y w := by
  have : w = 1 := by
    rcases hw with ⟨_, h⟩ | ⟨h, _⟩
    · exact absurd h (by decide)
    · exact h
  subst this
  simp only [bellSet, oset_1]

/-- **Bell `(3,2)`: linear realisability fails at an explicit positive model.**  At the exact
point `p` of `bell_exact.py` (`z1 → a ↔ b ← z2`, `|z1| = 3`, binary `z2, a, b`; `p` the uniform
mixture of the 12 strategies saturating the lifted CHSH facets on settings `{0,1}` and `{0,2}`),
`p` is positive, and the `linT` direction `δ = Q_{M+} − Q_{M−}` pushes facet 1 outward
(`+2`) and facet 2 inward (`−2`).  So no `ε ≠ 0` realises `p + εδ`, although the district
`{a, b}` satisfies the R4 order condition (it is a bidirected clique). -/
theorem bell_32_not_linRealisable : bellM₁.IsPositive ∧ ¬ LinRealisable bellM₁ {2, 3} := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := S12_chsh
  have hcast : ∀ x0 x1 : bellD.Dom 0, ∑ s ∈ S12, ((chshZ x0 x1 s : ℤ) : ℝ) =
      ((∑ s ∈ S12, chshZ x0 x1 s : ℤ) : ℝ) := fun _ _ => by push_cast; rfl
  refine ⟨bellM₁_pos, ?_⟩
  have hδ : bellMP.Q {2, 3} - bellMM.Q {2, 3} ∈ linT bellGraph bellD {2, 3} :=
    diff_mem_linT bellMM_pos bellMP_pos _
  have hsplit : ∀ x0 x1 : bellD.Dom 0,
      chshVal bellM₁ 2 3 sa sb (bellSet x0 x1) (bellMP.Q {2, 3} - bellMM.Q {2, 3}) =
        chshVal bellMP 2 3 sa sb (bellSet x0 x1) (bellMP.Q {2, 3}) -
          chshVal bellMM 2 3 sa sb (bellSet x0 x1) (bellMM.Q {2, 3}) := by
    intro x0 x1
    unfold chshVal
    simp only [corr_sub']
    unfold corr
    ring
  refine not_linRealisable_of_two_facets bellM₁ (by decide) (by simp [bellGraph])
    (by simp [bellGraph]) sa sa sb sb abs_sa abs_sa abs_sb abs_sb (bellSet ax0 ax1)
    (bellSet ax0 ax2) (bellSet_A ax0 ax1) (bellSet_B ax0 ax1) (bellSet_A ax0 ax2)
    (bellSet_B ax0 ax2) ?_ ?_ _ hδ ?_ ?_
  · rw [bellM₁, chshVal_bellModel, sum_lam₀, hcast, c1]; norm_num
  · rw [bellM₁, chshVal_bellModel, sum_lam₀, hcast, c2]; norm_num
  · rw [hsplit, bellMP, bellMM, chshVal_bellModel, chshVal_bellModel, sum_lamP, sum_lamM,
      sum_lam₀, hcast, c1, c3, c5]
    norm_num
  · rw [hsplit, bellMP, bellMM, chshVal_bellModel, chshVal_bellModel, sum_lamP, sum_lamM,
      sum_lam₀, hcast, c2, c4, c6]
    norm_num

end Bell


/-! ## Part G: saturated blocks and fully-informed sink extension (R4 (⇐), inductive class)

A block is **saturated** if every positive `q` in the affine hull of the realisable set is
realised exactly.  Saturation gives `LinRealisable` at every positive model.  Singletons and
one-sided edges are saturated; adding a sink `c` that sees every vertex of the block and every
parent of the block (`pa c ⊇ S ∪ pa S`) preserves saturation, since `Q[S ∪ {c}] = Q[S] · q(c | ...)`.
This covers the "ordered districts" in which each later vertex sees all earlier ones and their
parents. -/

section Saturation

/-- Every positive `q` with `q - Q₀[C₀] ∈ linT` (for a positive reference model) is exactly the
block c-factor of an external realisation. -/
def Saturated (G : SemiMarkovianGraph V U) (D : ObsDomain V) (C₀ : Finset V) : Prop :=
  ∀ (M₀ : CausalModel G D) (q : ObsAssign D → ℝ), M₀.IsPositive → (∀ o, 0 < q o) →
    q - M₀.Q C₀ ∈ linT G D C₀ → ∃ R : ExtReal G D C₀, ∀ o, R.Q C₀ o = q o

/-- Saturation gives linear realisability at every positive model. -/
theorem linRealisable_of_saturated {C₀ : Finset V} (hsat : Saturated G D C₀)
    {M₁ : CausalModel G D} (hpos₁ : M₁.IsPositive) : LinRealisable M₁ C₀ := by
  intro δ hδ
  obtain ⟨ε, hε, hεlt⟩ := exists_pos_mul_abs_lt (fun o => M₁.Q C₀ o) δ
    (fun o => M₁.Q_pos_of_isPositive hpos₁ _ o)
  have hq : ∀ o, 0 < M₁.Q C₀ o + ε * δ o := by
    intro o
    have h1 := hεlt o
    have h2 : -(ε * |δ o|) ≤ ε * δ o := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) hε.le
    linarith
  have hmem : (fun o => M₁.Q C₀ o + ε * δ o) - M₁.Q C₀ ∈ linT G D C₀ := by
    have : (fun o => M₁.Q C₀ o + ε * δ o) - M₁.Q C₀ = ε • δ := by
      funext o; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this]; exact Submodule.smul_mem _ ε hδ
  obtain ⟨R, hR⟩ := hsat M₁ _ hpos₁ hq hmem
  exact ⟨ε, hε.ne', R, fun o => by rw [hR]; exact hq o, hR⟩

/-- Elements of `linT` are local in `C₀ ∪ pa C₀`. -/
lemma linT_local {C₀ : Finset V} {δ : ObsAssign D → ℝ} (hδ : δ ∈ linT G D C₀)
    {o₁ o₂ : ObsAssign D} (h1 : ∀ v ∈ C₀, o₁ v = o₂ v)
    (h2 : ∀ v ∈ C₀, ∀ w, G.dir w v → o₁ w = o₂ w) : δ o₁ = δ o₂ := by
  let L : Submodule ℝ (ObsAssign D → ℝ) :=
    { carrier := {f | ∀ p₁ p₂ : ObsAssign D, (∀ v ∈ C₀, p₁ v = p₂ v) →
        (∀ v ∈ C₀, ∀ w, G.dir w v → p₁ w = p₂ w) → f p₁ = f p₂}
      add_mem' := fun ha hb p₁ p₂ h1 h2 => by
        simp only [Pi.add_apply]; rw [ha p₁ p₂ h1 h2, hb p₁ p₂ h1 h2]
      zero_mem' := fun _ _ _ _ => rfl
      smul_mem' := fun t f hf p₁ p₂ h1 h2 => by
        simp only [Pi.smul_apply, smul_eq_mul]; rw [hf p₁ p₂ h1 h2] }
  have hle : linT G D C₀ ≤ L := linT_le L (fun M₁ M₂ _ _ p₁ p₂ h1 h2 => by
    simp only [Pi.sub_apply]
    rw [M₁.Q_depends_on_set_and_pa C₀ h1 h2, M₂.Q_depends_on_set_and_pa C₀ h1 h2])
  exact hle hδ o₁ o₂ h1 h2

/-- Ancestral marginals map `linT C₀` into `linT S`. -/
lemma marg_mem_linT {C₀ S : Finset V} (hS : G.IsAncestralIn S C₀) {δ : ObsAssign D → ℝ}
    (hδ : δ ∈ linT G D C₀) : (fun o => sumOver (C₀ \ S) δ o) ∈ linT G D S := by
  let L : Submodule ℝ (ObsAssign D → ℝ) :=
    { carrier := {f | (fun o => sumOver (C₀ \ S) f o) ∈ linT G D S}
      add_mem' := fun {f g} hf hg => by
        have : (fun o => sumOver (C₀ \ S) (f + g) o) =
            (fun o => sumOver (C₀ \ S) f o) + (fun o => sumOver (C₀ \ S) g o) := by
          funext o; simp only [Pi.add_apply]
          have := sumOver_add_smul (C₀ \ S) f g 1 o
          simp only [one_mul] at this; rw [← this]; rfl
        simp only [Set.mem_setOf_eq]; rw [this]; exact Submodule.add_mem _ hf hg
      zero_mem' := by
        simp only [Set.mem_setOf_eq]
        have : (fun o => sumOver (C₀ \ S) (0 : ObsAssign D → ℝ) o) = 0 := by
          funext o; simp [sumOver]
        rw [this]; exact Submodule.zero_mem _
      smul_mem' := fun t f hf => by
        have : (fun o => sumOver (C₀ \ S) (t • f) o) = t • (fun o => sumOver (C₀ \ S) f o) := by
          funext o; simp [sumOver, Finset.mul_sum]
        simp only [Set.mem_setOf_eq]; rw [this]; exact Submodule.smul_mem _ t hf }
  have hle : linT G D C₀ ≤ L := linT_le L (fun M₁ M₂ h₁ h₂ => by
    show (fun o => sumOver (C₀ \ S) (M₂.Q C₀ - M₁.Q C₀) o) ∈ linT G D S
    have : (fun o => sumOver (C₀ \ S) (M₂.Q C₀ - M₁.Q C₀) o) = M₂.Q S - M₁.Q S := by
      funext o
      rw [sumOver_sub, CausalModel.Q_marginal_ancestral M₂ hS, CausalModel.Q_marginal_ancestral M₁ hS]
      rfl
    rw [this]; exact diff_mem_linT h₁ h₂ S)
  exact hle hδ

lemma sumOver_single (c : V) (f : ObsAssign D → ℝ) (o : ObsAssign D) :
    sumOver {c} f o = ∑ x : D.Dom c, f (Function.update o c x) := by
  rw [show ({c} : Finset V) = insert c ∅ from rfl,
    CausalModel.sumOver_insert (Finset.notMem_empty c), CausalModel.sumOver_empty]

/-- Extend an external realisation of `S` by a latent-free sink `c` with kernel `k`. -/
noncomputable def sinkExtend {S : Finset V} {c : V} (R : ExtReal G D S) (hcS : c ∉ S)
    (k : ObsAssign D → ℝ) (hk0 : ∀ o, 0 ≤ k o)
    (hkloc : ∀ o₁ o₂ : ObsAssign D, o₁ c = o₂ c → (∀ w, G.dir w c → o₁ w = o₂ w) → k o₁ = k o₂)
    (hksum : ∀ o, ∑ x : D.Dom c, k (Function.update o c x) = 1) : ExtReal G D (insert c S) where
  E := R.E
  finE := R.finE
  decE := R.decE
  neE := R.neE
  ν := R.ν
  ν_nonneg := R.ν_nonneg
  ν_sum := R.ν_sum
  r := fun v o y => if v = c then k o else R.r v o y
  r_nonneg := fun v o y => by split_ifs; exacts [hk0 o, R.r_nonneg v o y]
  r_local := fun v hv o₁ o₂ y₁ y₂ h1 h2 h3 => by
    by_cases hvc : v = c
    · subst hvc; simp only [ite_true]; exact hkloc o₁ o₂ h1 h2
    · simp only [hvc, ite_false]
      exact R.r_local v ((Finset.mem_insert.mp hv).resolve_left hvc) o₁ o₂ y₁ y₂ h1 h2 h3
  r_sum := fun v hv o y => by
    by_cases hvc : v = c
    · subst hvc; simp only [ite_true]; exact hksum o
    · simp only [hvc, ite_false]
      exact R.r_sum v ((Finset.mem_insert.mp hv).resolve_left hvc) o y

lemma sinkExtend_Q {S : Finset V} {c : V} (R : ExtReal G D S) (hcS : c ∉ S)
    (k : ObsAssign D → ℝ) (hk0 hkloc hksum) (o : ObsAssign D) :
    (sinkExtend R hcS k hk0 hkloc hksum).Q (insert c S) o = k o * R.Q S o := by
  unfold ExtReal.Q
  show ∑ y : U → R.E, (∏ v ∈ insert c S, (if v = c then k o else R.r v o y)) *
    ∏ u : U, R.ν u (y u) = k o * ∑ y : U → R.E, (∏ v ∈ S, R.r v o y) * ∏ u : U, R.ν u (y u)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro y _
  rw [Finset.prod_insert hcS, if_pos rfl]
  have : ∏ v ∈ S, (if v = c then k o else R.r v o y) = ∏ v ∈ S, R.r v o y :=
    Finset.prod_congr rfl (fun v hv => by
      have : v ≠ c := fun h => hcS (h ▸ hv)
      rw [if_neg this])
  rw [this]; ring

/-- **Fully-informed sink extension preserves saturation.**  Let `S` be saturated, `c ∉ S` a
vertex of no parent of `S` with `S ⊆ pa c` and `pa S ⊆ pa c` (so `c` sees everything `Q[S]`
depends on), and `S` ancestral in `S ∪ {c}`.  Then `S ∪ {c}` is saturated. -/
theorem saturated_sinkExtend {S : Finset V} {c : V} (hcS : c ∉ S) (hsat : Saturated G D S)
    (hcpa : ∀ v ∈ S, G.dir v c) (hpapa : ∀ v ∈ S, ∀ w, G.dir w v → w = c ∨ G.dir w c)
    (hnc : ∀ v ∈ S, ¬ G.dir c v) : Saturated G D (insert c S) := by
  intro M₀ q hM₀ hq hmem
  have hanc : G.IsAncestralIn S (insert c S) :=
    ⟨Finset.subset_insert _ _, fun x hx y hy hxy => by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact absurd hxy (hnc y hy)
      · exact hx⟩
  have hdiff : insert c S \ S = {c} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h, h'⟩; exacts [h, absurd h h']
    · rintro rfl; exact ⟨Or.inl rfl, hcS⟩
  -- the S-marginal of q
  let qS : ObsAssign D → ℝ := fun o => ∑ x : D.Dom c, q (Function.update o c x)
  have hqS : ∀ o, 0 < qS o := fun o => Finset.sum_pos (fun _ _ => hq _) Finset.univ_nonempty
  have hM₀S : ∀ o, sumOver (insert c S \ S) (M₀.Q (insert c S)) o = M₀.Q S o :=
    fun o => CausalModel.Q_marginal_ancestral M₀ hanc o
  have hmS : qS - M₀.Q S ∈ linT G D S := by
    have h := marg_mem_linT hanc hmem
    have : (fun o => sumOver (insert c S \ S) (q - M₀.Q (insert c S)) o) = qS - M₀.Q S := by
      funext o
      rw [sumOver_sub, hM₀S, hdiff, sumOver_single]; rfl
    rwa [this] at h
  obtain ⟨RS, hRS⟩ := hsat M₀ qS hM₀ hqS hmS
  -- locality of q and qS
  have hqloc : ∀ o₁ o₂ : ObsAssign D, (∀ v ∈ insert c S, o₁ v = o₂ v) →
      (∀ v ∈ insert c S, ∀ w, G.dir w v → o₁ w = o₂ w) → q o₁ = q o₂ := by
    intro o₁ o₂ h1 h2
    have e := linT_local hmem h1 h2
    simp only [Pi.sub_apply] at e
    rw [M₀.Q_depends_on_set_and_pa _ h1 h2] at e
    linarith
  let k : ObsAssign D → ℝ := fun o => q o / qS o
  have hk0 : ∀ o, 0 ≤ k o := fun o => (div_pos (hq o) (hqS o)).le
  have hkloc : ∀ o₁ o₂ : ObsAssign D, o₁ c = o₂ c → (∀ w, G.dir w c → o₁ w = o₂ w) →
      k o₁ = k o₂ := by
    intro o₁ o₂ h1 h2
    have hS1 : ∀ v ∈ S, o₁ v = o₂ v := fun v hv => h2 v (hcpa v hv)
    have hS2 : ∀ v ∈ S, ∀ w, G.dir w v → o₁ w = o₂ w := fun v hv w hw => by
      rcases hpapa v hv w hw with rfl | h
      · exact h1
      · exact h2 w h
    have hA1 : ∀ v ∈ insert c S, o₁ v = o₂ v := fun v hv => by
      rcases Finset.mem_insert.mp hv with rfl | hv; exacts [h1, hS1 v hv]
    have hA2 : ∀ v ∈ insert c S, ∀ w, G.dir w v → o₁ w = o₂ w := fun v hv w hw => by
      rcases Finset.mem_insert.mp hv with rfl | hv; exacts [h2 w hw, hS2 v hv w hw]
    have hqS12 : qS o₁ = qS o₂ := by
      apply Finset.sum_congr rfl; intro x _
      apply hqloc
      · intro v hv
        by_cases hvc : v = c
        · subst hvc; simp
        · rw [Function.update_of_ne hvc, Function.update_of_ne hvc]; exact hA1 v hv
      · intro v hv w hw
        by_cases hwc : w = c
        · subst hwc; simp
        · rw [Function.update_of_ne hwc, Function.update_of_ne hwc]; exact hA2 v hv w hw
    simp only [k]; rw [hqloc o₁ o₂ hA1 hA2, hqS12]
  have hksum : ∀ o, ∑ x : D.Dom c, k (Function.update o c x) = 1 := by
    intro o
    have hqSu : ∀ x : D.Dom c, qS (Function.update o c x) = qS o := fun x => by
      simp only [qS, Function.update_idem]
    simp only [k, hqSu, ← Finset.sum_div]
    exact div_self (hqS o).ne'
  refine ⟨sinkExtend RS hcS k hk0 hkloc hksum, fun o => ?_⟩
  rw [sinkExtend_Q, hRS]
  simp only [k]
  field_simp [(hqS o).ne']

/-- Singletons are saturated (any vertex of any graph). -/
theorem saturated_singleton (v : V) : Saturated G D {v} := by
  intro M₀ q hM₀ hq hmem
  have hT : q - M₀.Q {v} ∈ tLocSub G D v :=
    (linT_le (tLocSub G D v) (fun M₁ M₂ _ _ => tLoc_sound M₁ M₂ v)) hmem
  obtain ⟨hloc, hsum⟩ := hT
  have hqloc : ∀ o₁ o₂ : ObsAssign D, o₁ v = o₂ v → (∀ w, G.dir w v → o₁ w = o₂ w) →
      q o₁ = q o₂ := fun o₁ o₂ h1 h2 => by
    have := hloc o₁ o₂ h1 h2
    simp only [Pi.sub_apply, Q_single_local M₀ v h1 h2] at this
    linarith
  have hqsum : ∀ o, ∑ x : D.Dom v, q (Function.update o v x) = 1 := fun o => by
    have := hsum o
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, Q_single_sum] at this
    linarith
  let R : ExtReal G D {v} :=
    { E := Unit
      finE := inferInstance
      decE := inferInstance
      neE := inferInstance
      ν := fun _ _ => 1
      ν_nonneg := fun _ _ => zero_le_one
      ν_sum := fun _ => by simp
      r := fun _ o _ => q o
      r_nonneg := fun _ o _ => (hq o).le
      r_local := fun w hw o₁ o₂ _ _ h1 h2 _ => by
        rw [Finset.mem_singleton.mp hw] at h1 h2; exact hqloc o₁ o₂ h1 h2
      r_sum := fun w hw o _ => by rw [Finset.mem_singleton.mp hw]; exact hqsum o }
  refine ⟨R, fun o => ?_⟩
  show ∑ y : U → Unit, (∏ w ∈ ({v} : Finset V), q o) * ∏ u : U, (1 : ℝ) = q o
  rw [Fintype.sum_unique]; simp

end Saturation


section SaturationEdge

variable {a b : V}

/-- One-sided edges `a ↔ b` (`b ↛ a`, `pa a ⊆ pa b`) are saturated. -/
theorem saturated_edge (u₀ : U) (hab : a ≠ b) (hua : G.uHasChild u₀ a) (hub : G.uHasChild u₀ b)
    (hba : ¬ G.dir b a) (hpa : ∀ w, G.dir w a → G.dir w b) : Saturated G D {a, b} := by
  intro M₀ q hM₀ hq hmem
  obtain ⟨hloc, hmarg, hsum⟩ :=
    (linT_le (tEdgeSub G D a b) (fun M₁ M₂ _ _ => tEdgeSub_sound hab hba hpa M₁ M₂)) hmem
  have hqloc : ∀ o₁ o₂ : ObsAssign D, o₁ a = o₂ a → o₁ b = o₂ b →
      (∀ w, G.dir w b → o₁ w = o₂ w) → q o₁ = q o₂ := fun o₁ o₂ h1 h2 h3 => by
    have := hloc o₁ o₂ h1 h2 h3
    simp only [Pi.sub_apply, Q_edge_local M₀ hpa h1 h2 h3] at this
    linarith
  let Qa : ObsAssign D → ℝ := fun o => ∑ val : D.Dom b, q (Function.update o b val)
  have hQa : ∀ o, Qa o = M₀.Q {a} o + ∑ val : D.Dom b,
      (q - M₀.Q {a, b}) (Function.update o b val) := by
    intro o
    simp only [Qa, Pi.sub_apply, Finset.sum_sub_distrib, Q_edge_sum M₀ hab hba]
    ring
  have hQaloc : ∀ o₁ o₂ : ObsAssign D, o₁ a = o₂ a → (∀ w, G.dir w a → o₁ w = o₂ w) →
      Qa o₁ = Qa o₂ := fun o₁ o₂ h1 h3 => by
    rw [hQa, hQa, Q_single_local M₀ a h1 h3, hmarg o₁ o₂ h1 h3]
  have hQasum : ∀ o, ∑ x : D.Dom a, Qa (Function.update o a x) = 1 := by
    intro o
    simp only [hQa, Finset.sum_add_distrib, hsum o, add_zero]
    exact Q_single_sum M₀ a o
  exact edge_realise u₀ hab hua hub hba hpa q hq hqloc Qa (fun o => rfl) hQaloc hQasum

end SaturationEdge

/-! ### Example: the triangle with a fully-informed apex -/

/-- The bidirected triangle on `Fin 3` plus `0 → 2`, `1 → 2`. -/
def triApex : SemiMarkovianGraph (Fin 3) (Fin 3) where
  dir x y := (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2)
  decDir x y := inferInstanceAs (Decidable ((x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2)))
  uChild₁ u := if u = 1 then 1 else 0
  uChild₂ u := if u = 0 then 1 else 2
  uChild_ne u := by fin_cases u <;> decide
  acyclic v h := by
    have hlt : ∀ a b : Fin 3,
        Relation.TransGen (fun x y : Fin 3 => (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2)) a b →
          a.val < b.val := by
      intro a b hab
      induction hab with
      | single h1 => rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ h2 ih => rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact lt_irrefl v.val (hlt v v h)

/-- **R4 (⇐) by sink extension.**  For the triangle `0 ↔ 1 ↔ 2 ↔ 0` with `0 → 2`, `1 → 2`
(a single district), linear realisability holds at **every** positive model, on every domain:
the root edge `{0,1}` is saturated and `2` is a fully-informed sink. -/
theorem triApex_linRealisable {D : ObsDomain (Fin 3)} {M₁ : CausalModel triApex D}
    (hpos₁ : M₁.IsPositive) : LinRealisable M₁ {2, 0, 1} := by
  have hedge : Saturated triApex D {0, 1} :=
    saturated_edge (0 : Fin 3) (by decide) (Or.inl rfl) (Or.inr rfl)
      (by simp [triApex]) (fun w h => by simp [triApex] at h)
  have hsat : Saturated triApex D (insert 2 {0, 1}) :=
    saturated_sinkExtend (by decide) hedge
      (fun v hv => by
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inl ⟨rfl, rfl⟩
        · rw [Finset.mem_singleton.mp hv]; exact Or.inr ⟨rfl, rfl⟩)
      (fun v hv w hw => by
        rcases Finset.mem_insert.mp hv with rfl | hv
        · simp [triApex] at hw
        · rw [Finset.mem_singleton.mp hv] at hw; simp [triApex] at hw)
      (fun v hv h => by
        rcases Finset.mem_insert.mp hv with rfl | hv
        · simp [triApex] at h
        · rw [Finset.mem_singleton.mp hv] at h; simp [triApex] at h)
  exact linRealisable_of_saturated hsat hpos₁

end R4
end Realisability
end GenericID
end Causality
