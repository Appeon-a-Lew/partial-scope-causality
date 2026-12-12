import Causality.RealisabilityR4
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Track 3, R4′ sufficiency via the inverse function theorem

`RealisabilityR4.lean` proves R4′ necessity (split or Verma pattern ⇒ no linear realisability at
every positive model).  This file supplies the sufficiency machinery on open sets of models.

## Part H1: the structural hull `ancSub`
`ancSub G D C₀` collects the linear constraints every block difference obeys:
* locality in `C₀ ∪ pa C₀`;
* for every ancestral `A ⊆ C₀` (in `G[C₀]`), the `A`-margin is local in `A ∪ pa A`;
* the total mass is zero.

`linT_le_ancSub` proves soundness.  Numerically `linT = ancSub` on every pattern-free district
tested (`r4/r4_hull_check.py`, 40/40).

## Part H2: the reduction theorem `ball_of_fderiv_onto`
Let `F : (J → ℝ) → (ObsAssign D → ℝ)` be `C¹`, with every `θ` in a neighbourhood `W` of `θ₀`
realised by a positive external realisation.  If `fderiv F θ₀` maps onto `ancSub`, then:
* `linT = ancSub`;
* a ball of radius `ρ > 0` around `F θ₀` in `F θ₀ + ancSub` is realised exactly
  (open mapping theorem, `HasStrictFDerivAt.map_nhds_eq_of_surj`).

Consequently (`linRealisable_near`) `LinRealisable` holds at every model whose block lies within
`ρ/2` of `F θ₀`.

## Part H3: affine parametrisations (`ParamData`)
The certificate point consists of positive mechanism tables and priors on a latent alphabet `E`,
plus single-vertex sum-zero directions.
* `F θ` is exactly affine along each direction (`F_line`), so `fderiv F 0` is the column map
  (`fderiv_F`).
* `ParamData.certificate`: if the columns span `ancSub`, then `linT = ancSub`, and linear
  realisability holds near the certificate point.

## Part H4: rational certificates checked by kernel evaluation (`decide +kernel`, no `native_decide`)
* `BinCert.certify`: full binary districts (`C₀ = V`). The identity
  `Σ_j sol_x,j · colQ_j = e_x − e_0` is checked over `ℚ`.
* `GenCert.certify`: blocks with outside parents.
  - Constraint rows are generated from ancestral sets.
  - Checked identity: `Σ_j Λ_j(o') colQ_j(o) − [o = o'] = Σ_i W(o,i) K_i(o') + mass rows`.

## Part H5: emitted certificates (`research/track3/realisability/r4/cert_emit*.py`)
Each instance proves `linT = ancSub ∧ ∃ ρ > 0, ∀ M₁, ‖M₁.Q C₀ − F 0‖ < ρ → LinRealisable M₁ C₀`.
* `Cert_path_bc`: `a ↔ b ↔ c`, `b → c` (not saturation-constructible).
* `Cert_triangle`.
* `Cert_K4`: the bidirected 4-clique, i.e. K₄.
* `Cert_R4cex`: `b → c → d`, `a ↔ b`, `a ↔ c`, `b ↔ d`. **This is a Lean counterexample to R4 (⇒):**
  the order condition fails at the reachable `{b,c,d}`, yet linear realisability holds on an open
  set.
* `CertG_phase`: `a ↔ b ← z`.
* `CertG_IV`: `z → a → b`, `a ↔ b`.
* `CertG_bell`: `z1 → a ↔ b ← z2`, latent size 3.
* `CertB_*`: a batch of logged realisable districts (`cert_batch.py`).
-/

open scoped BigOperators
open Set Filter Topology

namespace Causality
namespace GenericID
namespace Realisability
namespace R4

open PartialScope GeneralizedQ Criterion
open CausalModel (sumOver)

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable {G : SemiMarkovianGraph V U} {D : ObsDomain V}

/-! ## Part H1: the structural hull -/

section AncSub

/-- The structural hull of the block `C₀`. -/
def ancSub (G : SemiMarkovianGraph V U) (D : ObsDomain V) (C₀ : Finset V) :
    Submodule ℝ (ObsAssign D → ℝ) where
  carrier := {δ |
    (∀ A : Finset V, G.IsAncestralIn A C₀ → ∀ o₁ o₂ : ObsAssign D, (∀ v ∈ A, o₁ v = o₂ v) →
      (∀ v ∈ A, ∀ w, G.dir w v → o₁ w = o₂ w) →
        sumOver (C₀ \ A) δ o₁ = sumOver (C₀ \ A) δ o₂) ∧
    ∀ o, sumOver C₀ δ o = 0}
  add_mem' := by
    rintro f g ⟨hf1, hf2⟩ ⟨hg1, hg2⟩
    refine ⟨fun A hA o₁ o₂ h1 h2 => ?_, fun o => ?_⟩
    · have e : ∀ o, sumOver (C₀ \ A) (f + g) o = sumOver (C₀ \ A) f o + sumOver (C₀ \ A) g o :=
        fun o => by simp [sumOver, Finset.sum_add_distrib]
      rw [e, e, hf1 A hA o₁ o₂ h1 h2, hg1 A hA o₁ o₂ h1 h2]
    · have : sumOver C₀ (f + g) o = sumOver C₀ f o + sumOver C₀ g o := by
        simp [sumOver, Finset.sum_add_distrib]
      rw [this, hf2, hg2, add_zero]
  zero_mem' := ⟨fun _ _ _ _ _ _ => by simp [sumOver], fun _ => by simp [sumOver]⟩
  smul_mem' := by
    rintro t f ⟨hf1, hf2⟩
    refine ⟨fun A hA o₁ o₂ h1 h2 => ?_, fun o => ?_⟩
    · have e : ∀ o, sumOver (C₀ \ A) (t • f) o = t * sumOver (C₀ \ A) f o :=
        fun o => by simp [sumOver, Finset.mul_sum]
      rw [e, e, hf1 A hA o₁ o₂ h1 h2]
    · have : sumOver C₀ (t • f) o = t * sumOver C₀ f o := by simp [sumOver, Finset.mul_sum]
      rw [this, hf2, mul_zero]

/-- **Soundness**: every block difference of two models lies in `ancSub`. -/
lemma diff_mem_ancSub (C₀ : Finset V) (M₁ M₂ : CausalModel G D) :
    M₂.Q C₀ - M₁.Q C₀ ∈ ancSub G D C₀ := by
  refine ⟨fun A hA o₁ o₂ h1 h2 => ?_, fun o => ?_⟩
  · rw [sumOver_sub, sumOver_sub, CausalModel.Q_marginal_ancestral M₂ hA,
      CausalModel.Q_marginal_ancestral M₂ hA, CausalModel.Q_marginal_ancestral M₁ hA,
      CausalModel.Q_marginal_ancestral M₁ hA, M₂.Q_depends_on_set_and_pa A h1 h2,
      M₁.Q_depends_on_set_and_pa A h1 h2]
  · have h0 : G.IsAncestralIn ∅ C₀ := ⟨Finset.empty_subset _, fun _ _ _ hy => absurd hy
      (Finset.notMem_empty _)⟩
    have e2 := CausalModel.Q_marginal_ancestral M₂ h0 o
    have e1 := CausalModel.Q_marginal_ancestral M₁ h0 o
    rw [Finset.sdiff_empty] at e1 e2
    rw [sumOver_sub, e2, e1, M₂.Q_empty, M₁.Q_empty, sub_self]

lemma linT_le_ancSub (C₀ : Finset V) : linT G D C₀ ≤ ancSub G D C₀ :=
  linT_le _ (fun M₁ M₂ _ _ => diff_mem_ancSub C₀ M₁ M₂)

/-- Two positive external realisations differ by an element of `linT`. -/
lemma extReal_diff_mem_linT {C₀ : Finset V} (R₁ R₂ : ExtReal G D C₀)
    (h₁ : ∀ o, 0 < R₁.Q C₀ o) (h₂ : ∀ o, 0 < R₂.Q C₀ o) :
    R₂.Q C₀ - R₁.Q C₀ ∈ linT G D C₀ := by
  have hu := uniformModel_isPositive (G := G) (D := D)
  have := diff_mem_linT (surgery_isPositive hu R₁ h₁) (surgery_isPositive hu R₂ h₂) C₀
  have e : (surgery (uniformModel G D) C₀ R₂).Q C₀ - (surgery (uniformModel G D) C₀ R₁).Q C₀ =
      R₂.Q C₀ - R₁.Q C₀ := by
    funext o; simp only [Pi.sub_apply, surgery_Q_block]
  rwa [e] at this

end AncSub

/-! ## Part H2: the reduction theorem -/

section Reduction

variable {J : Type} [Fintype J]

/-- **Ball realisation from an onto derivative.** -/
theorem ball_of_fderiv_onto (C₀ : Finset V) (F : (J → ℝ) → (ObsAssign D → ℝ)) (θ₀ : J → ℝ)
    (hF : ContDiff ℝ 1 F) (W : Set (J → ℝ)) (hW : W ∈ 𝓝 θ₀)
    (hreal : ∀ θ ∈ W, ∃ R : ExtReal G D C₀, (∀ o, 0 < R.Q C₀ o) ∧ ∀ o, R.Q C₀ o = F θ o)
    (honto : ∀ δ ∈ ancSub G D C₀, ∃ v, fderiv ℝ F θ₀ v = δ) :
    ∃ ρ > 0, ∀ q : ObsAssign D → ℝ, q - F θ₀ ∈ ancSub G D C₀ → ‖q - F θ₀‖ < ρ →
      ∃ R : ExtReal G D C₀, (∀ o, 0 < R.Q C₀ o) ∧ ∀ o, R.Q C₀ o = q o := by
  set K := ancSub G D C₀
  obtain ⟨K', hK⟩ := Submodule.exists_isCompl K
  let Pl : (ObsAssign D → ℝ) →ₗ[ℝ] K := Submodule.projectionOnto K K' hK
  let P : (ObsAssign D → ℝ) →L[ℝ] K := LinearMap.toContinuousLinearMap Pl
  have hP : ∀ x (hx : x ∈ K), P x = ⟨x, hx⟩ := fun x hx =>
    Submodule.projectionOnto_apply_of_mem_left hK hx
  set L := fderiv ℝ F θ₀
  have hL : HasStrictFDerivAt F L θ₀ := hF.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero
  let g : (J → ℝ) → K := fun θ => P (F θ - F θ₀)
  have hg : HasStrictFDerivAt g (P.comp L) θ₀ :=
    P.hasStrictFDerivAt.comp θ₀ (hL.sub_const (F θ₀))
  have hrange : (P.comp L).range = ⊤ := by
    refine LinearMap.range_eq_top.2 ?_
    rintro ⟨k, hk⟩
    obtain ⟨v, hv⟩ := honto k hk
    refine ⟨v, ?_⟩
    show P (L v) = ⟨k, hk⟩
    rw [hv]; exact hP k hk
  have hmap := hg.map_nhds_eq_of_surj hrange
  have himg : g '' W ∈ 𝓝 (g θ₀) := by rw [← hmap]; exact Filter.image_mem_map hW
  have hg0 : g θ₀ = 0 := by
    show P (F θ₀ - F θ₀) = 0
    rw [sub_self, map_zero]
  rw [hg0] at himg
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp himg
  obtain ⟨R₀, hR₀pos, hR₀⟩ := hreal θ₀ (mem_of_mem_nhds hW)
  refine ⟨ρ, hρ, fun q hq hqρ => ?_⟩
  have hk : (⟨q - F θ₀, hq⟩ : K) ∈ Metric.ball (0 : K) ρ := by
    rw [Metric.mem_ball, dist_zero_right]; exact hqρ
  obtain ⟨θ, hθW, hθ⟩ := hball hk
  obtain ⟨R, hRpos, hR⟩ := hreal θ hθW
  have hdiff : F θ - F θ₀ ∈ K := by
    have := linT_le_ancSub C₀ (extReal_diff_mem_linT R₀ R hR₀pos hRpos)
    have e : R.Q C₀ - R₀.Q C₀ = F θ - F θ₀ := by
      funext o; simp only [Pi.sub_apply, hR, hR₀]
    rwa [e] at this
  have e2 : F θ - F θ₀ = q - F θ₀ := by
    have h1 : g θ = ⟨F θ - F θ₀, hdiff⟩ := hP _ hdiff
    have := h1.symm.trans hθ
    exact congrArg Subtype.val this
  refine ⟨R, hRpos, fun o => ?_⟩
  rw [hR]
  have := congrFun e2 o
  simp only [Pi.sub_apply] at this
  linarith

/-- **`linT = ancSub` and linear realisability near the certificate point.** -/
theorem linRealisable_near (C₀ : Finset V) (F : (J → ℝ) → (ObsAssign D → ℝ)) (θ₀ : J → ℝ)
    (hF : ContDiff ℝ 1 F) (W : Set (J → ℝ)) (hW : W ∈ 𝓝 θ₀)
    (hreal : ∀ θ ∈ W, ∃ R : ExtReal G D C₀, (∀ o, 0 < R.Q C₀ o) ∧ ∀ o, R.Q C₀ o = F θ o)
    (honto : ∀ δ ∈ ancSub G D C₀, ∃ v, fderiv ℝ F θ₀ v = δ) :
    linT G D C₀ = ancSub G D C₀ ∧ ∃ ρ > 0, ∀ M₁ : CausalModel G D,
      ‖M₁.Q C₀ - F θ₀‖ < ρ → LinRealisable M₁ C₀ := by
  obtain ⟨ρ, hρ, hball⟩ := ball_of_fderiv_onto C₀ F θ₀ hF W hW hreal honto
  obtain ⟨R₀, hR₀pos, hR₀⟩ := hreal θ₀ (mem_of_mem_nhds hW)
  have hu := uniformModel_isPositive (G := G) (D := D)
  have hM₀pos := surgery_isPositive hu R₀ hR₀pos
  have hM₀Q : ∀ o, (surgery (uniformModel G D) C₀ R₀).Q C₀ o = F θ₀ o := fun o => by
    rw [surgery_Q_block, hR₀]
  -- realisability of every direction at any model close to `F θ₀`
  have key : ∀ M₁ : CausalModel G D, ‖M₁.Q C₀ - F θ₀‖ < ρ / 2 →
      ∀ δ ∈ ancSub G D C₀, ∃ ε : ℝ, ε ≠ 0 ∧ ∃ R : ExtReal G D C₀, (∀ o, 0 < R.Q C₀ o) ∧
        ∀ o, R.Q C₀ o = M₁.Q C₀ o + ε * δ o := by
    intro M₁ hM₁ δ hδ
    have hM₁K : M₁.Q C₀ - F θ₀ ∈ ancSub G D C₀ := by
      have := diff_mem_ancSub C₀ (surgery (uniformModel G D) C₀ R₀) M₁
      have e : M₁.Q C₀ - (surgery (uniformModel G D) C₀ R₀).Q C₀ = M₁.Q C₀ - F θ₀ := by
        funext o; simp only [Pi.sub_apply, hM₀Q]
      rwa [e] at this
    set ε : ℝ := ρ / (4 * (‖δ‖ + 1)) with hε
    have hεpos : 0 < ε := by positivity
    refine ⟨ε, hεpos.ne', ?_⟩
    let q : ObsAssign D → ℝ := fun o => M₁.Q C₀ o + ε * δ o
    have hqK : q - F θ₀ ∈ ancSub G D C₀ := by
      have e : q - F θ₀ = (M₁.Q C₀ - F θ₀) + ε • δ := by
        funext o; simp only [q, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [e]; exact Submodule.add_mem _ hM₁K (Submodule.smul_mem _ ε hδ)
    have hqn : ‖q - F θ₀‖ < ρ := by
      have e : q - F θ₀ = (M₁.Q C₀ - F θ₀) + ε • δ := by
        funext o; simp only [q, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [e]
      have h1 : ‖ε • δ‖ ≤ ρ / 4 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hεpos, hε]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [norm_nonneg δ]
      calc ‖(M₁.Q C₀ - F θ₀) + ε • δ‖ ≤ ‖M₁.Q C₀ - F θ₀‖ + ‖ε • δ‖ := norm_add_le _ _
        _ < ρ := by linarith
    obtain ⟨R, hRpos, hR⟩ := hball q hqK hqn
    exact ⟨R, hRpos, hR⟩
  have heq : linT G D C₀ = ancSub G D C₀ := by
    refine le_antisymm (linT_le_ancSub C₀) (fun δ hδ => ?_)
    have h0 : ‖(surgery (uniformModel G D) C₀ R₀).Q C₀ - F θ₀‖ < ρ / 2 := by
      have : (surgery (uniformModel G D) C₀ R₀).Q C₀ - F θ₀ = 0 := by
        funext o; simp only [Pi.sub_apply, hM₀Q, sub_self, Pi.zero_apply]
      rw [this, norm_zero]; positivity
    obtain ⟨ε, hε, R, hRpos, hR⟩ := key _ h0 δ hδ
    exact mem_linT_of_realised hM₀pos hε R hRpos hR
  refine ⟨heq, ρ / 2, by positivity, fun M₁ hM₁ δ hδ => ?_⟩
  rw [heq] at hδ
  exact key M₁ hM₁ δ hδ

end Reduction



set_option maxHeartbeats 800000 in
/-- A derivative is read off from an exact quadratic expansion along a line (as in
`ColliderLaw.fderiv_of_line`). -/
lemma fderiv_of_line {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {f : E' → F'} {f' : E' →L[ℝ] F'} {x d : E'} {a : F'} (hf : HasFDerivAt f f' x)
    (h : ∀ r : ℝ, f (x + r • d) = f x + r • a) : f' d = a := by
  have hl : HasDerivAt (fun r : ℝ => x + r • d) d 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
    rw [one_smul] at this
    exact this
  have hf0 : HasFDerivAt f f' (x + (0 : ℝ) • d) := by rw [zero_smul, add_zero]; exact hf
  have h1 : HasDerivAt (fun r : ℝ => f (x + r • d)) (f' d) 0 := hf0.comp_hasDerivAt 0 hl
  have h2 : HasDerivAt (fun r : ℝ => f x + r • a) a 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add (f x)
    simpa using this
  rw [show (fun r : ℝ => f (x + r • d)) = fun r => f x + r • a from funext h] at h1
  exact h1.unique h2

/-! ## Part H3: affine parametrisations of external realisations

A certificate point is a strictly positive table `r₀` (mechanisms, all vertices) and prior `ν₀` on a
fixed latent alphabet `E`, plus mechanism directions `rd j` (each touching one vertex `vj j`),
local and summing to zero.  `Fp θ` is the block c-factor at `r₀ + Σ θ_j rd_j`. -/

section Param

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] {J : Type} [Fintype J]
  [DecidableEq J]

/-- Certificate data on the block `C₀`. -/
structure ParamData (G : SemiMarkovianGraph V U) (D : ObsDomain V) (C₀ : Finset V) (E J : Type)
    [Fintype E] where
  r₀ : V → ObsAssign D → (U → E) → ℝ
  ν₀ : U → E → ℝ
  vj : J → V
  rd : J → ObsAssign D → (U → E) → ℝ
  r₀_pos : ∀ v o y, 0 < r₀ v o y
  ν₀_pos : ∀ u e, 0 < ν₀ u e
  ν₀_sum : ∀ u, ∑ e, ν₀ u e = 1
  r₀_local : ∀ v ∈ C₀, ∀ (o₁ o₂ : ObsAssign D) (y₁ y₂ : U → E), o₁ v = o₂ v →
    (∀ w, G.dir w v → o₁ w = o₂ w) → (∀ u, G.uHasChild u v → y₁ u = y₂ u) →
    r₀ v o₁ y₁ = r₀ v o₂ y₂
  r₀_sum : ∀ v ∈ C₀, ∀ (o : ObsAssign D) (y : U → E),
    ∑ x : D.Dom v, r₀ v (Function.update o v x) y = 1
  rd_local : ∀ j (o₁ o₂ : ObsAssign D) (y₁ y₂ : U → E), o₁ (vj j) = o₂ (vj j) →
    (∀ w, G.dir w (vj j) → o₁ w = o₂ w) → (∀ u, G.uHasChild u (vj j) → y₁ u = y₂ u) →
    rd j o₁ y₁ = rd j o₂ y₂
  rd_sum : ∀ j (o : ObsAssign D) (y : U → E),
    ∑ x : D.Dom (vj j), rd j (Function.update o (vj j) x) y = 0

namespace ParamData

variable {C₀ : Finset V} (P : ParamData G D C₀ E J)

/-- The perturbed mechanism table. -/
noncomputable def rθ (θ : J → ℝ) (v : V) (o : ObsAssign D) (y : U → E) : ℝ :=
  P.r₀ v o y + ∑ j, (if P.vj j = v then θ j * P.rd j o y else 0)

/-- The block c-factor along the parametrisation. -/
noncomputable def F (θ : J → ℝ) (o : ObsAssign D) : ℝ :=
  ∑ y : U → E, (∏ v ∈ C₀, P.rθ θ v o y) * ∏ u : U, P.ν₀ u (y u)

/-- The Jacobian column of direction `j`. -/
noncomputable def col (j : J) (o : ObsAssign D) : ℝ :=
  if P.vj j ∈ C₀ then
    ∑ y : U → E, (P.rd j o y * ∏ v ∈ C₀.erase (P.vj j), P.r₀ v o y) * ∏ u : U, P.ν₀ u (y u)
  else 0

lemma rθ_zero : P.rθ 0 = P.r₀ := by
  funext v o y; simp [rθ]

lemma contDiff_F : ContDiff ℝ 1 P.F := by
  rw [contDiff_pi]
  intro o
  unfold F
  refine ContDiff.sum fun y _ => ContDiff.mul ?_ contDiff_const
  refine contDiff_prod fun v _ => ?_
  unfold rθ
  refine contDiff_const.add (ContDiff.sum fun j _ => ?_)
  by_cases h : P.vj j = v
  · simp only [h, ite_true]
    exact (contDiff_apply ℝ (fun _ => ℝ) j).mul contDiff_const
  · simp only [h, ite_false]; exact contDiff_const

/-- Along a single direction the c-factor is exactly affine. -/
lemma F_line (j : J) (r : ℝ) : P.F (0 + r • Pi.single j 1) = P.F 0 + r • P.col j := by
  funext o
  simp only [F, col, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_add]
  have hr : ∀ v y, P.rθ (r • Pi.single j 1) v o y =
      P.r₀ v o y + (if P.vj j = v then r * P.rd j o y else 0) := by
    intro v y
    simp only [rθ, Pi.smul_apply, smul_eq_mul]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; split_ifs <;> simp [Pi.single_apply, hb]
    · simp
  have h0 : ∀ v y, P.rθ 0 v o y = P.r₀ v o y := fun v y => by rw [rθ_zero]
  simp only [hr, h0]
  split_ifs with hj
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro y _
    rw [← Finset.mul_prod_erase C₀ _ hj, ← Finset.mul_prod_erase C₀ (fun v => P.r₀ v o y) hj]
    have : ∏ v ∈ C₀.erase (P.vj j), (P.r₀ v o y + if P.vj j = v then r * P.rd j o y else 0) =
        ∏ v ∈ C₀.erase (P.vj j), P.r₀ v o y :=
      Finset.prod_congr rfl (fun v hv => by
        rw [if_neg (fun h => (Finset.mem_erase.mp hv).1 h.symm), add_zero])
    rw [this, if_pos rfl]; ring
  · have : ∀ y, ∏ v ∈ C₀, (P.r₀ v o y + if P.vj j = v then r * P.rd j o y else 0) =
        ∏ v ∈ C₀, P.r₀ v o y := fun y =>
      Finset.prod_congr rfl (fun v hv => by
        have : P.vj j ≠ v := fun h => hj (by rw [h]; exact hv)
        rw [if_neg this, add_zero])
    simp only [this, mul_zero, add_zero]

/-- The derivative at `0` is the column combination. -/
lemma fderiv_F (a : J → ℝ) : fderiv ℝ P.F 0 a = ∑ j, a j • P.col j := by
  have hd : HasFDerivAt P.F (fderiv ℝ P.F 0) 0 :=
    (P.contDiff_F.differentiable one_ne_zero _).hasFDerivAt
  have hcol : ∀ j, fderiv ℝ P.F 0 (Pi.single j 1) = P.col j := fun j =>
    fderiv_of_line hd (fun r => by rw [F_line])
  have ha : a = ∑ j, a j • Pi.single j (1 : ℝ) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [ha]
  rw [map_sum]
  simp only [map_smul, hcol]

/-- The perturbed external realisation, for `θ` with positive tables. -/
noncomputable def ext (θ : J → ℝ) (hθ : ∀ v o y, 0 < P.rθ θ v o y) : ExtReal G D C₀ where
  E := E
  finE := inferInstance
  decE := inferInstance
  neE := inferInstance
  ν := P.ν₀
  ν_nonneg := fun u e => (P.ν₀_pos u e).le
  ν_sum := P.ν₀_sum
  r := P.rθ θ
  r_nonneg := fun v o y => (hθ v o y).le
  r_local := fun v hv o₁ o₂ y₁ y₂ h1 h2 h3 => by
    unfold rθ
    rw [P.r₀_local v hv o₁ o₂ y₁ y₂ h1 h2 h3]
    congr 1
    apply Finset.sum_congr rfl; intro j _
    split_ifs with hj
    · subst hj; rw [P.rd_local j o₁ o₂ y₁ y₂ h1 h2 h3]
    · rfl
  r_sum := fun v hv o y => by
    unfold rθ
    rw [Finset.sum_add_distrib, P.r₀_sum v hv o y, Finset.sum_comm]
    have : ∀ j, ∑ x : D.Dom v, (if P.vj j = v then θ j * P.rd j (Function.update o v x) y
        else 0) = 0 := by
      intro j
      split_ifs with hj
      · subst hj; rw [← Finset.mul_sum, P.rd_sum j o y, mul_zero]
      · simp
    simp only [this, Finset.sum_const_zero, add_zero]

lemma ext_Q (θ : J → ℝ) (hθ : ∀ v o y, 0 < P.rθ θ v o y) (o : ObsAssign D) :
    (P.ext θ hθ).Q C₀ o = P.F θ o := rfl

lemma ext_pos (θ : J → ℝ) (hθ : ∀ v o y, 0 < P.rθ θ v o y) (o : ObsAssign D) :
    0 < (P.ext θ hθ).Q C₀ o := by
  rw [ext_Q]
  unfold F
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro y _
  exact mul_pos (Finset.prod_pos fun v _ => hθ v o y)
    (Finset.prod_pos fun u _ => P.ν₀_pos u (y u))

/-- Near `θ = 0` all tables stay positive. -/
lemma eventually_pos : ∀ᶠ θ in 𝓝 (0 : J → ℝ), ∀ v o y, 0 < P.rθ θ v o y := by
  have hc : ∀ v o y, Continuous fun θ : J → ℝ => P.rθ θ v o y := by
    intro v o y
    unfold rθ
    refine continuous_const.add (continuous_finsetSum _ fun j _ => ?_)
    split_ifs
    · exact (continuous_apply j).mul continuous_const
    · exact continuous_const
  have h1 : ∀ v o y, ∀ᶠ θ in 𝓝 (0 : J → ℝ), 0 < P.rθ θ v o y := by
    intro v o y
    have : 0 < P.rθ 0 v o y := by rw [rθ_zero]; exact P.r₀_pos v o y
    exact (hc v o y).continuousAt.eventually (lt_mem_nhds this)
  simp only [Filter.eventually_all]
  exact h1

/-- **The certificate theorem.**  If the Jacobian columns span `ancSub` (every structural direction
is a combination of the columns), then `linT = ancSub` and linear realisability holds at every model
whose block lies within some `ρ > 0` of the certificate point `F 0`. -/
theorem certificate (honto : ∀ δ ∈ ancSub G D C₀, ∃ a : J → ℝ, ∑ j, a j • P.col j = δ) :
    linT G D C₀ = ancSub G D C₀ ∧ ∃ ρ > 0, ∀ M₁ : CausalModel G D,
      ‖M₁.Q C₀ - P.F 0‖ < ρ → LinRealisable M₁ C₀ := by
  refine linRealisable_near C₀ P.F 0 P.contDiff_F {θ | ∀ v o y, 0 < P.rθ θ v o y}
    P.eventually_pos (fun θ hθ => ⟨P.ext θ hθ, P.ext_pos θ hθ, P.ext_Q θ hθ⟩) (fun δ hδ => ?_)
  obtain ⟨a, ha⟩ := honto δ hδ
  exact ⟨a, by rw [fderiv_F, ha]⟩

end ParamData

end Param


/-! ## Part H4: binary certificates on full districts (`C₀ = V`, no outside parents)

All observed domains are `Fin 2`, latents range over `Fin k`.  The certificate point has mechanism
`P(x_v = 0 | pa, latents) = g v o y ∈ (0,1)` and uniform priors; direction `j` adds `±1` on one
cell of the table of `vj j`.  The exact Jacobian columns `colQ` are rational, and the identity
`Σ_j sol x j · colQ j = e_x − e_0` (for every assignment `x ≠ 0`) is checked by `decide +kernel`
(kernel evaluation over `ℚ`; no `native_decide`).  Then the columns span all total-mass-zero
directions, i.e. `ancSub`, and `ParamData.certificate` applies. -/

section BinCert

/-- All-binary domains. -/
abbrev D2 (n : ℕ) : ObsDomain (Fin n) where
  Dom _ := Fin 2
  fin _ := inferInstance
  dec _ := inferInstance
  nonempty _ := ⟨0⟩

def bern (p : ℚ) (x : Fin 2) : ℚ := if x = 0 then p else 1 - p
def sgn2 (x : Fin 2) : ℚ := if x = 0 then 1 else -1

lemma sum_bern (p : ℚ) : ∑ x : Fin 2, bern p x = 1 := by simp [bern, Fin.sum_univ_two]
lemma sum_sgn2 : ∑ x : Fin 2, sgn2 x = 0 := by simp [sgn2, Fin.sum_univ_two]

variable {n m : ℕ} (G : SemiMarkovianGraph (Fin n) (Fin m)) (k Jn : ℕ) [NeZero k]

/-- Certificate data for a full binary district. -/
structure BinCert where
  g : Fin n → ObsAssign (D2 n) → (Fin m → Fin k) → ℚ
  vj : Fin Jn → Fin n
  cell : Fin Jn → ObsAssign (D2 n) → (Fin m → Fin k) → Bool
  g_range : ∀ v o y, 0 < g v o y ∧ g v o y < 1
  g_loc : ∀ v (o₁ o₂ : ObsAssign (D2 n)) (y₁ y₂ : Fin m → Fin k),
    (∀ w, G.dir w v → o₁ w = o₂ w) → (∀ u, G.uHasChild u v → y₁ u = y₂ u) →
    g v o₁ y₁ = g v o₂ y₂
  cell_loc : ∀ j (o₁ o₂ : ObsAssign (D2 n)) (y₁ y₂ : Fin m → Fin k),
    (∀ w, G.dir w (vj j) → o₁ w = o₂ w) → (∀ u, G.uHasChild u (vj j) → y₁ u = y₂ u) →
    cell j o₁ y₁ = cell j o₂ y₂

namespace BinCert

variable {G k Jn} (B : BinCert G k Jn)

/-- The rational Jacobian column of direction `j`. -/
def colQ (j : Fin Jn) (o : ObsAssign (D2 n)) : ℚ :=
  ∑ y : Fin m → Fin k, ((if B.cell j o y then sgn2 (o (B.vj j)) else 0) *
    ∏ v ∈ Finset.univ.erase (B.vj j), bern (B.g v o y) (o v)) * ∏ _u : Fin m, (1 / (k : ℚ))

lemma g_update (v : Fin n) (o : ObsAssign (D2 n)) (x : (D2 n).Dom v) (y : Fin m → Fin k) :
    B.g v (Function.update o v x) y = B.g v o y := by
  apply B.g_loc v _ _ y y _ (fun _ _ => rfl)
  intro w hw
  have hwv : w ≠ v := fun h => not_dir_self G v (h ▸ hw)
  exact Function.update_of_ne hwv x o

lemma cell_update (j : Fin Jn) (o : ObsAssign (D2 n)) (x : (D2 n).Dom (B.vj j))
    (y : Fin m → Fin k) : B.cell j (Function.update o (B.vj j) x) y = B.cell j o y := by
  apply B.cell_loc j _ _ y y _ (fun _ _ => rfl)
  intro w hw
  have hwv : w ≠ B.vj j := fun h => not_dir_self G _ (h ▸ hw)
  exact Function.update_of_ne hwv x o

/-- The certificate as `ParamData`. -/
noncomputable def toParam : ParamData G (D2 n) Finset.univ (Fin k) (Fin Jn) where
  r₀ v o y := (bern (B.g v o y) (o v) : ℝ)
  ν₀ _ _ := 1 / (k : ℝ)
  vj := B.vj
  rd j o y := if B.cell j o y then (sgn2 (o (B.vj j)) : ℝ) else 0
  r₀_pos v o y := by
    have := B.g_range v o y
    have h : 0 < bern (B.g v o y) (o v) := by
      unfold bern; split_ifs <;> linarith
    exact_mod_cast h
  ν₀_pos _ _ := by
    have : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
    positivity
  ν₀_sum _ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
    field_simp
  r₀_local v _ o₁ o₂ y₁ y₂ h1 h2 h3 := by
    show (bern (B.g v o₁ y₁) (o₁ v) : ℝ) = bern (B.g v o₂ y₂) (o₂ v)
    rw [B.g_loc v o₁ o₂ y₁ y₂ h2 h3, show o₁ v = o₂ v from h1]
  r₀_sum v _ o y := by
    show ∑ x : (D2 n).Dom v,
      (bern (B.g v (Function.update o v x) y) (Function.update o v x v) : ℝ) = 1
    simp only [B.g_update, Function.update_self]
    have h := congrArg (fun q : ℚ => (q : ℝ)) (sum_bern (B.g v o y))
    simp only [Rat.cast_sum, Rat.cast_one] at h
    exact h
  rd_local j o₁ o₂ y₁ y₂ h1 h2 h3 := by
    show (if B.cell j o₁ y₁ then (sgn2 (o₁ (B.vj j)) : ℝ) else 0) =
      if B.cell j o₂ y₂ then (sgn2 (o₂ (B.vj j)) : ℝ) else 0
    rw [B.cell_loc j o₁ o₂ y₁ y₂ h2 h3, show o₁ (B.vj j) = o₂ (B.vj j) from h1]
  rd_sum j o y := by
    show ∑ x : (D2 n).Dom (B.vj j), (if B.cell j (Function.update o (B.vj j) x) y then
      (sgn2 (Function.update o (B.vj j) x (B.vj j)) : ℝ) else 0) = 0
    simp only [B.cell_update, Function.update_self]
    split_ifs
    · have h := congrArg (fun q : ℚ => (q : ℝ)) sum_sgn2
      simp only [Rat.cast_sum, Rat.cast_zero] at h
      exact h
    · simp

lemma col_eq (j : Fin Jn) (o : ObsAssign (D2 n)) : B.toParam.col j o = (B.colQ j o : ℝ) := by
  simp only [ParamData.col, toParam, colQ, Finset.mem_univ, ite_true]
  push_cast
  apply Finset.sum_congr rfl; intro y _
  split_ifs <;> simp

/-- **Certificate theorem for full binary districts.**  If the rational identity `hcert` holds
(checked by kernel evaluation), then the realisable set of `Q[V]` is full-dimensional
(`linT = ancSub`) and linear realisability holds on a neighbourhood of the certificate point. -/
theorem certify (N : ℕ) (xs : Fin (N + 1) → ObsAssign (D2 n)) (hxs : Function.Bijective xs)
    (sol : Fin N → Fin Jn → ℚ)
    (hcert : ∀ x : Fin N, ∀ o : ObsAssign (D2 n), ∑ j, sol x j * B.colQ j o =
      (if o = xs x.succ then 1 else 0) - (if o = xs 0 then 1 else 0)) :
    linT G (D2 n) Finset.univ = ancSub G (D2 n) Finset.univ ∧ ∃ ρ > 0,
      ∀ M₁ : CausalModel G (D2 n), ‖M₁.Q Finset.univ - B.toParam.F 0‖ < ρ →
        LinRealisable M₁ Finset.univ := by
  refine B.toParam.certificate (fun δ hδ => ?_)
  have hsum : ∑ o : ObsAssign (D2 n), δ o = 0 := by
    have h := hδ.2 (xs 0)
    unfold sumOver at h
    rw [← h]
    symm
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext o; simp [AgreeOn]
  have hsum' : δ (xs 0) + ∑ x : Fin N, δ (xs x.succ) = 0 := by
    rw [← Fin.sum_univ_succ (f := fun i => δ (xs i)), ← hsum]
    exact Function.Bijective.sum_comp hxs (fun o => δ o)
  refine ⟨fun j => ∑ x : Fin N, δ (xs x.succ) * (sol x j : ℝ), ?_⟩
  funext o
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hc : ∀ x : Fin N, ∑ j, δ (xs x.succ) * (sol x j : ℝ) * (B.colQ j o : ℝ) =
      δ (xs x.succ) * ((if o = xs x.succ then 1 else 0) - (if o = xs 0 then 1 else 0)) := by
    intro x
    have := congrArg (fun q : ℚ => (q : ℝ)) (hcert x o)
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_sub, apply_ite (fun q : ℚ => (q : ℝ)), Rat.cast_one,
      Rat.cast_zero] at this
    rw [← this, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  simp only [hc]
  obtain ⟨i, rfl⟩ := hxs.2 o
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  · have hne : ∀ x : Fin N, xs 0 ≠ xs x.succ := fun x h =>
      Fin.succ_ne_zero x (hxs.1 h).symm
    simp only [hne, ite_false, ite_true, zero_sub, mul_neg, mul_one, Finset.sum_neg_distrib]
    linarith
  · have hne : xs i'.succ ≠ xs 0 := fun h => Fin.succ_ne_zero i' (hxs.1 h)
    have hinj : ∀ x : Fin N, (xs i'.succ = xs x.succ) ↔ x = i' := fun x =>
      ⟨fun h => Fin.succ_injective _ (hxs.1 h).symm, fun h => h ▸ rfl⟩
    simp only [hne, ite_false, sub_zero, hinj, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end BinCert

end BinCert



/-! ### General binary certificates (block `C₀ ⊆ V`, outside parents allowed)

The structural hull is cut out by explicit constraint rows: for an ancestral `A` and two
assignments agreeing on `A ∪ pa A`, the row `[agree(o', o₁)] − [agree(o', o₂)]` (on
`univ \ (C₀ \ A)`) kills every `δ ∈ ancSub`; the total-mass rows `[agree(o', o₃)]` (on
`univ \ C₀`) too.  The certificate is a matrix `Λ` (coefficients of `δ`) and `W` with
`Σ_j Λ_j(o') col_j(o) − [o = o'] = Σ_i W(o,i) K_i(o')`, checked by `decide +kernel`. -/

section GenCert

variable {n m : ℕ} (G : SemiMarkovianGraph (Fin n) (Fin m)) (C₀ : Finset (Fin n)) (k Jn : ℕ)
  [NeZero k]

/-- Certificate tables for a block `C₀`. -/
structure GenCert where
  g : Fin n → ObsAssign (D2 n) → (Fin m → Fin k) → ℚ
  vj : Fin Jn → Fin n
  cell : Fin Jn → ObsAssign (D2 n) → (Fin m → Fin k) → Bool
  g_range : ∀ v o y, 0 < g v o y ∧ g v o y < 1
  g_loc : ∀ v (o₁ o₂ : ObsAssign (D2 n)) (y₁ y₂ : Fin m → Fin k),
    (∀ w, G.dir w v → o₁ w = o₂ w) → (∀ u, G.uHasChild u v → y₁ u = y₂ u) →
    g v o₁ y₁ = g v o₂ y₂
  cell_loc : ∀ j (o₁ o₂ : ObsAssign (D2 n)) (y₁ y₂ : Fin m → Fin k),
    (∀ w, G.dir w (vj j) → o₁ w = o₂ w) → (∀ u, G.uHasChild u (vj j) → y₁ u = y₂ u) →
    cell j o₁ y₁ = cell j o₂ y₂
  vj_mem : ∀ j, vj j ∈ C₀

namespace GenCert

variable {G C₀ k Jn} (B : GenCert G C₀ k Jn)

def colQ (j : Fin Jn) (o : ObsAssign (D2 n)) : ℚ :=
  ∑ y : Fin m → Fin k, ((if B.cell j o y then sgn2 (o (B.vj j)) else 0) *
    ∏ v ∈ C₀.erase (B.vj j), bern (B.g v o y) (o v)) * ∏ _u : Fin m, (1 / (k : ℚ))

lemma g_update (v : Fin n) (o : ObsAssign (D2 n)) (x : (D2 n).Dom v) (y : Fin m → Fin k) :
    B.g v (Function.update o v x) y = B.g v o y := by
  apply B.g_loc v _ _ y y _ (fun _ _ => rfl)
  intro w hw
  have hwv : w ≠ v := fun h => not_dir_self G v (h ▸ hw)
  exact Function.update_of_ne hwv x o

lemma cell_update (j : Fin Jn) (o : ObsAssign (D2 n)) (x : (D2 n).Dom (B.vj j))
    (y : Fin m → Fin k) : B.cell j (Function.update o (B.vj j) x) y = B.cell j o y := by
  apply B.cell_loc j _ _ y y _ (fun _ _ => rfl)
  intro w hw
  have hwv : w ≠ B.vj j := fun h => not_dir_self G _ (h ▸ hw)
  exact Function.update_of_ne hwv x o

noncomputable def toParam : ParamData G (D2 n) C₀ (Fin k) (Fin Jn) where
  r₀ v o y := (bern (B.g v o y) (o v) : ℝ)
  ν₀ _ _ := 1 / (k : ℝ)
  vj := B.vj
  rd j o y := if B.cell j o y then (sgn2 (o (B.vj j)) : ℝ) else 0
  r₀_pos v o y := by
    have := B.g_range v o y
    have h : 0 < bern (B.g v o y) (o v) := by
      unfold bern; split_ifs <;> linarith
    exact_mod_cast h
  ν₀_pos _ _ := by
    have : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
    positivity
  ν₀_sum _ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
    field_simp
  r₀_local v _ o₁ o₂ y₁ y₂ h1 h2 h3 := by
    show (bern (B.g v o₁ y₁) (o₁ v) : ℝ) = bern (B.g v o₂ y₂) (o₂ v)
    rw [B.g_loc v o₁ o₂ y₁ y₂ h2 h3, show o₁ v = o₂ v from h1]
  r₀_sum v _ o y := by
    show ∑ x : (D2 n).Dom v,
      (bern (B.g v (Function.update o v x) y) (Function.update o v x v) : ℝ) = 1
    simp only [B.g_update, Function.update_self]
    have h := congrArg (fun q : ℚ => (q : ℝ)) (sum_bern (B.g v o y))
    simp only [Rat.cast_sum, Rat.cast_one] at h
    exact h
  rd_local j o₁ o₂ y₁ y₂ h1 h2 h3 := by
    show (if B.cell j o₁ y₁ then (sgn2 (o₁ (B.vj j)) : ℝ) else 0) =
      if B.cell j o₂ y₂ then (sgn2 (o₂ (B.vj j)) : ℝ) else 0
    rw [B.cell_loc j o₁ o₂ y₁ y₂ h2 h3, show o₁ (B.vj j) = o₂ (B.vj j) from h1]
  rd_sum j o y := by
    show ∑ x : (D2 n).Dom (B.vj j), (if B.cell j (Function.update o (B.vj j) x) y then
      (sgn2 (Function.update o (B.vj j) x (B.vj j)) : ℝ) else 0) = 0
    simp only [B.cell_update, Function.update_self]
    split_ifs
    · have h := congrArg (fun q : ℚ => (q : ℝ)) sum_sgn2
      simp only [Rat.cast_sum, Rat.cast_zero] at h
      exact h
    · simp

lemma col_eq (j : Fin Jn) (o : ObsAssign (D2 n)) : B.toParam.col j o = (B.colQ j o : ℝ) := by
  simp only [ParamData.col, toParam, colQ, B.vj_mem j, ite_true]
  push_cast
  apply Finset.sum_congr rfl; intro y _
  split_ifs <;> simp

/-- Indicator of agreement on `S`, as a rational. -/
def agreeQ (S : Finset (Fin n)) (o' o : ObsAssign (D2 n)) : ℚ :=
  if AgreeOn S o' o then 1 else 0

lemma sumOver_eq_agree (Z : Finset (Fin n)) (δ : ObsAssign (D2 n) → ℝ) (o : ObsAssign (D2 n)) :
    sumOver Z δ o = ∑ o', ((agreeQ (Finset.univ \ Z) o' o : ℚ) : ℝ) * δ o' := by
  unfold sumOver agreeQ
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl; intro o' _
  split_ifs <;> simp

/-- **General certificate theorem.**  Constraint rows: `rA i` ancestral with assignments
`r1 i`, `r2 i` agreeing on `rA i ∪ pa (rA i)`; total-mass rows at every assignment. -/
theorem certify (R : ℕ) (rA : Fin R → Finset (Fin n)) (r1 r2 : Fin R → ObsAssign (D2 n))
    (hA : ∀ i, G.IsAncestralIn (rA i) C₀)
    (h12 : ∀ i, (∀ v ∈ rA i, r1 i v = r2 i v) ∧ ∀ v ∈ rA i, ∀ w, G.dir w v → r1 i w = r2 i w)
    (Λ : Fin Jn → ObsAssign (D2 n) → ℚ) (W : ObsAssign (D2 n) → Fin R → ℚ)
    (W₀ : ObsAssign (D2 n) → ObsAssign (D2 n) → ℚ)
    (hcert : ∀ o o' : ObsAssign (D2 n), ∑ j, Λ j o' * B.colQ j o - (if o = o' then 1 else 0) =
      ∑ i, W o i * (agreeQ (Finset.univ \ (C₀ \ rA i)) o' (r1 i) -
        agreeQ (Finset.univ \ (C₀ \ rA i)) o' (r2 i)) +
      ∑ o₃, W₀ o o₃ * agreeQ (Finset.univ \ C₀) o' o₃) :
    linT G (D2 n) C₀ = ancSub G (D2 n) C₀ ∧ ∃ ρ > 0,
      ∀ M₁ : CausalModel G (D2 n), ‖M₁.Q C₀ - B.toParam.F 0‖ < ρ → LinRealisable M₁ C₀ := by
  refine B.toParam.certificate (fun δ hδ => ?_)
  -- the constraint rows kill `δ`
  have hrow : ∀ i, ∑ o', ((agreeQ (Finset.univ \ (C₀ \ rA i)) o' (r1 i) -
      agreeQ (Finset.univ \ (C₀ \ rA i)) o' (r2 i) : ℚ) : ℝ) * δ o' = 0 := by
    intro i
    have := hδ.1 (rA i) (hA i) (r1 i) (r2 i) (h12 i).1 (h12 i).2
    rw [sumOver_eq_agree, sumOver_eq_agree] at this
    simp only [Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
    linarith
  have hmass : ∀ o₃, ∑ o', ((agreeQ (Finset.univ \ C₀) o' o₃ : ℚ) : ℝ) * δ o' = 0 := by
    intro o₃
    rw [← sumOver_eq_agree]; exact hδ.2 o₃
  refine ⟨fun j => ∑ o', (Λ j o' : ℝ) * δ o', ?_⟩
  funext o
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  have key : ∀ o', ∑ j, (Λ j o' : ℝ) * δ o' * (B.colQ j o : ℝ) =
      δ o' * (if o = o' then 1 else 0) +
      δ o' * ((∑ i, (W o i : ℝ) * ((agreeQ (Finset.univ \ (C₀ \ rA i)) o' (r1 i) -
        agreeQ (Finset.univ \ (C₀ \ rA i)) o' (r2 i) : ℚ) : ℝ)) +
       ∑ o₃, (W₀ o o₃ : ℝ) * ((agreeQ (Finset.univ \ C₀) o' o₃ : ℚ) : ℝ)) := by
    intro o'
    have h := congrArg (fun q : ℚ => (q : ℝ)) (hcert o o')
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_sub, Rat.cast_add,
      apply_ite (fun q : ℚ => (q : ℝ)), Rat.cast_one, Rat.cast_zero] at h
    have e : ∑ j, (Λ j o' : ℝ) * δ o' * (B.colQ j o : ℝ) =
        δ o' * ∑ j, (Λ j o' : ℝ) * (B.colQ j o : ℝ) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [e]
    push_cast
    linear_combination (δ o') * h
  simp only [key, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  have hz : ∑ o', δ o' * (∑ i, (W o i : ℝ) * ((agreeQ (Finset.univ \ (C₀ \ rA i)) o' (r1 i) -
        agreeQ (Finset.univ \ (C₀ \ rA i)) o' (r2 i) : ℚ) : ℝ) +
      ∑ o₃, (W₀ o o₃ : ℝ) * ((agreeQ (Finset.univ \ C₀) o' o₃ : ℚ) : ℝ)) = 0 := by
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun o' o₃ => δ o' * ((W₀ o o₃ : ℝ) * ((agreeQ (Finset.univ \ C₀) o' o₃ : ℚ) : ℝ)))]
    have h1 : ∀ i, ∑ o', δ o' * ((W o i : ℝ) * ((agreeQ (Finset.univ \ (C₀ \ rA i)) o' (r1 i) -
        agreeQ (Finset.univ \ (C₀ \ rA i)) o' (r2 i) : ℚ) : ℝ)) = 0 := by
      intro i
      have := hrow i
      rw [show (0 : ℝ) = (W o i : ℝ) * 0 by ring, ← this, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro o' _; ring
    have h2 : ∀ o₃, ∑ o', δ o' * ((W₀ o o₃ : ℝ) * ((agreeQ (Finset.univ \ C₀) o' o₃ : ℚ) : ℝ))
        = 0 := by
      intro o₃
      have := hmass o₃
      rw [show (0 : ℝ) = (W₀ o o₃ : ℝ) * 0 by ring, ← this, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro o' _; ring
    simp only [h1, h2, Finset.sum_const_zero, add_zero]
  linarith

end GenCert

end GenCert

/-! ### Helpers for emitted certificates -/

section Emit

variable {n m k : ℕ} [NeZero k]

/-- A DAG whose edges increase the vertex index. -/
def acyclic_of_lt {n : ℕ} (dir : Fin n → Fin n → Prop) (h : ∀ x y, dir x y → x.val < y.val) :
    ∀ v : Fin n, ¬ Relation.TransGen dir v v := by
  have hlt : ∀ a b : Fin n, Relation.TransGen dir a b → a.val < b.val := by
    intro a b hab
    induction hab with
    | single h1 => exact h _ _ h1
    | tail _ h2 ih => exact lt_trans ih (h _ _ h2)
  exact fun v hv => lt_irrefl _ (hlt v v hv)

/-- Reset all coordinates except the parents of `v`. -/
def projO (G : SemiMarkovianGraph (Fin n) (Fin m)) (v : Fin n) (o : ObsAssign (D2 n)) :
    ObsAssign (D2 n) := fun w => if G.dir w v then o w else 0

/-- Reset all latent coordinates except those of `v`. -/
def projU (G : SemiMarkovianGraph (Fin n) (Fin m)) (v : Fin n) (y : Fin m → Fin k) :
    Fin m → Fin k := fun u => if G.uHasChild u v then y u else 0

lemma loc_of_proj (G : SemiMarkovianGraph (Fin n) (Fin m)) (v : Fin n)
    (f : ObsAssign (D2 n) → (Fin m → Fin k) → ℚ)
    (h : ∀ o y, f o y = f (projO G v o) (projU G v y)) (o₁ o₂ : ObsAssign (D2 n))
    (y₁ y₂ : Fin m → Fin k) (h1 : ∀ w, G.dir w v → o₁ w = o₂ w)
    (h2 : ∀ u, G.uHasChild u v → y₁ u = y₂ u) : f o₁ y₁ = f o₂ y₂ := by
  rw [h o₁ y₁, h o₂ y₂]
  congr 1
  · funext w; unfold projO; split_ifs with hw
    · exact h1 w hw
    · rfl
  · funext u; unfold projU; split_ifs with hu
    · exact h2 u hu
    · rfl

/-- Build a `BinCert` from decidable projection identities. -/
def BinCert.ofProj (G : SemiMarkovianGraph (Fin n) (Fin m)) (Jn : ℕ)
    (g : Fin n → ObsAssign (D2 n) → (Fin m → Fin k) → ℚ) (vj : Fin Jn → Fin n)
    (cell : Fin Jn → ObsAssign (D2 n) → (Fin m → Fin k) → Bool)
    (hr : ∀ v o y, 0 < g v o y ∧ g v o y < 1)
    (hg : ∀ v o y, g v o y = g v (projO G v o) (projU G v y))
    (hc : ∀ j o y, cell j o y = cell j (projO G (vj j) o) (projU G (vj j) y)) :
    BinCert G k Jn where
  g := g
  vj := vj
  cell := cell
  g_range := hr
  g_loc v o₁ o₂ y₁ y₂ h1 h2 := loc_of_proj G v (g v) (hg v) o₁ o₂ y₁ y₂ h1 h2
  cell_loc j o₁ o₂ y₁ y₂ h1 h2 := by
    rw [hc j o₁ y₁, hc j o₂ y₂]
    congr 1
    · funext w; unfold projO; split_ifs with hw
      · exact h1 w hw
      · rfl
    · funext u; unfold projU; split_ifs with hu
      · exact h2 u hu
      · rfl


/-- Binary encoding of an assignment (vertex `0` most significant). -/
def enc (o : ObsAssign (D2 n)) : Fin (2 ^ n) :=
  ⟨(∑ v : Fin n, (o v).val * 2 ^ (n - 1 - v.val)) % 2 ^ n, Nat.mod_lt _ (by positivity)⟩

/-- Build a `GenCert` from decidable projection identities. -/
def GenCert.ofProj (G : SemiMarkovianGraph (Fin n) (Fin m)) (C₀ : Finset (Fin n)) (Jn : ℕ)
    (g : Fin n → ObsAssign (D2 n) → (Fin m → Fin k) → ℚ) (vj : Fin Jn → Fin n)
    (cell : Fin Jn → ObsAssign (D2 n) → (Fin m → Fin k) → Bool)
    (hr : ∀ v o y, 0 < g v o y ∧ g v o y < 1)
    (hg : ∀ v o y, g v o y = g v (projO G v o) (projU G v y))
    (hc : ∀ j o y, cell j o y = cell j (projO G (vj j) o) (projU G (vj j) y))
    (hv : ∀ j, vj j ∈ C₀) : GenCert G C₀ k Jn where
  g := g
  vj := vj
  cell := cell
  g_range := hr
  g_loc v o₁ o₂ y₁ y₂ h1 h2 := loc_of_proj G v (g v) (hg v) o₁ o₂ y₁ y₂ h1 h2
  cell_loc j o₁ o₂ y₁ y₂ h1 h2 := by
    rw [hc j o₁ y₁, hc j o₂ y₂]
    congr 1
    · funext w; unfold projO; split_ifs with hw
      · exact h1 w hw
      · rfl
    · funext u; unfold projU; split_ifs with hu
      · exact h2 u hu
      · rfl
  vj_mem := hv

end Emit


/-! ## Part H5: emitted certificates (`research/track3/realisability/r4/cert_emit.py`) -/

namespace Cert_path_bc

def dirM : Fin 3 → Fin 3 → Bool := ![![false, false, false], ![false, false, true], ![false, false, false]]
def uc1 : Fin 2 → Fin 3 := ![0, 1]
def uc2 : Fin 2 → Fin 3 := ![1, 2]

def Gr : SemiMarkovianGraph (Fin 3) (Fin 2) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T0 : Fin 2 → ℚ := ![(2/5 : ℚ), (9/10 : ℚ)]
def T1 : Fin 2 → Fin 2 → ℚ := ![![(3/10 : ℚ), (3/5 : ℚ)], ![(4/5 : ℚ), (1/5 : ℚ)]]
def T2 : Fin 2 → Fin 2 → ℚ := ![![(1/10 : ℚ), (4/5 : ℚ)], ![(1/2 : ℚ), (9/10 : ℚ)]]
def g (v : Fin 3) (o : ObsAssign (D2 3)) (y : Fin 2 → Fin 2) : ℚ :=
  if v = 0 then T0 (y 0) else if v = 1 then T1 (y 0) (y 1) else T2 (o 1) (y 1)
def vj : Fin 7 → Fin 3 := ![0, 0, 1, 1, 1, 2, 2]
def cell (j : Fin 7) (o : ObsAssign (D2 3)) (y : Fin 2 → Fin 2) : Bool :=
  if j = 0 then decide (y 0 = 0) else if j = 1 then decide (y 0 = 1) else if j = 2 then decide (y 0 = 0 ∧ y 1 = 0) else if j = 3 then decide (y 0 = 0 ∧ y 1 = 1) else if j = 4 then decide (y 0 = 1 ∧ y 1 = 0) else if j = 5 then decide (o 1 = 0 ∧ y 1 = 0) else decide (o 1 = 0 ∧ y 1 = 1)
def sol : Fin 7 → Fin 7 → ℚ := ![
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-152/21 : ℚ), (104/21 : ℚ)],
  ![(-15/2 : ℚ), (15/2 : ℚ), (73/10 : ℚ), (-5 : ℚ), (-63/10 : ℚ), (-19/105 : ℚ), (13/105 : ℚ)],
  ![(15/2 : ℚ), (-15/2 : ℚ), (-57/10 : ℚ), (5 : ℚ), (-33/10 : ℚ), (-1349/105 : ℚ), (923/105 : ℚ)],
  ![(-4 : ℚ), (2 : ℚ), (24/5 : ℚ), (0 : ℚ), (-24/5 : ℚ), (-176/21 : ℚ), (242/21 : ℚ)],
  ![(-4 : ℚ), (2 : ℚ), (24/5 : ℚ), (0 : ℚ), (-24/5 : ℚ), (-8/21 : ℚ), (-94/21 : ℚ)],
  ![(1 : ℚ), (-3 : ℚ), (8/5 : ℚ), (-5 : ℚ), (-3/5 : ℚ), (-859/105 : ℚ), (1168/105 : ℚ)],
  ![(-9 : ℚ), (7 : ℚ), (-32/5 : ℚ), (5 : ℚ), (-13/5 : ℚ), (611/105 : ℚ), (-1772/105 : ℚ)]]
def xs (i : Fin 8) : ObsAssign (D2 3) :=
  fun v => ⟨i.val / 2 ^ (2 - v.val) % 2, Nat.mod_lt _ (by decide)⟩

/-- The certificate data. -/
def B : BinCert Gr 2 7 :=
  BinCert.ofProj Gr 7 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Certified R4′ sufficiency for `path_bc`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 3) Finset.univ = ancSub Gr (D2 3) Finset.univ ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 3), ‖M₁.Q Finset.univ - B.toParam.F 0‖ < ρ →
      LinRealisable M₁ Finset.univ :=
  B.certify 7 xs (by decide +kernel) sol (by decide +kernel)

end Cert_path_bc


namespace Cert_triangle

def dirM : Fin 3 → Fin 3 → Bool := ![![false, false, false], ![false, false, false], ![false, false, false]]
def uc1 : Fin 3 → Fin 3 := ![0, 1, 0]
def uc2 : Fin 3 → Fin 3 := ![1, 2, 2]

def Gr : SemiMarkovianGraph (Fin 3) (Fin 3) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T0 : Fin 2 → Fin 2 → ℚ := ![![(2/5 : ℚ), (9/10 : ℚ)], ![(3/10 : ℚ), (3/5 : ℚ)]]
def T1 : Fin 2 → Fin 2 → ℚ := ![![(4/5 : ℚ), (1/5 : ℚ)], ![(1/10 : ℚ), (4/5 : ℚ)]]
def T2 : Fin 2 → Fin 2 → ℚ := ![![(1/2 : ℚ), (9/10 : ℚ)], ![(2/5 : ℚ), (2/5 : ℚ)]]
def g (v : Fin 3) (o : ObsAssign (D2 3)) (y : Fin 3 → Fin 2) : ℚ :=
  if v = 0 then T0 (y 0) (y 2) else if v = 1 then T1 (y 0) (y 1) else T2 (y 1) (y 2)
def vj : Fin 7 → Fin 3 := ![0, 0, 0, 0, 1, 1, 2]
def cell (j : Fin 7) (o : ObsAssign (D2 3)) (y : Fin 3 → Fin 2) : Bool :=
  if j = 0 then decide (y 0 = 0 ∧ y 2 = 0) else if j = 1 then decide (y 0 = 0 ∧ y 2 = 1) else if j = 2 then decide (y 0 = 1 ∧ y 2 = 0) else if j = 3 then decide (y 0 = 1 ∧ y 2 = 1) else if j = 4 then decide (y 0 = 0 ∧ y 1 = 0) else if j = 5 then decide (y 0 = 0 ∧ y 1 = 1) else decide (y 1 = 0 ∧ y 2 = 0)
def sol : Fin 7 → Fin 7 → ℚ := ![
  ![(373/42 : ℚ), (-373/42 : ℚ), (173/42 : ℚ), (-173/42 : ℚ), (-22/3 : ℚ), (22/3 : ℚ), (-4 : ℚ)],
  ![(-223/7 : ℚ), (27/7 : ℚ), (223/7 : ℚ), (-27/7 : ℚ), (-8 : ℚ), (4 : ℚ), (0 : ℚ)],
  ![(-395/14 : ℚ), (3/14 : ℚ), (577/14 : ℚ), (-185/14 : ℚ), (-2 : ℚ), (-2 : ℚ), (-4 : ℚ)],
  ![(-277/7 : ℚ), (-31/7 : ℚ), (326/7 : ℚ), (-46/7 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-2369/42 : ℚ), (521/42 : ℚ), (2369/42 : ℚ), (-689/42 : ℚ), (-22/3 : ℚ), (22/3 : ℚ), (-4 : ℚ)],
  ![(80/7 : ℚ), (-24/7 : ℚ), (-31/7 : ℚ), (-53/7 : ℚ), (-8 : ℚ), (4 : ℚ), (0 : ℚ)],
  ![(251/14 : ℚ), (-139/14 : ℚ), (-251/14 : ℚ), (83/14 : ℚ), (-2 : ℚ), (-2 : ℚ), (-4 : ℚ)]]
def xs (i : Fin 8) : ObsAssign (D2 3) :=
  fun v => ⟨i.val / 2 ^ (2 - v.val) % 2, Nat.mod_lt _ (by decide)⟩

/-- The certificate data. -/
def B : BinCert Gr 2 7 :=
  BinCert.ofProj Gr 7 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Certified R4′ sufficiency for `triangle`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 3) Finset.univ = ancSub Gr (D2 3) Finset.univ ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 3), ‖M₁.Q Finset.univ - B.toParam.F 0‖ < ρ →
      LinRealisable M₁ Finset.univ :=
  B.certify 7 xs (by decide +kernel) sol (by decide +kernel)

end Cert_triangle


namespace Cert_R4cex

def dirM : Fin 4 → Fin 4 → Bool := ![![false, false, false, false], ![false, false, true, false], ![false, false, false, true], ![false, false, false, false]]
def uc1 : Fin 3 → Fin 4 := ![0, 0, 1]
def uc2 : Fin 3 → Fin 4 := ![1, 2, 3]

def Gr : SemiMarkovianGraph (Fin 4) (Fin 3) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T0 : Fin 3 → Fin 3 → ℚ := ![![(2/5 : ℚ), (9/10 : ℚ), (3/10 : ℚ)], ![(3/5 : ℚ), (4/5 : ℚ), (1/5 : ℚ)], ![(1/10 : ℚ), (4/5 : ℚ), (1/2 : ℚ)]]
def T1 : Fin 3 → Fin 3 → ℚ := ![![(9/10 : ℚ), (2/5 : ℚ), (2/5 : ℚ)], ![(4/5 : ℚ), (9/10 : ℚ), (9/10 : ℚ)], ![(4/5 : ℚ), (7/10 : ℚ), (3/10 : ℚ)]]
def T2 : Fin 2 → Fin 3 → ℚ := ![![(2/5 : ℚ), (3/10 : ℚ), (9/10 : ℚ)], ![(7/10 : ℚ), (1/10 : ℚ), (1/5 : ℚ)]]
def T3 : Fin 2 → Fin 3 → ℚ := ![![(3/10 : ℚ), (1/10 : ℚ), (1/2 : ℚ)], ![(1/10 : ℚ), (1/2 : ℚ), (4/5 : ℚ)]]
def g (v : Fin 4) (o : ObsAssign (D2 4)) (y : Fin 3 → Fin 3) : ℚ :=
  if v = 0 then T0 (y 0) (y 1) else if v = 1 then T1 (y 0) (y 2) else if v = 2 then T2 (o 1) (y 1) else T3 (o 2) (y 2)
def vj : Fin 15 → Fin 4 := ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 3, 3]
def cell (j : Fin 15) (o : ObsAssign (D2 4)) (y : Fin 3 → Fin 3) : Bool :=
  if j = 0 then decide (y 0 = 0 ∧ y 1 = 0) else if j = 1 then decide (y 0 = 0 ∧ y 1 = 1) else if j = 2 then decide (y 0 = 0 ∧ y 1 = 2) else if j = 3 then decide (y 0 = 1 ∧ y 1 = 0) else if j = 4 then decide (y 0 = 1 ∧ y 1 = 1) else if j = 5 then decide (y 0 = 1 ∧ y 1 = 2) else if j = 6 then decide (y 0 = 2 ∧ y 1 = 0) else if j = 7 then decide (y 0 = 2 ∧ y 1 = 1) else if j = 8 then decide (y 0 = 0 ∧ y 2 = 0) else if j = 9 then decide (y 0 = 0 ∧ y 2 = 1) else if j = 10 then decide (y 0 = 0 ∧ y 2 = 2) else if j = 11 then decide (o 1 = 0 ∧ y 1 = 0) else if j = 12 then decide (o 1 = 1 ∧ y 1 = 0) else if j = 13 then decide (o 2 = 0 ∧ y 2 = 0) else decide (o 2 = 1 ∧ y 2 = 0)
def sol : Fin 15 → Fin 15 → ℚ := ![
  ![(384194365/2822204 : ℚ), (-2176585065/2822204 : ℚ), (105086235/2822204 : ℚ), (-2717877215/22577632 : ℚ), (291476565/5644408 : ℚ), (-67666755/11288816 : ℚ), (-61875/544 : ℚ), (213885/272 : ℚ), (-675/176 : ℚ), (1575/176 : ℚ), (-225/44 : ℚ), (0 : ℚ), (0 : ℚ), (-45/8 : ℚ), (0 : ℚ)],
  ![(149732095719/1721544440 : ℚ), (-195257785167/344308888 : ℚ), (114094543041/1721544440 : ℚ), (-1037516374509/13772355520 : ℚ), (44905238163/688617776 : ℚ), (-286525337913/6886177760 : ℚ), (-5227605/66368 : ℚ), (18063675/33184 : ℚ), (-12015/1952 : ℚ), (15795/1952 : ℚ), (-945/488 : ℚ), (-270/61 : ℚ), (0 : ℚ), (-3915/976 : ℚ), (459/122 : ℚ)],
  ![(176560364199/1721544440 : ℚ), (-170331955407/344308888 : ℚ), (-37362874239/1721544440 : ℚ), (-1211716446189/13772355520 : ℚ), (13721071923/688617776 : ℚ), (112416360327/6886177760 : ℚ), (-5227605/66368 : ℚ), (18063675/33184 : ℚ), (-46755/150304 : ℚ), (777015/150304 : ℚ), (-182565/37576 : ℚ), (-270/61 : ℚ), (0 : ℚ), (-3915/976 : ℚ), (-2277/854 : ℚ)],
  ![(-5415485521717/49924788760 : ℚ), (-2501986982283/9984957752 : ℚ), (1531837322997/49924788760 : ℚ), (-34005009655369/399398310080 : ℚ), (978409244007/19969915504 : ℚ), (-4123640859333/199699155040 : ℚ), (316201455/1924672 : ℚ), (212553855/962336 : ℚ), (-15737625/622688 : ℚ), (32032485/622688 : ℚ), (-5474763/155672 : ℚ), (-126/61 : ℚ), (180/29 : ℚ), (61209/28304 : ℚ), (855/1769 : ℚ)],
  ![(10686272030443/49924788760 : ℚ), (-6837268149675/9984957752 : ℚ), (1902560567637/49924788760 : ℚ), (-43764234233129/399398310080 : ℚ), (1133803808199/19969915504 : ℚ), (-3399936732453/199699155040 : ℚ), (-343564785/1924672 : ℚ), (655285023/962336 : ℚ), (3367575/622688 : ℚ), (-12546315/622688 : ℚ), (893637/155672 : ℚ), (-126/61 : ℚ), (180/29 : ℚ), (-193527/28304 : ℚ), (855/1769 : ℚ)],
  ![(1629697733621/22693085800 : ℚ), (-2366375210613/4538617160 : ℚ), (1060582184619/22693085800 : ℚ), (-3660209207191/181544686400 : ℚ), (-114584536503/9077234320 : ℚ), (-3024512504187/90772343200 : ℚ), (-155894625/1924672 : ℚ), (529225839/962336 : ℚ), (228285/56608 : ℚ), (-58545/56608 : ℚ), (-169803/14152 : ℚ), (-126/61 : ℚ), (-90/29 : ℚ), (-110079/28304 : ℚ), (84627/35380 : ℚ)],
  ![(34178480334151/249623943800 : ℚ), (-28464221501703/49924788760 : ℚ), (7585069691289/249623943800 : ℚ), (-457921822308221/1996991550400 : ℚ), (15783036261507/99849577520 : ℚ), (5125461338103/998495775200 : ℚ), (-155894625/1924672 : ℚ), (529225839/962336 : ℚ), (-10225665/622688 : ℚ), (5724405/622688 : ℚ), (-275733/155672 : ℚ), (-126/61 : ℚ), (-90/29 : ℚ), (-110079/28304 : ℚ), (-74583/35380 : ℚ)],
  ![(86809762/503965 : ℚ), (-96696414/100793 : ℚ), (25161168/503965 : ℚ), (-167991203/1007930 : ℚ), (16276041/201586 : ℚ), (-9936921/503965 : ℚ), (-4725/34 : ℚ), (33075/34 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(987535161/14111020 : ℚ), (-1036962657/2822204 : ℚ), (299523879/14111020 : ℚ), (-8341100811/112888160 : ℚ), (230938713/5644408 : ℚ), (-849708927/56444080 : ℚ), (-29475/544 : ℚ), (100485/272 : ℚ), (-675/176 : ℚ), (1575/176 : ℚ), (-225/44 : ℚ), (0 : ℚ), (0 : ℚ), (-45/8 : ℚ), (0 : ℚ)],
  ![(192242060711/1721544440 : ℚ), (-163765704591/344308888 : ℚ), (-78989647071/1721544440 : ℚ), (-1492795478701/13772355520 : ℚ), (2701710819/688617776 : ℚ), (273629176743/6886177760 : ℚ), (-5227605/66368 : ℚ), (18063675/33184 : ℚ), (-12015/1952 : ℚ), (15795/1952 : ℚ), (-945/488 : ℚ), (-270/61 : ℚ), (0 : ℚ), (-3915/976 : ℚ), (459/122 : ℚ)],
  ![(155008617191/1721544440 : ℚ), (-202901586831/344308888 : ℚ), (153923207649/1721544440 : ℚ), (-1331903518381/13772355520 : ℚ), (55290552579/688617776 : ℚ), (-332705221017/6886177760 : ℚ), (-5227605/66368 : ℚ), (18063675/33184 : ℚ), (-46755/150304 : ℚ), (777015/150304 : ℚ), (-182565/37576 : ℚ), (-270/61 : ℚ), (0 : ℚ), (-3915/976 : ℚ), (-2277/854 : ℚ)],
  ![(12416274411291/49924788760 : ℚ), (-7404786587259/9984957752 : ℚ), (748851119109/49924788760 : ℚ), (-36498459649257/399398310080 : ℚ), (725276552391/19969915504 : ℚ), (-34293204549/199699155040 : ℚ), (-486216945/1924672 : ℚ), (747499455/962336 : ℚ), (-15737625/622688 : ℚ), (32032485/622688 : ℚ), (-5474763/155672 : ℚ), (-126/61 : ℚ), (180/29 : ℚ), (61209/28304 : ℚ), (855/1769 : ℚ)],
  ![(50360273041/4538617160 : ℚ), (-387203240241/907723432 : ℚ), (44521782159/4538617160 : ℚ), (-2697303391547/36308937280 : ℚ), (56248984053/1815446864 : ℚ), (-52710108879/18154468640 : ℚ), (328815/1924672 : ℚ), (426022623/962336 : ℚ), (3367575/622688 : ℚ), (-12546315/622688 : ℚ), (893637/155672 : ℚ), (-126/61 : ℚ), (180/29 : ℚ), (-193527/28304 : ℚ), (855/1769 : ℚ)],
  ![(33083180774871/249623943800 : ℚ), (-28339870849623/49924788760 : ℚ), (1568393451369/249623943800 : ℚ), (-384264018596541/1996991550400 : ℚ), (12790067850387/99849577520 : ℚ), (15200671771863/998495775200 : ℚ), (-155894625/1924672 : ℚ), (529225839/962336 : ℚ), (228285/56608 : ℚ), (-58545/56608 : ℚ), (-169803/14152 : ℚ), (-126/61 : ℚ), (-90/29 : ℚ), (-110079/28304 : ℚ), (84627/35380 : ℚ)],
  ![(11139870199191/249623943800 : ℚ), (-24408112394583/49924788760 : ℚ), (3852911751849/249623943800 : ℚ), (191149472214339/1996991550400 : ℚ), (-11544508146573/99849577520 : ℚ), (-29160313663977/998495775200 : ℚ), (-155894625/1924672 : ℚ), (529225839/962336 : ℚ), (-10225665/622688 : ℚ), (5724405/622688 : ℚ), (-275733/155672 : ℚ), (-126/61 : ℚ), (-90/29 : ℚ), (-110079/28304 : ℚ), (-74583/35380 : ℚ)]]
def xs (i : Fin 16) : ObsAssign (D2 4) :=
  fun v => ⟨i.val / 2 ^ (3 - v.val) % 2, Nat.mod_lt _ (by decide)⟩

/-- The certificate data. -/
def B : BinCert Gr 3 15 :=
  BinCert.ofProj Gr 15 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Certified R4′ sufficiency for `R4cex`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 4) Finset.univ = ancSub Gr (D2 4) Finset.univ ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 4), ‖M₁.Q Finset.univ - B.toParam.F 0‖ < ρ →
      LinRealisable M₁ Finset.univ :=
  B.certify 15 xs (by decide +kernel) sol (by decide +kernel)

end Cert_R4cex


namespace CertG_phase

def dirM : Fin 3 → Fin 3 → Bool := ![![false, false, true], ![false, false, false], ![false, false, false]]
def uc1 : Fin 1 → Fin 3 := ![1]
def uc2 : Fin 1 → Fin 3 := ![2]

def Gr : SemiMarkovianGraph (Fin 3) (Fin 1) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T1 : Fin 2 → ℚ := ![(1/10 : ℚ), (1/5 : ℚ)]
def T2 : Fin 2 → Fin 2 → ℚ := ![![(1/5 : ℚ), (3/5 : ℚ)], ![(3/10 : ℚ), (1/2 : ℚ)]]
def g (v : Fin 3) (o : ObsAssign (D2 3)) (y : Fin 1 → Fin 2) : ℚ :=
  if v = 1 then T1 (y 0) else if v = 2 then T2 (o 0) (y 0) else (1/2 : ℚ)
def vj : Fin 5 → Fin 3 := ![1, 1, 2, 2, 2]
def cell (j : Fin 5) (o : ObsAssign (D2 3)) (y : Fin 1 → Fin 2) : Bool :=
  if j = 0 then decide (y 0 = 0) else if j = 1 then decide (y 0 = 1) else if j = 2 then decide (o 0 = 0 ∧ y 0 = 0) else if j = 3 then decide (o 0 = 0 ∧ y 0 = 1) else decide (o 0 = 1 ∧ y 0 = 0)
def xs (i : Fin 8) : ObsAssign (D2 3) :=
  fun v => ⟨i.val / 2 ^ (2 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 5 → Fin 8 → ℚ := ![
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-9/2 : ℚ), (9/2 : ℚ), (1/2 : ℚ), (-1/2 : ℚ)],
  ![(1/2 : ℚ), (1/2 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ), (5 : ℚ), (-4 : ℚ), (-1 : ℚ), (0 : ℚ)],
  ![(-15/2 : ℚ), (17/2 : ℚ), (3/2 : ℚ), (-5/2 : ℚ), (37/2 : ℚ), (-35/2 : ℚ), (-5/2 : ℚ), (3/2 : ℚ)],
  ![(17/2 : ℚ), (-19/2 : ℚ), (-1/2 : ℚ), (3/2 : ℚ), (-37/2 : ℚ), (35/2 : ℚ), (5/2 : ℚ), (-3/2 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ), (-1 : ℚ)]]
def rA : Fin 4 → Finset (Fin 3) := ![{1}, {1}, {1}, {1}]
def r1i : Fin 4 → Fin 8 := ![0, 1, 2, 3]
def r2i : Fin 4 → Fin 8 := ![4, 5, 6, 7]
def WT : Fin 8 → Fin 4 → ℚ := ![
  ![(-1/8 : ℚ), (0 : ℚ), (1/8 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (1/8 : ℚ), (0 : ℚ)],
  ![(1/8 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ)],
  ![(1/8 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ)],
  ![(3/8 : ℚ), (0 : ℚ), (1/8 : ℚ), (0 : ℚ)],
  ![(3/8 : ℚ), (0 : ℚ), (1/8 : ℚ), (0 : ℚ)],
  ![(1/8 : ℚ), (0 : ℚ), (3/8 : ℚ), (0 : ℚ)],
  ![(1/8 : ℚ), (0 : ℚ), (3/8 : ℚ), (0 : ℚ)]]
def W0T : Fin 8 → Fin 8 → ℚ := ![
  ![(-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 3) := {1, 2}

/-- The certificate data. -/
def B : GenCert Gr C0 2 5 :=
  GenCert.ofProj Gr C0 5 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `phase`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 3) C0 = ancSub Gr (D2 3) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 3), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 4 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_phase


namespace CertG_IV

def dirM : Fin 3 → Fin 3 → Bool := ![![false, true, false], ![false, false, true], ![false, false, false]]
def uc1 : Fin 1 → Fin 3 := ![1]
def uc2 : Fin 1 → Fin 3 := ![2]

def Gr : SemiMarkovianGraph (Fin 3) (Fin 1) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T1 : Fin 2 → Fin 2 → ℚ := ![![(1/10 : ℚ), (1/5 : ℚ)], ![(1/5 : ℚ), (3/5 : ℚ)]]
def T2 : Fin 2 → Fin 2 → ℚ := ![![(3/10 : ℚ), (1/2 : ℚ)], ![(1/2 : ℚ), (2/5 : ℚ)]]
def g (v : Fin 3) (o : ObsAssign (D2 3)) (y : Fin 1 → Fin 2) : ℚ :=
  if v = 1 then T1 (o 0) (y 0) else if v = 2 then T2 (o 1) (y 0) else (1/2 : ℚ)
def vj : Fin 6 → Fin 3 := ![1, 1, 1, 1, 2, 2]
def cell (j : Fin 6) (o : ObsAssign (D2 3)) (y : Fin 1 → Fin 2) : Bool :=
  if j = 0 then decide (o 0 = 0 ∧ y 0 = 0) else if j = 1 then decide (o 0 = 0 ∧ y 0 = 1) else if j = 2 then decide (o 0 = 1 ∧ y 0 = 0) else if j = 3 then decide (o 0 = 1 ∧ y 0 = 1) else if j = 4 then decide (o 1 = 0 ∧ y 0 = 0) else decide (o 1 = 0 ∧ y 0 = 1)
def xs (i : Fin 8) : ObsAssign (D2 3) :=
  fun v => ⟨i.val / 2 ^ (2 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 6 → Fin 8 → ℚ := ![
  ![(1 : ℚ), (1 : ℚ), (-11 : ℚ), (9 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (10 : ℚ), (-10 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (-11 : ℚ), (9 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (10 : ℚ), (-10 : ℚ)],
  ![(36 : ℚ), (-24 : ℚ), (-66 : ℚ), (54 : ℚ), (-12 : ℚ), (8 : ℚ), (22 : ℚ), (-18 : ℚ)],
  ![(-12 : ℚ), (8 : ℚ), (22 : ℚ), (-18 : ℚ), (6 : ℚ), (-4 : ℚ), (-11 : ℚ), (9 : ℚ)]]
def rA : Fin 0 → Finset (Fin 3) := ![]
def r1i : Fin 0 → Fin 8 := ![]
def r2i : Fin 0 → Fin 8 := ![]
def WT : Fin 8 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 8 → Fin 8 → ℚ := ![
  ![(-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 3) := {1, 2}

/-- The certificate data. -/
def B : GenCert Gr C0 2 6 :=
  GenCert.ofProj Gr C0 6 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `IV`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 3) C0 = ancSub Gr (D2 3) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 3), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_IV


namespace CertG_bell

def dirM : Fin 4 → Fin 4 → Bool := ![![false, false, true, false], ![false, false, false, true], ![false, false, false, false], ![false, false, false, false]]
def uc1 : Fin 1 → Fin 4 := ![2]
def uc2 : Fin 1 → Fin 4 := ![3]

def Gr : SemiMarkovianGraph (Fin 4) (Fin 1) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T2 : Fin 2 → Fin 3 → ℚ := ![![(1/10 : ℚ), (1/5 : ℚ), (1/5 : ℚ)], ![(3/5 : ℚ), (3/10 : ℚ), (1/2 : ℚ)]]
def T3 : Fin 2 → Fin 3 → ℚ := ![![(1/2 : ℚ), (2/5 : ℚ), (1/10 : ℚ)], ![(3/10 : ℚ), (7/10 : ℚ), (7/10 : ℚ)]]
def g (v : Fin 4) (o : ObsAssign (D2 4)) (y : Fin 1 → Fin 3) : ℚ :=
  if v = 2 then T2 (o 0) (y 0) else if v = 3 then T3 (o 1) (y 0) else (1/2 : ℚ)
def vj : Fin 8 → Fin 4 := ![2, 2, 2, 2, 2, 2, 3, 3]
def cell (j : Fin 8) (o : ObsAssign (D2 4)) (y : Fin 1 → Fin 3) : Bool :=
  if j = 0 then decide (o 0 = 0 ∧ y 0 = 0) else if j = 1 then decide (o 0 = 0 ∧ y 0 = 1) else if j = 2 then decide (o 0 = 0 ∧ y 0 = 2) else if j = 3 then decide (o 0 = 1 ∧ y 0 = 0) else if j = 4 then decide (o 0 = 1 ∧ y 0 = 1) else if j = 5 then decide (o 0 = 1 ∧ y 0 = 2) else if j = 6 then decide (o 1 = 0 ∧ y 0 = 0) else decide (o 1 = 1 ∧ y 0 = 0)
def xs (i : Fin 16) : ObsAssign (D2 4) :=
  fun v => ⟨i.val / 2 ^ (3 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 8 → Fin 16 → ℚ := ![
  ![(3/8 : ℚ), (3/8 : ℚ), (-3/8 : ℚ), (-3/8 : ℚ), (-9/4 : ℚ), (3 : ℚ), (3/4 : ℚ), (-3/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-3/4 : ℚ), (3/4 : ℚ), (-3/4 : ℚ), (3/4 : ℚ)],
  ![(4 : ℚ), (-3 : ℚ), (-2 : ℚ), (1 : ℚ), (4 : ℚ), (-3 : ℚ), (-2 : ℚ), (1 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ), (-1 : ℚ)],
  ![(-29/8 : ℚ), (27/8 : ℚ), (13/8 : ℚ), (-11/8 : ℚ), (-1 : ℚ), (3/4 : ℚ), (1/2 : ℚ), (-1/4 : ℚ), (-1 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ), (-1/4 : ℚ), (1/4 : ℚ), (-1/4 : ℚ), (1/4 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (3/16 : ℚ), (-3/16 : ℚ), (3/16 : ℚ), (-3/16 : ℚ), (3/8 : ℚ), (3/8 : ℚ), (-3/8 : ℚ), (-3/8 : ℚ), (-21/16 : ℚ), (33/16 : ℚ), (27/16 : ℚ), (-39/16 : ℚ)],
  ![(-1/4 : ℚ), (1/4 : ℚ), (-1/4 : ℚ), (1/4 : ℚ), (-1/4 : ℚ), (1/4 : ℚ), (-1/4 : ℚ), (1/4 : ℚ), (11/4 : ℚ), (-7/4 : ℚ), (-13/4 : ℚ), (9/4 : ℚ), (11/4 : ℚ), (-7/4 : ℚ), (-13/4 : ℚ), (9/4 : ℚ)],
  ![(1/4 : ℚ), (-1/4 : ℚ), (1/4 : ℚ), (-1/4 : ℚ), (1/16 : ℚ), (-1/16 : ℚ), (1/16 : ℚ), (-1/16 : ℚ), (-19/8 : ℚ), (17/8 : ℚ), (23/8 : ℚ), (-21/8 : ℚ), (-11/16 : ℚ), (7/16 : ℚ), (13/16 : ℚ), (-9/16 : ℚ)],
  ![(3/4 : ℚ), (-3/4 : ℚ), (3/4 : ℚ), (-3/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (3/4 : ℚ), (-3/4 : ℚ), (3/4 : ℚ), (-3/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (3/4 : ℚ), (-3/4 : ℚ), (3/4 : ℚ), (-3/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (3/4 : ℚ), (-3/4 : ℚ), (3/4 : ℚ), (-3/4 : ℚ)]]
def rA : Fin 16 → Finset (Fin 4) := ![{2}, {2}, {2}, {2}, {2}, {2}, {2}, {2}, {3}, {3}, {3}, {3}, {3}, {3}, {3}, {3}]
def r1i : Fin 16 → Fin 16 := ![0, 1, 2, 3, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7]
def r2i : Fin 16 → Fin 16 := ![4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11, 12, 13, 14, 15]
def WT : Fin 16 → Fin 16 → ℚ := ![
  ![(-1/8 : ℚ), (0 : ℚ), (1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/8 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/8 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/8 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/8 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/8 : ℚ), (0 : ℚ), (1/8 : ℚ), (0 : ℚ), (1/8 : ℚ), (1/8 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/2 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (-1/8 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (1/8 : ℚ), (0 : ℚ), (1/8 : ℚ), (0 : ℚ), (1/8 : ℚ), (1/8 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/4 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (-1/8 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (1/8 : ℚ), (0 : ℚ), (3/8 : ℚ), (1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (1/8 : ℚ), (0 : ℚ), (1/8 : ℚ), (3/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/8 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (3/8 : ℚ), (1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/8 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (1/8 : ℚ), (3/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/8 : ℚ), (0 : ℚ), (1/8 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/8 : ℚ), (1/8 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (3/8 : ℚ), (3/8 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/8 : ℚ), (0 : ℚ), (1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (1/8 : ℚ), (1/8 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ), (3/8 : ℚ), (3/8 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]
def W0T : Fin 16 → Fin 16 → ℚ := ![
  ![(-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 4) := {2, 3}

/-- The certificate data. -/
def B : GenCert Gr C0 3 8 :=
  GenCert.ofProj Gr C0 8 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `bell`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 4) C0 = ancSub Gr (D2 4) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 4), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 16 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_bell


namespace Cert_K4

def dirM : Fin 4 → Fin 4 → Bool := ![![false, false, false, false], ![false, false, false, false], ![false, false, false, false], ![false, false, false, false]]
def uc1 : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
def uc2 : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

def Gr : SemiMarkovianGraph (Fin 4) (Fin 6) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T0 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(2/5 : ℚ), (9/10 : ℚ)], ![(3/10 : ℚ), (3/5 : ℚ)]], ![![(4/5 : ℚ), (1/5 : ℚ)], ![(1/10 : ℚ), (4/5 : ℚ)]]]
def T1 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(1/2 : ℚ), (9/10 : ℚ)], ![(2/5 : ℚ), (2/5 : ℚ)]], ![![(4/5 : ℚ), (9/10 : ℚ)], ![(9/10 : ℚ), (4/5 : ℚ)]]]
def T2 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(7/10 : ℚ), (3/10 : ℚ)], ![(2/5 : ℚ), (3/10 : ℚ)]], ![![(9/10 : ℚ), (7/10 : ℚ)], ![(1/10 : ℚ), (1/5 : ℚ)]]]
def T3 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(3/10 : ℚ), (1/10 : ℚ)], ![(1/2 : ℚ), (1/10 : ℚ)]], ![![(1/2 : ℚ), (4/5 : ℚ)], ![(7/10 : ℚ), (7/10 : ℚ)]]]
def g (v : Fin 4) (o : ObsAssign (D2 4)) (y : Fin 6 → Fin 2) : ℚ :=
  if v = 0 then T0 (y 0) (y 1) (y 2) else if v = 1 then T1 (y 0) (y 3) (y 4) else if v = 2 then T2 (y 1) (y 3) (y 5) else T3 (y 2) (y 4) (y 5)
def vj : Fin 15 → Fin 4 := ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 3]
def cell (j : Fin 15) (o : ObsAssign (D2 4)) (y : Fin 6 → Fin 2) : Bool :=
  if j = 0 then decide (y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0) else if j = 1 then decide (y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 1) else if j = 2 then decide (y 0 = 0 ∧ y 1 = 1 ∧ y 2 = 0) else if j = 3 then decide (y 0 = 0 ∧ y 1 = 1 ∧ y 2 = 1) else if j = 4 then decide (y 0 = 1 ∧ y 1 = 0 ∧ y 2 = 0) else if j = 5 then decide (y 0 = 1 ∧ y 1 = 0 ∧ y 2 = 1) else if j = 6 then decide (y 0 = 1 ∧ y 1 = 1 ∧ y 2 = 0) else if j = 7 then decide (y 0 = 1 ∧ y 1 = 1 ∧ y 2 = 1) else if j = 8 then decide (y 0 = 0 ∧ y 3 = 0 ∧ y 4 = 0) else if j = 9 then decide (y 0 = 0 ∧ y 3 = 0 ∧ y 4 = 1) else if j = 10 then decide (y 0 = 0 ∧ y 3 = 1 ∧ y 4 = 0) else if j = 11 then decide (y 0 = 0 ∧ y 3 = 1 ∧ y 4 = 1) else if j = 12 then decide (y 1 = 0 ∧ y 3 = 0 ∧ y 5 = 0) else if j = 13 then decide (y 1 = 0 ∧ y 3 = 0 ∧ y 5 = 1) else decide (y 2 = 0 ∧ y 4 = 0 ∧ y 5 = 0)
def sol : Fin 15 → Fin 15 → ℚ := ![
  ![(-67266/3757 : ℚ), (67266/3757 : ℚ), (166540/11271 : ℚ), (-166540/11271 : ℚ), (-347886/18785 : ℚ), (347886/18785 : ℚ), (1856428/56355 : ℚ), (-1856428/56355 : ℚ), (2000/117 : ℚ), (-2000/117 : ℚ), (2368/117 : ℚ), (-2368/117 : ℚ), (-152/3 : ℚ), (152/3 : ℚ), (-8 : ℚ)],
  ![(35654/663 : ℚ), (-14659/663 : ℚ), (-35654/663 : ℚ), (14659/663 : ℚ), (-202138/3315 : ℚ), (322583/3315 : ℚ), (202138/3315 : ℚ), (-322583/3315 : ℚ), (-242/117 : ℚ), (-569/234 : ℚ), (242/117 : ℚ), (569/234 : ℚ), (-184/3 : ℚ), (160/3 : ℚ), (0 : ℚ)],
  ![(12320/289 : ℚ), (-9505/867 : ℚ), (-515738/11271 : ℚ), (52941/3757 : ℚ), (-32156/1445 : ℚ), (253973/4335 : ℚ), (2066854/56355 : ℚ), (-1371473/18785 : ℚ), (1438/117 : ℚ), (-3929/234 : ℚ), (2930/117 : ℚ), (-4807/234 : ℚ), (-16/3 : ℚ), (-8/3 : ℚ), (-8 : ℚ)],
  ![(-929374/1989 : ℚ), (391414/663 : ℚ), (911830/1989 : ℚ), (-125870/221 : ℚ), (929374/1989 : ℚ), (-391414/663 : ℚ), (-911830/1989 : ℚ), (125870/221 : ℚ), (740/13 : ℚ), (-935/13 : ℚ), (-140/39 : ℚ), (413/39 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(24968488/33813 : ℚ), (-2311748/3757 : ℚ), (-24297430/33813 : ℚ), (2282270/3757 : ℚ), (-131000384/169065 : ℚ), (12242956/18785 : ℚ), (129554534/169065 : ℚ), (-12307726/18785 : ℚ), (-5740/117 : ℚ), (3985/117 : ℚ), (3868/117 : ℚ), (-3049/117 : ℚ), (-152/3 : ℚ), (152/3 : ℚ), (-8 : ℚ)],
  ![(37124/117 : ℚ), (-13445/39 : ℚ), (-38156/117 : ℚ), (14257/39 : ℚ), (-189832/585 : ℚ), (81889/195 : ℚ), (194992/585 : ℚ), (-85949/195 : ℚ), (-2462/117 : ℚ), (5041/234 : ℚ), (8702/117 : ℚ), (-19393/234 : ℚ), (-184/3 : ℚ), (160/3 : ℚ), (0 : ℚ)],
  ![(-12902038/33813 : ℚ), (1330451/3757 : ℚ), (13573096/33813 : ℚ), (-1359929/3757 : ℚ), (67955138/169065 : ℚ), (-5757647/18785 : ℚ), (-69400988/169065 : ℚ), (5692877/18785 : ℚ), (4018/117 : ℚ), (-7919/234 : ℚ), (-5890/117 : ℚ), (9791/234 : ℚ), (-16/3 : ℚ), (-8/3 : ℚ), (-8 : ℚ)],
  ![(-1788682/11271 : ℚ), (733984/3757 : ℚ), (1754002/11271 : ℚ), (-707396/3757 : ℚ), (7932998/56355 : ℚ), (-1755176/18785 : ℚ), (-7414838/56355 : ℚ), (1357036/18785 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(17543480/78897 : ℚ), (-4883530/26299 : ℚ), (-17304766/78897 : ℚ), (14727464/78897 : ℚ), (-14066708/78897 : ℚ), (5933722/26299 : ℚ), (13716610/78897 : ℚ), (-18397832/78897 : ℚ), (2000/117 : ℚ), (-2000/117 : ℚ), (2368/117 : ℚ), (-2368/117 : ℚ), (-152/3 : ℚ), (152/3 : ℚ), (-8 : ℚ)],
  ![(1398716/11271 : ℚ), (-1229651/11271 : ℚ), (-1433396/11271 : ℚ), (1309415/11271 : ℚ), (-6606388/56355 : ℚ), (5310223/56355 : ℚ), (7124548/56355 : ℚ), (-6504643/56355 : ℚ), (-242/117 : ℚ), (-569/234 : ℚ), (242/117 : ℚ), (569/234 : ℚ), (-184/3 : ℚ), (160/3 : ℚ), (0 : ℚ)],
  ![(-6286814/78897 : ℚ), (7470269/78897 : ℚ), (2175176/26299 : ℚ), (-2464465/26299 : ℚ), (11713798/394485 : ℚ), (-20786953/394485 : ℚ), (-4488096/131495 : ℚ), (5934541/131495 : ℚ), (1438/117 : ℚ), (-3929/234 : ℚ), (2930/117 : ℚ), (-4807/234 : ℚ), (-16/3 : ℚ), (-8/3 : ℚ), (-8 : ℚ)],
  ![(5726372/11271 : ℚ), (-6680650/11271 : ℚ), (-5629268/11271 : ℚ), (6463322/11271 : ℚ), (-29642272/56355 : ℚ), (39147482/56355 : ℚ), (29501512/56355 : ℚ), (-38856442/56355 : ℚ), (740/13 : ℚ), (-935/13 : ℚ), (-140/39 : ℚ), (413/39 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-34090382/78897 : ℚ), (9136812/26299 : ℚ), (32904904/78897 : ℚ), (-27066526/78897 : ℚ), (37567154/78897 : ℚ), (-8086620/26299 : ℚ), (-36493060/78897 : ℚ), (23396158/78897 : ℚ), (-5740/117 : ℚ), (3985/117 : ℚ), (3868/117 : ℚ), (-3049/117 : ℚ), (-152/3 : ℚ), (152/3 : ℚ), (-8 : ℚ)],
  ![(-490850/3757 : ℚ), (742569/3757 : ℚ), (523218/3757 : ℚ), (-2445035/11271 : ℚ), (2583314/18785 : ℚ), (-3992189/18785 : ℚ), (-2630234/18785 : ℚ), (12267607/56355 : ℚ), (-2462/117 : ℚ), (5041/234 : ℚ), (8702/117 : ℚ), (-19393/234 : ℚ), (-184/3 : ℚ), (160/3 : ℚ), (0 : ℚ)],
  ![(15602284/78897 : ℚ), (-10316185/78897 : ℚ), (-16787762/78897 : ℚ), (3553365/26299 : ℚ), (-97731692/394485 : ℚ), (68145317/394485 : ℚ), (103102162/394485 : ℚ), (-24154609/131495 : ℚ), (4018/117 : ℚ), (-7919/234 : ℚ), (-5890/117 : ℚ), (9791/234 : ℚ), (-16/3 : ℚ), (-8/3 : ℚ), (-8 : ℚ)]]
def xs (i : Fin 16) : ObsAssign (D2 4) :=
  fun v => ⟨i.val / 2 ^ (3 - v.val) % 2, Nat.mod_lt _ (by decide)⟩

/-- The certificate data. -/
def B : BinCert Gr 2 15 :=
  BinCert.ofProj Gr 15 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Certified R4′ sufficiency for `K4`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 4) Finset.univ = ancSub Gr (D2 4) Finset.univ ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 4), ‖M₁.Q Finset.univ - B.toParam.F 0‖ < ρ →
      LinRealisable M₁ Finset.univ :=
  B.certify 15 xs (by decide +kernel) sol (by decide +kernel)

end Cert_K4



/-! ### Batch certificates (`cert_batch.py`; districts from the R4 logs with deficit 0) -/

namespace CertG_b0

def dirM : Fin 4 → Fin 4 → Bool := ![![false, false, false, false], ![false, false, true, false], ![false, false, false, true], ![false, false, false, false]]
def uc1 : Fin 4 → Fin 4 := ![0, 1, 1, 2]
def uc2 : Fin 4 → Fin 4 := ![1, 2, 3, 3]

def Gr : SemiMarkovianGraph (Fin 4) (Fin 4) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T0 : Fin 2 → ℚ := ![(1/10 : ℚ), (1/5 : ℚ)]
def T1 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(1/5 : ℚ), (3/5 : ℚ)], ![(3/10 : ℚ), (1/2 : ℚ)]], ![![(1/2 : ℚ), (2/5 : ℚ)], ![(1/10 : ℚ), (3/10 : ℚ)]]]
def T2 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(7/10 : ℚ), (7/10 : ℚ)], ![(9/10 : ℚ), (3/5 : ℚ)]], ![![(9/10 : ℚ), (4/5 : ℚ)], ![(9/10 : ℚ), (1/2 : ℚ)]]]
def T3 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(1/10 : ℚ), (1/10 : ℚ)], ![(3/5 : ℚ), (4/5 : ℚ)]], ![![(3/5 : ℚ), (7/10 : ℚ)], ![(7/10 : ℚ), (9/10 : ℚ)]]]
def g (v : Fin 4) (o : ObsAssign (D2 4)) (y : Fin 4 → Fin 2) : ℚ :=
  if v = 0 then T0 (y 0) else if v = 1 then T1 (y 0) (y 1) (y 2) else if v = 2 then T2 (o 1) (y 1) (y 3) else if v = 3 then T3 (o 2) (y 2) (y 3) else (1/2 : ℚ)
def vj : Fin 15 → Fin 4 := ![0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2]
def cell (j : Fin 15) (o : ObsAssign (D2 4)) (y : Fin 4 → Fin 2) : Bool :=
  if j = 0 then decide (y 0 = 0) else if j = 1 then decide (y 0 = 1) else if j = 2 then decide (y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0) else if j = 3 then decide (y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 1) else if j = 4 then decide (y 0 = 0 ∧ y 1 = 1 ∧ y 2 = 0) else if j = 5 then decide (y 0 = 0 ∧ y 1 = 1 ∧ y 2 = 1) else if j = 6 then decide (y 0 = 1 ∧ y 1 = 0 ∧ y 2 = 0) else if j = 7 then decide (y 0 = 1 ∧ y 1 = 0 ∧ y 2 = 1) else if j = 8 then decide (y 0 = 1 ∧ y 1 = 1 ∧ y 2 = 0) else if j = 9 then decide (o 1 = 0 ∧ y 1 = 0 ∧ y 3 = 0) else if j = 10 then decide (o 1 = 0 ∧ y 1 = 0 ∧ y 3 = 1) else if j = 11 then decide (o 1 = 0 ∧ y 1 = 1 ∧ y 3 = 0) else if j = 12 then decide (o 1 = 0 ∧ y 1 = 1 ∧ y 3 = 1) else if j = 13 then decide (o 1 = 1 ∧ y 1 = 0 ∧ y 3 = 0) else decide (o 1 = 1 ∧ y 1 = 0 ∧ y 3 = 1)
def xs (i : Fin 16) : ObsAssign (D2 4) :=
  fun v => ⟨i.val / 2 ^ (3 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 15 → Fin 16 → ℚ := ![
  ![(74676223409581/17308676430 : ℚ), (-8705682375473/5769558810 : ℚ), (-4105104249139/17308676430 : ℚ), (-2405662644571/1923186270 : ℚ), (154906505788087/51926029290 : ℚ), (-736868062073/641062090 : ℚ), (210599343759607/51926029290 : ℚ), (-629354192752393/51926029290 : ℚ), (-3953494619969/17308676430 : ℚ), (13298978524031/17308676430 : ℚ), (9010558854911/17308676430 : ℚ), (4231125687637/5769558810 : ℚ), (-326671569883/51926029290 : ℚ), (12133818698039/17308676430 : ℚ), (-10800699211963/51926029290 : ℚ), (136702986756037/51926029290 : ℚ)],
  ![(-74658914733151/17308676430 : ℚ), (8711451934283/5769558810 : ℚ), (4122412925569/17308676430 : ℚ), (2407585830841/1923186270 : ℚ), (-154854579758797/51926029290 : ℚ), (737509124163/641062090 : ℚ), (-210547417730317/51926029290 : ℚ), (629406118781683/51926029290 : ℚ), (3936185943539/17308676430 : ℚ), (-13316287200461/17308676430 : ℚ), (-9027867531341/17308676430 : ℚ), (-4236895246447/5769558810 : ℚ), (274745540593/51926029290 : ℚ), (-12151127374469/17308676430 : ℚ), (10748773182673/51926029290 : ℚ), (-136754912785327/51926029290 : ℚ)],
  ![(-404267606154349/17308676430 : ℚ), (47469941167217/5769558810 : ℚ), (19076143367731/17308676430 : ℚ), (13265643424859/1923186270 : ℚ), (-838255953206743/51926029290 : ℚ), (12249100148491/1923186270 : ℚ), (-1173941767145623/51926029290 : ℚ), (3439800942998377/51926029290 : ℚ), (22307384532041/17308676430 : ℚ), (-73108807251959/17308676430 : ℚ), (-47950358396279/17308676430 : ℚ), (-23399688820093/5769558810 : ℚ), (4274118956707/51926029290 : ℚ), (-67037906262431/17308676430 : ℚ), (64526593532227/51926029290 : ℚ), (-748990832243773/51926029290 : ℚ)],
  ![(883381586121/320531045 : ℚ), (-338737669879/320531045 : ℚ), (-204773028997/961593135 : ℚ), (-857040004997/961593135 : ℚ), (6095239496321/2884779405 : ℚ), (-827182311893/961593135 : ℚ), (4989647750081/2884779405 : ℚ), (-17450974777919/2884779405 : ℚ), (-69383233309/320531045 : ℚ), (424432372073/961593135 : ℚ), (87755123171/320531045 : ℚ), (134475091171/320531045 : ℚ), (-345464368109/2884779405 : ℚ), (388983173297/961593135 : ℚ), (-136812483149/2884779405 : ℚ), (3797685708851/2884779405 : ℚ)],
  ![(54604181542738/2884779405 : ℚ), (-6465127333754/961593135 : ℚ), (-2526415039822/2884779405 : ℚ), (-5444206453274/961593135 : ℚ), (112868070272326/8654338215 : ℚ), (-4957299086186/961593135 : ℚ), (159147147393286/8654338215 : ℚ), (-463812365182714/8654338215 : ℚ), (-3063910386062/2884779405 : ℚ), (9933222069938/2884779405 : ℚ), (6443871904178/2884779405 : ℚ), (3185301034726/961593135 : ℚ), (-632369420434/8654338215 : ℚ), (9061899590522/2884779405 : ℚ), (-8866256172274/8654338215 : ℚ), (101069210611726/8654338215 : ℚ)],
  ![(25229354309536/1730867643 : ℚ), (-2892395902688/576955881 : ℚ), (-1322208973504/1730867643 : ℚ), (-265171423552/64106209 : ℚ), (51735088873552/5192602929 : ℚ), (-726387025424/192318627 : ℚ), (76234140529552/5192602929 : ℚ), (-222957363342448/5192602929 : ℚ), (-1177808133044/1730867643 : ℚ), (4602625785356/1730867643 : ℚ), (3183965703116/1730867643 : ℚ), (1464725141572/576955881 : ℚ), (470651545292/5192602929 : ℚ), (4204895901764/1730867643 : ℚ), (-4132045546708/5192602929 : ℚ), (48427426005292/5192602929 : ℚ)],
  ![(113107293611173/17308676430 : ℚ), (-13586564153609/5769558810 : ℚ), (-10296288705787/17308676430 : ℚ), (-3664925308643/1923186270 : ℚ), (236856685554271/51926029290 : ℚ), (-3897813287027/1923186270 : ℚ), (285136431657631/51926029290 : ℚ), (-831449626774369/51926029290 : ℚ), (-7096193101877/17308676430 : ℚ), (17774662106123/17308676430 : ℚ), (12738784745963/17308676430 : ℚ), (5517323971321/5769558810 : ℚ), (-4371810123439/51926029290 : ℚ), (16658197084187/17308676430 : ℚ), (-15457639288879/51926029290 : ℚ), (177443695479121/51926029290 : ℚ)],
  ![(-148543651814027/8654338215 : ℚ), (17369775765991/2884779405 : ℚ), (8138847123413/8654338215 : ℚ), (4807158754157/961593135 : ℚ), (-311063476901009/25963014645 : ℚ), (1473563770111/320531045 : ℚ), (-422191506323249/25963014645 : ℚ), (1260642990028751/25963014645 : ℚ), (7772295286483/8654338215 : ℚ), (-26643131361517/8654338215 : ℚ), (-18033600243277/8654338215 : ℚ), (-8483943899759/2884779405 : ℚ), (676669536761/25963014645 : ℚ), (-24319139954413/8654338215 : ℚ), (21595769869721/25963014645 : ℚ), (-273899741858279/25963014645 : ℚ)],
  ![(-6550731187562/2884779405 : ℚ), (868691796146/961593135 : ℚ), (1179696715478/2884779405 : ℚ), (675146371826/961593135 : ℚ), (-13492517327654/8654338215 : ℚ), (816235411594/961593135 : ℚ), (-12342884189894/8654338215 : ℚ), (32786728354106/8654338215 : ℚ), (536948491348/2884779405 : ℚ), (-762621732652/2884779405 : ℚ), (-648942710812/2884779405 : ℚ), (-217713063604/961593135 : ℚ), (640451278616/8654338215 : ℚ), (-745549883128/2884779405 : ℚ), (752069849576/8654338215 : ℚ), (-6651491686424/8654338215 : ℚ)],
  ![(-23426204035388/8654338215 : ℚ), (2977528636204/2884779405 : ℚ), (11335603787972/8654338215 : ℚ), (-611502438964/320531045 : ℚ), (-43527917427836/25963014645 : ℚ), (625666305932/961593135 : ℚ), (-58868321109596/25963014645 : ℚ), (201143040714404/25963014645 : ℚ), (2137920806032/8654338215 : ℚ), (-3494098529968/8654338215 : ℚ), (-3546352555408/8654338215 : ℚ), (140659534864/2884779405 : ℚ), (1983193316384/25963014645 : ℚ), (-2911041851872/8654338215 : ℚ), (4756340227424/25963014645 : ℚ), (-41198804828576/25963014645 : ℚ)],
  ![(12768832875724/8654338215 : ℚ), (-1253739588092/2884779405 : ℚ), (-13377600407956/8654338215 : ℚ), (645484018372/320531045 : ℚ), (18833283310228/25963014645 : ℚ), (-305704170436/961593135 : ℚ), (26201453290708/25963014645 : ℚ), (-93399159861292/25963014645 : ℚ), (-1599532046486/8654338215 : ℚ), (1250102233514/8654338215 : ℚ), (2604943202234/8654338215 : ℚ), (-677282257922/2884779405 : ℚ), (-1637741519782/25963014645 : ℚ), (1061799949406/8654338215 : ℚ), (-2964957559702/25963014645 : ℚ), (18190488648298/25963014645 : ℚ)],
  ![(-2516516770496/1730867643 : ℚ), (209600623168/576955881 : ℚ), (-2584330572736/1730867643 : ℚ), (258502516032/64106209 : ℚ), (-6348036262352/5192602929 : ℚ), (85955108624/192318627 : ℚ), (-10947101954192/5192602929 : ℚ), (24111760689008/5192602929 : ℚ), (-128142738776/1730867643 : ℚ), (-682660802776/1730867643 : ℚ), (-112114662616/1730867643 : ℚ), (-602392025672/576955881 : ℚ), (-593598042472/5192602929 : ℚ), (-707982258424/1730867643 : ℚ), (217923769688/5192602929 : ℚ), (-5970073891112/5192602929 : ℚ)],
  ![(1040217849610/1730867643 : ℚ), (-174075653330/576955881 : ℚ), (3326569337930/1730867643 : ℚ), (-220051083010/64106209 : ℚ), (4071737679550/5192602929 : ℚ), (-46804642150/192318627 : ℚ), (6516579769150/5192602929 : ℚ), (-14501208006850/5192602929 : ℚ), (209329323490/1730867643 : ℚ), (485608881890/1730867643 : ℚ), (-190076563390/1730867643 : ℚ), (479379656470/576955881 : ℚ), (463018448990/5192602929 : ℚ), (468016477130/1730867643 : ℚ), (31487723390/5192602929 : ℚ), (3739515499390/5192602929 : ℚ)],
  ![(510353924/2434413 : ℚ), (-48259092/811471 : ℚ), (-107299676/2434413 : ℚ), (-27845492/811471 : ℚ), (982192628/7303239 : ℚ), (-40457708/811471 : ℚ), (1495102388/7303239 : ℚ), (-4199686412/7303239 : ℚ), (6160124/2434413 : ℚ), (68980924/2434413 : ℚ), (91922524/2434413 : ℚ), (18337908/811471 : ℚ), (92707468/7303239 : ℚ), (71305156/2434413 : ℚ), (35487628/7303239 : ℚ), (553946828/7303239 : ℚ)],
  ![(-12353741086456/2884779405 : ℚ), (1417109229848/961593135 : ℚ), (593757666664/2884779405 : ℚ), (391677504296/320531045 : ℚ), (-25353119030032/8654338215 : ℚ), (354661943184/320531045 : ℚ), (-37533355494352/8654338215 : ℚ), (109625717905648/8654338215 : ℚ), (581861130134/2884779405 : ℚ), (-2274966573866/2884779405 : ℚ), (-1553443072346/2884779405 : ℚ), (-726054986782/961593135 : ℚ), (-193661728442/8654338215 : ℚ), (-2076823570814/2884779405 : ℚ), (1873952298838/8654338215 : ℚ), (-23540120701162/8654338215 : ℚ)]]
def rA : Fin 0 → Finset (Fin 4) := ![]
def r1i : Fin 0 → Fin 16 := ![]
def r2i : Fin 0 → Fin 16 := ![]
def WT : Fin 16 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 16 → Fin 16 → ℚ := ![
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 4) := {0, 1, 2, 3}

/-- The certificate data. -/
def B : GenCert Gr C0 2 15 :=
  GenCert.ofProj Gr C0 15 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b0`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 4) C0 = ancSub Gr (D2 4) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 4), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b0

namespace CertG_b1

def dirM : Fin 3 → Fin 3 → Bool := ![![false, true, false], ![false, false, false], ![false, false, false]]
def uc1 : Fin 3 → Fin 3 := ![0, 0, 1]
def uc2 : Fin 3 → Fin 3 := ![1, 2, 2]

def Gr : SemiMarkovianGraph (Fin 3) (Fin 3) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T0 : Fin 2 → Fin 2 → ℚ := ![![(1/10 : ℚ), (1/5 : ℚ)], ![(1/5 : ℚ), (3/5 : ℚ)]]
def T1 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(3/10 : ℚ), (1/2 : ℚ)], ![(1/2 : ℚ), (2/5 : ℚ)]], ![![(1/10 : ℚ), (3/10 : ℚ)], ![(7/10 : ℚ), (7/10 : ℚ)]]]
def T2 : Fin 2 → Fin 2 → ℚ := ![![(9/10 : ℚ), (3/5 : ℚ)], ![(9/10 : ℚ), (4/5 : ℚ)]]
def g (v : Fin 3) (o : ObsAssign (D2 3)) (y : Fin 3 → Fin 2) : ℚ :=
  if v = 0 then T0 (y 0) (y 1) else if v = 1 then T1 (o 0) (y 0) (y 2) else if v = 2 then T2 (y 1) (y 2) else (1/2 : ℚ)
def vj : Fin 7 → Fin 3 := ![0, 0, 0, 0, 1, 1, 2]
def cell (j : Fin 7) (o : ObsAssign (D2 3)) (y : Fin 3 → Fin 2) : Bool :=
  if j = 0 then decide (y 0 = 0 ∧ y 1 = 0) else if j = 1 then decide (y 0 = 0 ∧ y 1 = 1) else if j = 2 then decide (y 0 = 1 ∧ y 1 = 0) else if j = 3 then decide (y 0 = 1 ∧ y 1 = 1) else if j = 4 then decide (o 0 = 0 ∧ y 0 = 0 ∧ y 2 = 0) else if j = 5 then decide (o 0 = 0 ∧ y 0 = 0 ∧ y 2 = 1) else decide (y 1 = 0 ∧ y 2 = 0)
def xs (i : Fin 8) : ObsAssign (D2 3) :=
  fun v => ⟨i.val / 2 ^ (2 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 7 → Fin 8 → ℚ := ![
  ![(-99/10 : ℚ), (171/10 : ℚ), (-99/10 : ℚ), (171/10 : ℚ), (-141/10 : ℚ), (429/10 : ℚ), (-1/10 : ℚ), (-431/10 : ℚ)],
  ![(107/10 : ℚ), (-163/10 : ℚ), (107/10 : ℚ), (-163/10 : ℚ), (173/10 : ℚ), (-397/10 : ℚ), (-47/10 : ℚ), (383/10 : ℚ)],
  ![(-1/10 : ℚ), (69/10 : ℚ), (-1/10 : ℚ), (69/10 : ℚ), (101/10 : ℚ), (-529/10 : ℚ), (-39/10 : ℚ), (331/10 : ℚ)],
  ![(13/10 : ℚ), (-57/10 : ℚ), (13/10 : ℚ), (-57/10 : ℚ), (-153/10 : ℚ), (477/10 : ℚ), (67/10 : ℚ), (-303/10 : ℚ)],
  ![(343/15 : ℚ), (-923/15 : ℚ), (-99/5 : ℚ), (279/5 : ℚ), (-9/5 : ℚ), (109/5 : ℚ), (-7/15 : ℚ), (-253/15 : ℚ)],
  ![(-43/5 : ℚ), (379/5 : ℚ), (37/5 : ℚ), (-341/5 : ℚ), (11/5 : ℚ), (-107/5 : ℚ), (-9/5 : ℚ), (73/5 : ℚ)],
  ![(2 : ℚ), (-2 : ℚ), (2 : ℚ), (-2 : ℚ), (2 : ℚ), (-2 : ℚ), (2 : ℚ), (-2 : ℚ)]]
def rA : Fin 0 → Finset (Fin 3) := ![]
def r1i : Fin 0 → Fin 8 := ![]
def r2i : Fin 0 → Fin 8 := ![]
def WT : Fin 8 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 8 → Fin 8 → ℚ := ![
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 3) := {0, 1, 2}

/-- The certificate data. -/
def B : GenCert Gr C0 2 7 :=
  GenCert.ofProj Gr C0 7 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b1`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 3) C0 = ancSub Gr (D2 3) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 3), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b1

namespace CertG_b2

def dirM : Fin 3 → Fin 3 → Bool := ![![false, false, false], ![false, false, true], ![false, false, false]]
def uc1 : Fin 2 → Fin 3 := ![0, 1]
def uc2 : Fin 2 → Fin 3 := ![1, 2]

def Gr : SemiMarkovianGraph (Fin 3) (Fin 2) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T0 : Fin 2 → ℚ := ![(1/10 : ℚ), (1/5 : ℚ)]
def T1 : Fin 2 → Fin 2 → ℚ := ![![(1/5 : ℚ), (3/5 : ℚ)], ![(3/10 : ℚ), (1/2 : ℚ)]]
def T2 : Fin 2 → Fin 2 → ℚ := ![![(1/2 : ℚ), (2/5 : ℚ)], ![(1/10 : ℚ), (3/10 : ℚ)]]
def g (v : Fin 3) (o : ObsAssign (D2 3)) (y : Fin 2 → Fin 2) : ℚ :=
  if v = 0 then T0 (y 0) else if v = 1 then T1 (y 0) (y 1) else if v = 2 then T2 (o 1) (y 1) else (1/2 : ℚ)
def vj : Fin 7 → Fin 3 := ![0, 0, 1, 1, 1, 2, 2]
def cell (j : Fin 7) (o : ObsAssign (D2 3)) (y : Fin 2 → Fin 2) : Bool :=
  if j = 0 then decide (y 0 = 0) else if j = 1 then decide (y 0 = 1) else if j = 2 then decide (y 0 = 0 ∧ y 1 = 0) else if j = 3 then decide (y 0 = 0 ∧ y 1 = 1) else if j = 4 then decide (y 0 = 1 ∧ y 1 = 0) else if j = 5 then decide (o 1 = 0 ∧ y 1 = 0) else decide (o 1 = 0 ∧ y 1 = 1)
def xs (i : Fin 8) : ObsAssign (D2 3) :=
  fun v => ⟨i.val / 2 ^ (2 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 7 → Fin 8 → ℚ := ![
  ![(21 : ℚ), (21 : ℚ), (-141 : ℚ), (39 : ℚ), (11 : ℚ), (11 : ℚ), (29 : ℚ), (9 : ℚ)],
  ![(-20 : ℚ), (-20 : ℚ), (142 : ℚ), (-38 : ℚ), (-12 : ℚ), (-12 : ℚ), (-30 : ℚ), (-10 : ℚ)],
  ![(-22 : ℚ), (-22 : ℚ), (28 : ℚ), (8 : ℚ), (2 : ℚ), (2 : ℚ), (12 : ℚ), (-8 : ℚ)],
  ![(4 : ℚ), (4 : ℚ), (-14 : ℚ), (6 : ℚ), (4 : ℚ), (4 : ℚ), (-14 : ℚ), (6 : ℚ)],
  ![(20 : ℚ), (20 : ℚ), (-16 : ℚ), (-16 : ℚ), (-4 : ℚ), (-4 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1073/4 : ℚ), (-807/4 : ℚ), (-713/4 : ℚ), (227/4 : ℚ), (-137/4 : ℚ), (183/4 : ℚ), (167/4 : ℚ), (7/4 : ℚ)],
  ![(-479/4 : ℚ), (361/4 : ℚ), (319/4 : ℚ), (-101/4 : ℚ), (71/4 : ℚ), (-89/4 : ℚ), (-81/4 : ℚ), (-1/4 : ℚ)]]
def rA : Fin 0 → Finset (Fin 3) := ![]
def r1i : Fin 0 → Fin 8 := ![]
def r2i : Fin 0 → Fin 8 := ![]
def WT : Fin 8 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 8 → Fin 8 → ℚ := ![
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 3) := {0, 1, 2}

/-- The certificate data. -/
def B : GenCert Gr C0 2 7 :=
  GenCert.ofProj Gr C0 7 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b2`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 3) C0 = ancSub Gr (D2 3) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 3), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b2

namespace CertG_b7

def dirM : Fin 3 → Fin 3 → Bool := ![![false, true, true], ![false, false, false], ![false, false, false]]
def uc1 : Fin 3 → Fin 3 := ![0, 0, 1]
def uc2 : Fin 3 → Fin 3 := ![1, 2, 2]

def Gr : SemiMarkovianGraph (Fin 3) (Fin 3) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T0 : Fin 2 → Fin 2 → ℚ := ![![(1/10 : ℚ), (1/5 : ℚ)], ![(1/5 : ℚ), (3/5 : ℚ)]]
def T1 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(3/10 : ℚ), (1/2 : ℚ)], ![(1/2 : ℚ), (2/5 : ℚ)]], ![![(1/10 : ℚ), (3/10 : ℚ)], ![(7/10 : ℚ), (7/10 : ℚ)]]]
def T2 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(9/10 : ℚ), (3/5 : ℚ)], ![(9/10 : ℚ), (4/5 : ℚ)]], ![![(9/10 : ℚ), (1/2 : ℚ)], ![(1/10 : ℚ), (1/10 : ℚ)]]]
def g (v : Fin 3) (o : ObsAssign (D2 3)) (y : Fin 3 → Fin 2) : ℚ :=
  if v = 0 then T0 (y 0) (y 1) else if v = 1 then T1 (o 0) (y 0) (y 2) else if v = 2 then T2 (o 0) (y 1) (y 2) else (1/2 : ℚ)
def vj : Fin 7 → Fin 3 := ![0, 0, 0, 0, 1, 1, 2]
def cell (j : Fin 7) (o : ObsAssign (D2 3)) (y : Fin 3 → Fin 2) : Bool :=
  if j = 0 then decide (y 0 = 0 ∧ y 1 = 0) else if j = 1 then decide (y 0 = 0 ∧ y 1 = 1) else if j = 2 then decide (y 0 = 1 ∧ y 1 = 0) else if j = 3 then decide (y 0 = 1 ∧ y 1 = 1) else if j = 4 then decide (o 0 = 0 ∧ y 0 = 0 ∧ y 2 = 0) else if j = 5 then decide (o 0 = 0 ∧ y 0 = 0 ∧ y 2 = 1) else decide (o 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0)
def xs (i : Fin 8) : ObsAssign (D2 3) :=
  fun v => ⟨i.val / 2 ^ (2 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 7 → Fin 8 → ℚ := ![
  ![(1/2 : ℚ), (1/2 : ℚ), (1/2 : ℚ), (1/2 : ℚ), (31/8 : ℚ), (1/8 : ℚ), (-59/8 : ℚ), (11/8 : ℚ)],
  ![(3/10 : ℚ), (3/10 : ℚ), (3/10 : ℚ), (3/10 : ℚ), (-27/40 : ℚ), (123/40 : ℚ), (103/40 : ℚ), (-247/40 : ℚ)],
  ![(5/6 : ℚ), (5/6 : ℚ), (5/6 : ℚ), (5/6 : ℚ), (-205/24 : ℚ), (15/8 : ℚ), (65/24 : ℚ), (5/8 : ℚ)],
  ![(11/30 : ℚ), (11/30 : ℚ), (11/30 : ℚ), (11/30 : ℚ), (401/120 : ℚ), (-283/40 : ℚ), (11/120 : ℚ), (87/40 : ℚ)],
  ![(5741/225 : ℚ), (-14659/225 : ℚ), (-3859/225 : ℚ), (11741/225 : ℚ), (4931/900 : ℚ), (309/100 : ℚ), (-2959/900 : ℚ), (-203/300 : ℚ)],
  ![(-2531/225 : ℚ), (17869/225 : ℚ), (1069/225 : ℚ), (-14531/225 : ℚ), (-4571/900 : ℚ), (-269/100 : ℚ), (919/900 : ℚ), (-159/100 : ℚ)],
  ![(86/9 : ℚ), (-154/9 : ℚ), (86/9 : ℚ), (-154/9 : ℚ), (14/9 : ℚ), (6 : ℚ), (14/9 : ℚ), (6 : ℚ)]]
def rA : Fin 0 → Finset (Fin 3) := ![]
def r1i : Fin 0 → Fin 8 := ![]
def r2i : Fin 0 → Fin 8 := ![]
def WT : Fin 8 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 8 → Fin 8 → ℚ := ![
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 3) := {0, 1, 2}

/-- The certificate data. -/
def B : GenCert Gr C0 2 7 :=
  GenCert.ofProj Gr C0 7 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b7`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 3) C0 = ancSub Gr (D2 3) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 3), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b7

namespace CertG_b10

def dirM : Fin 4 → Fin 4 → Bool := ![![false, true, false, true], ![false, false, true, false], ![false, false, false, true], ![false, false, false, false]]
def uc1 : Fin 2 → Fin 4 := ![1, 2]
def uc2 : Fin 2 → Fin 4 := ![2, 3]

def Gr : SemiMarkovianGraph (Fin 4) (Fin 2) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T1 : Fin 2 → Fin 2 → ℚ := ![![(1/10 : ℚ), (1/5 : ℚ)], ![(1/5 : ℚ), (3/5 : ℚ)]]
def T2 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(3/10 : ℚ), (1/2 : ℚ)], ![(1/2 : ℚ), (2/5 : ℚ)]], ![![(1/10 : ℚ), (3/10 : ℚ)], ![(7/10 : ℚ), (7/10 : ℚ)]]]
def T3 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(9/10 : ℚ), (3/5 : ℚ)], ![(9/10 : ℚ), (4/5 : ℚ)]], ![![(9/10 : ℚ), (1/2 : ℚ)], ![(1/10 : ℚ), (1/10 : ℚ)]]]
def g (v : Fin 4) (o : ObsAssign (D2 4)) (y : Fin 2 → Fin 2) : ℚ :=
  if v = 1 then T1 (o 0) (y 0) else if v = 2 then T2 (o 1) (y 0) (y 1) else if v = 3 then T3 (o 2) (o 0) (y 1) else (1/2 : ℚ)
def vj : Fin 14 → Fin 4 := ![1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3]
def cell (j : Fin 14) (o : ObsAssign (D2 4)) (y : Fin 2 → Fin 2) : Bool :=
  if j = 0 then decide (o 0 = 0 ∧ y 0 = 0) else if j = 1 then decide (o 0 = 0 ∧ y 0 = 1) else if j = 2 then decide (o 0 = 1 ∧ y 0 = 0) else if j = 3 then decide (o 0 = 1 ∧ y 0 = 1) else if j = 4 then decide (o 1 = 0 ∧ y 0 = 0 ∧ y 1 = 0) else if j = 5 then decide (o 1 = 0 ∧ y 0 = 0 ∧ y 1 = 1) else if j = 6 then decide (o 1 = 0 ∧ y 0 = 1 ∧ y 1 = 0) else if j = 7 then decide (o 1 = 0 ∧ y 0 = 1 ∧ y 1 = 1) else if j = 8 then decide (o 1 = 1 ∧ y 0 = 0 ∧ y 1 = 0) else if j = 9 then decide (o 1 = 1 ∧ y 0 = 1 ∧ y 1 = 0) else if j = 10 then decide (o 2 = 0 ∧ o 0 = 0 ∧ y 1 = 0) else if j = 11 then decide (o 2 = 0 ∧ o 0 = 0 ∧ y 1 = 1) else if j = 12 then decide (o 2 = 1 ∧ o 0 = 1 ∧ y 1 = 0) else decide (o 2 = 1 ∧ o 0 = 1 ∧ y 1 = 1)
def xs (i : Fin 16) : ObsAssign (D2 4) :=
  fun v => ⟨i.val / 2 ^ (3 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 14 → Fin 16 → ℚ := ![
  ![(7/4 : ℚ), (7/4 : ℚ), (7/4 : ℚ), (7/4 : ℚ), (13/4 : ℚ), (13/4 : ℚ), (23/4 : ℚ), (-77/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-3/4 : ℚ), (-3/4 : ℚ), (-3/4 : ℚ), (-3/4 : ℚ), (-17/4 : ℚ), (-17/4 : ℚ), (-27/4 : ℚ), (73/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-33/4 : ℚ), (-33/4 : ℚ), (-33/4 : ℚ), (-33/4 : ℚ), (-87/4 : ℚ), (313/4 : ℚ), (-47/4 : ℚ), (-47/4 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (37/4 : ℚ), (37/4 : ℚ), (37/4 : ℚ), (37/4 : ℚ), (83/4 : ℚ), (-317/4 : ℚ), (43/4 : ℚ), (43/4 : ℚ)],
  ![(51/2 : ℚ), (51/2 : ℚ), (-249/2 : ℚ), (351/2 : ℚ), (9/2 : ℚ), (9/2 : ℚ), (39/2 : ℚ), (-261/2 : ℚ), (-177/2 : ℚ), (623/2 : ℚ), (-17/2 : ℚ), (-17/2 : ℚ), (17/2 : ℚ), (-383/2 : ℚ), (-23/2 : ℚ), (-23/2 : ℚ)],
  ![(171/4 : ℚ), (171/4 : ℚ), (291/4 : ℚ), (-909/4 : ℚ), (9/4 : ℚ), (9/4 : ℚ), (-21/4 : ℚ), (279/4 : ℚ), (303/4 : ℚ), (-1297/4 : ℚ), (143/4 : ℚ), (143/4 : ℚ), (57/4 : ℚ), (457/4 : ℚ), (97/4 : ℚ), (97/4 : ℚ)],
  ![(-17/2 : ℚ), (-17/2 : ℚ), (83/2 : ℚ), (-117/2 : ℚ), (-3/2 : ℚ), (-3/2 : ℚ), (-13/2 : ℚ), (87/2 : ℚ), (177/4 : ℚ), (-623/4 : ℚ), (17/4 : ℚ), (17/4 : ℚ), (-17/4 : ℚ), (383/4 : ℚ), (23/4 : ℚ), (23/4 : ℚ)],
  ![(-57/4 : ℚ), (-57/4 : ℚ), (-97/4 : ℚ), (303/4 : ℚ), (-3/4 : ℚ), (-3/4 : ℚ), (7/4 : ℚ), (-93/4 : ℚ), (-303/8 : ℚ), (1297/8 : ℚ), (-143/8 : ℚ), (-143/8 : ℚ), (-57/8 : ℚ), (-457/8 : ℚ), (-97/8 : ℚ), (-97/8 : ℚ)],
  ![(27/14 : ℚ), (27/14 : ℚ), (27/14 : ℚ), (27/14 : ℚ), (33/14 : ℚ), (33/14 : ℚ), (163/14 : ℚ), (-337/14 : ℚ), (173/7 : ℚ), (173/7 : ℚ), (173/7 : ℚ), (173/7 : ℚ), (467/7 : ℚ), (-219 : ℚ), (187/7 : ℚ), (187/7 : ℚ)],
  ![(-27/7 : ℚ), (-27/7 : ℚ), (-27/7 : ℚ), (-27/7 : ℚ), (-33/7 : ℚ), (-33/7 : ℚ), (-163/7 : ℚ), (337/7 : ℚ), (-1557/56 : ℚ), (-1557/56 : ℚ), (-1557/56 : ℚ), (-1557/56 : ℚ), (-4203/56 : ℚ), (1971/8 : ℚ), (-1683/56 : ℚ), (-1683/56 : ℚ)],
  ![(1850/39 : ℚ), (-850/9 : ℚ), (395/9 : ℚ), (-7315/117 : ℚ), (250/39 : ℚ), (3350/117 : ℚ), (815/117 : ℚ), (2765/117 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-110/3 : ℚ), (670/9 : ℚ), (-305/9 : ℚ), (445/9 : ℚ), (-10/3 : ℚ), (-230/9 : ℚ), (-35/9 : ℚ), (-185/9 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (110/109 : ℚ), (110/109 : ℚ), (-2950/109 : ℚ), (450/109 : ℚ), (110/109 : ℚ), (110/109 : ℚ), (20 : ℚ), (-120/109 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-200/109 : ℚ), (-200/109 : ℚ), (3580/109 : ℚ), (-620/109 : ℚ), (-200/109 : ℚ), (-200/109 : ℚ), (-20 : ℚ), (20/109 : ℚ)]]
def rA : Fin 0 → Finset (Fin 4) := ![]
def r1i : Fin 0 → Fin 16 := ![]
def r2i : Fin 0 → Fin 16 := ![]
def WT : Fin 16 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 16 → Fin 16 → ℚ := ![
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 4) := {1, 2, 3}

/-- The certificate data. -/
def B : GenCert Gr C0 2 14 :=
  GenCert.ofProj Gr C0 14 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b10`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 4) C0 = ancSub Gr (D2 4) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 4), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b10

namespace CertG_b11

def dirM : Fin 4 → Fin 4 → Bool := ![![false, true, true, false], ![false, false, true, true], ![false, false, false, true], ![false, false, false, false]]
def uc1 : Fin 3 → Fin 4 := ![1, 2, 1]
def uc2 : Fin 3 → Fin 4 := ![2, 3, 3]

def Gr : SemiMarkovianGraph (Fin 4) (Fin 3) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T1 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(1/10 : ℚ), (1/5 : ℚ)], ![(1/5 : ℚ), (3/5 : ℚ)]], ![![(3/10 : ℚ), (1/2 : ℚ)], ![(1/2 : ℚ), (2/5 : ℚ)]]]
def T2 : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![![(1/10 : ℚ), (3/10 : ℚ)], ![(7/10 : ℚ), (7/10 : ℚ)]], ![![(9/10 : ℚ), (3/5 : ℚ)], ![(9/10 : ℚ), (4/5 : ℚ)]]], ![![![(9/10 : ℚ), (1/2 : ℚ)], ![(1/10 : ℚ), (1/10 : ℚ)]], ![![(3/5 : ℚ), (4/5 : ℚ)], ![(3/5 : ℚ), (7/10 : ℚ)]]]]
def T3 : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![![(7/10 : ℚ), (9/10 : ℚ)], ![(3/10 : ℚ), (9/10 : ℚ)]], ![![(3/10 : ℚ), (2/5 : ℚ)], ![(2/5 : ℚ), (1/10 : ℚ)]]], ![![![(3/10 : ℚ), (3/5 : ℚ)], ![(3/10 : ℚ), (3/10 : ℚ)]], ![![(9/10 : ℚ), (9/10 : ℚ)], ![(3/5 : ℚ), (9/10 : ℚ)]]]]
def g (v : Fin 4) (o : ObsAssign (D2 4)) (y : Fin 3 → Fin 2) : ℚ :=
  if v = 1 then T1 (o 0) (y 0) (y 2) else if v = 2 then T2 (o 1) (o 0) (y 0) (y 1) else if v = 3 then T3 (o 1) (o 2) (y 1) (y 2) else (1/2 : ℚ)
def vj : Fin 14 → Fin 4 := ![1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2]
def cell (j : Fin 14) (o : ObsAssign (D2 4)) (y : Fin 3 → Fin 2) : Bool :=
  if j = 0 then decide (o 0 = 0 ∧ y 0 = 0 ∧ y 2 = 0) else if j = 1 then decide (o 0 = 0 ∧ y 0 = 0 ∧ y 2 = 1) else if j = 2 then decide (o 0 = 0 ∧ y 0 = 1 ∧ y 2 = 0) else if j = 3 then decide (o 0 = 0 ∧ y 0 = 1 ∧ y 2 = 1) else if j = 4 then decide (o 0 = 1 ∧ y 0 = 0 ∧ y 2 = 0) else if j = 5 then decide (o 0 = 1 ∧ y 0 = 0 ∧ y 2 = 1) else if j = 6 then decide (o 0 = 1 ∧ y 0 = 1 ∧ y 2 = 0) else if j = 7 then decide (o 0 = 1 ∧ y 0 = 1 ∧ y 2 = 1) else if j = 8 then decide (o 1 = 0 ∧ o 0 = 0 ∧ y 0 = 0 ∧ y 1 = 0) else if j = 9 then decide (o 1 = 0 ∧ o 0 = 0 ∧ y 0 = 0 ∧ y 1 = 1) else if j = 10 then decide (o 1 = 0 ∧ o 0 = 0 ∧ y 0 = 1 ∧ y 1 = 0) else if j = 11 then decide (o 1 = 0 ∧ o 0 = 1 ∧ y 0 = 0 ∧ y 1 = 0) else if j = 12 then decide (o 1 = 0 ∧ o 0 = 1 ∧ y 0 = 0 ∧ y 1 = 1) else decide (o 1 = 0 ∧ o 0 = 1 ∧ y 0 = 1 ∧ y 1 = 0)
def xs (i : Fin 16) : ObsAssign (D2 4) :=
  fun v => ⟨i.val / 2 ^ (3 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 14 → Fin 16 → ℚ := ![
  ![(-49/114 : ℚ), (-49/114 : ℚ), (-49/114 : ℚ), (-49/114 : ℚ), (1769/114 : ℚ), (-1831/114 : ℚ), (-71/114 : ℚ), (329/114 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(67/38 : ℚ), (67/38 : ℚ), (67/38 : ℚ), (67/38 : ℚ), (-767/38 : ℚ), (433/38 : ℚ), (299/114 : ℚ), (-101/114 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(365/114 : ℚ), (365/114 : ℚ), (365/114 : ℚ), (365/114 : ℚ), (-215/38 : ℚ), (1355/114 : ℚ), (715/114 : ℚ), (-2885/114 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-289/114 : ℚ), (-289/114 : ℚ), (-289/114 : ℚ), (-289/114 : ℚ), (949/114 : ℚ), (-1051/114 : ℚ), (-1171/114 : ℚ), (2429/114 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-82/3 : ℚ), (-82/3 : ℚ), (-82/3 : ℚ), (-82/3 : ℚ), (54 : ℚ), (-238/3 : ℚ), (-66 : ℚ), (602/3 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (64/3 : ℚ), (64/3 : ℚ), (64/3 : ℚ), (64/3 : ℚ), (-88 : ℚ), (136/3 : ℚ), (112 : ℚ), (-464/3 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (244/9 : ℚ), (244/9 : ℚ), (244/9 : ℚ), (244/9 : ℚ), (-244/9 : ℚ), (556/9 : ℚ), (556/9 : ℚ), (-1844/9 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-172/9 : ℚ), (-172/9 : ℚ), (-172/9 : ℚ), (-172/9 : ℚ), (532/9 : ℚ), (-268/9 : ℚ), (-988/9 : ℚ), (1412/9 : ℚ)],
  ![(-22850/19 : ℚ), (30350/19 : ℚ), (-43370/19 : ℚ), (2230/19 : ℚ), (29650/57 : ℚ), (-29050/19 : ℚ), (-77590/57 : ℚ), (78670/19 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(9422/171 : ℚ), (-13378/171 : ℚ), (34502/171 : ℚ), (-11098/171 : ℚ), (-11942/171 : ℚ), (13658/171 : ℚ), (9418/171 : ℚ), (-3398/19 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(49703/114 : ℚ), (-64297/114 : ℚ), (88463/114 : ℚ), (-2737/114 : ℚ), (-6601/38 : ℚ), (61397/114 : ℚ), (56237/114 : ℚ), (-56321/38 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (125410/351 : ℚ), (-45590/351 : ℚ), (186070/351 : ℚ), (38470/351 : ℚ), (122510/351 : ℚ), (26110/351 : ℚ), (263110/351 : ℚ), (-716090/351 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1610/27 : ℚ), (-190/27 : ℚ), (3590/27 : ℚ), (-10/27 : ℚ), (-410/27 : ℚ), (1190/27 : ℚ), (4310/27 : ℚ), (-10090/27 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-43178/117 : ℚ), (14422/117 : ℚ), (-69818/117 : ℚ), (-12218/117 : ℚ), (-35422/117 : ℚ), (-13022/117 : ℚ), (-93182/117 : ℚ), (252418/117 : ℚ)]]
def rA : Fin 0 → Finset (Fin 4) := ![]
def r1i : Fin 0 → Fin 16 := ![]
def r2i : Fin 0 → Fin 16 := ![]
def WT : Fin 16 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 16 → Fin 16 → ℚ := ![
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 4) := {1, 2, 3}

/-- The certificate data. -/
def B : GenCert Gr C0 2 14 :=
  GenCert.ofProj Gr C0 14 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b11`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 4) C0 = ancSub Gr (D2 4) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 4), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b11

namespace CertG_b12

def dirM : Fin 3 → Fin 3 → Bool := ![![false, false, false], ![false, false, true], ![false, false, false]]
def uc1 : Fin 3 → Fin 3 := ![0, 1, 0]
def uc2 : Fin 3 → Fin 3 := ![1, 2, 2]

def Gr : SemiMarkovianGraph (Fin 3) (Fin 3) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T0 : Fin 2 → Fin 2 → ℚ := ![![(1/10 : ℚ), (1/5 : ℚ)], ![(1/5 : ℚ), (3/5 : ℚ)]]
def T1 : Fin 2 → Fin 2 → ℚ := ![![(3/10 : ℚ), (1/2 : ℚ)], ![(1/2 : ℚ), (2/5 : ℚ)]]
def T2 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(1/10 : ℚ), (3/10 : ℚ)], ![(7/10 : ℚ), (7/10 : ℚ)]], ![![(9/10 : ℚ), (3/5 : ℚ)], ![(9/10 : ℚ), (4/5 : ℚ)]]]
def g (v : Fin 3) (o : ObsAssign (D2 3)) (y : Fin 3 → Fin 2) : ℚ :=
  if v = 0 then T0 (y 0) (y 2) else if v = 1 then T1 (y 0) (y 1) else if v = 2 then T2 (o 1) (y 1) (y 2) else (1/2 : ℚ)
def vj : Fin 7 → Fin 3 := ![0, 0, 0, 0, 1, 1, 2]
def cell (j : Fin 7) (o : ObsAssign (D2 3)) (y : Fin 3 → Fin 2) : Bool :=
  if j = 0 then decide (y 0 = 0 ∧ y 2 = 0) else if j = 1 then decide (y 0 = 0 ∧ y 2 = 1) else if j = 2 then decide (y 0 = 1 ∧ y 2 = 0) else if j = 3 then decide (y 0 = 1 ∧ y 2 = 1) else if j = 4 then decide (y 0 = 0 ∧ y 1 = 0) else if j = 5 then decide (y 0 = 0 ∧ y 1 = 1) else decide (o 1 = 0 ∧ y 1 = 0 ∧ y 2 = 0)
def xs (i : Fin 8) : ObsAssign (D2 3) :=
  fun v => ⟨i.val / 2 ^ (2 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 7 → Fin 8 → ℚ := ![
  ![(41781/536 : ℚ), (-14499/536 : ℚ), (-5773/536 : ℚ), (-23813/536 : ℚ), (-9227/536 : ℚ), (1693/536 : ℚ), (-2061/536 : ℚ), (11899/536 : ℚ)],
  ![(-61077/536 : ℚ), (-4797/536 : ℚ), (22925/536 : ℚ), (40965/536 : ℚ), (13515/536 : ℚ), (2595/536 : ℚ), (-83/536 : ℚ), (-14043/536 : ℚ)],
  ![(-27013/268 : ℚ), (7827/268 : ℚ), (7581/268 : ℚ), (10581/268 : ℚ), (6299/268 : ℚ), (-461/268 : ℚ), (893/268 : ℚ), (-5707/268 : ℚ)],
  ![(37197/268 : ℚ), (2357/268 : ℚ), (-15621/268 : ℚ), (-18621/268 : ℚ), (-8979/268 : ℚ), (-2219/268 : ℚ), (-357/268 : ℚ), (6243/268 : ℚ)],
  ![(7 : ℚ), (7 : ℚ), (13 : ℚ), (-27 : ℚ), (7 : ℚ), (7 : ℚ), (13 : ℚ), (-27 : ℚ)],
  ![(-5 : ℚ), (-5 : ℚ), (-15 : ℚ), (25 : ℚ), (-5 : ℚ), (-5 : ℚ), (-15 : ℚ), (25 : ℚ)],
  ![(51/4 : ℚ), (11/4 : ℚ), (69/4 : ℚ), (-131/4 : ℚ), (51/4 : ℚ), (11/4 : ℚ), (69/4 : ℚ), (-131/4 : ℚ)]]
def rA : Fin 0 → Finset (Fin 3) := ![]
def r1i : Fin 0 → Fin 8 := ![]
def r2i : Fin 0 → Fin 8 := ![]
def WT : Fin 8 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 8 → Fin 8 → ℚ := ![
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 3) := {0, 1, 2}

/-- The certificate data. -/
def B : GenCert Gr C0 2 7 :=
  GenCert.ofProj Gr C0 7 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b12`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 3) C0 = ancSub Gr (D2 3) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 3), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b12

namespace CertG_b14

def dirM : Fin 4 → Fin 4 → Bool := ![![false, true, false, false], ![false, false, false, false], ![false, false, false, false], ![false, false, false, false]]
def uc1 : Fin 3 → Fin 4 := ![1, 2, 1]
def uc2 : Fin 3 → Fin 4 := ![2, 3, 3]

def Gr : SemiMarkovianGraph (Fin 4) (Fin 3) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T1 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(1/10 : ℚ), (1/5 : ℚ)], ![(1/5 : ℚ), (3/5 : ℚ)]], ![![(3/10 : ℚ), (1/2 : ℚ)], ![(1/2 : ℚ), (2/5 : ℚ)]]]
def T2 : Fin 2 → Fin 2 → ℚ := ![![(1/10 : ℚ), (3/10 : ℚ)], ![(7/10 : ℚ), (7/10 : ℚ)]]
def T3 : Fin 2 → Fin 2 → ℚ := ![![(9/10 : ℚ), (3/5 : ℚ)], ![(9/10 : ℚ), (4/5 : ℚ)]]
def g (v : Fin 4) (o : ObsAssign (D2 4)) (y : Fin 3 → Fin 2) : ℚ :=
  if v = 1 then T1 (o 0) (y 0) (y 2) else if v = 2 then T2 (y 0) (y 1) else if v = 3 then T3 (y 1) (y 2) else (1/2 : ℚ)
def vj : Fin 11 → Fin 4 := ![1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 3]
def cell (j : Fin 11) (o : ObsAssign (D2 4)) (y : Fin 3 → Fin 2) : Bool :=
  if j = 0 then decide (o 0 = 0 ∧ y 0 = 0 ∧ y 2 = 0) else if j = 1 then decide (o 0 = 0 ∧ y 0 = 0 ∧ y 2 = 1) else if j = 2 then decide (o 0 = 0 ∧ y 0 = 1 ∧ y 2 = 0) else if j = 3 then decide (o 0 = 0 ∧ y 0 = 1 ∧ y 2 = 1) else if j = 4 then decide (o 0 = 1 ∧ y 0 = 0 ∧ y 2 = 0) else if j = 5 then decide (o 0 = 1 ∧ y 0 = 0 ∧ y 2 = 1) else if j = 6 then decide (o 0 = 1 ∧ y 0 = 1 ∧ y 2 = 0) else if j = 7 then decide (o 0 = 1 ∧ y 0 = 1 ∧ y 2 = 1) else if j = 8 then decide (y 0 = 0 ∧ y 1 = 0) else if j = 9 then decide (y 0 = 0 ∧ y 1 = 1) else decide (y 1 = 0 ∧ y 2 = 0)
def xs (i : Fin 16) : ObsAssign (D2 4) :=
  fun v => ⟨i.val / 2 ^ (3 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 11 → Fin 16 → ℚ := ![
  ![(-19/10 : ℚ), (511/110 : ℚ), (129/22 : ℚ), (-247/22 : ℚ), (35/22 : ℚ), (-61/22 : ℚ), (-251/110 : ℚ), (669/110 : ℚ), (-17/110 : ℚ), (103/110 : ℚ), (197/110 : ℚ), (-283/110 : ℚ), (-17/110 : ℚ), (103/110 : ℚ), (197/110 : ℚ), (-283/110 : ℚ)],
  ![(0 : ℚ), (-72/11 : ℚ), (-26/11 : ℚ), (162/11 : ℚ), (-12/11 : ℚ), (36/11 : ℚ), (2/11 : ℚ), (-90/11 : ℚ), (-6/11 : ℚ), (-18/11 : ℚ), (-12/11 : ℚ), (36/11 : ℚ), (-6/11 : ℚ), (-18/11 : ℚ), (-12/11 : ℚ), (36/11 : ℚ)],
  ![(133/20 : ℚ), (-2947/220 : ℚ), (-49/44 : ℚ), (109/44 : ℚ), (-125/44 : ℚ), (353/44 : ℚ), (227/220 : ℚ), (-183/220 : ℚ), (419/220 : ℚ), (-591/220 : ℚ), (-9/220 : ℚ), (181/220 : ℚ), (419/220 : ℚ), (-591/220 : ℚ), (-9/220 : ℚ), (181/220 : ℚ)],
  ![(-11/4 : ℚ), (761/44 : ℚ), (-17/44 : ℚ), (-175/44 : ℚ), (15/44 : ℚ), (-463/44 : ℚ), (-41/44 : ℚ), (41/44 : ℚ), (-53/44 : ℚ), (149/44 : ℚ), (-29/44 : ℚ), (-67/44 : ℚ), (-53/44 : ℚ), (149/44 : ℚ), (-29/44 : ℚ), (-67/44 : ℚ)],
  ![(19/55 : ℚ), (-41/55 : ℚ), (41/55 : ℚ), (-19/55 : ℚ), (19/55 : ℚ), (-41/55 : ℚ), (41/55 : ℚ), (-19/55 : ℚ), (-7/5 : ℚ), (163/55 : ℚ), (53/11 : ℚ), (-9 : ℚ), (23/11 : ℚ), (-49/11 : ℚ), (-183/55 : ℚ), (457/55 : ℚ)],
  ![(-6/11 : ℚ), (6/11 : ℚ), (-6/11 : ℚ), (6/11 : ℚ), (-6/11 : ℚ), (6/11 : ℚ), (-6/11 : ℚ), (6/11 : ℚ), (0 : ℚ), (-48/11 : ℚ), (-20/11 : ℚ), (12 : ℚ), (-12/11 : ℚ), (60/11 : ℚ), (8/11 : ℚ), (-120/11 : ℚ)],
  ![(17/110 : ℚ), (27/110 : ℚ), (-27/110 : ℚ), (-17/110 : ℚ), (17/110 : ℚ), (27/110 : ℚ), (-27/110 : ℚ), (-17/110 : ℚ), (49/10 : ℚ), (-1151/110 : ℚ), (-29/22 : ℚ), (3/2 : ℚ), (-101/22 : ℚ), (241/22 : ℚ), (91/110 : ℚ), (-199/110 : ℚ)],
  ![(1/22 : ℚ), (-1/22 : ℚ), (1/22 : ℚ), (-1/22 : ℚ), (1/22 : ℚ), (-1/22 : ℚ), (1/22 : ℚ), (-1/22 : ℚ), (-3/2 : ℚ), (305/22 : ℚ), (7/22 : ℚ), (-5/2 : ℚ), (35/22 : ℚ), (-307/22 : ℚ), (-5/22 : ℚ), (53/22 : ℚ)],
  ![(-5/2 : ℚ), (19/2 : ℚ), (1/2 : ℚ), (-15/2 : ℚ), (-5/2 : ℚ), (19/2 : ℚ), (1/2 : ℚ), (-15/2 : ℚ), (-5/2 : ℚ), (19/2 : ℚ), (1/2 : ℚ), (-15/2 : ℚ), (-5/2 : ℚ), (19/2 : ℚ), (1/2 : ℚ), (-15/2 : ℚ)],
  ![(7/2 : ℚ), (-17/2 : ℚ), (-3/2 : ℚ), (13/2 : ℚ), (7/2 : ℚ), (-17/2 : ℚ), (-3/2 : ℚ), (13/2 : ℚ), (7/2 : ℚ), (-17/2 : ℚ), (-3/2 : ℚ), (13/2 : ℚ), (7/2 : ℚ), (-17/2 : ℚ), (-3/2 : ℚ), (13/2 : ℚ)],
  ![(1 : ℚ), (-1 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ), (-1 : ℚ)]]
def rA : Fin 24 → Finset (Fin 4) := ![{2}, {2}, {2}, {2}, {2}, {2}, {2}, {2}, {3}, {3}, {3}, {3}, {3}, {3}, {3}, {3}, {2, 3}, {2, 3}, {2, 3}, {2, 3}, {2, 3}, {2, 3}, {2, 3}, {2, 3}]
def r1i : Fin 24 → Fin 16 := ![0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7]
def r2i : Fin 24 → Fin 16 := ![8, 9, 10, 11, 12, 13, 14, 15, 8, 9, 10, 11, 12, 13, 14, 15, 8, 9, 10, 11, 12, 13, 14, 15]
def WT : Fin 16 → Fin 24 → ℚ := ![
  ![(1/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-3/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (-3/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-3/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (-3/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(5/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (5/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(5/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (5/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]
def W0T : Fin 16 → Fin 16 → ℚ := ![
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 4) := {1, 2, 3}

/-- The certificate data. -/
def B : GenCert Gr C0 2 11 :=
  GenCert.ofProj Gr C0 11 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b14`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 4) C0 = ancSub Gr (D2 4) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 4), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 24 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b14

namespace CertG_b15

def dirM : Fin 3 → Fin 3 → Bool := ![![false, false, true], ![false, false, true], ![false, false, false]]
def uc1 : Fin 3 → Fin 3 := ![0, 1, 0]
def uc2 : Fin 3 → Fin 3 := ![1, 2, 2]

def Gr : SemiMarkovianGraph (Fin 3) (Fin 3) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T0 : Fin 2 → Fin 2 → ℚ := ![![(1/10 : ℚ), (1/5 : ℚ)], ![(1/5 : ℚ), (3/5 : ℚ)]]
def T1 : Fin 2 → Fin 2 → ℚ := ![![(3/10 : ℚ), (1/2 : ℚ)], ![(1/2 : ℚ), (2/5 : ℚ)]]
def T2 : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![![(1/10 : ℚ), (3/10 : ℚ)], ![(7/10 : ℚ), (7/10 : ℚ)]], ![![(9/10 : ℚ), (3/5 : ℚ)], ![(9/10 : ℚ), (4/5 : ℚ)]]], ![![![(9/10 : ℚ), (1/2 : ℚ)], ![(1/10 : ℚ), (1/10 : ℚ)]], ![![(3/5 : ℚ), (4/5 : ℚ)], ![(3/5 : ℚ), (7/10 : ℚ)]]]]
def g (v : Fin 3) (o : ObsAssign (D2 3)) (y : Fin 3 → Fin 2) : ℚ :=
  if v = 0 then T0 (y 0) (y 2) else if v = 1 then T1 (y 0) (y 1) else if v = 2 then T2 (o 0) (o 1) (y 1) (y 2) else (1/2 : ℚ)
def vj : Fin 7 → Fin 3 := ![0, 0, 0, 0, 1, 1, 1]
def cell (j : Fin 7) (o : ObsAssign (D2 3)) (y : Fin 3 → Fin 2) : Bool :=
  if j = 0 then decide (y 0 = 0 ∧ y 2 = 0) else if j = 1 then decide (y 0 = 0 ∧ y 2 = 1) else if j = 2 then decide (y 0 = 1 ∧ y 2 = 0) else if j = 3 then decide (y 0 = 1 ∧ y 2 = 1) else if j = 4 then decide (y 0 = 0 ∧ y 1 = 0) else if j = 5 then decide (y 0 = 0 ∧ y 1 = 1) else decide (y 0 = 1 ∧ y 1 = 0)
def xs (i : Fin 8) : ObsAssign (D2 3) :=
  fun v => ⟨i.val / 2 ^ (2 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 7 → Fin 8 → ℚ := ![
  ![(23197/276 : ℚ), (-13883/276 : ℚ), (24647/276 : ℚ), (-29611/92 : ℚ), (-1004/69 : ℚ), (999/46 : ℚ), (-14231/92 : ℚ), (95587/276 : ℚ)],
  ![(-9892/69 : ℚ), (6428/69 : ℚ), (-23540/69 : ℚ), (27460/23 : ℚ), (5876/69 : ℚ), (-2388/23 : ℚ), (15172/23 : ℚ), (-99604/69 : ℚ)],
  ![(-29909/276 : ℚ), (18691/276 : ℚ), (-34975/276 : ℚ), (43875/92 : ℚ), (1930/69 : ℚ), (-1555/46 : ℚ), (23263/92 : ℚ), (-153611/276 : ℚ)],
  ![(11708/69 : ℚ), (-7492/69 : ℚ), (26260/69 : ℚ), (-30980/23 : ℚ), (-6940/69 : ℚ), (2620/23 : ℚ), (-17476/23 : ℚ), (113972/69 : ℚ)],
  ![(-233/69 : ℚ), (-593/69 : ℚ), (3353/69 : ℚ), (-3269/23 : ℚ), (-386/69 : ℚ), (328/23 : ℚ), (-2013/23 : ℚ), (12721/69 : ℚ)],
  ![(2771/276 : ℚ), (-1429/276 : ℚ), (1705/276 : ℚ), (-2565/92 : ℚ), (-340/69 : ℚ), (265/46 : ℚ), (-1497/92 : ℚ), (8909/276 : ℚ)],
  ![(-429/92 : ℚ), (1451/92 : ℚ), (-5223/92 : ℚ), (15457/92 : ℚ), (288/23 : ℚ), (-829/46 : ℚ), (9365/92 : ℚ), (-20115/92 : ℚ)]]
def rA : Fin 0 → Finset (Fin 3) := ![]
def r1i : Fin 0 → Fin 8 := ![]
def r2i : Fin 0 → Fin 8 := ![]
def WT : Fin 8 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 8 → Fin 8 → ℚ := ![
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 3) := {0, 1, 2}

/-- The certificate data. -/
def B : GenCert Gr C0 2 7 :=
  GenCert.ofProj Gr C0 7 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b15`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 3) C0 = ancSub Gr (D2 3) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 3), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b15

namespace CertG_b17

def dirM : Fin 4 → Fin 4 → Bool := ![![false, true, false, false], ![false, false, false, true], ![false, false, false, false], ![false, false, false, false]]
def uc1 : Fin 2 → Fin 4 := ![1, 1]
def uc2 : Fin 2 → Fin 4 := ![2, 3]

def Gr : SemiMarkovianGraph (Fin 4) (Fin 2) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T1 : Fin 2 → Fin 3 → Fin 3 → ℚ := ![![![(1/10 : ℚ), (1/5 : ℚ), (1/5 : ℚ)], ![(3/5 : ℚ), (3/10 : ℚ), (1/2 : ℚ)], ![(1/2 : ℚ), (2/5 : ℚ), (1/10 : ℚ)]], ![![(3/10 : ℚ), (7/10 : ℚ), (7/10 : ℚ)], ![(9/10 : ℚ), (3/5 : ℚ), (9/10 : ℚ)], ![(4/5 : ℚ), (9/10 : ℚ), (1/2 : ℚ)]]]
def T2 : Fin 3 → ℚ := ![(1/10 : ℚ), (1/10 : ℚ), (3/5 : ℚ)]
def T3 : Fin 2 → Fin 3 → ℚ := ![![(4/5 : ℚ), (3/5 : ℚ), (7/10 : ℚ)], ![(7/10 : ℚ), (9/10 : ℚ), (3/10 : ℚ)]]
def g (v : Fin 4) (o : ObsAssign (D2 4)) (y : Fin 2 → Fin 3) : ℚ :=
  if v = 1 then T1 (o 0) (y 0) (y 1) else if v = 2 then T2 (y 0) else if v = 3 then T3 (o 1) (y 1) else (1/2 : ℚ)
def vj : Fin 13 → Fin 4 := ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2]
def cell (j : Fin 13) (o : ObsAssign (D2 4)) (y : Fin 2 → Fin 3) : Bool :=
  if j = 0 then decide (o 0 = 0 ∧ y 0 = 0 ∧ y 1 = 0) else if j = 1 then decide (o 0 = 0 ∧ y 0 = 0 ∧ y 1 = 1) else if j = 2 then decide (o 0 = 0 ∧ y 0 = 0 ∧ y 1 = 2) else if j = 3 then decide (o 0 = 0 ∧ y 0 = 2 ∧ y 1 = 0) else if j = 4 then decide (o 0 = 0 ∧ y 0 = 2 ∧ y 1 = 1) else if j = 5 then decide (o 0 = 0 ∧ y 0 = 2 ∧ y 1 = 2) else if j = 6 then decide (o 0 = 1 ∧ y 0 = 0 ∧ y 1 = 0) else if j = 7 then decide (o 0 = 1 ∧ y 0 = 0 ∧ y 1 = 1) else if j = 8 then decide (o 0 = 1 ∧ y 0 = 0 ∧ y 1 = 2) else if j = 9 then decide (o 0 = 1 ∧ y 0 = 2 ∧ y 1 = 0) else if j = 10 then decide (o 0 = 1 ∧ y 0 = 2 ∧ y 1 = 1) else if j = 11 then decide (o 0 = 1 ∧ y 0 = 2 ∧ y 1 = 2) else decide (y 0 = 0)
def xs (i : Fin 16) : ObsAssign (D2 4) :=
  fun v => ⟨i.val / 2 ^ (3 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 13 → Fin 16 → ℚ := ![
  ![(-81/5 : ℚ), (27 : ℚ), (126/5 : ℚ), (-198/5 : ℚ), (9/5 : ℚ), (-27/5 : ℚ), (-9/5 : ℚ), (9 : ℚ), (9/5 : ℚ), (9/5 : ℚ), (-9/5 : ℚ), (-9/5 : ℚ), (9/5 : ℚ), (9/5 : ℚ), (-9/5 : ℚ), (-9/5 : ℚ)],
  ![(33/4 : ℚ), (-411/20 : ℚ), (-273/20 : ℚ), (591/20 : ℚ), (93/20 : ℚ), (-51/20 : ℚ), (-33/4 : ℚ), (51/20 : ℚ), (-51/20 : ℚ), (-51/20 : ℚ), (51/20 : ℚ), (51/20 : ℚ), (-51/20 : ℚ), (-51/20 : ℚ), (51/20 : ℚ), (51/20 : ℚ)],
  ![(57/20 : ℚ), (-231/20 : ℚ), (-93/20 : ℚ), (339/20 : ℚ), (-87/20 : ℚ), (201/20 : ℚ), (123/20 : ℚ), (-309/20 : ℚ), (-3/4 : ℚ), (-3/4 : ℚ), (3/4 : ℚ), (3/4 : ℚ), (-3/4 : ℚ), (-3/4 : ℚ), (3/4 : ℚ), (3/4 : ℚ)],
  ![(387/10 : ℚ), (-117/2 : ℚ), (-27/10 : ℚ), (81/10 : ℚ), (-9/5 : ℚ), (72/5 : ℚ), (9/5 : ℚ), (0 : ℚ), (-9/5 : ℚ), (-9/5 : ℚ), (9/5 : ℚ), (9/5 : ℚ), (-9/5 : ℚ), (-9/5 : ℚ), (9/5 : ℚ), (9/5 : ℚ)],
  ![(-87/4 : ℚ), (861/20 : ℚ), (3/20 : ℚ), (-141/20 : ℚ), (-273/20 : ℚ), (51/20 : ℚ), (-3/4 : ℚ), (-51/20 : ℚ), (51/20 : ℚ), (51/20 : ℚ), (-51/20 : ℚ), (-51/20 : ℚ), (51/20 : ℚ), (51/20 : ℚ), (-51/20 : ℚ), (-51/20 : ℚ)],
  ![(-147/20 : ℚ), (501/20 : ℚ), (3/20 : ℚ), (-69/20 : ℚ), (177/20 : ℚ), (-471/20 : ℚ), (-33/20 : ℚ), (39/20 : ℚ), (3/4 : ℚ), (3/4 : ℚ), (-3/4 : ℚ), (-3/4 : ℚ), (3/4 : ℚ), (3/4 : ℚ), (-3/4 : ℚ), (-3/4 : ℚ)],
  ![(21/10 : ℚ), (21/10 : ℚ), (-21/10 : ℚ), (-21/10 : ℚ), (21/10 : ℚ), (21/10 : ℚ), (-21/10 : ℚ), (-21/10 : ℚ), (-159/10 : ℚ), (273/10 : ℚ), (249/10 : ℚ), (-399/10 : ℚ), (21/10 : ℚ), (-51/10 : ℚ), (-21/10 : ℚ), (87/10 : ℚ)],
  ![(-9/5 : ℚ), (-9/5 : ℚ), (9/5 : ℚ), (9/5 : ℚ), (-9/5 : ℚ), (-9/5 : ℚ), (9/5 : ℚ), (9/5 : ℚ), (9 : ℚ), (-99/5 : ℚ), (-72/5 : ℚ), (144/5 : ℚ), (27/5 : ℚ), (-9/5 : ℚ), (-9 : ℚ), (9/5 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (18/5 : ℚ), (-54/5 : ℚ), (-27/5 : ℚ), (81/5 : ℚ), (-18/5 : ℚ), (54/5 : ℚ), (27/5 : ℚ), (-81/5 : ℚ)],
  ![(-21/10 : ℚ), (-21/10 : ℚ), (21/10 : ℚ), (21/10 : ℚ), (-21/10 : ℚ), (-21/10 : ℚ), (21/10 : ℚ), (21/10 : ℚ), (192/5 : ℚ), (-294/5 : ℚ), (-12/5 : ℚ), (42/5 : ℚ), (-21/10 : ℚ), (141/10 : ℚ), (21/10 : ℚ), (3/10 : ℚ)],
  ![(9/5 : ℚ), (9/5 : ℚ), (-9/5 : ℚ), (-9/5 : ℚ), (9/5 : ℚ), (9/5 : ℚ), (-9/5 : ℚ), (-9/5 : ℚ), (-45/2 : ℚ), (423/10 : ℚ), (9/10 : ℚ), (-63/10 : ℚ), (-72/5 : ℚ), (9/5 : ℚ), (0 : ℚ), (-9/5 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-81/10 : ℚ), (243/10 : ℚ), (9/10 : ℚ), (-27/10 : ℚ), (81/10 : ℚ), (-243/10 : ℚ), (-9/10 : ℚ), (27/10 : ℚ)],
  ![(3/4 : ℚ), (3/4 : ℚ), (-3/4 : ℚ), (-3/4 : ℚ), (3/4 : ℚ), (3/4 : ℚ), (-3/4 : ℚ), (-3/4 : ℚ), (3/4 : ℚ), (3/4 : ℚ), (-3/4 : ℚ), (-3/4 : ℚ), (3/4 : ℚ), (3/4 : ℚ), (-3/4 : ℚ), (-3/4 : ℚ)]]
def rA : Fin 8 → Finset (Fin 4) := ![{2}, {2}, {2}, {2}, {2}, {2}, {2}, {2}]
def r1i : Fin 8 → Fin 16 := ![0, 1, 2, 3, 4, 5, 6, 7]
def r2i : Fin 8 → Fin 16 := ![8, 9, 10, 11, 12, 13, 14, 15]
def WT : Fin 16 → Fin 8 → ℚ := ![
  ![(-1/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(3/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(3/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (3/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (3/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(3/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(3/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (3/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (3/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]
def W0T : Fin 16 → Fin 16 → ℚ := ![
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 4) := {1, 2, 3}

/-- The certificate data. -/
def B : GenCert Gr C0 3 13 :=
  GenCert.ofProj Gr C0 13 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b17`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 4) C0 = ancSub Gr (D2 4) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 4), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 8 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b17

namespace CertG_b18

def dirM : Fin 3 → Fin 3 → Bool := ![![false, false, true], ![false, false, false], ![false, false, false]]
def uc1 : Fin 2 → Fin 3 := ![0, 1]
def uc2 : Fin 2 → Fin 3 := ![1, 2]

def Gr : SemiMarkovianGraph (Fin 3) (Fin 2) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T0 : Fin 2 → ℚ := ![(1/10 : ℚ), (1/5 : ℚ)]
def T1 : Fin 2 → Fin 2 → ℚ := ![![(1/5 : ℚ), (3/5 : ℚ)], ![(3/10 : ℚ), (1/2 : ℚ)]]
def T2 : Fin 2 → Fin 2 → ℚ := ![![(1/2 : ℚ), (2/5 : ℚ)], ![(1/10 : ℚ), (3/10 : ℚ)]]
def g (v : Fin 3) (o : ObsAssign (D2 3)) (y : Fin 2 → Fin 2) : ℚ :=
  if v = 0 then T0 (y 0) else if v = 1 then T1 (y 0) (y 1) else if v = 2 then T2 (o 0) (y 1) else (1/2 : ℚ)
def vj : Fin 7 → Fin 3 := ![0, 0, 1, 1, 1, 2, 2]
def cell (j : Fin 7) (o : ObsAssign (D2 3)) (y : Fin 2 → Fin 2) : Bool :=
  if j = 0 then decide (y 0 = 0) else if j = 1 then decide (y 0 = 1) else if j = 2 then decide (y 0 = 0 ∧ y 1 = 0) else if j = 3 then decide (y 0 = 0 ∧ y 1 = 1) else if j = 4 then decide (y 0 = 1 ∧ y 1 = 0) else if j = 5 then decide (o 0 = 0 ∧ y 1 = 0) else decide (o 0 = 1 ∧ y 1 = 0)
def xs (i : Fin 8) : ObsAssign (D2 3) :=
  fun v => ⟨i.val / 2 ^ (2 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 7 → Fin 8 → ℚ := ![
  ![(-11334/85 : ℚ), (11106/85 : ℚ), (3966/85 : ℚ), (-4194/85 : ℚ), (-866/85 : ℚ), (414/85 : ℚ), (664/85 : ℚ), (244/85 : ℚ)],
  ![(11419/85 : ℚ), (-11021/85 : ℚ), (-3881/85 : ℚ), (4279/85 : ℚ), (781/85 : ℚ), (-499/85 : ℚ), (-749/85 : ℚ), (-329/85 : ℚ)],
  ![(-199/85 : ℚ), (-8077/255 : ℚ), (821/85 : ℚ), (5183/255 : ℚ), (-1663/255 : ℚ), (2177/255 : ℚ), (887/255 : ℚ), (-373/255 : ℚ)],
  ![(-1331/85 : ℚ), (3487/255 : ℚ), (369/85 : ℚ), (-1613/255 : ℚ), (3193/255 : ℚ), (-647/255 : ℚ), (-1397/255 : ℚ), (-137/255 : ℚ)],
  ![(20 : ℚ), (20 : ℚ), (-16 : ℚ), (-16 : ℚ), (-4 : ℚ), (-4 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(7 : ℚ), (-19/3 : ℚ), (7 : ℚ), (-19/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)],
  ![(-6/17 : ℚ), (-6/17 : ℚ), (-6/17 : ℚ), (-6/17 : ℚ), (26/17 : ℚ), (-14/17 : ℚ), (26/17 : ℚ), (-14/17 : ℚ)]]
def rA : Fin 0 → Finset (Fin 3) := ![]
def r1i : Fin 0 → Fin 8 := ![]
def r2i : Fin 0 → Fin 8 := ![]
def WT : Fin 8 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 8 → Fin 8 → ℚ := ![
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 3) := {0, 1, 2}

/-- The certificate data. -/
def B : GenCert Gr C0 2 7 :=
  GenCert.ofProj Gr C0 7 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b18`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 3) C0 = ancSub Gr (D2 3) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 3), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b18

namespace CertG_b19

def dirM : Fin 4 → Fin 4 → Bool := ![![false, true, false, false], ![false, false, true, false], ![false, false, false, true], ![false, false, false, false]]
def uc1 : Fin 2 → Fin 4 := ![1, 1]
def uc2 : Fin 2 → Fin 4 := ![2, 3]

def Gr : SemiMarkovianGraph (Fin 4) (Fin 2) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T1 : Fin 2 → Fin 3 → Fin 3 → ℚ := ![![![(1/10 : ℚ), (1/5 : ℚ), (1/5 : ℚ)], ![(3/5 : ℚ), (3/10 : ℚ), (1/2 : ℚ)], ![(1/2 : ℚ), (2/5 : ℚ), (1/10 : ℚ)]], ![![(3/10 : ℚ), (7/10 : ℚ), (7/10 : ℚ)], ![(9/10 : ℚ), (3/5 : ℚ), (9/10 : ℚ)], ![(4/5 : ℚ), (9/10 : ℚ), (1/2 : ℚ)]]]
def T2 : Fin 2 → Fin 3 → ℚ := ![![(1/10 : ℚ), (1/10 : ℚ), (3/5 : ℚ)], ![(4/5 : ℚ), (3/5 : ℚ), (7/10 : ℚ)]]
def T3 : Fin 2 → Fin 3 → ℚ := ![![(7/10 : ℚ), (9/10 : ℚ), (3/10 : ℚ)], ![(9/10 : ℚ), (3/10 : ℚ), (2/5 : ℚ)]]
def g (v : Fin 4) (o : ObsAssign (D2 4)) (y : Fin 2 → Fin 3) : ℚ :=
  if v = 1 then T1 (o 0) (y 0) (y 1) else if v = 2 then T2 (o 1) (y 0) else if v = 3 then T3 (o 2) (y 1) else (1/2 : ℚ)
def vj : Fin 14 → Fin 4 := ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def cell (j : Fin 14) (o : ObsAssign (D2 4)) (y : Fin 2 → Fin 3) : Bool :=
  if j = 0 then decide (o 0 = 0 ∧ y 0 = 0 ∧ y 1 = 0) else if j = 1 then decide (o 0 = 0 ∧ y 0 = 0 ∧ y 1 = 1) else if j = 2 then decide (o 0 = 0 ∧ y 0 = 0 ∧ y 1 = 2) else if j = 3 then decide (o 0 = 0 ∧ y 0 = 1 ∧ y 1 = 0) else if j = 4 then decide (o 0 = 0 ∧ y 0 = 1 ∧ y 1 = 1) else if j = 5 then decide (o 0 = 0 ∧ y 0 = 1 ∧ y 1 = 2) else if j = 6 then decide (o 0 = 0 ∧ y 0 = 2 ∧ y 1 = 0) else if j = 7 then decide (o 0 = 1 ∧ y 0 = 0 ∧ y 1 = 0) else if j = 8 then decide (o 0 = 1 ∧ y 0 = 0 ∧ y 1 = 1) else if j = 9 then decide (o 0 = 1 ∧ y 0 = 0 ∧ y 1 = 2) else if j = 10 then decide (o 0 = 1 ∧ y 0 = 1 ∧ y 1 = 0) else if j = 11 then decide (o 0 = 1 ∧ y 0 = 1 ∧ y 1 = 1) else if j = 12 then decide (o 0 = 1 ∧ y 0 = 1 ∧ y 1 = 2) else decide (o 0 = 1 ∧ y 0 = 2 ∧ y 1 = 0)
def xs (i : Fin 16) : ObsAssign (D2 4) :=
  fun v => ⟨i.val / 2 ^ (3 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 14 → Fin 16 → ℚ := ![
  ![(-4341/170 : ℚ), (9159/170 : ℚ), (1839/170 : ℚ), (-4161/170 : ℚ), (-2649/170 : ℚ), (-399/170 : ℚ), (3513/85 : ℚ), (-3237/85 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-10195/68 : ℚ), (16805/68 : ℚ), (-2255/68 : ℚ), (-655/68 : ℚ), (-3445/68 : ℚ), (1055/68 : ℚ), (-2455/68 : ℚ), (1145/68 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(5675/34 : ℚ), (-10525/34 : ℚ), (775/34 : ℚ), (1175/34 : ℚ), (1625/34 : ℚ), (-1075/34 : ℚ), (725/34 : ℚ), (1625/34 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(4839/170 : ℚ), (-13161/170 : ℚ), (669/170 : ℚ), (3669/170 : ℚ), (3021/170 : ℚ), (771/170 : ℚ), (-3327/85 : ℚ), (3423/85 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(13265/68 : ℚ), (-22735/68 : ℚ), (2545/68 : ℚ), (1745/68 : ℚ), (3815/68 : ℚ), (-685/68 : ℚ), (2825/68 : ℚ), (-775/68 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-7585/34 : ℚ), (14015/34 : ℚ), (-1085/34 : ℚ), (-1285/34 : ℚ), (-1915/34 : ℚ), (785/34 : ℚ), (-1015/34 : ℚ), (-1915/34 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(63/5 : ℚ), (63/5 : ℚ), (-27/5 : ℚ), (-27/5 : ℚ), (-18/5 : ℚ), (-18/5 : ℚ), (-18/5 : ℚ), (-18/5 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-4341/170 : ℚ), (9159/170 : ℚ), (1839/170 : ℚ), (-4161/170 : ℚ), (-2649/170 : ℚ), (-399/170 : ℚ), (3513/85 : ℚ), (-3237/85 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-10195/68 : ℚ), (16805/68 : ℚ), (-2255/68 : ℚ), (-655/68 : ℚ), (-3445/68 : ℚ), (1055/68 : ℚ), (-2455/68 : ℚ), (1145/68 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (5675/34 : ℚ), (-10525/34 : ℚ), (775/34 : ℚ), (1175/34 : ℚ), (1625/34 : ℚ), (-1075/34 : ℚ), (725/34 : ℚ), (1625/34 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (4839/170 : ℚ), (-13161/170 : ℚ), (669/170 : ℚ), (3669/170 : ℚ), (3021/170 : ℚ), (771/170 : ℚ), (-3327/85 : ℚ), (3423/85 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (13265/68 : ℚ), (-22735/68 : ℚ), (2545/68 : ℚ), (1745/68 : ℚ), (3815/68 : ℚ), (-685/68 : ℚ), (2825/68 : ℚ), (-775/68 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-7585/34 : ℚ), (14015/34 : ℚ), (-1085/34 : ℚ), (-1285/34 : ℚ), (-1915/34 : ℚ), (785/34 : ℚ), (-1015/34 : ℚ), (-1915/34 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (63/5 : ℚ), (63/5 : ℚ), (-27/5 : ℚ), (-27/5 : ℚ), (-18/5 : ℚ), (-18/5 : ℚ), (-18/5 : ℚ), (-18/5 : ℚ)]]
def rA : Fin 0 → Finset (Fin 4) := ![]
def r1i : Fin 0 → Fin 16 := ![]
def r2i : Fin 0 → Fin 16 := ![]
def WT : Fin 16 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 16 → Fin 16 → ℚ := ![
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 4) := {1, 2, 3}

/-- The certificate data. -/
def B : GenCert Gr C0 3 14 :=
  GenCert.ofProj Gr C0 14 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b19`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 4) C0 = ancSub Gr (D2 4) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 4), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b19

namespace CertG_b21

def dirM : Fin 3 → Fin 3 → Bool := ![![false, false, false], ![false, false, false], ![false, false, false]]
def uc1 : Fin 3 → Fin 3 := ![0, 1, 0]
def uc2 : Fin 3 → Fin 3 := ![1, 2, 2]

def Gr : SemiMarkovianGraph (Fin 3) (Fin 3) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T0 : Fin 2 → Fin 2 → ℚ := ![![(1/10 : ℚ), (1/5 : ℚ)], ![(1/5 : ℚ), (3/5 : ℚ)]]
def T1 : Fin 2 → Fin 2 → ℚ := ![![(3/10 : ℚ), (1/2 : ℚ)], ![(1/2 : ℚ), (2/5 : ℚ)]]
def T2 : Fin 2 → Fin 2 → ℚ := ![![(1/10 : ℚ), (3/10 : ℚ)], ![(7/10 : ℚ), (7/10 : ℚ)]]
def g (v : Fin 3) (o : ObsAssign (D2 3)) (y : Fin 3 → Fin 2) : ℚ :=
  if v = 0 then T0 (y 0) (y 2) else if v = 1 then T1 (y 0) (y 1) else if v = 2 then T2 (y 1) (y 2) else (1/2 : ℚ)
def vj : Fin 7 → Fin 3 := ![0, 0, 0, 0, 1, 1, 2]
def cell (j : Fin 7) (o : ObsAssign (D2 3)) (y : Fin 3 → Fin 2) : Bool :=
  if j = 0 then decide (y 0 = 0 ∧ y 2 = 0) else if j = 1 then decide (y 0 = 0 ∧ y 2 = 1) else if j = 2 then decide (y 0 = 1 ∧ y 2 = 0) else if j = 3 then decide (y 0 = 1 ∧ y 2 = 1) else if j = 4 then decide (y 0 = 0 ∧ y 1 = 0) else if j = 5 then decide (y 0 = 0 ∧ y 1 = 1) else decide (y 1 = 0 ∧ y 2 = 0)
def xs (i : Fin 8) : ObsAssign (D2 3) :=
  fun v => ⟨i.val / 2 ^ (2 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 7 → Fin 8 → ℚ := ![
  ![(487/5 : ℚ), (61/5 : ℚ), (-451/5 : ℚ), (-17/5 : ℚ), (-103/5 : ℚ), (-29/5 : ℚ), (59/5 : ℚ), (-7/5 : ℚ)],
  ![(-667/5 : ℚ), (-241/5 : ℚ), (611/5 : ℚ), (177/5 : ℚ), (143/5 : ℚ), (69/5 : ℚ), (-79/5 : ℚ), (-13/5 : ℚ)],
  ![(-572/5 : ℚ), (24/5 : ℚ), (366/5 : ℚ), (102/5 : ℚ), (118/5 : ℚ), (14/5 : ℚ), (-44/5 : ℚ), (-8/5 : ℚ)],
  ![(762/5 : ℚ), (166/5 : ℚ), (-516/5 : ℚ), (-252/5 : ℚ), (-168/5 : ℚ), (-64/5 : ℚ), (54/5 : ℚ), (18/5 : ℚ)],
  ![(-8/5 : ℚ), (16/5 : ℚ), (4/5 : ℚ), (-12/5 : ℚ), (-8/5 : ℚ), (16/5 : ℚ), (4/5 : ℚ), (-12/5 : ℚ)],
  ![(18/5 : ℚ), (-6/5 : ℚ), (-14/5 : ℚ), (2/5 : ℚ), (18/5 : ℚ), (-6/5 : ℚ), (-14/5 : ℚ), (2/5 : ℚ)],
  ![(2 : ℚ), (-2 : ℚ), (2 : ℚ), (-2 : ℚ), (2 : ℚ), (-2 : ℚ), (2 : ℚ), (-2 : ℚ)]]
def rA : Fin 0 → Finset (Fin 3) := ![]
def r1i : Fin 0 → Fin 8 := ![]
def r2i : Fin 0 → Fin 8 := ![]
def WT : Fin 8 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 8 → Fin 8 → ℚ := ![
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 3) := {0, 1, 2}

/-- The certificate data. -/
def B : GenCert Gr C0 2 7 :=
  GenCert.ofProj Gr C0 7 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b21`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 3) C0 = ancSub Gr (D2 3) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 3), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b21

namespace CertG_b24

def dirM : Fin 4 → Fin 4 → Bool := ![![false, false, true, true], ![false, false, false, false], ![false, false, false, false], ![false, false, false, false]]
def uc1 : Fin 3 → Fin 4 := ![0, 0, 0]
def uc2 : Fin 3 → Fin 4 := ![1, 2, 3]

def Gr : SemiMarkovianGraph (Fin 4) (Fin 3) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T0 : Fin 3 → Fin 3 → Fin 3 → ℚ := ![![![(1/10 : ℚ), (1/5 : ℚ), (1/5 : ℚ)], ![(3/5 : ℚ), (3/10 : ℚ), (1/2 : ℚ)], ![(1/2 : ℚ), (2/5 : ℚ), (1/10 : ℚ)]], ![![(3/10 : ℚ), (7/10 : ℚ), (7/10 : ℚ)], ![(9/10 : ℚ), (3/5 : ℚ), (9/10 : ℚ)], ![(4/5 : ℚ), (9/10 : ℚ), (1/2 : ℚ)]], ![![(1/10 : ℚ), (1/10 : ℚ), (3/5 : ℚ)], ![(4/5 : ℚ), (3/5 : ℚ), (7/10 : ℚ)], ![(7/10 : ℚ), (9/10 : ℚ), (3/10 : ℚ)]]]
def T1 : Fin 3 → ℚ := ![(9/10 : ℚ), (3/10 : ℚ), (2/5 : ℚ)]
def T2 : Fin 2 → Fin 3 → ℚ := ![![(2/5 : ℚ), (1/10 : ℚ), (3/10 : ℚ)], ![(3/5 : ℚ), (3/10 : ℚ), (3/10 : ℚ)]]
def T3 : Fin 2 → Fin 3 → ℚ := ![![(9/10 : ℚ), (9/10 : ℚ), (3/5 : ℚ)], ![(9/10 : ℚ), (9/10 : ℚ), (3/10 : ℚ)]]
def g (v : Fin 4) (o : ObsAssign (D2 4)) (y : Fin 3 → Fin 3) : ℚ :=
  if v = 0 then T0 (y 0) (y 1) (y 2) else if v = 1 then T1 (y 0) else if v = 2 then T2 (o 0) (y 1) else if v = 3 then T3 (o 0) (y 2) else (1/2 : ℚ)
def vj : Fin 15 → Fin 4 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 3]
def cell (j : Fin 15) (o : ObsAssign (D2 4)) (y : Fin 3 → Fin 3) : Bool :=
  if j = 0 then decide (y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0) else if j = 1 then decide (y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 2) else if j = 2 then decide (y 0 = 0 ∧ y 1 = 1 ∧ y 2 = 0) else if j = 3 then decide (y 0 = 0 ∧ y 1 = 1 ∧ y 2 = 2) else if j = 4 then decide (y 0 = 0 ∧ y 1 = 2 ∧ y 2 = 0) else if j = 5 then decide (y 0 = 0 ∧ y 1 = 2 ∧ y 2 = 2) else if j = 6 then decide (y 0 = 1 ∧ y 1 = 0 ∧ y 2 = 0) else if j = 7 then decide (y 0 = 1 ∧ y 1 = 0 ∧ y 2 = 2) else if j = 8 then decide (y 0 = 1 ∧ y 1 = 1 ∧ y 2 = 0) else if j = 9 then decide (y 0 = 1 ∧ y 1 = 1 ∧ y 2 = 2) else if j = 10 then decide (y 0 = 1 ∧ y 1 = 2 ∧ y 2 = 0) else if j = 11 then decide (y 0 = 1 ∧ y 1 = 2 ∧ y 2 = 2) else if j = 12 then decide (y 0 = 0) else if j = 13 then decide (o 0 = 0 ∧ y 2 = 0) else decide (o 0 = 0 ∧ y 2 = 1)
def xs (i : Fin 16) : ObsAssign (D2 4) :=
  fun v => ⟨i.val / 2 ^ (3 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 15 → Fin 16 → ℚ := ![
  ![(21/4 : ℚ), (21/4 : ℚ), (21/4 : ℚ), (21/4 : ℚ), (-13/4 : ℚ), (-13/4 : ℚ), (-13/4 : ℚ), (-13/4 : ℚ), (-161/2 : ℚ), (42 : ℚ), (42 : ℚ), (-21/2 : ℚ), (67/2 : ℚ), (-19 : ℚ), (-19 : ℚ), (7/2 : ℚ)],
  ![(4 : ℚ), (4 : ℚ), (4 : ℚ), (4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (65/4 : ℚ), (-425/4 : ℚ), (-5/4 : ℚ), (205/4 : ℚ), (-21/4 : ℚ), (189/4 : ℚ), (9/4 : ℚ), (-81/4 : ℚ)],
  ![(-271197/1552 : ℚ), (30228/97 : ℚ), (54723/1552 : ℚ), (-327/97 : ℚ), (117757/1552 : ℚ), (-16328/97 : ℚ), (-21923/1552 : ℚ), (-3233/97 : ℚ), (-4139/64 : ℚ), (347727/6208 : ℚ), (-219/64 : ℚ), (184767/6208 : ℚ), (167083/6208 : ℚ), (-265007/6208 : ℚ), (4123/6208 : ℚ), (-195167/6208 : ℚ)],
  ![(109789/1552 : ℚ), (-40316/97 : ℚ), (28309/1552 : ℚ), (11033/194 : ℚ), (-35501/1552 : ℚ), (21469/97 : ℚ), (-581/1552 : ℚ), (3653/194 : ℚ), (2187/64 : ℚ), (-537071/6208 : ℚ), (1627/64 : ℚ), (-48191/6208 : ℚ), (-33611/6208 : ℚ), (398479/6208 : ℚ), (-10331/6208 : ℚ), (188959/6208 : ℚ)],
  ![(280509/1552 : ℚ), (-29646/97 : ℚ), (-45411/1552 : ℚ), (909/97 : ℚ), (-125517/1552 : ℚ), (15843/97 : ℚ), (14163/1552 : ℚ), (2748/97 : ℚ), (7659/64 : ℚ), (-440847/6208 : ℚ), (-4101/64 : ℚ), (48033/6208 : ℚ), (-328491/6208 : ℚ), (289839/6208 : ℚ), (160389/6208 : ℚ), (80319/6208 : ℚ)],
  ![(-102805/1552 : ℚ), (81505/194 : ℚ), (-21325/1552 : ℚ), (-5080/97 : ℚ), (31621/1552 : ℚ), (-43423/194 : ℚ), (-3299/1552 : ℚ), (-2069/97 : ℚ), (-2347/64 : ℚ), (956111/6208 : ℚ), (-667/64 : ℚ), (-510529/6208 : ℚ), (36715/6208 : ℚ), (-581615/6208 : ℚ), (-33125/6208 : ℚ), (46945/6208 : ℚ)],
  ![(-9/4 : ℚ), (-9/4 : ℚ), (-9/4 : ℚ), (-9/4 : ℚ), (25/4 : ℚ), (25/4 : ℚ), (25/4 : ℚ), (25/4 : ℚ), (10 : ℚ), (-15/2 : ℚ), (-15/2 : ℚ), (0 : ℚ), (-104 : ℚ), (107/2 : ℚ), (107/2 : ℚ), (-14 : ℚ)],
  ![(2 : ℚ), (2 : ℚ), (2 : ℚ), (2 : ℚ), (6 : ℚ), (6 : ℚ), (6 : ℚ), (6 : ℚ), (1/4 : ℚ), (71/4 : ℚ), (11/4 : ℚ), (-19/4 : ℚ), (87/4 : ℚ), (-543/4 : ℚ), (-3/4 : ℚ), (267/4 : ℚ)],
  ![(-45705/1552 : ℚ), (24705/194 : ℚ), (-92265/1552 : ℚ), (33435/194 : ℚ), (-260599/1552 : ℚ), (30787/194 : ℚ), (158441/1552 : ℚ), (-47783/194 : ℚ), (-2167/64 : ℚ), (385131/6208 : ℚ), (-2727/64 : ℚ), (408411/6208 : ℚ), (-256585/6208 : ℚ), (-220555/6208 : ℚ), (232295/6208 : ℚ), (-430075/6208 : ℚ)],
  ![(88385/1552 : ℚ), (-9685/97 : ℚ), (100025/1552 : ℚ), (-32465/194 : ℚ), (59615/1552 : ℚ), (-27955/97 : ℚ), (-45145/1552 : ℚ), (61945/194 : ℚ), (3255/64 : ℚ), (-279595/6208 : ℚ), (3335/64 : ℚ), (-349435/6208 : ℚ), (39305/6208 : ℚ), (3275/6208 : ℚ), (-30535/6208 : ℚ), (631835/6208 : ℚ)],
  ![(38721/1552 : ℚ), (-12789/97 : ℚ), (85281/1552 : ℚ), (-17154/97 : ℚ), (270687/1552 : ℚ), (-14763/97 : ℚ), (-148353/1552 : ℚ), (24522/97 : ℚ), (1431/64 : ℚ), (-394443/6208 : ℚ), (3111/64 : ℚ), (-464283/6208 : ℚ), (688041/6208 : ℚ), (93291/6208 : ℚ), (-778599/6208 : ℚ), (721851/6208 : ℚ)],
  ![(-90713/1552 : ℚ), (19079/194 : ℚ), (-102353/1552 : ℚ), (16087/97 : ℚ), (-51079/1552 : ℚ), (56977/194 : ℚ), (53681/1552 : ℚ), (-30439/97 : ℚ), (-3287/64 : ℚ), (214411/6208 : ℚ), (-3527/64 : ℚ), (423931/6208 : ℚ), (-61033/6208 : ℚ), (533717/6208 : ℚ), (148487/6208 : ℚ), (-1351963/6208 : ℚ)],
  ![(3/2 : ℚ), (3/2 : ℚ), (3/2 : ℚ), (3/2 : ℚ), (-3/2 : ℚ), (-3/2 : ℚ), (-3/2 : ℚ), (-3/2 : ℚ), (3/2 : ℚ), (3/2 : ℚ), (3/2 : ℚ), (3/2 : ℚ), (-3/2 : ℚ), (-3/2 : ℚ), (-3/2 : ℚ), (-3/2 : ℚ)],
  ![(7641/388 : ℚ), (-6831/97 : ℚ), (7641/388 : ℚ), (-6831/97 : ℚ), (-5049/388 : ℚ), (5859/97 : ℚ), (-5049/388 : ℚ), (5859/97 : ℚ), (243/16 : ℚ), (-46359/1552 : ℚ), (243/16 : ℚ), (-46359/1552 : ℚ), (-14499/1552 : ℚ), (42471/1552 : ℚ), (-14499/1552 : ℚ), (42471/1552 : ℚ)],
  ![(-1728/97 : ℚ), (6642/97 : ℚ), (-1728/97 : ℚ), (6642/97 : ℚ), (1512/97 : ℚ), (-6318/97 : ℚ), (1512/97 : ℚ), (-6318/97 : ℚ), (-27/2 : ℚ), (5751/194 : ℚ), (-27/2 : ℚ), (5751/194 : ℚ), (2241/194 : ℚ), (-5589/194 : ℚ), (2241/194 : ℚ), (-5589/194 : ℚ)]]
def rA : Fin 0 → Finset (Fin 4) := ![]
def r1i : Fin 0 → Fin 16 := ![]
def r2i : Fin 0 → Fin 16 := ![]
def WT : Fin 16 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 16 → Fin 16 → ℚ := ![
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 4) := {0, 1, 2, 3}

/-- The certificate data. -/
def B : GenCert Gr C0 3 15 :=
  GenCert.ofProj Gr C0 15 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b24`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 4) C0 = ancSub Gr (D2 4) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 4), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b24

namespace CertG_b27

def dirM : Fin 4 → Fin 4 → Bool := ![![false, false, true, true], ![false, false, true, false], ![false, false, false, false], ![false, false, false, false]]
def uc1 : Fin 3 → Fin 4 := ![0, 1, 0]
def uc2 : Fin 3 → Fin 4 := ![1, 2, 3]

def Gr : SemiMarkovianGraph (Fin 4) (Fin 3) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T0 : Fin 3 → Fin 3 → ℚ := ![![(1/10 : ℚ), (1/5 : ℚ), (1/5 : ℚ)], ![(3/5 : ℚ), (3/10 : ℚ), (1/2 : ℚ)], ![(1/2 : ℚ), (2/5 : ℚ), (1/10 : ℚ)]]
def T1 : Fin 3 → Fin 3 → ℚ := ![![(3/10 : ℚ), (7/10 : ℚ), (7/10 : ℚ)], ![(9/10 : ℚ), (3/5 : ℚ), (9/10 : ℚ)], ![(4/5 : ℚ), (9/10 : ℚ), (1/2 : ℚ)]]
def T2 : Fin 2 → Fin 2 → Fin 3 → ℚ := ![![![(1/10 : ℚ), (1/10 : ℚ), (3/5 : ℚ)], ![(4/5 : ℚ), (3/5 : ℚ), (7/10 : ℚ)]], ![![(7/10 : ℚ), (9/10 : ℚ), (3/10 : ℚ)], ![(9/10 : ℚ), (3/10 : ℚ), (2/5 : ℚ)]]]
def T3 : Fin 2 → Fin 3 → ℚ := ![![(2/5 : ℚ), (1/10 : ℚ), (3/10 : ℚ)], ![(3/5 : ℚ), (3/10 : ℚ), (3/10 : ℚ)]]
def g (v : Fin 4) (o : ObsAssign (D2 4)) (y : Fin 3 → Fin 3) : ℚ :=
  if v = 0 then T0 (y 0) (y 2) else if v = 1 then T1 (y 0) (y 1) else if v = 2 then T2 (o 0) (o 1) (y 1) else if v = 3 then T3 (o 0) (y 2) else (1/2 : ℚ)
def vj : Fin 15 → Fin 4 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2]
def cell (j : Fin 15) (o : ObsAssign (D2 4)) (y : Fin 3 → Fin 3) : Bool :=
  if j = 0 then decide (y 0 = 0 ∧ y 2 = 0) else if j = 1 then decide (y 0 = 0 ∧ y 2 = 1) else if j = 2 then decide (y 0 = 0 ∧ y 2 = 2) else if j = 3 then decide (y 0 = 1 ∧ y 2 = 0) else if j = 4 then decide (y 0 = 1 ∧ y 2 = 1) else if j = 5 then decide (y 0 = 1 ∧ y 2 = 2) else if j = 6 then decide (y 0 = 2 ∧ y 2 = 0) else if j = 7 then decide (y 0 = 2 ∧ y 2 = 1) else if j = 8 then decide (y 0 = 2 ∧ y 2 = 2) else if j = 9 then decide (y 0 = 0 ∧ y 1 = 0) else if j = 10 then decide (y 0 = 0 ∧ y 1 = 1) else if j = 11 then decide (y 0 = 0 ∧ y 1 = 2) else if j = 12 then decide (y 0 = 1 ∧ y 1 = 0) else if j = 13 then decide (y 0 = 2 ∧ y 1 = 0) else decide (o 0 = 0 ∧ o 1 = 0 ∧ y 1 = 0)
def xs (i : Fin 16) : ObsAssign (D2 4) :=
  fun v => ⟨i.val / 2 ^ (3 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 15 → Fin 16 → ℚ := ![
  ![(-1864810509/1589126 : ℚ), (214109043/794563 : ℚ), (-189552309/1589126 : ℚ), (-119882307/794563 : ℚ), (-498094341/227018 : ℚ), (524592249/794563 : ℚ), (11056580193/1589126 : ℚ), (-2246248461/794563 : ℚ), (162108036/794563 : ℚ), (-593356713/1589126 : ℚ), (-175122/46739 : ℚ), (-368618433/1589126 : ℚ), (377558982/794563 : ℚ), (-130099803/227018 : ℚ), (-1855291518/794563 : ℚ), (2249178879/1589126 : ℚ)],
  ![(791330415/1589126 : ℚ), (-63124800/794563 : ℚ), (232911015/1589126 : ℚ), (48205650/794563 : ℚ), (219174297/227018 : ℚ), (-218719833/794563 : ℚ), (-5336257161/1589126 : ℚ), (1225900047/794563 : ℚ), (217001628/794563 : ℚ), (-50301399/1589126 : ℚ), (128280258/794563 : ℚ), (60746361/1589126 : ℚ), (336524400/794563 : ℚ), (-31317465/227018 : ℚ), (-882139050/794563 : ℚ), (1402716345/1589126 : ℚ)],
  ![(-8337439515/3178252 : ℚ), (1650711075/3178252 : ℚ), (-1264127115/3178252 : ℚ), (-1169660325/3178252 : ℚ), (-2227113741/454036 : ℚ), (4480971783/3178252 : ℚ), (49860458133/3178252 : ℚ), (-21001263897/3178252 : ℚ), (-1836394293/3178252 : ℚ), (-757268163/3178252 : ℚ), (-1271972973/3178252 : ℚ), (-1133769843/3178252 : ℚ), (-111127605/186956 : ℚ), (-112138965/454036 : ℚ), (2325654915/3178252 : ℚ), (-3281961555/3178252 : ℚ)],
  ![(7298132703/6356504 : ℚ), (-1873981677/6356504 : ℚ), (597099903/6356504 : ℚ), (797949123/6356504 : ℚ), (1895807913/908072 : ℚ), (-4872724149/6356504 : ℚ), (-42327922809/6356504 : ℚ), (19868385651/6356504 : ℚ), (-238085721/6356504 : ℚ), (1530862899/6356504 : ℚ), (-57069513/373912 : ℚ), (1944340899/6356504 : ℚ), (-2064332133/6356504 : ℚ), (409407441/908072 : ℚ), (10666529667/6356504 : ℚ), (-6492580113/6356504 : ℚ)],
  ![(-1955950035/6356504 : ℚ), (713220645/6356504 : ℚ), (277727565/6356504 : ℚ), (-177422955/6356504 : ℚ), (129680283/908072 : ℚ), (-788028819/6356504 : ℚ), (-786682419/6356504 : ℚ), (1385060781/6356504 : ℚ), (-598993371/6356504 : ℚ), (387553989/6356504 : ℚ), (-56828763/373912 : ℚ), (549100389/6356504 : ℚ), (-1609018875/6356504 : ℚ), (156217755/908072 : ℚ), (5448122325/6356504 : ℚ), (-3879886515/6356504 : ℚ)],
  ![(15035041215/6356504 : ℚ), (-3940110585/6356504 : ℚ), (888416415/6356504 : ℚ), (1700632215/6356504 : ℚ), (3255592473/908072 : ℚ), (-7769958849/6356504 : ℚ), (-74358325089/6356504 : ℚ), (34041146751/6356504 : ℚ), (1147340199/6356504 : ℚ), (1841101719/6356504 : ℚ), (2979880599/6356504 : ℚ), (507676119/6356504 : ℚ), (1400959335/6356504 : ℚ), (256027065/908072 : ℚ), (374768535/6356504 : ℚ), (1570094655/6356504 : ℚ)],
  ![(3855/136 : ℚ), (3855/136 : ℚ), (3855/136 : ℚ), (3855/136 : ℚ), (14871/136 : ℚ), (14871/136 : ℚ), (-40209/136 : ℚ), (-40209/136 : ℚ), (-25101/136 : ℚ), (19659/136 : ℚ), (1107/8 : ℚ), (-8421/136 : ℚ), (-22905/136 : ℚ), (18255/136 : ℚ), (86895/136 : ℚ), (-51945/136 : ℚ)],
  ![(-29343/136 : ℚ), (-1803/136 : ℚ), (-29343/136 : ℚ), (-1803/136 : ℚ), (-154191/136 : ℚ), (56949/136 : ℚ), (470049/136 : ℚ), (-236811/136 : ℚ), (-1467/8 : ℚ), (-2559/136 : ℚ), (-1899/136 : ℚ), (-15519/136 : ℚ), (-23787/136 : ℚ), (-3207/136 : ℚ), (1989/8 : ℚ), (-35607/136 : ℚ)],
  ![(38757/136 : ℚ), (11217/136 : ℚ), (38757/136 : ℚ), (11217/136 : ℚ), (183189/136 : ℚ), (-27951/136 : ℚ), (-538971/136 : ℚ), (167889/136 : ℚ), (56481/136 : ℚ), (-627/8 : ℚ), (-6879/136 : ℚ), (33981/136 : ℚ), (53313/136 : ℚ), (-8427/136 : ℚ), (-105087/136 : ℚ), (6069/8 : ℚ)],
  ![(4844104569/6356504 : ℚ), (-1270638351/6356504 : ℚ), (376749369/6356504 : ℚ), (510648849/6356504 : ℚ), (1301689863/908072 : ℚ), (-2983757319/6356504 : ℚ), (-29384103159/6356504 : ℚ), (12080102481/6356504 : ℚ), (-2524962171/6356504 : ℚ), (2547100749/6356504 : ℚ), (-1248841371/6356504 : ℚ), (95860797/373912 : ℚ), (-6562351119/6356504 : ℚ), (748102143/908072 : ℚ), (22414417881/6356504 : ℚ), (-14776647999/6356504 : ℚ)],
  ![(-759147981/6356504 : ℚ), (259975839/6356504 : ℚ), (-14588781/6356504 : ℚ), (-36905361/6356504 : ℚ), (-186906363/908072 : ℚ), (707586519/6356504 : ℚ), (4297189899/6356504 : ℚ), (-2613511041/6356504 : ℚ), (61882131/6356504 : ℚ), (-76088169/6356504 : ℚ), (-54947229/6356504 : ℚ), (-133247529/6356504 : ℚ), (143650911/6356504 : ℚ), (-25329627/908072 : ℚ), (-653934489/6356504 : ℚ), (357737211/6356504 : ℚ)],
  ![(394787535/1589126 : ℚ), (-114774375/1589126 : ℚ), (22507935/1589126 : ℚ), (33666225/1589126 : ℚ), (99712869/227018 : ℚ), (-309975447/1589126 : ℚ), (-2247798477/1589126 : ℚ), (1207551993/1589126 : ℚ), (-9557973/1589126 : ℚ), (59427177/1589126 : ℚ), (32030667/1589126 : ℚ), (71180817/1589126 : ℚ), (-51283665/1589126 : ℚ), (15599355/227018 : ℚ), (305443935/1589126 : ℚ), (-200391915/1589126 : ℚ)],
  ![(-2087608137/454036 : ℚ), (460201413/454036 : ℚ), (-226210137/454036 : ℚ), (-282001587/454036 : ℚ), (-3869231937/454036 : ℚ), (1170595713/454036 : ℚ), (12085608063/454036 : ℚ), (-5191144287/454036 : ℚ), (-293079483/454036 : ℚ), (-259055133/454036 : ℚ), (-281410083/454036 : ℚ), (-262100733/454036 : ℚ), (-328865643/454036 : ℚ), (-249715293/454036 : ℚ), (-68249043/454036 : ℚ), (-317733693/454036 : ℚ)],
  ![(1685072247/454036 : ℚ), (-353175393/454036 : ℚ), (195953847/454036 : ℚ), (240587007/454036 : ℚ), (3110371287/454036 : ℚ), (-921490833/454036 : ℚ), (-9653500713/454036 : ℚ), (4167901167/454036 : ℚ), (473787783/454036 : ℚ), (67618203/454036 : ℚ), (367429383/454036 : ℚ), (136921803/454036 : ℚ), (799953543/454036 : ℚ), (-144912837/454036 : ℚ), (-1575384057/454036 : ℚ), (1402867563/454036 : ℚ)],
  ![(-126877995/794563 : ℚ), (46050255/794563 : ℚ), (-10246095/794563 : ℚ), (-14032845/794563 : ℚ), (-34073055/113509 : ℚ), (103558365/794563 : ℚ), (761190615/794563 : ℚ), (-411439635/794563 : ℚ), (84015/794563 : ℚ), (-23327235/794563 : ℚ), (-5464485/794563 : ℚ), (-18750735/794563 : ℚ), (17099415/794563 : ℚ), (-313965/6677 : ℚ), (-106817085/794563 : ℚ), (64846665/794563 : ℚ)]]
def rA : Fin 0 → Finset (Fin 4) := ![]
def r1i : Fin 0 → Fin 16 := ![]
def r2i : Fin 0 → Fin 16 := ![]
def WT : Fin 16 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 16 → Fin 16 → ℚ := ![
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 4) := {0, 1, 2, 3}

/-- The certificate data. -/
def B : GenCert Gr C0 3 15 :=
  GenCert.ofProj Gr C0 15 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b27`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 4) C0 = ancSub Gr (D2 4) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 4), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b27

namespace CertG_b28

def dirM : Fin 3 → Fin 3 → Bool := ![![false, false, true], ![false, false, false], ![false, false, false]]
def uc1 : Fin 2 → Fin 3 := ![0, 0]
def uc2 : Fin 2 → Fin 3 := ![1, 2]

def Gr : SemiMarkovianGraph (Fin 3) (Fin 2) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T0 : Fin 2 → Fin 2 → ℚ := ![![(1/10 : ℚ), (1/5 : ℚ)], ![(1/5 : ℚ), (3/5 : ℚ)]]
def T1 : Fin 2 → ℚ := ![(3/10 : ℚ), (1/2 : ℚ)]
def T2 : Fin 2 → Fin 2 → ℚ := ![![(1/2 : ℚ), (2/5 : ℚ)], ![(1/10 : ℚ), (3/10 : ℚ)]]
def g (v : Fin 3) (o : ObsAssign (D2 3)) (y : Fin 2 → Fin 2) : ℚ :=
  if v = 0 then T0 (y 0) (y 1) else if v = 1 then T1 (y 0) else if v = 2 then T2 (o 0) (y 1) else (1/2 : ℚ)
def vj : Fin 7 → Fin 3 := ![0, 0, 0, 0, 1, 2, 2]
def cell (j : Fin 7) (o : ObsAssign (D2 3)) (y : Fin 2 → Fin 2) : Bool :=
  if j = 0 then decide (y 0 = 0 ∧ y 1 = 0) else if j = 1 then decide (y 0 = 0 ∧ y 1 = 1) else if j = 2 then decide (y 0 = 1 ∧ y 1 = 0) else if j = 3 then decide (y 0 = 1 ∧ y 1 = 1) else if j = 4 then decide (y 0 = 0) else if j = 5 then decide (o 0 = 0 ∧ y 1 = 0) else decide (o 0 = 0 ∧ y 1 = 1)
def xs (i : Fin 8) : ObsAssign (D2 3) :=
  fun v => ⟨i.val / 2 ^ (2 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 7 → Fin 8 → ℚ := ![
  ![(-9/2 : ℚ), (-9/2 : ℚ), (9/2 : ℚ), (9/2 : ℚ), (-79/2 : ℚ), (21/2 : ℚ), (79/2 : ℚ), (-21/2 : ℚ)],
  ![(-4 : ℚ), (-4 : ℚ), (4 : ℚ), (4 : ℚ), (41 : ℚ), (-9 : ℚ), (-41 : ℚ), (9 : ℚ)],
  ![(5/2 : ℚ), (5/2 : ℚ), (-13/2 : ℚ), (-13/2 : ℚ), (103/2 : ℚ), (-37/2 : ℚ), (-55/2 : ℚ), (5/2 : ℚ)],
  ![(8 : ℚ), (8 : ℚ), (0 : ℚ), (0 : ℚ), (-55 : ℚ), (15 : ℚ), (27 : ℚ), (-3 : ℚ)],
  ![(1 : ℚ), (1 : ℚ), (-1 : ℚ), (-1 : ℚ), (1 : ℚ), (1 : ℚ), (-1 : ℚ), (-1 : ℚ)],
  ![(-244 : ℚ), (196 : ℚ), (196 : ℚ), (-164 : ℚ), (174 : ℚ), (-46 : ℚ), (-146 : ℚ), (34 : ℚ)],
  ![(189/2 : ℚ), (-151/2 : ℚ), (-141/2 : ℚ), (119/2 : ℚ), (-67 : ℚ), (18 : ℚ), (53 : ℚ), (-12 : ℚ)]]
def rA : Fin 0 → Finset (Fin 3) := ![]
def r1i : Fin 0 → Fin 8 := ![]
def r2i : Fin 0 → Fin 8 := ![]
def WT : Fin 8 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 8 → Fin 8 → ℚ := ![
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 3) := {0, 1, 2}

/-- The certificate data. -/
def B : GenCert Gr C0 2 7 :=
  GenCert.ofProj Gr C0 7 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b28`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 3) C0 = ancSub Gr (D2 3) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 3), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b28

namespace CertG_b35

def dirM : Fin 3 → Fin 3 → Bool := ![![false, true, false], ![false, false, true], ![false, false, false]]
def uc1 : Fin 2 → Fin 3 := ![0, 1]
def uc2 : Fin 2 → Fin 3 := ![1, 2]

def Gr : SemiMarkovianGraph (Fin 3) (Fin 2) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T0 : Fin 2 → ℚ := ![(1/10 : ℚ), (1/5 : ℚ)]
def T1 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(1/5 : ℚ), (3/5 : ℚ)], ![(3/10 : ℚ), (1/2 : ℚ)]], ![![(1/2 : ℚ), (2/5 : ℚ)], ![(1/10 : ℚ), (3/10 : ℚ)]]]
def T2 : Fin 2 → Fin 2 → ℚ := ![![(7/10 : ℚ), (7/10 : ℚ)], ![(9/10 : ℚ), (3/5 : ℚ)]]
def g (v : Fin 3) (o : ObsAssign (D2 3)) (y : Fin 2 → Fin 2) : ℚ :=
  if v = 0 then T0 (y 0) else if v = 1 then T1 (o 0) (y 0) (y 1) else if v = 2 then T2 (o 1) (y 1) else (1/2 : ℚ)
def vj : Fin 7 → Fin 3 := ![0, 0, 1, 1, 1, 2, 2]
def cell (j : Fin 7) (o : ObsAssign (D2 3)) (y : Fin 2 → Fin 2) : Bool :=
  if j = 0 then decide (y 0 = 0) else if j = 1 then decide (y 0 = 1) else if j = 2 then decide (o 0 = 0 ∧ y 0 = 0 ∧ y 1 = 0) else if j = 3 then decide (o 0 = 0 ∧ y 0 = 0 ∧ y 1 = 1) else if j = 4 then decide (o 0 = 1 ∧ y 0 = 0 ∧ y 1 = 0) else if j = 5 then decide (o 1 = 0 ∧ y 1 = 0) else decide (o 1 = 0 ∧ y 1 = 1)
def xs (i : Fin 8) : ObsAssign (D2 3) :=
  fun v => ⟨i.val / 2 ^ (2 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 7 → Fin 8 → ℚ := ![
  ![(-19/3 : ℚ), (-19/3 : ℚ), (-19/3 : ℚ), (-19/3 : ℚ), (-61/3 : ℚ), (-61/3 : ℚ), (-101/3 : ℚ), (299/3 : ℚ)],
  ![(22/3 : ℚ), (22/3 : ℚ), (22/3 : ℚ), (22/3 : ℚ), (58/3 : ℚ), (58/3 : ℚ), (98/3 : ℚ), (-302/3 : ℚ)],
  ![(-8/3 : ℚ), (-8/3 : ℚ), (-56 : ℚ), (232/3 : ℚ), (-92/3 : ℚ), (-92/3 : ℚ), (-44 : ℚ), (268/3 : ℚ)],
  ![(74/3 : ℚ), (74/3 : ℚ), (38 : ℚ), (-286/3 : ℚ), (86/3 : ℚ), (86/3 : ℚ), (42 : ℚ), (-274/3 : ℚ)],
  ![(-113/27 : ℚ), (-113/27 : ℚ), (-113/27 : ℚ), (-113/27 : ℚ), (-227/27 : ℚ), (-227/27 : ℚ), (-547/27 : ℚ), (1453/27 : ℚ)],
  ![(-505/23 : ℚ), (995/23 : ℚ), (-55/23 : ℚ), (-55/23 : ℚ), (65/23 : ℚ), (-335/23 : ℚ), (-55/23 : ℚ), (-55/23 : ℚ)],
  ![(1815/92 : ℚ), (-3485/92 : ℚ), (225/92 : ℚ), (225/92 : ℚ), (-15/92 : ℚ), (785/92 : ℚ), (225/92 : ℚ), (225/92 : ℚ)]]
def rA : Fin 0 → Finset (Fin 3) := ![]
def r1i : Fin 0 → Fin 8 := ![]
def r2i : Fin 0 → Fin 8 := ![]
def WT : Fin 8 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 8 → Fin 8 → ℚ := ![
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 3) := {0, 1, 2}

/-- The certificate data. -/
def B : GenCert Gr C0 2 7 :=
  GenCert.ofProj Gr C0 7 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b35`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 3) C0 = ancSub Gr (D2 3) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 3), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b35

namespace CertG_b36

def dirM : Fin 3 → Fin 3 → Bool := ![![false, false, false], ![false, false, false], ![false, false, false]]
def uc1 : Fin 3 → Fin 3 := ![0, 0, 1]
def uc2 : Fin 3 → Fin 3 := ![1, 2, 2]

def Gr : SemiMarkovianGraph (Fin 3) (Fin 3) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T0 : Fin 2 → Fin 2 → ℚ := ![![(1/10 : ℚ), (1/5 : ℚ)], ![(1/5 : ℚ), (3/5 : ℚ)]]
def T1 : Fin 2 → Fin 2 → ℚ := ![![(3/10 : ℚ), (1/2 : ℚ)], ![(1/2 : ℚ), (2/5 : ℚ)]]
def T2 : Fin 2 → Fin 2 → ℚ := ![![(1/10 : ℚ), (3/10 : ℚ)], ![(7/10 : ℚ), (7/10 : ℚ)]]
def g (v : Fin 3) (o : ObsAssign (D2 3)) (y : Fin 3 → Fin 2) : ℚ :=
  if v = 0 then T0 (y 0) (y 1) else if v = 1 then T1 (y 0) (y 2) else if v = 2 then T2 (y 1) (y 2) else (1/2 : ℚ)
def vj : Fin 7 → Fin 3 := ![0, 0, 0, 0, 1, 1, 2]
def cell (j : Fin 7) (o : ObsAssign (D2 3)) (y : Fin 3 → Fin 2) : Bool :=
  if j = 0 then decide (y 0 = 0 ∧ y 1 = 0) else if j = 1 then decide (y 0 = 0 ∧ y 1 = 1) else if j = 2 then decide (y 0 = 1 ∧ y 1 = 0) else if j = 3 then decide (y 0 = 1 ∧ y 1 = 1) else if j = 4 then decide (y 0 = 0 ∧ y 2 = 0) else if j = 5 then decide (y 0 = 0 ∧ y 2 = 1) else decide (y 1 = 0 ∧ y 2 = 0)
def xs (i : Fin 8) : ObsAssign (D2 3) :=
  fun v => ⟨i.val / 2 ^ (2 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 7 → Fin 8 → ℚ := ![
  ![(74/5 : ℚ), (-168/5 : ℚ), (-61/5 : ℚ), (147/5 : ℚ), (-7/5 : ℚ), (21/5 : ℚ), (8/5 : ℚ), (-14/5 : ℚ)],
  ![(-254/5 : ℚ), (-12/5 : ℚ), (221/5 : ℚ), (13/5 : ℚ), (47/5 : ℚ), (19/5 : ℚ), (-28/5 : ℚ), (-6/5 : ℚ)],
  ![(-87/5 : ℚ), (189/5 : ℚ), (48/5 : ℚ), (-126/5 : ℚ), (6/5 : ℚ), (-28/5 : ℚ), (-9/5 : ℚ), (7/5 : ℚ)],
  ![(277/5 : ℚ), (1/5 : ℚ), (-198/5 : ℚ), (-24/5 : ℚ), (-56/5 : ℚ), (-22/5 : ℚ), (19/5 : ℚ), (3/5 : ℚ)],
  ![(-12 : ℚ), (12 : ℚ), (8 : ℚ), (-8 : ℚ), (-12 : ℚ), (12 : ℚ), (8 : ℚ), (-8 : ℚ)],
  ![(14 : ℚ), (-10 : ℚ), (-10 : ℚ), (6 : ℚ), (14 : ℚ), (-10 : ℚ), (-10 : ℚ), (6 : ℚ)],
  ![(2 : ℚ), (-2 : ℚ), (2 : ℚ), (-2 : ℚ), (2 : ℚ), (-2 : ℚ), (2 : ℚ), (-2 : ℚ)]]
def rA : Fin 0 → Finset (Fin 3) := ![]
def r1i : Fin 0 → Fin 8 := ![]
def r2i : Fin 0 → Fin 8 := ![]
def WT : Fin 8 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 8 → Fin 8 → ℚ := ![
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 3) := {0, 1, 2}

/-- The certificate data. -/
def B : GenCert Gr C0 2 7 :=
  GenCert.ofProj Gr C0 7 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b36`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 3) C0 = ancSub Gr (D2 3) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 3), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b36

namespace CertG_b38

def dirM : Fin 4 → Fin 4 → Bool := ![![false, false, true, false], ![false, false, true, false], ![false, false, false, true], ![false, false, false, false]]
def uc1 : Fin 4 → Fin 4 := ![0, 0, 0, 2]
def uc2 : Fin 4 → Fin 4 := ![1, 2, 3, 3]

def Gr : SemiMarkovianGraph (Fin 4) (Fin 4) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T0 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(1/10 : ℚ), (1/5 : ℚ)], ![(1/5 : ℚ), (3/5 : ℚ)]], ![![(3/10 : ℚ), (1/2 : ℚ)], ![(1/2 : ℚ), (2/5 : ℚ)]]]
def T1 : Fin 2 → ℚ := ![(1/10 : ℚ), (3/10 : ℚ)]
def T2 : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![![(7/10 : ℚ), (7/10 : ℚ)], ![(9/10 : ℚ), (3/5 : ℚ)]], ![![(9/10 : ℚ), (4/5 : ℚ)], ![(9/10 : ℚ), (1/2 : ℚ)]]], ![![![(1/10 : ℚ), (1/10 : ℚ)], ![(3/5 : ℚ), (4/5 : ℚ)]], ![![(3/5 : ℚ), (7/10 : ℚ)], ![(7/10 : ℚ), (9/10 : ℚ)]]]]
def T3 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(3/10 : ℚ), (9/10 : ℚ)], ![(3/10 : ℚ), (2/5 : ℚ)]], ![![(2/5 : ℚ), (1/10 : ℚ)], ![(3/10 : ℚ), (3/5 : ℚ)]]]
def g (v : Fin 4) (o : ObsAssign (D2 4)) (y : Fin 4 → Fin 2) : ℚ :=
  if v = 0 then T0 (y 0) (y 1) (y 2) else if v = 1 then T1 (y 0) else if v = 2 then T2 (o 0) (o 1) (y 1) (y 3) else if v = 3 then T3 (o 2) (y 2) (y 3) else (1/2 : ℚ)
def vj : Fin 15 → Fin 4 := ![0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 2, 2]
def cell (j : Fin 15) (o : ObsAssign (D2 4)) (y : Fin 4 → Fin 2) : Bool :=
  if j = 0 then decide (y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0) else if j = 1 then decide (y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 1) else if j = 2 then decide (y 0 = 0 ∧ y 1 = 1 ∧ y 2 = 0) else if j = 3 then decide (y 0 = 0 ∧ y 1 = 1 ∧ y 2 = 1) else if j = 4 then decide (y 0 = 1 ∧ y 1 = 0 ∧ y 2 = 0) else if j = 5 then decide (y 0 = 1 ∧ y 1 = 0 ∧ y 2 = 1) else if j = 6 then decide (y 0 = 1 ∧ y 1 = 1 ∧ y 2 = 0) else if j = 7 then decide (y 0 = 1 ∧ y 1 = 1 ∧ y 2 = 1) else if j = 8 then decide (y 0 = 0) else if j = 9 then decide (o 0 = 0 ∧ o 1 = 0 ∧ y 1 = 0 ∧ y 3 = 0) else if j = 10 then decide (o 0 = 0 ∧ o 1 = 0 ∧ y 1 = 0 ∧ y 3 = 1) else if j = 11 then decide (o 0 = 0 ∧ o 1 = 0 ∧ y 1 = 1 ∧ y 3 = 0) else if j = 12 then decide (o 0 = 0 ∧ o 1 = 1 ∧ y 1 = 0 ∧ y 3 = 0) else if j = 13 then decide (o 0 = 0 ∧ o 1 = 1 ∧ y 1 = 0 ∧ y 3 = 1) else decide (o 0 = 0 ∧ o 1 = 1 ∧ y 1 = 1 ∧ y 3 = 0)
def xs (i : Fin 16) : ObsAssign (D2 4) :=
  fun v => ⟨i.val / 2 ^ (3 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 15 → Fin 16 → ℚ := ![
  ![(-2107/470 : ℚ), (-2107/470 : ℚ), (-2107/470 : ℚ), (-2107/470 : ℚ), (2123/470 : ℚ), (2123/470 : ℚ), (2123/470 : ℚ), (2123/470 : ℚ), (-10983/470 : ℚ), (217/470 : ℚ), (-128989/1410 : ℚ), (95011/1410 : ℚ), (1703/94 : ℚ), (10903/1598 : ℚ), (1102803/7990 : ℚ), (-927597/7990 : ℚ)],
  ![(-247/705 : ℚ), (-247/705 : ℚ), (-247/705 : ℚ), (-247/705 : ℚ), (5393/705 : ℚ), (5393/705 : ℚ), (5393/705 : ℚ), (5393/705 : ℚ), (3197/705 : ℚ), (-13603/705 : ℚ), (28039/235 : ℚ), (-27883/705 : ℚ), (1417/141 : ℚ), (51161/2397 : ℚ), (-2275427/11985 : ℚ), (770173/11985 : ℚ)],
  ![(-6113/1410 : ℚ), (-6113/1410 : ℚ), (-6113/1410 : ℚ), (-6113/1410 : ℚ), (5167/1410 : ℚ), (5167/1410 : ℚ), (5167/1410 : ℚ), (5167/1410 : ℚ), (24809/282 : ℚ), (-15511/282 : ℚ), (1877/282 : ℚ), (-1241/94 : ℚ), (-58001/1410 : ℚ), (502943/23970 : ℚ), (-2411809/23970 : ℚ), (2325791/23970 : ℚ)],
  ![(-13157/1410 : ℚ), (-13157/1410 : ℚ), (-13157/1410 : ℚ), (-13157/1410 : ℚ), (-7517/1410 : ℚ), (-7517/1410 : ℚ), (-7517/1410 : ℚ), (-7517/1410 : ℚ), (-16819/282 : ℚ), (23501/282 : ℚ), (-2349/94 : ℚ), (-1447/282 : ℚ), (16171/1410 : ℚ), (-1214053/23970 : ℚ), (3618299/23970 : ℚ), (-1119301/23970 : ℚ)],
  ![(1299/470 : ℚ), (1299/470 : ℚ), (1299/470 : ℚ), (1299/470 : ℚ), (-2931/470 : ℚ), (-2931/470 : ℚ), (-2931/470 : ℚ), (-2931/470 : ℚ), (12711/470 : ℚ), (-1689/470 : ℚ), (53871/470 : ℚ), (-42129/470 : ℚ), (-3037/282 : ℚ), (-33581/4794 : ℚ), (-1216193/23970 : ℚ), (814207/23970 : ℚ)],
  ![(1583/235 : ℚ), (1583/235 : ℚ), (1583/235 : ℚ), (1583/235 : ℚ), (-297/235 : ℚ), (-297/235 : ℚ), (-297/235 : ℚ), (-297/235 : ℚ), (107/235 : ℚ), (7307/235 : ℚ), (-34573/235 : ℚ), (13427/235 : ℚ), (-97/47 : ℚ), (-4657/799 : ℚ), (257963/3995 : ℚ), (-80437/3995 : ℚ)],
  ![(3157/470 : ℚ), (3157/470 : ℚ), (3157/470 : ℚ), (3157/470 : ℚ), (-603/470 : ℚ), (-603/470 : ℚ), (-603/470 : ℚ), (-603/470 : ℚ), (-10525/94 : ℚ), (6755/94 : ℚ), (-697/94 : ℚ), (1703/94 : ℚ), (19247/1410 : ℚ), (-169121/23970 : ℚ), (802463/23970 : ℚ), (-776737/23970 : ℚ)],
  ![(2953/470 : ℚ), (2953/470 : ℚ), (2953/470 : ℚ), (2953/470 : ℚ), (1073/470 : ℚ), (1073/470 : ℚ), (1073/470 : ℚ), (1073/470 : ℚ), (6671/94 : ℚ), (-10609/94 : ℚ), (2483/94 : ℚ), (83/94 : ℚ), (-1559/470 : ℚ), (138937/7990 : ℚ), (-397991/7990 : ℚ), (128409/7990 : ℚ)],
  ![(1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (-1 : ℚ), (-1 : ℚ), (-1 : ℚ), (-1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (-1 : ℚ), (-1 : ℚ), (-1 : ℚ), (-1 : ℚ)],
  ![(236559320/394471 : ℚ), (-234192680/394471 : ℚ), (1227244120/394471 : ℚ), (-799395880/394471 : ℚ), (-38622860/394471 : ℚ), (-38622860/394471 : ℚ), (-38622860/394471 : ℚ), (-38622860/394471 : ℚ), (-340861300/394471 : ℚ), (248322700/394471 : ℚ), (53673300/394471 : ℚ), (-82366700/394471 : ℚ), (-38622860/394471 : ℚ), (-38622860/394471 : ℚ), (-38622860/394471 : ℚ), (-38622860/394471 : ℚ)],
  ![(1369190/10857 : ℚ), (-886810/10857 : ℚ), (-210010/10857 : ℚ), (-210010/10857 : ℚ), (46610/10857 : ℚ), (46610/10857 : ℚ), (46610/10857 : ℚ), (46610/10857 : ℚ), (701390/10857 : ℚ), (-690610/10857 : ℚ), (-407670/3619 : ℚ), (776990/10857 : ℚ), (46610/10857 : ℚ), (46610/10857 : ℚ), (46610/10857 : ℚ), (46610/10857 : ℚ)],
  ![(-92112518/169059 : ℚ), (90623482/169059 : ℚ), (-408403718/169059 : ℚ), (261628282/169059 : ℚ), (12627922/169059 : ℚ), (12627922/169059 : ℚ), (12627922/169059 : ℚ), (12627922/169059 : ℚ), (105072694/169059 : ℚ), (-72997706/169059 : ℚ), (-2892946/169059 : ℚ), (18059054/169059 : ℚ), (12627922/169059 : ℚ), (12627922/169059 : ℚ), (12627922/169059 : ℚ), (12627922/169059 : ℚ)],
  ![(4382230/81317 : ℚ), (4382230/81317 : ℚ), (4382230/81317 : ℚ), (4382230/81317 : ℚ), (87267050/81317 : ℚ), (-56188950/81317 : ℚ), (319385450/81317 : ℚ), (-183894550/81317 : ℚ), (4382230/81317 : ℚ), (4382230/81317 : ℚ), (4382230/81317 : ℚ), (4382230/81317 : ℚ), (-119743990/81317 : ℚ), (1797670570/1382389 : ℚ), (-8627311510/1382389 : ℚ), (5437632490/1382389 : ℚ)],
  ![(370/233 : ℚ), (370/233 : ℚ), (370/233 : ℚ), (370/233 : ℚ), (9750/233 : ℚ), (-6250/233 : ℚ), (-1450/233 : ℚ), (-1450/233 : ℚ), (370/233 : ℚ), (370/233 : ℚ), (370/233 : ℚ), (370/233 : ℚ), (2470/233 : ℚ), (-82810/3961 : ℚ), (-305850/3961 : ℚ), (286150/3961 : ℚ)],
  ![(-2761604/81317 : ℚ), (-2761604/81317 : ℚ), (-2761604/81317 : ℚ), (-2761604/81317 : ℚ), (-55516244/81317 : ℚ), (36115756/81317 : ℚ), (-196786644/81317 : ℚ), (112637356/81317 : ℚ), (-2761604/81317 : ℚ), (-2761604/81317 : ℚ), (-2761604/81317 : ℚ), (-2761604/81317 : ℚ), (72837404/81317 : ℚ), (-1091766692/1382389 : ℚ), (5381908380/1382389 : ℚ), (-3392453220/1382389 : ℚ)]]
def rA : Fin 0 → Finset (Fin 4) := ![]
def r1i : Fin 0 → Fin 16 := ![]
def r2i : Fin 0 → Fin 16 := ![]
def WT : Fin 16 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 16 → Fin 16 → ℚ := ![
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 4) := {0, 1, 2, 3}

/-- The certificate data. -/
def B : GenCert Gr C0 2 15 :=
  GenCert.ofProj Gr C0 15 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b38`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 4) C0 = ancSub Gr (D2 4) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 4), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b38

namespace CertG_b40

def dirM : Fin 4 → Fin 4 → Bool := ![![false, false, true, false], ![false, false, false, true], ![false, false, false, true], ![false, false, false, false]]
def uc1 : Fin 3 → Fin 4 := ![0, 1, 0]
def uc2 : Fin 3 → Fin 4 := ![1, 2, 3]

def Gr : SemiMarkovianGraph (Fin 4) (Fin 3) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T0 : Fin 2 → Fin 2 → ℚ := ![![(1/10 : ℚ), (1/5 : ℚ)], ![(1/5 : ℚ), (3/5 : ℚ)]]
def T1 : Fin 2 → Fin 2 → ℚ := ![![(3/10 : ℚ), (1/2 : ℚ)], ![(1/2 : ℚ), (2/5 : ℚ)]]
def T2 : Fin 2 → Fin 2 → ℚ := ![![(1/10 : ℚ), (3/10 : ℚ)], ![(7/10 : ℚ), (7/10 : ℚ)]]
def T3 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(9/10 : ℚ), (3/5 : ℚ)], ![(9/10 : ℚ), (4/5 : ℚ)]], ![![(9/10 : ℚ), (1/2 : ℚ)], ![(1/10 : ℚ), (1/10 : ℚ)]]]
def g (v : Fin 4) (o : ObsAssign (D2 4)) (y : Fin 3 → Fin 2) : ℚ :=
  if v = 0 then T0 (y 0) (y 2) else if v = 1 then T1 (y 0) (y 1) else if v = 2 then T2 (o 0) (y 1) else if v = 3 then T3 (o 1) (o 2) (y 2) else (1/2 : ℚ)
def vj : Fin 15 → Fin 4 := ![0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3]
def cell (j : Fin 15) (o : ObsAssign (D2 4)) (y : Fin 3 → Fin 2) : Bool :=
  if j = 0 then decide (y 0 = 0 ∧ y 2 = 0) else if j = 1 then decide (y 0 = 0 ∧ y 2 = 1) else if j = 2 then decide (y 0 = 1 ∧ y 2 = 0) else if j = 3 then decide (y 0 = 1 ∧ y 2 = 1) else if j = 4 then decide (y 0 = 0 ∧ y 1 = 0) else if j = 5 then decide (y 0 = 0 ∧ y 1 = 1) else if j = 6 then decide (y 0 = 1 ∧ y 1 = 0) else if j = 7 then decide (o 0 = 0 ∧ y 1 = 0) else if j = 8 then decide (o 0 = 1 ∧ y 1 = 0) else if j = 9 then decide (o 0 = 1 ∧ y 1 = 1) else if j = 10 then decide (o 1 = 0 ∧ o 2 = 0 ∧ y 2 = 0) else if j = 11 then decide (o 1 = 0 ∧ o 2 = 0 ∧ y 2 = 1) else if j = 12 then decide (o 1 = 0 ∧ o 2 = 1 ∧ y 2 = 0) else if j = 13 then decide (o 1 = 1 ∧ o 2 = 1 ∧ y 2 = 0) else decide (o 1 = 1 ∧ o 2 = 1 ∧ y 2 = 1)
def xs (i : Fin 16) : ObsAssign (D2 4) :=
  fun v => ⟨i.val / 2 ^ (3 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 15 → Fin 16 → ℚ := ![
  ![(857119/113883 : ℚ), (857119/113883 : ℚ), (-31622069/113883 : ℚ), (144427651/113883 : ℚ), (81935116/113883 : ℚ), (-132901814/113883 : ℚ), (24007/113883 : ℚ), (24007/113883 : ℚ), (336235/113883 : ℚ), (336235/113883 : ℚ), (4466909/37961 : ℚ), (-71363953/113883 : ℚ), (269576/6699 : ℚ), (-10432538/113883 : ℚ), (-230317/113883 : ℚ), (-230317/113883 : ℚ)],
  ![(11788688/113883 : ℚ), (11788688/113883 : ℚ), (-72306904/113883 : ℚ), (366611576/113883 : ℚ), (303449750/113883 : ℚ), (-489577870/113883 : ℚ), (1730444/113883 : ℚ), (1730444/113883 : ℚ), (589264/10353 : ℚ), (589264/10353 : ℚ), (13782744/37961 : ℚ), (-169982888/113883 : ℚ), (2398798/6699 : ℚ), (-73543654/113883 : ℚ), (6610060/113883 : ℚ), (6610060/113883 : ℚ)],
  ![(-23673/3451 : ℚ), (-23673/3451 : ℚ), (10843697/37961 : ℚ), (-49447303/37961 : ℚ), (-2491544/3451 : ℚ), (4055206/3451 : ℚ), (53841/37961 : ℚ), (53841/37961 : ℚ), (-127851/37961 : ℚ), (-127851/37961 : ℚ), (-4617511/37961 : ℚ), (24411489/37961 : ℚ), (-102656/2233 : ℚ), (3917098/37961 : ℚ), (53113/37961 : ℚ), (53113/37961 : ℚ)],
  ![(-3878944/37961 : ℚ), (-3878944/37961 : ℚ), (23875216/37961 : ℚ), (-120823184/37961 : ℚ), (-100978716/37961 : ℚ), (162961884/37961 : ℚ), (-562736/37961 : ℚ), (-562736/37961 : ℚ), (-2220784/37961 : ℚ), (-2220784/37961 : ℚ), (-13708064/37961 : ℚ), (55961536/37961 : ℚ), (-791268/2233 : ℚ), (23999044/37961 : ℚ), (-205056/3451 : ℚ), (-205056/3451 : ℚ)],
  ![(-373726/6699 : ℚ), (-373726/6699 : ℚ), (-792718/6699 : ℚ), (4030562/6699 : ℚ), (3417908/6699 : ℚ), (-4486912/6699 : ℚ), (11162/6699 : ℚ), (11162/6699 : ℚ), (89366/6699 : ℚ), (89366/6699 : ℚ), (155098/2233 : ℚ), (-1857026/6699 : ℚ), (348800/6699 : ℚ), (-665620/6699 : ℚ), (3914/609 : ℚ), (3914/609 : ℚ)],
  ![(190117/6699 : ℚ), (190117/6699 : ℚ), (1980577/6699 : ℚ), (-10077623/6699 : ℚ), (-7922372/6699 : ℚ), (11839678/6699 : ℚ), (-2327/6699 : ℚ), (-2327/6699 : ℚ), (-145463/6699 : ℚ), (-145463/6699 : ℚ), (-361761/2233 : ℚ), (4720517/6699 : ℚ), (-901232/6699 : ℚ), (1634818/6699 : ℚ), (-136867/6699 : ℚ), (-136867/6699 : ℚ)],
  ![(65669/2233 : ℚ), (65669/2233 : ℚ), (-391487/2233 : ℚ), (2020153/2233 : ℚ), (1497022/2233 : ℚ), (-2455388/2233 : ℚ), (-7411/2233 : ℚ), (-7411/2233 : ℚ), (23165/2233 : ℚ), (23165/2233 : ℚ), (211129/2233 : ℚ), (-950031/2233 : ℚ), (179678/2233 : ℚ), (-327532/2233 : ℚ), (26805/2233 : ℚ), (26805/2233 : ℚ)],
  ![(52/11 : ℚ), (52/11 : ℚ), (-28/11 : ℚ), (-28/11 : ℚ), (52/11 : ℚ), (52/11 : ℚ), (-28/11 : ℚ), (-28/11 : ℚ), (-12/11 : ℚ), (-12/11 : ℚ), (-12/11 : ℚ), (-12/11 : ℚ), (-12/11 : ℚ), (-12/11 : ℚ), (-12/11 : ℚ), (-12/11 : ℚ)],
  ![(-48/319 : ℚ), (-48/319 : ℚ), (-48/319 : ℚ), (-48/319 : ℚ), (-48/319 : ℚ), (-48/319 : ℚ), (-48/319 : ℚ), (-48/319 : ℚ), (-1932/319 : ℚ), (-1932/319 : ℚ), (4348/319 : ℚ), (4348/319 : ℚ), (1548/319 : ℚ), (1548/319 : ℚ), (-3772/319 : ℚ), (-3772/319 : ℚ)],
  ![(136/319 : ℚ), (136/319 : ℚ), (136/319 : ℚ), (136/319 : ℚ), (136/319 : ℚ), (136/319 : ℚ), (136/319 : ℚ), (136/319 : ℚ), (2284/319 : ℚ), (2284/319 : ℚ), (-4876/319 : ℚ), (-4876/319 : ℚ), (-1196/319 : ℚ), (-1196/319 : ℚ), (3244/319 : ℚ), (3244/319 : ℚ)],
  ![(-1303670185/69620474 : ℚ), (2492429815/69620474 : ℚ), (608159455/69620474 : ℚ), (-3467512145/69620474 : ℚ), (-1514443055/69620474 : ℚ), (2351549845/69620474 : ℚ), (-3191285/69620474 : ℚ), (-3191285/69620474 : ℚ), (122036575/69620474 : ℚ), (-89476775/9945782 : ℚ), (-387494785/69620474 : ℚ), (1574865615/69620474 : ℚ), (-2182835/372302 : ℚ), (63307205/6329134 : ℚ), (-65695125/69620474 : ℚ), (-65695125/69620474 : ℚ)],
  ![(1928075/70609 : ℚ), (-3615925/70609 : ℚ), (-50375/6419 : ℚ), (327625/6419 : ℚ), (2101325/70609 : ℚ), (-3096175/70609 : ℚ), (6325/6419 : ℚ), (6325/6419 : ℚ), (80275/70609 : ℚ), (7475/1441 : ℚ), (44825/6419 : ℚ), (-137175/6419 : ℚ), (609275/70609 : ℚ), (-875725/70609 : ℚ), (164775/70609 : ℚ), (164775/70609 : ℚ)],
  ![(371585/455532 : ℚ), (371585/455532 : ℚ), (834425/455532 : ℚ), (-1845175/455532 : ℚ), (170615/455532 : ℚ), (840515/455532 : ℚ), (432485/455532 : ℚ), (432485/455532 : ℚ), (424505/455532 : ℚ), (424505/455532 : ℚ), (494115/151844 : ℚ), (-5663255/455532 : ℚ), (22105/26796 : ℚ), (567185/455532 : ℚ), (390205/455532 : ℚ), (390205/455532 : ℚ)],
  ![(-14900/38493 : ℚ), (-14900/38493 : ℚ), (-14900/38493 : ℚ), (-14900/38493 : ℚ), (-14900/38493 : ℚ), (-14900/38493 : ℚ), (-392900/38493 : ℚ), (27100/38493 : ℚ), (-14900/38493 : ℚ), (-14900/38493 : ℚ), (-14900/38493 : ℚ), (-14900/38493 : ℚ), (-14900/38493 : ℚ), (-14900/38493 : ℚ), (631300/38493 : ℚ), (-28900/12831 : ℚ)],
  ![(-15800/38493 : ℚ), (-15800/38493 : ℚ), (-15800/38493 : ℚ), (-15800/38493 : ℚ), (-15800/38493 : ℚ), (-15800/38493 : ℚ), (513400/38493 : ℚ), (-74600/38493 : ℚ), (-15800/38493 : ℚ), (-15800/38493 : ℚ), (-15800/38493 : ℚ), (-15800/38493 : ℚ), (-15800/38493 : ℚ), (-15800/38493 : ℚ), (-260600/38493 : ℚ), (3800/12831 : ℚ)]]
def rA : Fin 0 → Finset (Fin 4) := ![]
def r1i : Fin 0 → Fin 16 := ![]
def r2i : Fin 0 → Fin 16 := ![]
def WT : Fin 16 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 16 → Fin 16 → ℚ := ![
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 4) := {0, 1, 2, 3}

/-- The certificate data. -/
def B : GenCert Gr C0 2 15 :=
  GenCert.ofProj Gr C0 15 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b40`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 4) C0 = ancSub Gr (D2 4) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 4), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b40

namespace CertG_b41

def dirM : Fin 3 → Fin 3 → Bool := ![![false, true, true], ![false, false, false], ![false, false, false]]
def uc1 : Fin 2 → Fin 3 := ![0, 1]
def uc2 : Fin 2 → Fin 3 := ![1, 2]

def Gr : SemiMarkovianGraph (Fin 3) (Fin 2) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T0 : Fin 2 → ℚ := ![(1/10 : ℚ), (1/5 : ℚ)]
def T1 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(1/5 : ℚ), (3/5 : ℚ)], ![(3/10 : ℚ), (1/2 : ℚ)]], ![![(1/2 : ℚ), (2/5 : ℚ)], ![(1/10 : ℚ), (3/10 : ℚ)]]]
def T2 : Fin 2 → Fin 2 → ℚ := ![![(7/10 : ℚ), (7/10 : ℚ)], ![(9/10 : ℚ), (3/5 : ℚ)]]
def g (v : Fin 3) (o : ObsAssign (D2 3)) (y : Fin 2 → Fin 2) : ℚ :=
  if v = 0 then T0 (y 0) else if v = 1 then T1 (o 0) (y 0) (y 1) else if v = 2 then T2 (o 0) (y 1) else (1/2 : ℚ)
def vj : Fin 7 → Fin 3 := ![0, 0, 1, 1, 2, 2, 2]
def cell (j : Fin 7) (o : ObsAssign (D2 3)) (y : Fin 2 → Fin 2) : Bool :=
  if j = 0 then decide (y 0 = 0) else if j = 1 then decide (y 0 = 1) else if j = 2 then decide (o 0 = 0 ∧ y 0 = 0 ∧ y 1 = 0) else if j = 3 then decide (o 0 = 1 ∧ y 0 = 0 ∧ y 1 = 0) else if j = 4 then decide (o 0 = 0 ∧ y 1 = 0) else if j = 5 then decide (o 0 = 0 ∧ y 1 = 1) else decide (o 0 = 1 ∧ y 1 = 0)
def xs (i : Fin 8) : ObsAssign (D2 3) :=
  fun v => ⟨i.val / 2 ^ (2 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 7 → Fin 8 → ℚ := ![
  ![(262/51 : ℚ), (262/51 : ℚ), (262/51 : ℚ), (262/51 : ℚ), (718/51 : ℚ), (-3962/51 : ℚ), (38/51 : ℚ), (2158/51 : ℚ)],
  ![(-211/51 : ℚ), (-211/51 : ℚ), (-211/51 : ℚ), (-211/51 : ℚ), (-769/51 : ℚ), (3911/51 : ℚ), (-89/51 : ℚ), (-2209/51 : ℚ)],
  ![(22 : ℚ), (22 : ℚ), (-18 : ℚ), (-18 : ℚ), (-2 : ℚ), (-2 : ℚ), (-2 : ℚ), (-2 : ℚ)],
  ![(1004/459 : ℚ), (1004/459 : ℚ), (1004/459 : ℚ), (1004/459 : ℚ), (4916/459 : ℚ), (-18484/459 : ℚ), (-524/459 : ℚ), (10076/459 : ℚ)],
  ![(-41/6 : ℚ), (33/2 : ℚ), (49/6 : ℚ), (-37/2 : ℚ), (1/6 : ℚ), (1/6 : ℚ), (1/6 : ℚ), (1/6 : ℚ)],
  ![(73/6 : ℚ), (-49/2 : ℚ), (-17/6 : ℚ), (21/2 : ℚ), (7/6 : ℚ), (7/6 : ℚ), (7/6 : ℚ), (7/6 : ℚ)],
  ![(5/17 : ℚ), (5/17 : ℚ), (5/17 : ℚ), (5/17 : ℚ), (15/17 : ℚ), (-25/17 : ℚ), (15/17 : ℚ), (-25/17 : ℚ)]]
def rA : Fin 0 → Finset (Fin 3) := ![]
def r1i : Fin 0 → Fin 8 := ![]
def r2i : Fin 0 → Fin 8 := ![]
def WT : Fin 8 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 8 → Fin 8 → ℚ := ![
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 3) := {0, 1, 2}

/-- The certificate data. -/
def B : GenCert Gr C0 2 7 :=
  GenCert.ofProj Gr C0 7 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b41`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 3) C0 = ancSub Gr (D2 3) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 3), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b41

namespace CertG_b44

def dirM : Fin 4 → Fin 4 → Bool := ![![false, false, true, false], ![false, false, false, true], ![false, false, false, false], ![false, false, false, false]]
def uc1 : Fin 3 → Fin 4 := ![0, 0, 0]
def uc2 : Fin 3 → Fin 4 := ![1, 2, 3]

def Gr : SemiMarkovianGraph (Fin 4) (Fin 3) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T0 : Fin 3 → Fin 3 → Fin 3 → ℚ := ![![![(1/10 : ℚ), (1/5 : ℚ), (1/5 : ℚ)], ![(3/5 : ℚ), (3/10 : ℚ), (1/2 : ℚ)], ![(1/2 : ℚ), (2/5 : ℚ), (1/10 : ℚ)]], ![![(3/10 : ℚ), (7/10 : ℚ), (7/10 : ℚ)], ![(9/10 : ℚ), (3/5 : ℚ), (9/10 : ℚ)], ![(4/5 : ℚ), (9/10 : ℚ), (1/2 : ℚ)]], ![![(1/10 : ℚ), (1/10 : ℚ), (3/5 : ℚ)], ![(4/5 : ℚ), (3/5 : ℚ), (7/10 : ℚ)], ![(7/10 : ℚ), (9/10 : ℚ), (3/10 : ℚ)]]]
def T1 : Fin 3 → ℚ := ![(9/10 : ℚ), (3/10 : ℚ), (2/5 : ℚ)]
def T2 : Fin 2 → Fin 3 → ℚ := ![![(2/5 : ℚ), (1/10 : ℚ), (3/10 : ℚ)], ![(3/5 : ℚ), (3/10 : ℚ), (3/10 : ℚ)]]
def T3 : Fin 2 → Fin 3 → ℚ := ![![(9/10 : ℚ), (9/10 : ℚ), (3/5 : ℚ)], ![(9/10 : ℚ), (9/10 : ℚ), (3/10 : ℚ)]]
def g (v : Fin 4) (o : ObsAssign (D2 4)) (y : Fin 3 → Fin 3) : ℚ :=
  if v = 0 then T0 (y 0) (y 1) (y 2) else if v = 1 then T1 (y 0) else if v = 2 then T2 (o 0) (y 1) else if v = 3 then T3 (o 1) (y 2) else (1/2 : ℚ)
def vj : Fin 15 → Fin 4 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 3]
def cell (j : Fin 15) (o : ObsAssign (D2 4)) (y : Fin 3 → Fin 3) : Bool :=
  if j = 0 then decide (y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0) else if j = 1 then decide (y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 2) else if j = 2 then decide (y 0 = 0 ∧ y 1 = 1 ∧ y 2 = 0) else if j = 3 then decide (y 0 = 0 ∧ y 1 = 1 ∧ y 2 = 2) else if j = 4 then decide (y 0 = 0 ∧ y 1 = 2 ∧ y 2 = 0) else if j = 5 then decide (y 0 = 0 ∧ y 1 = 2 ∧ y 2 = 2) else if j = 6 then decide (y 0 = 1 ∧ y 1 = 0 ∧ y 2 = 0) else if j = 7 then decide (y 0 = 1 ∧ y 1 = 0 ∧ y 2 = 2) else if j = 8 then decide (y 0 = 1 ∧ y 1 = 1 ∧ y 2 = 0) else if j = 9 then decide (y 0 = 1 ∧ y 1 = 1 ∧ y 2 = 2) else if j = 10 then decide (y 0 = 1 ∧ y 1 = 2 ∧ y 2 = 0) else if j = 11 then decide (y 0 = 1 ∧ y 1 = 2 ∧ y 2 = 2) else if j = 12 then decide (y 0 = 0) else if j = 13 then decide (o 1 = 0 ∧ y 2 = 0) else decide (o 1 = 1 ∧ y 2 = 0)
def xs (i : Fin 16) : ObsAssign (D2 4) :=
  fun v => ⟨i.val / 2 ^ (3 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 15 → Fin 16 → ℚ := ![
  ![(3749/320 : ℚ), (-5911/320 : ℚ), (3749/320 : ℚ), (-5911/320 : ℚ), (-1479/320 : ℚ), (441/320 : ℚ), (-1479/320 : ℚ), (441/320 : ℚ), (-27611/320 : ℚ), (41129/320 : ℚ), (17189/320 : ℚ), (-26071/320 : ℚ), (10281/320 : ℚ), (-4599/320 : ℚ), (-6519/320 : ℚ), (2601/320 : ℚ)],
  ![(-789/320 : ℚ), (8871/320 : ℚ), (-789/320 : ℚ), (8871/320 : ℚ), (439/320 : ℚ), (-1481/320 : ℚ), (439/320 : ℚ), (-1481/320 : ℚ), (7051/320 : ℚ), (-61689/320 : ℚ), (-4149/320 : ℚ), (39111/320 : ℚ), (-1241/320 : ℚ), (13639/320 : ℚ), (1159/320 : ℚ), (-7961/320 : ℚ)],
  ![(-690031/4480 : ℚ), (988709/4480 : ℚ), (250769/4480 : ℚ), (-422491/4480 : ℚ), (223101/4480 : ℚ), (-140979/4480 : ℚ), (-129699/4480 : ℚ), (10221/4480 : ℚ), (-250991/4480 : ℚ), (330149/4480 : ℚ), (62609/4480 : ℚ), (-140251/4480 : ℚ), (58461/4480 : ℚ), (-70419/4480 : ℚ), (-59139/4480 : ℚ), (-20019/4480 : ℚ)],
  ![(224111/4480 : ℚ), (-1454629/4480 : ℚ), (-11089/4480 : ℚ), (662171/4480 : ℚ), (14339/4480 : ℚ), (378419/4480 : ℚ), (64739/4480 : ℚ), (-75181/4480 : ℚ), (114351/4480 : ℚ), (-466789/4480 : ℚ), (35951/4480 : ℚ), (238811/4480 : ℚ), (37859/4480 : ℚ), (166739/4480 : ℚ), (54659/4480 : ℚ), (15539/4480 : ℚ)],
  ![(745361/4480 : ℚ), (-1041179/4480 : ℚ), (-195439/4480 : ℚ), (370021/4480 : ℚ), (-242931/4480 : ℚ), (135549/4480 : ℚ), (109869/4480 : ℚ), (-15651/4480 : ℚ), (557201/4480 : ℚ), (-758939/4480 : ℚ), (-383599/4480 : ℚ), (652261/4480 : ℚ), (-172371/4480 : ℚ), (105309/4480 : ℚ), (180429/4480 : ℚ), (-45891/4480 : ℚ)],
  ![(-232401/4480 : ℚ), (1554139/4480 : ℚ), (2799/4480 : ℚ), (-562661/4480 : ℚ), (-28109/4480 : ℚ), (-406589/4480 : ℚ), (-78509/4480 : ℚ), (47011/4480 : ℚ), (-185361/4480 : ℚ), (1130779/4480 : ℚ), (49839/4480 : ℚ), (-986021/4480 : ℚ), (-38189/4480 : ℚ), (-315869/4480 : ℚ), (-88589/4480 : ℚ), (137731/4480 : ℚ)],
  ![(-467/320 : ℚ), (913/320 : ℚ), (-467/320 : ℚ), (913/320 : ℚ), (4257/320 : ℚ), (-1503/320 : ℚ), (4257/320 : ℚ), (-1503/320 : ℚ), (4013/320 : ℚ), (-5807/320 : ℚ), (-2387/320 : ℚ), (3793/320 : ℚ), (-31023/320 : ℚ), (13617/320 : ℚ), (19377/320 : ℚ), (-7983/320 : ℚ)],
  ![(387/320 : ℚ), (-993/320 : ℚ), (387/320 : ℚ), (-993/320 : ℚ), (-337/320 : ℚ), (5423/320 : ℚ), (-337/320 : ℚ), (5423/320 : ℚ), (-733/320 : ℚ), (9087/320 : ℚ), (867/320 : ℚ), (-5313/320 : ℚ), (4703/320 : ℚ), (-39937/320 : ℚ), (-2497/320 : ℚ), (24863/320 : ℚ)],
  ![(113593/4480 : ℚ), (-126227/4480 : ℚ), (-20807/4480 : ℚ), (75373/4480 : ℚ), (-730203/4480 : ℚ), (362037/4480 : ℚ), (328197/4480 : ℚ), (-91563/4480 : ℚ), (50873/4480 : ℚ), (-32147/4480 : ℚ), (6073/4480 : ℚ), (35053/4480 : ℚ), (-236283/4480 : ℚ), (150357/4480 : ℚ), (116517/4480 : ℚ), (-843/4480 : ℚ)],
  ![(9607/4480 : ℚ), (249427/4480 : ℚ), (43207/4480 : ℚ), (-52973/4480 : ℚ), (150043/4480 : ℚ), (-942197/4480 : ℚ), (-1157/4480 : ℚ), (418603/4480 : ℚ), (25287/4480 : ℚ), (108307/4480 : ℚ), (36487/4480 : ℚ), (7507/4480 : ℚ), (79483/4480 : ℚ), (-307157/4480 : ℚ), (29083/4480 : ℚ), (146443/4480 : ℚ)],
  ![(-133703/4480 : ℚ), (121517/4480 : ℚ), (697/4480 : ℚ), (-80083/4480 : ℚ), (775413/4480 : ℚ), (-360027/4480 : ℚ), (-282987/4480 : ℚ), (93573/4480 : ℚ), (-106823/4480 : ℚ), (81197/4480 : ℚ), (27577/4480 : ℚ), (-120403/4480 : ℚ), (563733/4480 : ℚ), (-269307/4480 : ℚ), (-494667/4480 : ℚ), (184293/4480 : ℚ)],
  ![(-16377/4480 : ℚ), (-271597/4480 : ℚ), (-49977/4480 : ℚ), (30803/4480 : ℚ), (-141493/4480 : ℚ), (993947/4480 : ℚ), (9707/4480 : ℚ), (-366853/4480 : ℚ), (-23097/4480 : ℚ), (-211117/4480 : ℚ), (-56697/4480 : ℚ), (91283/4480 : ℚ), (-111253/4480 : ℚ), (721787/4480 : ℚ), (39947/4480 : ℚ), (-639013/4480 : ℚ)],
  ![(3/2 : ℚ), (3/2 : ℚ), (3/2 : ℚ), (3/2 : ℚ), (-3/2 : ℚ), (-3/2 : ℚ), (-3/2 : ℚ), (-3/2 : ℚ), (3/2 : ℚ), (3/2 : ℚ), (3/2 : ℚ), (3/2 : ℚ), (-3/2 : ℚ), (-3/2 : ℚ), (-3/2 : ℚ), (-3/2 : ℚ)],
  ![(63/32 : ℚ), (-117/32 : ℚ), (63/32 : ℚ), (-117/32 : ℚ), (27/32 : ℚ), (27/32 : ℚ), (27/32 : ℚ), (27/32 : ℚ), (63/32 : ℚ), (-117/32 : ℚ), (63/32 : ℚ), (-117/32 : ℚ), (27/32 : ℚ), (27/32 : ℚ), (27/32 : ℚ), (27/32 : ℚ)],
  ![(9/14 : ℚ), (9/14 : ℚ), (9/14 : ℚ), (9/14 : ℚ), (18/7 : ℚ), (-27/7 : ℚ), (18/7 : ℚ), (-27/7 : ℚ), (9/14 : ℚ), (9/14 : ℚ), (9/14 : ℚ), (9/14 : ℚ), (18/7 : ℚ), (-27/7 : ℚ), (18/7 : ℚ), (-27/7 : ℚ)]]
def rA : Fin 0 → Finset (Fin 4) := ![]
def r1i : Fin 0 → Fin 16 := ![]
def r2i : Fin 0 → Fin 16 := ![]
def WT : Fin 16 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 16 → Fin 16 → ℚ := ![
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 4) := {0, 1, 2, 3}

/-- The certificate data. -/
def B : GenCert Gr C0 3 15 :=
  GenCert.ofProj Gr C0 15 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b44`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 4) C0 = ancSub Gr (D2 4) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 4), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b44

namespace CertG_b49

def dirM : Fin 4 → Fin 4 → Bool := ![![false, false, true, true], ![false, false, false, true], ![false, false, false, true], ![false, false, false, false]]
def uc1 : Fin 4 → Fin 4 := ![0, 1, 0, 0]
def uc2 : Fin 4 → Fin 4 := ![1, 2, 3, 2]

def Gr : SemiMarkovianGraph (Fin 4) (Fin 4) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T0 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(1/10 : ℚ), (1/5 : ℚ)], ![(1/5 : ℚ), (3/5 : ℚ)]], ![![(3/10 : ℚ), (1/2 : ℚ)], ![(1/2 : ℚ), (2/5 : ℚ)]]]
def T1 : Fin 2 → Fin 2 → ℚ := ![![(1/10 : ℚ), (3/10 : ℚ)], ![(7/10 : ℚ), (7/10 : ℚ)]]
def T2 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(9/10 : ℚ), (3/5 : ℚ)], ![(9/10 : ℚ), (4/5 : ℚ)]], ![![(9/10 : ℚ), (1/2 : ℚ)], ![(1/10 : ℚ), (1/10 : ℚ)]]]
def T3 : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![![(3/5 : ℚ), (4/5 : ℚ)], ![(3/5 : ℚ), (7/10 : ℚ)]], ![![(7/10 : ℚ), (9/10 : ℚ)], ![(3/10 : ℚ), (9/10 : ℚ)]]], ![![![(3/10 : ℚ), (2/5 : ℚ)], ![(2/5 : ℚ), (1/10 : ℚ)]], ![![(3/10 : ℚ), (3/5 : ℚ)], ![(3/10 : ℚ), (3/10 : ℚ)]]]]
def g (v : Fin 4) (o : ObsAssign (D2 4)) (y : Fin 4 → Fin 2) : ℚ :=
  if v = 0 then T0 (y 0) (y 2) (y 3) else if v = 1 then T1 (y 0) (y 1) else if v = 2 then T2 (o 0) (y 1) (y 3) else if v = 3 then T3 (o 0) (o 1) (o 2) (y 2) else (1/2 : ℚ)
def vj : Fin 15 → Fin 4 := ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 3, 3]
def cell (j : Fin 15) (o : ObsAssign (D2 4)) (y : Fin 4 → Fin 2) : Bool :=
  if j = 0 then decide (y 0 = 0 ∧ y 2 = 0 ∧ y 3 = 0) else if j = 1 then decide (y 0 = 0 ∧ y 2 = 0 ∧ y 3 = 1) else if j = 2 then decide (y 0 = 0 ∧ y 2 = 1 ∧ y 3 = 0) else if j = 3 then decide (y 0 = 0 ∧ y 2 = 1 ∧ y 3 = 1) else if j = 4 then decide (y 0 = 1 ∧ y 2 = 0 ∧ y 3 = 0) else if j = 5 then decide (y 0 = 1 ∧ y 2 = 0 ∧ y 3 = 1) else if j = 6 then decide (y 0 = 1 ∧ y 2 = 1 ∧ y 3 = 0) else if j = 7 then decide (y 0 = 1 ∧ y 2 = 1 ∧ y 3 = 1) else if j = 8 then decide (y 0 = 0 ∧ y 1 = 0) else if j = 9 then decide (y 0 = 0 ∧ y 1 = 1) else if j = 10 then decide (y 0 = 1 ∧ y 1 = 0) else if j = 11 then decide (o 0 = 0 ∧ y 1 = 0 ∧ y 3 = 0) else if j = 12 then decide (o 0 = 0 ∧ y 1 = 0 ∧ y 3 = 1) else if j = 13 then decide (o 0 = 0 ∧ o 1 = 0 ∧ o 2 = 0 ∧ y 2 = 0) else decide (o 0 = 1 ∧ o 1 = 1 ∧ o 2 = 1 ∧ y 2 = 0)
def xs (i : Fin 16) : ObsAssign (D2 4) :=
  fun v => ⟨i.val / 2 ^ (3 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 15 → Fin 16 → ℚ := ![
  ![(-856513/87120 : ℚ), (-856513/87120 : ℚ), (-4043713/87120 : ℚ), (7428287/87120 : ℚ), (-4213369/87120 : ℚ), (17238671/87120 : ℚ), (103997/7920 : ℚ), (-6833353/87120 : ℚ), (-1459157/17424 : ℚ), (57137/1584 : ℚ), (-145297/87120 : ℚ), (-788737/87120 : ℚ), (-1749289/17424 : ℚ), (1193911/17424 : ℚ), (-114329/17424 : ℚ), (-114329/17424 : ℚ)],
  ![(10998473/174240 : ℚ), (10998473/174240 : ℚ), (166844873/174240 : ℚ), (-319059127/174240 : ℚ), (-46160351/174240 : ℚ), (76850803/58080 : ℚ), (6756209/47520 : ℚ), (-2388183/19360 : ℚ), (-21799235/34848 : ℚ), (1502471/3168 : ℚ), (-63643303/174240 : ℚ), (25707337/174240 : ℚ), (-90362765/104544 : ℚ), (29359345/34848 : ℚ), (1065025/34848 : ℚ), (1065025/34848 : ℚ)],
  ![(-177217/15840 : ℚ), (-177217/15840 : ℚ), (840383/15840 : ℚ), (-2087617/15840 : ℚ), (-1702361/15840 : ℚ), (728311/1760 : ℚ), (-3241/4320 : ℚ), (-342499/5280 : ℚ), (19819/3168 : ℚ), (-2575/288 : ℚ), (-355153/15840 : ℚ), (-190913/15840 : ℚ), (-3279899/9504 : ℚ), (830167/3168 : ℚ), (-30713/3168 : ℚ), (-30713/3168 : ℚ)],
  ![(2011267/87120 : ℚ), (2011267/87120 : ℚ), (11361667/87120 : ℚ), (-18830333/87120 : ℚ), (5482891/87120 : ℚ), (-13824269/87120 : ℚ), (359977/7920 : ℚ), (1372027/87120 : ℚ), (-1873345/17424 : ℚ), (148909/1584 : ℚ), (-5419277/87120 : ℚ), (4156483/87120 : ℚ), (2654683/17424 : ℚ), (-1387717/17424 : ℚ), (256043/17424 : ℚ), (256043/17424 : ℚ)],
  ![(609673/87120 : ℚ), (609673/87120 : ℚ), (3796873/87120 : ℚ), (-7675127/87120 : ℚ), (5011969/87120 : ℚ), (-21667271/87120 : ℚ), (-63077/7920 : ℚ), (5541073/87120 : ℚ), (4337021/17424 : ℚ), (-239033/1584 : ℚ), (3034777/87120 : ℚ), (193417/87120 : ℚ), (2733745/17424 : ℚ), (-2532655/17424 : ℚ), (169505/17424 : ℚ), (169505/17424 : ℚ)],
  ![(-10562873/174240 : ℚ), (-10562873/174240 : ℚ), (-166409273/174240 : ℚ), (319494727/174240 : ℚ), (43111151/174240 : ℚ), (-72059203/58080 : ℚ), (-7271009/47520 : ℚ), (2823783/19360 : ℚ), (17704595/34848 : ℚ), (-1241111/3168 : ℚ), (53624503/174240 : ℚ), (-24110137/174240 : ℚ), (84003005/104544 : ℚ), (-26832865/34848 : ℚ), (-1326385/34848 : ℚ), (-1326385/34848 : ℚ)],
  ![(285457/15840 : ℚ), (285457/15840 : ℚ), (-732143/15840 : ℚ), (2195857/15840 : ℚ), (1620521/15840 : ℚ), (-1895413/5280 : ℚ), (-1799/4320 : ℚ), (147313/1760 : ℚ), (-619099/3168 : ℚ), (28735/288 : ℚ), (83233/15840 : ℚ), (552593/15840 : ℚ), (2514827/9504 : ℚ), (-662791/3168 : ℚ), (71369/3168 : ℚ), (71369/3168 : ℚ)],
  ![(-2229067/87120 : ℚ), (-2229067/87120 : ℚ), (-11579467/87120 : ℚ), (18612533/87120 : ℚ), (-3958291/87120 : ℚ), (6636869/87120 : ℚ), (-274177/7920 : ℚ), (-3332227/87120 : ℚ), (4269145/17424 : ℚ), (-247909/1584 : ℚ), (8686277/87120 : ℚ), (-6697483/87120 : ℚ), (-1246243/17424 : ℚ), (472957/17424 : ℚ), (-473843/17424 : ℚ), (-473843/17424 : ℚ)],
  ![(-452091/4840 : ℚ), (-452091/4840 : ℚ), (-7437691/4840 : ℚ), (14178309/4840 : ℚ), (23108293/43560 : ℚ), (-111258787/43560 : ℚ), (-3226667/11880 : ℚ), (16523861/43560 : ℚ), (1110457/968 : ℚ), (-73285/88 : ℚ), (9227663/14520 : ℚ), (-10452131/43560 : ℚ), (43568111/26136 : ℚ), (-4594921/2904 : ℚ), (-40947/968 : ℚ), (-40947/968 : ℚ)],
  ![(-587819/29040 : ℚ), (-587819/29040 : ℚ), (-8498219/29040 : ℚ), (16125781/29040 : ℚ), (6639719/87120 : ℚ), (-34485521/87120 : ℚ), (-1221481/23760 : ℚ), (4284823/87120 : ℚ), (1200857/5808 : ℚ), (-82661/528 : ℚ), (3487109/29040 : ℚ), (-4120033/87120 : ℚ), (13269253/52272 : ℚ), (-480961/1936 : ℚ), (-83443/5808 : ℚ), (-83443/5808 : ℚ)],
  ![(671689/5808 : ℚ), (671689/5808 : ℚ), (10636489/5808 : ℚ), (-20227511/5808 : ℚ), (-10606109/17424 : ℚ), (51365771/17424 : ℚ), (1525459/4752 : ℚ), (-7501357/17424 : ℚ), (-7851983/5808 : ℚ), (523427/528 : ℚ), (-1458957/1936 : ℚ), (5039707/17424 : ℚ), (-100510019/52272 : ℚ), (10621109/5808 : ℚ), (317509/5808 : ℚ), (317509/5808 : ℚ)],
  ![(-2188/27 : ℚ), (-2188/27 : ℚ), (-30028/27 : ℚ), (51572/27 : ℚ), (2708/27 : ℚ), (-21772/27 : ℚ), (-3644/27 : ℚ), (1796/27 : ℚ), (18740/27 : ℚ), (-13900/27 : ℚ), (10484/27 : ℚ), (-5836/27 : ℚ), (12484/27 : ℚ), (-14716/27 : ℚ), (-1756/27 : ℚ), (-1756/27 : ℚ)],
  ![(1492/27 : ℚ), (1492/27 : ℚ), (19252/27 : ℚ), (-33548/27 : ℚ), (-1676/27 : ℚ), (14164/27 : ℚ), (2180/27 : ℚ), (-1340/27 : ℚ), (-11948/27 : ℚ), (9172/27 : ℚ), (-6860/27 : ℚ), (3700/27 : ℚ), (-7900/27 : ℚ), (9700/27 : ℚ), (1060/27 : ℚ), (1060/27 : ℚ)],
  ![(4150/723 : ℚ), (-7850/723 : ℚ), (8950/723 : ℚ), (-15050/723 : ℚ), (550/723 : ℚ), (550/723 : ℚ), (550/723 : ℚ), (550/723 : ℚ), (16150/723 : ℚ), (-7850/723 : ℚ), (-5450/723 : ℚ), (850/241 : ℚ), (550/723 : ℚ), (550/723 : ℚ), (550/723 : ℚ), (550/723 : ℚ)],
  ![(-100/483 : ℚ), (-100/483 : ℚ), (-100/483 : ℚ), (-100/483 : ℚ), (-100/483 : ℚ), (-100/483 : ℚ), (-100/483 : ℚ), (-100/483 : ℚ), (-100/483 : ℚ), (-100/483 : ℚ), (-100/483 : ℚ), (-100/483 : ℚ), (-100/483 : ℚ), (-100/483 : ℚ), (900/161 : ℚ), (-1300/483 : ℚ)]]
def rA : Fin 0 → Finset (Fin 4) := ![]
def r1i : Fin 0 → Fin 16 := ![]
def r2i : Fin 0 → Fin 16 := ![]
def WT : Fin 16 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 16 → Fin 16 → ℚ := ![
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 4) := {0, 1, 2, 3}

/-- The certificate data. -/
def B : GenCert Gr C0 2 15 :=
  GenCert.ofProj Gr C0 15 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b49`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 4) C0 = ancSub Gr (D2 4) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 4), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b49

namespace CertG_b52

def dirM : Fin 4 → Fin 4 → Bool := ![![false, false, false, true], ![false, false, false, false], ![false, false, false, false], ![false, false, false, false]]
def uc1 : Fin 3 → Fin 4 := ![1, 1, 2]
def uc2 : Fin 3 → Fin 4 := ![2, 3, 3]

def Gr : SemiMarkovianGraph (Fin 4) (Fin 3) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T1 : Fin 2 → Fin 2 → ℚ := ![![(1/10 : ℚ), (1/5 : ℚ)], ![(1/5 : ℚ), (3/5 : ℚ)]]
def T2 : Fin 2 → Fin 2 → ℚ := ![![(3/10 : ℚ), (1/2 : ℚ)], ![(1/2 : ℚ), (2/5 : ℚ)]]
def T3 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(1/10 : ℚ), (3/10 : ℚ)], ![(7/10 : ℚ), (7/10 : ℚ)]], ![![(9/10 : ℚ), (3/5 : ℚ)], ![(9/10 : ℚ), (4/5 : ℚ)]]]
def g (v : Fin 4) (o : ObsAssign (D2 4)) (y : Fin 3 → Fin 2) : ℚ :=
  if v = 1 then T1 (y 0) (y 1) else if v = 2 then T2 (y 0) (y 2) else if v = 3 then T3 (o 0) (y 1) (y 2) else (1/2 : ℚ)
def vj : Fin 11 → Fin 4 := ![1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3]
def cell (j : Fin 11) (o : ObsAssign (D2 4)) (y : Fin 3 → Fin 2) : Bool :=
  if j = 0 then decide (y 0 = 0 ∧ y 1 = 0) else if j = 1 then decide (y 0 = 0 ∧ y 1 = 1) else if j = 2 then decide (y 0 = 1 ∧ y 1 = 0) else if j = 3 then decide (y 0 = 1 ∧ y 1 = 1) else if j = 4 then decide (y 0 = 0 ∧ y 2 = 0) else if j = 5 then decide (y 0 = 0 ∧ y 2 = 1) else if j = 6 then decide (y 0 = 1 ∧ y 2 = 0) else if j = 7 then decide (o 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0) else if j = 8 then decide (o 0 = 0 ∧ y 1 = 0 ∧ y 2 = 1) else if j = 9 then decide (o 0 = 0 ∧ y 1 = 1 ∧ y 2 = 0) else decide (o 0 = 1 ∧ y 1 = 0 ∧ y 2 = 0)
def xs (i : Fin 16) : ObsAssign (D2 4) :=
  fun v => ⟨i.val / 2 ^ (3 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 11 → Fin 16 → ℚ := ![
  ![(733/26 : ℚ), (-355/26 : ℚ), (-599/26 : ℚ), (313/26 : ℚ), (-53/26 : ℚ), (-61/26 : ℚ), (15/26 : ℚ), (7/26 : ℚ), (-405/26 : ℚ), (783/26 : ℚ), (263/26 : ℚ), (-549/26 : ℚ), (69/26 : ℚ), (-183/26 : ℚ), (-63/26 : ℚ), (85/26 : ℚ)],
  ![(-171/26 : ℚ), (3093/26 : ℚ), (185/26 : ℚ), (-2551/26 : ℚ), (-309/26 : ℚ), (-285/26 : ℚ), (7/26 : ℚ), (31/26 : ℚ), (-2165/26 : ℚ), (5087/26 : ℚ), (1291/26 : ℚ), (-3657/26 : ℚ), (157/26 : ℚ), (-751/26 : ℚ), (-227/26 : ℚ), (265/26 : ℚ)],
  ![(-321/13 : ℚ), (223/13 : ℚ), (345/13 : ℚ), (-111/13 : ℚ), (-19/13 : ℚ), (-15/13 : ℚ), (-53/13 : ℚ), (-49/13 : ℚ), (27/13 : ℚ), (-125/13 : ℚ), (-307/13 : ℚ), (541/13 : ℚ), (-41/13 : ℚ), (7/13 : ℚ), (25/13 : ℚ), (-127/13 : ℚ)],
  ![(53/13 : ℚ), (-1579/13 : ℚ), (-125/13 : ℚ), (1243/13 : ℚ), (187/13 : ℚ), (175/13 : ℚ), (29/13 : ℚ), (17/13 : ℚ), (1271/13 : ℚ), (-2797/13 : ℚ), (-457/13 : ℚ), (1575/13 : ℚ), (-85/13 : ℚ), (447/13 : ℚ), (107/13 : ℚ), (-61/13 : ℚ)],
  ![(-116/13 : ℚ), (-1668/65 : ℚ), (96/13 : ℚ), (1392/65 : ℚ), (168/65 : ℚ), (32/13 : ℚ), (28/65 : ℚ), (4/13 : ℚ), (1376/65 : ℚ), (-3624/65 : ℚ), (-764/65 : ℚ), (2636/65 : ℚ), (264/65 : ℚ), (64/65 : ℚ), (-76/65 : ℚ), (124/65 : ℚ)],
  ![(2 : ℚ), (2 : ℚ), (-2 : ℚ), (-2 : ℚ), (2 : ℚ), (2 : ℚ), (-2 : ℚ), (-2 : ℚ), (-4 : ℚ), (8 : ℚ), (2 : ℚ), (-6 : ℚ), (-4 : ℚ), (8 : ℚ), (2 : ℚ), (-6 : ℚ)],
  ![(103/13 : ℚ), (1603/65 : ℚ), (-83/13 : ℚ), (-1327/65 : ℚ), (-233/65 : ℚ), (-45/13 : ℚ), (37/65 : ℚ), (9/13 : ℚ), (-1051/65 : ℚ), (3169/65 : ℚ), (569/65 : ℚ), (-2311/65 : ℚ), (61/65 : ℚ), (-519/65 : ℚ), (-119/65 : ℚ), (201/65 : ℚ)],
  ![(-33 : ℚ), (123/5 : ℚ), (3 : ℚ), (-97/5 : ℚ), (-63/5 : ℚ), (29 : ℚ), (117/5 : ℚ), (-15 : ℚ), (89/5 : ℚ), (-131/5 : ℚ), (169/5 : ℚ), (-251/5 : ℚ), (-49/5 : ℚ), (131/5 : ℚ), (31/5 : ℚ), (11/5 : ℚ)],
  ![(22 : ℚ), (-26 : ℚ), (-14 : ℚ), (18 : ℚ), (22 : ℚ), (-26 : ℚ), (-14 : ℚ), (18 : ℚ), (10 : ℚ), (-14 : ℚ), (-6 : ℚ), (10 : ℚ), (10 : ℚ), (-14 : ℚ), (-6 : ℚ), (10 : ℚ)],
  ![(13 : ℚ), (-3/5 : ℚ), (13 : ℚ), (-3/5 : ℚ), (-37/5 : ℚ), (-5 : ℚ), (-37/5 : ℚ), (-5 : ℚ), (-139/5 : ℚ), (201/5 : ℚ), (-139/5 : ℚ), (201/5 : ℚ), (-1/5 : ℚ), (-61/5 : ℚ), (-1/5 : ℚ), (-61/5 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (2 : ℚ), (-2 : ℚ), (2 : ℚ), (-2 : ℚ), (2 : ℚ), (-2 : ℚ), (2 : ℚ), (-2 : ℚ)]]
def rA : Fin 24 → Finset (Fin 4) := ![{1}, {1}, {1}, {1}, {1}, {1}, {1}, {1}, {2}, {2}, {2}, {2}, {2}, {2}, {2}, {2}, {1, 2}, {1, 2}, {1, 2}, {1, 2}, {1, 2}, {1, 2}, {1, 2}, {1, 2}]
def r1i : Fin 24 → Fin 16 := ![0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7]
def r2i : Fin 24 → Fin 16 := ![8, 9, 10, 11, 12, 13, 14, 15, 8, 9, 10, 11, 12, 13, 14, 15, 8, 9, 10, 11, 12, 13, 14, 15]
def WT : Fin 16 → Fin 24 → ℚ := ![
  ![(1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-3/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-3/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-3/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-3/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(5/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(5/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (5/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (5/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]
def W0T : Fin 16 → Fin 16 → ℚ := ![
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 4) := {1, 2, 3}

/-- The certificate data. -/
def B : GenCert Gr C0 2 11 :=
  GenCert.ofProj Gr C0 11 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b52`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 4) C0 = ancSub Gr (D2 4) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 4), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 24 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b52

namespace CertG_b54

def dirM : Fin 4 → Fin 4 → Bool := ![![false, true, true, true], ![false, false, false, false], ![false, false, false, true], ![false, false, false, false]]
def uc1 : Fin 2 → Fin 4 := ![1, 2]
def uc2 : Fin 2 → Fin 4 := ![2, 3]

def Gr : SemiMarkovianGraph (Fin 4) (Fin 2) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T1 : Fin 2 → Fin 2 → ℚ := ![![(1/10 : ℚ), (1/5 : ℚ)], ![(1/5 : ℚ), (3/5 : ℚ)]]
def T2 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(3/10 : ℚ), (1/2 : ℚ)], ![(1/2 : ℚ), (2/5 : ℚ)]], ![![(1/10 : ℚ), (3/10 : ℚ)], ![(7/10 : ℚ), (7/10 : ℚ)]]]
def T3 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(9/10 : ℚ), (3/5 : ℚ)], ![(9/10 : ℚ), (4/5 : ℚ)]], ![![(9/10 : ℚ), (1/2 : ℚ)], ![(1/10 : ℚ), (1/10 : ℚ)]]]
def g (v : Fin 4) (o : ObsAssign (D2 4)) (y : Fin 2 → Fin 2) : ℚ :=
  if v = 1 then T1 (o 0) (y 0) else if v = 2 then T2 (o 0) (y 0) (y 1) else if v = 3 then T3 (o 2) (o 0) (y 1) else (1/2 : ℚ)
def vj : Fin 14 → Fin 4 := ![1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3]
def cell (j : Fin 14) (o : ObsAssign (D2 4)) (y : Fin 2 → Fin 2) : Bool :=
  if j = 0 then decide (o 0 = 0 ∧ y 0 = 0) else if j = 1 then decide (o 0 = 0 ∧ y 0 = 1) else if j = 2 then decide (o 0 = 1 ∧ y 0 = 0) else if j = 3 then decide (o 0 = 1 ∧ y 0 = 1) else if j = 4 then decide (o 0 = 0 ∧ y 0 = 0 ∧ y 1 = 0) else if j = 5 then decide (o 0 = 0 ∧ y 0 = 0 ∧ y 1 = 1) else if j = 6 then decide (o 0 = 0 ∧ y 0 = 1 ∧ y 1 = 0) else if j = 7 then decide (o 0 = 1 ∧ y 0 = 0 ∧ y 1 = 0) else if j = 8 then decide (o 0 = 1 ∧ y 0 = 0 ∧ y 1 = 1) else if j = 9 then decide (o 0 = 1 ∧ y 0 = 1 ∧ y 1 = 0) else if j = 10 then decide (o 2 = 0 ∧ o 0 = 0 ∧ y 1 = 0) else if j = 11 then decide (o 2 = 0 ∧ o 0 = 0 ∧ y 1 = 1) else if j = 12 then decide (o 2 = 1 ∧ o 0 = 1 ∧ y 1 = 0) else decide (o 2 = 1 ∧ o 0 = 1 ∧ y 1 = 1)
def xs (i : Fin 16) : ObsAssign (D2 4) :=
  fun v => ⟨i.val / 2 ^ (3 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 14 → Fin 16 → ℚ := ![
  ![(14 : ℚ), (14 : ℚ), (23 : ℚ), (-67 : ℚ), (2 : ℚ), (2 : ℚ), (1 : ℚ), (11 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-13 : ℚ), (-13 : ℚ), (-22 : ℚ), (68 : ℚ), (-3 : ℚ), (-3 : ℚ), (-2 : ℚ), (-12 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (63/4 : ℚ), (-257/4 : ℚ), (31/4 : ℚ), (31/4 : ℚ), (9/4 : ℚ), (89/4 : ℚ), (17/4 : ℚ), (17/4 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-59/4 : ℚ), (261/4 : ℚ), (-27/4 : ℚ), (-27/4 : ℚ), (-13/4 : ℚ), (-93/4 : ℚ), (-21/4 : ℚ), (-21/4 : ℚ)],
  ![(-33 : ℚ), (-33 : ℚ), (-11 : ℚ), (89 : ℚ), (1 : ℚ), (1 : ℚ), (-7 : ℚ), (-7 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(2 : ℚ), (2 : ℚ), (3 : ℚ), (-7 : ℚ), (2 : ℚ), (2 : ℚ), (3 : ℚ), (-7 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(33 : ℚ), (33 : ℚ), (6 : ℚ), (-84 : ℚ), (-1 : ℚ), (-1 : ℚ), (2 : ℚ), (12 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-227/8 : ℚ), (1053/8 : ℚ), (-67/8 : ℚ), (-67/8 : ℚ), (67/8 : ℚ), (-653/8 : ℚ), (-53/8 : ℚ), (-53/8 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-12 : ℚ), (28 : ℚ), (-8 : ℚ), (-8 : ℚ), (-12 : ℚ), (28 : ℚ), (-8 : ℚ), (-8 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (339/8 : ℚ), (-1261/8 : ℚ), (115/8 : ℚ), (115/8 : ℚ), (45/8 : ℚ), (445/8 : ℚ), (101/8 : ℚ), (101/8 : ℚ)],
  ![(1026/13 : ℚ), (-158 : ℚ), (73 : ℚ), (-1361/13 : ℚ), (126/13 : ℚ), (646/13 : ℚ), (139/13 : ℚ), (529/13 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-886/13 : ℚ), (138 : ℚ), (-63 : ℚ), (1191/13 : ℚ), (-86/13 : ℚ), (-606/13 : ℚ), (-99/13 : ℚ), (-489/13 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (6 : ℚ), (6 : ℚ), (-96 : ℚ), (52/3 : ℚ), (6 : ℚ), (6 : ℚ), (54 : ℚ), (2/3 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-8 : ℚ), (-8 : ℚ), (118 : ℚ), (-22 : ℚ), (-8 : ℚ), (-8 : ℚ), (-62 : ℚ), (-2 : ℚ)]]
def rA : Fin 0 → Finset (Fin 4) := ![]
def r1i : Fin 0 → Fin 16 := ![]
def r2i : Fin 0 → Fin 16 := ![]
def WT : Fin 16 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 16 → Fin 16 → ℚ := ![
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 4) := {1, 2, 3}

/-- The certificate data. -/
def B : GenCert Gr C0 2 14 :=
  GenCert.ofProj Gr C0 14 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b54`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 4) C0 = ancSub Gr (D2 4) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 4), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b54

namespace CertG_b56

def dirM : Fin 3 → Fin 3 → Bool := ![![false, true, false], ![false, false, false], ![false, false, false]]
def uc1 : Fin 3 → Fin 3 := ![0, 1, 0]
def uc2 : Fin 3 → Fin 3 := ![1, 2, 2]

def Gr : SemiMarkovianGraph (Fin 3) (Fin 3) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T0 : Fin 2 → Fin 2 → ℚ := ![![(1/10 : ℚ), (1/5 : ℚ)], ![(1/5 : ℚ), (3/5 : ℚ)]]
def T1 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(3/10 : ℚ), (1/2 : ℚ)], ![(1/2 : ℚ), (2/5 : ℚ)]], ![![(1/10 : ℚ), (3/10 : ℚ)], ![(7/10 : ℚ), (7/10 : ℚ)]]]
def T2 : Fin 2 → Fin 2 → ℚ := ![![(9/10 : ℚ), (3/5 : ℚ)], ![(9/10 : ℚ), (4/5 : ℚ)]]
def g (v : Fin 3) (o : ObsAssign (D2 3)) (y : Fin 3 → Fin 2) : ℚ :=
  if v = 0 then T0 (y 0) (y 2) else if v = 1 then T1 (o 0) (y 0) (y 1) else if v = 2 then T2 (y 1) (y 2) else (1/2 : ℚ)
def vj : Fin 7 → Fin 3 := ![0, 0, 0, 0, 1, 1, 2]
def cell (j : Fin 7) (o : ObsAssign (D2 3)) (y : Fin 3 → Fin 2) : Bool :=
  if j = 0 then decide (y 0 = 0 ∧ y 2 = 0) else if j = 1 then decide (y 0 = 0 ∧ y 2 = 1) else if j = 2 then decide (y 0 = 1 ∧ y 2 = 0) else if j = 3 then decide (y 0 = 1 ∧ y 2 = 1) else if j = 4 then decide (o 0 = 0 ∧ y 0 = 0 ∧ y 1 = 0) else if j = 5 then decide (o 0 = 0 ∧ y 0 = 0 ∧ y 1 = 1) else decide (y 1 = 0 ∧ y 2 = 0)
def xs (i : Fin 8) : ObsAssign (D2 3) :=
  fun v => ⟨i.val / 2 ^ (2 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 7 → Fin 8 → ℚ := ![
  ![(234/55 : ℚ), (-306/55 : ℚ), (234/55 : ℚ), (-306/55 : ℚ), (426/55 : ℚ), (-714/55 : ℚ), (-214/55 : ℚ), (646/55 : ℚ)],
  ![(-38/11 : ℚ), (70/11 : ℚ), (-38/11 : ℚ), (70/11 : ℚ), (-50/11 : ℚ), (178/11 : ℚ), (-10/11 : ℚ), (-182/11 : ℚ)],
  ![(247/110 : ℚ), (-543/110 : ℚ), (247/110 : ℚ), (-543/110 : ℚ), (-797/110 : ℚ), (1813/110 : ℚ), (483/110 : ℚ), (-907/110 : ℚ)],
  ![(-23/22 : ℚ), (135/22 : ℚ), (-23/22 : ℚ), (135/22 : ℚ), (45/22 : ℚ), (-477/22 : ℚ), (-35/22 : ℚ), (243/22 : ℚ)],
  ![(-31121/1320 : ℚ), (125329/1320 : ℚ), (4293/440 : ℚ), (-31557/440 : ℚ), (-3303/440 : ℚ), (8647/440 : ℚ), (-2149/1320 : ℚ), (-26299/1320 : ℚ)],
  ![(16651/440 : ℚ), (-35499/440 : ℚ), (-9749/440 : ℚ), (26101/440 : ℚ), (3479/440 : ℚ), (-8471/440 : ℚ), (-281/440 : ℚ), (7769/440 : ℚ)],
  ![(2 : ℚ), (-2 : ℚ), (2 : ℚ), (-2 : ℚ), (2 : ℚ), (-2 : ℚ), (2 : ℚ), (-2 : ℚ)]]
def rA : Fin 0 → Finset (Fin 3) := ![]
def r1i : Fin 0 → Fin 8 := ![]
def r2i : Fin 0 → Fin 8 := ![]
def WT : Fin 8 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 8 → Fin 8 → ℚ := ![
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 3) := {0, 1, 2}

/-- The certificate data. -/
def B : GenCert Gr C0 2 7 :=
  GenCert.ofProj Gr C0 7 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b56`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 3) C0 = ancSub Gr (D2 3) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 3), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b56

namespace CertG_b59

def dirM : Fin 4 → Fin 4 → Bool := ![![false, false, false, true], ![false, false, true, false], ![false, false, false, false], ![false, false, false, false]]
def uc1 : Fin 2 → Fin 4 := ![1, 1]
def uc2 : Fin 2 → Fin 4 := ![2, 3]

def Gr : SemiMarkovianGraph (Fin 4) (Fin 2) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T1 : Fin 3 → Fin 3 → ℚ := ![![(1/10 : ℚ), (1/5 : ℚ), (1/5 : ℚ)], ![(3/5 : ℚ), (3/10 : ℚ), (1/2 : ℚ)], ![(1/2 : ℚ), (2/5 : ℚ), (1/10 : ℚ)]]
def T2 : Fin 2 → Fin 3 → ℚ := ![![(3/10 : ℚ), (7/10 : ℚ), (7/10 : ℚ)], ![(9/10 : ℚ), (3/5 : ℚ), (9/10 : ℚ)]]
def T3 : Fin 2 → Fin 3 → ℚ := ![![(4/5 : ℚ), (9/10 : ℚ), (1/2 : ℚ)], ![(1/10 : ℚ), (1/10 : ℚ), (3/5 : ℚ)]]
def g (v : Fin 4) (o : ObsAssign (D2 4)) (y : Fin 2 → Fin 3) : ℚ :=
  if v = 1 then T1 (y 0) (y 1) else if v = 2 then T2 (o 1) (y 0) else if v = 3 then T3 (o 0) (y 1) else (1/2 : ℚ)
def vj : Fin 11 → Fin 4 := ![1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3]
def cell (j : Fin 11) (o : ObsAssign (D2 4)) (y : Fin 2 → Fin 3) : Bool :=
  if j = 0 then decide (y 0 = 0 ∧ y 1 = 0) else if j = 1 then decide (y 0 = 0 ∧ y 1 = 1) else if j = 2 then decide (y 0 = 0 ∧ y 1 = 2) else if j = 3 then decide (y 0 = 1 ∧ y 1 = 0) else if j = 4 then decide (y 0 = 1 ∧ y 1 = 1) else if j = 5 then decide (y 0 = 1 ∧ y 1 = 2) else if j = 6 then decide (y 0 = 2 ∧ y 1 = 0) else if j = 7 then decide (y 0 = 2 ∧ y 1 = 1) else if j = 8 then decide (y 0 = 2 ∧ y 1 = 2) else if j = 9 then decide (o 0 = 0 ∧ y 1 = 0) else decide (o 0 = 1 ∧ y 1 = 0)
def xs (i : Fin 16) : ObsAssign (D2 4) :=
  fun v => ⟨i.val / 2 ^ (3 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 11 → Fin 16 → ℚ := ![
  ![(633/20 : ℚ), (-777/20 : ℚ), (-1437/20 : ℚ), (1653/20 : ℚ), (3/5 : ℚ), (-12/5 : ℚ), (3/5 : ℚ), (-12/5 : ℚ), (123/5 : ℚ), (-159/5 : ℚ), (-282/5 : ℚ), (336/5 : ℚ), (3/10 : ℚ), (-21/10 : ℚ), (3/10 : ℚ), (-21/10 : ℚ)],
  ![(-651/20 : ℚ), (759/20 : ℚ), (366/5 : ℚ), (-813/10 : ℚ), (-33/40 : ℚ), (87/40 : ℚ), (-33/40 : ℚ), (87/40 : ℚ), (-369/20 : ℚ), (477/20 : ℚ), (423/10 : ℚ), (-252/5 : ℚ), (-9/40 : ℚ), (63/40 : ℚ), (-9/40 : ℚ), (63/40 : ℚ)],
  ![(-18/5 : ℚ), (-18/5 : ℚ), (27/5 : ℚ), (27/5 : ℚ), (-9/10 : ℚ), (-9/10 : ℚ), (-9/10 : ℚ), (-9/10 : ℚ), (-213/20 : ℚ), (69/20 : ℚ), (417/20 : ℚ), (-201/20 : ℚ), (-6/5 : ℚ), (-3/5 : ℚ), (-6/5 : ℚ), (-3/5 : ℚ)],
  ![(-18/5 : ℚ), (42/5 : ℚ), (-18/5 : ℚ), (42/5 : ℚ), (-87/5 : ℚ), (123/5 : ℚ), (603/5 : ℚ), (-687/5 : ℚ), (-12/5 : ℚ), (36/5 : ℚ), (-12/5 : ℚ), (36/5 : ℚ), (-66/5 : ℚ), (102/5 : ℚ), (474/5 : ℚ), (-558/5 : ℚ)],
  ![(21/5 : ℚ), (-39/5 : ℚ), (21/5 : ℚ), (-39/5 : ℚ), (183/10 : ℚ), (-237/10 : ℚ), (-1227/10 : ℚ), (1353/10 : ℚ), (9/5 : ℚ), (-27/5 : ℚ), (9/5 : ℚ), (-27/5 : ℚ), (99/10 : ℚ), (-153/10 : ℚ), (-711/10 : ℚ), (837/10 : ℚ)],
  ![(12/5 : ℚ), (12/5 : ℚ), (12/5 : ℚ), (12/5 : ℚ), (18/5 : ℚ), (18/5 : ℚ), (-42/5 : ℚ), (-42/5 : ℚ), (18/5 : ℚ), (6/5 : ℚ), (18/5 : ℚ), (6/5 : ℚ), (39/5 : ℚ), (-3/5 : ℚ), (-171/5 : ℚ), (87/5 : ℚ)],
  ![(-213/4 : ℚ), (237/4 : ℚ), (201/4 : ℚ), (-249/4 : ℚ), (33 : ℚ), (-42 : ℚ), (-105 : ℚ), (120 : ℚ), (-42 : ℚ), (48 : ℚ), (39 : ℚ), (-51 : ℚ), (51/2 : ℚ), (-69/2 : ℚ), (-165/2 : ℚ), (195/2 : ℚ)],
  ![(54 : ℚ), (-117/2 : ℚ), (-207/4 : ℚ), (243/4 : ℚ), (-273/8 : ℚ), (327/8 : ℚ), (855/8 : ℚ), (-945/8 : ℚ), (63/2 : ℚ), (-36 : ℚ), (-117/4 : ℚ), (153/4 : ℚ), (-153/8 : ℚ), (207/8 : ℚ), (495/8 : ℚ), (-585/8 : ℚ)],
  ![(3 : ℚ), (3 : ℚ), (-6 : ℚ), (-6 : ℚ), (-9/2 : ℚ), (-9/2 : ℚ), (15/2 : ℚ), (15/2 : ℚ), (57/4 : ℚ), (-33/4 : ℚ), (-69/4 : ℚ), (21/4 : ℚ), (-12 : ℚ), (3 : ℚ), (30 : ℚ), (-15 : ℚ)],
  ![(3/2 : ℚ), (-3/2 : ℚ), (3/2 : ℚ), (-3/2 : ℚ), (3/2 : ℚ), (-3/2 : ℚ), (3/2 : ℚ), (-3/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (3/2 : ℚ), (-3/2 : ℚ), (3/2 : ℚ), (-3/2 : ℚ), (3/2 : ℚ), (-3/2 : ℚ), (3/2 : ℚ), (-3/2 : ℚ)]]
def rA : Fin 16 → Finset (Fin 4) := ![{1}, {1}, {1}, {1}, {1}, {1}, {1}, {1}, {1, 2}, {1, 2}, {1, 2}, {1, 2}, {1, 2}, {1, 2}, {1, 2}, {1, 2}]
def r1i : Fin 16 → Fin 16 := ![0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7]
def r2i : Fin 16 → Fin 16 := ![8, 9, 10, 11, 12, 13, 14, 15, 8, 9, 10, 11, 12, 13, 14, 15]
def WT : Fin 16 → Fin 16 → ℚ := ![
  ![(1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-3/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-3/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-3/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-3/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(5/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(5/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (5/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (5/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]
def W0T : Fin 16 → Fin 16 → ℚ := ![
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 4) := {1, 2, 3}

/-- The certificate data. -/
def B : GenCert Gr C0 3 11 :=
  GenCert.ofProj Gr C0 11 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b59`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 4) C0 = ancSub Gr (D2 4) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 4), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 16 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b59

namespace CertG_b60

def dirM : Fin 4 → Fin 4 → Bool := ![![false, true, false, false], ![false, false, true, false], ![false, false, false, false], ![false, false, false, false]]
def uc1 : Fin 3 → Fin 4 := ![0, 0, 0]
def uc2 : Fin 3 → Fin 4 := ![1, 2, 3]

def Gr : SemiMarkovianGraph (Fin 4) (Fin 3) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T0 : Fin 3 → Fin 3 → Fin 3 → ℚ := ![![![(1/10 : ℚ), (1/5 : ℚ), (1/5 : ℚ)], ![(3/5 : ℚ), (3/10 : ℚ), (1/2 : ℚ)], ![(1/2 : ℚ), (2/5 : ℚ), (1/10 : ℚ)]], ![![(3/10 : ℚ), (7/10 : ℚ), (7/10 : ℚ)], ![(9/10 : ℚ), (3/5 : ℚ), (9/10 : ℚ)], ![(4/5 : ℚ), (9/10 : ℚ), (1/2 : ℚ)]], ![![(1/10 : ℚ), (1/10 : ℚ), (3/5 : ℚ)], ![(4/5 : ℚ), (3/5 : ℚ), (7/10 : ℚ)], ![(7/10 : ℚ), (9/10 : ℚ), (3/10 : ℚ)]]]
def T1 : Fin 2 → Fin 3 → ℚ := ![![(9/10 : ℚ), (3/10 : ℚ), (2/5 : ℚ)], ![(2/5 : ℚ), (1/10 : ℚ), (3/10 : ℚ)]]
def T2 : Fin 2 → Fin 3 → ℚ := ![![(3/5 : ℚ), (3/10 : ℚ), (3/10 : ℚ)], ![(9/10 : ℚ), (9/10 : ℚ), (3/5 : ℚ)]]
def T3 : Fin 3 → ℚ := ![(9/10 : ℚ), (9/10 : ℚ), (3/10 : ℚ)]
def g (v : Fin 4) (o : ObsAssign (D2 4)) (y : Fin 3 → Fin 3) : ℚ :=
  if v = 0 then T0 (y 0) (y 1) (y 2) else if v = 1 then T1 (o 0) (y 0) else if v = 2 then T2 (o 1) (y 1) else if v = 3 then T3 (y 2) else (1/2 : ℚ)
def vj : Fin 15 → Fin 4 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
def cell (j : Fin 15) (o : ObsAssign (D2 4)) (y : Fin 3 → Fin 3) : Bool :=
  if j = 0 then decide (y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0) else if j = 1 then decide (y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 2) else if j = 2 then decide (y 0 = 0 ∧ y 1 = 1 ∧ y 2 = 0) else if j = 3 then decide (y 0 = 0 ∧ y 1 = 1 ∧ y 2 = 2) else if j = 4 then decide (y 0 = 0 ∧ y 1 = 2 ∧ y 2 = 0) else if j = 5 then decide (y 0 = 0 ∧ y 1 = 2 ∧ y 2 = 2) else if j = 6 then decide (y 0 = 1 ∧ y 1 = 0 ∧ y 2 = 0) else if j = 7 then decide (y 0 = 1 ∧ y 1 = 0 ∧ y 2 = 2) else if j = 8 then decide (y 0 = 1 ∧ y 1 = 1 ∧ y 2 = 0) else if j = 9 then decide (y 0 = 1 ∧ y 1 = 1 ∧ y 2 = 2) else if j = 10 then decide (y 0 = 1 ∧ y 1 = 2 ∧ y 2 = 0) else if j = 11 then decide (y 0 = 1 ∧ y 1 = 2 ∧ y 2 = 2) else if j = 12 then decide (y 0 = 2 ∧ y 1 = 0 ∧ y 2 = 0) else if j = 13 then decide (y 0 = 2 ∧ y 1 = 0 ∧ y 2 = 2) else decide (y 2 = 0)
def xs (i : Fin 16) : ObsAssign (D2 4) :=
  fun v => ⟨i.val / 2 ^ (3 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 15 → Fin 16 → ℚ := ![
  ![(-859/6 : ℚ), (379/6 : ℚ), (1241/6 : ℚ), (-521/6 : ℚ), (-439/6 : ℚ), (199/6 : ℚ), (-439/6 : ℚ), (199/6 : ℚ), (-1322/3 : ℚ), (572/3 : ℚ), (1828/3 : ℚ), (-778/3 : ℚ), (-167/3 : ℚ), (77/3 : ℚ), (-167/3 : ℚ), (77/3 : ℚ)],
  ![(139/6 : ℚ), (-1099/6 : ℚ), (-161/6 : ℚ), (1601/6 : ℚ), (79/6 : ℚ), (-559/6 : ℚ), (79/6 : ℚ), (-559/6 : ℚ), (197/3 : ℚ), (-1697/3 : ℚ), (-253/3 : ℚ), (2353/3 : ℚ), (32/3 : ℚ), (-212/3 : ℚ), (32/3 : ℚ), (-212/3 : ℚ)],
  ![(3427/22 : ℚ), (-1867/22 : ℚ), (-4273/22 : ℚ), (1433/22 : ℚ), (-283/22 : ℚ), (-277/22 : ℚ), (547/2 : ℚ), (-2977/22 : ℚ), (9587/22 : ℚ), (-4507/22 : ℚ), (-13513/22 : ℚ), (5393/22 : ℚ), (-13/2 : ℚ), (-337/22 : ℚ), (4757/22 : ℚ), (-2437/22 : ℚ)],
  ![(-1087/22 : ℚ), (4207/22 : ℚ), (13/22 : ℚ), (-5693/22 : ℚ), (-557/22 : ℚ), (-563/22 : ℚ), (-1457/22 : ℚ), (7537/22 : ℚ), (-1967/22 : ℚ), (12127/22 : ℚ), (1333/22 : ℚ), (-17573/22 : ℚ), (-577/22 : ℚ), (-383/22 : ℚ), (-1277/22 : ℚ), (5917/22 : ℚ)],
  ![(555/22 : ℚ), (85/22 : ℚ), (555/22 : ℚ), (85/22 : ℚ), (1185/22 : ℚ), (-185/22 : ℚ), (-465/2 : ℚ), (2515/22 : ℚ), (555/22 : ℚ), (85/22 : ℚ), (555/22 : ℚ), (85/22 : ℚ), (95/2 : ℚ), (-125/22 : ℚ), (-3855/22 : ℚ), (1975/22 : ℚ)],
  ![(405/22 : ℚ), (875/22 : ℚ), (405/22 : ℚ), (875/22 : ℚ), (315/22 : ℚ), (1685/22 : ℚ), (1215/22 : ℚ), (-6415/22 : ℚ), (405/22 : ℚ), (875/22 : ℚ), (405/22 : ℚ), (875/22 : ℚ), (335/22 : ℚ), (1505/22 : ℚ), (1035/22 : ℚ), (-4795/22 : ℚ)],
  ![(2153/3 : ℚ), (-995/3 : ℚ), (-2047/3 : ℚ), (805/3 : ℚ), (368/3 : ℚ), (-230/3 : ℚ), (368/3 : ℚ), (-230/3 : ℚ), (9115/6 : ℚ), (-4051/6 : ℚ), (-9785/6 : ℚ), (4049/6 : ℚ), (505/6 : ℚ), (-361/6 : ℚ), (505/6 : ℚ), (-361/6 : ℚ)],
  ![(-416/3 : ℚ), (2732/3 : ℚ), (184/3 : ℚ), (-2668/3 : ℚ), (-161/3 : ℚ), (437/3 : ℚ), (-161/3 : ℚ), (437/3 : ℚ), (-1519/6 : ℚ), (11647/6 : ℚ), (1181/6 : ℚ), (-12653/6 : ℚ), (-289/6 : ℚ), (577/6 : ℚ), (-289/6 : ℚ), (577/6 : ℚ)],
  ![(-30423/44 : ℚ), (14043/44 : ℚ), (31177/44 : ℚ), (-12357/44 : ℚ), (-4943/44 : ℚ), (3123/44 : ℚ), (-1213/4 : ℚ), (6723/44 : ℚ), (-61223/44 : ℚ), (27243/44 : ℚ), (77377/44 : ℚ), (-32157/44 : ℚ), (-513/4 : ℚ), (3423/44 : ℚ), (-7043/44 : ℚ), (4023/44 : ℚ)],
  ![(5853/44 : ℚ), (-38613/44 : ℚ), (-2947/44 : ℚ), (40587/44 : ℚ), (2213/44 : ℚ), (-5853/44 : ℚ), (3413/44 : ℚ), (-16653/44 : ℚ), (10253/44 : ℚ), (-78213/44 : ℚ), (-9547/44 : ℚ), (99987/44 : ℚ), (2313/44 : ℚ), (-6753/44 : ℚ), (2513/44 : ℚ), (-8553/44 : ℚ)],
  ![(-509/44 : ℚ), (-51/44 : ℚ), (-509/44 : ℚ), (-51/44 : ℚ), (-1349/44 : ℚ), (309/44 : ℚ), (641/4 : ℚ), (-3291/44 : ℚ), (-509/44 : ℚ), (-51/44 : ℚ), (-509/44 : ℚ), (-51/44 : ℚ), (-59/4 : ℚ), (9/44 : ℚ), (751/44 : ℚ), (-591/44 : ℚ)],
  ![(-331/44 : ℚ), (-789/44 : ℚ), (-331/44 : ℚ), (-789/44 : ℚ), (-211/44 : ℚ), (-1869/44 : ℚ), (-1411/44 : ℚ), (8931/44 : ℚ), (-331/44 : ℚ), (-789/44 : ℚ), (-331/44 : ℚ), (-789/44 : ℚ), (-311/44 : ℚ), (-969/44 : ℚ), (-511/44 : ℚ), (831/44 : ℚ)],
  ![(-75/2 : ℚ), (51/2 : ℚ), (-75/2 : ℚ), (51/2 : ℚ), (135/2 : ℚ), (-39/2 : ℚ), (135/2 : ℚ), (-39/2 : ℚ), (-153 : ℚ), (75 : ℚ), (-153 : ℚ), (75 : ℚ), (57 : ℚ), (-15 : ℚ), (57 : ℚ), (-15 : ℚ)],
  ![(39/2 : ℚ), (-87/2 : ℚ), (39/2 : ℚ), (-87/2 : ℚ), (9/2 : ℚ), (183/2 : ℚ), (9/2 : ℚ), (183/2 : ℚ), (36 : ℚ), (-192 : ℚ), (36 : ℚ), (-192 : ℚ), (6 : ℚ), (78 : ℚ), (6 : ℚ), (78 : ℚ)],
  ![(3/2 : ℚ), (-3/2 : ℚ), (3/2 : ℚ), (-3/2 : ℚ), (3/2 : ℚ), (-3/2 : ℚ), (3/2 : ℚ), (-3/2 : ℚ), (3/2 : ℚ), (-3/2 : ℚ), (3/2 : ℚ), (-3/2 : ℚ), (3/2 : ℚ), (-3/2 : ℚ), (3/2 : ℚ), (-3/2 : ℚ)]]
def rA : Fin 0 → Finset (Fin 4) := ![]
def r1i : Fin 0 → Fin 16 := ![]
def r2i : Fin 0 → Fin 16 := ![]
def WT : Fin 16 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 16 → Fin 16 → ℚ := ![
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 4) := {0, 1, 2, 3}

/-- The certificate data. -/
def B : GenCert Gr C0 3 15 :=
  GenCert.ofProj Gr C0 15 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b60`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 4) C0 = ancSub Gr (D2 4) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 4), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b60

namespace CertG_b64

def dirM : Fin 4 → Fin 4 → Bool := ![![false, false, true, true], ![false, false, false, true], ![false, false, false, true], ![false, false, false, false]]
def uc1 : Fin 3 → Fin 4 := ![0, 1, 1]
def uc2 : Fin 3 → Fin 4 := ![1, 2, 3]

def Gr : SemiMarkovianGraph (Fin 4) (Fin 3) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T0 : Fin 2 → ℚ := ![(1/10 : ℚ), (1/5 : ℚ)]
def T1 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(1/5 : ℚ), (3/5 : ℚ)], ![(3/10 : ℚ), (1/2 : ℚ)]], ![![(1/2 : ℚ), (2/5 : ℚ)], ![(1/10 : ℚ), (3/10 : ℚ)]]]
def T2 : Fin 2 → Fin 2 → ℚ := ![![(7/10 : ℚ), (7/10 : ℚ)], ![(9/10 : ℚ), (3/5 : ℚ)]]
def T3 : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![![(9/10 : ℚ), (4/5 : ℚ)], ![(9/10 : ℚ), (1/2 : ℚ)]], ![![(1/10 : ℚ), (1/10 : ℚ)], ![(3/5 : ℚ), (4/5 : ℚ)]]], ![![![(3/5 : ℚ), (7/10 : ℚ)], ![(7/10 : ℚ), (9/10 : ℚ)]], ![![(3/10 : ℚ), (9/10 : ℚ)], ![(3/10 : ℚ), (2/5 : ℚ)]]]]
def g (v : Fin 4) (o : ObsAssign (D2 4)) (y : Fin 3 → Fin 2) : ℚ :=
  if v = 0 then T0 (y 0) else if v = 1 then T1 (y 0) (y 1) (y 2) else if v = 2 then T2 (o 0) (y 1) else if v = 3 then T3 (o 0) (o 1) (o 2) (y 2) else (1/2 : ℚ)
def vj : Fin 15 → Fin 4 := ![0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3]
def cell (j : Fin 15) (o : ObsAssign (D2 4)) (y : Fin 3 → Fin 2) : Bool :=
  if j = 0 then decide (y 0 = 0) else if j = 1 then decide (y 0 = 1) else if j = 2 then decide (y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0) else if j = 3 then decide (y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 1) else if j = 4 then decide (y 0 = 0 ∧ y 1 = 1 ∧ y 2 = 0) else if j = 5 then decide (y 0 = 0 ∧ y 1 = 1 ∧ y 2 = 1) else if j = 6 then decide (y 0 = 1 ∧ y 1 = 0 ∧ y 2 = 0) else if j = 7 then decide (o 0 = 0 ∧ y 1 = 0) else if j = 8 then decide (o 0 = 0 ∧ y 1 = 1) else if j = 9 then decide (o 0 = 1 ∧ y 1 = 0) else if j = 10 then decide (o 0 = 0 ∧ o 1 = 0 ∧ o 2 = 0 ∧ y 2 = 0) else if j = 11 then decide (o 0 = 0 ∧ o 1 = 0 ∧ o 2 = 1 ∧ y 2 = 0) else if j = 12 then decide (o 0 = 0 ∧ o 1 = 1 ∧ o 2 = 0 ∧ y 2 = 0) else if j = 13 then decide (o 0 = 1 ∧ o 1 = 0 ∧ o 2 = 0 ∧ y 2 = 0) else decide (o 0 = 1 ∧ o 1 = 0 ∧ o 2 = 1 ∧ y 2 = 0)
def xs (i : Fin 16) : ObsAssign (D2 4) :=
  fun v => ⟨i.val / 2 ^ (3 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 15 → Fin 16 → ℚ := ![
  ![(-1291/300 : ℚ), (-1291/300 : ℚ), (449/300 : ℚ), (449/300 : ℚ), (-2911/300 : ℚ), (-2911/300 : ℚ), (-31771/300 : ℚ), (58229/300 : ℚ), (-2719/300 : ℚ), (-2719/300 : ℚ), (-2719/300 : ℚ), (-2719/300 : ℚ), (-673/100 : ℚ), (-3019/300 : ℚ), (1481/300 : ℚ), (-4519/300 : ℚ)],
  ![(1591/300 : ℚ), (1591/300 : ℚ), (-149/300 : ℚ), (-149/300 : ℚ), (3211/300 : ℚ), (3211/300 : ℚ), (32071/300 : ℚ), (-57929/300 : ℚ), (2419/300 : ℚ), (2419/300 : ℚ), (2419/300 : ℚ), (2419/300 : ℚ), (573/100 : ℚ), (2719/300 : ℚ), (-1781/300 : ℚ), (4219/300 : ℚ)],
  ![(-6112361/137700 : ℚ), (-6112361/137700 : ℚ), (-4248821/137700 : ℚ), (-4248821/137700 : ℚ), (965419/137700 : ℚ), (965419/137700 : ℚ), (-29943641/137700 : ℚ), (66446359/137700 : ℚ), (-543149/137700 : ℚ), (-543149/137700 : ℚ), (-1887149/137700 : ℚ), (-1887149/137700 : ℚ), (-166883/45900 : ℚ), (-4291649/137700 : ℚ), (-13056149/137700 : ℚ), (4997851/137700 : ℚ)],
  ![(-320741/68850 : ℚ), (-320741/68850 : ℚ), (-232001/68850 : ℚ), (-232001/68850 : ℚ), (-403361/68850 : ℚ), (-403361/68850 : ℚ), (-1875221/68850 : ℚ), (2714779/68850 : ℚ), (-175769/68850 : ℚ), (-175769/68850 : ℚ), (-679769/68850 : ℚ), (-679769/68850 : ℚ), (-40447/2550 : ℚ), (216931/68850 : ℚ), (8102431/68850 : ℚ), (-4443569/68850 : ℚ)],
  ![(-465191/68850 : ℚ), (-465191/68850 : ℚ), (-376451/68850 : ℚ), (-376451/68850 : ℚ), (-547811/68850 : ℚ), (-547811/68850 : ℚ), (-2019671/68850 : ℚ), (2570329/68850 : ℚ), (-568319/68850 : ℚ), (-568319/68850 : ℚ), (103681/68850 : ℚ), (103681/68850 : ℚ), (-188873/22950 : ℚ), (-277619/68850 : ℚ), (11333881/68850 : ℚ), (-7332119/68850 : ℚ)],
  ![(268109/68850 : ℚ), (268109/68850 : ℚ), (356849/68850 : ℚ), (356849/68850 : ℚ), (185489/68850 : ℚ), (185489/68850 : ℚ), (-1286371/68850 : ℚ), (3303629/68850 : ℚ), (176381/68850 : ℚ), (176381/68850 : ℚ), (680381/68850 : ℚ), (680381/68850 : ℚ), (50009/7650 : ℚ), (59081/68850 : ℚ), (-11957419/68850 : ℚ), (6096581/68850 : ℚ)],
  ![(5591/100 : ℚ), (5591/100 : ℚ), (3851/100 : ℚ), (3851/100 : ℚ), (11/100 : ℚ), (11/100 : ℚ), (28871/100 : ℚ), (-61129/100 : ℚ), (1619/100 : ℚ), (1619/100 : ℚ), (1619/100 : ℚ), (1619/100 : ℚ), (1719/100 : ℚ), (2719/100 : ℚ), (-1781/100 : ℚ), (4219/100 : ℚ)],
  ![(292/15 : ℚ), (292/15 : ℚ), (-196/5 : ℚ), (-196/5 : ℚ), (-68/15 : ℚ), (-68/15 : ℚ), (84/5 : ℚ), (84/5 : ℚ), (28/15 : ℚ), (28/15 : ℚ), (28/15 : ℚ), (28/15 : ℚ), (28/15 : ℚ), (28/15 : ℚ), (28/15 : ℚ), (28/15 : ℚ)],
  ![(-212/15 : ℚ), (-212/15 : ℚ), (156/5 : ℚ), (156/5 : ℚ), (148/15 : ℚ), (148/15 : ℚ), (-124/5 : ℚ), (-124/5 : ℚ), (-8/15 : ℚ), (-8/15 : ℚ), (-8/15 : ℚ), (-8/15 : ℚ), (-8/15 : ℚ), (-8/15 : ℚ), (-8/15 : ℚ), (-8/15 : ℚ)],
  ![(5/17 : ℚ), (5/17 : ℚ), (5/17 : ℚ), (5/17 : ℚ), (5/17 : ℚ), (5/17 : ℚ), (5/17 : ℚ), (5/17 : ℚ), (15/17 : ℚ), (15/17 : ℚ), (-25/17 : ℚ), (-25/17 : ℚ), (15/17 : ℚ), (15/17 : ℚ), (-25/17 : ℚ), (-25/17 : ℚ)],
  ![(11162/1071 : ℚ), (-60838/1071 : ℚ), (298/119 : ℚ), (298/119 : ℚ), (106/63 : ℚ), (106/63 : ℚ), (-8626/357 : ℚ), (6458/119 : ℚ), (1058/1071 : ℚ), (1058/1071 : ℚ), (1058/1071 : ℚ), (1058/1071 : ℚ), (1058/1071 : ℚ), (1058/1071 : ℚ), (1058/1071 : ℚ), (1058/1071 : ℚ)],
  ![(-200/51 : ℚ), (-200/51 : ℚ), (2200/51 : ℚ), (-5800/51 : ℚ), (-200/51 : ℚ), (-200/51 : ℚ), (-5000/51 : ℚ), (11000/51 : ℚ), (-200/51 : ℚ), (-200/51 : ℚ), (-200/51 : ℚ), (-200/51 : ℚ), (-200/51 : ℚ), (-200/51 : ℚ), (-200/51 : ℚ), (-200/51 : ℚ)],
  ![(-400/301 : ℚ), (-400/301 : ℚ), (-400/301 : ℚ), (-400/301 : ℚ), (6800/301 : ℚ), (-1200/301 : ℚ), (-400/301 : ℚ), (-400/301 : ℚ), (-400/301 : ℚ), (-400/301 : ℚ), (-400/301 : ℚ), (-400/301 : ℚ), (-400/301 : ℚ), (-400/301 : ℚ), (-400/301 : ℚ), (-400/301 : ℚ)],
  ![(125/549 : ℚ), (125/549 : ℚ), (125/549 : ℚ), (125/549 : ℚ), (125/549 : ℚ), (125/549 : ℚ), (125/549 : ℚ), (125/549 : ℚ), (2225/549 : ℚ), (-3775/549 : ℚ), (125/549 : ℚ), (125/549 : ℚ), (175/183 : ℚ), (-475/549 : ℚ), (125/549 : ℚ), (125/549 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (800/99 : ℚ), (-3200/99 : ℚ), (0 : ℚ), (0 : ℚ), (5200/99 : ℚ), (-2800/99 : ℚ)]]
def rA : Fin 0 → Finset (Fin 4) := ![]
def r1i : Fin 0 → Fin 16 := ![]
def r2i : Fin 0 → Fin 16 := ![]
def WT : Fin 16 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 16 → Fin 16 → ℚ := ![
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 4) := {0, 1, 2, 3}

/-- The certificate data. -/
def B : GenCert Gr C0 2 15 :=
  GenCert.ofProj Gr C0 15 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b64`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 4) C0 = ancSub Gr (D2 4) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 4), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b64

namespace CertG_b66

def dirM : Fin 4 → Fin 4 → Bool := ![![false, true, false, true], ![false, false, false, false], ![false, false, false, true], ![false, false, false, false]]
def uc1 : Fin 2 → Fin 4 := ![1, 2]
def uc2 : Fin 2 → Fin 4 := ![2, 3]

def Gr : SemiMarkovianGraph (Fin 4) (Fin 2) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T1 : Fin 2 → Fin 2 → ℚ := ![![(1/10 : ℚ), (1/5 : ℚ)], ![(1/5 : ℚ), (3/5 : ℚ)]]
def T2 : Fin 2 → Fin 2 → ℚ := ![![(3/10 : ℚ), (1/2 : ℚ)], ![(1/2 : ℚ), (2/5 : ℚ)]]
def T3 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(1/10 : ℚ), (3/10 : ℚ)], ![(7/10 : ℚ), (7/10 : ℚ)]], ![![(9/10 : ℚ), (3/5 : ℚ)], ![(9/10 : ℚ), (4/5 : ℚ)]]]
def g (v : Fin 4) (o : ObsAssign (D2 4)) (y : Fin 2 → Fin 2) : ℚ :=
  if v = 1 then T1 (o 0) (y 0) else if v = 2 then T2 (y 0) (y 1) else if v = 3 then T3 (o 2) (o 0) (y 1) else (1/2 : ℚ)
def vj : Fin 13 → Fin 4 := ![1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3]
def cell (j : Fin 13) (o : ObsAssign (D2 4)) (y : Fin 2 → Fin 2) : Bool :=
  if j = 0 then decide (o 0 = 0 ∧ y 0 = 0) else if j = 1 then decide (o 0 = 0 ∧ y 0 = 1) else if j = 2 then decide (o 0 = 1 ∧ y 0 = 0) else if j = 3 then decide (o 0 = 1 ∧ y 0 = 1) else if j = 4 then decide (y 0 = 0 ∧ y 1 = 0) else if j = 5 then decide (y 0 = 0 ∧ y 1 = 1) else if j = 6 then decide (y 0 = 1 ∧ y 1 = 0) else if j = 7 then decide (o 2 = 0 ∧ o 0 = 0 ∧ y 1 = 0) else if j = 8 then decide (o 2 = 0 ∧ o 0 = 0 ∧ y 1 = 1) else if j = 9 then decide (o 2 = 0 ∧ o 0 = 1 ∧ y 1 = 0) else if j = 10 then decide (o 2 = 0 ∧ o 0 = 1 ∧ y 1 = 1) else if j = 11 then decide (o 2 = 1 ∧ o 0 = 0 ∧ y 1 = 0) else decide (o 2 = 1 ∧ o 0 = 0 ∧ y 1 = 1)
def xs (i : Fin 16) : ObsAssign (D2 4) :=
  fun v => ⟨i.val / 2 ^ (3 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 13 → Fin 16 → ℚ := ![
  ![(-45/4 : ℚ), (-45/4 : ℚ), (37/4 : ℚ), (37/4 : ℚ), (43/4 : ℚ), (43/4 : ℚ), (-35/4 : ℚ), (-35/4 : ℚ), (4 : ℚ), (4 : ℚ), (39/2 : ℚ), (-121/2 : ℚ), (-9/2 : ℚ), (-9/2 : ℚ), (11 : ℚ), (31 : ℚ)],
  ![(49/4 : ℚ), (49/4 : ℚ), (-33/4 : ℚ), (-33/4 : ℚ), (-47/4 : ℚ), (-47/4 : ℚ), (31/4 : ℚ), (31/4 : ℚ), (-4 : ℚ), (-4 : ℚ), (-39/2 : ℚ), (121/2 : ℚ), (9/2 : ℚ), (9/2 : ℚ), (-11 : ℚ), (-31 : ℚ)],
  ![(12 : ℚ), (12 : ℚ), (-12 : ℚ), (-12 : ℚ), (12 : ℚ), (12 : ℚ), (-12 : ℚ), (-12 : ℚ), (18 : ℚ), (18 : ℚ), (74 : ℚ), (-246 : ℚ), (6 : ℚ), (6 : ℚ), (22 : ℚ), (102 : ℚ)],
  ![(-12 : ℚ), (-12 : ℚ), (12 : ℚ), (12 : ℚ), (-12 : ℚ), (-12 : ℚ), (12 : ℚ), (12 : ℚ), (-17 : ℚ), (-17 : ℚ), (-73 : ℚ), (247 : ℚ), (-7 : ℚ), (-7 : ℚ), (-23 : ℚ), (-103 : ℚ)],
  ![(-27/4 : ℚ), (-27/4 : ℚ), (27/4 : ℚ), (27/4 : ℚ), (-27/4 : ℚ), (-27/4 : ℚ), (27/4 : ℚ), (27/4 : ℚ), (-11 : ℚ), (-11 : ℚ), (-65/2 : ℚ), (175/2 : ℚ), (-5/2 : ℚ), (-5/2 : ℚ), (-24 : ℚ), (-4 : ℚ)],
  ![(4 : ℚ), (4 : ℚ), (-4 : ℚ), (-4 : ℚ), (4 : ℚ), (4 : ℚ), (-4 : ℚ), (-4 : ℚ), (4 : ℚ), (4 : ℚ), (16 : ℚ), (-24 : ℚ), (4 : ℚ), (4 : ℚ), (16 : ℚ), (-24 : ℚ)],
  ![(15/4 : ℚ), (15/4 : ℚ), (-15/4 : ℚ), (-15/4 : ℚ), (15/4 : ℚ), (15/4 : ℚ), (-15/4 : ℚ), (-15/4 : ℚ), (8 : ℚ), (8 : ℚ), (31/2 : ℚ), (-129/2 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ), (7 : ℚ), (27 : ℚ)],
  ![(5101/26 : ℚ), (-1059/26 : ℚ), (-797/26 : ℚ), (-797/26 : ℚ), (-1883/26 : ℚ), (-843/26 : ℚ), (139/26 : ℚ), (139/26 : ℚ), (88/13 : ℚ), (88/13 : ℚ), (-27 : ℚ), (769/13 : ℚ), (241/13 : ℚ), (241/13 : ℚ), (-198/13 : ℚ), (-878/13 : ℚ)],
  ![(-2244/13 : ℚ), (436/13 : ℚ), (360/13 : ℚ), (360/13 : ℚ), (860/13 : ℚ), (340/13 : ℚ), (-56/13 : ℚ), (-56/13 : ℚ), (-84/13 : ℚ), (-84/13 : ℚ), (20 : ℚ), (-620/13 : ℚ), (-220/13 : ℚ), (-220/13 : ℚ), (124/13 : ℚ), (844/13 : ℚ)],
  ![(-11/26 : ℚ), (-11/26 : ℚ), (11/26 : ℚ), (11/26 : ℚ), (-11/26 : ℚ), (-11/26 : ℚ), (11/26 : ℚ), (11/26 : ℚ), (369/26 : ℚ), (-751/26 : ℚ), (11/26 : ℚ), (11/26 : ℚ), (-171/26 : ℚ), (509/26 : ℚ), (11/26 : ℚ), (11/26 : ℚ)],
  ![(2/13 : ℚ), (2/13 : ℚ), (-2/13 : ℚ), (-2/13 : ℚ), (2/13 : ℚ), (2/13 : ℚ), (-2/13 : ℚ), (-2/13 : ℚ), (-138/13 : ℚ), (302/13 : ℚ), (-2/13 : ℚ), (-2/13 : ℚ), (102/13 : ℚ), (-258/13 : ℚ), (-2/13 : ℚ), (-2/13 : ℚ)],
  ![(-3173/68 : ℚ), (-3173/68 : ℚ), (-2595/68 : ℚ), (12285/68 : ℚ), (1315/68 : ℚ), (1315/68 : ℚ), (-1627/68 : ℚ), (-4347/68 : ℚ), (-92/17 : ℚ), (-92/17 : ℚ), (1015/34 : ℚ), (-2825/34 : ℚ), (-745/34 : ℚ), (-745/34 : ℚ), (227/17 : ℚ), (1607/17 : ℚ)],
  ![(853/17 : ℚ), (853/17 : ℚ), (751/17 : ℚ), (-3369/17 : ℚ), (-371/17 : ℚ), (-371/17 : ℚ), (487/17 : ℚ), (1167/17 : ℚ), (88/17 : ℚ), (88/17 : ℚ), (-634/17 : ℚ), (1646/17 : ℚ), (394/17 : ℚ), (394/17 : ℚ), (-328/17 : ℚ), (-1648/17 : ℚ)]]
def rA : Fin 8 → Finset (Fin 4) := ![{2}, {2}, {2}, {2}, {2}, {2}, {2}, {2}]
def r1i : Fin 8 → Fin 16 := ![0, 1, 2, 3, 4, 5, 6, 7]
def r2i : Fin 8 → Fin 16 := ![8, 9, 10, 11, 12, 13, 14, 15]
def WT : Fin 16 → Fin 8 → ℚ := ![
  ![(-1/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(3/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(3/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (3/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (3/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(3/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(3/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (3/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (3/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]
def W0T : Fin 16 → Fin 16 → ℚ := ![
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 4) := {1, 2, 3}

/-- The certificate data. -/
def B : GenCert Gr C0 2 13 :=
  GenCert.ofProj Gr C0 13 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b66`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 4) C0 = ancSub Gr (D2 4) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 4), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 8 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b66

namespace CertG_b67

def dirM : Fin 4 → Fin 4 → Bool := ![![false, false, true, true], ![false, false, true, true], ![false, false, false, false], ![false, false, false, false]]
def uc1 : Fin 3 → Fin 4 := ![1, 1, 2]
def uc2 : Fin 3 → Fin 4 := ![2, 3, 3]

def Gr : SemiMarkovianGraph (Fin 4) (Fin 3) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T1 : Fin 2 → Fin 2 → ℚ := ![![(1/10 : ℚ), (1/5 : ℚ)], ![(1/5 : ℚ), (3/5 : ℚ)]]
def T2 : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![![(3/10 : ℚ), (1/2 : ℚ)], ![(1/2 : ℚ), (2/5 : ℚ)]], ![![(1/10 : ℚ), (3/10 : ℚ)], ![(7/10 : ℚ), (7/10 : ℚ)]]], ![![![(9/10 : ℚ), (3/5 : ℚ)], ![(9/10 : ℚ), (4/5 : ℚ)]], ![![(9/10 : ℚ), (1/2 : ℚ)], ![(1/10 : ℚ), (1/10 : ℚ)]]]]
def T3 : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![![(3/5 : ℚ), (4/5 : ℚ)], ![(3/5 : ℚ), (7/10 : ℚ)]], ![![(7/10 : ℚ), (9/10 : ℚ)], ![(3/10 : ℚ), (9/10 : ℚ)]]], ![![![(3/10 : ℚ), (2/5 : ℚ)], ![(2/5 : ℚ), (1/10 : ℚ)]], ![![(3/10 : ℚ), (3/5 : ℚ)], ![(3/10 : ℚ), (3/10 : ℚ)]]]]
def g (v : Fin 4) (o : ObsAssign (D2 4)) (y : Fin 3 → Fin 2) : ℚ :=
  if v = 1 then T1 (y 0) (y 1) else if v = 2 then T2 (o 1) (o 0) (y 0) (y 2) else if v = 3 then T3 (o 1) (o 0) (y 1) (y 2) else (1/2 : ℚ)
def vj : Fin 13 → Fin 4 := ![1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3]
def cell (j : Fin 13) (o : ObsAssign (D2 4)) (y : Fin 3 → Fin 2) : Bool :=
  if j = 0 then decide (y 0 = 0 ∧ y 1 = 0) else if j = 1 then decide (y 0 = 0 ∧ y 1 = 1) else if j = 2 then decide (y 0 = 1 ∧ y 1 = 0) else if j = 3 then decide (y 0 = 1 ∧ y 1 = 1) else if j = 4 then decide (o 1 = 0 ∧ o 0 = 0 ∧ y 0 = 0 ∧ y 2 = 0) else if j = 5 then decide (o 1 = 0 ∧ o 0 = 0 ∧ y 0 = 0 ∧ y 2 = 1) else if j = 6 then decide (o 1 = 0 ∧ o 0 = 1 ∧ y 0 = 0 ∧ y 2 = 0) else if j = 7 then decide (o 1 = 0 ∧ o 0 = 1 ∧ y 0 = 0 ∧ y 2 = 1) else if j = 8 then decide (o 1 = 1 ∧ o 0 = 0 ∧ y 0 = 0 ∧ y 2 = 0) else if j = 9 then decide (o 1 = 1 ∧ o 0 = 0 ∧ y 0 = 0 ∧ y 2 = 1) else if j = 10 then decide (o 1 = 0 ∧ o 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0) else if j = 11 then decide (o 1 = 0 ∧ o 0 = 1 ∧ y 1 = 0 ∧ y 2 = 0) else decide (o 1 = 1 ∧ o 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0)
def xs (i : Fin 16) : ObsAssign (D2 4) :=
  fun v => ⟨i.val / 2 ^ (3 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 13 → Fin 16 → ℚ := ![
  ![(4/3 : ℚ), (4/3 : ℚ), (4/3 : ℚ), (4/3 : ℚ), (-4/3 : ℚ), (-4/3 : ℚ), (-4/3 : ℚ), (-4/3 : ℚ), (4/3 : ℚ), (4/3 : ℚ), (4/3 : ℚ), (4/3 : ℚ), (-38 : ℚ), (22 : ℚ), (26/3 : ℚ), (2 : ℚ)],
  ![(-2/3 : ℚ), (-2/3 : ℚ), (-2/3 : ℚ), (-2/3 : ℚ), (2/3 : ℚ), (2/3 : ℚ), (2/3 : ℚ), (2/3 : ℚ), (-2/3 : ℚ), (-2/3 : ℚ), (-2/3 : ℚ), (-2/3 : ℚ), (34 : ℚ), (-26 : ℚ), (-6 : ℚ), (2/3 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (70/3 : ℚ), (-10 : ℚ), (-70/3 : ℚ), (10 : ℚ)],
  ![(1/3 : ℚ), (1/3 : ℚ), (1/3 : ℚ), (1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ), (1/3 : ℚ), (1/3 : ℚ), (1/3 : ℚ), (1/3 : ℚ), (-61/3 : ℚ), (13 : ℚ), (59/3 : ℚ), (-41/3 : ℚ)],
  ![(-1157/36 : ℚ), (2923/36 : ℚ), (763/36 : ℚ), (-2357/36 : ℚ), (-43/36 : ℚ), (-43/36 : ℚ), (-43/36 : ℚ), (-43/36 : ℚ), (43/36 : ℚ), (43/36 : ℚ), (43/36 : ℚ), (43/36 : ℚ), (-403/36 : ℚ), (19/12 : ℚ), (157/36 : ℚ), (17/36 : ℚ)],
  ![(1657/36 : ℚ), (-2423/36 : ℚ), (-1223/36 : ℚ), (1897/36 : ℚ), (23/36 : ℚ), (23/36 : ℚ), (23/36 : ℚ), (23/36 : ℚ), (-23/36 : ℚ), (-23/36 : ℚ), (-23/36 : ℚ), (-23/36 : ℚ), (343/36 : ℚ), (-13/4 : ℚ), (-137/36 : ℚ), (1/12 : ℚ)],
  ![(-2/3 : ℚ), (-2/3 : ℚ), (-2/3 : ℚ), (-2/3 : ℚ), (2/3 : ℚ), (2/3 : ℚ), (2/3 : ℚ), (2/3 : ℚ), (-74/21 : ℚ), (526/21 : ℚ), (46/21 : ℚ), (-554/21 : ℚ), (142/3 : ℚ), (-282/7 : ℚ), (-326/21 : ℚ), (78/7 : ℚ)],
  ![(14/9 : ℚ), (14/9 : ℚ), (14/9 : ℚ), (14/9 : ℚ), (-14/9 : ℚ), (-14/9 : ℚ), (-14/9 : ℚ), (-14/9 : ℚ), (1118/63 : ℚ), (-682/63 : ℚ), (-922/63 : ℚ), (878/63 : ℚ), (-178/3 : ℚ), (198/7 : ℚ), (1622/63 : ℚ), (-58/63 : ℚ)],
  ![(11/15 : ℚ), (11/15 : ℚ), (11/15 : ℚ), (11/15 : ℚ), (711/85 : ℚ), (773/255 : ℚ), (-2649/85 : ℚ), (1431/85 : ℚ), (11/15 : ℚ), (11/15 : ℚ), (11/15 : ℚ), (11/15 : ℚ), (1351/85 : ℚ), (-3427/255 : ℚ), (-347/255 : ℚ), (-1027/255 : ℚ)],
  ![(-2/5 : ℚ), (-2/5 : ℚ), (-2/5 : ℚ), (-2/5 : ℚ), (-1618/255 : ℚ), (-86/85 : ℚ), (7262/255 : ℚ), (-4978/255 : ℚ), (-2/5 : ℚ), (-2/5 : ℚ), (-2/5 : ℚ), (-2/5 : ℚ), (-1346/85 : ℚ), (3442/255 : ℚ), (54/85 : ℚ), (842/255 : ℚ)],
  ![(107/9 : ℚ), (-133/9 : ℚ), (107/9 : ℚ), (-133/9 : ℚ), (13/9 : ℚ), (13/9 : ℚ), (13/9 : ℚ), (13/9 : ℚ), (-13/9 : ℚ), (-13/9 : ℚ), (-13/9 : ℚ), (-13/9 : ℚ), (53/9 : ℚ), (-3 : ℚ), (53/9 : ℚ), (-3 : ℚ)],
  ![(-22/9 : ℚ), (-22/9 : ℚ), (-22/9 : ℚ), (-22/9 : ℚ), (22/9 : ℚ), (22/9 : ℚ), (22/9 : ℚ), (22/9 : ℚ), (98/9 : ℚ), (-142/9 : ℚ), (98/9 : ℚ), (-142/9 : ℚ), (182/9 : ℚ), (-46/3 : ℚ), (182/9 : ℚ), (-46/3 : ℚ)],
  ![(-7/51 : ℚ), (-7/51 : ℚ), (-7/51 : ℚ), (-7/51 : ℚ), (127/51 : ℚ), (-113/51 : ℚ), (127/51 : ℚ), (-113/51 : ℚ), (-7/51 : ℚ), (-7/51 : ℚ), (-7/51 : ℚ), (-7/51 : ℚ), (-73/51 : ℚ), (29/17 : ℚ), (-73/51 : ℚ), (29/17 : ℚ)]]
def rA : Fin 8 → Finset (Fin 4) := ![{1}, {1}, {1}, {1}, {1}, {1}, {1}, {1}]
def r1i : Fin 8 → Fin 16 := ![0, 1, 2, 3, 4, 5, 6, 7]
def r2i : Fin 8 → Fin 16 := ![8, 9, 10, 11, 12, 13, 14, 15]
def WT : Fin 16 → Fin 8 → ℚ := ![
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(3/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(3/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(3/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(3/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (3/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (3/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (3/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (3/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]
def W0T : Fin 16 → Fin 16 → ℚ := ![
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 4) := {1, 2, 3}

/-- The certificate data. -/
def B : GenCert Gr C0 2 13 :=
  GenCert.ofProj Gr C0 13 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b67`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 4) C0 = ancSub Gr (D2 4) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 4), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 8 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b67

namespace CertG_b72

def dirM : Fin 3 → Fin 3 → Bool := ![![false, false, true], ![false, false, true], ![false, false, false]]
def uc1 : Fin 2 → Fin 3 := ![0, 0]
def uc2 : Fin 2 → Fin 3 := ![1, 2]

def Gr : SemiMarkovianGraph (Fin 3) (Fin 2) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T0 : Fin 2 → Fin 2 → ℚ := ![![(1/10 : ℚ), (1/5 : ℚ)], ![(1/5 : ℚ), (3/5 : ℚ)]]
def T1 : Fin 2 → ℚ := ![(3/10 : ℚ), (1/2 : ℚ)]
def T2 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(1/2 : ℚ), (2/5 : ℚ)], ![(1/10 : ℚ), (3/10 : ℚ)]], ![![(7/10 : ℚ), (7/10 : ℚ)], ![(9/10 : ℚ), (3/5 : ℚ)]]]
def g (v : Fin 3) (o : ObsAssign (D2 3)) (y : Fin 2 → Fin 2) : ℚ :=
  if v = 0 then T0 (y 0) (y 1) else if v = 1 then T1 (y 0) else if v = 2 then T2 (o 0) (o 1) (y 1) else (1/2 : ℚ)
def vj : Fin 7 → Fin 3 := ![0, 0, 0, 0, 1, 2, 2]
def cell (j : Fin 7) (o : ObsAssign (D2 3)) (y : Fin 2 → Fin 2) : Bool :=
  if j = 0 then decide (y 0 = 0 ∧ y 1 = 0) else if j = 1 then decide (y 0 = 0 ∧ y 1 = 1) else if j = 2 then decide (y 0 = 1 ∧ y 1 = 0) else if j = 3 then decide (y 0 = 1 ∧ y 1 = 1) else if j = 4 then decide (y 0 = 0) else if j = 5 then decide (o 0 = 0 ∧ o 1 = 1 ∧ y 1 = 0) else decide (o 0 = 1 ∧ o 1 = 0 ∧ y 1 = 0)
def xs (i : Fin 8) : ObsAssign (D2 3) :=
  fun v => ⟨i.val / 2 ^ (2 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 7 → Fin 8 → ℚ := ![
  ![(-181/3 : ℚ), (119/3 : ℚ), (11/3 : ℚ), (11/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ), (-29/3 : ℚ), (71/3 : ℚ)],
  ![(311/6 : ℚ), (-289/6 : ℚ), (29/6 : ℚ), (29/6 : ℚ), (11/6 : ℚ), (11/6 : ℚ), (49/6 : ℚ), (-151/6 : ℚ)],
  ![(82 : ℚ), (-58 : ℚ), (-4 : ℚ), (-4 : ℚ), (-2 : ℚ), (-2 : ℚ), (4 : ℚ), (-16 : ℚ)],
  ![(-143/2 : ℚ), (137/2 : ℚ), (-5/2 : ℚ), (-5/2 : ℚ), (-3/2 : ℚ), (-3/2 : ℚ), (-9/2 : ℚ), (31/2 : ℚ)],
  ![(1 : ℚ), (1 : ℚ), (-1 : ℚ), (-1 : ℚ), (1 : ℚ), (1 : ℚ), (-1 : ℚ), (-1 : ℚ)],
  ![(-140/51 : ℚ), (-140/51 : ℚ), (820/51 : ℚ), (-380/51 : ℚ), (-140/51 : ℚ), (-140/51 : ℚ), (-20/3 : ℚ), (460/51 : ℚ)],
  ![(20/67 : ℚ), (20/67 : ℚ), (20/67 : ℚ), (20/67 : ℚ), (140/67 : ℚ), (-260/67 : ℚ), (20/67 : ℚ), (20/67 : ℚ)]]
def rA : Fin 0 → Finset (Fin 3) := ![]
def r1i : Fin 0 → Fin 8 := ![]
def r2i : Fin 0 → Fin 8 := ![]
def WT : Fin 8 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 8 → Fin 8 → ℚ := ![
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 3) := {0, 1, 2}

/-- The certificate data. -/
def B : GenCert Gr C0 2 7 :=
  GenCert.ofProj Gr C0 7 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b72`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 3) C0 = ancSub Gr (D2 3) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 3), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b72

namespace CertG_b73

def dirM : Fin 3 → Fin 3 → Bool := ![![false, true, false], ![false, false, false], ![false, false, false]]
def uc1 : Fin 2 → Fin 3 := ![0, 0]
def uc2 : Fin 2 → Fin 3 := ![1, 2]

def Gr : SemiMarkovianGraph (Fin 3) (Fin 2) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T0 : Fin 2 → Fin 2 → ℚ := ![![(1/10 : ℚ), (1/5 : ℚ)], ![(1/5 : ℚ), (3/5 : ℚ)]]
def T1 : Fin 2 → Fin 2 → ℚ := ![![(3/10 : ℚ), (1/2 : ℚ)], ![(1/2 : ℚ), (2/5 : ℚ)]]
def T2 : Fin 2 → ℚ := ![(1/10 : ℚ), (3/10 : ℚ)]
def g (v : Fin 3) (o : ObsAssign (D2 3)) (y : Fin 2 → Fin 2) : ℚ :=
  if v = 0 then T0 (y 0) (y 1) else if v = 1 then T1 (o 0) (y 0) else if v = 2 then T2 (y 1) else (1/2 : ℚ)
def vj : Fin 7 → Fin 3 := ![0, 0, 0, 0, 1, 1, 2]
def cell (j : Fin 7) (o : ObsAssign (D2 3)) (y : Fin 2 → Fin 2) : Bool :=
  if j = 0 then decide (y 0 = 0 ∧ y 1 = 0) else if j = 1 then decide (y 0 = 0 ∧ y 1 = 1) else if j = 2 then decide (y 0 = 1 ∧ y 1 = 0) else if j = 3 then decide (y 0 = 1 ∧ y 1 = 1) else if j = 4 then decide (o 0 = 0 ∧ y 0 = 0) else if j = 5 then decide (o 0 = 0 ∧ y 0 = 1) else decide (y 1 = 0)
def xs (i : Fin 8) : ObsAssign (D2 3) :=
  fun v => ⟨i.val / 2 ^ (2 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 7 → Fin 8 → ℚ := ![
  ![(-13/2 : ℚ), (5/2 : ℚ), (-13/2 : ℚ), (5/2 : ℚ), (155/2 : ℚ), (-67/2 : ℚ), (-125/2 : ℚ), (53/2 : ℚ)],
  ![(17/2 : ℚ), (-1/2 : ℚ), (17/2 : ℚ), (-1/2 : ℚ), (-199/2 : ℚ), (23/2 : ℚ), (161/2 : ℚ), (-17/2 : ℚ)],
  ![(-4 : ℚ), (4 : ℚ), (-4 : ℚ), (4 : ℚ), (-74 : ℚ), (34 : ℚ), (66 : ℚ), (-26 : ℚ)],
  ![(4 : ℚ), (-4 : ℚ), (4 : ℚ), (-4 : ℚ), (94 : ℚ), (-14 : ℚ), (-86 : ℚ), (6 : ℚ)],
  ![(-360 : ℚ), (120 : ℚ), (240 : ℚ), (-80 : ℚ), (660 : ℚ), (-220 : ℚ), (-540 : ℚ), (180 : ℚ)],
  ![(138 : ℚ), (-42 : ℚ), (-92 : ℚ), (28 : ℚ), (-253 : ℚ), (77 : ℚ), (207 : ℚ), (-63 : ℚ)],
  ![(1 : ℚ), (-1 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ), (-1 : ℚ)]]
def rA : Fin 0 → Finset (Fin 3) := ![]
def r1i : Fin 0 → Fin 8 := ![]
def r2i : Fin 0 → Fin 8 := ![]
def WT : Fin 8 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 8 → Fin 8 → ℚ := ![
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 3) := {0, 1, 2}

/-- The certificate data. -/
def B : GenCert Gr C0 2 7 :=
  GenCert.ofProj Gr C0 7 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b73`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 3) C0 = ancSub Gr (D2 3) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 3), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b73

namespace CertG_b80

def dirM : Fin 4 → Fin 4 → Bool := ![![false, false, false, true], ![false, false, true, false], ![false, false, false, true], ![false, false, false, false]]
def uc1 : Fin 4 → Fin 4 := ![0, 1, 0, 1]
def uc2 : Fin 4 → Fin 4 := ![1, 2, 3, 3]

def Gr : SemiMarkovianGraph (Fin 4) (Fin 4) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T0 : Fin 2 → Fin 2 → ℚ := ![![(1/10 : ℚ), (1/5 : ℚ)], ![(1/5 : ℚ), (3/5 : ℚ)]]
def T1 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(3/10 : ℚ), (1/2 : ℚ)], ![(1/2 : ℚ), (2/5 : ℚ)]], ![![(1/10 : ℚ), (3/10 : ℚ)], ![(7/10 : ℚ), (7/10 : ℚ)]]]
def T2 : Fin 2 → Fin 2 → ℚ := ![![(9/10 : ℚ), (3/5 : ℚ)], ![(9/10 : ℚ), (4/5 : ℚ)]]
def T3 : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![![(9/10 : ℚ), (1/2 : ℚ)], ![(1/10 : ℚ), (1/10 : ℚ)]], ![![(3/5 : ℚ), (4/5 : ℚ)], ![(3/5 : ℚ), (7/10 : ℚ)]]], ![![![(7/10 : ℚ), (9/10 : ℚ)], ![(3/10 : ℚ), (9/10 : ℚ)]], ![![(3/10 : ℚ), (2/5 : ℚ)], ![(2/5 : ℚ), (1/10 : ℚ)]]]]
def g (v : Fin 4) (o : ObsAssign (D2 4)) (y : Fin 4 → Fin 2) : ℚ :=
  if v = 0 then T0 (y 0) (y 2) else if v = 1 then T1 (y 0) (y 1) (y 3) else if v = 2 then T2 (o 1) (y 1) else if v = 3 then T3 (o 0) (o 2) (y 2) (y 3) else (1/2 : ℚ)
def vj : Fin 15 → Fin 4 := ![0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3]
def cell (j : Fin 15) (o : ObsAssign (D2 4)) (y : Fin 4 → Fin 2) : Bool :=
  if j = 0 then decide (y 0 = 0 ∧ y 2 = 0) else if j = 1 then decide (y 0 = 0 ∧ y 2 = 1) else if j = 2 then decide (y 0 = 1 ∧ y 2 = 0) else if j = 3 then decide (y 0 = 1 ∧ y 2 = 1) else if j = 4 then decide (y 0 = 0 ∧ y 1 = 0 ∧ y 3 = 0) else if j = 5 then decide (y 0 = 0 ∧ y 1 = 0 ∧ y 3 = 1) else if j = 6 then decide (y 0 = 0 ∧ y 1 = 1 ∧ y 3 = 0) else if j = 7 then decide (y 0 = 0 ∧ y 1 = 1 ∧ y 3 = 1) else if j = 8 then decide (y 0 = 1 ∧ y 1 = 0 ∧ y 3 = 0) else if j = 9 then decide (y 0 = 1 ∧ y 1 = 0 ∧ y 3 = 1) else if j = 10 then decide (y 0 = 1 ∧ y 1 = 1 ∧ y 3 = 0) else if j = 11 then decide (o 1 = 0 ∧ y 1 = 0) else if j = 12 then decide (o 1 = 0 ∧ y 1 = 1) else if j = 13 then decide (o 1 = 1 ∧ y 1 = 0) else decide (o 0 = 0 ∧ o 2 = 0 ∧ y 2 = 0 ∧ y 3 = 0)
def xs (i : Fin 16) : ObsAssign (D2 4) :=
  fun v => ⟨i.val / 2 ^ (3 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 15 → Fin 16 → ℚ := ![
  ![(-1610413857428918/2633112275625 : ℚ), (79628618071694/877704091875 : ℚ), (687526173301102/2633112275625 : ℚ), (-3046960706638898/2633112275625 : ℚ), (504473413145398/2633112275625 : ℚ), (-434947207146602/2633112275625 : ℚ), (4990507976886658/2633112275625 : ℚ), (-11811124034093342/2633112275625 : ℚ), (-765475140527158/2633112275625 : ℚ), (299760069059614/877704091875 : ℚ), (6983976016357462/2633112275625 : ℚ), (-3376489769854538/2633112275625 : ℚ), (-54592547387954/202547098125 : ℚ), (670910438298598/2633112275625 : ℚ), (12591838897036858/2633112275625 : ℚ), (-5812285144687142/2633112275625 : ℚ)],
  ![(-3674744484749672/2633112275625 : ℚ), (431211694608776/877704091875 : ℚ), (4915771391830408/2633112275625 : ℚ), (-10411604147929592/2633112275625 : ℚ), (1949598898155592/2633112275625 : ℚ), (-574274429012408/2633112275625 : ℚ), (17952536241500632/2633112275625 : ℚ), (-34858850542419368/2633112275625 : ℚ), (-599008874762632/2633112275625 : ℚ), (625748610520456/877704091875 : ℚ), (12708442525985848/2633112275625 : ℚ), (-5436528299862152/2633112275625 : ℚ), (-35293665653816/202547098125 : ℚ), (1359404247368392/2633112275625 : ℚ), (25087296757951432/2633112275625 : ℚ), (-11130102545944568/2633112275625 : ℚ)],
  ![(1798588644650168/2633112275625 : ℚ), (-89674369685444/877704091875 : ℚ), (-783125895991102/2633112275625 : ℚ), (3486412862698898/2633112275625 : ℚ), (-571138313466148/2633112275625 : ℚ), (479182034263352/2633112275625 : ℚ), (-5461388079648658/2633112275625 : ℚ), (13204192340081342/2633112275625 : ℚ), (842373320264158/2633112275625 : ℚ), (-323667485855614/877704091875 : ℚ), (-7831971315362962/2633112275625 : ℚ), (3774216339849038/2633112275625 : ℚ), (59934630092954/202547098125 : ℚ), (-707071200258598/2633112275625 : ℚ), (-14343402058194358/2633112275625 : ℚ), (6574006696529642/2633112275625 : ℚ)],
  ![(3491835922079672/2633112275625 : ℚ), (-419410534811276/877704091875 : ℚ), (-4814905444589158/2633112275625 : ℚ), (9977418216420842/2633112275625 : ℚ), (-1877667773283592/2633112275625 : ℚ), (535305826446908/2633112275625 : ℚ), (-17476389914187382/2633112275625 : ℚ), (33471048460982618/2633112275625 : ℚ), (516844470474382/2633112275625 : ℚ), (-603596601908206/877704091875 : ℚ), (-11865713451531598/2633112275625 : ℚ), (5033535505316402/2633112275625 : ℚ), (29546488752566/202547098125 : ℚ), (-1328509709959642/2633112275625 : ℚ), (-23340999821345182/2633112275625 : ℚ), (10363114769550818/2633112275625 : ℚ)],
  ![(-1043927404469006/526622455125 : ℚ), (89950847367998/175540818375 : ℚ), (988326168445834/526622455125 : ℚ), (-2480187370534166/526622455125 : ℚ), (461377064087566/526622455125 : ℚ), (-206006359251434/526622455125 : ℚ), (4001994504061486/526622455125 : ℚ), (-8496817602598514/526622455125 : ℚ), (-302944748489986/526622455125 : ℚ), (183739231337338/175540818375 : ℚ), (3823829048570554/526622455125 : ℚ), (-1748032189533446/526622455125 : ℚ), (-20477880131918/40509419625 : ℚ), (386030335099066/526622455125 : ℚ), (7360468835509486/526622455125 : ℚ), (-3298968075298514/526622455125 : ℚ)],
  ![(-3551561731822906/2633112275625 : ℚ), (407246279966698/877704091875 : ℚ), (5355137523391934/2633112275625 : ℚ), (-11808300724588066/2633112275625 : ℚ), (1935889322555066/2633112275625 : ℚ), (-488886367233934/2633112275625 : ℚ), (18168204211254986/2633112275625 : ℚ), (-37388118428405014/2633112275625 : ℚ), (-728229352418486/2633112275625 : ℚ), (668871879727838/877704091875 : ℚ), (14935599524297054/2633112275625 : ℚ), (-6426460425006946/2633112275625 : ℚ), (-49936970866618/202547098125 : ℚ), (1503233134247966/2633112275625 : ℚ), (28056014462559386/2633112275625 : ℚ), (-12141695006648614/2633112275625 : ℚ)],
  ![(1008232041189962/526622455125 : ℚ), (-88219034297846/175540818375 : ℚ), (-1015327968575968/526622455125 : ℚ), (2524750703634032/526622455125 : ℚ), (-445867833430882/526622455125 : ℚ), (200743584809618/526622455125 : ℚ), (-4064817761227972/526622455125 : ℚ), (8651501656342028/526622455125 : ℚ), (299694823662472/526622455125 : ℚ), (-180010811072176/175540818375 : ℚ), (-3832706761613608/526622455125 : ℚ), (1751741493594392/526622455125 : ℚ), (20260329757436/40509419625 : ℚ), (-388830977156332/526622455125 : ℚ), (-7498963553790172/526622455125 : ℚ), (3351155801825828/526622455125 : ℚ)],
  ![(528853983220816/292568030625 : ℚ), (-58577947823228/97522676875 : ℚ), (-707574711492674/292568030625 : ℚ), (1583312518037326/292568030625 : ℚ), (-275675394452576/292568030625 : ℚ), (82246217188924/292568030625 : ℚ), (-2491058375674946/292568030625 : ℚ), (5107984940335054/292568030625 : ℚ), (115148243110946/292568030625 : ℚ), (-96255138612018/97522676875 : ℚ), (-2090081806573994/292568030625 : ℚ), (909941769670006/292568030625 : ℚ), (7540855733098/22505233125 : ℚ), (-212226476648726/292568030625 : ℚ), (-3879345936766346/292568030625 : ℚ), (1694943164821654/292568030625 : ℚ)],
  ![(-308672357378462/2633112275625 : ℚ), (52423773474596/877704091875 : ℚ), (2312809491967843/2633112275625 : ℚ), (-4503457222867157/2633112275625 : ℚ), (151792978298782/2633112275625 : ℚ), (-84900455472968/2633112275625 : ℚ), (4843372263147247/2633112275625 : ℚ), (-8962482417047753/2633112275625 : ℚ), (-80319225624247/2633112275625 : ℚ), (118989511230751/877704091875 : ℚ), (3667220240931583/2633112275625 : ℚ), (-1581613941776417/2633112275625 : ℚ), (-2561775429311/202547098125 : ℚ), (287248403859457/2633112275625 : ℚ), (6913608596271547/2633112275625 : ℚ), (-3135543127844453/2633112275625 : ℚ)],
  ![(-1542397470923918/2633112275625 : ℚ), (129419311437944/877704091875 : ℚ), (934959145802977/2633112275625 : ℚ), (-2674638879762023/2633112275625 : ℚ), (624481180145398/2633112275625 : ℚ), (-356267092802852/2633112275625 : ℚ), (4324307068358533/2633112275625 : ℚ), (-9326047398246467/2633112275625 : ℚ), (-463657420436533/2633112275625 : ℚ), (236681886068989/877704091875 : ℚ), (4879515488116837/2633112275625 : ℚ), (-2289990173095163/2633112275625 : ℚ), (-31618191844829/202547098125 : ℚ), (515422691296723/2633112275625 : ℚ), (8668787912366233/2633112275625 : ℚ), (-3981742149357767/2633112275625 : ℚ)],
  ![(831954976635662/2633112275625 : ℚ), (-67036083453446/877704091875 : ℚ), (-2089192307975518/2633112275625 : ℚ), (4524299948484482/2633112275625 : ℚ), (-319163533311982/2633112275625 : ℚ), (205619383916018/2633112275625 : ℚ), (-4612774324956322/2633112275625 : ℚ), (8920831062863678/2633112275625 : ℚ), (262653883720822/2633112275625 : ℚ), (-173378314477726/877704091875 : ℚ), (-4616677979861758/2633112275625 : ℚ), (2100574541646242/2633112275625 : ℚ), (16526800022786/202547098125 : ℚ), (-392395178381782/2633112275625 : ℚ), (-8042356397999122/2633112275625 : ℚ), (3733020718716878/2633112275625 : ℚ)],
  ![(10409483910892/97522676875 : ℚ), (-6807056675108/97522676875 : ℚ), (-13284253767488/97522676875 : ℚ), (43021348592512/97522676875 : ℚ), (-10562054640512/97522676875 : ℚ), (-1816272042512/97522676875 : ℚ), (-43567755798452/97522676875 : ℚ), (138771332321548/97522676875 : ℚ), (2951838892952/97522676875 : ℚ), (-7845965671048/97522676875 : ℚ), (-56779689662828/97522676875 : ℚ), (20463049665172/97522676875 : ℚ), (231979970476/7501744375 : ℚ), (-5330924931812/97522676875 : ℚ), (-109123028832752/97522676875 : ℚ), (36484209023248/97522676875 : ℚ)],
  ![(9207383253528/19504535375 : ℚ), (-2270310470472/19504535375 : ℚ), (-11737639204392/19504535375 : ℚ), (25799429035608/19504535375 : ℚ), (-3743802979608/19504535375 : ℚ), (2086718752392/19504535375 : ℚ), (-41195195768568/19504535375 : ℚ), (80364196311432/19504535375 : ℚ), (2415196606568/19504535375 : ℚ), (-4783339769432/19504535375 : ℚ), (-35273326562952/19504535375 : ℚ), (16221832989048/19504535375 : ℚ), (156253685784/1500348875 : ℚ), (-3533145116808/19504535375 : ℚ), (-66330393447768/19504535375 : ℚ), (30741098456232/19504535375 : ℚ)],
  ![(-14008824385136/97522676875 : ℚ), (4164190677864/97522676875 : ℚ), (53873549010712/292568030625 : ℚ), (-124427525129288/292568030625 : ℚ), (20209428353788/292568030625 : ℚ), (-7485549873212/292568030625 : ℚ), (187337040574348/292568030625 : ℚ), (-390070071805652/292568030625 : ℚ), (-10933858704848/292568030625 : ℚ), (23259189081152/292568030625 : ℚ), (169178880331372/292568030625 : ℚ), (-75423127540628/292568030625 : ℚ), (-717599285924/22505233125 : ℚ), (17102313684988/292568030625 : ℚ), (318666005200048/292568030625 : ℚ), (-142423581343952/292568030625 : ℚ)],
  ![(-317134236128/1404326547 : ℚ), (17858210624/468108849 : ℚ), (212966628592/1404326547 : ℚ), (-863447051408/1404326547 : ℚ), (171170455648/1404326547 : ℚ), (-88931572352/1404326547 : ℚ), (932050740208/1404326547 : ℚ), (-2690694779792/1404326547 : ℚ), (-132428465008/1404326547 : ℚ), (39066055664/468108849 : ℚ), (1539544440112/1404326547 : ℚ), (-719104583888/1404326547 : ℚ), (-9088555184/108025119 : ℚ), (49057910608/1404326547 : ℚ), (3270893393968/1404326547 : ℚ), (-1416564462032/1404326547 : ℚ)]]
def rA : Fin 0 → Finset (Fin 4) := ![]
def r1i : Fin 0 → Fin 16 := ![]
def r2i : Fin 0 → Fin 16 := ![]
def WT : Fin 16 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 16 → Fin 16 → ℚ := ![
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 4) := {0, 1, 2, 3}

/-- The certificate data. -/
def B : GenCert Gr C0 2 15 :=
  GenCert.ofProj Gr C0 15 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b80`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 4) C0 = ancSub Gr (D2 4) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 4), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b80

namespace CertG_b88

def dirM : Fin 4 → Fin 4 → Bool := ![![false, false, false, false], ![false, false, true, false], ![false, false, false, true], ![false, false, false, false]]
def uc1 : Fin 3 → Fin 4 := ![0, 0, 1]
def uc2 : Fin 3 → Fin 4 := ![1, 2, 3]

def Gr : SemiMarkovianGraph (Fin 4) (Fin 3) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T0 : Fin 3 → Fin 3 → ℚ := ![![(1/10 : ℚ), (1/5 : ℚ), (1/5 : ℚ)], ![(3/5 : ℚ), (3/10 : ℚ), (1/2 : ℚ)], ![(1/2 : ℚ), (2/5 : ℚ), (1/10 : ℚ)]]
def T1 : Fin 3 → Fin 3 → ℚ := ![![(3/10 : ℚ), (7/10 : ℚ), (7/10 : ℚ)], ![(9/10 : ℚ), (3/5 : ℚ), (9/10 : ℚ)], ![(4/5 : ℚ), (9/10 : ℚ), (1/2 : ℚ)]]
def T2 : Fin 2 → Fin 3 → ℚ := ![![(1/10 : ℚ), (1/10 : ℚ), (3/5 : ℚ)], ![(4/5 : ℚ), (3/5 : ℚ), (7/10 : ℚ)]]
def T3 : Fin 2 → Fin 3 → ℚ := ![![(7/10 : ℚ), (9/10 : ℚ), (3/10 : ℚ)], ![(9/10 : ℚ), (3/10 : ℚ), (2/5 : ℚ)]]
def g (v : Fin 4) (o : ObsAssign (D2 4)) (y : Fin 3 → Fin 3) : ℚ :=
  if v = 0 then T0 (y 0) (y 1) else if v = 1 then T1 (y 0) (y 2) else if v = 2 then T2 (o 1) (y 1) else if v = 3 then T3 (o 2) (y 2) else (1/2 : ℚ)
def vj : Fin 15 → Fin 4 := ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 3, 3]
def cell (j : Fin 15) (o : ObsAssign (D2 4)) (y : Fin 3 → Fin 3) : Bool :=
  if j = 0 then decide (y 0 = 0 ∧ y 1 = 0) else if j = 1 then decide (y 0 = 0 ∧ y 1 = 1) else if j = 2 then decide (y 0 = 0 ∧ y 1 = 2) else if j = 3 then decide (y 0 = 1 ∧ y 1 = 0) else if j = 4 then decide (y 0 = 1 ∧ y 1 = 1) else if j = 5 then decide (y 0 = 1 ∧ y 1 = 2) else if j = 6 then decide (y 0 = 2 ∧ y 1 = 0) else if j = 7 then decide (y 0 = 2 ∧ y 1 = 1) else if j = 8 then decide (y 0 = 0 ∧ y 2 = 0) else if j = 9 then decide (y 0 = 0 ∧ y 2 = 1) else if j = 10 then decide (y 0 = 0 ∧ y 2 = 2) else if j = 11 then decide (o 1 = 0 ∧ y 1 = 0) else if j = 12 then decide (o 1 = 1 ∧ y 1 = 0) else if j = 13 then decide (o 2 = 0 ∧ y 2 = 0) else decide (o 2 = 1 ∧ y 2 = 0)
def xs (i : Fin 16) : ObsAssign (D2 4) :=
  fun v => ⟨i.val / 2 ^ (3 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 15 → Fin 16 → ℚ := ![
  ![(198639655244411/638821112160 : ℚ), (-297739533157609/638821112160 : ℚ), (-615323128807/7515542496 : ℚ), (15855596724745/127764222432 : ℚ), (33838500429389/638821112160 : ℚ), (-34694794767571/638821112160 : ℚ), (-37319283003073/212940370720 : ℚ), (31240369832447/212940370720 : ℚ), (-75656846907877/638821112160 : ℚ), (124205364082103/638821112160 : ℚ), (36912841359917/638821112160 : ℚ), (-25827279819763/638821112160 : ℚ), (-9393819980659/638821112160 : ℚ), (35353270502381/638821112160 : ℚ), (24118549590911/212940370720 : ℚ), (-22243927973569/212940370720 : ℚ)],
  ![(-760212258805837/1916463336480 : ℚ), (1159931231984303/1916463336480 : ℚ), (374263832513/22546627488 : ℚ), (-12371957748047/383292667296 : ℚ), (-114783938835403/1916463336480 : ℚ), (70362872679317/1916463336480 : ℚ), (128772023202551/638821112160 : ℚ), (-130428378959689/638821112160 : ℚ), (294582397134419/1916463336480 : ℚ), (-470546304139441/1916463336480 : ℚ), (-51736059369739/1916463336480 : ℚ), (1412901550421/1916463336480 : ℚ), (41769214681973/1916463336480 : ℚ), (-112925130843307/1916463336480 : ℚ), (-46589410483657/638821112160 : ℚ), (38976578554103/638821112160 : ℚ)],
  ![(-527173573/9772290 : ℚ), (307123187/9772290 : ℚ), (910206817/13681206 : ℚ), (-1859039327/13681206 : ℚ), (2904521621/68406030 : ℚ), (2627384981/68406030 : ℚ), (-160365817/22802010 : ℚ), (2301096263/22802010 : ℚ), (80313791/9772290 : ℚ), (-240125449/9772290 : ℚ), (-3205274167/68406030 : ℚ), (3006687113/68406030 : ℚ), (-1172081371/68406030 : ℚ), (-1449218011/68406030 : ℚ), (-1519233481/22802010 : ℚ), (942228599/22802010 : ℚ)],
  ![(1106489380130537/1045343638080 : ℚ), (-1519934725096483/1045343638080 : ℚ), (-3244434172097/61490802240 : ℚ), (268493536264271/1045343638080 : ℚ), (6998378068169/149334805440 : ℚ), (-40246219681111/149334805440 : ℚ), (2358314478295/9955653696 : ℚ), (-4997087677673/9955653696 : ℚ), (-393101421050551/1045343638080 : ℚ), (661210730234429/1045343638080 : ℚ), (107383502123663/1045343638080 : ℚ), (-29756832238417/1045343638080 : ℚ), (-693384970475/29866961088 : ℚ), (5861508295669/29866961088 : ℚ), (4906645436627/49778268480 : ℚ), (3821591296787/49778268480 : ℚ)],
  ![(-2327754362966249/1642682859840 : ℚ), (3173010559969891/1642682859840 : ℚ), (97869941167463/676398824640 : ℚ), (-4847695073187209/11498780018880 : ℚ), (9194083992103/11498780018880 : ℚ), (3190769992499143/11498780018880 : ℚ), (-203067405050887/766585334592 : ℚ), (468231468279737/766585334592 : ℚ), (827435613758647/1642682859840 : ℚ), (-1356889073129213/1642682859840 : ℚ), (-1985544588304457/11498780018880 : ℚ), (847088464389463/11498780018880 : ℚ), (31539981728411/2299756003776 : ℚ), (-564438423402181/2299756003776 : ℚ), (-704305149808451/3832926672960 : ℚ), (-96091444435331/3832926672960 : ℚ)],
  ![(40935365347/820872360 : ℚ), (-8705291873/820872360 : ℚ), (-39640008299/820872360 : ℚ), (78052952821/820872360 : ℚ), (-25300667747/820872360 : ℚ), (-22945006307/820872360 : ℚ), (231806291/54724824 : ℚ), (-3952679245/54724824 : ℚ), (-11832798101/820872360 : ℚ), (7233336679/820872360 : ℚ), (28135574653/820872360 : ℚ), (-24666096227/820872360 : ℚ), (1870091537/164174472 : ℚ), (2341223825/164174472 : ℚ), (12709406599/273624120 : ℚ), (-8213021081/273624120 : ℚ)],
  ![(-976819596566701/766585334592 : ℚ), (1399862164836479/766585334592 : ℚ), (6153025466029/45093254976 : ℚ), (-245130723230467/766585334592 : ℚ), (-73455178049107/766585334592 : ℚ), (243774880817933/766585334592 : ℚ), (11875866101375/255528444864 : ℚ), (4690964217215/255528444864 : ℚ), (362593876492499/766585334592 : ℚ), (-593262434968321/766585334592 : ℚ), (-111877073259907/766585334592 : ℚ), (47823342235133/766585334592 : ℚ), (24378214346093/766585334592 : ℚ), (-187361875570867/766585334592 : ℚ), (-47220863159425/255528444864 : ℚ), (32278356172415/255528444864 : ℚ)],
  ![(1323972224070481/766585334592 : ℚ), (-1885179681826379/766585334592 : ℚ), (-7974589608721/45093254976 : ℚ), (335749744698463/766585334592 : ℚ), (36752459884015/766585334592 : ℚ), (-240973331127665/766585334592 : ℚ), (-9577851719243/255528444864 : ℚ), (-24007379003723/255528444864 : ℚ), (-486200440931759/766585334592 : ℚ), (789393538483381/766585334592 : ℚ), (148092900142303/766585334592 : ℚ), (-66155581794977/766585334592 : ℚ), (-21576664655825/766585334592 : ℚ), (229667693116495/766585334592 : ℚ), (62686966826677/255528444864 : ℚ), (-38426681673803/255528444864 : ℚ)],
  ![(447935/188496 : ℚ), (-175765/188496 : ℚ), (124175/26928 : ℚ), (-70225/26928 : ℚ), (-554935/188496 : ℚ), (-79735/188496 : ℚ), (-1111325/62832 : ℚ), (65075/3696 : ℚ), (447935/188496 : ℚ), (-175765/188496 : ℚ), (124175/26928 : ℚ), (-70225/26928 : ℚ), (-554935/188496 : ℚ), (-79735/188496 : ℚ), (-1111325/62832 : ℚ), (65075/3696 : ℚ)],
  ![(1487663/188496 : ℚ), (-1630837/188496 : ℚ), (-77887/188496 : ℚ), (829313/188496 : ℚ), (-1067263/188496 : ℚ), (1308737/188496 : ℚ), (199193/20944 : ℚ), (-17271/1232 : ℚ), (1487663/188496 : ℚ), (-1630837/188496 : ℚ), (-77887/188496 : ℚ), (829313/188496 : ℚ), (-1067263/188496 : ℚ), (1308737/188496 : ℚ), (199193/20944 : ℚ), (-17271/1232 : ℚ)],
  ![(-77669/13464 : ℚ), (189631/13464 : ℚ), (28447/94248 : ℚ), (255247/94248 : ℚ), (386983/94248 : ℚ), (-1038617/94248 : ℚ), (115501/31416 : ℚ), (-14947/1848 : ℚ), (-77669/13464 : ℚ), (189631/13464 : ℚ), (28447/94248 : ℚ), (255247/94248 : ℚ), (386983/94248 : ℚ), (-1038617/94248 : ℚ), (115501/31416 : ℚ), (-14947/1848 : ℚ)],
  ![(37/14 : ℚ), (37/14 : ℚ), (-23/14 : ℚ), (-23/14 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ), (37/14 : ℚ), (37/14 : ℚ), (-23/14 : ℚ), (-23/14 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ)],
  ![(1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (4 : ℚ), (4 : ℚ), (-6 : ℚ), (-6 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (4 : ℚ), (4 : ℚ), (-6 : ℚ), (-6 : ℚ)],
  ![(4661/1008 : ℚ), (-6679/1008 : ℚ), (77/144 : ℚ), (77/144 : ℚ), (2123/1008 : ℚ), (-2197/1008 : ℚ), (169/336 : ℚ), (169/336 : ℚ), (4661/1008 : ℚ), (-6679/1008 : ℚ), (77/144 : ℚ), (77/144 : ℚ), (2123/1008 : ℚ), (-2197/1008 : ℚ), (169/336 : ℚ), (169/336 : ℚ)],
  ![(641/5544 : ℚ), (641/5544 : ℚ), (11441/5544 : ℚ), (-11239/5544 : ℚ), (167/792 : ℚ), (167/792 : ℚ), (1229/264 : ℚ), (-1411/264 : ℚ), (641/5544 : ℚ), (641/5544 : ℚ), (11441/5544 : ℚ), (-11239/5544 : ℚ), (167/792 : ℚ), (167/792 : ℚ), (1229/264 : ℚ), (-1411/264 : ℚ)]]
def rA : Fin 0 → Finset (Fin 4) := ![]
def r1i : Fin 0 → Fin 16 := ![]
def r2i : Fin 0 → Fin 16 := ![]
def WT : Fin 16 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 16 → Fin 16 → ℚ := ![
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 4) := {0, 1, 2, 3}

/-- The certificate data. -/
def B : GenCert Gr C0 3 15 :=
  GenCert.ofProj Gr C0 15 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b88`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 4) C0 = ancSub Gr (D2 4) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 4), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b88

namespace CertG_b94

def dirM : Fin 4 → Fin 4 → Bool := ![![false, true, true, false], ![false, false, false, false], ![false, false, false, true], ![false, false, false, false]]
def uc1 : Fin 3 → Fin 4 := ![0, 1, 0]
def uc2 : Fin 3 → Fin 4 := ![1, 2, 3]

def Gr : SemiMarkovianGraph (Fin 4) (Fin 3) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T0 : Fin 3 → Fin 3 → ℚ := ![![(1/10 : ℚ), (1/5 : ℚ), (1/5 : ℚ)], ![(3/5 : ℚ), (3/10 : ℚ), (1/2 : ℚ)], ![(1/2 : ℚ), (2/5 : ℚ), (1/10 : ℚ)]]
def T1 : Fin 2 → Fin 3 → Fin 3 → ℚ := ![![![(3/10 : ℚ), (7/10 : ℚ), (7/10 : ℚ)], ![(9/10 : ℚ), (3/5 : ℚ), (9/10 : ℚ)], ![(4/5 : ℚ), (9/10 : ℚ), (1/2 : ℚ)]], ![![(1/10 : ℚ), (1/10 : ℚ), (3/5 : ℚ)], ![(4/5 : ℚ), (3/5 : ℚ), (7/10 : ℚ)], ![(7/10 : ℚ), (9/10 : ℚ), (3/10 : ℚ)]]]
def T2 : Fin 2 → Fin 3 → ℚ := ![![(9/10 : ℚ), (3/10 : ℚ), (2/5 : ℚ)], ![(2/5 : ℚ), (1/10 : ℚ), (3/10 : ℚ)]]
def T3 : Fin 2 → Fin 3 → ℚ := ![![(3/5 : ℚ), (3/10 : ℚ), (3/10 : ℚ)], ![(9/10 : ℚ), (9/10 : ℚ), (3/5 : ℚ)]]
def g (v : Fin 4) (o : ObsAssign (D2 4)) (y : Fin 3 → Fin 3) : ℚ :=
  if v = 0 then T0 (y 0) (y 2) else if v = 1 then T1 (o 0) (y 0) (y 1) else if v = 2 then T2 (o 0) (y 1) else if v = 3 then T3 (o 2) (y 2) else (1/2 : ℚ)
def vj : Fin 15 → Fin 4 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 3, 3]
def cell (j : Fin 15) (o : ObsAssign (D2 4)) (y : Fin 3 → Fin 3) : Bool :=
  if j = 0 then decide (y 0 = 0 ∧ y 2 = 0) else if j = 1 then decide (y 0 = 0 ∧ y 2 = 1) else if j = 2 then decide (y 0 = 0 ∧ y 2 = 2) else if j = 3 then decide (y 0 = 1 ∧ y 2 = 0) else if j = 4 then decide (y 0 = 1 ∧ y 2 = 1) else if j = 5 then decide (y 0 = 1 ∧ y 2 = 2) else if j = 6 then decide (y 0 = 2 ∧ y 2 = 0) else if j = 7 then decide (y 0 = 2 ∧ y 2 = 1) else if j = 8 then decide (y 0 = 2 ∧ y 2 = 2) else if j = 9 then decide (o 0 = 0 ∧ y 0 = 0 ∧ y 1 = 0) else if j = 10 then decide (o 0 = 0 ∧ y 0 = 0 ∧ y 1 = 1) else if j = 11 then decide (o 0 = 0 ∧ y 1 = 0) else if j = 12 then decide (o 0 = 1 ∧ y 1 = 0) else if j = 13 then decide (o 2 = 0 ∧ y 2 = 0) else decide (o 2 = 1 ∧ y 2 = 0)
def xs (i : Fin 16) : ObsAssign (D2 4) :=
  fun v => ⟨i.val / 2 ^ (3 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 15 → Fin 16 → ℚ := ![
  ![(-20525109597/180823520 : ℚ), (11037943503/180823520 : ℚ), (-37553709303/5243882080 : ℚ), (-37553709303/5243882080 : ℚ), (50365284003/180823520 : ℚ), (-28837902897/180823520 : ℚ), (-37553709303/5243882080 : ℚ), (-37553709303/5243882080 : ℚ), (-1249750062747/5243882080 : ℚ), (614882431053/5243882080 : ℚ), (-291400407/5243882080 : ℚ), (-291400407/5243882080 : ℚ), (1300926599973/5243882080 : ℚ), (-787943626227/5243882080 : ℚ), (-38241969687/5243882080 : ℚ), (-38241969687/5243882080 : ℚ)],
  ![(471658886313723/4163099900960 : ℚ), (-255017285207577/4163099900960 : ℚ), (2766270728343537/120729897127840 : ℚ), (-6830112136287663/120729897127840 : ℚ), (-1160450645539077/4163099900960 : ℚ), (663044326459623/4163099900960 : ℚ), (-2830105105074063/120729897127840 : ℚ), (13011584000374737/120729897127840 : ℚ), (27592684686817533/120729897127840 : ℚ), (-15336749217939867/120729897127840 : ℚ), (2427315699563793/120729897127840 : ℚ), (-4191538481222607/120729897127840 : ℚ), (-29720124496892547/120729897127840 : ℚ), (18371934720910053/120729897127840 : ℚ), (-109481967876969/5249125962080 : ℚ), (5399101683803313/120729897127840 : ℚ)],
  ![(5986885221/2724541820 : ℚ), (5986885221/2724541820 : ℚ), (-1087834729941/79011712780 : ℚ), (5192520547959/79011712780 : ℚ), (5986885221/2724541820 : ℚ), (5986885221/2724541820 : ℚ), (2574714899259/79011712780 : ℚ), (-7792882682841/79011712780 : ℚ), (-197278056099/79011712780 : ℚ), (-197278056099/79011712780 : ℚ), (-268074909009/79011712780 : ℚ), (4063635942291/79011712780 : ℚ), (418524571341/79011712780 : ℚ), (418524571341/79011712780 : ℚ), (29616397497/3435291860 : ℚ), (-4500227926269/79011712780 : ℚ)],
  ![(-2415617157/11301470 : ℚ), (1327181193/11301470 : ℚ), (-2083832334/163871315 : ℚ), (-2083832334/163871315 : ℚ), (5423224443/11301470 : ℚ), (-3082167207/11301470 : ℚ), (-2083832334/163871315 : ℚ), (-2083832334/163871315 : ℚ), (-433565384739/655485260 : ℚ), (200976949611/655485260 : ℚ), (455088204/163871315 : ℚ), (455088204/163871315 : ℚ), (448184810901/655485260 : ℚ), (-245402674749/655485260 : ℚ), (-1643140386/163871315 : ℚ), (-1643140386/163871315 : ℚ)],
  ![(23445401564454/130096871905 : ℚ), (-19639821641571/130096871905 : ℚ), (1021489783567377/7545618570490 : ℚ), (-4688881491416823/7545618570490 : ℚ), (-66791423513946/130096871905 : ℚ), (31118392465029/130096871905 : ℚ), (-3325695015605223/7545618570490 : ℚ), (10723864614740577/7545618570490 : ℚ), (8236573185386211/15091237140980 : ℚ), (-6372494978353839/15091237140980 : ℚ), (-17743852874247/7545618570490 : ℚ), (-697950739455147/7545618570490 : ℚ), (-9871220370225549/15091237140980 : ℚ), (6097244311894401/15091237140980 : ℚ), (-24380322164049/328070372630 : ℚ), (348925201775973/7545618570490 : ℚ)],
  ![(48275582283/1362270910 : ℚ), (48275582283/1362270910 : ℚ), (-4770333818193/39505856390 : ℚ), (25126897988007/39505856390 : ℚ), (48275582283/1362270910 : ℚ), (48275582283/1362270910 : ℚ), (17989796020407/39505856390 : ℚ), (-55568107803393/39505856390 : ℚ), (-408741154677/39505856390 : ℚ), (-408741154677/39505856390 : ℚ), (1291347709293/39505856390 : ℚ), (4852640309193/39505856390 : ℚ), (3418032315843/39505856390 : ℚ), (3418032315843/39505856390 : ℚ), (91780294731/1717645930 : ℚ), (-2651737051287/39505856390 : ℚ)],
  ![(63098446899/180823520 : ℚ), (-34452173601/180823520 : ℚ), (116100108441/5243882080 : ℚ), (116100108441/5243882080 : ℚ), (-133213412301/180823520 : ℚ), (75973247199/180823520 : ℚ), (116100108441/5243882080 : ℚ), (116100108441/5243882080 : ℚ), (4568556268389/5243882080 : ℚ), (-2136440206611/5243882080 : ℚ), (-19695571911/5243882080 : ℚ), (-19695571911/5243882080 : ℚ), (-5036121959451/5243882080 : ℚ), (2837422845549/5243882080 : ℚ), (85398312249/5243882080 : ℚ), (85398312249/5243882080 : ℚ)],
  ![(-1291545332296581/4163099900960 : ℚ), (954362603474919/4163099900960 : ℚ), (-17931997799964879/120729897127840 : ℚ), (78373600860911121/120729897127840 : ℚ), (3228142602065019/4163099900960 : ℚ), (-1587961859603481/4163099900960 : ℚ), (57219334820214321/120729897127840 : ℚ), (-188072032974269679/120729897127840 : ℚ), (-90188118480740691/120729897127840 : ℚ), (64181015363184309/120729897127840 : ℚ), (-2579623020823791/120729897127840 : ℚ), (16898121480076209/120729897127840 : ℚ), (111987039147863469/120729897127840 : ℚ), (-69285582897651531/120729897127840 : ℚ), (480601515230103/5249125962080 : ℚ), (-9442533744647631/120729897127840 : ℚ)],
  ![(-103822302627/2724541820 : ℚ), (-103822302627/2724541820 : ℚ), (10034284841907/79011712780 : ℚ), (-52992939412593/79011712780 : ℚ), (-103822302627/2724541820 : ℚ), (-103822302627/2724541820 : ℚ), (-39148524464493/79011712780 : ℚ), (121382475401007/79011712780 : ℚ), (757231127253/79011712780 : ℚ), (757231127253/79011712780 : ℚ), (-2302968264297/79011712780 : ℚ), (-15050183251797/79011712780 : ℚ), (-7512118441227/79011712780 : ℚ), (-7512118441227/79011712780 : ℚ), (-212670367599/3435291860 : ℚ), (8522435337723/79011712780 : ℚ)],
  ![(550722/29585 : ℚ), (550722/29585 : ℚ), (-2401347/857965 : ℚ), (-2401347/857965 : ℚ), (-1313133/29585 : ℚ), (-1313133/29585 : ℚ), (20763708/857965 : ℚ), (20763708/857965 : ℚ), (56373189/1715930 : ℚ), (56373189/1715930 : ℚ), (11695209/1715930 : ℚ), (11695209/1715930 : ℚ), (-50934351/1715930 : ℚ), (-50934351/1715930 : ℚ), (-9638931/1715930 : ℚ), (-9638931/1715930 : ℚ)],
  ![(39111/11834 : ℚ), (39111/11834 : ℚ), (8483133/343186 : ℚ), (8483133/343186 : ℚ), (145617/11834 : ℚ), (145617/11834 : ℚ), (-19314933/343186 : ℚ), (-19314933/343186 : ℚ), (1986204/171593 : ℚ), (1986204/171593 : ℚ), (496938/171593 : ℚ), (496938/171593 : ℚ), (-561156/171593 : ℚ), (-561156/171593 : ℚ), (815358/171593 : ℚ), (815358/171593 : ℚ)],
  ![(9/2 : ℚ), (9/2 : ℚ), (-279/58 : ℚ), (-279/58 : ℚ), (9/2 : ℚ), (9/2 : ℚ), (-279/58 : ℚ), (-279/58 : ℚ), (9/58 : ℚ), (9/58 : ℚ), (9/58 : ℚ), (9/58 : ℚ), (9/58 : ℚ), (9/58 : ℚ), (9/58 : ℚ), (9/58 : ℚ)],
  ![(-63/122 : ℚ), (-63/122 : ℚ), (-63/122 : ℚ), (-63/122 : ℚ), (-63/122 : ℚ), (-63/122 : ℚ), (-63/122 : ℚ), (-63/122 : ℚ), (333/122 : ℚ), (333/122 : ℚ), (-207/122 : ℚ), (-207/122 : ℚ), (333/122 : ℚ), (333/122 : ℚ), (-207/122 : ℚ), (-207/122 : ℚ)],
  ![(5607/1952 : ℚ), (-5373/1952 : ℚ), (-20763/56608 : ℚ), (-20763/56608 : ℚ), (5607/1952 : ℚ), (-5373/1952 : ℚ), (-20763/56608 : ℚ), (-20763/56608 : ℚ), (362601/56608 : ℚ), (-274239/56608 : ℚ), (-26811/56608 : ℚ), (-26811/56608 : ℚ), (362601/56608 : ℚ), (-274239/56608 : ℚ), (-26811/56608 : ℚ), (-26811/56608 : ℚ)],
  ![(15903/18788 : ℚ), (15903/18788 : ℚ), (1101321/544852 : ℚ), (-2401299/544852 : ℚ), (15903/18788 : ℚ), (15903/18788 : ℚ), (1101321/544852 : ℚ), (-2401299/544852 : ℚ), (419607/544852 : ℚ), (419607/544852 : ℚ), (883665/544852 : ℚ), (-1345275/544852 : ℚ), (419607/544852 : ℚ), (419607/544852 : ℚ), (883665/544852 : ℚ), (-1345275/544852 : ℚ)]]
def rA : Fin 0 → Finset (Fin 4) := ![]
def r1i : Fin 0 → Fin 16 := ![]
def r2i : Fin 0 → Fin 16 := ![]
def WT : Fin 16 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 16 → Fin 16 → ℚ := ![
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 4) := {0, 1, 2, 3}

/-- The certificate data. -/
def B : GenCert Gr C0 3 15 :=
  GenCert.ofProj Gr C0 15 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b94`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 4) C0 = ancSub Gr (D2 4) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 4), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b94

namespace CertG_b97

def dirM : Fin 4 → Fin 4 → Bool := ![![false, false, true, false], ![false, false, false, false], ![false, false, false, true], ![false, false, false, false]]
def uc1 : Fin 3 → Fin 4 := ![0, 1, 0]
def uc2 : Fin 3 → Fin 4 := ![1, 2, 3]

def Gr : SemiMarkovianGraph (Fin 4) (Fin 3) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T0 : Fin 3 → Fin 3 → ℚ := ![![(1/10 : ℚ), (1/5 : ℚ), (1/5 : ℚ)], ![(3/5 : ℚ), (3/10 : ℚ), (1/2 : ℚ)], ![(1/2 : ℚ), (2/5 : ℚ), (1/10 : ℚ)]]
def T1 : Fin 3 → Fin 3 → ℚ := ![![(3/10 : ℚ), (7/10 : ℚ), (7/10 : ℚ)], ![(9/10 : ℚ), (3/5 : ℚ), (9/10 : ℚ)], ![(4/5 : ℚ), (9/10 : ℚ), (1/2 : ℚ)]]
def T2 : Fin 2 → Fin 3 → ℚ := ![![(1/10 : ℚ), (1/10 : ℚ), (3/5 : ℚ)], ![(4/5 : ℚ), (3/5 : ℚ), (7/10 : ℚ)]]
def T3 : Fin 2 → Fin 3 → ℚ := ![![(7/10 : ℚ), (9/10 : ℚ), (3/10 : ℚ)], ![(9/10 : ℚ), (3/10 : ℚ), (2/5 : ℚ)]]
def g (v : Fin 4) (o : ObsAssign (D2 4)) (y : Fin 3 → Fin 3) : ℚ :=
  if v = 0 then T0 (y 0) (y 2) else if v = 1 then T1 (y 0) (y 1) else if v = 2 then T2 (o 0) (y 1) else if v = 3 then T3 (o 2) (y 2) else (1/2 : ℚ)
def vj : Fin 15 → Fin 4 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 3, 3]
def cell (j : Fin 15) (o : ObsAssign (D2 4)) (y : Fin 3 → Fin 3) : Bool :=
  if j = 0 then decide (y 0 = 0 ∧ y 2 = 0) else if j = 1 then decide (y 0 = 0 ∧ y 2 = 1) else if j = 2 then decide (y 0 = 0 ∧ y 2 = 2) else if j = 3 then decide (y 0 = 1 ∧ y 2 = 0) else if j = 4 then decide (y 0 = 1 ∧ y 2 = 1) else if j = 5 then decide (y 0 = 1 ∧ y 2 = 2) else if j = 6 then decide (y 0 = 2 ∧ y 2 = 0) else if j = 7 then decide (y 0 = 2 ∧ y 2 = 1) else if j = 8 then decide (y 0 = 2 ∧ y 2 = 2) else if j = 9 then decide (y 0 = 0 ∧ y 1 = 0) else if j = 10 then decide (y 0 = 0 ∧ y 1 = 1) else if j = 11 then decide (o 0 = 0 ∧ y 1 = 0) else if j = 12 then decide (o 0 = 1 ∧ y 1 = 0) else if j = 13 then decide (o 2 = 0 ∧ y 2 = 0) else decide (o 2 = 1 ∧ y 2 = 0)
def xs (i : Fin 16) : ObsAssign (D2 4) :=
  fun v => ⟨i.val / 2 ^ (3 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 15 → Fin 16 → ℚ := ![
  ![(1243467401823/816282716375 : ℚ), (-39740139537291/6530261731000 : ℚ), (-1584779307487317/143665758082000 : ℚ), (546815081422683/143665758082000 : ℚ), (-203634827136/48016630375 : ℚ), (23421596257629/6530261731000 : ℚ), (5339707340077323/143665758082000 : ℚ), (-2745490549012677/143665758082000 : ℚ), (18505950440157/13060523462000 : ℚ), (-3208988940579/768266086000 : ℚ), (108052538523957/13060523462000 : ℚ), (-140659273496043/13060523462000 : ℚ), (-5543768564379/768266086000 : ℚ), (79106488975557/13060523462000 : ℚ), (-334821768818643/13060523462000 : ℚ), (345265717161357/13060523462000 : ℚ)],
  ![(21896842768677/1632565432750 : ℚ), (-160852022684667/6530261731000 : ℚ), (66546672585471/143665758082000 : ℚ), (-1354516253354529/143665758082000 : ℚ), (-1564202045739/96033260750 : ℚ), (149213924630373/6530261731000 : ℚ), (-1174110295746849/143665758082000 : ℚ), (4216021630313151/143665758082000 : ℚ), (128459183153109/13060523462000 : ℚ), (-13931448764523/768266086000 : ℚ), (-82501172676291/13060523462000 : ℚ), (83306702003709/13060523462000 : ℚ), (-21164310240123/768266086000 : ℚ), (506959498767909/13060523462000 : ℚ), (157589515492509/13060523462000 : ℚ), (-295802141827491/13060523462000 : ℚ)],
  ![(-50473304545071/3265130865500 : ℚ), (49295165855277/1632565432750 : ℚ), (-47517374262927/71832879041000 : ℚ), (-402783105747927/71832879041000 : ℚ), (3266405635497/192066521500 : ℚ), (-48909451220463/1632565432750 : ℚ), (127548705842913/71832879041000 : ℚ), (1475081687357913/71832879041000 : ℚ), (-74293219977033/6530261731000 : ℚ), (8522533371351/384133043000 : ℚ), (-13586336104233/6530261731000 : ℚ), (27865632565767/6530261731000 : ℚ), (10425356098551/384133043000 : ℚ), (-342820610034633/6530261731000 : ℚ), (38828510500167/6530261731000 : ℚ), (-74519403829833/6530261731000 : ℚ)],
  ![(3486629886789/186578906600 : ℚ), (1415618246289/186578906600 : ℚ), (-94847380859541/2052367972600 : ℚ), (161943510768459/2052367972600 : ℚ), (-5737533893691/186578906600 : ℚ), (-1728315634191/186578906600 : ℚ), (306980684649879/2052367972600 : ℚ), (-311953476122121/2052367972600 : ℚ), (768250061793/93289453300 : ℚ), (960079537293/93289453300 : ℚ), (-24678979911957/93289453300 : ℚ), (29690178995043/93289453300 : ℚ), (23006186226/1371903725 : ℚ), (339058753467/23322363325 : ℚ), (29217847142559/46644726650 : ℚ), (-34818933028941/46644726650 : ℚ)],
  ![(1455769631777/46644726650 : ℚ), (-566497459424/23322363325 : ℚ), (37900987618799/1026183986300 : ℚ), (-47695976257201/1026183986300 : ℚ), (-3279064229863/46644726650 : ℚ), (866229297256/23322363325 : ℚ), (-100402207093081/1026183986300 : ℚ), (105909179830919/1026183986300 : ℚ), (-776993721929/93289453300 : ℚ), (182153655571/93289453300 : ℚ), (16589161168321/93289453300 : ℚ), (-19656944769679/93289453300 : ℚ), (-17138962237/5487614900 : ℚ), (-1332290605529/93289453300 : ℚ), (-38629307729279/93289453300 : ℚ), (46753065832721/93289453300 : ℚ)],
  ![(-499235295593/46644726650 : ℚ), (2607282165157/46644726650 : ℚ), (5568702030871/256545996575 : ℚ), (-5130918453629/256545996575 : ℚ), (944272313167/46644726650 : ℚ), (-5069555076083/46644726650 : ℚ), (-12008102454149/256545996575 : ℚ), (13780820911351/256545996575 : ℚ), (199797150343/46644726650 : ℚ), (-375691276157/46644726650 : ℚ), (4240334692093/46644726650 : ℚ), (-4821191792407/46644726650 : ℚ), (-15658006321/2743807450 : ℚ), (358370841043/46644726650 : ℚ), (-9532850232707/46644726650 : ℚ), (11812743157793/46644726650 : ℚ)],
  ![(-15049447401957/932894533000 : ℚ), (-1576165446291/466447266500 : ℚ), (1329121329221991/20523679726000 : ℚ), (-1809999155328009/20523679726000 : ℚ), (36448810886883/932894533000 : ℚ), (1772116698129/466447266500 : ℚ), (-3678371704095729/20523679726000 : ℚ), (3399300089354271/20523679726000 : ℚ), (-21479855307561/1865789066000 : ℚ), (-12057276807561/1865789066000 : ℚ), (456494617956039/1865789066000 : ℚ), (-555847474043961/1865789066000 : ℚ), (-21296122191261/1865789066000 : ℚ), (-39074572191261/1865789066000 : ℚ), (-1142531107793661/1865789066000 : ℚ), (1361295571206339/1865789066000 : ℚ)],
  ![(-7467176519821/233223633250 : ℚ), (29616876467591/932894533000 : ℚ), (-797096227595083/20523679726000 : ℚ), (1295650762104917/20523679726000 : ℚ), (23133889580699/233223633250 : ℚ), (-71987329130329/932894533000 : ℚ), (2146204376404277/20523679726000 : ℚ), (-2572243485895723/20523679726000 : ℚ), (-9380611692257/1865789066000 : ℚ), (37732280807743/1865789066000 : ℚ), (-308444278049057/1865789066000 : ℚ), (366450449950943/1865789066000 : ℚ), (50657112063343/1865789066000 : ℚ), (-38235137936657/1865789066000 : ℚ), (761626430164543/1865789066000 : ℚ), (-907591355835457/1865789066000 : ℚ)],
  ![(6519849846833/466447266500 : ℚ), (-7292874920323/116611816625 : ℚ), (-232121940024529/10261839863000 : ℚ), (291064807400471/10261839863000 : ℚ), (-23058397719127/466447266500 : ℚ), (18913833688187/116611816625 : ℚ), (445940799361151/10261839863000 : ℚ), (-733671166213849/10261839863000 : ℚ), (7439509293109/932894533000 : ℚ), (-20828226206891/932894533000 : ℚ), (-82015894160291/932894533000 : ℚ), (86707787839709/932894533000 : ℚ), (-19172864644091/932894533000 : ℚ), (34162485355909/932894533000 : ℚ), (185959969106509/932894533000 : ℚ), (-231344477393491/932894533000 : ℚ)],
  ![(8264379/1769000 : ℚ), (8264379/1769000 : ℚ), (5612709/1769000 : ℚ), (5612709/1769000 : ℚ), (-16360101/1769000 : ℚ), (-16360101/1769000 : ℚ), (-7867071/1769000 : ℚ), (-7867071/1769000 : ℚ), (1804887/221125 : ℚ), (1804887/221125 : ℚ), (-2716938/221125 : ℚ), (-2716938/221125 : ℚ), (-10426227/884500 : ℚ), (-10426227/884500 : ℚ), (19249473/884500 : ℚ), (19249473/884500 : ℚ)],
  ![(-303879/1769000 : ℚ), (-303879/1769000 : ℚ), (2347791/1769000 : ℚ), (2347791/1769000 : ℚ), (8399601/1769000 : ℚ), (8399601/1769000 : ℚ), (-93429/1769000 : ℚ), (-93429/1769000 : ℚ), (-1619649/442250 : ℚ), (-1619649/442250 : ℚ), (7424001/442250 : ℚ), (7424001/442250 : ℚ), (6445977/884500 : ℚ), (6445977/884500 : ℚ), (-23229723/884500 : ℚ), (-23229723/884500 : ℚ)],
  ![(333/58 : ℚ), (333/58 : ℚ), (-207/58 : ℚ), (-207/58 : ℚ), (333/58 : ℚ), (333/58 : ℚ), (-207/58 : ℚ), (-207/58 : ℚ), (-63/58 : ℚ), (-63/58 : ℚ), (-63/58 : ℚ), (-63/58 : ℚ), (-63/58 : ℚ), (-63/58 : ℚ), (-63/58 : ℚ), (-63/58 : ℚ)],
  ![(27/61 : ℚ), (27/61 : ℚ), (27/61 : ℚ), (27/61 : ℚ), (27/61 : ℚ), (27/61 : ℚ), (27/61 : ℚ), (27/61 : ℚ), (108/61 : ℚ), (108/61 : ℚ), (-162/61 : ℚ), (-162/61 : ℚ), (108/61 : ℚ), (108/61 : ℚ), (-162/61 : ℚ), (-162/61 : ℚ)],
  ![(55959/12383 : ℚ), (-333399/49532 : ℚ), (59529/99064 : ℚ), (59529/99064 : ℚ), (55959/12383 : ℚ), (-333399/49532 : ℚ), (59529/99064 : ℚ), (59529/99064 : ℚ), (210849/99064 : ℚ), (-213711/99064 : ℚ), (51465/99064 : ℚ), (51465/99064 : ℚ), (210849/99064 : ℚ), (-213711/99064 : ℚ), (51465/99064 : ℚ), (51465/99064 : ℚ)],
  ![(1447/7076 : ℚ), (1447/7076 : ℚ), (150971/77836 : ℚ), (-167449/77836 : ℚ), (1447/7076 : ℚ), (1447/7076 : ℚ), (150971/77836 : ℚ), (-167449/77836 : ℚ), (115/7076 : ℚ), (115/7076 : ℚ), (34567/7076 : ℚ), (-36193/7076 : ℚ), (115/7076 : ℚ), (115/7076 : ℚ), (34567/7076 : ℚ), (-36193/7076 : ℚ)]]
def rA : Fin 0 → Finset (Fin 4) := ![]
def r1i : Fin 0 → Fin 16 := ![]
def r2i : Fin 0 → Fin 16 := ![]
def WT : Fin 16 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 16 → Fin 16 → ℚ := ![
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 4) := {0, 1, 2, 3}

/-- The certificate data. -/
def B : GenCert Gr C0 3 15 :=
  GenCert.ofProj Gr C0 15 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b97`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 4) C0 = ancSub Gr (D2 4) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 4), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b97

namespace CertG_b114

def dirM : Fin 4 → Fin 4 → Bool := ![![false, true, true, false], ![false, false, false, false], ![false, false, false, true], ![false, false, false, false]]
def uc1 : Fin 3 → Fin 4 := ![1, 1, 2]
def uc2 : Fin 3 → Fin 4 := ![2, 3, 3]

def Gr : SemiMarkovianGraph (Fin 4) (Fin 3) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T1 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(1/10 : ℚ), (1/5 : ℚ)], ![(1/5 : ℚ), (3/5 : ℚ)]], ![![(3/10 : ℚ), (1/2 : ℚ)], ![(1/2 : ℚ), (2/5 : ℚ)]]]
def T2 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(1/10 : ℚ), (3/10 : ℚ)], ![(7/10 : ℚ), (7/10 : ℚ)]], ![![(9/10 : ℚ), (3/5 : ℚ)], ![(9/10 : ℚ), (4/5 : ℚ)]]]
def T3 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(9/10 : ℚ), (1/2 : ℚ)], ![(1/10 : ℚ), (1/10 : ℚ)]], ![![(3/5 : ℚ), (4/5 : ℚ)], ![(3/5 : ℚ), (7/10 : ℚ)]]]
def g (v : Fin 4) (o : ObsAssign (D2 4)) (y : Fin 3 → Fin 2) : ℚ :=
  if v = 1 then T1 (o 0) (y 0) (y 1) else if v = 2 then T2 (o 0) (y 0) (y 2) else if v = 3 then T3 (o 2) (y 1) (y 2) else (1/2 : ℚ)
def vj : Fin 14 → Fin 4 := ![1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3]
def cell (j : Fin 14) (o : ObsAssign (D2 4)) (y : Fin 3 → Fin 2) : Bool :=
  if j = 0 then decide (o 0 = 0 ∧ y 0 = 0 ∧ y 1 = 0) else if j = 1 then decide (o 0 = 0 ∧ y 0 = 0 ∧ y 1 = 1) else if j = 2 then decide (o 0 = 0 ∧ y 0 = 1 ∧ y 1 = 0) else if j = 3 then decide (o 0 = 0 ∧ y 0 = 1 ∧ y 1 = 1) else if j = 4 then decide (o 0 = 1 ∧ y 0 = 0 ∧ y 1 = 0) else if j = 5 then decide (o 0 = 1 ∧ y 0 = 0 ∧ y 1 = 1) else if j = 6 then decide (o 0 = 1 ∧ y 0 = 1 ∧ y 1 = 0) else if j = 7 then decide (o 0 = 1 ∧ y 0 = 1 ∧ y 1 = 1) else if j = 8 then decide (o 0 = 0 ∧ y 0 = 0 ∧ y 2 = 0) else if j = 9 then decide (o 0 = 0 ∧ y 0 = 0 ∧ y 2 = 1) else if j = 10 then decide (o 0 = 1 ∧ y 0 = 0 ∧ y 2 = 0) else if j = 11 then decide (o 0 = 1 ∧ y 0 = 0 ∧ y 2 = 1) else if j = 12 then decide (o 2 = 0 ∧ y 1 = 0 ∧ y 2 = 0) else decide (o 2 = 0 ∧ y 1 = 0 ∧ y 2 = 1)
def xs (i : Fin 16) : ObsAssign (D2 4) :=
  fun v => ⟨i.val / 2 ^ (3 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 14 → Fin 16 → ℚ := ![
  ![(-381/1870 : ℚ), (37/10 : ℚ), (80557/1870 : ℚ), (-125243/1870 : ℚ), (7983/1870 : ℚ), (399/110 : ℚ), (-4409/1870 : ℚ), (27791/1870 : ℚ), (91/2244 : ℚ), (-7/132 : ℚ), (-21/374 : ℚ), (7/102 : ℚ), (91/2244 : ℚ), (-7/132 : ℚ), (-21/374 : ℚ), (7/102 : ℚ)],
  ![(-4481/1870 : ℚ), (-63/10 : ℚ), (-72703/1870 : ℚ), (133097/1870 : ℚ), (-8357/1870 : ℚ), (-421/110 : ℚ), (1791/1870 : ℚ), (-30409/1870 : ℚ), (-91/2244 : ℚ), (7/132 : ℚ), (21/374 : ℚ), (-7/102 : ℚ), (-91/2244 : ℚ), (7/132 : ℚ), (21/374 : ℚ), (-7/102 : ℚ)],
  ![(22993/3366 : ℚ), (-41/18 : ℚ), (-4033/374 : ℚ), (50143/3366 : ℚ), (-9443/3366 : ℚ), (-259/198 : ℚ), (13/374 : ℚ), (-15443/3366 : ℚ), (-637/6732 : ℚ), (49/396 : ℚ), (49/374 : ℚ), (-49/306 : ℚ), (-637/6732 : ℚ), (49/396 : ℚ), (49/374 : ℚ), (-49/306 : ℚ)],
  ![(-37547/16830 : ℚ), (619/90 : ℚ), (16051/1870 : ℚ), (-287741/16830 : ℚ), (16921/16830 : ℚ), (-487/990 : ℚ), (-1187/1870 : ℚ), (67117/16830 : ℚ), (637/6732 : ℚ), (-49/396 : ℚ), (-49/374 : ℚ), (49/306 : ℚ), (637/6732 : ℚ), (-49/396 : ℚ), (-49/374 : ℚ), (49/306 : ℚ)],
  ![(39/238 : ℚ), (-3/14 : ℚ), (-27/119 : ℚ), (33/119 : ℚ), (39/238 : ℚ), (-3/14 : ℚ), (-27/119 : ℚ), (33/119 : ℚ), (131/102 : ℚ), (241/42 : ℚ), (2619/34 : ℚ), (-16063/102 : ℚ), (4181/714 : ℚ), (19/6 : ℚ), (-8629/238 : ℚ), (71873/714 : ℚ)],
  ![(-39/238 : ℚ), (3/14 : ℚ), (27/119 : ℚ), (-33/119 : ℚ), (-39/238 : ℚ), (3/14 : ℚ), (27/119 : ℚ), (-33/119 : ℚ), (-641/102 : ℚ), (-451/42 : ℚ), (-1973/34 : ℚ), (18001/102 : ℚ), (-3467/714 : ℚ), (-13/6 : ℚ), (5059/238 : ℚ), (-82583/714 : ℚ)],
  ![(-39/119 : ℚ), (3/7 : ℚ), (54/119 : ℚ), (-66/119 : ℚ), (-39/119 : ℚ), (3/7 : ℚ), (54/119 : ℚ), (-66/119 : ℚ), (158/51 : ℚ), (-122/21 : ℚ), (-1208/17 : ℚ), (7376/51 : ℚ), (-2872/357 : ℚ), (-8/3 : ℚ), (3988/119 : ℚ), (-33436/357 : ℚ)],
  ![(39/119 : ℚ), (-3/7 : ℚ), (-54/119 : ℚ), (66/119 : ℚ), (39/119 : ℚ), (-3/7 : ℚ), (-54/119 : ℚ), (66/119 : ℚ), (199/51 : ℚ), (269/21 : ℚ), (919/17 : ℚ), (-8243/51 : ℚ), (1801/357 : ℚ), (-1/3 : ℚ), (-2441/119 : ℚ), (38077/357 : ℚ)],
  ![(10/3 : ℚ), (10/3 : ℚ), (10 : ℚ), (-50/3 : ℚ), (10/3 : ℚ), (10/3 : ℚ), (10 : ℚ), (-50/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-4/3 : ℚ), (-4/3 : ℚ), (-12 : ℚ), (44/3 : ℚ), (-4/3 : ℚ), (-4/3 : ℚ), (-12 : ℚ), (44/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (10/3 : ℚ), (10/3 : ℚ), (10 : ℚ), (-50/3 : ℚ), (10/3 : ℚ), (10/3 : ℚ), (10 : ℚ), (-50/3 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-4/3 : ℚ), (-4/3 : ℚ), (-12 : ℚ), (44/3 : ℚ), (-4/3 : ℚ), (-4/3 : ℚ), (-12 : ℚ), (44/3 : ℚ)],
  ![(-364/51 : ℚ), (28/3 : ℚ), (168/17 : ℚ), (-616/51 : ℚ), (-364/51 : ℚ), (28/3 : ℚ), (168/17 : ℚ), (-616/51 : ℚ), (260/51 : ℚ), (-20/3 : ℚ), (-120/17 : ℚ), (440/51 : ℚ), (260/51 : ℚ), (-20/3 : ℚ), (-120/17 : ℚ), (440/51 : ℚ)],
  ![(156/17 : ℚ), (-12 : ℚ), (-216/17 : ℚ), (264/17 : ℚ), (156/17 : ℚ), (-12 : ℚ), (-216/17 : ℚ), (264/17 : ℚ), (-208/51 : ℚ), (16/3 : ℚ), (96/17 : ℚ), (-352/51 : ℚ), (-208/51 : ℚ), (16/3 : ℚ), (96/17 : ℚ), (-352/51 : ℚ)]]
def rA : Fin 0 → Finset (Fin 4) := ![]
def r1i : Fin 0 → Fin 16 := ![]
def r2i : Fin 0 → Fin 16 := ![]
def WT : Fin 16 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 16 → Fin 16 → ℚ := ![
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 4) := {1, 2, 3}

/-- The certificate data. -/
def B : GenCert Gr C0 2 14 :=
  GenCert.ofProj Gr C0 14 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b114`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 4) C0 = ancSub Gr (D2 4) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 4), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b114

namespace CertG_b121

def dirM : Fin 4 → Fin 4 → Bool := ![![false, true, false, true], ![false, false, false, false], ![false, false, false, true], ![false, false, false, false]]
def uc1 : Fin 2 → Fin 4 := ![1, 2]
def uc2 : Fin 2 → Fin 4 := ![2, 3]

def Gr : SemiMarkovianGraph (Fin 4) (Fin 2) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T1 : Fin 2 → Fin 2 → ℚ := ![![(1/10 : ℚ), (1/5 : ℚ)], ![(1/5 : ℚ), (3/5 : ℚ)]]
def T2 : Fin 2 → Fin 2 → ℚ := ![![(3/10 : ℚ), (1/2 : ℚ)], ![(1/2 : ℚ), (2/5 : ℚ)]]
def T3 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(1/10 : ℚ), (3/10 : ℚ)], ![(7/10 : ℚ), (7/10 : ℚ)]], ![![(9/10 : ℚ), (3/5 : ℚ)], ![(9/10 : ℚ), (4/5 : ℚ)]]]
def g (v : Fin 4) (o : ObsAssign (D2 4)) (y : Fin 2 → Fin 2) : ℚ :=
  if v = 1 then T1 (o 0) (y 0) else if v = 2 then T2 (y 0) (y 1) else if v = 3 then T3 (o 2) (o 0) (y 1) else (1/2 : ℚ)
def vj : Fin 13 → Fin 4 := ![1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3]
def cell (j : Fin 13) (o : ObsAssign (D2 4)) (y : Fin 2 → Fin 2) : Bool :=
  if j = 0 then decide (o 0 = 0 ∧ y 0 = 0) else if j = 1 then decide (o 0 = 0 ∧ y 0 = 1) else if j = 2 then decide (o 0 = 1 ∧ y 0 = 0) else if j = 3 then decide (o 0 = 1 ∧ y 0 = 1) else if j = 4 then decide (y 0 = 0 ∧ y 1 = 0) else if j = 5 then decide (y 0 = 0 ∧ y 1 = 1) else if j = 6 then decide (y 0 = 1 ∧ y 1 = 0) else if j = 7 then decide (o 2 = 0 ∧ o 0 = 0 ∧ y 1 = 0) else if j = 8 then decide (o 2 = 0 ∧ o 0 = 0 ∧ y 1 = 1) else if j = 9 then decide (o 2 = 0 ∧ o 0 = 1 ∧ y 1 = 0) else if j = 10 then decide (o 2 = 0 ∧ o 0 = 1 ∧ y 1 = 1) else if j = 11 then decide (o 2 = 1 ∧ o 0 = 0 ∧ y 1 = 0) else decide (o 2 = 1 ∧ o 0 = 0 ∧ y 1 = 1)
def xs (i : Fin 16) : ObsAssign (D2 4) :=
  fun v => ⟨i.val / 2 ^ (3 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 13 → Fin 16 → ℚ := ![
  ![(-45/4 : ℚ), (-45/4 : ℚ), (37/4 : ℚ), (37/4 : ℚ), (43/4 : ℚ), (43/4 : ℚ), (-35/4 : ℚ), (-35/4 : ℚ), (4 : ℚ), (4 : ℚ), (39/2 : ℚ), (-121/2 : ℚ), (-9/2 : ℚ), (-9/2 : ℚ), (11 : ℚ), (31 : ℚ)],
  ![(49/4 : ℚ), (49/4 : ℚ), (-33/4 : ℚ), (-33/4 : ℚ), (-47/4 : ℚ), (-47/4 : ℚ), (31/4 : ℚ), (31/4 : ℚ), (-4 : ℚ), (-4 : ℚ), (-39/2 : ℚ), (121/2 : ℚ), (9/2 : ℚ), (9/2 : ℚ), (-11 : ℚ), (-31 : ℚ)],
  ![(12 : ℚ), (12 : ℚ), (-12 : ℚ), (-12 : ℚ), (12 : ℚ), (12 : ℚ), (-12 : ℚ), (-12 : ℚ), (18 : ℚ), (18 : ℚ), (74 : ℚ), (-246 : ℚ), (6 : ℚ), (6 : ℚ), (22 : ℚ), (102 : ℚ)],
  ![(-12 : ℚ), (-12 : ℚ), (12 : ℚ), (12 : ℚ), (-12 : ℚ), (-12 : ℚ), (12 : ℚ), (12 : ℚ), (-17 : ℚ), (-17 : ℚ), (-73 : ℚ), (247 : ℚ), (-7 : ℚ), (-7 : ℚ), (-23 : ℚ), (-103 : ℚ)],
  ![(-27/4 : ℚ), (-27/4 : ℚ), (27/4 : ℚ), (27/4 : ℚ), (-27/4 : ℚ), (-27/4 : ℚ), (27/4 : ℚ), (27/4 : ℚ), (-11 : ℚ), (-11 : ℚ), (-65/2 : ℚ), (175/2 : ℚ), (-5/2 : ℚ), (-5/2 : ℚ), (-24 : ℚ), (-4 : ℚ)],
  ![(4 : ℚ), (4 : ℚ), (-4 : ℚ), (-4 : ℚ), (4 : ℚ), (4 : ℚ), (-4 : ℚ), (-4 : ℚ), (4 : ℚ), (4 : ℚ), (16 : ℚ), (-24 : ℚ), (4 : ℚ), (4 : ℚ), (16 : ℚ), (-24 : ℚ)],
  ![(15/4 : ℚ), (15/4 : ℚ), (-15/4 : ℚ), (-15/4 : ℚ), (15/4 : ℚ), (15/4 : ℚ), (-15/4 : ℚ), (-15/4 : ℚ), (8 : ℚ), (8 : ℚ), (31/2 : ℚ), (-129/2 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ), (7 : ℚ), (27 : ℚ)],
  ![(5101/26 : ℚ), (-1059/26 : ℚ), (-797/26 : ℚ), (-797/26 : ℚ), (-1883/26 : ℚ), (-843/26 : ℚ), (139/26 : ℚ), (139/26 : ℚ), (88/13 : ℚ), (88/13 : ℚ), (-27 : ℚ), (769/13 : ℚ), (241/13 : ℚ), (241/13 : ℚ), (-198/13 : ℚ), (-878/13 : ℚ)],
  ![(-2244/13 : ℚ), (436/13 : ℚ), (360/13 : ℚ), (360/13 : ℚ), (860/13 : ℚ), (340/13 : ℚ), (-56/13 : ℚ), (-56/13 : ℚ), (-84/13 : ℚ), (-84/13 : ℚ), (20 : ℚ), (-620/13 : ℚ), (-220/13 : ℚ), (-220/13 : ℚ), (124/13 : ℚ), (844/13 : ℚ)],
  ![(-11/26 : ℚ), (-11/26 : ℚ), (11/26 : ℚ), (11/26 : ℚ), (-11/26 : ℚ), (-11/26 : ℚ), (11/26 : ℚ), (11/26 : ℚ), (369/26 : ℚ), (-751/26 : ℚ), (11/26 : ℚ), (11/26 : ℚ), (-171/26 : ℚ), (509/26 : ℚ), (11/26 : ℚ), (11/26 : ℚ)],
  ![(2/13 : ℚ), (2/13 : ℚ), (-2/13 : ℚ), (-2/13 : ℚ), (2/13 : ℚ), (2/13 : ℚ), (-2/13 : ℚ), (-2/13 : ℚ), (-138/13 : ℚ), (302/13 : ℚ), (-2/13 : ℚ), (-2/13 : ℚ), (102/13 : ℚ), (-258/13 : ℚ), (-2/13 : ℚ), (-2/13 : ℚ)],
  ![(-3173/68 : ℚ), (-3173/68 : ℚ), (-2595/68 : ℚ), (12285/68 : ℚ), (1315/68 : ℚ), (1315/68 : ℚ), (-1627/68 : ℚ), (-4347/68 : ℚ), (-92/17 : ℚ), (-92/17 : ℚ), (1015/34 : ℚ), (-2825/34 : ℚ), (-745/34 : ℚ), (-745/34 : ℚ), (227/17 : ℚ), (1607/17 : ℚ)],
  ![(853/17 : ℚ), (853/17 : ℚ), (751/17 : ℚ), (-3369/17 : ℚ), (-371/17 : ℚ), (-371/17 : ℚ), (487/17 : ℚ), (1167/17 : ℚ), (88/17 : ℚ), (88/17 : ℚ), (-634/17 : ℚ), (1646/17 : ℚ), (394/17 : ℚ), (394/17 : ℚ), (-328/17 : ℚ), (-1648/17 : ℚ)]]
def rA : Fin 8 → Finset (Fin 4) := ![{2}, {2}, {2}, {2}, {2}, {2}, {2}, {2}]
def r1i : Fin 8 → Fin 16 := ![0, 1, 2, 3, 4, 5, 6, 7]
def r2i : Fin 8 → Fin 16 := ![8, 9, 10, 11, 12, 13, 14, 15]
def WT : Fin 16 → Fin 8 → ℚ := ![
  ![(-1/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (-1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(3/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(3/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (3/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (3/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(3/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(3/16 : ℚ), (0 : ℚ), (1/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (3/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(1/16 : ℚ), (0 : ℚ), (3/16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]
def W0T : Fin 16 → Fin 16 → ℚ := ![
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 4) := {1, 2, 3}

/-- The certificate data. -/
def B : GenCert Gr C0 2 13 :=
  GenCert.ofProj Gr C0 13 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b121`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 4) C0 = ancSub Gr (D2 4) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 4), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 8 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b121

namespace CertG_b122

def dirM : Fin 4 → Fin 4 → Bool := ![![false, true, true, false], ![false, false, true, true], ![false, false, false, false], ![false, false, false, false]]
def uc1 : Fin 3 → Fin 4 := ![1, 2, 1]
def uc2 : Fin 3 → Fin 4 := ![2, 3, 3]

def Gr : SemiMarkovianGraph (Fin 4) (Fin 3) where
  dir x y := dirM x y = true
  decDir _ _ := inferInstance
  uChild₁ := uc1
  uChild₂ := uc2
  uChild_ne := by decide
  acyclic := acyclic_of_lt _ (by decide)

def T1 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(1/10 : ℚ), (1/5 : ℚ)], ![(1/5 : ℚ), (3/5 : ℚ)]], ![![(3/10 : ℚ), (1/2 : ℚ)], ![(1/2 : ℚ), (2/5 : ℚ)]]]
def T2 : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![![(1/10 : ℚ), (3/10 : ℚ)], ![(7/10 : ℚ), (7/10 : ℚ)]], ![![(9/10 : ℚ), (3/5 : ℚ)], ![(9/10 : ℚ), (4/5 : ℚ)]]], ![![![(9/10 : ℚ), (1/2 : ℚ)], ![(1/10 : ℚ), (1/10 : ℚ)]], ![![(3/5 : ℚ), (4/5 : ℚ)], ![(3/5 : ℚ), (7/10 : ℚ)]]]]
def T3 : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![(7/10 : ℚ), (9/10 : ℚ)], ![(3/10 : ℚ), (9/10 : ℚ)]], ![![(3/10 : ℚ), (2/5 : ℚ)], ![(2/5 : ℚ), (1/10 : ℚ)]]]
def g (v : Fin 4) (o : ObsAssign (D2 4)) (y : Fin 3 → Fin 2) : ℚ :=
  if v = 1 then T1 (o 0) (y 0) (y 2) else if v = 2 then T2 (o 1) (o 0) (y 0) (y 1) else if v = 3 then T3 (o 1) (y 1) (y 2) else (1/2 : ℚ)
def vj : Fin 14 → Fin 4 := ![1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3]
def cell (j : Fin 14) (o : ObsAssign (D2 4)) (y : Fin 3 → Fin 2) : Bool :=
  if j = 0 then decide (o 0 = 0 ∧ y 0 = 0 ∧ y 2 = 0) else if j = 1 then decide (o 0 = 0 ∧ y 0 = 0 ∧ y 2 = 1) else if j = 2 then decide (o 0 = 0 ∧ y 0 = 1 ∧ y 2 = 0) else if j = 3 then decide (o 0 = 0 ∧ y 0 = 1 ∧ y 2 = 1) else if j = 4 then decide (o 0 = 1 ∧ y 0 = 0 ∧ y 2 = 0) else if j = 5 then decide (o 0 = 1 ∧ y 0 = 0 ∧ y 2 = 1) else if j = 6 then decide (o 0 = 1 ∧ y 0 = 1 ∧ y 2 = 0) else if j = 7 then decide (o 0 = 1 ∧ y 0 = 1 ∧ y 2 = 1) else if j = 8 then decide (o 1 = 0 ∧ o 0 = 0 ∧ y 0 = 0 ∧ y 1 = 0) else if j = 9 then decide (o 1 = 0 ∧ o 0 = 0 ∧ y 0 = 0 ∧ y 1 = 1) else if j = 10 then decide (o 1 = 0 ∧ o 0 = 1 ∧ y 0 = 0 ∧ y 1 = 0) else if j = 11 then decide (o 1 = 0 ∧ o 0 = 1 ∧ y 0 = 0 ∧ y 1 = 1) else if j = 12 then decide (o 1 = 0 ∧ y 1 = 0 ∧ y 2 = 0) else decide (o 1 = 0 ∧ y 1 = 0 ∧ y 2 = 1)
def xs (i : Fin 16) : ObsAssign (D2 4) :=
  fun v => ⟨i.val / 2 ^ (3 - v.val) % 2, Nat.mod_lt _ (by decide)⟩
def LamT : Fin 14 → Fin 16 → ℚ := ![
  ![(8 : ℚ), (8 : ℚ), (8 : ℚ), (8 : ℚ), (-118 : ℚ), (62 : ℚ), (22 : ℚ), (2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-20/3 : ℚ), (-20/3 : ℚ), (-20/3 : ℚ), (-20/3 : ℚ), (340/3 : ℚ), (-200/3 : ℚ), (-20 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-3 : ℚ), (-3 : ℚ), (-3 : ℚ), (-3 : ℚ), (93 : ℚ), (-47 : ℚ), (-47 : ℚ), (13 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(11/3 : ℚ), (11/3 : ℚ), (11/3 : ℚ), (11/3 : ℚ), (-271/3 : ℚ), (149/3 : ℚ), (43 : ℚ), (-17 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-31/3 : ℚ), (-31/3 : ℚ), (-31/3 : ℚ), (-31/3 : ℚ), (-229/3 : ℚ), (-29/3 : ℚ), (491/3 : ℚ), (-109/3 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (13/3 : ℚ), (13/3 : ℚ), (13/3 : ℚ), (13/3 : ℚ), (127/3 : ℚ), (-73/3 : ℚ), (-353/3 : ℚ), (247/3 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (46/3 : ℚ), (46/3 : ℚ), (46/3 : ℚ), (46/3 : ℚ), (154/3 : ℚ), (74/3 : ℚ), (-566/3 : ℚ), (154/3 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-22/3 : ℚ), (-22/3 : ℚ), (-22/3 : ℚ), (-22/3 : ℚ), (-58/3 : ℚ), (22/3 : ℚ), (422/3 : ℚ), (-298/3 : ℚ)],
  ![(-3682/111 : ℚ), (-12862/111 : ℚ), (-10342/111 : ℚ), (2678/111 : ℚ), (109052/111 : ℚ), (-60688/111 : ℚ), (-9036/37 : ℚ), (984/37 : ℚ), (192/37 : ℚ), (-48/37 : ℚ), (192/37 : ℚ), (-48/37 : ℚ), (-552/37 : ℚ), (408/37 : ℚ), (-552/37 : ℚ), (408/37 : ℚ)],
  ![(16078/333 : ℚ), (43618/333 : ℚ), (27178/333 : ℚ), (-11882/333 : ℚ), (-331448/333 : ℚ), (177772/333 : ℚ), (28144/111 : ℚ), (-1916/111 : ℚ), (-192/37 : ℚ), (48/37 : ℚ), (-192/37 : ℚ), (48/37 : ℚ), (552/37 : ℚ), (-408/37 : ℚ), (552/37 : ℚ), (-408/37 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (139/24 : ℚ), (-7/8 : ℚ), (-127/8 : ℚ), (353/8 : ℚ), (587/8 : ℚ), (-319/24 : ℚ), (-1093/8 : ℚ), (347/8 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-97/24 : ℚ), (21/8 : ℚ), (61/8 : ℚ), (-419/8 : ℚ), (-641/8 : ℚ), (157/24 : ℚ), (1199/8 : ℚ), (-241/8 : ℚ)],
  ![(-576/37 : ℚ), (144/37 : ℚ), (-576/37 : ℚ), (144/37 : ℚ), (1656/37 : ℚ), (-1224/37 : ℚ), (1656/37 : ℚ), (-1224/37 : ℚ), (512/37 : ℚ), (-128/37 : ℚ), (512/37 : ℚ), (-128/37 : ℚ), (-1472/37 : ℚ), (1088/37 : ℚ), (-1472/37 : ℚ), (1088/37 : ℚ)],
  ![(512/37 : ℚ), (-128/37 : ℚ), (512/37 : ℚ), (-128/37 : ℚ), (-1472/37 : ℚ), (1088/37 : ℚ), (-1472/37 : ℚ), (1088/37 : ℚ), (-192/37 : ℚ), (48/37 : ℚ), (-192/37 : ℚ), (48/37 : ℚ), (552/37 : ℚ), (-408/37 : ℚ), (552/37 : ℚ), (-408/37 : ℚ)]]
def rA : Fin 0 → Finset (Fin 4) := ![]
def r1i : Fin 0 → Fin 16 := ![]
def r2i : Fin 0 → Fin 16 := ![]
def WT : Fin 16 → Fin 0 → ℚ := fun _ => ![]
def W0T : Fin 16 → Fin 16 → ℚ := ![
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]

/-- The block. -/
def C0 : Finset (Fin 4) := {1, 2, 3}

/-- The certificate data. -/
def B : GenCert Gr C0 2 14 :=
  GenCert.ofProj Gr C0 14 g vj cell (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide)

/-- **Certified R4′ sufficiency for `b122`** (exact, kernel-checked certificate). -/
theorem realisable : linT Gr (D2 4) C0 = ancSub Gr (D2 4) C0 ∧ ∃ ρ > 0,
    ∀ M₁ : CausalModel Gr (D2 4), ‖M₁.Q C0 - B.toParam.F 0‖ < ρ → LinRealisable M₁ C0 :=
  B.certify 0 rA (fun i => xs (r1i i)) (fun i => xs (r2i i))
    (by unfold SemiMarkovianGraph.IsAncestralIn; decide +kernel)
    (by decide +kernel)
    (fun j o => LamT j (enc o)) (fun o i => WT (enc o) i) (fun o o₃ => W0T (enc o) (enc o₃))
    (by decide +kernel)

end CertG_b122

end R4
end Realisability
end GenericID
end Causality
