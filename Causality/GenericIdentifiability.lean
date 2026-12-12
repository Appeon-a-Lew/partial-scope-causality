import Causality.PartialScopeCompleteness
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination

/-!
# Generic (almost-everywhere) identifiability on fixed finite domains

Track 3 of the partial-scope identifiability programme.

## Main results
* `PinnedAt`: the target is uniquely determined by the inputs at a given model `M₁`
  (pointwise identifiability; generic identifiability = pinned on a Zariski-dense open set).
* `linear_section_transfer`: general sound rule.  If, for every positive model, the inputs
  determine a linear system `b = C h` and a functional `c` with target `τ = c ⬝ h`, and at `M₁`
  the functional `c` lies in the row space of `C`, then `τ` is pinned at `M₁`.
* `left_inverse_transfer`: special case `A = K f` with `K` left invertible at `M₁`
  (generalises `phase_generic_identifiable_of_left_inv` to arbitrary graphs / inputs).
* `no_left_inverse_of_bottleneck`: if `K = A * B` factors through an index type of cardinality
  `< |κ|` (a "vertex cut" of small domain size), then `K` has no left inverse.
* Reduced coordinates on `phaseGraph` (`phaseK`, `phaseP`, `phaseA`, `phase_reduced`): every
  input and the target are polynomials in `K(w,t) = P(t | w)`, `P(w)` and the cross-world c-factor
  `A(w,t,s) = Q[{W,S}] = P(W = w, S_{T=t} = s)`.
* `phase_not_pinned_of_ker`: if `K` has a nonzero kernel vector supported on non-constant
  columns (and `|S| ≥ 2`), the target `Q[{S}]` is NOT pinned at `M₁` (explicit witness `M₂` with
  latent `U := W`).
* `phase_not_pinned_of_card_lt`: on `phaseGraph` with `|W| < |T|`, `|S| ≥ 2`, the target is NOT
  pinned at ANY positive model whose `P(T | W)` has no constant column (Zariski-open dense).
* `phase_pinned_iff_left_inv` / `phase_generic_dichotomy`: exact pointwise characterisation
  (pinned ⟺ `K` left-invertible) and the generic dichotomy `|T| ≤ |W|` vs `|W| < |T|` for
  `phaseInputs = {P(T,S), P(W,T), P_W(S)}`.
* `joint23_core`, `phase_plusWS_pinned_of_minors`: class (3) — with the extra input `P(W,S)`,
  at `|W| = 2`, `|T| = 3` the target IS pinned whenever the three `2 × 2` minors of `K` are
  nonzero, although `K` has no left inverse (a genuinely joint linear system).
-/

open scoped BigOperators

namespace Causality
namespace GenericID

open PartialScope GeneralizedQ

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- The target `Q(X, Y)` is *pinned* at the model `M₁` by the inputs `𝒟`: every positive model
agreeing with `M₁` on all inputs agrees with `M₁` on the target. -/
def PinnedAt (G : SemiMarkovianGraph V U) (D : ObsDomain V)
    (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V) (M₁ : CausalModel G D) : Prop :=
  ∀ M₂ : CausalModel G D, M₂.IsPositive →
    (∀ p ∈ 𝒟, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs) →
    ∀ obs, M₁.QXY X Y obs = M₂.QXY X Y obs

/-- A model functional is *input-determined* if any two positive models agreeing on the inputs
have the same value. -/
def InputDetermined {α : Type*} (G : SemiMarkovianGraph V U) (D : ObsDomain V)
    (𝒟 : Finset (Finset V × Finset V)) (F : CausalModel G D → α) : Prop :=
  ∀ M₁ M₂ : CausalModel G D, M₁.IsPositive → M₂.IsPositive →
    (∀ p ∈ 𝒟, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs) → F M₁ = F M₂

lemma inputDetermined_QXY {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {𝒟 : Finset (Finset V × Finset V)} {p : Finset V × Finset V} (hp : p ∈ 𝒟) :
    InputDetermined G D 𝒟 (fun M => M.QXY p.1 p.2) := by
  intro M₁ M₂ _ _ heq
  funext obs
  exact heq p hp obs

/-! ### Part 1: General sound transfer rules -/

section Transfer

variable {G : SemiMarkovianGraph V U} {D : ObsDomain V} {𝒟 : Finset (Finset V × Finset V)}

/-- **Linear-section transfer rule (sound, arbitrary graphs and inputs).**
Suppose that for every positive model `M` there is a (possibly unidentified) vector `h M`,
an input-determined linear system `b M = C M · h M`, and an input-determined functional `c M`
with `τ M = c M · h M`.  If at `M₁` the functional `c M₁` lies in the row space of `C M₁`
(`c M₁ = λᵀ C M₁`), then `τ` is pinned at `M₁`. -/
theorem linear_section_transfer {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : CausalModel G D → ι → κ → ℝ) (b : CausalModel G D → ι → ℝ)
    (h : CausalModel G D → κ → ℝ) (c : CausalModel G D → κ → ℝ) (τ : CausalModel G D → ℝ)
    (hC : InputDetermined G D 𝒟 C) (hb : InputDetermined G D 𝒟 b) (hc : InputDetermined G D 𝒟 c)
    (hsys : ∀ M : CausalModel G D, M.IsPositive → ∀ i, b M i = ∑ k, C M i k * h M k)
    (htgt : ∀ M : CausalModel G D, M.IsPositive → τ M = ∑ k, c M k * h M k)
    {M₁ M₂ : CausalModel G D} (hpos₁ : M₁.IsPositive) (hpos₂ : M₂.IsPositive)
    (heq : ∀ p ∈ 𝒟, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs)
    (lam : ι → ℝ) (hlam : ∀ k, c M₁ k = ∑ i, lam i * C M₁ i k) :
    τ M₁ = τ M₂ := by
  have hC' := hC M₁ M₂ hpos₁ hpos₂ heq
  have hb' := hb M₁ M₂ hpos₁ hpos₂ heq
  have hc' := hc M₁ M₂ hpos₁ hpos₂ heq
  have key : ∀ M : CausalModel G D, M.IsPositive → C M = C M₁ → b M = b M₁ → c M = c M₁ →
      τ M = ∑ i, lam i * b M₁ i := by
    intro M hM hCM hbM hcM
    rw [htgt M hM, hcM]
    simp_rw [hlam, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hbM, hsys M hM i, hCM, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [key M₁ hpos₁ rfl rfl rfl, key M₂ hpos₂ hC'.symm hb'.symm hc'.symm]

/-- **Left-inverse transfer rule (sound, arbitrary graphs and inputs).**
If for every positive model an input-determined table `A` factors as `A = K · f` through an
input-determined matrix `K` (rows `ι`, columns `κ`), and `K M₁` has a left inverse `L`, then
the whole table `f` is pinned at `M₁`. -/
theorem left_inverse_transfer {ι κ σ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (K : CausalModel G D → ι → κ → ℝ) (A : CausalModel G D → ι → σ → ℝ)
    (f : CausalModel G D → κ → σ → ℝ)
    (hK : InputDetermined G D 𝒟 K) (hA : InputDetermined G D 𝒟 A)
    (hfac : ∀ M : CausalModel G D, M.IsPositive → ∀ i s, A M i s = ∑ k, K M i k * f M k s)
    {M₁ M₂ : CausalModel G D} (hpos₁ : M₁.IsPositive) (hpos₂ : M₂.IsPositive)
    (heq : ∀ p ∈ 𝒟, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs)
    (L : κ → ι → ℝ) (hL : ∀ k k', ∑ i, L k i * K M₁ i k' = if k = k' then 1 else 0) :
    ∀ k s, f M₁ k s = f M₂ k s := by
  intro k₀ s
  have hcK : InputDetermined G D 𝒟 (fun _ : CausalModel G D => fun k : κ => if k₀ = k then (1 : ℝ) else 0) :=
    fun _ _ _ _ _ => rfl
  have := linear_section_transfer (𝒟 := 𝒟) K (fun M i => A M i s) (fun M k => f M k s)
    (fun _ k => if k₀ = k then (1 : ℝ) else 0) (fun M => f M k₀ s) hK
    (fun M₁ M₂ h₁ h₂ he => by funext i; show A M₁ i s = A M₂ i s; rw [hA M₁ M₂ h₁ h₂ he]) hcK
    (fun M hM i => hfac M hM i s)
    (fun M _ => by simp [Finset.sum_ite_eq])
    hpos₁ hpos₂ heq (L k₀) (fun k => (hL k₀ k).symm)
  exact this

/-- Corollary: if the target table is a re-indexing of `f`, the target is pinned at `M₁`. -/
theorem pinned_of_left_inverse {ι κ σ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {X Y : Finset V}
    (K : CausalModel G D → ι → κ → ℝ) (A : CausalModel G D → ι → σ → ℝ)
    (f : CausalModel G D → κ → σ → ℝ)
    (hK : InputDetermined G D 𝒟 K) (hA : InputDetermined G D 𝒟 A)
    (hfac : ∀ M : CausalModel G D, M.IsPositive → ∀ i s, A M i s = ∑ k, K M i k * f M k s)
    (kx : ObsAssign D → κ) (sx : ObsAssign D → σ)
    (htgt : ∀ M : CausalModel G D, M.IsPositive → ∀ obs, M.QXY X Y obs = f M (kx obs) (sx obs))
    {M₁ : CausalModel G D} (hpos₁ : M₁.IsPositive)
    (L : κ → ι → ℝ) (hL : ∀ k k', ∑ i, L k i * K M₁ i k' = if k = k' then 1 else 0) :
    PinnedAt G D 𝒟 X Y M₁ := by
  intro M₂ hpos₂ heq obs
  rw [htgt M₁ hpos₁, htgt M₂ hpos₂]
  exact left_inverse_transfer K A f hK hA hfac hpos₁ hpos₂ heq L hL _ _

end Transfer

/-! ### Part 2: Cardinality obstruction — bottlenecks forbid left inverses -/

/-- **Bottleneck obstruction.** If `K = A * B` factors through an index type `μ` with
`|μ| < |κ|` (e.g. `P(T | W) = P(M | W) · P(T | M)` for a mediator `M` with a small domain),
then `K` admits no left inverse. Hence the left-inverse rule can only apply when the generic
rank of `K`, bounded by the minimal product of domain sizes over vertex cuts, is `|κ|`. -/
theorem no_left_inverse_of_bottleneck {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] (A : Matrix ι μ ℝ) (B : Matrix μ κ ℝ)
    (hcard : Fintype.card μ < Fintype.card κ) :
    ¬ ∃ L : Matrix κ ι ℝ, L * (A * B) = 1 := by
  rintro ⟨L, hL⟩
  have h1 : (L * (A * B)).rank ≤ Fintype.card μ := by
    calc (L * (A * B)).rank ≤ (A * B).rank := Matrix.rank_mul_le_right _ _
      _ ≤ B.rank := Matrix.rank_mul_le_right _ _
      _ ≤ Fintype.card μ := Matrix.rank_le_card_height B
  rw [hL, Matrix.rank_one] at h1
  omega

/-! ### Part 3: The generic dichotomy on `phaseGraph` -/

section PhaseDichotomy

/-- A small positive scaling: for a strictly positive `f` and any `g` on a finite type there is
`ε > 0` with `ε * |g i| < f i` for all `i`. -/
lemma exists_pos_mul_abs_lt {ι : Type*} [Fintype ι] (f g : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε * |g i| < f i := by
  by_cases hι : Nonempty ι
  · have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
    let m := Finset.univ.inf' hne (fun i => f i / (|g i| + 1))
    have hm : 0 < m := (Finset.lt_inf'_iff _).2 (fun i _ => div_pos (hf i) (by positivity))
    refine ⟨m, hm, fun i => ?_⟩
    have hle : m ≤ f i / (|g i| + 1) := Finset.inf'_le _ (Finset.mem_univ i)
    have h1 : m * |g i| ≤ f i / (|g i| + 1) * |g i| :=
      mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    have h2 : f i / (|g i| + 1) * |g i| < f i := by
      have hpos : 0 < |g i| + 1 := by positivity
      rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
      nlinarith [hf i, abs_nonneg (g i)]
    linarith
  · exact ⟨1, one_pos, fun i => (hι ⟨i⟩).elim⟩

/-- A wide real matrix (`|m| < |n|`) has a nonzero kernel vector. -/
lemma exists_ne_zero_kernel {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (K : m → n → ℝ) (h : Fintype.card m < Fintype.card n) :
    ∃ x : n → ℝ, x ≠ 0 ∧ ∀ i, ∑ j, K i j * x j = 0 := by
  have hker : LinearMap.ker (Matrix.mulVecLin (Matrix.of K)) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_fintype_fun_eq_card] using h)
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hker
  refine ⟨x, hx0, fun i => ?_⟩
  have := congrFun (LinearMap.mem_ker.1 hx) i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using this

variable {D : ObsDomain (Fin 3)}

/-- A canonical base assignment (all coordinates fixed by choice). -/
noncomputable def phaseBase (D : ObsDomain (Fin 3)) : ObsAssign D :=
  fun v => Classical.choice (D.nonempty v)

/-- The transition matrix `K(w, t) = P(T = t | W = w) = Q[{T}](w, t)` of a model on `phaseGraph`. -/
noncomputable def phaseK (M : CausalModel phaseGraph D) : Matrix (D.Dom 0) (D.Dom 1) ℝ :=
  Matrix.of fun w t =>
    M.Q ({1} : Finset (Fin 3)) (Function.update (Function.update (phaseBase D) 0 w) 1 t)

lemma phase_Q1_eq_K (M : CausalModel phaseGraph D) (o : ObsAssign D) :
    M.Q ({1} : Finset (Fin 3)) o = phaseK M (o 0) (o 1) := by
  unfold phaseK
  simp only [Matrix.of_apply]
  apply M.Q_depends_on_set_and_pa {1}
  · intro v hv; rw [Finset.mem_singleton.mp hv]; simp
  · intro v hv w hw
    rw [Finset.mem_singleton.mp hv] at hw
    have hw0 : w = 0 := by fin_cases w <;> simp [phaseGraph] at hw ⊢
    subst hw0
    rw [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1), Function.update_self]

/-- **Generic identifiability side of the dichotomy.** If the transition matrix `P(T | W)` of `M₁`
has a left inverse (possible only when `|T| ≤ |W|`, see `phase_card_le_of_left_inv`), the target
`Q[{S}] = Q({S}, {W, T})` is pinned at `M₁` by `phaseInputs`. -/
theorem phase_pinned_of_left_inv {M₁ : CausalModel phaseGraph D} (hpos₁ : M₁.IsPositive)
    (L : Matrix (D.Dom 1) (D.Dom 0) ℝ) (hL : L * phaseK M₁ = 1) :
    PinnedAt phaseGraph D phaseInputs ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) M₁ := by
  intro M₂ hpos₂ heq obs
  have hcompl : ({0, 1} : Finset (Fin 3)) = Finset.univ \ ({2} : Finset (Fin 3)) := by decide
  rw [hcompl, M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl]
  apply phase_generic_identifiable_of_left_inv hpos₁ hpos₂ heq obs (fun w => L (obs 1) w)
  intro t
  have hrow := congrFun (congrFun hL (obs 1)) t
  simp only [Matrix.mul_apply, Matrix.one_apply] at hrow
  have hK : ∀ w, M₁.Q ({1} : Finset (Fin 3)) (Function.update (Function.update obs 0 w) 1 t) =
      phaseK M₁ w t := by
    intro w
    rw [phase_Q1_eq_K, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1), Function.update_self,
      Function.update_self]
  simp_rw [hK, hrow]
  by_cases h : t = obs 1
  · simp [h]
  · simp [h, Ne.symm h]

/-- A left inverse of `P(T | W)` forces `|T| ≤ |W|` (rank bottleneck through `W`). -/
theorem phase_card_le_of_left_inv (M : CausalModel phaseGraph D)
    (L : Matrix (D.Dom 1) (D.Dom 0) ℝ) (hL : L * phaseK M = 1) :
    Fintype.card (D.Dom 1) ≤ Fintype.card (D.Dom 0) := by
  have h1 : (L * phaseK M).rank ≤ Fintype.card (D.Dom 0) :=
    le_trans (Matrix.rank_mul_le_right _ _) (Matrix.rank_le_card_height _)
  rwa [hL, Matrix.rank_one] at h1

/-- The c-factor `A(w, t, s) = Q[{W, S}](w, s | t) = P(W = w, S_{T = t} = s)` (cross-world joint). -/
noncomputable def phaseA (M : CausalModel phaseGraph D) (w : D.Dom 0) (t : D.Dom 1) (s : D.Dom 2) : ℝ :=
  M.Q ({0, 2} : Finset (Fin 3))
    (Function.update (Function.update (Function.update (phaseBase D) 0 w) 1 t) 2 s)

/-- The marginal `P(W = w) = Q[{W}](w)`. -/
noncomputable def phaseP (M : CausalModel phaseGraph D) (w : D.Dom 0) : ℝ :=
  M.Q ({0} : Finset (Fin 3)) (Function.update (phaseBase D) 0 w)

lemma phase_Q02_eq_A (M : CausalModel phaseGraph D) (o : ObsAssign D) :
    M.Q ({0, 2} : Finset (Fin 3)) o = phaseA M (o 0) (o 1) (o 2) := by
  unfold phaseA
  apply M.Q_depends_on_set_and_pa {0, 2}
  · intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv2
    · rw [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1), Function.update_self]
    · rw [Finset.mem_singleton.mp hv2, Function.update_self]
  · intro v hv w hw
    rcases Finset.mem_insert.mp hv with rfl | hv2
    · exfalso; fin_cases w <;> simp [phaseGraph] at hw
    · rw [Finset.mem_singleton.mp hv2] at hw
      have hw1 : w = 1 := by fin_cases w <;> simp [phaseGraph] at hw ⊢
      subst hw1
      rw [Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), Function.update_self]

lemma phase_Q0_eq_P (M : CausalModel phaseGraph D) (o : ObsAssign D) :
    M.Q ({0} : Finset (Fin 3)) o = phaseP M (o 0) := by
  unfold phaseP
  apply M.Q_depends_on_set_and_pa {0}
  · intro v hv; rw [Finset.mem_singleton.mp hv, Function.update_self]
  · intro v hv w hw
    rw [Finset.mem_singleton.mp hv] at hw
    exfalso; fin_cases w <;> simp [phaseGraph] at hw

lemma phase_sum_K (M : CausalModel phaseGraph D) (w : D.Dom 0) :
    ∑ t, phaseK M w t = 1 := by
  have hs := M.sum_Q_sink (C := ({1} : Finset (Fin 3))) (w := 1) (by decide)
    (fun c hc => by have hc1 := Finset.mem_singleton.mp hc; subst hc1; simp [phaseGraph])
    (Function.update (phaseBase D) 0 w)
  rw [show ({1} : Finset (Fin 3)).erase 1 = ∅ from by decide, M.Q_empty] at hs
  simpa [phaseK] using hs

lemma phase_sum_P (M : CausalModel phaseGraph D) : ∑ w, phaseP M w = 1 := by
  have hs := M.sum_Q_sink (C := ({0} : Finset (Fin 3))) (w := 0) (by decide)
    (fun c hc => by have hc1 := Finset.mem_singleton.mp hc; subst hc1; simp [phaseGraph])
    (phaseBase D)
  rw [show ({0} : Finset (Fin 3)).erase 0 = ∅ from by decide, M.Q_empty] at hs
  simpa [phaseP] using hs

lemma phase_sum_A (M : CausalModel phaseGraph D) (w : D.Dom 0) (t : D.Dom 1) :
    ∑ s, phaseA M w t s = phaseP M w := by
  have hs := M.sum_Q_sink (C := ({0, 2} : Finset (Fin 3))) (w := 2) (by decide)
    (fun c hc => by fin_cases c <;> simp [phaseGraph] at hc ⊢)
    (Function.update (Function.update (phaseBase D) 0 w) 1 t)
  rw [show ({0, 2} : Finset (Fin 3)).erase 2 = {0} from by decide, phase_Q0_eq_P,
    Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1), Function.update_self] at hs
  simpa [phaseA] using hs

/-- **Reduced coordinates on `phaseGraph`.** Every model's inputs and target are polynomials in
`P(w)`, `K(w,t) = P(t | w)` and the c-factor `A(w,t,s) = Q[{W,S}]`. -/
lemma phase_reduced (M : CausalModel phaseGraph D) (o : ObsAssign D) :
    M.QXY ({2} : Finset (Fin 3)) ({0} : Finset (Fin 3)) o =
      ∑ t, phaseK M (o 0) t * ∑ w, phaseA M w t (o 2) ∧
    M.QXY ({0, 1} : Finset (Fin 3)) ∅ o = phaseP M (o 0) * phaseK M (o 0) (o 1) ∧
    M.QXY ({1, 2} : Finset (Fin 3)) ∅ o = ∑ w, phaseK M w (o 1) * phaseA M w (o 1) (o 2) ∧
    M.Q ({2} : Finset (Fin 3)) o = ∑ w, phaseA M w (o 1) (o 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := phase_equations M o
  have hQ2 : ∀ o' : ObsAssign D, M.Q ({2} : Finset (Fin 3)) o' = ∑ w, phaseA M w (o' 1) (o' 2) := by
    intro o'
    rw [← (phase_equations M o').2.2.2]
    apply Finset.sum_congr rfl; intro w _
    rw [phase_Q02_eq_A, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
  refine ⟨?_, ?_, ?_, hQ2 o⟩
  · rw [h1]; apply Finset.sum_congr rfl; intro t _
    rw [phase_Q1_eq_K, hQ2, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
  · rw [h2, phase_Q0_eq_P, phase_Q1_eq_K]
  · rw [h3]; apply Finset.sum_congr rfl; intro w _
    rw [phase_Q1_eq_K, phase_Q02_eq_A, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]

/-- `∑ₓ f x * (if x = a then p else if x = b then q else 0) = f a * p + f b * q` for `a ≠ b`. -/
lemma sum_mul_ite_two {α : Type*} [Fintype α] [DecidableEq α] {a b : α} (hab : a ≠ b)
    (p q : ℝ) (f : α → ℝ) :
    ∑ x, f x * (if x = a then p else if x = b then q else 0) = f a * p + f b * q := by
  have h : ∀ x, f x * (if x = a then p else if x = b then q else 0) =
      (if x = a then f a * p else 0) + (if x = b then f b * q else 0) := by
    intro x
    by_cases hxa : x = a
    · subst hxa; simp [hab]
    · by_cases hxb : x = b
      · subst hxb; simp [hxa]
      · simp [hxa, hxb]
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Non-identifiability from a realisable kernel direction (`phase_not_pinned_of_ker`).**
Let `M₁` be positive, `|S| ≥ 2`, and suppose the transition matrix `K = P(T | W)` has a nonzero
kernel vector `δF` (`∑_t K(w,t) δF(t) = 0` for all `w`) whose support avoids constant columns of
`K`.  Then the target `Q[{S}] = Q({S}, {W, T})` is NOT pinned at `M₁` by
`phaseInputs = {P(T,S), P(W,T), P_W(S)}`.

Witness: `M₂` with latent `U := W` (`p(w | u) = [w = u]`, `p(u) = P₁(u)`), the same `K`, and
`A₂ = A₁ + ε c(s) δX(w, t)`, where for each `t` the vector `δX(·, t)` is supported on two values
`w₀, w₁` with `K(w₀,t) ≠ K(w₁,t)` and solves `∑_w δX(w,t) = δF(t)`, `∑_w K(w,t) δX(w,t) = 0`
(so `P(T,S)` is unchanged and `P_W(S)` changes by `K δF = 0`), while `Q[{S}]` moves by `ε δF`. -/
theorem phase_not_pinned_of_ker {M₁ : CausalModel phaseGraph D} (hpos₁ : M₁.IsPositive)
    (hS : 2 ≤ Fintype.card (D.Dom 2))
    (hkerv : ∃ δF : D.Dom 1 → ℝ, δF ≠ 0 ∧ (∀ w, ∑ t, phaseK M₁ w t * δF t = 0) ∧
      (∀ t, δF t ≠ 0 → ∃ w w' : D.Dom 0, phaseK M₁ w t ≠ phaseK M₁ w' t)) :
    ¬ PinnedAt phaseGraph D phaseInputs ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) M₁ := by
  intro hpin
  set K := phaseK M₁ with hKdef
  set A := phaseA M₁ with hAdef
  set P := phaseP M₁ with hPdef
  have hPpos : ∀ w, 0 < P w := fun w => M₁.Q_pos_of_isPositive hpos₁ _ _
  have hApos : ∀ w t s, 0 < A w t s := fun w t s => M₁.Q_pos_of_isPositive hpos₁ _ _
  have hKpos : ∀ w t, 0 < K w t := fun w t => M₁.Q_pos_of_isPositive hpos₁ _ _
  obtain ⟨δF, hδF0, hker, hsupp⟩ := hkerv
  obtain ⟨tstar, htstar⟩ := Function.ne_iff.mp hδF0
  have hpair : ∀ t, ∃ w w' : D.Dom 0, δF t ≠ 0 → K w t ≠ K w' t := by
    intro t
    by_cases h : δF t = 0
    · exact ⟨Classical.arbitrary _, Classical.arbitrary _, fun h' => absurd h h'⟩
    · obtain ⟨w, w', hne⟩ := hsupp t h
      exact ⟨w, w', fun _ => hne⟩
  choose w₀ w₁ hw using hpair
  let p : D.Dom 1 → ℝ := fun t => δF t * K (w₁ t) t / (K (w₁ t) t - K (w₀ t) t)
  let q : D.Dom 1 → ℝ := fun t => -(δF t * K (w₀ t) t / (K (w₁ t) t - K (w₀ t) t))
  let δX : D.Dom 0 → D.Dom 1 → ℝ := fun u t =>
    if u = w₀ t then p t else if u = w₁ t then q t else 0
  have hδX_zero : ∀ t, δF t = 0 → ∀ u, δX u t = 0 := by
    intro t h u; simp only [δX, p, q, h, zero_mul, zero_div, neg_zero]; split_ifs <;> rfl
  have hδX_sum : ∀ t, ∑ u, δX u t = δF t := by
    intro t
    by_cases h : δF t = 0
    · rw [h]; exact Finset.sum_eq_zero (fun u _ => hδX_zero t h u)
    have hden : K (w₁ t) t - K (w₀ t) t ≠ 0 := sub_ne_zero.mpr (Ne.symm (hw t h))
    have hw01 : w₀ t ≠ w₁ t := fun he => hw t h (by rw [he])
    have := sum_mul_ite_two hw01 (p t) (q t) (fun _ => (1 : ℝ))
    simp only [one_mul] at this
    rw [this]; simp only [p, q]; field_simp [hden]; ring
  have hδX_K : ∀ t, ∑ u, K u t * δX u t = 0 := by
    intro t
    by_cases h : δF t = 0
    · exact Finset.sum_eq_zero (fun u _ => by rw [hδX_zero t h u, mul_zero])
    have hden : K (w₁ t) t - K (w₀ t) t ≠ 0 := sub_ne_zero.mpr (Ne.symm (hw t h))
    have hw01 : w₀ t ≠ w₁ t := fun he => hw t h (by rw [he])
    rw [sum_mul_ite_two hw01 (p t) (q t) (fun u => K u t)]
    simp only [p, q]; field_simp [hden]; ring
  -- two distinct values of S
  obtain ⟨s₀, s₁, hs01⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card (D.Dom 2))
  let c : D.Dom 2 → ℝ := fun s => if s = s₀ then 1 else if s = s₁ then -1 else 0
  have hc_sum : ∑ s, c s = 0 := by
    have := sum_mul_ite_two hs01 (1 : ℝ) (-1) (fun _ => (1 : ℝ))
    simp only [one_mul] at this; simp only [c]; rw [this]; ring
  have hc_abs : ∀ s, |c s| ≤ 1 := by
    intro s; simp only [c]; split_ifs <;> norm_num
  -- small perturbation size
  obtain ⟨ε, hε, hεlt⟩ := exists_pos_mul_abs_lt (fun x : D.Dom 0 × D.Dom 1 × D.Dom 2 => A x.1 x.2.1 x.2.2)
    (fun x => δX x.1 x.2.1) (fun x => hApos _ _ _)
  have hA₂pos : ∀ u t s, 0 < A u t s + ε * c s * δX u t := by
    intro u t s
    have h1 := hεlt (u, t, s)
    have h2 : |ε * c s * δX u t| ≤ ε * |δX u t| := by
      rw [abs_mul, abs_mul, abs_of_pos hε]
      have hx : 0 ≤ ε * |δX u t| := mul_nonneg hε.le (abs_nonneg _)
      have hre : ε * |c s| * |δX u t| = |c s| * (ε * |δX u t|) := by ring
      rw [hre]
      calc |c s| * (ε * |δX u t|) ≤ 1 * (ε * |δX u t|) := mul_le_mul_of_nonneg_right (hc_abs s) hx
        _ = ε * |δX u t| := one_mul _
    have h3 := neg_abs_le (ε * c s * δX u t)
    simp only at h1
    linarith
  have hnum : ∀ u t, ∑ s, (A u t s + ε * c s * δX u t) = P u := by
    intro u t
    rw [Finset.sum_add_distrib, phase_sum_A]
    have : ∑ s, ε * c s * δX u t = (∑ s, c s) * (ε * δX u t) := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro s _; ring
    rw [this, hc_sum, zero_mul, add_zero]
  let pS : D.Dom 2 → D.Dom 1 → D.Dom 0 → ℝ := fun s t u => (A u t s + ε * c s * δX u t) / P u
  have hpS_pos : ∀ s t u, 0 < pS s t u := fun s t u => div_pos (hA₂pos u t s) (hPpos u)
  let M₂ : CausalModel phaseGraph D :=
    { DomU := fun _ => D.Dom 0
      finU := fun _ => inferInstance
      decU := fun _ => inferInstance
      nonemptyU := fun _ => inferInstance
      pU := fun _ u => P u
      pU_nonneg := fun _ u => le_of_lt (hPpos u)
      pU_sum_one := fun _ => phase_sum_P M₁
      pV := fun v obs lat =>
        match v with
        | ⟨0, _⟩ => if obs 0 = lat () then 1 else 0
        | ⟨1, _⟩ => K (obs 0) (obs 1)
        | ⟨2, _⟩ => pS (obs 2) (obs 1) (lat ())
      pV_nonneg := fun v obs lat => by
        fin_cases v
        · dsimp only; split_ifs <;> norm_num
        · exact le_of_lt (hKpos _ _)
        · exact le_of_lt (hpS_pos _ _ _)
      pV_local := fun v o₁ o₂ l₁ l₂ hv hdir hlat => by
        fin_cases v
        · have hv' : o₁ 0 = o₂ 0 := hv
          have hu := hlat () (by simp [phaseGraph, SemiMarkovianGraph.uHasChild])
          dsimp only; rw [hv', hu]
        · have hv' : o₁ 1 = o₂ 1 := hv
          have h0 := hdir 0 (by simp [phaseGraph])
          dsimp only; rw [hv', h0]
        · have hv' : o₁ 2 = o₂ 2 := hv
          have h1 := hdir 1 (by simp [phaseGraph])
          have hu := hlat () (by simp [phaseGraph, SemiMarkovianGraph.uHasChild])
          dsimp only; rw [hv', h1, hu]
      pV_sum_one := fun v obs lat => by
        fin_cases v
        · rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl]
          simp only [Function.update_self]
          rw [Finset.sum_ite_eq' Finset.univ (lat ()) (fun _ => (1 : ℝ))]
          simp
        · rw [show (⟨1, by omega⟩ : Fin 3) = 1 from rfl]
          simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)]
          exact phase_sum_K M₁ (obs 0)
        · rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]
          simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
          simp only [pS]
          rw [← Finset.sum_div, hnum, div_self (ne_of_gt (hPpos _))] }
  have hsumU : ∀ f : (Unit → D.Dom 0) → ℝ, ∑ lat : (Unit → D.Dom 0), f lat = ∑ u, f (fun _ => u) := by
    intro f
    exact Fintype.sum_equiv (Equiv.funUnique Unit (D.Dom 0)) f (fun u => f (fun _ => u))
      (fun g => congr_arg f (funext fun x => by cases x; rfl))
  -- closed forms for M₂
  have hQ1₂ : ∀ o, M₂.Q ({1} : Finset (Fin 3)) o = K (o 0) (o 1) := by
    intro o; unfold CausalModel.Q
    simp only [Finset.prod_singleton, Fintype.prod_unique, hsumU, M₂]
    rw [← Finset.mul_sum, phase_sum_P, mul_one]
  have hQ0₂ : ∀ o, M₂.Q ({0} : Finset (Fin 3)) o = P (o 0) := by
    intro o; unfold CausalModel.Q
    simp only [Finset.prod_singleton, Fintype.prod_unique, hsumU, M₂]
    simp
  have hQ02₂ : ∀ o, M₂.Q ({0, 2} : Finset (Fin 3)) o =
      A (o 0) (o 1) (o 2) + ε * c (o 2) * δX (o 0) (o 1) := by
    intro o; unfold CausalModel.Q
    simp only [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2), Fintype.prod_unique, hsumU, M₂]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [pS]; field_simp [ne_of_gt (hPpos (o 0))]
  have hK₂ : phaseK M₂ = K := by
    ext w t; rw [show phaseK M₂ w t = M₂.Q ({1} : Finset (Fin 3))
      (Function.update (Function.update (phaseBase D) 0 w) 1 t) from rfl, hQ1₂,
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1), Function.update_self, Function.update_self]
  have hP₂ : ∀ w, phaseP M₂ w = P w := by
    intro w; rw [show phaseP M₂ w = M₂.Q ({0} : Finset (Fin 3))
      (Function.update (phaseBase D) 0 w) from rfl, hQ0₂, Function.update_self]
  have hA₂ : ∀ w t s, phaseA M₂ w t s = A w t s + ε * c s * δX w t := by
    intro w t s; rw [show phaseA M₂ w t s = M₂.Q ({0, 2} : Finset (Fin 3))
      (Function.update (Function.update (Function.update (phaseBase D) 0 w) 1 t) 2 s) from rfl, hQ02₂]
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1), Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
  -- M₂ is positive
  have hpos₂ : M₂.IsPositive := by
    intro o
    unfold CausalModel.Pobs CausalModel.Q
    apply Finset.sum_pos'
    · intro lat _
      apply mul_nonneg
      · apply Finset.prod_nonneg; intro v _; exact M₂.pV_nonneg v o lat
      · apply Finset.prod_nonneg; intro u _; exact M₂.pU_nonneg u (lat u)
    · refine ⟨fun _ => o 0, Finset.mem_univ _, ?_⟩
      apply mul_pos
      · rw [Fin.prod_univ_three]
        simp only [M₂]
        simp only [Fin.isValue, ite_true]
        refine mul_pos (mul_pos one_pos (hKpos _ _)) (hpS_pos _ _ _)
      · rw [Fintype.prod_unique]; exact hPpos _
  -- inputs agree
  have hagree : ∀ pr ∈ phaseInputs, ∀ obs, M₁.QXY pr.1 pr.2 obs = M₂.QXY pr.1 pr.2 obs := by
    intro pr hpr obs
    simp only [phaseInputs, Finset.mem_insert, Finset.mem_singleton] at hpr
    rcases hpr with rfl | rfl | rfl
    · rw [(phase_reduced M₁ obs).2.2.1, (phase_reduced M₂ obs).2.2.1, hK₂]
      simp_rw [hA₂, mul_add, Finset.sum_add_distrib]
      have : ∑ w, K w (obs 1) * (ε * c (obs 2) * δX w (obs 1)) =
          ε * c (obs 2) * ∑ w, K w (obs 1) * δX w (obs 1) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro w _; ring
      rw [this, hδX_K, mul_zero, add_zero]
    · rw [(phase_reduced M₁ obs).2.1, (phase_reduced M₂ obs).2.1, hK₂, hP₂]
    · rw [(phase_reduced M₁ obs).1, (phase_reduced M₂ obs).1, hK₂]
      simp_rw [hA₂, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
      have : ∑ t, K (obs 0) t * ∑ w, ε * c (obs 2) * δX w t =
          ε * c (obs 2) * ∑ t, K (obs 0) t * δF t := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _
        rw [← Finset.mul_sum, hδX_sum]; ring
      rw [this, hker, mul_zero, add_zero]
  -- yet the targets differ
  let ostar : ObsAssign D :=
    Function.update (Function.update (phaseBase D) 1 tstar) 2 s₀
  have hdiff := hpin M₂ hpos₂ hagree ostar
  have hcompl : ({0, 1} : Finset (Fin 3)) = Finset.univ \ ({2} : Finset (Fin 3)) := by decide
  rw [hcompl, M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl, (phase_reduced M₁ ostar).2.2.2,
    (phase_reduced M₂ ostar).2.2.2] at hdiff
  simp_rw [hA₂, Finset.sum_add_distrib] at hdiff
  have h1 : ostar 1 = tstar := by
    simp only [ostar, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), Function.update_self]
  have h2 : ostar 2 = s₀ := by simp only [ostar, Function.update_self]
  rw [h1, h2] at hdiff
  have h3 : ∑ w, ε * c s₀ * δX w tstar = ε * δF tstar := by
    rw [← Finset.mul_sum, hδX_sum]; simp [c]
  rw [h3] at hdiff
  have : ε * δF tstar = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (ne_of_gt hε)
  · exact htstar h

/-- **`phase_not_pinned_of_card_lt`.** If `|W| < |T|` and `|S| ≥ 2`, the target is NOT pinned at
any positive model whose transition matrix `P(T | W)` has no constant column (a Zariski-open
dense condition on the observable `P(W, T)` as soon as `|W| ≥ 2`). -/
theorem phase_not_pinned_of_card_lt {M₁ : CausalModel phaseGraph D} (hpos₁ : M₁.IsPositive)
    (hcard : Fintype.card (D.Dom 0) < Fintype.card (D.Dom 1))
    (hS : 2 ≤ Fintype.card (D.Dom 2))
    (hcol : ∀ t : D.Dom 1, ∃ w w' : D.Dom 0, phaseK M₁ w t ≠ phaseK M₁ w' t) :
    ¬ PinnedAt phaseGraph D phaseInputs ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) M₁ := by
  obtain ⟨δF, hδF0, hker⟩ := exists_ne_zero_kernel (fun w t => phaseK M₁ w t) hcard
  exact phase_not_pinned_of_ker hpos₁ hS ⟨δF, hδF0, hker, fun t _ => hcol t⟩

/-- An injective real matrix has a left inverse. -/
lemma exists_left_inv_of_ker_trivial {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (K : Matrix m n ℝ) (h : ∀ x : n → ℝ, Matrix.mulVec K x = 0 → x = 0) :
    ∃ L : Matrix n m ℝ, L * K = 1 := by
  have hker : LinearMap.ker (Matrix.mulVecLin K) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx; exact h x (by simpa using hx)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.mulVecLin K) hker
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have h1 : LinearMap.toMatrix' (g ∘ₗ Matrix.mulVecLin K) = LinearMap.toMatrix' g * K := by
    rw [LinearMap.toMatrix'_comp, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
  rw [← h1, hg, LinearMap.toMatrix'_id]

/-- **Exact pointwise characterisation on `phaseGraph` (`phase_pinned_iff_left_inv`).**
For a positive model `M₁` with `|S| ≥ 2` whose transition matrix `K = P(T | W)` has no constant
column, the target `Q[{S}]` is pinned by `phaseInputs` **iff** `K` has a left inverse
(equivalently `ker K = 0`). -/
theorem phase_pinned_iff_left_inv {M₁ : CausalModel phaseGraph D} (hpos₁ : M₁.IsPositive)
    (hS : 2 ≤ Fintype.card (D.Dom 2))
    (hcol : ∀ t : D.Dom 1, ∃ w w' : D.Dom 0, phaseK M₁ w t ≠ phaseK M₁ w' t) :
    PinnedAt phaseGraph D phaseInputs ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) M₁ ↔
      ∃ L : Matrix (D.Dom 1) (D.Dom 0) ℝ, L * phaseK M₁ = 1 := by
  constructor
  · intro hpin
    apply exists_left_inv_of_ker_trivial
    intro x hx
    by_contra hx0
    apply phase_not_pinned_of_ker hpos₁ hS ⟨x, hx0, fun w => ?_, fun t _ => hcol t⟩ hpin
    have := congrFun hx w
    simpa [Matrix.mulVec, dotProduct] using this
  · rintro ⟨L, hL⟩
    exact phase_pinned_of_left_inv hpos₁ L hL

/-- **Generic dichotomy on `phaseGraph` (`phase_generic_dichotomy`).**
Fix any finite domains with `|S| ≥ 2`, and let `M₁` be positive with no constant column in
`K = P(T | W)` (generic).  Then
1. if `|W| < |T|`: the target `Q[{S}]` is NOT pinned at `M₁` (so it is generically
   non-identifiable: non-identifiable on a dense open set of models);
2. if `|T| ≤ |W|`: the target is pinned at `M₁` iff `K` is left-invertible, i.e. outside the
   proper algebraic subset where all `|T| × |T|` minors of `K` vanish (generic identifiability);
3. in all cases pinning forces `|T| ≤ |W|`. -/
theorem phase_generic_dichotomy {M₁ : CausalModel phaseGraph D} (hpos₁ : M₁.IsPositive)
    (hS : 2 ≤ Fintype.card (D.Dom 2))
    (hcol : ∀ t : D.Dom 1, ∃ w w' : D.Dom 0, phaseK M₁ w t ≠ phaseK M₁ w' t) :
    (Fintype.card (D.Dom 0) < Fintype.card (D.Dom 1) →
      ¬ PinnedAt phaseGraph D phaseInputs ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) M₁) ∧
    (Fintype.card (D.Dom 1) ≤ Fintype.card (D.Dom 0) →
      (PinnedAt phaseGraph D phaseInputs ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) M₁ ↔
        ∃ L : Matrix (D.Dom 1) (D.Dom 0) ℝ, L * phaseK M₁ = 1)) ∧
    (PinnedAt phaseGraph D phaseInputs ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) M₁ →
      Fintype.card (D.Dom 1) ≤ Fintype.card (D.Dom 0)) := by
  refine ⟨fun hlt => phase_not_pinned_of_card_lt hpos₁ hlt hS hcol,
    fun _ => phase_pinned_iff_left_inv hpos₁ hS hcol, fun hpin => ?_⟩
  obtain ⟨L, hL⟩ := (phase_pinned_iff_left_inv hpos₁ hS hcol).mp hpin
  exact phase_card_le_of_left_inv M₁ L hL

end PhaseDichotomy

/-! ### Part 4: Class (3) — a joint linear system at `|W| = 2`, `|T| = 3` -/

variable {D : ObsDomain (Fin 3)}

/-- Algebraic core of the `(|W|, |T|) = (2, 3)` joint linear system.  The 6 unknowns
`x_t = δA(w₀,t)`, `y_t = δA(w₁,t)` satisfy the homogeneous equations coming from
`P(T,S)` (`a_t x_t + b_t y_t = 0`), `P(W,S)` (`∑_t a_t x_t = 0`) and `P_W(S)`
(`∑_t a_t (x_t + y_t) = 0`, `∑_t b_t (x_t + y_t) = 0`); the determinant is
`-(a₀b₁ - a₁b₀)(a₀b₂ - a₂b₀)(a₁b₂ - a₂b₁)` (certificate: adjugate rows, found with sympy). -/
lemma joint23_core (a0 a1 a2 b0 b1 b2 x0 x1 x2 y0 y1 y2 : ℝ)
    (h01 : a0*b1 - a1*b0 ≠ 0) (h02 : a0*b2 - a2*b0 ≠ 0) (h12 : a1*b2 - a2*b1 ≠ 0)
    (E0 : a0*x0 + b0*y0 = 0) (E1 : a1*x1 + b1*y1 = 0) (E2 : a2*x2 + b2*y2 = 0)
    (E3 : a0*x0 + a1*x1 + a2*x2 = 0)
    (E4 : a0*(x0+y0) + a1*(x1+y1) + a2*(x2+y2) = 0)
    (E5 : b0*(x0+y0) + b1*(x1+y1) + b2*(x2+y2) = 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ y0 = 0 ∧ y1 = 0 ∧ y2 = 0 := by
  have hd : (-((a0*b1 - a1*b0)*(a0*b2 - a2*b0)*(a1*b2 - a2*b1))) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h01 h02) h12)
  have hx0 : (-((a0*b1 - a1*b0)*(a0*b2 - a2*b0)*(a1*b2 - a2*b1))) * x0 = 0 := by
    linear_combination (-(a1*b2 - a2*b1)*(a0*b1*b2 - a1*a2*b0)) * E0 + (a1*b0*(a2 - b2)*(a1*b2 - a2*b1)) * E1 + (a2*b0*(a1 - b1)*(a1*b2 - a2*b1)) * E2 + (-b0*(a1 - b1)*(a2 - b2)*(a1*b2 - a2*b1)) * E3 + (b0*b1*b2*(a1*b2 - a2*b1)) * E4 + (-a1*a2*b0*(a1*b2 - a2*b1)) * E5
  have hx1 : (-((a0*b1 - a1*b0)*(a0*b2 - a2*b0)*(a1*b2 - a2*b1))) * x1 = 0 := by
    linear_combination (-a0*b1*(a2 - b2)*(a0*b2 - a2*b0)) * E0 + (-(a0*b2 - a2*b0)*(a0*a2*b1 - a1*b0*b2)) * E1 + (-a2*b1*(a0 - b0)*(a0*b2 - a2*b0)) * E2 + (b1*(a0 - b0)*(a2 - b2)*(a0*b2 - a2*b0)) * E3 + (-b0*b1*b2*(a0*b2 - a2*b0)) * E4 + (a0*a2*b1*(a0*b2 - a2*b0)) * E5
  have hx2 : (-((a0*b1 - a1*b0)*(a0*b2 - a2*b0)*(a1*b2 - a2*b1))) * x2 = 0 := by
    linear_combination (a0*b2*(a1 - b1)*(a0*b1 - a1*b0)) * E0 + (a1*b2*(a0 - b0)*(a0*b1 - a1*b0)) * E1 + ((a0*b1 - a1*b0)*(a0*a1*b2 - a2*b0*b1)) * E2 + (-b2*(a0 - b0)*(a1 - b1)*(a0*b1 - a1*b0)) * E3 + (b0*b1*b2*(a0*b1 - a1*b0)) * E4 + (-a0*a1*b2*(a0*b1 - a1*b0)) * E5
  have hy0 : (-((a0*b1 - a1*b0)*(a0*b2 - a2*b0)*(a1*b2 - a2*b1))) * y0 = 0 := by
    linear_combination (-(a1*b2 - a2*b1)*(a0*a1*a2 - a0*a1*b2 - a0*a2*b1 + a1*a2*b0)) * E0 + (-a0*a1*(a2 - b2)*(a1*b2 - a2*b1)) * E1 + (-a0*a2*(a1 - b1)*(a1*b2 - a2*b1)) * E2 + (a0*(a1 - b1)*(a2 - b2)*(a1*b2 - a2*b1)) * E3 + (-a0*b1*b2*(a1*b2 - a2*b1)) * E4 + (a0*a1*a2*(a1*b2 - a2*b1)) * E5
  have hy1 : (-((a0*b1 - a1*b0)*(a0*b2 - a2*b0)*(a1*b2 - a2*b1))) * y1 = 0 := by
    linear_combination (a0*a1*(a2 - b2)*(a0*b2 - a2*b0)) * E0 + ((a0*b2 - a2*b0)*(a0*a1*a2 - a0*a1*b2 + a0*a2*b1 - a1*a2*b0)) * E1 + (a1*a2*(a0 - b0)*(a0*b2 - a2*b0)) * E2 + (-a1*(a0 - b0)*(a2 - b2)*(a0*b2 - a2*b0)) * E3 + (a1*b0*b2*(a0*b2 - a2*b0)) * E4 + (-a0*a1*a2*(a0*b2 - a2*b0)) * E5
  have hy2 : (-((a0*b1 - a1*b0)*(a0*b2 - a2*b0)*(a1*b2 - a2*b1))) * y2 = 0 := by
    linear_combination (-a0*a2*(a1 - b1)*(a0*b1 - a1*b0)) * E0 + (-a1*a2*(a0 - b0)*(a0*b1 - a1*b0)) * E1 + (-(a0*b1 - a1*b0)*(a0*a1*a2 + a0*a1*b2 - a0*a2*b1 - a1*a2*b0)) * E2 + (a2*(a0 - b0)*(a1 - b1)*(a0*b1 - a1*b0)) * E3 + (-a2*b0*b1*(a0*b1 - a1*b0)) * E4 + (a0*a1*a2*(a0*b1 - a1*b0)) * E5
  exact ⟨(mul_eq_zero.mp hx0).resolve_left hd, (mul_eq_zero.mp hx1).resolve_left hd,
    (mul_eq_zero.mp hx2).resolve_left hd, (mul_eq_zero.mp hy0).resolve_left hd,
    (mul_eq_zero.mp hy1).resolve_left hd, (mul_eq_zero.mp hy2).resolve_left hd⟩

/-- Reduced form of the extra input `P(W, S) = ∑_t K(w,t) A(w,t,s)`. -/
lemma phase_PWS_reduced (M : CausalModel phaseGraph D) (o : ObsAssign D) :
    M.QXY ({0, 2} : Finset (Fin 3)) ∅ o = ∑ t, phaseK M (o 0) t * phaseA M (o 0) t (o 2) := by
  have hQ012 : ∀ o', M.Q Finset.univ o' =
      M.Q ({1} : Finset (Fin 3)) o' * M.Q ({0, 2} : Finset (Fin 3)) o' := by
    intro o'
    have hu : ({1} : Finset (Fin 3)) ∪ {0, 2} = Finset.univ := by decide
    rw [← hu]
    exact M.Q_union_of_no_cross_confounder (by decide)
      (fun _ ⟨⟨a, ha, hua⟩, _⟩ => by
        have ha1 : a = 1 := Finset.mem_singleton.mp ha
        subst ha1; simp [phaseGraph, SemiMarkovianGraph.uHasChild] at hua) o'
  rw [M.QXY_eq_sumOver]
  have hset : Finset.univ \ (({0, 2} : Finset (Fin 3)) ∪ ∅) = insert 1 ∅ := by decide
  rw [Finset.sdiff_empty, hset, CausalModel.sumOver_insert (by simp), CausalModel.sumOver_empty]
  apply Finset.sum_congr rfl; intro t _
  rw [hQ012, phase_Q1_eq_K, phase_Q02_eq_A, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]

/-- **Joint-linear-system identifiability (class 3) at `|W| = 2`, `|T| = 3`.**
With inputs `phaseInputs ∪ {P(W, S)}`, at every positive `M₁` whose `2 × 3` transition matrix
`K = P(T | W)` has all three `2 × 2` minors nonzero (a Zariski-open dense condition), the whole
c-factor `A = Q[{W,S}]` and hence the target `Q[{S}]` are pinned — although `K` has NO left inverse
(`|T| > |W|`, cf. `phase_card_le_of_left_inv`), and `phaseInputs` alone do not pin the target
whenever additionally no column of `K` is constant (`phase_not_pinned_of_card_lt`; nonzero minors
alone do not exclude a constant column).  The extra row constraints from `P(W,S)` close the
system. -/
theorem phase_plusWS_pinned_of_minors {w₀ w₁ : D.Dom 0} {t₀ t₁ t₂ : D.Dom 1}
    (hW : ∀ w, w = w₀ ∨ w = w₁) (hw : w₀ ≠ w₁)
    (hT : ∀ t, t = t₀ ∨ t = t₁ ∨ t = t₂) (h01 : t₀ ≠ t₁) (h02 : t₀ ≠ t₂) (h12 : t₁ ≠ t₂)
    {M₁ : CausalModel phaseGraph D} (hpos₁ : M₁.IsPositive)
    (hm01 : phaseK M₁ w₀ t₀ * phaseK M₁ w₁ t₁ - phaseK M₁ w₀ t₁ * phaseK M₁ w₁ t₀ ≠ 0)
    (hm02 : phaseK M₁ w₀ t₀ * phaseK M₁ w₁ t₂ - phaseK M₁ w₀ t₂ * phaseK M₁ w₁ t₀ ≠ 0)
    (hm12 : phaseK M₁ w₀ t₁ * phaseK M₁ w₁ t₂ - phaseK M₁ w₀ t₂ * phaseK M₁ w₁ t₁ ≠ 0) :
    PinnedAt phaseGraph D (insert (({0, 2} : Finset (Fin 3)), (∅ : Finset (Fin 3))) phaseInputs)
      ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) M₁ := by
  intro M₂ hpos₂ heq obs
  have heq' : ∀ pr ∈ phaseInputs, ∀ o, M₁.QXY pr.1 pr.2 o = M₂.QXY pr.1 pr.2 o :=
    fun pr hpr => heq pr (Finset.mem_insert_of_mem hpr)
  have hWS : ∀ o, M₁.QXY ({0, 2} : Finset (Fin 3)) ∅ o = M₂.QXY ({0, 2} : Finset (Fin 3)) ∅ o :=
    heq ((({0, 2} : Finset (Fin 3))), (∅ : Finset (Fin 3))) (Finset.mem_insert_self _ _)
  have hTS := heq' ({1, 2}, ∅) (by simp [phaseInputs])
  have hWT := heq' ({0, 1}, ∅) (by simp [phaseInputs])
  have hdoWS := heq' ({2}, {0}) (by simp [phaseInputs])
  -- point with prescribed coordinates
  let mk : D.Dom 0 → D.Dom 1 → D.Dom 2 → ObsAssign D := fun w t s =>
    Function.update (Function.update (Function.update (phaseBase D) 0 w) 1 t) 2 s
  have mk0 : ∀ w t s, mk w t s 0 = w := fun w t s => by
    simp only [mk, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1), Function.update_self]
  have mk1 : ∀ w t s, mk w t s 1 = t := fun w t s => by
    simp only [mk, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), Function.update_self]
  have mk2 : ∀ w t s, mk w t s 2 = s := fun w t s => by simp only [mk, Function.update_self]
  -- K and P agree
  have hPK : ∀ w t, phaseP M₁ w * phaseK M₁ w t = phaseP M₂ w * phaseK M₂ w t := by
    intro w t
    have := hWT (mk w t (obs 2))
    rwa [(phase_reduced M₁ _).2.1, (phase_reduced M₂ _).2.1, mk0, mk1] at this
  have hP : ∀ w, phaseP M₁ w = phaseP M₂ w := by
    intro w
    have h1 : ∑ t, phaseP M₁ w * phaseK M₁ w t = ∑ t, phaseP M₂ w * phaseK M₂ w t :=
      Finset.sum_congr rfl (fun t _ => hPK w t)
    rwa [← Finset.mul_sum, ← Finset.mul_sum, phase_sum_K, phase_sum_K, mul_one, mul_one] at h1
  have hK : ∀ w t, phaseK M₂ w t = phaseK M₁ w t := by
    intro w t
    have hpw : phaseP M₁ w ≠ 0 := ne_of_gt (M₁.Q_pos_of_isPositive hpos₁ _ _)
    have := hPK w t
    rw [hP w] at this
    rw [← hP w] at this
    exact (mul_left_cancel₀ hpw this).symm
  -- sums over the two values of W and three values of T
  have hsumW : ∀ f : D.Dom 0 → ℝ, ∑ w, f w = f w₀ + f w₁ := by
    intro f
    have : (Finset.univ : Finset (D.Dom 0)) = {w₀, w₁} := by
      ext w; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; exact hW w
    rw [this, Finset.sum_pair hw]
  have hsumT : ∀ f : D.Dom 1 → ℝ, ∑ t, f t = f t₀ + f t₁ + f t₂ := by
    intro f
    have : (Finset.univ : Finset (D.Dom 1)) = {t₀, t₁, t₂} := by
      ext t; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; exact hT t
    rw [this, Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12, add_assoc]
  -- the target reduces to `∑_w A(w, t, s)`
  have hcompl : ({0, 1} : Finset (Fin 3)) = Finset.univ \ ({2} : Finset (Fin 3)) := by decide
  rw [hcompl, M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl, (phase_reduced M₁ obs).2.2.2,
    (phase_reduced M₂ obs).2.2.2]
  set s := obs 2
  set K := phaseK M₁
  let x : D.Dom 1 → ℝ := fun t => phaseA M₂ w₀ t s - phaseA M₁ w₀ t s
  let y : D.Dom 1 → ℝ := fun t => phaseA M₂ w₁ t s - phaseA M₁ w₁ t s
  -- equations
  have eTS : ∀ t, K w₀ t * x t + K w₁ t * y t = 0 := by
    intro t
    have := hTS (mk w₀ t s)
    rw [(phase_reduced M₁ _).2.2.1, (phase_reduced M₂ _).2.2.1, mk1, mk2, hsumW, hsumW,
      hK, hK] at this
    simp only [x, y]; linarith
  have eWS : K w₀ t₀ * x t₀ + K w₀ t₁ * x t₁ + K w₀ t₂ * x t₂ = 0 := by
    have := hWS (mk w₀ t₀ s)
    rw [phase_PWS_reduced, phase_PWS_reduced, mk0, mk2, hsumT, hsumT, hK, hK, hK] at this
    simp only [x]; linarith
  have edo : ∀ w, K w t₀ * (x t₀ + y t₀) + K w t₁ * (x t₁ + y t₁) + K w t₂ * (x t₂ + y t₂) = 0 := by
    intro w
    have := hdoWS (mk w t₀ s)
    rw [(phase_reduced M₁ _).1, (phase_reduced M₂ _).1, mk0, mk2, hsumT, hsumT, hK, hK, hK,
      hsumW, hsumW, hsumW, hsumW, hsumW, hsumW] at this
    simp only [x, y]; linarith
  obtain ⟨hx0, hx1, hx2, hy0, hy1, hy2⟩ := joint23_core (K w₀ t₀) (K w₀ t₁) (K w₀ t₂)
    (K w₁ t₀) (K w₁ t₁) (K w₁ t₂) (x t₀) (x t₁) (x t₂) (y t₀) (y t₁) (y t₂) hm01 hm02 hm12
    (eTS t₀) (eTS t₁) (eTS t₂) eWS (edo w₀) (edo w₁)
  rw [hsumW, hsumW]
  have key : ∀ t, x t = 0 → y t = 0 →
      phaseA M₁ w₀ t s + phaseA M₁ w₁ t s = phaseA M₂ w₀ t s + phaseA M₂ w₁ t s := by
    intro t hx hy; simp only [x, y] at hx hy; linarith
  rcases hT (obs 1) with h | h | h <;> rw [h]
  · exact key _ hx0 hy0
  · exact key _ hx1 hy1
  · exact key _ hx2 hy2

end GenericID
end Causality
