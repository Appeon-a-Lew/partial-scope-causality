import Causality.Graph
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Structural Equation Models (SEMs), Q-Functions, and Identifiability Definitions

This file defines:
- `CausalModel G DomV`: finite-domain positive/general SEMs compatible with a semi-Markovian graph `G`.
- `CausalModel.IsPositive`: strict positivity `P(v) > 0` for all `v` (`𝕄⁺(G)` in Kivva et al. 2022).
- `CausalModel.Q S obs`: the c-factor `Q[S](v) = P_{V \ S}(s)` of Tian & Pearl (2003) / Huang & Valtorta (2008).
- `CausalModel.QXY X Y obs`: the generalized interventional query `Q(X, Y) = P_Y(X)` where `X ∪ Y ⊆ V`
  is not necessarily the whole set `V`.
- `Identifiable`, `QIdentifiable` (Huang & Valtorta 2008).
- `GIdentifiable`, `QGIdentifiable` (Kivva et al. 2022, with and without positivity).
- `PGIdentifiable`, `QPGIdentifiable` (Partial-scope general identifiability from `{Q(X_i, Y_i)}`).
-/

open scoped BigOperators

namespace Causality

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- Specification of finite nonempty domains for observed variables `V`. -/
structure ObsDomain (V : Type) where
  Dom : V → Type
  fin : ∀ v, Fintype (Dom v)
  dec : ∀ v, DecidableEq (Dom v)
  nonempty : ∀ v, Nonempty (Dom v)

attribute [instance] ObsDomain.fin ObsDomain.dec ObsDomain.nonempty

/-- A realization of all observed variables. -/
abbrev ObsAssign (D : ObsDomain V) := ∀ v : V, D.Dom v

/-- Two observed assignments agree on a subset `S ⊆ V`. -/
def AgreeOn {D : ObsDomain V} (S : Finset V) (obs₁ obs₂ : ObsAssign D) : Prop :=
  ∀ v ∈ S, obs₁ v = obs₂ v

instance {D : ObsDomain V} (S : Finset V) (obs₁ obs₂ : ObsAssign D) :
    Decidable (AgreeOn S obs₁ obs₂) :=
  inferInstanceAs (Decidable (∀ v ∈ S, obs₁ v = obs₂ v))

/-- A finite-domain semi-Markovian causal model (SEM) inducing graph `G` with observed domains `D`. -/
structure CausalModel (G : SemiMarkovianGraph V U) (D : ObsDomain V) where
  /-- Domains of unobserved confounders `U`. -/
  DomU : U → Type
  finU : ∀ u, Fintype (DomU u)
  decU : ∀ u, DecidableEq (DomU u)
  nonemptyU : ∀ u, Nonempty (DomU u)
  /-- Marginal probability distribution `P(u)` for each unobserved variable `u : U`. -/
  pU : ∀ u : U, DomU u → ℝ
  pU_nonneg : ∀ u x, 0 ≤ pU u x
  pU_sum_one : ∀ u, ∑ x : DomU u, pU u x = 1
  /-- Conditional probability `P(v | pa_G(v))` for each observed variable `v : V`. -/
  pV : ∀ v : V, ObsAssign D → (∀ u : U, DomU u) → ℝ
  pV_nonneg : ∀ v obs lat, 0 ≤ pV v obs lat
  /-- Markov locality: `pV v obs lat` depends only on `obs v`, `obs` on observed parents `pa(v)`,
      and `lat` on unobserved parents `uPa(v)`. -/
  pV_local : ∀ v obs₁ obs₂ lat₁ lat₂,
    obs₁ v = obs₂ v →
    (∀ w, G.dir w v → obs₁ w = obs₂ w) →
    (∀ u, G.uHasChild u v → lat₁ u = lat₂ u) →
    pV v obs₁ lat₁ = pV v obs₂ lat₂
  /-- Normalization: for fixed parent values, `P(v | pa(v))` sums to 1 over `v`. -/
  pV_sum_one : ∀ v obs lat,
    ∑ val : D.Dom v, pV v (Function.update obs v val) lat = 1

attribute [instance] CausalModel.finU CausalModel.decU CausalModel.nonemptyU

namespace CausalModel

variable {G : SemiMarkovianGraph V U} {D : ObsDomain V}

/-- The c-factor `Q[S](v) = P_{V \ S}(s) = ∑_u (∏_{v ∈ S} P(v | pa(v))) (∏_{u ∈ U} P(u))`. -/
noncomputable def Q (M : CausalModel G D) (S : Finset V) (obs : ObsAssign D) : ℝ :=
  ∑ lat : (∀ u : U, M.DomU u),
    (∏ v ∈ S, M.pV v obs lat) * (∏ u : U, M.pU u (lat u))

/-- The joint observational distribution `P(V) = Q[V]`. -/
noncomputable def Pobs (M : CausalModel G D) (obs : ObsAssign D) : ℝ :=
  M.Q Finset.univ obs

/-- Strict positivity of the observational distribution (`𝕄⁺(G)` in Kivva et al. 2022). -/
def IsPositive (M : CausalModel G D) : Prop :=
  ∀ obs : ObsAssign D, 0 < M.Pobs obs

/-- The generalized interventional distribution `Q(X, Y) = P_Y(X)`, where `X` and `Y` are
    subsets of `V` and `X ∪ Y` is not necessarily all of `V`.
    Defined by marginalizing `V \ (X ∪ Y)` out of `Q[V \ Y] = P_Y(V \ Y)`. -/
noncomputable def QXY (M : CausalModel G D) (X Y : Finset V) (obs : ObsAssign D) : ℝ :=
  ∑ obs' ∈ Finset.univ.filter (fun obs' : ObsAssign D => AgreeOn (X ∪ Y) obs' obs),
    M.Q (Finset.univ \ Y) obs'

lemma Q_nonneg (M : CausalModel G D) (S : Finset V) (obs : ObsAssign D) :
    0 ≤ M.Q S obs := by
  unfold Q
  apply Finset.sum_nonneg
  intro lat _
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun v _ => M.pV_nonneg v obs lat)
  · exact Finset.prod_nonneg (fun u _ => M.pU_nonneg u (lat u))

lemma QXY_nonneg (M : CausalModel G D) (X Y : Finset V) (obs : ObsAssign D) :
    0 ≤ M.QXY X Y obs := by
  unfold QXY
  exact Finset.sum_nonneg (fun obs' _ => M.Q_nonneg _ obs')

lemma Q_empty (M : CausalModel G D) (obs : ObsAssign D) :
    M.Q ∅ obs = 1 := by
  unfold Q
  simp only [Finset.prod_empty, one_mul]
  rw [← Fintype.prod_sum (fun u x => M.pU u x)]
  simp [M.pU_sum_one]

lemma Q_depends_on_set_and_pa (M : CausalModel G D) (S : Finset V)
    {obs₁ obs₂ : ObsAssign D}
    (hS : ∀ v ∈ S, obs₁ v = obs₂ v)
    (hPa : ∀ v ∈ S, ∀ w, G.dir w v → obs₁ w = obs₂ w) :
    M.Q S obs₁ = M.Q S obs₂ := by
  unfold Q
  apply Finset.sum_congr rfl
  intro lat _
  congr 1
  apply Finset.prod_congr rfl
  intro v hv
  exact M.pV_local v obs₁ obs₂ lat lat (hS v hv) (hPa v hv) (fun _ _ => rfl)

lemma QXY_depends_on_XY (M : CausalModel G D) (X Y : Finset V)
    {obs₁ obs₂ : ObsAssign D} (h : AgreeOn (X ∪ Y) obs₁ obs₂) :
    M.QXY X Y obs₁ = M.QXY X Y obs₂ := by
  unfold QXY
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext obs'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h' v hv
    exact (h' v hv).trans (h v hv)
  · intro h' v hv
    exact (h' v hv).trans (h v hv).symm

/-- When `X ∪ Y = V` and `X ∩ Y = ∅`, `Q(X, Y)` coincides identically with `Q[X]`. -/
lemma QXY_eq_Q_of_compl (M : CausalModel G D) (X : Finset V) (obs : ObsAssign D) :
    M.QXY X (Finset.univ \ X) obs = M.Q X obs := by
  unfold QXY
  have hunion : X ∪ (Finset.univ \ X) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ X)
  have hsdiff : Finset.univ \ (Finset.univ \ X) = X := by
    ext v; simp
  rw [hunion, hsdiff]
  have hfilt : Finset.univ.filter (fun obs' : ObsAssign D => AgreeOn Finset.univ obs' obs) = {obs} := by
    ext obs'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, AgreeOn]
    constructor
    · intro h
      funext v
      exact h v trivial
    · rintro rfl v _
      rfl
  rw [hfilt, Finset.sum_singleton]

end CausalModel

/-! ### Formal Definitions of Identifiability -/

/-- **Classical Identifiability** (Huang & Valtorta 2008; Definition 2 of Kivva et al. 2022):
    `P_X(Y) = Q(Y, X)` is identifiable from `G` under positivity `𝕄⁺(G)` if any two positive
    models with the same observational distribution `P(V)` have the same `P_X(Y)`. -/
def Identifiable (G : SemiMarkovianGraph V U) (X Y : Finset V) : Prop :=
  ∀ (D : ObsDomain V) (M₁ M₂ : CausalModel G D),
    M₁.IsPositive → M₂.IsPositive →
    (∀ obs, M₁.Pobs obs = M₂.Pobs obs) →
    ∀ obs, M₁.QXY Y X obs = M₂.QXY Y X obs

/-- Classical identifiability of a c-factor `Q[S]` from `G` under positivity `𝕄⁺(G)`. -/
def QIdentifiable (G : SemiMarkovianGraph V U) (S : Finset V) : Prop :=
  ∀ (D : ObsDomain V) (M₁ M₂ : CausalModel G D),
    M₁.IsPositive → M₂.IsPositive →
    (∀ obs, M₁.Pobs obs = M₂.Pobs obs) →
    ∀ obs, M₁.Q S obs = M₂.Q S obs

/-- **Unconstrained (Non-Positive) Identifiability** (`𝕄(G)`, as in Lee et al. 2019):
    used in Section 3 of Kivva et al. (2022) to show unsoundness of do-calculus without positivity. -/
def IdentifiableNoPos (G : SemiMarkovianGraph V U) (X Y : Finset V) : Prop :=
  ∀ (D : ObsDomain V) (M₁ M₂ : CausalModel G D),
    (∀ obs, M₁.Pobs obs = M₂.Pobs obs) →
    ∀ obs, M₁.QXY Y X obs = M₂.QXY Y X obs

/-- **General Identifiability (g-Identifiability)** (Definition 4 of Kivva et al. 2022):
    Given a finite family `𝒜` of subsets `A_i ⊆ V` providing `{Q[A_i]}`, `P_X(Y)` is g-identifiable
    from `(𝒜, G)` under positivity `𝕄⁺(G)`. -/
def GIdentifiable (G : SemiMarkovianGraph V U) (𝒜 : Finset (Finset V)) (X Y : Finset V) : Prop :=
  ∀ (D : ObsDomain V) (M₁ M₂ : CausalModel G D),
    M₁.IsPositive → M₂.IsPositive →
    (∀ A ∈ 𝒜, ∀ obs, M₁.Q A obs = M₂.Q A obs) →
    ∀ obs, M₁.QXY Y X obs = M₂.QXY Y X obs

/-- General identifiability of a c-factor `Q[S]` from `(𝒜, G)` under positivity `𝕄⁺(G)`. -/
def QGIdentifiable (G : SemiMarkovianGraph V U) (𝒜 : Finset (Finset V)) (S : Finset V) : Prop :=
  ∀ (D : ObsDomain V) (M₁ M₂ : CausalModel G D),
    M₁.IsPositive → M₂.IsPositive →
    (∀ A ∈ 𝒜, ∀ obs, M₁.Q A obs = M₂.Q A obs) →
    ∀ obs, M₁.Q S obs = M₂.Q S obs

/-- **Partial-Scope General Identifiability (p-gID)**:
    Each available input `(X_i, Y_i) ∈ 𝒟` provides the partial-scope interventional distribution
    `Q(X_i, Y_i) = P_{Y_i}(X_i)` where `X_i ∪ Y_i ⊆ V` is NOT necessarily all of `V`.
    A target `Q(X*, Y*) = P_{Y*}(X*)` is p-g-identifiable if it is uniquely determined over `𝕄⁺(G)`. -/
def PGIdentifiable (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V))
    (X Y : Finset V) : Prop :=
  ∀ (D : ObsDomain V) (M₁ M₂ : CausalModel G D),
    M₁.IsPositive → M₂.IsPositive →
    (∀ p ∈ 𝒟, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs) →
    ∀ obs, M₁.QXY X Y obs = M₂.QXY X Y obs

/-- Fixed-domain partial-scope general identifiability (for studying domain-size phase transitions). -/
def PGIdentifiableOn (G : SemiMarkovianGraph V U) (D : ObsDomain V)
    (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V) : Prop :=
  ∀ (M₁ M₂ : CausalModel G D),
    M₁.IsPositive → M₂.IsPositive →
    (∀ p ∈ 𝒟, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs) →
    ∀ obs, M₁.QXY X Y obs = M₂.QXY X Y obs

lemma QIdentifiable_iff_Identifiable (G : SemiMarkovianGraph V U) (S : Finset V) :
    QIdentifiable G S ↔ Identifiable G (Finset.univ \ S) S := by
  constructor <;> intro h D M₁ M₂ h₁ h₂ heq obs
  · rw [M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl]
    exact h D M₁ M₂ h₁ h₂ heq obs
  · have := h D M₁ M₂ h₁ h₂ heq obs
    rwa [M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl] at this

lemma QGIdentifiable_iff_GIdentifiable (G : SemiMarkovianGraph V U)
    (𝒜 : Finset (Finset V)) (S : Finset V) :
    QGIdentifiable G 𝒜 S ↔ GIdentifiable G 𝒜 (Finset.univ \ S) S := by
  constructor <;> intro h D M₁ M₂ h₁ h₂ heq obs
  · rw [M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl]
    exact h D M₁ M₂ h₁ h₂ heq obs
  · have := h D M₁ M₂ h₁ h₂ heq obs
    rwa [M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl] at this

lemma QIdentifiable_iff_QGIdentifiable_univ (G : SemiMarkovianGraph V U) (S : Finset V) :
    QIdentifiable G S ↔ QGIdentifiable G {Finset.univ} S := by
  constructor <;> intro h D M₁ M₂ h₁ h₂ heq obs
  · exact h D M₁ M₂ h₁ h₂ (fun o => heq Finset.univ (Finset.mem_singleton_self _) o) obs
  · exact h D M₁ M₂ h₁ h₂ (fun A hA o => by
      rw [Finset.mem_singleton.mp hA]; exact heq o) obs

end Causality
