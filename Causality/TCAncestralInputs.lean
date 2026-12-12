import Causality.TCCompleteness
import Causality.GeneralizedQ
import Causality.KivvaGID

/-!
# Completeness of TC for every target from ancestral (gID-type) inputs

Strategy S5 of `research/q5_literature_report.md` (algorithm simulation on a subclass).

An input `(X_i, Y_i)` (the distribution `P_{Y_i}(X_i) = Q(X_i, Y_i)`) is **ancestral** if `X_i ∩ Y_i = ∅`
and `X_i` is ancestral in `G[V \ Y_i]`. By `GeneralizedQ.QXY_eq_Q_of_ancestral`, such an input
equals the c-factor `Q[X_i]`. A family of ancestral inputs is therefore a gID instance
(Kivva et al. 2022) with available c-factors `𝒜 = {X_i}`.

## Main results
* `PGIdentifiable_iff_GIdentifiable_of_ancestral` : with ancestral inputs, partial-scope
  identifiability of `P_Y(X)` is Kivva's g-identifiability from `𝒜 = 𝒟.image Prod.fst`.
* `tc_complete_of_ancestral_inputs` : **TC is complete for every target** `P_Y(X)`
  (`X ∩ Y = ∅`) when every input is ancestral: `PGIdentifiable G 𝒟 X Y ↔ TCIdentifies G 𝒟 X Y`.
* `tcIdentifies_iff_GID_of_ancestral_inputs` : in this class TC-identifiability is decided by
  Kivva's Algorithm 2 (`GID`). Its `←` direction is the "TC simulates every successful GID run"
  statement.
* `tc_complete_of_full_scope_inputs` : the special case of full-scope inputs `X_i ∪ Y_i = V`.
* `tc_complete_of_ancestral_inputs_or_target` : the union with `tc_complete_ancestral_target`
  (inputs all ancestral, **or** target outcome set ancestral in `G[V \ Y]`).
* `tc_complete_of_ancestral_core` : an ancestral sub-family plus inputs that are themselves
  p-g-identifiable from it.

## Proof
* Necessity of the c-factor reduction: Kivva 2022 Prop. 3 in the project's repaired form
  (`GIdentifiable_iff_Q_anc`): `P_Y(X)` is g-identifiable iff `Q[W]` is, where
  `W = Anc_{G[V \ Y]}(X)`. Lee–Shpitser 2020 is not used.
* `Q[W]` is then TC-derivable by `tc_complete_cfactor`. That derivation uses `input`,
  canonicalisation, R1, R2 and HG with singleton moves only (one move per c-component of `W`),
  which is the TC simulation of `GID`: `ID_Single` per c-component, product over c-components.
* Finally R1 marginalises `(W, W)` to `(X, W)`, and `canon_up` lifts it to `(X, V \ Y)`, because
  `W = Anc_{G[V \ Y]}(X)`.

The ancestral hypothesis is needed for this proof route: `GeneralizedQ.ancestral_reduction_fails_2node`
shows that with the non-ancestral input `P(Y)` on `W → Y`, `P(Y)` is identifiable but
`Q[Anc(Y)] = Q[W, Y]` is not, so the reduction to `Q[W]` can fail outside this class. (There TC
still derives the target, which is an input; whether `PGIdentifiable ↔ TCIdentifies` holds for
general inputs is the open problem.)
-/

open scoped BigOperators

namespace Causality
namespace TCAncestralInputs

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}

/-- Every input `(X_i, Y_i)` is disjoint and `X_i` is ancestral in `G[V \ Y_i]`. This is the
hypothesis of `GeneralizedQ.PGIdentifiable_iff_GID_of_ancestral_inputs`. -/
def AncestralInputs (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V)) : Prop :=
  ∀ p ∈ 𝒟, Disjoint p.1 p.2 ∧ G.IsAncestralIn p.1 (Finset.univ \ p.2)

/-- The ancestral condition in the `ancIn`-equation form used by `tc_complete_ancestral_target`. -/
lemma isAncestralIn_iff_ancIn_eq {X Y : Finset V} :
    G.IsAncestralIn X (Finset.univ \ Y) ↔ G.ancIn (Finset.univ \ Y) X = X := by
  constructor
  · exact G.ancIn_eq_self_of_isAncestralIn
  · intro h
    have := G.ancIn_isAncestralIn (Finset.univ \ Y) X
    rwa [h] at this

lemma ancestralInputs_iff :
    AncestralInputs G 𝒟 ↔
      ∀ p ∈ 𝒟, Disjoint p.1 p.2 ∧ G.ancIn (Finset.univ \ p.2) p.1 = p.1 := by
  refine forall₂_congr fun p _ => ?_
  constructor
  · rintro ⟨hd, ha⟩; exact ⟨hd, isAncestralIn_iff_ancIn_eq.mp ha⟩
  · rintro ⟨hd, ha⟩; exact ⟨hd, isAncestralIn_iff_ancIn_eq.mpr ha⟩

/-- Full-scope inputs (`X_i ∪ Y_i = V`, disjoint) are ancestral. -/
lemma ancestralInputs_of_full_scope (h : ∀ p ∈ 𝒟, p.1 = Finset.univ \ p.2) :
    AncestralInputs G 𝒟 := by
  intro p hp
  rw [h p hp]
  exact ⟨Finset.sdiff_disjoint, Finset.Subset.refl _, fun x hx _ _ _ => hx⟩

/-- With ancestral inputs, partial-scope identifiability of `P_Y(X)` is Kivva's g-identifiability
from the c-factors `𝒜 = {X_i}` (`GIdentifiable G 𝒜 Y X` is `P_Y(X)`: intervention set first). -/
theorem PGIdentifiable_iff_GIdentifiable_of_ancestral (h : AncestralInputs G 𝒟)
    {X Y : Finset V} :
    PGIdentifiable G 𝒟 X Y ↔ GIdentifiable G (𝒟.image Prod.fst) Y X := by
  constructor <;> intro hid D M₁ M₂ hpos₁ hpos₂ heq obs
  · apply hid D M₁ M₂ hpos₁ hpos₂ _ obs
    intro p hp o
    rcases h p hp with ⟨hd, ha⟩
    rw [QXY_eq_Q_of_ancestral M₁ hd ha o, QXY_eq_Q_of_ancestral M₂ hd ha o]
    exact heq p.1 (Finset.mem_image.mpr ⟨p, hp, rfl⟩) o
  · apply hid D M₁ M₂ hpos₁ hpos₂ _ obs
    intro A hA o
    rcases Finset.mem_image.mp hA with ⟨p, hp, rfl⟩
    rcases h p hp with ⟨hd, ha⟩
    rw [← QXY_eq_Q_of_ancestral M₁ hd ha o, ← QXY_eq_Q_of_ancestral M₂ hd ha o]
    exact heq p hp o

/-- The c-factor case: with ancestral inputs, `Q[S]` is p-g-identifiable iff it is
g-identifiable from `𝒜 = {X_i}`. -/
theorem PGIdentifiable_cfactor_iff_QGIdentifiable (h : AncestralInputs G 𝒟) {S : Finset V} :
    PGIdentifiable G 𝒟 S (Finset.univ \ S) ↔ QGIdentifiable G (𝒟.image Prod.fst) S := by
  rw [PGIdentifiable_iff_GIdentifiable_of_ancestral h]
  constructor <;> intro hid D M₁ M₂ hpos₁ hpos₂ heq obs
  · rw [← M₁.QXY_eq_Q_of_compl, ← M₂.QXY_eq_Q_of_compl]
    exact hid D M₁ M₂ hpos₁ hpos₂ heq obs
  · rw [M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl]
    exact hid D M₁ M₂ hpos₁ hpos₂ heq obs

/-- **Completeness of TC for every target from ancestral inputs.** If every input `(X_i, Y_i)` is
disjoint with `X_i` ancestral in `G[V \ Y_i]`, then for every disjoint target `P_Y(X)`:
`P_Y(X)` is p-g-identifiable (all finite domains, positive models) iff it is TC-identifiable.
Necessity goes through Kivva 2022 Prop. 3 (repaired, `GIdentifiable_iff_Q_anc`). -/
theorem tc_complete_of_ancestral_inputs {X Y : Finset V} (hXY : Disjoint X Y)
    (h : AncestralInputs G 𝒟) :
    PGIdentifiable G 𝒟 X Y ↔ TCIdentifies G 𝒟 X Y := by
  refine ⟨fun hid => ?_, TCIdentifies.sound⟩
  have hDisj : ∀ p ∈ 𝒟, Disjoint p.1 p.2 := fun p hp => (h p hp).1
  have hXV : X ⊆ Finset.univ \ Y := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hXY hx⟩
  set W := G.ancIn (Finset.univ \ Y) X with hWdef
  -- Kivva Prop. 3: `P_Y(X)` g-identifiable ⟹ `Q[W]` g-identifiable.
  have hq : QGIdentifiable G (𝒟.image Prod.fst) W :=
    (GIdentifiable_iff_Q_anc hXY.symm).mp
      ((PGIdentifiable_iff_GIdentifiable_of_ancestral h).mp hid)
  -- Back to partial scope, then TC c-factor completeness.
  have hW : TCDerivable G 𝒟 W W :=
    (tc_complete_cfactor hDisj).mp ((PGIdentifiable_cfactor_iff_QGIdentifiable h).mpr hq)
  have hXW : X ⊆ W := G.subset_ancIn hXV
  -- R1 to `(X, W)`, then `canon_up` to `(X, V \ Y)`.
  have h1 : TCDerivable G 𝒟 X W := TCDerivable.r1 (Finset.Subset.refl W) hXW hW
  exact TCDerivable.canon_up hXV h1

/-- **TC simulates `GID`.** With ancestral inputs, TC-identifiability of `P_Y(X)` is decided by
Kivva's Algorithm 2 on `𝒜 = {X_i}`; in particular every successful `GID` run yields a TC
derivation. -/
theorem tcIdentifies_iff_GID_of_ancestral_inputs {X Y : Finset V} (hXY : Disjoint X Y)
    (h : AncestralInputs G 𝒟) :
    TCIdentifies G 𝒟 X Y ↔ GID G (𝒟.image Prod.fst) Y X = true := by
  rw [← tc_complete_of_ancestral_inputs hXY h]
  exact PGIdentifiable_iff_GID_of_ancestral_inputs hXY.symm h

/-- The same theorem with the ancestral condition written as `Anc_{G[V \ Y_i]}(X_i) = X_i`. -/
theorem tc_complete_of_ancestral_inputs' {X Y : Finset V} (hXY : Disjoint X Y)
    (h : ∀ p ∈ 𝒟, Disjoint p.1 p.2 ∧ G.ancIn (Finset.univ \ p.2) p.1 = p.1) :
    PGIdentifiable G 𝒟 X Y ↔ TCIdentifies G 𝒟 X Y :=
  tc_complete_of_ancestral_inputs hXY (ancestralInputs_iff.mpr h)

/-- **Full-scope inputs** `P_{Y_i}(V \ Y_i)`: TC is complete for every target. -/
theorem tc_complete_of_full_scope_inputs {X Y : Finset V} (hXY : Disjoint X Y)
    (h : ∀ p ∈ 𝒟, p.1 = Finset.univ \ p.2) :
    PGIdentifiable G 𝒟 X Y ↔ TCIdentifies G 𝒟 X Y :=
  tc_complete_of_ancestral_inputs hXY (ancestralInputs_of_full_scope h)

/-- **Union of the two complete classes.** For disjoint inputs and a disjoint target `P_Y(X)`, TC
is complete if every input is ancestral **or** the target outcome set `X` is ancestral in
`G[V \ Y]` (`tc_complete_ancestral_target`). -/
theorem tc_complete_of_ancestral_inputs_or_target {X Y : Finset V} (hXY : Disjoint X Y)
    (hDisj : ∀ p ∈ 𝒟, Disjoint p.1 p.2)
    (h : (∀ p ∈ 𝒟, G.IsAncestralIn p.1 (Finset.univ \ p.2)) ∨
      G.ancIn (Finset.univ \ Y) X = X) :
    PGIdentifiable G 𝒟 X Y ↔ TCIdentifies G 𝒟 X Y := by
  rcases h with h | h
  · exact tc_complete_of_ancestral_inputs hXY (fun p hp => ⟨hDisj p hp, h p hp⟩)
  · exact tc_complete_ancestral_target hXY h hDisj

/-- **Ancestral core plus redundant inputs.** Suppose `𝒟₀ ⊆ 𝒟` consists of ancestral inputs and
every other input of `𝒟` is p-g-identifiable from `𝒟₀`. Then TC is complete for every target
from `𝒟`. (Some restriction on the non-ancestral inputs is needed for this proof route, by
`GeneralizedQ.ancestral_reduction_fails_2node`; whether the equivalence fails without it is open.) -/
theorem tc_complete_of_ancestral_core {𝒟₀ : Finset (Finset V × Finset V)} {X Y : Finset V}
    (hXY : Disjoint X Y) (hsub : 𝒟₀ ⊆ 𝒟) (h₀ : AncestralInputs G 𝒟₀)
    (hred : ∀ p ∈ 𝒟, p ∉ 𝒟₀ → PGIdentifiable G 𝒟₀ p.1 p.2) :
    PGIdentifiable G 𝒟 X Y ↔ TCIdentifies G 𝒟 X Y := by
  refine ⟨fun hid => ?_, TCIdentifies.sound⟩
  have hid₀ : PGIdentifiable G 𝒟₀ X Y := by
    intro D M₁ M₂ hpos₁ hpos₂ heq₀ obs
    refine hid D M₁ M₂ hpos₁ hpos₂ (fun p hp o => ?_) obs
    by_cases hp₀ : p ∈ 𝒟₀
    · exact heq₀ p hp₀ o
    · exact hred p hp hp₀ D M₁ M₂ hpos₁ hpos₂ heq₀ o
  exact TCDerivable.mono hsub ((tc_complete_of_ancestral_inputs hXY h₀).mp hid₀)

end TCAncestralInputs
end Causality

