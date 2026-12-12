import Causality.TCTNGenInvL11
import Mathlib.Computability.Halting

/-!
# Infinite Strict Bounded-Arity Hierarchy, No-Finite-Template-Completeness, & `Π₁⁰`/`Σ₁⁰` Decidability–Gödel Dichotomy relative to a computable Tarski–Seidenberg procedure (`TCInfiniteHierarchy`)

This module establishes **two foundational meta-theorems** for general all-finite-domain
partial-scope causal identifiability (`PGIdentifiable G 𝒟 X Y`):

## Part 1: Infinite Strict Arity/Width Hierarchy & No-Finite-Template-Completeness (Purely Markovian DAGs)
For every marginalization-width bound `r : ℕ`, define:
- **`margWidth p := ((Finset.univ \ p.2) \ p.1).card`**: the number of summed-out observed
  variables in the partial-scope premise `Q(p.1, p.2) = ∑_{(V \ p.2) \ p.1} Q[V \ p.2]`.
- **`WidthBoundedIdentifies r G 𝒟 X Y`**: semantic identifiability from the sub-family
  `widthRestrict r 𝒟` of premises of marginalization width `≤ r` (arbitrary uncomputable semantic
  oracle restricted to `≤ r`-width premises).
- **`BoundedArityDerivable r` / `BoundedArityIdentifies r`**: the strictly stronger inductive
  calculus combining **arbitrary-width** `input`, `empty`, `canon_down`, `canon_up`, `r1`
  (marginalization), `r2` (latent-projected Tian split), and `r4` (positive division) TOGETHER with
  an **unrestricted semantic bounded-width oracle** `semWidth` deriving any `PGIdentifiable`
  conclusion from any finite set of already-derived atoms of marginalization width `≤ r`!

Using the purely Markovian (`U = Empty`) disjoint-coprime diamond family `diamondGraph (2 * r + 1)`
with `|A| = r`, `|B| = r + 1` (`r ≥ 3`, combining `TCFactorSwapProj.diamond_PGIdentifiable_of_disjoint_coprime`
with `TCFourierObstruction.diamond_not_PGIdentifiable_of_mod_dvd` at `d = r - 1 ≥ 2`), together
with `diamondGraph 3` (`r = 1`) and `chain5Graph` (`r = 2`), we prove:
1. **`BoundedArityDerivable.sound` & `BoundedArityIdentifies.sound`**: Unconditional soundness.
2. **`BoundedArityIdentifies.mono`**: Exact monotonicity in `r`.
3. **`infinite_strict_hierarchy`**: For **EVERY `r ≥ 1`**, `BoundedArityIdentifies r ⊊ BoundedArityIdentifies (r + 1)`
   on purely Markovian DAGs (`U = Empty`)!
4. **`infinite_strict_width_hierarchy`**: For **EVERY `r ≥ 1`**, `WidthBoundedIdentifies r ⊊ WidthBoundedIdentifies (r + 1)`
   on purely Markovian DAGs!
5. **`boundedArity_incomplete_markovian`**: For **EVERY `r : ℕ`**, `BoundedArityIdentifies r` is
   strictly incomplete even on purely Markovian DAGs.
6. **`no_finite_arity_basis_complete`**: **NO finite set of sound bounded-arity graphical/algebraic
   rules** can EVER be complete for all-finite-domain `PGIdentifiable`, even on purely Markovian DAGs!

## Part 2: `Π₁⁰` / `Σ₁⁰` Meta-Characterization, Completeness-Implies-Decidability, & Gödelian Incompleteness Dichotomy
The recursion-theoretic classes `IsSigma01`, `IsPi01`, `IsDelta01` are defined on `Primcodable`
types with Mathlib computability (`Computable₂` verifiers, `Computable` deciders).
7. **`isDelta01_iff_computablePred`**: `IsDelta01 P ↔ ComputablePred P` (Mathlib).
   **`not_isDelta01_halting`**: the halting problem is not `IsDelta01` (Mathlib's
   `ComputablePred.halting_problem`), so the notion is not trivial.
8. **`post_theorem_delta01`**, **`dovetailDecide_iff`**, **`dovetailDecide_computable`**:
   `Σ₁⁰ ∩ Π₁⁰ ⊆ Δ₁⁰`; the dovetailing decider `dovetailDecide` (via `Nat.find`) is
   Mathlib-`Computable` when both verifiers are `Computable₂` (via `Computable.find`).
9. **`PGCode`**, **`PGCode.toInstance`**, **`PGIdentifiableCode`**: a `Primcodable` numeric code
   type (`ℕ`, `List`, `×`) with a total interpretation as `PGInstance` (edges only `u < v < n`,
   so acyclic by construction; latent pairs and vertex sets filtered to range).
   `PGInstance` itself is not `Primcodable`. Coverage: `exists_code_of_markovian_topological`
   (latent-free, topologically ordered instances are coded, on the nose), `chain3Code_toInstance`.
   The general "every instance is isomorphic to a coded one" is proved downstream in
   `TCCodeCoverage.exists_code_iso` (Module #106).
10. **`PGIdentifiableInst_iff_forall_checker`** & **`PGIdentifiableCode_isPi01`**: relative to a
    *computable* Tarski–Seidenberg procedure `TSOracle` on codes, `PGIdentifiableCode` is `Π₁⁰`.
    The existence of a `TSOracle` (true by Tarski–Seidenberg) is **not proved in Lean**; all
    results that take `T : TSOracle` are conditional on it.
11. **`complete_soundRECalculus_implies_decidable`**: relative to `T`, a complete sound r.e.
    calculus (`SoundRECalculus`, a `Computable₂` proof checker on codes) makes
    `PGIdentifiableCode` `Δ₁⁰`.
12. **`undecidable_implies_godel_incompleteness`**: relative to `T`, if
    `¬ IsDelta01 PGIdentifiableCode` then every sound r.e. calculus is incomplete. The
    hypothesis is no longer refutable by the classical-choice trick; whether it holds is open.
13. **`PGIdentifiableInst_decidable_iff_exists_complete_soundRECalculus`**: relative to `T`,
    `IsDelta01 PGIdentifiableCode ↔ ∃ C : SoundRECalculus, C.Complete`.
14. Non-vacuity: **`emptyXCalculus`** is a `SoundRECalculus` with a primitive recursive checker
    (it proves exactly the codes whose `X`-*list* is literally empty, so the decoded `X` is `∅`;
    `emptyXCalculus_provable_example`), and it is
    not complete (`emptyXCalculus_not_complete`). **`horizonCheck`** wraps
    `PGIDHorizon.PGID_Horizon` as an executable but not Mathlib-certified Boolean checker with
    soundness `horizonCheck_sound`; `horizonCheck_chain3` certifies the 3-node chain.

## CORRECTION 2026-12-05
Before this date `IsSigma01`, `IsPi01`, `IsDelta01`, `TSOracle` and `SoundRECalculus` required
no computability of their Boolean functions, so they were classically trivial:
`⟨fun x => @decide (P x) (Classical.propDecidable _), by simp⟩ : IsDelta01 P` held for every
`P`. Every "decidable / `Δ₁⁰` / Gödel" headline of Part 2 was therefore vacuous as a
computability claim, and the hypothesis of `undecidable_implies_godel_incompleteness` was
unsatisfiable. The notions now require Mathlib `Computable` / `Computable₂` functions on
`Primcodable` types; instances are handled through the code type `PGCode`. The old
`horizonSoundRECalculus` (not certifiably computable) became the plain checker `horizonCheck`;
`horizonSoundRECalculus_provable_chain3` became `horizonCheck_chain3`; `PGIdentifiableInst_isPi01`
became `PGIdentifiableCode_isPi01`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Causality
namespace TCInfiniteHierarchy

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness
open TCFourierObstruction TCFactorSwapProj TCBoxShiftGeneral FixedDomain

/-! ## Part 1: Infinite Strict Bounded-Arity Hierarchy & No-Finite-Template-Completeness -/

section BoundedArityHierarchy

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- Marginalization width of a partial-scope query `(X, Y)`:
the number of observed variables summed out in `Q(X, Y) = ∑_{(V \ Y) \ X} Q[V \ Y]`. -/
def margWidth {W : Type} [Fintype W] [DecidableEq W] (p : Finset W × Finset W) : ℕ :=
  ((Finset.univ \ p.2) \ p.1).card

/-- The sub-family of input premises whose marginalization width is at most `r`. -/
def widthRestrict {W : Type} [Fintype W] [DecidableEq W]
    (r : ℕ) (𝒟 : Finset (Finset W × Finset W)) : Finset (Finset W × Finset W) :=
  𝒟.filter (fun p => margWidth p ≤ r)

/-- **`WidthBoundedIdentifies r`**: semantic identifiability achievable by ANY sound rule system
(even an uncomputable semantic oracle) that only inspects input premises of marginalization width
at most `r`. -/
def WidthBoundedIdentifies (r : ℕ) (G : SemiMarkovianGraph V U)
    (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V) : Prop :=
  PGIdentifiable G (widthRestrict r 𝒟) X Y

lemma widthRestrict_subset {W : Type} [Fintype W] [DecidableEq W]
    (r : ℕ) (𝒟 : Finset (Finset W × Finset W)) :
    widthRestrict r 𝒟 ⊆ 𝒟 :=
  Finset.filter_subset _ _

lemma widthRestrict_mono {W : Type} [Fintype W] [DecidableEq W]
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (𝒟 : Finset (Finset W × Finset W)) :
    widthRestrict r₁ 𝒟 ⊆ widthRestrict r₂ 𝒟 := by
  intro p hp
  simp only [widthRestrict, Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, le_trans hp.2 hr⟩

/-- Semantic transitivity of `PGIdentifiable`. -/
lemma PGIdentifiable_trans {G : SemiMarkovianGraph V U}
    {𝒟 𝒟' : Finset (Finset V × Finset V)} {X Y : Finset V}
    (h1 : ∀ p ∈ 𝒟', PGIdentifiable G 𝒟 p.1 p.2)
    (h2 : PGIdentifiable G 𝒟' X Y) :
    PGIdentifiable G 𝒟 X Y := by
  intro Dom M₁ M₂ hpos₁ hpos₂ heq obs
  exact h2 Dom M₁ M₂ hpos₁ hpos₂ (fun p hp o => h1 p hp Dom M₁ M₂ hpos₁ hpos₂ heq o) obs

/-- Monotonicity of `PGIdentifiable` in the input premise family. -/
lemma PGIdentifiable_mono' {G : SemiMarkovianGraph V U}
    {𝒟₁ 𝒟₂ : Finset (Finset V × Finset V)} (hsub : 𝒟₁ ⊆ 𝒟₂) {X Y : Finset V}
    (h : PGIdentifiable G 𝒟₁ X Y) :
    PGIdentifiable G 𝒟₂ X Y :=
  fun Dom M₁ M₂ hpos₁ hpos₂ heq obs =>
    h Dom M₁ M₂ hpos₁ hpos₂ (fun p hp o => heq p (hsub hp) o) obs

theorem WidthBoundedIdentifies.sound {r : ℕ} {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    (h : WidthBoundedIdentifies r G 𝒟 X Y) :
    PGIdentifiable G 𝒟 X Y :=
  PGIdentifiable_mono' (widthRestrict_subset r 𝒟) h

theorem WidthBoundedIdentifies.mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    (h : WidthBoundedIdentifies r₁ G 𝒟 X Y) :
    WidthBoundedIdentifies r₂ G 𝒟 X Y :=
  PGIdentifiable_mono' (widthRestrict_mono hr 𝒟) h

/-- **Bounded-Arity Inductive Calculus (`BoundedArityDerivable r`):**
Combines ALL arbitrary-width single/product rules (`input`, `empty`, `canon_down`, `canon_up`,
`r1` marginalization, `r2` latent-projected Tian split, `r4` positive division) TOGETHER with
an **unrestricted semantic width-`≤ r` oracle** (`semWidth`) that derives ANY semantically valid
`PGIdentifiable` inference from any finite set of already-derived atoms of marginalization width
`≤ r`! -/
inductive BoundedArityDerivable (r : ℕ) (G : SemiMarkovianGraph V U)
    (𝒟 : Finset (Finset V × Finset V)) : Finset V → Finset V → Prop
  | input {p : Finset V × Finset V} : p ∈ 𝒟 →
      BoundedArityDerivable r G 𝒟 p.1 (Finset.univ \ p.2)
  | empty (P : Finset V) : BoundedArityDerivable r G 𝒟 ∅ P
  | canon_down {X P : Finset V} : X ⊆ P → BoundedArityDerivable r G 𝒟 X P →
      BoundedArityDerivable r G 𝒟 X (G.ancIn P X)
  | canon_up {X P : Finset V} : X ⊆ P → BoundedArityDerivable r G 𝒟 X (G.ancIn P X) →
      BoundedArityDerivable r G 𝒟 X P
  | r1 {X P X' : Finset V} : X ⊆ P → X' ⊆ X → BoundedArityDerivable r G 𝒟 X P →
      BoundedArityDerivable r G 𝒟 X' P
  | r2 {X P : Finset V} (C : Finset V) : X ⊆ P → G.ancIn P X = P →
      BoundedArityDerivable r G 𝒟 X P →
      BoundedArityDerivable r G 𝒟 (PGIDHorizon.latProjCCompOfSet G (P \ X) X C)
        (latProjBlock G (P \ X) (PGIDHorizon.latProjCCompOfSet G (P \ X) X C))
  | r4 {X S₁ S₂ : Finset V} : Disjoint S₁ S₂ → NoCrossLatent G S₁ S₂ →
      (∀ v ∈ S₁, ∀ w ∈ S₂, G.dir w v → w ∈ X) → (∀ v ∈ S₂, ∀ w ∈ S₁, G.dir w v → w ∈ X) →
      BoundedArityDerivable r G 𝒟 X (S₁ ∪ S₂) →
      BoundedArityDerivable r G 𝒟 (openIdx G X (S₁ ∪ S₂) S₁) S₁ →
      BoundedArityDerivable r G 𝒟 (openIdx G X (S₁ ∪ S₂) S₂) S₂
  | semWidth {𝒟' : Finset (Finset V × Finset V)} {X P : Finset V} :
      (∀ p ∈ 𝒟', margWidth p ≤ r) →
      (∀ p ∈ 𝒟', BoundedArityDerivable r G 𝒟 p.1 (Finset.univ \ p.2)) →
      PGIdentifiable G 𝒟' X (Finset.univ \ P) →
      BoundedArityDerivable r G 𝒟 X P

/-- A target `Q(X, Y)` is `BoundedArityIdentifies r` if its atom `(X, V \ Y)` is derivable in
`BoundedArityDerivable r`. -/
def BoundedArityIdentifies (r : ℕ) (G : SemiMarkovianGraph V U)
    (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V) : Prop :=
  BoundedArityDerivable r G 𝒟 X (Finset.univ \ Y)

/-- **Unconditional Soundness of `BoundedArityDerivable r`.** -/
theorem BoundedArityDerivable.sound {r : ℕ} {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V}
    (h : BoundedArityDerivable r G 𝒟 X P) :
    PGIdentifiable G 𝒟 X (Finset.univ \ P) := by
  induction h with
  | @input p hp =>
    intro Dom M₁ M₂ _ _ heq obs
    rw [compl_compl']
    exact heq p hp obs
  | empty P =>
    intro Dom M₁ M₂ _ _ _ obs
    rw [QXY_empty_eq_one, QXY_empty_eq_one]
  | @canon_down X P hXP _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    rw [← QXY_canon M₁ hXP, ← QXY_canon M₂ hXP]
    exact ih Dom M₁ M₂ h₁ h₂ heq obs
  | @canon_up X P hXP _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    rw [QXY_canon M₁ hXP, QXY_canon M₂ hXP]
    exact ih Dom M₁ M₂ h₁ h₂ heq obs
  | @r1 X P X' hXP hX'X _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    rw [QXY_canon M₁ (hX'X.trans hXP), QXY_canon M₂ (hX'X.trans hXP),
      PGIDHorizon.QXY_subset_sdiff_anc M₁ hXP hX'X, PGIDHorizon.QXY_subset_sdiff_anc M₂ hXP hX'X]
    exact sumOver_congr (fun o _ => ih Dom M₁ M₂ h₁ h₂ heq o)
  | @r2 X P C hXP hanc _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    exact PGIDHorizon.QXY_latProj_ccompOfSet_eq_of_QXY_eq (C := C) h₁ h₂ hXP hanc
      (ih Dom M₁ M₂ h₁ h₂ heq) obs
  | @r4 X S₁ S₂ hdisj hlat h12 h21 _ _ ihT ih1 =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    have eT := ihT Dom M₁ M₂ h₁ h₂ heq obs
    have e1 := ih1 Dom M₁ M₂ h₁ h₂ heq obs
    rw [QXY_eq_block_mul_block M₁ hdisj hlat h12 h21,
      QXY_eq_block_mul_block M₂ hdisj hlat h12 h21] at eT
    have hpos : 0 < blockQ M₁ X (S₁ ∪ S₂) S₁ obs := M₁.QXY_pos_of_isPositive h₁ _ _ obs
    have e1' : blockQ M₁ X (S₁ ∪ S₂) S₁ obs = blockQ M₂ X (S₁ ∪ S₂) S₁ obs := e1
    show blockQ M₁ X (S₁ ∪ S₂) S₂ obs = blockQ M₂ X (S₁ ∪ S₂) S₂ obs
    rw [← e1'] at eT
    exact mul_left_cancel₀ (ne_of_gt hpos) eT
  | @semWidth 𝒟' X P _ _ hPG ih =>
    refine PGIdentifiable_trans (fun p hp => ?_) hPG
    have hih := ih p hp
    rwa [compl_compl'] at hih

theorem BoundedArityIdentifies.sound {r : ℕ} {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    (h : BoundedArityIdentifies r G 𝒟 X Y) :
    PGIdentifiable G 𝒟 X Y := by
  have hs := BoundedArityDerivable.sound h
  rwa [compl_compl'] at hs

/-- **Monotonicity of `BoundedArityDerivable` in `r`.** -/
theorem BoundedArityDerivable.mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V}
    (h : BoundedArityDerivable r₁ G 𝒟 X P) :
    BoundedArityDerivable r₂ G 𝒟 X P := by
  induction h with
  | input hp => exact BoundedArityDerivable.input hp
  | empty P => exact BoundedArityDerivable.empty P
  | canon_down hXP _ ih => exact BoundedArityDerivable.canon_down hXP ih
  | canon_up hXP _ ih => exact BoundedArityDerivable.canon_up hXP ih
  | r1 hXP hX'X _ ih => exact BoundedArityDerivable.r1 hXP hX'X ih
  | r2 C hXP hanc _ ih => exact BoundedArityDerivable.r2 C hXP hanc ih
  | r4 hdisj hlat h12 h21 _ _ ihT ih1 =>
    exact BoundedArityDerivable.r4 hdisj hlat h12 h21 ihT ih1
  | semWidth hw _ hPG ih =>
    exact BoundedArityDerivable.semWidth
      (fun p hp => le_trans (hw p hp) hr) (fun p hp => ih p hp) hPG

theorem BoundedArityIdentifies.mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    (h : BoundedArityIdentifies r₁ G 𝒟 X Y) :
    BoundedArityIdentifies r₂ G 𝒟 X Y :=
  BoundedArityDerivable.mono hr h

/-- `BoundedArityIdentifies r` unconditionally subsumes `WidthBoundedIdentifies r`. -/
theorem widthBounded_to_boundedArity {r : ℕ} {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    (h : WidthBoundedIdentifies r G 𝒟 X Y) :
    BoundedArityIdentifies r G 𝒟 X Y := by
  refine BoundedArityDerivable.semWidth (𝒟' := widthRestrict r 𝒟)
    (fun p hp => (Finset.mem_filter.mp hp).2)
    (fun p hp => BoundedArityDerivable.input (Finset.mem_filter.mp hp).1) ?_
  rwa [compl_compl']

/-! ### General Preservation Helpers for `BoundedArityDerivable` -/

private lemma latProjCCompOfSet_sub (G : SemiMarkovianGraph V U) (W H C : Finset V) :
    PGIDHorizon.latProjCCompOfSet G W H C ⊆ H := by
  unfold PGIDHorizon.latProjCCompOfSet
  have hiter : ∀ (n : ℕ) (A : Finset V), A ⊆ H →
      (PGIDHorizon.latProjCCompStep G W H)^[n] A ⊆ H := by
    intro n
    induction n with
    | zero => intro A hA; exact hA
    | succ n ih =>
      intro A hA
      rw [Function.iterate_succ_apply']
      exact PGIDHorizon.latProjCCompStep_subset G W H _ (ih A hA)
  exact hiter (Fintype.card V) (C ∩ H) Finset.inter_subset_right

/-- **Universal Sink-Elimination Lemma for `r4`:**
If `v₀` is a sink of `G` (`∀ v, ¬ G.dir v₀ v`), `v₀ ∈ S₁`, and `openIdx G X (S₁ ∪ S₂) S₁ = {v₀}`,
then any two models agreeing on `Q(X, V \ (S₁ ∪ S₂))` automatically agree on `blockQ S₂` (by
summing over `v₀`, which cancels `∑_{v₀} blockQ S₁ = 1`!). -/
private lemma r4_sink_elim {G : SemiMarkovianGraph V U} {𝒟₀ : Finset (Finset V × Finset V)}
    {X S₁ S₂ : Finset V} {v₀ : V}
    (hsink : ∀ v : V, ¬ G.dir v₀ v)
    (hv₀ : v₀ ∈ S₁)
    (hdisj : Disjoint S₁ S₂)
    (hlat : NoCrossLatent G S₁ S₂)
    (h12 : ∀ v ∈ S₁, ∀ w ∈ S₂, G.dir w v → w ∈ X)
    (h21 : ∀ v ∈ S₂, ∀ w ∈ S₁, G.dir w v → w ∈ X)
    (hopen1 : openIdx G X (S₁ ∪ S₂) S₁ = {v₀})
    (hT : PGIdentifiable G 𝒟₀ X (Finset.univ \ (S₁ ∪ S₂))) :
    PGIdentifiable G 𝒟₀ (openIdx G X (S₁ ∪ S₂) S₂) (Finset.univ \ S₂) := by
  intro Dom M₁ M₂ h₁ h₂ heq obs
  have hv₀_notS₂ : v₀ ∉ S₂ := Finset.disjoint_left.mp hdisj hv₀
  have hv₀_notPa : v₀ ∉ paSet G S₂ := by
    simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
    intro v ⟨_, hdir⟩
    exact hsink v hdir
  have hS₂_indep : ∀ (M : CausalModel G Dom) (val : Dom.Dom v₀),
      blockQ M X (S₁ ∪ S₂) S₂ (Function.update obs v₀ val) = blockQ M X (S₁ ∪ S₂) S₂ obs := by
    intro M val
    rw [blockQ_eq_sumOver, blockQ_eq_sumOver]
    apply sumOver_congr_dep (T := S₂ ∪ paSet G S₂) (Q_dep M S₂)
    intro w hw
    have hw_mem : w ∈ S₂ ∪ paSet G S₂ := (Finset.mem_sdiff.mp hw).1
    have hw_ne : w ≠ v₀ := by
      intro hweq
      subst hweq
      rcases Finset.mem_union.mp hw_mem with h | h
      · exact hv₀_notS₂ h
      · exact hv₀_notPa h
    exact Function.update_of_ne hw_ne val obs
  have hS₁_sum_one : ∀ (M : CausalModel G Dom),
      (∑ val : Dom.Dom v₀, blockQ M X (S₁ ∪ S₂) S₁ (Function.update obs v₀ val)) = 1 := by
    intro M
    have hsum1 : (∑ val : Dom.Dom v₀, blockQ M X (S₁ ∪ S₂) S₁ (Function.update obs v₀ val)) =
        sumOver {v₀} (fun o => blockQ M X (S₁ ∪ S₂) S₁ o) obs := by
      have h := sumOver_insert' (D := Dom) (Z := ∅) (w := v₀) (Finset.notMem_empty v₀)
        (fun o => blockQ M X (S₁ ∪ S₂) S₁ o) obs
      simp only [sumOver_empty] at h
      simpa using h.symm
    rw [hsum1]
    have hblock : (fun o => blockQ M X (S₁ ∪ S₂) S₁ o) =
        fun o => sumOver (S₁ \ {v₀}) (M.Q S₁) o := by
      funext o
      rw [blockQ_eq_sumOver, hopen1]
    rw [hblock]
    have hdisj_v0 : Disjoint ({v₀} : Finset V) (S₁ \ {v₀}) := by simp
    have hunion_v0 : ({v₀} : Finset V) ∪ (S₁ \ {v₀}) = S₁ := by
      ext w
      by_cases hw : w = v₀
      · subst hw; simp [hv₀]
      · simp [hw]
    rw [← sumOver_union hdisj_v0, hunion_v0]
    have htarget := target_eq_sumOver M (∅ : Finset V) S₁ obs
    rw [Finset.sdiff_empty] at htarget
    rw [← htarget, QXY_empty_eq_one]
  have hsum_eq :
      (∑ val : Dom.Dom v₀,
        blockQ M₁ X (S₁ ∪ S₂) S₁ (Function.update obs v₀ val) *
        blockQ M₁ X (S₁ ∪ S₂) S₂ (Function.update obs v₀ val)) =
      (∑ val : Dom.Dom v₀,
        blockQ M₂ X (S₁ ∪ S₂) S₁ (Function.update obs v₀ val) *
        blockQ M₂ X (S₁ ∪ S₂) S₂ (Function.update obs v₀ val)) := by
    apply Finset.sum_congr rfl
    intro val _
    rw [← QXY_eq_block_mul_block M₁ hdisj hlat h12 h21,
      ← QXY_eq_block_mul_block M₂ hdisj hlat h12 h21]
    exact hT Dom M₁ M₂ h₁ h₂ heq (Function.update obs v₀ val)
  simp_rw [hS₂_indep M₁, hS₂_indep M₂, ← Finset.sum_mul, hS₁_sum_one M₁, hS₁_sum_one M₂,
    one_mul] at hsum_eq
  exact hsum_eq

/-! ### Diamond Graph Width & Invariant Engine (Purely Markovian, ALL `r ≥ 3` plus `r = 1`) -/

private lemma vB_injective {k : ℕ} : Function.Injective (vB (k := k)) := by
  intro i j hij
  have hval := congrArg Fin.val hij
  simp only [vB] at hval
  exact Fin.ext (by omega)

private lemma vA_ne_vE (k : ℕ) : vA k ≠ vE k := by
  intro h; have := congrArg Fin.val h; simp [vA, vE] at this

private lemma vB_ne_vA {k : ℕ} (i : Fin k) : vB i ≠ vA k := by
  intro h; have := congrArg Fin.val h; simp [vB, vA] at this

private lemma vB_ne_vE {k : ℕ} (i : Fin k) : vB i ≠ vE k := by
  intro h; have := congrArg Fin.val h; simp [vB, vE] at this; omega

private lemma diamond_dir_vA_vB {k : ℕ} (i : Fin k) :
    (diamondGraph k).dir (vA k) (vB i) := by
  simp only [diamondGraph, diamondDir, vA, vB, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq]
  exact Or.inl ⟨⟨trivial, by omega⟩, by omega⟩

private lemma diamond_dir_vB_vE {k : ℕ} (i : Fin k) :
    (diamondGraph k).dir (vB i) (vE k) := by
  simp only [diamondGraph, diamondDir, vB, vE, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq]
  exact Or.inr ⟨⟨by omega, by omega⟩, trivial⟩

private lemma diamond_vE_sink (k : ℕ) : ∀ v : Fin (k + 2), ¬ (diamondGraph k).dir (vE k) v := by
  intro v hdir
  simp only [diamondGraph, diamondDir, vE, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at hdir
  rcases hdir with ⟨⟨h0, _⟩, _⟩ | ⟨⟨_, hle⟩, _⟩ <;> omega

private lemma diamond_vertex_cases {k : ℕ} (v : Fin (k + 2)) :
    v = vA k ∨ (∃ i : Fin k, v = vB i) ∨ v = vE k := by
  by_cases h0 : v.val = 0
  · exact Or.inl (Fin.ext h0)
  · by_cases hE : v.val = k + 1
    · exact Or.inr (Or.inr (Fin.ext hE))
    · exact Or.inr (Or.inl ⟨⟨v.val - 1, by omega⟩, Fin.ext (by simp [vB]; omega)⟩)

private lemma margWidth_diamondK (k : ℕ) :
    margWidth (branchSet k, ({vE k} : Finset (Fin (k + 2)))) = 1 := by
  unfold margWidth
  have hset : (Finset.univ \ ({vE k} : Finset (Fin (k + 2)))) \ branchSet k = {vA k} := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton, branchSet,
      Finset.mem_image]
    rcases diamond_vertex_cases v with rfl | ⟨i, rfl⟩ | rfl
    · simp [vA_ne_vE, vB_ne_vA]
    · simp only [vB_ne_vE, not_false_eq_true, true_and, vB_ne_vA, iff_false, not_not]
      exact ⟨i, rfl⟩
    · simp [Ne.symm (vA_ne_vE k)]
  rw [hset, Finset.card_singleton]

private lemma margWidth_diamondXS {k : ℕ} (S : Finset (Fin k)) :
    margWidth (({vE k} : Finset (Fin (k + 2))), Finset.univ \ (S.image vB ∪ {vE k})) = S.card := by
  unfold margWidth
  rw [compl_compl']
  have hnot : vE k ∉ S.image (vB (k := k)) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro i _ hi
    exact vB_ne_vE i hi
  have hset : (S.image (vB (k := k)) ∪ {vE k}) \ {vE k} = S.image (vB (k := k)) := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨hv | rfl, hne⟩
      · exact hv
      · exact absurd rfl hne
    · intro hv
      exact ⟨Or.inl hv, fun h => hnot (h ▸ hv)⟩
  rw [hset, Finset.card_image_of_injective S vB_injective]

/-- **Core Diamond Invariant Preservation Theorem:**
Suppose `ℱ = insert B ℱ₀` where `1 ≤ B.card`, `B.card > r`, every `S ∈ ℱ₀` has `S.card ≤ r`,
and `1 ≤ r`. Then EVERY atom `(X, P)` derivable in `BoundedArityDerivable r` on `diamondGraph k`
from `diamondPremises k ℱ` either is semantically `PGIdentifiable` from `widthRestrict r 𝒟` OR
is literally the single wide premise `({vE k}, B.image vB ∪ {vE k})`! -/
private lemma diamond_boundedArity_preserves_inv {k r : ℕ} (hr1 : 1 ≤ r)
    (B : Finset (Fin k)) (ℱ₀ : Finset (Finset (Fin k)))
    (hB_gt : r < B.card)
    (hℱ₀_le : ∀ S ∈ ℱ₀, S.card ≤ r)
    {X P : Finset (Fin (k + 2))}
    (hder : BoundedArityDerivable r (diamondGraph k) (diamondPremises k (insert B ℱ₀)) X P) :
    PGIdentifiable (diamondGraph k) (widthRestrict r (diamondPremises k (insert B ℱ₀)))
      X (Finset.univ \ P) ∨
    (X = {vE k} ∧ P = B.image vB ∪ {vE k}) := by
  set G := diamondGraph k
  set 𝒟 := diamondPremises k (insert B ℱ₀)
  set P_B : Finset (Fin (k + 2)) := B.image vB ∪ {vE k}
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hAnc_PB : G.ancIn P_B {vE k} = P_B := by
    apply Finset.Subset.antisymm (G.ancIn_subset _ _)
    intro v hv
    rcases Finset.mem_union.mp hv with hvB | hvE
    · rcases Finset.mem_image.mp hvB with ⟨j, hj, rfl⟩
      exact G.ancIn_closed hv
        (G.subset_ancIn (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
          (Finset.mem_singleton_self _))
        (diamond_dir_vB_vE j)
    · exact G.subset_ancIn (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ (Finset.mem_singleton_self _))) hvE
  have hPB_unique_up : ∀ Q : Finset (Fin (k + 2)),
      {vE k} ⊆ Q → G.ancIn Q {vE k} = P_B → Q = P_B := by
    intro Q hEQ hanc
    apply Finset.Subset.antisymm
    · intro v hvQ
      rcases diamond_vertex_cases v with rfl | ⟨i, rfl⟩ | rfl
      · rcases hB_ne with ⟨j, hj⟩
        have hvBj : vB j ∈ G.ancIn Q {vE k} := by
          rw [hanc]; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
        have hvA_in : vA k ∈ G.ancIn Q {vE k} :=
          G.ancIn_closed hvQ hvBj (diamond_dir_vA_vB j)
        rwa [hanc] at hvA_in
      · have hvE_in : vE k ∈ G.ancIn Q {vE k} :=
          G.subset_ancIn hEQ (Finset.mem_singleton_self _)
        have hvBi_in : vB i ∈ G.ancIn Q {vE k} :=
          G.ancIn_closed hvQ hvE_in (diamond_dir_vB_vE i)
        rwa [hanc] at hvBi_in
      · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    · rw [← hanc]; exact G.ancIn_subset Q {vE k}
  induction hder with
  | @input p hp =>
    by_cases hw : margWidth p ≤ r
    · left
      intro Dom M₁ M₂ _ _ heq obs
      rw [compl_compl']
      exact heq p (Finset.mem_filter.mpr ⟨hp, hw⟩) obs
    · right
      simp only [𝒟, diamondPremises, Finset.mem_insert, Finset.mem_image] at hp
      rcases hp with rfl | ⟨S, hS, rfl⟩
      · exfalso; apply hw; rw [margWidth_diamondK]; exact hr1
      · rcases hS with rfl | hS0
        · refine ⟨rfl, ?_⟩; rw [compl_compl']
        · exfalso; apply hw; rw [margWidth_diamondXS]; exact hℱ₀_le S hS0
  | empty P =>
    left
    intro Dom M₁ M₂ _ _ _ obs
    rw [QXY_empty_eq_one, QXY_empty_eq_one]
  | @canon_down X P hXP _ ih =>
    rcases ih with hPG | ⟨rfl, rfl⟩
    · left
      intro Dom M₁ M₂ h₁ h₂ heq obs
      rw [← QXY_canon M₁ hXP, ← QXY_canon M₂ hXP]
      exact hPG Dom M₁ M₂ h₁ h₂ heq obs
    · right
      exact ⟨rfl, hAnc_PB⟩
  | @canon_up X P hXP _ ih =>
    rcases ih with hPG | ⟨rfl, hanc⟩
    · left
      intro Dom M₁ M₂ h₁ h₂ heq obs
      rw [QXY_canon M₁ hXP, QXY_canon M₂ hXP]
      exact hPG Dom M₁ M₂ h₁ h₂ heq obs
    · right
      exact ⟨rfl, hPB_unique_up P hXP hanc⟩
  | @r1 X P X' hXP hX'X _ ih =>
    rcases ih with hPG | ⟨rfl, rfl⟩
    · left
      intro Dom M₁ M₂ h₁ h₂ heq obs
      rw [QXY_canon M₁ (hX'X.trans hXP), QXY_canon M₂ (hX'X.trans hXP),
        PGIDHorizon.QXY_subset_sdiff_anc M₁ hXP hX'X, PGIDHorizon.QXY_subset_sdiff_anc M₂ hXP hX'X]
      exact sumOver_congr (fun o _ => hPG Dom M₁ M₂ h₁ h₂ heq o)
    · rcases Finset.subset_singleton_iff.mp hX'X with rfl | rfl
      · left
        intro Dom M₁ M₂ _ _ _ obs
        rw [QXY_empty_eq_one, QXY_empty_eq_one]
      · right; exact ⟨rfl, rfl⟩
  | @r2 X P C hXP hanc _ ih =>
    rcases ih with hPG | ⟨rfl, rfl⟩
    · left
      intro Dom M₁ M₂ h₁ h₂ heq obs
      exact PGIDHorizon.QXY_latProj_ccompOfSet_eq_of_QXY_eq (C := C) h₁ h₂ hXP hanc
        (hPG Dom M₁ M₂ h₁ h₂ heq) obs
    · have hsub : PGIDHorizon.latProjCCompOfSet G (P_B \ {vE k}) {vE k} C ⊆ {vE k} :=
        latProjCCompOfSet_sub G (P_B \ {vE k}) {vE k} C
      rcases Finset.subset_singleton_iff.mp hsub with h0 | h1
      · left
        rw [h0]
        intro Dom M₁ M₂ _ _ _ obs
        rw [QXY_empty_eq_one, QXY_empty_eq_one]
      · right
        rw [h1]
        refine ⟨rfl, ?_⟩
        classical
        ext v
        simp only [latProjBlock, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
          Finset.mem_sdiff]
        constructor
        · rintro (rfl | ⟨⟨hvPB, _⟩, _⟩)
          · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
          · exact hvPB
        · intro hvPB
          rcases Finset.mem_union.mp hvPB with hvB | hvE
          · rcases Finset.mem_image.mp hvB with ⟨j, hj, rfl⟩
            refine Or.inr ⟨⟨hvPB, vB_ne_vE j⟩, vE k, rfl, ?_⟩
            exact Relation.ReflTransGen.single
              ⟨Finset.mem_sdiff.mpr ⟨hvPB, Finset.notMem_singleton.mpr (vB_ne_vE j)⟩,
               diamond_dir_vB_vE j⟩
          · exact Or.inl (Finset.mem_singleton.mp hvE)
  | @r4 X S₁ S₂ hdisj hlat h12 h21 _ _ ihT ih1 =>
    rcases ihT with hT_PG | ⟨rfl, hU⟩
    · rcases ih1 with h1_PG | ⟨hopen1, rfl⟩
      · left
        intro Dom M₁ M₂ h₁ h₂ heq obs
        have eT := hT_PG Dom M₁ M₂ h₁ h₂ heq obs
        have e1 := h1_PG Dom M₁ M₂ h₁ h₂ heq obs
        rw [QXY_eq_block_mul_block M₁ hdisj hlat h12 h21,
          QXY_eq_block_mul_block M₂ hdisj hlat h12 h21] at eT
        have hpos : 0 < blockQ M₁ X (S₁ ∪ S₂) S₁ obs := M₁.QXY_pos_of_isPositive h₁ _ _ obs
        have e1' : blockQ M₁ X (S₁ ∪ S₂) S₁ obs = blockQ M₂ X (S₁ ∪ S₂) S₁ obs := e1
        show blockQ M₁ X (S₁ ∪ S₂) S₂ obs = blockQ M₂ X (S₁ ∪ S₂) S₂ obs
        rw [← e1'] at eT
        exact mul_left_cancel₀ (ne_of_gt hpos) eT
      · left
        exact r4_sink_elim (diamond_vE_sink k)
          (Finset.mem_union_right _ (Finset.mem_singleton_self _))
          hdisj hlat h12 h21 hopen1 hT_PG
    · have hvE_mem : vE k ∈ S₁ ∪ S₂ := by
        rw [hU]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      rcases Finset.mem_union.mp hvE_mem with hvE1 | hvE2
      · have hS₂_empty : S₂ = ∅ := by
          ext w
          simp only [Finset.notMem_empty, iff_false]
          intro hw2
          have hwPB : w ∈ P_B := hU ▸ Finset.mem_union_right _ hw2
          rcases Finset.mem_union.mp hwPB with hwB | hwE
          · rcases Finset.mem_image.mp hwB with ⟨j, _, rfl⟩
            have := h12 (vE k) hvE1 (vB j) hw2 (diamond_dir_vB_vE j)
            exact vB_ne_vE j (Finset.mem_singleton.mp this)
          · exact Finset.disjoint_left.mp hdisj hvE1 (Finset.mem_singleton.mp hwE ▸ hw2)
        left
        rw [hS₂_empty]
        have hopen_empty : openIdx G {vE k} (S₁ ∪ ∅) ∅ = ∅ := by simp [openIdx]
        rw [hopen_empty]
        intro Dom M₁ M₂ _ _ _ obs
        rw [QXY_empty_eq_one, QXY_empty_eq_one]
      · have hS₁_empty : S₁ = ∅ := by
          ext w
          simp only [Finset.notMem_empty, iff_false]
          intro hw1
          have hwPB : w ∈ P_B := hU ▸ Finset.mem_union_left _ hw1
          rcases Finset.mem_union.mp hwPB with hwB | hwE
          · rcases Finset.mem_image.mp hwB with ⟨j, _, rfl⟩
            have := h21 (vE k) hvE2 (vB j) hw1 (diamond_dir_vB_vE j)
            exact vB_ne_vE j (Finset.mem_singleton.mp this)
          · exact Finset.disjoint_right.mp hdisj hvE2 (Finset.mem_singleton.mp hwE ▸ hw1)
        right
        have hS₂_eq : S₂ = P_B := by rw [← hU, hS₁_empty, Finset.empty_union]
        refine ⟨?_, hS₂_eq⟩
        rw [hS₁_empty, Finset.empty_union, hS₂_eq]
        ext v
        simp [openIdx, paSet, P_B]
  | @semWidth 𝒟' X P hw _ hPG ih =>
    left
    refine PGIdentifiable_trans (fun p hp => ?_) hPG
    rcases ih p hp with hPGp | ⟨hp1, hp2⟩
    · rwa [compl_compl'] at hPGp
    · exfalso
      have hwp : margWidth p ≤ r := hw p hp
      have hcard : margWidth p = B.card := by
        have hp2' : p.2 = Finset.univ \ P_B := by
          rw [← compl_compl' p.2, hp2]
        have hpeq : p = ({vE k}, Finset.univ \ P_B) := Prod.ext hp1 hp2'
        rw [hpeq]
        exact margWidth_diamondXS B
      omega

/-- Concrete disjoint subsets `A_r = {0, ..., r - 1}` and `B_r = {r, ..., 2r}` inside `Fin (2r + 1)`. -/
def diamondSetA (r : ℕ) : Finset (Fin (2 * r + 1)) :=
  Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r)

def diamondSetB (r : ℕ) : Finset (Fin (2 * r + 1)) :=
  Finset.univ.filter (fun i : Fin (2 * r + 1) => r ≤ i.val)

/-- The separating branch-subset family `ℱ_r = singletons ∪ {A_r, B_r}` on `diamondGraph (2r + 1)`. -/
def diamondFam (r : ℕ) : Finset (Finset (Fin (2 * r + 1))) :=
  insert (diamondSetB r)
    (insert (diamondSetA r)
      ((Finset.univ : Finset (Fin (2 * r + 1))).image (fun i => ({i} : Finset (Fin (2 * r + 1))))))

private lemma card_diamondSetA (r : ℕ) : (diamondSetA r).card = r := by
  have hbij : (diamondSetA r).card = (Finset.univ : Finset (Fin r)).card := by
    refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a₁ _ a₂ _ h
      exact Fin.ext (congrArg (Fin.val (n := r)) h)
    · intro b _
      exact ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private lemma disjoint_diamondSetA_B (r : ℕ) : Disjoint (diamondSetA r) (diamondSetB r) := by
  rw [Finset.disjoint_left]
  intro i hiA hiB
  simp only [diamondSetA, diamondSetB, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiB
  omega

private lemma union_diamondSetA_B (r : ℕ) : diamondSetA r ∪ diamondSetB r = Finset.univ := by
  ext i
  simp only [diamondSetA, diamondSetB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and, iff_true]
  omega

private lemma card_diamondSetB (r : ℕ) : (diamondSetB r).card = r + 1 := by
  have hsum := Finset.card_union_of_disjoint (disjoint_diamondSetA_B r)
  rw [union_diamondSetA_B r, Finset.card_univ, Fintype.card_fin, card_diamondSetA r] at hsum
  omega

/-- For EVERY `r ≥ 1`, `diamondPremises (2r + 1) (diamondFam r)` is `PGIdentifiable`, and in fact
both `WidthBoundedIdentifies (r + 1)` and `BoundedArityIdentifies (r + 1)` hold! -/
theorem diamondFam_PGIdentifiable (r : ℕ) (hr : 1 ≤ r) :
    PGIdentifiable (diamondGraph (2 * r + 1))
      (diamondPremises (2 * r + 1) (diamondFam r)) {vE (2 * r + 1)} ∅ := by
  have hA := card_diamondSetA r
  have hB := card_diamondSetB r
  have hcop : Nat.Coprime ((diamondSetA r).card - 1) ((diamondSetB r).card - 1) := by
    rw [hA, hB]
    have h1 : r + 1 - 1 = (r - 1) + 1 := by omega
    rw [h1]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  refine diamond_PGIdentifiable_of_disjoint_coprime (2 * r + 1) (diamondFam r)
    (diamondSetA r) (diamondSetB r) (by omega) (by omega) (by omega)
    (disjoint_diamondSetA_B r) hcop ?_ ?_ ?_
  · intro i
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · exact Finset.mem_insert_self _ _

theorem diamondFam_widthBounded_succ (r : ℕ) (hr : 1 ≤ r) :
    WidthBoundedIdentifies (r + 1) (diamondGraph (2 * r + 1))
      (diamondPremises (2 * r + 1) (diamondFam r)) {vE (2 * r + 1)} ∅ := by
  unfold WidthBoundedIdentifies
  have hEq : widthRestrict (r + 1) (diamondPremises (2 * r + 1) (diamondFam r)) =
      diamondPremises (2 * r + 1) (diamondFam r) := by
    apply Finset.filter_true_of_mem
    intro p hp
    simp only [diamondPremises, Finset.mem_insert, Finset.mem_image] at hp
    rcases hp with rfl | ⟨S, hS, rfl⟩
    · rw [margWidth_diamondK]; omega
    · rw [margWidth_diamondXS]
      simp only [diamondFam, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hS
      rcases hS with rfl | rfl | ⟨i, rfl⟩
      · rw [card_diamondSetB]
      · rw [card_diamondSetA]; omega
      · rw [Finset.card_singleton]; omega
  rw [hEq]
  exact diamondFam_PGIdentifiable r hr

theorem diamondFam_boundedArity_succ (r : ℕ) (hr : 1 ≤ r) :
    BoundedArityIdentifies (r + 1) (diamondGraph (2 * r + 1))
      (diamondPremises (2 * r + 1) (diamondFam r)) {vE (2 * r + 1)} ∅ :=
  widthBounded_to_boundedArity (diamondFam_widthBounded_succ r hr)

/-- For EVERY `r ≥ 3`, `BoundedArityIdentifies r` (and `WidthBoundedIdentifies r`) STRICTLY FAILS
on `diamondGraph (2r + 1)` with `diamondFam r`, via the `ℤ_{r - 1}` Fourier obstruction! -/
theorem diamondFam_not_boundedArity (r : ℕ) (hr : 3 ≤ r) :
    ¬ BoundedArityIdentifies r (diamondGraph (2 * r + 1))
      (diamondPremises (2 * r + 1) (diamondFam r)) {vE (2 * r + 1)} ∅ := by
  set k := 2 * r + 1
  set ℱ₀ : Finset (Finset (Fin k)) :=
    insert (diamondSetA r) ((Finset.univ : Finset (Fin k)).image (fun i => ({i} : Finset (Fin k))))
  have hℱ₀_le : ∀ S ∈ ℱ₀, S.card ≤ r := by
    intro S hS
    simp only [ℱ₀, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hS
    rcases hS with rfl | ⟨i, rfl⟩
    · rw [card_diamondSetA]
    · rw [Finset.card_singleton]; omega
  intro hder
  have hinv := diamond_boundedArity_preserves_inv (k := k) (r := r) (by omega)
    (diamondSetB r) ℱ₀ (by rw [card_diamondSetB]; omega) hℱ₀_le hder
  rw [Finset.sdiff_empty] at hinv
  rcases hinv with hPG | ⟨_, huniv⟩
  · -- Reduce `widthRestrict r (diamondPremises k (diamondFam r))` to `diamondPremises k ℱ₀`,
    -- where every `S ∈ ℱ₀` satisfies `|S| ≡ 1 (mod (r - 1))` with `d = r - 1 ≥ 2`!
    have hsub : widthRestrict r (diamondPremises k (insert (diamondSetB r) ℱ₀)) ⊆
        diamondPremises k ℱ₀ := by
      intro p hp
      simp only [widthRestrict, Finset.mem_filter, diamondPremises, Finset.mem_insert,
        Finset.mem_image] at hp ⊢
      rcases hp with ⟨rfl | ⟨S, hS, rfl⟩, hw⟩
      · exact Or.inl rfl
      · rcases hS with rfl | hS0
        · exfalso
          rw [margWidth_diamondXS, card_diamondSetB] at hw
          omega
        · exact Or.inr ⟨S, hS0, rfl⟩
    have hPG0 : PGIdentifiable (diamondGraph k) (diamondPremises k ℱ₀) {vE k} ∅ := by
      have h1 := PGIdentifiable_mono' hsub hPG
      simpa using h1
    apply diamond_not_PGIdentifiable_of_mod_dvd k (r - 1) (by omega) (by omega) ℱ₀ ?_ hPG0
    intro S hS
    simp only [ℱ₀, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hS
    rcases hS with rfl | ⟨i, rfl⟩
    · rw [card_diamondSetA]
      have hmod : ((r - 1) * 1 + 1) % (r - 1) = 1 % (r - 1) := Nat.mul_add_mod (r - 1) 1 1
      rwa [show (r - 1) * 1 + 1 = r by omega] at hmod
    · rw [Finset.card_singleton]
  · have hA_in : vA k ∈ (Finset.univ : Finset (Fin (k + 2))) := Finset.mem_univ _
    rw [huniv] at hA_in
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hA_in
    rcases hA_in with ⟨i, _, hi⟩ | hAE
    · exact vB_ne_vA i hi
    · exact vA_ne_vE k hAE

theorem diamondFam_not_widthBounded (r : ℕ) (hr : 3 ≤ r) :
    ¬ WidthBoundedIdentifies r (diamondGraph (2 * r + 1))
      (diamondPremises (2 * r + 1) (diamondFam r)) {vE (2 * r + 1)} ∅ :=
  fun h => diamondFam_not_boundedArity r hr (widthBounded_to_boundedArity h)

/-! ### Base Separations at `r = 1` (`diamondGraph 3`) and `r = 2` (`chain5Graph`) -/

/-- `r = 1` witness on `diamondGraph 3`: `ℱ = singletons ∪ {{0, 1}}`. -/
private def diamond1Fam : Finset (Finset (Fin 3)) :=
  insert ({0, 1} : Finset (Fin 3))
    ((Finset.univ : Finset (Fin 3)).image (fun i => ({i} : Finset (Fin 3))))

private theorem diamond1Fam_widthBounded_2 :
    WidthBoundedIdentifies 2 (diamondGraph 3) (diamondPremises 3 diamond1Fam) {vE 3} ∅ := by
  unfold WidthBoundedIdentifies
  have hEq : widthRestrict 2 (diamondPremises 3 diamond1Fam) = diamondPremises 3 diamond1Fam := by
    apply Finset.filter_true_of_mem
    intro p hp
    simp only [diamondPremises, Finset.mem_insert, Finset.mem_image] at hp
    rcases hp with rfl | ⟨S, hS, rfl⟩
    · rw [margWidth_diamondK]; omega
    · rw [margWidth_diamondXS]
      simp only [diamond1Fam, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hS
      rcases hS with rfl | ⟨i, rfl⟩
      · decide
      · rw [Finset.card_singleton]; omega
  rw [hEq]
  refine diamond_PGIdentifiable_of_disjoint_coprime 3 diamond1Fam {0, 1} {2}
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_
  · intro i
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩)

private theorem diamond1Fam_not_boundedArity_1 :
    ¬ BoundedArityIdentifies 1 (diamondGraph 3) (diamondPremises 3 diamond1Fam) {vE 3} ∅ := by
  set ℱ₀ : Finset (Finset (Fin 3)) :=
    (Finset.univ : Finset (Fin 3)).image (fun i => ({i} : Finset (Fin 3)))
  intro hder
  have hinv := diamond_boundedArity_preserves_inv (k := 3) (r := 1) le_rfl
    ({0, 1} : Finset (Fin 3)) ℱ₀ (by decide) (fun S hS => by
      simp only [ℱ₀, Finset.mem_image, Finset.mem_univ, true_and] at hS
      rcases hS with ⟨i, rfl⟩; simp) hder
  rw [Finset.sdiff_empty] at hinv
  rcases hinv with hPG | ⟨_, huniv⟩
  · have hsub : widthRestrict 1 (diamondPremises 3 (insert {0, 1} ℱ₀)) ⊆ diamondPremises 3 ℱ₀ := by
      intro p hp
      simp only [widthRestrict, Finset.mem_filter, diamondPremises, Finset.mem_insert,
        Finset.mem_image] at hp ⊢
      rcases hp with ⟨rfl | ⟨S, hS, rfl⟩, hw⟩
      · exact Or.inl rfl
      · rcases hS with rfl | hS0
        · exfalso; rw [margWidth_diamondXS] at hw; exact absurd hw (by decide)
        · exact Or.inr ⟨S, hS0, rfl⟩
    have hPG0 : PGIdentifiable (diamondGraph 3) (diamondPremises 3 ℱ₀) {vE 3} ∅ := by
      have h1 := PGIdentifiable_mono' hsub hPG
      simpa using h1
    apply diamond_not_PGIdentifiable_of_mod_dvd 3 2 (by decide) le_rfl ℱ₀ ?_ hPG0
    intro S hS
    simp only [ℱ₀, Finset.mem_image, Finset.mem_univ, true_and] at hS
    rcases hS with ⟨i, rfl⟩
    simp
  · have hA_in : vA 3 ∈ (Finset.univ : Finset (Fin 5)) := Finset.mem_univ _
    rw [huniv] at hA_in
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hA_in
    rcases hA_in with ⟨i, _, hi⟩ | hAE
    · exact vB_ne_vA i hi
    · exact vA_ne_vE 3 hAE

/-- Purely Markovian 5-node directed chain `0 → 1 → 2 → 3 → 4` (`r = 2` vs `r = 3` witness). -/
private def chain5Dir (u v : Fin 5) : Bool := u.val + 1 == v.val

private def chain5Graph : SemiMarkovianGraph (Fin 5) Empty where
  dir u v := chain5Dir u v = true
  decDir u v := inferInstanceAs (Decidable (chain5Dir u v = true))
  acyclic := by
    intro v h
    have hlt : ∀ u w : Fin 5, Relation.TransGen (fun a b => chain5Dir a b = true) u w → u.val < w.val := by
      intro u w hr; induction hr with
      | single hab =>
        simp only [chain5Dir, beq_iff_eq] at hab; omega
      | tail _ hab ih =>
        simp only [chain5Dir, beq_iff_eq] at hab; omega
    exact lt_irrefl _ (hlt v v h)
  uChild₁ u := u.elim
  uChild₂ u := u.elim
  uChild_ne u := u.elim

private def chain5Premises : Finset (Finset (Fin 5) × Finset (Fin 5)) :=
  {({0}, {1, 2, 3, 4}), ({4}, {0})}

private def chain5Prem0 : Finset (Finset (Fin 5) × Finset (Fin 5)) :=
  {({0}, {1, 2, 3, 4})}

private lemma chain5_PGIdentifiable :
    PGIdentifiable chain5Graph chain5Premises ({4} : Finset (Fin 5)) ∅ := by
  have hcompl : (Finset.univ : Finset (Fin 5)) \ (({0} : Finset (Fin 5)) ∪ ∅ ∪ {1, 2, 3, 4}) = ∅ := by
    decide
  rw [← hcompl]
  refine r3_PGIdentifiable (G := chain5Graph) (𝒟 := chain5Premises)
    (A := {0}) (Mid := ∅) (L := {1, 2, 3, 4}) (X := {4})
    (by decide) (by decide) (by decide)
    (fun u => u.elim) (fun u => u.elim) (fun u => u.elim) ?_ ?_ ?_
  · have ho : openIdx chain5Graph {4} ({0} ∪ ∅ ∪ {1, 2, 3, 4}) ({0} ∪ ∅) = {0} := by decide
    have hc : Finset.univ \ (({0} : Finset (Fin 5)) ∪ ∅) = {1, 2, 3, 4} := by decide
    rw [ho, hc]
    intro Dom M₁ M₂ _ _ heq obs
    exact heq ({0}, {1, 2, 3, 4}) (by decide) obs
  · have ho : openIdx chain5Graph {4} ({0} ∪ ∅ ∪ {1, 2, 3, 4}) (∅ ∪ {1, 2, 3, 4}) = {4} := by decide
    have hc : Finset.univ \ ((∅ : Finset (Fin 5)) ∪ {1, 2, 3, 4}) = {0} := by decide
    rw [ho, hc]
    intro Dom M₁ M₂ _ _ heq obs
    exact heq ({4}, {0}) (by decide) obs
  · have ho : openIdx chain5Graph {4} ({0} ∪ ∅ ∪ {1, 2, 3, 4}) ∅ = ∅ := by decide
    rw [ho]
    intro Dom M₁ M₂ _ _ _ obs
    rw [QXY_empty_eq_one, QXY_empty_eq_one]

private lemma chain5_widthBounded_3 :
    WidthBoundedIdentifies 3 chain5Graph chain5Premises ({4} : Finset (Fin 5)) ∅ := by
  unfold WidthBoundedIdentifies
  have hEq : widthRestrict 3 chain5Premises = chain5Premises := by
    apply Finset.filter_true_of_mem
    intro p hp
    simp only [chain5Premises, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  rw [hEq]
  exact chain5_PGIdentifiable

private lemma chain5_prem0_not_PGIdentifiable :
    ¬ PGIdentifiable chain5Graph chain5Prem0 ({4} : Finset (Fin 5)) ∅ := by
  intro hid
  let Dom : ObsDomain (Fin 5) :=
    { Dom := fun _ => Bool, fin := fun _ => inferInstance,
      dec := fun _ => inferInstance, nonempty := fun _ => ⟨false⟩ }
  let mkM : (q : ℝ) → (0 < q) → (q < 1) → CausalModel chain5Graph Dom := fun q hq0 hq1 =>
    { DomU := fun u => u.elim
      finU := fun u => u.elim
      decU := fun u => u.elim
      nonemptyU := fun u => u.elim
      pU := fun u => u.elim
      pU_nonneg := fun u => u.elim
      pU_sum_one := fun u => u.elim
      pV := fun v obs _ => if v = 4 then (if obs 4 then q else 1 - q) else (1 / 2 : ℝ)
      pV_nonneg := fun v obs _ => by split_ifs <;> linarith
      pV_local := fun v o₁ o₂ _ _ hv _ _ => by
        by_cases hv4 : v = 4
        · subst hv4; simp [hv]
        · simp [hv4]
      pV_sum_one := fun v obs _ => by
        rw [Fintype.sum_bool]
        by_cases hv4 : v = 4
        · subst hv4; simp
        · simp [hv4]; norm_num }
  let M₁ := mkM (1 / 2) (by norm_num) (by norm_num)
  let M₂ := mkM (3 / 4) (by norm_num) (by norm_num)
  have hQ_eq : ∀ q hq0 hq1 (S : Finset (Fin 5)) (o : ObsAssign Dom),
      (mkM q hq0 hq1).Q S o = ∏ v ∈ S, (mkM q hq0 hq1).pV v o (fun u => u.elim) := by
    intro q hq0 hq1 S o
    unfold CausalModel.Q
    let u0 : ∀ u : Empty, (mkM q hq0 hq1).DomU u := fun u => u.elim
    trans ((∏ v ∈ S, (mkM q hq0 hq1).pV v o u0) * ∏ u : Empty, (mkM q hq0 hq1).pU u (u0 u))
    · apply Finset.sum_eq_single u0
      · intro f _ hf; exact absurd (funext fun u => u.elim) hf
      · intro h; simp at h; exact absurd (funext fun u => u.elim) h
    · have hempty : (∏ u : Empty, (mkM q hq0 hq1).pU u (u0 u)) = 1 :=
        Finset.prod_eq_one (fun u _ => u.elim)
      rw [hempty, mul_one]
  have hpos : ∀ q hq0 hq1, (mkM q hq0 hq1).IsPositive := by
    intro q hq0 hq1 obs
    unfold CausalModel.Pobs
    rw [hQ_eq q hq0 hq1]
    apply Finset.prod_pos
    intro v _
    dsimp only [mkM]
    split_ifs <;> linarith
  have heq : ∀ p ∈ chain5Prem0, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs := by
    intro p hp obs
    have hp0 : p = ({0}, {1, 2, 3, 4}) := Finset.mem_singleton.mp hp
    subst hp0
    have hcomp : Finset.univ \ ({1, 2, 3, 4} : Finset (Fin 5)) = {0} := by decide
    have hU : ({0} : Finset (Fin 5)) ∪ {1, 2, 3, 4} = Finset.univ := by decide
    unfold CausalModel.QXY
    rw [hcomp, hU]
    have hfilt : Finset.univ.filter (fun o : ObsAssign Dom => AgreeOn Finset.univ o obs) = {obs} := by
      ext o
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, AgreeOn]
      exact ⟨fun h => funext fun v => h v trivial, fun h v _ => congrFun h v⟩
    rw [hfilt, Finset.sum_singleton, Finset.sum_singleton]
    dsimp only [M₁, M₂]
    rw [hQ_eq (1 / 2) (by norm_num) (by norm_num), hQ_eq (3 / 4) (by norm_num) (by norm_num)]
    simp [mkM]
  let obsT : ObsAssign Dom := fun _ => true
  have hTeq := hid Dom M₁ M₂ (hpos (1 / 2) (by norm_num) (by norm_num)) (hpos (3 / 4) (by norm_num) (by norm_num)) heq obsT
  have heval : ∀ q hq0 hq1, (mkM q hq0 hq1).QXY ({4} : Finset (Fin 5)) ∅ obsT = q := by
    intro q hq0 hq1
    have hQ : ∀ o : ObsAssign Dom,
        (mkM q hq0 hq1).Q Finset.univ o =
          (if o 4 then q else 1 - q) * (1 / 2 : ℝ) ^ 4 := by
      intro o
      rw [hQ_eq q hq0 hq1, Fin.prod_univ_five]
      dsimp only [mkM]
      simp only [Fin.reduceEq, ↓reduceIte]
      ring
    unfold CausalModel.QXY
    rw [Finset.sdiff_empty, Finset.union_empty]
    simp_rw [hQ]
    let e : (Fin 4 → Bool) ≃ {o : ObsAssign Dom // AgreeOn ({4} : Finset (Fin 5)) o obsT} :=
      { toFun := fun f =>
          ⟨fun v => if h : v.val < 4 then f ⟨v.val, h⟩ else true, by
            intro v hv
            have hv4 : v = 4 := Finset.mem_singleton.mp hv
            subst hv4; simp [obsT]⟩
        invFun := fun o i => o.1 ⟨i.val, by omega⟩
        left_inv := fun f => funext fun i => by simp [i.isLt]
        right_inv := fun ⟨o, ho⟩ => Subtype.ext (funext fun v => by
          by_cases hv : v.val < 4
          · simp [hv]
          · have hv4 : v = 4 := Fin.ext (by omega)
            subst hv4
            have := ho 4 (Finset.mem_singleton_self 4)
            simp [obsT] at this ⊢
            exact this.symm) }
    rw [← Finset.sum_attach (Finset.univ.filter (fun o : ObsAssign Dom => AgreeOn {4} o obsT))]
    have hrew : (∑ o ∈ (Finset.univ.filter (fun o : ObsAssign Dom => AgreeOn {4} o obsT)).attach,
        (if o.1 4 then q else 1 - q) * (1 / 2 : ℝ) ^ 4) =
        ∑ o : {o : ObsAssign Dom // AgreeOn ({4} : Finset (Fin 5)) o obsT},
          (if o.1 4 then q else 1 - q) * (1 / 2 : ℝ) ^ 4 := by
      refine Finset.sum_bij (fun o _ => ⟨o.1, (Finset.mem_filter.mp o.2).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a₁ _ a₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
      · intro b _
        exact ⟨⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩⟩, Finset.mem_attach _ _, rfl⟩
      · intro _ _; rfl
    rw [hrew, ← Equiv.sum_comp e]
    have hconst : ∀ f : Fin 4 → Bool,
        (if (e f).1 4 then q else 1 - q) * (1 / 2 : ℝ) ^ 4 = q * (1 / 2 : ℝ) ^ 4 := by
      intro f; simp [e]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
    ring
  dsimp only [M₁, M₂] at hTeq
  rw [heval (1 / 2) (by norm_num) (by norm_num), heval (3 / 4) (by norm_num) (by norm_num)] at hTeq
  norm_num at hTeq

private lemma chain5_not_boundedArity_2 :
    ¬ BoundedArityIdentifies 2 chain5Graph chain5Premises ({4} : Finset (Fin 5)) ∅ := by
  have hinv : ∀ {X P : Finset (Fin 5)},
      BoundedArityDerivable 2 chain5Graph chain5Premises X P →
      PGIdentifiable chain5Graph chain5Prem0 X (Finset.univ \ P) ∨
        (X = {4} ∧ P = {1, 2, 3, 4}) := by
    intro X P hder
    induction hder with
    | @input p hp =>
      simp only [chain5Premises, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · left
        intro Dom M₁ M₂ _ _ heq obs
        rw [compl_compl']
        exact heq ({0}, {1, 2, 3, 4}) (Finset.mem_singleton_self _) obs
      · right; exact ⟨rfl, by decide⟩
    | empty P =>
      left
      intro Dom M₁ M₂ _ _ _ obs
      rw [QXY_empty_eq_one, QXY_empty_eq_one]
    | @canon_down X P hXP _ ih =>
      rcases ih with hPG | ⟨rfl, rfl⟩
      · left
        intro Dom M₁ M₂ h₁ h₂ heq obs
        rw [← QXY_canon M₁ hXP, ← QXY_canon M₂ hXP]
        exact hPG Dom M₁ M₂ h₁ h₂ heq obs
      · right
        refine ⟨rfl, ?_⟩
        apply Finset.Subset.antisymm (chain5Graph.ancIn_subset _ _)
        intro v hv
        have h4 : (4 : Fin 5) ∈ chain5Graph.ancIn {1, 2, 3, 4} {4} :=
          chain5Graph.subset_ancIn (by decide) (by decide)
        have h3 : (3 : Fin 5) ∈ chain5Graph.ancIn {1, 2, 3, 4} {4} :=
          chain5Graph.ancIn_closed (by decide) h4 (by decide)
        have h2 : (2 : Fin 5) ∈ chain5Graph.ancIn {1, 2, 3, 4} {4} :=
          chain5Graph.ancIn_closed (by decide) h3 (by decide)
        have h1 : (1 : Fin 5) ∈ chain5Graph.ancIn {1, 2, 3, 4} {4} :=
          chain5Graph.ancIn_closed (by decide) h2 (by decide)
        fin_cases v <;> simp_all
    | @canon_up X P hXP _ ih =>
      rcases ih with hPG | ⟨rfl, hanc⟩
      · left
        intro Dom M₁ M₂ h₁ h₂ heq obs
        rw [QXY_canon M₁ hXP, QXY_canon M₂ hXP]
        exact hPG Dom M₁ M₂ h₁ h₂ heq obs
      · right
        refine ⟨rfl, ?_⟩
        apply Finset.Subset.antisymm
        · intro v hvP
          fin_cases v
          · have h1 : (1 : Fin 5) ∈ chain5Graph.ancIn P {4} := by rw [hanc]; decide
            have h0 : (0 : Fin 5) ∈ chain5Graph.ancIn P {4} :=
              chain5Graph.ancIn_closed hvP h1 (by decide)
            rw [hanc] at h0; exact absurd h0 (by decide)
          · decide
          · decide
          · decide
          · decide
        · rw [← hanc]; exact chain5Graph.ancIn_subset P {4}
    | @r1 X P X' hXP hX'X _ ih =>
      rcases ih with hPG | ⟨rfl, rfl⟩
      · left
        intro Dom M₁ M₂ h₁ h₂ heq obs
        rw [QXY_canon M₁ (hX'X.trans hXP), QXY_canon M₂ (hX'X.trans hXP),
          PGIDHorizon.QXY_subset_sdiff_anc M₁ hXP hX'X, PGIDHorizon.QXY_subset_sdiff_anc M₂ hXP hX'X]
        exact sumOver_congr (fun o _ => hPG Dom M₁ M₂ h₁ h₂ heq o)
      · rcases Finset.subset_singleton_iff.mp hX'X with rfl | rfl
        · left
          intro Dom M₁ M₂ _ _ _ obs
          rw [QXY_empty_eq_one, QXY_empty_eq_one]
        · right; exact ⟨rfl, rfl⟩
    | @r2 X P C hXP hanc _ ih =>
      rcases ih with hPG | ⟨rfl, rfl⟩
      · left
        intro Dom M₁ M₂ h₁ h₂ heq obs
        exact PGIDHorizon.QXY_latProj_ccompOfSet_eq_of_QXY_eq (C := C) h₁ h₂ hXP hanc
          (hPG Dom M₁ M₂ h₁ h₂ heq) obs
      · have hsub : PGIDHorizon.latProjCCompOfSet chain5Graph ({1, 2, 3, 4} \ {4}) {4} C ⊆ {4} :=
          latProjCCompOfSet_sub chain5Graph ({1, 2, 3, 4} \ {4}) {4} C
        rcases Finset.subset_singleton_iff.mp hsub with h0 | h1
        · left
          rw [h0]
          intro Dom M₁ M₂ _ _ _ obs
          rw [QXY_empty_eq_one, QXY_empty_eq_one]
        · right
          rw [h1]
          refine ⟨rfl, ?_⟩
          have hW : ({1, 2, 3, 4} : Finset (Fin 5)) \ {4} = {1, 2, 3} := by decide
          rw [hW]
          have hr3 : reachVia chain5Graph {1, 2, 3} 3 4 :=
            Relation.ReflTransGen.single ⟨by decide, by decide⟩
          have hr2 : reachVia chain5Graph {1, 2, 3} 2 4 :=
            Relation.ReflTransGen.head ⟨by decide, by decide⟩ hr3
          have hr1 : reachVia chain5Graph {1, 2, 3} 1 4 :=
            Relation.ReflTransGen.head ⟨by decide, by decide⟩ hr2
          classical
          ext v
          simp only [latProjBlock, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
          fin_cases v
          · simp
          · constructor
            · intro _; decide
            · intro _; exact Or.inr ⟨by decide, 4, rfl, hr1⟩
          · constructor
            · intro _; decide
            · intro _; exact Or.inr ⟨by decide, 4, rfl, hr2⟩
          · constructor
            · intro _; decide
            · intro _; exact Or.inr ⟨by decide, 4, rfl, hr3⟩
          · simp
    | @r4 X S₁ S₂ hdisj hlat h12 h21 _ _ ihT ih1 =>
      rcases ihT with hT_PG | ⟨rfl, hU⟩
      · rcases ih1 with h1_PG | ⟨hopen1, rfl⟩
        · left
          intro Dom M₁ M₂ h₁ h₂ heq obs
          have eT := hT_PG Dom M₁ M₂ h₁ h₂ heq obs
          have e1 := h1_PG Dom M₁ M₂ h₁ h₂ heq obs
          rw [QXY_eq_block_mul_block M₁ hdisj hlat h12 h21,
            QXY_eq_block_mul_block M₂ hdisj hlat h12 h21] at eT
          have hpos : 0 < blockQ M₁ X (S₁ ∪ S₂) S₁ obs := M₁.QXY_pos_of_isPositive h₁ _ _ obs
          have e1' : blockQ M₁ X (S₁ ∪ S₂) S₁ obs = blockQ M₂ X (S₁ ∪ S₂) S₁ obs := e1
          show blockQ M₁ X (S₁ ∪ S₂) S₂ obs = blockQ M₂ X (S₁ ∪ S₂) S₂ obs
          rw [← e1'] at eT
          exact mul_left_cancel₀ (ne_of_gt hpos) eT
        · left
          refine r4_sink_elim (v₀ := 4) ?_ (by decide) hdisj hlat h12 h21 hopen1 hT_PG
          intro v; fin_cases v <;> decide
      · -- Since `1 → 2 → 3 → 4` has no edge from `4` and `X = {4}`, any split of `{1,2,3,4}`
        -- with all cross-edges leaving `X = {4}` must put all of `{1,2,3,4}` on one side!
        have hconn : ∀ a b : Fin 5, chain5Graph.dir a b → a ∈ S₁ ∪ S₂ → b ∈ S₁ ∪ S₂ →
            a ≠ 4 → (a ∈ S₁ ↔ b ∈ S₁) := by
          intro a b hab ha hb ha4
          constructor
          · intro ha1
            rcases Finset.mem_union.mp hb with hb1 | hb2
            · exact hb1
            · exact absurd (Finset.mem_singleton.mp (h21 b hb2 a ha1 hab)) ha4
          · intro hb1
            rcases Finset.mem_union.mp ha with ha1 | ha2
            · exact ha1
            · exact absurd (Finset.mem_singleton.mp (h12 b hb1 a ha2 hab)) ha4
        have h34 : ((3 : Fin 5) ∈ S₁) ↔ ((4 : Fin 5) ∈ S₁) :=
          hconn 3 4 (by decide) (by rw [hU]; decide) (by rw [hU]; decide) (by decide)
        have h23 : ((2 : Fin 5) ∈ S₁) ↔ ((3 : Fin 5) ∈ S₁) :=
          hconn 2 3 (by decide) (by rw [hU]; decide) (by rw [hU]; decide) (by decide)
        have h12' : ((1 : Fin 5) ∈ S₁) ↔ ((2 : Fin 5) ∈ S₁) :=
          hconn 1 2 (by decide) (by rw [hU]; decide) (by rw [hU]; decide) (by decide)
        by_cases h4 : (4 : Fin 5) ∈ S₁
        · have hS₂_empty : S₂ = ∅ := by
            ext v
            simp only [Finset.notMem_empty, iff_false]
            intro hv2
            have hvU : v ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := hU ▸ Finset.mem_union_right _ hv2
            have hv1 : v ∈ S₁ := by fin_cases v <;> simp_all
            exact Finset.disjoint_left.mp hdisj hv1 hv2
          left
          rw [hS₂_empty]
          have ho : openIdx chain5Graph {4} (S₁ ∪ ∅) ∅ = ∅ := by simp [openIdx]
          rw [ho]
          intro Dom M₁ M₂ _ _ _ obs
          rw [QXY_empty_eq_one, QXY_empty_eq_one]
        · have hS₁_empty : S₁ = ∅ := by
            ext v
            simp only [Finset.notMem_empty, iff_false]
            intro hv1
            have hvU : v ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := hU ▸ Finset.mem_union_left _ hv1
            fin_cases v <;> simp_all
          right
          have hS₂_eq : S₂ = {1, 2, 3, 4} := by rw [← hU, hS₁_empty, Finset.empty_union]
          refine ⟨?_, hS₂_eq⟩
          rw [hS₁_empty, Finset.empty_union, hS₂_eq]
          decide
    | @semWidth 𝒟' X P hw _ hPG ih =>
      left
      refine PGIdentifiable_trans (fun p hp => ?_) hPG
      rcases ih p hp with hPGp | ⟨hp1, hp2⟩
      · rwa [compl_compl'] at hPGp
      · exfalso
        have hwp : margWidth p ≤ 2 := hw p hp
        have hp2' : p.2 = {0} := by
          have : p.2 = Finset.univ \ (Finset.univ \ p.2) := (compl_compl' p.2).symm
          rw [this, hp2]; decide
        have hpeq : p = ({4}, {0}) := Prod.ext hp1 hp2'
        rw [hpeq] at hwp
        exact absurd hwp (by decide)
  intro hder
  rcases hinv hder with hPG | ⟨_, huniv⟩
  · rw [compl_compl'] at hPG
    exact chain5_prem0_not_PGIdentifiable hPG
  · rw [Finset.sdiff_empty] at huniv
    have h0 : (0 : Fin 5) ∈ (Finset.univ : Finset (Fin 5)) := Finset.mem_univ 0
    rw [huniv] at h0
    exact absurd h0 (by decide)

/-! ### Headline Part 1 Theorems -/

/-- **Infinite Strict Bounded-Arity Hierarchy (`infinite_strict_hierarchy`):**
For **EVERY `r ≥ 1`**, `BoundedArityIdentifies r` is strictly contained in
`BoundedArityIdentifies (r + 1)` — already witnessed on **purely Markovian DAGs (`U = Empty`)**!
For every `r ≥ 3`, the witness is the disjoint-coprime diamond `diamondGraph (2r + 1)` with
`|A| = r, |B| = r + 1` (separated by `TCFactorSwapProj` vs `TCFourierObstruction` at `d = r - 1`). -/
theorem infinite_strict_hierarchy :
    ∀ r : ℕ, 1 ≤ r →
      (∀ {V₀ U₀ : Type} [Fintype V₀] [DecidableEq V₀] [Fintype U₀] [DecidableEq U₀]
          (G : SemiMarkovianGraph V₀ U₀) (𝒟 : Finset (Finset V₀ × Finset V₀))
          (X Y : Finset V₀),
          BoundedArityIdentifies r G 𝒟 X Y → BoundedArityIdentifies (r + 1) G 𝒟 X Y) ∧
      (∃ (n : ℕ) (G : SemiMarkovianGraph (Fin n) Empty)
          (𝒟 : Finset (Finset (Fin n) × Finset (Fin n))) (X Y : Finset (Fin n)),
          BoundedArityIdentifies (r + 1) G 𝒟 X Y ∧
          ¬ BoundedArityIdentifies r G 𝒟 X Y) := by
  intro r hr
  refine ⟨fun G 𝒟 X Y h => BoundedArityIdentifies.mono (Nat.le_succ r) h, ?_⟩
  by_cases hr1 : r = 1
  · subst hr1
    exact ⟨5, diamondGraph 3, diamondPremises 3 diamond1Fam, {vE 3}, ∅,
      widthBounded_to_boundedArity diamond1Fam_widthBounded_2, diamond1Fam_not_boundedArity_1⟩
  · by_cases hr2 : r = 2
    · subst hr2
      exact ⟨5, chain5Graph, chain5Premises, {4}, ∅,
        widthBounded_to_boundedArity chain5_widthBounded_3, chain5_not_boundedArity_2⟩
    · have hr3 : 3 ≤ r := by omega
      exact ⟨2 * r + 3, diamondGraph (2 * r + 1),
        diamondPremises (2 * r + 1) (diamondFam r), {vE (2 * r + 1)}, ∅,
        diamondFam_boundedArity_succ r (by omega), diamondFam_not_boundedArity r hr3⟩

/-- **Infinite Strict Width-Bounded Semantic Hierarchy (`infinite_strict_width_hierarchy`):**
For **EVERY `r ≥ 1`**, `WidthBoundedIdentifies r ⊊ WidthBoundedIdentifies (r + 1)` on purely
Markovian DAGs (`U = Empty`)! -/
theorem infinite_strict_width_hierarchy :
    ∀ r : ℕ, 1 ≤ r →
      (∀ {V₀ U₀ : Type} [Fintype V₀] [DecidableEq V₀] [Fintype U₀] [DecidableEq U₀]
          (G : SemiMarkovianGraph V₀ U₀) (𝒟 : Finset (Finset V₀ × Finset V₀))
          (X Y : Finset V₀),
          WidthBoundedIdentifies r G 𝒟 X Y → WidthBoundedIdentifies (r + 1) G 𝒟 X Y) ∧
      (∃ (n : ℕ) (G : SemiMarkovianGraph (Fin n) Empty)
          (𝒟 : Finset (Finset (Fin n) × Finset (Fin n))) (X Y : Finset (Fin n)),
          WidthBoundedIdentifies (r + 1) G 𝒟 X Y ∧
          ¬ WidthBoundedIdentifies r G 𝒟 X Y) := by
  intro r hr
  refine ⟨fun G 𝒟 X Y h => WidthBoundedIdentifies.mono (Nat.le_succ r) h, ?_⟩
  by_cases hr1 : r = 1
  · subst hr1
    exact ⟨5, diamondGraph 3, diamondPremises 3 diamond1Fam, {vE 3}, ∅,
      diamond1Fam_widthBounded_2, fun h => diamond1Fam_not_boundedArity_1 (widthBounded_to_boundedArity h)⟩
  · by_cases hr2 : r = 2
    · subst hr2
      exact ⟨5, chain5Graph, chain5Premises, {4}, ∅,
        chain5_widthBounded_3, fun h => chain5_not_boundedArity_2 (widthBounded_to_boundedArity h)⟩
    · have hr3 : 3 ≤ r := by omega
      exact ⟨2 * r + 3, diamondGraph (2 * r + 1),
        diamondPremises (2 * r + 1) (diamondFam r), {vE (2 * r + 1)}, ∅,
        diamondFam_widthBounded_succ r (by omega), diamondFam_not_widthBounded r hr3⟩

/-- **Incompleteness of Every Fixed Arity Level `r : ℕ` (`boundedArity_incomplete_markovian`):**
For EVERY `r : ℕ`, there exists a purely Markovian DAG (`U = Empty`) where `PGIdentifiable` holds
yet `BoundedArityIdentifies r` fails! -/
theorem boundedArity_incomplete_markovian (r : ℕ) :
    ∃ (n : ℕ) (G : SemiMarkovianGraph (Fin n) Empty)
      (𝒟 : Finset (Finset (Fin n) × Finset (Fin n))) (X Y : Finset (Fin n)),
      PGIdentifiable G 𝒟 X Y ∧ ¬ BoundedArityIdentifies r G 𝒟 X Y := by
  let w : ℕ := max r 3
  have hw3 : 3 ≤ w := le_max_right r 3
  have hrw : r ≤ w := le_max_left r 3
  refine ⟨2 * w + 3, diamondGraph (2 * w + 1),
    diamondPremises (2 * w + 1) (diamondFam w), {vE (2 * w + 1)}, ∅,
    diamondFam_PGIdentifiable w (by omega), ?_⟩
  intro hder
  exact diamondFam_not_boundedArity w hw3 (BoundedArityIdentifies.mono hrw hder)

/-- A **bounded-arity sound inference rule**: any inference predicate on all finite semi-Markovian
graphs whose derivable queries lie within `BoundedArityIdentifies arity` for some finite
marginalization-width bound `arity : ℕ`. -/
structure BoundedArityRule where
  arity : ℕ
  derives : ∀ {V₀ U₀ : Type} [Fintype V₀] [DecidableEq V₀] [Fintype U₀] [DecidableEq U₀],
    SemiMarkovianGraph V₀ U₀ →
    Finset (Finset V₀ × Finset V₀) → Finset V₀ → Finset V₀ → Prop
  bounded_by : ∀ {V₀ U₀ : Type} [Fintype V₀] [DecidableEq V₀] [Fintype U₀] [DecidableEq U₀]
    (G : SemiMarkovianGraph V₀ U₀)
    (𝒟 : Finset (Finset V₀ × Finset V₀)) (X Y : Finset V₀),
    derives G 𝒟 X Y → BoundedArityIdentifies arity G 𝒟 X Y

/-- Maximum arity across a finite list of bounded-arity rules. -/
def maxArity (ℛ : List BoundedArityRule) : ℕ :=
  ℛ.foldl (fun acc ρ => max acc ρ.arity) 0

private lemma le_foldl_max (l : List BoundedArityRule) (init : ℕ) :
    init ≤ l.foldl (fun acc ρ => max acc ρ.arity) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons ρ t ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left init ρ.arity) (ih (max init ρ.arity))

private lemma arity_le_foldl_max (l : List BoundedArityRule) (init : ℕ)
    {ρ : BoundedArityRule} (hρ : ρ ∈ l) :
    ρ.arity ≤ l.foldl (fun acc r => max acc r.arity) init := by
  induction l generalizing init with
  | nil => cases hρ
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hρ with rfl | htl
    · exact le_trans (le_max_right init ρ.arity) (le_foldl_max tl (max init ρ.arity))
    · exact ih (max init hd.arity) htl

lemma arity_le_maxArity (ℛ : List BoundedArityRule) {ρ : BoundedArityRule} (hρ : ρ ∈ ℛ) :
    ρ.arity ≤ maxArity ℛ :=
  arity_le_foldl_max ℛ 0 hρ

/-- **No-Finite-Template-Completeness Theorem (`no_finite_arity_basis_complete`):**
For **ANY finite collection `ℛ`** of sound bounded-arity graphical/algebraic inference rules,
there exists a purely Markovian DAG (`U = Empty`) and a genuinely `PGIdentifiable` query that
is NOT derivable by ANY rule in `ℛ`, nor even by the full inductive closure
`BoundedArityIdentifies (maxArity ℛ)`! -/
theorem no_finite_arity_basis_complete (ℛ : List BoundedArityRule) :
    ∃ (n : ℕ) (G : SemiMarkovianGraph (Fin n) Empty)
      (𝒟 : Finset (Finset (Fin n) × Finset (Fin n))) (X Y : Finset (Fin n)),
      PGIdentifiable G 𝒟 X Y ∧
      ¬ BoundedArityIdentifies (maxArity ℛ) G 𝒟 X Y ∧
      (∀ ρ ∈ ℛ, ¬ ρ.derives G 𝒟 X Y) := by
  rcases boundedArity_incomplete_markovian (maxArity ℛ) with ⟨n, G, 𝒟, X, Y, hPG, hnot⟩
  refine ⟨n, G, 𝒟, X, Y, hPG, hnot, fun ρ hρ hder => ?_⟩
  exact hnot (BoundedArityIdentifies.mono (arity_le_maxArity ℛ hρ) (ρ.bounded_by G 𝒟 X Y hder))

end BoundedArityHierarchy

/-! ## Part 2: `Π₁⁰` / `Σ₁⁰` Meta-Characterization, Completeness-Implies-Decidability & Gödelian Incompleteness Dichotomy (Mathlib computability; relative to a `TSOracle` where stated) -/

section MetaDecidabilityDichotomy

/-! ### 2A. Recursion-Theoretic Complexity Classes (`Σ₁⁰`, `Π₁⁰`, `Δ₁⁰`) & Post's Dovetailing Theorem -/

/-- `Σ₁⁰` (recursively enumerable / semi-decidable) in Mathlib's sense of computability:
`P x ↔ ∃ n, V x n = true` for a **`Computable₂`** `Bool`-valued witness checker `V`.

(CORRECTION 2026-12-05: before this date the `Computable₂ V` conjunct was missing, which made
every predicate `Σ₁⁰`; see the module docstring.) -/
def IsSigma01 {α : Type*} [Primcodable α] (P : α → Prop) : Prop :=
  ∃ V : α → ℕ → Bool, Computable₂ V ∧ ∀ x, P x ↔ ∃ n : ℕ, V x n = true

/-- `Π₁⁰` (co-r.e.) in Mathlib's sense of computability: `P x ↔ ∀ n, V x n = true` for a
**`Computable₂`** `Bool`-valued refutation checker `V`. -/
def IsPi01 {α : Type*} [Primcodable α] (P : α → Prop) : Prop :=
  ∃ V : α → ℕ → Bool, Computable₂ V ∧ ∀ x, P x ↔ ∀ n : ℕ, V x n = true

/-- `Δ₁⁰` (decidable): decided by a total **`Computable`** `Bool`-valued function.
Equivalent to Mathlib's `ComputablePred` (`isDelta01_iff_computablePred`), and genuinely
restrictive (`not_isDelta01_halting`). -/
def IsDelta01 {α : Type*} [Primcodable α] (P : α → Prop) : Prop :=
  ∃ dec : α → Bool, Computable dec ∧ ∀ x, P x ↔ dec x = true

/-- **Bridge to Mathlib:** `IsDelta01 P ↔ ComputablePred P`. -/
theorem isDelta01_iff_computablePred {α : Type*} [Primcodable α] {P : α → Prop} :
    IsDelta01 P ↔ ComputablePred P := by
  rw [ComputablePred.computable_iff]
  constructor
  · rintro ⟨dec, hdec, h⟩
    exact ⟨dec, hdec, funext fun x => propext (h x)⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf, fun _ => Iff.rfl⟩

/-- **Non-vacuity of `IsDelta01`:** the halting problem (for any fixed input `n`) is not `Δ₁⁰`
(Mathlib's `ComputablePred.halting_problem`). In particular `IsDelta01` is not classically
trivial. -/
theorem not_isDelta01_halting (n : ℕ) :
    ¬ IsDelta01 (fun c : Nat.Partrec.Code => (Nat.Partrec.Code.eval c n).Dom) := by
  rw [isDelta01_iff_computablePred]
  exact ComputablePred.halting_problem n

/-- `Δ₁⁰ ⊆ Σ₁⁰`. -/
theorem IsDelta01.isSigma01 {α : Type*} [Primcodable α] {P : α → Prop} (h : IsDelta01 P) :
    IsSigma01 P := by
  obtain ⟨dec, hdec, hP⟩ := h
  exact ⟨fun x _ => dec x, hdec.comp Computable.fst, fun x => by simp [hP x]⟩

/-- `Δ₁⁰ ⊆ Π₁⁰`. -/
theorem IsDelta01.isPi01 {α : Type*} [Primcodable α] {P : α → Prop} (h : IsDelta01 P) :
    IsPi01 P := by
  obtain ⟨dec, hdec, hP⟩ := h
  exact ⟨fun x _ => dec x, hdec.comp Computable.fst, fun x => by simp [hP x]⟩
/-- **Dovetailing Termination Lemma:**
If `V_pos` witnesses `IsSigma01 P` and `V_neg` witnesses `IsPi01 P`, then for every input `x`
there exists a finite stage `n : ℕ` where either `V_pos x n = true` or `V_neg x n = false`. -/
theorem dovetail_terminates {α : Type*} {P : α → Prop}
    (V_pos V_neg : α → ℕ → Bool)
    (hpos : ∀ x, P x ↔ ∃ n : ℕ, V_pos x n = true)
    (hneg : ∀ x, P x ↔ ∀ n : ℕ, V_neg x n = true)
    (x : α) :
    ∃ n : ℕ, V_pos x n = true ∨ V_neg x n = false := by
  by_cases hx : P x
  · rcases (hpos x).mp hx with ⟨n, hn⟩
    exact ⟨n, Or.inl hn⟩
  · have hnotall : ¬ ∀ n : ℕ, V_neg x n = true := fun hall => hx ((hneg x).mpr hall)
    have hex : ∃ n : ℕ, V_neg x n ≠ true := by
      by_contra hnone
      apply hnotall
      intro n
      by_contra hne
      exact hnone ⟨n, hne⟩
    rcases hex with ⟨n, hn⟩
    refine ⟨n, Or.inr ?_⟩
    cases hvn : V_neg x n
    · rfl
    · exact absurd hvn hn

/-- **Explicit Dovetailing Decider (`dovetailDecide`):** (Mathlib-`Computable` when both verifiers
are `Computable₂`, see `dovetailDecide_computable`)
Searches `n = 0, 1, 2, ...` until `V_pos x n = true ∨ V_neg x n = false`, and returns `V_pos x n₀`. -/
def dovetailDecide {α : Type*} {P : α → Prop}
    (V_pos V_neg : α → ℕ → Bool)
    (hpos : ∀ x, P x ↔ ∃ n : ℕ, V_pos x n = true)
    (hneg : ∀ x, P x ↔ ∀ n : ℕ, V_neg x n = true)
    (x : α) : Bool :=
  V_pos x (Nat.find (dovetail_terminates V_pos V_neg hpos hneg x))

/-- Exact correctness of `dovetailDecide`: `P x ↔ dovetailDecide V_pos V_neg hpos hneg x = true`. -/
theorem dovetailDecide_iff {α : Type*} {P : α → Prop}
    (V_pos V_neg : α → ℕ → Bool)
    (hpos : ∀ x, P x ↔ ∃ n : ℕ, V_pos x n = true)
    (hneg : ∀ x, P x ↔ ∀ n : ℕ, V_neg x n = true)
    (x : α) :
    P x ↔ dovetailDecide V_pos V_neg hpos hneg x = true := by
  unfold dovetailDecide
  set n₀ := Nat.find (dovetail_terminates V_pos V_neg hpos hneg x)
  have hspec : V_pos x n₀ = true ∨ V_neg x n₀ = false :=
    Nat.find_spec (dovetail_terminates V_pos V_neg hpos hneg x)
  constructor
  · intro hx
    have hvn : V_neg x n₀ = true := (hneg x).mp hx n₀
    rcases hspec with hp | hf
    · exact hp
    · rw [hvn] at hf; cases hf
  · intro hp
    exact (hpos x).mpr ⟨n₀, hp⟩

/-- **`dovetailDecide` is computable** (Mathlib `Computable`) whenever both verifiers are
`Computable₂`: the search index is Mathlib's `Computable.find` applied to the computable stopping
test `V_pos x n || !V_neg x n`. -/
theorem dovetailDecide_computable {α : Type*} [Primcodable α] {P : α → Prop}
    (V_pos V_neg : α → ℕ → Bool) (hVpos : Computable₂ V_pos) (hVneg : Computable₂ V_neg)
    (hpos : ∀ x, P x ↔ ∃ n : ℕ, V_pos x n = true)
    (hneg : ∀ x, P x ↔ ∀ n : ℕ, V_neg x n = true) :
    Computable (dovetailDecide V_pos V_neg hpos hneg) := by
  have hstop : Computable fun p : α × ℕ =>
      decide (V_pos p.1 p.2 = true ∨ V_neg p.1 p.2 = false) := by
    refine (Primrec.or.to_comp.comp hVpos (Primrec.not.to_comp.comp hVneg)).of_eq ?_
    intro p
    cases V_pos p.1 p.2 <;> cases V_neg p.1 p.2 <;> rfl
  have hfind : Computable fun x => Nat.find (dovetail_terminates V_pos V_neg hpos hneg x) :=
    Computable.find hstop.computablePred (dovetail_terminates V_pos V_neg hpos hneg)
  exact hVpos.comp Computable.id hfind

/-- **Post's Theorem (`post_theorem_delta01`):** `Σ₁⁰ ∩ Π₁⁰ ⊆ Δ₁⁰`, for the genuine (Mathlib
`Computable`) notions: the decider is `dovetailDecide`, computable by
`dovetailDecide_computable`. -/
theorem post_theorem_delta01 {α : Type*} [Primcodable α] {P : α → Prop}
    (hs : IsSigma01 P) (hp : IsPi01 P) : IsDelta01 P := by
  obtain ⟨V_pos, hVp, hpos⟩ := hs
  obtain ⟨V_neg, hVn, hneg⟩ := hp
  exact ⟨dovetailDecide V_pos V_neg hpos hneg,
    dovetailDecide_computable V_pos V_neg hVp hVn hpos hneg,
    dovetailDecide_iff V_pos V_neg hpos hneg⟩

/-- `Δ₁⁰ = Σ₁⁰ ∩ Π₁⁰`. -/
theorem isDelta01_iff_isSigma01_and_isPi01 {α : Type*} [Primcodable α] {P : α → Prop} :
    IsDelta01 P ↔ IsSigma01 P ∧ IsPi01 P :=
  ⟨fun h => ⟨h.isSigma01, h.isPi01⟩, fun h => post_theorem_delta01 h.1 h.2⟩
/-- Constructive `Decidable` instance from `Σ₁⁰` and `Π₁⁰` verifiers via `dovetailDecide`. -/
@[instance_reducible]
def decidableOfSigmaPi {α : Type*} {P : α → Prop}
    (V_pos V_neg : α → ℕ → Bool)
    (hpos : ∀ x, P x ↔ ∃ n : ℕ, V_pos x n = true)
    (hneg : ∀ x, P x ↔ ∀ n : ℕ, V_neg x n = true) :
    DecidablePred P := fun x =>
  decidable_of_iff (dovetailDecide V_pos V_neg hpos hneg x = true)
    (dovetailDecide_iff V_pos V_neg hpos hneg x).symm

/-! ### 2B. Executable `ℕ`-Enumeration of All Positive Domain Cardinality Tuples

Executable Lean definitions (not certified Mathlib-`Computable`). Since 2026-12-05 the `Π₁⁰`
checker `pgPi01Checker` instead enumerates domain vectors through Mathlib's primitive recursive
`decode : ℕ → Option (List ℕ)` (`listOfNat`, `listDomain`); this enumeration is kept as
standalone infrastructure. -/

/-- Computable bijection `(a, b) ↦ 2^a * (2b + 1) - 1` from `ℕ × ℕ` to `ℕ`. -/
def pair2 (a b : ℕ) : ℕ := 2 ^ a * (2 * b + 1) - 1

/-- Auxiliary factor-of-2 stripping recursion for `unpair2`. -/
def unpairAux : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | m + 1 =>
    if (m + 1) % 2 = 0 then
      let p := unpairAux ((m + 1) / 2)
      (p.1 + 1, p.2)
    else
      (0, (m + 1) / 2)

/-- Computable inverse of `pair2`. -/
def unpair2 (k : ℕ) : ℕ × ℕ := unpairAux (k + 1)

private lemma unpairAux_pow_mul (a b : ℕ) :
    unpairAux (2 ^ a * (2 * b + 1)) = (a, b) := by
  induction a with
  | zero =>
    have hrew : 2 ^ 0 * (2 * b + 1) = (2 * b) + 1 := by simp
    rw [hrew, unpairAux]
    have hdiv : (2 * b + 1) / 2 = b := by omega
    simp [hdiv]
  | succ a ih =>
    have hge1 : 1 ≤ 2 ^ a * (2 * b + 1) :=
      Nat.succ_le_of_lt (Nat.mul_pos (Nat.two_pow_pos a) (by omega))
    have hval : 2 ^ (a + 1) * (2 * b + 1) = (2 ^ (a + 1) * (2 * b + 1) - 1) + 1 := by
      have : 2 ^ (a + 1) * (2 * b + 1) = 2 * (2 ^ a * (2 * b + 1)) := by ring
      omega
    have hmod : (2 ^ (a + 1) * (2 * b + 1)) % 2 = 0 := by
      have : 2 ^ (a + 1) * (2 * b + 1) = 2 * (2 ^ a * (2 * b + 1)) := by ring
      omega
    have hdiv : (2 ^ (a + 1) * (2 * b + 1)) / 2 = 2 ^ a * (2 * b + 1) := by
      have : 2 ^ (a + 1) * (2 * b + 1) = 2 * (2 ^ a * (2 * b + 1)) := by ring
      omega
    conv_lhs => rw [hval, unpairAux]
    simp only [← hval, hmod, ↓reduceIte, hdiv, ih]

theorem unpair2_pair2 (a b : ℕ) : unpair2 (pair2 a b) = (a, b) := by
  unfold unpair2 pair2
  have hge1 : 1 ≤ 2 ^ a * (2 * b + 1) :=
    Nat.succ_le_of_lt (Nat.mul_pos (Nat.two_pow_pos a) (by omega))
  have hadd : 2 ^ a * (2 * b + 1) - 1 + 1 = 2 ^ a * (2 * b + 1) := by omega
  rw [hadd]
  exact unpairAux_pow_mul a b

/-- Computable encoding of `Fin n → ℕ` into `ℕ`. -/
def encodeTuple : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => pair2 (f 0) (encodeTuple n (fun i => f i.succ))

/-- Computable decoding of `ℕ` into `Fin n → ℕ`. -/
def decodeTuple : (n : ℕ) → ℕ → (Fin n → ℕ)
  | 0, _ => Fin.elim0
  | n + 1, k => Fin.cons (unpair2 k).1 (decodeTuple n (unpair2 k).2)

theorem decodeTuple_encodeTuple (n : ℕ) (f : Fin n → ℕ) :
    decodeTuple n (encodeTuple n f) = f := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    simp only [encodeTuple, decodeTuple, unpair2_pair2]
    rw [ih]
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

/-- Computable enumeration of ALL positive cardinality tuples `d : Fin n → ℕ` (`∀ v, 1 ≤ d v`). -/
def decodePosTuple (n : ℕ) (k : ℕ) : Fin n → ℕ :=
  fun v => decodeTuple n k v + 1

theorem decodePosTuple_pos (n : ℕ) (k : ℕ) : ∀ v : Fin n, 1 ≤ decodePosTuple n k v :=
  fun _ => Nat.succ_le_succ (Nat.zero_le _)

theorem decodePosTuple_surj (n : ℕ) (d : Fin n → ℕ) (hd : ∀ v, 1 ≤ d v) :
    ∃ k : ℕ, decodePosTuple n k = d := by
  refine ⟨encodeTuple n (fun v => d v - 1), ?_⟩
  funext v
  simp only [decodePosTuple, decodeTuple_encodeTuple]
  have := hd v
  omega

/-! ### 2C. Universal `Π₁⁰` Characterization & Completeness–Decidability–Gödel Dichotomy -/

/-- A finite semi-Markovian partial-scope causal identifiability problem instance. -/
structure PGInstance where
  n : ℕ
  m : ℕ
  G : SemiMarkovianGraph (Fin n) (Fin m)
  𝒟 : Finset (Finset (Fin n) × Finset (Fin n))
  X : Finset (Fin n)
  Y : Finset (Fin n)

/-- General all-finite-domain partial-scope identifiability on `PGInstance`. -/
def PGIdentifiableInst (I : PGInstance) : Prop :=
  PGIdentifiable I.G I.𝒟 I.X I.Y

/-! #### Effective codes for instances (`PGCode`)

`PGInstance` contains a `Prop`-valued edge relation and is deliberately **not** given a
`Primcodable` instance. Computability statements are made about the numeric code type
`PGCode`, whose `Primcodable` instance is assembled automatically by Mathlib from `ℕ`, `List`
and products, via the TOTAL interpretation `PGCode.toInstance`.

A code `(n, E, L, 𝒟, X, Y)` denotes the instance on observed vertices `Fin n` with
* a directed edge `u → v` iff `u < v` and `(u, v) ∈ E` (pairs with `u ≥ v` or out of range are
  ignored, so the graph is acyclic by construction);
* one latent confounder per pair `(a, b) ∈ L` with `a < n`, `b < n`, `a ≠ b`, in list order
  (invalid pairs are dropped; `m` is the number of valid pairs, so there is no separate `m`
  field: a separate one could not be honoured when `n < 2`);
* premises `(codeFinset n A, codeFinset n B)` for `(A, B) ∈ 𝒟`, and `X`, `Y` likewise, where
  `codeFinset n` keeps only the entries `< n`.

**Coverage.** Every `PGInstance` is isomorphic, by a topological relabelling of its observed
vertices and an enumeration of its latents, to the interpretation of some code; this relabelling
argument (and the transport of `PGIdentifiable` along it) is **not** formalized here. What is
formalized is the latent-free case without relabelling: `exists_code_of_markovian_topological`
shows that every instance with `m = 0` whose edges already go from smaller to larger indices is
*equal* to `c.toInstance` for some code `c`. This covers the 3-node chain (`chain3Code_toInstance`,
an explicit code) and every `{1, m, k}` diamond (`Diamond1mkSpec.exists_code` in
`TCDichotomyAndLinearGenInv`). -/

/-- Numeric code of a partial-scope identifiability instance:
`(n, directed edges, latent pairs, premises, X, Y)`. See the section docstring. -/
abbrev PGCode : Type :=
  ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (List ℕ × List ℕ) × List ℕ × List ℕ

/-- `PGCode` is `Primcodable` by Mathlib's instances for `ℕ`, `List` and `×`. -/
example : Primcodable PGCode := inferInstance

/-- The valid latent pairs of a code: both endpoints in range and distinct. -/
def codeLatents (n : ℕ) (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  L.filter (fun p => decide (p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2))

theorem codeLatents_valid {n : ℕ} {L : List (ℕ × ℕ)} {p : ℕ × ℕ}
    (hp : p ∈ codeLatents n L) : p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2 := by
  simpa [codeLatents] using (List.mem_filter.mp hp).2

/-- The subset of `Fin n` named by a list of naturals (entries `≥ n` are ignored). -/
def codeFinset (n : ℕ) (l : List ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i.val ∈ l)

/-- The semi-Markovian graph of a code: edge `u → v` iff `u < v ∧ (u, v) ∈ E`; one latent per
valid pair of `L`. Acyclic because every edge increases the index. -/
def codeGraph (n : ℕ) (E L : List (ℕ × ℕ)) :
    SemiMarkovianGraph (Fin n) (Fin (codeLatents n L).length) where
  dir u v := u.val < v.val ∧ (u.val, v.val) ∈ E
  decDir u v := inferInstanceAs (Decidable (u.val < v.val ∧ (u.val, v.val) ∈ E))
  uChild₁ i := ⟨((codeLatents n L)[i.val]).1, (codeLatents_valid (List.getElem_mem i.isLt)).1⟩
  uChild₂ i := ⟨((codeLatents n L)[i.val]).2, (codeLatents_valid (List.getElem_mem i.isLt)).2.1⟩
  uChild_ne i h := (codeLatents_valid (List.getElem_mem i.isLt)).2.2 (congrArg Fin.val h)
  acyclic := by
    intro v h
    have hlt : ∀ a b : Fin n,
        Relation.TransGen (fun u v : Fin n => u.val < v.val ∧ (u.val, v.val) ∈ E) a b →
          a.val < b.val := by
      intro a b hr
      induction hr with
      | single hab => exact hab.1
      | tail _ hbc ih => exact lt_trans ih hbc.1
    exact lt_irrefl _ (hlt v v h)

/-- TOTAL interpretation of a code as a `PGInstance`. -/
def PGCode.toInstance (c : PGCode) : PGInstance where
  n := c.1
  m := (codeLatents c.1 c.2.2.1).length
  G := codeGraph c.1 c.2.1 c.2.2.1
  𝒟 := (c.2.2.2.1.map (fun p => (codeFinset c.1 p.1, codeFinset c.1 p.2))).toFinset
  X := codeFinset c.1 c.2.2.2.2.1
  Y := codeFinset c.1 c.2.2.2.2.2

/-- Identifiability of the instance denoted by a code. This is the predicate whose
decidability (`IsDelta01 PGIdentifiableCode`) is the genuine open question. -/
def PGIdentifiableCode (c : PGCode) : Prop :=
  PGIdentifiableInst c.toInstance

/-- Two latent-free graphs on `Fin n` with the same edge relation are equal. -/
theorem SemiMarkovianGraph.eq_of_dir_iff_fin0 {n : ℕ}
    {G G' : SemiMarkovianGraph (Fin n) (Fin 0)}
    (h : ∀ u v, G.dir u v ↔ G'.dir u v) : G = G' := by
  obtain ⟨d, dd, c1, c2, cne, ac⟩ := G
  obtain ⟨d', dd', c1', c2', cne', ac'⟩ := G'
  have hd : d = d' := funext fun u => funext fun v => propext (h u v)
  subst hd
  have h1 : c1 = c1' := funext fun u => u.elim0
  have h2 : c2 = c2' := funext fun u => u.elim0
  subst h1
  subst h2
  have : dd = dd' := Subsingleton.elim _ _
  subst this
  rfl

/-- Extensionality for latent-free instances. -/
theorem PGInstance.mk_eq_fin0 {n : ℕ} {G G' : SemiMarkovianGraph (Fin n) (Fin 0)}
    {𝒟 𝒟' : Finset (Finset (Fin n) × Finset (Fin n))} {X X' Y Y' : Finset (Fin n)}
    (hG : ∀ u v, G.dir u v ↔ G'.dir u v) (h𝒟 : 𝒟 = 𝒟') (hX : X = X') (hY : Y = Y') :
    PGInstance.mk n 0 G 𝒟 X Y = PGInstance.mk n 0 G' 𝒟' X' Y' := by
  rw [SemiMarkovianGraph.eq_of_dir_iff_fin0 hG, h𝒟, hX, hY]

theorem codeFinset_toList (n : ℕ) (s : Finset (Fin n)) :
    codeFinset n (s.toList.map Fin.val) = s := by
  ext i
  simp [codeFinset, Fin.val_inj]

/-- **Coverage (latent-free, topologically ordered case):** every instance with no latents
whose directed edges go from smaller to larger indices is *equal* to the interpretation of a
code. -/
theorem exists_code_of_markovian_topological (I : PGInstance) (hm : I.m = 0)
    (htop : ∀ u v, I.G.dir u v → u.val < v.val) :
    ∃ c : PGCode, c.toInstance = I := by
  classical
  obtain ⟨n, m, G, 𝒟, X, Y⟩ := I
  dsimp only at hm htop
  subst hm
  refine ⟨(n, (Finset.univ.filter (fun p : Fin n × Fin n => G.dir p.1 p.2)).toList.map
      (fun p => (p.1.val, p.2.val)), [],
    𝒟.toList.map (fun p => (p.1.toList.map Fin.val, p.2.toList.map Fin.val)),
    X.toList.map Fin.val, Y.toList.map Fin.val), ?_⟩
  refine PGInstance.mk_eq_fin0 (fun u v => ?_) ?_ (codeFinset_toList n X) (codeFinset_toList n Y)
  · show u.val < v.val ∧ (u.val, v.val) ∈ _ ↔ G.dir u v
    constructor
    · rintro ⟨_, hmem⟩
      obtain ⟨⟨a, b⟩, hab, heq⟩ := List.mem_map.mp hmem
      simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
        Prod.mk.injEq] at hab heq
      obtain rfl : a = u := Fin.ext heq.1
      obtain rfl : b = v := Fin.ext heq.2
      exact hab
    · intro h
      exact ⟨htop u v h, List.mem_map.mpr ⟨(u, v), by simpa using h, rfl⟩⟩
  · ext p
    simp [codeFinset_toList]

/-! #### Tarski–Seidenberg oracle on codes and the `Π₁⁰` characterization -/

/-- The positive domain-size vector `Fin n → ℕ` read off a list: entry `v` is
`l.getD v 0 + 1` (the list is truncated / padded with `0` to length `n`, then shifted by `1`).
Every list therefore denotes a positive vector, and every positive vector is denoted by some
list (`listDomain_surj`). -/
def listDomain (n : ℕ) (l : List ℕ) : Fin n → ℕ := fun v => l.getD v.val 0 + 1

theorem listDomain_pos (n : ℕ) (l : List ℕ) : ∀ v, 1 ≤ listDomain n l v :=
  fun _ => Nat.succ_le_succ (Nat.zero_le _)

theorem listDomain_surj (n : ℕ) (d : Fin n → ℕ) (hd : ∀ v, 1 ≤ d v) :
    listDomain n (List.ofFn (fun v => d v - 1)) = d := by
  funext v
  have := hd v
  simp [listDomain, List.getD_eq_getElem?_getD, v.isLt]
  omega

/-- A **computable Tarski–Seidenberg fixed-domain decision procedure on codes**: a
`Computable₂` Boolean function deciding, for every code `c` and every list `l` (read as the
positive domain-size vector `listDomain n l`), the explicit universal first-order real
sentence `FixedDomain.PolySentence` at the canonical bound `pgBound`.

Such a procedure exists mathematically (Tarski–Seidenberg quantifier elimination is
computable), but its existence is **not proved in Lean**: every theorem below that takes
`T : TSOracle` is conditional on it.

(CORRECTION 2026-12-05: before this date `decidePoly` was an arbitrary function on
`PGInstance` with no computability requirement, which any classical choice satisfies.) -/
structure TSOracle where
  decidePoly : PGCode → List ℕ → Bool
  computable : Computable₂ decidePoly
  decidePoly_iff : ∀ (c : PGCode) (l : List ℕ),
    PolySentence c.toInstance.G (finDomain (listDomain c.toInstance.n l) (listDomain_pos _ l))
        c.toInstance.𝒟 c.toInstance.X c.toInstance.Y
        (pgBound (finDomain (listDomain c.toInstance.n l) (listDomain_pos _ l))
          c.toInstance.𝒟 c.toInstance.X c.toInstance.Y) ↔
      decidePoly c l = true

/-- `TSOracle.decidePoly_iff` at any domain vector equal to `listDomain n l`. -/
theorem TSOracle.decidePoly_iff_of_eq (T : TSOracle) (c : PGCode) (l : List ℕ)
    (d : Fin c.toInstance.n → ℕ) (hd : ∀ v, 1 ≤ d v) (hl : listDomain c.toInstance.n l = d) :
    PolySentence c.toInstance.G (finDomain d hd) c.toInstance.𝒟 c.toInstance.X c.toInstance.Y
        (pgBound (finDomain d hd) c.toInstance.𝒟 c.toInstance.X c.toInstance.Y) ↔
      T.decidePoly c l = true := by
  subst hl
  exact T.decidePoly_iff c l

/-- Primitive recursive enumeration `ℕ → List ℕ` (Mathlib's `decode`, default `[]`); it is
surjective (`listOfNat_encode`). -/
def listOfNat (k : ℕ) : List ℕ := (Encodable.decode (α := List ℕ) k).getD []

theorem listOfNat_primrec : Primrec listOfNat :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const [])

theorem listOfNat_encode (l : List ℕ) : listOfNat (Encodable.encode l) = l := by
  simp [listOfNat]

/-- The canonical `Π₁⁰` domain-refutation checker induced by `T`: stage `k` tests the domain
vector `listDomain n (listOfNat k)`. -/
def pgPi01Checker (T : TSOracle) (c : PGCode) (k : ℕ) : Bool :=
  T.decidePoly c (listOfNat k)

/-- `pgPi01Checker T` is `Computable₂`. -/
theorem pgPi01Checker_computable (T : TSOracle) : Computable₂ (pgPi01Checker T) :=
  T.computable.comp Computable.fst (listOfNat_primrec.to_comp.comp Computable.snd)

/-- **Universal `Π₁⁰` Characterization (`PGIdentifiableInst_iff_forall_checker`):**
combining `TCBoxShiftGeneral.PGIdentifiable_iff_forall_fin_polySentence` with the surjective
enumeration `listDomain n ∘ listOfNat` of positive domain vectors, `PGIdentifiableCode c` holds
iff `pgPi01Checker T c k = true` for every `k`. -/
theorem PGIdentifiableInst_iff_forall_checker (T : TSOracle) (c : PGCode) :
    PGIdentifiableCode c ↔ ∀ k : ℕ, pgPi01Checker T c k = true := by
  unfold PGIdentifiableCode PGIdentifiableInst
  rw [PGIdentifiable_iff_forall_fin_polySentence]
  constructor
  · intro hall k
    exact (T.decidePoly_iff c (listOfNat k)).mp (hall _ _)
  · intro hchk d hd
    have h := hchk (Encodable.encode (List.ofFn (fun v => d v - 1)))
    unfold pgPi01Checker at h
    rw [listOfNat_encode] at h
    exact (T.decidePoly_iff_of_eq c _ d hd (listDomain_surj _ d hd)).mpr h

/-- **`PGIdentifiableCode` is `Π₁⁰` relative to a computable Tarski–Seidenberg procedure
(`PGIdentifiableCode_isPi01`).** Genuine Mathlib-computability statement, conditional on
`T : TSOracle`. -/
theorem PGIdentifiableCode_isPi01 (T : TSOracle) : IsPi01 PGIdentifiableCode :=
  ⟨pgPi01Checker T, pgPi01Checker_computable T, PGIdentifiableInst_iff_forall_checker T⟩

/-! #### Sound r.e. calculi, completeness ⇒ decidability, and the Gödel dichotomy -/

/-- A **sound r.e. proof calculus** for identifiability of coded instances: a `Computable₂`
proof checker `check c code`, sound for `PGIdentifiableCode`.

(CORRECTION 2026-12-05: before this date `check` was an arbitrary function on `PGInstance`;
the "oracle calculus" `check I _ := decide (PGIdentifiableInst I)` was then sound and complete,
so `undecidable_implies_godel_incompleteness` had an unsatisfiable hypothesis.) -/
structure SoundRECalculus where
  check : PGCode → ℕ → Bool
  computable : Computable₂ check
  sound : ∀ (c : PGCode) (code : ℕ), check c code = true → PGIdentifiableCode c

/-- Provability in a sound r.e. calculus `C` (`∃ code, C.check c code = true`). -/
def SoundRECalculus.Provable (C : SoundRECalculus) (c : PGCode) : Prop :=
  ∃ code : ℕ, C.check c code = true

/-- Completeness of a sound r.e. calculus `C` for `PGIdentifiableCode`. -/
def SoundRECalculus.Complete (C : SoundRECalculus) : Prop :=
  ∀ c : PGCode, PGIdentifiableCode c → C.Provable c

theorem SoundRECalculus.provable_iff_PGIdentifiable_of_complete (C : SoundRECalculus)
    (hcomp : C.Complete) (c : PGCode) :
    PGIdentifiableCode c ↔ ∃ code : ℕ, C.check c code = true :=
  ⟨hcomp c, fun ⟨code, hcode⟩ => C.sound c code hcode⟩

/-- Provability in a sound r.e. calculus is `Σ₁⁰` (genuinely: `C.check` is `Computable₂`). -/
theorem SoundRECalculus.provable_isSigma01 (C : SoundRECalculus) :
    IsSigma01 C.Provable :=
  ⟨C.check, C.computable, fun _ => Iff.rfl⟩

/-- Dovetailing decision procedure for `PGIdentifiableCode` from a complete `SoundRECalculus`
and a Tarski–Seidenberg procedure `T`. -/
def dovetailPGDecide (T : TSOracle) (C : SoundRECalculus) (hcomp : C.Complete)
    (c : PGCode) : Bool :=
  dovetailDecide C.check (pgPi01Checker T)
    (C.provable_iff_PGIdentifiable_of_complete hcomp)
    (PGIdentifiableInst_iff_forall_checker T) c

theorem dovetail_decides_PGIdentifiableInst (T : TSOracle) (C : SoundRECalculus)
    (hcomp : C.Complete) (c : PGCode) :
    PGIdentifiableCode c ↔ dovetailPGDecide T C hcomp c = true :=
  dovetailDecide_iff C.check (pgPi01Checker T)
    (C.provable_iff_PGIdentifiable_of_complete hcomp)
    (PGIdentifiableInst_iff_forall_checker T) c

/-- `dovetailPGDecide` is `Computable`. -/
theorem dovetailPGDecide_computable (T : TSOracle) (C : SoundRECalculus) (hcomp : C.Complete) :
    Computable (dovetailPGDecide T C hcomp) :=
  dovetailDecide_computable C.check (pgPi01Checker T) C.computable (pgPi01Checker_computable T)
    (C.provable_iff_PGIdentifiable_of_complete hcomp) (PGIdentifiableInst_iff_forall_checker T)

/-- **Completeness-Implies-Decidability (`complete_soundRECalculus_implies_decidable`):**
relative to a computable Tarski–Seidenberg procedure `T`, if some sound r.e. calculus is
complete then `PGIdentifiableCode` is `Δ₁⁰` (Mathlib-computable, by dovetailing). -/
theorem complete_soundRECalculus_implies_decidable (T : TSOracle) (C : SoundRECalculus)
    (hcomp : C.Complete) :
    IsDelta01 PGIdentifiableCode :=
  ⟨dovetailPGDecide T C hcomp, dovetailPGDecide_computable T C hcomp,
    dovetail_decides_PGIdentifiableInst T C hcomp⟩

/-- **Gödelian Incompleteness Dichotomy (`undecidable_implies_godel_incompleteness`):**
relative to `T`, if `PGIdentifiableCode` is undecidable (`¬ IsDelta01 PGIdentifiableCode`),
then every sound r.e. calculus misses some identifiable coded instance.

The hypothesis is now a genuine computability statement. It is no longer refutable by the
classical-choice trick that refuted the pre-2026-12-05 version; whether it holds (i.e. whether
`PGIdentifiableCode` is undecidable) is open. -/
theorem undecidable_implies_godel_incompleteness (T : TSOracle)
    (hundec : ¬ IsDelta01 PGIdentifiableCode) (C : SoundRECalculus) :
    ∃ c : PGCode, PGIdentifiableCode c ∧ ∀ code : ℕ, C.check c code = false := by
  have hnotcomp : ¬ C.Complete := fun hcomp =>
    hundec (complete_soundRECalculus_implies_decidable T C hcomp)
  unfold SoundRECalculus.Complete SoundRECalculus.Provable at hnotcomp
  by_contra hno
  apply hnotcomp
  intro c hPG
  by_contra hnotprov
  apply hno
  refine ⟨c, hPG, fun code => ?_⟩
  cases hc : C.check c code
  · rfl
  · exact absurd ⟨code, hc⟩ hnotprov

/-- **Exact Meta-Equivalence (`PGIdentifiableInst_decidable_iff_exists_complete_soundRECalculus`):**
relative to `T`, `PGIdentifiableCode` is `Δ₁⁰` iff some sound r.e. calculus is complete. -/
theorem PGIdentifiableInst_decidable_iff_exists_complete_soundRECalculus (T : TSOracle) :
    IsDelta01 PGIdentifiableCode ↔ ∃ C : SoundRECalculus, C.Complete := by
  constructor
  · rintro ⟨dec, hdec, hP⟩
    refine ⟨{ check := fun c _ => dec c
              computable := hdec.comp Computable.fst
              sound := fun c _ h => (hP c).mpr h }, ?_⟩
    intro c hPG
    exact ⟨0, (hP c).mp hPG⟩
  · rintro ⟨C, hcomp⟩
    exact complete_soundRECalculus_implies_decidable T C hcomp

/-! ### 2D. Non-Vacuity: a Computable `SoundRECalculus`, and the Horizon Checker -/

/-- `Q(∅, Y) = 1` in every model, so a target with empty `X` is always identifiable. -/
theorem PGIdentifiable_empty_left {V U : Type} [Fintype V] [DecidableEq V] [Fintype U]
    [DecidableEq U] (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V))
    (Y : Finset V) : PGIdentifiable G 𝒟 ∅ Y := by
  intro D M₁ M₂ _ _ _ obs
  rw [← compl_compl' Y, QXY_empty_eq_one, QXY_empty_eq_one]

/-- **A genuinely computable `SoundRECalculus` (`emptyXCalculus`):** it accepts exactly the codes
whose `X`-list is literally `[]` (any proof code); codes whose `X`-list is nonempty but out of
range (decoded `X = ∅`) are not accepted. Its checker is primitive recursive; soundness is
`Q(∅, Y) = 1` (`TCCompleteness.QXY_empty_eq_one`). -/
def emptyXCalculus : SoundRECalculus where
  check c _ := decide (c.2.2.2.2.1 = [])
  computable := by
    have hX : Primrec (fun c : PGCode => c.2.2.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    exact ((Primrec.eq.decide.comp hX (Primrec.const [])).comp Primrec.fst).to_comp
  sound c _ h := by
    have hnil : c.2.2.2.2.1 = [] := of_decide_eq_true h
    have hX : c.toInstance.X = ∅ := by
      show codeFinset c.1 c.2.2.2.2.1 = ∅
      rw [hnil]
      ext i
      simp [codeFinset]
    unfold PGIdentifiableCode PGIdentifiableInst
    rw [hX]
    exact PGIdentifiable_empty_left _ _ _

/-- Example code: chain `0 → 1 → 2`, a latent `0 ↔ 2`, premise `P(1)`, target `Q(∅, {2})`. -/
def emptyXExampleCode : PGCode := (3, [(0, 1), (1, 2)], [(0, 2)], [([1], [])], [], [2])

/-- `emptyXCalculus` proves `emptyXExampleCode`. -/
theorem emptyXCalculus_provable_example : emptyXCalculus.Provable emptyXExampleCode :=
  ⟨0, rfl⟩

theorem emptyXExampleCode_PGIdentifiable : PGIdentifiableCode emptyXExampleCode :=
  emptyXCalculus.sound _ 0 rfl

/-- **Horizon checker (`horizonCheck`):** the repository's executable multi-source
latent-projected horizon algorithm `PGIDHorizon.PGID_Horizon`, guarded by disjointness. It is
executable Lean code on `PGInstance`, but it is **not** certified Mathlib-`Computable` (that would
need a `Primcodable` presentation of `PGID_Horizon`), so it is not packaged as a
`SoundRECalculus`. -/
def horizonCheck (I : PGInstance) : Bool :=
  decide (Disjoint I.X I.Y) && PGIDHorizon.PGID_Horizon I.G I.𝒟 I.X I.Y

/-- Soundness of the horizon checker (from `PGIDHorizon.PGID_Horizon_sound`). -/
theorem horizonCheck_sound {I : PGInstance} (h : horizonCheck I = true) :
    PGIdentifiableInst I := by
  simp only [horizonCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact PGIDHorizon.PGID_Horizon_sound h.1 h.2

/-- Edge relation of the 3-node chain `0 → 1 → 2`. -/
def chain3FinDir (u v : Fin 3) : Bool := u.val + 1 == v.val

/-- The 3-node Markovian chain `0 → 1 → 2`. -/
def chain3FinGraph : SemiMarkovianGraph (Fin 3) (Fin 0) where
  dir u v := chain3FinDir u v = true
  decDir u v := inferInstanceAs (Decidable (chain3FinDir u v = true))
  acyclic := by
    intro v h
    have hlt : ∀ u w : Fin 3, Relation.TransGen (fun a b => chain3FinDir a b = true) u w →
        u.val < w.val := by
      intro u w hr; induction hr with
      | single hab => simp only [chain3FinDir, beq_iff_eq] at hab; omega
      | tail _ hab ih => simp only [chain3FinDir, beq_iff_eq] at hab; omega
    exact lt_irrefl _ (hlt v v h)
  uChild₁ u := Fin.elim0 u
  uChild₂ u := Fin.elim0 u
  uChild_ne u := Fin.elim0 u

/-- The chain instance with partial-scope inputs `{P(1), P_1(2)}` and target `P(2)`. -/
def chain3Instance : PGInstance :=
  { n := 3, m := 0, G := chain3FinGraph, 𝒟 := {({1}, ∅), ({2}, {1})}, X := {2}, Y := ∅ }

/-- The horizon checker certifies the chain instance (kernel `decide`). -/
theorem horizonCheck_chain3 : horizonCheck chain3Instance = true := by decide

/-- Explicit code of the chain instance. -/
def chain3Code : PGCode := (3, [(0, 1), (1, 2)], [], [([1], []), ([2], [1])], [2], [])

/-- The chain instance is coded: `chain3Code.toInstance = chain3Instance`. -/
theorem chain3Code_toInstance : chain3Code.toInstance = chain3Instance :=
  PGInstance.mk_eq_fin0
    (by
      show ∀ u v : Fin 3, (u.val < v.val ∧ (u.val, v.val) ∈ [(0, 1), (1, 2)]) ↔
        chain3FinDir u v = true
      decide)
    (by
      show ([([1], []), ([2], [1])].map (fun p => (codeFinset 3 p.1, codeFinset 3 p.2))).toFinset =
        ({({1}, ∅), ({2}, {1})} : Finset (Finset (Fin 3) × Finset (Fin 3)))
      decide)
    (by show codeFinset 3 [2] = {2}; decide)
    (by show codeFinset 3 [] = ∅; decide)

/-- The coded chain is identifiable (via the horizon checker). -/
theorem chain3Code_PGIdentifiable : PGIdentifiableCode chain3Code := by
  unfold PGIdentifiableCode
  rw [chain3Code_toInstance]
  exact horizonCheck_sound horizonCheck_chain3

/-- `emptyXCalculus` is sound but not complete: it misses the identifiable `chain3Code`. -/
theorem emptyXCalculus_not_complete : ¬ emptyXCalculus.Complete := by
  intro h
  obtain ⟨k, hk⟩ := h chain3Code chain3Code_PGIdentifiable
  simp [emptyXCalculus, chain3Code] at hk

end MetaDecidabilityDichotomy

end TCInfiniteHierarchy
end Causality
