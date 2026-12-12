import Causality.TCSyntacticCoreFieldSound

/-!
# The r.e. graph-level calculus `EqGeneralTNGenInv` and a field-parametric over-approximation
(`TCSyntacticGraphSeparation`)

Goal 2A at the graph level asks for a `PGIdentifiable` instance that is not derivable in
"TC rules + `tnHyperGenInv` restricted to `GenInvTNProof.ofEq`". This module sets up that calculus
and proves the structural facts that any such separation has to go through.

## Part 1 — The r.e. calculus
* `EqGeneralTNGenInvDerivable`: the constructors of `GeneralTNGenInvDerivable`, binder for binder,
  except that `tnHyperGenInv` takes a `GenInvTNEq` derivation of `fullExpr inc false = fullExpr inc true`
  instead of a `GenInvTNProof` (which contains the semantic oracle `ofSignedAlg`).
* `EqGeneralTNGenInvDerivable.toGeneral`, `EqGeneralTNGenInvDerivable.sound`,
  `EqGeneralTNGenInvIdentifies.sound`.

## Part 2 — A field-parametric over-approximation
* `FieldTNGeneralDerivable 𝒦`: TC rules plus `tnHyperGenInv` whose tensor step is
  `HyperTNEntailsK K inc Prem` for every field `K` satisfying the predicate `𝒦`.
* `EqGeneralTNGenInvDerivable.toFieldTN`: every r.e. derivation is a `FieldTNGeneralDerivable 𝒦`
  derivation for every `𝒦` (the `ofEq` steps hold over all fields, Module #101).
* `fieldTNGeneralDerivable_real_iff`: for `𝒦 = (· = ℝ)` the over-approximation is exactly
  `GeneralTNGenInvDerivable`.
* `not_eqGeneral_of_not_fieldTN`: so a graph-level 2A separation can be certified by showing
  non-derivability in `FieldTNGeneralDerivable 𝒦` for a single non-real field class `𝒦`.

## Part 3 — A no-go for the diamond family over `ℂ`
* `cK`, `cXS`, `cT`, `SignedDiamondIdentifiableC`: the signed diamond tensor problem with complex
  tensors (the same shape as `SignedDiamondIdentifiable`).
* `signedK_lift`, `signedXS_lift`, `signedT_lift`: the `ℤ₃`-Fourier lift. The anchor is extended by
  `Fin k → Fin 3`, each wire by `Fin 3`, and each tensor is replaced by the real part of a
  character-twisted complex tensor (`ζ = e^{2πi/3}`). Every lifted contraction is an explicit real
  multiple of `Re` of the complex contraction times a character.
* `signedDiamondIdentifiableC_of_real`: a complex twin yields a real signed twin (use `λ = 1` and
  `λ = -i`); `signedDiamondIdentifiable_iff_complex`.
* `diamond_PGIdentifiable_iff_complexTensorID`: on every `diamondGraph k` (`k ≥ 1`),
  `PGIdentifiable ↔ SignedDiamondIdentifiableC`. So a `PGIdentifiable` diamond never has a complex
  tensor twin, so no complex-twin argument can refute r.e. derivability of a `PGIdentifiable`
  diamond target.
-/

set_option autoImplicit false

open scoped BigOperators Classical Matrix

namespace Causality
namespace TCSyntacticGraphSeparation

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness TCGenMCT TCPlus
open TCSwapProj TCFactorSwapProj TCMultiSplitSwap TCFourierObstruction
open TCGroupGaugeObstruction TCDiamondFrontier TCCyclicLRProj
open TCTNGenInv TCTNGenInvL8 TCTNGenInvL9 TCTNGenInvL10 TCTNGenInvL11
open TCGeneralTNGenInv TCSyntacticCoreFieldSound

set_option linter.unusedSectionVars false

/-! ### Part 1: The r.e. calculus `EqGeneralTNGenInvDerivable` -/

section EqCalculus

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- **The r.e. graph-level calculus.** Identical to `GeneralTNGenInvDerivable` except that the
tensor-network step of `tnHyperGenInv` must be a syntactic `GenInvTNEq` derivation
(`GenInvTNProof.ofEq`); the oracles `ofNilpTrace` / `ofSignedAlg` are not available. -/
inductive EqGeneralTNGenInvDerivable (G : SemiMarkovianGraph V U)
    (𝒟 : Finset (Finset V × Finset V)) : Finset V → Finset V → Prop
  | input {p : Finset V × Finset V} : p ∈ 𝒟 → Disjoint p.1 p.2 →
      EqGeneralTNGenInvDerivable G 𝒟 p.1 (Finset.univ \ p.2)
  | empty (P : Finset V) : EqGeneralTNGenInvDerivable G 𝒟 ∅ P
  | canon_down {X P : Finset V} : X ⊆ P → EqGeneralTNGenInvDerivable G 𝒟 X P →
      EqGeneralTNGenInvDerivable G 𝒟 X (G.ancIn P X)
  | canon_up {X P : Finset V} : X ⊆ P → EqGeneralTNGenInvDerivable G 𝒟 X (G.ancIn P X) →
      EqGeneralTNGenInvDerivable G 𝒟 X P
  | r1 {X P X' : Finset V} : X ⊆ P → X' ⊆ X → EqGeneralTNGenInvDerivable G 𝒟 X P →
      EqGeneralTNGenInvDerivable G 𝒟 X' P
  | r2 {X P : Finset V} (C : Finset V) : X ⊆ P → G.ancIn P X = P →
      EqGeneralTNGenInvDerivable G 𝒟 X P →
      EqGeneralTNGenInvDerivable G 𝒟 (PGIDHorizon.latProjCCompOfSet G (P \ X) X C)
        (latProjBlock G (P \ X) (PGIDHorizon.latProjCCompOfSet G (P \ X) X C))
  | r4 {X S₁ S₂ : Finset V} : Disjoint S₁ S₂ → NoCrossLatent G S₁ S₂ →
      (∀ v ∈ S₁, ∀ w ∈ S₂, G.dir w v → w ∈ X) → (∀ v ∈ S₂, ∀ w ∈ S₁, G.dir w v → w ∈ X) →
      EqGeneralTNGenInvDerivable G 𝒟 X (S₁ ∪ S₂) →
      EqGeneralTNGenInvDerivable G 𝒟 (openIdx G X (S₁ ∪ S₂) S₁) S₁ →
      EqGeneralTNGenInvDerivable G 𝒟 (openIdx G X (S₁ ∪ S₂) S₂) S₂
  | r3 {A Mid L X : Finset V} : Disjoint A Mid → Disjoint A L → Disjoint Mid L →
      NoCrossLatent G A Mid → NoCrossLatent G A L → NoCrossLatent G Mid L →
      EqGeneralTNGenInvDerivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (A ∪ Mid)) (A ∪ Mid) →
      EqGeneralTNGenInvDerivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (Mid ∪ L)) (Mid ∪ L) →
      EqGeneralTNGenInvDerivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) Mid) Mid →
      EqGeneralTNGenInvDerivable G 𝒟 X (A ∪ Mid ∪ L)
  | hg {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Finset V} (X : Finset V)
      (𝒥 : Finset (Finset ι)) : BlockPartition G S →
      (∀ J ∈ 𝒥, EqGeneralTNGenInvDerivable G 𝒟
        (openIdx G X (Finset.univ.biUnion S) (J.biUnion S)) (J.biUnion S)) →
      Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true) →
      EqGeneralTNGenInvDerivable G 𝒟 X (Finset.univ.biUnion S)
  /-- `tnHyperGenInv` restricted to `GenInvTNProof.ofEq`. -/
  | tnHyperGenInv {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
      {X_T P_T : Finset V}
      (F : E → Finset V) (I : L → Finset V) (inc : E → Finset L)
      (Prem : Finset (Finset E × Finset L)) :
      X_T ⊆ P_T →
      Finset.univ.biUnion F = P_T →
      (∀ e₁ e₂ : E, e₁ ≠ e₂ → Disjoint (F e₁) (F e₂)) →
      (∀ e₁ e₂ : E, e₁ ≠ e₂ → NoCrossLatent G (F e₁) (F e₂)) →
      Finset.univ.biUnion I = P_T \ X_T →
      (∀ l₁ l₂ : L, l₁ ≠ l₂ → Disjoint (I l₁) (I l₂)) →
      Finset.univ.biUnion inc = Finset.univ →
      (∀ e : E, (F e ∪ paSet G (F e)) ∩ (P_T \ X_T) ⊆ (inc e).biUnion I) →
      (∀ p ∈ Prem, ((p.1.biUnion inc) \ p.2).biUnion I ⊆ p.1.biUnion F) →
      (∀ p ∈ Prem, EqGeneralTNGenInvDerivable G 𝒟
        (p.1.biUnion F \ ((p.1.biUnion inc) \ p.2).biUnion I) (p.1.biUnion F)) →
      GenInvTNEq inc Prem (fullExpr inc false) (fullExpr inc true) →
      EqGeneralTNGenInvDerivable G 𝒟 X_T P_T

/-- The r.e. calculus identifies target `(X, Y)`. -/
def EqGeneralTNGenInvIdentifies (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V))
    (X Y : Finset V) : Prop :=
  EqGeneralTNGenInvDerivable G 𝒟 X (Finset.univ \ Y)

/-- Every r.e. derivation is a `GeneralTNGenInvDerivable` derivation (the `ofEq` step is one
of the three `GenInvTNProof` constructors). -/
theorem EqGeneralTNGenInvDerivable.toGeneral {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V}
    (h : EqGeneralTNGenInvDerivable G 𝒟 X P) : GeneralTNGenInvDerivable G 𝒟 X P := by
  induction h with
  | input hp hd => exact .input hp hd
  | empty P => exact .empty P
  | canon_down hXP _ ih => exact .canon_down hXP ih
  | canon_up hXP _ ih => exact .canon_up hXP ih
  | r1 hXP hX'X _ ih => exact .r1 hXP hX'X ih
  | r2 C hXP hanc _ ih => exact .r2 C hXP hanc ih
  | r4 hdisj hlat h12 h21 _ _ ihT ih1 => exact .r4 hdisj hlat h12 h21 ihT ih1
  | r3 hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 => exact .r3 hAM hAL hML lAM lAL lML ih1 ih2 ih3
  | hg X 𝒥 hP _ hr ih => exact .hg X 𝒥 hP ih hr
  | tnHyperGenInv F I inc Prem hX hFp hFd hFl hIp hId hLc hdep hPI _ hEq ih =>
    exact .tnHyperGenInv F I inc Prem hX hFp hFd hFl hIp hId hLc hdep hPI ih (.ofEq hEq)

/-- **Soundness of the r.e. calculus** for `PGIdentifiable` on every semi-Markovian graph. -/
theorem EqGeneralTNGenInvDerivable.sound {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V}
    (h : EqGeneralTNGenInvDerivable G 𝒟 X P) : PGIdentifiable G 𝒟 X (Finset.univ \ P) :=
  GeneralTNGenInvDerivable.sound h.toGeneral

theorem EqGeneralTNGenInvIdentifies.toGeneral {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    (h : EqGeneralTNGenInvIdentifies G 𝒟 X Y) : GeneralTNGenInvIdentifies G 𝒟 X Y :=
  EqGeneralTNGenInvDerivable.toGeneral h

theorem EqGeneralTNGenInvIdentifies.sound {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    (h : EqGeneralTNGenInvIdentifies G 𝒟 X Y) : PGIdentifiable G 𝒟 X Y :=
  GeneralTNGenInvIdentifies.sound h.toGeneral

end EqCalculus

/-! ### Part 2: A field-parametric over-approximation -/

section FieldParametric

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- **Field-parametric over-approximation.** TC rules plus `tnHyperGenInv` whose tensor step is
entailment over every field `K` in the class `𝒦` (`HyperTNEntailsK K`). -/
inductive FieldTNGeneralDerivable (𝒦 : ∀ (K : Type), Field K → Prop)
    (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V)) :
    Finset V → Finset V → Prop
  | input {p : Finset V × Finset V} : p ∈ 𝒟 → Disjoint p.1 p.2 →
      FieldTNGeneralDerivable 𝒦 G 𝒟 p.1 (Finset.univ \ p.2)
  | empty (P : Finset V) : FieldTNGeneralDerivable 𝒦 G 𝒟 ∅ P
  | canon_down {X P : Finset V} : X ⊆ P → FieldTNGeneralDerivable 𝒦 G 𝒟 X P →
      FieldTNGeneralDerivable 𝒦 G 𝒟 X (G.ancIn P X)
  | canon_up {X P : Finset V} : X ⊆ P → FieldTNGeneralDerivable 𝒦 G 𝒟 X (G.ancIn P X) →
      FieldTNGeneralDerivable 𝒦 G 𝒟 X P
  | r1 {X P X' : Finset V} : X ⊆ P → X' ⊆ X → FieldTNGeneralDerivable 𝒦 G 𝒟 X P →
      FieldTNGeneralDerivable 𝒦 G 𝒟 X' P
  | r2 {X P : Finset V} (C : Finset V) : X ⊆ P → G.ancIn P X = P →
      FieldTNGeneralDerivable 𝒦 G 𝒟 X P →
      FieldTNGeneralDerivable 𝒦 G 𝒟 (PGIDHorizon.latProjCCompOfSet G (P \ X) X C)
        (latProjBlock G (P \ X) (PGIDHorizon.latProjCCompOfSet G (P \ X) X C))
  | r4 {X S₁ S₂ : Finset V} : Disjoint S₁ S₂ → NoCrossLatent G S₁ S₂ →
      (∀ v ∈ S₁, ∀ w ∈ S₂, G.dir w v → w ∈ X) → (∀ v ∈ S₂, ∀ w ∈ S₁, G.dir w v → w ∈ X) →
      FieldTNGeneralDerivable 𝒦 G 𝒟 X (S₁ ∪ S₂) →
      FieldTNGeneralDerivable 𝒦 G 𝒟 (openIdx G X (S₁ ∪ S₂) S₁) S₁ →
      FieldTNGeneralDerivable 𝒦 G 𝒟 (openIdx G X (S₁ ∪ S₂) S₂) S₂
  | r3 {A Mid L X : Finset V} : Disjoint A Mid → Disjoint A L → Disjoint Mid L →
      NoCrossLatent G A Mid → NoCrossLatent G A L → NoCrossLatent G Mid L →
      FieldTNGeneralDerivable 𝒦 G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (A ∪ Mid)) (A ∪ Mid) →
      FieldTNGeneralDerivable 𝒦 G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (Mid ∪ L)) (Mid ∪ L) →
      FieldTNGeneralDerivable 𝒦 G 𝒟 (openIdx G X (A ∪ Mid ∪ L) Mid) Mid →
      FieldTNGeneralDerivable 𝒦 G 𝒟 X (A ∪ Mid ∪ L)
  | hg {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Finset V} (X : Finset V)
      (𝒥 : Finset (Finset ι)) : BlockPartition G S →
      (∀ J ∈ 𝒥, FieldTNGeneralDerivable 𝒦 G 𝒟
        (openIdx G X (Finset.univ.biUnion S) (J.biUnion S)) (J.biUnion S)) →
      Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true) →
      FieldTNGeneralDerivable 𝒦 G 𝒟 X (Finset.univ.biUnion S)
  | tnHyperGenInv {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
      {X_T P_T : Finset V}
      (F : E → Finset V) (I : L → Finset V) (inc : E → Finset L)
      (Prem : Finset (Finset E × Finset L)) :
      X_T ⊆ P_T →
      Finset.univ.biUnion F = P_T →
      (∀ e₁ e₂ : E, e₁ ≠ e₂ → Disjoint (F e₁) (F e₂)) →
      (∀ e₁ e₂ : E, e₁ ≠ e₂ → NoCrossLatent G (F e₁) (F e₂)) →
      Finset.univ.biUnion I = P_T \ X_T →
      (∀ l₁ l₂ : L, l₁ ≠ l₂ → Disjoint (I l₁) (I l₂)) →
      Finset.univ.biUnion inc = Finset.univ →
      (∀ e : E, (F e ∪ paSet G (F e)) ∩ (P_T \ X_T) ⊆ (inc e).biUnion I) →
      (∀ p ∈ Prem, ((p.1.biUnion inc) \ p.2).biUnion I ⊆ p.1.biUnion F) →
      (∀ p ∈ Prem, FieldTNGeneralDerivable 𝒦 G 𝒟
        (p.1.biUnion F \ ((p.1.biUnion inc) \ p.2).biUnion I) (p.1.biUnion F)) →
      (∀ (K : Type) (hK : Field K), 𝒦 K hK → @HyperTNEntailsK K hK E L _ _ _ _ inc Prem) →
      FieldTNGeneralDerivable 𝒦 G 𝒟 X_T P_T

/-- The real field class. -/
def realClass : ∀ (K : Type), Field K → Prop := fun K hK => K = ℝ ∧ HEq hK (inferInstance : Field ℝ)

/-- **Every r.e. derivation lies in the over-approximation for every field class.** -/
theorem EqGeneralTNGenInvDerivable.toFieldTN (𝒦 : ∀ (K : Type), Field K → Prop)
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V}
    (h : EqGeneralTNGenInvDerivable G 𝒟 X P) : FieldTNGeneralDerivable 𝒦 G 𝒟 X P := by
  induction h with
  | input hp hd => exact .input hp hd
  | empty P => exact .empty P
  | canon_down hXP _ ih => exact .canon_down hXP ih
  | canon_up hXP _ ih => exact .canon_up hXP ih
  | r1 hXP hX'X _ ih => exact .r1 hXP hX'X ih
  | r2 C hXP hanc _ ih => exact .r2 C hXP hanc ih
  | r4 hdisj hlat h12 h21 _ _ ihT ih1 => exact .r4 hdisj hlat h12 h21 ihT ih1
  | r3 hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 => exact .r3 hAM hAL hML lAM lAL lML ih1 ih2 ih3
  | hg X 𝒥 hP _ hr ih => exact .hg X 𝒥 hP ih hr
  | tnHyperGenInv F I inc Prem hX hFp hFd hFl hIp hId hLc hdep hPI _ hEq ih =>
    exact .tnHyperGenInv F I inc Prem hX hFp hFd hFl hIp hId hLc hdep hPI ih
      (fun K hK _ => @genInvTNEq_to_hyperTNEntailsK _ _ _ _ _ _ inc Prem hEq K hK)

/-- With the real field class, the over-approximation is exactly `GeneralTNGenInvDerivable`. -/
theorem fieldTNGeneralDerivable_real_iff {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V} :
    FieldTNGeneralDerivable realClass G 𝒟 X P ↔ GeneralTNGenInvDerivable G 𝒟 X P := by
  constructor
  · intro h
    induction h with
    | input hp hd => exact .input hp hd
    | empty P => exact .empty P
    | canon_down hXP _ ih => exact .canon_down hXP ih
    | canon_up hXP _ ih => exact .canon_up hXP ih
    | r1 hXP hX'X _ ih => exact .r1 hXP hX'X ih
    | r2 C hXP hanc _ ih => exact .r2 C hXP hanc ih
    | r4 hdisj hlat h12 h21 _ _ ihT ih1 => exact .r4 hdisj hlat h12 h21 ihT ih1
    | r3 hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
      exact .r3 hAM hAL hML lAM lAL lML ih1 ih2 ih3
    | hg X 𝒥 hP _ hr ih => exact .hg X 𝒥 hP ih hr
    | tnHyperGenInv F I inc Prem hX hFp hFd hFl hIp hId hLc hdep hPI _ hK ih =>
      exact .tnHyperGenInv F I inc Prem hX hFp hFd hFl hIp hId hLc hdep hPI ih
        (.ofSignedAlg (hK ℝ inferInstance ⟨rfl, HEq.rfl⟩))
  · intro h
    induction h with
    | input hp hd => exact .input hp hd
    | empty P => exact .empty P
    | canon_down hXP _ ih => exact .canon_down hXP ih
    | canon_up hXP _ ih => exact .canon_up hXP ih
    | r1 hXP hX'X _ ih => exact .r1 hXP hX'X ih
    | r2 C hXP hanc _ ih => exact .r2 C hXP hanc ih
    | r4 hdisj hlat h12 h21 _ _ ihT ih1 => exact .r4 hdisj hlat h12 h21 ihT ih1
    | r3 hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
      exact .r3 hAM hAL hML lAM lAL lML ih1 ih2 ih3
    | hg X 𝒥 hP _ hr ih => exact .hg X 𝒥 hP ih hr
    | tnHyperGenInv F I inc Prem hX hFp hFd hFl hIp hId hLc hdep hPI _ hPf ih =>
      refine .tnHyperGenInv F I inc Prem hX hFp hFd hFl hIp hId hLc hdep hPI ih ?_
      rintro K hK ⟨rfl, hKeq⟩
      cases hKeq
      exact hPf.sound

/-- **Certificate shape for a graph-level 2A separation.** To show a target is not derivable in the
r.e. calculus it suffices to show it is not derivable in the over-approximation for some field
class `𝒦` (for instance `𝒦 = (· = ℂ)` or a finite field). -/
theorem not_eqGeneral_of_not_fieldTN (𝒦 : ∀ (K : Type), Field K → Prop)
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V}
    (h : ¬ FieldTNGeneralDerivable 𝒦 G 𝒟 X P) : ¬ EqGeneralTNGenInvDerivable G 𝒟 X P :=
  fun h' => h (h'.toFieldTN 𝒦)

end FieldParametric

/-! ### Part 3: No complex twin on any `PGIdentifiable` diamond (ℤ₃-Fourier lift) -/

section ComplexLift

/-- Complex signed `K`-contraction. -/
def cK {k : ℕ} {I_A : Type} [Fintype I_A] {I : Fin k → Type}
    (p : I_A → ℂ) (B : ∀ i : Fin k, I_A → I i → ℂ) (b : ∀ i : Fin k, I i) : ℂ :=
  ∑ a : I_A, p a * ∏ i : Fin k, B i a (b i)

/-- Complex signed `X_S`-contraction. -/
def cXS {k : ℕ} {I_A : Type} {I : Fin k → Type} [∀ i, Fintype (I i)]
    (B : ∀ i : Fin k, I_A → I i → ℂ) (W : (∀ i : Fin k, I i) → ℂ)
    (S : Finset (Fin k)) (a : I_A) (bR : ∀ i : (Finset.univ \ S : Finset (Fin k)), I i) : ℂ :=
  ∑ bS : (∀ i : S, I i), (∏ i : S, B i.val a (bS i)) * W (mergeSub (I := I) S bS bR)

/-- Complex signed target contraction. -/
def cT {k : ℕ} {I_A : Type} [Fintype I_A] {I : Fin k → Type} [∀ i, Fintype (I i)]
    (p : I_A → ℂ) (B : ∀ i : Fin k, I_A → I i → ℂ) (W : (∀ i : Fin k, I i) → ℂ) : ℂ :=
  ∑ a : I_A, ∑ b : (∀ i : Fin k, I i), p a * (∏ i : Fin k, B i a (b i)) * W b

lemma cT_eq_sum_K {k : ℕ} {I_A : Type} [Fintype I_A] {I : Fin k → Type} [∀ i, Fintype (I i)]
    (p : I_A → ℂ) (B : ∀ i : Fin k, I_A → I i → ℂ) (W : (∀ i : Fin k, I i) → ℂ) :
    cT p B W = ∑ b : (∀ i : Fin k, I i), cK p B b * W b := by
  unfold cT cK
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_mul]

/-- **Signed diamond identifiability over `ℂ`**: the same tensor problem as
`SignedDiamondIdentifiable`, with complex tensors. -/
def SignedDiamondIdentifiableC (k : ℕ) (ℱ : Finset (Finset (Fin k))) : Prop :=
  ∀ (I_A : Type) [Fintype I_A] [DecidableEq I_A]
    (I : Fin k → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (p₁ p₂ : I_A → ℂ) (B₁ B₂ : ∀ i : Fin k, I_A → I i → ℂ)
    (W₁ W₂ : (∀ i : Fin k, I i) → ℂ),
    (∀ b, cK p₁ B₁ b = cK p₂ B₂ b) →
    (∀ S ∈ ℱ, ∀ a bR, cXS B₁ W₁ S a bR = cXS B₂ W₂ S a bR) →
    cT p₁ B₁ W₁ = cT p₂ B₂ W₂

/-! #### A primitive cube root of unity -/

/-- `ζ = -1/2 + (√3/2) i`. -/
noncomputable def zeta3 : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

lemma zeta3_one_add : 1 + zeta3 + zeta3 ^ 2 = 0 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [zeta3, pow_two] <;> nlinarith [h3]

lemma zeta3_cube : zeta3 ^ 3 = 1 := by
  linear_combination (zeta3 - 1) * zeta3_one_add

lemma conj_zeta3 : (starRingEnd ℂ) zeta3 = zeta3 ^ 2 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [zeta3, pow_two] <;> nlinarith [h3]

/-- The character `x ↦ ζ^x` on `Fin 3`. -/
noncomputable def ph (x : Fin 3) : ℂ := zeta3 ^ x.val

lemma conj_ph (x : Fin 3) : (starRingEnd ℂ) (ph x) = ph x ^ 2 := by
  unfold ph; rw [map_pow, conj_zeta3, ← pow_mul, ← pow_mul, mul_comm]

lemma ph_cube (x : Fin 3) : ph x ^ 3 = 1 := by
  unfold ph; rw [← pow_mul, mul_comm, pow_mul, zeta3_cube, one_pow]

lemma sum_ph : ∑ x : Fin 3, ph x = 0 := by
  simp only [Fin.sum_univ_three, ph, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  linear_combination zeta3_one_add

lemma sum_ph_sq : ∑ x : Fin 3, ph x ^ 2 = 0 := by
  simp only [Fin.sum_univ_three, ph, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  linear_combination zeta3_one_add + zeta3 * zeta3_cube

lemma sum_alpha (c u : ℂ) (hu : (starRingEnd ℂ) u = u ^ 2) :
    ∑ x : Fin 3, ph x ^ 2 * (((c * (ph x * u)).re : ℝ) : ℂ) = 3 / 2 * (c * u) := by
  simp only [Complex.re_eq_add_conj, map_mul, conj_ph, hu]
  simp only [Fin.sum_univ_three, ph, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  linear_combination (c * u * (zeta3 ^ 3 + 2) / 2 +
      (starRingEnd ℂ) c * u ^ 2 * (zeta3 + zeta3 ^ 2 * (zeta3 ^ 3 + 1)) / 2) * zeta3_cube +
    ((starRingEnd ℂ) c * u ^ 2 / 2) * zeta3_one_add

lemma sum_alphaC (c u : ℂ) (hu : (starRingEnd ℂ) u = u ^ 2) :
    ∑ x : Fin 3, (ph x ^ 2) ^ 2 * (((c * (ph x * u)).re : ℝ) : ℂ) =
      3 / 2 * ((starRingEnd ℂ) c * u ^ 2) := by
  simp only [Complex.re_eq_add_conj, map_mul, conj_ph, hu]
  simp only [Fin.sum_univ_three, ph, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  linear_combination (c * u * (zeta3 ^ 2 + zeta3 * (zeta3 ^ 6 + zeta3 ^ 3 + 1)) / 2 +
      (starRingEnd ℂ) c * u ^ 2 * (zeta3 ^ 9 + zeta3 ^ 6 + 2 * zeta3 ^ 3 + 2) / 2) * zeta3_cube +
    (c * u / 2) * zeta3_one_add

/-! #### The lift -/

variable {k : ℕ} {I_A : Type} [Fintype I_A] [DecidableEq I_A]
variable {I : Fin k → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

/-- Lifted anchor tensor on `I_A × (ZMod 3)^k`. -/
noncomputable def liftP (lam : ℂ) (p : I_A → ℂ) : I_A × (Fin k → Fin 3) → ℝ :=
  fun a' => (lam * p a'.1 * ∏ i, ph (a'.2 i) ^ 2).re

/-- Lifted wire tensors on `(I_A × (ZMod 3)^k) × (I i × ZMod 3)`. -/
noncomputable def liftB (B : ∀ i : Fin k, I_A → I i → ℂ) :
    ∀ i : Fin k, I_A × (Fin k → Fin 3) → I i × Fin 3 → ℝ :=
  fun i a' b' => (B i a'.1 b'.1 * (ph (a'.2 i) * ph b'.2)).re

/-- Lifted sink tensor on `∏ᵢ (I i × ZMod 3)`. -/
noncomputable def liftW (W : (∀ i : Fin k, I i) → ℂ) : (∀ i : Fin k, I i × Fin 3) → ℝ :=
  fun b' => (W (fun i => (b' i).1) * ∏ i, ph (b' i).2 ^ 2).re

/-- Splitting a family of pairs. -/
def pairSplit {κ : Type} (J : κ → Type) : (∀ i, J i × Fin 3) ≃ (∀ i, J i) × (κ → Fin 3) where
  toFun b := (fun i => (b i).1, fun i => (b i).2)
  invFun q i := (q.1 i, q.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

lemma sum_prod_eq {κ : Type} [Fintype κ] [DecidableEq κ] (f : κ → Fin 3 → ℂ) :
    ∑ g : κ → Fin 3, ∏ i, f i (g i) = ∏ i, ∑ x, f i x := (Fintype.prod_sum f).symm

lemma signedK_lift (lam : ℂ) (p : I_A → ℂ) (B : ∀ i : Fin k, I_A → I i → ℂ)
    (b' : ∀ i : Fin k, I i × Fin 3) :
    signedK (I := fun i => I i × Fin 3) (liftP lam p) (liftB B) b' =
      (3 / 2 : ℝ) ^ k * (lam * cK p B (fun i => (b' i).1) * ∏ i, ph (b' i).2).re := by
  apply Complex.ofReal_injective
  have hg : ∀ a : I_A, ∑ g : Fin k → Fin 3, ((liftP lam p (a, g) : ℝ) : ℂ) *
      ∏ i, ((liftB B i (a, g) (b' i) : ℝ) : ℂ) =
      (3 / 2 : ℂ) ^ k * ((lam * p a * ∏ i, (B i a (b' i).1 * ph (b' i).2) +
        (starRingEnd ℂ) (lam * p a * ∏ i, (B i a (b' i).1 * ph (b' i).2))) / 2) := by
    intro a
    obtain ⟨R, hR⟩ : ∃ R : Fin k → Fin 3 → ℂ, ∀ i x,
        R i x = (((B i a (b' i).1 * (ph x * ph (b' i).2)).re : ℝ) : ℂ) := ⟨_, fun _ _ => rfl⟩
    have hB : ∀ g : Fin k → Fin 3, ∀ i, ((liftB B i (a, g) (b' i) : ℝ) : ℂ) = R i (g i) :=
      fun g i => (hR i (g i)).symm
    have hP : ∀ g : Fin k → Fin 3, ((liftP lam p (a, g) : ℝ) : ℂ) =
        lam * p a / 2 * ∏ i, ph (g i) ^ 2 +
          (starRingEnd ℂ) (lam * p a) / 2 * ∏ i, (ph (g i) ^ 2) ^ 2 := by
      intro g
      simp only [liftP, Complex.re_eq_add_conj, map_mul, map_prod, map_pow, conj_ph]
      ring
    have e : ∀ g : Fin k → Fin 3, ((liftP lam p (a, g) : ℝ) : ℂ) *
        ∏ i, ((liftB B i (a, g) (b' i) : ℝ) : ℂ) =
        lam * p a / 2 * ∏ i, (ph (g i) ^ 2 * R i (g i)) +
          (starRingEnd ℂ) (lam * p a) / 2 * ∏ i, ((ph (g i) ^ 2) ^ 2 * R i (g i)) := by
      intro g
      rw [hP g, Finset.prod_congr rfl (fun i _ => hB g i), Finset.prod_mul_distrib,
        Finset.prod_mul_distrib]
      ring
    rw [Finset.sum_congr rfl (fun g _ => e g), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, sum_prod_eq (fun i x => ph x ^ 2 * R i x),
      sum_prod_eq (fun i x => (ph x ^ 2) ^ 2 * R i x)]
    have h1 : ∀ i, ∑ x : Fin 3, ph x ^ 2 * R i x = 3 / 2 * (B i a (b' i).1 * ph (b' i).2) := by
      intro i; simp_rw [hR]; exact sum_alpha _ _ (conj_ph _)
    have h2 : ∀ i, ∑ x : Fin 3, (ph x ^ 2) ^ 2 * R i x =
        3 / 2 * ((starRingEnd ℂ) (B i a (b' i).1) * ph (b' i).2 ^ 2) := by
      intro i; simp_rw [hR]; exact sum_alphaC _ _ (conj_ph _)
    rw [Finset.prod_congr rfl (fun i _ => h1 i), Finset.prod_congr rfl (fun i _ => h2 i)]
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, map_mul, map_prod,
      conj_ph]
    ring
  simp only [signedK, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod,
    Complex.ofReal_pow, Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl (fun a _ => hg a), ← Finset.mul_sum, ← Finset.sum_div,
    Finset.sum_add_distrib, ← map_sum, Complex.re_eq_add_conj]
  have hY : ∑ a : I_A, lam * p a * ∏ i, (B i a (b' i).1 * ph (b' i).2) =
      lam * cK p B (fun i => (b' i).1) * ∏ i, ph (b' i).2 := by
    simp only [cK, Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _; ring
  rw [hY]; push_cast; ring

lemma prod_mergeSub3 (S : Finset (Fin k)) (hS : ∀ _i : S, Fin 3)
    (hR : ∀ _i : (Finset.univ \ S : Finset (Fin k)), Fin 3) (f : Fin 3 → ℂ) :
    ∏ j, f (mergeSub (I := fun _ => Fin 3) S hS hR j) =
      (∏ i : S, f (hS i)) * ∏ i : (Finset.univ \ S : Finset (Fin k)), f (hR i) := by
  rw [← Finset.prod_mul_prod_compl S, Finset.compl_eq_univ_sdiff]
  congr 1
  · rw [← Finset.prod_coe_sort S]
    apply Finset.prod_congr rfl; intro i _; simp [mergeSub, i.2]
  · rw [← Finset.prod_coe_sort (Finset.univ \ S)]
    apply Finset.prod_congr rfl; intro i _
    have hi : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2
    simp [mergeSub, hi]

lemma mergeSub_pair (S : Finset (Fin k)) (bS : ∀ i : S, I i) (hS : ∀ _i : S, Fin 3)
    (bR' : ∀ i : (Finset.univ \ S : Finset (Fin k)), I i × Fin 3) :
    mergeSub (I := fun i => I i × Fin 3) S (fun i => (bS i, hS i)) bR' =
      fun j => (mergeSub (I := I) S bS (fun i => (bR' i).1) j,
        mergeSub (I := fun _ => Fin 3) S hS (fun i => (bR' i).2) j) := by
  funext j; unfold mergeSub; split_ifs <;> rfl

lemma signedXS_lift (B : ∀ i : Fin k, I_A → I i → ℂ) (W : (∀ i : Fin k, I i) → ℂ)
    (S : Finset (Fin k)) (a' : I_A × (Fin k → Fin 3))
    (bR' : ∀ i : (Finset.univ \ S : Finset (Fin k)), I i × Fin 3) :
    signedXS (I := fun i => I i × Fin 3) (liftB B) (liftW W) S a' bR' =
      (∏ _i : S, (3 / 2 : ℝ)) * (cXS B W S a'.1 (fun i => (bR' i).1) *
        (∏ i : S, ph (a'.2 i)) *
        ∏ i : (Finset.univ \ S : Finset (Fin k)), ph (bR' i).2 ^ 2).re := by
  apply Complex.ofReal_injective
  set GR : ℂ := ∏ i : (Finset.univ \ S : Finset (Fin k)), ph (bR' i).2 ^ 2 with hGR
  have hGRc : (starRingEnd ℂ) GR = ∏ i : (Finset.univ \ S : Finset (Fin k)), (ph (bR' i).2 ^ 2) ^ 2 := by
    rw [hGR, map_prod]; simp only [map_pow, conj_ph]
  have hb : ∀ bS : (∀ i : S, I i), ∑ hS : (∀ i : S, Fin 3),
      ((∏ i : S, ((liftB B i.val a' (bS i, hS i) : ℝ) : ℂ)) *
        ((liftW W (mergeSub (I := fun i => I i × Fin 3) S (fun i => (bS i, hS i)) bR') : ℝ) : ℂ)) =
      (∏ _i : S, (3 / 2 : ℂ)) *
        ((W (mergeSub (I := I) S bS (fun i => (bR' i).1)) * GR *
            ∏ i : S, (B i.val a'.1 (bS i) * ph (a'.2 i)) +
          (starRingEnd ℂ) (W (mergeSub (I := I) S bS (fun i => (bR' i).1)) * GR *
            ∏ i : S, (B i.val a'.1 (bS i) * ph (a'.2 i)))) / 2) := by
    intro bS
    obtain ⟨R, hR⟩ : ∃ R : S → Fin 3 → ℂ, ∀ i x,
        R i x = (((B i.val a'.1 (bS i) * (ph x * ph (a'.2 i))).re : ℝ) : ℂ) :=
      ⟨_, fun _ _ => rfl⟩
    have hB : ∀ hS : (∀ i : S, Fin 3), ∀ i : S,
        ((liftB B i.val a' (bS i, hS i) : ℝ) : ℂ) = R i (hS i) := by
      intro hS i; rw [hR]; simp only [liftB]; congr 2; ring
    set Wm := W (mergeSub (I := I) S bS (fun i => (bR' i).1)) with hWm
    have hW : ∀ hS : (∀ i : S, Fin 3),
        ((liftW W (mergeSub (I := fun i => I i × Fin 3) S (fun i => (bS i, hS i)) bR') : ℝ) : ℂ) =
          Wm * GR / 2 * ∏ i : S, ph (hS i) ^ 2 +
            (starRingEnd ℂ) (Wm * GR) / 2 * ∏ i : S, (ph (hS i) ^ 2) ^ 2 := by
      intro hS
      simp only [liftW, mergeSub_pair]
      rw [prod_mergeSub3 S hS (fun i => (bR' i).2) (fun x => ph x ^ 2), Complex.re_eq_add_conj]
      simp only [map_mul, map_prod, map_pow, conj_ph, hGRc]
      rw [hGR]; ring
    have e1 : ∀ hS : (∀ i : S, Fin 3), (∏ i : S, R i (hS i)) * (Wm * GR / 2 * ∏ i : S, ph (hS i) ^ 2) =
        Wm * GR / 2 * ∏ i : S, (ph (hS i) ^ 2 * R i (hS i)) := by
      intro hS; rw [Finset.prod_mul_distrib]; ring
    have e2 : ∀ hS : (∀ i : S, Fin 3), (∏ i : S, R i (hS i)) *
        ((starRingEnd ℂ) (Wm * GR) / 2 * ∏ i : S, (ph (hS i) ^ 2) ^ 2) =
        (starRingEnd ℂ) (Wm * GR) / 2 * ∏ i : S, ((ph (hS i) ^ 2) ^ 2 * R i (hS i)) := by
      intro hS; rw [Finset.prod_mul_distrib]; ring
    rw [Finset.sum_congr rfl (fun hS _ => by
      rw [Finset.prod_congr rfl (fun i _ => hB hS i), hW hS, mul_add, e1 hS, e2 hS]),
      Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_prod_eq (fun i x => ph x ^ 2 * R i x),
      sum_prod_eq (fun i x => (ph x ^ 2) ^ 2 * R i x)]
    have h1 : ∀ i : S, ∑ x : Fin 3, ph x ^ 2 * R i x = 3 / 2 * (B i.val a'.1 (bS i) * ph (a'.2 i)) := by
      intro i; simp_rw [hR]; exact sum_alpha _ _ (conj_ph _)
    have h2 : ∀ i : S, ∑ x : Fin 3, (ph x ^ 2) ^ 2 * R i x =
        3 / 2 * ((starRingEnd ℂ) (B i.val a'.1 (bS i)) * ph (a'.2 i) ^ 2) := by
      intro i; simp_rw [hR]; exact sum_alphaC _ _ (conj_ph _)
    simp_rw [h1, h2, Finset.prod_mul_distrib, map_mul, map_prod, conj_ph]
    ring
  simp only [signedXS, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod]
  rw [← Equiv.sum_comp (pairSplit (fun i : S => I i.val)).symm, Fintype.sum_prod_type]
  simp only [pairSplit, Equiv.coe_fn_symm_mk]
  rw [Finset.sum_congr rfl (fun bS _ => hb bS), ← Finset.mul_sum, ← Finset.sum_div,
    Finset.sum_add_distrib, ← map_sum, Complex.re_eq_add_conj]
  have hY : ∑ bS : (∀ i : S, I i), W (mergeSub (I := I) S bS (fun i => (bR' i).1)) * GR *
      ∏ i : S, (B i.val a'.1 (bS i) * ph (a'.2 i)) =
      cXS B W S a'.1 (fun i => (bR' i).1) * (∏ i : S, ph (a'.2 i)) * GR := by
    simp only [cXS, Finset.prod_mul_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro bS _; ring
  rw [hY]; push_cast; ring

lemma sum_re_re (hk : 1 ≤ k) (x y : ℂ) :
    ∑ h : Fin k → Fin 3, (x * ∏ i, ph (h i)).re * (y * ∏ i, ph (h i) ^ 2).re =
      (3 : ℝ) ^ k / 2 * (x * y).re := by
  apply Complex.ofReal_injective
  push_cast
  have hc : ∀ h : Fin k → Fin 3, (starRingEnd ℂ) (∏ i, ph (h i)) = (∏ i, ph (h i)) ^ 2 := by
    intro h; rw [map_prod]; simp only [conj_ph, Finset.prod_pow]
  have h3 : ∀ h : Fin k → Fin 3, (∏ i, ph (h i)) ^ 3 = 1 := by
    intro h; rw [← Finset.prod_pow]; simp [ph_cube]
  have hterm : ∀ h : Fin k → Fin 3,
      (((x * ∏ i, ph (h i)).re : ℝ) : ℂ) * (((y * ∏ i, ph (h i) ^ 2).re : ℝ) : ℂ) =
        (x * y + (starRingEnd ℂ) (x * y)) / 4 +
          x * (starRingEnd ℂ) y / 4 * ∏ i, ph (h i) ^ 2 +
          (starRingEnd ℂ) x * y / 4 * ∏ i, ph (h i) := by
    intro h
    rw [Complex.re_eq_add_conj, Complex.re_eq_add_conj, Finset.prod_pow]
    simp only [map_mul, map_pow, hc]
    linear_combination (x * y * (∏ i, ph (h i)) ^ 0 / 4 * 0 +
      (x * (starRingEnd ℂ) y * (∏ i, ph (h i)) ^ 2 / 4 +
        (starRingEnd ℂ) x * y * (∏ i, ph (h i)) / 4 +
        (starRingEnd ℂ) x * (starRingEnd ℂ) y * ((∏ i, ph (h i)) ^ 3 + 1) / 4 +
        x * y / 4)) * h3 h
  rw [Finset.sum_congr rfl (fun h _ => hterm h), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_prod_eq (fun _ x => ph x ^ 2),
    sum_prod_eq (fun _ x => ph x), sum_ph, sum_ph_sq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hz : ∏ _i : Fin k, (0 : ℂ) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) rfl
  rw [hz, Complex.re_eq_add_conj, nsmul_eq_mul]
  push_cast; ring

lemma signedT_lift (hk : 1 ≤ k) (lam : ℂ) (p : I_A → ℂ) (B : ∀ i : Fin k, I_A → I i → ℂ)
    (W : (∀ i : Fin k, I i) → ℂ) :
    signedT (I := fun i => I i × Fin 3) (liftP lam p) (liftB B) (liftW W) =
      (3 / 2 : ℝ) ^ k * ((3 : ℝ) ^ k / 2) * (lam * cT p B W).re := by
  rw [signedT_eq_sum_K]
  simp_rw [signedK_lift]
  rw [← Equiv.sum_comp (pairSplit I).symm, Fintype.sum_prod_type]
  simp only [pairSplit, Equiv.coe_fn_symm_mk, liftW]
  have : ∀ b : (∀ i : Fin k, I i), ∑ h : Fin k → Fin 3,
      (3 / 2 : ℝ) ^ k * (lam * cK p B b * ∏ i, ph (h i)).re * (W b * ∏ i, ph (h i) ^ 2).re =
      (3 / 2 : ℝ) ^ k * ((3 : ℝ) ^ k / 2 * (lam * cK p B b * W b).re) := by
    intro b
    simp_rw [mul_assoc ((3 / 2 : ℝ) ^ k)]
    rw [← Finset.mul_sum, sum_re_re hk]
  rw [Finset.sum_congr rfl (fun b _ => this b), cT_eq_sum_K, Finset.mul_sum, Complex.re_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  have e : lam * (cK p B b * W b) = lam * cK p B b * W b := by ring
  rw [e]; ring

/-- **ℂ-twins lift to ℝ-twins on diamonds.** -/
theorem signedDiamondIdentifiableC_of_real (hk : 1 ≤ k) {ℱ : Finset (Finset (Fin k))}
    (h : SignedDiamondIdentifiable k ℱ) : SignedDiamondIdentifiableC k ℱ := by
  intro I_A _ _ I _ _ p₁ p₂ B₁ B₂ W₁ W₂ hK hX
  have key : ∀ lam : ℂ, (lam * cT p₁ B₁ W₁).re = (lam * cT p₂ B₂ W₂).re := by
    intro lam
    have hT := h (I_A × (Fin k → Fin 3)) (fun i => I i × Fin 3)
      (liftP lam p₁) (liftP lam p₂) (liftB B₁) (liftB B₂) (liftW W₁) (liftW W₂)
      (fun b' => by rw [signedK_lift, signedK_lift, hK])
      (fun S hS a' bR' => by rw [signedXS_lift, signedXS_lift, hX S hS])
    rw [signedT_lift hk, signedT_lift hk] at hT
    have hc : (3 / 2 : ℝ) ^ k * ((3 : ℝ) ^ k / 2) ≠ 0 := by positivity
    exact mul_left_cancel₀ hc hT
  apply Complex.ext
  · simpa using key 1
  · simpa using key (-Complex.I)

/-- The converse: a real twin is a complex twin. -/
theorem signedDiamondIdentifiable_of_complex {ℱ : Finset (Finset (Fin k))}
    (h : SignedDiamondIdentifiableC k ℱ) : SignedDiamondIdentifiable k ℱ := by
  intro I_A _ _ I _ _ p₁ p₂ B₁ B₂ W₁ W₂ hK hX
  have hK' : ∀ (p : I_A → ℝ) (B : ∀ i : Fin k, I_A → I i → ℝ) b,
      cK (fun a => (p a : ℂ)) (fun i a x => (B i a x : ℂ)) b = (signedK p B b : ℂ) := by
    intro p B b; simp [cK, signedK]
  have hX' : ∀ (B : ∀ i : Fin k, I_A → I i → ℝ) (W : (∀ i : Fin k, I i) → ℝ) S a bR,
      cXS (fun i a x => (B i a x : ℂ)) (fun b => (W b : ℂ)) S a bR = (signedXS B W S a bR : ℂ) := by
    intro B W S a bR; simp [cXS, signedXS]
  have hT' : ∀ (p : I_A → ℝ) (B : ∀ i : Fin k, I_A → I i → ℝ) (W : (∀ i : Fin k, I i) → ℝ),
      cT (fun a => (p a : ℂ)) (fun i a x => (B i a x : ℂ)) (fun b => (W b : ℂ)) =
        (signedT p B W : ℂ) := by
    intro p B W; simp [cT, signedT]
  have := h I_A I (fun a => (p₁ a : ℂ)) (fun a => (p₂ a : ℂ))
    (fun i a x => (B₁ i a x : ℂ)) (fun i a x => (B₂ i a x : ℂ))
    (fun b => (W₁ b : ℂ)) (fun b => (W₂ b : ℂ))
    (fun b => by rw [hK', hK', hK b])
    (fun S hS a bR => by rw [hX', hX', hX S hS a bR])
  rw [hT', hT'] at this
  exact_mod_cast this

theorem signedDiamondIdentifiable_iff_complex (hk : 1 ≤ k) {ℱ : Finset (Finset (Fin k))} :
    SignedDiamondIdentifiable k ℱ ↔ SignedDiamondIdentifiableC k ℱ :=
  ⟨signedDiamondIdentifiableC_of_real hk, signedDiamondIdentifiable_of_complex⟩

/-- **Headline no-go (diamonds).** On `diamondGraph k`, `PGIdentifiable` is equivalent to
identifiability of the complex signed diamond tensor problem. In particular a `PGIdentifiable`
diamond never has a complex tensor twin, so no complex-twin argument can refute r.e.
derivability of a `PGIdentifiable` 2-layer diamond target. -/
theorem diamond_PGIdentifiable_iff_complexTensorID (hk : 1 ≤ k) (ℱ : Finset (Finset (Fin k))) :
    PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ ↔
      SignedDiamondIdentifiableC k ℱ :=
  (diamond_PGIdentifiable_iff_signedTensorID hk ℱ).trans (signedDiamondIdentifiable_iff_complex hk)

end ComplexLift

end TCSyntacticGraphSeparation
end Causality
