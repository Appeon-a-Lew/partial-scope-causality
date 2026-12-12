import Causality.TCDichotomyAndLinearGenInv

/-!
# Module #100 — Collapse of the "Pure" Core onto the Semantic Oracle (`TCPureCoreCollapse`)

Module #97 introduced `PureGenInvTNProof` (`ofEq : GenInvTNEq …` and `ofNilpTrace : GenInvTNTraceEq …`)
as a "syntactic core without the semantic oracle `ofSignedAlg`", and proposed (TODO route 2A-i) to
separate `PureGeneralTNGenInv ⊊ LinearGenInvTN` by a characteristic-2 argument.

This module shows that route is impossible as stated:

* `GenInvTNTraceEq inc Prem` is itself a semantic (universally quantified over all real tensors)
  condition, and it is implied by `HyperTNEntails inc Prem` using `1 × 1` matrices
  (`C_m := [full(T_m)]`, `X_m := 1`, `H_m := C_m`, `r_m := 1`, `Y_m := C_m`).
  Hence `GenInvTNTraceEq ↔ HyperTNEntails ↔ PureGenInvTNProof ↔ GenInvTNProof`
  (`genInvTNTraceEq_iff_hyperTNEntails`, `pureGenInvTNProof_iff_hyperTNEntails`).
* Consequently the derivability relations coincide on every semi-Markovian graph:
  `PureGeneralTNGenInvDerivable ↔ LinearGenInvTNDerivable ↔ GeneralTNGenInvDerivable`
  (`pureGeneralTNGenInvDerivable_iff_general`, `linearGenInvTNDerivable_iff_general`).
* In particular `PureGeneralTNGenInv` is complete on all 2-layer diamonds
  (`PureGeneralTNGenInv_complete_all_diamonds`), so no diamond can separate `Pure` from `Linear`.

Epistemic note: this is a correction of the labelling in Module #97, not a new identifiability
result. The only genuinely syntactic (r.e.) TN fragment among these is `GenInvTNEq` (`ofEq`).
-/

set_option autoImplicit false

open scoped BigOperators Classical Matrix

namespace Causality
namespace TCPureCoreCollapse

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness
open TCFourierObstruction TCGeneralTNGenInv TCDichotomyAndLinearGenInv

section TNLevel

variable {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]

/-- A `1 × 1` real matrix. -/
def unitMat (c : ℝ) : Matrix Unit Unit ℝ := Matrix.of fun _ _ => c

theorem unitMat_trace (c : ℝ) : (unitMat c).trace = c := by
  unfold Matrix.trace
  rw [Fintype.sum_unique]
  rfl

/-- The nilpotent-trace axiom is implied by plain semantic entailment (`1 × 1` matrices). -/
theorem hyperTNEntails_to_genInvTNTraceEq {inc : E → Finset L}
    {Prem : Finset (Finset E × Finset L)} (h : HyperTNEntails inc Prem) :
    GenInvTNTraceEq inc Prem := by
  intro Dom _ _ T₁ T₂ hPrem
  have hEq : evalFullTN inc T₁ ∅ = evalFullTN inc T₂ ∅ := h Dom T₁ T₂ hPrem
  refine ⟨Unit, Unit, inferInstance, inferInstance, inferInstance, inferInstance,
    unitMat (evalFullTN inc T₁ ∅ emptyLegAssign),
    unitMat (evalFullTN inc T₂ ∅ emptyLegAssign), 1, 1,
    (unitMat_trace _).symm, (unitMat_trace _).symm, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_one, Matrix.mul_one, hEq]
  · exact ⟨unitMat (evalFullTN inc T₁ ∅ emptyLegAssign), by
      rw [Matrix.mul_one, Matrix.one_mul]⟩
  · exact ⟨unitMat (evalFullTN inc T₂ ∅ emptyLegAssign), by
      rw [Matrix.mul_one, Matrix.one_mul]⟩
  · exact ⟨1, unitMat (evalFullTN inc T₁ ∅ emptyLegAssign), le_rfl, by
      rw [pow_one, Matrix.one_mul]⟩
  · exact ⟨1, unitMat (evalFullTN inc T₂ ∅ emptyLegAssign), le_rfl, by
      rw [pow_one, Matrix.one_mul]⟩

theorem genInvTNTraceEq_iff_hyperTNEntails {inc : E → Finset L}
    {Prem : Finset (Finset E × Finset L)} :
    GenInvTNTraceEq inc Prem ↔ HyperTNEntails inc Prem :=
  ⟨GenInvTNTraceEq.sound, hyperTNEntails_to_genInvTNTraceEq⟩

theorem pureGenInvTNProof_iff_hyperTNEntails {inc : E → Finset L}
    {Prem : Finset (Finset E × Finset L)} :
    PureGenInvTNProof inc Prem ↔ HyperTNEntails inc Prem :=
  ⟨fun h => h.toGenInvTNProof.sound,
   fun h => .ofNilpTrace (hyperTNEntails_to_genInvTNTraceEq h)⟩

theorem genInvTNProof_to_pureGenInvTNProof {inc : E → Finset L}
    {Prem : Finset (Finset E × Finset L)} (h : GenInvTNProof inc Prem) :
    PureGenInvTNProof inc Prem :=
  .ofNilpTrace (hyperTNEntails_to_genInvTNTraceEq h.sound)

theorem pureGenInvTNProof_iff_genInvTNProof {inc : E → Finset L}
    {Prem : Finset (Finset E × Finset L)} :
    PureGenInvTNProof inc Prem ↔ GenInvTNProof inc Prem :=
  ⟨PureGenInvTNProof.toGenInvTNProof, genInvTNProof_to_pureGenInvTNProof⟩

end TNLevel

section GraphLevel

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- Every `GeneralTNGenInv` derivation is already a `PureGeneralTNGenInv` derivation. -/
theorem generalTNGenInvDerivable_toPure {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V}
    (h : GeneralTNGenInvDerivable G 𝒟 X P) : PureGeneralTNGenInvDerivable G 𝒟 X P := by
  induction h with
  | input hp hd => exact .input hp hd
  | empty P => exact .empty P
  | canon_down hXP _ ih => exact .canon_down hXP ih
  | canon_up hXP _ ih => exact .canon_up hXP ih
  | r1 hXP hX'X _ ih => exact .r1 hXP hX'X ih
  | r2 C hXP hanc _ ih => exact .r2 C hXP hanc ih
  | r4 hd hl h12 h21 _ _ ih1 ih2 => exact .r4 hd hl h12 h21 ih1 ih2
  | r3 h1 h2 h3 l1 l2 l3 _ _ _ ih1 ih2 ih3 => exact .r3 h1 h2 h3 l1 l2 l3 ih1 ih2 ih3
  | hg X 𝒥 hP _ hr ih => exact .hg X 𝒥 hP ih hr
  | tnHyperGenInv F I inc Prem hX hFp hFd hFl hIp hId hLc hdep hPI _ hProof ih =>
    exact .tnPure F I inc Prem hX hFp hFd hFl hIp hId hLc hdep hPI ih
      (genInvTNProof_to_pureGenInvTNProof hProof)

theorem pureGeneralTNGenInvDerivable_iff_general {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V} :
    PureGeneralTNGenInvDerivable G 𝒟 X P ↔ GeneralTNGenInvDerivable G 𝒟 X P :=
  ⟨fun h => h.toLinearGenInvTN.toGeneralTNGenInv, generalTNGenInvDerivable_toPure⟩

theorem linearGenInvTNDerivable_iff_general {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V} :
    LinearGenInvTNDerivable G 𝒟 X P ↔ GeneralTNGenInvDerivable G 𝒟 X P :=
  ⟨fun h => h.toGeneralTNGenInv, fun h => (generalTNGenInvDerivable_toPure h).toLinearGenInvTN⟩

/-- **No `Pure ⊊ Linear` separation exists** (TODO route 2A-i is impossible as stated). -/
theorem pureGeneralTNGenInvDerivable_iff_linear {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V} :
    PureGeneralTNGenInvDerivable G 𝒟 X P ↔ LinearGenInvTNDerivable G 𝒟 X P :=
  pureGeneralTNGenInvDerivable_iff_general.trans linearGenInvTNDerivable_iff_general.symm

end GraphLevel

/-- `PureGeneralTNGenInv` is complete on every 2-layer diamond, because it coincides with
`GeneralTNGenInv` (whose completeness is `GeneralTNGenInv_complete_all_diamonds`). -/
theorem PureGeneralTNGenInv_complete_all_diamonds (k : ℕ) (hk : 1 ≤ k)
    (ℱ : Finset (Finset (Fin k))) :
    PureGeneralTNGenInvDerivable (diamondGraph k) (diamondPremises k ℱ) {vE k}
        (Finset.univ \ ∅) ↔
      PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ :=
  pureGeneralTNGenInvDerivable_iff_general.trans (GeneralTNGenInv_complete_all_diamonds k hk ℱ)

end TCPureCoreCollapse
end Causality
