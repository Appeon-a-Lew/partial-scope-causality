import Causality.R21.SlofstraLCSAndThreeCycle
import Causality.R21.ThreeCycleSoundnessAndCompleteness
import Causality.R21.Goal2BPGCodeReduction

/-!
# Module #154 — LANDMARK GOAL 2B CLOSURE: $\Pi_1^0$-Completeness (Undecidability) of All-Finite-Domain Partial-Scope Tensor-Network Entailment (`HyperTNEntails`) and Causal Identifiability (`PGIdentifiable`) on Planar Unicyclic Treewidth-2 Graphs

Umbrella module re-exporting the three modular Round 21a subfiles:
1. `Causality.R21.SlofstraLCSAndThreeCycle`:
   - `BinaryLCS`, `BinaryLCS.SolutionGroup` (`PresentedGroup`), `LCSRep`, `SlofstraFiniteDimTrivialK`,
     `slofstra_real_iff_complex` (`ℝ ↔ ℂ` realification), and the simple planar unicyclic 2-ary
     3-cycle Boolean-cube graph `threeCycleInc L` (`3 + 6(n-1)` sites/wires, every wire degree 2)
     with connected tree premises `threeCyclePrem L` and `threeCyclePrem_wellFormed`.
2. `Causality.R21.ThreeCycleSoundnessAndCompleteness`:
   - **Theorem 1.1(1) (`threeCycle_soundness`):** Unconditional soundness over EVERY `[Field K]`
     (arbitrary characteristic, arbitrary finite dimensions, arbitrary singular rectangular tensors)
     via the 6-line 3-Cycle Endomorphism Algebra (`Φ_a Φ_b = (A_a B_b) C_E ℰ`) + Fitting's Lemma.
   - **Theorem 1.1(2) (`threeCycle_completeness`):** Completeness over EVERY `[Field K] [CharZero K]`
     via the collision-free 6-weight-class sparse hub table and idempotent trace separation
     (`trace_ne_dim_of_invol_ne_one`).
   - Exact equivalences `threeCycle_hyperTNEntailsK_iff`, `threeCycle_hyperTNEntails_real_iff`,
     `threeCycle_hyperTNEntails_iff_complex`, `threeCycle_ownedPG_iff_slofstra`,
     `threeCycle_ownedPG_iff_slofstra_complex`, and 3-cycle sharpness (`twoHub_singular_bypass`,
     `externalM_nilpotent_bypass`).
3. `Causality.R21.Goal2BPGCodeReduction`:
   - Effective `Primcodable` `BinaryLCSCode`, purely primitive-recursive compiler
     `slofstraToPGCode : BinaryLCSCode → PGCode` (`slofstraToPGCode_primrec`,
     `slofstraToPGCode_computable`), exact `InstIso` transport (`slofstra_iff_pgIdentifiableCode`,
     `slofstra_manyOneReducible_pgIdentifiableCode`), and the three flagship Goal 2B corollaries:
     - `goal2B_of_slofstra : ¬ ComputablePred SlofstraFiniteDimTrivial → TCUndecidabilityReduction.Goal2B`
     - `godel_incompleteness_of_slofstra` (no sound r.e. proof system is complete — settling
       pure syntactic incompleteness `EqGeneralTNGenInvIdentifies ⊊ PGIdentifiable` as a corollary!)
     - `no_computable_cutoff_of_slofstra` & `no_computable_upper_bound_cutoff_of_slofstra`.
-/
