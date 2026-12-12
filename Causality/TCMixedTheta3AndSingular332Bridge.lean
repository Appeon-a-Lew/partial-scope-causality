import Causality.R19.MixedThetaWidth3AndFitting
import Causality.R19.Singular332NilpotentBridge
import Causality.R19.K5DisjointUnionKronecker

/-!
# Module #152 — Round 19b: Mixed `Θ(2,2,2)` Exotic Width-3 & Fitting/Hensel Closure, Dimension-Free Singular `Θ(3,3,2)` `D² = 0` Nilpotent Bridge & `eq=10` Cutoff-2 Witnesses, and All-Field `k = 5` Disjoint-Union Kronecker Closure

Umbrella module re-exporting the three modular Round 19b subfiles:
1. `Causality.R19.MixedThetaWidth3AndFitting`:
   - Exact `{-1, 0, +1}` integer width-3 witness (`Z₀ = 3 ≠ -3 = Z₁`, gap `6`) and
     characteristic-free algebraic `d ≥ 3` invertible lower bound on mixed `Θ(2,2,2)` orbit
     `{15, 19, 20, 27, 29, 30}` (`exoticW3_ring_witness`, `exotic_invertible_width_le_two_entails`,
     `exotic_exact_invertible_width_three`).
   - Fitting core reduction `K_core ≅ K_reg`, Kronecker `L_ε`/`L_η^T` vanishing, Jacobian-3 Hensel
     ideal lemma, and all-dimension entailment for `{9, 15, 23, 26, 27, 29}` and
     `{12, 15, 23, 26, 27, 29}` with invertible `(X, Y)` and arbitrary rectangular singular `B`
     (`fittingCore_reduction`, `fittingCore_iso_regular`, `hensel_jacobian3_ideal`,
     `openOrbit1_invertible_XY_entails`, `openOrbit2_invertible_XY_entails`).
2. `Causality.R19.Singular332NilpotentBridge`:
   - Characteristic-free, dimension-free, arbitrary-singular `D² = 0` Nilpotent Bridge Theorem
     (`trace_eq_zero_of_sq_eq_zero`, `nilpotentBridge_theorem_3_1_left`,
     `nilpotentBridge_theorem_3_1_right`, `d2BridgeProvesA_sound`,
     `d2BridgeProvesA_entailsAllDims`, `d2BridgeProvesB_entailsAllDims`).
   - Exact verification of all 12 new `{-1, 0, +1}` width-2 `eq=10` integer witnesses (`gap = ±2`)
     and sharp cutoff-2 lower bound (`all_12_eq10_w2_witnesses_verified`,
     `witness12_not_separated_width_one`, `eq10_sharp_cutoff_ge_two`).
3. `Causality.R19.K5DisjointUnionKronecker`:
   - Setting 1 1-step partition entailment (`setting1_k5_three_residual_entailsR`,
     `setting1_k5_three_residual_entailsK`), Setting 2 zero-subtraction all-field Disjoint-Union
     Kronecker Theorem closing all three residual `k = 5` diamonds
     `0x99aacc86`, `0xa89ae8c6`, `0xe9acca86` across all dimensions and arbitrary rectangular
     singular arms (`disjointUnion_field_allDim`, `k5_all_three_residual_plainTheta5_entailsK`,
     `k5_all_three_residual_plainTheta5_entails_algClosed`), and Setting 3 Universal Marginal-Span
     Inclusion Law (`universal_marginalSpan_inclusion_ring`,
     `splitBox_universal_marginalSpan_inclusion`).
-/
