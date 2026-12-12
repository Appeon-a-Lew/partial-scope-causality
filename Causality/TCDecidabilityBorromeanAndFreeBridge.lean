import Causality.R19.DecidabilityCollapseAndLCS
import Causality.R19.PSL27Dichotomy
import Causality.R19.BorromeanDoubleCoverAndPSL27
import Causality.R19.DoubleStarFreeBridgeCompression

/-!
# Module #153 — Round 19c: Simple-Quotient Factor-Collapse, Two-Pair Scalar Collapse & Mermin–Peres LCS Obstructions, Centerless `PSL(2,7)` / Double-Cover Borromean `Θ(5,5,5)` `1 → 2` Transition, and Double-Star Free-Bridge Compression

Umbrella module re-exporting the four modular Round 19c subfiles:
1. `Causality.R19.DecidabilityCollapseAndLCS`:
   - Profinite Mihailova (`profinite_mihailova_iff_finite_quotient`), Universal Simple-Quotient
     Factor-Collapse for `r ≥ 2` (`universal_simple_quotient_factor_collapse`), Two-Pair-Graph
     Scalar Collapse (`twoPair_oneSided_scalar_collapse_complex`, `twoPair_oneSided_inv_decidable`),
     24-hub Mermin–Peres Pauli-32 LCS completeness witness (`merminPeres_pauli32_completeness_witness`),
     and parallel `C₂` + series `S₄` `[[g,a],b] = 1` LCS soundness obstructions
     (`parallel_c2_lcs_soundness_obstruction`, `s4_series_lcs_soundness_obstruction`).
2. `Causality.R19.PSL27Dichotomy` & `Causality.R19.BorromeanDoubleCoverAndPSL27`:
   - Centerless `A₄`, `S₄`, and `PSL(2,7)` (`|GL₃(𝔽₂)| = 168`, `|PGL₂(7)| = 336`) holomorph
     affine-orbit dichotomies (`centerless_A4_S4_PSL27_affine_orbit_dichotomies`), `SL(2,3)` /
     `SL(2,5)` double-cover central-involution breakdown (`sl23_doubleCover_breaks_dichotomy`,
     `sl25_doubleCover_inner_breaks_dichotomy`), and the complete four-part 5-cut Borromean
     `Θ(5,5,5)` sharp `d = 1 → 2` theorem with `Q₈` witness at shape `(1, 2, 2)` and pullbacks to
     24-cut `SL(2,3)` and 120-cut `SL(2,5)` (`borromean5_all_twoArm_projections_entail`,
     `borromean5_no_dim1_twin`, `borromean5_sharp_d1_to_d2`, `sl23Menu24_sharp_d1_to_d2`,
     `sl25Menu120_sharp_d1_to_d2`, `borromean5_full_four_part_theorem`).
3. `Causality.R19.DoubleStarFreeBridgeCompression`:
   - Connected-Component Scalar-Ratio Theorem at `d_e = 1`
     (`connected_component_scalar_ratio_d1`), Double-Star Bridge-Width-1 Compression Theorem for
     `L₁ = R₁ = ∅` over every `[Field K]` with arbitrary lobes and arbitrary singular tensors
     (`double_star_bridge_width_one_compression`, `double_star_hyperTNEntailsK_iff_noBridgeWidthOneSep`),
     exact 6-step diameter-5 commuting polynomial identity + arbitrary-bridge-width two-triangle
     entailment (`diameter5_path_sixStep_identity`, `diameter5_twoTriangle_entails_allBridgeWidths`),
     and odd-prime `(3, 5)` cyclotomic `Φ₁₅` bridge-width-1 witness
     (`oddPrime35_coupledDumbbell_bridgeWidth_one`).
-/
