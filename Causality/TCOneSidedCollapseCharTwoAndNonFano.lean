import Causality.R21.OneSidedThreeArmCollapseAndSpectralGap
import Causality.R21.CharTwoFrobeniusAndNonFano

/-!
# Module #155 — Round 21b/21c: Universal One-Sided 3-Arm $\Theta$ Scalar Collapse, 3-Arm Character Splitting, Unconditional No-Width-3 Spectral Gap, First Genuine Char-2 vs. Char-$\ne 2$ Connected Separator, and All-Field Non-Fano $F_7^-$ Rigidity

Umbrella module re-exporting the two modular Round 21b/21c subfiles:
1. `Causality.R21.OneSidedThreeArmCollapseAndSpectralGap`:
   - Universal one-sided (`V = {1}`) separate-hub 3-arm $\Theta$ complex scalar collapse with
     ZERO connectivity hypotheses across arbitrary finite or infinite groups
     (`universal_oneSided_threeArm_scalar_collapse_complex`, `universal_oneSided_inv_decidable`),
     3-arm character splitting (`threeArm_subgroup_char_splits_complex`), 4-arm abelian-4th-arm
     collapse (`fourArm_abelian_fourth_collapse_complex`), sharp `C₄³` `ℝ`-vs-`ℂ` contrast
     (`c4CubedProblem_R_vs_C_contrast`), and the Unconditional No-Width-3 Spectral Gap Theorem
     (`no_width3_spectral_gap_complex`, sharp `d = 4` witness `P1_sharp_d4_witness_complex`).
2. `Causality.R21.CharTwoFrobeniusAndNonFano`:
   - Characteristic-$p$ Frobenius Trace Bridge (`frobenius_trace_eq_of_pow_p_eq`), FIRST genuine
     characteristic-2 vs. characteristic-$\ne 2$ connected exact-boundary separator `(1025, 44068)`
     on $\Theta(3,3,2)$ (`theta332_1025_44068_entails_char2`,
     `theta332_1025_44068_not_entails_charNe2`, `char2_vs_charZero_connected_separator`), and
     unconditional all-field rigidity of Non-Fano $F_7^- \cup \{0123\}$ via 4-wire / 2-hyperedge
     2-copy square-zero nilpotent bridge (`nonFano_0123_entails_allFields`,
     `nonFano_0123_entails_allFields_subgraph`, `nonFano_0123_hyp_entails_allFields`, plus
     negative control `nonFano_without_0123_not_entails`).
-/
