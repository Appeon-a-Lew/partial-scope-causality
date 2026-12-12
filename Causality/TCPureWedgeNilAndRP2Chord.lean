import Causality.R19.WedgePureCertData
import Causality.R19.WedgePureGenInvCompiler
import Causality.R19.BooleanSoundnessAndZeroSubTrace
import Causality.R19.RP2ChordWheelEngine
import Causality.R19.RP2ChordWheelAndFourSiteUniv

/-!
# Module #151 — Round 19a: 100% Pure Fixed-Leg `GenInvTNEq` Compilation of All 24,770 Crossing `C₃ ∨ C₄` Menus, Boolean Soundness & Zero-Subtraction `{1}`-Inverse Trace Proof, and `ℝP²` Chord-Bundled Wheel Rigidity / Complete `≤ 4`-Site Universality

Umbrella module re-exporting the modular Round 19a subfiles:
1. `Causality.R19.WedgePureCertData` & `Causality.R19.WedgePureGenInvCompiler`:
   - 100% pure fixed-leg `TCGeneralTNGenInv.GenInvTNEq` compilation over the 7 original edges of
     `C₃ ∨ C₄` for ALL `24,770 / 24,770` entailing crossing menus (out of `32,768` total), with
     zero `ofEq`, zero extra sites/wires, zero `native_decide`, and owned-district ADMG lift
     (`wedge15_pureGenInv_census_counts`, `wedge15_entails_iff_genInvTNEq`,
     `wedge15_entails_allChar`, `owned_eqOnly_of_wedge15_entails`).
2. `Causality.R19.BooleanSoundnessAndZeroSubTrace`:
   - Plemmons Boolean `{1}`-inverse dichotomy (`min(m, n) ≤ 2` vs sharp `3 × 3` `J₃ - I₃`),
     unconditional Boolean soundness of `GenInvTNEq` for `∏ d_l ≤ 8`, fixed-dimension
     zero-subtraction `{1}`-inverse trace proof for `X² = Y X ∧ Y² = X Y → Tr(X) = Tr(Y)` over
     every `[Field K]`, explicit `4 × 4` (depth-1) and `5 × 5` (depth-2) Boolean obstructions,
     and minimal 1-block `C₄` `GenInvTNEq` compilation (`boolSR_genInv_dichotomy`,
     `GenInvTNEq.soundBoolean_prod_le_eight`, `field_squareZeroPair_trace_eq_zeroSub`,
     `squareZeroPair_boolean_obstructions_summary`, `c4_fourPremise_genInvTNEq`).
3. `Causality.R19.RP2ChordWheelEngine` & `Causality.R19.RP2ChordWheelAndFourSiteUniv`:
   - All-field chord-bundled wheel rigidity across all `66` `A₅`-orbit masks of `0x1f7a`, `0x1f7b`,
     and `0x1ffe`, exact `10..15`-wire `A₅`-orbit census `(1, 3, 6, 3, 1, 1)`, spoke-injective
     rigidity on the `0xfdf` orbit (30 masks), and complete `16,384`-menu `≤ 4`-site
     characteristic-independent universality (`rp2_chordBundledWheel_66_masks_rigid`,
     `rp2_orbit_census_10_to_15`, `rp2_fdf_orbit_spokeInjective_entails_allFields`,
     `fourSite_16384_classification`, `fourSite_graph_exactBoundary_universality`,
     `fourSite_six_topologies_universality`).
-/
