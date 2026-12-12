import Causality.R18.MixedScopeWidthJumps
import Causality.R18.ThreeArmProperProjAndLattice
import Causality.R18.CoupledDumbbellAndSingular332Diff

/-!
# Module #150 — Round 18c: Sharp Mixed-Scope Width Jumps (`2→4`, `4→8`), Three-Arm Proper-Projection Collapse & Pairwise-Connected Lattice Decidability, Coupled Dumbbells (`2^{m-1}`), and Singular `Θ(3,3,2)` Cutoff `2` / Rank-Difference Compression

Umbrella module re-exporting the three modular Round 18c subfiles:
1. `Causality.R18.MixedScopeWidthJumps`:
   Sharp mixed-scope width jumps `2 → 4` on `Θ(10,10,10)` and `4 → 8` on `Θ(17,17,17)` over
   both `ℝ` and `ℂ` (`theta10_mixed_sharp_jump_2_to_4`, `theta17_mixed_sharp_jump_4_to_8`),
   proved via spectral multiplicity balance over arbitrary `[CharZero K]` with arbitrary
   rectangular/singular third interior arm.
2. `Causality.R18.ThreeArmProperProjAndLattice`:
   Proper-projection width-2 collapse over `ℂ` for `SL(2,3)` and non-tetrahedral `A₅`
   (`sl23_properProj_width_two_complex`, `a5_properNontetrahedral_width_two_complex`), and
   pairwise-connected three-arm invertible integral lattice decidability
   (`threeArm_pairwiseConnected_inv_iff_intLattice`).
3. `Causality.R18.CoupledDumbbellAndSingular332Diff`:
   Growing two-sided-open coupled dumbbells forcing cycle-edge width `≥ 2^{m-1}` attained at
   bridge width `1` (`coupledDumbbell_cycleEdge_ge_two_pow`, `coupledDumbbell_attained_bridgeWidth_one`),
   fixed-vs-free surrounding two-triangle bridge rank distinction, singular `Θ(3,3,2)`
   observed-singleton and paired-cut sharp cutoff `2`, and singular `Θ(3,3,2)` rank-difference
   `max(1, 12r)` compression (`singular332_rankDiff_compress`).
-/
