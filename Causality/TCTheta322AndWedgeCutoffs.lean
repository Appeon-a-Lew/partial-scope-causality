import Causality.R18.Theta322BorderData
import Causality.R18.Theta322Semantics
import Causality.R18.Theta322WordsAndWitnesses
import Causality.R18.Theta322UnanchoredCutoff
import Causality.R18.WedgeCensusData
import Causality.R18.WedgeCensusAndMixedTheta
import Causality.R18.OneLongArmTwoSidedAndGenFun

/-!
# Module #149 — Round 18b: Unanchored Separate-Hub `Θ(3,2,2)` Sharp Cutoff `2`, Crossing `C₃ ∨ C₄` & Mixed `Θ(2,2,2)` Censuses, and One-Long-Arm Two-Sided Compression / Generating-Function Realization

Umbrella module re-exporting the modular Round 18b subfiles:
1. `Causality.R18.Theta322BorderData`, `Causality.R18.Theta322Semantics`,
   `Causality.R18.Theta322WordsAndWitnesses`, `Causality.R18.Theta322UnanchoredCutoff`:
   Unanchored separate-hub `Θ(3,2,2)` sharp uniform cutoff `2` over `ℝ` & `ℂ` across all
   rectangular and singular maps (complete `2¹² × 2¹² × 2` border census, rational Hankel
   witnesses including sharp `(1, 713)` with targets `4` vs `2`, and observed-singleton
   reductions).
2. `Causality.R18.WedgeCensusData`, `Causality.R18.WedgeCensusAndMixedTheta`:
   Complete 15-scope crossing `C₃ ∨ C₄` census (`32,768` menus: `24,770` entail, `7,986` dim `1`,
   `12` dim `2` over both `ℝ` & `ℂ`), 9-scope unanchored `C₃ ∨ C₄` census (`93` dim `2`),
   mixed `Θ(2,2,2)` with any observed midpoint sharp rational cutoff `2`, explicit width-4
   fourth-root witness on `15,19,20,27,29,30`, and pairwise-intersecting tag sum realization.
3. `Causality.R18.OneLongArmTwoSidedAndGenFun`:
   Cutwise two-sided Hankel long-arm compression preserving interior observations, short-pencil
   signed-count equivalence, rational generating-function least-monomial witness extraction, and
   the honest conditional decidability bridge (`oneLong_decidable_of_revPetriDecidable`).
-/
