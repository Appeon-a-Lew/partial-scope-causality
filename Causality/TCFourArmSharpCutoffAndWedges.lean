import Causality.R17.FourArmWordsAndWitnesses
import Causality.R17.FourArmBorderData
import Causality.R17.FourArmBorderCert
import Causality.R17.MixedThetaAndSwallowableWedge
import Causality.R17.LongArmCompression

/-!
# Module #146 — Round 17b: Sharp 4-Arm Cutoff, Locked-Hub/Wedge Transitions, and Long-Arm Compression

Umbrella module re-exporting the modular Round 17b subfiles:
1. `Causality.R17.FourArmWordsAndWitnesses`: 4-arm word-path / flip-path soundness, atomic and
   cyclic witness soundness over `ℝ` and `ℂ`, and sharp dim-1 non-separation witnesses.
2. `Causality.R17.FourArmBorderData` & `Causality.R17.FourArmBorderCert`: Pure Lean-kernel
   `by decide` verification (zero `native_decide`) of all 840 minimal entailing orbits, all 51
   maximal separating orbits, and the 14,391-node orbit-splitting cover tree spanning all
   `2^32 = 4,294,967,296` 4-arm separate-hub families plus arbitrary arm-midpoint extensions,
   establishing sharp uniform cutoff 2 over both `ℝ` and `ℂ`.
3. `Causality.R17.MixedThetaAndSwallowableWedge`: Locked-hub mixed-only `Θ(2,2,2)` sharp cutoff 1
   (all 256 menus classified, anchored-source extension, non-parity `1 ≠ 4` witness),
   swallowable-subdivision coarsening on `C₃ ∨ C₄`, and the sharp non-rectangular 6-premise
   `C₃ ∨ C₄` witness (`2 ≠ 8` at dim 2, no dim-1 separation).
4. `Causality.R17.LongArmCompression`: Conditional long-arm compression (`≤ 4 D²` no-interior,
   `≤ 2^k D²` with interior), layered word-module realization (`layeredWord_unbalanced_separates`),
   reversible-Petri counter lifting, and computable cutoff from one-long-arm decidability.
-/
