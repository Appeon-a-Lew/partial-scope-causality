import Causality.R18.FourArmAndLockedPureCompiler
import Causality.R18.RP2TenWireWheelAndGauge
import Causality.R18.CharMultisumAndHyperwireDescent

/-!
# Module #148 — Round 18a: Complete `2³²` Four-Arm Pure `GenInvTNEq`, 10-Wire `ℝP²` Wheel Closure, and Multi-Summand Char-`p` / Hyperwire Descent

Umbrella module re-exporting the three modular Round 18a subfiles:
1. `Causality.R18.FourArmAndLockedPureCompiler`: Pure fixed-leg `GenInvTNEq` completeness across
   ALL `2³² = 4,294,967,296` separate-hub 4-arm `Θ(2,2,2,2)` families (+ arbitrary arm-midpoint
   extensions + owned-district ADMG lift), all 191 locked-hub mixed-only `Θ(2,2,2)` positive menus
   (888 physical suites) + anchored-source extension, and the 6-premise unanchored non-rectangular
   `C₃ ∨ C₄` hub-cut witness (strictly beyond single-copy reachability, inclusion-minimal via
   6 scalar witnesses).
2. `Causality.R18.RP2TenWireWheelAndGauge`: Complete all-field closure of the 10-wire `ℝP²`
   problem (`rp2_tenEdges_entails_allFields`, `rp2_live_edges_ge_eleven`: every separating twin
   over ANY field needs at least 11 nonsingleton live wires) via 5-spoke wheel minimal realization,
   plus local triangular gauge gluing (`localTriangularGauge_entails`, even for noncommuting local
   edge gauges).
3. `Causality.R18.CharMultisumAndHyperwireDescent`: Multi-summand char-`p` → char-`0` lifts
   (one-long-arm modular-to-integer-imbalance lift, independent linear pivot rank-preserving lift,
   prime-root phase lift, constant-weight `p`-group coset lift), fixed-shape exceptional-prime
   quotient characteristic test (`exceptionalPrimes_iff_dvd_char`), and hyperwire trace-dual
   descent to prime fields `𝔽_p` (`hyperwire_traceDual_descent_primeField`).
-/
