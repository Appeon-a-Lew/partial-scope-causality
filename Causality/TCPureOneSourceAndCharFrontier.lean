import Causality.R17.OneSourcePureCompiler
import Causality.R17.DoubledPathWedge
import Causality.R17.CharTransferAndRP2

/-!
# Module #145 — Round 17a: One-Source Pure Compilation, Doubled-Path Wedges, and the Characteristic-p Frontier

Umbrella module re-exporting the three modular Round 17a subfiles:
1. `Causality.R17.OneSourcePureCompiler`: Pure fixed-leg `GenInvTNEq` compilation for all
   one-source `m`-arm separate-hub theta suites (with sharp single-copy cut-graph characterization
   and explicit `m ≤ 3` vs `m = 4` connectivity transition).
2. `Causality.R17.DoubledPathWedge`: Doubled-path anchored wedge compiler for `figure8Inc m n`,
   compiling the interleaved `C₄ ∨ C₄` witness (strictly beyond single-copy physical-flip
   reachability) and all its positive-length subdivisions into pure fixed-leg `GenInvTNEq`.
3. `Causality.R17.CharTransferAndRP2`: Single-summand `char p → ℂ` transfer theorem,
   unambiguous finite-field lifting, degree-2 scalar-syndrome obstruction, quadratic syndrome
   vanishing on `K₆`, and the 10-edge `ℝP²` face-premise minimal-support barrier.
-/
