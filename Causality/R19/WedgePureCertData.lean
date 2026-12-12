import Causality.R18.WedgeCensusData

/-!
# Round 19a, Part 1 Data & Reflective Checker (`Causality.R19.WedgePureCertData`)

Pure computable fixed-leg 3-partition certificate tables and standalone `Bool` AST checker
(zero Mathlib imports, zero `native_decide`) for `Causality.R19.WedgePureGenInvCompiler`:
- `Part3Op`, `WedgePureSeg`, `Part3State`: fixed-leg 3-partition proof AST over the 7 original
  edge labels `{0..6}` of `C₃ ∨ C₄`.
- `w6CanMoveTo1`, `w6CanMoveTo2`, `w6CanFlipIn`, `w6StepPart3Op`, `w6RunPart3Ops`,
  `w15StepPureSeg`, `w15CheckPureSegs`: computable zero-trust side-condition checker.
- `w15PureInvCerts`: `10` minimal observed-block inner-inverse orbit representatives (`4316`..`28678`).
- `w15PureChainCerts`: `2` hybrid mixed-color inner-inverse chain orbit representatives (`1244`, `20780`).
- Kernel `by decide` verifications `w15PureInvCerts_valid` and `w15PureChainCerts_valid`.

Together with the `71` minimal direct-flip orbit representatives (`w15FlipCerts`) and
the `8`-chunk cube-splitting coverage streams (`w15CoverChunk0..7`) from
`Causality.R18.WedgeCensusData`, these compile all `24,770 / 24,770` entailing crossing
`C₃ ∨ C₄` menus literally into `TCGeneralTNGenInv.GenInvTNEq` over the 7 original edges.
-/

set_option autoImplicit false

namespace Causality
namespace R19
namespace WedgePureCertData

open Causality.R18.WedgeCensusData

/-- One no-duplicate-site 3-partition operation inside a single fixed-leg `genInvContr` block. -/
inductive Part3Op where
  | moveTo1 (u : Nat)
  | moveFrom1 (u : Nat)
  | moveTo2 (u : Nat)
  | moveFrom2 (u : Nat)
  | flip0 (mv : Nat)
  | flip1 (mv : Nat)
  | flip2 (mv : Nat)
  deriving DecidableEq, Repr

/-- One top-level segment of a pure fixed-leg `GenInvTNEq` derivation on `C₃ ∨ C₄`. -/
inductive WedgePureSeg where
  | directFlip (mv : Nat)
  | expand3Part (blk side : Nat) (flipBody : Bool) (ops : List Part3Op)
  deriving DecidableEq, Repr

/-- `10` minimal observed-block inner-inverse orbit representatives in pure 3-partition form
(exact order matching `WedgeCensusData.w15InvCerts` and `w15PosMaskTree` indices `71..80`). -/
def w15PureInvCerts : List (Nat × List WedgePureSeg) := [
  (4316, [.expand3Part 51 14 true [.flip1 51, .moveFrom2 35, .flip0 43, .moveTo2 32, .moveFrom1 16, .flip0 27, .flip0 29, .moveTo2 5, .flip2 37, .moveTo2 2, .flip2 51, .moveFrom2 3, .flip0 27, .moveFrom2 4, .flip0 31, .moveTo1 16, .moveTo2 3]]),
  (4408, [.expand3Part 31 32 true [.moveFrom1 11, .flip0 43, .flip2 31, .moveTo1 8, .moveFrom2 16, .flip0 51, .moveFrom1 4, .flip0 53, .moveTo1 5, .flip1 13, .moveTo1 2, .flip1 31, .moveTo2 16]]),
  (5336, [.expand3Part 31 32 true [.flip1 31, .flip1 29, .moveFrom1 5, .flip0 37, .flip2 31, .moveFrom1 2, .moveFrom2 16, .flip0 51, .moveTo2 16, .moveFrom1 8, .flip0 43, .flip0 15, .flip2 15, .moveTo1 15, .flip1 31, .flip2 31]]),
  (12504, [.expand3Part 51 14 true [.flip1 51, .moveTo2 4, .flip2 55, .flip2 51, .moveFrom2 35, .flip0 43, .moveTo2 32, .moveFrom1 16, .moveFrom2 4, .flip0 31, .flip0 29, .moveTo2 5, .flip2 37, .moveTo2 2, .flip2 55, .moveTo1 16, .moveFrom2 4]]),
  (16604, [.expand3Part 51 14 true [.flip1 51, .moveFrom2 35, .flip0 43, .moveTo2 32, .moveFrom1 16, .flip0 27, .flip0 29, .moveTo2 5, .flip2 37, .moveTo2 2, .flip2 51, .moveTo1 16, .moveFrom2 35, .flip0 43, .moveFrom2 4, .flip0 47, .moveTo2 35]]),
  (17612, [.expand3Part 51 14 true [.flip1 51, .moveFrom2 3, .flip0 15, .moveFrom1 16, .flip0 27, .moveTo2 3, .flip2 51, .moveTo2 4, .flip2 37, .moveFrom2 5, .flip0 29, .moveFrom2 2, .flip0 15, .moveTo1 16, .moveFrom2 32, .flip0 47, .moveTo2 35]]),
  (20585, [.expand3Part 51 14 true [.flip1 51, .moveFrom2 35, .flip0 47, .moveTo2 32, .moveFrom1 16, .flip0 31, .flip0 13, .moveTo2 5, .flip2 37, .moveTo2 2, .flip2 51, .moveFrom2 3, .flip0 11, .moveFrom2 4, .flip0 31, .moveTo1 16, .moveTo2 3]]),
  (20684, [.expand3Part 51 14 true [.flip1 51, .moveFrom2 35, .flip0 47, .moveTo2 32, .moveFrom1 16, .flip0 31, .flip0 29, .moveTo2 5, .flip2 37, .moveTo2 2, .flip2 51, .moveFrom2 3, .flip0 27, .moveFrom2 4, .flip0 31, .moveTo1 16, .moveTo2 3]]),
  (20696, [.expand3Part 51 14 true [.flip1 51, .moveFrom2 35, .flip0 47, .moveTo2 32, .moveFrom1 16, .flip0 31, .flip0 29, .moveTo2 5, .flip2 37, .moveTo2 2, .flip2 51, .moveTo1 16, .moveFrom2 35, .flip0 43, .moveFrom2 4, .flip0 47, .moveTo2 35]]),
  (28678, [.expand3Part 55 8 true [.flip1 55, .moveFrom2 39, .flip0 47, .moveTo2 32, .moveFrom1 16, .flip0 31, .flip0 27, .moveTo2 3, .flip2 35, .moveTo2 4, .flip2 55, .moveTo1 16]])
]

/-- `2` hybrid mixed-color inner-inverse chain orbit representatives in pure 3-partition form
(exact order matching `WedgeCensusData.w15ChainCerts` and `w15PosMaskTree` indices `81..82`). -/
def w15PureChainCerts : List (Nat × List WedgePureSeg) := [
  (1244, [
    .directFlip 51,
    .expand3Part 16 16 false [.moveTo1 35, .flip1 51, .moveFrom1 3, .flip0 15, .moveFrom1 32, .moveTo2 13, .flip2 29, .flip2 29, .moveTo2 2, .flip2 15, .moveFrom2 11, .flip0 43, .moveTo2 11, .flip2 27, .flip2 29, .moveFrom2 5, .flip0 37, .moveFrom2 10, .moveTo1 35, .flip1 51, .moveFrom1 35, .flip0 43],
    .directFlip 15,
    .directFlip 29,
    .expand3Part 16 16 false [.moveTo2 13, .flip2 29, .moveTo2 2, .flip2 15, .moveFrom2 11, .flip0 43, .moveTo2 11, .flip2 27, .flip2 29, .moveFrom2 5, .flip0 37, .moveFrom2 10, .moveTo1 35, .flip1 51, .moveFrom1 35, .flip0 43, .flip0 15, .moveTo2 11, .flip2 27, .moveFrom2 11, .flip0 43, .moveTo1 35, .flip1 51, .moveFrom1 35],
    .directFlip 51
  ]),
  (20780, [
    .directFlip 47,
    .expand3Part 53 11 false [.moveFrom2 37, .flip0 47, .moveTo2 32, .moveFrom1 16, .flip0 31, .flip0 13, .moveTo2 5, .flip2 53, .moveTo2 2, .flip2 51, .moveTo1 16, .flip1 53, .moveFrom1 16, .moveFrom2 3, .flip0 27, .moveFrom2 4, .flip0 31, .moveTo1 16, .flip1 53, .moveFrom2 32, .flip0 47, .moveTo2 32, .moveFrom1 16, .flip0 31, .flip0 13, .moveTo1 16, .moveTo2 5],
    .directFlip 13,
    .directFlip 31
  ])
]

/-! ### Standalone Computable Fixed-Leg 3-Partition Checker on `C₃ ∨ C₄` -/

/-- Endpoint tables for the 7 original edges of `C₃ ∨ C₄` (`0=hx, 1=xy, 2=yh, 3=hu, 4=uw, 5=wv, 6=vh`). -/
def w6Ep1D (e : Nat) : Nat :=
  match e with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 3 | 5 => 4 | _ => 5

def w6Ep2D (e : Nat) : Nat :=
  match e with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3 | 4 => 4 | 5 => 5 | _ => 0

/-- 7-bit incident-edge mask of vertex `v < 6` in `w6Inc`. -/
def w6IncMask (v : Nat) : Nat :=
  match v with
  | 0 => 77
  | 1 => 3
  | 2 => 6
  | 3 => 24
  | 4 => 48
  | 5 => 96
  | _ => 0

/-- 7-bit mask of `(maskToFinset6 a).biUnion w6Inc`. -/
def w6BiUnionMask (a : Nat) : Nat :=
  (List.finRange 6).foldl (fun acc v => if a.testBit v.val then acc ||| w6IncMask v.val else acc) 0

/-- 7-bit mask of `boundaryLegs w6Inc (maskToFinset6 a)`. -/
def w6BdryMask (a : Nat) : Nat :=
  (List.finRange 7).foldl
    (fun acc e => if a.testBit (w6Ep1D e.val) != a.testBit (w6Ep2D e.val) then acc ||| (1 <<< e.val) else acc) 0

/-- Membership test of 6-bit vertex mask `mv` in 15-bit crossing menu `menu`. -/
def w15HasMaskD (menu mv : Nat) : Bool :=
  (List.finRange 15).any (fun j => menu.testBit j.val && (w15ScopeMask j.val == mv))

def sub6 (a b : Nat) : Bool := (a &&& b) == a
def disj6 (a b : Nat) : Bool := (a &&& b) == 0
def sdiff6 (a b : Nat) : Nat := a &&& (63 ^^^ b)

def sub7 (a b : Nat) : Bool := (a &&& b) == a
def disj7 (a b : Nat) : Bool := (a &&& b) == 0
def sdiff7 (a b : Nat) : Nat := a &&& (127 ^^^ b)

/-- Bitmask side-condition check for moving `u` from `a0` into `a1`. -/
def w6CanMoveTo1 (cMask a0 a1 s1 s2 u : Nat) : Bool :=
  decide (u < 64) && sub6 u a0 && disj6 u a1 &&
  let a0' := sdiff6 a0 u
  let a1' := a1 ||| u
  let ou := w6BdryMask u
  let s1' := s1 ^^^ ou
  let bu := w6BiUnionMask u
  let ba0' := w6BiUnionMask a0'
  let ba1 := w6BiUnionMask a1
  let ba1' := w6BiUnionMask a1'
  let o0 := s1 ||| s2
  let o0' := s1' ||| s2
  let o1 := s1 ||| cMask
  let o1' := s1' ||| cMask
  disj7 s1' cMask && disj7 s1' s2 &&
  sub7 o0' ba0' && sub7 o1' ba1' && sub7 ou bu &&
  disj7 (sdiff7 ba0' o0') bu && disj7 (sdiff7 bu ou) ba0' &&
  disj7 (sdiff7 ba0' o0') o0 && disj7 (sdiff7 bu ou) o0 &&
  disj7 ou cMask && disj7 ou s2 && sub7 s1' (ou ||| s1) &&
  disj7 (sdiff7 bu ou) ba1 && disj7 (sdiff7 ba1 o1) bu &&
  disj7 (sdiff7 bu ou) o1' && disj7 (sdiff7 ba1 o1) o1'

/-- Bitmask side-condition check for moving `u` from `a0` into `a2`. -/
def w6CanMoveTo2 (rMask a0 a2 s1 s2 u : Nat) : Bool :=
  decide (u < 64) && sub6 u a0 && disj6 a2 u &&
  let a0' := sdiff6 a0 u
  let a2' := a2 ||| u
  let ou := w6BdryMask u
  let s2' := s2 ^^^ ou
  let bu := w6BiUnionMask u
  let ba0' := w6BiUnionMask a0'
  let ba2 := w6BiUnionMask a2
  let ba2' := w6BiUnionMask a2'
  let o0 := s1 ||| s2
  let o0' := s1 ||| s2'
  let o2 := rMask ||| s2
  let o2' := rMask ||| s2'
  disj7 rMask s2' && disj7 s1 s2' &&
  sub7 o0' ba0' && sub7 o2' ba2' && sub7 ou bu &&
  disj7 (sdiff7 ba0' o0') bu && disj7 (sdiff7 bu ou) ba0' &&
  disj7 (sdiff7 ba0' o0') o0 && disj7 (sdiff7 bu ou) o0 &&
  disj7 rMask ou && disj7 s1 ou && sub7 s2' (s2 ||| ou) &&
  disj7 (sdiff7 ba2 o2) bu && disj7 (sdiff7 bu ou) ba2 &&
  disj7 (sdiff7 ba2 o2) o2' && disj7 (sdiff7 bu ou) o2'

/-- Bitmask side-condition check for flipping monochromatic premise `mv ⊆ ak` with open legs `ok`. -/
def w6CanFlipIn (menu ak ok ck mv : Nat) : Bool :=
  decide (mv < 64) && w15HasMaskD menu mv && sub6 mv ak &&
  (((ck &&& mv) == 0) || ((ck &&& mv) == mv)) &&
  let bmv := w6BiUnionMask mv
  let omv := w6BdryMask mv
  let intmv := sdiff7 bmv omv
  sub7 omv bmv && disj7 (w6BiUnionMask (sdiff6 ak mv)) intmv && disj7 ok intmv

/-- Computable state for a 3-partition execution `(a0, a1, a2, s1, s2, c0, c1, c2)`. -/
structure Part3State where
  a0 : Nat
  a1 : Nat
  a2 : Nat
  s1 : Nat
  s2 : Nat
  c0 : Nat
  c1 : Nat
  c2 : Nat
  deriving DecidableEq

/-- Execute a single `Part3Op` on `Part3State`. -/
def w6StepPart3Op (menu rMask cMask : Nat) (st : Part3State) : Part3Op → Option Part3State
  | .moveTo1 u =>
    if w6CanMoveTo1 cMask st.a0 st.a1 st.s1 st.s2 u then
      some { st with
        a0 := sdiff6 st.a0 u
        a1 := st.a1 ||| u
        s1 := st.s1 ^^^ w6BdryMask u
        c1 := sdiff6 st.c1 u ||| (st.c0 &&& u) }
    else none
  | .moveFrom1 u =>
    let a0' := st.a0 ||| u
    let a1' := sdiff6 st.a1 u
    let s1' := st.s1 ^^^ w6BdryMask u
    if decide (u < 64) && sub6 u st.a1 && disj6 u st.a0 &&
       disj7 s1' cMask && disj7 s1' st.s2 &&
       sub7 (s1' ||| st.s2) (w6BiUnionMask a0') &&
       sub7 (s1' ||| cMask) (w6BiUnionMask a1') &&
       w6CanMoveTo1 cMask a0' a1' s1' st.s2 u then
      some { st with
        a0 := a0'
        a1 := a1'
        s1 := s1'
        c0 := sdiff6 st.c0 u ||| (st.c1 &&& u) }
    else none
  | .moveTo2 u =>
    if w6CanMoveTo2 rMask st.a0 st.a2 st.s1 st.s2 u then
      some { st with
        a0 := sdiff6 st.a0 u
        a2 := st.a2 ||| u
        s2 := st.s2 ^^^ w6BdryMask u
        c2 := sdiff6 st.c2 u ||| (st.c0 &&& u) }
    else none
  | .moveFrom2 u =>
    let a0' := st.a0 ||| u
    let a2' := sdiff6 st.a2 u
    let s2' := st.s2 ^^^ w6BdryMask u
    if decide (u < 64) && sub6 u st.a2 && disj6 u st.a0 &&
       disj7 rMask s2' && disj7 st.s1 s2' &&
       sub7 (st.s1 ||| s2') (w6BiUnionMask a0') &&
       sub7 (rMask ||| s2') (w6BiUnionMask a2') &&
       w6CanMoveTo2 rMask a0' a2' st.s1 s2' u then
      some { st with
        a0 := a0'
        a2 := a2'
        s2 := s2'
        c0 := sdiff6 st.c0 u ||| (st.c2 &&& u) }
    else none
  | .flip0 mv =>
    if w6CanFlipIn menu st.a0 (st.s1 ||| st.s2) st.c0 mv then
      some { st with c0 := st.c0 ^^^ mv }
    else none
  | .flip1 mv =>
    if w6CanFlipIn menu st.a1 (st.s1 ||| cMask) st.c1 mv then
      some { st with c1 := st.c1 ^^^ mv }
    else none
  | .flip2 mv =>
    if w6CanFlipIn menu st.a2 (rMask ||| st.s2) st.c2 mv then
      some { st with c2 := st.c2 ^^^ mv }
    else none

/-- Execute a list of `Part3Op` steps. -/
def w6RunPart3Ops (menu rMask cMask : Nat) : Part3State → List Part3Op → Option Part3State
  | st, [] => some st
  | st, op :: rest =>
    match w6StepPart3Op menu rMask cMask st op with
    | none => none
    | some st' => w6RunPart3Ops menu rMask cMask st' rest

/-- Execute one top-level `WedgePureSeg` on a 6-bit world state `cur < 64`. -/
def w15StepPureSeg (menu cur : Nat) : WedgePureSeg → Option Nat
  | .directFlip mv =>
    if decide (cur < 64) && w6CanFlipIn menu 63 0 cur mv then some (cur ^^^ mv) else none
  | .expand3Part blk side flipBody ops =>
    if decide (cur < 64) && decide (blk < 64) && decide (side < 128) then
      let cut := w6BdryMask blk
      let rMask := sdiff7 cut side
      let cMask := side
      let a0Init := 63 ^^^ blk
      let bBlk := w6BiUnionMask blk
      let bComp := w6BiUnionMask a0Init
      if sub7 side cut && disj7 rMask cMask &&
         sub7 cut bBlk && sub7 cut bComp &&
         disj7 (sdiff7 bComp cut) bBlk && disj7 (sdiff7 bBlk cut) bComp then
        let st0 : Part3State :=
          { a0 := a0Init, a1 := blk, a2 := blk, s1 := rMask, s2 := cMask, c0 := cur, c1 := cur, c2 := cur }
        match w6RunPart3Ops menu rMask cMask st0 ops with
        | none => none
        | some stf =>
          if stf.a0 == a0Init && stf.a1 == blk && stf.a2 == blk &&
             stf.s1 == rMask && stf.s2 == cMask then
            if flipBody then
              if w15HasMaskD menu blk && (((cur &&& blk) == 0) || ((cur &&& blk) == blk)) then
                let cBody := cur ^^^ blk
                if (stf.c1 &&& blk) == (cBody &&& blk) && (stf.c2 &&& blk) == (cBody &&& blk) then
                  some ((stf.c0 &&& a0Init) ||| (cBody &&& blk))
                else none
              else none
            else
              if (stf.c1 &&& blk) == (cur &&& blk) && (stf.c2 &&& blk) == (cur &&& blk) then
                some ((stf.c0 &&& a0Init) ||| (cur &&& blk))
              else none
          else none
      else none
    else none

/-- Check a complete pure fixed-leg `GenInvTNEq` certificate from `cur` to `target`. -/
def w15CheckPureSegs (menu : Nat) : Nat → Nat → List WedgePureSeg → Bool
  | cur, target, [] => cur == target
  | cur, target, seg :: rest =>
    match w15StepPureSeg menu cur seg with
    | none => false
    | some nxt => w15CheckPureSegs menu nxt target rest

/-- Kernel-verified validity of all `10` observed-block inner-inverse orbit certificates. -/
theorem w15PureInvCerts_valid :
    w15PureInvCerts.all (fun c => w15CheckPureSegs c.1 0 63 c.2) = true := by decide

/-- Kernel-verified validity of both `2` hybrid mixed-color chain orbit certificates. -/
theorem w15PureChainCerts_valid :
    w15PureChainCerts.all (fun c => w15CheckPureSegs c.1 0 63 c.2) = true := by decide

end WedgePureCertData
end R19
end Causality
