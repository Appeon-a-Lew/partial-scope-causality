import Causality.R18.Theta322Semantics

/-!
# Module 149 (Subfile 1B) — Unanchored `Θ(3,2,2)` Word-Calculus & Negative Witness Soundness

1. Unified positive word-path soundness (`checkWordPath_sound`) covering ALL positive cases
   (complementary tilings, elementary color flips, and typed inner-inverse path words, both with
   and without observed `BA`) over EVERY field `K` and arbitrary rectangular/singular maps.
2. Modular scalar character soundness (`checkCharCert_sound_complex`, `checkCharCert_sound_real`)
   plus universal degree-2 realification on `oneLongThetaInc 2 2`.
3. Exact pure-integer width-2 Hankel witnesses (`checkHankelSpec_sound`, `theta322_hankel_targets`)
   for all 3 residual orbits `(256, 2708)`, `(1, 713)`, `(16, 2633)` with exact targets `4 ≠ 2`.
-/

set_option autoImplicit false

namespace Causality
namespace R18
namespace Theta322WordsAndWitnesses

open scoped BigOperators Matrix
open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCDegree2Realification
open Causality.TCTheta222AndFigure8ClosedLobes hiding theta122Inc
open Causality.TCMultiPortNoGoAndTheta122 hiding theta122Inc
open Causality.TCTwoPortNoGoAndAbelianCompiler (hnTensorK_empty_ne_iff)
open Causality.TCSharpDimJumpAndFieldSqrtNegOne
open Causality.TCSeparateTheta222AndMixedWedge
open Causality.TCOneLongArmCutoffAndPrefixBarriers
open Causality.TCFourArmCutoffAndTheta322Ranks
open Causality.TCPartialDepolAndDoubleTriangle (boundaryLegs)
open Causality.R18.Theta322Semantics

section PositiveWordEngine

/-- Atomic long-arm rewrite on codes `0..35` (preserving interpreted linear map with no star premise). -/
def longRewrite (eq : Bool) (u v : Nat) : Bool :=
  if u == v then false
  else
    let isLCollapse (x y : Nat) : Bool :=
      if 4 ≤ x && x < 20 && y < 4 then
        let k := x - 4
        let a0 := k &&& 1; let a1 := (k >>> 1) &&& 1; let a2 := (k >>> 2) &&& 1; let b := (k >>> 3) &&& 1
        (a0 == a1) && (a1 == a2) && (y == (a0 ||| (b <<< 1)))
      else false
    let isRCollapse (x y : Nat) : Bool :=
      if 20 ≤ x && x < 36 && y < 4 then
        let k := x - 20
        let b0 := k &&& 1; let b1 := (k >>> 1) &&& 1; let b2 := (k >>> 2) &&& 1; let a := (k >>> 3) &&& 1
        (b0 == b1) && (b1 == b2) && (y == (a ||| (b0 <<< 1)))
      else false
    if isLCollapse u v || isLCollapse v u || isRCollapse u v || isRCollapse v u then true
    else if !eq then false
    else if (u == 0 && v == 3) || (u == 3 && v == 0) then true
    else if 4 ≤ u && u < 20 && 4 ≤ v && v < 20 then
      let ku := u - 4; let kv := v - 4
      ((ku &&& 1) == (kv &&& 1)) && (((ku >>> 1) &&& 1) == ((kv >>> 1) &&& 1)) &&
      (((ku >>> 2) &&& 1) == ((ku >>> 3) &&& 1)) && (((kv >>> 2) &&& 1) == ((kv >>> 3) &&& 1)) &&
      (((ku >>> 2) &&& 1) != ((kv >>> 2) &&& 1))
    else if 20 ≤ u && u < 36 && 20 ≤ v && v < 36 then
      let ku := u - 20; let kv := v - 20
      (((ku >>> 1) &&& 1) == ((kv >>> 1) &&& 1)) && (((ku >>> 2) &&& 1) == ((kv >>> 2) &&& 1)) &&
      (((ku >>> 3) &&& 1) == (ku &&& 1)) && (((kv >>> 3) &&& 1) == (kv &&& 1)) &&
      (((ku >>> 3) &&& 1) != ((kv >>> 3) &&& 1))
    else false

/-- Long-arm prefix/suffix flip for side `h` (`0 = src, 1 = snk`), depth `l ∈ {0, 1, 2}`, color `w`. -/
def longStarFlip (h l w u : Nat) : Option Nat :=
  if l == 0 then some u
  else if h == 0 then
    if l == 1 then
      if u < 4 then (if (u &&& 1) == w then some (u ^^^ 1) else none)
      else if u < 20 then let k := u - 4; (if (k &&& 1) == w then some (4 + (k ^^^ 1)) else none)
      else let k := u - 20; (if ((k >>> 3) &&& 1) == w then some (20 + (k ^^^ 8)) else none)
    else
      if u < 4 then (if (u &&& 1) == w && ((u >>> 1) &&& 1) == w then some (u ^^^ 3) else none)
      else if 20 ≤ u then let k := u - 20; (if ((k >>> 3) &&& 1) == w && (k &&& 1) == w then some (20 + (k ^^^ 9)) else none)
      else none
  else
    if l == 1 then
      if u < 4 then (if ((u >>> 1) &&& 1) == w then some (u ^^^ 2) else none)
      else if u < 20 then let k := u - 4; (if ((k >>> 3) &&& 1) == w then some (4 + (k ^^^ 8)) else none)
      else let k := u - 20; (if ((k >>> 2) &&& 1) == w then some (20 + (k ^^^ 4)) else none)
    else
      if u < 4 then (if (u &&& 1) == w && ((u >>> 1) &&& 1) == w then some (u ^^^ 3) else none)
      else if u < 20 then let k := u - 4; (if ((k >>> 2) &&& 1) == w && ((k >>> 3) &&& 1) == w then some (4 + (k ^^^ 12)) else none)
      else none

/-- Single unified word-proof transition checker (`s → t`, states `< 16384`). -/
def checkWordStep (eq : Bool) (f g s t : Nat) : Bool :=
  if !(s < 16384 && t < 16384) then false
  else
    let us := s &&& 63; let c0s := (s >>> 6) &&& 7; let c1s := (s >>> 9) &&& 7; let hs := (s >>> 12) &&& 3
    let ut := t &&& 63; let c0t := (t >>> 6) &&& 7; let c1t := (t >>> 9) &&& 7; let ht := (t >>> 12) &&& 3
    if !(us < 36 && ut < 36) then false
    else
      let dh := hs ^^^ ht
      if dh == 0 then (c0s == c0t) && (c1s == c1t) && longRewrite eq us ut
      else if !(dh == 1 || dh == 2) then false
      else
        let side := dh - 1
        let w := (hs >>> side) &&& 1
        let sh := 2 * side
        let checkShort (a b : Nat) : Option Nat :=
          if a == b then some 0
          else if (((a >>> sh) &&& 1) == w) &&
                  ((a ^^^ b) == (1 <<< sh) || ((a ^^^ b) == 7 && (a == 0 || a == 7))) then some 1
          else none
        match checkShort c0s c0t, checkShort c1s c1t with
        | some m0, some m1 =>
          let menu := if side == 1 then g else f
          let okL (l : Nat) : Bool :=
            (longStarFlip side l w us == some ut) && menu.testBit (4 * l + m0 + 2 * m1)
          okL 0 || okL 1 || okL 2
        | _, _ => false

def checkWordPathAux (eq : Bool) (f g curr : Nat) : List Nat → Bool
  | [] => curr == 16323
  | t :: rest => checkWordStep eq f g curr t && checkWordPathAux eq f g t rest

def checkWordPath (eq : Bool) (f g : Nat) (path : List Nat) : Bool :=
  checkWordPathAux eq f g 0 path

/-- Matrix interpretation of a long-arm word code `u < 36`. -/
private def longWord {K : Type} [Field K] {Dom : OneLongLeg 2 2 → Type} [∀ l, Fintype (Dom l)]
    (T₀ T₁ : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
    (JA : Bool → Matrix (Dom (.longWire 1)) (Dom (.longWire 0)) K)
    (JB : Bool → Matrix (Dom (.longWire 2)) (Dom (.longWire 1)) K)
    (u : Nat) : Matrix (Dom (.longWire 0)) (Dom (.longWire 2)) K :=
  let A (c : Bool) := Matrix.of (t322A (if c then T₁ else T₀))
  let B (c : Bool) := Matrix.of (t322B (if c then T₁ else T₀))
  if u < 4 then
    A (u.testBit 0) * B (u.testBit 1)
  else if u < 20 then
    let k := u - 4
    (A (k.testBit 0) * JA (k.testBit 1) * A (k.testBit 2)) * B (k.testBit 3)
  else
    let k := u - 20
    A (k.testBit 3) * (B (k.testBit 0) * JB (k.testBit 1) * B (k.testBit 2))

/-- Matrix interpretation of a short-arm 3-letter word code `c < 8`. -/
private def shortWord {K : Type} [Field K] {α β : Type} [Fintype α] [Fintype β]
    (M : Bool → α → β → K) (J : Bool → Matrix β α K) (u : Nat) : Matrix α β K :=
  Matrix.of (M (u.testBit 0)) * J (u.testBit 1) * Matrix.of (M (u.testBit 2))

/-- Scalar contraction value of word state `s < 16384`. -/
private def wordStateVal {K : Type} [Field K] {Dom : OneLongLeg 2 2 → Type} [∀ l, Fintype (Dom l)]
    (T₀ T₁ : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
    (JA : Bool → Matrix (Dom (.longWire 1)) (Dom (.longWire 0)) K)
    (JB : Bool → Matrix (Dom (.longWire 2)) (Dom (.longWire 1)) K)
    (JC : Bool → Matrix (Dom (.shortOut 0)) (Dom (.shortIn 0)) K)
    (JD : Bool → Matrix (Dom (.shortOut 1)) (Dom (.shortIn 1)) K)
    (s : Nat) : K :=
  ∑ x0 : Dom (.longWire 0), ∑ x2 : Dom (.longWire 2),
  ∑ c0 : Dom (.shortIn 0), ∑ c1 : Dom (.shortOut 0),
  ∑ d0 : Dom (.shortIn 1), ∑ d1 : Dom (.shortOut 1),
    t322Src (if s.testBit 12 then T₁ else T₀) x0 c0 d0 *
    t322Snk (if s.testBit 13 then T₁ else T₀) x2 c1 d1 *
    longWord T₀ T₁ JA JB (s &&& 63) x0 x2 *
    shortWord (fun c => t322C (if c then T₁ else T₀)) JC ((s >>> 6) &&& 7) c0 c1 *
    shortWord (fun c => t322D (if c then T₁ else T₀)) JD ((s >>> 9) &&& 7) d0 d1

private def longRewriteSpec (eqB : Bool) (a b : Nat) : Bool :=
  (decide (4 ≤ a) && decide (a < 20) && decide (b < 4) &&
    ((a - 4).testBit 0 == b.testBit 0) && ((a - 4).testBit 1 == b.testBit 0) &&
    ((a - 4).testBit 2 == b.testBit 0) && ((a - 4).testBit 3 == b.testBit 1)) ||
  (decide (4 ≤ b) && decide (b < 20) && decide (a < 4) &&
    ((b - 4).testBit 0 == a.testBit 0) && ((b - 4).testBit 1 == a.testBit 0) &&
    ((b - 4).testBit 2 == a.testBit 0) && ((b - 4).testBit 3 == a.testBit 1)) ||
  (decide (20 ≤ a) && decide (a < 36) && decide (b < 4) &&
    ((a - 20).testBit 0 == b.testBit 1) && ((a - 20).testBit 1 == b.testBit 1) &&
    ((a - 20).testBit 2 == b.testBit 1) && ((a - 20).testBit 3 == b.testBit 0)) ||
  (decide (20 ≤ b) && decide (b < 36) && decide (a < 4) &&
    ((b - 20).testBit 0 == a.testBit 1) && ((b - 20).testBit 1 == a.testBit 1) &&
    ((b - 20).testBit 2 == a.testBit 1) && ((b - 20).testBit 3 == a.testBit 0)) ||
  (eqB && ((a == 0 && b == 3) || (a == 3 && b == 0))) ||
  (eqB && decide (4 ≤ a) && decide (a < 20) && decide (4 ≤ b) && decide (b < 20) &&
    ((a - 4).testBit 0 == (b - 4).testBit 0) && ((a - 4).testBit 1 == (b - 4).testBit 1) &&
    (((a - 4).testBit 2 == false && (a - 4).testBit 3 == false &&
      (b - 4).testBit 2 == true && (b - 4).testBit 3 == true) ||
     ((a - 4).testBit 2 == true && (a - 4).testBit 3 == true &&
      (b - 4).testBit 2 == false && (b - 4).testBit 3 == false))) ||
  (eqB && decide (20 ≤ a) && decide (a < 36) && decide (20 ≤ b) && decide (b < 36) &&
    ((a - 20).testBit 1 == (b - 20).testBit 1) && ((a - 20).testBit 2 == (b - 20).testBit 2) &&
    (((a - 20).testBit 3 == false && (a - 20).testBit 0 == false &&
      (b - 20).testBit 3 == true && (b - 20).testBit 0 == true) ||
     ((a - 20).testBit 3 == true && (a - 20).testBit 0 == true &&
      (b - 20).testBit 3 == false && (b - 20).testBit 0 == false)))

private lemma longRewrite_imp_spec :
    ∀ (eqB : Bool) (a b : Fin 36), longRewrite eqB a.val b.val = true →
      longRewriteSpec eqB a.val b.val = true := by decide

private lemma longRewrite_sound {K : Type} [Field K] {Dom : OneLongLeg 2 2 → Type} [∀ l, Fintype (Dom l)]
    (T₀ T₁ : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
    (JA : Bool → Matrix (Dom (.longWire 1)) (Dom (.longWire 0)) K)
    (JB : Bool → Matrix (Dom (.longWire 2)) (Dom (.longWire 1)) K)
    (hGenA : ∀ c, Matrix.of (t322A (if c then T₁ else T₀)) * JA c *
      Matrix.of (t322A (if c then T₁ else T₀)) = Matrix.of (t322A (if c then T₁ else T₀)))
    (hGenB : ∀ c, Matrix.of (t322B (if c then T₁ else T₀)) * JB c *
      Matrix.of (t322B (if c then T₁ else T₀)) = Matrix.of (t322B (if c then T₁ else T₀)))
    (eq : Bool)
    (hEqAB : eq = true →
      Matrix.of (t322A T₀) * Matrix.of (t322B T₀) = Matrix.of (t322A T₁) * Matrix.of (t322B T₁))
    {u v : Nat} (hu : u < 36) (hv : v < 36) (hr : longRewrite eq u v = true) :
    longWord T₀ T₁ JA JB u = longWord T₀ T₁ JA JB v := by
  have hSpec := longRewrite_imp_spec eq ⟨u, hu⟩ ⟨v, hv⟩ hr
  dsimp only [longRewriteSpec] at hSpec
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hSpec
  rcases hSpec with ((((((c1 | c2) | c3) | c4) | c5) | c6) | c7)
  · rcases c1 with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, e0⟩, e1⟩, e2⟩, e3⟩
    unfold longWord
    have hu4 : ¬ (u < 4) := by omega
    simp only [hu4, h2, h3, ↓reduceIte, e0, e1, e2, e3, hGenA]
  · rcases c2 with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, e0⟩, e1⟩, e2⟩, e3⟩
    unfold longWord
    have hv4 : ¬ (v < 4) := by omega
    simp only [hv4, h2, h3, ↓reduceIte, e0, e1, e2, e3, hGenA]
  · rcases c3 with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, e0⟩, e1⟩, e2⟩, e3⟩
    unfold longWord
    have hu4 : ¬ (u < 4) := by omega
    have hu20 : ¬ (u < 20) := by omega
    simp only [hu4, hu20, h3, ↓reduceIte, e0, e1, e2, e3, hGenB]
  · rcases c4 with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, e0⟩, e1⟩, e2⟩, e3⟩
    unfold longWord
    have hv4 : ¬ (v < 4) := by omega
    have hv20 : ¬ (v < 20) := by omega
    simp only [hv4, hv20, h3, ↓reduceIte, e0, e1, e2, e3, hGenB]
  · rcases c5 with ⟨heq, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have h3 : (3 : Nat).testBit 0 = true ∧ (3 : Nat).testBit 1 = true := by decide
      simpa [longWord, h3] using hEqAB heq
    · have h3 : (3 : Nat).testBit 0 = true ∧ (3 : Nat).testBit 1 = true := by decide
      simpa [longWord, h3] using (hEqAB heq).symm
  · rcases c6 with ⟨⟨⟨⟨⟨⟨⟨heq, h1⟩, h2⟩, h3⟩, h4⟩, e0⟩, e1⟩, hfl⟩
    unfold longWord
    have hu4 : ¬ (u < 4) := by omega
    have hv4 : ¬ (v < 4) := by omega
    simp only [hu4, hv4, h2, h4, ↓reduceIte, ← e0, ← e1]
    rcases hfl with ⟨⟨⟨a2, a3⟩, b2⟩, b3⟩ | ⟨⟨⟨a2, a3⟩, b2⟩, b3⟩
    · simp only [a2, a3, b2, b3, Bool.false_eq_true, ↓reduceIte, Matrix.mul_assoc, hEqAB heq]
    · simp only [a2, a3, b2, b3, Bool.false_eq_true, ↓reduceIte, Matrix.mul_assoc, hEqAB heq]
  · rcases c7 with ⟨⟨⟨⟨⟨⟨⟨heq, h1⟩, h2⟩, h3⟩, h4⟩, e1⟩, e2⟩, hfl⟩
    unfold longWord
    have hu4 : ¬ (u < 4) := by omega
    have hu20 : ¬ (u < 20) := by omega
    have hv4 : ¬ (v < 4) := by omega
    have hv20 : ¬ (v < 20) := by omega
    simp only [hu4, hu20, hv4, hv20, ↓reduceIte, ← e1, ← e2]
    rcases hfl with ⟨⟨⟨a3, a0⟩, b3⟩, b0⟩ | ⟨⟨⟨a3, a0⟩, b3⟩, b0⟩
    · simp only [a3, a0, b3, b0, Bool.false_eq_true, ↓reduceIte, ← Matrix.mul_assoc, hEqAB heq]
    · simp only [a3, a0, b3, b0, Bool.false_eq_true, ↓reduceIte, ← Matrix.mul_assoc, hEqAB heq]

private lemma sum_factor_3x3 {K : Type} [Field K]
    {X0 X2 C0 C1 D0 D1 XL BC BD : Type}
    [Fintype X0] [Fintype X2] [Fintype C0] [Fintype C1] [Fintype D0] [Fintype D1]
    [Fintype XL] [Fintype BC] [Fintype BD]
    (P : X0 → C0 → D0 → K) (Q : X2 → C1 → D1 → K)
    (ML : X0 → XL → K) (RL : XL → X2 → K)
    (MC : C0 → BC → K) (RC : BC → C1 → K)
    (MD : D0 → BD → K) (RD : BD → D1 → K) :
    (∑ x0, ∑ x2, ∑ c0, ∑ c1, ∑ d0, ∑ d1,
      P x0 c0 d0 * Q x2 c1 d1 * (∑ xl, ML x0 xl * RL xl x2) *
        (∑ bc, MC c0 bc * RC bc c1) * (∑ bd, MD d0 bd * RD bd d1)) =
    ∑ x2, ∑ c1, ∑ d1, ∑ xl, ∑ bc, ∑ bd,
      (∑ x0, ∑ c0, ∑ d0, P x0 c0 d0 * ML x0 xl * MC c0 bc * MD d0 bd) *
        (Q x2 c1 d1 * RL xl x2 * RC bc c1 * RD bd d1) := by
  let F (a : X0 × C0 × D0) (b : X2 × C1 × D1 × XL × BC × BD) : K :=
    (P a.1 a.2.1 a.2.2 * ML a.1 b.2.2.2.1 * MC a.2.1 b.2.2.2.2.1 * MD a.2.2 b.2.2.2.2.2) *
      (Q b.1 b.2.1 b.2.2.1 * RL b.2.2.2.1 b.1 * RC b.2.2.2.2.1 b.2.1 * RD b.2.2.2.2.2 b.2.2.1)
  have hL : (∑ x0, ∑ x2, ∑ c0, ∑ c1, ∑ d0, ∑ d1,
      P x0 c0 d0 * Q x2 c1 d1 * (∑ xl, ML x0 xl * RL xl x2) *
        (∑ bc, MC c0 bc * RC bc c1) * (∑ bd, MD d0 bd * RD bd d1)) =
      ∑ a : X0 × C0 × D0, ∑ b : X2 × C1 × D1 × XL × BC × BD, F a b := by
    simp only [Fintype.sum_prod_type, F]
    refine Finset.sum_congr rfl fun x0 _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c0 _ => ?_
    have hSwap1 : ∀ x2 : X2,
        (∑ c1 : C1, ∑ d0 : D0, ∑ d1 : D1,
          P x0 c0 d0 * Q x2 c1 d1 * (∑ xl, ML x0 xl * RL xl x2) *
            (∑ bc, MC c0 bc * RC bc c1) * (∑ bd, MD d0 bd * RD bd d1)) =
        ∑ d0 : D0, ∑ c1 : C1, ∑ d1 : D1,
          P x0 c0 d0 * Q x2 c1 d1 * (∑ xl, ML x0 xl * RL xl x2) *
            (∑ bc, MC c0 bc * RC bc c1) * (∑ bd, MD d0 bd * RD bd d1) :=
      fun _ => Finset.sum_comm
    simp_rw [hSwap1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d0 _ => Finset.sum_congr rfl fun x2 _ =>
      Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun d1 _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    have hOrd : ∀ (g : BD → BC → XL → K),
        (∑ bd, ∑ bc, ∑ xl, g bd bc xl) = ∑ xl, ∑ bc, ∑ bd, g bd bc xl := by
      intro g
      rw [Finset.sum_comm]
      trans (∑ bc, ∑ xl, ∑ bd, g bd bc xl)
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hOrd]
    refine Finset.sum_congr rfl fun xl _ => Finset.sum_congr rfl fun bc _ =>
      Finset.sum_congr rfl fun bd _ => by ring
  rw [hL, Finset.sum_comm]
  simp only [Fintype.sum_prod_type, F]
  refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun c1 _ =>
    Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun xl _ =>
    Finset.sum_congr rfl fun bc _ => Finset.sum_congr rfl fun bd _ => ?_
  simp only [Finset.sum_mul]

private lemma sum_factor_3x3_snk {K : Type} [Field K]
    {X0 X2 C0 C1 D0 D1 XL BC BD : Type}
    [Fintype X0] [Fintype X2] [Fintype C0] [Fintype C1] [Fintype D0] [Fintype D1]
    [Fintype XL] [Fintype BC] [Fintype BD]
    (Q : X0 → C0 → D0 → K) (P : X2 → C1 → D1 → K)
    (LL : X0 → XL → K) (ML : XL → X2 → K)
    (LC : C0 → BC → K) (MC : BC → C1 → K)
    (LD : D0 → BD → K) (MD : BD → D1 → K) :
    (∑ x0, ∑ x2, ∑ c0, ∑ c1, ∑ d0, ∑ d1,
      Q x0 c0 d0 * P x2 c1 d1 * (∑ xl, LL x0 xl * ML xl x2) *
        (∑ bc, LC c0 bc * MC bc c1) * (∑ bd, LD d0 bd * MD bd d1)) =
    ∑ x0, ∑ c0, ∑ d0, ∑ xl, ∑ bc, ∑ bd,
      (∑ x2, ∑ c1, ∑ d1, P x2 c1 d1 * ML xl x2 * MC bc c1 * MD bd d1) *
        (Q x0 c0 d0 * LL x0 xl * LC c0 bc * LD d0 bd) := by
  have hSwap : (∑ x0, ∑ x2, ∑ c0, ∑ c1, ∑ d0, ∑ d1,
      Q x0 c0 d0 * P x2 c1 d1 * (∑ xl, LL x0 xl * ML xl x2) *
        (∑ bc, LC c0 bc * MC bc c1) * (∑ bd, LD d0 bd * MD bd d1)) =
      ∑ x2, ∑ x0, ∑ c1, ∑ c0, ∑ d1, ∑ d0,
        P x2 c1 d1 * Q x0 c0 d0 * (∑ xl, ML xl x2 * LL x0 xl) *
          (∑ bc, MC bc c1 * LC c0 bc) * (∑ bd, MD bd d1 * LD d0 bd) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x2 _ =>
      Finset.sum_congr rfl fun x0 _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c1 _ =>
      Finset.sum_congr rfl fun c0 _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d1 _ =>
      Finset.sum_congr rfl fun d0 _ => ?_
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (mul_comm _ _)
      (Finset.sum_congr rfl fun _ _ => mul_comm _ _))
      (Finset.sum_congr rfl fun _ _ => mul_comm _ _))
      (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  rw [hSwap]
  exact sum_factor_3x3 P Q (fun x2 xl => ML xl x2) (fun xl x0 => LL x0 xl)
    (fun c1 bc => MC bc c1) (fun bc c0 => LC c0 bc)
    (fun d1 bd => MD bd d1) (fun bd d0 => LD d0 bd)

private def srcLongKernel {K : Type} [Field K]
    {Dom : OneLongLeg 2 2 → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
    (x0 : Dom (.longWire 0)) : ∀ (l : Fin 3), Dom (.longWire l) → K
  | ⟨0, _⟩, xl => if x0 = xl then 1 else 0
  | ⟨1, _⟩, xl => t322A T x0 xl
  | ⟨2, _⟩, xl => ∑ x1 : Dom (.longWire 1), t322A T x0 x1 * t322B T x1 xl

private def snkLongKernel {K : Type} [Field K]
    {Dom : OneLongLeg 2 2 → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
    (x2 : Dom (.longWire 2)) : ∀ (l : Fin 3), Dom (.longWire l) → K
  | ⟨2, _⟩, xl => if xl = x2 then 1 else 0
  | ⟨1, _⟩, xl => t322B T xl x2
  | ⟨0, _⟩, xl => ∑ x1 : Dom (.longWire 1), t322A T xl x1 * t322B T x1 x2

/-- Unified source-side exterior replacement for ALL 12 source star scopes `(l, U)`. -/
private lemma srcStarStep_eq {K : Type} [Field K]
    {Dom : OneLongLeg 2 2 → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
    (l : Fin 3) (U : Finset (Fin 2)) (w : Bool)
    (hPrem : evalSubTNK (oneLongThetaInc 2 2) T₀ (srcPrefixScope l U)
        (boundaryLegs (oneLongThetaInc 2 2) (srcPrefixScope l U)) =
      evalSubTNK (oneLongThetaInc 2 2) T₁ (srcPrefixScope l U)
        (boundaryLegs (oneLongThetaInc 2 2) (srcPrefixScope l U)))
    (snk : Dom (.longWire 2) → Dom (.shortOut 0) → Dom (.shortOut 1) → K)
    (Ls Lt : Dom (.longWire 0) → Dom (.longWire 2) → K)
    (RL : Dom (.longWire l) → Dom (.longWire 2) → K)
    (Cs Ct : Dom (.shortIn 0) → Dom (.shortOut 0) → K)
    (RC : Dom (srcShortLeg U 0) → Dom (.shortOut 0) → K)
    (Ds Dt : Dom (.shortIn 1) → Dom (.shortOut 1) → K)
    (RD : Dom (srcShortLeg U 1) → Dom (.shortOut 1) → K)
    (hFacL : ∀ (c : Bool) (x0 : Dom (.longWire 0)) (x2 : Dom (.longWire 2)),
      (if c == w then Ls x0 x2 else Lt x0 x2) =
        ∑ xl : Dom (.longWire l), srcLongKernel (if c then T₁ else T₀) x0 l xl * RL xl x2)
    (hFacC : ∀ (c : Bool) (c0 : Dom (.shortIn 0)) (c1 : Dom (.shortOut 0)),
      (if c == w then Cs c0 c1 else Ct c0 c1) =
        ∑ bc : Dom (srcShortLeg U 0),
          (if h0 : (0 : Fin 2) ∈ U then t322C (if c then T₁ else T₀) c0 (cast (by simp [srcShortLeg, h0]) bc)
           else if c0 = cast (by simp [srcShortLeg, h0]) bc then 1 else 0) *
          RC bc c1)
    (hFacD : ∀ (c : Bool) (d0 : Dom (.shortIn 1)) (d1 : Dom (.shortOut 1)),
      (if c == w then Ds d0 d1 else Dt d0 d1) =
        ∑ bd : Dom (srcShortLeg U 1),
          (if h1 : (1 : Fin 2) ∈ U then t322D (if c then T₁ else T₀) d0 (cast (by simp [srcShortLeg, h1]) bd)
           else if d0 = cast (by simp [srcShortLeg, h1]) bd then 1 else 0) *
          RD bd d1) :
    (∑ x0 : Dom (.longWire 0), ∑ x2 : Dom (.longWire 2),
     ∑ c0 : Dom (.shortIn 0), ∑ c1 : Dom (.shortOut 0),
     ∑ d0 : Dom (.shortIn 1), ∑ d1 : Dom (.shortOut 1),
       t322Src (if w then T₁ else T₀) x0 c0 d0 * snk x2 c1 d1 * Ls x0 x2 * Cs c0 c1 * Ds d0 d1) =
    (∑ x0 : Dom (.longWire 0), ∑ x2 : Dom (.longWire 2),
     ∑ c0 : Dom (.shortIn 0), ∑ c1 : Dom (.shortOut 0),
     ∑ d0 : Dom (.shortIn 1), ∑ d1 : Dom (.shortOut 1),
       t322Src (if !w then T₁ else T₀) x0 c0 d0 * snk x2 c1 d1 * Lt x0 x2 * Ct c0 c1 * Dt d0 d1) := by
  have hExpand : ∀ (c : Bool),
      (∑ x0 : Dom (.longWire 0), ∑ x2 : Dom (.longWire 2),
       ∑ c0 : Dom (.shortIn 0), ∑ c1 : Dom (.shortOut 0),
       ∑ d0 : Dom (.shortIn 1), ∑ d1 : Dom (.shortOut 1),
         t322Src (if c then T₁ else T₀) x0 c0 d0 * snk x2 c1 d1 *
         (if c == w then Ls x0 x2 else Lt x0 x2) *
         (if c == w then Cs c0 c1 else Ct c0 c1) *
         (if c == w then Ds d0 d1 else Dt d0 d1)) =
      ∑ x2 : Dom (.longWire 2), ∑ c1 : Dom (.shortOut 0), ∑ d1 : Dom (.shortOut 1),
      ∑ xl : Dom (.longWire l), ∑ bc : Dom (srcShortLeg U 0), ∑ bd : Dom (srcShortLeg U 1),
        srcPrefixVal (if c then T₁ else T₀) l U xl bc bd *
          (snk x2 c1 d1 * RL xl x2 * RC bc c1 * RD bd d1) := by
    intro c
    simp_rw [hFacL c, hFacC c, hFacD c]
    refine (sum_factor_3x3 _ _ _ _ _ _ _ _).trans ?_
    refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun c1 _ =>
      Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun xl _ =>
      Finset.sum_congr rfl fun bc _ => Finset.sum_congr rfl fun bd _ => ?_
    congr 1
  have h1 := hExpand w
  have h2 := hExpand (!w)
  simp only [beq_self_eq_true, ↓reduceIte, Bool.not_beq_self, Bool.false_eq_true] at h1 h2
  rw [h1, h2]
  refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun c1 _ =>
    Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun xl _ =>
    Finset.sum_congr rfl fun bc _ => Finset.sum_congr rfl fun bd _ => ?_
  congr 1
  -- Build a boundary leg assignment `b` matching `(xl, bc, bd)` and apply `hPrem`!
  let b : LegAssign Dom (boundaryLegs (oneLongThetaInc 2 2) (srcPrefixScope l U)) :=
    fun ⟨leg, hleg⟩ =>
      if hL : leg = .longWire l then hL ▸ xl
      else if hC : leg = srcShortLeg U 0 then hC ▸ bc
      else if hD : leg = srcShortLeg U 1 then hD ▸ bd
      else False.elim (by
        rw [boundaryLegs_srcPrefixScope] at hleg
        simp [hL, hC, hD] at hleg)
  have hEq := congrFun hPrem b
  rw [evalSubTNK_srcPrefixScope T₀ l U b, evalSubTNK_srcPrefixScope T₁ l U b] at hEq
  have hbL : b ⟨.longWire l, by rw [boundaryLegs_srcPrefixScope]; simp⟩ = xl := by simp [b]
  have hbC : b ⟨srcShortLeg U 0, by rw [boundaryLegs_srcPrefixScope]; simp⟩ = bc := by
    have hne : srcShortLeg U 0 ≠ .longWire l := by unfold srcShortLeg; split_ifs <;> simp
    simp [b, hne]
  have hbD : b ⟨srcShortLeg U 1, by rw [boundaryLegs_srcPrefixScope]; simp⟩ = bd := by
    have hne1 : srcShortLeg U 1 ≠ .longWire l := by unfold srcShortLeg; split_ifs <;> simp
    have hne2 : srcShortLeg U 1 ≠ srcShortLeg U 0 := by unfold srcShortLeg; split_ifs <;> simp
    simp [b, hne1, hne2]
  rw [hbL, hbC, hbD] at hEq
  cases w <;> simp [hEq]

/-- Unified sink-side exterior replacement for ALL 12 sink star scopes `(l, U)`. -/
private lemma snkStarStep_eq {K : Type} [Field K]
    {Dom : OneLongLeg 2 2 → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
    (l : Fin 3) (U : Finset (Fin 2)) (w : Bool)
    (hPrem : evalSubTNK (oneLongThetaInc 2 2) T₀ (snkSuffixScope l U)
        (boundaryLegs (oneLongThetaInc 2 2) (snkSuffixScope l U)) =
      evalSubTNK (oneLongThetaInc 2 2) T₁ (snkSuffixScope l U)
        (boundaryLegs (oneLongThetaInc 2 2) (snkSuffixScope l U)))
    (src : Dom (.longWire 0) → Dom (.shortIn 0) → Dom (.shortIn 1) → K)
    (Ls Lt : Dom (.longWire 0) → Dom (.longWire 2) → K)
    (LL : Dom (.longWire 0) → Dom (.longWire l) → K)
    (Cs Ct : Dom (.shortIn 0) → Dom (.shortOut 0) → K)
    (LC : Dom (.shortIn 0) → Dom (snkShortLeg U 0) → K)
    (Ds Dt : Dom (.shortIn 1) → Dom (.shortOut 1) → K)
    (LD : Dom (.shortIn 1) → Dom (snkShortLeg U 1) → K)
    (hFacL : ∀ (c : Bool) (x0 : Dom (.longWire 0)) (x2 : Dom (.longWire 2)),
      (if c == w then Ls x0 x2 else Lt x0 x2) =
        ∑ xl : Dom (.longWire l), LL x0 xl * snkLongKernel (if c then T₁ else T₀) x2 l xl)
    (hFacC : ∀ (c : Bool) (c0 : Dom (.shortIn 0)) (c1 : Dom (.shortOut 0)),
      (if c == w then Cs c0 c1 else Ct c0 c1) =
        ∑ bc : Dom (snkShortLeg U 0), LC c0 bc *
          (if h0 : (0 : Fin 2) ∈ U then t322C (if c then T₁ else T₀) (cast (by simp [snkShortLeg, h0]) bc) c1
           else if c1 = cast (by simp [snkShortLeg, h0]) bc then 1 else 0))
    (hFacD : ∀ (c : Bool) (d0 : Dom (.shortIn 1)) (d1 : Dom (.shortOut 1)),
      (if c == w then Ds d0 d1 else Dt d0 d1) =
        ∑ bd : Dom (snkShortLeg U 1), LD d0 bd *
          (if h1 : (1 : Fin 2) ∈ U then t322D (if c then T₁ else T₀) (cast (by simp [snkShortLeg, h1]) bd) d1
           else if d1 = cast (by simp [snkShortLeg, h1]) bd then 1 else 0)) :
    (∑ x0 : Dom (.longWire 0), ∑ x2 : Dom (.longWire 2),
     ∑ c0 : Dom (.shortIn 0), ∑ c1 : Dom (.shortOut 0),
     ∑ d0 : Dom (.shortIn 1), ∑ d1 : Dom (.shortOut 1),
       src x0 c0 d0 * t322Snk (if w then T₁ else T₀) x2 c1 d1 * Ls x0 x2 * Cs c0 c1 * Ds d0 d1) =
    (∑ x0 : Dom (.longWire 0), ∑ x2 : Dom (.longWire 2),
     ∑ c0 : Dom (.shortIn 0), ∑ c1 : Dom (.shortOut 0),
     ∑ d0 : Dom (.shortIn 1), ∑ d1 : Dom (.shortOut 1),
       src x0 c0 d0 * t322Snk (if !w then T₁ else T₀) x2 c1 d1 * Lt x0 x2 * Ct c0 c1 * Dt d0 d1) := by
  have hExpand : ∀ (c : Bool),
      (∑ x0 : Dom (.longWire 0), ∑ x2 : Dom (.longWire 2),
       ∑ c0 : Dom (.shortIn 0), ∑ c1 : Dom (.shortOut 0),
       ∑ d0 : Dom (.shortIn 1), ∑ d1 : Dom (.shortOut 1),
         src x0 c0 d0 * t322Snk (if c then T₁ else T₀) x2 c1 d1 *
         (if c == w then Ls x0 x2 else Lt x0 x2) *
         (if c == w then Cs c0 c1 else Ct c0 c1) *
         (if c == w then Ds d0 d1 else Dt d0 d1)) =
      ∑ x0 : Dom (.longWire 0), ∑ c0 : Dom (.shortIn 0), ∑ d0 : Dom (.shortIn 1),
      ∑ xl : Dom (.longWire l), ∑ bc : Dom (snkShortLeg U 0), ∑ bd : Dom (snkShortLeg U 1),
        snkSuffixVal (if c then T₁ else T₀) l U xl bc bd *
          (src x0 c0 d0 * LL x0 xl * LC c0 bc * LD d0 bd) := by
    intro c
    simp_rw [hFacL c, hFacC c, hFacD c]
    refine (sum_factor_3x3_snk _ _ _ _ _ _ _ _).trans ?_
    refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun c0 _ =>
      Finset.sum_congr rfl fun d0 _ => Finset.sum_congr rfl fun xl _ =>
      Finset.sum_congr rfl fun bc _ => Finset.sum_congr rfl fun bd _ => ?_
    congr 1
  have h1 := hExpand w
  have h2 := hExpand (!w)
  simp only [beq_self_eq_true, ↓reduceIte, Bool.not_beq_self, Bool.false_eq_true] at h1 h2
  rw [h1, h2]
  refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun c0 _ =>
    Finset.sum_congr rfl fun d0 _ => Finset.sum_congr rfl fun xl _ =>
    Finset.sum_congr rfl fun bc _ => Finset.sum_congr rfl fun bd _ => ?_
  congr 1
  let b : LegAssign Dom (boundaryLegs (oneLongThetaInc 2 2) (snkSuffixScope l U)) :=
    fun ⟨leg, hleg⟩ =>
      if hL : leg = .longWire l then hL ▸ xl
      else if hC : leg = snkShortLeg U 0 then hC ▸ bc
      else if hD : leg = snkShortLeg U 1 then hD ▸ bd
      else False.elim (by
        rw [boundaryLegs_snkSuffixScope] at hleg
        simp [hL, hC, hD] at hleg)
  have hEq := congrFun hPrem b
  rw [evalSubTNK_snkSuffixScope T₀ l U b, evalSubTNK_snkSuffixScope T₁ l U b] at hEq
  have hbL : b ⟨.longWire l, by rw [boundaryLegs_snkSuffixScope]; simp⟩ = xl := by simp [b]
  have hbC : b ⟨snkShortLeg U 0, by rw [boundaryLegs_snkSuffixScope]; simp⟩ = bc := by
    have hne : snkShortLeg U 0 ≠ .longWire l := by unfold snkShortLeg; split_ifs <;> simp
    simp [b, hne]
  have hbD : b ⟨snkShortLeg U 1, by rw [boundaryLegs_snkSuffixScope]; simp⟩ = bd := by
    have hne1 : snkShortLeg U 1 ≠ .longWire l := by unfold snkShortLeg; split_ifs <;> simp
    have hne2 : snkShortLeg U 1 ≠ snkShortLeg U 0 := by unfold snkShortLeg; split_ifs <;> simp
    simp [b, hne1, hne2]
  rw [hbL, hbC, hbD] at hEq
  cases w <;> simp [hEq]

private lemma shortWord_factor_src {K : Type} [Field K] {α β : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Bool → α → β → K) (J : Bool → Matrix β α K)
    (hGen : ∀ c, Matrix.of (M c) * J c * Matrix.of (M c) = Matrix.of (M c))
    (a b : Nat) (ha : a < 8) (hb : b < 8) (w : Bool) (hne : a ≠ b)
    (hc1 : (((a >>> 0) &&& 1) == (if w then 1 else 0)) = true)
    (hc2 : ((a ^^^ b) == 1 || ((a ^^^ b) == 7 && (a == 0 || a == 7))) = true) :
    let R : β → β → K := fun z y =>
      if a ^^^ b == 7 then (if z = y then 1 else 0)
      else (J (a.testBit 1) * Matrix.of (M (a.testBit 2))) z y
    ∀ (c : Bool) (x : α) (y : β),
      (if c == w then shortWord M J a x y else shortWord M J b x y) =
        ∑ z : β, M c x z * R z y := by
  have hCases : ∀ (a' b' : Fin 8) (w' : Bool), a'.val ≠ b'.val →
      (((a'.val >>> 0) &&& 1) == (if w' then 1 else 0)) = true →
      ((a'.val ^^^ b'.val) == 1 || ((a'.val ^^^ b'.val) == 7 && (a'.val == 0 || a'.val == 7))) = true →
      (a'.val ^^^ b'.val ≠ 7 ∧ a'.val.testBit 0 = w' ∧ b'.val.testBit 0 = !w' ∧
        a'.val.testBit 1 = b'.val.testBit 1 ∧ a'.val.testBit 2 = b'.val.testBit 2) ∨
      ((a'.val = 0 ∧ b'.val = 7 ∧ w' = false) ∨ (a'.val = 7 ∧ b'.val = 0 ∧ w' = true)) := by decide
  dsimp only; intro c x y
  have hC := hCases ⟨a, ha⟩ ⟨b, hb⟩ w hne hc1 hc2
  dsimp only at hC
  rcases hC with
    ⟨hne7, ha0, hb0, h1, h2⟩ | (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
  · simp only [hne7, beq_iff_eq, ↓reduceIte]
    by_cases hcw : c = w
    · subst hcw; simp only [↓reduceIte, shortWord, Matrix.mul_assoc, ha0]; rfl
    · have hcw' : c = !w := by cases c <;> cases w <;> simp_all
      simp only [hcw, ↓reduceIte]
      simp only [hcw', shortWord, Matrix.mul_assoc, hb0, ← h1, ← h2]; rfl
  · have h7 : (7 : Nat).testBit 0 = true ∧ (7 : Nat).testBit 1 = true ∧ (7 : Nat).testBit 2 = true := by decide
    simp only [Nat.zero_xor, beq_self_eq_true, ↓reduceIte, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ]
    cases c
    · simpa [shortWord] using congrFun (congrFun (hGen false) x) y
    · simpa [shortWord, h7] using congrFun (congrFun (hGen true) x) y
  · have h7 : (7 : Nat).testBit 0 = true ∧ (7 : Nat).testBit 1 = true ∧ (7 : Nat).testBit 2 = true := by decide
    simp only [Nat.xor_zero, beq_self_eq_true, ↓reduceIte, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ]
    cases c
    · simpa [shortWord] using congrFun (congrFun (hGen false) x) y
    · simpa [shortWord, h7] using congrFun (congrFun (hGen true) x) y

private lemma shortWord_factor_snk {K : Type} [Field K] {α β : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Bool → α → β → K) (J : Bool → Matrix β α K)
    (hGen : ∀ c, Matrix.of (M c) * J c * Matrix.of (M c) = Matrix.of (M c))
    (a b : Nat) (ha : a < 8) (hb : b < 8) (w : Bool) (hne : a ≠ b)
    (hc1 : (((a >>> 2) &&& 1) == (if w then 1 else 0)) = true)
    (hc2 : ((a ^^^ b) == 4 || ((a ^^^ b) == 7 && (a == 0 || a == 7))) = true) :
    let L : α → α → K := fun x z =>
      if a ^^^ b == 7 then (if x = z then 1 else 0)
      else (Matrix.of (M (a.testBit 0)) * J (a.testBit 1)) x z
    ∀ (c : Bool) (x : α) (y : β),
      (if c == w then shortWord M J a x y else shortWord M J b x y) =
        ∑ z : α, L x z * M c z y := by
  have hCases : ∀ (a' b' : Fin 8) (w' : Bool), a'.val ≠ b'.val →
      (((a'.val >>> 2) &&& 1) == (if w' then 1 else 0)) = true →
      ((a'.val ^^^ b'.val) == 4 || ((a'.val ^^^ b'.val) == 7 && (a'.val == 0 || a'.val == 7))) = true →
      (a'.val ^^^ b'.val ≠ 7 ∧ a'.val.testBit 2 = w' ∧ b'.val.testBit 2 = !w' ∧
        a'.val.testBit 0 = b'.val.testBit 0 ∧ a'.val.testBit 1 = b'.val.testBit 1) ∨
      ((a'.val = 0 ∧ b'.val = 7 ∧ w' = false) ∨ (a'.val = 7 ∧ b'.val = 0 ∧ w' = true)) := by decide
  dsimp only; intro c x y
  have hC := hCases ⟨a, ha⟩ ⟨b, hb⟩ w hne hc1 hc2
  dsimp only at hC
  rcases hC with
    ⟨hne7, ha2, hb2, h0, h1⟩ | (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
  · simp only [hne7, beq_iff_eq, ↓reduceIte]
    by_cases hcw : c = w
    · subst hcw; simp only [↓reduceIte, shortWord, ha2]; rfl
    · have hcw' : c = !w := by cases c <;> cases w <;> simp_all
      simp only [hcw, ↓reduceIte]
      simp only [hcw', shortWord, hb2, ← h0, ← h1]; rfl
  · have h7 : (7 : Nat).testBit 0 = true ∧ (7 : Nat).testBit 1 = true ∧ (7 : Nat).testBit 2 = true := by decide
    simp only [Nat.zero_xor, beq_self_eq_true, ↓reduceIte, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ]
    cases c
    · simpa [shortWord] using congrFun (congrFun (hGen false) x) y
    · simpa [shortWord, h7] using congrFun (congrFun (hGen true) x) y
  · have h7 : (7 : Nat).testBit 0 = true ∧ (7 : Nat).testBit 1 = true ∧ (7 : Nat).testBit 2 = true := by decide
    simp only [Nat.xor_zero, beq_self_eq_true, ↓reduceIte, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ]
    cases c
    · simpa [shortWord] using congrFun (congrFun (hGen false) x) y
    · simpa [shortWord, h7] using congrFun (congrFun (hGen true) x) y

private lemma longStarFlip_factor_src {K : Type} [Field K]
    {Dom : OneLongLeg 2 2 → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
    (JA : Bool → Matrix (Dom (.longWire 1)) (Dom (.longWire 0)) K)
    (JB : Bool → Matrix (Dom (.longWire 2)) (Dom (.longWire 1)) K)
    (l : Fin 3) (w : Bool) (u v : Nat) (hu : u < 36) (hv : v < 36)
    (hFlip : longStarFlip 0 l.val (if w then 1 else 0) u = some v) :
    ∃ RL : Dom (.longWire l) → Dom (.longWire 2) → K,
      ∀ (c : Bool) (x0 : Dom (.longWire 0)) (x2 : Dom (.longWire 2)),
        (if c == w then longWord T₀ T₁ JA JB u x0 x2 else longWord T₀ T₁ JA JB v x0 x2) =
          ∑ xl : Dom (.longWire l), srcLongKernel (if c then T₁ else T₀) x0 l xl * RL xl x2 := by
  fin_cases l
  · -- l = 0: u = v
    simp only [longStarFlip, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hFlip
    subst hFlip
    refine ⟨fun x0 x2 => longWord T₀ T₁ JA JB u x0 x2, fun c x0 x2 => ?_⟩
    simp [srcLongKernel, Finset.sum_ite_eq]
  · -- l = 1: leading A_w flips to A_{!w}
    have hCases : ∀ (w' : Bool) (a b : Fin 36), longStarFlip 0 1 (if w' then 1 else 0) a.val = some b.val →
        (a.val < 4 ∧ b.val < 4 ∧ a.val.testBit 0 = w' ∧ b.val.testBit 0 = !w' ∧ a.val.testBit 1 = b.val.testBit 1) ∨
        (4 ≤ a.val ∧ a.val < 20 ∧ 4 ≤ b.val ∧ b.val < 20 ∧
          (a.val - 4).testBit 0 = w' ∧ (b.val - 4).testBit 0 = !w' ∧
          (a.val - 4).testBit 1 = (b.val - 4).testBit 1 ∧ (a.val - 4).testBit 2 = (b.val - 4).testBit 2 ∧
          (a.val - 4).testBit 3 = (b.val - 4).testBit 3) ∨
        (20 ≤ a.val ∧ a.val < 36 ∧ 20 ≤ b.val ∧ b.val < 36 ∧
          (a.val - 20).testBit 3 = w' ∧ (b.val - 20).testBit 3 = !w' ∧
          (a.val - 20).testBit 0 = (b.val - 20).testBit 0 ∧ (a.val - 20).testBit 1 = (b.val - 20).testBit 1 ∧
          (a.val - 20).testBit 2 = (b.val - 20).testBit 2) := by decide
    have hC := hCases w ⟨u, hu⟩ ⟨v, hv⟩ hFlip
    dsimp only at hC
    rcases hC with
      ⟨hu4, hv4, ha0, hb0, h1⟩ | ⟨hu4, hu20, hv4, hv20, ha0, hb0, h1, h2, h3⟩ |
      ⟨hu20, hu36, hv20, hv36, ha3, hb3, h0, h1, h2⟩
    · refine ⟨fun x1 x2 => t322B (if u.testBit 1 then T₁ else T₀) x1 x2, fun c x0 x2 => ?_⟩
      cases hc : (c == w)
      · have hcw : c = !w := by cases c <;> cases w <;> simp_all
        subst hcw; simp only [longWord, hv4, Bool.false_eq_true, ↓reduceIte, hb0, ← h1]; rfl
      · have hcw : c = w := beq_iff_eq.mp hc
        subst hcw; simp only [longWord, hu4, ↓reduceIte, ha0]; rfl
    · refine ⟨fun x1 x2 => (JA ((u - 4).testBit 1) * Matrix.of (t322A (if (u - 4).testBit 2 then T₁ else T₀)) *
          Matrix.of (t322B (if (u - 4).testBit 3 then T₁ else T₀))) x1 x2, fun c x0 x2 => ?_⟩
      have hu4' : ¬ (u < 4) := by omega
      have hv4' : ¬ (v < 4) := by omega
      cases hc : (c == w)
      · have hcw : c = !w := by cases c <;> cases w <;> simp_all
        subst hcw; simp only [longWord, hv4', hv20, Bool.false_eq_true, ↓reduceIte, hb0, ← h1, ← h2, ← h3, Matrix.mul_assoc]; rfl
      · have hcw : c = w := beq_iff_eq.mp hc
        subst hcw; simp only [longWord, hu4', hu20, ↓reduceIte, ha0, Matrix.mul_assoc]; rfl
    · refine ⟨fun x1 x2 => (Matrix.of (t322B (if (u - 20).testBit 0 then T₁ else T₀)) * JB ((u - 20).testBit 1) *
          Matrix.of (t322B (if (u - 20).testBit 2 then T₁ else T₀))) x1 x2, fun c x0 x2 => ?_⟩
      have hu4' : ¬ (u < 4) := by omega
      have hu20' : ¬ (u < 20) := by omega
      have hv4' : ¬ (v < 4) := by omega
      have hv20' : ¬ (v < 20) := by omega
      cases hc : (c == w)
      · have hcw : c = !w := by cases c <;> cases w <;> simp_all
        subst hcw; simp only [longWord, hv4', hv20', Bool.false_eq_true, ↓reduceIte, hb3, ← h0, ← h1, ← h2]; rfl
      · have hcw : c = w := beq_iff_eq.mp hc
        subst hcw; simp only [longWord, hu4', hu20', ↓reduceIte, ha3]; rfl
  · -- l = 2: leading A_w * B_w flips to A_{!w} * B_{!w}
    have hCases : ∀ (w' : Bool) (a b : Fin 36), longStarFlip 0 2 (if w' then 1 else 0) a.val = some b.val →
        (a.val < 4 ∧ b.val < 4 ∧ a.val.testBit 0 = w' ∧ a.val.testBit 1 = w' ∧
          b.val.testBit 0 = !w' ∧ b.val.testBit 1 = !w') ∨
        (20 ≤ a.val ∧ a.val < 36 ∧ 20 ≤ b.val ∧ b.val < 36 ∧
          (a.val - 20).testBit 3 = w' ∧ (a.val - 20).testBit 0 = w' ∧
          (b.val - 20).testBit 3 = !w' ∧ (b.val - 20).testBit 0 = !w' ∧
          (a.val - 20).testBit 1 = (b.val - 20).testBit 1 ∧ (a.val - 20).testBit 2 = (b.val - 20).testBit 2) := by
      decide
    have hC := hCases w ⟨u, hu⟩ ⟨v, hv⟩ hFlip
    dsimp only at hC
    rcases hC with
      ⟨hu4, hv4, ha0, ha1, hb0, hb1⟩ | ⟨hu20, _, hv20, _, ha3, ha0, hb3, hb0, h1, h2⟩
    · refine ⟨fun z x2 => if z = x2 then 1 else 0, fun c x0 x2 => ?_⟩
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      cases hc : (c == w)
      · have hcw : c = !w := by cases c <;> cases w <;> simp_all
        subst hcw; simp only [longWord, hv4, Bool.false_eq_true, ↓reduceIte, hb0, hb1]; rfl
      · have hcw : c = w := beq_iff_eq.mp hc
        subst hcw; simp only [longWord, hu4, ↓reduceIte, ha0, ha1]; rfl
    · refine ⟨fun z x2 => (JB ((u - 20).testBit 1) * Matrix.of (t322B (if (u - 20).testBit 2 then T₁ else T₀))) z x2,
        fun c x0 x2 => ?_⟩
      have hu4' : ¬ (u < 4) := by omega
      have hu20' : ¬ (u < 20) := by omega
      have hv4' : ¬ (v < 4) := by omega
      have hv20' : ¬ (v < 20) := by omega
      have hMul : ∀ (A : Matrix (Dom (.longWire 0)) (Dom (.longWire 1)) K)
          (B : Matrix (Dom (.longWire 1)) (Dom (.longWire 2)) K)
          (M : Matrix (Dom (.longWire 2)) (Dom (.longWire 2)) K),
          (A * (B * M)) x0 x2 = ∑ xl : Dom (.longWire 2), (∑ x1 : Dom (.longWire 1), A x0 x1 * B x1 xl) * M xl x2 := by
        intro A B M; rw [← Matrix.mul_assoc]; rfl
      cases hc : (c == w)
      · have hcw : c = !w := by cases c <;> cases w <;> simp_all
        subst hcw; simp only [longWord, hv4', hv20', Bool.false_eq_true, ↓reduceIte, hb3, hb0, ← h1, ← h2, Matrix.mul_assoc]
        exact hMul _ _ _
      · have hcw : c = w := beq_iff_eq.mp hc
        subst hcw; simp only [longWord, hu4', hu20', ↓reduceIte, ha3, ha0, Matrix.mul_assoc]
        exact hMul _ _ _

private lemma longStarFlip_factor_snk {K : Type} [Field K]
    {Dom : OneLongLeg 2 2 → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
    (JA : Bool → Matrix (Dom (.longWire 1)) (Dom (.longWire 0)) K)
    (JB : Bool → Matrix (Dom (.longWire 2)) (Dom (.longWire 1)) K)
    (l : Fin 3) (w : Bool) (u v : Nat) (hu : u < 36) (hv : v < 36)
    (hFlip : longStarFlip 1 l.val (if w then 1 else 0) u = some v) :
    let lSnk : Fin 3 := ⟨2 - l.val, by omega⟩
    ∃ LL : Dom (.longWire 0) → Dom (.longWire lSnk) → K,
      ∀ (c : Bool) (x0 : Dom (.longWire 0)) (x2 : Dom (.longWire 2)),
        (if c == w then longWord T₀ T₁ JA JB u x0 x2 else longWord T₀ T₁ JA JB v x0 x2) =
          ∑ xl : Dom (.longWire lSnk), LL x0 xl * snkLongKernel (if c then T₁ else T₀) x2 lSnk xl := by
  fin_cases l
  · -- l = 0 => lSnk = 2
    simp only [longStarFlip, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hFlip
    subst hFlip; dsimp only
    refine ⟨fun x0 x2 => longWord T₀ T₁ JA JB u x0 x2, fun c x0 x2 => ?_⟩
    simp [snkLongKernel, Finset.sum_ite_eq']
  · -- l = 1 => lSnk = 1
    dsimp only
    have hCases : ∀ (w' : Bool) (a b : Fin 36), longStarFlip 1 1 (if w' then 1 else 0) a.val = some b.val →
        (a.val < 4 ∧ b.val < 4 ∧ a.val.testBit 1 = w' ∧ b.val.testBit 1 = !w' ∧ a.val.testBit 0 = b.val.testBit 0) ∨
        (4 ≤ a.val ∧ a.val < 20 ∧ 4 ≤ b.val ∧ b.val < 20 ∧
          (a.val - 4).testBit 3 = w' ∧ (b.val - 4).testBit 3 = !w' ∧
          (a.val - 4).testBit 0 = (b.val - 4).testBit 0 ∧ (a.val - 4).testBit 1 = (b.val - 4).testBit 1 ∧
          (a.val - 4).testBit 2 = (b.val - 4).testBit 2) ∨
        (20 ≤ a.val ∧ a.val < 36 ∧ 20 ≤ b.val ∧ b.val < 36 ∧
          (a.val - 20).testBit 2 = w' ∧ (b.val - 20).testBit 2 = !w' ∧
          (a.val - 20).testBit 0 = (b.val - 20).testBit 0 ∧ (a.val - 20).testBit 1 = (b.val - 20).testBit 1 ∧
          (a.val - 20).testBit 3 = (b.val - 20).testBit 3) := by decide
    have hC := hCases w ⟨u, hu⟩ ⟨v, hv⟩ hFlip
    dsimp only at hC
    rcases hC with
      ⟨hu4, hv4, ha1, hb1, h0⟩ | ⟨hu4, hu20, hv4, hv20, ha3, hb3, h0, h1, h2⟩ |
      ⟨hu20, _, hv20, _, ha2, hb2, h0, h1, h3⟩
    · refine ⟨fun x0 x1 => t322A (if u.testBit 0 then T₁ else T₀) x0 x1, fun c x0 x2 => ?_⟩
      cases hc : (c == w)
      · have hcw : c = !w := by cases c <;> cases w <;> simp_all
        subst hcw; simp only [longWord, hv4, Bool.false_eq_true, ↓reduceIte, hb1, ← h0]; rfl
      · have hcw : c = w := beq_iff_eq.mp hc
        subst hcw; simp only [longWord, hu4, ↓reduceIte, ha1]; rfl
    · refine ⟨fun x0 x1 => (Matrix.of (t322A (if (u - 4).testBit 0 then T₁ else T₀)) * JA ((u - 4).testBit 1) *
          Matrix.of (t322A (if (u - 4).testBit 2 then T₁ else T₀))) x0 x1, fun c x0 x2 => ?_⟩
      have hu4' : ¬ (u < 4) := by omega
      have hv4' : ¬ (v < 4) := by omega
      cases hc : (c == w)
      · have hcw : c = !w := by cases c <;> cases w <;> simp_all
        subst hcw; simp only [longWord, hv4', hv20, Bool.false_eq_true, ↓reduceIte, hb3, ← h0, ← h1, ← h2]; rfl
      · have hcw : c = w := beq_iff_eq.mp hc
        subst hcw; simp only [longWord, hu4', hu20, ↓reduceIte, ha3]; rfl
    · refine ⟨fun x0 x1 => (Matrix.of (t322A (if (u - 20).testBit 3 then T₁ else T₀)) *
          Matrix.of (t322B (if (u - 20).testBit 0 then T₁ else T₀)) * JB ((u - 20).testBit 1)) x0 x1, fun c x0 x2 => ?_⟩
      have hu4' : ¬ (u < 4) := by omega
      have hu20' : ¬ (u < 20) := by omega
      have hv4' : ¬ (v < 4) := by omega
      have hv20' : ¬ (v < 20) := by omega
      cases hc : (c == w)
      · have hcw : c = !w := by cases c <;> cases w <;> simp_all
        subst hcw; simp only [longWord, hv4', hv20', Bool.false_eq_true, ↓reduceIte, hb2, ← h0, ← h1, ← h3, ← Matrix.mul_assoc]; rfl
      · have hcw : c = w := beq_iff_eq.mp hc
        subst hcw; simp only [longWord, hu4', hu20', ↓reduceIte, ha2, ← Matrix.mul_assoc]; rfl
  · -- l = 2 => lSnk = 0
    dsimp only
    have hCases : ∀ (w' : Bool) (a b : Fin 36), longStarFlip 1 2 (if w' then 1 else 0) a.val = some b.val →
        (a.val < 4 ∧ b.val < 4 ∧ a.val.testBit 0 = w' ∧ a.val.testBit 1 = w' ∧
          b.val.testBit 0 = !w' ∧ b.val.testBit 1 = !w') ∨
        (4 ≤ a.val ∧ a.val < 20 ∧ 4 ≤ b.val ∧ b.val < 20 ∧
          (a.val - 4).testBit 2 = w' ∧ (a.val - 4).testBit 3 = w' ∧
          (b.val - 4).testBit 2 = !w' ∧ (b.val - 4).testBit 3 = !w' ∧
          (a.val - 4).testBit 0 = (b.val - 4).testBit 0 ∧ (a.val - 4).testBit 1 = (b.val - 4).testBit 1) := by
      decide
    have hC := hCases w ⟨u, hu⟩ ⟨v, hv⟩ hFlip
    dsimp only at hC
    rcases hC with
      ⟨hu4, hv4, ha0, ha1, hb0, hb1⟩ | ⟨hu4, hu20, hv4, hv20, ha2, ha3, hb2, hb3, h0, h1⟩
    · refine ⟨fun x0 z => if x0 = z then 1 else 0, fun c x0 x2 => ?_⟩
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      cases hc : (c == w)
      · have hcw : c = !w := by cases c <;> cases w <;> simp_all
        subst hcw; simp only [longWord, hv4, Bool.false_eq_true, ↓reduceIte, hb0, hb1]; rfl
      · have hcw : c = w := beq_iff_eq.mp hc
        subst hcw; simp only [longWord, hu4, ↓reduceIte, ha0, ha1]; rfl
    · refine ⟨fun x0 z => (Matrix.of (t322A (if (u - 4).testBit 0 then T₁ else T₀)) * JA ((u - 4).testBit 1)) x0 z,
        fun c x0 x2 => ?_⟩
      have hu4' : ¬ (u < 4) := by omega
      have hv4' : ¬ (v < 4) := by omega
      have hMul : ∀ (M : Matrix (Dom (.longWire 0)) (Dom (.longWire 0)) K)
          (A : Matrix (Dom (.longWire 0)) (Dom (.longWire 1)) K)
          (B : Matrix (Dom (.longWire 1)) (Dom (.longWire 2)) K),
          (M * A * B) x0 x2 = ∑ xl : Dom (.longWire 0), M x0 xl * (∑ x1 : Dom (.longWire 1), A xl x1 * B x1 x2) := by
        intro M A B; rw [Matrix.mul_assoc]; rfl
      cases hc : (c == w)
      · have hcw : c = !w := by cases c <;> cases w <;> simp_all
        subst hcw; simp only [longWord, hv4', hv20, Bool.false_eq_true, ↓reduceIte, hb2, hb3, ← h0, ← h1]
        exact hMul _ _ _
      · have hcw : c = w := beq_iff_eq.mp hc
        subst hcw; simp only [longWord, hu4', hu20, ↓reduceIte, ha2, ha3]
        exact hMul _ _ _

private lemma and_one_eq_ite_testBit (n k : Nat) :
    ((n >>> k) &&& 1) = if n.testBit k then 1 else 0 := by
  apply Nat.eq_of_testBit_eq; intro j
  cases j with
  | zero => rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_zero]; cases n.testBit k <;> simp
  | succ j' =>
    have h1 : (1 : Nat).testBit (j' + 1) = false :=
      testBit_eq_false_of_lt_two_pow (x := 1) (n := 1) (by omega) (by omega)
    rw [Nat.testBit_and, h1, Bool.and_false]; cases n.testBit k <;> simp [h1]

private lemma checkWordStep_preserves {K : Type} [Field K]
    {Dom : OneLongLeg 2 2 → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
    (JA : Bool → Matrix (Dom (.longWire 1)) (Dom (.longWire 0)) K)
    (JB : Bool → Matrix (Dom (.longWire 2)) (Dom (.longWire 1)) K)
    (JC : Bool → Matrix (Dom (.shortOut 0)) (Dom (.shortIn 0)) K)
    (JD : Bool → Matrix (Dom (.shortOut 1)) (Dom (.shortIn 1)) K)
    (hGenA : ∀ c, Matrix.of (t322A (if c then T₁ else T₀)) * JA c *
      Matrix.of (t322A (if c then T₁ else T₀)) = Matrix.of (t322A (if c then T₁ else T₀)))
    (hGenB : ∀ c, Matrix.of (t322B (if c then T₁ else T₀)) * JB c *
      Matrix.of (t322B (if c then T₁ else T₀)) = Matrix.of (t322B (if c then T₁ else T₀)))
    (hGenC : ∀ c, Matrix.of (t322C (if c then T₁ else T₀)) * JC c *
      Matrix.of (t322C (if c then T₁ else T₀)) = Matrix.of (t322C (if c then T₁ else T₀)))
    (hGenD : ∀ c, Matrix.of (t322D (if c then T₁ else T₀)) * JD c *
      Matrix.of (t322D (if c then T₁ else T₀)) = Matrix.of (t322D (if c then T₁ else T₀)))
    {eq : Bool} {f g s t : Nat}
    (hPrem : ∀ A ∈ theta322Prem eq f g,
      evalSubTNK (oneLongThetaInc 2 2) T₀ A (boundaryLegs (oneLongThetaInc 2 2) A) =
      evalSubTNK (oneLongThetaInc 2 2) T₁ A (boundaryLegs (oneLongThetaInc 2 2) A))
    (hStep : checkWordStep eq f g s t = true) :
    wordStateVal T₀ T₁ JA JB JC JD s = wordStateVal T₀ T₁ JA JB JC JD t := by
  have hEqAB : eq = true → Matrix.of (t322A T₀) * Matrix.of (t322B T₀) =
      Matrix.of (t322A T₁) * Matrix.of (t322B T₁) := by
    intro heq
    have hP := hPrem longPairScope (by simp [theta322Prem, heq])
    ext x0 x2
    let b : LegAssign Dom (boundaryLegs (oneLongThetaInc 2 2) longPairScope) :=
      fun ⟨leg, hleg⟩ =>
        if h0 : leg = .longWire 0 then h0 ▸ x0
        else if h2 : leg = .longWire 2 then h2 ▸ x2
        else False.elim (by rw [boundaryLegs_longPairScope] at hleg; simp [h0, h2] at hleg)
    have hE := congrFun hP b
    rw [evalSubTNK_longPairScope, evalSubTNK_longPairScope] at hE
    have hne : (OneLongLeg.longWire 2 : OneLongLeg 2 2) ≠ .longWire 0 := by decide
    simpa [b, hne, Matrix.mul_apply] using hE
  unfold checkWordStep at hStep
  by_cases hst : s < 16384 ∧ t < 16384
  · have hstB : (s < 16384 && t < 16384) = true := by simp [hst.1, hst.2]
    simp only [hstB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
    set us := s &&& 63; set c0s := (s >>> 6) &&& 7; set c1s := (s >>> 9) &&& 7; set hs := (s >>> 12) &&& 3
    set ut := t &&& 63; set c0t := (t >>> 6) &&& 7; set c1t := (t >>> 9) &&& 7; set ht := (t >>> 12) &&& 3
    by_cases hu : us < 36 ∧ ut < 36
    · have huB : (us < 36 && ut < 36) = true := by simp [hu.1, hu.2]
      simp only [huB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
      set dh := hs ^^^ ht with hdh_def
      have hHs0 : hs.testBit 0 = s.testBit 12 := by simp [hs]
      have hHs1 : hs.testBit 1 = s.testBit 13 := by
        have h31 : (3 : Nat).testBit 1 = true := by decide
        simp [hs, Nat.testBit_and, Nat.testBit_shiftRight, h31]
      have hHt0 : ht.testBit 0 = t.testBit 12 := by simp [ht]
      have hHt1 : ht.testBit 1 = t.testBit 13 := by
        have h31 : (3 : Nat).testBit 1 = true := by decide
        simp [ht, Nat.testBit_and, Nat.testBit_shiftRight, h31]
      by_cases hdh0 : dh = 0
      · simp only [hdh0, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hStep
        rcases hStep with ⟨⟨hc0, hc1⟩, hrew⟩
        have h12 : t.testBit 12 = s.testBit 12 := by
          have hb := congrArg (fun n => n.testBit 0) hdh0
          rw [hdh_def, Nat.testBit_xor, hHs0, hHt0, Nat.zero_testBit] at hb
          revert hb; cases s.testBit 12 <;> cases t.testBit 12 <;> decide
        have h13 : t.testBit 13 = s.testBit 13 := by
          have hb := congrArg (fun n => n.testBit 1) hdh0
          rw [hdh_def, Nat.testBit_xor, hHs1, hHt1, Nat.zero_testBit] at hb
          revert hb; cases s.testBit 13 <;> cases t.testBit 13 <;> decide
        have hLW := longRewrite_sound T₀ T₁ JA JB hGenA hGenB eq hEqAB hu.1 hu.2 hrew
        dsimp only [us, ut, c0s, c0t, c1s, c1t] at hc0 hc1 hLW
        unfold wordStateVal; rw [h12, h13, hc0, hc1, hLW]
      · simp only [hdh0, beq_iff_eq, ↓reduceIte] at hStep
        by_cases hdh12 : dh = 1 ∨ dh = 2
        · have hdhB : (dh == 1 || dh == 2) = true := by
            rcases hdh12 with h1 | h2
            · simp [h1]
            · simp [h2]
          simp only [hdhB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
          set side := dh - 1; set wNat := (hs >>> side) &&& 1; set sh := 2 * side
          let checkShort (a b : Nat) : Option Nat :=
            if a = b then some 0
            else if (((a >>> sh) &&& 1) == wNat) &&
                    ((a ^^^ b) == (1 <<< sh) || ((a ^^^ b) == 7 && (a == 0 || a == 7))) then some 1
            else none
          have hStep' : (match checkShort c0s c0t, checkShort c1s c1t with
            | some m0, some m1 =>
              let menu := if side = 1 then g else f
              let okL (l : Nat) : Bool := (longStarFlip side l wNat us == some ut) && menu.testBit (4 * l + m0 + 2 * m1)
              okL 0 || okL 1 || okL 2
            | _, _ => false) = true := hStep
          cases hM0 : checkShort c0s c0t with | none => rw [hM0] at hStep'; simp at hStep' | some m0 =>
          cases hM1 : checkShort c1s c1t with | none => rw [hM0, hM1] at hStep'; simp at hStep' | some m1 =>
          rw [hM0, hM1] at hStep'; dsimp only at hStep'
          have hExL : ∃ l : Fin 3, longStarFlip side l.val wNat us = some ut ∧
              (if side = 1 then g else f).testBit (4 * l.val + m0 + 2 * m1) = true := by
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hStep'
            rcases hStep' with (⟨h0, hm0⟩ | ⟨h1, hm1⟩) | ⟨h2, hm2⟩
            · exact ⟨0, h0, hm0⟩
            · exact ⟨1, h1, hm1⟩
            · exact ⟨2, h2, hm2⟩
          rcases hExL with ⟨l, hFlipL, hMenuBit⟩
          have hm0B : m0 = 0 ∨ m0 = 1 := by
            dsimp only [checkShort] at hM0
            split_ifs at hM0
            · exact Or.inl (Option.some.inj hM0).symm
            · exact Or.inr (Option.some.inj hM0).symm
          have hm1B : m1 = 0 ∨ m1 = 1 := by
            dsimp only [checkShort] at hM1
            split_ifs at hM1
            · exact Or.inl (Option.some.inj hM1).symm
            · exact Or.inr (Option.some.inj hM1).symm
          let U : Finset (Fin 2) := shortFinset (m0 + 2 * m1)
          have hJlt : 4 * l.val + m0 + 2 * m1 < 12 := by rcases hm0B with rfl | rfl <;> rcases hm1B with rfl | rfl <;> omega
          have hDiv : (4 * l.val + m0 + 2 * m1) / 4 = l.val := by rcases hm0B with rfl | rfl <;> rcases hm1B with rfl | rfl <;> omega
          have hMod : (4 * l.val + m0 + 2 * m1) % 4 = m0 + 2 * m1 := by rcases hm0B with rfl | rfl <;> rcases hm1B with rfl | rfl <;> omega
          have h0Mem : (0 : Fin 2) ∈ U ↔ m0 = 1 := by
            rcases hm0B with rfl | rfl <;> rcases hm1B with rfl | rfl <;> decide
          have h1Mem : (1 : Fin 2) ∈ U ↔ m1 = 1 := by
            rcases hm0B with rfl | rfl <;> rcases hm1B with rfl | rfl <;> decide
          have hc0Lt : c0s < 8 ∧ c0t < 8 := ⟨Nat.lt_succ_of_le Nat.and_le_right, Nat.lt_succ_of_le Nat.and_le_right⟩
          have hc1Lt : c1s < 8 ∧ c1t < 8 := ⟨Nat.lt_succ_of_le Nat.and_le_right, Nat.lt_succ_of_le Nat.and_le_right⟩
          rcases hdh12 with hdh1 | hdh2
          · -- Source star step (`side = 0`, `sh = 0`)
            have hSide0 : side = 0 := by omega
            have hSh0 : sh = 0 := by omega
            have h12 : t.testBit 12 = !(s.testBit 12) := by
              have hb := congrArg (fun n => n.testBit 0) hdh1
              rw [hdh_def, Nat.testBit_xor, hHs0, hHt0] at hb
              have h10 : (1 : Nat).testBit 0 = true := by decide
              rw [h10] at hb; revert hb; cases s.testBit 12 <;> cases t.testBit 12 <;> decide
            have h13 : t.testBit 13 = s.testBit 13 := by
              have hb := congrArg (fun n => n.testBit 1) hdh1
              rw [hdh_def, Nat.testBit_xor, hHs1, hHt1] at hb
              have h11 : (1 : Nat).testBit 1 = false := by decide
              rw [h11] at hb; revert hb; cases s.testBit 13 <;> cases t.testBit 13 <;> decide
            have hwEq : wNat = if s.testBit 12 then 1 else 0 := by
              dsimp only [wNat]; rw [hSide0, and_one_eq_ite_testBit, hHs0]
            have hPremU : evalSubTNK (oneLongThetaInc 2 2) T₀ (srcPrefixScope l U)
                (boundaryLegs (oneLongThetaInc 2 2) (srcPrefixScope l U)) =
                evalSubTNK (oneLongThetaInc 2 2) T₁ (srcPrefixScope l U)
                (boundaryLegs (oneLongThetaInc 2 2) (srcPrefixScope l U)) := by
              apply hPrem; simp only [theta322Prem, Finset.mem_union, Finset.mem_image,
                Finset.mem_filter, Finset.mem_range]
              refine Or.inl (Or.inl ⟨4 * l.val + m0 + 2 * m1, ⟨hJlt, by simpa [hSide0] using hMenuBit⟩, ?_⟩)
              unfold srcMaskScope; simp only [hDiv, hMod, show min l.val 2 = l.val by omega]; rfl
            rcases longStarFlip_factor_src T₀ T₁ JA JB l (s.testBit 12) us ut hu.1 hu.2
              (by simpa [hSide0, hwEq] using hFlipL) with ⟨RL, hFacL⟩
            -- Build short factorizations RC and RD
            have hExC : ∃ RC : Dom (srcShortLeg U 0) → Dom (.shortOut 0) → K,
                ∀ (c : Bool) c0 c1, (if c == s.testBit 12 then shortWord (fun b => t322C (if b then T₁ else T₀)) JC c0s c0 c1
                  else shortWord (fun b => t322C (if b then T₁ else T₀)) JC c0t c0 c1) =
                  ∑ bc : Dom (srcShortLeg U 0),
                    (if h0 : (0 : Fin 2) ∈ U then t322C (if c then T₁ else T₀) c0 (cast (by simp [srcShortLeg, h0]) bc)
                     else if c0 = cast (by simp [srcShortLeg, h0]) bc then 1 else 0) * RC bc c1 := by
              by_cases h0 : (0 : Fin 2) ∈ U
              · have hm01 : m0 = 1 := h0Mem.mp h0
                dsimp only [checkShort] at hM0
                have hne : c0s ≠ c0t := fun h => by simp [h, hm01] at hM0
                simp only [hne, ↓reduceIte] at hM0
                by_cases hcond : ((((c0s >>> sh) &&& 1) == wNat) &&
                    ((c0s ^^^ c0t) == (1 <<< sh) || ((c0s ^^^ c0t) == 7 && (c0s == 0 || c0s == 7)))) = true
                · have hcond' := Bool.and_eq_true_iff.mp hcond
                  have hF := shortWord_factor_src (fun b => t322C (if b then T₁ else T₀)) JC hGenC
                    c0s c0t hc0Lt.1 hc0Lt.2 (s.testBit 12) hne (by simpa [hSh0, hwEq] using hcond'.1)
                    (by simpa [hSh0] using hcond'.2)
                  refine ⟨fun bc c1 => (if c0s ^^^ c0t == 7 then (if cast (by simp [srcShortLeg, h0]) bc = c1 then 1 else 0)
                    else (JC (c0s.testBit 1) * Matrix.of (t322C (if c0s.testBit 2 then T₁ else T₀)))
                      (cast (by simp [srcShortLeg, h0]) bc) c1), fun c c0 c1 => ?_⟩
                  rw [hF c c0 c1]
                  let eB : Dom (srcShortLeg U 0) ≃ Dom (.shortOut 0) := Equiv.cast (by simp [srcShortLeg, h0])
                  rw [← Equiv.sum_comp eB]
                  refine Finset.sum_congr rfl fun bc _ => by
                    simp only [h0, ↓reduceDIte, eB, Equiv.cast_apply]; rfl
                · rw [Bool.eq_false_iff.mpr hcond] at hM0; simp at hM0
              · have hm00 : m0 = 0 := hm0B.resolve_right (fun h1 => h0 (h0Mem.mpr h1))
                have hEqC : c0s = c0t := by
                  dsimp only [checkShort] at hM0; by_cases h : c0s = c0t
                  · exact h
                  · simp only [h, ↓reduceIte] at hM0; split_ifs at hM0; simp [hm00] at hM0
                refine ⟨fun bc c1 => shortWord (fun b => t322C (if b then T₁ else T₀)) JC c0s
                  (cast (by simp [srcShortLeg, h0]) bc) c1, fun c c0 c1 => ?_⟩
                rw [hEqC]; simp only [ite_self, h0, ↓reduceDIte]
                let eB : Dom (.shortIn 0) ≃ Dom (srcShortLeg U 0) := Equiv.cast (by simp [srcShortLeg, h0])
                rw [← Equiv.sum_comp eB]
                have hCst : ∀ z : Dom (.shortIn 0), cast (by simp [srcShortLeg, h0]) (eB z) = z :=
                  fun z => by dsimp [eB]; simp
                simp [hCst, Finset.sum_ite_eq]
            have hExD : ∃ RD : Dom (srcShortLeg U 1) → Dom (.shortOut 1) → K,
                ∀ (c : Bool) d0 d1, (if c == s.testBit 12 then shortWord (fun b => t322D (if b then T₁ else T₀)) JD c1s d0 d1
                  else shortWord (fun b => t322D (if b then T₁ else T₀)) JD c1t d0 d1) =
                  ∑ bd : Dom (srcShortLeg U 1),
                    (if h1 : (1 : Fin 2) ∈ U then t322D (if c then T₁ else T₀) d0 (cast (by simp [srcShortLeg, h1]) bd)
                     else if d0 = cast (by simp [srcShortLeg, h1]) bd then 1 else 0) * RD bd d1 := by
              by_cases h1 : (1 : Fin 2) ∈ U
              · have hm11 : m1 = 1 := h1Mem.mp h1
                dsimp only [checkShort] at hM1
                have hne : c1s ≠ c1t := fun h => by simp [h, hm11] at hM1
                simp only [hne, ↓reduceIte] at hM1
                by_cases hcond : ((((c1s >>> sh) &&& 1) == wNat) &&
                    ((c1s ^^^ c1t) == (1 <<< sh) || ((c1s ^^^ c1t) == 7 && (c1s == 0 || c1s == 7)))) = true
                · have hcond' := Bool.and_eq_true_iff.mp hcond
                  have hF := shortWord_factor_src (fun b => t322D (if b then T₁ else T₀)) JD hGenD
                    c1s c1t hc1Lt.1 hc1Lt.2 (s.testBit 12) hne (by simpa [hSh0, hwEq] using hcond'.1)
                    (by simpa [hSh0] using hcond'.2)
                  refine ⟨fun bd d1 => (if c1s ^^^ c1t == 7 then (if cast (by simp [srcShortLeg, h1]) bd = d1 then 1 else 0)
                    else (JD (c1s.testBit 1) * Matrix.of (t322D (if c1s.testBit 2 then T₁ else T₀)))
                      (cast (by simp [srcShortLeg, h1]) bd) d1), fun c d0 d1 => ?_⟩
                  rw [hF c d0 d1]
                  let eB : Dom (srcShortLeg U 1) ≃ Dom (.shortOut 1) := Equiv.cast (by simp [srcShortLeg, h1])
                  rw [← Equiv.sum_comp eB]
                  refine Finset.sum_congr rfl fun bd _ => by
                    simp only [h1, ↓reduceDIte, eB, Equiv.cast_apply]; rfl
                · rw [Bool.eq_false_iff.mpr hcond] at hM1; simp at hM1
              · have hm10 : m1 = 0 := hm1B.resolve_right (fun h1' => h1 (h1Mem.mpr h1'))
                have hEqD : c1s = c1t := by
                  dsimp only [checkShort] at hM1; by_cases h : c1s = c1t
                  · exact h
                  · simp only [h, ↓reduceIte] at hM1; split_ifs at hM1; simp [hm10] at hM1
                refine ⟨fun bd d1 => shortWord (fun b => t322D (if b then T₁ else T₀)) JD c1s
                  (cast (by simp [srcShortLeg, h1]) bd) d1, fun c d0 d1 => ?_⟩
                rw [hEqD]; simp only [ite_self, h1, ↓reduceDIte]
                let eB : Dom (.shortIn 1) ≃ Dom (srcShortLeg U 1) := Equiv.cast (by simp [srcShortLeg, h1])
                rw [← Equiv.sum_comp eB]
                have hCst : ∀ z : Dom (.shortIn 1), cast (by simp [srcShortLeg, h1]) (eB z) = z :=
                  fun z => by dsimp [eB]; simp
                simp [hCst, Finset.sum_ite_eq]
            rcases hExC with ⟨RC, hFacC⟩; rcases hExD with ⟨RD, hFacD⟩
            unfold wordStateVal; rw [h12, h13]
            exact srcStarStep_eq T₀ T₁ l U (s.testBit 12) hPremU _ _ _ RL _ _ RC _ _ RD hFacL hFacC hFacD
          · -- Sink star step (`side = 1`, `sh = 2`)
            have hSide1 : side = 1 := by omega
            have hSh2 : sh = 2 := by omega
            have h12 : t.testBit 12 = s.testBit 12 := by
              have hb := congrArg (fun n => n.testBit 0) hdh2
              rw [hdh_def, Nat.testBit_xor, hHs0, hHt0] at hb
              have h20 : (2 : Nat).testBit 0 = false := by decide
              rw [h20] at hb; revert hb; cases s.testBit 12 <;> cases t.testBit 12 <;> decide
            have h13 : t.testBit 13 = !(s.testBit 13) := by
              have hb := congrArg (fun n => n.testBit 1) hdh2
              rw [hdh_def, Nat.testBit_xor, hHs1, hHt1] at hb
              have h21 : (2 : Nat).testBit 1 = true := by decide
              rw [h21] at hb; revert hb; cases s.testBit 13 <;> cases t.testBit 13 <;> decide
            have hwEq : wNat = if s.testBit 13 then 1 else 0 := by
              dsimp only [wNat]; rw [hSide1, and_one_eq_ite_testBit, hHs1]
            let lSnk : Fin 3 := ⟨2 - l.val, by omega⟩
            have hPremU : evalSubTNK (oneLongThetaInc 2 2) T₀ (snkSuffixScope lSnk U)
                (boundaryLegs (oneLongThetaInc 2 2) (snkSuffixScope lSnk U)) =
                evalSubTNK (oneLongThetaInc 2 2) T₁ (snkSuffixScope lSnk U)
                (boundaryLegs (oneLongThetaInc 2 2) (snkSuffixScope lSnk U)) := by
              apply hPrem; simp only [theta322Prem, Finset.mem_union, Finset.mem_image,
                Finset.mem_filter, Finset.mem_range]
              refine Or.inl (Or.inr ⟨4 * l.val + m0 + 2 * m1, ⟨hJlt, by simpa [hSide1] using hMenuBit⟩, ?_⟩)
              unfold snkMaskScope; simp only [hDiv, hMod, show min l.val 2 = l.val by omega]; rfl
            rcases longStarFlip_factor_snk T₀ T₁ JA JB l (s.testBit 13) us ut hu.1 hu.2
              (by simpa [hSide1, hwEq] using hFlipL) with ⟨LL, hFacL⟩
            have hExC : ∃ LC : Dom (.shortIn 0) → Dom (snkShortLeg U 0) → K,
                ∀ (c : Bool) c0 c1, (if c == s.testBit 13 then shortWord (fun b => t322C (if b then T₁ else T₀)) JC c0s c0 c1
                  else shortWord (fun b => t322C (if b then T₁ else T₀)) JC c0t c0 c1) =
                  ∑ bc : Dom (snkShortLeg U 0), LC c0 bc *
                    (if h0 : (0 : Fin 2) ∈ U then t322C (if c then T₁ else T₀) (cast (by simp [snkShortLeg, h0]) bc) c1
                     else if c1 = cast (by simp [snkShortLeg, h0]) bc then 1 else 0) := by
              by_cases h0 : (0 : Fin 2) ∈ U
              · have hm01 : m0 = 1 := h0Mem.mp h0
                dsimp only [checkShort] at hM0
                have hne : c0s ≠ c0t := fun h => by simp [h, hm01] at hM0
                simp only [hne, ↓reduceIte] at hM0
                by_cases hcond : ((((c0s >>> sh) &&& 1) == wNat) &&
                    ((c0s ^^^ c0t) == (1 <<< sh) || ((c0s ^^^ c0t) == 7 && (c0s == 0 || c0s == 7)))) = true
                · have hcond' := Bool.and_eq_true_iff.mp hcond
                  have hF := shortWord_factor_snk (fun b => t322C (if b then T₁ else T₀)) JC hGenC
                    c0s c0t hc0Lt.1 hc0Lt.2 (s.testBit 13) hne (by simpa [hSh2, hwEq] using hcond'.1)
                    (by simpa [hSh2] using hcond'.2)
                  refine ⟨fun c0 bc => (if c0s ^^^ c0t == 7 then (if c0 = cast (by simp [snkShortLeg, h0]) bc then 1 else 0)
                    else (Matrix.of (t322C (if c0s.testBit 0 then T₁ else T₀)) * JC (c0s.testBit 1))
                      c0 (cast (by simp [snkShortLeg, h0]) bc)), fun c c0 c1 => ?_⟩
                  rw [hF c c0 c1]
                  let eB : Dom (snkShortLeg U 0) ≃ Dom (.shortIn 0) := Equiv.cast (by simp [snkShortLeg, h0])
                  rw [← Equiv.sum_comp eB]
                  refine Finset.sum_congr rfl fun bc _ => by
                    simp only [h0, ↓reduceDIte, eB, Equiv.cast_apply]; rfl
                · rw [Bool.eq_false_iff.mpr hcond] at hM0; simp at hM0
              · have hm00 : m0 = 0 := hm0B.resolve_right (fun h1 => h0 (h0Mem.mpr h1))
                have hEqC : c0s = c0t := by
                  dsimp only [checkShort] at hM0; by_cases h : c0s = c0t
                  · exact h
                  · simp only [h, ↓reduceIte] at hM0; split_ifs at hM0; simp [hm00] at hM0
                refine ⟨fun c0 bc => shortWord (fun b => t322C (if b then T₁ else T₀)) JC c0s
                  c0 (cast (by simp [snkShortLeg, h0]) bc), fun c c0 c1 => ?_⟩
                rw [hEqC]; simp only [ite_self, h0, ↓reduceDIte]
                let eB : Dom (.shortOut 0) ≃ Dom (snkShortLeg U 0) := Equiv.cast (by simp [snkShortLeg, h0])
                rw [← Equiv.sum_comp eB]
                have hCst : ∀ z : Dom (.shortOut 0), cast (by simp [snkShortLeg, h0]) (eB z) = z :=
                  fun z => by dsimp [eB]; simp
                simp [hCst, Finset.sum_ite_eq]
            have hExD : ∃ LD : Dom (.shortIn 1) → Dom (snkShortLeg U 1) → K,
                ∀ (c : Bool) d0 d1, (if c == s.testBit 13 then shortWord (fun b => t322D (if b then T₁ else T₀)) JD c1s d0 d1
                  else shortWord (fun b => t322D (if b then T₁ else T₀)) JD c1t d0 d1) =
                  ∑ bd : Dom (snkShortLeg U 1), LD d0 bd *
                    (if h1 : (1 : Fin 2) ∈ U then t322D (if c then T₁ else T₀) (cast (by simp [snkShortLeg, h1]) bd) d1
                     else if d1 = cast (by simp [snkShortLeg, h1]) bd then 1 else 0) := by
              by_cases h1 : (1 : Fin 2) ∈ U
              · have hm11 : m1 = 1 := h1Mem.mp h1
                dsimp only [checkShort] at hM1
                have hne : c1s ≠ c1t := fun h => by simp [h, hm11] at hM1
                simp only [hne, ↓reduceIte] at hM1
                by_cases hcond : ((((c1s >>> sh) &&& 1) == wNat) &&
                    ((c1s ^^^ c1t) == (1 <<< sh) || ((c1s ^^^ c1t) == 7 && (c1s == 0 || c1s == 7)))) = true
                · have hcond' := Bool.and_eq_true_iff.mp hcond
                  have hF := shortWord_factor_snk (fun b => t322D (if b then T₁ else T₀)) JD hGenD
                    c1s c1t hc1Lt.1 hc1Lt.2 (s.testBit 13) hne (by simpa [hSh2, hwEq] using hcond'.1)
                    (by simpa [hSh2] using hcond'.2)
                  refine ⟨fun d0 bd => (if c1s ^^^ c1t == 7 then (if d0 = cast (by simp [snkShortLeg, h1]) bd then 1 else 0)
                    else (Matrix.of (t322D (if c1s.testBit 0 then T₁ else T₀)) * JD (c1s.testBit 1))
                      d0 (cast (by simp [snkShortLeg, h1]) bd)), fun c d0 d1 => ?_⟩
                  rw [hF c d0 d1]
                  let eB : Dom (snkShortLeg U 1) ≃ Dom (.shortIn 1) := Equiv.cast (by simp [snkShortLeg, h1])
                  rw [← Equiv.sum_comp eB]
                  refine Finset.sum_congr rfl fun bd _ => by
                    simp only [h1, ↓reduceDIte, eB, Equiv.cast_apply]; rfl
                · rw [Bool.eq_false_iff.mpr hcond] at hM1; simp at hM1
              · have hm10 : m1 = 0 := hm1B.resolve_right (fun h1' => h1 (h1Mem.mpr h1'))
                have hEqD : c1s = c1t := by
                  dsimp only [checkShort] at hM1; by_cases h : c1s = c1t
                  · exact h
                  · simp only [h, ↓reduceIte] at hM1; split_ifs at hM1; simp [hm10] at hM1
                refine ⟨fun d0 bd => shortWord (fun b => t322D (if b then T₁ else T₀)) JD c1s
                  d0 (cast (by simp [snkShortLeg, h1]) bd), fun c d0 d1 => ?_⟩
                rw [hEqD]; simp only [ite_self, h1, ↓reduceDIte]
                let eB : Dom (.shortOut 1) ≃ Dom (snkShortLeg U 1) := Equiv.cast (by simp [snkShortLeg, h1])
                rw [← Equiv.sum_comp eB]
                have hCst : ∀ z : Dom (.shortOut 1), cast (by simp [snkShortLeg, h1]) (eB z) = z :=
                  fun z => by dsimp [eB]; simp
                simp [hCst, Finset.sum_ite_eq]
            rcases hExC with ⟨LC, hFacC⟩; rcases hExD with ⟨LD, hFacD⟩
            unfold wordStateVal; rw [h12, h13]
            exact snkStarStep_eq T₀ T₁ lSnk U (s.testBit 13) hPremU _ _ _ LL _ _ LC _ _ LD hFacL hFacC hFacD
        · have hdhF : (dh == 1 || dh == 2) = false := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            exact ⟨fun h1 => hdh12 (Or.inl h1), fun h2 => hdh12 (Or.inr h2)⟩
          simp [hdhF] at hStep
    · have huF : (us < 36 && ut < 36) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
      simp [huF] at hStep
  · have hstF : (s < 16384 && t < 16384) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
    simp [hstF] at hStep

/-- **Field-Polymorphic Soundness of the Unified Word-Path Engine (`checkWordPath_sound`):**
Covers ALL positive cases (tilings, elementary color flips, and typed inner-inverse path words,
both with and without observed `BA`) over EVERY field `K` and arbitrary rectangular/singular maps! -/
theorem checkWordPath_sound {K : Type} [Field K] {eq : Bool} {f g : Nat} {path : List Nat}
    (h : checkWordPath eq f g path = true) :
    HyperTNEntailsK K (oneLongThetaInc 2 2)
      (exactPremSet (oneLongThetaInc 2 2) (theta322Prem eq f g)) := by
  rw [hyperTNEntailsK_exactPremSet_iff]
  intro Dom _ _ T₀ T₁ hPrem
  have hExA : ∀ c : Bool, ∃ G : Matrix (Dom (.longWire 1)) (Dom (.longWire 0)) K,
      Matrix.of (t322A (if c then T₁ else T₀)) * G * Matrix.of (t322A (if c then T₁ else T₀)) =
      Matrix.of (t322A (if c then T₁ else T₀)) :=
    fun c => exists_generalized_inverse_field (Matrix.of (t322A (if c then T₁ else T₀)))
  have hExB : ∀ c : Bool, ∃ G : Matrix (Dom (.longWire 2)) (Dom (.longWire 1)) K,
      Matrix.of (t322B (if c then T₁ else T₀)) * G * Matrix.of (t322B (if c then T₁ else T₀)) =
      Matrix.of (t322B (if c then T₁ else T₀)) :=
    fun c => exists_generalized_inverse_field (Matrix.of (t322B (if c then T₁ else T₀)))
  have hExC : ∀ c : Bool, ∃ G : Matrix (Dom (.shortOut 0)) (Dom (.shortIn 0)) K,
      Matrix.of (t322C (if c then T₁ else T₀)) * G * Matrix.of (t322C (if c then T₁ else T₀)) =
      Matrix.of (t322C (if c then T₁ else T₀)) :=
    fun c => exists_generalized_inverse_field (Matrix.of (t322C (if c then T₁ else T₀)))
  have hExD : ∀ c : Bool, ∃ G : Matrix (Dom (.shortOut 1)) (Dom (.shortIn 1)) K,
      Matrix.of (t322D (if c then T₁ else T₀)) * G * Matrix.of (t322D (if c then T₁ else T₀)) =
      Matrix.of (t322D (if c then T₁ else T₀)) :=
    fun c => exists_generalized_inverse_field (Matrix.of (t322D (if c then T₁ else T₀)))
  let JA := fun c => (hExA c).choose; have hGenA := fun c => (hExA c).choose_spec
  let JB := fun c => (hExB c).choose; have hGenB := fun c => (hExB c).choose_spec
  let JC := fun c => (hExC c).choose; have hGenC := fun c => (hExC c).choose_spec
  let JD := fun c => (hExD c).choose; have hGenD := fun c => (hExD c).choose_spec
  have hAux : ∀ (p : List Nat) (curr : Nat),
      checkWordPathAux eq f g curr p = true →
      wordStateVal T₀ T₁ JA JB JC JD curr = wordStateVal T₀ T₁ JA JB JC JD 16323 := by
    intro p; induction p with
    | nil => intro curr hp; simp only [checkWordPathAux, beq_iff_eq] at hp; rw [hp]
    | cons t rest ih =>
      intro curr hp; simp only [checkWordPathAux, Bool.and_eq_true] at hp
      exact (checkWordStep_preserves T₀ T₁ JA JB JC JD hGenA hGenB hGenC hGenD hPrem hp.1).trans (ih t hp.2)
  have hVal0 : wordStateVal T₀ T₁ JA JB JC JD 0 = evalFullTNK (oneLongThetaInc 2 2) T₀ ∅ emptyLegAssign := by
    rw [evalFullTNK_theta322]; unfold wordStateVal
    refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x2 _ =>
      Finset.sum_congr rfl fun c0 _ => Finset.sum_congr rfl fun c1 _ =>
      Finset.sum_congr rfl fun d0 _ => Finset.sum_congr rfl fun d1 _ => ?_
    simp only [Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, Nat.zero_and, Nat.zero_shiftRight]
    have hL : longWord T₀ T₁ JA JB 0 x0 x2 = ∑ x1, t322A T₀ x0 x1 * t322B T₀ x1 x2 := by
      simp [longWord, Matrix.mul_apply]
    have hC : shortWord (fun c => t322C (if c then T₁ else T₀)) JC 0 c0 c1 = t322C T₀ c0 c1 := by
      simpa [shortWord] using congrFun (congrFun (hGenC false) c0) c1
    have hD : shortWord (fun c => t322D (if c then T₁ else T₀)) JD 0 d0 d1 = t322D T₀ d0 d1 := by
      simpa [shortWord] using congrFun (congrFun (hGenD false) d0) d1
    rw [hL, hC, hD]
  have hVal1 : wordStateVal T₀ T₁ JA JB JC JD 16323 = evalFullTNK (oneLongThetaInc 2 2) T₁ ∅ emptyLegAssign := by
    rw [evalFullTNK_theta322]; unfold wordStateVal
    have hb : (16323 : Nat).testBit 12 = true ∧ (16323 : Nat).testBit 13 = true ∧
        ((16323 : Nat) &&& 63) = 3 ∧ (((16323 : Nat) >>> 6) &&& 7) = 7 ∧
        (((16323 : Nat) >>> 9) &&& 7) = 7 := by decide
    have h3 : (3 : Nat).testBit 0 = true ∧ (3 : Nat).testBit 1 = true := by decide
    have h7 : (7 : Nat).testBit 0 = true ∧ (7 : Nat).testBit 1 = true ∧ (7 : Nat).testBit 2 = true := by decide
    refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x2 _ =>
      Finset.sum_congr rfl fun c0 _ => Finset.sum_congr rfl fun c1 _ =>
      Finset.sum_congr rfl fun d0 _ => Finset.sum_congr rfl fun d1 _ => ?_
    simp only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2, ↓reduceIte]
    have hL : longWord T₀ T₁ JA JB 3 x0 x2 = ∑ x1, t322A T₁ x0 x1 * t322B T₁ x1 x2 := by
      simp [longWord, h3, Matrix.mul_apply]
    have hC : shortWord (fun c => t322C (if c then T₁ else T₀)) JC 7 c0 c1 = t322C T₁ c0 c1 := by
      simpa [shortWord, h7] using congrFun (congrFun (hGenC true) c0) c1
    have hD : shortWord (fun c => t322D (if c then T₁ else T₀)) JD 7 d0 d1 = t322D T₁ d0 d1 := by
      simpa [shortWord, h7] using congrFun (congrFun (hGenD true) d0) d1
    rw [hL, hC, hD]
  funext x
  have hx : x = emptyLegAssign := funext fun l => False.elim (Finset.notMem_empty l.1 l.2)
  rw [hx, ← hVal0, ← hVal1]; exact hAux path 0 h

end PositiveWordEngine

section NegativeWitnesses

/-! ### 3a. Modular Scalar Characters (`q ∈ {2, 3, 4}`) & Realification -/

def charSiteMask (j h : Nat) : Nat :=
  let l := j / 4
  (j % 4) ||| (if 1 ≤ l then (if h == 1 then 8 else 4) else 0) |||
    (if l == 2 then (if h == 1 then 4 else 8) else 0)

def charScopeSum (q a b c e j h : Nat) : Nat :=
  let bits := charSiteMask j h
  ((if bits.testBit 0 then a else 0) + (if bits.testBit 1 then b else 0) +
   (if bits.testBit 2 then c else 0) + (if bits.testBit 3 then e else 0)) % q

def checkCharCert (eq : Bool) (f g q a b c e l r : Nat) : Bool :=
  (f < 4096) && (g < 4096) && (2 ≤ q) && (q ≤ 4) &&
  (a < q) && (b < q) && (c < q) && (e < q) && (l < q) && (r < q) &&
  (!eq || ((c + e) % q == 0)) &&
  ((List.range 12).all fun j => !f.testBit j || (charScopeSum q a b c e j 0 == l)) &&
  ((List.range 12).all fun j => !g.testBit j || (charScopeSum q a b c e j 1 == r)) &&
  ((l + r) % q != (a + b + c + e) % q)

/-- **Complex `d = 1` Soundness of Modular Character Certificates (`checkCharCert_sound_complex`).** -/
theorem checkCharCert_sound_complex {eq : Bool} {f g q a b c e l r : Nat}
    (hCert : checkCharCert eq f g q a b c e l r = true) :
    TwinLE ℂ (oneLongThetaInc 2 2) (theta322Prem eq f g) 1 := by
  unfold checkCharCert at hCert
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    beq_iff_eq, bne_iff_ne, List.all_eq_true, List.mem_range] at hCert
  rcases hCert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hq2⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hlq⟩, hrq⟩, hEqCE⟩, hOkF⟩, hOkG⟩, hDiff⟩
  have hqPos : 0 < q := by omega
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (q : ℂ)) with hζ_def
  have hζPow : ∀ n : ℕ, ζ ^ n = Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I / (q : ℂ))) :=
    fun n => by rw [hζ_def, ← Complex.exp_nat_mul]
  have hζq : ζ ^ q = 1 := by
    rw [hζPow]
    have harg : (q : ℂ) * (2 * Real.pi * Complex.I / (q : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hqC]
    rw [harg]; exact Complex.exp_two_pi_mul_I
  have hζMod : ∀ n : ℕ, ζ ^ (n % q) = ζ ^ n := fun n => by
    conv_rhs => rw [← Nat.div_add_mod n q, pow_add, pow_mul, hζq, one_pow, one_mul]
  have hζEqOne : ∀ n : ℕ, ζ ^ n = 1 → n % q = 0 := by
    intro n hn; rw [hζPow, Complex.exp_eq_one_iff] at hn; rcases hn with ⟨k, hk⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hdiv : (n : ℂ) / (q : ℂ) = (k : ℂ) := by
      apply mul_left_cancel₀ hpi
      have hEq : 2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) / (q : ℂ)) =
          (n : ℂ) * (2 * Real.pi * Complex.I / (q : ℂ)) := by ring
      rw [hEq, hk]; ring
    have hZ : ((n : ℤ) : ℂ) = (((q : ℤ) * k : ℤ) : ℂ) := by
      push_cast; rw [(div_eq_iff hqC).mp hdiv]; ring
    exact Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd.mp ⟨k, Int.cast_injective hZ⟩)
  let wt : OneLongSite 2 2 → Nat
    | .src => q - l
    | .snk => q - r
    | .long ⟨0, _⟩ => c
    | .long ⟨1, _⟩ => e
    | .short ⟨0, _⟩ => a
    | .short ⟨1, _⟩ => b
  let T₀ : ∀ s : OneLongSite 2 2, HNTensorK ℂ (fun _ : OneLongLeg 2 2 => PUnit) (oneLongThetaInc 2 2 s) :=
    fun _ _ => 1
  let T₁ : ∀ s : OneLongSite 2 2, HNTensorK ℂ (fun _ : OneLongLeg 2 2 => PUnit) (oneLongThetaInc 2 2 s) :=
    fun s _ => ζ ^ (wt s)
  have hSrcDec : ∀ j : Fin 12,
      srcMaskScope j.val =
        insert .src
          ((if (charSiteMask j.val 0).testBit 0 then {.short 0} else ∅) ∪
           (if (charSiteMask j.val 0).testBit 1 then {.short 1} else ∅) ∪
           (if (charSiteMask j.val 0).testBit 2 then {.long 0} else ∅) ∪
           (if (charSiteMask j.val 0).testBit 3 then {.long 1} else ∅)) := by decide
  have hSnkDec : ∀ j : Fin 12,
      snkMaskScope j.val =
        insert .snk
          ((if (charSiteMask j.val 1).testBit 0 then {.short 0} else ∅) ∪
           (if (charSiteMask j.val 1).testBit 1 then {.short 1} else ∅) ∪
           (if (charSiteMask j.val 1).testBit 2 then {.long 0} else ∅) ∪
           (if (charSiteMask j.val 1).testBit 3 then {.long 1} else ∅)) := by decide
  have hSrcMask : ∀ j : Fin 12,
      (∑ s ∈ srcMaskScope j.val, wt s) =
        (q - l) + (if (charSiteMask j.val 0).testBit 0 then a else 0) +
        (if (charSiteMask j.val 0).testBit 1 then b else 0) +
        (if (charSiteMask j.val 0).testBit 2 then c else 0) +
        (if (charSiteMask j.val 0).testBit 3 then e else 0) := by
    intro j
    rw [hSrcDec j, Finset.sum_insert (by revert j; decide),
      Finset.sum_union (by revert j; decide), Finset.sum_union (by revert j; decide),
      Finset.sum_union (by revert j; decide)]
    have hS : ∀ (p : Bool) (x : OneLongSite 2 2),
        (∑ s ∈ (if p = true then ({x} : Finset (OneLongSite 2 2)) else ∅), wt s) =
          if p = true then wt x else 0 := fun p x => by cases p <;> simp
    rw [hS, hS, hS, hS]; simp only [wt]; omega
  have hSnkMask : ∀ j : Fin 12,
      (∑ s ∈ snkMaskScope j.val, wt s) =
        (q - r) + (if (charSiteMask j.val 1).testBit 0 then a else 0) +
        (if (charSiteMask j.val 1).testBit 1 then b else 0) +
        (if (charSiteMask j.val 1).testBit 2 then c else 0) +
        (if (charSiteMask j.val 1).testBit 3 then e else 0) := by
    intro j
    rw [hSnkDec j, Finset.sum_insert (by revert j; decide),
      Finset.sum_union (by revert j; decide), Finset.sum_union (by revert j; decide),
      Finset.sum_union (by revert j; decide)]
    have hS : ∀ (p : Bool) (x : OneLongSite 2 2),
        (∑ s ∈ (if p = true then ({x} : Finset (OneLongSite 2 2)) else ∅), wt s) =
          if p = true then wt x else 0 := fun p x => by cases p <;> simp
    rw [hS, hS, hS, hS]; simp only [wt]; omega
  refine ⟨fun _ => PUnit, inferInstance, inferInstance, fun _ => by simp, T₀, T₁, ?_, ?_⟩
  · intro A hA; funext x
    rw [evalSubTNK_dim1, evalSubTNK_dim1]
    simp only [T₀, T₁, Finset.prod_const_one, Finset.prod_pow_eq_pow_sum]
    rw [← hζMod]
    simp only [theta322Prem, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hA
    rcases hA with (⟨j, ⟨hj, hfb⟩, rfl⟩ | ⟨j, ⟨hj, hgb⟩, rfl⟩) | hPair
    · have hSum := hSrcMask ⟨j, hj⟩
      have hJ : charScopeSum q a b c e j 0 = l := (hOkF j hj).resolve_left (by simp [hfb])
      have hMod0 : (∑ s ∈ srcMaskScope j, wt s) % q = 0 := by
        rw [hSum, show (q - l) + (if (charSiteMask j 0).testBit 0 then a else 0) +
            (if (charSiteMask j 0).testBit 1 then b else 0) +
            (if (charSiteMask j 0).testBit 2 then c else 0) +
            (if (charSiteMask j 0).testBit 3 then e else 0) =
            (q - l) + ((if (charSiteMask j 0).testBit 0 then a else 0) +
              (if (charSiteMask j 0).testBit 1 then b else 0) +
              (if (charSiteMask j 0).testBit 2 then c else 0) +
              (if (charSiteMask j 0).testBit 3 then e else 0)) by omega]
        rw [Nat.add_mod]
        have hSc : ((if (charSiteMask j 0).testBit 0 then a else 0) +
            (if (charSiteMask j 0).testBit 1 then b else 0) +
            (if (charSiteMask j 0).testBit 2 then c else 0) +
            (if (charSiteMask j 0).testBit 3 then e else 0)) % q = l := hJ
        rw [hSc]
        by_cases hl0 : l = 0
        · simp [hl0]
        · rw [Nat.mod_eq_of_lt (by omega : q - l < q), show q - l + l = q by omega, Nat.mod_self]
      rw [hMod0, pow_zero]
    · have hSum := hSnkMask ⟨j, hj⟩
      have hJ : charScopeSum q a b c e j 1 = r := (hOkG j hj).resolve_left (by simp [hgb])
      have hMod0 : (∑ s ∈ snkMaskScope j, wt s) % q = 0 := by
        rw [hSum, show (q - r) + (if (charSiteMask j 1).testBit 0 then a else 0) +
            (if (charSiteMask j 1).testBit 1 then b else 0) +
            (if (charSiteMask j 1).testBit 2 then c else 0) +
            (if (charSiteMask j 1).testBit 3 then e else 0) =
            (q - r) + ((if (charSiteMask j 1).testBit 0 then a else 0) +
              (if (charSiteMask j 1).testBit 1 then b else 0) +
              (if (charSiteMask j 1).testBit 2 then c else 0) +
              (if (charSiteMask j 1).testBit 3 then e else 0)) by omega]
        rw [Nat.add_mod]
        have hSc : ((if (charSiteMask j 1).testBit 0 then a else 0) +
            (if (charSiteMask j 1).testBit 1 then b else 0) +
            (if (charSiteMask j 1).testBit 2 then c else 0) +
            (if (charSiteMask j 1).testBit 3 then e else 0)) % q = r := hJ
        rw [hSc]
        by_cases hr0 : r = 0
        · simp [hr0]
        · rw [Nat.mod_eq_of_lt (by omega : q - r < q), show q - r + r = q by omega, Nat.mod_self]
      rw [hMod0, pow_zero]
    · cases eq
      · simp at hPair
      · simp only [↓reduceIte, Finset.mem_singleton] at hPair; subst hPair
        have hCE0 : (c + e) % q = 0 := hEqCE.resolve_left (by decide)
        have hLp : longPairScope = {.long 0, .long 1} := by decide
        rw [hLp, Finset.sum_pair (by decide)]
        change (c + e) % q = _ at hCE0
        simp only [wt, hCE0, pow_zero]
  · rw [hnTensorK_empty_ne_iff]; unfold evalFullTNK
    rw [evalSubTNK_dim1, evalSubTNK_dim1]
    simp only [T₀, T₁, Finset.prod_const_one, prod_univ_oneLongSite22, wt]
    simp only [← pow_add]
    intro hEq; have h0 := hζEqOne _ hEq.symm; apply hDiff
    have hAdd : ((q - l) + (q - r) + c + e + a + b + (l + r)) % q = (l + r) % q := by
      rw [Nat.add_mod, h0, zero_add, Nat.mod_mod]
    have hCancel : (q - l) + (q - r) + c + e + a + b + (l + r) = (a + b + c + e) + q * 2 := by omega
    rw [hCancel, Nat.add_mul_mod_self_left] at hAdd
    exact hAdd.symm

/-- **Universal Degree-2 Realification on `oneLongThetaInc 2 2`:**
every `d = 1` complex separating twin lifts to a `d ≤ 2` real separating twin. -/
theorem theta322_twinLE_complex_one_to_real_two {eq : Bool} {f g : Nat}
    (hTw : TwinLE ℂ (oneLongThetaInc 2 2) (theta322Prem eq f g) 1) :
    TwinLE ℝ (oneLongThetaInc 2 2) (theta322Prem eq f g) 2 := by
  rcases hTw with ⟨Dom, _, _, hCard, T₁, T₂, hPrem, hSep⟩
  have hExRe : ∃ (S₁ S₂ : ∀ s : OneLongSite 2 2, HNTensorK ℂ Dom (oneLongThetaInc 2 2 s)),
      (∀ A ∈ theta322Prem eq f g,
        evalSubTNK (oneLongThetaInc 2 2) S₁ A (boundaryLegs (oneLongThetaInc 2 2) A) =
        evalSubTNK (oneLongThetaInc 2 2) S₂ A (boundaryLegs (oneLongThetaInc 2 2) A)) ∧
      (evalFullTNK (oneLongThetaInc 2 2) S₁ ∅ emptyLegAssign).re ≠
        (evalFullTNK (oneLongThetaInc 2 2) S₂ ∅ emptyLegAssign).re := by
    by_cases hre : (evalFullTNK (oneLongThetaInc 2 2) T₁ ∅ emptyLegAssign).re ≠
        (evalFullTNK (oneLongThetaInc 2 2) T₂ ∅ emptyLegAssign).re
    · exact ⟨T₁, T₂, hPrem, hre⟩
    · push Not at hre
      have him : (evalFullTNK (oneLongThetaInc 2 2) T₁ ∅ emptyLegAssign).im ≠
          (evalFullTNK (oneLongThetaInc 2 2) T₂ ∅ emptyLegAssign).im :=
        fun him => (hnTensorK_empty_ne_iff _ _).mp hSep (Complex.ext hre him)
      refine ⟨rotOne .src T₁, rotOne .src T₂, fun A hA => funext fun y => ?_, ?_⟩
      · rw [evalSubTNK_rotOne, evalSubTNK_rotOne, hPrem A hA]
      · unfold evalFullTNK; rw [evalSubTNK_rotOne, evalSubTNK_rotOne]
        simp only [Finset.mem_univ, ↓reduceIte, Complex.I_mul_re]
        exact fun hneg => him (neg_inj.mp hneg)
  rcases hExRe with ⟨S₁, S₂, hPremS, hReNe⟩
  have hDeg := theta322_isDegTwo
  refine ⟨LiftDom Dom, inferInstance, inferInstance, ?_,
    realifyT theta322Ep1 S₁, realifyT theta322Ep1 S₂, ?_, ?_⟩
  · intro leg; change Fintype.card (Dom leg × Bool) ≤ 2
    rw [Fintype.card_prod, Fintype.card_bool]; have := hCard leg; omega
  · intro A hA; funext y
    have hBnd := degree2_exact_isBoundaryClosed hDeg A
    have hConn := degree2_exact_isConnSub hDeg (theta322Prem_isFactorConn eq f g hA)
    have h1 := evalSubTN_realifyT hDeg hBnd hConn S₁ y
    have h2 := evalSubTN_realifyT hDeg hBnd hConn S₂ y
    rw [congrFun (hPremS A hA) (fun leg => (y leg).1)] at h1
    exact mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) (h1.trans h2.symm)
  · rw [hnTensorK_empty_ne_iff]; intro hEqLift
    have hFullBnd : IsBoundaryClosed (oneLongThetaInc 2 2) theta322Ep1 theta322Ep2 Finset.univ ∅ :=
      fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    have hFullConn : IsConnSub (oneLongThetaInc 2 2) Finset.univ ∅ := by
      have h := degree2_exact_isConnSub hDeg theta322_isFactorConn_univ
      rwa [boundaryLegs_univ] at h
    have hOpen1 : openPhase' (oneLongThetaInc 2 2) theta322Ep1 Finset.univ ∅
        (emptyLegAssign (Dom := LiftDom Dom)) = 1 := by
      unfold openPhase'; exact Finset.prod_eq_one fun _ _ => Finset.prod_eq_one fun _ _ => by simp
    have hF1 := evalSubTN_realifyT hDeg hFullBnd hFullConn S₁ (emptyLegAssign (Dom := LiftDom Dom))
    have hF2 := evalSubTN_realifyT hDeg hFullBnd hFullConn S₂ (emptyLegAssign (Dom := LiftDom Dom))
    have hEmptyEq : (fun l : ↥(∅ : Finset (OneLongLeg 2 2)) =>
        (emptyLegAssign (Dom := LiftDom Dom) l).1) = emptyLegAssign :=
      funext fun l => False.elim (Finset.notMem_empty l.1 l.2)
    have hEvalEq : evalSubTN (oneLongThetaInc 2 2) (realifyT theta322Ep1 S₁) Finset.univ ∅
        (emptyLegAssign (Dom := LiftDom Dom)) =
      evalSubTN (oneLongThetaInc 2 2) (realifyT theta322Ep1 S₂) Finset.univ ∅
        (emptyLegAssign (Dom := LiftDom Dom)) := hEqLift
    rw [hEvalEq, hOpen1, mul_one, hEmptyEq] at hF1
    rw [hOpen1, mul_one, hEmptyEq] at hF2
    exact hReNe (mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) (hF1.symm.trans hF2))

/-- **Real `d ≤ 2` Soundness of Modular Character Certificates (`checkCharCert_sound_real`).** -/
theorem checkCharCert_sound_real {eq : Bool} {f g q a b c e l r : Nat}
    (hCert : checkCharCert eq f g q a b c e l r = true) :
    TwinLE ℝ (oneLongThetaInc 2 2) (theta322Prem eq f g) 2 :=
  theta322_twinLE_complex_one_to_real_two (checkCharCert_sound_complex hCert)

/-! ### 3b. Three Exact Pure-Integer Width-2 Hankel Witnesses (`4 ≠ 2`) -/

/-- Specification of a pure-integer width-`≤ 2` Hankel witness on `oneLongThetaInc 2 2`
with scalar short inputs (`Fin 1`), 2D short outputs (`Fin 2`), and indicator short maps `1 ↦ e_s`. -/
structure HankelSpec where
  f : Nat
  g : Nat
  d0 : Nat
  d1 : Nat
  d2 : Nat
  src : Bool → Nat → Nat
  matA : Bool → Nat → Nat → Nat
  matB : Bool → Nat → Nat → Nat
  snk : Bool → Nat → Nat → Nat

def hankelDim (w : HankelSpec) : OneLongLeg 2 2 → Nat
  | .longWire ⟨0, _⟩ => w.d0
  | .longWire ⟨1, _⟩ => w.d1
  | .longWire ⟨2, _⟩ => w.d2
  | .shortIn _ => 1
  | .shortOut _ => 2

def hankelSrcNat (w : HankelSpec) (s : Bool) (l m xl bc bd : Nat) : Nat :=
  let longPart :=
    if l == 0 then w.src s xl
    else if l == 1 then (List.range w.d0).foldl (fun acc x0 => acc + w.src s x0 * w.matA s x0 xl) 0
    else (List.range w.d0).foldl (fun acc x0 =>
      acc + w.src s x0 * (List.range w.d1).foldl (fun acc1 x1 => acc1 + w.matA s x0 x1 * w.matB s x1 xl) 0) 0
  let cPart := if m.testBit 0 then (if bc == (if s then 1 else 0) then 1 else 0) else 1
  let dPart := if m.testBit 1 then (if bd == (if s then 1 else 0) then 1 else 0) else 1
  longPart * cPart * dPart

def hankelSnkNat (w : HankelSpec) (s : Bool) (l m xl bc bd : Nat) : Nat :=
  let c1 := if m.testBit 0 then (if s then 1 else 0) else bc
  let d1 := if m.testBit 1 then (if s then 1 else 0) else bd
  let y := c1 + 2 * d1
  if l == 0 then w.snk s y xl
  else if l == 1 then (List.range w.d2).foldl (fun acc x2 => acc + w.matB s xl x2 * w.snk s y x2) 0
  else (List.range w.d1).foldl (fun acc x1 =>
    acc + w.matA s xl x1 * (List.range w.d2).foldl (fun acc2 x2 => acc2 + w.matB s x1 x2 * w.snk s y x2) 0) 0

def hankelFullNat (w : HankelSpec) (s : Bool) : Nat :=
  let y := if s then 3 else 0
  (List.range w.d0).foldl (fun acc0 x0 =>
    acc0 + w.src s x0 * (List.range w.d1).foldl (fun acc1 x1 =>
      acc1 + w.matA s x0 x1 * (List.range w.d2).foldl (fun acc2 x2 =>
        acc2 + w.matB s x1 x2 * w.snk s y x2) 0) 0) 0

def checkHankelSpec (w : HankelSpec) : Bool :=
  (w.f < 4096) && (w.g < 4096) &&
  (0 < w.d0) && (w.d0 ≤ 2) && (0 < w.d1) && (w.d1 ≤ 2) && (0 < w.d2) && (w.d2 ≤ 2) &&
  ((List.range 12).all fun j =>
    !w.f.testBit j ||
    let l := j / 4; let m := j % 4
    let dl := if l == 0 then w.d0 else if l == 1 then w.d1 else w.d2
    let dc := if m.testBit 0 then 2 else 1
    let dd := if m.testBit 1 then 2 else 1
    (List.range dl).all fun xl => (List.range dc).all fun bc => (List.range dd).all fun bd =>
      hankelSrcNat w false l m xl bc bd == hankelSrcNat w true l m xl bc bd) &&
  ((List.range 12).all fun j =>
    !w.g.testBit j ||
    let l := j / 4; let m := j % 4
    let dl := if l == 0 then w.d2 else if l == 1 then w.d1 else w.d0
    let dc := if m.testBit 0 then 1 else 2
    let dd := if m.testBit 1 then 1 else 2
    (List.range dl).all fun xl => (List.range dc).all fun bc => (List.range dd).all fun bd =>
      hankelSnkNat w false l m xl bc bd == hankelSnkNat w true l m xl bc bd) &&
  (hankelFullNat w false == 4) && (hankelFullNat w true == 2)

/-- Actual tensor realization of a `HankelSpec` over ANY field `K`. -/
def hankelTensor (K : Type) [Field K] (w : HankelSpec) (s : Bool) :
    ∀ e : OneLongSite 2 2, HNTensorK K (fun l => Fin (hankelDim w l)) (oneLongThetaInc 2 2 e) :=
  mkT322
    (fun x0 _ _ => (w.src s x0.val : K))
    (fun x2 c1 d1 => (w.snk s (c1.val + 2 * d1.val) x2.val : K))
    (fun x0 x1 => (w.matA s x0.val x1.val : K))
    (fun x1 x2 => (w.matB s x1.val x2.val : K))
    (fun _ c1 => if c1.val = (if s then 1 else 0) then 1 else 0)
    (fun _ d1 => if d1.val = (if s then 1 else 0) then 1 else 0)

private lemma foldl_add_range_eq_sum {K : Type} [Field K] (n : Nat) (f : Nat → Nat) :
    (((List.range n).foldl (fun acc i => acc + f i) 0 : Nat) : K) =
      ∑ i : Fin n, (f i.val : K) := by
  have hGen : ∀ (l : List Nat) (acc : Nat),
      l.foldl (fun a i => a + f i) acc = acc + (l.map f).sum := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons x xs ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  rw [hGen, zero_add]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Nat.cast_add, ih, Fin.sum_univ_castSucc]; rfl

/-- **Exact Soundness of `checkHankelSpec` over EVERY field `K` with `(2 : K) ≠ 0`:**
produces explicit width-`≤ 2` twins matching every premise in `theta322Prem false w.f w.g` with
exact full targets `4` and `2` (`4 ≠ 2`). -/
theorem checkHankelSpec_sound {K : Type} [Field K] (h2 : (2 : K) ≠ 0) {w : HankelSpec}
    (hOk : checkHankelSpec w = true) :
    (∀ l : OneLongLeg 2 2, Fintype.card (Fin (hankelDim w l)) ≤ 2) ∧
    (∀ A ∈ theta322Prem false w.f w.g,
      evalSubTNK (oneLongThetaInc 2 2) (hankelTensor K w false) A (boundaryLegs (oneLongThetaInc 2 2) A) =
      evalSubTNK (oneLongThetaInc 2 2) (hankelTensor K w true) A (boundaryLegs (oneLongThetaInc 2 2) A)) ∧
    evalFullTNK (oneLongThetaInc 2 2) (hankelTensor K w false) ∅ emptyLegAssign = (4 : K) ∧
    evalFullTNK (oneLongThetaInc 2 2) (hankelTensor K w true) ∅ emptyLegAssign = (2 : K) ∧
    TwinLE K (oneLongThetaInc 2 2) (theta322Prem false w.f w.g) 2 := by
  unfold checkHankelSpec at hOk
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    beq_iff_eq, List.all_eq_true, List.mem_range] at hOk
  rcases hOk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hd0p⟩, hd0le⟩, hd1p⟩, hd1le⟩, hd2p⟩, hd2le⟩, hOkF⟩, hOkG⟩, hFull0⟩, hFull1⟩
  have hDimLe : ∀ l : OneLongLeg 2 2, Fintype.card (Fin (hankelDim w l)) ≤ 2 := by
    intro l; rw [Fintype.card_fin]; cases l with
    | longWire k => fin_cases k <;> simp [hankelDim, hd0le, hd1le, hd2le]
    | shortIn _ => simp [hankelDim]
    | shortOut _ => simp [hankelDim]
  have hCastVal : ∀ {m n : Nat} (h : Fin m = Fin n) (x : Fin m),
      (cast h x).val = x.val := by
    intro m n h x
    have hmn : m = n := by
      have he : Fin m ≃ Fin n := Equiv.cast h
      simpa using Fintype.card_congr he
    subst hmn; rfl
  have hSrcVal : ∀ (s : Bool) (l : Fin 3) (m : Nat)
      (xl : Fin (hankelDim w (.longWire l)))
      (bc : Fin (hankelDim w (srcShortLeg (shortFinset m) 0)))
      (bd : Fin (hankelDim w (srcShortLeg (shortFinset m) 1))),
      srcPrefixVal (hankelTensor K w s) l (shortFinset m) xl bc bd =
        (hankelSrcNat w s l.val m xl.val bc.val bd.val : K) := by
    intro s l m xl bc bd
    unfold srcPrefixVal hankelSrcNat
    have h0U : (0 : Fin 2) ∈ shortFinset m ↔ m.testBit 0 = true := by simp [shortFinset]
    have h1U : (1 : Fin 2) ∈ shortFinset m ↔ m.testBit 1 = true := by simp [shortFinset]
    simp only [hankelTensor, t322Src_mkT322, t322A_mkT322, t322B_mkT322, t322C_mkT322, t322D_mkT322]
    have hCF : (if h0 : (0 : Fin 2) ∈ shortFinset m then
        (if (cast (by simp [srcShortLeg, h0, hankelDim]) bc : Fin 2).val = (if s then 1 else 0) then (1 : K) else 0)
      else if (0 : Fin 1) = cast (by simp [srcShortLeg, h0, hankelDim]) bc then 1 else 0) =
      ((if m.testBit 0 then (if bc.val == (if s then 1 else 0) then 1 else 0) else 1 : Nat) : K) := by
      by_cases h0 : (0 : Fin 2) ∈ shortFinset m
      · have hb0 : m.testBit 0 = true := h0U.mp h0
        simp only [h0, ↓reduceDIte, hb0, ↓reduceIte, hCastVal]
        by_cases hbc : bc.val = (if s then 1 else 0) <;> simp [hbc]
      · have hb0 : m.testBit 0 = false := Bool.eq_false_iff.mpr fun h => h0 (h0U.mpr h)
        have hEq0 : (0 : Fin 1) = cast (by simp [srcShortLeg, h0, hankelDim]) bc := Subsingleton.elim _ _
        simp [h0, hb0, hEq0]
    have hDF : (if h1 : (1 : Fin 2) ∈ shortFinset m then
        (if (cast (by simp [srcShortLeg, h1, hankelDim]) bd : Fin 2).val = (if s then 1 else 0) then (1 : K) else 0)
      else if (0 : Fin 1) = cast (by simp [srcShortLeg, h1, hankelDim]) bd then 1 else 0) =
      ((if m.testBit 1 then (if bd.val == (if s then 1 else 0) then 1 else 0) else 1 : Nat) : K) := by
      by_cases h1 : (1 : Fin 2) ∈ shortFinset m
      · have hb1 : m.testBit 1 = true := h1U.mp h1
        simp only [h1, ↓reduceDIte, hb1, ↓reduceIte, hCastVal]
        by_cases hbd : bd.val = (if s then 1 else 0) <;> simp [hbd]
      · have hb1 : m.testBit 1 = false := Bool.eq_false_iff.mpr fun h => h1 (h1U.mpr h)
        have hEq0 : (0 : Fin 1) = cast (by simp [srcShortLeg, h1, hankelDim]) bd := Subsingleton.elim _ _
        simp [h1, hb1, hEq0]
    have hInnerCD : ∀ (a : K),
        (∑ c0 : Fin 1, ∑ d0 : Fin 1,
          a *
          (if h0 : (0 : Fin 2) ∈ shortFinset m then
            (if (cast (by simp [srcShortLeg, h0, hankelDim]) bc : Fin 2).val = (if s then 1 else 0) then (1 : K) else 0)
           else if c0 = cast (by simp [srcShortLeg, h0, hankelDim]) bc then 1 else 0) *
          (if h1 : (1 : Fin 2) ∈ shortFinset m then
            (if (cast (by simp [srcShortLeg, h1, hankelDim]) bd : Fin 2).val = (if s then 1 else 0) then (1 : K) else 0)
           else if d0 = cast (by simp [srcShortLeg, h1, hankelDim]) bd then 1 else 0)) =
        a *
          ((if m.testBit 0 then (if bc.val == (if s then 1 else 0) then 1 else 0) else 1 : Nat) : K) *
          ((if m.testBit 1 then (if bd.val == (if s then 1 else 0) then 1 else 0) else 1 : Nat) : K) := by
      intro a
      simp_rw [Fin.sum_univ_one, hCF, hDF]
    refine (Finset.sum_congr rfl fun x0 _ => hInnerCD _).trans ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, Nat.cast_mul, Nat.cast_mul]
    congr 2
    rcases l with ⟨_ | _ | _ | k, hk⟩
    · let xl' : Fin w.d0 := xl
      change (∑ x0 : Fin w.d0, (w.src s x0.val : K) * if x0 = xl' then 1 else 0) = (w.src s xl'.val : K)
      simp [Finset.sum_ite_eq']
    · change (∑ x0 : Fin w.d0, (w.src s x0.val : K) * (w.matA s x0.val xl.val : K)) =
        (((List.range w.d0).foldl (fun acc x0 => acc + w.src s x0 * w.matA s x0 xl.val) 0 : Nat) : K)
      rw [foldl_add_range_eq_sum]
      refine Finset.sum_congr rfl fun x0 _ => by simp [Nat.cast_mul]
    · change (∑ x0 : Fin w.d0, (w.src s x0.val : K) *
          ∑ x1 : Fin w.d1, (w.matA s x0.val x1.val : K) * (w.matB s x1.val xl.val : K)) =
        (((List.range w.d0).foldl (fun acc x0 =>
          acc + w.src s x0 * (List.range w.d1).foldl (fun acc1 x1 => acc1 + w.matA s x0 x1 * w.matB s x1 xl.val) 0) 0 : Nat) : K)
      rw [foldl_add_range_eq_sum]
      refine Finset.sum_congr rfl fun x0 _ => ?_
      rw [Nat.cast_mul, foldl_add_range_eq_sum]
      congr 1; refine Finset.sum_congr rfl fun x1 _ => by simp [Nat.cast_mul]
    · omega
  have hSrcEval : ∀ (s : Bool) (j : Nat) (hj : j < 12)
      (b : LegAssign (fun l => Fin (hankelDim w l)) (boundaryLegs (oneLongThetaInc 2 2) (srcMaskScope j))),
      evalSubTNK (oneLongThetaInc 2 2) (hankelTensor K w s) (srcMaskScope j)
          (boundaryLegs (oneLongThetaInc 2 2) (srcMaskScope j)) b =
        (hankelSrcNat w s (j / 4) (j % 4)
          (b ⟨.longWire ⟨min (j / 4) 2, by omega⟩, by rw [srcMaskScope, boundaryLegs_srcPrefixScope]; simp⟩).val
          (b ⟨srcShortLeg (shortFinset (j % 4)) 0, by rw [srcMaskScope, boundaryLegs_srcPrefixScope]; simp⟩).val
          (b ⟨srcShortLeg (shortFinset (j % 4)) 1, by rw [srcMaskScope, boundaryLegs_srcPrefixScope]; simp⟩).val : K) := by
    intro s j hj b
    unfold srcMaskScope at b ⊢
    rw [evalSubTNK_srcPrefixScope]
    have hMin : min (j / 4) 2 = j / 4 := by omega
    exact (hSrcVal s ⟨min (j / 4) 2, by omega⟩ (j % 4) _ _ _).trans
      (congrArg (fun k => (hankelSrcNat w s k (j % 4) _ _ _ : K)) hMin)
  have hSnkVal : ∀ (s : Bool) (l : Fin 3) (m : Nat)
      (xl : Fin (hankelDim w (.longWire ⟨2 - l.val, by omega⟩)))
      (bc : Fin (hankelDim w (snkShortLeg (shortFinset m) 0)))
      (bd : Fin (hankelDim w (snkShortLeg (shortFinset m) 1))),
      snkSuffixVal (hankelTensor K w s) ⟨2 - l.val, by omega⟩ (shortFinset m) xl bc bd =
        (hankelSnkNat w s l.val m xl.val bc.val bd.val : K) := by
    intro s l m xl bc bd
    unfold snkSuffixVal hankelSnkNat
    have h0U : (0 : Fin 2) ∈ shortFinset m ↔ m.testBit 0 = true := by simp [shortFinset]
    have h1U : (1 : Fin 2) ∈ shortFinset m ↔ m.testBit 1 = true := by simp [shortFinset]
    simp only [hankelTensor, t322Snk_mkT322, t322A_mkT322, t322B_mkT322, t322C_mkT322, t322D_mkT322]
    let c1Tgt : Fin 2 := if h0 : (0 : Fin 2) ∈ shortFinset m then ⟨if s then 1 else 0, by split_ifs <;> omega⟩
      else cast (by simp [snkShortLeg, h0, hankelDim]) bc
    let d1Tgt : Fin 2 := if h1 : (1 : Fin 2) ∈ shortFinset m then ⟨if s then 1 else 0, by split_ifs <;> omega⟩
      else cast (by simp [snkShortLeg, h1, hankelDim]) bd
    have hc1Val : c1Tgt.val = if m.testBit 0 then (if s then 1 else 0) else bc.val := by
      by_cases h0 : (0 : Fin 2) ∈ shortFinset m
      · simp [c1Tgt, h0, h0U.mp h0]
      · simp [c1Tgt, h0, Bool.eq_false_iff.mpr fun h => h0 (h0U.mpr h), hCastVal]
    have hd1Val : d1Tgt.val = if m.testBit 1 then (if s then 1 else 0) else bd.val := by
      by_cases h1 : (1 : Fin 2) ∈ shortFinset m
      · simp [d1Tgt, h1, h1U.mp h1]
      · simp [d1Tgt, h1, Bool.eq_false_iff.mpr fun h => h1 (h1U.mpr h), hCastVal]
    have hCCollapse : ∀ (f : Fin 2 → K),
        (∑ c1 : Fin 2, f c1 *
          (if h0 : (0 : Fin 2) ∈ shortFinset m then (if c1.val = (if s then 1 else 0) then (1 : K) else 0)
           else if c1 = cast (by simp [snkShortLeg, h0, hankelDim]) bc then 1 else 0)) = f c1Tgt := by
      intro f; by_cases h0 : (0 : Fin 2) ∈ shortFinset m
      · simp only [h0, ↓reduceDIte, c1Tgt]
        have hEq : ∀ c1 : Fin 2, (c1.val = (if s then 1 else 0)) ↔ c1 = ⟨if s then 1 else 0, by split_ifs <;> omega⟩ :=
          fun c1 => by simp [Fin.ext_iff]
        simp_rw [hEq]; simp [Finset.sum_ite_eq']
      · simp [h0, c1Tgt, Finset.sum_ite_eq']
    have hDCollapse : ∀ (f : Fin 2 → K),
        (∑ d1 : Fin 2, f d1 *
          (if h1 : (1 : Fin 2) ∈ shortFinset m then (if d1.val = (if s then 1 else 0) then (1 : K) else 0)
           else if d1 = cast (by simp [snkShortLeg, h1, hankelDim]) bd then 1 else 0)) = f d1Tgt := by
      intro f; by_cases h1 : (1 : Fin 2) ∈ shortFinset m
      · simp only [h1, ↓reduceDIte, d1Tgt]
        have hEq : ∀ d1 : Fin 2, (d1.val = (if s then 1 else 0)) ↔ d1 = ⟨if s then 1 else 0, by split_ifs <;> omega⟩ :=
          fun d1 => by simp [Fin.ext_iff]
        simp_rw [hEq]; simp [Finset.sum_ite_eq']
      · simp [h1, d1Tgt, Finset.sum_ite_eq']
    have hSumCD : ∀ (x2 : Fin w.d2) (k : K),
        (∑ c1 : Fin 2, ∑ d1 : Fin 2, (w.snk s (c1.val + 2 * d1.val) x2.val : K) * k *
          (if h0 : (0 : Fin 2) ∈ shortFinset m then (if c1.val = (if s then 1 else 0) then (1 : K) else 0)
           else if c1 = cast (by simp [snkShortLeg, h0, hankelDim]) bc then 1 else 0) *
          (if h1 : (1 : Fin 2) ∈ shortFinset m then (if d1.val = (if s then 1 else 0) then (1 : K) else 0)
           else if d1 = cast (by simp [snkShortLeg, h1, hankelDim]) bd then 1 else 0)) =
        (w.snk s (c1Tgt.val + 2 * d1Tgt.val) x2.val : K) * k := by
      intro x2 k
      calc _ = ∑ c1 : Fin 2, (∑ d1 : Fin 2, ((w.snk s (c1.val + 2 * d1.val) x2.val : K) * k *
            (if h0 : (0 : Fin 2) ∈ shortFinset m then (if c1.val = (if s then 1 else 0) then (1 : K) else 0)
             else if c1 = cast (by simp [snkShortLeg, h0, hankelDim]) bc then 1 else 0)) *
            (if h1 : (1 : Fin 2) ∈ shortFinset m then (if d1.val = (if s then 1 else 0) then (1 : K) else 0)
             else if d1 = cast (by simp [snkShortLeg, h1, hankelDim]) bd then 1 else 0)) := rfl
        _ = ∑ c1 : Fin 2, (w.snk s (c1.val + 2 * d1Tgt.val) x2.val : K) * k *
            (if h0 : (0 : Fin 2) ∈ shortFinset m then (if c1.val = (if s then 1 else 0) then (1 : K) else 0)
             else if c1 = cast (by simp [snkShortLeg, h0, hankelDim]) bc then 1 else 0) :=
            Finset.sum_congr rfl fun c1 _ => hDCollapse (fun d1 =>
              (w.snk s (c1.val + 2 * d1.val) x2.val : K) * k *
              (if h0 : (0 : Fin 2) ∈ shortFinset m then (if c1.val = (if s then 1 else 0) then (1 : K) else 0)
               else if c1 = cast (by simp [snkShortLeg, h0, hankelDim]) bc then 1 else 0))
        _ = (w.snk s (c1Tgt.val + 2 * d1Tgt.val) x2.val : K) * k :=
            hCCollapse (fun c1 => (w.snk s (c1.val + 2 * d1Tgt.val) x2.val : K) * k)
    refine (Finset.sum_congr rfl fun x2 _ => hSumCD x2 _).trans ?_
    rw [hc1Val, hd1Val]
    let y : Nat := (if m.testBit 0 then (if s then 1 else 0) else bc.val) +
      2 * (if m.testBit 1 then (if s then 1 else 0) else bd.val)
    rcases l with ⟨_ | _ | _ | k, hk⟩
    · let xl' : Fin w.d2 := xl
      change (∑ x2 : Fin w.d2, (w.snk s y x2.val : K) * if xl' = x2 then 1 else 0) = (w.snk s y xl'.val : K)
      simp [Finset.sum_ite_eq]
    · change (∑ x2 : Fin w.d2, (w.snk s y x2.val : K) * (w.matB s xl.val x2.val : K)) =
        (((List.range w.d2).foldl (fun acc x2 => acc + w.matB s xl.val x2 * w.snk s y x2) 0 : Nat) : K)
      rw [foldl_add_range_eq_sum]
      refine Finset.sum_congr rfl fun x2 _ => by simp [Nat.cast_mul, mul_comm]
    · change (∑ x2 : Fin w.d2, (w.snk s y x2.val : K) *
          ∑ x1 : Fin w.d1, (w.matA s xl.val x1.val : K) * (w.matB s x1.val x2.val : K)) =
        (((List.range w.d1).foldl (fun acc x1 =>
          acc + w.matA s xl.val x1 * (List.range w.d2).foldl (fun acc2 x2 => acc2 + w.matB s x1 x2 * w.snk s y x2) 0) 0 : Nat) : K)
      rw [foldl_add_range_eq_sum]
      trans (∑ x1 : Fin w.d1, ∑ x2 : Fin w.d2,
        (w.matA s xl.val x1.val : K) * ((w.matB s x1.val x2.val : K) * (w.snk s y x2.val : K)))
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x2 _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x1 _ => by ring
      · refine Finset.sum_congr rfl fun x1 _ => ?_
        rw [Nat.cast_mul, foldl_add_range_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x2 _ => by simp [Nat.cast_mul]
    · omega
  have hSnkEval : ∀ (s : Bool) (j : Nat) (hj : j < 12)
      (b : LegAssign (fun l => Fin (hankelDim w l)) (boundaryLegs (oneLongThetaInc 2 2) (snkMaskScope j))),
      evalSubTNK (oneLongThetaInc 2 2) (hankelTensor K w s) (snkMaskScope j)
          (boundaryLegs (oneLongThetaInc 2 2) (snkMaskScope j)) b =
        (hankelSnkNat w s (j / 4) (j % 4)
          (b ⟨.longWire ⟨2 - min (j / 4) 2, by omega⟩, by rw [snkMaskScope, boundaryLegs_snkSuffixScope]; simp⟩).val
          (b ⟨snkShortLeg (shortFinset (j % 4)) 0, by rw [snkMaskScope, boundaryLegs_snkSuffixScope]; simp⟩).val
          (b ⟨snkShortLeg (shortFinset (j % 4)) 1, by rw [snkMaskScope, boundaryLegs_snkSuffixScope]; simp⟩).val : K) := by
    intro s j hj b
    unfold snkMaskScope at b ⊢
    rw [evalSubTNK_snkSuffixScope]
    have hMin : min (j / 4) 2 = j / 4 := by omega
    exact (hSnkVal s ⟨min (j / 4) 2, by omega⟩ (j % 4) _ _ _).trans
      (congrArg (fun k => (hankelSnkNat w s k (j % 4) _ _ _ : K)) hMin)
  have hFullEval : ∀ s : Bool,
      evalFullTNK (oneLongThetaInc 2 2) (hankelTensor K w s) ∅ emptyLegAssign = (hankelFullNat w s : K) := by
    intro s; rw [evalFullTNK_theta322]
    simp only [hankelTensor, t322Src_mkT322, t322Snk_mkT322, t322A_mkT322, t322B_mkT322,
      t322C_mkT322, t322D_mkT322, hankelFullNat]
    dsimp only [hankelDim]
    let tIdx : Fin 2 := ⟨if s then 1 else 0, by split_ifs <;> omega⟩
    have hEqIdx : ∀ c : Fin 2, (c.val = (if s then 1 else 0)) ↔ c = tIdx := fun c => by simp [tIdx, Fin.ext_iff]
    have hVal3 : tIdx.val + 2 * tIdx.val = if s then 3 else 0 := by dsimp only [tIdx]; cases s <;> rfl
    have hInner : ∀ (x0 : Fin w.d0) (x2 : Fin w.d2),
        (∑ c0 : Fin 1, ∑ c1 : Fin 2, ∑ d0 : Fin 1, ∑ d1 : Fin 2,
          (w.src s x0.val : K) * (w.snk s (c1.val + 2 * d1.val) x2.val : K) *
          (∑ x1 : Fin w.d1, (w.matA s x0.val x1.val : K) * (w.matB s x1.val x2.val : K)) *
          (if c1.val = (if s then 1 else 0) then 1 else 0) *
          (if d1.val = (if s then 1 else 0) then 1 else 0)) =
        (w.src s x0.val : K) * (w.snk s (if s then 3 else 0) x2.val : K) *
          (∑ x1 : Fin w.d1, (w.matA s x0.val x1.val : K) * (w.matB s x1.val x2.val : K)) := by
      intro x0 x2
      simp_rw [Fin.sum_univ_one, hEqIdx]
      simp [Finset.sum_ite_eq', hVal3]
    refine (Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x2 _ => hInner x0 x2).trans ?_
    rw [foldl_add_range_eq_sum]
    refine Finset.sum_congr rfl fun x0 _ => ?_
    rw [Nat.cast_mul, foldl_add_range_eq_sum, Finset.mul_sum]
    trans (∑ x1 : Fin w.d1, ∑ x2 : Fin w.d2,
      (w.src s x0.val : K) * ((w.matA s x0.val x1.val : K) *
        ((w.matB s x1.val x2.val : K) * (w.snk s (if s then 3 else 0) x2.val : K))))
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x2 _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x1 _ => by ring
    · refine Finset.sum_congr rfl fun x1 _ => ?_
      rw [Nat.cast_mul, foldl_add_range_eq_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x2 _ => by simp [Nat.cast_mul]
  have hPremEq : ∀ A ∈ theta322Prem false w.f w.g,
      evalSubTNK (oneLongThetaInc 2 2) (hankelTensor K w false) A (boundaryLegs (oneLongThetaInc 2 2) A) =
      evalSubTNK (oneLongThetaInc 2 2) (hankelTensor K w true) A (boundaryLegs (oneLongThetaInc 2 2) A) := by
    intro A hA
    simp only [theta322Prem, Bool.false_eq_true, ↓reduceIte, Finset.union_empty, Finset.mem_union,
      Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hA
    rcases hA with ⟨j, ⟨hj, hfb⟩, rfl⟩ | ⟨j, ⟨hj, hgb⟩, rfl⟩
    · funext b; rw [hSrcEval false j hj b, hSrcEval true j hj b]; congr 1
      rcases hOkF j hj with hF | hAll
      · rw [hfb] at hF; simp at hF
      · have hxlLt : (b ⟨.longWire ⟨min (j / 4) 2, by omega⟩, by rw [srcMaskScope, boundaryLegs_srcPrefixScope]; simp⟩).val <
            (if j / 4 = 0 then w.d0 else if j / 4 = 1 then w.d1 else w.d2) := by
          have hIs := (b ⟨.longWire ⟨min (j / 4) 2, by omega⟩, by rw [srcMaskScope, boundaryLegs_srcPrefixScope]; simp⟩).isLt
          have hL3 : j / 4 = 0 ∨ j / 4 = 1 ∨ j / 4 = 2 := by omega
          rcases hL3 with h | h | h <;> simpa [h, hankelDim] using hIs
        have hbcLt : (b ⟨srcShortLeg (shortFinset (j % 4)) 0, by rw [srcMaskScope, boundaryLegs_srcPrefixScope]; simp⟩).val <
            (if (j % 4).testBit 0 then 2 else 1) := by
          have hIs := (b ⟨srcShortLeg (shortFinset (j % 4)) 0, by rw [srcMaskScope, boundaryLegs_srcPrefixScope]; simp⟩).isLt
          by_cases h0 : (j % 4).testBit 0 = true
          · have hm : (0 : Fin 2) ∈ shortFinset (j % 4) := by simp [shortFinset, h0]
            simpa [h0, srcShortLeg, hm, hankelDim] using hIs
          · have hm : (0 : Fin 2) ∉ shortFinset (j % 4) := by simp [shortFinset, h0]
            simpa [Bool.eq_false_iff.mpr h0, srcShortLeg, hm, hankelDim] using hIs
        have hbdLt : (b ⟨srcShortLeg (shortFinset (j % 4)) 1, by rw [srcMaskScope, boundaryLegs_srcPrefixScope]; simp⟩).val <
            (if (j % 4).testBit 1 then 2 else 1) := by
          have hIs := (b ⟨srcShortLeg (shortFinset (j % 4)) 1, by rw [srcMaskScope, boundaryLegs_srcPrefixScope]; simp⟩).isLt
          by_cases h1 : (j % 4).testBit 1 = true
          · have hm : (1 : Fin 2) ∈ shortFinset (j % 4) := by simp [shortFinset, h1]
            simpa [h1, srcShortLeg, hm, hankelDim] using hIs
          · have hm : (1 : Fin 2) ∉ shortFinset (j % 4) := by simp [shortFinset, h1]
            simpa [Bool.eq_false_iff.mpr h1, srcShortLeg, hm, hankelDim] using hIs
        exact hAll _ hxlLt _ hbcLt _ hbdLt
    · funext b; rw [hSnkEval false j hj b, hSnkEval true j hj b]; congr 1
      rcases hOkG j hj with hG | hAll
      · rw [hgb] at hG; simp at hG
      · have hxlLt : (b ⟨.longWire ⟨2 - min (j / 4) 2, by omega⟩, by rw [snkMaskScope, boundaryLegs_snkSuffixScope]; simp⟩).val <
            (if j / 4 = 0 then w.d2 else if j / 4 = 1 then w.d1 else w.d0) := by
          have hIs := (b ⟨.longWire ⟨2 - min (j / 4) 2, by omega⟩, by rw [snkMaskScope, boundaryLegs_snkSuffixScope]; simp⟩).isLt
          have hL3 : j / 4 = 0 ∨ j / 4 = 1 ∨ j / 4 = 2 := by omega
          rcases hL3 with h | h | h <;> simpa [h, hankelDim] using hIs
        have hbcLt : (b ⟨snkShortLeg (shortFinset (j % 4)) 0, by rw [snkMaskScope, boundaryLegs_snkSuffixScope]; simp⟩).val <
            (if (j % 4).testBit 0 then 1 else 2) := by
          have hIs := (b ⟨snkShortLeg (shortFinset (j % 4)) 0, by rw [snkMaskScope, boundaryLegs_snkSuffixScope]; simp⟩).isLt
          by_cases h0 : (j % 4).testBit 0 = true
          · have hm : (0 : Fin 2) ∈ shortFinset (j % 4) := by simp [shortFinset, h0]
            simpa [h0, snkShortLeg, hm, hankelDim] using hIs
          · have hm : (0 : Fin 2) ∉ shortFinset (j % 4) := by simp [shortFinset, h0]
            simpa [Bool.eq_false_iff.mpr h0, snkShortLeg, hm, hankelDim] using hIs
        have hbdLt : (b ⟨snkShortLeg (shortFinset (j % 4)) 1, by rw [snkMaskScope, boundaryLegs_snkSuffixScope]; simp⟩).val <
            (if (j % 4).testBit 1 then 1 else 2) := by
          have hIs := (b ⟨snkShortLeg (shortFinset (j % 4)) 1, by rw [snkMaskScope, boundaryLegs_snkSuffixScope]; simp⟩).isLt
          by_cases h1 : (j % 4).testBit 1 = true
          · have hm : (1 : Fin 2) ∈ shortFinset (j % 4) := by simp [shortFinset, h1]
            simpa [h1, snkShortLeg, hm, hankelDim] using hIs
          · have hm : (1 : Fin 2) ∉ shortFinset (j % 4) := by simp [shortFinset, h1]
            simpa [Bool.eq_false_iff.mpr h1, snkShortLeg, hm, hankelDim] using hIs
        exact hAll _ hxlLt _ hbcLt _ hbdLt
  have hT0 : evalFullTNK (oneLongThetaInc 2 2) (hankelTensor K w false) ∅ emptyLegAssign = (4 : K) := by
    rw [hFullEval false, hFull0]; norm_num
  have hT1 : evalFullTNK (oneLongThetaInc 2 2) (hankelTensor K w true) ∅ emptyLegAssign = (2 : K) := by
    rw [hFullEval true, hFull1]; norm_num
  refine ⟨hDimLe, hPremEq, hT0, hT1,
    ⟨fun l => Fin (hankelDim w l), inferInstance, inferInstance, hDimLe,
      hankelTensor K w false, hankelTensor K w true, hPremEq, ?_⟩⟩
  rw [hnTensorK_empty_ne_iff, hT0, hT1]
  intro h42; apply h2
  have hSub : ((4 : K) - 2) = 0 := sub_eq_zero.mpr h42
  have hEq2 : (4 : K) - 2 = 2 := by ring
  rwa [hEq2] at hSub

/-- Residual orbit 1: `(f = 256, g = 2708)`, pure-integer width-2 Hankel witness (`4 ≠ 2`). -/
def hankel256 : HankelSpec where
  f := 256; g := 2708; d0 := 1; d1 := 2; d2 := 2
  src := fun s _ => if s then 1 else 2
  matA := fun s _ x1 => if x1 == (if s then 1 else 0) then 1 else 0
  matB := fun s x1 x2 =>
    if !s then (if x1 == x2 then 1 else 0)
    else match x1, x2 with | 0, 1 => 1 | 1, 0 => 2 | _, _ => 0
  snk := fun s y x2 =>
    if !s then match y, x2 with
      | 0, 0 => 2 | 0, 1 => 2 | 1, 0 => 1 | 1, 1 => 2
      | 2, 0 => 2 | 2, 1 => 4 | 3, 0 => 2 | 3, 1 => 2 | _, _ => 0
    else match y, x2 with
      | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 1 | 1, 1 => 1
      | 2, 0 => 2 | 2, 1 => 2 | 3, 0 => 1 | 3, 1 => 2 | _, _ => 0

/-- Residual orbit 2 (sharp lower bound): `(f = 1, g = 713)`, pure-integer width-2 Hankel witness (`4 ≠ 2`). -/
def hankel1 : HankelSpec where
  f := 1; g := 713; d0 := 1; d1 := 1; d2 := 2
  src := fun _ _ => 1
  matA := fun s _ _ => if s then 1 else 2
  matB := fun s _ x2 => if x2 == (if s then 1 else 0) then 1 else 0
  snk := fun _ y x2 => match y, x2 with
    | 0, 0 => 2 | 0, 1 => 2 | 1, 0 => 2 | 1, 1 => 4
    | 2, 0 => 1 | 2, 1 => 2 | 3, 0 => 2 | 3, 1 => 2 | _, _ => 0

/-- Residual orbit 3: `(f = 16, g = 2633)`, pure-integer width-2 Hankel witness (`4 ≠ 2`). -/
def hankel16 : HankelSpec where
  f := 16; g := 2633; d0 := 1; d1 := 1; d2 := 2
  src := fun s _ => if s then 1 else 2
  matA := fun s _ _ => if s then 2 else 1
  matB := fun s _ x2 => if x2 == (if s then 1 else 0) then 1 else 0
  snk := fun _ y x2 => match y, x2 with
    | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 1
    | 2, 0 => 2 | 2, 1 => 2 | 3, 0 => 2 | 3, 1 => 1 | _, _ => 0

private lemma hankel256_ok : checkHankelSpec hankel256 = true := by decide
private lemma hankel1_ok : checkHankelSpec hankel1 = true := by decide
private lemma hankel16_ok : checkHankelSpec hankel16 = true := by decide

/-- Exact targets `4 ≠ 2` and width-2 separation for ALL three residual Hankel orbits over
EVERY field `K` with `(2 : K) ≠ 0` (including `ℚ`, `ℝ`, `ℂ`). -/
theorem theta322_hankel_targets {K : Type} [Field K] (h2 : (2 : K) ≠ 0) :
    (evalFullTNK (oneLongThetaInc 2 2) (hankelTensor K hankel256 false) ∅ emptyLegAssign = (4 : K) ∧
     evalFullTNK (oneLongThetaInc 2 2) (hankelTensor K hankel256 true) ∅ emptyLegAssign = (2 : K) ∧
     TwinLE K (oneLongThetaInc 2 2) (theta322Prem false 256 2708) 2) ∧
    (evalFullTNK (oneLongThetaInc 2 2) (hankelTensor K hankel1 false) ∅ emptyLegAssign = (4 : K) ∧
     evalFullTNK (oneLongThetaInc 2 2) (hankelTensor K hankel1 true) ∅ emptyLegAssign = (2 : K) ∧
     TwinLE K (oneLongThetaInc 2 2) (theta322Prem false 1 713) 2) ∧
    (evalFullTNK (oneLongThetaInc 2 2) (hankelTensor K hankel16 false) ∅ emptyLegAssign = (4 : K) ∧
     evalFullTNK (oneLongThetaInc 2 2) (hankelTensor K hankel16 true) ∅ emptyLegAssign = (2 : K) ∧
     TwinLE K (oneLongThetaInc 2 2) (theta322Prem false 16 2633) 2) := by
  have h1 := checkHankelSpec_sound h2 hankel256_ok
  have h2' := checkHankelSpec_sound h2 hankel1_ok
  have h3 := checkHankelSpec_sound h2 hankel16_ok
  exact ⟨⟨h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩, ⟨h2'.2.2.1, h2'.2.2.2.1, h2'.2.2.2.2⟩,
    ⟨h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2⟩⟩


end NegativeWitnesses
end Theta322WordsAndWitnesses
end R18
end Causality
