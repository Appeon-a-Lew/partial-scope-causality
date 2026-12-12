import Causality.TCMultiSplitSwap
import Causality.TCCyclicLRProj
import Mathlib.LinearAlgebra.Trace

/-!
# Strict 6-Level Separation (`TCMultiSplit ⊊ TCLevel6`) & Level-7 Nilpotent-Quotient Trace Theorem

This file establishes TWO major milestones toward general completeness of partial-scope causal
identifiability over all finite domains (`PGIdentifiable`):

## Part 1: Strict 6-Level Separation `TCMultiSplit ⊊ TCLevel6` on `G6_Cycle5` (`n = 6`, 5 premises)
1. **`Inv6` (`ALLOWED_C5`, 11 canonical atoms) & `TCMultiSplitDerivable_preserves_Inv6`:**
   Proves that ALL 10 constructors of `TCMultiSplitDerivable` (`input`, `empty`, `canon_down`,
   `canon_up`, `r1`, `r2`, `r4`, `r3`, `hg`, `multiSplitFactorSwapProj`) preserve the 11-atom
   inductive invariant `Inv6 X P` on `G6_Cycle5` (`0→1→2→3→4→5, 0→5`) with premises `S5_Cycle5`:
   - `r3` is proved as a 10-line corollary of `hg` on `Fin 3` (`![A, Mid, L]`, `𝒥 = {{0,1},{1,2},{1}}`)!
   - `hg` projects arbitrary `BlockPartition G6_Cycle5 S` onto vertex-level `VFlipStep` on `B6`,
     killing every non-`Inv6` `(X, P)` by (a) an uncovered vertex, (b) one of 4 GF(2) parity masks
     `{0,1,2}`, `{0,1,2,3,4}`, `{1,2,4}`, `{0,3,4}`, or (c) the exact 10-state reachable invariant
     for `({5}, univ)`.
   - `multiSplitFactorSwapProj` proves the universal vertex-pinning theorem (`ms_pin1_core`): for
     EVERY valid `multiSplitFactorSwapProj` configuration targeting a non-`Inv6` `(X_T, P_T)`,
     vertex `1` MUST belong to `S.biUnion F` for EVERY `S ∈ ℱ`, yielding a universal index `i₀ : K`
     in EVERY `S ∈ ℱ`, contradicting `no_universal_idx_full`!
2. **Level-6 Calculus `TCLevel6Derivable` & Strict Separation:**
   - `TCLevel6Derivable` (`TCMultiSplit` + `admgCyclic5_PGIdentifiable`), `TCLevel6Derivable.sound`,
     `TCMultiSplitDerivable.toTCLevel6`.
   - `g6_cycle5_target_TCLevel6Identifies`: `TCLevel6Identifies G6_Cycle5 S5_Cycle5 {5} ∅`.
   - `g6_cycle5_target_not_TCMultiSplitIdentifies`: `¬ TCMultiSplitIdentifies G6_Cycle5 S5_Cycle5 {5} ∅`.
   - `tcMultiSplit_incomplete_general` and `tcLevel6_strictly_stronger_than_tcMultiSplit`!

## Part 2: Level-7 Infinite-`k` Nilpotent-Quotient Trace Theorem (`nilpotent_quotient_trace_eq`)
3. **`nilpotent_quotient_trace_eq` (All `k : ℕ`, ZERO positivity, ZERO rank/invertibility assumptions!):**
   For ANY finite index types `m n`, ANY real matrices `A : Matrix m n ℝ`, `B : Matrix n m ℝ`,
   ANY `k : ℕ`, and ANY generalized inverse `G : Matrix n m ℝ` of `(A * B) ^ k * A`:
   ```
   (A * B).trace = ((A * B) ^ (k + 1) * A * G).trace
   ```
   Proved in ~20 lines by setting `P := X_k * G`, `Q := 1 - P`, showing `Q * C * P = 0`,
   `(Q * C * Q) ^ (k + 1) = Q * X_k * B * Q = 0` (nilpotent!), hence `(Q * C * Q).trace = 0` via
   `Matrix.isNilpotent_trace_of_isNilpotent`!
4. **`nilpotent_quotient_trace_id`, `three_factor_nilpotent_trace_eq`, `cyclic6_nilpotent_trace_eq`:**
   Explicitly identifies `Tr(X * Y * Z)` from ONLY `{X * Y, Y, Z * X}` (ZERO positivity, ZERO rank),
   and resolves the 6-factor cycle `M₀ M₁ M₂ M₃ M₄ M₅` from only 3 cyclic arcs
   `{M₀ M₁ M₂ M₃ M₄, M₄, M₅ M₀ M₁ M₂ M₃}` via winding numbers 2 & 3!
-/

namespace Causality
namespace TCCyclic5Separation

/-! ### Part 1a: Pure Computable `Bool`-6-Tuple Algebra `B6` (Zero `Classical`, Zero `Finset` Overhead) -/

section B6Core

/-- Compact 6-bit Boolean vector representing a subset of `Fin 6` for instant kernel reduction. -/
structure B6 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  deriving DecidableEq, Repr

def memB6 (v : Fin 6) (x : B6) : Bool :=
  match v with
  | ⟨0, _⟩ => x.b0
  | ⟨1, _⟩ => x.b1
  | ⟨2, _⟩ => x.b2
  | ⟨3, _⟩ => x.b3
  | ⟨4, _⟩ => x.b4
  | ⟨5, _⟩ => x.b5

def emptyB6 : B6 := ⟨false, false, false, false, false, false⟩
def univB6 : B6 := ⟨true, true, true, true, true, true⟩
def x5B6 : B6 := ⟨false, false, false, false, false, true⟩

def interB6 (a b : B6) : B6 :=
  ⟨a.b0 && b.b0, a.b1 && b.b1, a.b2 && b.b2, a.b3 && b.b3, a.b4 && b.b4, a.b5 && b.b5⟩

def unionB6 (a b : B6) : B6 :=
  ⟨a.b0 || b.b0, a.b1 || b.b1, a.b2 || b.b2, a.b3 || b.b3, a.b4 || b.b4, a.b5 || b.b5⟩

def sdiffB6 (a b : B6) : B6 :=
  ⟨a.b0 && !b.b0, a.b1 && !b.b1, a.b2 && !b.b2, a.b3 && !b.b3, a.b4 && !b.b4, a.b5 && !b.b5⟩

def subB6 (a b : B6) : Bool :=
  (!a.b0 || b.b0) && (!a.b1 || b.b1) && (!a.b2 || b.b2) &&
  (!a.b3 || b.b3) && (!a.b4 || b.b4) && (!a.b5 || b.b5)

def disjB6 (a b : B6) : Bool :=
  !(a.b0 && b.b0) && !(a.b1 && b.b1) && !(a.b2 && b.b2) &&
  !(a.b3 && b.b3) && !(a.b4 && b.b4) && !(a.b5 && b.b5)

def parityB6 (a : B6) : Bool :=
  xor (xor (xor (xor (xor a.b0 a.b1) a.b2) a.b3) a.b4) a.b5

/-- Parents in `G6_Cycle5` (`0→1→2→3→4→5, 0→5`). -/
def paB6 (s : B6) : B6 :=
  ⟨s.b1 || s.b5, s.b2, s.b3, s.b4, s.b5, false⟩

/-- Ancestors of `X` inside `P` in `G6_Cycle5` (`0→1→2→3→4→5, 0→5`), computed in 6 Boolean ops. -/
def ancB6 (P X : B6) : B6 :=
  let a5 := P.b5 && X.b5
  let a4 := P.b4 && (X.b4 || a5)
  let a3 := P.b3 && (X.b3 || a4)
  let a2 := P.b2 && (X.b2 || a3)
  let a1 := P.b1 && (X.b1 || a2)
  let a0 := P.b0 && (X.b0 || a1 || a5)
  ⟨a0, a1, a2, a3, a4, a5⟩

/-- `openIdx G6_Cycle5 X P U` on `B6`. -/
def openIdxB6 (X P U : B6) : B6 :=
  interB6 U (unionB6 X (paB6 (sdiffB6 P U)))

/-- Exact 11 canonical atoms `(X, ancIn P X)` derivable in `TCMultiSplit` on `G6_Cycle5`. -/
def allowedC5B6 (X A : B6) : Bool :=
  (X == ⟨false, false, false, false, false, false⟩ && A == ⟨false, false, false, false, false, false⟩) ||
  (X == ⟨false, true,  false, false, false, false⟩ && A == ⟨true,  true,  false, false, false, false⟩) ||
  (X == ⟨false, false, false, false, false, true ⟩ && A == ⟨true,  false, false, false, false, true ⟩) ||
  (X == ⟨false, false, true,  false, false, false⟩ && A == ⟨false, true,  true,  false, false, false⟩) ||
  (X == ⟨false, false, false, false, false, true ⟩ && A == ⟨true,  false, false, false, true,  true ⟩) ||
  (X == ⟨false, false, false, true,  false, false⟩ && A == ⟨true,  true,  true,  true,  false, false⟩) ||
  (X == ⟨false, true,  false, false, false, true ⟩ && A == ⟨true,  true,  false, false, true,  true ⟩) ||
  (X == ⟨false, false, false, false, false, true ⟩ && A == ⟨true,  false, false, true,  true,  true ⟩) ||
  (X == ⟨false, false, false, false, true,  false⟩ && A == ⟨false, true,  true,  true,  true,  false⟩) ||
  (X == ⟨false, false, false, true,  false, true ⟩ && A == ⟨true,  true,  true,  true,  false, true ⟩) ||
  (X == ⟨false, true,  false, false, false, true ⟩ && A == ⟨true,  true,  false, true,  true,  true ⟩)

def inv6B6 (X P : B6) : Bool :=
  allowedC5B6 (interB6 X P) (ancB6 P (interB6 X P))

/-- Fast list-free universal quantifier over all 64 elements of `B6`. -/
def forallB6 (f : B6 → Bool) : Bool :=
  let g1 (b0 : Bool) :=
    let g2 (b1 : Bool) :=
      let g3 (b2 : Bool) :=
        let g4 (b3 : Bool) :=
          let g5 (b4 : Bool) := f ⟨b0, b1, b2, b3, b4, false⟩ && f ⟨b0, b1, b2, b3, b4, true⟩
          g5 false && g5 true
        g4 false && g4 true
      g3 false && g3 true
    g2 false && g2 true
  g1 false && g1 true

lemma forallB6_spec {f : B6 → Bool} (h : forallB6 f = true) (x : B6) : f x = true := by
  cases x with
  | mk b0 b1 b2 b3 b4 b5 =>
    dsimp only [forallB6] at h
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
      simp_all [Bool.and_eq_true]

/-- Fast cube quantifier over each of the 11 `ALLOWED_C5` branches of `(X, P)` with `X ⊆ P` and `inv6B6 X P`. -/
def forallB1 (f : Bool → Bool) : Bool := f false && f true
def forallB2 (f : Bool → Bool → Bool) : Bool := forallB1 fun a => forallB1 fun b => f a b
def forallB3 (f : Bool → Bool → Bool → Bool) : Bool := forallB1 fun a => forallB2 fun b c => f a b c
def forallB4 (f : Bool → Bool → Bool → Bool → Bool) : Bool :=
  forallB1 fun a => forallB3 fun b c d => f a b c d

def forallValid112 (f : B6 → B6 → Bool) : Bool :=
  -- Branch 0 (64): X = ∅, P arbitrary
  (forallB6 fun P => f emptyB6 P) &&
  -- Branch 1 (16): X = {1}, P = ⟨T, T, b2, b3, b4, b5⟩
  (forallB4 fun b2 b3 b4 b5 => f ⟨false, true, false, false, false, false⟩ ⟨true, true, b2, b3, b4, b5⟩) &&
  -- Branch 2 (8): X = {5}, P = ⟨T, b1, b2, b3, F, T⟩
  (forallB3 fun b1 b2 b3 => f ⟨false, false, false, false, false, true⟩ ⟨true, b1, b2, b3, false, true⟩) &&
  -- Branch 3 (8): X = {2}, P = ⟨F, T, T, b3, b4, b5⟩
  (forallB3 fun b3 b4 b5 => f ⟨false, false, true, false, false, false⟩ ⟨false, true, true, b3, b4, b5⟩) &&
  -- Branch 4 (4): X = {5}, P = ⟨T, b1, b2, F, T, T⟩
  (forallB2 fun b1 b2 => f ⟨false, false, false, false, false, true⟩ ⟨true, b1, b2, false, true, true⟩) &&
  -- Branch 5 (4): X = {3}, P = ⟨T, T, T, T, b4, b5⟩
  (forallB2 fun b4 b5 => f ⟨false, false, false, true, false, false⟩ ⟨true, true, true, true, b4, b5⟩) &&
  -- Branch 6 (2): X = {1, 5}, P = ⟨T, T, b2, F, T, T⟩
  (forallB1 fun b2 => f ⟨false, true, false, false, false, true⟩ ⟨true, true, b2, false, true, true⟩) &&
  -- Branch 7 (2): X = {5}, P = ⟨T, b1, F, T, T, T⟩
  (forallB1 fun b1 => f ⟨false, false, false, false, false, true⟩ ⟨true, b1, false, true, true, true⟩) &&
  -- Branch 8 (2): X = {4}, P = ⟨F, T, T, T, T, b5⟩
  (forallB1 fun b5 => f ⟨false, false, false, false, true, false⟩ ⟨false, true, true, true, true, b5⟩) &&
  -- Branch 9 (1): X = {3, 5}, P = ⟨T, T, T, T, F, T⟩
  f ⟨false, false, false, true, false, true⟩ ⟨true, true, true, true, false, true⟩ &&
  -- Branch 10 (1): X = {1, 5}, P = ⟨T, T, F, T, T, T⟩
  f ⟨false, true, false, false, false, true⟩ ⟨true, true, false, true, true, true⟩

private lemma forallB1_spec {f : Bool → Bool} (h : forallB1 f = true) (a : Bool) : f a = true := by
  cases a <;> simp_all [forallB1]

private lemma forallB2_spec {f : Bool → Bool → Bool} (h : forallB2 f = true) (a b : Bool) :
    f a b = true := by
  cases a <;> cases b <;> simp_all [forallB2, forallB1]

private lemma forallB3_spec {f : Bool → Bool → Bool → Bool} (h : forallB3 f = true) (a b c : Bool) :
    f a b c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [forallB3, forallB2, forallB1]

private lemma forallB4_spec {f : Bool → Bool → Bool → Bool → Bool} (h : forallB4 f = true)
    (a b c d : Bool) : f a b c d = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [forallB4, forallB3, forallB2, forallB1]

private lemma bool_and_eq_left_of_imp {a b : Bool} (h : (!a || b) = true) : (a && b) = a := by
  cases a <;> cases b <;> simp_all

private lemma interB6_comm (A B : B6) : interB6 A B = interB6 B A := by
  cases A; cases B; simp [interB6, Bool.and_comm]

private lemma interB6_eq_left_of_sub {A B : B6} (h : subB6 A B = true) : interB6 A B = A := by
  cases A; cases B
  simp only [subB6, Bool.and_eq_true] at h
  simp only [interB6, B6.mk.injEq]
  exact ⟨bool_and_eq_left_of_imp h.1.1.1.1.1, bool_and_eq_left_of_imp h.1.1.1.1.2,
         bool_and_eq_left_of_imp h.1.1.1.2, bool_and_eq_left_of_imp h.1.1.2,
         bool_and_eq_left_of_imp h.1.2, bool_and_eq_left_of_imp h.2⟩

lemma inv6B6_empty (P : B6) : inv6B6 emptyB6 P = true := by
  cases P; simp [inv6B6, emptyB6, interB6, ancB6, allowedC5B6]

lemma forallValid112_spec {f : B6 → B6 → Bool} (h : forallValid112 f = true)
    {X P : B6} (hsub : subB6 X P = true) (hinv : inv6B6 X P = true) : f X P = true := by
  have hXP : interB6 X P = X := interB6_eq_left_of_sub hsub
  -- Split `h` into the 11 branches
  dsimp only [forallValid112] at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  simp only [inv6B6, hXP, allowedC5B6, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hinv
  rcases hinv with ((((((((((⟨rfl, hA⟩ | ⟨rfl, hA⟩) | ⟨rfl, hA⟩) | ⟨rfl, hA⟩) | ⟨rfl, hA⟩) |
    ⟨rfl, hA⟩) | ⟨rfl, hA⟩) | ⟨rfl, hA⟩) | ⟨rfl, hA⟩) | ⟨rfl, hA⟩) | ⟨rfl, hA⟩)
  · exact forallB6_spec h0 P
  · cases P with | mk p0 p1 p2 p3 p4 p5 =>
      have hp0 : p0 = true := by cases p0 <;> cases p1 <;> simp_all [ancB6]
      have hp1 : p1 = true := by cases p0 <;> cases p1 <;> simp_all [ancB6]
      subst hp0; subst hp1; exact forallB4_spec h1 p2 p3 p4 p5
  · cases P with | mk p0 p1 p2 p3 p4 p5 =>
      have hp0 : p0 = true := by cases p0 <;> cases p5 <;> simp_all [ancB6]
      have hp4 : p4 = false := by cases p4 <;> cases p5 <;> simp_all [ancB6]
      have hp5 : p5 = true := by cases p5 <;> simp_all [ancB6]
      subst hp0; subst hp4; subst hp5; exact forallB3_spec h2 p1 p2 p3
  · cases P with | mk p0 p1 p2 p3 p4 p5 =>
      have hp0 : p0 = false := by cases p0 <;> cases p1 <;> cases p2 <;> simp_all [ancB6]
      have hp1 : p1 = true := by cases p1 <;> cases p2 <;> simp_all [ancB6]
      have hp2 : p2 = true := by cases p2 <;> simp_all [ancB6]
      subst hp0; subst hp1; subst hp2; exact forallB3_spec h3 p3 p4 p5
  · cases P with | mk p0 p1 p2 p3 p4 p5 =>
      have hp0 : p0 = true := by cases p0 <;> cases p5 <;> simp_all [ancB6]
      have hp3 : p3 = false := by cases p3 <;> cases p4 <;> cases p5 <;> simp_all [ancB6]
      have hp4 : p4 = true := by cases p4 <;> cases p5 <;> simp_all [ancB6]
      have hp5 : p5 = true := by cases p5 <;> simp_all [ancB6]
      subst hp0; subst hp3; subst hp4; subst hp5; exact forallB2_spec h4 p1 p2
  · cases P with | mk p0 p1 p2 p3 p4 p5 =>
      have hp0 : p0 = true := by cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;> simp_all [ancB6]
      have hp1 : p1 = true := by cases p1 <;> cases p2 <;> cases p3 <;> simp_all [ancB6]
      have hp2 : p2 = true := by cases p2 <;> cases p3 <;> simp_all [ancB6]
      have hp3 : p3 = true := by cases p3 <;> simp_all [ancB6]
      subst hp0; subst hp1; subst hp2; subst hp3; exact forallB2_spec h5 p4 p5
  · cases P with | mk p0 p1 p2 p3 p4 p5 =>
      have hp0 : p0 = true := by cases p0 <;> cases p5 <;> simp_all [ancB6]
      have hp1 : p1 = true := by cases p1 <;> simp_all [ancB6]
      have hp3 : p3 = false := by cases p3 <;> cases p4 <;> cases p5 <;> simp_all [ancB6]
      have hp4 : p4 = true := by cases p4 <;> cases p5 <;> simp_all [ancB6]
      have hp5 : p5 = true := by cases p5 <;> simp_all [ancB6]
      subst hp0; subst hp1; subst hp3; subst hp4; subst hp5; exact forallB1_spec h6 p2
  · cases P with | mk p0 p1 p2 p3 p4 p5 =>
      have hp0 : p0 = true := by cases p0 <;> cases p5 <;> simp_all [ancB6]
      have hp2 : p2 = false := by cases p2 <;> cases p3 <;> cases p4 <;> cases p5 <;> simp_all [ancB6]
      have hp3 : p3 = true := by cases p3 <;> cases p4 <;> cases p5 <;> simp_all [ancB6]
      have hp4 : p4 = true := by cases p4 <;> cases p5 <;> simp_all [ancB6]
      have hp5 : p5 = true := by cases p5 <;> simp_all [ancB6]
      subst hp0; subst hp2; subst hp3; subst hp4; subst hp5; exact forallB1_spec h7 p1
  · cases P with | mk p0 p1 p2 p3 p4 p5 =>
      have hp0 : p0 = false := by cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> simp_all [ancB6]
      have hp1 : p1 = true := by cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> simp_all [ancB6]
      have hp2 : p2 = true := by cases p2 <;> cases p3 <;> cases p4 <;> simp_all [ancB6]
      have hp3 : p3 = true := by cases p3 <;> cases p4 <;> simp_all [ancB6]
      have hp4 : p4 = true := by cases p4 <;> simp_all [ancB6]
      subst hp0; subst hp1; subst hp2; subst hp3; subst hp4; exact forallB1_spec h8 p5
  · cases P with | mk p0 p1 p2 p3 p4 p5 =>
      have hp0 : p0 = true := by cases p0 <;> cases p5 <;> simp_all [ancB6]
      have hp1 : p1 = true := by cases p1 <;> cases p2 <;> cases p3 <;> simp_all [ancB6]
      have hp2 : p2 = true := by cases p2 <;> cases p3 <;> simp_all [ancB6]
      have hp3 : p3 = true := by cases p3 <;> simp_all [ancB6]
      have hp4 : p4 = false := by cases p4 <;> cases p5 <;> simp_all [ancB6]
      have hp5 : p5 = true := by cases p5 <;> simp_all [ancB6]
      subst hp0; subst hp1; subst hp2; subst hp3; subst hp4; subst hp5; exact h9
  · cases P with | mk p0 p1 p2 p3 p4 p5 =>
      have hp0 : p0 = true := by cases p0 <;> cases p5 <;> simp_all [ancB6]
      have hp1 : p1 = true := by cases p1 <;> simp_all [ancB6]
      have hp2 : p2 = false := by cases p2 <;> cases p3 <;> cases p4 <;> cases p5 <;> simp_all [ancB6]
      have hp3 : p3 = true := by cases p3 <;> cases p4 <;> cases p5 <;> simp_all [ancB6]
      have hp4 : p4 = true := by cases p4 <;> cases p5 <;> simp_all [ancB6]
      have hp5 : p5 = true := by cases p5 <;> simp_all [ancB6]
      subst hp0; subst hp1; subst hp2; subst hp3; subst hp4; subst hp5; exact h10

/-! #### Fast Pure-`B6` Kernel Lemmas for `r1`, `r4`, `hg`, and `multiSplitFactorSwapProj` -/

/-- `r1` on `B6`: `Inv6` is downward closed in `X` (`X' ⊆ X ⊆ P`). -/
private def r1CheckB6 (X P : B6) : Bool :=
  forallB6 fun X' => !subB6 X' X || inv6B6 X' P

private lemma r1CheckB6_all : forallValid112 r1CheckB6 = true := by decide

lemma inv6B6_mono_left {X X' P : B6} (hXP : subB6 X P = true) (hX'X : subB6 X' X = true)
    (hinv : inv6B6 X P = true) : inv6B6 X' P = true := by
  have h1 := forallB6_spec (forallValid112_spec r1CheckB6_all hXP hinv) X'
  simp [hX'X] at h1
  exact h1

/-- `r4` on `B6`: if `inv6B6 X_U A_U` (`X_U ⊆ A_U`), and `T ⊆ A_U` has every edge between
`T` and `A_U \ T` sourcing in `X_U`, then `inv6B6 (X_U ∩ T) T`! -/
private def r4EdgeCondB6 (XU AU T : B6) : Bool :=
  let A1 := sdiffB6 AU T
  subB6 (interB6 A1 (paB6 T)) XU && subB6 (interB6 T (paB6 A1)) XU

private def r4CheckB6 (XU AU : B6) : Bool :=
  forallB6 fun T => !subB6 T AU || !r4EdgeCondB6 XU AU T || inv6B6 (interB6 XU T) T

private lemma r4CheckB6_all : forallValid112 r4CheckB6 = true := by decide

lemma inv6B6_r4_core {XU AU T : B6} (hXUAU : subB6 XU AU = true) (hinv : inv6B6 XU AU = true)
    (hT : subB6 T AU = true) (hedge : r4EdgeCondB6 XU AU T = true) :
    inv6B6 (interB6 XU T) T = true := by
  have h1 := forallB6_spec (forallValid112_spec r4CheckB6_all hXUAU hinv) T
  simp [hT, hedge] at h1
  exact h1

/-- `hg` obstruction on `B6`:
For every `(X, P)` with `X ⊆ P` and `¬ inv6B6 X P`, EITHER:
1. Some vertex `v ∈ P` belongs to NO `U ⊆ P` with `inv6B6 (openIdxB6 X P U) U`, OR
2. One of the 4 GF(2) parity masks `W ∈ {{0,1,2}, {0,1,2,3,4}, {1,2,4}, {0,3,4}}` satisfies
   `W ⊆ P`, `parityB6 W = true`, and `parityB6 (U ∩ W) = false` for all valid `U ⊆ P`, OR
3. `(X, P) = ({5}, univ)`. -/
def Wmask1 : B6 := ⟨true,  true,  true,  false, false, false⟩
def Wmask2 : B6 := ⟨true,  true,  true,  true,  true,  false⟩
def Wmask3 : B6 := ⟨false, true,  true,  false, true,  false⟩
def Wmask4 : B6 := ⟨true,  false, false, true,  true,  false⟩

def uncovCheckB6 (X P : B6) (v : Fin 6) : Bool :=
  memB6 v P &&
  forallB6 fun U => !subB6 U P || !inv6B6 (openIdxB6 X P U) U || !memB6 v U

def parityMaskCheckB6 (X P W : B6) : Bool :=
  subB6 W P && parityB6 W &&
  forallB6 fun U => !subB6 U P || !inv6B6 (openIdxB6 X P U) U || !parityB6 (interB6 U W)

def hgObstrB6 (X P : B6) : Bool :=
  (uncovCheckB6 X P 0 || uncovCheckB6 X P 1 || uncovCheckB6 X P 2 ||
   uncovCheckB6 X P 3 || uncovCheckB6 X P 4 || uncovCheckB6 X P 5) ||
  (parityMaskCheckB6 X P Wmask1 || parityMaskCheckB6 X P Wmask2 ||
   parityMaskCheckB6 X P Wmask3 || parityMaskCheckB6 X P Wmask4) ||
  (X == x5B6 && P == univB6)

private def hgCheckOneP (P : B6) : Bool :=
  forallB6 fun X => !subB6 X P || inv6B6 X P || hgObstrB6 X P

private lemma hgCheck_FF : forallB4 (fun b1 b2 b3 b4 => hgCheckOneP ⟨false, b1, b2, b3, b4, false⟩) = true := by decide
private lemma hgCheck_FT : forallB4 (fun b1 b2 b3 b4 => hgCheckOneP ⟨false, b1, b2, b3, b4, true⟩) = true := by decide
private lemma hgCheck_TF : forallB4 (fun b1 b2 b3 b4 => hgCheckOneP ⟨true, b1, b2, b3, b4, false⟩) = true := by decide
private lemma hgCheck_TTF : forallB3 (fun b2 b3 b4 => hgCheckOneP ⟨true, false, b2, b3, b4, true⟩) = true := by decide
private lemma hgCheck_TTT : forallB3 (fun b2 b3 b4 => hgCheckOneP ⟨true, true, b2, b3, b4, true⟩) = true := by decide

lemma hgObstrB6_of_not_inv6 {X P : B6} (hXP : subB6 X P = true) (hnot : inv6B6 X P = false) :
    hgObstrB6 X P = true := by
  have hP : hgCheckOneP P = true := by
    cases P with
    | mk p0 p1 p2 p3 p4 p5 =>
      cases p0 <;> cases p5
      · exact forallB4_spec hgCheck_FF p1 p2 p3 p4
      · exact forallB4_spec hgCheck_FT p1 p2 p3 p4
      · exact forallB4_spec hgCheck_TF p1 p2 p3 p4
      · cases p1
        · exact forallB3_spec hgCheck_TTF p2 p3 p4
        · exact forallB3_spec hgCheck_TTT p2 p3 p4
  have hX := forallB6_spec hP X
  simp [hXP, hnot] at hX
  exact hX

/-- Exact 10-state reachable set for `X = {5}, P = univ` under vertex-level `FlipStep`. -/
def isR10 (s : B6) : Bool :=
  s == ⟨false, false, false, false, false, false⟩ ||
  s == ⟨true,  true,  true,  true,  false, true ⟩ ||
  s == ⟨true,  true,  false, true,  true,  true ⟩ ||
  s == ⟨true,  true,  false, false, true,  true ⟩ ||
  s == ⟨true,  false, false, true,  false, true ⟩ ||
  s == ⟨false, true,  true,  false, false, false⟩ ||
  s == ⟨false, true,  true,  true,  false, false⟩ ||
  s == ⟨false, true,  true,  true,  true,  false⟩ ||
  s == ⟨false, false, false, true,  false, false⟩ ||
  s == ⟨false, false, false, true,  true,  false⟩

private lemma isR10_closed_all :
    (forallB6 fun s => !isR10 s ||
      forallB6 fun U => !inv6B6 (openIdxB6 x5B6 univB6 U) U ||
        ((!subB6 U s || isR10 (sdiffB6 s U)) &&
         (!disjB6 U s || isR10 (unionB6 s U)))) = true := by decide

lemma isR10_closed {s U : B6} (hs : isR10 s = true) (hU : inv6B6 (openIdxB6 x5B6 univB6 U) U = true) :
    (subB6 U s = true → isR10 (sdiffB6 s U) = true) ∧
    (disjB6 U s = true → isR10 (unionB6 s U) = true) := by
  have h1 := forallB6_spec (by
    have h0 := forallB6_spec isR10_closed_all s
    simp [hs] at h0; exact h0) U
  simp only [hU, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
  constructor
  · intro hsub; have := h1.1; simp [hsub] at this; exact this
  · intro hdisj; have := h1.2; simp [hdisj] at this; exact this

/-- **Universal Vertex-1 Pinning Theorem (`msPin1B6_core`):**
For ANY two `Inv6`-valid pairs `(XK, PK)` and `(XS, PS)` with `1 ∉ PK ∩ PS` and the
`multiSplitFactorSwapProj` dependency + coupling conditions, the maximum possible target
`maxXT := (XK \ SF) ∪ ((XS ∩ SF) \ IA) ∪ (XS ∩ PW)` ALREADY satisfies `inv6B6 maxXT (PK ∪ PS)`! -/
def msPin1PairCheck (XK PK XS PS : B6) : Bool :=
  let SF := interB6 PK PS
  let PW := sdiffB6 PS PK
  let IA := sdiffB6 PK XK
  if SF.b1 then true
  else if !disjB6 (unionB6 PW (paB6 PW)) IA then true
  else if !subB6 (interB6 SF IA) XS then true
  else if !disjB6 (paB6 (sdiffB6 PK SF)) (sdiffB6 PW XS) then true
  else
    let maxXT := unionB6 (unionB6 (sdiffB6 XK SF) (sdiffB6 (interB6 XS SF) IA)) (interB6 XS PW)
    inv6B6 maxXT (unionB6 PK PS)

private def msCheckOuter (XK PK : B6) : Bool :=
  forallValid112 (fun XS PS => msPin1PairCheck XK PK XS PS)

-- Check all 11 outer branches (splitting Branch 0's 64 into two 32-case halves for instant kernel eval).
private lemma ms_br0F : forallB4 (fun b1 b2 b3 b4 =>
    forallB1 (fun b5 => msCheckOuter emptyB6 ⟨false, b1, b2, b3, b4, b5⟩)) = true := by decide
private lemma ms_br0T : forallB4 (fun b1 b2 b3 b4 =>
    forallB1 (fun b5 => msCheckOuter emptyB6 ⟨true, b1, b2, b3, b4, b5⟩)) = true := by decide
private lemma ms_br1 : forallB4 (fun b2 b3 b4 b5 =>
    msCheckOuter ⟨false, true, false, false, false, false⟩ ⟨true, true, b2, b3, b4, b5⟩) = true := by decide
private lemma ms_br2 : forallB3 (fun b1 b2 b3 =>
    msCheckOuter ⟨false, false, false, false, false, true⟩ ⟨true, b1, b2, b3, false, true⟩) = true := by decide
private lemma ms_br3 : forallB3 (fun b3 b4 b5 =>
    msCheckOuter ⟨false, false, true, false, false, false⟩ ⟨false, true, true, b3, b4, b5⟩) = true := by decide
private lemma ms_br4_10 :
    (forallB2 fun b1 b2 => msCheckOuter ⟨false, false, false, false, false, true⟩ ⟨true, b1, b2, false, true, true⟩) &&
    (forallB2 fun b4 b5 => msCheckOuter ⟨false, false, false, true, false, false⟩ ⟨true, true, true, true, b4, b5⟩) &&
    (forallB1 fun b2 => msCheckOuter ⟨false, true, false, false, false, true⟩ ⟨true, true, b2, false, true, true⟩) &&
    (forallB1 fun b1 => msCheckOuter ⟨false, false, false, false, false, true⟩ ⟨true, b1, false, true, true, true⟩) &&
    (forallB1 fun b5 => msCheckOuter ⟨false, false, false, false, true, false⟩ ⟨false, true, true, true, true, b5⟩) &&
    msCheckOuter ⟨false, false, false, true, false, true⟩ ⟨true, true, true, true, false, true⟩ &&
    msCheckOuter ⟨false, true, false, false, false, true⟩ ⟨true, true, false, true, true, true⟩ = true := by decide

private lemma forallB6_of_split {f : B6 → Bool}
    (hF : forallB4 (fun b1 b2 b3 b4 => forallB1 (fun b5 => f ⟨false, b1, b2, b3, b4, b5⟩)) = true)
    (hT : forallB4 (fun b1 b2 b3 b4 => forallB1 (fun b5 => f ⟨true, b1, b2, b3, b4, b5⟩)) = true) :
    forallB6 f = true := by
  have hall : ∀ x : B6, f x = true := by
    rintro ⟨b0, b1, b2, b3, b4, b5⟩
    cases b0
    · exact forallB1_spec (forallB4_spec hF b1 b2 b3 b4) b5
    · exact forallB1_spec (forallB4_spec hT b1 b2 b3 b4) b5
  dsimp only [forallB6]
  simp only [hall, Bool.and_self]

private lemma forallValid112_of_parts {f : B6 → B6 → Bool}
    (h0F : forallB4 (fun b1 b2 b3 b4 => forallB1 (fun b5 => f emptyB6 ⟨false, b1, b2, b3, b4, b5⟩)) = true)
    (h0T : forallB4 (fun b1 b2 b3 b4 => forallB1 (fun b5 => f emptyB6 ⟨true, b1, b2, b3, b4, b5⟩)) = true)
    (h1 : forallB4 (fun b2 b3 b4 b5 => f ⟨false, true, false, false, false, false⟩ ⟨true, true, b2, b3, b4, b5⟩) = true)
    (h2 : forallB3 (fun b1 b2 b3 => f ⟨false, false, false, false, false, true⟩ ⟨true, b1, b2, b3, false, true⟩) = true)
    (h3 : forallB3 (fun b3 b4 b5 => f ⟨false, false, true, false, false, false⟩ ⟨false, true, true, b3, b4, b5⟩) = true)
    (h410 :
      ((forallB2 fun b1 b2 => f ⟨false, false, false, false, false, true⟩ ⟨true, b1, b2, false, true, true⟩) &&
       (forallB2 fun b4 b5 => f ⟨false, false, false, true, false, false⟩ ⟨true, true, true, true, b4, b5⟩) &&
       (forallB1 fun b2 => f ⟨false, true, false, false, false, true⟩ ⟨true, true, b2, false, true, true⟩) &&
       (forallB1 fun b1 => f ⟨false, false, false, false, false, true⟩ ⟨true, b1, false, true, true, true⟩) &&
       (forallB1 fun b5 => f ⟨false, false, false, false, true, false⟩ ⟨false, true, true, true, true, b5⟩) &&
       f ⟨false, false, false, true, false, true⟩ ⟨true, true, true, true, false, true⟩ &&
       f ⟨false, true, false, false, false, true⟩ ⟨true, true, false, true, true, true⟩) = true) :
    forallValid112 f = true := by
  have h0 : (forallB6 fun P => f emptyB6 P) = true := forallB6_of_split h0F h0T
  simp only [Bool.and_eq_true] at h410
  simp only [forallValid112, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h410.1.1.1.1.1.1⟩, h410.1.1.1.1.1.2⟩,
    h410.1.1.1.1.2⟩, h410.1.1.1.2⟩, h410.1.1.2⟩, h410.1.2⟩, h410.2⟩

lemma msPin1B6_core {XK PK XS PS : B6}
    (hXK : subB6 XK PK = true) (hK : inv6B6 XK PK = true)
    (hXS : subB6 XS PS = true) (hS : inv6B6 XS PS = true)
    (h1 : (interB6 PK PS).b1 = false)
    (hPW_IA : disjB6 (unionB6 (sdiffB6 PS PK) (paB6 (sdiffB6 PS PK))) (sdiffB6 PK XK) = true)
    (hSF_IA : subB6 (interB6 (interB6 PK PS) (sdiffB6 PK XK)) XS = true)
    (hCoup : disjB6 (paB6 (sdiffB6 PK (interB6 PK PS))) (sdiffB6 (sdiffB6 PS PK) XS) = true) :
    inv6B6 (unionB6 (unionB6 (sdiffB6 XK (interB6 PK PS))
      (sdiffB6 (interB6 XS (interB6 PK PS)) (sdiffB6 PK XK)))
      (interB6 XS (sdiffB6 PS PK))) (unionB6 PK PS) = true := by
  have hall : forallValid112 msCheckOuter = true :=
    forallValid112_of_parts ms_br0F ms_br0T ms_br1 ms_br2 ms_br3 ms_br4_10
  have hpair := forallValid112_spec (forallValid112_spec hall hXK hK) hXS hS
  simp only [msPin1PairCheck, h1, Bool.false_eq_true, ↓reduceIte, hPW_IA, Bool.not_true,
    hSF_IA, hCoup] at hpair
  exact hpair

end B6Core

/-! ### Part 1b: Bridge Between `Finset (Fin 6)` on `G6_Cycle5` and `B6` -/

open scoped BigOperators Classical Matrix
open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness
  TCFactorSwapProj TCMultiSplitSwap TCCyclicLRProj

section G6Bridge

def toB6 (S : Finset (Fin 6)) : B6 :=
  ⟨decide ((0 : Fin 6) ∈ S), decide ((1 : Fin 6) ∈ S), decide ((2 : Fin 6) ∈ S),
   decide ((3 : Fin 6) ∈ S), decide ((4 : Fin 6) ∈ S), decide ((5 : Fin 6) ∈ S)⟩

/-- The 11-atom inductive invariant `Inv6` for `TCMultiSplitDerivable G6_Cycle5 S5_Cycle5`. -/
def Inv6 (X P : Finset (Fin 6)) : Prop :=
  inv6B6 (toB6 X) (toB6 P) = true

private lemma memB6_toB6 (v : Fin 6) (S : Finset (Fin 6)) :
    memB6 v (toB6 S) = true ↔ v ∈ S := by
  fin_cases v <;> simp [memB6, toB6]

private lemma toB6_ext {A B : Finset (Fin 6)} (h : toB6 A = toB6 B) : A = B := by
  ext v; rw [← memB6_toB6, ← memB6_toB6, h]

private lemma toB6_empty : toB6 (∅ : Finset (Fin 6)) = emptyB6 := by
  simp [toB6, emptyB6]

private lemma toB6_univ : toB6 (Finset.univ : Finset (Fin 6)) = univB6 := by
  simp [toB6, univB6]

private lemma toB6_inter (A B : Finset (Fin 6)) : toB6 (A ∩ B) = interB6 (toB6 A) (toB6 B) := by
  simp [toB6, interB6, Bool.and_eq_true]

private lemma toB6_union (A B : Finset (Fin 6)) : toB6 (A ∪ B) = unionB6 (toB6 A) (toB6 B) := by
  simp [toB6, unionB6, Bool.or_eq_true]

private lemma toB6_sdiff (A B : Finset (Fin 6)) : toB6 (A \ B) = sdiffB6 (toB6 A) (toB6 B) := by
  simp [toB6, sdiffB6, Bool.and_eq_true]

private lemma subB6_toB6_iff (A B : Finset (Fin 6)) : subB6 (toB6 A) (toB6 B) = true ↔ A ⊆ B := by
  constructor
  · intro h v hv
    rw [← memB6_toB6] at hv ⊢
    fin_cases v <;> simp_all [subB6, memB6, toB6]
  · intro h
    have hbit : ∀ v : Fin 6, v ∉ A ∨ v ∈ B := fun v => by
      by_cases hm : v ∈ A
      · exact Or.inr (h hm)
      · exact Or.inl hm
    simp only [subB6, toB6, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨hbit 0, hbit 1⟩, hbit 2⟩, hbit 3⟩, hbit 4⟩, hbit 5⟩

private lemma disjB6_toB6_iff (A B : Finset (Fin 6)) :
    disjB6 (toB6 A) (toB6 B) = true ↔ Disjoint A B := by
  rw [Finset.disjoint_left]
  constructor
  · intro h v hvA hvB
    rw [← memB6_toB6] at hvA hvB
    fin_cases v <;> simp_all [disjB6, memB6, toB6]
  · intro h
    have hbit : ∀ v : Fin 6, v ∉ A ∨ v ∉ B := fun v => by
      by_cases hm : v ∈ A
      · exact Or.inr (h hm)
      · exact Or.inl hm
    simp only [disjB6, toB6, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    exact ⟨⟨⟨⟨⟨hbit 0, hbit 1⟩, hbit 2⟩, hbit 3⟩, hbit 4⟩, hbit 5⟩

private lemma decide_eq_bool_of_iff {p : Prop} [Decidable p] {b : Bool} (h : p ↔ b = true) :
    decide p = b := by
  cases b <;> simp [h]

private lemma toB6_paSet (S : Finset (Fin 6)) : toB6 (paSet G6_Cycle5 S) = paB6 (toB6 S) := by
  have hmem : ∀ u : Fin 6, u ∈ paSet G6_Cycle5 S ↔ memB6 u (paB6 (toB6 S)) = true := by
    intro u
    simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
    fin_cases u <;> simp only [memB6, paB6, toB6, Bool.or_eq_true, decide_eq_true_eq]
    · constructor
      · rintro ⟨v, hv, hd⟩; fin_cases v <;> simp_all [G6_Cycle5, g6Cycle5Dir]
      · rintro (h | h)
        · exact ⟨1, h, by decide⟩
        · exact ⟨5, h, by decide⟩
    · constructor
      · rintro ⟨v, hv, hd⟩; fin_cases v <;> simp_all [G6_Cycle5, g6Cycle5Dir]
      · intro h; exact ⟨2, h, by decide⟩
    · constructor
      · rintro ⟨v, hv, hd⟩; fin_cases v <;> simp_all [G6_Cycle5, g6Cycle5Dir]
      · intro h; exact ⟨3, h, by decide⟩
    · constructor
      · rintro ⟨v, hv, hd⟩; fin_cases v <;> simp_all [G6_Cycle5, g6Cycle5Dir]
      · intro h; exact ⟨4, h, by decide⟩
    · constructor
      · rintro ⟨v, hv, hd⟩; fin_cases v <;> simp_all [G6_Cycle5, g6Cycle5Dir]
      · intro h; exact ⟨5, h, by decide⟩
    · simp only [Bool.false_eq_true, iff_false, not_exists, not_and]
      intro v _ hd; fin_cases v <;> simp_all [G6_Cycle5, g6Cycle5Dir]
  cases h : paB6 (toB6 S) with
  | mk b0 b1 b2 b3 b4 b5 =>
    simp only [toB6, B6.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact decide_eq_bool_of_iff (by have := hmem 0; rw [h] at this; exact this)
    · exact decide_eq_bool_of_iff (by have := hmem 1; rw [h] at this; exact this)
    · exact decide_eq_bool_of_iff (by have := hmem 2; rw [h] at this; exact this)
    · exact decide_eq_bool_of_iff (by have := hmem 3; rw [h] at this; exact this)
    · exact decide_eq_bool_of_iff (by have := hmem 4; rw [h] at this; exact this)
    · exact decide_eq_bool_of_iff (by have := hmem 5; rw [h] at this; exact this)

private lemma toB6_openIdx (X P U : Finset (Fin 6)) :
    toB6 (openIdx G6_Cycle5 X P U) = openIdxB6 (toB6 X) (toB6 P) (toB6 U) := by
  have heq : openIdx G6_Cycle5 X P U = U ∩ (X ∪ paSet G6_Cycle5 (P \ U)) := by
    ext v; simp [openIdx, paSet]
  rw [heq, toB6_inter, toB6_union, toB6_paSet, toB6_sdiff]; rfl

private lemma g6_dir_5_false {b : Fin 6} (h : G6_Cycle5.dir 5 b) : False := by
  fin_cases b <;> simp_all [G6_Cycle5, g6Cycle5Dir]

private lemma g6_dir_4_eq5 {b : Fin 6} (h : G6_Cycle5.dir 4 b) : b = 5 := by
  fin_cases b <;> simp_all [G6_Cycle5, g6Cycle5Dir]

private lemma g6_dir_3_eq4 {b : Fin 6} (h : G6_Cycle5.dir 3 b) : b = 4 := by
  fin_cases b <;> simp_all [G6_Cycle5, g6Cycle5Dir]

private lemma g6_dir_2_eq3 {b : Fin 6} (h : G6_Cycle5.dir 2 b) : b = 3 := by
  fin_cases b <;> simp_all [G6_Cycle5, g6Cycle5Dir]

private lemma g6_dir_1_eq2 {b : Fin 6} (h : G6_Cycle5.dir 1 b) : b = 2 := by
  fin_cases b <;> simp_all [G6_Cycle5, g6Cycle5Dir]

private lemma g6_dir_0_eq15 {b : Fin 6} (h : G6_Cycle5.dir 0 b) : b = 1 ∨ b = 5 := by
  fin_cases b <;> simp_all [G6_Cycle5, g6Cycle5Dir]

/-- Exact equivalence between `G6_Cycle5.ancIn P X` and `ancB6 (toB6 P) (toB6 X)`. -/
private lemma toB6_ancIn (P X : Finset (Fin 6)) :
    toB6 (G6_Cycle5.ancIn P X) = ancB6 (toB6 P) (toB6 X) := by
  have h5 : (5 : Fin 6) ∈ G6_Cycle5.ancIn P X ↔ (5 : Fin 6) ∈ P ∧ (5 : Fin 6) ∈ X := by
    rw [G6_Cycle5.mem_ancIn_iff]
    constructor
    · rintro ⟨y, hy, h5P, hp⟩
      rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨b, hab, _⟩
      · exact ⟨h5P, (Finset.mem_inter.mp hy).1⟩
      · exact False.elim (g6_dir_5_false hab.2.2)
    · rintro ⟨h5P, h5X⟩
      exact ⟨5, Finset.mem_inter.mpr ⟨h5X, h5P⟩, h5P, Relation.ReflTransGen.refl⟩
  have hstep : ∀ (u w : Fin 6), G6_Cycle5.dir u w → (∀ b, G6_Cycle5.dir u b → b = w) →
      (u ∈ G6_Cycle5.ancIn P X ↔ u ∈ P ∧ (u ∈ X ∨ w ∈ G6_Cycle5.ancIn P X)) := by
    intro u w huw huniq
    constructor
    · intro hu
      rw [G6_Cycle5.mem_ancIn_iff] at hu
      rcases hu with ⟨y, hy, huP, hp⟩
      refine ⟨huP, ?_⟩
      rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨b, hab, hrest⟩
      · exact Or.inl (Finset.mem_inter.mp hy).1
      · have hbw : b = w := huniq b hab.2.2
        subst hbw
        exact Or.inr (G6_Cycle5.mem_ancIn_iff.mpr ⟨y, hy, hab.2.1, hrest⟩)
    · rintro ⟨huP, huX | hw⟩
      · exact G6_Cycle5.mem_ancIn_iff.mpr ⟨u, Finset.mem_inter.mpr ⟨huX, huP⟩, huP, Relation.ReflTransGen.refl⟩
      · exact G6_Cycle5.ancIn_closed huP hw huw
  have h4 := hstep 4 5 (by decide) (fun _ h => g6_dir_4_eq5 h)
  have h3 := hstep 3 4 (by decide) (fun _ h => g6_dir_3_eq4 h)
  have h2 := hstep 2 3 (by decide) (fun _ h => g6_dir_2_eq3 h)
  have h1 := hstep 1 2 (by decide) (fun _ h => g6_dir_1_eq2 h)
  have h0 : (0 : Fin 6) ∈ G6_Cycle5.ancIn P X ↔
      (0 : Fin 6) ∈ P ∧ ((0 : Fin 6) ∈ X ∨ (1 : Fin 6) ∈ G6_Cycle5.ancIn P X ∨ (5 : Fin 6) ∈ G6_Cycle5.ancIn P X) := by
    constructor
    · intro hu
      rw [G6_Cycle5.mem_ancIn_iff] at hu
      rcases hu with ⟨y, hy, h0P, hp⟩
      refine ⟨h0P, ?_⟩
      rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨b, hab, hrest⟩
      · exact Or.inl (Finset.mem_inter.mp hy).1
      · rcases g6_dir_0_eq15 hab.2.2 with rfl | rfl
        · exact Or.inr (Or.inl (G6_Cycle5.mem_ancIn_iff.mpr ⟨y, hy, hab.2.1, hrest⟩))
        · exact Or.inr (Or.inr (G6_Cycle5.mem_ancIn_iff.mpr ⟨y, hy, hab.2.1, hrest⟩))
    · rintro ⟨h0P, h0X | h1a | h5a⟩
      · exact G6_Cycle5.mem_ancIn_iff.mpr ⟨0, Finset.mem_inter.mpr ⟨h0X, h0P⟩, h0P, Relation.ReflTransGen.refl⟩
      · exact G6_Cycle5.ancIn_closed h0P h1a (by decide)
      · exact G6_Cycle5.ancIn_closed h0P h5a (by decide)
  -- Match each coordinate of `toB6 (G6_Cycle5.ancIn P X)` with `ancB6 (toB6 P) (toB6 X)`!
  have d5 : decide ((5 : Fin 6) ∈ G6_Cycle5.ancIn P X) = ((toB6 P).b5 && (toB6 X).b5) := by
    simp [h5, toB6]
  have d4 : decide ((4 : Fin 6) ∈ G6_Cycle5.ancIn P X) =
      ((toB6 P).b4 && ((toB6 X).b4 || ((toB6 P).b5 && (toB6 X).b5))) := by
    rw [← d5]; simp [h4, toB6]
  have d3 : decide ((3 : Fin 6) ∈ G6_Cycle5.ancIn P X) =
      ((toB6 P).b3 && ((toB6 X).b3 || ((toB6 P).b4 && ((toB6 X).b4 || ((toB6 P).b5 && (toB6 X).b5))))) := by
    rw [← d4]; simp [h3, toB6]
  have d2 : decide ((2 : Fin 6) ∈ G6_Cycle5.ancIn P X) =
      ((toB6 P).b2 && ((toB6 X).b2 || ((toB6 P).b3 && ((toB6 X).b3 || ((toB6 P).b4 && ((toB6 X).b4 || ((toB6 P).b5 && (toB6 X).b5))))))) := by
    rw [← d3]; simp [h2, toB6]
  have d1 : decide ((1 : Fin 6) ∈ G6_Cycle5.ancIn P X) =
      ((toB6 P).b1 && ((toB6 X).b1 || ((toB6 P).b2 && ((toB6 X).b2 || ((toB6 P).b3 && ((toB6 X).b3 || ((toB6 P).b4 && ((toB6 X).b4 || ((toB6 P).b5 && (toB6 X).b5))))))))) := by
    rw [← d2]; simp [h1, toB6]
  have d0 : decide ((0 : Fin 6) ∈ G6_Cycle5.ancIn P X) =
      ((toB6 P).b0 && ((toB6 X).b0 || decide ((1 : Fin 6) ∈ G6_Cycle5.ancIn P X) ||
        decide ((5 : Fin 6) ∈ G6_Cycle5.ancIn P X))) := by
    simp [h0, toB6, Bool.or_assoc]
  rw [d1, d5] at d0
  change B6.mk (decide ((0 : Fin 6) ∈ G6_Cycle5.ancIn P X))
    (decide ((1 : Fin 6) ∈ G6_Cycle5.ancIn P X))
    (decide ((2 : Fin 6) ∈ G6_Cycle5.ancIn P X))
    (decide ((3 : Fin 6) ∈ G6_Cycle5.ancIn P X))
    (decide ((4 : Fin 6) ∈ G6_Cycle5.ancIn P X))
    (decide ((5 : Fin 6) ∈ G6_Cycle5.ancIn P X)) = ancB6 (toB6 P) (toB6 X)
  dsimp only [ancB6]
  rw [d0, d1, d2, d3, d4, d5]

private lemma xor4_swap (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private lemma xor6_pair (x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 : Bool) :
    xor (xor (xor (xor (xor (xor x0 y0) (xor x1 y1)) (xor x2 y2)) (xor x3 y3)) (xor x4 y4)) (xor x5 y5) =
    xor (xor (xor (xor (xor (xor x0 x1) x2) x3) x4) x5)
        (xor (xor (xor (xor (xor y0 y1) y2) y3) y4) y5) := by
  rw [xor4_swap x0 y0 x1 y1, xor4_swap _ _ x2 y2, xor4_swap _ _ x3 y3,
      xor4_swap _ _ x4 y4, xor4_swap _ _ x5 y5]

private lemma parityB6_flip_of_even {s U W : B6} (hU_even : parityB6 (interB6 U W) = false) :
    (subB6 U s = true → parityB6 (interB6 (sdiffB6 s U) W) = parityB6 (interB6 s W)) ∧
    (disjB6 U s = true → parityB6 (interB6 (unionB6 s U) W) = parityB6 (interB6 s W)) := by
  cases s with | mk s0 s1 s2 s3 s4 s5 =>
  cases U with | mk u0 u1 u2 u3 u4 u5 =>
  cases W with | mk w0 w1 w2 w3 w4 w5 =>
  simp only [parityB6, interB6, sdiffB6, unionB6, subB6, disjB6] at hU_even ⊢
  constructor
  · intro hsub
    have hbit : ∀ a b c : Bool, (!b || a) = true →
        xor ((a && !b) && c) (b && c) = (a && c) := by
      intro a b c hab; cases a <;> cases b <;> cases c <;> simp_all
    simp only [Bool.and_eq_true] at hsub
    have e0 := hbit s0 u0 w0 hsub.1.1.1.1.1
    have e1 := hbit s1 u1 w1 hsub.1.1.1.1.2
    have e2 := hbit s2 u2 w2 hsub.1.1.1.2
    have e3 := hbit s3 u3 w3 hsub.1.1.2
    have e4 := hbit s4 u4 w4 hsub.1.2
    have e5 := hbit s5 u5 w5 hsub.2
    rw [← e0, ← e1, ← e2, ← e3, ← e4, ← e5, xor6_pair, hU_even, Bool.xor_false]
  · intro hdisj
    have hbit : ∀ a b c : Bool, !(a && b) = true →
        ((a || b) && c) = xor (a && c) (b && c) := by
      intro a b c hab; cases a <;> cases b <;> cases c <;> simp_all
    simp only [Bool.and_eq_true] at hdisj
    have e0 := hbit s0 u0 w0 (by rw [Bool.and_comm]; exact hdisj.1.1.1.1.1)
    have e1 := hbit s1 u1 w1 (by rw [Bool.and_comm]; exact hdisj.1.1.1.1.2)
    have e2 := hbit s2 u2 w2 (by rw [Bool.and_comm]; exact hdisj.1.1.1.2)
    have e3 := hbit s3 u3 w3 (by rw [Bool.and_comm]; exact hdisj.1.1.2)
    have e4 := hbit s4 u4 w4 (by rw [Bool.and_comm]; exact hdisj.1.2)
    have e5 := hbit s5 u5 w5 (by rw [Bool.and_comm]; exact hdisj.2)
    rw [e0, e1, e2, e3, e4, e5, xor6_pair, hU_even, Bool.xor_false]

/-- Vertex-level flip step on `B6` for `hg` projection. -/
def VFlipStep (P_ok : B6 → Prop) (s₁ s₂ : B6) : Prop :=
  ∃ U : B6, P_ok U ∧
    ((subB6 U s₁ = true ∧ s₂ = sdiffB6 s₁ U) ∨
     (disjB6 U s₁ = true ∧ s₂ = unionB6 s₁ U))

private lemma vflip_no_path_of_uncovered {P : B6} {P_ok : B6 → Prop}
    (v : Fin 6) (hvP : memB6 v P = true) (hno : ∀ U, P_ok U → memB6 v U = false) :
    ¬ Relation.ReflTransGen (VFlipStep P_ok) emptyB6 P := by
  intro hp
  have hinv : ∀ s, Relation.ReflTransGen (VFlipStep P_ok) emptyB6 s → memB6 v s = false := by
    intro s hs; induction hs with
    | refl => fin_cases v <;> rfl
    | @tail s₁ s₂ _ hstep ih =>
      rcases hstep with ⟨U, hU, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
      · have hUv := hno U hU
        fin_cases v <;> simp_all [memB6, sdiffB6]
      · have hUv := hno U hU
        fin_cases v <;> simp_all [memB6, unionB6]
  have hres := hinv P hp
  rw [hvP] at hres
  exact Bool.false_ne_true hres.symm

private lemma vflip_no_path_of_parity {P W : B6} {P_ok : B6 → Prop}
    (hWP : subB6 W P = true) (hWodd : parityB6 W = true)
    (hUeven : ∀ U, P_ok U → parityB6 (interB6 U W) = false) :
    ¬ Relation.ReflTransGen (VFlipStep P_ok) emptyB6 P := by
  intro hp
  have hinv : ∀ s, Relation.ReflTransGen (VFlipStep P_ok) emptyB6 s →
      parityB6 (interB6 s W) = false := by
    intro s hs; induction hs with
    | refl => cases W; simp [parityB6, interB6, emptyB6]
    | @tail s₁ s₂ _ hstep ih =>
      rcases hstep with ⟨U, hU, ⟨hsub, rfl⟩ | ⟨hdisj, rfl⟩⟩
      · rw [(parityB6_flip_of_even (hUeven U hU)).1 hsub, ih]
      · rw [(parityB6_flip_of_even (hUeven U hU)).2 hdisj, ih]
  have hres := hinv P hp
  have hPW : interB6 P W = W := by
    rw [interB6_comm]; exact interB6_eq_left_of_sub hWP
  rw [hPW, hWodd] at hres
  exact Bool.false_ne_true hres.symm

private lemma vflip_no_path_5_univ {P_ok : B6 → Prop}
    (hsub : ∀ U, P_ok U → inv6B6 (openIdxB6 x5B6 univB6 U) U = true) :
    ¬ Relation.ReflTransGen (VFlipStep P_ok) emptyB6 univB6 := by
  intro hp
  have hinv : ∀ s, Relation.ReflTransGen (VFlipStep P_ok) emptyB6 s → isR10 s = true := by
    intro s hs; induction hs with
    | refl => decide
    | @tail s₁ s₂ _ hstep ih =>
      rcases hstep with ⟨U, hU, ⟨hsubU, rfl⟩ | ⟨hdisjU, rfl⟩⟩
      · exact (isR10_closed ih (hsub U hU)).1 hsubU
      · exact (isR10_closed ih (hsub U hU)).2 hdisjU
  have hres := hinv univB6 hp
  exact Bool.false_ne_true (by simpa [isR10, univB6] using hres)

/-- Project any block-level `FlipStep` path onto vertex-level `VFlipStep` on `B6`! -/
private lemma hg_preserves_Inv6
    {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Finset (Fin 6)} (X : Finset (Fin 6))
    (𝒥 : Finset (Finset ι)) (hP : BlockPartition G6_Cycle5 S)
    (ih : ∀ J ∈ 𝒥, Inv6 (openIdx G6_Cycle5 X (Finset.univ.biUnion S) (J.biUnion S)) (J.biUnion S))
    (hr : Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true)) :
    Inv6 X (Finset.univ.biUnion S) := by
  set P := Finset.univ.biUnion S
  -- Replace `X` by `X ∩ P` (which has identical `openIdx` and identical `Inv6`!)
  set XP := X ∩ P
  have hopen_eq : ∀ U : Finset (Fin 6), U ⊆ P →
      openIdx G6_Cycle5 XP P U = openIdx G6_Cycle5 X P U := by
    intro U hUP; ext v; simp only [openIdx, paSet, XP, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro ⟨hvU, ⟨hvX, _⟩ | h⟩
      · exact ⟨hvU, Or.inl hvX⟩
      · exact ⟨hvU, Or.inr h⟩
    · rintro ⟨hvU, hvX | h⟩
      · exact ⟨hvU, Or.inl ⟨hvX, hUP hvU⟩⟩
      · exact ⟨hvU, Or.inr h⟩
  by_contra hnot
  have hnotB : inv6B6 (toB6 XP) (toB6 P) = false := by
    have h1 : inv6B6 (toB6 X) (toB6 P) = false := Bool.eq_false_iff.mpr hnot
    have h2 : inv6B6 (toB6 XP) (toB6 P) = inv6B6 (toB6 X) (toB6 P) := by
      simp only [inv6B6, XP, toB6_inter]
      have hidem : interB6 (interB6 (toB6 X) (toB6 P)) (toB6 P) = interB6 (toB6 X) (toB6 P) := by
        cases toB6 X; cases toB6 P; simp [interB6, Bool.and_assoc]
      rw [hidem]
    rw [h2, h1]
  -- Project `w : ι → Bool` to `B6` via `projB w := toB6 ((Finset.univ.filter (fun i => w i = true)).biUnion S)`!
  let projS : (ι → Bool) → Finset (Fin 6) :=
    fun w => (Finset.univ.filter (fun i => w i = true)).biUnion S
  let P_ok : B6 → Prop := fun U =>
    subB6 U (toB6 P) = true ∧ inv6B6 (openIdxB6 (toB6 XP) (toB6 P) U) U = true
  have hproj_step : ∀ w₁ w₂ : ι → Bool, FlipStep (· ∈ 𝒥) w₁ w₂ →
      VFlipStep P_ok (toB6 (projS w₁)) (toB6 (projS w₂)) := by
    intro w₁ w₂ ⟨J, bval, hJ, hconst, hw₂⟩
    let U := J.biUnion S
    have hUP : U ⊆ P := Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J)
    have hUok : P_ok (toB6 U) := by
      refine ⟨(subB6_toB6_iff U P).mpr hUP, ?_⟩
      rw [← toB6_openIdx, hopen_eq U hUP]
      exact ih J hJ
    refine ⟨toB6 U, hUok, ?_⟩
    cases bval
    · -- `w₁` is `false` on `J`: `U` is disjoint from `projS w₁`, and `projS w₂ = projS w₁ ∪ U`!
      right
      have hdisj : Disjoint U (projS w₁) := by
        rw [Finset.disjoint_left]; intro v hvU hv1
        rcases Finset.mem_biUnion.mp hvU with ⟨i, hiJ, hvi⟩
        rcases Finset.mem_biUnion.mp hv1 with ⟨j, hj1, hvj⟩
        have hji : j ≠ i := by
          intro heq; subst heq
          have hjT : w₁ j = true := (Finset.mem_filter.mp hj1).2
          rw [hconst j hiJ] at hjT; exact Bool.false_ne_true hjT
        exact Finset.disjoint_left.mp (hP.disj j i hji) hvj hvi
      have hUeq : projS w₂ = projS w₁ ∪ U := by
        ext v; simp only [projS, U, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi2, hvi⟩
          rw [hw₂] at hi2
          by_cases hiJ : i ∈ J
          · exact Or.inr ⟨i, hiJ, hvi⟩
          · simp [flipOn, hiJ] at hi2; exact Or.inl ⟨i, hi2, hvi⟩
        · rintro (⟨i, hi1, hvi⟩ | ⟨i, hiJ, hvi⟩)
          · refine ⟨i, ?_, hvi⟩
            have hiNotJ : i ∉ J := fun h => by rw [hconst i h] at hi1; exact Bool.false_ne_true hi1
            rw [hw₂]; simp [flipOn, hiNotJ, hi1]
          · refine ⟨i, ?_, hvi⟩
            rw [hw₂]; simp [flipOn, hiJ, hconst i hiJ]
      exact ⟨(disjB6_toB6_iff U (projS w₁)).mpr hdisj, by rw [hUeq, toB6_union]⟩
    · -- `w₁` is `true` on `J`: `U ⊆ projS w₁`, and `projS w₂ = projS w₁ \ U`!
      left
      have hsub : U ⊆ projS w₁ := by
        intro v hvU
        rcases Finset.mem_biUnion.mp hvU with ⟨i, hiJ, hvi⟩
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hconst i hiJ⟩, hvi⟩
      have hUeq : projS w₂ = projS w₁ \ U := by
        ext v; simp only [projS, U, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi2, hvi⟩
          rw [hw₂] at hi2
          have hiNotJ : i ∉ J := by
            intro hiJ; simp [flipOn, hiJ, hconst i hiJ] at hi2
          simp [flipOn, hiNotJ] at hi2
          refine ⟨⟨i, hi2, hvi⟩, ?_⟩
          rintro ⟨j, hjJ, hvj⟩
          have hji : j ≠ i := fun h => hiNotJ (h ▸ hjJ)
          exact Finset.disjoint_left.mp (hP.disj j i hji) hvj hvi
        · rintro ⟨⟨i, hi1, hvi⟩, hvNotU⟩
          have hiNotJ : i ∉ J := fun hiJ => hvNotU ⟨i, hiJ, hvi⟩
          exact ⟨i, by rw [hw₂]; simp [flipOn, hiNotJ, hi1], hvi⟩
      exact ⟨(subB6_toB6_iff U (projS w₁)).mpr hsub, by rw [hUeq, toB6_sdiff]⟩
  have hpathB : Relation.ReflTransGen (VFlipStep P_ok) emptyB6 (toB6 P) := by
    have h0 : toB6 (projS (fun _ => false)) = emptyB6 := by
      have : projS (fun _ => false) = ∅ := by ext v; simp [projS]
      rw [this, toB6_empty]
    have h1 : toB6 (projS (fun _ => true)) = toB6 P := by
      have : projS (fun _ => true) = P := by ext v; simp [projS, P]
      rw [this]
    have hgen : ∀ w : ι → Bool, Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) w →
        Relation.ReflTransGen (VFlipStep P_ok) emptyB6 (toB6 (projS w)) := by
      intro w hw; induction hw with
      | refl => rw [h0]
      | tail _ hstep ih' => exact Relation.ReflTransGen.tail ih' (hproj_step _ _ hstep)
    rw [← h1]
    exact hgen (fun _ => true) hr
  -- Apply `hgObstrB6_of_not_inv6`!
  have hob := hgObstrB6_of_not_inv6 ((subB6_toB6_iff XP P).mpr Finset.inter_subset_right) hnotB
  simp only [hgObstrB6, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hob
  have hkill_uncov : ∀ v : Fin 6, uncovCheckB6 (toB6 XP) (toB6 P) v = true → False := by
    intro v hv
    simp only [uncovCheckB6, Bool.and_eq_true] at hv
    refine vflip_no_path_of_uncovered v hv.1 (fun U hU => ?_) hpathB
    have hcheck := forallB6_spec hv.2 U
    simp [hU.1, hU.2] at hcheck
    exact hcheck
  have hkill_mask : ∀ W : B6, parityMaskCheckB6 (toB6 XP) (toB6 P) W = true → False := by
    intro W hW
    simp only [parityMaskCheckB6, Bool.and_eq_true] at hW
    refine vflip_no_path_of_parity hW.1.1 hW.1.2 (fun U hU => ?_) hpathB
    have hcheck := forallB6_spec hW.2 U
    simp [hU.1, hU.2] at hcheck
    exact hcheck
  rcases hob with ((((((h | h) | h) | h) | h) | h) | (((h | h) | h) | h)) | ⟨hX5, hPU⟩
  · exact hkill_uncov 0 h
  · exact hkill_uncov 1 h
  · exact hkill_uncov 2 h
  · exact hkill_uncov 3 h
  · exact hkill_uncov 4 h
  · exact hkill_uncov 5 h
  · exact hkill_mask Wmask1 h
  · exact hkill_mask Wmask2 h
  · exact hkill_mask Wmask3 h
  · exact hkill_mask Wmask4 h
  · rw [hPU] at hpathB
    exact vflip_no_path_5_univ (fun U hU => by rw [← hX5, ← hPU]; exact hU.2) hpathB

/-- Helper: `MultiSplitSwapStep` implies `FullSwapStep`. -/
private lemma multiSplit_to_fullSwapStep {K V : Type} [DecidableEq K] [DecidableEq V]
    {D : K → Finset V} {J : Finset K} {ℱ : Finset (Finset K)} {st₁ st₂ : (K → Bool) × Bool}
    (h : MultiSplitSwapStep D J ℱ st₁ st₂) : FullSwapStep ℱ st₁ st₂ := by
  rcases h with ⟨S, hS, _, hmatch, hw, hs⟩
  exact ⟨S, hS, hmatch, hw, hs⟩

private lemma rtg_mono_c5 {α : Type*} {r s : α → α → Prop}
    (h : ∀ a b, r a b → s a b) {x y : α} (hp : Relation.ReflTransGen r x y) :
    Relation.ReflTransGen s x y := by
  induction hp with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (h _ _ hstep)

private lemma exists_mem_of_fullPath_c5 {K : Type} [DecidableEq K]
    {ℱ : Finset (Finset K)} {s0 : K → Bool}
    (hpath : Relation.ReflTransGen (FullSwapStep ℱ) (s0, false) (s0, true)) :
    ∃ S, S ∈ ℱ := by
  cases hpath with
  | tail _ hst => rcases hst with ⟨S, hS, _⟩; exact ⟨S, hS⟩

private lemma no_universal_idx_full_c5 {K : Type} [DecidableEq K]
    {ℱ : Finset (Finset K)} {s0 : K → Bool}
    (hpath : Relation.ReflTransGen (FullSwapStep ℱ) (s0, false) (s0, true))
    (i₀ : K) : ∃ S ∈ ℱ, i₀ ∉ S := by
  by_contra hall
  push Not at hall
  have hinv : ∀ st, Relation.ReflTransGen (FullSwapStep ℱ) (s0, false) st →
      xor (st.1 i₀) st.2 = s0 i₀ := by
    intro st hp; induction hp with
    | refl => simp
    | @tail b c _ hst ih =>
      rcases hst with ⟨S, hS, hmatch, hw2, hs2⟩
      have hm := hmatch i₀ (hall S hS)
      rw [hs2, hw2]; simp only [hall S hS, ↓reduceIte]
      cases hb : b.2 <;> simp_all
  have := hinv (s0, true) hpath
  cases h : s0 i₀ <;> simp_all

/-- **`r2` helper on `G6_Cycle5`:** for every `(X, P)` with `X ⊆ P`, `ancIn P X = P`, and `Inv6 X P`,
`latProjCCompOfSet G6_Cycle5 (P \ X) X C` is either `∅` or `X`! -/
private lemma r2_ccomp_empty_or_self {X P : Finset (Fin 6)} (C : Finset (Fin 6))
    (hXP : X ⊆ P) (hanc : G6_Cycle5.ancIn P X = P) (hinv : Inv6 X P) :
    PGIDHorizon.latProjCCompOfSet G6_Cycle5 (P \ X) X C = ∅ ∨
    PGIDHorizon.latProjCCompOfSet G6_Cycle5 (P \ X) X C = X := by
  set X' := PGIDHorizon.latProjCCompOfSet G6_Cycle5 (P \ X) X C
  have hX'sub : X' ⊆ X := PGIDHorizon.latProjCCompOfSet_subset G6_Cycle5 (P \ X) X C
  by_cases hE : X' = ∅
  · exact Or.inl hE
  · right
    have hstep_fix : PGIDHorizon.latProjCCompStep G6_Cycle5 (P \ X) X X' = X' :=
      PGIDHorizon.latProjCCompStep_ccompOfSet G6_Cycle5 (P \ X) X C
    -- Helper: if `X = {a, b}` and `latProjBiB G6_Cycle5 (P \ X) a b = true` and `b a = true`, then `X' = {a, b}`!
    have hpair_full : ∀ (a b : Fin 6), X = {a, b} →
        PGIDHorizon.latProjBiB G6_Cycle5 (P \ X) a b = true →
        PGIDHorizon.latProjBiB G6_Cycle5 (P \ X) b a = true → X' = X := by
      intro a b hXeq hab hba
      apply Finset.Subset.antisymm hX'sub
      obtain ⟨v, hvX'⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      have hvX : v ∈ ({a, b} : Finset (Fin 6)) := hXeq ▸ hX'sub hvX'
      have ha_to_b : a ∈ X' → b ∈ X' := fun ha => by
        rw [← hstep_fix]; simp only [PGIDHorizon.latProjCCompStep, Finset.mem_union, Finset.mem_filter]
        exact Or.inr ⟨hXeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b), a, ha, hab⟩
      have hb_to_a : b ∈ X' → a ∈ X' := fun hb => by
        rw [← hstep_fix]; simp only [PGIDHorizon.latProjCCompStep, Finset.mem_union, Finset.mem_filter]
        exact Or.inr ⟨hXeq ▸ Finset.mem_insert_self a {b}, b, hb, hba⟩
      rw [hXeq]
      rcases Finset.mem_insert.mp hvX with rfl | hvb
      · intro w hw; rcases Finset.mem_insert.mp hw with rfl | hwb
        · exact hvX'
        · rw [Finset.mem_singleton.mp hwb]; exact ha_to_b hvX'
      · rw [Finset.mem_singleton.mp hvb] at hvX'
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | hwb
        · exact hb_to_a hvX'
        · rw [Finset.mem_singleton.mp hwb]; exact hvX'
    -- Unfold `Inv6 X P` with `X ∩ P = X` and `ancIn P X = P`: `(toB6 X, toB6 P)` is one of the 11 atoms!
    have hXinter : X ∩ P = X := Finset.inter_eq_left.mpr hXP
    have hinv' : allowedC5B6 (toB6 X) (toB6 P) = true := by
      have h0 : inv6B6 (toB6 X) (toB6 P) = true := hinv
      simp only [inv6B6, ← toB6_inter, hXinter, ← toB6_ancIn, hanc] at h0
      exact h0
    simp only [allowedC5B6, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hinv'
    have hsing : ∀ a : Fin 6, X = {a} → X' = X := fun a ha => by
      rw [ha] at hX'sub ⊢; exact (Finset.subset_singleton_iff.mp hX'sub).resolve_left hE
    rcases hinv' with ((((((((((⟨hX, _⟩ | ⟨hX, _⟩) | ⟨hX, _⟩) | ⟨hX, _⟩) | ⟨hX, _⟩) |
      ⟨hX, _⟩) | ⟨hX, hP⟩) | ⟨hX, _⟩) | ⟨hX, _⟩) | ⟨hX, hP⟩) | ⟨hX, hP⟩)
    · have hXe : X = ∅ := toB6_ext (by rw [hX, toB6_empty]; rfl)
      exact absurd (Finset.subset_empty.mp (hXe ▸ hX'sub)) hE
    · exact hsing 1 (toB6_ext (by rw [hX]; decide))
    · exact hsing 5 (toB6_ext (by rw [hX]; decide))
    · exact hsing 2 (toB6_ext (by rw [hX]; decide))
    · exact hsing 5 (toB6_ext (by rw [hX]; decide))
    · exact hsing 3 (toB6_ext (by rw [hX]; decide))
    · have hXeq : X = {1, 5} := toB6_ext (by rw [hX]; decide)
      have hPeq : P = {0, 1, 4, 5} := toB6_ext (by rw [hP]; decide)
      exact hpair_full 1 5 hXeq (by rw [hXeq, hPeq]; decide) (by rw [hXeq, hPeq]; decide)
    · exact hsing 5 (toB6_ext (by rw [hX]; decide))
    · exact hsing 4 (toB6_ext (by rw [hX]; decide))
    · have hXeq : X = {3, 5} := toB6_ext (by rw [hX]; decide)
      have hPeq : P = {0, 1, 2, 3, 5} := toB6_ext (by rw [hP]; decide)
      exact hpair_full 3 5 hXeq (by rw [hXeq, hPeq]; decide) (by rw [hXeq, hPeq]; decide)
    · have hXeq : X = {1, 5} := toB6_ext (by rw [hX]; decide)
      have hPeq : P = {0, 1, 3, 4, 5} := toB6_ext (by rw [hP]; decide)
      exact hpair_full 1 5 hXeq (by rw [hXeq, hPeq]; decide) (by rw [hXeq, hPeq]; decide)

/-- **MAIN INDUCTIVE INVARIANT THEOREM (`TCMultiSplitDerivable_preserves_Inv6`):**
Every atom `(X, P)` derivable in `TCMultiSplitDerivable G6_Cycle5 S5_Cycle5` satisfies `Inv6 X P`! -/
theorem TCMultiSplitDerivable_preserves_Inv6 {X P : Finset (Fin 6)}
    (h : TCMultiSplitDerivable G6_Cycle5 S5_Cycle5 X P) : Inv6 X P := by
  induction h with
  | @input p hp _ =>
    simp only [S5_Cycle5, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      · unfold Inv6; decide
  | empty P =>
    simpa only [Inv6, toB6_empty] using inv6B6_empty (toB6 P)
  | @canon_down X P hXP _ ih =>
    have hXsubA : X ⊆ G6_Cycle5.ancIn P X := G6_Cycle5.subset_ancIn hXP
    have h1 : X ∩ P = X := Finset.inter_eq_left.mpr hXP
    have h2 : X ∩ G6_Cycle5.ancIn P X = X := Finset.inter_eq_left.mpr hXsubA
    simp only [Inv6, inv6B6, ← toB6_inter, ← toB6_ancIn, h1, h2] at ih ⊢
    rw [PGIDHorizon.ancIn_ancIn]; exact ih
  | @canon_up X P hXP _ ih =>
    have hXsubA : X ⊆ G6_Cycle5.ancIn P X := G6_Cycle5.subset_ancIn hXP
    have h1 : X ∩ P = X := Finset.inter_eq_left.mpr hXP
    have h2 : X ∩ G6_Cycle5.ancIn P X = X := Finset.inter_eq_left.mpr hXsubA
    simp only [Inv6, inv6B6, ← toB6_inter, ← toB6_ancIn, h1, h2] at ih ⊢
    rw [PGIDHorizon.ancIn_ancIn] at ih; exact ih
  | @r1 X P X' hXP hX'X _ ih =>
    exact inv6B6_mono_left ((subB6_toB6_iff X P).mpr hXP) ((subB6_toB6_iff X' X).mpr hX'X) ih
  | @r2 X P C hXP hanc _ ih =>
    rcases r2_ccomp_empty_or_self C hXP hanc ih with hE | hSelf
    · rw [hE]
      simpa only [Inv6, toB6_empty] using inv6B6_empty (toB6 (latProjBlock G6_Cycle5 (P \ X) ∅))
    · rw [hSelf]
      have hblk : latProjBlock G6_Cycle5 (P \ X) X = P := by
        have := PGIDHorizon.latProjBlock_eq_ancIn G6_Cycle5 hXP
        rwa [hanc] at this
      rw [hblk]; exact ih
  | @r4 X S₁ S₂ hdisj _ h12 h21 _ _ ihT _ =>
    set P := S₁ ∪ S₂
    set XU := X ∩ P
    set AU := G6_Cycle5.ancIn P XU
    set T := S₂ ∩ AU
    -- First show `openIdx G6_Cycle5 X P S₂ = XU ∩ T`!
    have hopen_eq : openIdx G6_Cycle5 X P S₂ = XU ∩ T := by
      ext v; simp only [openIdx, paSet, XU, T, P, Finset.mem_union, Finset.mem_inter,
        Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨hvS2, hvX | ⟨_, ⟨w, ⟨hw1 | hw2, hwNot2⟩, hdir⟩⟩⟩
        · have hvXU : v ∈ X ∩ (S₁ ∪ S₂) := Finset.mem_inter.mpr ⟨hvX, Finset.mem_union_right _ hvS2⟩
          exact ⟨⟨hvX, Or.inr hvS2⟩, hvS2, G6_Cycle5.inter_subset_ancIn (S₁ ∪ S₂) (X ∩ (S₁ ∪ S₂))
            (Finset.mem_inter.mpr ⟨hvXU, Finset.mem_union_right _ hvS2⟩)⟩
        · have hvX : v ∈ X := h12 w hw1 v hvS2 hdir
          have hvXU : v ∈ X ∩ (S₁ ∪ S₂) := Finset.mem_inter.mpr ⟨hvX, Finset.mem_union_right _ hvS2⟩
          exact ⟨⟨hvX, Or.inr hvS2⟩, hvS2, G6_Cycle5.inter_subset_ancIn (S₁ ∪ S₂) (X ∩ (S₁ ∪ S₂))
            (Finset.mem_inter.mpr ⟨hvXU, Finset.mem_union_right _ hvS2⟩)⟩
        · exact absurd hw2 hwNot2
      · rintro ⟨⟨hvX, _⟩, hvS2, _⟩
        exact ⟨hvS2, Or.inl hvX⟩
    -- Next show `G6_Cycle5.ancIn S₂ (XU ∩ T) = G6_Cycle5.ancIn T (XU ∩ T)`!
    have hanc_eq : G6_Cycle5.ancIn S₂ (XU ∩ T) = G6_Cycle5.ancIn T (XU ∩ T) := by
      apply Finset.Subset.antisymm
      · intro v hv
        rcases G6_Cycle5.mem_ancIn_iff.mp hv with ⟨y, hy, hvS2, hpath⟩
        have hyXU : y ∈ XU := (Finset.mem_inter.mp (Finset.mem_inter.mp hy).1).1
        have hlift : ∀ a, Relation.ReflTransGen (G6_Cycle5.dirIn S₂) a y →
            a ∈ T ∧ Relation.ReflTransGen (G6_Cycle5.dirIn T) a y := by
          intro a hp
          induction hp using Relation.ReflTransGen.head_induction_on with
          | refl => exact ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hy).1).2, Relation.ReflTransGen.refl⟩
          | @head p q hpq _ ihp =>
            have hpP : p ∈ P := Finset.mem_union_right _ hpq.1
            have hpAU : p ∈ AU := G6_Cycle5.ancIn_closed hpP (Finset.mem_inter.mp ihp.1).2 hpq.2.2
            have hpT : p ∈ T := Finset.mem_inter.mpr ⟨hpq.1, hpAU⟩
            exact ⟨hpT, Relation.ReflTransGen.head ⟨hpT, ihp.1, hpq.2.2⟩ ihp.2⟩
        rcases hlift v hpath with ⟨hvT, hpathT⟩
        exact G6_Cycle5.mem_ancIn_iff.mpr ⟨y, Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hy).1, (Finset.mem_inter.mp (Finset.mem_inter.mp hy).1).2⟩, hvT, hpathT⟩
      · intro v hv
        rcases G6_Cycle5.mem_ancIn_iff.mp hv with ⟨y, hy, hvT, hpath⟩
        exact G6_Cycle5.mem_ancIn_iff.mpr ⟨y, Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hy).1, (Finset.mem_inter.mp (Finset.mem_inter.mp hy).2).1⟩,
          (Finset.mem_inter.mp hvT).1,
          rtg_mono_c5 (fun a b hab => ⟨(Finset.mem_inter.mp hab.1).1, (Finset.mem_inter.mp hab.2.1).1, hab.2.2⟩) hpath⟩
    -- Check `r4EdgeCondB6 (toB6 XU) (toB6 AU) (toB6 T) = true`!
    have hXUsubAU : XU ⊆ AU := G6_Cycle5.subset_ancIn Finset.inter_subset_right
    have hAUsubP : AU ⊆ P := G6_Cycle5.ancIn_subset P XU
    have hinvAU : Inv6 XU AU := by
      have h1 : XU ∩ AU = XU := Finset.inter_eq_left.mpr hXUsubAU
      simp only [Inv6, inv6B6, ← toB6_inter, ← toB6_ancIn, h1]
      rw [PGIDHorizon.ancIn_ancIn]
      simpa only [Inv6, inv6B6, ← toB6_inter, ← toB6_ancIn] using ihT
    have hedge : r4EdgeCondB6 (toB6 XU) (toB6 AU) (toB6 T) = true := by
      dsimp only [r4EdgeCondB6]
      rw [Bool.and_eq_true, ← toB6_sdiff, ← toB6_paSet, ← toB6_inter, subB6_toB6_iff,
        ← toB6_paSet, ← toB6_inter, subB6_toB6_iff]
      constructor
      · intro u hu
        rcases Finset.mem_inter.mp hu with ⟨huA1, hupa⟩
        rcases Finset.mem_sdiff.mp huA1 with ⟨huAU, huNotT⟩
        have huNotS2 : u ∉ S₂ := fun h => huNotT (Finset.mem_inter.mpr ⟨h, huAU⟩)
        have huS1 : u ∈ S₁ := (Finset.mem_union.mp (hAUsubP huAU)).resolve_right huNotS2
        simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and] at hupa
        rcases hupa with ⟨v, hvT, hdir⟩
        exact Finset.mem_inter.mpr ⟨h21 v (Finset.mem_inter.mp hvT).1 u huS1 hdir, Finset.mem_union_left _ huS1⟩
      · intro u hu
        rcases Finset.mem_inter.mp hu with ⟨huT, hupa⟩
        have huS2 : u ∈ S₂ := (Finset.mem_inter.mp huT).1
        simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and] at hupa
        rcases hupa with ⟨v, hvA1, hdir⟩
        rcases Finset.mem_sdiff.mp hvA1 with ⟨hvAU, hvNotT⟩
        have hvNotS2 : v ∉ S₂ := fun h => hvNotT (Finset.mem_inter.mpr ⟨h, hvAU⟩)
        have hvS1 : v ∈ S₁ := (Finset.mem_union.mp (hAUsubP hvAU)).resolve_right hvNotS2
        exact Finset.mem_inter.mpr ⟨h12 v hvS1 u huS2 hdir, Finset.mem_union_right _ huS2⟩
    have hcore := inv6B6_r4_core ((subB6_toB6_iff XU AU).mpr hXUsubAU) hinvAU
      ((subB6_toB6_iff T AU).mpr Finset.inter_subset_right) hedge
    have hXUT_sub_S2 : XU ∩ T ⊆ S₂ := Finset.inter_subset_right.trans Finset.inter_subset_left
    have hXUT_sub_T : XU ∩ T ⊆ T := Finset.inter_subset_right
    simp only [Inv6, inv6B6, hopen_eq, ← toB6_inter, ← toB6_ancIn,
      Finset.inter_eq_left.mpr hXUT_sub_S2, hanc_eq]
    simpa only [inv6B6, ← toB6_inter, ← toB6_ancIn, Finset.inter_eq_left.mpr hXUT_sub_T] using hcore
  | @r3 A Mid L X hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
    -- `r3` is a 3-step special case of `hg` on `Fin 3` (`![A, Mid, L]`, `𝒥 = {{0,1}, {1,2}, {1}}`)!
    let S3 : Fin 3 → Finset (Fin 6) := ![A, Mid, L]
    have hBP : BlockPartition G6_Cycle5 S3 := by
      refine ⟨fun i j hij => ?_, fun _ _ _ u => u.elim⟩
      fin_cases i <;> fin_cases j <;>
        simp only [S3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at * <;>
        (first | exact absurd rfl hij | exact hAM | exact hAL | exact hML |
          exact hAM.symm | exact hAL.symm | exact hML.symm)
    have hU : Finset.univ.biUnion S3 = A ∪ Mid ∪ L := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨i, hi⟩; fin_cases i
        · exact Or.inl (Or.inl hi)
        · exact Or.inl (Or.inr hi)
        · exact Or.inr hi
      · rintro ((hA | hM) | hL)
        · exact ⟨0, hA⟩
        · exact ⟨1, hM⟩
        · exact ⟨2, hL⟩
    let 𝒥3 : Finset (Finset (Fin 3)) := { {0, 1}, {1, 2}, {1} }
    have hih : ∀ J ∈ 𝒥3, Inv6 (openIdx G6_Cycle5 X (Finset.univ.biUnion S3) (J.biUnion S3)) (J.biUnion S3) := by
      intro J hJ
      rw [hU]
      simp only [𝒥3, Finset.mem_insert, Finset.mem_singleton] at hJ
      rcases hJ with rfl | rfl | rfl
      · have hJ01 : ({0, 1} : Finset (Fin 3)).biUnion S3 = A ∪ Mid := by
          ext v; simp [S3]
        rw [hJ01]; exact ih1
      · have hJ12 : ({1, 2} : Finset (Fin 3)).biUnion S3 = Mid ∪ L := by
          ext v; simp [S3]
        rw [hJ12]; exact ih2
      · have hJ1 : ({1} : Finset (Fin 3)).biUnion S3 = Mid := by
          ext v; simp [S3]
        rw [hJ1]; exact ih3
    have hpath3 : Relation.ReflTransGen (FlipStep (· ∈ 𝒥3)) (fun _ : Fin 3 => false) (fun _ => true) := by
      let w1 : Fin 3 → Bool := ![true, true, false]
      let w2 : Fin 3 → Bool := ![true, false, false]
      have s1 : FlipStep (· ∈ 𝒥3) (fun _ => false) w1 :=
        ⟨{0, 1}, false, by decide, fun i _ => rfl, by
          funext i; fin_cases i <;> decide⟩
      have s2 : FlipStep (· ∈ 𝒥3) w1 w2 :=
        ⟨{1}, true, by decide, fun i hi => by
          have : i = 1 := Finset.mem_singleton.mp hi; subst this; rfl, by
          funext i; fin_cases i <;> decide⟩
      have s3 : FlipStep (· ∈ 𝒥3) w2 (fun _ => true) :=
        ⟨{1, 2}, false, by decide, fun i hi => by
          fin_cases i <;> simp_all [w2], by
          funext i; fin_cases i <;> decide⟩
      exact Relation.ReflTransGen.tail
        (Relation.ReflTransGen.tail (Relation.ReflTransGen.single s1) s2) s3
    have hres := hg_preserves_Inv6 X 𝒥3 hBP hih hpath3
    rwa [hU] at hres
  | @hg ι _ _ S X 𝒥 hP _ hr ih =>
    exact hg_preserves_Inv6 X 𝒥 hP ih hr
  | @multiSplitFactorSwapProj K _ _ X_T P_T F_A F_W I_A I_W F I D_anc J ℱ
      hX_sub hF_part hFA_F hFA_FW hF_F hF_FW _ _ _ _
      hI_part hIA_I hIA_IW hI_I hI_IW hIA_sub_PK hI_sub_PS hIW_sub_FW
      hD_sub hdep_FA hdep_Fi hdep_FW _ _ hpath ihK ihX =>
    by_contra hnot
    have hpath_full : Relation.ReflTransGen (FullSwapStep ℱ)
        (fun i => decide (i ∈ J), false) (fun i => decide (i ∈ J), true) :=
      rtg_mono_c5 (fun _ _ h => multiSplit_to_fullSwapStep h) hpath
    set PK := F_A ∪ Finset.univ.biUnion F
    set W := P_T \ X_T
    set Iall := Finset.univ.biUnion I
    have hPK_disj_FW : Disjoint PK F_W := by
      refine Finset.disjoint_union_left.mpr ⟨hFA_FW, Finset.disjoint_left.mpr fun v hvF hvW => ?_⟩
      rcases Finset.mem_biUnion.mp hvF with ⟨i, _, hvi⟩
      exact Finset.disjoint_left.mp (hF_FW i) hvi hvW
    have hIA_sub_W : I_A ⊆ W := by rw [← hI_part]; exact Finset.subset_union_left.trans Finset.subset_union_left
    have hIall_sub_W : Iall ⊆ W := by rw [← hI_part]; exact Finset.subset_union_right.trans Finset.subset_union_left
    have hIW_sub_W : I_W ⊆ W := by rw [← hI_part]; exact Finset.subset_union_right
    have hIA_disj_Iall : Disjoint I_A Iall := Finset.disjoint_right.mpr fun v hv hvA => by
      rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
      exact Finset.disjoint_left.mp (hIA_I i) hvA hvi
    -- **Key Claim:** For EVERY `S ∈ ℱ`, `(1 : Fin 6) ∈ S.biUnion F`!
    have h1_in_SF : ∀ S ∈ ℱ, (1 : Fin 6) ∈ S.biUnion F := by
      intro S hS
      by_contra h1NotSF
      set SF := S.biUnion F
      set SI := S.biUnion I
      set PS := SF ∪ F_W
      set XK := PK \ I_A
      set XS := PS \ (SI ∪ I_W)
      have hSF_sub_PK : SF ⊆ PK :=
        (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S)).trans Finset.subset_union_right
      have hSF_eq_inter : PK ∩ PS = SF := by
        ext v; simp only [PS, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hvPK, hvSF | hvFW⟩
          · exact hvSF
          · exact absurd hvFW (Finset.disjoint_left.mp hPK_disj_FW hvPK)
        · intro hvSF; exact ⟨hSF_sub_PK hvSF, Or.inl hvSF⟩
      have hFW_eq_sdiff : PS \ PK = F_W := by
        ext v; simp only [PS, Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hvSF | hvFW, hvNotPK⟩
          · exact absurd (hSF_sub_PK hvSF) hvNotPK
          · exact hvFW
        · intro hvFW; exact ⟨Or.inr hvFW, fun h => Finset.disjoint_left.mp hPK_disj_FW h hvFW⟩
      have hIA_eq_sdiff : PK \ XK = I_A := by
        ext v; simp only [XK, Finset.mem_sdiff]
        constructor
        · rintro ⟨hvPK, hnot⟩
          by_contra hvNotIA; exact hnot ⟨hvPK, hvNotIA⟩
        · intro hvIA; exact ⟨hIA_sub_PK hvIA, fun h => h.2 hvIA⟩
      have hP_eq : PK ∪ PS = P_T := by
        rw [← hF_part]; ext v; simp only [PS, Finset.mem_union]
        exact ⟨fun h => by rcases h with h1 | (h2 | h3); exact Or.inl h1; exact Or.inl (hSF_sub_PK h2); exact Or.inr h3,
               fun h => by rcases h with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2)⟩
      -- Condition 1: `(F_W ∪ paSet G6_Cycle5 F_W) ∩ I_A = ∅` (from `hdep_FW`)
      have hPW_IA : Disjoint (F_W ∪ paSet G6_Cycle5 F_W) I_A := by
        rw [Finset.disjoint_left]; intro v hvFW hvIA
        have hvW : v ∈ W := hIA_sub_W hvIA
        have hmem := hdep_FW (Finset.mem_inter.mpr ⟨hvFW, hvW⟩)
        rcases Finset.mem_union.mp hmem with hvIall | hvIW
        · exact Finset.disjoint_left.mp hIA_disj_Iall hvIA hvIall
        · exact Finset.disjoint_left.mp hIA_IW hvIA hvIW
      -- Condition 2: `SF ∩ I_A ⊆ XS` (since `I_A` is disjoint from `SI ∪ I_W`)
      have hSF_IA : SF ∩ I_A ⊆ XS := by
        intro v hv; rcases Finset.mem_inter.mp hv with ⟨hvSF, hvIA⟩
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hvSF, fun h => ?_⟩
        rcases Finset.mem_union.mp h with hvSI | hvIW
        · exact Finset.disjoint_left.mp hIA_disj_Iall hvIA
            (Finset.biUnion_subset_biUnion_of_subset_left I (Finset.subset_univ S) hvSI)
        · exact Finset.disjoint_left.mp hIA_IW hvIA hvIW
      -- Condition 3 (Coupling!): `Disjoint (paSet G6_Cycle5 (PK \ SF)) (F_W \ XS)`!
      have hCoup : Disjoint (paSet G6_Cycle5 (PK \ SF)) (F_W \ XS) := by
        rw [Finset.disjoint_left]; intro u hupa huFWXS
        simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and] at hupa
        rcases hupa with ⟨v, hvPKSF, hdir⟩
        rcases Finset.mem_sdiff.mp hvPKSF with ⟨hvPK, hvNotSF⟩
        rcases Finset.mem_sdiff.mp huFWXS with ⟨huFW, huNotXS⟩
        have huSIIW : u ∈ SI ∪ I_W := by
          by_contra hnot'; exact huNotXS (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ huFW, hnot'⟩)
        have huW : u ∈ W := by
          rcases Finset.mem_union.mp huSIIW with huSI | huIW
          · exact hIall_sub_W (Finset.biUnion_subset_biUnion_of_subset_left I (Finset.subset_univ S) huSI)
          · exact hIW_sub_W huIW
        have hmem_pa : ∀ (A : Finset (Fin 6)), v ∈ A → u ∈ paSet G6_Cycle5 A := fun A hvA => by
          simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨v, hvA, hdir⟩
        -- Show `u ∉ I_W`: `v ∈ PK = F_A ∪ ⋃ F`, so `u ∈ pa(F_A) ∩ W ⊆ I_A` or `u ∈ pa(F i) ∩ W ⊆ D_anc i ∪ I i ⊆ I_A ∪ I i`!
        have huNotIW : u ∉ I_W := by
          intro huIW
          rcases Finset.mem_union.mp hvPK with hvFA | hvFall
          · have huIA : u ∈ I_A := hdep_FA (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (hmem_pa F_A hvFA), huW⟩)
            exact Finset.disjoint_left.mp hIA_IW huIA huIW
          · rcases Finset.mem_biUnion.mp hvFall with ⟨i, _, hvi⟩
            have hmem := hdep_Fi i (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (hmem_pa (F i) hvi), huW⟩)
            rcases Finset.mem_union.mp hmem with huD | huIi
            · exact Finset.disjoint_left.mp hIA_IW (hD_sub i huD) huIW
            · exact Finset.disjoint_left.mp (hI_IW i) huIi huIW
        have huSI : u ∈ SI := (Finset.mem_union.mp huSIIW).resolve_right huNotIW
        rcases Finset.mem_biUnion.mp huSI with ⟨k₀, hk₀S, huk₀⟩
        have huNotIA : u ∉ I_A := fun h => Finset.disjoint_left.mp (hIA_I k₀) h huk₀
        -- Therefore `v ∉ F_A` (else `u ∈ I_A`)!
        have hvNotFA : v ∉ F_A := fun hvFA => huNotIA (hdep_FA (Finset.mem_inter.mpr
          ⟨Finset.mem_union_right _ (hmem_pa F_A hvFA), huW⟩))
        have hvFall : v ∈ Finset.univ.biUnion F := (Finset.mem_union.mp hvPK).resolve_left hvNotFA
        rcases Finset.mem_biUnion.mp hvFall with ⟨k₁, _, hvk₁⟩
        have hmem := hdep_Fi k₁ (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (hmem_pa (F k₁) hvk₁), huW⟩)
        have huk₁ : u ∈ I k₁ := (Finset.mem_union.mp hmem).resolve_left (fun huD => huNotIA (hD_sub k₁ huD))
        have hk_eq : k₁ = k₀ := by
          by_contra hne; exact Finset.disjoint_left.mp (hI_I k₁ k₀ hne) huk₁ huk₀
        exact hvNotSF (Finset.mem_biUnion.mpr ⟨k₁, hk_eq ▸ hk₀S, hvk₁⟩)
      -- Apply `msPin1B6_core`!
      have h1B : (interB6 (toB6 PK) (toB6 PS)).b1 = false := by
        rw [← toB6_inter, hSF_eq_inter]
        simp [toB6, h1NotSF]
      have hcore := msPin1B6_core
        ((subB6_toB6_iff XK PK).mpr Finset.sdiff_subset) ihK
        ((subB6_toB6_iff XS PS).mpr Finset.sdiff_subset) (ihX S hS)
        h1B
        (by simp only [← toB6_sdiff, hFW_eq_sdiff, hIA_eq_sdiff, ← toB6_paSet, ← toB6_union,
              disjB6_toB6_iff]; exact hPW_IA)
        (by simp only [← toB6_inter, hSF_eq_inter, ← toB6_sdiff, hIA_eq_sdiff, subB6_toB6_iff]
            exact hSF_IA)
        (by simp only [← toB6_inter, hSF_eq_inter, ← toB6_sdiff, hFW_eq_sdiff, ← toB6_paSet,
              disjB6_toB6_iff]; exact hCoup)
      -- Show `X_T ⊆ maxXT`!
      set maxXT := (XK \ SF) ∪ ((XS ∩ SF) \ I_A) ∪ (XS ∩ F_W)
      have hXT_sub_max : X_T ⊆ maxXT := by
        intro v hvX
        have hvP : v ∈ P_T := hX_sub hvX
        have hvNotW : v ∉ W := fun h => (Finset.mem_sdiff.mp h).2 hvX
        have hvNotIA : v ∉ I_A := fun h => hvNotW (hIA_sub_W h)
        have hvNotSI : v ∉ SI := fun h =>
          hvNotW (hIall_sub_W (Finset.biUnion_subset_biUnion_of_subset_left I (Finset.subset_univ S) h))
        have hvNotIW : v ∉ I_W := fun h => hvNotW (hIW_sub_W h)
        rw [← hF_part, Finset.mem_union] at hvP
        rcases hvP with hvPK | hvFW
        · by_cases hvSF : v ∈ SF
          · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hvSF,
                by simp [hvNotSI, hvNotIW]⟩, hvSF⟩, hvNotIA⟩
          · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hvPK, hvNotIA⟩, hvSF⟩
        · refine Finset.mem_union_right _ ?_
          exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
            ⟨Finset.mem_union_right _ hvFW, by simp [hvNotSI, hvNotIW]⟩, hvFW⟩
      have hmax_sub_P : maxXT ⊆ P_T := by
        rw [← hF_part]
        refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
        · exact (Finset.sdiff_subset.trans Finset.sdiff_subset).trans Finset.subset_union_left
        · exact (Finset.sdiff_subset.trans Finset.inter_subset_right).trans (hSF_sub_PK.trans Finset.subset_union_left)
        · exact Finset.inter_subset_right.trans Finset.subset_union_right
      have hmax_inv : Inv6 maxXT P_T := by
        have hcore' : inv6B6 (toB6 maxXT) (toB6 P_T) = true := by
          simp only [← toB6_inter, hSF_eq_inter, ← toB6_sdiff, hIA_eq_sdiff, hFW_eq_sdiff,
            ← toB6_union, hP_eq] at hcore
          exact hcore
        exact hcore'
      exact hnot (inv6B6_mono_left ((subB6_toB6_iff maxXT P_T).mpr hmax_sub_P)
        ((subB6_toB6_iff X_T maxXT).mpr hXT_sub_max) hmax_inv)
    -- Contradiction from `h1_in_SF` via `exists_mem_of_fullPath_c5` + `no_universal_idx_full_c5`!
    obtain ⟨S₀, hS₀⟩ := exists_mem_of_fullPath_c5 hpath_full
    have h1S₀ := h1_in_SF S₀ hS₀
    rcases Finset.mem_biUnion.mp h1S₀ with ⟨i₀, _, h1Fi₀⟩
    obtain ⟨S₁, hS₁, hi₀NotS₁⟩ := no_universal_idx_full_c5 hpath_full i₀
    rcases Finset.mem_biUnion.mp (h1_in_SF S₁ hS₁) with ⟨j, hjS₁, h1Fj⟩
    have hne : j ≠ i₀ := fun h => hi₀NotS₁ (h ▸ hjS₁)
    exact Finset.disjoint_left.mp (hF_F j i₀ hne) h1Fj h1Fi₀

/-- **`G6_Cycle5` target `{5}` is NOT derivable in `TCMultiSplitDerivable`!** -/
theorem g6_cycle5_target_not_TCMultiSplitDerivable :
    ¬ TCMultiSplitDerivable G6_Cycle5 S5_Cycle5 {5} Finset.univ := by
  intro h
  have hinv := TCMultiSplitDerivable_preserves_Inv6 h
  unfold Inv6 at hinv
  have hfalse : inv6B6 (toB6 ({5} : Finset (Fin 6))) (toB6 (Finset.univ : Finset (Fin 6))) = false := by
    decide
  rw [hfalse] at hinv
  exact Bool.false_ne_true hinv

/-- **`G6_Cycle5` target `({5}, ∅)` is NOT identifiable in `TCMultiSplitIdentifies`!** -/
theorem g6_cycle5_target_not_TCMultiSplitIdentifies :
    ¬ TCMultiSplitIdentifies G6_Cycle5 S5_Cycle5 {5} ∅ := by
  intro h
  unfold TCMultiSplitIdentifies at h
  have hU : (Finset.univ \ (∅ : Finset (Fin 6))) = Finset.univ := by decide
  rw [hU] at h
  exact g6_cycle5_target_not_TCMultiSplitDerivable h

/-- **HEADLINE THEOREM 1 — General Incompleteness of Level-5 `TCMultiSplit` (`tcMultiSplit_incomplete_general`):**
Even at `n = 6` on a Markovian DAG (`G6_Cycle5`, 5 premises), `TCMultiSplit` is strictly incomplete
for all-models `PGIdentifiable`! -/
theorem tcMultiSplit_incomplete_general :
    ∃ (G : SemiMarkovianGraph (Fin 6) Empty)
      (𝒟 : Finset (Finset (Fin 6) × Finset (Fin 6)))
      (X Y : Finset (Fin 6)),
      PGIdentifiable G 𝒟 X Y ∧ ¬ TCMultiSplitIdentifies G 𝒟 X Y :=
  ⟨G6_Cycle5, S5_Cycle5, {5}, ∅, g6_cycle5_target_PGIdentifiable,
    g6_cycle5_target_not_TCMultiSplitIdentifies⟩

end G6Bridge

/-! ### Part 1c: Level-6 Calculus `TCLevel6Derivable` & Strict 6-Level Separation `TCMultiSplit ⊊ TCLevel6` -/

section Level6Calculus

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- **Level-6 All-Models Calculus `TCLevel6 := TCMultiSplit + ADMG 5-Block CyclicLRProj`:**
Extends `TCMultiSplit` with the two-sided generalized-inverse projector trace rule `cyclic5`
(`admgCyclic5_PGIdentifiable`), valid on ALL finite semi-Markovian ADMGs with zero positivity
and zero rank assumptions on the cyclic blocks. -/
inductive TCLevel6Derivable (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V)) :
    Finset V → Finset V → Prop
  | input {p : Finset V × Finset V} : p ∈ 𝒟 → Disjoint p.1 p.2 →
      TCLevel6Derivable G 𝒟 p.1 (Finset.univ \ p.2)
  | empty (P : Finset V) : TCLevel6Derivable G 𝒟 ∅ P
  | canon_down {X P : Finset V} : X ⊆ P → TCLevel6Derivable G 𝒟 X P →
      TCLevel6Derivable G 𝒟 X (G.ancIn P X)
  | canon_up {X P : Finset V} : X ⊆ P → TCLevel6Derivable G 𝒟 X (G.ancIn P X) →
      TCLevel6Derivable G 𝒟 X P
  | r1 {X P X' : Finset V} : X ⊆ P → X' ⊆ X → TCLevel6Derivable G 𝒟 X P →
      TCLevel6Derivable G 𝒟 X' P
  | r2 {X P : Finset V} (C : Finset V) : X ⊆ P → G.ancIn P X = P → TCLevel6Derivable G 𝒟 X P →
      TCLevel6Derivable G 𝒟 (PGIDHorizon.latProjCCompOfSet G (P \ X) X C)
        (latProjBlock G (P \ X) (PGIDHorizon.latProjCCompOfSet G (P \ X) X C))
  | r4 {X S₁ S₂ : Finset V} : Disjoint S₁ S₂ → NoCrossLatent G S₁ S₂ →
      (∀ v ∈ S₁, ∀ w ∈ S₂, G.dir w v → w ∈ X) → (∀ v ∈ S₂, ∀ w ∈ S₁, G.dir w v → w ∈ X) →
      TCLevel6Derivable G 𝒟 X (S₁ ∪ S₂) →
      TCLevel6Derivable G 𝒟 (openIdx G X (S₁ ∪ S₂) S₁) S₁ →
      TCLevel6Derivable G 𝒟 (openIdx G X (S₁ ∪ S₂) S₂) S₂
  | r3 {A Mid L X : Finset V} : Disjoint A Mid → Disjoint A L → Disjoint Mid L →
      NoCrossLatent G A Mid → NoCrossLatent G A L → NoCrossLatent G Mid L →
      TCLevel6Derivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (A ∪ Mid)) (A ∪ Mid) →
      TCLevel6Derivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (Mid ∪ L)) (Mid ∪ L) →
      TCLevel6Derivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) Mid) Mid →
      TCLevel6Derivable G 𝒟 X (A ∪ Mid ∪ L)
  | hg {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Finset V} (X : Finset V)
      (𝒥 : Finset (Finset ι)) : BlockPartition G S →
      (∀ J ∈ 𝒥, TCLevel6Derivable G 𝒟 (openIdx G X (Finset.univ.biUnion S) (J.biUnion S))
        (J.biUnion S)) →
      Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true) →
      TCLevel6Derivable G 𝒟 X (Finset.univ.biUnion S)
  | multiSplitFactorSwapProj {K : Type} [Fintype K] [DecidableEq K]
      {X_T P_T F_A F_W I_A I_W : Finset V} {F I D_anc : K → Finset V}
      (J : Finset K) (ℱ : Finset (Finset K)) :
      X_T ⊆ P_T →
      F_A ∪ Finset.univ.biUnion F ∪ F_W = P_T →
      (∀ i, Disjoint F_A (F i)) → Disjoint F_A F_W →
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) → (∀ i, Disjoint (F i) F_W) →
      (∀ i, NoCrossLatent G F_A (F i)) → NoCrossLatent G F_A F_W →
      (∀ i j, i ≠ j → NoCrossLatent G (F i) (F j)) → (∀ i, NoCrossLatent G (F i) F_W) →
      I_A ∪ Finset.univ.biUnion I ∪ I_W = P_T \ X_T →
      (∀ i, Disjoint I_A (I i)) → Disjoint I_A I_W →
      (∀ i j, i ≠ j → Disjoint (I i) (I j)) → (∀ i, Disjoint (I i) I_W) →
      I_A ⊆ F_A ∪ Finset.univ.biUnion F →
      (∀ i, I i ⊆ F i ∪ F_W) → I_W ⊆ F_W →
      (∀ i, D_anc i ⊆ I_A) →
      (F_A ∪ paSet G F_A) ∩ (P_T \ X_T) ⊆ I_A →
      (∀ i, (F i ∪ paSet G (F i)) ∩ (P_T \ X_T) ⊆ D_anc i ∪ I i) →
      (F_W ∪ paSet G F_W) ∩ (P_T \ X_T) ⊆ Finset.univ.biUnion I ∪ I_W →
      TCLevel6Derivable G 𝒟 ((F_A ∪ Finset.univ.biUnion F) \ I_A) (F_A ∪ Finset.univ.biUnion F) →
      (∀ S ∈ ℱ, TCLevel6Derivable G 𝒟 ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) (S.biUnion F ∪ F_W)) →
      Relation.ReflTransGen (MultiSplitSwapStep D_anc J ℱ)
        (fun i => decide (i ∈ J), false) (fun i => decide (i ∈ J), true) →
      TCLevel6Derivable G 𝒟 X_T P_T
  | cyclic5 {X_T P_T : Finset V} (F I : Fin 5 → Finset V) :
      X_T ⊆ P_T →
      F 0 ∪ F 1 ∪ F 2 ∪ F 3 ∪ F 4 = P_T →
      (∀ r s : Fin 5, r ≠ s → Disjoint (F r) (F s)) →
      (∀ r s : Fin 5, r ≠ s → NoCrossLatent G (F r) (F s)) →
      I 0 ∪ I 1 ∪ I 2 ∪ I 3 ∪ I 4 = P_T \ X_T →
      (∀ r s : Fin 5, r ≠ s → Disjoint (I r) (I s)) →
      (∀ r : Fin 5, I (r + 1) ⊆ F r ∪ F (r + 1)) →
      (∀ r : Fin 5, (F r ∪ paSet G (F r)) ∩ (P_T \ X_T) ⊆ I r ∪ I (r + 1)) →
      TCLevel6Derivable G 𝒟 ((F 0 ∪ F 1) \ I 1) (F 0 ∪ F 1) →
      TCLevel6Derivable G 𝒟 ((F 3 ∪ F 4 ∪ F 0) \ (I 4 ∪ I 0)) (F 3 ∪ F 4 ∪ F 0) →
      TCLevel6Derivable G 𝒟 ((F 0 ∪ F 1 ∪ F 2 ∪ F 3) \ (I 1 ∪ I 2 ∪ I 3)) (F 0 ∪ F 1 ∪ F 2 ∪ F 3) →
      TCLevel6Derivable G 𝒟 ((F 2 ∪ F 3 ∪ F 4 ∪ F 0) \ (I 3 ∪ I 4 ∪ I 0)) (F 2 ∪ F 3 ∪ F 4 ∪ F 0) →
      TCLevel6Derivable G 𝒟 ((F 4 ∪ F 0 ∪ F 1 ∪ F 2) \ (I 0 ∪ I 1 ∪ I 2)) (F 4 ∪ F 0 ∪ F 1 ∪ F 2) →
      TCLevel6Derivable G 𝒟 X_T P_T

/-- `TCLevel6` identifies target `(X, Y)`. -/
def TCLevel6Identifies (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V))
    (X Y : Finset V) : Prop :=
  TCLevel6Derivable G 𝒟 X (Finset.univ \ Y)

/-- **Full Soundness of `TCLevel6` on ALL Semi-Markovian ADMGs (`TCLevel6Derivable.sound`):** -/
theorem TCLevel6Derivable.sound {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X P : Finset V} (h : TCLevel6Derivable G 𝒟 X P) :
    PGIdentifiable G 𝒟 X (Finset.univ \ P) := by
  induction h with
  | @input p hp _ =>
    intro Dom M₁ M₂ _ _ heq obs; rw [compl_compl']; exact heq p hp obs
  | empty P =>
    intro Dom M₁ M₂ _ _ _ obs; rw [QXY_empty_eq_one, QXY_empty_eq_one]
  | @canon_down X P hXP _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    rw [← QXY_canon M₁ hXP, ← QXY_canon M₂ hXP]; exact ih Dom M₁ M₂ h₁ h₂ heq obs
  | @canon_up X P hXP _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    rw [QXY_canon M₁ hXP, QXY_canon M₂ hXP]; exact ih Dom M₁ M₂ h₁ h₂ heq obs
  | @r1 X P X' hXP hX'X _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    rw [QXY_canon M₁ (hX'X.trans hXP), QXY_canon M₂ (hX'X.trans hXP),
      PGIDHorizon.QXY_subset_sdiff_anc M₁ hXP hX'X, PGIDHorizon.QXY_subset_sdiff_anc M₂ hXP hX'X]
    exact sumOver_congr (fun o _ => ih Dom M₁ M₂ h₁ h₂ heq o)
  | @r2 X P C hXP hanc _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    exact PGIDHorizon.QXY_latProj_ccompOfSet_eq_of_QXY_eq (C := C) h₁ h₂ hXP hanc
      (ih Dom M₁ M₂ h₁ h₂ heq) obs
  | @r4 X S₁ S₂ hdisj hlat h12 h21 _ _ ihT ih1 =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    have eT := ihT Dom M₁ M₂ h₁ h₂ heq obs
    have e1 := ih1 Dom M₁ M₂ h₁ h₂ heq obs
    rw [QXY_eq_block_mul_block M₁ hdisj hlat h12 h21,
      QXY_eq_block_mul_block M₂ hdisj hlat h12 h21] at eT
    have hpos : 0 < blockQ M₁ X (S₁ ∪ S₂) S₁ obs := M₁.QXY_pos_of_isPositive h₁ _ _ obs
    have e1' : blockQ M₁ X (S₁ ∪ S₂) S₁ obs = blockQ M₂ X (S₁ ∪ S₂) S₁ obs := e1
    show blockQ M₁ X (S₁ ∪ S₂) S₂ obs = blockQ M₂ X (S₁ ∪ S₂) S₂ obs
    rw [← e1'] at eT; exact mul_left_cancel₀ (ne_of_gt hpos) eT
  | @r3 A Mid L X hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
    exact r3_PGIdentifiable 𝒟 hAM hAL hML lAM lAL lML ih1 ih2 ih3
  | @hg ι _ _ S X 𝒥 hP _ hr ih =>
    exact hg_PGIdentifiable hP 𝒟 X 𝒥 ih hr
  | multiSplitFactorSwapProj J ℱ hX hFp hFAF hFAFW hFF hFFW lFAF lFAFW lFF lFFW
      hIp hIAI hIAIW hII hIIW hIAPK hIPS hIWFW hDsub hdFA hdFi hdFW _ _ hpath ihK ihX =>
    exact admgMultiSplitFactorSwapProj_PGIdentifiable J ℱ hX hFp hFAF hFAFW hFF hFFW
      lFAF lFAFW lFF lFFW hIp hIAI hIAIW hII hIIW hIAPK hIPS hIWFW hDsub hdFA hdFi hdFW
      ihK ihX hpath
  | cyclic5 F I hXT hFp hFdisj hFlat hIp hIdisj hIsub hDep _ _ _ _ _ ih01 ih340 ih0123 ih2340 ih4012 =>
    exact admgCyclic5_PGIdentifiable F I hXT hFp hFdisj hFlat hIp hIdisj hIsub hDep
      ih01 ih340 ih0123 ih2340 ih4012

theorem TCLevel6Identifies.sound {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X Y : Finset V} (h : TCLevel6Identifies G 𝒟 X Y) : PGIdentifiable G 𝒟 X Y := by
  have := TCLevel6Derivable.sound h; rwa [compl_compl'] at this

/-- Every `TCMultiSplit`-derivable atom is `TCLevel6`-derivable. -/
theorem TCMultiSplitDerivable.toTCLevel6 {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V} (h : TCMultiSplitDerivable G 𝒟 X P) :
    TCLevel6Derivable G 𝒟 X P := by
  induction h with
  | input hp hd => exact TCLevel6Derivable.input hp hd
  | empty P => exact TCLevel6Derivable.empty P
  | canon_down hXP _ ih => exact TCLevel6Derivable.canon_down hXP ih
  | canon_up hXP _ ih => exact TCLevel6Derivable.canon_up hXP ih
  | r1 hXP hX'X _ ih => exact TCLevel6Derivable.r1 hXP hX'X ih
  | r2 C hXP hanc _ ih => exact TCLevel6Derivable.r2 C hXP hanc ih
  | r4 hd hl h12 h21 _ _ ihT ih1 => exact TCLevel6Derivable.r4 hd hl h12 h21 ihT ih1
  | r3 hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
    exact TCLevel6Derivable.r3 hAM hAL hML lAM lAL lML ih1 ih2 ih3
  | hg X 𝒥 hP _ hr ih => exact TCLevel6Derivable.hg X 𝒥 hP ih hr
  | multiSplitFactorSwapProj J ℱ hX hFp hFAF hFAFW hFF hFFW lFAF lFAFW lFF lFFW
      hIp hIAI hIAIW hII hIIW hIAPK hIPS hIWFW hDsub hdFA hdFi hdFW _ _ hpath ihK ihX =>
    exact TCLevel6Derivable.multiSplitFactorSwapProj J ℱ hX hFp hFAF hFAFW hFF hFFW
      lFAF lFAFW lFF lFFW hIp hIAI hIAIW hII hIIW hIAPK hIPS hIWFW hDsub hdFA hdFi hdFW
      ihK ihX hpath

theorem TCMultiSplitIdentifies.toTCLevel6 {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V} (h : TCMultiSplitIdentifies G 𝒟 X Y) :
    TCLevel6Identifies G 𝒟 X Y :=
  TCMultiSplitDerivable.toTCLevel6 h

/-- `G6_Cycle5` target `({5}, ∅)` IS derivable in `TCLevel6Identifies`! -/
theorem g6_cycle5_target_TCLevel6Identifies :
    TCLevel6Identifies G6_Cycle5 S5_Cycle5 {5} ∅ := by
  unfold TCLevel6Identifies
  have hP : (Finset.univ \ (∅ : Finset (Fin 6))) = Finset.univ := by decide
  rw [hP]
  let F : Fin 5 → Finset (Fin 6) := ![{1}, {2}, {3}, {4}, {0, 5}]
  let I : Fin 5 → Finset (Fin 6) := ![{0}, {1}, {2}, {3}, {4}]
  refine TCLevel6Derivable.cyclic5 F I
    (by decide) (by decide)
    (fun r s hne => by fin_cases r <;> fin_cases s <;> first | exact absurd rfl hne | decide)
    (fun _ _ _ u => u.elim)
    (by decide)
    (fun r s hne => by fin_cases r <;> fin_cases s <;> first | exact absurd rfl hne | decide)
    (fun r => by fin_cases r <;> decide)
    (fun r => by fin_cases r <;> decide)
    ?_ ?_ ?_ ?_ ?_
  · have h1 : (F 0 ∪ F 1) \ I 1 = {2} := by decide
    have h2 : F 0 ∪ F 1 = Finset.univ \ ({0, 3, 4, 5} : Finset (Fin 6)) := by decide
    rw [h1, h2]; exact TCLevel6Derivable.input (p := ({2}, {0, 3, 4, 5})) (by decide) (by decide)
  · have h1 : (F 3 ∪ F 4 ∪ F 0) \ (I 4 ∪ I 0) = {1, 5} := by decide
    have h2 : F 3 ∪ F 4 ∪ F 0 = Finset.univ \ ({2, 3} : Finset (Fin 6)) := by decide
    rw [h1, h2]; exact TCLevel6Derivable.input (p := ({1, 5}, {2, 3})) (by decide) (by decide)
  · have h1 : (F 0 ∪ F 1 ∪ F 2 ∪ F 3) \ (I 1 ∪ I 2 ∪ I 3) = {4} := by decide
    have h2 : F 0 ∪ F 1 ∪ F 2 ∪ F 3 = Finset.univ \ ({0, 5} : Finset (Fin 6)) := by decide
    rw [h1, h2]; exact TCLevel6Derivable.input (p := ({4}, {0, 5})) (by decide) (by decide)
  · have h1 : (F 2 ∪ F 3 ∪ F 4 ∪ F 0) \ (I 3 ∪ I 4 ∪ I 0) = {1, 5} := by decide
    have h2 : F 2 ∪ F 3 ∪ F 4 ∪ F 0 = Finset.univ \ ({2} : Finset (Fin 6)) := by decide
    rw [h1, h2]; exact TCLevel6Derivable.input (p := ({1, 5}, {2})) (by decide) (by decide)
  · have h1 : (F 4 ∪ F 0 ∪ F 1 ∪ F 2) \ (I 0 ∪ I 1 ∪ I 2) = {3, 5} := by decide
    have h2 : F 4 ∪ F 0 ∪ F 1 ∪ F 2 = Finset.univ \ ({4} : Finset (Fin 6)) := by decide
    rw [h1, h2]; exact TCLevel6Derivable.input (p := ({3, 5}, {4})) (by decide) (by decide)

/-- **HEADLINE THEOREM 2 — Strict 6-Level Separation `TCMultiSplit ⊊ TCLevel6`
(`tcLevel6_strictly_stronger_than_tcMultiSplit`):**
Completes the **6-level strict hierarchy** over all finite domains:
`TC ⊊ TCPlus ⊊ TCPlus2 ⊊ TCUnified ⊊ TCMultiSplit ⊊ TCLevel6`! -/
theorem tcLevel6_strictly_stronger_than_tcMultiSplit :
    (∀ {V' U' : Type} [Fintype V'] [DecidableEq V'] [Fintype U'] [DecidableEq U']
       (G : SemiMarkovianGraph V' U') (𝒟 : Finset (Finset V' × Finset V')) (X Y : Finset V'),
       TCMultiSplitIdentifies G 𝒟 X Y → TCLevel6Identifies G 𝒟 X Y) ∧
    (∃ (G : SemiMarkovianGraph (Fin 6) Empty)
       (𝒟 : Finset (Finset (Fin 6) × Finset (Fin 6)))
       (X Y : Finset (Fin 6)),
       TCLevel6Identifies G 𝒟 X Y ∧ ¬ TCMultiSplitIdentifies G 𝒟 X Y) :=
  ⟨fun _ _ _ _ h => TCMultiSplitIdentifies.toTCLevel6 h,
   ⟨G6_Cycle5, S5_Cycle5, {5}, ∅, g6_cycle5_target_TCLevel6Identifies,
     g6_cycle5_target_not_TCMultiSplitIdentifies⟩⟩

end Level6Calculus

/-! ### Part 2: Level-7 Infinite-`k` Nilpotent-Quotient Trace Theorem (`nilpotent_quotient_trace_eq`) -/

section NilpotentQuotientTrace

/-- Any nilpotent real square matrix has trace `0`. -/
theorem matrix_trace_eq_zero_of_pow_eq_zero
    {m : Type} [Fintype m] [DecidableEq m]
    {N : Matrix m m ℝ} {r : ℕ} (hN : N ^ r = 0) :
    N.trace = 0 :=
  isNilpotent_iff_eq_zero.mp (Matrix.isNilpotent_trace_of_isNilpotent ⟨r, hN⟩)

/-- **HEADLINE THEOREM 3 — Level-7 Infinite-`k` Nilpotent-Quotient Trace Theorem
(`nilpotent_quotient_trace_eq`):**
For ANY finite index types `m n`, ANY real matrices `A : Matrix m n ℝ` and `B : Matrix n m ℝ`
(ZERO positivity, ZERO rank, ZERO invertibility assumptions!), ANY natural number `k : ℕ`,
and ANY generalized inverse `G : Matrix n m ℝ` of `X_k := (A * B) ^ k * A` (`X_k * G * X_k = X_k`):
```
(A * B).trace = ((A * B) ^ (k + 1) * A * G).trace
```
**Proof:** Set `C := A * B`, `P := X_k * G`, `Q := 1 - P`. Then `Q * X_k = 0`, `Q * C * P = 0`,
`(Q * C * Q) ^ r = Q * C ^ r * Q` for all `r ≥ 1`, hence `(Q * C * Q) ^ (k + 1) = Q * X_k * B * Q = 0`
(nilpotent!), so `(C * Q).trace = (Q * C * Q).trace = 0` and `C.trace = (C * P).trace = (X_{k+1} * G).trace`! -/
theorem nilpotent_quotient_trace_eq
    {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (B : Matrix n m ℝ) (k : ℕ)
    (G : Matrix n m ℝ) (hG : ((A * B) ^ k * A) * G * ((A * B) ^ k * A) = (A * B) ^ k * A) :
    (A * B).trace = ((A * B) ^ (k + 1) * A * G).trace := by
  set C : Matrix m m ℝ := A * B
  set Xk : Matrix m n ℝ := C ^ k * A
  set P : Matrix m m ℝ := Xk * G
  set Q : Matrix m m ℝ := 1 - P
  have hP2 : P * P = P := by
    calc P * P = (Xk * G * Xk) * G := by simp only [P, Matrix.mul_assoc]
      _ = Xk * G := by rw [hG]
  have hQ2 : Q * Q = Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP2]
    abel
  have hQX : Q * Xk = 0 := by
    simp only [Q, P, Matrix.sub_mul, Matrix.one_mul, hG, sub_self]
  have hQCP : Q * C * P = 0 := by
    have hCX : C * Xk = Xk * (B * A) := by
      calc C * Xk = (C * C ^ k) * A := by simp only [Xk, Matrix.mul_assoc]
        _ = (C ^ k * C) * A := by rw [← pow_succ', pow_succ]
        _ = Xk * (B * A) := by simp only [Xk, C, Matrix.mul_assoc]
    calc Q * C * P = Q * (C * Xk) * G := by simp only [P, Matrix.mul_assoc]
      _ = Q * (Xk * (B * A)) * G := by rw [hCX]
      _ = (Q * Xk) * ((B * A) * G) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hQX, Matrix.zero_mul]
  have hQCQ_pow : ∀ r : ℕ, 1 ≤ r → (Q * C * Q) ^ r = Q * C ^ r * Q := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero => simp
      | succ r' =>
        have ih' := ih (Nat.succ_pos r')
        rw [pow_succ', ih']
        calc (Q * C * Q) * (Q * C ^ (r' + 1) * Q)
            = Q * C * (Q * Q) * C ^ (r' + 1) * Q := by simp only [Matrix.mul_assoc]
          _ = Q * C * Q * C ^ (r' + 1) * Q := by rw [hQ2]
          _ = Q * C * (1 - P) * C ^ (r' + 1) * Q := rfl
          _ = Q * C * C ^ (r' + 1) * Q - (Q * C * P) * C ^ (r' + 1) * Q := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
          _ = Q * (C * C ^ (r' + 1)) * Q := by
              rw [hQCP, Matrix.zero_mul, Matrix.zero_mul, sub_zero]; simp only [Matrix.mul_assoc]
          _ = Q * C ^ (r' + 2) * Q := by rw [← pow_succ']
  have hnilp : (Q * C * Q) ^ (k + 1) = 0 := by
    rw [hQCQ_pow (k + 1) (Nat.succ_pos k), pow_succ]
    calc Q * (C ^ k * C) * Q
        = (Q * Xk) * B * Q := by simp only [Xk, C, Matrix.mul_assoc]
      _ = 0 := by rw [hQX, Matrix.zero_mul, Matrix.zero_mul]
  have htrCQ : (C * Q).trace = 0 := by
    calc (C * Q).trace = (C * (Q * Q)).trace := by rw [hQ2]
      _ = ((C * Q) * Q).trace := by rw [← Matrix.mul_assoc]
      _ = (Q * (C * Q)).trace := Matrix.trace_mul_comm _ _
      _ = (Q * C * Q).trace := by rw [← Matrix.mul_assoc]
      _ = 0 := matrix_trace_eq_zero_of_pow_eq_zero hnilp
  have hPQ : P + Q = 1 := by simp [Q]
  calc C.trace = (C * 1).trace := by rw [Matrix.mul_one]
    _ = (C * (P + Q)).trace := by rw [hPQ]
    _ = (C * P + C * Q).trace := by rw [Matrix.mul_add]
    _ = (C * P).trace + (C * Q).trace := Matrix.trace_add _ _
    _ = (C * P).trace := by rw [htrCQ, add_zero]
    _ = (C * C ^ k * A * G).trace := by simp only [P, Xk, Matrix.mul_assoc]
    _ = (C ^ (k + 1) * A * G).trace := by rw [← pow_succ']

/-- **Two-Model Identifiability Form (`nilpotent_quotient_trace_id`):**
For ANY `k : ℕ` and ANY real matrices `A, A' : Matrix m n ℝ`, `B, B' : Matrix n m ℝ`:
if `(A * B) ^ k * A = (A' * B') ^ k * A'` and `(A * B) ^ (k + 1) * A = (A' * B') ^ (k + 1) * A'`,
then `(A * B).trace = (A' * B').trace`! -/
theorem nilpotent_quotient_trace_id
    {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A A' : Matrix m n ℝ) (B B' : Matrix n m ℝ) (k : ℕ)
    (hk : (A * B) ^ k * A = (A' * B') ^ k * A')
    (hk1 : (A * B) ^ (k + 1) * A = (A' * B') ^ (k + 1) * A') :
    (A * B).trace = (A' * B').trace := by
  obtain ⟨G, hG⟩ := exists_generalized_inverse ((A * B) ^ k * A)
  have hG' : ((A' * B') ^ k * A') * G * ((A' * B') ^ k * A') = (A' * B') ^ k * A' := by
    rwa [← hk]
  rw [nilpotent_quotient_trace_eq A B k G hG, nilpotent_quotient_trace_eq A' B' k G hG', hk1]

/-- **HEADLINE THEOREM 4 — 3-Factor Nilpotent-Quotient Trace Theorem (`three_factor_nilpotent_trace_eq`):**
For ANY finite index types `m n p` and ANY real matrices `X, X' : Matrix m n ℝ`,
`Y, Y' : Matrix n p ℝ`, `Z, Z' : Matrix p m ℝ` (ZERO positivity, ZERO rank/invertibility!):
if `X * Y = X' * Y'`, `Y = Y'`, and `Z * X = Z' * X'`, then `(X * Y * Z).trace = (X' * Y' * Z').trace`! -/
theorem three_factor_nilpotent_trace_eq
    {m n p : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (X X' : Matrix m n ℝ) (Y Y' : Matrix n p ℝ) (Z Z' : Matrix p m ℝ)
    (hXY : X * Y = X' * Y') (hY : Y = Y') (hZX : Z * X = Z' * X') :
    (X * Y * Z).trace = (X' * Y' * Z').trace := by
  have hk1 : (X * (Y * Z)) ^ 1 * X = (X' * (Y' * Z')) ^ 1 * X' := by
    calc (X * (Y * Z)) ^ 1 * X = (X * Y) * (Z * X) := by simp [Matrix.mul_assoc]
      _ = (X' * Y') * (Z' * X') := by rw [hXY, hZX]
      _ = (X' * (Y' * Z')) ^ 1 * X' := by simp [Matrix.mul_assoc]
  have hk2 : (X * (Y * Z)) ^ 2 * X = (X' * (Y' * Z')) ^ 2 * X' := by
    calc (X * (Y * Z)) ^ 2 * X
        = (X * Y) * (Z * X) * Y * (Z * X) := by simp [pow_two, Matrix.mul_assoc]
      _ = (X' * Y') * (Z' * X') * Y' * (Z' * X') := by rw [hXY, hY, hZX]
      _ = (X' * (Y' * Z')) ^ 2 * X' := by simp [pow_two, Matrix.mul_assoc]
  have htr := nilpotent_quotient_trace_id X X' (Y * Z) (Y' * Z') 1 hk1 hk2
  simpa only [Matrix.mul_assoc] using htr

/-- **HEADLINE THEOREM 5 — 6-Factor Cyclic Nilpotent-Quotient Trace Theorem (`cyclic6_nilpotent_trace_eq`):**
Resolves the 6-factor cycle trace `(M₀ * M₁ * M₂ * M₃ * M₄ * M₅).trace` with ZERO positivity and
ZERO rank assumptions from ONLY 3 cyclic arcs:
- `arc(0, 5) = M₀ * M₁ * M₂ * M₃ * M₄`
- `arc(4, 5) = M₄`
- `arc(5, 4) = M₅ * M₀ * M₁ * M₂ * M₃`! -/
theorem cyclic6_nilpotent_trace_eq
    {n₀ n₁ n₂ n₃ n₄ n₅ : Type}
    [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] [Fintype n₃] [DecidableEq n₃]
    [Fintype n₄] [DecidableEq n₄] [Fintype n₅] [DecidableEq n₅]
    (M₀ M₀' : Matrix n₀ n₁ ℝ) (M₁ M₁' : Matrix n₁ n₂ ℝ)
    (M₂ M₂' : Matrix n₂ n₃ ℝ) (M₃ M₃' : Matrix n₃ n₄ ℝ)
    (M₄ M₄' : Matrix n₄ n₅ ℝ) (M₅ M₅' : Matrix n₅ n₀ ℝ)
    (h05 : M₀ * M₁ * M₂ * M₃ * M₄ = M₀' * M₁' * M₂' * M₃' * M₄')
    (h45 : M₄ = M₄')
    (h54 : M₅ * M₀ * M₁ * M₂ * M₃ = M₅' * M₀' * M₁' * M₂' * M₃') :
    (M₀ * M₁ * M₂ * M₃ * M₄ * M₅).trace = (M₀' * M₁' * M₂' * M₃' * M₄' * M₅').trace := by
  have htr := three_factor_nilpotent_trace_eq
    (M₀ * M₁ * M₂ * M₃) (M₀' * M₁' * M₂' * M₃') M₄ M₄' M₅ M₅'
    (by simpa only [Matrix.mul_assoc] using h05)
    h45
    (by simpa only [Matrix.mul_assoc] using h54)
  simpa only [Matrix.mul_assoc] using htr

end NilpotentQuotientTrace

end TCCyclic5Separation
end Causality
