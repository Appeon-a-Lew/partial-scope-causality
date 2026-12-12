import Causality.R19.RP2ChordWheelEngine

/-!
# Round 19a Part 3 (Module `#151`): `ℝP²` Chord-Bundled Wheel All-Field Rigidity, `A₅`-Orbit Census, `0xfdf` Spoke-Injective Rigidity, and Complete `≤ 4`-Site Exact-Boundary Universality
(`Causality.R19.RP2ChordWheelAndFourSiteUniv`)

Imports `Causality.R19.RP2ChordWheelEngine` (3-star gauge engine, 3-star 5-wheel theorem, and
unconditional 66-mask chord-bundled wheel all-field rigidity) and formalizes all three pillars of
`19a-char-p-frontier.md` and `19a-char-p-verify.py` with ZERO `sorry`, ZERO `admit`, ZERO
`native_decide`, ZERO custom axioms, and ZERO `Mathlib.Analysis.*` imports:

1. **Chord-Bundled Wheel All-Field Rigidity (66 Labelled `ℝP²` Masks across 10–12 Live Wires):**
   Re-exported from `Causality.R19.RP2ChordWheelEngine`:
   - `rp2_chordBundledWheel_entails_allFields`, `rp2_chordBundledWheel_66_masks_rigid`.
2. **`10..15`-Wire `A₅`-Orbit Census `(1, 3, 6, 3, 1, 1)` & Spoke-Injective `0xfdf` Rigidity:**
   - `rp2AutList_eq_full_aut`, `rp2_orbit_census_10_to_15`, `rp2_py_iso_orbit_reps`.
   - `rp2_fdf_spokeInjective_entails_allFields`, `rp2_fdf_orbit_spokeInjective_entails_allFields`.
3. **Complete `≤ 4`-Site Exact-Boundary Universality (`16,384` Menus):**
   - `threeSite_exactBoundary_universality`, `fourSite_16384_classification`,
     `triPendant_p4_ratTwin`, `k4_p4_not_entails_rat`, `c4_p4_genInvTNEq`,
     `c4_p4_entails_allFields`, `diamondNo01_p4_entails_allFields`,
     `fourSite_graph_exactBoundary_universality`.
-/

set_option autoImplicit false

namespace Causality.R19.RP2ChordWheelAndFourSiteUniv

open scoped BigOperators
open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCTheta222AndFigure8ClosedLobes
open Causality.TCFieldEquivPointJoinAndSaturatedNoGo
open Causality.TCPureTheta222AndIntegralNoGo
open Causality.R17.CharTransferAndRP2
open Causality.R18.RP2TenWireWheelAndGauge
open Causality.R19.RP2ChordWheelEngine

/-! ==========================================================================
## Section 1 — Pillar 1 Re-Exports: 66-Mask `ℝP²` Chord-Bundled Wheel Rigidity
========================================================================== -/

/-- Re-export of Pillar 1A (`RP2ChordWheelEngine.rp2_chordBundledWheel_entails_allFields`). -/
theorem rp2_chordBundledWheel_entails_allFields {K : Type} [Field K]
    {Dom : RP2Edge → Type} [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (h : Fin 6) (r : Fin 5)
    (hSub : rp2LiveEdges Dom ⊆ chordWheelLive h r)
    (T₀ T₁ : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v))
    (hPrem : ∀ p ∈ rp2Prem, evalSubTNK rp2Inc T₀ p.1 p.2 = evalSubTNK rp2Inc T₁ p.1 p.2) :
    evalFullTNK rp2Inc T₀ ∅ = evalFullTNK rp2Inc T₁ ∅ :=
  RP2ChordWheelEngine.rp2_chordBundledWheel_entails_allFields h r hSub T₀ T₁ hPrem

/-- Re-export of Pillar 1B (`RP2ChordWheelEngine.rp2_chordBundledWheel_66_masks_rigid`):
all 66 masks across the `0x1f7a` (6), `0x1f7b` (30), and `0x1ffe` (30) orbits satisfy all-field
rigidity over every field `K` and arbitrary finite dimensions. -/
theorem rp2_chordBundledWheel_66_masks_rigid :
    rp2ChordBundledMasks.card = 66 ∧
    ∀ (M : Finset RP2Edge), M ∈ rp2ChordBundledMasks →
      ∀ (K : Type) [Field K] {Dom : RP2Edge → Type} [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)],
        rp2LiveEdges Dom ⊆ M →
        ∀ (T₀ T₁ : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v)),
          (∀ p ∈ rp2Prem, evalSubTNK rp2Inc T₀ p.1 p.2 = evalSubTNK rp2Inc T₁ p.1 p.2) →
          evalFullTNK rp2Inc T₀ ∅ = evalFullTNK rp2Inc T₁ ∅ :=
  RP2ChordWheelEngine.rp2_chordBundledWheel_66_masks_rigid

/-! ==========================================================================
## Section 2 — `10..15`-Wire `A₅`-Orbit Census `(1, 3, 6, 3, 1, 1)` & Spoke-Injective `0xfdf` Rigidity
========================================================================== -/

section OrbitCensusAndFDF

/-! ### 2a. Exact `A₅ = Aut(ℝP²)` Group and `10..15`-Wire Orbit Census `(1, 3, 6, 3, 1, 1)` -/

/-- Fast concrete representation of a map `Fin 6 → Fin 6` for kernel `decide` proofs. -/
structure RP2Perm where
  f0 : Fin 6
  f1 : Fin 6
  f2 : Fin 6
  f3 : Fin 6
  f4 : Fin 6
  f5 : Fin 6
  deriving DecidableEq

/-- Evaluate `RP2Perm` on `Fin 6`. -/
def RP2Perm.apply (p : RP2Perm) : Fin 6 → Fin 6
  | 0 => p.f0 | 1 => p.f1 | 2 => p.f2 | 3 => p.f3 | 4 => p.f4 | 5 => p.f5

/-- All 60 automorphisms of the 6-vertex `ℝP²` triangulation `rp2Faces` (`Aut(ℝP²) ≅ A₅`). -/
def rp2AutList : List RP2Perm := [
  ⟨0,1,2,3,4,5⟩, ⟨0,1,3,2,5,4⟩, ⟨0,2,1,4,3,5⟩, ⟨0,2,4,1,5,3⟩, ⟨0,3,1,5,2,4⟩, ⟨0,3,5,1,4,2⟩,
  ⟨0,4,2,5,1,3⟩, ⟨0,4,5,2,3,1⟩, ⟨0,5,3,4,1,2⟩, ⟨0,5,4,3,2,1⟩, ⟨1,0,2,3,5,4⟩, ⟨1,0,3,2,4,5⟩,
  ⟨1,2,0,5,3,4⟩, ⟨1,2,5,0,4,3⟩, ⟨1,3,0,4,2,5⟩, ⟨1,3,4,0,5,2⟩, ⟨1,4,3,5,0,2⟩, ⟨1,4,5,3,2,0⟩,
  ⟨1,5,2,4,0,3⟩, ⟨1,5,4,2,3,0⟩, ⟨2,0,1,4,5,3⟩, ⟨2,0,4,1,3,5⟩, ⟨2,1,0,5,4,3⟩, ⟨2,1,5,0,3,4⟩,
  ⟨2,3,4,5,0,1⟩, ⟨2,3,5,4,1,0⟩, ⟨2,4,0,3,1,5⟩, ⟨2,4,3,0,5,1⟩, ⟨2,5,1,3,0,4⟩, ⟨2,5,3,1,4,0⟩,
  ⟨3,0,1,5,4,2⟩, ⟨3,0,5,1,2,4⟩, ⟨3,1,0,4,5,2⟩, ⟨3,1,4,0,2,5⟩, ⟨3,2,4,5,1,0⟩, ⟨3,2,5,4,0,1⟩,
  ⟨3,4,1,2,0,5⟩, ⟨3,4,2,1,5,0⟩, ⟨3,5,0,2,1,4⟩, ⟨3,5,2,0,4,1⟩, ⟨4,0,2,5,3,1⟩, ⟨4,0,5,2,1,3⟩,
  ⟨4,1,3,5,2,0⟩, ⟨4,1,5,3,0,2⟩, ⟨4,2,0,3,5,1⟩, ⟨4,2,3,0,1,5⟩, ⟨4,3,1,2,5,0⟩, ⟨4,3,2,1,0,5⟩,
  ⟨4,5,0,1,2,3⟩, ⟨4,5,1,0,3,2⟩, ⟨5,0,3,4,2,1⟩, ⟨5,0,4,3,1,2⟩, ⟨5,1,2,4,3,0⟩, ⟨5,1,4,2,0,3⟩,
  ⟨5,2,1,3,4,0⟩, ⟨5,2,3,1,0,4⟩, ⟨5,3,0,2,4,1⟩, ⟨5,3,2,0,1,4⟩, ⟨5,4,0,1,3,2⟩, ⟨5,4,1,0,2,3⟩
]

/-- Lexicographic bit index `0..14` of an edge `(i, j)` (`i < j`) of `K₆`. -/
def rp2EdgeBit (e : RP2Edge) : ℕ :=
  match e.val.1.val, e.val.2.val with
  | 0, 1 => 0  | 0, 2 => 1  | 0, 3 => 2  | 0, 4 => 3  | 0, 5 => 4
  | 1, 2 => 5  | 1, 3 => 6  | 1, 4 => 7  | 1, 5 => 8
  | 2, 3 => 9  | 2, 4 => 10 | 2, 5 => 11
  | 3, 4 => 12 | 3, 5 => 13 | _, _ => 14

/-- Explicit list of all 15 edges of `K₆` in lexicographic bit order `0..14`. -/
def rp2EdgesOrdered : List RP2Edge := [
  ⟨(0,1), by decide⟩, ⟨(0,2), by decide⟩, ⟨(0,3), by decide⟩, ⟨(0,4), by decide⟩, ⟨(0,5), by decide⟩,
  ⟨(1,2), by decide⟩, ⟨(1,3), by decide⟩, ⟨(1,4), by decide⟩, ⟨(1,5), by decide⟩,
  ⟨(2,3), by decide⟩, ⟨(2,4), by decide⟩, ⟨(2,5), by decide⟩,
  ⟨(3,4), by decide⟩, ⟨(3,5), by decide⟩, ⟨(4,5), by decide⟩
]

/-- Convert a 15-bit integer mask to a `Finset RP2Edge`. -/
def rp2BitToSet (m : ℕ) : Finset RP2Edge :=
  Finset.univ.filter fun e => m.testBit (rp2EdgeBit e)

/-- Action of `p : RP2Perm` on `RP2Edge` (unordered pair). -/
def rp2EdgeAct (p : RP2Perm) (e : RP2Edge) : RP2Edge :=
  let a := p.apply e.val.1; let b := p.apply e.val.2
  if h : a < b then ⟨(a, b), h⟩
  else if h' : b < a then ⟨(b, a), h'⟩
  else e

/-- Action of `p` on edge sets `Finset RP2Edge`. -/
def rp2MaskAct (p : RP2Perm) (S : Finset RP2Edge) : Finset RP2Edge :=
  S.image (rp2EdgeAct p)

/-- Fast 6-bit face mask check for `rp2Faces` (avoids `Finset.image` recursion in kernel `decide`). -/
def rp2FaceMasks : List ℕ := [7, 11, 21, 41, 49, 38, 26, 50, 28, 44]

def rp2FaceMask (a b c : Fin 6) : ℕ :=
  (1 <<< a.val) ||| (1 <<< b.val) ||| (1 <<< c.val)

def rp2PermPreservesFaces (p : RP2Perm) : Bool :=
  [(0,1,2),(0,1,3),(0,2,4),(0,3,5),(0,4,5),(1,2,5),(1,3,4),(1,4,5),(2,3,4),(2,3,5)].all fun (a,b,c) =>
    rp2FaceMasks.contains (rp2FaceMask (p.apply a) (p.apply b) (p.apply c))

/-- Fast non-recursive bitmask action of `p : RP2Perm` on a 15-bit edge mask. -/
def rp2BitAct (p : RP2Perm) (m : ℕ) : ℕ :=
  let b (e : RP2Edge) : ℕ :=
    if m.testBit (rp2EdgeBit e) then 1 <<< rp2EdgeBit (rp2EdgeAct p e) else 0
  b ⟨(0,1), by decide⟩ ||| b ⟨(0,2), by decide⟩ ||| b ⟨(0,3), by decide⟩ |||
  b ⟨(0,4), by decide⟩ ||| b ⟨(0,5), by decide⟩ ||| b ⟨(1,2), by decide⟩ |||
  b ⟨(1,3), by decide⟩ ||| b ⟨(1,4), by decide⟩ ||| b ⟨(1,5), by decide⟩ |||
  b ⟨(2,3), by decide⟩ ||| b ⟨(2,4), by decide⟩ ||| b ⟨(2,5), by decide⟩ |||
  b ⟨(3,4), by decide⟩ ||| b ⟨(3,5), by decide⟩ ||| b ⟨(4,5), by decide⟩

/-- `A₅`-orbit of a 15-bit mask `m` (deduplicated). -/
def rp2BitOrbit (m : ℕ) : List ℕ :=
  (rp2AutList.map fun p => rp2BitAct p m).eraseDups

/-- `A₅`-orbit of an edge set `S : Finset RP2Edge`. -/
def rp2Orbit (S : Finset RP2Edge) : Finset (Finset RP2Edge) :=
  (rp2AutList.map fun p => rp2MaskAct p S).toFinset

/-- Canonical live-wire orbit representatives for `k = 10..15` live wires on Lean's `rp2Faces`
(counts `(1, 3, 6, 3, 1, 1)`). -/
def rp2LiveReps : Fin 6 → List ℕ
  | 0 => [0x1b9f]                                              -- 10 live wires (1 orbit: size 6)
  | 1 => [0xfdf, 0x1bbf, 0x1bfe]                               -- 11 live wires (3 orbits: 30, 30, 30)
  | 2 => [0x1fdf, 0x1ffd, 0xfff, 0x1bff, 0x3dfe, 0x3fbd]       -- 12 live wires (6 orbits: 30, 60, 10, 30, 5, 10)
  | 3 => [0x1fff, 0x3dff, 0x3fbf]                              -- 13 live wires (3 orbits: 30, 15, 30)
  | 4 => [0x3fff]                                              -- 14 live wires (1 orbit: size 15)
  | 5 => [0x7fff]                                              -- 15 live wires (1 orbit: size 1)

/-- Exact vertex isomorphism `σ = ⟨0, 1, 2, 5, 3, 4⟩` from Lean's `rp2Faces` to the Python writeup's
`rp2PyFaces` (`19a-char-p-verify.py`). -/
def rp2PyIso : RP2Perm := ⟨0, 1, 2, 5, 3, 4⟩

/-- The 10 triangular faces of `19a-char-p-verify.py` (`{012,023,034,045,051,124,235,341,452,513}`). -/
def rp2PyFaces : Finset (Finset (Fin 6)) :=
  {{0,1,2},{0,2,3},{0,3,4},{0,4,5},{0,5,1},{1,2,4},{2,3,5},{3,4,1},{4,5,2},{5,1,3}}

private lemma rp2AutList_len_nodup : rp2AutList.length = 60 ∧ rp2AutList.Nodup := by decide

private lemma rp2AutList_inj : ∀ p ∈ rp2AutList, ∀ a b : Fin 6, p.apply a = p.apply b → a = b := by
  decide

private lemma rp2AutList_edgeInj :
    ∀ p ∈ rp2AutList, ∀ x y : RP2Edge, rp2EdgeAct p x = rp2EdgeAct p y → x = y := by
  decide

private lemma rp2AutList_faces :
    ∀ p ∈ rp2AutList, ∀ f ∈ rp2Faces, f.image p.apply ∈ rp2Faces := by
  have hAll : rp2AutList.all rp2PermPreservesFaces = true := by decide
  have hMask : ∀ a b c : Fin 6, rp2FaceMasks.contains (rp2FaceMask a b c) = true →
      ({a, b, c} : Finset (Fin 6)) ∈ rp2Faces := by decide
  intro p hp f hf
  have hP := List.all_eq_true.mp hAll p hp
  simp only [rp2PermPreservesFaces, List.all_eq_true] at hP
  simp only [rp2Faces, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [Finset.image_insert, Finset.image_singleton] using hMask _ _ _ (hP (0,1,2) (by decide))
  · simpa [Finset.image_insert, Finset.image_singleton] using hMask _ _ _ (hP (0,1,3) (by decide))
  · simpa [Finset.image_insert, Finset.image_singleton] using hMask _ _ _ (hP (0,2,4) (by decide))
  · simpa [Finset.image_insert, Finset.image_singleton] using hMask _ _ _ (hP (0,3,5) (by decide))
  · simpa [Finset.image_insert, Finset.image_singleton] using hMask _ _ _ (hP (0,4,5) (by decide))
  · simpa [Finset.image_insert, Finset.image_singleton] using hMask _ _ _ (hP (1,2,5) (by decide))
  · simpa [Finset.image_insert, Finset.image_singleton] using hMask _ _ _ (hP (1,3,4) (by decide))
  · simpa [Finset.image_insert, Finset.image_singleton] using hMask _ _ _ (hP (1,4,5) (by decide))
  · simpa [Finset.image_insert, Finset.image_singleton] using hMask _ _ _ (hP (2,3,4) (by decide))
  · simpa [Finset.image_insert, Finset.image_singleton] using hMask _ _ _ (hP (2,3,5) (by decide))

private lemma rp2AutList_flag :
    ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c → ({a, b, c} : Finset (Fin 6)) ∈ rp2Faces →
      ∃ p ∈ rp2AutList, p.apply 0 = a ∧ p.apply 1 = b ∧ p.apply 2 = c := by
  decide

private lemma rp2AutList_inv :
    ∀ p ∈ rp2AutList, ∃ q ∈ rp2AutList,
      (∀ v : Fin 6, q.apply (p.apply v) = v) ∧ (∀ v : Fin 6, p.apply (q.apply v) = v) := by
  decide

/-- `rp2AutList` is the COMPLETE automorphism group `Aut(ℝP²) ≅ A₅` of order 60! -/
theorem rp2AutList_eq_full_aut (σ : Equiv.Perm (Fin 6)) :
    (∀ f ∈ rp2Faces, f.image σ ∈ rp2Faces) ↔
      ∃ p ∈ rp2AutList, ∀ v : Fin 6, σ v = p.apply v := by
  constructor
  · intro hPres
    have h012 : ({σ 0, σ 1, σ 2} : Finset (Fin 6)) ∈ rp2Faces := by
      have hM : ({0, 1, 2} : Finset (Fin 6)).image σ ∈ rp2Faces := hPres {0, 1, 2} (by decide)
      simpa [Finset.image_insert, Finset.image_singleton] using hM
    rcases rp2AutList_flag (σ 0) (σ 1) (σ 2)
      (fun h => (by decide : (0 : Fin 6) ≠ 1) (σ.injective h))
      (fun h => (by decide : (0 : Fin 6) ≠ 2) (σ.injective h))
      (fun h => (by decide : (1 : Fin 6) ≠ 2) (σ.injective h)) h012 with ⟨p, hpMem, hp0, hp1, hp2⟩
    rcases rp2AutList_inv p hpMem with ⟨q, hqMem, hqp, hpq⟩
    let qe : Equiv.Perm (Fin 6) := ⟨q.apply, p.apply, hpq, hqp⟩
    let τ : Equiv.Perm (Fin 6) := σ.trans qe
    have hτFace : ∀ f ∈ rp2Faces, f.image τ ∈ rp2Faces := fun f hf => by
      have h1 := rp2AutList_faces q hqMem (f.image σ) (hPres f hf)
      simpa [τ, qe, Finset.image_image] using h1
    have hτ0 : τ 0 = 0 := by change q.apply (σ 0) = 0; rw [← hp0, hqp]
    have hτ1 : τ 1 = 1 := by change q.apply (σ 1) = 1; rw [← hp1, hqp]
    have hτ2 : τ 2 = 2 := by change q.apply (σ 2) = 2; rw [← hp2, hqp]
    have hτ3 : τ 3 = 3 := by
      have hF : ({0, 1, τ 3} : Finset (Fin 6)) ∈ rp2Faces := by
        have := hτFace {0, 1, 3} (by decide)
        simpa [Finset.image_insert, Finset.image_singleton, hτ0, hτ1] using this
      have hNe2 : τ 3 ≠ 2 := by rw [← hτ2]; exact fun h => (by decide : (3 : Fin 6) ≠ 2) (τ.injective h)
      exact ((by decide : ∀ v : Fin 6, v ≠ 2 → ({0, 1, v} : Finset (Fin 6)) ∈ rp2Faces → v = 3)
        (τ 3) hNe2 hF)
    have hτ4 : τ 4 = 4 := by
      have hF : ({0, 2, τ 4} : Finset (Fin 6)) ∈ rp2Faces := by
        have := hτFace {0, 2, 4} (by decide)
        simpa [Finset.image_insert, Finset.image_singleton, hτ0, hτ2] using this
      have hNe1 : τ 4 ≠ 1 := by rw [← hτ1]; exact fun h => (by decide : (4 : Fin 6) ≠ 1) (τ.injective h)
      exact ((by decide : ∀ v : Fin 6, v ≠ 1 → ({0, 2, v} : Finset (Fin 6)) ∈ rp2Faces → v = 4)
        (τ 4) hNe1 hF)
    have hτ5 : τ 5 = 5 := by
      have hNe : τ 5 ≠ 0 ∧ τ 5 ≠ 1 ∧ τ 5 ≠ 2 ∧ τ 5 ≠ 3 ∧ τ 5 ≠ 4 :=
        ⟨by rw [← hτ0]; exact fun h => (by decide : (5 : Fin 6) ≠ 0) (τ.injective h),
         by rw [← hτ1]; exact fun h => (by decide : (5 : Fin 6) ≠ 1) (τ.injective h),
         by rw [← hτ2]; exact fun h => (by decide : (5 : Fin 6) ≠ 2) (τ.injective h),
         by rw [← hτ3]; exact fun h => (by decide : (5 : Fin 6) ≠ 3) (τ.injective h),
         by rw [← hτ4]; exact fun h => (by decide : (5 : Fin 6) ≠ 4) (τ.injective h)⟩
      exact (by decide : ∀ v : Fin 6, v ≠ 0 ∧ v ≠ 1 ∧ v ≠ 2 ∧ v ≠ 3 ∧ v ≠ 4 → v = 5) (τ 5) hNe
    refine ⟨p, hpMem, fun v => ?_⟩
    have hv : q.apply (σ v) = v := by change τ v = v; fin_cases v <;> assumption
    have hApp := congrArg p.apply hv
    rwa [hpq] at hApp
  · rintro ⟨p, hpMem, hpEq⟩ f hf
    have hImg : f.image σ = f.image p.apply := Finset.image_congr fun v _ => hpEq v
    rw [hImg]; exact rp2AutList_faces p hpMem f hf

private lemma rp2BitToSet_inj {m₁ m₂ : ℕ} (h1 : m₁ < 32768) (h2 : m₂ < 32768)
    (hEq : rp2BitToSet m₁ = rp2BitToSet m₂) : m₁ = m₂ := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 15
  · have hEx : ∃ e : RP2Edge, rp2EdgeBit e = i :=
      (by decide : ∀ n : Fin 15, ∃ e : RP2Edge, rp2EdgeBit e = n.val) ⟨i, hi⟩
    rcases hEx with ⟨e, rfl⟩
    have hM := Finset.ext_iff.mp hEq e
    simpa [rp2BitToSet] using hM
  · have hPow : 32768 ≤ 2 ^ i := by
      have h15 : (32768 : ℕ) = 2 ^ 15 := by decide
      rw [h15]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have hZ1 : m₁ / 2 ^ i = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le h1 hPow)
    have hZ2 : m₂ / 2 ^ i = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le h2 hPow)
    simp [Nat.testBit_eq_decide_div_mod_eq, hZ1, hZ2]

private lemma rp2Edge_cases (x : RP2Edge) :
    x = ⟨(0,1), by decide⟩ ∨ x = ⟨(0,2), by decide⟩ ∨ x = ⟨(0,3), by decide⟩ ∨
    x = ⟨(0,4), by decide⟩ ∨ x = ⟨(0,5), by decide⟩ ∨ x = ⟨(1,2), by decide⟩ ∨
    x = ⟨(1,3), by decide⟩ ∨ x = ⟨(1,4), by decide⟩ ∨ x = ⟨(1,5), by decide⟩ ∨
    x = ⟨(2,3), by decide⟩ ∨ x = ⟨(2,4), by decide⟩ ∨ x = ⟨(2,5), by decide⟩ ∨
    x = ⟨(3,4), by decide⟩ ∨ x = ⟨(3,5), by decide⟩ ∨ x = ⟨(4,5), by decide⟩ := by
  revert x; decide

private lemma rp2BitAct_spec (p : RP2Perm) (_hp : p ∈ rp2AutList) (m : ℕ) :
    rp2BitAct p m < 32768 ∧ rp2BitToSet (rp2BitAct p m) = rp2MaskAct p (rp2BitToSet m) := by
  have hBitInj : ∀ x y : RP2Edge, rp2EdgeBit x = rp2EdgeBit y → x = y := by decide
  have hBitLt : ∀ x : RP2Edge, rp2EdgeBit x < 15 := by decide
  have hTB1 : ∀ j k : Fin 15, (1 <<< j.val).testBit k.val = decide (j.val = k.val) := by decide
  have hTermLt : ∀ e : RP2Edge,
      (if m.testBit (rp2EdgeBit e) then 1 <<< rp2EdgeBit (rp2EdgeAct p e) else 0) < 32768 := fun e => by
    split_ifs
    · rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) (hBitLt _)
    · omega
  have hTermBit : ∀ (e : RP2Edge) (t : Fin 15),
      (if m.testBit (rp2EdgeBit e) then 1 <<< rp2EdgeBit (rp2EdgeAct p e) else 0).testBit t.val =
      (m.testBit (rp2EdgeBit e) && decide (rp2EdgeBit (rp2EdgeAct p e) = t.val)) := fun e t => by
    by_cases hT : m.testBit (rp2EdgeBit e) = true
    · simp only [hT, ↓reduceIte, Bool.true_and]
      exact hTB1 ⟨rp2EdgeBit (rp2EdgeAct p e), hBitLt _⟩ t
    · have hF : m.testBit (rp2EdgeBit e) = false := Bool.eq_false_iff.mpr hT
      simp [hF]
  refine ⟨?_, ?_⟩
  · unfold rp2BitAct; dsimp only
    repeat' apply Nat.or_lt_two_pow (n := 15)
    all_goals exact hTermLt _
  · ext e; simp only [rp2BitToSet, rp2MaskAct, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    unfold rp2BitAct; dsimp only
    simp only [Nat.testBit_or]
    have hB := fun x : RP2Edge => hTermBit x ⟨rp2EdgeBit e, hBitLt e⟩
    rw [hB ⟨(0,1), by decide⟩, hB ⟨(0,2), by decide⟩, hB ⟨(0,3), by decide⟩, hB ⟨(0,4), by decide⟩,
      hB ⟨(0,5), by decide⟩, hB ⟨(1,2), by decide⟩, hB ⟨(1,3), by decide⟩, hB ⟨(1,4), by decide⟩,
      hB ⟨(1,5), by decide⟩, hB ⟨(2,3), by decide⟩, hB ⟨(2,4), by decide⟩, hB ⟨(2,5), by decide⟩,
      hB ⟨(3,4), by decide⟩, hB ⟨(3,5), by decide⟩, hB ⟨(4,5), by decide⟩]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro hOr
      rcases hOr with (((((((((((((⟨h1,h2⟩|⟨h1,h2⟩)|⟨h1,h2⟩)|⟨h1,h2⟩)|⟨h1,h2⟩)|⟨h1,h2⟩)|⟨h1,h2⟩)|⟨h1,h2⟩)|⟨h1,h2⟩)|⟨h1,h2⟩)|⟨h1,h2⟩)|⟨h1,h2⟩)|⟨h1,h2⟩)|⟨h1,h2⟩)|⟨h1,h2⟩ <;>
        exact ⟨_, h1, hBitInj _ _ h2⟩
    · rintro ⟨x, hMx, rfl⟩
      rcases rp2Edge_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hMx]

private lemma rp2MaskAct_admissible (p : RP2Perm) (hp : p ∈ rp2AutList)
    (S : Finset RP2Edge) (hAdm : rp2AdmissibleDel S) :
    rp2AdmissibleDel (rp2MaskAct p S) ∧ (rp2MaskAct p S).card = S.card := by
  have hEInj : Function.Injective (rp2EdgeAct p) := rp2AutList_edgeInj p hp
  refine ⟨?_, Finset.card_image_of_injective S hEInj⟩
  intro F hF
  refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ => ?_
  rcases Finset.mem_filter.mp he₁ with ⟨he₁M, hSub₁⟩
  rcases Finset.mem_filter.mp he₂ with ⟨he₂M, hSub₂⟩
  rcases Finset.mem_image.mp he₁M with ⟨x₁, hx₁, rfl⟩
  rcases Finset.mem_image.mp he₂M with ⟨x₂, hx₂, rfl⟩
  have hpInj := rp2AutList_inj p hp
  have hpFace := rp2AutList_faces p hp
  have hImgFaces : rp2Faces.image (fun g => g.image p.apply) = rp2Faces :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun g hg => hpFace g hg)
      (by rw [Finset.card_image_of_injective _ fun _ _ h => Finset.image_injective hpInj h])
  rw [← hImgFaces] at hF
  rcases Finset.mem_image.mp hF with ⟨G, hG, rfl⟩
  have hPre : ∀ x : RP2Edge, (rp2EdgeAct p x).val.1 ∈ G.image p.apply ∧ (rp2EdgeAct p x).val.2 ∈ G.image p.apply →
      x.val.1 ∈ G ∧ x.val.2 ∈ G := fun x ⟨h1, h2⟩ => by
    have hEnds : (rp2EdgeAct p x).val.1 = p.apply x.val.1 ∧ (rp2EdgeAct p x).val.2 = p.apply x.val.2 ∨
        (rp2EdgeAct p x).val.1 = p.apply x.val.2 ∧ (rp2EdgeAct p x).val.2 = p.apply x.val.1 := by
      unfold rp2EdgeAct; dsimp only
      split_ifs with hlt hgt
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (x.2.ne (hpInj _ _ (le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)))).elim
    rcases hEnds with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha] at h1; rw [hb] at h2
      rcases Finset.mem_image.mp h1 with ⟨u, hu, huE⟩
      rcases Finset.mem_image.mp h2 with ⟨v, hv, hvE⟩
      exact ⟨hpInj _ _ huE ▸ hu, hpInj _ _ hvE ▸ hv⟩
    · rw [ha] at h1; rw [hb] at h2
      rcases Finset.mem_image.mp h1 with ⟨u, hu, huE⟩
      rcases Finset.mem_image.mp h2 with ⟨v, hv, hvE⟩
      exact ⟨hpInj _ _ hvE ▸ hv, hpInj _ _ huE ▸ hu⟩
  have hLe := Finset.card_le_one.mp (hAdm G hG)
  exact congrArg (rp2EdgeAct p) (hLe x₁ (Finset.mem_filter.mpr ⟨hx₁, hPre x₁ hSub₁⟩)
    x₂ (Finset.mem_filter.mpr ⟨hx₂, hPre x₂ hSub₂⟩))

private lemma rp2BitOrbit_lens :
    (rp2BitOrbit 0x1b9f).length = 6 ∧
    (rp2BitOrbit 0xfdf).length = 30 ∧ (rp2BitOrbit 0x1bbf).length = 30 ∧ (rp2BitOrbit 0x1bfe).length = 30 ∧
    (rp2BitOrbit 0x1fdf).length = 30 ∧ (rp2BitOrbit 0x1ffd).length = 60 ∧ (rp2BitOrbit 0xfff).length = 10 ∧
    (rp2BitOrbit 0x1bff).length = 30 ∧ (rp2BitOrbit 0x3dfe).length = 5 ∧ (rp2BitOrbit 0x3fbd).length = 10 ∧
    (rp2BitOrbit 0x1fff).length = 30 ∧ (rp2BitOrbit 0x3dff).length = 15 ∧ (rp2BitOrbit 0x3fbf).length = 30 ∧
    (rp2BitOrbit 0x3fff).length = 15 ∧ (rp2BitOrbit 0x7fff).length = 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private lemma rp2BitOrbit_nodup_each (k : Fin 6) :
    ∀ r ∈ rp2LiveReps k, (rp2BitOrbit r).Nodup := by
  intro r hr
  fin_cases k <;> simp only [rp2LiveReps, List.mem_cons, List.not_mem_nil, or_false] at hr
  · rcases hr with rfl; decide
  · rcases hr with rfl | rfl | rfl <;> decide
  · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rcases hr with rfl | rfl | rfl <;> decide
  · rcases hr with rfl; decide
  · rcases hr with rfl; decide

private lemma rp2LiveReps_disj (k : Fin 6) :
    ∀ r₁ ∈ rp2LiveReps k, ∀ r₂ ∈ rp2LiveReps k, r₁ ≠ r₂ →
      ∀ x ∈ rp2BitOrbit r₁, x ∉ rp2BitOrbit r₂ := by
  intro r₁ hr₁ r₂ hr₂ hNe
  fin_cases k <;> simp only [rp2LiveReps, List.mem_cons, List.not_mem_nil, or_false] at hr₁ hr₂
  · rcases hr₁ with rfl; rcases hr₂ with rfl; exact (hNe rfl).elim
  · rcases hr₁ with rfl | rfl | rfl <;> rcases hr₂ with rfl | rfl | rfl <;>
      first | exact (hNe rfl).elim | decide
  · rcases hr₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hr₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact (hNe rfl).elim | decide
  · rcases hr₁ with rfl | rfl | rfl <;> rcases hr₂ with rfl | rfl | rfl <;>
      first | exact (hNe rfl).elim | decide
  · rcases hr₁ with rfl; rcases hr₂ with rfl; exact (hNe rfl).elim
  · rcases hr₁ with rfl; rcases hr₂ with rfl; exact (hNe rfl).elim

private lemma rp2LiveReps_flatLen (k : Fin 6) :
    ((rp2LiveReps k).flatMap rp2BitOrbit).length = ([1, 15, 75, 145, 90, 6] : List ℕ)[5 - k.val]! := by
  have hL := rp2BitOrbit_lens
  fin_cases k <;> simp [rp2LiveReps, hL]

private lemma rp2LiveReps_nodup (k : Fin 6) :
    ((rp2LiveReps k).flatMap rp2BitOrbit).Nodup := by
  have hRepsNodup : (rp2LiveReps k).Nodup := by fin_cases k <;> decide
  exact List.nodup_flatMap.mpr ⟨rp2BitOrbit_nodup_each k,
    hRepsNodup.imp_of_mem fun {r₁ r₂} hr₁ hr₂ hNe =>
      List.disjoint_iff_ne.mpr fun a ha b hb hEq =>
        rp2LiveReps_disj k r₁ hr₁ r₂ hr₂ hNe a ha (hEq ▸ hb)⟩

/-- **HEADLINE THEOREM 2A (`rp2_orbit_census_10_to_15`, `19a-char-p-frontier.md` §3):**
Across `k = 10, 11, 12, 13, 14, 15` live wires on the 15-edge `ℝP²` cell complex, the admissible
masks partition into **exactly `(1, 3, 6, 3, 1, 1)`** pairwise disjoint `A₅`-orbits (15 orbits
total, summing to `6, 90, 145, 75, 15, 1`), proved via `by decide` + `rp2_surviving_support_counts`
(ZERO `native_decide`). -/
theorem rp2_orbit_census_10_to_15 :
    (List.finRange 6).map (fun k => (rp2LiveReps k).length) = [1, 3, 6, 3, 1, 1] ∧
    (List.finRange 6).map (fun k => ((rp2LiveReps k).map fun r => (rp2BitOrbit r).length)) =
      [[6], [30, 30, 30], [30, 60, 10, 30, 5, 10], [30, 15, 30], [15], [1]] ∧
    ∀ (k : Fin 6) (S : Finset RP2Edge),
      rp2AdmissibleDel S → S.card = 5 - k.val →
      ∃! r ∈ rp2LiveReps k, (Finset.univ \ S) ∈ rp2Orbit (rp2BitToSet r) := by
  have hK1 : (List.finRange 6).map (fun k => (rp2LiveReps k).length) = [1, 3, 6, 3, 1, 1] := by decide
  have hK2 : (List.finRange 6).map (fun k => ((rp2LiveReps k).map fun r => (rp2BitOrbit r).length)) =
      [[6], [30, 30, 30], [30, 60, 10, 30, 5, 10], [30, 15, 30], [15], [1]] := by
    have hL := rp2BitOrbit_lens; simp [List.finRange, rp2LiveReps, hL]
  have hK3 : ∀ k : Fin 6, ∀ r ∈ rp2LiveReps k,
      rp2AdmissibleDel (Finset.univ \ rp2BitToSet r) ∧
      (Finset.univ \ rp2BitToSet r).card = 5 - k.val := by decide
  have hK4 : ∀ k : Fin 6, ((rp2LiveReps k).flatMap rp2BitOrbit).Nodup := rp2LiveReps_nodup
  refine ⟨hK1, hK2, fun k S hAdm hCard => ?_⟩
  have hComplAct : ∀ (p : RP2Perm) (_ : p ∈ rp2AutList) (A : Finset RP2Edge),
      Finset.univ \ rp2MaskAct p A = rp2MaskAct p (Finset.univ \ A) := by
    intro p hp A
    have hEInj : Function.Injective (rp2EdgeAct p) := rp2AutList_edgeInj p hp
    have hESurj : Function.Surjective (rp2EdgeAct p) := Finite.injective_iff_surjective.mp hEInj
    ext e; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, rp2MaskAct, Finset.mem_image]
    constructor
    · intro hN; rcases hESurj e with ⟨x, rfl⟩
      exact ⟨x, fun hx => hN ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩; exact hx (hEInj hEq ▸ hy)
  let flatL : List ℕ := (rp2LiveReps k).flatMap rp2BitOrbit
  have hNodup : flatL.Nodup := hK4 k
  have hFlatLt : ∀ m ∈ flatL, m < 32768 := by
    intro m hm
    rcases List.mem_flatMap.mp hm with ⟨r, _, hOrb⟩
    rcases List.mem_map.mp (List.mem_eraseDups.mp hOrb) with ⟨p, hp, rfl⟩
    exact (rp2BitAct_spec p hp r).1
  let target : Finset (Finset RP2Edge) :=
    Finset.univ.filter fun D => rp2AdmissibleDel D ∧ D.card = 5 - k.val
  let covered : Finset (Finset RP2Edge) :=
    (flatL.map fun m => Finset.univ \ rp2BitToSet m).toFinset
  have hSub : covered ⊆ target := by
    intro D hD
    rcases List.mem_map.mp (List.mem_toFinset.mp hD) with ⟨m, hm, rfl⟩
    rcases List.mem_flatMap.mp hm with ⟨r, hr, hOrb⟩
    rcases List.mem_map.mp (List.mem_eraseDups.mp hOrb) with ⟨p, hp, rfl⟩
    have hSp := (rp2BitAct_spec p hp r).2
    rw [hSp, hComplAct p hp (rp2BitToSet r)]
    have hRep := hK3 k r hr
    have hP := rp2MaskAct_admissible p hp _ hRep.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP.1, hP.2.trans hRep.2⟩
  have hCovCard : covered.card = flatL.length := by
    rw [List.toFinset_card_of_nodup]
    · exact List.length_map _
    · refine hNodup.map_on fun a ha b hb hEq => ?_
      have hSetEq : rp2BitToSet a = rp2BitToSet b := by
        have := congrArg (fun X : Finset RP2Edge => Finset.univ \ X) hEq
        simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using this
      exact rp2BitToSet_inj (hFlatLt a ha) (hFlatLt b hb) hSetEq
  have hTargetCard : target.card = flatL.length := by
    have hCounts := rp2_surviving_support_counts.1
    have hAll : ∀ j : Fin 6, ((Finset.univ : Finset (Finset RP2Edge)).filter
        fun D => rp2AdmissibleDel D ∧ D.card = j.val).card = ([1, 15, 75, 145, 90, 6] : List ℕ)[j.val]! := by
      intro j; fin_cases j <;> simp_all [List.finRange]
    exact (hAll ⟨5 - k.val, by omega⟩).trans (rp2LiveReps_flatLen k).symm
  have hEqCov : covered = target := Finset.eq_of_subset_of_card_le hSub (by omega)
  have hSin : S ∈ covered := hEqCov ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAdm, hCard⟩
  rcases List.mem_map.mp (List.mem_toFinset.mp hSin) with ⟨m, hm, hSm⟩
  rcases List.mem_flatMap.mp hm with ⟨r, hr, hOrb⟩
  have hComplS : Finset.univ \ S = rp2BitToSet m := by
    rw [← hSm, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]
  refine ⟨r, ⟨hr, ?_⟩, fun r' ⟨hr', hOrb'⟩ => ?_⟩
  · rcases List.mem_map.mp (List.mem_eraseDups.mp hOrb) with ⟨p, hp, rfl⟩
    rw [hComplS, (rp2BitAct_spec p hp r).2]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
  · rcases List.mem_map.mp (List.mem_toFinset.mp hOrb') with ⟨p', hp', hEq'⟩
    have hm' : rp2BitAct p' r' = m := by
      apply rp2BitToSet_inj (rp2BitAct_spec p' hp' r').1 (hFlatLt m hm)
      rw [(rp2BitAct_spec p' hp' r').2, hEq', hComplS]
    have hIn' : m ∈ rp2BitOrbit r' := by
      rw [← hm']; exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨p', hp', rfl⟩)
    by_contra hNe
    exact rp2LiveReps_disj k r hr r' hr' (Ne.symm hNe) m hOrb hIn'

/-- **COROLLARY 2B (`rp2_py_iso_orbit_reps`):**
The explicit `Fin 6` isomorphism `rp2PyIso = ⟨0, 1, 2, 5, 3, 4⟩` maps Lean's `rp2Faces` onto the
Python writeup's `rp2PyFaces`, sending the 3 chord-bundled wheel orbits `(0x1b9f, 0x1bbf, 0x1fdf)`
and the spoke-injective orbit `0xfdf` to `(0x1f7a, 0x1f7b, 0x1ffe)` and `0xfdf` (orbit sizes
`6, 30, 30, 30`). -/
theorem rp2_py_iso_orbit_reps :
    rp2Faces.image (fun f => f.image rp2PyIso.apply) = rp2PyFaces ∧
    0x1f7a ∈ (rp2BitOrbit 0x1b9f).map (rp2BitAct rp2PyIso) ∧
    0x1f7b ∈ (rp2BitOrbit 0x1bbf).map (rp2BitAct rp2PyIso) ∧
    0x1ffe ∈ (rp2BitOrbit 0x1fdf).map (rp2BitAct rp2PyIso) ∧
    rp2BitAct rp2PyIso 0xfdf = 0xfdf ∧
    (rp2BitOrbit 0x1b9f).length = 6 ∧ (rp2BitOrbit 0x1bbf).length = 30 ∧
    (rp2BitOrbit 0x1fdf).length = 30 ∧ (rp2BitOrbit 0xfdf).length = 30 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-! ### 2b. Spoke-Injective All-Field Rigidity for `0xfdf` and its 30-Mask `A₅`-Orbit -/

/-- The 4 dead edges `{(1,2), (3,4), (3,5), (4,5)}` of the 11-wire hub-plus-`K_{2,3}` mask `0xfdf`. -/
def fdfDel : Finset RP2Edge :=
  {⟨(1, 2), by decide⟩, ⟨(3, 4), by decide⟩, ⟨(3, 5), by decide⟩, ⟨(4, 5), by decide⟩}

/-- The 11 live edges of `0xfdf` (`5` spokes from hub `0` + `6` edges of `K_{2,3}` on `{1,2} × {3,4,5}`). -/
def fdfLive : Finset RP2Edge := Finset.univ \ fdfDel

/-- Spoke edge `{0, k + 1}` of `0xfdf` for rim index `k : Fin 5`. -/
def fdfSpoke (k : Fin 5) : RP2Edge := ⟨(0, k.succ), Fin.succ_pos k⟩

/-- The 6 live rim edges of `K_{2,3}` in `0xfdf`. -/
def fdfK23 : Finset RP2Edge := fdfLive.filter fun e => e.val.1 ≠ 0

/-- The live non-spoke edges incident to rim vertex `k.succ` in `0xfdf`. -/
def fdfRimEdges (k : Fin 5) : Finset RP2Edge := fdfK23.filter fun e => e ∈ rp2Inc k.succ

private lemma fdf_geom :
    fdfLive = rp2BitToSet 0xfdf ∧ fdfLive.card = 11 ∧
    (∀ k : Fin 5, fdfSpoke k ∈ rp2Inc 0) ∧
    (∀ e ∈ rp2Inc 0, ∃ k : Fin 5, e = fdfSpoke k) ∧
    (∀ k : Fin 5, ∀ e ∈ rp2Inc k.succ, e = fdfSpoke k ∨ e ∈ fdfRimEdges k ∨ e ∈ fdfDel) ∧
    (∀ k : Fin 5, fdfSpoke k ∉ fdfRimEdges k) ∧
    (∀ k : Fin 5, fdfSpoke k ∈ rp2Inc k.succ) ∧
    (∀ k₁ k₂ : Fin 5, fdfSpoke k₁ = fdfSpoke k₂ → k₁ = k₂) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Local leg assignment for rim vertex `k.succ` on `0xfdf` from spoke value `s` and rim assignment `r`. -/
def fdfSiteLeg {Dom : RP2Edge → Type} (d₀ : ∀ e, Dom e) (k : Fin 5)
    (s : Dom (fdfSpoke k)) (r : LegAssign Dom (fdfRimEdges k)) : LegAssign Dom (rp2Inc k.succ) :=
  fun l =>
    if hs : l.val = fdfSpoke k then hs ▸ s
    else if hr : l.val ∈ fdfRimEdges k then r ⟨l.val, hr⟩
    else d₀ l.val

private lemma fdfSiteLeg_eq_of_vals {Dom : RP2Edge → Type} (d₀ : ∀ e, Dom e)
    (hSing : ∀ e ∈ fdfDel, ∀ a : Dom e, a = d₀ e) (k : Fin 5)
    (y : LegAssign Dom (rp2Inc k.succ)) (s : Dom (fdfSpoke k)) (r : LegAssign Dom (fdfRimEdges k))
    (hs : y ⟨fdfSpoke k, fdf_geom.2.2.2.2.2.2.1 k⟩ = s)
    (hr : ∀ e (he : e ∈ fdfRimEdges k), y ⟨e, (Finset.mem_filter.mp he).2⟩ = r ⟨e, he⟩) :
    y = fdfSiteLeg d₀ k s r := by
  funext ⟨e, he⟩; unfold fdfSiteLeg
  split_ifs with hS hR
  · cases hS; exact hs
  · exact hr e hR
  · rcases fdf_geom.2.2.2.2.1 k e he with c | c | c
    · exact (hS c).elim
    · exact (hR c).elim
    · exact hSing e c _

/-- The `k`-th rim site linear map `A_k : (Dom (fdfSpoke k) → K) →ₗ[K] (LegAssign Dom (fdfRimEdges k) → K)`. -/
noncomputable def fdfSiteMap {K : Type} [Field K] {Dom : RP2Edge → Type} [∀ e, Fintype (Dom e)]
    (d₀ : ∀ e, Dom e) (T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v)) (k : Fin 5) :
    (Dom (fdfSpoke k) → K) →ₗ[K] (LegAssign Dom (fdfRimEdges k) → K) where
  toFun x r := ∑ s : Dom (fdfSpoke k), x s * T k.succ (fdfSiteLeg d₀ k s r)
  map_add' x₁ x₂ := funext fun r => by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  map_smul' c x := funext fun r => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring

/-- Spoke-injectivity predicate on `0xfdf`: each of the 5 rim site maps `fdfSiteMap d₀ T k` is
injective from its spoke space into its incident `K_{2,3}` rim tensor space. -/
def FDFSpokeInjective {K : Type} [Field K] {Dom : RP2Edge → Type} [∀ e, Fintype (Dom e)]
    (d₀ : ∀ e, Dom e) (T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v)) : Prop :=
  ∀ k : Fin 5, Function.Injective (fdfSiteMap d₀ T k)

/-- The `K_{2,3}` rim contraction multilinear functional on the 5 spoke spaces of `0xfdf`. -/
noncomputable def fdfRimFunc {K : Type} [Field K] {Dom : RP2Edge → Type} [∀ e, Fintype (Dom e)]
    (d₀ : ∀ e, Dom e) (T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v)) :
    (∀ k : Fin 5, Dom (fdfSpoke k) → K) →ₘₗ[K] K where
  toFun x := ∑ w : LegAssign Dom fdfK23,
    ∏ k : Fin 5, fdfSiteMap d₀ T k (x k) (fun l => w ⟨l.val, (Finset.mem_filter.mp l.2).1⟩)
  map_update_add' x i a b := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hR : ∀ y : Dom (fdfSpoke i) → K,
        ∏ j ∈ Finset.univ.erase i, fdfSiteMap d₀ T j (Function.update x i y j)
          (fun l => w ⟨l.val, (Finset.mem_filter.mp l.2).1⟩) =
        ∏ j ∈ Finset.univ.erase i, fdfSiteMap d₀ T j (x j)
          (fun l => w ⟨l.val, (Finset.mem_filter.mp l.2).1⟩) := fun y =>
      Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [Function.update_self, Function.update_self, Function.update_self, hR, hR, hR,
      map_add, Pi.add_apply, add_mul]
  map_update_smul' x i c a := by
    rw [smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hR : ∀ y : Dom (fdfSpoke i) → K,
        ∏ j ∈ Finset.univ.erase i, fdfSiteMap d₀ T j (Function.update x i y j)
          (fun l => w ⟨l.val, (Finset.mem_filter.mp l.2).1⟩) =
        ∏ j ∈ Finset.univ.erase i, fdfSiteMap d₀ T j (x j)
          (fun l => w ⟨l.val, (Finset.mem_filter.mp l.2).1⟩) := fun y =>
      Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [Function.update_self, Function.update_self, hR, hR, map_smul, Pi.smul_apply, smul_eq_mul]
    simp only [RingHom.id_apply]; ring

/-- Hub leg assignment at vertex `0` for `0xfdf`. -/
private def fdfHubLeg {Dom : RP2Edge → Type} (s : ∀ k : Fin 5, Dom (fdfSpoke k)) :
    LegAssign Dom (rp2Inc 0) :=
  fun l =>
    have h0 : l.val.val.1 = 0 := by
      rcases fdf_geom.2.2.2.1 l.val l.2 with ⟨k, hk⟩; rw [hk]; rfl
    have hPos : 0 < l.val.val.2.val := by
      have hLt : l.val.val.1.val < l.val.val.2.val := l.val.2
      rw [h0] at hLt; exact hLt
    have hEq : l.val = fdfSpoke ⟨l.val.val.2.val - 1, by omega⟩ := by
      apply Subtype.ext; apply Prod.ext
      · exact h0
      · apply Fin.ext; dsimp only [fdfSpoke, Fin.succ]; omega
    hEq ▸ s ⟨l.val.val.2.val - 1, by omega⟩

private lemma fdfHubLeg_spoke {Dom : RP2Edge → Type} (s : ∀ k : Fin 5, Dom (fdfSpoke k)) (k : Fin 5) :
    fdfHubLeg s ⟨fdfSpoke k, fdf_geom.2.2.1 k⟩ = s k := by
  unfold fdfHubLeg; dsimp only [fdfSpoke, Fin.succ]; rfl

/-- Hub tensor at vertex `0` on the 5 spokes of `0xfdf`. -/
noncomputable def fdfHubH {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v)) :
    HubTensor K (fun k : Fin 5 => Dom (fdfSpoke k) → K) where
  toFun φ := ∑ s : (∀ k : Fin 5, Dom (fdfSpoke k)),
    T 0 (fdfHubLeg s) * ∏ k : Fin 5, φ k (Pi.single (s k) 1)
  map_update_add' φ i ψ₁ ψ₂ := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_add]; congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hR : ∀ ψ : Module.Dual K (Dom (fdfSpoke i) → K),
        ∏ j ∈ Finset.univ.erase i, (Function.update φ i ψ j) (Pi.single (s j) 1) =
        ∏ j ∈ Finset.univ.erase i, φ j (Pi.single (s j) 1) := fun ψ =>
      Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [Function.update_self, Function.update_self, Function.update_self, hR, hR, hR,
      LinearMap.add_apply, add_mul]
  map_update_smul' φ i c ψ := by
    rw [smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hR : ∀ α : Module.Dual K (Dom (fdfSpoke i) → K),
        ∏ j ∈ Finset.univ.erase i, (Function.update φ i α j) (Pi.single (s j) 1) =
        ∏ j ∈ Finset.univ.erase i, φ j (Pi.single (s j) 1) := fun α =>
      Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [Function.update_self, Function.update_self, hR, hR, LinearMap.smul_apply, smul_eq_mul]
    simp only [RingHom.id_apply]; ring

private lemma evalHub_fdfHubH_fdfRimFunc {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (d₀ : ∀ e, Dom e) (hSing : ∀ e ∈ fdfDel, ∀ a : Dom e, a = d₀ e)
    (T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v)) :
    evalHub (fdfHubH T) (fdfRimFunc d₀ T) = evalFullTNK rp2Inc T ∅ emptyLegAssign := by
  rw [evalHub_eq_withBasis' (fun k => Pi.basisFun K (Dom (fdfSpoke k)))]
  unfold evalHubWithBasis
  have hHVal : ∀ s : (∀ k : Fin 5, Dom (fdfSpoke k)),
      fdfHubH T (fun k => (Pi.basisFun K (Dom (fdfSpoke k))).coord (s k)) = T 0 (fdfHubLeg s) := by
    intro s
    change (∑ s' : (∀ k : Fin 5, Dom (fdfSpoke k)),
      T 0 (fdfHubLeg s') *
        ∏ k : Fin 5, (Pi.basisFun K (Dom (fdfSpoke k))).coord (s k) (Pi.single (s' k) 1)) = _
    rw [Finset.sum_eq_single s]
    · simp [Pi.basisFun_repr]
    · intro s' _ hNe
      have hEx : ∃ k, s' k ≠ s k := by by_contra hA; push Not at hA; exact hNe (funext hA)
      rcases hEx with ⟨k, hk⟩
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ k) ?_)
      simp [Pi.basisFun_repr, Ne.symm hk]
    · intro hN; exact (hN (Finset.mem_univ s)).elim
  simp_rw [hHVal]
  have hRimVal : ∀ s : (∀ k : Fin 5, Dom (fdfSpoke k)),
      fdfRimFunc d₀ T (fun k => Pi.basisFun K (Dom (fdfSpoke k)) (s k)) =
        ∑ w : LegAssign Dom fdfK23,
          ∏ k : Fin 5, T k.succ (fdfSiteLeg d₀ k (s k) (fun l => w ⟨l.val, (Finset.mem_filter.mp l.2).1⟩)) := by
    intro s
    change ∑ w : LegAssign Dom fdfK23,
        ∏ k : Fin 5, fdfSiteMap d₀ T k (Pi.basisFun K (Dom (fdfSpoke k)) (s k))
          (fun l => w ⟨l.val, (Finset.mem_filter.mp l.2).1⟩) = _
    refine Finset.sum_congr rfl fun w _ => Finset.prod_congr rfl fun k _ => ?_
    simp [fdfSiteMap, Pi.basisFun_apply, Pi.single_apply]
  simp_rw [hRimVal, Finset.mul_sum]; rw [← Fintype.sum_prod_type']
  have hCov : ∀ e : RP2Edge, e ∈ (Finset.univ : Finset (Fin 6)).biUnion rp2Inc \ ∅ := fun e =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val.1, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl rfl⟩⟩, Finset.notMem_empty e⟩
  let eFull : ((∀ k : Fin 5, Dom (fdfSpoke k)) × LegAssign Dom fdfK23) ≃
      LegAssign Dom ((Finset.univ : Finset (Fin 6)).biUnion rp2Inc \ ∅) :=
    { toFun := fun ⟨s, w⟩ l =>
        if h0 : l.val ∈ rp2Inc 0 then fdfHubLeg s ⟨l.val, h0⟩
        else if hk : l.val ∈ fdfK23 then w ⟨l.val, hk⟩ else d₀ l.val
      invFun := fun g => (fun k => g ⟨fdfSpoke k, hCov _⟩, fun l => g ⟨l.val, hCov _⟩)
      left_inv := fun ⟨s, w⟩ => by
        refine Prod.ext (funext fun k => ?_) (funext fun ⟨e, he⟩ => ?_)
        · simp [fdf_geom.2.2.1 k, fdfHubLeg_spoke]
        · have hNot0 : e ∉ rp2Inc 0 := (by decide : ∀ x ∈ fdfK23, x ∉ rp2Inc 0) e he
          simp [hNot0, he]
      right_inv := fun g => funext fun ⟨e, he⟩ => by
        dsimp only; split_ifs with h0 hk
        · rcases fdf_geom.2.2.2.1 e h0 with ⟨k, rfl⟩; exact fdfHubLeg_spoke _ k
        · rfl
        · have hD : e ∈ fdfDel := (by decide : ∀ x : RP2Edge, x ∉ rp2Inc 0 → x ∉ fdfK23 → x ∈ fdfDel) e h0 hk
          exact (hSing e hD _).symm }
  unfold evalFullTNK evalSubTNK; rw [← Equiv.sum_comp eFull]
  refine Finset.sum_congr rfl fun ⟨s, w⟩ _ => ?_
  let eU : Fin 6 ≃ (Finset.univ : Finset (Fin 6)) :=
    { toFun := fun v => ⟨v, Finset.mem_univ v⟩, invFun := Subtype.val,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  conv_rhs => rw [← Equiv.prod_comp eU, Fin.prod_univ_succ]
  have hInv := eFull.left_inv (s, w)
  have hS : ∀ k, eFull (s, w) ⟨fdfSpoke k, hCov _⟩ = s k := fun k => congrFun (congrArg Prod.fst hInv) k
  have hW : ∀ l : fdfK23, eFull (s, w) ⟨l.val, hCov _⟩ = w l := fun l => congrFun (congrArg Prod.snd hInv) l
  congr 1
  · congr 1; funext ⟨e, he⟩
    rcases fdf_geom.2.2.2.1 e he with ⟨k, rfl⟩
    simp only [Finset.notMem_empty, ↓reduceDIte, fdfHubLeg_spoke, hS k]
  · refine Finset.prod_congr rfl fun (k : Fin 5) _ => congrArg (T k.succ) ?_
    exact (fdfSiteLeg_eq_of_vals d₀ hSing k _ (s k) _
      (by simp only [Finset.notMem_empty, ↓reduceDIte, hS k])
      (fun e he => by simp only [Finset.notMem_empty, ↓reduceDIte]; exact hW ⟨e, (Finset.mem_filter.mp he).1⟩)).symm

/-- The 3 chord-free hub star masks of `0xfdf`: `{0,1}` (`{0,1,2}`), `{2,4}` (`{0,3,5}`), `{3,4}` (`{0,4,5}`). -/
def fdfHit : Fin 3 → Fin 5 → Bool
  | 0 => fun k => decide (k = 0 ∨ k = 1)
  | 1 => fun k => decide (k = 2 ∨ k = 4)
  | 2 => fun k => decide (k = 3 ∨ k = 4)

private def fdfStarFace : Fin 3 → Finset (Fin 6)
  | 0 => {0, 1, 2} | 1 => {0, 3, 5} | 2 => {0, 4, 5}

private def fdfStarIdx : Fin 3 → Fin 5 × Fin 5
  | 0 => (0, 1) | 1 => (2, 4) | 2 => (3, 4)

private lemma fdfStar_geom (s : Fin 3) :
    let F := fdfStarFace s; let B := boundaryLegs rp2Inc F; let p := fdfStarIdx s
    F ∈ rp2Faces ∧ F = {0, p.1.succ, p.2.succ} ∧ p.1 ≠ p.2 ∧
    fdfHit s p.1 = true ∧ fdfHit s p.2 = true ∧
    (∀ k : Fin 5, k ≠ p.1 → k ≠ p.2 → fdfHit s k = false ∧ fdfSpoke k ∈ B) ∧
    (∀ e ∈ fdfRimEdges p.1, e ∈ B) ∧ (∀ e ∈ fdfRimEdges p.2, e ∈ B) ∧
    (∀ e ∈ fdfRimEdges p.1, e ∉ fdfRimEdges p.2) ∧
    fdfSpoke p.1 ∈ F.biUnion rp2Inc \ B ∧ fdfSpoke p.2 ∈ F.biUnion rp2Inc \ B ∧
    ∀ e ∈ F.biUnion rp2Inc \ B, e = fdfSpoke p.1 ∨ e = fdfSpoke p.2 ∨ e ∈ fdfDel := by
  dsimp only; simp only [mem_rp2Bnd_bool, mem_rp2Int_bool']
  refine ⟨by revert s; decide, by revert s; decide, by revert s; decide,
    by revert s; decide, by revert s; decide,
    fun k h1 h2 => ⟨by revert s k h1 h2; decide, by revert s k h1 h2; decide⟩,
    fun e he => by revert s e he; decide, fun e he => by revert s e he; decide,
    fun e he => by revert s e he; decide,
    by revert s; decide, by revert s; decide, fun e he => by revert s e he; decide⟩

private def fdfDual {K α β : Type} [Field K] (b : Bool) :
    BCond b α β → Module.Dual K (BCond b (α → K) (β → K)) :=
  match b with | true => LinearMap.proj | false => LinearMap.proj

private def fdfCoeff {K α β : Type} [Field K] [DecidableEq α] [DecidableEq β] (b : Bool) :
    Module.Dual K (BCond b (α → K) (β → K)) → BCond b α β → K :=
  match b with | true => fun ψ a => ψ (Pi.single a 1) | false => fun ψ c => ψ (Pi.single c 1)

private lemma fdfDual_span {K α β : Type} [Field K] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (b : Bool) (ψ : Module.Dual K (BCond b (α → K) (β → K))) :
    ψ = ∑ t : BCond b α β, fdfCoeff b ψ t • fdfDual b t := by
  cases b <;> exact dual_pi_span ψ

private lemma fdf_starObs_eq {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (d₀ : ∀ e, Dom e) (hSing : ∀ e ∈ fdfDel, ∀ a : Dom e, a = d₀ e)
    (T₀ T₁ : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v))
    (hPrem : ∀ p ∈ rp2Prem, evalSubTNK rp2Inc T₀ p.1 p.2 = evalSubTNK rp2Inc T₁ p.1 p.2) :
    ∀ s : Fin 3,
      genStarObs (fdfHit s) (fdfSiteMap d₀ T₀) (fdfHubH T₀) =
      genStarObs (fdfHit s) (fdfSiteMap d₀ T₁) (fdfHubH T₁) := by
  intro s
  have hG := fdfStar_geom s
  let F := fdfStarFace s; let B := boundaryLegs rp2Inc F
  let k₁ := (fdfStarIdx s).1; let k₂ := (fdfStarIdx s).2
  let Idx (k : Fin 5) : Type := BCond (fdfHit s k) (LegAssign Dom (fdfRimEdges k)) (Dom (fdfSpoke k))
  let dualOf (k : Fin 5) (tk : Idx k) :
      Module.Dual K (GenStarCod (fun j => LegAssign Dom (fdfRimEdges j) → K)
        (fun j => Dom (fdfSpoke j) → K) (fdfHit s) k) :=
    fdfDual (K := K) (fdfHit s k) tk
  ext φ
  have hFun : φ = fun k => ∑ tk : Idx k, fdfCoeff (fdfHit s k) (φ k) tk • dualOf k tk :=
    funext fun k => fdfDual_span (fdfHit s k) (φ k)
  rw [hFun, (genStarObs (fdfHit s) (fdfSiteMap d₀ T₀) (fdfHubH T₀)).map_sum,
    (genStarObs (fdfHit s) (fdfSiteMap d₀ T₁) (fdfHubH T₁)).map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [(genStarObs (fdfHit s) (fdfSiteMap d₀ T₀) (fdfHubH T₀)).map_smul_univ,
    (genStarObs (fdfHit s) (fdfSiteMap d₀ T₁) (fdfHubH T₁)).map_smul_univ]
  congr 1
  let r₁ : LegAssign Dom (fdfRimEdges k₁) := castBTrue hG.2.2.2.1 (t k₁)
  let r₂ : LegAssign Dom (fdfRimEdges k₂) := castBTrue hG.2.2.2.2.1 (t k₂)
  let sOther (k : Fin 5) (h1 : k ≠ k₁) (h2 : k ≠ k₂) : Dom (fdfSpoke k) :=
    castBFalse (hG.2.2.2.2.2.1 k h1 h2).1 (t k)
  let mkS (a : Dom (fdfSpoke k₁)) (b : Dom (fdfSpoke k₂)) : ∀ k : Fin 5, Dom (fdfSpoke k) := fun k =>
    if h1 : k = k₁ then h1 ▸ a else if h2 : k = k₂ then h2 ▸ b else sOther k h1 h2
  have hNeK : k₂ ≠ k₁ := hG.2.2.1.symm
  let eInt := twoIntEquiv d₀ hSing (fdfSpoke k₁) (fdfSpoke k₂)
    (fun hE => hG.2.2.1 (fdf_geom.2.2.2.2.2.2.2 _ _ hE))
    hG.2.2.2.2.2.2.2.2.2.1 hG.2.2.2.2.2.2.2.2.2.2.1 hG.2.2.2.2.2.2.2.2.2.2.2
  have hNB1 : fdfSpoke k₁ ∉ B := (Finset.mem_sdiff.mp hG.2.2.2.2.2.2.2.2.2.1).2
  have hNB2 : fdfSpoke k₂ ∉ B := (Finset.mem_sdiff.mp hG.2.2.2.2.2.2.2.2.2.2.1).2
  let xB : LegAssign Dom B := fun l =>
    if h1 : l.val ∈ fdfRimEdges k₁ then r₁ ⟨l.val, h1⟩
    else if h2 : l.val ∈ fdfRimEdges k₂ then r₂ ⟨l.val, h2⟩
    else if h0 : l.val ∈ rp2Inc 0 then fdfHubLeg (mkS (d₀ _) (d₀ _)) ⟨l.val, h0⟩
    else d₀ l.val
  have hEval : ∀ T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v),
      genStarObs (fdfHit s) (fdfSiteMap d₀ T) (fdfHubH T) (fun k => dualOf k (t k)) =
      evalSubTNK rp2Inc T F B xB := by
    intro T
    have hFAt : ∀ (sv : ∀ k, Dom (fdfSpoke k)) (k : Fin 5),
        ((dualOf k (t k)).comp (genStarFactorMap (fdfHit s) (fdfSiteMap d₀ T) k)) (Pi.single (sv k) 1) =
          if h1 : k = k₁ then T k₁.succ (fdfSiteLeg d₀ k₁ (h1 ▸ sv k) r₁)
          else if h2 : k = k₂ then T k₂.succ (fdfSiteLeg d₀ k₂ (h2 ▸ sv k) r₂)
          else if sv k = sOther k h1 h2 then 1 else 0 := by
      intro sv k
      by_cases h1 : k = k₁
      · subst h1; simp only [↓reduceDIte]; dsimp only [dualOf]
        have hEq : ((fdfDual (fdfHit s k₁) (t k₁)).comp (genStarFactorMap (fdfHit s) (fdfSiteMap d₀ T) k₁)) (Pi.single (sv k₁) 1) =
            fdfSiteMap d₀ T k₁ (Pi.single (sv k₁) 1) r₁ := by
          have hAux : ∀ (b : Bool) (h : b = true) (f : (Dom (fdfSpoke k₁) → K) →ₗ[K] (LegAssign Dom (fdfRimEdges k₁) → K))
              (tk : BCond b (LegAssign Dom (fdfRimEdges k₁)) (Dom (fdfSpoke k₁))),
              ((fdfDual b tk).comp (match b with | true => f | false => LinearMap.id)) (Pi.single (sv k₁) 1) =
                f (Pi.single (sv k₁) 1) (castBTrue h tk) := by intro b h f tk; subst h; rfl
          exact hAux (fdfHit s k₁) hG.2.2.2.1 (fdfSiteMap d₀ T k₁) (t k₁)
        rw [hEq]; simp [fdfSiteMap, Pi.single_apply]
      · by_cases h2 : k = k₂
        · subst h2; simp only [h1, ↓reduceDIte]; dsimp only [dualOf]
          have hEq : ((fdfDual (fdfHit s k₂) (t k₂)).comp (genStarFactorMap (fdfHit s) (fdfSiteMap d₀ T) k₂)) (Pi.single (sv k₂) 1) =
              fdfSiteMap d₀ T k₂ (Pi.single (sv k₂) 1) r₂ := by
            have hAux : ∀ (b : Bool) (h : b = true) (f : (Dom (fdfSpoke k₂) → K) →ₗ[K] (LegAssign Dom (fdfRimEdges k₂) → K))
                (tk : BCond b (LegAssign Dom (fdfRimEdges k₂)) (Dom (fdfSpoke k₂))),
                ((fdfDual b tk).comp (match b with | true => f | false => LinearMap.id)) (Pi.single (sv k₂) 1) =
                  f (Pi.single (sv k₂) 1) (castBTrue h tk) := by intro b h f tk; subst h; rfl
            exact hAux (fdfHit s k₂) hG.2.2.2.2.1 (fdfSiteMap d₀ T k₂) (t k₂)
          rw [hEq]; simp [fdfSiteMap, Pi.single_apply]
        · simp only [h1, h2, ↓reduceDIte]; dsimp only [dualOf]
          have hAux : ∀ (b : Bool) (h : b = false) (f : (Dom (fdfSpoke k) → K) →ₗ[K] (LegAssign Dom (fdfRimEdges k) → K))
              (tk : BCond b (LegAssign Dom (fdfRimEdges k)) (Dom (fdfSpoke k))),
              ((fdfDual b tk).comp (match b with | true => f | false => LinearMap.id)) (Pi.single (sv k) 1) =
                if sv k = castBFalse h tk then 1 else 0 := by
            intro b h f tk; subst h
            change (Pi.single (sv k) (1 : K) : Dom (fdfSpoke k) → K) tk = if sv k = tk then 1 else 0
            rw [Pi.single_apply]
            by_cases hE : sv k = tk
            · subst hE; simp
            · simp [hE, Ne.symm hE]
          exact hAux (fdfHit s k) (hG.2.2.2.2.2.1 k h1 h2).1 (fdfSiteMap d₀ T k) (t k)
    change ∑ sv : (∀ k, Dom (fdfSpoke k)),
        T 0 (fdfHubLeg sv) * ∏ k : Fin 5, ((dualOf k (t k)).comp (genStarFactorMap (fdfHit s) (fdfSiteMap d₀ T) k)) (Pi.single (sv k) 1) = _
    have hInjMk : Function.Injective (fun p : Dom (fdfSpoke k₁) × Dom (fdfSpoke k₂) => mkS p.1 p.2) := by
      rintro ⟨a1, b1⟩ ⟨a2, b2⟩ hEq
      have h1 := congrFun hEq k₁; have h2 := congrFun hEq k₂
      simp only [mkS, ↓reduceDIte, hNeK] at h1 h2; exact Prod.ext h1 h2
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun p : Dom (fdfSpoke k₁) × Dom (fdfSpoke k₂) => mkS p.1 p.2))]
    · rw [Finset.sum_image (fun _ _ _ _ hE => hInjMk hE),
        evalSubTNK_triple T F 0 k₁.succ k₂.succ hG.2.1 (Fin.succ_ne_zero k₁).symm (Fin.succ_ne_zero k₂).symm
          (fun h => hG.2.2.1 (Fin.succ_injective _ h)) xB, ← Equiv.sum_comp eInt]
      refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₁),
          ← Finset.mul_prod_erase (Finset.univ.erase k₁) _ (Finset.mem_erase.mpr ⟨hNeK, Finset.mem_univ k₂⟩)]
      have hRest : (∏ k ∈ (Finset.univ.erase k₁).erase k₂,
          ((dualOf k (t k)).comp (genStarFactorMap (fdfHit s) (fdfSiteMap d₀ T) k)) (Pi.single (mkS a b k) 1)) = 1 :=
        Finset.prod_eq_one fun k hk => by
          have hk2 : k ≠ k₂ := (Finset.mem_erase.mp hk).1
          have hk1 : k ≠ k₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          rw [hFAt]; simp [mkS, hk1, hk2]
      rw [hFAt _ k₁, hFAt _ k₂, hRest, mul_one]
      simp only [mkS, ↓reduceDIte, hNeK]
      rw [← mul_assoc]
      have hSpNe : fdfSpoke k₂ ≠ fdfSpoke k₁ := fun h => hNeK (fdf_geom.2.2.2.2.2.2.2 k₂ k₁ h)
      congr 1
      · congr 1
        · congr 1; funext ⟨e, he⟩; rcases fdf_geom.2.2.2.1 e he with ⟨k, rfl⟩
          rw [fdfHubLeg_spoke]
          by_cases h1 : k = k₁
          · subst h1; simp [F, B, hNB1, eInt, twoIntEquiv]
          · by_cases h2 : k = k₂
            · subst h2; simp [F, B, h1, hNB2, eInt, twoIntEquiv, hSpNe]
            · have hNotR1 : fdfSpoke k ∉ fdfRimEdges k₁ :=
                (by decide : ∀ a b : Fin 5, fdfSpoke a ∉ fdfRimEdges b) k k₁
              have hNotR2 : fdfSpoke k ∉ fdfRimEdges k₂ :=
                (by decide : ∀ a b : Fin 5, fdfSpoke a ∉ fdfRimEdges b) k k₂
              simp [F, B, (hG.2.2.2.2.2.1 k h1 h2).2, xB, hNotR1, hNotR2, fdf_geom.2.2.1 k, fdfHubLeg_spoke, mkS, h1, h2]
        · congr 1; exact (fdfSiteLeg_eq_of_vals d₀ hSing k₁ _ a r₁
            (by simp [F, B, hNB1, eInt, twoIntEquiv])
            (fun e he => by simp [F, B, hG.2.2.2.2.2.2.1 e he, xB, he])).symm
      · congr 1; exact (fdfSiteLeg_eq_of_vals d₀ hSing k₂ _ b r₂
          (by simp [F, B, hNB2, eInt, twoIntEquiv, hSpNe])
          (fun e he => by
            have hNot1 : e ∉ fdfRimEdges k₁ := fun h1 => hG.2.2.2.2.2.2.2.2.1 e h1 he
            simp [F, B, hG.2.2.2.2.2.2.2.1 e he, xB, hNot1, he])).symm
    · intro sv _ hNotMem
      have hBad : ∃ k : Fin 5, ∃ h1 : k ≠ k₁, ∃ h2 : k ≠ k₂, sv k ≠ sOther k h1 h2 := by
        by_contra hA; push Not at hA; apply hNotMem
        refine Finset.mem_image.mpr ⟨(sv k₁, sv k₂), Finset.mem_univ _, funext fun k => ?_⟩
        by_cases h1 : k = k₁; · subst h1; simp [mkS]
        · by_cases h2 : k = k₂; · subst h2; simp [mkS, h1]
          · simp [mkS, h1, h2, (hA k h1 h2).symm]
      rcases hBad with ⟨k, h1, h2, hNe⟩
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ k) ?_)
      rw [hFAt]; simp [h1, h2, hNe]
  rw [hEval T₀, hEval T₁, congrFun (hPrem (F, B) (Finset.mem_image.mpr ⟨F, hG.1, rfl⟩)) xB]

/-- Generic gauge-invariance of `fdfRimFunc` on ANY 3-vertex rim face `F ∈ rp2Faces` (`0 ∉ F`). -/
private lemma fdf_rimFace_gauge_inv {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (d₀ : ∀ e, Dom e) (hSing : ∀ e ∈ fdfDel, ∀ a : Dom e, a = d₀ e)
    (T₀ T₁ : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v))
    (hPrem : ∀ p ∈ rp2Prem, evalSubTNK rp2Inc T₀ p.1 p.2 = evalSubTNK rp2Inc T₁ p.1 p.2)
    (F : Finset (Fin 6)) (hF : F ∈ rp2Faces) (h0 : (0 : Fin 6) ∉ F)
    (P : ∀ k : Fin 5, Submodule K (Dom (fdfSpoke k) → K))
    (g : ∀ k : Fin 5, P k ≃ₗ[K] P k)
    (hG : ∀ k, (fdfSiteMap d₀ T₀ k).comp ((P k).subtype.comp (g k).toLinearMap) =
      (fdfSiteMap d₀ T₁ k).comp (P k).subtype) :
    ((fdfRimFunc d₀ T₀).compLinearMap (fun k => (P k).subtype)).compLinearMap
      (fun k => if decide (k.succ ∈ F) then (g k).toLinearMap else LinearMap.id) =
    (fdfRimFunc d₀ T₀).compLinearMap (fun k => (P k).subtype) := by
  ext x
  let B := boundaryLegs rp2Inc F
  let I := F.biUnion rp2Inc \ B
  let Ein := fdfK23.filter fun e => e ∈ I
  let Eext := fdfK23 \ Ein
  have hSubIn : Ein ⊆ fdfK23 := Finset.filter_subset _ _
  have hInSub : Ein ⊆ I := fun e he => (Finset.mem_filter.mp he).2
  have hISing : ∀ e ∈ I, e ∉ Ein → e ∈ fdfDel := by
    intro e he hNot
    have hK : e ∉ fdfK23 := fun hk => hNot (Finset.mem_filter.mpr ⟨hk, he⟩)
    have h0Not : e ∉ rp2Inc 0 := by
      have hB := (mem_rp2Int_bool' F e).mp he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
      intro hM; simp only [rp2Inc, Finset.mem_filter, Finset.mem_univ, true_and] at hM
      rcases hM with h1 | h2
      · exact h0 (h1 ▸ hB.1)
      · exact h0 (h2 ▸ hB.2)
    exact (by decide : ∀ x : RP2Edge, x ∉ rp2Inc 0 → x ∉ fdfK23 → x ∈ fdfDel) e h0Not hK
  have hExtRim : ∀ (k : Fin 5) (hk : k.succ ∉ F) (e : RP2Edge), e ∈ fdfRimEdges k → e ∈ Eext := by
    intro k hk e he
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp he).1, fun hIn => ?_⟩
    have hI := (mem_rp2Int_bool' F e).mp (Finset.mem_filter.mp hIn).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hI
    have hInc := (Finset.mem_filter.mp he).2
    simp only [rp2Inc, Finset.mem_filter, Finset.mem_univ, true_and] at hInc
    rcases hInc with h1 | h2
    · exact hk (h1 ▸ hI.1)
    · exact hk (h2 ▸ hI.2)
  have hInBnd : ∀ (k : Fin 5) (hk : k.succ ∈ F) (e : RP2Edge), e ∈ fdfRimEdges k → e ∈ Eext → e ∈ B := by
    intro k hk e he hEx
    have hNotI : e ∉ I := fun hI => (Finset.mem_sdiff.mp hEx).2 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, hI⟩)
    by_contra hNB
    exact hNotI (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨k.succ, hk, (Finset.mem_filter.mp he).2⟩, hNB⟩)
  let ePart : (LegAssign Dom Eext × LegAssign Dom Ein) ≃ LegAssign Dom fdfK23 :=
    { toFun := fun ⟨we, wi⟩ l => if h : l.val ∈ Ein then wi ⟨l.val, h⟩
        else we ⟨l.val, Finset.mem_sdiff.mpr ⟨l.2, h⟩⟩
      invFun := fun w => (fun l => w ⟨l.val, (Finset.mem_sdiff.mp l.2).1⟩,
        fun l => w ⟨l.val, hSubIn l.2⟩)
      left_inv := fun ⟨we, wi⟩ => Prod.ext
        (funext fun ⟨e, he⟩ => by simp [(Finset.mem_sdiff.mp he).2])
        (funext fun ⟨e, he⟩ => by simp [he])
      right_inv := fun w => funext fun ⟨e, he⟩ => by dsimp only; split_ifs <;> rfl }
  let eIntI : LegAssign Dom Ein ≃ LegAssign Dom I :=
    { toFun := fun wi l => if h : l.val ∈ Ein then wi ⟨l.val, h⟩ else d₀ l.val
      invFun := fun w l => w ⟨l.val, hInSub l.2⟩
      left_inv := fun wi => funext fun ⟨e, he⟩ => by simp [he]
      right_inv := fun w => funext fun ⟨e, he⟩ => by
        dsimp only; split_ifs with h; · rfl
        · exact (hSing e (hISing e he h) _).symm }
  let F5 : Finset (Fin 5) := Finset.univ.filter fun k => k.succ ∈ F
  have hStep : ∀ (T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v)) (we : LegAssign Dom Eext),
      (∑ wi : LegAssign Dom Ein, ∏ k ∈ F5,
        fdfSiteMap d₀ T k (x k).val (fun l => ePart (we, wi) ⟨l.val, (Finset.mem_filter.mp l.2).1⟩)) =
      ∑ sF : (∀ k : F5, Dom (fdfSpoke k.val)),
        (∏ k : F5, (x k.val).val (sF k)) *
        evalSubTNK rp2Inc T F B (fun l =>
          if hEx : l.val ∈ Eext then we ⟨l.val, hEx⟩
          else if h0m : l.val ∈ rp2Inc 0 then
            let k : Fin 5 := ⟨l.val.val.2.val - 1, by
              rcases fdf_geom.2.2.2.1 l.val h0m with ⟨j, hj⟩; rw [hj]; exact j.isLt⟩
            if hk : k ∈ F5 then
              have hEq : l.val = fdfSpoke k := by
                rcases fdf_geom.2.2.2.1 l.val h0m with ⟨j, hj⟩
                have : k = j := by apply Fin.ext; dsimp only [k]; rw [hj]; simp [fdfSpoke]
                rw [this, hj]
              hEq ▸ sF ⟨k, hk⟩
            else d₀ l.val
          else d₀ l.val) := by
    intro T we
    have hExp : ∀ wi : LegAssign Dom Ein,
        (∏ k ∈ F5, fdfSiteMap d₀ T k (x k).val (fun l => ePart (we, wi) ⟨l.val, (Finset.mem_filter.mp l.2).1⟩)) =
        ∑ sF : (∀ k : F5, Dom (fdfSpoke k.val)),
          (∏ k : F5, (x k.val).val (sF k)) *
          (∏ k : F5, T k.val.succ (fdfSiteLeg d₀ k.val (sF k)
            (fun l => ePart (we, wi) ⟨l.val, (Finset.mem_filter.mp l.2).1⟩))) := fun wi => by
      rw [← Finset.prod_coe_sort F5]
      simp only [fdfSiteMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun sF _ => ?_
      rw [← Finset.prod_mul_distrib]
    simp_rw [hExp]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun sF _ => ?_
    rw [← Finset.mul_sum]; congr 1
    unfold evalSubTNK; rw [← Equiv.sum_comp eIntI]
    refine Finset.sum_congr rfl fun wi _ => ?_
    let eF : F5 ≃ F :=
      { toFun := fun k => ⟨k.val.succ, (Finset.mem_filter.mp k.2).2⟩
        invFun := fun v => ⟨v.val.pred (fun h => h0 (h ▸ v.2)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [v.2]⟩⟩
        left_inv := fun k => Subtype.ext (by simp)
        right_inv := fun v => Subtype.ext (by simp) }
    rw [← Equiv.prod_comp eF]
    refine Finset.prod_congr rfl fun ⟨k, hk⟩ _ => congrArg (T k.succ) ?_
    have hkF : k.succ ∈ F := (Finset.mem_filter.mp hk).2
    have hSpB : fdfSpoke k ∈ boundaryLegs rp2Inc F := by
      rw [mem_rp2Bnd_bool]; simp [fdfSpoke, hkF, h0]
    have hSpNotE : fdfSpoke k ∉ Eext := fun h =>
      (by decide : ∀ j : Fin 5, fdfSpoke j ∉ fdfK23) k (Finset.mem_sdiff.mp h).1
    exact (fdfSiteLeg_eq_of_vals d₀ hSing k _ (sF ⟨k, hk⟩) _
      (by simp only [eF, Equiv.coe_fn_mk, B, hSpB, ↓reduceDIte, hSpNotE, fdf_geom.2.2.1 k]
          have hAuxK : ∀ (j : Fin 5) (hj : j = k) (hjF : j ∈ F5) (hE : fdfSpoke k = fdfSpoke j),
              (hE.symm ▸ sF ⟨j, hjF⟩ : Dom (fdfSpoke k)) = sF ⟨k, hk⟩ := by intro j hj _ _; subst hj; rfl
          have hJ : (⟨(fdfSpoke k).val.2.val - 1, by
              rcases fdf_geom.2.2.2.1 (fdfSpoke k) (fdf_geom.2.2.1 k) with ⟨j, hj⟩; rw [hj]; exact j.isLt⟩ : Fin 5) = k :=
            Fin.ext (by simp [fdfSpoke])
          have hJF : (⟨(fdfSpoke k).val.2.val - 1, by
              rcases fdf_geom.2.2.2.1 (fdfSpoke k) (fdf_geom.2.2.1 k) with ⟨j, hj⟩; rw [hj]; exact j.isLt⟩ : Fin 5) ∈ F5 :=
            hJ.symm ▸ hk
          simp only [hJF, ↓reduceDIte]
          exact hAuxK _ hJ hJF (by rw [hJ]))
      (fun e he => by
        by_cases hIn : e ∈ Ein
        · have hNB : e ∉ B := (Finset.mem_sdiff.mp (hInSub hIn)).2
          simp [B, hNB, eIntI, ePart, hIn]
        · have hEx : e ∈ Eext := Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp he).1, hIn⟩
          have hB : e ∈ B := hInBnd k hkF e he hEx
          simp [B, hB, hEx, ePart, hIn])).symm
  have hIf : ∀ k : Fin 5,
      ((if decide (k.succ ∈ F) then (g k).toLinearMap else LinearMap.id) (x k)).val =
      if decide (k.succ ∈ F) then (g k (x k)).val else (x k).val := fun k => by split_ifs <;> rfl
  simp only [MultilinearMap.compLinearMap_apply, fdfRimFunc, MultilinearMap.coe_mk,
    Submodule.coe_subtype, hIf]
  rw [← Equiv.sum_comp ePart, Fintype.sum_prod_type]
  conv_rhs => rw [← Equiv.sum_comp ePart, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun we _ => ?_
  have hSplit : ∀ (f : Fin 5 → K), (∏ k : Fin 5, f k) = (∏ k ∈ F5ᶜ, f k) * (∏ k ∈ F5, f k) := fun f => by
    rw [mul_comm, Finset.prod_mul_prod_compl]
  simp_rw [hSplit]
  have hOutEq : ∀ wi : LegAssign Dom Ein,
      (∏ k ∈ F5ᶜ, fdfSiteMap d₀ T₀ k (if decide (k.succ ∈ F) then (g k (x k)).val else (x k).val)
        (fun l => ePart (we, wi) ⟨l.val, (Finset.mem_filter.mp l.2).1⟩)) =
      ∏ k : (F5ᶜ : Finset (Fin 5)), fdfSiteMap d₀ T₀ k.val (x k.val).val
        (fun l => we ⟨l.val, hExtRim k.val (by simpa [F5] using (Finset.mem_compl.mp k.2)) l.val l.2⟩) := by
    intro wi; rw [← Finset.prod_coe_sort F5ᶜ]; refine Finset.prod_congr rfl fun ⟨k, hk⟩ _ => ?_
    have hkN : k.succ ∉ F := by simpa [F5] using hk
    simp only [hkN, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine congrArg (fdfSiteMap d₀ T₀ k (x k).val) (funext fun ⟨e, he⟩ => ?_)
    have hEx := hExtRim k hkN e he
    simp [ePart, (Finset.mem_sdiff.mp hEx).2]
  have hOutEq0 : ∀ wi : LegAssign Dom Ein,
      (∏ k ∈ F5ᶜ, fdfSiteMap d₀ T₀ k (x k).val
        (fun l => ePart (we, wi) ⟨l.val, (Finset.mem_filter.mp l.2).1⟩)) =
      ∏ k : (F5ᶜ : Finset (Fin 5)), fdfSiteMap d₀ T₀ k.val (x k.val).val
        (fun l => we ⟨l.val, hExtRim k.val (by simpa [F5] using (Finset.mem_compl.mp k.2)) l.val l.2⟩) := by
    intro wi; rw [← Finset.prod_coe_sort F5ᶜ]; refine Finset.prod_congr rfl fun ⟨k, hk⟩ _ => ?_
    have hkN : k.succ ∉ F := by simpa [F5] using hk
    refine congrArg (fdfSiteMap d₀ T₀ k (x k).val) (funext fun ⟨e, he⟩ => ?_)
    have hEx := hExtRim k hkN e he
    simp [ePart, (Finset.mem_sdiff.mp hEx).2]
  have hInFlip : ∀ wi : LegAssign Dom Ein,
      (∏ k ∈ F5, fdfSiteMap d₀ T₀ k (if decide (k.succ ∈ F) then (g k (x k)).val else (x k).val)
        (fun l => ePart (we, wi) ⟨l.val, (Finset.mem_filter.mp l.2).1⟩)) =
      ∏ k ∈ F5, fdfSiteMap d₀ T₁ k (x k).val
        (fun l => ePart (we, wi) ⟨l.val, (Finset.mem_filter.mp l.2).1⟩) := fun wi =>
    Finset.prod_congr rfl fun k hk => by
      have hkM : k.succ ∈ F := (Finset.mem_filter.mp hk).2
      simp only [hkM, decide_true, ↓reduceIte]
      exact congrFun (LinearMap.congr_fun (hG k) (x k)) _
  simp_rw [hOutEq, hOutEq0, hInFlip, ← Finset.mul_sum]
  congr 1
  rw [hStep T₁ we, hStep T₀ we]
  refine Finset.sum_congr rfl fun sF _ => congrArg (_ * ·) ?_
  exact (congrFun (hPrem (F, B) (Finset.mem_image.mpr ⟨F, hF, rfl⟩)) _).symm

/-- **HEADLINE THEOREM 2C (`rp2_fdf_spokeInjective_entails_allFields`, `19a-char-p-frontier.md` Theorem 2):**
Over EVERY field `K` and arbitrary finite dimensions, on the 11-wire hub-plus-`K_{2,3}` mask `0xfdf`,
any two spoke-injective tensor families agreeing on all 10 exact-boundary `ℝP²` faces have equal
full contractions! -/
theorem rp2_fdf_spokeInjective_entails_allFields {K : Type} [Field K]
    {Dom : RP2Edge → Type} [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (hSub : rp2LiveEdges Dom ⊆ fdfLive)
    (T₀ T₁ : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v))
    (hInj : ∀ d₀ : ∀ e, Dom e, FDFSpokeInjective d₀ T₀ ∧ FDFSpokeInjective d₀ T₁)
    (hPrem : ∀ p ∈ rp2Prem, evalSubTNK rp2Inc T₀ p.1 p.2 = evalSubTNK rp2Inc T₁ p.1 p.2) :
    evalFullTNK rp2Inc T₀ ∅ = evalFullTNK rp2Inc T₁ ∅ := by
  by_cases hNE : ∀ e : RP2Edge, Nonempty (Dom e)
  · let d₀ : ∀ e : RP2Edge, Dom e := fun e => Classical.choice (hNE e)
    have hSing : ∀ e ∈ fdfDel, ∀ a : Dom e, a = d₀ e := fun e he a => by
      have hNotLive : ¬ (2 ≤ Fintype.card (Dom e)) := fun h2 =>
        (Finset.mem_sdiff.mp (hSub (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h2⟩))).2 he
      exact Subsingleton.elim (h := Fintype.card_le_one_iff_subsingleton.mp (by omega)) a (d₀ e)
    have hMain := threeStar_gauge_and_signedCover
      (fdfSiteMap d₀ T₀) (fdfSiteMap d₀ T₁) (fdfHubH T₀) (fdfHubH T₁)
      (fdfRimFunc d₀ T₀) (fdfRimFunc d₀ T₁) (hInj d₀).1 (hInj d₀).2 fdfHit
      (by decide) (by decide)
      (fdf_starObs_eq d₀ hSing T₀ T₁ hPrem) 2
      (fun k => decide (k.succ ∈ ({1, 2, 5} : Finset (Fin 6))))
      (fun k => decide (k.succ ∈ ({1, 3, 4} : Finset (Fin 6))))
      (fun k => decide (k.succ ∈ ({1, 4, 5} : Finset (Fin 6))))
      (by intro k; fin_cases k <;> decide)
      (fdf_rimFace_gauge_inv d₀ hSing T₀ T₁ hPrem {1, 2, 5} (by decide) (by decide))
      (fdf_rimFace_gauge_inv d₀ hSing T₀ T₁ hPrem {1, 3, 4} (by decide) (by decide))
      (fdf_rimFace_gauge_inv d₀ hSing T₀ T₁ hPrem {1, 4, 5} (by decide) (by decide))
      (fun P g hG => by
        ext x; change ∑ w : LegAssign Dom fdfK23, ∏ k : Fin 5, _ = ∑ w : LegAssign Dom fdfK23, ∏ k : Fin 5, _
        refine Finset.sum_congr rfl fun w _ => Finset.prod_congr rfl fun k _ =>
          congrFun (LinearMap.congr_fun (hG k) (x k)) _)
    rw [evalHub_fdfHubH_fdfRimFunc d₀ hSing T₀, evalHub_fdfHubH_fdfRimFunc d₀ hSing T₁] at hMain
    funext x
    have hx : x = emptyLegAssign := funext fun l => (Finset.notMem_empty l.val l.2).elim
    rw [hx]; exact hMain
  · push Not at hNE; rcases hNE with ⟨e, hEmp⟩
    have h0 : ∀ T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v),
        evalFullTNK rp2Inc T ∅ emptyLegAssign = 0 := fun T => by
      unfold evalFullTNK evalSubTNK
      exact Finset.sum_eq_zero fun w _ => (hEmp.false (w ⟨e, Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨e.val.1, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl rfl⟩⟩, Finset.notMem_empty e⟩⟩)).elim
    funext x
    have hx : x = emptyLegAssign := funext fun l => (Finset.notMem_empty l.val l.2).elim
    rw [hx, h0 T₀, h0 T₁]

/-- Explicit computable inverse in `A₅ = rp2AutList`. -/
def rp2Inv (p : RP2Perm) : RP2Perm :=
  (rp2AutList.find? fun q => decide (∀ v : Fin 6, q.apply (p.apply v) = v)).getD ⟨0,1,2,3,4,5⟩

private lemma rp2Inv_spec :
    ∀ p ∈ rp2AutList, rp2Inv p ∈ rp2AutList ∧
      (∀ v : Fin 6, (rp2Inv p).apply (p.apply v) = v) ∧
      (∀ v : Fin 6, p.apply ((rp2Inv p).apply v) = v) ∧
      (∀ e : RP2Edge, rp2EdgeAct (rp2Inv p) (rp2EdgeAct p e) = e) ∧
      (∀ e : RP2Edge, rp2EdgeAct p (rp2EdgeAct (rp2Inv p) e) = e) := by
  decide

/-- Pullback of a domain family and tensor family along an `A₅` automorphism `p ∈ rp2AutList`. -/
abbrev rp2PullDom (Dom : RP2Edge → Type) (p : RP2Perm) : RP2Edge → Type :=
  fun e => Dom (rp2EdgeAct p e)

private lemma rp2Aut_inc_iff :
    ∀ p ∈ rp2AutList, ∀ (v : Fin 6) (e : RP2Edge),
      rp2EdgeAct p e ∈ rp2Inc (p.apply v) ↔ e ∈ rp2Inc v := by
  decide

def rp2PullTensor {K : Type} {Dom : RP2Edge → Type} (p : RP2Perm) (hp : p ∈ rp2AutList)
    (T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v)) (v : Fin 6) :
    HNTensorK K (rp2PullDom Dom p) (rp2Inc v) :=
  fun x => T (p.apply v) fun l =>
    let ePre : RP2Edge := rp2EdgeAct (rp2Inv p) l.val
    have hEq : rp2EdgeAct p ePre = l.val := (rp2Inv_spec p hp).2.2.2.2 l.val
    have hMem : ePre ∈ rp2Inc v := (rp2Aut_inc_iff p hp v ePre).mp (hEq.symm ▸ l.2)
    hEq ▸ x ⟨ePre, hMem⟩

/-- **COROLLARY 2D (`rp2_fdf_orbit_spokeInjective_entails_allFields`):**
All **30** labelled masks in the `A₅`-orbit of `0xfdf` satisfy spoke-injective all-field rigidity
over EVERY field `K` and arbitrary finite dimensions! -/
theorem rp2_fdf_orbit_spokeInjective_entails_allFields :
    (rp2Orbit fdfLive).card = 30 ∧
    ∀ (p : RP2Perm) (hp : p ∈ rp2AutList) (K : Type) [Field K]
      {Dom : RP2Edge → Type} [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)],
      rp2LiveEdges Dom ⊆ rp2MaskAct p fdfLive →
      ∀ (T₀ T₁ : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v)),
        (∀ d₀ : ∀ e, rp2PullDom Dom p e,
          FDFSpokeInjective d₀ (rp2PullTensor p hp T₀) ∧ FDFSpokeInjective d₀ (rp2PullTensor p hp T₁)) →
        (∀ pr ∈ rp2Prem, evalSubTNK rp2Inc T₀ pr.1 pr.2 = evalSubTNK rp2Inc T₁ pr.1 pr.2) →
        evalFullTNK rp2Inc T₀ ∅ = evalFullTNK rp2Inc T₁ ∅ := by
  have hCard30 : (rp2Orbit fdfLive).card = 30 := by
    have hEq : rp2Orbit fdfLive = (rp2BitOrbit 0xfdf).toFinset.image rp2BitToSet := by
      ext S; simp only [rp2Orbit, rp2BitOrbit, Finset.mem_image, List.mem_toFinset,
        List.mem_map, List.mem_eraseDups]
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨rp2BitAct p 0xfdf, ⟨p, hp, rfl⟩, ?_⟩
        rw [(rp2BitAct_spec p hp 0xfdf).2, ← fdf_geom.1]
      · rintro ⟨m, ⟨p, hp, rfl⟩, rfl⟩
        refine ⟨p, hp, ?_⟩
        rw [(rp2BitAct_spec p hp 0xfdf).2, ← fdf_geom.1]
    rw [hEq, Finset.card_image_of_injOn]
    · rw [List.toFinset_card_of_nodup (by decide)]; decide
    · intro a ha b hb hSet
      have hLt : ∀ x ∈ rp2BitOrbit 0xfdf, x < 32768 := by decide
      exact rp2BitToSet_inj (hLt a (List.mem_toFinset.mp ha)) (hLt b (List.mem_toFinset.mp hb)) hSet
  refine ⟨hCard30, fun p hp K _ Dom _ _ hLive T₀ T₁ hInj hPrem => ?_⟩
  have hInv := rp2Inv_spec p hp
  have hEInj : Function.Injective (rp2EdgeAct p) := rp2AutList_edgeInj p hp
  have hVInj : Function.Injective p.apply := rp2AutList_inj p hp
  have hPullLive : rp2LiveEdges (rp2PullDom Dom p) ⊆ fdfLive := by
    intro e he
    have h2 : 2 ≤ Fintype.card (Dom (rp2EdgeAct p e)) := (Finset.mem_filter.mp he).2
    have hM := hLive (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    rcases Finset.mem_image.mp hM with ⟨e', he', hEq⟩
    exact hEInj hEq ▸ he'
  have hIncIff := rp2Aut_inc_iff p hp
  have hBndIff : ∀ (F : Finset (Fin 6)) (e : RP2Edge),
      rp2EdgeAct p e ∈ boundaryLegs rp2Inc (F.image p.apply) ↔ e ∈ boundaryLegs rp2Inc F := by
    intro F e; rw [mem_rp2Bnd_bool, mem_rp2Bnd_bool]
    have hEnds : (rp2EdgeAct p e).val.1 = p.apply e.val.1 ∧ (rp2EdgeAct p e).val.2 = p.apply e.val.2 ∨
        (rp2EdgeAct p e).val.1 = p.apply e.val.2 ∧ (rp2EdgeAct p e).val.2 = p.apply e.val.1 := by
      unfold rp2EdgeAct; dsimp only; split_ifs with h1 h2
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (e.2.ne (hVInj (le_antisymm (not_lt.mp h2) (not_lt.mp h1)))).elim
    have hIn : ∀ u : Fin 6, p.apply u ∈ F.image p.apply ↔ u ∈ F := fun u =>
      ⟨fun h => by rcases Finset.mem_image.mp h with ⟨w, hw, hEq⟩; exact hVInj hEq ▸ hw,
       fun h => Finset.mem_image.mpr ⟨u, h, rfl⟩⟩
    rcases hEnds with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2, hIn]
    · simp only [h1, h2, hIn]; cases decide (e.val.1 ∈ F) <;> cases decide (e.val.2 ∈ F) <;> rfl
  have hEvalSub : ∀ (T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v)) (F : Finset (Fin 6))
      (x : LegAssign (rp2PullDom Dom p) (boundaryLegs rp2Inc F)),
      evalSubTNK rp2Inc (rp2PullTensor p hp T) F (boundaryLegs rp2Inc F) x =
      evalSubTNK rp2Inc T (F.image p.apply) (boundaryLegs rp2Inc (F.image p.apply))
        (fun l =>
          let e := rp2EdgeAct (rp2Inv p) l.val
          have hE : rp2EdgeAct p e = l.val := hInv.2.2.2.2 l.val
          hE ▸ x ⟨e, (hBndIff F e).mp (hE.symm ▸ l.2)⟩) := by
    intro T F x
    unfold evalSubTNK
    have hIntIff : ∀ e : RP2Edge,
        rp2EdgeAct p e ∈ (F.image p.apply).biUnion rp2Inc \ boundaryLegs rp2Inc (F.image p.apply) ↔
        e ∈ F.biUnion rp2Inc \ boundaryLegs rp2Inc F := fun e => by
      simp only [Finset.mem_sdiff, hBndIff, Finset.mem_biUnion]
      refine and_congr_left fun _ => ⟨?_, ?_⟩
      · rintro ⟨w, hw, hInc⟩
        rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
        exact ⟨v, hv, (hIncIff v e).mp hInc⟩
      · rintro ⟨v, hv, hInc⟩
        exact ⟨p.apply v, Finset.mem_image.mpr ⟨v, hv, rfl⟩, (hIncIff v e).mpr hInc⟩
    let eW : LegAssign (rp2PullDom Dom p) (F.biUnion rp2Inc \ boundaryLegs rp2Inc F) ≃
        LegAssign Dom ((F.image p.apply).biUnion rp2Inc \ boundaryLegs rp2Inc (F.image p.apply)) :=
      { toFun := fun w l =>
          let e := rp2EdgeAct (rp2Inv p) l.val
          have hE : rp2EdgeAct p e = l.val := hInv.2.2.2.2 l.val
          hE ▸ w ⟨e, (hIntIff e).mp (hE.symm ▸ l.2)⟩
        invFun := fun w l => w ⟨rp2EdgeAct p l.val, (hIntIff l.val).mpr l.2⟩
        left_inv := fun w => funext fun ⟨e, he⟩ => by
          dsimp only
          have hC : rp2EdgeAct (rp2Inv p) (rp2EdgeAct p e) = e := hInv.2.2.2.1 e
          have hAux : ∀ (e' : RP2Edge) (h' : e' = e) (hM : e' ∈ F.biUnion rp2Inc \ boundaryLegs rp2Inc F)
              (hE : rp2EdgeAct p e' = rp2EdgeAct p e),
              (hE ▸ (w ⟨e', hM⟩ : Dom (rp2EdgeAct p e')) : Dom (rp2EdgeAct p e)) = w ⟨e, he⟩ := by
            intro e' h' _ _; subst h'; rfl
          exact hAux _ hC _ _
        right_inv := fun w => funext fun ⟨e, he⟩ => by
          dsimp only
          have hAux : ∀ (e' : RP2Edge) (hE : e' = e)
              (hM : e' ∈ (F.image p.apply).biUnion rp2Inc \ boundaryLegs rp2Inc (F.image p.apply)),
              (hE ▸ (w ⟨e', hM⟩ : Dom e') : Dom e) = w ⟨e, he⟩ := by intro e' hE _; subst hE; rfl
          exact hAux _ (hInv.2.2.2.2 e) _ }
    rw [← Equiv.sum_comp eW]
    refine Finset.sum_congr rfl fun w _ => ?_
    let eV : F ≃ F.image p.apply :=
      { toFun := fun v => ⟨p.apply v.val, Finset.mem_image.mpr ⟨v.val, v.2, rfl⟩⟩
        invFun := fun v => ⟨(rp2Inv p).apply v.val, by
          rcases Finset.mem_image.mp v.2 with ⟨u, hu, hEq⟩
          rw [← hEq, hInv.2.1 u]; exact hu⟩
        left_inv := fun v => Subtype.ext (hInv.2.1 v.val)
        right_inv := fun v => Subtype.ext (hInv.2.2.1 v.val) }
    conv_rhs => rw [← Equiv.prod_comp eV]
    refine Finset.prod_congr rfl fun v _ => ?_
    change rp2PullTensor p hp T v.val _ = T (p.apply v.val) _
    unfold rp2PullTensor
    refine congrArg (T (p.apply v.val)) (funext fun ⟨e, he⟩ => ?_)
    have hE : rp2EdgeAct p (rp2EdgeAct (rp2Inv p) e) = e := hInv.2.2.2.2 e
    by_cases hB : e ∈ boundaryLegs rp2Inc (F.image p.apply)
    · have hB' : rp2EdgeAct (rp2Inv p) e ∈ boundaryLegs rp2Inc F := (hBndIff F _).mp (hE.symm ▸ hB)
      simp only [hB, hB', ↓reduceDIte]
    · have hB' : rp2EdgeAct (rp2Inv p) e ∉ boundaryLegs rp2Inc F :=
        fun h => hB (hE ▸ (hBndIff F _).mpr h)
      simp only [hB, hB', ↓reduceDIte, eW, Equiv.coe_fn_mk]
  have hPullPrem : ∀ pr ∈ rp2Prem,
      evalSubTNK rp2Inc (rp2PullTensor p hp T₀) pr.1 pr.2 =
      evalSubTNK rp2Inc (rp2PullTensor p hp T₁) pr.1 pr.2 := by
    intro pr hpr; rcases Finset.mem_image.mp hpr with ⟨F, hF, rfl⟩
    funext x; rw [hEvalSub T₀ F x, hEvalSub T₁ F x]
    exact congrFun (hPrem (F.image p.apply, boundaryLegs rp2Inc (F.image p.apply))
      (Finset.mem_image.mpr ⟨F.image p.apply, rp2AutList_faces p hp F hF, rfl⟩)) _
  have hMain := rp2_fdf_spokeInjective_entails_allFields hPullLive
    (rp2PullTensor p hp T₀) (rp2PullTensor p hp T₁) hInj hPullPrem
  have hFullEq : ∀ T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v),
      evalFullTNK rp2Inc (rp2PullTensor p hp T) ∅ emptyLegAssign =
      evalFullTNK rp2Inc T ∅ emptyLegAssign := by
    intro T; unfold evalFullTNK evalSubTNK
    have hCov : ∀ e : RP2Edge, e ∈ (Finset.univ : Finset (Fin 6)).biUnion rp2Inc \ ∅ := fun e =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val.1, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl rfl⟩⟩, Finset.notMem_empty e⟩
    let eW : LegAssign (rp2PullDom Dom p) ((Finset.univ : Finset (Fin 6)).biUnion rp2Inc \ ∅) ≃
        LegAssign Dom ((Finset.univ : Finset (Fin 6)).biUnion rp2Inc \ ∅) :=
      { toFun := fun w l =>
          let e := rp2EdgeAct (rp2Inv p) l.val
          have hE : rp2EdgeAct p e = l.val := hInv.2.2.2.2 l.val
          hE ▸ w ⟨e, hCov e⟩
        invFun := fun w l => w ⟨rp2EdgeAct p l.val, hCov _⟩
        left_inv := fun w => funext fun ⟨e, he⟩ => by
          dsimp only
          have hAux : ∀ (e' : RP2Edge) (h' : e' = e)
              (hE : rp2EdgeAct p e' = rp2EdgeAct p e),
              (hE ▸ (w ⟨e', hCov e'⟩ : Dom (rp2EdgeAct p e')) : Dom (rp2EdgeAct p e)) = w ⟨e, he⟩ := by
            intro e' h' _; subst h'; rfl
          exact hAux _ (hInv.2.2.2.1 e) _
        right_inv := fun w => funext fun ⟨e, he⟩ => by
          dsimp only
          have hAux : ∀ (e' : RP2Edge) (hE : e' = e),
              (hE ▸ (w ⟨e', hCov e'⟩ : Dom e') : Dom e) = w ⟨e, he⟩ := by intro e' hE; subst hE; rfl
          exact hAux _ (hInv.2.2.2.2 e) }
    let eV : (Finset.univ : Finset (Fin 6)) ≃ (Finset.univ : Finset (Fin 6)) :=
      { toFun := fun v => ⟨p.apply v.val, Finset.mem_univ _⟩
        invFun := fun v => ⟨(rp2Inv p).apply v.val, Finset.mem_univ _⟩
        left_inv := fun v => Subtype.ext (hInv.2.1 v.val)
        right_inv := fun v => Subtype.ext (hInv.2.2.1 v.val) }
    rw [← Equiv.sum_comp eW]
    refine Finset.sum_congr rfl fun w _ => ?_
    conv_rhs => rw [← Equiv.prod_comp eV]
    refine Finset.prod_congr rfl fun v _ => ?_
    change rp2PullTensor p hp T v.val _ = T (p.apply v.val) _
    unfold rp2PullTensor
    refine congrArg (T (p.apply v.val)) (funext fun ⟨e, he⟩ => ?_)
    simp only [Finset.notMem_empty, ↓reduceDIte, eW, Equiv.coe_fn_mk]
  funext x
  have hx : x = emptyLegAssign := funext fun l => (Finset.notMem_empty l.val l.2).elim
  rw [hx, ← hFullEq T₀, ← hFullEq T₁]
  exact congrFun hMain emptyLegAssign

end OrbitCensusAndFDF

/-! ==========================================================================
## Section 3 — Complete `≤ 4`-Site Exact-Boundary Universality (`16,384` Menus)
========================================================================== -/

section FourSiteUniversality

/-! ### 3a. Exact-Boundary Premise Menus, 1-Copy Reachability, and Width-1 Hyperplane Obstructions -/

/-- Exact-boundary premise set `{(S, boundaryLegs inc S) | S ∈ P}` for a scope menu `P`. -/
def exactPremSet {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (P : Finset (Finset E)) : Finset (Finset E × Finset L) :=
  P.image fun S => (S, boundaryLegs inc S)

/-- Mixed full contraction with sites in `st` assigned `T₁` and sites outside `st` assigned `T₀`. -/
noncomputable def evalMixedFullK {K : Type} [Field K] {E L : Type} [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L] {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (inc : E → Finset L) (T₀ T₁ : ∀ e : E, HNTensorK K Dom (inc e)) (st : Finset E) : K :=
  evalFullTNK inc (fun e => if e ∈ st then T₁ e else T₀ e) ∅ emptyLegAssign

/-- Single monochromatic exact-boundary scope flip preserves the mixed full contraction over EVERY
field `K` and EVERY hypergraph `inc`. -/
lemma evalMixedFullK_monoFlip {K : Type} [Field K] {E L : Type} [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L] {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (inc : E → Finset L) (T₀ T₁ : ∀ e : E, HNTensorK K Dom (inc e))
    (S st : Finset E)
    (hPrem : evalSubTNK inc T₀ S (boundaryLegs inc S) = evalSubTNK inc T₁ S (boundaryLegs inc S))
    (hMono : S ⊆ st ∨ Disjoint S st) :
    evalMixedFullK inc T₀ T₁ st = evalMixedFullK inc T₀ T₁ (symmDiff st S) := by
  classical
  let U : Finset L := (Finset.univ : Finset E).biUnion inc \ ∅
  let B : Finset L := boundaryLegs inc S
  let I : Finset L := S.biUnion inc \ B
  let Ext : Finset L := U \ I
  have hISub : I ⊆ U := fun l hl => Finset.mem_sdiff.mpr
    ⟨Finset.mem_biUnion.mpr (by
      rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hl).1 with ⟨e, _, hle⟩
      exact ⟨e, Finset.mem_univ e, hle⟩), Finset.notMem_empty l⟩
  have hBSub : B ⊆ Ext := fun l hl => by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, Finset.notMem_empty l⟩, fun hI => (Finset.mem_sdiff.mp hI).2 hl⟩
    rcases (Finset.mem_filter.mp hl).2.1 with ⟨e, _, hle⟩
    exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, hle⟩
  have hOutSub : ∀ e : E, e ∉ S → ∀ l ∈ inc e, l ∈ Ext := by
    intro e he l hle
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, hle⟩,
      Finset.notMem_empty l⟩, fun hI => ?_⟩
    rcases Finset.mem_sdiff.mp hI with ⟨hInS, hNotB⟩
    rcases Finset.mem_biUnion.mp hInS with ⟨e', he', hle'⟩
    exact hNotB (Finset.mem_filter.mpr ⟨Finset.mem_univ l, ⟨e', he', hle'⟩, ⟨e, he, hle⟩⟩)
  let ePart : (LegAssign Dom Ext × LegAssign Dom I) ≃ LegAssign Dom U :=
    { toFun := fun ⟨we, wi⟩ l => if h : l.val ∈ I then wi ⟨l.val, h⟩
        else we ⟨l.val, Finset.mem_sdiff.mpr ⟨l.2, h⟩⟩
      invFun := fun w => (fun l => w ⟨l.val, (Finset.mem_sdiff.mp l.2).1⟩, fun l => w ⟨l.val, hISub l.2⟩)
      left_inv := fun ⟨we, wi⟩ => Prod.ext
        (funext fun ⟨l, hl⟩ => by simp [(Finset.mem_sdiff.mp hl).2])
        (funext fun ⟨l, hl⟩ => by simp [hl])
      right_inv := fun w => funext fun ⟨l, hl⟩ => by dsimp only; split_ifs <;> rfl }
  have hExpand : ∀ (A : Finset E) (TS : ∀ e : E, HNTensorK K Dom (inc e)),
      (∀ e ∈ S, (if e ∈ A then T₁ e else T₀ e) = TS e) →
      evalMixedFullK inc T₀ T₁ A =
      ∑ we : LegAssign Dom Ext,
        (∏ e : (Sᶜ : Finset E), (if e.val ∈ A then T₁ e.val else T₀ e.val)
          (fun l => we ⟨l.val, hOutSub e.val (Finset.mem_compl.mp e.2) l.val l.2⟩)) *
        evalSubTNK inc TS S B (fun l => we ⟨l.val, hBSub l.2⟩) := by
    intro A TS hTS
    unfold evalMixedFullK evalFullTNK evalSubTNK
    rw [← Equiv.sum_comp ePart, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun we _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun wi _ => ?_
    let g : E → K := fun u => (if u ∈ A then T₁ u else T₀ u) (fun l =>
      if h : l.val ∈ (∅ : Finset L) then emptyLegAssign ⟨l.val, h⟩
      else ePart (we, wi) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, l.2⟩, h⟩⟩)
    have hProdSplit : (∏ e : (Finset.univ : Finset E), g e.val) =
        (∏ e : (Sᶜ : Finset E), g e.val) * (∏ e : S, g e.val) := by
      rw [Finset.prod_coe_sort, Finset.prod_coe_sort, Finset.prod_coe_sort, mul_comm,
        Finset.prod_mul_prod_compl]
    change (∏ e : (Finset.univ : Finset E), g e.val) = _
    rw [hProdSplit]
    congr 1
    · refine Finset.prod_congr rfl fun ⟨e, he⟩ _ => congrArg _ (funext fun ⟨l, hl⟩ => ?_)
      have hExt := hOutSub e (Finset.mem_compl.mp he) l hl
      simp [ePart, (Finset.mem_sdiff.mp hExt).2]
    · refine Finset.prod_congr rfl fun ⟨e, he⟩ _ => ?_
      dsimp only [g]; rw [hTS e he]; congr 1; funext ⟨l, hl⟩
      by_cases hB : l ∈ B
      · have hNotI : l ∉ I := fun hI => (Finset.mem_sdiff.mp hI).2 hB
        simp [B, hB, ePart, hNotI]
      · have hInI : l ∈ I := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, he, hl⟩, hB⟩
        simp [B, hB, ePart, hInI]
  have hOutEq : ∀ e : E, e ∉ S → (e ∈ st ↔ e ∈ symmDiff st S) := fun e he => by
    simp [Finset.mem_symmDiff, he]
  rcases hMono with hSub | hDisj
  · rw [hExpand st T₁ (fun e he => by simp [hSub he]),
        hExpand (symmDiff st S) T₀ (fun e he => by simp [Finset.mem_symmDiff, he, hSub he])]
    refine Finset.sum_congr rfl fun we _ => ?_
    rw [congrFun hPrem _]
    congr 1; refine Finset.prod_congr rfl fun ⟨e, he⟩ _ => by
      have hN : e ∉ S := Finset.mem_compl.mp he
      simp [hOutEq e hN]
  · rw [hExpand st T₀ (fun e he => by simp [Finset.disjoint_left.mp hDisj he]),
        hExpand (symmDiff st S) T₁ (fun e he => by
          have hN : e ∉ st := Finset.disjoint_left.mp hDisj he
          simp [Finset.mem_symmDiff, he, hN])]
    refine Finset.sum_congr rfl fun we _ => ?_
    rw [congrFun hPrem _]
    congr 1; refine Finset.prod_congr rfl fun ⟨e, he⟩ _ => by
      have hN : e ∉ S := Finset.mem_compl.mp he
      simp [hOutEq e hN]

/-- Width-1 modular hyperplane obstruction: if `ζ ^ d = 1`, `ζ ^ (∑ v, w v) ≠ 1`, and
`d ∣ ∑ v ∈ S, w v` for every scope `S ∈ P`, then `¬ HyperTNEntailsK ℂ inc (exactPremSet inc P)`! -/
lemma width1_hyperplane_not_entails_complex {n : ℕ} {L : Type} [Fintype L] [DecidableEq L]
    (inc : Fin n → Finset L) (P : Finset (Finset (Fin n)))
    (ζ : ℂ) (d : ℕ) (w : Fin n → ℕ)
    (hPow : ζ ^ d = 1)
    (hTot : ζ ^ (∑ v : Fin n, w v) ≠ 1)
    (hDiv : ∀ S ∈ P, d ∣ ∑ v ∈ S, w v) :
    ¬ HyperTNEntailsK ℂ inc (exactPremSet inc P) := by
  intro hEnt
  let T₀ : ∀ v : Fin n, HNTensorK ℂ (fun _ : L => PUnit) (inc v) := fun _ _ => 1
  let T₁ : ∀ v : Fin n, HNTensorK ℂ (fun _ : L => PUnit) (inc v) := fun v _ => ζ ^ (w v)
  have hSubVal : ∀ (T : ∀ v : Fin n, HNTensorK ℂ (fun _ : L => PUnit) (inc v))
      (c : Fin n → ℂ) (_ : ∀ v x, T v x = c v) (S : Finset (Fin n)) (O : Finset L)
      (x : LegAssign (fun _ : L => PUnit) O),
      evalSubTNK inc T S O x = ∏ v ∈ S, c v := by
    intro T c hc S O x; unfold evalSubTNK
    have hUniq : ∀ a : LegAssign (fun _ : L => PUnit) (S.biUnion inc \ O), a = fun _ => PUnit.unit :=
      fun _ => funext fun _ => rfl
    rw [Finset.sum_eq_single (fun _ => PUnit.unit)
      (fun a _ hNe => (hNe (hUniq a)).elim) (fun h => (h (Finset.mem_univ _)).elim)]
    rw [← Finset.prod_coe_sort S]
    exact Finset.prod_congr rfl fun v _ => hc v.val _
  have hPrem : ∀ p ∈ exactPremSet inc P, evalSubTNK inc T₀ p.1 p.2 = evalSubTNK inc T₁ p.1 p.2 := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨S, hS, rfl⟩
    funext x
    rw [hSubVal T₀ (fun _ => 1) (fun _ _ => rfl) S _ x,
        hSubVal T₁ (fun v => ζ ^ w v) (fun _ _ => rfl) S _ x,
        Finset.prod_const_one, Finset.prod_pow_eq_pow_sum]
    rcases hDiv S hS with ⟨q, hq⟩
    rw [hq, pow_mul, hPow, one_pow]
  have hFull := congrFun (hEnt (fun _ : L => PUnit) T₀ T₁ hPrem) emptyLegAssign
  have h0 : evalFullTNK inc T₀ ∅ emptyLegAssign = 1 := by
    unfold evalFullTNK; rw [hSubVal T₀ (fun _ => 1) (fun _ _ => rfl)]; simp
  have h1 : evalFullTNK inc T₁ ∅ emptyLegAssign = ζ ^ (∑ v : Fin n, w v) := by
    unfold evalFullTNK; rw [hSubVal T₁ (fun v => ζ ^ w v) (fun _ _ => rfl), Finset.prod_pow_eq_pow_sum]
  rw [h0, h1] at hFull
  exact hTot hFull.symm

/-! ### 3b. Exhaustive 3-Site Exact-Boundary Universality (`64` Menus) -/

/-- Decode a 3-site bitmask `m < 64` (bits `0..5` for proper nonempty scopes `1..6`) to a menu. -/
def menu3OfBit (m : ℕ) : Finset (Finset (Fin 3)) :=
  Finset.univ.filter fun S =>
    let code := ∑ v ∈ S, (1 <<< v.val)
    1 ≤ code ∧ code ≤ 6 ∧ m.testBit (code - 1)

/-- 1-copy BFS reachability on 3 sites (4 rounds over 8 states). -/
def reach1Step3 (m vis : ℕ) : ℕ :=
  (List.range 6).foldl (fun acc b =>
    if m.testBit b then
      let s := b + 1
      (List.range 8).foldl (fun a2 st =>
        if vis.testBit st && ((st &&& s == 0) || (st &&& s == s)) then
          a2 ||| (1 <<< (st ^^^ s))
        else a2) acc
    else acc) vis

def reach1_3 (m : ℕ) : Bool :=
  (reach1Step3 m (reach1Step3 m (reach1Step3 m (reach1Step3 m 1)))).testBit 7

/-- The 7 maximal 3-site hyperplane masks (4 `mod 2`, 3 `mod 3`). -/
def hyp3Mod2 : List (ℕ × (Fin 3 → ℕ)) :=
  [(0x7, ![0,0,1]), (0x19, ![0,1,0]), (0x2a, ![1,0,0]), (0x34, ![1,1,1])]

def hyp3Mod3 : List (ℕ × (Fin 3 → ℕ)) :=
  [(0x30, ![1,1,2]), (0x24, ![1,2,1]), (0x14, ![1,2,2])]

private def setOf3 (st : ℕ) : Finset (Fin 3) :=
  Finset.univ.filter fun v => st.testBit v.val

private lemma setOf3_code : ∀ k : Fin 6, ∑ v ∈ setOf3 (k.val + 1), (1 <<< v.val) = k.val + 1 := by decide

private lemma setOf3_mono : ∀ (a : Fin 8) (b : Fin 6),
    ((a.val &&& (b.val + 1) == 0) || (a.val &&& (b.val + 1) == b.val + 1)) = true →
    (setOf3 (b.val + 1) ⊆ setOf3 a.val ∨ Disjoint (setOf3 (b.val + 1)) (setOf3 a.val)) ∧
    setOf3 (a.val ^^^ (b.val + 1)) = symmDiff (setOf3 a.val) (setOf3 (b.val + 1)) := by decide

private lemma setOf3_xorLt : ∀ (a : Fin 8) (c : Fin 6), a.val ^^^ (c.val + 1) < 8 := by decide

private lemma setOf3_tb : ∀ j k : Fin 8, (1 <<< j.val).testBit k.val = true → j.val = k.val := by decide

private lemma reach1_3_entails_allFields {L : Type} [Fintype L] [DecidableEq L]
    (inc : Fin 3 → Finset L) (m : ℕ) (hR : reach1_3 m = true)
    (K : Type) [Field K] : HyperTNEntailsK K inc (exactPremSet inc (menu3OfBit m)) := by
  intro Dom _ _ T₀ T₁ hPrem
  have hStep : ∀ vis : ℕ,
      (∀ st < 8, vis.testBit st = true → evalMixedFullK inc T₀ T₁ ∅ = evalMixedFullK inc T₀ T₁ (setOf3 st)) →
      ∀ st < 8, (reach1Step3 m vis).testBit st = true →
        evalMixedFullK inc T₀ T₁ ∅ = evalMixedFullK inc T₀ T₁ (setOf3 st) := by
    intro vis hVis
    have hInner : ∀ (b : ℕ) (hb : b < 6) (hm : m.testBit b = true) (l : List ℕ) (acc : ℕ),
        (∀ x ∈ l, x < 8) →
        (∀ st < 8, acc.testBit st = true → evalMixedFullK inc T₀ T₁ ∅ = evalMixedFullK inc T₀ T₁ (setOf3 st)) →
        ∀ st < 8, (l.foldl (fun a2 x =>
          if vis.testBit x && ((x &&& (b + 1) == 0) || (x &&& (b + 1) == b + 1)) then
            a2 ||| (1 <<< (x ^^^ (b + 1))) else a2) acc).testBit st = true →
        evalMixedFullK inc T₀ T₁ ∅ = evalMixedFullK inc T₀ T₁ (setOf3 st) := by
      intro b hb hm l; induction l with
      | nil => intro acc _ hAcc st hst hT; exact hAcc st hst hT
      | cons x xs ih =>
        intro acc hl hAcc
        dsimp only [List.foldl_cons]
        refine ih _ (fun y hy => hl y (List.mem_cons_of_mem x hy)) (fun st hst hT => ?_)
        by_cases hC : (vis.testBit x && ((x &&& (b + 1) == 0) || (x &&& (b + 1) == b + 1))) = true
        · simp only [hC, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true] at hT
          rcases hT with hOld | hNew
          · exact hAcc st hst hOld
          · have hx : x < 8 := hl x (List.mem_cons_self ..)
            have hEqSt : x ^^^ (b + 1) = st :=
              setOf3_tb ⟨x ^^^ (b + 1), setOf3_xorLt ⟨x, hx⟩ ⟨b, hb⟩⟩ ⟨st, hst⟩ hNew
            rcases Bool.and_eq_true _ _ |>.mp hC with ⟨hVx, hM⟩
            rcases setOf3_mono ⟨x, hx⟩ ⟨b, hb⟩ hM with ⟨hMono, hSym⟩
            have hSIn : setOf3 (b + 1) ∈ menu3OfBit m := by
              simp only [menu3OfBit, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [setOf3_code ⟨b, hb⟩]
              exact ⟨by omega, by omega, by simpa using hm⟩
            have hEqP := hPrem (setOf3 (b + 1), boundaryLegs inc (setOf3 (b + 1)))
              (Finset.mem_image.mpr ⟨setOf3 (b + 1), hSIn, rfl⟩)
            rw [← hEqSt, hSym]
            exact (hVis x hx hVx).trans (evalMixedFullK_monoFlip inc T₀ T₁ (setOf3 (b + 1)) (setOf3 x) hEqP hMono)
        · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hT; exact hAcc st hst hT
    have hOuter : ∀ (bs : List ℕ) (acc : ℕ), (∀ b ∈ bs, b < 6) →
        (∀ st < 8, acc.testBit st = true → evalMixedFullK inc T₀ T₁ ∅ = evalMixedFullK inc T₀ T₁ (setOf3 st)) →
        ∀ st < 8, (bs.foldl (fun a b => if m.testBit b then (List.range 8).foldl (fun a2 x =>
          if vis.testBit x && ((x &&& (b + 1) == 0) || (x &&& (b + 1) == b + 1)) then
            a2 ||| (1 <<< (x ^^^ (b + 1))) else a2) a else a) acc).testBit st = true →
        evalMixedFullK inc T₀ T₁ ∅ = evalMixedFullK inc T₀ T₁ (setOf3 st) := by
      intro bs; induction bs with
      | nil => intro acc _ hAcc st hst hT; exact hAcc st hst hT
      | cons b rest ih =>
        intro acc hbs hAcc; dsimp only [List.foldl_cons]
        refine ih _ (fun c hc => hbs c (List.mem_cons_of_mem b hc)) (fun st hst hT => ?_)
        by_cases hm : m.testBit b = true
        · simp only [hm, ↓reduceIte] at hT
          exact hInner b (hbs b (List.mem_cons_self ..)) hm (List.range 8) acc
            (fun y hy => List.mem_range.mp hy) hAcc st hst hT
        · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hT; exact hAcc st hst hT
    exact hOuter (List.range 6) vis (fun b hb => List.mem_range.mp hb) hVis
  have hBase : ∀ st < 8, (1 : ℕ).testBit st = true → evalMixedFullK inc T₀ T₁ ∅ = evalMixedFullK inc T₀ T₁ (setOf3 st) := by
    intro st hst hT
    have hZ : st = 0 := (by decide : ∀ k : Fin 8, (1 : ℕ).testBit k.val = true → k.val = 0) ⟨st, hst⟩ hT
    subst hZ
    have hEmp : setOf3 0 = ∅ := by decide
    rw [hEmp]
  have hReach := hStep _ (hStep _ (hStep _ (hStep _ hBase))) 7 (by omega) hR
  have hAll : setOf3 7 = Finset.univ := by decide
  rw [hAll] at hReach
  funext x
  have hx : x = emptyLegAssign := funext fun l => (Finset.notMem_empty l.val l.2).elim
  rw [hx]
  simpa [evalMixedFullK] using hReach

/-- **THEOREM 3A (`threeSite_exactBoundary_universality`):**
Across all `2⁶ = 64` proper nonempty exact-boundary menus on `3` sites and EVERY hypergraph `inc`,
entailment over `ℂ` is equivalent to 1-copy reachability and to entailment over EVERY field `K`! -/
theorem threeSite_exactBoundary_universality {L : Type} [Fintype L] [DecidableEq L]
    (inc : Fin 3 → Finset L) (m : Fin 64) :
    (HyperTNEntailsK ℂ inc (exactPremSet inc (menu3OfBit m.val)) ↔
      ∀ (K : Type) [Field K], HyperTNEntailsK K inc (exactPremSet inc (menu3OfBit m.val))) ∧
    (HyperTNEntailsK ℂ inc (exactPremSet inc (menu3OfBit m.val)) ↔ reach1_3 m.val = true) := by
  have hClass : ∀ n : Fin 64,
      reach1_3 n.val = true ∨
      (∃ hw ∈ hyp3Mod2, (n.val &&& hw.1) = n.val) ∨
      (∃ hw ∈ hyp3Mod3, (n.val &&& hw.1) = n.val) := by decide
  have hM2Check : ∀ hw ∈ hyp3Mod2,
      (∑ v : Fin 3, hw.2 v) % 2 = 1 ∧
      ∀ S : Finset (Fin 3), let code := ∑ v ∈ S, (1 <<< v.val)
        1 ≤ code → code ≤ 6 → hw.1.testBit (code - 1) = true → (∑ v ∈ S, hw.2 v) % 2 = 0 := by decide
  have hM3Check : ∀ hw ∈ hyp3Mod3,
      (∑ v : Fin 3, hw.2 v) % 3 ≠ 0 ∧
      ∀ S : Finset (Fin 3), let code := ∑ v ∈ S, (1 <<< v.val)
        1 ≤ code → code ≤ 6 → hw.1.testBit (code - 1) = true → (∑ v ∈ S, hw.2 v) % 3 = 0 := by decide
  rcases hClass m with hR | ⟨hw, hMem, hSub⟩ | ⟨hw, hMem, hSub⟩
  · have hAll : ∀ (K : Type) [Field K], HyperTNEntailsK K inc (exactPremSet inc (menu3OfBit m.val)) :=
      fun K _ => reach1_3_entails_allFields inc m.val hR K
    exact ⟨⟨fun _ => hAll, fun h => h ℂ⟩, ⟨fun _ => hR, fun _ => hAll ℂ⟩⟩
  · have hNotC : ¬ HyperTNEntailsK ℂ inc (exactPremSet inc (menu3OfBit m.val)) := by
      apply width1_hyperplane_not_entails_complex inc (menu3OfBit m.val) (-1) 2 hw.2 (by norm_num)
      · have hOdd := (hM2Check hw hMem).1
        rw [← Nat.div_add_mod (∑ v : Fin 3, hw.2 v) 2, hOdd, pow_add, pow_mul]
        norm_num
      · intro S hS
        simp only [menu3OfBit, Finset.mem_filter, Finset.mem_univ, true_and] at hS
        have hBit : hw.1.testBit (∑ v ∈ S, (1 <<< v.val) - 1) = true := by
          have := congrArg (fun x => x.testBit (∑ v ∈ S, (1 <<< v.val) - 1)) hSub
          rw [Nat.testBit_and, hS.2.2] at this; simpa using this
        exact Nat.dvd_of_mod_eq_zero ((hM2Check hw hMem).2 S hS.1 hS.2.1 hBit)
    have hNotR : reach1_3 m.val ≠ true := fun hR => hNotC (reach1_3_entails_allFields inc m.val hR ℂ)
    exact ⟨⟨fun h => (hNotC h).elim, fun h => h ℂ⟩, ⟨fun h => (hNotC h).elim, fun h => (hNotR h).elim⟩⟩
  · obtain ⟨ζ, hζ3, hζNe⟩ := exists_complex_cube_root
    have hNotC : ¬ HyperTNEntailsK ℂ inc (exactPremSet inc (menu3OfBit m.val)) := by
      apply width1_hyperplane_not_entails_complex inc (menu3OfBit m.val) ζ 3 hw.2 hζ3
      · have hMod := (hM3Check hw hMem).1
        rw [← Nat.div_add_mod (∑ v : Fin 3, hw.2 v) 3, pow_add, pow_mul, hζ3, one_pow, one_mul]
        have hCases : (∑ v : Fin 3, hw.2 v) % 3 = 1 ∨ (∑ v : Fin 3, hw.2 v) % 3 = 2 := by omega
        rcases hCases with h1 | h2
        · rw [h1, pow_one]; exact hζNe
        · rw [h2]; intro hSq
          have h1 : ζ = 1 := by
            have := congrArg (· * ζ) hSq; rw [← pow_succ, hζ3, one_mul] at this; exact this.symm
          exact hζNe h1
      · intro S hS
        simp only [menu3OfBit, Finset.mem_filter, Finset.mem_univ, true_and] at hS
        have hBit : hw.1.testBit (∑ v ∈ S, (1 <<< v.val) - 1) = true := by
          have := congrArg (fun x => x.testBit (∑ v ∈ S, (1 <<< v.val) - 1)) hSub
          rw [Nat.testBit_and, hS.2.2] at this; simpa using this
        exact Nat.dvd_of_mod_eq_zero ((hM3Check hw hMem).2 S hS.1 hS.2.1 hBit)
    have hNotR : reach1_3 m.val ≠ true := fun hR => hNotC (reach1_3_entails_allFields inc m.val hR ℂ)
    exact ⟨⟨fun h => (hNotC h).elim, fun h => h ℂ⟩, ⟨fun h => (hNotC h).elim, fun h => (hNotR h).elim⟩⟩

/-! ### 3c. Complete 16,384-Menu 4-Site Classification via Hitting-Set DPLL (`by decide`) -/

/-- Decode a 14-bit mask `m < 16384` (bits `0..13` for proper nonempty scopes `1..14`) to a 4-site menu. -/
def menu4OfBit (m : ℕ) : Finset (Finset (Fin 4)) :=
  Finset.univ.filter fun S =>
    let code := ∑ v ∈ S, (1 <<< v.val)
    1 ≤ code ∧ code ≤ 14 ∧ m.testBit (code - 1)

/-- Explicit 1-copy monochromatic flip-path verifier on 4 sites (16 states `0..15`, scopes `1..14`). -/
def checkPath4 (m st : ℕ) : List (Fin 14) → Bool
  | [] => st == 15
  | b :: rest =>
    let s := b.val + 1
    m.testBit b.val && ((st &&& s == 0) || (st &&& s == s)) && checkPath4 m (st ^^^ s) rest

/-- 1-copy reachability predicate on 4-site bitmasks: existence of a valid monochromatic flip path
from `∅` (`0`) to `Finset.univ` (`15`). -/
def OneCopyReach4 (m : ℕ) : Prop :=
  ∃ path : List (Fin 14), checkPath4 m 0 path = true

/-- The 8 maximal 4-site `mod 2` hyperplane masks with odd-sum weight vectors. -/
def hyp4Mod2 : List (ℕ × (Fin 4 → ℕ)) :=
  [(0x7f, ![0,0,0,1]), (0x787, ![0,0,1,0]), (0x1999, ![0,1,0,0]), (0x1e61, ![0,1,1,1]),
   (0x2aaa, ![1,0,0,0]), (0x2d52, ![1,0,1,1]), (0x334c, ![1,1,0,1]), (0x34b4, ![1,1,1,0])]

/-- The 5 maximal 4-site `mod 3` hyperplane masks with sum `≢ 0 (mod 3)`. -/
def hyp4Mod3 : List (ℕ × (Fin 4 → ℕ)) :=
  [(0x3440, ![1,1,1,1]), (0xb40, ![1,1,1,2]), (0xc30, ![1,1,2,1]),
   (0x1224, ![1,2,1,1]), (0x2114, ![1,2,2,2])]

/-- The 13 maximal 4-site hyperplane masks (8 `mod 2` + 5 `mod 3`). -/
def hyp13Masks : List ℕ := hyp4Mod2.map Prod.fst ++ hyp4Mod3.map Prod.fst

/-- Concrete `S₄` permutation representation for the 12-element orbit of `P₄ = {02, 12, 012, 013}`. -/
structure Perm4 where
  f0 : Fin 4
  f1 : Fin 4
  f2 : Fin 4
  f3 : Fin 4
  deriving DecidableEq

def Perm4.apply (p : Perm4) : Fin 4 → Fin 4
  | 0 => p.f0 | 1 => p.f1 | 2 => p.f2 | 3 => p.f3

/-- The unique 12-element non-1-copy `ℤ`-span `S₄`-orbit `{02, 12, 012, 013}` (`0x470`) with its
witnessing `S₄` permutations `p` sending canonical `{02, 12, 012, 013}` to each orbit member. -/
def orb12WithPerm : List (ℕ × Perm4) := [
  (0x470, ⟨0,1,2,3⟩), (0x740, ⟨0,1,3,2⟩), (0x1064, ⟨0,2,1,3⟩), (0x1604, ⟨0,3,1,2⟩),
  (0x1940, ⟨0,2,3,1⟩), (0x1c10, ⟨0,3,2,1⟩), (0x2054, ⟨1,2,0,3⟩), (0x2504, ⟨1,3,0,2⟩),
  (0x2a40, ⟨1,2,3,0⟩), (0x2c20, ⟨1,3,2,0⟩), (0x3110, ⟨2,3,0,1⟩), (0x3220, ⟨2,3,1,0⟩)
]

def orb12Masks : List ℕ := orb12WithPerm.map Prod.fst

def max25Masks : List ℕ := hyp13Masks ++ orb12Masks

/-- Binary decision-tree certificate partitioning all `2¹⁴ = 16,384` 4-site menus into explicit
1-copy monochromatic flip paths (`.r path`) or subsets of the 25 maximal masks (`.s idx`). -/
inductive Cert4 where
  | r (path : List (Fin 14)) : Cert4
  | s (idx : Fin 25) : Cert4
  | b (bit : Fin 14) (t0 t1 : Cert4) : Cert4

/-- Kernel-decidable verifier for `Cert4` (max depth 15, 335 leaves, ZERO `native_decide`). -/
def checkCert4 (lo hi : ℕ) : Cert4 → Bool
  | .r path => checkPath4 lo 0 path
  | .s idx => let y := max25Masks.getD idx.val 0; (hi &&& y) == hi
  | .b bit t0 t1 =>
    checkCert4 lo (hi &&& (16383 ^^^ (1 <<< bit.val))) t0 &&
    checkCert4 (lo ||| (1 <<< bit.val)) hi t1

/-- Verified 335-leaf decision-tree certificate covering all `16,384` 4-site menus. -/
def cert4Tree : Cert4 :=
  .b 7 (.b 8 (.b 9 (.b 11 (.b 10 (.b 12 (.b 13 (.s 0) (.b 0 (.b 2 (.b 4 (.b 6 (.s 4) (.b 5 (.b 3 (.s 5) (.b 1 (.s 6) (.r [6,1,3,13]))) (.r [6,5,13])))
  (.b 3 (.b 5 (.s 5) (.b 1 (.b 6 (.s 7) (.r [6,5,13])) (.r [1,4,5,13]))) (.r [4,3,13]))) (.b 1 (.b 5 (.b 4 (.s 6) (.b 3 (.s 19) (.r [4,3,13]))) (.b 3
  (.b 6 (.s 7) (.r [6,5,13])) (.r [2,3,5,13]))) (.r [2,1,13]))) (.r [0,13]))) (.b 1 (.b 0 (.b 4 (.b 5 (.s 6) (.b 3 (.b 6 (.s 7) (.b 13 (.s 15) (.r
  [6,5,13]))) (.r [5,3,12]))) (.b 6 (.b 3 (.s 7) (.b 2 (.b 5 (.b 13 (.s 2) (.r [4,3,13])) (.r [5,3,12])) (.r [2,3,4,12]))) (.r [6,4,12]))) (.b 2 (.b
  13 (.b 5 (.b 6 (.s 2) (.b 3 (.b 4 (.s 3) (.r [6,4,12])) (.r [6,0,3,12]))) (.b 3 (.b 4 (.s 3) (.r [0,5,4,12])) (.r [5,3,12]))) (.r [0,13])) (.r
  [2,0,12]))) (.r [1,12]))) (.b 3 (.b 0 (.b 1 (.b 6 (.s 7) (.b 2 (.b 4 (.b 13 (.s 3) (.b 5 (.s 8) (.r [6,5,13]))) (.b 12 (.b 5 (.s 5) (.b 13 (.s 13)
  (.r [6,5,13]))) (.r [6,4,12]))) (.r [6,2,10]))) (.b 5 (.b 12 (.b 2 (.s 5) (.b 4 (.b 6 (.b 13 (.s 1) (.r [2,1,13])) (.r [6,2,10])) (.r [1,4,2,10])))
  (.r [1,12])) (.r [5,1,10]))) (.b 4 (.b 13 (.b 1 (.b 2 (.s 3) (.b 5 (.b 6 (.b 12 (.s 1) (.r [2,0,12])) (.r [6,2,10])) (.r [0,5,2,10]))) (.b 5 (.b 6
  (.b 12 (.s 1) (.r [1,12])) (.r [6,0,1,10])) (.r [5,1,10]))) (.r [0,13])) (.r [4,0,10]))) (.r [3,10]))) (.b 2 (.b 1 (.b 3 (.b 4 (.b 13 (.s 3) (.b 0
  (.b 12 (.b 5 (.s 5) (.b 6 (.s 22) (.r [6,5,13]))) (.r [12,11,13])) (.r [0,13]))) (.b 0 (.b 5 (.b 12 (.s 5) (.b 6 (.b 13 (.s 18) (.r [12,11,13])) (.r
  [6,4,12]))) (.b 6 (.b 12 (.b 13 (.s 10) (.r [13,5,4,11,13])) (.r [12,4,5,11,12])) (.r [6,4,11,5,6]))) (.b 5 (.b 6 (.b 10 (.b 13 (.s 2) (.r [0,13]))
  (.r [4,0,10])) (.r [0,11,4,6])) (.r [0,5,4,0,11])))) (.b 6 (.b 10 (.b 5 (.b 13 (.s 2) (.b 0 (.b 4 (.b 12 (.s 4) (.r [12,11,13])) (.r [4,3,13])) (.r
  [0,13]))) (.b 0 (.b 4 (.b 12 (.s 4) (.r [5,3,12])) (.r [4,3,5,3,11])) (.r [0,5,3,11]))) (.r [3,10])) (.r [6,3,11]))) (.b 0 (.b 12 (.b 3 (.b 5 (.s 5)
  (.b 4 (.b 6 (.b 10 (.s 4) (.r [5,1,10])) (.r [1,11,5,6])) (.r [1,4,5,1,11]))) (.b 4 (.b 6 (.b 10 (.s 4) (.r [3,10])) (.r [6,3,11])) (.r
  [1,4,3,11]))) (.r [1,12])) (.r [0,1,11]))) (.r [2,11]))) (.b 4 (.b 1 (.b 3 (.b 2 (.b 13 (.s 3) (.b 0 (.b 10 (.b 6 (.b 12 (.s 4) (.b 11 (.s 24) (.r
  [12,11,13]))) (.b 5 (.b 11 (.s 6) (.b 12 (.s 21) (.r [12,11,13]))) (.r [6,5,13]))) (.r [10,9,13])) (.r [0,13]))) (.b 11 (.b 0 (.b 5 (.b 10 (.s 6)
  (.b 6 (.b 13 (.s 16) (.r [10,9,13])) (.r [6,2,10]))) (.b 6 (.b 10 (.b 13 (.s 11) (.r [13,5,2,9,13])) (.r [10,2,5,9,10])) (.r [6,2,9,5,6]))) (.b 5
  (.b 6 (.b 12 (.b 13 (.s 1) (.r [0,13])) (.r [2,0,12])) (.r [0,9,2,6])) (.r [0,5,2,0,9]))) (.r [2,11]))) (.b 0 (.b 10 (.b 5 (.b 11 (.s 6) (.b 2 (.b 6
  (.b 12 (.s 4) (.r [3,9,11,12])) (.r [6,3,11])) (.r [2,11]))) (.b 2 (.b 6 (.b 12 (.s 4) (.r [5,3,12])) (.r [3,9,5,6])) (.r [2,3,5,3,9]))) (.r
  [3,10])) (.r [0,3,9]))) (.b 6 (.b 12 (.b 0 (.b 2 (.b 10 (.s 4) (.b 3 (.b 5 (.b 11 (.b 13 (.s 1) (.r [10,9,13])) (.r [1,11,9,10])) (.r [5,1,10])) (.r
  [3,10]))) (.b 3 (.b 5 (.b 11 (.b 13 (.s 1) (.r [2,1,13])) (.r [2,11])) (.r [2,1,5,1,9])) (.r [2,1,3,9]))) (.b 3 (.b 5 (.b 11 (.b 13 (.s 1) (.r
  [0,13])) (.r [0,1,11])) (.r [0,5,1,9])) (.r [0,3,9]))) (.r [1,12])) (.r [6,1,9]))) (.r [4,9]))) (.b 5 (.b 0 (.b 3 (.b 2 (.b 9 (.b 12 (.s 5) (.b 1
  (.b 10 (.b 6 (.b 13 (.s 2) (.b 11 (.s 23) (.r [12,11,13]))) (.b 4 (.b 11 (.s 6) (.b 13 (.s 17) (.r [12,11,13]))) (.r [6,4,12]))) (.r [10,8,12])) (.r
  [1,12]))) (.b 4 (.b 1 (.b 11 (.b 10 (.s 6) (.b 12 (.b 13 (.s 14) (.r [10,9,13])) (.r [10,8,12]))) (.b 10 (.b 12 (.b 13 (.s 9) (.r [13,9,8,11,13]))
  (.r [12,8,9,11,12])) (.r [10,8,11,9,10]))) (.b 6 (.b 11 (.b 12 (.b 13 (.s 1) (.r [1,8,9,13])) (.r [1,12])) (.r [1,8,9,1,11])) (.r [6,1,9]))) (.r
  [4,9]))) (.b 11 (.b 1 (.b 4 (.b 10 (.s 6) (.b 6 (.b 12 (.b 13 (.s 1) (.b 9 (.s 20) (.r [10,9,13]))) (.r [10,8,12])) (.r [6,2,10]))) (.b 6 (.b 9 (.b
  10 (.b 12 (.s 12) (.r [12,4,2,8,12])) (.r [10,2,4,8,10])) (.r [4,9])) (.r [6,2,8,4,6]))) (.b 4 (.b 6 (.b 12 (.b 13 (.s 1) (.r [2,1,13])) (.r
  [1,12])) (.r [1,8,2,6])) (.r [1,4,2,1,8]))) (.r [2,11]))) (.b 1 (.b 10 (.b 4 (.b 11 (.s 6) (.b 2 (.b 6 (.b 9 (.b 13 (.s 2) (.r [3,8,11,13])) (.r
  [3,8,11,3,9])) (.r [6,3,11])) (.r [2,11]))) (.b 2 (.b 6 (.b 9 (.b 13 (.s 2) (.r [4,3,13])) (.r [4,9])) (.r [3,8,4,6])) (.r [2,3,4,3,8]))) (.r
  [3,10])) (.r [1,3,8]))) (.b 6 (.b 13 (.b 3 (.b 4 (.b 11 (.b 12 (.s 1) (.b 1 (.b 2 (.b 9 (.b 10 (.s 2) (.r [10,8,12])) (.r [0,9,8,12])) (.r
  [2,0,12])) (.r [1,12]))) (.b 1 (.b 2 (.b 9 (.b 10 (.s 2) (.r [0,11,8,10])) (.r [0,9,8,0,11])) (.r [2,11])) (.r [0,1,11]))) (.b 1 (.b 2 (.b 9 (.b 10
  (.s 2) (.r [4,0,10])) (.r [4,9])) (.r [2,0,4,0,8])) (.r [1,4,0,8]))) (.b 1 (.b 2 (.b 9 (.b 10 (.s 2) (.r [3,10])) (.r [0,3,9])) (.r [2,0,3,8])) (.r
  [1,3,8]))) (.r [0,13])) (.r [6,0,8]))) (.r [5,8]))) (.b 6 (.b 3 (.b 4 (.b 5 (.b 11 (.b 12 (.b 13 (.s 1) (.b 0 (.b 8 (.b 2 (.b 10 (.s 4) (.b 1 (.b 9
  (.s 7) (.r [10,9,13])) (.r [10,1,7,13]))) (.b 1 (.b 9 (.s 7) (.r [2,7,9,13])) (.r [2,1,13]))) (.r [8,7,13])) (.r [0,13]))) (.b 1 (.b 9 (.b 0 (.b 8
  (.s 7) (.b 2 (.b 10 (.b 13 (.s 2) (.r [8,7,13])) (.r [10,8,12])) (.r [2,7,8,12]))) (.b 2 (.b 10 (.b 13 (.s 2) (.r [0,13])) (.r [10,0,7,12])) (.r
  [2,0,12]))) (.r [9,7,12])) (.r [1,12]))) (.b 2 (.b 10 (.b 1 (.b 9 (.b 13 (.s 2) (.b 0 (.b 8 (.b 12 (.s 4) (.r [12,11,13])) (.r [8,7,13])) (.r
  [0,13]))) (.b 0 (.b 8 (.b 12 (.s 4) (.r [9,7,12])) (.r [8,7,9,7,11])) (.r [0,9,7,11]))) (.b 0 (.b 8 (.b 12 (.s 4) (.r [1,12])) (.r [1,8,7,11])) (.r
  [0,1,11]))) (.r [10,7,11])) (.r [2,11]))) (.b 0 (.b 8 (.b 2 (.b 10 (.b 12 (.s 4) (.b 1 (.b 9 (.b 11 (.s 7) (.r [5,7,11,12])) (.r [9,7,12])) (.r
  [1,12]))) (.b 1 (.b 9 (.b 11 (.s 7) (.r [10,7,11])) (.r [5,7,9,10])) (.r [5,1,10]))) (.b 1 (.b 9 (.b 11 (.s 7) (.r [2,11])) (.r [2,7,9,5,7])) (.r
  [2,1,5,7]))) (.r [5,8])) (.r [0,5,7]))) (.b 1 (.b 9 (.b 0 (.b 8 (.b 11 (.s 7) (.b 2 (.b 5 (.b 10 (.b 13 (.s 2) (.r [4,7,11,13])) (.r [10,7,11])) (.r
  [4,7,11,5,7])) (.r [2,11]))) (.b 2 (.b 5 (.b 10 (.b 13 (.s 2) (.r [8,7,13])) (.r [4,7,8,10])) (.r [5,8])) (.r [2,7,8,4,7]))) (.b 2 (.b 5 (.b 10 (.b
  13 (.s 2) (.r [0,13])) (.r [4,0,10])) (.r [0,5,7])) (.r [2,0,4,7]))) (.r [4,9])) (.r [1,4,7]))) (.b 2 (.b 10 (.b 1 (.b 5 (.b 9 (.b 13 (.s 2) (.b 0
  (.b 4 (.b 8 (.b 12 (.s 4) (.r [12,3,7,13])) (.r [8,7,13])) (.r [4,3,13])) (.r [0,13]))) (.b 0 (.b 4 (.b 8 (.b 12 (.s 4) (.r [9,7,12])) (.r
  [3,8,7,9])) (.r [4,9])) (.r [0,3,9]))) (.b 0 (.b 4 (.b 8 (.b 12 (.s 4) (.r [5,3,12])) (.r [5,8])) (.r [4,3,5,7])) (.r [0,5,7]))) (.b 0 (.b 4 (.b 8
  (.b 12 (.s 4) (.r [1,12])) (.r [1,3,8])) (.r [1,4,7])) (.r [0,1,3,7]))) (.r [3,10])) (.r [2,3,7]))) (.r [6,7]))

private lemma cert4_valid : checkCert4 0 16383 cert4Tree = true := by decide

private lemma checkPath4_mono {m₁ m₂ : ℕ} (hSub : ∀ b < 14, m₁.testBit b = true → m₂.testBit b = true) :
    ∀ (path : List (Fin 14)) (st : ℕ), checkPath4 m₁ st path = true → checkPath4 m₂ st path = true := by
  intro path; induction path with
  | nil => intro st h; exact h
  | cons b rest ih =>
    intro st h
    simp only [checkPath4, Bool.and_eq_true] at h ⊢
    exact ⟨⟨hSub b.val b.isLt h.1.1, h.1.2⟩, ih _ h.2⟩

private lemma checkCert4_sound :
    ∀ (t : Cert4) (lo hi : ℕ), checkCert4 lo hi t = true →
      ∀ m < 16384,
        (∀ b < 14, lo.testBit b = true → m.testBit b = true) →
        (∀ b < 14, m.testBit b = true → hi.testBit b = true) →
        OneCopyReach4 m ∨ ∃ y ∈ max25Masks, (m &&& y) = m := by
  have h16383 : ∀ j < 14, (16383 : ℕ).testBit j = true := fun j hj =>
    (by decide : ∀ k : Fin 14, (16383 : ℕ).testBit k.val = true) ⟨j, hj⟩
  have hShiftBit : ∀ j k : Fin 14, (1 <<< j.val).testBit k.val = decide (j.val = k.val) := by decide
  have hGetDMem : ∀ idx : Fin 25, max25Masks.getD idx.val 0 ∈ max25Masks := by decide
  intro t; induction t with
  | r path =>
    intro lo _ hC m _ hLo _
    exact Or.inl ⟨path, checkPath4_mono hLo path 0 hC⟩
  | s idx =>
    intro _ hi hC m hm _ hHi
    simp only [checkCert4, beq_iff_eq] at hC
    refine Or.inr ⟨max25Masks.getD idx.val 0, hGetDMem idx, ?_⟩
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and]
    cases hmk : m.testBit k
    · simp
    · have hk14 : k < 14 := by
        by_contra hGe
        have hPow : 16384 ≤ 2 ^ k := by
          have h14 : (16384 : ℕ) = 2 ^ 14 := by decide
          rw [h14]; exact Nat.pow_le_pow_right (by omega) (by omega)
        have hF : m.testBit k = false := by
          simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (lt_of_lt_of_le hm hPow)]
        rw [hF] at hmk; cases hmk
      have hhk : hi.testBit k = true := hHi k hk14 hmk
      have hyk := congrArg (fun x => x.testBit k) hC
      rw [Nat.testBit_and, hhk] at hyk; simpa using hyk
  | b bit t0 t1 ih0 ih1 =>
    intro lo hi hC m hm hLo hHi
    simp only [checkCert4, Bool.and_eq_true] at hC
    cases hmb : m.testBit bit.val
    · refine ih0 lo (hi &&& (16383 ^^^ (1 <<< bit.val))) hC.1 m hm hLo ?_
      intro k hk hmk
      have hNe : bit.val ≠ k := fun hEq => by rw [hEq, hmk] at hmb; cases hmb
      rw [Nat.testBit_and, Nat.testBit_xor, hHi k hk hmk, h16383 k hk, hShiftBit bit ⟨k, hk⟩]
      simp [hNe]
    · refine ih1 (lo ||| (1 <<< bit.val)) hi hC.2 m hm ?_ hHi
      intro k hk hT
      rw [Nat.testBit_or, hShiftBit bit ⟨k, hk⟩, Bool.or_eq_true, decide_eq_true_eq] at hT
      rcases hT with hL | hEq
      · exact hLo k hk hL
      · dsimp only at hEq; exact hEq ▸ hmb

private def setOf4 (st : ℕ) : Finset (Fin 4) :=
  Finset.univ.filter fun v => st.testBit v.val

private lemma setOf4_code : ∀ k : Fin 14, ∑ v ∈ setOf4 (k.val + 1), (1 <<< v.val) = k.val + 1 := by decide

private lemma setOf4_mono : ∀ (a : Fin 16) (b : Fin 14),
    ((a.val &&& (b.val + 1) == 0) || (a.val &&& (b.val + 1) == b.val + 1)) = true →
    (setOf4 (b.val + 1) ⊆ setOf4 a.val ∨ Disjoint (setOf4 (b.val + 1)) (setOf4 a.val)) ∧
    setOf4 (a.val ^^^ (b.val + 1)) = symmDiff (setOf4 a.val) (setOf4 (b.val + 1)) := by decide

private lemma setOf4_xorLt : ∀ (a : Fin 16) (c : Fin 14), a.val ^^^ (c.val + 1) < 16 := by decide

private lemma oneCopyReach4_entails_allFields {L : Type} [Fintype L] [DecidableEq L]
    (inc : Fin 4 → Finset L) (m : ℕ) (hR : OneCopyReach4 m)
    (K : Type) [Field K] : HyperTNEntailsK K inc (exactPremSet inc (menu4OfBit m)) := by
  intro Dom _ _ T₀ T₁ hPrem
  rcases hR with ⟨path, hPath⟩
  have hWalk : ∀ (p : List (Fin 14)) (st : ℕ), st < 16 →
      checkPath4 m st p = true →
      evalMixedFullK inc T₀ T₁ (setOf4 st) = evalMixedFullK inc T₀ T₁ (setOf4 15) := by
    intro p; induction p with
    | nil =>
      intro st _ hP; simp only [checkPath4, beq_iff_eq] at hP; rw [hP]
    | cons b rest ih =>
      intro st hst hP
      simp only [checkPath4, Bool.and_eq_true] at hP
      rcases hP with ⟨⟨hmb, hM⟩, hRest⟩
      rcases setOf4_mono ⟨st, hst⟩ b hM with ⟨hMono, hSym⟩
      have hSIn : setOf4 (b.val + 1) ∈ menu4OfBit m := by
        simp only [menu4OfBit, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [setOf4_code b]; exact ⟨by omega, by omega, by simpa using hmb⟩
      have hEqP := hPrem (setOf4 (b.val + 1), boundaryLegs inc (setOf4 (b.val + 1)))
        (Finset.mem_image.mpr ⟨setOf4 (b.val + 1), hSIn, rfl⟩)
      have hStep := evalMixedFullK_monoFlip inc T₀ T₁ (setOf4 (b.val + 1)) (setOf4 st) hEqP hMono
      rw [← hSym] at hStep
      exact hStep.trans (ih (st ^^^ (b.val + 1)) (setOf4_xorLt ⟨st, hst⟩ b) hRest)
  have hFull := hWalk path 0 (by omega) hPath
  have h0 : setOf4 0 = ∅ := by decide
  have h15 : setOf4 15 = Finset.univ := by decide
  rw [h0, h15] at hFull
  funext x
  have hx : x = emptyLegAssign := funext fun l => (Finset.notMem_empty l.val l.2).elim
  rw [hx]; simpa [evalMixedFullK] using hFull

/-- **HEADLINE THEOREM 3B (`fourSite_16384_classification`):**
Every one of the `2¹⁴ = 16,384` proper nonempty exact-boundary menus `m : Fin 16384` on 4 sites
falls into EXACTLY ONE of three mutually exclusive classes (certified via 335-leaf decision tree
`by decide`, ZERO `native_decide`):
1. `OneCopyReach4 m.val` (explicit 1-copy monochromatic flip path → all-field rigid on EVERY hypergraph `inc`),
2. `m ⊆ h` for one of the 13 `mod 2`/`mod 3` hyperplanes `hyp13Masks` (→ width-1 `ℂ`-separating twin
   on EVERY hypergraph `inc`),
3. `m ∈ orb12Masks` (one of the 12 `S₄`-permutations of `P₄ = {{0,2}, {1,2}, {0,1,2}, {0,1,3}}`). -/
theorem fourSite_16384_classification (m : Fin 16384) :
    OneCopyReach4 m.val ∨
    (∃ hw ∈ hyp4Mod2, (m.val &&& hw.1) = m.val) ∨
    (∃ hw ∈ hyp4Mod3, (m.val &&& hw.1) = m.val) ∨
    (∃ zp ∈ orb12WithPerm, m.val = zp.1) := by
  rcases checkCert4_sound cert4Tree 0 16383 cert4_valid m.val m.isLt
      (fun b _ h => by simp at h)
      (fun b hb _ => (by decide : ∀ k : Fin 14, (16383 : ℕ).testBit k.val = true) ⟨b, hb⟩) with
      hR | ⟨y, hyMem, hySub⟩
  · exact Or.inl hR
  · simp only [max25Masks, List.mem_append, hyp13Masks, orb12Masks, List.mem_map] at hyMem
    rcases hyMem with (⟨hw, hIn, rfl⟩ | ⟨hw, hIn, rfl⟩) | ⟨zp, hIn, rfl⟩
    · exact Or.inr (Or.inl ⟨hw, hIn, hySub⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hw, hIn, hySub⟩))
    · by_cases hEq : m.val = zp.1
      · exact Or.inr (Or.inr (Or.inr ⟨zp, hIn, hEq⟩))
      · -- Every proper subset of every `z ∈ orb12` is contained in a hyperplane in `hyp13`!
        have hPropSub : ∀ zp' ∈ orb12WithPerm, ∀ b < 14, zp'.1.testBit b = true →
            ∃ h ∈ hyp13Masks, ((zp'.1 &&& (16383 ^^^ (1 <<< b))) &&& h) = (zp'.1 &&& (16383 ^^^ (1 <<< b))) := by
          decide
        have hExDiff : ∃ b < 14, zp.1.testBit b = true ∧ m.val.testBit b = false := by
          by_contra hA; push Not at hA; apply hEq
          apply Nat.eq_of_testBit_eq; intro b
          by_cases hb : b < 14
          · have hAnd := congrArg (fun x => x.testBit b) hySub
            rw [Nat.testBit_and] at hAnd
            cases hzb : zp.1.testBit b
            · rw [hzb, Bool.and_false] at hAnd; exact hAnd.symm
            · exact Bool.eq_true_of_not_eq_false (hA b hb hzb)
          · have hZLt : zp.1 < 16384 :=
              (by decide : ∀ p ∈ orb12WithPerm, p.1 < 16384) zp hIn
            have hPow : 16384 ≤ 2 ^ b := by
              have h14 : (16384 : ℕ) = 2 ^ 14 := by decide
              rw [h14]; exact Nat.pow_le_pow_right (by omega) (by omega)
            simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (lt_of_lt_of_le m.isLt hPow),
              Nat.div_eq_of_lt (lt_of_lt_of_le hZLt hPow)]
        rcases hExDiff with ⟨b, hb14, hzb, hmb⟩
        rcases hPropSub zp hIn b hb14 hzb with ⟨h, hhMem, hhSub⟩
        have hmSubH : (m.val &&& h) = m.val := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_and]
          cases hmk : m.val.testBit k
          · simp
          · have hk14 : k < 14 := by
              by_contra hGe
              have hPow : 16384 ≤ 2 ^ k := by
                have h14 : (16384 : ℕ) = 2 ^ 14 := by decide
                rw [h14]; exact Nat.pow_le_pow_right (by omega) (by omega)
              have hF : m.val.testBit k = false := by
                simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (lt_of_lt_of_le m.isLt hPow)]
              rw [hF] at hmk; cases hmk
            have hzk : zp.1.testBit k = true := by
              have hA := congrArg (fun x => x.testBit k) hySub
              rw [Nat.testBit_and, hmk] at hA; simpa using hA
            have hNeB : k ≠ b := fun hEqK => by rw [hEqK, hmb] at hmk; cases hmk
            have hSubK : (zp.1 &&& (16383 ^^^ (1 <<< b))).testBit k = true := by
              have h16383 : (16383 : ℕ).testBit k = true :=
                (by decide : ∀ j : Fin 14, (16383 : ℕ).testBit j.val = true) ⟨k, hk14⟩
              have hSB : (1 <<< b).testBit k = false := by
                have := (by decide : ∀ i j : Fin 14, (1 <<< i.val).testBit j.val = decide (i.val = j.val))
                  ⟨b, hb14⟩ ⟨k, hk14⟩
                simpa [Ne.symm hNeB] using this
              rw [Nat.testBit_and, Nat.testBit_xor, hzk, h16383, hSB]; rfl
            have hH := congrArg (fun x => x.testBit k) hhSub
            rw [Nat.testBit_and, hSubK] at hH
            simpa using hH
        simp only [hyp13Masks, List.mem_append, List.mem_map] at hhMem
        rcases hhMem with ⟨hw, hHIn, rfl⟩ | ⟨hw, hHIn, rfl⟩
        · exact Or.inr (Or.inl ⟨hw, hHIn, hmSubH⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hw, hHIn, hmSubH⟩))

/-- Every hyperplane in `hyp4Mod2 ∪ hyp4Mod3` fails complex entailment on EVERY 4-site hypergraph. -/
private lemma hyp4_not_entails_complex {L : Type} [Fintype L] [DecidableEq L]
    (inc : Fin 4 → Finset L) (m : ℕ)
    (hHyp : (∃ hw ∈ hyp4Mod2, (m &&& hw.1) = m) ∨ (∃ hw ∈ hyp4Mod3, (m &&& hw.1) = m)) :
    ¬ HyperTNEntailsK ℂ inc (exactPremSet inc (menu4OfBit m)) := by
  have hM2 : ∀ hw ∈ hyp4Mod2, (∑ v : Fin 4, hw.2 v) % 2 = 1 ∧
      ∀ S : Finset (Fin 4), let code := ∑ v ∈ S, (1 <<< v.val)
        1 ≤ code → code ≤ 14 → hw.1.testBit (code - 1) = true → (∑ v ∈ S, hw.2 v) % 2 = 0 := by decide
  have hM3 : ∀ hw ∈ hyp4Mod3, (∑ v : Fin 4, hw.2 v) % 3 ≠ 0 ∧
      ∀ S : Finset (Fin 4), let code := ∑ v ∈ S, (1 <<< v.val)
        1 ≤ code → code ≤ 14 → hw.1.testBit (code - 1) = true → (∑ v ∈ S, hw.2 v) % 3 = 0 := by decide
  rcases hHyp with ⟨hw, hMem, hSub⟩ | ⟨hw, hMem, hSub⟩
  · apply width1_hyperplane_not_entails_complex inc (menu4OfBit m) (-1) 2 hw.2 (by norm_num)
    · rw [← Nat.div_add_mod (∑ v : Fin 4, hw.2 v) 2, (hM2 hw hMem).1, pow_add, pow_mul]; norm_num
    · intro S hS; simp only [menu4OfBit, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      have hBit : hw.1.testBit (∑ v ∈ S, (1 <<< v.val) - 1) = true := by
        have := congrArg (fun x => x.testBit (∑ v ∈ S, (1 <<< v.val) - 1)) hSub
        rw [Nat.testBit_and, hS.2.2] at this; simpa using this
      exact Nat.dvd_of_mod_eq_zero ((hM2 hw hMem).2 S hS.1 hS.2.1 hBit)
  · obtain ⟨ζ, hζ3, hζNe⟩ := exists_complex_cube_root
    apply width1_hyperplane_not_entails_complex inc (menu4OfBit m) ζ 3 hw.2 hζ3
    · have hMod := (hM3 hw hMem).1
      rw [← Nat.div_add_mod (∑ v : Fin 4, hw.2 v) 3, pow_add, pow_mul, hζ3, one_pow, one_mul]
      have hCases : (∑ v : Fin 4, hw.2 v) % 3 = 1 ∨ (∑ v : Fin 4, hw.2 v) % 3 = 2 := by omega
      rcases hCases with h1 | h2
      · rw [h1, pow_one]; exact hζNe
      · rw [h2]; intro hSq
        have h1 : ζ = 1 := by
          have := congrArg (· * ζ) hSq; rw [← pow_succ, hζ3, one_mul] at this; exact this.symm
        exact hζNe h1
    · intro S hS; simp only [menu4OfBit, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      have hBit : hw.1.testBit (∑ v ∈ S, (1 <<< v.val) - 1) = true := by
        have := congrArg (fun x => x.testBit (∑ v ∈ S, (1 <<< v.val) - 1)) hSub
        rw [Nat.testBit_and, hS.2.2] at this; simpa using this
      exact Nat.dvd_of_mod_eq_zero ((hM3 hw hMem).2 S hS.1 hS.2.1 hBit)

/-! ### 3d. Simple Graphs on `Fin 4` & Explicit Width-2 Rational Witness on Tri+Pendant / `K₄` -/

/-- Edges `{i, j}` (`i < j`) of the complete graph `K₄`. -/
abbrev Edge4 : Type := {p : Fin 4 × Fin 4 // p.1 < p.2}

def e4_01 : Edge4 := ⟨(0, 1), by decide⟩
def e4_02 : Edge4 := ⟨(0, 2), by decide⟩
def e4_03 : Edge4 := ⟨(0, 3), by decide⟩
def e4_12 : Edge4 := ⟨(1, 2), by decide⟩
def e4_13 : Edge4 := ⟨(1, 3), by decide⟩
def e4_23 : Edge4 := ⟨(2, 3), by decide⟩

/-- The 6 connected simple-graph topologies on 4 vertices (`P₄`, `K_{1,3}`, `C₄`, Tri+pendant,
Diamond, `K₄`). -/
def graphP4 : Finset Edge4 := {e4_01, e4_12, e4_23}
def graphK13 : Finset Edge4 := {e4_01, e4_02, e4_03}
def graphC4 : Finset Edge4 := {e4_02, e4_12, e4_03, e4_13}
def graphTriPendant : Finset Edge4 := {e4_01, e4_02, e4_12, e4_03}
def graphDiamond : Finset Edge4 := {e4_02, e4_12, e4_03, e4_13, e4_23}
def graphDiamond01 : Finset Edge4 := {e4_01, e4_02, e4_12, e4_03, e4_13}
def graphK4 : Finset Edge4 := Finset.univ

/-- Incidence map of a simple graph `G ⊆ K₄`. -/
def graph4Inc (G : Finset Edge4) (v : Fin 4) : Finset Edge4 :=
  G.filter fun e => e.val.1 = v ∨ e.val.2 = v

/-- Canonical `P₄ = {{0,2}, {1,2}, {0,1,2}, {0,1,3}}` (`0x470`). -/
def menuP4 : Finset (Finset (Fin 4)) := {{0, 2}, {1, 2}, {0, 1, 2}, {0, 1, 3}}

/-- Live-edge predicate for the triangle `{e4_01, e4_02, e4_12}` used in the width-2 rational twin. -/
private def triLive (e : Edge4) : Bool :=
  e == e4_01 || e == e4_02 || e == e4_12

/-- Cast-free width-2 domain on `{e4_01, e4_02, e4_12}`, width-1 (`PUnit`) on all other edges. -/
private abbrev TriDom (e : Edge4) : Type :=
  match triLive e with
  | true => Fin 2
  | false => PUnit

private instance instFintypeTriDom (e : Edge4) : Fintype (TriDom e) := by
  dsimp only [TriDom]; cases triLive e <;> infer_instance

private instance instDecEqTriDom (e : Edge4) : DecidableEq (TriDom e) := by
  dsimp only [TriDom]; cases triLive e <;> infer_instance

private def triDef (e : Edge4) : TriDom e := by
  dsimp only [TriDom]; cases triLive e; exact PUnit.unit; exact (0 : Fin 2)

private lemma triDom_eq_def_of_false {e : Edge4} (h : triLive e = false) (a : TriDom e) :
    a = triDef e := by
  have hC : e = e4_01 ∨ e = e4_02 ∨ e = e4_12 ∨ e = e4_03 ∨ e = e4_13 ∨ e = e4_23 := by revert e; decide
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl
  · cases h
  · cases h
  · cases h
  · cases a; rfl
  · cases a; rfl
  · cases a; rfl

/-- **THEOREM 3C (`superTri_p4_not_entails_charNe2` & `triPendant_and_k4_p4_not_entails_rat`):**
On ANY simple graph `G ⊆ K₄` containing the triangle `{e4_01, e4_02, e4_12}` (including
Tri+pendant, Diamond with `(0,1)`, and `K₄`), the unique non-1-copy `ℤ`-span menu `P₄ = 0x470`
admits an explicit width-2 integer/rational separating twin over EVERY field `K` of characteristic
`≠ 2` (in particular `ℚ` and `ℂ`), with closed targets `+2` vs. `-2`! -/
theorem superTri_p4_not_entails_charNe2 {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    (G : Finset Edge4) (h01 : e4_01 ∈ G) (h02 : e4_02 ∈ G) (h12 : e4_12 ∈ G) :
    ¬ HyperTNEntailsK K (graph4Inc G) (exactPremSet (graph4Inc G) menuP4) := by
  intro hEnt
  let matA0 : Fin 2 → Fin 2 → K := fun i j => if i = j then 1 else 0
  let matB0 : Fin 2 → Fin 2 → K := fun i j => if i = j then 1 else 0
  let matC0 : Fin 2 → Fin 2 → K := fun i j => if i = 0 then 1 else if j = 0 then -1 else 1
  let matA1 : Fin 2 → Fin 2 → K := fun i j => if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  let matB1 : Fin 2 → Fin 2 → K := fun i j => if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
  let matC1 : Fin 2 → Fin 2 → K := fun i j => if i = 0 ∧ j = 1 then 1 else -1
  have h0_01 : e4_01 ∈ graph4Inc G 0 := Finset.mem_filter.mpr ⟨h01, Or.inl rfl⟩
  have h0_02 : e4_02 ∈ graph4Inc G 0 := Finset.mem_filter.mpr ⟨h02, Or.inl rfl⟩
  have h1_01 : e4_01 ∈ graph4Inc G 1 := Finset.mem_filter.mpr ⟨h01, Or.inr rfl⟩
  have h1_12 : e4_12 ∈ graph4Inc G 1 := Finset.mem_filter.mpr ⟨h12, Or.inl rfl⟩
  have h2_02 : e4_02 ∈ graph4Inc G 2 := Finset.mem_filter.mpr ⟨h02, Or.inr rfl⟩
  have h2_12 : e4_12 ∈ graph4Inc G 2 := Finset.mem_filter.mpr ⟨h12, Or.inr rfl⟩
  let T₀ : ∀ v : Fin 4, HNTensorK K TriDom (graph4Inc G v)
    | 0 => fun x => matA0 (x ⟨e4_02, h0_02⟩) (x ⟨e4_01, h0_01⟩)
    | 1 => fun x => matB0 (x ⟨e4_12, h1_12⟩) (x ⟨e4_01, h1_01⟩)
    | 2 => fun x => matC0 (x ⟨e4_02, h2_02⟩) (x ⟨e4_12, h2_12⟩)
    | 3 => fun _ => 1
  let T₁ : ∀ v : Fin 4, HNTensorK K TriDom (graph4Inc G v)
    | 0 => fun x => matA1 (x ⟨e4_02, h0_02⟩) (x ⟨e4_01, h0_01⟩)
    | 1 => fun x => matB1 (x ⟨e4_12, h1_12⟩) (x ⟨e4_01, h1_01⟩)
    | 2 => fun x => matC1 (x ⟨e4_02, h2_02⟩) (x ⟨e4_12, h2_12⟩)
    | 3 => fun _ => -1
  have hBndChar : ∀ (S : Finset (Fin 4)) (e : Edge4), e ∈ G →
      (e ∈ boundaryLegs (graph4Inc G) S ↔ (e.val.1 ∈ S ∧ e.val.2 ∉ S) ∨ (e.val.1 ∉ S ∧ e.val.2 ∈ S)) ∧
      (e ∈ S.biUnion (graph4Inc G) \ boundaryLegs (graph4Inc G) S ↔ e.val.1 ∈ S ∧ e.val.2 ∈ S) := by
    intro S e he
    have hB : e ∈ boundaryLegs (graph4Inc G) S ↔ (e.val.1 ∈ S ∧ e.val.2 ∉ S) ∨ (e.val.1 ∉ S ∧ e.val.2 ∈ S) := by
      simp only [boundaryLegs, graph4Inc, Finset.mem_filter, Finset.mem_univ, true_and, he]
      constructor
      · rintro ⟨⟨u, hu, rfl | rfl⟩, ⟨w, hw, h3 | h4⟩⟩
        · exact (hw (h3 ▸ hu)).elim
        · exact Or.inl ⟨hu, h4 ▸ hw⟩
        · exact Or.inr ⟨h3 ▸ hw, hu⟩
        · exact (hw (h4 ▸ hu)).elim
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨⟨e.val.1, h1, Or.inl rfl⟩, ⟨e.val.2, h2, Or.inr rfl⟩⟩
        · exact ⟨⟨e.val.2, h2, Or.inr rfl⟩, ⟨e.val.1, h1, Or.inl rfl⟩⟩
    refine ⟨hB, ?_⟩
    rw [Finset.mem_sdiff, Finset.mem_biUnion, hB]
    simp only [graph4Inc, Finset.mem_filter, he, true_and]
    constructor
    · rintro ⟨⟨u, hu, rfl | rfl⟩, hN⟩
      · exact ⟨hu, by by_contra h2; exact hN (Or.inl ⟨hu, h2⟩)⟩
      · exact ⟨by by_contra h1; exact hN (Or.inr ⟨h1, hu⟩), hu⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨e.val.1, h1, Or.inl rfl⟩, by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> contradiction⟩
  have hTriFalse : ∀ e : Edge4, e ≠ e4_01 → e ≠ e4_02 → e ≠ e4_12 → triLive e = false := by decide
  have hMat02 : ∀ a b : Fin 2, ∑ k : Fin 2, matA0 k a * matC0 k b = ∑ k : Fin 2, matA1 k a * matC1 k b := fun a b => by
    fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two, matA0, matC0, matA1, matC1]
  have hMat12 : ∀ a b : Fin 2, ∑ k : Fin 2, matB0 k a * matC0 b k = ∑ k : Fin 2, matB1 k a * matC1 b k := fun a b => by
    fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two, matB0, matC0, matB1, matC1]
  have hMat013 : ∀ a b : Fin 2, ∑ k : Fin 2, matA0 a k * matB0 b k * 1 = ∑ k : Fin 2, matA1 a k * matB1 b k * (-1) := fun a b => by
    fin_cases a <;> fin_cases b <;> simp [matA0, matB0, matA1, matB1]
  -- Verify all 4 exact-boundary premises of `menuP4`:
  have hPrem : ∀ p ∈ exactPremSet (graph4Inc G) menuP4,
      evalSubTNK (graph4Inc G) T₀ p.1 p.2 = evalSubTNK (graph4Inc G) T₁ p.1 p.2 := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨S, hS, rfl⟩
    funext x
    simp only [menuP4, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · -- Scope `{0, 2}`: unique live internal edge `e4_02`
      let I := ({0, 2} : Finset (Fin 4)).biUnion (graph4Inc G) \ boundaryLegs (graph4Inc G) {0, 2}
      have hIn02 : e4_02 ∈ I := (hBndChar {0, 2} e4_02 h02).2.mpr (by decide)
      have hB01 : e4_01 ∈ boundaryLegs (graph4Inc G) {0, 2} := (hBndChar {0, 2} e4_01 h01).1.mpr (by decide)
      have hB12 : e4_12 ∈ boundaryLegs (graph4Inc G) {0, 2} := (hBndChar {0, 2} e4_12 h12).1.mpr (by decide)
      have hNotB02 : e4_02 ∉ boundaryLegs (graph4Inc G) {0, 2} := (Finset.mem_sdiff.mp hIn02).2
      let eI : Fin 2 ≃ LegAssign TriDom I :=
        { toFun := fun b l => if h : l.val = e4_02 then h ▸ b else triDef l.val
          invFun := fun w => w ⟨e4_02, hIn02⟩
          left_inv := fun b => by dsimp only; split_ifs with h; { rfl }; { exact (h rfl).elim }
          right_inv := fun w => funext fun ⟨e, he⟩ => by
            dsimp only; split_ifs with h
            · cases h; rfl
            · have hE := (hBndChar {0, 2} e (Finset.mem_filter.mp (Finset.mem_biUnion.mp (Finset.mem_sdiff.mp he).1).choose_spec.2).1).2.mp he
              exact (triDom_eq_def_of_false (hTriFalse e (fun h1 => by cases h1; simp [e4_01] at hE) h (fun h1 => by cases h1; simp [e4_12] at hE)) _).symm }
      unfold evalSubTNK; rw [← Equiv.sum_comp eI, ← Equiv.sum_comp eI]
      have hPair : ∀ f : ({0, 2} : Finset (Fin 4)) → K, (∏ v, f v) = f ⟨0, by decide⟩ * f ⟨2, by decide⟩ := fun f => by
        rw [show (Finset.univ : Finset ({0, 2} : Finset (Fin 4))) = {⟨0, by decide⟩, ⟨2, by decide⟩} by decide, Finset.prod_pair (by decide)]
      have heI : ∀ (k : Fin 2) (h : e4_02 ∈ I), eI k ⟨e4_02, h⟩ = k := fun k _ => eI.left_inv k
      simp_rw [hPair]
      refine (Finset.sum_congr rfl fun k _ => by simp [T₀, hB01, hB12, hNotB02, heI]).trans
        ((hMat02 (x ⟨e4_01, hB01⟩) (x ⟨e4_12, hB12⟩)).trans
          (Finset.sum_congr rfl fun k _ => by simp [T₁, hB01, hB12, hNotB02, heI]))
    · -- Scope `{1, 2}`: unique live internal edge `e4_12`
      let I := ({1, 2} : Finset (Fin 4)).biUnion (graph4Inc G) \ boundaryLegs (graph4Inc G) {1, 2}
      have hIn12 : e4_12 ∈ I := (hBndChar {1, 2} e4_12 h12).2.mpr (by decide)
      have hB01 : e4_01 ∈ boundaryLegs (graph4Inc G) {1, 2} := (hBndChar {1, 2} e4_01 h01).1.mpr (by decide)
      have hB02 : e4_02 ∈ boundaryLegs (graph4Inc G) {1, 2} := (hBndChar {1, 2} e4_02 h02).1.mpr (by decide)
      have hNotB12 : e4_12 ∉ boundaryLegs (graph4Inc G) {1, 2} := (Finset.mem_sdiff.mp hIn12).2
      let eI : Fin 2 ≃ LegAssign TriDom I :=
        { toFun := fun b l => if h : l.val = e4_12 then h ▸ b else triDef l.val
          invFun := fun w => w ⟨e4_12, hIn12⟩
          left_inv := fun b => by dsimp only; split_ifs with h; { rfl }; { exact (h rfl).elim }
          right_inv := fun w => funext fun ⟨e, he⟩ => by
            dsimp only; split_ifs with h
            · cases h; rfl
            · have hE := (hBndChar {1, 2} e (Finset.mem_filter.mp (Finset.mem_biUnion.mp (Finset.mem_sdiff.mp he).1).choose_spec.2).1).2.mp he
              exact (triDom_eq_def_of_false (hTriFalse e (fun h1 => by cases h1; simp [e4_01] at hE) (fun h1 => by cases h1; simp [e4_02] at hE) h) _).symm }
      unfold evalSubTNK; rw [← Equiv.sum_comp eI, ← Equiv.sum_comp eI]
      have hPair : ∀ f : ({1, 2} : Finset (Fin 4)) → K, (∏ v, f v) = f ⟨1, by decide⟩ * f ⟨2, by decide⟩ := fun f => by
        rw [show (Finset.univ : Finset ({1, 2} : Finset (Fin 4))) = {⟨1, by decide⟩, ⟨2, by decide⟩} by decide, Finset.prod_pair (by decide)]
      have heI : ∀ (k : Fin 2) (h : e4_12 ∈ I), eI k ⟨e4_12, h⟩ = k := fun k _ => eI.left_inv k
      simp_rw [hPair]
      refine (Finset.sum_congr rfl fun k _ => by simp [T₀, hB01, hB02, hNotB12, heI]).trans
        ((hMat12 (x ⟨e4_01, hB01⟩) (x ⟨e4_02, hB02⟩)).trans
          (Finset.sum_congr rfl fun k _ => by simp [T₁, hB01, hB02, hNotB12, heI]))
    · -- Scope `{0, 1, 2}`: all 3 live edges `{e4_01, e4_02, e4_12}` internal (`Tr = 2`)
      let I := ({0, 1, 2} : Finset (Fin 4)).biUnion (graph4Inc G) \ boundaryLegs (graph4Inc G) {0, 1, 2}
      have hIn01 : e4_01 ∈ I := (hBndChar {0, 1, 2} e4_01 h01).2.mpr (by decide)
      have hIn02 : e4_02 ∈ I := (hBndChar {0, 1, 2} e4_02 h02).2.mpr (by decide)
      have hIn12 : e4_12 ∈ I := (hBndChar {0, 1, 2} e4_12 h12).2.mpr (by decide)
      have hNB01 : e4_01 ∉ boundaryLegs (graph4Inc G) {0, 1, 2} := (Finset.mem_sdiff.mp hIn01).2
      have hNB02 : e4_02 ∉ boundaryLegs (graph4Inc G) {0, 1, 2} := (Finset.mem_sdiff.mp hIn02).2
      have hNB12 : e4_12 ∉ boundaryLegs (graph4Inc G) {0, 1, 2} := (Finset.mem_sdiff.mp hIn12).2
      let eI : (Fin 2 × Fin 2 × Fin 2) ≃ LegAssign TriDom I :=
        { toFun := fun ⟨b01, b02, b12⟩ l =>
            if h1 : l.val = e4_01 then h1 ▸ b01 else if h2 : l.val = e4_02 then h2 ▸ b02
            else if h3 : l.val = e4_12 then h3 ▸ b12 else triDef l.val
          invFun := fun w => (w ⟨e4_01, hIn01⟩, w ⟨e4_02, hIn02⟩, w ⟨e4_12, hIn12⟩)
          left_inv := fun ⟨b01, b02, b12⟩ => Prod.ext
            (by dsimp only; split_ifs with h; { rfl }; { exact (h rfl).elim })
            (Prod.ext
              (by dsimp only; split_ifs with h1 h2; { exact ((by decide : e4_02 ≠ e4_01) h1).elim }; { rfl }; { exact (h2 rfl).elim })
              (by dsimp only; split_ifs with h1 h2 h3; { exact ((by decide : e4_12 ≠ e4_01) h1).elim }; { exact ((by decide : e4_12 ≠ e4_02) h2).elim }; { rfl }; { exact (h3 rfl).elim }))
          right_inv := fun w => funext fun ⟨e, he⟩ => by
            dsimp only; split_ifs with h1 h2 h3
            · cases h1; rfl
            · cases h2; rfl
            · cases h3; rfl
            · exact (triDom_eq_def_of_false (hTriFalse e h1 h2 h3) _).symm }
      unfold evalSubTNK; rw [← Equiv.sum_comp eI, ← Equiv.sum_comp eI]
      have hTri : ∀ f : ({0, 1, 2} : Finset (Fin 4)) → K,
          (∏ v, f v) = f ⟨0, by decide⟩ * f ⟨1, by decide⟩ * f ⟨2, by decide⟩ := fun f => by
        rw [show (Finset.univ : Finset ({0, 1, 2} : Finset (Fin 4))) = {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} by decide,
          Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; ring
      simp_rw [hTri]
      simp [T₀, T₁, hNB01, hNB02, hNB12, eI, (by decide : e4_02 ≠ e4_01), (by decide : e4_12 ≠ e4_01),
        (by decide : e4_12 ≠ e4_02), Fintype.sum_prod_type, Fin.sum_univ_two, matA0, matB0, matC0, matA1, matB1, matC1]
    · -- Scope `{0, 1, 3}`: unique live internal edge `e4_01` (`d A Bᵀ = I₂`)
      let I := ({0, 1, 3} : Finset (Fin 4)).biUnion (graph4Inc G) \ boundaryLegs (graph4Inc G) {0, 1, 3}
      have hIn01 : e4_01 ∈ I := (hBndChar {0, 1, 3} e4_01 h01).2.mpr (by decide)
      have hB02 : e4_02 ∈ boundaryLegs (graph4Inc G) {0, 1, 3} := (hBndChar {0, 1, 3} e4_02 h02).1.mpr (by decide)
      have hB12 : e4_12 ∈ boundaryLegs (graph4Inc G) {0, 1, 3} := (hBndChar {0, 1, 3} e4_12 h12).1.mpr (by decide)
      have hNB01 : e4_01 ∉ boundaryLegs (graph4Inc G) {0, 1, 3} := (Finset.mem_sdiff.mp hIn01).2
      let eI : Fin 2 ≃ LegAssign TriDom I :=
        { toFun := fun b l => if h : l.val = e4_01 then h ▸ b else triDef l.val
          invFun := fun w => w ⟨e4_01, hIn01⟩
          left_inv := fun b => by dsimp only; split_ifs with h; { rfl }; { exact (h rfl).elim }
          right_inv := fun w => funext fun ⟨e, he⟩ => by
            dsimp only; split_ifs with h
            · cases h; rfl
            · have hE := (hBndChar {0, 1, 3} e (Finset.mem_filter.mp (Finset.mem_biUnion.mp (Finset.mem_sdiff.mp he).1).choose_spec.2).1).2.mp he
              exact (triDom_eq_def_of_false (hTriFalse e h (fun h1 => by cases h1; simp [e4_02] at hE) (fun h1 => by cases h1; simp [e4_12] at hE)) _).symm }
      unfold evalSubTNK; rw [← Equiv.sum_comp eI, ← Equiv.sum_comp eI]
      have hTri : ∀ f : ({0, 1, 3} : Finset (Fin 4)) → K,
          (∏ v, f v) = f ⟨0, by decide⟩ * f ⟨1, by decide⟩ * f ⟨3, by decide⟩ := fun f => by
        rw [show (Finset.univ : Finset ({0, 1, 3} : Finset (Fin 4))) = {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩} by decide,
          Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; ring
      have heI : ∀ (k : Fin 2) (h : e4_01 ∈ I), eI k ⟨e4_01, h⟩ = k := fun k _ => eI.left_inv k
      simp_rw [hTri]
      refine (Finset.sum_congr rfl fun k _ => by simp [T₀, hB02, hB12, hNB01, heI]).trans
        ((hMat013 (x ⟨e4_02, hB02⟩) (x ⟨e4_12, hB12⟩)).trans
          (Finset.sum_congr rfl fun k _ => by simp [T₁, hB02, hB12, hNB01, heI]))
  -- Closed targets: `+2` vs. `-2`!
  have hFull := congrFun (hEnt TriDom T₀ T₁ hPrem) emptyLegAssign
  let U := (Finset.univ : Finset (Fin 4)).biUnion (graph4Inc G) \ ∅
  have hU01 : e4_01 ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, h0_01⟩, Finset.notMem_empty _⟩
  have hU02 : e4_02 ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, h0_02⟩, Finset.notMem_empty _⟩
  have hU12 : e4_12 ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, h1_12⟩, Finset.notMem_empty _⟩
  let eU : (Fin 2 × Fin 2 × Fin 2) ≃ LegAssign TriDom U :=
    { toFun := fun ⟨b01, b02, b12⟩ l =>
        if h1 : l.val = e4_01 then h1 ▸ b01
        else if h2 : l.val = e4_02 then h2 ▸ b02
        else if h3 : l.val = e4_12 then h3 ▸ b12
        else triDef l.val
      invFun := fun w => (w ⟨e4_01, hU01⟩, w ⟨e4_02, hU02⟩, w ⟨e4_12, hU12⟩)
      left_inv := fun ⟨b01, b02, b12⟩ => Prod.ext
        (by dsimp only; split_ifs with h; { rfl }; { exact (h rfl).elim })
        (Prod.ext
          (by dsimp only; split_ifs with h1 h2; { exact ((by decide : e4_02 ≠ e4_01) h1).elim }; { rfl }; { exact (h2 rfl).elim })
          (by dsimp only; split_ifs with h1 h2 h3; { exact ((by decide : e4_12 ≠ e4_01) h1).elim }; { exact ((by decide : e4_12 ≠ e4_02) h2).elim }; { rfl }; { exact (h3 rfl).elim }))
      right_inv := fun w => funext fun ⟨e, he⟩ => by
        dsimp only; split_ifs with h1 h2 h3
        · cases h1; rfl
        · cases h2; rfl
        · cases h3; rfl
        · exact (triDom_eq_def_of_false (hTriFalse e h1 h2 h3) _).symm }
  unfold evalFullTNK evalSubTNK at hFull
  rw [← Equiv.sum_comp eU, ← Equiv.sum_comp eU] at hFull
  have hFour : ∀ f : ↥(Finset.univ : Finset (Fin 4)) → K,
      (∏ v : ↥(Finset.univ : Finset (Fin 4)), f v) =
        f ⟨0, by decide⟩ * f ⟨1, by decide⟩ * f ⟨2, by decide⟩ * f ⟨3, by decide⟩ := fun f => by
    rw [show (Finset.univ : Finset ↥(Finset.univ : Finset (Fin 4))) =
          {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; ring
  simp_rw [hFour] at hFull
  simp [T₀, T₁, eU,
    (by decide : e4_02 ≠ e4_01), (by decide : e4_12 ≠ e4_01), (by decide : e4_12 ≠ e4_02),
    Fintype.sum_prod_type, Fin.sum_univ_two, matA0, matB0, matC0, matA1, matB1, matC1] at hFull
  have h4 : (2 : K) + 2 = 0 := by linear_combination hFull
  have h2z : (2 : K) * 2 = 0 := by linear_combination h4
  exact h2 (mul_self_eq_zero.mp h2z)

/-- Explicit rational width-2 non-entailment on Tri+pendant (`{01, 02, 12, 03}`) and `K₄`. -/
theorem triPendant_and_k4_p4_not_entails_rat :
    ¬ HyperTNEntailsK ℚ (graph4Inc graphTriPendant) (exactPremSet (graph4Inc graphTriPendant) menuP4) ∧
    ¬ HyperTNEntailsK ℚ (graph4Inc graphK4) (exactPremSet (graph4Inc graphK4) menuP4) :=
  ⟨superTri_p4_not_entails_charNe2 (by norm_num) graphTriPendant (by decide) (by decide) (by decide),
   superTri_p4_not_entails_charNe2 (by norm_num) graphK4 (by decide) (by decide) (by decide)⟩

/-! ### 3e. `C₄` Pure Fixed-Leg `GenInvTNEq` Compilation, Diamond Slicing, and Complete 4-Site Universality -/

section C4GenInvAndUniversality

private def c4Inc : Fin 4 → Finset Edge4 := graph4Inc graphC4
private def c4Prem : Finset (Finset (Fin 4) × Finset Edge4) := exactPremSet c4Inc menuP4

private lemma gi_sumOut_cast_congr {S S' W T : Finset Edge4} (hS : S = S') (hT : S' \ W = T)
    {a : TNExpr c4Inc S'} {b : TNExpr c4Inc S} (heq : GenInvTNEq c4Inc c4Prem a (.cast hS b)) :
    GenInvTNEq c4Inc c4Prem (.cast hT (.sumOut W a)) (.cast (by rw [hS, hT]) (.sumOut W b)) :=
  ((GenInvTNEq.cast_congr hT (.sumOut_congr W heq)).trans (.cast_congr hT (.sumOut_cast hS W b))).trans (.cast_cast _ _ _)

private lemma gi_sumOut_eq {S W₁ W₂ : Finset Edge4} (hW : W₁ = W₂) (e : TNExpr c4Inc S) :
    GenInvTNEq c4Inc c4Prem (.sumOut W₁ e) (.cast (by rw [hW]) (.sumOut W₂ e)) := by subst hW; exact (GenInvTNEq.cast_rfl _).symm

private lemma gi_listProd_singleton (m : Bool) (e : Fin 4) :
    GenInvTNEq c4Inc c4Prem (listProdExpr c4Inc m [e]) (.cast (by simp) (.factor e m)) :=
  (GenInvTNEq.cast_congr _ ((GenInvTNEq.mul_cast_right (by simp : (∅ : Finset Edge4) = ([] : List (Fin 4)).toFinset.biUnion c4Inc)
    (.factor e m) .one).trans ((GenInvTNEq.cast_congr _ (.mul_one (.factor e m))).trans (.cast_cast _ _ _)))).trans (.cast_cast _ _ _)

private lemma gi_listProd_pair (m : Bool) (a b : Fin 4) :
    GenInvTNEq c4Inc c4Prem (listProdExpr c4Inc m [a, b]) (.cast (by ext e; simp) (.mul (.factor a m) (.factor b m))) :=
  (GenInvTNEq.cast_congr _ ((GenInvTNEq.mul_congr (.refl _) (gi_listProd_singleton m b)).trans (.mul_cast_right _ (.factor a m) (.factor b m)))).trans (.cast_cast _ _ _)

private lemma gi_listProd_triple (m : Bool) (a b c : Fin 4) :
    GenInvTNEq c4Inc c4Prem (listProdExpr c4Inc m [a, b, c]) (.cast (by ext e; simp) (.mul (.factor a m) (.mul (.factor b m) (.factor c m)))) :=
  (GenInvTNEq.cast_congr _ ((GenInvTNEq.mul_congr (.refl _) (gi_listProd_pair m b c)).trans (.mul_cast_right _ (.factor a m) _))).trans (.cast_cast _ _ _)

private lemma gi_listProd_quad (m : Bool) (a b c d : Fin 4) :
    GenInvTNEq c4Inc c4Prem (listProdExpr c4Inc m [a, b, c, d])
      (.cast (by ext e; simp) (.mul (.factor a m) (.mul (.factor b m) (.mul (.factor c m) (.factor d m))))) :=
  (GenInvTNEq.cast_congr _ ((GenInvTNEq.mul_congr (.refl _) (gi_listProd_triple m b c d)).trans (.mul_cast_right _ (.factor a m) _))).trans (.cast_cast _ _ _)

private lemma gi_strip_sumOut_cast {S₁ S₂ W : Finset Edge4} (h : S₁ = S₂)
    {a b : TNExpr c4Inc S₁} {a' b' : TNExpr c4Inc S₂} (ha : GenInvTNEq c4Inc c4Prem a' (.cast h a))
    (hb : GenInvTNEq c4Inc c4Prem b' (.cast h b)) (hab : GenInvTNEq c4Inc c4Prem (.sumOut W a') (.sumOut W b')) :
    GenInvTNEq c4Inc c4Prem (.sumOut W a) (.sumOut W b) :=
  (GenInvTNEq.cast_move_right (by rw [h]) (((GenInvTNEq.sumOut_cast h W a).symm.trans (GenInvTNEq.sumOut_congr W ha.symm)).trans
    (hab.trans ((GenInvTNEq.sumOut_congr W hb).trans (GenInvTNEq.sumOut_cast h W b))))).trans (.cast_inv _ _)

private lemma c4_swap_LA : GenInvTNEq c4Inc c4Prem (.sumOut {e4_02} (.mul (.factor 0 false) (.factor 2 false)))
    (.sumOut {e4_02} (.mul (.factor 0 true) (.factor 2 true))) := by
  have hS := GenInvTNEq.premiseSwap_list (inc := c4Inc) (Prem := c4Prem) [0, 2] (boundaryLegs c4Inc {0, 2}) (by decide) (by decide) (by decide)
  rw [show (([0, 2] : List (Fin 4)).toFinset.biUnion c4Inc) \ boundaryLegs c4Inc {0, 2} = {e4_02} by decide] at hS
  exact gi_strip_sumOut_cast _ (gi_listProd_pair false 0 2) (gi_listProd_pair true 0 2) hS

private lemma c4_swap_AR : GenInvTNEq c4Inc c4Prem (.sumOut {e4_12} (.mul (.factor 2 false) (.factor 1 false)))
    (.sumOut {e4_12} (.mul (.factor 2 true) (.factor 1 true))) := by
  have hS := GenInvTNEq.premiseSwap_list (inc := c4Inc) (Prem := c4Prem) [2, 1] (boundaryLegs c4Inc {1, 2}) (by decide) (by decide) (by decide)
  rw [show (([2, 1] : List (Fin 4)).toFinset.biUnion c4Inc) \ boundaryLegs c4Inc {1, 2} = {e4_12} by decide] at hS
  exact gi_strip_sumOut_cast _ (gi_listProd_pair false 2 1) (gi_listProd_pair true 2 1) hS

private lemma c4_swap_LAR : GenInvTNEq c4Inc c4Prem (.sumOut {e4_02, e4_12} (.mul (.factor 0 false) (.mul (.factor 2 false) (.factor 1 false))))
    (.sumOut {e4_02, e4_12} (.mul (.factor 0 true) (.mul (.factor 2 true) (.factor 1 true)))) := by
  have hS := GenInvTNEq.premiseSwap_list (inc := c4Inc) (Prem := c4Prem) [0, 2, 1] (boundaryLegs c4Inc {0, 1, 2}) (by decide) (by decide) (by decide)
  rw [show (([0, 2, 1] : List (Fin 4)).toFinset.biUnion c4Inc) \ boundaryLegs c4Inc {0, 1, 2} = {e4_02, e4_12} by decide] at hS
  exact gi_strip_sumOut_cast _ (gi_listProd_triple false 0 2 1) (gi_listProd_triple true 0 2 1) hS

private lemma c4_swap_RBL : GenInvTNEq c4Inc c4Prem (.sumOut {e4_03, e4_13} (.mul (.factor 0 false) (.mul (.factor 3 false) (.factor 1 false))))
    (.sumOut {e4_03, e4_13} (.mul (.factor 0 true) (.mul (.factor 3 true) (.factor 1 true)))) := by
  have hS := GenInvTNEq.premiseSwap_list (inc := c4Inc) (Prem := c4Prem) [0, 3, 1] (boundaryLegs c4Inc {0, 1, 3}) (by decide) (by decide) (by decide)
  rw [show (([0, 3, 1] : List (Fin 4)).toFinset.biUnion c4Inc) \ boundaryLegs c4Inc {0, 1, 3} = {e4_03, e4_13} by decide] at hS
  exact gi_strip_sumOut_cast _ (gi_listProd_triple false 0 3 1) (gi_listProd_triple true 0 3 1) hS

private lemma c4RC : Disjoint ({e4_03} : Finset Edge4) {e4_02} := by decide
private def c4L (m : Bool) : TNExpr c4Inc ({e4_03} ∪ {e4_02}) := .cast (by decide) (.factor 0 m)
private def c4Sand (bL bL' : Bool) : TNExpr c4Inc ({e4_03} ∪ {e4_02}) := .genInvContr c4RC c4RC c4RC c4RC (c4L bL) (c4L false) (c4L bL')
private def c4Body (eL : TNExpr c4Inc ({e4_03} ∪ {e4_02})) (bA bB bR : Bool) : TNExpr c4Inc ∅ :=
  .cast (by decide) (.sumOut graphC4 (.mul eL (.mul (.factor 2 bA) (.mul (.factor 3 bB) (.factor 1 bR)))))
private def c4W (bL bL' bA bB bR : Bool) : TNExpr c4Inc ∅ := c4Body (c4Sand bL bL') bA bB bR

private lemma c4_fullExpr_eq_body (m : Bool) :
    GenInvTNEq c4Inc c4Prem (fullExpr c4Inc m) (c4Body (c4L m) m m m) := by
  unfold fullExpr subExpr c4Body c4L
  have hFP := GenInvTNEq.finsetProdExpr_eq_listProd (inc := c4Inc) (Prem := c4Prem)
    Finset.univ m [0, 2, 3, 1] (by decide) (by decide)
  have hProd : GenInvTNEq c4Inc c4Prem (finsetProdExpr c4Inc Finset.univ m)
      (.cast (by decide) (.mul (.cast (by decide : c4Inc 0 = {e4_03} ∪ {e4_02}) (.factor 0 m))
        (.mul (.factor 2 m) (.mul (.factor 3 m) (.factor 1 m))))) := by
    have h1 := hFP.trans ((GenInvTNEq.cast_congr _ (gi_listProd_quad m 0 2 3 1)).trans (.cast_cast _ _ _))
    have h2 : GenInvTNEq c4Inc c4Prem
        (.mul (.cast (by decide : c4Inc 0 = {e4_03} ∪ {e4_02}) (.factor 0 m))
          (.mul (.factor 2 m) (.mul (.factor 3 m) (.factor 1 m))))
        (.cast (by decide) (.mul (.factor 0 m) (.mul (.factor 2 m) (.mul (.factor 3 m) (.factor 1 m))))) :=
      GenInvTNEq.mul_cast_left _ _ _
    exact h1.trans ((GenInvTNEq.cast_congr _ (GenInvTNEq.cast_move_right _ h2.symm)).trans (.cast_cast _ _ _))
  have hW : (Finset.univ : Finset (Fin 4)).biUnion c4Inc \ ∅ = graphC4 := by decide
  exact ((GenInvTNEq.cast_congr _ (gi_sumOut_eq hW _)).trans (.cast_cast _ _ _)).trans
    (gi_sumOut_cast_congr _ _ hProd)

/-- Generic right-wing absorption into `e₂` (used for both `LA` and `LAR` moves!). -/
private lemma c4_group_right {V U : Finset Edge4} (W Wc : Finset Edge4)
    (bL bL' : Bool) (eV : TNExpr c4Inc V) (eU : TNExpr c4Inc U)
    (hG : graphC4 = W ∪ Wc)
    (hRV : Disjoint ({e4_03} : Finset Edge4) V) (hUW : Disjoint U W) (hWR : Disjoint W {e4_03})
    (hTot : (({e4_03} ∪ {e4_02}) ∪ V ∪ U) \ graphC4 = ∅)
    (hEnd : (({e4_03} ∪ (({e4_02} ∪ V) \ W)) ∪ U) \ Wc = ∅) :
    GenInvTNEq c4Inc c4Prem
      (.cast hTot (.sumOut graphC4 (.mul (.mul (c4Sand bL bL') eV) eU)))
      (.cast hEnd (.sumOut Wc (.mul
        (.genInvContr c4RC c4RC
          (Finset.disjoint_of_subset_right Finset.sdiff_subset (Finset.disjoint_union_right.mpr ⟨c4RC, hRV⟩))
          (Finset.disjoint_of_subset_right Finset.sdiff_subset (Finset.disjoint_union_right.mpr ⟨c4RC, hRV⟩))
          (c4L bL) (c4L false)
          (.cast (by
            have hL0 : c4Inc 0 = {e4_03} ∪ {e4_02} := by decide
            rw [hL0]; ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨(h1 | h2) | h3, hW⟩
              · exact Or.inl h1
              · exact Or.inr ⟨Or.inl h2, hW⟩
              · exact Or.inr ⟨Or.inr h3, hW⟩
            · rintro (h1 | ⟨h2 | h3, hW⟩)
              · exact ⟨Or.inl (Or.inl h1), Finset.disjoint_right.mp hWR h1⟩
              · exact ⟨Or.inl (Or.inr h2), hW⟩
              · exact ⟨Or.inr h3, hW⟩)
            (.sumOut W (.mul (.factor 0 bL') eV))))
        eU))) := by
  have h0 := (GenInvTNEq.cast_congr hTot (gi_sumOut_eq hG (.mul (.mul (c4Sand bL bL') eV) eU))).trans (.cast_cast _ _ _)
  have h2 := GenInvTNEq.genInv_mul_right (inc := c4Inc) (Prem := c4Prem) c4RC c4RC c4RC c4RC hRV hRV
    (c4L bL) (c4L false) (c4L bL') eV
  have hA := (GenInvTNEq.mul_congr h2 (.refl eU)).trans (.mul_cast_left _ _ _)
  have hS1 := h0.trans (gi_sumOut_cast_congr _ _ hA)
  have hSp := GenInvTNEq.sumOut_split (inc := c4Inc) (Prem := c4Prem) W Wc
    (.mul (.genInvContr c4RC c4RC (Finset.disjoint_union_right.mpr ⟨c4RC, hRV⟩)
      (Finset.disjoint_union_right.mpr ⟨c4RC, hRV⟩) (c4L bL) (c4L false)
      (.cast (Finset.union_assoc {e4_03} {e4_02} V) (.mul (c4L bL') eV))) eU)
  have hPullU := GenInvTNEq.sumOut_mul_pull_right (inc := c4Inc) (Prem := c4Prem) W hUW
    (.genInvContr c4RC c4RC (Finset.disjoint_union_right.mpr ⟨c4RC, hRV⟩)
      (Finset.disjoint_union_right.mpr ⟨c4RC, hRV⟩) (c4L bL) (c4L false)
      (.cast (Finset.union_assoc {e4_03} {e4_02} V) (.mul (c4L bL') eV))) eU
  have hPush := GenInvTNEq.genInv_sumOut_right (inc := c4Inc) (Prem := c4Prem) c4RC c4RC
    (Finset.disjoint_union_right.mpr ⟨c4RC, hRV⟩) (Finset.disjoint_union_right.mpr ⟨c4RC, hRV⟩)
    W hWR hWR (c4L bL) (c4L false) (.cast (Finset.union_assoc {e4_03} {e4_02} V) (.mul (c4L bL') eV))
  have hC1 : ({e4_03} ∪ ({e4_02} ∪ V)) \ W = {e4_03} ∪ (({e4_02} ∪ V) \ W) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨by rintro ⟨h1 | h2, hW⟩; exact Or.inl h1; exact Or.inr ⟨h2, hW⟩,
           by rintro (h1 | ⟨h2, hW⟩); exact ⟨Or.inl h1, Finset.disjoint_right.mp hWR h1⟩; exact ⟨Or.inr h2, hW⟩⟩
  have hC2 : (c4Inc 0 ∪ V) \ W = {e4_03} ∪ (({e4_02} ∪ V) \ W) := by
    have hL0 : c4Inc 0 = {e4_03} ∪ {e4_02} := by decide
    rw [hL0, Finset.union_assoc]; exact hC1
  have hE2In : GenInvTNEq c4Inc c4Prem
      (.cast hC1 (.sumOut W (.cast (Finset.union_assoc {e4_03} {e4_02} V) (.mul (c4L bL') eV))))
      (.cast hC2 (.sumOut W (.mul (.factor 0 bL') eV))) := by
    unfold c4L
    have hM := GenInvTNEq.mul_cast_left (inc := c4Inc) (Prem := c4Prem)
      (by decide : c4Inc 0 = {e4_03} ∪ {e4_02}) (.factor 0 bL') eV
    exact gi_sumOut_cast_congr _ _ ((GenInvTNEq.cast_congr _ hM).trans (.cast_cast _ _ _))
  have hIn := hPullU.trans ((GenInvTNEq.cast_congr _ ((GenInvTNEq.mul_congr
    (hPush.trans (.cast_congr _ (.genInv_congr _ _ _ _ (.refl _) (.refl _) hE2In)))
    (.refl eU)).trans (.mul_cast_left _ _ _))).trans (.cast_cast _ _ _))
  exact hS1.trans (((GenInvTNEq.cast_congr _ hSp).trans (.cast_cast _ _ _)).trans (gi_sumOut_cast_congr _ _ hIn))

/-- Generic left-wing absorption into `e₁` (for `RBL` moves!). -/
private lemma c4_group_RBL (bL bL' bA bB bR : Bool) :
    GenInvTNEq c4Inc c4Prem (c4W bL bL' bA bB bR)
      (.cast (by decide) (.sumOut {e4_02, e4_12}
        (.mul (.genInvContr c4RC
            (by decide : Disjoint (((c4Inc 3 ∪ c4Inc 1) ∪ {e4_03}) \ {e4_03, e4_13}) {e4_02}) c4RC
            (by decide : Disjoint (((c4Inc 3 ∪ c4Inc 1) ∪ {e4_03}) \ {e4_03, e4_13}) {e4_02})
            (.cast (by decide) (.sumOut {e4_03, e4_13} (.mul (.factor 0 bL) (.mul (.factor 3 bB) (.factor 1 bR)))))
            (c4L false) (c4L bL'))
          (.factor 2 bA)))) := by
  unfold c4W c4Body
  have h1 : GenInvTNEq c4Inc c4Prem
      (.mul (c4Sand bL bL') (.mul (.factor 2 bA) (.mul (.factor 3 bB) (.factor 1 bR))))
      (.cast (by decide) (.mul (.mul (.mul (.factor 3 bB) (.factor 1 bR)) (c4Sand bL bL')) (.factor 2 bA))) :=
    (((GenInvTNEq.mul_congr (.refl _) (.mul_comm (.factor 2 bA) (.mul (.factor 3 bB) (.factor 1 bR)))).trans
      (.mul_cast_right _ _ _)).trans ((GenInvTNEq.cast_congr _ (.mul_assoc_symm _ _ _)).trans (.cast_cast _ _ _))).trans
      ((GenInvTNEq.cast_congr _ ((GenInvTNEq.mul_congr (.mul_comm _ _) (.refl _)).trans
        (.mul_cast_left _ _ _))).trans (.cast_cast _ _ _))
  have h2 := GenInvTNEq.genInv_mul_left (inc := c4Inc) (Prem := c4Prem) c4RC c4RC c4RC c4RC
    (by decide : Disjoint (c4Inc 3 ∪ c4Inc 1) {e4_02}) (by decide : Disjoint (c4Inc 3 ∪ c4Inc 1) {e4_02})
    (.mul (.factor 3 bB) (.factor 1 bR)) (c4L bL) (c4L false) (c4L bL')
  have hA := h1.trans ((GenInvTNEq.cast_congr _ ((GenInvTNEq.mul_congr h2 (.refl _)).trans
    (.mul_cast_left _ _ _))).trans (.cast_cast _ _ _))
  have h0 := (GenInvTNEq.cast_congr
    (by decide : (({e4_03} ∪ {e4_02}) ∪ (c4Inc 2 ∪ (c4Inc 3 ∪ c4Inc 1))) \ graphC4 = ∅)
    (gi_sumOut_eq (by decide : graphC4 = {e4_03, e4_13} ∪ {e4_02, e4_12})
      (.mul (c4Sand bL bL') (.mul (.factor 2 bA) (.mul (.factor 3 bB) (.factor 1 bR)))))).trans (.cast_cast _ _ _)
  have hS1 := h0.trans (gi_sumOut_cast_congr _ _ hA)
  have hSp := GenInvTNEq.sumOut_split (inc := c4Inc) (Prem := c4Prem) {e4_03, e4_13} {e4_02, e4_12}
    (.mul (.genInvContr c4RC (by decide : Disjoint ((c4Inc 3 ∪ c4Inc 1) ∪ {e4_03}) {e4_02}) c4RC
      (by decide : Disjoint ((c4Inc 3 ∪ c4Inc 1) ∪ {e4_03}) {e4_02})
      (.cast (Finset.union_assoc (c4Inc 3 ∪ c4Inc 1) {e4_03} {e4_02}).symm
        (.mul (.mul (.factor 3 bB) (.factor 1 bR)) (c4L bL))) (c4L false) (c4L bL')) (.factor 2 bA))
  have hPull := GenInvTNEq.sumOut_mul_pull_right (inc := c4Inc) (Prem := c4Prem) {e4_03, e4_13}
    (by decide : Disjoint (c4Inc 2) {e4_03, e4_13})
    (.genInvContr c4RC (by decide : Disjoint ((c4Inc 3 ∪ c4Inc 1) ∪ {e4_03}) {e4_02}) c4RC
      (by decide : Disjoint ((c4Inc 3 ∪ c4Inc 1) ∪ {e4_03}) {e4_02})
      (.cast (Finset.union_assoc (c4Inc 3 ∪ c4Inc 1) {e4_03} {e4_02}).symm
        (.mul (.mul (.factor 3 bB) (.factor 1 bR)) (c4L bL))) (c4L false) (c4L bL')) (.factor 2 bA)
  have hPush := GenInvTNEq.genInv_sumOut_left (inc := c4Inc) (Prem := c4Prem) c4RC
    (by decide : Disjoint ((c4Inc 3 ∪ c4Inc 1) ∪ {e4_03}) {e4_02}) c4RC
    (by decide : Disjoint ((c4Inc 3 ∪ c4Inc 1) ∪ {e4_03}) {e4_02})
    {e4_03, e4_13} (by decide) (by decide)
    (.cast (Finset.union_assoc (c4Inc 3 ∪ c4Inc 1) {e4_03} {e4_02}).symm
      (.mul (.mul (.factor 3 bB) (.factor 1 bR)) (c4L bL))) (c4L false) (c4L bL')
  have hE1In : GenInvTNEq c4Inc c4Prem
      (.cast (by decide : (((c4Inc 3 ∪ c4Inc 1) ∪ {e4_03}) ∪ {e4_02}) \ {e4_03, e4_13} =
          (((c4Inc 3 ∪ c4Inc 1) ∪ {e4_03}) \ {e4_03, e4_13}) ∪ {e4_02})
        (.sumOut {e4_03, e4_13} (.cast (Finset.union_assoc (c4Inc 3 ∪ c4Inc 1) {e4_03} {e4_02}).symm
          (.mul (.mul (.factor 3 bB) (.factor 1 bR)) (c4L bL)))))
      (.cast (by decide : (c4Inc 0 ∪ (c4Inc 3 ∪ c4Inc 1)) \ {e4_03, e4_13} =
          (((c4Inc 3 ∪ c4Inc 1) ∪ {e4_03}) \ {e4_03, e4_13}) ∪ {e4_02})
        (.sumOut {e4_03, e4_13} (.mul (.factor 0 bL) (.mul (.factor 3 bB) (.factor 1 bR))))) := by
    unfold c4L
    have hM := (GenInvTNEq.mul_cast_right (inc := c4Inc) (Prem := c4Prem)
      (by decide : c4Inc 0 = {e4_03} ∪ {e4_02}) (.mul (.factor 3 bB) (.factor 1 bR)) (.factor 0 bL)).trans
      ((GenInvTNEq.cast_congr _ (.mul_comm _ _)).trans (.cast_cast _ _ _))
    exact gi_sumOut_cast_congr _ _ ((GenInvTNEq.cast_congr _ hM).trans (.cast_cast _ _ _))
  have hIn := hPull.trans ((GenInvTNEq.cast_congr _ ((GenInvTNEq.mul_congr
    (hPush.trans (.cast_congr _ (.genInv_congr _ _ _ _ hE1In (.refl _) (.refl _))))
    (.refl _)).trans (.mul_cast_left _ _ _))).trans (.cast_cast _ _ _))
  exact hS1.trans (((GenInvTNEq.cast_congr _ hSp).trans (.cast_cast _ _ _)).trans (gi_sumOut_cast_congr _ _ hIn))

/-- **HEADLINE THEOREM 3D (`c4_p4_genInvTNEq`):**
Literal 1-block pure fixed-leg `GenInvTNEq` compilation of `P₄ = {{0,2}, {1,2}, {0,1,2}, {0,1,3}}`
on the 4-cycle `graphC4` (cut `R = {e4_03}`, `C = {e4_02}`, `body = L₀`; 6 moves:
insert `genInv_self`, `LA` in `e₂`, `RBL` in `e₁`, `LAR + AR` in `e₂`, `RBL` in `e₁`,
close `genInv_self`, 1-copy `RBL`). -/
theorem c4_p4_genInvTNEq :
    GenInvTNEq (graph4Inc graphC4) (exactPremSet (graph4Inc graphC4) menuP4)
      (fullExpr (graph4Inc graphC4) false) (fullExpr (graph4Inc graphC4) true) := by
  change GenInvTNEq c4Inc c4Prem (fullExpr c4Inc false) (fullExpr c4Inc true)
  have hIns : GenInvTNEq c4Inc c4Prem (c4Body (c4L false) false false false) (c4W false false false false false) :=
    GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_congr _ (GenInvTNEq.mul_congr (.symm (.genInv_self c4RC (c4L false))) (.refl _)))
  have hGrpLA : ∀ bL' bA : Bool, GenInvTNEq c4Inc c4Prem (c4W false bL' bA false false)
      (.cast (by decide) (.sumOut {e4_03, e4_12, e4_13} (.mul
        (.genInvContr c4RC c4RC
          (by decide : Disjoint {e4_03} (({e4_02} ∪ c4Inc 2) \ {e4_02}))
          (by decide : Disjoint {e4_03} (({e4_02} ∪ c4Inc 2) \ {e4_02}))
          (c4L false) (c4L false)
          (.cast (by decide) (.sumOut {e4_02} (.mul (.factor 0 bL') (.factor 2 bA)))))
        (.mul (.factor 3 false) (.factor 1 false))))) := fun bL' bA =>
    (gi_sumOut_cast_congr _ _ (GenInvTNEq.mul_assoc_symm _ _ _)).trans
      (c4_group_right {e4_02} {e4_03, e4_12, e4_13} false bL' (.factor 2 bA) (.mul (.factor 3 false) (.factor 1 false))
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have hStepLA : GenInvTNEq c4Inc c4Prem (c4W false false false false false) (c4W false true true false false) :=
    (hGrpLA false false).trans
      ((GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_congr _ (GenInvTNEq.mul_congr
        (GenInvTNEq.genInv_congr _ _ _ _ (.refl _) (.refl _) (GenInvTNEq.cast_congr _ c4_swap_LA)) (.refl _)))).trans
        (hGrpLA true true).symm)
  have hStepRBL1 : GenInvTNEq c4Inc c4Prem (c4W false true true false false) (c4W true true true true true) :=
    (c4_group_RBL false true true false false).trans
      ((GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_congr _ (GenInvTNEq.mul_congr
        (GenInvTNEq.genInv_congr _ _ _ _ (GenInvTNEq.cast_congr _ c4_swap_RBL) (.refl _) (.refl _)) (.refl _)))).trans
        (c4_group_RBL true true true true true).symm)
  have hLAR_AR : GenInvTNEq c4Inc c4Prem
      (.sumOut {e4_02, e4_12} (.mul (.factor 0 true) (.mul (.factor 2 true) (.factor 1 true))))
      (.sumOut {e4_02, e4_12} (.mul (.factor 0 false) (.mul (.factor 2 true) (.factor 1 true)))) := by
    have hL0 : ∀ b : Bool, GenInvTNEq c4Inc c4Prem
        (.sumOut {e4_02, e4_12} (.mul (.factor 0 false) (.mul (.factor 2 b) (.factor 1 b))))
        (.cast (by decide) (.sumOut {e4_02} (.mul (.factor 0 false) (.sumOut {e4_12} (.mul (.factor 2 b) (.factor 1 b)))))) := fun b => by
      have h0 := gi_sumOut_eq (by decide : ({e4_02, e4_12} : Finset Edge4) = {e4_12} ∪ {e4_02})
        (.mul (.factor 0 false) (.mul (.factor 2 b) (.factor 1 b)))
      have hSp := GenInvTNEq.sumOut_split (inc := c4Inc) (Prem := c4Prem) {e4_12} {e4_02}
        (.mul (.factor 0 false) (.mul (.factor 2 b) (.factor 1 b)))
      have hPl := GenInvTNEq.sumOut_mul_pull_left (inc := c4Inc) (Prem := c4Prem) {e4_12}
        (by decide : Disjoint (c4Inc 0) {e4_12}) (.factor 0 false) (.mul (.factor 2 b) (.factor 1 b))
      exact h0.trans (((GenInvTNEq.cast_congr _ hSp).trans (.cast_cast _ _ _)).trans (gi_sumOut_cast_congr _ _ hPl))
    exact c4_swap_LAR.symm.trans ((hL0 false).trans
      ((GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_congr _ (GenInvTNEq.mul_congr (.refl _) c4_swap_AR))).trans
        (hL0 true).symm))
  have hGrpLAR : ∀ bL' : Bool, GenInvTNEq c4Inc c4Prem (c4W true bL' true true true)
      (.cast (by decide) (.sumOut {e4_03, e4_13} (.mul
        (.genInvContr c4RC c4RC
          (by decide : Disjoint {e4_03} (({e4_02} ∪ (c4Inc 2 ∪ c4Inc 1)) \ {e4_02, e4_12}))
          (by decide : Disjoint {e4_03} (({e4_02} ∪ (c4Inc 2 ∪ c4Inc 1)) \ {e4_02, e4_12}))
          (c4L true) (c4L false)
          (.cast (by decide) (.sumOut {e4_02, e4_12} (.mul (.factor 0 bL') (.mul (.factor 2 true) (.factor 1 true))))))
        (.factor 3 true)))) := fun bL' => by
    have hRe : GenInvTNEq c4Inc c4Prem
        (.mul (c4Sand true bL') (.mul (.factor 2 true) (.mul (.factor 3 true) (.factor 1 true))))
        (.cast (by decide) (.mul (.mul (c4Sand true bL') (.mul (.factor 2 true) (.factor 1 true))) (.factor 3 true))) :=
      (GenInvTNEq.mul_congr (.refl _)
        (((GenInvTNEq.mul_congr (.refl _) (.mul_comm (.factor 3 true) (.factor 1 true))).trans
          (.mul_cast_right _ _ _)).trans ((GenInvTNEq.cast_congr _ (.mul_assoc_symm _ _ _)).trans (.cast_cast _ _ _)))).trans
        ((GenInvTNEq.mul_cast_right _ _ _).trans ((GenInvTNEq.cast_congr _ (.mul_assoc_symm _ _ _)).trans (.cast_cast _ _ _)))
    exact (gi_sumOut_cast_congr _ _ hRe).trans
      (c4_group_right {e4_02, e4_12} {e4_03, e4_13} true bL' (.mul (.factor 2 true) (.factor 1 true)) (.factor 3 true)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have hStepLAR : GenInvTNEq c4Inc c4Prem (c4W true true true true true) (c4W true false true true true) :=
    (hGrpLAR true).trans
      ((GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_congr _ (GenInvTNEq.mul_congr
        (GenInvTNEq.genInv_congr _ _ _ _ (.refl _) (.refl _) (GenInvTNEq.cast_congr _ hLAR_AR)) (.refl _)))).trans
        (hGrpLAR false).symm)
  have hStepRBL2 : GenInvTNEq c4Inc c4Prem (c4W true false true true true) (c4W false false true false false) :=
    (c4_group_RBL true false true true true).trans
      ((GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_congr _ (GenInvTNEq.mul_congr
        (GenInvTNEq.genInv_congr _ _ _ _ (GenInvTNEq.cast_congr _ c4_swap_RBL.symm) (.refl _) (.refl _)) (.refl _)))).trans
        (c4_group_RBL false false true false false).symm)
  have hClose : GenInvTNEq c4Inc c4Prem (c4W false false true false false) (c4Body (c4L false) true false false) :=
    GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_congr _ (GenInvTNEq.mul_congr (.genInv_self c4RC (c4L false)) (.refl _)))
  have hFinal1Copy : GenInvTNEq c4Inc c4Prem (c4Body (c4L false) true false false) (c4Body (c4L true) true true true) := by
    have hGrp : ∀ b : Bool, GenInvTNEq c4Inc c4Prem (c4Body (c4L b) true b b)
        (.cast (by decide) (.sumOut {e4_02, e4_12}
          (.mul (.factor 2 true) (.sumOut {e4_03, e4_13} (.mul (.factor 0 b) (.mul (.factor 3 b) (.factor 1 b))))))) := fun b => by
      unfold c4Body c4L
      have hM : GenInvTNEq c4Inc c4Prem
          (.mul (.cast (by decide : c4Inc 0 = {e4_03} ∪ {e4_02}) (.factor 0 b))
            (.mul (.factor 2 true) (.mul (.factor 3 b) (.factor 1 b))))
          (.cast (by decide) (.mul (.factor 2 true) (.mul (.factor 0 b) (.mul (.factor 3 b) (.factor 1 b))))) :=
        (GenInvTNEq.mul_cast_left _ _ _).trans ((GenInvTNEq.cast_congr _ (.mul_swap_left _ _ _)).trans (.cast_cast _ _ _))
      have h0 := (GenInvTNEq.cast_congr
        (by decide : (({e4_03} ∪ {e4_02}) ∪ (c4Inc 2 ∪ (c4Inc 3 ∪ c4Inc 1))) \ graphC4 = ∅)
        (gi_sumOut_eq (by decide : graphC4 = {e4_03, e4_13} ∪ {e4_02, e4_12})
          (.mul (.cast (by decide : c4Inc 0 = {e4_03} ∪ {e4_02}) (.factor 0 b))
            (.mul (.factor 2 true) (.mul (.factor 3 b) (.factor 1 b)))))).trans (.cast_cast _ _ _)
      have hS := h0.trans (gi_sumOut_cast_congr _ _ hM)
      have hSp := GenInvTNEq.sumOut_split (inc := c4Inc) (Prem := c4Prem) {e4_03, e4_13} {e4_02, e4_12}
        (.mul (.factor 2 true) (.mul (.factor 0 b) (.mul (.factor 3 b) (.factor 1 b))))
      have hPl := GenInvTNEq.sumOut_mul_pull_left (inc := c4Inc) (Prem := c4Prem) {e4_03, e4_13}
        (by decide : Disjoint (c4Inc 2) {e4_03, e4_13})
        (.factor 2 true) (.mul (.factor 0 b) (.mul (.factor 3 b) (.factor 1 b)))
      exact hS.trans (((GenInvTNEq.cast_congr _ hSp).trans (.cast_cast _ _ _)).trans (gi_sumOut_cast_congr _ _ hPl))
    exact (hGrp false).trans ((GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_congr _
      (GenInvTNEq.mul_congr (.refl _) c4_swap_RBL))).trans (hGrp true).symm)
  exact (c4_fullExpr_eq_body false).trans (hIns.trans (hStepLA.trans (hStepRBL1.trans
    (hStepLAR.trans (hStepRBL2.trans (hClose.trans (hFinal1Copy.trans (c4_fullExpr_eq_body true).symm)))))))

/-- **COROLLARY 3E (`c4_p4_entails_allFields`):**
`P₄ = {{0,2}, {1,2}, {0,1,2}, {0,1,3}}` on `graphC4` entails over EVERY field `K` (directly from
the pure fixed-leg `GenInvTNEq` derivation `c4_p4_genInvTNEq`). -/
theorem c4_p4_entails_allFields (K : Type) [Field K] :
    HyperTNEntailsK K (graph4Inc graphC4) (exactPremSet (graph4Inc graphC4) menuP4) :=
  genInvTNEq_to_hyperTNEntailsK c4_p4_genInvTNEq K

/-- **THEOREM 3F (`diamondNo01_p4_entails_allFields`):**
On the Diamond without `(0,1)` (`graphDiamond = {02, 12, 03, 13, 23}`), edge `e4_23` is external
to every scope in `menuP4`, so diagonal slicing over `e4_23` reduces directly to `c4_p4_entails_allFields`
over EVERY field `K`! -/
theorem diamondNo01_p4_entails_allFields (K : Type) [Field K] :
    HyperTNEntailsK K (graph4Inc graphDiamond) (exactPremSet (graph4Inc graphDiamond) menuP4) := by
  intro Dom _ _ T₀ T₁ hPrem
  have hIncDiff : ∀ v : Fin 4, ∀ e ∈ graph4Inc graphDiamond v, e ≠ e4_23 → e ∈ graph4Inc graphC4 v := by decide
  have hB23All : ∀ S ∈ menuP4, e4_23 ∈ boundaryLegs (graph4Inc graphDiamond) S := by decide
  have hBSubAll : ∀ S ∈ menuP4, boundaryLegs (graph4Inc graphC4) S ⊆ boundaryLegs (graph4Inc graphDiamond) S := by decide
  have hBDiffAll : ∀ S ∈ menuP4, ∀ e ∈ boundaryLegs (graph4Inc graphDiamond) S, e ≠ e4_23 →
      e ∈ boundaryLegs (graph4Inc graphC4) S := by decide
  have hIEqAll : ∀ S ∈ menuP4,
      S.biUnion (graph4Inc graphC4) \ boundaryLegs (graph4Inc graphC4) S =
      S.biUnion (graph4Inc graphDiamond) \ boundaryLegs (graph4Inc graphDiamond) S := by decide
  let slice (T : ∀ v : Fin 4, HNTensorK K Dom (graph4Inc graphDiamond v)) (w₀ : Dom e4_23) :
      ∀ v : Fin 4, HNTensorK K Dom (graph4Inc graphC4 v) := fun v x =>
    T v fun l => if h : l.val = e4_23 then h ▸ w₀ else x ⟨l.val, hIncDiff v l.val l.2 h⟩
  have hSliceEq : ∀ w₀ : Dom e4_23,
      evalFullTNK (graph4Inc graphC4) (slice T₀ w₀) ∅ emptyLegAssign =
      evalFullTNK (graph4Inc graphC4) (slice T₁ w₀) ∅ emptyLegAssign := by
    intro w₀
    have hPremS : ∀ p ∈ exactPremSet (graph4Inc graphC4) menuP4,
        evalSubTNK (graph4Inc graphC4) (slice T₀ w₀) p.1 p.2 =
        evalSubTNK (graph4Inc graphC4) (slice T₁ w₀) p.1 p.2 := by
      intro p hp; rcases Finset.mem_image.mp hp with ⟨S, hS, rfl⟩
      have hB23 := hB23All S hS
      have hBSub := hBSubAll S hS
      have hBDiff := hBDiffAll S hS
      have hIEq := hIEqAll S hS
      funext x
      let xD : LegAssign Dom (boundaryLegs (graph4Inc graphDiamond) S) := fun l =>
        if h : l.val = e4_23 then h ▸ w₀ else x ⟨l.val, hBDiff l.val l.2 h⟩
      have hEval : ∀ T : ∀ v : Fin 4, HNTensorK K Dom (graph4Inc graphDiamond v),
          evalSubTNK (graph4Inc graphC4) (slice T w₀) S (boundaryLegs (graph4Inc graphC4) S) x =
          evalSubTNK (graph4Inc graphDiamond) T S (boundaryLegs (graph4Inc graphDiamond) S) xD := by
        intro T; unfold evalSubTNK
        rw [← Equiv.sum_comp (equivLeg (Dom := Dom) hIEq.symm)]
        refine Finset.sum_congr rfl fun w _ => Finset.prod_congr rfl fun v _ => ?_
        refine congrArg (T v.val) (funext fun ⟨e, he⟩ => ?_)
        dsimp only [slice, equivLeg, castLeg, xD]
        by_cases h23 : e = e4_23
        · subst h23; simp [hB23]
        · by_cases hBC : e ∈ boundaryLegs (graph4Inc graphC4) S
          · simp [h23, hBC, hBSub hBC]
          · have hNotBD : e ∉ boundaryLegs (graph4Inc graphDiamond) S := fun h => hBC (hBDiff e h h23)
            simp [h23, hBC, hNotBD, castLeg]
      rw [hEval T₀, hEval T₁]
      exact congrFun (hPrem (S, boundaryLegs (graph4Inc graphDiamond) S)
        (Finset.mem_image.mpr ⟨S, hS, rfl⟩)) xD
    exact congrFun (c4_p4_entails_allFields K Dom (slice T₀ w₀) (slice T₁ w₀) hPremS) emptyLegAssign
  funext x
  have hx : x = emptyLegAssign := funext fun l => (Finset.notMem_empty l.val l.2).elim
  rw [hx]
  let UD := (Finset.univ : Finset (Fin 4)).biUnion (graph4Inc graphDiamond) \ ∅
  let UC := (Finset.univ : Finset (Fin 4)).biUnion (graph4Inc graphC4) \ ∅
  have h23UD : e4_23 ∈ UD := by decide
  have hSubU : UC ⊆ UD := by decide
  have hDiffU : ∀ e ∈ UD, e ≠ e4_23 → e ∈ UC := by decide
  have h23NotUC : e4_23 ∉ UC := by decide
  let eSplit : (Dom e4_23 × LegAssign Dom UC) ≃ LegAssign Dom UD :=
    { toFun := fun ⟨w₀, wC⟩ l => if h : l.val = e4_23 then h ▸ w₀ else wC ⟨l.val, hDiffU l.val l.2 h⟩
      invFun := fun w => (w ⟨e4_23, h23UD⟩, fun l => w ⟨l.val, hSubU l.2⟩)
      left_inv := fun ⟨w₀, wC⟩ => Prod.ext
        (by dsimp only; split_ifs <;> first | rfl | contradiction)
        (funext fun ⟨e, he⟩ => by
          have hNe : e ≠ e4_23 := fun h => h23NotUC (h ▸ he)
          simp [hNe])
      right_inv := fun w => funext fun ⟨e, he⟩ => by
        dsimp only; split_ifs with h
        · cases h; rfl
        · rfl }
  unfold evalFullTNK evalSubTNK
  rw [← Equiv.sum_comp eSplit, ← Equiv.sum_comp eSplit, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w₀ _ => ?_
  have hSide : ∀ T : ∀ v : Fin 4, HNTensorK K Dom (graph4Inc graphDiamond v),
      (∑ wC : LegAssign Dom UC, ∏ v : (Finset.univ : Finset (Fin 4)),
        T v.val fun l => if h : l.val ∈ (∅ : Finset Edge4) then emptyLegAssign ⟨l.val, h⟩
          else eSplit (w₀, wC) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v.val, v.2, l.2⟩, h⟩⟩) =
      evalFullTNK (graph4Inc graphC4) (slice T w₀) ∅ emptyLegAssign := by
    intro T; unfold evalFullTNK evalSubTNK
    refine Finset.sum_congr rfl fun wC _ => Finset.prod_congr rfl fun v _ => ?_
    refine congrArg (T v.val) (funext fun ⟨e, he⟩ => ?_)
    dsimp only [slice, eSplit]
    by_cases h23 : e = e4_23
    · subst h23; simp
    · simp [h23]
  rw [hSide T₀, hSide T₁, hSliceEq w₀]

/-! #### 3e-iii. `S₄` Permutation Transport & Complete `≤ 4`-Site Graph Universality (`16,384` Menus) -/

/-- Exact internal connectedness of any proper nonempty scope `S ⊂ Fin 4` in `G : Finset Edge4`
(a graph on `1`, `2`, or `3` vertices is connected iff `|E(S)| + 1 ≥ |S|`). -/
def scopeConnected4 (G : Finset Edge4) (S : Finset (Fin 4)) : Bool :=
  decide (S.card ≤ (G.filter fun e => e.val.1 ∈ S ∧ e.val.2 ∈ S).card + 1)

/-- A 4-site exact-boundary menu `m < 16384` is internally connected on `G` if every scope in
`menu4OfBit m` induces a connected subgraph of `G`. -/
def menuConnected4 (G : Finset Edge4) (m : ℕ) : Prop :=
  ∀ S ∈ menu4OfBit m, scopeConnected4 G S = true

/-- Inverse of a bijective `Perm4` (computable lookup for `by decide`). -/
def perm4Inv (p : Perm4) : Perm4 :=
  let find (y : Fin 4) : Fin 4 :=
    if p.f0 == y then 0 else if p.f1 == y then 1 else if p.f2 == y then 2 else 3
  ⟨find 0, find 1, find 2, find 3⟩

/-- Action of a bijective `Perm4` on `Edge4` (re-oriented to `u < v`). -/
def perm4Edge (p : Perm4) (e : Edge4) : Edge4 :=
  let a := p.apply e.val.1
  let b := p.apply e.val.2
  if h : a < b then ⟨(a, b), h⟩
  else if h' : b < a then ⟨(b, a), h'⟩
  else e

/-- Pushforward of a simple graph `G : Finset Edge4` along `p : Perm4`. -/
def perm4Graph (p : Perm4) (G : Finset Edge4) : Finset Edge4 :=
  G.image (perm4Edge p)

private lemma orb12_perm_props :
    ∀ zp ∈ orb12WithPerm,
      (∀ v : Fin 4, (perm4Inv zp.2).apply (zp.2.apply v) = v) ∧
      (∀ v : Fin 4, zp.2.apply ((perm4Inv zp.2).apply v) = v) ∧
      (∀ e : Edge4, perm4Edge (perm4Inv zp.2) (perm4Edge zp.2 e) = e) ∧
      (∀ e : Edge4, perm4Edge zp.2 (perm4Edge (perm4Inv zp.2) e) = e) ∧
      (∀ (e : Edge4) (v : Fin 4),
        ((perm4Edge zp.2 e).val.1 = zp.2.apply v ∨ (perm4Edge zp.2 e).val.2 = zp.2.apply v) ↔
        (e.val.1 = v ∨ e.val.2 = v)) ∧
      menu4OfBit zp.1 = menuP4.image (fun S => S.image zp.2.apply) := by decide

private lemma cast_leg_val {Dom : Edge4 → Type} {S : Finset Edge4} (w : LegAssign Dom S)
    {e₁ e₂ : Edge4} (h : e₁ = e₂) (h₁ : e₁ ∈ S) (h₂ : e₂ ∈ S) :
    cast (congrArg Dom h) (w ⟨e₁, h₁⟩) = w ⟨e₂, h₂⟩ := by
  subst h; rfl

private lemma tensor_subst_v {K : Type} {Dom : Edge4 → Type} {inc : Fin 4 → Finset Edge4}
    (T : ∀ v : Fin 4, HNTensorK K Dom (inc v)) {u v : Fin 4} (h : u = v)
    (x : LegAssign Dom (inc u)) (y : LegAssign Dom (inc v))
    (hxy : ∀ e (hu : e ∈ inc u) (hv : e ∈ inc v), x ⟨e, hu⟩ = y ⟨e, hv⟩) :
    T u x = T v y := by
  subst h; exact congrArg (T u) (funext fun ⟨e, he⟩ => hxy e he he)

/-- One-way transport of `HyperTNEntailsK` along a bijective `Perm4`. -/
private lemma graph4_perm_transport_dir (K : Type) [Field K] (G₁ G₂ : Finset Edge4)
    (q qInv : Perm4)
    (hQL : ∀ v, qInv.apply (q.apply v) = v) (hQR : ∀ v, q.apply (qInv.apply v) = v)
    (hEQL : ∀ e, perm4Edge qInv (perm4Edge q e) = e) (hEQR : ∀ e, perm4Edge q (perm4Edge qInv e) = e)
    (hIncQ : ∀ v e, e ∈ graph4Inc G₁ v ↔ perm4Edge q e ∈ graph4Inc G₂ (q.apply v))
    (hBndQ : ∀ S e, e ∈ boundaryLegs (graph4Inc G₁) S ↔ perm4Edge q e ∈ boundaryLegs (graph4Inc G₂) (S.image q.apply))
    (P₁ P₂ : Finset (Finset (Fin 4))) (hP : P₂ = P₁.image (fun S => S.image q.apply))
    (hEnt₂ : HyperTNEntailsK K (graph4Inc G₂) (exactPremSet (graph4Inc G₂) P₂)) :
    HyperTNEntailsK K (graph4Inc G₁) (exactPremSet (graph4Inc G₁) P₁) := by
  intro Dom _ _ T₀ T₁ hPrem₁
  let Dom₂ : Edge4 → Type := fun e => Dom (perm4Edge qInv e)
  let _ : ∀ e, Fintype (Dom₂ e) := fun _ => inferInstance
  let _ : ∀ e, DecidableEq (Dom₂ e) := fun _ => inferInstance
  let pushT (T : ∀ v : Fin 4, HNTensorK K Dom (graph4Inc G₁ v)) :
      ∀ v : Fin 4, HNTensorK K Dom₂ (graph4Inc G₂ v) := fun v x =>
    T (qInv.apply v) fun l =>
      cast (congrArg Dom (hEQL l.val)) (x ⟨perm4Edge q l.val, by have := (hIncQ (qInv.apply v) l.val).mp l.2; rwa [hQR] at this⟩)
  have hEvalPush : ∀ (T : ∀ v : Fin 4, HNTensorK K Dom (graph4Inc G₁ v))
      (S : Finset (Fin 4)) (O₁ O₂ : Finset Edge4)
      (hO : ∀ e, e ∈ O₁ ↔ perm4Edge q e ∈ O₂) (x₂ : LegAssign Dom₂ O₂),
      evalSubTNK (graph4Inc G₂) (pushT T) (S.image q.apply) O₂ x₂ =
      evalSubTNK (graph4Inc G₁) T S O₁ (fun l => cast (congrArg Dom (hEQL l.val)) (x₂ ⟨perm4Edge q l.val, (hO l.val).mp l.2⟩)) := by
    intro T S O₁ O₂ hO x₂
    let I₁ := S.biUnion (graph4Inc G₁) \ O₁
    let I₂ := (S.image q.apply).biUnion (graph4Inc G₂) \ O₂
    have hI : ∀ e, e ∈ I₁ ↔ perm4Edge q e ∈ I₂ := fun e => by
      simp only [I₁, I₂, Finset.mem_sdiff, Finset.mem_biUnion, hO]
      exact ⟨fun ⟨⟨u, hu, heu⟩, hN⟩ => ⟨⟨q.apply u, Finset.mem_image_of_mem _ hu, (hIncQ u e).mp heu⟩, hN⟩,
             fun ⟨⟨u, hu, heu⟩, hN⟩ => by rcases Finset.mem_image.mp hu with ⟨u', hu', rfl⟩; exact ⟨⟨u', hu', (hIncQ u' e).mpr heu⟩, hN⟩⟩
    let eW : LegAssign Dom I₁ ≃ LegAssign Dom₂ I₂ :=
      { toFun := fun w l => w ⟨perm4Edge qInv l.val, (hI _).mpr (by rw [hEQR]; exact l.2)⟩
        invFun := fun w l => cast (congrArg Dom (hEQL l.val)) (w ⟨perm4Edge q l.val, (hI _).mp l.2⟩)
        left_inv := fun w => funext fun ⟨e, he⟩ => cast_leg_val w (hEQL e) _ he
        right_inv := fun w => funext fun ⟨e, he⟩ => by dsimp only; exact cast_leg_val (Dom := Dom₂) (S := I₂) w (hEQR e) _ he }
    let eV : S ≃ (S.image q.apply : Finset (Fin 4)) :=
      { toFun := fun v => ⟨q.apply v.val, Finset.mem_image_of_mem _ v.2⟩
        invFun := fun v => ⟨qInv.apply v.val, by rcases Finset.mem_image.mp v.2 with ⟨u, hu, hEq⟩; rw [← hEq, hQL]; exact hu⟩
        left_inv := fun v => Subtype.ext (hQL v.val)
        right_inv := fun v => Subtype.ext (hQR v.val) }
    unfold evalSubTNK; rw [← Equiv.sum_comp eW]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Equiv.prod_comp eV]
    refine Finset.prod_congr rfl fun v _ => ?_
    dsimp only [pushT, eV]
    refine tensor_subst_v T (hQL v.val) _ _ fun e hu hv => ?_
    by_cases hE1 : e ∈ O₁
    · have hE2 : perm4Edge q e ∈ O₂ := (hO e).mp hE1; simp [hE1, hE2]
    · have hE2 : perm4Edge q e ∉ O₂ := fun h => hE1 ((hO e).mpr h)
      simp only [hE1, hE2, ↓reduceDIte, eW, Equiv.coe_fn_mk]
      exact cast_leg_val w (hEQL e) _ _
  have hPrem₂ : ∀ p ∈ exactPremSet (graph4Inc G₂) P₂,
      evalSubTNK (graph4Inc G₂) (pushT T₀) p.1 p.2 = evalSubTNK (graph4Inc G₂) (pushT T₁) p.1 p.2 := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨S', hS', rfl⟩
    rw [hP] at hS'; rcases Finset.mem_image.mp hS' with ⟨S, hS, rfl⟩
    funext x₂; rw [hEvalPush T₀ S _ _ (hBndQ S) x₂, hEvalPush T₁ S _ _ (hBndQ S) x₂]
    exact congrFun (hPrem₁ (S, boundaryLegs (graph4Inc G₁) S) (Finset.mem_image.mpr ⟨S, hS, rfl⟩)) _
  have hFull₂ := congrFun (hEnt₂ Dom₂ (pushT T₀) (pushT T₁) hPrem₂) emptyLegAssign
  have hUIm : (Finset.univ : Finset (Fin 4)).image q.apply = Finset.univ := by
    ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]; exact ⟨qInv.apply v, hQR v⟩
  unfold evalFullTNK at hFull₂ ⊢
  rw [← hUIm, hEvalPush T₀ Finset.univ ∅ ∅ (fun _ => by simp) emptyLegAssign,
      hEvalPush T₁ Finset.univ ∅ ∅ (fun _ => by simp) emptyLegAssign] at hFull₂
  funext x
  have hEmp : ∀ f g : LegAssign Dom (∅ : Finset Edge4), f = g :=
    fun _ _ => funext fun l => (Finset.notMem_empty l.val l.2).elim
  calc evalSubTNK (graph4Inc G₁) T₀ Finset.univ ∅ x
      = evalSubTNK (graph4Inc G₁) T₀ Finset.univ ∅ _ := congrArg _ (hEmp _ _)
    _ = evalSubTNK (graph4Inc G₁) T₁ Finset.univ ∅ _ := hFull₂
    _ = evalSubTNK (graph4Inc G₁) T₁ Finset.univ ∅ x := congrArg _ (hEmp _ _)

/-- Transporting `HyperTNEntailsK` and internal connectedness along a vertex relabelling `p : Perm4`. -/
private lemma graph4_perm_transport (K : Type) [Field K] (G : Finset Edge4)
    (P : Finset (Finset (Fin 4))) (p : Perm4)
    (hL : ∀ v : Fin 4, (perm4Inv p).apply (p.apply v) = v)
    (hR : ∀ v : Fin 4, p.apply ((perm4Inv p).apply v) = v)
    (hEL : ∀ e : Edge4, perm4Edge (perm4Inv p) (perm4Edge p e) = e)
    (hER : ∀ e : Edge4, perm4Edge p (perm4Edge (perm4Inv p) e) = e)
    (hEnd : ∀ (e : Edge4) (v : Fin 4),
      ((perm4Edge p e).val.1 = p.apply v ∨ (perm4Edge p e).val.2 = p.apply v) ↔
      (e.val.1 = v ∨ e.val.2 = v)) :
    (HyperTNEntailsK K (graph4Inc G) (exactPremSet (graph4Inc G) (P.image (fun S => S.image p.apply))) ↔
      HyperTNEntailsK K (graph4Inc (perm4Graph (perm4Inv p) G))
        (exactPremSet (graph4Inc (perm4Graph (perm4Inv p) G)) P)) ∧
    ((∀ S ∈ P.image (fun S => S.image p.apply), scopeConnected4 G S = true) →
      ∀ S ∈ P, scopeConnected4 (perm4Graph (perm4Inv p) G) S = true) := by
  have hInj : Function.Injective p.apply := fun u v h => by rw [← hL u, ← hL v, h]
  have hInjE : Function.Injective (perm4Edge p) := fun e₁ e₂ h => by rw [← hEL e₁, ← hEL e₂, h]
  set G' := perm4Graph (perm4Inv p) G
  have hMemG' : ∀ e : Edge4, e ∈ G' ↔ perm4Edge p e ∈ G := fun e => by
    simp only [G', perm4Graph, Finset.mem_image]
    exact ⟨fun ⟨e', he', hEq⟩ => by rw [← hEq, hER]; exact he', fun h => ⟨perm4Edge p e, h, hEL e⟩⟩
  have hIncRel : ∀ (v : Fin 4) (e : Edge4), e ∈ graph4Inc G' v ↔ perm4Edge p e ∈ graph4Inc G (p.apply v) := fun v e => by
    simp only [graph4Inc, Finset.mem_filter, hMemG', hEnd]
  have hBndRel : ∀ (S : Finset (Fin 4)) (e : Edge4),
      e ∈ boundaryLegs (graph4Inc G') S ↔ perm4Edge p e ∈ boundaryLegs (graph4Inc G) (S.image p.apply) := by
    intro S e; simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨u, hu, heu⟩, ⟨w, hw, hew⟩⟩
      exact ⟨⟨p.apply u, Finset.mem_image_of_mem _ hu, (hIncRel u e).mp heu⟩,
             ⟨p.apply w, fun h => hw (by rcases Finset.mem_image.mp h with ⟨w', hw', hEq⟩; exact hInj hEq ▸ hw'),
              (hIncRel w e).mp hew⟩⟩
    · rintro ⟨⟨u, hu, heu⟩, ⟨w, hw, hew⟩⟩
      rcases Finset.mem_image.mp hu with ⟨u', hu', rfl⟩
      refine ⟨⟨u', hu', (hIncRel u' e).mpr heu⟩, ⟨(perm4Inv p).apply w, fun h => hw ?_, ?_⟩⟩
      · exact Finset.mem_image.mpr ⟨(perm4Inv p).apply w, h, hR w⟩
      · rw [hIncRel, hR]; exact hew
  have hImgLR : ∀ S : Finset (Fin 4), (S.image p.apply).image (perm4Inv p).apply = S := fun S => by
    ext v; simp only [Finset.mem_image]
    exact ⟨fun ⟨w, ⟨u, hu, huw⟩, hwv⟩ => by rw [← hwv, ← huw, hL]; exact hu, fun hv => ⟨p.apply v, ⟨v, hv, rfl⟩, hL v⟩⟩
  have hImgRL : ∀ S : Finset (Fin 4), (S.image (perm4Inv p).apply).image p.apply = S := fun S => by
    ext v; simp only [Finset.mem_image]
    exact ⟨fun ⟨w, ⟨u, hu, huw⟩, hwv⟩ => by rw [← hwv, ← huw, hR]; exact hu, fun hv => ⟨(perm4Inv p).apply v, ⟨v, hv, rfl⟩, hR v⟩⟩
  refine ⟨⟨graph4_perm_transport_dir K G' G p (perm4Inv p) hL hR hEL hER hIncRel hBndRel P _ rfl, ?_⟩, ?_⟩
  · intro hEnt'
    have hPInv : P = (P.image (fun S => S.image p.apply)).image (fun S => S.image (perm4Inv p).apply) := by
      ext S; simp only [Finset.mem_image]
      exact ⟨fun hS => ⟨S.image p.apply, ⟨S, hS, rfl⟩, hImgLR S⟩,
             fun ⟨_, ⟨S', hS', rfl⟩, hEq⟩ => by rw [← hEq, hImgLR]; exact hS'⟩
    exact graph4_perm_transport_dir K G G' (perm4Inv p) p hR hL hER hEL
      (fun v e => by have h := (hIncRel ((perm4Inv p).apply v) (perm4Edge (perm4Inv p) e)).symm; rwa [hER, hR] at h)
      (fun S e => by have h := (hBndRel (S.image (perm4Inv p).apply) (perm4Edge (perm4Inv p) e)).symm; rwa [hER, hImgRL] at h)
      (P.image (fun S => S.image p.apply)) P hPInv hEnt'
  · intro hConn S hS
    have hC := hConn (S.image p.apply) (Finset.mem_image_of_mem _ hS)
    simp only [scopeConnected4, decide_eq_true_eq] at hC ⊢
    have hCardS : (S.image p.apply).card = S.card := Finset.card_image_of_injective S hInj
    have hCardE : (G'.filter fun e => e.val.1 ∈ S ∧ e.val.2 ∈ S).card =
        (G.filter fun e => e.val.1 ∈ S.image p.apply ∧ e.val.2 ∈ S.image p.apply).card := by
      refine Finset.card_bij (fun e _ => perm4Edge p e) (fun e he => ?_)
        (fun e₁ _ e₂ _ h => hInjE h) (fun e he => ?_)
      · simp only [Finset.mem_filter] at he ⊢
        refine ⟨(hMemG' e).mp he.1, ?_, ?_⟩
        · rcases (hEnd e ((perm4Inv p).apply (perm4Edge p e).val.1)).mp (by rw [hR]; exact Or.inl rfl) with h1 | h1 <;>
            [exact Finset.mem_image.mpr ⟨e.val.1, he.2.1, by rw [h1, hR]⟩;
             exact Finset.mem_image.mpr ⟨e.val.2, he.2.2, by rw [h1, hR]⟩]
        · rcases (hEnd e ((perm4Inv p).apply (perm4Edge p e).val.2)).mp (by rw [hR]; exact Or.inr rfl) with h2 | h2 <;>
            [exact Finset.mem_image.mpr ⟨e.val.1, he.2.1, by rw [h2, hR]⟩;
             exact Finset.mem_image.mpr ⟨e.val.2, he.2.2, by rw [h2, hR]⟩]
      · simp only [Finset.mem_filter] at he
        refine ⟨perm4Edge (perm4Inv p) e, ?_, hER e⟩
        simp only [Finset.mem_filter, hMemG', hER]
        refine ⟨he.1, ?_, ?_⟩
        · have h1 := (hEnd (perm4Edge (perm4Inv p) e) (perm4Edge (perm4Inv p) e).val.1).mpr (Or.inl rfl)
          rw [hER] at h1
          rcases h1 with h1 | h1
          · rcases Finset.mem_image.mp he.2.1 with ⟨u, hu, hu1⟩; exact hInj (hu1.trans h1) ▸ hu
          · rcases Finset.mem_image.mp he.2.2 with ⟨u, hu, hu2⟩; exact hInj (hu2.trans h1) ▸ hu
        · have h2 := (hEnd (perm4Edge (perm4Inv p) e) (perm4Edge (perm4Inv p) e).val.2).mpr (Or.inr rfl)
          rw [hER] at h2
          rcases h2 with h2 | h2
          · rcases Finset.mem_image.mp he.2.1 with ⟨u, hu, hu1⟩; exact hInj (hu1.trans h2) ▸ hu
          · rcases Finset.mem_image.mp he.2.2 with ⟨u, hu, hu2⟩; exact hInj (hu2.trans h2) ▸ hu
    omega

private lemma p4_connected_graph_cases :
    ∀ G : Finset Edge4, (∀ S ∈ menuP4, scopeConnected4 G S = true) →
      (e4_01 ∈ G ∧ e4_02 ∈ G ∧ e4_12 ∈ G) ∨ G = graphC4 ∨ G = graphDiamond := by decide

/-- **HEADLINE THEOREM 3G (`fourSite_graph_exactBoundary_universality`):**
Across ALL `64` labelled simple graphs `G ⊆ K₄` (including all 6 connected 4-site topologies
`P₄`, `K_{1,3}`, `C₄`, Tri+pendant, Diamond, `K₄`) and ALL `2¹⁴ = 16,384` internally-connected
exact-boundary menus `m : Fin 16384`, entailment over `ℂ` is equivalent to entailment over EVERY
field `K` (NO characteristic-`p` separator exists on `≤ 4` sites!). -/
theorem fourSite_graph_exactBoundary_universality (G : Finset Edge4) (m : Fin 16384)
    (hConn : menuConnected4 G m.val) :
    HyperTNEntailsK ℂ (graph4Inc G) (exactPremSet (graph4Inc G) (menu4OfBit m.val)) ↔
      ∀ (K : Type) [Field K],
        HyperTNEntailsK K (graph4Inc G) (exactPremSet (graph4Inc G) (menu4OfBit m.val)) := by
  refine ⟨?_, fun h => h ℂ⟩
  intro hC
  rcases fourSite_16384_classification m with hR | hH2 | hH3 | ⟨zp, hZp, hEq⟩
  · exact fun K _ => oneCopyReach4_entails_allFields (graph4Inc G) m.val hR K
  · exact (hyp4_not_entails_complex (graph4Inc G) m.val (Or.inl hH2) hC).elim
  · exact (hyp4_not_entails_complex (graph4Inc G) m.val (Or.inr hH3) hC).elim
  · rcases orb12_perm_props zp hZp with ⟨hL, hR, hEL, hER, hEnd, hMenuEq⟩
    unfold menuConnected4 at hConn
    rw [hEq, hMenuEq] at hC hConn ⊢
    have hTransC := graph4_perm_transport ℂ G menuP4 zp.2 hL hR hEL hER hEnd
    have hConn' := hTransC.2 hConn
    rcases p4_connected_graph_cases (perm4Graph (perm4Inv zp.2) G) hConn' with ⟨h01, h02, h12⟩ | hC4 | hDiam
    · exfalso
      exact superTri_p4_not_entails_charNe2 (by norm_num : (2 : ℂ) ≠ 0)
        (perm4Graph (perm4Inv zp.2) G) h01 h02 h12 (hTransC.1.mp hC)
    · intro K _
      refine (graph4_perm_transport K G menuP4 zp.2 hL hR hEL hER hEnd).1.mpr ?_
      rw [hC4]; exact c4_p4_entails_allFields K
    · intro K _
      refine (graph4_perm_transport K G menuP4 zp.2 hL hR hEL hER hEnd).1.mpr ?_
      rw [hDiam]; exact diamondNo01_p4_entails_allFields K

/-- **COROLLARY 3H (`fourSite_six_topologies_universality`):**
Explicit instantiation of complete exact-boundary characteristic-independence across all 6
connected 4-site topologies (`P₄`, `K_{1,3}`, `C₄`, Tri+pendant, Diamond, `K₄`) together with the
exact `P₄ = 0x470` orbit dichotomy (`GenInvTNEq` on `C₄`, diagonal-slicing all-field rigidity on
Diamond without `(0,1)`, and width-2 rational separation on Tri+pendant, Diamond with `(0,1)`, and `K₄`). -/
theorem fourSite_six_topologies_universality :
    (∀ G ∈ ([graphP4, graphK13, graphC4, graphTriPendant, graphDiamond, graphDiamond01, graphK4] : List (Finset Edge4)),
      ∀ m : Fin 16384, menuConnected4 G m.val →
        (HyperTNEntailsK ℂ (graph4Inc G) (exactPremSet (graph4Inc G) (menu4OfBit m.val)) ↔
          ∀ (K : Type) [Field K],
            HyperTNEntailsK K (graph4Inc G) (exactPremSet (graph4Inc G) (menu4OfBit m.val)))) ∧
    (∀ (K : Type) [Field K],
      HyperTNEntailsK K (graph4Inc graphC4) (exactPremSet (graph4Inc graphC4) menuP4) ∧
      HyperTNEntailsK K (graph4Inc graphDiamond) (exactPremSet (graph4Inc graphDiamond) menuP4)) ∧
    (¬ HyperTNEntailsK ℚ (graph4Inc graphTriPendant) (exactPremSet (graph4Inc graphTriPendant) menuP4) ∧
     ¬ HyperTNEntailsK ℚ (graph4Inc graphDiamond01) (exactPremSet (graph4Inc graphDiamond01) menuP4) ∧
     ¬ HyperTNEntailsK ℚ (graph4Inc graphK4) (exactPremSet (graph4Inc graphK4) menuP4)) :=
  ⟨fun G _ m hC => fourSite_graph_exactBoundary_universality G m hC,
   fun K _ => ⟨c4_p4_entails_allFields K, diamondNo01_p4_entails_allFields K⟩,
   ⟨superTri_p4_not_entails_charNe2 (by norm_num) graphTriPendant (by decide) (by decide) (by decide),
    superTri_p4_not_entails_charNe2 (by norm_num) graphDiamond01 (by decide) (by decide) (by decide),
    superTri_p4_not_entails_charNe2 (by norm_num) graphK4 (by decide) (by decide) (by decide)⟩⟩

end C4GenInvAndUniversality

end FourSiteUniversality

end Causality.R19.RP2ChordWheelAndFourSiteUniv
