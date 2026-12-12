import Causality.R17.FourArmWordsAndWitnesses
import Causality.R17.FourArmBorderData

/-!
# Module 146 (Subfile 3B) — Exhaustive Kernel-Checked `2^32` Four-Arm Sharp Cutoff `2`

This module completes the 100% kernel-checked proof (ZERO `native_decide`, ZERO `sorry`,
ZERO `Mathlib.Analysis`) of Round 17b's centerpiece classification across all `4,294,967,296`
(`2^32`) separate-hub four-arm families (`17b-four-arm-sharp.md`):

1. **O(1) Bit-Twiddle `S₄ × ℤ₂` Symmetry Engine (`gS01`, `gS12`, `gS23`, `gSwap`, `applySym`):**
   - Each of the 4 involution generators acts on a 32-bit `(f, g)` mask in 5 `Nat` bitwise ops.
   - All 48 symmetries are words in `{s01, s12, s23, swap}` (max length 7, avg 3.5); soundness
     for all 48 elements follows by 4-line induction on the generator word!
2. **Kernel-Checked Border Verification (`840` Minimal Positive + `51` Maximal Negative Orbits):**
   - 14 chunks × 60 = 840 positive border certificates (`'F'` + `'P'`) verified via
     `checkFlipPath_sound` / `checkWordPath_sound` (entailing over EVERY field `K`).
   - 2 chunks (26 + 25 = 51) negative border certificates (`'A'` + `'C'`) verified via
     `checkAtomCert_sound`, `checkCyclicCert_sound_real`, and `checkCyclicCert_sound_complex`
     (giving `TwinLE ℝ ... 2 ∧ TwinLE ℂ ... 2`).
3. **Exhaustive `2^32` Orbit-Splitting Coverage (`checkStream`):**
   - A 15,027-integer preorder interval-splitting certificate split into 30 independent chunks
     (`≤ 870` ints each) + 1 root stream (`125` ints), each verified by `by decide`!
4. **Headline Sharp Uniform Cutoff `2` Theorems (with and without Midpoint Observations):**
   - `fourArm_noMid_cutoff_two_real`, `fourArm_noMid_cutoff_two_complex`
   - `fourArm_sharp_cutoff_two_real`, `fourArm_sharp_cutoff_two_complex`
   - `fourArm_withMidpoints_cutoff_two_real`, `fourArm_withMidpoints_cutoff_two_complex`
-/

set_option autoImplicit false

namespace Causality
namespace R17
namespace FourArmBorderCert

open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCTheta222AndFigure8ClosedLobes hiding theta122Inc
open Causality.TCMultiPortNoGoAndTheta122 hiding theta122Inc
open Causality.TCFourArmCutoffAndTheta322Ranks
open Causality.R17.FourArmWordsAndWitnesses
open Causality.R17.FourArmBorderData

/-! ==========================================================================
## Section 1 — `FourArmCovered` & O(1) Bit-Twiddle `S₄ × ℤ₂` Symmetry Engine
========================================================================== -/

section SymmetryEngine

/-- All-ones 32-bit mask `2^32 - 1`. -/
def all32 : Nat := 0xFFFFFFFF

/-- A 32-bit encoded 4-arm mask pair `x = f ||| (g <<< 16)` entails over every field `K`
(from the positive border) or admits width-`≤ 2` twins over both `ℝ` and `ℂ` (from the
negative border). -/
def PosEntails (x : Nat) : Prop :=
  ∀ (K : Type) [Field K],
    HyperTNEntailsK K (thetaMArmInc 4)
      (exactPremSet (thetaMArmInc 4) (fourArmPrem (x &&& 65535) (x >>> 16)))

def NegSep (x : Nat) : Prop :=
  TwinLE ℝ (thetaMArmInc 4) (fourArmPrem (x &&& 65535) (x >>> 16)) 2 ∧
  TwinLE ℂ (thetaMArmInc 4) (fourArmPrem (x &&& 65535) (x >>> 16)) 2

def FourArmCovered (x : Nat) : Prop :=
  PosEntails x ∨ NegSep x

/-- Four O(1) involution generators of `S₄ × ℤ₂` on 32-bit masks `f ||| (g <<< 16)`. -/
def gS01 (x : Nat) : Nat :=
  (x &&& 0x99999999) ||| ((x &&& 0x22222222) <<< 1) ||| ((x &&& 0x44444444) >>> 1)

def gS12 (x : Nat) : Nat :=
  (x &&& 0xC3C3C3C3) ||| ((x &&& 0x0C0C0C0C) <<< 2) ||| ((x &&& 0x30303030) >>> 2)

def gS23 (x : Nat) : Nat :=
  (x &&& 0xF00FF00F) ||| ((x &&& 0x00F000F0) <<< 4) ||| ((x &&& 0x0F000F00) >>> 4)

def gSwap (x : Nat) : Nat :=
  (x >>> 16) ||| ((x &&& 0xFFFF) <<< 16)

def applyGen (g : SymGen) (x : Nat) : Nat :=
  match g with
  | .s01 => gS01 x
  | .s12 => gS12 x
  | .s23 => gS23 x
  | .swap => gSwap x

def applyWord (w : List SymGen) (x : Nat) : Nat :=
  w.foldl (fun acc g => applyGen g acc) x

def applySym (s : Nat) (x : Nat) : Nat :=
  applyWord (symWord s) x

def applySymInv (s : Nat) (x : Nat) : Nat :=
  applyWord (symWord s).reverse x

/-- Explicit bit-index involutions on `0..31` corresponding to each generator. -/
def s01Bit (k : Nat) : Nat :=
  (k &&& 16) ||| ((k &&& 12) ||| (((k &&& 1) <<< 1) ||| ((k &&& 2) >>> 1)))

def s12Bit (k : Nat) : Nat :=
  (k &&& 16) ||| ((k &&& 9) ||| (((k &&& 2) <<< 1) ||| ((k &&& 4) >>> 1)))

def s23Bit (k : Nat) : Nat :=
  (k &&& 16) ||| ((k &&& 3) ||| (((k &&& 4) <<< 1) ||| ((k &&& 8) >>> 1)))

def swapBit (k : Nat) : Nat := k ^^^ 16

def genBit (g : SymGen) (k : Nat) : Nat :=
  match g with
  | .s01 => s01Bit k
  | .s12 => s12Bit k
  | .s23 => s23Bit k
  | .swap => swapBit k

private lemma genBit_lt : ∀ (g : SymGen) (k : Fin 32), genBit g k.val < 32 := by
  intro g; cases g <;> decide

private lemma genBit_invol : ∀ (g : SymGen) (k : Fin 32), genBit g (genBit g k.val) = k.val := by
  intro g; cases g <;> decide

private lemma testBit_twiddle (c0 c1 c2 sh : Nat) (f : Nat → Nat)
    (hSpec : ∀ k : Fin 32,
      (c0.testBit k.val = true ∧ (decide (sh ≤ k.val) && c1.testBit (k.val - sh)) = false ∧
        c2.testBit (k.val + sh) = false ∧ f k.val = k.val) ∨
      (c0.testBit k.val = false ∧ (decide (sh ≤ k.val) && c1.testBit (k.val - sh)) = true ∧
        c2.testBit (k.val + sh) = false ∧ f k.val = k.val - sh) ∨
      (c0.testBit k.val = false ∧ (decide (sh ≤ k.val) && c1.testBit (k.val - sh)) = false ∧
        c2.testBit (k.val + sh) = true ∧ f k.val = k.val + sh))
    (x : Nat) (k : Fin 32) :
    ((x &&& c0) ||| ((x &&& c1) <<< sh) ||| ((x &&& c2) >>> sh)).testBit k.val = x.testBit (f k.val) := by
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_and, Nat.add_comm sh k.val]
  rcases hSpec k with ⟨h0, h1, h2, hf⟩ | ⟨h0, h1, h2, hf⟩ | ⟨h0, h1, h2, hf⟩
  · have hsh : (decide (sh ≤ k.val) && (x.testBit (k.val - sh) && c1.testBit (k.val - sh))) = false := by
      cases hc : decide (sh ≤ k.val) <;> cases h1c : c1.testBit (k.val - sh) <;> simp_all
    rw [h0, h2, hsh, hf]; simp
  · have hsh : (decide (sh ≤ k.val) && (x.testBit (k.val - sh) && c1.testBit (k.val - sh))) =
        x.testBit (k.val - sh) := by
      cases hc : decide (sh ≤ k.val) <;> cases h1c : c1.testBit (k.val - sh) <;> simp_all
    rw [h0, h2, hsh, hf]; simp
  · have hsh : (decide (sh ≤ k.val) && (x.testBit (k.val - sh) && c1.testBit (k.val - sh))) = false := by
      cases hc : decide (sh ≤ k.val) <;> cases h1c : c1.testBit (k.val - sh) <;> simp_all
    rw [h0, h2, hsh, hf]; simp

private lemma twiddle_s01_spec : ∀ k : Fin 32,
    ((0x99999999 : Nat).testBit k.val = true ∧
      (decide (1 ≤ k.val) && (0x22222222 : Nat).testBit (k.val - 1)) = false ∧
      (0x44444444 : Nat).testBit (k.val + 1) = false ∧ s01Bit k.val = k.val) ∨
    ((0x99999999 : Nat).testBit k.val = false ∧
      (decide (1 ≤ k.val) && (0x22222222 : Nat).testBit (k.val - 1)) = true ∧
      (0x44444444 : Nat).testBit (k.val + 1) = false ∧ s01Bit k.val = k.val - 1) ∨
    ((0x99999999 : Nat).testBit k.val = false ∧
      (decide (1 ≤ k.val) && (0x22222222 : Nat).testBit (k.val - 1)) = false ∧
      (0x44444444 : Nat).testBit (k.val + 1) = true ∧ s01Bit k.val = k.val + 1) := by decide

private lemma twiddle_s12_spec : ∀ k : Fin 32,
    ((0xC3C3C3C3 : Nat).testBit k.val = true ∧
      (decide (2 ≤ k.val) && (0x0C0C0C0C : Nat).testBit (k.val - 2)) = false ∧
      (0x30303030 : Nat).testBit (k.val + 2) = false ∧ s12Bit k.val = k.val) ∨
    ((0xC3C3C3C3 : Nat).testBit k.val = false ∧
      (decide (2 ≤ k.val) && (0x0C0C0C0C : Nat).testBit (k.val - 2)) = true ∧
      (0x30303030 : Nat).testBit (k.val + 2) = false ∧ s12Bit k.val = k.val - 2) ∨
    ((0xC3C3C3C3 : Nat).testBit k.val = false ∧
      (decide (2 ≤ k.val) && (0x0C0C0C0C : Nat).testBit (k.val - 2)) = false ∧
      (0x30303030 : Nat).testBit (k.val + 2) = true ∧ s12Bit k.val = k.val + 2) := by decide

private lemma twiddle_s23_spec : ∀ k : Fin 32,
    ((0xF00FF00F : Nat).testBit k.val = true ∧
      (decide (4 ≤ k.val) && (0x00F000F0 : Nat).testBit (k.val - 4)) = false ∧
      (0x0F000F00 : Nat).testBit (k.val + 4) = false ∧ s23Bit k.val = k.val) ∨
    ((0xF00FF00F : Nat).testBit k.val = false ∧
      (decide (4 ≤ k.val) && (0x00F000F0 : Nat).testBit (k.val - 4)) = true ∧
      (0x0F000F00 : Nat).testBit (k.val + 4) = false ∧ s23Bit k.val = k.val - 4) ∨
    ((0xF00FF00F : Nat).testBit k.val = false ∧
      (decide (4 ≤ k.val) && (0x00F000F0 : Nat).testBit (k.val - 4)) = false ∧
      (0x0F000F00 : Nat).testBit (k.val + 4) = true ∧ s23Bit k.val = k.val + 4) := by decide

private lemma applyGen_lt (g : SymGen) {x : Nat} (hx : x < 2 ^ 32) :
    applyGen g x < 2 ^ 32 := by
  have hAnd : ∀ a b, a &&& b ≤ b := fun _ _ => Nat.and_le_right
  cases g
  · unfold applyGen gS01
    refine Nat.or_lt_two_pow (n := 32) (Nat.or_lt_two_pow (n := 32) ?_ ?_) ?_
    · have := hAnd x 0x99999999; omega
    · rw [Nat.shiftLeft_eq]; have := hAnd x 0x22222222; omega
    · rw [Nat.shiftRight_eq_div_pow]
      have h1 := Nat.div_le_self (x &&& 0x44444444) (2 ^ 1)
      have h2 := hAnd x 0x44444444; omega
  · unfold applyGen gS12
    refine Nat.or_lt_two_pow (n := 32) (Nat.or_lt_two_pow (n := 32) ?_ ?_) ?_
    · have := hAnd x 0xC3C3C3C3; omega
    · rw [Nat.shiftLeft_eq]; have := hAnd x 0x0C0C0C0C; omega
    · rw [Nat.shiftRight_eq_div_pow]
      have h1 := Nat.div_le_self (x &&& 0x30303030) (2 ^ 2)
      have h2 := hAnd x 0x30303030; omega
  · unfold applyGen gS23
    refine Nat.or_lt_two_pow (n := 32) (Nat.or_lt_two_pow (n := 32) ?_ ?_) ?_
    · have := hAnd x 0xF00FF00F; omega
    · rw [Nat.shiftLeft_eq]; have := hAnd x 0x00F000F0; omega
    · rw [Nat.shiftRight_eq_div_pow]
      have h1 := Nat.div_le_self (x &&& 0x0F000F00) (2 ^ 4)
      have h2 := hAnd x 0x0F000F00; omega
  · unfold applyGen gSwap
    refine Nat.or_lt_two_pow (n := 32) ?_ ?_
    · rw [Nat.shiftRight_eq_div_pow]
      have h1 := Nat.div_le_self x (2 ^ 16); omega
    · rw [Nat.shiftLeft_eq]; have := hAnd x 0xFFFF; omega

private lemma testBit_applyGen (g : SymGen) {x : Nat} (hx : x < 2 ^ 32) (k : Nat) :
    (applyGen g x).testBit k = if k < 32 then x.testBit (genBit g k) else false := by
  by_cases hk : k < 32
  · simp only [hk, ↓reduceIte]
    cases g
    · exact testBit_twiddle _ _ _ 1 s01Bit twiddle_s01_spec x ⟨k, hk⟩
    · exact testBit_twiddle _ _ _ 2 s12Bit twiddle_s12_spec x ⟨k, hk⟩
    · exact testBit_twiddle _ _ _ 4 s23Bit twiddle_s23_spec x ⟨k, hk⟩
    · unfold applyGen gSwap genBit swapBit
      rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_and]
      have hSwapCases : ∀ j : Fin 32,
          (j.val < 16 ∧ j.val ^^^ 16 = 16 + j.val) ∨
          (16 ≤ j.val ∧ (0xFFFF : Nat).testBit (j.val - 16) = true ∧ j.val ^^^ 16 = j.val - 16) := by
        decide
      rcases hSwapCases ⟨k, hk⟩ with ⟨h16, hxor⟩ | ⟨h16, hff, hxor⟩
      · dsimp only at h16 hxor
        have hnot : ¬ (16 ≤ k) := by omega
        simp [hnot, hxor]
      · dsimp only at h16 hff hxor
        have hhi : x.testBit (16 + k) = false :=
          testBit_eq_false_of_lt_two_pow (n := 32) hx (by omega)
        simp [h16, hff, hhi, hxor]
  · simp only [hk, ↓reduceIte]
    exact testBit_eq_false_of_lt_two_pow (n := 32) (applyGen_lt g hx) (by omega)

private lemma applyGen_zero (g : SymGen) : applyGen g 0 = 0 := by
  cases g <;> decide

private lemma applyGen_invol (g : SymGen) {x : Nat} (hx : x < 2 ^ 32) :
    applyGen g (applyGen g x) = x := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [testBit_applyGen g (applyGen_lt g hx) k]
  by_cases hk : k < 32
  · simp only [hk, ↓reduceIte]
    rw [testBit_applyGen g hx (genBit g k)]
    have hlt := genBit_lt g ⟨k, hk⟩
    have hinv := genBit_invol g ⟨k, hk⟩
    simp [hlt, hinv]
  · simp only [hk, ↓reduceIte]
    exact (testBit_eq_false_of_lt_two_pow (n := 32) hx (by omega)).symm

private lemma applyGen_and (g : SymGen) {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    applyGen g (x &&& y) = applyGen g x &&& applyGen g y := by
  have hxy : x &&& y < 2 ^ 32 := lt_of_le_of_lt Nat.and_le_left hx
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, testBit_applyGen g hxy k, testBit_applyGen g hx k, testBit_applyGen g hy k]
  by_cases hk : k < 32
  · simp [hk, Nat.testBit_and]
  · simp [hk]

private lemma maskMenu_eq_of_testBit {a b : Nat}
    (h : ∀ j < 16, a.testBit j = b.testBit j) : maskMenu a = maskMenu b := by
  ext U; simp only [mem_maskMenu_iff, h (fin4ToNat U) (fin4ToNat_lt U)]

private lemma fourArmPrem_eq_of_maskMenu {f₁ f₂ g₁ g₂ : Nat}
    (hf : maskMenu f₁ = maskMenu f₂) (hg : maskMenu g₁ = maskMenu g₂) :
    fourArmPrem f₁ g₁ = fourArmPrem f₂ g₂ := by
  simp [fourArmPrem, hf, hg]

private lemma maskMenu_permMenu_swap {σ : Equiv.Perm (Fin 4)} (hInv : ∀ i, σ (σ i) = i) (f : Nat)
    (U : Finset (Fin 4)) :
    U ∈ maskMenu (permMenu σ f) ↔ f.testBit (permArmMask σ (fin4ToNat U)) = true := by
  rw [maskMenu_permMenu, Finset.mem_image]
  constructor
  · rintro ⟨V, hV, rfl⟩
    rw [mem_maskMenu_iff] at hV
    have hEq : (V.image σ).image σ = V := by
      ext i; simp only [Finset.mem_image]
      exact ⟨fun ⟨_, ⟨j, hj, rfl⟩, h⟩ => by rw [hInv] at h; rwa [← h],
             fun hi => ⟨σ i, ⟨i, hi, rfl⟩, hInv i⟩⟩
    rw [permArmMask_fin4ToNat, hEq]; exact hV
  · intro hf
    refine ⟨U.image σ, ?_, ?_⟩
    · rw [mem_maskMenu_iff, ← permArmMask_fin4ToNat]; exact hf
    · ext i; simp only [Finset.mem_image]
      exact ⟨fun ⟨_, ⟨j, hj, rfl⟩, h⟩ => by rw [hInv] at h; rwa [← h],
             fun hi => ⟨σ i, ⟨i, hi, rfl⟩, hInv i⟩⟩

private lemma applyGen_perm_aux (g : SymGen) (σ : Equiv.Perm (Fin 4))
    (hInv : ∀ i, σ (σ i) = i)
    (hLo : ∀ j : Fin 16, genBit g j.val = permArmMask σ j.val)
    (hHi : ∀ j : Fin 16, genBit g (16 + j.val) = 16 + permArmMask σ j.val)
    {x : Nat} (hx : x < 2 ^ 32) :
    fourArmPrem ((applyGen g x) &&& 65535) ((applyGen g x) >>> 16) =
      fourArmPrem (permMenu σ (x &&& 65535)) (permMenu σ (x >>> 16)) := by
  have h16 : ∀ j : Fin 16, (65535 : Nat).testBit j.val = true := by decide
  apply fourArmPrem_eq_of_maskMenu
  · ext U
    rw [mem_maskMenu_iff, maskMenu_permMenu_swap hInv]
    have hlt := fin4ToNat_lt U
    have hplt := permArmMask_lt σ (fin4ToNat U)
    rw [Nat.testBit_and, h16 ⟨_, hlt⟩, Bool.and_true, testBit_applyGen g hx (fin4ToNat U)]
    have h32 : fin4ToNat U < 32 := by omega
    simp only [h32, ↓reduceIte, hLo ⟨_, hlt⟩, Nat.testBit_and, h16 ⟨_, hplt⟩, Bool.and_true]
  · ext U
    rw [mem_maskMenu_iff, maskMenu_permMenu_swap hInv]
    have hlt := fin4ToNat_lt U
    rw [Nat.testBit_shiftRight, testBit_applyGen g hx (16 + fin4ToNat U)]
    have h32 : 16 + fin4ToNat U < 32 := by omega
    simp only [h32, ↓reduceIte, hHi ⟨_, hlt⟩, Nat.testBit_shiftRight]

private lemma applyGen_pos_iff (g : SymGen) {x : Nat} (hx : x < 2 ^ 32) :
    PosEntails (applyGen g x) ↔ PosEntails x := by
  cases g
  · have hEq := applyGen_perm_aux .s01 (Equiv.swap (0 : Fin 4) 1) (fun i => by fin_cases i <;> decide)
      (by decide) (by decide) hx
    unfold PosEntails; rw [hEq]
    exact forall_congr' fun K => forall_congr' fun _ =>
      (fourArm_perm_entails_iff (K := K) (Equiv.swap (0 : Fin 4) 1) _ _).symm
  · have hEq := applyGen_perm_aux .s12 (Equiv.swap (1 : Fin 4) 2) (fun i => by fin_cases i <;> decide)
      (by decide) (by decide) hx
    unfold PosEntails; rw [hEq]
    exact forall_congr' fun K => forall_congr' fun _ =>
      (fourArm_perm_entails_iff (K := K) (Equiv.swap (1 : Fin 4) 2) _ _).symm
  · have hEq := applyGen_perm_aux .s23 (Equiv.swap (2 : Fin 4) 3) (fun i => by fin_cases i <;> decide)
      (by decide) (by decide) hx
    unfold PosEntails; rw [hEq]
    exact forall_congr' fun K => forall_congr' fun _ =>
      (fourArm_perm_entails_iff (K := K) (Equiv.swap (2 : Fin 4) 3) _ _).symm
  · have h16 : ∀ j : Fin 16, (65535 : Nat).testBit j.val = true := by decide
    have hLo : maskMenu ((applyGen .swap x) &&& 65535) = maskMenu (x >>> 16) := by
      apply maskMenu_eq_of_testBit; intro j hj
      rw [Nat.testBit_and, h16 ⟨j, hj⟩, Bool.and_true, testBit_applyGen .swap hx j]
      have h32 : j < 32 := by omega
      have hxor : ∀ a : Fin 16, swapBit a.val = 16 + a.val := by decide
      simp [h32, genBit, hxor ⟨j, hj⟩, Nat.testBit_shiftRight]
    have hHi : maskMenu ((applyGen .swap x) >>> 16) = maskMenu (x &&& 65535) := by
      apply maskMenu_eq_of_testBit; intro j hj
      rw [Nat.testBit_shiftRight, testBit_applyGen .swap hx (16 + j)]
      have h32 : 16 + j < 32 := by omega
      have hxor : ∀ a : Fin 16, swapBit (16 + a.val) = a.val := by decide
      simp [h32, genBit, hxor ⟨j, hj⟩, Nat.testBit_and, h16 ⟨j, hj⟩]
    unfold PosEntails; rw [fourArmPrem_eq_of_maskMenu hLo hHi]
    exact forall_congr' fun K => forall_congr' fun _ =>
      (fourArm_transpose_entails_iff (K := K) _ _).symm

private lemma applyGen_neg_iff (g : SymGen) {x : Nat} (hx : x < 2 ^ 32) :
    NegSep (applyGen g x) ↔ NegSep x := by
  cases g
  · have hEq := applyGen_perm_aux .s01 (Equiv.swap (0 : Fin 4) 1) (fun i => by fin_cases i <;> decide)
      (by decide) (by decide) hx
    unfold NegSep; rw [hEq]
    exact and_congr
      (fourArm_perm_twinLE_iff (K := ℝ) (Equiv.swap (0 : Fin 4) 1) _ _ 2).symm
      (fourArm_perm_twinLE_iff (K := ℂ) (Equiv.swap (0 : Fin 4) 1) _ _ 2).symm
  · have hEq := applyGen_perm_aux .s12 (Equiv.swap (1 : Fin 4) 2) (fun i => by fin_cases i <;> decide)
      (by decide) (by decide) hx
    unfold NegSep; rw [hEq]
    exact and_congr
      (fourArm_perm_twinLE_iff (K := ℝ) (Equiv.swap (1 : Fin 4) 2) _ _ 2).symm
      (fourArm_perm_twinLE_iff (K := ℂ) (Equiv.swap (1 : Fin 4) 2) _ _ 2).symm
  · have hEq := applyGen_perm_aux .s23 (Equiv.swap (2 : Fin 4) 3) (fun i => by fin_cases i <;> decide)
      (by decide) (by decide) hx
    unfold NegSep; rw [hEq]
    exact and_congr
      (fourArm_perm_twinLE_iff (K := ℝ) (Equiv.swap (2 : Fin 4) 3) _ _ 2).symm
      (fourArm_perm_twinLE_iff (K := ℂ) (Equiv.swap (2 : Fin 4) 3) _ _ 2).symm
  · have h16 : ∀ j : Fin 16, (65535 : Nat).testBit j.val = true := by decide
    have hLo : maskMenu ((applyGen .swap x) &&& 65535) = maskMenu (x >>> 16) := by
      apply maskMenu_eq_of_testBit; intro j hj
      rw [Nat.testBit_and, h16 ⟨j, hj⟩, Bool.and_true, testBit_applyGen .swap hx j]
      have h32 : j < 32 := by omega
      have hxor : ∀ a : Fin 16, swapBit a.val = 16 + a.val := by decide
      simp [h32, genBit, hxor ⟨j, hj⟩, Nat.testBit_shiftRight]
    have hHi : maskMenu ((applyGen .swap x) >>> 16) = maskMenu (x &&& 65535) := by
      apply maskMenu_eq_of_testBit; intro j hj
      rw [Nat.testBit_shiftRight, testBit_applyGen .swap hx (16 + j)]
      have h32 : 16 + j < 32 := by omega
      have hxor : ∀ a : Fin 16, swapBit (16 + a.val) = a.val := by decide
      simp [h32, genBit, hxor ⟨j, hj⟩, Nat.testBit_and, h16 ⟨j, hj⟩]
    unfold NegSep; rw [fourArmPrem_eq_of_maskMenu hLo hHi]
    exact and_congr
      (fourArm_transpose_twinLE_iff (K := ℝ) _ _ 2).symm
      (fourArm_transpose_twinLE_iff (K := ℂ) _ _ 2).symm

private lemma applyWord_cons (g : SymGen) (gs : List SymGen) (x : Nat) :
    applyWord (g :: gs) x = applyWord gs (applyGen g x) := rfl

private lemma applyWord_lt (w : List SymGen) {x : Nat} (hx : x < 2 ^ 32) :
    applyWord w x < 2 ^ 32 := by
  induction w generalizing x with
  | nil => exact hx
  | cons g gs ih => rw [applyWord_cons]; exact ih (applyGen_lt g hx)

private lemma applyWord_zero (w : List SymGen) : applyWord w 0 = 0 := by
  induction w with
  | nil => rfl
  | cons g gs ih => rw [applyWord_cons, applyGen_zero]; exact ih

private lemma applyWord_append (w₁ w₂ : List SymGen) (x : Nat) :
    applyWord (w₁ ++ w₂) x = applyWord w₂ (applyWord w₁ x) := by
  unfold applyWord; rw [List.foldl_append]

private lemma applyWord_reverse_left (w : List SymGen) {x : Nat} (hx : x < 2 ^ 32) :
    applyWord w.reverse (applyWord w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons, applyWord_append, applyWord_cons, applyWord_cons, ih (applyGen_lt g hx)]
    exact applyGen_invol g hx

private lemma applyWord_and (w : List SymGen) {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    applyWord w (x &&& y) = applyWord w x &&& applyWord w y := by
  induction w generalizing x y with
  | nil => rfl
  | cons g gs ih =>
    rw [applyWord_cons, applyWord_cons, applyWord_cons, applyGen_and g hx hy]
    exact ih (applyGen_lt g hx) (applyGen_lt g hy)

private lemma applyWord_pos_iff (w : List SymGen) {x : Nat} (hx : x < 2 ^ 32) :
    PosEntails (applyWord w x) ↔ PosEntails x := by
  induction w generalizing x with
  | nil => exact Iff.rfl
  | cons g gs ih =>
    rw [applyWord_cons]
    exact (ih (applyGen_lt g hx)).trans (applyGen_pos_iff g hx)

private lemma applyWord_neg_iff (w : List SymGen) {x : Nat} (hx : x < 2 ^ 32) :
    NegSep (applyWord w x) ↔ NegSep x := by
  induction w generalizing x with
  | nil => exact Iff.rfl
  | cons g gs ih =>
    rw [applyWord_cons]
    exact (ih (applyGen_lt g hx)).trans (applyGen_neg_iff g hx)

private lemma applyWord_covered_iff (w : List SymGen) {x : Nat} (hx : x < 2 ^ 32) :
    FourArmCovered (applyWord w x) ↔ FourArmCovered x :=
  or_congr (applyWord_pos_iff w hx) (applyWord_neg_iff w hx)

private lemma applySym_lt (s : Nat) {x : Nat} (hx : x < 2 ^ 32) : applySym s x < 2 ^ 32 :=
  applyWord_lt (symWord s) hx

private lemma applySymInv_lt (s : Nat) {x : Nat} (hx : x < 2 ^ 32) : applySymInv s x < 2 ^ 32 :=
  applyWord_lt (symWord s).reverse hx

private lemma applySymInv_applySym (s : Nat) {x : Nat} (hx : x < 2 ^ 32) :
    applySymInv s (applySym s x) = x :=
  applyWord_reverse_left (symWord s) hx

private lemma applySymInv_and (s : Nat) {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    applySymInv s (x &&& y) = applySymInv s x &&& applySymInv s y :=
  applyWord_and (symWord s).reverse hx hy

private lemma applySym_pos_iff (s : Nat) {x : Nat} (hx : x < 2 ^ 32) :
    PosEntails (applySym s x) ↔ PosEntails x :=
  applyWord_pos_iff (symWord s) hx

private lemma applySym_neg_iff (s : Nat) {x : Nat} (hx : x < 2 ^ 32) :
    NegSep (applySym s x) ↔ NegSep x :=
  applyWord_neg_iff (symWord s) hx

private lemma applySymInv_covered_iff (s : Nat) {x : Nat} (hx : x < 2 ^ 32) :
    FourArmCovered (applySymInv s x) ↔ FourArmCovered x :=
  applyWord_covered_iff (symWord s).reverse hx

private lemma posEntails_mono {p x : Nat} (hp : (p &&& x) = p) (h : PosEntails p) : PosEntails x := by
  have hbit : ∀ k, p.testBit k = true → x.testBit k = true := fun k hk => by
    have h1 := congrArg (fun n => n.testBit k) hp
    rw [Nat.testBit_and, hk] at h1; simpa using h1
  intro K _
  apply fourArm_entails_mono (f₁ := p &&& 65535) (g₁ := p >>> 16)
  · intro j _ htb
    rw [Nat.testBit_and, Bool.and_eq_true] at htb ⊢
    exact ⟨hbit j htb.1, htb.2⟩
  · intro j _ htb
    rw [Nat.testBit_shiftRight] at htb ⊢
    exact hbit (16 + j) htb
  · exact h K

private lemma negSep_anti {x n : Nat} (hn : (x &&& n) = x) (h : NegSep n) : NegSep x := by
  have hbit : ∀ k, x.testBit k = true → n.testBit k = true := fun k hk => by
    have h1 := congrArg (fun m => m.testBit k) hn
    rw [Nat.testBit_and, hk] at h1; simpa using h1
  refine ⟨fourArm_twinLE_anti ?_ ?_ h.1, fourArm_twinLE_anti ?_ ?_ h.2⟩
  all_goals intro j _ htb
  · rw [Nat.testBit_and, Bool.and_eq_true] at htb ⊢; exact ⟨hbit j htb.1, htb.2⟩
  · rw [Nat.testBit_shiftRight] at htb ⊢; exact hbit (16 + j) htb
  · rw [Nat.testBit_and, Bool.and_eq_true] at htb ⊢; exact ⟨hbit j htb.1, htb.2⟩
  · rw [Nat.testBit_shiftRight] at htb ⊢; exact hbit (16 + j) htb

end SymmetryEngine


/-! ==========================================================================
## Section 2 — Kernel-Checked Verification of All 891 Border Certificates
========================================================================== -/

section BorderVerification

def checkPosEntry (e : Nat × Nat × Bool × List Nat) : Bool :=
  let (f, g, isP, d) := e
  (f < 65536) && (g < 65536) && (if isP then checkWordPath f g d else checkFlipPath f g d)

def checkNegEntry (e : Nat × Nat × Bool × List Nat) : Bool :=
  let (f, g, isC, d) := e
  (f < 65536) && (g < 65536) && (if isC then checkCyclicCert f g d else checkAtomCert f g d)

private lemma pack32_lt {f g : Nat} (hf : f < 65536) (hg : g < 65536) :
    f ||| (g <<< 16) < 2 ^ 32 := by
  refine Nat.or_lt_two_pow (n := 32) (by omega) ?_
  rw [Nat.shiftLeft_eq]; omega

private lemma pack32_lo {f g : Nat} (hf : f < 65536) :
    (f ||| (g <<< 16)) &&& 65535 = f := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hk : k < 16
  · have h65 : ∀ j : Fin 16, (65535 : Nat).testBit j.val = true := by decide
    have hnot : ¬ (16 ≤ k) := by omega
    simp [hnot, h65 ⟨k, hk⟩]
  · have h65 : (65535 : Nat).testBit k = false :=
      testBit_eq_false_of_lt_two_pow (x := 65535) (n := 16) (by norm_num) (by omega)
    have hf0 : f.testBit k = false :=
      testBit_eq_false_of_lt_two_pow (n := 16) (by omega) (by omega)
    simp [h65, hf0]

private lemma pack32_hi {f g : Nat} (hf : f < 65536) :
    (f ||| (g <<< 16)) >>> 16 = g := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
  have hf0 : f.testBit (16 + k) = false :=
    testBit_eq_false_of_lt_two_pow (n := 16) (by omega) (by omega)
  simp [hf0]

private lemma checkPosEntry_sound {e : Nat × Nat × Bool × List Nat} (h : checkPosEntry e = true) :
    let x := e.1 ||| (e.2.1 <<< 16)
    x < 2 ^ 32 ∧ PosEntails x := by
  rcases e with ⟨f, g, isP, d⟩
  simp only [checkPosEntry, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hf, hg⟩, hcert⟩
  refine ⟨pack32_lt hf hg, ?_⟩
  intro K _
  rw [pack32_lo hf, pack32_hi hf]
  cases isP
  · exact checkFlipPath_sound (by simpa using hcert)
  · exact checkWordPath_sound (by simpa using hcert)

private lemma checkNegEntry_sound {e : Nat × Nat × Bool × List Nat} (h : checkNegEntry e = true) :
    let x := e.1 ||| (e.2.1 <<< 16)
    x < 2 ^ 32 ∧ NegSep x := by
  rcases e with ⟨f, g, isC, d⟩
  simp only [checkNegEntry, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hf, hg⟩, hcert⟩
  refine ⟨pack32_lt hf hg, ?_⟩
  unfold NegSep; rw [pack32_lo hf, pack32_hi hf]
  cases isC
  · have hA : checkAtomCert f g d = true := by simpa using hcert
    exact ⟨checkAtomCert_sound hA, checkAtomCert_sound hA⟩
  · have hC : checkCyclicCert f g d = true := by simpa using hcert
    exact ⟨checkCyclicCert_sound_real hC, TwinLE.mono (by omega) (checkCyclicCert_sound_complex hC)⟩

private lemma btree_get_mem_toList {α : Type} (t : BTree α) (i : Nat) {a : α}
    (h : t.get i = some a) : a ∈ t.toList := by
  induction t generalizing i with
  | l x =>
    unfold BTree.get at h
    by_cases hi : i = 0
    · simp only [hi, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h; simp [BTree.toList, h]
    · simp [hi] at h
  | n nL l r ihl ihr =>
    unfold BTree.get at h; simp only [BTree.toList, List.mem_append]
    by_cases hi : i < nL
    · simp only [hi, ↓reduceIte] at h; exact Or.inl (ihl i h)
    · simp only [hi, ↓reduceIte] at h; exact Or.inr (ihr (i - nL) h)

-- 14 kernel-checked positive border chunks (840 minimal entailing orbits)
private lemma posCertChunk0_ok : posCertChunk0.all checkPosEntry = true := by decide
private lemma posCertChunk1_ok : posCertChunk1.all checkPosEntry = true := by decide
private lemma posCertChunk2_ok : posCertChunk2.all checkPosEntry = true := by decide
private lemma posCertChunk3_ok : posCertChunk3.all checkPosEntry = true := by decide
private lemma posCertChunk4_ok : posCertChunk4.all checkPosEntry = true := by decide
private lemma posCertChunk5_ok : posCertChunk5.all checkPosEntry = true := by decide
private lemma posCertChunk6_ok : posCertChunk6.all checkPosEntry = true := by decide
private lemma posCertChunk7_ok : posCertChunk7.all checkPosEntry = true := by decide
private lemma posCertChunk8_ok : posCertChunk8.all checkPosEntry = true := by decide
private lemma posCertChunk9_ok : posCertChunk9.all checkPosEntry = true := by decide
private lemma posCertChunk10_ok : posCertChunk10.all checkPosEntry = true := by decide
private lemma posCertChunk11_ok : posCertChunk11.all checkPosEntry = true := by decide
private lemma posCertChunk12_ok : posCertChunk12.all checkPosEntry = true := by decide
private lemma posCertChunk13_ok : posCertChunk13.all checkPosEntry = true := by decide

-- 2 kernel-checked negative border chunks (51 maximal separating orbits)
private lemma negCertChunk0_ok : negCertChunk0.all checkNegEntry = true := by decide
private lemma negCertChunk1_ok : negCertChunk1.all checkNegEntry = true := by decide

private def allPosCerts : List (Nat × Nat × Bool × List Nat) :=
  posCertChunk0 ++ posCertChunk1 ++ posCertChunk2 ++ posCertChunk3 ++
  posCertChunk4 ++ posCertChunk5 ++ posCertChunk6 ++ posCertChunk7 ++
  posCertChunk8 ++ posCertChunk9 ++ posCertChunk10 ++ posCertChunk11 ++
  posCertChunk12 ++ posCertChunk13

private def allNegCerts : List (Nat × Nat × Bool × List Nat) :=
  negCertChunk0 ++ negCertChunk1

set_option maxRecDepth 4096 in
private lemma posMaskTree_eq_map :
    posMaskTree.toList = allPosCerts.map (fun e => e.1 ||| (e.2.1 <<< 16)) := by decide

private lemma negMaskTree_eq_map :
    negMaskTree.toList = allNegCerts.map (fun e => e.1 ||| (e.2.1 <<< 16)) := by decide

private lemma posMaskTree_get_sound {i x : Nat} (h : posMaskTree.get i = some x) :
    x < 2 ^ 32 ∧ PosEntails x := by
  have hMem : x ∈ allPosCerts.map (fun e => e.1 ||| (e.2.1 <<< 16)) := by
    rw [← posMaskTree_eq_map]; exact btree_get_mem_toList posMaskTree i h
  rcases List.mem_map.mp hMem with ⟨e, he, rfl⟩
  have hAll : allPosCerts.all checkPosEntry = true := by
    simp only [allPosCerts, List.all_append, posCertChunk0_ok, posCertChunk1_ok, posCertChunk2_ok,
      posCertChunk3_ok, posCertChunk4_ok, posCertChunk5_ok, posCertChunk6_ok, posCertChunk7_ok,
      posCertChunk8_ok, posCertChunk9_ok, posCertChunk10_ok, posCertChunk11_ok, posCertChunk12_ok,
      posCertChunk13_ok, Bool.and_self]
  exact checkPosEntry_sound (List.all_eq_true.mp hAll e he)

private lemma negMaskTree_get_sound {i x : Nat} (h : negMaskTree.get i = some x) :
    x < 2 ^ 32 ∧ NegSep x := by
  have hMem : x ∈ allNegCerts.map (fun e => e.1 ||| (e.2.1 <<< 16)) := by
    rw [← negMaskTree_eq_map]; exact btree_get_mem_toList negMaskTree i h
  rcases List.mem_map.mp hMem with ⟨e, he, rfl⟩
  have hAll : allNegCerts.all checkNegEntry = true := by
    simp only [allNegCerts, List.all_append, negCertChunk0_ok, negCertChunk1_ok, Bool.and_self]
  exact checkNegEntry_sound (List.all_eq_true.mp hAll e he)

end BorderVerification


/-! ==========================================================================
## Section 3 — Exhaustive `2^32` Orbit-Splitting Coverage Verification
========================================================================== -/

section CoverageVerification

/-- Verify `k` stabilizer symmetries for an orbit split at bit `b` and accumulate orbit mask. -/
def checkOrbitSyms (lo hi b : Nat) : Nat → Nat → List Nat → Option (Nat × List Nat)
  | 0, accOm, rest => some (accOm, rest)
  | k + 1, accOm, s :: rest =>
    if s < 48 && applySym s lo == lo && applySym s hi == hi then
      checkOrbitSyms lo hi b k (accOm ||| applySym s (1 <<< b)) rest
    else none
  | _ + 1, _, [] => none

/-- Structurally recursive preorder interval-splitting verifier (with optional frontier oracle). -/
def checkStream (frontBox : Nat → Nat × Nat) (nFront : Nat) :
    Nat → Nat → Nat → List Nat → Option (List Nat)
  | 0, _, _, _ => none
  | fuel + 1, lo, hi, code :: rest =>
    let tag := code &&& 7
    let arg := code >>> 3
    if tag == 0 then
      let ps := arg % 48
      let pi := arg / 48
      match posMaskTree.get pi with
      | some pm =>
        let p := applySym ps pm
        if (p &&& lo) == p then some rest else none
      | none => none
    else if tag == 1 then
      let ns := arg % 48
      let ni := arg / 48
      match negMaskTree.get ni with
      | some nm =>
        let n := applySym ns nm
        if (hi &&& n) == hi then some rest else none
      | none => none
    else if tag == 2 then
      if arg < 32 then
        match checkStream frontBox nFront fuel lo (hi &&& (all32 ^^^ (1 <<< arg))) rest with
        | some rest1 => checkStream frontBox nFront fuel (lo ||| (1 <<< arg)) hi rest1
        | none => none
      else none
    else if tag == 3 then
      let b := arg % 32
      let k := arg / 32
      match checkOrbitSyms lo hi b k (1 <<< b) rest with
      | some (om, rest0) =>
        match checkStream frontBox nFront fuel lo (hi &&& (all32 ^^^ om)) rest0 with
        | some rest1 => checkStream frontBox nFront fuel (lo ||| (1 <<< b)) hi rest1
        | none => none
      | none => none
    else if tag == 4 then
      if arg < nFront && frontBox arg == (lo, hi) then some rest else none
    else none
  | _ + 1, _, _, [] => none

/-- Semantic meaning of covering interval `[lo, hi]`: every `x < 2^32` with `lo ⊆ x ⊆ hi`
satisfies `FourArmCovered x`. -/
def IntervalCovered (lo hi : Nat) : Prop :=
  ∀ x : Nat, x < 2 ^ 32 → (lo &&& x) = lo → (x &&& hi) = x → FourArmCovered x

private lemma bit_sub_trans {a b c : Nat} (h1 : (a &&& b) = a) (h2 : (b &&& c) = b) :
    (a &&& c) = a := by
  apply Nat.eq_of_testBit_eq; intro k
  have h1k := congrArg (fun n => n.testBit k) h1
  have h2k := congrArg (fun n => n.testBit k) h2
  rw [Nat.testBit_and] at h1k h2k ⊢
  cases ha : a.testBit k <;> cases hb : b.testBit k <;> cases hc : c.testBit k <;> simp_all

private lemma bit_clear_sub {x hi m : Nat} (hx : x < 2 ^ 32)
    (hhi : (x &&& hi) = x) (hzero : (x &&& m) = 0) :
    (x &&& (hi &&& (all32 ^^^ m))) = x := by
  apply Nat.eq_of_testBit_eq; intro k
  have hhk := congrArg (fun n => n.testBit k) hhi
  have hzk := congrArg (fun n => n.testBit k) hzero
  rw [Nat.testBit_and] at hhk hzk
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor]
  by_cases hk : k < 32
  · have ha32 : ∀ j : Fin 32, all32.testBit j.val = true := by decide
    rw [ha32 ⟨k, hk⟩]
    cases hx' : x.testBit k <;> cases hh' : hi.testBit k <;> cases hm' : m.testBit k <;> simp_all
  · have hx0 : x.testBit k = false := testBit_eq_false_of_lt_two_pow (n := 32) hx (by omega)
    simp [hx0]

private lemma bit_set_sub {lo x b : Nat} (hlo : (lo &&& x) = lo) (hb : x.testBit b = true) :
    ((lo ||| (1 <<< b)) &&& x) = lo ||| (1 <<< b) := by
  apply Nat.eq_of_testBit_eq; intro k
  have hlk := congrArg (fun n => n.testBit k) hlo
  rw [Nat.testBit_and] at hlk
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hbk : b = k
  · subst hbk; simp [hb]
  · have hsh : (decide (b ≤ k) && (1 : Nat).testBit (k - b)) = false := by
      by_cases hle : b ≤ k
      · simp [hle, testBit_eq_false_of_lt_two_pow (x := 1) (n := 1) (i := k - b) (by norm_num) (by omega)]
      · simp [hle]
    rw [hsh]; simpa using hlk

private lemma and_one_shiftLeft_ne_zero_iff {x b : Nat} :
    (x &&& (1 <<< b)) ≠ 0 ↔ x.testBit b = true := by
  constructor
  · intro hne
    by_contra hF
    apply hne; apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit]
    by_cases hbk : b = k
    · subst hbk; simp [Bool.eq_false_iff.mpr hF]
    · by_cases hle : b ≤ k
      · simp [hle, testBit_eq_false_of_lt_two_pow (x := 1) (n := 1) (i := k - b) (by norm_num) (by omega)]
      · simp [hle]
  · intro hb h0
    have hk := congrArg (fun n => n.testBit b) h0
    simp [Nat.testBit_and, Nat.testBit_shiftLeft, hb] at hk

private lemma one_shiftLeft_lt32 {b : Nat} (hb : b < 32) : 1 <<< b < 2 ^ 32 := by
  rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) hb

private lemma checkOrbitSyms_sound (lo hi b : Nat) (_hb : b < 32) :
    ∀ (k accOm : Nat) (rest : List Nat) (om : Nat) (rest0 : List Nat),
      checkOrbitSyms lo hi b k accOm rest = some (om, rest0) →
      ∀ x : Nat, x < 2 ^ 32 → (x &&& om) ≠ 0 →
        (x &&& accOm) ≠ 0 ∨
        ∃ s, applySym s lo = lo ∧ applySym s hi = hi ∧ (x &&& applySym s (1 <<< b)) ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro accOm rest om rest0 h x _ hx
    simp only [checkOrbitSyms, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1]; exact Or.inl hx
  | succ k ih =>
    intro accOm rest om rest0 h x hx hne
    cases rest with
    | nil => simp [checkOrbitSyms] at h
    | cons s rs =>
      unfold checkOrbitSyms at h
      by_cases hcond : (s < 48 && applySym s lo == lo && applySym s hi == hi) = true
      · simp only [hcond, ↓reduceIte] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        rcases ih (accOm ||| applySym s (1 <<< b)) rs om rest0 h x hx hne with hAcc | hEx
        · by_cases hA : (x &&& accOm) = 0
          · right; refine ⟨s, hcond.1.2, hcond.2, ?_⟩
            intro hS; apply hAcc; apply Nat.eq_of_testBit_eq; intro j
            have hAj := congrArg (fun n => n.testBit j) hA
            have hSj := congrArg (fun n => n.testBit j) hS
            rw [Nat.testBit_and, Nat.zero_testBit] at hAj hSj
            rw [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit]
            cases hx' : x.testBit j <;> cases ha' : accOm.testBit j <;>
              cases hs' : (applySym s (1 <<< b)).testBit j <;> simp_all
          · exact Or.inl hA
        · exact Or.inr hEx
      · simp [Bool.eq_false_iff.mpr hcond] at h

private lemma checkStream_sound (frontBox : Nat → Nat × Nat) (nFront : Nat)
    (hFront : ∀ k, k < nFront → IntervalCovered (frontBox k).1 (frontBox k).2) :
    ∀ (fuel lo hi : Nat) (stream rest : List Nat),
      lo < 2 ^ 32 → hi < 2 ^ 32 →
      checkStream frontBox nFront fuel lo hi stream = some rest →
      IntervalCovered lo hi := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; simp [checkStream] at h
  | succ fuel ih =>
    intro lo hi stream rest hlo hhi h
    cases stream with
    | nil => simp [checkStream] at h
    | cons code rs =>
      unfold checkStream at h
      set tag := code &&& 7
      set arg := code >>> 3
      by_cases h0 : tag = 0
      · simp only [h0, beq_self_eq_true, ↓reduceIte] at h
        cases hget : posMaskTree.get (arg / 48) with
        | none => rw [hget] at h; simp at h
        | some pm =>
          rw [hget] at h; dsimp only at h
          by_cases hsub : ((applySym (arg % 48) pm &&& lo) == applySym (arg % 48) pm) = true
          · simp only [hsub, ↓reduceIte] at h
            have hsub' : (applySym (arg % 48) pm &&& lo) = applySym (arg % 48) pm := beq_iff_eq.mp hsub
            rcases posMaskTree_get_sound hget with ⟨hpmLt, hpmPos⟩
            have hpPos : PosEntails (applySym (arg % 48) pm) := (applySym_pos_iff (arg % 48) hpmLt).mpr hpmPos
            intro x _ hloX _
            exact Or.inl (posEntails_mono (bit_sub_trans hsub' hloX) hpPos)
          · simp [Bool.eq_false_iff.mpr hsub] at h
      · simp only [h0, beq_iff_eq, ↓reduceIte] at h
        by_cases h1 : tag = 1
        · simp only [h1, ↓reduceIte] at h
          cases hget : negMaskTree.get (arg / 48) with
          | none => rw [hget] at h; simp at h
          | some nm =>
            rw [hget] at h; dsimp only at h
            by_cases hsub : (hi &&& applySym (arg % 48) nm) = hi
            · rcases negMaskTree_get_sound hget with ⟨hnmLt, hnmNeg⟩
              have hnNeg : NegSep (applySym (arg % 48) nm) := (applySym_neg_iff (arg % 48) hnmLt).mpr hnmNeg
              intro x _ _ hxHi
              exact Or.inr (negSep_anti (bit_sub_trans hxHi hsub) hnNeg)
            · simp [hsub] at h
        · simp only [h1, ↓reduceIte] at h
          by_cases h2 : tag = 2
          · simp only [h2, ↓reduceIte] at h
            by_cases hb : arg < 32
            · simp only [hb, ↓reduceIte] at h
              cases hc0 : checkStream frontBox nFront fuel lo (hi &&& (all32 ^^^ (1 <<< arg))) rs with
              | none => rw [hc0] at h; simp at h
              | some rs1 =>
                rw [hc0] at h; dsimp only at h
                have hHi0 : hi &&& (all32 ^^^ (1 <<< arg)) < 2 ^ 32 := lt_of_le_of_lt Nat.and_le_left hhi
                have hLo1 : lo ||| (1 <<< arg) < 2 ^ 32 :=
                  Nat.or_lt_two_pow (n := 32) hlo (one_shiftLeft_lt32 hb)
                have hCov0 := ih lo _ rs rs1 hlo hHi0 hc0
                have hCov1 := ih _ hi rs1 rest hLo1 hhi h
                intro x hx hloX hxHi
                by_cases htb : x.testBit arg = true
                · exact hCov1 x hx (bit_set_sub hloX htb) hxHi
                · have hzero : (x &&& (1 <<< arg)) = 0 := by
                    by_contra hne; exact htb (and_one_shiftLeft_ne_zero_iff.mp hne)
                  exact hCov0 x hx hloX (bit_clear_sub hx hxHi hzero)
            · simp [hb] at h
          · simp only [h2, ↓reduceIte] at h
            by_cases h3 : tag = 3
            · simp only [h3, ↓reduceIte] at h
              set b := arg % 32
              have hb : b < 32 := Nat.mod_lt arg (by omega)
              cases horb : checkOrbitSyms lo hi b (arg / 32) (1 <<< b) rs with
              | none => rw [horb] at h; simp at h
              | some pair =>
                rcases pair with ⟨om, rs0⟩
                rw [horb] at h; dsimp only at h
                cases hc0 : checkStream frontBox nFront fuel lo (hi &&& (all32 ^^^ om)) rs0 with
                | none => rw [hc0] at h; simp at h
                | some rs1 =>
                  rw [hc0] at h; dsimp only at h
                  have hHi0 : hi &&& (all32 ^^^ om) < 2 ^ 32 := lt_of_le_of_lt Nat.and_le_left hhi
                  have hLo1 : lo ||| (1 <<< b) < 2 ^ 32 :=
                    Nat.or_lt_two_pow (n := 32) hlo (one_shiftLeft_lt32 hb)
                  have hCov0 := ih lo _ rs0 rs1 hlo hHi0 hc0
                  have hCov1 := ih _ hi rs1 rest hLo1 hhi h
                  intro x hx hloX hxHi
                  by_cases hOm0 : (x &&& om) = 0
                  · exact hCov0 x hx hloX (bit_clear_sub hx hxHi hOm0)
                  · rcases checkOrbitSyms_sound lo hi b hb (arg / 32) (1 <<< b) rs om rs0 horb x hx hOm0 with
                      hBase | ⟨s, hSlo, hShi, hSbit⟩
                    · exact hCov1 x hx (bit_set_sub hloX (and_one_shiftLeft_ne_zero_iff.mp hBase)) hxHi
                    · set x' := applySymInv s x
                      have hx'Lt : x' < 2 ^ 32 := applySymInv_lt s hx
                      have hSloInv : applySymInv s lo = lo := by
                        calc applySymInv s lo = applySymInv s (applySym s lo) := by rw [hSlo]
                          _ = lo := applySymInv_applySym s hlo
                      have hShiInv : applySymInv s hi = hi := by
                        calc applySymInv s hi = applySymInv s (applySym s hi) := by rw [hShi]
                          _ = hi := applySymInv_applySym s hhi
                      have hloX' : (lo &&& x') = lo := by
                        rw [← hSloInv, ← applySymInv_and s hlo hx, hloX]
                      have hx'Hi : (x' &&& hi) = x' := by
                        rw [← hShiInv, ← applySymInv_and s hx hhi, hxHi]
                      have htb' : x'.testBit b = true := by
                        apply and_one_shiftLeft_ne_zero_iff.mp
                        intro h0
                        apply hSbit
                        have hBitLt : 1 <<< b < 2 ^ 32 := one_shiftLeft_lt32 hb
                        have hSymBitLt : applySym s (1 <<< b) < 2 ^ 32 := applySym_lt s hBitLt
                        have hInvAnd : applySymInv s (x &&& applySym s (1 <<< b)) = x' &&& (1 <<< b) := by
                          rw [applySymInv_and s hx hSymBitLt, applySymInv_applySym s hBitLt]
                        have hInv0 : applySymInv s (x &&& applySym s (1 <<< b)) = 0 := hInvAnd.trans h0
                        have hZero := applyWord_zero (symWord s)
                        have hCancel : applyWord (symWord s) (applyWord (symWord s).reverse
                            (x &&& applySym s (1 <<< b))) = x &&& applySym s (1 <<< b) := by
                          have hRev := applyWord_reverse_left (symWord s).reverse
                            (x := x &&& applySym s (1 <<< b)) (lt_of_le_of_lt Nat.and_le_left hx)
                          simpa only [List.reverse_reverse] using hRev
                        rw [← hCancel]
                        change applyWord (symWord s) (applySymInv s (x &&& applySym s (1 <<< b))) = 0
                        rw [hInv0]; exact hZero
                      exact (applySymInv_covered_iff s hx).mp
                        (hCov1 x' hx'Lt (bit_set_sub hloX' htb') hx'Hi)
            · simp only [h3, ↓reduceIte] at h
              by_cases h4 : tag = 4
              · simp only [h4, ↓reduceIte] at h
                by_cases hf : (arg < nFront && frontBox arg == (lo, hi)) = true
                · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
                  have hC := hFront arg hf.1
                  rwa [hf.2] at hC
                · simp [Bool.eq_false_iff.mpr hf] at h
              · simp [h4] at h

-- 30 independent kernel-checked coverage chunks (each ≤ 870 ints)
private lemma coverChunk0_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 0).1 (coverBox 0).2 coverChunk0 = some [] := by decide
private lemma coverChunk1_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 1).1 (coverBox 1).2 coverChunk1 = some [] := by decide
private lemma coverChunk2_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 2).1 (coverBox 2).2 coverChunk2 = some [] := by decide
private lemma coverChunk3_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 3).1 (coverBox 3).2 coverChunk3 = some [] := by decide
private lemma coverChunk4_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 4).1 (coverBox 4).2 coverChunk4 = some [] := by decide
private lemma coverChunk5_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 5).1 (coverBox 5).2 coverChunk5 = some [] := by decide
private lemma coverChunk6_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 6).1 (coverBox 6).2 coverChunk6 = some [] := by decide
private lemma coverChunk7_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 7).1 (coverBox 7).2 coverChunk7 = some [] := by decide
private lemma coverChunk8_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 8).1 (coverBox 8).2 coverChunk8 = some [] := by decide
private lemma coverChunk9_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 9).1 (coverBox 9).2 coverChunk9 = some [] := by decide
private lemma coverChunk10_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 10).1 (coverBox 10).2 coverChunk10 = some [] := by decide
private lemma coverChunk11_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 11).1 (coverBox 11).2 coverChunk11 = some [] := by decide
private lemma coverChunk12_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 12).1 (coverBox 12).2 coverChunk12 = some [] := by decide
private lemma coverChunk13_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 13).1 (coverBox 13).2 coverChunk13 = some [] := by decide
private lemma coverChunk14_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 14).1 (coverBox 14).2 coverChunk14 = some [] := by decide
private lemma coverChunk15_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 15).1 (coverBox 15).2 coverChunk15 = some [] := by decide
private lemma coverChunk16_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 16).1 (coverBox 16).2 coverChunk16 = some [] := by decide
private lemma coverChunk17_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 17).1 (coverBox 17).2 coverChunk17 = some [] := by decide
private lemma coverChunk18_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 18).1 (coverBox 18).2 coverChunk18 = some [] := by decide
private lemma coverChunk19_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 19).1 (coverBox 19).2 coverChunk19 = some [] := by decide
private lemma coverChunk20_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 20).1 (coverBox 20).2 coverChunk20 = some [] := by decide
private lemma coverChunk21_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 21).1 (coverBox 21).2 coverChunk21 = some [] := by decide
private lemma coverChunk22_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 22).1 (coverBox 22).2 coverChunk22 = some [] := by decide
private lemma coverChunk23_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 23).1 (coverBox 23).2 coverChunk23 = some [] := by decide
private lemma coverChunk24_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 24).1 (coverBox 24).2 coverChunk24 = some [] := by decide
private lemma coverChunk25_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 25).1 (coverBox 25).2 coverChunk25 = some [] := by decide
private lemma coverChunk26_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 26).1 (coverBox 26).2 coverChunk26 = some [] := by decide
private lemma coverChunk27_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 27).1 (coverBox 27).2 coverChunk27 = some [] := by decide
private lemma coverChunk28_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 28).1 (coverBox 28).2 coverChunk28 = some [] := by decide
private lemma coverChunk29_ok : checkStream (fun _ => (0, 0)) 0 64 (coverBox 29).1 (coverBox 29).2 coverChunk29 = some [] := by decide

private lemma coverRoot_ok :
    checkStream coverBox numCoverChunks 64 0 all32 coverRootStream = some [] := by decide

private lemma coverBox_lt : ∀ k : Fin 30, (coverBox k.val).1 < 2 ^ 32 ∧ (coverBox k.val).2 < 2 ^ 32 := by
  decide

private lemma coverFront_covered (k : Nat) (hk : k < numCoverChunks) :
    IntervalCovered (coverBox k).1 (coverBox k).2 := by
  have hlt := coverBox_lt ⟨k, hk⟩
  have hVac : ∀ j, j < 0 → IntervalCovered ((fun _ => (0, 0)) j).1 ((fun _ => (0, 0)) j).2 :=
    fun _ hj => absurd hj (Nat.not_lt_zero _)
  match k, hk, hlt with
  | 0, _, hlt => exact checkStream_sound _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 coverChunk0_ok
  | 1, _, hlt => exact checkStream_sound _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 coverChunk1_ok
  | 2, _, hlt => exact checkStream_sound _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 coverChunk2_ok
  | 3, _, hlt => exact checkStream_sound _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 coverChunk3_ok
  | 4, _, hlt => exact checkStream_sound _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 coverChunk4_ok
  | 5, _, hlt => exact checkStream_sound _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 coverChunk5_ok
  | 6, _, hlt => exact checkStream_sound _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 coverChunk6_ok
  | 7, _, hlt => exact checkStream_sound _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 coverChunk7_ok
  | 8, _, hlt => exact checkStream_sound _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 coverChunk8_ok
  | 9, _, hlt => exact checkStream_sound _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 coverChunk9_ok
  | 10, _, hlt => exact checkStream_sound _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 coverChunk10_ok
  | 11, _, hlt => exact checkStream_sound _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 coverChunk11_ok
  | 12, _, hlt => exact checkStream_sound _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 coverChunk12_ok
  | 13, _, hlt => exact checkStream_sound _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 coverChunk13_ok
  | 14, _, hlt => exact checkStream_sound _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 coverChunk14_ok
  | 15, _, hlt => exact checkStream_sound _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 coverChunk15_ok
  | 16, _, hlt => exact checkStream_sound _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 coverChunk16_ok
  | 17, _, hlt => exact checkStream_sound _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 coverChunk17_ok
  | 18, _, hlt => exact checkStream_sound _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 coverChunk18_ok
  | 19, _, hlt => exact checkStream_sound _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 coverChunk19_ok
  | 20, _, hlt => exact checkStream_sound _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 coverChunk20_ok
  | 21, _, hlt => exact checkStream_sound _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 coverChunk21_ok
  | 22, _, hlt => exact checkStream_sound _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 coverChunk22_ok
  | 23, _, hlt => exact checkStream_sound _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 coverChunk23_ok
  | 24, _, hlt => exact checkStream_sound _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 coverChunk24_ok
  | 25, _, hlt => exact checkStream_sound _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 coverChunk25_ok
  | 26, _, hlt => exact checkStream_sound _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 coverChunk26_ok
  | 27, _, hlt => exact checkStream_sound _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 coverChunk27_ok
  | 28, _, hlt => exact checkStream_sound _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 coverChunk28_ok
  | 29, _, hlt => exact checkStream_sound _ 0 hVac 64 _ _ _ _ hlt.1 hlt.2 coverChunk29_ok
  | _ + 30, hk, _ => exfalso; simp only [numCoverChunks] at hk; omega

/-- **Exhaustive `2^32` Coverage Theorem:** EVERY 32-bit mask pair `x < 2^32` either entails
over every field `K` or admits width-`≤ 2` separating twins over BOTH `ℝ` and `ℂ`! -/
theorem fourArm_all_covered (x : Nat) (hx : x < 2 ^ 32) : FourArmCovered x := by
  have hRoot : IntervalCovered 0 all32 :=
    checkStream_sound coverBox numCoverChunks coverFront_covered 64 0 all32 coverRootStream []
      (by norm_num) (by decide) coverRoot_ok
  apply hRoot x hx (by simp)
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and]
  by_cases hk : k < 32
  · have ha32 : ∀ j : Fin 32, all32.testBit j.val = true := by decide
    simp [ha32 ⟨k, hk⟩]
  · have hx0 : x.testBit k = false := testBit_eq_false_of_lt_two_pow (n := 32) hx (by omega)
    simp [hx0]

end CoverageVerification


/-! ==========================================================================
## Section 4 — Headline Sharp Cutoff `2` Theorems (No-Midpoint & With-Midpoints)
========================================================================== -/

section HeadlineTheorems

/-- **No-Midpoint 4-Arm Cutoff `2` over `ℝ` (All `2^32` Labelled Mask Pairs):** -/
theorem fourArm_noMid_cutoff_two_real (f g : Nat) (hf : f < 65536) (hg : g < 65536) :
    ¬ HyperTNEntailsK ℝ (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (fourArmPrem f g)) ↔
      TwinLE ℝ (thetaMArmInc 4) (fourArmPrem f g) 2 := by
  refine ⟨fun hNot => ?_, TwinLE.not_hyperTNEntailsK⟩
  rcases fourArm_all_covered (f ||| (g <<< 16)) (pack32_lt hf hg) with hPos | hNeg
  · exfalso; apply hNot
    have hR := hPos ℝ
    rwa [pack32_lo hf, pack32_hi hf] at hR
  · have hTw := hNeg.1
    rwa [pack32_lo hf, pack32_hi hf] at hTw

/-- **No-Midpoint 4-Arm Cutoff `2` over `ℂ` (All `2^32` Labelled Mask Pairs):** -/
theorem fourArm_noMid_cutoff_two_complex (f g : Nat) (hf : f < 65536) (hg : g < 65536) :
    ¬ HyperTNEntailsK ℂ (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (fourArmPrem f g)) ↔
      TwinLE ℂ (thetaMArmInc 4) (fourArmPrem f g) 2 := by
  refine ⟨fun hNot => ?_, TwinLE.not_hyperTNEntailsK⟩
  rcases fourArm_all_covered (f ||| (g <<< 16)) (pack32_lt hf hg) with hPos | hNeg
  · exfalso; apply hNot
    have hC := hPos ℂ
    rwa [pack32_lo hf, pack32_hi hf] at hC
  · have hTw := hNeg.2
    rwa [pack32_lo hf, pack32_hi hf] at hTw

/-- **HEADLINE THEOREM (`fourArm_sharp_cutoff_two_real`):**
Over `ℝ`, EVERY separate-hub 4-arm family `(S, T)` has sharp uniform separator width cutoff `2`
(upper bound `≤ 2` across all `2^32` families + sharp lower bound at `(f = 1, g = 488)`). -/
theorem fourArm_sharp_cutoff_two_real :
    (∀ (S T : Finset (Finset (Fin 4))),
      ¬ HyperTNEntailsK ℝ (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (sepHubPremM S T ∅)) ↔
        TwinLE ℝ (thetaMArmInc 4) (sepHubPremM S T ∅) 2) ∧
    (¬ TwinLE ℝ (thetaMArmInc 4) (fourArmPrem 1 488) 1 ∧
      TwinLE ℝ (thetaMArmInc 4) (fourArmPrem 1 488) 2) := by
  refine ⟨fun S T => ?_, fourArm_sharp_not_dim1, fourArm_sharp_twin_dim2⟩
  have hEq : fourArmPrem (menuMask S) (menuMask T) = sepHubPremM S T ∅ := by
    simp [fourArmPrem, maskMenu_menuMask]
  rw [← hEq]
  exact fourArm_noMid_cutoff_two_real (menuMask S) (menuMask T) (menuMask_lt S) (menuMask_lt T)

/-- **HEADLINE THEOREM (`fourArm_sharp_cutoff_two_complex`):**
Over `ℂ`, EVERY separate-hub 4-arm family `(S, T)` has sharp uniform separator width cutoff `2`
(upper bound `≤ 2` across all `2^32` families + sharp lower bound at `(f = 1, g = 488)`). -/
theorem fourArm_sharp_cutoff_two_complex :
    (∀ (S T : Finset (Finset (Fin 4))),
      ¬ HyperTNEntailsK ℂ (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (sepHubPremM S T ∅)) ↔
        TwinLE ℂ (thetaMArmInc 4) (sepHubPremM S T ∅) 2) ∧
    (¬ TwinLE ℂ (thetaMArmInc 4) (fourArmPrem 1 488) 1 ∧
      TwinLE ℂ (thetaMArmInc 4) (fourArmPrem 1 488) 2) := by
  refine ⟨fun S T => ?_, fourArm_sharp_not_dim1, fourArm_sharp_twin_dim2⟩
  have hEq : fourArmPrem (menuMask S) (menuMask T) = sepHubPremM S T ∅ := by
    simp [fourArmPrem, maskMenu_menuMask]
  rw [← hEq]
  exact fourArm_noMid_cutoff_two_complex (menuMask S) (menuMask T) (menuMask_lt S) (menuMask_lt T)

/-- **HEADLINE THEOREM (`fourArm_withMidpoints_cutoff_two_real`):**
Over `ℝ`, EVERY separate-hub 4-arm family `(S, T, O)` with arbitrary optional midpoint
observations `O : Finset (Fin 4)` satisfies sharp uniform separator width cutoff `2`! -/
theorem fourArm_withMidpoints_cutoff_two_real
    (S T : Finset (Finset (Fin 4))) (O : Finset (Fin 4)) :
    ¬ HyperTNEntailsK ℝ (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (sepHubPremM S T O)) ↔
      TwinLE ℝ (thetaMArmInc 4) (sepHubPremM S T O) 2 :=
  ⟨fourArm_observedMid_cutoff_two_of_noMid_real
    (fun f g hf hg => (fourArm_noMid_cutoff_two_real f g hf hg).mp) S T O,
   TwinLE.not_hyperTNEntailsK⟩

/-- **HEADLINE THEOREM (`fourArm_withMidpoints_cutoff_two_complex`):**
Over `ℂ`, EVERY separate-hub 4-arm family `(S, T, O)` with arbitrary optional midpoint
observations `O : Finset (Fin 4)` satisfies sharp uniform separator width cutoff `2`! -/
theorem fourArm_withMidpoints_cutoff_two_complex
    (S T : Finset (Finset (Fin 4))) (O : Finset (Fin 4)) :
    ¬ HyperTNEntailsK ℂ (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (sepHubPremM S T O)) ↔
      TwinLE ℂ (thetaMArmInc 4) (sepHubPremM S T O) 2 :=
  ⟨fourArm_observedMid_cutoff_two_of_noMid_complex
    (fun f g hf hg => (fourArm_noMid_cutoff_two_complex f g hf hg).mp) S T O,
   TwinLE.not_hyperTNEntailsK⟩

end HeadlineTheorems

end FourArmBorderCert
end R17
end Causality
