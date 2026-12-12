import Causality.TCFourArmCutoffAndTheta322Ranks

/-!
# Module 146 (Subfile 3A) — Four-Arm `Θ(2,2,2,2)` Word Calculus, Partial-Injection Pencils,
#                             Modular Characters, Observed Midpoint Deletion, & Sharpness

Clean verification engine + soundness theorems for the Round 17b sharp width-`2` classification
of all separate-hub four-arm families (`17b-four-arm-sharp.md`):

1. **Mask-Pair Encoding, Monotonicity, & `S₄ × ℤ₂` Orbit Transport (`maskMenu`, `fourArmPrem`):**
   - `maskMenu`, `menuMask`, `fourArmPrem`, `fourArm_entails_mono`, `fourArm_twinLE_anti`,
     `fourArm_perm_entails_iff`, `fourArm_transpose_entails_iff`, `fourArm_orbit_entails_iff`,
     `fourArm_orbit_twinLE_iff`.
2. **Positive Certificate Soundness (`checkWordPath`, `checkFlipPath`):**
   - `checkWordPath_sound` (`'P'` 3-letter alternating inner-inverse word paths, over EVERY field `K`).
   - `checkFlipPath_sound` (`'F'` primitive color-flip paths, over EVERY field `K`).
3. **Negative Width-`≤ 2` Certificate Soundness (`checkAtomCert`, `checkCyclicCert`):**
   - `checkAtomCert_sound` (`'A'` 6 partial-injection pencils + hub indicators, over EVERY
     characteristic-0 field `K`, plus `checkAtomCert_sound_of_cast_ne` over ANY field `K`).
   - `checkCyclicCert_sound_complex` (`TwinLE ℂ ... 1`) and `checkCyclicCert_sound_real`
     (`TwinLE ℝ ... 2`, via `TCDegree2Realification.evalSubTN_realifyT`).
4. **Observed Midpoint Deletion & Sharp Width-2 Lower Bound:**
   - `fourArm_observedMid_cutoff_two_of_noMid_real` / `_complex` (reusing `#143`'s
     `fixedMidpoint_delete_axis` + `#137`'s 3-arm cutoff `2`).
   - `fourArm_sharp_not_dim1` (`(-1, -1, -1, 3, 1)` scalar proof over EVERY field `K`) &
     `fourArm_sharp_twin_dim2` (explicit rational `{0, 1}` width-2 twin `1 ≠ 0` over EVERY field `K`).
-/

set_option autoImplicit false

namespace Causality
namespace R17
namespace FourArmWordsAndWitnesses

open scoped BigOperators Matrix
open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCDegree2Realification
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCAffRelLiftAndDiamondSpan
open Causality.TCTwoPortNoGoAndAbelianCompiler (hnTensorK_empty_ne_iff)
open Causality.TCTheta222AndFigure8ClosedLobes hiding theta122Inc
open Causality.TCMultiPortNoGoAndTheta122 hiding theta122Inc
open Causality.TCSharpDimJumpAndFieldSqrtNegOne
open Causality.TCSeparateTheta222AndMixedWedge
open Causality.TCFourArmCutoffAndTheta322Ranks

/-! ==========================================================================
## Section 1 — Mask-Pair Encoding, Monotonicity, & `S₄ × ℤ₂` Orbit Transport
========================================================================== -/

section MaskEncoding

/-- Decode a 16-bit integer menu `f` into a family of 4-arm masks. -/
def maskMenu (f : Nat) : Finset (Finset (Fin 4)) :=
  Finset.univ.filter fun U : Finset (Fin 4) => f.testBit (fin4ToNat U) = true

lemma mem_maskMenu_iff (f : Nat) (U : Finset (Fin 4)) :
    U ∈ maskMenu f ↔ f.testBit (fin4ToNat U) = true := by
  simp [maskMenu]

lemma natToFin4_mem_maskMenu_iff (f : Nat) {j : Nat} (hj : j < 16) :
    natToFin4 j ∈ maskMenu f ↔ f.testBit j = true := by
  simp [maskMenu, fin4ToNat_natToFin4 hj]

/-- Encode a family `S` of 4-arm masks into a 16-bit integer `0 ≤ menuMask S < 65536`. -/
def menuMask (S : Finset (Finset (Fin 4))) : Nat :=
  (List.range 16).foldl (fun acc j =>
    if natToFin4 j ∈ S then acc ||| (1 <<< j) else acc) 0

private lemma testBit_one_shiftLeft (k j : Nat) :
    (1 <<< k).testBit j = decide (k = j) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hkj : k = j
  · subst hkj; simp
  · by_cases hle : k ≤ j
    · have h0 : (1 : Nat).testBit (j - k) = false :=
        testBit_eq_false_of_lt_two_pow (x := 1) (n := 1) (i := j - k) (by norm_num) (by omega)
      simp [hle, hkj, h0]
    · simp [hle, hkj]

private lemma testBit_foldl_or_shift (l : List Nat) (p : Nat → Bool) (acc k : Nat) :
    (l.foldl (fun a j => if p j then a ||| (1 <<< j) else a) acc).testBit k =
      (acc.testBit k || (k ∈ l && p k)) := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    by_cases hp : p x = true
    · simp only [hp, ↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft]
      by_cases hkx : k = x
      · subst hkx; simp [hp]
      · have hxk : x ≠ k := fun h => hkx h.symm
        simp [hkx, hxk]
    · have hpF : p x = false := Bool.eq_false_iff.mpr hp
      simp only [hpF, Bool.false_eq_true, ↓reduceIte]
      by_cases hkx : k = x
      · subst hkx; simp [hpF]
      · simp [hkx]

lemma testBit_menuMask (S : Finset (Finset (Fin 4))) (j : Nat) :
    (menuMask S).testBit j = (decide (j < 16) && decide (natToFin4 j ∈ S)) := by
  unfold menuMask
  simpa [List.mem_range] using
    testBit_foldl_or_shift (List.range 16) (fun i => decide (natToFin4 i ∈ S)) 0 j

lemma menuMask_lt (S : Finset (Finset (Fin 4))) : menuMask S < 65536 := by
  have hle : ∀ (l : List Nat) (acc : Nat), (∀ x ∈ l, x < 16) → acc < 2 ^ 16 →
      l.foldl (fun a j => if natToFin4 j ∈ S then a ||| (1 <<< j) else a) acc < 2 ^ 16 := by
    intro l
    induction l with
    | nil => intro acc _ hacc; exact hacc
    | cons x xs ih =>
      intro acc hlt hacc
      simp only [List.foldl_cons]
      apply ih _ (fun y hy => hlt y (List.mem_cons_of_mem x hy))
      by_cases hMem : natToFin4 x ∈ S
      · simp only [hMem, ↓reduceIte]
        have hsh : 1 <<< x < 2 ^ 16 := by
          rw [Nat.shiftLeft_eq, one_mul]
          exact Nat.pow_lt_pow_right (by omega) (hlt x (List.mem_cons_self ..))
        exact Nat.or_lt_two_pow (n := 16) hacc hsh
      · simp only [hMem, ↓reduceIte]; exact hacc
  exact hle (List.range 16) 0 (fun x hx => List.mem_range.mp hx) (by norm_num)

lemma maskMenu_menuMask (S : Finset (Finset (Fin 4))) : maskMenu (menuMask S) = S := by
  ext U
  simp [mem_maskMenu_iff, testBit_menuMask, fin4ToNat_lt U, natToFin4_fin4ToNat]

/-- No-midpoint 4-arm separate-hub premise family encoded by `(f, g)`. -/
def fourArmPrem (f g : Nat) : Finset (Finset (Fin (4 + 2))) :=
  sepHubPremM (maskMenu f) (maskMenu g) ∅

lemma fourArmPrem_subset {f₁ f₂ g₁ g₂ : Nat}
    (hf : ∀ j < 16, f₁.testBit j = true → f₂.testBit j = true)
    (hg : ∀ j < 16, g₁.testBit j = true → g₂.testBit j = true) :
    fourArmPrem f₁ g₁ ⊆ fourArmPrem f₂ g₂ := by
  intro A hA
  simp only [fourArmPrem, sepHubPremM, Finset.image_empty, Finset.union_empty,
    Finset.mem_union, Finset.mem_image] at hA ⊢
  rcases hA with ⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩
  · exact Or.inl ⟨U, (mem_maskMenu_iff _ _).mpr (hf _ (fin4ToNat_lt U) ((mem_maskMenu_iff _ _).mp hU)), rfl⟩
  · exact Or.inr ⟨V, (mem_maskMenu_iff _ _).mpr (hg _ (fin4ToNat_lt V) ((mem_maskMenu_iff _ _).mp hV)), rfl⟩

/-- Monotonicity of 4-arm entailment in mask-pair inclusion. -/
theorem fourArm_entails_mono {K : Type} [Field K] {f₁ f₂ g₁ g₂ : Nat}
    (hf : ∀ j < 16, f₁.testBit j = true → f₂.testBit j = true)
    (hg : ∀ j < 16, g₁.testBit j = true → g₂.testBit j = true)
    (h : HyperTNEntailsK K (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (fourArmPrem f₁ g₁))) :
    HyperTNEntailsK K (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (fourArmPrem f₂ g₂)) :=
  hyperTNEntailsK_exact_mono (fourArmPrem_subset hf hg) h

/-- Antitonicity of 4-arm bounded-width twins in mask-pair inclusion. -/
theorem fourArm_twinLE_anti {K : Type} [Field K] {f₁ f₂ g₁ g₂ d : Nat}
    (hf : ∀ j < 16, f₁.testBit j = true → f₂.testBit j = true)
    (hg : ∀ j < 16, g₁.testBit j = true → g₂.testBit j = true)
    (h : TwinLE K (thetaMArmInc 4) (fourArmPrem f₂ g₂) d) :
    TwinLE K (thetaMArmInc 4) (fourArmPrem f₁ g₁) d :=
  TwinLE.anti (fourArmPrem_subset hf hg) h

/-- Computable action of `σ : Equiv.Perm (Fin 4)` on a 4-bit arm mask `m`. -/
def permArmMask (σ : Equiv.Perm (Fin 4)) (m : Nat) : Nat :=
  (if m.testBit 0 then 1 <<< (σ 0).val else 0) |||
  (if m.testBit 1 then 1 <<< (σ 1).val else 0) |||
  (if m.testBit 2 then 1 <<< (σ 2).val else 0) |||
  (if m.testBit 3 then 1 <<< (σ 3).val else 0)

lemma testBit_permArmMask (σ : Equiv.Perm (Fin 4)) (m : Nat) (i : Fin 4) :
    (permArmMask σ m).testBit i.val = m.testBit (σ.symm i).val := by
  unfold permArmMask
  have hbit : ∀ a : Fin 4,
      (if m.testBit a.val then (1 <<< (σ a).val) else 0).testBit i.val =
        (m.testBit a.val && decide (a = σ.symm i)) := by
    intro a
    by_cases hm : m.testBit a.val = true
    · simp only [hm, ↓reduceIte, Bool.true_and, testBit_one_shiftLeft]
      have hEq : ((σ a).val = i.val) ↔ a = σ.symm i := by
        rw [← Fin.ext_iff, Equiv.eq_symm_apply]
      simp [hEq]
    · simp [Bool.eq_false_iff.mpr hm]
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or]
  have h0 : (if m.testBit 0 then 1 <<< (σ 0).val else 0).testBit i.val =
      (m.testBit 0 && decide ((0 : Fin 4) = σ.symm i)) := hbit 0
  have h1 : (if m.testBit 1 then 1 <<< (σ 1).val else 0).testBit i.val =
      (m.testBit 1 && decide ((1 : Fin 4) = σ.symm i)) := hbit 1
  have h2 : (if m.testBit 2 then 1 <<< (σ 2).val else 0).testBit i.val =
      (m.testBit 2 && decide ((2 : Fin 4) = σ.symm i)) := hbit 2
  have h3 : (if m.testBit 3 then 1 <<< (σ 3).val else 0).testBit i.val =
      (m.testBit 3 && decide ((3 : Fin 4) = σ.symm i)) := hbit 3
  rw [h0, h1, h2, h3]
  generalize σ.symm i = a; fin_cases a <;> simp

lemma permArmMask_lt (σ : Equiv.Perm (Fin 4)) (m : Nat) : permArmMask σ m < 16 := by
  unfold permArmMask
  have hsh : ∀ a : Fin 4, (if m.testBit a.val then 1 <<< (σ a).val else 0) < 2 ^ 4 := fun a => by
    split_ifs
    · rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) (σ a).isLt
    · norm_num
  exact Nat.or_lt_two_pow (n := 4)
    (Nat.or_lt_two_pow (n := 4) (Nat.or_lt_two_pow (n := 4) (hsh 0) (hsh 1)) (hsh 2)) (hsh 3)

lemma permArmMask_fin4ToNat (σ : Equiv.Perm (Fin 4)) (U : Finset (Fin 4)) :
    permArmMask σ (fin4ToNat U) = fin4ToNat (U.image σ) := by
  have hEq : natToFin4 (permArmMask σ (fin4ToNat U)) = U.image σ := by
    ext i
    simp only [natToFin4, Finset.mem_filter, Finset.mem_univ, true_and,
      testBit_permArmMask, testBit_fin4ToNat, decide_eq_true_eq, Finset.mem_image]
    exact ⟨fun h => ⟨σ.symm i, h, σ.apply_symm_apply i⟩, fun ⟨_, hj, hEq⟩ => by simpa [← hEq] using hj⟩
  have h := congrArg fin4ToNat hEq
  rwa [fin4ToNat_natToFin4 (permArmMask_lt σ _)] at h

/-- Computable action of `σ : Equiv.Perm (Fin 4)` on a 16-bit menu `f`. -/
def permMenu (σ : Equiv.Perm (Fin 4)) (f : Nat) : Nat :=
  (List.range 16).foldl (fun acc m =>
    if f.testBit m then acc ||| (1 <<< permArmMask σ m) else acc) 0

private lemma testBit_permMenu_aux (σ : Equiv.Perm (Fin 4)) (f : Nat) (l : List Nat) (acc k : Nat) :
    (l.foldl (fun a m => if f.testBit m then a ||| (1 <<< permArmMask σ m) else a) acc).testBit k =
      (acc.testBit k || l.any (fun m => f.testBit m && decide (permArmMask σ m = k))) := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.any_cons]; rw [ih]
    by_cases hx : f.testBit x = true
    · simp only [hx, ↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft, Bool.true_and, Bool.or_assoc]
    · simp [Bool.eq_false_iff.mpr hx]

lemma maskMenu_permMenu (σ : Equiv.Perm (Fin 4)) (f : Nat) :
    maskMenu (permMenu σ f) = (maskMenu f).image (fun U => U.image σ) := by
  ext V
  simp only [mem_maskMenu_iff, permMenu, testBit_permMenu_aux, Nat.zero_testBit,
    Bool.false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Finset.mem_image]
  constructor
  · rintro ⟨m, hm, hfm, hpm⟩
    refine ⟨natToFin4 m, by rwa [fin4ToNat_natToFin4 hm], ?_⟩
    have h1 := permArmMask_fin4ToNat σ (natToFin4 m)
    rw [fin4ToNat_natToFin4 hm, hpm] at h1
    have h2 := congrArg natToFin4 h1
    rw [natToFin4_fin4ToNat, natToFin4_fin4ToNat] at h2
    exact h2.symm
  · rintro ⟨U, hU, rfl⟩
    exact ⟨fin4ToNat U, fin4ToNat_lt U, hU, permArmMask_fin4ToNat σ U⟩

theorem fourArm_perm_entails_iff {K : Type} [Field K] (σ : Equiv.Perm (Fin 4)) (f g : Nat) :
    HyperTNEntailsK K (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (fourArmPrem f g)) ↔
      HyperTNEntailsK K (thetaMArmInc 4)
        (exactPremSet (thetaMArmInc 4) (fourArmPrem (permMenu σ f) (permMenu σ g))) := by
  simp only [fourArmPrem, maskMenu_permMenu]
  simpa using thetaMArm_perm_entails_iff (K := K) σ (maskMenu f) (maskMenu g) ∅

theorem fourArm_perm_twinLE_iff {K : Type} [Field K] (σ : Equiv.Perm (Fin 4)) (f g d : Nat) :
    TwinLE K (thetaMArmInc 4) (fourArmPrem f g) d ↔
      TwinLE K (thetaMArmInc 4) (fourArmPrem (permMenu σ f) (permMenu σ g)) d := by
  simp only [fourArmPrem, maskMenu_permMenu]
  simpa using thetaMArm_perm_twinLE_iff (K := K) σ (maskMenu f) (maskMenu g) ∅ d

theorem fourArm_transpose_entails_iff {K : Type} [Field K] (f g : Nat) :
    HyperTNEntailsK K (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (fourArmPrem f g)) ↔
      HyperTNEntailsK K (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (fourArmPrem g f)) :=
  thetaMArm_transpose_entails_iff (maskMenu f) (maskMenu g) ∅

theorem fourArm_transpose_twinLE_iff {K : Type} [Field K] (f g d : Nat) :
    TwinLE K (thetaMArmInc 4) (fourArmPrem f g) d ↔
      TwinLE K (thetaMArmInc 4) (fourArmPrem g f) d :=
  thetaMArm_transpose_twinLE_iff (maskMenu f) (maskMenu g) ∅ d

theorem fourArm_orbit_entails_iff {K : Type} [Field K] (σ : Equiv.Perm (Fin 4)) (swap : Bool)
    (f g : Nat) :
    HyperTNEntailsK K (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (fourArmPrem f g)) ↔
      HyperTNEntailsK K (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4)
        (if swap then fourArmPrem (permMenu σ g) (permMenu σ f)
         else fourArmPrem (permMenu σ f) (permMenu σ g))) := by
  cases swap
  · simpa using fourArm_perm_entails_iff (K := K) σ f g
  · simpa using (fourArm_transpose_entails_iff (K := K) f g).trans
      (fourArm_perm_entails_iff (K := K) σ g f)

theorem fourArm_orbit_twinLE_iff {K : Type} [Field K] (σ : Equiv.Perm (Fin 4)) (swap : Bool)
    (f g d : Nat) :
    TwinLE K (thetaMArmInc 4) (fourArmPrem f g) d ↔
      TwinLE K (thetaMArmInc 4)
        (if swap then fourArmPrem (permMenu σ g) (permMenu σ f)
         else fourArmPrem (permMenu σ f) (permMenu σ g)) d := by
  cases swap
  · simpa using fourArm_perm_twinLE_iff (K := K) σ f g d
  · simpa using (fourArm_transpose_twinLE_iff (K := K) f g d).trans
      (fourArm_perm_twinLE_iff (K := K) σ g f d)

end MaskEncoding


/-! ==========================================================================
## Section 2 — Positive Certificate Soundness (`'P'` Word Paths & `'F'` Flip Paths)
========================================================================== -/

section PositiveCertificates

/-- Single-step validator for 14-bit 3-letter alternating word paths (`'P'`),
matching `17b-certificate-replay.py` (`parse_step` / `path`) 1:1. -/
def checkWordStep (f g s t : Nat) : Bool :=
  if !(t < 16384) then false
  else
    let hub := (s ^^^ t) >>> 12
    if !(hub == 1 || hub == 2) then false
    else
      let side := hub - 1
      let w := (s >>> (12 + side)) &&& 1
      let sh := 2 * side
      let checkArm (i : Nat) : Option Bool :=
        let a := (s >>> (3 * i)) &&& 7
        let b := (t >>> (3 * i)) &&& 7
        if a == b then some false
        else if (((a >>> sh) &&& 1) == w) &&
                ((a ^^^ b) == (1 <<< sh) || ((a ^^^ b) == 7 && (a == 0 || a == 7))) then
          some true
        else none
      match checkArm 0, checkArm 1, checkArm 2, checkArm 3 with
      | some m0, some m1, some m2, some m3 =>
        let mask := (if m0 then 1 else 0) + (if m1 then 2 else 0) +
                    (if m2 then 4 else 0) + (if m3 then 8 else 0)
        (if side == 1 then g else f).testBit mask
      | _, _, _, _ => false

def checkWordPathAux (f g curr : Nat) : List Nat → Bool
  | [] => curr == 16383
  | t :: rest => checkWordStep f g curr t && checkWordPathAux f g t rest

/-- Check a `'P'` 3-letter word-path certificate from state `0` to `16383`. -/
def checkWordPath (f g : Nat) (path : List Nat) : Bool :=
  checkWordPathAux f g 0 path

/-- Single-step validator for 6-bit primitive color-flip paths (`'F'`),
matching `17b-border-replay.py` 1:1. -/
def checkFlipStep (f g x y : Nat) : Bool :=
  if !(y < 64) then false
  else
    let d := x ^^^ y
    let hub := d >>> 4
    ((x &&& d) == 0 || (x &&& d) == d) &&
    (hub == 1 || hub == 2) &&
    (if hub == 1 then f else g).testBit (d &&& 15)

def checkFlipPathAux (f g curr : Nat) : List Nat → Bool
  | [] => curr == 63
  | y :: rest => checkFlipStep f g curr y && checkFlipPathAux f g y rest

/-- Check an `'F'` primitive color-flip path certificate from state `0` to `63`. -/
def checkFlipPath (f g : Nat) (path : List Nat) : Bool :=
  checkFlipPathAux f g 0 path

/-- Source-side exterior replacement on `thetaMArmInc 4`. -/
private lemma sourceStep_eq {K : Type} [Field K]
    {Dom : Fin 4 × Bool → Type} [∀ l, Fintype (Dom l)]
    (T₀ T₁ : ∀ e : Fin (4 + 2), HNTensorK K Dom (thetaMArmInc 4 e))
    (U : Finset (Fin 4)) (w : Bool)
    (hPrem : evalSubTNK (thetaMArmInc 4) T₀ (sourceScope U)
        (boundaryLegs (thetaMArmInc 4) (sourceScope U)) =
      evalSubTNK (thetaMArmInc 4) T₁ (sourceScope U)
        (boundaryLegs (thetaMArmInc 4) (sourceScope U)))
    (snk : (∀ i : Fin 4, Dom (i, true)) → K)
    (As At : ∀ i : Fin 4, Dom (i, false) → Dom (i, true) → K)
    (R : ∀ i : Fin 4, Dom (i, true) → Dom (i, true) → K)
    (hFacS : ∀ i ∈ U, ∀ x y, As i x y =
      ∑ z : Dom (i, true), thetaArm (if w then T₁ else T₀) i x z * R i z y)
    (hFacT : ∀ i ∈ U, ∀ x y, At i x y =
      ∑ z : Dom (i, true), thetaArm (if !w then T₁ else T₀) i x z * R i z y)
    (hOut : ∀ i ∉ U, As i = At i) :
    (∑ x : (∀ i : Fin 4, Dom (i, false)), ∑ y : (∀ i : Fin 4, Dom (i, true)),
      thetaSrc (if w then T₁ else T₀) x * snk y * ∏ i : Fin 4, As i (x i) (y i)) =
    (∑ x : (∀ i : Fin 4, Dom (i, false)), ∑ y : (∀ i : Fin 4, Dom (i, true)),
      thetaSrc (if !w then T₁ else T₀) x * snk y * ∏ i : Fin 4, At i (x i) (y i)) := by
  classical
  let eX : ((∀ i : ↥U, Dom (i.1, false)) × (∀ i : ↥(Finset.univ \ U), Dom (i.1, false))) ≃
      (∀ i : Fin 4, Dom (i, false)) :=
    { toFun := fun p i =>
        if h : i ∈ U then p.1 ⟨i, h⟩
        else p.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩
      invFun := fun x => (fun i => x i.1, fun i => x i.1)
      left_inv := fun ⟨_, _⟩ => Prod.ext (funext fun i => by simp [i.2])
        (funext fun i => by simp [(Finset.mem_sdiff.mp i.2).2])
      right_inv := fun _ => by funext i; by_cases h : i ∈ U <;> simp [h] }
  have hExpand : ∀ (c : Bool) (A : ∀ i : Fin 4, Dom (i, false) → Dom (i, true) → K)
      (_ : ∀ i ∈ U, ∀ x y, A i x y =
        ∑ z : Dom (i, true), thetaArm (if c then T₁ else T₀) i x z * R i z y),
      (∑ x : (∀ i : Fin 4, Dom (i, false)), ∑ y : (∀ i : Fin 4, Dom (i, true)),
        thetaSrc (if c then T₁ else T₀) x * snk y * ∏ i : Fin 4, A i (x i) (y i)) =
      ∑ xC : (∀ i : ↥(Finset.univ \ U), Dom (i.1, false)),
      ∑ y : (∀ i : Fin 4, Dom (i, true)),
      ∑ z : (∀ i : ↥U, Dom (i.1, true)),
        (evalSubTNK (thetaMArmInc 4) (if c then T₁ else T₀) (sourceScope U)
          (boundaryLegs (thetaMArmInc 4) (sourceScope U))
          (fun l => match hl : l.1.2 with
            | false =>
              have hni : l.1.1 ∉ U := by
                have hb := (mem_boundaryLegs_sourceScope U l.1).mp l.2
                rw [hl] at hb; by_contra hmem; simp [hmem] at hb
              have hEq : (l.1.1, false) = l.1 := Prod.ext rfl hl.symm
              hEq ▸ xC ⟨l.1.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hni⟩⟩
            | true =>
              have hi : l.1.1 ∈ U := by
                have hb := (mem_boundaryLegs_sourceScope U l.1).mp l.2
                rw [hl] at hb; simpa using hb
              have hEq : (l.1.1, true) = l.1 := Prod.ext rfl hl.symm
              hEq ▸ z ⟨l.1.1, hi⟩)) *
        (snk y * (∏ i : ↥U, R i.1 (z i) (y i.1)) *
          (∏ i : ↥(Finset.univ \ U), A i.1 (xC i) (y i.1))) := by
    intro c A hFac
    rw [← Equiv.sum_comp eX, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro xC _
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro y _
    have hStep1 :
        (∑ xU : (∀ i : ↥U, Dom (i.1, false)),
          thetaSrc (if c then T₁ else T₀) (eX (xU, xC)) * snk y *
            ∏ i : Fin 4, A i (eX (xU, xC) i) (y i)) =
        ∑ xU : (∀ i : ↥U, Dom (i.1, false)), ∑ z : (∀ i : ↥U, Dom (i.1, true)),
          (thetaSrc (if c then T₁ else T₀) (eX (xU, xC)) *
            ∏ i : ↥U, thetaArm (if c then T₁ else T₀) i.1 (xU i) (z i)) *
          (snk y * (∏ i : ↥U, R i.1 (z i) (y i.1)) *
            (∏ i : ↥(Finset.univ \ U), A i.1 (xC i) (y i.1))) := by
      apply Finset.sum_congr rfl; intro xU _
      have hSplit : (∏ i : Fin 4, A i (eX (xU, xC) i) (y i)) =
          (∏ i : ↥U, A i.1 (xU i) (y i.1)) *
          (∏ i : ↥(Finset.univ \ U), A i.1 (xC i) (y i.1)) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ U), mul_comm]
        congr 1
        · rw [← Finset.prod_coe_sort U]; exact Finset.prod_congr rfl fun i _ => by simp [eX, i.2]
        · rw [← Finset.prod_coe_sort (Finset.univ \ U)]
          exact Finset.prod_congr rfl fun i _ => by simp [eX, (Finset.mem_sdiff.mp i.2).2]
      have hU : (∏ i : ↥U, A i.1 (xU i) (y i.1)) =
          ∑ z : (∀ i : ↥U, Dom (i.1, true)),
            (∏ i : ↥U, thetaArm (if c then T₁ else T₀) i.1 (xU i) (z i)) *
            (∏ i : ↥U, R i.1 (z i) (y i.1)) := by
        have h1 : (∏ i : ↥U, A i.1 (xU i) (y i.1)) =
            ∏ i : ↥U, ∑ z : Dom (i.1, true),
              thetaArm (if c then T₁ else T₀) i.1 (xU i) z * R i.1 z (y i.1) :=
          Finset.prod_congr rfl fun i _ => hFac i.1 i.2 (xU i) (y i.1)
        rw [h1, Fintype.prod_sum]
        exact Finset.sum_congr rfl fun z _ => Finset.prod_mul_distrib
      rw [hSplit, hU, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [hStep1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro z _
    rw [← Finset.sum_mul, evalSubTNK_thetaMArm_sourceScope]
    congr 1
  rw [hExpand w As hFacS, hExpand (!w) At hFacT]
  refine Finset.sum_congr rfl fun xC _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  congr 1
  · cases w <;> simp [hPrem]
  · congr 1; exact Finset.prod_congr rfl fun i _ => by rw [hOut i.1 (Finset.mem_sdiff.mp i.2).2]

/-- Sink-side exterior replacement on `thetaMArmInc 4` (symmetric to `sourceStep_eq`). -/
private lemma sinkStep_eq {K : Type} [Field K]
    {Dom : Fin 4 × Bool → Type} [∀ l, Fintype (Dom l)]
    (T₀ T₁ : ∀ e : Fin (4 + 2), HNTensorK K Dom (thetaMArmInc 4 e))
    (V : Finset (Fin 4)) (w : Bool)
    (hPrem : evalSubTNK (thetaMArmInc 4) T₀ (sinkScope V)
        (boundaryLegs (thetaMArmInc 4) (sinkScope V)) =
      evalSubTNK (thetaMArmInc 4) T₁ (sinkScope V)
        (boundaryLegs (thetaMArmInc 4) (sinkScope V)))
    (src : (∀ i : Fin 4, Dom (i, false)) → K)
    (As At : ∀ i : Fin 4, Dom (i, false) → Dom (i, true) → K)
    (L : ∀ i : Fin 4, Dom (i, false) → Dom (i, false) → K)
    (hFacS : ∀ i ∈ V, ∀ x y, As i x y =
      ∑ z : Dom (i, false), L i x z * thetaArm (if w then T₁ else T₀) i z y)
    (hFacT : ∀ i ∈ V, ∀ x y, At i x y =
      ∑ z : Dom (i, false), L i x z * thetaArm (if !w then T₁ else T₀) i z y)
    (hOut : ∀ i ∉ V, As i = At i) :
    (∑ x : (∀ i : Fin 4, Dom (i, false)), ∑ y : (∀ i : Fin 4, Dom (i, true)),
      src x * thetaSnk (if w then T₁ else T₀) y * ∏ i : Fin 4, As i (x i) (y i)) =
    (∑ x : (∀ i : Fin 4, Dom (i, false)), ∑ y : (∀ i : Fin 4, Dom (i, true)),
      src x * thetaSnk (if !w then T₁ else T₀) y * ∏ i : Fin 4, At i (x i) (y i)) := by
  classical
  let eY : ((∀ i : ↥V, Dom (i.1, true)) × (∀ i : ↥(Finset.univ \ V), Dom (i.1, true))) ≃
      (∀ i : Fin 4, Dom (i, true)) :=
    { toFun := fun p i =>
        if h : i ∈ V then p.1 ⟨i, h⟩
        else p.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩
      invFun := fun y => (fun i => y i.1, fun i => y i.1)
      left_inv := fun ⟨_, _⟩ => Prod.ext (funext fun i => by simp [i.2])
        (funext fun i => by simp [(Finset.mem_sdiff.mp i.2).2])
      right_inv := fun _ => by funext i; by_cases h : i ∈ V <;> simp [h] }
  have hExpand : ∀ (c : Bool) (A : ∀ i : Fin 4, Dom (i, false) → Dom (i, true) → K)
      (_ : ∀ i ∈ V, ∀ x y, A i x y =
        ∑ z : Dom (i, false), L i x z * thetaArm (if c then T₁ else T₀) i z y),
      (∑ x : (∀ i : Fin 4, Dom (i, false)), ∑ y : (∀ i : Fin 4, Dom (i, true)),
        src x * thetaSnk (if c then T₁ else T₀) y * ∏ i : Fin 4, A i (x i) (y i)) =
      ∑ x : (∀ i : Fin 4, Dom (i, false)),
      ∑ yC : (∀ i : ↥(Finset.univ \ V), Dom (i.1, true)),
      ∑ z : (∀ i : ↥V, Dom (i.1, false)),
        (evalSubTNK (thetaMArmInc 4) (if c then T₁ else T₀) (sinkScope V)
          (boundaryLegs (thetaMArmInc 4) (sinkScope V))
          (fun l => match hl : l.1.2 with
            | false =>
              have hi : l.1.1 ∈ V := by
                have hb := (mem_boundaryLegs_sinkScope V l.1).mp l.2
                rw [hl] at hb; by_contra hni; simp [hni] at hb
              have hEq : (l.1.1, false) = l.1 := Prod.ext rfl hl.symm
              hEq ▸ z ⟨l.1.1, hi⟩
            | true =>
              have hni : l.1.1 ∉ V := by
                have hb := (mem_boundaryLegs_sinkScope V l.1).mp l.2
                rw [hl] at hb; simpa using hb
              have hEq : (l.1.1, true) = l.1 := Prod.ext rfl hl.symm
              hEq ▸ yC ⟨l.1.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hni⟩⟩)) *
        (src x * (∏ i : ↥V, L i.1 (x i.1) (z i)) *
          (∏ i : ↥(Finset.univ \ V), A i.1 (x i.1) (yC i))) := by
    intro c A hFac
    apply Finset.sum_congr rfl; intro x _
    rw [← Equiv.sum_comp eY, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro yC _
    have hStep1 :
        (∑ yV : (∀ i : ↥V, Dom (i.1, true)),
          src x * thetaSnk (if c then T₁ else T₀) (eY (yV, yC)) *
            ∏ i : Fin 4, A i (x i) (eY (yV, yC) i)) =
        ∑ yV : (∀ i : ↥V, Dom (i.1, true)), ∑ z : (∀ i : ↥V, Dom (i.1, false)),
          (thetaSnk (if c then T₁ else T₀) (eY (yV, yC)) *
            ∏ i : ↥V, thetaArm (if c then T₁ else T₀) i.1 (z i) (yV i)) *
          (src x * (∏ i : ↥V, L i.1 (x i.1) (z i)) *
            (∏ i : ↥(Finset.univ \ V), A i.1 (x i.1) (yC i))) := by
      apply Finset.sum_congr rfl; intro yV _
      have hSplit : (∏ i : Fin 4, A i (x i) (eY (yV, yC) i)) =
          (∏ i : ↥V, A i.1 (x i.1) (yV i)) *
          (∏ i : ↥(Finset.univ \ V), A i.1 (x i.1) (yC i)) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ V), mul_comm]
        congr 1
        · rw [← Finset.prod_coe_sort V]; exact Finset.prod_congr rfl fun i _ => by simp [eY, i.2]
        · rw [← Finset.prod_coe_sort (Finset.univ \ V)]
          exact Finset.prod_congr rfl fun i _ => by simp [eY, (Finset.mem_sdiff.mp i.2).2]
      have hV : (∏ i : ↥V, A i.1 (x i.1) (yV i)) =
          ∑ z : (∀ i : ↥V, Dom (i.1, false)),
            (∏ i : ↥V, L i.1 (x i.1) (z i)) *
            (∏ i : ↥V, thetaArm (if c then T₁ else T₀) i.1 (z i) (yV i)) := by
        have h1 : (∏ i : ↥V, A i.1 (x i.1) (yV i)) =
            ∏ i : ↥V, ∑ z : Dom (i.1, false),
              L i.1 (x i.1) z * thetaArm (if c then T₁ else T₀) i.1 z (yV i) :=
          Finset.prod_congr rfl fun i _ => hFac i.1 i.2 (x i.1) (yV i)
        rw [h1, Fintype.prod_sum]
        exact Finset.sum_congr rfl fun z _ => Finset.prod_mul_distrib
      rw [hSplit, hV, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [hStep1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro z _
    rw [← Finset.sum_mul, evalSubTNK_thetaMArm_sinkScope]
    congr 1
  rw [hExpand w As hFacS, hExpand (!w) At hFacT]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun yC _ =>
    Finset.sum_congr rfl fun z _ => ?_
  congr 1
  · cases w <;> simp [hPrem]
  · congr 1; exact Finset.prod_congr rfl fun i _ => by rw [hOut i.1 (Finset.mem_sdiff.mp i.2).2]

/-- Three-letter alternating matrix product `M_{a₀} * J_{a₁} * M_{a₂}` for a 3-bit word `u`. -/
private def armWord {K : Type} [Field K]
    {Dom : Fin 4 × Bool → Type} [∀ l, Fintype (Dom l)]
    (T₀ T₁ : ∀ e : Fin (4 + 2), HNTensorK K Dom (thetaMArmInc 4 e))
    (J : ∀ (i : Fin 4) (_ : Bool), Matrix (Dom (i, true)) (Dom (i, false)) K)
    (i : Fin 4) (u : Nat) : Dom (i, false) → Dom (i, true) → K :=
  fun x y =>
    (Matrix.of (thetaArm (if u.testBit 0 then T₁ else T₀) i) *
      J i (u.testBit 1) *
      Matrix.of (thetaArm (if u.testBit 2 then T₁ else T₀) i)) x y

private def wordStateVal {K : Type} [Field K]
    {Dom : Fin 4 × Bool → Type} [∀ l, Fintype (Dom l)]
    (T₀ T₁ : ∀ e : Fin (4 + 2), HNTensorK K Dom (thetaMArmInc 4 e))
    (J : ∀ (i : Fin 4) (_ : Bool), Matrix (Dom (i, true)) (Dom (i, false)) K)
    (s : Nat) : K :=
  ∑ x : (∀ i : Fin 4, Dom (i, false)), ∑ y : (∀ i : Fin 4, Dom (i, true)),
    thetaSrc (if s.testBit 12 then T₁ else T₀) x *
    thetaSnk (if s.testBit 13 then T₁ else T₀) y *
    ∏ i : Fin 4, armWord T₀ T₁ J i ((s >>> (3 * i.val)) &&& 7) (x i) (y i)

private lemma wordArm_step_src_cases :
    ∀ (a b : Fin 8) (w : Bool), a.val ≠ b.val →
      (((a.val >>> 0) &&& 1) == (if w then 1 else 0)) = true →
      ((a.val ^^^ b.val) == 1 || ((a.val ^^^ b.val) == 7 && (a.val == 0 || a.val == 7))) = true →
      (a.val ^^^ b.val ≠ 7 ∧ a.val.testBit 0 = w ∧ b.val.testBit 0 = !w ∧
        a.val.testBit 1 = b.val.testBit 1 ∧ a.val.testBit 2 = b.val.testBit 2) ∨
      ((a.val = 0 ∧ b.val = 7 ∧ w = false) ∨ (a.val = 7 ∧ b.val = 0 ∧ w = true)) := by
  decide

private lemma wordArm_step_snk_cases :
    ∀ (a b : Fin 8) (w : Bool), a.val ≠ b.val →
      (((a.val >>> 2) &&& 1) == (if w then 1 else 0)) = true →
      ((a.val ^^^ b.val) == 4 || ((a.val ^^^ b.val) == 7 && (a.val == 0 || a.val == 7))) = true →
      (a.val ^^^ b.val ≠ 7 ∧ a.val.testBit 2 = w ∧ b.val.testBit 2 = !w ∧
        a.val.testBit 0 = b.val.testBit 0 ∧ a.val.testBit 1 = b.val.testBit 1) ∨
      ((a.val = 0 ∧ b.val = 7 ∧ w = false) ∨ (a.val = 7 ∧ b.val = 0 ∧ w = true)) := by
  decide

private lemma and_one_eq_ite_testBit (n k : Nat) :
    ((n >>> k) &&& 1) = if n.testBit k then 1 else 0 := by
  apply Nat.eq_of_testBit_eq; intro j
  cases j with
  | zero =>
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_zero]
    cases n.testBit k <;> simp
  | succ j' =>
    have h1 : (1 : Nat).testBit (j' + 1) = false :=
      testBit_eq_false_of_lt_two_pow (x := 1) (n := 1) (by omega) (by omega)
    rw [Nat.testBit_and, h1, Bool.and_false]
    cases n.testBit k <;> simp [h1]

private lemma wordArm_factor_src {K : Type} [Field K]
    {Dom : Fin 4 × Bool → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e : Fin (4 + 2), HNTensorK K Dom (thetaMArmInc 4 e))
    (J : ∀ (i : Fin 4) (_ : Bool), Matrix (Dom (i, true)) (Dom (i, false)) K)
    (hGen : ∀ i c, Matrix.of (thetaArm (if c then T₁ else T₀) i) * J i c *
      Matrix.of (thetaArm (if c then T₁ else T₀) i) =
      Matrix.of (thetaArm (if c then T₁ else T₀) i))
    (i : Fin 4) (a b : Nat) (ha : a < 8) (hb : b < 8) (w : Bool) (hne : a ≠ b)
    (hc1 : (((a >>> 0) &&& 1) == (if w then 1 else 0)) = true)
    (hc2 : ((a ^^^ b) == 1 || ((a ^^^ b) == 7 && (a == 0 || a == 7))) = true) :
    let R : Dom (i, true) → Dom (i, true) → K := fun z y =>
      if a ^^^ b == 7 then (if z = y then 1 else 0)
      else (J i (a.testBit 1) * Matrix.of (thetaArm (if a.testBit 2 then T₁ else T₀) i)) z y
    (∀ x y, armWord T₀ T₁ J i a x y =
      ∑ z : Dom (i, true), thetaArm (if w then T₁ else T₀) i x z * R z y) ∧
    (∀ x y, armWord T₀ T₁ J i b x y =
      ∑ z : Dom (i, true), thetaArm (if !w then T₁ else T₀) i x z * R z y) := by
  dsimp only
  rcases wordArm_step_src_cases ⟨a, ha⟩ ⟨b, hb⟩ w hne hc1 hc2 with
    ⟨hne7, ha0, hb0, h1, h2⟩ | (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
  · constructor <;> intro x y
    · simp only [hne7, beq_iff_eq, ↓reduceIte]; unfold armWord; rw [Matrix.mul_assoc, ha0]; rfl
    · simp only [hne7, beq_iff_eq, ↓reduceIte]; unfold armWord; rw [Matrix.mul_assoc, hb0, ← h1, ← h2]; rfl
  · constructor <;> intro x y
    · simp only [Nat.zero_xor, beq_self_eq_true, ↓reduceIte, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ]
      simpa [armWord] using congrFun (congrFun (hGen i false) x) y
    · simp only [Nat.zero_xor, beq_self_eq_true, ↓reduceIte, Bool.not_false, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ]
      have h7 : (7 : Nat).testBit 0 = true ∧ (7 : Nat).testBit 1 = true ∧ (7 : Nat).testBit 2 = true := by decide
      simpa [armWord, h7] using congrFun (congrFun (hGen i true) x) y
  · constructor <;> intro x y
    · simp only [Nat.xor_zero, beq_self_eq_true, ↓reduceIte, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ]
      have h7 : (7 : Nat).testBit 0 = true ∧ (7 : Nat).testBit 1 = true ∧ (7 : Nat).testBit 2 = true := by decide
      simpa [armWord, h7] using congrFun (congrFun (hGen i true) x) y
    · simp only [Nat.xor_zero, beq_self_eq_true, ↓reduceIte, Bool.not_true, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ]
      simpa [armWord] using congrFun (congrFun (hGen i false) x) y

private lemma wordArm_factor_snk {K : Type} [Field K]
    {Dom : Fin 4 × Bool → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e : Fin (4 + 2), HNTensorK K Dom (thetaMArmInc 4 e))
    (J : ∀ (i : Fin 4) (_ : Bool), Matrix (Dom (i, true)) (Dom (i, false)) K)
    (hGen : ∀ i c, Matrix.of (thetaArm (if c then T₁ else T₀) i) * J i c *
      Matrix.of (thetaArm (if c then T₁ else T₀) i) =
      Matrix.of (thetaArm (if c then T₁ else T₀) i))
    (i : Fin 4) (a b : Nat) (ha : a < 8) (hb : b < 8) (w : Bool) (hne : a ≠ b)
    (hc1 : (((a >>> 2) &&& 1) == (if w then 1 else 0)) = true)
    (hc2 : ((a ^^^ b) == 4 || ((a ^^^ b) == 7 && (a == 0 || a == 7))) = true) :
    let L : Dom (i, false) → Dom (i, false) → K := fun x z =>
      if a ^^^ b == 7 then (if x = z then 1 else 0)
      else (Matrix.of (thetaArm (if a.testBit 0 then T₁ else T₀) i) * J i (a.testBit 1)) x z
    (∀ x y, armWord T₀ T₁ J i a x y =
      ∑ z : Dom (i, false), L x z * thetaArm (if w then T₁ else T₀) i z y) ∧
    (∀ x y, armWord T₀ T₁ J i b x y =
      ∑ z : Dom (i, false), L x z * thetaArm (if !w then T₁ else T₀) i z y) := by
  dsimp only
  rcases wordArm_step_snk_cases ⟨a, ha⟩ ⟨b, hb⟩ w hne hc1 hc2 with
    ⟨hne7, ha2, hb2, h0, h1⟩ | (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
  · constructor <;> intro x y
    · simp only [hne7, beq_iff_eq, ↓reduceIte]; unfold armWord; rw [ha2]; rfl
    · simp only [hne7, beq_iff_eq, ↓reduceIte]; unfold armWord; rw [hb2, ← h0, ← h1]; rfl
  · constructor <;> intro x y
    · simp only [Nat.zero_xor, beq_self_eq_true, ↓reduceIte, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ]
      simpa [armWord] using congrFun (congrFun (hGen i false) x) y
    · simp only [Nat.zero_xor, beq_self_eq_true, ↓reduceIte, Bool.not_false, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ]
      have h7 : (7 : Nat).testBit 0 = true ∧ (7 : Nat).testBit 1 = true ∧ (7 : Nat).testBit 2 = true := by decide
      simpa [armWord, h7] using congrFun (congrFun (hGen i true) x) y
  · constructor <;> intro x y
    · simp only [Nat.xor_zero, beq_self_eq_true, ↓reduceIte, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ]
      have h7 : (7 : Nat).testBit 0 = true ∧ (7 : Nat).testBit 1 = true ∧ (7 : Nat).testBit 2 = true := by decide
      simpa [armWord, h7] using congrFun (congrFun (hGen i true) x) y
    · simp only [Nat.xor_zero, beq_self_eq_true, ↓reduceIte, Bool.not_true, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ]
      simpa [armWord] using congrFun (congrFun (hGen i false) x) y

private lemma checkWordStep_preserves {K : Type} [Field K]
    {Dom : Fin 4 × Bool → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e : Fin (4 + 2), HNTensorK K Dom (thetaMArmInc 4 e))
    (J : ∀ (i : Fin 4) (_ : Bool), Matrix (Dom (i, true)) (Dom (i, false)) K)
    (hGen : ∀ i c, Matrix.of (thetaArm (if c then T₁ else T₀) i) * J i c *
      Matrix.of (thetaArm (if c then T₁ else T₀) i) =
      Matrix.of (thetaArm (if c then T₁ else T₀) i))
    {f g s t : Nat}
    (hPrem : ∀ A ∈ fourArmPrem f g,
      evalSubTNK (thetaMArmInc 4) T₀ A (boundaryLegs (thetaMArmInc 4) A) =
      evalSubTNK (thetaMArmInc 4) T₁ A (boundaryLegs (thetaMArmInc 4) A))
    (hStep : checkWordStep f g s t = true) :
    wordStateVal T₀ T₁ J s = wordStateVal T₀ T₁ J t := by
  unfold checkWordStep at hStep
  by_cases ht : t < 16384
  · simp only [ht, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
    set hub := (s ^^^ t) >>> 12 with hhub_def
    by_cases hhubCases : hub = 1 ∨ hub = 2
    · have hhubB : (hub == 1 || hub == 2) = true := by
        rcases hhubCases with h1 | h2
        · simp [h1]
        · simp [h2]
      simp only [hhubB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
      set side := hub - 1
      set w := (s >>> (12 + side)) &&& 1
      set sh := 2 * side
      let checkArm (i : Nat) : Option Bool :=
        let a := (s >>> (3 * i)) &&& 7
        let b := (t >>> (3 * i)) &&& 7
        if a == b then some false
        else if (((a >>> sh) &&& 1) == w) &&
                ((a ^^^ b) == (1 <<< sh) || ((a ^^^ b) == 7 && (a == 0 || a == 7))) then
          some true
        else none
      have hStep' : (match checkArm 0, checkArm 1, checkArm 2, checkArm 3 with
        | some m0, some m1, some m2, some m3 =>
          (if side == 1 then g else f).testBit
            ((if m0 then 1 else 0) + (if m1 then 2 else 0) +
             (if m2 then 4 else 0) + (if m3 then 8 else 0))
        | _, _, _, _ => false) = true := hStep
      cases h0 : checkArm 0 with | none => rw [h0] at hStep'; simp at hStep' | some m0 =>
      cases h1 : checkArm 1 with | none => rw [h0, h1] at hStep'; simp at hStep' | some m1 =>
      cases h2 : checkArm 2 with | none => rw [h0, h1, h2] at hStep'; simp at hStep' | some m2 =>
      cases h3 : checkArm 3 with | none => rw [h0, h1, h2, h3] at hStep'; simp at hStep' | some m3 =>
      rw [h0, h1, h2, h3] at hStep'
      dsimp only at hStep'
      let maskB : Fin 4 → Bool := fun i => match i with | 0 => m0 | 1 => m1 | 2 => m2 | 3 => m3
      let U : Finset (Fin 4) := Finset.univ.filter fun i : Fin 4 => maskB i = true
      have hMaskEq : fin4ToNat U = (if m0 then 1 else 0) + (if m1 then 2 else 0) +
          (if m2 then 4 else 0) + (if m3 then 8 else 0) := by unfold fin4ToNat U maskB; simp
      have hCheckI : ∀ i : Fin 4, checkArm i.val = some (decide (i ∈ U)) := fun i => by
        fin_cases i <;> simp [U, maskB, h0, h1, h2, h3]
      have hArmLt : ∀ n k : Nat, (n >>> k) &&& 7 < 8 := fun n k =>
        Nat.lt_succ_of_le Nat.and_le_right
      have hOutArm : ∀ i ∉ U, ((s >>> (3 * i.val)) &&& 7) = ((t >>> (3 * i.val)) &&& 7) := by
        intro i hni
        have hci := hCheckI i; simp only [hni, decide_false] at hci; dsimp only [checkArm] at hci
        by_cases hab : ((s >>> (3 * i.val)) &&& 7) = ((t >>> (3 * i.val)) &&& 7)
        · exact hab
        · simp only [hab, beq_iff_eq, ↓reduceIte] at hci; split_ifs at hci; simp at hci
      have hHubBit : ∀ k, hub.testBit k = xor (s.testBit (12 + k)) (t.testBit (12 + k)) := fun k => by
        rw [hhub_def, Nat.testBit_shiftRight, Nat.testBit_xor]
      rcases hhubCases with hHub1 | hHub2
      · have hSide0 : side = 0 := by omega
        have hSh0 : sh = 0 := by omega
        have h12 : t.testBit 12 = !(s.testBit 12) := by
          have hb := hHubBit 0; rw [hHub1] at hb
          have h10 : (1 : Nat).testBit 0 = true := by decide
          rw [h10] at hb
          cases hs : s.testBit 12 <;> cases ht' : t.testBit 12 <;> simp [hs, ht'] at hb ⊢
        have h13 : t.testBit 13 = s.testBit 13 := by
          have hb := hHubBit 1; rw [hHub1] at hb
          have h11 : (1 : Nat).testBit 1 = false := by decide
          rw [h11] at hb
          cases hs : s.testBit 13 <;> cases ht' : t.testBit 13 <;> simp [hs, ht'] at hb ⊢
        have hPremU := hPrem (sourceScope U) (by
          simp only [fourArmPrem, sepHubPremM, Finset.image_empty, Finset.union_empty,
            Finset.mem_union, Finset.mem_image]
          exact Or.inl ⟨U, by rw [mem_maskMenu_iff, hMaskEq]; simpa [hSide0] using hStep', rfl⟩)
        have hArm : ∀ i ∈ U,
            let a := (s >>> (3 * i.val)) &&& 7; let b := (t >>> (3 * i.val)) &&& 7
            a ≠ b ∧ (((a >>> 0) &&& 1) == (if s.testBit 12 then 1 else 0)) = true ∧
            ((a ^^^ b) == 1 || ((a ^^^ b) == 7 && (a == 0 || a == 7))) = true := by
          intro i hi
          have hci := hCheckI i; simp only [hi, decide_true] at hci; dsimp only [checkArm] at hci
          set a := (s >>> (3 * i.val)) &&& 7; set b := (t >>> (3 * i.val)) &&& 7
          have hne : a ≠ b := fun heq => by simp [heq] at hci
          simp only [hne, beq_iff_eq, ↓reduceIte] at hci
          by_cases hcond : ((((a >>> sh) &&& 1) == w) &&
              ((a ^^^ b) == (1 <<< sh) || ((a ^^^ b) == 7 && (a == 0 || a == 7)))) = true
          · have hcond' := Bool.and_eq_true_iff.mp hcond
            have hwEq : w = if s.testBit 12 then 1 else 0 := by
              dsimp only [w]; rw [hSide0, Nat.add_zero, and_one_eq_ite_testBit]
            exact ⟨hne, by simpa [hSh0, hwEq] using hcond'.1, by simpa [hSh0] using hcond'.2⟩
          · rw [Bool.eq_false_iff.mpr hcond] at hci; simp at hci
        unfold wordStateVal; rw [h12, h13]
        refine sourceStep_eq T₀ T₁ U (s.testBit 12) hPremU _ _ _
          (fun i z y =>
            let a := (s >>> (3 * i.val)) &&& 7; let b := (t >>> (3 * i.val)) &&& 7
            if a ^^^ b == 7 then (if z = y then 1 else 0)
            else (J i (a.testBit 1) * Matrix.of (thetaArm (if a.testBit 2 then T₁ else T₀) i)) z y)
          (fun i hi => (wordArm_factor_src T₀ T₁ J hGen i _ _ (hArmLt s _) (hArmLt t _) _
            (hArm i hi).1 (hArm i hi).2.1 (hArm i hi).2.2).1)
          (fun i hi => (wordArm_factor_src T₀ T₁ J hGen i _ _ (hArmLt s _) (hArmLt t _) _
            (hArm i hi).1 (hArm i hi).2.1 (hArm i hi).2.2).2)
          (fun i hni => by rw [hOutArm i hni])
      · have hSide1 : side = 1 := by omega
        have hSh2 : sh = 2 := by omega
        have h12 : t.testBit 12 = s.testBit 12 := by
          have hb := hHubBit 0; rw [hHub2] at hb
          have h20 : (2 : Nat).testBit 0 = false := by decide
          rw [h20] at hb
          cases hs : s.testBit 12 <;> cases ht' : t.testBit 12 <;> simp [hs, ht'] at hb ⊢
        have h13 : t.testBit 13 = !(s.testBit 13) := by
          have hb := hHubBit 1; rw [hHub2] at hb
          have h21 : (2 : Nat).testBit 1 = true := by decide
          rw [h21] at hb
          cases hs : s.testBit 13 <;> cases ht' : t.testBit 13 <;> simp [hs, ht'] at hb ⊢
        have hPremU := hPrem (sinkScope U) (by
          simp only [fourArmPrem, sepHubPremM, Finset.image_empty, Finset.union_empty,
            Finset.mem_union, Finset.mem_image]
          exact Or.inr ⟨U, by rw [mem_maskMenu_iff, hMaskEq]; simpa [hSide1] using hStep', rfl⟩)
        have hArm : ∀ i ∈ U,
            let a := (s >>> (3 * i.val)) &&& 7; let b := (t >>> (3 * i.val)) &&& 7
            a ≠ b ∧ (((a >>> 2) &&& 1) == (if s.testBit 13 then 1 else 0)) = true ∧
            ((a ^^^ b) == 4 || ((a ^^^ b) == 7 && (a == 0 || a == 7))) = true := by
          intro i hi
          have hci := hCheckI i; simp only [hi, decide_true] at hci; dsimp only [checkArm] at hci
          set a := (s >>> (3 * i.val)) &&& 7; set b := (t >>> (3 * i.val)) &&& 7
          have hne : a ≠ b := fun heq => by simp [heq] at hci
          simp only [hne, beq_iff_eq, ↓reduceIte] at hci
          by_cases hcond : ((((a >>> sh) &&& 1) == w) &&
              ((a ^^^ b) == (1 <<< sh) || ((a ^^^ b) == 7 && (a == 0 || a == 7)))) = true
          · have hcond' := Bool.and_eq_true_iff.mp hcond
            have hwEq : w = if s.testBit 13 then 1 else 0 := by
              dsimp only [w]; rw [hSide1, and_one_eq_ite_testBit]
            exact ⟨hne, by simpa [hSh2, hwEq] using hcond'.1, by simpa [hSh2] using hcond'.2⟩
          · rw [Bool.eq_false_iff.mpr hcond] at hci; simp at hci
        unfold wordStateVal; rw [h12, h13]
        refine sinkStep_eq T₀ T₁ U (s.testBit 13) hPremU _ _ _
          (fun i x z =>
            let a := (s >>> (3 * i.val)) &&& 7; let b := (t >>> (3 * i.val)) &&& 7
            if a ^^^ b == 7 then (if x = z then 1 else 0)
            else (Matrix.of (thetaArm (if a.testBit 0 then T₁ else T₀) i) * J i (a.testBit 1)) x z)
          (fun i hi => (wordArm_factor_snk T₀ T₁ J hGen i _ _ (hArmLt s _) (hArmLt t _) _
            (hArm i hi).1 (hArm i hi).2.1 (hArm i hi).2.2).1)
          (fun i hi => (wordArm_factor_snk T₀ T₁ J hGen i _ _ (hArmLt s _) (hArmLt t _) _
            (hArm i hi).1 (hArm i hi).2.1 (hArm i hi).2.2).2)
          (fun i hni => by rw [hOutArm i hni])
    · have hhubF : (hub == 1 || hub == 2) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨fun h1 => hhubCases (Or.inl h1), fun h2 => hhubCases (Or.inr h2)⟩
      simp [hhubF] at hStep
  · simp [ht] at hStep

/-- **Soundness of `'P'` 3-letter word paths over EVERY field `K`.** -/
theorem checkWordPath_sound {K : Type} [Field K] {f g : Nat} {path : List Nat}
    (h : checkWordPath f g path = true) :
    HyperTNEntailsK K (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (fourArmPrem f g)) := by
  rw [hyperTNEntailsK_exactPremSet_iff]
  intro Dom _ _ T₀ T₁ hPrem
  have hExJ : ∀ (i : Fin 4) (c : Bool),
      ∃ G : Matrix (Dom (i, true)) (Dom (i, false)) K,
        Matrix.of (thetaArm (if c then T₁ else T₀) i) * G *
          Matrix.of (thetaArm (if c then T₁ else T₀) i) =
        Matrix.of (thetaArm (if c then T₁ else T₀) i) :=
    fun i c => exists_generalized_inverse_field (Matrix.of (thetaArm (if c then T₁ else T₀) i))
  let J : ∀ (i : Fin 4) (_ : Bool), Matrix (Dom (i, true)) (Dom (i, false)) K :=
    fun i c => (hExJ i c).choose
  have hGen := fun i c => (hExJ i c).choose_spec
  have hAux : ∀ (p : List Nat) (curr : Nat),
      checkWordPathAux f g curr p = true →
      wordStateVal T₀ T₁ J curr = wordStateVal T₀ T₁ J 16383 := by
    intro p; induction p with
    | nil => intro curr hp; simp only [checkWordPathAux, beq_iff_eq] at hp; rw [hp]
    | cons t rest ih =>
      intro curr hp; simp only [checkWordPathAux, Bool.and_eq_true] at hp
      exact (checkWordStep_preserves T₀ T₁ J hGen hPrem hp.1).trans (ih t hp.2)
  have hVal0 : wordStateVal T₀ T₁ J 0 = evalFullTNK (thetaMArmInc 4) T₀ ∅ emptyLegAssign := by
    rw [evalFullTNK_thetaMArm]; unfold wordStateVal
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, Nat.zero_shiftRight, Nat.zero_and]
    congr 1; exact Finset.prod_congr rfl fun i _ => by
      simpa [armWord] using congrFun (congrFun (hGen i false) (x i)) (y i)
  have hVal1 : wordStateVal T₀ T₁ J 16383 = evalFullTNK (thetaMArmInc 4) T₁ ∅ emptyLegAssign := by
    rw [evalFullTNK_thetaMArm]; unfold wordStateVal
    have hb12 : (16383 : Nat).testBit 12 = true := by decide
    have hb13 : (16383 : Nat).testBit 13 = true := by decide
    have hbArm : ∀ i : Fin 4, (16383 >>> (3 * i.val)) &&& 7 = 7 := by decide
    have h7 : (7 : Nat).testBit 0 = true ∧ (7 : Nat).testBit 1 = true ∧ (7 : Nat).testBit 2 = true := by decide
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [hb12, hb13, ↓reduceIte, hbArm]
    congr 1; exact Finset.prod_congr rfl fun i _ => by
      simpa [armWord, h7] using congrFun (congrFun (hGen i true) (x i)) (y i)
  funext x
  have hx : x = emptyLegAssign := funext fun l => False.elim (Finset.notMem_empty l.1 l.2)
  rw [hx, ← hVal0, ← hVal1]; exact hAux path 0 h

private def flipStateVal {K : Type} [Field K]
    {Dom : Fin 4 × Bool → Type} [∀ l, Fintype (Dom l)]
    (T₀ T₁ : ∀ e : Fin (4 + 2), HNTensorK K Dom (thetaMArmInc 4 e)) (x : Nat) : K :=
  ∑ a : (∀ i : Fin 4, Dom (i, false)), ∑ b : (∀ i : Fin 4, Dom (i, true)),
    thetaSrc (if x.testBit 4 then T₁ else T₀) a *
    thetaSnk (if x.testBit 5 then T₁ else T₀) b *
    ∏ i : Fin 4, thetaArm (if x.testBit i.val then T₁ else T₀) i (a i) (b i)

private lemma flipStep_bits {x y : Nat}
    (hMono : (x &&& (x ^^^ y)) = 0 ∨ (x &&& (x ^^^ y)) = (x ^^^ y))
    (k j : Nat) (hk : (x ^^^ y).testBit k = true) (hj : (x ^^^ y).testBit j = true) :
    x.testBit j = x.testBit k ∧ y.testBit j = !(x.testBit k) := by
  have h1 : x.testBit j = x.testBit k := by
    rcases hMono with h0 | hd
    · have hj0 := congrArg (fun n => n.testBit j) h0
      have hk0 := congrArg (fun n => n.testBit k) h0
      simp [Nat.testBit_and, hj, hk] at hj0 hk0; rw [hj0, hk0]
    · have hj1 := congrArg (fun n => n.testBit j) hd
      have hk1 := congrArg (fun n => n.testBit k) hd
      simp [Nat.testBit_and, hj, hk] at hj1 hk1; rw [hj1, hk1]
  have hxor : xor (x.testBit j) (y.testBit j) = true := by rw [← Nat.testBit_xor]; exact hj
  rw [h1] at hxor
  exact ⟨h1, by cases hxk : x.testBit k <;> cases hyj : y.testBit j <;> simp_all⟩

private lemma checkFlipStep_preserves {K : Type} [Field K]
    {Dom : Fin 4 × Bool → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e : Fin (4 + 2), HNTensorK K Dom (thetaMArmInc 4 e))
    {f g x y : Nat}
    (hPrem : ∀ A ∈ fourArmPrem f g,
      evalSubTNK (thetaMArmInc 4) T₀ A (boundaryLegs (thetaMArmInc 4) A) =
      evalSubTNK (thetaMArmInc 4) T₁ A (boundaryLegs (thetaMArmInc 4) A))
    (hStep : checkFlipStep f g x y = true) :
    flipStateVal T₀ T₁ x = flipStateVal T₀ T₁ y := by
  unfold checkFlipStep at hStep
  by_cases hy : y < 64
  · simp only [hy, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hStep
    rcases hStep with ⟨⟨hMono, hHub⟩, hMaskBit⟩
    set d := x ^^^ y
    let U : Finset (Fin 4) := natToFin4 (d &&& 15)
    have hlt16 : d &&& 15 < 16 := Nat.lt_succ_of_le Nat.and_le_right
    have hUmem : ∀ i : Fin 4, i ∈ U ↔ d.testBit i.val = true := fun i => by
      have h15 : (15 : Nat).testBit i.val = true := by fin_cases i <;> decide
      simp [U, natToFin4, Nat.testBit_and, h15]
    have hEqOfFalse : ∀ k, d.testBit k = false → y.testBit k = x.testBit k := fun k hk => by
      have hxor : xor (x.testBit k) (y.testBit k) = false := by rw [← Nat.testBit_xor]; exact hk
      cases hxk : x.testBit k <;> cases hyk : y.testBit k <;> simp_all
    rcases hHub with hHub1 | hHub2
    · have h4 : d.testBit 4 = true := by
        have hsr : (d >>> 4).testBit 0 = d.testBit (4 + 0) := Nat.testBit_shiftRight d
        have h10 : (1 : Nat).testBit 0 = true := by decide
        rw [hHub1, h10] at hsr; exact hsr.symm
      have h5 : d.testBit 5 = false := by
        have hsr : (d >>> 4).testBit 1 = d.testBit (4 + 1) := Nat.testBit_shiftRight d
        have h11 : (1 : Nat).testBit 1 = false := by decide
        rw [hHub1, h11] at hsr; exact hsr.symm
      have hPremU := hPrem (sourceScope U) (by
        simp only [fourArmPrem, sepHubPremM, Finset.image_empty, Finset.union_empty,
          Finset.mem_union, Finset.mem_image]
        exact Or.inl ⟨U, by rw [mem_maskMenu_iff, fin4ToNat_natToFin4 hlt16]; simpa [hHub1] using hMaskBit, rfl⟩)
      unfold flipStateVal; rw [(flipStep_bits hMono 4 4 h4 h4).2, hEqOfFalse 5 h5]
      refine sourceStep_eq T₀ T₁ U (x.testBit 4) hPremU _ _ _ (fun _ z z' => if z = z' then 1 else 0)
        (fun i hi _ _ => by
          rw [(flipStep_bits hMono 4 i.val h4 ((hUmem i).mp hi)).1]
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte])
        (fun i hi _ _ => by
          rw [(flipStep_bits hMono 4 i.val h4 ((hUmem i).mp hi)).2]
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte])
        (fun i hni => by rw [hEqOfFalse i.val (Bool.eq_false_iff.mpr fun ht => hni ((hUmem i).mpr ht))])
    · have h4 : d.testBit 4 = false := by
        have hsr : (d >>> 4).testBit 0 = d.testBit (4 + 0) := Nat.testBit_shiftRight d
        have h20 : (2 : Nat).testBit 0 = false := by decide
        rw [hHub2, h20] at hsr; exact hsr.symm
      have h5 : d.testBit 5 = true := by
        have hsr : (d >>> 4).testBit 1 = d.testBit (4 + 1) := Nat.testBit_shiftRight d
        have h21 : (2 : Nat).testBit 1 = true := by decide
        rw [hHub2, h21] at hsr; exact hsr.symm
      have hPremU := hPrem (sinkScope U) (by
        simp only [fourArmPrem, sepHubPremM, Finset.image_empty, Finset.union_empty,
          Finset.mem_union, Finset.mem_image]
        exact Or.inr ⟨U, by rw [mem_maskMenu_iff, fin4ToNat_natToFin4 hlt16]; simpa [hHub2] using hMaskBit, rfl⟩)
      unfold flipStateVal; rw [hEqOfFalse 4 h4, (flipStep_bits hMono 5 5 h5 h5).2]
      refine sinkStep_eq T₀ T₁ U (x.testBit 5) hPremU _ _ _ (fun _ z z' => if z = z' then 1 else 0)
        (fun i hi _ _ => by
          rw [(flipStep_bits hMono 5 i.val h5 ((hUmem i).mp hi)).1]
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte])
        (fun i hi _ _ => by
          rw [(flipStep_bits hMono 5 i.val h5 ((hUmem i).mp hi)).2]
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte])
        (fun i hni => by rw [hEqOfFalse i.val (Bool.eq_false_iff.mpr fun ht => hni ((hUmem i).mpr ht))])
  · simp [hy] at hStep

/-- **Soundness of `'F'` primitive color-flip paths over EVERY field `K`.** -/
theorem checkFlipPath_sound {K : Type} [Field K] {f g : Nat} {path : List Nat}
    (h : checkFlipPath f g path = true) :
    HyperTNEntailsK K (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (fourArmPrem f g)) := by
  rw [hyperTNEntailsK_exactPremSet_iff]
  intro Dom _ _ T₀ T₁ hPrem
  have hAux : ∀ (p : List Nat) (curr : Nat),
      checkFlipPathAux f g curr p = true →
      flipStateVal T₀ T₁ curr = flipStateVal T₀ T₁ 63 := by
    intro p; induction p with
    | nil => intro curr hp; simp only [checkFlipPathAux, beq_iff_eq] at hp; rw [hp]
    | cons y rest ih =>
      intro curr hp; simp only [checkFlipPathAux, Bool.and_eq_true] at hp
      exact (checkFlipStep_preserves T₀ T₁ hPrem hp.1).trans (ih y hp.2)
  have hVal0 : flipStateVal T₀ T₁ 0 = evalFullTNK (thetaMArmInc 4) T₀ ∅ emptyLegAssign := by
    rw [evalFullTNK_thetaMArm]; unfold flipStateVal; simp
  have hVal1 : flipStateVal T₀ T₁ 63 = evalFullTNK (thetaMArmInc 4) T₁ ∅ emptyLegAssign := by
    rw [evalFullTNK_thetaMArm]; unfold flipStateVal
    have h4 : (63 : Nat).testBit 4 = true := by decide
    have h5 : (63 : Nat).testBit 5 = true := by decide
    have hi : ∀ i : Fin 4, (63 : Nat).testBit i.val = true := by decide
    simp [h4, h5, hi]
  funext x
  have hx : x = emptyLegAssign := funext fun l => False.elim (Finset.notMem_empty l.1 l.2)
  rw [hx, ← hVal0, ← hVal1]; exact hAux path 0 h

end PositiveCertificates


/-! ==========================================================================
## Section 3 — Negative Partial-Injection Pencil Soundness (`'A'`)
========================================================================== -/

section AtomCertificates

/-- Dimension on side `side` (`false` = source `U`, `true` = sink `V`) for pencil type `t < 6`. -/
def pairDim (t : Nat) (side : Bool) : Nat :=
  match t, side with
  | 0, false => 1 | 0, true => 1
  | 1, false => 1 | 1, true => 2
  | 2, false => 2 | 2, true => 1
  | _, _ => 2

lemma pairDim_pos (t : Nat) (side : Bool) : 0 < pairDim t side := by
  cases t with | zero => cases side <;> simp [pairDim] | succ t =>
  cases t with | zero => cases side <;> simp [pairDim] | succ t =>
  cases t with | zero => cases side <;> simp [pairDim] | succ _ => cases side <;> simp [pairDim]

lemma pairDim_le_two (t : Nat) (side : Bool) : pairDim t side ≤ 2 := by
  cases t with | zero => cases side <;> simp [pairDim] | succ t =>
  cases t with | zero => cases side <;> simp [pairDim] | succ t =>
  cases t with | zero => cases side <;> simp [pairDim] | succ _ => cases side <;> simp [pairDim]

/-- Partial-bijection action of pencil `t < 6` in world `s : Bool` (`side = false`: `U → V`,
`side = true`: transpose `V → U`), matching `PAIRS` in `17b-certificate-replay.py` 1:1. -/
def pairStep (t : Nat) (side s : Bool) (x : Nat) : Option Nat :=
  match t, side with
  | 0, _ => some 0
  | 1, false => if s then some 1 else some 0
  | 1, true => if (x == 0) != s then some 0 else none
  | 2, false => if (x == 0) != s then some 0 else none
  | 2, true => if s then some 1 else some 0
  | 3, false => if !s then some x else if x == 0 then some 1 else none
  | 3, true => if !s then some x else if x == 1 then some 0 else none
  | 4, false => if s then some x else if x == 0 then some 1 else none
  | 4, true => if s then some x else if x == 1 then some 0 else none
  | 5, _ => if !s then some x else some (1 - x)
  | _, _ => none

private lemma pairStep_spec :
    ∀ (t : Fin 6) (side s : Bool) (x : Fin (pairDim t.val side)) (y : Fin (pairDim t.val (!side))),
      (pairStep t.val side s x.val = some y.val ↔ pairStep t.val (!side) s y.val = some x.val) := by
  decide

private lemma pairStep_lt_bool :
    ∀ (t : Fin 6) (side s : Bool) (x : Fin (pairDim t.val side)),
      (pairStep t.val side s x.val).all (fun y => decide (y < pairDim t.val (!side))) = true := by
  decide

private lemma pairStep_lt {t : Nat} (ht : t < 6) (side s : Bool) {x y : Nat}
    (hx : x < pairDim t side) (h : pairStep t side s x = some y) :
    y < pairDim t (!side) := by
  have hb := pairStep_lt_bool ⟨t, ht⟩ side s ⟨x, hx⟩
  rw [h] at hb; simpa using hb

/-- Little-endian mixed-radix encoding / decoding of 4 coordinates. -/
def mrEnc4 (d : Fin 4 → Nat) (x : Fin 4 → Nat) : Nat :=
  x 0 + d 0 * (x 1 + d 1 * (x 2 + d 2 * x 3))

def mrDec4 (d : Fin 4 → Nat) (idx : Nat) (i : Fin 4) : Nat :=
  match i with
  | 0 => idx % d 0
  | 1 => (idx / d 0) % d 1
  | 2 => (idx / (d 0 * d 1)) % d 2
  | 3 => (idx / (d 0 * d 1 * d 2)) % d 3

def mrTot4 (d : Fin 4 → Nat) : Nat := d 0 * d 1 * d 2 * d 3

private lemma mrEnc4_lt (d x : Fin 4 → Nat) (hx : ∀ i, x i < d i) :
    mrEnc4 d x < mrTot4 d := by
  unfold mrEnc4 mrTot4
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
  have h23 : x 2 + d 2 * x 3 < d 2 * d 3 := by nlinarith
  have h123 : x 1 + d 1 * (x 2 + d 2 * x 3) < d 1 * (d 2 * d 3) := by nlinarith
  nlinarith

private lemma mrDec4_lt (d : Fin 4 → Nat) (hd : ∀ i, 0 < d i) (idx : Nat) (i : Fin 4) :
    mrDec4 d idx i < d i := by
  fin_cases i <;> exact Nat.mod_lt _ (hd _)

private lemma mrDec4_mrEnc4 (d x : Fin 4 → Nat) (hx : ∀ i, x i < d i) (i : Fin 4) :
    mrDec4 d (mrEnc4 d x) i = x i := by
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
  have hd0 : 0 < d 0 := by omega
  have hd1 : 0 < d 1 := by omega
  have hd2 : 0 < d 2 := by omega
  have hdiv0 : mrEnc4 d x / d 0 = x 1 + d 1 * (x 2 + d 2 * x 3) := by
    unfold mrEnc4; rw [Nat.add_mul_div_left _ _ hd0, Nat.div_eq_of_lt h0, zero_add]
  have hdiv1 : mrEnc4 d x / (d 0 * d 1) = x 2 + d 2 * x 3 := by
    rw [← Nat.div_div_eq_div_mul, hdiv0, Nat.add_mul_div_left _ _ hd1, Nat.div_eq_of_lt h1, zero_add]
  have hdiv2 : mrEnc4 d x / (d 0 * d 1 * d 2) = x 3 := by
    rw [← Nat.div_div_eq_div_mul, hdiv1, Nat.add_mul_div_left _ _ hd2, Nat.div_eq_of_lt h2, zero_add]
  fin_cases i
  · unfold mrDec4 mrEnc4; dsimp; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
  · unfold mrDec4; dsimp; rw [hdiv0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  · unfold mrDec4; dsimp; rw [hdiv1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
  · unfold mrDec4; dsimp; rw [hdiv2, Nat.mod_eq_of_lt h3]

private lemma mrEnc4_mrDec4 (d : Fin 4 → Nat) (hd : ∀ i, 0 < d i) {idx : Nat}
    (hidx : idx < mrTot4 d) : mrEnc4 d (mrDec4 d idx) = idx := by
  unfold mrTot4 at hidx; unfold mrEnc4 mrDec4; dsimp
  have hq3 : idx / (d 0 * d 1 * d 2) < d 3 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos (Nat.mul_pos (hd 0) (hd 1)) (hd 2))]; linarith
  rw [Nat.mod_eq_of_lt hq3]
  have h2 : (idx / (d 0 * d 1)) % d 2 + d 2 * (idx / (d 0 * d 1 * d 2)) = idx / (d 0 * d 1) := by
    have hdiv2 : idx / (d 0 * d 1 * d 2) = (idx / (d 0 * d 1)) / d 2 := (Nat.div_div_eq_div_mul ..).symm
    rw [hdiv2, add_comm, Nat.div_add_mod]
  have h1 : (idx / d 0) % d 1 + d 1 * (idx / (d 0 * d 1)) = idx / d 0 := by
    have hdiv1 : idx / (d 0 * d 1) = (idx / d 0) / d 1 := (Nat.div_div_eq_div_mul ..).symm
    rw [hdiv1, add_comm, Nat.div_add_mod]
  rw [h2, h1, add_comm, Nat.div_add_mod]

/-- Computable partial-injection image index of coordinate `idx` under mask `m` on `side`. -/
def atomImgIdx (ts : Fin 4 → Nat) (side s : Bool) (m idx : Nat) : Option Nat :=
  let dIn (i : Fin 4) : Nat := pairDim (ts i) side
  let dOut (i : Fin 4) : Nat := if m.testBit i.val then pairDim (ts i) (!side) else pairDim (ts i) side
  let stepI (i : Fin 4) : Option Nat :=
    let xi := mrDec4 dIn idx i
    if m.testBit i.val then pairStep (ts i) side s xi else some xi
  match stepI 0, stepI 1, stepI 2, stepI 3 with
  | some y0, some y1, some y2, some y3 =>
    some (y0 + dOut 0 * (y1 + dOut 1 * (y2 + dOut 2 * y3)))
  | _, _, _, _ => none

/-- Computable 0/1 observation bitmask of hub vector `v` on `side` in world `s` under mask `m`. -/
def atomObsMask (ts : Fin 4 → Nat) (side : Bool) (v : Nat) (s : Bool) (m : Nat) : Nat :=
  let n := mrTot4 (fun i => pairDim (ts i) side)
  (List.range n).foldl (fun acc idx =>
    if v.testBit (idx + if s then n else 0) then
      match atomImgIdx ts side s m idx with
      | some out => acc ||| (1 <<< out)
      | none => acc
    else acc) 0

/-- Full contraction count (in `ℕ`) of the `'A'` pencil witness in world `s`. -/
def atomCount (ts : Fin 4 → Nat) (h r : Nat) (s : Bool) : Nat :=
  let l := atomObsMask ts false h s 15
  let nr := mrTot4 (fun i => pairDim (ts i) true)
  (List.range nr).foldl (fun acc idx =>
    if l.testBit idx && r.testBit (idx + if s then nr else 0) then acc + 1 else acc) 0

/-- Check an `'A'` partial-injection pencil certificate `[t0, t1, t2, t3, h, r]`,
matching `17b-certificate-replay.py` (`atom`) 1:1. -/
def checkAtomCert (f g : Nat) (data : List Nat) : Bool :=
  match data with
  | [t0, t1, t2, t3, h, r] =>
    if !(t0 < 6 && t1 < 6 && t2 < 6 && t3 < 6) then false
    else
      let ts : Fin 4 → Nat := fun i => match i with | 0 => t0 | 1 => t1 | 2 => t2 | 3 => t3
      let okSrc := (List.range 16).all fun m =>
        !f.testBit m || (atomObsMask ts false h false m == atomObsMask ts false h true m)
      let okSnk := (List.range 16).all fun m =>
        !g.testBit m || (atomObsMask ts true r false m == atomObsMask ts true r true m)
      okSrc && okSnk && (atomCount ts h r false != atomCount ts h r true)
  | _ => false

private lemma testBit_atomObsMask_iff (ts : Fin 4 → Nat) (side : Bool) (v : Nat) (s : Bool)
    (m k : Nat) :
    (atomObsMask ts side v s m).testBit k = true ↔
      ∃ idx < mrTot4 (fun i => pairDim (ts i) side),
        v.testBit (idx + if s then mrTot4 (fun i => pairDim (ts i) side) else 0) = true ∧
        atomImgIdx ts side s m idx = some k := by
  have hAux : ∀ (l : List Nat) (acc : Nat),
      let n := mrTot4 (fun i => pairDim (ts i) side)
      (l.foldl (fun a idx =>
        if v.testBit (idx + if s then n else 0) then
          match atomImgIdx ts side s m idx with | some out => a ||| (1 <<< out) | none => a
        else a) acc).testBit k =
      (acc.testBit k || l.any fun idx =>
        v.testBit (idx + if s then n else 0) && decide (atomImgIdx ts side s m idx = some k)) := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc; simp only [List.foldl_cons, List.any_cons]; rw [ih]
      by_cases hv : v.testBit (x + if s then mrTot4 (fun i => pairDim (ts i) side) else 0) = true
      · simp only [hv, ↓reduceIte, Bool.true_and]
        cases atomImgIdx ts side s m x with
        | none => simp
        | some out => simp only [Nat.testBit_or, testBit_one_shiftLeft, Option.some.injEq, Bool.or_assoc]
      · simp [Bool.eq_false_iff.mpr hv]
  unfold atomObsMask; rw [hAux]
  simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq]

private lemma foldl_count_eq_card (p : Nat → Bool) (n : Nat) :
    (List.range n).foldl (fun acc idx => if p idx then acc + 1 else acc) 0 =
      (Finset.univ.filter (fun idx : Fin n => p idx.val = true)).card := by
  have hGen : ∀ (l : List Nat) (acc : Nat),
      l.foldl (fun a idx => if p idx then a + 1 else a) acc = acc + (l.filter p).length := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc; simp only [List.foldl_cons, List.filter_cons]; rw [ih]
      by_cases hx : p x = true
      · simp only [hx, ↓reduceIte, List.length_cons]; omega
      · simp [Bool.eq_false_iff.mpr hx]
  rw [hGen, zero_add]
  have hCard : ((List.range n).filter p).length =
      ((Finset.range n).filter (fun idx => p idx = true)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter p)]; congr 1; ext x; simp
  rw [hCard]
  apply Finset.card_bij (fun a ha => ⟨a, Finset.mem_range.mp (Finset.mem_filter.mp ha).1⟩)
  · intro a ha; simp [(Finset.mem_filter.mp ha).2]
  · intro _ _ _ _ h; exact congrArg Fin.val h
  · intro b hb; exact ⟨b.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr b.isLt,
      (Finset.mem_filter.mp hb).2⟩, Fin.ext rfl⟩

/-- Rule-5 compliant domain dimension for the `'A'` partial-injection pencil witness. -/
private abbrev atomDim (ts : Fin 4 → Nat) (l : Fin 4 × Bool) : ℕ :=
  pairDim (ts l.1) l.2

private def atomTensor (K : Type) [Field K] (ts : Fin 4 → Nat) (h r : Nat) (s : Bool) :
    ∀ e : Fin (4 + 2), HNTensorK K (fun l => Fin (atomDim ts l)) (thetaMArmInc 4 e) :=
  let srcTot := mrTot4 (fun i => pairDim (ts i) false)
  let snkTot := mrTot4 (fun i => pairDim (ts i) true)
  mkThetaTN
    (fun x => if h.testBit (mrEnc4 (fun i => pairDim (ts i) false) (fun i => (x i).val) +
        if s then srcTot else 0) then 1 else 0)
    (fun y => if r.testBit (mrEnc4 (fun i => pairDim (ts i) true) (fun i => (y i).val) +
        if s then snkTot else 0) then 1 else 0)
    (fun i a b => if pairStep (ts i) false s a.val = some b.val then 1 else 0)

/-- Unified side contraction identity covering BOTH `sourceScope` (`side = false`) and
`sinkScope` (`side = true`) in one proof. -/
private lemma atomSideSum_eq_ite_obsMask {K : Type} [Field K]
    (ts : Fin 4 → Nat) (hts : ∀ i, ts i < 6) (side : Bool) (v : Nat) (s : Bool)
    (U : Finset (Fin 4)) (bVal : Fin 4 → Nat)
    (hbLt : ∀ i, bVal i < (if i ∈ U then pairDim (ts i) (!side) else pairDim (ts i) side)) :
    let dIn (i : Fin 4) : Nat := pairDim (ts i) side
    let dOut (i : Fin 4) : Nat := if i ∈ U then pairDim (ts i) (!side) else pairDim (ts i) side
    (∑ w : (∀ i : ↥U, Fin (pairDim (ts i.1) side)),
      (if v.testBit (mrEnc4 dIn (fun i => if hi : i ∈ U then (w ⟨i, hi⟩).val else bVal i) +
          if s then mrTot4 dIn else 0) then (1 : K) else 0) *
      ∏ i : ↥U, (if pairStep (ts i.1) side s (w i).val = some (bVal i.1) then (1 : K) else 0)) =
    if (atomObsMask ts side v s (fin4ToNat U)).testBit (mrEnc4 dOut bVal) then 1 else 0 := by
  classical
  dsimp only
  set dIn : Fin 4 → Nat := fun i => pairDim (ts i) side
  set dOut : Fin 4 → Nat := fun i => if i ∈ U then pairDim (ts i) (!side) else pairDim (ts i) side
  have hUnique : ∀ (w₁ w₂ : ∀ i : ↥U, Fin (pairDim (ts i.1) side)),
      (∀ i : ↥U, pairStep (ts i.1) side s (w₁ i).val = some (bVal i.1)) →
      (∀ i : ↥U, pairStep (ts i.1) side s (w₂ i).val = some (bVal i.1)) → w₁ = w₂ := by
    intro w₁ w₂ h1 h2; funext i
    have hblt : bVal i.1 < pairDim (ts i.1) (!side) := by simpa [i.2] using hbLt i.1
    have h1' := (pairStep_spec ⟨ts i.1, hts i.1⟩ side s (w₁ i) ⟨bVal i.1, hblt⟩).mp (h1 i)
    have h2' := (pairStep_spec ⟨ts i.1, hts i.1⟩ side s (w₂ i) ⟨bVal i.1, hblt⟩).mp (h2 i)
    exact Fin.ext (Option.some.inj (h1'.symm.trans h2'))
  have hOutEq : (fun i : Fin 4 =>
      if (fin4ToNat U).testBit i.val then pairDim (ts i) (!side) else pairDim (ts i) side) = dOut := by
    funext i; simp [dOut, testBit_fin4ToNat]
  have hTest : (atomObsMask ts side v s (fin4ToNat U)).testBit (mrEnc4 dOut bVal) = true ↔
      ∃ w : (∀ i : ↥U, Fin (pairDim (ts i.1) side)),
        v.testBit (mrEnc4 dIn (fun i => if hi : i ∈ U then (w ⟨i, hi⟩).val else bVal i) +
            if s then mrTot4 dIn else 0) = true ∧
        ∀ i : ↥U, pairStep (ts i.1) side s (w i).val = some (bVal i.1) := by
    rw [testBit_atomObsMask_iff]
    constructor
    · rintro ⟨idx, hidx, hbit, himg⟩
      set st : Fin 4 → Option Nat := fun i =>
        let xi := mrDec4 dIn idx i
        if (fin4ToNat U).testBit i.val then pairStep (ts i) side s xi else some xi
      have himg' : (match st 0, st 1, st 2, st 3 with
        | some y0, some y1, some y2, some y3 =>
          some (y0 + dOut 0 * (y1 + dOut 1 * (y2 + dOut 2 * y3)))
        | _, _, _, _ => none) = some (mrEnc4 dOut bVal) := by
        dsimp only [atomImgIdx] at himg
        rw [congrFun hOutEq 0, congrFun hOutEq 1, congrFun hOutEq 2] at himg
        exact himg
      cases hs0 : st 0 with | none => rw [hs0] at himg'; simp at himg' | some y0 =>
      cases hs1 : st 1 with | none => rw [hs0, hs1] at himg'; simp at himg' | some y1 =>
      cases hs2 : st 2 with | none => rw [hs0, hs1, hs2] at himg'; simp at himg' | some y2 =>
      cases hs3 : st 3 with | none => rw [hs0, hs1, hs2, hs3] at himg'; simp at himg' | some y3 =>
      rw [hs0, hs1, hs2, hs3] at himg'
      simp only [Option.some.injEq] at himg'
      let yVec : Fin 4 → Nat := fun i => match i with | 0 => y0 | 1 => y1 | 2 => y2 | 3 => y3
      have hst : ∀ i : Fin 4, st i = some (yVec i) := fun i => by fin_cases i <;> simp [yVec, hs0, hs1, hs2, hs3]
      have hyLt : ∀ i : Fin 4, yVec i < dOut i := by
        intro i; have hsi := hst i; dsimp only [st] at hsi; rw [testBit_fin4ToNat] at hsi
        by_cases hi : i ∈ U
        · simp only [hi, decide_true, ↓reduceIte] at hsi
          have hlt := pairStep_lt (hts i) side s
            (mrDec4_lt dIn (fun j => pairDim_pos (ts j) side) idx i) hsi
          simpa [dOut, hi] using hlt
        · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsi
          rw [← hsi]; simpa [dOut, hi] using mrDec4_lt dIn (fun j => pairDim_pos (ts j) side) idx i
      have hyEq : ∀ i : Fin 4, yVec i = bVal i := fun i => by
        have hEnc : mrEnc4 dOut yVec = mrEnc4 dOut bVal := himg'
        have h1 := congrArg (fun n => mrDec4 dOut n i) hEnc
        rwa [mrDec4_mrEnc4 dOut yVec hyLt i, mrDec4_mrEnc4 dOut bVal hbLt i] at h1
      let w : ∀ i : ↥U, Fin (pairDim (ts i.1) side) :=
        fun i => ⟨mrDec4 dIn idx i.1, mrDec4_lt dIn (fun j => pairDim_pos (ts j) side) idx i.1⟩
      have hDecEq : (fun i => if hi : i ∈ U then (w ⟨i, hi⟩).val else bVal i) = mrDec4 dIn idx := by
        funext i; by_cases hi : i ∈ U
        · simp [w, hi]
        · have hsi := hst i; dsimp only [st] at hsi
          rw [testBit_fin4ToNat] at hsi
          simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsi
          simp [hi, ← hyEq i, ← hsi]
      refine ⟨w, by rwa [hDecEq, mrEnc4_mrDec4 dIn (fun j => pairDim_pos (ts j) side) hidx], fun i => ?_⟩
      have hsi := hst i.1; dsimp only [st] at hsi; rw [testBit_fin4ToNat] at hsi
      simp only [i.2, decide_true, ↓reduceIte] at hsi
      rw [hyEq i.1] at hsi; exact hsi
    · rintro ⟨w, hbit, hstep⟩
      let xVec : Fin 4 → Nat := fun i => if hi : i ∈ U then (w ⟨i, hi⟩).val else bVal i
      have hxLt : ∀ i : Fin 4, xVec i < dIn i := fun i => by
        by_cases hi : i ∈ U
        · simp only [xVec, hi, ↓reduceDIte]; exact (w ⟨i, hi⟩).isLt
        · simpa [xVec, dIn, hi] using hbLt i
      refine ⟨mrEnc4 dIn xVec, mrEnc4_lt dIn xVec hxLt, hbit, ?_⟩
      unfold atomImgIdx; dsimp only
      have hStepI : ∀ i : Fin 4,
          (let xi := mrDec4 dIn (mrEnc4 dIn xVec) i
           if (fin4ToNat U).testBit i.val then pairStep (ts i) side s xi else some xi) = some (bVal i) := by
        intro i; dsimp only; rw [mrDec4_mrEnc4 dIn xVec hxLt i, testBit_fin4ToNat]
        by_cases hi : i ∈ U
        · simp [hi, xVec, hstep ⟨i, hi⟩]
        · simp [hi, xVec]
      dsimp only at hStepI
      rw [hStepI 0, hStepI 1, hStepI 2, hStepI 3]
      dsimp only
      rw [congrFun hOutEq 0, congrFun hOutEq 1, congrFun hOutEq 2]; rfl
  by_cases htb : (atomObsMask ts side v s (fin4ToNat U)).testBit (mrEnc4 dOut bVal) = true
  · simp only [htb, ↓reduceIte]
    rcases hTest.mp htb with ⟨w₀, hbit₀, hstep₀⟩
    rw [Finset.sum_eq_single w₀]
    · rw [Finset.prod_eq_one fun i _ => by simp [hstep₀ i], mul_one, hbit₀]; simp
    · intro w _ hne
      have hNotAll : ¬ ∀ i : ↥U, pairStep (ts i.1) side s (w i).val = some (bVal i.1) :=
        fun hall => hne (hUnique w w₀ hall hstep₀)
      push Not at hNotAll; rcases hNotAll with ⟨i₀, hi₀⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀]), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ w₀) hmem
  · simp only [Bool.eq_false_iff.mpr htb, Bool.false_eq_true, ↓reduceIte]
    apply Finset.sum_eq_zero; intro w _
    by_cases hall : ∀ i : ↥U, pairStep (ts i.1) side s (w i).val = some (bVal i.1)
    · have hbitF : v.testBit (mrEnc4 dIn (fun i => if hi : i ∈ U then (w ⟨i, hi⟩).val else bVal i) +
          if s then mrTot4 dIn else 0) = false :=
        Bool.eq_false_iff.mpr fun hbitT => htb (hTest.mpr ⟨w, hbitT, hall⟩)
      rw [hbitF]; simp
    · push Not at hall; rcases hall with ⟨i₀, hi₀⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀]), mul_zero]

private lemma evalSubTNK_atomTensor_sourceScope {K : Type} [Field K]
    (ts : Fin 4 → Nat) (hts : ∀ i, ts i < 6) (h r : Nat) (s : Bool) (U : Finset (Fin 4))
    (b : LegAssign (fun l => Fin (atomDim ts l)) (boundaryLegs (thetaMArmInc 4) (sourceScope U))) :
    let dOut (i : Fin 4) : Nat := if i ∈ U then pairDim (ts i) true else pairDim (ts i) false
    let bVal (i : Fin 4) : Nat :=
      if hi : i ∈ U then (b ⟨(i, true), (mem_boundaryLegs_sourceScope U (i, true)).mpr (by simp [hi])⟩).val
      else (b ⟨(i, false), (mem_boundaryLegs_sourceScope U (i, false)).mpr (by simp [hi])⟩).val
    evalSubTNK (thetaMArmInc 4) (atomTensor K ts h r s) (sourceScope U)
        (boundaryLegs (thetaMArmInc 4) (sourceScope U)) b =
      if (atomObsMask ts false h s (fin4ToNat U)).testBit (mrEnc4 dOut bVal) then 1 else 0 := by
  dsimp only
  rw [evalSubTNK_thetaMArm_sourceScope]
  simp only [atomTensor, thetaSrc_mkThetaTN, thetaArm_mkThetaTN]
  have hbLt : ∀ i : Fin 4,
      (if hi : i ∈ U then (b ⟨(i, true), (mem_boundaryLegs_sourceScope U (i, true)).mpr (by simp [hi])⟩).val
       else (b ⟨(i, false), (mem_boundaryLegs_sourceScope U (i, false)).mpr (by simp [hi])⟩).val) <
      (if i ∈ U then pairDim (ts i) true else pairDim (ts i) false) := fun i => by
    by_cases hi : i ∈ U <;> simp only [hi, ↓reduceDIte, ↓reduceIte] <;> exact Fin.isLt _
  have hSide := atomSideSum_eq_ite_obsMask (K := K) ts hts false h s U _ hbLt
  simp only [Bool.not_false] at hSide
  rw [← hSide]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  · have hVec : (fun i : Fin 4 =>
        (if hi : i ∈ U then w ⟨i, hi⟩
         else b ⟨(i, false), (mem_boundaryLegs_sourceScope U (i, false)).mpr (by simp [hi])⟩ :
           Fin (atomDim ts (i, false))).val) =
      (fun i : Fin 4 =>
        if hi : i ∈ U then (w ⟨i, hi⟩).val
        else if hi : i ∈ U then (b ⟨(i, true), (mem_boundaryLegs_sourceScope U (i, true)).mpr (by simp [hi])⟩).val
        else (b ⟨(i, false), (mem_boundaryLegs_sourceScope U (i, false)).mpr (by simp [hi])⟩).val) :=
      funext fun i => by by_cases hi : i ∈ U <;> simp [hi]
    rw [hVec]
  · exact Finset.prod_congr rfl fun i _ => by simp [i.2]

private lemma evalSubTNK_atomTensor_sinkScope {K : Type} [Field K]
    (ts : Fin 4 → Nat) (hts : ∀ i, ts i < 6) (h r : Nat) (s : Bool) (V : Finset (Fin 4))
    (b : LegAssign (fun l => Fin (atomDim ts l)) (boundaryLegs (thetaMArmInc 4) (sinkScope V))) :
    let dOut (i : Fin 4) : Nat := if i ∈ V then pairDim (ts i) false else pairDim (ts i) true
    let bVal (i : Fin 4) : Nat :=
      if hi : i ∈ V then (b ⟨(i, false), (mem_boundaryLegs_sinkScope V (i, false)).mpr (by simp [hi])⟩).val
      else (b ⟨(i, true), (mem_boundaryLegs_sinkScope V (i, true)).mpr (by simp [hi])⟩).val
    evalSubTNK (thetaMArmInc 4) (atomTensor K ts h r s) (sinkScope V)
        (boundaryLegs (thetaMArmInc 4) (sinkScope V)) b =
      if (atomObsMask ts true r s (fin4ToNat V)).testBit (mrEnc4 dOut bVal) then 1 else 0 := by
  dsimp only
  rw [evalSubTNK_thetaMArm_sinkScope]
  simp only [atomTensor, thetaSnk_mkThetaTN, thetaArm_mkThetaTN]
  have hbLt : ∀ i : Fin 4,
      (if hi : i ∈ V then (b ⟨(i, false), (mem_boundaryLegs_sinkScope V (i, false)).mpr (by simp [hi])⟩).val
       else (b ⟨(i, true), (mem_boundaryLegs_sinkScope V (i, true)).mpr (by simp [hi])⟩).val) <
      (if i ∈ V then pairDim (ts i) false else pairDim (ts i) true) := fun i => by
    by_cases hi : i ∈ V <;> simp only [hi, ↓reduceDIte, ↓reduceIte] <;> exact Fin.isLt _
  have hSide := atomSideSum_eq_ite_obsMask (K := K) ts hts true r s V _ hbLt
  simp only [Bool.not_true] at hSide
  rw [← hSide]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  · have hVec : (fun i : Fin 4 =>
        (if hi : i ∈ V then w ⟨i, hi⟩
         else b ⟨(i, true), (mem_boundaryLegs_sinkScope V (i, true)).mpr (by simp [hi])⟩ :
           Fin (atomDim ts (i, true))).val) =
      (fun i : Fin 4 =>
        if hi : i ∈ V then (w ⟨i, hi⟩).val
        else if hi : i ∈ V then (b ⟨(i, false), (mem_boundaryLegs_sinkScope V (i, false)).mpr (by simp [hi])⟩).val
        else (b ⟨(i, true), (mem_boundaryLegs_sinkScope V (i, true)).mpr (by simp [hi])⟩).val) :=
      funext fun i => by by_cases hi : i ∈ V <;> simp [hi]
    rw [hVec]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [i.2, ↓reduceDIte]
    have hEq := pairStep_spec ⟨ts i.1, hts i.1⟩ false s
      (b ⟨(i.1, false), (mem_boundaryLegs_sinkScope V (i.1, false)).mpr (by simp [i.2])⟩) (w i)
    simp only [hEq, Bool.not_false]

private lemma evalFullTNK_atomTensor {K : Type} [Field K]
    (ts : Fin 4 → Nat) (hts : ∀ i, ts i < 6) (h r : Nat) (s : Bool) :
    evalFullTNK (thetaMArmInc 4) (atomTensor K ts h r s) ∅ emptyLegAssign =
      (atomCount ts h r s : K) := by
  classical
  rw [evalFullTNK_thetaMArm, Finset.sum_comm]
  set dSnk : Fin 4 → Nat := fun i => pairDim (ts i) true
  set nr := mrTot4 dSnk
  have hInner : ∀ y : (∀ i : Fin 4, Fin (atomDim ts (i, true))),
      (∑ x : (∀ i : Fin 4, Fin (atomDim ts (i, false))),
        thetaSrc (atomTensor K ts h r s) x * thetaSnk (atomTensor K ts h r s) y *
          ∏ i : Fin 4, thetaArm (atomTensor K ts h r s) i (x i) (y i)) =
      if (atomObsMask ts false h s 15).testBit (mrEnc4 dSnk (fun i => (y i).val)) &&
          r.testBit (mrEnc4 dSnk (fun i => (y i).val) + if s then nr else 0)
      then (1 : K) else 0 := by
    intro y
    have hFactor :
        (∑ x : (∀ i : Fin 4, Fin (atomDim ts (i, false))),
          thetaSrc (atomTensor K ts h r s) x * thetaSnk (atomTensor K ts h r s) y *
            ∏ i : Fin 4, thetaArm (atomTensor K ts h r s) i (x i) (y i)) =
        (∑ x : (∀ i : Fin 4, Fin (atomDim ts (i, false))),
          thetaSrc (atomTensor K ts h r s) x *
            ∏ i : Fin 4, thetaArm (atomTensor K ts h r s) i (x i) (y i)) *
        thetaSnk (atomTensor K ts h r s) y := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [hFactor]
    have hSumEq :
        (∑ x : (∀ i : Fin 4, Fin (atomDim ts (i, false))),
          thetaSrc (atomTensor K ts h r s) x *
            ∏ i : Fin 4, thetaArm (atomTensor K ts h r s) i (x i) (y i)) =
        if (atomObsMask ts false h s 15).testBit (mrEnc4 dSnk (fun i => (y i).val)) then 1 else 0 := by
      have hFin15 : fin4ToNat (Finset.univ : Finset (Fin 4)) = 15 := by decide
      have hSide := atomSideSum_eq_ite_obsMask (K := K) ts hts false h s Finset.univ
        (fun i => (y i).val) (fun i => by simp)
      rw [hFin15] at hSide
      have hOutEq : (fun i : Fin 4 =>
          if i ∈ (Finset.univ : Finset (Fin 4)) then pairDim (ts i) (!false) else pairDim (ts i) false) =
          dSnk := by funext i; simp [dSnk]
      rw [hOutEq] at hSide; rw [← hSide]
      let eU : (∀ i : Fin 4, Fin (atomDim ts (i, false))) ≃
          (∀ i : ↥(Finset.univ : Finset (Fin 4)), Fin (pairDim (ts i.1) false)) :=
        { toFun := fun x i => x i.1
          invFun := fun w i => w ⟨i, Finset.mem_univ i⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp eU]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [atomTensor, thetaSrc_mkThetaTN, thetaArm_mkThetaTN, Finset.mem_univ, ↓reduceDIte]
      congr 1
    rw [hSumEq]; simp only [atomTensor, thetaSnk_mkThetaTN]
    cases (atomObsMask ts false h s 15).testBit (mrEnc4 dSnk (fun i => (y i).val)) <;>
      cases r.testBit (mrEnc4 dSnk (fun i => (y i).val) + if s then nr else 0) <;> simp
  simp_rw [hInner]
  let eY : (∀ i : Fin 4, Fin (atomDim ts (i, true))) ≃ Fin nr :=
    { toFun := fun y => ⟨mrEnc4 dSnk (fun i => (y i).val), mrEnc4_lt dSnk _ (fun i => (y i).isLt)⟩
      invFun := fun idx i => ⟨mrDec4 dSnk idx.val i, mrDec4_lt dSnk (fun j => pairDim_pos (ts j) true) idx.val i⟩
      left_inv := fun y => by funext i; exact Fin.ext (mrDec4_mrEnc4 dSnk _ (fun j => (y j).isLt) i)
      right_inv := fun idx => Fin.ext (mrEnc4_mrDec4 dSnk (fun j => pairDim_pos (ts j) true) idx.isLt) }
  rw [← Equiv.sum_comp eY.symm]
  have hReidx : ∀ idx : Fin nr, mrEnc4 dSnk (fun i => (eY.symm idx i).val) = idx.val :=
    fun idx => mrEnc4_mrDec4 dSnk (fun j => pairDim_pos (ts j) true) idx.isLt
  simp_rw [hReidx]; rw [Finset.sum_boole]; unfold atomCount; rw [foldl_count_eq_card]

/-- Field-polymorphic soundness of `'A'` certificates when target counts differ in `K`. -/
theorem checkAtomCert_sound_of_cast_ne {K : Type} [Field K] {f g t0 t1 t2 t3 h r : Nat}
    (hCert : checkAtomCert f g [t0, t1, t2, t3, h, r] = true)
    (hNe : (atomCount (fun i => match i with | 0 => t0 | 1 => t1 | 2 => t2 | 3 => t3) h r false : K) ≠
           (atomCount (fun i => match i with | 0 => t0 | 1 => t1 | 2 => t2 | 3 => t3) h r true : K)) :
    TwinLE K (thetaMArmInc 4) (fourArmPrem f g) 2 := by
  unfold checkAtomCert at hCert
  by_cases hts : t0 < 6 ∧ t1 < 6 ∧ t2 < 6 ∧ t3 < 6
  · have htsB : (t0 < 6 && t1 < 6 && t2 < 6 && t3 < 6) = true := by
      simp [hts.1, hts.2.1, hts.2.2.1, hts.2.2.2]
    simp only [htsB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hCert
    rcases hCert with ⟨⟨hOkSrc, hOkSnk⟩, _⟩
    let ts : Fin 4 → Nat := fun i => match i with | 0 => t0 | 1 => t1 | 2 => t2 | 3 => t3
    have htsAll : ∀ i : Fin 4, ts i < 6 := fun i => by fin_cases i <;> simp [ts, hts]
    refine ⟨fun l => Fin (atomDim ts l), inferInstance, inferInstance,
      fun l => by simpa using pairDim_le_two (ts l.1) l.2,
      atomTensor K ts h r false, atomTensor K ts h r true, ?_, ?_⟩
    · intro A hA
      simp only [fourArmPrem, sepHubPremM, Finset.image_empty, Finset.union_empty,
        Finset.mem_union, Finset.mem_image] at hA
      rcases hA with ⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩
      · funext b
        rw [evalSubTNK_atomTensor_sourceScope ts htsAll, evalSubTNK_atomTensor_sourceScope ts htsAll]
        have hm := List.all_eq_true.mp hOkSrc (fin4ToNat U) (List.mem_range.mpr (fin4ToNat_lt U))
        rw [mem_maskMenu_iff] at hU
        simp only [hU, Bool.not_true, Bool.false_or, beq_iff_eq] at hm; rw [hm]
      · funext b
        rw [evalSubTNK_atomTensor_sinkScope ts htsAll, evalSubTNK_atomTensor_sinkScope ts htsAll]
        have hm := List.all_eq_true.mp hOkSnk (fin4ToNat V) (List.mem_range.mpr (fin4ToNat_lt V))
        rw [mem_maskMenu_iff] at hV
        simp only [hV, Bool.not_true, Bool.false_or, beq_iff_eq] at hm; rw [hm]
    · rw [hnTensorK_empty_ne_iff, evalFullTNK_atomTensor ts htsAll, evalFullTNK_atomTensor ts htsAll]
      exact hNe
  · have htsF : (t0 < 6 && t1 < 6 && t2 < 6 && t3 < 6) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
    simp [htsF] at hCert

/-- **Soundness of `'A'` partial-injection pencil certificates over EVERY characteristic-0 field `K`
(including `ℚ`, `ℝ`, `ℂ`).** -/
theorem checkAtomCert_sound {K : Type} [Field K] [CharZero K] {f g : Nat} {data : List Nat}
    (hCert : checkAtomCert f g data = true) :
    TwinLE K (thetaMArmInc 4) (fourArmPrem f g) 2 := by
  match data, hCert with
  | [t0, t1, t2, t3, h, r], hCert =>
    apply checkAtomCert_sound_of_cast_ne hCert
    unfold checkAtomCert at hCert
    by_cases hts : t0 < 6 ∧ t1 < 6 ∧ t2 < 6 ∧ t3 < 6
    · have htsB : (t0 < 6 && t1 < 6 && t2 < 6 && t3 < 6) = true := by
        simp [hts.1, hts.2.1, hts.2.2.1, hts.2.2.2]
      simp only [htsB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at hCert
      exact fun hEq => hCert.2 (Nat.cast_injective hEq)
    · have htsF : (t0 < 6 && t1 < 6 && t2 < 6 && t3 < 6) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
      simp [htsF] at hCert
  | [], hCert => simp [checkAtomCert] at hCert
  | [_], hCert => simp [checkAtomCert] at hCert
  | [_, _], hCert => simp [checkAtomCert] at hCert
  | [_, _, _], hCert => simp [checkAtomCert] at hCert
  | [_, _, _, _], hCert => simp [checkAtomCert] at hCert
  | [_, _, _, _, _], hCert => simp [checkAtomCert] at hCert
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, hCert => simp [checkAtomCert] at hCert

end AtomCertificates


/-! ==========================================================================
## Section 4 — Negative Modular Character Soundness (`'C'`) & Realification
========================================================================== -/

section CyclicCertificates

def cyclicWeight (q code : Nat) (i : Fin 4) : Nat := (code / q ^ i.val) % q

def cyclicMaskSum (q code m : Nat) : Nat :=
  ((if m.testBit 0 then cyclicWeight q code 0 else 0) +
   (if m.testBit 1 then cyclicWeight q code 1 else 0) +
   (if m.testBit 2 then cyclicWeight q code 2 else 0) +
   (if m.testBit 3 then cyclicWeight q code 3 else 0)) % q

def firstSetBit16 (f : Nat) : Option Nat :=
  (List.range 16).find? fun j => f.testBit j

/-- Check a `'C'` modular scalar character certificate `[q, code]`,
matching `17b-certificate-replay.py` (`cyclic`) 1:1. -/
def checkCyclicCert (f g : Nat) (data : List Nat) : Bool :=
  match data with
  | [q, code] =>
    if !(2 ≤ q && code < q ^ 4) then false
    else
      match firstSetBit16 f, firstSetBit16 g with
      | some j₀, some k₀ =>
        let a := cyclicMaskSum q code j₀
        let b := cyclicMaskSum q code k₀
        let okF := (List.range 16).all fun j => !f.testBit j || (cyclicMaskSum q code j == a)
        let okG := (List.range 16).all fun j => !g.testBit j || (cyclicMaskSum q code j == b)
        let tot := cyclicWeight q code 0 + cyclicWeight q code 1 +
                   cyclicWeight q code 2 + cyclicWeight q code 3
        okF && okG && (tot % q != (a + b) % q)
      | _, _ => false
  | _ => false

/-- **Complex `d = 1` Soundness of `'C'` modular character certificates.** -/
theorem checkCyclicCert_sound_complex {f g : Nat} {data : List Nat}
    (hCert : checkCyclicCert f g data = true) :
    TwinLE ℂ (thetaMArmInc 4) (fourArmPrem f g) 1 := by
  match data, hCert with
  | [], hCert => simp [checkCyclicCert] at hCert
  | [_], hCert => simp [checkCyclicCert] at hCert
  | _ :: _ :: _ :: _, hCert => simp [checkCyclicCert] at hCert
  | [q, code], hCert =>
  unfold checkCyclicCert at hCert
  by_cases hqc : 2 ≤ q ∧ code < q ^ 4
  · have hqcB : (2 ≤ q && code < q ^ 4) = true := by simp [hqc.1, hqc.2]
    simp only [hqcB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hCert
    have hqGe : 2 ≤ q := hqc.1
    cases hf0 : firstSetBit16 f with | none => simp [hf0] at hCert | some j₀ =>
    cases hg0 : firstSetBit16 g with | none => simp [hf0, hg0] at hCert | some k₀ =>
    simp only [hf0, hg0, Bool.and_eq_true, bne_iff_ne] at hCert
    rcases hCert with ⟨⟨hOkF, hOkG⟩, hDiff⟩
    set a := cyclicMaskSum q code j₀
    set b := cyclicMaskSum q code k₀
    have hqPos : 0 < q := by omega
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have haLt : a < q := Nat.mod_lt _ hqPos
    have hbLt : b < q := Nat.mod_lt _ hqPos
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
    let w : Fin 4 → Nat := cyclicWeight q code
    have hSumMask : ∀ U : Finset (Fin 4), (∑ i ∈ U, w i) % q = cyclicMaskSum q code (fin4ToNat U) := by
      intro U; unfold cyclicMaskSum
      have hF : ∑ i ∈ U, w i = ∑ i : Fin 4, if i ∈ U then w i else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext i; simp
      have hb0 : (fin4ToNat U).testBit 0 = decide ((0 : Fin 4) ∈ U) := testBit_fin4ToNat U 0
      have hb1 : (fin4ToNat U).testBit 1 = decide ((1 : Fin 4) ∈ U) := testBit_fin4ToNat U 1
      have hb2 : (fin4ToNat U).testBit 2 = decide ((2 : Fin 4) ∈ U) := testBit_fin4ToNat U 2
      have hb3 : (fin4ToNat U).testBit 3 = decide ((3 : Fin 4) ∈ U) := testBit_fin4ToNat U 3
      rw [hF, Fin.sum_univ_four]
      simp only [hb0, hb1, hb2, hb3, decide_eq_true_eq]; rfl
    let T₀ : ∀ e : Fin (4 + 2), HNTensorK ℂ (fun _ : Fin 4 × Bool => PUnit) (thetaMArmInc 4 e) :=
      fun _ _ => 1
    let T₁ : ∀ e : Fin (4 + 2), HNTensorK ℂ (fun _ : Fin 4 × Bool => PUnit) (thetaMArmInc 4 e) :=
      mkThetaTN (fun _ => ζ ^ (q - a)) (fun _ => ζ ^ (q - b)) (fun i _ _ => ζ ^ (w i))
    have hT1_0 : T₁ 0 (fun _ => PUnit.unit) = ζ ^ (q - a) := thetaSrc_mkThetaTN _ _ _ (fun _ => PUnit.unit)
    have hT1_1 : T₁ 1 (fun _ => PUnit.unit) = ζ ^ (q - b) := thetaSnk_mkThetaTN _ _ _ (fun _ => PUnit.unit)
    have hT1_arm : ∀ i : Fin 4, T₁ (mArmSite i) (fun _ => PUnit.unit) = ζ ^ (w i) :=
      fun i => thetaArm_mkThetaTN _ _ _ i PUnit.unit PUnit.unit
    refine ⟨fun _ => PUnit, inferInstance, inferInstance, fun _ => by simp, T₀, T₁, ?_, ?_⟩
    · intro A hA; funext x
      rw [evalSubTNK_dim1, evalSubTNK_dim1]; simp only [T₀, Finset.prod_const_one]
      simp only [fourArmPrem, sepHubPremM, Finset.image_empty, Finset.union_empty,
        Finset.mem_union, Finset.mem_image] at hA
      rcases hA with ⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩
      · have h0ni : (0 : Fin (4 + 2)) ∉ U.image mArmSite := by
          simp only [Finset.mem_image, not_exists, not_and]; exact fun i _ => mArmSite_ne_zero i
        rw [sourceScope, Finset.prod_insert h0ni, Finset.prod_image (fun _ _ _ _ h => mArmSite_injective h),
          hT1_0]; simp_rw [hT1_arm]; rw [Finset.prod_pow_eq_pow_sum, ← pow_add, ← hζMod]
        have hm := List.all_eq_true.mp hOkF (fin4ToNat U) (List.mem_range.mpr (fin4ToNat_lt U))
        rw [mem_maskMenu_iff] at hU; simp only [hU, Bool.not_true, Bool.false_or, beq_iff_eq] at hm
        have hMod0 : (q - a + ∑ i ∈ U, w i) % q = 0 := by
          rw [Nat.add_mod, hSumMask U, hm]
          by_cases ha0 : a = 0
          · simp [ha0]
          · have hqa : (q - a) % q = q - a := Nat.mod_eq_of_lt (by omega)
            rw [hqa, show q - a + a = q by omega, Nat.mod_self]
        rw [hMod0, pow_zero]
      · have h1ni : (1 : Fin (4 + 2)) ∉ V.image mArmSite := by
          simp only [Finset.mem_image, not_exists, not_and]; exact fun i _ => mArmSite_ne_one i
        rw [sinkScope, Finset.prod_insert h1ni, Finset.prod_image (fun _ _ _ _ h => mArmSite_injective h),
          hT1_1]; simp_rw [hT1_arm]; rw [Finset.prod_pow_eq_pow_sum, ← pow_add, ← hζMod]
        have hm := List.all_eq_true.mp hOkG (fin4ToNat V) (List.mem_range.mpr (fin4ToNat_lt V))
        rw [mem_maskMenu_iff] at hV; simp only [hV, Bool.not_true, Bool.false_or, beq_iff_eq] at hm
        have hMod0 : (q - b + ∑ i ∈ V, w i) % q = 0 := by
          rw [Nat.add_mod, hSumMask V, hm]
          by_cases hb0 : b = 0
          · simp [hb0]
          · have hqb : (q - b) % q = q - b := Nat.mod_eq_of_lt (by omega)
            rw [hqb, show q - b + b = q by omega, Nat.mod_self]
        rw [hMod0, pow_zero]
    · rw [hnTensorK_empty_ne_iff]; unfold evalFullTNK
      rw [evalSubTNK_dim1, evalSubTNK_dim1]; simp only [T₀, Finset.prod_const_one]
      have hProd : (∏ e : Fin (4 + 2), T₁ e (fun _ => PUnit.unit)) =
          ζ ^ ((q - a) + (q - b) + (w 0 + w 1 + w 2 + w 3)) := by
        rw [Fin.prod_univ_six]
        have h2 : (2 : Fin 6) = mArmSite 0 := rfl; have h3 : (3 : Fin 6) = mArmSite 1 := rfl
        have h4 : (4 : Fin 6) = mArmSite 2 := rfl; have h5 : (5 : Fin 6) = mArmSite 3 := rfl
        rw [hT1_0, hT1_1, h2, h3, h4, h5, hT1_arm, hT1_arm, hT1_arm, hT1_arm]
        simp only [← pow_add]; ring_nf
      rw [hProd]; intro hEq; have h0 := hζEqOne _ hEq.symm; apply hDiff
      have hAdd : ((q - a) + (q - b) + (w 0 + w 1 + w 2 + w 3) + (a + b)) % q = (a + b) % q := by
        rw [Nat.add_mod, h0, zero_add, Nat.mod_mod]
      have hCancel : (q - a) + (q - b) + (w 0 + w 1 + w 2 + w 3) + (a + b) =
          (w 0 + w 1 + w 2 + w 3) + q * 2 := by omega
      rwa [hCancel, Nat.add_mul_mod_self_left] at hAdd
  · have hqcF : (2 ≤ q && code < q ^ 4) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
    simp [hqcF] at hCert

private lemma sepHubPremM_empty_isFactorConn {m : ℕ}
    (S T : Finset (Finset (Fin m))) (A : Finset (Fin (m + 2))) (hA : A ∈ sepHubPremM S T ∅) :
    IsFactorConn (thetaMArmInc m) A := by
  simp only [sepHubPremM, Finset.image_empty, Finset.union_empty, Finset.mem_union,
    Finset.mem_image] at hA
  rcases hA with ⟨U, _, rfl⟩ | ⟨V, _, rfl⟩
  · exact oneSourcePrem_isFactorConn U ∅ (sourceScope U) (by simp [oneSourcePrem])
  · exact oneSourcePrem_isFactorConn ∅ {V} (sinkScope V) (by simp [oneSourcePrem])

/-- **Universal Realification of 4-Arm `d = 1` Complex Twins to `d ≤ 2` Real Twins.** -/
theorem theta4_twinLE_complex_one_to_real_two {S T : Finset (Finset (Fin 4))}
    (hTw : TwinLE ℂ (thetaMArmInc 4) (sepHubPremM S T ∅) 1) :
    TwinLE ℝ (thetaMArmInc 4) (sepHubPremM S T ∅) 2 := by
  rcases hTw with ⟨Dom, _, _, hCard, T₁, T₂, hPrem, hSep⟩
  have hExRe : ∃ (S₁ S₂ : ∀ e : Fin (4 + 2), HNTensorK ℂ Dom (thetaMArmInc 4 e)),
      (∀ A ∈ sepHubPremM S T ∅,
        evalSubTNK (thetaMArmInc 4) S₁ A (boundaryLegs (thetaMArmInc 4) A) =
        evalSubTNK (thetaMArmInc 4) S₂ A (boundaryLegs (thetaMArmInc 4) A)) ∧
      (evalFullTNK (thetaMArmInc 4) S₁ ∅ emptyLegAssign).re ≠
        (evalFullTNK (thetaMArmInc 4) S₂ ∅ emptyLegAssign).re := by
    by_cases hre : (evalFullTNK (thetaMArmInc 4) T₁ ∅ emptyLegAssign).re ≠
        (evalFullTNK (thetaMArmInc 4) T₂ ∅ emptyLegAssign).re
    · exact ⟨T₁, T₂, hPrem, hre⟩
    · push Not at hre
      have him : (evalFullTNK (thetaMArmInc 4) T₁ ∅ emptyLegAssign).im ≠
          (evalFullTNK (thetaMArmInc 4) T₂ ∅ emptyLegAssign).im :=
        fun him => (hnTensorK_empty_ne_iff _ _).mp hSep (Complex.ext hre him)
      refine ⟨rotOne 0 T₁, rotOne 0 T₂, fun A hA => funext fun y => ?_, ?_⟩
      · rw [evalSubTNK_rotOne, evalSubTNK_rotOne, hPrem A hA]
      · unfold evalFullTNK; rw [evalSubTNK_rotOne, evalSubTNK_rotOne]
        simp only [Finset.mem_univ, ↓reduceIte, Complex.I_mul_re]
        exact fun hneg => him (neg_inj.mp hneg)
  rcases hExRe with ⟨S₁, S₂, hPremS, hReNe⟩
  have hDeg := thetaMArm_isDegTwo 4
  refine ⟨LiftDom Dom, inferInstance, inferInstance, ?_,
    realifyT thetaMArmEp1 S₁, realifyT thetaMArmEp1 S₂, ?_, ?_⟩
  · intro l; change Fintype.card (Dom l × Bool) ≤ 2
    rw [Fintype.card_prod, Fintype.card_bool]; have := hCard l; omega
  · intro A hA; funext y
    have hBnd := degree2_exact_isBoundaryClosed hDeg A
    have hConn := degree2_exact_isConnSub hDeg (sepHubPremM_empty_isFactorConn S T A hA)
    have h1 := evalSubTN_realifyT hDeg hBnd hConn S₁ y
    have h2 := evalSubTN_realifyT hDeg hBnd hConn S₂ y
    rw [congrFun (hPremS A hA) (fun l => (y l).1)] at h1
    exact mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) (h1.trans h2.symm)
  · rw [hnTensorK_empty_ne_iff]; intro hEqLift
    have hFullBnd : IsBoundaryClosed (thetaMArmInc 4) thetaMArmEp1 thetaMArmEp2 Finset.univ ∅ :=
      fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    have hFullConn : IsConnSub (thetaMArmInc 4) Finset.univ ∅ := by
      have h := degree2_exact_isConnSub hDeg (thetaMArm_isFactorConn_univ (by omega : 0 < 4))
      rwa [boundaryLegs_univ] at h
    have hOpen1 : openPhase' (thetaMArmInc 4) thetaMArmEp1 Finset.univ ∅
        (emptyLegAssign (Dom := LiftDom Dom)) = 1 := by
      unfold openPhase'; exact Finset.prod_eq_one fun _ _ => Finset.prod_eq_one fun _ _ => by simp
    have hF1 := evalSubTN_realifyT hDeg hFullBnd hFullConn S₁ (emptyLegAssign (Dom := LiftDom Dom))
    have hF2 := evalSubTN_realifyT hDeg hFullBnd hFullConn S₂ (emptyLegAssign (Dom := LiftDom Dom))
    have hEmptyEq : (fun l : ↥(∅ : Finset (Fin 4 × Bool)) =>
        (emptyLegAssign (Dom := LiftDom Dom) l).1) = emptyLegAssign :=
      funext fun l => False.elim (Finset.notMem_empty l.1 l.2)
    have hEvalEq : evalSubTN (thetaMArmInc 4) (realifyT thetaMArmEp1 S₁) Finset.univ ∅
        (emptyLegAssign (Dom := LiftDom Dom)) =
      evalSubTN (thetaMArmInc 4) (realifyT thetaMArmEp1 S₂) Finset.univ ∅
        (emptyLegAssign (Dom := LiftDom Dom)) := hEqLift
    rw [hEvalEq, hOpen1, mul_one, hEmptyEq] at hF1
    rw [hOpen1, mul_one, hEmptyEq] at hF2
    exact hReNe (mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) (hF1.symm.trans hF2))

/-- **Real `d ≤ 2` Soundness of `'C'` modular character certificates.** -/
theorem checkCyclicCert_sound_real {f g : Nat} {data : List Nat}
    (hCert : checkCyclicCert f g data = true) :
    TwinLE ℝ (thetaMArmInc 4) (fourArmPrem f g) 2 :=
  theta4_twinLE_complex_one_to_real_two (checkCyclicCert_sound_complex hCert)

end CyclicCertificates


/-! ==========================================================================
## Section 5 — Observed Midpoint Deletion & Sharp Width-2 Lower Bound
========================================================================== -/

section ObservedDeletionAndSharpness

/-- **Observed Midpoint Deletion Reduction (Polymorphic Helper):**
combines a no-midpoint 4-arm cutoff `2` with Module `#143`'s `fixedMidpoint_delete_axis` and
a 3-arm separate-hub cutoff `2` (`#137`) to cover ALL optional midpoint observations `O`. -/
theorem fourArm_observedMid_cutoff_two_of_noMid {K : Type} [Field K]
    (h3Cut : ∀ (S₃ T₃ : Finset (Finset (Fin 3))) (F₃ : Finset (Fin 3)),
      ¬ HyperTNEntailsK K theta222Inc (exactPremSet theta222Inc (sepHubPrem S₃ T₃ F₃)) →
        TwinLE K theta222Inc (sepHubPrem S₃ T₃ F₃) 2)
    (hNoMid : ∀ f g : Nat, f < 65536 → g < 65536 →
      ¬ HyperTNEntailsK K (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (fourArmPrem f g)) →
        TwinLE K (thetaMArmInc 4) (fourArmPrem f g) 2)
    (S T : Finset (Finset (Fin 4))) (O : Finset (Fin 4)) :
    ¬ HyperTNEntailsK K (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (sepHubPremM S T O)) →
      TwinLE K (thetaMArmInc 4) (sepHubPremM S T O) 2 := by
  intro hNot
  by_cases hO : O.Nonempty
  · rcases hO with ⟨i₀, hi₀⟩
    rw [fixedMidpoint_delete_axis S T O i₀ hi₀, thetaMArm3_equiv_theta222_entails] at hNot
    rw [fixedMidpoint_delete_axis_twinLE S T O i₀ hi₀ (by omega), thetaMArm3_equiv_theta222_twinLE]
    exact h3Cut _ _ _ hNot
  · have hOE : O = ∅ := Finset.not_nonempty_iff_eq_empty.mp hO
    subst hOE
    have hEq : fourArmPrem (menuMask S) (menuMask T) = sepHubPremM S T ∅ := by
      simp [fourArmPrem, maskMenu_menuMask]
    rw [← hEq] at hNot ⊢
    exact hNoMid (menuMask S) (menuMask T) (menuMask_lt S) (menuMask_lt T) hNot

/-- Observed midpoint deletion over `ℝ` (instantiating `#137`'s `theta222_separateHub_cutoff_real`). -/
theorem fourArm_observedMid_cutoff_two_of_noMid_real
    (hNoMid : ∀ f g : Nat, f < 65536 → g < 65536 →
      ¬ HyperTNEntailsK ℝ (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (fourArmPrem f g)) →
        TwinLE ℝ (thetaMArmInc 4) (fourArmPrem f g) 2)
    (S T : Finset (Finset (Fin 4))) (O : Finset (Fin 4)) :
    ¬ HyperTNEntailsK ℝ (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (sepHubPremM S T O)) →
      TwinLE ℝ (thetaMArmInc 4) (sepHubPremM S T O) 2 :=
  fourArm_observedMid_cutoff_two_of_noMid
    (fun S₃ T₃ F₃ h => (theta222_separateHub_cutoff_real S₃ T₃ F₃).mp h) hNoMid S T O

/-- Observed midpoint deletion over `ℂ` (instantiating `#137`'s `theta222_separateHub_cutoff_complex`). -/
theorem fourArm_observedMid_cutoff_two_of_noMid_complex
    (hNoMid : ∀ f g : Nat, f < 65536 → g < 65536 →
      ¬ HyperTNEntailsK ℂ (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (fourArmPrem f g)) →
        TwinLE ℂ (thetaMArmInc 4) (fourArmPrem f g) 2)
    (S T : Finset (Finset (Fin 4))) (O : Finset (Fin 4)) :
    ¬ HyperTNEntailsK ℂ (thetaMArmInc 4) (exactPremSet (thetaMArmInc 4) (sepHubPremM S T O)) →
      TwinLE ℂ (thetaMArmInc 4) (sepHubPremM S T O) 2 :=
  fourArm_observedMid_cutoff_two_of_noMid
    (fun S₃ T₃ F₃ h => TwinLE.mono (by omega) ((theta222_separateHub_cutoff_complex S₃ T₃ F₃).mp h))
    hNoMid S T O

/-- **Sharp Width-2 Lower Bound (No `d = 1` Twin at `(1, 488)`):**
for `left = {∅}` (`f = 1`) and `right = {3, 5, 6, 7, 8}` (`g = 488`), the integer exponent
combination `(-1, -1, -1, 3, 1)` forces target equality at wire dimension `d = 1` over EVERY
field `K` (in particular both `ℝ` and `ℂ`). -/
theorem fourArm_sharp_not_dim1 {K : Type} [Field K] :
    ¬ TwinLE K (thetaMArmInc 4) (fourArmPrem 1 488) 1 := by
  rintro ⟨Dom, _, _, hCard, T₀, T₁, hPrem, hSep⟩
  by_cases hEmp : ∃ l : Fin 4 × Bool, IsEmpty (Dom l)
  · rcases hEmp with ⟨⟨i₀, b₀⟩, hEmpty⟩
    apply hSep; funext x
    have hZero : ∀ T : ∀ e : Fin (4 + 2), HNTensorK K Dom (thetaMArmInc 4 e),
        evalFullTNK (thetaMArmInc 4) T ∅ x = 0 := fun T => by
      have hx : x = emptyLegAssign := funext fun l => False.elim (Finset.notMem_empty l.1 l.2)
      rw [hx, evalFullTNK_thetaMArm]
      cases b₀
      · exact Finset.sum_eq_zero fun a _ => hEmpty.elim (a i₀)
      · exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun b _ => hEmpty.elim (b i₀)
    rw [hZero T₀, hZero T₁]
  · push Not at hEmp
    have hUniq : ∀ l : Fin 4 × Bool, ∃ u : Dom l, ∀ v : Dom l, v = u := fun l => by
      have hpos : 0 < Fintype.card (Dom l) := Fintype.card_pos_iff.mpr (hEmp l)
      exact Fintype.card_eq_one_iff.mp (by have := hCard l; omega)
    let u : ∀ l : Fin 4 × Bool, Dom l := fun l => (hUniq l).choose
    have hu : ∀ l (v : Dom l), v = u l := fun l => (hUniq l).choose_spec
    have hSub : ∀ (T : ∀ e : Fin (4 + 2), HNTensorK K Dom (thetaMArmInc 4 e))
        (A : Finset (Fin (4 + 2))) (O : Finset (Fin 4 × Bool)) (b : LegAssign Dom O),
        evalSubTNK (thetaMArmInc 4) T A O b = ∏ e ∈ A, T e (fun l => u l.1) := by
      intro T A O b; unfold evalSubTNK
      rw [Finset.sum_eq_single (fun l : ↥((A.biUnion (thetaMArmInc 4)) \ O) => u l.1)]
      · have hEq : ∀ e : ↥A,
            T e.1 (fun l => if h : l.1 ∈ O then b ⟨l.1, h⟩ else u l.1) = T e.1 (fun l => u l.1) :=
          fun e => congrArg (T e.1) (funext fun l => by split_ifs <;> exact hu l.1 _)
        simp_rw [hEq]
        exact Finset.prod_coe_sort A (fun e => T e (fun l => u l.1))
      · intro w _ hne; exfalso; exact hne (funext fun l => hu l.1 (w l))
      · intro h; exact absurd (Finset.mem_univ _) h
    let val (T : ∀ e : Fin (4 + 2), HNTensorK K Dom (thetaMArmInc 4 e)) (e : Fin 6) : K :=
      T e (fun l => u l.1)
    have hPremProd : ∀ A ∈ fourArmPrem 1 488, (∏ e ∈ A, val T₀ e) = ∏ e ∈ A, val T₁ e := by
      intro A hA
      have hEq := congrFun (hPrem A hA) (fun l => u l.1)
      rwa [hSub T₀, hSub T₁] at hEq
    have hMemR : ∀ m ∈ ([3, 5, 6, 7, 8] : List Nat),
        sinkScope (natToFin4 m) ∈ fourArmPrem 1 488 := by
      intro m hm
      simp only [fourArmPrem, sepHubPremM, Finset.image_empty, Finset.union_empty,
        Finset.mem_union, Finset.mem_image]
      refine Or.inr ⟨natToFin4 m, ?_, rfl⟩
      rw [mem_maskMenu_iff]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
    have hSrc : val T₀ 0 = val T₁ 0 := by
      have h := hPremProd (sourceScope ∅) (by
        simp only [fourArmPrem, sepHubPremM, Finset.image_empty, Finset.union_empty,
          Finset.mem_union, Finset.mem_image]
        exact Or.inl ⟨∅, by rw [mem_maskMenu_iff]; decide, rfl⟩)
      simpa [sourceScope] using h
    have h3 : val T₀ 1 * val T₀ 2 * val T₀ 3 = val T₁ 1 * val T₁ 2 * val T₁ 3 := by
      have h := hPremProd _ (hMemR 3 (by simp))
      have hSet : sinkScope (natToFin4 3) = ({1, 2, 3} : Finset (Fin 6)) := by decide
      rw [hSet] at h; simpa [mul_assoc] using h
    have h5 : val T₀ 1 * val T₀ 2 * val T₀ 4 = val T₁ 1 * val T₁ 2 * val T₁ 4 := by
      have h := hPremProd _ (hMemR 5 (by simp))
      have hSet : sinkScope (natToFin4 5) = ({1, 2, 4} : Finset (Fin 6)) := by decide
      rw [hSet] at h; simpa [mul_assoc] using h
    have h6 : val T₀ 1 * val T₀ 3 * val T₀ 4 = val T₁ 1 * val T₁ 3 * val T₁ 4 := by
      have h := hPremProd _ (hMemR 6 (by simp))
      have hSet : sinkScope (natToFin4 6) = ({1, 3, 4} : Finset (Fin 6)) := by decide
      rw [hSet] at h; simpa [mul_assoc] using h
    have h7 : val T₀ 1 * val T₀ 2 * val T₀ 3 * val T₀ 4 =
        val T₁ 1 * val T₁ 2 * val T₁ 3 * val T₁ 4 := by
      have h := hPremProd _ (hMemR 7 (by simp))
      have hSet : sinkScope (natToFin4 7) = ({1, 2, 3, 4} : Finset (Fin 6)) := by decide
      rw [hSet] at h; simpa [mul_assoc] using h
    have h8 : val T₀ 1 * val T₀ 5 = val T₁ 1 * val T₁ 5 := by
      have h := hPremProd _ (hMemR 8 (by simp))
      have hSet : sinkScope (natToFin4 8) = ({1, 5} : Finset (Fin 6)) := by decide
      rw [hSet] at h; simpa [mul_assoc] using h
    have hTail : val T₀ 1 * val T₀ 2 * val T₀ 3 * val T₀ 4 * val T₀ 5 =
        val T₁ 1 * val T₁ 2 * val T₁ 3 * val T₁ 4 * val T₁ 5 := by
      set P0 := (val T₀ 1 * val T₀ 2 * val T₀ 3) * (val T₀ 1 * val T₀ 2 * val T₀ 4) *
                (val T₀ 1 * val T₀ 3 * val T₀ 4)
      by_cases hP : P0 = 0
      · rcases mul_eq_zero.mp hP with hP1 | hP6
        · rcases mul_eq_zero.mp hP1 with hP3 | hP5
          · have hP3' : val T₁ 1 * val T₁ 2 * val T₁ 3 = 0 := by rwa [← h3]
            calc val T₀ 1 * val T₀ 2 * val T₀ 3 * val T₀ 4 * val T₀ 5
                = (val T₀ 1 * val T₀ 2 * val T₀ 3) * (val T₀ 4 * val T₀ 5) := by ring
              _ = (val T₁ 1 * val T₁ 2 * val T₁ 3) * (val T₁ 4 * val T₁ 5) := by rw [hP3, hP3', zero_mul, zero_mul]
              _ = val T₁ 1 * val T₁ 2 * val T₁ 3 * val T₁ 4 * val T₁ 5 := by ring
          · have hP5' : val T₁ 1 * val T₁ 2 * val T₁ 4 = 0 := by rwa [← h5]
            calc val T₀ 1 * val T₀ 2 * val T₀ 3 * val T₀ 4 * val T₀ 5
                = (val T₀ 1 * val T₀ 2 * val T₀ 4) * (val T₀ 3 * val T₀ 5) := by ring
              _ = (val T₁ 1 * val T₁ 2 * val T₁ 4) * (val T₁ 3 * val T₁ 5) := by rw [hP5, hP5', zero_mul, zero_mul]
              _ = val T₁ 1 * val T₁ 2 * val T₁ 3 * val T₁ 4 * val T₁ 5 := by ring
        · have hP6' : val T₁ 1 * val T₁ 3 * val T₁ 4 = 0 := by rwa [← h6]
          calc val T₀ 1 * val T₀ 2 * val T₀ 3 * val T₀ 4 * val T₀ 5
              = (val T₀ 1 * val T₀ 3 * val T₀ 4) * (val T₀ 2 * val T₀ 5) := by ring
            _ = (val T₁ 1 * val T₁ 3 * val T₁ 4) * (val T₁ 2 * val T₁ 5) := by rw [hP6, hP6', zero_mul, zero_mul]
            _ = val T₁ 1 * val T₁ 2 * val T₁ 3 * val T₁ 4 * val T₁ 5 := by ring
      · apply mul_left_cancel₀ hP
        calc P0 * (val T₀ 1 * val T₀ 2 * val T₀ 3 * val T₀ 4 * val T₀ 5)
            = (val T₀ 1 * val T₀ 2 * val T₀ 3 * val T₀ 4) ^ 3 * (val T₀ 1 * val T₀ 5) := by ring
          _ = (val T₁ 1 * val T₁ 2 * val T₁ 3 * val T₁ 4) ^ 3 * (val T₁ 1 * val T₁ 5) := by rw [h7, h8]
          _ = ((val T₁ 1 * val T₁ 2 * val T₁ 3) * (val T₁ 1 * val T₁ 2 * val T₁ 4) *
                (val T₁ 1 * val T₁ 3 * val T₁ 4)) *
              (val T₁ 1 * val T₁ 2 * val T₁ 3 * val T₁ 4 * val T₁ 5) := by ring
          _ = P0 * (val T₁ 1 * val T₁ 2 * val T₁ 3 * val T₁ 4 * val T₁ 5) := by rw [← h3, ← h5, ← h6]
    apply hSep; funext x; unfold evalFullTNK
    rw [hSub T₀, hSub T₁, Fin.prod_univ_six, Fin.prod_univ_six]
    change val T₀ 0 * val T₀ 1 * val T₀ 2 * val T₀ 3 * val T₀ 4 * val T₀ 5 =
      val T₁ 0 * val T₁ 1 * val T₁ 2 * val T₁ 3 * val T₁ 4 * val T₁ 5
    calc val T₀ 0 * val T₀ 1 * val T₀ 2 * val T₀ 3 * val T₀ 4 * val T₀ 5
        = val T₀ 0 * (val T₀ 1 * val T₀ 2 * val T₀ 3 * val T₀ 4 * val T₀ 5) := by ring
      _ = val T₁ 0 * (val T₁ 1 * val T₁ 2 * val T₁ 3 * val T₁ 4 * val T₁ 5) := by rw [hSrc, hTail]
      _ = val T₁ 0 * val T₁ 1 * val T₁ 2 * val T₁ 3 * val T₁ 4 * val T₁ 5 := by ring

/-- **Sharp Width-2 Witness (`fourArm_sharp_twin_dim2`):**
the explicit rational `{0, 1}` partial-injection witness `[1, 1, 1, 1, 3, 401080343]` separates
`(f = 1, g = 488)` at wire dimension `2` (`1 ≠ 0`) over EVERY field `K` (including `ℚ`, `ℝ`, `ℂ`). -/
theorem fourArm_sharp_twin_dim2 {K : Type} [Field K] :
    TwinLE K (thetaMArmInc 4) (fourArmPrem 1 488) 2 := by
  apply checkAtomCert_sound_of_cast_ne (t0 := 1) (t1 := 1) (t2 := 1) (t3 := 1) (h := 3)
    (r := 401080343) (by decide)
  have h0 : atomCount (fun i => match i with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1) 3 401080343 false = 1 := by
    decide
  have h1 : atomCount (fun i => match i with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1) 3 401080343 true = 0 := by
    decide
  rw [h0, h1]; simp

end ObservedDeletionAndSharpness

end FourArmWordsAndWitnesses
end R17
end Causality
