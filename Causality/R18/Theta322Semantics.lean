import Causality.TCFourArmCutoffAndTheta322Ranks

/-!
# Module 149 (Subfile 1A) — Unanchored `Θ(3,2,2)` Semantics, Contraction Formulas, & `ℤ₂ × ℤ₂` Symmetry

Clean tensor accessors, bitmask encoding of all 24 star scopes + long composite `BA`, exact
contraction evaluation formulas (`evalFullTNK_theta322`, `evalSubTNK_srcPrefixScope`,
`evalSubTNK_snkSuffixScope`, `evalSubTNK_longPairScope`, `evalSubTNK_long0`, `evalSubTNK_long1`),
and the O(1) bit-twiddle `ℤ₂ × ℤ₂` symmetry engine (`gShort`, `gRev`, `applySym`).
-/

set_option autoImplicit false

namespace Causality
namespace R18
namespace Theta322Semantics

open scoped BigOperators Matrix
open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCDegree2Realification
open Causality.TCTheta222AndFigure8ClosedLobes hiding theta122Inc
open Causality.TCMultiPortNoGoAndTheta122 hiding theta122Inc
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCAffRelLiftAndDiamondSpan
open Causality.TCSharpDimJumpAndFieldSqrtNegOne
open Causality.TCSeparateTheta222AndMixedWedge
open Causality.TCOneLongArmCutoffAndPrefixBarriers
open Causality.TCFourArmCutoffAndTheta322Ranks

section PrelimsAndSemantics

lemma cast_legAssign {L : Type} {Dom : L → Type} {O : Finset L}
    (b : LegAssign Dom O) {l₁ l₂ : L} (h₁ : l₁ ∈ O) (h₂ : l₂ ∈ O) (h : l₁ = l₂) :
    cast (congrArg Dom h) (b ⟨l₁, h₁⟩) = b ⟨l₂, h₂⟩ := by
  subst h; rfl

lemma cast_legAssign_eq {L : Type} {Dom : L → Type} {O : Finset L}
    (b : LegAssign Dom O) {l₁ l₂ l₃ : L} (h₁ : l₁ ∈ O) (h₂ : l₂ ∈ O)
    (e₁ : l₁ = l₃) (e₂ : l₂ = l₃) :
    cast (congrArg Dom e₁) (b ⟨l₁, h₁⟩) = cast (congrArg Dom e₂) (b ⟨l₂, h₂⟩) := by
  subst e₁; subst e₂; rfl

private lemma mem_inc_src_l0 : OneLongLeg.longWire 0 ∈ oneLongThetaInc 2 2 .src := by
  simp [oneLongThetaInc]
private lemma mem_inc_src_s0 : OneLongLeg.shortIn 0 ∈ oneLongThetaInc 2 2 .src := by
  simp [oneLongThetaInc]
private lemma mem_inc_src_s1 : OneLongLeg.shortIn 1 ∈ oneLongThetaInc 2 2 .src := by
  simp [oneLongThetaInc]
private lemma mem_inc_snk_l2 : OneLongLeg.longWire 2 ∈ oneLongThetaInc 2 2 .snk := by
  show OneLongLeg.longWire 2 ∈ insert (OneLongLeg.longWire (Fin.last 2)) _
  exact Finset.mem_insert_self _ _
private lemma mem_inc_snk_s0 : OneLongLeg.shortOut 0 ∈ oneLongThetaInc 2 2 .snk := by
  simp [oneLongThetaInc]
private lemma mem_inc_snk_s1 : OneLongLeg.shortOut 1 ∈ oneLongThetaInc 2 2 .snk := by
  simp [oneLongThetaInc]
private lemma mem_inc_A_l0 : OneLongLeg.longWire 0 ∈ oneLongThetaInc 2 2 (.long 0) := by
  simp [oneLongThetaInc]
private lemma mem_inc_A_l1 : OneLongLeg.longWire 1 ∈ oneLongThetaInc 2 2 (.long 0) := by
  simp [oneLongThetaInc]
private lemma mem_inc_B_l1 : OneLongLeg.longWire 1 ∈ oneLongThetaInc 2 2 (.long 1) := by
  simp [oneLongThetaInc]
private lemma mem_inc_B_l2 : OneLongLeg.longWire 2 ∈ oneLongThetaInc 2 2 (.long 1) := by
  simp [oneLongThetaInc]
private lemma mem_inc_C_in : OneLongLeg.shortIn 0 ∈ oneLongThetaInc 2 2 (.short 0) := by
  simp [oneLongThetaInc]
private lemma mem_inc_C_out : OneLongLeg.shortOut 0 ∈ oneLongThetaInc 2 2 (.short 0) := by
  simp [oneLongThetaInc]
private lemma mem_inc_D_in : OneLongLeg.shortIn 1 ∈ oneLongThetaInc 2 2 (.short 1) := by
  simp [oneLongThetaInc]
private lemma mem_inc_D_out : OneLongLeg.shortOut 1 ∈ oneLongThetaInc 2 2 (.short 1) := by
  simp [oneLongThetaInc]

/-- Site leg assignments for the 6 sites of `oneLongThetaInc 2 2`. -/
def legSrc {Dom : OneLongLeg 2 2 → Type}
    (x0 : Dom (.longWire 0)) (c0 : Dom (.shortIn 0)) (d0 : Dom (.shortIn 1)) :
    LegAssign Dom (oneLongThetaInc 2 2 .src) :=
  fun ⟨l, hl⟩ => match l, hl with
    | .longWire ⟨0, _⟩, _ => x0
    | .shortIn ⟨0, _⟩, _ => c0
    | .shortIn ⟨1, _⟩, _ => d0
    | .longWire ⟨1, _⟩, hl => False.elim (by simp [oneLongThetaInc] at hl)
    | .longWire ⟨2, _⟩, hl => False.elim (by simp [oneLongThetaInc] at hl)
    | .shortOut _, hl => False.elim (by simp [oneLongThetaInc] at hl)

def legSnk {Dom : OneLongLeg 2 2 → Type}
    (x2 : Dom (.longWire 2)) (c1 : Dom (.shortOut 0)) (d1 : Dom (.shortOut 1)) :
    LegAssign Dom (oneLongThetaInc 2 2 .snk) :=
  fun ⟨l, hl⟩ => match l, hl with
    | .longWire ⟨2, _⟩, _ => x2
    | .shortOut ⟨0, _⟩, _ => c1
    | .shortOut ⟨1, _⟩, _ => d1
    | .longWire ⟨0, _⟩, hl => False.elim (by simp [oneLongThetaInc] at hl)
    | .longWire ⟨1, _⟩, hl => False.elim (by simp [oneLongThetaInc] at hl)
    | .shortIn _, hl => False.elim (by simp [oneLongThetaInc] at hl)

def legA {Dom : OneLongLeg 2 2 → Type}
    (x0 : Dom (.longWire 0)) (x1 : Dom (.longWire 1)) :
    LegAssign Dom (oneLongThetaInc 2 2 (.long 0)) :=
  fun ⟨l, hl⟩ => match l, hl with
    | .longWire ⟨0, _⟩, _ => x0
    | .longWire ⟨1, _⟩, _ => x1
    | .longWire ⟨2, _⟩, hl => False.elim (by simp [oneLongThetaInc] at hl)
    | .shortIn _, hl => False.elim (by simp [oneLongThetaInc] at hl)
    | .shortOut _, hl => False.elim (by simp [oneLongThetaInc] at hl)

def legB {Dom : OneLongLeg 2 2 → Type}
    (x1 : Dom (.longWire 1)) (x2 : Dom (.longWire 2)) :
    LegAssign Dom (oneLongThetaInc 2 2 (.long 1)) :=
  fun ⟨l, hl⟩ => match l, hl with
    | .longWire ⟨1, _⟩, _ => x1
    | .longWire ⟨2, _⟩, _ => x2
    | .longWire ⟨0, _⟩, hl => False.elim (by simp [oneLongThetaInc] at hl)
    | .shortIn _, hl => False.elim (by simp [oneLongThetaInc] at hl)
    | .shortOut _, hl => False.elim (by simp [oneLongThetaInc] at hl)

def legC {Dom : OneLongLeg 2 2 → Type}
    (c0 : Dom (.shortIn 0)) (c1 : Dom (.shortOut 0)) :
    LegAssign Dom (oneLongThetaInc 2 2 (.short 0)) :=
  fun ⟨l, hl⟩ => match l, hl with
    | .shortIn ⟨0, _⟩, _ => c0
    | .shortOut ⟨0, _⟩, _ => c1
    | .shortIn ⟨1, _⟩, hl => False.elim (by simp [oneLongThetaInc] at hl)
    | .shortOut ⟨1, _⟩, hl => False.elim (by simp [oneLongThetaInc] at hl)
    | .longWire _, hl => False.elim (by simp [oneLongThetaInc] at hl)

def legD {Dom : OneLongLeg 2 2 → Type}
    (d0 : Dom (.shortIn 1)) (d1 : Dom (.shortOut 1)) :
    LegAssign Dom (oneLongThetaInc 2 2 (.short 1)) :=
  fun ⟨l, hl⟩ => match l, hl with
    | .shortIn ⟨1, _⟩, _ => d0
    | .shortOut ⟨1, _⟩, _ => d1
    | .shortIn ⟨0, _⟩, hl => False.elim (by simp [oneLongThetaInc] at hl)
    | .shortOut ⟨0, _⟩, hl => False.elim (by simp [oneLongThetaInc] at hl)
    | .longWire _, hl => False.elim (by simp [oneLongThetaInc] at hl)

/-- Coordinate accessors for a tensor network `T` on `oneLongThetaInc 2 2`. -/
def t322Src {K : Type} {Dom : OneLongLeg 2 2 → Type}
    (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
    (x0 : Dom (.longWire 0)) (c0 : Dom (.shortIn 0)) (d0 : Dom (.shortIn 1)) : K :=
  T .src (legSrc x0 c0 d0)

def t322Snk {K : Type} {Dom : OneLongLeg 2 2 → Type}
    (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
    (x2 : Dom (.longWire 2)) (c1 : Dom (.shortOut 0)) (d1 : Dom (.shortOut 1)) : K :=
  T .snk (legSnk x2 c1 d1)

def t322A {K : Type} {Dom : OneLongLeg 2 2 → Type}
    (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
    (x0 : Dom (.longWire 0)) (x1 : Dom (.longWire 1)) : K :=
  T (.long 0) (legA x0 x1)

def t322B {K : Type} {Dom : OneLongLeg 2 2 → Type}
    (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
    (x1 : Dom (.longWire 1)) (x2 : Dom (.longWire 2)) : K :=
  T (.long 1) (legB x1 x2)

def t322C {K : Type} {Dom : OneLongLeg 2 2 → Type}
    (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
    (c0 : Dom (.shortIn 0)) (c1 : Dom (.shortOut 0)) : K :=
  T (.short 0) (legC c0 c1)

def t322D {K : Type} {Dom : OneLongLeg 2 2 → Type}
    (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
    (d0 : Dom (.shortIn 1)) (d1 : Dom (.shortOut 1)) : K :=
  T (.short 1) (legD d0 d1)

/-- Constructor for a tensor network on `oneLongThetaInc 2 2`. -/
def mkT322 {K : Type} {Dom : OneLongLeg 2 2 → Type}
    (src : Dom (.longWire 0) → Dom (.shortIn 0) → Dom (.shortIn 1) → K)
    (snk : Dom (.longWire 2) → Dom (.shortOut 0) → Dom (.shortOut 1) → K)
    (A : Dom (.longWire 0) → Dom (.longWire 1) → K)
    (B : Dom (.longWire 1) → Dom (.longWire 2) → K)
    (C : Dom (.shortIn 0) → Dom (.shortOut 0) → K)
    (D : Dom (.shortIn 1) → Dom (.shortOut 1) → K) :
    ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e)
  | .src => fun x => src (x ⟨.longWire 0, mem_inc_src_l0⟩)
      (x ⟨.shortIn 0, mem_inc_src_s0⟩) (x ⟨.shortIn 1, mem_inc_src_s1⟩)
  | .snk => fun x => snk (x ⟨.longWire 2, mem_inc_snk_l2⟩)
      (x ⟨.shortOut 0, mem_inc_snk_s0⟩) (x ⟨.shortOut 1, mem_inc_snk_s1⟩)
  | .long ⟨0, _⟩ => fun x => A (x ⟨.longWire 0, mem_inc_A_l0⟩) (x ⟨.longWire 1, mem_inc_A_l1⟩)
  | .long ⟨1, _⟩ => fun x => B (x ⟨.longWire 1, mem_inc_B_l1⟩) (x ⟨.longWire 2, mem_inc_B_l2⟩)
  | .short ⟨0, _⟩ => fun x => C (x ⟨.shortIn 0, mem_inc_C_in⟩) (x ⟨.shortOut 0, mem_inc_C_out⟩)
  | .short ⟨1, _⟩ => fun x => D (x ⟨.shortIn 1, mem_inc_D_in⟩) (x ⟨.shortOut 1, mem_inc_D_out⟩)

@[simp] lemma t322Src_mkT322 {K : Type} {Dom : OneLongLeg 2 2 → Type}
    (src snk A B C D) : t322Src (K := K) (Dom := Dom) (mkT322 src snk A B C D) = src := rfl
@[simp] lemma t322Snk_mkT322 {K : Type} {Dom : OneLongLeg 2 2 → Type}
    (src snk A B C D) : t322Snk (K := K) (Dom := Dom) (mkT322 src snk A B C D) = snk := rfl
@[simp] lemma t322A_mkT322 {K : Type} {Dom : OneLongLeg 2 2 → Type}
    (src snk A B C D) : t322A (K := K) (Dom := Dom) (mkT322 src snk A B C D) = A := rfl
@[simp] lemma t322B_mkT322 {K : Type} {Dom : OneLongLeg 2 2 → Type}
    (src snk A B C D) : t322B (K := K) (Dom := Dom) (mkT322 src snk A B C D) = B := rfl
@[simp] lemma t322C_mkT322 {K : Type} {Dom : OneLongLeg 2 2 → Type}
    (src snk A B C D) : t322C (K := K) (Dom := Dom) (mkT322 src snk A B C D) = C := rfl
@[simp] lemma t322D_mkT322 {K : Type} {Dom : OneLongLeg 2 2 → Type}
    (src snk A B C D) : t322D (K := K) (Dom := Dom) (mkT322 src snk A B C D) = D := rfl

/-- Decode a 2-bit mask `m ∈ {0, 1, 2, 3}` into a subset of the 2 short arms. -/
def shortFinset (m : Nat) : Finset (Fin 2) :=
  Finset.univ.filter fun a : Fin 2 => m.testBit a.val = true

/-- Encode a subset `U ⊆ Fin 2` into a 2-bit mask `0..3`. -/
def shortMask (U : Finset (Fin 2)) : Nat :=
  (if (0 : Fin 2) ∈ U then 1 else 0) + (if (1 : Fin 2) ∈ U then 2 else 0)

lemma shortMask_lt (U : Finset (Fin 2)) : shortMask U < 4 := by
  unfold shortMask; split_ifs <;> omega

lemma shortFinset_shortMask (U : Finset (Fin 2)) : shortFinset (shortMask U) = U := by
  revert U; decide

lemma shortMask_shortFinset {m : Nat} (hm : m < 4) : shortMask (shortFinset m) = m := by
  have h : ∀ k : Fin 4, shortMask (shortFinset k.val) = k.val := by decide
  exact h ⟨m, hm⟩

/-- Source star scope for bit index `j < 12` (`l = j / 4`, `m = j % 4`). -/
def srcMaskScope (j : Nat) : Finset (OneLongSite 2 2) :=
  srcPrefixScope ⟨min (j / 4) 2, by omega⟩ (shortFinset (j % 4))

/-- Sink star scope for bit index `j < 12` (`l = j / 4`, read from sink: suffix start `2 - l`). -/
def snkMaskScope (j : Nat) : Finset (OneLongSite 2 2) :=
  snkSuffixScope ⟨2 - min (j / 4) 2, by omega⟩ (shortFinset (j % 4))

/-- The observed long-arm composite scope `{long 0, long 1}` (`BA`). -/
def longPairScope : Finset (OneLongSite 2 2) :=
  longIntervalScope 0 2

/-- No-singleton separate-hub premise family on `oneLongThetaInc 2 2` encoded by `(eq, f, g)`. -/
def theta322Prem (eq : Bool) (f g : Nat) : Finset (Finset (OneLongSite 2 2)) :=
  ((Finset.range 12).filter fun j => f.testBit j = true).image srcMaskScope ∪
  ((Finset.range 12).filter fun j => g.testBit j = true).image snkMaskScope ∪
  (if eq then {longPairScope} else ∅)

/-- Package `(eq, f, g)` as a `OneLongSeparateTheta 2 2` (so all connectivity lemmas apply!). -/
def theta322Spec (eq : Bool) (f g : Nat) : OneLongSeparateTheta 2 2 where
  intervals := if eq then {(0, 2)} else ∅
  intervals_lt := by
    intro p hp; cases eq <;> simp at hp
    subst hp; decide
  fixedShort := fun _ => false
  srcPrems := ((Finset.range 12).filter fun j => f.testBit j = true).image fun j =>
    (⟨min (j / 4) 2, by omega⟩, shortFinset (j % 4))
  snkPrems := ((Finset.range 12).filter fun j => g.testBit j = true).image fun j =>
    (⟨2 - min (j / 4) 2, by omega⟩, shortFinset (j % 4))

lemma theta322Spec_toPremSet (eq : Bool) (f g : Nat) :
    (theta322Spec eq f g).toPremSet = theta322Prem eq f g := by
  have hShort : (Finset.univ.filter fun _ : Fin 2 => false = true) = ∅ := by decide
  have hSrc : (((Finset.range 12).filter fun j => f.testBit j = true).image fun j =>
      (⟨min (j / 4) 2, by omega⟩, shortFinset (j % 4))).image (fun p => srcPrefixScope p.1 p.2) =
      ((Finset.range 12).filter fun j => f.testBit j = true).image srcMaskScope := by
    rw [Finset.image_image]; rfl
  have hSnk : (((Finset.range 12).filter fun j => g.testBit j = true).image fun j =>
      (⟨2 - min (j / 4) 2, by omega⟩, shortFinset (j % 4))).image (fun p => snkSuffixScope p.1 p.2) =
      ((Finset.range 12).filter fun j => g.testBit j = true).image snkMaskScope := by
    rw [Finset.image_image]; rfl
  unfold OneLongSeparateTheta.toPremSet theta322Spec theta322Prem
  dsimp only
  rw [hShort, Finset.image_empty, Finset.union_empty, hSrc, hSnk]
  cases eq
  · simp only [Bool.false_eq_true, ↓reduceIte, Finset.image_empty, Finset.empty_union,
      Finset.union_empty]
  · simp only [↓reduceIte, Finset.image_singleton, longPairScope]
    rw [Finset.union_assoc, Finset.union_comm]

lemma theta322Prem_isFactorConn (eq : Bool) (f g : Nat) {A : Finset (OneLongSite 2 2)}
    (hA : A ∈ theta322Prem eq f g) : IsFactorConn (oneLongThetaInc 2 2) A := by
  rw [← theta322Spec_toPremSet] at hA
  exact oneLongSeparateTheta_toPremSet_conn (theta322Spec eq f g) A hA

lemma theta322Prem_subset {eq : Bool} {f₁ f₂ g₁ g₂ : Nat}
    (hf : ∀ j < 12, f₁.testBit j = true → f₂.testBit j = true)
    (hg : ∀ j < 12, g₁.testBit j = true → g₂.testBit j = true) :
    theta322Prem eq f₁ g₁ ⊆ theta322Prem eq f₂ g₂ := by
  intro A hA
  simp only [theta322Prem, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range] at hA ⊢
  rcases hA with (⟨j, ⟨hj, hfb⟩, rfl⟩ | ⟨j, ⟨hj, hgb⟩, rfl⟩) | hEq
  · exact Or.inl (Or.inl ⟨j, ⟨hj, hf j hj hfb⟩, rfl⟩)
  · exact Or.inl (Or.inr ⟨j, ⟨hj, hg j hj hgb⟩, rfl⟩)
  · exact Or.inr hEq

lemma theta322_entails_mono {K : Type} [Field K] {eq : Bool} {f₁ f₂ g₁ g₂ : Nat}
    (hf : ∀ j < 12, f₁.testBit j = true → f₂.testBit j = true)
    (hg : ∀ j < 12, g₁.testBit j = true → g₂.testBit j = true)
    (h : HyperTNEntailsK K (oneLongThetaInc 2 2) (exactPremSet (oneLongThetaInc 2 2) (theta322Prem eq f₁ g₁))) :
    HyperTNEntailsK K (oneLongThetaInc 2 2) (exactPremSet (oneLongThetaInc 2 2) (theta322Prem eq f₂ g₂)) :=
  hyperTNEntailsK_exact_mono (theta322Prem_subset hf hg) h

lemma theta322_twinLE_anti {K : Type} [Field K] {eq : Bool} {f₁ f₂ g₁ g₂ d : Nat}
    (hf : ∀ j < 12, f₁.testBit j = true → f₂.testBit j = true)
    (hg : ∀ j < 12, g₁.testBit j = true → g₂.testBit j = true)
    (h : TwinLE K (oneLongThetaInc 2 2) (theta322Prem eq f₂ g₂) d) :
    TwinLE K (oneLongThetaInc 2 2) (theta322Prem eq f₁ g₁) d :=
  TwinLE.anti (theta322Prem_subset hf hg) h

/-! ### 1b. Contraction Formulas on `oneLongThetaInc 2 2` -/

/-- Exact degree-2 endpoint functions for `oneLongThetaInc 2 2`. -/
def theta322Ep1 : OneLongLeg 2 2 → OneLongSite 2 2
  | .longWire ⟨0, _⟩ => .src
  | .longWire ⟨1, _⟩ => .long 0
  | .longWire ⟨2, _⟩ => .long 1
  | .shortIn _ => .src
  | .shortOut a => .short a

def theta322Ep2 : OneLongLeg 2 2 → OneLongSite 2 2
  | .longWire ⟨0, _⟩ => .long 0
  | .longWire ⟨1, _⟩ => .long 1
  | .longWire ⟨2, _⟩ => .snk
  | .shortIn a => .short a
  | .shortOut _ => .snk

lemma theta322_isDegTwo : IsDegTwo (oneLongThetaInc 2 2) theta322Ep1 theta322Ep2 := by
  intro l; cases l with
  | longWire k => fin_cases k <;> refine ⟨by decide, fun e => ?_⟩ <;>
      cases e with | src => decide | snk => decide | long j => fin_cases j <;> decide | short a => fin_cases a <;> decide
  | shortIn a => fin_cases a <;> refine ⟨by decide, fun e => ?_⟩ <;>
      cases e with | src => decide | snk => decide | long j => fin_cases j <;> decide | short b => fin_cases b <;> decide
  | shortOut a => fin_cases a <;> refine ⟨by decide, fun e => ?_⟩ <;>
      cases e with | src => decide | snk => decide | long j => fin_cases j <;> decide | short b => fin_cases b <;> decide

lemma theta322_isFactorConn_univ :
    IsFactorConn (oneLongThetaInc 2 2) (Finset.univ : Finset (OneLongSite 2 2)) := by
  refine ⟨⟨.src, Finset.mem_univ _⟩, fun u _ v _ => ?_⟩
  have hToSrc : ∀ x : OneLongSite 2 2,
      Relation.ReflTransGen
        (fun a b => a ∈ (Finset.univ : Finset (OneLongSite 2 2)) ∧
          b ∈ (Finset.univ : Finset (OneLongSite 2 2)) ∧ FactorAdj (oneLongThetaInc 2 2) a b)
        .src x := by
    intro x
    have h0 : FactorAdj (oneLongThetaInc 2 2) .src (.long 0) :=
      ⟨.longWire 0, Finset.mem_inter.mpr ⟨mem_inc_src_l0, mem_inc_A_l0⟩⟩
    have h1 : FactorAdj (oneLongThetaInc 2 2) (.long 0) (.long 1) :=
      ⟨.longWire 1, Finset.mem_inter.mpr ⟨mem_inc_A_l1, mem_inc_B_l1⟩⟩
    have h2 : FactorAdj (oneLongThetaInc 2 2) (.long 1) .snk :=
      ⟨.longWire 2, Finset.mem_inter.mpr ⟨mem_inc_B_l2, mem_inc_snk_l2⟩⟩
    cases x with
    | src => exact .refl
    | long j =>
      fin_cases j
      · exact Relation.ReflTransGen.single ⟨Finset.mem_univ _, Finset.mem_univ _, h0⟩
      · exact Relation.ReflTransGen.tail
          (Relation.ReflTransGen.single ⟨Finset.mem_univ _, Finset.mem_univ _, h0⟩)
          ⟨Finset.mem_univ _, Finset.mem_univ _, h1⟩
    | snk =>
      exact Relation.ReflTransGen.tail
        (Relation.ReflTransGen.tail
          (Relation.ReflTransGen.single ⟨Finset.mem_univ _, Finset.mem_univ _, h0⟩)
          ⟨Finset.mem_univ _, Finset.mem_univ _, h1⟩)
        ⟨Finset.mem_univ _, Finset.mem_univ _, h2⟩
    | short a =>
      exact Relation.ReflTransGen.single ⟨Finset.mem_univ _, Finset.mem_univ _,
        ⟨.shortIn a, Finset.mem_inter.mpr ⟨by simp [oneLongThetaInc], by simp [oneLongThetaInc]⟩⟩⟩
  have hRev : ∀ {a b : OneLongSite 2 2},
      Relation.ReflTransGen
        (fun x y => x ∈ (Finset.univ : Finset (OneLongSite 2 2)) ∧
          y ∈ (Finset.univ : Finset (OneLongSite 2 2)) ∧ FactorAdj (oneLongThetaInc 2 2) x y) a b →
      Relation.ReflTransGen
        (fun x y => x ∈ (Finset.univ : Finset (OneLongSite 2 2)) ∧
          y ∈ (Finset.univ : Finset (OneLongSite 2 2)) ∧ FactorAdj (oneLongThetaInc 2 2) x y) b a := by
    intro a b h; induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact .head ⟨hstep.2.1, hstep.1, factorAdj_symm _ hstep.2.2⟩ ih
  exact (hRev (hToSrc u)).trans (hToSrc v)

private lemma prod_coe_sort_eq {α β : Type} [CommMonoid β] (s : Finset α)
    (f : ↥s → β) (g : α → β) (h : ∀ (a : α) (ha : a ∈ s), f ⟨a, ha⟩ = g a) :
    (∏ a : ↥s, f a) = ∏ a ∈ s, g a := by
  rw [← Finset.prod_coe_sort s g]
  exact Finset.prod_congr rfl fun a _ => h a.1 a.2

/-- Product of `f` over all 6 sites of `OneLongSite 2 2`. -/
lemma prod_univ_oneLongSite22 {M : Type} [CommMonoid M] (f : OneLongSite 2 2 → M) :
    (∏ e : OneLongSite 2 2, f e) =
      f .src * f .snk * f (.long 0) * f (.long 1) * f (.short 0) * f (.short 1) := by
  have hUniv : (Finset.univ : Finset (OneLongSite 2 2)) =
      {.src, .snk, .long 0, .long 1, .short 0, .short 1} := by
    ext e; cases e with
    | src => simp
    | snk => simp
    | long j => fin_cases j <;> simp
    | short a => fin_cases a <;> simp
  rw [hUniv]
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  ac_rfl

/-- Full contraction formula for `oneLongThetaInc 2 2`. -/
lemma evalFullTNK_theta322 {K : Type} [Field K]
    {Dom : OneLongLeg 2 2 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e)) :
    evalFullTNK (oneLongThetaInc 2 2) T ∅ emptyLegAssign =
      ∑ x0 : Dom (.longWire 0), ∑ x2 : Dom (.longWire 2),
      ∑ c0 : Dom (.shortIn 0), ∑ c1 : Dom (.shortOut 0),
      ∑ d0 : Dom (.shortIn 1), ∑ d1 : Dom (.shortOut 1),
        t322Src T x0 c0 d0 * t322Snk T x2 c1 d1 *
        (∑ x1 : Dom (.longWire 1), t322A T x0 x1 * t322B T x1 x2) *
        t322C T c0 c1 * t322D T d0 d1 := by
  unfold evalFullTNK evalSubTNK
  have hAll : ((Finset.univ : Finset (OneLongSite 2 2)).biUnion (oneLongThetaInc 2 2)) \ ∅ =
      Finset.univ := by
    ext l; simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.notMem_empty, not_false_eq_true, and_true, iff_true]
    exact ⟨theta322Ep1 l, ((theta322_isDegTwo l).2 _).mpr (Or.inl rfl)⟩
  let P := Dom (.longWire 0) × Dom (.longWire 2) × Dom (.shortIn 0) × Dom (.shortOut 0) ×
      Dom (.shortIn 1) × Dom (.shortOut 1) × Dom (.longWire 1)
  let eW : P ≃ LegAssign Dom (((Finset.univ : Finset (OneLongSite 2 2)).biUnion (oneLongThetaInc 2 2)) \ ∅) :=
    { toFun := fun ⟨x0, x2, c0, c1, d0, d1, x1⟩ ⟨l, _⟩ => match l with
        | .longWire ⟨0, _⟩ => x0
        | .longWire ⟨1, _⟩ => x1
        | .longWire ⟨2, _⟩ => x2
        | .shortIn ⟨0, _⟩ => c0
        | .shortIn ⟨1, _⟩ => d0
        | .shortOut ⟨0, _⟩ => c1
        | .shortOut ⟨1, _⟩ => d1
      invFun := fun w =>
        (w ⟨.longWire 0, by rw [hAll]; exact Finset.mem_univ _⟩,
         w ⟨.longWire 2, by rw [hAll]; exact Finset.mem_univ _⟩,
         w ⟨.shortIn 0, by rw [hAll]; exact Finset.mem_univ _⟩,
         w ⟨.shortOut 0, by rw [hAll]; exact Finset.mem_univ _⟩,
         w ⟨.shortIn 1, by rw [hAll]; exact Finset.mem_univ _⟩,
         w ⟨.shortOut 1, by rw [hAll]; exact Finset.mem_univ _⟩,
         w ⟨.longWire 1, by rw [hAll]; exact Finset.mem_univ _⟩)
      left_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl
      right_inv := fun w => by
        funext ⟨l, hl⟩; cases l with
        | longWire k => fin_cases k <;> rfl
        | shortIn a => fin_cases a <;> rfl
        | shortOut a => fin_cases a <;> rfl }
  rw [← Equiv.sum_comp eW]
  simp only [P, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x2 _ =>
    Finset.sum_congr rfl fun c0 _ => Finset.sum_congr rfl fun c1 _ =>
    Finset.sum_congr rfl fun d0 _ => Finset.sum_congr rfl fun d1 _ => ?_
  have hTerm : ∀ x1 : Dom (.longWire 1),
      (∏ e : ↥(Finset.univ : Finset (OneLongSite 2 2)),
        T e.1 (fun l => if h : l.1 ∈ (∅ : Finset (OneLongLeg 2 2)) then emptyLegAssign ⟨l.1, h⟩
          else eW (x0, x2, c0, c1, d0, d1, x1) ⟨l.1, Finset.mem_sdiff.mpr
            ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, h⟩⟩)) =
      t322Src T x0 c0 d0 * t322Snk T x2 c1 d1 * (t322A T x0 x1 * t322B T x1 x2) *
        t322C T c0 c1 * t322D T d0 d1 := by
    intro x1
    let g : OneLongSite 2 2 → K
      | .src => t322Src T x0 c0 d0
      | .snk => t322Snk T x2 c1 d1
      | .long ⟨0, _⟩ => t322A T x0 x1
      | .long ⟨1, _⟩ => t322B T x1 x2
      | .short ⟨0, _⟩ => t322C T c0 c1
      | .short ⟨1, _⟩ => t322D T d0 d1
    rw [prod_coe_sort_eq Finset.univ _ g (fun e _ => by
      cases e with
      | src =>
        dsimp only [g]; unfold t322Src; congr 1; funext ⟨l, hl⟩
        cases l with
        | longWire k => fin_cases k <;> first | rfl | exact False.elim (by simp [oneLongThetaInc] at hl)
        | shortIn a => fin_cases a <;> rfl
        | shortOut _ => exact False.elim (by simp [oneLongThetaInc] at hl)
      | snk =>
        dsimp only [g]; unfold t322Snk; congr 1; funext ⟨l, hl⟩
        cases l with
        | longWire k => fin_cases k <;> first | rfl | exact False.elim (by simp [oneLongThetaInc] at hl)
        | shortIn _ => exact False.elim (by simp [oneLongThetaInc] at hl)
        | shortOut a => fin_cases a <;> rfl
      | long j =>
        fin_cases j
        · dsimp only [g]; unfold t322A; congr 1; funext ⟨l, hl⟩
          cases l with
          | longWire k => fin_cases k <;> first | rfl | exact False.elim (by simp [oneLongThetaInc] at hl)
          | shortIn _ => exact False.elim (by simp [oneLongThetaInc] at hl)
          | shortOut _ => exact False.elim (by simp [oneLongThetaInc] at hl)
        · dsimp only [g]; unfold t322B; congr 1; funext ⟨l, hl⟩
          cases l with
          | longWire k => fin_cases k <;> first | rfl | exact False.elim (by simp [oneLongThetaInc] at hl)
          | shortIn _ => exact False.elim (by simp [oneLongThetaInc] at hl)
          | shortOut _ => exact False.elim (by simp [oneLongThetaInc] at hl)
      | short a =>
        fin_cases a
        · dsimp only [g]; unfold t322C; congr 1; funext ⟨l, hl⟩
          cases l with
          | longWire _ => exact False.elim (by simp [oneLongThetaInc] at hl)
          | shortIn b => fin_cases b <;> first | rfl | exact False.elim (by simp [oneLongThetaInc] at hl)
          | shortOut b => fin_cases b <;> first | rfl | exact False.elim (by simp [oneLongThetaInc] at hl)
        · dsimp only [g]; unfold t322D; congr 1; funext ⟨l, hl⟩
          cases l with
          | longWire _ => exact False.elim (by simp [oneLongThetaInc] at hl)
          | shortIn b => fin_cases b <;> first | rfl | exact False.elim (by simp [oneLongThetaInc] at hl)
          | shortOut b => fin_cases b <;> first | rfl | exact False.elim (by simp [oneLongThetaInc] at hl)),
      prod_univ_oneLongSite22 g]
    dsimp only [g]; ring
  simp_rw [hTerm]
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]

private lemma mem_boundaryLegs_theta322 (A : Finset (OneLongSite 2 2)) (l : OneLongLeg 2 2) :
    l ∈ boundaryLegs (oneLongThetaInc 2 2) A ↔
      (theta322Ep1 l ∈ A ∧ theta322Ep2 l ∉ A) ∨ (theta322Ep2 l ∈ A ∧ theta322Ep1 l ∉ A) := by
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and, (theta322_isDegTwo l).2]
  constructor
  · rintro ⟨⟨e₁, he₁A, rfl | rfl⟩, ⟨e₂, he₂N, rfl | rfl⟩⟩
    · exact absurd he₁A he₂N
    · exact Or.inl ⟨he₁A, he₂N⟩
    · exact Or.inr ⟨he₁A, he₂N⟩
    · exact absurd he₁A he₂N
  · rintro (⟨h1, h2⟩ | ⟨h2, h1⟩)
    · exact ⟨⟨theta322Ep1 l, h1, Or.inl rfl⟩, ⟨theta322Ep2 l, h2, Or.inr rfl⟩⟩
    · exact ⟨⟨theta322Ep2 l, h2, Or.inr rfl⟩, ⟨theta322Ep1 l, h1, Or.inl rfl⟩⟩

/-- Boundary of `longPairScope = {.long 0, .long 1}` is `{.longWire 0, .longWire 2}`. -/
lemma boundaryLegs_longPairScope :
    boundaryLegs (oneLongThetaInc 2 2) longPairScope = {.longWire 0, .longWire 2} := by
  ext leg; rw [mem_boundaryLegs_theta322]; revert leg; decide

lemma evalSubTNK_longPairScope {K : Type} [Field K]
    {Dom : OneLongLeg 2 2 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
    (b : LegAssign Dom (boundaryLegs (oneLongThetaInc 2 2) longPairScope)) :
    evalSubTNK (oneLongThetaInc 2 2) T longPairScope (boundaryLegs (oneLongThetaInc 2 2) longPairScope) b =
      ∑ x1 : Dom (.longWire 1),
        t322A T (b ⟨.longWire 0, by rw [boundaryLegs_longPairScope]; simp⟩) x1 *
        t322B T x1 (b ⟨.longWire 2, by rw [boundaryLegs_longPairScope]; simp⟩) := by
  unfold evalSubTNK
  have hInt : (longPairScope.biUnion (oneLongThetaInc 2 2)) \
      boundaryLegs (oneLongThetaInc 2 2) longPairScope = {.longWire 1} := by
    rw [boundaryLegs_longPairScope]; decide
  have hScope : longPairScope = {.long 0, .long 1} := by decide
  let eW : Dom (.longWire 1) ≃
      LegAssign Dom ((longPairScope.biUnion (oneLongThetaInc 2 2)) \
        boundaryLegs (oneLongThetaInc 2 2) longPairScope) :=
    { toFun := fun x1 ⟨l, hl⟩ => match l, hl with
        | .longWire ⟨1, _⟩, _ => x1
        | .longWire ⟨0, _⟩, hl => False.elim (by rw [hInt] at hl; simp at hl)
        | .longWire ⟨2, _⟩, hl => False.elim (by rw [hInt] at hl; simp at hl)
        | .shortIn _, hl => False.elim (by rw [hInt] at hl; simp at hl)
        | .shortOut _, hl => False.elim (by rw [hInt] at hl; simp at hl)
      invFun := fun w => w ⟨.longWire 1, by rw [hInt]; exact Finset.mem_singleton_self _⟩
      left_inv := fun _ => rfl
      right_inv := fun w => by
        funext ⟨l, hl⟩
        have hl' : l = .longWire 1 := Finset.mem_singleton.mp (hInt ▸ hl)
        subst hl'; rfl }
  rw [← Equiv.sum_comp eW]
  refine Finset.sum_congr rfl fun x1 _ => ?_
  let g : OneLongSite 2 2 → K
    | .long ⟨0, _⟩ => t322A T (b ⟨.longWire 0, by rw [boundaryLegs_longPairScope]; simp⟩) x1
    | .long ⟨1, _⟩ => t322B T x1 (b ⟨.longWire 2, by rw [boundaryLegs_longPairScope]; simp⟩)
    | _ => 1
  have hProd : ∀ f : OneLongSite 2 2 → K, (∏ a ∈ longPairScope, f a) = f (.long 0) * f (.long 1) :=
    fun f => by rw [hScope, Finset.prod_pair (by decide)]
  rw [prod_coe_sort_eq longPairScope _ g (fun e he => by
    rw [hScope] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · dsimp only [g]; unfold t322A; congr 1; funext ⟨l, hl⟩
      rcases l with ⟨k, hk⟩ | _ | _
      · interval_cases k
        · have hB0 : OneLongLeg.longWire ⟨0, hk⟩ ∈ boundaryLegs (oneLongThetaInc 2 2) longPairScope := by
            change OneLongLeg.longWire 0 ∈ _; rw [boundaryLegs_longPairScope]; simp
          simp only [hB0, ↓reduceDIte]; rfl
        · have hNB1 : OneLongLeg.longWire ⟨1, hk⟩ ∉ boundaryLegs (oneLongThetaInc 2 2) longPairScope := by
            change OneLongLeg.longWire 1 ∉ _; rw [boundaryLegs_longPairScope]; decide
          simp only [hNB1, ↓reduceDIte]; rfl
        · exact False.elim ((by decide : OneLongLeg.longWire 2 ∉ oneLongThetaInc 2 2 (.long 0)) hl)
      · exact False.elim (by simp [oneLongThetaInc] at hl)
      · exact False.elim (by simp [oneLongThetaInc] at hl)
    · dsimp only [g]; unfold t322B; congr 1; funext ⟨l, hl⟩
      rcases l with ⟨k, hk⟩ | _ | _
      · interval_cases k
        · exact False.elim ((by decide : OneLongLeg.longWire 0 ∉ oneLongThetaInc 2 2 (.long 1)) hl)
        · have hNB1 : OneLongLeg.longWire ⟨1, hk⟩ ∉ boundaryLegs (oneLongThetaInc 2 2) longPairScope := by
            change OneLongLeg.longWire 1 ∉ _; rw [boundaryLegs_longPairScope]; decide
          simp only [hNB1, ↓reduceDIte]; rfl
        · have hB2 : OneLongLeg.longWire ⟨2, hk⟩ ∈ boundaryLegs (oneLongThetaInc 2 2) longPairScope := by
            change OneLongLeg.longWire 2 ∈ _; rw [boundaryLegs_longPairScope]; simp
          simp only [hB2, ↓reduceDIte]; rfl
      · exact False.elim (by simp [oneLongThetaInc] at hl)
      · exact False.elim (by simp [oneLongThetaInc] at hl)),
    hProd]
  rfl

/-- Long singleton `{.long 0}` boundary and evaluation. -/
lemma boundaryLegs_long0 :
    boundaryLegs (oneLongThetaInc 2 2) (longIntervalScope 0 1) = {.longWire 0, .longWire 1} := by
  ext leg; rw [mem_boundaryLegs_theta322]; revert leg; decide

lemma evalSubTNK_long0 {K : Type} [Field K]
    {Dom : OneLongLeg 2 2 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
    (b : LegAssign Dom (boundaryLegs (oneLongThetaInc 2 2) (longIntervalScope 0 1))) :
    evalSubTNK (oneLongThetaInc 2 2) T (longIntervalScope 0 1)
        (boundaryLegs (oneLongThetaInc 2 2) (longIntervalScope 0 1)) b =
      t322A T (b ⟨.longWire 0, by rw [boundaryLegs_long0]; simp⟩)
        (b ⟨.longWire 1, by rw [boundaryLegs_long0]; simp⟩) := by
  unfold evalSubTNK
  have hInt : ((longIntervalScope (m := 2) (r := 2) 0 1).biUnion (oneLongThetaInc 2 2)) \
      boundaryLegs (oneLongThetaInc 2 2) (longIntervalScope 0 1) = ∅ := by
    rw [boundaryLegs_long0]; decide
  have hSc : longIntervalScope (m := 2) (r := 2) 0 1 = {.long 0} := by decide
  let w0 : LegAssign Dom (((longIntervalScope (m := 2) (r := 2) 0 1).biUnion (oneLongThetaInc 2 2)) \
      boundaryLegs (oneLongThetaInc 2 2) (longIntervalScope 0 1)) :=
    fun l => False.elim (Finset.notMem_empty l.1 (hInt ▸ l.2))
  have hProd : ∀ f : OneLongSite 2 2 → K, (∏ a ∈ longIntervalScope 0 1, f a) = f (.long 0) :=
    fun f => by rw [hSc, Finset.prod_singleton]
  rw [Finset.sum_eq_single w0]
  · rw [prod_coe_sort_eq (longIntervalScope 0 1) _
      (fun _ => t322A T (b ⟨.longWire 0, by rw [boundaryLegs_long0]; simp⟩)
        (b ⟨.longWire 1, by rw [boundaryLegs_long0]; simp⟩))
      (fun e he => by
        rw [hSc, Finset.mem_singleton] at he; subst he
        unfold t322A; congr 1; funext ⟨l, hl⟩
        rcases l with ⟨k, hk⟩ | _ | _
        · interval_cases k
          · have hB : OneLongLeg.longWire ⟨0, hk⟩ ∈ boundaryLegs (oneLongThetaInc 2 2) (longIntervalScope 0 1) := by
              change OneLongLeg.longWire 0 ∈ _; rw [boundaryLegs_long0]; simp
            simp only [hB, ↓reduceDIte]; rfl
          · have hB : OneLongLeg.longWire ⟨1, hk⟩ ∈ boundaryLegs (oneLongThetaInc 2 2) (longIntervalScope 0 1) := by
              change OneLongLeg.longWire 1 ∈ _; rw [boundaryLegs_long0]; simp
            simp only [hB, ↓reduceDIte]; rfl
          · exact False.elim ((by decide : OneLongLeg.longWire 2 ∉ oneLongThetaInc 2 2 (.long 0)) hl)
        · exact False.elim (by simp [oneLongThetaInc] at hl)
        · exact False.elim (by simp [oneLongThetaInc] at hl)),
      hProd]
  · intro w _ hne; exfalso; exact hne (funext fun l => False.elim (Finset.notMem_empty l.1 (hInt ▸ l.2)))
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Long-arm singleton `{.long 1}` boundary and evaluation. -/
lemma boundaryLegs_long1 :
    boundaryLegs (oneLongThetaInc 2 2) (longIntervalScope 1 2) = {.longWire 1, .longWire 2} := by
  ext leg; rw [mem_boundaryLegs_theta322]; revert leg; decide

lemma evalSubTNK_long1 {K : Type} [Field K]
    {Dom : OneLongLeg 2 2 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
    (b : LegAssign Dom (boundaryLegs (oneLongThetaInc 2 2) (longIntervalScope 1 2))) :
    evalSubTNK (oneLongThetaInc 2 2) T (longIntervalScope 1 2)
        (boundaryLegs (oneLongThetaInc 2 2) (longIntervalScope 1 2)) b =
      t322B T (b ⟨.longWire 1, by rw [boundaryLegs_long1]; simp⟩)
        (b ⟨.longWire 2, by rw [boundaryLegs_long1]; simp⟩) := by
  unfold evalSubTNK
  have hInt : ((longIntervalScope (m := 2) (r := 2) 1 2).biUnion (oneLongThetaInc 2 2)) \
      boundaryLegs (oneLongThetaInc 2 2) (longIntervalScope 1 2) = ∅ := by
    rw [boundaryLegs_long1]; decide
  have hSc : longIntervalScope (m := 2) (r := 2) 1 2 = {.long 1} := by decide
  let w0 : LegAssign Dom (((longIntervalScope (m := 2) (r := 2) 1 2).biUnion (oneLongThetaInc 2 2)) \
      boundaryLegs (oneLongThetaInc 2 2) (longIntervalScope 1 2)) :=
    fun l => False.elim (Finset.notMem_empty l.1 (hInt ▸ l.2))
  have hProd : ∀ f : OneLongSite 2 2 → K, (∏ a ∈ longIntervalScope 1 2, f a) = f (.long 1) :=
    fun f => by rw [hSc, Finset.prod_singleton]
  rw [Finset.sum_eq_single w0]
  · rw [prod_coe_sort_eq (longIntervalScope 1 2) _
      (fun _ => t322B T (b ⟨.longWire 1, by rw [boundaryLegs_long1]; simp⟩)
        (b ⟨.longWire 2, by rw [boundaryLegs_long1]; simp⟩))
      (fun e he => by
        rw [hSc, Finset.mem_singleton] at he; subst he
        unfold t322B; congr 1; funext ⟨l, hl⟩
        rcases l with ⟨k, hk⟩ | _ | _
        · interval_cases k
          · exact False.elim ((by decide : OneLongLeg.longWire 0 ∉ oneLongThetaInc 2 2 (.long 1)) hl)
          · have hB : OneLongLeg.longWire ⟨1, hk⟩ ∈ boundaryLegs (oneLongThetaInc 2 2) (longIntervalScope 1 2) := by
              change OneLongLeg.longWire 1 ∈ _; rw [boundaryLegs_long1]; simp
            simp only [hB, ↓reduceDIte]; rfl
          · have hB : OneLongLeg.longWire ⟨2, hk⟩ ∈ boundaryLegs (oneLongThetaInc 2 2) (longIntervalScope 1 2) := by
              change OneLongLeg.longWire 2 ∈ _; rw [boundaryLegs_long1]; simp
            simp only [hB, ↓reduceDIte]; rfl
        · exact False.elim (by simp [oneLongThetaInc] at hl)
        · exact False.elim (by simp [oneLongThetaInc] at hl)),
      hProd]
  · intro w _ hne; exfalso; exact hne (funext fun l => False.elim (Finset.notMem_empty l.1 (hInt ▸ l.2)))
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Boundary legs of `srcPrefixScope l U` and `snkSuffixScope (2 - l) U`. -/
def srcShortLeg (U : Finset (Fin 2)) (a : Fin 2) : OneLongLeg 2 2 :=
  if a ∈ U then .shortOut a else .shortIn a

def snkShortLeg (U : Finset (Fin 2)) (a : Fin 2) : OneLongLeg 2 2 :=
  if a ∈ U then .shortIn a else .shortOut a

private lemma mem_srcPrefixScope (l : Fin 3) (U : Finset (Fin 2)) (e : OneLongSite 2 2) :
    e ∈ srcPrefixScope l U ↔
      e = .src ∨ (∃ j : Fin 2, j.val < l.val ∧ .long j = e) ∨ (∃ a : Fin 2, a ∈ U ∧ .short a = e) := by
  simp only [srcPrefixScope, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]

private lemma mem_snkSuffixScope (l : Fin 3) (U : Finset (Fin 2)) (e : OneLongSite 2 2) :
    e ∈ snkSuffixScope l U ↔
      e = .snk ∨ (∃ j : Fin 2, l.val ≤ j.val ∧ .long j = e) ∨ (∃ a : Fin 2, a ∈ U ∧ .short a = e) := by
  simp only [snkSuffixScope, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]

lemma boundaryLegs_srcPrefixScope (l : Fin 3) (U : Finset (Fin 2)) :
    boundaryLegs (oneLongThetaInc 2 2) (srcPrefixScope l U) =
      {.longWire l, srcShortLeg U 0, srcShortLeg U 1} := by
  ext leg; rw [mem_boundaryLegs_theta322]
  by_cases h0 : (0 : Fin 2) ∈ U <;> by_cases h1 : (1 : Fin 2) ∈ U <;>
    fin_cases l <;> cases leg with
    | longWire k => fin_cases k <;> simp [theta322Ep1, theta322Ep2, mem_srcPrefixScope, srcShortLeg, h0, h1]
    | shortIn a => fin_cases a <;> simp [theta322Ep1, theta322Ep2, mem_srcPrefixScope, srcShortLeg, h0, h1]
    | shortOut a => fin_cases a <;> simp [theta322Ep1, theta322Ep2, mem_srcPrefixScope, srcShortLeg, h0, h1]

lemma boundaryLegs_snkSuffixScope (l : Fin 3) (U : Finset (Fin 2)) :
    boundaryLegs (oneLongThetaInc 2 2) (snkSuffixScope l U) =
      {.longWire l, snkShortLeg U 0, snkShortLeg U 1} := by
  ext leg; rw [mem_boundaryLegs_theta322]
  by_cases h0 : (0 : Fin 2) ∈ U <;> by_cases h1 : (1 : Fin 2) ∈ U <;>
    fin_cases l <;> cases leg with
    | longWire k => fin_cases k <;> simp [theta322Ep1, theta322Ep2, mem_snkSuffixScope, snkShortLeg, h0, h1]
    | shortIn a => fin_cases a <;> simp [theta322Ep1, theta322Ep2, mem_snkSuffixScope, snkShortLeg, h0, h1]
    | shortOut a => fin_cases a <;> simp [theta322Ep1, theta322Ep2, mem_snkSuffixScope, snkShortLeg, h0, h1]

/-- Unified coordinate formula for `srcPrefixScope l U` (all 12 source star scopes in one formula!). -/
def srcPrefixVal {K : Type} [Field K] {Dom : OneLongLeg 2 2 → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
    (l : Fin 3) (U : Finset (Fin 2))
    (xl : Dom (.longWire l)) (bc : Dom (srcShortLeg U 0)) (bd : Dom (srcShortLeg U 1)) : K :=
  ∑ x0 : Dom (.longWire 0), ∑ c0 : Dom (.shortIn 0), ∑ d0 : Dom (.shortIn 1),
    t322Src T x0 c0 d0 *
    (match l, xl with
      | ⟨0, _⟩, xl => if x0 = xl then 1 else 0
      | ⟨1, _⟩, xl => t322A T x0 xl
      | ⟨2, _⟩, xl => ∑ x1 : Dom (.longWire 1), t322A T x0 x1 * t322B T x1 xl) *
    (if h0 : (0 : Fin 2) ∈ U then t322C T c0 (cast (by simp [srcShortLeg, h0]) bc)
     else if c0 = cast (by simp [srcShortLeg, h0]) bc then 1 else 0) *
    (if h1 : (1 : Fin 2) ∈ U then t322D T d0 (cast (by simp [srcShortLeg, h1]) bd)
     else if d0 = cast (by simp [srcShortLeg, h1]) bd then 1 else 0)

/-- Unified coordinate formula for `snkSuffixScope l U` (all 12 sink star scopes in one formula!). -/
def snkSuffixVal {K : Type} [Field K] {Dom : OneLongLeg 2 2 → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
    (l : Fin 3) (U : Finset (Fin 2))
    (xl : Dom (.longWire l)) (bc : Dom (snkShortLeg U 0)) (bd : Dom (snkShortLeg U 1)) : K :=
  ∑ x2 : Dom (.longWire 2), ∑ c1 : Dom (.shortOut 0), ∑ d1 : Dom (.shortOut 1),
    t322Snk T x2 c1 d1 *
    (match l, xl with
      | ⟨2, _⟩, xl => if xl = x2 then 1 else 0
      | ⟨1, _⟩, xl => t322B T xl x2
      | ⟨0, _⟩, xl => ∑ x1 : Dom (.longWire 1), t322A T xl x1 * t322B T x1 x2) *
    (if h0 : (0 : Fin 2) ∈ U then t322C T (cast (by simp [snkShortLeg, h0]) bc) c1
     else if c1 = cast (by simp [snkShortLeg, h0]) bc then 1 else 0) *
    (if h1 : (1 : Fin 2) ∈ U then t322D T (cast (by simp [snkShortLeg, h1]) bd) d1
     else if d1 = cast (by simp [snkShortLeg, h1]) bd then 1 else 0)

private def srcLongSet : Fin 3 → Finset (OneLongSite 2 2)
  | ⟨0, _⟩ => ∅
  | ⟨1, _⟩ => {.long 0}
  | ⟨2, _⟩ => {.long 0, .long 1}

private def srcLongProd {K : Type} [Field K] (f : OneLongSite 2 2 → K) : Fin 3 → K
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => f (.long 0)
  | ⟨2, _⟩ => f (.long 0) * f (.long 1)

private def srcLongInt (Dom : OneLongLeg 2 2 → Type) : Fin 3 → Type
  | ⟨0, _⟩ => PUnit
  | ⟨1, _⟩ => Dom (.longWire 0)
  | ⟨2, _⟩ => Dom (.longWire 0) × Dom (.longWire 1)

private instance instFintypeSrcLongInt (Dom : OneLongLeg 2 2 → Type) [∀ l, Fintype (Dom l)] :
    ∀ l : Fin 3, Fintype (srcLongInt Dom l)
  | ⟨0, _⟩ => inferInstanceAs (Fintype PUnit)
  | ⟨1, _⟩ => inferInstanceAs (Fintype (Dom (.longWire 0)))
  | ⟨2, _⟩ => inferInstanceAs (Fintype (Dom (.longWire 0) × Dom (.longWire 1)))

private def srcLongX0 {Dom : OneLongLeg 2 2 → Type} :
    ∀ l : Fin 3, srcLongInt Dom l → Dom (.longWire l) → Dom (.longWire 0)
  | ⟨0, _⟩, _, xl => xl
  | ⟨1, _⟩, x0, _ => x0
  | ⟨2, _⟩, (x0, _), _ => x0

private def srcLongFactor {K : Type} [Field K] {Dom : OneLongLeg 2 2 → Type}
    (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e)) :
    ∀ l : Fin 3, srcLongInt Dom l → Dom (.longWire l) → K
  | ⟨0, _⟩, _, _ => 1
  | ⟨1, _⟩, x0, xl => t322A T x0 xl
  | ⟨2, _⟩, (x0, x1), xl => t322A T x0 x1 * t322B T x1 xl

private def srcLongSiteVal {K : Type} [Field K] {Dom : OneLongLeg 2 2 → Type}
    (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e)) :
    ∀ l : Fin 3, srcLongInt Dom l → Dom (.longWire l) → Fin 2 → K
  | ⟨0, _⟩, _, _, _ => 1
  | ⟨1, _⟩, x0, xl, ⟨0, _⟩ => t322A T x0 xl
  | ⟨1, _⟩, _, _, ⟨1, _⟩ => 1
  | ⟨2, _⟩, (x0, x1), _, ⟨0, _⟩ => t322A T x0 x1
  | ⟨2, _⟩, (_, x1), xl, ⟨1, _⟩ => t322B T x1 xl

private lemma mem_boundaryLegs_srcPrefixScope (l : Fin 3) (U : Finset (Fin 2)) (leg : OneLongLeg 2 2) :
    leg ∈ boundaryLegs (oneLongThetaInc 2 2) (srcPrefixScope l U) ↔
      leg = .longWire l ∨ leg = srcShortLeg U 0 ∨ leg = srcShortLeg U 1 := by
  rw [boundaryLegs_srcPrefixScope]
  simp only [Finset.mem_insert, Finset.mem_singleton]

private lemma longWire_ne_srcShortLeg (k : Fin 3) (U : Finset (Fin 2)) (a : Fin 2) :
    OneLongLeg.longWire k ≠ srcShortLeg U a := by
  unfold srcShortLeg; split_ifs <;> simp

private lemma mem_biUnion_theta322 (A : Finset (OneLongSite 2 2)) (leg : OneLongLeg 2 2) :
    leg ∈ A.biUnion (oneLongThetaInc 2 2) ↔ theta322Ep1 leg ∈ A ∨ theta322Ep2 leg ∈ A := by
  simp only [Finset.mem_biUnion, (theta322_isDegTwo leg).2]
  constructor
  · rintro ⟨e, heA, rfl | rfl⟩
    · exact Or.inl heA
    · exact Or.inr heA
  · rintro (h1 | h2)
    · exact ⟨theta322Ep1 leg, h1, Or.inl rfl⟩
    · exact ⟨theta322Ep2 leg, h2, Or.inr rfl⟩

private lemma srcPrefixScope_int_mem (l : Fin 3) (U : Finset (Fin 2)) (leg : OneLongLeg 2 2) :
    leg ∈ ((srcPrefixScope l U).biUnion (oneLongThetaInc 2 2)) \
      boundaryLegs (oneLongThetaInc 2 2) (srcPrefixScope l U) ↔
    (1 ≤ l.val ∧ leg = .longWire 0) ∨ (l.val = 2 ∧ leg = .longWire 1) ∨
    ((0 : Fin 2) ∈ U ∧ leg = .shortIn 0) ∨ ((1 : Fin 2) ∈ U ∧ leg = .shortIn 1) := by
  rw [Finset.mem_sdiff, mem_biUnion_theta322, mem_boundaryLegs_srcPrefixScope]
  cases leg with
  | longWire k =>
    fin_cases k <;> fin_cases l <;>
      simp [theta322Ep1, theta322Ep2, mem_srcPrefixScope, longWire_ne_srcShortLeg]
  | shortIn a =>
    fin_cases a <;>
      (by_cases h0 : (0 : Fin 2) ∈ U <;> by_cases h1 : (1 : Fin 2) ∈ U <;>
        simp [theta322Ep1, mem_srcPrefixScope, srcShortLeg, h0, h1])
  | shortOut a =>
    fin_cases a <;>
      (by_cases h0 : (0 : Fin 2) ∈ U <;> by_cases h1 : (1 : Fin 2) ∈ U <;>
        simp [theta322Ep1, theta322Ep2, mem_srcPrefixScope, srcShortLeg, h0, h1])

private lemma hO_l0 (l : Fin 3) (U : Finset (Fin 2)) :
    (OneLongLeg.longWire 0 ∈ boundaryLegs (oneLongThetaInc 2 2) (srcPrefixScope l U)) ↔ l = 0 := by
  rw [mem_boundaryLegs_srcPrefixScope]
  simp [longWire_ne_srcShortLeg]; exact eq_comm

private lemma hO_l1 (l : Fin 3) (U : Finset (Fin 2)) :
    (OneLongLeg.longWire 1 ∈ boundaryLegs (oneLongThetaInc 2 2) (srcPrefixScope l U)) ↔ l = 1 := by
  rw [mem_boundaryLegs_srcPrefixScope]
  simp [longWire_ne_srcShortLeg]; exact eq_comm

private lemma hO_l2 (l : Fin 3) (U : Finset (Fin 2)) :
    (OneLongLeg.longWire 2 ∈ boundaryLegs (oneLongThetaInc 2 2) (srcPrefixScope l U)) ↔ l = 2 := by
  rw [mem_boundaryLegs_srcPrefixScope]
  simp [longWire_ne_srcShortLeg]; exact eq_comm

private lemma hO_s0in (l : Fin 3) (U : Finset (Fin 2)) :
    (OneLongLeg.shortIn 0 ∈ boundaryLegs (oneLongThetaInc 2 2) (srcPrefixScope l U)) ↔ (0 : Fin 2) ∉ U := by
  rw [mem_boundaryLegs_srcPrefixScope]
  by_cases h0 : (0 : Fin 2) ∈ U <;> by_cases h1 : (1 : Fin 2) ∈ U <;> simp [srcShortLeg, h0, h1]

private lemma hO_s1in (l : Fin 3) (U : Finset (Fin 2)) :
    (OneLongLeg.shortIn 1 ∈ boundaryLegs (oneLongThetaInc 2 2) (srcPrefixScope l U)) ↔ (1 : Fin 2) ∉ U := by
  rw [mem_boundaryLegs_srcPrefixScope]
  by_cases h0 : (0 : Fin 2) ∈ U <;> by_cases h1 : (1 : Fin 2) ∈ U <;> simp [srcShortLeg, h0, h1]

private lemma hO_s0out (l : Fin 3) (U : Finset (Fin 2)) :
    (OneLongLeg.shortOut 0 ∈ boundaryLegs (oneLongThetaInc 2 2) (srcPrefixScope l U)) ↔ (0 : Fin 2) ∈ U := by
  rw [mem_boundaryLegs_srcPrefixScope]
  by_cases h0 : (0 : Fin 2) ∈ U <;> by_cases h1 : (1 : Fin 2) ∈ U <;> simp [srcShortLeg, h0, h1]

private lemma hO_s1out (l : Fin 3) (U : Finset (Fin 2)) :
    (OneLongLeg.shortOut 1 ∈ boundaryLegs (oneLongThetaInc 2 2) (srcPrefixScope l U)) ↔ (1 : Fin 2) ∈ U := by
  rw [mem_boundaryLegs_srcPrefixScope]
  by_cases h0 : (0 : Fin 2) ∈ U <;> by_cases h1 : (1 : Fin 2) ∈ U <;> simp [srcShortLeg, h0, h1]

private lemma prod_srcPrefixScope {K : Type} [Field K] (l : Fin 3) (U : Finset (Fin 2))
    (f : OneLongSite 2 2 → K) :
    (∏ e ∈ srcPrefixScope l U, f e) =
      f .src * srcLongProd f l *
      (if (0 : Fin 2) ∈ U then f (.short 0) else 1) *
      (if (1 : Fin 2) ∈ U then f (.short 1) else 1) := by
  have hSubEq : srcPrefixScope l U =
      insert .src (srcLongSet l ∪
        ((if (0 : Fin 2) ∈ U then {.short 0} else ∅) ∪
         (if (1 : Fin 2) ∈ U then {.short 1} else ∅))) := by
    ext e; rw [mem_srcPrefixScope]
    by_cases h0 : (0 : Fin 2) ∈ U <;> by_cases h1 : (1 : Fin 2) ∈ U <;>
      fin_cases l <;> cases e with
      | src => simp
      | snk => simp [srcLongSet, h0, h1]
      | long j => fin_cases j <;> simp [srcLongSet, h0, h1]
      | short a => fin_cases a <;> simp [srcLongSet, h0, h1]
  have hNotMem : OneLongSite.src ∉ srcLongSet l ∪
      ((if (0 : Fin 2) ∈ U then {.short 0} else ∅) ∪
       (if (1 : Fin 2) ∈ U then {.short 1} else ∅)) := by
    by_cases h0 : (0 : Fin 2) ∈ U <;> by_cases h1 : (1 : Fin 2) ∈ U <;>
      fin_cases l <;> simp [srcLongSet, h0, h1]
  have hDisj1 : Disjoint (srcLongSet l)
      ((if (0 : Fin 2) ∈ U then {.short 0} else ∅) ∪
       (if (1 : Fin 2) ∈ U then {.short 1} else ∅)) := by
    rw [Finset.disjoint_left]; intro e he
    have hLong : ∃ j : Fin 2, e = .long j := by
      fin_cases l <;> simp [srcLongSet] at he
      · exact ⟨0, he⟩
      · rcases he with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rcases hLong with ⟨j, rfl⟩
    split_ifs <;> simp
  have hDisj2 : Disjoint
      (if (0 : Fin 2) ∈ U then ({.short 0} : Finset (OneLongSite 2 2)) else ∅)
      (if (1 : Fin 2) ∈ U then ({.short 1} : Finset (OneLongSite 2 2)) else ∅) := by
    split_ifs <;> simp
  rw [hSubEq, Finset.prod_insert hNotMem, Finset.prod_union hDisj1, Finset.prod_union hDisj2]
  have hL : (∏ e ∈ srcLongSet l, f e) = srcLongProd f l := by
    fin_cases l
    · dsimp only [srcLongSet, srcLongProd]; simp
    · dsimp only [srcLongSet, srcLongProd]; simp
    · exact Finset.prod_pair (by decide : (OneLongSite.long 0 : OneLongSite 2 2) ≠ .long 1)
  have hS0 : (∏ e ∈ (if (0 : Fin 2) ∈ U then ({.short 0} : Finset (OneLongSite 2 2)) else ∅), f e) =
      if (0 : Fin 2) ∈ U then f (.short 0) else 1 := by split_ifs <;> simp
  have hS1 : (∏ e ∈ (if (1 : Fin 2) ∈ U then ({.short 1} : Finset (OneLongSite 2 2)) else ∅), f e) =
      if (1 : Fin 2) ∈ U then f (.short 1) else 1 := by split_ifs <;> simp
  rw [hL, hS0, hS1]; ring

private lemma srcPrefixScope_int_mem_aux (l : Fin 3) (U : Finset (Fin 2)) (leg : OneLongLeg 2 2) :
    leg ∈ ((srcPrefixScope l U).biUnion (oneLongThetaInc 2 2)) \
      ({.longWire l, srcShortLeg U 0, srcShortLeg U 1} : Finset (OneLongLeg 2 2)) ↔
    (1 ≤ l.val ∧ leg = .longWire 0) ∨ (l.val = 2 ∧ leg = .longWire 1) ∨
    ((0 : Fin 2) ∈ U ∧ leg = .shortIn 0) ∨ ((1 : Fin 2) ∈ U ∧ leg = .shortIn 1) := by
  rw [← boundaryLegs_srcPrefixScope]
  exact srcPrefixScope_int_mem l U leg

private lemma mem_srcBnd_l0 (l : Fin 3) (U : Finset (Fin 2)) :
    (OneLongLeg.longWire 0 ∈ ({.longWire l, srcShortLeg U 0, srcShortLeg U 1} : Finset (OneLongLeg 2 2))) ↔ l = 0 := by
  rw [← boundaryLegs_srcPrefixScope]; exact hO_l0 l U

private lemma mem_srcBnd_l1 (l : Fin 3) (U : Finset (Fin 2)) :
    (OneLongLeg.longWire 1 ∈ ({.longWire l, srcShortLeg U 0, srcShortLeg U 1} : Finset (OneLongLeg 2 2))) ↔ l = 1 := by
  rw [← boundaryLegs_srcPrefixScope]; exact hO_l1 l U

private lemma mem_srcBnd_l2 (l : Fin 3) (U : Finset (Fin 2)) :
    (OneLongLeg.longWire 2 ∈ ({.longWire l, srcShortLeg U 0, srcShortLeg U 1} : Finset (OneLongLeg 2 2))) ↔ l = 2 := by
  rw [← boundaryLegs_srcPrefixScope]; exact hO_l2 l U

private lemma mem_srcBnd_s0in (l : Fin 3) (U : Finset (Fin 2)) :
    (OneLongLeg.shortIn 0 ∈ ({.longWire l, srcShortLeg U 0, srcShortLeg U 1} : Finset (OneLongLeg 2 2))) ↔ (0 : Fin 2) ∉ U := by
  rw [← boundaryLegs_srcPrefixScope]; exact hO_s0in l U

private lemma mem_srcBnd_s1in (l : Fin 3) (U : Finset (Fin 2)) :
    (OneLongLeg.shortIn 1 ∈ ({.longWire l, srcShortLeg U 0, srcShortLeg U 1} : Finset (OneLongLeg 2 2))) ↔ (1 : Fin 2) ∉ U := by
  rw [← boundaryLegs_srcPrefixScope]; exact hO_s1in l U

private lemma mem_srcBnd_s0out (l : Fin 3) (U : Finset (Fin 2)) :
    (OneLongLeg.shortOut 0 ∈ ({.longWire l, srcShortLeg U 0, srcShortLeg U 1} : Finset (OneLongLeg 2 2))) ↔ (0 : Fin 2) ∈ U := by
  rw [← boundaryLegs_srcPrefixScope]; exact hO_s0out l U

private lemma mem_srcBnd_s1out (l : Fin 3) (U : Finset (Fin 2)) :
    (OneLongLeg.shortOut 1 ∈ ({.longWire l, srcShortLeg U 0, srcShortLeg U 1} : Finset (OneLongLeg 2 2))) ↔ (1 : Fin 2) ∈ U := by
  rw [← boundaryLegs_srcPrefixScope]; exact hO_s1out l U

private lemma srcPrefix_collapse_long {K : Type} [Field K]
    {Dom : OneLongLeg 2 2 → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
    (l : Fin 3) (U : Finset (Fin 2))
    (xl : Dom (.longWire l)) (bc : Dom (srcShortLeg U 0)) (bd : Dom (srcShortLeg U 1)) :
    (∑ li : srcLongInt Dom l, ∑ c0 : Dom (.shortIn 0), ∑ d0 : Dom (.shortIn 1),
      t322Src T (srcLongX0 l li xl) c0 d0 * srcLongFactor T l li xl *
      (if h0 : (0 : Fin 2) ∈ U then t322C T c0 (cast (by simp [srcShortLeg, h0]) bc)
       else if c0 = cast (by simp [srcShortLeg, h0]) bc then 1 else 0) *
      (if h1 : (1 : Fin 2) ∈ U then t322D T d0 (cast (by simp [srcShortLeg, h1]) bd)
       else if d0 = cast (by simp [srcShortLeg, h1]) bd then 1 else 0)) =
    srcPrefixVal T l U xl bc bd := by
  unfold srcPrefixVal
  rcases l with ⟨_ | _ | _ | k, hk⟩
  · change (∑ _li : PUnit, ∑ c0 : Dom (.shortIn 0), ∑ d0 : Dom (.shortIn 1),
      t322Src T xl c0 d0 * 1 *
      (if h0 : (0 : Fin 2) ∈ U then t322C T c0 (cast (by simp [srcShortLeg, h0]) bc)
       else if c0 = cast (by simp [srcShortLeg, h0]) bc then 1 else 0) *
      (if h1 : (1 : Fin 2) ∈ U then t322D T d0 (cast (by simp [srcShortLeg, h1]) bd)
       else if d0 = cast (by simp [srcShortLeg, h1]) bd then 1 else 0)) = _
    simp only [Finset.univ_unique, Finset.sum_singleton, mul_one]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c0 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d0 _ => ?_
    have hite : (∑ x0 : Dom (.longWire 0),
        t322Src T x0 c0 d0 * (if x0 = xl then 1 else 0) *
          (if h0 : (0 : Fin 2) ∈ U then t322C T c0 (cast (by simp [srcShortLeg, h0]) bc)
           else if c0 = cast (by simp [srcShortLeg, h0]) bc then 1 else 0) *
          (if h1 : (1 : Fin 2) ∈ U then t322D T d0 (cast (by simp [srcShortLeg, h1]) bd)
           else if d0 = cast (by simp [srcShortLeg, h1]) bd then 1 else 0)) =
        ∑ x0 : Dom (.longWire 0), if x0 = xl then
          t322Src T x0 c0 d0 *
          (if h0 : (0 : Fin 2) ∈ U then t322C T c0 (cast (by simp [srcShortLeg, h0]) bc)
           else if c0 = cast (by simp [srcShortLeg, h0]) bc then 1 else 0) *
          (if h1 : (1 : Fin 2) ∈ U then t322D T d0 (cast (by simp [srcShortLeg, h1]) bd)
           else if d0 = cast (by simp [srcShortLeg, h1]) bd then 1 else 0) else 0 :=
      Finset.sum_congr rfl fun x0 _ => by split_ifs <;> ring
    exact hite.trans (by simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte])
  · rfl
  · change (∑ li : Dom (.longWire 0) × Dom (.longWire 1),
      ∑ c0 : Dom (.shortIn 0), ∑ d0 : Dom (.shortIn 1),
        t322Src T li.1 c0 d0 * (t322A T li.1 li.2 * t322B T li.2 xl) *
        (if h0 : (0 : Fin 2) ∈ U then t322C T c0 (cast (by simp [srcShortLeg, h0]) bc)
         else if c0 = cast (by simp [srcShortLeg, h0]) bc then 1 else 0) *
        (if h1 : (1 : Fin 2) ∈ U then t322D T d0 (cast (by simp [srcShortLeg, h1]) bd)
         else if d0 = cast (by simp [srcShortLeg, h1]) bd then 1 else 0)) =
      ∑ x0 : Dom (.longWire 0), ∑ c0 : Dom (.shortIn 0), ∑ d0 : Dom (.shortIn 1),
        t322Src T x0 c0 d0 * (∑ x1 : Dom (.longWire 1), t322A T x0 x1 * t322B T x1 xl) *
        (if h0 : (0 : Fin 2) ∈ U then t322C T c0 (cast (by simp [srcShortLeg, h0]) bc)
         else if c0 = cast (by simp [srcShortLeg, h0]) bc then 1 else 0) *
        (if h1 : (1 : Fin 2) ∈ U then t322D T d0 (cast (by simp [srcShortLeg, h1]) bd)
         else if d0 = cast (by simp [srcShortLeg, h1]) bd then 1 else 0)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x0 _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c0 _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d0 _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  · omega

private lemma evalSubTNK_srcPrefixScope_aux {K : Type} [Field K]
    {Dom : OneLongLeg 2 2 → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
    (l : Fin 3) (U : Finset (Fin 2))
    (b : LegAssign Dom ({.longWire l, srcShortLeg U 0, srcShortLeg U 1} : Finset (OneLongLeg 2 2))) :
    evalSubTNK (oneLongThetaInc 2 2) T (srcPrefixScope l U)
        {.longWire l, srcShortLeg U 0, srcShortLeg U 1} b =
      srcPrefixVal T l U
        (b ⟨.longWire l, by simp⟩)
        (b ⟨srcShortLeg U 0, by simp⟩)
        (b ⟨srcShortLeg U 1, by simp⟩) := by
  let O : Finset (OneLongLeg 2 2) := {.longWire l, srcShortLeg U 0, srcShortLeg U 1}
  let I := (srcPrefixScope l U).biUnion (oneLongThetaInc 2 2) \ O
  have hIntSpec : ∀ leg : OneLongLeg 2 2, leg ∈ I ↔
      (1 ≤ l.val ∧ leg = .longWire 0) ∨ (l.val = 2 ∧ leg = .longWire 1) ∨
      ((0 : Fin 2) ∈ U ∧ leg = .shortIn 0) ∨ ((1 : Fin 2) ∈ U ∧ leg = .shortIn 1) :=
    srcPrefixScope_int_mem_aux l U
  let CInt : Type := if (0 : Fin 2) ∈ U then Dom (.shortIn 0) else PUnit
  let DInt : Type := if (1 : Fin 2) ∈ U then Dom (.shortIn 1) else PUnit
  have : Fintype CInt := by dsimp only [CInt]; split_ifs <;> infer_instance
  have : Fintype DInt := by dsimp only [DInt]; split_ifs <;> infer_instance
  let xl : Dom (.longWire l) := b ⟨.longWire l, by simp⟩
  let bc : Dom (srcShortLeg U 0) := b ⟨srcShortLeg U 0, by simp⟩
  let bd : Dom (srcShortLeg U 1) := b ⟨srcShortLeg U 1, by simp⟩
  let toW : srcLongInt Dom l × CInt × DInt → LegAssign Dom I := fun ⟨li, ci, di⟩ ⟨leg, hleg⟩ =>
    match leg, hleg with
    | .longWire ⟨0, _⟩, hleg =>
      (match (motive := ∀ l' : Fin 3, srcLongInt Dom l' →
          OneLongLeg.longWire 0 ∈ ((srcPrefixScope l' U).biUnion (oneLongThetaInc 2 2)) \
            ({OneLongLeg.longWire l', srcShortLeg U 0, srcShortLeg U 1} : Finset (OneLongLeg 2 2)) →
          Dom (.longWire 0)) l, li with
      | ⟨0, hlt⟩, _ => fun h => False.elim (by have := (srcPrefixScope_int_mem_aux ⟨0, hlt⟩ U _).mp h; simp at this)
      | ⟨1, _⟩, x0 => fun _ => x0
      | ⟨2, _⟩, (x0, _) => fun _ => x0) hleg
    | .longWire ⟨1, _⟩, hleg =>
      (match (motive := ∀ l' : Fin 3, srcLongInt Dom l' →
          OneLongLeg.longWire 1 ∈ ((srcPrefixScope l' U).biUnion (oneLongThetaInc 2 2)) \
            ({OneLongLeg.longWire l', srcShortLeg U 0, srcShortLeg U 1} : Finset (OneLongLeg 2 2)) →
          Dom (.longWire 1)) l, li with
      | ⟨0, hlt⟩, _ => fun h => False.elim (by have := (srcPrefixScope_int_mem_aux ⟨0, hlt⟩ U _).mp h; simp at this)
      | ⟨1, hlt⟩, _ => fun h => False.elim (by have := (srcPrefixScope_int_mem_aux ⟨1, hlt⟩ U _).mp h; simp at this)
      | ⟨2, _⟩, (_, x1) => fun _ => x1) hleg
    | .longWire ⟨2, _⟩, hleg => False.elim (by have := (hIntSpec _).mp hleg; simp at this)
    | .shortIn ⟨0, _⟩, hleg =>
      if h0 : (0 : Fin 2) ∈ U then cast (by simp [CInt, h0]) ci
      else False.elim (by have := (hIntSpec _).mp hleg; simp [h0] at this)
    | .shortIn ⟨1, _⟩, hleg =>
      if h1 : (1 : Fin 2) ∈ U then cast (by simp [DInt, h1]) di
      else False.elim (by have := (hIntSpec _).mp hleg; simp [h1] at this)
    | .shortOut _, hleg => False.elim (by have := (hIntSpec _).mp hleg; simp at this)
  let fromW : LegAssign Dom I → srcLongInt Dom l × CInt × DInt := fun w =>
    ((match (motive := ∀ l' : Fin 3,
        LegAssign Dom (((srcPrefixScope l' U).biUnion (oneLongThetaInc 2 2)) \
          ({OneLongLeg.longWire l', srcShortLeg U 0, srcShortLeg U 1} : Finset (OneLongLeg 2 2))) →
        srcLongInt Dom l') l with
      | ⟨0, _⟩ => fun _ => PUnit.unit
      | ⟨1, hlt⟩ => fun w' => w' ⟨.longWire 0, (srcPrefixScope_int_mem_aux ⟨1, hlt⟩ U _).mpr (Or.inl ⟨Nat.le_refl 1, rfl⟩)⟩
      | ⟨2, hlt⟩ => fun w' =>
          (w' ⟨.longWire 0, (srcPrefixScope_int_mem_aux ⟨2, hlt⟩ U _).mpr (Or.inl ⟨Nat.le_succ 1, rfl⟩)⟩,
           w' ⟨.longWire 1, (srcPrefixScope_int_mem_aux ⟨2, hlt⟩ U _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)) w,
     if h0 : (0 : Fin 2) ∈ U then cast (by simp [CInt, h0]) (w ⟨.shortIn 0, (hIntSpec _).mpr (Or.inr (Or.inr (Or.inl ⟨h0, rfl⟩)))⟩)
     else cast (by simp [CInt, h0]) PUnit.unit,
     if h1 : (1 : Fin 2) ∈ U then cast (by simp [DInt, h1]) (w ⟨.shortIn 1, (hIntSpec _).mpr (Or.inr (Or.inr (Or.inr ⟨h1, rfl⟩)))⟩)
     else cast (by simp [DInt, h1]) PUnit.unit)
  let eW : (srcLongInt Dom l × CInt × DInt) ≃ LegAssign Dom I :=
    { toFun := toW
      invFun := fromW
      left_inv := fun ⟨li, ci, di⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · fin_cases l <;> rfl
        · by_cases h0 : (0 : Fin 2) ∈ U
          · simp only [fromW, toW, h0, ↓reduceDIte, cast_cast, cast_eq]
          · simp only [fromW, h0, ↓reduceDIte]
            exact @Subsingleton.elim CInt
              (by dsimp only [CInt]; simp only [h0, ↓reduceIte]; infer_instance) _ _
        · by_cases h1 : (1 : Fin 2) ∈ U
          · simp only [fromW, toW, h1, ↓reduceDIte, cast_cast, cast_eq]
          · simp only [fromW, h1, ↓reduceDIte]
            exact @Subsingleton.elim DInt
              (by dsimp only [DInt]; simp only [h1, ↓reduceIte]; infer_instance) _ _
      right_inv := fun w => by
        funext ⟨leg, hleg⟩; rcases leg with ⟨k, hk⟩ | ⟨a, ha⟩ | a
        · interval_cases k
          · fin_cases l
            · exfalso; have := (hIntSpec _).mp hleg; simp at this
            · rfl
            · rfl
          · fin_cases l
            · exfalso; have := (hIntSpec _).mp hleg; simp at this
            · exfalso; have := (hIntSpec _).mp hleg; simp at this
            · rfl
          · exfalso; have := (hIntSpec _).mp hleg; simp at this
        · interval_cases a
          · by_cases h0 : (0 : Fin 2) ∈ U
            · simp only [toW, fromW, h0, ↓reduceDIte, cast_cast, cast_eq]; rfl
            · exfalso; have := (hIntSpec _).mp hleg; simp [h0] at this
          · by_cases h1 : (1 : Fin 2) ∈ U
            · simp only [toW, fromW, h1, ↓reduceDIte, cast_cast, cast_eq]; rfl
            · exfalso; have := (hIntSpec _).mp hleg; simp [h1] at this
        · exfalso; have := (hIntSpec _).mp hleg; simp at this }
  unfold evalSubTNK
  rw [← Equiv.sum_comp eW]
  simp only [Fintype.sum_prod_type]
  have hProdVal : ∀ (li : srcLongInt Dom l) (ci : CInt) (di : DInt),
      (∏ e : ↥(srcPrefixScope l U),
        T e.1 (fun leg => if h : leg.1 ∈ O then b ⟨leg.1, h⟩
          else toW (li, ci, di) ⟨leg.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, leg.2⟩, h⟩⟩)) =
      t322Src T (srcLongX0 l li xl)
        (if h0 : (0 : Fin 2) ∈ U then cast (by simp [CInt, h0]) ci else cast (by simp [srcShortLeg, h0]) bc)
        (if h1 : (1 : Fin 2) ∈ U then cast (by simp [DInt, h1]) di else cast (by simp [srcShortLeg, h1]) bd) *
      srcLongFactor T l li xl *
      (if h0 : (0 : Fin 2) ∈ U then t322C T (cast (by simp [CInt, h0]) ci) (cast (by simp [srcShortLeg, h0]) bc) else 1) *
      (if h1 : (1 : Fin 2) ∈ U then t322D T (cast (by simp [DInt, h1]) di) (cast (by simp [srcShortLeg, h1]) bd) else 1) := by
    intro li ci di
    let x0 : Dom (.longWire 0) := srcLongX0 l li xl
    let c0 : Dom (.shortIn 0) := if h0 : (0 : Fin 2) ∈ U then cast (by simp [CInt, h0]) ci
      else cast (by simp [srcShortLeg, h0]) bc
    let d0 : Dom (.shortIn 1) := if h1 : (1 : Fin 2) ∈ U then cast (by simp [DInt, h1]) di
      else cast (by simp [srcShortLeg, h1]) bd
    let g : OneLongSite 2 2 → K
      | .src => t322Src T x0 c0 d0
      | .snk => 1
      | .long j => srcLongSiteVal T l li xl j
      | .short ⟨0, _⟩ => if h0 : (0 : Fin 2) ∈ U then t322C T c0 (cast (by simp [srcShortLeg, h0]) bc) else 1
      | .short ⟨1, _⟩ => if h1 : (1 : Fin 2) ∈ U then t322D T d0 (cast (by simp [srcShortLeg, h1]) bd) else 1
    rw [prod_coe_sort_eq (srcPrefixScope l U) _ g (fun e he => by
      cases e with
      | src =>
        dsimp only [g]; unfold t322Src; congr 1; funext ⟨leg, hleg⟩
        rcases leg with ⟨k, hk⟩ | ⟨a, ha⟩ | _
        · interval_cases k
          · fin_cases l
            · have hIn : OneLongLeg.longWire ⟨0, hk⟩ ∈ O := (mem_srcBnd_l0 0 U).mpr rfl
              simp only [hIn, ↓reduceDIte]; rfl
            · have hOut : OneLongLeg.longWire ⟨0, hk⟩ ∉ O := fun h => by
                have := (mem_srcBnd_l0 1 U).mp h; cases this
              simp only [hOut, ↓reduceDIte]; rfl
            · have hOut : OneLongLeg.longWire ⟨0, hk⟩ ∉ O := fun h => by
                have := (mem_srcBnd_l0 2 U).mp h; cases this
              simp only [hOut, ↓reduceDIte]; rfl
          · exact False.elim ((by decide : OneLongLeg.longWire 1 ∉ oneLongThetaInc 2 2 .src) hleg)
          · exact False.elim ((by decide : OneLongLeg.longWire 2 ∉ oneLongThetaInc 2 2 .src) hleg)
        · interval_cases a
          · by_cases h0 : (0 : Fin 2) ∈ U
            · have hOut : OneLongLeg.shortIn ⟨0, ha⟩ ∉ O := fun h => ((mem_srcBnd_s0in l U).mp h) h0
              simp only [hOut, ↓reduceDIte]; dsimp only [toW, c0, legSrc]; simp only [h0, ↓reduceDIte]
            · have hIn : OneLongLeg.shortIn ⟨0, ha⟩ ∈ O := (mem_srcBnd_s0in l U).mpr h0
              simp only [hIn, ↓reduceDIte]; dsimp only [c0, bc, legSrc]; simp only [h0, ↓reduceDIte]
              exact (cast_legAssign b _ hIn (by simp [srcShortLeg, h0])).symm
          · by_cases h1 : (1 : Fin 2) ∈ U
            · have hOut : OneLongLeg.shortIn ⟨1, ha⟩ ∉ O := fun h => ((mem_srcBnd_s1in l U).mp h) h1
              simp only [hOut, ↓reduceDIte]; dsimp only [toW, d0, legSrc]; simp only [h1, ↓reduceDIte]
            · have hIn : OneLongLeg.shortIn ⟨1, ha⟩ ∈ O := (mem_srcBnd_s1in l U).mpr h1
              simp only [hIn, ↓reduceDIte]; dsimp only [d0, bd, legSrc]; simp only [h1, ↓reduceDIte]
              exact (cast_legAssign b _ hIn (by simp [srcShortLeg, h1])).symm
        · exact False.elim (by simp [oneLongThetaInc] at hleg)
      | snk =>
        rw [mem_srcPrefixScope] at he; simp at he
      | long j =>
        rcases j with ⟨jv, hjv⟩; interval_cases jv
        · fin_cases l
          · rw [mem_srcPrefixScope] at he; simp at he
          · dsimp only [g, srcLongSiteVal]; unfold t322A; congr 1; funext ⟨leg, hleg⟩
            rcases leg with ⟨k, hk⟩ | _ | _
            · interval_cases k
              · have hOut : OneLongLeg.longWire ⟨0, hk⟩ ∉ O := fun h => by
                  have := (mem_srcBnd_l0 1 U).mp h; cases this
                simp only [hOut, ↓reduceDIte]; rfl
              · have hIn : OneLongLeg.longWire ⟨1, hk⟩ ∈ O := (mem_srcBnd_l1 1 U).mpr rfl
                simp only [hIn, ↓reduceDIte]; rfl
              · exact False.elim ((by decide : OneLongLeg.longWire 2 ∉ oneLongThetaInc 2 2 (.long 0)) hleg)
            · exact False.elim (by simp [oneLongThetaInc] at hleg)
            · exact False.elim (by simp [oneLongThetaInc] at hleg)
          · dsimp only [g, srcLongSiteVal]; unfold t322A; congr 1; funext ⟨leg, hleg⟩
            rcases leg with ⟨k, hk⟩ | _ | _
            · interval_cases k
              · have hOut : OneLongLeg.longWire ⟨0, hk⟩ ∉ O := fun h => by
                  have := (mem_srcBnd_l0 2 U).mp h; cases this
                simp only [hOut, ↓reduceDIte]; rfl
              · have hOut : OneLongLeg.longWire ⟨1, hk⟩ ∉ O := fun h => by
                  have := (mem_srcBnd_l1 2 U).mp h; cases this
                simp only [hOut, ↓reduceDIte]; rfl
              · exact False.elim ((by decide : OneLongLeg.longWire 2 ∉ oneLongThetaInc 2 2 (.long 0)) hleg)
            · exact False.elim (by simp [oneLongThetaInc] at hleg)
            · exact False.elim (by simp [oneLongThetaInc] at hleg)
        · fin_cases l
          · rw [mem_srcPrefixScope] at he; simp at he
          · rw [mem_srcPrefixScope] at he; simp at he
          · dsimp only [g, srcLongSiteVal]; unfold t322B; congr 1; funext ⟨leg, hleg⟩
            rcases leg with ⟨k, hk⟩ | _ | _
            · interval_cases k
              · exact False.elim ((by decide : OneLongLeg.longWire 0 ∉ oneLongThetaInc 2 2 (.long 1)) hleg)
              · have hOut : OneLongLeg.longWire ⟨1, hk⟩ ∉ O := fun h => by
                  have := (mem_srcBnd_l1 2 U).mp h; cases this
                simp only [hOut, ↓reduceDIte]; rfl
              · have hIn : OneLongLeg.longWire ⟨2, hk⟩ ∈ O := (mem_srcBnd_l2 2 U).mpr rfl
                simp only [hIn, ↓reduceDIte]; rfl
            · exact False.elim (by simp [oneLongThetaInc] at hleg)
            · exact False.elim (by simp [oneLongThetaInc] at hleg)
      | short a =>
        rcases a with ⟨av, hav⟩; interval_cases av
        · have h0 : (0 : Fin 2) ∈ U := by rw [mem_srcPrefixScope] at he; simpa using he
          dsimp only [g]; simp only [h0, ↓reduceDIte]; unfold t322C; congr 1; funext ⟨leg, hleg⟩
          rcases leg with _ | ⟨a', ha'⟩ | ⟨a', ha'⟩
          · exact False.elim (by simp [oneLongThetaInc] at hleg)
          · interval_cases a'
            · have hOut : OneLongLeg.shortIn ⟨0, ha'⟩ ∉ O := fun h => ((mem_srcBnd_s0in l U).mp h) h0
              simp only [hOut, ↓reduceDIte]; dsimp only [toW, c0, legC]; simp only [h0, ↓reduceDIte]
            · exact False.elim ((by decide : OneLongLeg.shortIn 1 ∉ oneLongThetaInc 2 2 (.short 0)) hleg)
          · interval_cases a'
            · have hIn : OneLongLeg.shortOut ⟨0, ha'⟩ ∈ O := (mem_srcBnd_s0out l U).mpr h0
              simp only [hIn, ↓reduceDIte]; dsimp only [bc, legC]
              exact (cast_legAssign b _ hIn (by simp [srcShortLeg, h0])).symm
            · exact False.elim ((by decide : OneLongLeg.shortOut 1 ∉ oneLongThetaInc 2 2 (.short 0)) hleg)
        · have h1 : (1 : Fin 2) ∈ U := by rw [mem_srcPrefixScope] at he; simpa using he
          dsimp only [g]; simp only [h1, ↓reduceDIte]; unfold t322D; congr 1; funext ⟨leg, hleg⟩
          rcases leg with _ | ⟨a', ha'⟩ | ⟨a', ha'⟩
          · exact False.elim (by simp [oneLongThetaInc] at hleg)
          · interval_cases a'
            · exact False.elim ((by decide : OneLongLeg.shortIn 0 ∉ oneLongThetaInc 2 2 (.short 1)) hleg)
            · have hOut : OneLongLeg.shortIn ⟨1, ha'⟩ ∉ O := fun h => ((mem_srcBnd_s1in l U).mp h) h1
              simp only [hOut, ↓reduceDIte]; dsimp only [toW, d0, legD]; simp only [h1, ↓reduceDIte]
          · interval_cases a'
            · exact False.elim ((by decide : OneLongLeg.shortOut 0 ∉ oneLongThetaInc 2 2 (.short 1)) hleg)
            · have hIn : OneLongLeg.shortOut ⟨1, ha'⟩ ∈ O := (mem_srcBnd_s1out l U).mpr h1
              simp only [hIn, ↓reduceDIte]; dsimp only [bd, legD]
              exact (cast_legAssign b _ hIn (by simp [srcShortLeg, h1])).symm),
      prod_srcPrefixScope l U g]
    have hLongG : srcLongProd g l = srcLongFactor T l li xl := by
      fin_cases l <;> rfl
    have hShort0G : (if (0 : Fin 2) ∈ U then g (.short 0) else 1) =
        (if h0 : (0 : Fin 2) ∈ U then t322C T (cast (by simp [CInt, h0]) ci) (cast (by simp [srcShortLeg, h0]) bc) else 1) := by
      by_cases h0 : (0 : Fin 2) ∈ U <;> simp [g, c0, h0]
    have hShort1G : (if (1 : Fin 2) ∈ U then g (.short 1) else 1) =
        (if h1 : (1 : Fin 2) ∈ U then t322D T (cast (by simp [DInt, h1]) di) (cast (by simp [srcShortLeg, h1]) bd) else 1) := by
      by_cases h1 : (1 : Fin 2) ∈ U <;> simp [g, d0, h1]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg (g .src * ·) hLongG) hShort0G) hShort1G
  have hCollapseD : ∀ (f : Dom (.shortIn 1) → K),
      (∑ di : DInt,
        f (if h1 : (1 : Fin 2) ∈ U then cast (by simp [DInt, h1]) di else cast (by simp [srcShortLeg, h1]) bd) *
        (if h1 : (1 : Fin 2) ∈ U then t322D T (cast (by simp [DInt, h1]) di) (cast (by simp [srcShortLeg, h1]) bd) else 1)) =
      ∑ d0 : Dom (.shortIn 1), f d0 *
        (if h1 : (1 : Fin 2) ∈ U then t322D T d0 (cast (by simp [srcShortLeg, h1]) bd)
         else if d0 = cast (by simp [srcShortLeg, h1]) bd then 1 else 0) := by
    intro f; by_cases h1 : (1 : Fin 2) ∈ U
    · simp only [h1, ↓reduceDIte]
      let eD : Dom (.shortIn 1) ≃ DInt := Equiv.cast (by simp [DInt, h1])
      rw [← Equiv.sum_comp eD]; refine Finset.sum_congr rfl fun d0 _ => ?_
      have hCast : cast (by simp [DInt, h1]) (eD d0) = d0 := by
        dsimp only [eD]; simp only [Equiv.cast_apply, cast_cast, cast_eq]
      rw [hCast]
    · simp only [h1, ↓reduceDIte, mul_one, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      let eD : PUnit ≃ DInt := Equiv.cast (by simp [DInt, h1])
      rw [← Equiv.sum_comp eD, Finset.sum_const, Finset.card_univ, Fintype.card_punit, one_smul]
  have hCollapseC : ∀ (f : Dom (.shortIn 0) → K),
      (∑ ci : CInt,
        f (if h0 : (0 : Fin 2) ∈ U then cast (by simp [CInt, h0]) ci else cast (by simp [srcShortLeg, h0]) bc) *
        (if h0 : (0 : Fin 2) ∈ U then t322C T (cast (by simp [CInt, h0]) ci) (cast (by simp [srcShortLeg, h0]) bc) else 1)) =
      ∑ c0 : Dom (.shortIn 0), f c0 *
        (if h0 : (0 : Fin 2) ∈ U then t322C T c0 (cast (by simp [srcShortLeg, h0]) bc)
         else if c0 = cast (by simp [srcShortLeg, h0]) bc then 1 else 0) := by
    intro f; by_cases h0 : (0 : Fin 2) ∈ U
    · simp only [h0, ↓reduceDIte]
      let eC : Dom (.shortIn 0) ≃ CInt := Equiv.cast (by simp [CInt, h0])
      rw [← Equiv.sum_comp eC]; refine Finset.sum_congr rfl fun c0 _ => ?_
      have hCast : cast (by simp [CInt, h0]) (eC c0) = c0 := by
        dsimp only [eC]; simp only [Equiv.cast_apply, cast_cast, cast_eq]
      rw [hCast]
    · simp only [h0, ↓reduceDIte, mul_one, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      let eC : PUnit ≃ CInt := Equiv.cast (by simp [CInt, h0])
      rw [← Equiv.sum_comp eC, Finset.sum_const, Finset.card_univ, Fintype.card_punit, one_smul]
  have hInner : ∀ (li : srcLongInt Dom l),
      (∑ ci : CInt, ∑ di : DInt,
        t322Src T (srcLongX0 l li xl)
          (if h0 : (0 : Fin 2) ∈ U then cast (by simp [CInt, h0]) ci else cast (by simp [srcShortLeg, h0]) bc)
          (if h1 : (1 : Fin 2) ∈ U then cast (by simp [DInt, h1]) di else cast (by simp [srcShortLeg, h1]) bd) *
        srcLongFactor T l li xl *
        (if h0 : (0 : Fin 2) ∈ U then t322C T (cast (by simp [CInt, h0]) ci) (cast (by simp [srcShortLeg, h0]) bc) else 1) *
        (if h1 : (1 : Fin 2) ∈ U then t322D T (cast (by simp [DInt, h1]) di) (cast (by simp [srcShortLeg, h1]) bd) else 1)) =
      ∑ c0 : Dom (.shortIn 0), ∑ d0 : Dom (.shortIn 1),
        t322Src T (srcLongX0 l li xl) c0 d0 *
        srcLongFactor T l li xl *
        (if h0 : (0 : Fin 2) ∈ U then t322C T c0 (cast (by simp [srcShortLeg, h0]) bc)
         else if c0 = cast (by simp [srcShortLeg, h0]) bc then 1 else 0) *
        (if h1 : (1 : Fin 2) ∈ U then t322D T d0 (cast (by simp [srcShortLeg, h1]) bd)
         else if d0 = cast (by simp [srcShortLeg, h1]) bd then 1 else 0) := by
    intro li
    calc _
      _ = ∑ ci : CInt, (∑ d0 : Dom (.shortIn 1),
            (t322Src T (srcLongX0 l li xl)
              (if h0 : (0 : Fin 2) ∈ U then cast (by simp [CInt, h0]) ci else cast (by simp [srcShortLeg, h0]) bc)
              d0 * srcLongFactor T l li xl *
              (if h0 : (0 : Fin 2) ∈ U then t322C T (cast (by simp [CInt, h0]) ci) (cast (by simp [srcShortLeg, h0]) bc) else 1)) *
            (if h1 : (1 : Fin 2) ∈ U then t322D T d0 (cast (by simp [srcShortLeg, h1]) bd)
             else if d0 = cast (by simp [srcShortLeg, h1]) bd then 1 else 0)) :=
          Finset.sum_congr rfl fun ci _ =>
            hCollapseD (fun d0 =>
              t322Src T (srcLongX0 l li xl)
                (if h0 : (0 : Fin 2) ∈ U then cast (by simp [CInt, h0]) ci else cast (by simp [srcShortLeg, h0]) bc)
                d0 * srcLongFactor T l li xl *
              (if h0 : (0 : Fin 2) ∈ U then t322C T (cast (by simp [CInt, h0]) ci) (cast (by simp [srcShortLeg, h0]) bc) else 1))
      _ = ∑ d0 : Dom (.shortIn 1), ∑ ci : CInt,
            (t322Src T (srcLongX0 l li xl)
              (if h0 : (0 : Fin 2) ∈ U then cast (by simp [CInt, h0]) ci else cast (by simp [srcShortLeg, h0]) bc)
              d0 * srcLongFactor T l li xl *
              (if h1 : (1 : Fin 2) ∈ U then t322D T d0 (cast (by simp [srcShortLeg, h1]) bd)
               else if d0 = cast (by simp [srcShortLeg, h1]) bd then 1 else 0)) *
            (if h0 : (0 : Fin 2) ∈ U then t322C T (cast (by simp [CInt, h0]) ci) (cast (by simp [srcShortLeg, h0]) bc) else 1) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ d0 : Dom (.shortIn 1), ∑ c0 : Dom (.shortIn 0),
            (t322Src T (srcLongX0 l li xl) c0 d0 * srcLongFactor T l li xl *
              (if h1 : (1 : Fin 2) ∈ U then t322D T d0 (cast (by simp [srcShortLeg, h1]) bd)
               else if d0 = cast (by simp [srcShortLeg, h1]) bd then 1 else 0)) *
            (if h0 : (0 : Fin 2) ∈ U then t322C T c0 (cast (by simp [srcShortLeg, h0]) bc)
             else if c0 = cast (by simp [srcShortLeg, h0]) bc then 1 else 0) :=
          Finset.sum_congr rfl fun d0 _ =>
            hCollapseC (fun c0 =>
              t322Src T (srcLongX0 l li xl) c0 d0 * srcLongFactor T l li xl *
              (if h1 : (1 : Fin 2) ∈ U then t322D T d0 (cast (by simp [srcShortLeg, h1]) bd)
               else if d0 = cast (by simp [srcShortLeg, h1]) bd then 1 else 0))
      _ = _ := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  exact (Finset.sum_congr rfl fun li _ =>
    (Finset.sum_congr rfl fun ci _ => Finset.sum_congr rfl fun di _ => hProdVal li ci di).trans (hInner li)).trans
    (srcPrefix_collapse_long T l U xl bc bd)

/-- General evaluation of `srcPrefixScope l U` into `srcPrefixVal`. -/
lemma evalSubTNK_srcPrefixScope {K : Type} [Field K]
    {Dom : OneLongLeg 2 2 → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
    (l : Fin 3) (U : Finset (Fin 2))
    (b : LegAssign Dom (boundaryLegs (oneLongThetaInc 2 2) (srcPrefixScope l U))) :
    evalSubTNK (oneLongThetaInc 2 2) T (srcPrefixScope l U)
        (boundaryLegs (oneLongThetaInc 2 2) (srcPrefixScope l U)) b =
      srcPrefixVal T l U
        (b ⟨.longWire l, by rw [boundaryLegs_srcPrefixScope]; simp⟩)
        (b ⟨srcShortLeg U 0, by rw [boundaryLegs_srcPrefixScope]; simp⟩)
        (b ⟨srcShortLeg U 1, by rw [boundaryLegs_srcPrefixScope]; simp⟩) := by
  have hGen : ∀ (O : Finset (OneLongLeg 2 2))
      (hO : O = {.longWire l, srcShortLeg U 0, srcShortLeg U 1})
      (b' : LegAssign Dom O),
      evalSubTNK (oneLongThetaInc 2 2) T (srcPrefixScope l U) O b' =
        srcPrefixVal T l U
          (b' ⟨.longWire l, by rw [hO]; simp⟩)
          (b' ⟨srcShortLeg U 0, by rw [hO]; simp⟩)
          (b' ⟨srcShortLeg U 1, by rw [hO]; simp⟩) := by
    intro O hO b'; subst hO
    exact evalSubTNK_srcPrefixScope_aux T l U b'
  exact hGen _ (boundaryLegs_srcPrefixScope l U) b

/-- Source-sink reversal hypergraph automorphism of `oneLongThetaInc 2 2`. -/
def revSite : OneLongSite 2 2 ≃ OneLongSite 2 2 where
  toFun
    | .src => .snk
    | .snk => .src
    | .long ⟨0, _⟩ => .long 1
    | .long ⟨1, _⟩ => .long 0
    | .short a => .short a
  invFun
    | .src => .snk
    | .snk => .src
    | .long ⟨0, _⟩ => .long 1
    | .long ⟨1, _⟩ => .long 0
    | .short a => .short a
  left_inv e := by cases e with | src => rfl | snk => rfl | long j => fin_cases j <;> rfl | short _ => rfl
  right_inv e := by cases e with | src => rfl | snk => rfl | long j => fin_cases j <;> rfl | short _ => rfl

def revLeg : OneLongLeg 2 2 ≃ OneLongLeg 2 2 where
  toFun
    | .longWire ⟨0, _⟩ => .longWire 2
    | .longWire ⟨1, _⟩ => .longWire 1
    | .longWire ⟨2, _⟩ => .longWire 0
    | .shortIn a => .shortOut a
    | .shortOut a => .shortIn a
  invFun
    | .longWire ⟨0, _⟩ => .longWire 2
    | .longWire ⟨1, _⟩ => .longWire 1
    | .longWire ⟨2, _⟩ => .longWire 0
    | .shortIn a => .shortOut a
    | .shortOut a => .shortIn a
  left_inv l := by cases l with | longWire k => fin_cases k <;> rfl | shortIn _ => rfl | shortOut _ => rfl
  right_inv l := by cases l with | longWire k => fin_cases k <;> rfl | shortIn _ => rfl | shortOut _ => rfl

lemma rev_inc (e : OneLongSite 2 2) :
    (oneLongThetaInc 2 2 e).map revLeg.toEmbedding = oneLongThetaInc 2 2 (revSite e) := by
  cases e with
  | src => decide
  | snk => decide
  | long j => fin_cases j <;> decide
  | short a => fin_cases a <;> decide

private lemma revSite_symm_src : revSite.symm .src = .snk := rfl
private lemma revSite_symm_snk : revSite.symm .snk = .src := rfl
private lemma revSite_symm_long0 : revSite.symm (.long 0) = .long 1 := rfl
private lemma revSite_symm_long1 : revSite.symm (.long 1) = .long 0 := rfl
private lemma revSite_symm_short (a : Fin 2) : revSite.symm (.short a) = .short a := rfl

private lemma map_revSite_srcPrefixScope (l : Fin 3) (U : Finset (Fin 2)) :
    (srcPrefixScope ⟨2 - l.val, by omega⟩ U).map revSite.toEmbedding = snkSuffixScope l U := by
  ext e
  have hMap : e ∈ (srcPrefixScope ⟨2 - l.val, by omega⟩ U).map revSite.toEmbedding ↔
      revSite.symm e ∈ srcPrefixScope ⟨2 - l.val, by omega⟩ U := by
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨a, ha, h⟩ => by subst h; simpa using ha,
      fun h => ⟨revSite.symm e, h, revSite.apply_symm_apply e⟩⟩
  rw [hMap, mem_srcPrefixScope, mem_snkSuffixScope]
  fin_cases l <;> cases e with
  | src => simp [revSite_symm_src]
  | snk => simp [revSite_symm_snk]
  | long j =>
    fin_cases j
    · simp [revSite_symm_long0]
    · simp [revSite_symm_long1]
  | short a => simp [revSite_symm_short]

private lemma revLeg_longWire_rev (l : Fin 3) :
    revLeg (.longWire ⟨2 - l.val, by omega⟩) = .longWire l := by
  fin_cases l <;> rfl

private lemma map_revLeg_srcBnd (l : Fin 3) (U : Finset (Fin 2)) :
    ({.longWire ⟨2 - l.val, by omega⟩, srcShortLeg U 0, srcShortLeg U 1} : Finset (OneLongLeg 2 2)).map
        revLeg.toEmbedding =
      {.longWire l, snkShortLeg U 0, snkShortLeg U 1} := by
  have hRev0 : revLeg (srcShortLeg U 0) = snkShortLeg U 0 := by
    by_cases h0 : (0 : Fin 2) ∈ U <;> simp only [srcShortLeg, snkShortLeg, h0, ↓reduceIte] <;> rfl
  have hRev1 : revLeg (srcShortLeg U 1) = snkShortLeg U 1 := by
    by_cases h1 : (1 : Fin 2) ∈ U <;> simp only [srcShortLeg, snkShortLeg, h1, ↓reduceIte] <;> rfl
  simp only [Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply,
    revLeg_longWire_rev, hRev0, hRev1]

private lemma evalSubTNK_congr_T {K : Type} [Field K]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Dom : L → Type} [∀ l, Fintype (Dom l)]
    {T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e)} (hT : T₁ = T₂)
    (A : Finset E) (O : Finset L) (b : LegAssign Dom O) :
    evalSubTNK inc T₁ A O b = evalSubTNK inc T₂ A O b := by
  subst hT; rfl

private lemma snkSuffix_val_eq {K : Type} [Field K]
    {Dom : OneLongLeg 2 2 → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
    (T' : ∀ e : OneLongSite 2 2, HNTensorK K (fun leg => Dom (revLeg leg)) (oneLongThetaInc 2 2 e))
    (hSrc' : ∀ x0 c0 d0, t322Src T' x0 c0 d0 = t322Snk T x0 c0 d0)
    (hA' : ∀ x0 x1, t322A T' x0 x1 = t322B T x1 x0)
    (hB' : ∀ x1 x2, t322B T' x1 x2 = t322A T x2 x1)
    (hC' : ∀ c0 c1, t322C T' c0 c1 = t322C T c1 c0)
    (hD' : ∀ d0 d1, t322D T' d0 d1 = t322D T d1 d0)
    (l : Fin 3) (U : Finset (Fin 2))
    (xl' : Dom (revLeg (.longWire ⟨2 - l.val, by omega⟩)))
    (xl : Dom (.longWire l))
    (hxl : cast (congrArg Dom (revLeg_longWire_rev l)) xl' = xl)
    (bc' : Dom (revLeg (srcShortLeg U 0))) (bc : Dom (snkShortLeg U 0))
    (hShort0 : ∀ h0 : (0 : Fin 2) ∈ U,
      (cast (by simp [srcShortLeg, h0] : Dom (revLeg (srcShortLeg U 0)) = Dom (revLeg (.shortOut 0))) bc' : Dom (.shortIn 0)) =
      cast (by simp [snkShortLeg, h0] : Dom (snkShortLeg U 0) = Dom (.shortIn 0)) bc)
    (hShort0N : ∀ h0 : (0 : Fin 2) ∉ U,
      (cast (by simp [srcShortLeg, h0] : Dom (revLeg (srcShortLeg U 0)) = Dom (revLeg (.shortIn 0))) bc' : Dom (.shortOut 0)) =
      cast (by simp [snkShortLeg, h0] : Dom (snkShortLeg U 0) = Dom (.shortOut 0)) bc)
    (bd' : Dom (revLeg (srcShortLeg U 1))) (bd : Dom (snkShortLeg U 1))
    (hShort1 : ∀ h1 : (1 : Fin 2) ∈ U,
      (cast (by simp [srcShortLeg, h1] : Dom (revLeg (srcShortLeg U 1)) = Dom (revLeg (.shortOut 1))) bd' : Dom (.shortIn 1)) =
      cast (by simp [snkShortLeg, h1] : Dom (snkShortLeg U 1) = Dom (.shortIn 1)) bd)
    (hShort1N : ∀ h1 : (1 : Fin 2) ∉ U,
      (cast (by simp [srcShortLeg, h1] : Dom (revLeg (srcShortLeg U 1)) = Dom (revLeg (.shortIn 1))) bd' : Dom (.shortOut 1)) =
      cast (by simp [snkShortLeg, h1] : Dom (snkShortLeg U 1) = Dom (.shortOut 1)) bd) :
    srcPrefixVal T' ⟨2 - l.val, by omega⟩ U xl' bc' bd' = snkSuffixVal T l U xl bc bd := by
  unfold srcPrefixVal snkSuffixVal
  refine Finset.sum_congr rfl fun (x2' : Dom (revLeg (.longWire 0))) _ =>
    Finset.sum_congr rfl fun (c1 : Dom (.shortOut 0)) _ =>
    Finset.sum_congr rfl fun (d1 : Dom (.shortOut 1)) _ => ?_
  have hCF : (if h0 : (0 : Fin 2) ∈ U then t322C T' c1 (cast (by simp [srcShortLeg, h0]) bc')
      else if c1 = cast (by simp [srcShortLeg, h0]; rfl) bc' then 1 else 0) =
      (if h0 : (0 : Fin 2) ∈ U then t322C T (cast (by simp [snkShortLeg, h0]) bc) c1
       else if c1 = cast (by simp [snkShortLeg, h0]) bc then 1 else 0) := by
    by_cases h0 : (0 : Fin 2) ∈ U
    · simp only [h0, ↓reduceDIte]
      exact (hC' c1 _).trans (congrArg (fun z => t322C T z c1) (hShort0 h0))
    · simp only [h0, ↓reduceDIte]
      exact congrArg (fun z => if c1 = z then (1 : K) else 0) (hShort0N h0)
  have hDF : (if h1 : (1 : Fin 2) ∈ U then t322D T' d1 (cast (by simp [srcShortLeg, h1]) bd')
      else if d1 = cast (by simp [srcShortLeg, h1]; rfl) bd' then 1 else 0) =
      (if h1 : (1 : Fin 2) ∈ U then t322D T (cast (by simp [snkShortLeg, h1]) bd) d1
       else if d1 = cast (by simp [snkShortLeg, h1]) bd then 1 else 0) := by
    by_cases h1 : (1 : Fin 2) ∈ U
    · simp only [h1, ↓reduceDIte]
      exact (hD' d1 _).trans (congrArg (fun z => t322D T z d1) (hShort1 h1))
    · simp only [h1, ↓reduceDIte]
      exact congrArg (fun z => if d1 = z then (1 : K) else 0) (hShort1N h1)
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (hSrc' x2' c1 d1) ?_) hCF) hDF
  rcases l with ⟨_ | _ | _ | k, hk⟩
  · have hEq : (xl' : Dom (.longWire 0)) = xl := (cast_eq _ xl').symm.trans hxl
    refine Finset.sum_congr rfl fun x1 _ => ?_
    calc t322A T' x2' x1 * t322B T' x1 xl'
      _ = t322B T x1 x2' * t322A T xl' x1 := congrArg₂ (· * ·) (hA' x2' x1) (hB' x1 xl')
      _ = t322A T xl' x1 * t322B T x1 x2' := mul_comm _ _
      _ = t322A T xl x1 * t322B T x1 x2' :=
          congrArg (fun z => t322A T z x1 * t322B T x1 x2') hEq
  · have hEq : (xl' : Dom (.longWire 1)) = xl := (cast_eq _ xl').symm.trans hxl
    exact (hA' x2' xl').trans (congrArg (fun z => t322B T z x2') hEq)
  · have hEq : (xl' : Dom (.longWire 2)) = xl := (cast_eq _ xl').symm.trans hxl
    have hIff : ∀ (a b : Dom (revLeg (.longWire 0))) (c d : Dom (.longWire 2)),
        (a : Dom (.longWire 2)) = c → (b : Dom (.longWire 2)) = d →
        (if a = b then (1 : K) else 0) = (if d = c then 1 else 0) := by
      intro a b c d hac hbd
      by_cases h1 : a = b
      · by_cases h2 : d = c
        · simp only [h1, h2, ↓reduceIte]
        · exact absurd (hbd.symm.trans (h1.symm.trans hac)) h2
      · by_cases h2 : d = c
        · exact absurd (hac.trans (h2.symm.trans hbd.symm)) h1
        · simp only [h1, h2, ↓reduceIte]
    exact hIff x2' xl' x2' xl rfl hEq
  · omega

private lemma evalSubTNK_snkSuffixScope_aux {K : Type} [Field K]
    {Dom : OneLongLeg 2 2 → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
    (l : Fin 3) (U : Finset (Fin 2))
    (b : LegAssign Dom ({.longWire l, snkShortLeg U 0, snkShortLeg U 1} : Finset (OneLongLeg 2 2))) :
    evalSubTNK (oneLongThetaInc 2 2) T (snkSuffixScope l U)
        {.longWire l, snkShortLeg U 0, snkShortLeg U 1} b =
      snkSuffixVal T l U
        (b ⟨.longWire l, by simp⟩)
        (b ⟨snkShortLeg U 0, by simp⟩)
        (b ⟨snkShortLeg U 1, by simp⟩) := by
  let l' : Fin 3 := ⟨2 - l.val, by omega⟩
  have hMapScope : (srcPrefixScope l' U).map revSite.toEmbedding = snkSuffixScope l U :=
    map_revSite_srcPrefixScope l U
  have hMapBnd : ({.longWire l', srcShortLeg U 0, srcShortLeg U 1} : Finset (OneLongLeg 2 2)).map
      revLeg.toEmbedding = {.longWire l, snkShortLeg U 0, snkShortLeg U 1} :=
    map_revLeg_srcBnd l U
  let Dom' : OneLongLeg 2 2 → Type := fun leg => Dom (revLeg leg)
  let T' : ∀ e : OneLongSite 2 2, HNTensorK K Dom' (oneLongThetaInc 2 2 e) :=
    fun e x' => T (revSite e) (fun leg =>
      cast (by dsimp only [Dom']; rw [Equiv.apply_symm_apply])
        (x' ⟨revLeg.symm leg.1, by
          have hl : leg.1 ∈ (oneLongThetaInc 2 2 e).map revLeg.toEmbedding :=
            Eq.mpr (congrArg (fun S => leg.1 ∈ S) (rev_inc e)) leg.2
          rcases Finset.mem_map.mp hl with ⟨l₁, hl₁, hEq⟩
          simp only [Equiv.toEmbedding_apply] at hEq
          have : revLeg.symm leg.1 = l₁ := by rw [← hEq, Equiv.symm_apply_apply]
          rwa [this]⟩))
  let b' : LegAssign Dom' ({.longWire l', srcShortLeg U 0, srcShortLeg U 1} : Finset (OneLongLeg 2 2)) :=
    fun leg => b ⟨revLeg leg.1, by rw [← hMapBnd]; exact Finset.mem_map.mpr ⟨leg.1, leg.2, rfl⟩⟩
  have hEv := evalSubTNK_equiv revSite revLeg rev_inc T (srcPrefixScope l' U)
    ({.longWire l', srcShortLeg U 0, srcShortLeg U 1} : Finset (OneLongLeg 2 2)) b'
  have hRHS : evalSubTNK (oneLongThetaInc 2 2) T
      ((srcPrefixScope l' U).map revSite.toEmbedding)
      (({.longWire l', srcShortLeg U 0, srcShortLeg U 1} : Finset (OneLongLeg 2 2)).map revLeg.toEmbedding)
      (fun leg => cast (by dsimp only [Dom']; rw [Equiv.apply_symm_apply])
        (b' ⟨revLeg.symm leg.1, by
          rcases Finset.mem_map.mp leg.2 with ⟨l₁, hl₁, hEq⟩
          simp only [Equiv.toEmbedding_apply] at hEq
          have : revLeg.symm leg.1 = l₁ := by rw [← hEq, Equiv.symm_apply_apply]
          rwa [this]⟩)) =
      evalSubTNK (oneLongThetaInc 2 2) T (snkSuffixScope l U)
        {.longWire l, snkShortLeg U 0, snkShortLeg U 1} b := by
    have hCongr : ∀ {A₁ A₂ : Finset (OneLongSite 2 2)} {O₁ O₂ : Finset (OneLongLeg 2 2)}
        (_hA : A₁ = A₂) (_hO : O₁ = O₂) (x₁ : LegAssign Dom O₁) (x₂ : LegAssign Dom O₂),
        (∀ leg h₁ h₂, x₁ ⟨leg, h₁⟩ = x₂ ⟨leg, h₂⟩) →
        evalSubTNK (oneLongThetaInc 2 2) T A₁ O₁ x₁ = evalSubTNK (oneLongThetaInc 2 2) T A₂ O₂ x₂ := by
      intro A₁ A₂ O₁ O₂ hA hO x₁ x₂ hx; subst hA; subst hO; congr 1; funext ⟨leg, hleg⟩; exact hx leg hleg hleg
    refine hCongr hMapScope hMapBnd _ b fun leg h₁ h₂ => ?_
    dsimp only [b']
    exact cast_legAssign b _ _ (revLeg.apply_symm_apply leg)
  have hStart :
      evalSubTNK (oneLongThetaInc 2 2) T (snkSuffixScope l U)
        {.longWire l, snkShortLeg U 0, snkShortLeg U 1} b =
      evalSubTNK (oneLongThetaInc 2 2) T' (srcPrefixScope l' U)
        {.longWire l', srcShortLeg U 0, srcShortLeg U 1} b' :=
    (hRHS.symm.trans hEv.symm).trans (evalSubTNK_congr_T rfl _ _ _)
  rw [hStart, evalSubTNK_srcPrefixScope_aux T' l' U b']
  have hSrc' : ∀ x0 c0 d0, t322Src T' x0 c0 d0 = t322Snk T x0 c0 d0 := by
    intro x0 c0 d0; unfold t322Src t322Snk T'; congr 1; funext ⟨leg, hleg⟩
    change leg ∈ oneLongThetaInc 2 2 .snk at hleg
    rcases leg with ⟨k, hk⟩ | _ | ⟨a, ha⟩
    · interval_cases k
      · exact False.elim ((by decide : OneLongLeg.longWire 0 ∉ oneLongThetaInc 2 2 .snk) hleg)
      · exact False.elim ((by decide : OneLongLeg.longWire 1 ∉ oneLongThetaInc 2 2 .snk) hleg)
      · exact cast_eq _ x0
    · exact False.elim (by simp [oneLongThetaInc] at hleg)
    · interval_cases a
      · exact cast_eq _ c0
      · exact cast_eq _ d0
  have hA' : ∀ x0 x1, t322A T' x0 x1 = t322B T x1 x0 := by
    intro x0 x1; unfold t322A t322B T'; congr 1; funext ⟨leg, hleg⟩
    change leg ∈ oneLongThetaInc 2 2 (.long 1) at hleg
    rcases leg with ⟨k, hk⟩ | _ | _
    · interval_cases k
      · exact False.elim ((by decide : OneLongLeg.longWire 0 ∉ oneLongThetaInc 2 2 (.long 1)) hleg)
      · exact cast_eq _ x1
      · exact cast_eq _ x0
    · exact False.elim (by simp [oneLongThetaInc] at hleg)
    · exact False.elim (by simp [oneLongThetaInc] at hleg)
  have hB' : ∀ x1 x2, t322B T' x1 x2 = t322A T x2 x1 := by
    intro x1 x2; unfold t322B t322A T'; congr 1; funext ⟨leg, hleg⟩
    change leg ∈ oneLongThetaInc 2 2 (.long 0) at hleg
    rcases leg with ⟨k, hk⟩ | _ | _
    · interval_cases k
      · exact cast_eq _ x2
      · exact cast_eq _ x1
      · exact False.elim ((by decide : OneLongLeg.longWire 2 ∉ oneLongThetaInc 2 2 (.long 0)) hleg)
    · exact False.elim (by simp [oneLongThetaInc] at hleg)
    · exact False.elim (by simp [oneLongThetaInc] at hleg)
  have hC' : ∀ c0 c1, t322C T' c0 c1 = t322C T c1 c0 := by
    intro c0 c1; unfold t322C T'; congr 1; funext ⟨leg, hleg⟩
    change leg ∈ oneLongThetaInc 2 2 (.short 0) at hleg
    rcases leg with _ | ⟨a, ha⟩ | ⟨a, ha⟩
    · exact False.elim (by simp [oneLongThetaInc] at hleg)
    · interval_cases a
      · exact cast_eq _ c1
      · exact False.elim ((by decide : OneLongLeg.shortIn 1 ∉ oneLongThetaInc 2 2 (.short 0)) hleg)
    · interval_cases a
      · exact cast_eq _ c0
      · exact False.elim ((by decide : OneLongLeg.shortOut 1 ∉ oneLongThetaInc 2 2 (.short 0)) hleg)
  have hD' : ∀ d0 d1, t322D T' d0 d1 = t322D T d1 d0 := by
    intro d0 d1; unfold t322D T'; congr 1; funext ⟨leg, hleg⟩
    change leg ∈ oneLongThetaInc 2 2 (.short 1) at hleg
    rcases leg with _ | ⟨a, ha⟩ | ⟨a, ha⟩
    · exact False.elim (by simp [oneLongThetaInc] at hleg)
    · interval_cases a
      · exact False.elim ((by decide : OneLongLeg.shortIn 0 ∉ oneLongThetaInc 2 2 (.short 1)) hleg)
      · exact cast_eq _ d1
    · interval_cases a
      · exact False.elim ((by decide : OneLongLeg.shortOut 0 ∉ oneLongThetaInc 2 2 (.short 1)) hleg)
      · exact cast_eq _ d0
  have hShort0 : ∀ h0 : (0 : Fin 2) ∈ U,
      (cast (by simp [srcShortLeg, h0] : Dom' (srcShortLeg U 0) = Dom' (.shortOut 0))
        (b' ⟨srcShortLeg U 0, by simp⟩) : Dom (.shortIn 0)) =
      cast (by simp [snkShortLeg, h0] : Dom (snkShortLeg U 0) = Dom (.shortIn 0))
        (b ⟨snkShortLeg U 0, by simp⟩) :=
    fun h0 => cast_legAssign_eq b _ _ (by simp only [srcShortLeg, h0, ↓reduceIte]; rfl) (by simp [snkShortLeg, h0])
  have hShort0N : ∀ h0 : (0 : Fin 2) ∉ U,
      (cast (by simp [srcShortLeg, h0] : Dom' (srcShortLeg U 0) = Dom' (.shortIn 0))
        (b' ⟨srcShortLeg U 0, by simp⟩) : Dom (.shortOut 0)) =
      cast (by simp [snkShortLeg, h0] : Dom (snkShortLeg U 0) = Dom (.shortOut 0))
        (b ⟨snkShortLeg U 0, by simp⟩) :=
    fun h0 => cast_legAssign_eq b _ _ (by simp only [srcShortLeg, h0, ↓reduceIte]; rfl) (by simp [snkShortLeg, h0])
  have hShort1 : ∀ h1 : (1 : Fin 2) ∈ U,
      (cast (by simp [srcShortLeg, h1] : Dom' (srcShortLeg U 1) = Dom' (.shortOut 1))
        (b' ⟨srcShortLeg U 1, by simp⟩) : Dom (.shortIn 1)) =
      cast (by simp [snkShortLeg, h1] : Dom (snkShortLeg U 1) = Dom (.shortIn 1))
        (b ⟨snkShortLeg U 1, by simp⟩) :=
    fun h1 => cast_legAssign_eq b _ _ (by simp only [srcShortLeg, h1, ↓reduceIte]; rfl) (by simp [snkShortLeg, h1])
  have hShort1N : ∀ h1 : (1 : Fin 2) ∉ U,
      (cast (by simp [srcShortLeg, h1] : Dom' (srcShortLeg U 1) = Dom' (.shortIn 1))
        (b' ⟨srcShortLeg U 1, by simp⟩) : Dom (.shortOut 1)) =
      cast (by simp [snkShortLeg, h1] : Dom (snkShortLeg U 1) = Dom (.shortOut 1))
        (b ⟨snkShortLeg U 1, by simp⟩) :=
    fun h1 => cast_legAssign_eq b _ _ (by simp only [srcShortLeg, h1, ↓reduceIte]; rfl) (by simp [snkShortLeg, h1])
  exact snkSuffix_val_eq T T' hSrc' hA' hB' hC' hD' l U
    (b' ⟨.longWire l', by simp⟩) (b ⟨.longWire l, by simp⟩)
    (cast_legAssign b _ _ (revLeg_longWire_rev l))
    (b' ⟨srcShortLeg U 0, by simp⟩) (b ⟨snkShortLeg U 0, by simp⟩) hShort0 hShort0N
    (b' ⟨srcShortLeg U 1, by simp⟩) (b ⟨snkShortLeg U 1, by simp⟩) hShort1 hShort1N

/-- General evaluation of `snkSuffixScope l U` into `snkSuffixVal` (via `evalSubTNK_equiv` + `revSite`!). -/
lemma evalSubTNK_snkSuffixScope {K : Type} [Field K]
    {Dom : OneLongLeg 2 2 → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T : ∀ e : OneLongSite 2 2, HNTensorK K Dom (oneLongThetaInc 2 2 e))
    (l : Fin 3) (U : Finset (Fin 2))
    (b : LegAssign Dom (boundaryLegs (oneLongThetaInc 2 2) (snkSuffixScope l U))) :
    evalSubTNK (oneLongThetaInc 2 2) T (snkSuffixScope l U)
        (boundaryLegs (oneLongThetaInc 2 2) (snkSuffixScope l U)) b =
      snkSuffixVal T l U
        (b ⟨.longWire l, by rw [boundaryLegs_snkSuffixScope]; simp⟩)
        (b ⟨snkShortLeg U 0, by rw [boundaryLegs_snkSuffixScope]; simp⟩)
        (b ⟨snkShortLeg U 1, by rw [boundaryLegs_snkSuffixScope]; simp⟩) := by
  have hGen : ∀ (O : Finset (OneLongLeg 2 2))
      (hO : O = {.longWire l, snkShortLeg U 0, snkShortLeg U 1})
      (b' : LegAssign Dom O),
      evalSubTNK (oneLongThetaInc 2 2) T (snkSuffixScope l U) O b' =
        snkSuffixVal T l U
          (b' ⟨.longWire l, by rw [hO]; simp⟩)
          (b' ⟨snkShortLeg U 0, by rw [hO]; simp⟩)
          (b' ⟨snkShortLeg U 1, by rw [hO]; simp⟩) := by
    intro O hO b'; subst hO
    exact evalSubTNK_snkSuffixScope_aux T l U b'
  exact hGen _ (boundaryLegs_snkSuffixScope l U) b

/-! ### 1c. `ℤ₂ × ℤ₂` Bit-Twiddle Symmetry Engine on 24-Bit `(f, g)` Masks -/

def all24 : Nat := 0xFFFFFF

def gShort (x : Nat) : Nat :=
  (x &&& 0x999999) ||| ((x &&& 0x222222) <<< 1) ||| ((x &&& 0x444444) >>> 1)

def gRev (x : Nat) : Nat :=
  (x >>> 12) ||| ((x &&& 0xFFF) <<< 12)

def applySym (s : Nat) (x : Nat) : Nat :=
  match s with
  | 0 => x
  | 1 => gShort x
  | 2 => gRev x
  | _ => gRev (gShort x)

def shortBit (k : Nat) : Nat :=
  (k &&& 28) ||| (((k &&& 1) <<< 1) ||| ((k &&& 2) >>> 1))

def revBit (k : Nat) : Nat :=
  if k < 12 then k + 12 else k - 12

def symBit (s k : Nat) : Nat :=
  match s with
  | 0 => k
  | 1 => shortBit k
  | 2 => revBit k
  | _ => revBit (shortBit k)

private lemma symBit_lt : ∀ (s : Fin 4) (k : Fin 24), symBit s.val k.val < 24 := by decide
private lemma symBit_invol : ∀ (s : Fin 4) (k : Fin 24), symBit s.val (symBit s.val k.val) = k.val := by decide

private lemma gShort_lt {x : Nat} (_hx : x < 2 ^ 24) : gShort x < 2 ^ 24 := by
  unfold gShort
  have hAnd : ∀ a b, a &&& b ≤ b := fun _ _ => Nat.and_le_right
  refine Nat.or_lt_two_pow (n := 24) (Nat.or_lt_two_pow (n := 24) ?_ ?_) ?_
  · have := hAnd x 0x999999; omega
  · rw [Nat.shiftLeft_eq]; have := hAnd x 0x222222; omega
  · rw [Nat.shiftRight_eq_div_pow]
    have h1 := Nat.div_le_self (x &&& 0x444444) 2
    have h2 := hAnd x 0x444444; omega

private lemma gRev_lt {x : Nat} (hx : x < 2 ^ 24) : gRev x < 2 ^ 24 := by
  unfold gRev
  refine Nat.or_lt_two_pow (n := 24) ?_ ?_
  · rw [Nat.shiftRight_eq_div_pow]; have := Nat.div_le_self x (2 ^ 12); omega
  · rw [Nat.shiftLeft_eq]; have : x &&& 0xFFF ≤ 0xFFF := Nat.and_le_right; omega

lemma applySym_lt (s : Nat) {x : Nat} (hx : x < 2 ^ 24) : applySym s x < 2 ^ 24 := by
  match s with
  | 0 => exact hx
  | 1 => exact gShort_lt hx
  | 2 => exact gRev_lt hx
  | _ + 3 => exact gRev_lt (gShort_lt hx)

private lemma twiddle_gShort_spec : ∀ k : Fin 24,
    ((0x999999 : Nat).testBit k.val = true ∧
      (decide (1 ≤ k.val) && (0x222222 : Nat).testBit (k.val - 1)) = false ∧
      (0x444444 : Nat).testBit (k.val + 1) = false ∧ shortBit k.val = k.val) ∨
    ((0x999999 : Nat).testBit k.val = false ∧
      (decide (1 ≤ k.val) && (0x222222 : Nat).testBit (k.val - 1)) = true ∧
      (0x444444 : Nat).testBit (k.val + 1) = false ∧ shortBit k.val = k.val - 1) ∨
    ((0x999999 : Nat).testBit k.val = false ∧
      (decide (1 ≤ k.val) && (0x222222 : Nat).testBit (k.val - 1)) = false ∧
      (0x444444 : Nat).testBit (k.val + 1) = true ∧ shortBit k.val = k.val + 1) := by decide

private lemma testBit_gShort {x : Nat} (hx : x < 2 ^ 24) (k : Nat) :
    (gShort x).testBit k = if k < 24 then x.testBit (shortBit k) else false := by
  by_cases hk : k < 24
  · simp only [hk, ↓reduceIte]; unfold gShort
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
      Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_and, Nat.add_comm 1 k]
    rcases twiddle_gShort_spec ⟨k, hk⟩ with ⟨h0, h1, h2, hf⟩ | ⟨h0, h1, h2, hf⟩ | ⟨h0, h1, h2, hf⟩
    · have hsh : (decide (1 ≤ k) && (x.testBit (k - 1) && (0x222222 : Nat).testBit (k - 1))) = false := by
        cases hc : decide (1 ≤ k) <;> cases h1c : (0x222222 : Nat).testBit (k - 1) <;> simp_all
      rw [h0, h2, hsh, hf]; simp
    · have hsh : (decide (1 ≤ k) && (x.testBit (k - 1) && (0x222222 : Nat).testBit (k - 1))) = x.testBit (k - 1) := by
        cases hc : decide (1 ≤ k) <;> cases h1c : (0x222222 : Nat).testBit (k - 1) <;> simp_all
      rw [h0, h2, hsh, hf]; simp
    · have hsh : (decide (1 ≤ k) && (x.testBit (k - 1) && (0x222222 : Nat).testBit (k - 1))) = false := by
        cases hc : decide (1 ≤ k) <;> cases h1c : (0x222222 : Nat).testBit (k - 1) <;> simp_all
      rw [h0, h2, hsh, hf]; simp
  · simp only [hk, ↓reduceIte]
    exact testBit_eq_false_of_lt_two_pow (n := 24) (gShort_lt hx) (by omega)

private lemma testBit_gRev {x : Nat} (hx : x < 2 ^ 24) (k : Nat) :
    (gRev x).testBit k = if k < 24 then x.testBit (revBit k) else false := by
  by_cases hk : k < 24
  · simp only [hk, ↓reduceIte]; unfold gRev revBit
    rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_and]
    by_cases h12 : k < 12
    · have hnot : ¬ (12 ≤ k) := by omega
      simp [h12, hnot, Nat.add_comm]
    · have hle : 12 ≤ k := by omega
      have hfff : ∀ j : Fin 12, (0xFFF : Nat).testBit j.val = true := by decide
      have hhi : x.testBit (12 + k) = false :=
        testBit_eq_false_of_lt_two_pow (n := 24) hx (by omega)
      simp [h12, hle, hhi, hfff ⟨k - 12, by omega⟩]
  · simp only [hk, ↓reduceIte]
    exact testBit_eq_false_of_lt_two_pow (n := 24) (gRev_lt hx) (by omega)

lemma testBit_applySym {s : Nat} (hs : s < 4) {x : Nat} (hx : x < 2 ^ 24) (k : Nat) :
    (applySym s x).testBit k = if k < 24 then x.testBit (symBit s k) else false := by
  match s, hs with
  | 0, _ =>
    by_cases hk : k < 24
    · simp [applySym, symBit, hk]
    · simp [applySym, hk, testBit_eq_false_of_lt_two_pow (n := 24) (i := k) hx (by omega)]
  | 1, _ => exact testBit_gShort hx k
  | 2, _ => exact testBit_gRev hx k
  | 3, _ =>
    change (gRev (gShort x)).testBit k = if k < 24 then x.testBit (revBit (shortBit k)) else false
    rw [testBit_gRev (gShort_lt hx) k]
    by_cases hk : k < 24
    · simp only [hk, ↓reduceIte]
      have hr : revBit k < 24 := by unfold revBit; split_ifs <;> omega
      rw [testBit_gShort hx (revBit k)]
      simp only [hr, ↓reduceIte]
      have hComm : ∀ j : Fin 24, shortBit (revBit j.val) = revBit (shortBit j.val) := by decide
      rw [hComm ⟨k, hk⟩]
    · simp [hk]

lemma applySym_zero (s : Nat) : applySym s 0 = 0 := by
  match s with
  | 0 => rfl
  | 1 => decide
  | 2 => decide
  | _ + 3 => change gRev (gShort 0) = 0; decide

lemma applySym_invol {s : Nat} (hs : s < 4) {x : Nat} (hx : x < 2 ^ 24) :
    applySym s (applySym s x) = x := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [testBit_applySym hs (applySym_lt s hx) k]
  by_cases hk : k < 24
  · simp only [hk, ↓reduceIte]
    rw [testBit_applySym hs hx (symBit s k)]
    have hlt := symBit_lt ⟨s, hs⟩ ⟨k, hk⟩
    have hinv := symBit_invol ⟨s, hs⟩ ⟨k, hk⟩
    simp [hlt, hinv]
  · simp only [hk, ↓reduceIte]
    exact (testBit_eq_false_of_lt_two_pow (n := 24) hx (by omega)).symm

lemma applySym_and {s : Nat} (hs : s < 4) {x y : Nat} (hx : x < 2 ^ 24) (hy : y < 2 ^ 24) :
    applySym s (x &&& y) = applySym s x &&& applySym s y := by
  have hxy : x &&& y < 2 ^ 24 := lt_of_le_of_lt Nat.and_le_left hx
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, testBit_applySym hs hxy k, testBit_applySym hs hx k, testBit_applySym hs hy k]
  by_cases hk : k < 24 <;> simp [hk, Nat.testBit_and]

/-- Short-arm swap hypergraph automorphism of `oneLongThetaInc 2 2`. -/
def swapShortSite : OneLongSite 2 2 ≃ OneLongSite 2 2 where
  toFun | .src => .src | .snk => .snk | .long j => .long j | .short a => .short (Equiv.swap 0 1 a)
  invFun | .src => .src | .snk => .snk | .long j => .long j | .short a => .short (Equiv.swap 0 1 a)
  left_inv e := by cases e with | short a => simp | _ => rfl
  right_inv e := by cases e with | short a => simp | _ => rfl

def swapShortLeg : OneLongLeg 2 2 ≃ OneLongLeg 2 2 where
  toFun | .longWire k => .longWire k | .shortIn a => .shortIn (Equiv.swap 0 1 a) | .shortOut a => .shortOut (Equiv.swap 0 1 a)
  invFun | .longWire k => .longWire k | .shortIn a => .shortIn (Equiv.swap 0 1 a) | .shortOut a => .shortOut (Equiv.swap 0 1 a)
  left_inv l := by cases l with | longWire _ => rfl | shortIn _ => simp | shortOut _ => simp
  right_inv l := by cases l with | longWire _ => rfl | shortIn _ => simp | shortOut _ => simp

lemma swapShort_inc (e : OneLongSite 2 2) :
    (oneLongThetaInc 2 2 e).map swapShortLeg.toEmbedding = oneLongThetaInc 2 2 (swapShortSite e) := by
  cases e with
  | src => decide
  | snk => decide
  | long j => fin_cases j <;> decide
  | short a => fin_cases a <;> decide

private lemma prem_map_swapShort (eq : Bool) {x : Nat} (hx : x < 2 ^ 24) :
    (theta322Prem eq (x &&& 4095) (x >>> 12)).image (fun A => A.map swapShortSite.toEmbedding) =
      theta322Prem eq ((gShort x) &&& 4095) ((gShort x) >>> 12) := by
  have h12 : ∀ j : Fin 12, (4095 : Nat).testBit j.val = true := by decide
  have hSrcMap : ∀ j : Fin 12, (srcMaskScope j.val).map swapShortSite.toEmbedding = srcMaskScope (shortBit j.val) := by decide
  have hSnkMap : ∀ j : Fin 12, (snkMaskScope j.val).map swapShortSite.toEmbedding = snkMaskScope (shortBit j.val) := by decide
  have hPairMap : longPairScope.map swapShortSite.toEmbedding = longPairScope := by decide
  have hSBLt : ∀ j : Fin 12, shortBit j.val < 12 := by decide
  have hSBInv : ∀ j : Fin 12, shortBit (shortBit j.val) = j.val := by decide
  have hSB12 : ∀ j : Fin 12, shortBit (12 + j.val) = 12 + shortBit j.val := by decide
  ext A
  simp only [theta322Prem, Finset.image_union, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ((⟨_, ⟨j, ⟨hj, hfb⟩, rfl⟩, rfl⟩ | ⟨_, ⟨j, ⟨hj, hgb⟩, rfl⟩, rfl⟩) | ⟨_, hEq, rfl⟩)
    · left; left; refine ⟨shortBit j, ⟨hSBLt ⟨j, hj⟩, ?_⟩, (hSrcMap ⟨j, hj⟩).symm⟩
      rw [Nat.testBit_and, h12 ⟨_, hSBLt ⟨j, hj⟩⟩, Bool.and_true, testBit_gShort hx]
      have h24 : shortBit j < 24 := by have : shortBit j < 12 := hSBLt ⟨j, hj⟩; omega
      simp only [h24, ↓reduceIte]; rw [hSBInv ⟨j, hj⟩]
      rw [Nat.testBit_and, h12 ⟨j, hj⟩, Bool.and_true] at hfb; exact hfb
    · left; right; refine ⟨shortBit j, ⟨hSBLt ⟨j, hj⟩, ?_⟩, (hSnkMap ⟨j, hj⟩).symm⟩
      rw [Nat.testBit_shiftRight, testBit_gShort hx]
      have h24 : 12 + shortBit j < 24 := by have : shortBit j < 12 := hSBLt ⟨j, hj⟩; omega
      simp only [h24, ↓reduceIte]; rw [hSB12 ⟨_, hSBLt ⟨j, hj⟩⟩, hSBInv ⟨j, hj⟩]
      rw [Nat.testBit_shiftRight] at hgb; exact hgb
    · right; cases eq <;> simp_all
  · rintro ((⟨j, ⟨hj, hfb⟩, rfl⟩ | ⟨j, ⟨hj, hgb⟩, rfl⟩) | hEq)
    · left; left; refine ⟨srcMaskScope (shortBit j), ⟨shortBit j, ⟨hSBLt ⟨j, hj⟩, ?_⟩, rfl⟩, ?_⟩
      · rw [Nat.testBit_and, h12 ⟨_, hSBLt ⟨j, hj⟩⟩, Bool.and_true]
        rw [Nat.testBit_and, h12 ⟨j, hj⟩, Bool.and_true, testBit_gShort hx] at hfb
        have h24 : j < 24 := by omega
        simp only [h24, ↓reduceIte] at hfb; exact hfb
      · rw [hSrcMap ⟨_, hSBLt ⟨j, hj⟩⟩, hSBInv ⟨j, hj⟩]
    · left; right; refine ⟨snkMaskScope (shortBit j), ⟨shortBit j, ⟨hSBLt ⟨j, hj⟩, ?_⟩, rfl⟩, ?_⟩
      · rw [Nat.testBit_shiftRight]
        rw [Nat.testBit_shiftRight, testBit_gShort hx] at hgb
        have h24 : 12 + j < 24 := by omega
        simp only [h24, ↓reduceIte] at hgb; rwa [hSB12 ⟨j, hj⟩] at hgb
      · rw [hSnkMap ⟨_, hSBLt ⟨j, hj⟩⟩, hSBInv ⟨j, hj⟩]
    · right; cases eq
      · simp at hEq
      · simp only [↓reduceIte, Finset.mem_singleton] at hEq; subst hEq
        exact ⟨longPairScope, by simp, hPairMap⟩

private lemma prem_map_rev (eq : Bool) {x : Nat} (hx : x < 2 ^ 24) :
    (theta322Prem eq (x &&& 4095) (x >>> 12)).image (fun A => A.map revSite.toEmbedding) =
      theta322Prem eq ((gRev x) &&& 4095) ((gRev x) >>> 12) := by
  have h12 : ∀ j : Fin 12, (4095 : Nat).testBit j.val = true := by decide
  have hSrcMap : ∀ j : Fin 12, (srcMaskScope j.val).map revSite.toEmbedding = snkMaskScope j.val := by decide
  have hSnkMap : ∀ j : Fin 12, (snkMaskScope j.val).map revSite.toEmbedding = srcMaskScope j.val := by decide
  have hPairMap : longPairScope.map revSite.toEmbedding = longPairScope := by decide
  ext A
  simp only [theta322Prem, Finset.image_union, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ((⟨_, ⟨j, ⟨hj, hfb⟩, rfl⟩, rfl⟩ | ⟨_, ⟨j, ⟨hj, hgb⟩, rfl⟩, rfl⟩) | ⟨_, hEq, rfl⟩)
    · left; right; refine ⟨j, ⟨hj, ?_⟩, (hSrcMap ⟨j, hj⟩).symm⟩
      rw [Nat.testBit_shiftRight, testBit_gRev hx]
      have h24 : 12 + j < 24 := by omega
      have hrb : revBit (12 + j) = j := by unfold revBit; split_ifs <;> omega
      simp only [h24, ↓reduceIte]; rw [hrb]
      rw [Nat.testBit_and, h12 ⟨j, hj⟩, Bool.and_true] at hfb; exact hfb
    · left; left; refine ⟨j, ⟨hj, ?_⟩, (hSnkMap ⟨j, hj⟩).symm⟩
      rw [Nat.testBit_and, h12 ⟨j, hj⟩, Bool.and_true, testBit_gRev hx]
      have h24 : j < 24 := by omega
      have hrb : revBit j = j + 12 := by unfold revBit; simp [hj]
      simp only [h24, ↓reduceIte]; rw [hrb, Nat.add_comm]
      rw [Nat.testBit_shiftRight] at hgb; exact hgb
    · right; cases eq <;> simp_all
  · rintro ((⟨j, ⟨hj, hfb⟩, rfl⟩ | ⟨j, ⟨hj, hgb⟩, rfl⟩) | hEq)
    · left; right; refine ⟨snkMaskScope j, ⟨j, ⟨hj, ?_⟩, rfl⟩, hSnkMap ⟨j, hj⟩⟩
      rw [Nat.testBit_shiftRight]
      rw [Nat.testBit_and, h12 ⟨j, hj⟩, Bool.and_true, testBit_gRev hx] at hfb
      have h24 : j < 24 := by omega
      have hrb : revBit j = 12 + j := by unfold revBit; simp only [hj, ↓reduceIte]; omega
      simp only [h24, ↓reduceIte] at hfb; rwa [hrb] at hfb
    · left; left; refine ⟨srcMaskScope j, ⟨j, ⟨hj, ?_⟩, rfl⟩, hSrcMap ⟨j, hj⟩⟩
      rw [Nat.testBit_and, h12 ⟨j, hj⟩, Bool.and_true]
      rw [Nat.testBit_shiftRight, testBit_gRev hx] at hgb
      have h24 : 12 + j < 24 := by omega
      have hrb : revBit (12 + j) = j := by unfold revBit; split_ifs <;> omega
      simp only [h24, ↓reduceIte] at hgb; rwa [hrb] at hgb
    · right; cases eq
      · simp at hEq
      · simp only [↓reduceIte, Finset.mem_singleton] at hEq; subst hEq
        exact ⟨longPairScope, by simp, hPairMap⟩

/-- Entailment predicate for a 24-bit encoded mask pair `x = f ||| (g <<< 12)`. -/
def PosEntails (eq : Bool) (x : Nat) : Prop :=
  ∀ (K : Type) [Field K],
    HyperTNEntailsK K (oneLongThetaInc 2 2)
      (exactPremSet (oneLongThetaInc 2 2) (theta322Prem eq (x &&& 4095) (x >>> 12)))

/-- Width-`≤ 2` separation predicate over both `ℝ` and `ℂ` for `x = f ||| (g <<< 12)`. -/
def NegSep (eq : Bool) (x : Nat) : Prop :=
  TwinLE ℝ (oneLongThetaInc 2 2) (theta322Prem eq (x &&& 4095) (x >>> 12)) 2 ∧
  TwinLE ℂ (oneLongThetaInc 2 2) (theta322Prem eq (x &&& 4095) (x >>> 12)) 2

def Theta322Covered (eq : Bool) (x : Nat) : Prop :=
  PosEntails eq x ∨ NegSep eq x

lemma gShort_pos_iff (eq : Bool) {x : Nat} (hx : x < 2 ^ 24) :
    PosEntails eq (gShort x) ↔ PosEntails eq x := by
  unfold PosEntails; refine forall_congr' fun K => forall_congr' fun _ => ?_
  rw [← prem_map_swapShort eq hx]
  exact (hyperTNEntailsK_equiv swapShortSite swapShortLeg swapShort_inc _).symm

lemma gRev_pos_iff (eq : Bool) {x : Nat} (hx : x < 2 ^ 24) :
    PosEntails eq (gRev x) ↔ PosEntails eq x := by
  unfold PosEntails; refine forall_congr' fun K => forall_congr' fun _ => ?_
  rw [← prem_map_rev eq hx]
  exact (hyperTNEntailsK_equiv revSite revLeg rev_inc _).symm

lemma gShort_neg_iff (eq : Bool) {x : Nat} (hx : x < 2 ^ 24) :
    NegSep eq (gShort x) ↔ NegSep eq x := by
  unfold NegSep; rw [← prem_map_swapShort eq hx]
  exact and_congr (twinLE_equiv swapShortSite swapShortLeg swapShort_inc _ 2).symm
    (twinLE_equiv swapShortSite swapShortLeg swapShort_inc _ 2).symm

lemma gRev_neg_iff (eq : Bool) {x : Nat} (hx : x < 2 ^ 24) :
    NegSep eq (gRev x) ↔ NegSep eq x := by
  unfold NegSep; rw [← prem_map_rev eq hx]
  exact and_congr (twinLE_equiv revSite revLeg rev_inc _ 2).symm
    (twinLE_equiv revSite revLeg rev_inc _ 2).symm

lemma applySym_pos_iff (eq : Bool) (s : Nat) {x : Nat} (hx : x < 2 ^ 24) :
    PosEntails eq (applySym s x) ↔ PosEntails eq x := by
  match s with
  | 0 => exact Iff.rfl
  | 1 => exact gShort_pos_iff eq hx
  | 2 => exact gRev_pos_iff eq hx
  | _ + 3 => exact (gRev_pos_iff eq (gShort_lt hx)).trans (gShort_pos_iff eq hx)

lemma applySym_neg_iff (eq : Bool) (s : Nat) {x : Nat} (hx : x < 2 ^ 24) :
    NegSep eq (applySym s x) ↔ NegSep eq x := by
  match s with
  | 0 => exact Iff.rfl
  | 1 => exact gShort_neg_iff eq hx
  | 2 => exact gRev_neg_iff eq hx
  | _ + 3 => exact (gRev_neg_iff eq (gShort_lt hx)).trans (gShort_neg_iff eq hx)

lemma applySym_covered_iff (eq : Bool) (s : Nat) {x : Nat} (hx : x < 2 ^ 24) :
    Theta322Covered eq (applySym s x) ↔ Theta322Covered eq x :=
  or_congr (applySym_pos_iff eq s hx) (applySym_neg_iff eq s hx)

lemma posEntails_mono {eq : Bool} {p x : Nat} (hp : (p &&& x) = p) (h : PosEntails eq p) :
    PosEntails eq x := by
  have hbit : ∀ k, p.testBit k = true → x.testBit k = true := fun k hk => by
    have h1 := congrArg (fun n => n.testBit k) hp
    rw [Nat.testBit_and, hk] at h1; simpa using h1
  intro K _
  apply theta322_entails_mono (f₁ := p &&& 4095) (g₁ := p >>> 12)
  · intro j _ htb; rw [Nat.testBit_and, Bool.and_eq_true] at htb ⊢; exact ⟨hbit j htb.1, htb.2⟩
  · intro j _ htb; rw [Nat.testBit_shiftRight] at htb ⊢; exact hbit (12 + j) htb
  · exact h K

lemma negSep_anti {eq : Bool} {x n : Nat} (hn : (x &&& n) = x) (h : NegSep eq n) :
    NegSep eq x := by
  have hbit : ∀ k, x.testBit k = true → n.testBit k = true := fun k hk => by
    have h1 := congrArg (fun m => m.testBit k) hn
    rw [Nat.testBit_and, hk] at h1; simpa using h1
  refine ⟨theta322_twinLE_anti ?_ ?_ h.1, theta322_twinLE_anti ?_ ?_ h.2⟩
  all_goals intro j _ htb
  · rw [Nat.testBit_and, Bool.and_eq_true] at htb ⊢; exact ⟨hbit j htb.1, htb.2⟩
  · rw [Nat.testBit_shiftRight] at htb ⊢; exact hbit (12 + j) htb
  · rw [Nat.testBit_and, Bool.and_eq_true] at htb ⊢; exact ⟨hbit j htb.1, htb.2⟩
  · rw [Nat.testBit_shiftRight] at htb ⊢; exact hbit (12 + j) htb

end PrelimsAndSemantics
end Theta322Semantics
end R18
end Causality
