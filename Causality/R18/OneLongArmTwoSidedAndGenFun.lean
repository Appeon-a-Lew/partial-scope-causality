import Causality.R17.LongArmCompression

/-!
# Module #149 (Round 18b Subfile 3): Cutwise Two-Sided Hankel Long-Arm Compression,
# Parametric Short-Pencil Signed-Count Equivalence, Rational Generating-Function
# Least-Monomial Extraction, and Conditional Reversible-Petri Decidability Bridge
(`Causality.R18.OneLongArmTwoSidedAndGenFun`)

Formalizes Round 18b (`18b-one-long-arm.md` and `18b-long-arm-replay.py`) with ZERO `sorry`,
ZERO `admit`, ZERO `native_decide`, ZERO custom axioms, and ZERO `Mathlib.Analysis.*` imports:

## Part 1 — Cutwise Two-Sided Prefix × Continuation Hankel Compression (`18b-one-long-arm.md` §2)
- `concatWord`, `prependSuffBit`, `restrictSuff`, `prependSeg`.
- `HankelSpace`, `hankelCol`, `hankelStep`, `hankelSeg`, `finrank_hankelSpace_le`:
  coordinate-free two-sided prefix × continuation column-space factorization along the long arm,
  where bit `s` acts by exact suffix-row restriction (`prependSuffBit`), requiring no RREF.
- **`twoSided_longArm_compress`**: over ANY field `K`, for ANY `P : OneLongSeparateTheta m r`
  (allowing ARBITRARY interior long-arm intervals `P.intervals`!), compresses any separating pair
  `(Dom, T₀, T₁)` while preserving all short wires, all premises in `P.toPremSet`, and BOTH exact
  full targets, with cutwise rank bound
  `Fintype.card (W' j) ≤ min (2 ^ (j.val + 1) * U) (2 ^ (m - j.val + 1) * V)`.
- **`twoSided_longArm_cutwise_bound`**: under `ShortCap Dom D`, establishes the cutwise bound
  `min (2 ^ (j.val + 1) * D ^ r) (2 ^ (m - j.val + 1) * D ^ r)`, the tighter uniform long-wire
  cap `2 ^ (1 + m / 2) * D ^ r`, and the `TwinLE` corollary.
- **`hankel_twin_of_readout`**: direct two-sided Hankel realization from any `ValidGraphReadout`.

## Part 2 — Parametric Short-Pencil Shapes & Signed-Count Equivalence Classes
- `ShortBlockKind` (`fixedId | unit | inc | trans | nil | revNil`), `ShortPencilType r`,
  `shortPencilOfType τ len` (with short string lengths `len : Fin r → ℕ` left completely free!).
- `WordEquiv`, `posClassCount`, `negClassCount`, `ParamVec r`, `paramSignedCount`.
- **`shortPencil_signedCount_class_eq`**: `WordEquiv` is an equivalence relation on `WordState`,
  preserving `posClassCount`, `negClassCount`, and `wordSignedCount = pos - neg`, and matching
  the parametric fiber-difference `paramSignedCount P τ v`.

## Part 3 — Rational Generating-Function Least-Monomial Witness & Twin Realization
- Graded lexicographic strict total order `grLexLt` on `Exp d := Fin d → ℕ`, computable
  `grLexMinAux`, Cauchy product `seriesMul` on `MvSeries d := Exp d → ℤ`, and geometric
  denominator `geomDenom us = ∏_{u ∈ us} (1 - T^u)` with `geomDenom_zero = 1`.
- **`initialMonomial_fraction`**: for `F · Q = N` with `Q 0 = 1`, `N = 0 → F = 0` and any
  `grLexLt`-minimal nonzero monomial `α_*` of `N` satisfies `F α_* = N α_* ≠ 0` and vanishes on
  all smaller exponents.
- **`genFun_nonzeroNumerator_implies_failingShape`**: extracts an explicit finite failing
  short-pencil shape `S_* = shortPencilOfType τ len_*` and unbalanced live target term directly
  from the `grLexLt`-minimal monomial of a nonzero rational generating-function numerator.
- **`oneLong_nonzeroImbalance_realizes_twin`**: realizes BOTH a two-sided compressed scalar-unit
  separating twin over any algebraically closed char-0 field `K` (short cap `D_*`, cutwise long
  cap `2 ^ (1 + m / 2) * D_* ^ r`) AND an explicit rational `{0, 1}` separating twin over `ℚ`.

## Part 4 — Uniform Reversible-Petri Compilation & Conditional Decidability Bridge
- `uniformShortPetri P τ : RevPetriNet (uniformPetriPlaces m r)`: single length-independent
  reversible Petri net compiling all free-length short-pencil moves via `(pos, slack)` pairs.
- **`uniformShortPetri_reach_iff_wordMove`**: exact soundness and completeness against `WordMove`
  for every free length vector `len : Fin r → ℕ`.
- `RevPetriOneLongOracle`: honest explicit hypothesis bundling Leroux (2022) + Woods (2012)
  rational generating functions from `RevPetriReach (uniformShortPetri P τ)` and Kronecker
  short-pencil completeness (zero custom axioms).
- **`oneLong_decidable_of_revPetriDecidable`**: constructs a computable char-0 entailment
  decider and effective short-wire cutoff directly from `RevPetriOneLongOracle`.
-/

set_option autoImplicit false

namespace Causality
namespace R18
namespace OneLongArmTwoSidedAndGenFun

open scoped BigOperators Matrix
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCRealificationAndAffRel
open Causality.TCAffRelLiftAndDiamondSpan
open Causality.TCTheta222AndFigure8ClosedLobes
open Causality.TCFieldEquivPointJoinAndSaturatedNoGo
open Causality.TCOneLongArmCutoffAndPrefixBarriers
open Causality.R17.LongArmCompression

/-! ==========================================================================
## Part 1 — Cutwise Two-Sided Prefix × Continuation Hankel Compression
========================================================================== -/

section TwoSidedHankel

/-! ### 1a. Prefix/Suffix Word Combinatorics on `Fin m → Bool` -/

/-- Concatenate a prefix `u : Fin j.val → Bool` and suffix `v : Fin (m - j.val) → Bool`. -/
def concatWord {m : ℕ} (j : Fin (m + 1)) (u : Fin j.val → Bool) (v : Fin (m - j.val) → Bool) :
    Fin m → Bool :=
  fun idx =>
    if h : idx.val < j.val then u ⟨idx.val, h⟩
    else v ⟨idx.val - j.val, by have := idx.isLt; omega⟩

/-- Prepend bit `s` to a suffix `v : Fin (m - k.succ.val) → Bool` to obtain a suffix at `k.castSucc`. -/
def prependSuffBit {m : ℕ} (k : Fin m) (s : Bool) (v : Fin (m - k.succ.val) → Bool) :
    Fin (m - k.castSucc.val) → Bool :=
  fun idx =>
    if h : idx.val = 0 then s
    else v ⟨idx.val - 1, by
      have := idx.isLt; simp only [Fin.val_castSucc] at this; simp only [Fin.val_succ]; omega⟩

lemma concatWord_append_prepend {m : ℕ} (k : Fin m) (s : Bool)
    (u : Fin k.castSucc.val → Bool) (v : Fin (m - k.succ.val) → Bool) :
    concatWord k.castSucc u (prependSuffBit k s v) =
      concatWord k.succ (appendPrefixWord u s) v := by
  funext idx
  unfold concatWord prependSuffBit appendPrefixWord
  by_cases h1 : idx.val < k.val
  · have h1s : idx.val < k.succ.val := by simp only [Fin.val_succ]; omega
    simp only [show idx.val < k.castSucc.val from h1, h1s, h1, ↓reduceDIte]
  · by_cases h2 : idx.val = k.val
    · have h1c : ¬ idx.val < k.castSucc.val := by simp only [Fin.val_castSucc]; omega
      have h1s : idx.val < k.succ.val := by simp only [Fin.val_succ]; omega
      have hsub : idx.val - k.castSucc.val = 0 := by simp only [Fin.val_castSucc]; omega
      simp only [h1c, h1s, h1, hsub, ↓reduceDIte]
    · have h1c : ¬ idx.val < k.castSucc.val := by simp only [Fin.val_castSucc]; omega
      have h1s : ¬ idx.val < k.succ.val := by simp only [Fin.val_succ]; omega
      have hsub : idx.val - k.castSucc.val ≠ 0 := by simp only [Fin.val_castSucc]; omega
      simp only [h1c, h1s, hsub, ↓reduceDIte]
      exact congrArg v (Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))

/-- Restrict a full word `w : Fin m → Bool` to its suffix starting at `j`. -/
def restrictSuff {m : ℕ} (w : Fin m → Bool) (j : Fin (m + 1)) : Fin (m - j.val) → Bool :=
  fun idx => w ⟨j.val + idx.val, by have := idx.isLt; have := j.isLt; omega⟩

/-- Prepend the segment `w[i..j)` onto a suffix `v` at cut `j` to get a suffix at cut `i`. -/
def prependSeg {m : ℕ} (w : Fin m → Bool) (i j : Fin (m + 1)) (_hij : i.val ≤ j.val)
    (v : Fin (m - j.val) → Bool) : Fin (m - i.val) → Bool :=
  fun idx =>
    if h : i.val + idx.val < j.val then w ⟨i.val + idx.val, by have := j.isLt; omega⟩
    else v ⟨i.val + idx.val - j.val, by have := idx.isLt; omega⟩

lemma prependSeg_self {m : ℕ} (w : Fin m → Bool) (i : Fin (m + 1))
    (v : Fin (m - i.val) → Bool) :
    prependSeg w i i le_rfl v = v := by
  funext idx; unfold prependSeg
  have hnot : ¬ (i.val + idx.val < i.val) := by omega
  simp only [hnot, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega

lemma prependSeg_step {m : ℕ} (w : Fin m → Bool) (i : Fin (m + 1)) (k : Fin m)
    (hik : i.val ≤ k.castSucc.val) (v : Fin (m - k.succ.val) → Bool) :
    prependSeg w i k.castSucc hik (prependSuffBit k (w k) v) =
      prependSeg w i k.succ (by simp only [Fin.val_castSucc] at hik; simp only [Fin.val_succ]; omega) v := by
  funext idx; unfold prependSeg prependSuffBit
  by_cases h1 : i.val + idx.val < k.val
  · have h1s : i.val + idx.val < k.succ.val := by simp only [Fin.val_succ]; omega
    simp only [show i.val + idx.val < k.castSucc.val from h1, h1s, ↓reduceDIte]
  · by_cases h2 : i.val + idx.val = k.val
    · have h1c : ¬ i.val + idx.val < k.castSucc.val := by simp only [Fin.val_castSucc]; omega
      have h1s : i.val + idx.val < k.succ.val := by simp only [Fin.val_succ]; omega
      have hsub : i.val + idx.val - k.castSucc.val = 0 := by simp only [Fin.val_castSucc]; omega
      simp only [h1c, h1s, hsub, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
    · have h1c : ¬ i.val + idx.val < k.castSucc.val := by simp only [Fin.val_castSucc]; omega
      have h1s : ¬ i.val + idx.val < k.succ.val := by simp only [Fin.val_succ]; omega
      have hsub : i.val + idx.val - k.castSucc.val ≠ 0 := by simp only [Fin.val_castSucc]; omega
      simp only [h1c, h1s, hsub, ↓reduceDIte]
      exact congrArg v (Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))

/-! ### 1b. Abstract Two-Sided Hankel Column-Space Factorization -/

/-- Prefix column index `(a, x, u)` at cut `j : Fin (m + 1)`. -/
abbrev HankelPref (m : ℕ) (X : Type) (j : Fin (m + 1)) : Type :=
  Bool × X × (Fin j.val → Bool)

/-- Suffix row index `(v, b, y)` at cut `j : Fin (m + 1)`. -/
abbrev HankelSuff (m : ℕ) (Y : Type) (j : Fin (m + 1)) : Type :=
  (Fin (m - j.val) → Bool) × Bool × Y

/-- Column of the cut-`j` Hankel matrix indexed by prefix `(a, x, u)`. -/
def hankelCol {K X Y : Type} {m : ℕ}
    (h : Bool × X × (Fin m → Bool) × Bool × Y → K)
    (j : Fin (m + 1)) (pref : HankelPref m X j) : HankelSuff m Y j → K :=
  fun suff => h (pref.1, pref.2.1, concatWord j pref.2.2 suff.1, suff.2.1, suff.2.2)

/-- Cut-`j` Hankel column space `W_j ≤ (HankelSuff m Y j → K)`. -/
def HankelSpace {K X Y : Type} [Field K] {m : ℕ}
    (h : Bool × X × (Fin m → Bool) × Bool × Y → K)
    (j : Fin (m + 1)) : Submodule K (HankelSuff m Y j → K) :=
  Submodule.span K (Set.range (hankelCol h j))

private lemma finrank_span_range_le' {K α E : Type*} [Field K] [Fintype α]
    [AddCommGroup E] [Module K E] [Module.Finite K E] (f : α → E) :
    Module.finrank K (Submodule.span K (Set.range f)) ≤ Fintype.card α := by
  let g : (α → K) →ₗ[K] E :=
    { toFun := fun c => ∑ a : α, c a • f a
      map_add' := fun c₁ c₂ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply] }
  have hSub : Submodule.span K (Set.range f) ≤ LinearMap.range g := by
    classical
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    refine ⟨Pi.single a 1, ?_⟩
    dsimp only [g, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [Pi.single_eq_of_ne hba]
    · intro h; exact absurd (Finset.mem_univ a) h
  calc Module.finrank K (Submodule.span K (Set.range f))
      ≤ Module.finrank K (LinearMap.range g) := Submodule.finrank_mono hSub
    _ ≤ Module.finrank K (α → K) := LinearMap.finrank_range_le g
    _ = Fintype.card α := Module.finrank_fintype_fun_eq_card K

/-- **Exact Cutwise Hankel Rank Bound (`finrank_hankelSpace_le`):**
At every cut `j : Fin (m + 1)`, the Hankel column space has dimension at most
`min (2 ^ (j.val + 1) * |X|) (2 ^ (m - j.val + 1) * |Y|)`. -/
theorem finrank_hankelSpace_le {K X Y : Type} [Field K] [Fintype X] [Fintype Y] {m : ℕ}
    (h : Bool × X × (Fin m → Bool) × Bool × Y → K) (j : Fin (m + 1)) :
    Module.finrank K (HankelSpace h j) ≤
      min (2 ^ (j.val + 1) * Fintype.card X) (2 ^ (m - j.val + 1) * Fintype.card Y) := by
  apply le_min
  · calc Module.finrank K (HankelSpace h j)
        ≤ Fintype.card (HankelPref m X j) := finrank_span_range_le' (hankelCol h j)
      _ = 2 ^ (j.val + 1) * Fintype.card X := by
          simp only [HankelPref, Fintype.card_prod, Fintype.card_bool, Fintype.card_pi,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
  · calc Module.finrank K (HankelSpace h j)
        ≤ Module.finrank K (HankelSuff m Y j → K) := Submodule.finrank_le _
      _ = Fintype.card (HankelSuff m Y j) := Module.finrank_fintype_fun_eq_card K
      _ = 2 ^ (m - j.val + 1) * Fintype.card Y := by
          simp only [HankelSuff, Fintype.card_prod, Fintype.card_bool, Fintype.card_pi,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring

/-- Ambient row-restriction linear map taking suffix rows starting with bit `s` and stripping `s`. -/
def hankelRestrictRow (K Y : Type) [Field K] {m : ℕ} (k : Fin m) (s : Bool) :
    (HankelSuff m Y k.castSucc → K) →ₗ[K] (HankelSuff m Y k.succ → K) where
  toFun f suff := f (prependSuffBit k s suff.1, suff.2.1, suff.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma hankelRestrictRow_col {K X Y : Type} [Field K] {m : ℕ}
    (h : Bool × X × (Fin m → Bool) × Bool × Y → K) (k : Fin m) (s : Bool)
    (pref : HankelPref m X k.castSucc) :
    hankelRestrictRow K Y k s (hankelCol h k.castSucc pref) =
      hankelCol h k.succ (pref.1, pref.2.1, appendPrefixWord pref.2.2 s) := by
  funext suff
  simp only [hankelRestrictRow, LinearMap.coe_mk, AddHom.coe_mk, hankelCol]
  rw [concatWord_append_prepend]

lemma hankelRestrictRow_mem {K X Y : Type} [Field K] {m : ℕ}
    (h : Bool × X × (Fin m → Bool) × Bool × Y → K) (k : Fin m) (s : Bool)
    {f : HankelSuff m Y k.castSucc → K} (hf : f ∈ HankelSpace h k.castSucc) :
    hankelRestrictRow K Y k s f ∈ HankelSpace h k.succ := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨pref, rfl⟩
    rw [hankelRestrictRow_col]
    exact Submodule.subset_span ⟨(pref.1, pref.2.1, appendPrefixWord pref.2.2 s), rfl⟩
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx => rw [map_smul]; exact Submodule.smul_mem _ c ihx

/-- Restricted transition map `HankelSpace h k.castSucc →ₗ[K] HankelSpace h k.succ` for bit `s`. -/
def hankelStep {K X Y : Type} [Field K] {m : ℕ}
    (h : Bool × X × (Fin m → Bool) × Bool × Y → K) (k : Fin m) (s : Bool) :
    HankelSpace h k.castSucc →ₗ[K] HankelSpace h k.succ where
  toFun f := ⟨hankelRestrictRow K Y k s f.val, hankelRestrictRow_mem h k s f.2⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

private def hankelSegAux {K X Y : Type} [Field K] {m : ℕ}
    (h : Bool × X × (Fin m → Bool) × Bool × Y → K) (w : Fin m → Bool)
    (i : Fin (m + 1)) : ∀ (d : ℕ) (j : Fin (m + 1)), i.val + d = j.val →
      HankelSpace h i →ₗ[K] HankelSpace h j
  | 0, j, hd =>
    have hij : i = j := Fin.ext (by omega)
    hij ▸ LinearMap.id
  | d + 1, j, hd =>
    let k : Fin m := ⟨i.val + d, by have := j.isLt; omega⟩
    have hkj : k.succ = j := Fin.ext (by dsimp [k]; omega)
    hkj ▸ (hankelStep h k (w k)).comp (hankelSegAux h w i d k.castSucc rfl)

/-- Ordered composition of `hankelStep` along word `w` from cut `i` to cut `j` (`i ≤ j`). -/
def hankelSeg {K X Y : Type} [Field K] {m : ℕ}
    (h : Bool × X × (Fin m → Bool) × Bool × Y → K) (w : Fin m → Bool)
    (i j : Fin (m + 1)) (hij : i.val ≤ j.val) :
    HankelSpace h i →ₗ[K] HankelSpace h j :=
  hankelSegAux h w i (j.val - i.val) j (by omega)

lemma hankelSeg_apply_val {K X Y : Type} [Field K] {m : ℕ}
    (h : Bool × X × (Fin m → Bool) × Bool × Y → K) (w : Fin m → Bool)
    (i j : Fin (m + 1)) (hij : i.val ≤ j.val)
    (f : HankelSpace h i) (suff : HankelSuff m Y j) :
    (hankelSeg h w i j hij f).val suff = f.val (prependSeg w i j hij suff.1, suff.2.1, suff.2.2) := by
  unfold hankelSeg
  suffices hGen : ∀ (d : ℕ) (j : Fin (m + 1)) (hd : i.val + d = j.val) (hij' : i.val ≤ j.val)
      (suff : HankelSuff m Y j),
      (hankelSegAux h w i d j hd f).val suff =
        f.val (prependSeg w i j hij' suff.1, suff.2.1, suff.2.2) by
    exact hGen (j.val - i.val) j (by omega) hij suff
  intro d; induction d with
  | zero =>
    intro j hd hij' suff
    have hijEq : i = j := Fin.ext (by omega)
    subst hijEq; rw [prependSeg_self]; rfl
  | succ d ih =>
    intro j hd hij' suff
    let k : Fin m := ⟨i.val + d, by have := j.isLt; omega⟩
    have hkj : k.succ = j := Fin.ext (by dsimp [k]; omega)
    have hMain : ∀ (j' : Fin (m + 1)) (hEq : k.succ = j') (hd' : i.val + (d + 1) = j'.val)
        (hij'' : i.val ≤ j'.val) (suff' : HankelSuff m Y j'),
        ((hEq ▸ (hankelStep h k (w k)).comp (hankelSegAux h w i d k.castSucc rfl)) f).val suff' =
          f.val (prependSeg w i j' hij'' suff'.1, suff'.2.1, suff'.2.2) := by
      rintro _ rfl hd' hij'' suff'
      change (hankelSegAux h w i d k.castSucc rfl f).val
        (prependSuffBit k (w k) suff'.1, suff'.2.1, suff'.2.2) = _
      rw [ih k.castSucc rfl (by simp [k]), prependSeg_step]
    exact hMain j hkj hd hij' suff

lemma hankelSeg_self {K X Y : Type} [Field K] {m : ℕ}
    (h : Bool × X × (Fin m → Bool) × Bool × Y → K) (w : Fin m → Bool) (i : Fin (m + 1)) :
    hankelSeg h w i i le_rfl = LinearMap.id := by
  apply LinearMap.ext; intro f; apply Subtype.ext; funext suff
  rw [hankelSeg_apply_val, prependSeg_self]; rfl

lemma hankelSeg_succ {K X Y : Type} [Field K] {m : ℕ}
    (h : Bool × X × (Fin m → Bool) × Bool × Y → K) (w : Fin m → Bool)
    (i : Fin (m + 1)) (k : Fin m) (hik : i.val ≤ k.castSucc.val) :
    hankelSeg h w i k.succ (by simp only [Fin.val_castSucc] at hik; simp only [Fin.val_succ]; omega) =
      (hankelStep h k (w k)).comp (hankelSeg h w i k.castSucc hik) := by
  apply LinearMap.ext; intro f; apply Subtype.ext; funext suff
  rw [hankelSeg_apply_val, LinearMap.comp_apply]
  change _ = (hankelSeg h w i k.castSucc hik f).val (prependSuffBit k (w k) suff.1, suff.2.1, suff.2.2)
  rw [hankelSeg_apply_val, prependSeg_step]

/-- Extensionality on `HankelSpace h j`: two linear maps agree iff they agree on all column generators. -/
lemma hankelSpace_linearMap_ext {K X Y E : Type} [Field K] [AddCommGroup E] [Module K E] {m : ℕ}
    (h : Bool × X × (Fin m → Bool) × Bool × Y → K) (j : Fin (m + 1))
    {f g : HankelSpace h j →ₗ[K] E}
    (hGen : ∀ pref : HankelPref m X j,
      f ⟨hankelCol h j pref, Submodule.subset_span ⟨pref, rfl⟩⟩ =
      g ⟨hankelCol h j pref, Submodule.subset_span ⟨pref, rfl⟩⟩) :
    f = g := by
  apply LinearMap.ext; intro ⟨v, hv⟩
  induction hv using Submodule.span_induction with
  | mem x hx => rcases hx with ⟨pref, rfl⟩; exact hGen pref
  | zero => change f 0 = g 0; rw [map_zero, map_zero]
  | add x y hx hy ihx ihy =>
    change f (⟨x, hx⟩ + ⟨y, hy⟩) = g (⟨x, hx⟩ + ⟨y, hy⟩); rw [map_add, map_add, ihx, ihy]
  | smul c x hx ihx =>
    change f (c • ⟨x, hx⟩) = g (c • ⟨x, hx⟩); rw [map_smul, map_smul, ihx]

/-- Source vector at cut `0` in `HankelSpace h 0`. -/
def hankelSrcVec {K X Y : Type} [Field K] {m : ℕ}
    (h : Bool × X × (Fin m → Bool) × Bool × Y → K) (a : Bool) (x : X) : HankelSpace h 0 :=
  ⟨hankelCol h 0 (a, x, fun idx => Fin.elim0 idx),
    Submodule.subset_span ⟨(a, x, fun idx => Fin.elim0 idx), rfl⟩⟩

/-- Sink readout functional at cut `Fin.last m` on `HankelSpace h (Fin.last m)`. -/
def hankelSnkLin {K X Y : Type} [Field K] {m : ℕ}
    (h : Bool × X × (Fin m → Bool) × Bool × Y → K) (b : Bool) (y : Y) :
    HankelSpace h (Fin.last m) →ₗ[K] K where
  toFun f := f.val (fun idx => Fin.elim0 (by
    have := idx.isLt; simp only [Fin.val_last, Nat.sub_self] at this; exact ⟨idx.val, this⟩), b, y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma hankelSnkLin_seg_apply {K X Y : Type} [Field K] {m : ℕ}
    (h : Bool × X × (Fin m → Bool) × Bool × Y → K) (w : Fin m → Bool)
    (j : Fin (m + 1)) (f : HankelSpace h j) (b : Bool) (y : Y) :
    hankelSnkLin h b y (hankelSeg h w j (Fin.last m) (Nat.lt_succ_iff.mp j.isLt) f) =
      f.val (restrictSuff w j, b, y) := by
  dsimp only [hankelSnkLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hankelSeg_apply_val]
  apply congrArg f.val
  refine Prod.ext (funext fun idx => ?_) rfl
  unfold prependSeg restrictSuff
  have hlt : j.val + idx.val < (Fin.last m).val := by have := idx.isLt; simp only [Fin.val_last]; omega
  simp only [hlt, ↓reduceDIte]

lemma hankel_eval_word {K X Y : Type} [Field K] {m : ℕ}
    (h : Bool × X × (Fin m → Bool) × Bool × Y → K)
    (a : Bool) (x : X) (w : Fin m → Bool) (b : Bool) (y : Y) :
    hankelSnkLin h b y
      (hankelSeg h w 0 (Fin.last m) (Nat.zero_le _) (hankelSrcVec h a x)) =
      h (a, x, w, b, y) := by
  rw [hankelSnkLin_seg_apply]; dsimp only [hankelSrcVec, hankelCol]
  have hEq : concatWord 0 (fun idx => Fin.elim0 idx) (restrictSuff w 0) = w := by
    funext idx; unfold concatWord restrictSuff
    have hnot : ¬ (idx.val < (0 : Fin (m + 1)).val) := by simp
    simp only [hnot, ↓reduceDIte]; congr 1; apply Fin.ext; simp
  rw [hEq]

/-! ### 1c. Two-Sided Hankel Compression of Arbitrary Tensor Networks on `oneLongThetaInc m r` -/

private lemma fin_zero_le' {m : ℕ} (j : Fin (m + 1)) : (0 : Fin (m + 1)).val ≤ j.val :=
  Nat.zero_le j.val

private lemma dotProduct_vecMul_eq_mulVec' {K α β : Type} [Field K] [Fintype α] [Fintype β]
    (v : α → K) (A : Matrix α β K) (u : β → K) :
    dotProduct (v ᵥ* A) u = dotProduct v (A *ᵥ u) := by
  simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private lemma min_cut_exponent_le (m : ℕ) (j : Fin (m + 1)) :
    min (j.val + 1) (m - j.val + 1) ≤ 1 + m / 2 := by
  have hj : j.val ≤ m := Nat.lt_succ_iff.mp j.isLt; omega

private lemma longProd_eq_longSegMat {K : Type} [Field K] {m : ℕ} {W : Fin (m + 1) → Type}
    [∀ k, Fintype (W k)] [∀ k, DecidableEq (W k)]
    (A : Bool → ∀ k : Fin m, Matrix (W k.succ) (W k.castSucc) K)
    (s : Bool) (i j : Fin (m + 1)) (hij : i.val ≤ j.val) :
    longProd (W := W) (A s) i j hij = longSegMat A (fun _ => s) i j hij := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
  induction d generalizing j with
  | zero =>
    have hEq : j = i := Fin.ext (by omega)
    subst hEq; rw [longProd_self, longSegMat_self]
  | succ d ih =>
    have hjPos : 0 < j.val := by omega
    obtain ⟨k, rfl⟩ : ∃ k : Fin m, j = k.succ :=
      ⟨⟨j.val - 1, by have := j.isLt; omega⟩, Fin.ext (by simp; omega)⟩
    have hik : i.val ≤ k.castSucc.val := by simp at hd ⊢; omega
    rw [longProd_succ _ i k hik, longSegMat_succ _ _ i k hik, ih k.castSucc hik (by simp at hd ⊢; omega)]

/-- **HEADLINE THEOREM 1A (`twoSided_longArm_compress`):**
Over **ANY** field `K`, for **ANY** `m, r : ℕ` and **ANY** separate-hub premise family
`P : OneLongSeparateTheta m r` (allowing **ARBITRARY** interior long-arm intervals `P.intervals`!),
every separating pair `(Dom, T₀, T₁)` compresses via cutwise two-sided prefix × continuation
Hankel factorization to a separating pair `(compressedDom Dom W', T'₀, T'₁)` that:
1. Leaves every short wire and every short-arm tensor completely unchanged,
2. Achieves the exact cutwise two-sided rank bound at every cut `j : Fin (m + 1)`:
   `Fintype.card (W' j) ≤ min (2 ^ (j.val + 1) * |GenShortIn Dom|) (2 ^ (m - j.val + 1) * |GenShortOut Dom|)`,
3. Preserves agreement on EVERY premise in `P.toPremSet` (including all interior intervals!), and
4. Preserves BOTH exact world-0 and world-1 full scalar contractions! -/
theorem twoSided_longArm_compress {K : Type} [Field K] {m r : ℕ}
    (P : OneLongSeparateTheta m r)
    (Dom : OneLongLeg m r → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e))
    (hSep : SeparatesOneLong K P Dom T₀ T₁) :
    ∃ (W' : Fin (m + 1) → Type) (_ : ∀ k, Fintype (W' k)) (_ : ∀ k, DecidableEq (W' k))
      (T'₀ T'₁ : ∀ e : OneLongSite m r, HNTensorK K (compressedDom Dom W') (oneLongThetaInc m r e)),
      (∀ j : Fin (m + 1),
        Fintype.card (W' j) ≤
          min (2 ^ (j.val + 1) * Fintype.card (GenShortIn Dom))
              (2 ^ (m - j.val + 1) * Fintype.card (GenShortOut Dom))) ∧
      SeparatesOneLong K P (compressedDom Dom W') T'₀ T'₁ ∧
      evalFullTNK (oneLongThetaInc m r) T'₀ ∅ emptyLegAssign =
        evalFullTNK (oneLongThetaInc m r) T₀ ∅ emptyLegAssign ∧
      evalFullTNK (oneLongThetaInc m r) T'₁ ∅ emptyLegAssign =
        evalFullTNK (oneLongThetaInc m r) T₁ ∅ emptyLegAssign := by
  classical
  let T : Bool → ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e) :=
    fun s => if s then T₁ else T₀
  let W : Fin (m + 1) → Type := fun k => Dom (.longWire k)
  let A : Bool → ∀ k : Fin m, Matrix (W k.succ) (W k.castSucc) K :=
    fun s k => extractLongMat (T s) k
  let h : Bool × GenShortIn Dom × (Fin m → Bool) × Bool × GenShortOut Dom → K :=
    fun ⟨a, x, w, b, y⟩ =>
      dotProduct (extractSnkVec (T b) y)
        (longSegMat A w 0 (Fin.last m) (fin_zero_le' (Fin.last m)) *ᵥ extractSrcVec (T a) x)
  let W' : Fin (m + 1) → Type := fun j => Fin (Module.finrank K (HankelSpace h j))
  let e : ∀ j : Fin (m + 1), HankelSpace h j ≃ₗ[K] (W' j → K) :=
    fun j => (Module.finBasis K (HankelSpace h j)).equivFun
  let matA : Bool → ∀ k : Fin m, Matrix (W' k.succ) (W' k.castSucc) K := fun s k =>
    Matrix.toLin'.symm ((e k.succ).toLinearMap.comp
      ((hankelStep h k s).comp (e k.castSucc).symm.toLinearMap))
  let vecX : Bool → GenShortIn Dom → (W' 0 → K) := fun s p => e 0 (hankelSrcVec h s p)
  let vecY : Bool → GenShortOut Dom → (W' (Fin.last m) → K) := fun s q i =>
    hankelSnkLin h s q ((e (Fin.last m)).symm (Pi.single i 1))
  let T' : Bool → ∀ e : OneLongSite m r, HNTensorK K (compressedDom Dom W') (oneLongThetaInc m r e) :=
    fun s site => match site with
    | .src => fun x =>
        vecX s (fun a => x ⟨.shortIn a, by simp [oneLongThetaInc]⟩)
          (x ⟨.longWire 0, by simp [oneLongThetaInc]⟩)
    | .snk => fun x =>
        vecY s (fun a => x ⟨.shortOut a, by simp [oneLongThetaInc]⟩)
          (x ⟨.longWire (Fin.last m), by simp [oneLongThetaInc]⟩)
    | .long k => fun x =>
        matA s k (x ⟨.longWire k.succ, by simp [oneLongThetaInc]⟩)
          (x ⟨.longWire k.castSucc, by simp [oneLongThetaInc]⟩)
    | .short a => fun x =>
        extractShortMat (T s) a
          (x ⟨.shortOut a, by simp [oneLongThetaInc]⟩)
          (x ⟨.shortIn a, by simp [oneLongThetaInc]⟩)
  have hExtLong : ∀ s, extractLongMat (T' s) = matA s := fun s => funext fun k => by
    ext v u
    have hne : (OneLongLeg.longWire k.succ : OneLongLeg m r) ≠ .longWire k.castSucc := fun hEq => by
      have hv := congrArg (fun l => match l with | .longWire t => t.val | _ => 0) hEq; simp at hv
    simp [extractLongMat, T', mkLongEdgeAssign, hne]
  have hExtShort : ∀ s a, extractShortMat (T' s) a = extractShortMat (T s) a := fun s a => by
    ext y x; simp [extractShortMat, T', mkShortEdgeAssign]
  have hSegLin : ∀ (w : Fin m → Bool) (i j : Fin (m + 1)) (hij : i.val ≤ j.val)
      (v : HankelSpace h i),
      longSegMat matA w i j hij *ᵥ (e i v) = e j (hankelSeg h w i j hij v) := by
    intro w i j hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
    induction d generalizing j with
    | zero =>
      have hEq : j = i := Fin.ext (by omega)
      subst hEq; intro v; rw [longSegMat_self, Matrix.one_mulVec, hankelSeg_self]; rfl
    | succ d ih =>
      intro v
      have hjPos : 0 < j.val := by omega
      obtain ⟨k, rfl⟩ : ∃ k : Fin m, j = k.succ :=
        ⟨⟨j.val - 1, by have := j.isLt; omega⟩, Fin.ext (by simp; omega)⟩
      have hik : i.val ≤ k.castSucc.val := by simp at hd ⊢; omega
      rw [longSegMat_succ matA w i k hik, ← Matrix.mulVec_mulVec,
          ih k.castSucc hik (by simp at hd ⊢; omega) v, ← Matrix.toLin'_apply]
      simp only [matA, LinearEquiv.apply_symm_apply, LinearMap.comp_apply]
      change (e k.succ) (hankelStep h k (w k)
        ((e k.castSucc).symm ((e k.castSucc) (hankelSeg h w i k.castSucc hik v)))) = _
      rw [(e k.castSucc).symm_apply_apply, hankelSeg_succ h w i k hik]; rfl
  have hDotY : ∀ (s : Bool) (q : GenShortOut Dom) (v : HankelSpace h (Fin.last m)),
      dotProduct (vecY s q) (e (Fin.last m) v) = hankelSnkLin h s q v := by
    intro s q v
    have hSum : (∑ i : W' (Fin.last m), (e (Fin.last m) v i) • Pi.single i (1 : K)) =
        e (Fin.last m) v := by
      funext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
      · intro hMem; exact absurd (Finset.mem_univ j) hMem
    calc dotProduct (vecY s q) (e (Fin.last m) v)
        = ∑ i : W' (Fin.last m), (e (Fin.last m) v i) *
            hankelSnkLin h s q ((e (Fin.last m)).symm (Pi.single i 1)) := by
          unfold dotProduct; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = hankelSnkLin h s q ((e (Fin.last m)).symm
            (∑ i : W' (Fin.last m), (e (Fin.last m) v i) • Pi.single i (1 : K))) := by
          simp only [map_sum, map_smul, smul_eq_mul]
      _ = hankelSnkLin h s q v := by rw [hSum, (e (Fin.last m)).symm_apply_apply]
  have hPrefT' : ∀ s j p,
      prefixVec (T' s) j p = e j (hankelSeg h (fun _ => s) 0 j (fin_zero_le' j) (hankelSrcVec h s p)) := by
    intro s j p; unfold prefixVec
    rw [hExtLong s, longProd_eq_longSegMat matA s]
    exact hSegLin (fun _ => s) 0 j (fin_zero_le' j) (hankelSrcVec h s p)
  have hFullEq : ∀ s : Bool,
      evalFullTNK (oneLongThetaInc m r) (T' s) ∅ emptyLegAssign =
        evalFullTNK (oneLongThetaInc m r) (T s) ∅ emptyLegAssign := by
    intro s; rw [eval_fullTN_eq, eval_fullTN_eq]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun a _ => by rw [hExtShort]) ?_
    rw [hPrefT', show extractSnkVec (T' s) q = vecY s q from rfl, hDotY, hankel_eval_word]
    dsimp only [h]; unfold prefixVec
    rw [show extractLongMat (T s) = A s from rfl, longProd_eq_longSegMat A s]
  refine ⟨W', inferInstance, inferInstance, T' false, T' true, ?_, ⟨?_, ?_⟩, hFullEq false, hFullEq true⟩
  · intro j; change Fintype.card (Fin (Module.finrank K (HankelSpace h j))) ≤ _
    rw [Fintype.card_fin]; exact finrank_hankelSpace_le h j
  · intro Scope hScope
    unfold OneLongSeparateTheta.toPremSet at hScope
    rcases Finset.mem_union.mp hScope with h123 | h4
    · rcases Finset.mem_union.mp h123 with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · -- (1) Interior long-arm interval `iv ∈ P.intervals`
          rcases Finset.mem_image.mp h1 with ⟨iv, hiv, rfl⟩
          have hlt := P.intervals_lt iv hiv
          have hBd := boundaryLegs_longInterval (r := r) hlt
          have hOrigIv : longSegMat A (fun _ => false) iv.1 iv.2 (le_of_lt hlt) =
              longSegMat A (fun _ => true) iv.1 iv.2 (le_of_lt hlt) := by
            rw [← longProd_eq_longSegMat A false, ← longProd_eq_longSegMat A true]
            ext v u
            have hMemIv : longIntervalScope (r := r) iv.1 iv.2 ∈ P.toPremSet := by
              unfold OneLongSeparateTheta.toPremSet
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨iv, hiv, rfl⟩)))
            let xOrig : LegAssign Dom {.longWire iv.1, .longWire iv.2} := fun l =>
              if hL : l.val = .longWire iv.1 then cast (congrArg Dom hL.symm) u
              else
                have h2 : l.val = .longWire iv.2 := by
                  have hm := l.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                  exact hm.resolve_left hL
                cast (congrArg Dom h2.symm) v
            have hOrig := congrFun (hSep.1 _ hMemIv) (castLeg hBd.symm xOrig)
            rw [evalSubTNK_congr_set _ _ rfl hBd, evalSubTNK_congr_set _ _ rfl hBd,
                castLeg_castLeg, castLeg_rfl, eval_longInterval_eq T₀ iv.1 iv.2 hlt,
                eval_longInterval_eq T₁ iv.1 iv.2 hlt] at hOrig
            have hne : (OneLongLeg.longWire iv.2 : OneLongLeg m r) ≠ .longWire iv.1 := fun hEq => by
              have hv := congrArg (fun l => match l with | .longWire t => t.val | _ => 0) hEq
              dsimp only at hv; omega
            simpa [A, T, xOrig, hne] using hOrig
          have hSegEq : hankelSeg h (fun _ => false) iv.1 iv.2 (le_of_lt hlt) =
              hankelSeg h (fun _ => true) iv.1 iv.2 (le_of_lt hlt) := by
            apply hankelSpace_linearMap_ext h iv.1; rintro ⟨a, x, u⟩
            apply Subtype.ext; funext ⟨v, b, y⟩
            rw [hankelSeg_apply_val, hankelSeg_apply_val]; dsimp only [hankelCol, h]
            set w0 := concatWord iv.1 u (prependSeg (fun _ => false) iv.1 iv.2 (le_of_lt hlt) v)
            set w1 := concatWord iv.1 u (prependSeg (fun _ => true) iv.1 iv.2 (le_of_lt hlt) v)
            have hSplit : ∀ w : Fin m → Bool, longSegMat A w 0 (Fin.last m) (fin_zero_le' (Fin.last m)) =
                longSegMat A w iv.2 (Fin.last m) (Nat.lt_succ_iff.mp iv.2.isLt) *
                  (longSegMat A w iv.1 iv.2 (le_of_lt hlt) * longSegMat A w 0 iv.1 (fin_zero_le' iv.1)) :=
              fun w => by rw [longSegMat_mul, longSegMat_mul]
            rw [hSplit w0, hSplit w1]
            have hPrefEq := longSegMat_congr_word A w0 w1 0 iv.1 (fin_zero_le' iv.1) fun k _ hk2 => by
              simp [w0, w1, concatWord, hk2]
            have hMid0 := longSegMat_congr_word A w0 (fun _ => false) iv.1 iv.2 (le_of_lt hlt) fun k hk1 hk2 => by
              have hnot : ¬ k.val < iv.1.val := not_lt.mpr hk1
              simp [w0, concatWord, prependSeg, hnot, show iv.1.val + (k.val - iv.1.val) < iv.2.val by omega]
            have hMid1 := longSegMat_congr_word A w1 (fun _ => true) iv.1 iv.2 (le_of_lt hlt) fun k hk1 hk2 => by
              have hnot : ¬ k.val < iv.1.val := not_lt.mpr hk1
              simp [w1, concatWord, prependSeg, hnot, show iv.1.val + (k.val - iv.1.val) < iv.2.val by omega]
            have hSuffEq := longSegMat_congr_word A w0 w1 iv.2 (Fin.last m) (Nat.lt_succ_iff.mp iv.2.isLt) fun k hk1 _ => by
              simp [w0, w1, concatWord, prependSeg, show ¬ k.val < iv.1.val by omega,
                show ¬ iv.1.val + (k.val - iv.1.val) < iv.2.val by omega]
            rw [hPrefEq, hMid0, hMid1, hOrigIv, hSuffEq]
          have hMatIvEq : longSegMat matA (fun _ => false) iv.1 iv.2 (le_of_lt hlt) =
              longSegMat matA (fun _ => true) iv.1 iv.2 (le_of_lt hlt) := by
            apply Matrix.toLin'.injective; apply LinearMap.ext; intro x
            rw [Matrix.toLin'_apply, Matrix.toLin'_apply,
                show x = e iv.1 ((e iv.1).symm x) from ((e iv.1).apply_symm_apply x).symm,
                hSegLin, hSegLin, hSegEq]
          funext x
          rw [evalSubTNK_congr_set _ _ rfl hBd, evalSubTNK_congr_set _ _ rfl hBd,
              eval_longInterval_eq (T' false) iv.1 iv.2 hlt,
              eval_longInterval_eq (T' true) iv.1 iv.2 hlt,
              hExtLong false, hExtLong true,
              longProd_eq_longSegMat matA false, longProd_eq_longSegMat matA true, hMatIvEq]
        · -- (2) Fixed short-arm singleton `{.short a}`
          rcases Finset.mem_image.mp h2 with ⟨a, ha, rfl⟩
          have hMem : ({.short a} : Finset (OneLongSite m r)) ∈ P.toPremSet := by
            unfold OneLongSeparateTheta.toPremSet
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
          have hBd := boundaryLegs_shortSingleton (m := m) a
          funext x
          rw [evalSubTNK_congr_set _ _ rfl hBd, evalSubTNK_congr_set _ _ rfl hBd,
              eval_shortSingleton_eq, eval_shortSingleton_eq, hExtShort, hExtShort]
          let x' := castLeg hBd x
          let xOrig : LegAssign Dom {.shortIn a, .shortOut a} :=
            mkShortEdgeAssign a (x' ⟨.shortIn a, by simp⟩) (x' ⟨.shortOut a, by simp⟩)
          have hOrig := congrFun (hSep.1 _ hMem) (castLeg hBd.symm xOrig)
          rw [evalSubTNK_congr_set _ _ rfl hBd, evalSubTNK_congr_set _ _ rfl hBd,
              castLeg_castLeg, castLeg_rfl, eval_shortSingleton_eq, eval_shortSingleton_eq] at hOrig
          have hIn : xOrig ⟨.shortIn a, by simp⟩ = x' ⟨.shortIn a, by simp⟩ := by simp [xOrig, mkShortEdgeAssign]
          have hOut : xOrig ⟨.shortOut a, by simp⟩ = x' ⟨.shortOut a, by simp⟩ := by simp [xOrig, mkShortEdgeAssign]
          rw [hIn, hOut] at hOrig; exact hOrig
      · -- (3) Source-prefix premise `(j, U) ∈ P.srcPrems`
        rcases Finset.mem_image.mp h3 with ⟨pr, hpr, rfl⟩
        have hMem : srcPrefixScope pr.1 pr.2 ∈ P.toPremSet := by
          unfold OneLongSeparateTheta.toPremSet
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨pr, hpr, rfl⟩))
        have hBd := boundaryLegs_srcPrefix pr.1 pr.2
        funext x
        rw [evalSubTNK_congr_set _ _ rfl hBd, evalSubTNK_congr_set _ _ rfl hBd,
            eval_srcPrefix_eq, eval_srcPrefix_eq]
        let x' := castLeg hBd x
        let bdO : ∀ a : ↥pr.2, Dom (.shortOut a.val) := fun a => x' ⟨.shortOut a.val, by simp [a.2]⟩
        let bdI : ∀ a : ↥(Finset.univ \ pr.2), Dom (.shortIn a.val) :=
          fun a => x' ⟨.shortIn a.val, by simp [Finset.mem_sdiff.mp a.2]⟩
        have hSliceEq : srcSlice T₀ pr.1 pr.2 bdO bdI = srcSlice T₁ pr.1 pr.2 bdO bdI := by
          funext w
          let xOrig : LegAssign Dom (insert (.longWire pr.1) (pr.2.image .shortOut ∪ (Finset.univ \ pr.2).image .shortIn)) :=
            fun l => match hlv : l.val with
              | .longWire k =>
                have hk : k = pr.1 := by
                  have hm := l.2; rw [hlv] at hm
                  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, OneLongLeg.longWire.injEq] at hm
                  rcases hm with hEq | ⟨_, _, hEq⟩ | ⟨_, _, hEq⟩
                  · exact hEq
                  · cases hEq
                  · cases hEq
                cast (congrArg (fun t => Dom (.longWire t)) hk.symm) w
              | .shortOut a => x' ⟨.shortOut a, hlv ▸ l.2⟩
              | .shortIn a => x' ⟨.shortIn a, hlv ▸ l.2⟩
          have hOrig := congrFun (hSep.1 _ hMem) (castLeg hBd.symm xOrig)
          rw [evalSubTNK_congr_set _ _ rfl hBd, evalSubTNK_congr_set _ _ rfl hBd,
              castLeg_castLeg, castLeg_rfl, eval_srcPrefix_eq, eval_srcPrefix_eq] at hOrig
          simpa [xOrig, bdO, bdI] using hOrig
        let pEmb (pU : ∀ a : ↥pr.2, Dom (.shortIn a.val)) : GenShortIn Dom :=
          fun a => if ha : a ∈ pr.2 then pU ⟨a, ha⟩ else bdI ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩
        let vecH (s : Bool) : HankelSpace h pr.1 :=
          ∑ pU : (∀ a : ↥pr.2, Dom (.shortIn a.val)),
            (∏ a : ↥pr.2, extractShortMat (T s) a.val (bdO a) (pU a)) •
              hankelSeg h (fun _ => s) 0 pr.1 (fin_zero_le' pr.1) (hankelSrcVec h s (pEmb pU))
        have hSrcIsE : ∀ s : Bool, srcSlice (T' s) pr.1 pr.2 bdO bdI = e pr.1 (vecH s) := by
          intro s; funext w; dsimp only [vecH]; rw [map_sum, Finset.sum_apply]; unfold srcSlice
          refine Finset.sum_congr rfl fun pU _ => ?_
          rw [map_smul, Pi.smul_apply, smul_eq_mul, hPrefT']
          exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun a _ =>
            congrFun (congrFun (hExtShort s a.val) (bdO a)) (pU a)) rfl
        have hVecHEq : vecH false = vecH true := by
          apply Subtype.ext; funext ⟨v, b, y⟩
          have hEvalSide : ∀ s : Bool,
              (vecH s).val (v, b, y) =
                dotProduct (extractSnkVec (T b) y ᵥ*
                  longSegMat A (concatWord pr.1 (fun _ => false) v) pr.1 (Fin.last m) (Nat.lt_succ_iff.mp pr.1.isLt))
                  (srcSlice (T s) pr.1 pr.2 bdO bdI) := by
            intro s; dsimp only [vecH]; rw [Submodule.coe_sum, Finset.sum_apply]
            have hDotSrc : dotProduct (extractSnkVec (T b) y ᵥ*
                longSegMat A (concatWord pr.1 (fun _ => false) v) pr.1 (Fin.last m) (Nat.lt_succ_iff.mp pr.1.isLt))
                (srcSlice (T s) pr.1 pr.2 bdO bdI) =
              ∑ pU : (∀ a : ↥pr.2, Dom (.shortIn a.val)),
                (∏ a : ↥pr.2, extractShortMat (T s) a.val (bdO a) (pU a)) *
                  dotProduct (extractSnkVec (T b) y ᵥ*
                    longSegMat A (concatWord pr.1 (fun _ => false) v) pr.1 (Fin.last m) (Nat.lt_succ_iff.mp pr.1.isLt))
                    (prefixVec (T s) pr.1 (pEmb pU)) := by
              unfold srcSlice dotProduct; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun pU _ => Finset.sum_congr rfl fun w _ => by
                dsimp only [pEmb]; ring
            rw [hDotSrc]; refine Finset.sum_congr rfl fun pU _ => ?_
            rw [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, hankelSeg_apply_val]
            congr 1; dsimp only [hankelSrcVec, hankelCol, h]
            set ws := concatWord 0 (fun idx => Fin.elim0 idx) (prependSeg (fun _ => s) 0 pr.1 (fin_zero_le' pr.1) v)
            rw [dotProduct_vecMul_eq_mulVec', prefixVec, show extractLongMat (T s) = A s from rfl,
                longProd_eq_longSegMat A s, Matrix.mulVec_mulVec,
                (longSegMat_mul A ws 0 pr.1 (Fin.last m) (fin_zero_le' pr.1) (Nat.lt_succ_iff.mp pr.1.isLt)).symm]
            have hLeft := longSegMat_congr_word A ws (fun _ => s) 0 pr.1 (fin_zero_le' pr.1) fun k _ hk2 => by
              simp [ws, concatWord, prependSeg, hk2]
            have hRight := longSegMat_congr_word A ws (concatWord pr.1 (fun _ => false) v) pr.1 (Fin.last m)
              (Nat.lt_succ_iff.mp pr.1.isLt) fun k hk1 _ => by
              have hnotp : ¬ k.val < pr.1.val := not_lt.mpr hk1
              simp only [ws, concatWord, prependSeg, show ¬ k.val < (0 : Fin (m + 1)).val by simp,
                hnotp, show ¬ (0 : Fin (m + 1)).val + (k.val - (0 : Fin (m + 1)).val) < pr.1.val by simpa using hnotp,
                ↓reduceDIte]
              congr 1; apply Fin.ext; simp
            rw [hLeft, hRight]
          rw [hEvalSide false, hEvalSide true]; exact congrArg _ hSliceEq
        change srcSlice (T' false) pr.1 pr.2 bdO bdI (x' ⟨.longWire pr.1, by simp⟩) =
          srcSlice (T' true) pr.1 pr.2 bdO bdI (x' ⟨.longWire pr.1, by simp⟩)
        rw [hSrcIsE false, hSrcIsE true, hVecHEq]
    · -- (4) Sink-suffix premise `(j, U) ∈ P.snkPrems`
      rcases Finset.mem_image.mp h4 with ⟨pr, hpr, rfl⟩
      have hMem : snkSuffixScope pr.1 pr.2 ∈ P.toPremSet := by
        unfold OneLongSeparateTheta.toPremSet
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨pr, hpr, rfl⟩)
      have hBd := boundaryLegs_snkSuffix pr.1 pr.2
      funext x
      rw [evalSubTNK_congr_set _ _ rfl hBd, evalSubTNK_congr_set _ _ rfl hBd,
          eval_snkSuffix_eq, eval_snkSuffix_eq]
      let x' := castLeg hBd x
      let bdI : ∀ a : ↥pr.2, Dom (.shortIn a.val) := fun a => x' ⟨.shortIn a.val, by simp [a.2]⟩
      let bdO : ∀ a : ↥(Finset.univ \ pr.2), Dom (.shortOut a.val) :=
        fun a => x' ⟨.shortOut a.val, by simp [Finset.mem_sdiff.mp a.2]⟩
      have hSliceEq : snkSlice T₀ pr.1 pr.2 bdI bdO = snkSlice T₁ pr.1 pr.2 bdI bdO := by
        funext w
        let xOrig : LegAssign Dom (insert (.longWire pr.1) (pr.2.image .shortIn ∪ (Finset.univ \ pr.2).image .shortOut)) :=
          fun l => match hlv : l.val with
            | .longWire k =>
              have hk : k = pr.1 := by
                have hm := l.2; rw [hlv] at hm
                simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, OneLongLeg.longWire.injEq] at hm
                rcases hm with hEq | ⟨_, _, hEq⟩ | ⟨_, _, hEq⟩
                · exact hEq
                · cases hEq
                · cases hEq
              cast (congrArg (fun t => Dom (.longWire t)) hk.symm) w
            | .shortIn a => x' ⟨.shortIn a, hlv ▸ l.2⟩
            | .shortOut a => x' ⟨.shortOut a, hlv ▸ l.2⟩
        have hOrig := congrFun (hSep.1 _ hMem) (castLeg hBd.symm xOrig)
        rw [evalSubTNK_congr_set _ _ rfl hBd, evalSubTNK_congr_set _ _ rfl hBd,
            castLeg_castLeg, castLeg_rfl, eval_snkSuffix_eq, eval_snkSuffix_eq] at hOrig
        simpa [xOrig, bdI, bdO] using hOrig
      let qEmb (qU : ∀ a : ↥pr.2, Dom (.shortOut a.val)) : GenShortOut Dom :=
        fun a => if ha : a ∈ pr.2 then qU ⟨a, ha⟩ else bdO ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩
      let covH (s : Bool) : HankelSpace h pr.1 →ₗ[K] K :=
        ∑ qU : (∀ a : ↥pr.2, Dom (.shortOut a.val)),
          (∏ a : ↥pr.2, extractShortMat (T s) a.val (qU a) (bdI a)) •
            (hankelSnkLin h s (qEmb qU)).comp
              (hankelSeg h (fun _ => s) pr.1 (Fin.last m) (Nat.lt_succ_iff.mp pr.1.isLt))
      have hSnkDot : ∀ (s : Bool) (v : HankelSpace h pr.1),
          dotProduct (snkSlice (T' s) pr.1 pr.2 bdI bdO) (e pr.1 v) = covH s v := by
        intro s v; dsimp only [covH]; rw [LinearMap.sum_apply]; unfold snkSlice dotProduct
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun qU _ => ?_
        rw [LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
        have hProdEq : (∏ a : ↥pr.2, extractShortMat (T' s) a.val (qU a) (bdI a)) =
            (∏ a : ↥pr.2, extractShortMat (T s) a.val (qU a) (bdI a)) :=
          Finset.prod_congr rfl fun a _ => congrFun (congrFun (hExtShort s a.val) (qU a)) (bdI a)
        rw [hProdEq]
        have hRew : (∑ i : W' pr.1,
            (∏ a : ↥pr.2, extractShortMat (T s) a.val (qU a) (bdI a)) *
              suffixVec (T' s) pr.1 (qEmb qU) i * e pr.1 v i) =
            (∏ a : ↥pr.2, extractShortMat (T s) a.val (qU a) (bdI a)) *
              dotProduct (suffixVec (T' s) pr.1 (qEmb qU)) (e pr.1 v) := by
          rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hRew]; congr 1; unfold suffixVec
        rw [hExtLong s, longProd_eq_longSegMat matA s, show extractSnkVec (T' s) (qEmb qU) = vecY s (qEmb qU) from rfl,
            dotProduct_vecMul_eq_mulVec', hSegLin, hDotY]
      have hCovEq : covH false = covH true := by
        apply hankelSpace_linearMap_ext h pr.1; rintro ⟨a, x, u⟩
        have hEvalSide : ∀ s : Bool,
            covH s ⟨hankelCol h pr.1 (a, x, u), Submodule.subset_span ⟨(a, x, u), rfl⟩⟩ =
              dotProduct (snkSlice (T s) pr.1 pr.2 bdI bdO)
                (longSegMat A (concatWord pr.1 u (fun _ => false)) 0 pr.1 (fin_zero_le' pr.1) *ᵥ
                  extractSrcVec (T a) x) := by
          intro s; dsimp only [covH]; rw [LinearMap.sum_apply]
          have hDotSnk : dotProduct (snkSlice (T s) pr.1 pr.2 bdI bdO)
              (longSegMat A (concatWord pr.1 u (fun _ => false)) 0 pr.1 (fin_zero_le' pr.1) *ᵥ
                extractSrcVec (T a) x) =
            ∑ qU : (∀ a : ↥pr.2, Dom (.shortOut a.val)),
              (∏ a : ↥pr.2, extractShortMat (T s) a.val (qU a) (bdI a)) *
                dotProduct (suffixVec (T s) pr.1 (qEmb qU))
                  (longSegMat A (concatWord pr.1 u (fun _ => false)) 0 pr.1 (fin_zero_le' pr.1) *ᵥ
                    extractSrcVec (T a) x) := by
            unfold snkSlice dotProduct; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun qU _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by ring
          rw [hDotSnk]; refine Finset.sum_congr rfl fun qU _ => ?_
          rw [LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul, hankelSnkLin_seg_apply]
          congr 1; dsimp only [hankelCol, h]; unfold suffixVec
          rw [show extractLongMat (T s) = A s from rfl, longProd_eq_longSegMat A s,
              dotProduct_vecMul_eq_mulVec', Matrix.mulVec_mulVec]
          set ws := concatWord pr.1 u (restrictSuff (fun _ => s) pr.1)
          rw [(longSegMat_mul A ws 0 pr.1 (Fin.last m) (fin_zero_le' pr.1) (Nat.lt_succ_iff.mp pr.1.isLt)).symm]
          have hLeft := longSegMat_congr_word A ws (concatWord pr.1 u (fun _ => false)) 0 pr.1 (fin_zero_le' pr.1) fun k _ hk2 => by
            simp [ws, concatWord, hk2]
          have hRight := longSegMat_congr_word A ws (fun _ => s) pr.1 (Fin.last m) (Nat.lt_succ_iff.mp pr.1.isLt) fun k hk1 _ => by
            simp [ws, concatWord, restrictSuff, not_lt.mpr hk1]
          rw [hLeft, hRight]
        rw [hEvalSide false, hEvalSide true, show T false = T₀ from rfl, show T true = T₁ from rfl, hSliceEq]
      have hSnkVecEq : snkSlice (T' false) pr.1 pr.2 bdI bdO = snkSlice (T' true) pr.1 pr.2 bdI bdO := by
        funext i
        have hSingle := hSnkDot false ((e pr.1).symm (Pi.single i 1))
        have hSingle' := hSnkDot true ((e pr.1).symm (Pi.single i 1))
        rw [(e pr.1).apply_symm_apply] at hSingle hSingle'
        simp only [dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hSingle hSingle'
        rw [hSingle, hSingle', hCovEq]
      exact congrFun hSnkVecEq (x' ⟨.longWire pr.1, by simp⟩)
  · intro hEq; apply hSep.2; funext x
    have hx : x = emptyLegAssign := funext fun l => (Finset.notMem_empty l.val l.2).elim
    subst hx
    change evalFullTNK (oneLongThetaInc m r) (T false) ∅ emptyLegAssign =
      evalFullTNK (oneLongThetaInc m r) (T true) ∅ emptyLegAssign
    rw [← hFullEq false, ← hFullEq true]; exact congrFun hEq emptyLegAssign

private lemma card_genShortIn_le' {m r : ℕ} {Dom : OneLongLeg m r → Type} [∀ l, Fintype (Dom l)]
    {D : ℕ} (hS : ShortCap Dom D) : Fintype.card (GenShortIn Dom) ≤ D ^ r := by
  rw [Fintype.card_pi]
  calc (∏ a : Fin r, Fintype.card (Dom (.shortIn a)))
      ≤ ∏ _a : Fin r, D := Finset.prod_le_prod (fun a _ => (hS a).1)
    _ = D ^ r := by simp

private lemma card_genShortOut_le' {m r : ℕ} {Dom : OneLongLeg m r → Type} [∀ l, Fintype (Dom l)]
    {D : ℕ} (hS : ShortCap Dom D) : Fintype.card (GenShortOut Dom) ≤ D ^ r := by
  rw [Fintype.card_pi]
  calc (∏ a : Fin r, Fintype.card (Dom (.shortOut a)))
      ≤ ∏ _a : Fin r, D := Finset.prod_le_prod (fun a _ => (hS a).2)
    _ = D ^ r := by simp

/-- **HEADLINE THEOREM 1B (`twoSided_longArm_cutwise_bound`):**
Under `ShortCap Dom D`, two-sided Hankel compression yields a separating pair on `oneLongThetaInc m r`
with arbitrary interior intervals satisfying:
1. Exact cutwise bound `Fintype.card (W' j) ≤ min (2 ^ (j.val + 1) * D ^ r) (2 ^ (m - j.val + 1) * D ^ r)`,
2. Uniform long-wire cap `LongCap (compressedDom Dom W') (2 ^ (1 + m / 2) * D ^ r)`
   (strictly improving the one-sided `2 ^ (m + 1) * D ^ r` bound of `withInterior_longArm_compress_gen`!),
3. `TwinLE K (oneLongThetaInc m r) P.toPremSet (max D (2 ^ (1 + m / 2) * D ^ r))`. -/
theorem twoSided_longArm_cutwise_bound {K : Type} [Field K] {m r D : ℕ}
    (P : OneLongSeparateTheta m r)
    (Dom : OneLongLeg m r → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₀ T₁ : ∀ e : OneLongSite m r, HNTensorK K Dom (oneLongThetaInc m r e))
    (hSep : SeparatesOneLong K P Dom T₀ T₁) (hShort : ShortCap Dom D) :
    ∃ (W' : Fin (m + 1) → Type) (_ : ∀ k, Fintype (W' k)) (_ : ∀ k, DecidableEq (W' k))
      (T'₀ T'₁ : ∀ e : OneLongSite m r, HNTensorK K (compressedDom Dom W') (oneLongThetaInc m r e)),
      ShortCap (compressedDom Dom W') D ∧
      (∀ j : Fin (m + 1),
        Fintype.card (W' j) ≤ min (2 ^ (j.val + 1) * D ^ r) (2 ^ (m - j.val + 1) * D ^ r)) ∧
      LongCap (compressedDom Dom W') (2 ^ (1 + m / 2) * D ^ r) ∧
      SeparatesOneLong K P (compressedDom Dom W') T'₀ T'₁ ∧
      TwinLE K (oneLongThetaInc m r) P.toPremSet (max D (2 ^ (1 + m / 2) * D ^ r)) := by
  rcases twoSided_longArm_compress P Dom T₀ T₁ hSep with
    ⟨W', hFinW, hDecW, T'₀, T'₁, hCut, hSep', _, _⟩
  have hCutD : ∀ j : Fin (m + 1),
      Fintype.card (W' j) ≤ min (2 ^ (j.val + 1) * D ^ r) (2 ^ (m - j.val + 1) * D ^ r) := fun j =>
    le_trans (hCut j) (min_le_min (Nat.mul_le_mul_left _ (card_genShortIn_le' hShort))
      (Nat.mul_le_mul_left _ (card_genShortOut_le' hShort)))
  have hLongCap : LongCap (compressedDom Dom W') (2 ^ (1 + m / 2) * D ^ r) := by
    intro j; change Fintype.card (W' j) ≤ 2 ^ (1 + m / 2) * D ^ r
    have hExp := min_cut_exponent_le m j
    by_cases hle : j.val + 1 ≤ m - j.val + 1
    · exact le_trans (hCutD j) (le_trans (min_le_left _ _)
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))))
    · exact le_trans (hCutD j) (le_trans (min_le_right _ _)
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))))
  have hTwin : TwinLE K (oneLongThetaInc m r) P.toPremSet (max D (2 ^ (1 + m / 2) * D ^ r)) := by
    refine ⟨compressedDom Dom W', inferInstance, inferInstance, ?_, T'₀, T'₁, hSep'.1, hSep'.2⟩
    intro l; cases l with
    | longWire k => exact le_trans (hLongCap k) (le_max_right _ _)
    | shortIn a => exact le_trans (hShort a).1 (le_max_left _ _)
    | shortOut a => exact le_trans (hShort a).2 (le_max_left _ _)
  exact ⟨W', hFinW, hDecW, T'₀, T'₁, hShort, hCutD, hLongCap, hSep', hTwin⟩

open Classical in
/-- Two-sided Hankel realization directly from a `ValidGraphReadout` (replaying `18b-long-arm-replay.py`),
strictly tightening the one-sided bound of `layeredWord_twin_of_readout`. -/
theorem hankel_twin_of_readout {K : Type} [Field K] {m r : ℕ}
    (P : OneLongSeparateTheta m r) (S : ShortPencilShape r) (χ : Fin r → Kˣ)
    (hFixedShort : ∀ a : Fin r, P.fixedShort a = true → S.isFixed a = true)
    {q : WordCtrl m S → K} (hq : ValidGraphReadout P S χ q)
    (hTargetNe : (∑ t : Bool × ShortSrcIdx S × ShortSnkIdx S,
      if IsShortTargetTerm S t.1 t.2.1 t.2.2 then
        (if t.1 then (-1 : K) else 1) * (charPow S χ (shortTargetExp S t.1) : K) *
          q (wordTargetCtrl m S t.1 t.2.1 t.2.2)
      else 0) ≠ 0) :
    ∃ (W' : Fin (m + 1) → Type) (_ : ∀ k, Fintype (W' k)) (_ : ∀ k, DecidableEq (W' k))
      (T'₀ T'₁ : ∀ e : OneLongSite m r, HNTensorK K (layeredDom W' S) (oneLongThetaInc m r e)),
      (∀ j : Fin (m + 1),
        Fintype.card (W' j) ≤
          min (2 ^ (j.val + 1) * Fintype.card (ShortSrcIdx S))
              (2 ^ (m - j.val + 1) * Fintype.card (ShortSnkIdx S))) ∧
      SeparatesOneLong K P (layeredDom W' S) T'₀ T'₁ := by
  rcases layeredWord_twin_of_readout P S χ hFixedShort hq hTargetNe with
    ⟨W, _, _, T₀, T₁, _, hSep⟩
  rcases twoSided_longArm_compress P (layeredDom W S) T₀ T₁ hSep with
    ⟨W', hFinW', hDecW', T'₀, T'₁, hCut, hSep', _, _⟩
  exact ⟨W', hFinW', hDecW', T'₀, T'₁, hCut, hSep'⟩

end TwoSidedHankel

/-! ==========================================================================
## Part 2 — Parametric Short-Pencil Shapes & Signed-Count Equivalence Classes
========================================================================== -/

section ParametricShortPencil

/-- The six Kronecker block kinds on a single short arm (`18b-one-long-arm.md` §1 &
`18b-long-arm-replay.py`). -/
inductive ShortBlockKind : Type
  | fixedId
  | unit
  | inc
  | trans
  | nil
  | revNil
  deriving DecidableEq

private def shortBlockKindEquiv : ShortBlockKind ≃ Fin 6 where
  toFun
    | .fixedId => 0 | .unit => 1 | .inc => 2 | .trans => 3 | .nil => 4 | .revNil => 5
  invFun i := match i.val with
    | 0 => .fixedId | 1 => .unit | 2 => .inc | 3 => .trans | 4 => .nil | _ => .revNil
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeShortBlockKind : Fintype ShortBlockKind :=
  Fintype.ofEquiv (Fin 6) shortBlockKindEquiv.symm

/-- Finite discrete type of Kronecker block kinds across the `r` short arms, with all string
lengths left completely free. -/
abbrev ShortPencilType (r : ℕ) : Type := Fin r → ShortBlockKind

/-- Compatibility of a short-pencil type `τ` with observed fixed-short singletons of `P`. -/
def ShortPencilType.Compatible {m r : ℕ} (P : OneLongSeparateTheta m r) (τ : ShortPencilType r) : Prop :=
  ∀ a : Fin r, P.fixedShort a = true → τ a = .fixedId

instance instDecidableCompatible {m r : ℕ} (P : OneLongSeparateTheta m r) (τ : ShortPencilType r) :
    Decidable (τ.Compatible P) :=
  inferInstanceAs (Decidable (∀ a : Fin r, P.fixedShort a = true → τ a = .fixedId))

/-- Source-side dimension of block kind `k` at free length parameter `L : ℕ` (always `≥ 1`). -/
def shortBlockDimIn (k : ShortBlockKind) (L : ℕ) : ℕ :=
  match k with
  | .fixedId => 1 | .unit => 1 | .inc => L + 1 | .trans => L + 2 | .nil => L + 1 | .revNil => L + 1

/-- Sink-side dimension of block kind `k` at free length parameter `L : ℕ` (always `≥ 1`). -/
def shortBlockDimOut (k : ShortBlockKind) (L : ℕ) : ℕ :=
  match k with
  | .fixedId => 1 | .unit => 1 | .inc => L + 2 | .trans => L + 1 | .nil => L + 1 | .revNil => L + 1

lemma shortBlockDimIn_pos (k : ShortBlockKind) (L : ℕ) : 0 < shortBlockDimIn k L := by
  cases k <;> simp [shortBlockDimIn]

lemma shortBlockDimOut_pos (k : ShortBlockKind) (L : ℕ) : 0 < shortBlockDimOut k L := by
  cases k <;> simp [shortBlockDimOut]

/-- Partial injective shift map of block kind `k` at length parameter `L` in world `b`. -/
def shortBlockMapArm (k : ShortBlockKind) (L : ℕ) (b : Bool)
    (i : Fin (shortBlockDimIn k L)) : Option (Fin (shortBlockDimOut k L)) :=
  match k, b with
  | .fixedId, _ => some i
  | .unit, _ => some i
  | .inc, false => some ⟨i.val, by have := i.isLt; simp [shortBlockDimIn] at this; simp [shortBlockDimOut]; omega⟩
  | .inc, true => some ⟨i.val + 1, by have := i.isLt; simp [shortBlockDimIn] at this; simp [shortBlockDimOut]; omega⟩
  | .trans, false => if h : i.val < L + 1 then some ⟨i.val, h⟩ else none
  | .trans, true =>
      if h : 0 < i.val then
        some ⟨i.val - 1, by have := i.isLt; simp [shortBlockDimIn] at this; simp [shortBlockDimOut]; omega⟩
      else none
  | .nil, false => some i
  | .nil, true => if h : i.val + 1 < L + 1 then some ⟨i.val + 1, h⟩ else none
  | .revNil, false => if h : i.val + 1 < L + 1 then some ⟨i.val + 1, h⟩ else none
  | .revNil, true => some i

lemma shortBlockMapArm_inj (k : ShortBlockKind) (L : ℕ) (b : Bool)
    (i₁ i₂ : Fin (shortBlockDimIn k L)) (j : Fin (shortBlockDimOut k L))
    (h₁ : shortBlockMapArm k L b i₁ = some j) (h₂ : shortBlockMapArm k L b i₂ = some j) :
    i₁ = i₂ := by
  cases k <;> cases b <;> dsimp only [shortBlockMapArm] at h₁ h₂
  · exact Option.some.inj (h₁.trans h₂.symm)
  · exact Option.some.inj (h₁.trans h₂.symm)
  · exact Option.some.inj (h₁.trans h₂.symm)
  · exact Option.some.inj (h₁.trans h₂.symm)
  · apply Fin.ext
    have e1 := congrArg Fin.val (Option.some.inj h₁)
    have e2 := congrArg Fin.val (Option.some.inj h₂)
    dsimp only at e1 e2; omega
  · apply Fin.ext
    have e1 := congrArg Fin.val (Option.some.inj h₁)
    have e2 := congrArg Fin.val (Option.some.inj h₂)
    dsimp only at e1 e2; omega
  · split_ifs at h₁ h₂
    apply Fin.ext
    have e1 := congrArg Fin.val (Option.some.inj h₁)
    have e2 := congrArg Fin.val (Option.some.inj h₂)
    dsimp only at e1 e2; omega
  · split_ifs at h₁ h₂
    apply Fin.ext
    have e1 := congrArg Fin.val (Option.some.inj h₁)
    have e2 := congrArg Fin.val (Option.some.inj h₂)
    dsimp only at e1 e2; omega
  · exact Option.some.inj (h₁.trans h₂.symm)
  · split_ifs at h₁ h₂
    apply Fin.ext
    have e1 := congrArg Fin.val (Option.some.inj h₁)
    have e2 := congrArg Fin.val (Option.some.inj h₂)
    dsimp only at e1 e2; omega
  · split_ifs at h₁ h₂
    apply Fin.ext
    have e1 := congrArg Fin.val (Option.some.inj h₁)
    have e2 := congrArg Fin.val (Option.some.inj h₂)
    dsimp only at e1 e2; omega
  · exact Option.some.inj (h₁.trans h₂.symm)

private lemma shortBlockMapArm_fixed_eq {k : ShortBlockKind} {L : ℕ} (hk : k = .fixedId) :
    shortBlockMapArm k L false = shortBlockMapArm k L true := by
  subst hk; rfl

/-- Concrete `ShortPencilShape r` instantiated from discrete type `τ` and free lengths `len : Fin r → ℕ`. -/
def shortPencilOfType {r : ℕ} (τ : ShortPencilType r) (len : Fin r → ℕ) : ShortPencilShape r where
  InIdx a := Fin (shortBlockDimIn (τ a) (len a))
  OutIdx a := Fin (shortBlockDimOut (τ a) (len a))
  instFinIn _ := inferInstance
  instDecIn _ := inferInstance
  instFinOut _ := inferInstance
  instDecOut _ := inferInstance
  mapArm b a := shortBlockMapArm (τ a) (len a) b
  mapArm_inj b a := shortBlockMapArm_inj (τ a) (len a) b
  isUnit a := decide (τ a = .unit)
  isFixed a := decide (τ a = .fixedId)
  fixed_spec a ha := by
    have hEq : τ a = .fixedId := of_decide_eq_true ha
    exact ⟨by simp [hEq], shortBlockMapArm_fixed_eq hEq⟩

/-- Uniform short-wire dimension cap `2 + max_a len a` for `shortPencilOfType τ len`. -/
def shortBlockCap {r : ℕ} (len : Fin r → ℕ) : ℕ :=
  2 + Finset.univ.sup len

lemma shortPencilOfType_shortCap {m r : ℕ} (τ : ShortPencilType r) (len : Fin r → ℕ)
    (W : Fin (m + 1) → Type) [∀ k, Fintype (W k)] :
    ShortCap (layeredDom W (shortPencilOfType τ len)) (shortBlockCap len) := by
  intro a
  have hle : len a ≤ Finset.univ.sup len := Finset.le_sup (Finset.mem_univ a)
  constructor
  · change Fintype.card (Fin (shortBlockDimIn (τ a) (len a))) ≤ 2 + Finset.univ.sup len
    rw [Fintype.card_fin]; cases τ a <;> simp [shortBlockDimIn] <;> omega
  · change Fintype.card (Fin (shortBlockDimOut (τ a) (len a))) ≤ 2 + Finset.univ.sup len
    rw [Fintype.card_fin]; cases τ a <;> simp [shortBlockDimOut] <;> omega

lemma shortPencilOfType_fixed {m r : ℕ} {P : OneLongSeparateTheta m r} {τ : ShortPencilType r}
    (hComp : τ.Compatible P) (len : Fin r → ℕ) :
    ∀ a : Fin r, P.fixedShort a = true → (shortPencilOfType τ len).isFixed a = true :=
  fun a ha => by simp [shortPencilOfType, hComp a ha]

/-! ### 2b. Equivalence Relation on `WordState` & Parametric Signed-Count Function -/

/-- Reachability equivalence on finite-control states `WordState m S`. -/
def WordEquiv {m r : ℕ} (P : OneLongSeparateTheta m r) (S : ShortPencilShape r)
    (st₁ st₂ : WordState m S) : Prop :=
  Relation.ReflTransGen (WordMove P S) st₁ st₂

lemma wordEquiv_equivalence {m r : ℕ} (P : OneLongSeparateTheta m r) (S : ShortPencilShape r) :
    Equivalence (WordEquiv P S) where
  refl _ := .refl
  symm h := wordMove_reachable_symm h
  trans h₁ h₂ := h₁.trans h₂

open Classical in
/-- Number of live world-`false` (`+1`) target terms in the `WordEquiv`-class of `st`. -/
noncomputable def posClassCount {m r : ℕ} (P : OneLongSeparateTheta m r) (S : ShortPencilShape r)
    (st : WordState m S) : ℕ :=
  (Finset.univ.filter fun pq : ShortSrcIdx S × ShortSnkIdx S =>
    IsLiveWordTerm P S false pq.1 pq.2 ∧ WordEquiv P S st (wordTargetState m S false pq.1 pq.2)).card

open Classical in
/-- Number of live world-`true` (`-1`) target terms in the `WordEquiv`-class of `st`. -/
noncomputable def negClassCount {m r : ℕ} (P : OneLongSeparateTheta m r) (S : ShortPencilShape r)
    (st : WordState m S) : ℕ :=
  (Finset.univ.filter fun pq : ShortSrcIdx S × ShortSnkIdx S =>
    IsLiveWordTerm P S true pq.1 pq.2 ∧ WordEquiv P S st (wordTargetState m S true pq.1 pq.2)).card

/-- Parameter exponent vector `ParamVec r := Fin (2 * r + 1) → ℕ` encoding free string lengths
`0 .. r - 1`, reference world bit `r`, and reference source basis indices `r + 1 .. 2 * r`. -/
abbrev ParamVec (r : ℕ) : Type := Fin (2 * r + 1) → ℕ

/-- Extract the free string-length vector `len : Fin r → ℕ` from a parameter tuple `v`. -/
def paramLen {r : ℕ} (v : ParamVec r) : Fin r → ℕ :=
  fun a => v ⟨a.val, by have := a.isLt; omega⟩

/-- Extract the reference world coordinate from `v`. -/
def paramWorldNat {r : ℕ} (v : ParamVec r) : ℕ :=
  v ⟨r, by omega⟩

/-- Extract the reference source index tuple from `v`. -/
def paramSrcNat {r : ℕ} (v : ParamVec r) : Fin r → ℕ :=
  fun a => v ⟨r + 1 + a.val, by have := a.isLt; omega⟩

/-- Valid reference target decoding predicate on `v : ParamVec r` for type `τ`. -/
def ParamValidTarget {r : ℕ} (τ : ShortPencilType r) (v : ParamVec r)
    (b : Bool) (p : ShortSrcIdx (shortPencilOfType τ (paramLen v)))
    (q : ShortSnkIdx (shortPencilOfType τ (paramLen v))) : Prop :=
  paramWorldNat v = (if b then 1 else 0) ∧
  (∀ a : Fin r, (p a).val = paramSrcNat v a) ∧
  IsShortTargetTerm (shortPencilOfType τ (paramLen v)) b p q

lemma ParamValidTarget.unique {r : ℕ} {τ : ShortPencilType r} {v : ParamVec r}
    {b₁ b₂ : Bool}
    {p₁ p₂ : ShortSrcIdx (shortPencilOfType τ (paramLen v))}
    {q₁ q₂ : ShortSnkIdx (shortPencilOfType τ (paramLen v))}
    (h₁ : ParamValidTarget τ v b₁ p₁ q₁) (h₂ : ParamValidTarget τ v b₂ p₂ q₂) :
    b₁ = b₂ ∧ p₁ = p₂ ∧ q₁ = q₂ := by
  have hb : b₁ = b₂ := by
    have hEq := h₁.1.symm.trans h₂.1
    cases b₁ <;> cases b₂ <;> simp_all
  subst hb
  have hp : p₁ = p₂ := funext fun a => Fin.ext ((h₁.2.1 a).trans (h₂.2.1 a).symm)
  subst hp
  have hq : q₁ = q₂ := funext fun a => Option.some.inj ((h₁.2.2 a).symm.trans (h₂.2.2 a))
  exact ⟨rfl, rfl, hq⟩

open Classical in
/-- Parametric positive fiber count on `ParamVec r` (`0` on invalid or dead references). -/
noncomputable def paramPosCount {m r : ℕ} (P : OneLongSeparateTheta m r)
    (τ : ShortPencilType r) (v : ParamVec r) : ℕ :=
  if h : ∃ b p q, ParamValidTarget τ v b p q ∧
      IsLiveWordTerm P (shortPencilOfType τ (paramLen v)) b p q then
    posClassCount P (shortPencilOfType τ (paramLen v))
      (wordTargetState m (shortPencilOfType τ (paramLen v)) h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose)
  else 0

open Classical in
/-- Parametric negative fiber count on `ParamVec r` (`0` on invalid or dead references). -/
noncomputable def paramNegCount {m r : ℕ} (P : OneLongSeparateTheta m r)
    (τ : ShortPencilType r) (v : ParamVec r) : ℕ :=
  if h : ∃ b p q, ParamValidTarget τ v b p q ∧
      IsLiveWordTerm P (shortPencilOfType τ (paramLen v)) b p q then
    negClassCount P (shortPencilOfType τ (paramLen v))
      (wordTargetState m (shortPencilOfType τ (paramLen v)) h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose)
  else 0

open Classical in
/-- Parametric signed-count series `F_{P,τ} : ParamVec r → ℤ` with free short string lengths
(`18b-one-long-arm.md` §3). -/
noncomputable def paramSignedCount {m r : ℕ} (P : OneLongSeparateTheta m r)
    (τ : ShortPencilType r) (v : ParamVec r) : ℤ :=
  if h : ∃ b p q, ParamValidTarget τ v b p q ∧
      IsLiveWordTerm P (shortPencilOfType τ (paramLen v)) b p q then
    wordSignedCount P (shortPencilOfType τ (paramLen v))
      (wordTargetState m (shortPencilOfType τ (paramLen v)) h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose)
  else 0

lemma wordSignedCount_eq_pos_sub_neg {m r : ℕ} (P : OneLongSeparateTheta m r)
    (S : ShortPencilShape r) (st : WordState m S) :
    wordSignedCount P S st = (posClassCount P S st : ℤ) - (negClassCount P S st : ℤ) := by
  classical
  unfold wordSignedCount posClassCount negClassCount WordEquiv
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hFalse : (∑ x : ShortSrcIdx S × ShortSnkIdx S,
      if IsLiveWordTerm P S false x.1 x.2 ∧
          Relation.ReflTransGen (WordMove P S) st (wordTargetState m S false x.1 x.2) then
        (1 : ℤ) else 0) =
      ((Finset.univ.filter fun pq : ShortSrcIdx S × ShortSnkIdx S =>
        IsLiveWordTerm P S false pq.1 pq.2 ∧
          Relation.ReflTransGen (WordMove P S) st (wordTargetState m S false pq.1 pq.2)).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  have hTrue : (∑ x : ShortSrcIdx S × ShortSnkIdx S,
      if IsLiveWordTerm P S true x.1 x.2 ∧
          Relation.ReflTransGen (WordMove P S) st (wordTargetState m S true x.1 x.2) then
        (-1 : ℤ) else 0) =
      -(((Finset.univ.filter fun pq : ShortSrcIdx S × ShortSnkIdx S =>
        IsLiveWordTerm P S true pq.1 pq.2 ∧
          Relation.ReflTransGen (WordMove P S) st (wordTargetState m S true pq.1 pq.2)).card : ℤ)) := by
    rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  rw [hFalse, hTrue, sub_eq_add_neg]

/-- **HEADLINE THEOREM 2 (`shortPencil_signedCount_class_eq`):**
For any `P : OneLongSeparateTheta m r`, short-pencil shape `S`, and free-length parametric type
`τ : ShortPencilType r`:
1. `WordEquiv P S` is an equivalence relation on `WordState m S`;
2. Equivalent states have identical `posClassCount`, `negClassCount`, and `wordSignedCount`,
   with `wordSignedCount = (posClassCount : ℤ) - (negClassCount : ℤ)`;
3. For every free-length parameter vector `v : ParamVec r`,
   `paramSignedCount P τ v = (paramPosCount P τ v : ℤ) - (paramNegCount P τ v : ℤ)`,
   and `paramSignedCount P τ v ≠ 0` iff `v` decodes to a valid live target term `(b, p, q)` on
   `shortPencilOfType τ (paramLen v)` with nonzero signed class count! -/
theorem shortPencil_signedCount_class_eq {m r : ℕ} (P : OneLongSeparateTheta m r)
    (S : ShortPencilShape r) (τ : ShortPencilType r) :
    Equivalence (WordEquiv P S) ∧
    (∀ st₁ st₂ : WordState m S, WordEquiv P S st₁ st₂ →
      posClassCount P S st₁ = posClassCount P S st₂ ∧
      negClassCount P S st₁ = negClassCount P S st₂ ∧
      wordSignedCount P S st₁ = wordSignedCount P S st₂) ∧
    (∀ v : ParamVec r,
      paramSignedCount P τ v = (paramPosCount P τ v : ℤ) - (paramNegCount P τ v : ℤ)) ∧
    (∀ v : ParamVec r,
      paramSignedCount P τ v ≠ 0 ↔
        ∃ (b : Bool) (p : ShortSrcIdx (shortPencilOfType τ (paramLen v)))
          (q : ShortSnkIdx (shortPencilOfType τ (paramLen v))),
          ParamValidTarget τ v b p q ∧
          IsLiveWordTerm P (shortPencilOfType τ (paramLen v)) b p q ∧
          wordSignedCount P (shortPencilOfType τ (paramLen v))
            (wordTargetState m (shortPencilOfType τ (paramLen v)) b p q) ≠ 0) := by
  classical
  have hEqv := wordEquiv_equivalence P S
  have hClass : ∀ st₁ st₂ : WordState m S, WordEquiv P S st₁ st₂ →
      posClassCount P S st₁ = posClassCount P S st₂ ∧
      negClassCount P S st₁ = negClassCount P S st₂ ∧
      wordSignedCount P S st₁ = wordSignedCount P S st₂ := by
    intro st₁ st₂ h12
    have hPos : posClassCount P S st₁ = posClassCount P S st₂ := by
      unfold posClassCount; congr 1; ext pq; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hL, hR⟩ => ⟨hL, (hEqv.symm h12).trans hR⟩, fun ⟨hL, hR⟩ => ⟨hL, h12.trans hR⟩⟩
    have hNeg : negClassCount P S st₁ = negClassCount P S st₂ := by
      unfold negClassCount; congr 1; ext pq; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hL, hR⟩ => ⟨hL, (hEqv.symm h12).trans hR⟩, fun ⟨hL, hR⟩ => ⟨hL, h12.trans hR⟩⟩
    exact ⟨hPos, hNeg, by rw [wordSignedCount_eq_pos_sub_neg, wordSignedCount_eq_pos_sub_neg, hPos, hNeg]⟩
  refine ⟨hEqv, hClass, ?_, ?_⟩
  · intro v; unfold paramSignedCount paramPosCount paramNegCount
    split_ifs with h
    · exact wordSignedCount_eq_pos_sub_neg P (shortPencilOfType τ (paramLen v)) _
    · simp
  · intro v; unfold paramSignedCount
    split_ifs with h
    · constructor
      · intro hNe
        exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
          h.choose_spec.choose_spec.choose_spec.1, h.choose_spec.choose_spec.choose_spec.2, hNe⟩
      · rintro ⟨b, p, q, hV, _, hNe⟩
        rcases hV.unique h.choose_spec.choose_spec.choose_spec.1 with ⟨rfl, rfl, rfl⟩; exact hNe
    · exact ⟨fun h0 => absurd rfl h0, fun ⟨b, p, q, hV, hL, _⟩ => absurd ⟨b, p, q, hV, hL⟩ h⟩

end ParametricShortPencil

/-! ==========================================================================
## Part 3 — Rational Generating Functions, Graded-Lex Least Monomial & Twin Realization
========================================================================== -/

section RationalGenFun

/-- Multivariate exponent vector `Exp d := Fin d → ℕ`. -/
abbrev Exp (d : ℕ) : Type := Fin d → ℕ

/-- Total degree of an exponent vector. -/
def expDeg {d : ℕ} (α : Exp d) : ℕ := ∑ i : Fin d, α i

/-- Strict lexicographic order on `Exp d`. -/
def expLexLt {d : ℕ} (α β : Exp d) : Prop :=
  ∃ i : Fin d, (∀ j : Fin d, j.val < i.val → α j = β j) ∧ α i < β i

instance instDecidableExpLexLt {d : ℕ} (α β : Exp d) : Decidable (expLexLt α β) :=
  inferInstanceAs (Decidable (∃ i : Fin d, (∀ j : Fin d, j.val < i.val → α j = β j) ∧ α i < β i))

/-- Graded lexicographic strict total order (`grLexLt`) on `Exp d`. -/
def grLexLt {d : ℕ} (α β : Exp d) : Prop :=
  expDeg α < expDeg β ∨ (expDeg α = expDeg β ∧ expLexLt α β)

instance instDecidableGrLexLt {d : ℕ} (α β : Exp d) : Decidable (grLexLt α β) :=
  inferInstanceAs (Decidable (expDeg α < expDeg β ∨ (expDeg α = expDeg β ∧ expLexLt α β)))

lemma expLexLt_irrefl {d : ℕ} (α : Exp d) : ¬ expLexLt α α := by
  rintro ⟨_, _, hlt⟩; exact Nat.lt_irrefl _ hlt

lemma expLexLt_trans {d : ℕ} {α β γ : Exp d} (h₁ : expLexLt α β) (h₂ : expLexLt β γ) :
    expLexLt α γ := by
  rcases h₁ with ⟨i₁, heq₁, hlt₁⟩; rcases h₂ with ⟨i₂, heq₂, hlt₂⟩
  rcases lt_trichotomy i₁.val i₂.val with hlt | heq | hgt
  · refine ⟨i₁, fun j hj => (heq₁ j hj).trans (heq₂ j (lt_trans hj hlt)), ?_⟩
    rw [← heq₂ i₁ hlt]; exact hlt₁
  · have hi : i₁ = i₂ := Fin.ext heq; subst hi
    exact ⟨i₁, fun j hj => (heq₁ j hj).trans (heq₂ j hj), lt_trans hlt₁ hlt₂⟩
  · refine ⟨i₂, fun j hj => (heq₁ j (lt_trans hj hgt)).trans (heq₂ j hj), ?_⟩
    rw [heq₁ i₂ hgt]; exact hlt₂

lemma expLexLt_trichotomy {d : ℕ} (α β : Exp d) :
    expLexLt α β ∨ α = β ∨ expLexLt β α := by
  by_cases hEq : α = β
  · exact Or.inr (Or.inl hEq)
  · have hEx : ∃ n : ℕ, ∃ hn : n < d, α ⟨n, hn⟩ ≠ β ⟨n, hn⟩ := by
      by_contra hall; push Not at hall; exact hEq (funext fun i => hall i.val i.isLt)
    let n₀ := Nat.find hEx
    rcases Nat.find_spec hEx with ⟨hn₀, hne₀⟩
    have hPrev : ∀ j : Fin d, j.val < n₀ → α j = β j := fun j hj => by
      by_contra hne; exact Nat.find_min hEx hj ⟨j.isLt, hne⟩
    rcases lt_or_gt_of_ne hne₀ with hlt | hgt
    · exact Or.inl ⟨⟨n₀, hn₀⟩, hPrev, hlt⟩
    · exact Or.inr (Or.inr ⟨⟨n₀, hn₀⟩, fun j hj => (hPrev j hj).symm, hgt⟩)

lemma grLexLt_irrefl {d : ℕ} (α : Exp d) : ¬ grLexLt α α := by
  rintro (h | ⟨_, h⟩)
  · exact Nat.lt_irrefl _ h
  · exact expLexLt_irrefl α h

lemma grLexLt_trans {d : ℕ} {α β γ : Exp d} (h₁ : grLexLt α β) (h₂ : grLexLt β γ) :
    grLexLt α γ := by
  rcases h₁ with h1 | ⟨e1, l1⟩ <;> rcases h₂ with h2 | ⟨e2, l2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, expLexLt_trans l1 l2⟩

lemma grLexLt_trichotomy {d : ℕ} (α β : Exp d) :
    grLexLt α β ∨ α = β ∨ grLexLt β α := by
  rcases lt_trichotomy (expDeg α) (expDeg β) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases expLexLt_trichotomy α β with l1 | rfl | l2
    · exact Or.inl (Or.inr ⟨heq, l1⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, l2⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

lemma grLexLt_of_le_ne {d : ℕ} {β α : Exp d} (hle : ∀ i : Fin d, β i ≤ α i) (hne : β ≠ α) :
    grLexLt β α := by
  left
  have hEx : ∃ i : Fin d, β i < α i := by
    by_contra hall; push Not at hall
    exact hne (funext fun i => le_antisymm (hle i) (hall i))
  rcases hEx with ⟨i₀, hi₀⟩
  exact Finset.sum_lt_sum (fun i _ => hle i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩

/-- Computable graded-lexicographic minimum of a list of exponent vectors. -/
def grLexMinAux {d : ℕ} : List (Exp d) → Option (Exp d)
  | [] => none
  | a :: l =>
    match grLexMinAux l with
    | none => some a
    | some b => if grLexLt a b then some a else some b

lemma grLexMinAux_spec {d : ℕ} : ∀ (l : List (Exp d)) (a : Exp d),
    grLexMinAux l = some a → a ∈ l ∧ ∀ x ∈ l, x = a ∨ grLexLt a x := by
  intro l; induction l with
  | nil => intro a h; cases h
  | cons hd tl ih =>
    intro a h; dsimp only [grLexMinAux] at h
    cases htl : grLexMinAux tl with
    | none =>
      rw [htl] at h; cases Option.some.inj h
      have hNil : tl = [] := by
        cases tl with
        | nil => rfl
        | cons b bs =>
          dsimp only [grLexMinAux] at htl
          cases hbs : grLexMinAux bs with
          | none => rw [hbs] at htl; cases htl
          | some c => rw [hbs] at htl; dsimp only at htl; split_ifs at htl
      subst hNil; exact ⟨by simp, fun x hx => Or.inl (by simpa using hx)⟩
    | some b =>
      rw [htl] at h; dsimp only at h; rcases ih b htl with ⟨hbMem, hbMin⟩
      by_cases hlt : grLexLt hd b
      · simp only [hlt, ↓reduceIte] at h; cases Option.some.inj h
        refine ⟨by simp, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxtl
        · exact Or.inl rfl
        · rcases hbMin x hxtl with rfl | hbx
          · exact Or.inr hlt
          · exact Or.inr (grLexLt_trans hlt hbx)
      · simp only [hlt, ↓reduceIte] at h; cases Option.some.inj h
        refine ⟨List.mem_cons_of_mem hd hbMem, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxtl
        · rcases grLexLt_trichotomy x a with h1 | rfl | h2
          · exact absurd h1 hlt
          · exact Or.inl rfl
          · exact Or.inr h2
        · exact hbMin x hxtl

lemma grLexMinAux_some_of_ne_nil {d : ℕ} : ∀ {l : List (Exp d)}, l ≠ [] →
    ∃ a, grLexMinAux l = some a := by
  intro l; induction l with
  | nil => intro h; exact absurd rfl h
  | cons hd tl _ =>
    intro _; dsimp only [grLexMinAux]
    cases grLexMinAux tl with
    | none => exact ⟨hd, rfl⟩
    | some b => by_cases h : grLexLt hd b <;> simp [h]

/-- Finite box `{β : Exp d | ∀ i, β i ≤ α i}` as an explicit `Finset`. -/
def subBox {d : ℕ} (α : Exp d) : Finset (Exp d) :=
  (Finset.univ : Finset (∀ i : Fin d, Fin (α i + 1))).image (fun f i => (f i).val)

lemma mem_subBox_iff {d : ℕ} {α β : Exp d} :
    β ∈ subBox α ↔ ∀ i : Fin d, β i ≤ α i := by
  unfold subBox; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨f, hf⟩ i => hf ▸ Nat.lt_succ_iff.mp (f i).isLt,
         fun hle => ⟨fun i => ⟨β i, Nat.lt_succ_of_le (hle i)⟩, rfl⟩⟩

/-- Any nonempty predicate on `Exp d` has a unique `grLexLt`-minimal element. -/
theorem exists_grLex_min {d : ℕ} {Q : Exp d → Prop} (hEx : ∃ α, Q α) :
    ∃ α₀, Q α₀ ∧ ∀ β, Q β → β = α₀ ∨ grLexLt α₀ β := by
  classical
  have hDegEx : ∃ k : ℕ, ∃ α : Exp d, expDeg α = k ∧ Q α := by
    rcases hEx with ⟨α, hα⟩; exact ⟨expDeg α, α, rfl, hα⟩
  let D := Nat.find hDegEx
  rcases Nat.find_spec hDegEx with ⟨αD, hαDDeg, hαDQ⟩
  let S : Finset (Exp d) := (subBox (fun _ => D)).filter (fun β => expDeg β = D ∧ Q β)
  have hMemS : αD ∈ S := Finset.mem_filter.mpr
    ⟨mem_subBox_iff.mpr fun i =>
        le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (le_of_eq hαDDeg),
      hαDDeg, hαDQ⟩
  have hNeNil : S.toList ≠ [] := fun hNil => by
    have hIn : αD ∈ S.toList := Finset.mem_toList.mpr hMemS; rw [hNil] at hIn; cases hIn
  rcases grLexMinAux_some_of_ne_nil hNeNil with ⟨α₀, hMin⟩
  rcases grLexMinAux_spec S.toList α₀ hMin with ⟨hα₀L, hα₀Min⟩
  rcases Finset.mem_filter.mp (Finset.mem_toList.mp hα₀L) with ⟨_, _, hα₀Q⟩
  refine ⟨α₀, hα₀Q, fun β hβQ => ?_⟩
  have hDle : D ≤ expDeg β := Nat.find_min' hDegEx ⟨β, rfl, hβQ⟩
  by_cases hDegEq : expDeg β = D
  · have hβS : β ∈ S := Finset.mem_filter.mpr
      ⟨mem_subBox_iff.mpr fun i =>
          le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (le_of_eq hDegEq),
        hDegEq, hβQ⟩
    exact hα₀Min β (Finset.mem_toList.mpr hβS)
  · exact Or.inr (Or.inl (by omega))

/-! ### 3b. Multivariate Formal Power Series, Geometric Denominators & Least-Monomial Theorem -/

/-- Multivariate formal power series `∑_{α ∈ ℕ^d} F(α) T^α` over `ℤ`. -/
abbrev MvSeries (d : ℕ) : Type := Exp d → ℤ

/-- Cauchy product `(F · Q)(α) = ∑_{β ≤ α} F(β) * Q(α - β)` on `MvSeries d`. -/
def seriesMul {d : ℕ} (F Q : MvSeries d) : MvSeries d :=
  fun α => ∑ β ∈ subBox α, F β * Q (fun i => α i - β i)

/-- Multiplicative identity series `1`. -/
def seriesOne {d : ℕ} : MvSeries d := fun α => if α = 0 then 1 else 0

/-- Geometric factor `1 - T^u` for a period vector `u : Exp d`. -/
def oneMinusMonomial {d : ℕ} (u : Exp d) : MvSeries d :=
  fun α => (if α = 0 then 1 else 0) - (if α = u then 1 else 0)

/-- Finite geometric denominator `Q(T) = ∏_{u ∈ us} (1 - T^u)`. -/
def geomDenom {d : ℕ} (us : List (Exp d)) : MvSeries d :=
  us.foldr (fun u acc => seriesMul (oneMinusMonomial u) acc) seriesOne

lemma seriesMul_zero {d : ℕ} (F Q : MvSeries d) : seriesMul F Q 0 = F 0 * Q 0 := by
  unfold seriesMul
  have hSub0 : subBox (0 : Exp d) = {0} := by
    ext β; rw [mem_subBox_iff, Finset.mem_singleton]
    exact ⟨fun h => funext fun i => Nat.eq_zero_of_le_zero (h i), fun h => h ▸ fun _ => le_rfl⟩
  rw [hSub0, Finset.sum_singleton]
  exact congrArg (F 0 * Q ·) (funext fun _ => rfl)

lemma geomDenom_zero {d : ℕ} (us : List (Exp d)) (hne : ∀ u ∈ us, u ≠ 0) :
    geomDenom us 0 = 1 := by
  induction us with
  | nil => simp [geomDenom, seriesOne]
  | cons u tl ih =>
    change seriesMul (oneMinusMonomial u) (geomDenom tl) 0 = 1
    rw [seriesMul_zero, ih (fun v hv => hne v (List.mem_cons_of_mem u hv))]
    have hu0 : (0 : Exp d) ≠ u := Ne.symm (hne u List.mem_cons_self)
    simp [oneMinusMonomial, hu0]

/-- **HEADLINE LEMMA (`initialMonomial_fraction`):**
For any formal power series identity `seriesMul F Q = N` with unit constant term `Q 0 = 1`:
1. If `N = 0` identically, then `F = 0` identically;
2. For any `grLexLt`-minimal nonzero monomial `α_*` of `N`, `F` vanishes strictly below `α_*`
   and agrees EXACTLY with `N` at `α_*`: `F α_* = N α_* ≠ 0`! -/
theorem initialMonomial_fraction {d : ℕ} {F Q N : MvSeries d}
    (hMul : seriesMul F Q = N) (hQ0 : Q 0 = 1) :
    ((∀ α, N α = 0) → ∀ α, F α = 0) ∧
    (∀ αStar : Exp d, N αStar ≠ 0 → (∀ β, grLexLt β αStar → N β = 0) →
      (∀ β, grLexLt β αStar → F β = 0) ∧ F αStar = N αStar) := by
  have hEvalZeroBelow : ∀ α : Exp d, (∀ γ, grLexLt γ α → F γ = 0) → N α = F α := by
    intro α hBelow; rw [← hMul]; unfold seriesMul
    rw [Finset.sum_eq_single α]
    · have hSub : (fun i : Fin d => α i - α i) = 0 := funext fun i => Nat.sub_self (α i)
      rw [hSub, hQ0, mul_one]
    · intro β hβ hne
      rw [hBelow β (grLexLt_of_le_ne (mem_subBox_iff.mp hβ) hne), zero_mul]
    · intro hNot; exact absurd (mem_subBox_iff.mpr fun _ => le_rfl) hNot
  constructor
  · intro hN0; by_contra hNot0; push Not at hNot0
    rcases exists_grLex_min hNot0 with ⟨α₀, hFα₀, hMin⟩
    have hBelow : ∀ γ, grLexLt γ α₀ → F γ = 0 := fun γ hlt => by
      by_contra hFγ
      rcases hMin γ hFγ with rfl | hgt
      · exact grLexLt_irrefl _ hlt
      · exact grLexLt_irrefl _ (grLexLt_trans hlt hgt)
    have hEq := hEvalZeroBelow α₀ hBelow
    rw [hN0 α₀] at hEq; exact hFα₀ hEq.symm
  · intro αStar _ hNBelow
    have hFBelow : ∀ β, grLexLt β αStar → F β = 0 := by
      by_contra hEx; push Not at hEx
      rcases exists_grLex_min hEx with ⟨β₀, ⟨hβ₀Lt, hFβ₀⟩, hMin⟩
      have hBelowβ₀ : ∀ γ, grLexLt γ β₀ → F γ = 0 := fun γ hlt => by
        by_contra hFγ
        rcases hMin γ ⟨grLexLt_trans hlt hβ₀Lt, hFγ⟩ with rfl | hgt
        · exact grLexLt_irrefl _ hlt
        · exact grLexLt_irrefl _ (grLexLt_trans hlt hgt)
      have hEq := hEvalZeroBelow β₀ hBelowβ₀
      rw [hNBelow β₀ hβ₀Lt] at hEq; exact hFβ₀ hEq.symm
    exact ⟨hFBelow, (hEvalZeroBelow αStar hFBelow).symm⟩

/-! ### 3c. Finite-Support Numerator Polynomials, Rational Representations & Twin Extraction -/

/-- A multivariate integer polynomial represented by a finite support list `supp` and coefficients. -/
structure MvPolySupport (d : ℕ) where
  supp : List (Exp d)
  coeff : Exp d → ℤ
  coeff_eq_zero_of_notMem : ∀ α, α ∉ supp → coeff α = 0

/-- Computable zero-test for a finite-support integer polynomial `N`. -/
def MvPolySupport.isZero {d : ℕ} (N : MvPolySupport d) : Bool :=
  decide (∀ α ∈ N.supp, N.coeff α = 0)

lemma MvPolySupport.isZero_iff {d : ℕ} (N : MvPolySupport d) :
    N.isZero = true ↔ ∀ α : Exp d, N.coeff α = 0 := by
  unfold MvPolySupport.isZero; rw [decide_eq_true_iff]
  exact ⟨fun h α => if hMem : α ∈ N.supp then h α hMem else N.coeff_eq_zero_of_notMem α hMem,
         fun h α _ => h α⟩

/-- Computable `grLexLt`-minimal nonzero monomial of `N : MvPolySupport d` (`none` iff `N.isZero`). -/
def MvPolySupport.leastMonomial {d : ℕ} (N : MvPolySupport d) : Option (Exp d) :=
  grLexMinAux (N.supp.filter (fun α => decide (N.coeff α ≠ 0)))

lemma MvPolySupport.leastMonomial_of_isZero_false {d : ℕ} (N : MvPolySupport d)
    (hNz : N.isZero = false) :
    ∃ αStar : Exp d,
      N.leastMonomial = some αStar ∧
      N.coeff αStar ≠ 0 ∧
      ∀ β : Exp d, grLexLt β αStar → N.coeff β = 0 := by
  have hEx : ∃ α ∈ N.supp, N.coeff α ≠ 0 := by
    by_contra hall; push Not at hall
    have hT : N.isZero = true := (N.isZero_iff).mpr fun α =>
      if hMem : α ∈ N.supp then hall α hMem else N.coeff_eq_zero_of_notMem α hMem
    rw [hT] at hNz; cases hNz
  rcases hEx with ⟨α₁, hα₁Supp, hα₁Ne⟩
  let S := N.supp.filter (fun α => decide (N.coeff α ≠ 0))
  have hNeNil : S ≠ [] := fun hNil => by
    have hIn : α₁ ∈ S := List.mem_filter.mpr ⟨hα₁Supp, decide_eq_true_iff.mpr hα₁Ne⟩
    rw [hNil] at hIn; cases hIn
  rcases grLexMinAux_some_of_ne_nil hNeNil with ⟨αStar, hMin⟩
  rcases grLexMinAux_spec S αStar hMin with ⟨hStarL, hStarMin⟩
  have hStarNe : N.coeff αStar ≠ 0 := decide_eq_true_iff.mp (List.mem_filter.mp hStarL).2
  refine ⟨αStar, hMin, hStarNe, fun β hlt => ?_⟩
  by_contra hβNe
  have hβSupp : β ∈ N.supp := by by_contra hNot; exact hβNe (N.coeff_eq_zero_of_notMem β hNot)
  have hβL : β ∈ S := List.mem_filter.mpr ⟨hβSupp, decide_eq_true_iff.mpr hβNe⟩
  rcases hStarMin β hβL with rfl | hgt
  · exact grLexLt_irrefl _ hlt
  · exact grLexLt_irrefl _ (grLexLt_trans hlt hgt)

/-- Rational generating-function representation `F(T) = N(T) / ∏_{u ∈ periods} (1 - T^u)` with
nonzero periods `u ≠ 0` (so `Q(0) = 1`). -/
structure RatGenFunRep {d : ℕ} (F : MvSeries d) where
  num : MvPolySupport d
  periods : List (Exp d)
  periods_ne_zero : ∀ u ∈ periods, u ≠ 0
  mul_eq : seriesMul F (geomDenom periods) = num.coeff

/-- **HEADLINE THEOREM 3A (`genFun_nonzeroNumerator_implies_failingShape`):**
Given any rational generating-function representation `rep : RatGenFunRep (paramSignedCount P τ)`
with nonzero numerator `rep.num.isZero = false`, its computable `grLexLt`-minimal monomial
`vStar` is an **ACTUAL** valid imbalance (`paramSignedCount P τ vStar = rep.num.coeff vStar ≠ 0`),
yielding an explicit finite failing short-pencil shape `S_* = shortPencilOfType τ (paramLen vStar)`
with short-wire cap `≤ shortBlockCap (paramLen vStar)` and live unbalanced target term! -/
theorem genFun_nonzeroNumerator_implies_failingShape {m r : ℕ}
    (P : OneLongSeparateTheta m r) (τ : ShortPencilType r)
    (rep : RatGenFunRep (paramSignedCount P τ))
    (hNz : rep.num.isZero = false) :
    ∃ vStar : ParamVec r,
      rep.num.leastMonomial = some vStar ∧
      paramSignedCount P τ vStar = rep.num.coeff vStar ∧
      paramSignedCount P τ vStar ≠ 0 ∧
      ∃ (bStar : Bool)
        (pStar : ShortSrcIdx (shortPencilOfType τ (paramLen vStar)))
        (qStar : ShortSnkIdx (shortPencilOfType τ (paramLen vStar))),
        ParamValidTarget τ vStar bStar pStar qStar ∧
        IsLiveWordTerm P (shortPencilOfType τ (paramLen vStar)) bStar pStar qStar ∧
        wordSignedCount P (shortPencilOfType τ (paramLen vStar))
          (wordTargetState m (shortPencilOfType τ (paramLen vStar)) bStar pStar qStar) ≠ 0 := by
  rcases rep.num.leastMonomial_of_isZero_false hNz with ⟨vStar, hLeast, hCoeffNe, hBelow⟩
  have hQ0 : geomDenom rep.periods 0 = 1 := geomDenom_zero rep.periods rep.periods_ne_zero
  have hEq : paramSignedCount P τ vStar = rep.num.coeff vStar :=
    ((initialMonomial_fraction rep.mul_eq hQ0).2 vStar hCoeffNe hBelow).2
  have hFNe : paramSignedCount P τ vStar ≠ 0 := hEq.symm ▸ hCoeffNe
  rcases ((shortPencil_signedCount_class_eq P (shortPencilOfType τ (paramLen vStar)) τ).2.2.2 vStar).mp hFNe with
    ⟨bStar, pStar, qStar, hValid, hLive, hCountNe⟩
  exact ⟨vStar, hLeast, hEq, hFNe, bStar, pStar, qStar, hValid, hLive, hCountNe⟩

/-- **HEADLINE THEOREM 3B (`oneLong_nonzeroImbalance_realizes_twin`):**
Whenever a compatible short-pencil type `τ` has a nonzero parametric imbalance
`paramSignedCount P τ vStar ≠ 0` (in particular, whenever `genFun_nonzeroNumerator_implies_failingShape`
extracts `vStar` from a nonzero generating-function numerator), with `D_* := shortBlockCap (paramLen vStar)`:
1. Over **ANY** algebraically closed characteristic-0 field `K` (e.g. `ℂ` or `AlgebraicClosure ℚ`),
   there exists a separating twin on `oneLongThetaInc m r` with:
   - short wire cap `ShortCap ... D_*`,
   - exact cutwise two-sided compressed long-wire widths
     `Fintype.card (W' j) ≤ min (2 ^ (j.val + 1) * D_* ^ r) (2 ^ (m - j.val + 1) * D_* ^ r)`,
   - uniform long-wire cap `2 ^ (1 + m / 2) * D_* ^ r`, and
   - `TwinLE K (oneLongThetaInc m r) P.toPremSet (max D_* (2 ^ (1 + m / 2) * D_* ^ r))`;
2. Over `ℚ` (and hence over **EVERY** characteristic-0 field `K₀`, including `ℝ` and `ℂ`),
   there exists an explicit rational `{0, 1}` separating twin, witnessing
   `¬ HyperTNEntailsK ℚ (oneLongThetaInc m r) (exactPremSet _ P.toPremSet)`! -/
theorem oneLong_nonzeroImbalance_realizes_twin {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {m r : ℕ} (P : OneLongSeparateTheta m r) (τ : ShortPencilType r)
    (hComp : τ.Compatible P) (vStar : ParamVec r)
    (hNe : paramSignedCount P τ vStar ≠ 0) :
    let S := shortPencilOfType τ (paramLen vStar)
    let D := shortBlockCap (paramLen vStar)
    (∃ (W' : Fin (m + 1) → Type) (_ : ∀ k, Fintype (W' k)) (_ : ∀ k, DecidableEq (W' k))
        (T'₀ T'₁ : ∀ e : OneLongSite m r, HNTensorK K (layeredDom W' S) (oneLongThetaInc m r e)),
        ShortCap (layeredDom W' S) D ∧
        (∀ j : Fin (m + 1),
          Fintype.card (W' j) ≤ min (2 ^ (j.val + 1) * D ^ r) (2 ^ (m - j.val + 1) * D ^ r)) ∧
        LongCap (layeredDom W' S) (2 ^ (1 + m / 2) * D ^ r) ∧
        SeparatesOneLong K P (layeredDom W' S) T'₀ T'₁) ∧
    TwinLE K (oneLongThetaInc m r) P.toPremSet (max D (2 ^ (1 + m / 2) * D ^ r)) ∧
    ¬ HyperTNEntailsK ℚ (oneLongThetaInc m r) (exactPremSet (oneLongThetaInc m r) P.toPremSet) := by
  intro S D
  rcases ((shortPencil_signedCount_class_eq P S τ).2.2.2 vStar).mp hNe with
    ⟨bStar, pStar, qStar, _, hLive, hCountNe⟩
  have hFix : ∀ a : Fin r, P.fixedShort a = true → S.isFixed a = true :=
    shortPencilOfType_fixed hComp (paramLen vStar)
  rcases layeredWord_unbalanced_separates (K := K) P S hFix bStar pStar qStar hLive hCountNe with
    ⟨_, _, _, W, _, _, T₀, T₁, _, _, _, hSep⟩
  have hShort : ShortCap (layeredDom W S) D := shortPencilOfType_shortCap τ (paramLen vStar) W
  rcases twoSided_longArm_cutwise_bound P (layeredDom W S) T₀ T₁ hSep hShort with
    ⟨W', hFinW', hDecW', T'₀, T'₁, hShort', hCut, hLongCap, hSep', hTwin⟩
  have hNotEntQ : ¬ HyperTNEntailsK ℚ (oneLongThetaInc m r)
      (exactPremSet (oneLongThetaInc m r) P.toPremSet) := by
    intro hEntQ
    rcases longPrefix_construct_ratTwin P S hFix bStar pStar qStar hLive hCountNe with
      ⟨_, _, DomQ, _, _, TQ₀, TQ₁, _, _, _, hPremQ, hFullNeQ⟩
    exact hFullNeQ ((hyperTNEntailsK_exactPremSet_iff ℚ _ _).mp hEntQ DomQ TQ₀ TQ₁ hPremQ)
  exact ⟨⟨W', hFinW', hDecW', T'₀, T'₁, hShort', hCut, hLongCap, hSep'⟩, hTwin, hNotEntQ⟩

end RationalGenFun

/-! ==========================================================================
## Part 4 — Uniform Reversible-Petri Compilation & Conditional Decidability Bridge
========================================================================== -/

section UniformPetriAndDecidability

/-! ### 4a. Uniform Length-Independent Reversible Petri Net `uniformShortPetri P τ` -/

/-- The 5 nonnegative counter places per short arm:
`0 = srcPos`, `1 = srcSlack`, `2 = snkPos`, `3 = snkSlack`, `4 = unitCnt`. -/
abbrev ArmPlace : Type := Fin 5

/-- Places of the uniform reversible Petri net (independent of all string lengths `len`!):
one-hot finite control `(b, c, w)` plus 5 counters per short arm. -/
abbrev UniformPlace (m r : ℕ) : Type :=
  (Bool × Bool × (Fin m → Bool)) ⊕ (Fin r × ArmPlace)

/-- Total number of places in `uniformShortPetri P τ`. -/
noncomputable def uniformPetriPlaces (m r : ℕ) : ℕ :=
  Fintype.card (UniformPlace m r)

/-- Canonical bijection between `UniformPlace m r` and `Fin (uniformPetriPlaces m r)`. -/
noncomputable def uniformPlaceEquiv (m r : ℕ) :
    UniformPlace m r ≃ Fin (uniformPetriPlaces m r) :=
  Fintype.equivFin (UniformPlace m r)

/-- Three-valued shift direction for a Kronecker block on a short arm (`false → true` source move;
sink move uses the opposite direction). -/
inductive ShiftDir : Type
  | zero
  | down
  | up
  deriving DecidableEq

/-- Source-side shift direction of a `ShortBlockKind` in the `false → true` move. -/
def blockSrcDir : ShortBlockKind → ShiftDir
  | .fixedId => .zero | .unit => .zero | .inc => .down | .trans => .up | .nil => .down | .revNil => .up

/-- Encode a concrete `(ctrl, h)` at free lengths `len : Fin r → ℕ` into a Petri marking. -/
noncomputable def encodeMarking {m r : ℕ} (τ : ShortPencilType r) (len : Fin r → ℕ)
    (ctrl : WordCtrl m (shortPencilOfType τ len)) (h : Fin r → ℕ) :
    Fin (uniformPetriPlaces m r) → ℕ :=
  fun i =>
    match (uniformPlaceEquiv m r).symm i with
    | Sum.inl c => if c = (ctrl.1, ctrl.2.2.1, ctrl.2.2.2.2) then 1 else 0
    | Sum.inr (a, p) =>
      match p.val with
      | 0 => (ctrl.2.1 a).val
      | 1 => shortBlockDimIn (τ a) (len a) - 1 - (ctrl.2.1 a).val
      | 2 => (ctrl.2.2.2.1 a).val
      | 3 => shortBlockDimOut (τ a) (len a) - 1 - (ctrl.2.2.2.1 a).val
      | _ => h a

/-- Build a Petri marking directly from a function on `UniformPlace m r`. -/
noncomputable def mkPetriVec {m r : ℕ} (f : UniformPlace m r → ℕ) :
    Fin (uniformPetriPlaces m r) → ℕ :=
  fun i => f ((uniformPlaceEquiv m r).symm i)

/-- Raw forward Petri transition for an observed long-interval flip `iv ∈ P.intervals`. -/
noncomputable def ivPetriTrans {m r : ℕ} (iv : Fin (m + 1) × Fin (m + 1))
    (b c : Bool) (w : Fin m → Bool) :
    (Fin (uniformPetriPlaces m r) → ℕ) × (Fin (uniformPetriPlaces m r) → ℕ) :=
  (mkPetriVec fun pl => match pl with | Sum.inl ctrl => if ctrl = (b, c, w) then 1 else 0 | _ => 0,
   mkPetriVec fun pl => match pl with
     | Sum.inl ctrl => if ctrl = (b, c, flipInterval iv.1 iv.2 w) then 1 else 0 | _ => 0)

/-- Raw forward Petri transition (`b = false → true`) for a paired source-prefix flip `(j, U)`. -/
noncomputable def srcPetriTrans {m r : ℕ} (τ : ShortPencilType r)
    (j : Fin (m + 1)) (U : Finset (Fin r)) (c : Bool) (w : Fin m → Bool) :
    (Fin (uniformPetriPlaces m r) → ℕ) × (Fin (uniformPetriPlaces m r) → ℕ) :=
  (mkPetriVec fun pl => match pl with
    | Sum.inl ctrl => if ctrl = (false, c, w) then 1 else 0
    | Sum.inr (a, p) =>
      if a ∈ U then
        if p.val = 0 ∧ blockSrcDir (τ a) = .down then 1
        else if p.val = 1 ∧ blockSrcDir (τ a) = .up then 1
        else 0
      else 0,
   mkPetriVec fun pl => match pl with
    | Sum.inl ctrl => if ctrl = (true, c, flipPrefix j w) then 1 else 0
    | Sum.inr (a, p) =>
      if a ∈ U then
        if p.val = 1 ∧ blockSrcDir (τ a) = .down then 1
        else if p.val = 0 ∧ blockSrcDir (τ a) = .up then 1
        else if p.val = 4 ∧ τ a = .unit then 1
        else 0
      else 0)

/-- Raw forward Petri transition (`c = false → true`) for a paired sink-suffix flip `(j, U)`. -/
noncomputable def snkPetriTrans {m r : ℕ} (τ : ShortPencilType r)
    (j : Fin (m + 1)) (U : Finset (Fin r)) (b : Bool) (w : Fin m → Bool) :
    (Fin (uniformPetriPlaces m r) → ℕ) × (Fin (uniformPetriPlaces m r) → ℕ) :=
  (mkPetriVec fun pl => match pl with
    | Sum.inl ctrl => if ctrl = (b, false, w) then 1 else 0
    | Sum.inr (a, p) =>
      if a ∈ U then
        if p.val = 3 ∧ blockSrcDir (τ a) = .down then 1
        else if p.val = 2 ∧ blockSrcDir (τ a) = .up then 1
        else 0
      else 0,
   mkPetriVec fun pl => match pl with
    | Sum.inl ctrl => if ctrl = (b, true, flipSuffix j w) then 1 else 0
    | Sum.inr (a, p) =>
      if a ∈ U then
        if p.val = 2 ∧ blockSrcDir (τ a) = .down then 1
        else if p.val = 3 ∧ blockSrcDir (τ a) = .up then 1
        else if p.val = 4 ∧ τ a = .unit then 1
        else 0
      else 0)

open Classical in
/-- Raw forward transition set of `uniformShortPetri P τ` (before closing under reversal). -/
noncomputable def uniformShortPetriRaw {m r : ℕ} (P : OneLongSeparateTheta m r)
    (τ : ShortPencilType r) :
    Finset ((Fin (uniformPetriPlaces m r) → ℕ) × (Fin (uniformPetriPlaces m r) → ℕ)) :=
  (P.intervals.biUnion fun iv =>
    ((Finset.univ : Finset (Bool × Bool × (Fin m → Bool))).filter fun bcw =>
      ∀ k : Fin m, iv.1.val ≤ k.val → k.val < iv.2.val → bcw.2.2 k = false).image fun bcw =>
      ivPetriTrans iv bcw.1 bcw.2.1 bcw.2.2) ∪
  (P.srcPrems.biUnion fun pr =>
    ((Finset.univ : Finset (Bool × (Fin m → Bool))).filter fun cw =>
      ∀ k : Fin m, k.val < pr.1.val → cw.2 k = false).image fun cw =>
      srcPetriTrans τ pr.1 pr.2 cw.1 cw.2) ∪
  (P.snkPrems.biUnion fun pr =>
    ((Finset.univ : Finset (Bool × (Fin m → Bool))).filter fun bw =>
      ∀ k : Fin m, pr.1.val ≤ k.val → bw.2 k = false).image fun bw =>
      snkPetriTrans τ pr.1 pr.2 bw.1 bw.2)

open Classical in
/-- **Uniform Reversible Petri Net (`uniformShortPetri P τ`):**
A single finite `RevPetriNet` whose transitions are completely independent of all short string
lengths `len : Fin r → ℕ`, closed under exact transition reversal (`rev_closed`). -/
noncomputable def uniformShortPetri {m r : ℕ} (P : OneLongSeparateTheta m r)
    (τ : ShortPencilType r) : RevPetriNet (uniformPetriPlaces m r) where
  trans := uniformShortPetriRaw P τ ∪ (uniformShortPetriRaw P τ).image Prod.swap
  rev_closed := by
    intro t ht
    rcases Finset.mem_union.mp ht with h1 | h2
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, h1, rfl⟩)
    · rcases Finset.mem_image.mp h2 with ⟨t', ht', rfl⟩; exact Finset.mem_union_left _ ht'

private lemma blockSrc_pair_iff (k : ShortBlockKind) (L : ℕ)
    (x₀ x₁ : Fin (shortBlockDimIn k L)) :
    (∃ y : Fin (shortBlockDimOut k L),
        shortBlockMapArm k L false x₀ = some y ∧ shortBlockMapArm k L true x₁ = some y) ↔
      (blockSrcDir k = .zero ∧ x₁.val = x₀.val) ∨
      (blockSrcDir k = .down ∧ 1 ≤ x₀.val ∧ x₁.val = x₀.val - 1) ∨
      (blockSrcDir k = .up ∧ 1 ≤ shortBlockDimIn k L - 1 - x₀.val ∧ x₁.val = x₀.val + 1) := by
  cases k
  · have h0 : x₀.val = 0 := by have := x₀.isLt; simp [shortBlockDimIn] at this; omega
    have h1 : x₁.val = 0 := by have := x₁.isLt; simp [shortBlockDimIn] at this; omega
    simp only [blockSrcDir, shortBlockMapArm, reduceCtorEq, false_and, or_false, true_and, h0, h1, iff_true]
    exact ⟨⟨0, by simp [shortBlockDimOut]⟩,
      congrArg some (Fin.ext (by dsimp only; omega)),
      congrArg some (Fin.ext (by dsimp only; omega))⟩
  · have h0 : x₀.val = 0 := by have := x₀.isLt; simp [shortBlockDimIn] at this; omega
    have h1 : x₁.val = 0 := by have := x₁.isLt; simp [shortBlockDimIn] at this; omega
    simp only [blockSrcDir, shortBlockMapArm, reduceCtorEq, false_and, or_false, true_and, h0, h1, iff_true]
    exact ⟨⟨0, by simp [shortBlockDimOut]⟩,
      congrArg some (Fin.ext (by dsimp only; omega)),
      congrArg some (Fin.ext (by dsimp only; omega))⟩
  · simp only [blockSrcDir, shortBlockMapArm, reduceCtorEq, false_and, false_or, or_false, true_and]
    constructor
    · rintro ⟨y, hy0, hy1⟩
      have e0 := congrArg Fin.val (Option.some.inj hy0); have e1 := congrArg Fin.val (Option.some.inj hy1)
      dsimp only at e0 e1; omega
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x₀.val, by have := x₀.isLt; simp [shortBlockDimIn] at this; simp [shortBlockDimOut]; omega⟩,
        rfl, congrArg some (Fin.ext (by dsimp only; omega))⟩
  · simp only [blockSrcDir, shortBlockMapArm, shortBlockDimIn, reduceCtorEq, false_and, false_or, true_and]
    constructor
    · rintro ⟨y, hy0, hy1⟩
      by_cases c0 : x₀.val < L + 1
      · by_cases c1 : 0 < x₁.val
        · simp only [c0, ↓reduceDIte] at hy0; simp only [c1, ↓reduceDIte] at hy1
          have e0 := congrArg Fin.val (Option.some.inj hy0); have e1 := congrArg Fin.val (Option.some.inj hy1)
          dsimp only at e0 e1; omega
        · simp only [c1, ↓reduceDIte] at hy1; cases hy1
      · simp only [c0, ↓reduceDIte] at hy0; cases hy0
    · rintro ⟨h1, h2⟩
      have hx0 : x₀.val < L + 1 := by omega
      have hx1 : 0 < x₁.val := by omega
      refine ⟨⟨x₀.val, hx0⟩, by simp only [hx0, ↓reduceDIte], ?_⟩
      simp only [hx1, ↓reduceDIte]
      exact congrArg some (Fin.ext (show x₁.val - 1 = x₀.val by omega))
  · simp only [blockSrcDir, shortBlockMapArm, reduceCtorEq, false_and, false_or, or_false, true_and]
    constructor
    · rintro ⟨y, hy0, hy1⟩
      have e0 := congrArg Fin.val (Option.some.inj hy0)
      by_cases c1 : x₁.val + 1 < L + 1
      · simp only [c1, ↓reduceDIte] at hy1
        have e1 := congrArg Fin.val (Option.some.inj hy1); dsimp only at e0 e1; omega
      · simp only [c1, ↓reduceDIte] at hy1; cases hy1
    · rintro ⟨h1, h2⟩
      have hx0Lt : x₀.val < L + 1 := x₀.isLt
      have hx1 : x₁.val + 1 < L + 1 := by omega
      refine ⟨x₀, rfl, ?_⟩
      simp only [hx1, ↓reduceDIte]
      exact congrArg some (Fin.ext (show x₁.val + 1 = x₀.val by omega))
  · simp only [blockSrcDir, shortBlockMapArm, shortBlockDimIn, reduceCtorEq, false_and, false_or, true_and]
    constructor
    · rintro ⟨y, hy0, hy1⟩
      have e1 := congrArg Fin.val (Option.some.inj hy1)
      by_cases c0 : x₀.val + 1 < L + 1
      · simp only [c0, ↓reduceDIte] at hy0
        have e0 := congrArg Fin.val (Option.some.inj hy0); dsimp only at e0 e1; omega
      · simp only [c0, ↓reduceDIte] at hy0; cases hy0
    · rintro ⟨h1, h2⟩
      have hx0 : x₀.val + 1 < L + 1 := by omega
      refine ⟨x₁, ?_, rfl⟩
      simp only [hx0, ↓reduceDIte]
      exact congrArg some (Fin.ext (show x₀.val + 1 = x₁.val by omega))

private lemma blockSnk_pair_iff (k : ShortBlockKind) (L : ℕ)
    (y₀ y₁ : Fin (shortBlockDimOut k L)) :
    (∃ x : Fin (shortBlockDimIn k L),
        shortBlockMapArm k L false x = some y₀ ∧ shortBlockMapArm k L true x = some y₁) ↔
      (blockSrcDir k = .zero ∧ y₁.val = y₀.val) ∨
      (blockSrcDir k = .down ∧ 1 ≤ shortBlockDimOut k L - 1 - y₀.val ∧ y₁.val = y₀.val + 1) ∨
      (blockSrcDir k = .up ∧ 1 ≤ y₀.val ∧ y₁.val = y₀.val - 1) := by
  cases k
  · have h0 : y₀.val = 0 := by have := y₀.isLt; simp [shortBlockDimOut] at this; omega
    have h1 : y₁.val = 0 := by have := y₁.isLt; simp [shortBlockDimOut] at this; omega
    simp only [blockSrcDir, shortBlockMapArm, reduceCtorEq, false_and, or_false, true_and, h0, h1, iff_true]
    exact ⟨⟨0, by simp [shortBlockDimIn]⟩,
      congrArg some (Fin.ext (show 0 = y₀.val by omega)),
      congrArg some (Fin.ext (show 0 = y₁.val by omega))⟩
  · have h0 : y₀.val = 0 := by have := y₀.isLt; simp [shortBlockDimOut] at this; omega
    have h1 : y₁.val = 0 := by have := y₁.isLt; simp [shortBlockDimOut] at this; omega
    simp only [blockSrcDir, shortBlockMapArm, reduceCtorEq, false_and, or_false, true_and, h0, h1, iff_true]
    exact ⟨⟨0, by simp [shortBlockDimIn]⟩,
      congrArg some (Fin.ext (show 0 = y₀.val by omega)),
      congrArg some (Fin.ext (show 0 = y₁.val by omega))⟩
  · simp only [blockSrcDir, shortBlockMapArm, shortBlockDimOut, reduceCtorEq, false_and, false_or, or_false, true_and]
    constructor
    · rintro ⟨x, hx0, hx1⟩
      have e0 := congrArg Fin.val (Option.some.inj hx0); have e1 := congrArg Fin.val (Option.some.inj hx1)
      have hxLt := x.isLt; simp [shortBlockDimIn] at hxLt; dsimp only at e0 e1; omega
    · rintro ⟨h1, h2⟩
      exact ⟨⟨y₀.val, by simp [shortBlockDimIn]; omega⟩, rfl,
        congrArg some (Fin.ext (show y₀.val + 1 = y₁.val by omega))⟩
  · simp only [blockSrcDir, shortBlockMapArm, reduceCtorEq, false_and, false_or, true_and]
    constructor
    · rintro ⟨x, hx0, hx1⟩
      by_cases c0 : x.val < L + 1
      · by_cases c1 : 0 < x.val
        · simp only [c0, ↓reduceDIte] at hx0; simp only [c1, ↓reduceDIte] at hx1
          have e0 := congrArg Fin.val (Option.some.inj hx0); have e1 := congrArg Fin.val (Option.some.inj hx1)
          dsimp only at e0 e1; omega
        · simp only [c1, ↓reduceDIte] at hx1; cases hx1
      · simp only [c0, ↓reduceDIte] at hx0; cases hx0
    · rintro ⟨h1, h2⟩
      have hy0Lt : y₀.val < L + 1 := y₀.isLt
      have hy0Pos : 0 < y₀.val := by omega
      refine ⟨⟨y₀.val, by simp [shortBlockDimIn]; omega⟩, by simp only [hy0Lt, ↓reduceDIte], ?_⟩
      simp only [hy0Pos, ↓reduceDIte]
      exact congrArg some (Fin.ext (show y₀.val - 1 = y₁.val by omega))
  · simp only [blockSrcDir, shortBlockMapArm, shortBlockDimOut, reduceCtorEq, false_and, false_or, or_false, true_and]
    constructor
    · rintro ⟨x, hx0, hx1⟩
      have e0 := congrArg Fin.val (Option.some.inj hx0)
      by_cases c1 : x.val + 1 < L + 1
      · simp only [c1, ↓reduceDIte] at hx1
        have e1 := congrArg Fin.val (Option.some.inj hx1); dsimp only at e0 e1; omega
      · simp only [c1, ↓reduceDIte] at hx1; cases hx1
    · rintro ⟨h1, h2⟩
      have hy0 : y₀.val + 1 < L + 1 := by omega
      refine ⟨y₀, rfl, ?_⟩
      simp only [hy0, ↓reduceDIte]
      exact congrArg some (Fin.ext (show y₀.val + 1 = y₁.val by omega))
  · simp only [blockSrcDir, shortBlockMapArm, reduceCtorEq, false_and, false_or, true_and]
    constructor
    · rintro ⟨x, hx0, hx1⟩
      have e1 := congrArg Fin.val (Option.some.inj hx1)
      by_cases c0 : x.val + 1 < L + 1
      · simp only [c0, ↓reduceDIte] at hx0
        have e0 := congrArg Fin.val (Option.some.inj hx0); dsimp only at e0 e1; omega
      · simp only [c0, ↓reduceDIte] at hx0; cases hx0
    · rintro ⟨h1, h2⟩
      have hy0Lt : y₀.val < L + 1 := y₀.isLt
      have hy1 : y₁.val + 1 < L + 1 := by omega
      refine ⟨y₁, ?_, rfl⟩
      simp only [hy1, ↓reduceDIte]
      exact congrArg some (Fin.ext (show y₁.val + 1 = y₀.val by omega))

private lemma encodeMarking_apply_eq {m r : ℕ} (τ : ShortPencilType r) (len : Fin r → ℕ)
    (ctrl : WordCtrl m (shortPencilOfType τ len)) (h : Fin r → ℕ) (pl : UniformPlace m r) :
    encodeMarking τ len ctrl h (uniformPlaceEquiv m r pl) =
      match pl with
      | Sum.inl c => if c = (ctrl.1, ctrl.2.2.1, ctrl.2.2.2.2) then 1 else 0
      | Sum.inr (a, p) =>
        match p.val with
        | 0 => (ctrl.2.1 a).val
        | 1 => shortBlockDimIn (τ a) (len a) - 1 - (ctrl.2.1 a).val
        | 2 => (ctrl.2.2.2.1 a).val
        | 3 => shortBlockDimOut (τ a) (len a) - 1 - (ctrl.2.2.2.1 a).val
        | _ => h a := by simp [encodeMarking]

private lemma mkPetriVec_apply_eq {m r : ℕ} (f : UniformPlace m r → ℕ) (pl : UniformPlace m r) :
    mkPetriVec f (uniformPlaceEquiv m r pl) = f pl := by simp [mkPetriVec]

private lemma encodeMarking_injective {m r : ℕ} (τ : ShortPencilType r) (len : Fin r → ℕ)
    {ctrl₁ ctrl₂ : WordCtrl m (shortPencilOfType τ len)} {h₁ h₂ : Fin r → ℕ}
    (hEq : encodeMarking τ len ctrl₁ h₁ = encodeMarking τ len ctrl₂ h₂) :
    ctrl₁ = ctrl₂ ∧ h₁ = h₂ := by
  have hCtrl : (ctrl₁.1, ctrl₁.2.2.1, ctrl₁.2.2.2.2) = (ctrl₂.1, ctrl₂.2.2.1, ctrl₂.2.2.2.2) := by
    have h1 := congrFun hEq (uniformPlaceEquiv m r (Sum.inl (ctrl₁.1, ctrl₁.2.2.1, ctrl₁.2.2.2.2)))
    rw [encodeMarking_apply_eq, encodeMarking_apply_eq] at h1; simp only [↓reduceIte] at h1
    by_contra hne; simp only [hne, ↓reduceIte] at h1; omega
  have hSrc : ctrl₁.2.1 = ctrl₂.2.1 := funext fun a => Fin.ext (by
    have h1 := congrFun hEq (uniformPlaceEquiv m r (Sum.inr (a, 0)))
    rw [encodeMarking_apply_eq, encodeMarking_apply_eq] at h1; exact h1)
  have hSnk : ctrl₁.2.2.2.1 = ctrl₂.2.2.2.1 := funext fun a => Fin.ext (by
    have h1 := congrFun hEq (uniformPlaceEquiv m r (Sum.inr (a, 2)))
    rw [encodeMarking_apply_eq, encodeMarking_apply_eq] at h1; exact h1)
  have hCnt : h₁ = h₂ := funext fun a => by
    have h1 := congrFun hEq (uniformPlaceEquiv m r (Sum.inr (a, 4)))
    rw [encodeMarking_apply_eq, encodeMarking_apply_eq] at h1; exact h1
  rcases ctrl₁ with ⟨b₁, p₁, c₁, q₁, w₁⟩; rcases ctrl₂ with ⟨b₂, p₂, c₂, q₂, w₂⟩
  rcases Prod.mk.inj hCtrl with ⟨rfl, hCtrl'⟩; rcases Prod.mk.inj hCtrl' with ⟨rfl, rfl⟩
  dsimp only at hSrc hSnk; subst hSrc; subst hSnk; exact ⟨rfl, hCnt⟩

/-- Structural invariant of every raw transition `t = (pre, post)`:
`pre` and `post` each have a single one-hot control token and preserve `pos + slack` on every arm! -/
private lemma rawTrans_invariant {m r : ℕ} (P : OneLongSeparateTheta m r) (τ : ShortPencilType r)
    {t : (Fin (uniformPetriPlaces m r) → ℕ) × (Fin (uniformPetriPlaces m r) → ℕ)}
    (ht : t ∈ uniformShortPetriRaw P τ) :
    (∃ c₁ c₂ : Bool × Bool × (Fin m → Bool),
      (∀ c, t.1 (uniformPlaceEquiv m r (Sum.inl c)) = if c = c₁ then 1 else 0) ∧
      (∀ c, t.2 (uniformPlaceEquiv m r (Sum.inl c)) = if c = c₂ then 1 else 0)) ∧
    (∀ a : Fin r,
      t.1 (uniformPlaceEquiv m r (Sum.inr (a, 0))) + t.1 (uniformPlaceEquiv m r (Sum.inr (a, 1))) =
      t.2 (uniformPlaceEquiv m r (Sum.inr (a, 0))) + t.2 (uniformPlaceEquiv m r (Sum.inr (a, 1)))) ∧
    (∀ a : Fin r,
      t.1 (uniformPlaceEquiv m r (Sum.inr (a, 2))) + t.1 (uniformPlaceEquiv m r (Sum.inr (a, 3))) =
      t.2 (uniformPlaceEquiv m r (Sum.inr (a, 2))) + t.2 (uniformPlaceEquiv m r (Sum.inr (a, 3)))) := by
  classical
  unfold uniformShortPetriRaw at ht
  rcases Finset.mem_union.mp ht with h12 | h3
  · rcases Finset.mem_union.mp h12 with h1 | h2
    · rcases Finset.mem_biUnion.mp h1 with ⟨iv, _, hIm⟩
      rcases Finset.mem_image.mp hIm with ⟨⟨b, c, w⟩, _, rfl⟩
      refine ⟨⟨(b, c, w), (b, c, flipInterval iv.1 iv.2 w), fun _ => by simp [ivPetriTrans, mkPetriVec_apply_eq],
        fun _ => by simp [ivPetriTrans, mkPetriVec_apply_eq]⟩,
        fun a => by simp [ivPetriTrans, mkPetriVec_apply_eq],
        fun a => by simp [ivPetriTrans, mkPetriVec_apply_eq]⟩
    · rcases Finset.mem_biUnion.mp h2 with ⟨pr, _, hIm⟩
      rcases Finset.mem_image.mp hIm with ⟨⟨c, w⟩, _, rfl⟩
      refine ⟨⟨(false, c, w), (true, c, flipPrefix pr.1 w), fun _ => by simp [srcPetriTrans, mkPetriVec_apply_eq],
        fun _ => by simp [srcPetriTrans, mkPetriVec_apply_eq]⟩, fun a => ?_, fun a => ?_⟩
      · simp only [srcPetriTrans, mkPetriVec_apply_eq]
        by_cases ha : a ∈ pr.2
        · cases blockSrcDir (τ a) <;> simp [ha]
        · simp [ha]
      · simp [srcPetriTrans, mkPetriVec_apply_eq]
  · rcases Finset.mem_biUnion.mp h3 with ⟨pr, _, hIm⟩
    rcases Finset.mem_image.mp hIm with ⟨⟨b, w⟩, _, rfl⟩
    refine ⟨⟨(b, false, w), (b, true, flipSuffix pr.1 w), fun _ => by simp [snkPetriTrans, mkPetriVec_apply_eq],
      fun _ => by simp [snkPetriTrans, mkPetriVec_apply_eq]⟩, fun a => ?_, fun a => ?_⟩
    · simp [snkPetriTrans, mkPetriVec_apply_eq]
    · simp only [snkPetriTrans, mkPetriVec_apply_eq]
      by_cases ha : a ∈ pr.2
      · cases blockSrcDir (τ a) <;> simp [ha]
      · simp [ha]

/-- Firing ANY transition (forward or reversed!) of `uniformShortPetri P τ` from an encoded marking
produces an encoded marking! -/
private lemma petriStep_preserves_encoded {m r : ℕ} (P : OneLongSeparateTheta m r)
    (τ : ShortPencilType r) (len : Fin r → ℕ)
    (ctrl₁ : WordCtrl m (shortPencilOfType τ len)) (h₁ : Fin r → ℕ)
    (v : Fin (uniformPetriPlaces m r) → ℕ)
    (t : (Fin (uniformPetriPlaces m r) → ℕ) × (Fin (uniformPetriPlaces m r) → ℕ))
    (ht : t ∈ (uniformShortPetri P τ).trans)
    (hle : ∀ i, t.1 i ≤ encodeMarking τ len ctrl₁ h₁ i)
    (hv : ∀ i, v i = encodeMarking τ len ctrl₁ h₁ i - t.1 i + t.2 i) :
    ∃ (ctrl₂ : WordCtrl m (shortPencilOfType τ len)) (h₂ : Fin r → ℕ),
      v = encodeMarking τ len ctrl₂ h₂ := by
  classical
  have hInv : (∃ c₁ c₂ : Bool × Bool × (Fin m → Bool),
        (∀ c, t.1 (uniformPlaceEquiv m r (Sum.inl c)) = if c = c₁ then 1 else 0) ∧
        (∀ c, t.2 (uniformPlaceEquiv m r (Sum.inl c)) = if c = c₂ then 1 else 0)) ∧
      (∀ a : Fin r,
        t.1 (uniformPlaceEquiv m r (Sum.inr (a, 0))) + t.1 (uniformPlaceEquiv m r (Sum.inr (a, 1))) =
        t.2 (uniformPlaceEquiv m r (Sum.inr (a, 0))) + t.2 (uniformPlaceEquiv m r (Sum.inr (a, 1)))) ∧
      (∀ a : Fin r,
        t.1 (uniformPlaceEquiv m r (Sum.inr (a, 2))) + t.1 (uniformPlaceEquiv m r (Sum.inr (a, 3))) =
        t.2 (uniformPlaceEquiv m r (Sum.inr (a, 2))) + t.2 (uniformPlaceEquiv m r (Sum.inr (a, 3)))) := by
    rcases Finset.mem_union.mp ht with hRaw | hSwap
    · exact rawTrans_invariant P τ hRaw
    · rcases Finset.mem_image.mp hSwap with ⟨t', ht', rfl⟩
      rcases rawTrans_invariant P τ ht' with ⟨⟨c₁, c₂, h1, h2⟩, hSrc, hSnk⟩
      exact ⟨⟨c₂, c₁, h2, h1⟩, fun a => (hSrc a).symm, fun a => (hSnk a).symm⟩
  rcases hInv with ⟨⟨c₁, ⟨b₂, cc₂, w₂⟩, hc1, hc2⟩, hSrcSum, hSnkSum⟩
  have hc1Eq : c₁ = (ctrl₁.1, ctrl₁.2.2.1, ctrl₁.2.2.2.2) := by
    have hAt := hle (uniformPlaceEquiv m r (Sum.inl c₁))
    rw [hc1, encodeMarking_apply_eq] at hAt; simp only [↓reduceIte] at hAt
    by_contra hne; simp only [hne, ↓reduceIte] at hAt; omega
  have hSrcPres : ∀ a : Fin r,
      v (uniformPlaceEquiv m r (Sum.inr (a, 0))) + v (uniformPlaceEquiv m r (Sum.inr (a, 1))) =
        shortBlockDimIn (τ a) (len a) - 1 := by
    intro a
    have h0 : v (uniformPlaceEquiv m r (Sum.inr (a, 0))) =
        (ctrl₁.2.1 a).val - t.1 (uniformPlaceEquiv m r (Sum.inr (a, 0))) +
          t.2 (uniformPlaceEquiv m r (Sum.inr (a, 0))) := by
      simpa [encodeMarking_apply_eq] using hv (uniformPlaceEquiv m r (Sum.inr (a, 0)))
    have h1 : v (uniformPlaceEquiv m r (Sum.inr (a, 1))) =
        (shortBlockDimIn (τ a) (len a) - 1 - (ctrl₁.2.1 a).val) -
          t.1 (uniformPlaceEquiv m r (Sum.inr (a, 1))) +
          t.2 (uniformPlaceEquiv m r (Sum.inr (a, 1))) := by
      simpa [encodeMarking_apply_eq] using hv (uniformPlaceEquiv m r (Sum.inr (a, 1)))
    have l0 : t.1 (uniformPlaceEquiv m r (Sum.inr (a, 0))) ≤ (ctrl₁.2.1 a).val := by
      simpa [encodeMarking_apply_eq] using hle (uniformPlaceEquiv m r (Sum.inr (a, 0)))
    have l1 : t.1 (uniformPlaceEquiv m r (Sum.inr (a, 1))) ≤
        shortBlockDimIn (τ a) (len a) - 1 - (ctrl₁.2.1 a).val := by
      simpa [encodeMarking_apply_eq] using hle (uniformPlaceEquiv m r (Sum.inr (a, 1)))
    have hS := hSrcSum a; have hLt := (ctrl₁.2.1 a).isLt; omega
  have hSnkPres : ∀ a : Fin r,
      v (uniformPlaceEquiv m r (Sum.inr (a, 2))) + v (uniformPlaceEquiv m r (Sum.inr (a, 3))) =
        shortBlockDimOut (τ a) (len a) - 1 := by
    intro a
    have h2 : v (uniformPlaceEquiv m r (Sum.inr (a, 2))) =
        (ctrl₁.2.2.2.1 a).val - t.1 (uniformPlaceEquiv m r (Sum.inr (a, 2))) +
          t.2 (uniformPlaceEquiv m r (Sum.inr (a, 2))) := by
      simpa [encodeMarking_apply_eq] using hv (uniformPlaceEquiv m r (Sum.inr (a, 2)))
    have h3 : v (uniformPlaceEquiv m r (Sum.inr (a, 3))) =
        (shortBlockDimOut (τ a) (len a) - 1 - (ctrl₁.2.2.2.1 a).val) -
          t.1 (uniformPlaceEquiv m r (Sum.inr (a, 3))) +
          t.2 (uniformPlaceEquiv m r (Sum.inr (a, 3))) := by
      simpa [encodeMarking_apply_eq] using hv (uniformPlaceEquiv m r (Sum.inr (a, 3)))
    have l2 : t.1 (uniformPlaceEquiv m r (Sum.inr (a, 2))) ≤ (ctrl₁.2.2.2.1 a).val := by
      simpa [encodeMarking_apply_eq] using hle (uniformPlaceEquiv m r (Sum.inr (a, 2)))
    have l3 : t.1 (uniformPlaceEquiv m r (Sum.inr (a, 3))) ≤
        shortBlockDimOut (τ a) (len a) - 1 - (ctrl₁.2.2.2.1 a).val := by
      simpa [encodeMarking_apply_eq] using hle (uniformPlaceEquiv m r (Sum.inr (a, 3)))
    have hS := hSnkSum a; have hLt := (ctrl₁.2.2.2.1 a).isLt; omega
  let p₂ : ShortSrcIdx (shortPencilOfType τ len) := fun a =>
    ⟨v (uniformPlaceEquiv m r (Sum.inr (a, 0))), by
      have := hSrcPres a; have := shortBlockDimIn_pos (τ a) (len a); omega⟩
  let q₂ : ShortSnkIdx (shortPencilOfType τ len) := fun a =>
    ⟨v (uniformPlaceEquiv m r (Sum.inr (a, 2))), by
      have := hSnkPres a; have := shortBlockDimOut_pos (τ a) (len a); omega⟩
  let h₂ : Fin r → ℕ := fun a => v (uniformPlaceEquiv m r (Sum.inr (a, 4)))
  refine ⟨(b₂, p₂, cc₂, q₂, w₂), h₂, funext fun i => ?_⟩
  obtain ⟨pl, rfl⟩ := (uniformPlaceEquiv m r).surjective i
  rw [encodeMarking_apply_eq]
  cases pl with
  | inl c =>
    rw [hv, encodeMarking_apply_eq, hc1, hc2, hc1Eq]
    by_cases hA : c = (ctrl₁.1, ctrl₁.2.2.1, ctrl₁.2.2.2.2) <;>
      by_cases hB : c = (b₂, cc₂, w₂) <;> simp [hA, hB]
  | inr ap =>
    rcases ap with ⟨a, p⟩
    fin_cases p
    · rfl
    · have := hSrcPres a; simp [p₂]; omega
    · rfl
    · have := hSnkPres a; simp [q₂]; omega
    · rfl

-- Soundness of a single forward raw transition from an encoded marking
private lemma rawPetriStep_sound {m r : ℕ} (P : OneLongSeparateTheta m r) (τ : ShortPencilType r)
    (len : Fin r → ℕ)
    (ctrl₁ : WordCtrl m (shortPencilOfType τ len)) (h₁ : Fin r → ℕ)
    (v : Fin (uniformPetriPlaces m r) → ℕ)
    (t : (Fin (uniformPetriPlaces m r) → ℕ) × (Fin (uniformPetriPlaces m r) → ℕ))
    (ht : t ∈ uniformShortPetriRaw P τ)
    (hle : ∀ i, t.1 i ≤ encodeMarking τ len ctrl₁ h₁ i)
    (hv : ∀ i, v i = encodeMarking τ len ctrl₁ h₁ i - t.1 i + t.2 i) :
    ∃ (ctrl₂ : WordCtrl m (shortPencilOfType τ len)) (h₂ : Fin r → ℕ),
      v = encodeMarking τ len ctrl₂ h₂ ∧
      WordCounterStep P (shortPencilOfType τ len) (ctrl₁, h₁) (ctrl₂, h₂) := by
  classical
  let S := shortPencilOfType τ len
  rcases ctrl₁ with ⟨b₁, p₁, c₁, q₁, w₁⟩
  unfold uniformShortPetriRaw at ht
  rcases Finset.mem_union.mp ht with h12 | h3
  · rcases Finset.mem_union.mp h12 with h1 | h2
    · -- (1) Long-interval flip
      rcases Finset.mem_biUnion.mp h1 with ⟨iv, hiv, hIm⟩
      rcases Finset.mem_image.mp hIm with ⟨⟨b, c, w⟩, hFilt, rfl⟩
      have hwFalse := (Finset.mem_filter.mp hFilt).2
      have hCtrlEq : (b, c, w) = (b₁, c₁, w₁) := by
        have hAt := hle (uniformPlaceEquiv m r (Sum.inl (b, c, w)))
        simp only [ivPetriTrans, mkPetriVec_apply_eq, encodeMarking_apply_eq, ↓reduceIte] at hAt
        by_contra hne; simp only [hne, ↓reduceIte] at hAt; omega
      rcases Prod.mk.inj hCtrlEq with ⟨rfl, hCtrl'⟩; rcases Prod.mk.inj hCtrl' with ⟨rfl, rfl⟩
      let ctrl₂ : WordCtrl m S := (b, p₁, c, q₁, flipInterval iv.1 iv.2 w)
      refine ⟨ctrl₂, h₁, ?_, 0, Or.inl ⟨rfl, rfl, rfl, rfl, rfl, iv, hiv, ⟨false, hwFalse⟩, rfl⟩,
        fun a => by simp⟩
      funext i; obtain ⟨pl, rfl⟩ := (uniformPlaceEquiv m r).surjective i
      rw [hv, encodeMarking_apply_eq, encodeMarking_apply_eq]
      dsimp only [ivPetriTrans]; rw [mkPetriVec_apply_eq, mkPetriVec_apply_eq]
      cases pl with
      | inl c' =>
        by_cases hc1 : c' = (b, c, w) <;> by_cases hc2 : c' = (b, c, flipInterval iv.1 iv.2 w) <;>
          simp [ctrl₂, hc1, hc2]
      | inr ap => rcases ap with ⟨a, p⟩; fin_cases p <;> simp [ctrl₂]
    · -- (2) Source-prefix flip (`false → true`)
      rcases Finset.mem_biUnion.mp h2 with ⟨pr, hpr, hIm⟩
      rcases Finset.mem_image.mp hIm with ⟨⟨c, w⟩, hFilt, rfl⟩
      have hwFalse := (Finset.mem_filter.mp hFilt).2
      have hCtrlEq : (false, c, w) = (b₁, c₁, w₁) := by
        have hAt := hle (uniformPlaceEquiv m r (Sum.inl (false, c, w)))
        simp only [srcPetriTrans, mkPetriVec_apply_eq, encodeMarking_apply_eq, ↓reduceIte] at hAt
        by_contra hne; simp only [hne, ↓reduceIte] at hAt; omega
      rcases Prod.mk.inj hCtrlEq with ⟨rfl, hCtrl'⟩; rcases Prod.mk.inj hCtrl' with ⟨rfl, rfl⟩
      have hArmLe : ∀ a ∈ pr.2,
          (blockSrcDir (τ a) = .down → 1 ≤ (p₁ a).val) ∧
          (blockSrcDir (τ a) = .up → 1 ≤ shortBlockDimIn (τ a) (len a) - 1 - (p₁ a).val) := fun a ha =>
        ⟨fun hd => by
          have hAt := hle (uniformPlaceEquiv m r (Sum.inr (a, 0)))
          simp only [srcPetriTrans, mkPetriVec_apply_eq, encodeMarking_apply_eq] at hAt
          simpa [ha, hd] using hAt,
         fun hd => by
          have hAt := hle (uniformPlaceEquiv m r (Sum.inr (a, 1)))
          simp only [srcPetriTrans, mkPetriVec_apply_eq, encodeMarking_apply_eq] at hAt
          simpa [ha, hd] using hAt⟩
      let p₂ : ShortSrcIdx S := fun a =>
        if ha : a ∈ pr.2 then
          if _ : blockSrcDir (τ a) = .down then
            ⟨(p₁ a).val - 1, by have := (p₁ a).isLt; omega⟩
          else if hP : blockSrcDir (τ a) = .up then
            ⟨(p₁ a).val + 1, by have := (hArmLe a ha).2 hP; have := shortBlockDimIn_pos (τ a) (len a); omega⟩
          else p₁ a
        else p₁ a
      let h₂ : Fin r → ℕ := fun a => if a ∈ pr.2 ∧ τ a = .unit then h₁ a + 1 else h₁ a
      let ctrl₂ : WordCtrl m S := (true, p₂, c, q₁, flipPrefix pr.1 w)
      have hPairArm : ∀ a : ↥pr.2,
          ∃ y : S.OutIdx a.val, S.mapArm false a.val (p₁ a.val) = some y ∧ S.mapArm true a.val (p₂ a.val) = some y := by
        intro a
        refine (blockSrc_pair_iff (τ a.val) (len a.val) (p₁ a.val) (p₂ a.val)).mpr ?_
        cases hd : blockSrcDir (τ a.val)
        · exact Or.inl ⟨rfl, by simp [p₂, a.2, hd]⟩
        · exact Or.inr (Or.inl ⟨rfl, (hArmLe a.val a.2).1 hd, by simp [p₂, a.2, hd]⟩)
        · exact Or.inr (Or.inr ⟨rfl, (hArmLe a.val a.2).2 hd, by simp [p₂, a.2, hd]⟩)
      let bdO : LegAssign S.OutIdx pr.2 := fun a => (hPairArm a).choose
      let bdI : LegAssign S.InIdx (Finset.univ \ pr.2) := fun a => p₁ a.val
      refine ⟨ctrl₂, h₂, ?_, shortUnitDiff S pr.2 false,
        Or.inr (Or.inl ⟨rfl, rfl, rfl, pr, hpr, hwFalse, rfl, rfl, bdO, bdI,
          ⟨fun a => (hPairArm a).choose_spec.1, fun _ => rfl⟩,
          ⟨fun a => (hPairArm a).choose_spec.2, fun a => by simp [p₂, bdI, (Finset.mem_sdiff.mp a.2).2]⟩⟩), ?_⟩
      · funext i; obtain ⟨pl, rfl⟩ := (uniformPlaceEquiv m r).surjective i
        rw [hv, encodeMarking_apply_eq, encodeMarking_apply_eq]
        dsimp only [srcPetriTrans]; rw [mkPetriVec_apply_eq, mkPetriVec_apply_eq]
        cases pl with
        | inl c' =>
          by_cases hc1 : c' = (false, c, w) <;> by_cases hc2 : c' = (true, c, flipPrefix pr.1 w) <;>
            simp [ctrl₂, hc1, hc2]
        | inr ap =>
          rcases ap with ⟨a, p⟩
          by_cases ha : a ∈ pr.2
          · fin_cases p
            · cases hd : blockSrcDir (τ a) <;> simp [ctrl₂, p₂, ha, hd]
            · cases hd : blockSrcDir (τ a)
              · simp [ctrl₂, p₂, ha, hd]
              · have := (hArmLe a ha).1 hd; have := (p₁ a).isLt; simp [ctrl₂, p₂, ha, hd]; omega
              · have := (hArmLe a ha).2 hd; have := (p₁ a).isLt; simp [ctrl₂, p₂, ha, hd]; omega
            · simp [ctrl₂, ha]
            · simp [ctrl₂, ha]
            · by_cases hu : τ a = .unit <;> simp [h₂, ha, hu]
          · fin_cases p <;> simp [ctrl₂, p₂, h₂, ha]
      · intro a; by_cases ha : a ∈ pr.2 <;> by_cases hu : τ a = .unit <;>
          simp [h₂, shortUnitDiff, shortUnitInd, S, shortPencilOfType, ha, hu]
  · -- (3) Sink-suffix flip (`false → true`)
    rcases Finset.mem_biUnion.mp h3 with ⟨pr, hpr, hIm⟩
    rcases Finset.mem_image.mp hIm with ⟨⟨b, w⟩, hFilt, rfl⟩
    have hwFalse := (Finset.mem_filter.mp hFilt).2
    have hCtrlEq : (b, false, w) = (b₁, c₁, w₁) := by
      have hAt := hle (uniformPlaceEquiv m r (Sum.inl (b, false, w)))
      simp only [snkPetriTrans, mkPetriVec_apply_eq, encodeMarking_apply_eq, ↓reduceIte] at hAt
      by_contra hne; simp only [hne, ↓reduceIte] at hAt; omega
    rcases Prod.mk.inj hCtrlEq with ⟨rfl, hCtrl'⟩; rcases Prod.mk.inj hCtrl' with ⟨rfl, rfl⟩
    have hArmLe : ∀ a ∈ pr.2,
        (blockSrcDir (τ a) = .down → 1 ≤ shortBlockDimOut (τ a) (len a) - 1 - (q₁ a).val) ∧
        (blockSrcDir (τ a) = .up → 1 ≤ (q₁ a).val) := fun a ha =>
      ⟨fun hd => by
        have hAt := hle (uniformPlaceEquiv m r (Sum.inr (a, 3)))
        simp only [snkPetriTrans, mkPetriVec_apply_eq, encodeMarking_apply_eq] at hAt
        simpa [ha, hd] using hAt,
       fun hd => by
        have hAt := hle (uniformPlaceEquiv m r (Sum.inr (a, 2)))
        simp only [snkPetriTrans, mkPetriVec_apply_eq, encodeMarking_apply_eq] at hAt
        simpa [ha, hd] using hAt⟩
    let q₂ : ShortSnkIdx S := fun a =>
      if ha : a ∈ pr.2 then
        if hM : blockSrcDir (τ a) = .down then
          ⟨(q₁ a).val + 1, by have := (hArmLe a ha).1 hM; have := shortBlockDimOut_pos (τ a) (len a); omega⟩
        else if _ : blockSrcDir (τ a) = .up then
          ⟨(q₁ a).val - 1, by have := (q₁ a).isLt; omega⟩
        else q₁ a
      else q₁ a
    let h₂ : Fin r → ℕ := fun a => if a ∈ pr.2 ∧ τ a = .unit then h₁ a + 1 else h₁ a
    let ctrl₂ : WordCtrl m S := (b, p₁, true, q₂, flipSuffix pr.1 w)
    have hPairArm : ∀ a : ↥pr.2,
        ∃ x : S.InIdx a.val, S.mapArm false a.val x = some (q₁ a.val) ∧ S.mapArm true a.val x = some (q₂ a.val) := by
      intro a
      refine (blockSnk_pair_iff (τ a.val) (len a.val) (q₁ a.val) (q₂ a.val)).mpr ?_
      cases hd : blockSrcDir (τ a.val)
      · exact Or.inl ⟨rfl, by simp [q₂, a.2, hd]⟩
      · exact Or.inr (Or.inl ⟨rfl, (hArmLe a.val a.2).1 hd, by simp [q₂, a.2, hd]⟩)
      · exact Or.inr (Or.inr ⟨rfl, (hArmLe a.val a.2).2 hd, by simp [q₂, a.2, hd]⟩)
    let bdI : LegAssign S.InIdx pr.2 := fun a => (hPairArm a).choose
    let bdO : LegAssign S.OutIdx (Finset.univ \ pr.2) := fun a => q₁ a.val
    refine ⟨ctrl₂, h₂, ?_, shortUnitDiff S pr.2 false,
      Or.inr (Or.inr ⟨rfl, rfl, rfl, pr, hpr, hwFalse, rfl, rfl, bdI, bdO,
        ⟨fun a => (hPairArm a).choose_spec.1, fun _ => rfl⟩,
        ⟨fun a => (hPairArm a).choose_spec.2, fun a => by simp [q₂, bdO, (Finset.mem_sdiff.mp a.2).2]⟩⟩), ?_⟩
    · funext i; obtain ⟨pl, rfl⟩ := (uniformPlaceEquiv m r).surjective i
      rw [hv, encodeMarking_apply_eq, encodeMarking_apply_eq]
      dsimp only [snkPetriTrans]; rw [mkPetriVec_apply_eq, mkPetriVec_apply_eq]
      cases pl with
      | inl c' =>
        by_cases hc1 : c' = (b, false, w) <;> by_cases hc2 : c' = (b, true, flipSuffix pr.1 w) <;>
          simp [ctrl₂, hc1, hc2]
      | inr ap =>
        rcases ap with ⟨a, p⟩
        by_cases ha : a ∈ pr.2
        · fin_cases p
          · simp [ctrl₂, ha]
          · simp [ctrl₂, ha]
          · cases hd : blockSrcDir (τ a) <;> simp [ctrl₂, q₂, ha, hd]
          · cases hd : blockSrcDir (τ a)
            · simp [ctrl₂, q₂, ha, hd]
            · have := (hArmLe a ha).1 hd; have := (q₁ a).isLt; simp [ctrl₂, q₂, ha, hd]; omega
            · have := (hArmLe a ha).2 hd; have := (q₁ a).isLt; simp [ctrl₂, q₂, ha, hd]; omega
          · by_cases hu : τ a = .unit <;> simp [h₂, ha, hu]
        · fin_cases p <;> simp [ctrl₂, q₂, h₂, ha]
    · intro a; by_cases ha : a ∈ pr.2 <;> by_cases hu : τ a = .unit <;>
        simp [h₂, shortUnitDiff, shortUnitInd, S, shortPencilOfType, ha, hu]

-- Completeness: every `WordCounterStep` fires a single `RevPetriStep` in `uniformShortPetri P τ`
private lemma wordCounterStep_to_revPetriStep {m r : ℕ} (P : OneLongSeparateTheta m r)
    (τ : ShortPencilType r) (len : Fin r → ℕ)
    {ctrl₁ ctrl₂ : WordCtrl m (shortPencilOfType τ len)} {h₁ h₂ : Fin r → ℕ}
    (hStep : WordCounterStep P (shortPencilOfType τ len) (ctrl₁, h₁) (ctrl₂, h₂)) :
    RevPetriStep (uniformShortPetri P τ) (encodeMarking τ len ctrl₁ h₁)
      (encodeMarking τ len ctrl₂ h₂) := by
  classical
  have hFwd : ∀ (c₁ c₂ : WordCtrl m (shortPencilOfType τ len)) (u₁ u₂ : Fin r → ℕ),
      (∃ d : Fin r → ℤ,
        ((c₁.1 = c₂.1 ∧ c₁.2.1 = c₂.2.1 ∧ c₁.2.2.1 = c₂.2.2.1 ∧ c₁.2.2.2.1 = c₂.2.2.2.1 ∧ d = 0 ∧
            ∃ iv ∈ P.intervals, (∀ k : Fin m, iv.1.val ≤ k.val → k.val < iv.2.val → c₁.2.2.2.2 k = false) ∧
              c₂.2.2.2.2 = flipInterval iv.1 iv.2 c₁.2.2.2.2) ∨
          (c₁.1 = false ∧ c₁.2.2.1 = c₂.2.2.1 ∧ c₁.2.2.2.1 = c₂.2.2.2.1 ∧ c₂.1 = true ∧
            ∃ pr ∈ P.srcPrems,
              (∀ k : Fin m, k.val < pr.1.val → c₁.2.2.2.2 k = false) ∧
              c₂.2.2.2.2 = flipPrefix pr.1 c₁.2.2.2.2 ∧
              d = shortUnitDiff (shortPencilOfType τ len) pr.2 false ∧
              ∃ (bdO : LegAssign (shortPencilOfType τ len).OutIdx pr.2)
                (bdI : LegAssign (shortPencilOfType τ len).InIdx (Finset.univ \ pr.2)),
                ShortSrcMatches (shortPencilOfType τ len) pr.2 false c₁.2.1 bdO bdI ∧
                ShortSrcMatches (shortPencilOfType τ len) pr.2 true c₂.2.1 bdO bdI) ∨
          (c₁.2.2.1 = false ∧ c₁.1 = c₂.1 ∧ c₁.2.1 = c₂.2.1 ∧ c₂.2.2.1 = true ∧
            ∃ pr ∈ P.snkPrems,
              (∀ k : Fin m, pr.1.val ≤ k.val → c₁.2.2.2.2 k = false) ∧
              c₂.2.2.2.2 = flipSuffix pr.1 c₁.2.2.2.2 ∧
              d = shortUnitDiff (shortPencilOfType τ len) pr.2 false ∧
              ∃ (bdI : LegAssign (shortPencilOfType τ len).InIdx pr.2)
                (bdO : LegAssign (shortPencilOfType τ len).OutIdx (Finset.univ \ pr.2)),
                ShortSnkMatches (shortPencilOfType τ len) pr.2 false c₁.2.2.2.1 bdI bdO ∧
                ShortSnkMatches (shortPencilOfType τ len) pr.2 true c₂.2.2.2.1 bdI bdO)) ∧
        ∀ a : Fin r, (u₂ a : ℤ) = (u₁ a : ℤ) + d a) →
      RevPetriStep (uniformShortPetri P τ) (encodeMarking τ len c₁ u₁) (encodeMarking τ len c₂ u₂) := by
    rintro ⟨b₁, p₁, cc₁, q₁, w₁⟩ ⟨b₂, p₂, cc₂, q₂, w₂⟩ u₁ u₂ ⟨d, hCase, hCnt⟩
    rcases hCase with hIv | hSrc | hSnk
    · rcases hIv with ⟨rfl, rfl, rfl, rfl, rfl, iv, hiv, hwF, rfl⟩
      have huEq : u₂ = u₁ := funext fun a => by have := hCnt a; simp at this; omega
      subst huEq
      refine ⟨ivPetriTrans iv b₁ cc₁ w₁,
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨iv, hiv, Finset.mem_image.mpr
            ⟨(b₁, cc₁, w₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwF⟩, rfl⟩⟩))), ?_, ?_⟩
      · intro i; obtain ⟨pl, rfl⟩ := (uniformPlaceEquiv m r).surjective i
        simp only [ivPetriTrans, mkPetriVec_apply_eq, encodeMarking_apply_eq]
        cases pl with
        | inl c' => by_cases h : c' = (b₁, cc₁, w₁) <;> simp [h]
        | inr ap => rcases ap with ⟨_, p⟩; fin_cases p <;> simp
      · intro i; obtain ⟨pl, rfl⟩ := (uniformPlaceEquiv m r).surjective i
        simp only [ivPetriTrans, mkPetriVec_apply_eq, encodeMarking_apply_eq]
        cases pl with
        | inl c' =>
          by_cases hc1 : c' = (b₁, cc₁, w₁) <;> by_cases hc2 : c' = (b₁, cc₁, flipInterval iv.1 iv.2 w₁) <;>
            simp [hc1, hc2]
        | inr ap => rcases ap with ⟨_, p⟩; fin_cases p <;> simp
    · rcases hSrc with ⟨rfl, rfl, rfl, rfl, pr, hpr, hwF, rfl, rfl, bdO, bdI, hm1, hm2⟩
      have hArm : ∀ a ∈ pr.2,
          (blockSrcDir (τ a) = .zero ∧ (p₂ a).val = (p₁ a).val) ∨
          (blockSrcDir (τ a) = .down ∧ 1 ≤ (p₁ a).val ∧ (p₂ a).val = (p₁ a).val - 1) ∨
          (blockSrcDir (τ a) = .up ∧ 1 ≤ shortBlockDimIn (τ a) (len a) - 1 - (p₁ a).val ∧
            (p₂ a).val = (p₁ a).val + 1) := fun a ha =>
        (blockSrc_pair_iff (τ a) (len a) (p₁ a) (p₂ a)).mp ⟨bdO ⟨a, ha⟩, hm1.1 ⟨a, ha⟩, hm2.1 ⟨a, ha⟩⟩
      have hOut : ∀ a, a ∉ pr.2 → p₂ a = p₁ a := fun a ha =>
        (hm2.2 ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩).trans
          (hm1.2 ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩).symm
      refine ⟨srcPetriTrans τ pr.1 pr.2 cc₁ w₁,
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨pr, hpr, Finset.mem_image.mpr
            ⟨(cc₁, w₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwF⟩, rfl⟩⟩))), ?_, ?_⟩
      · intro i; obtain ⟨pl, rfl⟩ := (uniformPlaceEquiv m r).surjective i
        simp only [srcPetriTrans, mkPetriVec_apply_eq, encodeMarking_apply_eq]
        cases pl with
        | inl c' => by_cases h : c' = (false, cc₁, w₁) <;> simp [h]
        | inr ap =>
          rcases ap with ⟨a, p⟩
          by_cases ha : a ∈ pr.2
          · fin_cases p
            · rcases hArm a ha with ⟨hd, _⟩ | ⟨hd, h1, _⟩ | ⟨hd, _, _⟩
              · simp [ha, hd]
              · simp [ha, hd, h1]
              · simp [ha, hd]
            · rcases hArm a ha with ⟨hd, _⟩ | ⟨hd, _, _⟩ | ⟨hd, h1, _⟩
              · simp [ha, hd]
              · simp [ha, hd]
              · simp [ha, hd, h1]
            · simp [ha]
            · simp [ha]
            · simp [ha]
          · fin_cases p <;> simp [ha]
      · intro i; obtain ⟨pl, rfl⟩ := (uniformPlaceEquiv m r).surjective i
        simp only [srcPetriTrans, mkPetriVec_apply_eq, encodeMarking_apply_eq]
        cases pl with
        | inl c' =>
          by_cases hc1 : c' = (false, cc₁, w₁) <;> by_cases hc2 : c' = (true, cc₁, flipPrefix pr.1 w₁) <;>
            simp [hc1, hc2]
        | inr ap =>
          rcases ap with ⟨a, p⟩
          by_cases ha : a ∈ pr.2
          · fin_cases p
            · rcases hArm a ha with ⟨hd, heq⟩ | ⟨hd, _, heq⟩ | ⟨hd, _, heq⟩ <;> simp [ha, hd, heq]
            · rcases hArm a ha with ⟨hd, heq⟩ | ⟨hd, h1, heq⟩ | ⟨hd, h1, heq⟩
              · simp [ha, hd, heq]
              · have := (p₁ a).isLt; simp [ha, hd]; omega
              · have := (p₁ a).isLt; simp [ha, hd]; omega
            · simp [ha]
            · simp [ha]
            · have hC := hCnt a
              by_cases hu : τ a = .unit <;>
                simp [shortUnitDiff, shortUnitInd, shortPencilOfType, ha, hu] at hC ⊢ <;> omega
          · have hC := hCnt a
            fin_cases p <;> simp [shortUnitDiff, shortUnitInd, shortPencilOfType, ha, hOut a ha] at hC ⊢; omega
    · rcases hSnk with ⟨rfl, rfl, rfl, rfl, pr, hpr, hwF, rfl, rfl, bdI, bdO, hm1, hm2⟩
      have hArm : ∀ a ∈ pr.2,
          (blockSrcDir (τ a) = .zero ∧ (q₂ a).val = (q₁ a).val) ∨
          (blockSrcDir (τ a) = .down ∧ 1 ≤ shortBlockDimOut (τ a) (len a) - 1 - (q₁ a).val ∧
            (q₂ a).val = (q₁ a).val + 1) ∨
          (blockSrcDir (τ a) = .up ∧ 1 ≤ (q₁ a).val ∧ (q₂ a).val = (q₁ a).val - 1) := fun a ha =>
        (blockSnk_pair_iff (τ a) (len a) (q₁ a) (q₂ a)).mp ⟨bdI ⟨a, ha⟩, hm1.1 ⟨a, ha⟩, hm2.1 ⟨a, ha⟩⟩
      have hOut : ∀ a, a ∉ pr.2 → q₂ a = q₁ a := fun a ha =>
        (hm2.2 ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩).trans
          (hm1.2 ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩).symm
      refine ⟨snkPetriTrans τ pr.1 pr.2 b₁ w₁,
        Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨pr, hpr, Finset.mem_image.mpr
            ⟨(b₁, w₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwF⟩, rfl⟩⟩)), ?_, ?_⟩
      · intro i; obtain ⟨pl, rfl⟩ := (uniformPlaceEquiv m r).surjective i
        simp only [snkPetriTrans, mkPetriVec_apply_eq, encodeMarking_apply_eq]
        cases pl with
        | inl c' => by_cases h : c' = (b₁, false, w₁) <;> simp [h]
        | inr ap =>
          rcases ap with ⟨a, p⟩
          by_cases ha : a ∈ pr.2
          · fin_cases p
            · simp [ha]
            · simp [ha]
            · rcases hArm a ha with ⟨hd, _⟩ | ⟨hd, _, _⟩ | ⟨hd, h1, _⟩
              · simp [ha, hd]
              · simp [ha, hd]
              · simp [ha, hd, h1]
            · rcases hArm a ha with ⟨hd, _⟩ | ⟨hd, h1, _⟩ | ⟨hd, _, _⟩
              · simp [ha, hd]
              · simp [ha, hd, h1]
              · simp [ha, hd]
            · simp [ha]
          · fin_cases p <;> simp [ha]
      · intro i; obtain ⟨pl, rfl⟩ := (uniformPlaceEquiv m r).surjective i
        simp only [snkPetriTrans, mkPetriVec_apply_eq, encodeMarking_apply_eq]
        cases pl with
        | inl c' =>
          by_cases hc1 : c' = (b₁, false, w₁) <;> by_cases hc2 : c' = (b₁, true, flipSuffix pr.1 w₁) <;>
            simp [hc1, hc2]
        | inr ap =>
          rcases ap with ⟨a, p⟩
          by_cases ha : a ∈ pr.2
          · fin_cases p
            · simp [ha]
            · simp [ha]
            · rcases hArm a ha with ⟨hd, heq⟩ | ⟨hd, _, heq⟩ | ⟨hd, _, heq⟩ <;> simp [ha, hd, heq]
            · rcases hArm a ha with ⟨hd, heq⟩ | ⟨hd, h1, heq⟩ | ⟨hd, h1, heq⟩
              · simp [ha, hd, heq]
              · have := (q₁ a).isLt; simp [ha, hd]; omega
              · have := (q₁ a).isLt; simp [ha, hd]; omega
            · have hC := hCnt a
              by_cases hu : τ a = .unit <;>
                simp [shortUnitDiff, shortUnitInd, shortPencilOfType, ha, hu] at hC ⊢ <;> omega
          · have hC := hCnt a
            fin_cases p <;> simp [shortUnitDiff, shortUnitInd, shortPencilOfType, ha, hOut a ha] at hC ⊢; omega
  rcases hStep with ⟨d, hm, hCnt⟩
  rcases ctrl₁ with ⟨b₁, p₁, c₁, q₁, w₁⟩; rcases ctrl₂ with ⟨b₂, p₂, c₂, q₂, w₂⟩
  rcases hm with hIv | hSrc | hSnk
  · rcases hIv with ⟨rfl, rfl, rfl, rfl, rfl, iv, hiv, ⟨s, hs⟩, rfl⟩
    cases s
    · exact hFwd _ _ _ _ ⟨0, Or.inl ⟨rfl, rfl, rfl, rfl, rfl, iv, hiv, hs, rfl⟩, hCnt⟩
    · exact (hFwd (b₁, p₁, c₁, q₁, flipInterval iv.1 iv.2 w₁) (b₁, p₁, c₁, q₁, w₁) h₂ h₁
        ⟨0, Or.inl ⟨rfl, rfl, rfl, rfl, rfl, iv, hiv,
          fun k h1 h2 => by simp [flipInterval, h1, h2, hs k h1 h2],
          (flipInterval_involutive iv.1 iv.2 w₁).symm⟩,
          fun a => by have := hCnt a; simp at this ⊢; omega⟩).symm
  · rcases hSrc with ⟨rfl, rfl, rfl, pr, hpr, hpref, rfl, rfl, bdO, bdI, hm1, hm2⟩
    cases b₁
    · exact hFwd _ _ _ _ ⟨shortUnitDiff (shortPencilOfType τ len) pr.2 false,
        Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, pr, hpr, hpref, rfl, rfl, bdO, bdI, hm1, hm2⟩), hCnt⟩
    · exact (hFwd (false, p₂, c₁, q₁, flipPrefix pr.1 w₁) (true, p₁, c₁, q₁, w₁) h₂ h₁
        ⟨shortUnitDiff (shortPencilOfType τ len) pr.2 false,
          Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, pr, hpr,
            fun k hk => by simp [flipPrefix, hk, hpref k hk],
            (flipPrefix_involutive pr.1 w₁).symm, rfl, bdO, bdI, hm2, hm1⟩),
          fun a => by have := hCnt a; simp [shortUnitDiff] at this ⊢; omega⟩).symm
  · rcases hSnk with ⟨rfl, rfl, rfl, pr, hpr, hsuff, rfl, rfl, bdI, bdO, hm1, hm2⟩
    cases c₁
    · exact hFwd _ _ _ _ ⟨shortUnitDiff (shortPencilOfType τ len) pr.2 false,
        Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, pr, hpr, hsuff, rfl, rfl, bdI, bdO, hm1, hm2⟩), hCnt⟩
    · exact (hFwd (b₁, p₁, false, q₂, flipSuffix pr.1 w₁) (b₁, p₁, true, q₁, w₁) h₂ h₁
        ⟨shortUnitDiff (shortPencilOfType τ len) pr.2 false,
          Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, pr, hpr,
            fun k hk => by simp [flipSuffix, hk, hsuff k hk],
            (flipSuffix_involutive pr.1 w₁).symm, rfl, bdI, bdO, hm2, hm1⟩),
          fun a => by have := hCnt a; simp [shortUnitDiff] at this ⊢; omega⟩).symm

/-- **HEADLINE THEOREM 4A (`uniformShortPetri_reach_iff_wordMove`):**
Exact soundness and completeness of the length-independent reversible Petri net
`uniformShortPetri P τ` (`18b-one-long-arm.md` §3): for EVERY free length vector `len : Fin r → ℕ`
and EVERY two states `st₁, st₂ : WordState m (shortPencilOfType τ len)`,
`WordEquiv P (shortPencilOfType τ len) st₁ st₂` holds **IF AND ONLY IF** there exist nonnegative
counter offsets `h₁, h₂ : Fin r → ℕ` with `h₂ - h₁ = st₂.2 - st₁.2` such that
`RevPetriReach (uniformShortPetri P τ) (encodeMarking τ len st₁.1 h₁) (encodeMarking τ len st₂.1 h₂)`! -/
theorem uniformShortPetri_reach_iff_wordMove {m r : ℕ} (P : OneLongSeparateTheta m r)
    (τ : ShortPencilType r) (len : Fin r → ℕ)
    (st₁ st₂ : WordState m (shortPencilOfType τ len)) :
    WordEquiv P (shortPencilOfType τ len) st₁ st₂ ↔
      ∃ (h₁ h₂ : Fin r → ℕ),
        (∀ a : Fin r, (h₂ a : ℤ) = (h₁ a : ℤ) + (st₂.2 a - st₁.2 a)) ∧
        RevPetriReach (uniformShortPetri P τ)
          (encodeMarking τ len st₁.1 h₁) (encodeMarking τ len st₂.1 h₂) := by
  let S := shortPencilOfType τ len
  unfold WordEquiv
  rw [wordMove_reachable_iff_projWalk, projWalk_iff_offset_counterReach]
  constructor
  · rintro ⟨h₁, h₂, hEq, hReach⟩
    have hFwdReach : ∀ {s₂ : WordCtrl m S × (Fin r → ℕ)},
        Relation.ReflTransGen (WordCounterStep P S) (st₁.1, h₁) s₂ →
        RevPetriReach (uniformShortPetri P τ)
          (encodeMarking τ len st₁.1 h₁) (encodeMarking τ len s₂.1 s₂.2) := by
      intro s₂ hr
      induction hr with
      | refl => exact .refl
      | @tail mid s₂' _ hstep ih =>
        exact ih.tail (wordCounterStep_to_revPetriStep P τ len hstep)
    exact ⟨h₁, h₂, hEq, hFwdReach hReach⟩
  · rintro ⟨h₁, h₂, hEq, hReach⟩
    refine ⟨h₁, h₂, hEq, ?_⟩
    have hGen : ∀ (v : Fin (uniformPetriPlaces m r) → ℕ),
        RevPetriReach (uniformShortPetri P τ) (encodeMarking τ len st₁.1 h₁) v →
        ∃ (c : WordCtrl m S) (h : Fin r → ℕ),
          v = encodeMarking τ len c h ∧
          Relation.ReflTransGen (WordCounterStep P S) (st₁.1, h₁) (c, h) := by
      intro v hr
      induction hr with
      | refl => exact ⟨st₁.1, h₁, rfl, .refl⟩
      | @tail mid v' _ hstep ih =>
        rcases ih with ⟨cm, hm, rfl, hReachM⟩
        rcases hstep with ⟨t, ht, hle, hv⟩
        rcases Finset.mem_union.mp ht with hRaw | hSwap
        · rcases rawPetriStep_sound P τ len cm hm v' t hRaw hle hv with ⟨c', h', rfl, hWStep⟩
          exact ⟨c', h', rfl, hReachM.tail hWStep⟩
        · rcases petriStep_preserves_encoded P τ len cm hm v' t ht hle hv with ⟨c', h', rfl⟩
          rcases Finset.mem_image.mp hSwap with ⟨t', ht', rfl⟩
          have hRevLe : ∀ i, t'.1 i ≤ encodeMarking τ len c' h' i := fun i => by
            have := hv i; dsimp only [Prod.swap] at this; omega
          have hRevEq : ∀ i, encodeMarking τ len cm hm i = encodeMarking τ len c' h' i - t'.1 i + t'.2 i :=
            fun i => by have := hv i; have := hle i; dsimp only [Prod.swap] at *; omega
          rcases rawPetriStep_sound P τ len c' h' (encodeMarking τ len cm hm) t' ht' hRevLe hRevEq with
            ⟨cm', hm', hEncEq, hRevStep⟩
          rcases encodeMarking_injective τ len hEncEq with ⟨rfl, rfl⟩
          exact ⟨c', h', rfl, hReachM.tail hRevStep.symm⟩
    rcases hGen _ hReach with ⟨c', h', hEncEq, hReach'⟩
    rcases encodeMarking_injective τ len hEncEq with ⟨rfl, rfl⟩
    exact hReach'

/-! ### 4b. Honest Conditional Decidability & Effective Cutoff Bridge -/

private def oneLongSeparateThetaEquiv (m r : ℕ) :
    OneLongSeparateTheta m r ≃
      ({ ivs : Finset (Fin (m + 1) × Fin (m + 1)) // ∀ p ∈ ivs, p.1.val < p.2.val } ×
        (Fin r → Bool) ×
        Finset (Fin (m + 1) × Finset (Fin r)) ×
        Finset (Fin (m + 1) × Finset (Fin r))) where
  toFun P := (⟨P.intervals, P.intervals_lt⟩, P.fixedShort, P.srcPrems, P.snkPrems)
  invFun x := ⟨x.1.1, x.1.2, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeOneLongSeparateTheta (m r : ℕ) : Fintype (OneLongSeparateTheta m r) :=
  Fintype.ofEquiv _ (oneLongSeparateThetaEquiv m r).symm

/-- **Honest Conditional Bridge Structure (`RevPetriOneLongOracle`):**
Packages the external effective theorems of `18b-one-long-arm.md` as explicit hypotheses (ZERO
custom axioms!):
1. `ratGenFun`: from the reversible Petri net `uniformShortPetri P τ` and its symmetric
   mutual-reachability relation `RevPetriReach (uniformShortPetri P τ)` (Leroux 2022 Thm. 19 +
   Woods 2012 rational generating function for finite Presburger fiber differences), produces an
   explicit rational generating-function representation `RatGenFunRep (paramSignedCount P τ)`;
2. `kronecker_complete`: Kronecker short-pencil decomposition completeness — every failure of
   rational entailment on `oneLongThetaInc m r` is witnessed by some compatible `ShortPencilType`
   and free length vector with nonzero parametric signed class count. -/
structure RevPetriOneLongOracle (m r : ℕ) where
  ratGenFun :
    ∀ (P : OneLongSeparateTheta m r) (τ : ShortPencilType r),
      τ.Compatible P →
      (∀ (u v : Fin (uniformPetriPlaces m r) → ℕ),
        RevPetriReach (uniformShortPetri P τ) u v → RevPetriReach (uniformShortPetri P τ) v u) →
      RatGenFunRep (paramSignedCount P τ)
  kronecker_complete :
    ∀ P : OneLongSeparateTheta m r,
      ¬ HyperTNEntailsK ℚ (oneLongThetaInc m r) (exactPremSet (oneLongThetaInc m r) P.toPremSet) →
      ∃ (τ : ShortPencilType r), τ.Compatible P ∧ ∃ v : ParamVec r, paramSignedCount P τ v ≠ 0

/-- Computable decision procedure for one-long-arm entailment induced by `oracle`:
returns `true` iff every compatible short-pencil type has identically zero generating-function
numerator `rep.num.isZero = true`. -/
def decideOneLongOfOracle {m r : ℕ} (oracle : RevPetriOneLongOracle m r)
    (P : OneLongSeparateTheta m r) : Bool :=
  decide (∀ τ : ShortPencilType r,
    (if hComp : τ.Compatible P then (oracle.ratGenFun P τ hComp (fun _ _ h => h.symm)).num.isZero else true) = true)

/-- Computable short-wire cap extracted from the least monomials of all nonzero numerators for `P`. -/
def effectiveShortCapOfPrem {m r : ℕ} (oracle : RevPetriOneLongOracle m r)
    (P : OneLongSeparateTheta m r) : ℕ :=
  Finset.univ.sup fun τ : ShortPencilType r =>
    if hComp : τ.Compatible P then
      match (oracle.ratGenFun P τ hComp (fun _ _ h => h.symm)).num.leastMonomial with
      | some vStar => shortBlockCap (paramLen vStar)
      | none => 1
    else 1

/-- Uniform computable short-wire cutoff `D(m, r)` maximized over all `P : OneLongSeparateTheta m r`. -/
def effectiveShortCapOfOracle {m r : ℕ} (oracle : RevPetriOneLongOracle m r) : ℕ :=
  Finset.univ.sup (effectiveShortCapOfPrem oracle)

/-- **HEADLINE THEOREM 4B (`oneLong_decidable_of_revPetriDecidable`):**
Given `oracle : RevPetriOneLongOracle m r` (zero axioms!), `decideOneLongOfOracle oracle`
unconditionally decides separate-hub entailment on `oneLongThetaInc m r` over **EVERY**
characteristic-0 field `K` (including `ℚ`, `ℝ`, `ℂ`, `AlgebraicClosure ℚ`), and yields:
1. `decideOneLongOfOracle oracle P = true ↔ HyperTNEntailsK K (oneLongThetaInc m r) (exactPremSet _ P.toPremSet)`,
2. `decideOneLongOfOracle oracle P = false ↔ TwinLE K (oneLongThetaInc m r) P.toPremSet (oneLongUnrestrictedCutoff m r)`,
3. Over any algebraically closed char-0 field `K₀`, every failing `P` (`decideOneLongOfOracle oracle P = false`)
   admits an explicit two-sided compressed separating twin with short cap
   `D := effectiveShortCapOfOracle oracle` and uniform long-wire cap `2 ^ (1 + m / 2) * D ^ r`! -/
theorem oneLong_decidable_of_revPetriDecidable {m r : ℕ}
    (oracle : RevPetriOneLongOracle m r)
    {K K₀ : Type} [Field K] [CharZero K] [Field K₀] [CharZero K₀] [IsAlgClosed K₀]
    (P : OneLongSeparateTheta m r) :
    (decideOneLongOfOracle oracle P = true ↔
      HyperTNEntailsK K (oneLongThetaInc m r) (exactPremSet (oneLongThetaInc m r) P.toPremSet)) ∧
    (decideOneLongOfOracle oracle P = false ↔
      TwinLE K (oneLongThetaInc m r) P.toPremSet (oneLongUnrestrictedCutoff m r)) ∧
    (decideOneLongOfOracle oracle P = false →
      let D := effectiveShortCapOfOracle oracle
      TwinLE K₀ (oneLongThetaInc m r) P.toPremSet (max D (2 ^ (1 + m / 2) * D ^ r))) := by
  have hRatDec : ∀ P' : OneLongSeparateTheta m r,
      decideOneLongOfOracle oracle P' = true ↔
        HyperTNEntailsK ℚ (oneLongThetaInc m r) (exactPremSet (oneLongThetaInc m r) P'.toPremSet) := by
    intro P'
    constructor
    · intro hTrue; by_contra hNotEnt
      rcases oracle.kronecker_complete P' hNotEnt with ⟨τ, hComp, v, hvNe⟩
      let hRep := oracle.ratGenFun P' τ hComp (fun _ _ h => h.symm)
      have hNumZero : hRep.num.isZero = true := by
        have hAll := (decide_eq_true_iff.mp hTrue) τ
        simpa [hComp] using hAll
      have hCoeff0 : ∀ α, hRep.num.coeff α = 0 := hRep.num.isZero_iff.mp hNumZero
      have hQ0 : geomDenom hRep.periods 0 = 1 := geomDenom_zero hRep.periods hRep.periods_ne_zero
      exact hvNe ((initialMonomial_fraction hRep.mul_eq hQ0).1 hCoeff0 v)
    · intro hEntQ
      rw [decideOneLongOfOracle, decide_eq_true_iff]
      intro τ
      by_cases hComp : τ.Compatible P'
      · simp only [hComp, ↓reduceDIte]
        by_contra hNotTrue
        have hFalse : (oracle.ratGenFun P' τ hComp (fun _ _ h => h.symm)).num.isZero = false :=
          Bool.eq_false_iff.mpr hNotTrue
        rcases genFun_nonzeroNumerator_implies_failingShape P' τ
            (oracle.ratGenFun P' τ hComp (fun _ _ h => h.symm)) hFalse with
          ⟨vStar, _, _, hvNe, _⟩
        exact (oneLong_nonzeroImbalance_realizes_twin (K := K₀) P' τ hComp vStar hvNe).2.2 hEntQ
      · simp [hComp]
  have hMain := oneLong_decidable_implies_computable_cutoff (decideOneLongOfOracle oracle) hRatDec (K := K) P
  refine ⟨hMain.1, hMain.2, ?_⟩
  intro hFalse D
  have hNotAll : ¬ (∀ τ : ShortPencilType r,
      (if hComp : τ.Compatible P then (oracle.ratGenFun P τ hComp (fun _ _ h => h.symm)).num.isZero else true) = true) := by
    intro hAll
    have hT : decideOneLongOfOracle oracle P = true := decide_eq_true_iff.mpr hAll
    rw [hT] at hFalse; cases hFalse
  push Not at hNotAll
  rcases hNotAll with ⟨τ, hNeTrue⟩
  have hComp : τ.Compatible P := by
    by_contra hnc; simp [hnc] at hNeTrue
  simp only [hComp, ↓reduceDIte] at hNeTrue
  have hNumFalse : (oracle.ratGenFun P τ hComp (fun _ _ h => h.symm)).num.isZero = false :=
    Bool.eq_false_iff.mpr hNeTrue
  rcases genFun_nonzeroNumerator_implies_failingShape P τ
      (oracle.ratGenFun P τ hComp (fun _ _ h => h.symm)) hNumFalse with
    ⟨vStar, hLeast, _, hvNe, _⟩
  have hTwinStar := (oneLong_nonzeroImbalance_realizes_twin (K := K₀) P τ hComp vStar hvNe).2.1
  have hDLe : shortBlockCap (paramLen vStar) ≤ D := by
    have h1 : shortBlockCap (paramLen vStar) ≤ effectiveShortCapOfPrem oracle P := by
      have hSup := Finset.le_sup (f := fun τ' : ShortPencilType r =>
        if hC : τ'.Compatible P then
          match (oracle.ratGenFun P τ' hC (fun _ _ h => h.symm)).num.leastMonomial with
          | some v => shortBlockCap (paramLen v)
          | none => 1
        else 1) (Finset.mem_univ τ)
      simp only [hComp, ↓reduceDIte, hLeast] at hSup
      exact hSup
    exact le_trans h1 (Finset.le_sup (f := effectiveShortCapOfPrem oracle) (Finset.mem_univ P))
  rcases hTwinStar with ⟨Dom, hFin, hDec, hCap, T₀, T₁, hPrem, hNeFull⟩
  refine ⟨Dom, hFin, hDec, fun l => le_trans (hCap l) ?_, T₀, T₁, hPrem, hNeFull⟩
  exact max_le_max hDLe (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hDLe r))

end UniformPetriAndDecidability

end OneLongArmTwoSidedAndGenFun
end R18
end Causality
