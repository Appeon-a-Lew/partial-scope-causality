import Causality.TCPureSyntaxAndCharPCycles
import Causality.R19.Singular332NilpotentBridge

/-!
# Track 21C (Module #155): Characteristic-`p` Frobenius Trace Bridge, First Genuine Characteristic-2 vs. Characteristic-`≠ 2` Connected Exact-Boundary Separator `(1025, 44068)` on `Θ(3,3,2)`, and Unconditional All-Field Rigidity of Non-Fano `F₇⁻ ∪ {0123}`
(`Causality.R21.CharTwoFrobeniusAndNonFano`)

Formalizes Track 21C's two landmark theorems from `21c-pure-syntax-lift-and-nonfano.md`,
`21c-theta332-final-250.md`, `21c-pure-syntax-and-char2-verify.py`, and
`21c-char2-f7m-certs.json` with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
ZERO custom axioms, and ZERO `Mathlib.Analysis.*` imports:

1. **Part 1 — Characteristic-`p` Frobenius Trace Bridge:**
   - `frobenius_trace_eq_of_pow_p_eq`: over **every** `[Field K]` with `[CharP K p]`
     (`[Fact p.Prime]`) and **every** finite index type `n`, arbitrary (possibly singular!)
     matrices `X Y : Matrix n n K` satisfy `X ^ p = Y ^ p → Matrix.trace X = Matrix.trace Y`.
   - `frobenius_trace_eq_of_sq_eq`: the characteristic-2 specialization (`X ^ 2 = Y ^ 2 → X.trace = Y.trace`).

2. **Part 2 — General Hypergraph 2-Layer Cut & Flip Engine (`HyperTNEntailsK`):**
   - `evalMixedFullK`, `evalMixedFullK_monoFlip`, `oneLayerMat`, `trace_oneLayerMat`,
     `twoLayerMat`, `twoLayerMat_pairState`, `ValidTwoLayerMove`, `twoLayerMat_monoFlip`.
   - Sound computable path verifiers `checkOneLayerPath` and `checkTwoLayerPath`.
   - `hyperTNEntailsK_char2_of_twoLayerSqEq`: general characteristic-2 Frobenius entailment theorem
     from a 2-layer proof of `M_x ^ 2 = M_y ^ 2`.
   - `hyperTNEntailsK_allFields_of_twoLayerNil2`: general all-field entailment theorem from a
     2-layer square-zero nilpotent bridge `M_x^2 = M_y M_x ∧ M_y^2 = M_x M_y` (using
     `trace_eq_zero_of_sq_eq_zero` from `Causality.R19.Singular332NilpotentBridge`).
   - `hyperTNEntailsK_of_wireSubset`: dim-1 specialization to arbitrary wire-subset sub-hypergraphs.

3. **Part 3 — FIRST Genuine Characteristic-2 vs. Characteristic-`≠ 2` Connected Exact-Boundary Separator `(1025, 44068)` on `Θ(3,3,2)`:**
   - Connected 7-site, 8-wire exact-boundary graph `theta332Inc` (`theta332Inc_connected`) and
     exact separate-hub premise suite `theta332Prem_1025_44068` (`f = 1025, g = 44068`).
   - **`theta332_1025_44068_entails_char2`**: 4-flip 2-layer proof of `M_x^2 = M_y^2` across
     single-wire cut `e₃ = (L, B₁)` + Frobenius trace bridge proving `HyperTNEntailsK K` over
     **every** `[Field K] [CharP K 2]` (all finite dimensions, arbitrary singular tensors).
   - **`theta332_1025_44068_not_entails_charNe2`**: explicit width-2 integer twin (`L₀ = L₁ = 1`,
     `A₁ = (+1, -1)`, `Z₀ = -1`, `Z₁ = 1`, `Z₀ - Z₁ = -2`) agreeing identically on all premises
     over every `[CommRing R]` and separating over **every** `[Field K]` with `(2 : K) ≠ 0`,
     instantiated explicitly over `ℚ`, `ℝ`, `ℂ`, and `ZMod 3`.
   - **`char2_vs_charZero_connected_separator`**: master separation over `ZMod 2` vs. `ℝ, ℚ, ℂ`.

4. **Part 4 — Unconditional All-Field Rigidity of Non-Fano `F₇⁻ ∪ {0123}` & Negative Control:**
   - **`nonFano_0123_entails_allFields`**: 4-wire cut `{(0,5),(0,6),(1,4),(1,6)}` `16 + 16`-flip
     2-copy square-zero nilpotent bridge proving unconditional all-field, arbitrary-dimension,
     arbitrary-singular rigidity of `F₇⁻ ∪ {0123}` on full 21-wire `K₇`.
   - **`nonFano_0123_entails_allFields_subgraph`**: immediate dim-1 specialization to **every**
     binary-edge subgraph of `K₇`.
   - **`nonFano_0123_hyp_entails_allFields`**: 2-hyperedge cut `{h₀₅₆, h₁₄₆}` `16 + 16`-flip proof
     on the 6-ary-3-hyperedge realization of `F₇⁻`.
   - **`nonFano_without_0123_not_entails`**: deleting `{0123}` leaves `F₇⁻` separating at width 1
     over every field containing a primitive cube root of unity (`ℂ`, `ZMod 7`, etc.), on every
     hypergraph realization (including both `K₇` and 6-hyperedge `F₇⁻`).
-/

set_option autoImplicit false

namespace Causality
namespace R21
namespace CharTwoFrobeniusAndNonFano

open scoped BigOperators Matrix
open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCTheta222AndFigure8ClosedLobes
open Causality.TCPureSyntaxAndCharPCycles
open Causality.R19.Singular332NilpotentBridge

/-! ==========================================================================
## Part 1 — Characteristic-`p` Frobenius Trace Bridge
========================================================================== -/

section FrobeniusTraceBridge

/-- **Characteristic-`p` Frobenius Trace Bridge:**
Over **every** field `K` of prime characteristic `p` and **every** finite index type `n`,
arbitrary (possibly singular!) square matrices `X Y : Matrix n n K` with `X ^ p = Y ^ p`
have equal trace `X.trace = Y.trace`. -/
theorem frobenius_trace_eq_of_pow_p_eq {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n K} (h : X ^ p = Y ^ p) :
    Matrix.trace X = Matrix.trace Y := by
  have hPow : (Matrix.trace X) ^ p = (Matrix.trace Y) ^ p := by
    have hX := trace_frobenius_pow X 1
    have hY := trace_frobenius_pow Y 1
    simp only [pow_one] at hX hY
    rw [← hX, h, hY]
  exact frobenius_inj K p hPow

/-- Characteristic-2 specialization of `frobenius_trace_eq_of_pow_p_eq`:
in any characteristic-2 field, `X ^ 2 = Y ^ 2 → X.trace = Y.trace`. -/
theorem frobenius_trace_eq_of_sq_eq {K : Type*} [Field K] [CharP K 2]
    {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n K} (h : X ^ 2 = Y ^ 2) :
    Matrix.trace X = Matrix.trace Y := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact frobenius_trace_eq_of_pow_p_eq (p := 2) h

end FrobeniusTraceBridge

/-! ==========================================================================
## Part 2 — General Hypergraph 2-Layer Cut & Flip Engine
========================================================================== -/

section TwoLayerComputableDefs

/-- Wire level in `{0, 1, 2}` for a site `e` at layer `r : Bool` on a cut leg `l`:
- `0` = external bottom port `i(l)` (`r = false, cutSide l e = false`),
- `1` = internal middle wire `j(l)` (`r = false, cutSide l e = true` or `r = true, cutSide l e = false`),
- `2` = external top port `k(l)` (`r = true, cutSide l e = true`). -/
def wireLevel {E L : Type} (cutSide : L → E → Bool) (l : L) (e : E) (r : Bool) : Fin 3 :=
  match r, cutSide l e with
  | false, false => ⟨0, by decide⟩
  | false, true  => ⟨1, by decide⟩
  | true,  false => ⟨1, by decide⟩
  | true,  true  => ⟨2, by decide⟩

lemma wireLevel_eq_one_iff {E L : Type} (cutSide : L → E → Bool) (l : L) (e : E) (r : Bool) :
    wireLevel cutSide l e r = ⟨1, by decide⟩ ↔ r = !(cutSide l e) := by
  cases r <;> cases hcs : cutSide l e <;> simp [wireLevel, hcs]

lemma wireLevel_injective_layer {E L : Type} (cutSide : L → E → Bool) (l : L) (e : E)
    {r₁ r₂ : Bool} (h : wireLevel cutSide l e r₁ = wireLevel cutSide l e r₂) :
    r₁ = r₂ := by
  cases r₁ <;> cases r₂ <;> cases hcs : cutSide l e <;> simp [wireLevel, hcs] at h <;> rfl

/-- Lifted 2-layer site set `{(e, lv e) | e ∈ S}` of a scope `S : Finset E`. -/
def liftScope {E : Type} [DecidableEq E] (S : Finset E) (lv : E → Bool) : Finset (E × Bool) :=
  S.image (fun e => (e, lv e))

lemma mem_liftScope_iff {E : Type} [DecidableEq E] {S : Finset E} {lv : E → Bool}
    {er : E × Bool} :
    er ∈ liftScope S lv ↔ er.1 ∈ S ∧ er.2 = lv er.1 := by
  simp only [liftScope, Finset.mem_image]
  constructor
  · rintro ⟨e, he, hEq⟩
    cases hEq
    exact ⟨he, rfl⟩
  · rintro ⟨h1, h2⟩
    exact ⟨er.1, h1, Prod.ext rfl h2.symm⟩

/-- Pair 2-layer state `(st₀, st₁)` combining layer-0 state `st₀` and layer-1 state `st₁`. -/
def pairState {E : Type} [Fintype E] [DecidableEq E] (st₀ st₁ : Finset E) : Finset (E × Bool) :=
  Finset.univ.filter (fun er => if er.2 then er.1 ∈ st₁ else er.1 ∈ st₀)

lemma mem_pairState_iff {E : Type} [Fintype E] [DecidableEq E] {st₀ st₁ : Finset E}
    {er : E × Bool} :
    er ∈ pairState st₀ st₁ ↔ (if er.2 then er.1 ∈ st₁ else er.1 ∈ st₀) := by
  simp [pairState]

/-- Decidable exact-boundary lift condition for placing scope `S` at layers `lv : E → Bool`
inside the 2-layer open contraction across cut `(C, cutSide)`. -/
def ValidTwoLayerMove {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (C : Finset L) (cutSide : L → E → Bool)
    (S : Finset E) (lv : E → Bool) : Prop :=
  (∀ l : L, l ∉ C → ∀ e₁ ∈ S, ∀ e₂ ∈ S, l ∈ inc e₁ → l ∈ inc e₂ → lv e₁ = lv e₂) ∧
  (∀ l : L, l ∈ C → l ∉ boundaryLegs inc S → ∀ e ∈ S, l ∈ inc e →
    wireLevel cutSide l e (lv e) = ⟨1, by decide⟩) ∧
  (∀ l : L, l ∈ C → l ∈ boundaryLegs inc S → ∀ e₁ ∈ S, ∀ e₂ ∈ S,
    l ∈ inc e₁ → l ∈ inc e₂ →
    wireLevel cutSide l e₁ (lv e₁) = wireLevel cutSide l e₂ (lv e₂))

/-- Computable `Bool` checker for `ValidTwoLayerMove`. -/
def validTwoLayerMoveB {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (C : Finset L) (cutSide : L → E → Bool)
    (S : Finset E) (lv : E → Bool) : Bool :=
  let B := boundaryLegs inc S
  decide (∀ l : L, l ∉ C → ∀ e₁ ∈ S, ∀ e₂ ∈ S, l ∈ inc e₁ → l ∈ inc e₂ → lv e₁ = lv e₂) &&
  decide (∀ l : L, l ∈ C → l ∉ B → ∀ e ∈ S, l ∈ inc e →
    wireLevel cutSide l e (lv e) = ⟨1, by decide⟩) &&
  decide (∀ l : L, l ∈ C → l ∈ B → ∀ e₁ ∈ S, ∀ e₂ ∈ S,
    l ∈ inc e₁ → l ∈ inc e₂ →
    wireLevel cutSide l e₁ (lv e₁) = wireLevel cutSide l e₂ (lv e₂))

lemma validTwoLayerMoveB_sound {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (C : Finset L) (cutSide : L → E → Bool)
    (S : Finset E) (lv : E → Bool)
    (h : validTwoLayerMoveB inc C cutSide S lv = true) :
    ValidTwoLayerMove inc C cutSide S lv := by
  unfold validTwoLayerMoveB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Computable `Bool` verifier for a 1-layer monochromatic premise-flip path `st → dst`. -/
def checkOneLayerPath {E : Type} [DecidableEq E]
    (P : Finset (Finset E)) (st dst : Finset E) : List (Finset E) → Bool
  | [] => decide (st = dst)
  | S :: rest =>
      decide (S ∈ P) &&
      decide (S ⊆ st ∨ Disjoint S st) &&
      checkOneLayerPath P (symmDiff st S) dst rest

/-- Computable `Bool` verifier for a 2-layer monochromatic premise-flip path `st₂ → dst₂`,
where each step `(S, l1Set)` flips `S` with layer function `e ↦ decide (e ∈ l1Set)`. -/
def checkTwoLayerPath {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (C : Finset L) (cutSide : L → E → Bool)
    (P : Finset (Finset E)) (st₂ dst₂ : Finset (E × Bool)) :
    List (Finset E × Finset E) → Bool
  | [] => decide (st₂ = dst₂)
  | (S, l1Set) :: rest =>
      let lv : E → Bool := fun e => decide (e ∈ l1Set)
      let mv := liftScope S lv
      decide (S ∈ P) &&
      validTwoLayerMoveB inc C cutSide S lv &&
      decide (mv ⊆ st₂ ∨ Disjoint mv st₂) &&
      checkTwoLayerPath inc C cutSide P (symmDiff st₂ mv) dst₂ rest

end TwoLayerComputableDefs

section TwoLayerSemantics

/-- The unique leg assignment on the empty leg set. -/
def emptyLeg {L : Type} {Dom : L → Type} : LegAssign Dom ∅ :=
  fun l => (Finset.notMem_empty l.val l.2).elim

lemma legAssign_empty_unique {L : Type} {Dom : L → Type} (x : LegAssign Dom ∅) :
    x = emptyLeg :=
  funext fun l => (Finset.notMem_empty l.val l.2).elim

/-- Mixed full contraction with sites in `st` using `T₁` and sites outside `st` using `T₀`. -/
noncomputable def evalMixedFullK {K : Type} [Field K] {E L : Type} [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L] {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (inc : E → Finset L) (T₀ T₁ : ∀ e : E, HNTensorK K Dom (inc e)) (st : Finset E) : K :=
  evalFullTNK inc (fun e => if e ∈ st then T₁ e else T₀ e) ∅ emptyLeg

lemma evalMixedFullK_empty {K : Type} [Field K] {E L : Type} [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L] {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (inc : E → Finset L) (T₀ T₁ : ∀ e : E, HNTensorK K Dom (inc e)) :
    evalMixedFullK inc T₀ T₁ ∅ = evalFullTNK inc T₀ ∅ emptyLeg := by
  simp [evalMixedFullK]

lemma evalMixedFullK_univ {K : Type} [Field K] {E L : Type} [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L] {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (inc : E → Finset L) (T₀ T₁ : ∀ e : E, HNTensorK K Dom (inc e)) :
    evalMixedFullK inc T₀ T₁ Finset.univ = evalFullTNK inc T₁ ∅ emptyLeg := by
  simp [evalMixedFullK]

/-- Single monochromatic 1-layer exact-boundary flip preserves `evalMixedFullK`. -/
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
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, Finset.notMem_empty l⟩,
      fun hI => (Finset.mem_sdiff.mp hI).2 hl⟩
    rcases (Finset.mem_filter.mp hl).2.1 with ⟨e, _, hle⟩
    exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, hle⟩
  have hOutSub : ∀ e : E, e ∉ S → ∀ l ∈ inc e, l ∈ Ext := by
    intro e he l hle
    refine Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, hle⟩,
        Finset.notMem_empty l⟩, fun hI => ?_⟩
    rcases Finset.mem_sdiff.mp hI with ⟨hInS, hNotB⟩
    rcases Finset.mem_biUnion.mp hInS with ⟨e', he', hle'⟩
    exact hNotB (Finset.mem_filter.mpr ⟨Finset.mem_univ l, ⟨e', he', hle'⟩, ⟨e, he, hle⟩⟩)
  let ePart : (LegAssign Dom Ext × LegAssign Dom I) ≃ LegAssign Dom U :=
    { toFun := fun ⟨we, wi⟩ l => if h : l.val ∈ I then wi ⟨l.val, h⟩
        else we ⟨l.val, Finset.mem_sdiff.mpr ⟨l.2, h⟩⟩
      invFun := fun w => (fun l => w ⟨l.val, (Finset.mem_sdiff.mp l.2).1⟩,
        fun l => w ⟨l.val, hISub l.2⟩)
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
      if h : l.val ∈ (∅ : Finset L) then emptyLeg ⟨l.val, h⟩
      else ePart (we, wi)
        ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, l.2⟩, h⟩⟩)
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

lemma checkOneLayerPath_sound {K : Type} [Field K] {E L : Type} [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L] {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (inc : E → Finset L) (P : Finset (Finset E))
    (T₀ T₁ : ∀ e : E, HNTensorK K Dom (inc e))
    (hAgree : ∀ S ∈ P, evalSubTNK inc T₀ S (boundaryLegs inc S) =
      evalSubTNK inc T₁ S (boundaryLegs inc S)) :
    ∀ (steps : List (Finset E)) (st dst : Finset E),
      checkOneLayerPath P st dst steps = true →
      evalMixedFullK inc T₀ T₁ st = evalMixedFullK inc T₀ T₁ dst
  | [], st, dst, h => by
    simp only [checkOneLayerPath, decide_eq_true_eq] at h
    rw [h]
  | S :: rest, st, dst, h => by
    simp only [checkOneLayerPath, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hMem, hMono⟩, hRest⟩
    exact (evalMixedFullK_monoFlip inc T₀ T₁ S st (hAgree S hMem) hMono).trans
      (checkOneLayerPath_sound inc P T₀ T₁ hAgree rest (symmDiff st S) dst hRest)

/-- Single-layer transfer matrix `M(st)` across an arbitrary hypergraph cut `(C, cutSide)`. -/
noncomputable def oneLayerMat {K : Type} [Field K] {E L : Type} [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L] {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (C : Finset L) (cutSide : L → E → Bool)
    (T₀ T₁ : ∀ e : E, HNTensorK K Dom (inc e)) (st : Finset E) :
    Matrix (LegAssign Dom C) (LegAssign Dom C) K :=
  Matrix.of fun i j =>
    ∑ w : LegAssign Dom ((Finset.univ : Finset E).biUnion inc \ C),
      ∏ e : E, (if e ∈ st then T₁ e else T₀ e) (fun l =>
        if hC : l.val ∈ C then
          if cutSide l.val e then j ⟨l.val, hC⟩ else i ⟨l.val, hC⟩
        else
          w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, l.2⟩, hC⟩⟩)

/-- The trace of `oneLayerMat` is identically the mixed full contraction `evalMixedFullK`. -/
lemma trace_oneLayerMat {K : Type} [Field K] {E L : Type} [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L] {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (inc : E → Finset L) (C : Finset L) (cutSide : L → E → Bool)
    (hCU : C ⊆ (Finset.univ : Finset E).biUnion inc)
    (T₀ T₁ : ∀ e : E, HNTensorK K Dom (inc e)) (st : Finset E) :
    Matrix.trace (oneLayerMat inc C cutSide T₀ T₁ st) = evalMixedFullK inc T₀ T₁ st := by
  let U : Finset L := (Finset.univ : Finset E).biUnion inc
  let eSplit : (LegAssign Dom C × LegAssign Dom (U \ C)) ≃ LegAssign Dom (U \ ∅) :=
    { toFun := fun ⟨i, w⟩ l =>
        if hC : l.val ∈ C then i ⟨l.val, hC⟩
        else w ⟨l.val, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp l.2).1, hC⟩⟩
      invFun := fun u =>
        (fun l => u ⟨l.val, Finset.mem_sdiff.mpr ⟨hCU l.2, Finset.notMem_empty l.val⟩⟩,
         fun l => u ⟨l.val, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp l.2).1, Finset.notMem_empty l.val⟩⟩)
      left_inv := fun ⟨i, w⟩ => Prod.ext
        (funext fun ⟨l, hl⟩ => by simp [hl])
        (funext fun ⟨l, hl⟩ => by simp [(Finset.mem_sdiff.mp hl).2])
      right_inv := fun u => funext fun ⟨l, hl⟩ => by dsimp only; split_ifs <;> rfl }
  unfold Matrix.trace Matrix.diag oneLayerMat evalMixedFullK evalFullTNK evalSubTNK
  simp only [Matrix.of_apply]
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eSplit]
  refine Finset.sum_congr rfl fun ⟨i, w⟩ _ => ?_
  symm
  change (∏ e ∈ (Finset.univ : Finset E).attach, _) = _
  rw [← Finset.prod_attach (Finset.univ : Finset E) (fun e => (if e ∈ st then T₁ e else T₀ e) _)]
  refine Finset.prod_congr rfl fun ⟨e, _⟩ _ => ?_
  refine congrArg (if e ∈ st then T₁ e else T₀ e) (funext fun ⟨l, hl⟩ => ?_)
  simp only [Finset.notMem_empty, ↓reduceDIte, eSplit, Equiv.coe_fn_mk]
  by_cases hC : l ∈ C
  · simp [hC]
  · simp [hC]

/-- 2-layer open contraction matrix across cut `(C, cutSide)` for a 2-layer state `st₂`. -/
noncomputable def twoLayerMat {K : Type} [Field K] {E L : Type} [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L] {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (C : Finset L) (cutSide : L → E → Bool)
    (T₀ T₁ : ∀ e : E, HNTensorK K Dom (inc e)) (st₂ : Finset (E × Bool)) :
    Matrix (LegAssign Dom C) (LegAssign Dom C) K :=
  Matrix.of fun i k =>
    ∑ j : LegAssign Dom C,
      ∑ w₀ : LegAssign Dom ((Finset.univ : Finset E).biUnion inc \ C),
        ∑ w₁ : LegAssign Dom ((Finset.univ : Finset E).biUnion inc \ C),
          ∏ er : E × Bool,
            (if er ∈ st₂ then T₁ er.1 else T₀ er.1) (fun l =>
              if hC : l.val ∈ C then
                match wireLevel cutSide l.val er.1 er.2 with
                | ⟨0, _⟩ => i ⟨l.val, hC⟩
                | ⟨1, _⟩ => j ⟨l.val, hC⟩
                | ⟨2, _⟩ => k ⟨l.val, hC⟩
              else
                let hlNC : l.val ∈ (Finset.univ : Finset E).biUnion inc \ C :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨er.1, Finset.mem_univ er.1, l.2⟩, hC⟩
                if er.2 then w₁ ⟨l.val, hlNC⟩ else w₀ ⟨l.val, hlNC⟩)

/-- On a product 2-layer state `pairState st₀ st₁`, `twoLayerMat` equals the matrix product
`oneLayerMat st₀ * oneLayerMat st₁`. -/
lemma twoLayerMat_pairState {K : Type} [Field K] {E L : Type} [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L] {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (C : Finset L) (cutSide : L → E → Bool)
    (T₀ T₁ : ∀ e : E, HNTensorK K Dom (inc e)) (st₀ st₁ : Finset E) :
    twoLayerMat inc C cutSide T₀ T₁ (pairState st₀ st₁) =
      oneLayerMat inc C cutSide T₀ T₁ st₀ * oneLayerMat inc C cutSide T₀ T₁ st₁ := by
  ext i k
  simp only [twoLayerMat, oneLayerMat, Matrix.mul_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun w₀ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w₁ _ => ?_
  rw [Fintype.prod_prod_type]
  have hSplit :
      (∏ e : E, ∏ r : Bool,
        (if (e, r) ∈ pairState st₀ st₁ then T₁ e else T₀ e) (fun l =>
          if hC : l.val ∈ C then
            match wireLevel cutSide l.val e r with
            | ⟨0, _⟩ => i ⟨l.val, hC⟩
            | ⟨1, _⟩ => j ⟨l.val, hC⟩
            | ⟨2, _⟩ => k ⟨l.val, hC⟩
          else
            let hlNC : l.val ∈ (Finset.univ : Finset E).biUnion inc \ C :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, l.2⟩, hC⟩
            if r then w₁ ⟨l.val, hlNC⟩ else w₀ ⟨l.val, hlNC⟩)) =
      (∏ e : E, (if e ∈ st₀ then T₁ e else T₀ e) (fun l =>
          if hC : l.val ∈ C then
            if cutSide l.val e then j ⟨l.val, hC⟩ else i ⟨l.val, hC⟩
          else
            w₀ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, l.2⟩, hC⟩⟩)) *
      (∏ e : E, (if e ∈ st₁ then T₁ e else T₀ e) (fun l =>
          if hC : l.val ∈ C then
            if cutSide l.val e then k ⟨l.val, hC⟩ else j ⟨l.val, hC⟩
          else
            w₁ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, l.2⟩, hC⟩⟩)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [Fintype.prod_bool, mul_comm]
    congr 1
    · simp only [mem_pairState_iff, Bool.false_eq_true, ↓reduceIte]
      refine congrArg (if e ∈ st₀ then T₁ e else T₀ e) (funext fun ⟨l, hl⟩ => ?_)
      by_cases hC : l ∈ C
      · cases hcs : cutSide l e <;> simp [hC, hcs, wireLevel]
      · simp [hC]
    · simp only [mem_pairState_iff, ↓reduceIte]
      refine congrArg (if e ∈ st₁ then T₁ e else T₀ e) (funext fun ⟨l, hl⟩ => ?_)
      by_cases hC : l ∈ C
      · cases hcs : cutSide l e <;> simp [hC, hcs, wireLevel]
      · simp [hC]
  exact hSplit

/-- **Fundamental 2-Layer Monochromatic Flip Lemma:**
Flipping a monochromatic exact-boundary lifted scope `(S, lv)` satisfying `ValidTwoLayerMove`
preserves the 2-layer open matrix `twoLayerMat` entry-by-entry over **every** field `K` and
**every** hypergraph `inc`. -/
lemma twoLayerMat_monoFlip {K : Type} [Field K] {E L : Type} [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L] {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (inc : E → Finset L) (C : Finset L) (cutSide : L → E → Bool)
    (T₀ T₁ : ∀ e : E, HNTensorK K Dom (inc e))
    (S : Finset E) (lv : E → Bool) (st₂ : Finset (E × Bool))
    (hPrem : evalSubTNK inc T₀ S (boundaryLegs inc S) = evalSubTNK inc T₁ S (boundaryLegs inc S))
    (hValid : ValidTwoLayerMove inc C cutSide S lv)
    (hMono : liftScope S lv ⊆ st₂ ∨ Disjoint (liftScope S lv) st₂) :
    twoLayerMat inc C cutSide T₀ T₁ st₂ =
      twoLayerMat inc C cutSide T₀ T₁ (symmDiff st₂ (liftScope S lv)) := by
  classical
  let U : Finset L := (Finset.univ : Finset E).biUnion inc
  let NC : Finset L := U \ C
  let B : Finset L := boundaryLegs inc S
  let I : Finset L := S.biUnion inc \ B
  let IC : Finset L := I ∩ C
  let I0 : Finset L := (I \ C).filter (fun l => ∃ e ∈ S, l ∈ inc e ∧ lv e = false)
  let I1 : Finset L := (I \ C).filter (fun l => ∃ e ∈ S, l ∈ inc e ∧ lv e = true)
  let Slift : Finset (E × Bool) := liftScope S lv
  have hISubU : I ⊆ U := fun l hl => by
    rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hl).1 with ⟨e, _, hle⟩
    exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, hle⟩
  have hICSubC : IC ⊆ C := Finset.inter_subset_right
  have hI0SubNC : I0 ⊆ NC := fun l hl => by
    have h1 := Finset.mem_sdiff.mp (Finset.mem_filter.mp hl).1
    exact Finset.mem_sdiff.mpr ⟨hISubU h1.1, h1.2⟩
  have hI1SubNC : I1 ⊆ NC := fun l hl => by
    have h1 := Finset.mem_sdiff.mp (Finset.mem_filter.mp hl).1
    exact Finset.mem_sdiff.mpr ⟨hISubU h1.1, h1.2⟩
  have hI01Disj : ∀ l, l ∈ I0 → l ∉ I1 := fun l h0 h1 => by
    have hNC : l ∉ C := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h0).1).2
    rcases (Finset.mem_filter.mp h0).2 with ⟨e₁, he₁, hl₁, hlv₁⟩
    rcases (Finset.mem_filter.mp h1).2 with ⟨e₂, he₂, hl₂, hlv₂⟩
    have hEq := hValid.1 l hNC e₁ he₁ e₂ he₂ hl₁ hl₂
    rw [hlv₁, hlv₂] at hEq
    exact Bool.false_ne_true hEq
  have hI_mem_I0_or_I1 : ∀ l ∈ I, l ∉ C → l ∈ I0 ∨ l ∈ I1 := fun l hl hNC => by
    rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hl).1 with ⟨e, he, hle⟩
    cases hlv : lv e
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hl, hNC⟩, ⟨e, he, hle, hlv⟩⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hl, hNC⟩, ⟨e, he, hle, hlv⟩⟩)
  -- Split summed variables `(j, w₀, w₁)` into `(Ext, wI)` where `Ext = (j_ext, w0_ext, w1_ext)`
  let ExtTy := LegAssign Dom (C \ IC) × LegAssign Dom (NC \ I0) × LegAssign Dom (NC \ I1)
  let eJ : (LegAssign Dom (C \ IC) × LegAssign Dom IC) ≃ LegAssign Dom C :=
    { toFun := fun ⟨je, ji⟩ l => if h : l.val ∈ IC then ji ⟨l.val, h⟩
        else je ⟨l.val, Finset.mem_sdiff.mpr ⟨l.2, h⟩⟩
      invFun := fun j => (fun l => j ⟨l.val, (Finset.mem_sdiff.mp l.2).1⟩,
        fun l => j ⟨l.val, hICSubC l.2⟩)
      left_inv := fun ⟨je, ji⟩ => Prod.ext
        (funext fun ⟨l, hl⟩ => by simp [(Finset.mem_sdiff.mp hl).2])
        (funext fun ⟨l, hl⟩ => by simp [hl])
      right_inv := fun j => funext fun ⟨l, hl⟩ => by dsimp only; split_ifs <;> rfl }
  let eW0 : (LegAssign Dom (NC \ I0) × LegAssign Dom I0) ≃ LegAssign Dom NC :=
    { toFun := fun ⟨we, wi⟩ l => if h : l.val ∈ I0 then wi ⟨l.val, h⟩
        else we ⟨l.val, Finset.mem_sdiff.mpr ⟨l.2, h⟩⟩
      invFun := fun w => (fun l => w ⟨l.val, (Finset.mem_sdiff.mp l.2).1⟩,
        fun l => w ⟨l.val, hI0SubNC l.2⟩)
      left_inv := fun ⟨we, wi⟩ => Prod.ext
        (funext fun ⟨l, hl⟩ => by simp [(Finset.mem_sdiff.mp hl).2])
        (funext fun ⟨l, hl⟩ => by simp [hl])
      right_inv := fun w => funext fun ⟨l, hl⟩ => by dsimp only; split_ifs <;> rfl }
  let eW1 : (LegAssign Dom (NC \ I1) × LegAssign Dom I1) ≃ LegAssign Dom NC :=
    { toFun := fun ⟨we, wi⟩ l => if h : l.val ∈ I1 then wi ⟨l.val, h⟩
        else we ⟨l.val, Finset.mem_sdiff.mpr ⟨l.2, h⟩⟩
      invFun := fun w => (fun l => w ⟨l.val, (Finset.mem_sdiff.mp l.2).1⟩,
        fun l => w ⟨l.val, hI1SubNC l.2⟩)
      left_inv := fun ⟨we, wi⟩ => Prod.ext
        (funext fun ⟨l, hl⟩ => by simp [(Finset.mem_sdiff.mp hl).2])
        (funext fun ⟨l, hl⟩ => by simp [hl])
      right_inv := fun w => funext fun ⟨l, hl⟩ => by dsimp only; split_ifs <;> rfl }
  let eInt : LegAssign Dom I ≃ (LegAssign Dom IC × LegAssign Dom I0 × LegAssign Dom I1) :=
    { toFun := fun wI =>
        (fun l => wI ⟨l.val, (Finset.mem_inter.mp l.2).1⟩,
         fun l => wI ⟨l.val, (Finset.mem_sdiff.mp (Finset.mem_filter.mp l.2).1).1⟩,
         fun l => wI ⟨l.val, (Finset.mem_sdiff.mp (Finset.mem_filter.mp l.2).1).1⟩)
      invFun := fun ⟨ji, w0i, w1i⟩ l =>
        if hC : l.val ∈ C then ji ⟨l.val, Finset.mem_inter.mpr ⟨l.2, hC⟩⟩
        else if h0 : l.val ∈ I0 then w0i ⟨l.val, h0⟩
        else w1i ⟨l.val, (hI_mem_I0_or_I1 l.val l.2 hC).resolve_left h0⟩
      left_inv := fun wI => funext fun ⟨l, hl⟩ => by dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨ji, w0i, w1i⟩ => Prod.ext
        (funext fun ⟨l, hl⟩ => by simp [(Finset.mem_inter.mp hl).2])
        (Prod.ext
          (funext fun ⟨l, hl⟩ => by
            have hNC : l ∉ C := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hl).1).2
            simp [hNC, hl])
          (funext fun ⟨l, hl⟩ => by
            have hNC : l ∉ C := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hl).1).2
            have hN0 : l ∉ I0 := fun h0 => hI01Disj l h0 hl
            simp [hNC, hN0])) }
  let eAll : (ExtTy × LegAssign Dom I) ≃ (LegAssign Dom C × LegAssign Dom NC × LegAssign Dom NC) :=
    { toFun := fun ⟨⟨je, w0e, w1e⟩, wI⟩ =>
        let ⟨ji, w0i, w1i⟩ := eInt wI
        (eJ (je, ji), eW0 (w0e, w0i), eW1 (w1e, w1i))
      invFun := fun ⟨j, w₀, w₁⟩ =>
        let ⟨je, ji⟩ := eJ.symm j
        let ⟨w0e, w0i⟩ := eW0.symm w₀
        let ⟨w1e, w1i⟩ := eW1.symm w₁
        (⟨je, w0e, w1e⟩, eInt.symm (ji, w0i, w1i))
      left_inv := fun ⟨⟨je, w0e, w1e⟩, wI⟩ => by
        dsimp only
        have hJ : eJ.symm (eJ (je, (eInt wI).1)) = (je, (eInt wI).1) := eJ.left_inv _
        have h0 : eW0.symm (eW0 (w0e, (eInt wI).2.1)) = (w0e, (eInt wI).2.1) := eW0.left_inv _
        have h1 : eW1.symm (eW1 (w1e, (eInt wI).2.2)) = (w1e, (eInt wI).2.2) := eW1.left_inv _
        rw [hJ, h0, h1]
        exact Prod.ext rfl (eInt.left_inv wI)
      right_inv := fun ⟨j, w₀, w₁⟩ => by
        dsimp only
        have hI : eInt (eInt.symm ((eJ.symm j).2, (eW0.symm w₀).2, (eW1.symm w₁).2)) =
            ((eJ.symm j).2, (eW0.symm w₀).2, (eW1.symm w₁).2) := eInt.apply_symm_apply _
        rw [hI]
        exact Prod.ext (eJ.right_inv j) (Prod.ext (eW0.right_inv w₀) (eW1.right_inv w₁)) }
  -- Key invariance properties for `er ∉ Slift`:
  have hOutNotIC : ∀ (er : E × Bool), er ∉ Slift → ∀ l ∈ inc er.1,
      wireLevel cutSide l er.1 er.2 = ⟨1, by decide⟩ → l ∉ IC := by
    intro er hNot l hl hWL hIC
    have hI : l ∈ I := (Finset.mem_inter.mp hIC).1
    have hC : l ∈ C := (Finset.mem_inter.mp hIC).2
    have hNB : l ∉ B := (Finset.mem_sdiff.mp hI).2
    have hInS : er.1 ∈ S := by
      by_contra hNS
      rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hI).1 with ⟨e', he', hl'⟩
      exact hNB (Finset.mem_filter.mpr ⟨Finset.mem_univ l, ⟨e', he', hl'⟩, ⟨er.1, hNS, hl⟩⟩)
    have hWL' := hValid.2.1 l hC hNB er.1 hInS hl
    have hrEq := wireLevel_injective_layer cutSide l er.1 (hWL.trans hWL'.symm)
    exact hNot (mem_liftScope_iff.mpr ⟨hInS, hrEq⟩)
  have hOutNotI0 : ∀ (er : E × Bool), er ∉ Slift → er.2 = false → ∀ l ∈ inc er.1, l ∉ I0 := by
    intro er hNot hr0 l hl h0
    have hI : l ∈ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h0).1).1
    have hNC : l ∉ C := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h0).1).2
    have hNB : l ∉ B := (Finset.mem_sdiff.mp hI).2
    have hInS : er.1 ∈ S := by
      by_contra hNS
      rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hI).1 with ⟨e', he', hl'⟩
      exact hNB (Finset.mem_filter.mpr ⟨Finset.mem_univ l, ⟨e', he', hl'⟩, ⟨er.1, hNS, hl⟩⟩)
    rcases (Finset.mem_filter.mp h0).2 with ⟨e', he', hl', hlv'⟩
    have hlvEq := hValid.1 l hNC er.1 hInS e' he' hl hl'
    rw [hlv'] at hlvEq
    exact hNot (mem_liftScope_iff.mpr ⟨hInS, hr0.trans hlvEq.symm⟩)
  have hOutNotI1 : ∀ (er : E × Bool), er ∉ Slift → er.2 = true → ∀ l ∈ inc er.1, l ∉ I1 := by
    intro er hNot hr1 l hl h1
    have hI : l ∈ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1
    have hNC : l ∉ C := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2
    have hNB : l ∉ B := (Finset.mem_sdiff.mp hI).2
    have hInS : er.1 ∈ S := by
      by_contra hNS
      rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hI).1 with ⟨e', he', hl'⟩
      exact hNB (Finset.mem_filter.mpr ⟨Finset.mem_univ l, ⟨e', he', hl'⟩, ⟨er.1, hNS, hl⟩⟩)
    rcases (Finset.mem_filter.mp h1).2 with ⟨e', he', hl', hlv'⟩
    have hlvEq := hValid.1 l hNC er.1 hInS e' he' hl hl'
    rw [hlv'] at hlvEq
    exact hNot (mem_liftScope_iff.mpr ⟨hInS, hr1.trans hlvEq.symm⟩)
  -- For fixed `i, k, ext`, build the `S`-boundary assignment `xB` and outside-site assignment `extLeg`:
  ext i k
  let xB (ext : ExtTy) : LegAssign Dom B := fun ⟨l, hlB⟩ =>
    have hEx : ∃ e ∈ S, l ∈ inc e := (Finset.mem_filter.mp hlB).2.1
    let e₀ : E := Classical.choose hEx
    have he₀ : e₀ ∈ S ∧ l ∈ inc e₀ := Classical.choose_spec hEx
    if hC : l ∈ C then
      match wireLevel cutSide l e₀ (lv e₀) with
      | ⟨0, _⟩ => i ⟨l, hC⟩
      | ⟨1, _⟩ => ext.1 ⟨l, Finset.mem_sdiff.mpr ⟨hC, fun hIC => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hIC).1).2 hlB⟩⟩
      | ⟨2, _⟩ => k ⟨l, hC⟩
    else
      have hlNC : l ∈ NC := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e₀, Finset.mem_univ e₀, he₀.2⟩, hC⟩
      if lv e₀ then
        ext.2.2 ⟨l, Finset.mem_sdiff.mpr ⟨hlNC, fun h1 => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1).2 hlB⟩⟩
      else
        ext.2.1 ⟨l, Finset.mem_sdiff.mpr ⟨hlNC, fun h0 => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h0).1).1).2 hlB⟩⟩
  let extLeg (ext : ExtTy) (er : (Sliftᶜ : Finset (E × Bool))) : LegAssign Dom (inc er.val.1) :=
    fun ⟨l, hl⟩ =>
      have hNot : er.val ∉ Slift := Finset.mem_compl.mp er.2
      if hC : l ∈ C then
        if wireLevel cutSide l er.val.1 er.val.2 = ⟨0, by decide⟩ then i ⟨l, hC⟩
        else if hWL : wireLevel cutSide l er.val.1 er.val.2 = ⟨1, by decide⟩ then
          ext.1 ⟨l, Finset.mem_sdiff.mpr ⟨hC, hOutNotIC er.val hNot l hl hWL⟩⟩
        else k ⟨l, hC⟩
      else
        have hlNC : l ∈ NC := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨er.val.1, Finset.mem_univ er.val.1, hl⟩, hC⟩
        if hr : er.val.2 = false then
          ext.2.1 ⟨l, Finset.mem_sdiff.mpr ⟨hlNC, hOutNotI0 er.val hNot hr l hl⟩⟩
        else
          ext.2.2 ⟨l, Finset.mem_sdiff.mpr ⟨hlNC, hOutNotI1 er.val hNot (Bool.eq_true_of_not_eq_false hr) l hl⟩⟩
  -- Factor `twoLayerMat A i k` into `∑ ext, (outside product) * evalSubTNK TS S B (xB ext)`
  have hExpand : ∀ (A : Finset (E × Bool)) (TS : ∀ e : E, HNTensorK K Dom (inc e)),
      (∀ e ∈ S, (if (e, lv e) ∈ A then T₁ e else T₀ e) = TS e) →
      twoLayerMat inc C cutSide T₀ T₁ A i k =
      ∑ ext : ExtTy,
        (∏ er : (Sliftᶜ : Finset (E × Bool)),
          (if er.val ∈ A then T₁ er.val.1 else T₀ er.val.1) (extLeg ext er)) *
        evalSubTNK inc TS S B (xB ext) := by
    intro A TS hTS
    unfold twoLayerMat evalSubTNK
    simp only [Matrix.of_apply]
    have hSum3 : ∀ f : LegAssign Dom C → LegAssign Dom NC → LegAssign Dom NC → K,
        (∑ j, ∑ w₀, ∑ w₁, f j w₀ w₁) =
        ∑ p : LegAssign Dom C × LegAssign Dom NC × LegAssign Dom NC, f p.1 p.2.1 p.2.2 := by
      intro f; rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_prod_type]
    rw [hSum3, ← Equiv.sum_comp eAll, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ⟨je, w0e, w1e⟩ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun wI _ => ?_
    let fullP := eAll ((je, w0e, w1e), wI)
    let g : E × Bool → K := fun er =>
      (if er ∈ A then T₁ er.1 else T₀ er.1) (fun l =>
        if hC : l.val ∈ C then
          match wireLevel cutSide l.val er.1 er.2 with
          | ⟨0, _⟩ => i ⟨l.val, hC⟩
          | ⟨1, _⟩ => fullP.1 ⟨l.val, hC⟩
          | ⟨2, _⟩ => k ⟨l.val, hC⟩
        else
          let hlNC : l.val ∈ NC := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨er.1, Finset.mem_univ er.1, l.2⟩, hC⟩
          if er.2 then fullP.2.2 ⟨l.val, hlNC⟩ else fullP.2.1 ⟨l.val, hlNC⟩)
    change (∏ er : E × Bool, g er) = _
    have hProdSplit : (∏ er : E × Bool, g er) =
        (∏ er : (Sliftᶜ : Finset (E × Bool)), g er.val) * (∏ er : Slift, g er.val) := by
      rw [Finset.prod_coe_sort, Finset.prod_coe_sort, mul_comm, Finset.prod_mul_prod_compl]
    rw [hProdSplit]
    congr 1
    · -- Outside factors match `extLeg (je, w0e, w1e) er`
      refine Finset.prod_congr rfl fun er _ => ?_
      dsimp only [g]
      refine congrArg (if er.val ∈ A then T₁ er.val.1 else T₀ er.val.1) (funext fun ⟨l, hl⟩ => ?_)
      have hNot : er.val ∉ Slift := Finset.mem_compl.mp er.2
      dsimp only [extLeg]
      by_cases hC : l ∈ C
      · simp only [hC, ↓reduceDIte]
        by_cases h0 : wireLevel cutSide l er.val.1 er.val.2 = ⟨0, by decide⟩
        · simp [h0]
        · by_cases h1 : wireLevel cutSide l er.val.1 er.val.2 = ⟨1, by decide⟩
          · have hNotIC := hOutNotIC er.val hNot l hl h1
            simp [h1, fullP, eAll, eJ, hNotIC]
          · have h2 : wireLevel cutSide l er.val.1 er.val.2 = ⟨2, by decide⟩ := by
              have hlt := (wireLevel cutSide l er.val.1 er.val.2).isLt
              have hne0 : (wireLevel cutSide l er.val.1 er.val.2).val ≠ 0 :=
                fun hv => h0 (Fin.ext hv)
              have hne1 : (wireLevel cutSide l er.val.1 er.val.2).val ≠ 1 :=
                fun hv => h1 (Fin.ext hv)
              exact Fin.ext (by dsimp only; omega)
            simp [h2]
      · simp only [hC, ↓reduceDIte]
        by_cases hr : er.val.2 = false
        · have hNot0 := hOutNotI0 er.val hNot hr l hl
          simp [hr, fullP, eAll, eW0, hNot0]
        · have hr1 : er.val.2 = true := Bool.eq_true_of_not_eq_false hr
          have hNot1 := hOutNotI1 er.val hNot hr1 l hl
          simp [hr, fullP, eAll, eW1, hNot1]
    · -- Inside factors match `∏ e : S, TS e (...)` via bijection `S ≃ Slift`
      let eLift : ↥S ≃ ↥Slift :=
        { toFun := fun ⟨e, he⟩ => ⟨(e, lv e), mem_liftScope_iff.mpr ⟨he, rfl⟩⟩
          invFun := fun ⟨er, her⟩ => ⟨er.1, (mem_liftScope_iff.mp her).1⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨er, her⟩ => Subtype.ext (Prod.ext rfl (mem_liftScope_iff.mp her).2.symm) }
      rw [← Equiv.prod_comp eLift]
      refine Finset.prod_congr rfl fun ⟨e, he⟩ _ => ?_
      dsimp only [eLift, Equiv.coe_fn_mk, g]
      rw [hTS e he]
      refine congrArg (TS e) (funext fun ⟨l, hl⟩ => ?_)
      by_cases hB : l ∈ B
      · simp only [hB, ↓reduceDIte]
        dsimp only [xB]
        have hEx : ∃ e' ∈ S, l ∈ inc e' := (Finset.mem_filter.mp hB).2.1
        set e₀ := Classical.choose hEx
        have he₀ : e₀ ∈ S ∧ l ∈ inc e₀ := Classical.choose_spec hEx
        by_cases hC : l ∈ C
        · simp only [hC, ↓reduceDIte]
          have hWLEq : wireLevel cutSide l e (lv e) = wireLevel cutSide l e₀ (lv e₀) :=
            hValid.2.2 l hC hB e he e₀ he₀.1 hl he₀.2
          rw [hWLEq]
          generalize wireLevel cutSide l e₀ (lv e₀) = wl
          match wl with
          | ⟨0, _⟩ => rfl
          | ⟨1, _⟩ =>
            have hNotIC : l ∉ IC := fun hIC => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hIC).1).2 hB
            simp [fullP, eAll, eJ, hNotIC]
          | ⟨2, _⟩ => rfl
        · simp only [hC, ↓reduceDIte]
          have hlvEq : lv e = lv e₀ := hValid.1 l hC e he e₀ he₀.1 hl he₀.2
          rw [hlvEq]
          cases hlv0 : lv e₀
          · have hNot0 : l ∉ I0 := fun h0 =>
              (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h0).1).1).2 hB
            simp [fullP, eAll, eW0, hNot0]
          · have hNot1 : l ∉ I1 := fun h1 =>
              (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1).2 hB
            simp [fullP, eAll, eW1, hNot1]
      · simp only [hB, ↓reduceDIte]
        have hI : l ∈ I := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, he, hl⟩, hB⟩
        by_cases hC : l ∈ C
        · simp only [hC, ↓reduceDIte]
          have hWL1 := hValid.2.1 l hC hB e he hl
          rw [hWL1]
          have hIC : l ∈ IC := Finset.mem_inter.mpr ⟨hI, hC⟩
          simp [fullP, eAll, eJ, eInt, hIC]
        · simp only [hC, ↓reduceDIte]
          cases hlv : lv e
          · have h0 : l ∈ I0 := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hI, hC⟩, ⟨e, he, hl, hlv⟩⟩
            simp [fullP, eAll, eW0, eInt, h0]
          · have h1 : l ∈ I1 := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hI, hC⟩, ⟨e, he, hl, hlv⟩⟩
            simp [fullP, eAll, eW1, eInt, h1]
  have hOutEq : ∀ er : E × Bool, er ∉ Slift → (er ∈ st₂ ↔ er ∈ symmDiff st₂ Slift) := fun er her => by
    simp [Finset.mem_symmDiff, her]
  rcases hMono with hSub | hDisj
  · rw [hExpand st₂ T₁ (fun e he => by
          have hm : (e, lv e) ∈ Slift := Finset.mem_image.mpr ⟨e, he, rfl⟩
          simp [hSub hm]),
        hExpand (symmDiff st₂ Slift) T₀ (fun e he => by
          have hm : (e, lv e) ∈ Slift := Finset.mem_image.mpr ⟨e, he, rfl⟩
          simp [Finset.mem_symmDiff, hm, hSub hm])]
    refine Finset.sum_congr rfl fun ext _ => ?_
    rw [congrFun hPrem _]
    congr 1; refine Finset.prod_congr rfl fun er _ => by
      have hN : er.val ∉ Slift := Finset.mem_compl.mp er.2
      simp [hOutEq er.val hN]
  · rw [hExpand st₂ T₀ (fun e he => by
          have hm : (e, lv e) ∈ Slift := Finset.mem_image.mpr ⟨e, he, rfl⟩
          simp [Finset.disjoint_left.mp hDisj hm]),
        hExpand (symmDiff st₂ Slift) T₁ (fun e he => by
          have hm : (e, lv e) ∈ Slift := Finset.mem_image.mpr ⟨e, he, rfl⟩
          have hN : (e, lv e) ∉ st₂ := Finset.disjoint_left.mp hDisj hm
          simp [Finset.mem_symmDiff, hm, hN])]
    refine Finset.sum_congr rfl fun ext _ => ?_
    rw [congrFun hPrem _]
    congr 1; refine Finset.prod_congr rfl fun er _ => by
      have hN : er.val ∉ Slift := Finset.mem_compl.mp er.2
      simp [hOutEq er.val hN]

lemma checkTwoLayerPath_sound {K : Type} [Field K] {E L : Type} [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L] {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (inc : E → Finset L) (C : Finset L) (cutSide : L → E → Bool)
    (P : Finset (Finset E))
    (T₀ T₁ : ∀ e : E, HNTensorK K Dom (inc e))
    (hAgree : ∀ S ∈ P, evalSubTNK inc T₀ S (boundaryLegs inc S) =
      evalSubTNK inc T₁ S (boundaryLegs inc S)) :
    ∀ (steps : List (Finset E × Finset E)) (st₂ dst₂ : Finset (E × Bool)),
      checkTwoLayerPath inc C cutSide P st₂ dst₂ steps = true →
      twoLayerMat inc C cutSide T₀ T₁ st₂ = twoLayerMat inc C cutSide T₀ T₁ dst₂
  | [], st₂, dst₂, h => by
    simp only [checkTwoLayerPath, decide_eq_true_eq] at h
    rw [h]
  | (S, l1Set) :: rest, st₂, dst₂, h => by
    simp only [checkTwoLayerPath, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hMem, hValB⟩, hMono⟩, hRest⟩
    have hVal := validTwoLayerMoveB_sound inc C cutSide S (fun e => decide (e ∈ l1Set)) hValB
    exact (twoLayerMat_monoFlip inc C cutSide T₀ T₁ S (fun e => decide (e ∈ l1Set)) st₂
      (hAgree S hMem) hVal hMono).trans
      (checkTwoLayerPath_sound inc C cutSide P T₀ T₁ hAgree rest
        (symmDiff st₂ (liftScope S (fun e => decide (e ∈ l1Set)))) dst₂ hRest)

/-- **General Characteristic-2 Entailment Engine (`M_x^2 = M_y^2` via Frobenius Trace Bridge):**
Given verified 1-layer paths `∅ → x`, `univ → y` and a verified 2-layer path `(x, x) → (y, y)`
across cut `(C, cutSide)`, `HyperTNEntailsK K inc (exactPremSet inc P)` holds for **every**
field `K` of characteristic 2 (all finite dimensions, arbitrary singular tensors). -/
theorem hyperTNEntailsK_char2_of_twoLayerSqEq (K : Type) [Field K] [CharP K 2]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (C : Finset L) (cutSide : L → E → Bool)
    (P : Finset (Finset E)) (x y : Finset E)
    (path0x path1y : List (Finset E))
    (pathSq : List (Finset E × Finset E))
    (hCU : C ⊆ (Finset.univ : Finset E).biUnion inc)
    (h0x : checkOneLayerPath P ∅ x path0x = true)
    (h1y : checkOneLayerPath P Finset.univ y path1y = true)
    (hSq : checkTwoLayerPath inc C cutSide P (pairState x x) (pairState y y) pathSq = true) :
    HyperTNEntailsK K inc (exactPremSet inc P) := by
  rw [hyperTNEntailsK_exactPremSet_iff]
  intro Dom _ _ T₀ T₁ hAgree
  let Mx := oneLayerMat inc C cutSide T₀ T₁ x
  let My := oneLayerMat inc C cutSide T₀ T₁ y
  have hSqMat : Mx ^ 2 = My ^ 2 := by
    rw [sq, sq, ← twoLayerMat_pairState, ← twoLayerMat_pairState]
    exact checkTwoLayerPath_sound inc C cutSide P T₀ T₁ hAgree pathSq _ _ hSq
  have hTrEq : Matrix.trace Mx = Matrix.trace My := frobenius_trace_eq_of_sq_eq hSqMat
  have h0 : evalFullTNK inc T₀ ∅ emptyLeg = Matrix.trace Mx := by
    rw [← evalMixedFullK_empty inc T₀ T₁,
      checkOneLayerPath_sound inc P T₀ T₁ hAgree path0x ∅ x h0x,
      ← trace_oneLayerMat inc C cutSide hCU T₀ T₁ x]
  have h1 : evalFullTNK inc T₁ ∅ emptyLeg = Matrix.trace My := by
    rw [← evalMixedFullK_univ inc T₀ T₁,
      checkOneLayerPath_sound inc P T₀ T₁ hAgree path1y Finset.univ y h1y,
      ← trace_oneLayerMat inc C cutSide hCU T₀ T₁ y]
  funext u
  rw [legAssign_empty_unique u, h0, h1, hTrEq]

/-- **General All-Field Entailment Engine (`(M_x - M_y)^2 = 0` Nilpotent Bridge):**
Given verified 1-layer paths `∅ → x`, `univ → y` and verified 2-layer paths `(x, x) → (y, x)`
and `(y, y) → (x, y)` across cut `(C, cutSide)`, `HyperTNEntailsK K inc (exactPremSet inc P)`
holds unconditionally over **every** field `K` (characteristic 0 or `p > 0`, arbitrary finite
dimensions, arbitrary singular tensors). -/
theorem hyperTNEntailsK_allFields_of_twoLayerNil2 (K : Type) [Field K]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (C : Finset L) (cutSide : L → E → Bool)
    (P : Finset (Finset E)) (x y : Finset E)
    (path0x path1y : List (Finset E))
    (pathEq1 pathEq2 : List (Finset E × Finset E))
    (hCU : C ⊆ (Finset.univ : Finset E).biUnion inc)
    (h0x : checkOneLayerPath P ∅ x path0x = true)
    (h1y : checkOneLayerPath P Finset.univ y path1y = true)
    (hEq1 : checkTwoLayerPath inc C cutSide P (pairState x x) (pairState y x) pathEq1 = true)
    (hEq2 : checkTwoLayerPath inc C cutSide P (pairState y y) (pairState x y) pathEq2 = true) :
    HyperTNEntailsK K inc (exactPremSet inc P) := by
  rw [hyperTNEntailsK_exactPremSet_iff]
  intro Dom _ _ T₀ T₁ hAgree
  let Mx := oneLayerMat inc C cutSide T₀ T₁ x
  let My := oneLayerMat inc C cutSide T₀ T₁ y
  have hXX : Mx * Mx = My * Mx := by
    rw [← twoLayerMat_pairState, ← twoLayerMat_pairState]
    exact checkTwoLayerPath_sound inc C cutSide P T₀ T₁ hAgree pathEq1 _ _ hEq1
  have hYY : My * My = Mx * My := by
    rw [← twoLayerMat_pairState, ← twoLayerMat_pairState]
    exact checkTwoLayerPath_sound inc C cutSide P T₀ T₁ hAgree pathEq2 _ _ hEq2
  have hNil : (Mx - My) * (Mx - My) = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hXX, hYY]
    abel
  have hTr0 : (Mx - My).trace = 0 := trace_eq_zero_of_sq_eq_zero (Mx - My) hNil
  rw [Matrix.trace_sub, sub_eq_zero] at hTr0
  have h0 : evalFullTNK inc T₀ ∅ emptyLeg = Matrix.trace Mx := by
    rw [← evalMixedFullK_empty inc T₀ T₁,
      checkOneLayerPath_sound inc P T₀ T₁ hAgree path0x ∅ x h0x,
      ← trace_oneLayerMat inc C cutSide hCU T₀ T₁ x]
  have h1 : evalFullTNK inc T₁ ∅ emptyLeg = Matrix.trace My := by
    rw [← evalMixedFullK_univ inc T₀ T₁,
      checkOneLayerPath_sound inc P T₀ T₁ hAgree path1y Finset.univ y h1y,
      ← trace_oneLayerMat inc C cutSide hCU T₀ T₁ y]
  funext u
  rw [legAssign_empty_unique u, h0, h1, hTr0]

/-- Domain wrapper for sub-hypergraph specialization: equals `Dom l` on `keep` and `PUnit` outside. -/
private inductive WireDom {L : Type} (Dom : L → Type) (keep : Finset L) (l : L) : Type
  | kept (h : l ∈ keep) (v : Dom l)
  | dropped (h : l ∉ keep)

private def wireDomEquivKept {L : Type} {Dom : L → Type} {keep : Finset L} {l : L} (hk : l ∈ keep) :
    WireDom Dom keep l ≃ Dom l where
  toFun := fun x => match x with | .kept _ v => v | .dropped h => absurd hk h
  invFun := fun v => .kept hk v
  left_inv := fun x => by cases x with | kept _ _ => rfl | dropped h => exact absurd hk h
  right_inv := fun _ => rfl

private def wireDomEquivDropped {L : Type} {Dom : L → Type} {keep : Finset L} {l : L}
    (hk : l ∉ keep) : WireDom Dom keep l ≃ Unit where
  toFun := fun _ => ()
  invFun := fun _ => .dropped hk
  left_inv := fun x => by cases x with | kept h _ => exact absurd h hk | dropped _ => rfl
  right_inv := fun _ => rfl

/-- **Sub-Hypergraph Specialization (Dim-1 Deletion):**
If `HyperTNEntailsK K inc (exactPremSet inc P)` holds on a hypergraph `inc`, then it holds on
**every** wire-subset sub-hypergraph `fun e => inc e ∩ keep` (by assigning `Dom l = PUnit` on
all deleted wires `l ∉ keep`). -/
theorem hyperTNEntailsK_of_wireSubset {K : Type} [Field K] {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (keep : Finset L) (P : Finset (Finset E))
    (hEnt : HyperTNEntailsK K inc (exactPremSet inc P)) :
    HyperTNEntailsK K (fun e => inc e ∩ keep) (exactPremSet (fun e => inc e ∩ keep) P) := by
  classical
  let inc' : E → Finset L := fun e => inc e ∩ keep
  rw [hyperTNEntailsK_exactPremSet_iff] at hEnt ⊢
  intro Dom _ _ T₀ T₁ hAgree
  let Dom₂ : L → Type := WireDom Dom keep
  let _ : ∀ l, Fintype (Dom₂ l) := fun l =>
    if hk : l ∈ keep then Fintype.ofEquiv (Dom l) (wireDomEquivKept hk).symm
    else Fintype.ofEquiv Unit (wireDomEquivDropped hk).symm
  let _ : ∀ l, DecidableEq (Dom₂ l) := fun l =>
    if hk : l ∈ keep then Equiv.decidableEq (wireDomEquivKept hk)
    else Equiv.decidableEq (wireDomEquivDropped hk)
  let liftT (T : ∀ e : E, HNTensorK K Dom (inc' e)) : ∀ e : E, HNTensorK K Dom₂ (inc e) :=
    fun e x => T e (fun l =>
      have hl := Finset.mem_inter.mp l.2
      wireDomEquivKept hl.2 (x ⟨l.val, hl.1⟩))
  have hBdryEq : ∀ S : Finset E, boundaryLegs inc' S = boundaryLegs inc S ∩ keep := by
    intro S; ext l
    simp only [boundaryLegs, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, inc']
    constructor
    · rintro ⟨⟨e₁, he₁, h1, hk⟩, ⟨e₂, he₂, h2, _⟩⟩
      exact ⟨⟨⟨e₁, he₁, h1⟩, ⟨e₂, he₂, h2⟩⟩, hk⟩
    · rintro ⟨⟨⟨e₁, he₁, h1⟩, ⟨e₂, he₂, h2⟩⟩, hk⟩
      exact ⟨⟨e₁, he₁, h1, hk⟩, ⟨e₂, he₂, h2, hk⟩⟩
  have hEvalLift : ∀ (T : ∀ e : E, HNTensorK K Dom (inc' e)) (S : Finset E) (O : Finset L)
      (x : LegAssign Dom₂ O),
      evalSubTNK inc (liftT T) S O x =
      evalSubTNK inc' T S (O ∩ keep) (fun l =>
        have hl := Finset.mem_inter.mp l.2
        wireDomEquivKept hl.2 (x ⟨l.val, hl.1⟩)) := by
    intro T S O x
    let I₂ := S.biUnion inc \ O
    let I₁ := S.biUnion inc' \ (O ∩ keep)
    have hI1Mem : ∀ l, l ∈ I₁ ↔ l ∈ I₂ ∧ l ∈ keep := by
      intro l
      simp only [I₁, I₂, inc', Finset.mem_sdiff, Finset.mem_inter, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨e, he, hl, hk⟩, hNO⟩
        exact ⟨⟨⟨e, he, hl⟩, fun hO => hNO ⟨hO, hk⟩⟩, hk⟩
      · rintro ⟨⟨⟨e, he, hl⟩, hNO⟩, hk⟩
        exact ⟨⟨e, he, hl, hk⟩, fun ⟨hO, _⟩ => hNO hO⟩
    let eI : LegAssign Dom I₁ ≃ LegAssign Dom₂ I₂ :=
      { toFun := fun w l =>
          if hk : l.val ∈ keep then .kept hk (w ⟨l.val, (hI1Mem l.val).mpr ⟨l.2, hk⟩⟩)
          else .dropped hk
        invFun := fun w l =>
          have hl := (hI1Mem l.val).mp l.2
          wireDomEquivKept hl.2 (w ⟨l.val, hl.1⟩)
        left_inv := fun w => funext fun ⟨l, hl⟩ => by
          have hlk := (hI1Mem l).mp hl
          simp [hlk.2, wireDomEquivKept]
        right_inv := fun w => funext fun ⟨l, hl⟩ => by
          dsimp only
          by_cases hk : l ∈ keep
          · simp only [hk, ↓reduceDIte]
            cases hwx : w ⟨l, hl⟩ with
            | kept _ v => rfl
            | dropped h => exact absurd hk h
          · simp only [hk, ↓reduceDIte]
            cases hwx : w ⟨l, hl⟩ with
            | kept h _ => exact absurd h hk
            | dropped _ => rfl }
    unfold evalSubTNK
    rw [← Equiv.sum_comp eI]
    refine Finset.sum_congr rfl fun w _ => ?_
    refine Finset.prod_congr rfl fun e _ => ?_
    dsimp only [liftT]
    refine congrArg (T e.val) (funext fun ⟨l, hl⟩ => ?_)
    have hlk := Finset.mem_inter.mp hl
    by_cases hO : l ∈ O
    · have hOK : l ∈ O ∩ keep := Finset.mem_inter.mpr ⟨hO, hlk.2⟩
      simp [hO, hOK]
    · have hNOK : l ∉ O ∩ keep := fun h => hO (Finset.mem_inter.mp h).1
      simp [hO, hNOK, eI, hlk.2, wireDomEquivKept]
  have hAgree₂ : ∀ S ∈ P, evalSubTNK inc (liftT T₀) S (boundaryLegs inc S) =
      evalSubTNK inc (liftT T₁) S (boundaryLegs inc S) := by
    intro S hS; funext x
    rw [hEvalLift T₀ S _ x, hEvalLift T₁ S _ x]
    have hEq := hAgree S hS
    have hB := hBdryEq S
    have hAt : ∀ (O' : Finset L) (hO : boundaryLegs inc' S = O') (y : LegAssign Dom O'),
        evalSubTNK inc' T₀ S O' y = evalSubTNK inc' T₁ S O' y := by
      intro O' hO y; subst hO; exact congrFun hEq y
    exact hAt _ hB _
  have hFull := congrFun (hEnt Dom₂ (liftT T₀) (liftT T₁) hAgree₂) emptyLeg
  funext u
  rw [legAssign_empty_unique u]
  have h0 := hEvalLift T₀ Finset.univ ∅ emptyLeg
  have h1 := hEvalLift T₁ Finset.univ ∅ emptyLeg
  have hEmpty : (∅ : Finset L) ∩ keep = ∅ := Finset.empty_inter keep
  have hEqEmpty : ∀ (T : ∀ e : E, HNTensorK K Dom (inc' e)) (y : LegAssign Dom ((∅ : Finset L) ∩ keep)),
      evalSubTNK inc' T Finset.univ ((∅ : Finset L) ∩ keep) y =
      evalSubTNK inc' T Finset.univ ∅ emptyLeg := by
    intro T y
    cases hEmpty
    exact congrArg (evalSubTNK inc' T Finset.univ ∅) (legAssign_empty_unique y)
  unfold evalFullTNK at hFull ⊢
  calc evalSubTNK inc' T₀ Finset.univ ∅ emptyLeg
      = evalSubTNK inc (liftT T₀) Finset.univ ∅ emptyLeg := (h0.trans (hEqEmpty T₀ _)).symm
    _ = evalSubTNK inc (liftT T₁) Finset.univ ∅ emptyLeg := hFull
    _ = evalSubTNK inc' T₁ Finset.univ ∅ emptyLeg := h1.trans (hEqEmpty T₁ _)

end TwoLayerSemantics

/-! ==========================================================================
## Part 3 — First Genuine Characteristic-2 vs. Characteristic-`≠ 2` Connected Exact-Boundary Separator `(1025, 44068)` on `Θ(3,3,2)`
========================================================================== -/

section Theta332Char2Separator

/-! ### 3a. The Connected 7-Site, 8-Wire `Θ(3,3,2)` Hypergraph & Premise Suite `(1025, 44068)` -/

/-- Incidence of the connected 7-site, 8-wire graph `Θ(3,3,2)`:
- Sites (`Fin 7`): `0 = A₁`, `1 = A₂`, `2 = B₁`, `3 = B₂`, `4 = C`, `5 = L`, `6 = R`.
- Wires (`Fin 8`): `0 = (L,A₁)`, `1 = (A₁,A₂)`, `2 = (A₂,R)`, `3 = (L,B₁)`, `4 = (B₁,B₂)`,
  `5 = (B₂,R)`, `6 = (L,C)`, `7 = (C,R)`. -/
def theta332Inc : Fin 7 → Finset (Fin 8)
  | ⟨0, _⟩ => {0, 1}
  | ⟨1, _⟩ => {1, 2}
  | ⟨2, _⟩ => {3, 4}
  | ⟨3, _⟩ => {4, 5}
  | ⟨4, _⟩ => {6, 7}
  | ⟨5, _⟩ => {0, 3, 6}
  | ⟨6, _⟩ => {2, 5, 7}

/-- Every site of `theta332Inc` is reachable from hub `5 = L` in at most 2 wire-hops, so
`theta332Inc` is connected. -/
theorem theta332Inc_connected :
    ∀ v : Fin 7, v = 5 ∨ (∃ l : Fin 8, l ∈ theta332Inc 5 ∧ l ∈ theta332Inc v) ∨
      (∃ u : Fin 7, (∃ l₁ : Fin 8, l₁ ∈ theta332Inc 5 ∧ l₁ ∈ theta332Inc u) ∧
        (∃ l₂ : Fin 8, l₂ ∈ theta332Inc u ∧ l₂ ∈ theta332Inc v)) := by
  intro v
  fin_cases v
  · exact Or.inr (Or.inl ⟨0, by decide⟩)
  · exact Or.inr (Or.inr ⟨0, ⟨0, by decide⟩, ⟨1, by decide⟩⟩)
  · exact Or.inr (Or.inl ⟨3, by decide⟩)
  · exact Or.inr (Or.inr ⟨2, ⟨3, by decide⟩, ⟨4, by decide⟩⟩)
  · exact Or.inr (Or.inl ⟨6, by decide⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨4, ⟨6, by decide⟩, ⟨7, by decide⟩⟩)

/-- Exact separate-hub premise suite `(1025, 44068)` on `Θ(3,3,2)`:
- Left hub (`f = 1025 = 2⁰ + 2¹⁰`): `L(0,0,0) = {5}`, `L(1,2,0) = {0,2,3,5}`.
- Right hub (`g = 44068 = 2² + 2⁵ + 2¹⁰ + 2¹¹ + 2¹³ + 2¹⁵`):
  `R(0,1,0) = {3,6}`, `R(0,2,1) = {2,3,4,6}`, `R(1,2,0) = {1,2,3,6}`,
  `R(1,2,1) = {1,2,3,4,6}`, `R(2,0,1) = {0,1,4,6}`, `R(2,1,1) = {0,1,3,4,6}`. -/
def theta332Prem_1025_44068 : Finset (Finset (Fin 7)) :=
  { {5}, {0, 2, 3, 5},
    {3, 6}, {2, 3, 4, 6}, {1, 2, 3, 6}, {1, 2, 3, 4, 6}, {0, 1, 4, 6}, {0, 1, 3, 4, 6} }

/-- Single-wire cut `C = {3}` (`e₃ = (L, B₁)`) on `Θ(3,3,2)` with `L` on the upper side (`true`)
and `B₁` on the lower side (`false`). -/
def theta332CutE3 : Finset (Fin 8) := {3}

def theta332CutSideE3 : Fin 8 → Fin 7 → Bool :=
  fun _ v => decide (v = 5)

/-- 1-copy path `1⁷ → {0}` (2 flips: `L(0,0,0)`, then `R(1,2,1)`). -/
def theta332_1025_path1y : List (Finset (Fin 7)) :=
  [ {5}, {1, 2, 3, 4, 6} ]

/-- 4-flip 2-layer certificate proving `M_∅ ^ 2 = M_{0} ^ 2` across single-wire cut `e₃ = (L, B₁)`:
`L(1,2,0)@0 → L(0,0,0)@0 → R(2,0,1)@1 → R(1,2,1)@1`. -/
def theta332_1025_pathSq : List (Finset (Fin 7) × Finset (Fin 7)) :=
  [ ({0, 2, 3, 5}, {2, 3}),
    ({5}, ∅),
    ({0, 1, 4, 6}, {0, 1, 4, 6}),
    ({1, 2, 3, 4, 6}, {1, 2, 3, 4, 6}) ]

/-- **Theorem 2A (Unconditional Characteristic-2 Entailment of `(1025, 44068)`):**
Over **every** field `K` of characteristic `2`, at arbitrary finite wire dimensions and for
arbitrary singular tensors, `(1025, 44068)` entails full closed target equality on `Θ(3,3,2)`. -/
theorem theta332_1025_44068_entails_char2 (K : Type) [Field K] [CharP K 2] :
    HyperTNEntailsK K theta332Inc (exactPremSet theta332Inc theta332Prem_1025_44068) :=
  hyperTNEntailsK_char2_of_twoLayerSqEq K theta332Inc theta332CutE3 theta332CutSideE3
    theta332Prem_1025_44068 ∅ {0} [] theta332_1025_path1y theta332_1025_pathSq
    (by decide) (by decide) (by decide) (by decide)

/-! ### 3b. Explicit Width-2 Integer Witness Over Every `[CommRing R]` & Separation in Characteristic `≠ 2` -/

/-- Wire dimension sizes `[1, 1, 2, 1, 2, 2, 1, 2]` of the width-2 integer witness for `(1025, 44068)`. -/
abbrev w1025Dim : Fin 8 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 1
  | ⟨7, _⟩ => 2

abbrev w1025Dom : Fin 8 → Type := fun l => Fin (w1025Dim l)

lemma w1025Dom_card_le_two (l : Fin 8) : Fintype.card (w1025Dom l) ≤ 2 := by
  fin_cases l <;> decide

/-- Integer-valued factor tensor `T_w` (`w = false` for world 0, `w = true` for world 1) of the
exact width-2 witness for `(1025, 44068)` (`L₀ = L₁ = 1`, `A₁ = (+1, -1)`, `Z₀ = -1`, `Z₁ = 1`). -/
def w1025FactorInt (w : Bool) : ∀ e : Fin 7, LegAssign w1025Dom (theta332Inc e) → ℤ
  | 0, _ => if w then -1 else 1
  | 1, x =>
      let a2 : Fin 2 := x ⟨2, by decide⟩
      if w then (if a2.val = 1 then 1 else 0) else (if a2.val = 0 then 1 else 0)
  | 2, x =>
      let b1 : Fin 2 := x ⟨4, by decide⟩
      if w then (if b1.val = 1 then 1 else 0) else (if b1.val = 0 then 1 else 0)
  | 3, x =>
      let b1 : Fin 2 := x ⟨4, by decide⟩
      let b2 : Fin 2 := x ⟨5, by decide⟩
      if w then
        match b2.val, b1.val with
        | 0, 0 => 0  | 0, 1 => -1 | 1, 0 => 1  | _, _ => -1
      else
        match b2.val, b1.val with
        | 0, 0 => 1  | 0, 1 => 1  | 1, 0 => 1  | _, _ => -1
  | 4, x =>
      let c1 : Fin 2 := x ⟨7, by decide⟩
      if w then (if c1.val = 1 then 1 else 0) else (if c1.val = 0 then 1 else 0)
  | 5, _ => 1
  | 6, x =>
      let a2 : Fin 2 := x ⟨2, by decide⟩
      let b2 : Fin 2 := x ⟨5, by decide⟩
      let c1 : Fin 2 := x ⟨7, by decide⟩
      if w then
        match a2.val, b2.val, c1.val with
        | 0, 0, 0 => 0  | 0, 0, 1 => 2  | 0, 1, 0 => -1 | 0, 1, 1 => -1
        | 1, 0, 0 => 2  | 1, 0, 1 => 0  | 1, 1, 0 => -1 | _, _, _ => 1
      else
        match a2.val, b2.val, c1.val with
        | 0, 0, 0 => 0  | 0, 0, 1 => -1 | 0, 1, 0 => -1 | 0, 1, 1 => 0
        | 1, 0, 0 => -1 | 1, 0, 1 => 0  | 1, 1, 0 => 0  | _, _, _ => 1

/-- Ring-generic sub-network contraction over any `[CommRing R]`. -/
def evalSubTNRing (R : Type*) [CommRing R] {E L : Type} [DecidableEq L] {Dom : L → Type}
    [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, LegAssign Dom (inc e) → R)
    (A : Finset E) (O : Finset L) (x : LegAssign Dom O) : R :=
  ∑ w : LegAssign Dom ((A.biUnion inc) \ O),
    ∏ e : A, T e.val (fun l =>
      if h : l.val ∈ O then x ⟨l.val, h⟩
      else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)

/-- Cast an integer factor tensor to any `[CommRing R]`. -/
def castFactorRing (R : Type*) [CommRing R] {E L : Type} {Dom : L → Type} {inc : E → Finset L}
    (T : ∀ e : E, LegAssign Dom (inc e) → ℤ) : ∀ e : E, LegAssign Dom (inc e) → R :=
  fun e x => (T e x : R)

lemma evalSubTNRing_cast (R : Type*) [CommRing R] {E L : Type} [DecidableEq L] {Dom : L → Type}
    [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, LegAssign Dom (inc e) → ℤ)
    (A : Finset E) (O : Finset L) (x : LegAssign Dom O) :
    evalSubTNRing R inc (castFactorRing R T) A O x =
      ((evalSubTNRing ℤ inc T A O x : ℤ) : R) := by
  unfold evalSubTNRing castFactorRing
  push_cast
  rfl

lemma evalSubTNK_eq_evalSubTNRing (K : Type) [Field K] {E L : Type} [DecidableEq L] {Dom : L → Type}
    [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, HNTensorK K Dom (inc e))
    (A : Finset E) (O : Finset L) (x : LegAssign Dom O) :
    evalSubTNK inc T A O x = evalSubTNRing K inc T A O x := rfl

/-- Raw integer contraction of `w1025FactorInt w` over explicit 4-bit active wire indices
`(a2, b1, b2, c1) ∈ (Fin 2)⁴` (zero `Pi.instFintype` overhead for instant kernel reduction). -/
def w1025RawSite (w : Bool) (e : Fin 7) (a2 b1 b2 c1 : Fin 2) : ℤ :=
  match e.val with
  | 0 => if w then -1 else 1
  | 1 => if w then (if a2.val = 1 then 1 else 0) else (if a2.val = 0 then 1 else 0)
  | 2 => if w then (if b1.val = 1 then 1 else 0) else (if b1.val = 0 then 1 else 0)
  | 3 =>
      if w then
        match b2.val, b1.val with
        | 0, 0 => 0  | 0, 1 => -1 | 1, 0 => 1  | _, _ => -1
      else
        match b2.val, b1.val with
        | 0, 0 => 1  | 0, 1 => 1  | 1, 0 => 1  | _, _ => -1
  | 4 => if w then (if c1.val = 1 then 1 else 0) else (if c1.val = 0 then 1 else 0)
  | 5 => 1
  | _ =>
      if w then
        match a2.val, b2.val, c1.val with
        | 0, 0, 0 => 0  | 0, 0, 1 => 2  | 0, 1, 0 => -1 | 0, 1, 1 => -1
        | 1, 0, 0 => 2  | 1, 0, 1 => 0  | 1, 1, 0 => -1 | _, _, _ => 1
      else
        match a2.val, b2.val, c1.val with
        | 0, 0, 0 => 0  | 0, 0, 1 => -1 | 0, 1, 0 => -1 | 0, 1, 1 => 0
        | 1, 0, 0 => -1 | 1, 0, 1 => 0  | 1, 1, 0 => 0  | _, _, _ => 1

lemma w1025FactorInt_eq_raw (w : Bool) (e : Fin 7) (x : LegAssign w1025Dom (theta332Inc e))
    (a2 b1 b2 c1 : Fin 2)
    (h2 : ∀ h : (2 : Fin 8) ∈ theta332Inc e, x ⟨2, h⟩ = a2)
    (h4 : ∀ h : (4 : Fin 8) ∈ theta332Inc e, x ⟨4, h⟩ = b1)
    (h5 : ∀ h : (5 : Fin 8) ∈ theta332Inc e, x ⟨5, h⟩ = b2)
    (h7 : ∀ h : (7 : Fin 8) ∈ theta332Inc e, x ⟨7, h⟩ = c1) :
    w1025FactorInt w e x = w1025RawSite w e a2 b1 b2 c1 := by
  fin_cases e
  · rfl
  · simp [w1025FactorInt, w1025RawSite, h2]
  · simp [w1025FactorInt, w1025RawSite, h4]
  · simp [w1025FactorInt, w1025RawSite, h4, h5]
  · simp [w1025FactorInt, w1025RawSite, h7]
  · rfl
  · simp [w1025FactorInt, w1025RawSite, h2, h5, h7]

/-- Fast computable evaluation of `evalSubTNRing ℤ theta332Inc (w1025FactorInt w) A O` by
reindexing `LegAssign w1025Dom I` onto the explicit product of active size-2 legs in `I`. -/
def sumBit2 (b : Bool) (f : Fin 2 → ℤ) : ℤ :=
  if b then f 0 + f 1 else f 0

def evalW1025Fast (w : Bool) (A : Finset (Fin 7)) (O : Finset (Fin 8))
    (a2₀ b1₀ b2₀ c1₀ : Fin 2) : ℤ :=
  let I := A.biUnion theta332Inc \ O
  sumBit2 (decide ((2 : Fin 8) ∈ I)) fun a2 =>
    sumBit2 (decide ((4 : Fin 8) ∈ I)) fun b1 =>
      sumBit2 (decide ((5 : Fin 8) ∈ I)) fun b2 =>
        sumBit2 (decide ((7 : Fin 8) ∈ I)) fun c1 =>
          ∏ e ∈ A, w1025RawSite w e
            (if (2 : Fin 8) ∈ I then a2 else a2₀)
            (if (4 : Fin 8) ∈ I then b1 else b1₀)
            (if (5 : Fin 8) ∈ I then b2 else b2₀)
            (if (7 : Fin 8) ∈ I then c1 else c1₀)

/-- `BitFin true = Fin 2`, `BitFin false = Fin 1`, with automatic `Fintype`. -/
private abbrev BitFin (b : Bool) : Type := Fin (if b then 2 else 1)

private def bitFinToFin2 : ∀ b : Bool, BitFin b → Fin 2
  | true, x  => x
  | false, _ => 0

private def fin2ToBitFin : ∀ b : Bool, Fin 2 → BitFin b
  | true, x  => x
  | false, _ => 0

private lemma bitFinToFin2_fin2ToBitFin {b : Bool} (hb : b = true) (x : Fin 2) :
    bitFinToFin2 b (fin2ToBitFin b x) = x := by
  subst hb; rfl

private lemma fin2ToBitFin_bitFinToFin2 (b : Bool) (x : BitFin b) :
    fin2ToBitFin b (bitFinToFin2 b x) = x := by
  cases b
  · have hx : x.val < 1 := x.isLt
    exact Fin.ext (by dsimp [fin2ToBitFin]; omega)
  · rfl

private lemma fin2ToBitFin_zero_eq_of_false {b : Bool} (hb : b = false) (x : BitFin b) :
    fin2ToBitFin b 0 = x := by
  subst hb
  have hx : x.val < 1 := x.isLt
  exact Fin.ext (by dsimp [fin2ToBitFin]; omega)

private lemma sum_bitFin (b : Bool) (f : Fin 2 → ℤ) :
    (∑ x : BitFin b, f (bitFinToFin2 b x)) = sumBit2 b f := by
  cases b
  · simp [BitFin, bitFinToFin2, sumBit2]
  · simp only [BitFin, bitFinToFin2, sumBit2, ↓reduceIte]
    exact Fin.sum_univ_two f

/-- Helper: `LegAssign w1025Dom I` is equivalent to the product of the 4 `BitFin` active size-2 legs. -/
private def legEquiv4 (I : Finset (Fin 8)) :
    (BitFin (decide ((2 : Fin 8) ∈ I)) ×
     BitFin (decide ((4 : Fin 8) ∈ I)) ×
     BitFin (decide ((5 : Fin 8) ∈ I)) ×
     BitFin (decide ((7 : Fin 8) ∈ I))) ≃ LegAssign w1025Dom I where
  toFun := fun ⟨a2, b1, b2, c1⟩ ⟨l, _⟩ =>
    match l with
    | 0 => ⟨0, Nat.zero_lt_one⟩
    | 1 => ⟨0, Nat.zero_lt_one⟩
    | 2 => bitFinToFin2 (decide ((2 : Fin 8) ∈ I)) a2
    | 3 => ⟨0, Nat.zero_lt_one⟩
    | 4 => bitFinToFin2 (decide ((4 : Fin 8) ∈ I)) b1
    | 5 => bitFinToFin2 (decide ((5 : Fin 8) ∈ I)) b2
    | 6 => ⟨0, Nat.zero_lt_one⟩
    | 7 => bitFinToFin2 (decide ((7 : Fin 8) ∈ I)) c1
  invFun := fun w =>
    (fin2ToBitFin _ (if h : (2 : Fin 8) ∈ I then w ⟨2, h⟩ else 0),
     fin2ToBitFin _ (if h : (4 : Fin 8) ∈ I then w ⟨4, h⟩ else 0),
     fin2ToBitFin _ (if h : (5 : Fin 8) ∈ I then w ⟨5, h⟩ else 0),
     fin2ToBitFin _ (if h : (7 : Fin 8) ∈ I then w ⟨7, h⟩ else 0))
  left_inv := fun ⟨a2, b1, b2, c1⟩ => by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · by_cases h : (2 : Fin 8) ∈ I
      · simp only [h, ↓reduceDIte]; exact fin2ToBitFin_bitFinToFin2 _ a2
      · simp only [h, ↓reduceDIte]; exact fin2ToBitFin_zero_eq_of_false (decide_eq_false h) a2
    · by_cases h : (4 : Fin 8) ∈ I
      · simp only [h, ↓reduceDIte]; exact fin2ToBitFin_bitFinToFin2 _ b1
      · simp only [h, ↓reduceDIte]; exact fin2ToBitFin_zero_eq_of_false (decide_eq_false h) b1
    · by_cases h : (5 : Fin 8) ∈ I
      · simp only [h, ↓reduceDIte]; exact fin2ToBitFin_bitFinToFin2 _ b2
      · simp only [h, ↓reduceDIte]; exact fin2ToBitFin_zero_eq_of_false (decide_eq_false h) b2
    · by_cases h : (7 : Fin 8) ∈ I
      · simp only [h, ↓reduceDIte]; exact fin2ToBitFin_bitFinToFin2 _ c1
      · simp only [h, ↓reduceDIte]; exact fin2ToBitFin_zero_eq_of_false (decide_eq_false h) c1
  right_inv := fun w => funext fun ⟨l, hl⟩ => by
    fin_cases l
    · dsimp only at hl ⊢; exact Subsingleton.elim _ _
    · dsimp only at hl ⊢; exact Subsingleton.elim _ _
    · dsimp only at hl
      change bitFinToFin2 (decide ((2 : Fin 8) ∈ I))
        (fin2ToBitFin (decide ((2 : Fin 8) ∈ I)) (if h : (2 : Fin 8) ∈ I then w ⟨2, h⟩ else 0)) = w ⟨2, hl⟩
      split_ifs with h
      · exact bitFinToFin2_fin2ToBitFin (decide_eq_true hl) (w ⟨2, hl⟩)
      · exact absurd hl h
    · dsimp only at hl ⊢; exact Subsingleton.elim _ _
    · dsimp only at hl
      change bitFinToFin2 (decide ((4 : Fin 8) ∈ I))
        (fin2ToBitFin (decide ((4 : Fin 8) ∈ I)) (if h : (4 : Fin 8) ∈ I then w ⟨4, h⟩ else 0)) = w ⟨4, hl⟩
      split_ifs with h
      · exact bitFinToFin2_fin2ToBitFin (decide_eq_true hl) (w ⟨4, hl⟩)
      · exact absurd hl h
    · dsimp only at hl
      change bitFinToFin2 (decide ((5 : Fin 8) ∈ I))
        (fin2ToBitFin (decide ((5 : Fin 8) ∈ I)) (if h : (5 : Fin 8) ∈ I then w ⟨5, h⟩ else 0)) = w ⟨5, hl⟩
      split_ifs with h
      · exact bitFinToFin2_fin2ToBitFin (decide_eq_true hl) (w ⟨5, hl⟩)
      · exact absurd hl h
    · dsimp only at hl ⊢; exact Subsingleton.elim _ _
    · dsimp only at hl
      change bitFinToFin2 (decide ((7 : Fin 8) ∈ I))
        (fin2ToBitFin (decide ((7 : Fin 8) ∈ I)) (if h : (7 : Fin 8) ∈ I then w ⟨7, h⟩ else 0)) = w ⟨7, hl⟩
      split_ifs with h
      · exact bitFinToFin2_fin2ToBitFin (decide_eq_true hl) (w ⟨7, hl⟩)
      · exact absurd hl h

lemma evalSubTNRing_w1025_eq_fast (w : Bool) (A : Finset (Fin 7)) (O : Finset (Fin 8))
    (x : LegAssign w1025Dom O) :
    evalSubTNRing ℤ theta332Inc (w1025FactorInt w) A O x =
    evalW1025Fast w A O
      (if h : (2 : Fin 8) ∈ O then x ⟨2, h⟩ else 0)
      (if h : (4 : Fin 8) ∈ O then x ⟨4, h⟩ else 0)
      (if h : (5 : Fin 8) ∈ O then x ⟨5, h⟩ else 0)
      (if h : (7 : Fin 8) ∈ O then x ⟨7, h⟩ else 0) := by
  let I := A.biUnion theta332Inc \ O
  unfold evalSubTNRing evalW1025Fast
  rw [← Equiv.sum_comp (legEquiv4 I)]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hStep : ∀ (a2 : BitFin (decide ((2 : Fin 8) ∈ I)))
      (b1 : BitFin (decide ((4 : Fin 8) ∈ I)))
      (b2 : BitFin (decide ((5 : Fin 8) ∈ I)))
      (c1 : BitFin (decide ((7 : Fin 8) ∈ I))),
      (∏ e : A, w1025FactorInt w e.val (fun l =>
        if h : l.val ∈ O then x ⟨l.val, h⟩
        else (legEquiv4 I (a2, b1, b2, c1))
          ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
      ∏ e ∈ A, w1025RawSite w e
        (if (2 : Fin 8) ∈ I then bitFinToFin2 _ a2 else if hO : (2 : Fin 8) ∈ O then x ⟨2, hO⟩ else 0)
        (if (4 : Fin 8) ∈ I then bitFinToFin2 _ b1 else if hO : (4 : Fin 8) ∈ O then x ⟨4, hO⟩ else 0)
        (if (5 : Fin 8) ∈ I then bitFinToFin2 _ b2 else if hO : (5 : Fin 8) ∈ O then x ⟨5, hO⟩ else 0)
        (if (7 : Fin 8) ∈ I then bitFinToFin2 _ c1 else if hO : (7 : Fin 8) ∈ O then x ⟨7, hO⟩ else 0) := by
    intro a2 b1 b2 c1
    rw [← Finset.prod_attach A (fun e => w1025RawSite w e _ _ _ _)]
    change (∏ e ∈ A.attach, _) = _
    refine Finset.prod_congr rfl fun ⟨e, he⟩ _ => ?_
    apply w1025FactorInt_eq_raw
    · intro hInc
      by_cases hO : (2 : Fin 8) ∈ O
      · have hNI : (2 : Fin 8) ∉ I := fun hI => (Finset.mem_sdiff.mp hI).2 hO
        simp [hO, hNI]
      · have hI : (2 : Fin 8) ∈ I := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, he, hInc⟩, hO⟩
        simp only [hO, hI, ↓reduceDIte, ↓reduceIte, legEquiv4]; rfl
    · intro hInc
      by_cases hO : (4 : Fin 8) ∈ O
      · have hNI : (4 : Fin 8) ∉ I := fun hI => (Finset.mem_sdiff.mp hI).2 hO
        simp [hO, hNI]
      · have hI : (4 : Fin 8) ∈ I := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, he, hInc⟩, hO⟩
        simp only [hO, hI, ↓reduceDIte, ↓reduceIte, legEquiv4]; rfl
    · intro hInc
      by_cases hO : (5 : Fin 8) ∈ O
      · have hNI : (5 : Fin 8) ∉ I := fun hI => (Finset.mem_sdiff.mp hI).2 hO
        simp [hO, hNI]
      · have hI : (5 : Fin 8) ∈ I := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, he, hInc⟩, hO⟩
        simp only [hO, hI, ↓reduceDIte, ↓reduceIte, legEquiv4]; rfl
    · intro hInc
      by_cases hO : (7 : Fin 8) ∈ O
      · have hNI : (7 : Fin 8) ∉ I := fun hI => (Finset.mem_sdiff.mp hI).2 hO
        simp [hO, hNI]
      · have hI : (7 : Fin 8) ∈ I := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, he, hInc⟩, hO⟩
        simp only [hO, hI, ↓reduceDIte, ↓reduceIte, legEquiv4]; rfl
  simp_rw [hStep]
  have h4 : ∀ (a2 b1 b2 : Fin 2),
      (∑ c1 : BitFin (decide ((7 : Fin 8) ∈ I)),
        ∏ e ∈ A, w1025RawSite w e a2 b1 b2
          (if (7 : Fin 8) ∈ I then bitFinToFin2 _ c1 else if hO : (7 : Fin 8) ∈ O then x ⟨7, hO⟩ else 0)) =
      sumBit2 (decide ((7 : Fin 8) ∈ I)) fun c1 =>
        ∏ e ∈ A, w1025RawSite w e a2 b1 b2
          (if (7 : Fin 8) ∈ I then c1 else if hO : (7 : Fin 8) ∈ O then x ⟨7, hO⟩ else 0) :=
    fun a2 b1 b2 => sum_bitFin (decide ((7 : Fin 8) ∈ I)) (fun c1 =>
      ∏ e ∈ A, w1025RawSite w e a2 b1 b2
        (if (7 : Fin 8) ∈ I then c1 else if hO : (7 : Fin 8) ∈ O then x ⟨7, hO⟩ else 0))
  have h3 : ∀ (a2 b1 : Fin 2),
      (∑ b2 : BitFin (decide ((5 : Fin 8) ∈ I)),
        sumBit2 (decide ((7 : Fin 8) ∈ I)) fun c1 =>
          ∏ e ∈ A, w1025RawSite w e a2 b1
            (if (5 : Fin 8) ∈ I then bitFinToFin2 _ b2 else if hO : (5 : Fin 8) ∈ O then x ⟨5, hO⟩ else 0)
            (if (7 : Fin 8) ∈ I then c1 else if hO : (7 : Fin 8) ∈ O then x ⟨7, hO⟩ else 0)) =
      sumBit2 (decide ((5 : Fin 8) ∈ I)) fun b2 =>
        sumBit2 (decide ((7 : Fin 8) ∈ I)) fun c1 =>
          ∏ e ∈ A, w1025RawSite w e a2 b1
            (if (5 : Fin 8) ∈ I then b2 else if hO : (5 : Fin 8) ∈ O then x ⟨5, hO⟩ else 0)
            (if (7 : Fin 8) ∈ I then c1 else if hO : (7 : Fin 8) ∈ O then x ⟨7, hO⟩ else 0) :=
    fun a2 b1 => sum_bitFin (decide ((5 : Fin 8) ∈ I)) (fun b2 =>
      sumBit2 (decide ((7 : Fin 8) ∈ I)) fun c1 =>
        ∏ e ∈ A, w1025RawSite w e a2 b1
          (if (5 : Fin 8) ∈ I then b2 else if hO : (5 : Fin 8) ∈ O then x ⟨5, hO⟩ else 0)
          (if (7 : Fin 8) ∈ I then c1 else if hO : (7 : Fin 8) ∈ O then x ⟨7, hO⟩ else 0))
  have h2 : ∀ (a2 : Fin 2),
      (∑ b1 : BitFin (decide ((4 : Fin 8) ∈ I)),
        sumBit2 (decide ((5 : Fin 8) ∈ I)) fun b2 =>
          sumBit2 (decide ((7 : Fin 8) ∈ I)) fun c1 =>
            ∏ e ∈ A, w1025RawSite w e a2
              (if (4 : Fin 8) ∈ I then bitFinToFin2 _ b1 else if hO : (4 : Fin 8) ∈ O then x ⟨4, hO⟩ else 0)
              (if (5 : Fin 8) ∈ I then b2 else if hO : (5 : Fin 8) ∈ O then x ⟨5, hO⟩ else 0)
              (if (7 : Fin 8) ∈ I then c1 else if hO : (7 : Fin 8) ∈ O then x ⟨7, hO⟩ else 0)) =
      sumBit2 (decide ((4 : Fin 8) ∈ I)) fun b1 =>
        sumBit2 (decide ((5 : Fin 8) ∈ I)) fun b2 =>
          sumBit2 (decide ((7 : Fin 8) ∈ I)) fun c1 =>
            ∏ e ∈ A, w1025RawSite w e a2
              (if (4 : Fin 8) ∈ I then b1 else if hO : (4 : Fin 8) ∈ O then x ⟨4, hO⟩ else 0)
              (if (5 : Fin 8) ∈ I then b2 else if hO : (5 : Fin 8) ∈ O then x ⟨5, hO⟩ else 0)
              (if (7 : Fin 8) ∈ I then c1 else if hO : (7 : Fin 8) ∈ O then x ⟨7, hO⟩ else 0) :=
    fun a2 => sum_bitFin (decide ((4 : Fin 8) ∈ I)) (fun b1 =>
      sumBit2 (decide ((5 : Fin 8) ∈ I)) fun b2 =>
        sumBit2 (decide ((7 : Fin 8) ∈ I)) fun c1 =>
          ∏ e ∈ A, w1025RawSite w e a2
            (if (4 : Fin 8) ∈ I then b1 else if hO : (4 : Fin 8) ∈ O then x ⟨4, hO⟩ else 0)
            (if (5 : Fin 8) ∈ I then b2 else if hO : (5 : Fin 8) ∈ O then x ⟨5, hO⟩ else 0)
            (if (7 : Fin 8) ∈ I then c1 else if hO : (7 : Fin 8) ∈ O then x ⟨7, hO⟩ else 0))
  simp_rw [h4, h3, h2]
  exact sum_bitFin (decide ((2 : Fin 8) ∈ I)) (fun a2 =>
    sumBit2 (decide ((4 : Fin 8) ∈ I)) fun b1 =>
      sumBit2 (decide ((5 : Fin 8) ∈ I)) fun b2 =>
        sumBit2 (decide ((7 : Fin 8) ∈ I)) fun c1 =>
          ∏ e ∈ A, w1025RawSite w e
            (if (2 : Fin 8) ∈ I then a2 else if hO : (2 : Fin 8) ∈ O then x ⟨2, hO⟩ else 0)
            (if (4 : Fin 8) ∈ I then b1 else if hO : (4 : Fin 8) ∈ O then x ⟨4, hO⟩ else 0)
            (if (5 : Fin 8) ∈ I then b2 else if hO : (5 : Fin 8) ∈ O then x ⟨5, hO⟩ else 0)
            (if (7 : Fin 8) ∈ I then c1 else if hO : (7 : Fin 8) ∈ O then x ⟨7, hO⟩ else 0))

/-- Kernel-verified exact agreement of ALL 8 premises of `(1025, 44068)` over `ℤ`. -/
lemma w1025_all_prems_agree_int :
    ∀ S ∈ theta332Prem_1025_44068,
      ∀ a2 b1 b2 c1 : Fin 2,
        evalW1025Fast false S (boundaryLegs theta332Inc S) a2 b1 b2 c1 =
        evalW1025Fast true S (boundaryLegs theta332Inc S) a2 b1 b2 c1 := by
  intro S hS
  simp only [theta332Prem_1025_44068, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Kernel-verified exact closed full contractions `Z₀ = -1` and `Z₁ = 1` (`Z₀ - Z₁ = -2`). -/
lemma w1025_full_vals_int :
    evalW1025Fast false Finset.univ ∅ 0 0 0 0 = -1 ∧
    evalW1025Fast true Finset.univ ∅ 0 0 0 0 = 1 := by
  decide

/-- Over **every** commutative ring `R`, the width-2 integer witness satisfies all 8 premises
of `(1025, 44068)` identically and has `Z₀ = -1`, `Z₁ = 1` (`Z₀ - Z₁ = -2`). -/
theorem w1025_44068_witness_commRing (R : Type*) [CommRing R] :
    (∀ S ∈ theta332Prem_1025_44068,
      ∀ x : LegAssign w1025Dom (boundaryLegs theta332Inc S),
        evalSubTNRing R theta332Inc (castFactorRing R (w1025FactorInt false))
          S (boundaryLegs theta332Inc S) x =
        evalSubTNRing R theta332Inc (castFactorRing R (w1025FactorInt true))
          S (boundaryLegs theta332Inc S) x) ∧
    evalSubTNRing R theta332Inc (castFactorRing R (w1025FactorInt false)) Finset.univ ∅ emptyLeg =
      (-1 : R) ∧
    evalSubTNRing R theta332Inc (castFactorRing R (w1025FactorInt true)) Finset.univ ∅ emptyLeg =
      (1 : R) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S hS x
    rw [evalSubTNRing_cast, evalSubTNRing_cast,
      evalSubTNRing_w1025_eq_fast, evalSubTNRing_w1025_eq_fast,
      w1025_all_prems_agree_int S hS]
  · rw [evalSubTNRing_cast, evalSubTNRing_w1025_eq_fast]
    have h0 : evalW1025Fast false Finset.univ ∅ 0 0 0 0 = -1 := w1025_full_vals_int.1
    simp only [Finset.notMem_empty, ↓reduceDIte, h0, Int.cast_neg, Int.cast_one]
  · rw [evalSubTNRing_cast, evalSubTNRing_w1025_eq_fast]
    have h1 : evalW1025Fast true Finset.univ ∅ 0 0 0 0 = 1 := w1025_full_vals_int.2
    simp only [Finset.notMem_empty, ↓reduceDIte, h1, Int.cast_one]

/-- **Theorem 2B (Width-2 Separation of `(1025, 44068)` Over Every Field of Characteristic `≠ 2`):**
For **every** field `K` with `(2 : K) ≠ 0`, `(1025, 44068)` has an explicit width-2 separating
twin with `Z₀ - Z₁ = -2 ≠ 0`, refuting `HyperTNEntailsK K`. -/
theorem theta332_1025_44068_not_entails_charNe2 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) :
    TwinLE K theta332Inc theta332Prem_1025_44068 2 ∧
    ¬ HyperTNEntailsK K theta332Inc (exactPremSet theta332Inc theta332Prem_1025_44068) := by
  have hTwin : TwinLE K theta332Inc theta332Prem_1025_44068 2 := by
    refine ⟨w1025Dom, fun _ => inferInstance, fun _ => inferInstance, w1025Dom_card_le_two,
      castFactorRing K (w1025FactorInt false), castFactorRing K (w1025FactorInt true), ?_, ?_⟩
    · intro S hS; funext x
      exact (w1025_44068_witness_commRing K).1 S hS x
    · intro hEq
      have hAt := congrFun hEq emptyLeg
      unfold evalFullTNK at hAt
      rw [evalSubTNK_eq_evalSubTNRing, evalSubTNK_eq_evalSubTNRing,
        (w1025_44068_witness_commRing K).2.1, (w1025_44068_witness_commRing K).2.2] at hAt
      apply h2
      calc (2 : K) = 1 - (-1) := by ring
        _ = 1 - 1 := by rw [hAt]
        _ = 0 := sub_self 1
  exact ⟨hTwin, hTwin.not_hyperTNEntailsK⟩

theorem theta332_1025_44068_not_entails_rat :
    ¬ HyperTNEntailsK ℚ theta332Inc (exactPremSet theta332Inc theta332Prem_1025_44068) :=
  (theta332_1025_44068_not_entails_charNe2 ℚ (by norm_num)).2

theorem theta332_1025_44068_not_entails_real :
    ¬ HyperTNEntailsK ℝ theta332Inc (exactPremSet theta332Inc theta332Prem_1025_44068) :=
  (theta332_1025_44068_not_entails_charNe2 ℝ (by norm_num)).2

theorem theta332_1025_44068_not_entails_complex :
    ¬ HyperTNEntailsK ℂ theta332Inc (exactPremSet theta332Inc theta332Prem_1025_44068) :=
  (theta332_1025_44068_not_entails_charNe2 ℂ (by norm_num)).2

private lemma zmod3_two_ne_zero : (2 : ZMod 3) ≠ 0 := by decide

theorem theta332_1025_44068_not_entails_zmod3 :
    ¬ HyperTNEntailsK (ZMod 3) theta332Inc (exactPremSet theta332Inc theta332Prem_1025_44068) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact (theta332_1025_44068_not_entails_charNe2 (ZMod 3) zmod3_two_ne_zero).2

/-- **Master Separation Theorem (`char2_vs_charZero_connected_separator`):**
`(1025, 44068)` on the connected 7-site exact-boundary graph `Θ(3,3,2)` entails unconditionally
over `ZMod 2` (and every characteristic-2 field), yet fails over `ℝ`, `ℚ`, and `ℂ` (and `ZMod 3`). -/
theorem char2_vs_charZero_connected_separator :
    HyperTNEntailsK (ZMod 2) theta332Inc (exactPremSet theta332Inc theta332Prem_1025_44068) ∧
    ¬ HyperTNEntailsK ℝ theta332Inc (exactPremSet theta332Inc theta332Prem_1025_44068) ∧
    ¬ HyperTNEntailsK ℚ theta332Inc (exactPremSet theta332Inc theta332Prem_1025_44068) ∧
    ¬ HyperTNEntailsK ℂ theta332Inc (exactPremSet theta332Inc theta332Prem_1025_44068) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨theta332_1025_44068_entails_char2 (ZMod 2),
    theta332_1025_44068_not_entails_real,
    theta332_1025_44068_not_entails_rat,
    theta332_1025_44068_not_entails_complex⟩

end Theta332Char2Separator

/-! ==========================================================================
## Part 4 — Unconditional All-Field Rigidity of Non-Fano `F₇⁻ ∪ {0123}` & Negative Control
========================================================================== -/

section NonFanoAllFieldRigidity

/-- The 6 lines of the Non-Fano hypergraph `F₇⁻` on `Fin 7`. -/
def f7Line : Fin 6 → Finset (Fin 7)
  | ⟨0, _⟩ => {0, 1, 2}
  | ⟨1, _⟩ => {0, 3, 4}
  | ⟨2, _⟩ => {0, 5, 6}
  | ⟨3, _⟩ => {1, 3, 5}
  | ⟨4, _⟩ => {1, 4, 6}
  | ⟨5, _⟩ => {2, 3, 6}

/-- The 6-premise Non-Fano family `F₇⁻`. -/
def f7MinusScopes : Finset (Finset (Fin 7)) :=
  { {0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6} }

/-- The 7-premise extended Non-Fano family `F₇⁻ ∪ {0123}`. -/
def f7Minus0123Scopes : Finset (Finset (Fin 7)) :=
  insert {0, 1, 2, 3} f7MinusScopes

/-- Edge type of the complete 21-wire graph `K₇` (`{(u, v) | u < v}`). -/
abbrev K7Edge := { p : Fin 7 × Fin 7 // p.1 < p.2 }

/-- Full 21-wire complete graph `K₇` incidence on `Fin 7`. -/
def k7Inc (v : Fin 7) : Finset K7Edge :=
  Finset.univ.filter (fun e : K7Edge => e.val.1 = v ∨ e.val.2 = v)

lemma k7Edge_card : Fintype.card K7Edge = 21 := by decide

/-- The 4-wire cut `{(0,5), (0,6), (1,4), (1,6)}` on `K₇`. -/
def k7Cut : Finset K7Edge :=
  { ⟨(0, 5), by decide⟩, ⟨(0, 6), by decide⟩, ⟨(1, 4), by decide⟩, ⟨(1, 6), by decide⟩ }

/-- Cut orientation on `K₇`: lower-index endpoint (`0` or `1`) on the upper/layer-0 side (`true`),
higher-index endpoint (`4`, `5`, or `6`) on the lower/layer-1 side (`false`). -/
def k7CutSide (e : K7Edge) (v : Fin 7) : Bool :=
  decide (e.val.1 = v)

/-- The 6-ary-3-hyperedge realization of `F₇⁻` on `Fin 7` (`6` hyperedges, each of arity `3`). -/
def f7mHypInc (v : Fin 7) : Finset (Fin 6) :=
  Finset.univ.filter (fun h : Fin 6 => v ∈ f7Line h)

/-- The 2-hyperedge cut `{h₂ = {0,5,6}, h₄ = {1,4,6}}` on 6-hyperedge `F₇⁻`. -/
def f7mHypCut : Finset (Fin 6) := {2, 4}

/-- Cut orientation on 6-hyperedge `F₇⁻`: detaching `0` from `{5,6}` in `h₂` and `1` from `{4,6}` in `h₄`. -/
def f7mHypCutSide (_ : Fin 6) (v : Fin 7) : Bool :=
  decide (v.val ≤ 1)

/-- 1-copy flip `1⁷ → {0, 1, 4, 5}` via line `{2, 3, 6}`. -/
def nonFano_path1y : List (Finset (Fin 7)) :=
  [ {2, 3, 6} ]

/-- Explicit 16-flip 2-layer certificate proving `M_∅² = M_{0145} · M_∅` on BOTH 21-wire `K₇`
and 6-hyperedge `F₇⁻`. -/
def nonFano_pathEq1 : List (Finset (Fin 7) × Finset (Fin 7)) :=
  [ ({0, 5, 6}, {5, 6}),
    ({2, 3, 6}, ∅),
    ({0, 1, 2, 3}, {0, 1, 2, 3}),
    ({2, 3, 6}, {2, 3, 6}),
    ({1, 4, 6}, {4, 6}),
    ({0, 1, 2, 3}, ∅),
    ({0, 1, 2}, ∅),
    ({0, 5, 6}, {5, 6}),
    ({0, 3, 4}, ∅),
    ({2, 3, 6}, {2, 3, 6}),
    ({0, 1, 2, 3}, ∅),
    ({0, 1, 2}, ∅),
    ({1, 4, 6}, {4, 6}),
    ({1, 3, 5}, ∅),
    ({2, 3, 6}, ∅),
    ({0, 1, 2, 3}, {0, 1, 2, 3}) ]

/-- Explicit 16-flip 2-layer certificate proving `M_{0145}² = M_∅ · M_{0145}` on BOTH 21-wire `K₇`
and 6-hyperedge `F₇⁻`. -/
def nonFano_pathEq2 : List (Finset (Fin 7) × Finset (Fin 7)) :=
  [ ({2, 3, 6}, {2, 3, 6}),
    ({0, 5, 6}, {5, 6}),
    ({0, 1, 2, 3}, {0, 1, 2, 3}),
    ({2, 3, 6}, {2, 3, 6}),
    ({1, 4, 6}, {4, 6}),
    ({0, 1, 2, 3}, ∅),
    ({0, 1, 2}, ∅),
    ({0, 5, 6}, {5, 6}),
    ({0, 3, 4}, ∅),
    ({2, 3, 6}, {2, 3, 6}),
    ({0, 1, 2, 3}, ∅),
    ({0, 1, 2}, ∅),
    ({1, 4, 6}, {4, 6}),
    ({1, 3, 5}, ∅),
    ({0, 1, 2, 3}, {0, 1, 2, 3}),
    ({2, 3, 6}, {2, 3, 6}) ]

/-- **Theorem 3A (Unconditional All-Field Rigidity of Non-Fano `F₇⁻ ∪ {0123}` on Full 21-Wire `K₇`):**
Over **every** field `K` (characteristic `0` or `p > 0`), at arbitrary finite positive wire
dimensions and for arbitrary singular tensors, `F₇⁻ ∪ {0123}` entails closed target equality
on full 21-wire `K₇`. -/
theorem nonFano_0123_entails_allFields (K : Type) [Field K] :
    HyperTNEntailsK K k7Inc (exactPremSet k7Inc f7Minus0123Scopes) :=
  hyperTNEntailsK_allFields_of_twoLayerNil2 K k7Inc k7Cut k7CutSide
    f7Minus0123Scopes ∅ {0, 1, 4, 5} [] nonFano_path1y nonFano_pathEq1 nonFano_pathEq2
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Corollary (Every Binary-Edge Subgraph of `K₇`):**
Via dim-1 wire specialization, `F₇⁻ ∪ {0123}` is unconditionally all-field rigid on **every**
binary-edge subgraph `keep ⊆ E(K₇)`. -/
theorem nonFano_0123_entails_allFields_subgraph (K : Type) [Field K] (keep : Finset K7Edge) :
    HyperTNEntailsK K (fun v => k7Inc v ∩ keep)
      (exactPremSet (fun v => k7Inc v ∩ keep) f7Minus0123Scopes) :=
  hyperTNEntailsK_of_wireSubset k7Inc keep f7Minus0123Scopes (nonFano_0123_entails_allFields K)

/-- **Theorem 3B (6-Ary-3-Hyperedge Realization of `F₇⁻ ∪ {0123}`):**
The exact same `16 + 16` flips across the 2-hyperedge cut `{h₀₅₆, h₁₄₆}` prove unconditional
all-field rigidity on the 6-ary-3-hyperedge realization of `F₇⁻`. -/
theorem nonFano_0123_hyp_entails_allFields (K : Type) [Field K] :
    HyperTNEntailsK K f7mHypInc (exactPremSet f7mHypInc f7Minus0123Scopes) :=
  hyperTNEntailsK_allFields_of_twoLayerNil2 K f7mHypInc f7mHypCut f7mHypCutSide
    f7Minus0123Scopes ∅ {0, 1, 4, 5} [] nonFano_path1y nonFano_pathEq1 nonFano_pathEq2
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Theorem 3C (Negative Control — Deleting `{0123}` Separates `F₇⁻` at Width 1):**
For **every** hypergraph realization `inc : Fin 7 → Finset L` and **every** field `K` containing
a primitive cube root of unity `ζ` (`ζ ^ 3 = 1 ∧ ζ ≠ 1`), Non-Fano `F₇⁻` alone separates at
width 1 (`T₀ ≡ 1`, `T₁ ≡ ζ`: every line has size `3` giving `ζ³ = 1`, while full product is
`ζ⁷ = ζ ≠ 1`). -/
theorem nonFano_without_0123_twin_of_cubeRoot {K : Type} [Field K]
    {L : Type} [Fintype L] [DecidableEq L] (inc : Fin 7 → Finset L)
    (ζ : K) (h3 : ζ ^ 3 = 1) (hne : ζ ≠ 1) :
    TwinLE K inc f7MinusScopes 1 ∧
    ¬ HyperTNEntailsK K inc (exactPremSet inc f7MinusScopes) := by
  have hTwin : TwinLE K inc f7MinusScopes 1 := by
    refine ⟨fun _ => PUnit, fun _ => inferInstance, fun _ => inferInstance,
      fun _ => by simp, fun _ _ => (1 : K), fun _ _ => ζ, ?_, ?_⟩
    · intro S hS; funext x
      rw [evalSubTNK_dim1, evalSubTNK_dim1, Finset.prod_const_one, Finset.prod_const]
      have hCard : S.card = 3 := by
        simp only [f7MinusScopes, Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hCard, h3]
    · intro hEq
      have hAt := congrFun hEq emptyLeg
      unfold evalFullTNK at hAt
      rw [evalSubTNK_dim1, evalSubTNK_dim1, Finset.prod_const_one, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin] at hAt
      have h7 : ζ ^ 7 = ζ := by
        calc ζ ^ 7 = (ζ ^ 3) ^ 2 * ζ := by ring
          _ = ζ := by rw [h3, one_pow, one_mul]
      exact hne (h7.symm.trans hAt.symm)
  exact ⟨hTwin, hTwin.not_hyperTNEntailsK⟩

private lemma prime_seven : Nat.Prime 7 := by decide
private lemma zmod7_two_cube : (2 : ZMod 7) ^ 3 = 1 := by decide
private lemma zmod7_two_ne_one : (2 : ZMod 7) ≠ 1 := by decide

/-- Negative control instantiated over `ℂ` and `ZMod 7` on both full 21-wire `K₇` and
6-ary-3-hyperedge `F₇⁻`. -/
theorem nonFano_without_0123_not_entails :
    let _ : Fact (Nat.Prime 7) := ⟨prime_seven⟩
    ¬ HyperTNEntailsK ℂ k7Inc (exactPremSet k7Inc f7MinusScopes) ∧
    ¬ HyperTNEntailsK ℂ f7mHypInc (exactPremSet f7mHypInc f7MinusScopes) ∧
    ¬ HyperTNEntailsK (ZMod 7) k7Inc (exactPremSet k7Inc f7MinusScopes) ∧
    ¬ HyperTNEntailsK (ZMod 7) f7mHypInc (exactPremSet f7mHypInc f7MinusScopes) := by
  let _ : Fact (Nat.Prime 7) := ⟨prime_seven⟩
  obtain ⟨ζ, h3, hne⟩ := exists_complex_cube_root
  exact ⟨(nonFano_without_0123_twin_of_cubeRoot k7Inc ζ h3 hne).2,
    (nonFano_without_0123_twin_of_cubeRoot f7mHypInc ζ h3 hne).2,
    (nonFano_without_0123_twin_of_cubeRoot k7Inc (2 : ZMod 7) zmod7_two_cube zmod7_two_ne_one).2,
    (nonFano_without_0123_twin_of_cubeRoot f7mHypInc (2 : ZMod 7) zmod7_two_cube zmod7_two_ne_one).2⟩

end NonFanoAllFieldRigidity

end CharTwoFrobeniusAndNonFano
end R21
end Causality
