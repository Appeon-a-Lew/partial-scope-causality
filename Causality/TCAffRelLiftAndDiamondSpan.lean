import Causality.TCRankFreeReductions
import Mathlib.FieldTheory.Finite.Basic

/-!
# `AffRel` Prime-Field Lifting, Diamond Overlap & Core-Frame Span Closure, and Scalar-Premise Decidability (`TCAffRelLiftAndDiamondSpan`)

Three clean structural theorems advancing Goal 2A, the last `k = 5` / `k = 11` diamond frontier,
and open-vs-scalar tensor-network decidability:

## Part 1 — Exact `AffRel_{𝔽_p} → 𝔽_q` Tensor-Twin Lift
For ANY two distinct primes `p ≠ q`, EVERY Mal'cev / affine-relation family `R` over `𝔽_p`
(`IsMalcev (R e)`) lifts via the `(q - 1)`-fold coordinatewise indicator tensor over `𝔽_q`
(`liftAffTensor q inc R` on leg domains `Fin (q - 1) → G l`) so that for EVERY sub-contraction
`(A, O)` (including disconnected and non-boundary-closed contractions!):
`evalSubTNK (ZMod q) inc (liftAffTensor q inc R) A O x = 1` iff every slice `j : Fin (q - 1)` lies
in `evalSubAffRel inc R A O`, and `0` otherwise.
* `evalSubTNK_liftAffTensor`: exact slice-indicator contraction law for all `(A, O)`.
* `affRel_twin_lifts_to_prime_field`: every `AffRel_{𝔽_p}` twin lifts to a `ZMod q` tensor twin.
* `no_affRel_twin_of_prime_field_entails`: entailment over even ONE prime field `𝔽_q` (`q ≠ p`)
  completely rules out any `AffRel_{𝔽_p}` separator (closing all-fields Option A for Goal 2A).

## Part 2 — Diamond Rank-Free Overlap Rule & Core-Frame Span Nesting Closure
On any `SplitBoxTwin k ℱ`:
* `splitBox_overlap_hX₁`, `splitBox_overlap_hX₂`: if `A, C, A ∩ C ∈ ℱ`, then `hX₁` and `hX₂`
  hold on `A ∪ C` via 3 rank-free moves (`∅ → A → A \ C → A ∪ C`), with zero inverses and no
  extra `K`-copies.
* `splitBox_k11_3710_implies_univ`: on `k = 11`, `{3, 7, 10}` implies the full `11`-set `univ`.
* `swapModels`: model-1 ↔ model-2 involution on `SplitBoxTwin`.
* `splitBox_transfer7_of_span`: general 7-step singleton-only transfer closure lemma.
* `a89ae8c6_no_nested_wire1`: on `k = 5` maximal class `a89ae8c6`, NO `SplitBoxTwin` can have
  nested core-frame spans on wire `1` (`L_{2,1} ⊆ L_{1,1}` or `L_{1,1} ⊆ L_{2,1}`).
* `e9acca86_no_nested_wire0_or_1`: on `e9acca86`, NO `SplitBoxTwin` can have nested core-frame
  spans on wire `0` OR wire `1`.
* `f99aacc86_no_both_nested_01`: on `99aacc86` (via an exact 9-step transfer path), NO
  `SplitBoxTwin` can have both wires `0` and `1` nested in the same direction.

## Part 3 — Exact Connected-Component Characterization for Scalar-Premise `HyperTNEntails`
When every premise in `Prem` is scalar (`p.2 = ∅`) and empty or factor-connected:
* `scalar_block_realizes_any`: explicit block-indexed tensor network on `Dom l := ↥ℱ`
  simultaneously realizing ANY prescribed real values `a : Finset E → ℝ` on all `A ∈ ℱ`.
* `scalar_hyperTNEntails_iff`: `HyperTNEntails inc Prem ↔ ∀ e : E, (compOf inc e, ∅) ∈ Prem`.
-/

namespace Causality.TCAffRelLiftAndDiamondSpan

open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCRealificationAndAffRel
open Causality.TCK10K12Resolution
open Causality.TCSwapProj
open Causality.TCGroupGaugeObstruction
open Causality.TCRankFreeReductions
open scoped BigOperators

/-! ==========================================================================
## Part 1 — Exact `AffRel_{𝔽_p} → 𝔽_q` Tensor-Twin Lift
========================================================================== -/

section AffRelLift

/-- Patching an open leg assignment `x` on `O` and an internal assignment `w` on `(A.biUnion inc) \ O`
onto `inc e` for `e ∈ A`. -/
def patchAff {E L : Type} [DecidableEq L] {G : L → Type}
    (inc : E → Finset L) {A : Finset E} {O : Finset L}
    (x : LegAssign G O) (w : LegAssign G ((A.biUnion inc) \ O)) (e : A) :
    LegAssign G (inc e.val) :=
  fun l =>
    if h : l.val ∈ O then x ⟨l.val, h⟩
    else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩

/-- The fiber of internal completions of an open assignment `x` for `evalSubAffRel inc R A O`. -/
def affFiber {E L : Type} [DecidableEq L] {G : L → Type} (inc : E → Finset L)
    (R : ∀ e : E, AffRelTensor G (inc e)) (A : Finset E) (O : Finset L)
    (x : LegAssign G O) : Set (LegAssign G ((A.biUnion inc) \ O)) :=
  { w | ∀ e : A, patchAff inc x w e ∈ R e.val }

lemma mem_evalSubAffRel_iff_fiber_nonempty {E L : Type} [DecidableEq L] {G : L → Type}
    (inc : E → Finset L) (R : ∀ e : E, AffRelTensor G (inc e)) (A : Finset E) (O : Finset L)
    (x : LegAssign G O) :
    x ∈ evalSubAffRel inc R A O ↔ (affFiber inc R A O x).Nonempty :=
  Iff.rfl

/-- Key affine-patch identity:
`patchAff inc x' (w - w₀ + w'₀) = patchAff inc x w - patchAff inc x w₀ + patchAff inc x' w'₀`. -/
lemma patchAff_malcev {E L : Type} [DecidableEq L] {G : L → Type} [∀ l, AddCommGroup (G l)]
    (inc : E → Finset L) {A : Finset E} {O : Finset L}
    (x x' : LegAssign G O) (w w₀ w'₀ : LegAssign G ((A.biUnion inc) \ O)) (e : A) :
    patchAff inc x' (w - w₀ + w'₀) e =
      patchAff inc x w e - patchAff inc x w₀ e + patchAff inc x' w'₀ e := by
  funext l
  simp only [patchAff, Pi.sub_apply, Pi.add_apply]
  split_ifs
  · abel
  · rfl

/-- Any two nonempty fibers of a Mal'cev contraction are in explicit bijection via `w ↦ w - w₀ + w'₀`,
so all nonempty fibers have the EXACT same cardinality! -/
noncomputable def malcev_fiber_equiv {E L : Type} [DecidableEq L] {G : L → Type}
    [∀ l, AddCommGroup (G l)]
    (inc : E → Finset L) (R : ∀ e : E, AffRelTensor G (inc e))
    (hM : ∀ e, IsMalcev (R e)) (A : Finset E) (O : Finset L)
    {x x' : LegAssign G O} {w₀ w'₀ : LegAssign G ((A.biUnion inc) \ O)}
    (hw₀ : w₀ ∈ affFiber inc R A O x) (hw'₀ : w'₀ ∈ affFiber inc R A O x') :
    affFiber inc R A O x ≃ affFiber inc R A O x' where
  toFun w := ⟨w.val - w₀ + w'₀, fun e => by
    rw [patchAff_malcev inc x x' w.val w₀ w'₀ e]
    exact hM e.val _ (w.2 e) _ (hw₀ e) _ (hw'₀ e)⟩
  invFun w' := ⟨w'.val - w'₀ + w₀, fun e => by
    rw [patchAff_malcev inc x' x w'.val w'₀ w₀ e]
    exact hM e.val _ (w'.2 e) _ (hw'₀ e) _ (hw₀ e)⟩
  left_inv w := Subtype.ext (by funext l; simp only [Pi.sub_apply, Pi.add_apply]; abel)
  right_inv w' := Subtype.ext (by funext l; simp only [Pi.sub_apply, Pi.add_apply]; abel)

/-- Every fiber of a Mal'cev contraction is itself Mal'cev-closed. -/
lemma affFiber_isMalcev {E L : Type} [DecidableEq L] {G : L → Type} [∀ l, AddCommGroup (G l)]
    (inc : E → Finset L) (R : ∀ e : E, AffRelTensor G (inc e))
    (hM : ∀ e, IsMalcev (R e)) (A : Finset E) (O : Finset L) (x : LegAssign G O) :
    IsMalcev (affFiber inc R A O x) := by
  intro w₁ hw₁ w₂ hw₂ w₃ hw₃ e
  rw [patchAff_malcev inc x x w₁ w₂ w₃ e]
  exact hM e.val _ (hw₁ e) _ (hw₂ e) _ (hw₃ e)

/-- Any nonempty Mal'cev subset of a finite `ZMod p`-module (`p` prime) has cardinality `p ^ r`
for some `r : ℕ`. -/
lemma malcev_card_eq_pow_prime {p : ℕ} [hp : Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [DecidableEq V]
    (S : Set V) [DecidablePred (· ∈ S)] (hM : IsMalcev S) (hne : S.Nonempty) :
    ∃ r : ℕ, Fintype.card S = p ^ r := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rcases hne with ⟨x₀, hx₀⟩
  let U : Submodule (ZMod p) V :=
    { carrier := { v | x₀ + v ∈ S }
      zero_mem' := by simpa using hx₀
      add_mem' := by
        intro u₁ u₂ hu₁ hu₂
        show x₀ + (u₁ + u₂) ∈ S
        have h := hM (x₀ + u₁) hu₁ x₀ hx₀ (x₀ + u₂) hu₂
        convert h using 1; abel
      smul_mem' := by
        intro c u hu
        show x₀ + c • u ∈ S
        have hnat : ∀ n : ℕ, x₀ + (n : ZMod p) • u ∈ S := by
          intro n
          induction n with
          | zero => simpa using hx₀
          | succ k ih =>
            have h := hM (x₀ + (k : ZMod p) • u) ih x₀ hx₀ (x₀ + u) hu
            convert h using 1
            push_cast
            rw [add_smul, one_smul]
            abel
        have hc : (c.val : ZMod p) = c := ZMod.natCast_zmod_val c
        rw [← hc]
        exact hnat c.val }
  have eSU : S ≃ U :=
    { toFun := fun s => ⟨s.val - x₀, by show x₀ + (s.val - x₀) ∈ S; convert s.2 using 1; abel⟩
      invFun := fun u => ⟨x₀ + u.val, u.2⟩
      left_inv := fun s => Subtype.ext (by simp)
      right_inv := fun u => Subtype.ext (by simp) }
  have : Module.Finite (ZMod p) U := Module.Finite.of_finite
  let b := Module.finBasis (ZMod p) U
  have eUF : U ≃ (Fin (Module.finrank (ZMod p) U) → ZMod p) := b.equivFun.toEquiv
  refine ⟨Module.finrank (ZMod p) U, ?_⟩
  rw [Fintype.card_congr (eSU.trans eUF), Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Fermat's Little Theorem in `ZMod q`: for distinct primes `p ≠ q`, `(p : ZMod q) ^ (q - 1) = 1`. -/
lemma prime_pow_sub_one_eq_one {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hpq : p ≠ q) :
    ((p : ZMod q) ^ (q - 1)) = 1 := by
  have : NeZero q := ⟨hq.out.ne_zero⟩
  have hp0 : (p : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp h0
    exact hpq ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp hdvd).symm
  exact ZMod.pow_card_sub_one_eq_one hp0

/-- Lifted leg domain for the `AffRel_{𝔽_p} → 𝔽_q` tensor lift: `(q - 1)` independent slices of `G l`. -/
abbrev LiftAffDom {L : Type} (G : L → Type) (q : ℕ) (l : L) : Type := Fin (q - 1) → G l

/-- Slice projection of a lifted leg assignment onto slice `j : Fin (q - 1)`. -/
def sliceAff {L : Type} {G : L → Type} {q : ℕ} {S : Finset L}
    (j : Fin (q - 1)) (x : LegAssign (LiftAffDom G q) S) : LegAssign G S :=
  fun l => x l j

open Classical in
/-- Indicator tensor over `ZMod q` of the `(q - 1)`-fold coordinatewise product `(R e)^{q-1}`. -/
noncomputable def liftAffTensor {E L : Type} (q : ℕ) {G : L → Type}
    (inc : E → Finset L) (R : ∀ e : E, AffRelTensor G (inc e))
    (e : E) : HNTensorK (ZMod q) (LiftAffDom G q) (inc e) :=
  fun x => if ∀ j : Fin (q - 1), sliceAff j x ∈ R e then (1 : ZMod q) else 0

open Classical in
/-- **HEADLINE THEOREM 1A (`evalSubTNK_liftAffTensor`):**
For ANY two distinct primes `p ≠ q`, ANY finite hypergraph `(E, L, inc)`, ANY Mal'cev family `R`
over finite `ZMod p`-modules `G l`, and ANY sub-contraction `(A, O)` (including disconnected and
non-boundary-closed contractions!), the lifted `ZMod q`-tensor contraction is **identically** the
indicator of `(evalSubAffRel inc R A O)^{q-1}`! -/
theorem evalSubTNK_liftAffTensor {E L : Type} [DecidableEq L]
    {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p ≠ q)
    {G : L → Type} [∀ l, AddCommGroup (G l)] [∀ l, Module (ZMod p) (G l)]
    [∀ l, Fintype (G l)] [∀ l, DecidableEq (G l)]
    (inc : E → Finset L) (R : ∀ e : E, AffRelTensor G (inc e))
    (hM : ∀ e, IsMalcev (R e)) (A : Finset E) (O : Finset L)
    (x : LegAssign (LiftAffDom G q) O) :
    evalSubTNK (K := ZMod q) inc (liftAffTensor q inc R) A O x =
      if ∀ j : Fin (q - 1), sliceAff j x ∈ evalSubAffRel inc R A O then (1 : ZMod q) else 0 := by
  have : NeZero q := ⟨hq.out.ne_zero⟩
  set W : Finset L := (A.biUnion inc) \ O
  let eW : LegAssign (LiftAffDom G q) W ≃ (Fin (q - 1) → LegAssign G W) :=
    { toFun := fun w j l => w l j
      invFun := fun ws l j => ws j l
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  -- Step 1: Rewrite `evalSubTNK` as a product over slices `j : Fin (q - 1)` of fiber cardinalities in `ZMod q`
  have hprod :
      evalSubTNK (K := ZMod q) inc (liftAffTensor q inc R) A O x =
        ∏ j : Fin (q - 1),
          ∑ w : LegAssign G W,
            if w ∈ affFiber inc R A O (sliceAff j x) then (1 : ZMod q) else 0 := by
    unfold evalSubTNK liftAffTensor
    rw [Fintype.prod_sum]
    rw [← Equiv.sum_comp eW.symm]
    apply Finset.sum_congr rfl
    intro ws _
    have hcond : ∀ e : A,
        (∀ j : Fin (q - 1),
          sliceAff j (fun l : inc e.val =>
            if h : l.val ∈ O then x ⟨l.val, h⟩
            else eW.symm ws ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)
            ∈ R e.val) ↔
        (∀ j : Fin (q - 1), patchAff inc (sliceAff j x) (ws j) e ∈ R e.val) := by
      intro e
      apply forall_congr'; intro j
      have heq : sliceAff j (fun l : inc e.val =>
            if h : l.val ∈ O then x ⟨l.val, h⟩
            else eW.symm ws ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) =
          patchAff inc (sliceAff j x) (ws j) e := by
        funext l; simp only [sliceAff, patchAff, eW, Equiv.coe_fn_symm_mk]
        split_ifs <;> rfl
      rw [heq]
    have hL : (∏ e : A, if ∀ j : Fin (q - 1),
          sliceAff j (fun l : inc e.val =>
            if h : l.val ∈ O then x ⟨l.val, h⟩
            else eW.symm ws ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)
            ∈ R e.val then (1 : ZMod q) else 0) =
        if ∀ j : Fin (q - 1), ws j ∈ affFiber inc R A O (sliceAff j x) then (1 : ZMod q) else 0 := by
      by_cases hall : ∀ j : Fin (q - 1), ws j ∈ affFiber inc R A O (sliceAff j x)
      · rw [ite_eq_left_iff.mpr (fun h => absurd hall h)]
        apply Finset.prod_eq_one; intro e _
        have he : ∀ j : Fin (q - 1), patchAff inc (sliceAff j x) (ws j) e ∈ R e.val := fun j => hall j e
        exact ite_eq_left_iff.mpr (fun h => absurd ((hcond e).mpr he) h)
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hall)]
        have hex : ∃ e : A, ¬ ∀ j : Fin (q - 1), patchAff inc (sliceAff j x) (ws j) e ∈ R e.val := by
          by_contra hno; push Not at hno
          exact hall (fun j e => hno e j)
        rcases hex with ⟨e₀, he₀⟩
        apply Finset.prod_eq_zero (Finset.mem_univ e₀)
        exact ite_eq_right_iff.mpr (fun h => (he₀ ((hcond e₀).mp h)).elim)
    have hR : (∏ j : Fin (q - 1),
          if ws j ∈ affFiber inc R A O (sliceAff j x) then (1 : ZMod q) else 0) =
        if ∀ j : Fin (q - 1), ws j ∈ affFiber inc R A O (sliceAff j x) then (1 : ZMod q) else 0 := by
      by_cases hall : ∀ j : Fin (q - 1), ws j ∈ affFiber inc R A O (sliceAff j x)
      · rw [ite_eq_left_iff.mpr (fun h => absurd hall h)]
        exact Finset.prod_eq_one (fun j _ => ite_eq_left_iff.mpr (fun h => absurd (hall j) h))
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hall)]
        push Not at hall
        rcases hall with ⟨j₀, hj₀⟩
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right_iff.mpr (fun h => absurd h hj₀))
    rw [hL, hR]
  rw [hprod]
  -- Step 2: Evaluate the product over slices
  by_cases hall : ∀ j : Fin (q - 1), sliceAff j x ∈ evalSubAffRel inc R A O
  · rw [ite_eq_left_iff.mpr (fun h => absurd hall h)]
    have hq2 : 0 < q - 1 := Nat.sub_pos_of_lt hq.out.one_lt
    let j₀ : Fin (q - 1) := ⟨0, hq2⟩
    rcases (mem_evalSubAffRel_iff_fiber_nonempty inc R A O (sliceAff j₀ x)).mp (hall j₀) with ⟨w₀, hw₀⟩
    rcases malcev_card_eq_pow_prime (p := p) (affFiber inc R A O (sliceAff j₀ x))
        (affFiber_isMalcev inc R hM A O (sliceAff j₀ x)) ⟨w₀, hw₀⟩ with ⟨r, hr⟩
    have hslice : ∀ j : Fin (q - 1),
        (∑ w : LegAssign G W, if w ∈ affFiber inc R A O (sliceAff j x) then (1 : ZMod q) else 0) =
        ((p : ZMod q) ^ r) := by
      intro j
      rcases (mem_evalSubAffRel_iff_fiber_nonempty inc R A O (sliceAff j x)).mp (hall j) with ⟨wj, hwj⟩
      have hsum : (∑ w : LegAssign G W, if w ∈ affFiber inc R A O (sliceAff j x) then (1 : ZMod q) else 0) =
          (Fintype.card (affFiber inc R A O (sliceAff j x)) : ZMod q) := by
        rw [Finset.sum_boole]
        congr 1
        rw [Fintype.card_subtype]
      rw [hsum]
      have hcard_eq : Fintype.card (affFiber inc R A O (sliceAff j x)) =
          Fintype.card (affFiber inc R A O (sliceAff j₀ x)) :=
        Fintype.card_congr (malcev_fiber_equiv inc R hM A O hwj hw₀)
      rw [hcard_eq, hr]
      push_cast
      rfl
    simp_rw [hslice]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm r (q - 1), pow_mul]
    rw [prime_pow_sub_one_eq_one hpq, one_pow]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hall)]
    push Not at hall
    rcases hall with ⟨j₀, hj₀⟩
    apply Finset.prod_eq_zero (Finset.mem_univ j₀)
    apply Finset.sum_eq_zero; intro w _
    have hnot : w ∉ affFiber inc R A O (sliceAff j₀ x) := fun hw => hj₀ ⟨w, hw⟩
    simp only [hnot, ↓reduceIte]

open Classical in
/-- **HEADLINE THEOREM 1B (`affRel_twin_lifts_to_prime_field`):**
Every `AffRel_{𝔽_p}` twin (`R₁, R₂` Mal'cev-closed over finite `ZMod p`-modules agreeing on every
premise `(A, O) ∈ Prem` while differing on the full contraction `(univ, ∅)`) lifts to a genuine
tensor-network twin over `ZMod q` for **every** prime `q ≠ p` (`¬ HyperTNEntailsK (ZMod q) inc Prem`)! -/
theorem affRel_twin_lifts_to_prime_field {E L : Type} [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L]
    {p q : ℕ} [Fact p.Prime] [hq : Fact q.Prime] (hpq : p ≠ q)
    {G : L → Type} [∀ l, AddCommGroup (G l)] [∀ l, Module (ZMod p) (G l)]
    [∀ l, Fintype (G l)] [∀ l, DecidableEq (G l)]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (R₁ R₂ : ∀ e : E, AffRelTensor G (inc e))
    (hM₁ : ∀ e, IsMalcev (R₁ e)) (hM₂ : ∀ e, IsMalcev (R₂ e))
    (hPrem : ∀ pr ∈ Prem, evalSubAffRel inc R₁ pr.1 pr.2 = evalSubAffRel inc R₂ pr.1 pr.2)
    (hNeq : evalSubAffRel inc R₁ Finset.univ ∅ ≠ evalSubAffRel inc R₂ Finset.univ ∅) :
    ¬ HyperTNEntailsK (ZMod q) inc Prem := by
  have : NeZero q := ⟨hq.out.ne_zero⟩
  intro hEnt
  have hq2 : 0 < q - 1 := Nat.sub_pos_of_lt hq.out.one_lt
  have hP : ∀ pr ∈ Prem,
      evalSubTNK (K := ZMod q) inc (liftAffTensor q inc R₁) pr.1 pr.2 =
      evalSubTNK (K := ZMod q) inc (liftAffTensor q inc R₂) pr.1 pr.2 := by
    intro pr hpr
    funext x
    rw [evalSubTNK_liftAffTensor (p := p) hpq inc R₁ hM₁ pr.1 pr.2 x,
        evalSubTNK_liftAffTensor (p := p) hpq inc R₂ hM₂ pr.1 pr.2 x, hPrem pr hpr]
  have hFull := hEnt (LiftAffDom G q) (liftAffTensor q inc R₁) (liftAffTensor q inc R₂) hP
  let x₀ : LegAssign (LiftAffDom G q) ∅ := fun l => nomatch l.2
  have hFullAt := congrFun hFull x₀
  unfold evalFullTNK at hFullAt
  rw [evalSubTNK_liftAffTensor (p := p) hpq inc R₁ hM₁ Finset.univ ∅ x₀,
      evalSubTNK_liftAffTensor (p := p) hpq inc R₂ hM₂ Finset.univ ∅ x₀] at hFullAt
  let u₀ : LegAssign G ∅ := fun l => nomatch l.2
  have hslice_eq : ∀ j : Fin (q - 1), sliceAff j x₀ = u₀ := fun _ => funext (fun l => nomatch l.2)
  have hiff : (u₀ ∈ evalSubAffRel inc R₁ Finset.univ ∅) ↔
      (u₀ ∈ evalSubAffRel inc R₂ Finset.univ ∅) := by
    constructor
    · intro h1
      have hl : (∀ j : Fin (q - 1), sliceAff j x₀ ∈ evalSubAffRel inc R₁ Finset.univ ∅) :=
        fun j => by rw [hslice_eq j]; exact h1
      rw [ite_eq_left_iff.mpr (fun h => absurd hl h)] at hFullAt
      by_contra h2
      have hr : ¬ (∀ j : Fin (q - 1), sliceAff j x₀ ∈ evalSubAffRel inc R₂ Finset.univ ∅) :=
        fun h => h2 (by simpa [hslice_eq ⟨0, hq2⟩] using h ⟨0, hq2⟩)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hr)] at hFullAt
      exact one_ne_zero hFullAt
    · intro h2
      have hr : (∀ j : Fin (q - 1), sliceAff j x₀ ∈ evalSubAffRel inc R₂ Finset.univ ∅) :=
        fun j => by rw [hslice_eq j]; exact h2
      rw [ite_eq_left_iff.mpr (fun h => absurd hr h)] at hFullAt
      by_contra h1
      have hl : ¬ (∀ j : Fin (q - 1), sliceAff j x₀ ∈ evalSubAffRel inc R₁ Finset.univ ∅) :=
        fun h => h1 (by simpa [hslice_eq ⟨0, hq2⟩] using h ⟨0, hq2⟩)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hl)] at hFullAt
      exact zero_ne_one hFullAt
  apply hNeq
  ext u
  have hu : u = u₀ := funext (fun l => nomatch l.2)
  rw [hu]
  exact hiff

/-- **HEADLINE THEOREM 1C (`no_affRel_twin_of_prime_field_entails`):**
Contrapositive obstruction for Goal 2A Option A: if `HyperTNEntailsK (ZMod q) inc Prem` holds over
EVEN ONE prime field `𝔽_q` (`q ≠ p`), then NO `AffRel_{𝔽_p}` twin can separate `(inc, Prem)`! -/
theorem no_affRel_twin_of_prime_field_entails {E L : Type} [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (hEnt : HyperTNEntailsK (ZMod q) inc Prem)
    {G : L → Type} [∀ l, AddCommGroup (G l)] [∀ l, Module (ZMod p) (G l)]
    [∀ l, Fintype (G l)] [∀ l, DecidableEq (G l)]
    (R₁ R₂ : ∀ e : E, AffRelTensor G (inc e))
    (hM₁ : ∀ e, IsMalcev (R₁ e)) (hM₂ : ∀ e, IsMalcev (R₂ e))
    (hPrem : ∀ pr ∈ Prem, evalSubAffRel inc R₁ pr.1 pr.2 = evalSubAffRel inc R₂ pr.1 pr.2) :
    evalSubAffRel inc R₁ Finset.univ ∅ = evalSubAffRel inc R₂ Finset.univ ∅ := by
  by_contra hNeq
  exact affRel_twin_lifts_to_prime_field hpq inc Prem R₁ R₂ hM₁ hM₂ hPrem hNeq hEnt

end AffRelLift

/-! ==========================================================================
## Part 2 — Diamond Rank-Free Overlap Rule & Core-Frame Span Nesting Closure
========================================================================== -/

section DiamondOverlapAndSpan

/-- Convenience helper: product over `S₁ ∪ S₂` (disjoint) of a subtype-indexed function equals the
product over `S₁` times the product over `S₂`. -/
lemma prod_subtype_union_disjoint {α : Type*} [DecidableEq α] {S₁ S₂ : Finset α}
    (hDisj : Disjoint S₁ S₂) (f : ↥(S₁ ∪ S₂) → ℝ) :
    (∏ i : ↥(S₁ ∪ S₂), f i) =
      (∏ i : S₁, f ⟨i.val, Finset.mem_union_left S₂ i.2⟩) *
      (∏ i : S₂, f ⟨i.val, Finset.mem_union_right S₁ i.2⟩) := by
  let e : ↥S₁ ⊕ ↥S₂ ≃ ↥(S₁ ∪ S₂) :=
    { toFun := fun s => match s with
        | Sum.inl i => ⟨i.val, Finset.mem_union_left S₂ i.2⟩
        | Sum.inr i => ⟨i.val, Finset.mem_union_right S₁ i.2⟩
      invFun := fun i =>
        if h1 : i.val ∈ S₁ then Sum.inl ⟨i.val, h1⟩
        else Sum.inr ⟨i.val, (Finset.mem_union.mp i.2).resolve_left h1⟩
      left_inv := fun s => by
        cases s with
        | inl i => simp [i.2]
        | inr i =>
          have h1 : i.val ∉ S₁ := Finset.disjoint_right.mp hDisj i.2
          simp [h1]
      right_inv := fun i => by
        by_cases h1 : i.val ∈ S₁ <;> simp [h1] }
  rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
  rfl

/-- Convenience evaluation of a `SplitBoxTwin` sink on a wire-level configuration where
wires in `S` carry core contractions `B i` and wires outside `S` carry fixed slots `bR`. -/
def evalSB {k : ℕ} {ℱ : Finset (Finset (Fin k))} (tw : SplitBoxTwin k ℱ)
    (W : (∀ i : Fin k, tw.I i ⊕ tw.A₂ ⊕ tw.A₁) → ℝ)
    (S : Finset (Fin k)) (B : ∀ i : Fin k, tw.I i → ℝ)
    (bR : ∀ i : (Finset.univ \ S : Finset (Fin k)), tw.I i ⊕ tw.A₂ ⊕ tw.A₁) : ℝ :=
  ∑ bS : (∀ i : S, tw.I i),
    (∏ i : S, B i.val (bS i)) *
      W (mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) S (fun i => Sum.inl (bS i)) bR)

/-- Helper: splitting a core-contraction sum on `S₁ ∪ S₂` (disjoint) into an outer sum over `S₂`
and an inner sum over `S₁`. -/
lemma evalSB_union_disjoint {k : ℕ} {ℱ : Finset (Finset (Fin k))} (tw : SplitBoxTwin k ℱ)
    (W : (∀ i : Fin k, tw.I i ⊕ tw.A₂ ⊕ tw.A₁) → ℝ)
    {S₁ S₂ : Finset (Fin k)} (hDisj : Disjoint S₁ S₂)
    (B : ∀ i : Fin k, tw.I i → ℝ)
    (bR : ∀ i : (Finset.univ \ (S₁ ∪ S₂) : Finset (Fin k)), tw.I i ⊕ tw.A₂ ⊕ tw.A₁) :
    evalSB tw W (S₁ ∪ S₂) B bR =
      ∑ b₂ : (∀ i : S₂, tw.I i),
        (∏ i : S₂, B i.val (b₂ i)) *
          evalSB tw W S₁ B (fun i =>
            if h2 : i.val ∈ S₂ then Sum.inl (b₂ ⟨i.val, h2⟩)
            else bR ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
              by intro h12; rcases Finset.mem_union.mp h12 with h1 | h2'
                 · exact (Finset.mem_sdiff.mp i.2).2 h1
                 · exact h2 h2'⟩⟩) := by
  unfold evalSB
  let eU : (∀ i : (S₁ ∪ S₂ : Finset (Fin k)), tw.I i) ≃
      (∀ i : S₁, tw.I i) × (∀ i : S₂, tw.I i) :=
    { toFun := fun f =>
        (fun i => f ⟨i.val, Finset.mem_union_left S₂ i.2⟩,
         fun i => f ⟨i.val, Finset.mem_union_right S₁ i.2⟩)
      invFun := fun p i =>
        if h1 : i.val ∈ S₁ then p.1 ⟨i.val, h1⟩
        else p.2 ⟨i.val, (Finset.mem_union.mp i.2).resolve_left h1⟩
      left_inv := fun f => by
        funext i; by_cases h1 : i.val ∈ S₁ <;> simp [h1]
      right_inv := fun p => by
        cases p with | mk p₁ p₂ =>
        ext i
        · simp [i.2]
        · have h1 : i.val ∉ S₁ := Finset.disjoint_right.mp hDisj i.2
          simp [h1] }
  rw [← Equiv.sum_comp eU.symm, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b₂ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b₁ _
  have hprod : (∏ i : (S₁ ∪ S₂ : Finset (Fin k)), B i.val (eU.symm (b₁, b₂) i)) =
      (∏ i : S₂, B i.val (b₂ i)) * (∏ i : S₁, B i.val (b₁ i)) := by
    rw [prod_subtype_union_disjoint hDisj, mul_comm]
    congr 1
    · apply Finset.prod_congr rfl; intro i _
      have h1 : i.val ∉ S₁ := Finset.disjoint_right.mp hDisj i.2
      simp [eU, h1]
    · apply Finset.prod_congr rfl; intro i _
      simp [eU, i.2]
  have harg : mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) (S₁ ∪ S₂)
        (fun i => Sum.inl (eU.symm (b₁, b₂) i)) bR =
      mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) S₁ (fun i => Sum.inl (b₁ i))
        (fun i => if h2 : i.val ∈ S₂ then Sum.inl (b₂ ⟨i.val, h2⟩)
          else bR ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
            by intro h12; rcases Finset.mem_union.mp h12 with h1 | h2'
               · exact (Finset.mem_sdiff.mp i.2).2 h1
               · exact h2 h2'⟩⟩) := by
    funext i
    unfold mergeSub
    by_cases h1 : i ∈ S₁
    · have h12 : i ∈ S₁ ∪ S₂ := Finset.mem_union_left S₂ h1
      simp [h1, h12, eU]
    · by_cases h2 : i ∈ S₂
      · have h12 : i ∈ S₁ ∪ S₂ := Finset.mem_union_right S₁ h2
        simp [h1, h2, h12, eU]
      · have h12 : i ∉ S₁ ∪ S₂ := fun h => (Finset.mem_union.mp h).elim h1 h2
        simp [h1, h2, h12]
  rw [hprod, harg, mul_assoc]

/-- Helper: transporting `evalSB` across a set equality `hEq : S₁ = S₂`. -/
lemma evalSB_congr_set {k : ℕ} {ℱ : Finset (Finset (Fin k))} (tw : SplitBoxTwin k ℱ)
    (W : (∀ i : Fin k, tw.I i ⊕ tw.A₂ ⊕ tw.A₁) → ℝ)
    {S₁ S₂ : Finset (Fin k)} (hEq : S₁ = S₂)
    (B : ∀ i : Fin k, tw.I i → ℝ)
    (bR₁ : ∀ i : (Finset.univ \ S₁ : Finset (Fin k)), tw.I i ⊕ tw.A₂ ⊕ tw.A₁)
    (bR₂ : ∀ i : (Finset.univ \ S₂ : Finset (Fin k)), tw.I i ⊕ tw.A₂ ⊕ tw.A₁)
    (hbR : ∀ (i : Fin k) (h1 : i ∈ Finset.univ \ S₁) (h2 : i ∈ Finset.univ \ S₂),
      bR₁ ⟨i, h1⟩ = bR₂ ⟨i, h2⟩) :
    evalSB tw W S₁ B bR₁ = evalSB tw W S₂ B bR₂ := by
  subst hEq
  have hb : bR₁ = bR₂ := funext (fun i => hbR i.val i.2 i.2)
  rw [hb]

/-- **HEADLINE THEOREM 2A (`splitBox_overlap_hX₁` — Rank-Free Overlap Rule for Model 1):**
If `A ∈ ℱ`, `C ∈ ℱ`, and `A ∩ C ∈ ℱ`, then EVERY `SplitBoxTwin k ℱ` automatically satisfies
`hX₁` on `A ∪ C`! Uses 3 rank-free moves (`∅ → A → A \ C → A ∪ C`), zero inverses, zero extra `K`-copies. -/
theorem splitBox_overlap_hX₁ {k : ℕ} {ℱ : Finset (Finset (Fin k))}
    (tw : SplitBoxTwin k ℱ) {A C : Finset (Fin k)}
    (hA : A ∈ ℱ) (hC : C ∈ ℱ) (hAC : A ∩ C ∈ ℱ)
    (a : tw.A₁)
    (bR : ∀ i : (Finset.univ \ (A ∪ C) : Finset (Fin k)), tw.I i ⊕ tw.A₂ ⊕ tw.A₁) :
    (∑ bS : (∀ i : (A ∪ C : Finset (Fin k)), tw.I i),
      (∏ i : (A ∪ C : Finset (Fin k)), tw.B₁Core i.val a (bS i)) *
        tw.W₁ (mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) (A ∪ C) (fun i => Sum.inl (bS i)) bR)) =
    tw.W₂ (mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) (A ∪ C) (fun _ => Sum.inr (Sum.inr a)) bR) := by
  have hU₁ : A ∪ C = A ∪ (C \ A) := by ext i; simp
  have hD₁ : Disjoint A (C \ A) := Finset.disjoint_sdiff
  have hU₂ : (A ∩ C) ∪ (C \ A) = C := by ext i; simp; tauto
  have hD₂ : Disjoint (A ∩ C) (C \ A) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  let bR' : ∀ i : (Finset.univ \ (A ∪ (C \ A)) : Finset (Fin k)), tw.I i ⊕ tw.A₂ ⊕ tw.A₁ :=
    fun i => bR ⟨i.val, by have hi := i.2; rwa [hU₁]⟩
  change evalSB tw tw.W₁ (A ∪ C) (fun i => tw.B₁Core i a) bR = _
  rw [evalSB_congr_set tw tw.W₁ hU₁ (fun i => tw.B₁Core i a) bR bR' (fun _ _ _ => rfl)]
  rw [evalSB_union_disjoint tw tw.W₁ hD₁ (fun i => tw.B₁Core i a) bR']
  have hStep1 : ∀ b₂ : (∀ i : (C \ A : Finset (Fin k)), tw.I i),
      evalSB tw tw.W₁ A (fun i => tw.B₁Core i a)
        (fun i => if h2 : i.val ∈ C \ A then Sum.inl (b₂ ⟨i.val, h2⟩)
          else bR' ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
            by intro h12; rcases Finset.mem_union.mp h12 with h1 | h2'
               · exact (Finset.mem_sdiff.mp i.2).2 h1
               · exact h2 h2'⟩⟩) =
      evalSB tw tw.W₁ (A ∩ C) (fun i => tw.B₁Core i a)
        (fun i =>
          if h2 : i.val ∈ C \ A then Sum.inl (b₂ ⟨i.val, h2⟩)
          else if h1 : i.val ∈ A then Sum.inr (Sum.inr a)
          else bR' ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
            by intro h12; rcases Finset.mem_union.mp h12 with h1' | h2'
               · exact h1 h1'
               · exact h2 h2'⟩⟩) := by
    intro b₂
    unfold evalSB
    rw [tw.hX₁ A hA a, tw.hX₁ (A ∩ C) hAC a]
    apply congrArg tw.W₂
    funext i; unfold mergeSub
    by_cases hA_i : i ∈ A
    · by_cases hC_i : i ∈ C
      · have hAC_i : i ∈ A ∩ C := Finset.mem_inter.mpr ⟨hA_i, hC_i⟩
        simp [hA_i, hAC_i]
      · have hAC_i : i ∉ A ∩ C := fun h => hC_i (Finset.mem_inter.mp h).2
        have hCA_i : i ∉ C \ A := fun h => hC_i (Finset.mem_sdiff.mp h).1
        simp [hA_i, hAC_i, hCA_i]
    · have hAC_i : i ∉ A ∩ C := fun h => hA_i (Finset.mem_inter.mp h).1
      by_cases hCA_i : i ∈ C \ A <;> simp [hA_i, hAC_i, hCA_i]
  simp_rw [hStep1]
  let bRC : ∀ i : (Finset.univ \ ((A ∩ C) ∪ (C \ A)) : Finset (Fin k)), tw.I i ⊕ tw.A₂ ⊕ tw.A₁ :=
    fun i =>
      if hiA : i.val ∈ A then Sum.inr (Sum.inr a)
      else bR' ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        by intro h12; rcases Finset.mem_union.mp h12 with h1 | h2
           · exact hiA h1
           · exact (Finset.mem_sdiff.mp i.2).2 (Finset.mem_union_right _ h2)⟩⟩
  have hRecomb : (∑ b₂ : (∀ i : (C \ A : Finset (Fin k)), tw.I i),
      (∏ i : (C \ A : Finset (Fin k)), tw.B₁Core i.val a (b₂ i)) *
        evalSB tw tw.W₁ (A ∩ C) (fun i => tw.B₁Core i a)
          (fun i =>
            if h2 : i.val ∈ C \ A then Sum.inl (b₂ ⟨i.val, h2⟩)
            else if h1 : i.val ∈ A then Sum.inr (Sum.inr a)
            else bR' ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
              by intro h12; rcases Finset.mem_union.mp h12 with h1' | h2'
                 · exact h1 h1'
                 · exact h2 h2'⟩⟩)) =
      evalSB tw tw.W₁ ((A ∩ C) ∪ (C \ A)) (fun i => tw.B₁Core i a) bRC := by
    rw [evalSB_union_disjoint tw tw.W₁ hD₂ (fun i => tw.B₁Core i a) bRC]
  rw [hRecomb]
  let bRC' : ∀ i : (Finset.univ \ C : Finset (Fin k)), tw.I i ⊕ tw.A₂ ⊕ tw.A₁ :=
    fun i => bRC ⟨i.val, by have hi := i.2; rwa [hU₂]⟩
  rw [evalSB_congr_set tw tw.W₁ hU₂ (fun i => tw.B₁Core i a) bRC bRC' (fun _ _ _ => rfl)]
  unfold evalSB
  rw [tw.hX₁ C hC a bRC']
  apply congrArg tw.W₂
  funext i; unfold mergeSub
  by_cases hC_i : i ∈ C
  · have hU_i : i ∈ A ∪ C := Finset.mem_union_right A hC_i
    simp [hC_i, hU_i]
  · by_cases hA_i : i ∈ A
    · have hU_i : i ∈ A ∪ C := Finset.mem_union_left C hA_i
      simp [hC_i, hU_i, bRC', bRC, hA_i]
    · have hU_i : i ∉ A ∪ C := fun h => (Finset.mem_union.mp h).elim hA_i hC_i
      simp [hC_i, hU_i, bRC', bRC, hA_i, bR']

/-- Involution swapping Model 1 ↔ Model 2 on any `SplitBoxTwin k ℱ`. -/
def swapModels {k : ℕ} {ℱ : Finset (Finset (Fin k))}
    (tw : SplitBoxTwin k ℱ) : SplitBoxTwin k ℱ where
  A₁ := tw.A₂
  A₂ := tw.A₁
  I := tw.I
  p₁ := tw.p₂
  p₂ := tw.p₁
  B₁Core := tw.B₂Core
  B₂Core := tw.B₁Core
  W₁ := fun x => tw.W₂ (fun i => match x i with
    | Sum.inl y => Sum.inl y
    | Sum.inr (Sum.inl a) => Sum.inr (Sum.inr a)
    | Sum.inr (Sum.inr b) => Sum.inr (Sum.inl b))
  W₂ := fun x => tw.W₁ (fun i => match x i with
    | Sum.inl y => Sum.inl y
    | Sum.inr (Sum.inl a) => Sum.inr (Sum.inr a)
    | Sum.inr (Sum.inr b) => Sum.inr (Sum.inl b))
  hK := fun b => (tw.hK b).symm
  hX₁ := fun S hS b bR => by
    let bR' : ∀ i : (Finset.univ \ S : Finset (Fin k)), tw.I i ⊕ tw.A₂ ⊕ tw.A₁ :=
      fun i => match bR i with
        | Sum.inl y => Sum.inl y
        | Sum.inr (Sum.inl a) => Sum.inr (Sum.inr a)
        | Sum.inr (Sum.inr b') => Sum.inr (Sum.inl b')
    have h := (tw.hX₂ S hS b bR').symm
    convert h using 1
    · apply Finset.sum_congr rfl; intro bS _
      congr 1; apply congrArg tw.W₂; funext i; unfold mergeSub
      by_cases hi : i ∈ S
      · simp [hi]
      · simp only [hi, ↓reduceDIte, bR']
        cases bR ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩ with
        | inl y => rfl
        | inr z => cases z <;> rfl
    · apply congrArg tw.W₁; funext i; unfold mergeSub
      by_cases hi : i ∈ S
      · simp [hi]
      · simp only [hi, ↓reduceDIte, bR']
        cases bR ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩ with
        | inl y => rfl
        | inr z => cases z <;> rfl
  hX₂ := fun S hS a bR => by
    let bR' : ∀ i : (Finset.univ \ S : Finset (Fin k)), tw.I i ⊕ tw.A₂ ⊕ tw.A₁ :=
      fun i => match bR i with
        | Sum.inl y => Sum.inl y
        | Sum.inr (Sum.inl a') => Sum.inr (Sum.inr a')
        | Sum.inr (Sum.inr b') => Sum.inr (Sum.inl b')
    have h := (tw.hX₁ S hS a bR').symm
    convert h using 1
    · apply congrArg tw.W₂; funext i; unfold mergeSub
      by_cases hi : i ∈ S
      · simp [hi]
      · simp only [hi, ↓reduceDIte, bR']
        cases bR ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩ with
        | inl y => rfl
        | inr z => cases z <;> rfl
    · apply Finset.sum_congr rfl; intro bS _
      congr 1; apply congrArg tw.W₁; funext i; unfold mergeSub
      by_cases hi : i ∈ S
      · simp [hi]
      · simp only [hi, ↓reduceDIte, bR']
        cases bR ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩ with
        | inl y => rfl
        | inr z => cases z <;> rfl
  hT := fun h => tw.hT h.symm

/-- **HEADLINE THEOREM 2B (`splitBox_overlap_hX₂` — Rank-Free Overlap Rule for Model 2):**
Immediate dual of `splitBox_overlap_hX₁` via `swapModels`. -/
theorem splitBox_overlap_hX₂ {k : ℕ} {ℱ : Finset (Finset (Fin k))}
    (tw : SplitBoxTwin k ℱ) {A C : Finset (Fin k)}
    (hA : A ∈ ℱ) (hC : C ∈ ℱ) (hAC : A ∩ C ∈ ℱ)
    (b : tw.A₂)
    (bR : ∀ i : (Finset.univ \ (A ∪ C) : Finset (Fin k)), tw.I i ⊕ tw.A₂ ⊕ tw.A₁) :
    tw.W₁ (mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) (A ∪ C) (fun _ => Sum.inr (Sum.inl b)) bR) =
    (∑ bS : (∀ i : (A ∪ C : Finset (Fin k)), tw.I i),
      (∏ i : (A ∪ C : Finset (Fin k)), tw.B₂Core i.val b (bS i)) *
        tw.W₂ (mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) (A ∪ C) (fun i => Sum.inl (bS i)) bR)) := by
  let bR' : ∀ i : (Finset.univ \ (A ∪ C) : Finset (Fin k)), tw.I i ⊕ tw.A₁ ⊕ tw.A₂ :=
    fun i => match bR i with
      | Sum.inl y => Sum.inl y
      | Sum.inr (Sum.inl b') => Sum.inr (Sum.inr b')
      | Sum.inr (Sum.inr a') => Sum.inr (Sum.inl a')
  have h := (splitBox_overlap_hX₁ (swapModels tw) hA hC hAC b bR').symm
  convert h using 1
  · dsimp [swapModels]
    apply congrArg tw.W₁; funext i; unfold mergeSub
    by_cases hi : i ∈ A ∪ C
    · simp [hi]
    · simp only [hi, ↓reduceDIte, bR']
      cases bR ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩ with
      | inl y => rfl
      | inr z => cases z <;> rfl
  · dsimp [swapModels]
    apply Finset.sum_congr rfl; intro bS _
    congr 1; apply congrArg tw.W₂; funext i; unfold mergeSub
    by_cases hi : i ∈ A ∪ C
    · simp [hi]
    · simp only [hi, ↓reduceDIte, bR']
      cases bR ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩ with
      | inl y => rfl
      | inr z => cases z <;> rfl

/-- Symmetric diamond family on `k = 11` with sizes `{3, 7, 10}`. -/
def F11_3710 : Finset (Finset (Fin 11)) :=
  Finset.univ.filter (fun S : Finset (Fin 11) => S.card = 3 ∨ S.card = 7 ∨ S.card = 10)

/-- **HEADLINE THEOREM 2C (`splitBox_k11_3710_implies_univ`):**
On the symmetric diamond `k = 11` `{3, 7, 10}`, every `SplitBoxTwin` automatically satisfies BOTH
`hX₁` and `hX₂` on the full 11-wire set `Finset.univ` (via two 7-sets overlapping in 3)! -/
theorem splitBox_k11_3710_implies_univ (tw : SplitBoxTwin 11 F11_3710) :
    (∀ (a : tw.A₁) (bR : ∀ i : (Finset.univ \ Finset.univ : Finset (Fin 11)), tw.I i ⊕ tw.A₂ ⊕ tw.A₁),
      (∑ bS : (∀ i : (Finset.univ : Finset (Fin 11)), tw.I i),
        (∏ i : (Finset.univ : Finset (Fin 11)), tw.B₁Core i.val a (bS i)) *
          tw.W₁ (mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) Finset.univ (fun i => Sum.inl (bS i)) bR)) =
      tw.W₂ (mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) Finset.univ (fun _ => Sum.inr (Sum.inr a)) bR)) ∧
    (∀ (b : tw.A₂) (bR : ∀ i : (Finset.univ \ Finset.univ : Finset (Fin 11)), tw.I i ⊕ tw.A₂ ⊕ tw.A₁),
      tw.W₁ (mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) Finset.univ (fun _ => Sum.inr (Sum.inl b)) bR) =
      (∑ bS : (∀ i : (Finset.univ : Finset (Fin 11)), tw.I i),
        (∏ i : (Finset.univ : Finset (Fin 11)), tw.B₂Core i.val b (bS i)) *
          tw.W₂ (mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) Finset.univ (fun i => Sum.inl (bS i)) bR))) := by
  let A : Finset (Fin 11) := Finset.univ.filter (fun i : Fin 11 => i.val < 7)
  let C : Finset (Fin 11) := Finset.univ.filter (fun i : Fin 11 => 4 ≤ i.val)
  have hU : A ∪ C = Finset.univ := by decide
  have hA : A ∈ F11_3710 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have hC : C ∈ F11_3710 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have hAC : A ∩ C ∈ F11_3710 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have hEmpty : ∀ i : ↥(Finset.univ \ (A ∪ C)), False := fun i =>
    (Finset.mem_sdiff.mp i.2).2 ((Finset.ext_iff.mp hU i.val).mpr (Finset.mem_univ i.val))
  constructor
  · intro a bR
    have h := splitBox_overlap_hX₁ tw hA hC hAC a (fun i => (hEmpty i).elim)
    change evalSB tw tw.W₁ Finset.univ (fun i => tw.B₁Core i a) bR = _
    rw [evalSB_congr_set tw tw.W₁ hU.symm (fun i => tw.B₁Core i a) bR
      (fun i => (hEmpty i).elim)
      (fun i hi _ => absurd hi (by simp))]
    exact h.trans (congrArg tw.W₂ (funext (fun i => by simp [mergeSub, hU])))
  · intro b bR
    have h := splitBox_overlap_hX₂ tw hA hC hAC b (fun i => (hEmpty i).elim)
    change _ = evalSB tw tw.W₂ Finset.univ (fun i => tw.B₂Core i b) bR
    rw [evalSB_congr_set tw tw.W₂ hU.symm (fun i => tw.B₂Core i b) bR
      (fun i => (hEmpty i).elim)
      (fun i hi _ => absurd hi (by simp))]
    exact (congrArg tw.W₁ (funext (fun i => by simp [mergeSub, hU]))).trans h

/-! #### Core-Frame Span Nesting Closure on `a89ae8c6`, `e9acca86`, and `99aacc86` -/

/-- Core-frame span inclusion on wire `w`: every model-2 core vector `B₂Core w b` lies in the
real linear span of model-1's core vectors `{ B₁Core w a | a : A₁ }`. -/
def CoreSpanLe₂₁ {k : ℕ} {ℱ : Finset (Finset (Fin k))}
    (tw : SplitBoxTwin k ℱ) (w : Fin k) : Prop :=
  ∀ b : tw.A₂, ∃ c : tw.A₁ → ℝ, ∀ y : tw.I w, tw.B₂Core w b y = ∑ a : tw.A₁, c a * tw.B₁Core w a y

/-- Symmetric span inclusion: every model-1 core vector on wire `w` lies in model-2's span. -/
def CoreSpanLe₁₂ {k : ℕ} {ℱ : Finset (Finset (Fin k))}
    (tw : SplitBoxTwin k ℱ) (w : Fin k) : Prop :=
  ∀ a : tw.A₁, ∃ c : tw.A₂ → ℝ, ∀ y : tw.I w, tw.B₁Core w a y = ∑ b : tw.A₂, c b * tw.B₂Core w b y

/-- Evaluation of sink `W` with a fixed model-2 anchor `b : tw.A₂` where wires in `U` carry
model-2 ghosts `u_b` and all other wires carry model-2 core vectors `B₂Core i b`. -/
def evalM2State {k : ℕ} {ℱ : Finset (Finset (Fin k))} (tw : SplitBoxTwin k ℱ)
    (W : (∀ i : Fin k, tw.I i ⊕ tw.A₂ ⊕ tw.A₁) → ℝ)
    (b : tw.A₂) (U : Finset (Fin k)) : ℝ :=
  ∑ y : (∀ i : (Finset.univ \ U : Finset (Fin k)), tw.I i),
    (∏ i : (Finset.univ \ U : Finset (Fin k)), tw.B₂Core i.val b (y i)) *
      W (fun i => if hU : i ∈ U then Sum.inr (Sum.inl b)
        else Sum.inl (y ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hU⟩⟩))

/-- Same state with ONE designated wire `w ∉ U` carrying a linear combination `c : tw.A₁ → ℝ` of
model-1 ghosts `v_a` instead of its core vector. -/
def evalM2StateV {k : ℕ} {ℱ : Finset (Finset (Fin k))} (tw : SplitBoxTwin k ℱ)
    (W : (∀ i : Fin k, tw.I i ⊕ tw.A₂ ⊕ tw.A₁) → ℝ)
    (b : tw.A₂) (U : Finset (Fin k)) (w : Fin k) (c : tw.A₁ → ℝ) : ℝ :=
  ∑ a : tw.A₁, c a *
    ∑ y : (∀ i : (Finset.univ \ (U ∪ {w}) : Finset (Fin k)), tw.I i),
      (∏ i : (Finset.univ \ (U ∪ {w}) : Finset (Fin k)), tw.B₂Core i.val b (y i)) *
        W (fun i =>
          if hw : i = w then Sum.inr (Sum.inr a)
          else if hU : i ∈ U then Sum.inr (Sum.inl b)
          else Sum.inl (y ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,
            by intro h; rcases Finset.mem_union.mp h with h1 | h2
               · exact hU h1
               · exact hw (Finset.mem_singleton.mp h2)⟩⟩))

/-- M2 move (`hX₂` forward/backward): if `S ∈ ℱ` and `Disjoint U S`, then
`evalM2State tw tw.W₁ b (U ∪ S) = evalM2State tw tw.W₂ b U`. -/
lemma evalM2State_step_M2 {k : ℕ} {ℱ : Finset (Finset (Fin k))} (tw : SplitBoxTwin k ℱ)
    (b : tw.A₂) {U S : Finset (Fin k)} (hS : S ∈ ℱ) (hDisj : Disjoint U S) :
    evalM2State tw tw.W₁ b (U ∪ S) = evalM2State tw tw.W₂ b U := by
  unfold evalM2State
  have hPart : Finset.univ \ U = S ∪ (Finset.univ \ (U ∪ S)) := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hU; by_cases hS_i : i ∈ S
      · exact Or.inl hS_i
      · exact Or.inr (fun h => h.elim hU hS_i)
    · rintro (hS_i | hUS)
      · exact Finset.disjoint_right.mp hDisj hS_i
      · exact fun hU => hUS (Or.inl hU)
  have hDisjR : Disjoint S (Finset.univ \ (U ∪ S)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right U h1)
  let eSplit : (∀ i : (Finset.univ \ U : Finset (Fin k)), tw.I i) ≃
      (∀ i : S, tw.I i) × (∀ i : (Finset.univ \ (U ∪ S) : Finset (Fin k)), tw.I i) :=
    { toFun := fun y =>
        (fun i => y ⟨i.val, by rw [hPart]; exact Finset.mem_union_left _ i.2⟩,
         fun i => y ⟨i.val, by rw [hPart]; exact Finset.mem_union_right _ i.2⟩)
      invFun := fun p i =>
        if hS_i : i.val ∈ S then p.1 ⟨i.val, hS_i⟩
        else p.2 ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun h => (Finset.mem_union.mp h).elim (Finset.mem_sdiff.mp i.2).2 hS_i⟩⟩
      left_inv := fun y => by funext i; by_cases h : i.val ∈ S <;> simp [h]
      right_inv := fun p => by
        cases p with | mk p₁ p₂ =>
        ext i
        · simp [i.2]
        · have h : i.val ∉ S := fun hS_i => (Finset.mem_sdiff.mp i.2).2 (Finset.mem_union_right U hS_i)
          simp [h] }
  rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro yR _
  let bR : ∀ i : (Finset.univ \ S : Finset (Fin k)), tw.I i ⊕ tw.A₂ ⊕ tw.A₁ :=
    fun i =>
      if hU : i.val ∈ U then Sum.inr (Sum.inl b)
      else Sum.inl (yR ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        fun h => (Finset.mem_union.mp h).elim hU (Finset.mem_sdiff.mp i.2).2⟩⟩)
  have hX := tw.hX₂ S hS b bR
  have hL : tw.W₁ (fun i => if h : i ∈ U ∪ S then Sum.inr (Sum.inl b)
        else Sum.inl (yR ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩)) =
      tw.W₁ (mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) S (fun _ => Sum.inr (Sum.inl b)) bR) := by
    apply congrArg tw.W₁; funext i; unfold mergeSub
    by_cases hS_i : i ∈ S
    · simp [hS_i]
    · by_cases hU_i : i ∈ U <;> simp [hS_i, hU_i, bR]
  rw [hL, hX, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro yS _
  have hprod : (∏ i : (Finset.univ \ U : Finset (Fin k)), tw.B₂Core i.val b (eSplit.symm (yS, yR) i)) =
      (∏ i : (Finset.univ \ (U ∪ S) : Finset (Fin k)), tw.B₂Core i.val b (yR i)) *
      (∏ i : S, tw.B₂Core i.val b (yS i)) := by
    let eCast : ↥(S ∪ (Finset.univ \ (U ∪ S))) ≃ ↥(Finset.univ \ U) :=
      { toFun := fun i => ⟨i.val, by rw [hPart]; exact i.2⟩
        invFun := fun i => ⟨i.val, by rw [← hPart]; exact i.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.prod_comp eCast, prod_subtype_union_disjoint hDisjR, mul_comm]
    congr 1
    · apply Finset.prod_congr rfl; intro i _
      have h : i.val ∉ S := fun hS_i => (Finset.mem_sdiff.mp i.2).2 (Finset.mem_union_right U hS_i)
      simp [eCast, eSplit, h]
    · apply Finset.prod_congr rfl; intro i _
      simp [eCast, eSplit, i.2]
  have harg : (fun i : Fin k => if hU : i ∈ U then Sum.inr (Sum.inl b)
        else Sum.inl (eSplit.symm (yS, yR) ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hU⟩⟩)) =
      mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) S (fun i => Sum.inl (yS i)) bR := by
    funext i; unfold mergeSub
    by_cases hS_i : i ∈ S
    · have hU_i : i ∉ U := Finset.disjoint_right.mp hDisj hS_i
      simp [hS_i, hU_i, eSplit]
    · by_cases hU_i : i ∈ U
      · simp [hS_i, hU_i, bR]
      · simp [hS_i, hU_i, bR, eSplit]
  rw [hprod, harg, mul_assoc]

/-- M2 move (`hX₂`) with a frozen model-1 ghost combination `c` on wire `w ∉ U ∪ S`:
`evalM2StateV tw tw.W₁ b (U ∪ S) w c = evalM2StateV tw tw.W₂ b U w c`. -/
lemma evalM2StateV_step_M2 {k : ℕ} {ℱ : Finset (Finset (Fin k))} (tw : SplitBoxTwin k ℱ)
    (b : tw.A₂) {U S : Finset (Fin k)} {w : Fin k} (c : tw.A₁ → ℝ)
    (hS : S ∈ ℱ) (hDisj : Disjoint U S) (hwS : w ∉ S) :
    evalM2StateV tw tw.W₁ b (U ∪ S) w c = evalM2StateV tw tw.W₂ b U w c := by
  unfold evalM2StateV
  apply Finset.sum_congr rfl; intro a _
  congr 1
  have hUS : (U ∪ S) ∪ {w} = (U ∪ {w}) ∪ S := by ext i; simp
  have hPart : Finset.univ \ (U ∪ {w}) = S ∪ (Finset.univ \ ((U ∪ S) ∪ {w})) := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton]
    by_cases hS_i : i ∈ S
    · have hU_i : i ∉ U := Finset.disjoint_right.mp hDisj hS_i
      have hw_i : i ≠ w := fun h => hwS (h ▸ hS_i)
      simp [hS_i, hU_i, hw_i]
    · simp [hS_i]
  have hDisjR : Disjoint S (Finset.univ \ ((U ∪ S) ∪ {w})) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_left _ (Finset.mem_union_right _ h1))
  let eSplit : (∀ i : (Finset.univ \ (U ∪ {w}) : Finset (Fin k)), tw.I i) ≃
      (∀ i : S, tw.I i) × (∀ i : (Finset.univ \ ((U ∪ S) ∪ {w}) : Finset (Fin k)), tw.I i) :=
    { toFun := fun y =>
        (fun i => y ⟨i.val, by rw [hPart]; exact Finset.mem_union_left _ i.2⟩,
         fun i => y ⟨i.val, by rw [hPart]; exact Finset.mem_union_right _ i.2⟩)
      invFun := fun p i =>
        if hS_i : i.val ∈ S then p.1 ⟨i.val, hS_i⟩
        else p.2 ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun h => by
            have h1 := (Finset.mem_sdiff.mp i.2).2
            rw [hUS] at h
            exact (Finset.mem_union.mp h).elim h1 hS_i⟩⟩
      left_inv := fun y => by funext i; by_cases h : i.val ∈ S <;> simp [h]
      right_inv := fun p => by
        cases p with | mk p₁ p₂ =>
        ext i
        · simp [i.2]
        · have h : i.val ∉ S := fun hS_i =>
            (Finset.mem_sdiff.mp i.2).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hS_i))
          simp [h] }
  rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro yR _
  let bR : ∀ i : (Finset.univ \ S : Finset (Fin k)), tw.I i ⊕ tw.A₂ ⊕ tw.A₁ :=
    fun i =>
      if hw_i : i.val = w then Sum.inr (Sum.inr a)
      else if hU : i.val ∈ U then Sum.inr (Sum.inl b)
      else Sum.inl (yR ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        fun h => by
          rw [hUS] at h
          rcases Finset.mem_union.mp h with hUw | hS_i
          · rcases Finset.mem_union.mp hUw with hU' | hw'
            · exact hU hU'
            · exact hw_i (Finset.mem_singleton.mp hw')
          · exact (Finset.mem_sdiff.mp i.2).2 hS_i⟩⟩)
  have hX := tw.hX₂ S hS b bR
  have hL : tw.W₁ (fun i =>
        if hw_i : i = w then Sum.inr (Sum.inr a)
        else if hU : i ∈ U ∪ S then Sum.inr (Sum.inl b)
        else Sum.inl (yR ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,
          by intro h; rcases Finset.mem_union.mp h with h1 | h2
             · exact hU h1
             · exact hw_i (Finset.mem_singleton.mp h2)⟩⟩)) =
      tw.W₁ (mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) S (fun _ => Sum.inr (Sum.inl b)) bR) := by
    apply congrArg tw.W₁; funext i; unfold mergeSub
    by_cases hS_i : i ∈ S
    · have hw_i : i ≠ w := fun h => hwS (h ▸ hS_i)
      have hUS_i : i ∈ U ∪ S := Finset.mem_union_right U hS_i
      simp [hS_i, hUS_i, hw_i]
    · by_cases hw_i : i = w
      · subst hw_i; simp [hS_i, bR]
      · by_cases hU_i : i ∈ U <;> simp [hS_i, hw_i, hU_i, bR]
  rw [hL, hX, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro yS _
  have hprod : (∏ i : (Finset.univ \ (U ∪ {w}) : Finset (Fin k)), tw.B₂Core i.val b (eSplit.symm (yS, yR) i)) =
      (∏ i : (Finset.univ \ ((U ∪ S) ∪ {w}) : Finset (Fin k)), tw.B₂Core i.val b (yR i)) *
      (∏ i : S, tw.B₂Core i.val b (yS i)) := by
    let eCast : ↥(S ∪ (Finset.univ \ ((U ∪ S) ∪ {w}))) ≃ ↥(Finset.univ \ (U ∪ {w})) :=
      { toFun := fun i => ⟨i.val, by rw [hPart]; exact i.2⟩
        invFun := fun i => ⟨i.val, by rw [← hPart]; exact i.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.prod_comp eCast, prod_subtype_union_disjoint hDisjR, mul_comm]
    congr 1
    · apply Finset.prod_congr rfl; intro i _
      have h : i.val ∉ S := fun hS_i =>
        (Finset.mem_sdiff.mp i.2).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hS_i))
      simp [eCast, eSplit, h]
    · apply Finset.prod_congr rfl; intro i _
      simp [eCast, eSplit, i.2]
  have harg : (fun i : Fin k =>
        if hw_i : i = w then Sum.inr (Sum.inr a)
        else if hU : i ∈ U then Sum.inr (Sum.inl b)
        else Sum.inl (eSplit.symm (yS, yR) ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,
          by intro h; rcases Finset.mem_union.mp h with h1 | h2
             · exact hU h1
             · exact hw_i (Finset.mem_singleton.mp h2)⟩⟩)) =
      mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) S (fun i => Sum.inl (yS i)) bR := by
    funext i; unfold mergeSub
    by_cases hS_i : i ∈ S
    · have hw_i : i ≠ w := fun h => hwS (h ▸ hS_i)
      have hU_i : i ∉ U := Finset.disjoint_right.mp hDisj hS_i
      simp [hS_i, hw_i, hU_i, eSplit]
    · by_cases hw_i : i = w
      · subst hw_i; simp [hS_i, bR]
      · by_cases hU_i : i ∈ U
        · simp [hS_i, hw_i, hU_i, bR]
        · simp [hS_i, hw_i, hU_i, bR, eSplit]
  rw [hprod, harg, mul_assoc]

/-- Singleton M1 linear-combination move: if `{w} ∈ ℱ`, `w ∉ U`, and
`∀ y, tw.B₂Core w b y = ∑ a, c a * tw.B₁Core w a y`, then
`evalM2State tw tw.W₁ b U = evalM2StateV tw tw.W₂ b U w c`! -/
lemma evalM2State_step_M1_singleton {k : ℕ} {ℱ : Finset (Finset (Fin k))} (tw : SplitBoxTwin k ℱ)
    (b : tw.A₂) (U : Finset (Fin k)) (w : Fin k) (c : tw.A₁ → ℝ)
    (hSingle : {w} ∈ ℱ) (hwU : w ∉ U)
    (hspan : ∀ y : tw.I w, tw.B₂Core w b y = ∑ a : tw.A₁, c a * tw.B₁Core w a y) :
    evalM2State tw tw.W₁ b U = evalM2StateV tw tw.W₂ b U w c := by
  unfold evalM2State evalM2StateV
  have hPart : Finset.univ \ U = {w} ∪ (Finset.univ \ (U ∪ {w})) := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton]
    by_cases hi : i = w
    · subst hi; simp [hwU]
    · simp [hi]
  have hDisjW : Disjoint ({w} : Finset (Fin k)) (Finset.univ \ (U ∪ {w})) := by
    rw [Finset.disjoint_singleton_left]; simp
  let eSplit : (∀ i : (Finset.univ \ U : Finset (Fin k)), tw.I i) ≃
      tw.I w × (∀ i : (Finset.univ \ (U ∪ {w}) : Finset (Fin k)), tw.I i) :=
    { toFun := fun y =>
        (y ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwU⟩⟩,
         fun i => y ⟨i.val, by rw [hPart]; exact Finset.mem_union_right _ i.2⟩)
      invFun := fun p i =>
        if h : i.val = w then h ▸ p.1
        else p.2 ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun hm => (Finset.mem_union.mp hm).elim (Finset.mem_sdiff.mp i.2).2 (by simpa using h)⟩⟩
      left_inv := fun y => by
        funext i; by_cases h : i.val = w
        · cases i with | mk iv hi => dsimp at h; subst h; simp
        · simp [h]
      right_inv := fun p => by
        cases p with | mk yw yR =>
        ext
        · simp
        · rename_i i
          have h : i.val ≠ w := fun heq =>
            (Finset.mem_sdiff.mp i.2).2 (Finset.mem_union_right _ (Finset.mem_singleton.mpr heq))
          simp [h] }
  rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type, Finset.sum_comm]
  rw [show (∑ a : tw.A₁, c a *
        ∑ yR : (∀ i : (Finset.univ \ (U ∪ {w}) : Finset (Fin k)), tw.I i),
          (∏ i : (Finset.univ \ (U ∪ {w}) : Finset (Fin k)), tw.B₂Core i.val b (yR i)) *
            tw.W₂ (fun i =>
              if hw_i : i = w then Sum.inr (Sum.inr a)
              else if hU : i ∈ U then Sum.inr (Sum.inl b)
              else Sum.inl (yR ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,
                by intro h; rcases Finset.mem_union.mp h with h1 | h2
                   · exact hU h1
                   · exact hw_i (Finset.mem_singleton.mp h2)⟩⟩))) =
      ∑ yR : (∀ i : (Finset.univ \ (U ∪ {w}) : Finset (Fin k)), tw.I i),
        (∏ i : (Finset.univ \ (U ∪ {w}) : Finset (Fin k)), tw.B₂Core i.val b (yR i)) *
          ∑ a : tw.A₁, c a *
            tw.W₂ (fun i =>
              if hw_i : i = w then Sum.inr (Sum.inr a)
              else if hU : i ∈ U then Sum.inr (Sum.inl b)
              else Sum.inl (yR ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,
                by intro h; rcases Finset.mem_union.mp h with h1 | h2
                   · exact hU h1
                   · exact hw_i (Finset.mem_singleton.mp h2)⟩⟩)) by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro yR _
    apply Finset.sum_congr rfl; intro a _; ring]
  apply Finset.sum_congr rfl; intro yR _
  let bR : ∀ i : (Finset.univ \ ({w} : Finset (Fin k)) : Finset (Fin k)), tw.I i ⊕ tw.A₂ ⊕ tw.A₁ :=
    fun i =>
      if hU : i.val ∈ U then Sum.inr (Sum.inl b)
      else Sum.inl (yR ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        fun h => (Finset.mem_union.mp h).elim hU (Finset.mem_sdiff.mp i.2).2⟩⟩)
  have h1 : ∀ a : tw.A₁,
      tw.W₂ (fun i =>
        if hw_i : i = w then Sum.inr (Sum.inr a)
        else if hU : i ∈ U then Sum.inr (Sum.inl b)
        else Sum.inl (yR ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,
          by intro h; rcases Finset.mem_union.mp h with h1 | h2
             · exact hU h1
             · exact hw_i (Finset.mem_singleton.mp h2)⟩⟩)) =
      ∑ yw : tw.I w, tw.B₁Core w a yw *
        tw.W₁ (fun i => if hU : i ∈ U then Sum.inr (Sum.inl b)
          else Sum.inl (eSplit.symm (yw, yR) ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hU⟩⟩)) := by
    intro a
    have hX := (tw.hX₁ {w} hSingle a bR).symm
    have hR : tw.W₂ (fun i =>
          if hw_i : i = w then Sum.inr (Sum.inr a)
          else if hU : i ∈ U then Sum.inr (Sum.inl b)
          else Sum.inl (yR ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,
            by intro h; rcases Finset.mem_union.mp h with h1 | h2
               · exact hU h1
               · exact hw_i (Finset.mem_singleton.mp h2)⟩⟩)) =
        tw.W₂ (mergeSub (I := fun i => tw.I i ⊕ tw.A₂ ⊕ tw.A₁) {w} (fun _ => Sum.inr (Sum.inr a)) bR) := by
      apply congrArg tw.W₂; funext i; unfold mergeSub
      by_cases hi : i = w
      · simp [hi]
      · by_cases hU : i ∈ U <;> simp [hi, hU, bR]
    rw [hR, hX]
    let eW : (∀ i : ({w} : Finset (Fin k)), tw.I i) ≃ tw.I w :=
      { toFun := fun f => f ⟨w, Finset.mem_singleton_self w⟩
        invFun := fun y i => Eq.rec (motive := fun x _ => tw.I x) y (Finset.mem_singleton.mp i.2).symm
        left_inv := fun f => by
          funext i; cases i with | mk iv hi =>
          have h := Finset.mem_singleton.mp hi; subst h; rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp eW.symm]
    apply Finset.sum_congr rfl; intro yw _
    congr 1
    · have hsw : (∏ i : ({w} : Finset (Fin k)), tw.B₁Core i.val a (eW.symm yw i)) =
          tw.B₁Core w a yw := by
        let e1 : Unit ≃ ↥({w} : Finset (Fin k)) :=
          { toFun := fun _ => ⟨w, Finset.mem_singleton_self w⟩
            invFun := fun _ => ()
            left_inv := fun _ => rfl
            right_inv := fun i => Subtype.ext (Finset.mem_singleton.mp i.2).symm }
        rw [← Equiv.prod_comp e1]
        simp [e1, eW]
      exact hsw
    · apply congrArg tw.W₁; funext i; unfold mergeSub
      by_cases hi : i = w
      · subst hi; simp [hwU, eSplit, eW]
      · by_cases hU : i ∈ U <;> simp [hi, hU, bR, eSplit]
  simp_rw [h1, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro yw _
  have hprod : (∏ i : (Finset.univ \ U : Finset (Fin k)), tw.B₂Core i.val b (eSplit.symm (yw, yR) i)) =
      (∏ i : (Finset.univ \ (U ∪ {w}) : Finset (Fin k)), tw.B₂Core i.val b (yR i)) *
      tw.B₂Core w b yw := by
    let eCast : ↥(({w} : Finset (Fin k)) ∪ (Finset.univ \ (U ∪ {w}))) ≃ ↥(Finset.univ \ U) :=
      { toFun := fun i => ⟨i.val, by rw [hPart]; exact i.2⟩
        invFun := fun i => ⟨i.val, by rw [← hPart]; exact i.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.prod_comp eCast, prod_subtype_union_disjoint hDisjW, mul_comm]
    congr 1
    · apply Finset.prod_congr rfl; intro i _
      have h : i.val ≠ w := fun heq =>
        (Finset.mem_sdiff.mp i.2).2 (Finset.mem_union_right _ (Finset.mem_singleton.mpr heq))
      simp only [eCast, eSplit, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, h, ↓reduceDIte]
    · let e1 : Unit ≃ ↥({w} : Finset (Fin k)) :=
        { toFun := fun _ => ⟨w, Finset.mem_singleton_self w⟩
          invFun := fun _ => ()
          left_inv := fun _ => rfl
          right_inv := fun i => Subtype.ext (Finset.mem_singleton.mp i.2).symm }
      rw [← Equiv.prod_comp e1]
      simp only [Finset.univ_unique, Finset.prod_singleton, e1, eCast, eSplit,
        Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, ↓reduceDIte]
  rw [hprod, hspan yw, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a _; ring

/-- Helper: summing `evalM2State tw W b ∅` weighted by `tw.p₂ b` reproduces `W(K)`! -/
lemma sum_p2_evalM2State_empty {k : ℕ} {ℱ : Finset (Finset (Fin k))} (tw : SplitBoxTwin k ℱ)
    (W : (∀ i : Fin k, tw.I i ⊕ tw.A₂ ⊕ tw.A₁) → ℝ) :
    (∑ b : tw.A₂, tw.p₂ b * evalM2State tw W b ∅) =
      ∑ y : (∀ i : Fin k, tw.I i),
        (∑ b : tw.A₂, tw.p₂ b * ∏ i : Fin k, tw.B₂Core i b (y i)) *
          W (fun i => Sum.inl (y i)) := by
  unfold evalM2State
  let e0 : (∀ i : (Finset.univ \ (∅ : Finset (Fin k)) : Finset (Fin k)), tw.I i) ≃ (∀ i : Fin k, tw.I i) :=
    { toFun := fun f i => f ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, Finset.notMem_empty i⟩⟩
      invFun := fun f i => f i.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : ∀ b : tw.A₂,
      (∑ y : (∀ i : (Finset.univ \ (∅ : Finset (Fin k)) : Finset (Fin k)), tw.I i),
        (∏ i : (Finset.univ \ (∅ : Finset (Fin k)) : Finset (Fin k)), tw.B₂Core i.val b (y i)) *
          W (fun i => if hU : i ∈ (∅ : Finset (Fin k)) then Sum.inr (Sum.inl b)
            else Sum.inl (y ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hU⟩⟩))) =
      ∑ y : (∀ i : Fin k, tw.I i),
        (∏ i : Fin k, tw.B₂Core i b (y i)) * W (fun i => Sum.inl (y i)) := by
    intro b
    rw [← Equiv.sum_comp e0.symm]
    apply Finset.sum_congr rfl; intro y _
    congr 1
    exact Finset.prod_bij (fun i _ => i.val)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext h)
      (fun i _ => ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, Finset.notMem_empty i⟩⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro b _; ring

/-- **HEADLINE THEOREM 2D (`splitBox_transfer7_of_span` — General 7-Step Singleton-Only Closure):**
If `{w} ∈ ℱ` and `S₁, S₂, S₃, S₄, S₅ ∈ ℱ` satisfy the 7-step transition template
`w ∉ S₁`, `S₂ ⊆ S₁`, `S₃ ⊆ S₁ \ S₂`, `Disjoint S₄ (S₁ \ (S₂ ∪ S₃))`, `S₅ = (S₁ \ (S₂ ∪ S₃)) ∪ S₄`,
then NO `SplitBoxTwin k ℱ` can satisfy `CoreSpanLe₂₁ tw w`! -/
theorem splitBox_transfer7_of_span {k : ℕ} {ℱ : Finset (Finset (Fin k))}
    (tw : SplitBoxTwin k ℱ) (w : Fin k)
    (S₁ S₂ S₃ S₄ S₅ : Finset (Fin k))
    (hw : {w} ∈ ℱ) (h1 : S₁ ∈ ℱ) (h2 : S₂ ∈ ℱ) (h3 : S₃ ∈ ℱ) (h4 : S₄ ∈ ℱ) (h5 : S₅ ∈ ℱ)
    (hw1 : w ∉ S₁) (h21 : S₂ ⊆ S₁) (h31 : S₃ ⊆ S₁ \ S₂)
    (hD4 : Disjoint S₄ (S₁ \ (S₂ ∪ S₃))) (h5eq : S₅ = (S₁ \ (S₂ ∪ S₃)) ∪ S₄)
    (hspan : CoreSpanLe₂₁ tw w) : False := by
  have hPerB : ∀ b : tw.A₂, evalM2State tw tw.W₁ b ∅ = evalM2State tw tw.W₂ b ∅ := by
    intro b
    rcases hspan b with ⟨c, hc⟩
    set R₁ := S₁ \ S₂
    set R₂ := S₁ \ (S₂ ∪ S₃)
    have hU1 : ∅ ∪ S₁ = S₁ := Finset.empty_union S₁
    have hU2 : R₁ ∪ S₂ = S₁ := Finset.sdiff_union_of_subset h21
    have hD2 : Disjoint R₁ S₂ := Finset.sdiff_disjoint
    have hwR1 : w ∉ R₁ := fun h => hw1 (Finset.mem_sdiff.mp h).1
    have hw2 : w ∉ S₂ := fun h => hw1 (h21 h)
    have hU3 : R₂ ∪ S₃ = R₁ := by
      ext i; simp only [R₂, R₁, Finset.mem_union, Finset.mem_sdiff]
      by_cases h3i : i ∈ S₃
      · rcases Finset.mem_sdiff.mp (h31 h3i) with ⟨h1i, h2i⟩
        simp [h3i, h1i, h2i]
      · simp [h3i]
    have hD3 : Disjoint R₂ S₃ := by
      rw [Finset.disjoint_left]; intro i hi h3i
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h3i)
    have hU5 : ∅ ∪ S₅ = R₂ ∪ S₄ := by rw [Finset.empty_union, h5eq]
    calc evalM2State tw tw.W₁ b ∅
        = evalM2StateV tw tw.W₂ b ∅ w c :=
          evalM2State_step_M1_singleton tw b ∅ w c hw (Finset.notMem_empty w) hc
      _ = evalM2StateV tw tw.W₁ b (∅ ∪ S₁) w c :=
          (evalM2StateV_step_M2 tw b c h1 (Finset.disjoint_empty_left S₁) hw1).symm
      _ = evalM2StateV tw tw.W₁ b (R₁ ∪ S₂) w c := by rw [hU1, hU2]
      _ = evalM2StateV tw tw.W₂ b R₁ w c :=
          evalM2StateV_step_M2 tw b c h2 hD2 hw2
      _ = evalM2State tw tw.W₁ b R₁ :=
          (evalM2State_step_M1_singleton tw b R₁ w c hw hwR1 hc).symm
      _ = evalM2State tw tw.W₁ b (R₂ ∪ S₃) := by rw [hU3]
      _ = evalM2State tw tw.W₂ b R₂ :=
          evalM2State_step_M2 tw b h3 hD3
      _ = evalM2State tw tw.W₁ b (R₂ ∪ S₄) :=
          (evalM2State_step_M2 tw b h4 hD4.symm).symm
      _ = evalM2State tw tw.W₁ b (∅ ∪ S₅) := by rw [hU5]
      _ = evalM2State tw tw.W₂ b ∅ :=
          evalM2State_step_M2 tw b h5 (Finset.disjoint_empty_left S₅)
  have hEq : (∑ b : tw.A₂, tw.p₂ b * evalM2State tw tw.W₁ b ∅) =
      (∑ b : tw.A₂, tw.p₂ b * evalM2State tw tw.W₂ b ∅) :=
    Finset.sum_congr rfl (fun b _ => by rw [hPerB b])
  rw [sum_p2_evalM2State_empty, sum_p2_evalM2State_empty] at hEq
  apply tw.hT
  convert hEq using 1
  apply Finset.sum_congr rfl; intro y _
  rw [tw.hK y]

/-- Decode a 32-bit `k = 5` hypergraph bitmask into a `Finset (Finset (Fin 5))`. -/
def decodeK5Mask (mask : ℕ) : Finset (Finset (Fin 5)) :=
  Finset.univ.filter (fun S : Finset (Fin 5) =>
    Nat.testBit mask (∑ i ∈ S, 2 ^ i.val))

def F5_a89ae8c6 : Finset (Finset (Fin 5)) := decodeK5Mask 0xa89ae8c6
def F5_e9acca86 : Finset (Finset (Fin 5)) := decodeK5Mask 0xe9acca86
def F5_99aacc86 : Finset (Finset (Fin 5)) := decodeK5Mask 0x99aacc86

/-- **HEADLINE THEOREM 2E (`a89ae8c6_no_nested_wire1`):**
On the residual `k = 5` maximal class `a89ae8c6`, NO `SplitBoxTwin` can have nested core-frame
spans on wire `1` (`L_{2,1} ⊆ L_{1,1}` OR `L_{1,1} ⊆ L_{2,1}`). -/
theorem a89ae8c6_no_nested_wire1 (tw : SplitBoxTwin 5 F5_a89ae8c6) :
    ¬ CoreSpanLe₂₁ tw 1 ∧ ¬ CoreSpanLe₁₂ tw 1 := by
  have h1 : ∀ tw' : SplitBoxTwin 5 F5_a89ae8c6, ¬ CoreSpanLe₂₁ tw' 1 := fun tw' hspan =>
    splitBox_transfer7_of_span tw' 1
      {0, 2, 3, 4} {0} {2, 4} {1, 2} {1, 2, 3}
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) hspan
  exact ⟨h1 tw, fun h12 => h1 (swapModels tw) h12⟩

/-- **HEADLINE THEOREM 2F (`e9acca86_no_nested_wire0_or_1`):**
On the residual `k = 5` maximal class `e9acca86`, NO `SplitBoxTwin` can have nested core-frame
spans on wire `0` OR wire `1` (both wires must have incomparable core-frame spans!). -/
theorem e9acca86_no_nested_wire0_or_1 (tw : SplitBoxTwin 5 F5_e9acca86) :
    (¬ CoreSpanLe₂₁ tw 0 ∧ ¬ CoreSpanLe₁₂ tw 0) ∧
    (¬ CoreSpanLe₂₁ tw 1 ∧ ¬ CoreSpanLe₁₂ tw 1) := by
  have h0 : ∀ tw' : SplitBoxTwin 5 F5_e9acca86, ¬ CoreSpanLe₂₁ tw' 0 := fun tw' hspan =>
    splitBox_transfer7_of_span tw' 0
      {1, 2, 3, 4} {1} {3, 4} {0, 1, 3} {0, 1, 2, 3}
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) hspan
  have h1 : ∀ tw' : SplitBoxTwin 5 F5_e9acca86, ¬ CoreSpanLe₂₁ tw' 1 := fun tw' hspan =>
    splitBox_transfer7_of_span tw' 1
      {0, 2, 3, 4} {0} {3, 4} {0, 1, 3} {0, 1, 2, 3}
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) hspan
  exact ⟨⟨h0 tw, fun h => h0 (swapModels tw) h⟩, ⟨h1 tw, fun h => h1 (swapModels tw) h⟩⟩

/-- **HEADLINE THEOREM 2G (`f99aacc86_no_both_nested_01`):**
On the residual `k = 5` maximal class `99aacc86`, an exact 9-step singleton-only transfer path
proves that NO `SplitBoxTwin` can have BOTH wires `0` and `1` nested in the same direction
(`CoreSpanLe₂₁ tw 0 ∧ CoreSpanLe₂₁ tw 1`, or `CoreSpanLe₁₂ tw 0 ∧ CoreSpanLe₁₂ tw 1`)! -/
theorem f99aacc86_no_both_nested_01 (tw : SplitBoxTwin 5 F5_99aacc86) :
    ¬ (CoreSpanLe₂₁ tw 0 ∧ CoreSpanLe₂₁ tw 1) ∧
    ¬ (CoreSpanLe₁₂ tw 0 ∧ CoreSpanLe₁₂ tw 1) := by
  have hBoth : ∀ tw' : SplitBoxTwin 5 F5_99aacc86,
      ¬ (CoreSpanLe₂₁ tw' 0 ∧ CoreSpanLe₂₁ tw' 1) := by
    intro tw' ⟨hspan0, hspan1⟩
    have hPerB : ∀ b : tw'.A₂, evalM2State tw' tw'.W₁ b ∅ = evalM2State tw' tw'.W₂ b ∅ := by
      intro b
      rcases hspan0 b with ⟨c0, hc0⟩
      rcases hspan1 b with ⟨c1, hc1⟩
      have h0m : ({0} : Finset (Fin 5)) ∈ F5_99aacc86 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
      have h1m : ({1} : Finset (Fin 5)) ∈ F5_99aacc86 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
      have h13 : ({1, 3} : Finset (Fin 5)) ∈ F5_99aacc86 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
      have h04 : ({0, 4} : Finset (Fin 5)) ∈ F5_99aacc86 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
      have h34 : ({3, 4} : Finset (Fin 5)) ∈ F5_99aacc86 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
      calc evalM2State tw' tw'.W₁ b ∅
          = evalM2StateV tw' tw'.W₂ b ∅ 0 c0 :=
            evalM2State_step_M1_singleton tw' b ∅ 0 c0 h0m (by decide) hc0
        _ = evalM2StateV tw' tw'.W₁ b (∅ ∪ {1, 3}) 0 c0 :=
            (evalM2StateV_step_M2 tw' b c0 h13 (by decide) (by decide)).symm
        _ = evalM2StateV tw' tw'.W₁ b ({3} ∪ {1}) 0 c0 := by
            rw [show (∅ ∪ ({1, 3} : Finset (Fin 5))) = {3} ∪ {1} by decide]
        _ = evalM2StateV tw' tw'.W₂ b {3} 0 c0 :=
            evalM2StateV_step_M2 tw' b c0 h1m (by decide) (by decide)
        _ = evalM2State tw' tw'.W₁ b {3} :=
            (evalM2State_step_M1_singleton tw' b {3} 0 c0 h0m (by decide) hc0).symm
        _ = evalM2StateV tw' tw'.W₂ b {3} 1 c1 :=
            evalM2State_step_M1_singleton tw' b {3} 1 c1 h1m (by decide) hc1
        _ = evalM2StateV tw' tw'.W₁ b ({3} ∪ {0, 4}) 1 c1 :=
            (evalM2StateV_step_M2 tw' b c1 h04 (by decide) (by decide)).symm
        _ = evalM2StateV tw' tw'.W₁ b ({3, 4} ∪ {0}) 1 c1 := by
            rw [show ({3} ∪ ({0, 4} : Finset (Fin 5))) = {3, 4} ∪ {0} by decide]
        _ = evalM2StateV tw' tw'.W₂ b {3, 4} 1 c1 :=
            evalM2StateV_step_M2 tw' b c1 h0m (by decide) (by decide)
        _ = evalM2State tw' tw'.W₁ b {3, 4} :=
            (evalM2State_step_M1_singleton tw' b {3, 4} 1 c1 h1m (by decide) hc1).symm
        _ = evalM2State tw' tw'.W₁ b (∅ ∪ {3, 4}) := by rw [Finset.empty_union]
        _ = evalM2State tw' tw'.W₂ b ∅ :=
            evalM2State_step_M2 tw' b h34 (by decide)
    have hEq : (∑ b : tw'.A₂, tw'.p₂ b * evalM2State tw' tw'.W₁ b ∅) =
        (∑ b : tw'.A₂, tw'.p₂ b * evalM2State tw' tw'.W₂ b ∅) :=
      Finset.sum_congr rfl (fun b _ => by rw [hPerB b])
    rw [sum_p2_evalM2State_empty, sum_p2_evalM2State_empty] at hEq
    apply tw'.hT
    convert hEq using 1
    apply Finset.sum_congr rfl; intro y _
    rw [tw'.hK y]
  exact ⟨hBoth tw, fun ⟨h0, h1⟩ => hBoth (swapModels tw) ⟨h0, h1⟩⟩

end DiamondOverlapAndSpan

/-! ==========================================================================
## Part 3 — Exact Connected-Component Characterization for Scalar Premises
========================================================================== -/

section ScalarPremiseDecidable

open Classical in
/-- Direct factor adjacency: two factors share at least one incident leg. -/
def FactorAdj {E L : Type} [DecidableEq L] (inc : E → Finset L) (e₁ e₂ : E) : Prop :=
  (inc e₁ ∩ inc e₂).Nonempty

/-- Reflexive-transitive closure of `FactorAdj` (factor connectivity in the full hypergraph). -/
def FactorConnRel {E L : Type} [DecidableEq L] (inc : E → Finset L) (e₁ e₂ : E) : Prop :=
  Relation.ReflTransGen (FactorAdj inc) e₁ e₂

lemma factorAdj_symm {E L : Type} [DecidableEq L] (inc : E → Finset L) {e₁ e₂ : E}
    (h : FactorAdj inc e₁ e₂) : FactorAdj inc e₂ e₁ := by
  simpa [FactorAdj, Finset.inter_comm] using h

lemma factorConnRel_symm {E L : Type} [DecidableEq L] (inc : E → Finset L) {e₁ e₂ : E}
    (h : FactorConnRel inc e₁ e₂) : FactorConnRel inc e₂ e₁ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head (factorAdj_symm inc hstep) ih

lemma factorConnRel_trans {E L : Type} [DecidableEq L] (inc : E → Finset L) {e₁ e₂ e₃ : E}
    (h₁ : FactorConnRel inc e₁ e₂) (h₂ : FactorConnRel inc e₂ e₃) :
    FactorConnRel inc e₁ e₃ :=
  Relation.ReflTransGen.trans h₁ h₂

open Classical in
/-- Connected component of factor `e` in the full hypergraph `(E, L, inc)`. -/
noncomputable def compOf {E L : Type} [Fintype E] [DecidableEq L]
    (inc : E → Finset L) (e : E) : Finset E :=
  Finset.univ.filter (fun e' => FactorConnRel inc e e')

open Classical in
/-- All distinct connected components of `(E, L, inc)`. -/
noncomputable def allComps {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) : Finset (Finset E) :=
  Finset.univ.image (compOf inc)

/-- Factor-connectivity restricted to a subset `A : Finset E`. -/
def IsFactorConn {E L : Type} [DecidableEq L] (inc : E → Finset L) (A : Finset E) : Prop :=
  A.Nonempty ∧
  ∀ e₁ ∈ A, ∀ e₂ ∈ A,
    Relation.ReflTransGen (fun u v => u ∈ A ∧ v ∈ A ∧ FactorAdj inc u v) e₁ e₂

open Classical in
lemma mem_compOf_self {E L : Type} [Fintype E] [DecidableEq L]
    (inc : E → Finset L) (e : E) : e ∈ compOf inc e :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ e, Relation.ReflTransGen.refl⟩

open Classical in
lemma compOf_eq_of_rel {E L : Type} [Fintype E] [DecidableEq L]
    (inc : E → Finset L) {e₁ e₂ : E} (h : FactorConnRel inc e₁ e₂) :
    compOf inc e₁ = compOf inc e₂ := by
  ext e; simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h1 => factorConnRel_trans inc (factorConnRel_symm inc h) h1,
         fun h2 => factorConnRel_trans inc h h2⟩

open Classical in
lemma compOf_disjoint_of_ne {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) {C₁ C₂ : Finset E}
    (h1 : C₁ ∈ allComps inc) (h2 : C₂ ∈ allComps inc) (hne : C₁ ≠ C₂) :
    Disjoint C₁ C₂ := by
  rcases Finset.mem_image.mp h1 with ⟨e₁, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨e₂, _, rfl⟩
  rw [Finset.disjoint_left]
  intro e he1 he2
  have hr1 : FactorConnRel inc e₁ e := (Finset.mem_filter.mp he1).2
  have hr2 : FactorConnRel inc e₂ e := (Finset.mem_filter.mp he2).2
  exact hne (compOf_eq_of_rel inc (factorConnRel_trans inc hr1 (factorConnRel_symm inc hr2)))

open Classical in
lemma compOf_legs_disjoint_of_ne {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) {C₁ C₂ : Finset E}
    (h1 : C₁ ∈ allComps inc) (h2 : C₂ ∈ allComps inc) (hne : C₁ ≠ C₂) :
    Disjoint (C₁.biUnion inc) (C₂.biUnion inc) := by
  rw [Finset.disjoint_left]
  intro l hl1 hl2
  rcases Finset.mem_biUnion.mp hl1 with ⟨e₁, he1, hle1⟩
  rcases Finset.mem_biUnion.mp hl2 with ⟨e₂, he2, hle2⟩
  have hadj : FactorAdj inc e₁ e₂ := ⟨l, Finset.mem_inter.mpr ⟨hle1, hle2⟩⟩
  rcases Finset.mem_image.mp h1 with ⟨r₁, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨r₂, _, rfl⟩
  have hr1 : FactorConnRel inc r₁ e₁ := (Finset.mem_filter.mp he1).2
  have hr2 : FactorConnRel inc r₂ e₂ := (Finset.mem_filter.mp he2).2
  have hr : FactorConnRel inc r₁ r₂ :=
    factorConnRel_trans inc (factorConnRel_trans inc hr1 (Relation.ReflTransGen.single hadj))
      (factorConnRel_symm inc hr2)
  exact hne (compOf_eq_of_rel inc hr)

open Classical in
lemma compOf_isFactorConn {E L : Type} [Fintype E] [DecidableEq L]
    (inc : E → Finset L) (e : E) : IsFactorConn inc (compOf inc e) := by
  refine ⟨⟨e, mem_compOf_self inc e⟩, fun e₁ he1 e₂ he2 => ?_⟩
  have hr1 : FactorConnRel inc e e₁ := (Finset.mem_filter.mp he1).2
  have hr2 : FactorConnRel inc e e₂ := (Finset.mem_filter.mp he2).2
  have hrel : FactorConnRel inc e₁ e₂ :=
    factorConnRel_trans inc (factorConnRel_symm inc hr1) hr2
  have hlift : ∀ {u v : E}, FactorConnRel inc u v → u ∈ compOf inc e →
      Relation.ReflTransGen (fun x y => x ∈ compOf inc e ∧ y ∈ compOf inc e ∧ FactorAdj inc x y) u v := by
    intro u v huv hu
    induction huv with
    | refl => exact Relation.ReflTransGen.refl
    | @tail x y hux hxy ih =>
      have hx : x ∈ compOf inc e := by
        simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact factorConnRel_trans inc hu hux
      have hy : y ∈ compOf inc e := by
        simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact factorConnRel_trans inc hx (Relation.ReflTransGen.single hxy)
      exact Relation.ReflTransGen.tail ih ⟨hx, hy, hxy⟩
  exact hlift hrel he1

open Classical in
/-- Full scalar contraction factors as the product of the scalar contractions of its connected components! -/
theorem evalFullTN_eq_prod_comps {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, HNTensor Dom (inc e))
    (x₀ : LegAssign Dom ∅) :
    evalFullTN inc T ∅ x₀ = ∏ C ∈ allComps inc, evalSubTN inc T C ∅ x₀ := by
  unfold evalFullTN evalSubTN
  have hEpart : (allComps inc).biUnion id = Finset.univ := by
    ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true, id]
    exact ⟨compOf inc e, Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩, mem_compOf_self inc e⟩
  have hLpart : (allComps inc).biUnion (fun C => C.biUnion inc) = Finset.univ.biUnion inc := by
    rw [← hEpart, Finset.biUnion_biUnion]; rfl
  let eLeg : LegAssign Dom ((Finset.univ.biUnion inc) \ ∅) ≃
      (∀ C : allComps inc, LegAssign Dom ((C.val.biUnion inc) \ ∅)) :=
    { toFun := fun w C l =>
        w ⟨l.val, Finset.mem_sdiff.mpr ⟨by
          have hl : l.val ∈ C.val.biUnion inc := (Finset.mem_sdiff.mp l.2).1
          rw [← hLpart]; exact Finset.mem_biUnion.mpr ⟨C.val, C.2, hl⟩,
          Finset.notMem_empty l.val⟩⟩
      invFun := fun ws l =>
        have hl : l.val ∈ (allComps inc).biUnion (fun C => C.biUnion inc) := by
          rw [hLpart]; exact (Finset.mem_sdiff.mp l.2).1
        let C := (Finset.mem_biUnion.mp hl).choose
        let hC := (Finset.mem_biUnion.mp hl).choose_spec
        ws ⟨C, hC.1⟩ ⟨l.val, Finset.mem_sdiff.mpr ⟨hC.2, Finset.notMem_empty l.val⟩⟩
      left_inv := fun w => by funext l; rfl
      right_inv := fun ws => by
        funext C l
        have hl : l.val ∈ (allComps inc).biUnion (fun C' => C'.biUnion inc) :=
          Finset.mem_biUnion.mpr ⟨C.val, C.2, (Finset.mem_sdiff.mp l.2).1⟩
        have hCeq : (Finset.mem_biUnion.mp hl).choose = C.val := by
          by_contra hne
          have hdisj := compOf_legs_disjoint_of_ne inc (Finset.mem_biUnion.mp hl).choose_spec.1 C.2 hne
          exact Finset.disjoint_left.mp hdisj (Finset.mem_biUnion.mp hl).choose_spec.2
            (Finset.mem_sdiff.mp l.2).1
        have hws : ∀ {C₁ C₂ : allComps inc} (hEq : C₁ = C₂) {x : L}
            (hx1 : x ∈ (C₁.val.biUnion inc) \ ∅) (hx2 : x ∈ (C₂.val.biUnion inc) \ ∅),
            ws C₁ ⟨x, hx1⟩ = ws C₂ ⟨x, hx2⟩ := by
          intro C₁ C₂ hEq x hx1 hx2; subst hEq; rfl
        exact hws (Subtype.ext hCeq) _ _ }
  rw [← Finset.prod_coe_sort (allComps inc), Fintype.prod_sum]
  rw [← Equiv.sum_comp eLeg.symm]
  apply Finset.sum_congr rfl; intro ws _
  have hEpart' : (allComps inc).biUnion (fun C => C) = Finset.univ := hEpart
  have hProdU :
      (∏ e : (Finset.univ : Finset E),
        T e.val (fun l =>
          if h : l.val ∈ (∅ : Finset L) then x₀ ⟨l.val, h⟩
          else eLeg.symm ws ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
      ∏ e ∈ (allComps inc).biUnion (fun C => C),
        T e (fun l => eLeg.symm ws ⟨l.val, Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, l.2⟩, Finset.notMem_empty l.val⟩⟩) := by
    rw [hEpart', ← Finset.prod_coe_sort (Finset.univ : Finset E)]
    apply Finset.prod_congr rfl; intro e _
    apply congrArg (T e.val); funext l
    simp only [Finset.notMem_empty, ↓reduceDIte]
  rw [hProdU, Finset.prod_biUnion (fun C₁ h1 C₂ h2 hne => compOf_disjoint_of_ne inc h1 h2 hne)]
  rw [← Finset.prod_coe_sort (allComps inc)]
  apply Finset.prod_congr rfl; intro C _
  have hProdC :
      (∏ e : C.val,
        T e.val (fun l =>
          if h : l.val ∈ (∅ : Finset L) then x₀ ⟨l.val, h⟩
          else ws C ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
      ∏ e ∈ C.val,
        T e (fun l => eLeg.symm ws ⟨l.val, Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, l.2⟩, Finset.notMem_empty l.val⟩⟩) := by
    rw [← Finset.prod_coe_sort C.val]
    apply Finset.prod_congr rfl; intro e _
    apply congrArg (T e.val); funext l
    simp only [Finset.notMem_empty, ↓reduceDIte]
    have hkey := congrFun (congrFun (eLeg.apply_symm_apply ws) C)
      ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, Finset.notMem_empty l.val⟩⟩
    exact hkey.symm
  exact hProdC.symm

open Classical in
/-- Well-founded downward block weight construction: given a finite family `ℱ` of nonempty
subsets of `E` and any real prescription `a : Finset E → ℝ`, assigns `blockWeight ℱ a S e` so that
`∑_{S' ∈ ℱ, S ⊆ S'} ∏_{e ∈ S} blockWeight ℱ a S' e = a S` for every `S ∈ ℱ`! -/
noncomputable def blockWeight {E : Type} [Fintype E] [DecidableEq E]
    (ℱ : Finset (Finset E)) (a : Finset E → ℝ) (S : Finset E) : E → ℝ :=
  if hS : S.Nonempty then
    let e₀ := hS.choose
    fun e => if e = e₀ then
      a S - ∑ S' ∈ (ℱ.filter (fun S' => S ⊂ S')).attach,
        ∏ e' ∈ S, blockWeight ℱ a S'.val e'
    else 1
  else fun _ => 0
termination_by Fintype.card E - S.card
decreasing_by
  have hlt : S.card < S'.val.card := Finset.card_lt_card (Finset.mem_filter.mp S'.2).2
  have hle : S'.val.card ≤ Fintype.card E := Finset.card_le_univ S'.val
  omega

open Classical in
/-- Product of `blockWeight ℱ a S e` over `e ∈ S` equals `a S` minus the strict-superset sum! -/
lemma prod_blockWeight_self {E : Type} [Fintype E] [DecidableEq E]
    (ℱ : Finset (Finset E)) (a : Finset E → ℝ)
    {S : Finset E} (hS : S.Nonempty) :
    (∏ e ∈ S, blockWeight ℱ a S e) =
      a S - ∑ S' ∈ ℱ.filter (fun S' => S ⊂ S'), ∏ e' ∈ S, blockWeight ℱ a S' e' := by
  have hunf : blockWeight ℱ a S =
      fun e => if e = hS.choose then
        a S - ∑ S' ∈ ℱ.filter (fun S' => S ⊂ S'), ∏ e' ∈ S, blockWeight ℱ a S' e'
      else 1 := by
    conv_lhs => unfold blockWeight
    simp only [hS, ↓reduceDIte]
    funext e
    split_ifs
    · congr 1
      exact Finset.sum_attach (ℱ.filter (fun S' => S ⊂ S')) (fun S' => ∏ e' ∈ S, blockWeight ℱ a S' e')
    · rfl
  rw [hunf, Finset.prod_ite_eq' S hS.choose]
  simp [hS.choose_spec]

open Classical in
/-- Key Möbius identity: for every nonempty `S ∈ ℱ`, summing `∏_{e ∈ S} blockWeight ℱ a S' e`
over all supersets `S' ∈ ℱ` with `S ⊆ S'` equals `a S`! -/
lemma sum_supersets_blockWeight {E : Type} [Fintype E] [DecidableEq E]
    (ℱ : Finset (Finset E)) (a : Finset E → ℝ)
    {S : Finset E} (hSmem : S ∈ ℱ) (hS : S.Nonempty) :
    (∑ S' ∈ ℱ.filter (fun S' => S ⊆ S'), ∏ e ∈ S, blockWeight ℱ a S' e) = a S := by
  have hSplit : ℱ.filter (fun S' => S ⊆ S') =
      insert S (ℱ.filter (fun S' => S ⊂ S')) := by
    ext S'; simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hmem, hsub⟩
      by_cases heq : S' = S
      · exact Or.inl heq
      · exact Or.inr ⟨hmem, ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm heq⟩⟩
    · rintro (rfl | ⟨hmem, hss⟩)
      · exact ⟨hSmem, Finset.Subset.rfl⟩
      · exact ⟨hmem, hss.1⟩
  have hNotMem : S ∉ ℱ.filter (fun S' => S ⊂ S') := by simp
  rw [hSplit, Finset.sum_insert hNotMem, prod_blockWeight_self ℱ a hS]
  ring

open Classical in
/-- Block-indexed tensor network on leg domain `Dom l := ↥ℱ` realizing arbitrary scalar prescriptions! -/
noncomputable def blockTensor {E L : Type} [Fintype E] [DecidableEq L]
    (inc : E → Finset L) (ℱ : Finset (Finset E))
    (w : Finset E → E → ℝ) (e : E) : HNTensor (fun _ : L => ↥ℱ) (inc e) :=
  fun x =>
    if h : (inc e).Nonempty then
      let S := x ⟨h.choose, h.choose_spec⟩
      if (∀ l : inc e, x l = S) ∧ e ∈ S.val then w S.val e else 0
    else
      w (compOf inc e) e

open Classical in
/-- **HEADLINE THEOREM 3A (`scalar_block_realizes_any`):**
Given ANY finite family `ℱ` of nonempty connected factor sets (`∀ S ∈ ℱ, IsFactorConn inc S`)
and ANY real prescription `a : Finset E → ℝ`, the explicit block-indexed tensor network
`blockTensor inc ℱ (blockWeight ℱ a)` on leg domain `Dom l := ↥ℱ` (leg dimension `|ℱ|`)
realizes `evalSubTN inc T A ∅ x₀ = a A` simultaneously for EVERY `A ∈ ℱ`! -/
theorem scalar_block_realizes_any {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L)
    (ℱ : Finset (Finset E)) (hConn : ∀ S ∈ ℱ, IsFactorConn inc S)
    (a : Finset E → ℝ) {A : Finset E} (hAmem : A ∈ ℱ)
    (x₀ : LegAssign (fun _ : L => ↥ℱ) ∅) :
    evalSubTN inc (blockTensor inc ℱ (blockWeight ℱ a)) A ∅ x₀ = a A := by
  have hAConn := hConn A hAmem
  by_cases hIso : ∃ e ∈ A, inc e = ∅
  · rcases hIso with ⟨e₀, he₀A, hinc0⟩
    have hAeq : A = {e₀} := by
      ext e; simp only [Finset.mem_singleton]
      constructor
      · intro he
        have hpath := hAConn.2 e₀ he₀A e he
        cases hpath using Relation.ReflTransGen.head_induction_on with
        | refl => rfl
        | head hstep _ =>
          rcases hstep.2.2 with ⟨l, hl⟩
          rw [hinc0, Finset.empty_inter] at hl
          exact absurd hl (Finset.notMem_empty l)
      · rintro rfl; exact he₀A
    have hCompEq : compOf inc e₀ = {e₀} := by
      ext e; simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hr
        cases hr using Relation.ReflTransGen.head_induction_on with
        | refl => rfl
        | head hstep _ =>
          rcases hstep with ⟨l, hl⟩
          rw [hinc0, Finset.empty_inter] at hl
          exact absurd hl (Finset.notMem_empty l)
      · rintro rfl; exact Relation.ReflTransGen.refl
    have hNoSuper : ℱ.filter (fun S' => A ⊂ S') = ∅ := by
      ext S'; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hS' hss
      rcases Finset.exists_of_ssubset hss with ⟨e', he'S', he'nA⟩
      have he0S' : e₀ ∈ S' := hss.1 he₀A
      have hpath := (hConn S' hS').2 e₀ he0S' e' he'S'
      cases hpath using Relation.ReflTransGen.head_induction_on with
      | refl => exact he'nA he₀A
      | head hstep _ =>
        rcases hstep.2.2 with ⟨l, hl⟩
        rw [hinc0, Finset.empty_inter] at hl
        exact absurd hl (Finset.notMem_empty l)
    unfold evalSubTN
    have hWempty : (A.biUnion inc) \ ∅ = ∅ := by
      rw [hAeq, Finset.sdiff_empty, Finset.singleton_biUnion, hinc0]
    have hNoW : ∀ l : ↥((A.biUnion inc) \ ∅), False := fun l =>
      Finset.eq_empty_iff_forall_notMem.mp hWempty l.val l.2
    let w₀ : LegAssign (fun _ : L => ↥ℱ) ((A.biUnion inc) \ ∅) := fun l => (hNoW l).elim
    rw [Finset.sum_eq_single w₀]
    · let e1 : Unit ≃ ↥A :=
        { toFun := fun _ => ⟨e₀, he₀A⟩
          invFun := fun _ => ()
          left_inv := fun _ => rfl
          right_inv := fun e => Subtype.ext
            (Finset.mem_singleton.mp ((Finset.ext_iff.mp hAeq e.val).mp e.2)).symm }
      rw [← Equiv.prod_comp e1]
      simp only [Finset.univ_unique, Finset.prod_singleton, e1, Equiv.coe_fn_mk]
      unfold blockTensor
      simp only [hinc0, Finset.not_nonempty_empty, ↓reduceDIte, hCompEq]
      have hprod := prod_blockWeight_self ℱ a (S := A) hAConn.1
      rw [hNoSuper, Finset.sum_empty, sub_zero] at hprod
      rw [hAeq, Finset.prod_singleton] at hprod
      simpa [hAeq] using hprod
    · intro w _ hne
      exfalso; apply hne; funext l
      exact (hNoW l).elim
    · intro h; exact absurd (Finset.mem_univ w₀) h
  · push Not at hIso
    have hNonemptyInc : ∀ e ∈ A, (inc e).Nonempty := hIso
    have hEval : evalSubTN inc (blockTensor inc ℱ (blockWeight ℱ a)) A ∅ x₀ =
        ∑ S' ∈ ℱ.filter (fun S' => A ⊆ S'), ∏ e ∈ A, blockWeight ℱ a S' e := by
      unfold evalSubTN
      set W := (A.biUnion inc) \ ∅
      have hWnonempty : W.Nonempty := by
        rcases hAConn.1 with ⟨e₀, he₀⟩
        rcases hNonemptyInc e₀ he₀ with ⟨l₀, hl₀⟩
        exact ⟨l₀, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e₀, he₀, hl₀⟩, Finset.notMem_empty l₀⟩⟩
      rw [← Finset.sum_filter_of_ne (p := fun w => ∃ S : ↥ℱ, A ⊆ S.val ∧ w = fun _ => S)]
      · refine Finset.sum_bij
          (fun w hw => (Finset.mem_filter.mp hw).2.choose.val)
          (fun w hw => Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hw).2.choose.2, (Finset.mem_filter.mp hw).2.choose_spec.1⟩)
          (fun w₁ hw₁ w₂ hw₂ hval => by
            have h1 := (Finset.mem_filter.mp hw₁).2.choose_spec.2
            have h2 := (Finset.mem_filter.mp hw₂).2.choose_spec.2
            rw [h1, h2]; funext l; exact Subtype.ext hval)
          (fun S' hS' => by
            have hS'mem := (Finset.mem_filter.mp hS').1
            have hS'sub := (Finset.mem_filter.mp hS').2
            let wS : LegAssign (fun _ : L => ↥ℱ) W := fun _ => ⟨S', hS'mem⟩
            have hwS : wS ∈ Finset.univ.filter (fun w : LegAssign (fun _ : L => ↥ℱ) W =>
                ∃ S : ↥ℱ, A ⊆ S.val ∧ w = fun _ => S) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ wS, ⟨⟨S', hS'mem⟩, hS'sub, rfl⟩⟩
            refine ⟨wS, hwS, ?_⟩
            have hspec := (Finset.mem_filter.mp hwS).2.choose_spec.2
            rcases hWnonempty with ⟨l₀, hl₀⟩
            have hAt := congrFun hspec ⟨l₀, hl₀⟩
            exact (congrArg Subtype.val hAt).symm)
          (fun w hw => by
            have hsub := (Finset.mem_filter.mp hw).2.choose_spec.1
            have hweq := (Finset.mem_filter.mp hw).2.choose_spec.2
            set S := (Finset.mem_filter.mp hw).2.choose
            rw [← Finset.prod_coe_sort A]
            apply Finset.prod_congr rfl; intro e _
            unfold blockTensor
            have hne := hNonemptyInc e.val e.2
            simp only [hne, ↓reduceDIte, Finset.notMem_empty]
            rw [hweq]
            have hcond : (∀ l : inc e.val, S = S) ∧ e.val ∈ S.val := ⟨fun _ => rfl, hsub e.2⟩
            rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)])
      · intro w _ hnz
        have hall : ∀ e : A, blockTensor inc ℱ (blockWeight ℱ a) e.val
            (fun l => if h : l.val ∈ (∅ : Finset L) then x₀ ⟨l.val, h⟩
              else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) ≠ 0 := by
          intro e he0
          exact hnz (Finset.prod_eq_zero (Finset.mem_univ e) he0)
        have hLocal : ∀ (e : E) (he : e ∈ A), ∃ S : ↥ℱ, e ∈ S.val ∧
            ∀ l (hl : l ∈ inc e),
              w ⟨l, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, he, hl⟩, Finset.notMem_empty l⟩⟩ = S := by
          intro e he
          have hne := hNonemptyInc e he
          have hnz_e := hall ⟨e, he⟩
          unfold blockTensor at hnz_e
          simp only [hne, ↓reduceDIte, Finset.notMem_empty] at hnz_e
          split_ifs at hnz_e with hc
          · exact ⟨_, hc.2, fun l hl => hc.1 ⟨l, hl⟩⟩
          · exact absurd rfl hnz_e
        rcases hAConn.1 with ⟨e₀, he₀⟩
        rcases hLocal e₀ he₀ with ⟨S₀, he₀S₀, hS₀⟩
        refine ⟨S₀, ?_, ?_⟩
        · intro e he
          have hpath := hAConn.2 e₀ he₀ e he
          have hEqS : ∀ {u : E}, (hu : u ∈ A) →
              Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ FactorAdj inc x y) e₀ u →
              u ∈ S₀.val ∧ ∀ l (hl : l ∈ inc u),
                w ⟨l, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u, hu, hl⟩, Finset.notMem_empty l⟩⟩ = S₀ := by
            intro u hu hp
            induction hp with
            | refl => exact ⟨he₀S₀, hS₀⟩
            | @tail x y _ hxy ih =>
              rcases hxy with ⟨hxA, hyA, ⟨l, hl⟩⟩
              have hlx := (Finset.mem_inter.mp hl).1
              have hly := (Finset.mem_inter.mp hl).2
              have hwx := (ih hxA).2 l hlx
              rcases hLocal y hyA with ⟨Sy, hySy, hwy⟩
              have hSeq : Sy = S₀ := (hwy l hly).symm.trans hwx
              exact ⟨hSeq ▸ hySy, fun l' hl' => (hwy l' hl').trans hSeq⟩
          exact (hEqS he hpath).1
        · funext l
          rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp l.2).1 with ⟨e, heA, hle⟩
          have hpath := hAConn.2 e₀ he₀ e heA
          have hEqS : ∀ {u : E}, (hu : u ∈ A) →
              Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ FactorAdj inc x y) e₀ u →
              ∀ l' (hl' : l' ∈ inc u),
                w ⟨l', Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u, hu, hl'⟩, Finset.notMem_empty l'⟩⟩ = S₀ := by
            intro u hu hp
            induction hp with
            | refl => exact hS₀
            | @tail x y _ hxy ih =>
              rcases hxy with ⟨hxA, hyA, ⟨l₁, hl₁⟩⟩
              have hwx := ih hxA l₁ (Finset.mem_inter.mp hl₁).1
              rcases hLocal y hyA with ⟨Sy, _, hwy⟩
              have hSeq : Sy = S₀ := (hwy l₁ (Finset.mem_inter.mp hl₁).2).symm.trans hwx
              exact fun l' hl' => (hwy l' hl').trans hSeq
          exact hEqS heA hpath l.val hle
    rw [hEval]
    exact sum_supersets_blockWeight ℱ a hAmem hAConn.1

open Classical in
/-- **HEADLINE THEOREM 3B (`scalar_hyperTNEntails_iff`):**
Exact polynomial-time characterization of scalar-premise tensor-network entailment:
whenever every premise in `Prem` is scalar (`p.2 = ∅`) and either empty or factor-connected,
`HyperTNEntails inc Prem ↔ ∀ e : E, (compOf inc e, ∅) ∈ Prem`! -/
theorem scalar_hyperTNEntails_iff {E L : Type} [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L]
    (inc : E → Finset L)
    (Prem : Finset (Finset E × Finset L))
    (hScalar : ∀ p ∈ Prem, p.2 = ∅ ∧ (p.1 = ∅ ∨ IsFactorConn inc p.1)) :
    HyperTNEntails inc Prem ↔ ∀ e : E, (compOf inc e, ∅) ∈ Prem := by
  constructor
  · intro hEnt e₀
    by_contra hMiss
    set C₀ := compOf inc e₀
    let ℱ : Finset (Finset E) :=
      allComps inc ∪ (Prem.filter (fun p => p.1.Nonempty)).image Prod.fst
    have hConnℱ : ∀ S ∈ ℱ, IsFactorConn inc S := by
      intro S hS
      rcases Finset.mem_union.mp hS with hC | hP
      · rcases Finset.mem_image.mp hC with ⟨e, _, rfl⟩
        exact compOf_isFactorConn inc e
      · rcases Finset.mem_image.mp hP with ⟨p, hp, rfl⟩
        rcases Finset.mem_filter.mp hp with ⟨hpMem, hpNe⟩
        exact (hScalar p hpMem).2.resolve_left (Finset.nonempty_iff_ne_empty.mp hpNe)
    let a₁ : Finset E → ℝ := fun _ => 1
    let a₂ : Finset E → ℝ := fun S => if S = C₀ then 0 else 1
    let T₁ := blockTensor inc ℱ (blockWeight ℱ a₁)
    let T₂ := blockTensor inc ℱ (blockWeight ℱ a₂)
    have hPremEq : ∀ p ∈ Prem, evalSubTN inc T₁ p.1 p.2 = evalSubTN inc T₂ p.1 p.2 := by
      intro p hp
      have hO : p.2 = ∅ := (hScalar p hp).1
      cases p with | mk A O =>
      dsimp only at hO; subst hO
      funext x₀
      by_cases hAne : A.Nonempty
      · have hAℱ : A ∈ ℱ := Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(A, ∅), Finset.mem_filter.mpr ⟨hp, hAne⟩, rfl⟩)
        rw [scalar_block_realizes_any inc ℱ hConnℱ a₁ hAℱ x₀,
            scalar_block_realizes_any inc ℱ hConnℱ a₂ hAℱ x₀]
        have hne : A ≠ C₀ := fun h => hMiss (h ▸ hp)
        simp [a₁, a₂, hne]
      · have hAe : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAne
        subst hAe
        simp [evalSubTN]
    have hFullEq := hEnt (fun _ => ↥ℱ) T₁ T₂ hPremEq
    let x₀ : LegAssign (fun _ : L => ↥ℱ) ∅ := fun l => nomatch l.2
    have hAt := congrFun hFullEq x₀
    rw [evalFullTN_eq_prod_comps inc T₁ x₀, evalFullTN_eq_prod_comps inc T₂ x₀] at hAt
    have hL : (∏ C ∈ allComps inc, evalSubTN inc T₁ C ∅ x₀) = 1 := by
      apply Finset.prod_eq_one; intro C hC
      rw [scalar_block_realizes_any inc ℱ hConnℱ a₁ (Finset.mem_union_left _ hC) x₀]
    have hR : (∏ C ∈ allComps inc, evalSubTN inc T₂ C ∅ x₀) = 0 := by
      have hC0 : C₀ ∈ allComps inc := Finset.mem_image.mpr ⟨e₀, Finset.mem_univ e₀, rfl⟩
      apply Finset.prod_eq_zero hC0
      rw [scalar_block_realizes_any inc ℱ hConnℱ a₂ (Finset.mem_union_left _ hC0) x₀]
      simp [a₂]
    rw [hL, hR] at hAt
    exact one_ne_zero hAt
  · intro hAll Dom _ _ T₁ T₂ hPrem
    funext x₀
    rw [evalFullTN_eq_prod_comps inc T₁ x₀, evalFullTN_eq_prod_comps inc T₂ x₀]
    apply Finset.prod_congr rfl; intro C hC
    rcases Finset.mem_image.mp hC with ⟨e, _, rfl⟩
    exact congrFun (hPrem (compOf inc e, ∅) (hAll e)) x₀

end ScalarPremiseDecidable

end Causality.TCAffRelLiftAndDiamondSpan
