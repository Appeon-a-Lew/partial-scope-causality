import Causality.TCSyntacticCoreFieldSound
import Causality.TCUniversalWalshLift

/-!
# Degree-2 Connected-Premise Realification (`HyperTNEntails ↔ HyperTNEntailsK ℂ`),
# 10-Vertex `K₄` `d = 1 → 2` Phase Transition, and Serial-Gauge Conjugation Barrier
(`TCDegree2Realification`)

This module formalizes three headline structural theorems arising from the Open Problem 1
(Goal 2B vs. Full 2C) investigation (`research/goal2b_undecidability/DEEP_ATTACK.md`):

1. **Universal Degree-2 Connected-Premise Realification (`degree2_hyperTNEntails_iff_complex`):**
   On ANY finite hypergraph `(E, L, inc, Prem)` where:
   - every leg `l ∈ L` has exact degree 2 (`ep₁ l ≠ ep₂ l`, `l ∈ inc e ↔ e = ep₁ l ∨ e = ep₂ l`),
   - every premise `(A, O) ∈ Prem` is boundary-closed (`l ∈ (A.biUnion inc) \ O → ep₁ l ∈ A ∧ ep₂ l ∈ A`)
     and connected via internal edges `(A.biUnion inc) \ O`, and
   - the full hypergraph `(Finset.univ, ∅)` is connected,
   real tensor-network entailment is **EXACTLY EQUIVALENT** to complex tensor-network entailment:
   `HyperTNEntails inc Prem ↔ HyperTNEntailsK ℂ inc Prem`!
   Proof: doubles every leg domain `Dom l ↦ Dom l × Bool` using `f₀ = 1, f₁ = I, w₀ = 1, w₁ = -1`
   (`∑ w_a f_a \bar{f}_a = 0`, `∑ w_a f_a² = 2`), so cross-conjugation terms vanish identically on
   every internal edge and connectedness forces global coherence (`all-Z` + `all-\bar{Z}`).

2. **10-Vertex `CarrierClean` `K₄` Markovian DAG Phase Transition (`gK4_PGIdentifiableOn_edgeCardOne`,
   `gK4_not_PGIdentifiable`):**
   Realizes the 4-factor `K₄` triple-product network as a 10-vertex bipartite Markovian DAG `G_K4`
   (`6` edge-anchor roots `0..5`, `4` block-sinks `6..9`) with `4` `CarrierClean` connected-triple
   premises `𝒟_K4` and target `P(6, 7, 8, 9)`:
   - Whenever every edge-anchor has domain cardinality `1` (arbitrary sink cardinalities),
     `PGIdentifiableOn G_K4 D 𝒟_K4 X_K4 ∅` holds via real cube-root injectivity (`x ↦ x³`);
   - Over all finite domains, `¬ PGIdentifiable G_K4 𝒟_K4 X_K4 ∅`, proved by lifting the `1` vs `ζ₃`
     complex twin through `degree2_hyperTNEntails_iff_complex` (giving a real twin at `d = 2` on
     edge-anchors!) and `TCUniversalWalshLift.signed_dag_twin_to_positive`.

3. **Explicit `2 × 2` Serial-Gauge Conjugation-Loop Barrier (`serial_gauge_conjugation_counterexample`):**
   Formalizes Barrier 2 against naive Goal 2B encodings of Slofstra's inconsistent 3-variable cycle
   `x₁ + x₂ = 0, x₂ + x₃ = 0, x₃ + x₁ = 1`: exhibits explicit `2 × 2` real matrices
   `P₁ = P₂ = P₃ = diag(1, -1)`, `M₁ = M₂ = I₂`, `M₃ = R(π/2)`, `P_J = -I₂ ≠ I₂` satisfying
   `P_i² = I₂`, `M_i` invertible, and all three conjugated holonomy equations
   `M₁⁻¹ P₁ M₁ P₂ = I₂`, `M₂⁻¹ P₂ M₂ P₃ = I₂`, `M₃⁻¹ P₃ M₃ P₁ P_J = I₂` with `P_J ≠ I₂`!
-/

set_option autoImplicit false

open scoped BigOperators Classical Matrix

namespace Causality
namespace TCDegree2Realification

open CausalModel GeneralizedQ PartialScope TCGeneralTNGenInv TCSyntacticCoreFieldSound
open TCUniversalWalshLift

set_option linter.unusedSectionVars false

/-! ## Part 1: Universal Degree-2 Connected-Premise Realification -/

section Degree2Realification

/-- Exact degree-2 leg incidence: every leg `l` connects two distinct factor blocks
`ep₁ l ≠ ep₂ l` and no others. -/
def IsDegTwo {E L : Type} (inc : E → Finset L) (ep₁ ep₂ : L → E) : Prop :=
  ∀ l : L, ep₁ l ≠ ep₂ l ∧ ∀ e : E, l ∈ inc e ↔ e = ep₁ l ∨ e = ep₂ l

/-- Every internal (non-open) leg of sub-network `(A, O)` has both endpoints inside `A`. -/
def IsBoundaryClosed {E L : Type} [DecidableEq L] (inc : E → Finset L)
    (ep₁ ep₂ : L → E) (A : Finset E) (O : Finset L) : Prop :=
  ∀ l ∈ (A.biUnion inc) \ O, ep₁ l ∈ A ∧ ep₂ l ∈ A

/-- Sub-network `(A, O)` is nonempty and connected through its internal edges `(A.biUnion inc) \ O`. -/
def IsConnSub {E L : Type} [DecidableEq L] (inc : E → Finset L)
    (A : Finset E) (O : Finset L) : Prop :=
  A.Nonempty ∧
  ∀ u ∈ A, ∀ v ∈ A,
    Relation.ReflTransGen
      (fun a b => a ∈ A ∧ b ∈ A ∧ ∃ l ∈ (A.biUnion inc) \ O, l ∈ inc a ∧ l ∈ inc b) u v

/-- Complex basis vector `f₀ = 1, f₁ = I`. -/
noncomputable def fBit (a : Bool) : ℂ :=
  if a then Complex.I else 1

/-- Real sign weight `w₀ = 1, w₁ = -1`. -/
noncomputable def wBit (a : Bool) : ℂ :=
  if a then -1 else 1

/-- Conjugate a complex number iff `b = true`. -/
noncomputable def conjIf (b : Bool) (z : ℂ) : ℂ :=
  if b then star z else z

lemma conjIf_mul (b : Bool) (z₁ z₂ : ℂ) :
    conjIf b (z₁ * z₂) = conjIf b z₁ * conjIf b z₂ := by
  cases b <;> simp [conjIf]

lemma conjIf_prod {ι : Type*} (b : Bool) (s : Finset ι) (g : ι → ℂ) :
    conjIf b (∏ i ∈ s, g i) = ∏ i ∈ s, conjIf b (g i) := by
  cases b <;> simp [conjIf]

lemma two_mul_re_eq_sum_conjIf (z : ℂ) :
    (2 * z.re : ℂ) = ∑ b : Bool, conjIf b z := by
  simp only [Fintype.sum_bool, conjIf, ite_true]
  rw [add_comm]
  have h : z + star z = (2 * z.re : ℂ) := by
    apply Complex.ext <;> simp [two_mul]
  exact h.symm

/-- Core orthogonality identity on a single degree-2 edge:
`∑ a : Bool, conjIf b₁ (wBit a * fBit a) * conjIf b₂ (fBit a)` equals `2` if `b₁ = b₂` and `0` otherwise. -/
lemma edge_orthog (b₁ b₂ : Bool) :
    ∑ a : Bool, conjIf b₁ (wBit a * fBit a) * conjIf b₂ (fBit a) =
      if b₁ = b₂ then (2 : ℂ) else 0 := by
  cases b₁ <;> cases b₂ <;>
    simp only [Fintype.sum_bool, conjIf, wBit, fBit, ite_true, ite_false,
      Bool.false_eq_true, Bool.true_eq_false, map_mul, map_neg, map_one,
      Complex.star_def, Complex.conj_I]
  · ring_nf; norm_num [Complex.I_sq]
  · ring_nf; norm_num [Complex.I_sq]
  · ring_nf; norm_num [Complex.I_sq]
  · ring_nf; norm_num [Complex.I_sq]

/-- Leg factor attached to vertex `e` on leg `l` with bit `a : Bool`. -/
noncomputable def legFactor {E L : Type} [DecidableEq E] (ep₁ : L → E) (e : E) (l : L) (a : Bool) : ℂ :=
  (if e = ep₁ l then wBit a else 1) * fBit a

/-- Doubled leg domains `Dom l × Bool`. -/
abbrev LiftDom {L : Type} (Dom : L → Type) : L → Type := fun l => Dom l × Bool

/-- Realification of a complex factor tensor family `T` on a degree-2 hypergraph. -/
noncomputable def realifyT {E L : Type} [DecidableEq E] {Dom : L → Type}
    {inc : E → Finset L} (ep₁ : L → E)
    (T : ∀ e : E, HNTensorK ℂ Dom (inc e)) :
    ∀ e : E, HNTensor (LiftDom Dom) (inc e) :=
  fun e x =>
    ((T e (fun l => (x l).1)) * ∏ l : inc e, legFactor ep₁ e l.val (x l).2).re

/-- Open-leg phase factor accumulated by a sub-network `(A, O)` at open assignment `x`. -/
noncomputable def openPhase' {E L : Type} [DecidableEq E] [DecidableEq L] {Dom : L → Type}
    (inc : E → Finset L) (ep₁ : L → E) (A : Finset E) (O : Finset L)
    (x : LegAssign (LiftDom Dom) O) : ℂ :=
  ∏ e : A, ∏ l : inc e.val,
    if h : l.val ∈ O then legFactor ep₁ e.val l.val (x ⟨l.val, h⟩).2 else 1

/-- On a connected sub-network, if a Boolean coloring `s : A → Bool` agrees across every internal edge,
then `s` is constant (`∀ e, s e = false` or `∀ e, s e = true`). -/
lemma constant_of_edge_agree {E L : Type} [DecidableEq L]
    {inc : E → Finset L} {A : Finset E} {O : Finset L}
    (hConn : IsConnSub inc A O) (s : A → Bool)
    (hAgree : ∀ l ∈ (A.biUnion inc) \ O, ∀ u : A, ∀ v : A, l ∈ inc u.val → l ∈ inc v.val → s u = s v) :
    (∀ e : A, s e = false) ∨ (∀ e : A, s e = true) := by
  obtain ⟨⟨e₀, he₀⟩, hpath⟩ := hConn
  have hconst : ∀ e : A, s e = s ⟨e₀, he₀⟩ := by
    intro e
    have hp := hpath e₀ he₀ e.val e.2
    suffices ∀ u v (hu : u ∈ A) (hv : v ∈ A),
        Relation.ReflTransGen
          (fun a b => a ∈ A ∧ b ∈ A ∧ ∃ l ∈ (A.biUnion inc) \ O, l ∈ inc a ∧ l ∈ inc b) u v →
        s ⟨v, hv⟩ = s ⟨u, hu⟩ by
      exact this e₀ e.val he₀ e.2 hp
    intro u v hu hv hrel
    induction hrel with
    | refl => rfl
    | @tail b c _ hbc ih =>
      rcases hbc with ⟨hb, hc, l, hl, hlb, hlc⟩
      rw [← ih hb]
      exact hAgree l hl ⟨c, hc⟩ ⟨b, hb⟩ hlc hlb
  cases hs : s ⟨e₀, he₀⟩
  · left; intro e; rw [hconst e, hs]
  · right; intro e; rw [hconst e, hs]

/-- Standalone reindexing lemma for degree-2 internal edges:
`∏ e : A, ∏ l : inc e, (if l ∈ O then 1 else g e l) = ∏ l : W, g (ep₁ l) l * g (ep₂ l) l`. -/
lemma prod_inc_W_eq_prod_endpoints {E L : Type} [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {ep₁ ep₂ : L → E}
    (hDeg : IsDegTwo inc ep₁ ep₂)
    {A : Finset E} {O : Finset L}
    (hBnd : IsBoundaryClosed inc ep₁ ep₂ A O)
    (g : A → ((A.biUnion inc) \ O : Finset L) → ℂ) :
    (∏ e : A, ∏ l : inc e.val,
      if h : l.val ∈ O then (1 : ℂ)
      else g e ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) =
    ∏ l : ((A.biUnion inc) \ O : Finset L),
      g ⟨ep₁ l.val, (hBnd l.val l.2).1⟩ l * g ⟨ep₂ l.val, (hBnd l.val l.2).2⟩ l := by
  let W : Finset L := (A.biUnion inc) \ O
  have h1 : ∀ e : A,
      (∏ l : inc e.val,
        if h : l.val ∈ O then (1 : ℂ)
        else g e ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) =
      ∏ l : W, if l.val ∈ inc e.val then g e l else 1 := by
    intro e
    have hL : (∏ l : inc e.val,
        if h : l.val ∈ O then (1 : ℂ)
        else g e ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) =
      ∏ l ∈ Finset.univ.filter (fun l : inc e.val => l.val ∉ O),
        if h : l.val ∈ O then (1 : ℂ)
        else g e ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩ := by
      symm
      exact Finset.prod_subset (Finset.subset_univ _) (fun l _ hl => by
        have hO : l.val ∈ O := by simpa using hl
        simp [hO])
    have hR : (∏ l : W, if l.val ∈ inc e.val then g e l else 1) =
      ∏ l ∈ Finset.univ.filter (fun l : W => l.val ∈ inc e.val),
        if l.val ∈ inc e.val then g e l else 1 := by
      symm
      exact Finset.prod_subset (Finset.subset_univ _) (fun l _ hl => by
        have hI : l.val ∉ inc e.val := by simpa using hl
        simp [hI])
    rw [hL, hR]
    refine Finset.prod_bij
      (fun l hl => ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩,
        (Finset.mem_filter.mp hl).2⟩⟩)
      (fun l hl => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩)
      (fun l₁ _ l₂ _ h => Subtype.ext (congrArg (Subtype.val : W → L) h))
      (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp hl).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp l.2).2⟩, Subtype.ext rfl⟩)
      (fun l hl => by
        have hO : l.val ∉ O := (Finset.mem_filter.mp hl).2
        simp [hO, l.2])
  calc (∏ e : A, ∏ l : inc e.val,
        if h : l.val ∈ O then (1 : ℂ)
        else g e ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)
      = ∏ e : A, ∏ l : W, if l.val ∈ inc e.val then g e l else 1 :=
        Finset.prod_congr rfl (fun e _ => h1 e)
    _ = ∏ l : W, ∏ e : A, if l.val ∈ inc e.val then g e l else 1 := Finset.prod_comm
    _ = ∏ l : W, g ⟨ep₁ l.val, (hBnd l.val l.2).1⟩ l * g ⟨ep₂ l.val, (hBnd l.val l.2).2⟩ l := by
        apply Finset.prod_congr rfl; intro l _
        obtain ⟨hne, hmem⟩ := hDeg l.val
        obtain ⟨h1A, h2A⟩ := hBnd l.val l.2
        have hSub : ∀ e : A, (l.val ∈ inc e.val) ↔ (e = ⟨ep₁ l.val, h1A⟩ ∨ e = ⟨ep₂ l.val, h2A⟩) := by
          intro e; rw [hmem e.val]; simp [Subtype.ext_iff]
        have hneSub : (⟨ep₁ l.val, h1A⟩ : A) ≠ ⟨ep₂ l.val, h2A⟩ :=
          fun h => hne (congrArg Subtype.val h)
        trans (∏ e ∈ ({⟨ep₁ l.val, h1A⟩, ⟨ep₂ l.val, h2A⟩} : Finset A), g e l)
        · have hF : Finset.univ.filter (fun e : A => l.val ∈ inc e.val) =
              ({⟨ep₁ l.val, h1A⟩, ⟨ep₂ l.val, h2A⟩} : Finset A) := by
            ext e; simp [hSub e]
          rw [← hF]
          symm
          calc (∏ e ∈ Finset.univ.filter (fun e : A => l.val ∈ inc e.val), g e l)
              = ∏ e ∈ Finset.univ.filter (fun e : A => l.val ∈ inc e.val),
                  if l.val ∈ inc e.val then g e l else 1 :=
                Finset.prod_congr rfl (fun e he => by simp [(Finset.mem_filter.mp he).2])
            _ = ∏ e : A, if l.val ∈ inc e.val then g e l else 1 :=
                Finset.prod_subset (Finset.subset_univ _) (fun e _ he => by
                  have hn : l.val ∉ inc e.val := by simpa using he
                  simp [hn])
        · exact Finset.prod_pair hneSub

/-- **Core Contraction Identity for Degree-2 Realification:**
For any degree-2 hypergraph and any boundary-closed connected sub-network `(A, O)`,
`2^|A| * evalSubTN (realifyT T) A O x = 2^(|W| + 1) * Re (evalSubTNK ℂ T A O x.1 * openPhase' ...)`. -/
theorem evalSubTN_realifyT {E L : Type} [DecidableEq E] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    {inc : E → Finset L} {ep₁ ep₂ : L → E}
    (hDeg : IsDegTwo inc ep₁ ep₂)
    {A : Finset E} {O : Finset L}
    (hBnd : IsBoundaryClosed inc ep₁ ep₂ A O)
    (hConn : IsConnSub inc A O)
    (T : ∀ e : E, HNTensorK ℂ Dom (inc e))
    (x : LegAssign (LiftDom Dom) O) :
    ((2 : ℝ) ^ A.card) * evalSubTN inc (realifyT ep₁ T) A O x =
      ((2 : ℝ) ^ (((A.biUnion inc) \ O).card + 1)) *
        (evalSubTNK inc T A O (fun l => (x l).1) * openPhase' inc ep₁ A O x).re := by
  set W : Finset L := (A.biUnion inc) \ O with hW_def
  -- Work in `ℂ` via `Complex.ofReal_injective`
  apply Complex.ofReal_injective
  push_cast
  -- Expand LHS: `2^|A| * ∑ w, ∏ e : A, (Z e w).re = ∑ w, ∏ e : A, (2 * (Z e w).re)`
  unfold evalSubTN realifyT
  push_cast
  rw [Finset.mul_sum]
  have hL1 : ∀ w : LegAssign (LiftDom Dom) W,
      (2 : ℂ) ^ A.card *
        ∏ e : A, (↑(T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
          else (w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩).1) *
          ∏ l : inc e.val, legFactor ep₁ e.val l.val (if h : l.val ∈ O then (x ⟨l.val, h⟩).2
            else (w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩).2)).re : ℂ) =
      ∑ s : A → Bool,
        ∏ e : A, conjIf (s e)
          (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
            else (w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩).1) *
           ∏ l : inc e.val, legFactor ep₁ e.val l.val (if h : l.val ∈ O then (x ⟨l.val, h⟩).2
            else (w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩).2)) := by
    intro w
    have hcard : (2 : ℂ) ^ A.card = ∏ _e : A, (2 : ℂ) := by
      simp
    rw [hcard, ← Finset.prod_mul_distrib]
    trans (∏ e : A, ∑ b : Bool, conjIf b
      (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
        else (w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩).1) *
       ∏ l : inc e.val, legFactor ep₁ e.val l.val (if h : l.val ∈ O then (x ⟨l.val, h⟩).2
        else (w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩).2)))
    · apply Finset.prod_congr rfl; intro e _
      exact two_mul_re_eq_sum_conjIf _
    · rw [Fintype.prod_sum]
  trans (∑ w : LegAssign (LiftDom Dom) W,
      ∑ s : A → Bool,
        ∏ e : A, conjIf (s e)
          (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
            else (w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩).1) *
           ∏ l : inc e.val, legFactor ep₁ e.val l.val (if h : l.val ∈ O then (x ⟨l.val, h⟩).2
            else (w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩).2)))
  · apply Finset.sum_congr rfl; intro w _
    rw [← hL1 w]
    congr 1; apply Finset.prod_congr rfl; intro e _
    congr 2; congr 1
    · congr 1; funext l; by_cases h : l.val ∈ O <;> simp [h]
    · apply Finset.prod_congr rfl; intro l _; by_cases h : l.val ∈ O <;> simp [h]
  -- Split `w : LegAssign (LiftDom Dom) W` into `(j : LegAssign Dom W) × (a : W → Bool)`
  let eW : LegAssign (LiftDom Dom) W ≃ LegAssign Dom W × (W → Bool) :=
    { toFun := fun w => (fun l => (w l).1, fun l => (w l).2)
      invFun := fun p l => (p.1 l, p.2 l)
      left_inv := fun w => by funext l; exact Prod.eta (w l)
      right_inv := fun p => by cases p; rfl }
  have hEquivW :
      (∑ w : LegAssign (LiftDom Dom) W,
        ∑ s : A → Bool, ∏ e : A, conjIf (s e)
          (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
            else (w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩).1) *
           ∏ l : inc e.val, legFactor ep₁ e.val l.val (if h : l.val ∈ O then (x ⟨l.val, h⟩).2
            else (w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩).2))) =
      ∑ p : LegAssign Dom W × (W → Bool),
        ∑ s : A → Bool, ∏ e : A, conjIf (s e)
          (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
            else p.1 ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) *
           ∏ l : inc e.val, legFactor ep₁ e.val l.val
            (if h : l.val ∈ O then (x ⟨l.val, h⟩).2
             else p.2 ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) :=
    Fintype.sum_equiv eW _ _ (fun _ => rfl)
  rw [hEquivW, Fintype.sum_prod_type]
  -- Swap `∑ a` inside `∑ s` for each fixed `j`
  have hSwap : ∀ j : LegAssign Dom W,
      ∑ a : W → Bool, ∑ s : A → Bool,
        ∏ e : A, conjIf (s e)
          (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
            else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) *
           ∏ l : inc e.val, legFactor ep₁ e.val l.val
            (if h : l.val ∈ O then (x ⟨l.val, h⟩).2
             else a ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
      (2 : ℂ) ^ W.card * ∑ b : Bool, conjIf b
        ((∏ e : A, T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
            else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) *
         openPhase' inc ep₁ A O x) := by
    intro j
    rw [Finset.sum_comm]
    -- Factor out `T`-part and `openPhase'`-part, leaving ONLY the `W`-legs product for `∑ a`
    have hFactorS : ∀ s : A → Bool,
        ∑ a : W → Bool,
          ∏ e : A, conjIf (s e)
            (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
              else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) *
             ∏ l : inc e.val, legFactor ep₁ e.val l.val
              (if h : l.val ∈ O then (x ⟨l.val, h⟩).2
               else a ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
        (∏ e : A, conjIf (s e)
          (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
            else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) *
           ∏ l : inc e.val,
            if h : l.val ∈ O then legFactor ep₁ e.val l.val (x ⟨l.val, h⟩).2 else 1)) *
        ∏ l : W,
          (if s ⟨ep₁ l.val, (hBnd l.val l.2).1⟩ = s ⟨ep₂ l.val, (hBnd l.val l.2).2⟩
           then (2 : ℂ) else 0) := by
      intro s
      have hSplit : ∀ a : W → Bool,
          ∏ e : A, conjIf (s e)
            (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
              else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) *
             ∏ l : inc e.val, legFactor ep₁ e.val l.val
              (if h : l.val ∈ O then (x ⟨l.val, h⟩).2
               else a ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
          (∏ e : A, conjIf (s e)
            (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
              else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) *
             ∏ l : inc e.val,
              if h : l.val ∈ O then legFactor ep₁ e.val l.val (x ⟨l.val, h⟩).2 else 1)) *
          (∏ l : W,
            conjIf (s ⟨ep₁ l.val, (hBnd l.val l.2).1⟩) (wBit (a l) * fBit (a l)) *
            conjIf (s ⟨ep₂ l.val, (hBnd l.val l.2).2⟩) (fBit (a l))) := by
        intro a
        -- Split each `e`'s leg product into `O`-part and `W`-part
        have hPerE : ∀ e : A,
            conjIf (s e)
              (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
                else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) *
               ∏ l : inc e.val, legFactor ep₁ e.val l.val
                (if h : l.val ∈ O then (x ⟨l.val, h⟩).2
                 else a ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
            conjIf (s e)
              (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
                else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) *
               ∏ l : inc e.val,
                if h : l.val ∈ O then legFactor ep₁ e.val l.val (x ⟨l.val, h⟩).2 else 1) *
            ∏ l : inc e.val,
              if h : l.val ∈ O then (1 : ℂ)
              else conjIf (s e) (legFactor ep₁ e.val l.val
                (a ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) := by
          intro e
          rw [conjIf_mul, conjIf_mul, conjIf_prod, conjIf_prod, mul_assoc]
          congr 1
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl; intro l _
          by_cases h : l.val ∈ O
          · simp [h]
          · simp [h, conjIf]
        rw [Finset.prod_congr rfl (fun e _ => hPerE e), Finset.prod_mul_distrib]
        congr 1
        have hReidx := prod_inc_W_eq_prod_endpoints hDeg hBnd
          (fun (e : A) (l : W) => conjIf (s e) (legFactor ep₁ e.val l.val (a l)))
        rw [hReidx]
        apply Finset.prod_congr rfl; intro l _
        have hne := (hDeg l.val).1
        simp [legFactor, hne.symm]
      calc (∑ a : W → Bool,
            ∏ e : A, conjIf (s e)
              (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
                else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) *
               ∏ l : inc e.val, legFactor ep₁ e.val l.val
                (if h : l.val ∈ O then (x ⟨l.val, h⟩).2
                 else a ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)))
          = ∑ a : W → Bool,
              (∏ e : A, conjIf (s e)
                (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
                  else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) *
                 ∏ l : inc e.val,
                  if h : l.val ∈ O then legFactor ep₁ e.val l.val (x ⟨l.val, h⟩).2 else 1)) *
              (∏ l : W,
                conjIf (s ⟨ep₁ l.val, (hBnd l.val l.2).1⟩) (wBit (a l) * fBit (a l)) *
                conjIf (s ⟨ep₂ l.val, (hBnd l.val l.2).2⟩) (fBit (a l))) :=
            Finset.sum_congr rfl (fun a _ => hSplit a)
        _ = (∏ e : A, conjIf (s e)
              (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
                else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) *
               ∏ l : inc e.val,
                if h : l.val ∈ O then legFactor ep₁ e.val l.val (x ⟨l.val, h⟩).2 else 1)) *
            ∑ a : W → Bool, ∏ l : W,
              conjIf (s ⟨ep₁ l.val, (hBnd l.val l.2).1⟩) (wBit (a l) * fBit (a l)) *
              conjIf (s ⟨ep₂ l.val, (hBnd l.val l.2).2⟩) (fBit (a l)) := by
            rw [← Finset.mul_sum]
        _ = (∏ e : A, conjIf (s e)
              (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
                else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) *
               ∏ l : inc e.val,
                if h : l.val ∈ O then legFactor ep₁ e.val l.val (x ⟨l.val, h⟩).2 else 1)) *
            ∏ l : W,
              (if s ⟨ep₁ l.val, (hBnd l.val l.2).1⟩ = s ⟨ep₂ l.val, (hBnd l.val l.2).2⟩
               then (2 : ℂ) else 0) := by
            congr 1
            trans (∏ l : W, ∑ b : Bool,
                conjIf (s ⟨ep₁ l.val, (hBnd l.val l.2).1⟩) (wBit b * fBit b) *
                conjIf (s ⟨ep₂ l.val, (hBnd l.val l.2).2⟩) (fBit b))
            · let F : W → Bool → ℂ := fun l b =>
                conjIf (s ⟨ep₁ l.val, (hBnd l.val l.2).1⟩) (wBit b * fBit b) *
                conjIf (s ⟨ep₂ l.val, (hBnd l.val l.2).2⟩) (fBit b)
              exact (Fintype.prod_sum F).symm
            · exact Finset.prod_congr rfl (fun l _ => edge_orthog _ _)
    simp_rw [hFactorS]
    -- Only constant `s ≡ false` and `s ≡ true` survive!
    let sF : A → Bool := fun _ => false
    let sT : A → Bool := fun _ => true
    have hFT : sF ≠ sT := by
      obtain ⟨⟨e₀, he₀⟩, _⟩ := hConn
      intro h
      have := congrFun h ⟨e₀, he₀⟩
      simp [sF, sT] at this
    have hZeroOther : ∀ s : A → Bool, s ∉ ({sF, sT} : Finset (A → Bool)) →
        (∏ e : A, conjIf (s e)
          (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
            else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) *
           ∏ l : inc e.val,
            if h : l.val ∈ O then legFactor ep₁ e.val l.val (x ⟨l.val, h⟩).2 else 1)) *
        (∏ l : W,
          (if s ⟨ep₁ l.val, (hBnd l.val l.2).1⟩ = s ⟨ep₂ l.val, (hBnd l.val l.2).2⟩
           then (2 : ℂ) else 0)) = 0 := by
      intro s hs
      have hNotAll : ¬ ∀ l : W, s ⟨ep₁ l.val, (hBnd l.val l.2).1⟩ = s ⟨ep₂ l.val, (hBnd l.val l.2).2⟩ := by
        intro hall
        have hAg : ∀ l ∈ W, ∀ u : A, ∀ v : A, l ∈ inc u.val → l ∈ inc v.val → s u = s v := by
          intro l hl u v hu hv
          have h1 := (hDeg l).2 u.val |>.mp hu
          have h2 := (hDeg l).2 v.val |>.mp hv
          have heq := hall ⟨l, hl⟩
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · have : u = v := Subtype.ext (h1.trans h2.symm); rw [this]
          · have hu' : u = ⟨ep₁ l, (hBnd l hl).1⟩ := Subtype.ext h1
            have hv' : v = ⟨ep₂ l, (hBnd l hl).2⟩ := Subtype.ext h2
            rw [hu', hv', heq]
          · have hu' : u = ⟨ep₂ l, (hBnd l hl).2⟩ := Subtype.ext h1
            have hv' : v = ⟨ep₁ l, (hBnd l hl).1⟩ := Subtype.ext h2
            rw [hu', hv', ← heq]
          · have : u = v := Subtype.ext (h1.trans h2.symm); rw [this]
        rcases constant_of_edge_agree hConn s hAg with hf | ht
        · exact hs (Finset.mem_insert_self _ _ |> fun h => by
            convert h; funext e; exact hf e)
        · exact hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _) |> fun h => by
            convert h; funext e; exact ht e)
      push Not at hNotAll
      obtain ⟨l₀, hl₀⟩ := hNotAll
      have hprod0 : (∏ l : W,
          (if s ⟨ep₁ l.val, (hBnd l.val l.2).1⟩ = s ⟨ep₂ l.val, (hBnd l.val l.2).2⟩
           then (2 : ℂ) else 0)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ l₀) (by simp [hl₀])
      rw [hprod0, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ ({sF, sT} : Finset (A → Bool)))
      (fun s _ hs => hZeroOther s hs)]
    rw [Finset.sum_pair hFT, Fintype.sum_bool, add_comm]
    have hEvalConst : ∀ b : Bool,
        (∏ e : A, conjIf b
          (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
            else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) *
           ∏ l : inc e.val,
            if h : l.val ∈ O then legFactor ep₁ e.val l.val (x ⟨l.val, h⟩).2 else 1)) *
        (∏ _l : W, (2 : ℂ)) =
        (2 : ℂ) ^ W.card * conjIf b
          ((∏ e : A, T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
            else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) *
           openPhase' inc ep₁ A O x) := by
      intro b
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, mul_comm, conjIf_mul, conjIf_prod]
      congr 1
      unfold openPhase'
      rw [conjIf_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro e _
      rw [conjIf_mul]
    have hF' : (∏ e : A, conjIf (sF e)
        (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
          else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) *
         ∏ l : inc e.val,
          if h : l.val ∈ O then legFactor ep₁ e.val l.val (x ⟨l.val, h⟩).2 else 1)) *
        (∏ l : W, (if sF ⟨ep₁ l.val, (hBnd l.val l.2).1⟩ = sF ⟨ep₂ l.val, (hBnd l.val l.2).2⟩
          then (2 : ℂ) else 0)) =
      (2 : ℂ) ^ W.card * conjIf false
        ((∏ e : A, T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
          else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) *
         openPhase' inc ep₁ A O x) := by
      simpa [sF] using hEvalConst false
    have hT' : (∏ e : A, conjIf (sT e)
        (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
          else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) *
         ∏ l : inc e.val,
          if h : l.val ∈ O then legFactor ep₁ e.val l.val (x ⟨l.val, h⟩).2 else 1)) *
        (∏ l : W, (if sT ⟨ep₁ l.val, (hBnd l.val l.2).1⟩ = sT ⟨ep₂ l.val, (hBnd l.val l.2).2⟩
          then (2 : ℂ) else 0)) =
      (2 : ℂ) ^ W.card * conjIf true
        ((∏ e : A, T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
          else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) *
         openPhase' inc ep₁ A O x) := by
      simpa [sT] using hEvalConst true
    rw [hF', hT', ← mul_add]
  simp_rw [hSwap, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hSumB : ∑ b : Bool, ∑ j : LegAssign Dom W, conjIf b
      ((∏ e : A, T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
        else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) *
       openPhase' inc ep₁ A O x) =
      2 * ((evalSubTNK inc T A O (fun l => (x l).1) * openPhase' inc ep₁ A O x).re : ℂ) := by
    have h2 := two_mul_re_eq_sum_conjIf
      (evalSubTNK inc T A O (fun l => (x l).1) * openPhase' inc ep₁ A O x)
    rw [h2]
    apply Finset.sum_congr rfl; intro b _
    unfold evalSubTNK
    rw [Finset.sum_mul]
    cases b <;> (simp [conjIf]; rfl)
  rw [hSumB, pow_succ, mul_assoc]

/-- Scaling one factor block `e₀` by `Complex.I` scales `evalSubTNK` by `I` if `e₀ ∈ A` and leaves
it unchanged if `e₀ ∉ A`. -/
noncomputable def rotOne {E L : Type} [DecidableEq E] {Dom : L → Type} {inc : E → Finset L}
    (e₀ : E) (T : ∀ e : E, HNTensorK ℂ Dom (inc e)) :
    ∀ e : E, HNTensorK ℂ Dom (inc e) :=
  fun e x => (if e = e₀ then Complex.I else 1) * T e x

lemma evalSubTNK_rotOne {E L : Type} [DecidableEq E] [DecidableEq L] {Dom : L → Type}
    [∀ l, Fintype (Dom l)] {inc : E → Finset L}
    (e₀ : E) (T : ∀ e : E, HNTensorK ℂ Dom (inc e)) (A : Finset E) (O : Finset L)
    (x : LegAssign Dom O) :
    evalSubTNK inc (rotOne e₀ T) A O x =
      (if e₀ ∈ A then Complex.I else 1) * evalSubTNK inc T A O x := by
  unfold evalSubTNK rotOne
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro w _
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_coe_sort A (fun e => if e = e₀ then Complex.I else 1)]
  by_cases h : e₀ ∈ A
  · simp [h]
  · simp only [h, ↓reduceIte]
    exact Finset.prod_eq_one (fun e he => by simp [show e ≠ e₀ from fun heq => h (heq ▸ he)])

/-- **Headline Theorem 1 (Degree-2 Connected-Premise Realification):**
On every degree-2 hypergraph whose premises are boundary-closed and connected and whose full graph
is connected, real tensor-network entailment coincides with complex tensor-network entailment! -/
theorem degree2_hyperTNEntails_iff_complex {E L : Type} [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {ep₁ ep₂ : L → E}
    (hDeg : IsDegTwo inc ep₁ ep₂)
    {Prem : Finset (Finset E × Finset L)}
    (hPremBnd : ∀ p ∈ Prem, IsBoundaryClosed inc ep₁ ep₂ p.1 p.2)
    (hPremConn : ∀ p ∈ Prem, IsConnSub inc p.1 p.2)
    (hFullConn : IsConnSub inc Finset.univ ∅) :
    HyperTNEntails inc Prem ↔ HyperTNEntailsK ℂ inc Prem := by
  constructor
  · -- Real entailment → Complex entailment (contrapositive via `realifyT`)
    intro hReal Dom _ _ T₁ T₂ hPremC
    funext x₀
    by_contra hne
    -- Rotate by `I` at some `e₀ ∈ E` if `Re(v₁) = Re(v₂)`
    obtain ⟨e₀, _⟩ := hFullConn.1
    have hExRe : ∃ (S₁ S₂ : ∀ e : E, HNTensorK ℂ Dom (inc e)),
        (∀ p ∈ Prem, evalSubTNK inc S₁ p.1 p.2 = evalSubTNK inc S₂ p.1 p.2) ∧
        (evalFullTNK inc S₁ ∅ x₀).re ≠ (evalFullTNK inc S₂ ∅ x₀).re := by
      by_cases hre : (evalFullTNK inc T₁ ∅ x₀).re ≠ (evalFullTNK inc T₂ ∅ x₀).re
      · exact ⟨T₁, T₂, hPremC, hre⟩
      · push Not at hre
        have him : (evalFullTNK inc T₁ ∅ x₀).im ≠ (evalFullTNK inc T₂ ∅ x₀).im := by
          intro him; exact hne (Complex.ext hre him)
        refine ⟨rotOne e₀ T₁, rotOne e₀ T₂, ?_, ?_⟩
        · intro p hp; funext y
          rw [evalSubTNK_rotOne, evalSubTNK_rotOne, hPremC p hp]
        · unfold evalFullTNK
          rw [evalSubTNK_rotOne, evalSubTNK_rotOne]
          simp only [Finset.mem_univ, ↓reduceIte, Complex.I_mul_re]
          intro hneg; exact him (neg_inj.mp hneg)
    obtain ⟨S₁, S₂, hPremS, hReNe⟩ := hExRe
    have hRealPrem : ∀ p ∈ Prem,
        evalSubTN inc (realifyT ep₁ S₁) p.1 p.2 = evalSubTN inc (realifyT ep₁ S₂) p.1 p.2 := by
      intro p hp; funext y
      have h1 := evalSubTN_realifyT hDeg (hPremBnd p hp) (hPremConn p hp) S₁ y
      have h2 := evalSubTN_realifyT hDeg (hPremBnd p hp) (hPremConn p hp) S₂ y
      have hpow : ((2 : ℝ) ^ p.1.card) ≠ 0 := pow_ne_zero _ two_ne_zero
      have hS := congrFun (hPremS p hp) (fun l => (y l).1)
      rw [hS] at h1
      exact mul_left_cancel₀ hpow (h1.trans h2.symm)
    have hRealFull := hReal (LiftDom Dom) (realifyT ep₁ S₁) (realifyT ep₁ S₂) hRealPrem
    have hFullBnd : IsBoundaryClosed inc ep₁ ep₂ Finset.univ ∅ :=
      fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    let xLift : LegAssign (LiftDom Dom) ∅ := emptyLegAssign
    have hxEq : (fun l => (xLift l).1) = x₀ := by
      funext l; exact False.elim (Finset.notMem_empty l.val l.2)
    have hOpen1 : openPhase' inc ep₁ Finset.univ ∅ xLift = 1 := by
      unfold openPhase'
      apply Finset.prod_eq_one; intro e _
      apply Finset.prod_eq_one; intro l _
      simp
    have hF1 := evalSubTN_realifyT hDeg hFullBnd hFullConn S₁ xLift
    have hF2 := evalSubTN_realifyT hDeg hFullBnd hFullConn S₂ xLift
    have hEqLift := congrFun hRealFull xLift
    unfold evalFullTN at hEqLift
    rw [hEqLift, hOpen1, mul_one, hxEq] at hF1
    rw [hOpen1, mul_one, hxEq] at hF2
    have hpow2 : ((2 : ℝ) ^ (((Finset.univ.biUnion inc) \ ∅).card + 1)) ≠ 0 :=
      pow_ne_zero _ two_ne_zero
    exact hReNe (mul_left_cancel₀ hpow2 (hF1.symm.trans hF2))
  · -- Complex entailment → Real entailment (embed `ℝ ↪ ℂ` via `Complex.ofReal`)
    intro hComp Dom _ _ T₁ T₂ hPremR
    let liftC : (∀ e : E, HNTensor Dom (inc e)) → (∀ e : E, HNTensorK ℂ Dom (inc e)) :=
      fun T e x => (T e x : ℂ)
    have hEvalC : ∀ (T : ∀ e : E, HNTensor Dom (inc e)) (A : Finset E) (O : Finset L)
        (x : LegAssign Dom O),
        evalSubTNK inc (liftC T) A O x = (evalSubTN inc T A O x : ℂ) := by
      intro T A O x
      unfold evalSubTNK evalSubTN liftC
      push_cast; rfl
    have hPremC : ∀ p ∈ Prem,
        evalSubTNK inc (liftC T₁) p.1 p.2 = evalSubTNK inc (liftC T₂) p.1 p.2 := by
      intro p hp; funext x
      rw [hEvalC, hEvalC, hPremR p hp]
    have hFullC := hComp Dom (liftC T₁) (liftC T₂) hPremC
    funext x
    have hx := congrFun hFullC x
    unfold evalFullTNK at hx
    rw [hEvalC, hEvalC] at hx
    exact Complex.ofReal_injective hx

end Degree2Realification

/-! ## Part 2: 10-Vertex `CarrierClean` `K₄` Markovian DAG (`d = 1` vs. `d = 2` Phase Transition) -/

section K4Witness

/-- The 6 edges of `K₄` indexed by `Fin 6`: `(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)`. -/
def k4Ep₁ : Fin 6 → Fin 4
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | 5 => 2

def k4Ep₂ : Fin 6 → Fin 4
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 2 | 4 => 3 | 5 => 3

/-- Incidence of `K₄`: each vertex `e : Fin 4` touches its 3 incident edges. -/
def k4Inc (e : Fin 4) : Finset (Fin 6) :=
  Finset.univ.filter (fun l => e = k4Ep₁ l ∨ e = k4Ep₂ l)

lemma k4_isDegTwo : IsDegTwo k4Inc k4Ep₁ k4Ep₂ := by
  intro l
  constructor
  · fin_cases l <;> decide
  · intro e; simp [k4Inc]

/-- The 4 connected-triple premises of `K₄`: omitting vertex `k`, leaving its 3 incident edges open. -/
def k4Prem : Finset (Finset (Fin 4) × Finset (Fin 6)) :=
  {({1, 2, 3}, {0, 1, 2}),
   ({0, 2, 3}, {0, 3, 4}),
   ({0, 1, 3}, {1, 3, 5}),
   ({0, 1, 2}, {2, 4, 5})}

lemma k4_premBnd : ∀ p ∈ k4Prem, IsBoundaryClosed k4Inc k4Ep₁ k4Ep₂ p.1 p.2 := by
  intro p hp
  simp only [k4Prem, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    (intro l hl; fin_cases l <;> simp [k4Inc, k4Ep₁, k4Ep₂] at hl ⊢)

private lemma k4_exists_edge (u v : Fin 4) (h : u ≠ v) :
    ∃ l : Fin 6, l ∈ k4Inc u ∧ l ∈ k4Inc v := by
  fin_cases u <;> fin_cases v
  all_goals first
    | exact absurd rfl h
    | exact ⟨0, by decide, by decide⟩
    | exact ⟨1, by decide, by decide⟩
    | exact ⟨2, by decide, by decide⟩
    | exact ⟨3, by decide, by decide⟩
    | exact ⟨4, by decide, by decide⟩
    | exact ⟨5, by decide, by decide⟩

lemma k4_premConn : ∀ p ∈ k4Prem, IsConnSub k4Inc p.1 p.2 := by
  intro p hp
  have hTri : ∀ (A : Finset (Fin 4)) (O : Finset (Fin 6)) (e₀ : Fin 4),
      e₀ ∈ A →
      (∀ l : Fin 6, k4Ep₁ l ∈ A → k4Ep₂ l ∈ A → l ∉ O) →
      IsConnSub k4Inc A O := by
    intro A O e₀ he₀ hInt
    refine ⟨⟨e₀, he₀⟩, fun u hu v hv => ?_⟩
    by_cases huv : u = v
    · subst huv; exact Relation.ReflTransGen.refl
    · obtain ⟨l, hlu, hlv⟩ := k4_exists_edge u v huv
      have hlO : l ∉ O := by
        have h1 : k4Ep₁ l = u ∨ k4Ep₁ l = v := by
          have := (k4_isDegTwo l).2 u |>.mp hlu
          have := (k4_isDegTwo l).2 v |>.mp hlv
          have hne := (k4_isDegTwo l).1
          rcases ‹u = k4Ep₁ l ∨ u = k4Ep₂ l› with rfl | rfl <;>
            rcases ‹v = k4Ep₁ l ∨ v = k4Ep₂ l› with h' | h'
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inr h'.symm
          · exact absurd h'.symm huv
        have h2 : k4Ep₂ l = u ∨ k4Ep₂ l = v := by
          have := (k4_isDegTwo l).2 u |>.mp hlu
          have := (k4_isDegTwo l).2 v |>.mp hlv
          rcases ‹u = k4Ep₁ l ∨ u = k4Ep₂ l› with rfl | rfl <;>
            rcases ‹v = k4Ep₁ l ∨ v = k4Ep₂ l› with h' | h'
          · exact absurd h'.symm huv
          · exact Or.inr h'.symm
          · exact Or.inl rfl
          · exact Or.inl rfl
        exact hInt l (h1.elim (· ▸ hu) (· ▸ hv)) (h2.elim (· ▸ hu) (· ▸ hv))
      exact Relation.ReflTransGen.single
        ⟨hu, hv, l, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u, hu, hlu⟩, hlO⟩, hlu, hlv⟩
  simp only [k4Prem, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact hTri _ _ 1 (by decide) (by intro l h1 h2; fin_cases l <;> simp [k4Ep₁, k4Ep₂] at h1 h2 ⊢)
  · exact hTri _ _ 0 (by decide) (by intro l h1 h2; fin_cases l <;> simp [k4Ep₁, k4Ep₂] at h1 h2 ⊢)
  · exact hTri _ _ 0 (by decide) (by intro l h1 h2; fin_cases l <;> simp [k4Ep₁, k4Ep₂] at h1 h2 ⊢)
  · exact hTri _ _ 0 (by decide) (by intro l h1 h2; fin_cases l <;> simp [k4Ep₁, k4Ep₂] at h1 h2 ⊢)

lemma k4_fullConn : IsConnSub k4Inc (Finset.univ : Finset (Fin 4)) ∅ := by
  refine ⟨⟨0, Finset.mem_univ _⟩, fun u _ v _ => ?_⟩
  by_cases huv : u = v
  · subst huv; exact Relation.ReflTransGen.refl
  · obtain ⟨l, hlu, hlv⟩ := k4_exists_edge u v huv
    exact Relation.ReflTransGen.single
      ⟨Finset.mem_univ u, Finset.mem_univ v, l,
        Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, hlu⟩,
          Finset.notMem_empty l⟩, hlu, hlv⟩

/-- Over `ℂ` at `d = 1`, `K₄` has the `1` vs `ζ₃` twin, hence `¬ HyperTNEntailsK ℂ k4Inc k4Prem`. -/
theorem k4_not_hyperTNEntailsK_complex : ¬ HyperTNEntailsK ℂ k4Inc k4Prem := by
  intro hEnt
  obtain ⟨ζ, hζ3, hζne⟩ := exists_complex_cube_root
  let Dom : Fin 6 → Type := fun _ => Unit
  let T₁ : ∀ e : Fin 4, HNTensorK ℂ Dom (k4Inc e) := fun _ _ => 1
  let T₂ : ∀ e : Fin 4, HNTensorK ℂ Dom (k4Inc e) := fun _ _ => ζ
  have hSubConst : ∀ (c : ℂ) (A : Finset (Fin 4)) (O : Finset (Fin 6)) (x : LegAssign Dom O),
      evalSubTNK k4Inc (fun _ _ => c) A O x = c ^ A.card := by
    intro c A O x
    unfold evalSubTNK
    have hu : (Finset.univ : Finset (LegAssign Dom ((A.biUnion k4Inc) \ O))) =
        {fun _ => ()} := by
      ext w; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext l; exact Subsingleton.elim _ _
    rw [hu, Finset.sum_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  have hPrem : ∀ p ∈ k4Prem, evalSubTNK k4Inc T₁ p.1 p.2 = evalSubTNK k4Inc T₂ p.1 p.2 := by
    intro p hp; funext x
    rw [hSubConst 1, hSubConst ζ]
    have hcard : p.1.card = 3 := by
      simp only [k4Prem, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> decide
    rw [hcard, one_pow, hζ3]
  have hFull := congrFun (hEnt Dom T₁ T₂ hPrem) emptyLegAssign
  unfold evalFullTNK at hFull
  rw [hSubConst 1, hSubConst ζ] at hFull
  have h4 : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
  rw [h4, one_pow] at hFull
  have hζ4 : ζ ^ 4 = ζ := by calc ζ ^ 4 = ζ ^ 3 * ζ := by ring
    _ = 1 * ζ := by rw [hζ3]
    _ = ζ := one_mul ζ
  rw [hζ4] at hFull
  exact hζne hFull.symm

/-- Hence `K₄` is NOT real-entailed (`¬ HyperTNEntails k4Inc k4Prem`), refuted at `d = 2`! -/
theorem k4_not_hyperTNEntails : ¬ HyperTNEntails k4Inc k4Prem := by
  rw [degree2_hyperTNEntails_iff_complex k4_isDegTwo k4_premBnd k4_premConn k4_fullConn]
  exact k4_not_hyperTNEntailsK_complex

/-- **10-Vertex Bipartite Markovian DAG `G_K4`:**
Vertices `0..5` are the 6 edge-anchors `v_{ij}` (roots), vertices `6..9` are the 4 block-sinks `w_0..w_3`.
Directed edges: `l → (6 + ep₁ l)` and `l → (6 + ep₂ l)`. -/
def k4Dir (u v : Fin 10) : Prop :=
  ∃ hu : u.val < 6, 6 ≤ v.val ∧
    (v.val - 6 = (k4Ep₁ ⟨u.val, hu⟩).val ∨ v.val - 6 = (k4Ep₂ ⟨u.val, hu⟩).val)

instance : DecidableRel k4Dir := fun u v => by
  unfold k4Dir
  by_cases h1 : u.val < 6
  · by_cases h2 : 6 ≤ v.val
    · by_cases h3 : v.val - 6 = (k4Ep₁ ⟨u.val, h1⟩).val ∨ v.val - 6 = (k4Ep₂ ⟨u.val, h1⟩).val
      · exact isTrue ⟨h1, h2, h3⟩
      · exact isFalse (fun ⟨_, _, h⟩ => h3 h)
    · exact isFalse (fun ⟨_, h, _⟩ => h2 h)
  · exact isFalse (fun ⟨h, _, _⟩ => h1 h)

lemma k4Dir_acyclic : ∀ v : Fin 10, ¬ Relation.TransGen k4Dir v v := by
  intro v h
  have hlt : ∀ a b : Fin 10, Relation.TransGen k4Dir a b → a.val < b.val := by
    intro a b hab
    induction hab with
    | single h1 => obtain ⟨hu, hv, _⟩ := h1; exact Nat.lt_of_lt_of_le hu hv
    | tail _ h2 ih => obtain ⟨hu, hv, _⟩ := h2; exact Nat.lt_trans ih (Nat.lt_of_lt_of_le hu hv)
  exact Nat.lt_irrefl v.val (hlt v v h)

def G_K4 : SemiMarkovianGraph (Fin 10) Empty where
  dir := k4Dir
  decDir := inferInstance
  acyclic := k4Dir_acyclic
  uChild₁ u := u.elim
  uChild₂ u := u.elim
  uChild_ne u := u.elim

/-- Target observed set `X_K4 = {6, 7, 8, 9}` (all 4 block-sinks). -/
def X_K4 : Finset (Fin 10) := {6, 7, 8, 9}

/-- The 4 `CarrierClean` connected-triple partial-scope premises `𝒟_K4` on `G_K4`. -/
def 𝒟_K4 : Finset (Finset (Fin 10) × Finset (Fin 10)) :=
  {({7, 8, 9}, {0, 1, 2, 6}),
   ({6, 8, 9}, {0, 3, 4, 7}),
   ({6, 7, 9}, {1, 3, 5, 8}),
   ({6, 7, 8}, {2, 4, 5, 9})}

lemma gK4_target_carrierValid :
    CarrierValid G_K4 X_K4 (Finset.univ \ ∅) (Finset.univ \ ∅) := by
  refine ⟨Finset.Subset.rfl, ?_, ?_⟩
  · intro w hw hch
    have hw' : w.val < 6 := by
      simp only [Finset.sdiff_empty, Finset.mem_sdiff, Finset.mem_univ, true_and, X_K4,
        Finset.mem_insert, Finset.mem_singleton] at hw
      omega
    let c : Fin 10 := ⟨6 + (k4Ep₁ ⟨w.val, hw'⟩).val, by omega⟩
    have hc : c ∈ G_K4.ch w := by
      simp only [SemiMarkovianGraph.ch, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hw', by simp [c], Or.inl (by simp [c])⟩
    rw [hch] at hc
    exact absurd hc (Finset.notMem_empty c)
  · intro w _ c _
    simp

lemma gK4_premises_carrierClean :
    ∀ p ∈ 𝒟_K4, CarrierClean G_K4 p.1 (Finset.univ \ p.2) := by
  intro p hp A hVal
  have hSub := hVal.1
  have hEdge := hVal.2.2
  simp only [𝒟_K4, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · -- P = {3, 4, 5, 7, 8, 9}, X = {7, 8, 9}; edges: 3→{7,8}, 4→{7,9}, 5→{8,9}
    have h37 : (3 : Fin 10) ∈ A ↔ (7 : Fin 10) ∈ A := hEdge 3 (by decide) 7 (by decide)
    have h38 : (3 : Fin 10) ∈ A ↔ (8 : Fin 10) ∈ A := hEdge 3 (by decide) 8 (by decide)
    have h47 : (4 : Fin 10) ∈ A ↔ (7 : Fin 10) ∈ A := hEdge 4 (by decide) 7 (by decide)
    have h49 : (4 : Fin 10) ∈ A ↔ (9 : Fin 10) ∈ A := hEdge 4 (by decide) 9 (by decide)
    have h58 : (5 : Fin 10) ∈ A ↔ (8 : Fin 10) ∈ A := hEdge 5 (by decide) 8 (by decide)
    by_cases h7 : (7 : Fin 10) ∈ A
    · right; ext v; constructor
      · intro hv; exact hSub hv
      · intro hv; fin_cases v <;> simp at hv ⊢ <;> tauto
    · left; ext v; simp only [Finset.notMem_empty, iff_false]
      intro hv; have hvP := hSub hv; fin_cases v <;> simp at hvP ⊢ <;> tauto
  · -- P = {1, 2, 5, 6, 8, 9}, X = {6, 8, 9}; edges: 1→{6,8}, 2→{6,9}, 5→{8,9}
    have h16 : (1 : Fin 10) ∈ A ↔ (6 : Fin 10) ∈ A := hEdge 1 (by decide) 6 (by decide)
    have h18 : (1 : Fin 10) ∈ A ↔ (8 : Fin 10) ∈ A := hEdge 1 (by decide) 8 (by decide)
    have h26 : (2 : Fin 10) ∈ A ↔ (6 : Fin 10) ∈ A := hEdge 2 (by decide) 6 (by decide)
    have h29 : (2 : Fin 10) ∈ A ↔ (9 : Fin 10) ∈ A := hEdge 2 (by decide) 9 (by decide)
    have h58 : (5 : Fin 10) ∈ A ↔ (8 : Fin 10) ∈ A := hEdge 5 (by decide) 8 (by decide)
    by_cases h6 : (6 : Fin 10) ∈ A
    · right; ext v; constructor
      · intro hv; exact hSub hv
      · intro hv; fin_cases v <;> simp at hv ⊢ <;> tauto
    · left; ext v; simp only [Finset.notMem_empty, iff_false]
      intro hv; have hvP := hSub hv; fin_cases v <;> simp at hvP ⊢ <;> tauto
  · -- P = {0, 2, 4, 6, 7, 9}, X = {6, 7, 9}; edges: 0→{6,7}, 2→{6,9}, 4→{7,9}
    have h06 : (0 : Fin 10) ∈ A ↔ (6 : Fin 10) ∈ A := hEdge 0 (by decide) 6 (by decide)
    have h07 : (0 : Fin 10) ∈ A ↔ (7 : Fin 10) ∈ A := hEdge 0 (by decide) 7 (by decide)
    have h26 : (2 : Fin 10) ∈ A ↔ (6 : Fin 10) ∈ A := hEdge 2 (by decide) 6 (by decide)
    have h29 : (2 : Fin 10) ∈ A ↔ (9 : Fin 10) ∈ A := hEdge 2 (by decide) 9 (by decide)
    have h47 : (4 : Fin 10) ∈ A ↔ (7 : Fin 10) ∈ A := hEdge 4 (by decide) 7 (by decide)
    by_cases h6 : (6 : Fin 10) ∈ A
    · right; ext v; constructor
      · intro hv; exact hSub hv
      · intro hv; fin_cases v <;> simp at hv ⊢ <;> tauto
    · left; ext v; simp only [Finset.notMem_empty, iff_false]
      intro hv; have hvP := hSub hv; fin_cases v <;> simp at hvP ⊢ <;> tauto
  · -- P = {0, 1, 3, 6, 7, 8}, X = {6, 7, 8}; edges: 0→{6,7}, 1→{6,8}, 3→{7,8}
    have h06 : (0 : Fin 10) ∈ A ↔ (6 : Fin 10) ∈ A := hEdge 0 (by decide) 6 (by decide)
    have h07 : (0 : Fin 10) ∈ A ↔ (7 : Fin 10) ∈ A := hEdge 0 (by decide) 7 (by decide)
    have h16 : (1 : Fin 10) ∈ A ↔ (6 : Fin 10) ∈ A := hEdge 1 (by decide) 6 (by decide)
    have h18 : (1 : Fin 10) ∈ A ↔ (8 : Fin 10) ∈ A := hEdge 1 (by decide) 8 (by decide)
    have h37 : (3 : Fin 10) ∈ A ↔ (7 : Fin 10) ∈ A := hEdge 3 (by decide) 7 (by decide)
    by_cases h6 : (6 : Fin 10) ∈ A
    · right; ext v; constructor
      · intro hv; exact hSub hv
      · intro hv; fin_cases v <;> simp at hv ⊢ <;> tauto
    · left; ext v; simp only [Finset.notMem_empty, iff_false]
      intro hv; have hvP := hSub hv; fin_cases v <;> simp at hvP ⊢ <;> tauto

/-- **Headline Theorem 2a (Positive at `d = 1` on edge-anchors):**
For EVERY finite observation domain `D` on `G_K4` whose 6 edge-anchors `0..5` have cardinality `1`
(and arbitrary finite sink domains `6..9`), `PGIdentifiableOn G_K4 D 𝒟_K4 X_K4 ∅` holds! -/
theorem gK4_PGIdentifiableOn_edgeCardOne (D : ObsDomain (Fin 10))
    (hEdge1 : ∀ i : Fin 6, Fintype.card (D.Dom ⟨i.val, by omega⟩) = 1) :
    PGIdentifiableOn G_K4 D 𝒟_K4 X_K4 ∅ := by
  have hSub6 : ∀ i : Fin 6, Subsingleton (D.Dom ⟨i.val, by omega⟩) :=
    fun i => Fintype.card_le_one_iff_subsingleton.mp (le_of_eq (hEdge1 i))
  -- On any positive model of `G_K4` with `|D(0..5)| = 1`, `QXY` on a subset of `{6..9}` is just
  -- the product of `pV` at those sinks!
  have hEdgeP1 : ∀ (M : CausalModel G_K4 D) (i : Fin 6) (o : ObsAssign D),
      M.pV ⟨i.val, by omega⟩ o (fun u : Empty => u.elim) = 1 := by
    intro M i o
    let v : Fin 10 := ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩
    have hsum := M.pV_sum_one v o (fun u : Empty => u.elim)
    have huniq : (Finset.univ : Finset (D.Dom v)) = {o v} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun x _ => (hSub6 i).elim x _⟩
    rw [huniq, Finset.sum_singleton, Function.update_eq_self] at hsum
    exact hsum
  have hAgreeAll : ∀ (X Y : Finset (Fin 10)) (o : ObsAssign D),
      (∀ v : Fin 10, 6 ≤ v.val → v ∈ X ∪ Y) →
      Finset.univ.filter (fun o' : ObsAssign D => AgreeOn (X ∪ Y) o' o) = {o} := by
    intro X Y o hcov
    ext o'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hag; funext v
      by_cases hv : 6 ≤ v.val
      · exact hag v (hcov v hv)
      · exact (hSub6 ⟨v.val, by omega⟩).elim (o' v) (o v)
    · rintro rfl; intro v _; rfl
  have hQXY_prod : ∀ (M : CausalModel G_K4 D) (X Y : Finset (Fin 10)) (o : ObsAssign D),
      (∀ v : Fin 10, 6 ≤ v.val → v ∈ X ∪ Y) →
      (∀ v ∈ X, 6 ≤ v.val) →
      Disjoint X Y →
      (∀ v : Fin 10, 6 ≤ v.val → v ∈ X ∨ v ∈ Y) →
      M.QXY X Y o = ∏ v ∈ X, M.pV v o (fun u => u.elim) := by
    intro M X Y o hcov hX6 hdisj hpart
    unfold CausalModel.QXY CausalModel.Q
    rw [hAgreeAll X Y o hcov, Finset.sum_singleton]
    have hU : (Finset.univ : Finset (∀ u : Empty, M.DomU u)) = {fun u : Empty => u.elim} := by
      ext u; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext e; exact e.elim
    rw [hU, Finset.sum_singleton]
    simp only [Fintype.prod_empty, mul_one]
    have hSub : X ⊆ Finset.univ \ Y := by
      intro v hv
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisj hv⟩
    symm
    exact Finset.prod_subset hSub (by
      intro v hv hnX
      have hvY : v ∉ Y := (Finset.mem_sdiff.mp hv).2
      have hv6 : v.val < 6 := by
        by_contra hge; push Not at hge
        rcases hpart v hge with h | h
        · exact hnX h
        · exact hvY h
      simpa using hEdgeP1 M ⟨v.val, hv6⟩ o)
  intro M₁ M₂ _ _ hPrem o
  have hT1 := hQXY_prod M₁ X_K4 ∅ o (by intro v hv; fin_cases v <;> simp [X_K4] at hv ⊢)
    (by decide) (by decide) (by intro v hv; fin_cases v <;> simp [X_K4] at hv ⊢)
  have hT2 := hQXY_prod M₂ X_K4 ∅ o (by intro v hv; fin_cases v <;> simp [X_K4] at hv ⊢)
    (by decide) (by decide) (by intro v hv; fin_cases v <;> simp [X_K4] at hv ⊢)
  have hP : ∀ (X Y : Finset (Fin 10)), (X, Y) ∈ 𝒟_K4 →
      ∏ v ∈ X, M₁.pV v o (fun u => u.elim) = ∏ v ∈ X, M₂.pV v o (fun u => u.elim) := by
    intro X Y hXY
    have heq := hPrem (X, Y) hXY o
    simp only [𝒟_K4, Finset.mem_insert, Finset.mem_singleton] at hXY
    rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      rw [hQXY_prod M₁ _ _ o (by intro v hv; fin_cases v <;> simp at hv ⊢)
            (by decide) (by decide) (by intro v hv; fin_cases v <;> simp at hv ⊢),
          hQXY_prod M₂ _ _ o (by intro v hv; fin_cases v <;> simp at hv ⊢)
            (by decide) (by decide) (by intro v hv; fin_cases v <;> simp at hv ⊢)] at heq
      exact heq
  have h0 := hP {7, 8, 9} {0, 1, 2, 6} (by simp [𝒟_K4])
  have h1 := hP {6, 8, 9} {0, 3, 4, 7} (by simp [𝒟_K4])
  have h2 := hP {6, 7, 9} {1, 3, 5, 8} (by simp [𝒟_K4])
  have h3 := hP {6, 7, 8} {2, 4, 5, 9} (by simp [𝒟_K4])
  rw [hT1, hT2]
  have hXprod : ∀ (f : Fin 10 → ℝ),
      ∏ v ∈ X_K4, f v = f 6 * f 7 * f 8 * f 9 := by
    intro f
    simp [X_K4, Finset.prod_insert, Finset.prod_singleton, mul_assoc]
  have h3prod : ∀ (f : Fin 10 → ℝ) (a b c : Fin 10), a ≠ b → a ≠ c → b ≠ c →
      ∏ v ∈ ({a, b, c} : Finset (Fin 10)), f v = f a * f b * f c := by
    intro f a b c hab hac hbc
    have h1' : a ∉ ({b, c} : Finset (Fin 10)) := by simp [hab, hac]
    have h2' : b ∉ ({c} : Finset (Fin 10)) := by simp [hbc]
    rw [Finset.prod_insert h1', Finset.prod_insert h2', Finset.prod_singleton, mul_assoc]
  rw [hXprod, hXprod]
  rw [h3prod _ 7 8 9 (by decide) (by decide) (by decide),
      h3prod _ 7 8 9 (by decide) (by decide) (by decide)] at h0
  rw [h3prod _ 6 8 9 (by decide) (by decide) (by decide),
      h3prod _ 6 8 9 (by decide) (by decide) (by decide)] at h1
  rw [h3prod _ 6 7 9 (by decide) (by decide) (by decide),
      h3prod _ 6 7 9 (by decide) (by decide) (by decide)] at h2
  rw [h3prod _ 6 7 8 (by decide) (by decide) (by decide),
      h3prod _ 6 7 8 (by decide) (by decide) (by decide)] at h3
  have hinj : Function.Injective (fun a : ℝ => a ^ 3) :=
    (Odd.strictMono_pow (⟨1, by norm_num⟩ : Odd 3)).injective
  apply hinj
  set a6 := M₁.pV 6 o (fun u => u.elim); set a7 := M₁.pV 7 o (fun u => u.elim)
  set a8 := M₁.pV 8 o (fun u => u.elim); set a9 := M₁.pV 9 o (fun u => u.elim)
  set b6 := M₂.pV 6 o (fun u => u.elim); set b7 := M₂.pV 7 o (fun u => u.elim)
  set b8 := M₂.pV 8 o (fun u => u.elim); set b9 := M₂.pV 9 o (fun u => u.elim)
  calc (a6 * a7 * a8 * a9) ^ 3
      = (a7 * a8 * a9) * (a6 * a8 * a9) * (a6 * a7 * a9) * (a6 * a7 * a8) := by ring
    _ = (b7 * b8 * b9) * (b6 * b8 * b9) * (b6 * b7 * b9) * (b6 * b7 * b8) := by rw [h0, h1, h2, h3]
    _ = (b6 * b7 * b8 * b9) ^ 3 := by ring

/-- Observation domain on `G_K4` assigning `Dom l` to edge-anchor `l < 6` and `Unit` to sinks `6..9`. -/
def k4Dom (Dom : Fin 6 → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    [∀ l, Nonempty (Dom l)] : ObsDomain (Fin 10) where
  Dom v := if hv : v.val < 6 then Dom ⟨v.val, hv⟩ else Unit
  fin v := by split_ifs <;> infer_instance
  dec v := by split_ifs <;> infer_instance
  nonempty v := by split_ifs <;> infer_instance

lemma k4Dom_lt (Dom : Fin 6 → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    [∀ l, Nonempty (Dom l)] (l : Fin 6) :
    (k4Dom Dom).Dom ⟨l.val, by omega⟩ = Dom l := by
  simp [k4Dom, l.isLt]

/-- Embed any real tensor model on `k4Inc` (over nonempty `Dom`) into `SignedDAGModel G_K4`. -/
noncomputable def k4TensorToSignedDAG {Dom : Fin 6 → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)] [∀ l, Nonempty (Dom l)]
    (T : ∀ e : Fin 4, HNTensor Dom (k4Inc e)) :
    SignedDAGModel G_K4 (k4Dom Dom) where
  f v o :=
    if hv : v.val < 6 then 1
    else
      let e : Fin 4 := ⟨v.val - 6, by omega⟩
      T e (fun l => cast (k4Dom_lt Dom l.val) (o ⟨l.val.val, by omega⟩))
  f_local v o₁ o₂ hv hpa := by
    by_cases h6 : v.val < 6
    · simp [h6]
    · simp only [h6, ↓reduceDIte]
      congr 1; funext l
      have hdir : G_K4.dir ⟨l.val.val, by omega⟩ v := by
        refine ⟨l.val.isLt, by omega, ?_⟩
        have hl := (Finset.mem_filter.mp l.2).2
        rcases hl with h1 | h2
        · left; exact congrArg Fin.val h1
        · right; exact congrArg Fin.val h2
      rw [hpa ⟨l.val.val, by omega⟩ hdir]

/-- **Headline Theorem 2b (Negative over all finite domains — `d = 2` on edge-anchors):**
`G_K4` is NOT `PGIdentifiable`, proved by transporting the realified `1` vs `ζ₃` twin from
`k4_not_hyperTNEntails` into `G_K4` and lifting via `signed_dag_twin_to_positive`! -/
theorem gK4_not_PGIdentifiable : ¬ PGIdentifiable G_K4 𝒟_K4 X_K4 ∅ := by
  obtain ⟨ζ, hζ3, hζne⟩ := exists_complex_cube_root
  let Dom1 : Fin 6 → Type := fun _ => Unit
  let T₁C : ∀ e : Fin 4, HNTensorK ℂ Dom1 (k4Inc e) := fun _ _ => 1
  let T₂C : ∀ e : Fin 4, HNTensorK ℂ Dom1 (k4Inc e) := fun _ _ => ζ
  have hSubConst : ∀ (c : ℂ) (A : Finset (Fin 4)) (O : Finset (Fin 6)) (x : LegAssign Dom1 O),
      evalSubTNK k4Inc (fun _ _ => c) A O x = c ^ A.card := by
    intro c A O x; unfold evalSubTNK
    have hu : (Finset.univ : Finset (LegAssign Dom1 ((A.biUnion k4Inc) \ O))) = {fun _ => ()} := by
      ext w; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext l; exact Subsingleton.elim _ _
    rw [hu, Finset.sum_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  have hReNe : (1 : ℂ).re ≠ (ζ ^ 4).re := by
    have hζ4 : ζ ^ 4 = ζ := by calc ζ ^ 4 = ζ ^ 3 * ζ := by ring
      _ = 1 * ζ := by rw [hζ3]
      _ = ζ := one_mul ζ
    rw [hζ4]
    intro hre
    have hpoly : ζ ^ 2 + ζ + 1 = 0 := by
      have hfac : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by
        calc (ζ - 1) * (ζ ^ 2 + ζ + 1) = ζ ^ 3 - 1 := by ring
          _ = 0 := by rw [hζ3, sub_self]
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hζne)
    have hre_ζ : ζ.re = 1 := by simpa using hre.symm
    have him0 : (ζ ^ 2 + ζ + 1).im = 0 := by rw [hpoly]; simp
    have him_eq : 2 * ζ.re * ζ.im + ζ.im = 0 := by
      have := him0; rw [Complex.add_im, Complex.add_im, sq, Complex.mul_im] at this
      simp only [Complex.one_im, add_zero] at this; linarith
    have himz : ζ.im = 0 := by rw [hre_ζ] at him_eq; linarith
    exact hζne (Complex.ext hre_ζ (by simpa using himz))
  let R₁ := realifyT k4Ep₁ T₁C
  let R₂ := realifyT k4Ep₁ T₂C
  let S₁ := k4TensorToSignedDAG R₁
  let S₂ := k4TensorToSignedDAG R₂
  have hBridge : ∀ (R : ∀ e : Fin 4, HNTensor (LiftDom Dom1) (k4Inc e))
      (A : Finset (Fin 4)) (O : Finset (Fin 6))
      (X Y : Finset (Fin 10))
      (hX : X = A.image (fun e => ⟨6 + e.val, by omega⟩))
      (hY : Y = O.image (fun l => ⟨l.val, by omega⟩) ∪
          (Finset.univ \ A).image (fun e => ⟨6 + e.val, by omega⟩))
      (hWO : (A.biUnion k4Inc) \ O = Finset.univ \ O)
      (o : ObsAssign (k4Dom (LiftDom Dom1))),
      (k4TensorToSignedDAG R).QXY X Y o =
        evalSubTN k4Inc R A O (fun l => cast (k4Dom_lt (LiftDom Dom1) l.val) (o ⟨l.val.val, by omega⟩)) := by
    intro R A O X Y hX hY hWO o
    unfold SignedDAGModel.QXY evalSubTN
    let W := (A.biUnion k4Inc) \ O
    have hMemXY : ∀ v : Fin 10, v ∈ X ∪ Y ↔ (6 ≤ v.val ∨ ∃ l : Fin 6, l ∈ O ∧ l.val = v.val) := by
      intro v
      rw [hX, hY, Finset.mem_union, Finset.mem_union, Finset.mem_image, Finset.mem_image, Finset.mem_image]
      constructor
      · rintro (⟨e, _, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨e, _, rfl⟩)
        · left; dsimp; omega
        · right; exact ⟨l, hl, rfl⟩
        · left; dsimp; omega
      · rintro (h6 | ⟨l, hl, hlv⟩)
        · let e : Fin 4 := ⟨v.val - 6, by omega⟩
          by_cases he : e ∈ A
          · left; exact ⟨e, he, Fin.ext (by simp [e]; omega)⟩
          · right; right; exact ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he⟩, Fin.ext (by simp [e]; omega)⟩
        · right; left; exact ⟨l, hl, Fin.ext hlv⟩
    have hProd : ∀ o' : ObsAssign (k4Dom (LiftDom Dom1)),
        ∏ v ∈ Finset.univ \ Y, (k4TensorToSignedDAG R).f v o' =
        ∏ e : A, R e.val (fun l => cast (k4Dom_lt (LiftDom Dom1) l.val) (o' ⟨l.val.val, by omega⟩)) := by
      intro o'
      have hSub : X ⊆ Finset.univ \ Y := by
        intro v hv
        rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [hX, Finset.mem_image] at hv; obtain ⟨e, he, rfl⟩ := hv
        rw [hY, Finset.mem_union, Finset.mem_image, Finset.mem_image]
        rintro (⟨l, _, hl⟩ | ⟨e', he', heq⟩)
        · have := congrArg Fin.val hl; dsimp at this; omega
        · have := congrArg Fin.val heq; dsimp at this
          have : e' = e := Fin.ext (by omega)
          exact (Finset.mem_sdiff.mp he').2 (this ▸ he)
      rw [← Finset.prod_subset hSub]
      · rw [hX, Finset.prod_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
        rw [← Finset.prod_coe_sort A]
        apply Finset.prod_congr rfl; intro e _
        simp only [k4TensorToSignedDAG]
        have hnot : ¬ (6 + e.val.val < 6) := by omega
        simp only [hnot, ↓reduceDIte]
        have heq : (⟨6 + e.val.val - 6, by omega⟩ : Fin 4) = e.val := Fin.ext (by dsimp; omega)
        have hfun : ∀ (e₁ e₂ : Fin 4) (h : e₁ = e₂),
            R e₁ (fun l => cast (k4Dom_lt (LiftDom Dom1) l.val) (o' ⟨l.val.val, by omega⟩)) =
            R e₂ (fun l => cast (k4Dom_lt (LiftDom Dom1) l.val) (o' ⟨l.val.val, by omega⟩)) := by
          intro e₁ e₂ h; subst h; rfl
        exact hfun _ _ heq
      · intro v hv hnX
        have hv6 : v.val < 6 := by
          by_contra hge; push Not at hge
          let e : Fin 4 := ⟨v.val - 6, by omega⟩
          by_cases he : e ∈ A
          · exact hnX (by rw [hX, Finset.mem_image]; exact ⟨e, he, Fin.ext (by simp [e]; omega)⟩)
          · exact (Finset.mem_sdiff.mp hv).2 (by
              rw [hY, Finset.mem_union, Finset.mem_image, Finset.mem_image]; right
              exact ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he⟩, Fin.ext (by simp [e]; omega)⟩)
        simp [k4TensorToSignedDAG, hv6]
    simp_rw [hProd]
    refine Finset.sum_bij
      (fun o' _ => fun l => cast (k4Dom_lt (LiftDom Dom1) l.val) (o' ⟨l.val.val, by omega⟩))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro o₁ ho₁ o₂ ho₂ heq
      have h1 := (Finset.mem_filter.mp ho₁).2
      have h2 := (Finset.mem_filter.mp ho₂).2
      funext v
      by_cases hv : v.val < 6
      · let l : Fin 6 := ⟨v.val, hv⟩
        by_cases hlO : l ∈ O
        · have hvXY : v ∈ X ∪ Y := (hMemXY v).mpr (Or.inr ⟨l, hlO, rfl⟩)
          exact (h1 v hvXY).trans (h2 v hvXY).symm
        · have hlW : l ∈ W := by change l ∈ (A.biUnion k4Inc) \ O; rw [hWO]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hlO⟩
          have hcast := congrFun heq ⟨l, hlW⟩
          have hcast2 := congrArg (cast (k4Dom_lt (LiftDom Dom1) l).symm) hcast
          simp only [cast_cast, cast_eq] at hcast2
          have hv' : (⟨l.val, by omega⟩ : Fin 10) = v := Fin.ext rfl
          simpa [hv'] using hcast2
      · have hvXY : v ∈ X ∪ Y := (hMemXY v).mpr (Or.inl (by omega))
        exact (h1 v hvXY).trans (h2 v hvXY).symm
    · intro w _
      let o' : ObsAssign (k4Dom (LiftDom Dom1)) := fun v =>
        if hv : v.val < 6 then
          if hlO : (⟨v.val, hv⟩ : Fin 6) ∈ O then o v
          else cast (k4Dom_lt (LiftDom Dom1) ⟨v.val, hv⟩).symm
            (w ⟨⟨v.val, hv⟩, by rw [hWO]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hlO⟩⟩)
        else o v
      refine ⟨o', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro v hvXY
        rcases (hMemXY v).mp hvXY with h6 | ⟨l, hlO, hlv⟩
        · simp [o', show ¬ v.val < 6 by omega]
        · have hv6 : v.val < 6 := by omega
          have hlEq : (⟨v.val, hv6⟩ : Fin 6) = l := Fin.ext hlv.symm
          simp [o', hv6, hlEq, hlO]
      · funext l
        have hlO : l.val ∉ O := (Finset.mem_sdiff.mp l.2).2
        simp [o', l.val.isLt, hlO]
    · intro o' ho'
      have hag := (Finset.mem_filter.mp ho').2
      apply Finset.prod_congr rfl; intro e _
      congr 1; funext l
      by_cases hlO : l.val ∈ O
      · simp only [hlO, ↓reduceDIte]
        have hvXY : (⟨l.val.val, by omega⟩ : Fin 10) ∈ X ∪ Y :=
          (hMemXY _).mpr (Or.inr ⟨l.val, hlO, rfl⟩)
        rw [hag _ hvXY]
      · simp [hlO]
  refine signed_dag_twin_to_positive gK4_target_carrierValid gK4_premises_carrierClean S₁ S₂ ?_ ?_
  · intro p hp o
    simp only [𝒟_K4, Finset.mem_insert, Finset.mem_singleton] at hp
    have hEqPrem : ∀ (A : Finset (Fin 4)) (O : Finset (Fin 6))
        (hmem : (A, O) ∈ k4Prem)
        (X Y : Finset (Fin 10))
        (hX : X = A.image (fun e => ⟨6 + e.val, by omega⟩))
        (hY : Y = O.image (fun l => ⟨l.val, by omega⟩) ∪
            (Finset.univ \ A).image (fun e => ⟨6 + e.val, by omega⟩))
        (hWO : (A.biUnion k4Inc) \ O = Finset.univ \ O),
        S₁.QXY X Y o = S₂.QXY X Y o := by
      intro A O hmem X Y hX hY hWO
      rw [hBridge R₁ A O X Y hX hY hWO o, hBridge R₂ A O X Y hX hY hWO o]
      set y : LegAssign (LiftDom Dom1) O := fun l => cast (k4Dom_lt (LiftDom Dom1) l.val) (o ⟨l.val.val, by omega⟩)
      have h1 := evalSubTN_realifyT k4_isDegTwo (k4_premBnd (A, O) hmem) (k4_premConn (A, O) hmem) T₁C y
      have h2 := evalSubTN_realifyT k4_isDegTwo (k4_premBnd (A, O) hmem) (k4_premConn (A, O) hmem) T₂C y
      have hcard : A.card = 3 := by
        simp only [k4Prem, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      have hEqC : evalSubTNK k4Inc T₁C A O (fun l => (y l).1) =
                  evalSubTNK k4Inc T₂C A O (fun l => (y l).1) := by
        rw [hSubConst 1, hSubConst ζ, hcard, one_pow, hζ3]
      rw [hEqC] at h1
      exact mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) (h1.trans h2.symm)
    rcases hp with rfl | rfl | rfl | rfl
    · exact hEqPrem {1, 2, 3} {0, 1, 2} (by simp [k4Prem]) _ _ (by decide) (by decide) (by decide)
    · exact hEqPrem {0, 2, 3} {0, 3, 4} (by simp [k4Prem]) _ _ (by decide) (by decide) (by decide)
    · exact hEqPrem {0, 1, 3} {1, 3, 5} (by simp [k4Prem]) _ _ (by decide) (by decide) (by decide)
    · exact hEqPrem {0, 1, 2} {2, 4, 5} (by simp [k4Prem]) _ _ (by decide) (by decide) (by decide)
  · let o₀ : ObsAssign (k4Dom (LiftDom Dom1)) := fun v =>
      if hv : v.val < 6 then cast (k4Dom_lt (LiftDom Dom1) ⟨v.val, hv⟩).symm ((), false)
      else cast (by simp [k4Dom, hv]) ()
    refine ⟨o₀, ?_⟩
    rw [hBridge R₁ Finset.univ ∅ X_K4 ∅ (by decide) (by decide) (by decide) o₀,
        hBridge R₂ Finset.univ ∅ X_K4 ∅ (by decide) (by decide) (by decide) o₀]
    intro hEq
    set y : LegAssign (LiftDom Dom1) (∅ : Finset (Fin 6)) :=
      fun l => cast (k4Dom_lt (LiftDom Dom1) l.val) (o₀ ⟨l.val.val, by omega⟩)
    have hFullBnd : IsBoundaryClosed k4Inc k4Ep₁ k4Ep₂ Finset.univ ∅ :=
      fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    have hF1 := evalSubTN_realifyT k4_isDegTwo hFullBnd k4_fullConn T₁C y
    have hF2 := evalSubTN_realifyT k4_isDegTwo hFullBnd k4_fullConn T₂C y
    have hOpen1 : openPhase' k4Inc k4Ep₁ Finset.univ ∅ y = 1 := by
      unfold openPhase'
      apply Finset.prod_eq_one; intro e _
      apply Finset.prod_eq_one; intro l _
      simp
    rw [hEq, hOpen1, mul_one, hSubConst 1] at hF1
    rw [hOpen1, mul_one, hSubConst ζ] at hF2
    have h4 : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
    rw [h4, one_pow] at hF1
    rw [h4] at hF2
    exact hReNe (mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) (hF1.symm.trans hF2))

end K4Witness

/-! ## Part 3: Explicit `2 × 2` Serial-Gauge Conjugation-Loop Barrier (Barrier 2) -/

section SerialGaugeBarrier

/-- **Headline Theorem 3 (Explicit `2 × 2` Serial-Gauge Conjugation Counterexample):**
For the inconsistent 3-variable cycle `x₁ + x₂ = 0, x₂ + x₃ = 0, x₃ + x₁ = 1` (where `J = 1` is
forced in Slofstra's solution group `Γ(A, b)`), there exist explicit `2 × 2` real orthogonal
matrices `P₁, P₂, P₃, M₁, M₂, M₃, P_J` with `P_i² = I₂`, `M_i M_iᵀ = I₂`, and **`P_J = -I₂ ≠ I₂`**
satisfying all three serial-gauge holonomy equations:
- `M₁ᵀ * P₁ * M₁ * P₂ = I₂`,
- `M₂ᵀ * P₂ * M₂ * P₃ = I₂`,
- `M₃ᵀ * P₃ * M₃ * P₁ * P_J = I₂`! -/
theorem serial_gauge_conjugation_counterexample :
    ∃ (P₁ P₂ P₃ M₁ M₂ M₃ PJ : Matrix (Fin 2) (Fin 2) ℝ),
      P₁ * P₁ = 1 ∧ P₂ * P₂ = 1 ∧ P₃ * P₃ = 1 ∧
      M₁ * M₁ᵀ = 1 ∧ M₂ * M₂ᵀ = 1 ∧ M₃ * M₃ᵀ = 1 ∧
      M₁ᵀ * P₁ * M₁ * P₂ = 1 ∧
      M₂ᵀ * P₂ * M₂ * P₃ = 1 ∧
      M₃ᵀ * P₃ * M₃ * P₁ * PJ = 1 ∧
      PJ ≠ 1 := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
  let R : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
  let PJ : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, -1]
  refine ⟨P, P, P, 1, 1, R, PJ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  · simp
  · simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [P, R, PJ, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [PJ] at h00
    norm_num at h00

end SerialGaugeBarrier

end TCDegree2Realification
end Causality
