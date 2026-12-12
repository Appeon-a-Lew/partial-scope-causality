import Causality.TCSyntacticGraphSeparation
import Causality.TCAffRelLiftAndDiamondSpan
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Rational/Trace-Dual Tensor Descent, Characteristic-Zero Field SEM Soundness, and Finite-Abelian-Group `AffRel` Obstruction
(`TCRationalTransportAndFieldAffRelNoGo` — Module #134)

This module formalizes three major structural theorems from Round 13 (`13ab-rational.md` and `13b.md`):

## Part 1 — Finite-Abelian-Group `AffRel` Obstruction (`finiteAffRelTwin_not_hyperTNEntails`)
- `affDir`, `FinAbAffRelTwin`: affine-relation (Mal'cev) twins over arbitrary finite abelian leg
  groups `[AddCommGroup (G l)] [Fintype (G l)]` (mixed-prime, non-elementary, arbitrary hypergraph
  topology, no connectivity or degree restrictions).
- `affCoset_projectedFiberCard` & `affFiber_card_eq_homKer`: every element in the projected
  boundary coset of a nonempty affine coset has the exact same fiber cardinality equal to the
  homogeneous kernel cardinality.
- `doubledAffTensor`, `evalSubTNK_doubledAffTensor`, `finiteAffRelTwin_not_hyperTNEntailsK`,
  `finiteAffRelTwin_not_hyperTNEntails`: the doubled-network `{0, 1}`-valued indicator construction
  `T_e¹ = A_e × B_e⁰`, `T_e² = B_e × A_e⁰` on `G l × G l` refutes `HyperTNEntailsK K inc Prem` over
  every characteristic-zero field `K` (in particular `ℚ` and `ℝ`).
- Concrete 2-site 1-wire `ℤ/2` regression witness (`z2AffReg_twin`, `z2AffReg_target_counts`:
  doubled target counts `1` and `0`).

## Part 2 — Trace-Dual Descent Along Finite Separable Field Extensions (`traceTransfer_componentTwin`)
- `internalAdj`, `internalComp`, `internalComps`, `evalSubTNK_eq_prod_internalComps`,
  `ComponentTensorTwin`: componentwise-equal tensor twins over an arbitrary field `K`.
- `trace_basis_expand`, `trace_dual_merge`, `trace_dual_sum_one`: the three trace-dual basis
  identities `∑ i, Tr(x e_i) • f_i = x`, `∑ i, Tr(x e_i) Tr(y f_i) = Tr(x y)`, and
  `∑ i, e_i f_i = 1` for every finite separable field extension `K / k`.
- `tracePartitionSum`, `traceGraphSum`, `traceGraphSum_eq_prod_comps`: multigraph edge-merging and
  cycle-elimination contraction theorem (handles arbitrary leg multiplicities, parallel virtual
  edges, and cycles uniformly by induction on virtual edges).
- `TraceExpandDom`, `traceLiftTensor`, `traceTransfer_of_dualBasis`, `traceTransfer_componentTwin`:
  descends any boundary-closed `ComponentTensorTwin K inc Prem` along a finite separable extension
  `K / k` to `ComponentTensorTwin k inc Prem` on expanded leg alphabets `D_l × [n]^{d_l - 1}`.
- `complexComponentTwin_real`: explicit `ℂ / ℝ` descent (basis `(1, i)`, dual `(1/2, -i/2)`).
- Concrete copied-leg triangle regression check (`quadTriangle_delta2_verified`: gaps `84, 84`;
  `quadTriangle_deltaNeg1_verified`: gaps `-6, -18`; all 8 open premise residuals equal `0`).

## Part 3 — Characteristic-Zero Field SEM Soundness, Component Extraction, and Char-Zero → `ℚ` Descent
- `FieldCausalModel`, `fieldQ`, `fieldQXY`, `fieldQuery`, `AllMargNonzero`.
- `mvPoly_eq_zero_of_eval_pos_rat`, `mvPoly_eval_eq_of_pos_rat_eq`, `fieldCausalModel_poly_transfer`:
  single-model polynomial identity transfer from positive rational boxes in `(0, 1)` to any
  characteristic-zero field `k`, transferring normalized `empty`, `canon`, `r1`, `r4`,
  `QXY_factorize_latProj_subfamily`, and `QXY_latProj_ccomp_telescoping`.
- `EqGeneralTNGenInvDerivable.sound_fieldSEM`: every `EqGeneralTNGenInvDerivable` sequent is sound
  for pairs of regular (`AllMargNonzero k`) normalized `FieldCausalModel k G D` over any
  characteristic-zero field `k`.
- `extraction_component_r2` (and `extraction_component_r2_general`): every internal-leg connected
  component `B` of a retained district-guard sequent `(C, A)` has `(C ∩ B, B)` derivable by `r2`.
- `charZeroComponentTwin_to_rat` (plus `realComponentTwin_rat`, `complexComponentTwin_rat`):
  Zariski finite-type residue-field descent + `traceTransfer_componentTwin` descends any
  boundary-closed `ComponentTensorTwin K inc Prem` over any characteristic-zero field `K` to
  `ComponentTensorTwin ℚ inc Prem`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace Causality
namespace TCRationalTransportAndFieldAffRelNoGo

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness
open TCGeneralTNGenInv TCSyntacticCoreFieldSound TCSyntacticGraphSeparation
open TCRealificationAndAffRel TCAffRelLiftAndDiamondSpan

/-! ==========================================================================
## Part 1 — Finite-Abelian-Group `AffRel` Obstruction
========================================================================== -/

section FiniteAbelianAffRel

open scoped Classical

/-- Direction subgroup `S⁰` of a subset `S` of an additive abelian group `α`:
`S - S` when `S` is nonempty, and `{0}` when `S = ∅`. -/
def affDir {α : Type*} [AddCommGroup α] (S : Set α) : Set α :=
  { d | d = 0 ∨ ∃ a ∈ S, ∃ b ∈ S, d = a - b }

lemma zero_mem_affDir {α : Type*} [AddCommGroup α] (S : Set α) : (0 : α) ∈ affDir S :=
  Or.inl rfl

lemma sub_mem_affDir {α : Type*} [AddCommGroup α] {S : Set α} {a b : α}
    (ha : a ∈ S) (hb : b ∈ S) : a - b ∈ affDir S :=
  Or.inr ⟨a, ha, b, hb, rfl⟩

lemma affDir_neg_mem {α : Type*} [AddCommGroup α] {S : Set α} {d : α}
    (hd : d ∈ affDir S) : -d ∈ affDir S := by
  rcases hd with rfl | ⟨a, ha, b, hb, rfl⟩
  · simp [affDir]
  · refine Or.inr ⟨b, hb, a, ha, ?_⟩; abel

lemma affDir_add_mem {α : Type*} [AddCommGroup α] {S : Set α} (hM : IsMalcev S)
    {d₁ d₂ : α} (h₁ : d₁ ∈ affDir S) (h₂ : d₂ ∈ affDir S) : d₁ + d₂ ∈ affDir S := by
  rcases h₁ with rfl | ⟨a₁, ha₁, b₁, hb₁, rfl⟩
  · simpa using h₂
  · rcases h₂ with rfl | ⟨a₂, ha₂, b₂, hb₂, rfl⟩
    · rw [add_zero]; exact Or.inr ⟨a₁, ha₁, b₁, hb₁, rfl⟩
    · refine Or.inr ⟨a₁ - b₁ + a₂, hM a₁ ha₁ b₁ hb₁ a₂ ha₂, b₂, hb₂, ?_⟩
      abel

lemma affDir_isMalcev {α : Type*} [AddCommGroup α] {S : Set α} (hM : IsMalcev S) :
    IsMalcev (affDir S) := by
  intro x hx y hy z hz
  have hxy : x - y ∈ affDir S := by
    rw [sub_eq_add_neg]
    exact affDir_add_mem hM hx (affDir_neg_mem hy)
  exact affDir_add_mem hM hxy hz

lemma add_mem_of_mem_affDir {α : Type*} [AddCommGroup α] {S : Set α} (hM : IsMalcev S)
    {a₀ d : α} (ha₀ : a₀ ∈ S) (hd : d ∈ affDir S) : a₀ + d ∈ S := by
  rcases hd with rfl | ⟨a, ha, b, hb, rfl⟩
  · simpa using ha₀
  · have h := hM a ha b hb a₀ ha₀
    convert h using 1; abel

lemma mem_affDir_iff_add_mem {α : Type*} [AddCommGroup α] {S : Set α} (hM : IsMalcev S)
    {a₀ : α} (ha₀ : a₀ ∈ S) (d : α) :
    d ∈ affDir S ↔ a₀ + d ∈ S := by
  constructor
  · exact add_mem_of_mem_affDir hM ha₀
  · intro h
    have : d = (a₀ + d) - a₀ := by abel
    rw [this]
    exact sub_mem_affDir h ha₀

/-- **Abstract Coset Projection Fiber Cardinality (`affCoset_projectedFiberCard`):**
For any finite abelian groups `X, Y`, group homomorphism `π : X →+ Y`, Mal'cev subset `S ⊆ X`,
and boundary point `y ∈ π '' S`, the fiber `{x ∈ S | π x = y}` has the exact same cardinality
as the homogeneous kernel `{d ∈ affDir S | π d = 0}`. -/
theorem affCoset_projectedFiberCard {X Y : Type*} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] (π : X →+ Y) {S : Set X} (hM : IsMalcev S)
    {y : Y} (hy : y ∈ π '' S) :
    Fintype.card { x : X // x ∈ S ∧ π x = y } =
      Fintype.card { d : X // d ∈ affDir S ∧ π d = 0 } := by
  rcases hy with ⟨x₀, hx₀, rfl⟩
  let e : { x : X // x ∈ S ∧ π x = π x₀ } ≃ { d : X // d ∈ affDir S ∧ π d = 0 } :=
    { toFun := fun x => ⟨x.val - x₀, sub_mem_affDir x.2.1 hx₀, by
        rw [map_sub, x.2.2, sub_self]⟩
      invFun := fun d => ⟨x₀ + d.val, add_mem_of_mem_affDir hM hx₀ d.2.1, by
        rw [map_add, d.2.2, add_zero]⟩
      left_inv := fun x => Subtype.ext (by dsimp only; rw [add_comm, sub_add_cancel])
      right_inv := fun d => Subtype.ext (by dsimp only; rw [add_sub_cancel_left]) }
  exact Fintype.card_congr e

/-- Linear additivity of `patchAff` over additive abelian leg groups. -/
lemma patchAff_add {E L : Type} [DecidableEq L] {G : L → Type} [∀ l, AddCommGroup (G l)]
    (inc : E → Finset L) {A : Finset E} {O : Finset L}
    (x₁ x₂ : LegAssign G O) (w₁ w₂ : LegAssign G ((A.biUnion inc) \ O)) (e : A) :
    patchAff inc (x₁ + x₂) (w₁ + w₂) e = patchAff inc x₁ w₁ e + patchAff inc x₂ w₂ e := by
  funext l
  simp only [patchAff, Pi.add_apply]
  split_ifs <;> rfl

lemma patchAff_sub {E L : Type} [DecidableEq L] {G : L → Type} [∀ l, AddCommGroup (G l)]
    (inc : E → Finset L) {A : Finset E} {O : Finset L}
    (x₁ x₂ : LegAssign G O) (w₁ w₂ : LegAssign G ((A.biUnion inc) \ O)) (e : A) :
    patchAff inc (x₁ - x₂) (w₁ - w₂) e = patchAff inc x₁ w₁ e - patchAff inc x₂ w₂ e := by
  funext l
  simp only [patchAff, Pi.sub_apply]
  split_ifs <;> rfl

lemma patchAff_zero {E L : Type} [DecidableEq L] {G : L → Type} [∀ l, AddCommGroup (G l)]
    (inc : E → Finset L) {A : Finset E} {O : Finset L} (e : A) :
    patchAff inc (0 : LegAssign G O) (0 : LegAssign G ((A.biUnion inc) \ O)) e = 0 := by
  funext l
  simp only [patchAff, Pi.zero_apply]
  split_ifs <;> rfl

/-- Direction relation family `R⁰ e := affDir (R e)`. -/
def affDirFamily {E L : Type} {G : L → Type} [∀ l, AddCommGroup (G l)]
    (inc : E → Finset L) (R : ∀ e : E, AffRelTensor G (inc e)) :
    ∀ e : E, AffRelTensor G (inc e) :=
  fun e => affDir (R e)

/-- The homogeneous contraction of `R⁰` equals `affDir` of the contraction of `R` whenever the
latter is nonempty. -/
lemma evalSubAffRel_affDirFamily {E L : Type} [DecidableEq L] {G : L → Type}
    [∀ l, AddCommGroup (G l)]
    (inc : E → Finset L) (R : ∀ e : E, AffRelTensor G (inc e)) (hM : ∀ e, IsMalcev (R e))
    (A : Finset E) (O : Finset L) (hne : (evalSubAffRel inc R A O).Nonempty) :
    evalSubAffRel inc (affDirFamily inc R) A O = affDir (evalSubAffRel inc R A O) := by
  rcases hne with ⟨x₀, w₀, hw₀⟩
  ext y
  constructor
  · rintro ⟨v, hv⟩
    have hmem : x₀ + y ∈ evalSubAffRel inc R A O := by
      refine ⟨w₀ + v, fun e => ?_⟩
      change patchAff inc (x₀ + y) (w₀ + v) e ∈ R e.val
      rw [patchAff_add]
      exact add_mem_of_mem_affDir (hM e.val) (hw₀ e) (hv e)
    have hy : y = (x₀ + y) - x₀ := by abel
    rw [hy]
    exact sub_mem_affDir hmem ⟨w₀, hw₀⟩
  · intro hy
    rcases hy with rfl | ⟨x₁, ⟨w₁, hw₁⟩, x₂, ⟨w₂, hw₂⟩, rfl⟩
    · refine ⟨0, fun e => ?_⟩
      change patchAff inc 0 0 e ∈ affDir (R e.val)
      rw [patchAff_zero]
      exact zero_mem_affDir _
    · refine ⟨w₁ - w₂, fun e => ?_⟩
      change patchAff inc (x₁ - x₂) (w₁ - w₂) e ∈ affDir (R e.val)
      rw [patchAff_sub]
      exact sub_mem_affDir (hw₁ e) (hw₂ e)

/-- Every nonempty affine fiber of `evalSubAffRel inc R A O` has the exact same cardinality as the
homogeneous kernel `affFiber inc (affDirFamily inc R) A O 0`. -/
theorem affFiber_card_eq_homKer {E L : Type} [DecidableEq L] {G : L → Type}
    [∀ l, AddCommGroup (G l)] [∀ l, Fintype (G l)]
    (inc : E → Finset L) (R : ∀ e : E, AffRelTensor G (inc e)) (hM : ∀ e, IsMalcev (R e))
    (A : Finset E) (O : Finset L) {x : LegAssign G O}
    (hx : x ∈ evalSubAffRel inc R A O) :
    Fintype.card (affFiber inc R A O x) =
      Fintype.card (affFiber inc (affDirFamily inc R) A O 0) := by
  rcases hx with ⟨w₀, hw₀⟩
  let e : affFiber inc R A O x ≃ affFiber inc (affDirFamily inc R) A O 0 :=
    { toFun := fun w => ⟨w.val - w₀, fun f => by
        have hsub : patchAff inc 0 (w.val - w₀) f = patchAff inc x w.val f - patchAff inc x w₀ f := by
          have h0 : (0 : LegAssign G O) = x - x := (sub_self x).symm
          rw [h0, patchAff_sub]
        rw [hsub]
        exact sub_mem_affDir (w.2 f) (hw₀ f)⟩
      invFun := fun v => ⟨w₀ + v.val, fun f => by
        have hadd : patchAff inc x (w₀ + v.val) f = patchAff inc x w₀ f + patchAff inc 0 v.val f := by
          have hx0 : x = x + 0 := (add_zero x).symm
          conv_lhs => rw [hx0]
          exact patchAff_add inc x 0 w₀ v.val f
        rw [hadd]
        exact add_mem_of_mem_affDir (hM f.val) (hw₀ f) (v.2 f)⟩
      left_inv := fun w => Subtype.ext (by dsimp only; rw [add_comm, sub_add_cancel])
      right_inv := fun v => Subtype.ext (by dsimp only; rw [add_sub_cancel_left]) }
  exact Fintype.card_congr e

lemma affFiber_hom_card_eq_homKer {E L : Type} [DecidableEq L] {G : L → Type}
    [∀ l, AddCommGroup (G l)] [∀ l, Fintype (G l)]
    (inc : E → Finset L) (R : ∀ e : E, AffRelTensor G (inc e)) (hM : ∀ e, IsMalcev (R e))
    (A : Finset E) (O : Finset L) {y : LegAssign G O}
    (hy : y ∈ evalSubAffRel inc (affDirFamily inc R) A O) :
    Fintype.card (affFiber inc (affDirFamily inc R) A O y) =
      Fintype.card (affFiber inc (affDirFamily inc R) A O 0) := by
  rcases hy with ⟨v₀, hv₀⟩
  have h0 : (0 : LegAssign G ((A.biUnion inc) \ O)) ∈ affFiber inc (affDirFamily inc R) A O 0 := by
    intro e
    rw [patchAff_zero]
    exact zero_mem_affDir _
  exact Fintype.card_congr
    (malcev_fiber_equiv inc (affDirFamily inc R) (fun e => affDir_isMalcev (hM e)) A O hv₀ h0)

/-- Finite-abelian-group affine-relation twin on an arbitrary finite hypergraph `(inc, Prem)`. -/
structure FinAbAffRelTwin {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L)) where
  G : L → Type
  grp : ∀ l, AddCommGroup (G l)
  fin : ∀ l, Fintype (G l)
  dec : ∀ l, DecidableEq (G l)
  A : ∀ e : E, AffRelTensor G (inc e)
  B : ∀ e : E, AffRelTensor G (inc e)
  malcevA : ∀ e, IsMalcev (A e)
  malcevB : ∀ e, IsMalcev (B e)
  premEq : ∀ p ∈ Prem, evalSubAffRel inc A p.1 p.2 = evalSubAffRel inc B p.1 p.2
  fullNeq : evalSubAffRel inc A Finset.univ ∅ ≠ evalSubAffRel inc B Finset.univ ∅

attribute [instance] FinAbAffRelTwin.grp FinAbAffRelTwin.fin FinAbAffRelTwin.dec

/-- Doubled-network `{0, 1}`-valued indicator tensor of `P e × Q e` over any semiring `K`. -/
noncomputable def doubledAffTensor (K : Type) [Semiring K] {E L : Type} {G : L → Type}
    (inc : E → Finset L) (P Q : ∀ e : E, AffRelTensor G (inc e)) (e : E) :
    HNTensorK K (fun l => G l × G l) (inc e) :=
  fun z => if (fun l => (z l).1) ∈ P e ∧ (fun l => (z l).2) ∈ Q e then 1 else 0

lemma doubledAffTensor_zero_or_one (K : Type) [Semiring K] {E L : Type} {G : L → Type}
    (inc : E → Finset L) (P Q : ∀ e : E, AffRelTensor G (inc e)) (e : E)
    (z : LegAssign (fun l => G l × G l) (inc e)) :
    doubledAffTensor K inc P Q e z = 0 ∨ doubledAffTensor K inc P Q e z = 1 := by
  unfold doubledAffTensor
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Exact contraction formula for `doubledAffTensor`: the contraction at `(z₁, z₂)` is the product
of the two finite fiber cardinalities `|affFiber P z₁| * |affFiber Q z₂|`. -/
theorem evalSubTNK_doubledAffTensor {K : Type} [Field K] {E L : Type} [DecidableEq L]
    {G : L → Type} [∀ l, Fintype (G l)]
    (inc : E → Finset L) (P Q : ∀ e : E, AffRelTensor G (inc e))
    (S : Finset E) (O : Finset L) (z : LegAssign (fun l => G l × G l) O) :
    evalSubTNK (K := K) inc (doubledAffTensor K inc P Q) S O z =
      (Fintype.card (affFiber inc P S O (fun l => (z l).1)) : K) *
      (Fintype.card (affFiber inc Q S O (fun l => (z l).2)) : K) := by
  set W : Finset L := (S.biUnion inc) \ O
  let eW : LegAssign (fun l => G l × G l) W ≃ LegAssign G W × LegAssign G W :=
    { toFun := fun w => (fun l => (w l).1, fun l => (w l).2)
      invFun := fun p l => (p.1 l, p.2 l)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold evalSubTNK doubledAffTensor
  rw [← Equiv.sum_comp eW.symm, Fintype.sum_prod_type]
  let step : LegAssign G W → LegAssign G W → (e : S) → LegAssign (fun l => G l × G l) (inc e.val) :=
    fun w₁ w₂ e l =>
      if h : l.val ∈ O then z ⟨l.val, h⟩
      else eW.symm (w₁, w₂) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩
  have hterm : ∀ (w₁ w₂ : LegAssign G W),
      (∏ e : S,
        if (fun l : inc e.val => (step w₁ w₂ e l).1) ∈ P e.val ∧
           (fun l : inc e.val => (step w₁ w₂ e l).2) ∈ Q e.val
        then (1 : K) else 0) =
      (if w₁ ∈ affFiber inc P S O (fun l => (z l).1) then (1 : K) else 0) *
      (if w₂ ∈ affFiber inc Q S O (fun l => (z l).2) then (1 : K) else 0) := by
    intro w₁ w₂
    have hp1 : ∀ e : S,
        (fun l : inc e.val => (step w₁ w₂ e l).1) = patchAff inc (fun l => (z l).1) w₁ e := by
      intro e; funext l; dsimp only [step, patchAff, eW, Equiv.coe_fn_symm_mk]; split_ifs <;> rfl
    have hp2 : ∀ e : S,
        (fun l : inc e.val => (step w₁ w₂ e l).2) = patchAff inc (fun l => (z l).2) w₂ e := by
      intro e; funext l; dsimp only [step, patchAff, eW, Equiv.coe_fn_symm_mk]; split_ifs <;> rfl
    have hsplit : ∀ e : S,
        (if patchAff inc (fun l => (z l).1) w₁ e ∈ P e.val ∧ patchAff inc (fun l => (z l).2) w₂ e ∈ Q e.val
          then (1 : K) else 0) =
        (if patchAff inc (fun l => (z l).1) w₁ e ∈ P e.val then (1 : K) else 0) *
        (if patchAff inc (fun l => (z l).2) w₂ e ∈ Q e.val then (1 : K) else 0) := by
      intro e
      by_cases h1 : patchAff inc (fun l => (z l).1) w₁ e ∈ P e.val
      · by_cases h2 : patchAff inc (fun l => (z l).2) w₂ e ∈ Q e.val
        · simp [h1, h2]
        · simp [h1, h2]
      · simp [h1]
    have hcongr : (∏ e : S,
        if (fun l : inc e.val => (step w₁ w₂ e l).1) ∈ P e.val ∧
           (fun l : inc e.val => (step w₁ w₂ e l).2) ∈ Q e.val
        then (1 : K) else 0) =
      (∏ e : S, if patchAff inc (fun l => (z l).1) w₁ e ∈ P e.val then (1 : K) else 0) *
      (∏ e : S, if patchAff inc (fun l => (z l).2) w₂ e ∈ Q e.val then (1 : K) else 0) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro e _
      rw [hp1 e, hp2 e, hsplit e]
    rw [hcongr]
    have hprod_ind : ∀ (p : S → Prop),
        (∏ e : S, if p e then (1 : K) else 0) = if ∀ e : S, p e then (1 : K) else 0 := by
      intro p
      by_cases hall : ∀ e : S, p e
      · simp [hall]
      · simp only [hall, ↓reduceIte]
        have hex : ∃ e : S, ¬ p e := by
          by_contra hno; exact hall (fun e => by_contra fun he => hno ⟨e, he⟩)
        rcases hex with ⟨e₀, he₀⟩
        exact Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp only [he₀, ↓reduceIte])
    rw [hprod_ind, hprod_ind]
    have hite : ∀ (p q : Prop) [Decidable p] [Decidable q], (p ↔ q) →
        (if p then (1 : K) else 0) = (if q then (1 : K) else 0) := by
      intro p q _ _ h
      by_cases hp : p
      · have hq : q := h.mp hp
        simp only [hp, hq, ↓reduceIte]
      · have hq : ¬ q := fun hq => hp (h.mpr hq)
        simp only [hp, hq, ↓reduceIte]
    exact congrArg₂ (· * ·) (hite _ _ Iff.rfl) (hite _ _ Iff.rfl)
  have hsum : (∑ w₁ : LegAssign G W, ∑ w₂ : LegAssign G W,
      (if w₁ ∈ affFiber inc P S O (fun l => (z l).1) then (1 : K) else 0) *
      (if w₂ ∈ affFiber inc Q S O (fun l => (z l).2) then (1 : K) else 0)) =
      (∑ w₁ : LegAssign G W, if w₁ ∈ affFiber inc P S O (fun l => (z l).1) then (1 : K) else 0) *
      (∑ w₂ : LegAssign G W, if w₂ ∈ affFiber inc Q S O (fun l => (z l).2) then (1 : K) else 0) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro w₁ _
    rw [Finset.mul_sum]
  calc (∑ w₁ : LegAssign G W, ∑ w₂ : LegAssign G W,
        ∏ e : S,
          if (fun l : inc e.val => (step w₁ w₂ e l).1) ∈ P e.val ∧
             (fun l : inc e.val => (step w₁ w₂ e l).2) ∈ Q e.val
          then (1 : K) else 0)
      = (∑ w₁ : LegAssign G W, if w₁ ∈ affFiber inc P S O (fun l => (z l).1) then (1 : K) else 0) *
        (∑ w₂ : LegAssign G W, if w₂ ∈ affFiber inc Q S O (fun l => (z l).2) then (1 : K) else 0) := by
        rw [← hsum]
        apply Finset.sum_congr rfl; intro w₁ _
        apply Finset.sum_congr rfl; intro w₂ _
        exact hterm w₁ w₂
    _ = (Fintype.card (affFiber inc P S O (fun l => (z l).1)) : K) *
        (Fintype.card (affFiber inc Q S O (fun l => (z l).2)) : K) := by
        have hflt : ∀ (p : LegAssign G W → Prop) (d₁ d₂ : DecidablePred p),
            (@Finset.filter _ p d₁ Finset.univ).card = (@Finset.filter _ p d₂ Finset.univ).card := by
          intro p d₁ d₂
          congr 1
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [Finset.sum_boole, Fintype.card_subtype]
        exact congrArg₂ (· * ·)
          (congrArg (Nat.cast : ℕ → K) (hflt _ _ _))
          (congrArg (Nat.cast : ℕ → K) (hflt _ _ _))

/-- Restricting a global solution of `A` on `(univ, ∅)` yields a witness that every sub-network
`(S, O)` is feasible in `A`. -/
lemma evalSubAffRel_nonempty_of_full {E L : Type} [Fintype E] [DecidableEq L]
    {G : L → Type} [∀ l, AddCommGroup (G l)]
    (inc : E → Finset L) (A : ∀ e : E, AffRelTensor G (inc e))
    (hFull : (evalSubAffRel inc A Finset.univ ∅).Nonempty)
    (S : Finset E) (O : Finset L) :
    (evalSubAffRel inc A S O).Nonempty := by
  rcases hFull with ⟨u₀, wFull, hwFull⟩
  let x₀ : LegAssign G O := fun l =>
    if h : l.val ∈ (Finset.univ : Finset E).biUnion inc then
      wFull ⟨l.val, Finset.mem_sdiff.mpr ⟨h, Finset.notMem_empty l.val⟩⟩
    else 0
  let w₀ : LegAssign G ((S.biUnion inc) \ O) := fun l =>
    wFull ⟨l.val, Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr (by
        rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp l.2).1 with ⟨e, _, hle⟩
        exact ⟨e, Finset.mem_univ e, hle⟩),
       Finset.notMem_empty l.val⟩⟩
  refine ⟨x₀, w₀, fun e => ?_⟩
  have heq : patchAff inc x₀ w₀ e =
      patchAff inc u₀ wFull ⟨e.val, Finset.mem_univ e.val⟩ := by
    funext l
    simp only [patchAff, x₀, w₀]
    have hmemU : l.val ∈ (Finset.univ : Finset E).biUnion inc :=
      Finset.mem_biUnion.mpr ⟨e.val, Finset.mem_univ e.val, l.2⟩
    have hnotE : l.val ∉ (∅ : Finset L) := Finset.notMem_empty l.val
    by_cases hO : l.val ∈ O
    · simp only [hO, hmemU, hnotE, ↓reduceDIte]
    · simp only [hO, hnotE, ↓reduceDIte]
  change patchAff inc x₀ w₀ e ∈ A e.val
  rw [heq]
  exact hwFull ⟨e.val, Finset.mem_univ e.val⟩

/-- Core doubled-network separation when `A` has a global solution and `B` does not. -/
private lemma doubledAff_separates_oriented {K : Type} [Field K] [CharZero K]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {G : L → Type} [∀ l, AddCommGroup (G l)] [∀ l, Fintype (G l)]
    (A B : ∀ e : E, AffRelTensor G (inc e))
    (hMA : ∀ e, IsMalcev (A e)) (hMB : ∀ e, IsMalcev (B e))
    (hPrem : ∀ p ∈ Prem, evalSubAffRel inc A p.1 p.2 = evalSubAffRel inc B p.1 p.2)
    (hAfull : (evalSubAffRel inc A Finset.univ ∅).Nonempty)
    (hBempty : evalSubAffRel inc B Finset.univ ∅ = ∅) :
    (∀ p ∈ Prem,
      evalSubTNK (K := K) inc (doubledAffTensor K inc A (affDirFamily inc B)) p.1 p.2 =
      evalSubTNK (K := K) inc (doubledAffTensor K inc B (affDirFamily inc A)) p.1 p.2) ∧
    evalFullTNK (K := K) inc (doubledAffTensor K inc A (affDirFamily inc B)) ∅ ≠
      evalFullTNK (K := K) inc (doubledAffTensor K inc B (affDirFamily inc A)) ∅ := by
  refine ⟨?_, ?_⟩
  · intro p hp
    funext z
    rw [evalSubTNK_doubledAffTensor, evalSubTNK_doubledAffTensor]
    have hAne : (evalSubAffRel inc A p.1 p.2).Nonempty :=
      evalSubAffRel_nonempty_of_full inc A hAfull p.1 p.2
    have hBne : (evalSubAffRel inc B p.1 p.2).Nonempty := by
      rwa [← hPrem p hp]
    have hDirEq : evalSubAffRel inc (affDirFamily inc A) p.1 p.2 =
        evalSubAffRel inc (affDirFamily inc B) p.1 p.2 := by
      rw [evalSubAffRel_affDirFamily inc A hMA p.1 p.2 hAne,
          evalSubAffRel_affDirFamily inc B hMB p.1 p.2 hBne, hPrem p hp]
    set z₁ : LegAssign G p.2 := fun l => (z l).1
    set z₂ : LegAssign G p.2 := fun l => (z l).2
    by_cases hz₁ : z₁ ∈ evalSubAffRel inc A p.1 p.2
    · have hz₁B : z₁ ∈ evalSubAffRel inc B p.1 p.2 := (hPrem p hp) ▸ hz₁
      by_cases hz₂ : z₂ ∈ evalSubAffRel inc (affDirFamily inc A) p.1 p.2
      · have hz₂B : z₂ ∈ evalSubAffRel inc (affDirFamily inc B) p.1 p.2 := hDirEq ▸ hz₂
        rw [affFiber_card_eq_homKer inc A hMA p.1 p.2 hz₁,
            affFiber_hom_card_eq_homKer inc B hMB p.1 p.2 hz₂B,
            affFiber_card_eq_homKer inc B hMB p.1 p.2 hz₁B,
            affFiber_hom_card_eq_homKer inc A hMA p.1 p.2 hz₂, mul_comm]
      · have hz₂B : z₂ ∉ evalSubAffRel inc (affDirFamily inc B) p.1 p.2 := by
          rwa [← hDirEq]
        have h0A : Fintype.card (affFiber inc (affDirFamily inc A) p.1 p.2 z₂) = 0 := by
          rw [Fintype.card_eq_zero_iff]
          exact ⟨fun w => hz₂ ⟨w.val, w.2⟩⟩
        have h0B : Fintype.card (affFiber inc (affDirFamily inc B) p.1 p.2 z₂) = 0 := by
          rw [Fintype.card_eq_zero_iff]
          exact ⟨fun w => hz₂B ⟨w.val, w.2⟩⟩
        rw [h0A, h0B, Nat.cast_zero, mul_zero, mul_zero]
    · have hz₁B : z₁ ∉ evalSubAffRel inc B p.1 p.2 := by
        rwa [← hPrem p hp]
      have h0A : Fintype.card (affFiber inc A p.1 p.2 z₁) = 0 := by
        rw [Fintype.card_eq_zero_iff]
        exact ⟨fun w => hz₁ ⟨w.val, w.2⟩⟩
      have h0B : Fintype.card (affFiber inc B p.1 p.2 z₁) = 0 := by
        rw [Fintype.card_eq_zero_iff]
        exact ⟨fun w => hz₁B ⟨w.val, w.2⟩⟩
      rw [h0A, h0B, Nat.cast_zero, zero_mul, zero_mul]
  · intro heq
    let e0 : LegAssign (fun l => G l × G l) ∅ := emptyLegAssign
    have hAt := congrFun heq e0
    unfold evalFullTNK at hAt
    rw [evalSubTNK_doubledAffTensor, evalSubTNK_doubledAffTensor] at hAt
    rcases hAfull with ⟨u₀, wA, hwA⟩
    have hu₀ : u₀ = (fun l => (e0 l).1) := funext (fun l => False.elim (Finset.notMem_empty l.val l.2))
    have hposA : 0 < Fintype.card (affFiber inc A Finset.univ ∅ (fun l => (e0 l).1)) := by
      rw [Fintype.card_pos_iff]
      exact ⟨⟨wA, hu₀ ▸ hwA⟩⟩
    have hposB0 : 0 < Fintype.card (affFiber inc (affDirFamily inc B) Finset.univ ∅ (fun l => (e0 l).2)) := by
      rw [Fintype.card_pos_iff]
      refine ⟨⟨0, fun e => ?_⟩⟩
      have h0 : (fun l => (e0 l).2) = (0 : LegAssign G ∅) :=
        funext (fun l => False.elim (Finset.notMem_empty l.val l.2))
      rw [h0, patchAff_zero]
      exact zero_mem_affDir _
    have hzeroB : Fintype.card (affFiber inc B Finset.univ ∅ (fun l => (e0 l).1)) = 0 := by
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun w => ?_⟩
      have hmem : (fun l => (e0 l).1) ∈ evalSubAffRel inc B Finset.univ ∅ := ⟨w.val, w.2⟩
      rw [hBempty] at hmem
      exact hmem
    rw [hzeroB, Nat.cast_zero, zero_mul] at hAt
    have hneA : (Fintype.card (affFiber inc A Finset.univ ∅ (fun l => (e0 l).1)) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hposA)
    have hneB0 : (Fintype.card (affFiber inc (affDirFamily inc B) Finset.univ ∅ (fun l => (e0 l).2)) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hposB0)
    exact mul_ne_zero hneA hneB0 hAt

/-- **HEADLINE THEOREM 1A (`finiteAffRelTwin_not_hyperTNEntailsK`):**
For ANY finite hypergraph `(inc, Prem)` (no connectivity, degree, or boundary-closure assumptions!)
and ANY characteristic-zero field `K` (e.g. `ℚ` or `ℝ`), a finite-abelian-group affine-relation twin
produces a `{0, 1}`-valued `K`-tensor twin refuting `HyperTNEntailsK K inc Prem`. -/
theorem finiteAffRelTwin_not_hyperTNEntailsK (K : Type) [Field K] [CharZero K]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (tw : FinAbAffRelTwin inc Prem) :
    ¬ HyperTNEntailsK K inc Prem := by
  intro hEnt
  have hsub : ∀ u : LegAssign tw.G ∅, u = emptyLegAssign :=
    fun u => funext (fun l => False.elim (Finset.notMem_empty l.val l.2))
  by_cases hA : (evalSubAffRel inc tw.A Finset.univ ∅).Nonempty
  · have hBempty : evalSubAffRel inc tw.B Finset.univ ∅ = ∅ := by
      by_contra hne
      rcases Set.nonempty_iff_ne_empty.mpr hne with ⟨uB, huB⟩
      rcases hA with ⟨uA, huA⟩
      apply tw.fullNeq
      ext u
      rw [hsub u]
      exact ⟨fun _ => (hsub uB) ▸ huB, fun _ => (hsub uA) ▸ huA⟩
    obtain ⟨hP, hF⟩ := doubledAff_separates_oriented (K := K) tw.A tw.B tw.malcevA tw.malcevB
      tw.premEq hA hBempty
    exact hF (hEnt (fun l => tw.G l × tw.G l) _ _ hP)
  · have hAempty : evalSubAffRel inc tw.A Finset.univ ∅ = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hA
    have hBne : (evalSubAffRel inc tw.B Finset.univ ∅).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hBe
      exact tw.fullNeq (hAempty.trans hBe.symm)
    obtain ⟨hP, hF⟩ := doubledAff_separates_oriented (K := K) tw.B tw.A tw.malcevB tw.malcevA
      (fun p hp => (tw.premEq p hp).symm) hBne hAempty
    exact hF (hEnt (fun l => tw.G l × tw.G l) _ _ hP)

/-- **HEADLINE THEOREM 1B (`finiteAffRelTwin_not_hyperTNEntails`):**
No finite-abelian-group affine-relation twin can separate a real tensor entailment
`HyperTNEntails inc Prem`. -/
theorem finiteAffRelTwin_not_hyperTNEntails
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (tw : FinAbAffRelTwin inc Prem) :
    ¬ HyperTNEntails inc Prem := by
  rw [← hyperTNEntailsK_real_iff]
  exact finiteAffRelTwin_not_hyperTNEntailsK ℝ tw

/-! #### Concrete 2-site 1-wire `ℤ/2` Regression Witness (`13b.md` §"Exact-Comp") -/

/-- Incidence of the 2-site, 1-wire network (`E = Fin 2`, `L = Fin 1`). -/
def z2AffRegInc : Fin 2 → Finset (Fin 1) := fun _ => {0}

/-- Single open premise `({0}, {0})`. -/
def z2AffRegPrem : Finset (Finset (Fin 2) × Finset (Fin 1)) := {({0}, {0})}

/-- First affine model: both sites fix `0 ∈ ZMod 2`. -/
def z2AffRegA : ∀ e : Fin 2, AffRelTensor (fun _ : Fin 1 => ZMod 2) (z2AffRegInc e) :=
  fun _ => { x | x ⟨0, by simp [z2AffRegInc]⟩ = 0 }

/-- Second affine model: site `0` fixes `0`, site `1` fixes `1 ∈ ZMod 2`. -/
def z2AffRegB : ∀ e : Fin 2, AffRelTensor (fun _ : Fin 1 => ZMod 2) (z2AffRegInc e) :=
  fun e => if e = 0 then { x | x ⟨0, by simp [z2AffRegInc]⟩ = 0 }
           else { x | x ⟨0, by simp [z2AffRegInc]⟩ = 1 }

/-- The 2-site 1-wire `ℤ/2` affine twin is a genuine `FinAbAffRelTwin`. -/
def z2AffReg_twin : FinAbAffRelTwin z2AffRegInc z2AffRegPrem where
  G := fun _ => ZMod 2
  grp := fun _ => inferInstance
  fin := fun _ => inferInstance
  dec := fun _ => inferInstance
  A := z2AffRegA
  B := z2AffRegB
  malcevA := fun _e x hx y hy z hz => by
    change x ⟨0, _⟩ - y ⟨0, _⟩ + z ⟨0, _⟩ = 0
    simp only [z2AffRegA, Set.mem_ofPred_eq] at hx hy hz
    rw [hx, hy, hz]; ring
  malcevB := fun e x hx y hy z hz => by
    by_cases he : e = 0
    · simp only [z2AffRegB, he, ↓reduceIte, Set.mem_ofPred_eq] at hx hy hz ⊢
      change x ⟨0, _⟩ - y ⟨0, _⟩ + z ⟨0, _⟩ = 0
      rw [hx, hy, hz]; ring
    · simp only [z2AffRegB, he, ↓reduceIte, Set.mem_ofPred_eq] at hx hy hz ⊢
      change x ⟨0, _⟩ - y ⟨0, _⟩ + z ⟨0, _⟩ = 1
      rw [hx, hy, hz]; ring
  premEq := fun p hp => by
    have hp0 : p = ({0}, {0}) := Finset.mem_singleton.mp hp
    subst hp0
    ext x
    simp only [evalSubAffRel, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨w, hw⟩ <;> refine ⟨w, fun e => ?_⟩
    · rcases e with ⟨e, he⟩
      have he0 : e = 0 := Finset.mem_singleton.mp he
      subst he0
      simpa only [z2AffRegA, z2AffRegB, ↓reduceIte] using hw ⟨0, he⟩
    · rcases e with ⟨e, he⟩
      have he0 : e = 0 := Finset.mem_singleton.mp he
      subst he0
      simpa only [z2AffRegA, z2AffRegB, ↓reduceIte] using hw ⟨0, he⟩
  fullNeq := by
    intro heq
    have hA : emptyLegAssign ∈ evalSubAffRel z2AffRegInc z2AffRegA Finset.univ ∅ := by
      refine ⟨fun _ => 0, fun _e => ?_⟩
      simp [z2AffRegA]
    rw [heq] at hA
    rcases hA with ⟨w, hw⟩
    have h0 := hw ⟨0, Finset.mem_univ 0⟩
    have h1 := hw ⟨1, Finset.mem_univ 1⟩
    have h10 : (1 : Fin 2) ≠ 0 := fun h => Nat.one_ne_zero (congrArg Fin.val h)
    simp only [z2AffRegB, h10, ↓reduceIte, Set.mem_ofPred_eq, Finset.notMem_empty, ↓reduceDIte] at h0 h1
    rw [h0] at h1
    exact zero_ne_one h1

/-- Exact doubled-network target count regression check (`13b.md` §"Exact-Comp"):
the doubled target counts are literally `1` and `0`. -/
theorem z2AffReg_target_counts :
    evalFullTNK (K := ℚ) z2AffRegInc
      (doubledAffTensor ℚ z2AffRegInc z2AffRegA (affDirFamily z2AffRegInc z2AffRegB)) ∅
      emptyLegAssign = 1 ∧
    evalFullTNK (K := ℚ) z2AffRegInc
      (doubledAffTensor ℚ z2AffRegInc z2AffRegB (affDirFamily z2AffRegInc z2AffRegA)) ∅
      emptyLegAssign = 0 := by
  let e0 : LegAssign (fun _ : Fin 1 => ZMod 2 × ZMod 2) ∅ := emptyLegAssign
  change evalFullTNK (K := ℚ) z2AffRegInc _ ∅ e0 = 1 ∧ evalFullTNK (K := ℚ) z2AffRegInc _ ∅ e0 = 0
  unfold evalFullTNK
  rw [evalSubTNK_doubledAffTensor, evalSubTNK_doubledAffTensor]
  have hcardA : Fintype.card (affFiber z2AffRegInc z2AffRegA Finset.univ ∅ (fun l => (e0 l).1)) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨fun _ => 0, fun _e => by simp [patchAff, z2AffRegA]⟩, fun w => Subtype.ext ?_⟩
    funext l
    have hl0 : l.val = 0 := Fin.eq_zero l.val
    have hw0 := w.2 ⟨0, Finset.mem_univ 0⟩
    simp only [patchAff, z2AffRegA, Finset.notMem_empty, ↓reduceDIte, Set.mem_ofPred_eq] at hw0
    have hlsub : l = ⟨0, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ 0, by simp [z2AffRegInc]⟩, Finset.notMem_empty 0⟩⟩ :=
      Subtype.ext hl0
    rw [hlsub]; exact hw0
  have hcardB0 : Fintype.card (affFiber z2AffRegInc (affDirFamily z2AffRegInc z2AffRegB) Finset.univ ∅ (fun l => (e0 l).2)) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨0, fun _ => by
      have h0 : (fun l => (e0 l).2) = (0 : LegAssign (fun _ : Fin 1 => ZMod 2) ∅) :=
        funext (fun l => False.elim (Finset.notMem_empty l.val l.2))
      rw [h0, patchAff_zero]
      exact zero_mem_affDir _⟩, fun w => Subtype.ext ?_⟩
    funext l
    have hl0 : l.val = 0 := Fin.eq_zero l.val
    have hlsub : l = ⟨0, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ 0, by simp [z2AffRegInc]⟩, Finset.notMem_empty 0⟩⟩ :=
      Subtype.ext hl0
    have hw0 := w.2 ⟨0, Finset.mem_univ 0⟩
    rcases hw0 with hzero | ⟨a, ha, b, hb, hab⟩
    · have hpt := congrFun hzero ⟨0, by simp [z2AffRegInc]⟩
      simp only [patchAff, Finset.notMem_empty, ↓reduceDIte, Pi.zero_apply] at hpt
      rw [hlsub]; exact hpt
    · have hpt := congrFun hab ⟨0, by simp [z2AffRegInc]⟩
      simp only [patchAff, Finset.notMem_empty, ↓reduceDIte, Pi.sub_apply] at hpt
      simp only [z2AffRegB, ↓reduceIte, Set.mem_ofPred_eq] at ha hb
      rw [hlsub, hpt, ha, hb, sub_self]; rfl
  have hcardB : Fintype.card (affFiber z2AffRegInc z2AffRegB Finset.univ ∅ (fun l => (e0 l).1)) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun w => ?_⟩
    have h0 := w.2 ⟨0, Finset.mem_univ 0⟩
    have h1 := w.2 ⟨1, Finset.mem_univ 1⟩
    have h10 : (1 : Fin 2) ≠ 0 := fun h => Nat.one_ne_zero (congrArg Fin.val h)
    simp only [patchAff, z2AffRegB, h10, ↓reduceIte, Finset.notMem_empty, ↓reduceDIte,
      Set.mem_ofPred_eq] at h0 h1
    rw [h0] at h1
    exact zero_ne_one h1
  rw [hcardA, hcardB0, hcardB]
  norm_num

end FiniteAbelianAffRel

/-! ==========================================================================
## Part 2 — Trace-Dual Descent Along Finite Separable Field Extensions
========================================================================== -/

section TraceDualIdentities

/-- **Dual-basis expansion:** `∑ i, Tr_{K/k}(x * b_i) • f_i = x`. -/
theorem trace_basis_expand {k K ι : Type*} [Field k] [Field K] [Algebra k K]
    [FiniteDimensional k K] [Algebra.IsSeparable k K] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k K) (x : K) :
    ∑ i : ι, Algebra.trace k K (x * b i) • b.traceDual i = x := by
  have h := b.traceDual.sum_repr x
  simpa only [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply] using h

/-- **Trace-dual merging identity:**
`∑ i, Tr_{K/k}(x * b_i) * Tr_{K/k}(y * f_i) = Tr_{K/k}(x * y)`. -/
theorem trace_dual_merge {k K ι : Type*} [Field k] [Field K] [Algebra k K]
    [FiniteDimensional k K] [Algebra.IsSeparable k K] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k K) (x y : K) :
    ∑ i : ι, Algebra.trace k K (x * b i) * Algebra.trace k K (y * b.traceDual i) =
      Algebra.trace k K (x * y) := by
  have hx : x * y = ∑ i : ι, Algebra.trace k K (x * b i) • (y * b.traceDual i) := by
    calc x * y
        = (∑ i : ι, Algebra.trace k K (x * b i) • b.traceDual i) * y := by
            rw [trace_basis_expand b x]
      _ = ∑ i : ι, (Algebra.trace k K (x * b i) • b.traceDual i) * y := Finset.sum_mul ..
      _ = ∑ i : ι, Algebra.trace k K (x * b i) • (y * b.traceDual i) := by
            apply Finset.sum_congr rfl; intro i _
            rw [smul_mul_assoc, mul_comm (b.traceDual i) y]
  rw [hx, map_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [LinearMap.map_smul, smul_eq_mul]

/-- **Trace-dual cycle-elimination identity:** `∑ i, b_i * f_i = 1` for every finite separable
field extension `K / k` and trace-dual basis pair `(b, b.traceDual)`. -/
theorem trace_dual_sum_one {k K ι : Type*} [Field k] [Field K] [Algebra k K]
    [FiniteDimensional k K] [Algebra.IsSeparable k K] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k K) :
    ∑ i : ι, b i * b.traceDual i = 1 := by
  classical
  let E := AlgebraicClosure K
  have hcard : Fintype.card ι = Fintype.card (K →ₐ[k] E) := by
    rw [AlgHom.card k K E, Module.finrank_eq_card_basis b]
  let e : ι ≃ (K →ₐ[k] E) := Fintype.equivOfCardEq hcard
  let M₁ : Matrix ι ι E := Matrix.of (fun i j => e j (b i))
  let M₂ : Matrix ι ι E := Matrix.of (fun i j => e j (b.traceDual i))
  have hM : M₁ * M₂ᵀ = 1 := by
    ext i j
    simp only [M₁, M₂, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    have hsum : (∑ r : ι, e r (b i) * e r (b.traceDual j)) =
        ∑ σ : K →ₐ[k] E, σ (b i * b.traceDual j) := by
      rw [← Equiv.sum_comp e]
      apply Finset.sum_congr rfl; intro r _
      rw [map_mul]
    rw [hsum, ← _root_.trace_eq_sum_embeddings E, b.trace_mul_traceDual i j]
    split_ifs <;> simp
  have hM' : M₂ᵀ * M₁ = 1 := _root_.mul_eq_one_comm.mp hM
  let σ₀ : K →ₐ[k] E := IsScalarTower.toAlgHom k K E
  let j₀ : ι := e.symm σ₀
  have hj₀ : e j₀ = σ₀ := e.apply_symm_apply σ₀
  have hdiag : (M₂ᵀ * M₁) j₀ j₀ = (1 : Matrix ι ι E) j₀ j₀ := congrFun (congrFun hM' j₀) j₀
  simp only [M₁, M₂, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
    ↓reduceIte, hj₀] at hdiag
  apply (algebraMap K E).injective
  rw [map_sum, map_one, ← hdiag]
  apply Finset.sum_congr rfl; intro i _
  rw [map_mul, mul_comm]
  rfl

end TraceDualIdentities

section ComponentTensorDescent

open scoped Classical

/-! #### Internal-Leg Connected Components & `ComponentTensorTwin` -/

/-- Two sites `e₁, e₂ ∈ A` are internal-leg adjacent in `(A, O)` iff they share an internally
summed leg `l ∈ (A.biUnion inc) \ O`. -/
def internalAdj {E L : Type} [DecidableEq L] (inc : E → Finset L) (A : Finset E) (O : Finset L)
    (e₁ e₂ : E) : Prop :=
  e₁ ∈ A ∧ e₂ ∈ A ∧ ∃ l ∈ (A.biUnion inc) \ O, l ∈ inc e₁ ∧ l ∈ inc e₂

lemma internalAdj_symm {E L : Type} [DecidableEq L] {inc : E → Finset L} {A : Finset E}
    {O : Finset L} {e₁ e₂ : E} (h : internalAdj inc A O e₁ e₂) :
    internalAdj inc A O e₂ e₁ := by
  rcases h with ⟨h1, h2, l, hl, hl1, hl2⟩
  exact ⟨h2, h1, l, hl, hl2, hl1⟩

lemma internalConn_symm {E L : Type} [DecidableEq L] {inc : E → Finset L} {A : Finset E}
    {O : Finset L} {e₁ e₂ : E}
    (h : Relation.ReflTransGen (internalAdj inc A O) e₁ e₂) :
    Relation.ReflTransGen (internalAdj inc A O) e₂ e₁ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (internalAdj_symm hstep) ih

/-- Internal-leg connected component of `e` inside `(A, O)`. -/
noncomputable def internalComp {E L : Type} [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (A : Finset E) (O : Finset L) (e : E) : Finset E :=
  A.filter (fun e' => Relation.ReflTransGen (internalAdj inc A O) e e')

/-- Set of all internal-leg connected components of `(A, O)`. -/
noncomputable def internalComps {E L : Type} [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (A : Finset E) (O : Finset L) : Finset (Finset E) :=
  A.image (internalComp inc A O)

lemma mem_internalComp_self {E L : Type} [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) {A : Finset E} (O : Finset L) {e : E} (he : e ∈ A) :
    e ∈ internalComp inc A O e :=
  Finset.mem_filter.mpr ⟨he, Relation.ReflTransGen.refl⟩

lemma internalComp_eq_of_mem {E L : Type} [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) {A : Finset E} {O : Finset L} {e₁ e₂ : E}
    (h : e₂ ∈ internalComp inc A O e₁) :
    internalComp inc A O e₂ = internalComp inc A O e₁ := by
  have hconn := (Finset.mem_filter.mp h).2
  ext x
  simp only [internalComp, Finset.mem_filter]
  exact ⟨fun ⟨hx, h2x⟩ => ⟨hx, hconn.trans h2x⟩,
         fun ⟨hx, h1x⟩ => ⟨hx, (internalConn_symm hconn).trans h1x⟩⟩

lemma internalComps_nonempty {E L : Type} [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) {A : Finset E} {O : Finset L} {B : Finset E}
    (hB : B ∈ internalComps inc A O) : B.Nonempty := by
  rcases Finset.mem_image.mp hB with ⟨e, he, rfl⟩
  exact ⟨e, mem_internalComp_self inc O he⟩

lemma internalComps_subset {E L : Type} [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) {A : Finset E} {O : Finset L} {B : Finset E}
    (hB : B ∈ internalComps inc A O) : B ⊆ A := by
  rcases Finset.mem_image.mp hB with ⟨_, _, rfl⟩
  exact Finset.filter_subset _ _

lemma internalComps_disjoint {E L : Type} [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) {A : Finset E} {O : Finset L} {B₁ B₂ : Finset E}
    (h₁ : B₁ ∈ internalComps inc A O) (h₂ : B₂ ∈ internalComps inc A O) (hne : B₁ ≠ B₂) :
    Disjoint B₁ B₂ := by
  rcases Finset.mem_image.mp h₁ with ⟨e₁, _, rfl⟩
  rcases Finset.mem_image.mp h₂ with ⟨e₂, _, rfl⟩
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  rw [← internalComp_eq_of_mem inc hx₁, internalComp_eq_of_mem inc hx₂]

lemma internalComps_biUnion {E L : Type} [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (A : Finset E) (O : Finset L) :
    (internalComps inc A O).biUnion id = A := by
  ext e
  simp only [Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨B, hB, heB⟩; exact internalComps_subset inc hB heB
  · intro he; exact ⟨internalComp inc A O e, Finset.mem_image_of_mem _ he, mem_internalComp_self inc O he⟩

lemma internalComps_closed_leg {E L : Type} [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) {A : Finset E} {O : Finset L} {B : Finset E}
    (hB : B ∈ internalComps inc A O) {e₁ e₂ : E} (he₁ : e₁ ∈ B) (he₂ : e₂ ∈ A)
    {l : L} (hl : l ∈ (A.biUnion inc) \ O) (hl₁ : l ∈ inc e₁) (hl₂ : l ∈ inc e₂) :
    e₂ ∈ B := by
  rcases Finset.mem_image.mp hB with ⟨e₀, _, rfl⟩
  have h1 := Finset.mem_filter.mp he₁
  exact Finset.mem_filter.mpr ⟨he₂, h1.2.tail ⟨h1.1, he₂, l, hl, hl₁, hl₂⟩⟩

lemma internalComps_legs_disjoint {E L : Type} [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) {A : Finset E} {O : Finset L} {B₁ B₂ : Finset E}
    (h₁ : B₁ ∈ internalComps inc A O) (h₂ : B₂ ∈ internalComps inc A O) (hne : B₁ ≠ B₂) :
    Disjoint ((B₁.biUnion inc) \ O) ((B₂.biUnion inc) \ O) := by
  rw [Finset.disjoint_left]
  intro l hl₁ hl₂
  rcases Finset.mem_sdiff.mp hl₁ with ⟨hlB₁, hlO⟩
  rcases Finset.mem_sdiff.mp hl₂ with ⟨hlB₂, _⟩
  rcases Finset.mem_biUnion.mp hlB₁ with ⟨e₁, he₁, hle₁⟩
  rcases Finset.mem_biUnion.mp hlB₂ with ⟨e₂, he₂, hle₂⟩
  have hlA : l ∈ (A.biUnion inc) \ O :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e₁, internalComps_subset inc h₁ he₁, hle₁⟩, hlO⟩
  have he₂B₁ : e₂ ∈ B₁ :=
    internalComps_closed_leg inc h₁ he₁ (internalComps_subset inc h₂ he₂) hlA hle₁ hle₂
  exact Finset.disjoint_left.mp (internalComps_disjoint inc h₁ h₂ hne) he₂B₁ he₂

lemma internalComps_legs_biUnion {E L : Type} [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (A : Finset E) (O : Finset L) :
    (internalComps inc A O).biUnion (fun B => (B.biUnion inc) \ O) = (A.biUnion inc) \ O := by
  ext l
  simp only [Finset.mem_biUnion, Finset.mem_sdiff]
  constructor
  · rintro ⟨B, hB, ⟨e, heB, hle⟩, hlO⟩
    exact ⟨⟨e, internalComps_subset inc hB heB, hle⟩, hlO⟩
  · rintro ⟨⟨e, heA, hle⟩, hlO⟩
    exact ⟨internalComp inc A O e, Finset.mem_image_of_mem _ heA,
      ⟨e, mem_internalComp_self inc O heA, hle⟩, hlO⟩

private lemma apply_dep_eq {α β : Type*} {P : α → Finset β} {Dom : β → Type*}
    (f : ∀ a : α, ∀ b : P a, Dom b.val) {a₁ a₂ : α} (ha : a₁ = a₂)
    {b : β} (h₁ : b ∈ P a₁) (h₂ : b ∈ P a₂) :
    f a₁ ⟨b, h₁⟩ = f a₂ ⟨b, h₂⟩ := by
  subst ha; rfl

private lemma sigma_subtype_ext {α β : Type*} {P : α → Finset β}
    {a₁ a₂ : α} (ha : a₁ = a₂) {b : β} (h₁ : b ∈ P a₁) (h₂ : b ∈ P a₂) :
    (⟨a₁, ⟨b, h₁⟩⟩ : Σ a : α, P a) = ⟨a₂, ⟨b, h₂⟩⟩ := by
  subst ha; rfl

/-- **Component factorization of `evalSubTNK`:** for any `(A, O)`, `evalSubTNK inc T A O x` factors
as the product over its internal-leg connected components `B ∈ internalComps inc A O`. -/
theorem evalSubTNK_eq_prod_internalComps {K : Type} [Field K] {E L : Type}
    [DecidableEq E] [DecidableEq L] {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, HNTensorK K Dom (inc e))
    (A : Finset E) (O : Finset L) (x : LegAssign Dom O) :
    evalSubTNK inc T A O x = ∏ B ∈ internalComps inc A O, evalSubTNK inc T B O x := by
  set 𝒞 := internalComps inc A O
  have hdisjE : ∀ B₁ : 𝒞, ∀ B₂ : 𝒞, B₁ ≠ B₂ → Disjoint B₁.val B₂.val :=
    fun B₁ B₂ hne => internalComps_disjoint inc B₁.2 B₂.2 (fun h => hne (Subtype.ext h))
  have hdisjW : ∀ B₁ : 𝒞, ∀ B₂ : 𝒞, B₁ ≠ B₂ →
      Disjoint ((B₁.val.biUnion inc) \ O) ((B₂.val.biUnion inc) \ O) :=
    fun B₁ B₂ hne => internalComps_legs_disjoint inc B₁.2 B₂.2 (fun h => hne (Subtype.ext h))
  have hW_mem : ∀ l : ((A.biUnion inc) \ O : Finset L), ∃ B : 𝒞, l.val ∈ (B.val.biUnion inc) \ O := by
    intro l
    have hl : l.val ∈ (internalComps inc A O).biUnion (fun B => (B.biUnion inc) \ O) :=
      Eq.mp (congrArg (l.val ∈ ·) (internalComps_legs_biUnion inc A O).symm) l.2
    rcases Finset.mem_biUnion.mp hl with ⟨B, hB, hlB⟩
    exact ⟨⟨B, hB⟩, hlB⟩
  let eW : LegAssign Dom ((A.biUnion inc) \ O) ≃ (∀ B : 𝒞, LegAssign Dom ((B.val.biUnion inc) \ O)) :=
    { toFun := fun w B l => w ⟨l.val, by
        rw [← internalComps_legs_biUnion inc A O]
        exact Finset.mem_biUnion.mpr ⟨B.val, B.2, l.2⟩⟩
      invFun := fun ws l =>
        ws (Classical.choose (hW_mem l)) ⟨l.val, Classical.choose_spec (hW_mem l)⟩
      left_inv := fun w => by funext l; rfl
      right_inv := fun ws => by
        funext B l
        set l' : ((A.biUnion inc) \ O : Finset L) := ⟨l.val, by
          rw [← internalComps_legs_biUnion inc A O]
          exact Finset.mem_biUnion.mpr ⟨B.val, B.2, l.2⟩⟩
        have hEq : Classical.choose (hW_mem l') = B := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisjW _ _ hne) (Classical.choose_spec (hW_mem l')) l.2
        exact apply_dep_eq (P := fun B : 𝒞 => (B.val.biUnion inc) \ O) ws hEq _ _ }
  have hE_mem : ∀ e : A, ∃ B : 𝒞, e.val ∈ B.val := by
    intro e
    exact ⟨⟨internalComp inc A O e.val, Finset.mem_image_of_mem _ e.2⟩, mem_internalComp_self inc O e.2⟩
  let eA : (Σ B : 𝒞, B.val) ≃ A :=
    { toFun := fun p => ⟨p.2.val, internalComps_subset inc p.1.2 p.2.2⟩
      invFun := fun e => ⟨Classical.choose (hE_mem e), ⟨e.val, Classical.choose_spec (hE_mem e)⟩⟩
      left_inv := fun ⟨B, e⟩ => by
        have hEq : Classical.choose (hE_mem ⟨e.val, internalComps_subset inc B.2 e.2⟩) = B := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisjE _ _ hne)
            (Classical.choose_spec (hE_mem ⟨e.val, internalComps_subset inc B.2 e.2⟩)) e.2
        exact sigma_subtype_ext (P := fun B : 𝒞 => B.val) hEq _ _
      right_inv := fun e => Subtype.ext rfl }
  unfold evalSubTNK
  rw [← Finset.prod_coe_sort 𝒞, Fintype.prod_sum, ← Equiv.sum_comp eW.symm]
  apply Finset.sum_congr rfl; intro ws _
  rw [← Equiv.prod_comp eA, Fintype.prod_sigma]
  apply Finset.prod_congr rfl; intro B _
  apply Finset.prod_congr rfl; intro e _
  congr 1; funext l
  by_cases hO : l.val ∈ O
  · simp only [hO, ↓reduceDIte]
  · simp only [hO, ↓reduceDIte]
    dsimp only [eW, Equiv.coe_fn_symm_mk]
    set l' : ((A.biUnion inc) \ O : Finset L) := ⟨l.val,
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, internalComps_subset inc B.2 e.2, l.2⟩, hO⟩⟩
    have hlB : l.val ∈ (B.val.biUnion inc) \ O :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, hO⟩
    have hEq : Classical.choose (hW_mem l') = B := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisjW _ _ hne) (Classical.choose_spec (hW_mem l')) hlB
    exact apply_dep_eq (P := fun B : 𝒞 => (B.val.biUnion inc) \ O) ws hEq _ _

/-- A **componentwise-equal tensor twin** over a field `K`: for every premise `(A, O) ∈ Prem` and
every internal-leg connected component `B ∈ internalComps inc A O`, the two models agree on `(B, O)`,
while their full scalar contractions `(univ, ∅)` differ. -/
structure ComponentTensorTwin (K : Type) [Field K] {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L)) where
  Dom : L → Type
  fin : ∀ l, Fintype (Dom l)
  dec : ∀ l, DecidableEq (Dom l)
  T₁ : ∀ e : E, HNTensorK K Dom (inc e)
  T₂ : ∀ e : E, HNTensorK K Dom (inc e)
  compPremEq : ∀ p ∈ Prem, ∀ B ∈ internalComps inc p.1 p.2,
    evalSubTNK inc T₁ B p.2 = evalSubTNK inc T₂ B p.2
  fullNeq : evalFullTNK inc T₁ ∅ ≠ evalFullTNK inc T₂ ∅

attribute [instance] ComponentTensorTwin.fin ComponentTensorTwin.dec

/-- Every `ComponentTensorTwin K inc Prem` agrees on all full premises `p ∈ Prem` and refutes
`HyperTNEntailsK K inc Prem`. -/
theorem ComponentTensorTwin.not_hyperTNEntailsK {K : Type} [Field K]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (tw : ComponentTensorTwin K inc Prem) : ¬ HyperTNEntailsK K inc Prem := by
  intro hEnt
  apply tw.fullNeq
  apply hEnt tw.Dom tw.T₁ tw.T₂
  intro p hp
  funext x
  rw [evalSubTNK_eq_prod_internalComps, evalSubTNK_eq_prod_internalComps]
  apply Finset.prod_congr rfl; intro B hB
  exact congrFun (tw.compPremEq p hp B hB) x

/-! #### General Multigraph Trace-Dual Contraction Theorem -/

/-- Partition-plus-edges trace contraction sum: each block `C ∈ ℬ` carries a value `v C : K`, and
each virtual edge `γ ∈ Γ` multiplies `src γ`'s block by `b (φ γ)` and `dst γ`'s block by `f (φ γ)`. -/
noncomputable def tracePartitionSum {k K ι E VEdge : Type*}
    [Field k] [Field K] [Algebra k K] [Fintype ι] [DecidableEq E]
    (tr : K →ₗ[k] k) (b f : ι → K) (src dst : VEdge → E)
    (ℬ : Finset (Finset E)) (Γ : Finset VEdge) (v : Finset E → K) : k :=
  ∑ φ : Γ → ι, ∏ C ∈ ℬ,
    tr (v C * (∏ γ : Γ, if src γ.val ∈ C then b (φ γ) else 1) *
              (∏ γ : Γ, if dst γ.val ∈ C then f (φ γ) else 1))

/-- Combined adjacency on vertices induced by blocks `ℬ` and virtual edges `Γ`. -/
def partEdgeStep {E VEdge : Type*} (src dst : VEdge → E)
    (ℬ : Finset (Finset E)) (Γ : Finset VEdge) (x y : E) : Prop :=
  (∃ C ∈ ℬ, x ∈ C ∧ y ∈ C) ∨ (∃ γ ∈ Γ, (src γ = x ∧ dst γ = y) ∨ (src γ = y ∧ dst γ = x))

lemma partEdgeStep_symm {E VEdge : Type*} {src dst : VEdge → E}
    {ℬ : Finset (Finset E)} {Γ : Finset VEdge} {x y : E}
    (h : partEdgeStep src dst ℬ Γ x y) : partEdgeStep src dst ℬ Γ y x := by
  rcases h with ⟨C, hC, hx, hy⟩ | ⟨γ, hγ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact Or.inl ⟨C, hC, hy, hx⟩
  · exact Or.inr ⟨γ, hγ, Or.inr ⟨rfl, rfl⟩⟩
  · exact Or.inr ⟨γ, hγ, Or.inl ⟨rfl, rfl⟩⟩

lemma partEdgeConn_symm {E VEdge : Type*} {src dst : VEdge → E}
    {ℬ : Finset (Finset E)} {Γ : Finset VEdge} {x y : E}
    (h : Relation.ReflTransGen (partEdgeStep src dst ℬ Γ) x y) :
    Relation.ReflTransGen (partEdgeStep src dst ℬ Γ) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (partEdgeStep_symm hstep) ih

/-- Connected components of `S = ℬ.biUnion id` under `partEdgeStep src dst ℬ Γ`. -/
noncomputable def partComps {E VEdge : Type*} [DecidableEq E]
    (src dst : VEdge → E) (ℬ : Finset (Finset E)) (Γ : Finset VEdge) : Finset (Finset E) :=
  (ℬ.biUnion id).image (fun e =>
    (ℬ.biUnion id).filter (fun e' => Relation.ReflTransGen (partEdgeStep src dst ℬ Γ) e e'))

/-- Multigraph trace contraction sum on sites `S` with virtual edges `Γ`. -/
noncomputable def traceGraphSum {k K ι E VEdge : Type*}
    [Field k] [Field K] [Algebra k K] [Fintype ι] [DecidableEq E]
    (tr : K →ₗ[k] k) (b f : ι → K) (src dst : VEdge → E)
    (S : Finset E) (Γ : Finset VEdge) (a : E → K) : k :=
  ∑ φ : Γ → ι, ∏ e ∈ S,
    tr (a e * (∏ γ : Γ, if src γ.val = e then b (φ γ) else 1) *
              (∏ γ : Γ, if dst γ.val = e then f (φ γ) else 1))

/-- Connected components of `(S, Γ)` under the undirected virtual edges `Γ`. -/
noncomputable def graphComps {E VEdge : Type*} [DecidableEq E]
    (src dst : VEdge → E) (S : Finset E) (Γ : Finset VEdge) : Finset (Finset E) :=
  S.image (fun e =>
    S.filter (fun e' => Relation.ReflTransGen
      (fun x y => ∃ γ ∈ Γ, (src γ = x ∧ dst γ = y) ∨ (src γ = y ∧ dst γ = x)) e e'))

/-- **Core Inductive Multigraph Contraction Lemma:** removing one virtual edge at a time either
eliminates a cycle inside a block (`∑ b_i f_i = 1`) or merges two blocks (`trace_dual_merge`). -/
private lemma tracePartitionSum_eq_prod_partComps {k K ι E VEdge : Type*}
    [Field k] [Field K] [Algebra k K] [Fintype ι] [DecidableEq E] [DecidableEq VEdge]
    (tr : K →ₗ[k] k) (b f : ι → K)
    (hmerge : ∀ x y : K, ∑ i : ι, tr (x * b i) * tr (y * f i) = tr (x * y))
    (hsum : ∑ i : ι, b i * f i = 1)
    (src dst : VEdge → E) (a : E → K) :
    ∀ (Γ : Finset VEdge) (ℬ : Finset (Finset E)),
      (∀ C ∈ ℬ, C.Nonempty) →
      (∀ C₁ ∈ ℬ, ∀ C₂ ∈ ℬ, C₁ ≠ C₂ → Disjoint C₁ C₂) →
      (∀ γ ∈ Γ, src γ ∈ ℬ.biUnion id ∧ dst γ ∈ ℬ.biUnion id) →
      tracePartitionSum tr b f src dst ℬ Γ (fun C => ∏ e ∈ C, a e) =
        ∏ B ∈ partComps src dst ℬ Γ, tr (∏ e ∈ B, a e) := by
  intro Γ
  induction Γ using Finset.induction_on with
  | empty =>
    intro ℬ hne hdisj _
    let φ₀ : ↥(∅ : Finset VEdge) → ι := fun γ => False.elim (Finset.notMem_empty γ.val γ.2)
    have huniq : ∀ φ : (↥(∅ : Finset VEdge) → ι), φ = φ₀ :=
      fun φ => funext fun γ => False.elim (Finset.notMem_empty γ.val γ.2)
    have hL : tracePartitionSum tr b f src dst ℬ ∅ (fun C => ∏ e ∈ C, a e) =
        ∏ C ∈ ℬ, tr (∏ e ∈ C, a e) := by
      unfold tracePartitionSum
      rw [Finset.sum_eq_single φ₀]
      · apply Finset.prod_congr rfl; intro C _
        have hp1 : (∏ γ : ↥(∅ : Finset VEdge), if src γ.val ∈ C then b (φ₀ γ) else 1) = 1 :=
          Finset.prod_eq_one fun γ _ => False.elim (Finset.notMem_empty γ.val γ.2)
        have hp2 : (∏ γ : ↥(∅ : Finset VEdge), if dst γ.val ∈ C then f (φ₀ γ) else 1) = 1 :=
          Finset.prod_eq_one fun γ _ => False.elim (Finset.notMem_empty γ.val γ.2)
        rw [hp1, hp2, mul_one, mul_one]
      · intro φ _ hne; exact absurd (huniq φ) hne
      · intro h; exact absurd (Finset.mem_univ φ₀) h
    rw [hL]
    have hcomps : partComps src dst ℬ ∅ = ℬ := by
      ext B
      simp only [partComps, Finset.mem_image, Finset.mem_biUnion, id_eq]
      constructor
      · rintro ⟨e, ⟨C, hC, heC⟩, rfl⟩
        have hfilt : (ℬ.biUnion id).filter (fun e' =>
            Relation.ReflTransGen (partEdgeStep src dst ℬ ∅) e e') = C := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_biUnion, id_eq]
          constructor
          · rintro ⟨_, hpath⟩
            have hstep : ∀ y, Relation.ReflTransGen (partEdgeStep src dst ℬ ∅) e y → y ∈ C := by
              intro y hp
              induction hp with
              | refl => exact heC
              | tail _ hxy ih =>
                rcases hxy with ⟨C', hC', hpC', hqC'⟩ | ⟨γ, hγ, _⟩
                · have hEq : C' = C := by
                    by_contra hne'
                    exact Finset.disjoint_left.mp (hdisj C' hC' C hC hne') hpC' ih
                  exact hEq ▸ hqC'
                · exact False.elim (Finset.notMem_empty γ hγ)
            exact hstep x hpath
          · intro hxC
            exact ⟨⟨C, hC, hxC⟩, Relation.ReflTransGen.single (Or.inl ⟨C, hC, heC, hxC⟩)⟩
        rwa [hfilt]
      · intro hB
        rcases hne B hB with ⟨e, heB⟩
        refine ⟨e, ⟨B, hB, heB⟩, ?_⟩
        ext x
        simp only [Finset.mem_filter, Finset.mem_biUnion, id_eq]
        constructor
        · rintro ⟨_, hpath⟩
          have hstep : ∀ y, Relation.ReflTransGen (partEdgeStep src dst ℬ ∅) e y → y ∈ B := by
            intro y hp
            induction hp with
            | refl => exact heB
            | tail _ hxy ih =>
              rcases hxy with ⟨C', hC', hpC', hqC'⟩ | ⟨γ, hγ, _⟩
              · have hEq : C' = B := by
                  by_contra hne'
                  exact Finset.disjoint_left.mp (hdisj C' hC' B hB hne') hpC' ih
                exact hEq ▸ hqC'
              · exact False.elim (Finset.notMem_empty γ hγ)
          exact hstep x hpath
        · intro hxB
          exact ⟨⟨B, hB, hxB⟩, Relation.ReflTransGen.single (Or.inl ⟨B, hB, heB, hxB⟩)⟩
    rw [hcomps]
  | @insert γ₀ Γ hγ₀ ih =>
    intro ℬ hne hdisj hEnd
    have hEnd₀ := hEnd γ₀ (Finset.mem_insert_self γ₀ Γ)
    have hEndΓ : ∀ γ ∈ Γ, src γ ∈ ℬ.biUnion id ∧ dst γ ∈ ℬ.biUnion id :=
      fun γ hγ => hEnd γ (Finset.mem_insert_of_mem hγ)
    rcases Finset.mem_biUnion.mp hEnd₀.1 with ⟨C₁, hC₁, hsrc₁⟩
    rcases Finset.mem_biUnion.mp hEnd₀.2 with ⟨C₂, hC₂, hdst₂⟩
    -- Equivalence splitting edge colorings on `insert γ₀ Γ` into `(φ γ₀, φ|_Γ)`
    let eΦ : (↥(insert γ₀ Γ) → ι) ≃ ι × (↥Γ → ι) :=
      { toFun := fun φ => (φ ⟨γ₀, Finset.mem_insert_self _ _⟩,
          fun γ => φ ⟨γ.val, Finset.mem_insert_of_mem γ.2⟩)
        invFun := fun p γ =>
          if h : γ.val = γ₀ then p.1
          else p.2 ⟨γ.val, (Finset.mem_insert.mp γ.2).resolve_left h⟩
        left_inv := fun φ => by
          funext γ
          by_cases h : γ.val = γ₀
          · simp only [h, ↓reduceDIte]; exact congrArg φ (Subtype.ext h.symm)
          · simp only [h, ↓reduceDIte]
        right_inv := fun ⟨i, ψ⟩ =>
          Prod.ext (by simp) (funext fun γ => by
            have hneγ : γ.val ≠ γ₀ := fun h => hγ₀ (h ▸ γ.2)
            simp only [hneγ, ↓reduceDIte]) }
    -- Product splitting over `insert γ₀ Γ`
    have hprodSplit : ∀ (g : ↥(insert γ₀ Γ) → K),
        (∏ γ : ↥(insert γ₀ Γ), g γ) =
          g ⟨γ₀, Finset.mem_insert_self _ _⟩ * ∏ γ : ↥Γ, g ⟨γ.val, Finset.mem_insert_of_mem γ.2⟩ := by
      intro g
      let eSub : Option ↥Γ ≃ ↥(insert γ₀ Γ) :=
        { toFun := fun o => match o with
            | none => ⟨γ₀, Finset.mem_insert_self _ _⟩
            | some γ => ⟨γ.val, Finset.mem_insert_of_mem γ.2⟩
          invFun := fun γ =>
            if h : γ.val = γ₀ then none
            else some ⟨γ.val, (Finset.mem_insert.mp γ.2).resolve_left h⟩
          left_inv := fun o => by
            cases o with
            | none => simp
            | some γ =>
              have hneγ : γ.val ≠ γ₀ := fun h => hγ₀ (h ▸ γ.2)
              simp [hneγ]
          right_inv := fun γ => by
            by_cases h : γ.val = γ₀
            · simp only [h, ↓reduceDIte]; exact Subtype.ext h.symm
            · simp only [h, ↓reduceDIte] }
      rw [← Equiv.prod_comp eSub, Fintype.prod_option]
      rfl
    let rest : (↥Γ → ι) → Finset E → K := fun ψ C =>
      (∏ e ∈ C, a e) *
      (∏ γ : ↥Γ, if src γ.val ∈ C then b (ψ γ) else 1) *
      (∏ γ : ↥Γ, if dst γ.val ∈ C then f (ψ γ) else 1)
    have hfactor : ∀ (i : ι) (ψ : ↥Γ → ι) (C : Finset E),
        (∏ e ∈ C, a e) *
          (∏ γ : ↥(insert γ₀ Γ), if src γ.val ∈ C then b (eΦ.symm (i, ψ) γ) else 1) *
          (∏ γ : ↥(insert γ₀ Γ), if dst γ.val ∈ C then f (eΦ.symm (i, ψ) γ) else 1) =
        rest ψ C * (if src γ₀ ∈ C then b i else 1) * (if dst γ₀ ∈ C then f i else 1) := by
      intro i ψ C
      rw [hprodSplit (fun γ => if src γ.val ∈ C then b (eΦ.symm (i, ψ) γ) else 1),
          hprodSplit (fun γ => if dst γ.val ∈ C then f (eΦ.symm (i, ψ) γ) else 1)]
      have h0 : eΦ.symm (i, ψ) ⟨γ₀, Finset.mem_insert_self _ _⟩ = i := by simp [eΦ]
      have hΓ : ∀ γ : ↥Γ, eΦ.symm (i, ψ) ⟨γ.val, Finset.mem_insert_of_mem γ.2⟩ = ψ γ := by
        intro γ
        have hneγ : γ.val ≠ γ₀ := fun h => hγ₀ (h ▸ γ.2)
        simp [eΦ, hneγ]
      simp only [h0, hΓ, rest]
      ring
    -- Split into Case 1 (`C₁ = C₂`: cycle elimination) and Case 2 (`C₁ ≠ C₂`: block merge)
    by_cases hEqC : C₁ = C₂
    · subst hEqC
      have hsum_eq : tracePartitionSum tr b f src dst ℬ (insert γ₀ Γ) (fun C => ∏ e ∈ C, a e) =
          tracePartitionSum tr b f src dst ℬ Γ (fun C => ∏ e ∈ C, a e) := by
        unfold tracePartitionSum
        trans (∑ p : ι × (↥Γ → ι), ∏ C ∈ ℬ, tr ((∏ e ∈ C, a e) *
          (∏ γ : ↥(insert γ₀ Γ), if src γ.val ∈ C then b (eΦ.symm p γ) else 1) *
          (∏ γ : ↥(insert γ₀ Γ), if dst γ.val ∈ C then f (eΦ.symm p γ) else 1)))
        · exact (Finset.sum_equiv eΦ.symm (fun _ => by simp) (fun _ _ => rfl)).symm
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr (by ext _; simp only [Finset.mem_univ]) fun ψ _ => ?_
        have hstep : ∀ i : ι,
            (∏ C ∈ ℬ, tr ((∏ e ∈ C, a e) *
              (∏ γ : ↥(insert γ₀ Γ), if src γ.val ∈ C then b (eΦ.symm (i, ψ) γ) else 1) *
              (∏ γ : ↥(insert γ₀ Γ), if dst γ.val ∈ C then f (eΦ.symm (i, ψ) γ) else 1))) =
            tr (rest ψ C₁ * (b i * f i)) * ∏ C ∈ ℬ.erase C₁, tr (rest ψ C) := by
          intro i
          rw [← Finset.mul_prod_erase ℬ _ hC₁]
          congr 1
          · rw [hfactor i ψ C₁, ite_eq_left (show src γ₀ ∈ C₁ from hsrc₁),
              ite_eq_left (show dst γ₀ ∈ C₁ from hdst₂), mul_assoc]
          · apply Finset.prod_congr rfl; intro C hC
            have hneC : C ≠ C₁ := (Finset.mem_erase.mp hC).1
            have hns : src γ₀ ∉ C := fun hs =>
              Finset.disjoint_left.mp (hdisj C (Finset.mem_erase.mp hC).2 C₁ hC₁ hneC) hs hsrc₁
            have hnd : dst γ₀ ∉ C := fun hd =>
              Finset.disjoint_left.mp (hdisj C (Finset.mem_erase.mp hC).2 C₁ hC₁ hneC) hd hdst₂
            rw [hfactor i ψ C, ite_eq_right hns, ite_eq_right hnd, mul_one, mul_one]
        rw [Finset.sum_congr rfl (fun i _ => hstep i), ← Finset.sum_mul, ← map_sum,
          ← Finset.mul_sum, hsum, mul_one,
          Finset.mul_prod_erase ℬ (fun C => tr (rest ψ C)) hC₁]
      rw [hsum_eq, ih ℬ hne hdisj hEndΓ]
      have hconn_eq : ∀ x y : E,
          Relation.ReflTransGen (partEdgeStep src dst ℬ (insert γ₀ Γ)) x y ↔
          Relation.ReflTransGen (partEdgeStep src dst ℬ Γ) x y := by
        intro x y
        constructor
        · intro hp
          induction hp with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hxy ihp =>
            refine ihp.trans ?_
            rcases hxy with hblk | ⟨γ, hγ, hdir⟩
            · exact Relation.ReflTransGen.single (Or.inl hblk)
            · rcases Finset.mem_insert.mp hγ with rfl | hγΓ
              · rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [← h1, ← h2]
                  exact Relation.ReflTransGen.single (Or.inl ⟨C₁, hC₁, hsrc₁, hdst₂⟩)
                · rw [← h1, ← h2]
                  exact Relation.ReflTransGen.single (Or.inl ⟨C₁, hC₁, hdst₂, hsrc₁⟩)
              · exact Relation.ReflTransGen.single (Or.inr ⟨γ, hγΓ, hdir⟩)
        · intro hp
          exact Relation.ReflTransGen.mono (fun _ _ h => by
            rcases h with hblk | ⟨γ, hγ, hdir⟩
            · exact Or.inl hblk
            · exact Or.inr ⟨γ, Finset.mem_insert_of_mem hγ, hdir⟩) x y hp
      have hpc : partComps src dst ℬ (insert γ₀ Γ) = partComps src dst ℬ Γ := by
        unfold partComps
        congr 1; funext e; congr 1; funext e'
        exact propext (hconn_eq e e')
      rw [hpc]
    · -- Case 2 (`C₁ ≠ C₂`): merge `C₁` and `C₂` into `C₁ ∪ C₂`
      have hdisj12 : Disjoint C₁ C₂ := hdisj C₁ hC₁ C₂ hC₂ hEqC
      set ℬ₀ : Finset (Finset E) := (ℬ.erase C₁).erase C₂
      set ℬ' : Finset (Finset E) := insert (C₁ ∪ C₂) ℬ₀
      have hC₂_in : C₂ ∈ ℬ.erase C₁ := Finset.mem_erase.mpr ⟨Ne.symm hEqC, hC₂⟩
      have hU_notMem : C₁ ∪ C₂ ∉ ℬ₀ := by
        intro hmem
        have hmem1 : C₁ ∪ C₂ ∈ ℬ.erase C₁ := (Finset.mem_erase.mp hmem).2
        have hne1 : C₁ ∪ C₂ ≠ C₁ := (Finset.mem_erase.mp hmem1).1
        have hmemB : C₁ ∪ C₂ ∈ ℬ := (Finset.mem_erase.mp hmem1).2
        rcases hne C₁ hC₁ with ⟨x, hx⟩
        exact Finset.disjoint_left.mp (hdisj (C₁ ∪ C₂) hmemB C₁ hC₁ hne1)
          (Finset.mem_union_left C₂ hx) hx
      have hrest_union : ∀ ψ : ↥Γ → ι, rest ψ C₁ * rest ψ C₂ = rest ψ (C₁ ∪ C₂) := by
        intro ψ
        dsimp only [rest]
        have hpa : (∏ e ∈ C₁, a e) * (∏ e ∈ C₂, a e) = ∏ e ∈ C₁ ∪ C₂, a e :=
          (Finset.prod_union hdisj12).symm
        have hpb : (∏ γ : ↥Γ, if src γ.val ∈ C₁ then b (ψ γ) else 1) *
            (∏ γ : ↥Γ, if src γ.val ∈ C₂ then b (ψ γ) else 1) =
            ∏ γ : ↥Γ, if src γ.val ∈ C₁ ∪ C₂ then b (ψ γ) else 1 := by
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl; intro γ _
          by_cases h1 : src γ.val ∈ C₁
          · have h2 : src γ.val ∉ C₂ := Finset.disjoint_left.mp hdisj12 h1
            simp [h1, h2]
          · by_cases h2 : src γ.val ∈ C₂ <;> simp [h1, h2]
        have hpf : (∏ γ : ↥Γ, if dst γ.val ∈ C₁ then f (ψ γ) else 1) *
            (∏ γ : ↥Γ, if dst γ.val ∈ C₂ then f (ψ γ) else 1) =
            ∏ γ : ↥Γ, if dst γ.val ∈ C₁ ∪ C₂ then f (ψ γ) else 1 := by
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl; intro γ _
          by_cases h1 : dst γ.val ∈ C₁
          · have h2 : dst γ.val ∉ C₂ := Finset.disjoint_left.mp hdisj12 h1
            simp [h1, h2]
          · by_cases h2 : dst γ.val ∈ C₂ <;> simp [h1, h2]
        calc (∏ e ∈ C₁, a e) * (∏ γ : ↥Γ, if src γ.val ∈ C₁ then b (ψ γ) else 1) *
              (∏ γ : ↥Γ, if dst γ.val ∈ C₁ then f (ψ γ) else 1) *
              ((∏ e ∈ C₂, a e) * (∏ γ : ↥Γ, if src γ.val ∈ C₂ then b (ψ γ) else 1) *
              (∏ γ : ↥Γ, if dst γ.val ∈ C₂ then f (ψ γ) else 1))
            = ((∏ e ∈ C₁, a e) * (∏ e ∈ C₂, a e)) *
              ((∏ γ : ↥Γ, if src γ.val ∈ C₁ then b (ψ γ) else 1) *
                (∏ γ : ↥Γ, if src γ.val ∈ C₂ then b (ψ γ) else 1)) *
              ((∏ γ : ↥Γ, if dst γ.val ∈ C₁ then f (ψ γ) else 1) *
                (∏ γ : ↥Γ, if dst γ.val ∈ C₂ then f (ψ γ) else 1)) := by ring
          _ = (∏ e ∈ C₁ ∪ C₂, a e) *
              (∏ γ : ↥Γ, if src γ.val ∈ C₁ ∪ C₂ then b (ψ γ) else 1) *
              (∏ γ : ↥Γ, if dst γ.val ∈ C₁ ∪ C₂ then f (ψ γ) else 1) := by
              rw [hpa, hpb, hpf]
      have hsum_eq : tracePartitionSum tr b f src dst ℬ (insert γ₀ Γ) (fun C => ∏ e ∈ C, a e) =
          tracePartitionSum tr b f src dst ℬ' Γ (fun C => ∏ e ∈ C, a e) := by
        unfold tracePartitionSum
        trans (∑ p : ι × (↥Γ → ι), ∏ C ∈ ℬ, tr ((∏ e ∈ C, a e) *
          (∏ γ : ↥(insert γ₀ Γ), if src γ.val ∈ C then b (eΦ.symm p γ) else 1) *
          (∏ γ : ↥(insert γ₀ Γ), if dst γ.val ∈ C then f (eΦ.symm p γ) else 1)))
        · exact (Finset.sum_equiv eΦ.symm (fun _ => by simp) (fun _ _ => rfl)).symm
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr (by ext _; simp only [Finset.mem_univ]) fun ψ _ => ?_
        have hstep : ∀ i : ι,
            (∏ C ∈ ℬ, tr ((∏ e ∈ C, a e) *
              (∏ γ : ↥(insert γ₀ Γ), if src γ.val ∈ C then b (eΦ.symm (i, ψ) γ) else 1) *
              (∏ γ : ↥(insert γ₀ Γ), if dst γ.val ∈ C then f (eΦ.symm (i, ψ) γ) else 1))) =
            (tr (rest ψ C₁ * b i) * tr (rest ψ C₂ * f i)) * ∏ C ∈ ℬ₀, tr (rest ψ C) := by
          intro i
          rw [← Finset.mul_prod_erase ℬ _ hC₁, ← Finset.mul_prod_erase (ℬ.erase C₁) _ hC₂_in,
              ← mul_assoc]
          congr 1
          · congr 1
            · have hnd1 : dst γ₀ ∉ C₁ := Finset.disjoint_right.mp hdisj12 hdst₂
              rw [hfactor i ψ C₁, ite_eq_left (show src γ₀ ∈ C₁ from hsrc₁),
                ite_eq_right hnd1, mul_one]
            · have hns2 : src γ₀ ∉ C₂ := Finset.disjoint_left.mp hdisj12 hsrc₁
              rw [hfactor i ψ C₂, ite_eq_right hns2,
                ite_eq_left (show dst γ₀ ∈ C₂ from hdst₂), mul_one]
          · apply Finset.prod_congr rfl; intro C hC
            have hne2 : C ≠ C₂ := (Finset.mem_erase.mp hC).1
            have hC1 : C ∈ ℬ.erase C₁ := (Finset.mem_erase.mp hC).2
            have hne1 : C ≠ C₁ := (Finset.mem_erase.mp hC1).1
            have hCB : C ∈ ℬ := (Finset.mem_erase.mp hC1).2
            have hns : src γ₀ ∉ C := fun hs =>
              Finset.disjoint_left.mp (hdisj C hCB C₁ hC₁ hne1) hs hsrc₁
            have hnd : dst γ₀ ∉ C := fun hd =>
              Finset.disjoint_left.mp (hdisj C hCB C₂ hC₂ hne2) hd hdst₂
            rw [hfactor i ψ C, ite_eq_right hns, ite_eq_right hnd, mul_one, mul_one]
        rw [Finset.sum_congr rfl (fun i _ => hstep i), ← Finset.sum_mul, hmerge, hrest_union ψ,
          ← Finset.prod_insert (f := fun C => tr (rest ψ C)) hU_notMem]
      have hbiU : ℬ'.biUnion id = ℬ.biUnion id := by
        ext e
        simp only [ℬ', ℬ₀, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_erase, id_eq]
        constructor
        · rintro ⟨C, rfl | ⟨_, _, hCB⟩, heC⟩
          · rcases Finset.mem_union.mp heC with he₁ | he₂
            · exact ⟨C₁, hC₁, he₁⟩
            · exact ⟨C₂, hC₂, he₂⟩
          · exact ⟨C, hCB, heC⟩
        · rintro ⟨C, hCB, heC⟩
          by_cases h1 : C = C₁
          · exact ⟨C₁ ∪ C₂, Or.inl rfl, Finset.mem_union_left C₂ (h1 ▸ heC)⟩
          · by_cases h2 : C = C₂
            · exact ⟨C₁ ∪ C₂, Or.inl rfl, Finset.mem_union_right C₁ (h2 ▸ heC)⟩
            · exact ⟨C, Or.inr ⟨h2, h1, hCB⟩, heC⟩
      have hne' : ∀ C ∈ ℬ', C.Nonempty := by
        intro C hC
        rcases Finset.mem_insert.mp hC with rfl | hC0
        · exact (hne C₁ hC₁).mono Finset.subset_union_left
        · exact hne C (Finset.mem_erase.mp (Finset.mem_erase.mp hC0).2).2
      have hdisj' : ∀ D₁ ∈ ℬ', ∀ D₂ ∈ ℬ', D₁ ≠ D₂ → Disjoint D₁ D₂ := by
        intro D₁ hD₁ D₂ hD₂ hneD
        rcases Finset.mem_insert.mp hD₁ with rfl | hD₁0 <;>
        rcases Finset.mem_insert.mp hD₂ with rfl | hD₂0
        · exact absurd rfl hneD
        · have h2 := Finset.mem_erase.mp hD₂0
          have h1 := Finset.mem_erase.mp h2.2
          exact Finset.disjoint_union_left.mpr
            ⟨hdisj C₁ hC₁ D₂ h1.2 (Ne.symm h1.1), hdisj C₂ hC₂ D₂ h1.2 (Ne.symm h2.1)⟩
        · have h2 := Finset.mem_erase.mp hD₁0
          have h1 := Finset.mem_erase.mp h2.2
          exact Finset.disjoint_union_right.mpr
            ⟨hdisj D₁ h1.2 C₁ hC₁ h1.1, hdisj D₁ h1.2 C₂ hC₂ h2.1⟩
        · exact hdisj D₁ (Finset.mem_erase.mp (Finset.mem_erase.mp hD₁0).2).2
            D₂ (Finset.mem_erase.mp (Finset.mem_erase.mp hD₂0).2).2 hneD
      have hEnd' : ∀ γ ∈ Γ, src γ ∈ ℬ'.biUnion id ∧ dst γ ∈ ℬ'.biUnion id := by
        rw [hbiU]; exact hEndΓ
      rw [hsum_eq, ih ℬ' hne' hdisj' hEnd']
      have hconn_eq : ∀ x y : E,
          Relation.ReflTransGen (partEdgeStep src dst ℬ (insert γ₀ Γ)) x y ↔
          Relation.ReflTransGen (partEdgeStep src dst ℬ' Γ) x y := by
        intro x y
        constructor
        · intro hp
          induction hp with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hxy ihp =>
            refine ihp.trans ?_
            rcases hxy with ⟨C, hCB, hxC, hyC⟩ | ⟨γ, hγ, hdir⟩
            · by_cases h1 : C = C₁
              · exact Relation.ReflTransGen.single (Or.inl ⟨C₁ ∪ C₂, Finset.mem_insert_self _ _,
                  Finset.mem_union_left C₂ (h1 ▸ hxC), Finset.mem_union_left C₂ (h1 ▸ hyC)⟩)
              · by_cases h2 : C = C₂
                · exact Relation.ReflTransGen.single (Or.inl ⟨C₁ ∪ C₂, Finset.mem_insert_self _ _,
                    Finset.mem_union_right C₁ (h2 ▸ hxC), Finset.mem_union_right C₁ (h2 ▸ hyC)⟩)
                · exact Relation.ReflTransGen.single (Or.inl ⟨C,
                    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hCB⟩⟩),
                    hxC, hyC⟩)
            · rcases Finset.mem_insert.mp hγ with rfl | hγΓ
              · rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [← h1, ← h2]
                  exact Relation.ReflTransGen.single (Or.inl ⟨C₁ ∪ C₂, Finset.mem_insert_self _ _,
                    Finset.mem_union_left C₂ hsrc₁, Finset.mem_union_right C₁ hdst₂⟩)
                · rw [← h1, ← h2]
                  exact Relation.ReflTransGen.single (Or.inl ⟨C₁ ∪ C₂, Finset.mem_insert_self _ _,
                    Finset.mem_union_right C₁ hdst₂, Finset.mem_union_left C₂ hsrc₁⟩)
              · exact Relation.ReflTransGen.single (Or.inr ⟨γ, hγΓ, hdir⟩)
        · intro hp
          induction hp with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hxy ihp =>
            refine ihp.trans ?_
            rcases hxy with ⟨C, hC', hxC, hyC⟩ | ⟨γ, hγΓ, hdir⟩
            · rcases Finset.mem_insert.mp hC' with rfl | hC0
              · rcases Finset.mem_union.mp hxC with hx₁ | hx₂ <;>
                rcases Finset.mem_union.mp hyC with hy₁ | hy₂
                · exact Relation.ReflTransGen.single (Or.inl ⟨C₁, hC₁, hx₁, hy₁⟩)
                · exact ((Relation.ReflTransGen.single (r := partEdgeStep src dst ℬ (insert γ₀ Γ))
                    (Or.inl ⟨C₁, hC₁, hx₁, hsrc₁⟩)).tail
                    (Or.inr ⟨γ₀, Finset.mem_insert_self _ _, Or.inl ⟨rfl, rfl⟩⟩)).tail
                    (Or.inl ⟨C₂, hC₂, hdst₂, hy₂⟩)
                · exact ((Relation.ReflTransGen.single (r := partEdgeStep src dst ℬ (insert γ₀ Γ))
                    (Or.inl ⟨C₂, hC₂, hx₂, hdst₂⟩)).tail
                    (Or.inr ⟨γ₀, Finset.mem_insert_self _ _, Or.inr ⟨rfl, rfl⟩⟩)).tail
                    (Or.inl ⟨C₁, hC₁, hsrc₁, hy₁⟩)
                · exact Relation.ReflTransGen.single (Or.inl ⟨C₂, hC₂, hx₂, hy₂⟩)
              · exact Relation.ReflTransGen.single
                  (Or.inl ⟨C, (Finset.mem_erase.mp (Finset.mem_erase.mp hC0).2).2, hxC, hyC⟩)
            · exact Relation.ReflTransGen.single (Or.inr ⟨γ, Finset.mem_insert_of_mem hγΓ, hdir⟩)
      have hpc : partComps src dst ℬ' Γ = partComps src dst ℬ (insert γ₀ Γ) := by
        unfold partComps
        rw [hbiU]
        congr 1; funext e; congr 1; funext e'
        exact propext (hconn_eq e e').symm
      rw [hpc]

/-- **Multigraph Trace-Dual Contraction Theorem (`traceGraphSum_eq_prod_comps`):**
Contracting all virtual edge indices in a multigraph `(S, Γ)` evaluates to the product over the
connected components `B ∈ graphComps src dst S Γ` of `tr (∏ e ∈ B, a e)`. -/
theorem traceGraphSum_eq_prod_comps {k K ι E VEdge : Type*}
    [Field k] [Field K] [Algebra k K] [Fintype ι] [DecidableEq E] [DecidableEq VEdge]
    (tr : K →ₗ[k] k) (b f : ι → K)
    (hmerge : ∀ x y : K, ∑ i : ι, tr (x * b i) * tr (y * f i) = tr (x * y))
    (hsum : ∑ i : ι, b i * f i = 1)
    (src dst : VEdge → E) (S : Finset E) (Γ : Finset VEdge)
    (hEnd : ∀ γ ∈ Γ, src γ ∈ S ∧ dst γ ∈ S) (a : E → K) :
    traceGraphSum tr b f src dst S Γ a =
      ∏ B ∈ graphComps src dst S Γ, tr (∏ e ∈ B, a e) := by
  let ℬ₀ : Finset (Finset E) := S.image (fun e => ({e} : Finset E))
  have hbiU : ℬ₀.biUnion id = S := by
    ext e; simp [ℬ₀]
  have hne : ∀ C ∈ ℬ₀, C.Nonempty := by
    intro C hC; rcases Finset.mem_image.mp hC with ⟨e, _, rfl⟩; exact ⟨e, Finset.mem_singleton_self e⟩
  have hdisj : ∀ C₁ ∈ ℬ₀, ∀ C₂ ∈ ℬ₀, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ h₁ C₂ h₂ hneC
    rcases Finset.mem_image.mp h₁ with ⟨e₁, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨e₂, _, rfl⟩
    have hneE : e₁ ≠ e₂ := fun h => hneC (by rw [h])
    exact Finset.disjoint_singleton.mpr hneE
  have hEnd' : ∀ γ ∈ Γ, src γ ∈ ℬ₀.biUnion id ∧ dst γ ∈ ℬ₀.biUnion id := by
    rw [hbiU]; exact hEnd
  have hL : traceGraphSum tr b f src dst S Γ a =
      tracePartitionSum tr b f src dst ℬ₀ Γ (fun C => ∏ e ∈ C, a e) := by
    unfold traceGraphSum tracePartitionSum
    apply Finset.sum_congr rfl; intro φ _
    rw [Finset.prod_image (fun x _ y _ h => Finset.singleton_injective h)]
    apply Finset.prod_congr rfl; intro e _
    simp only [Finset.prod_singleton, Finset.mem_singleton]
  have hconn : ∀ x y : E,
      Relation.ReflTransGen (partEdgeStep src dst ℬ₀ Γ) x y ↔
      Relation.ReflTransGen (fun u v => ∃ γ ∈ Γ, (src γ = u ∧ dst γ = v) ∨ (src γ = v ∧ dst γ = u)) x y := by
    intro x y
    constructor
    · intro hp
      induction hp with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep with ⟨C, hC, huC, hvC⟩ | hγ
        · rcases Finset.mem_image.mp hC with ⟨e, _, rfl⟩
          have hu := Finset.mem_singleton.mp huC
          have hv := Finset.mem_singleton.mp hvC
          rw [hv, ← hu]; exact ih
        · exact ih.tail hγ
    · intro hp
      exact Relation.ReflTransGen.mono (fun _ _ h => Or.inr h) x y hp
  have hR : partComps src dst ℬ₀ Γ = graphComps src dst S Γ := by
    unfold partComps graphComps
    rw [hbiU]
    congr 1; funext e; congr 1; funext e'
    exact propext (hconn e e')
  rw [hL, tracePartitionSum_eq_prod_partComps tr b f hmerge hsum src dst a Γ ℬ₀ hne hdisj hEnd', hR]

/-! #### Star Virtual-Edge Expansion `D_l × [n]^{d_l - 1}` & Trace Transfer -/

/-- Designated owner site of a leg `l` (whenever `incFactors inc l` is nonempty). -/
noncomputable def legOwner {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (l : L) (h : (incFactors inc l).Nonempty) : E :=
  h.choose

lemma legOwner_mem {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (l : L) (h : (incFactors inc l).Nonempty) :
    legOwner inc l h ∈ incFactors inc l :=
  h.choose_spec

lemma legOwner_inc {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (l : L) (h : (incFactors inc l).Nonempty) :
    l ∈ inc (legOwner inc l h) :=
  (Finset.mem_filter.mp (legOwner_mem inc l h)).2

/-- Predicate stating that site `e` is the designated owner of leg `l`. -/
def isLegOwner {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (l : L) (e : E) : Prop :=
  ∃ h : (incFactors inc l).Nonempty, legOwner inc l h = e

/-- Non-owner sites incident to leg `l`: cardinality is `d_l - 1`. -/
noncomputable def otherInc {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (l : L) : Finset E :=
  if h : (incFactors inc l).Nonempty then (incFactors inc l).erase (legOwner inc l h) else ∅

lemma card_otherInc {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (l : L) :
    (otherInc inc l).card = legDeg inc l - 1 := by
  unfold otherInc legDeg
  by_cases h : (incFactors inc l).Nonempty
  · simp only [h, ↓reduceDIte, Finset.card_erase_of_mem (legOwner_mem inc l h)]
  · have hemp : incFactors inc l = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp only [h, ↓reduceDIte]
    rw [hemp]
    simp

/-- Expanded leg domain `D_l × [n]^{d_l - 1}` for trace-dual descent. -/
abbrev TraceExpandDom {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (Dom : L → Type) (ι : Type) (l : L) : Type :=
  Dom l × (otherInc inc l → ι)

lemma card_traceExpandDom {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (Dom : L → Type) [∀ l, Fintype (Dom l)]
    (ι : Type) [Fintype ι] (l : L) :
    Fintype.card (TraceExpandDom inc Dom ι l) =
      Fintype.card (Dom l) * (Fintype.card ι) ^ (legDeg inc l - 1) := by
  simp only [TraceExpandDom, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, card_otherInc]

/-- Virtual edges of the star expansion: pairs `(l, u)` where `u ∈ otherInc inc l`. -/
abbrev StarVEdge {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) : Type :=
  Σ l : L, otherInc inc l

lemma starVEdge_nonempty {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (γ : StarVEdge inc) : (incFactors inc γ.1).Nonempty := by
  by_contra h
  have hemp : otherInc inc γ.1 = ∅ := by simp [otherInc, h]
  set u : E := γ.2.val
  have hmem : u ∈ otherInc inc γ.1 := γ.2.2
  rw [hemp] at hmem
  exact Finset.notMem_empty u hmem

/-- Owner endpoint of a star virtual edge. -/
noncomputable def starSrc {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (γ : StarVEdge inc) : E :=
  legOwner inc γ.1 (starVEdge_nonempty inc γ)

/-- Non-owner endpoint of a star virtual edge. -/
def starDst {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (γ : StarVEdge inc) : E :=
  γ.2.1

lemma starSrc_inc {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (γ : StarVEdge inc) : γ.1 ∈ inc (starSrc inc γ) :=
  legOwner_inc inc γ.1 (starVEdge_nonempty inc γ)

lemma starDst_inc {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (γ : StarVEdge inc) : γ.1 ∈ inc (starDst inc γ) := by
  have hmem : starDst inc γ ∈ otherInc inc γ.1 := γ.2.2
  unfold otherInc at hmem
  simp only [starVEdge_nonempty inc γ, ↓reduceDIte] at hmem
  exact (Finset.mem_filter.mp (Finset.mem_erase.mp hmem).2).2

/-- Local trace-dual phase factor contributed by leg `l` at site `e`. -/
noncomputable def legPhaseFactor {K ι E L : Type} [Field K]
    [Fintype E] [DecidableEq E] [DecidableEq L]
    (b f : ι → K) (inc : E → Finset L) (e : E) (l : L) (g : otherInc inc l → ι) : K :=
  (if isLegOwner inc l e then ∏ u : otherInc inc l, b (g u) else 1) *
  (if hu : e ∈ otherInc inc l then f (g ⟨e, hu⟩) else 1)

/-- Lifted `k`-valued factor tensor at site `e` with shared multiplier `c : E → K`. -/
noncomputable def traceLiftTensor {k K ι E L : Type} [Field k] [Field K] [Algebra k K]
    [Fintype E] [DecidableEq E] [DecidableEq L] {Dom : L → Type}
    (tr : K →ₗ[k] k) (b f : ι → K) (inc : E → Finset L) (c : E → K)
    (T : ∀ e : E, HNTensorK K Dom (inc e)) (e : E) :
    HNTensorK k (TraceExpandDom inc Dom ι) (inc e) :=
  fun z =>
    tr (c e * T e (fun l => (z l).1) * ∏ l : inc e, legPhaseFactor b f inc e l.val (z l).2)

/-- Open-leg phase multiplier accumulated by a site `e` from fixed open legs `O`. -/
noncomputable def siteOpenPhase {K ι E L : Type} [Field K]
    [Fintype E] [DecidableEq E] [DecidableEq L] {Dom : L → Type}
    (b f : ι → K) (inc : E → Finset L) (O : Finset L)
    (z : LegAssign (TraceExpandDom inc Dom ι) O) (e : E) : K :=
  ∏ l : inc e, if hO : l.val ∈ O then legPhaseFactor b f inc e l.val (z ⟨l.val, hO⟩).2 else 1

/-- **Component Contraction Law for `traceLiftTensor`:**
For any boundary-closed premise `(A, O)` and any component `B ∈ internalComps inc A O`, the
lifted `k`-tensor contraction on `(B, O)` equals `tr (shared_open_coeff * evalSubTNK inc T B O z₁)`. -/
theorem evalSubTNK_traceLift_component {k K ι E L : Type} [Field k] [Field K] [Algebra k K]
    [Fintype ι] [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (tr : K →ₗ[k] k) (b f : ι → K)
    (hmerge : ∀ x y : K, ∑ i : ι, tr (x * b i) * tr (y * f i) = tr (x * y))
    (hsum : ∑ i : ι, b i * f i = 1)
    (inc : E → Finset L) (c : E → K) (T : ∀ e : E, HNTensorK K Dom (inc e))
    {A : Finset E} {O : Finset L} (hBnd : IsBoundaryClosedAny inc A O)
    {B : Finset E} (hB : B ∈ internalComps inc A O)
    (z : LegAssign (TraceExpandDom inc Dom ι) O) :
    evalSubTNK inc (traceLiftTensor tr b f inc c T) B O z =
      tr ((∏ e ∈ B, c e * siteOpenPhase b f inc O z e) *
          evalSubTNK inc T B O (fun l => (z l).1)) := by
  set W : Finset L := (B.biUnion inc) \ O
  set Γ : Finset (StarVEdge inc) := Finset.univ.filter (fun γ : StarVEdge inc => γ.1 ∈ W)
  have hBndB : ∀ l ∈ W, ∀ e : E, l ∈ inc e → e ∈ B := by
    intro l hlW e hle
    rcases Finset.mem_sdiff.mp hlW with ⟨hlB, hlO⟩
    rcases Finset.mem_biUnion.mp hlB with ⟨e₀, he₀, hle₀⟩
    have hlA : l ∈ (A.biUnion inc) \ O :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e₀, internalComps_subset inc hB he₀, hle₀⟩, hlO⟩
    exact internalComps_closed_leg inc hB he₀ (hBnd l hlA e hle) hlA hle₀ hle
  have hEnd : ∀ γ ∈ Γ, starSrc inc γ ∈ B ∧ starDst inc γ ∈ B := by
    intro γ hγ
    have hlW : γ.1 ∈ W := (Finset.mem_filter.mp hγ).2
    exact ⟨hBndB γ.1 hlW (starSrc inc γ) (starSrc_inc inc γ),
           hBndB γ.1 hlW (starDst inc γ) (starDst_inc inc γ)⟩
  -- Equivalence splitting internal assignments on `W` into `(original payloads, virtual edge colors)`
  let eW : LegAssign (TraceExpandDom inc Dom ι) W ≃ LegAssign Dom W × (↥Γ → ι) :=
    { toFun := fun w =>
        (fun l => (w l).1,
         fun γ => (w ⟨γ.val.1, (Finset.mem_filter.mp γ.2).2⟩).2 γ.val.2)
      invFun := fun p l =>
        (p.1 l, fun u => p.2 ⟨⟨l.val, u⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  -- Reindexing internal leg phase products into virtual edge products over `Γ`
  have hPhaseReindex : ∀ (φ : ↥Γ → ι) (e : B),
      (∏ l : inc e.val,
        if hO : l.val ∈ O then (1 : K)
        else legPhaseFactor b f inc e.val l.val
          (fun u => φ ⟨⟨l.val, u⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, hO⟩⟩⟩)) =
      (∏ γ : ↥Γ, if starSrc inc γ.val = e.val then b (φ γ) else 1) *
      (∏ γ : ↥Γ, if starDst inc γ.val = e.val then f (φ γ) else 1) := by
    intro φ e
    have hsplit : ∀ l : inc e.val,
        (if hO : l.val ∈ O then (1 : K)
         else legPhaseFactor b f inc e.val l.val
           (fun u => φ ⟨⟨l.val, u⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
             Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, hO⟩⟩⟩)) =
        (if hO : l.val ∈ O then (1 : K)
         else if isLegOwner inc l.val e.val then
           ∏ u : otherInc inc l.val, b (φ ⟨⟨l.val, u⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
             Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, hO⟩⟩⟩) else 1) *
        (if hO : l.val ∈ O then (1 : K)
         else if hu : e.val ∈ otherInc inc l.val then
           f (φ ⟨⟨l.val, ⟨e.val, hu⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
             Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, hO⟩⟩⟩) else 1) := by
      intro l
      by_cases hO : l.val ∈ O
      · simp only [hO, ↓reduceDIte, mul_one]
      · simp only [hO, ↓reduceDIte, legPhaseFactor]
    rw [Finset.prod_congr rfl (fun l _ => hsplit l), Finset.prod_mul_distrib]
    congr 1
    · -- Source (owner) product
      have hL1 : (∏ l : inc e.val,
          if hO : l.val ∈ O then (1 : K)
          else if isLegOwner inc l.val e.val then
            ∏ u : otherInc inc l.val, b (φ ⟨⟨l.val, u⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, hO⟩⟩⟩) else 1) =
        ∏ l : ↥W, if isLegOwner inc l.val e.val then
          ∏ u : otherInc inc l.val, b (φ ⟨⟨l.val, u⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩⟩) else 1 := by
        refine Finset.prod_bij_ne_one
          (fun l _ hne => ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩,
            fun hO => hne (by simp only [hO, ↓reduceDIte])⟩⟩)
          (fun _ _ _ => Finset.mem_univ _)
          (fun _ _ _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : ↥W → L) h))
          (fun l _ hne => by
            have hown : isLegOwner inc l.val e.val := by
              by_contra hno; exact hne (by simp only [hno, ↓reduceIte])
            have hle : l.val ∈ inc e.val := by
              rcases hown with ⟨hnon, heq⟩; rw [← heq]; exact legOwner_inc inc l.val hnon
            have hnotO : l.val ∉ O := (Finset.mem_sdiff.mp l.2).2
            refine ⟨⟨l.val, hle⟩, Finset.mem_univ _, ?_, Subtype.ext rfl⟩
            simpa only [hnotO, ↓reduceDIte] using hne)
          (fun l _ hne => by
            have hnotO : l.val ∉ O := fun hO => hne (by simp only [hO, ↓reduceDIte])
            simp only [hnotO, ↓reduceDIte])
      rw [hL1]
      have hΓsplit : (∏ γ : ↥Γ, if starSrc inc γ.val = e.val then b (φ γ) else 1) =
          ∏ l : ↥W, ∏ u : otherInc inc l.val,
            if starSrc inc ⟨l.val, u⟩ = e.val then
              b (φ ⟨⟨l.val, u⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩⟩) else 1 := by
        let eS : (Σ l : ↥W, otherInc inc l.val) ≃ ↥Γ :=
          { toFun := fun p => ⟨⟨p.1.val, p.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1.2⟩⟩
            invFun := fun γ => ⟨⟨γ.val.1, (Finset.mem_filter.mp γ.2).2⟩, γ.val.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Equiv.prod_comp eS, Fintype.prod_sigma]
        rfl
      rw [hΓsplit]
      apply Finset.prod_congr rfl; intro l _
      by_cases hown : isLegOwner inc l.val e.val
      · simp only [hown, ↓reduceIte]
        apply Finset.prod_congr rfl; intro u _
        have hsrc : starSrc inc ⟨l.val, u⟩ = e.val := by
          rcases hown with ⟨_, he⟩; exact he
        simp only [hsrc, ↓reduceIte]
      · simp only [hown, ↓reduceIte]
        symm; apply Finset.prod_eq_one; intro u _
        have hnsrc : starSrc inc ⟨l.val, u⟩ ≠ e.val := fun h => hown ⟨starVEdge_nonempty inc ⟨l.val, u⟩, h⟩
        simp only [hnsrc, ↓reduceIte]
    · -- Destination (non-owner) product
      have hR1 : (∏ l : inc e.val,
          if hO : l.val ∈ O then (1 : K)
          else if hu : e.val ∈ otherInc inc l.val then
            f (φ ⟨⟨l.val, ⟨e.val, hu⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, hO⟩⟩⟩) else 1) =
        ∏ l : ↥W, if hu : e.val ∈ otherInc inc l.val then
          f (φ ⟨⟨l.val, ⟨e.val, hu⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩⟩) else 1 := by
        refine Finset.prod_bij_ne_one
          (fun l _ hne => ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩,
            fun hO => hne (by simp only [hO, ↓reduceDIte])⟩⟩)
          (fun _ _ _ => Finset.mem_univ _)
          (fun _ _ _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : ↥W → L) h))
          (fun l _ hne => by
            have hu : e.val ∈ otherInc inc l.val := by
              by_contra hno; exact hne (by simp only [hno, ↓reduceDIte])
            have hle : l.val ∈ inc e.val := starDst_inc inc ⟨l.val, ⟨e.val, hu⟩⟩
            have hnotO : l.val ∉ O := (Finset.mem_sdiff.mp l.2).2
            refine ⟨⟨l.val, hle⟩, Finset.mem_univ _, ?_, Subtype.ext rfl⟩
            simpa only [hnotO, ↓reduceDIte] using hne)
          (fun l _ hne => by
            have hnotO : l.val ∉ O := fun hO => hne (by simp only [hO, ↓reduceDIte])
            simp only [hnotO, ↓reduceDIte])
      rw [hR1]
      have hΓsplit : (∏ γ : ↥Γ, if starDst inc γ.val = e.val then f (φ γ) else 1) =
          ∏ l : ↥W, ∏ u : otherInc inc l.val,
            if u.val = e.val then
              f (φ ⟨⟨l.val, u⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩⟩) else 1 := by
        let eS : (Σ l : ↥W, otherInc inc l.val) ≃ ↥Γ :=
          { toFun := fun p => ⟨⟨p.1.val, p.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1.2⟩⟩
            invFun := fun γ => ⟨⟨γ.val.1, (Finset.mem_filter.mp γ.2).2⟩, γ.val.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Equiv.prod_comp eS, Fintype.prod_sigma]
        rfl
      rw [hΓsplit]
      apply Finset.prod_congr rfl; intro l _
      by_cases hu : e.val ∈ otherInc inc l.val
      · simp only [hu, ↓reduceDIte]
        symm
        rw [Finset.prod_eq_single ⟨e.val, hu⟩]
        · simp
        · intro u _ hne
          have hnev : u.val ≠ e.val := fun h => hne (Subtype.ext h)
          simp only [hnev, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hu, ↓reduceDIte]
        symm
        apply Finset.prod_eq_one; intro u _
        have hnev : u.val ≠ e.val := fun h => hu (h ▸ u.2)
        simp only [hnev, ↓reduceIte]
  -- Connectedness of `(B, Γ)`: `graphComps = {B}`
  have hB_conn : graphComps (starSrc inc) (starDst inc) B Γ = {B} := by
    have hstar : ∀ x ∈ B, ∀ y ∈ B,
        Relation.ReflTransGen (fun u v => ∃ γ ∈ Γ,
          (starSrc inc γ = u ∧ starDst inc γ = v) ∨ (starSrc inc γ = v ∧ starDst inc γ = u)) x y := by
      rcases Finset.mem_image.mp hB with ⟨e₀, _, hBeq⟩
      have hpair : ∀ x ∈ B, ∀ y ∈ B, Relation.ReflTransGen (internalAdj inc A O) x y := by
        intro x hx y hy
        rw [← hBeq] at hx hy
        exact (internalConn_symm (Finset.mem_filter.mp hx).2).trans (Finset.mem_filter.mp hy).2
      intro x hx y hy
      have hpath := hpair x hx y hy
      have hlift : ∀ u v, Relation.ReflTransGen (internalAdj inc A O) u v → u ∈ B →
          Relation.ReflTransGen (fun p q => ∃ γ ∈ Γ,
            (starSrc inc γ = p ∧ starDst inc γ = q) ∨ (starSrc inc γ = q ∧ starDst inc γ = p)) u v := by
        intro u v hp
        induction hp with
        | refl => intro _; exact Relation.ReflTransGen.refl
        | @tail p q hup hpq ih =>
          intro huB
          have hpB : p ∈ B := by
            rw [← hBeq] at huB ⊢
            exact Finset.mem_filter.mpr ⟨hpq.1, (Finset.mem_filter.mp huB).2.trans hup⟩
          rcases hpq with ⟨_, _, l, hlAO, hlp, hlq⟩
          have hlW : l ∈ W :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨p, hpB, hlp⟩, (Finset.mem_sdiff.mp hlAO).2⟩
          have hnon : (incFactors inc l).Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlp⟩⟩
          set o := legOwner inc l hnon
          have htoOwner : ∀ z, l ∈ inc z →
              Relation.ReflTransGen (fun r s => ∃ γ ∈ Γ,
                (starSrc inc γ = r ∧ starDst inc γ = s) ∨ (starSrc inc γ = s ∧ starDst inc γ = r)) z o := by
            intro z hlz
            by_cases hzo : z = o
            · rw [hzo]
            · have hzOther : z ∈ otherInc inc l := by
                unfold otherInc
                simp only [hnon, ↓reduceDIte]
                exact Finset.mem_erase.mpr ⟨hzo, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hlz⟩⟩
              refine Relation.ReflTransGen.single ⟨⟨l, ⟨z, hzOther⟩⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlW⟩, Or.inr ⟨rfl, rfl⟩⟩
          have hfromOwner : ∀ z, l ∈ inc z →
              Relation.ReflTransGen (fun r s => ∃ γ ∈ Γ,
                (starSrc inc γ = r ∧ starDst inc γ = s) ∨ (starSrc inc γ = s ∧ starDst inc γ = r)) o z := by
            intro z hlz
            by_cases hzo : z = o
            · rw [hzo]
            · have hzOther : z ∈ otherInc inc l := by
                unfold otherInc
                simp only [hnon, ↓reduceDIte]
                exact Finset.mem_erase.mpr ⟨hzo, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hlz⟩⟩
              refine Relation.ReflTransGen.single ⟨⟨l, ⟨z, hzOther⟩⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlW⟩, Or.inl ⟨rfl, rfl⟩⟩
          exact (ih huB).trans ((htoOwner p hlp).trans (hfromOwner q hlq))
      exact hlift x y hpath hx
    rcases internalComps_nonempty inc hB with ⟨e₀, he₀⟩
    ext C
    simp only [graphComps, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨e, heB, rfl⟩
      ext y; simp only [Finset.mem_filter]
      exact ⟨fun h => h.1, fun hy => ⟨hy, hstar e heB y hy⟩⟩
    · rintro rfl
      refine ⟨e₀, he₀, ?_⟩
      ext y; simp only [Finset.mem_filter]
      exact ⟨fun h => h.1, fun hy => ⟨hy, hstar e₀ he₀ y hy⟩⟩
  -- Assemble the full contraction!
  unfold evalSubTNK traceLiftTensor
  rw [← Equiv.sum_comp eW.symm, Fintype.sum_prod_type]
  let step (w₁ : LegAssign Dom W) (φ : ↥Γ → ι) (e : B) (l : inc e.val) :
      TraceExpandDom inc Dom ι l.val :=
    if hO : l.val ∈ O then z ⟨l.val, hO⟩
    else eW.symm (w₁, φ) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, hO⟩⟩
  have hinner : ∀ w₁ : LegAssign Dom W,
      (∑ φ : ↥Γ → ι,
        ∏ e : B, tr (c e.val *
          T e.val (fun l => (step w₁ φ e l).1) *
          ∏ l : inc e.val, legPhaseFactor b f inc e.val l.val (step w₁ φ e l).2)) =
      tr ((∏ e ∈ B, c e * siteOpenPhase b f inc O z e) *
          ∏ e : B, T e.val (fun l => if hO : l.val ∈ O then (z ⟨l.val, hO⟩).1
            else w₁ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, hO⟩⟩)) := by
    intro w₁
    let a : E → K := fun e =>
      if he : e ∈ B then
        c e * siteOpenPhase b f inc O z e *
        T e (fun l => if hO : l.val ∈ O then (z ⟨l.val, hO⟩).1
          else w₁ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, he, l.2⟩, hO⟩⟩)
      else 1
    have hEqSum : (∑ φ : ↥Γ → ι,
        ∏ e : B, tr (c e.val *
          T e.val (fun l => (step w₁ φ e l).1) *
          ∏ l : inc e.val, legPhaseFactor b f inc e.val l.val (step w₁ φ e l).2)) =
        traceGraphSum tr b f (starSrc inc) (starDst inc) B Γ a := by
      unfold traceGraphSum
      refine Finset.sum_congr (by ext _; simp only [Finset.mem_univ]) fun φ _ => ?_
      rw [← Finset.prod_coe_sort B]
      apply Finset.prod_congr rfl; intro e _
      congr 1
      have hTarg : (fun l : inc e.val => (step w₁ φ e l).1) =
          (fun l : inc e.val => if hO : l.val ∈ O then (z ⟨l.val, hO⟩).1
            else w₁ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, hO⟩⟩) := by
        funext l
        dsimp only [step, eW, Equiv.coe_fn_symm_mk]
        by_cases hO : l.val ∈ O
        · simp only [hO, ↓reduceDIte]
        · simp only [hO, ↓reduceDIte]
      have hPhSplit : (∏ l : inc e.val, legPhaseFactor b f inc e.val l.val (step w₁ φ e l).2) =
          siteOpenPhase b f inc O z e.val *
          ((∏ γ : ↥Γ, if starSrc inc γ.val = e.val then b (φ γ) else 1) *
           (∏ γ : ↥Γ, if starDst inc γ.val = e.val then f (φ γ) else 1)) := by
        rw [← hPhaseReindex φ e]
        unfold siteOpenPhase
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro l _
        dsimp only [step, eW, Equiv.coe_fn_symm_mk]
        by_cases hO : l.val ∈ O
        · simp only [hO, ↓reduceDIte, mul_one]
        · simp only [hO, ↓reduceDIte, one_mul]
      rw [hTarg, hPhSplit]
      simp only [a, e.2, ↓reduceDIte]
      ring
    rw [hEqSum, traceGraphSum_eq_prod_comps tr b f hmerge hsum (starSrc inc) (starDst inc) B Γ hEnd a,
      hB_conn, Finset.prod_singleton]
    congr 1
    rw [← Finset.prod_coe_sort B (fun e => a e), ← Finset.prod_coe_sort B (fun e => c e * siteOpenPhase b f inc O z e),
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro e _
    simp only [a, e.2, ↓reduceDIte]
  rw [Finset.sum_congr rfl (fun w₁ _ => hinner w₁), ← map_sum, ← Finset.mul_sum]

/-- **Generic Trace-Dual Descent (`traceTransfer_of_dualBasis`):**
Given any `k`-linear functional `tr : K →ₗ[k] k` and finite dual pair `(b, f : ι → K)` satisfying
`trace_dual_merge`, `trace_dual_sum_one`, and `trace_basis_expand`, any boundary-closed
`ComponentTensorTwin K inc Prem` descends to `ComponentTensorTwin k inc Prem` on `TraceExpandDom`. -/
theorem traceTransfer_of_dualBasis {k K ι : Type} [Field k] [Field K] [Algebra k K]
    [Fintype ι]
    (tr : K →ₗ[k] k) (b f : ι → K)
    (hmerge : ∀ x y : K, ∑ i : ι, tr (x * b i) * tr (y * f i) = tr (x * y))
    (hsum : ∑ i : ι, b i * f i = 1)
    (hexpand : ∀ x : K, ∑ i : ι, tr (x * b i) • f i = x)
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (hBnd : ∀ p ∈ Prem, IsBoundaryClosedAny inc p.1 p.2)
    (tw : ComponentTensorTwin K inc Prem) :
    Nonempty (ComponentTensorTwin k inc Prem) := by
  set 𝒞 := internalComps inc (Finset.univ : Finset E) ∅
  -- Choose one representative site in each full component `B ∈ 𝒞`
  let rep : 𝒞 → E := fun B => (internalComps_nonempty inc B.2).choose
  have hrep_mem : ∀ B : 𝒞, rep B ∈ B.val := fun B => (internalComps_nonempty inc B.2).choose_spec
  have hrep_inj : Function.Injective rep := by
    intro B₁ B₂ h
    by_contra hne
    exact Finset.disjoint_left.mp
      (internalComps_disjoint inc B₁.2 B₂.2 (fun heq => hne (Subtype.ext heq)))
      (hrep_mem B₁) (h ▸ hrep_mem B₂)
  -- For any choice `idx : 𝒞 → ι`, define the site multiplier `c_idx`
  let cOf : (𝒞 → ι) → E → K := fun idx e =>
    if h : ∃ B : 𝒞, rep B = e then b (idx (Classical.choose h)) else 1
  have hprod_c : ∀ (idx : 𝒞 → ι) (B : 𝒞), (∏ e ∈ B.val, cOf idx e) = b (idx B) := by
    intro idx B
    rw [Finset.prod_eq_single (rep B)]
    · have hex : ∃ B' : 𝒞, rep B' = rep B := ⟨B, rfl⟩
      simp only [cOf, hex, ↓reduceDIte]
      rw [hrep_inj (Classical.choose_spec hex)]
    · intro e he hne
      have hno : ¬ ∃ B' : 𝒞, rep B' = e := by
        rintro ⟨B', rfl⟩
        have hEq : B' = B := by
          by_contra hneB
          exact Finset.disjoint_left.mp
            (internalComps_disjoint inc B'.2 B.2 (fun h => hneB (Subtype.ext h)))
            (hrep_mem B') he
        exact hne (congrArg rep hEq)
      simp only [cOf, hno, ↓reduceDIte]
    · intro h; exact absurd (hrep_mem B) h
  -- Check that SOME `idx : 𝒞 → ι` separates the full scalar contraction!
  have hFullBnd : IsBoundaryClosedAny inc (Finset.univ : Finset E) ∅ :=
    fun _ _ e _ => Finset.mem_univ e
  have hEmptyOpen : ∀ e : E, siteOpenPhase b f inc ∅ (emptyLegAssign (Dom := TraceExpandDom inc tw.Dom ι)) e = 1 := by
    intro e
    unfold siteOpenPhase
    exact Finset.prod_eq_one (fun l _ => by simp only [Finset.notMem_empty, ↓reduceDIte])
  have hFullVal : ∀ (idx : 𝒞 → ι) (T : ∀ e : E, HNTensorK K tw.Dom (inc e)),
      evalFullTNK inc (traceLiftTensor tr b f inc (cOf idx) T) ∅ emptyLegAssign =
        ∏ B : 𝒞, tr (evalSubTNK inc T B.val ∅ emptyLegAssign * b (idx B)) := by
    intro idx T
    unfold evalFullTNK
    rw [evalSubTNK_eq_prod_internalComps, ← Finset.prod_coe_sort 𝒞]
    apply Finset.prod_congr rfl; intro B _
    rw [evalSubTNK_traceLift_component tr b f hmerge hsum inc (cOf idx) T hFullBnd B.2]
    have hph : (∏ e ∈ B.val, cOf idx e * siteOpenPhase (Dom := tw.Dom) b f inc ∅ emptyLegAssign e) = b (idx B) := by
      simp_rw [hEmptyOpen, mul_one]
      exact hprod_c idx B
    have he0 : (fun l : (∅ : Finset L) => (emptyLegAssign (Dom := TraceExpandDom inc tw.Dom ι) l).1) =
        emptyLegAssign := funext (fun l => False.elim (Finset.notMem_empty l.val l.2))
    rw [hph, he0, mul_comm]
  have hex_idx : ∃ idx : 𝒞 → ι,
      evalFullTNK inc (traceLiftTensor tr b f inc (cOf idx) tw.T₁) ∅ ≠
      evalFullTNK inc (traceLiftTensor tr b f inc (cOf idx) tw.T₂) ∅ := by
    by_contra hno
    have hall : ∀ idx : 𝒞 → ι,
        (∏ B : 𝒞, tr (evalSubTNK inc tw.T₁ B.val ∅ emptyLegAssign * b (idx B))) =
        (∏ B : 𝒞, tr (evalSubTNK inc tw.T₂ B.val ∅ emptyLegAssign * b (idx B))) := by
      intro idx
      have heq : evalFullTNK inc (traceLiftTensor tr b f inc (cOf idx) tw.T₁) ∅ =
          evalFullTNK inc (traceLiftTensor tr b f inc (cOf idx) tw.T₂) ∅ :=
        by_contra fun hne => hno ⟨idx, hne⟩
      have hpt := congrFun heq emptyLegAssign
      rwa [hFullVal idx tw.T₁, hFullVal idx tw.T₂] at hpt
    have hreconstruct : ∀ (T : ∀ e : E, HNTensorK K tw.Dom (inc e)),
        (∑ idx : 𝒞 → ι,
          (∏ B : 𝒞, tr (evalSubTNK inc T B.val ∅ emptyLegAssign * b (idx B))) •
            (∏ B : 𝒞, f (idx B))) =
        evalFullTNK inc T ∅ emptyLegAssign := by
      intro T
      have hterm : ∀ idx : 𝒞 → ι,
          (∏ B : 𝒞, tr (evalSubTNK inc T B.val ∅ emptyLegAssign * b (idx B))) • (∏ B : 𝒞, f (idx B)) =
          ∏ B : 𝒞, tr (evalSubTNK inc T B.val ∅ emptyLegAssign * b (idx B)) • f (idx B) := by
        intro idx
        simp only [Algebra.smul_def, map_prod, Finset.prod_mul_distrib]
      let g : 𝒞 → ι → K := fun B i => tr (evalSubTNK inc T B.val ∅ emptyLegAssign * b i) • f i
      rw [Finset.sum_congr rfl (fun idx _ => hterm idx)]
      change (∑ idx : 𝒞 → ι, ∏ B : 𝒞, g B (idx B)) = _
      rw [← Fintype.prod_sum g]
      dsimp only [g]
      simp_rw [hexpand]
      unfold evalFullTNK
      rw [evalSubTNK_eq_prod_internalComps, ← Finset.prod_coe_sort 𝒞]
    have hFullEq : evalFullTNK inc tw.T₁ ∅ emptyLegAssign = evalFullTNK inc tw.T₂ ∅ emptyLegAssign := by
      rw [← hreconstruct tw.T₁, ← hreconstruct tw.T₂]
      apply Finset.sum_congr rfl; intro idx _
      rw [hall idx]
    apply tw.fullNeq
    funext x
    have hx : x = emptyLegAssign := funext (fun l => False.elim (Finset.notMem_empty l.val l.2))
    rw [hx]; exact hFullEq
  rcases hex_idx with ⟨idx, hFullSep⟩
  refine ⟨{
    Dom := TraceExpandDom inc tw.Dom ι
    fin := fun _ => inferInstance
    dec := fun _ => inferInstance
    T₁ := traceLiftTensor tr b f inc (cOf idx) tw.T₁
    T₂ := traceLiftTensor tr b f inc (cOf idx) tw.T₂
    compPremEq := fun p hp B hB => by
      funext z
      rw [evalSubTNK_traceLift_component tr b f hmerge hsum inc (cOf idx) tw.T₁ (hBnd p hp) hB z,
          evalSubTNK_traceLift_component tr b f hmerge hsum inc (cOf idx) tw.T₂ (hBnd p hp) hB z,
          tw.compPremEq p hp B hB]
    fullNeq := hFullSep }⟩

/-- **HEADLINE THEOREM 2A (`traceTransfer_componentTwin`):**
Any boundary-closed `ComponentTensorTwin K inc Prem` over a finite separable field extension `K / k`
descends to a `ComponentTensorTwin k inc Prem` on expanded leg alphabets `D_l × [n]^{d_l - 1}`. -/
theorem traceTransfer_componentTwin
    {k K : Type} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K]
    [Algebra.IsSeparable k K]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (hBnd : ∀ p ∈ Prem, IsBoundaryClosedAny inc p.1 p.2)
    (tw : ComponentTensorTwin K inc Prem) :
    Nonempty (ComponentTensorTwin k inc Prem) := by
  let b := Module.finBasis k K
  exact traceTransfer_of_dualBasis (Algebra.trace k K) b b.traceDual
    (trace_dual_merge b) (trace_dual_sum_one b) (trace_basis_expand b) hBnd tw

/-- **HEADLINE THEOREM 2B (`complexComponentTwin_real`):**
Every boundary-closed complex `ComponentTensorTwin ℂ inc Prem` descends directly to a real
`ComponentTensorTwin ℝ inc Prem` (via the `ℂ / ℝ` trace `z ↦ 2 * z.re`, basis `(1, I)`, dual
`(1/2, -I/2)`). -/
theorem complexComponentTwin_real
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (hBnd : ∀ p ∈ Prem, IsBoundaryClosedAny inc p.1 p.2)
    (tw : ComponentTensorTwin ℂ inc Prem) :
    Nonempty (ComponentTensorTwin ℝ inc Prem) := by
  let trC : ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun z => 2 * z.re
      map_add' := fun x y => by simp; ring
      map_smul' := fun r x => by simp [Complex.real_smul]; ring }
  let bC : Fin 2 → ℂ := ![⟨1, 0⟩, ⟨0, 1⟩]
  let fC : Fin 2 → ℂ := ![⟨1 / 2, 0⟩, ⟨0, -(1 / 2)⟩]
  refine traceTransfer_of_dualBasis trC bC fC ?_ ?_ ?_ hBnd tw
  · intro x y
    simp only [Fin.sum_univ_two, trC, bC, fC, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.mul_re]
    ring
  · simp only [Fin.sum_univ_two, bC, fC, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    apply Complex.ext
    · simp; norm_num
    · simp
  · intro x
    simp only [Fin.sum_univ_two, trC, bC, fC, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.real_smul]
    apply Complex.ext <;> simp <;> ring

end ComponentTensorDescent

/-! #### Copied-Leg Triangle Regression Check (`13ab-rational.md` §4 & `verify_trace_transfer.py`) -/

section CopiedLegTriangleRegression

/-- Multiplication in `ℚ[t] / (t² - δ)` represented as pairs `(a, b) ↦ a + b t`. -/
def qMul (δ : ℚ) (x y : ℚ × ℚ) : ℚ × ℚ :=
  (x.1 * y.1 + δ * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Trace `Tr(a + b t) = 2 a`. -/
def qTr (x : ℚ × ℚ) : ℚ := 2 * x.1

/-- Inverse `(a + b t)⁻¹ = (a - b t) / (a² - δ b²)`. -/
def qInv (δ : ℚ) (x : ℚ × ℚ) : ℚ × ℚ :=
  let n := x.1 * x.1 - δ * x.2 * x.2
  (x.1 / n, -x.2 / n)

def triE : Fin 2 → ℚ × ℚ := ![(1, 0), (0, 1)]
def triF (δ : ℚ) : Fin 2 → ℚ × ℚ := ![(1 / 2, 0), (0, 1 / (2 * δ))]
def triSiteF : Fin 2 → ℚ × ℚ := ![(1, 2), (2, -1)]
def triSiteG : Fin 2 → Fin 2 → ℚ × ℚ := ![ ![(1, 1), (0, 2)], ![(3, -1), (-2, 2)] ]
def triSiteH : Fin 2 → Fin 2 → ℚ × ℚ := ![ ![(3, -1), (2, 1)], ![(1, 0), (-1, -2)] ]

/-- Lifted premise contraction of sites `G, H` over `k` with copied leg `h` and open phase indices `(u, v)`. -/
def triPrem (δ : ℚ) (j : Bool) (h u v : Fin 2) : ℚ :=
  let α : ℚ × ℚ := if j then (1, 1) else (1, 0)
  let αInv : ℚ × ℚ := if j then qInv δ (1, 1) else (1, 0)
  ∑ k : Fin 2, ∑ w : Fin 2,
    qTr (qMul δ (qMul δ (qMul δ (triSiteG h k) α) (triF δ u)) (triE w)) *
    qTr (qMul δ (qMul δ (qMul δ (triSiteH h k) αInv) (triF δ v)) (triF δ w))

/-- Direct trace of the raw target `∑_{h,k} Tr(c * α_j * F(h) G(h,k) H(h,k))`. -/
def triTargetRaw (δ : ℚ) (c : ℚ × ℚ) (j : Bool) : ℚ :=
  let α : ℚ × ℚ := if j then (1, 1) else (1, 0)
  ∑ h : Fin 2, ∑ k : Fin 2,
    qTr (qMul δ (qMul δ (qMul δ (qMul δ c α) (triSiteF h)) (triSiteG h k)) (triSiteH h k))

/-- Lifted target contraction on the copied-leg triangle `∑_{h,u,v} Tr(c * α_j * F(h) e_u e_v) * triPrem(j, h, u, v)`. -/
def triTargetLifted (δ : ℚ) (c : ℚ × ℚ) (j : Bool) : ℚ :=
  let α : ℚ × ℚ := if j then (1, 1) else (1, 0)
  ∑ h : Fin 2, ∑ u : Fin 2, ∑ v : Fin 2,
    qTr (qMul δ (qMul δ (qMul δ (qMul δ c α) (triSiteF h)) (triE u)) (triE v)) *
    triPrem δ j h u v

/-- **Copied-leg triangle exact regression check for `δ = 2` (`ℚ(√2)`):**
all 8 open premise residuals are `0`, lifted targets match raw traces, and target gaps are `(84, 84)`. -/
theorem quadTriangle_delta2_verified :
    (∀ h u v : Fin 2, triPrem 2 true h u v - triPrem 2 false h u v = 0) ∧
    (∀ i : Fin 2, ∀ j : Bool, triTargetLifted 2 (triE i) j = triTargetRaw 2 (triE i) j) ∧
    (triTargetLifted 2 (triE 0) true - triTargetLifted 2 (triE 0) false = 84) ∧
    (triTargetLifted 2 (triE 1) true - triTargetLifted 2 (triE 1) false = 84) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h u v; fin_cases h <;> fin_cases u <;> fin_cases v <;>
      simp [triPrem, qTr, qMul, qInv, triSiteG, triSiteH, triE, triF, Fin.sum_univ_two] <;> norm_num
  · intro i j; fin_cases i <;> cases j <;>
      simp [triTargetLifted, triTargetRaw, triPrem, qTr, qMul, qInv, triSiteF, triSiteG, triSiteH,
        triE, triF, Fin.sum_univ_two] <;> norm_num
  · simp [triTargetLifted, triPrem, qTr, qMul, qInv, triSiteF, triSiteG, triSiteH, triE, triF,
      Fin.sum_univ_two]; norm_num
  · simp [triTargetLifted, triPrem, qTr, qMul, qInv, triSiteF, triSiteG, triSiteH, triE, triF,
      Fin.sum_univ_two]; norm_num

/-- **Copied-leg triangle exact regression check for `δ = -1` (`ℚ(i)`):**
all 8 open premise residuals are `0`, lifted targets match raw traces, and target gaps are `(-6, -18)`. -/
theorem quadTriangle_deltaNeg1_verified :
    (∀ h u v : Fin 2, triPrem (-1) true h u v - triPrem (-1) false h u v = 0) ∧
    (∀ i : Fin 2, ∀ j : Bool, triTargetLifted (-1) (triE i) j = triTargetRaw (-1) (triE i) j) ∧
    (triTargetLifted (-1) (triE 0) true - triTargetLifted (-1) (triE 0) false = -6) ∧
    (triTargetLifted (-1) (triE 1) true - triTargetLifted (-1) (triE 1) false = -18) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h u v; fin_cases h <;> fin_cases u <;> fin_cases v <;>
      simp [triPrem, qTr, qMul, qInv, triSiteG, triSiteH, triE, triF, Fin.sum_univ_two] <;> norm_num
  · intro i j; fin_cases i <;> cases j <;>
      simp [triTargetLifted, triTargetRaw, triPrem, qTr, qMul, qInv, triSiteF, triSiteG, triSiteH,
        triE, triF, Fin.sum_univ_two] <;> norm_num
  · simp [triTargetLifted, triPrem, qTr, qMul, qInv, triSiteF, triSiteG, triSiteH, triE, triF,
      Fin.sum_univ_two]; norm_num
  · simp [triTargetLifted, triPrem, qTr, qMul, qInv, triSiteF, triSiteG, triSiteH, triE, triF,
      Fin.sum_univ_two]; norm_num

end CopiedLegTriangleRegression

/-! ==========================================================================
## Part 3 — Characteristic-Zero Field SEM Soundness, Component Extraction, and Char-Zero → `ℚ` Descent
========================================================================== -/

section FieldSEMSoundness

open scoped Classical

set_option linter.unusedSectionVars false

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-! #### Normalized Field-Valued Causal Models (`FieldCausalModel`) -/

/-- A normalized field-valued semi-Markovian causal model (SEM) over a field `k`
(allowing signed real, complex, or arbitrary characteristic-zero field entries). -/
structure FieldCausalModel (k : Type) [Field k] (G : SemiMarkovianGraph V U) (D : ObsDomain V) where
  DomU : U → Type
  finU : ∀ u, Fintype (DomU u)
  decU : ∀ u, DecidableEq (DomU u)
  nonemptyU : ∀ u, Nonempty (DomU u)
  pU : ∀ u : U, DomU u → k
  pU_sum_one : ∀ u, ∑ x : DomU u, pU u x = 1
  pV : V → ObsAssign D → (∀ u : U, DomU u) → k
  pV_local : ∀ v obs₁ obs₂ lat₁ lat₂,
    obs₁ v = obs₂ v →
    (∀ w, G.dir w v → obs₁ w = obs₂ w) →
    (∀ u, G.uHasChild u v → lat₁ u = lat₂ u) →
    pV v obs₁ lat₁ = pV v obs₂ lat₂
  pV_sum_one : ∀ v obs lat,
    ∑ val : D.Dom v, pV v (Function.update obs v val) lat = 1

attribute [instance] FieldCausalModel.finU FieldCausalModel.decU FieldCausalModel.nonemptyU

/-- Field-valued c-factor `Q[S](obs)`. -/
noncomputable def fieldQ {k : Type} [Field k] {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D) (S : Finset V) (obs : ObsAssign D) : k :=
  ∑ lat : (∀ u : U, M.DomU u),
    (∏ v ∈ S, M.pV v obs lat) * (∏ u : U, M.pU u (lat u))

/-- Field-valued generalized interventional query `Q(X, Y)(obs)`. -/
noncomputable def fieldQXY {k : Type} [Field k] {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D) (X Y : Finset V) (obs : ObsAssign D) : k :=
  ∑ obs' ∈ Finset.univ.filter (fun obs' : ObsAssign D => AgreeOn (X ∪ Y) obs' obs),
    fieldQ M (Finset.univ \ Y) obs'

/-- Field-valued sequent query `fieldQuery M X P obs = Q(X, V \ P)(obs)`. -/
noncomputable def fieldQuery {k : Type} [Field k] {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D) (X P : Finset V) (obs : ObsAssign D) : k :=
  fieldQXY M X (Finset.univ \ P) obs

/-- Regularity predicate: every partial interventional marginal `fieldQuery M X P obs` (`X ⊆ P`)
is nonzero. -/
def AllMargNonzero (k : Type) [Field k] {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D) : Prop :=
  ∀ X P : Finset V, X ⊆ P → ∀ obs : ObsAssign D, fieldQuery M X P obs ≠ 0

/-- Field-valued marginalization `fieldSumOver Z f obs` over variables `Z ⊆ V`. -/
noncomputable def fieldSumOver {k : Type} [Field k] {D : ObsDomain V}
    (Z : Finset V) (f : ObsAssign D → k) (obs : ObsAssign D) : k :=
  ∑ obs' ∈ Finset.univ.filter (fun obs' : ObsAssign D => AgreeOn (Finset.univ \ Z) obs' obs), f obs'

lemma fieldSumOver_congr {k : Type} [Field k] {D : ObsDomain V} {Z : Finset V}
    {f g : ObsAssign D → k} {obs : ObsAssign D}
    (h : ∀ o, AgreeOn (Finset.univ \ Z) o obs → f o = g o) :
    fieldSumOver Z f obs = fieldSumOver Z g obs :=
  Finset.sum_congr rfl (fun o ho => h o (Finset.mem_filter.mp ho).2)

lemma fieldSumOver_empty {k : Type} [Field k] {D : ObsDomain V}
    (f : ObsAssign D → k) (obs : ObsAssign D) :
    fieldSumOver (∅ : Finset V) f obs = f obs := by
  unfold fieldSumOver
  have hfilt : Finset.univ.filter (fun obs' : ObsAssign D => AgreeOn (Finset.univ \ ∅) obs' obs) = {obs} := by
    ext o
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.sdiff_empty,
      Finset.mem_singleton, AgreeOn]
    exact ⟨fun h => funext (fun v => h v trivial), fun h v _ => h ▸ rfl⟩
  rw [hfilt, Finset.sum_singleton]

lemma fieldSumOver_insert {k : Type} [Field k] {D : ObsDomain V} {Z : Finset V} {w : V}
    (hw : w ∉ Z) (f : ObsAssign D → k) (obs : ObsAssign D) :
    fieldSumOver (insert w Z) f obs =
      ∑ val : D.Dom w, fieldSumOver Z f (Function.update obs w val) := by
  unfold fieldSumOver
  have hmem : ∀ (S : Finset V) (o b : ObsAssign D),
      o ∈ Finset.univ.filter (fun obs' : ObsAssign D => AgreeOn (Finset.univ \ S) obs' b) ↔
      ∀ v, v ∉ S → o v = b v := by
    intro S o b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, AgreeOn, Finset.mem_sdiff]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun o _ => ⟨o w, o⟩)
    (fun p _ => p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro o ho
    rw [hmem] at ho
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_univ _, (hmem Z o (Function.update obs w (o w))).mpr fun v hv => ?_⟩
    by_cases hvw : v = w
    · subst hvw; simp
    · rw [Function.update_of_ne hvw]; exact ho v (by simp [hvw, hv])
  · intro p hp
    rw [Finset.mem_sigma] at hp
    have hp2 := (hmem Z p.2 (Function.update obs w p.1)).mp hp.2
    rw [hmem]
    intro v hv
    have hvw : v ≠ w := fun h => hv (h ▸ Finset.mem_insert_self w Z)
    have hvZ : v ∉ Z := fun h => hv (Finset.mem_insert_of_mem h)
    have := hp2 v hvZ
    rwa [Function.update_of_ne hvw] at this
  · intro _ _; rfl
  · intro p hp
    rw [Finset.mem_sigma] at hp
    have hp2 := (hmem Z p.2 (Function.update obs w p.1)).mp hp.2
    have hpw : p.2 w = p.1 := by simpa using hp2 w hw
    exact Sigma.ext hpw (heq_of_eq rfl)
  · intro _ _; rfl

lemma fieldSumOver_union {k : Type} [Field k] {D : ObsDomain V} {Z₁ Z₂ : Finset V}
    (hdisj : Disjoint Z₁ Z₂) (f : ObsAssign D → k) (obs : ObsAssign D) :
    fieldSumOver (Z₁ ∪ Z₂) f obs = fieldSumOver Z₁ (fieldSumOver Z₂ f) obs := by
  induction Z₁ using Finset.induction_on generalizing obs with
  | empty => rw [Finset.empty_union, fieldSumOver_empty]
  | @insert w s hws ih =>
    have hw2 : w ∉ Z₂ := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self w s)
    have hdisj' : Disjoint s Z₂ := Disjoint.mono_left (Finset.subset_insert w s) hdisj
    have hwU : w ∉ s ∪ Z₂ := by simp [hws, hw2]
    rw [Finset.insert_union, fieldSumOver_insert hwU, fieldSumOver_insert hws]
    apply Finset.sum_congr rfl; intro val _
    exact ih hdisj' _

lemma fieldSumOver_mul_indep {k : Type} [Field k] {D : ObsDomain V} {Z : Finset V}
    {g f : ObsAssign D → k} (obs : ObsAssign D)
    (hg : ∀ o, AgreeOn (Finset.univ \ Z) o obs → g o = g obs) :
    fieldSumOver Z (fun o => g o * f o) obs = g obs * fieldSumOver Z f obs := by
  unfold fieldSumOver
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro o ho
  dsimp only
  rw [hg o (Finset.mem_filter.mp ho).2]

lemma fieldSumOver_block_swap {k : Type} [Field k] {D : ObsDomain V} {Z Z₁ : Finset V}
    (hZ : Z₁ ⊆ Z) {F₁ F₂ Gf : ObsAssign D → k}
    (hG : ∀ o o', AgreeOn (Finset.univ \ Z₁) o o' → Gf o = Gf o')
    (hF : ∀ o, fieldSumOver Z₁ F₁ o = fieldSumOver Z₁ F₂ o) (obs : ObsAssign D) :
    fieldSumOver Z (fun o => F₁ o * Gf o) obs = fieldSumOver Z (fun o => F₂ o * Gf o) obs := by
  have hsplit : Z = Z₁ ∪ (Z \ Z₁) := (Finset.union_sdiff_of_subset hZ).symm
  have hdisj : Disjoint (Z \ Z₁) Z₁ := Finset.sdiff_disjoint
  rw [hsplit, Finset.union_comm, fieldSumOver_union hdisj, fieldSumOver_union hdisj]
  apply fieldSumOver_congr; intro o _
  have h1 : fieldSumOver Z₁ (fun o => F₁ o * Gf o) o = Gf o * fieldSumOver Z₁ F₁ o := by
    rw [← fieldSumOver_mul_indep o (fun o' h => hG o' o h)]
    exact fieldSumOver_congr (fun o' _ => mul_comm _ _)
  have h2 : fieldSumOver Z₁ (fun o => F₂ o * Gf o) o = Gf o * fieldSumOver Z₁ F₂ o := by
    rw [← fieldSumOver_mul_indep o (fun o' h => hG o' o h)]
    exact fieldSumOver_congr (fun o' _ => mul_comm _ _)
  rw [h1, h2, hF o]

lemma fieldQ_empty {k : Type} [Field k] {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D) (obs : ObsAssign D) : fieldQ M ∅ obs = 1 := by
  unfold fieldQ
  simp only [Finset.prod_empty, one_mul]
  rw [← Fintype.prod_sum (fun u x => M.pU u x)]
  simp [M.pU_sum_one]

lemma fieldQ_depends_on_set_and_pa {k : Type} [Field k] {G : SemiMarkovianGraph V U}
    {D : ObsDomain V} (M : FieldCausalModel k G D) (S : Finset V)
    {obs₁ obs₂ : ObsAssign D}
    (hS : ∀ v ∈ S, obs₁ v = obs₂ v)
    (hPa : ∀ v ∈ S, ∀ w, G.dir w v → obs₁ w = obs₂ w) :
    fieldQ M S obs₁ = fieldQ M S obs₂ := by
  unfold fieldQ
  apply Finset.sum_congr rfl; intro lat _
  congr 1
  apply Finset.prod_congr rfl; intro v hv
  exact M.pV_local v obs₁ obs₂ lat lat (hS v hv) (hPa v hv) (fun _ _ => rfl)

lemma fieldQuery_eq_fieldSumOver {k : Type} [Field k] {G : SemiMarkovianGraph V U}
    {D : ObsDomain V} (M : FieldCausalModel k G D) (X P : Finset V) (obs : ObsAssign D) :
    fieldQuery M X P obs = fieldSumOver (P \ X) (fieldQ M P) obs := by
  unfold fieldQuery fieldQXY fieldSumOver
  have h1 : X ∪ (Finset.univ \ P) = Finset.univ \ (P \ X) := by
    ext v; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
  have h2 : Finset.univ \ (Finset.univ \ P) = P := by ext v; simp
  rw [h1, h2]

/-! #### Single-Model Polynomial Identity Transfer Lemma -/

/-- Every open rational interval `(a, b)` with `a < b` is infinite. -/
lemma set_Ioo_rat_infinite {a b : ℚ} (hab : a < b) : (Set.Ioo a b).Infinite := by
  have hinj : Function.Injective (fun n : ℕ => a + (b - a) / ((n : ℚ) + 2)) := by
    intro m n hmn
    have h1 : (b - a) / ((m : ℚ) + 2) = (b - a) / ((n : ℚ) + 2) := add_left_cancel hmn
    have hba : (b - a : ℚ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
    have hm : ((m : ℚ) + 2) ≠ 0 := by positivity
    have hn : ((n : ℚ) + 2) ≠ 0 := by positivity
    have h2 : (b - a) * ((n : ℚ) + 2) = (b - a) * ((m : ℚ) + 2) := (div_eq_div_iff hm hn).mp h1
    have h3 : ((n : ℚ) + 2) = ((m : ℚ) + 2) := mul_left_cancel₀ hba h2
    have h4 : (m : ℚ) = (n : ℚ) := by linarith
    exact Nat.cast_injective h4
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨n, rfl⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  have hden : (1 : ℚ) < (n : ℚ) + 2 := by
    have : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
    linarith
  have hpos : 0 < (b - a) / ((n : ℚ) + 2) := div_pos hba (by linarith)
  have hlt : (b - a) / ((n : ℚ) + 2) < b - a := (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
  exact ⟨by linarith, by linarith⟩

/-- **Single-Model Polynomial Vanishing on a Positive Rational Box (`mvPoly_eq_zero_of_eval_pos_rat`):**
Any multivariate rational polynomial vanishing on a Cartesian product of open rational intervals
`∏_i (0, u i)` (`0 < u i`) is identically zero in `MvPolynomial σ ℚ`. -/
theorem mvPoly_eq_zero_of_eval_pos_rat {σ : Type*} (u : σ → ℚ) (hu : ∀ i, 0 < u i)
    (p : MvPolynomial σ ℚ)
    (hvanish : ∀ r : σ → ℚ, (∀ i, 0 < r i ∧ r i < u i) → MvPolynomial.eval r p = 0) :
    p = 0 := by
  apply MvPolynomial.funext_set (fun i => Set.Ioo (0 : ℚ) (u i))
    (fun i => set_Ioo_rat_infinite (hu i))
  intro r hr
  rw [map_zero]
  exact hvanish r (fun i => hr i (Set.mem_univ i))

/-- Polynomial equality on a positive rational box transfers to every characteristic-zero field `k`. -/
theorem mvPoly_eval_eq_of_pos_rat_eq {σ : Type*} (u : σ → ℚ) (hu : ∀ i, 0 < u i)
    (p q : MvPolynomial σ ℚ)
    (heq : ∀ r : σ → ℚ, (∀ i, 0 < r i ∧ r i < u i) → MvPolynomial.eval r p = MvPolynomial.eval r q)
    {k : Type*} [Field k] [CharZero k] (x : σ → k) :
    MvPolynomial.eval₂Hom (algebraMap ℚ k) x p = MvPolynomial.eval₂Hom (algebraMap ℚ k) x q := by
  have hpq : p - q = 0 := mvPoly_eq_zero_of_eval_pos_rat u hu (p - q) (fun r hr => by
    rw [map_sub, heq r hr, sub_self])
  have h0 : MvPolynomial.eval₂Hom (algebraMap ℚ k) x (p - q) = 0 := by rw [hpq, map_zero]
  rw [map_sub] at h0
  exact sub_eq_zero.mp h0

/-- Free parameters of a normalized SEM on `(G, D, DomU)` obtained by eliminating one base value
from every probability row and every latent prior. -/
inductive ModelParam (G : SemiMarkovianGraph V U) (D : ObsDomain V) (DomU : U → Type)
    [∀ u, Fintype (DomU u)] [∀ u, DecidableEq (DomU u)] [∀ u, Nonempty (DomU u)] : Type
  | u (u : U) (x : DomU u) (hx : x ≠ Classical.arbitrary (DomU u)) : ModelParam G D DomU
  | v (v : V) (paObs : ∀ w : G.pa v, D.Dom w.val) (paLat : ∀ u : G.uPa v, DomU u.val)
      (val : D.Dom v) (hval : val ≠ Classical.arbitrary (D.Dom v)) : ModelParam G D DomU

/-- Positive rational box upper bound ensuring every row's eliminated base entry stays strictly positive. -/
noncomputable def paramBound (G : SemiMarkovianGraph V U) (D : ObsDomain V) (DomU : U → Type)
    [∀ u, Fintype (DomU u)] [∀ u, DecidableEq (DomU u)] [∀ u, Nonempty (DomU u)] :
    ModelParam G D DomU → ℚ
  | .u u _ _ => 1 / (Fintype.card (DomU u) : ℚ)
  | .v v _ _ _ _ => 1 / (Fintype.card (D.Dom v) : ℚ)

lemma paramBound_pos (G : SemiMarkovianGraph V U) (D : ObsDomain V) (DomU : U → Type)
    [∀ u, Fintype (DomU u)] [∀ u, DecidableEq (DomU u)] [∀ u, Nonempty (DomU u)]
    (i : ModelParam G D DomU) : 0 < paramBound G D DomU i := by
  cases i with
  | u u _ _ =>
    have hpos : (0 : ℚ) < (Fintype.card (DomU u) : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
    exact div_pos zero_lt_one hpos
  | v v _ _ _ _ =>
    have hpos : (0 : ℚ) < (Fintype.card (D.Dom v) : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
    exact div_pos zero_lt_one hpos

/-- Generic polynomial latent prior entry `P(u = x)` in `MvPolynomial (ModelParam G D DomU) ℚ`. -/
noncomputable def polyPU (G : SemiMarkovianGraph V U) (D : ObsDomain V) (DomU : U → Type)
    [∀ u, Fintype (DomU u)] [∀ u, DecidableEq (DomU u)] [∀ u, Nonempty (DomU u)]
    (u : U) (x : DomU u) : MvPolynomial (ModelParam G D DomU) ℚ :=
  if h : x = Classical.arbitrary (DomU u) then
    1 - ∑ y ∈ Finset.univ.erase (Classical.arbitrary (DomU u)),
      if hy : y = Classical.arbitrary (DomU u) then 0 else MvPolynomial.X (.u u y hy)
  else MvPolynomial.X (.u u x h)

/-- Generic polynomial CPT entry `P(v = obs v | pa(v), uPa(v))` in `MvPolynomial (ModelParam G D DomU) ℚ`. -/
noncomputable def polyPV (G : SemiMarkovianGraph V U) (D : ObsDomain V) (DomU : U → Type)
    [∀ u, Fintype (DomU u)] [∀ u, DecidableEq (DomU u)] [∀ u, Nonempty (DomU u)]
    (v : V) (obs : ObsAssign D) (lat : ∀ u : U, DomU u) : MvPolynomial (ModelParam G D DomU) ℚ :=
  let paObs : ∀ w : G.pa v, D.Dom w.val := fun w => obs w.val
  let paLat : ∀ u : G.uPa v, DomU u.val := fun u => lat u.val
  if h : obs v = Classical.arbitrary (D.Dom v) then
    1 - ∑ val ∈ Finset.univ.erase (Classical.arbitrary (D.Dom v)),
      if hval : val = Classical.arbitrary (D.Dom v) then 0
      else MvPolynomial.X (.v v paObs paLat val hval)
  else MvPolynomial.X (.v v paObs paLat (obs v) h)

/-- Generic polynomial c-factor `Q[S](obs)`. -/
noncomputable def polyQ (G : SemiMarkovianGraph V U) (D : ObsDomain V) (DomU : U → Type)
    [∀ u, Fintype (DomU u)] [∀ u, DecidableEq (DomU u)] [∀ u, Nonempty (DomU u)]
    (S : Finset V) (obs : ObsAssign D) : MvPolynomial (ModelParam G D DomU) ℚ :=
  ∑ lat : (∀ u : U, DomU u),
    (∏ v ∈ S, polyPV G D DomU v obs lat) * (∏ u : U, polyPU G D DomU u (lat u))

/-- Generic polynomial interventional query `Q(X, Y)(obs)`. -/
noncomputable def polyQXY (G : SemiMarkovianGraph V U) (D : ObsDomain V) (DomU : U → Type)
    [∀ u, Fintype (DomU u)] [∀ u, DecidableEq (DomU u)] [∀ u, Nonempty (DomU u)]
    (X Y : Finset V) (obs : ObsAssign D) : MvPolynomial (ModelParam G D DomU) ℚ :=
  ∑ obs' ∈ Finset.univ.filter (fun obs' : ObsAssign D => AgreeOn (X ∪ Y) obs' obs),
    polyQ G D DomU (Finset.univ \ Y) obs'

/-- Generic polynomial sequent query `polyQuery X P obs = Q(X, V \ P)(obs)`. -/
noncomputable def polyQuery (G : SemiMarkovianGraph V U) (D : ObsDomain V) (DomU : U → Type)
    [∀ u, Fintype (DomU u)] [∀ u, DecidableEq (DomU u)] [∀ u, Nonempty (DomU u)]
    (X P : Finset V) (obs : ObsAssign D) : MvPolynomial (ModelParam G D DomU) ℚ :=
  polyQXY G D DomU X (Finset.univ \ P) obs

/-- Extract the parameter tuple in `k` from any normalized `FieldCausalModel k G D`. -/
noncomputable def paramOf {k : Type} [Field k] {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D) : ModelParam G D M.DomU → k
  | .u u x _ => M.pU u x
  | .v v paObs paLat val _ =>
      M.pV v
        (fun w =>
          if hw : w = v then hw ▸ val
          else if hp : w ∈ G.pa v then paObs ⟨w, hp⟩
          else Classical.arbitrary (D.Dom w))
        (fun u =>
          if hu : u ∈ G.uPa v then paLat ⟨u, hu⟩
          else Classical.arbitrary (M.DomU u))

lemma eval₂Hom_polyPU {k : Type} [Field k] [CharZero k]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D) (u : U) (x : M.DomU u) :
    MvPolynomial.eval₂Hom (algebraMap ℚ k) (paramOf M) (polyPU G D M.DomU u x) = M.pU u x := by
  unfold polyPU
  by_cases h : x = Classical.arbitrary (M.DomU u)
  · simp only [h, ↓reduceDIte, map_sub, map_one, map_sum]
    have hsum : (∑ y ∈ Finset.univ.erase (Classical.arbitrary (M.DomU u)),
        MvPolynomial.eval₂Hom (algebraMap ℚ k) (paramOf M)
          (if hy : y = Classical.arbitrary (M.DomU u) then 0 else MvPolynomial.X (.u u y hy))) =
        ∑ y ∈ Finset.univ.erase (Classical.arbitrary (M.DomU u)), M.pU u y := by
      apply Finset.sum_congr rfl; intro y hy
      have hne : y ≠ Classical.arbitrary (M.DomU u) := (Finset.mem_erase.mp hy).1
      simp only [hne, ↓reduceDIte, MvPolynomial.eval₂Hom_X', paramOf]
    rw [hsum]
    have htot := M.pU_sum_one u
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Classical.arbitrary (M.DomU u)))] at htot
    exact (eq_sub_of_add_eq htot).symm
  · simp only [h, ↓reduceDIte, MvPolynomial.eval₂Hom_X', paramOf]

lemma eval₂Hom_polyPV {k : Type} [Field k] [CharZero k]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D) (v : V) (obs : ObsAssign D) (lat : ∀ u : U, M.DomU u) :
    MvPolynomial.eval₂Hom (algebraMap ℚ k) (paramOf M) (polyPV G D M.DomU v obs lat) =
      M.pV v obs lat := by
  have hmatch : ∀ (val : D.Dom v) (hval : val ≠ Classical.arbitrary (D.Dom v)),
      paramOf M (.v v (fun w => obs w.val) (fun u => lat u.val) val hval) =
        M.pV v (Function.update obs v val) lat := by
    intro val hval
    dsimp only [paramOf]
    apply M.pV_local
    · simp
    · intro w hw
      have hne : w ≠ v := fun h => G.acyclic v (Relation.TransGen.single (h ▸ hw))
      have hpa : w ∈ G.pa v := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
      rw [Function.update_of_ne hne]
      simp only [hne, hpa, ↓reduceDIte]
    · intro u hu
      have hupa : u ∈ G.uPa v := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
      simp only [hupa, ↓reduceDIte]
  unfold polyPV
  dsimp only
  by_cases h : obs v = Classical.arbitrary (D.Dom v)
  · simp only [h, ↓reduceDIte, map_sub, map_one, map_sum]
    have hsum : (∑ val ∈ Finset.univ.erase (Classical.arbitrary (D.Dom v)),
        MvPolynomial.eval₂Hom (algebraMap ℚ k) (paramOf M)
          (if hval : val = Classical.arbitrary (D.Dom v) then 0
           else MvPolynomial.X (.v v (fun w => obs w.val) (fun u => lat u.val) val hval))) =
        ∑ val ∈ Finset.univ.erase (Classical.arbitrary (D.Dom v)),
          M.pV v (Function.update obs v val) lat := by
      apply Finset.sum_congr rfl; intro val hval
      have hne : val ≠ Classical.arbitrary (D.Dom v) := (Finset.mem_erase.mp hval).1
      simp only [hne, ↓reduceDIte, MvPolynomial.eval₂Hom_X', hmatch val hne]
    rw [hsum]
    have htot := M.pV_sum_one v obs lat
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Classical.arbitrary (D.Dom v)))] at htot
    have hupd : Function.update obs v (Classical.arbitrary (D.Dom v)) = obs := by
      rw [← h, Function.update_eq_self]
    rw [hupd] at htot
    exact (eq_sub_of_add_eq htot).symm
  · simp only [h, ↓reduceDIte, MvPolynomial.eval₂Hom_X', hmatch (obs v) h, Function.update_eq_self]

lemma eval₂Hom_polyQ {k : Type} [Field k] [CharZero k]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D) (S : Finset V) (obs : ObsAssign D) :
    MvPolynomial.eval₂Hom (algebraMap ℚ k) (paramOf M) (polyQ G D M.DomU S obs) =
      fieldQ M S obs := by
  unfold polyQ fieldQ
  simp only [map_sum, map_mul, map_prod, eval₂Hom_polyPV, eval₂Hom_polyPU]

lemma eval₂Hom_polyQXY {k : Type} [Field k] [CharZero k]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D) (X Y : Finset V) (obs : ObsAssign D) :
    MvPolynomial.eval₂Hom (algebraMap ℚ k) (paramOf M) (polyQXY G D M.DomU X Y obs) =
      fieldQXY M X Y obs := by
  unfold polyQXY fieldQXY
  simp only [map_sum, eval₂Hom_polyQ]

lemma eval₂Hom_polyQuery {k : Type} [Field k] [CharZero k]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D) (X P : Finset V) (obs : ObsAssign D) :
    MvPolynomial.eval₂Hom (algebraMap ℚ k) (paramOf M) (polyQuery G D M.DomU X P obs) =
      fieldQuery M X P obs :=
  eval₂Hom_polyQXY M X (Finset.univ \ P) obs

private lemma polyPU_eval_pos (G : SemiMarkovianGraph V U) (D : ObsDomain V) (DomU : U → Type)
    [∀ u, Fintype (DomU u)] [∀ u, DecidableEq (DomU u)] [∀ u, Nonempty (DomU u)]
    (r : ModelParam G D DomU → ℚ)
    (hr : ∀ i, 0 < r i ∧ r i < paramBound G D DomU i)
    (u : U) (x : DomU u) :
    (0 : ℚ) < MvPolynomial.eval r (polyPU G D DomU u x) := by
  unfold polyPU
  by_cases hx : x = Classical.arbitrary (DomU u)
  · simp only [hx, ↓reduceDIte, map_sub, map_one, map_sum]
    have hlt : (∑ y ∈ Finset.univ.erase (Classical.arbitrary (DomU u)),
        MvPolynomial.eval r (if hy : y = Classical.arbitrary (DomU u) then 0 else MvPolynomial.X (.u u y hy))) ≤
        ((Finset.univ.erase (Classical.arbitrary (DomU u))).card : ℚ) * (1 / (Fintype.card (DomU u) : ℚ)) := by
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun y hy => ?_
      have hne : y ≠ Classical.arbitrary (DomU u) := (Finset.mem_erase.mp hy).1
      simp only [hne, ↓reduceDIte, MvPolynomial.eval_X]
      exact le_of_lt (hr (.u u y hne)).2
    have hcard_lt : ((Finset.univ.erase (Classical.arbitrary (DomU u))).card : ℚ) < (Fintype.card (DomU u) : ℚ) := by
      exact_mod_cast (show (Finset.univ.erase (Classical.arbitrary (DomU u))).card < Fintype.card (DomU u) by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        exact Nat.sub_lt Fintype.card_pos Nat.zero_lt_one)
    have hcpos : (0 : ℚ) < (Fintype.card (DomU u) : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
    have hmul_lt : ((Finset.univ.erase (Classical.arbitrary (DomU u))).card : ℚ) *
        (1 / (Fintype.card (DomU u) : ℚ)) < 1 := by
      rw [mul_one_div, div_lt_one hcpos]; exact hcard_lt
    linarith
  · simp only [hx, ↓reduceDIte, MvPolynomial.eval_X]
    exact (hr (.u u x hx)).1

private lemma polyPV_eval_pos (G : SemiMarkovianGraph V U) (D : ObsDomain V) (DomU : U → Type)
    [∀ u, Fintype (DomU u)] [∀ u, DecidableEq (DomU u)] [∀ u, Nonempty (DomU u)]
    (r : ModelParam G D DomU → ℚ)
    (hr : ∀ i, 0 < r i ∧ r i < paramBound G D DomU i)
    (v : V) (obs : ObsAssign D) (lat : ∀ u : U, DomU u) :
    (0 : ℚ) < MvPolynomial.eval r (polyPV G D DomU v obs lat) := by
  unfold polyPV
  dsimp only
  by_cases hv : obs v = Classical.arbitrary (D.Dom v)
  · simp only [hv, ↓reduceDIte, map_sub, map_one, map_sum]
    have hlt : (∑ val ∈ Finset.univ.erase (Classical.arbitrary (D.Dom v)),
        MvPolynomial.eval r (if hval : val = Classical.arbitrary (D.Dom v) then 0
          else MvPolynomial.X (.v v (fun w => obs w.val) (fun u => lat u.val) val hval))) ≤
        ((Finset.univ.erase (Classical.arbitrary (D.Dom v))).card : ℚ) * (1 / (Fintype.card (D.Dom v) : ℚ)) := by
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun val hval => ?_
      have hne : val ≠ Classical.arbitrary (D.Dom v) := (Finset.mem_erase.mp hval).1
      simp only [hne, ↓reduceDIte, MvPolynomial.eval_X]
      exact le_of_lt (hr (.v v _ _ val hne)).2
    have hcard_lt : ((Finset.univ.erase (Classical.arbitrary (D.Dom v))).card : ℚ) < (Fintype.card (D.Dom v) : ℚ) := by
      exact_mod_cast (show (Finset.univ.erase (Classical.arbitrary (D.Dom v))).card < Fintype.card (D.Dom v) by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        exact Nat.sub_lt Fintype.card_pos Nat.zero_lt_one)
    have hcpos : (0 : ℚ) < (Fintype.card (D.Dom v) : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
    have hmul_lt : ((Finset.univ.erase (Classical.arbitrary (D.Dom v))).card : ℚ) *
        (1 / (Fintype.card (D.Dom v) : ℚ)) < 1 := by
      rw [mul_one_div, div_lt_one hcpos]; exact hcard_lt
    linarith
  · simp only [hv, ↓reduceDIte, MvPolynomial.eval_X]
    exact (hr (.v v _ _ (obs v) hv)).1

/-- Construct a genuine strictly positive real `CausalModel G D` from any rational point `r` in
the open positive box `0 < r i < paramBound i`. -/
noncomputable def posModelOfRat (G : SemiMarkovianGraph V U) (D : ObsDomain V) (DomU : U → Type)
    [∀ u, Fintype (DomU u)] [∀ u, DecidableEq (DomU u)] [∀ u, Nonempty (DomU u)]
    (r : ModelParam G D DomU → ℚ)
    (hr : ∀ i, 0 < r i ∧ r i < paramBound G D DomU i) :
    CausalModel G D where
  DomU := DomU
  finU := inferInstance
  decU := inferInstance
  nonemptyU := inferInstance
  pU := fun u x => ((MvPolynomial.eval r (polyPU G D DomU u x) : ℚ) : ℝ)
  pU_nonneg := fun u x => Rat.cast_nonneg.mpr (le_of_lt (polyPU_eval_pos G D DomU r hr u x))
  pU_sum_one := fun u => by
    rw [← Rat.cast_sum, ← Rat.cast_one]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Classical.arbitrary (DomU u)))]
    unfold polyPU
    simp only [↓reduceDIte, map_sub, map_one, map_sum]
    have hmatch : (∑ y ∈ Finset.univ.erase (Classical.arbitrary (DomU u)),
        MvPolynomial.eval r (if hy : y = Classical.arbitrary (DomU u) then 0 else MvPolynomial.X (.u u y hy))) =
        ∑ y ∈ Finset.univ.erase (Classical.arbitrary (DomU u)),
          MvPolynomial.eval r (if h : y = Classical.arbitrary (DomU u) then
            1 - ∑ z ∈ Finset.univ.erase (Classical.arbitrary (DomU u)),
              if hz : z = Classical.arbitrary (DomU u) then 0 else MvPolynomial.X (.u u z hz)
            else MvPolynomial.X (.u u y h)) := by
      apply Finset.sum_congr rfl; intro y hy
      have hne : y ≠ Classical.arbitrary (DomU u) := (Finset.mem_erase.mp hy).1
      simp only [hne, ↓reduceDIte]
    rw [hmatch]; ring
  pV := fun v obs lat => ((MvPolynomial.eval r (polyPV G D DomU v obs lat) : ℚ) : ℝ)
  pV_nonneg := fun v obs lat => Rat.cast_nonneg.mpr (le_of_lt (polyPV_eval_pos G D DomU r hr v obs lat))
  pV_local := fun v obs₁ obs₂ lat₁ lat₂ hv hpa hupa => by
    have hpo : (fun w : G.pa v => obs₁ w.val) = (fun w : G.pa v => obs₂ w.val) :=
      funext (fun w => hpa w.val (Finset.mem_filter.mp w.2).2)
    have hpl : (fun u : G.uPa v => lat₁ u.val) = (fun u : G.uPa v => lat₂ u.val) :=
      funext (fun u => hupa u.val (Finset.mem_filter.mp u.2).2)
    have hpoly : polyPV G D DomU v obs₁ lat₁ = polyPV G D DomU v obs₂ lat₂ := by
      unfold polyPV
      dsimp only
      rw [hv, hpo, hpl]
    rw [hpoly]
  pV_sum_one := fun v obs lat => by
    rw [← Rat.cast_sum, ← Rat.cast_one]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Classical.arbitrary (D.Dom v)))]
    have hpaUpd : ∀ val : D.Dom v, (fun w : G.pa v => Function.update obs v val w.val) =
        (fun w : G.pa v => obs w.val) := by
      intro val; funext w
      have hne : w.val ≠ v := fun h => by
        have hw : G.dir w.val v := (Finset.mem_filter.mp w.2).2
        rw [h] at hw
        exact G.acyclic v (Relation.TransGen.single hw)
      exact Function.update_of_ne hne val obs
    unfold polyPV
    dsimp only
    simp only [Function.update_self, hpaUpd, ↓reduceDIte, map_sub, map_one, map_sum]
    have hmatch : (∑ val ∈ Finset.univ.erase (Classical.arbitrary (D.Dom v)),
        MvPolynomial.eval r (if hval : val = Classical.arbitrary (D.Dom v) then 0
          else MvPolynomial.X (.v v (fun w => obs w.val) (fun u => lat u.val) val hval))) =
        ∑ val ∈ Finset.univ.erase (Classical.arbitrary (D.Dom v)),
          MvPolynomial.eval r (if h : val = Classical.arbitrary (D.Dom v) then
            1 - ∑ z ∈ Finset.univ.erase (Classical.arbitrary (D.Dom v)),
              if hz : z = Classical.arbitrary (D.Dom v) then 0
              else MvPolynomial.X (.v v (fun w => obs w.val) (fun u => lat u.val) z hz)
            else MvPolynomial.X (.v v (fun w => obs w.val) (fun u => lat u.val) val h)) := by
      apply Finset.sum_congr rfl; intro val hval
      have hne : val ≠ Classical.arbitrary (D.Dom v) := (Finset.mem_erase.mp hval).1
      simp only [hne, ↓reduceDIte]
    rw [hmatch]; ring

lemma posModelOfRat_isPositive (G : SemiMarkovianGraph V U) (D : ObsDomain V) (DomU : U → Type)
    [∀ u, Fintype (DomU u)] [∀ u, DecidableEq (DomU u)] [∀ u, Nonempty (DomU u)]
    (r : ModelParam G D DomU → ℚ)
    (hr : ∀ i, 0 < r i ∧ r i < paramBound G D DomU i) :
    (posModelOfRat G D DomU r hr).IsPositive := by
  intro obs
  unfold CausalModel.Pobs CausalModel.Q
  apply Finset.sum_pos
  · intro lat _
    exact mul_pos
      (Finset.prod_pos fun v _ => Rat.cast_pos.mpr (polyPV_eval_pos G D DomU r hr v obs lat))
      (Finset.prod_pos fun u _ => Rat.cast_pos.mpr (polyPU_eval_pos G D DomU r hr u (lat u)))
  · exact ⟨fun u => Classical.arbitrary (DomU u), Finset.mem_univ _⟩

lemma posModelOfRat_Q (G : SemiMarkovianGraph V U) (D : ObsDomain V) (DomU : U → Type)
    [∀ u, Fintype (DomU u)] [∀ u, DecidableEq (DomU u)] [∀ u, Nonempty (DomU u)]
    (r : ModelParam G D DomU → ℚ)
    (hr : ∀ i, 0 < r i ∧ r i < paramBound G D DomU i)
    (S : Finset V) (obs : ObsAssign D) :
    (posModelOfRat G D DomU r hr).Q S obs =
      ((MvPolynomial.eval r (polyQ G D DomU S obs) : ℚ) : ℝ) := by
  unfold CausalModel.Q polyQ posModelOfRat
  simp only [map_sum, map_mul, map_prod, Rat.cast_sum, Rat.cast_mul, Rat.cast_prod]

lemma posModelOfRat_QXY (G : SemiMarkovianGraph V U) (D : ObsDomain V) (DomU : U → Type)
    [∀ u, Fintype (DomU u)] [∀ u, DecidableEq (DomU u)] [∀ u, Nonempty (DomU u)]
    (r : ModelParam G D DomU → ℚ)
    (hr : ∀ i, 0 < r i ∧ r i < paramBound G D DomU i)
    (X Y : Finset V) (obs : ObsAssign D) :
    (posModelOfRat G D DomU r hr).QXY X Y obs =
      ((MvPolynomial.eval r (polyQXY G D DomU X Y obs) : ℚ) : ℝ) := by
  unfold CausalModel.QXY polyQXY
  simp only [map_sum, Rat.cast_sum, posModelOfRat_Q]

lemma posModelOfRat_Query (G : SemiMarkovianGraph V U) (D : ObsDomain V) (DomU : U → Type)
    [∀ u, Fintype (DomU u)] [∀ u, DecidableEq (DomU u)] [∀ u, Nonempty (DomU u)]
    (r : ModelParam G D DomU → ℚ)
    (hr : ∀ i, 0 < r i ∧ r i < paramBound G D DomU i)
    (X P : Finset V) (obs : ObsAssign D) :
    (posModelOfRat G D DomU r hr).QXY X (Finset.univ \ P) obs =
      ((MvPolynomial.eval r (polyQuery G D DomU X P obs) : ℚ) : ℝ) :=
  posModelOfRat_QXY G D DomU r hr X (Finset.univ \ P) obs

/-- **Master Single-Model Polynomial Identity Transfer (`fieldCausalModel_poly_transfer`):**
Any polynomial identity in `MvPolynomial (ModelParam G D M.DomU) ℚ` that holds on all strictly
positive rational models `posModelOfRat` holds identically in `M` over any characteristic-zero
field `k`! -/
theorem fieldCausalModel_poly_transfer
    {k : Type} [Field k] [CharZero k]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D)
    (P Q : MvPolynomial (ModelParam G D M.DomU) ℚ)
    (hreal : ∀ (r : ModelParam G D M.DomU → ℚ),
      (∀ i, 0 < r i ∧ r i < paramBound G D M.DomU i) →
      ((MvPolynomial.eval r P : ℚ) : ℝ) = ((MvPolynomial.eval r Q : ℚ) : ℝ)) :
    MvPolynomial.eval₂Hom (algebraMap ℚ k) (paramOf M) P =
      MvPolynomial.eval₂Hom (algebraMap ℚ k) (paramOf M) Q :=
  mvPoly_eval_eq_of_pos_rat_eq (paramBound G D M.DomU) (paramBound_pos G D M.DomU) P Q
    (fun r hr => Rat.cast_injective (hreal r hr)) (paramOf M)

/-! #### Transferred Single-Model Identities over Characteristic-Zero Fields -/

lemma fieldQuery_empty {k : Type} [Field k] [CharZero k]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D) (P : Finset V) (obs : ObsAssign D) :
    fieldQuery M ∅ P obs = 1 := by
  have h := fieldCausalModel_poly_transfer M (polyQuery G D M.DomU ∅ P obs) 1 (fun r hr => by
    rw [map_one, Rat.cast_one, ← posModelOfRat_Query G D M.DomU r hr]
    exact QXY_empty_eq_one (posModelOfRat G D M.DomU r hr) P obs)
  rwa [eval₂Hom_polyQuery, map_one] at h

lemma fieldQuery_canon {k : Type} [Field k] [CharZero k]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D) {X P : Finset V} (hXP : X ⊆ P) (obs : ObsAssign D) :
    fieldQuery M X P obs = fieldQuery M X (G.ancIn P X) obs := by
  have h := fieldCausalModel_poly_transfer M
    (polyQuery G D M.DomU X P obs) (polyQuery G D M.DomU X (G.ancIn P X) obs) (fun r hr => by
      rw [← posModelOfRat_Query G D M.DomU r hr, ← posModelOfRat_Query G D M.DomU r hr]
      exact QXY_canon (posModelOfRat G D M.DomU r hr) hXP obs)
  rwa [eval₂Hom_polyQuery, eval₂Hom_polyQuery] at h

lemma fieldQuery_r1 {k : Type} [Field k] [CharZero k]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D) {X P X' : Finset V} (hXP : X ⊆ P) (hX'X : X' ⊆ X)
    (obs : ObsAssign D) :
    fieldQuery M X' P obs = fieldSumOver (X \ X') (fieldQuery M X P) obs := by
  let rhs : MvPolynomial (ModelParam G D M.DomU) ℚ :=
    ∑ o ∈ Finset.univ.filter (fun obs' : ObsAssign D => AgreeOn (Finset.univ \ (X \ X')) obs' obs),
      polyQuery G D M.DomU X P o
  have h := fieldCausalModel_poly_transfer M (polyQuery G D M.DomU X' P obs) rhs (fun r hr => by
    simp only [rhs, map_sum, Rat.cast_sum, ← posModelOfRat_Query G D M.DomU r hr]
    have hdisj : Disjoint X (Finset.univ \ P) :=
      Finset.disjoint_right.mpr fun v hv hvX => (Finset.mem_sdiff.mp hv).2 (hXP hvX)
    have hm := QXY_marginal (posModelOfRat G D M.DomU r hr) (Z := X \ X') Finset.sdiff_subset hdisj obs
    rw [Finset.sdiff_sdiff_eq_self hX'X] at hm
    exact hm.symm)
  rw [eval₂Hom_polyQuery] at h
  simpa only [rhs, map_sum, eval₂Hom_polyQuery, fieldSumOver] using h

lemma fieldQ_union_of_no_cross_confounder {k : Type} [Field k] [CharZero k]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D) {S₁ S₂ : Finset V}
    (hdisj : Disjoint S₁ S₂) (hlat : NoCrossLatent G S₁ S₂) (obs : ObsAssign D) :
    fieldQ M (S₁ ∪ S₂) obs = fieldQ M S₁ obs * fieldQ M S₂ obs := by
  have h := fieldCausalModel_poly_transfer M
    (polyQ G D M.DomU (S₁ ∪ S₂) obs) (polyQ G D M.DomU S₁ obs * polyQ G D M.DomU S₂ obs)
    (fun r hr => by
      simp only [map_mul, Rat.cast_mul, ← posModelOfRat_Q G D M.DomU r hr]
      exact (posModelOfRat G D M.DomU r hr).Q_union_of_no_cross_confounder hdisj hlat obs)
  simpa only [map_mul, eval₂Hom_polyQ] using h

lemma fieldQ_biUnion_factor {k : Type} [Field k] [CharZero k]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D) {ι : Type} [DecidableEq ι] (A : Finset ι) (F : ι → Finset V)
    (hdisj : ∀ e₁ e₂ : ι, e₁ ≠ e₂ → Disjoint (F e₁) (F e₂))
    (hlat : ∀ e₁ e₂ : ι, e₁ ≠ e₂ → NoCrossLatent G (F e₁) (F e₂)) (obs : ObsAssign D) :
    fieldQ M (A.biUnion F) obs = ∏ e ∈ A, fieldQ M (F e) obs := by
  induction A using Finset.induction_on with
  | empty => simp [fieldQ_empty]
  | @insert e A' he ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert he]
    have hd : Disjoint (F e) (A'.biUnion F) := Finset.disjoint_right.mpr fun v hv hve => by
      rcases Finset.mem_biUnion.mp hv with ⟨e', he', hve'⟩
      exact Finset.disjoint_left.mp (hdisj e e' (fun h => he (h ▸ he'))) hve hve'
    have hl : NoCrossLatent G (F e) (A'.biUnion F) := by
      rintro u ⟨h1, w, hw, huw⟩
      rcases Finset.mem_biUnion.mp hw with ⟨e', he', hwe'⟩
      exact hlat e e' (fun h => he (h ▸ he')) u ⟨h1, w, hwe', huw⟩
    rw [fieldQ_union_of_no_cross_confounder M hd hl, ih]

lemma fieldQuery_r4_factor {k : Type} [Field k] [CharZero k]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D) {X S₁ S₂ : Finset V}
    (hdisj : Disjoint S₁ S₂) (hlat : NoCrossLatent G S₁ S₂)
    (h12 : ∀ v ∈ S₁, ∀ w ∈ S₂, G.dir w v → w ∈ X)
    (h21 : ∀ v ∈ S₂, ∀ w ∈ S₁, G.dir w v → w ∈ X) (obs : ObsAssign D) :
    fieldQuery M X (S₁ ∪ S₂) obs =
      fieldQuery M (openIdx G X (S₁ ∪ S₂) S₁) S₁ obs *
      fieldQuery M (openIdx G X (S₁ ∪ S₂) S₂) S₂ obs := by
  have h := fieldCausalModel_poly_transfer M
    (polyQuery G D M.DomU X (S₁ ∪ S₂) obs)
    (polyQuery G D M.DomU (openIdx G X (S₁ ∪ S₂) S₁) S₁ obs *
     polyQuery G D M.DomU (openIdx G X (S₁ ∪ S₂) S₂) S₂ obs)
    (fun r hr => by
      simp only [map_mul, Rat.cast_mul, ← posModelOfRat_Query G D M.DomU r hr]
      exact QXY_eq_block_mul_block (posModelOfRat G D M.DomU r hr) hdisj hlat h12 h21 obs)
  simpa only [map_mul, eval₂Hom_polyQuery] using h

/-- Transferred multi-component latent-projected factorization identity over any char-0 field `k`. -/
lemma fieldQuery_latProj_factorize {k : Type} [Field k] [CharZero k]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D) {H W : Finset V} (hHW : Disjoint H W)
    {ℱ : Finset (Finset V)} (hℱ : ℱ ⊆ PGIDHorizon.latProjCComps G W H) (obs : ObsAssign D) :
    fieldQuery M (ℱ.biUnion id) (latProjBlock G W (ℱ.biUnion id)) obs =
      ∏ C ∈ ℱ, fieldQuery M C (latProjBlock G W C) obs := by
  have h := fieldCausalModel_poly_transfer M
    (polyQuery G D M.DomU (ℱ.biUnion id) (latProjBlock G W (ℱ.biUnion id)) obs)
    (∏ C ∈ ℱ, polyQuery G D M.DomU C (latProjBlock G W C) obs)
    (fun r hr => by
      simp only [map_prod, Rat.cast_prod, ← posModelOfRat_Query G D M.DomU r hr]
      exact PGIDHorizon.QXY_factorize_latProj_subfamily (posModelOfRat G D M.DomU r hr) hHW hℱ obs)
  simpa only [map_prod, eval₂Hom_polyQuery] using h

/-- Cleared-denominator Tian telescoping polynomial identity transferred to any char-0 field `k`. -/
lemma fieldQuery_latProj_telescoping_cleared {k : Type} [Field k] [CharZero k]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : FieldCausalModel k G D) {H P C : Finset V}
    (hHP : H ⊆ P) (hP_anc : G.ancIn P H = P)
    (hC : C ∈ PGIDHorizon.latProjCComps G (P \ H) H)
    {L : List V} (hnodup : L.Nodup) (hmem : ∀ v, v ∈ L ↔ v ∈ H)
    (hord : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      Relation.TransGen G.dir L[i] L[j] → i < j)
    (obs : ObsAssign D) :
    let F := (Finset.range L.length).filter (fun idx => ∃ hk : idx < L.length, L[idx] ∈ C)
    fieldQuery M C (latProjBlock G (P \ H) C) obs *
      (∏ idx ∈ F, fieldQuery M (CausalModel.listPrefix L idx) P obs) =
    ∏ idx ∈ F, fieldQuery M (CausalModel.listPrefix L (idx + 1)) P obs := by
  intro F
  have h := fieldCausalModel_poly_transfer M
    (polyQuery G D M.DomU C (latProjBlock G (P \ H) C) obs *
      ∏ idx ∈ F, polyQuery G D M.DomU (CausalModel.listPrefix L idx) P obs)
    (∏ idx ∈ F, polyQuery G D M.DomU (CausalModel.listPrefix L (idx + 1)) P obs)
    (fun r hr => by
      simp only [map_mul, map_prod, Rat.cast_mul, Rat.cast_prod, ← posModelOfRat_Query G D M.DomU r hr]
      set Mr := posModelOfRat G D M.DomU r hr
      have hpos : Mr.IsPositive := posModelOfRat_isPositive G D M.DomU r hr
      have htel := PGIDHorizon.QXY_latProj_ccomp_telescoping Mr hpos hHP hP_anc hC hnodup hmem hord obs
      rw [htel, Finset.prod_div_distrib]
      have hden_ne : (∏ idx ∈ F, Mr.QXY (CausalModel.listPrefix L idx) (Finset.univ \ P) obs) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro idx _
        exact ne_of_gt (Mr.QXY_pos_of_isPositive hpos _ _ obs)
      exact div_mul_cancel₀ _ hden_ne)
  simpa only [map_mul, map_prod, eval₂Hom_polyQuery] using h

/-! #### Hybrid-Flip (`hg`, `r3`) and Hypergraph Tensor (`tnHyperGenInv`) Soundness over `k` -/

private noncomputable def fieldHybrid {k : Type} [Field k] {G : SemiMarkovianGraph V U}
    {D : ObsDomain V} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M₁ M₂ : FieldCausalModel k G D) (X : Finset V) (S : ι → Finset V)
    (σ : ι → Bool) (obs : ObsAssign D) : k :=
  fieldSumOver (Finset.univ.biUnion S \ X)
    (fun o => ∏ i, (if σ i then fieldQ M₂ (S i) o else fieldQ M₁ (S i) o)) obs

private lemma fieldHybrid_const {k : Type} [Field k] [CharZero k] {G : SemiMarkovianGraph V U}
    {D : ObsDomain V} {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Finset V}
    (hP : BlockPartition G S) (M₁ M₂ : FieldCausalModel k G D) (X : Finset V)
    (b : Bool) (obs : ObsAssign D) :
    fieldHybrid M₁ M₂ X S (fun _ => b) obs =
      fieldQuery (if b then M₂ else M₁) X (Finset.univ.biUnion S) obs := by
  rw [fieldQuery_eq_fieldSumOver]
  unfold fieldHybrid
  apply fieldSumOver_congr; intro o _
  rw [fieldQ_biUnion_factor _ Finset.univ S hP.disj hP.noLat]
  cases b <;> rfl

private lemma fieldHybrid_flip {k : Type} [Field k] [CharZero k] {G : SemiMarkovianGraph V U}
    {D : ObsDomain V} {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Finset V}
    (hP : BlockPartition G S) (M₁ M₂ : FieldCausalModel k G D) (X : Finset V)
    (σ : ι → Bool) (J : Finset ι) (b : Bool) (hσ : ∀ i ∈ J, σ i = b)
    (hagree : ∀ obs,
      fieldQuery M₁ (openIdx G X (Finset.univ.biUnion S) (J.biUnion S)) (J.biUnion S) obs =
      fieldQuery M₂ (openIdx G X (Finset.univ.biUnion S) (J.biUnion S)) (J.biUnion S) obs)
    (obs : ObsAssign D) :
    fieldHybrid M₁ M₂ X S σ obs = fieldHybrid M₁ M₂ X S (flipOn σ J) obs := by
  set Dset := Finset.univ.biUnion S with hDset
  set SJ := J.biUnion S with hSJ
  set O := openIdx G X Dset SJ with hO
  let Mb : Bool → FieldCausalModel k G D := fun c => if c then M₂ else M₁
  let Gc : ObsAssign D → k := fun o =>
    ∏ i ∈ Jᶜ, (if σ i then fieldQ M₂ (S i) o else fieldQ M₁ (S i) o)
  have hsplit : ∀ τ : ι → Bool, (∀ i ∈ Jᶜ, τ i = σ i) → ∀ c : Bool, (∀ i ∈ J, τ i = c) →
      ∀ o, (∏ i, (if τ i then fieldQ M₂ (S i) o else fieldQ M₁ (S i) o)) =
        fieldQ (Mb c) SJ o * Gc o := by
    intro τ hτc c hτ o
    rw [← Finset.prod_mul_prod_compl J]
    congr 1
    · rw [hSJ, fieldQ_biUnion_factor (Mb c) J S hP.disj hP.noLat]
      apply Finset.prod_congr rfl; intro i hi
      rw [hτ i hi]; cases c <;> rfl
    · apply Finset.prod_congr rfl; intro i hi; rw [hτc i hi]
  have hflipc : ∀ i ∈ Jᶜ, flipOn σ J i = σ i := fun i hi => by
    simp [flipOn, Finset.mem_compl.mp hi]
  have hflipJ : ∀ i ∈ J, flipOn σ J i = !b := fun i hi => by
    simp [flipOn, hi, hσ i hi]
  unfold fieldHybrid
  rw [← hDset]
  have e1 := hsplit σ (fun _ _ => rfl) b hσ
  have e2 := hsplit (flipOn σ J) hflipc (!b) hflipJ
  simp_rw [e1, e2]
  apply fieldSumOver_block_swap (Z₁ := SJ \ O)
  · intro v hv
    obtain ⟨hvSJ, hvO⟩ := Finset.mem_sdiff.mp hv
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvSJ
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hvi⟩
    · intro hvX
      exact hvO (Finset.mem_inter.mpr ⟨hvSJ, Finset.mem_union_left _ hvX⟩)
  · intro o o' hagr
    apply Finset.prod_congr rfl; intro i hi
    have hiJ : i ∉ J := Finset.mem_compl.mp hi
    have hSi : ∀ v ∈ S i, v ∈ Dset \ SJ := by
      intro v hv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩, ?_⟩
      intro hvSJ
      obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hvSJ
      exact Finset.disjoint_left.mp (hP.disj i j (fun h => hiJ (h ▸ hj))) hv hvj
    have hnotZ : ∀ v ∈ S i, v ∉ SJ \ O := fun v hv hvZ =>
      (Finset.mem_sdiff.mp (hSi v hv)).2 (Finset.mem_sdiff.mp hvZ).1
    have hpaZ : ∀ v ∈ S i, ∀ w, G.dir w v → w ∉ SJ \ O := by
      intro v hv w hw hwZ
      obtain ⟨hwSJ, hwO⟩ := Finset.mem_sdiff.mp hwZ
      exact hwO (Finset.mem_inter.mpr ⟨hwSJ, Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hSi v hv, hw⟩)⟩)
    have hag : ∀ v, v ∉ SJ \ O → o v = o' v := fun v hv =>
      hagr v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩)
    have hQ : ∀ M : FieldCausalModel k G D, fieldQ M (S i) o = fieldQ M (S i) o' := fun M =>
      fieldQ_depends_on_set_and_pa M (S i) (fun v hv => hag v (hnotZ v hv))
        (fun v hv w hw => hag w (hpaZ v hv w hw))
    rw [hQ M₁, hQ M₂]
  · intro o
    have k1 : ∀ c : Bool, fieldSumOver (SJ \ O) (fieldQ (Mb c) SJ) o =
        fieldQuery (Mb c) O SJ o := fun c => (fieldQuery_eq_fieldSumOver (Mb c) O SJ o).symm
    rw [k1, k1]
    cases b
    · exact hagree o
    · exact (hagree o).symm

private lemma fieldHg_transfer {k : Type} [Field k] [CharZero k] {G : SemiMarkovianGraph V U}
    {D : ObsDomain V} {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Finset V}
    (hP : BlockPartition G S) (M₁ M₂ : FieldCausalModel k G D) (X : Finset V)
    {ok : Finset ι → Prop}
    (hok : ∀ J, ok J → ∀ obs,
      fieldQuery M₁ (openIdx G X (Finset.univ.biUnion S) (J.biUnion S)) (J.biUnion S) obs =
      fieldQuery M₂ (openIdx G X (Finset.univ.biUnion S) (J.biUnion S)) (J.biUnion S) obs)
    (hr : Relation.ReflTransGen (FlipStep ok) (fun _ => false) (fun _ => true))
    (obs : ObsAssign D) :
    fieldQuery M₁ X (Finset.univ.biUnion S) obs = fieldQuery M₂ X (Finset.univ.biUnion S) obs := by
  have hreach : ∀ {σ τ : ι → Bool}, Relation.ReflTransGen (FlipStep ok) σ τ →
      fieldHybrid M₁ M₂ X S σ obs = fieldHybrid M₁ M₂ X S τ obs := by
    intro σ τ h
    induction h with
    | refl => rfl
    | tail _ hstep ih =>
      obtain ⟨J, b, hJ, hσ, rfl⟩ := hstep
      rw [ih]
      exact fieldHybrid_flip hP M₁ M₂ X _ J b hσ (hok J hJ) obs
  have h := hreach hr
  rwa [fieldHybrid_const hP, fieldHybrid_const hP] at h

/-! #### Patch helpers for `tnHyperGenInv` over `k` -/

private noncomputable def fPatch {D : ObsDomain V} (S : Finset V) (x : ∀ v : S, D.Dom v.val)
    (obs : ObsAssign D) : ObsAssign D :=
  fun v => if h : v ∈ S then x ⟨v, h⟩ else obs v

private noncomputable def fPatchBiUnion {L : Type} [DecidableEq L] {D : ObsDomain V}
    (S : Finset L) (I : L → Finset V)
    (_hdisj : ∀ l₁ l₂ : L, l₁ ≠ l₂ → Disjoint (I l₁) (I l₂))
    (x : LegAssign (fun l => ∀ v : I l, D.Dom v.val) S) (obs : ObsAssign D) : ObsAssign D :=
  fun v =>
    if h : ∃ l : S, v ∈ I l.val then
      x (Classical.choose h) ⟨v, Classical.choose_spec h⟩
    else obs v

private lemma fPatchBiUnion_mem {L : Type} [DecidableEq L] {D : ObsDomain V}
    {S : Finset L} {I : L → Finset V}
    (hdisj : ∀ l₁ l₂ : L, l₁ ≠ l₂ → Disjoint (I l₁) (I l₂))
    (x : LegAssign (fun l => ∀ v : I l, D.Dom v.val) S) (obs : ObsAssign D)
    {l : L} (hl : l ∈ S) {v : V} (hv : v ∈ I l) :
    fPatchBiUnion S I hdisj x obs v = x ⟨l, hl⟩ ⟨v, hv⟩ := by
  unfold fPatchBiUnion
  have hex : ∃ l' : S, v ∈ I l'.val := ⟨⟨l, hl⟩, hv⟩
  simp only [hex, ↓reduceDIte]
  have hspec := Classical.choose_spec hex
  have heq : Classical.choose hex = ⟨l, hl⟩ := by
    by_contra hne
    have hval : (Classical.choose hex).val ≠ l := fun h => hne (Subtype.ext h)
    exact Finset.disjoint_left.mp (hdisj _ _ hval) hspec hv
  exact apply_dep_eq (P := fun l' : S => I l'.val) x heq _ _

private lemma fPatchBiUnion_notMem {L : Type} [DecidableEq L] {D : ObsDomain V}
    {S : Finset L} {I : L → Finset V}
    (hdisj : ∀ l₁ l₂ : L, l₁ ≠ l₂ → Disjoint (I l₁) (I l₂))
    (x : LegAssign (fun l => ∀ v : I l, D.Dom v.val) S) (obs : ObsAssign D)
    {v : V} (hv : v ∉ S.biUnion I) :
    fPatchBiUnion S I hdisj x obs v = obs v := by
  unfold fPatchBiUnion
  have hno : ¬ ∃ l' : S, v ∈ I l'.val := fun ⟨l', hl'⟩ => hv (Finset.mem_biUnion.mpr ⟨l'.val, l'.2, hl'⟩)
  simp only [hno, ↓reduceDIte]

private lemma fieldSumOver_eq_sum_fPatch {k : Type} [Field k] {D : ObsDomain V}
    (Z : Finset V) (f : ObsAssign D → k) (obs : ObsAssign D) :
    fieldSumOver Z f obs = ∑ x : (∀ v : Z, D.Dom v.val), f (fPatch Z x obs) := by
  unfold fieldSumOver
  refine Finset.sum_bij'
    (fun o _ v => o v.val)
    (fun x _ => fPatch Z x obs)
    (fun _ _ => Finset.mem_univ _)
    (fun x _ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, AgreeOn, Finset.mem_sdiff]
      intro v hv
      simp only [fPatch, hv, ↓reduceDIte])
    (fun o ho => by
      have hagr := (Finset.mem_filter.mp ho).2
      funext v
      by_cases hv : v ∈ Z
      · simp only [fPatch, hv, ↓reduceDIte]
      · simp only [fPatch, hv, ↓reduceDIte]
        exact (hagr v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)).symm)
    (fun x _ => by funext v; simp only [fPatch, v.2, ↓reduceDIte])
    (fun o ho => by
      have hagr := (Finset.mem_filter.mp ho).2
      congr 1; funext v
      by_cases hv : v ∈ Z
      · simp only [fPatch, hv, ↓reduceDIte]
      · simp only [fPatch, hv, ↓reduceDIte]
        exact hagr v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩))

/-- **HEADLINE THEOREM 3A (`EqGeneralTNGenInvDerivable.sound_fieldSEM`):**
Every derivation in the r.e. `ofEq`-only graph calculus `EqGeneralTNGenInvDerivable` is sound for
pairs of regular (`AllMargNonzero k`) normalized `FieldCausalModel k G D` over **any**
characteristic-zero field `k` (allowing signed real, complex, or arbitrary char-0 field entries,
with possibly different latent domains `M₁.DomU`, `M₂.DomU`). -/
theorem EqGeneralTNGenInvDerivable.sound_fieldSEM
    {k : Type} [Field k] [CharZero k]
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X P : Finset V} (h : EqGeneralTNGenInvDerivable G 𝒟 X P)
    {D : ObsDomain V} (M₁ M₂ : FieldCausalModel k G D)
    (hReg₁ : AllMargNonzero k M₁) (_hReg₂ : AllMargNonzero k M₂)
    (hInput : ∀ p ∈ 𝒟, ∀ obs : ObsAssign D, fieldQXY M₁ p.1 p.2 obs = fieldQXY M₂ p.1 p.2 obs) :
    ∀ obs : ObsAssign D, fieldQuery M₁ X P obs = fieldQuery M₂ X P obs := by
  induction h with
  | @input p hp _ =>
    intro obs
    unfold fieldQuery
    have hcc : Finset.univ \ (Finset.univ \ p.2) = p.2 := by ext v; simp
    rw [hcc]
    exact hInput p hp obs
  | empty P =>
    intro obs
    rw [fieldQuery_empty M₁ P obs, fieldQuery_empty M₂ P obs]
  | @canon_down X P hXP _ ih =>
    intro obs
    rw [← fieldQuery_canon M₁ hXP obs, ← fieldQuery_canon M₂ hXP obs]
    exact ih obs
  | @canon_up X P hXP _ ih =>
    intro obs
    rw [fieldQuery_canon M₁ hXP obs, fieldQuery_canon M₂ hXP obs]
    exact ih obs
  | @r1 X P X' hXP hX'X _ ih =>
    intro obs
    rw [fieldQuery_r1 M₁ hXP hX'X obs, fieldQuery_r1 M₂ hXP hX'X obs]
    exact fieldSumOver_congr (fun o _ => ih o)
  | @r2 X P C hXP hanc _ ih =>
    intro obs
    set W := P \ X
    set K := PGIDHorizon.latProjCCompOfSet G W X C
    set ℱ := (PGIDHorizon.latProjCComps G W X).filter (fun comp => comp ⊆ K)
    have hK_eq : K = ℱ.biUnion id := PGIDHorizon.latProjCCompOfSet_eq_biUnion G W X C
    have hHW : Disjoint X W := Finset.disjoint_sdiff
    have hℱ_sub : ℱ ⊆ PGIDHorizon.latProjCComps G W X := Finset.filter_subset _ _
    rw [hK_eq,
        fieldQuery_latProj_factorize M₁ hHW hℱ_sub obs,
        fieldQuery_latProj_factorize M₂ hHW hℱ_sub obs]
    apply Finset.prod_congr rfl; intro comp hcomp
    rcases PGIDHorizon.exists_latProj_topo_list G X with ⟨L, hnodup, hmem, hord⟩
    set F := (Finset.range L.length).filter (fun idx => ∃ hk : idx < L.length, L[idx] ∈ comp)
    have htel₁ := fieldQuery_latProj_telescoping_cleared M₁ hXP hanc (hℱ_sub hcomp) hnodup hmem hord obs
    have htel₂ := fieldQuery_latProj_telescoping_cleared M₂ hXP hanc (hℱ_sub hcomp) hnodup hmem hord obs
    dsimp only at htel₁ htel₂
    have hpref_sub : ∀ m, CausalModel.listPrefix L m ⊆ X := fun m v hv =>
      (hmem v).mp (List.mem_of_mem_take (List.mem_toFinset.mp hv))
    have hpref_eq : ∀ m,
        fieldQuery M₁ (CausalModel.listPrefix L m) P obs =
        fieldQuery M₂ (CausalModel.listPrefix L m) P obs := by
      intro m
      rw [fieldQuery_r1 M₁ hXP (hpref_sub m) obs, fieldQuery_r1 M₂ hXP (hpref_sub m) obs]
      exact fieldSumOver_congr (fun o _ => ih o)
    have hnum : (∏ idx ∈ F, fieldQuery M₁ (CausalModel.listPrefix L (idx + 1)) P obs) =
        ∏ idx ∈ F, fieldQuery M₂ (CausalModel.listPrefix L (idx + 1)) P obs :=
      Finset.prod_congr rfl (fun idx _ => hpref_eq (idx + 1))
    have hden : (∏ idx ∈ F, fieldQuery M₁ (CausalModel.listPrefix L idx) P obs) =
        ∏ idx ∈ F, fieldQuery M₂ (CausalModel.listPrefix L idx) P obs :=
      Finset.prod_congr rfl (fun idx _ => hpref_eq idx)
    have hden_ne : (∏ idx ∈ F, fieldQuery M₁ (CausalModel.listPrefix L idx) P obs) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro idx _
      exact hReg₁ _ _ ((hpref_sub idx).trans hXP) obs
    apply mul_right_cancel₀ hden_ne
    rw [htel₁, hnum, ← htel₂, hden]
  | @r4 X S₁ S₂ hdisj hlat h12 h21 _ _ ihT ih1 =>
    intro obs
    have eT := ihT obs
    have e1 := ih1 obs
    rw [fieldQuery_r4_factor M₁ hdisj hlat h12 h21 obs,
        fieldQuery_r4_factor M₂ hdisj hlat h12 h21 obs, ← e1] at eT
    have hne : fieldQuery M₁ (openIdx G X (S₁ ∪ S₂) S₁) S₁ obs ≠ 0 :=
      hReg₁ _ _ Finset.inter_subset_left obs
    exact mul_left_cancel₀ hne eT
  | @r3 A Mid L X hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
    intro obs
    let S3 : Fin 3 → Finset V := ![A, Mid, L]
    have hP3 : BlockPartition G S3 :=
      { disj := fun i j hij => by
          fin_cases i <;> fin_cases j <;> simp_all [S3, disjoint_comm]
        noLat := fun i j hij => by
          fin_cases i <;> fin_cases j
          all_goals first
            | exact absurd rfl hij
            | exact lAM | exact lAL | exact lML
            | exact lAM.symm | exact lAL.symm | exact lML.symm }
    have hU3 : Finset.univ.biUnion S3 = A ∪ Mid ∪ L := by
      ext v; simp [S3, Fin.exists_fin_succ]
    have h12 : ({1, 2} : Finset (Fin 3)).biUnion S3 = Mid ∪ L := by ext v; simp [S3]
    have h1 : ({1} : Finset (Fin 3)).biUnion S3 = Mid := by ext v; simp [S3]
    have h01 : ({0, 1} : Finset (Fin 3)).biUnion S3 = A ∪ Mid := by ext v; simp [S3]
    let ok3 : Finset (Fin 3) → Prop := fun J => J = {1, 2} ∨ J = {1} ∨ J = {0, 1}
    have hpath : Relation.ReflTransGen (FlipStep ok3) (fun _ => false) (fun _ => true) := by
      have s1 : FlipStep ok3 (fun _ => false) (flipOn (fun _ => false) {1, 2}) :=
        ⟨{1, 2}, false, Or.inl rfl, fun _ _ => rfl, rfl⟩
      have s2 : FlipStep ok3 (flipOn (fun _ => false) {1, 2})
          (flipOn (flipOn (fun _ => false) {1, 2}) {1}) :=
        ⟨{1}, true, Or.inr (Or.inl rfl), fun i hi => by
          have hi1 : i = 1 := Finset.mem_singleton.mp hi
          subst hi1; simp [flipOn], rfl⟩
      have s3 : FlipStep ok3 (flipOn (flipOn (fun _ => false) {1, 2}) {1}) (fun _ => true) :=
        ⟨{0, 1}, false, Or.inr (Or.inr rfl),
          fun i hi => by
            fin_cases i <;> simp [flipOn] at hi ⊢,
          by funext i; fin_cases i <;> simp [flipOn]⟩
      exact ((Relation.ReflTransGen.single s1).tail s2).tail s3
    rw [← hU3]
    refine fieldHg_transfer hP3 M₁ M₂ X (ok := ok3) ?_ hpath obs
    intro J hJ o
    rcases hJ with rfl | rfl | rfl
    · rw [hU3, h12]; exact ih2 o
    · rw [hU3, h1]; exact ih3 o
    · rw [hU3, h01]; exact ih1 o
  | @hg ι _ _ S X 𝒥 hP _ hr ih =>
    intro obs
    exact fieldHg_transfer hP M₁ M₂ X (fun J hJ o => ih J hJ o) hr obs
  | @tnHyperGenInv E L _ _ _ _ X_T P_T F I inc Prem hX_sub hFp hFdisj hFlat hIp hIdisj hL_cov
      hdep hP_Isub _ hEq ih =>
    intro obs
    let LegDom : L → Type := fun l => ∀ v : I l, D.Dom v.val
    let T : FieldCausalModel k G D → ∀ e : E, HNTensorK k LegDom (inc e) :=
      fun M' e x => fieldQ M' (F e) (fPatchBiUnion (inc e) I hIdisj x obs)
    have hI_sub_M : ∀ l : L, I l ⊆ P_T \ X_T := fun l =>
      hIp ▸ Finset.subset_biUnion_of_mem I (Finset.mem_univ l)
    have hSub_eval : ∀ (M' : FieldCausalModel k G D) (A : Finset E) (O : Finset L)
        (hIsub : ((A.biUnion inc) \ O).biUnion I ⊆ A.biUnion F) (x : LegAssign LegDom O),
        fieldQuery M' (A.biUnion F \ ((A.biUnion inc) \ O).biUnion I) (A.biUnion F)
          (fPatchBiUnion O I hIdisj x obs) =
        evalSubTNK inc (T M') A O x := by
      intro M' A O hIsub x
      set WA : Finset L := (A.biUnion inc) \ O
      set o0 : ObsAssign D := fPatchBiUnion O I hIdisj x obs
      rw [fieldQuery_eq_fieldSumOver, fieldSumOver_eq_sum_fPatch]
      have hset : A.biUnion F \ (A.biUnion F \ WA.biUnion I) = WA.biUnion I :=
        Finset.sdiff_sdiff_eq_self hIsub
      have hW_mem : ∀ v : (WA.biUnion I : Finset V), ∃ l : WA, v.val ∈ I l.val := by
        intro v
        rcases Finset.mem_biUnion.mp v.2 with ⟨l, hl, hvl⟩
        exact ⟨⟨l, hl⟩, hvl⟩
      let eW : LegAssign LegDom WA ≃ (∀ v : (A.biUnion F \ (A.biUnion F \ WA.biUnion I) : Finset V), D.Dom v.val) :=
        { toFun := fun w v =>
            let v' : (WA.biUnion I : Finset V) := ⟨v.val, Eq.mp (congrArg (v.val ∈ ·) hset) v.2⟩
            w (Classical.choose (hW_mem v')) ⟨v.val, Classical.choose_spec (hW_mem v')⟩
          invFun := fun g l v => g ⟨v.val, hset.symm ▸ Finset.mem_biUnion.mpr ⟨l.val, l.2, v.2⟩⟩
          left_inv := fun w => by
            funext l v
            set v' : (WA.biUnion I : Finset V) := ⟨v.val, Finset.mem_biUnion.mpr ⟨l.val, l.2, v.2⟩⟩
            have hEq : Classical.choose (hW_mem v') = l := by
              by_contra hne
              exact Finset.disjoint_left.mp
                (hIdisj _ _ (fun h => hne (Subtype.ext h)))
                (Classical.choose_spec (hW_mem v')) v.2
            exact apply_dep_eq (P := fun l' : WA => I l'.val) w hEq _ _
          right_inv := fun g => by funext v; rfl }
      rw [← Equiv.sum_comp eW]
      unfold evalSubTNK
      apply Finset.sum_congr rfl; intro w _
      have hpat : fPatch (A.biUnion F \ (A.biUnion F \ WA.biUnion I)) (eW w) o0 =
          fPatchBiUnion WA I hIdisj w o0 := by
        funext v
        by_cases hv : v ∈ WA.biUnion I
        · rcases Finset.mem_biUnion.mp hv with ⟨l, hl, hvl⟩
          have hv' : v ∈ A.biUnion F \ (A.biUnion F \ WA.biUnion I) := hset.symm ▸ hv
          rw [fPatchBiUnion_mem hIdisj w o0 hl hvl]
          simp only [fPatch, hv', ↓reduceDIte, eW, Equiv.coe_fn_mk]
          have hEq : Classical.choose (hW_mem ⟨v, hv⟩) = ⟨l, hl⟩ := by
            by_contra hne
            exact Finset.disjoint_left.mp
              (hIdisj _ _ (fun h => hne (Subtype.ext h)))
              (Classical.choose_spec (hW_mem ⟨v, hv⟩)) hvl
          exact apply_dep_eq (P := fun l' : WA => I l'.val) w hEq _ _
        · have hv' : v ∉ A.biUnion F \ (A.biUnion F \ WA.biUnion I) := by rwa [hset]
          rw [fPatchBiUnion_notMem hIdisj w o0 hv]
          simp only [fPatch, hv', ↓reduceDIte]
      rw [hpat, fieldQ_biUnion_factor M' A F hFdisj hFlat, ← Finset.prod_coe_sort]
      apply Finset.prod_congr rfl; intro e _
      dsimp only [T]
      have hdep_agree : ∀ v ∈ F e.val ∪ paSet G (F e.val),
          fPatchBiUnion WA I hIdisj w o0 v =
          fPatchBiUnion (inc e.val) I hIdisj
            (fun l => if hO : l.val ∈ O then x ⟨l.val, hO⟩
              else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, hO⟩⟩) obs v := by
        intro v hv
        by_cases hvM : v ∈ P_T \ X_T
        · have hvInc : v ∈ (inc e.val).biUnion I := hdep e.val (Finset.mem_inter.mpr ⟨hv, hvM⟩)
          rcases Finset.mem_biUnion.mp hvInc with ⟨l, hlInc, hvl⟩
          have hlA : l ∈ A.biUnion inc := Finset.mem_biUnion.mpr ⟨e.val, e.2, hlInc⟩
          by_cases hlO : l ∈ O
          · have hvNotWA : v ∉ WA.biUnion I := fun h => by
              rcases Finset.mem_biUnion.mp h with ⟨l', hl'WA, hvl'⟩
              have hne : l' ≠ l := fun h => (Finset.mem_sdiff.mp hl'WA).2 (h ▸ hlO)
              exact Finset.disjoint_left.mp (hIdisj l' l hne) hvl' hvl
            rw [fPatchBiUnion_notMem hIdisj w o0 hvNotWA]
            dsimp only [o0]
            rw [fPatchBiUnion_mem hIdisj x obs hlO hvl, fPatchBiUnion_mem hIdisj _ obs hlInc hvl]
            simp only [hlO, ↓reduceDIte]
          · have hlWA : l ∈ WA := Finset.mem_sdiff.mpr ⟨hlA, hlO⟩
            rw [fPatchBiUnion_mem hIdisj w o0 hlWA hvl, fPatchBiUnion_mem hIdisj _ obs hlInc hvl]
            simp only [hlO, ↓reduceDIte]
        · have hnotWA : v ∉ WA.biUnion I := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨l, _, hvl⟩; exact hvM (hI_sub_M l hvl)
          have hnotO : v ∉ O.biUnion I := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨l, _, hvl⟩; exact hvM (hI_sub_M l hvl)
          have hnotInc : v ∉ (inc e.val).biUnion I := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨l, _, hvl⟩; exact hvM (hI_sub_M l hvl)
          rw [fPatchBiUnion_notMem hIdisj w o0 hnotWA]
          dsimp only [o0]
          rw [fPatchBiUnion_notMem hIdisj x obs hnotO, fPatchBiUnion_notMem hIdisj _ obs hnotInc]
      exact fieldQ_depends_on_set_and_pa M' (F e.val)
        (fun v hv => hdep_agree v (Finset.mem_union_left _ hv))
        (fun v hv w' hw' => hdep_agree w' (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, hw'⟩)))
    have hPrem : ∀ p ∈ Prem, evalSubTNK inc (T M₁) p.1 p.2 = evalSubTNK inc (T M₂) p.1 p.2 := by
      intro p hp; funext x
      rw [← hSub_eval M₁ p.1 p.2 (hP_Isub p hp) x, ← hSub_eval M₂ p.1 p.2 (hP_Isub p hp) x]
      exact ih p hp _
    have hFull_Isub : ((Finset.univ.biUnion inc) \ ∅).biUnion I ⊆ Finset.univ.biUnion F := by
      rw [Finset.sdiff_empty, hL_cov, hIp, hFp]; exact Finset.sdiff_subset
    have hFull_X : Finset.univ.biUnion F \ ((Finset.univ.biUnion inc) \ ∅).biUnion I = X_T := by
      rw [Finset.sdiff_empty, hL_cov, hIp, hFp]; exact Finset.sdiff_sdiff_eq_self hX_sub
    have hPat0 : fPatchBiUnion (∅ : Finset L) I hIdisj emptyLegAssign obs = obs := by
      funext v; exact fPatchBiUnion_notMem hIdisj emptyLegAssign obs (by simp)
    have hT1 := hSub_eval M₁ Finset.univ ∅ hFull_Isub emptyLegAssign
    have hT2 := hSub_eval M₂ Finset.univ ∅ hFull_Isub emptyLegAssign
    rw [hFull_X, hFp, hPat0] at hT1 hT2
    rw [hT1, hT2]
    exact congrFun (genInvTNEq_to_hyperTNEntailsK hEq k LegDom (T M₁) (T M₂) hPrem) emptyLegAssign

/-! #### Component Extraction via `r2` (`extraction_component_r2`) -/

/-- Natural leg incidence of a site partition `F : E → Finset V` in graph `G`:
site `e` is incident to its own vertices `F e` and their observed parents `paSet G (F e)`. -/
def siteInc (G : SemiMarkovianGraph V U) {E : Type} (F : E → Finset V) (e : E) : Finset V :=
  F e ∪ paSet G (F e)

private lemma extraction_component_identities
    (G : SemiMarkovianGraph V U) {E : Type} [DecidableEq E]
    (F : E → Finset V)
    (hFdisj : ∀ e₁ e₂ : E, e₁ ≠ e₂ → Disjoint (F e₁) (F e₂))
    (hFlat : ∀ e₁ e₂ : E, e₁ ≠ e₂ → NoCrossLatent G (F e₁) (F e₂))
    (A_sites : Finset E) (C : Finset V)
    (hCA : C ⊆ A_sites.biUnion F) (hAnc : G.ancIn (A_sites.biUnion F) C = A_sites.biUnion F)
    {B_sites : Finset E}
    (hB : B_sites ∈ internalComps (siteInc G F) A_sites (Finset.univ \ (A_sites.biUnion F \ C))) :
    let A := A_sites.biUnion F
    let B := B_sites.biUnion F
    PGIDHorizon.latProjCCompOfSet G (A \ C) C (C ∩ B) = C ∩ B ∧
    latProjBlock G (A \ C) (C ∩ B) = B := by
  intro A B
  set O : Finset V := Finset.univ \ (A \ C)
  have hBsubA : B_sites ⊆ A_sites := internalComps_subset (siteInc G F) hB
  have hBA : B ⊆ A := Finset.biUnion_subset_biUnion_of_subset_left F hBsubA
  -- Any directed step `p → q` with `p ∈ A \ C` and `q ∈ A` keeps `p, q` in the SAME site component!
  have hdir_same : ∀ {p q : V}, p ∈ A \ C → q ∈ A → G.dir p q → (p ∈ B ↔ q ∈ B) := by
    intro p q hpW hqA hpq
    have hpA : p ∈ A := (Finset.mem_sdiff.mp hpW).1
    rcases Finset.mem_biUnion.mp hpA with ⟨ep, hepA, hpep⟩
    rcases Finset.mem_biUnion.mp hqA with ⟨eq, heqA, hqeq⟩
    have hp_in_inc_ep : p ∈ siteInc G F ep := Finset.mem_union_left _ hpep
    have hp_in_inc_eq : p ∈ siteInc G F eq := Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ p, q, hqeq, hpq⟩)
    have hp_int : p ∈ (A_sites.biUnion (siteInc G F)) \ O :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨ep, hepA, hp_in_inc_ep⟩,
        fun hpO => (Finset.mem_sdiff.mp hpO).2 hpW⟩
    constructor
    · intro hpB
      rcases Finset.mem_biUnion.mp hpB with ⟨ep', hep'B, hpep'⟩
      have heq_ep : ep' = ep := by
        by_contra hne
        exact Finset.disjoint_left.mp (hFdisj ep' ep hne) hpep' hpep
      have hepB : ep ∈ B_sites := heq_ep ▸ hep'B
      have heqB : eq ∈ B_sites :=
        internalComps_closed_leg (siteInc G F) hB hepB heqA hp_int hp_in_inc_ep hp_in_inc_eq
      exact Finset.mem_biUnion.mpr ⟨eq, heqB, hqeq⟩
    · intro hqB
      rcases Finset.mem_biUnion.mp hqB with ⟨eq', heq'B, hqeq'⟩
      have heq_eq : eq' = eq := by
        by_contra hne
        exact Finset.disjoint_left.mp (hFdisj eq' eq hne) hqeq' hqeq
      have heqB : eq ∈ B_sites := heq_eq ▸ heq'B
      have hepB : ep ∈ B_sites :=
        internalComps_closed_leg (siteInc G F) hB heqB hepA hp_int hp_in_inc_eq hp_in_inc_ep
      exact Finset.mem_biUnion.mpr ⟨ep, hepB, hpep⟩
  -- Forward invariance of `B` under `reachVia G (A \ C)`
  have hreach_fwd : ∀ {x y : V}, reachVia G (A \ C) x y → x ∈ B → y ∈ A → y ∈ B := by
    intro x y hp
    induction hp with
    | refl => intro hx _; exact hx
    | @tail p q _ hpq ih =>
      intro hxB hqA
      have hpB : p ∈ B := ih hxB (Finset.mem_sdiff.mp hpq.1).1
      exact (hdir_same hpq.1 hqA hpq.2).mp hpB
  -- Backward invariance of `B` under `reachVia G (A \ C)`
  have hreach_bwd : ∀ {x y : V}, reachVia G (A \ C) x y → x ∈ A → y ∈ B → x ∈ B := by
    intro x y hp
    refine Relation.ReflTransGen.head_induction_on hp (fun _ hy => hy) ?_
    intro p q hpq hqy ih _ hyB
    have hqA : q ∈ A := by
      rcases Relation.ReflTransGen.cases_head hqy with rfl | ⟨_, hqr, _⟩
      · exact hBA hyB
      · exact (Finset.mem_sdiff.mp hqr.1).1
    have hqB : q ∈ B := ih hqA hyB
    exact (hdir_same hpq.1 hqA hpq.2).mpr hqB
  -- `latProjBi` preserves membership in `B`
  have hbi_pres : ∀ {x y : V}, x ∈ C ∩ B → y ∈ C → latProjBi G (A \ C) x y → y ∈ C ∩ B := by
    intro x y hxCB hyC hbi
    have hxB : x ∈ B := (Finset.mem_inter.mp hxCB).2
    have hyA : y ∈ A := hCA hyC
    refine Finset.mem_inter.mpr ⟨hyC, ?_⟩
    rcases hbi with ⟨_, ⟨w, hw, hwx, hwy⟩ | ⟨u, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩
    · have hwB : w ∈ B := hreach_bwd hwx (Finset.mem_sdiff.mp hw).1 hxB
      exact hreach_fwd hwy hwB hyA
    · have haA : G.uChild₁ u ∈ A := by
        rcases Relation.ReflTransGen.cases_head h1 with h | ⟨_, hstep, _⟩
        · exact h ▸ hBA hxB
        · exact (Finset.mem_sdiff.mp hstep.1).1
      have hbA : G.uChild₂ u ∈ A := by
        rcases Relation.ReflTransGen.cases_head h2 with h | ⟨_, hstep, _⟩
        · exact h ▸ hyA
        · exact (Finset.mem_sdiff.mp hstep.1).1
      have haB : G.uChild₁ u ∈ B := hreach_bwd h1 haA hxB
      rcases Finset.mem_biUnion.mp haB with ⟨ea, heaB, haea⟩
      rcases Finset.mem_biUnion.mp hbA with ⟨eb, _, hbeb⟩
      have heab : ea = eb := by
        by_contra hne
        exact hFlat ea eb hne u ⟨⟨G.uChild₁ u, haea, Or.inl rfl⟩, ⟨G.uChild₂ u, hbeb, Or.inr rfl⟩⟩
      have hbB : G.uChild₂ u ∈ B := Finset.mem_biUnion.mpr ⟨eb, heab ▸ heaB, hbeb⟩
      exact hreach_fwd h2 hbB hyA
    · have haA : G.uChild₂ u ∈ A := by
        rcases Relation.ReflTransGen.cases_head h1 with h | ⟨_, hstep, _⟩
        · exact h ▸ hBA hxB
        · exact (Finset.mem_sdiff.mp hstep.1).1
      have hbA : G.uChild₁ u ∈ A := by
        rcases Relation.ReflTransGen.cases_head h2 with h | ⟨_, hstep, _⟩
        · exact h ▸ hyA
        · exact (Finset.mem_sdiff.mp hstep.1).1
      have haB : G.uChild₂ u ∈ B := hreach_bwd h1 haA hxB
      rcases Finset.mem_biUnion.mp haB with ⟨ea, heaB, haea⟩
      rcases Finset.mem_biUnion.mp hbA with ⟨eb, _, hbeb⟩
      have heab : ea = eb := by
        by_contra hne
        exact hFlat ea eb hne u ⟨⟨G.uChild₂ u, haea, Or.inr rfl⟩, ⟨G.uChild₁ u, hbeb, Or.inl rfl⟩⟩
      have hbB : G.uChild₁ u ∈ B := Finset.mem_biUnion.mpr ⟨eb, heab ▸ heaB, hbeb⟩
      exact hreach_fwd h2 hbB hyA
  -- Part 1: `latProjCCompOfSet G (A \ C) C (C ∩ B) = C ∩ B`
  have hCComp : PGIDHorizon.latProjCCompOfSet G (A \ C) C (C ∩ B) = C ∩ B := by
    apply Finset.Subset.antisymm _ (PGIDHorizon.subset_latProjCCompOfSet G Finset.inter_subset_left)
    intro y hy
    rcases (PGIDHorizon.mem_latProjCCompOfSet_iff G).mp hy with ⟨x, hx, hpath⟩
    have hxCB : x ∈ C ∩ B := (Finset.mem_inter.mp hx).1
    have hstep : ∀ z, Relation.ReflTransGen (PGIDHorizon.latProjBiIn G (A \ C) C) x z → z ∈ C ∩ B := by
      intro z hp
      induction hp with
      | refl => exact hxCB
      | tail _ hbc ih => exact hbi_pres ih hbc.2.1 hbc.2.2
    exact hstep y hpath
  -- Part 2: `latProjBlock G (A \ C) (C ∩ B) = B`
  have hBlk : latProjBlock G (A \ C) (C ∩ B) = B := by
    apply Finset.Subset.antisymm
    · intro v hv
      simp only [latProjBlock, Finset.mem_union, Finset.mem_filter] at hv
      rcases hv with hvCB | ⟨hvW, c, hcCB, hvc⟩
      · exact (Finset.mem_inter.mp hvCB).2
      · exact hreach_bwd hvc (Finset.mem_sdiff.mp hvW).1 (Finset.mem_inter.mp hcCB).2
    · intro v hvB
      simp only [latProjBlock, Finset.mem_union, Finset.mem_filter]
      by_cases hvC : v ∈ C
      · exact Or.inl (Finset.mem_inter.mpr ⟨hvC, hvB⟩)
      · right
        have hvW : v ∈ A \ C := Finset.mem_sdiff.mpr ⟨hBA hvB, hvC⟩
        have hvAll : v ∈ latProjBlock G (A \ C) C := by
          have hall := PGIDHorizon.latProjBlock_eq_ancIn G hCA
          rw [hAnc] at hall
          rw [hall]; exact hBA hvB
        simp only [latProjBlock, Finset.mem_union, Finset.mem_filter] at hvAll
        rcases hvAll with hvC' | ⟨_, c, hcC, hvc⟩
        · exact absurd hvC' hvC
        · exact ⟨hvW, c, Finset.mem_inter.mpr ⟨hcC, hreach_fwd hvc hvB (hCA hcC)⟩, hvc⟩
  exact ⟨hCComp, hBlk⟩

/-- **HEADLINE THEOREM 3B (`extraction_component_r2`):**
For any retained district-guard sequent `(C, A)` (where `A = A_sites.biUnion F` is a union of
pairwise-disjoint, pairwise-`NoCrossLatent` sites with `C ⊆ A` and `G.ancIn A C = A`) derivable in
`EqGeneralTNGenInvDerivable`, every internal-leg connected component `B = B_sites.biUnion F` has
`(C ∩ B, B)` derivable in one step by `r2`! -/
theorem extraction_component_r2
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {E : Type} [DecidableEq E]
    (F : E → Finset V)
    (hFdisj : ∀ e₁ e₂ : E, e₁ ≠ e₂ → Disjoint (F e₁) (F e₂))
    (hFlat : ∀ e₁ e₂ : E, e₁ ≠ e₂ → NoCrossLatent G (F e₁) (F e₂))
    (A_sites : Finset E) (C : Finset V)
    (hCA : C ⊆ A_sites.biUnion F) (hAnc : G.ancIn (A_sites.biUnion F) C = A_sites.biUnion F)
    (hDer : EqGeneralTNGenInvDerivable G 𝒟 C (A_sites.biUnion F))
    {B_sites : Finset E}
    (hB : B_sites ∈ internalComps (siteInc G F) A_sites (Finset.univ \ (A_sites.biUnion F \ C))) :
    EqGeneralTNGenInvDerivable G 𝒟 (C ∩ B_sites.biUnion F) (B_sites.biUnion F) := by
  obtain ⟨hCComp, hBlk⟩ := extraction_component_identities G F hFdisj hFlat A_sites C hCA hAnc hB
  have hr2 := EqGeneralTNGenInvDerivable.r2 (C ∩ B_sites.biUnion F) hCA hAnc hDer
  rwa [hCComp, hBlk] at hr2

/-- Companion `GeneralTNGenInvDerivable` version of `extraction_component_r2`. -/
theorem extraction_component_r2_general
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {E : Type} [DecidableEq E]
    (F : E → Finset V)
    (hFdisj : ∀ e₁ e₂ : E, e₁ ≠ e₂ → Disjoint (F e₁) (F e₂))
    (hFlat : ∀ e₁ e₂ : E, e₁ ≠ e₂ → NoCrossLatent G (F e₁) (F e₂))
    (A_sites : Finset E) (C : Finset V)
    (hCA : C ⊆ A_sites.biUnion F) (hAnc : G.ancIn (A_sites.biUnion F) C = A_sites.biUnion F)
    (hDer : GeneralTNGenInvDerivable G 𝒟 C (A_sites.biUnion F))
    {B_sites : Finset E}
    (hB : B_sites ∈ internalComps (siteInc G F) A_sites (Finset.univ \ (A_sites.biUnion F \ C))) :
    GeneralTNGenInvDerivable G 𝒟 (C ∩ B_sites.biUnion F) (B_sites.biUnion F) := by
  obtain ⟨hCComp, hBlk⟩ := extraction_component_identities G F hFdisj hFlat A_sites C hCA hAnc hB
  have hr2 := GeneralTNGenInvDerivable.r2 (C ∩ B_sites.biUnion F) hCA hAnc hDer
  rwa [hCComp, hBlk] at hr2

end FieldSEMSoundness

/-! ==========================================================================
## Part 4 — Characteristic-Zero Field → `ℚ` Descent (Zariski Residue Field + Trace Transfer)
========================================================================== -/

section CharZeroToRatDescent

open scoped Classical

/-- Sub-network contraction valued in an arbitrary commutative ring `R`. -/
noncomputable def evalSubTNR {R : Type} [CommRing R] {E L : Type} [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, LegAssign Dom (inc e) → R)
    (A : Finset E) (O : Finset L) (x : LegAssign Dom O) : R :=
  ∑ w : LegAssign Dom ((A.biUnion inc) \ O),
    ∏ e : A, T e.val (fun l =>
      if h : l.val ∈ O then x ⟨l.val, h⟩
      else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)

lemma map_evalSubTNR {R F : Type} [CommRing R] [Field F] (φ : R →+* F)
    {E L : Type} [DecidableEq L] {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, LegAssign Dom (inc e) → R)
    (A : Finset E) (O : Finset L) (x : LegAssign Dom O) :
    φ (evalSubTNR inc T A O x) = evalSubTNK (K := F) inc (fun e y => φ (T e y)) A O x := by
  unfold evalSubTNR evalSubTNK
  rw [map_sum]
  apply Finset.sum_congr rfl; intro w _
  rw [map_prod]

/-- Trace-dual descent from any finite number field `F / ℚ` (automatically separable in char 0). -/
private lemma finite_rat_field_componentTwin_to_rat
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (hBnd : ∀ p ∈ Prem, IsBoundaryClosedAny inc p.1 p.2)
    (F : Type) [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (twF : ComponentTensorTwin F inc Prem) :
    Nonempty (ComponentTensorTwin ℚ inc Prem) :=
  traceTransfer_componentTwin hBnd twF

/-- Zariski + trace-dual descent from a ring-level twin pushed forward into a finite-type
`ℚ`-algebra field `F`. -/
private lemma ring_hom_componentTwin_to_rat
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (hBnd : ∀ p ∈ Prem, IsBoundaryClosedAny inc p.1 p.2)
    {R : Type} [CommRing R]
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (TR₁ TR₂ : ∀ e : E, LegAssign Dom (inc e) → R)
    (invR : R)
    (hCompR : ∀ p ∈ Prem, ∀ B ∈ internalComps inc p.1 p.2, ∀ x : LegAssign Dom p.2,
      evalSubTNR inc TR₁ B p.2 x = evalSubTNR inc TR₂ B p.2 x)
    (hUnitR : invR * (evalSubTNR inc TR₁ Finset.univ ∅ emptyLegAssign -
      evalSubTNR inc TR₂ Finset.univ ∅ emptyLegAssign) = 1)
    (F : Type) [Field F] [Algebra ℚ F] [Algebra.FiniteType ℚ F]
    (q : R →+* F) :
    Nonempty (ComponentTensorTwin ℚ inc Prem) := by
  have hFin : FiniteDimensional ℚ F := finite_of_finite_type_of_isJacobsonRing ℚ F
  let twF : ComponentTensorTwin F inc Prem :=
    { Dom := Dom
      fin := inferInstance
      dec := inferInstance
      T₁ := fun e y => q (TR₁ e y)
      T₂ := fun e y => q (TR₂ e y)
      compPremEq := fun p hp B hB => by
        funext x
        rw [← map_evalSubTNR q inc TR₁ B p.2 x, ← map_evalSubTNR q inc TR₂ B p.2 x,
          hCompR p hp B hB x]
      fullNeq := by
        intro heq
        have hpt := congrFun heq emptyLegAssign
        unfold evalFullTNK at hpt
        rw [← map_evalSubTNR q inc TR₁ Finset.univ ∅ emptyLegAssign,
            ← map_evalSubTNR q inc TR₂ Finset.univ ∅ emptyLegAssign] at hpt
        have hq1 : q (invR * (evalSubTNR inc TR₁ Finset.univ ∅ emptyLegAssign -
            evalSubTNR inc TR₂ Finset.univ ∅ emptyLegAssign)) = q 1 := congrArg q hUnitR
        rw [map_mul, map_sub, map_one, hpt, sub_self, mul_zero] at hq1
        exact zero_ne_one hq1 }
  exact @finite_rat_field_componentTwin_to_rat E L _ _ _ _ inc Prem hBnd F _ _ hFin twF

/-- **HEADLINE THEOREM 4 (`charZeroComponentTwin_to_rat`):**
Any boundary-closed `ComponentTensorTwin K inc Prem` over **any** characteristic-zero field `K`
(including `ℝ`, `ℂ`, or arbitrary transcendental extensions!) descends to a rational
`ComponentTensorTwin ℚ inc Prem`.

Proof:
1. Form the finitely generated `ℚ`-subalgebra `R = ℚ[entries(T₁), entries(T₂), Δ⁻¹] ⊆ K`, where
   `Δ = evalFull(T₁) - evalFull(T₂) ≠ 0`.
2. Quotient `R` by a maximal ideal `m` (`Ideal.exists_maximal`): all component premise equalities
   persist in `F = R ⧸ m`, while `Δ` remains a unit (`Δ⁻¹ * Δ = 1`), keeping the full targets
   distinct.
3. By Zariski's Lemma (`finite_of_finite_type_of_isJacobsonRing`), `F / ℚ` is a finite number
   field (hence separable in characteristic zero).
4. Apply `traceTransfer_componentTwin` to descend from `F` to `ℚ`. -/
theorem charZeroComponentTwin_to_rat
    {K : Type} [Field K] [CharZero K]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (hBnd : ∀ p ∈ Prem, IsBoundaryClosedAny inc p.1 p.2)
    (tw : ComponentTensorTwin K inc Prem) :
    Nonempty (ComponentTensorTwin ℚ inc Prem) := by
  set Δ : K := evalFullTNK inc tw.T₁ ∅ emptyLegAssign - evalFullTNK inc tw.T₂ ∅ emptyLegAssign
  have hΔ_ne : Δ ≠ 0 := by
    intro h0
    apply tw.fullNeq
    funext x
    have hx : x = emptyLegAssign := funext (fun l => False.elim (Finset.notMem_empty l.val l.2))
    rw [hx]
    exact sub_eq_zero.mp h0
  let entries₁ : Finset K := Finset.univ.biUnion fun e : E => Finset.univ.image (tw.T₁ e)
  let entries₂ : Finset K := Finset.univ.biUnion fun e : E => Finset.univ.image (tw.T₂ e)
  let S₀ : Finset K := insert Δ⁻¹ (entries₁ ∪ entries₂)
  let R : Subalgebra ℚ K := Algebra.adjoin ℚ (S₀ : Set K)
  have hNontriv : Nontrivial R := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  obtain ⟨m, hm⟩ := @Ideal.exists_maximal R _ hNontriv
  have hFT_R : Algebra.FiniteType ℚ R :=
    (Subalgebra.fg_iff_finiteType R).mp (Subalgebra.fg_adjoin_finset S₀)
  have hFT_Q : Algebra.FiniteType ℚ (R ⧸ m) := @Algebra.FiniteType.quotient ℚ R _ _ _ m hFT_R
  -- Lift `tw.T₁, tw.T₂` into the finitely generated subalgebra `R`
  let TR₁ : ∀ e : E, LegAssign tw.Dom (inc e) → R := fun e y =>
    ⟨tw.T₁ e y, Algebra.subset_adjoin (Finset.mem_coe.mpr
      (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, Finset.mem_image_of_mem _ (Finset.mem_univ y)⟩))))⟩
  let TR₂ : ∀ e : E, LegAssign tw.Dom (inc e) → R := fun e y =>
    ⟨tw.T₂ e y, Algebra.subset_adjoin (Finset.mem_coe.mpr
      (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, Finset.mem_image_of_mem _ (Finset.mem_univ y)⟩))))⟩
  let invR : R := ⟨Δ⁻¹, Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))⟩
  -- Component equalities hold already inside `R` (by injectivity of `R.val.toRingHom : R →+* K`)
  have hCompR : ∀ p ∈ Prem, ∀ B ∈ internalComps inc p.1 p.2, ∀ x : LegAssign tw.Dom p.2,
      evalSubTNR inc TR₁ B p.2 x = evalSubTNR inc TR₂ B p.2 x := by
    intro p hp B hB x
    apply Subtype.ext
    change R.val.toRingHom (evalSubTNR inc TR₁ B p.2 x) =
      R.val.toRingHom (evalSubTNR inc TR₂ B p.2 x)
    rw [map_evalSubTNR R.val.toRingHom inc TR₁ B p.2 x,
        map_evalSubTNR R.val.toRingHom inc TR₂ B p.2 x]
    exact congrFun (tw.compPremEq p hp B hB) x
  -- Target difference is a unit in `R`
  have hUnitR : invR * (evalSubTNR inc TR₁ Finset.univ ∅ emptyLegAssign -
      evalSubTNR inc TR₂ Finset.univ ∅ emptyLegAssign) = 1 := by
    apply Subtype.ext
    change R.val.toRingHom (invR * (evalSubTNR inc TR₁ Finset.univ ∅ emptyLegAssign -
      evalSubTNR inc TR₂ Finset.univ ∅ emptyLegAssign)) = R.val.toRingHom 1
    rw [map_mul, map_sub, map_one, map_evalSubTNR R.val.toRingHom, map_evalSubTNR R.val.toRingHom]
    exact inv_mul_cancel₀ hΔ_ne
  exact @ring_hom_componentTwin_to_rat E L _ _ _ _ inc Prem hBnd R _ tw.Dom tw.fin tw.dec
    TR₁ TR₂ invR hCompR hUnitR (R ⧸ m) (@Ideal.Quotient.field R _ m hm)
    (Ideal.Quotient.algebra ℚ) hFT_Q (Ideal.Quotient.mk m)

/-- Corollary: any boundary-closed real `ComponentTensorTwin ℝ inc Prem` descends to `ℚ`. -/
theorem realComponentTwin_rat
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (hBnd : ∀ p ∈ Prem, IsBoundaryClosedAny inc p.1 p.2)
    (tw : ComponentTensorTwin ℝ inc Prem) :
    Nonempty (ComponentTensorTwin ℚ inc Prem) :=
  charZeroComponentTwin_to_rat hBnd tw

/-- Corollary: any boundary-closed complex `ComponentTensorTwin ℂ inc Prem` descends to `ℚ`. -/
theorem complexComponentTwin_rat
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (hBnd : ∀ p ∈ Prem, IsBoundaryClosedAny inc p.1 p.2)
    (tw : ComponentTensorTwin ℂ inc Prem) :
    Nonempty (ComponentTensorTwin ℚ inc Prem) :=
  charZeroComponentTwin_to_rat hBnd tw

end CharZeroToRatDescent

end TCRationalTransportAndFieldAffRelNoGo
end Causality
