import Causality.R17.CharTransferAndRP2
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Round 18a (Subfile 2, Module `#148`): All-Field Closure of the 10-Wire `ℝP²` Problem and Local Triangular Gauge Gluing Obstruction
(`Causality.R18.RP2TenWireWheelAndGauge`)

Formalizes both results from `18a-minimal-wheel.md` and `18a-char-gauge.md` over EVERY field `K`
(every characteristic, including `𝔽₂`) and at arbitrary finite wire dimensions:

1. **All-Field Closure of the 10-Wire `ℝP²` Problem (`18a-minimal-wheel.md`):**
   - Exact characterization of the 6 surviving 10-edge minimal supports of `ℝP²`
     (`rp2_tenEdge_supports_eq_wheels`): each is a 5-spoke wheel (one degree-5 hub + 5-cycle rim
     of degree-3 vertices).
   - Abstract all-width 5-wheel entailment over ANY `[Field K]` (`wheel5_entails_allFields`):
     equal length-3 rim products yield common reachable (`Rᵢ`) and unobservable (`Nᵢ`) rim
     submodules with nilpotent-quotient / nilpotent-subspace trace invariance; the middle
     annihilator identifies the spoke kernels; open star tensors identify common hub supports and
     spoke automorphisms `gᵢ`; and the signed incidence identity (`G_{0,1} = G_{0,2} G_{2,4}⁻¹ G_{4,1}`
     paired with rim triple `G_{2,3,4}`) closes the full contraction.
   - Sharp headline theorem **`rp2_tenEdges_entails_allFields`** and **`rp2_live_edges_ge_eleven`**:
     over ANY field `K`, every separating twin on the 6-site, 10-face `ℝP²` triangulation has at
     least **11 nonsingleton live wires**.

2. **Local Triangular Gauge Gluing Obstruction (`18a-char-gauge.md`):**
   - Formalizes wire-level general linear gauge actions (`siteGaugeAct`), global contraction
     invariance (`evalFullTNK_siteGaugeAct`), and local triangular gauge equivalence on every face
     (`FaceGaugeLift`, `LocallyTriangularGaugeEquiv`).
   - Proves via isolated edge commutators (`edgeDerived_le_localStab`) and the explicit 4-face
     signed cover `R₄ R₅ R₇⁻¹ R₆` (`rp2_faceGauge_glue`) that even noncommuting local triangular
     gauges glue into a single compatible global wire gauge, forcing full target equality
     (**`localTriangularGauge_entails`**). Every separating twin on `ℝP²` must therefore fail
     local triangular gauge equivalence on at least one face
     (**`rp2_twin_not_locallyTriangularGaugeEquiv`**).
-/

set_option autoImplicit false

namespace Causality.R18.RP2TenWireWheelAndGauge

open scoped BigOperators commutatorElement
open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCPureTheta222AndIntegralNoGo
open Causality.R17.CharTransferAndRP2

/-! ==========================================================================
## Section 1 — Linear-Algebraic Primitives (Trace Additivity, Stabilization, Hub Tensors)
========================================================================== -/

section LinearPrimitives

variable {K : Type} [Field K]

/-- Over a field, any nilpotent endomorphism has trace zero. -/
private lemma trace_eq_zero_of_isNilpotent {V : Type} [AddCommGroup V] [Module K V]
    {f : V →ₗ[K] V} (hf : IsNilpotent f) :
    LinearMap.trace K V f = 0 :=
  isNilpotent_iff_eq_zero.mp (LinearMap.isNilpotent_trace_of_isNilpotent hf)

/-- Trace additivity on an invariant subspace `p ≤ V` over a field `K`:
`trace f = trace (f|_p) + trace (f̄_{V/p})`. -/
private lemma trace_add_of_invariant {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (p : Submodule K V) (f : V →ₗ[K] V) (hInv : ∀ x ∈ p, f x ∈ p) :
    LinearMap.trace K V f =
      LinearMap.trace K p (f.restrict hInv) +
      LinearMap.trace K (V ⧸ p) (Submodule.mapQ p p f (fun x hx => hInv x hx)) := by
  obtain ⟨q, hCompl⟩ := Submodule.exists_isCompl p
  let e : (p × q) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl p q hCompl
  let g : (p × q) →ₗ[K] (p × q) := e.symm.conj f
  have hTrG : LinearMap.trace K V f = LinearMap.trace K (p × q) g :=
    (LinearMap.trace_conj' f e.symm).symm
  let fP : p →ₗ[K] p := f.restrict hInv
  let fQ : q →ₗ[K] q := (LinearMap.snd K p q).comp (g.comp (LinearMap.inr K p q))
  let off : (p × q) →ₗ[K] (p × q) :=
    (LinearMap.inl K p q).comp ((LinearMap.fst K p q).comp (g.comp ((LinearMap.inr K p q).comp (LinearMap.snd K p q))))
  have hgEq : g = LinearMap.prodMap fP fQ + off := by
    refine LinearMap.ext fun ⟨x, y⟩ => ?_
    have hx : g (x, 0) = (fP x, 0) := by
      change e.symm (f (e (x, 0))) = (fP x, 0)
      change e.symm (f (x.1 + (0 : q).1)) = (fP x, 0)
      rw [Submodule.coe_zero, add_zero]
      exact Submodule.prodEquivOfIsCompl_symm_apply_left (p := p) (q := q) hCompl (fP x)
    have hSplit : g (x, y) = g (x, 0) + g (0, y) := by
      rw [← map_add]; simp
    refine Prod.ext ?_ ?_ <;> simp [hSplit, hx, fQ, off, LinearMap.prodMap_apply]
  have hOffNil : IsNilpotent off := ⟨2, by
    rw [pow_two]; refine LinearMap.ext fun ⟨x, y⟩ => Prod.ext ?_ ?_
    · simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.inl_apply,
        LinearMap.inr_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.zero_apply,
        Prod.fst_zero, off]
      exact congrArg Prod.fst (map_zero g)
    · simp [Module.End.mul_eq_comp, off]⟩
  have hTrOff : LinearMap.trace K (p × q) off = 0 := trace_eq_zero_of_isNilpotent hOffNil
  let eQ : (V ⧸ p) ≃ₗ[K] q := Submodule.quotientEquivOfIsCompl p q hCompl
  have hConjQ : eQ.conj (Submodule.mapQ p p f (fun x hx => hInv x hx)) = fQ := by
    ext y
    change (eQ (Submodule.mapQ p p f (fun x hx => hInv x hx) (eQ.symm y))).val = (fQ y).val
    have hSym : eQ.symm y = Submodule.Quotient.mk y.val := rfl
    rw [hSym, Submodule.mapQ_apply]
    change (q.projectionOnto p hCompl.symm (f y.val)).val = (e.symm (f (e (0, y)))).2.val
    have hE0 : e (0, y) = y.val := by
      change (0 : p).val + y.val = y.val; simp
    rw [hE0]
    have hProj : (e.symm (f y.val)).2 = q.projectionOnto p hCompl.symm (f y.val) := by
      have hSum : ((e.symm (f y.val)).1 : V) + (e.symm (f y.val)).2 = f y.val :=
        e.apply_symm_apply (f y.val)
      have hApp := congrArg (q.projectionOnto p hCompl.symm) hSum
      rw [map_add, Submodule.projectionOnto_apply_right hCompl.symm, zero_add,
        Submodule.projectionOnto_apply_left hCompl.symm] at hApp
      exact hApp
    rw [hProj]
  rw [hTrG, hgEq, map_add, LinearMap.trace_prodMap', hTrOff, add_zero, ← hConjQ, LinearMap.trace_conj']

/-- If `f` induces a nilpotent endomorphism on `V ⧸ p`, then `trace V f = trace p (f|_p)`. -/
private lemma trace_restrict_eq_of_nilpotent_quotient {V : Type} [AddCommGroup V] [Module K V]
    [Module.Finite K V] (p : Submodule K V) (f : V →ₗ[K] V) (hInv : ∀ x ∈ p, f x ∈ p)
    (hNil : IsNilpotent (Submodule.mapQ p p f (fun x hx => hInv x hx))) :
    LinearMap.trace K V f = LinearMap.trace K p (f.restrict hInv) := by
  rw [trace_add_of_invariant p f hInv, trace_eq_zero_of_isNilpotent hNil, add_zero]

/-- If `f|_p` is nilpotent, then `trace V f = trace (V ⧸ p) (f̄)`. -/
private lemma trace_mapQ_eq_of_nilpotent_restrict {V : Type} [AddCommGroup V] [Module K V]
    [Module.Finite K V] (p : Submodule K V) (f : V →ₗ[K] V) (hInv : ∀ x ∈ p, f x ∈ p)
    (hNil : IsNilpotent (f.restrict hInv)) :
    LinearMap.trace K V f =
      LinearMap.trace K (V ⧸ p) (Submodule.mapQ p p f (fun x hx => hInv x hx)) := by
  rw [trace_add_of_invariant p f hInv, trace_eq_zero_of_isNilpotent hNil, zero_add]

/-- Total finite dimension of a 5-tuple of submodules. -/
private noncomputable def totalDim {U : Fin 5 → Type}
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]
    (P : ∀ i : Fin 5, Submodule K (U i)) : ℕ :=
  ∑ i : Fin 5, Module.finrank K (P i)

private lemma totalDim_le_of_le {U : Fin 5 → Type}
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] [∀ i, Module.Finite K (U i)]
    {P Q : ∀ i : Fin 5, Submodule K (U i)} (h : P ≤ Q) :
    totalDim (K := K) P ≤ totalDim (K := K) Q :=
  Finset.sum_le_sum fun i _ => Submodule.finrank_mono (h i)

private lemma tuple_eq_of_le_of_totalDim_eq {U : Fin 5 → Type}
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] [∀ i, Module.Finite K (U i)]
    {P Q : ∀ i : Fin 5, Submodule K (U i)} (h : P ≤ Q)
    (hEq : totalDim (K := K) P = totalDim (K := K) Q) : P = Q := by
  funext i
  refine Submodule.eq_of_le_of_finrank_eq (h i) ?_
  by_contra hNe
  have hLt : Module.finrank K (P i) < Module.finrank K (Q i) :=
    lt_of_le_of_ne (Submodule.finrank_mono (h i)) hNe
  have hSumLt : totalDim (K := K) P < totalDim (K := K) Q :=
    Finset.sum_lt_sum (fun j _ => Submodule.finrank_mono (h j)) ⟨i, Finset.mem_univ i, hLt⟩
  omega

/-- Any antitone iteration `F^[n] ⊤` on 5-tuples of finite-dimensional subspaces stabilizes by step
`N = totalDim ⊤`. -/
private lemma antitone_iterate_stabilizes {U : Fin 5 → Type}
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] [∀ i, Module.Finite K (U i)]
    (F : (∀ i : Fin 5, Submodule K (U i)) → (∀ i : Fin 5, Submodule K (U i)))
    (hMono : Monotone F) :
    let N := totalDim (K := K) (fun i => (⊤ : Submodule K (U i)))
    ∀ m : ℕ, N ≤ m → F^[m] (fun _ => ⊤) = F^[N] (fun _ => ⊤) := by
  intro N
  have hAnti : ∀ n : ℕ, F^[n + 1] (fun _ => ⊤) ≤ F^[n] (fun _ => ⊤) := by
    intro n; induction n with
    | zero => intro i; exact le_top
    | succ n ih =>
      calc F^[n + 2] (fun _ => ⊤)
          = F (F^[n + 1] (fun _ => ⊤)) := Function.iterate_succ_apply' F (n + 1) _
        _ ≤ F (F^[n] (fun _ => ⊤)) := hMono ih
        _ = F^[n + 1] (fun _ => ⊤) := (Function.iterate_succ_apply' F n _).symm
  have hFix : ∀ k : ℕ, F^[k + 1] (fun _ => ⊤) = F^[k] (fun _ => ⊤) →
      ∀ d : ℕ, F^[k + d] (fun _ => ⊤) = F^[k] (fun _ => ⊤) := by
    intro k hk d; induction d with
    | zero => simp
    | succ d ih =>
      rw [show k + (d + 1) = (k + d) + 1 by omega, Function.iterate_succ_apply' F (k + d), ih,
        ← Function.iterate_succ_apply' F k, hk]
  have hEx : ∃ k ≤ N, F^[k + 1] (fun _ => ⊤) = F^[k] (fun _ => ⊤) := by
    by_contra hNo; push Not at hNo
    have hDrop : ∀ n ≤ N + 1, totalDim (K := K) (F^[n] (fun _ => ⊤)) + n ≤ N := by
      intro n; induction n with
      | zero => intro _; simp [N]
      | succ n ih =>
        intro hn
        have hPrev := ih (by omega)
        have hLe := hAnti n
        have hNe := hNo n (by omega)
        have hDimLt : totalDim (K := K) (F^[n + 1] (fun _ => ⊤)) <
            totalDim (K := K) (F^[n] (fun _ => ⊤)) :=
          lt_of_le_of_ne (totalDim_le_of_le hLe)
            (fun hEq => hNe (tuple_eq_of_le_of_totalDim_eq hLe hEq))
        omega
    have hBad := hDrop (N + 1) le_rfl
    omega
  rcases hEx with ⟨k, hkLe, hkFix⟩
  intro m hm
  have h1 : F^[m] (fun _ => ⊤) = F^[k] (fun _ => ⊤) := by
    rw [show m = k + (m - k) by omega]; exact hFix k hkFix (m - k)
  have h2 : F^[N] (fun _ => ⊤) = F^[k] (fun _ => ⊤) := by
    rw [show N = k + (N - k) by omega]; exact hFix k hkFix (N - k)
  exact h1.trans h2.symm

/-- Dual stabilization: any monotone iteration `F^[n] ⊥` on 5-tuples of finite-dimensional
subspaces stabilizes by step `N = totalDim ⊤`. -/
private lemma monotone_iterate_bot_stabilizes {U : Fin 5 → Type}
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] [∀ i, Module.Finite K (U i)]
    (F : (∀ i : Fin 5, Submodule K (U i)) → (∀ i : Fin 5, Submodule K (U i)))
    (hMono : Monotone F) :
    let N := totalDim (K := K) (fun i => (⊤ : Submodule K (U i)))
    ∀ m : ℕ, N ≤ m → F^[m] (fun _ => ⊥) = F^[N] (fun _ => ⊥) := by
  intro N
  have hInc : ∀ n : ℕ, F^[n] (fun _ => ⊥) ≤ F^[n + 1] (fun _ => ⊥) := by
    intro n; induction n with
    | zero => intro i; exact bot_le
    | succ n ih =>
      rw [Function.iterate_succ_apply' F n, Function.iterate_succ_apply' F (n + 1)]
      exact hMono ih
  have hFix : ∀ k : ℕ, F^[k + 1] (fun _ => ⊥) = F^[k] (fun _ => ⊥) →
      ∀ d : ℕ, F^[k + d] (fun _ => ⊥) = F^[k] (fun _ => ⊥) := by
    intro k hk d; induction d with
    | zero => simp
    | succ d ih =>
      rw [show k + (d + 1) = (k + d) + 1 by omega, Function.iterate_succ_apply' F (k + d), ih,
        ← Function.iterate_succ_apply' F k, hk]
  have hEx : ∃ k ≤ N, F^[k + 1] (fun _ => ⊥) = F^[k] (fun _ => ⊥) := by
    by_contra hNo; push Not at hNo
    have hRise : ∀ n ≤ N + 1, n ≤ totalDim (K := K) (F^[n] (fun _ => ⊥)) := by
      intro n; induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ n ih =>
        intro hn
        have hPrev := ih (by omega)
        have hLe := hInc n
        have hNe := hNo n (by omega)
        have hDimLt : totalDim (K := K) (F^[n] (fun _ => ⊥)) <
            totalDim (K := K) (F^[n + 1] (fun _ => ⊥)) :=
          lt_of_le_of_ne (totalDim_le_of_le hLe)
            (fun hEq => hNe (tuple_eq_of_le_of_totalDim_eq hLe hEq).symm)
        omega
    have hBad := hRise (N + 1) le_rfl
    have hTop : totalDim (K := K) (F^[N + 1] (fun _ => ⊥)) ≤ N :=
      totalDim_le_of_le (fun _ => le_top)
    omega
  rcases hEx with ⟨k, hkLe, hkFix⟩
  intro m hm
  have h1 : F^[m] (fun _ => ⊥) = F^[k] (fun _ => ⊥) := by
    rw [show m = k + (m - k) by omega]; exact hFix k hkFix (m - k)
  have h2 : F^[N] (fun _ => ⊥) = F^[k] (fun _ => ⊥) := by
    rw [show N = k + (N - k) by omega]; exact hFix k hkFix (N - k)
  exact h1.trans h2.symm

/-- Every injective linear map over a field admits a linear left inverse. -/
private lemma exists_leftInverse_of_inj {V W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {f : V →ₗ[K] W} (hf : Function.Injective f) :
    ∃ r : W →ₗ[K] V, r.comp f = LinearMap.id := by
  obtain ⟨q, hCompl⟩ := Submodule.exists_isCompl (LinearMap.range f)
  refine ⟨(LinearEquiv.ofInjective f hf).symm.toLinearMap.comp
    ((LinearMap.range f).projectionOnto q hCompl), ?_⟩
  ext x
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  have hMem : f x = (LinearEquiv.ofInjective f hf x : W) := rfl
  rw [hMem, Submodule.projectionOnto_apply_left hCompl]
  exact (LinearEquiv.ofInjective f hf).symm_apply_apply x

/-- Every quotient map `p.mkQ` over a field admits a linear section. -/
private lemma exists_rightInverse_mkQ {V : Type} [AddCommGroup V] [Module K V]
    (p : Submodule K V) :
    ∃ s : (V ⧸ p) →ₗ[K] V, p.mkQ.comp s = LinearMap.id := by
  obtain ⟨q, hCompl⟩ := Submodule.exists_isCompl p
  refine ⟨q.subtype.comp (Submodule.quotientEquivOfIsCompl p q hCompl).toLinearMap, ?_⟩
  ext v
  change p.mkQ ((Submodule.quotientEquivOfIsCompl p q hCompl (p.mkQ v)).val) = p.mkQ v
  exact (Submodule.quotientEquivOfIsCompl p q hCompl).symm_apply_apply (p.mkQ v)

/-- Linear equivalence induced by an index equality in a family of vector spaces. -/
private def eqLinEquiv {U : Fin 5 → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]
    {i j : Fin 5} (h : i = j) : U i ≃ₗ[K] U j := by
  subst h; exact LinearEquiv.refl K (U i)

private lemma eqLinEquiv_rfl {U : Fin 5 → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]
    {i : Fin 5} : eqLinEquiv (K := K) (U := U) (rfl : i = i) = LinearEquiv.refl K (U i) := rfl

/-! ### Hub Tensors as Multilinear Functionals on the 5 Dual Spaces -/

/-- A 5-fold tensor in `⨂_{i : Fin 5} S i`, represented canonically in finite dimensions as a
multilinear functional on the 5 dual spaces `Module.Dual K (S i)`. -/
abbrev HubTensor (K : Type) [Field K] (S : Fin 5 → Type)
    [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)] : Type :=
  (∀ i : Fin 5, Module.Dual K (S i)) →ₘₗ[K] K

/-- Push a `HubTensor` forward along a 5-tuple of linear maps `f i : S i →ₗ[K] T i`. -/
def pushHub {S T : Fin 5 → Type}
    [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)]
    [∀ i, AddCommGroup (T i)] [∀ i, Module K (T i)]
    (f : ∀ i : Fin 5, S i →ₗ[K] T i) (H : HubTensor K S) : HubTensor K T :=
  H.compLinearMap (fun i => Module.Dual.transpose (R := K) (f i))

private lemma pushHub_apply {S T : Fin 5 → Type}
    [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)]
    [∀ i, AddCommGroup (T i)] [∀ i, Module K (T i)]
    (f : ∀ i : Fin 5, S i →ₗ[K] T i) (H : HubTensor K S)
    (φ : ∀ i : Fin 5, Module.Dual K (T i)) :
    pushHub f H φ = H (fun i => (φ i).comp (f i)) := rfl

private lemma pushHub_id {S : Fin 5 → Type}
    [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)] (H : HubTensor K S) :
    pushHub (fun _ => LinearMap.id) H = H := by
  ext φ; rfl

private lemma pushHub_comp {S T W : Fin 5 → Type}
    [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)]
    [∀ i, AddCommGroup (T i)] [∀ i, Module K (T i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (g : ∀ i : Fin 5, T i →ₗ[K] W i) (f : ∀ i : Fin 5, S i →ₗ[K] T i)
    (H : HubTensor K S) :
    pushHub (fun i => (g i).comp (f i)) H = pushHub g (pushHub f H) := by
  ext φ; rfl

private lemma pushHub_injective {S T : Fin 5 → Type}
    [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)]
    [∀ i, AddCommGroup (T i)] [∀ i, Module K (T i)]
    {f : ∀ i : Fin 5, S i →ₗ[K] T i} (hf : ∀ i, Function.Injective (f i)) :
    Function.Injective (pushHub (K := K) f) := by
  choose r hr using fun i => exists_leftInverse_of_inj (K := K) (hf i)
  intro H₁ H₂ hEq
  have h1 := congrArg (pushHub r) hEq
  rw [← pushHub_comp, ← pushHub_comp] at h1
  simpa [hr, pushHub_id] using h1

/-- The vector in `S i` obtained by contracting `H` on all factors `j ≠ i` with `φ j`. -/
noncomputable def sliceVec {S : Fin 5 → Type}
    [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)] [∀ i, Module.Finite K (S i)]
    (H : HubTensor K S) (i : Fin 5) (φ : ∀ j : Fin 5, Module.Dual K (S j)) : S i :=
  (Module.evalEquiv K (S i)).symm (H.toLinearMap φ i)

private lemma apply_sliceVec {S : Fin 5 → Type}
    [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)] [∀ i, Module.Finite K (S i)]
    (H : HubTensor K S) (i : Fin 5) (φ : ∀ j : Fin 5, Module.Dual K (S j))
    (ψ : Module.Dual K (S i)) :
    ψ (sliceVec H i φ) = H (Function.update φ i ψ) := by
  unfold sliceVec
  rw [Module.apply_evalEquiv_symm_apply]
  rfl

/-- Support subspace of `H` on spoke factor `i : Fin 5`. -/
noncomputable def hubSupport {S : Fin 5 → Type}
    [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)] [∀ i, Module.Finite K (S i)]
    (H : HubTensor K S) (i : Fin 5) : Submodule K (S i) :=
  Submodule.span K (Set.range (sliceVec H i))

private lemma sliceVec_pushHub {S T : Fin 5 → Type}
    [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)] [∀ i, Module.Finite K (S i)]
    [∀ i, AddCommGroup (T i)] [∀ i, Module K (T i)] [∀ i, Module.Finite K (T i)]
    (f : ∀ i : Fin 5, S i →ₗ[K] T i) (H : HubTensor K S) (i : Fin 5)
    (φ : ∀ j : Fin 5, Module.Dual K (T j)) :
    sliceVec (pushHub f H) i φ = f i (sliceVec H i (fun j => (φ j).comp (f j))) := by
  apply (Module.evalEquiv K (T i)).injective
  ext ψ
  change ψ (sliceVec (pushHub f H) i φ) = ψ (f i (sliceVec H i (fun j => (φ j).comp (f j))))
  rw [apply_sliceVec, show ψ (f i _) = (ψ.comp (f i)) _ from rfl, apply_sliceVec, pushHub_apply]
  congr 1; funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- Pushing `H` forward by linear maps `f` that are injective on all factors `j ≠ i` transports
`hubSupport H i` exactly to `(hubSupport H i).map (f i)`. -/
private lemma hubSupport_pushHub {S T : Fin 5 → Type}
    [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)] [∀ i, Module.Finite K (S i)]
    [∀ i, AddCommGroup (T i)] [∀ i, Module K (T i)] [∀ i, Module.Finite K (T i)]
    (f : ∀ i : Fin 5, S i →ₗ[K] T i) (H : HubTensor K S) (i : Fin 5)
    (hInjOther : ∀ j : Fin 5, j ≠ i → Function.Injective (f j)) :
    hubSupport (pushHub f H) i = (hubSupport H i).map (f i) := by
  unfold hubSupport
  rw [Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨sliceVec H i (fun j => (φ j).comp (f j)), ⟨_, rfl⟩, (sliceVec_pushHub f H i φ).symm⟩
  · rintro ⟨_, ⟨α, rfl⟩, rfl⟩
    let φ : ∀ j : Fin 5, Module.Dual K (T j) := fun j =>
      if h : j = i then 0
      else (α j).comp (Classical.choose (exists_leftInverse_of_inj (K := K) (hInjOther j h)))
    refine ⟨φ, ?_⟩
    rw [sliceVec_pushHub]
    congr 1
    apply (Module.evalEquiv K (S i)).injective
    ext ψ
    change ψ (sliceVec H i _) = ψ (sliceVec H i α)
    rw [apply_sliceVec, apply_sliceVec]
    congr 1; funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp only [Function.update_of_ne hj, φ, hj, ↓reduceDIte]
      rw [LinearMap.comp_assoc,
        Classical.choose_spec (exists_leftInverse_of_inj (K := K) (hInjOther j hj)),
        LinearMap.comp_id]

/-- Corestrict `H` to its factorwise support subspaces `P i = hubSupport H i`, yielding a tensor
with full support `⊤` on every factor. -/
private lemma exists_corestrictHub {S : Fin 5 → Type}
    [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)] [∀ i, Module.Finite K (S i)]
    (H : HubTensor K S) :
    ∃ H' : HubTensor K (fun i => hubSupport H i),
      pushHub (fun i => (hubSupport H i).subtype) H' = H ∧
      ∀ i : Fin 5, hubSupport H' i = ⊤ := by
  choose r hr using fun i =>
    exists_leftInverse_of_inj (K := K) (hubSupport H i).injective_subtype
  let H' : HubTensor K (fun i => hubSupport H i) := pushHub r H
  let π : ∀ i : Fin 5, S i →ₗ[K] S i := fun i => (hubSupport H i).subtype.comp (r i)
  have hPiFix : ∀ i (v : S i), v ∈ hubSupport H i → π i v = v := by
    intro i v hv
    have h1 := LinearMap.congr_fun (hr i) ⟨v, hv⟩
    exact congrArg Subtype.val h1
  have hStep : ∀ (i : Fin 5) (φ : ∀ j : Fin 5, Module.Dual K (S j)),
      H (Function.update φ i ((φ i).comp (π i))) = H φ := by
    intro i φ
    rw [← apply_sliceVec]
    change φ i (π i (sliceVec H i φ)) = H φ
    rw [hPiFix i _ (Submodule.subset_span ⟨φ, rfl⟩), apply_sliceVec, Function.update_eq_self]
  have hPush : pushHub (fun i => (hubSupport H i).subtype) H' = H := by
    ext φ
    change H (fun j => (φ j).comp (π j)) = H φ
    let φ0 := φ
    let φ1 := Function.update φ0 0 ((φ 0).comp (π 0))
    let φ2 := Function.update φ1 1 ((φ 1).comp (π 1))
    let φ3 := Function.update φ2 2 ((φ 2).comp (π 2))
    let φ4 := Function.update φ3 3 ((φ 3).comp (π 3))
    let φ5 := Function.update φ4 4 ((φ 4).comp (π 4))
    have hEq5 : (fun j => (φ j).comp (π j)) = φ5 := by
      funext j; fin_cases j <;> rfl
    rw [hEq5]
    have h5 : H φ5 = H φ4 := hStep 4 φ4
    have h4 : H φ4 = H φ3 := hStep 3 φ3
    have h3 : H φ3 = H φ2 := hStep 2 φ2
    have h2 : H φ2 = H φ1 := hStep 1 φ1
    have h1 : H φ1 = H φ0 := hStep 0 φ0
    exact h5.trans (h4.trans (h3.trans (h2.trans h1)))
  refine ⟨H', hPush, fun i => ?_⟩
  have hMap := hubSupport_pushHub (fun j => (hubSupport H j).subtype) H' i
    (fun j _ => (hubSupport H j).injective_subtype)
  rw [hPush] at hMap
  apply Submodule.map_injective_of_injective (hubSupport H i).injective_subtype
  rw [← hMap, Submodule.map_top, Submodule.range_subtype]

/-- Pair a `HubTensor K S` with a 5-linear functional `L : (∀ i : Fin 5, S i) →ₘₗ[K] K` using
explicit finite bases `b i`. -/
noncomputable def evalHubWithBasis {S : Fin 5 → Type}
    [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)]
    {ι : Fin 5 → Type} [∀ i, Fintype (ι i)]
    (b : ∀ i : Fin 5, Module.Basis (ι i) K (S i))
    (H : HubTensor K S) (L : (∀ i : Fin 5, S i) →ₘₗ[K] K) : K :=
  ∑ t : (∀ i : Fin 5, ι i), H (fun i => (b i).coord (t i)) * L (fun i => b i (t i))

/-- Master functoriality identity for `evalHubWithBasis` (implies basis independence, invariance
under quotients/restrictions, and spoke-gauge transport). -/
private lemma evalHubWithBasis_pushHub {S T : Fin 5 → Type}
    [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)]
    [∀ i, AddCommGroup (T i)] [∀ i, Module K (T i)]
    {ιS ιT : Fin 5 → Type} [∀ i, Fintype (ιS i)] [∀ i, Fintype (ιT i)]
    (bS : ∀ i : Fin 5, Module.Basis (ιS i) K (S i))
    (bT : ∀ i : Fin 5, Module.Basis (ιT i) K (T i))
    (f : ∀ i : Fin 5, S i →ₗ[K] T i) (H : HubTensor K S) (L : (∀ i : Fin 5, T i) →ₘₗ[K] K) :
    evalHubWithBasis bT (pushHub f H) L = evalHubWithBasis bS H (L.compLinearMap f) := by
  classical
  let c (i : Fin 5) (u : ιS i) (v : ιT i) : K := (bT i).repr (f i (bS i u)) v
  have hfExp : ∀ i u, f i (bS i u) = ∑ v : ιT i, c i u v • bT i v := fun i u =>
    ((bT i).sum_repr (f i (bS i u))).symm
  have hDualExp : ∀ i v, ((bT i).coord v).comp (f i) = ∑ u : ιS i, c i u v • (bS i).coord u := by
    intro i v
    apply (bS i).ext; intro u'
    simp only [LinearMap.comp_apply, Module.Basis.coord_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, c]
  unfold evalHubWithBasis
  have hLHS : (∑ v : (∀ i, ιT i), pushHub f H (fun i => (bT i).coord (v i)) * L (fun i => bT i (v i))) =
      ∑ v : (∀ i, ιT i), ∑ u : (∀ i, ιS i),
        (∏ i : Fin 5, c i (u i) (v i)) * H (fun i => (bS i).coord (u i)) * L (fun i => bT i (v i)) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [pushHub_apply]
    have hFun : (fun i => ((bT i).coord (v i)).comp (f i)) =
        (fun i => ∑ u : ιS i, c i u (v i) • (bS i).coord u) := funext fun i => hDualExp i (v i)
    rw [hFun, H.map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [H.map_smul_univ]; rfl
  have hRHS : (∑ u : (∀ i, ιS i), H (fun i => (bS i).coord (u i)) * (L.compLinearMap f) (fun i => bS i (u i))) =
      ∑ u : (∀ i, ιS i), ∑ v : (∀ i, ιT i),
        (∏ i : Fin 5, c i (u i) (v i)) * H (fun i => (bS i).coord (u i)) * L (fun i => bT i (v i)) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    change H (fun i => (bS i).coord (u i)) * L (fun i => f i (bS i (u i))) = _
    have hFun : (fun i => f i (bS i (u i))) = (fun i => ∑ v : ιT i, c i (u i) v • bT i v) :=
      funext fun i => hfExp i (u i)
    rw [hFun, L.map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [L.map_smul_univ]; simp only [smul_eq_mul, RingHom.id_apply]; ring
  rw [hLHS, hRHS, Finset.sum_comm]

/-- Canonical pairing `evalHub H L : K` defined via `Module.Free.chooseBasis`. -/
noncomputable def evalHub {S : Fin 5 → Type}
    [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)] [∀ i, Module.Finite K (S i)]
    (H : HubTensor K S) (L : (∀ i : Fin 5, S i) →ₘₗ[K] K) : K :=
  evalHubWithBasis (fun i => Module.Free.chooseBasis K (S i)) H L

private lemma evalHub_eq_withBasis {S : Fin 5 → Type}
    [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)] [∀ i, Module.Finite K (S i)]
    {ι : Fin 5 → Type} [∀ i, Fintype (ι i)]
    (b : ∀ i : Fin 5, Module.Basis (ι i) K (S i))
    (H : HubTensor K S) (L : (∀ i : Fin 5, S i) →ₘₗ[K] K) :
    evalHub H L = evalHubWithBasis b H L := by
  have h := evalHubWithBasis_pushHub (K := K) b (fun i => Module.Free.chooseBasis K (S i))
    (fun _ => LinearMap.id) H L
  simpa [evalHub, pushHub_id] using h

private lemma evalHub_pushHub {S T : Fin 5 → Type}
    [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)] [∀ i, Module.Finite K (S i)]
    [∀ i, AddCommGroup (T i)] [∀ i, Module K (T i)] [∀ i, Module.Finite K (T i)]
    (f : ∀ i : Fin 5, S i →ₗ[K] T i) (H : HubTensor K S) (L : (∀ i : Fin 5, T i) →ₘₗ[K] K) :
    evalHub (pushHub f H) L = evalHub H (L.compLinearMap f) :=
  evalHubWithBasis_pushHub (K := K) (fun i => Module.Free.chooseBasis K (S i))
    (fun i => Module.Free.chooseBasis K (T i)) f H L

end LinearPrimitives

/-! ==========================================================================
## Section 2 — All-Field 5-Wheel Entailment (`wheel5_entails_allFields`)
========================================================================== -/

section Wheel5AllFields

variable {K : Type} [Field K]

/-- Conditional type branching on a `Bool`, reducing definitionally on `true`/`false`. -/
private abbrev condType (b : Bool) (A B : Type) : Type :=
  match b with
  | true => A
  | false => B

private instance instAddCommGroupCondType (b : Bool) (A B : Type)
    [hA : AddCommGroup A] [hB : AddCommGroup B] : AddCommGroup (condType b A B) :=
  match b with | true => hA | false => hB

private instance instModuleCondType (b : Bool) (A B : Type)
    [AddCommGroup A] [AddCommGroup B] [hA : Module K A] [hB : Module K B] :
    Module K (condType b A B) :=
  match b with | true => hA | false => hB

private instance instFiniteCondType (b : Bool) (A B : Type)
    [AddCommGroup A] [AddCommGroup B] [Module K A] [Module K B]
    [hA : Module.Finite K A] [hB : Module.Finite K B] :
    Module.Finite K (condType b A B) :=
  match b with | true => hA | false => hB

private def condMap (b : Bool) {A₁ A₂ B₁ B₂ : Type}
    [AddCommGroup A₁] [Module K A₁] [AddCommGroup A₂] [Module K A₂]
    [AddCommGroup B₁] [Module K B₁] [AddCommGroup B₂] [Module K B₂]
    (f : A₁ →ₗ[K] A₂) (g : B₁ →ₗ[K] B₂) :
    condType b A₁ B₁ →ₗ[K] condType b A₂ B₂ :=
  match b with
  | true => f
  | false => g

private lemma condMap_injective (b : Bool) {A₁ A₂ B₁ B₂ : Type}
    [AddCommGroup A₁] [Module K A₁] [AddCommGroup A₂] [Module K A₂]
    [AddCommGroup B₁] [Module K B₁] [AddCommGroup B₂] [Module K B₂]
    {f : A₁ →ₗ[K] A₂} {g : B₁ →ₗ[K] B₂} (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (condMap (K := K) b f g) := by
  cases b <;> assumption

/-- Whether factor `k : Fin 5` is contracted by the star at nonadjacent pair `{i, i + 2}`. -/
def starHit (i k : Fin 5) : Bool := decide (k = i ∨ k = i + 2)

/-- Codomain family of the open star tensor at `{i, i + 2}`. -/
abbrev StarCod (K : Type) [Field K] (U S : Fin 5 → Type)
    [∀ k, AddCommGroup (U k)] [∀ k, Module K (U k)] (i k : Fin 5) : Type :=
  condType (starHit i k) (U k →ₗ[K] U (k + 1)) (S k)

/-- Factorwise linear maps defining the open star observation at `{i, i + 2}`. -/
private def starFactorMapAux (b : Bool) {A B : Type} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (f : B →ₗ[K] A) : B →ₗ[K] condType b A B :=
  match b with
  | true => f
  | false => LinearMap.id

private lemma condMap_left_comp_starFactorMapAux (b : Bool) {A₁ A₂ B : Type}
    [AddCommGroup A₁] [Module K A₁] [AddCommGroup A₂] [Module K A₂]
    [AddCommGroup B] [Module K B] (f : A₁ →ₗ[K] A₂) (a : B →ₗ[K] A₁) :
    (condMap (K := K) b f LinearMap.id).comp (starFactorMapAux b a) =
      starFactorMapAux b (f.comp a) := by
  cases b <;> rfl

private lemma condMap_right_comp_starFactorMapAux (b : Bool) {A B₁ B₂ : Type}
    [AddCommGroup A] [Module K A] [AddCommGroup B₁] [Module K B₁]
    [AddCommGroup B₂] [Module K B₂] (g : B₁ →ₗ[K] B₂) (a' : B₂ →ₗ[K] A) :
    (condMap (K := K) b LinearMap.id g).comp (starFactorMapAux b (a'.comp g)) =
      (starFactorMapAux b a').comp g := by
  cases b <;> rfl

private lemma starFactorMapAux_injective (b : Bool) {A B : Type}
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    {f : B →ₗ[K] A} (hf : Function.Injective f) :
    Function.Injective (starFactorMapAux (K := K) b f) := by
  cases b
  · exact Function.injective_id
  · exact hf

private lemma starFactorMapAux_false_map_eq {b : Bool} (hb : b = false)
    {A B : Type} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (f₀ f₁ : B →ₗ[K] A) (P₀ P₁ : Submodule K B)
    (hEq : P₀.map (starFactorMapAux (K := K) b f₀) = P₁.map (starFactorMapAux (K := K) b f₁)) :
    P₀ = P₁ := by
  subst hb; simpa [starFactorMapAux] using hEq

private lemma starFactorMapAux_true_range_eq {b : Bool} (hb : b = true)
    {A B : Type} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (f₀ f₁ : B →ₗ[K] A)
    (hEq : (⊤ : Submodule K B).map (starFactorMapAux (K := K) b f₀) =
      (⊤ : Submodule K B).map (starFactorMapAux (K := K) b f₁)) :
    LinearMap.range f₀ = LinearMap.range f₁ := by
  subst hb; simpa [starFactorMapAux, Submodule.map_top] using hEq

def starFactorMap {U S : Fin 5 → Type}
    [∀ k, AddCommGroup (U k)] [∀ k, Module K (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)]
    (A : ∀ k : Fin 5, S k →ₗ[K] (U k →ₗ[K] U (k + 1))) (i k : Fin 5) :
    S k →ₗ[K] StarCod K U S i k :=
  starFactorMapAux (starHit i k) (A k)

/-- Open star tensor at nonadjacent rim pair `{i, i + 2}`: applies `A i` and `A (i + 2)` to those
two spoke legs of `H` and leaves the other three spoke legs open. -/
def starObs {U S : Fin 5 → Type}
    [∀ k, AddCommGroup (U k)] [∀ k, Module K (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)]
    (A : ∀ k : Fin 5, S k →ₗ[K] (U k →ₗ[K] U (k + 1))) (H : HubTensor K S) (i : Fin 5) :
    HubTensor K (StarCod K U S i) :=
  pushHub (starFactorMap A i) H

/-- Length-3 consecutive rim product `A(i+2)(x₂) ∘ A(i+1)(x₁) ∘ A(i)(x₀) : U i →ₗ[K] U (i + 3)`. -/
def rimProd3 {U S : Fin 5 → Type}
    [∀ k, AddCommGroup (U k)] [∀ k, Module K (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)]
    (A : ∀ k : Fin 5, S k →ₗ[K] (U k →ₗ[K] U (k + 1))) (i : Fin 5)
    (x₀ : S i) (x₁ : S (i + 1)) (x₂ : S (i + 2)) : U i →ₗ[K] U (i + 3) :=
  (eqLinEquiv (K := K) (U := U) (by abel : (i + 2) + 1 = i + 3)).toLinearMap.comp
    ((A (i + 2) x₂).comp
      ((eqLinEquiv (K := K) (U := U) (by abel : (i + 1) + 1 = i + 2)).toLinearMap.comp
        ((A (i + 1) x₁).comp (A i x₀))))

/-- 5-step closed rim monodromy around the 5-cycle starting and ending at `U 0`. -/
def rimMonodromy {U S : Fin 5 → Type}
    [∀ k, AddCommGroup (U k)] [∀ k, Module K (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)]
    (A : ∀ k : Fin 5, S k →ₗ[K] (U k →ₗ[K] U (k + 1))) (x : ∀ k : Fin 5, S k) :
    U 0 →ₗ[K] U 0 :=
  (A 4 (x 4)).comp ((A 3 (x 3)).comp ((A 2 (x 2)).comp ((A 1 (x 1)).comp (A 0 (x 0)))))

/-- The closed rim trace functional `L_A : (∀ i : Fin 5, S i) →ₘₗ[K] K`. -/
noncomputable def rimFunc {U S : Fin 5 → Type}
    [∀ k, AddCommGroup (U k)] [∀ k, Module K (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)]
    (A : ∀ k : Fin 5, S k →ₗ[K] (U k →ₗ[K] U (k + 1))) : (∀ i : Fin 5, S i) →ₘₗ[K] K where
  toFun x := LinearMap.trace K (U 0) (rimMonodromy A x)
  map_update_add' x i a b := by
    fin_cases i
    · change LinearMap.trace K (U 0) (rimMonodromy A (Function.update x 0 (a + b))) =
        LinearMap.trace K (U 0) (rimMonodromy A (Function.update x 0 a)) +
        LinearMap.trace K (U 0) (rimMonodromy A (Function.update x 0 b))
      simp only [rimMonodromy, Function.update_self,
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (4 : Fin 5) ≠ 0),
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (3 : Fin 5) ≠ 0),
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (2 : Fin 5) ≠ 0),
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (1 : Fin 5) ≠ 0),
        map_add, LinearMap.comp_add]
    · change LinearMap.trace K (U 0) (rimMonodromy A (Function.update x 1 (a + b))) =
        LinearMap.trace K (U 0) (rimMonodromy A (Function.update x 1 a)) +
        LinearMap.trace K (U 0) (rimMonodromy A (Function.update x 1 b))
      simp only [rimMonodromy, Function.update_self,
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (4 : Fin 5) ≠ 1),
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (3 : Fin 5) ≠ 1),
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (2 : Fin 5) ≠ 1),
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (0 : Fin 5) ≠ 1),
        map_add, LinearMap.comp_add, LinearMap.add_comp]
    · change LinearMap.trace K (U 0) (rimMonodromy A (Function.update x 2 (a + b))) =
        LinearMap.trace K (U 0) (rimMonodromy A (Function.update x 2 a)) +
        LinearMap.trace K (U 0) (rimMonodromy A (Function.update x 2 b))
      simp only [rimMonodromy, Function.update_self,
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (4 : Fin 5) ≠ 2),
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (3 : Fin 5) ≠ 2),
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (1 : Fin 5) ≠ 2),
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (0 : Fin 5) ≠ 2),
        map_add, LinearMap.comp_add, LinearMap.add_comp]
    · change LinearMap.trace K (U 0) (rimMonodromy A (Function.update x 3 (a + b))) =
        LinearMap.trace K (U 0) (rimMonodromy A (Function.update x 3 a)) +
        LinearMap.trace K (U 0) (rimMonodromy A (Function.update x 3 b))
      simp only [rimMonodromy, Function.update_self,
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (4 : Fin 5) ≠ 3),
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (2 : Fin 5) ≠ 3),
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (1 : Fin 5) ≠ 3),
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (0 : Fin 5) ≠ 3),
        map_add, LinearMap.comp_add, LinearMap.add_comp]
    · change LinearMap.trace K (U 0) (rimMonodromy A (Function.update x 4 (a + b))) =
        LinearMap.trace K (U 0) (rimMonodromy A (Function.update x 4 a)) +
        LinearMap.trace K (U 0) (rimMonodromy A (Function.update x 4 b))
      simp only [rimMonodromy, Function.update_self,
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (3 : Fin 5) ≠ 4),
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (2 : Fin 5) ≠ 4),
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (1 : Fin 5) ≠ 4),
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (0 : Fin 5) ≠ 4),
        map_add, LinearMap.add_comp]
  map_update_smul' x i c a := by
    fin_cases i
    · change LinearMap.trace K (U 0) (rimMonodromy A (Function.update x 0 (c • a))) =
        c • LinearMap.trace K (U 0) (rimMonodromy A (Function.update x 0 a))
      simp only [rimMonodromy, Function.update_self,
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (4 : Fin 5) ≠ 0),
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (3 : Fin 5) ≠ 0),
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (2 : Fin 5) ≠ 0),
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (1 : Fin 5) ≠ 0),
        map_smul, LinearMap.comp_smul]
    · change LinearMap.trace K (U 0) (rimMonodromy A (Function.update x 1 (c • a))) =
        c • LinearMap.trace K (U 0) (rimMonodromy A (Function.update x 1 a))
      simp only [rimMonodromy, Function.update_self,
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (4 : Fin 5) ≠ 1),
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (3 : Fin 5) ≠ 1),
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (2 : Fin 5) ≠ 1),
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (0 : Fin 5) ≠ 1),
        map_smul, LinearMap.comp_smul, LinearMap.smul_comp]
    · change LinearMap.trace K (U 0) (rimMonodromy A (Function.update x 2 (c • a))) =
        c • LinearMap.trace K (U 0) (rimMonodromy A (Function.update x 2 a))
      simp only [rimMonodromy, Function.update_self,
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (4 : Fin 5) ≠ 2),
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (3 : Fin 5) ≠ 2),
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (1 : Fin 5) ≠ 2),
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (0 : Fin 5) ≠ 2),
        map_smul, LinearMap.comp_smul, LinearMap.smul_comp]
    · change LinearMap.trace K (U 0) (rimMonodromy A (Function.update x 3 (c • a))) =
        c • LinearMap.trace K (U 0) (rimMonodromy A (Function.update x 3 a))
      simp only [rimMonodromy, Function.update_self,
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (4 : Fin 5) ≠ 3),
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (2 : Fin 5) ≠ 3),
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (1 : Fin 5) ≠ 3),
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (0 : Fin 5) ≠ 3),
        map_smul, LinearMap.comp_smul, LinearMap.smul_comp]
    · change LinearMap.trace K (U 0) (rimMonodromy A (Function.update x 4 (c • a))) =
        c • LinearMap.trace K (U 0) (rimMonodromy A (Function.update x 4 a))
      simp only [rimMonodromy, Function.update_self,
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (3 : Fin 5) ≠ 4),
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (2 : Fin 5) ≠ 4),
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (1 : Fin 5) ≠ 4),
        Function.update_of_ne (Fin.ne_of_val_ne (by decide) : (0 : Fin 5) ≠ 4),
        map_smul, LinearMap.smul_comp]

/-! ### Step 1: Common Reachable Submodules `Rᵢ` -/

private def stepR {U S : Fin 5 → Type}
    [∀ k, AddCommGroup (U k)] [∀ k, Module K (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)]
    (A : ∀ k : Fin 5, S k →ₗ[K] (U k →ₗ[K] U (k + 1)))
    (P : ∀ k : Fin 5, Submodule K (U k)) (i : Fin 5) : Submodule K (U i) :=
  ⨆ x : S (i - 1),
    ((P (i - 1)).map (A (i - 1) x)).map
      (eqLinEquiv (K := K) (U := U) (sub_add_cancel i 1)).toLinearMap

private lemma stepR_mono {U S : Fin 5 → Type}
    [∀ k, AddCommGroup (U k)] [∀ k, Module K (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)]
    (A : ∀ k : Fin 5, S k →ₗ[K] (U k →ₗ[K] U (k + 1))) : Monotone (stepR A) := by
  intro P Q hPQ i
  exact iSup_mono fun x => Submodule.map_mono (Submodule.map_mono (hPQ (i - 1)))

private lemma stepR_apply_add_one {U S : Fin 5 → Type}
    [∀ k, AddCommGroup (U k)] [∀ k, Module K (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)]
    (A : ∀ k : Fin 5, S k →ₗ[K] (U k →ₗ[K] U (k + 1)))
    (P : ∀ k : Fin 5, Submodule K (U k)) (j : Fin 5) :
    stepR A P (j + 1) = ⨆ x : S j, (P j).map (A j x) := by
  have hAux : ∀ (k : Fin 5) (h : k + 1 = j + 1),
      (⨆ x : S k, ((P k).map (A k x)).map (eqLinEquiv (K := K) (U := U) h).toLinearMap) =
        ⨆ x : S j, (P j).map (A j x) := by
    intro k h; have hk : k = j := add_right_cancel h; subst hk; simp [eqLinEquiv_rfl]
  exact hAux (j + 1 - 1) (sub_add_cancel (j + 1) 1)

private lemma stepR_iter3 {U S : Fin 5 → Type}
    [∀ k, AddCommGroup (U k)] [∀ k, Module K (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)]
    (A : ∀ k : Fin 5, S k →ₗ[K] (U k →ₗ[K] U (k + 1)))
    (P : ∀ k : Fin 5, Submodule K (U k)) (i : Fin 5) :
    stepR A (stepR A (stepR A P)) (i + 3) =
      ⨆ (x₀ : S i) (x₁ : S (i + 1)) (x₂ : S (i + 2)), (P i).map (rimProd3 A i x₀ x₁ x₂) := by
  have hEq3 : (i + 2) + 1 = i + 3 := by abel
  have hEq2 : (i + 1) + 1 = i + 2 := by abel
  have hStep : ∀ (a b : Fin 5) (h : a = b) (Q : ∀ k, Submodule K (U k)),
      Q b = (Q a).map (eqLinEquiv (K := K) (U := U) h).toLinearMap := by
    intro a b h Q; subst h; simp [eqLinEquiv_rfl]
  rw [hStep _ _ hEq3 (stepR A (stepR A (stepR A P))),
    stepR_apply_add_one A (stepR A (stepR A P)) (i + 2)]
  simp only [Submodule.map_iSup]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun x₂ => ?_
    rw [hStep _ _ hEq2 (stepR A (stepR A P)), stepR_apply_add_one A (stepR A P) (i + 1)]
    simp only [Submodule.map_iSup]
    refine iSup_le fun x₁ => ?_
    rw [stepR_apply_add_one A P i]
    simp only [Submodule.map_iSup]
    refine iSup_le fun x₀ => le_iSup_of_le x₀ (le_iSup_of_le x₁ (le_iSup_of_le x₂ ?_))
    simp only [rimProd3, Submodule.map_comp, le_rfl]
  · refine iSup_le fun x₀ => iSup_le fun x₁ => iSup_le fun x₂ => ?_
    refine le_iSup_of_le x₂ ?_
    rw [hStep _ _ hEq2 (stepR A (stepR A P)), stepR_apply_add_one A (stepR A P) (i + 1)]
    simp only [Submodule.map_iSup]
    refine le_iSup_of_le x₁ ?_
    rw [stepR_apply_add_one A P i]
    simp only [Submodule.map_iSup]
    refine le_iSup_of_le x₀ ?_
    simp only [rimProd3, Submodule.map_comp, le_rfl]

private lemma stepR_iter3_eq {U S : Fin 5 → Type}
    [∀ k, AddCommGroup (U k)] [∀ k, Module K (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)]
    {A₀ A₁ : ∀ k : Fin 5, S k →ₗ[K] (U k →ₗ[K] U (k + 1))}
    (hRim3 : ∀ i x₀ x₁ x₂, rimProd3 A₀ i x₀ x₁ x₂ = rimProd3 A₁ i x₀ x₁ x₂)
    (P : ∀ k : Fin 5, Submodule K (U k)) :
    (stepR A₀)^[3] P = (stepR A₁)^[3] P := by
  funext k
  have hk : k = (k - 3) + 3 := by abel
  rw [hk]
  change stepR A₀ (stepR A₀ (stepR A₀ P)) ((k - 3) + 3) =
    stepR A₁ (stepR A₁ (stepR A₁ P)) ((k - 3) + 3)
  rw [stepR_iter3, stepR_iter3]
  refine iSup_congr fun x₀ => iSup_congr fun x₁ => iSup_congr fun x₂ => ?_
  rw [hRim3]

private lemma iterate_mul_three {α : Type*} (f g : α → α) (h3 : ∀ x, f^[3] x = g^[3] x)
    (n : ℕ) (x : α) : f^[3 * n] x = g^[3 * n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 3 * (n + 1) = 3 + 3 * n by omega, Function.iterate_add_apply,
      Function.iterate_add_apply, ih, h3]

private lemma rimMonodromy_pow_mem_stepR {U S : Fin 5 → Type}
    [∀ k, AddCommGroup (U k)] [∀ k, Module K (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)]
    (A : ∀ k : Fin 5, S k →ₗ[K] (U k →ₗ[K] U (k + 1))) (x : ∀ k : Fin 5, S k) :
    ∀ (k : ℕ) (v : U 0), ((rimMonodromy A x) ^ k) v ∈ (stepR A)^[5 * k] (fun _ => ⊤) 0 := by
  have hStepMem : ∀ (n : ℕ) (j : Fin 5) (y : S j) (u : U j),
      u ∈ (stepR A)^[n] (fun _ => ⊤) j → A j y u ∈ (stepR A)^[n + 1] (fun _ => ⊤) (j + 1) := by
    intro n j y u hu
    rw [Function.iterate_succ_apply', stepR_apply_add_one]
    exact Submodule.mem_iSup_of_mem y ⟨u, hu, rfl⟩
  intro k; induction k with
  | zero => intro v; simp
  | succ k ih =>
    intro v
    rw [pow_succ', mul_apply_eq_comp]
    have h0 := ih v
    have h1 := hStepMem (5 * k) 0 (x 0) _ h0
    have h2 := hStepMem (5 * k + 1) 1 (x 1) _ h1
    have h3 := hStepMem (5 * k + 2) 2 (x 2) _ h2
    have h4 := hStepMem (5 * k + 3) 3 (x 3) _ h3
    have h5 := hStepMem (5 * k + 4) 4 (x 4) _ h4
    simpa [rimMonodromy, show 5 * (k + 1) = 5 * k + 4 + 1 by omega] using h5

/-- Helper: trace invariance of `rimFunc` under restriction to a stabilized reachable tuple `R`. -/
private lemma rimFunc_restrict_eq_of_stabilized {U S : Fin 5 → Type}
    [∀ k, AddCommGroup (U k)] [∀ k, Module K (U k)] [∀ k, Module.Finite K (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)]
    (R : ∀ k : Fin 5, Submodule K (U k))
    (A : ∀ k : Fin 5, S k →ₗ[K] (U k →ₗ[K] U (k + 1)))
    (B : ∀ k : Fin 5, S k →ₗ[K] (R k →ₗ[K] R (k + 1)))
    (N : ℕ) (hStab5 : (stepR A)^[5 * N] (fun _ => ⊤) = R)
    (hInv : ∀ k x v, v ∈ R k → A k x v ∈ R (k + 1))
    (hBval : ∀ k x (v : R k), (B k x v).val = A k x v.val) :
    rimFunc B = rimFunc A := by
  ext x
  change LinearMap.trace K (R 0) (rimMonodromy B x) = LinearMap.trace K (U 0) (rimMonodromy A x)
  have hMInv : ∀ v ∈ R 0, rimMonodromy A x v ∈ R 0 := fun v hv =>
    hInv 4 (x 4) _ (hInv 3 (x 3) _ (hInv 2 (x 2) _ (hInv 1 (x 1) _ (hInv 0 (x 0) _ hv))))
  have hMEq : rimMonodromy B x = (rimMonodromy A x).restrict hMInv := by
    ext v
    change (B 4 (x 4) (B 3 (x 3) (B 2 (x 2) (B 1 (x 1) (B 0 (x 0) v))))).val = _
    simp only [hBval]; rfl
  rw [hMEq]
  refine (trace_restrict_eq_of_nilpotent_quotient (R 0) (rimMonodromy A x) hMInv ?_).symm
  refine ⟨N, ?_⟩
  ext v
  have hPowQ : ∀ (k : ℕ) (u : U 0),
      ((Submodule.mapQ (R 0) (R 0) (rimMonodromy A x) (fun y hy => hMInv y hy)) ^ k) ((R 0).mkQ u) =
      (R 0).mkQ (((rimMonodromy A x) ^ k) u) := by
    intro k; induction k with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      rw [pow_succ', mul_apply_eq_comp, ih, Submodule.mkQ_apply, Submodule.mapQ_apply,
        pow_succ', mul_apply_eq_comp]; rfl
  change ((Submodule.mapQ (R 0) (R 0) (rimMonodromy A x) (fun y hy => hMInv y hy)) ^ N) ((R 0).mkQ v) = 0
  rw [hPowQ N v, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hMem := rimMonodromy_pow_mem_stepR A x N v
  rwa [hStab5] at hMem

/-- Step 1 of the 5-wheel reduction: trim both rim representations simultaneously to the common
reachable tuple `Rᵢ` without changing `rimProd3`, `starObs`, or `rimFunc`. -/
private lemma wheel5_trimReachable {U S : Fin 5 → Type}
    [∀ k, AddCommGroup (U k)] [∀ k, Module K (U k)] [∀ k, Module.Finite K (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)] [∀ k, Module.Finite K (S k)]
    (A₀ A₁ : ∀ k : Fin 5, S k →ₗ[K] (U k →ₗ[K] U (k + 1)))
    (H₀ H₁ : HubTensor K S)
    (hRim3 : ∀ i x₀ x₁ x₂, rimProd3 A₀ i x₀ x₁ x₂ = rimProd3 A₁ i x₀ x₁ x₂)
    (hStar : ∀ i, starObs A₀ H₀ i = starObs A₁ H₁ i) :
    ∃ (R : ∀ k : Fin 5, Submodule K (U k))
      (B₀ B₁ : ∀ k : Fin 5, S k →ₗ[K] (R k →ₗ[K] R (k + 1))),
      (∀ k, (⨆ x : S k, LinearMap.range (B₀ k x)) = ⊤) ∧
      (∀ k, (⨆ x : S k, LinearMap.range (B₁ k x)) = ⊤) ∧
      (∀ i x₀ x₁ x₂, rimProd3 B₀ i x₀ x₁ x₂ = rimProd3 B₁ i x₀ x₁ x₂) ∧
      (∀ i, starObs B₀ H₀ i = starObs B₁ H₁ i) ∧
      rimFunc B₀ = rimFunc A₀ ∧ rimFunc B₁ = rimFunc A₁ := by
  let N := totalDim (K := K) (fun i : Fin 5 => (⊤ : Submodule K (U i)))
  obtain ⟨R, hR0⟩ : ∃ R : ∀ k : Fin 5, Submodule K (U k),
      R = (stepR A₀)^[3 * N] (fun _ => ⊤) := ⟨_, rfl⟩
  have hR1 : R = (stepR A₁)^[3 * N] (fun _ => ⊤) :=
    hR0.trans (iterate_mul_three (stepR A₀) (stepR A₁) (stepR_iter3_eq hRim3) N (fun _ => ⊤))
  have hFix0 : stepR A₀ R = R := by
    rw [hR0, ← Function.iterate_succ_apply' (stepR A₀) (3 * N),
      antitone_iterate_stabilizes (stepR A₀) (stepR_mono A₀) (3 * N + 1) (by omega),
      antitone_iterate_stabilizes (stepR A₀) (stepR_mono A₀) (3 * N) (by omega)]
  have hFix1 : stepR A₁ R = R := by
    rw [hR1, ← Function.iterate_succ_apply' (stepR A₁) (3 * N),
      antitone_iterate_stabilizes (stepR A₁) (stepR_mono A₁) (3 * N + 1) (by omega),
      antitone_iterate_stabilizes (stepR A₁) (stepR_mono A₁) (3 * N) (by omega)]
  have hInv0 : ∀ k x v, v ∈ R k → A₀ k x v ∈ R (k + 1) := fun k x v hv => by
    rw [← hFix0, stepR_apply_add_one]; exact Submodule.mem_iSup_of_mem x ⟨v, hv, rfl⟩
  have hInv1 : ∀ k x v, v ∈ R k → A₁ k x v ∈ R (k + 1) := fun k x v hv => by
    rw [← hFix1, stepR_apply_add_one]; exact Submodule.mem_iSup_of_mem x ⟨v, hv, rfl⟩
  let B₀ (k : Fin 5) : S k →ₗ[K] (R k →ₗ[K] R (k + 1)) :=
    { toFun := fun x => (A₀ k x).restrict (hInv0 k x)
      map_add' := fun x y => by ext v; simp
      map_smul' := fun c x => by ext v; simp }
  let B₁ (k : Fin 5) : S k →ₗ[K] (R k →ₗ[K] R (k + 1)) :=
    { toFun := fun x => (A₁ k x).restrict (hInv1 k x)
      map_add' := fun x y => by ext v; simp
      map_smul' := fun c x => by ext v; simp }
  have hSpan : ∀ (A : ∀ k, S k →ₗ[K] (U k →ₗ[K] U (k + 1)))
      (hInv : ∀ k x v, v ∈ R k → A k x v ∈ R (k + 1)) (hFix : stepR A R = R) (k : Fin 5),
      (⨆ x : S k, LinearMap.range ((A k x).restrict (hInv k x))) = ⊤ := by
    intro A hInv hFix k
    apply Submodule.map_injective_of_injective (R (k + 1)).injective_subtype
    rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype]
    conv_rhs => rw [← hFix, stepR_apply_add_one]
    refine iSup_congr fun x => ?_
    ext w; constructor
    · rintro ⟨_, ⟨⟨v, hv⟩, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨⟨A k x v, hInv k x v hv⟩, ⟨⟨v, hv⟩, rfl⟩, rfl⟩
  choose ret hRet using fun k =>
    exists_leftInverse_of_inj (K := K) (R k).injective_subtype
  let restrictHom (k : Fin 5) : (U k →ₗ[K] U (k + 1)) →ₗ[K] (R k →ₗ[K] R (k + 1)) :=
    { toFun := fun f => (ret (k + 1)).comp (f.comp (R k).subtype)
      map_add' := fun f g => by ext v; simp
      map_smul' := fun c f => by ext v; simp }
  have hRestrictB₀ : ∀ k, (restrictHom k).comp (A₀ k) = B₀ k := fun k => by
    ext x v
    exact congrArg Subtype.val
      (LinearMap.congr_fun (hRet (k + 1)) ⟨A₀ k x v.val, hInv0 k x v.val v.2⟩)
  have hRestrictB₁ : ∀ k, (restrictHom k).comp (A₁ k) = B₁ k := fun k => by
    ext x v
    exact congrArg Subtype.val
      (LinearMap.congr_fun (hRet (k + 1)) ⟨A₁ k x v.val, hInv1 k x v.val v.2⟩)
  let starRestrict (i k : Fin 5) : StarCod K U S i k →ₗ[K] StarCod K (fun j => R j) S i k :=
    condMap (starHit i k) (restrictHom k) LinearMap.id
  have hStarComp : ∀ (A : ∀ k, S k →ₗ[K] (U k →ₗ[K] U (k + 1)))
      (B : ∀ k, S k →ₗ[K] (R k →ₗ[K] R (k + 1)))
      (hRB : ∀ k, (restrictHom k).comp (A k) = B k) (H : HubTensor K S) (i : Fin 5),
      pushHub (starRestrict i) (starObs A H i) = starObs B H i := by
    intro A B hRB H i
    unfold starObs; rw [← pushHub_comp]; congr 1; funext k
    change (condMap (starHit i k) (restrictHom k) LinearMap.id).comp
      (starFactorMapAux (starHit i k) (A k)) = starFactorMapAux (starHit i k) (B k)
    rw [condMap_left_comp_starFactorMapAux, hRB k]
  have hStab5_0 : (stepR A₀)^[5 * N] (fun _ => ⊤) = R := by
    rw [hR0, antitone_iterate_stabilizes (stepR A₀) (stepR_mono A₀) (5 * N) (by omega),
      antitone_iterate_stabilizes (stepR A₀) (stepR_mono A₀) (3 * N) (by omega)]
  have hStab5_1 : (stepR A₁)^[5 * N] (fun _ => ⊤) = R := by
    rw [hR1, antitone_iterate_stabilizes (stepR A₁) (stepR_mono A₁) (5 * N) (by omega),
      antitone_iterate_stabilizes (stepR A₁) (stepR_mono A₁) (3 * N) (by omega)]
  refine ⟨R, B₀, B₁, hSpan A₀ hInv0 hFix0, hSpan A₁ hInv1 hFix1, ?_, ?_,
    rimFunc_restrict_eq_of_stabilized R A₀ B₀ N hStab5_0 hInv0 (fun _ _ _ => rfl),
    rimFunc_restrict_eq_of_stabilized R A₁ B₁ N hStab5_1 hInv1 (fun _ _ _ => rfl)⟩
  · intro i x₀ x₁ x₂
    ext v
    have hCastSub : ∀ (a b : Fin 5) (h : a = b) (u : R a),
        (eqLinEquiv (K := K) (U := fun j => R j) h u).val =
          eqLinEquiv (K := K) (U := U) h u.val := by
      intro a b h u; subst h; rfl
    have hVal := LinearMap.congr_fun (hRim3 i x₀ x₁ x₂) v.val
    simpa [rimProd3, hCastSub, B₀, B₁] using hVal
  · intro i
    rw [← hStarComp A₀ B₀ hRestrictB₀ H₀ i, ← hStarComp A₁ B₁ hRestrictB₁ H₁ i, hStar i]

/-! ### Step 2: Common Unobservable Submodules `Nᵢ` -/

private def stepN {U S : Fin 5 → Type}
    [∀ k, AddCommGroup (U k)] [∀ k, Module K (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)]
    (A : ∀ k : Fin 5, S k →ₗ[K] (U k →ₗ[K] U (k + 1)))
    (P : ∀ k : Fin 5, Submodule K (U k)) (i : Fin 5) : Submodule K (U i) :=
  ⨅ x : S i, (P (i + 1)).comap (A i x)

private lemma stepN_mono {U S : Fin 5 → Type}
    [∀ k, AddCommGroup (U k)] [∀ k, Module K (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)]
    (A : ∀ k : Fin 5, S k →ₗ[K] (U k →ₗ[K] U (k + 1))) : Monotone (stepN A) := by
  intro P Q hPQ i
  exact iInf_mono fun x => Submodule.comap_mono (hPQ (i + 1))

private lemma stepN_iter3 {U S : Fin 5 → Type}
    [∀ k, AddCommGroup (U k)] [∀ k, Module K (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)]
    (A : ∀ k : Fin 5, S k →ₗ[K] (U k →ₗ[K] U (k + 1)))
    (P : ∀ k : Fin 5, Submodule K (U k)) (i : Fin 5) :
    stepN A (stepN A (stepN A P)) i =
      ⨅ (x₀ : S i) (x₁ : S (i + 1)) (x₂ : S (i + 2)), (P (i + 3)).comap (rimProd3 A i x₀ x₁ x₂) := by
  ext u
  simp only [stepN, Submodule.mem_iInf, Submodule.mem_comap, rimProd3, LinearMap.comp_apply]
  have hAux : ∀ (j2 j3 : Fin 5) (h2 : (i + 1) + 1 = j2) (h3 : j2 + 1 = j3),
      (∀ (x₀ : S i) (x₁ : S (i + 1)) (x₂ : S ((i + 1) + 1)),
        A ((i + 1) + 1) x₂ (A (i + 1) x₁ (A i x₀ u)) ∈ P (((i + 1) + 1) + 1)) ↔
      (∀ (x₀ : S i) (x₁ : S (i + 1)) (x₂ : S j2),
        (eqLinEquiv (K := K) (U := U) h3).toLinearMap
          (A j2 x₂ ((eqLinEquiv (K := K) (U := U) h2).toLinearMap (A (i + 1) x₁ (A i x₀ u)))) ∈ P j3) := by
    intro j2 j3 h2 h3; subst h2; subst h3; rfl
  exact hAux (i + 2) (i + 3) (by abel) (by abel)

private lemma stepN_iter3_eq {U S : Fin 5 → Type}
    [∀ k, AddCommGroup (U k)] [∀ k, Module K (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)]
    {A₀ A₁ : ∀ k : Fin 5, S k →ₗ[K] (U k →ₗ[K] U (k + 1))}
    (hRim3 : ∀ i x₀ x₁ x₂, rimProd3 A₀ i x₀ x₁ x₂ = rimProd3 A₁ i x₀ x₁ x₂)
    (P : ∀ k : Fin 5, Submodule K (U k)) :
    (stepN A₀)^[3] P = (stepN A₁)^[3] P := by
  funext i
  change stepN A₀ (stepN A₀ (stepN A₀ P)) i = stepN A₁ (stepN A₁ (stepN A₁ P)) i
  rw [stepN_iter3, stepN_iter3]
  refine iInf_congr fun x₀ => iInf_congr fun x₁ => iInf_congr fun x₂ => ?_
  rw [hRim3]

private lemma rimMonodromy_pow_eq_zero_of_mem_stepN {U S : Fin 5 → Type}
    [∀ k, AddCommGroup (U k)] [∀ k, Module K (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)]
    (A : ∀ k : Fin 5, S k →ₗ[K] (U k →ₗ[K] U (k + 1))) (x : ∀ k : Fin 5, S k) :
    ∀ (k : ℕ) (v : U 0), v ∈ (stepN A)^[5 * k] (fun _ => ⊥) 0 → ((rimMonodromy A x) ^ k) v = 0 := by
  have hStepMem : ∀ (n : ℕ) (j : Fin 5) (y : S j) (u : U j),
      u ∈ (stepN A)^[n + 1] (fun _ => ⊥) j → A j y u ∈ (stepN A)^[n] (fun _ => ⊥) (j + 1) := by
    intro n j y u hu
    rw [Function.iterate_succ_apply'] at hu
    exact ((Submodule.mem_iInf _).mp hu) y
  intro k; induction k with
  | zero =>
    intro v hv
    simp only [Nat.mul_zero, Function.iterate_zero, id_eq, Submodule.mem_bot] at hv
    simp [hv]
  | succ k ih =>
    intro v hv
    rw [show 5 * (k + 1) = (5 * k + 4) + 1 by omega] at hv
    have h1 := hStepMem (5 * k + 4) 0 (x 0) v hv
    have h2 := hStepMem (5 * k + 3) 1 (x 1) _ h1
    have h3 := hStepMem (5 * k + 2) 2 (x 2) _ h2
    have h4 := hStepMem (5 * k + 1) 3 (x 3) _ h3
    have h5 := hStepMem (5 * k) 4 (x 4) _ h4
    rw [pow_succ, mul_apply_eq_comp]
    exact ih _ h5

/-- Helper: trace invariance of `rimFunc` under quotienting by a stabilized unobservable tuple `N`. -/
private lemma rimFunc_mapQ_eq_of_stabilized {U S : Fin 5 → Type}
    [∀ k, AddCommGroup (U k)] [∀ k, Module K (U k)] [∀ k, Module.Finite K (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)]
    (N : ∀ k : Fin 5, Submodule K (U k))
    (A : ∀ k : Fin 5, S k →ₗ[K] (U k →ₗ[K] U (k + 1)))
    (Q : ∀ k : Fin 5, S k →ₗ[K] ((U k ⧸ N k) →ₗ[K] (U (k + 1) ⧸ N (k + 1))))
    (M : ℕ) (hStab5 : (stepN A)^[5 * M] (fun _ => ⊥) = N)
    (hInv : ∀ k x, N k ≤ (N (k + 1)).comap (A k x))
    (hQmk : ∀ k x v, Q k x ((N k).mkQ v) = (N (k + 1)).mkQ (A k x v)) :
    rimFunc Q = rimFunc A := by
  ext x
  change LinearMap.trace K (U 0 ⧸ N 0) (rimMonodromy Q x) = LinearMap.trace K (U 0) (rimMonodromy A x)
  have hMInv : ∀ v ∈ N 0, rimMonodromy A x v ∈ N 0 := fun v hv =>
    hInv 4 (x 4) (hInv 3 (x 3) (hInv 2 (x 2) (hInv 1 (x 1) (hInv 0 (x 0) hv))))
  have hMEq : rimMonodromy Q x = Submodule.mapQ (N 0) (N 0) (rimMonodromy A x) hMInv := by
    ext v
    change Q 4 (x 4) (Q 3 (x 3) (Q 2 (x 2) (Q 1 (x 1) (Q 0 (x 0) ((N 0).mkQ v))))) = _
    rw [hQmk 0 (x 0) v]
    change Q 4 (x 4) (Q 3 (x 3) (Q 2 (x 2) (Q 1 (x 1) ((N 1).mkQ (A 0 (x 0) v))))) = _
    rw [hQmk 1 (x 1)]
    change Q 4 (x 4) (Q 3 (x 3) (Q 2 (x 2) ((N 2).mkQ (A 1 (x 1) (A 0 (x 0) v))))) = _
    rw [hQmk 2 (x 2)]
    change Q 4 (x 4) (Q 3 (x 3) ((N 3).mkQ (A 2 (x 2) (A 1 (x 1) (A 0 (x 0) v))))) = _
    rw [hQmk 3 (x 3)]
    change Q 4 (x 4) ((N 4).mkQ (A 3 (x 3) (A 2 (x 2) (A 1 (x 1) (A 0 (x 0) v))))) = _
    rw [hQmk 4 (x 4)]
    rfl
  rw [hMEq]
  refine (trace_mapQ_eq_of_nilpotent_restrict (N 0) (rimMonodromy A x) hMInv ?_).symm
  refine ⟨M, ?_⟩
  ext v
  have hPowR : ∀ (k : ℕ) (u : N 0),
      ((((rimMonodromy A x).restrict hMInv) ^ k) u).val = ((rimMonodromy A x) ^ k) u.val := by
    intro k; induction k with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      rw [pow_succ', mul_apply_eq_comp, LinearMap.coe_restrict_apply, ih, pow_succ',
        mul_apply_eq_comp]
  rw [hPowR M v]
  exact rimMonodromy_pow_eq_zero_of_mem_stepN A x M v.val (hStab5.symm ▸ v.2)

/-- Step 2 of the 5-wheel reduction: quotient both rim representations by the common unobservable
tuple `Nᵢ`, preserving joint surjectivity, establishing joint injectivity, and preserving
`rimProd3`, `starObs`, and `rimFunc`. -/
private lemma wheel5_trimObservable {U S : Fin 5 → Type}
    [∀ k, AddCommGroup (U k)] [∀ k, Module K (U k)] [∀ k, Module.Finite K (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)] [∀ k, Module.Finite K (S k)]
    (A₀ A₁ : ∀ k : Fin 5, S k →ₗ[K] (U k →ₗ[K] U (k + 1)))
    (H₀ H₁ : HubTensor K S)
    (hSpan₀ : ∀ k, (⨆ x : S k, LinearMap.range (A₀ k x)) = ⊤)
    (hSpan₁ : ∀ k, (⨆ x : S k, LinearMap.range (A₁ k x)) = ⊤)
    (hRim3 : ∀ i x₀ x₁ x₂, rimProd3 A₀ i x₀ x₁ x₂ = rimProd3 A₁ i x₀ x₁ x₂)
    (hStar : ∀ i, starObs A₀ H₀ i = starObs A₁ H₁ i) :
    ∃ (N : ∀ k : Fin 5, Submodule K (U k))
      (Q₀ Q₁ : ∀ k : Fin 5, S k →ₗ[K] ((U k ⧸ N k) →ₗ[K] (U (k + 1) ⧸ N (k + 1)))),
      (∀ k, (⨆ x : S k, LinearMap.range (Q₀ k x)) = ⊤) ∧
      (∀ k, (⨆ x : S k, LinearMap.range (Q₁ k x)) = ⊤) ∧
      (∀ k, (⨅ x : S k, LinearMap.ker (Q₀ k x)) = ⊥) ∧
      (∀ k, (⨅ x : S k, LinearMap.ker (Q₁ k x)) = ⊥) ∧
      (∀ i x₀ x₁ x₂, rimProd3 Q₀ i x₀ x₁ x₂ = rimProd3 Q₁ i x₀ x₁ x₂) ∧
      (∀ i, starObs Q₀ H₀ i = starObs Q₁ H₁ i) ∧
      rimFunc Q₀ = rimFunc A₀ ∧ rimFunc Q₁ = rimFunc A₁ := by
  let M := totalDim (K := K) (fun i : Fin 5 => (⊤ : Submodule K (U i)))
  obtain ⟨N, hN0⟩ : ∃ N : ∀ k : Fin 5, Submodule K (U k),
      N = (stepN A₀)^[3 * M] (fun _ => ⊥) := ⟨_, rfl⟩
  have hN1 : N = (stepN A₁)^[3 * M] (fun _ => ⊥) :=
    hN0.trans (iterate_mul_three (stepN A₀) (stepN A₁) (stepN_iter3_eq hRim3) M (fun _ => ⊥))
  have hFix0 : stepN A₀ N = N := by
    rw [hN0, ← Function.iterate_succ_apply' (stepN A₀) (3 * M),
      monotone_iterate_bot_stabilizes (stepN A₀) (stepN_mono A₀) (3 * M + 1) (by omega),
      monotone_iterate_bot_stabilizes (stepN A₀) (stepN_mono A₀) (3 * M) (by omega)]
  have hFix1 : stepN A₁ N = N := by
    rw [hN1, ← Function.iterate_succ_apply' (stepN A₁) (3 * M),
      monotone_iterate_bot_stabilizes (stepN A₁) (stepN_mono A₁) (3 * M + 1) (by omega),
      monotone_iterate_bot_stabilizes (stepN A₁) (stepN_mono A₁) (3 * M) (by omega)]
  have hInv0 : ∀ k x, N k ≤ (N (k + 1)).comap (A₀ k x) := fun k x v hv => by
    rw [← hFix0] at hv; exact ((Submodule.mem_iInf _).mp hv) x
  have hInv1 : ∀ k x, N k ≤ (N (k + 1)).comap (A₁ k x) := fun k x v hv => by
    rw [← hFix1] at hv; exact ((Submodule.mem_iInf _).mp hv) x
  let Q₀ (k : Fin 5) : S k →ₗ[K] ((U k ⧸ N k) →ₗ[K] (U (k + 1) ⧸ N (k + 1))) :=
    { toFun := fun x => Submodule.mapQ (N k) (N (k + 1)) (A₀ k x) (hInv0 k x)
      map_add' := fun x y => by ext v; simp [Submodule.mapQ_apply]
      map_smul' := fun c x => by ext v; simp [Submodule.mapQ_apply] }
  let Q₁ (k : Fin 5) : S k →ₗ[K] ((U k ⧸ N k) →ₗ[K] (U (k + 1) ⧸ N (k + 1))) :=
    { toFun := fun x => Submodule.mapQ (N k) (N (k + 1)) (A₁ k x) (hInv1 k x)
      map_add' := fun x y => by ext v; simp [Submodule.mapQ_apply]
      map_smul' := fun c x => by ext v; simp [Submodule.mapQ_apply] }
  have hSpanQ : ∀ (A : ∀ k, S k →ₗ[K] (U k →ₗ[K] U (k + 1)))
      (hInv : ∀ k x, N k ≤ (N (k + 1)).comap (A k x))
      (hSp : ∀ k, (⨆ x : S k, LinearMap.range (A k x)) = ⊤) (k : Fin 5),
      (⨆ x : S k, LinearMap.range (Submodule.mapQ (N k) (N (k + 1)) (A k x) (hInv k x))) = ⊤ := by
    intro A hInv hSp k
    have hEq : (⨆ x : S k, LinearMap.range (Submodule.mapQ (N k) (N (k + 1)) (A k x) (hInv k x))) =
        (⨆ x : S k, LinearMap.range (A k x)).map (N (k + 1)).mkQ := by
      rw [Submodule.map_iSup]
      refine iSup_congr fun x => ?_
      ext q; constructor
      · rintro ⟨q', rfl⟩
        obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (N k) q'
        exact ⟨A k x v, ⟨v, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
        exact ⟨(N k).mkQ v, rfl⟩
    rw [hEq, hSp k, Submodule.map_top, Submodule.range_mkQ]
  have hKerQ : ∀ (A : ∀ k, S k →ₗ[K] (U k →ₗ[K] U (k + 1)))
      (hInv : ∀ k x, N k ≤ (N (k + 1)).comap (A k x)) (hFix : stepN A N = N) (k : Fin 5),
      (⨅ x : S k, LinearMap.ker (Submodule.mapQ (N k) (N (k + 1)) (A k x) (hInv k x))) = ⊥ := by
    intro A hInv hFix k
    rw [eq_bot_iff]; intro q hq
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (N k) q
    rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← hFix]
    refine (Submodule.mem_iInf _).mpr fun x => ?_
    have hqx := ((Submodule.mem_iInf _).mp hq) x
    rw [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.mapQ_apply,
      Submodule.Quotient.mk_eq_zero] at hqx
    exact hqx
  choose sec hSec using fun k => exists_rightInverse_mkQ (K := K) (N k)
  let quotHom (k : Fin 5) :
      (U k →ₗ[K] U (k + 1)) →ₗ[K] ((U k ⧸ N k) →ₗ[K] (U (k + 1) ⧸ N (k + 1))) :=
    { toFun := fun f => (N (k + 1)).mkQ.comp (f.comp (sec k))
      map_add' := fun f g => by ext v; simp
      map_smul' := fun c f => by ext v; simp }
  have hQuotQ₀ : ∀ k, (quotHom k).comp (A₀ k) = Q₀ k := fun k => by
    ext x v
    change (N (k + 1)).mkQ (A₀ k x (sec k ((N k).mkQ v))) =
      Submodule.mapQ (N k) (N (k + 1)) (A₀ k x) (hInv0 k x) ((N k).mkQ v)
    have hLift : (N k).mkQ (sec k ((N k).mkQ v)) = (N k).mkQ v := LinearMap.congr_fun (hSec k) ((N k).mkQ v)
    conv_rhs => rw [← hLift]
    rfl
  have hQuotQ₁ : ∀ k, (quotHom k).comp (A₁ k) = Q₁ k := fun k => by
    ext x v
    change (N (k + 1)).mkQ (A₁ k x (sec k ((N k).mkQ v))) =
      Submodule.mapQ (N k) (N (k + 1)) (A₁ k x) (hInv1 k x) ((N k).mkQ v)
    have hLift : (N k).mkQ (sec k ((N k).mkQ v)) = (N k).mkQ v := LinearMap.congr_fun (hSec k) ((N k).mkQ v)
    conv_rhs => rw [← hLift]
    rfl
  let starQuot (i k : Fin 5) : StarCod K U S i k →ₗ[K] StarCod K (fun j => U j ⧸ N j) S i k :=
    condMap (starHit i k) (quotHom k) LinearMap.id
  have hStarQ : ∀ (A : ∀ k, S k →ₗ[K] (U k →ₗ[K] U (k + 1)))
      (Q : ∀ k, S k →ₗ[K] ((U k ⧸ N k) →ₗ[K] (U (k + 1) ⧸ N (k + 1))))
      (hAQ : ∀ k, (quotHom k).comp (A k) = Q k) (H : HubTensor K S) (i : Fin 5),
      pushHub (starQuot i) (starObs A H i) = starObs Q H i := by
    intro A Q hAQ H i
    unfold starObs; rw [← pushHub_comp]; congr 1; funext k
    change (condMap (starHit i k) (quotHom k) LinearMap.id).comp
      (starFactorMapAux (starHit i k) (A k)) = starFactorMapAux (starHit i k) (Q k)
    rw [condMap_left_comp_starFactorMapAux, hAQ k]
  have hStab5_0 : (stepN A₀)^[5 * M] (fun _ => ⊥) = N := by
    rw [hN0, monotone_iterate_bot_stabilizes (stepN A₀) (stepN_mono A₀) (5 * M) (by omega),
      monotone_iterate_bot_stabilizes (stepN A₀) (stepN_mono A₀) (3 * M) (by omega)]
  have hStab5_1 : (stepN A₁)^[5 * M] (fun _ => ⊥) = N := by
    rw [hN1, monotone_iterate_bot_stabilizes (stepN A₁) (stepN_mono A₁) (5 * M) (by omega),
      monotone_iterate_bot_stabilizes (stepN A₁) (stepN_mono A₁) (3 * M) (by omega)]
  refine ⟨N, Q₀, Q₁, hSpanQ A₀ hInv0 hSpan₀, hSpanQ A₁ hInv1 hSpan₁,
    hKerQ A₀ hInv0 hFix0, hKerQ A₁ hInv1 hFix1, ?_, ?_,
    rimFunc_mapQ_eq_of_stabilized N A₀ Q₀ M hStab5_0 hInv0 (fun _ _ _ => rfl),
    rimFunc_mapQ_eq_of_stabilized N A₁ Q₁ M hStab5_1 hInv1 (fun _ _ _ => rfl)⟩
  · intro i x₀ x₁ x₂
    ext v
    have hCastMk : ∀ (a b : Fin 5) (h : a = b) (u : U a),
        eqLinEquiv (K := K) (U := fun j => U j ⧸ N j) h (Submodule.Quotient.mk u) =
          Submodule.Quotient.mk (eqLinEquiv (K := K) (U := U) h u) := by
      intro a b h u; subst h; rfl
    have hVal := congrArg (N (i + 3)).mkQ (LinearMap.congr_fun (hRim3 i x₀ x₁ x₂) v)
    simpa [rimProd3, Q₀, Q₁, Submodule.mkQ_apply, Submodule.mapQ_apply, hCastMk] using hVal
  · intro i
    rw [← hStarQ A₀ Q₀ hQuotQ₀ H₀ i, ← hStarQ A₁ Q₁ hQuotQ₁ H₁ i, hStar i]

/-! ### Step 3: Common Spoke Kernels via Middle Annihilator -/

/-- Middle annihilator characterization: on a jointly reachable and jointly observable 5-cycle,
`A i x = 0` iff every length-3 product with middle spoke `x` vanishes. -/
private lemma middle_annihilator_iff {U S : Fin 5 → Type}
    [∀ k, AddCommGroup (U k)] [∀ k, Module K (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)]
    (A : ∀ k : Fin 5, S k →ₗ[K] (U k →ₗ[K] U (k + 1)))
    (hSpan : ∀ k, (⨆ x : S k, LinearMap.range (A k x)) = ⊤)
    (hKer : ∀ k, (⨅ x : S k, LinearMap.ker (A k x)) = ⊥)
    (i : Fin 5) (x : S i) :
    A i x = 0 ↔
      ∀ (y : S (i - 1)) (z : S (i + 1)),
        rimProd3 A (i - 1) y ((eqLinEquiv (K := K) (U := S) (sub_add_cancel i 1)).symm x)
          ((eqLinEquiv (K := K) (U := S) (by abel : i - 1 + 2 = i + 1)).symm z) = 0 := by
  have h1 : (i - 1) + 1 = i := sub_add_cancel i 1
  have h2 : (i - 1) + 2 = i + 1 := by abel
  constructor
  · intro hx y z
    have hMid : ∀ (j : Fin 5) (hj : j = i),
        A j ((eqLinEquiv (K := K) (U := S) hj).symm x) = 0 := by
      intro j hj; subst hj; simpa [eqLinEquiv_rfl] using hx
    ext u
    simp [rimProd3, hMid ((i - 1) + 1) h1]
  · intro hAll
    have hZeroComp : ∀ (y : S (i - 1)) (z : S (i + 1)) (u : U (i - 1)),
        A (i + 1) z (A i x (eqLinEquiv (K := K) (U := U) h1 (A (i - 1) y u))) = 0 := by
      intro y z u
      have h0 := LinearMap.congr_fun (hAll y z) u
      have hAux : ∀ (j0 j1 j2 j3 a : Fin 5) (h01 : j0 + 1 = j1) (h12 : j1 + 1 = j2)
          (h23 : j2 + 1 = j3) (h1a : j1 = a) (h2a : j2 = a + 1)
          (xa : S a) (za : S (a + 1)) (w : U (j0 + 1)),
          (eqLinEquiv (K := K) (U := U) h23).toLinearMap
            (A j2 ((eqLinEquiv (K := K) (U := S) h2a).symm za)
              ((eqLinEquiv (K := K) (U := U) h12).toLinearMap
                (A j1 ((eqLinEquiv (K := K) (U := S) h1a).symm xa)
                  ((eqLinEquiv (K := K) (U := U) h01).toLinearMap w)))) = 0 →
          A (a + 1) za (A a xa (eqLinEquiv (K := K) (U := U) (h01.trans h1a) w)) = 0 := by
        intro j0 j1 j2 j3 a h01 h12 h23 h1a h2a xa za w hw
        subst h01; subst h12; subst h23; subst h1a
        simpa [eqLinEquiv_rfl] using hw
      exact hAux (i - 1) ((i - 1) + 1) ((i - 1) + 2) ((i - 1) + 3) i
        rfl (by abel) (by abel) h1 h2 x z (A (i - 1) y u)
        (by simpa [rimProd3, eqLinEquiv_rfl] using h0)
    have hAfterY : ∀ (y : S (i - 1)) (u : U (i - 1)),
        A i x (eqLinEquiv (K := K) (U := U) h1 (A (i - 1) y u)) = 0 := by
      intro y u
      have hInBot : A i x (eqLinEquiv (K := K) (U := U) h1 (A (i - 1) y u)) ∈
          (⨅ z : S (i + 1), LinearMap.ker (A (i + 1) z)) :=
        (Submodule.mem_iInf _).mpr fun z => hZeroComp y z u
      rw [hKer (i + 1), Submodule.mem_bot] at hInBot
      exact hInBot
    have hRangeLe : (⨆ y : S (i - 1), LinearMap.range (A (i - 1) y)) ≤
        (LinearMap.ker (A i x)).comap (eqLinEquiv (K := K) (U := U) h1).toLinearMap := by
      refine iSup_le fun y => ?_
      rintro _ ⟨u, rfl⟩
      exact hAfterY y u
    rw [hSpan (i - 1)] at hRangeLe
    ext v
    have hv : (eqLinEquiv (K := K) (U := U) h1).symm v ∈ (⊤ : Submodule K (U ((i - 1) + 1))) := trivial
    have hMem := hRangeLe hv
    simpa using hMem

/-- Step 3 of the 5-wheel reduction: quotient the spoke spaces by the common kernels
`ker (A₀ k) = ker (A₁ k)`, making both rim maps injective on spokes. -/
private lemma wheel5_quotSpokes {U S : Fin 5 → Type}
    [∀ k, AddCommGroup (U k)] [∀ k, Module K (U k)] [∀ k, Module.Finite K (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)] [∀ k, Module.Finite K (S k)]
    (A₀ A₁ : ∀ k : Fin 5, S k →ₗ[K] (U k →ₗ[K] U (k + 1)))
    (H₀ H₁ : HubTensor K S)
    (hSpan₀ : ∀ k, (⨆ x : S k, LinearMap.range (A₀ k x)) = ⊤)
    (hSpan₁ : ∀ k, (⨆ x : S k, LinearMap.range (A₁ k x)) = ⊤)
    (hKer₀ : ∀ k, (⨅ x : S k, LinearMap.ker (A₀ k x)) = ⊥)
    (hKer₁ : ∀ k, (⨅ x : S k, LinearMap.ker (A₁ k x)) = ⊥)
    (hRim3 : ∀ i x₀ x₁ x₂, rimProd3 A₀ i x₀ x₁ x₂ = rimProd3 A₁ i x₀ x₁ x₂)
    (hStar : ∀ i, starObs A₀ H₀ i = starObs A₁ H₁ i) :
    ∃ (Ksp : ∀ k : Fin 5, Submodule K (S k))
      (B₀ B₁ : ∀ k : Fin 5, (S k ⧸ Ksp k) →ₗ[K] (U k →ₗ[K] U (k + 1)))
      (H'₀ H'₁ : HubTensor K (fun k => S k ⧸ Ksp k)),
      (∀ k, Function.Injective (B₀ k)) ∧
      (∀ k, Function.Injective (B₁ k)) ∧
      (∀ i x₀ x₁ x₂, rimProd3 B₀ i x₀ x₁ x₂ = rimProd3 B₁ i x₀ x₁ x₂) ∧
      (∀ i, starObs B₀ H'₀ i = starObs B₁ H'₁ i) ∧
      evalHub H'₀ (rimFunc B₀) = evalHub H₀ (rimFunc A₀) ∧
      evalHub H'₁ (rimFunc B₁) = evalHub H₁ (rimFunc A₁) := by
  let Ksp (k : Fin 5) : Submodule K (S k) := LinearMap.ker (A₀ k)
  have hKerEq : ∀ k, LinearMap.ker (A₁ k) = Ksp k := fun k => by
    ext x
    change A₁ k x = 0 ↔ A₀ k x = 0
    rw [middle_annihilator_iff A₁ hSpan₁ hKer₁, middle_annihilator_iff A₀ hSpan₀ hKer₀]
    refine forall₂_congr fun y z => ?_
    rw [hRim3]
  let B₀ (k : Fin 5) : (S k ⧸ Ksp k) →ₗ[K] (U k →ₗ[K] U (k + 1)) :=
    (Ksp k).liftQ (A₀ k) le_rfl
  let B₁ (k : Fin 5) : (S k ⧸ Ksp k) →ₗ[K] (U k →ₗ[K] U (k + 1)) :=
    (Ksp k).liftQ (A₁ k) (hKerEq k).ge
  let qS (k : Fin 5) : S k →ₗ[K] (S k ⧸ Ksp k) := (Ksp k).mkQ
  let H'₀ := pushHub qS H₀
  let H'₁ := pushHub qS H₁
  have hInj0 : ∀ k, Function.Injective (B₀ k) := fun k =>
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' (Ksp k) (A₀ k) rfl)
  have hInj1 : ∀ k, Function.Injective (B₁ k) := fun k =>
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' (Ksp k) (A₁ k) (hKerEq k).symm)
  let starPushQ (i k : Fin 5) :
      StarCod K U S i k →ₗ[K] StarCod K U (fun j => S j ⧸ Ksp j) i k :=
    condMap (starHit i k) LinearMap.id (qS k)
  have hStarEq : ∀ (A : ∀ k, S k →ₗ[K] (U k →ₗ[K] U (k + 1)))
      (B : ∀ k, (S k ⧸ Ksp k) →ₗ[K] (U k →ₗ[K] U (k + 1)))
      (hFac : ∀ k, (B k).comp (qS k) = A k) (H : HubTensor K S) (i : Fin 5),
      pushHub (starPushQ i) (starObs A H i) = starObs B (pushHub qS H) i := by
    intro A B hFac H i
    unfold starObs; rw [← pushHub_comp, ← pushHub_comp]; congr 1; funext k
    change (condMap (starHit i k) LinearMap.id (qS k)).comp (starFactorMapAux (starHit i k) (A k)) =
      (starFactorMapAux (starHit i k) (B k)).comp (qS k)
    rw [← hFac k, condMap_right_comp_starFactorMapAux]
  have hFac0 : ∀ k, (B₀ k).comp (qS k) = A₀ k := fun k => Submodule.liftQ_mkQ (Ksp k) (A₀ k) le_rfl
  have hFac1 : ∀ k, (B₁ k).comp (qS k) = A₁ k := fun k => Submodule.liftQ_mkQ (Ksp k) (A₁ k) (hKerEq k).ge
  refine ⟨Ksp, B₀, B₁, H'₀, H'₁, hInj0, hInj1, ?_, ?_, ?_, ?_⟩
  · intro i x₀ x₁ x₂
    obtain ⟨y₀, rfl⟩ := Submodule.mkQ_surjective (Ksp i) x₀
    obtain ⟨y₁, rfl⟩ := Submodule.mkQ_surjective (Ksp (i + 1)) x₁
    obtain ⟨y₂, rfl⟩ := Submodule.mkQ_surjective (Ksp (i + 2)) x₂
    simpa [rimProd3, B₀, B₁] using hRim3 i y₀ y₁ y₂
  · intro i
    rw [← hStarEq A₀ B₀ hFac0 H₀ i, ← hStarEq A₁ B₁ hFac1 H₁ i, hStar i]
  · rw [evalHub_pushHub]
    exact congrArg (evalHub H₀) (MultilinearMap.ext fun _ => rfl)
  · rw [evalHub_pushHub]
    exact congrArg (evalHub H₁) (MultilinearMap.ext fun _ => rfl)

/-! ### Step 4 & Step 5: Common Hub Support, Spoke Gauges, and Signed Incidence Closure -/

/-- Full abstract all-field 5-wheel entailment theorem (`18a-minimal-wheel.md`):
over ANY `[Field K]` and arbitrary finite dimensions, agreement on the 5 consecutive rim triples
and the 5 nonadjacent open stars forces agreement on the closed contraction `evalHub H (rimFunc A)`. -/
theorem wheel5_entails_allFields {U S : Fin 5 → Type}
    [∀ k, AddCommGroup (U k)] [∀ k, Module K (U k)] [∀ k, Module.Finite K (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)] [∀ k, Module.Finite K (S k)]
    (A₀ A₁ : ∀ k : Fin 5, S k →ₗ[K] (U k →ₗ[K] U (k + 1)))
    (H₀ H₁ : HubTensor K S)
    (hRim3 : ∀ i x₀ x₁ x₂, rimProd3 A₀ i x₀ x₁ x₂ = rimProd3 A₁ i x₀ x₁ x₂)
    (hStar : ∀ i, starObs A₀ H₀ i = starObs A₁ H₁ i) :
    evalHub H₀ (rimFunc A₀) = evalHub H₁ (rimFunc A₁) := by
  -- Step 1: Trim to common reachable rim spaces `R`.
  rcases wheel5_trimReachable A₀ A₁ H₀ H₁ hRim3 hStar with
    ⟨R, B₀, B₁, hSpanB₀, hSpanB₁, hRim3B, hStarB, hFunB₀, hFunB₁⟩
  -- Step 2: Quotient by common unobservable rim spaces `N`.
  rcases wheel5_trimObservable B₀ B₁ H₀ H₁ hSpanB₀ hSpanB₁ hRim3B hStarB with
    ⟨N, Q₀, Q₁, hSpanQ₀, hSpanQ₁, hKerQ₀, hKerQ₁, hRim3Q, hStarQ, hFunQ₀, hFunQ₁⟩
  -- Step 3: Quotient spokes by common kernels.
  rcases wheel5_quotSpokes Q₀ Q₁ H₀ H₁ hSpanQ₀ hSpanQ₁ hKerQ₀ hKerQ₁ hRim3Q hStarQ with
    ⟨Ksp, C₀, C₁, Hq₀, Hq₁, hInjC₀, hInjC₁, hRim3C, hStarC, hEvQ₀, hEvQ₁⟩
  rw [← hFunB₀, ← hFunQ₀, ← hEvQ₀, ← hFunB₁, ← hFunQ₁, ← hEvQ₁]
  -- Step 4: Recover common hub supports `P k` from stars avoiding `k`.
  let Uq (k : Fin 5) := R k ⧸ N k
  let Sq (k : Fin 5) := S k ⧸ Ksp k
  have hAvoidHit : ∀ k : Fin 5, starHit (k + 1) k = false := fun k => by fin_cases k <;> decide
  have hStarInj : ∀ (C : ∀ k, Sq k →ₗ[K] (Uq k →ₗ[K] Uq (k + 1)))
      (hC : ∀ k, Function.Injective (C k)) (i k : Fin 5),
      Function.Injective (starFactorMap C i k) :=
    fun C hC i k => starFactorMapAux_injective (starHit i k) (hC k)
  have hSuppEq : ∀ k : Fin 5, hubSupport Hq₀ k = hubSupport Hq₁ k := by
    intro k
    have h0 := hubSupport_pushHub (starFactorMap C₀ (k + 1)) Hq₀ k
      (fun j _ => hStarInj C₀ hInjC₀ (k + 1) j)
    have h1 := hubSupport_pushHub (starFactorMap C₁ (k + 1)) Hq₁ k
      (fun j _ => hStarInj C₁ hInjC₁ (k + 1) j)
    have hEq := congrArg (fun X => hubSupport X k) (hStarC (k + 1))
    change hubSupport (pushHub (starFactorMap C₀ (k + 1)) Hq₀) k =
      hubSupport (pushHub (starFactorMap C₁ (k + 1)) Hq₁) k at hEq
    rw [h0, h1] at hEq
    exact starFactorMapAux_false_map_eq (hAvoidHit k) (C₀ k) (C₁ k) _ _ hEq
  let P (k : Fin 5) : Submodule K (Sq k) := hubSupport Hq₀ k
  rcases exists_corestrictHub Hq₀ with ⟨Hr₀, hPush₀, hFull₀⟩
  rcases exists_corestrictHub Hq₁ with ⟨Hr₁', hPush₁', hFull₁'⟩
  let eqP (k : Fin 5) : hubSupport Hq₁ k ≃ₗ[K] P k :=
    LinearEquiv.ofEq _ _ (hSuppEq k).symm
  let Hr₁ : HubTensor K (fun k => P k) := pushHub (fun k => (eqP k).toLinearMap) Hr₁'
  have hPush₁ : pushHub (fun k => (P k).subtype) Hr₁ = Hq₁ := by
    dsimp only [Hr₁]; rw [← pushHub_comp]
    have hF : (fun k => (P k).subtype.comp (eqP k).toLinearMap) =
        fun k => (hubSupport Hq₁ k).subtype := by
      funext k; ext v; rfl
    rw [hF]; exact hPush₁'
  have hFull₁ : ∀ k, hubSupport Hr₁ k = ⊤ := fun k => by
    dsimp only [Hr₁]
    rw [hubSupport_pushHub _ Hr₁' k (fun j _ => (eqP j).injective), hFull₁' k,
      Submodule.map_top, LinearEquiv.range]
  let D₀ (k : Fin 5) : P k →ₗ[K] (Uq k →ₗ[K] Uq (k + 1)) := (C₀ k).comp (P k).subtype
  let D₁ (k : Fin 5) : P k →ₗ[K] (Uq k →ₗ[K] Uq (k + 1)) := (C₁ k).comp (P k).subtype
  have hInjD₀ : ∀ k, Function.Injective (D₀ k) := fun k => (hInjC₀ k).comp (P k).injective_subtype
  have hInjD₁ : ∀ k, Function.Injective (D₁ k) := fun k => (hInjC₁ k).comp (P k).injective_subtype
  have hEvD₀ : evalHub Hr₀ (rimFunc D₀) = evalHub Hq₀ (rimFunc C₀) := by
    conv_rhs => rw [← hPush₀]
    rw [evalHub_pushHub]
    exact congrArg (evalHub Hr₀) (MultilinearMap.ext fun _ => rfl)
  have hEvD₁ : evalHub Hr₁ (rimFunc D₁) = evalHub Hq₁ (rimFunc C₁) := by
    conv_rhs => rw [← hPush₁, evalHub_pushHub]
    exact congrArg (evalHub Hr₁) (MultilinearMap.ext fun _ => rfl)
  rw [← hEvD₀, ← hEvD₁]
  have hRim3D : ∀ i x₀ x₁ x₂, rimProd3 D₀ i x₀ x₁ x₂ = rimProd3 D₁ i x₀ x₁ x₂ := by
    intro i x₀ x₁ x₂
    exact hRim3C i x₀.val x₁.val x₂.val
  let starIncl (i k : Fin 5) :
      StarCod K Uq (fun j => P j) i k →ₗ[K] StarCod K Uq Sq i k :=
    condMap (starHit i k) LinearMap.id (P k).subtype
  have hStarInclInj : ∀ i k, Function.Injective (starIncl i k) :=
    fun i k => condMap_injective (starHit i k) Function.injective_id (P k).injective_subtype
  have hStarD : ∀ i, starObs D₀ Hr₀ i = starObs D₁ Hr₁ i := by
    intro i
    apply pushHub_injective (hStarInclInj i)
    have hComp : ∀ (C : ∀ k, Sq k →ₗ[K] (Uq k →ₗ[K] Uq (k + 1)))
        (Hr : HubTensor K (fun k => P k)),
        pushHub (starIncl i) (starObs (fun k => (C k).comp (P k).subtype) Hr i) =
          starObs C (pushHub (fun k => (P k).subtype) Hr) i := by
      intro C Hr
      unfold starObs; rw [← pushHub_comp, ← pushHub_comp]; congr 1; funext k
      exact condMap_right_comp_starFactorMapAux (starHit i k) (P k).subtype (C k)
    rw [hComp C₀ Hr₀, hComp C₁ Hr₁, hPush₀, hPush₁, hStarC i]
  -- Step 5: Recover common ranges and spoke automorphisms `g k : P k ≃ₗ[K] P k`.
  have hSelfHit : ∀ k : Fin 5, starHit k k = true := fun k => by fin_cases k <;> decide
  have hStarDInj : ∀ (D : ∀ k, P k →ₗ[K] (Uq k →ₗ[K] Uq (k + 1)))
      (hD : ∀ k, Function.Injective (D k)) (i k : Fin 5),
      Function.Injective (starFactorMap D i k) :=
    fun D hD i k => starFactorMapAux_injective (starHit i k) (hD k)
  have hRangeEq : ∀ k : Fin 5, LinearMap.range (D₀ k) = LinearMap.range (D₁ k) := by
    intro k
    have h0 := hubSupport_pushHub (starFactorMap D₀ k) Hr₀ k
      (fun j _ => hStarDInj D₀ hInjD₀ k j)
    have h1 := hubSupport_pushHub (starFactorMap D₁ k) Hr₁ k
      (fun j _ => hStarDInj D₁ hInjD₁ k j)
    have hEq := congrArg (fun X => hubSupport X k) (hStarD k)
    change hubSupport (pushHub (starFactorMap D₀ k) Hr₀) k =
      hubSupport (pushHub (starFactorMap D₁ k) Hr₁) k at hEq
    rw [h0, h1, hFull₀ k, hFull₁ k] at hEq
    exact starFactorMapAux_true_range_eq (hSelfHit k) (D₀ k) (D₁ k) hEq
  let g (k : Fin 5) : P k ≃ₗ[K] P k :=
    (LinearEquiv.ofInjective (D₁ k) (hInjD₁ k)).trans
      ((LinearEquiv.ofEq _ _ (hRangeEq k).symm).trans
        (LinearEquiv.ofInjective (D₀ k) (hInjD₀ k)).symm)
  have hGauge : ∀ k : Fin 5, (D₀ k).comp (g k).toLinearMap = D₁ k := by
    intro k; refine LinearMap.ext fun x => ?_
    change D₀ k ((LinearEquiv.ofInjective (D₀ k) (hInjD₀ k)).symm
      ⟨D₁ k x, (hRangeEq k).symm ▸ LinearMap.mem_range_self (D₁ k) x⟩) = D₁ k x
    exact LinearEquiv.ofInjective_symm_apply _ _
  -- Cancel injective star factors to get `pushHub (G_pair i) Hr₁ = Hr₀` for every star `i`.
  let Gpair (i k : Fin 5) : P k →ₗ[K] P k :=
    if starHit i k then (g k).toLinearMap else LinearMap.id
  have hPairFix : ∀ i : Fin 5, pushHub (Gpair i) Hr₁ = Hr₀ := by
    intro i
    apply pushHub_injective (hStarDInj D₀ hInjD₀ i)
    rw [← pushHub_comp]
    have hFactorEq : (fun k => (starFactorMap D₀ i k).comp (Gpair i k)) = starFactorMap D₁ i := by
      funext k
      have hAux : ∀ (b : Bool),
          (starFactorMapAux (K := K) b (D₀ k)).comp (if b then (g k).toLinearMap else LinearMap.id) =
            starFactorMapAux (K := K) b (D₁ k) := fun b => by
        cases b
        · simp [starFactorMapAux]
        · simp [starFactorMapAux, hGauge k]
      exact hAux (starHit i k)
    rw [hFactorEq]
    exact (hStarD i).symm
  -- Combine stars `{4, 1}`, `{2, 4}` (inverted), and `{0, 2}` to obtain `G_{0,1} Hr₁ = Hr₀`.
  let GpairInv (i k : Fin 5) : P k →ₗ[K] P k :=
    if starHit i k then (g k).symm.toLinearMap else LinearMap.id
  have hPairInv : ∀ i : Fin 5, pushHub (GpairInv i) Hr₀ = Hr₁ := by
    intro i
    rw [← hPairFix i, ← pushHub_comp]
    have hId : (fun k => (GpairInv i k).comp (Gpair i k)) = fun _ => LinearMap.id := by
      funext k; unfold GpairInv Gpair; split_ifs <;> ext x <;> simp
    rw [hId, pushHub_id]
  let G01 (k : Fin 5) : P k →ₗ[K] P k :=
    if k = 0 ∨ k = 1 then (g k).toLinearMap else LinearMap.id
  have hG01 : pushHub G01 Hr₁ = Hr₀ := by
    have hCompEq : G01 = fun k => ((Gpair 0 k).comp (GpairInv 2 k)).comp (Gpair 4 k) := by
      funext k; fin_cases k <;> ext x <;> simp [G01, Gpair, GpairInv, starHit]
    rw [hCompEq, pushHub_comp, pushHub_comp, hPairFix 4, hPairInv 2, hPairFix 0]
  -- Rim triple `{2, 3, 4}` preserves `rimFunc D₀`.
  let G234 (k : Fin 5) : P k →ₗ[K] P k :=
    if k = 2 ∨ k = 3 ∨ k = 4 then (g k).toLinearMap else LinearMap.id
  have hRim234 : (rimFunc D₀).compLinearMap G234 = rimFunc D₀ := by
    ext x
    change LinearMap.trace K (Uq 0) (rimMonodromy D₀ (fun k => G234 k (x k))) =
      LinearMap.trace K (Uq 0) (rimMonodromy D₀ x)
    have hG2 : D₀ 2 (G234 2 (x 2)) = D₁ 2 (x 2) := by
      simpa [G234] using LinearMap.congr_fun (hGauge 2) (x 2)
    have hG3 : D₀ 3 (G234 3 (x 3)) = D₁ 3 (x 3) := by
      simpa [G234] using LinearMap.congr_fun (hGauge 3) (x 3)
    have hG4 : D₀ 4 (G234 4 (x 4)) = D₁ 4 (x 4) := by
      simpa [G234] using LinearMap.congr_fun (hGauge 4) (x 4)
    have h3 : (D₁ 4 (x 4)).comp ((D₁ 3 (x 3)).comp (D₁ 2 (x 2))) =
        (D₀ 4 (x 4)).comp ((D₀ 3 (x 3)).comp (D₀ 2 (x 2))) := by
      simpa [rimProd3, eqLinEquiv_rfl] using (hRim3D 2 (x 2) (x 3) (x 4)).symm
    have hMono : rimMonodromy D₀ (fun k => G234 k (x k)) = rimMonodromy D₀ x := by
      refine LinearMap.ext fun v => ?_
      change D₀ 4 (G234 4 (x 4)) (D₀ 3 (G234 3 (x 3)) (D₀ 2 (G234 2 (x 2))
        (D₀ 1 (G234 1 (x 1)) (D₀ 0 (G234 0 (x 0)) v)))) =
        D₀ 4 (x 4) (D₀ 3 (x 3) (D₀ 2 (x 2) (D₀ 1 (x 1) (D₀ 0 (x 0) v))))
      have h0 : G234 0 (x 0) = x 0 := by simp [G234]
      have h1 : G234 1 (x 1) = x 1 := by simp [G234]
      rw [h0, h1, hG2, hG3, hG4]
      exact LinearMap.congr_fun h3 (D₀ 1 (x 1) (D₀ 0 (x 0) v))
    rw [hMono]
  -- Close the contraction: `g = G234 ∘ G01`.
  have hAllEq : (fun k => (g k).toLinearMap) = fun k => (G234 k).comp (G01 k) := by
    funext k; fin_cases k <;> ext x <;> simp [G234, G01]
  have hFunc1 : rimFunc D₁ = (rimFunc D₀).compLinearMap (fun k => (g k).toLinearMap) := by
    ext x
    change LinearMap.trace K (Uq 0) (rimMonodromy D₁ x) =
      LinearMap.trace K (Uq 0) (rimMonodromy D₀ (fun k => g k (x k)))
    have hG : ∀ k, D₀ k (g k (x k)) = D₁ k (x k) := fun k => LinearMap.congr_fun (hGauge k) (x k)
    congr 1; unfold rimMonodromy; dsimp only
    simp only [hG]
  calc evalHub Hr₀ (rimFunc D₀)
      = evalHub Hr₀ ((rimFunc D₀).compLinearMap G234) := by rw [hRim234]
    _ = evalHub (pushHub G234 Hr₀) (rimFunc D₀) := (evalHub_pushHub G234 Hr₀ (rimFunc D₀)).symm
    _ = evalHub (pushHub G234 (pushHub G01 Hr₁)) (rimFunc D₀) := by rw [hG01]
    _ = evalHub (pushHub (fun k => (g k).toLinearMap) Hr₁) (rimFunc D₀) := by
          rw [← pushHub_comp, ← hAllEq]
    _ = evalHub Hr₁ ((rimFunc D₀).compLinearMap (fun k => (g k).toLinearMap)) :=
          evalHub_pushHub _ Hr₁ (rimFunc D₀)
    _ = evalHub Hr₁ (rimFunc D₁) := by rw [← hFunc1]

end Wheel5AllFields

/-! ==========================================================================
## Section 3 — Characterization of the 6 Surviving 10-Edge `ℝP²` Masks & `rp2_live_edges_ge_eleven`
========================================================================== -/

section RP2TenEdgeWheels

/-- Construct an `RP2Edge` from two distinct vertices of `Fin 6`. -/
def rp2EdgeMk (u v : Fin 6) (h : u ≠ v) : RP2Edge :=
  if hlt : u < v then ⟨(u, v), hlt⟩
  else ⟨(v, u), lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩

/-- Cyclic 5-rim vertex ordering for each of the 6 hub choices `h : Fin 6` in the project's
`rp2Faces` labeling. -/
def wheelRim : Fin 6 → Fin 5 → Fin 6
  | 0, 0 => 1 | 0, 1 => 4 | 0, 2 => 3 | 0, 3 => 2 | 0, 4 => 5
  | 1, 0 => 0 | 1, 1 => 4 | 1, 2 => 2 | 1, 3 => 3 | 1, 4 => 5
  | 2, 0 => 0 | 2, 1 => 3 | 2, 2 => 1 | 2, 3 => 4 | 2, 4 => 5
  | 3, 0 => 0 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 5 | 3, 4 => 4
  | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => 2 | 4, 3 => 5 | 4, 4 => 3
  | 5, 0 => 0 | 5, 1 => 1 | 5, 2 => 3 | 5, 3 => 4 | 5, 4 => 2

private lemma wheelRim_ne_hub (h : Fin 6) (i : Fin 5) : wheelRim h i ≠ h := by
  revert h i; decide

private lemma wheelRim_inj (h : Fin 6) (i j : Fin 5) : wheelRim h i = wheelRim h j → i = j := by
  revert h i j; decide

/-- Spoke wire connecting hub `h` to rim site `i`. -/
def spokeEdge (h : Fin 6) (i : Fin 5) : RP2Edge :=
  rp2EdgeMk h (wheelRim h i) (wheelRim_ne_hub h i).symm

/-- Rim wire entering rim site `i` (connecting `wheelRim h (i - 1)` and `wheelRim h i`). -/
def rimEdge (h : Fin 6) (i : Fin 5) : RP2Edge :=
  rp2EdgeMk (wheelRim h (i - 1)) (wheelRim h i)
    (fun hEq => (by decide : ∀ k : Fin 5, k - 1 ≠ k) i (wheelRim_inj h _ _ hEq))

/-- Nonadjacent rim chord `{wheelRim h i, wheelRim h (i + 2)}` deleted in wheel `h`. -/
def chordEdge (h : Fin 6) (i : Fin 5) : RP2Edge :=
  rp2EdgeMk (wheelRim h i) (wheelRim h (i + 2))
    (fun hEq => (by decide : ∀ k : Fin 5, k ≠ k + 2) i (wheelRim_inj h _ _ hEq))

/-- The 5 deleted chord edges of wheel `h`. -/
def wheelDel (h : Fin 6) : Finset RP2Edge :=
  Finset.univ.image (chordEdge h)

/-- The 10 surviving live edges of wheel `h` (5 spokes + 5-cycle rim). -/
def wheelLive (h : Fin 6) : Finset RP2Edge :=
  Finset.univ \ wheelDel h

/-- The 5 hub-free consecutive rim-triple faces `{rim i, rim (i+1), rim (i+2)}`. -/
def wheelPathFace (h : Fin 6) (i : Fin 5) : Finset (Fin 6) :=
  {wheelRim h i, wheelRim h (i + 1), wheelRim h (i + 2)}

/-- The 5 hub-containing nonadjacent star faces `{h, rim i, rim (i+2)}`. -/
def wheelStarFace (h : Fin 6) (i : Fin 5) : Finset (Fin 6) :=
  {h, wheelRim h i, wheelRim h (i + 2)}

private lemma wheelDel_admissible_and_card (h : Fin 6) :
    rp2AdmissibleDel (wheelDel h) ∧ (wheelDel h).card = 5 := by
  revert h; decide

private lemma wheelDel_inj : Function.Injective wheelDel := by
  intro h₁ h₂; revert h₁ h₂; decide

private lemma wheelLive_structure (h : Fin 6) :
    (wheelLive h).card = 10 ∧
    ((wheelLive h).filter (fun e => e ∈ rp2Inc h)).card = 5 ∧
    (∀ i : Fin 5, ((wheelLive h).filter (fun e => e ∈ rp2Inc (wheelRim h i))).card = 3) ∧
    (∀ i : Fin 5, wheelPathFace h i ∈ rp2Faces) ∧
    (∀ i : Fin 5, wheelStarFace h i ∈ rp2Faces) ∧
    (Finset.univ.image (wheelPathFace h) ∪ Finset.univ.image (wheelStarFace h) = rp2Faces) := by
  revert h; decide

/-- **HEADLINE THEOREM 1A (`rp2_tenEdge_supports_eq_wheels`, `18a-minimal-wheel.md`):**
The 6 surviving 10-edge minimal supports (equivalently, admissible 5-edge deletion masks) of `ℝP²`
are EXACTLY the 6 five-spoke wheels `{wheelDel h | h : Fin 6}`, each having one degree-5 hub,
a 5-cycle rim of degree-3 vertices, and partitioning the 10 `ℝP²` faces into 5 consecutive rim
triples and 5 nonadjacent hub stars. -/
theorem rp2_tenEdge_supports_eq_wheels :
    (Finset.univ.filter fun S : Finset RP2Edge => rp2AdmissibleDel S ∧ S.card = 5) =
      Finset.univ.image wheelDel ∧
    ∀ h : Fin 6,
      (wheelLive h).card = 10 ∧
      ((wheelLive h).filter (fun e => e ∈ rp2Inc h)).card = 5 ∧
      (∀ i : Fin 5, ((wheelLive h).filter (fun e => e ∈ rp2Inc (wheelRim h i))).card = 3) ∧
      (Finset.univ.image (wheelPathFace h) ∪ Finset.univ.image (wheelStarFace h) = rp2Faces) := by
  refine ⟨?_, fun h => by
    have hs := wheelLive_structure h
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.2.2⟩⟩
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro S hS
    rcases Finset.mem_image.mp hS with ⟨h, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, wheelDel_admissible_and_card h⟩
  · have hGet5 : ∀ (f : Fin 6 → ℕ),
        (List.finRange 6).map f = [1, 15, 75, 145, 90, 6] → f 5 = 6 := by
      intro f hf
      have h5 := congrArg (fun l => l.getD 5 0) hf
      simpa [List.finRange] using h5
    have hCnt := hGet5 _ rp2_surviving_support_counts.1
    have h5Eq : ((Finset.univ : Finset (Finset RP2Edge)).filter
          fun S => rp2AdmissibleDel S ∧ S.card = 5) =
        ((Finset.univ : Finset (Finset RP2Edge)).filter
          fun S => rp2AdmissibleDel S ∧ S.card = (5 : Fin 6).val) :=
      Finset.filter_congr fun _ _ => Iff.rfl
    rw [h5Eq, Finset.card_image_of_injective _ wheelDel_inj, Finset.card_univ, Fintype.card_fin]
    exact le_of_eq hCnt

private lemma rp2_admissibleDel_card_five_exists_hub (S : Finset RP2Edge)
    (hAdm : rp2AdmissibleDel S) (hCard : S.card = 5) :
    ∃ h : Fin 6, S = wheelDel h := by
  have hMem : S ∈ Finset.univ.image wheelDel := by
    rw [← rp2_tenEdge_supports_eq_wheels.1]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ S, hAdm, hCard⟩
  rcases Finset.mem_image.mp hMem with ⟨h, _, rfl⟩
  exact ⟨h, rfl⟩

/-! ### Concrete Wheel Extraction from an `ℝP²` Tensor Network -/

private lemma wheel_edge_partition (h : Fin 6) :
    (∀ i j : Fin 5, spokeEdge h i = spokeEdge h j → i = j) ∧
    (∀ i j : Fin 5, rimEdge h i = rimEdge h j → i = j) ∧
    (∀ i j : Fin 5, chordEdge h i = chordEdge h j → i = j) ∧
    (∀ i j : Fin 5, spokeEdge h i ≠ rimEdge h j) ∧
    (∀ i j : Fin 5, spokeEdge h i ≠ chordEdge h j) ∧
    (∀ i j : Fin 5, rimEdge h i ≠ chordEdge h j) ∧
    (∀ e : RP2Edge, (∃ i, e = spokeEdge h i) ∨ (∃ i, e = rimEdge h i) ∨ (∃ i, e = chordEdge h i)) := by
  revert h; decide

private lemma spokeEdge_mem_hub (h : Fin 6) (i : Fin 5) : spokeEdge h i ∈ rp2Inc h := by
  revert h i; decide

private lemma rim_inc_cases (h : Fin 6) (i : Fin 5) (e : RP2Edge) (he : e ∈ rp2Inc (wheelRim h i)) :
    e = spokeEdge h i ∨ e = rimEdge h i ∨ e = rimEdge h (i + 1) ∨ e ∈ wheelDel h := by
  revert h i e he; decide

private lemma hub_inc_cases (h : Fin 6) (e : RP2Edge) (he : e ∈ rp2Inc h) :
    ∃ i : Fin 5, e = spokeEdge h i := by
  revert h e he; decide

private lemma wheelRim_mem_inc_all (h : Fin 6) (i : Fin 5) :
    spokeEdge h i ∈ rp2Inc (wheelRim h i) ∧
    rimEdge h i ∈ rp2Inc (wheelRim h i) ∧
    rimEdge h (i + 1) ∈ rp2Inc (wheelRim h i) := by
  revert h i; decide

private lemma mem_rp2Boundary_iff (F : Finset (Fin 6)) (e : RP2Edge) :
    e ∈ boundaryLegs rp2Inc F ↔ (e.val.1 ∈ F ∧ e.val.2 ∉ F) ∨ (e.val.1 ∉ F ∧ e.val.2 ∈ F) := by
  simp only [boundaryLegs, rp2Inc, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨u, huF, huE⟩, ⟨w, hwNot, hwE⟩⟩
    rcases huE with rfl | rfl <;> rcases hwE with h1 | h2
    · exact (hwNot (h1 ▸ huF)).elim
    · exact Or.inl ⟨huF, h2 ▸ hwNot⟩
    · exact Or.inr ⟨h1 ▸ hwNot, huF⟩
    · exact (hwNot (h2 ▸ huF)).elim
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨⟨e.val.1, h1, Or.inl rfl⟩, ⟨e.val.2, h2, Or.inr rfl⟩⟩
    · exact ⟨⟨e.val.2, h2, Or.inr rfl⟩, ⟨e.val.1, h1, Or.inl rfl⟩⟩

private lemma mem_rp2Int_iff (F : Finset (Fin 6)) (e : RP2Edge) :
    e ∈ F.biUnion rp2Inc \ boundaryLegs rp2Inc F ↔ e.val.1 ∈ F ∧ e.val.2 ∈ F := by
  rw [Finset.mem_sdiff, Finset.mem_biUnion, mem_rp2Boundary_iff]
  simp only [rp2Inc, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨u, huF, rfl | rfl⟩, hNot⟩
    · refine ⟨huF, by by_contra h2; exact hNot (Or.inl ⟨huF, h2⟩)⟩
    · refine ⟨by by_contra h1; exact hNot (Or.inr ⟨h1, huF⟩), huF⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨e.val.1, h1, Or.inl rfl⟩, by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> contradiction⟩

private lemma mem_rp2Boundary_bool (F : Finset (Fin 6)) (e : RP2Edge) :
    e ∈ boundaryLegs rp2Inc F ↔
      ((decide (e.val.1 ∈ F) && !decide (e.val.2 ∈ F)) ||
       (!decide (e.val.1 ∈ F) && decide (e.val.2 ∈ F))) = true := by
  rw [mem_rp2Boundary_iff]
  simp [Bool.or_eq_true, Bool.and_eq_true]

private lemma mem_rp2Int_bool (F : Finset (Fin 6)) (e : RP2Edge) :
    e ∈ F.biUnion rp2Inc \ boundaryLegs rp2Inc F ↔
      (decide (e.val.1 ∈ F) && decide (e.val.2 ∈ F)) = true := by
  rw [mem_rp2Int_iff]
  simp [Bool.and_eq_true]

private lemma wheelPathFace_boundary_and_int (h : Fin 6) (i : Fin 5) :
    spokeEdge h i ∈ boundaryLegs rp2Inc (wheelPathFace h i) ∧
    spokeEdge h (i + 1) ∈ boundaryLegs rp2Inc (wheelPathFace h i) ∧
    spokeEdge h (i + 2) ∈ boundaryLegs rp2Inc (wheelPathFace h i) ∧
    rimEdge h i ∈ boundaryLegs rp2Inc (wheelPathFace h i) ∧
    rimEdge h (i + 3) ∈ boundaryLegs rp2Inc (wheelPathFace h i) ∧
    rimEdge h (i + 1) ∈ (wheelPathFace h i).biUnion rp2Inc \ boundaryLegs rp2Inc (wheelPathFace h i) ∧
    rimEdge h (i + 2) ∈ (wheelPathFace h i).biUnion rp2Inc \ boundaryLegs rp2Inc (wheelPathFace h i) ∧
    ∀ e ∈ (wheelPathFace h i).biUnion rp2Inc \ boundaryLegs rp2Inc (wheelPathFace h i),
      e = rimEdge h (i + 1) ∨ e = rimEdge h (i + 2) ∨ e ∈ wheelDel h := by
  simp only [mem_rp2Boundary_bool, mem_rp2Int_bool]
  refine ⟨by revert h i; decide, by revert h i; decide, by revert h i; decide,
    by revert h i; decide, by revert h i; decide, by revert h i; decide,
    by revert h i; decide, fun e he => by revert h i e he; decide⟩

private lemma wheelStarFace_boundary_and_int (h : Fin 6) (i : Fin 5) :
    (∀ k : Fin 5, k ≠ i → k ≠ i + 2 → spokeEdge h k ∈ boundaryLegs rp2Inc (wheelStarFace h i)) ∧
    rimEdge h i ∈ boundaryLegs rp2Inc (wheelStarFace h i) ∧
    rimEdge h (i + 1) ∈ boundaryLegs rp2Inc (wheelStarFace h i) ∧
    rimEdge h (i + 2) ∈ boundaryLegs rp2Inc (wheelStarFace h i) ∧
    rimEdge h (i + 3) ∈ boundaryLegs rp2Inc (wheelStarFace h i) ∧
    spokeEdge h i ∈ (wheelStarFace h i).biUnion rp2Inc \ boundaryLegs rp2Inc (wheelStarFace h i) ∧
    spokeEdge h (i + 2) ∈ (wheelStarFace h i).biUnion rp2Inc \ boundaryLegs rp2Inc (wheelStarFace h i) ∧
    ∀ e ∈ (wheelStarFace h i).biUnion rp2Inc \ boundaryLegs rp2Inc (wheelStarFace h i),
      e = spokeEdge h i ∨ e = spokeEdge h (i + 2) ∨ e ∈ wheelDel h := by
  simp only [mem_rp2Boundary_bool, mem_rp2Int_bool]
  refine ⟨fun k hk1 hk2 => by revert h i k hk1 hk2; decide,
    by revert h i; decide, by revert h i; decide, by revert h i; decide,
    by revert h i; decide, by revert h i; decide, by revert h i; decide,
    fun e he => by revert h i e he; decide⟩

private def hubLegAssign {Dom : RP2Edge → Type} (h : Fin 6)
    (s : ∀ i : Fin 5, Dom (spokeEdge h i)) : LegAssign Dom (rp2Inc h) :=
  fun l =>
    if h0 : l.val = spokeEdge h 0 then h0 ▸ s 0
    else if h1 : l.val = spokeEdge h 1 then h1 ▸ s 1
    else if h2 : l.val = spokeEdge h 2 then h2 ▸ s 2
    else if h3 : l.val = spokeEdge h 3 then h3 ▸ s 3
    else
      have h4 : l.val = spokeEdge h 4 := by
        rcases hub_inc_cases h l.val l.2 with ⟨i, hi⟩
        fin_cases i
        · exact (h0 hi).elim
        · exact (h1 hi).elim
        · exact (h2 hi).elim
        · exact (h3 hi).elim
        · exact hi
      h4 ▸ s 4

private lemma hubLegAssign_spoke {Dom : RP2Edge → Type} (h : Fin 6)
    (s : ∀ i : Fin 5, Dom (spokeEdge h i)) (i : Fin 5) :
    hubLegAssign h s ⟨spokeEdge h i, spokeEdge_mem_hub h i⟩ = s i := by
  have hNe : ∀ a b : Fin 5, a ≠ b → spokeEdge h a ≠ spokeEdge h b :=
    fun a b hab hEq => hab ((wheel_edge_partition h).1 a b hEq)
  fin_cases i
  · change hubLegAssign h s ⟨spokeEdge h 0, _⟩ = s 0
    simp [hubLegAssign]
  · change hubLegAssign h s ⟨spokeEdge h 1, _⟩ = s 1
    simp [hubLegAssign, hNe 1 0 (by decide)]
  · change hubLegAssign h s ⟨spokeEdge h 2, _⟩ = s 2
    simp [hubLegAssign, hNe 2 0 (by decide), hNe 2 1 (by decide)]
  · change hubLegAssign h s ⟨spokeEdge h 3, _⟩ = s 3
    simp [hubLegAssign, hNe 3 0 (by decide), hNe 3 1 (by decide), hNe 3 2 (by decide)]
  · change hubLegAssign h s ⟨spokeEdge h 4, _⟩ = s 4
    simp [hubLegAssign, hNe 4 0 (by decide), hNe 4 1 (by decide), hNe 4 2 (by decide),
      hNe 4 3 (by decide)]

private def rimLegAssign {Dom : RP2Edge → Type} (h : Fin 6) (d₀ : ∀ e : RP2Edge, Dom e)
    (i : Fin 5) (sv : Dom (spokeEdge h i)) (av : Dom (rimEdge h i))
    (bv : Dom (rimEdge h (i + 1))) : LegAssign Dom (rp2Inc (wheelRim h i)) :=
  fun l =>
    if hs : l.val = spokeEdge h i then hs ▸ sv
    else if ha : l.val = rimEdge h i then ha ▸ av
    else if hb : l.val = rimEdge h (i + 1) then hb ▸ bv
    else d₀ l.val

private lemma rimLegAssign_eq_of_vals {Dom : RP2Edge → Type} (h : Fin 6)
    (d₀ : ∀ e : RP2Edge, Dom e)
    (hSing : ∀ e ∈ wheelDel h, ∀ a : Dom e, a = d₀ e)
    (i : Fin 5) (y : LegAssign Dom (rp2Inc (wheelRim h i))) :
    y = rimLegAssign h d₀ i
      (y ⟨spokeEdge h i, (wheelRim_mem_inc_all h i).1⟩)
      (y ⟨rimEdge h i, (wheelRim_mem_inc_all h i).2.1⟩)
      (y ⟨rimEdge h (i + 1), (wheelRim_mem_inc_all h i).2.2⟩) := by
  funext ⟨e, he⟩
  unfold rimLegAssign
  by_cases hs : e = spokeEdge h i
  · subst hs; simp
  · simp only [hs, ↓reduceDIte]
    by_cases ha : e = rimEdge h i
    · subst ha; simp
    · simp only [ha, ↓reduceDIte]
      by_cases hb : e = rimEdge h (i + 1)
      · subst hb; simp
      · simp only [hb, ↓reduceDIte]
        rcases rim_inc_cases h i e he with h1 | h2 | h3 | hDel
        · exact (hs h1).elim
        · exact (ha h2).elim
        · exact (hb h3).elim
        · exact hSing e hDel (y ⟨e, he⟩)

private noncomputable def wheelA {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] (h : Fin 6) (d₀ : ∀ e : RP2Edge, Dom e)
    (T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v)) (i : Fin 5) :
    (Dom (spokeEdge h i) → K) →ₗ[K]
      ((Dom (rimEdge h i) → K) →ₗ[K] (Dom (rimEdge h (i + 1)) → K)) where
  toFun x :=
    { toFun := fun u b =>
        ∑ s : Dom (spokeEdge h i), ∑ a : Dom (rimEdge h i),
          x s * u a * T (wheelRim h i) (rimLegAssign h d₀ i s a b)
      map_add' := fun u₁ u₂ => funext fun b => by
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => by ring
      map_smul' := fun c u => funext fun b => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => by ring }
  map_add' x₁ x₂ := by
    ext u b
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => by ring
  map_smul' c x := by
    ext u b
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => by ring

private lemma wheelA_single_single {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (h : Fin 6) (d₀ : ∀ e : RP2Edge, Dom e)
    (T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v)) (i : Fin 5)
    (s : Dom (spokeEdge h i)) (a : Dom (rimEdge h i)) (b : Dom (rimEdge h (i + 1))) :
    wheelA h d₀ T i (Pi.single s 1) (Pi.single a 1) b =
      T (wheelRim h i) (rimLegAssign h d₀ i s a b) := by
  simp [wheelA, Pi.single_apply]

private noncomputable def wheelH {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)] (h : Fin 6)
    (T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v)) :
    HubTensor K (fun i : Fin 5 => Dom (spokeEdge h i) → K) where
  toFun φ :=
    ∑ s : (∀ i : Fin 5, Dom (spokeEdge h i)),
      T h (hubLegAssign h s) * ∏ i : Fin 5, φ i (Pi.single (s i) 1)
  map_update_add' φ i ψ₁ ψ₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_add]; congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hRest : ∀ ψ : Module.Dual K (Dom (spokeEdge h i) → K),
        ∏ j ∈ Finset.univ.erase i, (Function.update φ i ψ j) (Pi.single (s j) 1) =
        ∏ j ∈ Finset.univ.erase i, φ j (Pi.single (s j) 1) := fun ψ =>
      Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [Function.update_self, Function.update_self, Function.update_self,
      hRest, hRest, hRest, LinearMap.add_apply, add_mul]
  map_update_smul' φ i c ψ := by
    rw [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hRest : ∀ α : Module.Dual K (Dom (spokeEdge h i) → K),
        ∏ j ∈ Finset.univ.erase i, (Function.update φ i α j) (Pi.single (s j) 1) =
        ∏ j ∈ Finset.univ.erase i, φ j (Pi.single (s j) 1) := fun α =>
      Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [Function.update_self, Function.update_self, hRest, hRest, LinearMap.smul_apply, smul_eq_mul]
    simp only [RingHom.id_apply]; ring

private lemma trace_pi_fun {K α : Type} [Field K] [Fintype α] [DecidableEq α]
    (f : (α → K) →ₗ[K] (α → K)) :
    LinearMap.trace K (α → K) f = ∑ a : α, f (Pi.single a 1) a := by
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K α) f]
  simp [Matrix.trace]

private lemma rimMonodromy_wheelA_single {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (h : Fin 6) (d₀ : ∀ e : RP2Edge, Dom e)
    (T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v))
    (s : ∀ i : Fin 5, Dom (spokeEdge h i)) (a : Dom (rimEdge h 0)) (b : Dom (rimEdge h 0)) :
    rimMonodromy (wheelA h d₀ T) (fun i => Pi.single (s i) 1) (Pi.single a 1) b =
      ∑ u1 : Dom (rimEdge h 1), ∑ u2 : Dom (rimEdge h 2),
        ∑ u3 : Dom (rimEdge h 3), ∑ u4 : Dom (rimEdge h 4),
          T (wheelRim h 0) (rimLegAssign h d₀ 0 (s 0) a u1) *
          T (wheelRim h 1) (rimLegAssign h d₀ 1 (s 1) u1 u2) *
          T (wheelRim h 2) (rimLegAssign h d₀ 2 (s 2) u2 u3) *
          T (wheelRim h 3) (rimLegAssign h d₀ 3 (s 3) u3 u4) *
          T (wheelRim h 4) (rimLegAssign h d₀ 4 (s 4) u4 b) := by
  have hStep : ∀ (i : Fin 5) (u : Dom (rimEdge h i) → K) (c : Dom (rimEdge h (i + 1))),
      wheelA h d₀ T i (Pi.single (s i) 1) u c =
        ∑ v : Dom (rimEdge h i), u v * T (wheelRim h i) (rimLegAssign h d₀ i (s i) v c) := by
    intro i u c; simp [wheelA, Pi.single_apply]
  unfold rimMonodromy
  simp only [LinearMap.comp_apply, hStep, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
  conv_lhs => arg 2; ext u4; arg 2; ext u3; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext u4; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u1 _ => ?_
  conv_lhs => arg 2; ext u4; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u2 _ => ?_
  rw [Finset.sum_comm]

private lemma eq_rec_indexed {Dom : RP2Edge → Type} {f : Fin 5 → RP2Edge}
    (hf : ∀ a b : Fin 5, f a = f b → a = b) (v : ∀ i : Fin 5, Dom (f i))
    {i j : Fin 5} (hEq : f i = f j) : hEq ▸ v j = v i := by
  have hij : i = j := hf i j hEq; subst hij; rfl

private lemma eq_rec_leg {Dom : RP2Edge → Type} {S : Finset RP2Edge}
    (w : LegAssign Dom S) {e₁ e₂ : RP2Edge} (he₁ : e₁ ∈ S) (he₂ : e₂ ∈ S)
    (hEq : e₁ = e₂) : (hEq ▸ (w ⟨e₂, he₂⟩ : Dom e₂) : Dom e₁) = w ⟨e₁, he₁⟩ := by
  subst hEq; rfl

/-- Equivalence between global wire assignments on `K₆` (with `wheelDel h` singleton) and
`(spokes, rim)` pairs. -/
private noncomputable def fullWheelAssignEquiv {Dom : RP2Edge → Type} (h : Fin 6)
    (d₀ : ∀ e : RP2Edge, Dom e) (hSing : ∀ e ∈ wheelDel h, ∀ a : Dom e, a = d₀ e) :
    ((∀ i : Fin 5, Dom (spokeEdge h i)) × (∀ i : Fin 5, Dom (rimEdge h i))) ≃
      LegAssign Dom ((Finset.univ : Finset (Fin 6)).biUnion rp2Inc \ ∅) := by
  classical
  have hCov : ∀ e : RP2Edge, e ∈ (Finset.univ : Finset (Fin 6)).biUnion rp2Inc \ ∅ := fun e =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val.1, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl rfl⟩⟩, Finset.notMem_empty e⟩
  let toF : ((∀ i, Dom (spokeEdge h i)) × (∀ i, Dom (rimEdge h i))) →
      LegAssign Dom ((Finset.univ : Finset (Fin 6)).biUnion rp2Inc \ ∅) := fun ⟨s, u⟩ l =>
    if hs : ∃ i : Fin 5, l.val = spokeEdge h i then (Classical.choose_spec hs) ▸ s (Classical.choose hs)
    else if hr : ∃ i : Fin 5, l.val = rimEdge h i then (Classical.choose_spec hr) ▸ u (Classical.choose hr)
    else d₀ l.val
  let invF : LegAssign Dom ((Finset.univ : Finset (Fin 6)).biUnion rp2Inc \ ∅) →
      ((∀ i, Dom (spokeEdge h i)) × (∀ i, Dom (rimEdge h i))) := fun w =>
    (fun i => w ⟨spokeEdge h i, hCov _⟩, fun i => w ⟨rimEdge h i, hCov _⟩)
  have hPart := wheel_edge_partition h
  refine ⟨toF, invF, ?_, ?_⟩
  · rintro ⟨s, u⟩
    ext i
    · dsimp only [invF, toF]
      have hex : ∃ j : Fin 5, spokeEdge h i = spokeEdge h j := ⟨i, rfl⟩
      simp only [hex, ↓reduceDIte]
      exact eq_rec_indexed hPart.1 s (Classical.choose_spec hex)
    · dsimp only [invF, toF]
      have hNotS : ¬ ∃ j : Fin 5, rimEdge h i = spokeEdge h j := fun ⟨j, hj⟩ => hPart.2.2.2.1 j i hj.symm
      have hex : ∃ j : Fin 5, rimEdge h i = rimEdge h j := ⟨i, rfl⟩
      simp only [hNotS, hex, ↓reduceDIte]
      exact eq_rec_indexed hPart.2.1 u (Classical.choose_spec hex)
  · intro w; funext ⟨e, he⟩; dsimp only [toF, invF]
    by_cases hs : ∃ i : Fin 5, e = spokeEdge h i
    · simp only [hs, ↓reduceDIte]
      exact eq_rec_leg w he (hCov _) (Classical.choose_spec hs)
    · simp only [hs, ↓reduceDIte]
      by_cases hr : ∃ i : Fin 5, e = rimEdge h i
      · simp only [hr, ↓reduceDIte]
        exact eq_rec_leg w he (hCov _) (Classical.choose_spec hr)
      · simp only [hr, ↓reduceDIte]
        rcases hPart.2.2.2.2.2.2 e with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
        · exact (hs ⟨i, hi⟩).elim
        · exact (hr ⟨i, hi⟩).elim
        · exact (hSing e (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩) (w ⟨e, he⟩)).symm

private lemma evalHub_wheelH_rimFunc {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (h : Fin 6) (d₀ : ∀ e : RP2Edge, Dom e)
    (hSing : ∀ e ∈ wheelDel h, ∀ a : Dom e, a = d₀ e)
    (T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v)) :
    evalHub (wheelH h T) (rimFunc (wheelA h d₀ T)) =
      evalFullTNK rp2Inc T ∅ emptyLegAssign := by
  rw [evalHub_eq_withBasis (fun i => Pi.basisFun K (Dom (spokeEdge h i)))]
  unfold evalHubWithBasis
  have hHVal : ∀ s : (∀ i : Fin 5, Dom (spokeEdge h i)),
      wheelH h T (fun i => (Pi.basisFun K (Dom (spokeEdge h i))).coord (s i)) =
        T h (hubLegAssign h s) := by
    intro s
    change (∑ s' : (∀ i : Fin 5, Dom (spokeEdge h i)),
      T h (hubLegAssign h s') *
        ∏ i : Fin 5, (Pi.basisFun K (Dom (spokeEdge h i))).coord (s i) (Pi.single (s' i) 1)) =
      T h (hubLegAssign h s)
    rw [Finset.sum_eq_single s]
    · simp [Pi.basisFun_repr]
    · intro s' _ hNe
      have hEx : ∃ i, s' i ≠ s i := by
        by_contra hAll; push Not at hAll; exact hNe (funext hAll)
      rcases hEx with ⟨i, hi⟩
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
      simp [Pi.basisFun_repr, Ne.symm hi]
    · intro hNot; exact (hNot (Finset.mem_univ s)).elim
  simp_rw [hHVal]
  have hRimVal : ∀ s : (∀ i : Fin 5, Dom (spokeEdge h i)),
      rimFunc (wheelA h d₀ T) (fun i => Pi.basisFun K (Dom (spokeEdge h i)) (s i)) =
        ∑ u : (∀ i : Fin 5, Dom (rimEdge h i)),
          ∏ i : Fin 5, T (wheelRim h i) (rimLegAssign h d₀ i (s i) (u i) (u (i + 1))) := by
    intro s
    have hArg : (fun i : Fin 5 => Pi.basisFun K (Dom (spokeEdge h i)) (s i)) =
        (fun i : Fin 5 => Pi.single (s i) (1 : K)) :=
      funext fun i => Pi.basisFun_apply K (Dom (spokeEdge h i)) (s i)
    rw [hArg]
    change LinearMap.trace K (Dom (rimEdge h 0) → K)
      (rimMonodromy (wheelA h d₀ T) (fun i => Pi.single (s i) 1)) = _
    rw [trace_pi_fun]
    simp_rw [rimMonodromy_wheelA_single]
    let eU : (Dom (rimEdge h 0) × Dom (rimEdge h 1) × Dom (rimEdge h 2) ×
        Dom (rimEdge h 3) × Dom (rimEdge h 4)) ≃ (∀ i : Fin 5, Dom (rimEdge h i)) :=
      { toFun := fun ⟨u0, u1, u2, u3, u4⟩ i => match i with
          | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | 4 => u4
        invFun := fun u => (u 0, u 1, u 2, u 3, u 4)
        left_inv := fun ⟨_, _, _, _, _⟩ => rfl
        right_inv := fun u => funext fun i => by fin_cases i <;> rfl }
    rw [← Equiv.sum_comp eU]
    simp only [Fintype.sum_prod_type, Fin.prod_univ_five, eU, Equiv.coe_fn_mk]
    refine Finset.sum_congr rfl fun u0 _ => Finset.sum_congr rfl fun u1 _ =>
      Finset.sum_congr rfl fun u2 _ => Finset.sum_congr rfl fun u3 _ =>
        Finset.sum_congr rfl fun u4 _ => by rfl
  simp_rw [hRimVal, Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  unfold evalFullTNK evalSubTNK
  rw [← Equiv.sum_comp (fullWheelAssignEquiv h d₀ hSing)]
  refine Finset.sum_congr rfl fun ⟨s, u⟩ _ => ?_
  have hExRim : ∀ v : Fin 6, v ≠ h → ∃ i : Fin 5, wheelRim h i = v := fun v hv =>
    (by decide : ∀ a b : Fin 6, b ≠ a → ∃ i : Fin 5, wheelRim a i = b) h v hv
  let eV : Option (Fin 5) ≃ (Finset.univ : Finset (Fin 6)) :=
    { toFun := fun o => match o with
        | none => ⟨h, Finset.mem_univ h⟩
        | some i => ⟨wheelRim h i, Finset.mem_univ _⟩
      invFun := fun v =>
        if hv : v.val = h then none
        else some (Classical.choose (hExRim v.val hv))
      left_inv := fun o => by
        cases o with
        | none => simp
        | some i =>
          simp only [wheelRim_ne_hub h i, ↓reduceDIte]
          congr 1
          exact wheelRim_inj h _ i (Classical.choose_spec (hExRim (wheelRim h i) (wheelRim_ne_hub h i)))
      right_inv := fun ⟨v, _⟩ => by
        by_cases hv : v = h
        · subst hv; simp
        · simp only [hv, ↓reduceDIte]
          exact Subtype.ext (Classical.choose_spec (hExRim v hv)) }
  rw [← Equiv.prod_comp eV, Fintype.prod_option]
  congr 1
  · congr 1
    funext l
    simp only [Finset.notMem_empty, ↓reduceDIte, eV, Equiv.coe_fn_mk]
    rcases hub_inc_cases h l.val l.2 with ⟨i, hi⟩
    cases l with | mk e he =>
    dsimp only at hi; subst hi
    rw [hubLegAssign_spoke]
    change _ = (fullWheelAssignEquiv h d₀ hSing (s, u)) ⟨spokeEdge h i, _⟩
    have hInv := (fullWheelAssignEquiv h d₀ hSing).left_inv (s, u)
    exact (congrFun (congrArg Prod.fst hInv) i).symm
  · refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    simp only [Finset.notMem_empty, ↓reduceDIte, eV, Equiv.coe_fn_mk]
    symm
    have hEq := rimLegAssign_eq_of_vals h d₀ hSing i (fun l =>
      fullWheelAssignEquiv h d₀ hSing (s, u)
        ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨wheelRim h i, Finset.mem_univ _, l.2⟩,
          Finset.notMem_empty l.val⟩⟩)
    have hInv := (fullWheelAssignEquiv h d₀ hSing).left_inv (s, u)
    have hS : (fullWheelAssignEquiv h d₀ hSing (s, u)) ⟨spokeEdge h i, _⟩ = s i :=
      congrFun (congrArg Prod.fst hInv) i
    have hR0 : (fullWheelAssignEquiv h d₀ hSing (s, u)) ⟨rimEdge h i, _⟩ = u i :=
      congrFun (congrArg Prod.snd hInv) i
    have hR1 : (fullWheelAssignEquiv h d₀ hSing (s, u)) ⟨rimEdge h (i + 1), _⟩ = u (i + 1) :=
      congrFun (congrArg Prod.snd hInv) (i + 1)
    simpa [hS, hR0, hR1] using hEq

/-- Agreement on the 5 rim-triple faces of `rp2Prem` forces equal `rimProd3` for `wheelA`. -/
private lemma wheelA_rimProd3_eq {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (h : Fin 6) (d₀ : ∀ e : RP2Edge, Dom e)
    (hSing : ∀ e ∈ wheelDel h, ∀ a : Dom e, a = d₀ e)
    (T₀ T₁ : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v))
    (hPrem : ∀ p ∈ rp2Prem, evalSubTNK rp2Inc T₀ p.1 p.2 = evalSubTNK rp2Inc T₁ p.1 p.2) :
    ∀ i x₀ x₁ x₂, rimProd3 (wheelA h d₀ T₀) i x₀ x₁ x₂ = rimProd3 (wheelA h d₀ T₁) i x₀ x₁ x₂ := by
  intro i
  -- Check equality on standard basis vectors `(Pi.single s₀ 1, Pi.single s₁ 1, Pi.single s₂ 1)` and `Pi.single a 1`.
  have hEntry : ∀ (s₀ : Dom (spokeEdge h i)) (s₁ : Dom (spokeEdge h (i + 1)))
      (s₂ : Dom (spokeEdge h (i + 2))) (a : Dom (rimEdge h i)) (b : Dom (rimEdge h (i + 3))),
      rimProd3 (wheelA h d₀ T₀) i (Pi.single s₀ 1) (Pi.single s₁ 1) (Pi.single s₂ 1) (Pi.single a 1) b =
      rimProd3 (wheelA h d₀ T₁) i (Pi.single s₀ 1) (Pi.single s₁ 1) (Pi.single s₂ 1) (Pi.single a 1) b := by
    intro s₀ s₁ s₂ a b
    let F := wheelPathFace h i
    let B := boundaryLegs rp2Inc F
    have hFEq : evalSubTNK rp2Inc T₀ F B = evalSubTNK rp2Inc T₁ F B :=
      hPrem (F, B) (Finset.mem_image.mpr ⟨F, (wheelLive_structure h).2.2.2.1 i, rfl⟩)
    let xB : LegAssign Dom B := fun l =>
      if h0 : l.val = spokeEdge h i then h0 ▸ s₀
      else if h1 : l.val = spokeEdge h (i + 1) then h1 ▸ s₁
      else if h2 : l.val = spokeEdge h (i + 2) then h2 ▸ s₂
      else if ha : l.val = rimEdge h i then ha ▸ a
      else if hb : l.val = rimEdge h (i + 3) then hb ▸ b
      else d₀ l.val
    have hEval : ∀ T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v),
        rimProd3 (wheelA h d₀ T) i (Pi.single s₀ 1) (Pi.single s₁ 1) (Pi.single s₂ 1) (Pi.single a 1) b =
          evalSubTNK rp2Inc T F B xB := by
      intro T
      have hBnd := wheelPathFace_boundary_and_int h i
      have hPart := wheel_edge_partition h
      have hNeS01 : spokeEdge h i ≠ spokeEdge h (i + 1) := fun hEq =>
        (by decide : ∀ k : Fin 5, k ≠ k + 1) i (hPart.1 _ _ hEq)
      have hNeS02 : spokeEdge h i ≠ spokeEdge h (i + 2) := fun hEq =>
        (by decide : ∀ k : Fin 5, k ≠ k + 2) i (hPart.1 _ _ hEq)
      have hNeS12 : spokeEdge h (i + 1) ≠ spokeEdge h (i + 2) := fun hEq =>
        (by decide : ∀ k : Fin 5, k + 1 ≠ k + 2) i (hPart.1 _ _ hEq)
      have hNeR03 : rimEdge h i ≠ rimEdge h (i + 3) := fun hEq =>
        (by decide : ∀ k : Fin 5, k ≠ k + 3) i (hPart.2.1 _ _ hEq)
      have hNeR12 : rimEdge h (i + 1) ≠ rimEdge h (i + 2) := fun hEq =>
        (by decide : ∀ k : Fin 5, k + 1 ≠ k + 2) i (hPart.2.1 _ _ hEq)
      let eInt : (Dom (rimEdge h (i + 1)) × Dom (rimEdge h (i + 2))) ≃
          LegAssign Dom (F.biUnion rp2Inc \ B) :=
        { toFun := fun ⟨u1, u2⟩ l =>
            if h1 : l.val = rimEdge h (i + 1) then h1 ▸ u1
            else if h2 : l.val = rimEdge h (i + 2) then h2 ▸ u2
            else d₀ l.val
          invFun := fun w => (w ⟨rimEdge h (i + 1), hBnd.2.2.2.2.2.1⟩,
            w ⟨rimEdge h (i + 2), hBnd.2.2.2.2.2.2.1⟩)
          left_inv := fun ⟨u1, u2⟩ => by
            ext <;> simp [hNeR12.symm]
          right_inv := fun w => funext fun ⟨e, he⟩ => by
            by_cases h1 : e = rimEdge h (i + 1)
            · subst h1; simp
            · simp only [h1, ↓reduceDIte]
              by_cases h2 : e = rimEdge h (i + 2)
              · subst h2; simp
              · simp only [h2, ↓reduceDIte]
                rcases hBnd.2.2.2.2.2.2.2 e he with he1 | he2 | hDel
                · exact (h1 he1).elim
                · exact (h2 he2).elim
                · exact (hSing e hDel (w ⟨e, he⟩)).symm }
      unfold evalSubTNK
      rw [← Equiv.sum_comp eInt, Fintype.sum_prod_type]
      have hCastB : ∀ (p q : Fin 5) (hEq : p = q) (f : Dom (rimEdge h p) → K)
          (c : Dom (rimEdge h q)),
          (eqLinEquiv (K := K) (U := fun k => Dom (rimEdge h k) → K) hEq).toLinearMap f c =
            f (hEq.symm ▸ c) := by
        intro p q hEq f c; subst hEq; rfl
      have hLHS : rimProd3 (wheelA h d₀ T) i (Pi.single s₀ 1) (Pi.single s₁ 1) (Pi.single s₂ 1)
          (Pi.single a 1) b =
          ∑ u1 : Dom (rimEdge h (i + 1)), ∑ u2 : Dom (rimEdge h (i + 2)),
            T (wheelRim h i) (rimLegAssign h d₀ i s₀ a u1) *
            T (wheelRim h (i + 1)) (rimLegAssign h d₀ (i + 1) s₁ u1
              ((by abel : (i + 1) + 1 = i + 2).symm ▸ u2)) *
            T (wheelRim h (i + 2)) (rimLegAssign h d₀ (i + 2) s₂ u2
              ((by abel : (i + 2) + 1 = i + 3).symm ▸ b)) := by
        unfold rimProd3
        have hSt : ∀ (k : Fin 5) (sk : Dom (spokeEdge h k)) (u : Dom (rimEdge h k) → K)
            (c : Dom (rimEdge h (k + 1))),
            wheelA h d₀ T k (Pi.single sk 1) u c =
              ∑ v : Dom (rimEdge h k), u v * T (wheelRim h k) (rimLegAssign h d₀ k sk v c) := by
          intro k sk u c; simp [wheelA, Pi.single_apply]
        simp only [LinearMap.comp_apply, hCastB, hSt, Pi.single_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hLHS]
      refine Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun u2 _ => ?_
      have hRimNe10 : wheelRim h (i + 1) ≠ wheelRim h i := fun hE =>
        (by decide : ∀ m : Fin 5, m + 1 ≠ m) i (wheelRim_inj h _ _ hE)
      have hRimNe20 : wheelRim h (i + 2) ≠ wheelRim h i := fun hE =>
        (by decide : ∀ m : Fin 5, m + 2 ≠ m) i (wheelRim_inj h _ _ hE)
      have hRimNe21 : wheelRim h (i + 2) ≠ wheelRim h (i + 1) := fun hE =>
        (by decide : ∀ m : Fin 5, m + 2 ≠ m + 1) i (wheelRim_inj h _ _ hE)
      let eF : Fin 3 ≃ F :=
        { toFun := fun k => match k with
            | 0 => ⟨wheelRim h i, by simp [F, wheelPathFace]⟩
            | 1 => ⟨wheelRim h (i + 1), by simp [F, wheelPathFace]⟩
            | 2 => ⟨wheelRim h (i + 2), by simp [F, wheelPathFace]⟩
          invFun := fun v =>
            if v.val = wheelRim h i then 0
            else if v.val = wheelRim h (i + 1) then 1 else 2
          left_inv := fun k => by
            fin_cases k
            · simp
            · simp [hRimNe10]
            · simp [hRimNe20, hRimNe21]
          right_inv := fun ⟨v, hv⟩ => by
            simp only [F, wheelPathFace, Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl
            · simp
            · simp [hRimNe10]
            · simp [hRimNe20, hRimNe21] }
      rw [← Equiv.prod_comp eF, Fin.prod_univ_three]
      have hNotB1 : rimEdge h (i + 1) ∉ B := (Finset.mem_sdiff.mp hBnd.2.2.2.2.2.1).2
      have hNotB2 : rimEdge h (i + 2) ∉ B := (Finset.mem_sdiff.mp hBnd.2.2.2.2.2.2.1).2
      have hCastE : ∀ (j : Fin 5) (hj : j = i + 2)
          (hMem : rimEdge h j ∈ F.biUnion rp2Inc \ B),
          eInt (u1, u2) ⟨rimEdge h j, hMem⟩ = (hj.symm ▸ (u2 : Dom (rimEdge h (i + 2))) : Dom (rimEdge h j)) := by
        intro j hj hMem; subst hj; simp [eInt, hNeR12.symm]
      have hRimNeSpoke : ∀ a b : Fin 5, rimEdge h a ≠ spokeEdge h b :=
        fun a b => (hPart.2.2.2.1 b a).symm
      have hCastB3 : ∀ (j : Fin 5) (hj : j = i + 3) (hInB : rimEdge h j ∈ B),
          xB ⟨rimEdge h j, hInB⟩ = (hj.symm ▸ (b : Dom (rimEdge h (i + 3))) : Dom (rimEdge h j)) := by
        intro j hj hInB; subst hj; simp [xB, hRimNeSpoke, hNeR03.symm]
      have hB0 : spokeEdge h i ∈ B := hBnd.1
      have hB1 : spokeEdge h (i + 1) ∈ B := hBnd.2.1
      have hB2 : spokeEdge h (i + 2) ∈ B := hBnd.2.2.1
      have hBR0 : rimEdge h i ∈ B := hBnd.2.2.2.1
      congr 1
      · congr 1
        · congr 1; symm
          refine (rimLegAssign_eq_of_vals h d₀ hSing i _).trans ?_
          congr 1
          · simp [hB0, xB]
          · simp [hBR0, xB, hRimNeSpoke]
          · simp [hNotB1, eInt]
        · congr 1; symm
          refine (rimLegAssign_eq_of_vals h d₀ hSing (i + 1) _).trans ?_
          congr 1
          · simp [hB1, xB, hNeS01.symm]
          · simp [hNotB1, eInt]
          · have hNotB11 : rimEdge h ((i + 1) + 1) ∉ B := by
              rw [show (i + 1) + 1 = i + 2 by abel]; exact hNotB2
            simp only [hNotB11, ↓reduceDIte]
            exact hCastE ((i + 1) + 1) (by abel) _
      · congr 1; symm
        refine (rimLegAssign_eq_of_vals h d₀ hSing (i + 2) _).trans ?_
        congr 1
        · simp [hB2, xB, hNeS02.symm, hNeS12.symm]
        · simp [hNotB2, eInt, hNeR12.symm]
        · have hInB21 : rimEdge h ((i + 2) + 1) ∈ B := by
            rw [show (i + 2) + 1 = i + 3 by abel]; exact hBnd.2.2.2.2.1
          simp only [hInB21, ↓reduceDIte]
          exact hCastB3 ((i + 2) + 1) (by abel) hInB21
    rw [hEval T₀, hEval T₁, congrFun hFEq xB]
  -- Extend from basis vectors to arbitrary `x₀, x₁, x₂, u` by linearity.
  intro x₀ x₁ x₂
  refine LinearMap.ext fun u => funext fun b => ?_
  have hExp : ∀ {α : Type} [Fintype α] [DecidableEq α] (v : α → K),
      v = ∑ a : α, v a • Pi.single a 1 := fun v => funext fun a => by
    simp [Pi.single_apply]
  rw [hExp x₀, hExp x₁, hExp x₂, hExp u]
  have hLinExact : ∀ (A : ∀ k : Fin 5, (Dom (spokeEdge h k) → K) →ₗ[K]
      ((Dom (rimEdge h k) → K) →ₗ[K] (Dom (rimEdge h (k + 1)) → K))),
      rimProd3 A i (∑ s₀, x₀ s₀ • Pi.single s₀ 1) (∑ s₁, x₁ s₁ • Pi.single s₁ 1)
        (∑ s₂, x₂ s₂ • Pi.single s₂ 1) (∑ a, u a • Pi.single a 1) b =
      ∑ a, u a * ∑ s₀, x₀ s₀ * ∑ s₁, x₁ s₁ * ∑ s₂, x₂ s₂ *
        rimProd3 A i (Pi.single s₀ 1) (Pi.single s₁ 1) (Pi.single s₂ 1) (Pi.single a 1) b := by
    intro A
    simp only [rimProd3, map_sum, map_smul, LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hLinExact (wheelA h d₀ T₀), hLinExact (wheelA h d₀ T₁)]
  refine Finset.sum_congr rfl fun a _ => congrArg (u a * ·) <|
    Finset.sum_congr rfl fun s₀ _ => congrArg (x₀ s₀ * ·) <|
      Finset.sum_congr rfl fun s₁ _ => congrArg (x₁ s₁ * ·) <|
        Finset.sum_congr rfl fun s₂ _ => congrArg (x₂ s₂ * ·) (hEntry s₀ s₁ s₂ a b)

/-- Dual-space spanning identity on `(α → K) →ₗ[K] (β → K)`. -/
private noncomputable def singleLinMap {K α β : Type} [Field K] [DecidableEq α] [DecidableEq β]
    (a : α) (b : β) : (α → K) →ₗ[K] (β → K) where
  toFun u := u a • Pi.single b 1
  map_add' u v := funext fun y => by simp [Pi.smul_apply, add_mul]
  map_smul' c u := funext fun y => by simp [Pi.smul_apply, mul_assoc]

private def evalEntryDual {K α β : Type} [Field K] [DecidableEq α] (a : α) (b : β) :
    Module.Dual K ((α → K) →ₗ[K] (β → K)) where
  toFun f := f (Pi.single a 1) b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma dual_linMap_eq_sum {K α β : Type} [Field K] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (ψ : Module.Dual K ((α → K) →ₗ[K] (β → K))) :
    ψ = ∑ p : α × β, ψ (singleLinMap p.1 p.2) • evalEntryDual p.1 p.2 := by
  refine LinearMap.ext fun f => ?_
  have hf : f = ∑ p : α × β, f (Pi.single p.1 1) p.2 • singleLinMap p.1 p.2 := by
    refine LinearMap.ext fun u => funext fun y => ?_
    have hu : u = ∑ a : α, u a • Pi.single a 1 := funext fun a => by simp [Pi.single_apply]
    conv_lhs => rw [hu]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      LinearMap.sum_apply, LinearMap.smul_apply, singleLinMap, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.single_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun a _ => by ring
  conv_lhs => rw [hf]
  simp [evalEntryDual, mul_comm]

private lemma dual_piFun_eq_sum {K α : Type} [Field K] [Fintype α] [DecidableEq α]
    (ψ : Module.Dual K (α → K)) :
    ψ = ∑ a : α, ψ (Pi.single a 1) • (LinearMap.proj a : Module.Dual K (α → K)) := by
  refine LinearMap.ext fun u => ?_
  have hu : u = ∑ a : α, u a • Pi.single a 1 := funext fun a => by simp [Pi.single_apply]
  conv_lhs => rw [hu]
  simp [mul_comm]

private def starDualAux {K α β γ : Type} [Field K] [DecidableEq α] [DecidableEq β]
    (b : Bool) : condType b (α × β) γ →
      Module.Dual K (condType b ((α → K) →ₗ[K] (β → K)) (γ → K)) :=
  match b with
  | true => fun p => evalEntryDual p.1 p.2
  | false => fun c => LinearMap.proj c

private noncomputable def starCoeffAux {K α β γ : Type} [Field K] [DecidableEq α]
    [DecidableEq β] [DecidableEq γ] (b : Bool) :
    Module.Dual K (condType b ((α → K) →ₗ[K] (β → K)) (γ → K)) →
      condType b (α × β) γ → K :=
  match b with
  | true => fun ψ p => ψ (singleLinMap p.1 p.2)
  | false => fun ψ c => ψ (Pi.single c 1)

private instance instFintypeCondType (b : Bool) (A B : Type) [hA : Fintype A] [hB : Fintype B] :
    Fintype (condType b A B) :=
  match b with | true => hA | false => hB

private lemma starDualAux_span {K α β γ : Type} [Field K]
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (b : Bool) (ψ : Module.Dual K (condType b ((α → K) →ₗ[K] (β → K)) (γ → K))) :
    ψ = ∑ t : condType b (α × β) γ, starCoeffAux b ψ t • starDualAux b t := by
  cases b
  · exact dual_piFun_eq_sum ψ
  · exact dual_linMap_eq_sum ψ

private def castCondTrue {b : Bool} (hb : b = true) {A B : Type} (x : condType b A B) : A := by
  subst hb; exact x

private def castCondFalse {b : Bool} (hb : b = false) {A B : Type} (x : condType b A B) : B := by
  subst hb; exact x

private lemma starDualAux_comp_true {K α β γ : Type} [Field K]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {b : Bool} (hb : b = true) (f : (γ → K) →ₗ[K] ((α → K) →ₗ[K] (β → K)))
    (t : condType b (α × β) γ) (s : γ) :
    ((starDualAux (K := K) b t).comp (starFactorMapAux b f)) (Pi.single s 1) =
      f (Pi.single s 1) (Pi.single (castCondTrue hb t).1 1) (castCondTrue hb t).2 := by
  subst hb; rfl

private lemma starDualAux_comp_false {K α β γ : Type} [Field K]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {b : Bool} (hb : b = false) (f : (γ → K) →ₗ[K] ((α → K) →ₗ[K] (β → K)))
    (t : condType b (α × β) γ) (s : γ) :
    ((starDualAux (K := K) b t).comp (starFactorMapAux b f)) (Pi.single s 1) =
      if s = castCondFalse hb t then 1 else 0 := by
  subst hb
  change ((LinearMap.proj (R := K) t).comp LinearMap.id) (Pi.single s (1 : K) : γ → K) =
    if s = t then 1 else 0
  simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.proj_apply, Pi.single_apply]
  by_cases h : s = t
  · simp [h]
  · simp [h, Ne.symm h]

/-- Agreement on the 5 hub-star faces of `rp2Prem` forces equal `starObs` for `(wheelA, wheelH)`. -/
private lemma wheelA_starObs_eq {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (h : Fin 6) (d₀ : ∀ e : RP2Edge, Dom e)
    (hSing : ∀ e ∈ wheelDel h, ∀ a : Dom e, a = d₀ e)
    (T₀ T₁ : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v))
    (hPrem : ∀ p ∈ rp2Prem, evalSubTNK rp2Inc T₀ p.1 p.2 = evalSubTNK rp2Inc T₁ p.1 p.2) :
    ∀ i : Fin 5, starObs (wheelA h d₀ T₀) (wheelH h T₀) i =
      starObs (wheelA h d₀ T₁) (wheelH h T₁) i := by
  intro i
  let StarIdx (k : Fin 5) : Type :=
    condType (starHit i k) (Dom (rimEdge h k) × Dom (rimEdge h (k + 1))) (Dom (spokeEdge h k))
  let starDual (k : Fin 5) (tk : StarIdx k) :
      Module.Dual K (StarCod K (fun j => Dom (rimEdge h j) → K) (fun j => Dom (spokeEdge h j) → K) i k) :=
    starDualAux (K := K) (starHit i k) tk
  ext φ
  have hFun : φ = fun k => ∑ t : StarIdx k, starCoeffAux (starHit i k) (φ k) t • starDual k t :=
    funext fun k => starDualAux_span (starHit i k) (φ k)
  rw [hFun, (starObs (wheelA h d₀ T₀) (wheelH h T₀) i).map_sum,
    (starObs (wheelA h d₀ T₁) (wheelH h T₁) i).map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [(starObs (wheelA h d₀ T₀) (wheelH h T₀) i).map_smul_univ,
    (starObs (wheelA h d₀ T₁) (wheelH h T₁) i).map_smul_univ]
  congr 1
  -- Evaluate both sides on basis dual functionals `fun k => starDual k (t k)` and match `evalSubTNK`!
  let F := wheelStarFace h i
  let B := boundaryLegs rp2Inc F
  have hFEq : evalSubTNK rp2Inc T₀ F B = evalSubTNK rp2Inc T₁ F B :=
    hPrem (F, B) (Finset.mem_image.mpr ⟨F, (wheelLive_structure h).2.2.2.2.1 i, rfl⟩)
  have hHitI : starHit i i = true := by fin_cases i <;> decide
  have hHitI2 : starHit i (i + 2) = true := by fin_cases i <;> decide
  have hHitOther : ∀ k : Fin 5, k ≠ i → k ≠ i + 2 → starHit i k = false := by
    intro k h1 h2; unfold starHit; simp [h1, h2]
  have hPart := wheel_edge_partition h
  have hBnd := wheelStarFace_boundary_and_int h i
  let pI : Dom (rimEdge h i) × Dom (rimEdge h (i + 1)) := castCondTrue hHitI (t i)
  let pI2 : Dom (rimEdge h (i + 2)) × Dom (rimEdge h ((i + 2) + 1)) := castCondTrue hHitI2 (t (i + 2))
  let sOther (k : Fin 5) (hk : starHit i k = false) : Dom (spokeEdge h k) := castCondFalse hk (t k)
  let xB : LegAssign Dom B := fun l =>
    if hs : ∃ k : Fin 5, starHit i k = false ∧ l.val = spokeEdge h k then
      (Classical.choose_spec hs).2 ▸ sOther (Classical.choose hs) (Classical.choose_spec hs).1
    else if ha : l.val = rimEdge h i then ha ▸ pI.1
    else if hb : l.val = rimEdge h (i + 1) then hb ▸ pI.2
    else if hc : l.val = rimEdge h (i + 2) then hc ▸ pI2.1
    else if hd : l.val = rimEdge h ((i + 2) + 1) then hd ▸ pI2.2
    else d₀ l.val
  have hEval : ∀ T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v),
      starObs (wheelA h d₀ T) (wheelH h T) i (fun k => starDual k (t k)) =
        evalSubTNK rp2Inc T F B xB := by
    intro T
    have hNeS : spokeEdge h i ≠ spokeEdge h (i + 2) := fun hE =>
      (by decide : ∀ k : Fin 5, k ≠ k + 2) i (hPart.1 _ _ hE)
    let eInt : (Dom (spokeEdge h i) × Dom (spokeEdge h (i + 2))) ≃
        LegAssign Dom (F.biUnion rp2Inc \ B) :=
      { toFun := fun ⟨si, si2⟩ l =>
          if h1 : l.val = spokeEdge h i then h1 ▸ si
          else if h2 : l.val = spokeEdge h (i + 2) then h2 ▸ si2
          else d₀ l.val
        invFun := fun w => (w ⟨spokeEdge h i, hBnd.2.2.2.2.2.1⟩,
          w ⟨spokeEdge h (i + 2), hBnd.2.2.2.2.2.2.1⟩)
        left_inv := fun ⟨_, _⟩ => by ext <;> simp [hNeS.symm]
        right_inv := fun w => funext fun ⟨e, he⟩ => by
          by_cases h1 : e = spokeEdge h i
          · subst h1; simp
          · simp only [h1, ↓reduceDIte]
            by_cases h2 : e = spokeEdge h (i + 2)
            · subst h2; simp
            · simp only [h2, ↓reduceDIte]
              rcases hBnd.2.2.2.2.2.2.2 e he with he1 | he2 | hDel
              · exact (h1 he1).elim
              · exact (h2 he2).elim
              · exact (hSing e hDel (w ⟨e, he⟩)).symm }
    -- Compute the LHS sum over `s : ∀ k, Dom (spokeEdge h k)`.
    let mkS (si : Dom (spokeEdge h i)) (si2 : Dom (spokeEdge h (i + 2))) :
        ∀ k : Fin 5, Dom (spokeEdge h k) := fun k =>
      if h1 : k = i then h1 ▸ si
      else if h2 : k = i + 2 then h2 ▸ si2
      else sOther k (hHitOther k h1 h2)
    have hFactorAt : ∀ (s : ∀ k, Dom (spokeEdge h k)) (k : Fin 5),
        ((starDual k (t k)).comp (starFactorMap (wheelA h d₀ T) i k)) (Pi.single (s k) 1) =
          if h1 : k = i then T (wheelRim h i) (rimLegAssign h d₀ i (h1 ▸ s k) pI.1 pI.2)
          else if h2 : k = i + 2 then
            T (wheelRim h (i + 2)) (rimLegAssign h d₀ (i + 2) (h2 ▸ s k) pI2.1 pI2.2)
          else if s k = sOther k (hHitOther k h1 h2) then 1 else 0 := by
      intro s k
      by_cases h1 : k = i
      · subst h1
        simp only [↓reduceDIte]
        dsimp only [starDual, starFactorMap]
        rw [starDualAux_comp_true hHitI (wheelA h d₀ T k) (t k) (s k)]
        exact wheelA_single_single h d₀ T k (s k) pI.1 pI.2
      · by_cases h2 : k = i + 2
        · subst h2
          simp only [h1, ↓reduceDIte]
          dsimp only [starDual, starFactorMap]
          rw [starDualAux_comp_true hHitI2 (wheelA h d₀ T (i + 2)) (t (i + 2)) (s (i + 2))]
          exact wheelA_single_single h d₀ T (i + 2) (s (i + 2)) pI2.1 pI2.2
        · simp only [h1, h2, ↓reduceDIte]
          exact starDualAux_comp_false (hHitOther k h1 h2) (wheelA h d₀ T k) (t k) (s k)
    -- Restrict the `s` sum to `s = mkS si si2`.
    have hNeI : i + 2 ≠ i := (by decide : ∀ k : Fin 5, k + 2 ≠ k) i
    have hLHS : starObs (wheelA h d₀ T) (wheelH h T) i (fun k => starDual k (t k)) =
        ∑ p : Dom (spokeEdge h i) × Dom (spokeEdge h (i + 2)),
          T h (hubLegAssign h (mkS p.1 p.2)) *
          T (wheelRim h i) (rimLegAssign h d₀ i p.1 pI.1 pI.2) *
          T (wheelRim h (i + 2)) (rimLegAssign h d₀ (i + 2) p.2 pI2.1 pI2.2) := by
      change ∑ s : (∀ k, Dom (spokeEdge h k)),
          T h (hubLegAssign h s) *
            ∏ k : Fin 5, ((starDual k (t k)).comp (starFactorMap (wheelA h d₀ T) i k))
              (Pi.single (s k) 1) = _
      have hInjMk : Function.Injective (fun p : Dom (spokeEdge h i) × Dom (spokeEdge h (i + 2)) =>
          mkS p.1 p.2) := by
        rintro ⟨a1, b1⟩ ⟨a2, b2⟩ hEq
        have h1 := congrFun hEq i
        have h2 := congrFun hEq (i + 2)
        simp only [mkS, ↓reduceDIte, hNeI] at h1 h2
        exact Prod.ext h1 h2
      rw [← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.image fun p : Dom (spokeEdge h i) × Dom (spokeEdge h (i + 2)) => mkS p.1 p.2))]
      · rw [Finset.sum_image (fun _ _ _ _ hEq => hInjMk hEq)]
        refine Finset.sum_congr rfl fun ⟨si, si2⟩ _ => ?_
        have hProd : (∏ k : Fin 5, ((starDual k (t k)).comp (starFactorMap (wheelA h d₀ T) i k))
            (Pi.single (mkS si si2 k) 1)) =
            T (wheelRim h i) (rimLegAssign h d₀ i si pI.1 pI.2) *
            T (wheelRim h (i + 2)) (rimLegAssign h d₀ (i + 2) si2 pI2.1 pI2.2) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
              ← Finset.mul_prod_erase (Finset.univ.erase i) _
                (Finset.mem_erase.mpr ⟨hNeI, Finset.mem_univ (i + 2)⟩)]
          have hP1 : ((starDual i (t i)).comp (starFactorMap (wheelA h d₀ T) i i))
              (Pi.single (mkS si si2 i) 1) =
              T (wheelRim h i) (rimLegAssign h d₀ i si pI.1 pI.2) := by
            rw [hFactorAt]; simp [mkS]
          have hP2 : ((starDual (i + 2) (t (i + 2))).comp (starFactorMap (wheelA h d₀ T) i (i + 2)))
              (Pi.single (mkS si si2 (i + 2)) 1) =
              T (wheelRim h (i + 2)) (rimLegAssign h d₀ (i + 2) si2 pI2.1 pI2.2) := by
            rw [hFactorAt]; simp [mkS, hNeI]
          have hRest : (∏ k ∈ (Finset.univ.erase i).erase (i + 2),
              ((starDual k (t k)).comp (starFactorMap (wheelA h d₀ T) i k))
                (Pi.single (mkS si si2 k) 1)) = 1 := by
            refine Finset.prod_eq_one fun k hk => ?_
            have hk2 : k ≠ i + 2 := (Finset.mem_erase.mp hk).1
            have hk1 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            rw [hFactorAt]; simp [mkS, hk1, hk2]
          rw [hP1, hP2, hRest, mul_one]
        rw [hProd, mul_assoc]
      · intro s _ hNotMem
        have hBad : ∃ k : Fin 5, ∃ h1 : k ≠ i, ∃ h2 : k ≠ i + 2,
            s k ≠ sOther k (hHitOther k h1 h2) := by
          by_contra hAll; push Not at hAll
          apply hNotMem
          refine Finset.mem_image.mpr ⟨(s i, s (i + 2)), Finset.mem_univ _, ?_⟩
          funext k
          by_cases h1 : k = i
          · subst h1; simp [mkS]
          · by_cases h2 : k = i + 2
            · subst h2; simp [mkS, h1]
            · simp [mkS, h1, h2, (hAll k h1 h2).symm]
        rcases hBad with ⟨k, hk1, hk2, hNe⟩
        refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ k) ?_)
        rw [hFactorAt]; simp [hk1, hk2, hNe]
    rw [hLHS]
    unfold evalSubTNK
    rw [← Equiv.sum_comp eInt]
    refine Finset.sum_congr rfl fun ⟨si, si2⟩ _ => ?_
    have hRimNe20 : wheelRim h (i + 2) ≠ wheelRim h i := fun hE =>
      hNeI (wheelRim_inj h _ _ hE)
    let eF : Fin 3 ≃ F :=
      { toFun := fun k => match k with
          | 0 => ⟨h, by simp [F, wheelStarFace]⟩
          | 1 => ⟨wheelRim h i, by simp [F, wheelStarFace]⟩
          | 2 => ⟨wheelRim h (i + 2), by simp [F, wheelStarFace]⟩
        invFun := fun v =>
          if v.val = h then 0 else if v.val = wheelRim h i then 1 else 2
        left_inv := fun k => by
          fin_cases k
          · simp
          · simp [wheelRim_ne_hub h i]
          · simp [wheelRim_ne_hub h (i + 2), hRimNe20]
        right_inv := fun ⟨v, hv⟩ => by
          simp only [F, wheelStarFace, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · simp
          · simp [wheelRim_ne_hub h i]
          · simp [wheelRim_ne_hub h (i + 2), hRimNe20] }
    rw [← Equiv.prod_comp eF, Fin.prod_univ_three]
    have hNotBS1 : spokeEdge h i ∉ B := (Finset.mem_sdiff.mp hBnd.2.2.2.2.2.1).2
    have hNotBS2 : spokeEdge h (i + 2) ∉ B := (Finset.mem_sdiff.mp hBnd.2.2.2.2.2.2.1).2
    have hNotSpokeRim : ∀ a : Fin 5, ¬ ∃ k : Fin 5, starHit i k = false ∧ rimEdge h a = spokeEdge h k :=
      fun a ⟨k, _, hk⟩ => hPart.2.2.2.1 k a hk.symm
    have hNeR01 : rimEdge h i ≠ rimEdge h (i + 1) := fun hE =>
      (by decide : ∀ k : Fin 5, k ≠ k + 1) i (hPart.2.1 _ _ hE)
    have hNeR02 : rimEdge h i ≠ rimEdge h (i + 2) := fun hE =>
      (by decide : ∀ k : Fin 5, k ≠ k + 2) i (hPart.2.1 _ _ hE)
    have hNeR12 : rimEdge h (i + 1) ≠ rimEdge h (i + 2) := fun hE =>
      (by decide : ∀ k : Fin 5, k + 1 ≠ k + 2) i (hPart.2.1 _ _ hE)
    have hNeR03 : rimEdge h i ≠ rimEdge h ((i + 2) + 1) := fun hE =>
      (by decide : ∀ k : Fin 5, k ≠ (k + 2) + 1) i (hPart.2.1 _ _ hE)
    have hNeR13 : rimEdge h (i + 1) ≠ rimEdge h ((i + 2) + 1) := fun hE =>
      (by decide : ∀ k : Fin 5, k + 1 ≠ (k + 2) + 1) i (hPart.2.1 _ _ hE)
    have hNeR23 : rimEdge h (i + 2) ≠ rimEdge h ((i + 2) + 1) := fun hE =>
      (by decide : ∀ k : Fin 5, k + 2 ≠ (k + 2) + 1) i (hPart.2.1 _ _ hE)
    have hBSk : ∀ k : Fin 5, k ≠ i → k ≠ i + 2 → spokeEdge h k ∈ B := hBnd.1
    have hBR0 : rimEdge h i ∈ B := hBnd.2.1
    have hBR1 : rimEdge h (i + 1) ∈ B := hBnd.2.2.1
    have hBR2 : rimEdge h (i + 2) ∈ B := hBnd.2.2.2.1
    have hRim3B : rimEdge h ((i + 2) + 1) ∈ B := by
      rw [show (i + 2) + 1 = i + 3 by abel]; exact hBnd.2.2.2.2.1
    congr 1
    · congr 1
      · congr 1; funext ⟨e, he⟩
        rcases hub_inc_cases h e he with ⟨k, hk⟩
        subst hk
        rw [hubLegAssign_spoke]
        by_cases h1 : k = i
        · subst h1; simp [mkS, hNotBS1, eInt]
        · by_cases h2 : k = i + 2
          · subst h2; simp [mkS, h1, hNotBS2, eInt, hNeS.symm]
          · simp only [mkS, h1, h2, hBSk k h1 h2, ↓reduceDIte, xB]
            have hex : ∃ m : Fin 5, starHit i m = false ∧ spokeEdge h k = spokeEdge h m :=
              ⟨k, hHitOther k h1 h2, rfl⟩
            simp only [hex, ↓reduceDIte]
            have hAuxS : ∀ (m : Fin 5) (hm : starHit i m = false) (hkm : spokeEdge h k = spokeEdge h m),
                sOther k (hHitOther k h1 h2) = hkm ▸ sOther m hm := by
              intro m hm hkm
              have hEq := hPart.1 k m hkm; subst hEq; rfl
            exact hAuxS (Classical.choose hex) (Classical.choose_spec hex).1 (Classical.choose_spec hex).2
      · congr 1; symm
        refine (rimLegAssign_eq_of_vals h d₀ hSing i _).trans ?_
        congr 1
        · simp [hNotBS1, eInt]
        · simp [hBR0, xB, hNotSpokeRim]
        · simp [hBR1, xB, hNotSpokeRim, hNeR01.symm]
    · congr 1; symm
      refine (rimLegAssign_eq_of_vals h d₀ hSing (i + 2) _).trans ?_
      congr 1
      · simp [hNotBS2, eInt, hNeS.symm]
      · simp [hBR2, xB, hNotSpokeRim, hNeR02.symm, hNeR12.symm]
      · simp [hRim3B, xB, hNotSpokeRim, hNeR03.symm, hNeR13.symm, hNeR23.symm]
  rw [hEval T₀, hEval T₁, congrFun hFEq xB]

/-- **HEADLINE THEOREM 1B (`rp2_tenEdges_entails_allFields`, `18a-minimal-wheel.md`):**
Over ANY field `K` (including `𝔽₂`) and arbitrary finite wire dimensions, if at most `10` wires of
`K₆` have cardinality `≥ 2`, then agreement on the `10` exact-boundary `ℝP²` face contractions
forces agreement on the closed full contraction! -/
theorem rp2_tenEdges_entails_allFields {K : Type} [Field K]
    {Dom : RP2Edge → Type} [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (T₀ T₁ : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v))
    (hPrem : ∀ p ∈ rp2Prem, evalSubTNK rp2Inc T₀ p.1 p.2 = evalSubTNK rp2Inc T₁ p.1 p.2)
    (hLe10 : (rp2LiveEdges Dom).card ≤ 10) :
    evalFullTNK rp2Inc T₀ ∅ = evalFullTNK rp2Inc T₁ ∅ := by
  by_contra hNeq
  let tw : HyperTNTwinK K rp2Inc rp2Prem :=
    { Dom := Dom, fin := inferInstance, dec := inferInstance,
      T₁ := T₀, T₂ := T₁, premEq := hPrem, fullNeq := hNeq }
  have hGe10 : 10 ≤ (rp2LiveEdges Dom).card := rp2_live_edges_ge_ten tw
  have hEq10 : (rp2LiveEdges Dom).card = 10 := le_antisymm hLe10 hGe10
  have hAdm : rp2AdmissibleDel (Finset.univ \ rp2LiveEdges Dom) :=
    rp2_twin_delEdges_admissible tw
  have hDelCard : (Finset.univ \ rp2LiveEdges Dom).card = 5 := by
    have hAll : (Finset.univ : Finset RP2Edge).card = 15 := by decide
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hAll, hEq10]
  rcases rp2_admissibleDel_card_five_exists_hub _ hAdm hDelCard with ⟨h, hDelEq⟩
  -- Every wire domain is nonempty (otherwise both full contractions vanish).
  have hNE : ∀ e : RP2Edge, Nonempty (Dom e) := by
    intro e; by_contra hEmp
    have h0 : ∀ T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v),
        evalFullTNK rp2Inc T ∅ emptyLegAssign = 0 := fun T => by
      unfold evalFullTNK evalSubTNK
      refine Finset.sum_eq_zero fun w _ => (hEmp ⟨w ⟨e, Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨e.val.1, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl rfl⟩⟩, Finset.notMem_empty e⟩⟩⟩).elim
    apply hNeq; funext x
    have hx : x = emptyLegAssign := funext fun l => (Finset.notMem_empty l.val l.2).elim
    rw [hx, h0 T₀, h0 T₁]
  let d₀ : ∀ e : RP2Edge, Dom e := fun e => Classical.choice (hNE e)
  have hSing : ∀ e ∈ wheelDel h, ∀ a : Dom e, a = d₀ e := by
    intro e he a
    rw [← hDelEq] at he
    have hNotLive : ¬ (2 ≤ Fintype.card (Dom e)) := fun h2 =>
      (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h2⟩)
    have hSub : Subsingleton (Dom e) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact Subsingleton.elim a (d₀ e)
  have hWheelEq := wheel5_entails_allFields
    (wheelA h d₀ T₀) (wheelA h d₀ T₁) (wheelH h T₀) (wheelH h T₁)
    (wheelA_rimProd3_eq h d₀ hSing T₀ T₁ hPrem)
    (wheelA_starObs_eq h d₀ hSing T₀ T₁ hPrem)
  rw [evalHub_wheelH_rimFunc h d₀ hSing T₀, evalHub_wheelH_rimFunc h d₀ hSing T₁] at hWheelEq
  apply hNeq; funext x
  have hx : x = emptyLegAssign := funext fun l => (Finset.notMem_empty l.val l.2).elim
  rw [hx]; exact hWheelEq

/-- **HEADLINE THEOREM 1C (`rp2_live_edges_ge_eleven`, `18a-minimal-wheel.md`):**
Over ANY field `K` (including `𝔽₂`), every separating twin on the 6-site, 10-face `ℝP²`
triangulation must have at least **11** nonsingleton (dimension `≥ 2`) live wires! -/
theorem rp2_live_edges_ge_eleven {K : Type} [Field K]
    (tw : HyperTNTwinK K rp2Inc rp2Prem) :
    11 ≤ (rp2LiveEdges tw.Dom).card := by
  by_contra hLt
  exact tw.fullNeq (rp2_tenEdges_entails_allFields tw.T₁ tw.T₂ tw.premEq (by omega))

end RP2TenEdgeWheels

/-! ==========================================================================
## Section 4 — Local Triangular Gauge Gluing Obstruction (`18a-char-gauge.md`)
========================================================================== -/

section LocalTriangularGauge

/-- Wire-level general linear gauge assignment on the 15 wires of `K₆`. -/
abbrev RP2WireGauge (K : Type) [Field K] (Dom : RP2Edge → Type)
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)] : Type :=
  ∀ e : RP2Edge, Matrix.GeneralLinearGroup (Dom e) K

/-- Local wire gauge assignment on the 5 wires incident to site `v : Fin 6`. -/
abbrev LocalWireGauge (K : Type) [Field K] (Dom : RP2Edge → Type)
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)] (v : Fin 6) : Type :=
  ∀ e : rp2Inc v, Matrix.GeneralLinearGroup (Dom e.val) K

/-- Restriction homomorphism from global wire gauges to local gauges at site `v`. -/
def resGauge {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)] (v : Fin 6) :
    RP2WireGauge K Dom →* LocalWireGauge K Dom v where
  toFun g e := g e.val
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Local matrix acting on leg `e` at site `v`: `g` at the lower endpoint `e.val.1` and
`(g⁻¹)ᵀ` at the upper endpoint `e.val.2` (both are left group homomorphisms). -/
noncomputable def edgeActMat {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (v : Fin 6) (e : RP2Edge) (g : Matrix.GeneralLinearGroup (Dom e) K) :
    Matrix (Dom e) (Dom e) K :=
  if e.val.1 = v then (g : Matrix (Dom e) (Dom e) K)
  else Matrix.transpose ((g⁻¹ : Matrix.GeneralLinearGroup (Dom e) K) : Matrix (Dom e) (Dom e) K)

private lemma edgeActMat_one {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)] (v : Fin 6) (e : RP2Edge) :
    edgeActMat (K := K) (Dom := Dom) v e 1 = 1 := by
  unfold edgeActMat; split_ifs <;> simp

private lemma edgeActMat_mul {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)] (v : Fin 6) (e : RP2Edge)
    (g₁ g₂ : Matrix.GeneralLinearGroup (Dom e) K) :
    edgeActMat (K := K) (Dom := Dom) v e (g₁ * g₂) =
      edgeActMat v e g₁ * edgeActMat v e g₂ := by
  unfold edgeActMat
  split_ifs
  · simp
  · rw [mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

/-- Local wire-gauge action on a site tensor at `v : Fin 6`. -/
noncomputable def localSiteAct {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)] (v : Fin 6)
    (g : LocalWireGauge K Dom v) (T : HNTensorK K Dom (rp2Inc v)) :
    HNTensorK K Dom (rp2Inc v) :=
  fun x =>
    ∑ y : LegAssign Dom (rp2Inc v),
      (∏ l : rp2Inc v, edgeActMat v l.val (g l) (x l) (y l)) * T y

/-- Global wire-gauge action on the site tensor at `v : Fin 6`. -/
noncomputable def siteGaugeAct {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)] (v : Fin 6)
    (g : RP2WireGauge K Dom) (T : HNTensorK K Dom (rp2Inc v)) :
    HNTensorK K Dom (rp2Inc v) :=
  localSiteAct v (resGauge v g) T

private lemma localSiteAct_one {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)] (v : Fin 6)
    (T : HNTensorK K Dom (rp2Inc v)) :
    localSiteAct v 1 T = T := by
  funext x; unfold localSiteAct
  rw [Finset.sum_eq_single x]
  · simp [edgeActMat_one]
  · intro y _ hNe
    have hEx : ∃ l : rp2Inc v, x l ≠ y l := by
      by_contra hAll; push Not at hAll; exact hNe (funext fun l => (hAll l).symm)
    rcases hEx with ⟨l, hl⟩
    refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ l) ?_) _
    simp [edgeActMat_one, hl]
  · intro hNot; exact (hNot (Finset.mem_univ x)).elim

private lemma localSiteAct_mul {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)] (v : Fin 6)
    (g₁ g₂ : LocalWireGauge K Dom v) (T : HNTensorK K Dom (rp2Inc v)) :
    localSiteAct v (g₁ * g₂) T = localSiteAct v g₁ (localSiteAct v g₂ T) := by
  funext x; unfold localSiteAct
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hFactor : (∑ y : LegAssign Dom (rp2Inc v),
      (∏ l : rp2Inc v, edgeActMat v l.val (g₁ l) (x l) (y l)) *
        ((∏ l : rp2Inc v, edgeActMat v l.val (g₂ l) (y l) (z l)) * T z)) =
      (∑ y : LegAssign Dom (rp2Inc v),
        ∏ l : rp2Inc v, edgeActMat v l.val (g₁ l) (x l) (y l) *
          edgeActMat v l.val (g₂ l) (y l) (z l)) * T z := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => by rw [← mul_assoc, ← Finset.prod_mul_distrib]
  rw [hFactor]; congr 1
  refine Eq.trans ?_ (Fintype.prod_sum (fun (l : rp2Inc v) (yl : Dom l.val) =>
    edgeActMat v l.val (g₁ l) (x l) yl * edgeActMat v l.val (g₂ l) yl (z l)))
  refine Finset.prod_congr rfl fun l _ => ?_
  change edgeActMat v l.val (g₁ l * g₂ l) (x l) (z l) = _
  rw [edgeActMat_mul, Matrix.mul_apply]

/-- Global wire gauge invariance of the closed full contraction on `K₆`. -/
theorem evalFullTNK_siteGaugeAct {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (g : RP2WireGauge K Dom)
    (T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v)) :
    evalFullTNK rp2Inc (fun v => siteGaugeAct v g (T v)) ∅ = evalFullTNK rp2Inc T ∅ := by
  funext xEmpty
  have hx : xEmpty = emptyLegAssign := funext fun l => (Finset.notMem_empty l.val l.2).elim
  subst hx
  unfold evalFullTNK evalSubTNK siteGaugeAct localSiteAct
  simp only [Finset.notMem_empty, ↓reduceDIte]
  have hCov : ∀ e : RP2Edge, e ∈ (Finset.univ : Finset (Fin 6)).biUnion rp2Inc \ ∅ := fun e =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val.1, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl rfl⟩⟩, Finset.notMem_empty e⟩
  -- Swap `∏ v` with `∑ y_v` and then swap `∑ w` with `∑ y`.
  let WAll := LegAssign Dom ((Finset.univ : Finset (Fin 6)).biUnion rp2Inc \ ∅)
  let YAll := ∀ v : (Finset.univ : Finset (Fin 6)), LegAssign Dom (rp2Inc v.val)
  have hSwap1 : ∀ w : WAll,
      (∏ v : (Finset.univ : Finset (Fin 6)),
        ∑ y : LegAssign Dom (rp2Inc v.val),
          (∏ l : rp2Inc v.val, edgeActMat v.val l.val (resGauge v.val g l)
            (w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v.val, v.2, l.2⟩,
              Finset.notMem_empty l.val⟩⟩) (y l)) * T v.val y) =
      ∑ y : YAll, (∏ v : (Finset.univ : Finset (Fin 6)), T v.val (y v)) *
        (∏ v : (Finset.univ : Finset (Fin 6)), ∏ l : rp2Inc v.val,
          edgeActMat v.val l.val (g l.val)
            (w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v.val, v.2, l.2⟩,
              Finset.notMem_empty l.val⟩⟩) (y v l)) := by
    intro w
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.prod_mul_distrib, mul_comm]; rfl
  simp_rw [hSwap1]
  rw [Finset.sum_comm]
  -- Pair the two endpoints of each edge `e : RP2Edge`!
  have hPairEdge : ∀ (y : YAll) (w : WAll),
      (∏ v : (Finset.univ : Finset (Fin 6)), ∏ l : rp2Inc v.val,
        edgeActMat v.val l.val (g l.val)
          (w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v.val, v.2, l.2⟩,
            Finset.notMem_empty l.val⟩⟩) (y v l)) =
      ∏ e : RP2Edge,
        (((g e)⁻¹ : Matrix.GeneralLinearGroup (Dom e) K) : Matrix (Dom e) (Dom e) K)
          (y ⟨e.val.2, Finset.mem_univ _⟩ ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr rfl⟩⟩)
          (w ⟨e, hCov e⟩) *
        ((g e : Matrix.GeneralLinearGroup (Dom e) K) : Matrix (Dom e) (Dom e) K)
          (w ⟨e, hCov e⟩)
          (y ⟨e.val.1, Finset.mem_univ _⟩ ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl rfl⟩⟩) := by
    intro y w
    let S1 := (v : (Finset.univ : Finset (Fin 6))) × { l : RP2Edge // l ∈ rp2Inc v.val }
    let eInc : (RP2Edge × Bool) ≃ S1 :=
      { toFun := fun ⟨e, b⟩ => match b with
          | false => ⟨⟨e.val.1, Finset.mem_univ _⟩, ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl rfl⟩⟩⟩
          | true => ⟨⟨e.val.2, Finset.mem_univ _⟩, ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr rfl⟩⟩⟩
        invFun := fun ⟨v, l⟩ => (l.val, decide (l.val.val.1 ≠ v.val))
        left_inv := fun ⟨e, b⟩ => by
          cases b with
          | false => simp
          | true => simp [ne_of_lt e.2]
        right_inv := fun ⟨⟨v, hv⟩, ⟨e, he⟩⟩ => by
          rcases (Finset.mem_filter.mp he).2 with h1 | h2
          · subst h1; simp
          · subst h2; simp [ne_of_lt e.2] }
    rw [← Fintype.prod_sigma', ← Equiv.prod_comp eInc, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [Fintype.prod_bool]
    dsimp only [eInc, Equiv.coe_fn_mk, edgeActMat]
    simp only [ne_of_lt e.2, ↓reduceIte, Matrix.transpose_apply]
  have hSumW : ∀ y : YAll,
      (∑ w : WAll, ∏ v : (Finset.univ : Finset (Fin 6)), ∏ l : rp2Inc v.val,
        edgeActMat v.val l.val (g l.val)
          (w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v.val, v.2, l.2⟩,
            Finset.notMem_empty l.val⟩⟩) (y v l)) =
      ∏ e : RP2Edge,
        if y ⟨e.val.2, Finset.mem_univ _⟩ ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr rfl⟩⟩ =
           y ⟨e.val.1, Finset.mem_univ _⟩ ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl rfl⟩⟩
        then 1 else 0 := by
    intro y
    simp_rw [hPairEdge y]
    let eW : (∀ e : RP2Edge, Dom e) ≃ WAll :=
      { toFun := fun f l => f l.val
        invFun := fun w e => w ⟨e, hCov e⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp eW]
    simp only [eW, Equiv.coe_fn_mk]
    refine (Fintype.prod_sum (fun (e : RP2Edge) (ae : Dom e) =>
      (((g e)⁻¹ : Matrix.GeneralLinearGroup (Dom e) K) : Matrix (Dom e) (Dom e) K)
        (y ⟨e.val.2, Finset.mem_univ _⟩ ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr rfl⟩⟩) ae *
      ((g e : Matrix.GeneralLinearGroup (Dom e) K) : Matrix (Dom e) (Dom e) K)
        ae (y ⟨e.val.1, Finset.mem_univ _⟩ ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl rfl⟩⟩))).symm.trans ?_
    refine Finset.prod_congr rfl fun e _ => ?_
    change ((((g e)⁻¹ : Matrix.GeneralLinearGroup (Dom e) K) : Matrix (Dom e) (Dom e) K) *
      (g e : Matrix (Dom e) (Dom e) K)) _ _ = _
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply]
  refine Eq.trans (Finset.sum_congr rfl fun y _ => by rw [← Finset.mul_sum, hSumW y]) ?_
  -- Collapse the `y : YAll` sum onto diagonal assignments `y = diag w`.
  let diag (w : WAll) : YAll := fun v l => w ⟨l.val, hCov l.val⟩
  have hDiagInj : Function.Injective diag := fun w₁ w₂ hEq => by
    funext ⟨e, he⟩
    exact congrFun (congrFun hEq ⟨e.val.1, Finset.mem_univ _⟩)
      ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl rfl⟩⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image diag))]
  · rw [Finset.sum_image (fun _ _ _ _ h => hDiagInj h)]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hProd1 : (∏ e : RP2Edge,
        if diag w ⟨e.val.2, Finset.mem_univ _⟩ ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr rfl⟩⟩ =
           diag w ⟨e.val.1, Finset.mem_univ _⟩ ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl rfl⟩⟩
        then (1 : K) else 0) = 1 :=
      Finset.prod_eq_one fun e _ => by simp [diag]
    rw [hProd1, mul_one]
  · intro y _ hNotMem
    have hMismatch : ∃ e : RP2Edge,
        y ⟨e.val.2, Finset.mem_univ _⟩ ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr rfl⟩⟩ ≠
        y ⟨e.val.1, Finset.mem_univ _⟩ ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl rfl⟩⟩ := by
      by_contra hAll; push Not at hAll
      apply hNotMem
      refine Finset.mem_image.mpr ⟨fun l =>
        y ⟨l.val.val.1, Finset.mem_univ _⟩ ⟨l.val, Finset.mem_filter.mpr ⟨Finset.mem_univ l.val, Or.inl rfl⟩⟩,
        Finset.mem_univ _, ?_⟩
      funext ⟨v, _⟩ ⟨e, he⟩
      rcases (Finset.mem_filter.mp he).2 with h1 | h2
      · subst h1; rfl
      · subst h2; exact (hAll e).symm
    rcases hMismatch with ⟨e, he⟩
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he]))

/-! ### Local Triangular Gauge Equivalence and Isolated Edge Commutators -/

/-- The 3 internal edges of triangular face `rp2FaceAt f`. -/
def rp2FaceIntEdges (f : Fin 10) : Finset RP2Edge :=
  Finset.univ.filter fun e : RP2Edge => e.val.1 ∈ rp2FaceAt f ∧ e.val.2 ∈ rp2FaceAt f

/-- A local triangular gauge lift on face `f : Fin 10`: a choice of invertible linear changes of
basis supported ONLY on the 3 internal wires of triangle `f` that maps `T₀ v` to `T₁ v` at all
three sites `v ∈ rp2FaceAt f`. -/
structure FaceGaugeLift {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (T₀ T₁ : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v)) (f : Fin 10) where
  g : RP2WireGauge K Dom
  hSupp : ∀ e : RP2Edge, e ∉ rp2FaceIntEdges f → g e = 1
  hAct : ∀ v ∈ rp2FaceAt f, siteGaugeAct v g (T₀ v) = T₁ v

/-- Global condition: the pair `(T₀, T₁)` is locally triangularly gauge-equivalent on every one of
the 10 triangular faces of `ℝP²` (with NO commutativity assumption on the local edge gauges!). -/
def LocallyTriangularGaugeEquiv {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (T₀ T₁ : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v)) : Prop :=
  ∀ f : Fin 10, Nonempty (FaceGaugeLift T₀ T₁ f)

/-- Every two-generator subgroup `G = ⟨a, b⟩` becomes abelian modulo the normal closure of its
single generator commutator `⁅a, b⁆`. -/
private lemma twoGen_quot_comm {Γ : Type*} [Group Γ] (a b : Γ) :
    let G := Subgroup.closure ({a, b} : Set Γ)
    let aG : G := ⟨a, Subgroup.subset_closure (by simp)⟩
    let bG : G := ⟨b, Subgroup.subset_closure (by simp)⟩
    let N : Subgroup G := Subgroup.normalClosure ({⁅aG, bG⁆} : Set G)
    ∀ x y : G, ⁅x, y⁆ ∈ N := by
  intro G aG bG N
  let q : G →* G ⧸ N := QuotientGroup.mk' N
  have hCommAB : q aG * q bG = q bG * q aG := by
    have hMem : ⁅aG, bG⁆ ∈ N := Subgroup.subset_normalClosure (Set.mem_singleton _)
    have h1 : q ⁅aG, bG⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hMem
    rw [map_commutatorElement] at h1
    exact commutatorElement_eq_one_iff_mul_comm.mp h1
  have hGen : Subgroup.closure ({aG, bG} : Set G) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨x, hx⟩ _
    refine Subgroup.closure_induction (fun z hz => ?_) (one_mem _)
      (fun u v hu hv ihu ihv => mul_mem ihu ihv) (fun u hu ihu => inv_mem ihu) hx
    rcases hz with rfl | rfl
    · exact Subgroup.subset_closure (by simp [aG])
    · exact Subgroup.subset_closure (by simp [bG])
  have hCentral : ∀ g : G, q g * q aG = q aG * q g ∧ q g * q bG = q bG * q g := by
    let C : Subgroup G :=
      { carrier := { g : G | q g * q aG = q aG * q g ∧ q g * q bG = q bG * q g }
        one_mem' := by simp
        mul_mem' := fun {x y} hx hy => by
          refine ⟨?_, ?_⟩
          · rw [map_mul, mul_assoc, hy.1, ← mul_assoc, hx.1, mul_assoc]
          · rw [map_mul, mul_assoc, hy.2, ← mul_assoc, hx.2, mul_assoc]
        inv_mem' := fun {x} hx => by
          refine ⟨?_, ?_⟩
          · rw [map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, hx.1, mul_assoc, mul_inv_cancel, mul_one]
          · rw [map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, hx.2, mul_assoc, mul_inv_cancel, mul_one] }
    have hTop : C = ⊤ := by
      rw [eq_top_iff, ← hGen]; refine (Subgroup.closure_le _).mpr ?_
      rintro z (rfl | rfl)
      · exact ⟨rfl, hCommAB⟩
      · exact ⟨hCommAB.symm, rfl⟩
    intro g
    have hg : g ∈ C := by rw [hTop]; trivial
    exact hg
  have hAllComm : ∀ x y : G, q x * q y = q y * q x := by
    intro x
    let Cx : Subgroup G :=
      { carrier := { y : G | q x * q y = q y * q x }
        one_mem' := by simp
        mul_mem' := fun {u v} hu hv => by
          change q x * q (u * v) = q (u * v) * q x
          rw [map_mul, ← mul_assoc, hu, mul_assoc, hv, ← mul_assoc]
        inv_mem' := fun {u} hu => by
          change q x * q u⁻¹ = q u⁻¹ * q x
          rw [map_inv, mul_inv_eq_iff_eq_mul, mul_assoc, hu, ← mul_assoc, inv_mul_cancel, one_mul] }
    have hTop : Cx = ⊤ := by
      rw [eq_top_iff, ← hGen]; refine (Subgroup.closure_le _).mpr ?_
      rintro z (rfl | rfl)
      · exact (hCentral x).1
      · exact (hCentral x).2
    intro y
    have hy : y ∈ Cx := by rw [hTop]; trivial
    exact hy
  intro x y
  rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.mpr (hAllComm x y)

/-- Explicit lookup of the two triangular faces containing edge `e : RP2Edge`. -/
private def rp2EdgeFace1 (e : RP2Edge) : Fin 10 :=
  ((List.finRange 10).filter (fun f => decide (e ∈ rp2FaceIntEdges f))).headD 0

private def rp2EdgeFace2 (e : RP2Edge) : Fin 10 :=
  (((List.finRange 10).filter (fun f => decide (e ∈ rp2FaceIntEdges f))).tail).headD 0

private def rp2LinkIsoFace (v : Fin 6) (e : RP2Edge) : Fin 10 :=
  ((List.finRange 10).filter fun k =>
    decide (v ∈ rp2FaceAt k) &&
    ((rp2FaceIntEdges k ∩ rp2FaceIntEdges (rp2EdgeFace1 e)).card == 0) &&
    ((rp2FaceIntEdges k ∩ rp2FaceIntEdges (rp2EdgeFace2 e)).card == 0)).headD 0

/-- Link isolation certificate on the 30 site-wire incidences of `ℝP²`: for every vertex `v` and
incident edge `e`, the two faces `f₁, f₂` sharing `e` both contain `v`, every face containing `e`
is `f₁` or `f₂`, and there exists a third face `k` at `v` sharing NO internal wire with `f₁` or
`f₂`! -/
private lemma rp2_link_isolation (v : Fin 6) (e : RP2Edge) (he : e ∈ rp2Inc v) :
    e ∈ rp2FaceIntEdges (rp2EdgeFace1 e) ∧ e ∈ rp2FaceIntEdges (rp2EdgeFace2 e) ∧
    v ∈ rp2FaceAt (rp2EdgeFace1 e) ∧ v ∈ rp2FaceAt (rp2EdgeFace2 e) ∧
    (∀ f : Fin 10, e ∈ rp2FaceIntEdges f → f = rp2EdgeFace1 e ∨ f = rp2EdgeFace2 e) ∧
    (∀ e' : RP2Edge, e' ∈ rp2FaceIntEdges (rp2EdgeFace1 e) →
      e' ∈ rp2FaceIntEdges (rp2EdgeFace2 e) → e' = e) ∧
    ∃ k : Fin 10, v ∈ rp2FaceAt k ∧
      (∀ e' : RP2Edge, e' ∈ rp2FaceIntEdges k → e' ∉ rp2FaceIntEdges (rp2EdgeFace1 e)) ∧
      (∀ e' : RP2Edge, e' ∈ rp2FaceIntEdges k → e' ∉ rp2FaceIntEdges (rp2EdgeFace2 e)) := by
  have h1 : e ∈ rp2FaceIntEdges (rp2EdgeFace1 e) := by revert v e he; decide
  have h2 : e ∈ rp2FaceIntEdges (rp2EdgeFace2 e) := by revert v e he; decide
  have h3 : v ∈ rp2FaceAt (rp2EdgeFace1 e) := by revert v e he; decide
  have h4 : v ∈ rp2FaceAt (rp2EdgeFace2 e) := by revert v e he; decide
  have h5 : ∀ f : Fin 10, e ∈ rp2FaceIntEdges f → f = rp2EdgeFace1 e ∨ f = rp2EdgeFace2 e := by
    intro f hf; revert v e he f hf; decide
  have h6 : rp2FaceIntEdges (rp2EdgeFace1 e) ∩ rp2FaceIntEdges (rp2EdgeFace2 e) = {e} := by
    revert v e he; decide
  have h7 : v ∈ rp2FaceAt (rp2LinkIsoFace v e) := by revert v e he; decide
  have h8 : (rp2FaceIntEdges (rp2LinkIsoFace v e) ∩ rp2FaceIntEdges (rp2EdgeFace1 e)).card = 0 := by
    revert v e he; decide
  have h9 : (rp2FaceIntEdges (rp2LinkIsoFace v e) ∩ rp2FaceIntEdges (rp2EdgeFace2 e)).card = 0 := by
    revert v e he; decide
  have hDisj : ∀ {S T : Finset RP2Edge}, (S ∩ T).card = 0 → ∀ e' ∈ S, e' ∉ T := by
    intro S T h0 e' hS hT
    have hMem : e' ∈ S ∩ T := Finset.mem_inter.mpr ⟨hS, hT⟩
    rw [Finset.card_eq_zero.mp h0] at hMem
    exact Finset.notMem_empty e' hMem
  refine ⟨h1, h2, h3, h4, h5, ?_, rp2LinkIsoFace v e, h7, hDisj h8, hDisj h9⟩
  intro e' he'1 he'2
  have hMem : e' ∈ ({e} : Finset RP2Edge) := h6 ▸ Finset.mem_inter.mpr ⟨he'1, he'2⟩
  exact Finset.mem_singleton.mp hMem

/-- Explicit 4-face signed product implementing the all-ones vertex cover
`1_{0,4,5} + 1_{1,2,5} + 1_{1,3,4} - 1_{1,4,5} = 1_{univ}` on `rp2FaceAt`. -/
def rp2GlobalGauge {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (R : Fin 10 → RP2WireGauge K Dom) : RP2WireGauge K Dom :=
  R 4 * R 5 * (R 7)⁻¹ * R 6

/-- **Isolated Commutator Gluing Lemma (`edgeDerived_le_localStab`, `18a-char-gauge.md`):**
At every site `v : Fin 6`, the local stabilizer subgroup `H_v` generated by `{ (r k)⁻¹ * r i | i, k ∋ v }`
contains the entire product of derived subgroups `∏_{e ∈ rp2Inc v} [G_e, G_e]`, and every element
of `H_v` fixes `T₀ v`. -/
theorem edgeDerived_le_localStab {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (T₀ T₁ : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v))
    (R : ∀ f : Fin 10, FaceGaugeLift T₀ T₁ f) (v : Fin 6) :
    let r (f : Fin 10) : LocalWireGauge K Dom v := resGauge v (R f).g
    let Gedge (e : rp2Inc v) : Subgroup (Matrix.GeneralLinearGroup (Dom e.val) K) :=
      Subgroup.closure ({(R (rp2EdgeFace1 e.val)).g e.val, (R (rp2EdgeFace2 e.val)).g e.val} : Set _)
    let Hv : Subgroup (LocalWireGauge K Dom v) :=
      Subgroup.closure { x | ∃ (i k : Fin 10), v ∈ rp2FaceAt i ∧ v ∈ rp2FaceAt k ∧ x = (r k)⁻¹ * r i }
    (∀ h ∈ Hv, localSiteAct v h (T₀ v) = T₀ v) ∧
    ∀ (x y : LocalWireGauge K Dom v),
      (∀ e : rp2Inc v, x e ∈ Gedge e) → (∀ e : rp2Inc v, y e ∈ Gedge e) →
      ⁅x, y⁆ ∈ Hv := by
  intro r Gedge Hv
  have hFix : ∀ h ∈ Hv, localSiteAct v h (T₀ v) = T₀ v := by
    intro h hh
    refine Subgroup.closure_induction (fun z hz => ?_) (localSiteAct_one v (T₀ v))
      (fun u w _ _ ihu ihw => by rw [localSiteAct_mul, ihw, ihu])
      (fun u _ ihu => by
        have h1 := congrArg (localSiteAct v u⁻¹) ihu
        rw [← localSiteAct_mul, inv_mul_cancel, localSiteAct_one] at h1
        exact h1.symm) hh
    rcases hz with ⟨i, k, hi, hk, rfl⟩
    rw [localSiteAct_mul]
    have hRi : localSiteAct v (r i) (T₀ v) = T₁ v := (R i).hAct v hi
    have hRk : localSiteAct v (r k) (T₀ v) = T₁ v := (R k).hAct v hk
    rw [hRi, ← hRk, ← localSiteAct_mul, inv_mul_cancel, localSiteAct_one]
  refine ⟨hFix, ?_⟩
  -- For each incident wire `e`, embed the normal closure of `⁅a_e, b_e⁆` into `Hv`.
  let singleEdge (e : rp2Inc v) (u : Matrix.GeneralLinearGroup (Dom e.val) K) :
      LocalWireGauge K Dom v := fun e' => if hEq : e' = e then hEq ▸ u else 1
  have hSingleMul : ∀ e u₁ u₂,
      singleEdge e (u₁ * u₂) = singleEdge e u₁ * singleEdge e u₂ := fun e u₁ u₂ => by
    funext e'; dsimp only [singleEdge, Pi.mul_apply]; split_ifs with hEq
    · subst hEq; rfl
    · simp
  have hSingleInv : ∀ e u, singleEdge e u⁻¹ = (singleEdge e u)⁻¹ := fun e u => by
    funext e'; dsimp only [singleEdge, Pi.inv_apply]; split_ifs with hEq
    · subst hEq; rfl
    · simp
  have hSingleOne : ∀ e, singleEdge e 1 = 1 := fun e => by
    funext e'; dsimp only [singleEdge, Pi.one_apply]; split_ifs with hEq
    · subst hEq; rfl
    · rfl
  have hSingleComm : ∀ (e : rp2Inc v) (x y : Matrix.GeneralLinearGroup (Dom e.val) K),
      x ∈ Gedge e → y ∈ Gedge e → singleEdge e ⁅x, y⁆ ∈ Hv := by
    intro e x y hx hy
    rcases rp2_link_isolation v e.val e.2 with
      ⟨he1, he2, hv1, hv2, hOnly, hUniq, k, hvk, hDisj1, hDisj2⟩
    let f₁ := rp2EdgeFace1 e.val
    let f₂ := rp2EdgeFace2 e.val
    let a := (R f₁).g e.val
    let b := (R f₂).g e.val
    have hRkE : r k e = 1 := (R k).hSupp e.val (fun hIn => hDisj1 e.val hIn he1)
    have hg1Mem : (r k)⁻¹ * r f₁ ∈ Hv := Subgroup.subset_closure ⟨f₁, k, hv1, hvk, rfl⟩
    have hg2Mem : (r k)⁻¹ * r f₂ ∈ Hv := Subgroup.subset_closure ⟨f₂, k, hv2, hvk, rfl⟩
    -- Isolated commutator `⁅(r k)⁻¹ * r f₁, (r k)⁻¹ * r f₂⁆ = singleEdge e ⁅a, b⁆ ∈ Hv`!
    have hIso : singleEdge e ⁅a, b⁆ = ⁅(r k)⁻¹ * r f₁, (r k)⁻¹ * r f₂⁆ := by
      funext e'
      by_cases hEq : e' = e
      · subst hEq
        simp only [singleEdge, ↓reduceDIte, commutatorElement_def, Pi.mul_apply, Pi.inv_apply,
          hRkE, inv_one, one_mul]; rfl
      · simp only [singleEdge, hEq, ↓reduceDIte]
        have hAt : (⁅(r k)⁻¹ * r f₁, (r k)⁻¹ * r f₂⁆ : LocalWireGauge K Dom v) e' =
            ⁅(r k e')⁻¹ * r f₁ e', (r k e')⁻¹ * r f₂ e'⁆ := by
          simp only [commutatorElement_def, Pi.mul_apply, Pi.inv_apply]
        rw [hAt]
        by_cases hIn1 : e'.val ∈ rp2FaceIntEdges f₁
        · have hNot2 : e'.val ∉ rp2FaceIntEdges f₂ := fun hIn2 => hEq (Subtype.ext (hUniq e'.val hIn1 hIn2))
          have hNotK : e'.val ∉ rp2FaceIntEdges k := fun hInK => hDisj1 e'.val hInK hIn1
          have h2 : r f₂ e' = 1 := (R f₂).hSupp e'.val hNot2
          have hk : r k e' = 1 := (R k).hSupp e'.val hNotK
          rw [h2, hk, inv_one, one_mul, one_mul, commutatorElement_one_right]
        · by_cases hIn2 : e'.val ∈ rp2FaceIntEdges f₂
          · have hNotK : e'.val ∉ rp2FaceIntEdges k := fun hInK => hDisj2 e'.val hInK hIn2
            have h1 : r f₁ e' = 1 := (R f₁).hSupp e'.val hIn1
            have hk : r k e' = 1 := (R k).hSupp e'.val hNotK
            rw [h1, hk, inv_one, one_mul, one_mul, commutatorElement_one_left]
          · have h1 : r f₁ e' = 1 := (R f₁).hSupp e'.val hIn1
            have h2 : r f₂ e' = 1 := (R f₂).hSupp e'.val hIn2
            rw [h1, h2, mul_one, commutatorElement_self]
    have hIsoMem : singleEdge e ⁅a, b⁆ ∈ Hv := by
      rw [hIso, commutatorElement_def]
      exact Hv.mul_mem (Hv.mul_mem (Hv.mul_mem hg1Mem hg2Mem) (Hv.inv_mem hg1Mem)) (Hv.inv_mem hg2Mem)
    -- Projection `Hv → Gedge e` is surjective (hits both generators `a` and `b`).
    have hLift : ∀ g ∈ Gedge e, ∃ h ∈ Hv, h e = g := by
      intro g hg
      refine Subgroup.closure_induction (fun z hz => ?_) ⟨1, Hv.one_mem, rfl⟩
        (fun u w _ _ ⟨h₁, hh₁, he₁⟩ ⟨h₂, hh₂, he₂⟩ =>
          ⟨h₁ * h₂, Hv.mul_mem hh₁ hh₂, by simp [he₁, he₂]⟩)
        (fun u _ ⟨h₁, hh₁, he₁⟩ => ⟨h₁⁻¹, Hv.inv_mem hh₁, by simp [he₁]⟩) hg
      rcases hz with rfl | rfl
      · exact ⟨(r k)⁻¹ * r f₁, hg1Mem, by change (r k e)⁻¹ * r f₁ e = a; rw [hRkE, inv_one, one_mul]; rfl⟩
      · exact ⟨(r k)⁻¹ * r f₂, hg2Mem, by change (r k e)⁻¹ * r f₂ e = b; rw [hRkE, inv_one, one_mul]; rfl⟩
    -- Every conjugate of `⁅a, b⁆` in `Gedge e` embeds into `Hv`.
    let aG : Gedge e := ⟨a, Subgroup.subset_closure (by simp [a, f₁])⟩
    let bG : Gedge e := ⟨b, Subgroup.subset_closure (by simp [b, f₂])⟩
    have hNormMem : ∀ z : Gedge e, z ∈ Subgroup.normalClosure ({⁅aG, bG⁆} : Set (Gedge e)) →
        singleEdge e z.val ∈ Hv := by
      intro z hz
      refine Subgroup.closure_induction (fun w hw => ?_) (by simp [hSingleOne, Hv.one_mem])
        (fun u w _ _ ihu ihw => by
          change singleEdge e (u.val * w.val) ∈ Hv
          rw [hSingleMul]; exact Hv.mul_mem ihu ihw)
        (fun u _ ihu => by
          change singleEdge e u.val⁻¹ ∈ Hv
          rw [hSingleInv]; exact Hv.inv_mem ihu) hz
      rcases Group.mem_conjugatesOfSet_iff.mp hw with ⟨w₀, hw₀, hConj⟩
      rw [Set.mem_singleton_iff] at hw₀; subst hw₀
      rcases isConj_iff.mp hConj with ⟨c, hc⟩
      rcases hLift c.val c.2 with ⟨h, hhHv, hhE⟩
      have hConjEq : singleEdge e w.val = h * singleEdge e ⁅a, b⁆ * h⁻¹ := by
        funext e'
        by_cases hEq : e' = e
        · subst hEq
          have hcVal : c.val * ⁅a, b⁆ * c.val⁻¹ = w.val := congrArg Subtype.val hc
          simpa [singleEdge, hhE] using hcVal.symm
        · simp [singleEdge, hEq]
      rw [hConjEq]
      exact Hv.mul_mem (Hv.mul_mem hhHv hIsoMem) (Hv.inv_mem hhHv)
    exact hNormMem (⁅(⟨x, hx⟩ : Gedge e), (⟨y, hy⟩ : Gedge e)⁆)
      (twoGen_quot_comm a b ⟨x, hx⟩ ⟨y, hy⟩)
  -- Multiply the 5 single-edge commutators together to build `⁅x, y⁆ ∈ Hv`.
  intro x y hx hy
  have hProdMem : ∀ (l : List (rp2Inc v)),
      (l.map fun e => singleEdge e ⁅x e, y e⁆).prod ∈ Hv := by
    intro l; induction l with
    | nil => exact Hv.one_mem
    | cons a rest ih =>
      rw [List.map_cons, List.prod_cons]
      exact Hv.mul_mem (hSingleComm a (x a) (y a) (hx a) (hy a)) ih
  have hEvalProd : ∀ (l : List (rp2Inc v)), l.Nodup → ∀ (e : rp2Inc v),
      (l.map fun e' => singleEdge e' ⁅x e', y e'⁆).prod e =
        if e ∈ l then ⁅x e, y e⁆ else 1 := by
    intro l; induction l with
    | nil => intro _ e; simp
    | cons a rest ih =>
      intro hNd e
      rcases List.nodup_cons.mp hNd with ⟨haNot, hNd'⟩
      rw [List.map_cons, List.prod_cons, Pi.mul_apply, ih hNd' e]
      by_cases hEa : e = a
      · subst hEa; simp [singleEdge, haNot]
      · simp [singleEdge, hEa]
  have hAllEq : ⁅x, y⁆ = ((Finset.univ : Finset (rp2Inc v)).toList.map
      fun e => singleEdge e ⁅x e, y e⁆).prod := by
    funext e
    rw [hEvalProd _ (Finset.nodup_toList _) e]
    simp only [Finset.mem_toList, Finset.mem_univ, ↓reduceIte]; rfl
  rw [hAllEq]
  exact hProdMem _

/-- **HEADLINE THEOREM 2A (`rp2_faceGauge_glue`, `18a-char-gauge.md`):**
Whenever a pair `(T₀, T₁)` has local triangular gauge lifts `R f` on all 10 faces of `ℝP²` (even
with noncommuting local edge gauges!), the explicit global 4-face ordered product
`G = R₄ R₅ R₇⁻¹ R₆` simultaneously transforms `T₀ v` to `T₁ v` at ALL SIX sites `v : Fin 6`! -/
theorem rp2_faceGauge_glue {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (T₀ T₁ : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v))
    (R : ∀ f : Fin 10, FaceGaugeLift T₀ T₁ f) :
    ∀ v : Fin 6, siteGaugeAct v (rp2GlobalGauge (fun f => (R f).g)) (T₀ v) = T₁ v := by
  intro v
  let r (f : Fin 10) : LocalWireGauge K Dom v := resGauge v (R f).g
  let Gedge (e : rp2Inc v) : Subgroup (Matrix.GeneralLinearGroup (Dom e.val) K) :=
    Subgroup.closure ({(R (rp2EdgeFace1 e.val)).g e.val, (R (rp2EdgeFace2 e.val)).g e.val} : Set _)
  let Hv : Subgroup (LocalWireGauge K Dom v) :=
    Subgroup.closure { x | ∃ (i k : Fin 10), v ∈ rp2FaceAt i ∧ v ∈ rp2FaceAt k ∧ x = (r k)⁻¹ * r i }
  have hEdgeMem : ∀ (f : Fin 10) (e : rp2Inc v), r f e ∈ Gedge e := by
    intro f e
    by_cases hIn : e.val ∈ rp2FaceIntEdges f
    · rcases (rp2_link_isolation v e.val e.2).2.2.2.2.1 f hIn with rfl | rfl
      · exact Subgroup.subset_closure (by simp [r, resGauge])
      · exact Subgroup.subset_closure (by simp [r, resGauge])
    · have h1 : r f e = 1 := (R f).hSupp e.val hIn
      rw [h1]; exact (Gedge e).one_mem
  have hNotMem : ∀ (f : Fin 10), v ∉ rp2FaceAt f → r f = 1 := by
    intro f hvNot; funext e
    refine (R f).hSupp e.val fun hIn => hvNot ?_
    have hE := (Finset.mem_filter.mp e.2).2
    have hF := (Finset.mem_filter.mp hIn).2
    rcases hE with h1 | h2
    · exact h1 ▸ hF.1
    · exact h2 ▸ hF.2
  have hLocalGlob : resGauge v (rp2GlobalGauge (fun f => (R f).g)) =
      r 4 * r 5 * (r 7)⁻¹ * r 6 := by
    simp only [rp2GlobalGauge, map_mul, map_inv, r]
  change localSiteAct v (resGauge v (rp2GlobalGauge (fun f => (R f).g))) (T₀ v) = T₁ v
  rw [hLocalGlob]
  rcases edgeDerived_le_localStab T₀ T₁ R v with ⟨hFix, hCommInH⟩
  fin_cases v
  · -- v = 0 ∈ F₄, 0 ∉ F₅, F₆, F₇
    have h5 : r 5 = 1 := hNotMem 5 (by decide)
    have h6 : r 6 = 1 := hNotMem 6 (by decide)
    have h7 : r 7 = 1 := hNotMem 7 (by decide)
    rw [h5, h6, h7, inv_one, mul_one, mul_one, mul_one]
    exact (R 4).hAct 0 (by decide)
  · -- v = 1 ∈ F₅, F₆, F₇, 1 ∉ F₄
    have h4 : r 4 = 1 := hNotMem 4 (by decide)
    rw [h4, one_mul, mul_assoc, localSiteAct_mul]
    have hStab : (r 7)⁻¹ * r 6 ∈ Hv :=
      Subgroup.subset_closure ⟨6, 7, by decide, by decide, rfl⟩
    rw [hFix _ hStab]
    exact (R 5).hAct 1 (by decide)
  · -- v = 2 ∈ F₅, 2 ∉ F₄, F₆, F₇
    have h4 : r 4 = 1 := hNotMem 4 (by decide)
    have h6 : r 6 = 1 := hNotMem 6 (by decide)
    have h7 : r 7 = 1 := hNotMem 7 (by decide)
    rw [h4, h6, h7, inv_one, one_mul, mul_one, mul_one]
    exact (R 5).hAct 2 (by decide)
  · -- v = 3 ∈ F₆, 3 ∉ F₄, F₅, F₇
    have h4 : r 4 = 1 := hNotMem 4 (by decide)
    have h5 : r 5 = 1 := hNotMem 5 (by decide)
    have h7 : r 7 = 1 := hNotMem 7 (by decide)
    rw [h4, h5, h7, inv_one, one_mul, one_mul, one_mul]
    exact (R 6).hAct 3 (by decide)
  · -- v = 4 ∈ F₄, F₆, F₇, 4 ∉ F₅
    have h5 : r 5 = 1 := hNotMem 5 (by decide)
    rw [h5, mul_one, mul_assoc, localSiteAct_mul]
    have hStab : (r 7)⁻¹ * r 6 ∈ Hv :=
      Subgroup.subset_closure ⟨6, 7, by decide, by decide, rfl⟩
    rw [hFix _ hStab]
    exact (R 4).hAct 4 (by decide)
  · -- v = 5 ∈ F₄, F₅, F₇, 5 ∉ F₆: uses the noncommuting isolated commutator `⁅r 5, (r 7)⁻¹⁆ ∈ Hv`!
    have h6 : r 6 = 1 := hNotMem 6 (by decide)
    rw [h6, mul_one, mul_assoc]
    have hRew : r 5 * (r 7)⁻¹ = ⁅r 5, (r 7)⁻¹⁆ * ((r 7)⁻¹ * r 5) := by
      simp [commutatorElement_def, mul_assoc]
    have hCommMem : ⁅r 5, (r 7)⁻¹⁆ ∈ Hv :=
      hCommInH (r 5) (r 7)⁻¹ (hEdgeMem 5) (fun e => (Gedge e).inv_mem (hEdgeMem 7 e))
    have hDiffMem : (r 7)⁻¹ * r 5 ∈ Hv :=
      Subgroup.subset_closure ⟨5, 7, by decide, by decide, rfl⟩
    have hProdMem : r 5 * (r 7)⁻¹ ∈ Hv := hRew ▸ Hv.mul_mem hCommMem hDiffMem
    rw [localSiteAct_mul, hFix _ hProdMem]
    exact (R 4).hAct 5 (by decide)

/-- **HEADLINE THEOREM 2B (`localTriangularGauge_entails`, `18a-char-gauge.md`):**
Over ANY field `K` and arbitrary finite wire dimensions `Dom`, if `(T₀, T₁)` is locally
triangularly gauge-equivalent on every one of the 10 faces of `ℝP²` (even with noncommuting local
edge gauges), then their closed full contractions are EQUAL! -/
theorem localTriangularGauge_entails {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (T₀ T₁ : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v))
    (hLoc : LocallyTriangularGaugeEquiv T₀ T₁) :
    evalFullTNK rp2Inc T₀ ∅ = evalFullTNK rp2Inc T₁ ∅ := by
  let R : ∀ f : Fin 10, FaceGaugeLift T₀ T₁ f := fun f => Classical.choice (hLoc f)
  let G := rp2GlobalGauge (fun f => (R f).g)
  have hEqT : T₁ = fun v => siteGaugeAct v G (T₀ v) :=
    funext fun v => (rp2_faceGauge_glue T₀ T₁ R v).symm
  rw [hEqT, evalFullTNK_siteGaugeAct G T₀]

/-- **HEADLINE THEOREM 2C (`rp2_twin_not_locallyTriangularGaugeEquiv`, `18a-char-gauge.md`):**
Every genuine separating twin on the 6-site, 10-face `ℝP²` triangulation over ANY field `K` MUST
fail local triangular gauge equivalence on at least one triangular face! -/
theorem rp2_twin_not_locallyTriangularGaugeEquiv {K : Type} [Field K]
    (tw : HyperTNTwinK K rp2Inc rp2Prem) :
    ¬ LocallyTriangularGaugeEquiv tw.T₁ tw.T₂ :=
  fun hLoc => tw.fullNeq (localTriangularGauge_entails tw.T₁ tw.T₂ hLoc)

end LocalTriangularGauge

end Causality.R18.RP2TenWireWheelAndGauge
