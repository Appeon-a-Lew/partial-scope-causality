import Causality.TCDichotomyAndLinearGenInv

/-!
# Field-Generic Soundness of the Syntactic TN Core & an Incompleteness Witness (`TCSyntacticCoreFieldSound`)

The only genuinely syntactic (recursively enumerable) tensor-network fragments of the library are the
equational calculi `GenInvTNEq` (`TCGeneralTNGenInv`) and its linear extension `LinearGenInvTNEq`
(`TCDichotomyAndLinearGenInv`); the trace axiom `GenInvTNTraceEq` is equivalent to the semantic
oracle `HyperTNEntails` (`TCPureCoreCollapse`).

This module proves that the syntactic core is **incomplete** for real hypergraph entailment.

## Part 1 — Field-generic semantics
* `exists_generalized_inverse_field`: every matrix over any field has a `{1}`-inverse.
* `GenInvChoice K`: an *arbitrary* choice of `{1}`-inverse for every finite matrix over `K`
  (`GenInvChoice.canonical K` exists for every field).
* `evalExprK gi T₁ T₂`: semantics of `TNExpr` over `K` (generalized inverses chosen by `gi`).
* `GenInvTNEq.soundK`: every `GenInvTNEq` derivation is sound over every field `K` and every choice
  `gi` of `{1}`-inverses.
* `evalLinearExprK`, `LinearGenInvTNEq.soundK`: the same for `LinearGenInvTNEq` over every field
  `K` that is an `ℝ`-algebra (real scalars `c` act through `algebraMap ℝ K`; `smul_cancel` uses
  that `algebraMap ℝ K c ≠ 0` for `c ≠ 0`).
* `not_genInvTNEq_of_twinK`, `not_linearGenInvTNEq_of_twinK`: a `K`-twin (`K`-valued factor tensors
  agreeing on all premises with different full contractions) refutes derivability.
* `HyperTNEntailsK K` (entailment over a field `K`; `hyperTNEntailsK_real_iff` : at `ℝ` it is
  `HyperTNEntails`), `genInvTNEq_to_hyperTNEntailsK` (a `GenInvTNEq` derivation gives entailment
  over EVERY field) and `linearGenInvTNEq_to_hyperTNEntailsK` (over every `ℝ`-algebra field).

## Part 2 — The witness (`cubeInc`, `cubePrem`)
Four leg-less factor blocks `E = Fin 4` (each factor is a scalar `t_e`) and the four premises
"product of three of the four factors". Over `ℝ` the full contraction `t₀t₁t₂t₃` is entailed,
because `(t₀t₁t₂t₃)³` is the product of the four premise values and `x ↦ x³` is injective on `ℝ`
(`cube_hyperTNEntails`). Over `ℂ` the twin `T₁ ≡ 1`, `T₂ ≡ ζ` (`ζ` a primitive cube root of unity)
agrees on every premise (`ζ³ = 1`) but has full contraction `ζ⁴ = ζ ≠ 1`.

* `exists_complex_cube_root`, `cube_twin_facts`, `cube_not_hyperTNEntailsK_complex`.
* `cube_not_genInvTNEq`, `cube_not_linearGenInvTNEq`: no derivation in either syntactic calculus.
* `cube_syntactic_incompleteness`: the headline conjunction.

Epistemic note: the separation is elementary (uniqueness of odd real roots versus a lattice-index-3
obstruction: `1_E ∉ ℤ-span` of the premise indicator vectors while `3·1_E` is in it). It shows the
equational core does not capture real-closed-field reasoning; an added "odd-root" rule would remove
this particular witness. The statement is at the hypergraph `(inc, Prem)` level only; no
graph-level (`PGIdentifiable`) separation is claimed here.
-/

set_option autoImplicit false

open scoped BigOperators Classical Matrix

namespace Causality
namespace TCSyntacticCoreFieldSound

open TCGeneralTNGenInv TCDichotomyAndLinearGenInv

set_option linter.unusedSectionVars false

/-! ### Part 1: Field-generic generalized inverses and semantics -/

section FieldGenInv

/-- Every finite matrix over any field admits a `{1}`-inverse `G` with `A * G * A = A`
(same proof as the real `exists_generalized_inverse`, via linear complements). -/
theorem exists_generalized_inverse_field {K : Type} [Field K]
    {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n K) :
    ∃ G : Matrix n m K, A * G * A = A := by
  classical
  let f : (n → K) →ₗ[K] (m → K) := Matrix.toLin' A
  obtain ⟨K', hK'⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  obtain ⟨R', hR'⟩ := Submodule.exists_isCompl (LinearMap.range f)
  let fK : K' →ₗ[K] LinearMap.range f := f.rangeRestrict.comp K'.subtype
  have hinj : Function.Injective fK := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hfx : f x.val = 0 := by
      have h1 : fK x = 0 := LinearMap.mem_ker.mp hx
      exact congrArg Subtype.val h1
    have hmem : x.val ∈ LinearMap.ker f ⊓ K' := ⟨LinearMap.mem_ker.mpr hfx, x.property⟩
    rw [hK'.inf_eq_bot] at hmem
    exact Subtype.ext ((Submodule.mem_bot K).mp hmem)
  have hsurj : Function.Surjective fK := by
    rintro ⟨y, v, rfl⟩
    have hv : v ∈ LinearMap.ker f ⊔ K' := by rw [hK'.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hv
    refine ⟨⟨v₂, hv₂⟩, Subtype.ext ?_⟩
    change f v₂ = f (v₁ + v₂)
    rw [map_add, LinearMap.mem_ker.mp hv₁, zero_add]
  let e : K' ≃ₗ[K] LinearMap.range f := LinearEquiv.ofBijective fK ⟨hinj, hsurj⟩
  let proj : (m → K) →ₗ[K] LinearMap.range f := Submodule.projectionOnto (LinearMap.range f) R' hR'
  let g : (m → K) →ₗ[K] (n → K) := K'.subtype.comp (e.symm.toLinearMap.comp proj)
  let G : Matrix n m K := Matrix.toLin'.symm g
  refine ⟨G, ?_⟩
  apply Matrix.toLin'.injective
  have hGlin : Matrix.toLin' G = g := Matrix.toLin'.apply_symm_apply g
  have hcomp : Matrix.toLin' (A * G * A) = f.comp (g.comp f) := by
    simp only [f, Matrix.toLin'_mul, hGlin, LinearMap.comp_assoc]
  rw [hcomp]
  apply LinearMap.ext
  intro v
  change f (g (f v)) = f v
  have hp : proj (f v) = ⟨f v, ⟨v, rfl⟩⟩ :=
    Submodule.projectionOnto_apply_left hR' ⟨f v, ⟨v, rfl⟩⟩
  have h1 : g (f v) = K'.subtype (e.symm ⟨f v, ⟨v, rfl⟩⟩) := by
    simp only [g, LinearMap.comp_apply, hp]
    rfl
  rw [h1]
  have h2 : f (K'.subtype (e.symm ⟨f v, ⟨v, rfl⟩⟩)) = (e (e.symm ⟨f v, ⟨v, rfl⟩⟩)).val := rfl
  rw [h2, e.apply_symm_apply]

/-- An arbitrary choice of `{1}`-inverse for every finite matrix over `K`. -/
structure GenInvChoice (K : Type) [Field K] : Type 1 where
  inv : ∀ {m n : Type} [Fintype m] [Fintype n], Matrix m n K → Matrix n m K
  spec : ∀ {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n K), A * inv A * A = A

/-- A canonical (choice-based) `{1}`-inverse selection over any field. -/
noncomputable def GenInvChoice.canonical (K : Type) [Field K] : GenInvChoice K where
  inv := fun A => Classical.choose (exists_generalized_inverse_field A)
  spec := fun A => Classical.choose_spec (exists_generalized_inverse_field A)

end FieldGenInv

section FieldSemantics

variable {K : Type} [Field K]

/-- `K`-valued tensor on open hypergraph legs `S`. -/
abbrev HNTensorK (K : Type) {L : Type} (Dom : L → Type) (S : Finset L) : Type :=
  LegAssign Dom S → K

/-- View a `K`-tensor on disjoint `R ∪ C` as a `K`-matrix. -/
noncomputable def tnToMatrixK {L : Type} [DecidableEq L] {Dom : L → Type} {R C : Finset L}
    (_hRC : Disjoint R C) (M : HNTensorK K Dom (R ∪ C)) :
    Matrix (LegAssign Dom R) (LegAssign Dom C) K :=
  Matrix.of fun r c => M (mergeLeg r c)

/-- Sub-network contraction over `K` (verbatim analogue of `evalSubTN`). -/
noncomputable def evalSubTNK {E L : Type} [DecidableEq L] {Dom : L → Type}
    [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, HNTensorK K Dom (inc e))
    (A : Finset E) (O : Finset L) : HNTensorK K Dom O :=
  fun x =>
    ∑ w : LegAssign Dom ((A.biUnion inc) \ O),
      ∏ e : A, T e.val (fun l =>
        if h : l.val ∈ O then x ⟨l.val, h⟩
        else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)

/-- Full contraction over `K`. -/
noncomputable def evalFullTNK {E L : Type} [Fintype E] [DecidableEq L] {Dom : L → Type}
    [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, HNTensorK K Dom (inc e)) (O : Finset L) : HNTensorK K Dom O :=
  evalSubTNK inc T Finset.univ O

/-- At `K = ℝ` the field-generic contraction is literally the library's `evalSubTN`. -/
theorem evalSubTN_eq_evalSubTNK_real {E L : Type} [DecidableEq L] {Dom : L → Type}
    [∀ l, Fintype (Dom l)] (inc : E → Finset L) (T : ∀ e : E, HNTensor Dom (inc e))
    (A : Finset E) (O : Finset L) :
    evalSubTN inc T A O = evalSubTNK (K := ℝ) inc T A O := rfl

/-- Field-generic semantics of `TNExpr`, with generalized inverses chosen by `gi`. -/
noncomputable def evalExprK (gi : GenInvChoice K) {E L : Type} [DecidableEq L] {Dom : L → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {inc : E → Finset L}
    (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e)) :
    ∀ {S : Finset L}, TNExpr inc S → HNTensorK K Dom S
  | _, .factor e m => if m then T₂ e else T₁ e
  | _, .one => fun _ => 1
  | _, .cast h e => fun x => evalExprK gi T₁ T₂ e (castLeg h.symm x)
  | _, .mul e₁ e₂ => fun x =>
      evalExprK gi T₁ T₂ e₁ (restrictLeg Finset.subset_union_left x) *
      evalExprK gi T₁ T₂ e₂ (restrictLeg Finset.subset_union_right x)
  | _, .sumOut (S := S) W e => fun x =>
      ∑ w : LegAssign Dom (S ∩ W),
        evalExprK gi T₁ T₂ e (fun l =>
          if h : l.val ∈ W then w ⟨l.val, Finset.mem_inter.mpr ⟨l.2, h⟩⟩
          else x ⟨l.val, Finset.mem_sdiff.mpr ⟨l.2, h⟩⟩)
  | _, .genInvContr (R := R) (C := C) hRC _ _ _ e₁ body e₂ => fun x =>
      let G := gi.inv (tnToMatrixK hRC (evalExprK gi T₁ T₂ body))
      let x₁ := restrictLeg Finset.subset_union_left x
      let x₂ := restrictLeg Finset.subset_union_right x
      ∑ c : LegAssign Dom C, ∑ r : LegAssign Dom R,
        evalExprK gi T₁ T₂ e₁ (mergeLeg x₁ c) * G c r * evalExprK gi T₁ T₂ e₂ (mergeLeg r x₂)

private lemma evalExprK_listProdExpr (gi : GenInvChoice K) {E L : Type} [DecidableEq E]
    [DecidableEq L] {Dom : L → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (inc : E → Finset L) (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e)) (m : Bool)
    (l : List E) (hnodup : l.Nodup) (x : LegAssign Dom (l.toFinset.biUnion inc)) :
    evalExprK gi T₁ T₂ (listProdExpr inc m l) x =
      ∏ e : l.toFinset, (if m then T₂ e.val else T₁ e.val)
        (restrictLeg (Finset.subset_biUnion_of_mem inc e.2) x) := by
  induction l with
  | nil =>
    simp only [listProdExpr, evalExprK]
    exact (Finset.prod_eq_one fun e _ => False.elim (by simpa using e.2)).symm
  | cons a tl ih =>
    rw [List.nodup_cons] at hnodup
    have ha_not : a ∉ tl.toFinset := by simpa using hnodup.1
    dsimp only [listProdExpr, evalExprK]
    rw [ih hnodup.2]
    let eOpt : Option ↥tl.toFinset ≃ ↥(a :: tl).toFinset :=
      { toFun := fun o => match o with
          | none => ⟨a, List.mem_toFinset.mpr (List.mem_cons_self ..)⟩
          | some x => ⟨x.val, List.mem_toFinset.mpr (List.mem_cons_of_mem a (List.mem_toFinset.mp x.2))⟩
        invFun := fun y =>
          if h : y.val = a then none
          else some ⟨y.val, List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp y.2)).resolve_left h)⟩
        left_inv := fun o => by
          cases o with
          | none => simp
          | some x =>
            have hne : x.val ≠ a := fun h => ha_not (h ▸ x.2)
            simp [hne]
        right_inv := fun y => by
          by_cases h : y.val = a
          · simp [h]; exact Subtype.ext h.symm
          · simp [h] }
    rw [← Equiv.prod_comp eOpt, Fintype.prod_option]
    rfl

lemma evalExprK_finsetProdExpr (gi : GenInvChoice K) {E L : Type} [DecidableEq E] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (inc : E → Finset L) (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e)) (A : Finset E) (m : Bool)
    (x : LegAssign Dom (A.biUnion inc)) :
    evalExprK gi T₁ T₂ (finsetProdExpr inc A m) x =
      ∏ e : A, (if m then T₂ e.val else T₁ e.val)
        (restrictLeg (Finset.subset_biUnion_of_mem inc e.2) x) := by
  unfold finsetProdExpr
  dsimp only [evalExprK]
  rw [evalExprK_listProdExpr gi inc T₁ T₂ m A.toList (Finset.nodup_toList A)]
  have hmem : ∀ e, e ∈ A.toList.toFinset ↔ e ∈ A := fun e => by simp
  refine Finset.prod_bij (fun e _ => ⟨e.val, (hmem e.val).mp e.2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun e₁ _ e₂ _ h => Subtype.ext (Subtype.mk.inj h))
    (fun e _ => ⟨⟨e.val, (hmem e.val).mpr e.2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
    (fun e _ => rfl)

lemma evalExprK_subExpr (gi : GenInvChoice K) {E L : Type} [DecidableEq E] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (inc : E → Finset L) (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e))
    (A : Finset E) (O : Finset L) (hO : O ⊆ A.biUnion inc) (m : Bool) :
    evalExprK gi T₁ T₂ (subExpr inc A O hO m) = evalSubTNK inc (if m then T₂ else T₁) A O := by
  funext x
  unfold subExpr evalSubTNK
  dsimp only [evalExprK]
  have hInter : A.biUnion inc ∩ (A.biUnion inc \ O) = A.biUnion inc \ O :=
    Finset.inter_eq_right.mpr Finset.sdiff_subset
  rw [← Equiv.sum_comp (equivLeg (Dom := Dom) hInter).symm]
  apply Finset.sum_congr rfl; intro w _
  rw [evalExprK_finsetProdExpr]
  apply Finset.prod_congr rfl; intro e _
  have hT : (if m then T₂ e.val else T₁ e.val) = (if m then T₂ else T₁) e.val := by cases m <;> rfl
  rw [hT]; apply congrArg ((if m then T₂ else T₁) e.val); funext l
  dsimp only [restrictLeg, castLeg, equivLeg]
  have hlU : l.val ∈ A.biUnion inc := Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩
  by_cases hlO : l.val ∈ O
  · have hlNot : l.val ∉ A.biUnion inc \ O := fun h => (Finset.mem_sdiff.mp h).2 hlO
    simp [hlO, hlNot]
  · have hlIn : l.val ∈ A.biUnion inc \ O := Finset.mem_sdiff.mpr ⟨hlU, hlO⟩
    simp [hlO, hlIn, castLeg]

lemma evalExprK_fullExpr (gi : GenInvChoice K) {E L : Type} [Fintype E] [DecidableEq E]
    [DecidableEq L] {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (inc : E → Finset L) (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e)) (m : Bool) :
    evalExprK gi T₁ T₂ (fullExpr inc m) = evalFullTNK inc (if m then T₂ else T₁) ∅ :=
  evalExprK_subExpr gi inc T₁ T₂ Finset.univ ∅ (Finset.empty_subset _) m

/-- **Field-generic soundness of `GenInvTNEq`:** every derivation is valid over every field `K`,
every finite leg domain, all `K`-valued factor tensors agreeing on the premises, and every choice
`gi` of `{1}`-inverses. Only commutative-ring laws, `M * G * M = M`, and the functional dependence
of `G` on `M` are used. -/
theorem GenInvTNEq.soundK (gi : GenInvChoice K) {E L : Type} [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e)}
    (hPrem : ∀ p ∈ Prem, evalSubTNK inc T₁ p.1 p.2 = evalSubTNK inc T₂ p.1 p.2)
    {S : Finset L} {e₁ e₂ : TNExpr inc S}
    (h : GenInvTNEq inc Prem e₁ e₂) :
    evalExprK gi T₁ T₂ e₁ = evalExprK gi T₁ T₂ e₂ := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cast_congr h _ ih => funext x; dsimp only [evalExprK]; rw [ih]
  | cast_rfl _ => funext x; rfl
  | cast_cast h₁ h₂ e => funext x; dsimp only [evalExprK]; rw [castLeg_castLeg]
  | mul_congr _ _ ih₁ ih₂ => funext x; dsimp only [evalExprK]; rw [ih₁, ih₂]
  | sumOut_congr W _ ih => funext x; dsimp only [evalExprK]; simp_rw [ih]
  | genInv_congr _ _ _ _ _ _ _ ih₁ ih₂ ih₃ =>
    funext x; dsimp only [evalExprK]
    rw [ih₁, ih₂, ih₃]
  | mul_comm a b =>
    funext x; dsimp only [evalExprK]; rw [_root_.mul_comm]; congr 1
  | mul_assoc a b c =>
    funext x; dsimp only [evalExprK]; rw [_root_.mul_assoc]; congr 1
  | mul_one a =>
    funext x; dsimp only [evalExprK]; rw [_root_.mul_one]; congr 1
  | @sumOut_empty S e =>
    funext x; dsimp only [evalExprK]
    have hE : S ∩ (∅ : Finset L) = ∅ := Finset.inter_empty S
    rw [← Equiv.sum_comp (equivLeg (Dom := Dom) hE).symm]
    have huniq : (Finset.univ : Finset (LegAssign Dom ∅)) = {emptyLegAssign} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext l; exact False.elim (Finset.notMem_empty l.val l.2)
    rw [huniq, Finset.sum_singleton]; apply congrArg (evalExprK gi T₁ T₂ e); funext l; simp [castLeg]
  | @sumOut_sumOut S W₁ W₂ e =>
    funext x; dsimp only [evalExprK]
    have hdisj : Disjoint ((S \ W₁) ∩ W₂) (S ∩ W₁) :=
      Finset.disjoint_left.mpr fun v hv1 hv2 => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv1).1).2 (Finset.mem_inter.mp hv2).2
    have hU : ((S \ W₁) ∩ W₂) ∪ (S ∩ W₁) = S ∩ (W₁ ∪ W₂) := by
      ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (splitLeg hdisj),
      ← Equiv.sum_comp (equivLeg (Dom := Dom) hU).symm]
    apply Finset.sum_congr rfl; intro w _
    congr 1; funext l
    dsimp only [splitLeg, equivLeg, castLeg, restrictLeg]
    by_cases h1 : l.val ∈ W₁
    · have h12 : l.val ∈ W₁ ∪ W₂ := Finset.mem_union_left W₂ h1
      simp [h1, h12, restrictLeg, castLeg]
    · by_cases h2 : l.val ∈ W₂
      · have h12 : l.val ∈ W₁ ∪ W₂ := Finset.mem_union_right W₁ h2
        simp [h1, h2, h12, restrictLeg, castLeg]
      · have h12 : l.val ∉ W₁ ∪ W₂ := fun h => (Finset.mem_union.mp h).elim h1 h2
        simp [h1, h2, h12]
  | @sumOut_mul_pull_left S₁ S₂ W hdisj a b =>
    funext x; dsimp only [evalExprK]
    have hEq : (S₁ ∪ S₂) ∩ W = S₂ ∩ W := by
      ext v; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hW⟩
        · exact absurd hW (Finset.disjoint_left.mp hdisj h1)
        · exact ⟨h2, hW⟩
      · rintro ⟨h2, hW⟩; exact ⟨Or.inr h2, hW⟩
    rw [Finset.mul_sum, ← Equiv.sum_comp (equivLeg (Dom := Dom) hEq).symm]
    apply Finset.sum_congr rfl; intro w _
    apply congrArg₂ (· * ·)
    · apply congrArg (evalExprK gi T₁ T₂ a); funext l
      have hlNotW : l.val ∉ W := Finset.disjoint_left.mp hdisj l.2
      simp [restrictLeg, castLeg, hlNotW]
    · apply congrArg (evalExprK gi T₁ T₂ b); funext l
      dsimp only [restrictLeg, castLeg, equivLeg]
      by_cases hlW : l.val ∈ W <;> simp [hlW, castLeg]
  | sumOut_cast h W e =>
    subst h; funext x; rfl
  | mul_cast_left h a b =>
    subst h; funext x; rfl
  | mul_cast_right h a b =>
    subst h; funext x; rfl
  | @premiseSwap A O hP hO =>
    rw [evalExprK_subExpr, evalExprK_subExpr]
    simpa using hPrem (A, O) hP
  | @genInv_self R C hRC body =>
    funext x; dsimp only [evalExprK]
    set M := tnToMatrixK hRC (evalExprK gi T₁ T₂ body)
    set G := gi.inv M
    have hG : M * G * M = M := gi.spec M
    have hentry := congrFun (congrFun hG (restrictLeg Finset.subset_union_left x))
      (restrictLeg Finset.subset_union_right x)
    have hrew : (M * G * M) (restrictLeg Finset.subset_union_left x) (restrictLeg Finset.subset_union_right x) =
        ∑ c : LegAssign Dom C, ∑ r : LegAssign Dom R,
          evalExprK gi T₁ T₂ body (mergeLeg (restrictLeg Finset.subset_union_left x) c) * G c r *
          evalExprK gi T₁ T₂ body (mergeLeg r (restrictLeg Finset.subset_union_right x)) := by
      simp only [Matrix.mul_apply, M, tnToMatrixK, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [← hrew, hentry]
    simp [M, tnToMatrixK, mergeLeg_restrictLeg]
  | @genInv_mul_left U S₁ S₂ R C hRC hS₁C hRS₂ h12 hUC hUS₂ u e₁ body e₂ =>
    funext x; dsimp only [evalExprK]
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
    rw [← _root_.mul_assoc, ← _root_.mul_assoc]; congr 2
    have h1 : restrictLeg Finset.subset_union_left x =
        restrictLeg Finset.subset_union_left
          (castLeg (Finset.union_assoc U S₁ C)
            (mergeLeg (restrictLeg Finset.subset_union_left (castLeg (Finset.union_assoc U S₁ S₂).symm x)) c)) := by
      funext l; simp [restrictLeg, castLeg, mergeLeg, l.2]
    have h2 : mergeLeg (restrictLeg Finset.subset_union_left (restrictLeg Finset.subset_union_right x)) c =
        restrictLeg Finset.subset_union_right
          (castLeg (Finset.union_assoc U S₁ C)
            (mergeLeg (restrictLeg Finset.subset_union_left (castLeg (Finset.union_assoc U S₁ S₂).symm x)) c)) := by
      funext l; dsimp only [restrictLeg, castLeg, mergeLeg]
      by_cases hlS1 : l.val ∈ S₁
      · simp [hlS1]
      · have hlC : l.val ∈ C := (Finset.mem_union.mp l.2).resolve_left hlS1
        have hlNotU : l.val ∉ U := Finset.disjoint_right.mp hUC hlC
        simp [hlS1, hlNotU]
    rw [h1, h2]
  | @genInv_mul_right S₁ S₂ V R C hRC hS₁C hRS₂ h12 hRV hS₁V e₁ body e₂ v =>
    funext x; dsimp only [evalExprK]
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro c _
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro r _
    rw [_root_.mul_assoc]; congr 1
    have h1 : mergeLeg r (restrictLeg Finset.subset_union_right (restrictLeg Finset.subset_union_left x)) =
        restrictLeg Finset.subset_union_left
          (castLeg (Finset.union_assoc R S₂ V).symm
            (mergeLeg r (restrictLeg Finset.subset_union_right (castLeg (Finset.union_assoc S₁ S₂ V) x)))) := by
      rfl
    have h2 : restrictLeg Finset.subset_union_right x =
        restrictLeg Finset.subset_union_right
          (castLeg (Finset.union_assoc R S₂ V).symm
            (mergeLeg r (restrictLeg Finset.subset_union_right (castLeg (Finset.union_assoc S₁ S₂ V) x)))) := by
      funext l; have hlNotR : l.val ∉ R := Finset.disjoint_right.mp hRV l.2
      simp [restrictLeg, castLeg, mergeLeg, hlNotR]
    rw [h1, h2]
  | @genInv_sumOut_left S₁ S₂ R C hRC hS₁C hRS₂ h12 W hWC hWS₂ e₁ body e₂ =>
    funext x; dsimp only [evalExprK]
    have hEq1 : (S₁ ∪ S₂) ∩ W = S₁ ∩ W := by
      ext v; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hW⟩
        · exact ⟨h1, hW⟩
        · exact absurd h2 (Finset.disjoint_left.mp hWS₂ hW)
      · rintro ⟨h1, hW⟩; exact ⟨Or.inl h1, hW⟩
    have hEq2 : (S₁ ∪ C) ∩ W = S₁ ∩ W := by
      ext v; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hW⟩
        · exact ⟨h1, hW⟩
        · exact absurd h2 (Finset.disjoint_left.mp hWC hW)
      · rintro ⟨h1, hW⟩; exact ⟨Or.inl h1, hW⟩
    rw [← Equiv.sum_comp (equivLeg (Dom := Dom) hEq1).symm, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    rw [Finset.sum_mul, Finset.sum_mul, ← Equiv.sum_comp (equivLeg (Dom := Dom) hEq2).symm]
    apply Finset.sum_congr rfl; intro w _
    congr 2
    · apply congrArg (evalExprK gi T₁ T₂ e₁); funext l
      dsimp only [restrictLeg, castLeg, mergeLeg, equivLeg]
      by_cases hlW : l.val ∈ W
      · have hlNotC : l.val ∉ C := Finset.disjoint_left.mp hWC hlW
        have hlS1 : l.val ∈ S₁ := (Finset.mem_union.mp l.2).resolve_right hlNotC
        simp [hlW, hlS1, castLeg]
      · by_cases hlS1 : l.val ∈ S₁
        · have hlS1W : l.val ∈ S₁ \ W := Finset.mem_sdiff.mpr ⟨hlS1, hlW⟩
          simp [hlW, hlS1, hlS1W]
        · have hlNotS1W : l.val ∉ S₁ \ W := fun h => hlS1 (Finset.mem_sdiff.mp h).1
          simp [hlW, hlS1, hlNotS1W]
    · funext l
      dsimp only [restrictLeg, castLeg, mergeLeg]
      by_cases hlR : l.val ∈ R
      · simp [hlR]
      · have hlS2 : l.val ∈ S₂ := (Finset.mem_union.mp l.2).resolve_left hlR
        have hlNotW : l.val ∉ W := Finset.disjoint_right.mp hWS₂ hlS2
        simp [hlR, hlNotW]
  | @genInv_sumOut_right S₁ S₂ R C hRC hS₁C hRS₂ h12 W hWR hWS₁ e₁ body e₂ =>
    funext x; dsimp only [evalExprK]
    have hEq1 : (S₁ ∪ S₂) ∩ W = S₂ ∩ W := by
      ext v; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hW⟩
        · exact absurd h1 (Finset.disjoint_left.mp hWS₁ hW)
        · exact ⟨h2, hW⟩
      · rintro ⟨h2, hW⟩; exact ⟨Or.inr h2, hW⟩
    have hEq2 : (R ∪ S₂) ∩ W = S₂ ∩ W := by
      ext v; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hW⟩
        · exact absurd h1 (Finset.disjoint_left.mp hWR hW)
        · exact ⟨h2, hW⟩
      · rintro ⟨h2, hW⟩; exact ⟨Or.inr h2, hW⟩
    rw [← Equiv.sum_comp (equivLeg (Dom := Dom) hEq1).symm, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    rw [Finset.mul_sum, ← Equiv.sum_comp (equivLeg (Dom := Dom) hEq2).symm]
    apply Finset.sum_congr rfl; intro w _
    apply congrArg₂ (· * ·)
    · apply congrArg (· * _); apply congrArg (evalExprK gi T₁ T₂ e₁); funext l
      dsimp only [restrictLeg, castLeg, mergeLeg]
      by_cases hlS1 : l.val ∈ S₁
      · have hlNotW : l.val ∉ W := Finset.disjoint_right.mp hWS₁ hlS1
        simp [hlS1, hlNotW]
      · simp [hlS1]
    · apply congrArg (evalExprK gi T₁ T₂ e₂); funext l
      dsimp only [restrictLeg, castLeg, mergeLeg, equivLeg]
      by_cases hlW : l.val ∈ W
      · have hlNotR : l.val ∉ R := Finset.disjoint_left.mp hWR hlW
        simp [hlW, hlNotR, castLeg]
      · by_cases hlR : l.val ∈ R
        · simp [hlW, hlR]
        · simp [hlW, hlR]

/-- **Twin criterion for `GenInvTNEq`:** a `K`-twin refutes syntactic derivability. -/
theorem not_genInvTNEq_of_twinK (gi : GenInvChoice K) {E L : Type} [Fintype E] [DecidableEq E]
    [DecidableEq L] {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e))
    (hPrem : ∀ p ∈ Prem, evalSubTNK inc T₁ p.1 p.2 = evalSubTNK inc T₂ p.1 p.2)
    (hFull : evalFullTNK inc T₁ ∅ ≠ evalFullTNK inc T₂ ∅) :
    ¬ GenInvTNEq inc Prem (fullExpr inc false) (fullExpr inc true) := by
  intro h
  have hs := GenInvTNEq.soundK gi hPrem h
  rw [evalExprK_fullExpr, evalExprK_fullExpr] at hs
  exact hFull (by simpa using hs)

end FieldSemantics

/-! ### Part 1b: Field-generic semantics of the linear extension (`K` an `ℝ`-algebra) -/

section LinearFieldSemantics

variable {K : Type} [Field K] [Algebra ℝ K]

/-- Semantics of `LinearTNExpr` over an `ℝ`-algebra field `K`; real scalars act via `algebraMap`. -/
noncomputable def evalLinearExprK (gi : GenInvChoice K) {E L : Type} [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {inc : E → Finset L}
    (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e)) :
    ∀ {S : Finset L}, LinearTNExpr inc S → HNTensorK K Dom S
  | _, .factor e m => if m then T₂ e else T₁ e
  | _, .one => fun _ => 1
  | _, .zero _ => fun _ => 0
  | _, .cast h e => fun x => evalLinearExprK gi T₁ T₂ e (castLeg h.symm x)
  | _, .add e₁ e₂ => fun x => evalLinearExprK gi T₁ T₂ e₁ x + evalLinearExprK gi T₁ T₂ e₂ x
  | _, .smul c e => fun x => algebraMap ℝ K c * evalLinearExprK gi T₁ T₂ e x
  | _, .mul e₁ e₂ => fun x =>
      evalLinearExprK gi T₁ T₂ e₁ (restrictLeg Finset.subset_union_left x) *
      evalLinearExprK gi T₁ T₂ e₂ (restrictLeg Finset.subset_union_right x)
  | _, .sumOut (S := S) W e => fun x =>
      ∑ w : LegAssign Dom (S ∩ W),
        evalLinearExprK gi T₁ T₂ e (fun l =>
          if hlW : l.val ∈ W then w ⟨l.val, Finset.mem_inter.mpr ⟨l.2, hlW⟩⟩
          else x ⟨l.val, Finset.mem_sdiff.mpr ⟨l.2, hlW⟩⟩)
  | _, .genInvContr (R := R) (C := C) hRC _ _ _ e₁ body e₂ => fun x =>
      let G := gi.inv (tnToMatrixK hRC (evalLinearExprK gi T₁ T₂ body))
      ∑ c : LegAssign Dom C, ∑ r : LegAssign Dom R,
        evalLinearExprK gi T₁ T₂ e₁ (mergeLeg (restrictLeg Finset.subset_union_left x) c) *
        G c r *
        evalLinearExprK gi T₁ T₂ e₂ (mergeLeg r (restrictLeg Finset.subset_union_right x))

lemma evalLinearExprK_toLinear (gi : GenInvChoice K) {E L : Type} [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {inc : E → Finset L}
    (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e)) {S : Finset L} (e : TNExpr inc S) :
    evalLinearExprK gi T₁ T₂ (tnToLinear e) = evalExprK gi T₁ T₂ e := by
  induction e with
  | factor _ _ => rfl
  | one => rfl
  | cast h _ ih => funext x; dsimp only [tnToLinear, evalLinearExprK, evalExprK]; rw [ih]
  | mul _ _ ih₁ ih₂ => funext x; dsimp only [tnToLinear, evalLinearExprK, evalExprK]; rw [ih₁, ih₂]
  | sumOut W _ ih => funext x; dsimp only [tnToLinear, evalLinearExprK, evalExprK]; simp_rw [ih]
  | genInvContr _ _ _ _ _ _ _ ih₁ ih₂ ih₃ =>
    funext x; dsimp only [tnToLinear, evalLinearExprK, evalExprK]
    rw [ih₁, ih₂, ih₃]

/-- **Field-generic soundness of `LinearGenInvTNEq`** over every `ℝ`-algebra field `K` and every
choice of `{1}`-inverses. `smul_cancel` is sound because `algebraMap ℝ K c ≠ 0` for `c ≠ 0`. -/
theorem LinearGenInvTNEq.soundK (gi : GenInvChoice K) {E L : Type} [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e)}
    (hPrem : ∀ p ∈ Prem, evalSubTNK inc T₁ p.1 p.2 = evalSubTNK inc T₂ p.1 p.2)
    {S : Finset L} {e₁ e₂ : LinearTNExpr inc S}
    (h : LinearGenInvTNEq inc Prem e₁ e₂) :
    evalLinearExprK gi T₁ T₂ e₁ = evalLinearExprK gi T₁ T₂ e₂ := by
  induction h with
  | ofMonomial hm =>
    rw [evalLinearExprK_toLinear, evalLinearExprK_toLinear]
    exact GenInvTNEq.soundK gi hPrem hm
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cast_congr h _ ih => funext x; dsimp only [evalLinearExprK]; rw [ih]
  | add_congr _ _ ih₁ ih₂ => funext x; dsimp only [evalLinearExprK]; rw [ih₁, ih₂]
  | smul_congr c _ ih => funext x; dsimp only [evalLinearExprK]; rw [ih]
  | mul_congr _ _ ih₁ ih₂ => funext x; dsimp only [evalLinearExprK]; rw [ih₁, ih₂]
  | sumOut_congr W _ ih => funext x; dsimp only [evalLinearExprK]; simp_rw [ih]
  | genInv_congr _ _ _ _ _ _ _ ih₁ ih₂ ih₃ =>
    funext x; dsimp only [evalLinearExprK]
    rw [ih₁, ih₂, ih₃]
  | add_comm _ _ => funext x; dsimp only [evalLinearExprK]; ring
  | add_assoc _ _ _ => funext x; dsimp only [evalLinearExprK]; ring
  | add_zero _ => funext x; dsimp only [evalLinearExprK]; ring
  | add_neg_cancel _ =>
    funext x; dsimp only [evalLinearExprK]; rw [map_neg, map_one]; ring
  | smul_add _ _ _ => funext x; dsimp only [evalLinearExprK]; ring
  | add_smul _ _ _ => funext x; dsimp only [evalLinearExprK]; rw [map_add]; ring
  | mul_smul _ _ _ => funext x; dsimp only [evalLinearExprK]; rw [map_mul]; ring
  | one_smul _ => funext x; dsimp only [evalLinearExprK]; rw [map_one]; ring
  | zero_smul _ => funext x; dsimp only [evalLinearExprK]; rw [map_zero]; ring
  | smul_cancel c hc _ ih =>
    funext x
    have hx := congrFun ih x
    dsimp only [evalLinearExprK] at hx
    have hc' : algebraMap ℝ K c ≠ 0 := (map_ne_zero (algebraMap ℝ K)).mpr hc
    exact mul_left_cancel₀ hc' hx
  | mul_add_left _ _ _ => funext x; dsimp only [evalLinearExprK]; ring
  | mul_add_right _ _ _ => funext x; dsimp only [evalLinearExprK]; ring
  | mul_smul_left _ _ _ => funext x; dsimp only [evalLinearExprK]; ring
  | sumOut_add W _ _ =>
    funext x; dsimp only [evalLinearExprK]; rw [Finset.sum_add_distrib]
  | sumOut_smul W c _ =>
    funext x; dsimp only [evalLinearExprK]; rw [Finset.mul_sum]
  | genInv_add_left hRC _ _ _ _ _ _ _ =>
    funext x; dsimp only [evalLinearExprK]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro c _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r _; ring
  | genInv_add_right hRC _ _ _ _ _ _ _ =>
    funext x; dsimp only [evalLinearExprK]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro c _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r _; ring
  | genInv_smul_left hRC _ _ _ c _ _ _ =>
    funext x; dsimp only [evalLinearExprK]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ic _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ir _; ring
  | genInv_self hRC body =>
    funext x; dsimp only [evalLinearExprK]
    set M := tnToMatrixK hRC (evalLinearExprK gi T₁ T₂ body)
    set G := gi.inv M
    have hG : M * G * M = M := gi.spec M
    have hentry := congrFun (congrFun hG (restrictLeg Finset.subset_union_left x))
      (restrictLeg Finset.subset_union_right x)
    have hrew : (M * G * M) (restrictLeg Finset.subset_union_left x) (restrictLeg Finset.subset_union_right x) =
        ∑ c : LegAssign Dom _, ∑ r : LegAssign Dom _,
          evalLinearExprK gi T₁ T₂ body (mergeLeg (restrictLeg Finset.subset_union_left x) c) * G c r *
          evalLinearExprK gi T₁ T₂ body (mergeLeg r (restrictLeg Finset.subset_union_right x)) := by
      simp only [Matrix.mul_apply, M, tnToMatrixK, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [← hrew, hentry]
    simp [M, tnToMatrixK, mergeLeg_restrictLeg]

/-- **Twin criterion for `LinearGenInvTNEq`:** a twin over an `ℝ`-algebra field refutes derivability. -/
theorem not_linearGenInvTNEq_of_twinK (gi : GenInvChoice K) {E L : Type} [Fintype E]
    [DecidableEq E] [DecidableEq L] {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e))
    (hPrem : ∀ p ∈ Prem, evalSubTNK inc T₁ p.1 p.2 = evalSubTNK inc T₂ p.1 p.2)
    (hFull : evalFullTNK inc T₁ ∅ ≠ evalFullTNK inc T₂ ∅) :
    ¬ LinearGenInvTNEq inc Prem (tnToLinear (fullExpr inc false)) (tnToLinear (fullExpr inc true)) := by
  intro h
  have hs := LinearGenInvTNEq.soundK gi hPrem h
  rw [evalLinearExprK_toLinear, evalLinearExprK_toLinear,
    evalExprK_fullExpr, evalExprK_fullExpr] at hs
  exact hFull (by simpa using hs)

end LinearFieldSemantics

/-! ### Part 1c: Syntactic derivability implies entailment over every field -/

section UniversalFieldEntailment

/-- Hypergraph entailment over an arbitrary field `K` (`K`-valued factor tensors). -/
def HyperTNEntailsK (K : Type) [Field K] {E L : Type} [Fintype E] [DecidableEq E] [Fintype L]
    [DecidableEq L] (inc : E → Finset L) (Prem : Finset (Finset E × Finset L)) : Prop :=
  ∀ (Dom : L → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e)),
    (∀ p ∈ Prem, evalSubTNK inc T₁ p.1 p.2 = evalSubTNK inc T₂ p.1 p.2) →
    evalFullTNK inc T₁ ∅ = evalFullTNK inc T₂ ∅

/-- Over `K = ℝ` this is literally the library's `HyperTNEntails`. -/
theorem hyperTNEntailsK_real_iff {E L : Type} [Fintype E] [DecidableEq E] [Fintype L]
    [DecidableEq L] {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)} :
    HyperTNEntailsK ℝ inc Prem ↔ HyperTNEntails inc Prem := Iff.rfl

/-- **A `GenInvTNEq` derivation yields entailment over every field.** -/
theorem genInvTNEq_to_hyperTNEntailsK {E L : Type} [Fintype E] [DecidableEq E] [Fintype L]
    [DecidableEq L] {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (h : GenInvTNEq inc Prem (fullExpr inc false) (fullExpr inc true))
    (K : Type) [Field K] : HyperTNEntailsK K inc Prem := by
  intro Dom _ _ T₁ T₂ hPrem
  have hs := GenInvTNEq.soundK (GenInvChoice.canonical K) hPrem h
  rw [evalExprK_fullExpr, evalExprK_fullExpr] at hs
  simpa using hs

/-- **A `LinearGenInvTNEq` derivation yields entailment over every `ℝ`-algebra field.** -/
theorem linearGenInvTNEq_to_hyperTNEntailsK {E L : Type} [Fintype E] [DecidableEq E] [Fintype L]
    [DecidableEq L] {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (h : LinearGenInvTNEq inc Prem (tnToLinear (fullExpr inc false)) (tnToLinear (fullExpr inc true)))
    (K : Type) [Field K] [Algebra ℝ K] : HyperTNEntailsK K inc Prem := by
  intro Dom _ _ T₁ T₂ hPrem
  have hs := LinearGenInvTNEq.soundK (GenInvChoice.canonical K) hPrem h
  rw [evalLinearExprK_toLinear, evalLinearExprK_toLinear,
    evalExprK_fullExpr, evalExprK_fullExpr] at hs
  simpa using hs

end UniversalFieldEntailment

/-! ### Part 2: The cube-root witness -/

section CubeWitness

/-- Four leg-less factor blocks (no legs at all: `L = Empty`). -/
def cubeInc : Fin 4 → Finset Empty := fun _ => ∅

/-- The four premises: the product of any three of the four scalar factors. -/
def cubePrem : Finset (Finset (Fin 4) × Finset Empty) :=
  {({1, 2, 3}, ∅), ({0, 2, 3}, ∅), ({0, 1, 3}, ∅), ({0, 1, 2}, ∅)}

/-- The unique leg assignment on any leg set over `Empty`. -/
def emptyPt {Dom : Empty → Type} (S : Finset Empty) : LegAssign Dom S :=
  fun l => isEmptyElim l.val

lemma legAssign_empty_eq {Dom : Empty → Type} {S : Finset Empty} (x : LegAssign Dom S) :
    x = emptyPt S := by
  funext l; exact Empty.elim l.val

/-- With no legs, every sub-network contraction is the product of the scalar factors. -/
lemma evalSubTNK_cube {K : Type} [Field K] {Dom : Empty → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 4, HNTensorK K Dom (cubeInc e)) (A : Finset (Fin 4)) (O : Finset Empty)
    (x : LegAssign Dom O) :
    evalSubTNK cubeInc T A O x = ∏ e ∈ A, T e (emptyPt _) := by
  unfold evalSubTNK
  have huniv : (Finset.univ : Finset (LegAssign Dom ((A.biUnion cubeInc) \ O))) =
      {emptyPt _} := by
    ext w; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact legAssign_empty_eq w
  rw [huniv, Finset.sum_singleton, ← Finset.prod_coe_sort A (fun e => T e (emptyPt _))]
  apply Finset.prod_congr rfl; intro e _
  exact congrArg (T e.val) (legAssign_empty_eq _)

/-- Product over a three-element subset of `Fin 4`. -/
lemma prod_three (f : Fin 4 → ℝ) (a b c : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∏ e ∈ ({a, b, c} : Finset (Fin 4)), f e = f a * (f b * f c) := by
  have h1 : a ∉ ({b, c} : Finset (Fin 4)) := by simp [hab, hac]
  have h2 : b ∉ ({c} : Finset (Fin 4)) := by simp [hbc]
  rw [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_singleton]

/-- **Real entailment (Lean-proved):** over `ℝ` the full contraction is determined by the four
premises, since `full³ = ∏ premises` and cubing is injective on `ℝ`. -/
theorem cube_hyperTNEntails : HyperTNEntails cubeInc cubePrem := by
  intro Dom _ _ T₁ T₂ hPrem
  funext x
  have hval : ∀ (A : Finset (Fin 4)), (A, (∅ : Finset Empty)) ∈ cubePrem →
      ∏ e ∈ A, T₁ e (emptyPt _) = ∏ e ∈ A, T₂ e (emptyPt _) := by
    intro A hA
    have h := congrFun (hPrem (A, ∅) hA) (emptyPt _)
    rw [evalSubTN_eq_evalSubTNK_real, evalSubTN_eq_evalSubTNK_real,
      evalSubTNK_cube, evalSubTNK_cube] at h
    exact h
  have h0 := hval {1, 2, 3} (by simp [cubePrem])
  have h1 := hval {0, 2, 3} (by simp [cubePrem])
  have h2 := hval {0, 1, 3} (by simp [cubePrem])
  have h3 := hval {0, 1, 2} (by simp [cubePrem])
  rw [prod_three _ 1 2 3 (by decide) (by decide) (by decide),
    prod_three _ 1 2 3 (by decide) (by decide) (by decide)] at h0
  rw [prod_three _ 0 2 3 (by decide) (by decide) (by decide),
    prod_three _ 0 2 3 (by decide) (by decide) (by decide)] at h1
  rw [prod_three _ 0 1 3 (by decide) (by decide) (by decide),
    prod_three _ 0 1 3 (by decide) (by decide) (by decide)] at h2
  rw [prod_three _ 0 1 2 (by decide) (by decide) (by decide),
    prod_three _ 0 1 2 (by decide) (by decide) (by decide)] at h3
  unfold evalFullTN
  rw [evalSubTN_eq_evalSubTNK_real, evalSubTN_eq_evalSubTNK_real,
    evalSubTNK_cube, evalSubTNK_cube, Fin.prod_univ_four, Fin.prod_univ_four]
  have hinj : Function.Injective (fun a : ℝ => a ^ 3) :=
    (Odd.strictMono_pow (⟨1, by norm_num⟩ : Odd 3)).injective
  have key : ∀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ,
      a₁ * (a₂ * a₃) = b₁ * (b₂ * b₃) → a₀ * (a₂ * a₃) = b₀ * (b₂ * b₃) →
      a₀ * (a₁ * a₃) = b₀ * (b₁ * b₃) → a₀ * (a₁ * a₂) = b₀ * (b₁ * b₂) →
      a₀ * a₁ * a₂ * a₃ = b₀ * b₁ * b₂ * b₃ := by
    intro a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ e0 e1 e2 e3
    apply hinj
    show (a₀ * a₁ * a₂ * a₃) ^ 3 = (b₀ * b₁ * b₂ * b₃) ^ 3
    calc (a₀ * a₁ * a₂ * a₃) ^ 3
        = (a₁ * (a₂ * a₃)) * (a₀ * (a₂ * a₃)) * (a₀ * (a₁ * a₃)) * (a₀ * (a₁ * a₂)) := by ring
      _ = (b₁ * (b₂ * b₃)) * (b₀ * (b₂ * b₃)) * (b₀ * (b₁ * b₃)) * (b₀ * (b₁ * b₂)) := by
          rw [e0, e1, e2, e3]
      _ = (b₀ * b₁ * b₂ * b₃) ^ 3 := by ring
  exact key _ _ _ _ _ _ _ _ h0 h1 h2 h3

/-- Generic twin: constant factors `1` versus constant factors `ζ` with `ζ³ = 1`, `ζ ≠ 1`. -/
lemma cube_twin_facts {K : Type} [Field K] (ζ : K) (h3 : ζ ^ 3 = 1) (hne : ζ ≠ 1) :
    (∀ p ∈ cubePrem,
      evalSubTNK (Dom := fun _ => Unit) cubeInc (fun _ _ => (1 : K)) p.1 p.2 =
        evalSubTNK (Dom := fun _ => Unit) cubeInc (fun _ _ => ζ) p.1 p.2) ∧
    evalFullTNK (Dom := fun _ => Unit) cubeInc (fun _ _ => (1 : K)) ∅ ≠
      evalFullTNK (Dom := fun _ => Unit) cubeInc (fun _ _ => ζ) ∅ := by
  refine ⟨?_, ?_⟩
  · intro p hp
    funext x
    simp only [evalSubTNK_cube, Finset.prod_const_one, Finset.prod_const]
    have hcard : p.1.card = 3 := by
      simp only [cubePrem, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> rfl
    rw [hcard, h3]
  · intro h
    have hx := congrFun h (emptyPt _)
    unfold evalFullTNK at hx
    simp only [evalSubTNK_cube, Finset.prod_const_one, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] at hx
    have h4 : ζ ^ 4 = ζ := by
      calc ζ ^ 4 = ζ ^ 3 * ζ := by ring
        _ = ζ := by rw [h3, one_mul]
    exact hne (h4.symm.trans hx.symm)

/-- An explicit primitive complex cube root of unity `ζ = -1/2 + (√3/2) i`. -/
lemma exists_complex_cube_root : ∃ ζ : ℂ, ζ ^ 3 = 1 ∧ ζ ≠ 1 := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨⟨-1 / 2, Real.sqrt 3 / 2⟩, ?_, ?_⟩
  · apply Complex.ext
    · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.one_re]
      linear_combination (3 / 8 : ℝ) * hs
    · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.one_im]
      linear_combination (-(Real.sqrt 3) / 8 : ℝ) * hs
  · intro h
    have hre := congrArg Complex.re h
    norm_num at hre

/-- **Incompleteness of `GenInvTNEq` (Lean-proved, `ℂ`-twin).** -/
theorem cube_not_genInvTNEq :
    ¬ GenInvTNEq cubeInc cubePrem (fullExpr cubeInc false) (fullExpr cubeInc true) := by
  obtain ⟨ζ, h3, hne⟩ := exists_complex_cube_root
  obtain ⟨hP, hF⟩ := cube_twin_facts ζ h3 hne
  exact not_genInvTNEq_of_twinK (GenInvChoice.canonical ℂ) _ _ hP hF

/-- **Incompleteness of `LinearGenInvTNEq` (Lean-proved, `ℂ`-twin).** -/
theorem cube_not_linearGenInvTNEq :
    ¬ LinearGenInvTNEq cubeInc cubePrem
      (tnToLinear (fullExpr cubeInc false)) (tnToLinear (fullExpr cubeInc true)) := by
  obtain ⟨ζ, h3, hne⟩ := exists_complex_cube_root
  obtain ⟨hP, hF⟩ := cube_twin_facts ζ h3 hne
  exact not_linearGenInvTNEq_of_twinK (GenInvChoice.canonical ℂ) _ _ hP hF

/-- The cube instance is **not** entailed over `ℂ`. -/
theorem cube_not_hyperTNEntailsK_complex : ¬ HyperTNEntailsK ℂ cubeInc cubePrem := by
  intro h
  obtain ⟨ζ, h3, hne⟩ := exists_complex_cube_root
  obtain ⟨hP, hF⟩ := cube_twin_facts ζ h3 hne
  exact hF (h (fun _ => Unit) _ _ hP)

/-- **HEADLINE — Incompleteness of the syntactic TN core (Lean-proved):** the cube instance is
real-entailed (hence `GenInvTNProof` via the oracle `ofSignedAlg`), not entailed over `ℂ`, and
derivable in neither `GenInvTNEq` nor `LinearGenInvTNEq`. -/
theorem cube_syntactic_incompleteness :
    HyperTNEntails cubeInc cubePrem ∧
    GenInvTNProof cubeInc cubePrem ∧
    ¬ HyperTNEntailsK ℂ cubeInc cubePrem ∧
    ¬ GenInvTNEq cubeInc cubePrem (fullExpr cubeInc false) (fullExpr cubeInc true) ∧
    ¬ LinearGenInvTNEq cubeInc cubePrem
      (tnToLinear (fullExpr cubeInc false)) (tnToLinear (fullExpr cubeInc true)) :=
  ⟨cube_hyperTNEntails, .ofSignedAlg cube_hyperTNEntails, cube_not_hyperTNEntailsK_complex,
    cube_not_genInvTNEq, cube_not_linearGenInvTNEq⟩

end CubeWitness

end TCSyntacticCoreFieldSound
end Causality
