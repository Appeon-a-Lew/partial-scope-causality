import Causality.R18.WedgeCensusData
import Causality.R17.MixedThetaAndSwallowableWedge
import Causality.TCMultiPortNoGoAndTheta122

/-!
# Round 18b, Subfile 2 (Module #149): Unswallowable `C₃ ∨ C₄` Crossing-Menu Census (`32,768` Menus), 9-Scope Unanchored Classification, Midpoint-Observed `Θ(2,2,2)` Sharp Cutoff `2`, No-Midpoint Width-4 Witness, and Characteristic-General Pairwise-Intersecting Tag Codes
(`Causality.R18.WedgeCensusAndMixedTheta`)

Formalizes `18b-wedge-census.md`, `18b-wedge-unanchored.md`, `18b-mixed-theta.md`,
and `18b-intersecting-tags.md` with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
ZERO custom axioms, and ZERO `Mathlib.Analysis.*` imports:

1. **Part 1 — General Degree-2 Graph Engine:**
   - Field-homomorphism transport (`TwinLE.map_ringHom`, `hyperTNEntailsK_of_ringHom`),
     monotonicity, and hypergraph isomorphism transport (`hyperTNEntailsK_iso`, `TwinLE.iso`).
   - General monochrome flip & local block-flip soundness (`evalColor_flip`,
     `evalSubColor_flip_of_subset`).
   - General duplicated-block inner-inverse engine (`evalDupColor`, `evalDupColor_lift`,
     `evalDupColor_flip`, `evalColor_eq_of_dupPath`) valid over EVERY field `K` and
     arbitrary finite wire dimensions via `exists_generalized_inverse_field`.
   - Zero-safe dimension-1 entailment via integer incidence combinations
     (`not_twinLE_one_of_intCombo`) and scalar separation via sign/power-of-2 vectors
     (`twinLE_one_of_signVec`, `twinLE_one_of_pow2Vec`).

2. **Part 2 — Complete `C₃ ∨ C₄` Crossing-Menu Census (`32,768` menus) & 9-Scope Unanchored Family:**
   - Canonical isomorphism between `figure8Inc 3 4` and the 6-vertex, 7-edge encoding
     `wedge6Inc` with `ℤ₂ × ℤ₂` symmetry (`x ↔ y`, `u ↔ v`).
   - Kernel-verified `83` minimal positive orbits (`71` direct flip + `10` observed-block
     inner-inverse + `2` hybrid-block inner-inverse chains `1244`, `20780`), `23` maximal
     scalar orbits, `2` maximal width-2 integer witnesses (`16588`, `20582`), `2` minimal
     integer incidence vectors (`16486`, `16588`), and `8`-chunk cube-splitting coverage
     of all `32,768` menus.
   - **Headline Theorems:** `wedge15_census_counts`, `wedge15_cutoff_two_real`,
     `wedge15_cutoff_two_complex`, `wedge15_sharp_two`, and `wedge9_unanchored_census`.

3. **Part 3 — Mixed 5-Site `Θ(2,2,2)` With Any Midpoint Singleton → Sharp Cutoff `2`:**
   - Universal inner-inverse arm-collapse reduction `theta222_entails_of_theta122`
     (via `M_A · J · M_A = M_A` over EVERY field `K`).
   - `3` extra duplicated-block inner-inverse proofs (`1590273`, `6357249`, `6307904`) +
     `8` rational negative orbit witnesses (`4` width-1 `±1`, `2` width-2 `ℤ₃` companion-matrix,
     `2` width-2 integer twins `10510433`, `2647553`) + exact dichotomy over `sepMasksLit`.
   - **Headline Theorems:** `mixedTheta222_withMidpoint_cutoff_two`,
     `mixedTheta222_withMidpoint_sharp_two`.

4. **Part 4 — Explicit Width-4 Witness on No-Midpoint Mixed `Θ(2,2,2)`:**
   - Verified integer width-4 witness (`18b-mixed-latin.py` / `18b-mixed-exotic.json`, menu
     `27313152`) matching all 6 connected scopes with targets `4 ≠ -4` over every field `K`
     with `(8 : K) ≠ 0` (`ℚ`, `ℝ`, `ℂ`).
   - **Headline Theorem:** `mixedTheta222_width4_witness`.

5. **Part 5 — Pairwise-Intersecting Wholly-Contracted-Arms Tag Construction:**
   - Characteristic-general additive `ZMod q` tag code (`intersectingTags_universalTagCode`)
     for ANY field `K` with `q ≥ r`, `q ≥ 1`, and `(q : K) ≠ 0`, with exact diagonal exterior
     partial trace, exact full contraction norm `q ^ (m - 1) · δ_{ab}`, and per-arm tag
     dimension `q ^ |{j | i ∈ S j}|`.
   - **Headline Theorem:** `intersectingTags_hubSum_realization`.
-/

set_option autoImplicit false

namespace Causality
namespace R18
namespace WedgeCensusAndMixedTheta

open scoped BigOperators Matrix
open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCDegree2Realification
open Causality.TCAffRelLiftAndDiamondSpan
open Causality.TCForestDecidabilityAndBlockTransfer
open Causality.TCCycleDichotomyAndNestedMarkov
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCTheta222AndFigure8ClosedLobes hiding theta122Inc
open Causality.TCMultiPortNoGoAndTheta122 hiding theta122Inc
open Causality.R17.MixedThetaAndSwallowableWedge
open Causality.R18.WedgeCensusData

/-! ==========================================================================
## Part 1 — General Degree-2 Graph Engine
========================================================================== -/

section GeneralEngine

/-- Rewrite a product over a subtype `↥A` as a product over the ambient `Fintype α` with `dite`. -/
lemma prod_subtype_eq_prod_dite {α β : Type} [Fintype α] [DecidableEq α] [CommMonoid β]
    (A : Finset α) (f : ↥A → β) :
    (∏ e : ↥A, f e) = ∏ e : α, if he : e ∈ A then f ⟨e, he⟩ else 1 := by
  rw [← Finset.prod_subset (Finset.subset_univ A) (fun e _ he => by simp [he])]
  refine Finset.prod_bij (fun (e : ↥A) _ => e.val) (fun e _ => e.2)
    (fun _ _ _ _ h => Subtype.ext h) (fun a ha => ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩)
    (fun e _ => by simp [e.2])

/-- Evaluating a tensor network commutes with any ring homomorphism `f : K₁ →+* K₂`. -/
lemma evalSubTNK_map_ringHom {K₁ K₂ : Type} [Field K₁] [Field K₂]
    {E L : Type} [DecidableEq L] {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (f : K₁ →+* K₂) (inc : E → Finset L)
    (T : ∀ e : E, HNTensorK K₁ Dom (inc e))
    (A : Finset E) (O : Finset L) (x : LegAssign Dom O) :
    evalSubTNK inc (fun e y => f (T e y)) A O x = f (evalSubTNK inc T A O x) := by
  unfold evalSubTNK
  rw [map_sum]
  apply Finset.sum_congr rfl; intro w _
  rw [map_prod]

/-- Transport `TwinLE` forward along any field homomorphism `f : K₁ →+* K₂`. -/
lemma TwinLE.map_ringHom {K₁ K₂ : Type} [Field K₁] [Field K₂]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {P : Finset (Finset E)} {d : ℕ}
    (f : K₁ →+* K₂) (h : TwinLE K₁ inc P d) : TwinLE K₂ inc P d := by
  rcases h with ⟨Dom, hFin, hDec, hCard, T₁, T₂, hPrem, hSep⟩
  refine ⟨Dom, hFin, hDec, hCard, fun e y => f (T₁ e y), fun e y => f (T₂ e y), ?_, ?_⟩
  · intro A hA
    funext x
    rw [evalSubTNK_map_ringHom, evalSubTNK_map_ringHom, hPrem A hA]
  · intro hEq
    apply hSep
    funext x
    have hx := congrFun hEq x
    unfold evalFullTNK at hx ⊢
    rw [evalSubTNK_map_ringHom, evalSubTNK_map_ringHom] at hx
    exact f.injective hx

/-- Transport `HyperTNEntailsK` backward along any field homomorphism `f : K₁ →+* K₂`. -/
lemma hyperTNEntailsK_of_ringHom {K₁ K₂ : Type} [Field K₁] [Field K₂]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {P : Finset (Finset E)}
    (f : K₁ →+* K₂) (h : HyperTNEntailsK K₂ inc (exactPremSet inc P)) :
    HyperTNEntailsK K₁ inc (exactPremSet inc P) := by
  rw [hyperTNEntailsK_exactPremSet_iff] at h ⊢
  intro Dom _ _ T₁ T₂ hPrem
  have h2 := h Dom (fun e y => f (T₁ e y)) (fun e y => f (T₂ e y)) (fun A hA => by
    funext x
    rw [evalSubTNK_map_ringHom, evalSubTNK_map_ringHom, hPrem A hA])
  funext x
  have hx := congrFun h2 x
  unfold evalFullTNK at hx ⊢
  rw [evalSubTNK_map_ringHom, evalSubTNK_map_ringHom] at hx
  exact f.injective hx

/-- Monotonicity of `HyperTNEntailsK` in the premise family `P`. -/
lemma hyperTNEntailsK_mono {K : Type} [Field K] {E L : Type} [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L] {inc : E → Finset L} {P₁ P₂ : Finset (Finset E)}
    (hSub : P₁ ⊆ P₂) (hEnt : HyperTNEntailsK K inc (exactPremSet inc P₁)) :
    HyperTNEntailsK K inc (exactPremSet inc P₂) := by
  rw [hyperTNEntailsK_exactPremSet_iff] at hEnt ⊢
  intro Dom _ _ T₁ T₂ hP₂
  exact hEnt Dom T₁ T₂ (fun A hA => hP₂ A (hSub hA))

/-- Anti-monotonicity of `TwinLE` in the premise family `P`. -/
lemma TwinLE.mono {K : Type} [Field K] {E L : Type} [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L] {inc : E → Finset L} {P₁ P₂ : Finset (Finset E)} {d : ℕ}
    (hSub : P₁ ⊆ P₂) (hTwin : TwinLE K inc P₂ d) : TwinLE K inc P₁ d := by
  rcases hTwin with ⟨Dom, hFin, hDec, hCard, T₁, T₂, hPrem, hSep⟩
  exact ⟨Dom, hFin, hDec, hCard, T₁, T₂, fun A hA => hPrem A (hSub hA), hSep⟩

/-- Monotonicity of `TwinLE` in the dimension bound `d`. -/
lemma TwinLE.mono_dim {K : Type} [Field K] {E L : Type} [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L] {inc : E → Finset L} {P : Finset (Finset E)} {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) (hTwin : TwinLE K inc P d₁) : TwinLE K inc P d₂ := by
  rcases hTwin with ⟨Dom, hFin, hDec, hCard, T₁, T₂, hPrem, hSep⟩
  exact ⟨Dom, hFin, hDec, fun l => le_trans (hCard l) hd, T₁, T₂, hPrem, hSep⟩

/-- Transport `evalSubTNK` across a hypergraph isomorphism `(eE, eL)` preserving incidence. -/
lemma evalSubTNK_iso {K : Type} [Field K] {E₁ E₂ L₁ L₂ : Type}
    [DecidableEq E₁] [DecidableEq E₂] [DecidableEq L₁] [DecidableEq L₂]
    {inc₁ : E₁ → Finset L₁} {inc₂ : E₂ → Finset L₂}
    (eE : E₁ ≃ E₂) (eL : L₁ ≃ L₂)
    (hInc : ∀ e : E₁, (inc₁ e).map eL.toEmbedding = inc₂ (eE e))
    {Dom₂ : L₂ → Type} [∀ l, Fintype (Dom₂ l)]
    (T₂ : ∀ e : E₂, HNTensorK K Dom₂ (inc₂ e))
    (A₁ : Finset E₁) (O₁ : Finset L₁)
    (x₁ : LegAssign (fun l => Dom₂ (eL l)) O₁) :
    let T₁ : ∀ e : E₁, HNTensorK K (fun l => Dom₂ (eL l)) (inc₁ e) :=
      fun e y => T₂ (eE e) (fun l₂ =>
        have hl₁ : eL.symm l₂.val ∈ inc₁ e := by
          have hmem : l₂.val ∈ (inc₁ e).map eL.toEmbedding := (hInc e).symm ▸ l₂.2
          rcases Finset.mem_map.mp hmem with ⟨l₁, hl₁, hEq⟩
          have : eL.symm l₂.val = l₁ := eL.symm_apply_eq.mpr hEq.symm
          exact this ▸ hl₁
        cast (congrArg Dom₂ (eL.apply_symm_apply l₂.val)) (y ⟨eL.symm l₂.val, hl₁⟩))
    let O₂ : Finset L₂ := O₁.map eL.toEmbedding
    let x₂ : LegAssign Dom₂ O₂ := fun l₂ =>
      have hl₁ : eL.symm l₂.val ∈ O₁ := by
        rcases Finset.mem_map.mp l₂.2 with ⟨l₁, hl₁, hEq⟩
        exact (eL.symm_apply_eq.mpr hEq.symm) ▸ hl₁
      cast (congrArg Dom₂ (eL.apply_symm_apply l₂.val)) (x₁ ⟨eL.symm l₂.val, hl₁⟩)
    evalSubTNK inc₁ T₁ A₁ O₁ x₁ = evalSubTNK inc₂ T₂ (A₁.map eE.toEmbedding) O₂ x₂ := by
  intro T₁ O₂ x₂
  have hBi : (A₁.biUnion inc₁).map eL.toEmbedding = (A₁.map eE.toEmbedding).biUnion inc₂ := by
    ext l₂
    simp only [Finset.mem_map, Finset.mem_biUnion, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨l₁, ⟨e₁, he₁, hl₁⟩, rfl⟩
      refine ⟨eE e₁, ⟨e₁, he₁, rfl⟩, ?_⟩
      rw [← hInc e₁]
      exact Finset.mem_map.mpr ⟨l₁, hl₁, rfl⟩
    · rintro ⟨e₂, ⟨e₁, he₁, rfl⟩, hl₂⟩
      rw [← hInc e₁] at hl₂
      rcases Finset.mem_map.mp hl₂ with ⟨l₁, hl₁, rfl⟩
      exact ⟨l₁, ⟨e₁, he₁, hl₁⟩, rfl⟩
  have hSdiff : ((A₁.biUnion inc₁) \ O₁).map eL.toEmbedding =
      (A₁.map eE.toEmbedding).biUnion inc₂ \ O₂ := by
    rw [← hBi]
    ext l₂
    simp only [Finset.mem_map, Finset.mem_sdiff, O₂, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨l₁, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨l₁, h1, rfl⟩, fun ⟨l₁', h1', hEq⟩ => h2 (eL.injective hEq ▸ h1')⟩
    · rintro ⟨⟨l₁, h1, rfl⟩, h2⟩
      exact ⟨l₁, ⟨h1, fun h => h2 ⟨l₁, h, rfl⟩⟩, rfl⟩
  let W₁ := A₁.biUnion inc₁ \ O₁
  let W₂ := (A₁.map eE.toEmbedding).biUnion inc₂ \ O₂
  let eW : LegAssign (fun l => Dom₂ (eL l)) W₁ ≃ LegAssign Dom₂ W₂ :=
    { toFun := fun w₁ l₂ =>
        have hl₁ : eL.symm l₂.val ∈ W₁ := by
          have hmem : l₂.val ∈ W₁.map eL.toEmbedding := hSdiff.symm ▸ l₂.2
          rcases Finset.mem_map.mp hmem with ⟨l₁, hl₁, hEq⟩
          exact (eL.symm_apply_eq.mpr hEq.symm) ▸ hl₁
        cast (congrArg Dom₂ (eL.apply_symm_apply l₂.val)) (w₁ ⟨eL.symm l₂.val, hl₁⟩)
      invFun := fun w₂ l₁ =>
        w₂ ⟨eL l₁.val, by dsimp only [W₂]; rw [← hSdiff]; exact Finset.mem_map.mpr ⟨l₁.val, l₁.2, rfl⟩⟩
      left_inv := fun w₁ => by
        funext ⟨l₁, hl₁⟩
        dsimp only
        have hEqSub : ∀ (a b : ↥W₁), a = b → w₁ a ≍ w₁ b := fun _ _ h => h ▸ HEq.rfl
        exact eq_of_heq ((cast_heq _ _).trans (hEqSub _ _ (Subtype.ext (eL.symm_apply_apply l₁))))
      right_inv := fun w₂ => by
        funext ⟨l₂, hl₂⟩
        dsimp only
        have hEqSub : ∀ (a b : ↥W₂), a = b → w₂ a ≍ w₂ b := fun _ _ h => h ▸ HEq.rfl
        exact eq_of_heq ((cast_heq _ _).trans (hEqSub _ _ (Subtype.ext (eL.apply_symm_apply l₂)))) }
  let eA : ↥A₁ ≃ ↥(A₁.map eE.toEmbedding) :=
    { toFun := fun e => ⟨eE e.val, Finset.mem_map.mpr ⟨e.val, e.2, rfl⟩⟩
      invFun := fun e => ⟨eE.symm e.val, by
        rcases Finset.mem_map.mp e.2 with ⟨e₁, he₁, hEq⟩
        exact (eE.symm_apply_eq.mpr hEq.symm) ▸ he₁⟩
      left_inv := fun ⟨e, _⟩ => Subtype.ext (eE.symm_apply_apply e)
      right_inv := fun ⟨e, _⟩ => Subtype.ext (eE.apply_symm_apply e) }
  unfold evalSubTNK
  rw [← Equiv.sum_comp eW]
  apply Finset.sum_congr rfl; intro w₁ _
  rw [← Equiv.prod_comp eA]
  apply Finset.prod_congr rfl; intro e _
  dsimp only [T₁, eA, Equiv.coe_fn_mk]
  apply congrArg (T₂ (eE e.val))
  funext ⟨l₂, hl₂⟩
  have hMemIff : eL.symm l₂ ∈ O₁ ↔ l₂ ∈ O₂ := by
    simp only [O₂, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun h => ⟨eL.symm l₂, h, eL.apply_symm_apply l₂⟩,
           fun ⟨l₁, hl₁, hEq⟩ => (eL.symm_apply_eq.mpr hEq.symm) ▸ hl₁⟩
  by_cases h2 : l₂ ∈ O₂
  · have h1 : eL.symm l₂ ∈ O₁ := hMemIff.mpr h2
    simp only [h1, h2, ↓reduceDIte, x₂]
  · have h1 : eL.symm l₂ ∉ O₁ := fun h => h2 (hMemIff.mp h)
    simp only [h1, h2, ↓reduceDIte, eW, Equiv.coe_fn_mk]

/-- Boundary legs commute with a hypergraph isomorphism. -/
lemma boundaryLegs_iso {E₁ E₂ L₁ L₂ : Type}
    [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂]
    [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]
    {inc₁ : E₁ → Finset L₁} {inc₂ : E₂ → Finset L₂}
    (eE : E₁ ≃ E₂) (eL : L₁ ≃ L₂)
    (hInc : ∀ e : E₁, (inc₁ e).map eL.toEmbedding = inc₂ (eE e))
    (A₁ : Finset E₁) :
    (boundaryLegs inc₁ A₁).map eL.toEmbedding = boundaryLegs inc₂ (A₁.map eE.toEmbedding) := by
  ext l₂
  simp only [Finset.mem_map, boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.coe_toEmbedding]
  have hMemInc : ∀ (e₁ : E₁) (l₁ : L₁), l₁ ∈ inc₁ e₁ ↔ eL l₁ ∈ inc₂ (eE e₁) := by
    intro e₁ l₁
    rw [← hInc e₁, Finset.mem_map]
    exact ⟨fun h => ⟨l₁, h, rfl⟩, fun ⟨l₁', h', hEq⟩ => eL.injective hEq ▸ h'⟩
  constructor
  · rintro ⟨l₁, ⟨⟨e₁, he₁, hl₁⟩, ⟨e₁', he₁', hl₁'⟩⟩, rfl⟩
    refine ⟨⟨eE e₁, ⟨e₁, he₁, rfl⟩, (hMemInc e₁ l₁).mp hl₁⟩,
            ⟨eE e₁', fun ⟨e, he, hEq⟩ => he₁' (eE.injective hEq ▸ he), (hMemInc e₁' l₁).mp hl₁'⟩⟩
  · rintro ⟨⟨e₂, ⟨e₁, he₁, rfl⟩, hl₂⟩, ⟨e₂', he₂', hl₂'⟩⟩
    refine ⟨eL.symm l₂, ⟨⟨e₁, he₁, (hMemInc e₁ (eL.symm l₂)).mpr (by simpa using hl₂)⟩,
      ⟨eE.symm e₂', fun h => he₂' ⟨eE.symm e₂', h, eE.apply_symm_apply e₂'⟩,
       (hMemInc (eE.symm e₂') (eL.symm l₂)).mpr (by simpa using hl₂')⟩⟩, eL.apply_symm_apply l₂⟩

/-- Transport `TwinLE` backward across a hypergraph isomorphism. -/
lemma TwinLE.iso {K : Type} [Field K] {E₁ E₂ L₁ L₂ : Type}
    [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂]
    [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]
    {inc₁ : E₁ → Finset L₁} {inc₂ : E₂ → Finset L₂}
    (eE : E₁ ≃ E₂) (eL : L₁ ≃ L₂)
    (hInc : ∀ e : E₁, (inc₁ e).map eL.toEmbedding = inc₂ (eE e))
    {P₁ : Finset (Finset E₁)} {d : ℕ}
    (hTwin : TwinLE K inc₂ (P₁.image (fun A => A.map eE.toEmbedding)) d) :
    TwinLE K inc₁ P₁ d := by
  rcases hTwin with ⟨Dom₂, hFin, hDec, hCard, T₂₀, T₂₁, hPrem, hSep⟩
  let Dom₁ : L₁ → Type := fun l => Dom₂ (eL l)
  let mkT (T₂ : ∀ e : E₂, HNTensorK K Dom₂ (inc₂ e)) : ∀ e : E₁, HNTensorK K Dom₁ (inc₁ e) :=
    fun e y => T₂ (eE e) (fun l₂ =>
      have hl₁ : eL.symm l₂.val ∈ inc₁ e := by
        have hmem : l₂.val ∈ (inc₁ e).map eL.toEmbedding := (hInc e).symm ▸ l₂.2
        rcases Finset.mem_map.mp hmem with ⟨l₁, hl₁, hEq⟩
        exact (eL.symm_apply_eq.mpr hEq.symm) ▸ hl₁
      cast (congrArg Dom₂ (eL.apply_symm_apply l₂.val)) (y ⟨eL.symm l₂.val, hl₁⟩))
  refine ⟨Dom₁, fun l => hFin (eL l), fun l => hDec (eL l), fun l => hCard (eL l),
    mkT T₂₀, mkT T₂₁, ?_, ?_⟩
  · intro A hA
    funext x₁
    rw [evalSubTNK_iso eE eL hInc T₂₀ A (boundaryLegs inc₁ A) x₁,
        evalSubTNK_iso eE eL hInc T₂₁ A (boundaryLegs inc₁ A) x₁]
    exact evalSubTNK_eq_of_eq_sets inc₂ T₂₀ T₂₁ rfl (boundaryLegs_iso eE eL hInc A)
      (hPrem (A.map eE.toEmbedding) (Finset.mem_image.mpr ⟨A, hA, rfl⟩)) _
  · intro hEq
    apply hSep
    funext x₂
    have hx := congrFun hEq emptyLegAssign
    unfold evalFullTNK at hx ⊢
    rw [evalSubTNK_iso eE eL hInc T₂₀ Finset.univ ∅ emptyLegAssign,
        evalSubTNK_iso eE eL hInc T₂₁ Finset.univ ∅ emptyLegAssign] at hx
    have hUniv : (Finset.univ : Finset E₁).map eE.toEmbedding = Finset.univ := by
      ext e₂; simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true, Equiv.coe_toEmbedding]
      exact ⟨eE.symm e₂, eE.apply_symm_apply e₂⟩
    have hEmp : (∅ : Finset L₁).map eL.toEmbedding = ∅ := by simp
    have hx' := (evalSubTNK_congr_set inc₂ T₂₀ hUniv hEmp _).symm.trans
      (hx.trans (evalSubTNK_congr_set inc₂ T₂₁ hUniv hEmp _))
    have hX : castLeg hEmp (fun l₂ : ↥((∅ : Finset L₁).map eL.toEmbedding) =>
        cast (congrArg Dom₂ (eL.apply_symm_apply l₂.val))
          (emptyLegAssign (Dom := Dom₁) ⟨eL.symm l₂.val, by
            rcases Finset.mem_map.mp l₂.2 with ⟨l₁, hl₁, _⟩
            exact False.elim (Finset.notMem_empty l₁ hl₁)⟩)) = x₂ := by
      funext ⟨l, hl⟩; exact False.elim (Finset.notMem_empty l hl)
    rwa [hX] at hx'

/-- Transport `HyperTNEntailsK` forward across a hypergraph isomorphism. -/
lemma hyperTNEntailsK_iso {K : Type} [Field K] {E₁ E₂ L₁ L₂ : Type}
    [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂]
    [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]
    {inc₁ : E₁ → Finset L₁} {inc₂ : E₂ → Finset L₂}
    (eE : E₁ ≃ E₂) (eL : L₁ ≃ L₂)
    (hInc : ∀ e : E₁, (inc₁ e).map eL.toEmbedding = inc₂ (eE e))
    {P₁ : Finset (Finset E₁)}
    (hEnt : HyperTNEntailsK K inc₁ (exactPremSet inc₁ P₁)) :
    HyperTNEntailsK K inc₂ (exactPremSet inc₂ (P₁.image (fun A => A.map eE.toEmbedding))) := by
  rw [hyperTNEntailsK_exactPremSet_iff] at hEnt ⊢
  intro Dom₂ _ _ T₂₀ T₂₁ hPrem
  let Dom₁ : L₁ → Type := fun l => Dom₂ (eL l)
  let mkT (T₂ : ∀ e : E₂, HNTensorK K Dom₂ (inc₂ e)) : ∀ e : E₁, HNTensorK K Dom₁ (inc₁ e) :=
    fun e y => T₂ (eE e) (fun l₂ =>
      have hl₁ : eL.symm l₂.val ∈ inc₁ e := by
        have hmem : l₂.val ∈ (inc₁ e).map eL.toEmbedding := (hInc e).symm ▸ l₂.2
        rcases Finset.mem_map.mp hmem with ⟨l₁, hl₁, hEq⟩
        exact (eL.symm_apply_eq.mpr hEq.symm) ▸ hl₁
      cast (congrArg Dom₂ (eL.apply_symm_apply l₂.val)) (y ⟨eL.symm l₂.val, hl₁⟩))
  have hP₁ : ∀ A ∈ P₁,
      evalSubTNK inc₁ (mkT T₂₀) A (boundaryLegs inc₁ A) =
        evalSubTNK inc₁ (mkT T₂₁) A (boundaryLegs inc₁ A) := by
    intro A hA
    funext x₁
    rw [evalSubTNK_iso eE eL hInc T₂₀ A (boundaryLegs inc₁ A) x₁,
        evalSubTNK_iso eE eL hInc T₂₁ A (boundaryLegs inc₁ A) x₁]
    exact evalSubTNK_eq_of_eq_sets inc₂ T₂₀ T₂₁ rfl (boundaryLegs_iso eE eL hInc A)
      (hPrem (A.map eE.toEmbedding) (Finset.mem_image.mpr ⟨A, hA, rfl⟩)) _
  have hFull := hEnt Dom₁ (mkT T₂₀) (mkT T₂₁) hP₁
  funext x₂
  have hx := congrFun hFull emptyLegAssign
  unfold evalFullTNK at hx ⊢
  rw [evalSubTNK_iso eE eL hInc T₂₀ Finset.univ ∅ emptyLegAssign,
      evalSubTNK_iso eE eL hInc T₂₁ Finset.univ ∅ emptyLegAssign] at hx
  have hUniv : (Finset.univ : Finset E₁).map eE.toEmbedding = Finset.univ := by
    ext e₂; simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true, Equiv.coe_toEmbedding]
    exact ⟨eE.symm e₂, eE.apply_symm_apply e₂⟩
  have hEmp : (∅ : Finset L₁).map eL.toEmbedding = ∅ := by simp
  have hx' := (evalSubTNK_congr_set inc₂ T₂₀ hUniv hEmp _).symm.trans
    (hx.trans (evalSubTNK_congr_set inc₂ T₂₁ hUniv hEmp _))
  have hX : castLeg hEmp (fun l₂ : ↥((∅ : Finset L₁).map eL.toEmbedding) =>
      cast (congrArg Dom₂ (eL.apply_symm_apply l₂.val))
        (emptyLegAssign (Dom := Dom₁) ⟨eL.symm l₂.val, by
          rcases Finset.mem_map.mp l₂.2 with ⟨l₁, hl₁, _⟩
          exact False.elim (Finset.notMem_empty l₁ hl₁)⟩)) = x₂ := by
    funext ⟨l, hl⟩; exact False.elim (Finset.notMem_empty l hl)
  rwa [hX] at hx'

/-! ### Part 1B — Monochrome Flips, Local Block Flips, & Duplicated-Block Inner-Inverse Engine -/

section DuplicatedBlockEngine

variable {K : Type} [Field K]
variable {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
variable {inc : E → Finset L} {ep₁ ep₂ : L → E}
variable {Dom : L → Type} [∀ l, Fintype (Dom l)]

/-- Mixed-world tensor assignment: site `e` uses `T₁` if `e ∈ B` and `T₀` otherwise. -/
def mixT (T₀ T₁ : ∀ e : E, HNTensorK K Dom (inc e)) (B : Finset E) :
    ∀ e : E, HNTensorK K Dom (inc e) :=
  fun e => if e ∈ B then T₁ e else T₀ e

/-- Full scalar contraction of coloring `B : Finset E`. -/
noncomputable def evalColor (T₀ T₁ : ∀ e : E, HNTensorK K Dom (inc e)) (B : Finset E) : K :=
  evalFullTNK inc (mixT T₀ T₁ B) ∅ emptyLegAssign

/-- Internal edges of a vertex subset `S ⊆ E` in a degree-2 graph. -/
def intLegs (inc : E → Finset L) (S : Finset E) : Finset L :=
  S.biUnion inc \ boundaryLegs inc S

lemma mem_intLegs_iff (hDeg : IsDegTwo inc ep₁ ep₂) (S : Finset E) (l : L) :
    l ∈ intLegs inc S ↔ ep₁ l ∈ S ∧ ep₂ l ∈ S := by
  constructor
  · intro hl
    exact degree2_exact_isBoundaryClosed hDeg S l hl
  · rintro ⟨h1, h2⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨ep₁ l, h1, ((hDeg l).2 (ep₁ l)).mpr (Or.inl rfl)⟩, ?_⟩
    intro hB
    rcases (Finset.mem_filter.mp hB).2.2 with ⟨e, heNot, hle⟩
    rcases ((hDeg l).2 e).mp hle with rfl | rfl
    · exact heNot h1
    · exact heNot h2

lemma mem_boundaryLegs_iff (hDeg : IsDegTwo inc ep₁ ep₂) (S : Finset E) (l : L) :
    l ∈ boundaryLegs inc S ↔ (ep₁ l ∈ S ∧ ep₂ l ∉ S) ∨ (ep₁ l ∉ S ∧ ep₂ l ∈ S) := by
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨a, ha, hla⟩, ⟨b, hb, hlb⟩⟩
    rcases ((hDeg l).2 a).mp hla with rfl | rfl <;> rcases ((hDeg l).2 b).mp hlb with hEq | hEq
    · rw [hEq] at hb; exact absurd ha hb
    · rw [hEq] at hb; exact Or.inl ⟨ha, hb⟩
    · rw [hEq] at hb; exact Or.inr ⟨hb, ha⟩
    · rw [hEq] at hb; exact absurd ha hb
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨⟨ep₁ l, h1, ((hDeg l).2 _).mpr (Or.inl rfl)⟩, ⟨ep₂ l, h2, ((hDeg l).2 _).mpr (Or.inr rfl)⟩⟩
    · exact ⟨⟨ep₂ l, h2, ((hDeg l).2 _).mpr (Or.inr rfl)⟩, ⟨ep₁ l, h1, ((hDeg l).2 _).mpr (Or.inl rfl)⟩⟩

omit [Fintype E] [DecidableEq E] [Fintype L] in
lemma mem_biUnion_iff (hDeg : IsDegTwo inc ep₁ ep₂) (S : Finset E) (l : L) :
    l ∈ S.biUnion inc ↔ ep₁ l ∈ S ∨ ep₂ l ∈ S := by
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨e, he, hle⟩
    rcases ((hDeg l).2 e).mp hle with rfl | rfl
    · exact Or.inl he
    · exact Or.inr he
  · rintro (h1 | h2)
    · exact ⟨ep₁ l, h1, ((hDeg l).2 _).mpr (Or.inl rfl)⟩
    · exact ⟨ep₂ l, h2, ((hDeg l).2 _).mpr (Or.inr rfl)⟩

omit [DecidableEq E] in
lemma biUnion_univ_eq (hDeg : IsDegTwo inc ep₁ ep₂) :
    (Finset.univ : Finset E).biUnion inc = Finset.univ := by
  ext l; simp only [mem_biUnion_iff hDeg, Finset.mem_univ, or_self]

/-- Factoring `evalSubTNK inc T G (boundaryLegs inc G)` across an internal subblock `S ⊆ G`:
replacing `T` on `S` by another tensor family `T'` with identical open contraction on `S`
preserves the open contraction on `G`! -/
lemma evalSubTNK_replace_subblock (hDeg : IsDegTwo inc ep₁ ep₂)
    (T T' : ∀ e : E, HNTensorK K Dom (inc e))
    {G S : Finset E} (hSG : S ⊆ G)
    (hOut : ∀ e ∈ G \ S, T e = T' e)
    (hS : evalSubTNK inc T S (boundaryLegs inc S) = evalSubTNK inc T' S (boundaryLegs inc S)) :
    evalSubTNK inc T G (boundaryLegs inc G) = evalSubTNK inc T' G (boundaryLegs inc G) := by
  funext xG
  have hIntSub : intLegs inc S ⊆ intLegs inc G := by
    intro l hl
    rw [mem_intLegs_iff hDeg] at hl ⊢
    exact ⟨hSG hl.1, hSG hl.2⟩
  let W_G := intLegs inc G
  let W_S := intLegs inc S
  let W_R := W_G \ W_S
  let eW : (LegAssign Dom W_R × LegAssign Dom W_S) ≃ LegAssign Dom W_G :=
    { toFun := fun ⟨wR, wS⟩ l =>
        if h : l.val ∈ W_S then wS ⟨l.val, h⟩
        else wR ⟨l.val, Finset.mem_sdiff.mpr ⟨l.2, h⟩⟩
      invFun := fun wG =>
        (fun l => wG ⟨l.val, (Finset.mem_sdiff.mp l.2).1⟩,
         fun l => wG ⟨l.val, hIntSub l.2⟩)
      left_inv := fun ⟨wR, wS⟩ => Prod.ext
        (funext fun ⟨l, hl⟩ => by simp only [(Finset.mem_sdiff.mp hl).2, ↓reduceDIte])
        (funext fun ⟨l, hl⟩ => by simp only [hl, ↓reduceDIte])
      right_inv := fun wG => by
        funext ⟨l, hl⟩
        by_cases h : l ∈ W_S <;> simp only [h, ↓reduceDIte] }
  let eG : (↥(G \ S) ⊕ ↥S) ≃ ↥G :=
    { toFun := fun s => match s with
        | Sum.inl e => ⟨e.val, (Finset.mem_sdiff.mp e.2).1⟩
        | Sum.inr e => ⟨e.val, hSG e.2⟩
      invFun := fun e =>
        if h : e.val ∈ S then Sum.inr ⟨e.val, h⟩
        else Sum.inl ⟨e.val, Finset.mem_sdiff.mpr ⟨e.2, h⟩⟩
      left_inv := fun s => by
        rcases s with ⟨e, he⟩ | ⟨e, he⟩
        · simp only [(Finset.mem_sdiff.mp he).2, ↓reduceDIte]
        · simp only [he, ↓reduceDIte]
      right_inv := fun ⟨e, he⟩ => by by_cases h : e ∈ S <;> simp only [h, ↓reduceDIte] }
  have hFactor : ∀ (U : ∀ e : E, HNTensorK K Dom (inc e)),
      evalSubTNK inc U G (boundaryLegs inc G) xG =
      ∑ wR : LegAssign Dom W_R,
        (∏ e : ↥(G \ S), U e.val (fun l =>
          if hB : l.val ∈ boundaryLegs inc G then xG ⟨l.val, hB⟩
          else wR ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
            ⟨Finset.mem_biUnion.mpr ⟨e.val, (Finset.mem_sdiff.mp e.2).1, l.2⟩, hB⟩, by
            intro hWS
            have hEndpoints := (mem_intLegs_iff hDeg S l.val).mp hWS
            rcases ((hDeg l.val).2 e.val).mp l.2 with hE1 | hE2
            · exact (Finset.mem_sdiff.mp e.2).2 (hE1 ▸ hEndpoints.1)
            · exact (Finset.mem_sdiff.mp e.2).2 (hE2 ▸ hEndpoints.2)⟩⟩)) *
        evalSubTNK inc U S (boundaryLegs inc S) (fun l =>
          if hB : l.val ∈ boundaryLegs inc G then xG ⟨l.val, hB⟩
          else wR ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
            ⟨Finset.mem_biUnion.mpr (by
              rcases (Finset.mem_filter.mp l.2).2.1 with ⟨e, heS, hle⟩
              exact ⟨e, hSG heS, hle⟩), hB⟩,
            fun hWS => (Finset.mem_sdiff.mp hWS).2 l.2⟩⟩) := by
    intro U
    change (∑ wG : LegAssign Dom W_G, _) = _
    rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro wR _
    rw [evalSubTNK, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro wS _
    rw [← Equiv.prod_comp eG, Fintype.prod_sum_type]
    congr 1
    · apply Finset.prod_congr rfl; intro e _
      dsimp only [eG, Equiv.coe_fn_mk]
      apply congrArg (U e.val); funext ⟨l, hl⟩
      by_cases hB : l ∈ boundaryLegs inc G
      · simp only [hB, ↓reduceDIte]
      · have hNotWS : l ∉ W_S := by
          intro hWS
          have hEp := (mem_intLegs_iff hDeg S l).mp hWS
          rcases ((hDeg l).2 e.val).mp hl with h1 | h2
          · exact (Finset.mem_sdiff.mp e.2).2 (h1 ▸ hEp.1)
          · exact (Finset.mem_sdiff.mp e.2).2 (h2 ▸ hEp.2)
        simp only [hB, hNotWS, ↓reduceDIte, eW, Equiv.coe_fn_mk]
    · apply Finset.prod_congr rfl; intro e _
      dsimp only [eG, Equiv.coe_fn_mk]
      apply congrArg (U e.val); funext ⟨l, hl⟩
      by_cases hBS : l ∈ boundaryLegs inc S
      · by_cases hBG : l ∈ boundaryLegs inc G
        · simp only [hBS, hBG, ↓reduceDIte]
        · have hNotWS : l ∉ W_S := fun h => (Finset.mem_sdiff.mp h).2 hBS
          simp only [hBS, hBG, hNotWS, ↓reduceDIte, eW, Equiv.coe_fn_mk]
      · have hWS : l ∈ W_S := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, hl⟩, hBS⟩
        have hNotBG : l ∉ boundaryLegs inc G := (Finset.mem_sdiff.mp (hIntSub hWS)).2
        simp only [hBS, hNotBG, hWS, ↓reduceDIte, eW, Equiv.coe_fn_mk]; rfl
  rw [hFactor T, hFactor T']
  apply Finset.sum_congr rfl; intro wR _
  rw [hS]
  congr 1
  apply Finset.prod_congr rfl; intro e _
  rw [hOut e.val e.2]

/-- Local monochrome flip inside a block `G`: flipping an observed premise `S ⊆ G` that is
monochromatic in `B` preserves the open contraction of `G`. -/
lemma evalSubColor_flip_of_subset (hDeg : IsDegTwo inc ep₁ ep₂)
    {T₀ T₁ : ∀ e : E, HNTensorK K Dom (inc e)}
    {G S B : Finset E} (hSG : S ⊆ G)
    (hMono : Disjoint B S ∨ S ⊆ B)
    (hPrem : evalSubTNK inc T₀ S (boundaryLegs inc S) =
      evalSubTNK inc T₁ S (boundaryLegs inc S)) :
    evalSubTNK inc (mixT T₀ T₁ B) G (boundaryLegs inc G) =
      evalSubTNK inc (mixT T₀ T₁ (symmDiff B S)) G (boundaryLegs inc G) := by
  apply evalSubTNK_replace_subblock hDeg _ _ hSG
  · intro e he
    have heNotS : e ∉ S := (Finset.mem_sdiff.mp he).2
    have hIff : e ∈ symmDiff B S ↔ e ∈ B := by
      simp [Finset.mem_symmDiff, heNotS]
    simp only [mixT, hIff]
  · rcases hMono with hDisj | hSub
    · have hEq0 : ∀ e ∈ S, mixT T₀ T₁ B e = T₀ e := fun e he => by
        have : e ∉ B := Finset.disjoint_right.mp hDisj he
        simp only [mixT, this, ↓reduceIte]
      have hEq1 : ∀ e ∈ S, mixT T₀ T₁ (symmDiff B S) e = T₁ e := fun e he => by
        have hNotB : e ∉ B := Finset.disjoint_right.mp hDisj he
        have hMem : e ∈ symmDiff B S := Finset.mem_symmDiff.mpr (Or.inr ⟨he, hNotB⟩)
        simp only [mixT, hMem, ↓reduceIte]
      have hL : evalSubTNK inc (mixT T₀ T₁ B) S (boundaryLegs inc S) =
          evalSubTNK inc T₀ S (boundaryLegs inc S) := by
        funext x; unfold evalSubTNK
        apply Finset.sum_congr rfl; intro w _
        apply Finset.prod_congr rfl; intro e _; rw [hEq0 e.val e.2]
      have hR : evalSubTNK inc (mixT T₀ T₁ (symmDiff B S)) S (boundaryLegs inc S) =
          evalSubTNK inc T₁ S (boundaryLegs inc S) := by
        funext x; unfold evalSubTNK
        apply Finset.sum_congr rfl; intro w _
        apply Finset.prod_congr rfl; intro e _; rw [hEq1 e.val e.2]
      rw [hL, hR, hPrem]
    · have hEq1 : ∀ e ∈ S, mixT T₀ T₁ B e = T₁ e := fun e he => by
        have : e ∈ B := hSub he
        simp only [mixT, this, ↓reduceIte]
      have hEq0 : ∀ e ∈ S, mixT T₀ T₁ (symmDiff B S) e = T₀ e := fun e he => by
        have hB : e ∈ B := hSub he
        have hNot : e ∉ symmDiff B S := by
          simp only [Finset.mem_symmDiff, hB, he, not_true_eq_false, and_false, or_self,
            not_false_eq_true]
        simp only [mixT, hNot, ↓reduceIte]
      have hL : evalSubTNK inc (mixT T₀ T₁ B) S (boundaryLegs inc S) =
          evalSubTNK inc T₁ S (boundaryLegs inc S) := by
        funext x; unfold evalSubTNK
        apply Finset.sum_congr rfl; intro w _
        apply Finset.prod_congr rfl; intro e _; rw [hEq1 e.val e.2]
      have hR : evalSubTNK inc (mixT T₀ T₁ (symmDiff B S)) S (boundaryLegs inc S) =
          evalSubTNK inc T₀ S (boundaryLegs inc S) := by
        funext x; unfold evalSubTNK
        apply Finset.sum_congr rfl; intro w _
        apply Finset.prod_congr rfl; intro e _; rw [hEq0 e.val e.2]
      rw [hL, hR, hPrem]

/-- Global monochrome flip: flipping an observed premise `S` monochromatic in `B` preserves
`evalColor T₀ T₁ B`. -/
lemma evalColor_flip (hDeg : IsDegTwo inc ep₁ ep₂)
    {T₀ T₁ : ∀ e : E, HNTensorK K Dom (inc e)}
    {S B : Finset E} (hMono : Disjoint B S ∨ S ⊆ B)
    (hPrem : evalSubTNK inc T₀ S (boundaryLegs inc S) =
      evalSubTNK inc T₁ S (boundaryLegs inc S)) :
    evalColor T₀ T₁ B = evalColor T₀ T₁ (symmDiff B S) := by
  have hSub := evalSubColor_flip_of_subset hDeg (G := Finset.univ) (Finset.subset_univ S) hMono hPrem
  unfold evalColor evalFullTNK
  rw [evalSubTNK_congr_set inc (mixT T₀ T₁ B) rfl (boundaryLegs_univ inc).symm emptyLegAssign,
      evalSubTNK_congr_set inc (mixT T₀ T₁ (symmDiff B S)) rfl (boundaryLegs_univ inc).symm emptyLegAssign]
  exact congrFun hSub _

/-- Wire-slot assignment in the duplicated block `(G, Side)`:
- `false` reads `w₀ l`
- `true` reads `w₁ l` (only ever returned when `l ∈ G.biUnion inc`). -/
def dupSlot (inc : E → Finset L) (G : Finset E) (Side : Finset L)
    (copy1 : Bool) (e : E) (l : L) : Bool :=
  if e ∈ G then
    if copy1 then decide (l ∉ Side ∩ boundaryLegs inc G)
    else decide (l ∈ Side ∩ boundaryLegs inc G)
  else false

/-- Leg assignment fed to copy-0 of `e : E` in the duplicated contraction. -/
def dupLeg0 (G : Finset E) (Side : Finset L)
    (w₀ : ∀ l : L, Dom l) (w₁ : LegAssign Dom (G.biUnion inc))
    (e : E) : LegAssign Dom (inc e) := fun l =>
  if h : e ∈ G ∧ l.val ∈ Side ∩ boundaryLegs inc G then
    w₁ ⟨l.val, Finset.mem_biUnion.mpr ⟨e, h.1, l.2⟩⟩
  else w₀ l.val

/-- Leg assignment fed to copy-1 of `g ∈ G` in the duplicated contraction. -/
def dupLeg1 (G : Finset E) (Side : Finset L)
    (w₀ : ∀ l : L, Dom l) (w₁ : LegAssign Dom (G.biUnion inc))
    (g : ↥G) : LegAssign Dom (inc g.val) := fun l =>
  if _ : l.val ∈ Side ∩ boundaryLegs inc G then w₀ l.val
  else w₁ ⟨l.val, Finset.mem_biUnion.mpr ⟨g.val, g.2, l.2⟩⟩

/-- Full contraction of the duplicated graph `(G, Side, J)` at coloring `(C₀, C₁)`
(`C₀ ⊆ E` for copy-0, `C₁ ⊆ G` for copy-1). -/
noncomputable def evalDupColor (T₀ T₁ : ∀ e : E, HNTensorK K Dom (inc e))
    (G : Finset E) (Side : Finset L)
    (J : Matrix (LegAssign Dom (boundaryLegs inc G \ Side))
      (LegAssign Dom (Side ∩ boundaryLegs inc G)) K)
    (C₀ C₁ : Finset E) : K :=
  ∑ w₀ : (∀ l : L, Dom l), ∑ w₁ : LegAssign Dom (G.biUnion inc),
    J (fun l => w₁ ⟨l.val, boundaryLegs_subset_biUnion inc G (Finset.mem_sdiff.mp l.2).1⟩)
      (fun l => w₁ ⟨l.val, boundaryLegs_subset_biUnion inc G (Finset.mem_inter.mp l.2).2⟩) *
    (∏ e : E, mixT T₀ T₁ C₀ e (dupLeg0 G Side w₀ w₁ e)) *
    (∏ g : ↥G, mixT T₀ T₁ C₁ g.val (dupLeg1 G Side w₀ w₁ g))

/-- Flattened matrix `M` of the open contraction of `G` under coloring `B`, with rows on
`BSide = Side ∩ boundaryLegs inc G` and columns on `BSide' = boundaryLegs inc G \ Side`. -/
noncomputable def blockFlatMat (T₀ T₁ : ∀ e : E, HNTensorK K Dom (inc e))
    (G : Finset E) (Side : Finset L) (B : Finset E) :
    Matrix (LegAssign Dom (Side ∩ boundaryLegs inc G))
      (LegAssign Dom (boundaryLegs inc G \ Side)) K :=
  Matrix.of fun xS xR =>
    evalSubTNK inc (mixT T₀ T₁ B) G (boundaryLegs inc G) (fun l =>
      if h : l.val ∈ Side then xS ⟨l.val, Finset.mem_inter.mpr ⟨h, l.2⟩⟩
      else xR ⟨l.val, Finset.mem_sdiff.mpr ⟨l.2, h⟩⟩)

/-- **Duplicated-Block Endpoint Identity (`evalDupColor_lift`):**
If `J` is an inner inverse of `M = blockFlatMat T₀ T₁ G Side B`, then lifting `B` to
`(B, B ∩ G)` in `evalDupColor` evaluates to `evalColor T₀ T₁ B`! -/
lemma evalDupColor_lift (hDeg : IsDegTwo inc ep₁ ep₂)
    (T₀ T₁ : ∀ e : E, HNTensorK K Dom (inc e))
    (G : Finset E) (Side : Finset L) (B : Finset E)
    (J : Matrix (LegAssign Dom (boundaryLegs inc G \ Side))
      (LegAssign Dom (Side ∩ boundaryLegs inc G)) K)
    (hInv : ∀ (xSE : LegAssign Dom (Side ∩ boundaryLegs inc G))
        (xRE : LegAssign Dom (boundaryLegs inc G \ Side)),
      (∑ xS : LegAssign Dom (Side ∩ boundaryLegs inc G),
        ∑ xR : LegAssign Dom (boundaryLegs inc G \ Side),
          blockFlatMat T₀ T₁ G Side B xSE xR * J xR xS *
            blockFlatMat T₀ T₁ G Side B xS xRE) =
        blockFlatMat T₀ T₁ G Side B xSE xRE) :
    evalDupColor T₀ T₁ G Side J B B = evalColor T₀ T₁ B := by
  let BSide := Side ∩ boundaryLegs inc G
  let BSide' := boundaryLegs inc G \ Side
  let IntG := intLegs inc G
  let ExtOrB := (Finset.univ : Finset L) \ IntG
  -- Split `w₀ : ∀ l, Dom l` into `(wExt : LegAssign Dom ExtOrB, wInt0 : LegAssign Dom IntG)`
  let eW0 : (LegAssign Dom ExtOrB × LegAssign Dom IntG) ≃ (∀ l : L, Dom l) :=
    { toFun := fun ⟨wE, wI⟩ l =>
        if h : l ∈ IntG then wI ⟨l, h⟩
        else wE ⟨l, Finset.mem_sdiff.mpr ⟨Finset.mem_univ l, h⟩⟩
      invFun := fun w₀ => (fun l => w₀ l.val, fun l => w₀ l.val)
      left_inv := fun ⟨wE, wI⟩ => Prod.ext
        (funext fun ⟨l, hl⟩ => by simp only [(Finset.mem_sdiff.mp hl).2, ↓reduceDIte])
        (funext fun ⟨l, hl⟩ => by simp only [hl, ↓reduceDIte])
      right_inv := fun w₀ => by funext l; by_cases h : l ∈ IntG <;> simp only [h, ↓reduceDIte] }
  -- Split `w₁ : LegAssign Dom (G.biUnion inc)` into `(xS : BSide, xR : BSide', wInt1 : IntG)`
  let eW1 : ((LegAssign Dom BSide × LegAssign Dom BSide') × LegAssign Dom IntG) ≃
      LegAssign Dom (G.biUnion inc) :=
    { toFun := fun ⟨⟨xS, xR⟩, wI⟩ l =>
        if hB : l.val ∈ boundaryLegs inc G then
          if hS : l.val ∈ Side then xS ⟨l.val, Finset.mem_inter.mpr ⟨hS, hB⟩⟩
          else xR ⟨l.val, Finset.mem_sdiff.mpr ⟨hB, hS⟩⟩
        else wI ⟨l.val, Finset.mem_sdiff.mpr ⟨l.2, hB⟩⟩
      invFun := fun w₁ =>
        ((fun l => w₁ ⟨l.val, boundaryLegs_subset_biUnion inc G (Finset.mem_inter.mp l.2).2⟩,
          fun l => w₁ ⟨l.val, boundaryLegs_subset_biUnion inc G (Finset.mem_sdiff.mp l.2).1⟩),
         fun l => w₁ ⟨l.val, (Finset.mem_sdiff.mp l.2).1⟩)
      left_inv := fun ⟨⟨xS, xR⟩, wI⟩ => Prod.ext
        (Prod.ext
          (funext fun ⟨l, hl⟩ => by
            have hS := (Finset.mem_inter.mp hl).1
            have hB := (Finset.mem_inter.mp hl).2
            simp only [hB, hS, ↓reduceDIte])
          (funext fun ⟨l, hl⟩ => by
            have hB := (Finset.mem_sdiff.mp hl).1
            have hS := (Finset.mem_sdiff.mp hl).2
            simp only [hB, hS, ↓reduceDIte]))
        (funext fun ⟨l, hl⟩ => by
          have hNotB := (Finset.mem_sdiff.mp hl).2
          simp only [hNotB, ↓reduceDIte])
      right_inv := fun w₁ => by
        funext ⟨l, hl⟩
        by_cases hB : l ∈ boundaryLegs inc G
        · by_cases hS : l ∈ Side <;> simp only [hB, hS, ↓reduceDIte]
        · simp only [hB, ↓reduceDIte] }
  let eE : (↥(Finset.univ \ G) ⊕ ↥G) ≃ E :=
    { toFun := fun s => match s with | Sum.inl e => e.val | Sum.inr g => g.val
      invFun := fun e => if h : e ∈ G then Sum.inr ⟨e, h⟩
        else Sum.inl ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, h⟩⟩
      left_inv := fun s => by
        rcases s with ⟨e, he⟩ | ⟨g, hg⟩
        · simp only [(Finset.mem_sdiff.mp he).2, ↓reduceDIte]
        · simp only [hg, ↓reduceDIte]
      right_inv := fun e => by by_cases h : e ∈ G <;> simp only [h, ↓reduceDIte] }
  -- Helper: contracting `G` over `IntG` gives `blockFlatMat`!
  have hBlockSum : ∀ (xS : LegAssign Dom BSide) (xR : LegAssign Dom BSide'),
      (∑ wI : LegAssign Dom IntG,
        ∏ g : ↥G, mixT T₀ T₁ B g.val (fun l =>
          if hB : l.val ∈ boundaryLegs inc G then
            if hS : l.val ∈ Side then xS ⟨l.val, Finset.mem_inter.mpr ⟨hS, hB⟩⟩
            else xR ⟨l.val, Finset.mem_sdiff.mpr ⟨hB, hS⟩⟩
          else wI ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨g.val, g.2, l.2⟩, hB⟩⟩)) =
      blockFlatMat T₀ T₁ G Side B xS xR := by
    intro xS xR
    simp only [blockFlatMat, Matrix.of_apply, evalSubTNK]
    rfl
  -- Expand LHS (`evalDupColor`)
  unfold evalDupColor
  rw [← Equiv.sum_comp eW0, Fintype.sum_prod_type]
  -- Swap `wInt0` inside `wExt`
  have hLHS : (∑ wE : LegAssign Dom ExtOrB, ∑ wI0 : LegAssign Dom IntG,
      ∑ w₁ : LegAssign Dom (G.biUnion inc),
        J (fun l => w₁ ⟨l.val, boundaryLegs_subset_biUnion inc G (Finset.mem_sdiff.mp l.2).1⟩)
          (fun l => w₁ ⟨l.val, boundaryLegs_subset_biUnion inc G (Finset.mem_inter.mp l.2).2⟩) *
        (∏ e : E, mixT T₀ T₁ B e (dupLeg0 G Side (eW0 (wE, wI0)) w₁ e)) *
        (∏ g : ↥G, mixT T₀ T₁ B g.val (dupLeg1 G Side (eW0 (wE, wI0)) w₁ g))) =
      ∑ wE : LegAssign Dom ExtOrB,
        (∏ e : ↥(Finset.univ \ G), mixT T₀ T₁ B e.val (fun l =>
          wE ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ l.val, fun hI => by
            have hEp := (mem_intLegs_iff hDeg G l.val).mp hI
            rcases ((hDeg l.val).2 e.val).mp l.2 with h1 | h2
            · exact (Finset.mem_sdiff.mp e.2).2 (h1 ▸ hEp.1)
            · exact (Finset.mem_sdiff.mp e.2).2 (h2 ▸ hEp.2)⟩⟩)) *
        (∑ xS : LegAssign Dom BSide, ∑ xR : LegAssign Dom BSide',
          blockFlatMat T₀ T₁ G Side B
            (fun l => wE ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ l.val,
              fun hI => (Finset.mem_sdiff.mp hI).2 (Finset.mem_inter.mp l.2).2⟩⟩) xR *
          J xR xS *
          blockFlatMat T₀ T₁ G Side B xS
            (fun l => wE ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ l.val,
              fun hI => (Finset.mem_sdiff.mp hI).2 (Finset.mem_sdiff.mp l.2).1⟩⟩)) := by
    apply Finset.sum_congr rfl; intro wE _
    let xSE : LegAssign Dom BSide := fun l =>
      wE ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ l.val,
        fun hI => (Finset.mem_sdiff.mp hI).2 (Finset.mem_inter.mp l.2).2⟩⟩
    let xRE : LegAssign Dom BSide' := fun l =>
      wE ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ l.val,
        fun hI => (Finset.mem_sdiff.mp hI).2 (Finset.mem_sdiff.mp l.2).1⟩⟩
    let extProd : K := ∏ e : ↥(Finset.univ \ G), mixT T₀ T₁ B e.val (fun l =>
      wE ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ l.val, fun hI => by
        have hEp := (mem_intLegs_iff hDeg G l.val).mp hI
        rcases ((hDeg l.val).2 e.val).mp l.2 with h1 | h2
        · exact (Finset.mem_sdiff.mp e.2).2 (h1 ▸ hEp.1)
        · exact (Finset.mem_sdiff.mp e.2).2 (h2 ▸ hEp.2)⟩⟩)
    -- Rewrite inner sums via `eW1`
    have hInner : ∀ wI0 : LegAssign Dom IntG,
        (∑ w₁ : LegAssign Dom (G.biUnion inc),
          J (fun l => w₁ ⟨l.val, boundaryLegs_subset_biUnion inc G (Finset.mem_sdiff.mp l.2).1⟩)
            (fun l => w₁ ⟨l.val, boundaryLegs_subset_biUnion inc G (Finset.mem_inter.mp l.2).2⟩) *
          (∏ e : E, mixT T₀ T₁ B e (dupLeg0 G Side (eW0 (wE, wI0)) w₁ e)) *
          (∏ g : ↥G, mixT T₀ T₁ B g.val (dupLeg1 G Side (eW0 (wE, wI0)) w₁ g))) =
        extProd *
          ∑ xS : LegAssign Dom BSide, ∑ xR : LegAssign Dom BSide',
            J xR xS *
            (∏ g : ↥G, mixT T₀ T₁ B g.val (fun l =>
              if hB : l.val ∈ boundaryLegs inc G then
                if hS : l.val ∈ Side then xS ⟨l.val, Finset.mem_inter.mpr ⟨hS, hB⟩⟩
                else xRE ⟨l.val, Finset.mem_sdiff.mpr ⟨hB, hS⟩⟩
              else wI0 ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨g.val, g.2, l.2⟩, hB⟩⟩)) *
            blockFlatMat T₀ T₁ G Side B xSE xR := by
      intro wI0
      rw [← Equiv.sum_comp eW1, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro xS _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro xR _
      rw [← hBlockSum xSE xR, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro wI1 _
      -- Match J arguments and products
      have hJ : J (fun l => eW1 ((xS, xR), wI1) ⟨l.val, boundaryLegs_subset_biUnion inc G (Finset.mem_sdiff.mp l.2).1⟩)
                  (fun l => eW1 ((xS, xR), wI1) ⟨l.val, boundaryLegs_subset_biUnion inc G (Finset.mem_inter.mp l.2).2⟩) =
                J xR xS := by
        congr 1
        · funext ⟨l, hl⟩
          simp only [eW1, Equiv.coe_fn_mk, (Finset.mem_sdiff.mp hl).1, (Finset.mem_sdiff.mp hl).2, ↓reduceDIte]
        · funext ⟨l, hl⟩
          simp only [eW1, Equiv.coe_fn_mk, (Finset.mem_inter.mp hl).1, (Finset.mem_inter.mp hl).2, ↓reduceDIte]
      rw [hJ, ← Equiv.prod_comp eE, Fintype.prod_sum_type]
      have hPOut : (∏ e : ↥(Finset.univ \ G), mixT T₀ T₁ B (eE (Sum.inl e))
          (dupLeg0 G Side (eW0 (wE, wI0)) (eW1 ((xS, xR), wI1)) (eE (Sum.inl e)))) = extProd := by
        apply Finset.prod_congr rfl; intro e _
        dsimp only [eE, Equiv.coe_fn_mk]
        apply congrArg (mixT T₀ T₁ B e.val); funext ⟨l, hl⟩
        have hNotG : e.val ∉ G := (Finset.mem_sdiff.mp e.2).2
        have hNotI : l ∉ IntG := fun hI => by
          have hEp := (mem_intLegs_iff hDeg G l).mp hI
          rcases ((hDeg l).2 e.val).mp hl with h1 | h2
          · exact hNotG (h1 ▸ hEp.1)
          · exact hNotG (h2 ▸ hEp.2)
        simp only [dupLeg0, hNotG, false_and, ↓reduceDIte, eW0, hNotI, Equiv.coe_fn_mk]
      have hPG0 : (∏ g : ↥G, mixT T₀ T₁ B (eE (Sum.inr g))
          (dupLeg0 G Side (eW0 (wE, wI0)) (eW1 ((xS, xR), wI1)) (eE (Sum.inr g)))) =
          ∏ g : ↥G, mixT T₀ T₁ B g.val (fun l =>
            if hB : l.val ∈ boundaryLegs inc G then
              if hS : l.val ∈ Side then xS ⟨l.val, Finset.mem_inter.mpr ⟨hS, hB⟩⟩
              else xRE ⟨l.val, Finset.mem_sdiff.mpr ⟨hB, hS⟩⟩
            else wI0 ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨g.val, g.2, l.2⟩, hB⟩⟩) := by
        apply Finset.prod_congr rfl; intro g _
        dsimp only [eE, Equiv.coe_fn_mk]
        apply congrArg (mixT T₀ T₁ B g.val); funext ⟨l, hl⟩
        by_cases hB : l ∈ boundaryLegs inc G
        · by_cases hS : l ∈ Side
          · have hMem : g.val ∈ G ∧ l ∈ Side ∩ boundaryLegs inc G := ⟨g.2, Finset.mem_inter.mpr ⟨hS, hB⟩⟩
            simp only [dupLeg0, hMem, hB, hS, ↓reduceDIte, eW1, Equiv.coe_fn_mk, and_self]
          · have hNot : ¬(g.val ∈ G ∧ l ∈ Side ∩ boundaryLegs inc G) := fun h => hS (Finset.mem_inter.mp h.2).1
            have hNotI : l ∉ IntG := fun hI => (Finset.mem_sdiff.mp hI).2 hB
            simp only [dupLeg0, hNot, hB, hS, ↓reduceDIte, eW0, hNotI, Equiv.coe_fn_mk, xRE]
        · have hNot : ¬(g.val ∈ G ∧ l ∈ Side ∩ boundaryLegs inc G) := fun h => hB (Finset.mem_inter.mp h.2).2
          have hI : l ∈ IntG := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨g.val, g.2, hl⟩, hB⟩
          simp only [dupLeg0, hNot, hB, ↓reduceDIte, eW0, hI, Equiv.coe_fn_mk]
      have hPG1 : (∏ g : ↥G, mixT T₀ T₁ B g.val
          (dupLeg1 G Side (eW0 (wE, wI0)) (eW1 ((xS, xR), wI1)) g)) =
          ∏ g : ↥G, mixT T₀ T₁ B g.val (fun l =>
            if hB : l.val ∈ boundaryLegs inc G then
              if hS : l.val ∈ Side then xSE ⟨l.val, Finset.mem_inter.mpr ⟨hS, hB⟩⟩
              else xR ⟨l.val, Finset.mem_sdiff.mpr ⟨hB, hS⟩⟩
            else wI1 ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨g.val, g.2, l.2⟩, hB⟩⟩) := by
        apply Finset.prod_congr rfl; intro g _
        apply congrArg (mixT T₀ T₁ B g.val); funext ⟨l, hl⟩
        by_cases hB : l ∈ boundaryLegs inc G
        · by_cases hS : l ∈ Side
          · have hMem : l ∈ Side ∩ boundaryLegs inc G := Finset.mem_inter.mpr ⟨hS, hB⟩
            have hNotI : l ∉ IntG := fun hI => (Finset.mem_sdiff.mp hI).2 hB
            simp only [dupLeg1, hMem, hB, hS, ↓reduceDIte, eW0, hNotI, Equiv.coe_fn_mk, xSE]
          · have hNot : l ∉ Side ∩ boundaryLegs inc G := fun h => hS (Finset.mem_inter.mp h).1
            simp only [dupLeg1, hNot, hB, hS, ↓reduceDIte, eW1, Equiv.coe_fn_mk]
        · have hNot : l ∉ Side ∩ boundaryLegs inc G := fun h => hB (Finset.mem_inter.mp h).2
          simp only [dupLeg1, hNot, hB, ↓reduceDIte, eW1, Equiv.coe_fn_mk]
      rw [hPOut, hPG0, hPG1]; ring
    simp_rw [hInner, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro xS _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro xR _
    rw [← hBlockSum xS xRE, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro wI0 _
    ring
  have hInv' : ∀ (xSE : LegAssign Dom BSide) (xRE : LegAssign Dom BSide'),
      (∑ xS : LegAssign Dom BSide, ∑ xR : LegAssign Dom BSide',
        blockFlatMat T₀ T₁ G Side B xSE xR * J xR xS *
          blockFlatMat T₀ T₁ G Side B xS xRE) =
        blockFlatMat T₀ T₁ G Side B xSE xRE := hInv
  rw [hLHS]
  simp_rw [hInv']
  -- Now expand RHS (`evalColor T₀ T₁ B`) via `eW0` and `eE`!
  unfold evalColor evalFullTNK evalSubTNK
  let eAll : (∀ l : L, Dom l) ≃ LegAssign Dom ((Finset.univ : Finset E).biUnion inc \ ∅) :=
    { toFun := fun w l => w l.val
      invFun := fun w l => w ⟨l, by simp [biUnion_univ_eq hDeg]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  symm
  rw [← Equiv.sum_comp eAll, ← Equiv.sum_comp eW0, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro wE _
  rw [← hBlockSum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro wI0 _
  have hProdU : (∏ e : ↥(Finset.univ : Finset E), mixT T₀ T₁ B e.val
      (fun l => if h : l.val ∈ (∅ : Finset L) then emptyLegAssign ⟨l.val, h⟩
        else eAll (eW0 (wE, wI0)) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
      ∏ e : E, mixT T₀ T₁ B e (fun l => eW0 (wE, wI0) l.val) :=
    Fintype.prod_equiv (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)) _
      (fun e : E => mixT T₀ T₁ B e (fun l => eW0 (wE, wI0) l.val)) (fun e => by
        apply congrArg (mixT T₀ T₁ B e.val); funext ⟨l, hl⟩
        simp only [Finset.notMem_empty, ↓reduceDIte, eAll, Equiv.coe_fn_mk])
  rw [hProdU, ← Equiv.prod_comp eE, Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl; intro e _
    dsimp only [eE, Equiv.coe_fn_mk]
    apply congrArg (mixT T₀ T₁ B e.val); funext ⟨l, hl⟩
    have hNotI : l ∉ IntG := fun hI => by
      have hEp := (mem_intLegs_iff hDeg G l).mp hI
      rcases ((hDeg l).2 e.val).mp hl with h1 | h2
      · exact (Finset.mem_sdiff.mp e.2).2 (h1 ▸ hEp.1)
      · exact (Finset.mem_sdiff.mp e.2).2 (h2 ▸ hEp.2)
    simp only [eW0, Equiv.coe_fn_mk, hNotI, ↓reduceDIte]
  · apply Finset.prod_congr rfl; intro g _
    dsimp only [eE, Equiv.coe_fn_mk]
    apply congrArg (mixT T₀ T₁ B g.val); funext ⟨l, hl⟩
    by_cases hB : l ∈ boundaryLegs inc G
    · have hNotI : l ∉ IntG := fun hI => (Finset.mem_sdiff.mp hI).2 hB
      by_cases hS : l ∈ Side <;> simp only [eW0, Equiv.coe_fn_mk, hB, hS, hNotI, ↓reduceDIte]
    · have hI : l ∈ IntG := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨g.val, g.2, hl⟩, hB⟩
      simp only [eW0, Equiv.coe_fn_mk, hB, hI, ↓reduceDIte]

/-- Valid lifted occurrence `(U₀, U₁)` of a premise `S ⊆ E` in the duplicated graph `(G, Side)`. -/
def ValidDupOcc (inc : E → Finset L) (ep₁ ep₂ : L → E)
    (G : Finset E) (Side : Finset L) (S U₀ U₁ : Finset E) : Prop :=
  U₁ ⊆ G ∧ Disjoint U₀ U₁ ∧ U₀ ∪ U₁ = S ∧
  ∀ l : L, ep₁ l ∈ S → ep₂ l ∈ S →
    dupSlot inc G Side (decide (ep₁ l ∈ U₁)) (ep₁ l) l =
      dupSlot inc G Side (decide (ep₂ l ∈ U₁)) (ep₂ l) l

/-- **Duplicated-Block Lifted Flip Soundness (`evalDupColor_flip`):**
Flipping any monochromatic valid occurrence `(U₀, U₁)` of an observed premise `S` preserves
`evalDupColor` over EVERY field `K`! -/
lemma evalDupColor_flip (hDeg : IsDegTwo inc ep₁ ep₂)
    {T₀ T₁ : ∀ e : E, HNTensorK K Dom (inc e)}
    {G : Finset E} {Side : Finset L}
    {J : Matrix (LegAssign Dom (boundaryLegs inc G \ Side))
      (LegAssign Dom (Side ∩ boundaryLegs inc G)) K}
    {S U₀ U₁ C₀ C₁ : Finset E}
    (hOcc : ValidDupOcc inc ep₁ ep₂ G Side S U₀ U₁)
    (hMono : (Disjoint C₀ U₀ ∧ Disjoint C₁ U₁) ∨ (U₀ ⊆ C₀ ∧ U₁ ⊆ C₁))
    (hPrem : evalSubTNK inc T₀ S (boundaryLegs inc S) =
      evalSubTNK inc T₁ S (boundaryLegs inc S)) :
    evalDupColor T₀ T₁ G Side J C₀ C₁ =
      evalDupColor T₀ T₁ G Side J (symmDiff C₀ U₀) (symmDiff C₁ U₁) := by
  rcases hOcc with ⟨hU1G, hDisjU, hUnionU, hEdgeMatch⟩
  let IntS := intLegs inc S
  -- For each `l ∈ IntS`, define its shared wire slot `slotOf l : Bool` (true = w₁, false = w₀)
  let slotOf (l : L) : Bool := dupSlot inc G Side (decide (ep₁ l ∈ U₁)) (ep₁ l) l
  -- Key properties of `slotOf l` for `l ∈ IntS`:
  have hSlotMemG : ∀ l ∈ IntS, slotOf l = true → l ∈ G.biUnion inc := by
    intro l _ hSlot
    dsimp only [slotOf, dupSlot] at hSlot
    by_cases h1G : ep₁ l ∈ G
    · exact Finset.mem_biUnion.mpr ⟨ep₁ l, h1G, ((hDeg l).2 _).mpr (Or.inl rfl)⟩
    · simp only [h1G, ↓reduceIte, Bool.false_eq_true] at hSlot
  -- No wire `(l, slotOf l)` for `l ∈ IntS` is ever read by `J`!
  have hSlotNotBdry : ∀ l ∈ IntS, slotOf l = true → l ∉ boundaryLegs inc G := by
    intro l hl hSlot hBG
    have hEpS := (mem_intLegs_iff hDeg S l).mp hl
    have hEq := hEdgeMatch l hEpS.1 hEpS.2
    rcases (mem_boundaryLegs_iff hDeg G l).mp hBG with ⟨h1G, h2NotG⟩ | ⟨h1NotG, h2G⟩
    · have h2False : dupSlot inc G Side (decide (ep₂ l ∈ U₁)) (ep₂ l) l = false := by
        simp only [dupSlot, h2NotG, ↓reduceIte]
      have : slotOf l = false := hEq.trans h2False
      rw [hSlot] at this; cases this
    · have h1False : slotOf l = false := by
        simp only [slotOf, dupSlot, h1NotG, ↓reduceIte]
      rw [hSlot] at h1False; cases h1False
  -- For `l ∈ IntS` with `slotOf l = true`, BOTH endpoints are in `G` and BOTH are in `U₁`!
  have hSlotTrueBothU1 : ∀ l ∈ IntS, slotOf l = true →
      ep₁ l ∈ G ∧ ep₂ l ∈ G ∧ ep₁ l ∈ U₁ ∧ ep₂ l ∈ U₁ := by
    intro l hl hSlot
    have hEpS := (mem_intLegs_iff hDeg S l).mp hl
    have hEq := hEdgeMatch l hEpS.1 hEpS.2
    have hNotB := hSlotNotBdry l hl hSlot
    have h1G : ep₁ l ∈ G := by
      by_contra h1; simp only [slotOf, dupSlot, h1, ↓reduceIte, Bool.false_eq_true] at hSlot
    have h2G : ep₂ l ∈ G := by
      by_contra h2; exact hNotB ((mem_boundaryLegs_iff hDeg G l).mpr (Or.inl ⟨h1G, h2⟩))
    have hNotSide : l ∉ Side ∩ boundaryLegs inc G := fun h => hNotB (Finset.mem_inter.mp h).2
    have h1U1 : ep₁ l ∈ U₁ := by
      by_contra h1
      simp only [slotOf, dupSlot, h1G, h1, decide_false, hNotSide, ↓reduceIte, decide_false] at hSlot
      cases hSlot
    have h2U1 : ep₂ l ∈ U₁ := by
      by_contra h2
      have h2f : dupSlot inc G Side (decide (ep₂ l ∈ U₁)) (ep₂ l) l = false := by
        simp only [dupSlot, h2G, h2, decide_false, hNotSide, Bool.false_eq_true, ↓reduceIte]
      have : slotOf l = false := hEq.trans h2f
      rw [hSlot] at this; cases this
    exact ⟨h1G, h2G, h1U1, h2U1⟩
  -- For `l ∈ IntS` with `slotOf l = false`, neither endpoint in `E \ U₀` reads `w₀ l` and
  -- neither endpoint in `G \ U₁` reads `w₀ l`!
  have hSlotFalseSafe0 : ∀ l ∈ IntS, slotOf l = false → ∀ e : E, e ∉ U₀ → l ∈ inc e →
      e ∈ G ∧ l ∈ Side ∩ boundaryLegs inc G := by
    intro l hl hSlot e heNotU0 hle
    have hEpS := (mem_intLegs_iff hDeg S l).mp hl
    have heS : e ∈ S := by
      rcases ((hDeg l).2 e).mp hle with rfl | rfl
      · exact hEpS.1
      · exact hEpS.2
    have heU1 : e ∈ U₁ := by
      rw [← hUnionU] at heS
      exact (Finset.mem_union.mp heS).resolve_left heNotU0
    have heG : e ∈ G := hU1G heU1
    have hSlotE : dupSlot inc G Side (decide (e ∈ U₁)) e l = false := by
      rcases ((hDeg l).2 e).mp hle with rfl | rfl
      · exact hSlot
      · exact (hEdgeMatch l hEpS.1 hEpS.2).symm.trans hSlot
    simp only [dupSlot, heG, heU1, decide_true, ↓reduceIte, decide_eq_false_iff_not, not_not] at hSlotE
    exact ⟨heG, hSlotE⟩
  have hSlotFalseSafe1 : ∀ l ∈ IntS, slotOf l = false → ∀ g : ↥G, g.val ∉ U₁ → l ∈ inc g.val →
      l ∉ Side ∩ boundaryLegs inc G := by
    intro l hl hSlot g hgNotU1 hlg
    have hEpS := (mem_intLegs_iff hDeg S l).mp hl
    have hSlotG : dupSlot inc G Side (decide (g.val ∈ U₁)) g.val l = false := by
      rcases ((hDeg l).2 g.val).mp hlg with h1 | h2
      · rw [h1]; exact hSlot
      · rw [h2]; exact (hEdgeMatch l hEpS.1 hEpS.2).symm.trans hSlot
    simp only [dupSlot, g.2, hgNotU1, decide_false, Bool.false_eq_true, ↓reduceIte,
      decide_eq_false_iff_not] at hSlotG
    exact hSlotG
  -- Split `(w₀, w₁)` into `(wOut, wIn)` where `wIn : LegAssign Dom IntS` carries `(l, slotOf l)`
  -- and `wOut` carries `(w₀' on L \ IntS0, w₁' on G.biUnion inc \ IntS1)`!
  let IntS0 := IntS.filter (fun l => slotOf l == false)
  let IntS1 := IntS.filter (fun l => slotOf l == true)
  let Rem0 := (Finset.univ : Finset L) \ IntS0
  let Rem1 := G.biUnion inc \ IntS1
  let eW : ((LegAssign Dom Rem0 × LegAssign Dom Rem1) × LegAssign Dom IntS) ≃
      ((∀ l : L, Dom l) × LegAssign Dom (G.biUnion inc)) :=
    { toFun := fun ⟨⟨r0, r1⟩, wIn⟩ =>
        (fun l => if h : l ∈ IntS0 then wIn ⟨l, (Finset.mem_filter.mp h).1⟩
                  else r0 ⟨l, Finset.mem_sdiff.mpr ⟨Finset.mem_univ l, h⟩⟩,
         fun l => if h : l.val ∈ IntS1 then wIn ⟨l.val, (Finset.mem_filter.mp h).1⟩
                  else r1 ⟨l.val, Finset.mem_sdiff.mpr ⟨l.2, h⟩⟩)
      invFun := fun ⟨w₀, w₁⟩ =>
        ((fun l => w₀ l.val, fun l => w₁ ⟨l.val, (Finset.mem_sdiff.mp l.2).1⟩),
         fun l => if h : slotOf l.val = true then w₁ ⟨l.val, hSlotMemG l.val l.2 h⟩ else w₀ l.val)
      left_inv := fun ⟨⟨r0, r1⟩, wIn⟩ => Prod.ext
        (Prod.ext
          (funext fun ⟨l, hl⟩ => by simp only [(Finset.mem_sdiff.mp hl).2, ↓reduceDIte])
          (funext fun ⟨l, hl⟩ => by simp only [(Finset.mem_sdiff.mp hl).2, ↓reduceDIte]))
        (funext fun ⟨l, hl⟩ => by
          by_cases hs : slotOf l = true
          · have h1 : l ∈ IntS1 := Finset.mem_filter.mpr ⟨hl, beq_iff_eq.mpr hs⟩
            simp only [hs, h1, ↓reduceDIte]
          · have hsf : slotOf l = false := Bool.eq_false_iff.mpr hs
            have h0 : l ∈ IntS0 := Finset.mem_filter.mpr ⟨hl, beq_iff_eq.mpr hsf⟩
            simp only [hs, h0, Bool.false_eq_true, ↓reduceDIte])
      right_inv := fun ⟨w₀, w₁⟩ => Prod.ext
        (funext fun l => by
          by_cases h0 : l ∈ IntS0
          · have hsf : slotOf l = false := beq_iff_eq.mp (Finset.mem_filter.mp h0).2
            simp only [h0, hsf, Bool.false_eq_true, ↓reduceDIte]
          · simp only [h0, ↓reduceDIte])
        (funext fun ⟨l, hl⟩ => by
          by_cases h1 : l ∈ IntS1
          · have hst : slotOf l = true := beq_iff_eq.mp (Finset.mem_filter.mp h1).2
            simp only [h1, hst, ↓reduceDIte]
          · simp only [h1, ↓reduceDIte]) }
  -- Split products: `E = (univ \ U₀) ⊕ U₀` and `G = (G \ U₁) ⊕ U₁`, and join `U₀ ⊕ U₁ ≃ S`!
  let eE0 : (↥(Finset.univ \ U₀) ⊕ ↥U₀) ≃ E :=
    { toFun := fun s => match s with | Sum.inl e => e.val | Sum.inr e => e.val
      invFun := fun e => if h : e ∈ U₀ then Sum.inr ⟨e, h⟩
        else Sum.inl ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, h⟩⟩
      left_inv := fun s => by
        rcases s with ⟨e, he⟩ | ⟨e, he⟩
        · simp only [(Finset.mem_sdiff.mp he).2, ↓reduceDIte]
        · simp only [he, ↓reduceDIte]
      right_inv := fun e => by by_cases h : e ∈ U₀ <;> simp only [h, ↓reduceDIte] }
  let eG1 : (↥(G \ U₁) ⊕ ↥U₁) ≃ ↥G :=
    { toFun := fun s => match s with
        | Sum.inl g => ⟨g.val, (Finset.mem_sdiff.mp g.2).1⟩
        | Sum.inr g => ⟨g.val, hU1G g.2⟩
      invFun := fun g => if h : g.val ∈ U₁ then Sum.inr ⟨g.val, h⟩
        else Sum.inl ⟨g.val, Finset.mem_sdiff.mpr ⟨g.2, h⟩⟩
      left_inv := fun s => by
        rcases s with ⟨g, hg⟩ | ⟨g, hg⟩
        · simp only [(Finset.mem_sdiff.mp hg).2, ↓reduceDIte]
        · simp only [hg, ↓reduceDIte]
      right_inv := fun ⟨g, hg⟩ => by by_cases h : g ∈ U₁ <;> simp only [h, ↓reduceDIte] }
  let eUS : (↥U₀ ⊕ ↥U₁) ≃ ↥S :=
    { toFun := fun s => match s with
        | Sum.inl e => ⟨e.val, hUnionU ▸ Finset.mem_union_left U₁ e.2⟩
        | Sum.inr e => ⟨e.val, hUnionU ▸ Finset.mem_union_right U₀ e.2⟩
      invFun := fun e =>
        if h : e.val ∈ U₀ then Sum.inl ⟨e.val, h⟩
        else Sum.inr ⟨e.val, (Finset.mem_union.mp (hUnionU.symm ▸ e.2)).resolve_left h⟩
      left_inv := fun s => by
        rcases s with ⟨e, he⟩ | ⟨e, he⟩
        · simp only [he, ↓reduceDIte]
        · have hne : e ∉ U₀ := Finset.disjoint_right.mp hDisjU he
          simp only [hne, ↓reduceDIte]
      right_inv := fun ⟨e, he⟩ => by by_cases h : e ∈ U₀ <;> simp only [h, ↓reduceDIte] }
  -- Helper: evaluate `evalDupColor` at any `(D₀, D₁)` matching `T_b` on `(U₀, U₁)`!
  have hFactor : ∀ (D₀ D₁ : Finset E) (Tb : ∀ e : E, HNTensorK K Dom (inc e)),
      (∀ e ∈ U₀, mixT T₀ T₁ D₀ e = Tb e) →
      (∀ e ∈ U₁, mixT T₀ T₁ D₁ e = Tb e) →
      evalDupColor T₀ T₁ G Side J D₀ D₁ =
      ∑ r : (LegAssign Dom Rem0 × LegAssign Dom Rem1),
        J (fun l => r.2 ⟨l.val, Finset.mem_sdiff.mpr
            ⟨boundaryLegs_subset_biUnion inc G (Finset.mem_sdiff.mp l.2).1,
             fun h1 => hSlotNotBdry l.val (Finset.mem_filter.mp h1).1
               (beq_iff_eq.mp (Finset.mem_filter.mp h1).2) (Finset.mem_sdiff.mp l.2).1⟩⟩)
          (fun l => r.2 ⟨l.val, Finset.mem_sdiff.mpr
            ⟨boundaryLegs_subset_biUnion inc G (Finset.mem_inter.mp l.2).2,
             fun h1 => hSlotNotBdry l.val (Finset.mem_filter.mp h1).1
               (beq_iff_eq.mp (Finset.mem_filter.mp h1).2) (Finset.mem_inter.mp l.2).2⟩⟩) *
        (∏ e : ↥(Finset.univ \ U₀), mixT T₀ T₁ D₀ e.val (fun l =>
          if h : e.val ∈ G ∧ l.val ∈ Side ∩ boundaryLegs inc G then
            r.2 ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, h.1, l.2⟩,
              fun h1 => hSlotNotBdry l.val (Finset.mem_filter.mp h1).1
                (beq_iff_eq.mp (Finset.mem_filter.mp h1).2) (Finset.mem_inter.mp h.2).2⟩⟩
          else r.1 ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ l.val, fun h0 =>
            h (hSlotFalseSafe0 l.val (Finset.mem_filter.mp h0).1
              (beq_iff_eq.mp (Finset.mem_filter.mp h0).2) e.val (Finset.mem_sdiff.mp e.2).2 l.2)⟩⟩)) *
        (∏ g : ↥(G \ U₁), mixT T₀ T₁ D₁ g.val (fun l =>
          if h : l.val ∈ Side ∩ boundaryLegs inc G then
            r.1 ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ l.val, fun h0 =>
              hSlotFalseSafe1 l.val (Finset.mem_filter.mp h0).1
                (beq_iff_eq.mp (Finset.mem_filter.mp h0).2) ⟨g.val, (Finset.mem_sdiff.mp g.2).1⟩
                (Finset.mem_sdiff.mp g.2).2 l.2 h⟩⟩
          else r.2 ⟨l.val, Finset.mem_sdiff.mpr
            ⟨Finset.mem_biUnion.mpr ⟨g.val, (Finset.mem_sdiff.mp g.2).1, l.2⟩, fun h1 => by
              have hBoth := hSlotTrueBothU1 l.val (Finset.mem_filter.mp h1).1
                (beq_iff_eq.mp (Finset.mem_filter.mp h1).2)
              rcases ((hDeg l.val).2 g.val).mp l.2 with hE1 | hE2
              · exact (Finset.mem_sdiff.mp g.2).2 (hE1 ▸ hBoth.2.2.1)
              · exact (Finset.mem_sdiff.mp g.2).2 (hE2 ▸ hBoth.2.2.2)⟩⟩)) *
        evalSubTNK inc Tb S (boundaryLegs inc S) (fun l =>
          let eIn : E := if ep₁ l.val ∈ S then ep₁ l.val else ep₂ l.val
          if hSl : dupSlot inc G Side (decide (eIn ∈ U₁)) eIn l.val = true then
            r.2 ⟨l.val, Finset.mem_sdiff.mpr ⟨by
              have heInG : eIn ∈ G := by
                by_contra hng; simp only [dupSlot, hng, ↓reduceIte, Bool.false_eq_true] at hSl
              have hle : l.val ∈ inc eIn := by
                dsimp only [eIn]
                by_cases h1 : ep₁ l.val ∈ S
                · simp only [h1, ↓reduceIte]; exact ((hDeg l.val).2 _).mpr (Or.inl rfl)
                · simp only [h1, ↓reduceIte]; exact ((hDeg l.val).2 _).mpr (Or.inr rfl)
              exact Finset.mem_biUnion.mpr ⟨eIn, heInG, hle⟩,
              fun h1 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 l.2⟩⟩
          else r.1 ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ l.val,
            fun h0 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h0).1).2 l.2⟩⟩) := by
    intro D₀ D₁ Tb hD0 hD1
    unfold evalDupColor
    let F : ((∀ l : L, Dom l) × LegAssign Dom (G.biUnion inc)) → K := fun p =>
      (J (fun l => p.2 ⟨l.val, boundaryLegs_subset_biUnion inc G (Finset.mem_sdiff.mp l.2).1⟩)
         (fun l => p.2 ⟨l.val, boundaryLegs_subset_biUnion inc G (Finset.mem_inter.mp l.2).2⟩) *
        ∏ e : E, mixT T₀ T₁ D₀ e (dupLeg0 G Side p.1 p.2 e)) *
      ∏ g : ↥G, mixT T₀ T₁ D₁ g.val (dupLeg1 G Side p.1 p.2 g)
    change (∑ w₀ : ∀ l : L, Dom l, ∑ w₁ : LegAssign Dom (G.biUnion inc), F (w₀, w₁)) = _
    rw [← Fintype.sum_prod_type F, ← Equiv.sum_comp eW, Fintype.sum_prod_type]
    dsimp only [F]
    apply Finset.sum_congr rfl; intro r _
    rw [evalSubTNK, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro wIn _
    dsimp only [eW, Equiv.coe_fn_mk]
    let w0 : ∀ l : L, Dom l := fun l =>
      if h : l ∈ IntS0 then wIn ⟨l, (Finset.mem_filter.mp h).1⟩
      else r.1 ⟨l, Finset.mem_sdiff.mpr ⟨Finset.mem_univ l, h⟩⟩
    let w1 : LegAssign Dom (G.biUnion inc) := fun l =>
      if h : l.val ∈ IntS1 then wIn ⟨l.val, (Finset.mem_filter.mp h).1⟩
      else r.2 ⟨l.val, Finset.mem_sdiff.mpr ⟨l.2, h⟩⟩
    change J (fun l => w1 ⟨l.val, boundaryLegs_subset_biUnion inc G (Finset.mem_sdiff.mp l.2).1⟩)
        (fun l => w1 ⟨l.val, boundaryLegs_subset_biUnion inc G (Finset.mem_inter.mp l.2).2⟩) *
      (∏ e : E, mixT T₀ T₁ D₀ e (dupLeg0 G Side w0 w1 e)) *
      (∏ g : ↥G, mixT T₀ T₁ D₁ g.val (dupLeg1 G Side w0 w1 g)) = _
    -- Match J
    have hJ : J (fun l => w1 ⟨l.val, boundaryLegs_subset_biUnion inc G (Finset.mem_sdiff.mp l.2).1⟩)
                (fun l => w1 ⟨l.val, boundaryLegs_subset_biUnion inc G (Finset.mem_inter.mp l.2).2⟩) =
              J (fun l => r.2 ⟨l.val, Finset.mem_sdiff.mpr
                  ⟨boundaryLegs_subset_biUnion inc G (Finset.mem_sdiff.mp l.2).1,
                   fun h1 => hSlotNotBdry l.val (Finset.mem_filter.mp h1).1
                     (beq_iff_eq.mp (Finset.mem_filter.mp h1).2) (Finset.mem_sdiff.mp l.2).1⟩⟩)
                (fun l => r.2 ⟨l.val, Finset.mem_sdiff.mpr
                  ⟨boundaryLegs_subset_biUnion inc G (Finset.mem_inter.mp l.2).2,
                   fun h1 => hSlotNotBdry l.val (Finset.mem_filter.mp h1).1
                     (beq_iff_eq.mp (Finset.mem_filter.mp h1).2) (Finset.mem_inter.mp l.2).2⟩⟩) := by
      congr 1
      · funext ⟨l, hl⟩
        have hNot : l ∉ IntS1 := fun h1 => hSlotNotBdry l (Finset.mem_filter.mp h1).1
          (beq_iff_eq.mp (Finset.mem_filter.mp h1).2) (Finset.mem_sdiff.mp hl).1
        simp only [w1, hNot, ↓reduceDIte]
      · funext ⟨l, hl⟩
        have hNot : l ∉ IntS1 := fun h1 => hSlotNotBdry l (Finset.mem_filter.mp h1).1
          (beq_iff_eq.mp (Finset.mem_filter.mp h1).2) (Finset.mem_inter.mp hl).2
        simp only [w1, hNot, ↓reduceDIte]
    rw [hJ, ← Equiv.prod_comp eE0, Fintype.prod_sum_type, ← Equiv.prod_comp eG1, Fintype.prod_sum_type]
    -- Match outside copy-0 product
    have hOut0 : (∏ e : ↥(Finset.univ \ U₀), mixT T₀ T₁ D₀ (eE0 (Sum.inl e))
        (dupLeg0 G Side w0 w1 (eE0 (Sum.inl e)))) =
        ∏ e : ↥(Finset.univ \ U₀), mixT T₀ T₁ D₀ e.val (fun l =>
          if h : e.val ∈ G ∧ l.val ∈ Side ∩ boundaryLegs inc G then
            r.2 ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, h.1, l.2⟩,
              fun h1 => hSlotNotBdry l.val (Finset.mem_filter.mp h1).1
                (beq_iff_eq.mp (Finset.mem_filter.mp h1).2) (Finset.mem_inter.mp h.2).2⟩⟩
          else r.1 ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ l.val, fun h0 =>
            h (hSlotFalseSafe0 l.val (Finset.mem_filter.mp h0).1
              (beq_iff_eq.mp (Finset.mem_filter.mp h0).2) e.val (Finset.mem_sdiff.mp e.2).2 l.2)⟩⟩) := by
      apply Finset.prod_congr rfl; intro e _
      dsimp only [eE0, Equiv.coe_fn_mk]
      apply congrArg (mixT T₀ T₁ D₀ e.val); funext ⟨l, hl⟩
      by_cases h : e.val ∈ G ∧ l ∈ Side ∩ boundaryLegs inc G
      · have hNot1 : l ∉ IntS1 := fun h1 => hSlotNotBdry l (Finset.mem_filter.mp h1).1
          (beq_iff_eq.mp (Finset.mem_filter.mp h1).2) (Finset.mem_inter.mp h.2).2
        simp only [dupLeg0, h, and_self, w1, hNot1, ↓reduceDIte]
      · have hNot0 : l ∉ IntS0 := fun h0 => h (hSlotFalseSafe0 l (Finset.mem_filter.mp h0).1
          (beq_iff_eq.mp (Finset.mem_filter.mp h0).2) e.val (Finset.mem_sdiff.mp e.2).2 hl)
        simp only [dupLeg0, h, w0, hNot0, ↓reduceDIte]
    -- Match outside copy-1 product
    have hOut1 : (∏ g : ↥(G \ U₁), mixT T₀ T₁ D₁ (eG1 (Sum.inl g)).val
        (dupLeg1 G Side w0 w1 (eG1 (Sum.inl g)))) =
        ∏ g : ↥(G \ U₁), mixT T₀ T₁ D₁ g.val (fun l =>
          if h : l.val ∈ Side ∩ boundaryLegs inc G then
            r.1 ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ l.val, fun h0 =>
              hSlotFalseSafe1 l.val (Finset.mem_filter.mp h0).1
                (beq_iff_eq.mp (Finset.mem_filter.mp h0).2) ⟨g.val, (Finset.mem_sdiff.mp g.2).1⟩
                (Finset.mem_sdiff.mp g.2).2 l.2 h⟩⟩
          else r.2 ⟨l.val, Finset.mem_sdiff.mpr
            ⟨Finset.mem_biUnion.mpr ⟨g.val, (Finset.mem_sdiff.mp g.2).1, l.2⟩, fun h1 => by
              have hBoth := hSlotTrueBothU1 l.val (Finset.mem_filter.mp h1).1
                (beq_iff_eq.mp (Finset.mem_filter.mp h1).2)
              rcases ((hDeg l.val).2 g.val).mp l.2 with hE1 | hE2
              · exact (Finset.mem_sdiff.mp g.2).2 (hE1 ▸ hBoth.2.2.1)
              · exact (Finset.mem_sdiff.mp g.2).2 (hE2 ▸ hBoth.2.2.2)⟩⟩) := by
      apply Finset.prod_congr rfl; intro g _
      dsimp only [eG1, Equiv.coe_fn_mk]
      apply congrArg (mixT T₀ T₁ D₁ g.val); funext ⟨l, hl⟩
      by_cases h : l ∈ Side ∩ boundaryLegs inc G
      · have hNot0 : l ∉ IntS0 := fun h0 => hSlotFalseSafe1 l (Finset.mem_filter.mp h0).1
          (beq_iff_eq.mp (Finset.mem_filter.mp h0).2) ⟨g.val, (Finset.mem_sdiff.mp g.2).1⟩
          (Finset.mem_sdiff.mp g.2).2 hl h
        simp only [dupLeg1, h, w0, hNot0, ↓reduceDIte]
      · have hNot1 : l ∉ IntS1 := fun h1 => by
          have hBoth := hSlotTrueBothU1 l (Finset.mem_filter.mp h1).1
            (beq_iff_eq.mp (Finset.mem_filter.mp h1).2)
          rcases ((hDeg l).2 g.val).mp hl with hE1 | hE2
          · exact (Finset.mem_sdiff.mp g.2).2 (hE1 ▸ hBoth.2.2.1)
          · exact (Finset.mem_sdiff.mp g.2).2 (hE2 ▸ hBoth.2.2.2)
        simp only [dupLeg1, h, w1, hNot1, ↓reduceDIte]
    -- Match the `U₀ × U₁` product with the `S` product via `eUS`!
    have hIn : (∏ e : ↥U₀, mixT T₀ T₁ D₀ (eE0 (Sum.inr e)) (dupLeg0 G Side w0 w1 (eE0 (Sum.inr e)))) *
        (∏ g : ↥U₁, mixT T₀ T₁ D₁ (eG1 (Sum.inr g)).val (dupLeg1 G Side w0 w1 (eG1 (Sum.inr g)))) =
        ∏ e : ↥S, Tb e.val (fun l =>
          if hB : l.val ∈ boundaryLegs inc S then
            let eIn : E := if ep₁ l.val ∈ S then ep₁ l.val else ep₂ l.val
            if hSl : dupSlot inc G Side (decide (eIn ∈ U₁)) eIn l.val = true then
              r.2 ⟨l.val, Finset.mem_sdiff.mpr ⟨by
                have heInG : eIn ∈ G := by
                  by_contra hng; simp only [dupSlot, hng, ↓reduceIte, Bool.false_eq_true] at hSl
                have hle : l.val ∈ inc eIn := by
                  dsimp only [eIn]
                  by_cases h1 : ep₁ l.val ∈ S
                  · simp only [h1, ↓reduceIte]; exact ((hDeg l.val).2 _).mpr (Or.inl rfl)
                  · simp only [h1, ↓reduceIte]; exact ((hDeg l.val).2 _).mpr (Or.inr rfl)
                exact Finset.mem_biUnion.mpr ⟨eIn, heInG, hle⟩,
                fun h1 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 hB⟩⟩
            else r.1 ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ l.val,
              fun h0 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h0).1).2 hB⟩⟩
          else wIn ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, hB⟩⟩) := by
      rw [← Equiv.prod_comp eUS, Fintype.prod_sum_type]
      congr 1
      · apply Finset.prod_congr rfl; intro e _
        dsimp only [eE0, eUS, Equiv.coe_fn_mk]
        rw [hD0 e.val e.2]
        apply congrArg (Tb e.val); funext ⟨l, hl⟩
        have heNotU1 : e.val ∉ U₁ := Finset.disjoint_left.mp hDisjU e.2
        have heS : e.val ∈ S := hUnionU ▸ Finset.mem_union_left U₁ e.2
        by_cases hB : l ∈ boundaryLegs inc S
        · have heInEq : (if ep₁ l ∈ S then ep₁ l else ep₂ l) = e.val := by
            rcases (mem_boundaryLegs_iff hDeg S l).mp hB with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · simp only [h1, ↓reduceIte]
              rcases ((hDeg l).2 e.val).mp hl with hEq | hEq
              · exact hEq.symm
              · exact absurd (hEq ▸ heS) h2
            · simp only [h1, ↓reduceIte]
              rcases ((hDeg l).2 e.val).mp hl with hEq | hEq
              · exact absurd (hEq ▸ heS) h1
              · exact hEq.symm
          have hNot0 : l ∉ IntS0 := fun h0 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h0).1).2 hB
          have hNot1 : l ∉ IntS1 := fun h1 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 hB
          by_cases hC : e.val ∈ G ∧ l ∈ Side ∩ boundaryLegs inc G
          · have hSl : dupSlot inc G Side (decide ((if ep₁ l ∈ S then ep₁ l else ep₂ l) ∈ U₁))
                (if ep₁ l ∈ S then ep₁ l else ep₂ l) l = true := by
              rw [heInEq]; simp only [dupSlot, hC.1, heNotU1, decide_false, hC.2, decide_true, Bool.false_eq_true, ↓reduceIte]
            simp only [dupLeg0, hB, hC, and_self, w1, hNot1, hSl, ↓reduceDIte]
          · have hSl : dupSlot inc G Side (decide ((if ep₁ l ∈ S then ep₁ l else ep₂ l) ∈ U₁))
                (if ep₁ l ∈ S then ep₁ l else ep₂ l) l ≠ true := by
              rw [heInEq]; simp only [dupSlot, heNotU1, decide_false]
              by_cases hg : e.val ∈ G
              · have hns : l ∉ Side ∩ boundaryLegs inc G := fun hs => hC ⟨hg, hs⟩
                simp only [hg, hns, decide_false, ↓reduceIte, ne_eq, Bool.false_eq_true, not_false_eq_true]
              · simp only [hg, ↓reduceIte, ne_eq, Bool.false_eq_true, not_false_eq_true]
            simp only [dupLeg0, hB, hC, w0, hNot0, hSl, Bool.false_eq_true, ↓reduceDIte]
        · have hlInt : l ∈ IntS := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, heS, hl⟩, hB⟩
          have hEpS := (mem_intLegs_iff hDeg S l).mp hlInt
          have hSlotE : slotOf l = dupSlot inc G Side false e.val l := by
            have hEq := hEdgeMatch l hEpS.1 hEpS.2
            rcases ((hDeg l).2 e.val).mp hl with h1 | h2
            · simp only [slotOf, ← h1, heNotU1, decide_false]
            · rw [show slotOf l = dupSlot inc G Side (decide (ep₂ l ∈ U₁)) (ep₂ l) l from hEq]
              simp only [← h2, heNotU1, decide_false]
          by_cases hC : e.val ∈ G ∧ l ∈ Side ∩ boundaryLegs inc G
          · have hst : slotOf l = true := by
              rw [hSlotE]; simp only [dupSlot, hC.1, hC.2, decide_true, Bool.false_eq_true, ↓reduceIte]
            have h1 : l ∈ IntS1 := Finset.mem_filter.mpr ⟨hlInt, beq_iff_eq.mpr hst⟩
            simp only [dupLeg0, hB, hC, and_self, w1, h1, ↓reduceDIte]
          · have hsf : slotOf l = false := by
              rw [hSlotE]; simp only [dupSlot]
              by_cases hg : e.val ∈ G
              · have hns : l ∉ Side ∩ boundaryLegs inc G := fun hs => hC ⟨hg, hs⟩
                simp only [hg, hns, decide_false, Bool.false_eq_true, ↓reduceIte]
              · simp only [hg, ↓reduceIte]
            have h0 : l ∈ IntS0 := Finset.mem_filter.mpr ⟨hlInt, beq_iff_eq.mpr hsf⟩
            simp only [dupLeg0, hB, hC, w0, h0, ↓reduceDIte]
      · apply Finset.prod_congr rfl; intro g _
        dsimp only [eG1, eUS, Equiv.coe_fn_mk]
        rw [hD1 g.val g.2]
        apply congrArg (Tb g.val); funext ⟨l, hl⟩
        have hgG : g.val ∈ G := hU1G g.2
        have hgS : g.val ∈ S := hUnionU ▸ Finset.mem_union_right U₀ g.2
        by_cases hB : l ∈ boundaryLegs inc S
        · have hgInEq : (if ep₁ l ∈ S then ep₁ l else ep₂ l) = g.val := by
            rcases (mem_boundaryLegs_iff hDeg S l).mp hB with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · simp only [h1, ↓reduceIte]
              rcases ((hDeg l).2 g.val).mp hl with hEq | hEq
              · exact hEq.symm
              · exact absurd (hEq ▸ hgS) h2
            · simp only [h1, ↓reduceIte]
              rcases ((hDeg l).2 g.val).mp hl with hEq | hEq
              · exact absurd (hEq ▸ hgS) h1
              · exact hEq.symm
          have hNot0 : l ∉ IntS0 := fun h0 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h0).1).2 hB
          have hNot1 : l ∉ IntS1 := fun h1 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 hB
          by_cases hC : l ∈ Side ∩ boundaryLegs inc G
          · have hSl : dupSlot inc G Side (decide ((if ep₁ l ∈ S then ep₁ l else ep₂ l) ∈ U₁))
                (if ep₁ l ∈ S then ep₁ l else ep₂ l) l ≠ true := by
              rw [hgInEq]; simp only [dupSlot, hgG, g.2, decide_true, hC, not_true_eq_false,
                decide_false, ↓reduceIte, ne_eq, Bool.false_eq_true, not_false_eq_true]
            simp only [dupLeg1, hB, hC, w0, hNot0, hSl, Bool.false_eq_true, ↓reduceDIte]
          · have hSl : dupSlot inc G Side (decide ((if ep₁ l ∈ S then ep₁ l else ep₂ l) ∈ U₁))
                (if ep₁ l ∈ S then ep₁ l else ep₂ l) l = true := by
              rw [hgInEq]; simp only [dupSlot, hgG, g.2, decide_true, hC, not_false_eq_true, ↓reduceIte]
            simp only [dupLeg1, hB, hC, w1, hNot1, hSl, ↓reduceDIte]
        · have hlInt : l ∈ IntS := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨g.val, hgS, hl⟩, hB⟩
          have hEpS := (mem_intLegs_iff hDeg S l).mp hlInt
          have hSlotG : slotOf l = dupSlot inc G Side true g.val l := by
            have hEq := hEdgeMatch l hEpS.1 hEpS.2
            rcases ((hDeg l).2 g.val).mp hl with h1 | h2
            · simp only [slotOf, ← h1, g.2, decide_true]
            · rw [show slotOf l = dupSlot inc G Side (decide (ep₂ l ∈ U₁)) (ep₂ l) l from hEq]
              simp only [← h2, g.2, decide_true]
          by_cases hC : l ∈ Side ∩ boundaryLegs inc G
          · have hsf : slotOf l = false := by
              rw [hSlotG]; simp only [dupSlot, hgG, hC, not_true_eq_false, decide_false, ↓reduceIte]
            have h0 : l ∈ IntS0 := Finset.mem_filter.mpr ⟨hlInt, beq_iff_eq.mpr hsf⟩
            simp only [dupLeg1, hB, hC, w0, h0, ↓reduceDIte]
          · have hst : slotOf l = true := by
              rw [hSlotG]; simp only [dupSlot, hgG, hC, not_false_eq_true, decide_true, ↓reduceIte]
            have h1 : l ∈ IntS1 := Finset.mem_filter.mpr ⟨hlInt, beq_iff_eq.mpr hst⟩
            simp only [dupLeg1, hB, hC, w1, h1, ↓reduceDIte]
    rw [hOut0, hOut1]
    have hRe : ∀ a b c d e : K, (a * (b * c)) * (d * e) = a * b * d * (c * e) := fun _ _ _ _ _ => by ring
    rw [hRe, hIn]; rfl
  -- Now apply `hFactor` to `(C₀, C₁)` and `(symmDiff C₀ U₀, symmDiff C₁ U₁)`!
  have hOutEq0 : ∀ e ∈ (Finset.univ : Finset E) \ U₀,
      mixT T₀ T₁ C₀ e = mixT T₀ T₁ (symmDiff C₀ U₀) e := by
    intro e he
    have hne : e ∉ U₀ := (Finset.mem_sdiff.mp he).2
    by_cases hc : e ∈ C₀ <;> simp [mixT, Finset.mem_symmDiff, hc, hne]
  have hOutEq1 : ∀ g ∈ G \ U₁, mixT T₀ T₁ C₁ g = mixT T₀ T₁ (symmDiff C₁ U₁) g := by
    intro g hg
    have hne : g ∉ U₁ := (Finset.mem_sdiff.mp hg).2
    by_cases hc : g ∈ C₁ <;> simp [mixT, Finset.mem_symmDiff, hc, hne]
  rcases hMono with ⟨hD0, hD1⟩ | ⟨hS0, hS1⟩
  · rw [hFactor C₀ C₁ T₀
          (fun e he => by simp [mixT, Finset.disjoint_right.mp hD0 he])
          (fun e he => by simp [mixT, Finset.disjoint_right.mp hD1 he]),
        hFactor (symmDiff C₀ U₀) (symmDiff C₁ U₁) T₁
          (fun e he => by
            have hmem : e ∈ symmDiff C₀ U₀ := Finset.mem_symmDiff.mpr (Or.inr ⟨he, Finset.disjoint_right.mp hD0 he⟩)
            simp [mixT, hmem])
          (fun e he => by
            have hmem : e ∈ symmDiff C₁ U₁ := Finset.mem_symmDiff.mpr (Or.inr ⟨he, Finset.disjoint_right.mp hD1 he⟩)
            simp [mixT, hmem])]
    apply Finset.sum_congr rfl; intro r _
    rw [hPrem]
    congr 1; congr 1
    · congr 1
      apply Finset.prod_congr rfl; intro e _; rw [hOutEq0 e.val e.2]
    · apply Finset.prod_congr rfl; intro g _; rw [hOutEq1 g.val g.2]
  · rw [hFactor C₀ C₁ T₁
          (fun e he => by simp [mixT, hS0 he])
          (fun e he => by simp [mixT, hS1 he]),
        hFactor (symmDiff C₀ U₀) (symmDiff C₁ U₁) T₀
          (fun e he => by
            have hNot : e ∉ symmDiff C₀ U₀ := by
              simp [Finset.mem_symmDiff, hS0 he, he]
            simp [mixT, hNot])
          (fun e he => by
            have hNot : e ∉ symmDiff C₁ U₁ := by
              simp [Finset.mem_symmDiff, hS1 he, he]
            simp [mixT, hNot])]
    apply Finset.sum_congr rfl; intro r _
    rw [hPrem]
    congr 1; congr 1
    · congr 1
      apply Finset.prod_congr rfl; intro e _; rw [hOutEq0 e.val e.2]
    · apply Finset.prod_congr rfl; intro g _; rw [hOutEq1 g.val g.2]

/-- `evalDupColor` depends on `C₁` only through `C₁ ∩ G`. -/
lemma evalDupColor_inter_right (T₀ T₁ : ∀ e : E, HNTensorK K Dom (inc e))
    (G : Finset E) (Side : Finset L)
    (J : Matrix (LegAssign Dom (boundaryLegs inc G \ Side))
      (LegAssign Dom (Side ∩ boundaryLegs inc G)) K)
    (C₀ C₁ : Finset E) :
    evalDupColor T₀ T₁ G Side J C₀ C₁ = evalDupColor T₀ T₁ G Side J C₀ (C₁ ∩ G) := by
  unfold evalDupColor
  apply Finset.sum_congr rfl; intro w₀ _
  apply Finset.sum_congr rfl; intro w₁ _
  congr 1
  apply Finset.prod_congr rfl; intro g _
  by_cases hg : g.val ∈ C₁ <;> simp [mixT, hg, g.2]

private lemma blockFlatMat_eq_of_sub_eq
    {T₀ T₁ : ∀ e : E, HNTensorK K Dom (inc e)}
    {G : Finset E} {Side : Finset L} {B₁ B₂ : Finset E}
    (hBlockEq : evalSubTNK inc (mixT T₀ T₁ B₁) G (boundaryLegs inc G) =
      evalSubTNK inc (mixT T₀ T₁ B₂) G (boundaryLegs inc G))
    (xS : LegAssign Dom (Side ∩ boundaryLegs inc G))
    (xR : LegAssign Dom (boundaryLegs inc G \ Side)) :
    blockFlatMat T₀ T₁ G Side B₁ xS xR = blockFlatMat T₀ T₁ G Side B₂ xS xR := by
  simp only [blockFlatMat, Matrix.of_apply]
  exact congrFun hBlockEq (fun l =>
    if h : l.val ∈ Side then xS ⟨l.val, Finset.mem_inter.mpr ⟨h, l.2⟩⟩
    else xR ⟨l.val, Finset.mem_sdiff.mpr ⟨l.2, h⟩⟩)

private lemma exists_common_innerInv_sum {m n : Type} [Fintype m] [Fintype n]
    (M₁ M₂ : Matrix m n K) (hEq : ∀ a b, M₁ a b = M₂ a b) :
    ∃ J : Matrix n m K,
      (∀ a b, (∑ x : m, ∑ y : n, M₁ a y * J y x * M₁ x b) = M₁ a b) ∧
      (∀ a b, (∑ x : m, ∑ y : n, M₂ a y * J y x * M₂ x b) = M₂ a b) := by
  have hMEq : M₁ = M₂ := funext fun a => funext fun b => hEq a b
  subst hMEq
  obtain ⟨J, hInv⟩ := exists_generalized_inverse_field M₁
  have hPt : ∀ a b, (∑ x : m, ∑ y : n, M₁ a y * J y x * M₁ x b) = M₁ a b := by
    intro a b
    have h := congrFun (congrFun hInv a) b
    simp only [Matrix.mul_apply, Finset.sum_mul] at h
    exact h
  exact ⟨J, hPt, hPt⟩

private lemma reflTransGen_eq_of_step {α β : Type} {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) (f : α → β)
    (hStep : ∀ x y, r x y → f x = f y) :
    f a = f b := by
  induction h with
  | refl => rfl
  | tail _ hab ih => exact ih.trans (hStep _ _ hab)

private lemma exists_dup_J (hDeg : IsDegTwo inc ep₁ ep₂)
    (T₀ T₁ : ∀ e : E, HNTensorK K Dom (inc e))
    (G : Finset E) (Side : Finset L) (B₁ B₂ : Finset E)
    (hBlockEq : evalSubTNK inc (mixT T₀ T₁ B₁) G (boundaryLegs inc G) =
      evalSubTNK inc (mixT T₀ T₁ B₂) G (boundaryLegs inc G)) :
    ∃ J : Matrix (LegAssign Dom (boundaryLegs inc G \ Side))
      (LegAssign Dom (Side ∩ boundaryLegs inc G)) K,
      evalColor T₀ T₁ B₁ = evalDupColor T₀ T₁ G Side J B₁ (B₁ ∩ G) ∧
      evalDupColor T₀ T₁ G Side J B₂ (B₂ ∩ G) = evalColor T₀ T₁ B₂ := by
  obtain ⟨J, hInv1, hInv2⟩ := exists_common_innerInv_sum
    (blockFlatMat T₀ T₁ G Side B₁) (blockFlatMat T₀ T₁ G Side B₂)
    (blockFlatMat_eq_of_sub_eq hBlockEq)
  exact ⟨J,
    (evalDupColor_lift hDeg T₀ T₁ G Side B₁ J hInv1).symm.trans
      (evalDupColor_inter_right T₀ T₁ G Side J B₁ B₁),
    (evalDupColor_inter_right T₀ T₁ G Side J B₂ B₂).symm.trans
      (evalDupColor_lift hDeg T₀ T₁ G Side B₂ J hInv2)⟩

private lemma evalDupColor_flip_pair (hDeg : IsDegTwo inc ep₁ ep₂)
    {T₀ T₁ : ∀ e : E, HNTensorK K Dom (inc e)}
    {G : Finset E} {Side : Finset L}
    {J : Matrix (LegAssign Dom (boundaryLegs inc G \ Side))
      (LegAssign Dom (Side ∩ boundaryLegs inc G)) K}
    {S U₀ U₁ : Finset E} {a b : Finset E × Finset E}
    (hOcc : ValidDupOcc inc ep₁ ep₂ G Side S U₀ U₁)
    (hMono : (Disjoint a.1 U₀ ∧ Disjoint a.2 U₁) ∨ (U₀ ⊆ a.1 ∧ U₁ ⊆ a.2))
    (hEq : b = (symmDiff a.1 U₀, symmDiff a.2 U₁))
    (hPrem : evalSubTNK inc T₀ S (boundaryLegs inc S) =
      evalSubTNK inc T₁ S (boundaryLegs inc S)) :
    evalDupColor T₀ T₁ G Side J a.1 a.2 = evalDupColor T₀ T₁ G Side J b.1 b.2 := by
  subst hEq
  exact evalDupColor_flip hDeg hOcc hMono hPrem

/-- **Master Duplicated-Block Inner-Inverse Equality (`evalColor_eq_of_dupPath`):**
If colorings `B₁, B₂` have equal open contractions on `G`, and `(B₁, B₁ ∩ G)` reaches `(B₂, B₂ ∩ G)`
via a sequence of monochromatic valid occurrences of observed premises in `(G, Side)`, then
`evalColor T₀ T₁ B₁ = evalColor T₀ T₁ B₂` over EVERY field `K`! -/
theorem evalColor_eq_of_dupPath (hDeg : IsDegTwo inc ep₁ ep₂)
    {T₀ T₁ : ∀ e : E, HNTensorK K Dom (inc e)}
    {P : Finset (Finset E)}
    (hPrem : ∀ S ∈ P, evalSubTNK inc T₀ S (boundaryLegs inc S) =
      evalSubTNK inc T₁ S (boundaryLegs inc S))
    {G : Finset E} {Side : Finset L} {B₁ B₂ : Finset E}
    (hBlockEq : evalSubTNK inc (mixT T₀ T₁ B₁) G (boundaryLegs inc G) =
      evalSubTNK inc (mixT T₀ T₁ B₂) G (boundaryLegs inc G))
    (hPath : Relation.ReflTransGen
      (fun p q : Finset E × Finset E =>
        ∃ S ∈ P, ∃ U₀ U₁ : Finset E,
          ValidDupOcc inc ep₁ ep₂ G Side S U₀ U₁ ∧
          ((Disjoint p.1 U₀ ∧ Disjoint p.2 U₁) ∨ (U₀ ⊆ p.1 ∧ U₁ ⊆ p.2)) ∧
          q = (symmDiff p.1 U₀, symmDiff p.2 U₁))
      (B₁, B₁ ∩ G) (B₂, B₂ ∩ G)) :
    evalColor T₀ T₁ B₁ = evalColor T₀ T₁ B₂ := by
  obtain ⟨J, hL, hR⟩ := exists_dup_J hDeg T₀ T₁ G Side B₁ B₂ hBlockEq
  have hStep : evalDupColor T₀ T₁ G Side J B₁ (B₁ ∩ G) =
      evalDupColor T₀ T₁ G Side J B₂ (B₂ ∩ G) :=
    reflTransGen_eq_of_step hPath
      (fun p : Finset E × Finset E => evalDupColor T₀ T₁ G Side J p.1 p.2)
      (fun _ _ ⟨S, hSP, U₀, U₁, hOcc, hMono, hEq⟩ =>
        evalDupColor_flip_pair hDeg hOcc hMono hEq (hPrem S hSP))
  exact hL.trans (hStep.trans hR)

end DuplicatedBlockEngine

/-! ### Part 1C — Zero-Safe Dimension-1 Entailment & Scalar Witness Lemmas -/

section Dim1General

private lemma zpow_sum₀ {K : Type} [Field K] {ι : Type} [DecidableEq ι]
    {a : K} (ha : a ≠ 0) (s : Finset ι) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, zpow_add₀ ha, ih]

/-- **Zero-Safe Dimension-1 Entailment via Integer Incidence Combination (`not_twinLE_one_of_intCombo`):**
Over EVERY field `K`, if there exist integer coefficients `c : Finset E → ℤ` on `P` such that
for every site `e : E`, `∑ A ∈ P, (if e ∈ A then c A else 0) = 1`, then NO dimension-1
separating twin exists (`¬ TwinLE K inc P 1`)! -/
theorem not_twinLE_one_of_intCombo {K : Type} [Field K] {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {P : Finset (Finset E)}
    (c : Finset E → ℤ)
    (hSum : ∀ e : E, (∑ A ∈ P, if e ∈ A then c A else 0) = 1) :
    ¬ TwinLE K inc P 1 := by
  rintro ⟨Dom, _, _, hCard, T₀, T₁, hPrem, hSep⟩
  have hSub : ∀ l : L, Subsingleton (Dom l) := fun l =>
    Fintype.card_le_one_iff_subsingleton.mp (hCard l)
  let WAll := (Finset.univ : Finset E).biUnion inc \ ∅
  by_cases hNE : Nonempty (LegAssign Dom WAll)
  · rcases hNE with ⟨wAll⟩
    have hLeg : ∀ e : E, LegAssign Dom (inc e) := fun e l =>
      wAll ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, l.2⟩,
        Finset.notMem_empty l.val⟩⟩
    let s₀ (e : E) : K := T₀ e (hLeg e)
    let s₁ (e : E) : K := T₁ e (hLeg e)
    have hSubEval : ∀ (T : ∀ e : E, HNTensorK K Dom (inc e)) (A : Finset E) (O : Finset L)
        (x : LegAssign Dom O),
        evalSubTNK inc T A O x = ∏ e ∈ A, T e (hLeg e) := by
      intro T A O x
      let wA : LegAssign Dom (A.biUnion inc \ O) := fun l =>
        wAll ⟨l.val, Finset.mem_sdiff.mpr ⟨by
          rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp l.2).1 with ⟨e, _, hle⟩
          exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, hle⟩, Finset.notMem_empty l.val⟩⟩
      unfold evalSubTNK
      rw [Finset.sum_eq_single wA]
      · rw [← Finset.prod_coe_sort A (fun e => T e (hLeg e))]
        apply Finset.prod_congr rfl; intro e _
        apply congrArg (T e.val); funext l
        exact (hSub l.val).elim _ _
      · intro w _ hne; exfalso; apply hne; funext l; exact (hSub l.val).elim _ _
      · intro h; exact absurd (Finset.mem_univ wA) h
    have hProdEq : ∀ A ∈ P, (∏ e ∈ A, s₀ e) = ∏ e ∈ A, s₁ e := by
      intro A hA
      let xA : LegAssign Dom (boundaryLegs inc A) := fun l =>
        wAll ⟨l.val, Finset.mem_sdiff.mpr ⟨by
          rcases (Finset.mem_filter.mp l.2).2.1 with ⟨e, _, hle⟩
          exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, hle⟩, Finset.notMem_empty l.val⟩⟩
      have hx := congrFun (hPrem A hA) xA
      rwa [hSubEval T₀ A _ xA, hSubEval T₁ A _ xA] at hx
    have hFullEq : (∏ e : E, s₀ e) = ∏ e : E, s₁ e := by
      by_cases hBothZero : (∏ e : E, s₀ e) = 0 ∧ (∏ e : E, s₁ e) = 0
      · exact hBothZero.1.trans hBothZero.2.symm
      · have hCover : ∀ e : E, ∃ A ∈ P, e ∈ A := by
          intro e
          by_contra hNo
          push Not at hNo
          have h0 : (∑ A ∈ P, if e ∈ A then c A else 0) = 0 :=
            Finset.sum_eq_zero fun A hA => by simp [hNo A hA]
          have := (hSum e).symm.trans h0
          omega
        have hNZ_both : (∀ e : E, s₀ e ≠ 0) ∧ (∀ e : E, s₁ e ≠ 0) := by
          have hStep : ∀ (a b : E → K),
              (∀ A ∈ P, (∏ e ∈ A, a e) = ∏ e ∈ A, b e) →
              (∏ e : E, a e) ≠ 0 → (∀ e : E, a e ≠ 0) ∧ (∀ e : E, b e ≠ 0) := by
            intro a b hAB haProd
            have ha : ∀ e : E, a e ≠ 0 := fun e he =>
              haProd (Finset.prod_eq_zero (Finset.mem_univ e) he)
            have hb : ∀ e : E, b e ≠ 0 := by
              intro e
              rcases hCover e with ⟨A, hAP, heA⟩
              have hA0 : (∏ u ∈ A, a u) ≠ 0 :=
                Finset.prod_ne_zero_iff.mpr fun u _ => ha u
              have hB0 : (∏ u ∈ A, b u) ≠ 0 := hAB A hAP ▸ hA0
              exact Finset.prod_ne_zero_iff.mp hB0 e heA
            exact ⟨ha, hb⟩
          by_cases h0 : (∏ e : E, s₀ e) ≠ 0
          · exact hStep s₀ s₁ hProdEq h0
          · push Not at h0
            have h1 : (∏ e : E, s₁ e) ≠ 0 := fun h1 => hBothZero ⟨h0, h1⟩
            exact (hStep s₁ s₀ (fun A hA => (hProdEq A hA).symm) h1).symm
        have hZpow : ∀ (a : E → K), (∀ e : E, a e ≠ 0) →
            (∏ A ∈ P, (∏ e ∈ A, a e) ^ (c A)) = ∏ e : E, a e := by
          intro a ha
          have hInner : ∀ A ∈ P, (∏ e ∈ A, a e) ^ (c A) =
              ∏ e : E, (a e) ^ (if e ∈ A then c A else 0) := by
            intro A _
            rw [← Finset.prod_zpow]
            rw [← Finset.prod_subset (Finset.subset_univ A)]
            · apply Finset.prod_congr rfl; intro e he; simp [he]
            · intro e _ heNot; simp [heNot]
          rw [Finset.prod_congr rfl hInner, Finset.prod_comm]
          apply Finset.prod_congr rfl; intro e _
          rw [← zpow_sum₀ (ha e), hSum e, zpow_one]
        calc (∏ e : E, s₀ e) = ∏ A ∈ P, (∏ e ∈ A, s₀ e) ^ (c A) := (hZpow s₀ hNZ_both.1).symm
          _ = ∏ A ∈ P, (∏ e ∈ A, s₁ e) ^ (c A) :=
              Finset.prod_congr rfl fun A hA => by rw [hProdEq A hA]
          _ = ∏ e : E, s₁ e := hZpow s₁ hNZ_both.2
    apply hSep; funext x
    unfold evalFullTNK
    rw [hSubEval T₀ Finset.univ ∅ x, hSubEval T₁ Finset.univ ∅ x]
    exact hFullEq
  · apply hSep; funext x
    have hEmpty : IsEmpty (LegAssign Dom WAll) := not_nonempty_iff.mp hNE
    unfold evalFullTNK evalSubTNK
    rw [Fintype.sum_empty, Fintype.sum_empty]

/-- **Sign-Vector Scalar Separation (`twinLE_one_of_signVec`):**
A Boolean parity vector `b : E → Bool` with even sum on every `A ∈ P` and odd total sum yields
a dimension-1 `±1` twin over EVERY field `K` with `(2 : K) ≠ 0`! -/
theorem twinLE_one_of_signVec {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {P : Finset (Finset E)}
    (b : E → Bool)
    (hPrem : ∀ A ∈ P, (∑ e ∈ A, if b e then (1 : ℕ) else 0) % 2 = 0)
    (hFull : (∑ e : E, if b e then (1 : ℕ) else 0) % 2 = 1) :
    TwinLE K inc P 1 := by
  let T₀ : ∀ e : E, HNTensorK K (fun _ : L => PUnit) (inc e) := fun _ _ => 1
  let T₁ : ∀ e : E, HNTensorK K (fun _ : L => PUnit) (inc e) :=
    fun e _ => if b e then (-1 : K) else 1
  have hProd : ∀ A : Finset E, (∏ e ∈ A, if b e then (-1 : K) else 1) =
      (-1 : K) ^ (∑ e ∈ A, if b e then (1 : ℕ) else 0) := by
    intro A
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl; intro e _
    cases b e <;> simp
  refine ⟨fun _ => PUnit, fun _ => inferInstance, fun _ => inferInstance, fun _ => le_rfl,
    T₀, T₁, ?_, ?_⟩
  · intro A hA; funext x
    rw [evalSubTNK_dim1, evalSubTNK_dim1]
    simp only [T₀, T₁, Finset.prod_const_one, hProd]
    have hEven : Even (∑ e ∈ A, if b e then (1 : ℕ) else 0) := Nat.even_iff.mpr (hPrem A hA)
    exact (hEven.neg_one_pow).symm
  · intro hEq
    have hx := congrFun hEq emptyLegAssign
    unfold evalFullTNK at hx
    rw [evalSubTNK_dim1, evalSubTNK_dim1] at hx
    simp only [T₀, T₁, Finset.prod_const_one, hProd] at hx
    have hOdd : Odd (∑ e : E, if b e then (1 : ℕ) else 0) := Nat.odd_iff.mpr hFull
    rw [hOdd.neg_one_pow] at hx
    have : (2 : K) = 0 := by
      calc (2 : K) = 1 - (-1) := by ring
        _ = 0 := sub_eq_zero.mpr hx
    exact h2 this

/-- **Power-of-2 Exponent Scalar Separation (`twinLE_one_of_pow2Vec`):**
An integer exponent vector `q : E → ℤ` summing to `0` on every `A ∈ P` with nonzero total sum
yields a dimension-1 rational twin over EVERY `[Field K] [CharZero K]` (in particular `ℚ, ℝ, ℂ`)! -/
theorem twinLE_one_of_pow2Vec {K : Type} [Field K] [CharZero K]
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {P : Finset (Finset E)}
    (q : E → ℤ)
    (hPrem : ∀ A ∈ P, (∑ e ∈ A, q e) = 0)
    (hFull : (∑ e : E, q e) ≠ 0) :
    TwinLE K inc P 1 := by
  let T₀ : ∀ e : E, HNTensorK ℚ (fun _ : L => PUnit) (inc e) := fun _ _ => 1
  let T₁ : ∀ e : E, HNTensorK ℚ (fun _ : L => PUnit) (inc e) := fun e _ => (2 : ℚ) ^ (q e)
  have hTwinQ : TwinLE ℚ inc P 1 := by
    refine ⟨fun _ => PUnit, fun _ => inferInstance, fun _ => inferInstance, fun _ => le_rfl,
      T₀, T₁, ?_, ?_⟩
    · intro A hA; funext x
      rw [evalSubTNK_dim1, evalSubTNK_dim1]
      simp only [T₀, T₁, Finset.prod_const_one]
      rw [← zpow_sum₀ (by norm_num : (2 : ℚ) ≠ 0), hPrem A hA, zpow_zero]
    · intro hEq
      have hx := congrFun hEq emptyLegAssign
      unfold evalFullTNK at hx
      rw [evalSubTNK_dim1, evalSubTNK_dim1] at hx
      simp only [T₀, T₁, Finset.prod_const_one] at hx
      rw [← zpow_sum₀ (by norm_num : (2 : ℚ) ≠ 0)] at hx
      have hInj : (∑ e : E, q e) = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hpos : (0 : ℤ) < -(∑ e : E, q e) := by omega
          have hgt1 : (1 : ℚ) < (2 : ℚ) ^ (-(∑ e : E, q e)) := by
            lift -(∑ e : E, q e) to ℕ using le_of_lt hpos with n hn
            have hnPos : 0 < n := by omega
            rw [zpow_natCast]
            exact one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) (Nat.ne_of_gt hnPos)
          have hEq1 : (2 : ℚ) ^ (-(∑ e : E, q e)) = 1 := by
            rw [zpow_neg, ← hx, inv_one]
          linarith
        · lift (∑ e : E, q e) to ℕ using le_of_lt hgt with n hn
          have hnPos : 0 < n := by omega
          have hgt1 : (1 : ℚ) < (2 : ℚ) ^ n :=
            one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) (Nat.ne_of_gt hnPos)
          rw [zpow_natCast] at hx
          linarith
      exact hFull hInj
  exact TwinLE.map_ringHom (Rat.castHom K) hTwinQ

end Dim1General

end GeneralEngine


/-! ==========================================================================
## Part 2 — Complete `C₃ ∨ C₄` Crossing-Menu Census (`32,768` menus) & 9-Scope Family
========================================================================== -/

section WedgeCensus

/-- Canonical 6-vertex, 7-edge encoding of `C₃ ∨ C₄`:
vertices `0=h, 1=x, 2=y, 3=u, 4=w, 5=v`;
edges `0=(0,1), 1=(1,2), 2=(2,0), 3=(0,3), 4=(3,4), 5=(4,5), 6=(5,0)`. -/
def w6Ep1 : Fin 7 → Fin 6
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 3 | 5 => 4 | 6 => 5

def w6Ep2 : Fin 7 → Fin 6
  | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 0

def w6Inc : Fin 6 → Finset (Fin 7)
  | 0 => {0, 2, 3, 6}
  | 1 => {0, 1}
  | 2 => {1, 2}
  | 3 => {3, 4}
  | 4 => {4, 5}
  | 5 => {5, 6}

lemma w6_isDegTwo : IsDegTwo w6Inc w6Ep1 w6Ep2 := by
  intro l; fin_cases l <;> exact ⟨by decide, fun e => by fin_cases e <;> decide⟩

/-- Site bijection `Fin 6 ≃ Fig8Site 3 4` (`0↦none, 1↦f8x, 2↦f8y, 3↦f8a, 4↦f8b, 5↦f8c`). -/
def w6ToFig8Site : Fin 6 ≃ Fig8Site 3 4 where
  toFun
    | 0 => none
    | 1 => f8x
    | 2 => f8y
    | 3 => f8a
    | 4 => f8b
    | 5 => f8c
  invFun
    | none => 0
    | some (Sum.inl ⟨1, _⟩) => 1
    | some (Sum.inl ⟨2, _⟩) => 2
    | some (Sum.inl ⟨0, h⟩) => absurd rfl h
    | some (Sum.inr ⟨1, _⟩) => 3
    | some (Sum.inr ⟨2, _⟩) => 4
    | some (Sum.inr ⟨3, _⟩) => 5
    | some (Sum.inr ⟨0, h⟩) => absurd rfl h
  left_inv e := by fin_cases e <;> rfl
  right_inv s := by
    cases s with
    | none => rfl
    | some x =>
      rcases x with ⟨i, hi⟩ | ⟨j, hj⟩
      · fin_cases i
        · exact absurd rfl hi
        · rfl
        · rfl
      · fin_cases j
        · exact absurd rfl hj
        · rfl
        · rfl
        · rfl

/-- Leg bijection `Fin 7 ≃ Fig8Leg 3 4` (`0↦hx, 1↦xy, 2↦yh, 3↦hu, 4↦uw, 5↦wv, 6↦vh`). -/
def w6ToFig8Leg : Fin 7 ≃ Fig8Leg 3 4 where
  toFun
    | 0 => Sum.inl 1 | 1 => Sum.inl 2 | 2 => Sum.inl 0
    | 3 => Sum.inr 1 | 4 => Sum.inr 2 | 5 => Sum.inr 3 | 6 => Sum.inr 0
  invFun
    | Sum.inl 0 => 2 | Sum.inl 1 => 0 | Sum.inl 2 => 1
    | Sum.inr 0 => 6 | Sum.inr 1 => 3 | Sum.inr 2 => 4 | Sum.inr 3 => 5
  left_inv l := by fin_cases l <;> rfl
  right_inv l := by
    rcases l with i | j
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl

lemma w6ToFig8_inc (e : Fin 6) :
    (w6Inc e).map w6ToFig8Leg.toEmbedding = figure8Inc 3 4 (w6ToFig8Site e) := by
  fin_cases e <;> decide

/-- Decode a 6-bit mask into `Finset (Fin 6)`. -/
def maskToFinset6 (m : Nat) : Finset (Fin 6) :=
  Finset.univ.filter (fun v : Fin 6 => m.testBit v.val)

/-- Decode a 7-bit mask into `Finset (Fin 7)`. -/
def maskToFinset7 (m : Nat) : Finset (Fin 7) :=
  Finset.univ.filter (fun l : Fin 7 => m.testBit l.val)

/-- Premise family on `w6Inc` for a 15-bit crossing menu `menu < 32768`. -/
def w15Prem6 (menu : Nat) : Finset (Finset (Fin 6)) :=
  (Finset.univ.filter (fun j : Fin 15 => menu.testBit j.val)).image
    (fun j => maskToFinset6 (w15ScopeMask j.val))

/-- Premise family on `figure8Inc 3 4` for a 15-bit crossing menu `menu < 32768`. -/
def wedge15Prem (menu : Nat) : Finset (Finset (Fig8Site 3 4)) :=
  (w15Prem6 menu).image (fun A => A.map w6ToFig8Site.toEmbedding)

lemma w15Prem6_mono {m₁ m₂ : Nat} (hSub : (m₁ &&& m₂) = m₁) :
    w15Prem6 m₁ ⊆ w15Prem6 m₂ := by
  intro A hA
  rcases Finset.mem_image.mp hA with ⟨j, hj, rfl⟩
  have h1 : m₁.testBit j.val = true := (Finset.mem_filter.mp hj).2
  have h2 : m₂.testBit j.val = true := by
    have hEq := congrArg (fun n => n.testBit j.val) hSub
    rw [Nat.testBit_and, h1, Bool.true_and] at hEq
    exact hEq
  exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h2⟩, rfl⟩

/-- `ℤ₂ × ℤ₂` symmetry (`x ↔ y` and `u ↔ v`) on `w6Inc`. -/
def w6SymSite (s : Nat) : Fin 6 ≃ Fin 6 :=
  match s with
  | 0 => Equiv.refl _
  | 1 =>
    { toFun := fun v => match v with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 4 | 5 => 5
      invFun := fun v => match v with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 4 | 5 => 5
      left_inv := fun v => by fin_cases v <;> rfl
      right_inv := fun v => by fin_cases v <;> rfl }
  | 2 =>
    { toFun := fun v => match v with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 5 | 4 => 4 | 5 => 3
      invFun := fun v => match v with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 5 | 4 => 4 | 5 => 3
      left_inv := fun v => by fin_cases v <;> rfl
      right_inv := fun v => by fin_cases v <;> rfl }
  | _ =>
    { toFun := fun v => match v with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 5 | 4 => 4 | 5 => 3
      invFun := fun v => match v with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 5 | 4 => 4 | 5 => 3
      left_inv := fun v => by fin_cases v <;> rfl
      right_inv := fun v => by fin_cases v <;> rfl }

def w6SymLeg (s : Nat) : Fin 7 ≃ Fin 7 :=
  match s with
  | 0 => Equiv.refl _
  | 1 =>
    { toFun := fun l => match l with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6
      invFun := fun l => match l with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6
      left_inv := fun l => by fin_cases l <;> rfl
      right_inv := fun l => by fin_cases l <;> rfl }
  | 2 =>
    { toFun := fun l => match l with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 6 | 4 => 5 | 5 => 4 | 6 => 3
      invFun := fun l => match l with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 6 | 4 => 5 | 5 => 4 | 6 => 3
      left_inv := fun l => by fin_cases l <;> rfl
      right_inv := fun l => by fin_cases l <;> rfl }
  | _ =>
    { toFun := fun l => match l with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 6 | 4 => 5 | 5 => 4 | 6 => 3
      invFun := fun l => match l with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 6 | 4 => 5 | 5 => 4 | 6 => 3
      left_inv := fun l => by fin_cases l <;> rfl
      right_inv := fun l => by fin_cases l <;> rfl }

lemma w6Sym_inc (s : Fin 4) (e : Fin 6) :
    (w6Inc e).map (w6SymLeg s.val).toEmbedding = w6Inc (w6SymSite s.val e) := by
  fin_cases s <;> fin_cases e <;> decide

/-- Bit-index involution on `Fin 15` induced by `w15ApplySym s`. -/
def w15SymBit (s : Nat) (j : Fin 15) : Fin 15 :=
  match s with
  | 0 => j
  | 1 =>
    if h1 : j.val < 5 then ⟨j.val + 5, by omega⟩
    else if h2 : j.val < 10 then ⟨j.val - 5, by omega⟩
    else j
  | 2 =>
    let q := j.val / 5
    let r := j.val % 5
    let r' := match r with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | _ => 4
    ⟨q * 5 + r', by dsimp only [r', r, q]; split <;> omega⟩
  | _ =>
    let j1 : Fin 15 :=
      if h1 : j.val < 5 then ⟨j.val + 5, by omega⟩
      else if h2 : j.val < 10 then ⟨j.val - 5, by omega⟩
      else j
    let q := j1.val / 5
    let r := j1.val % 5
    let r' := match r with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | _ => 4
    ⟨q * 5 + r', by dsimp only [r', r, q]; split <;> omega⟩

private lemma w15SymBit_invol : ∀ (s : Fin 4) (j : Fin 15),
    w15SymBit s.val (w15SymBit s.val j) = j := by decide

private lemma w15SymBit_scope : ∀ (s : Fin 4) (j : Fin 15),
    (maskToFinset6 (w15ScopeMask j.val)).map (w6SymSite s.val).toEmbedding =
      maskToFinset6 (w15ScopeMask (w15SymBit s.val j).val) := by decide

private lemma w15ApplySym_testBit (s : Fin 4) (m : Nat) (j : Fin 15) :
    (w15ApplySym s.val m).testBit j.val = m.testBit (w15SymBit s.val j).val := by
  have hXY : ∀ (x : Nat) (k : Fin 15),
      (w15SwapXY x).testBit k.val = x.testBit (w15SymBit 1 k).val := by
    intro x k
    have hM : ∀ c : Fin 15,
        (0x7C00 : Nat).testBit c.val = decide (10 ≤ c.val) ∧
        (0x001F : Nat).testBit (c.val - 5) = decide (c.val - 5 < 5) ∧
        (0x03E0 : Nat).testBit (5 + c.val) = decide (c.val < 5) := by decide
    unfold w15SwapXY
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      (hM k).1, (hM k).2.1, (hM k).2.2]
    fin_cases k <;> simp [w15SymBit]
  have hUV : ∀ (x : Nat) (k : Fin 15),
      (w15SwapUV x).testBit k.val = x.testBit (w15SymBit 2 k).val := by
    intro x k
    have hM : ∀ c : Fin 15,
        (0x4210 : Nat).testBit c.val = decide (c.val % 5 = 4) ∧
        (0x14A5 : Nat).testBit (c.val - 1) = decide (c.val = 0 ∨ (c.val - 1) % 5 = 0 ∨ (c.val - 1) % 5 = 2) ∧
        (0x294A : Nat).testBit (1 + c.val) = decide (c.val % 5 = 0 ∨ c.val % 5 = 2) := by decide
    unfold w15SwapUV
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      (hM k).1, (hM k).2.1, (hM k).2.2]
    fin_cases k <;> simp [w15SymBit]
  fin_cases s
  · rfl
  · exact hXY m j
  · exact hUV m j
  · change (w15SwapXY (w15SwapUV m)).testBit j.val = _
    rw [hXY, hUV]
    have hComp : w15SymBit 2 (w15SymBit 1 j) = w15SymBit 3 j := by
      revert j; decide
    rw [hComp]

lemma w15Prem6_applySym (s : Fin 4) (m : Nat) :
    (w15Prem6 m).image (fun A => A.map (w6SymSite s.val).toEmbedding) =
      w15Prem6 (w15ApplySym s.val m) := by
  ext B
  simp only [w15Prem6, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    refine ⟨w15SymBit s.val j, ?_, (w15SymBit_scope s j).symm⟩
    rw [w15ApplySym_testBit, w15SymBit_invol]
    exact hj
  · rintro ⟨j, hj, rfl⟩
    refine ⟨maskToFinset6 (w15ScopeMask (w15SymBit s.val j).val),
      ⟨w15SymBit s.val j, (w15ApplySym_testBit s m j) ▸ hj, rfl⟩, ?_⟩
    rw [w15SymBit_scope, w15SymBit_invol]

private lemma w15ApplySym_invol (s : Fin 4) (m : Nat) (hm : m < 32768) :
    w15ApplySym s.val (w15ApplySym s.val m) = m := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 15
  · let j : Fin 15 := ⟨k, hk⟩
    change (w15ApplySym s.val (w15ApplySym s.val m)).testBit j.val = m.testBit j.val
    rw [w15ApplySym_testBit, w15ApplySym_testBit, w15SymBit_invol]
  · have hm0 : m.testBit k = false := testBit_eq_false_of_lt_two_pow (n := 15) hm (by omega)
    have hSwapXY0 : ∀ x, x < 32768 → (w15SwapXY x).testBit k = false := by
      intro x _
      unfold w15SwapXY
      simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
      have h1 : (0x7C00 : Nat).testBit k = false :=
        testBit_eq_false_of_lt_two_pow (x := 0x7C00) (n := 15) (by decide) (by omega)
      have h2 : (0x001F : Nat).testBit (k - 5) = false :=
        testBit_eq_false_of_lt_two_pow (x := 0x001F) (n := 10) (by decide) (by omega)
      have h3 : (0x03E0 : Nat).testBit (5 + k) = false :=
        testBit_eq_false_of_lt_two_pow (x := 0x03E0) (n := 15) (by decide) (by omega)
      simp [h1, h2, h3]
    have hSwapUV0 : ∀ x, x < 32768 → (w15SwapUV x).testBit k = false := by
      intro x _
      unfold w15SwapUV
      simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
      have h1 : (0x4210 : Nat).testBit k = false :=
        testBit_eq_false_of_lt_two_pow (x := 0x4210) (n := 15) (by decide) (by omega)
      have h2 : (0x14A5 : Nat).testBit (k - 1) = false :=
        testBit_eq_false_of_lt_two_pow (x := 0x14A5) (n := 14) (by decide) (by omega)
      have h3 : (0x294A : Nat).testBit (1 + k) = false :=
        testBit_eq_false_of_lt_two_pow (x := 0x294A) (n := 15) (by decide) (by omega)
      simp [h1, h2, h3]
    have hXY_lt : ∀ x, w15SwapXY x < 32768 := by
      intro x; unfold w15SwapXY
      have h1 : (x &&& 0x7C00) < 32768 := lt_of_le_of_lt Nat.and_le_right (by decide)
      have h2 : ((x &&& 0x001F) <<< 5) < 32768 := by
        rw [Nat.shiftLeft_eq]
        have : (x &&& 0x001F) ≤ 0x001F := Nat.and_le_right
        omega
      have h3 : ((x &&& 0x03E0) >>> 5) < 32768 := by
        rw [Nat.shiftRight_eq_div_pow]
        have : (x &&& 0x03E0) ≤ 0x03E0 := Nat.and_le_right
        omega
      exact Nat.or_lt_two_pow (n := 15) (Nat.or_lt_two_pow (n := 15) h1 h2) h3
    have hUV_lt : ∀ x, w15SwapUV x < 32768 := by
      intro x; unfold w15SwapUV
      have h1 : (x &&& 0x4210) < 32768 := lt_of_le_of_lt Nat.and_le_right (by decide)
      have h2 : ((x &&& 0x14A5) <<< 1) < 32768 := by
        rw [Nat.shiftLeft_eq]
        have : (x &&& 0x14A5) ≤ 0x14A5 := Nat.and_le_right
        omega
      have h3 : ((x &&& 0x294A) >>> 1) < 32768 := by
        rw [Nat.shiftRight_eq_div_pow]
        have : (x &&& 0x294A) ≤ 0x294A := Nat.and_le_right
        omega
      exact Nat.or_lt_two_pow (n := 15) (Nat.or_lt_two_pow (n := 15) h1 h2) h3
    fin_cases s
    · rfl
    · rw [hm0]; exact hSwapXY0 _ (hXY_lt m)
    · rw [hm0]; exact hSwapUV0 _ (hUV_lt m)
    · rw [hm0]; exact hSwapXY0 _ (hUV_lt (w15SwapXY (w15SwapUV m)))

/-! ### Part 2A — Computable Checkers & Soundness for All 83 Positive & 23 Scalar Orbits -/

/-- Test whether 6-bit vertex mask `mv` belongs to the 15-bit menu `menu`. -/
def w15HasMask (menu mv : Nat) : Bool :=
  (List.finRange 15).any (fun j => menu.testBit j.val && (w15ScopeMask j.val == mv))

/-- Check a direct-flip path from state `cur` to `target` using scopes in `menu`. -/
def w15CheckFlipPath (menu : Nat) : Nat → Nat → List Nat → Bool
  | cur, target, [] => cur == target
  | cur, target, mv :: rest =>
    w15HasMask menu mv &&
    (((cur &&& mv) == 0) || ((cur &&& mv) == mv)) &&
    w15CheckFlipPath menu (cur ^^^ mv) target rest

/-- Check a local-block flip path wholly inside `blockMask` from `cur` to `target`. -/
def w15CheckLocalPath (menu blockMask : Nat) : Nat → Nat → List Nat → Bool
  | cur, target, [] => cur == target
  | cur, target, mv :: rest =>
    w15HasMask menu mv &&
    ((mv &&& blockMask) == mv) &&
    (((cur &&& mv) == 0) || ((cur &&& mv) == mv)) &&
    w15CheckLocalPath menu blockMask (cur ^^^ mv) target rest

/-- Computable endpoint tables for `w6Inc` (`nV = 6`, edges `0..6`). -/
def w6Ep1N (e : Nat) : Nat :=
  match e with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 3 | 5 => 4 | _ => 5

def w6Ep2N (e : Nat) : Nat :=
  match e with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3 | 4 => 4 | 5 => 5 | _ => 0

def w6DupSlotB (blockMask sideMask : Nat) (copy1 : Bool) (v e : Nat) : Bool :=
  if blockMask.testBit v then
    let bdry := blockMask.testBit (w6Ep1N e) != blockMask.testBit (w6Ep2N e)
    let inBSide := sideMask.testBit e && bdry
    if copy1 then !inBSide else inBSide
  else false

/-- Check that 12-bit mask `u` (`u0 = u &&& 63`, `u1 = u >>> 6`) is a valid duplicated occurrence
of `s = u0 ||| u1` in `(blockMask, sideMask)` on `w6Inc`. -/
def w6CheckDupOcc (menu blockMask sideMask u : Nat) : Bool :=
  let u0 := u &&& 63
  let u1 := u >>> 6
  let s := u0 ||| u1
  ((u1 &&& blockMask) == u1) &&
  ((u0 &&& u1) == 0) &&
  w15HasMask menu s &&
  (List.finRange 7).all (fun e =>
    let a := w6Ep1N e.val
    let b := w6Ep2N e.val
    if s.testBit a && s.testBit b then
      w6DupSlotB blockMask sideMask (u1.testBit a) a e.val ==
        w6DupSlotB blockMask sideMask (u1.testBit b) b e.val
    else true)

/-- Check a duplicated-block lifted flip path on `w6Inc` from `cur12` to `target12`. -/
def w6CheckDupPath (menu blockMask sideMask : Nat) : Nat → Nat → List Nat → Bool
  | cur, target, [] => cur == target
  | cur, target, u :: rest =>
    w6CheckDupOcc menu blockMask sideMask u &&
    (((cur &&& u) == 0) || ((cur &&& u) == u)) &&
    w6CheckDupPath menu blockMask sideMask (cur ^^^ u) target rest

/-- Check an observed-block inner-inverse certificate on `w6Inc`. -/
def w15CheckInvCert (c : Nat × Nat × Nat × List Nat) : Bool :=
  let (menu, blk, side, path) := c
  w15HasMask menu blk &&
  w6CheckDupPath menu blk side 0 (63 ||| (blk <<< 6)) path

/-- Check a hybrid-block inner-inverse chain from state `cur` to `63`. -/
def w15CheckChainSteps (menu : Nat) : Nat → List W15ChainStep → Bool
  | cur, [] => cur == 63
  | cur, .flip mv :: rest =>
    w15HasMask menu mv &&
    (((cur &&& mv) == 0) || ((cur &&& mv) == mv)) &&
    w15CheckChainSteps menu (cur ^^^ mv) rest
  | cur, .hybrid nxt blk side lpath epath :: rest =>
    decide (cur < 64) && decide (nxt < 64) &&
    w15CheckLocalPath menu blk (cur &&& blk) (nxt &&& blk) lpath &&
    w6CheckDupPath menu blk side (cur ||| ((cur &&& blk) <<< 6)) (nxt ||| ((nxt &&& blk) <<< 6)) epath &&
    w15CheckChainSteps menu nxt rest

private lemma w15FlipCerts_valid :
    w15FlipCerts.all (fun c => w15CheckFlipPath c.1 0 63 c.2) = true := by decide

private lemma w15InvCerts_valid :
    w15InvCerts.all w15CheckInvCert = true := by decide

private lemma w15ChainCerts_valid :
    w15ChainCerts.all (fun c => w15CheckChainSteps c.1 0 c.2) = true := by decide

private lemma w15HasMask_sound {menu mv : Nat} (h : w15HasMask menu mv = true) :
    maskToFinset6 mv ∈ w15Prem6 menu := by
  unfold w15HasMask at h
  rw [List.any_eq_true] at h
  rcases h with ⟨j, _, hj⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hj
  rw [← hj.2]
  exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.1⟩, rfl⟩

private lemma maskToFinset6_xor (a b : Nat) :
    maskToFinset6 (a ^^^ b) = symmDiff (maskToFinset6 a) (maskToFinset6 b) := by
  ext v
  simp only [maskToFinset6, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_symmDiff, Nat.testBit_xor]
  cases a.testBit v.val <;> cases b.testBit v.val <;> decide

private lemma maskToFinset6_and_eq_zero {a b : Nat} (h : (a &&& b) = 0) :
    Disjoint (maskToFinset6 a) (maskToFinset6 b) := by
  rw [Finset.disjoint_left]
  intro v ha hb
  have h1 : a.testBit v.val = true := (Finset.mem_filter.mp ha).2
  have h2 : b.testBit v.val = true := (Finset.mem_filter.mp hb).2
  have h0 := congrArg (fun n => n.testBit v.val) h
  rw [Nat.testBit_and, h1, h2, Nat.zero_testBit] at h0
  cases h0

private lemma maskToFinset6_and_eq_right {a b : Nat} (h : (a &&& b) = b) :
    maskToFinset6 b ⊆ maskToFinset6 a := by
  intro v hv
  have h2 : b.testBit v.val = true := (Finset.mem_filter.mp hv).2
  have hEq := congrArg (fun n => n.testBit v.val) h
  rw [Nat.testBit_and, h2, Bool.and_true] at hEq
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hEq⟩

private lemma maskToFinset6_and (a b : Nat) :
    maskToFinset6 (a &&& b) = maskToFinset6 a ∩ maskToFinset6 b := by
  ext v
  simp only [maskToFinset6, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_inter, Nat.testBit_and, Bool.and_eq_true]

private lemma maskToFinset6_or (a b : Nat) :
    maskToFinset6 (a ||| b) = maskToFinset6 a ∪ maskToFinset6 b := by
  ext v
  simp only [maskToFinset6, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Nat.testBit_or, Bool.or_eq_true]

private lemma maskToFinset6_0 : maskToFinset6 0 = ∅ := by decide
private lemma maskToFinset6_63 : maskToFinset6 63 = Finset.univ := by decide

private lemma evalSubTNK_mixT_inter_block {K : Type} [Field K] {E L : Type}
    [Fintype E] [DecidableEq E] [DecidableEq L] {inc : E → Finset L}
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (T₀ T₁ : ∀ e : E, HNTensorK K Dom (inc e)) (B G : Finset E) (O : Finset L) :
    evalSubTNK inc (mixT T₀ T₁ B) G O = evalSubTNK inc (mixT T₀ T₁ (B ∩ G)) G O := by
  funext x; unfold evalSubTNK
  apply Finset.sum_congr rfl; intro w _
  apply Finset.prod_congr rfl; intro e _
  have hIff : e.val ∈ B ↔ e.val ∈ B ∩ G := by simp [e.2]
  simp only [mixT, hIff]

private lemma w15CheckFlipPath_sound {K : Type} [Field K] {Dom : Fin 7 → Type}
    [∀ l, Fintype (Dom l)] {T₀ T₁ : ∀ e : Fin 6, HNTensorK K Dom (w6Inc e)}
    {menu : Nat}
    (hPrem : ∀ S ∈ w15Prem6 menu, evalSubTNK w6Inc T₀ S (boundaryLegs w6Inc S) =
      evalSubTNK w6Inc T₁ S (boundaryLegs w6Inc S))
    {cur target : Nat} {path : List Nat}
    (hOk : w15CheckFlipPath menu cur target path = true) :
    evalColor T₀ T₁ (maskToFinset6 cur) = evalColor T₀ T₁ (maskToFinset6 target) := by
  induction path generalizing cur with
  | nil =>
    simp only [w15CheckFlipPath, beq_iff_eq] at hOk
    subst hOk; rfl
  | cons mv rest ih =>
    simp only [w15CheckFlipPath, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hOk
    have hMem := w15HasMask_sound hOk.1.1
    have hMono : Disjoint (maskToFinset6 cur) (maskToFinset6 mv) ∨
        maskToFinset6 mv ⊆ maskToFinset6 cur := by
      rcases hOk.1.2 with h0 | hm
      · exact Or.inl (maskToFinset6_and_eq_zero h0)
      · exact Or.inr (maskToFinset6_and_eq_right hm)
    have hStep := evalColor_flip w6_isDegTwo hMono (hPrem _ hMem)
    rw [← maskToFinset6_xor] at hStep
    exact hStep.trans (ih hOk.2)

private lemma w15CheckLocalPath_sound {K : Type} [Field K] {Dom : Fin 7 → Type}
    [∀ l, Fintype (Dom l)] {T₀ T₁ : ∀ e : Fin 6, HNTensorK K Dom (w6Inc e)}
    {menu blk : Nat}
    (hPrem : ∀ S ∈ w15Prem6 menu, evalSubTNK w6Inc T₀ S (boundaryLegs w6Inc S) =
      evalSubTNK w6Inc T₁ S (boundaryLegs w6Inc S))
    {cur target : Nat} {path : List Nat}
    (hOk : w15CheckLocalPath menu blk cur target path = true) :
    evalSubTNK w6Inc (mixT T₀ T₁ (maskToFinset6 cur)) (maskToFinset6 blk)
      (boundaryLegs w6Inc (maskToFinset6 blk)) =
    evalSubTNK w6Inc (mixT T₀ T₁ (maskToFinset6 target)) (maskToFinset6 blk)
      (boundaryLegs w6Inc (maskToFinset6 blk)) := by
  induction path generalizing cur with
  | nil =>
    simp only [w15CheckLocalPath, beq_iff_eq] at hOk
    subst hOk; rfl
  | cons mv rest ih =>
    simp only [w15CheckLocalPath, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hOk
    have hMem := w15HasMask_sound hOk.1.1.1
    have hSubBlk : maskToFinset6 mv ⊆ maskToFinset6 blk := by
      have hComm : (blk &&& mv) = mv := by rw [Nat.and_comm]; exact hOk.1.1.2
      exact maskToFinset6_and_eq_right hComm
    have hMono : Disjoint (maskToFinset6 cur) (maskToFinset6 mv) ∨
        maskToFinset6 mv ⊆ maskToFinset6 cur := by
      rcases hOk.1.2 with h0 | hm
      · exact Or.inl (maskToFinset6_and_eq_zero h0)
      · exact Or.inr (maskToFinset6_and_eq_right hm)
    have hStep := evalSubColor_flip_of_subset w6_isDegTwo hSubBlk hMono (hPrem _ hMem)
    rw [← maskToFinset6_xor] at hStep
    exact hStep.trans (ih hOk.2)

private lemma w6DupSlotB_eq (blk side : Nat) (copy1 : Bool) (v : Fin 6) (e : Fin 7) :
    w6DupSlotB blk side copy1 v.val e.val =
      dupSlot w6Inc (maskToFinset6 blk) (maskToFinset7 side) copy1 v e := by
  have hEp1 : w6Ep1N e.val = (w6Ep1 e).val := by fin_cases e <;> rfl
  have hEp2 : w6Ep2N e.val = (w6Ep2 e).val := by fin_cases e <;> rfl
  have hMemV : v ∈ maskToFinset6 blk ↔ blk.testBit v.val = true := by simp [maskToFinset6]
  have hMemBdry : e ∈ boundaryLegs w6Inc (maskToFinset6 blk) ↔
      (blk.testBit (w6Ep1N e.val) != blk.testBit (w6Ep2N e.val)) = true := by
    rw [mem_boundaryLegs_iff w6_isDegTwo, hEp1, hEp2]
    simp only [maskToFinset6, Finset.mem_filter, Finset.mem_univ, true_and]
    cases blk.testBit (w6Ep1 e).val <;> cases blk.testBit (w6Ep2 e).val <;> decide
  have hMemSide : e ∈ maskToFinset7 side ∩ boundaryLegs w6Inc (maskToFinset6 blk) ↔
      (side.testBit e.val && (blk.testBit (w6Ep1N e.val) != blk.testBit (w6Ep2N e.val))) = true := by
    rw [Finset.mem_inter, hMemBdry, Bool.and_eq_true]
    simp [maskToFinset7]
  unfold w6DupSlotB dupSlot
  by_cases hv : blk.testBit v.val = true
  · have hv' : v ∈ maskToFinset6 blk := hMemV.mpr hv
    simp only [hv, hv', ↓reduceIte]
    cases copy1 <;>
      (by_cases hs : (side.testBit e.val && (blk.testBit (w6Ep1N e.val) != blk.testBit (w6Ep2N e.val))) = true
       · have hs' := hMemSide.mpr hs; simp [hs, hs']
       · have hs' : e ∉ maskToFinset7 side ∩ boundaryLegs w6Inc (maskToFinset6 blk) := fun h => hs (hMemSide.mp h)
         simp [hs, hs'])
  · have hv' : v ∉ maskToFinset6 blk := fun h => hv (hMemV.mp h)
    simp only [hv, hv', Bool.false_eq_true, ↓reduceIte]

private lemma w6CheckDupOcc_sound {menu blk side u : Nat}
    (h : w6CheckDupOcc menu blk side u = true) :
    maskToFinset6 ((u &&& 63) ||| (u >>> 6)) ∈ w15Prem6 menu ∧
    ValidDupOcc w6Inc w6Ep1 w6Ep2 (maskToFinset6 blk) (maskToFinset7 side)
      (maskToFinset6 ((u &&& 63) ||| (u >>> 6)))
      (maskToFinset6 (u &&& 63)) (maskToFinset6 (u >>> 6)) := by
  unfold w6CheckDupOcc at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨hU1Blk, hDisj⟩, hHas⟩, hEdges⟩
  refine ⟨w15HasMask_sound hHas, ?_, ?_, ?_, ?_⟩
  · have hComm : (blk &&& (u >>> 6)) = (u >>> 6) := by rw [Nat.and_comm]; exact hU1Blk
    exact maskToFinset6_and_eq_right hComm
  · exact maskToFinset6_and_eq_zero hDisj
  · exact (maskToFinset6_or _ _).symm
  · intro e h1 h2
    have he := hEdges e (List.mem_finRange e)
    have hEp1 : w6Ep1N e.val = (w6Ep1 e).val := by fin_cases e <;> rfl
    have hEp2 : w6Ep2N e.val = (w6Ep2 e).val := by fin_cases e <;> rfl
    have h1b : (((u &&& 63) ||| (u >>> 6)).testBit (w6Ep1N e.val)) = true := by
      rw [hEp1]; exact (Finset.mem_filter.mp h1).2
    have h2b : (((u &&& 63) ||| (u >>> 6)).testBit (w6Ep2N e.val)) = true := by
      rw [hEp2]; exact (Finset.mem_filter.mp h2).2
    simp only [h1b, h2b, and_self, ↓reduceIte, beq_iff_eq] at he
    have hd1 : decide (w6Ep1 e ∈ maskToFinset6 (u >>> 6)) = (u >>> 6).testBit (w6Ep1N e.val) := by
      rw [hEp1]; simp [maskToFinset6]
    have hd2 : decide (w6Ep2 e ∈ maskToFinset6 (u >>> 6)) = (u >>> 6).testBit (w6Ep2N e.val) := by
      rw [hEp2]; simp [maskToFinset6]
    rw [hd1, hd2, ← w6DupSlotB_eq, ← w6DupSlotB_eq, ← hEp1, ← hEp2]
    exact he

private lemma w6_split12_xor (cur u : Nat) :
    ((cur ^^^ u) &&& 63 = (cur &&& 63) ^^^ (u &&& 63)) ∧
    ((cur ^^^ u) >>> 6 = (cur >>> 6) ^^^ (u >>> 6)) := by
  constructor
  · apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases cur.testBit k <;> cases u.testBit k <;> cases (63 : Nat).testBit k <;> decide
  · apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_shiftRight, Nat.testBit_xor]

private lemma w6_split12_and0 {cur u : Nat} (h : (cur &&& u) = 0) :
    ((cur &&& 63) &&& (u &&& 63)) = 0 ∧ ((cur >>> 6) &&& (u >>> 6)) = 0 := by
  constructor
  · apply Nat.eq_of_testBit_eq; intro k
    have hk := congrArg (fun n => n.testBit k) h
    simp only [Nat.testBit_and, Nat.zero_testBit] at hk ⊢
    cases h1 : cur.testBit k <;> cases h2 : u.testBit k <;> simp [h1, h2] at hk ⊢
  · apply Nat.eq_of_testBit_eq; intro k
    have hk := congrArg (fun n => n.testBit (6 + k)) h
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit] at hk ⊢
    exact hk

private lemma w6_split12_andR {cur u : Nat} (h : (cur &&& u) = u) :
    ((cur &&& 63) &&& (u &&& 63)) = (u &&& 63) ∧ ((cur >>> 6) &&& (u >>> 6)) = (u >>> 6) := by
  constructor
  · apply Nat.eq_of_testBit_eq; intro k
    have hk := congrArg (fun n => n.testBit k) h
    simp only [Nat.testBit_and] at hk ⊢
    cases h1 : cur.testBit k <;> cases h2 : u.testBit k <;> cases (63 : Nat).testBit k <;>
      simp [h1, h2] at hk ⊢
  · apply Nat.eq_of_testBit_eq; intro k
    have hk := congrArg (fun n => n.testBit (6 + k)) h
    simp only [Nat.testBit_and, Nat.testBit_shiftRight] at hk ⊢
    exact hk

private lemma w6CheckDupPath_sound {menu blk side cur target : Nat} {path : List Nat}
    (hOk : w6CheckDupPath menu blk side cur target path = true) :
    Relation.ReflTransGen
      (fun p q : Finset (Fin 6) × Finset (Fin 6) =>
        ∃ S ∈ w15Prem6 menu, ∃ U₀ U₁ : Finset (Fin 6),
          ValidDupOcc w6Inc w6Ep1 w6Ep2 (maskToFinset6 blk) (maskToFinset7 side) S U₀ U₁ ∧
          ((Disjoint p.1 U₀ ∧ Disjoint p.2 U₁) ∨ (U₀ ⊆ p.1 ∧ U₁ ⊆ p.2)) ∧
          q = (symmDiff p.1 U₀, symmDiff p.2 U₁))
      (maskToFinset6 (cur &&& 63), maskToFinset6 (cur >>> 6))
      (maskToFinset6 (target &&& 63), maskToFinset6 (target >>> 6)) := by
  induction path generalizing cur with
  | nil =>
    simp only [w6CheckDupPath, beq_iff_eq] at hOk
    subst hOk; exact .refl
  | cons u rest ih =>
    simp only [w6CheckDupPath, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hOk
    rcases w6CheckDupOcc_sound hOk.1.1 with ⟨hMem, hOcc⟩
    have hMono :
        (Disjoint (maskToFinset6 (cur &&& 63)) (maskToFinset6 (u &&& 63)) ∧
         Disjoint (maskToFinset6 (cur >>> 6)) (maskToFinset6 (u >>> 6))) ∨
        (maskToFinset6 (u &&& 63) ⊆ maskToFinset6 (cur &&& 63) ∧
         maskToFinset6 (u >>> 6) ⊆ maskToFinset6 (cur >>> 6)) := by
      rcases hOk.1.2 with h0 | hm
      · rcases w6_split12_and0 h0 with ⟨h0a, h0b⟩
        exact Or.inl ⟨maskToFinset6_and_eq_zero h0a, maskToFinset6_and_eq_zero h0b⟩
      · rcases w6_split12_andR hm with ⟨hma, hmb⟩
        exact Or.inr ⟨maskToFinset6_and_eq_right hma, maskToFinset6_and_eq_right hmb⟩
    have hNext :
        (maskToFinset6 ((cur ^^^ u) &&& 63), maskToFinset6 ((cur ^^^ u) >>> 6)) =
        (symmDiff (maskToFinset6 (cur &&& 63)) (maskToFinset6 (u &&& 63)),
         symmDiff (maskToFinset6 (cur >>> 6)) (maskToFinset6 (u >>> 6))) := by
      rcases w6_split12_xor cur u with ⟨hxa, hxb⟩
      rw [hxa, hxb, maskToFinset6_xor, maskToFinset6_xor]
    exact Relation.ReflTransGen.head ⟨_, hMem, _, _, hOcc, hMono, hNext⟩ (ih hOk.2)

private lemma maskToFinset6_lift_lo (x blk : Nat) :
    maskToFinset6 ((x ||| ((x &&& blk) <<< 6)) &&& 63) = maskToFinset6 x := by
  ext v
  have hv : v.val < 6 := v.2
  simp only [maskToFinset6, Finset.mem_filter, Finset.mem_univ, true_and,
    Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
  have h63 : (63 : Nat).testBit v.val = true := by fin_cases v <;> decide
  have hge : ¬ (6 ≤ v.val) := by omega
  simp [h63, hge]

private lemma maskToFinset6_lift_hi {x : Nat} (hx : x < 64) (blk : Nat) :
    maskToFinset6 ((x ||| ((x &&& blk) <<< 6)) >>> 6) =
      maskToFinset6 x ∩ maskToFinset6 blk := by
  rw [← maskToFinset6_and]
  ext v
  simp only [maskToFinset6, Finset.mem_filter, Finset.mem_univ, true_and,
    Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
  have hX0 : x.testBit (6 + v.val) = false :=
    testBit_eq_false_of_lt_two_pow (n := 6) hx (by omega)
  have hle : 6 ≤ 6 + v.val := by omega
  have hsub : 6 + v.val - 6 = v.val := by omega
  simp [hX0, hle, hsub]

private lemma w15CheckInvCert_sound {K : Type} [Field K] {c : Nat × Nat × Nat × List Nat}
    (hOk : w15CheckInvCert c = true) :
    HyperTNEntailsK K w6Inc (exactPremSet w6Inc (w15Prem6 c.1)) := by
  rcases c with ⟨menu, blk, side, path⟩
  simp only [w15CheckInvCert, Bool.and_eq_true] at hOk
  rw [hyperTNEntailsK_exactPremSet_iff]
  intro Dom _ _ T₀ T₁ hPrem
  funext x
  have hx : x = emptyLegAssign := by funext ⟨l, hl⟩; exact False.elim (Finset.notMem_empty l hl)
  subst hx
  have hE0 : evalFullTNK w6Inc T₀ ∅ emptyLegAssign = evalColor T₀ T₁ ∅ := by
    unfold evalColor mixT; simp
  have hE1 : evalFullTNK w6Inc T₁ ∅ emptyLegAssign = evalColor T₀ T₁ Finset.univ := by
    unfold evalColor mixT; simp
  rw [hE0, hE1, ← maskToFinset6_0, ← maskToFinset6_63]
  have hBlkPrem := hPrem (maskToFinset6 blk) (w15HasMask_sound hOk.1)
  have hBlkEq : evalSubTNK w6Inc (mixT T₀ T₁ (maskToFinset6 0)) (maskToFinset6 blk)
      (boundaryLegs w6Inc (maskToFinset6 blk)) =
      evalSubTNK w6Inc (mixT T₀ T₁ (maskToFinset6 63)) (maskToFinset6 blk)
      (boundaryLegs w6Inc (maskToFinset6 blk)) := by
    rw [maskToFinset6_0, maskToFinset6_63]
    have h0 : mixT T₀ T₁ (∅ : Finset (Fin 6)) = T₀ := by funext e; simp [mixT]
    have h1 : mixT T₀ T₁ (Finset.univ : Finset (Fin 6)) = T₁ := by funext e; simp [mixT]
    rw [h0, h1]; exact hBlkPrem
  have hPath := w6CheckDupPath_sound hOk.2
  have h0lo : maskToFinset6 (0 &&& 63) = maskToFinset6 0 := rfl
  have h0hi : maskToFinset6 (0 >>> 6) = maskToFinset6 0 ∩ maskToFinset6 blk := by
    change maskToFinset6 0 = _; rw [maskToFinset6_0, Finset.empty_inter]
  have h63lo : maskToFinset6 ((63 ||| (blk <<< 6)) &&& 63) = maskToFinset6 63 := by
    ext v; have hv : v.val < 6 := v.2
    simp only [maskToFinset6, Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
    have h63 : (63 : Nat).testBit v.val = true := by fin_cases v <;> decide
    have hge : ¬ (6 ≤ v.val) := by omega
    simp [h63, hge]
  have h63hi : maskToFinset6 ((63 ||| (blk <<< 6)) >>> 6) = maskToFinset6 63 ∩ maskToFinset6 blk := by
    rw [maskToFinset6_63, Finset.univ_inter]
    ext v
    simp only [maskToFinset6, Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
    have h630 : (63 : Nat).testBit (6 + v.val) = false :=
      testBit_eq_false_of_lt_two_pow (x := 63) (n := 6) (by decide) (by omega)
    have hle : 6 ≤ 6 + v.val := by omega
    have hsub : 6 + v.val - 6 = v.val := by omega
    simp [h630, hle, hsub]
  rw [h0lo, h0hi, h63lo, h63hi] at hPath
  exact evalColor_eq_of_dupPath w6_isDegTwo hPrem hBlkEq hPath

private lemma w15CheckChainSteps_sound {K : Type} [Field K] {Dom : Fin 7 → Type}
    [∀ l, Fintype (Dom l)] {T₀ T₁ : ∀ e : Fin 6, HNTensorK K Dom (w6Inc e)}
    {menu : Nat}
    (hPrem : ∀ S ∈ w15Prem6 menu, evalSubTNK w6Inc T₀ S (boundaryLegs w6Inc S) =
      evalSubTNK w6Inc T₁ S (boundaryLegs w6Inc S))
    {cur : Nat} {steps : List W15ChainStep}
    (hOk : w15CheckChainSteps menu cur steps = true) :
    evalColor T₀ T₁ (maskToFinset6 cur) = evalColor T₀ T₁ (maskToFinset6 63) := by
  induction steps generalizing cur with
  | nil =>
    simp only [w15CheckChainSteps, beq_iff_eq] at hOk
    subst hOk; rfl
  | cons st rest ih =>
    cases st with
    | flip mv =>
      simp only [w15CheckChainSteps, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hOk
      have hMem := w15HasMask_sound hOk.1.1
      have hMono : Disjoint (maskToFinset6 cur) (maskToFinset6 mv) ∨
          maskToFinset6 mv ⊆ maskToFinset6 cur := by
        rcases hOk.1.2 with h0 | hm
        · exact Or.inl (maskToFinset6_and_eq_zero h0)
        · exact Or.inr (maskToFinset6_and_eq_right hm)
      have hStep := evalColor_flip w6_isDegTwo hMono (hPrem _ hMem)
      rw [← maskToFinset6_xor] at hStep
      exact hStep.trans (ih hOk.2)
    | hybrid nxt blk side lpath epath =>
      simp only [w15CheckChainSteps, Bool.and_eq_true, decide_eq_true_eq] at hOk
      rcases hOk with ⟨⟨⟨⟨hCurLt, hNxtLt⟩, hLoc⟩, hDup⟩, hRest⟩
      have hBlkEq : evalSubTNK w6Inc (mixT T₀ T₁ (maskToFinset6 cur)) (maskToFinset6 blk)
          (boundaryLegs w6Inc (maskToFinset6 blk)) =
          evalSubTNK w6Inc (mixT T₀ T₁ (maskToFinset6 nxt)) (maskToFinset6 blk)
          (boundaryLegs w6Inc (maskToFinset6 blk)) := by
        rw [evalSubTNK_mixT_inter_block, evalSubTNK_mixT_inter_block (B := maskToFinset6 nxt),
            ← maskToFinset6_and, ← maskToFinset6_and]
        exact w15CheckLocalPath_sound hPrem hLoc
      have hPath := w6CheckDupPath_sound hDup
      rw [maskToFinset6_lift_lo, maskToFinset6_lift_hi hCurLt,
          maskToFinset6_lift_lo, maskToFinset6_lift_hi hNxtLt] at hPath
      exact (evalColor_eq_of_dupPath w6_isDegTwo hPrem hBlkEq hPath).trans (ih hRest)

private def btreeSize : BTree Nat → Nat
  | .l _ => 1
  | .n _ tl tr => btreeSize tl + btreeSize tr

private def btreeOk : BTree Nat → Bool
  | .l _ => true
  | .n nL tl tr => (nL == btreeSize tl) && btreeOk tl && btreeOk tr

private lemma btree_get_none_of_ge : ∀ (t : BTree Nat) (sz : Nat),
    btreeOk t = true → btreeSize t = sz → ∀ i, sz ≤ i → t.get i = none := by
  intro t
  induction t with
  | l a =>
    intro sz _ hsz i hi
    simp only [btreeSize] at hsz
    have hne : (i == 0) = false := beq_false_of_ne (by omega)
    simp [BTree.get, hne]
  | n nL tl tr _ ihr =>
    intro sz hok hsz i hi
    simp only [btreeOk, btreeSize, Bool.and_eq_true, beq_iff_eq] at hok hsz
    rcases hok with ⟨⟨hnL, _⟩, hokr⟩
    unfold BTree.get
    have hNotLt : ¬ (i < nL) := by omega
    simp only [hNotLt, ↓reduceIte]
    exact ihr (btreeSize tr) hokr rfl (i - nL) (by omega)

/-- Every one of the 83 positive orbit representatives in `w15PosMaskTree` entails over EVERY field `K`! -/
private lemma w15PosMaskTree_get_entails {K : Type} [Field K] {ri m : Nat}
    (hGet : w15PosMaskTree.get ri = some m) :
    HyperTNEntailsK K w6Inc (exactPremSet w6Inc (w15Prem6 m)) := by
  have hTreeMem :
      (List.finRange 83).all (fun i =>
        match w15PosMaskTree.get i.val with
        | some mm =>
          (w15FlipCerts.any (fun c => c.1 == mm)) ||
          (w15InvCerts.any (fun c => c.1 == mm)) ||
          (w15ChainCerts.any (fun c => c.1 == mm))
        | none => false) = true := by decide
  have hTreeLen : ∀ k : Nat, 83 ≤ k → w15PosMaskTree.get k = none :=
    btree_get_none_of_ge w15PosMaskTree 83 (by decide) (by decide)
  have hriLt : ri < 83 := by
    by_contra hge
    have hNone := hTreeLen ri (by omega)
    rw [hGet] at hNone; cases hNone
  have hHit := (List.all_eq_true.mp hTreeMem) ⟨ri, hriLt⟩ (List.mem_finRange _)
  simp only [hGet, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hHit
  rcases hHit with (⟨c, hcMem, rfl⟩ | ⟨c, hcMem, rfl⟩) | ⟨c, hcMem, rfl⟩
  · have hValid := (List.all_eq_true.mp w15FlipCerts_valid) c hcMem
    rw [hyperTNEntailsK_exactPremSet_iff]
    intro Dom _ _ T₀ T₁ hPrem
    funext x
    have hx : x = emptyLegAssign := by funext ⟨l, hl⟩; exact False.elim (Finset.notMem_empty l hl)
    subst hx
    have hE0 : evalFullTNK w6Inc T₀ ∅ emptyLegAssign = evalColor T₀ T₁ (maskToFinset6 0) := by
      rw [maskToFinset6_0]; unfold evalColor mixT; simp
    have hE1 : evalFullTNK w6Inc T₁ ∅ emptyLegAssign = evalColor T₀ T₁ (maskToFinset6 63) := by
      rw [maskToFinset6_63]; unfold evalColor mixT; simp
    rw [hE0, hE1]
    exact w15CheckFlipPath_sound hPrem hValid
  · exact w15CheckInvCert_sound ((List.all_eq_true.mp w15InvCerts_valid) c hcMem)
  · have hValid := (List.all_eq_true.mp w15ChainCerts_valid) c hcMem
    rw [hyperTNEntailsK_exactPremSet_iff]
    intro Dom _ _ T₀ T₁ hPrem
    funext x
    have hx : x = emptyLegAssign := by funext ⟨l, hl⟩; exact False.elim (Finset.notMem_empty l hl)
    subst hx
    have hE0 : evalFullTNK w6Inc T₀ ∅ emptyLegAssign = evalColor T₀ T₁ (maskToFinset6 0) := by
      rw [maskToFinset6_0]; unfold evalColor mixT; simp
    have hE1 : evalFullTNK w6Inc T₁ ∅ emptyLegAssign = evalColor T₀ T₁ (maskToFinset6 63) := by
      rw [maskToFinset6_63]; unfold evalColor mixT; simp
    rw [hE0, hE1]
    exact w15CheckChainSteps_sound hPrem hValid

/-- Check a scalar certificate `(menu, isSign, vec6)` on `w15Prem6 menu`. -/
def w6VecAt (vec : List Int) (v : Fin 6) : Int :=
  vec.getD v.val 0

def w15CheckScalarCert (c : Nat × Bool × List Int) : Bool :=
  let (menu, isSign, vec) := c
  if isSign then
    let tot := (List.finRange 6).foldl (fun acc v => acc + (if w6VecAt vec v != 0 then 1 else 0)) 0
    (tot % 2 == 1) &&
    (List.finRange 15).all (fun j =>
      if menu.testBit j.val then
        let sm := w15ScopeMask j.val
        let s := (List.finRange 6).foldl
          (fun acc v => acc + (if sm.testBit v.val && (w6VecAt vec v != 0) then 1 else 0)) 0
        s % 2 == 0
      else true)
  else
    let tot := (List.finRange 6).foldl (fun acc v => acc + w6VecAt vec v) 0
    (tot != 0) &&
    (List.finRange 15).all (fun j =>
      if menu.testBit j.val then
        let sm := w15ScopeMask j.val
        let s := (List.finRange 6).foldl
          (fun acc v => acc + (if sm.testBit v.val then w6VecAt vec v else 0)) 0
        s == 0
      else true)

private lemma w15ScalarCerts_valid :
    w15ScalarCerts.all w15CheckScalarCert = true := by decide

private lemma foldl_finRange6_nat (f : Fin 6 → Nat) :
    (List.finRange 6).foldl (fun acc v => acc + f v) 0 = ∑ v : Fin 6, f v := by
  simp [List.finRange, Fin.sum_univ_six]

private lemma foldl_finRange6_int (f : Fin 6 → Int) :
    (List.finRange 6).foldl (fun acc v => acc + f v) 0 = ∑ v : Fin 6, f v := by
  simp [List.finRange, Fin.sum_univ_six]

private lemma w15CheckScalarCert_sound {K : Type} [Field K] [CharZero K]
    {c : Nat × Bool × List Int} (hOk : w15CheckScalarCert c = true) :
    TwinLE K w6Inc (w15Prem6 c.1) 1 := by
  rcases c with ⟨menu, isSign, vec⟩
  unfold w15CheckScalarCert at hOk
  cases isSign
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq,
      List.all_eq_true] at hOk
    apply twinLE_one_of_pow2Vec (w6VecAt vec)
    · intro A hA
      rcases Finset.mem_image.mp hA with ⟨j, hj, rfl⟩
      have hBit : menu.testBit j.val = true := (Finset.mem_filter.mp hj).2
      have hJ := hOk.2 j (List.mem_finRange j)
      simp only [hBit, ↓reduceIte, beq_iff_eq] at hJ
      rw [foldl_finRange6_int] at hJ
      have hEq : (∑ v ∈ maskToFinset6 (w15ScopeMask j.val), w6VecAt vec v) =
          ∑ v : Fin 6, if (w15ScopeMask j.val).testBit v.val then w6VecAt vec v else 0 := by
        rw [← Finset.sum_filter]; rfl
      rw [hEq]; exact hJ
    · rw [← foldl_finRange6_int]; exact hOk.1
  · simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hOk
    apply twinLE_one_of_signVec (by norm_num : (2 : K) ≠ 0) (fun v => w6VecAt vec v != 0)
    · intro A hA
      rcases Finset.mem_image.mp hA with ⟨j, hj, rfl⟩
      have hBit : menu.testBit j.val = true := (Finset.mem_filter.mp hj).2
      have hJ := hOk.2 j (List.mem_finRange j)
      simp only [hBit, ↓reduceIte, beq_iff_eq] at hJ
      rw [foldl_finRange6_nat] at hJ
      have hEq2 : (∑ v ∈ maskToFinset6 (w15ScopeMask j.val), if (w6VecAt vec v != 0) then (1 : ℕ) else 0) =
          ∑ v : Fin 6, if ((w15ScopeMask j.val).testBit v.val && (w6VecAt vec v != 0)) then (1 : ℕ) else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ (maskToFinset6 (w15ScopeMask j.val)))]
        · apply Finset.sum_congr rfl; intro v hv
          have hmv : (w15ScopeMask j.val).testBit v.val = true := (Finset.mem_filter.mp hv).2
          simp [hmv]
        · intro v _ hv
          have hmv : (w15ScopeMask j.val).testBit v.val = false := by
            by_contra h
            have ht : (w15ScopeMask j.val).testBit v.val = true := Bool.eq_true_of_not_eq_false h
            exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ht⟩)
          simp [hmv]
      rw [hEq2]; simp only [Bool.and_eq_true]; exact hJ
    · rw [← foldl_finRange6_nat]; exact hOk.1

private lemma w15ScalarMaskTree_get_twinLE {K : Type} [Field K] [CharZero K] {ri m : Nat}
    (hGet : w15ScalarMaskTree.get ri = some m) :
    TwinLE K w6Inc (w15Prem6 m) 1 := by
  have hTreeMem :
      (List.finRange 23).all (fun i =>
        match w15ScalarMaskTree.get i.val with
        | some mm => w15ScalarCerts.any (fun c => c.1 == mm)
        | none => false) = true := by decide
  have hTreeLen : ∀ k : Nat, 23 ≤ k → w15ScalarMaskTree.get k = none :=
    btree_get_none_of_ge w15ScalarMaskTree 23 (by decide) (by decide)
  have hriLt : ri < 23 := by
    by_contra hge
    have hNone := hTreeLen ri (by omega)
    rw [hGet] at hNone; cases hNone
  have hHit := (List.all_eq_true.mp hTreeMem) ⟨ri, hriLt⟩ (List.mem_finRange _)
  simp only [hGet, List.any_eq_true, beq_iff_eq] at hHit
  rcases hHit with ⟨c, hcMem, rfl⟩
  exact w15CheckScalarCert_sound ((List.all_eq_true.mp w15ScalarCerts_valid) c hcMem)

/-! ### Part 2B — Uniform `Fin 2` Integer Evaluator for `w6Inc` (Witnesses `16588`, `20582`, & `W9`) -/

/-- Depth-`d` binary-tree sum of `f` over `[lo, lo + 2^d)` (avoids deep `List.finRange` recursion in `decide`). -/
def sumPow2 (f : Nat → Int) : Nat → Nat → Int
  | 0, lo => f lo
  | d + 1, lo => sumPow2 f d lo + sumPow2 f d (lo + 2 ^ d)

private lemma sumPow2_eq_sum_fin (f : Nat → Int) (d : Nat) :
    sumPow2 f d 0 = ∑ w : Fin (2 ^ d), f w.val := by
  have hGen : ∀ (k lo : Nat),
      sumPow2 f k lo = ∑ n ∈ Finset.Ico lo (lo + 2 ^ k), f n := by
    intro k
    induction k with
    | zero => intro lo; simp only [sumPow2, pow_zero, Nat.Ico_succ_singleton, Finset.sum_singleton]
    | succ k ih =>
      intro lo
      simp only [sumPow2, ih lo, ih (lo + 2 ^ k)]
      rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive lo (lo + 2 ^ k) (lo + 2 ^ k + 2 ^ k))]
      rw [Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right lo (2 ^ k)) (Nat.le_add_right _ _)]
      congr 1; rw [Nat.pow_succ, mul_two, add_assoc]
  rw [hGen d 0, zero_add]
  refine Finset.sum_bij (fun n hn => ⟨n, (Finset.mem_Ico.mp hn).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun w _ => ⟨w.val, Finset.mem_Ico.mpr ⟨Nat.zero_le _, w.2⟩, rfl⟩)
    (fun _ _ => rfl)

private lemma allPow2_sound_local (p : Nat → Bool) (d : Nat) :
    ∀ lo, allPow2 p d lo = true → ∀ k, lo ≤ k → k < lo + 2 ^ d → p k = true := by
  induction d with
  | zero =>
    intro lo h k h1 h2
    have : k = lo := by simp only [pow_zero] at h2; omega
    subst this; exact h
  | succ d ih =>
    intro lo h k h1 h2
    simp only [allPow2, Bool.and_eq_true] at h
    by_cases hlt : k < lo + 2 ^ d
    · exact ih lo h.1 k h1 hlt
    · exact ih (lo + 2 ^ d) h.2 k (by omega) (by rw [Nat.pow_succ] at h2; omega)

/-- Computable boundary-leg bitmask (7 bits) of a 6-bit vertex mask `sMask` on `w6Inc`. -/
def w6BdryMask (sMask : Nat) : Nat :=
  (List.finRange 7).foldl (fun acc e =>
    if sMask.testBit (w6Ep1N e.val) != sMask.testBit (w6Ep2N e.val) then
      acc ||| (1 <<< e.val)
    else acc) 0

/-- Computable incident-leg bitmask (7 bits) of `sMask` on `w6Inc`. -/
def w6ActMask (sMask : Nat) : Nat :=
  (List.finRange 7).foldl (fun acc e =>
    if sMask.testBit (w6Ep1N e.val) || sMask.testBit (w6Ep2N e.val) then
      acc ||| (1 <<< e.val)
    else acc) 0

/-- Extract leg `l` bit from 7-bit word `w` as `Fin 2`. -/
def bitAt2 (w l : Nat) : Fin 2 := if w.testBit l then 1 else 0

/-- Computable `Fin 2` contraction of a 6-site integer tensor family `f : Fin 6 → (Fin 7 → Fin 2) → Int`
on scope `sMask`, evaluated at boundary assignment `xMask` (bits in `w6BdryMask sMask`). -/
def w6EvalInt2 (f : Fin 6 → (Fin 7 → Fin 2) → Int) (sMask xMask : Nat) : Int :=
  let act := w6ActMask sMask
  let bdry := w6BdryMask sMask
  sumPow2 (fun w =>
    if (w &&& bdry) == (xMask &&& bdry) && ((w &&& (127 ^^^ act)) == 0) then
      (List.finRange 6).foldl (fun p v =>
        if sMask.testBit v.val then p * f v (fun l => bitAt2 w l.val) else p) (1 : Int)
    else 0) 7 0

/-- Check that two integer tensor families `f₀, f₁` agree on all boundary entries of `sMask`. -/
def w6ScopeMatch2 (f₀ f₁ : Fin 6 → (Fin 7 → Fin 2) → Int) (sMask : Nat) : Bool :=
  let bdry := w6BdryMask sMask
  allPow2 (fun x =>
    if (x &&& (127 ^^^ bdry)) == 0 then
      w6EvalInt2 f₀ sMask x == w6EvalInt2 f₁ sMask x
    else true) 7 0

/-- Bridge lemma: if `f e` depends only on legs in `w6Inc e`, then casting `f` to any field `K`
evaluates `evalSubTNK` to `(w6EvalInt2 f sMask xMask : K)`. -/
private lemma w6EvalInt2_eq_evalSubTNK {K : Type} [Field K]
    (f : Fin 6 → (Fin 7 → Fin 2) → Int)
    (hLoc : ∀ (e : Fin 6) (w₁ w₂ : Fin 7 → Fin 2),
      (∀ l ∈ w6Inc e, w₁ l = w₂ l) → f e w₁ = f e w₂)
    (sMask : Nat) (x : LegAssign (fun _ : Fin 7 => Fin 2) (boundaryLegs w6Inc (maskToFinset6 sMask))) :
    let T : ∀ e : Fin 6, HNTensorK K (fun _ : Fin 7 => Fin 2) (w6Inc e) :=
      fun e y => (f e (fun l => if h : l ∈ w6Inc e then y ⟨l, h⟩ else 0) : K)
    let xMask : Nat := ∑ l : ↥(boundaryLegs w6Inc (maskToFinset6 sMask)),
      if (x l).val = 1 then 1 <<< l.val.val else 0
    evalSubTNK w6Inc T (maskToFinset6 sMask) (boundaryLegs w6Inc (maskToFinset6 sMask)) x =
      (w6EvalInt2 f sMask xMask : K) := by
  intro T xMask
  -- Helper: testBit characterization of `w6BdryMask` and `w6ActMask`
  have hBdryBit : ∀ l : Fin 7, (w6BdryMask sMask).testBit l.val = true ↔
      l ∈ boundaryLegs w6Inc (maskToFinset6 sMask) := by
    intro l
    rw [mem_boundaryLegs_iff w6_isDegTwo]
    simp only [maskToFinset6, Finset.mem_filter, Finset.mem_univ, true_and]
    have hFold : ∀ (xs : List (Fin 7)) (acc : Nat) (k : Fin 7),
        (xs.foldl (fun a e =>
          if sMask.testBit (w6Ep1N e.val) != sMask.testBit (w6Ep2N e.val) then
            a ||| (1 <<< e.val) else a) acc).testBit k.val = true ↔
          acc.testBit k.val = true ∨
            (k ∈ xs ∧ (sMask.testBit (w6Ep1N k.val) != sMask.testBit (w6Ep2N k.val)) = true) := by
      intro xs
      induction xs with
      | nil => intro acc k; simp
      | cons e es ih =>
        intro acc k; simp only [List.foldl_cons, List.mem_cons]; rw [ih]
        by_cases he : (sMask.testBit (w6Ep1N e.val) != sMask.testBit (w6Ep2N e.val)) = true
        · simp only [he, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true]
          have hSh : (1 <<< e.val).testBit k.val = true ↔ k = e := by
            rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm, Fin.ext_iff]
          rw [hSh]; constructor
          · rintro ((h1 | rfl) | ⟨hk, h2⟩)
            · exact Or.inl h1
            · exact Or.inr ⟨Or.inl rfl, he⟩
            · exact Or.inr ⟨Or.inr hk, h2⟩
          · rintro (h1 | ⟨rfl | hk, h2⟩)
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr ⟨hk, h2⟩
        · simp only [he]
          constructor
          · rintro (h1 | ⟨hk, h2⟩); exact Or.inl h1; exact Or.inr ⟨Or.inr hk, h2⟩
          · rintro (h1 | ⟨rfl | hk, h2⟩)
            · exact Or.inl h1
            · exact absurd h2 he
            · exact Or.inr ⟨hk, h2⟩
    unfold w6BdryMask
    rw [hFold (List.finRange 7) 0 l]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_finRange, true_and]
    have h1 : w6Ep1N l.val = (w6Ep1 l).val := by fin_cases l <;> rfl
    have h2 : w6Ep2N l.val = (w6Ep2 l).val := by fin_cases l <;> rfl
    rw [h1, h2]
    cases sMask.testBit (w6Ep1 l).val <;> cases sMask.testBit (w6Ep2 l).val <;> decide
  have hActBit : ∀ l : Fin 7, (w6ActMask sMask).testBit l.val = true ↔
      l ∈ (maskToFinset6 sMask).biUnion w6Inc := by
    intro l
    rw [mem_biUnion_iff w6_isDegTwo]
    simp only [maskToFinset6, Finset.mem_filter, Finset.mem_univ, true_and]
    have hFold : ∀ (xs : List (Fin 7)) (acc : Nat) (k : Fin 7),
        (xs.foldl (fun a e =>
          if sMask.testBit (w6Ep1N e.val) || sMask.testBit (w6Ep2N e.val) then
            a ||| (1 <<< e.val) else a) acc).testBit k.val = true ↔
          acc.testBit k.val = true ∨
            (k ∈ xs ∧ (sMask.testBit (w6Ep1N k.val) || sMask.testBit (w6Ep2N k.val)) = true) := by
      intro xs
      induction xs with
      | nil => intro acc k; simp
      | cons e es ih =>
        intro acc k; simp only [List.foldl_cons, List.mem_cons]; rw [ih]
        by_cases he : (sMask.testBit (w6Ep1N e.val) || sMask.testBit (w6Ep2N e.val)) = true
        · simp only [he, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true]
          have hSh : (1 <<< e.val).testBit k.val = true ↔ k = e := by
            rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm, Fin.ext_iff]
          rw [hSh]; constructor
          · rintro ((h1 | rfl) | ⟨hk, h2⟩)
            · exact Or.inl h1
            · exact Or.inr ⟨Or.inl rfl, (Bool.or_eq_true _ _).mp he⟩
            · exact Or.inr ⟨Or.inr hk, h2⟩
          · rintro (h1 | ⟨rfl | hk, h2⟩)
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr ⟨hk, h2⟩
        · simp only [he]
          constructor
          · rintro (h1 | ⟨hk, h2⟩); exact Or.inl h1; exact Or.inr ⟨Or.inr hk, h2⟩
          · rintro (h1 | ⟨rfl | hk, h2⟩)
            · exact Or.inl h1
            · exact absurd h2 he
            · exact Or.inr ⟨hk, h2⟩
    unfold w6ActMask
    rw [hFold (List.finRange 7) 0 l]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_finRange, true_and]
    have h1 : w6Ep1N l.val = (w6Ep1 l).val := by fin_cases l <;> rfl
    have h2 : w6Ep2N l.val = (w6Ep2 l).val := by fin_cases l <;> rfl
    rw [h1, h2, Bool.or_eq_true]
  have hFold6Prod : ∀ (g : Fin 6 → Int),
      (List.finRange 6).foldl (fun acc v => acc * g v) (1 : Int) = ∏ v : Fin 6, g v := by
    intro g; simp [List.finRange, Fin.prod_univ_six]
  -- Encode each `w : LegAssign (fun _ => Fin 2) ((maskToFinset6 sMask).biUnion w6Inc \ boundaryLegs ...)`
  -- as a 7-bit integer `encW w : Fin 128`!
  let B := boundaryLegs w6Inc (maskToFinset6 sMask)
  let A := (maskToFinset6 sMask).biUnion w6Inc
  let W := A \ B
  let fullBits (w : LegAssign (fun _ : Fin 7 => Fin 2) W) (l : Fin 7) : Fin 2 :=
    if hB : l ∈ B then x ⟨l, hB⟩
    else if hA : l ∈ A then w ⟨l, Finset.mem_sdiff.mpr ⟨hA, hB⟩⟩
    else 0
  let encBits (b : Fin 7 → Fin 2) : Nat :=
    ∑ l : Fin 7, if (b l).val = 1 then 1 <<< l.val else 0
  have hEncLt : ∀ b : Fin 7 → Fin 2, encBits b < 128 := by
    intro b
    have hLe : encBits b ≤ ∑ l : Fin 7, 1 <<< l.val :=
      Finset.sum_le_sum fun l _ => by
        split_ifs
        · exact le_rfl
        · exact Nat.zero_le _
    have hVal : (∑ l : Fin 7, 1 <<< l.val) = 127 := by decide
    omega
  have hBitEnc : ∀ (b : Fin 7 → Fin 2) (l : Fin 7),
      bitAt2 (encBits b) l.val = b l := by
    intro b l
    have hTest : (encBits b).testBit l.val = decide ((b l).val = 1) := by
      unfold encBits
      -- Prove for arbitrary `b : Fin 7 → Fin 2` by splitting on `Fin.sum_univ_seven`:
      have h7 : ∀ (c0 c1 c2 c3 c4 c5 c6 : Bool) (k : Fin 7),
          ((if c0 then 1 else 0) + (if c1 then 2 else 0) + (if c2 then 4 else 0) +
           (if c3 then 8 else 0) + (if c4 then 16 else 0) + (if c5 then 32 else 0) +
           (if c6 then 64 else 0)).testBit k.val =
          match k with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | 6 => c6 := by
        decide
      have hRhs : (match l with
          | 0 => decide ((b 0).val = 1) | 1 => decide ((b 1).val = 1)
          | 2 => decide ((b 2).val = 1) | 3 => decide ((b 3).val = 1)
          | 4 => decide ((b 4).val = 1) | 5 => decide ((b 5).val = 1)
          | 6 => decide ((b 6).val = 1)) = decide ((b l).val = 1) := by
        fin_cases l <;> rfl
      have hInst := h7 (decide ((b 0).val = 1)) (decide ((b 1).val = 1)) (decide ((b 2).val = 1))
        (decide ((b 3).val = 1)) (decide ((b 4).val = 1)) (decide ((b 5).val = 1))
        (decide ((b 6).val = 1)) l
      have hInst' := hInst.trans hRhs
      simp only [decide_eq_true_eq] at hInst'
      rw [Fin.sum_univ_seven]
      exact hInst'
    unfold bitAt2
    rw [hTest]
    have hbl := (b l).2
    cases hEq : (b l).val with
    | zero => simp [Fin.ext_iff, hEq]
    | succ n =>
      have hn : n = 0 := by omega
      subst hn; simp [Fin.ext_iff, hEq]
  have hXBit : ∀ (l : Fin 7) (hl : l ∈ B),
      xMask.testBit l.val = decide ((x ⟨l, hl⟩).val = 1) := by
    intro l hl
    have hEq : xMask = encBits (fun k => if h : k ∈ B then x ⟨k, h⟩ else 0) := by
      unfold xMask encBits
      rw [← Finset.sum_subset (Finset.subset_univ B)]
      · refine Finset.sum_bij (fun (k : ↥B) _ => k.val) (fun k _ => k.2)
          (fun _ _ _ _ h => Subtype.ext h) (fun k hk => ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩)
          (fun k _ => by simp)
      · intro k _ hk; simp [hk]
    rw [hEq]
    have hb := hBitEnc (fun k => if h : k ∈ B then x ⟨k, h⟩ else 0) l
    simp only [hl, ↓reduceDIte, bitAt2] at hb
    cases ht : (encBits (fun k => if h : k ∈ B then x ⟨k, h⟩ else 0)).testBit l.val
    · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hb
      rw [← hb]; rfl
    · simp only [ht, ↓reduceIte] at hb
      rw [← hb]; rfl
  -- Match `w6EvalInt2` sum to `evalSubTNK`!
  have hRwFold : w6EvalInt2 f sMask xMask =
      ∑ w : Fin 128,
        if ((w.val &&& w6BdryMask sMask) == (xMask &&& w6BdryMask sMask) &&
            ((w.val &&& (127 ^^^ w6ActMask sMask)) == 0)) then
          ∏ v : Fin 6, if sMask.testBit v.val then f v (fun l => bitAt2 w.val l.val) else 1
        else 0 := by
    unfold w6EvalInt2
    rw [sumPow2_eq_sum_fin _ 7]
    apply Finset.sum_congr rfl; intro w _
    by_cases hc : ((w.val &&& w6BdryMask sMask) == (xMask &&& w6BdryMask sMask) &&
        ((w.val &&& (127 ^^^ w6ActMask sMask)) == 0)) = true
    · simp only [hc, ↓reduceIte]
      rw [← hFold6Prod]
      have hP6 : ∀ (ys : List (Fin 6)) (p0 : Int),
          ys.foldl (fun p v => if sMask.testBit v.val then p * f v (fun l => bitAt2 w.val l.val) else p) p0 =
          ys.foldl (fun p v => p * if sMask.testBit v.val then f v (fun l => bitAt2 w.val l.val) else 1) p0 := by
        intro ys; induction ys with
        | nil => intro p0; rfl
        | cons y ys' ihy =>
          intro p0; simp only [List.foldl_cons]
          by_cases hy : sMask.testBit y.val = true <;> simp [hy, ihy]
      exact hP6 _ 1
    · simp [hc]
  rw [hRwFold]
  -- Bijection between `W`-assignments and filtered `Fin 128`!
  let valid128 : Finset (Fin 128) := Finset.univ.filter (fun w : Fin 128 =>
    ((w.val &&& w6BdryMask sMask) == (xMask &&& w6BdryMask sMask) &&
     ((w.val &&& (127 ^^^ w6ActMask sMask)) == 0)) = true)
  rw [← Finset.sum_filter, Int.cast_sum]
  have hFiltValid : (Finset.univ.filter (fun w : Fin 128 =>
      ((w.val &&& w6BdryMask sMask) == (xMask &&& w6BdryMask sMask) &&
       ((w.val &&& (127 ^^^ w6ActMask sMask)) == 0)) = true)) = valid128 := rfl
  let to128 (w : LegAssign (fun _ : Fin 7 => Fin 2) W) : Fin 128 :=
    ⟨encBits (fullBits w), hEncLt _⟩
  have hTo128Mem : ∀ w, to128 w ∈ valid128 := by
    intro w
    simp only [valid128, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true, beq_iff_eq]
    constructor
    · apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and]
      by_cases hk : k < 7
      · let l : Fin 7 := ⟨k, hk⟩
        by_cases hB : l ∈ B
        · have hbm : (w6BdryMask sMask).testBit l.val = true := (hBdryBit l).mpr hB
          have h1 : bitAt2 (encBits (fullBits w)) l.val = x ⟨l, hB⟩ := by
            rw [hBitEnc]; simp only [fullBits, hB, ↓reduceDIte]
          unfold bitAt2 at h1
          have h2 := hXBit l hB
          change ((encBits (fullBits w)).testBit l.val && (w6BdryMask sMask).testBit l.val) =
            (xMask.testBit l.val && (w6BdryMask sMask).testBit l.val)
          rw [hbm, Bool.and_true, Bool.and_true, h2]
          cases ht : (encBits (fullBits w)).testBit l.val
          · simp only [ht, Bool.false_eq_true, ↓reduceIte] at h1; rw [← h1]; rfl
          · simp only [ht, ↓reduceIte] at h1; rw [← h1]; rfl
        · have hbm : (w6BdryMask sMask).testBit l.val = false :=
            Bool.eq_false_iff.mpr fun ht => hB ((hBdryBit l).mp ht)
          change ((encBits (fullBits w)).testBit l.val && (w6BdryMask sMask).testBit l.val) =
            (xMask.testBit l.val && (w6BdryMask sMask).testBit l.val)
          rw [hbm, Bool.and_false, Bool.and_false]
      · have hbm : (w6BdryMask sMask).testBit k = false :=
          testBit_eq_false_of_lt_two_pow (n := 7) (by
            have hSub : ∀ (xs : List (Fin 7)) (acc : Nat), acc < 128 →
                xs.foldl (fun a e =>
                  if sMask.testBit (w6Ep1N e.val) != sMask.testBit (w6Ep2N e.val) then
                    a ||| (1 <<< e.val) else a) acc < 128 := by
              intro xs; induction xs with
              | nil => intro acc h; exact h
              | cons e es ih =>
                intro acc h; simp only [List.foldl_cons]; apply ih
                split_ifs
                · exact Nat.or_lt_two_pow (n := 7) h (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) e.2)
                · exact h
            exact hSub _ 0 (by omega)) (by omega)
        simp [hbm]
    · apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      by_cases hk : k < 7
      · let l : Fin 7 := ⟨k, hk⟩
        have h127All : ∀ j : Fin 7, (127 : Nat).testBit j.val = true := by decide
        have h127 : (127 : Nat).testBit l.val = true := h127All l
        by_cases hA : l ∈ A
        · have ham : (w6ActMask sMask).testBit l.val = true := (hActBit l).mpr hA
          change ((encBits (fullBits w)).testBit l.val && ((127 : Nat).testBit l.val ^^ (w6ActMask sMask).testBit l.val)) = false
          rw [h127, ham]; simp
        · have hB : l ∉ B := fun hb => hA (boundaryLegs_subset_biUnion w6Inc _ hb)
          have h1 : bitAt2 (encBits (fullBits w)) l.val = 0 := by
            rw [hBitEnc]; simp only [fullBits, hB, hA, ↓reduceDIte]
          unfold bitAt2 at h1
          have ht0 : (encBits (fullBits w)).testBit l.val = false := by
            cases ht : (encBits (fullBits w)).testBit l.val
            · rfl
            · simp only [ht, ↓reduceIte] at h1; exact absurd h1 (by decide)
          change ((encBits (fullBits w)).testBit l.val && _) = false
          rw [ht0]; rfl
      · have hEnc0 : (encBits (fullBits w)).testBit k = false :=
          testBit_eq_false_of_lt_two_pow (n := 7) (hEncLt _) (by omega)
        rw [hEnc0]; rfl
  let from128 (w : ↥valid128) : LegAssign (fun _ : Fin 7 => Fin 2) W :=
    fun l => bitAt2 w.val.val l.val.val
  let eValid : LegAssign (fun _ : Fin 7 => Fin 2) W ≃ ↥valid128 :=
    { toFun := fun w => ⟨to128 w, hTo128Mem w⟩
      invFun := from128
      left_inv := fun w => by
        funext ⟨l, hl⟩
        dsimp only [from128, to128]
        rw [hBitEnc]
        have hA := (Finset.mem_sdiff.mp hl).1
        have hB := (Finset.mem_sdiff.mp hl).2
        simp [fullBits, hA, hB]
      right_inv := fun ⟨⟨n, hn⟩, hMem⟩ => by
        apply Subtype.ext; apply Fin.ext
        dsimp only [to128, from128]
        apply Nat.eq_of_testBit_eq; intro k
        by_cases hk : k < 7
        · let l : Fin 7 := ⟨k, hk⟩
          have h1 := hBitEnc (fullBits (fun j : ↥W => bitAt2 n j.val.val)) l
          have hMem' := Finset.mem_filter.mp hMem
          simp only [Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq] at hMem'
          have hVal : fullBits (fun j : ↥W => bitAt2 n j.val.val) l = bitAt2 n l.val := by
            by_cases hB : l ∈ B
            · simp only [fullBits, hB, ↓reduceDIte]
              have hbm : (w6BdryMask sMask).testBit l.val = true := (hBdryBit l).mpr hB
              have hEq := congrArg (fun z => z.testBit l.val) hMem'.1
              simp only [Nat.testBit_and, hbm, Bool.and_true] at hEq
              rw [bitAt2, hEq, hXBit l hB]
              have hx2 := (x ⟨l, hB⟩).2
              cases hxv : (x ⟨l, hB⟩).val with
              | zero => simp [Fin.ext_iff, hxv]
              | succ m =>
                have hm0 : m = 0 := by omega
                subst hm0; simp [Fin.ext_iff, hxv]
            · by_cases hA : l ∈ A
              · simp [fullBits, hB, hA]
              · simp only [fullBits, hB, hA, ↓reduceDIte]
                have ham : (w6ActMask sMask).testBit l.val = false :=
                  Bool.eq_false_iff.mpr fun ht => hA ((hActBit l).mp ht)
                have h127All : ∀ j : Fin 7, (127 : Nat).testBit j.val = true := by decide
                have h127 : (127 : Nat).testBit l.val = true := h127All l
                have hEq := congrArg (fun z => z.testBit l.val) hMem'.2
                simp only [Nat.testBit_and, Nat.testBit_xor, h127, ham, Bool.xor_false,
                  Bool.and_true, Nat.zero_testBit] at hEq
                simp [bitAt2, hEq]
          rw [hVal] at h1
          have hBitEq : ∀ a b i, bitAt2 a i = bitAt2 b i → a.testBit i = b.testBit i := by
            intro a b i h; unfold bitAt2 at h
            cases h1' : a.testBit i <;> cases h2' : b.testBit i <;>
              first | rfl | (rw [h1', h2'] at h; exact absurd h (by decide))
          exact hBitEq _ _ _ h1
        · have h1 : (encBits (fullBits (fun j : ↥W => bitAt2 n j.val.val))).testBit k = false :=
            testBit_eq_false_of_lt_two_pow (n := 7) (hEncLt _) (by omega)
          have h2 : n.testBit k = false :=
            testBit_eq_false_of_lt_two_pow (n := 7) hn (by omega)
          rw [h1, h2] }
  rw [← Finset.sum_coe_sort valid128]
  rw [← Equiv.sum_comp eValid]
  unfold evalSubTNK
  apply Finset.sum_congr rfl; intro w _
  dsimp only [eValid, Equiv.coe_fn_mk, to128]
  rw [Int.cast_prod, prod_subtype_eq_prod_dite]
  apply Finset.prod_congr rfl; intro v _
  by_cases hv : v ∈ maskToFinset6 sMask
  · have hmv : sMask.testBit v.val = true := (Finset.mem_filter.mp hv).2
    simp only [hv, hmv, ↓reduceDIte, ↓reduceIte, T]
    congr 1
    apply hLoc v
    intro l hl
    rw [hBitEnc]
    by_cases hB : l ∈ B
    · simp only [hl, hB, ↓reduceDIte, fullBits, B]
    · have hA : l ∈ A := Finset.mem_biUnion.mpr ⟨v, hv, hl⟩
      simp only [hl, hB, hA, ↓reduceDIte, fullBits, B, A]
  · have hmv : sMask.testBit v.val = false := Bool.eq_false_iff.mpr fun ht =>
      hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ht⟩)
    simp [hv, hmv]

/-- Soundness of `w6ScopeMatch2` + distinct full targets → `TwinLE K w6Inc P 2`! -/
private lemma twinLE_two_of_w6Int2 {K : Type} [Field K]
    (f₀ f₁ : Fin 6 → (Fin 7 → Fin 2) → Int)
    (hLoc₀ : ∀ e w₁ w₂, (∀ l ∈ w6Inc e, w₁ l = w₂ l) → f₀ e w₁ = f₀ e w₂)
    (hLoc₁ : ∀ e w₁ w₂, (∀ l ∈ w6Inc e, w₁ l = w₂ l) → f₁ e w₁ = f₁ e w₂)
    (P : Finset (Finset (Fin 6)))
    (hMatch : ∀ A ∈ P, ∃ sMask, A = maskToFinset6 sMask ∧ w6ScopeMatch2 f₀ f₁ sMask = true)
    (hSep : ((w6EvalInt2 f₀ 63 0 : Int) : K) ≠ ((w6EvalInt2 f₁ 63 0 : Int) : K)) :
    TwinLE K w6Inc P 2 := by
  let T₀ : ∀ e : Fin 6, HNTensorK K (fun _ : Fin 7 => Fin 2) (w6Inc e) :=
    fun e y => (f₀ e (fun l => if h : l ∈ w6Inc e then y ⟨l, h⟩ else 0) : K)
  let T₁ : ∀ e : Fin 6, HNTensorK K (fun _ : Fin 7 => Fin 2) (w6Inc e) :=
    fun e y => (f₁ e (fun l => if h : l ∈ w6Inc e then y ⟨l, h⟩ else 0) : K)
  refine ⟨fun _ => Fin 2, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => by simp, T₀, T₁, ?_, ?_⟩
  · intro A hA
    rcases hMatch A hA with ⟨sMask, rfl, hOk⟩
    funext x
    rw [w6EvalInt2_eq_evalSubTNK (K := K) f₀ hLoc₀ sMask x,
        w6EvalInt2_eq_evalSubTNK (K := K) f₁ hLoc₁ sMask x]
    let xMask : Nat := ∑ l : ↥(boundaryLegs w6Inc (maskToFinset6 sMask)),
      if (x l).val = 1 then 1 <<< l.val.val else 0
    have hxLt : xMask < 128 := by
      have h1 : xMask ≤ ∑ l : Fin 7, 1 <<< l.val := by
        unfold xMask
        calc (∑ l : ↥(boundaryLegs w6Inc (maskToFinset6 sMask)),
                if (x l).val = 1 then 1 <<< l.val.val else 0)
            ≤ ∑ l : ↥(boundaryLegs w6Inc (maskToFinset6 sMask)), (1 <<< l.val.val) :=
              Finset.sum_le_sum fun l _ => by
                split_ifs
                · exact le_rfl
                · exact Nat.zero_le _
          _ = ∑ l ∈ boundaryLegs w6Inc (maskToFinset6 sMask), (1 <<< l.val) :=
              Finset.sum_coe_sort _ (fun l : Fin 7 => 1 <<< l.val)
          _ ≤ ∑ l : Fin 7, (1 <<< l.val) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have h2 : (∑ l : Fin 7, 1 <<< l.val) = 127 := by decide
      omega
    have hxZero : (xMask &&& (127 ^^^ w6BdryMask sMask)) = 0 := by
      -- Every bit set in `xMask` lies in `boundaryLegs`, hence in `w6BdryMask sMask`!
      have hZeroL : ∀ l : Fin 7,
          (xMask.testBit l.val && ((127 : Nat).testBit l.val ^^ (w6BdryMask sMask).testBit l.val)) = false := by
        intro l
        have h127 : (127 : Nat).testBit l.val = true := by fin_cases l <;> decide
        by_cases hB : l ∈ boundaryLegs w6Inc (maskToFinset6 sMask)
        · -- `w6BdryMask sMask` has bit `l.val` true
          have hbm : (w6BdryMask sMask).testBit l.val = true := by
            have hFold : ∀ (xs : List (Fin 7)) (acc : Nat),
                (xs.foldl (fun a e =>
                  if sMask.testBit (w6Ep1N e.val) != sMask.testBit (w6Ep2N e.val) then
                    a ||| (1 <<< e.val) else a) acc).testBit l.val = true ↔
                acc.testBit l.val = true ∨
                  (l ∈ xs ∧ (sMask.testBit (w6Ep1N l.val) != sMask.testBit (w6Ep2N l.val)) = true) := by
              intro xs; induction xs with
              | nil => intro acc; simp
              | cons e es ih =>
                intro acc; simp only [List.foldl_cons, List.mem_cons]; rw [ih]
                by_cases he : (sMask.testBit (w6Ep1N e.val) != sMask.testBit (w6Ep2N e.val)) = true
                · simp only [he, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true]
                  have hSh : (1 <<< e.val).testBit l.val = true ↔ l = e := by
                    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm, Fin.ext_iff]
                  rw [hSh]; constructor
                  · rintro ((h1 | rfl) | ⟨hk, h2⟩); exact Or.inl h1; exact Or.inr ⟨Or.inl rfl, he⟩; exact Or.inr ⟨Or.inr hk, h2⟩
                  · rintro (h1 | ⟨rfl | hk, h2⟩); exact Or.inl (Or.inl h1); exact Or.inl (Or.inr rfl); exact Or.inr ⟨hk, h2⟩
                · simp only [he]; constructor
                  · rintro (h1 | ⟨hk, h2⟩); exact Or.inl h1; exact Or.inr ⟨Or.inr hk, h2⟩
                  · rintro (h1 | ⟨rfl | hk, h2⟩); exact Or.inl h1; exact absurd h2 he; exact Or.inr ⟨hk, h2⟩
            unfold w6BdryMask
            rw [hFold (List.finRange 7) 0]
            right; refine ⟨List.mem_finRange l, ?_⟩
            rw [mem_boundaryLegs_iff w6_isDegTwo] at hB
            simp only [maskToFinset6, Finset.mem_filter, Finset.mem_univ, true_and] at hB
            have h1 : w6Ep1N l.val = (w6Ep1 l).val := by fin_cases l <;> rfl
            have h2 : w6Ep2N l.val = (w6Ep2 l).val := by fin_cases l <;> rfl
            rw [h1, h2]
            rcases hB with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]
          rw [h127, hbm]; simp
        · have hx0 : xMask.testBit l.val = false := by
            let c : Fin 7 → Bool := fun j =>
              if hj : j ∈ boundaryLegs w6Inc (maskToFinset6 sMask) then decide ((x ⟨j, hj⟩).val = 1) else false
            have hEq : xMask = ∑ j : Fin 7, if c j then 1 <<< j.val else 0 := by
              unfold xMask
              rw [← Finset.sum_subset (Finset.subset_univ (boundaryLegs w6Inc (maskToFinset6 sMask)))]
              · refine Finset.sum_bij (fun (j : ↥(boundaryLegs w6Inc (maskToFinset6 sMask))) _ => j.val)
                  (fun j _ => j.2) (fun _ _ _ _ h => Subtype.ext h)
                  (fun j hj => ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)
                  (fun j _ => by simp [c, j.2])
              · intro j _ hj; simp [c, hj]
            have hSum7 : (∑ j : Fin 7, if c j then 1 <<< j.val else 0) =
                (if c 0 then 1 else 0) + (if c 1 then 2 else 0) + (if c 2 then 4 else 0) +
                (if c 3 then 8 else 0) + (if c 4 then 16 else 0) + (if c 5 then 32 else 0) +
                (if c 6 then 64 else 0) := by
              rw [Fin.sum_univ_seven]; rfl
            have h7 : ∀ (c0 c1 c2 c3 c4 c5 c6 : Bool) (j : Fin 7),
                ((if c0 then 1 else 0) + (if c1 then 2 else 0) + (if c2 then 4 else 0) +
                 (if c3 then 8 else 0) + (if c4 then 16 else 0) + (if c5 then 32 else 0) +
                 (if c6 then 64 else 0)).testBit j.val =
                match j with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | 6 => c6 := by decide
            have hInst := h7 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) l
            have hRes : ((if c 0 then 1 else 0) + (if c 1 then 2 else 0) + (if c 2 then 4 else 0) +
                (if c 3 then 8 else 0) + (if c 4 then 16 else 0) + (if c 5 then 32 else 0) +
                (if c 6 then 64 else 0)).testBit l.val = c l := by
              rw [hInst]; fin_cases l <;> rfl
            rw [hEq, hSum7, hRes]
            simp [c, hB]
          rw [hx0]; rfl
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      by_cases hk : k < 7
      · exact hZeroL ⟨k, hk⟩
      · have hx0 : xMask.testBit k = false :=
          testBit_eq_false_of_lt_two_pow (n := 7) hxLt (by omega)
        rw [hx0]; rfl
    unfold w6ScopeMatch2 at hOk
    have hAll := allPow2_sound_local _ 7 0 hOk xMask (Nat.zero_le _) hxLt
    simp only [hxZero, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hAll
    rw [hAll]
  · intro hEq
    have hx := congrFun hEq emptyLegAssign
    unfold evalFullTNK at hx
    have hB63 : boundaryLegs w6Inc (maskToFinset6 63) = ∅ := by
      rw [maskToFinset6_63, boundaryLegs_univ]
    have hEv : ∀ (f : Fin 6 → (Fin 7 → Fin 2) → Int)
        (hL : ∀ e w₁ w₂, (∀ l ∈ w6Inc e, w₁ l = w₂ l) → f e w₁ = f e w₂),
        evalSubTNK (Dom := fun _ : Fin 7 => Fin 2) w6Inc
          (fun e y => (f e (fun l => if h : l ∈ w6Inc e then y ⟨l, h⟩ else 0) : K))
          Finset.univ ∅ emptyLegAssign = ((w6EvalInt2 f 63 0 : Int) : K) := by
      intro f hL
      rw [evalSubTNK_congr_set w6Inc _ maskToFinset6_63.symm hB63.symm]
      let x0 : LegAssign (fun _ : Fin 7 => Fin 2) (boundaryLegs w6Inc (maskToFinset6 63)) :=
        castLeg hB63.symm emptyLegAssign
      have hz := w6EvalInt2_eq_evalSubTNK (K := K) f hL 63 x0
      have h0s : (∑ l : ↥(boundaryLegs w6Inc (maskToFinset6 63)),
          if (x0 l).val = 1 then 1 <<< l.val.val else 0) = 0 := by
        apply Finset.sum_eq_zero; intro ⟨l, hl⟩ _; rw [hB63] at hl; exact False.elim (Finset.notMem_empty l hl)
      simpa only [h0s] using hz
    rw [hEv f₀ hLoc₀, hEv f₁ hLoc₁] at hx
    exact hSep hx

/-- Explicit `Fin 2` integer witness tensors for `16588`, `20582`, and the 9-scope unanchored family. -/
def w15Wit16588 (world : Bool) (e : Fin 6) (w : Fin 7 → Fin 2) : Int :=
  match e with
  | 0 => (if world then w15Hub16588_1 else w15Hub16588_0).getD
           ((w 2).val * 8 + (w 0).val * 4 + (w 6).val * 2 + (w 3).val) 0
  | 1 => if w 0 == (if world then 1 else 0) && w 1 == 0 then 1 else 0
  | 2 => if w 1 == 0 && w 2 == (if world then 1 else 0) then 1 else 0
  | 3 => if w 3 == (if world then 1 else 0) && w 4 == 0 then 1 else 0
  | 4 => if w 4 == 0 && w 5 == 0 then (if world then 2 else 1) else 0
  | 5 => if w 5 == 0 && w 6 == (if world then 1 else 0) then 1 else 0

def w15Wit20582 (world : Bool) (e : Fin 6) (w : Fin 7 → Fin 2) : Int :=
  match e with
  | 0 => (if world then w15Hub20582_1 else w15Hub20582_0).getD
           ((w 2).val * 8 + (w 0).val * 4 + (w 6).val * 2 + (w 3).val) 0
  | 1 => if w 0 == (if world then 1 else 0) && w 1 == 0 then 1 else 0
  | 2 => if w 1 == 0 && w 2 == (if world then 1 else 0) then 1 else 0
  | 3 => (if world then w15U20582_1 else w15U20582_0).getD ((w 3).val * 2 + (w 4).val) 0
  | 4 => if w 4 == (if world then 1 else 0) && w 5 == 0 then 1 else 0
  | 5 => if w 5 == 0 && w 6 == (if world then 1 else 0) then 1 else 0

private lemma w15Wit16588_valid :
    ((List.finRange 15).all (fun j =>
      if (16588 : Nat).testBit j.val then w6ScopeMatch2 (w15Wit16588 false) (w15Wit16588 true) (w15ScopeMask j.val)
      else true)) &&
    (w6EvalInt2 (w15Wit16588 false) 63 0 == 2) &&
    (w6EvalInt2 (w15Wit16588 true) 63 0 == 4) = true := by decide

private lemma w15Wit20582_valid :
    ((List.finRange 15).all (fun j =>
      if (20582 : Nat).testBit j.val then w6ScopeMatch2 (w15Wit20582 false) (w15Wit20582 true) (w15ScopeMask j.val)
      else true)) &&
    (w6EvalInt2 (w15Wit20582 false) 63 0 == 2) &&
    (w6EvalInt2 (w15Wit20582 true) 63 0 == 4) = true := by decide

private lemma w15Wit16588_twinLE {K : Type} [Field K] (h2 : (2 : K) ≠ 0) :
    TwinLE K w6Inc (w15Prem6 16588) 2 := by
  have hv := w15Wit16588_valid
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  have hLoc16588 : ∀ (b : Bool) (e : Fin 6) (w₁ w₂ : Fin 7 → Fin 2),
      (∀ l ∈ w6Inc e, w₁ l = w₂ l) → w15Wit16588 b e w₁ = w15Wit16588 b e w₂ := by
    intro b e w₁ w₂ h
    fin_cases e
    · simp [w15Wit16588, h 0 (by decide), h 2 (by decide), h 3 (by decide), h 6 (by decide)]
    · simp [w15Wit16588, h 0 (by decide), h 1 (by decide)]
    · simp [w15Wit16588, h 1 (by decide), h 2 (by decide)]
    · simp [w15Wit16588, h 3 (by decide), h 4 (by decide)]
    · simp [w15Wit16588, h 4 (by decide), h 5 (by decide)]
    · simp [w15Wit16588, h 5 (by decide), h 6 (by decide)]
  apply twinLE_two_of_w6Int2 (w15Wit16588 false) (w15Wit16588 true) (hLoc16588 false) (hLoc16588 true)
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨j, hj, rfl⟩
    have hBit : (16588 : Nat).testBit j.val = true := (Finset.mem_filter.mp hj).2
    have hJ := hv.1.1 j (List.mem_finRange j)
    simp only [hBit, ↓reduceIte] at hJ
    exact ⟨w15ScopeMask j.val, rfl, hJ⟩
  · rw [hv.1.2, hv.2]
    intro hEq
    have h4 : (4 : K) = (2 : K) + (2 : K) := by norm_num
    have hEq' : (2 : K) = (4 : K) := by simpa using hEq
    rw [h4] at hEq'
    exact h2 (add_left_cancel (a := (2 : K)) (by rw [add_zero]; exact hEq')).symm

private lemma w15Wit20582_twinLE {K : Type} [Field K] (h2 : (2 : K) ≠ 0) :
    TwinLE K w6Inc (w15Prem6 20582) 2 := by
  have hv := w15Wit20582_valid
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  have hLoc20582 : ∀ (b : Bool) (e : Fin 6) (w₁ w₂ : Fin 7 → Fin 2),
      (∀ l ∈ w6Inc e, w₁ l = w₂ l) → w15Wit20582 b e w₁ = w15Wit20582 b e w₂ := by
    intro b e w₁ w₂ h
    fin_cases e
    · simp [w15Wit20582, h 0 (by decide), h 2 (by decide), h 3 (by decide), h 6 (by decide)]
    · simp [w15Wit20582, h 0 (by decide), h 1 (by decide)]
    · simp [w15Wit20582, h 1 (by decide), h 2 (by decide)]
    · simp [w15Wit20582, h 3 (by decide), h 4 (by decide)]
    · simp [w15Wit20582, h 4 (by decide), h 5 (by decide)]
    · simp [w15Wit20582, h 5 (by decide), h 6 (by decide)]
  apply twinLE_two_of_w6Int2 (w15Wit20582 false) (w15Wit20582 true) (hLoc20582 false) (hLoc20582 true)
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨j, hj, rfl⟩
    have hBit : (20582 : Nat).testBit j.val = true := (Finset.mem_filter.mp hj).2
    have hJ := hv.1.1 j (List.mem_finRange j)
    simp only [hBit, ↓reduceIte] at hJ
    exact ⟨w15ScopeMask j.val, rfl, hJ⟩
  · rw [hv.1.2, hv.2]
    intro hEq
    have h4 : (4 : K) = (2 : K) + (2 : K) := by norm_num
    have hEq' : (2 : K) = (4 : K) := by simpa using hEq
    rw [h4] at hEq'
    exact h2 (add_left_cancel (a := (2 : K)) (by rw [add_zero]; exact hEq')).symm

/-- Dimension-1 entailment over EVERY field `K` for minimal width-2 reps `16486` and `16588`. -/
private lemma w15_not_twinLE_one_16486 {K : Type} [Field K] :
    ¬ TwinLE K w6Inc (w15Prem6 16486) 1 := by
  -- 16486 has bits {1 (hxv), 2 (hxuw), 5 (hyu), 6 (hyv), 14 (hxyuv)} with coeffs [-1, 1, -1, 1, 1]
  let c : Finset (Fin 6) → ℤ := fun A =>
    if A = maskToFinset6 (w15ScopeMask 1) then -1
    else if A = maskToFinset6 (w15ScopeMask 2) then 1
    else if A = maskToFinset6 (w15ScopeMask 5) then -1
    else if A = maskToFinset6 (w15ScopeMask 6) then 1
    else if A = maskToFinset6 (w15ScopeMask 14) then 1
    else 0
  exact not_twinLE_one_of_intCombo c (by decide)

private lemma w15_not_twinLE_one_16588 {K : Type} [Field K] :
    ¬ TwinLE K w6Inc (w15Prem6 16588) 1 := by
  -- 16588 has bits {2 (hxuw), 3 (hxwv), 6 (hyv), 7 (hyuw), 14 (hxyuv)} with coeffs [-1, 1, -1, 1, 1]
  let c : Finset (Fin 6) → ℤ := fun A =>
    if A = maskToFinset6 (w15ScopeMask 2) then -1
    else if A = maskToFinset6 (w15ScopeMask 3) then 1
    else if A = maskToFinset6 (w15ScopeMask 6) then -1
    else if A = maskToFinset6 (w15ScopeMask 7) then 1
    else if A = maskToFinset6 (w15ScopeMask 14) then 1
    else 0
  exact not_twinLE_one_of_intCombo c (by decide)

/-- Every one of the 12 width-2-only menus `w15W2MenuAt i` (`i < 12`) entails at dimension 1
over EVERY field `K` and separates at dimension 2 over EVERY field `K` with `(2 : K) ≠ 0`! -/
private lemma w15W2Menu_props {i : Nat} (hi : i < 12) :
    (∀ (K : Type) [Field K], ¬ TwinLE K w6Inc (w15Prem6 (w15W2MenuAt i)) 1) ∧
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 → TwinLE K w6Inc (w15Prem6 (w15W2MenuAt i)) 2) := by
  have hSym1 : ∀ (K : Type) [Field K] (s : Fin 4) (rep : Nat),
      (w15ApplySym s.val rep &&& w15W2MenuAt i) = w15ApplySym s.val rep →
      ¬ TwinLE K w6Inc (w15Prem6 rep) 1 → ¬ TwinLE K w6Inc (w15Prem6 (w15W2MenuAt i)) 1 := by
    intro K _ s rep hSub hNo hTw
    have hSub' : w15Prem6 (w15ApplySym s.val rep) ⊆ w15Prem6 (w15W2MenuAt i) := w15Prem6_mono hSub
    have hTwSym : TwinLE K w6Inc (w15Prem6 (w15ApplySym s.val rep)) 1 := TwinLE.mono hSub' hTw
    rw [← w15Prem6_applySym s rep] at hTwSym
    exact hNo (TwinLE.iso (w6SymSite s.val) (w6SymLeg s.val) (w6Sym_inc s) hTwSym)
  have hSym2 : ∀ (K : Type) [Field K] (s : Fin 4) (rep : Nat), rep < 32768 →
      (w15W2MenuAt i &&& w15ApplySym s.val rep) = w15W2MenuAt i →
      TwinLE K w6Inc (w15Prem6 rep) 2 → TwinLE K w6Inc (w15Prem6 (w15W2MenuAt i)) 2 := by
    intro K _ s rep hrep hSub hTw
    have hPremImg : (w15Prem6 (w15ApplySym s.val rep)).image
        (fun A => A.map (w6SymSite s.val).toEmbedding) = w15Prem6 rep := by
      rw [w15Prem6_applySym, w15ApplySym_invol s rep hrep]
    exact TwinLE.mono (w15Prem6_mono hSub)
      (TwinLE.iso (w6SymSite s.val) (w6SymLeg s.val) (w6Sym_inc s) (hPremImg ▸ hTw))
  constructor
  · intro K _
    interval_cases i
    · exact hSym1 K 0 16486 (by decide) w15_not_twinLE_one_16486
    · exact hSym1 K 2 16486 (by decide) w15_not_twinLE_one_16486
    · exact hSym1 K 1 16486 (by decide) w15_not_twinLE_one_16486
    · exact hSym1 K 0 16588 (by decide) w15_not_twinLE_one_16588
    · exact hSym1 K 3 16486 (by decide) w15_not_twinLE_one_16486
    · exact hSym1 K 2 16588 (by decide) w15_not_twinLE_one_16588
    · exact hSym1 K 1 16588 (by decide) w15_not_twinLE_one_16588
    · exact hSym1 K 3 16588 (by decide) w15_not_twinLE_one_16588
    · exact hSym1 K 0 16486 (by decide) w15_not_twinLE_one_16486
    · exact hSym1 K 1 16486 (by decide) w15_not_twinLE_one_16486
    · exact hSym1 K 2 16486 (by decide) w15_not_twinLE_one_16486
    · exact hSym1 K 3 16486 (by decide) w15_not_twinLE_one_16486
  · intro K _ h2
    interval_cases i
    · exact hSym2 K 0 20582 (by omega) (by decide) (w15Wit20582_twinLE h2)
    · exact hSym2 K 2 20582 (by omega) (by decide) (w15Wit20582_twinLE h2)
    · exact hSym2 K 1 20582 (by omega) (by decide) (w15Wit20582_twinLE h2)
    · exact hSym2 K 0 16588 (by omega) (by decide) (w15Wit16588_twinLE h2)
    · exact hSym2 K 3 20582 (by omega) (by decide) (w15Wit20582_twinLE h2)
    · exact hSym2 K 2 16588 (by omega) (by decide) (w15Wit16588_twinLE h2)
    · exact hSym2 K 1 16588 (by omega) (by decide) (w15Wit16588_twinLE h2)
    · exact hSym2 K 3 16588 (by omega) (by decide) (w15Wit16588_twinLE h2)
    · exact hSym2 K 0 20582 (by omega) (by decide) (w15Wit20582_twinLE h2)
    · exact hSym2 K 1 20582 (by omega) (by decide) (w15Wit20582_twinLE h2)
    · exact hSym2 K 2 20582 (by omega) (by decide) (w15Wit20582_twinLE h2)
    · exact hSym2 K 3 20582 (by omega) (by decide) (w15Wit20582_twinLE h2)

/-! ### Part 2C — 8-Chunk Cube-Splitting Coverage of All `32,768` Menus & Headline Theorems -/

/-- Semantic 3-way classification of a 15-bit crossing menu `m < 32768`. -/
def W15Pos (m : Nat) : Prop :=
  ∀ (K : Type) [Field K], HyperTNEntailsK K (figure8Inc 3 4) (exactPremSet (figure8Inc 3 4) (wedge15Prem m))

def W15Scalar (m : Nat) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K], TwinLE K (figure8Inc 3 4) (wedge15Prem m) 1

def W15W2Only (m : Nat) : Prop :=
  (∀ (K : Type) [Field K], ¬ TwinLE K (figure8Inc 3 4) (wedge15Prem m) 1) ∧
  (∀ (K : Type) [Field K] [CharZero K], TwinLE K (figure8Inc 3 4) (wedge15Prem m) 2)

/-- Transport `w6Inc` properties to `figure8Inc 3 4` via `(w6ToFig8Site, w6ToFig8Leg)`. -/
private lemma w15Pos_of_w6 {m : Nat}
    (h : ∀ (K : Type) [Field K], HyperTNEntailsK K w6Inc (exactPremSet w6Inc (w15Prem6 m))) :
    W15Pos m :=
  fun K _ => hyperTNEntailsK_iso w6ToFig8Site w6ToFig8Leg w6ToFig8_inc (h K)

private lemma w15TwinLE_of_w6 {K : Type} [Field K] {m d : Nat}
    (h : TwinLE K w6Inc (w15Prem6 m) d) :
    TwinLE K (figure8Inc 3 4) (wedge15Prem m) d := by
  have hImg : (wedge15Prem m).image (fun A => A.map w6ToFig8Site.symm.toEmbedding) = w15Prem6 m := by
    ext B; simp only [wedge15Prem, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      convert hA using 1
      ext v; simp
    · intro hB
      refine ⟨B.map w6ToFig8Site.toEmbedding, ⟨B, hB, rfl⟩, ?_⟩
      ext v; simp
  have hIncInv : ∀ e : Fig8Site 3 4,
      (figure8Inc 3 4 e).map w6ToFig8Leg.symm.toEmbedding = w6Inc (w6ToFig8Site.symm e) := by
    intro e
    have h1 := w6ToFig8_inc (w6ToFig8Site.symm e)
    rw [w6ToFig8Site.apply_symm_apply] at h1
    rw [← h1]
    ext l; simp
  exact TwinLE.iso w6ToFig8Site.symm w6ToFig8Leg.symm hIncInv (hImg ▸ h)

private lemma w15NotTwinLE_of_w6 {K : Type} [Field K] {m d : Nat}
    (h : ¬ TwinLE K w6Inc (w15Prem6 m) d) :
    ¬ TwinLE K (figure8Inc 3 4) (wedge15Prem m) d :=
  fun hTw => h (TwinLE.iso w6ToFig8Site w6ToFig8Leg w6ToFig8_inc hTw)

/-- Mutual exclusivity of `W15Pos`, `W15Scalar`, and `W15W2Only`. -/
private lemma w15Classes_disjoint (m : Nat) :
    (W15Pos m → ¬ W15Scalar m) ∧ (W15Pos m → ¬ W15W2Only m) ∧ (W15Scalar m → ¬ W15W2Only m) := by
  refine ⟨fun hP hS => (hS ℚ).not_hyperTNEntailsK (hP ℚ),
          fun hP hW => (hW.2 ℚ).not_hyperTNEntailsK (hP ℚ),
          fun hS hW => hW.1 ℚ (hS ℚ)⟩

/-- Bit-count (popcount) of a 15-bit natural number. -/
def popcount15 (x : Nat) : Nat :=
  (List.finRange 15).foldl (fun acc j => acc + if x.testBit j.val then 1 else 0) 0

/-- Preorder cube-splitting stream verifier: returns `(rest, countP, countS, countW)` when valid. -/
def w15CheckStream : Nat → Nat → Nat → List Nat → Option (List Nat × Nat × Nat × Nat)
  | 0, _, _, _ => none
  | _ + 1, _, _, [] => none
  | fuel + 1, lo, free, c :: rest =>
    if c < 15 then
      if free.testBit c then
        let b := 1 <<< c
        match w15CheckStream fuel lo (free ^^^ b) rest with
        | none => none
        | some (r1, p1, s1, w1) =>
          match w15CheckStream fuel (lo ||| b) (free ^^^ b) r1 with
          | none => none
          | some (r2, p2, s2, w2) => some (r2, p1 + p2, s1 + s2, w1 + w2)
      else none
    else if c < 512 then
      let code := c - 16
      let ri := code / 4
      let si := code % 4
      match w15PosMaskTree.get ri with
      | none => none
      | some rm =>
        let mm := w15ApplySym si rm
        if (lo &&& mm) == mm then some (rest, 1 <<< popcount15 free, 0, 0)
        else none
    else if c < 1024 then
      let code := c - 512
      let ri := code / 4
      let si := code % 4
      match w15ScalarMaskTree.get ri with
      | none => none
      | some rm =>
        let mm := w15ApplySym si rm
        let hi := lo ||| free
        if (hi &&& mm) == hi then some (rest, 0, 1 <<< popcount15 free, 0)
        else none
    else
      let wi := c - 1024
      if (free == 0) && decide (wi < 12) && (lo == w15W2MenuAt wi) then
        some (rest, 0, 0, 1)
      else none

/-- The `Finset (Fin 32768)` of all menus in cube `(lo, free)`. -/
def w15Cube (lo free : Nat) : Finset (Fin 32768) :=
  Finset.univ.filter (fun m : Fin 32768 => (m.val &&& lo) == lo && (m.val &&& (lo ||| free)) == m.val)

private lemma w15Cube_card_pow2 (lo free : Nat)
    (hDisj : (lo &&& free) = 0) (hLo : lo < 32768) (_hFree : free < 32768) :
    (w15Cube lo free).card = 1 <<< popcount15 free := by
  -- Bijection with `Finset.powerset` of the active free bits!
  let F : Finset (Fin 15) := Finset.univ.filter (fun j : Fin 15 => free.testBit j.val)
  have hPop : popcount15 free = F.card := by
    unfold popcount15 F
    have hF : ∀ (xs : List (Fin 15)) (acc : Nat),
        xs.foldl (fun a j => a + if free.testBit j.val then 1 else 0) acc =
        acc + (xs.filter (fun j => free.testBit j.val)).length := by
      intro xs; induction xs with
      | nil => intro acc; simp
      | cons j js ih =>
        intro acc; simp only [List.foldl_cons, List.filter_cons]
        by_cases hj : free.testBit j.val = true
        · simp [hj, ih]; omega
        · simp [hj, ih]
    rw [hF, zero_add]
    have hCard : (Finset.univ.filter (fun j : Fin 15 => free.testBit j.val)).card =
        ((List.finRange 15).filter (fun j => free.testBit j.val)).length := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 15).filter _)]
      congr 1; ext j; simp
    exact hCard.symm
  rw [hPop, Nat.shiftLeft_eq, one_mul, ← Finset.card_powerset]
  refine Finset.card_bij (fun (m : Fin 32768) _ => Finset.univ.filter (fun j : Fin 15 => m.val.testBit j.val && free.testBit j.val))
    ?_ ?_ ?_
  · intro m _
    rw [Finset.mem_powerset]
    intro j hj
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hj ⊢
    exact hj.2
  · intro m₁ hm₁ m₂ hm₂ hEq
    apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 15
    · let j : Fin 15 := ⟨k, hk⟩
      have h1 := (Finset.mem_filter.mp hm₁).2
      have h2 := (Finset.mem_filter.mp hm₂).2
      simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
      by_cases hf : free.testBit j.val = true
      · have hMemIff := Finset.ext_iff.mp hEq j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, hf, and_true] at hMemIff
        cases ha : m₁.val.testBit j.val <;> cases hb : m₂.val.testBit j.val <;> simp [ha, hb] at hMemIff ⊢
      · have hff : free.testBit j.val = false := Bool.eq_false_iff.mpr hf
        by_cases hl : lo.testBit j.val = true
        · have hb1 := congrArg (fun n => n.testBit j.val) h1.1
          have hb2 := congrArg (fun n => n.testBit j.val) h2.1
          rw [Nat.testBit_and, hl, Bool.and_true] at hb1 hb2
          exact hb1.trans hb2.symm
        · have hlf : lo.testBit j.val = false := Bool.eq_false_iff.mpr hl
          have hb1 := congrArg (fun n => n.testBit j.val) h1.2
          have hb2 := congrArg (fun n => n.testBit j.val) h2.2
          rw [Nat.testBit_and, Nat.testBit_or, hlf, hff, Bool.or_false, Bool.and_false] at hb1 hb2
          exact hb1.symm.trans hb2
    · have h1 : m₁.val.testBit k = false :=
        testBit_eq_false_of_lt_two_pow (n := 15) m₁.2 (by omega)
      have h2 : m₂.val.testBit k = false :=
        testBit_eq_false_of_lt_two_pow (n := 15) m₂.2 (by omega)
      rw [h1, h2]
  · intro S hS
    rw [Finset.mem_powerset] at hS
    let sNat : Nat := (List.finRange 15).foldl
      (fun acc j => if j ∈ S then acc ||| (1 <<< j.val) else acc) 0
    let mNat : Nat := lo ||| sNat
    have hsLt : sNat < 32768 := by
      have hF : ∀ (xs : List (Fin 15)) (acc : Nat), acc < 32768 →
          xs.foldl (fun a j => if j ∈ S then a ||| (1 <<< j.val) else a) acc < 32768 := by
        intro xs; induction xs with
        | nil => intro acc h; exact h
        | cons j js ih =>
          intro acc h; simp only [List.foldl_cons]; apply ih
          split_ifs
          · exact Nat.or_lt_two_pow (n := 15) h (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) j.2)
          · exact h
      exact hF _ 0 (by omega)
    have hmLt : mNat < 32768 := Nat.or_lt_two_pow (n := 15) hLo hsLt
    have hsBit : ∀ j : Fin 15, sNat.testBit j.val = decide (j ∈ S) := by
      intro j
      have hFold : ∀ (xs : List (Fin 15)) (acc : Nat),
          (xs.foldl (fun a i => if i ∈ S then a ||| (1 <<< i.val) else a) acc).testBit j.val = true ↔
          acc.testBit j.val = true ∨ (j ∈ xs ∧ j ∈ S) := by
        intro xs; induction xs with
        | nil => intro acc; simp
        | cons i is ih =>
          intro acc; simp only [List.foldl_cons, List.mem_cons]; rw [ih]
          by_cases hi : i ∈ S
          · simp only [hi, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true]
            have hSh : (1 <<< i.val).testBit j.val = true ↔ j = i := by
              rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm, Fin.ext_iff]
            rw [hSh]; constructor
            · rintro ((h1 | rfl) | ⟨hk, h2⟩); exact Or.inl h1; exact Or.inr ⟨Or.inl rfl, hi⟩; exact Or.inr ⟨Or.inr hk, h2⟩
            · rintro (h1 | ⟨rfl | hk, h2⟩); exact Or.inl (Or.inl h1); exact Or.inl (Or.inr rfl); exact Or.inr ⟨hk, h2⟩
          · simp only [hi, ↓reduceIte]; constructor
            · rintro (h1 | ⟨hk, h2⟩); exact Or.inl h1; exact Or.inr ⟨Or.inr hk, h2⟩
            · rintro (h1 | ⟨rfl | hk, h2⟩); exact Or.inl h1; exact absurd h2 hi; exact Or.inr ⟨hk, h2⟩
      have hIff := hFold (List.finRange 15) 0
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_finRange, true_and] at hIff
      unfold sNat
      by_cases hj : j ∈ S
      · simp [hj, hIff.mpr hj]
      · simp [hj, Bool.eq_false_iff.mpr fun h => hj (hIff.mp h)]
    refine ⟨⟨mNat, hmLt⟩, ?_, ?_⟩
    · simp only [w15Cube, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq]
      constructor
      · apply Nat.eq_of_testBit_eq; intro k
        simp only [mNat, Nat.testBit_and, Nat.testBit_or]
        cases lo.testBit k <;> simp
      · apply Nat.eq_of_testBit_eq; intro k
        simp only [mNat, Nat.testBit_and, Nat.testBit_or]
        by_cases hk : k < 15
        · let j : Fin 15 := ⟨k, hk⟩
          change ((lo.testBit j.val || sNat.testBit j.val) && (lo.testBit j.val || free.testBit j.val)) =
            (lo.testBit j.val || sNat.testBit j.val)
          rw [hsBit j]
          by_cases hjS : j ∈ S
          · have hf : free.testBit j.val = true := (Finset.mem_filter.mp (hS hjS)).2
            simp [hjS, hf]
          · simp [hjS]; cases lo.testBit j.val <;> simp
        · have h1 : lo.testBit k = false :=
            testBit_eq_false_of_lt_two_pow (n := 15) hLo (by omega)
          have h2 : sNat.testBit k = false :=
            testBit_eq_false_of_lt_two_pow (n := 15) hsLt (by omega)
          simp [h1, h2]
    · ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, mNat,
        Nat.testBit_or, hsBit j]
      by_cases hjS : j ∈ S
      · have hf : free.testBit j.val = true := (Finset.mem_filter.mp (hS hjS)).2
        simp [hjS, hf]
      · simp only [hjS, decide_false, Bool.or_false, iff_false, not_and]
        intro hl hf
        have h0 := congrArg (fun n => n.testBit j.val) hDisj
        rw [Nat.testBit_and, hl, hf, Nat.zero_testBit] at h0; cases h0

private lemma w15Cube_split (lo free c : Nat) (hc : c < 15) (hFree : free.testBit c = true)
    (hDisj : (lo &&& free) = 0) :
    let b := 1 <<< c
    Disjoint (w15Cube lo (free ^^^ b)) (w15Cube (lo ||| b) (free ^^^ b)) ∧
    w15Cube lo (free ^^^ b) ∪ w15Cube (lo ||| b) (free ^^^ b) = w15Cube lo free := by
  intro b
  have hbBit : ∀ k, b.testBit k = decide (k = c) := by
    intro k; dsimp only [b]; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    by_cases h : k = c <;> simp [h, Ne.symm]
  have hLoC : lo.testBit c = false := by
    have h0 := congrArg (fun n => n.testBit c) hDisj
    rw [Nat.testBit_and, hFree, Bool.and_true, Nat.zero_testBit] at h0
    exact h0
  constructor
  · rw [Finset.disjoint_left]
    intro m hm1 hm2
    have h1 := (Finset.mem_filter.mp hm1).2
    have h2 := (Finset.mem_filter.mp hm2).2
    simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
    have hc1 := congrArg (fun n => n.testBit c) h1.2
    have hc2 := congrArg (fun n => n.testBit c) h2.1
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hLoC, hFree, hbBit,
      decide_true, Bool.xor_self, Bool.or_false, Bool.and_false, Bool.false_or, Bool.and_true] at hc1 hc2
    rw [hc2] at hc1; cases hc1
  · ext m
    simp only [Finset.mem_union, w15Cube, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine ⟨h1, ?_⟩
        apply Nat.eq_of_testBit_eq; intro k
        have hk := congrArg (fun n => n.testBit k) h2
        simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hbBit] at hk ⊢
        by_cases hkc : k = c
        · subst hkc; simp [hLoC, hFree]
        · simp [hkc] at hk ⊢; exact hk
      · constructor
        · apply Nat.eq_of_testBit_eq; intro k
          have hk := congrArg (fun n => n.testBit k) h1
          simp only [Nat.testBit_and, Nat.testBit_or, hbBit] at hk ⊢
          by_cases hkc : k = c
          · subst hkc; simp [hLoC]
          · simp [hkc] at hk ⊢; exact hk
        · apply Nat.eq_of_testBit_eq; intro k
          have hk := congrArg (fun n => n.testBit k) h2
          simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hbBit] at hk ⊢
          by_cases hkc : k = c
          · subst hkc; simp [hLoC, hFree] at hk ⊢
          · simp [hkc] at hk ⊢; exact hk
    · rintro ⟨h1, h2⟩
      by_cases hmc : m.val.testBit c = true
      · right
        constructor
        · apply Nat.eq_of_testBit_eq; intro k
          have hk := congrArg (fun n => n.testBit k) h1
          simp only [Nat.testBit_and, Nat.testBit_or, hbBit] at hk ⊢
          by_cases hkc : k = c
          · subst hkc; simp [hmc]
          · simp [hkc] at hk ⊢; exact hk
        · apply Nat.eq_of_testBit_eq; intro k
          have hk := congrArg (fun n => n.testBit k) h2
          simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hbBit] at hk ⊢
          by_cases hkc : k = c
          · subst hkc; simp [hmc]
          · simp [hkc] at hk ⊢; exact hk
      · have hmcf : m.val.testBit c = false := Bool.eq_false_iff.mpr hmc
        left
        refine ⟨h1, ?_⟩
        apply Nat.eq_of_testBit_eq; intro k
        have hk := congrArg (fun n => n.testBit k) h2
        simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hbBit] at hk ⊢
        by_cases hkc : k = c
        · subst hkc; simp [hmcf, hLoC, hFree]
        · simp [hkc] at hk ⊢; exact hk

/-- **Master Soundness Theorem for `w15CheckStream`:**
A passing cube-splitting stream simultaneously certifies the 3-way semantic classification of
EVERY menu in `w15Cube lo free` AND computes its exact `(entail, scalar, width2)` counts! -/
private theorem w15CheckStream_sound :
    ∀ (fuel lo free : Nat) (st rest : List Nat) (cP cS cW : Nat),
      (lo &&& free) = 0 → lo < 32768 → free < 32768 →
      w15CheckStream fuel lo free st = some (rest, cP, cS, cW) →
      (∀ m ∈ w15Cube lo free, W15Pos m.val ∨ W15Scalar m.val ∨ W15W2Only m.val) ∧
      (∃ (S_P S_S S_W : Finset (Fin 32768)),
        S_P ∪ S_S ∪ S_W = w15Cube lo free ∧
        Disjoint S_P S_S ∧ Disjoint S_P S_W ∧ Disjoint S_S S_W ∧
        (∀ m ∈ S_P, W15Pos m.val) ∧ (∀ m ∈ S_S, W15Scalar m.val) ∧ (∀ m ∈ S_W, W15W2Only m.val) ∧
        S_P.card = cP ∧ S_S.card = cS ∧ S_W.card = cW) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ h; cases h
  | succ fuel ih =>
    intro lo free st rest cP cS cW hDisj hLo hFree hCheck
    cases st with
    | nil => cases hCheck
    | cons c cs =>
      unfold w15CheckStream at hCheck
      by_cases hc15 : c < 15
      · simp only [hc15, ↓reduceIte] at hCheck
        by_cases hfb : free.testBit c = true
        · simp only [hfb, ↓reduceIte] at hCheck
          let b := 1 <<< c
          cases h1 : w15CheckStream fuel lo (free ^^^ (1 <<< c)) cs with
          | none => simp only [h1] at hCheck; cases hCheck
          | some r1 =>
            rcases r1 with ⟨cs1, p1, s1, w1⟩
            simp only [h1] at hCheck
            cases h2 : w15CheckStream fuel (lo ||| (1 <<< c)) (free ^^^ (1 <<< c)) cs1 with
            | none => simp only [h2] at hCheck; cases hCheck
            | some r2 =>
              rcases r2 with ⟨cs2, p2, s2, w2⟩
              simp only [h2, Option.some.injEq, Prod.mk.injEq] at hCheck
              rcases hCheck with ⟨rfl, rfl, rfl, rfl⟩
              have hbLt : b < 32768 := by
                dsimp only [b]; rw [Nat.shiftLeft_eq, one_mul]
                exact Nat.pow_lt_pow_right (by omega) hc15
              have hFree'Lt : (free ^^^ b) < 32768 := Nat.xor_lt_two_pow (n := 15) hFree hbLt
              have hLo'Lt : (lo ||| b) < 32768 := Nat.or_lt_two_pow (n := 15) hLo hbLt
              have hDisj1 : (lo &&& (free ^^^ b)) = 0 := by
                apply Nat.eq_of_testBit_eq; intro k
                have h0 := congrArg (fun n => n.testBit k) hDisj
                simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at h0 ⊢
                by_cases hkc : k = c
                · subst hkc
                  have hb1 : b.testBit k = true := by
                    dsimp only [b]; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_self]
                  simp [hfb, hb1]
                · have hb0 : b.testBit k = false := by
                    dsimp only [b]; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; simp [Ne.symm hkc]
                  rw [hb0, Bool.xor_false]; exact h0
              have hDisj2 : ((lo ||| b) &&& (free ^^^ b)) = 0 := by
                apply Nat.eq_of_testBit_eq; intro k
                have h0 := congrArg (fun n => n.testBit k) hDisj
                simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.zero_testBit] at h0 ⊢
                have hbB : b.testBit k = decide (k = c) := by
                  dsimp only [b]; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
                  by_cases h : k = c <;> simp [h, Ne.symm]
                rw [hbB]
                by_cases hkc : k = c
                · subst hkc; simp [hfb]
                · simp only [hkc, decide_false, Bool.or_false, Bool.xor_false]; exact h0
              rcases ih lo (free ^^^ b) cs cs1 p1 s1 w1 hDisj1 hLo hFree'Lt h1 with
                ⟨hCov1, P1, S1, W1, hU1, hPS1, hPW1, hSW1, hp1, hs1, hw1, hcP1, hcS1, hcW1⟩
              rcases ih (lo ||| b) (free ^^^ b) cs1 cs2 p2 s2 w2 hDisj2 hLo'Lt hFree'Lt h2 with
                ⟨hCov2, P2, S2, W2, hU2, hPS2, hPW2, hSW2, hp2, hs2, hw2, hcP2, hcS2, hcW2⟩
              rcases w15Cube_split lo free c hc15 hfb hDisj with ⟨hDisjC, hUnionC⟩
              have hP12 : Disjoint P1 P2 := hDisjC.mono
                (hU1 ▸ Finset.subset_union_left.trans Finset.subset_union_left)
                (hU2 ▸ Finset.subset_union_left.trans Finset.subset_union_left)
              have hS12 : Disjoint S1 S2 := hDisjC.mono
                (hU1 ▸ Finset.subset_union_right.trans Finset.subset_union_left)
                (hU2 ▸ Finset.subset_union_right.trans Finset.subset_union_left)
              have hW12 : Disjoint W1 W2 := hDisjC.mono
                (hU1 ▸ Finset.subset_union_right)
                (hU2 ▸ Finset.subset_union_right)
              refine ⟨fun m hm => ?_, P1 ∪ P2, S1 ∪ S2, W1 ∪ W2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [← hUnionC] at hm
                rcases Finset.mem_union.mp hm with hm1 | hm2
                · exact hCov1 m hm1
                · exact hCov2 m hm2
              · rw [← hUnionC, ← hU1, ← hU2]; ext x; simp only [Finset.mem_union]; tauto
              · exact Finset.disjoint_union_left.mpr
                  ⟨Finset.disjoint_union_right.mpr ⟨hPS1, hDisjC.mono
                    (hU1 ▸ Finset.subset_union_left.trans Finset.subset_union_left)
                    (hU2 ▸ Finset.subset_union_right.trans Finset.subset_union_left)⟩,
                   Finset.disjoint_union_right.mpr ⟨hDisjC.symm.mono
                    (hU2 ▸ Finset.subset_union_left.trans Finset.subset_union_left)
                    (hU1 ▸ Finset.subset_union_right.trans Finset.subset_union_left), hPS2⟩⟩
              · exact Finset.disjoint_union_left.mpr
                  ⟨Finset.disjoint_union_right.mpr ⟨hPW1, hDisjC.mono
                    (hU1 ▸ Finset.subset_union_left.trans Finset.subset_union_left)
                    (hU2 ▸ Finset.subset_union_right)⟩,
                   Finset.disjoint_union_right.mpr ⟨hDisjC.symm.mono
                    (hU2 ▸ Finset.subset_union_left.trans Finset.subset_union_left)
                    (hU1 ▸ Finset.subset_union_right), hPW2⟩⟩
              · exact Finset.disjoint_union_left.mpr
                  ⟨Finset.disjoint_union_right.mpr ⟨hSW1, hDisjC.mono
                    (hU1 ▸ Finset.subset_union_right.trans Finset.subset_union_left)
                    (hU2 ▸ Finset.subset_union_right)⟩,
                   Finset.disjoint_union_right.mpr ⟨hDisjC.symm.mono
                    (hU2 ▸ Finset.subset_union_right.trans Finset.subset_union_left)
                    (hU1 ▸ Finset.subset_union_right), hSW2⟩⟩
              · intro m hm; rcases Finset.mem_union.mp hm with h | h; exact hp1 m h; exact hp2 m h
              · intro m hm; rcases Finset.mem_union.mp hm with h | h; exact hs1 m h; exact hs2 m h
              · intro m hm; rcases Finset.mem_union.mp hm with h | h; exact hw1 m h; exact hw2 m h
              · rw [Finset.card_union_of_disjoint hP12, hcP1, hcP2]
              · rw [Finset.card_union_of_disjoint hS12, hcS1, hcS2]
              · rw [Finset.card_union_of_disjoint hW12, hcW1, hcW2]
        · simp only [hfb, Bool.false_eq_true, ↓reduceIte] at hCheck; cases hCheck
      · simp only [hc15, ↓reduceIte] at hCheck
        by_cases hc512 : c < 512
        · simp only [hc512, ↓reduceIte] at hCheck
          cases hGet : w15PosMaskTree.get ((c - 16) / 4) with
          | none => simp only [hGet] at hCheck; cases hCheck
          | some rm =>
            simp only [hGet] at hCheck
            let si : Fin 4 := ⟨(c - 16) % 4, Nat.mod_lt _ (by omega)⟩
            let mm := w15ApplySym si.val rm
            change (if ((lo &&& mm) == mm) = true then some (cs, 1 <<< popcount15 free, 0, 0) else none) =
              some (rest, cP, cS, cW) at hCheck
            by_cases hSub : ((lo &&& mm) == mm) = true
            · simp only [hSub, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hCheck
              rcases hCheck with ⟨rfl, rfl, rfl, rfl⟩
              have hSubEq : (lo &&& mm) = mm := beq_iff_eq.mp hSub
              have hPosAll : ∀ m ∈ w15Cube lo free, W15Pos m.val := by
                intro m hm
                have hM1 : (m.val &&& lo) = lo := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp (Finset.mem_filter.mp hm).2).1
                have hMM : (mm &&& m.val) = mm := by
                  calc (mm &&& m.val) = ((lo &&& mm) &&& m.val) := by rw [hSubEq]
                    _ = (mm &&& (m.val &&& lo)) := by rw [Nat.and_comm lo mm, Nat.and_assoc, Nat.and_comm lo m.val]
                    _ = (mm &&& lo) := by rw [hM1]
                    _ = (lo &&& mm) := Nat.and_comm _ _
                    _ = mm := hSubEq
                apply w15Pos_of_w6
                intro K _
                have hEntRep := w15PosMaskTree_get_entails (K := K) hGet
                have hEntSym : HyperTNEntailsK K w6Inc (exactPremSet w6Inc (w15Prem6 mm)) := by
                  rw [← w15Prem6_applySym si rm]
                  exact hyperTNEntailsK_iso (w6SymSite si.val) (w6SymLeg si.val) (w6Sym_inc si) hEntRep
                exact hyperTNEntailsK_mono (w15Prem6_mono hMM) hEntSym
              refine ⟨fun m hm => Or.inl (hPosAll m hm), w15Cube lo free, ∅, ∅,
                by simp, by simp, by simp, by simp, hPosAll, by simp, by simp,
                w15Cube_card_pow2 lo free hDisj hLo hFree, rfl, rfl⟩
            · simp only [hSub] at hCheck; cases hCheck
        · simp only [hc512, ↓reduceIte] at hCheck
          by_cases hc1024 : c < 1024
          · simp only [hc1024, ↓reduceIte] at hCheck
            cases hGet : w15ScalarMaskTree.get ((c - 512) / 4) with
            | none => simp only [hGet] at hCheck; cases hCheck
            | some rm =>
              simp only [hGet] at hCheck
              let si : Fin 4 := ⟨(c - 512) % 4, Nat.mod_lt _ (by omega)⟩
              let mm := w15ApplySym si.val rm
              change (if (((lo ||| free) &&& mm) == (lo ||| free)) = true then
                some (cs, 0, 1 <<< popcount15 free, 0) else none) = some (rest, cP, cS, cW) at hCheck
              by_cases hSub : (((lo ||| free) &&& mm) == (lo ||| free)) = true
              · simp only [hSub, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hCheck
                rcases hCheck with ⟨rfl, rfl, rfl, rfl⟩
                have hSubEq : ((lo ||| free) &&& mm) = (lo ||| free) := beq_iff_eq.mp hSub
                have hRmLt : rm < 32768 := by
                  have hAllLt : (List.finRange 23).all (fun i =>
                      match w15ScalarMaskTree.get i.val with
                      | some x => decide (x < 32768)
                      | none => false) = true := by decide
                  have hTreeLen : ∀ k : Nat, 23 ≤ k → w15ScalarMaskTree.get k = none :=
                    btree_get_none_of_ge w15ScalarMaskTree 23 (by decide) (by decide)
                  have hlt23 : (c - 512) / 4 < 23 := by
                    by_contra hge; rw [hTreeLen _ (by omega)] at hGet; cases hGet
                  have hHit := (List.all_eq_true.mp hAllLt) ⟨(c - 512) / 4, hlt23⟩ (List.mem_finRange _)
                  simp only [hGet, decide_eq_true_eq] at hHit
                  exact hHit
                have hScAll : ∀ m ∈ w15Cube lo free, W15Scalar m.val := by
                  intro m hm
                  have hM2 : (m.val &&& (lo ||| free)) = m.val :=
                    beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp (Finset.mem_filter.mp hm).2).2
                  have hMM : (m.val &&& mm) = m.val := by
                    calc (m.val &&& mm) = ((m.val &&& (lo ||| free)) &&& mm) := by rw [hM2]
                      _ = (m.val &&& ((lo ||| free) &&& mm)) := Nat.and_assoc _ _ _
                      _ = (m.val &&& (lo ||| free)) := by rw [hSubEq]
                      _ = m.val := hM2
                  intro K _ _
                  have hTwRep := w15ScalarMaskTree_get_twinLE (K := K) hGet
                  have hPremImg : (w15Prem6 mm).image (fun A => A.map (w6SymSite si.val).toEmbedding) = w15Prem6 rm := by
                    rw [w15Prem6_applySym, w15ApplySym_invol si rm hRmLt]
                  have hTwSym : TwinLE K w6Inc (w15Prem6 mm) 1 :=
                    TwinLE.iso (w6SymSite si.val) (w6SymLeg si.val) (w6Sym_inc si) (by rw [hPremImg]; exact hTwRep)
                  exact w15TwinLE_of_w6 (TwinLE.mono (w15Prem6_mono hMM) hTwSym)
                refine ⟨fun m hm => Or.inr (Or.inl (hScAll m hm)), ∅, w15Cube lo free, ∅,
                  by simp, by simp, by simp, by simp, by simp, hScAll, by simp,
                  rfl, w15Cube_card_pow2 lo free hDisj hLo hFree, rfl⟩
              · simp only [hSub] at hCheck; cases hCheck
          · simp only [hc1024, ↓reduceIte] at hCheck
            change (if ((free == 0) && decide (c - 1024 < 12) && (lo == w15W2MenuAt (c - 1024))) = true then
              some (cs, 0, 0, 1) else none) = some (rest, cP, cS, cW) at hCheck
            by_cases hW : ((free == 0) && decide (c - 1024 < 12) && (lo == w15W2MenuAt (c - 1024))) = true
            · simp only [hW, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hCheck
              rcases hCheck with ⟨rfl, rfl, rfl, rfl⟩
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hW
              rcases hW with ⟨⟨hFree0, hwi⟩, hLoEq⟩
              have hCubeSing : w15Cube lo free = {⟨lo, hLo⟩} := by
                rw [hFree0]
                ext m
                simp only [w15Cube, Finset.mem_filter, Finset.mem_univ, true_and,
                  Bool.and_eq_true, beq_iff_eq, Nat.or_zero, Finset.mem_singleton, Fin.ext_iff]
                exact ⟨fun ⟨h1, h2⟩ => h2.symm.trans h1, fun h => by subst h; exact ⟨Nat.and_self _, Nat.and_self _⟩⟩
              have hW2Prop : W15W2Only lo := by
                rw [hLoEq]
                rcases w15W2Menu_props hwi with ⟨hNo1, hYes2⟩
                exact ⟨fun K _ => w15NotTwinLE_of_w6 (hNo1 K),
                       fun K _ _ => w15TwinLE_of_w6 (hYes2 K (by norm_num))⟩
              refine ⟨fun m hm => by
                rw [hCubeSing, Finset.mem_singleton] at hm; subst hm; exact Or.inr (Or.inr hW2Prop),
                ∅, ∅, w15Cube lo free,
                by simp, by simp, by simp, by simp, by simp, by simp,
                fun m hm => by rw [hCubeSing, Finset.mem_singleton] at hm; subst hm; exact hW2Prop,
                rfl, rfl, by rw [hCubeSing, Finset.card_singleton]⟩
            · simp only [hW] at hCheck; cases hCheck

-- Independent kernel verification of all 8 chunks (`by decide`, < 0.1s each!)
private lemma w15Chunk0_ok : w15CheckStream 1000 (0 <<< 12) 4095 w15CoverChunk0 = some ([], 1685, 2411, 0) := by decide
private lemma w15Chunk1_ok : w15CheckStream 1000 (1 <<< 12) 4095 w15CoverChunk1 = some ([], 2677, 1419, 0) := by decide
private lemma w15Chunk2_ok : w15CheckStream 1000 (2 <<< 12) 4095 w15CoverChunk2 = some ([], 2677, 1419, 0) := by decide
private lemma w15Chunk3_ok : w15CheckStream 1000 (3 <<< 12) 4095 w15CoverChunk3 = some ([], 2883, 1213, 0) := by decide
private lemma w15Chunk4_ok : w15CheckStream 1000 (4 <<< 12) 4095 w15CoverChunk4 = some ([], 3313, 775, 8) := by decide
private lemma w15Chunk5_ok : w15CheckStream 1000 (5 <<< 12) 4095 w15CoverChunk5 = some ([], 3780, 314, 2) := by decide
private lemma w15Chunk6_ok : w15CheckStream 1000 (6 <<< 12) 4095 w15CoverChunk6 = some ([], 3780, 314, 2) := by decide
private lemma w15Chunk7_ok : w15CheckStream 1000 (7 <<< 12) 4095 w15CoverChunk7 = some ([], 3975, 121, 0) := by decide

private lemma w15_all32768_partition :
    (∀ m : Fin 32768, W15Pos m.val ∨ W15Scalar m.val ∨ W15W2Only m.val) ∧
    (∃ (S_P S_S S_W : Finset (Fin 32768)),
      S_P ∪ S_S ∪ S_W = Finset.univ ∧
      Disjoint S_P S_S ∧ Disjoint S_P S_W ∧ Disjoint S_S S_W ∧
      (∀ m ∈ S_P, W15Pos m.val) ∧ (∀ m ∈ S_S, W15Scalar m.val) ∧ (∀ m ∈ S_W, W15W2Only m.val) ∧
      S_P.card = 24770 ∧ S_S.card = 7986 ∧ S_W.card = 12) := by
  -- Helper: top-3-bit partition of `Fin 32768` into `w15Cube (t <<< 12) 4095` for `t : Fin 8`
  have hTopMem : ∀ (m : Fin 32768) (t : Fin 8),
      m ∈ w15Cube (t.val <<< 12) 4095 ↔ m.val >>> 12 = t.val := by
    intro m t
    simp only [w15Cube, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨h1, h2⟩
      apply Nat.eq_of_testBit_eq; intro k
      have hk1 := congrArg (fun n => n.testBit (12 + k)) h1
      have hk2 := congrArg (fun n => n.testBit (12 + k)) h2
      have h4095 : (4095 : Nat).testBit (12 + k) = false :=
        testBit_eq_false_of_lt_two_pow (x := 4095) (n := 12) (by decide) (by omega)
      have hSh : (t.val <<< 12).testBit (12 + k) = t.val.testBit k := by
        rw [Nat.testBit_shiftLeft]; simp [show 12 ≤ 12 + k by omega]
      simp only [Nat.testBit_and, Nat.testBit_or, h4095, hSh, Bool.or_false] at hk1 hk2
      rw [Nat.testBit_shiftRight]
      cases hm : m.val.testBit (12 + k) <;> cases ht : t.val.testBit k <;> simp [hm, ht] at hk1 hk2 ⊢
    · intro hEq
      have hBit : ∀ k, m.val.testBit (12 + k) = t.val.testBit k := fun k => by
        rw [← Nat.testBit_shiftRight, hEq]
      constructor
      · apply Nat.eq_of_testBit_eq; intro k
        simp only [Nat.testBit_and, Nat.testBit_shiftLeft]
        by_cases hk : 12 ≤ k
        · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
          simp only [hk, decide_true, Nat.add_sub_cancel_left, Bool.true_and, hBit r, Bool.and_self]
        · simp [hk]
      · apply Nat.eq_of_testBit_eq; intro k
        simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
        by_cases hk : 12 ≤ k
        · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
          have h4095 : (4095 : Nat).testBit (12 + r) = false :=
            testBit_eq_false_of_lt_two_pow (x := 4095) (n := 12) (by decide) (by omega)
          simp only [hk, decide_true, Nat.add_sub_cancel_left, Bool.true_and, h4095, Bool.or_false,
            hBit r, Bool.and_self]
        · have h4095 : (4095 : Nat).testBit k = true := by
            have hk12 : k < 12 := by omega
            have : ∀ j : Fin 12, (4095 : Nat).testBit j.val = true := by decide
            exact this ⟨k, hk12⟩
          simp [h4095]
  have hChunk : ∀ t : Fin 8,
      ∃ (p s w : Nat) (SP SS SW : Finset (Fin 32768)),
        p = (match t with | 0 => 1685 | 1 => 2677 | 2 => 2677 | 3 => 2883 | 4 => 3313 | 5 => 3780 | 6 => 3780 | 7 => 3975) ∧
        s = (match t with | 0 => 2411 | 1 => 1419 | 2 => 1419 | 3 => 1213 | 4 => 775 | 5 => 314 | 6 => 314 | 7 => 121) ∧
        w = (match t with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 8 | 5 => 2 | 6 => 2 | 7 => 0) ∧
        SP ∪ SS ∪ SW = w15Cube (t.val <<< 12) 4095 ∧
        Disjoint SP SS ∧ Disjoint SP SW ∧ Disjoint SS SW ∧
        (∀ m ∈ SP, W15Pos m.val) ∧ (∀ m ∈ SS, W15Scalar m.val) ∧ (∀ m ∈ SW, W15W2Only m.val) ∧
        SP.card = p ∧ SS.card = s ∧ SW.card = w := by
    intro t
    fin_cases t
    · rcases (w15CheckStream_sound 1000 _ _ _ _ _ _ _ (by decide) (by decide) (by decide) w15Chunk0_ok).2 with ⟨a, b, c, h⟩; exact ⟨_, _, _, a, b, c, rfl, rfl, rfl, h⟩
    · rcases (w15CheckStream_sound 1000 _ _ _ _ _ _ _ (by decide) (by decide) (by decide) w15Chunk1_ok).2 with ⟨a, b, c, h⟩; exact ⟨_, _, _, a, b, c, rfl, rfl, rfl, h⟩
    · rcases (w15CheckStream_sound 1000 _ _ _ _ _ _ _ (by decide) (by decide) (by decide) w15Chunk2_ok).2 with ⟨a, b, c, h⟩; exact ⟨_, _, _, a, b, c, rfl, rfl, rfl, h⟩
    · rcases (w15CheckStream_sound 1000 _ _ _ _ _ _ _ (by decide) (by decide) (by decide) w15Chunk3_ok).2 with ⟨a, b, c, h⟩; exact ⟨_, _, _, a, b, c, rfl, rfl, rfl, h⟩
    · rcases (w15CheckStream_sound 1000 _ _ _ _ _ _ _ (by decide) (by decide) (by decide) w15Chunk4_ok).2 with ⟨a, b, c, h⟩; exact ⟨_, _, _, a, b, c, rfl, rfl, rfl, h⟩
    · rcases (w15CheckStream_sound 1000 _ _ _ _ _ _ _ (by decide) (by decide) (by decide) w15Chunk5_ok).2 with ⟨a, b, c, h⟩; exact ⟨_, _, _, a, b, c, rfl, rfl, rfl, h⟩
    · rcases (w15CheckStream_sound 1000 _ _ _ _ _ _ _ (by decide) (by decide) (by decide) w15Chunk6_ok).2 with ⟨a, b, c, h⟩; exact ⟨_, _, _, a, b, c, rfl, rfl, rfl, h⟩
    · rcases (w15CheckStream_sound 1000 _ _ _ _ _ _ _ (by decide) (by decide) (by decide) w15Chunk7_ok).2 with ⟨a, b, c, h⟩; exact ⟨_, _, _, a, b, c, rfl, rfl, rfl, h⟩
  choose p s w SP SS SW hpEq hsEq hwEq hU hPS hPW hSW hPos hSc hW2 hCP hCS hCW using hChunk
  have hCubeDisj : Pairwise (fun t₁ t₂ : Fin 8 => Disjoint (w15Cube (t₁.val <<< 12) 4095) (w15Cube (t₂.val <<< 12) 4095)) := by
    intro t₁ t₂ hne
    rw [Finset.disjoint_left]; intro m h1 h2
    rw [hTopMem] at h1 h2
    exact hne (Fin.ext (h1.symm.trans h2))
  have hDisjP : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 8)) : Set (Fin 8)) SP := fun t₁ _ t₂ _ hne =>
    (hCubeDisj hne).mono (hU t₁ ▸ Finset.subset_union_left.trans Finset.subset_union_left)
      (hU t₂ ▸ Finset.subset_union_left.trans Finset.subset_union_left)
  have hDisjS : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 8)) : Set (Fin 8)) SS := fun t₁ _ t₂ _ hne =>
    (hCubeDisj hne).mono (hU t₁ ▸ Finset.subset_union_right.trans Finset.subset_union_left)
      (hU t₂ ▸ Finset.subset_union_right.trans Finset.subset_union_left)
  have hDisjW : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 8)) : Set (Fin 8)) SW := fun t₁ _ t₂ _ hne =>
    (hCubeDisj hne).mono (hU t₁ ▸ Finset.subset_union_right)
      (hU t₂ ▸ Finset.subset_union_right)
  let AllP := Finset.univ.biUnion SP
  let AllS := Finset.univ.biUnion SS
  let AllW := Finset.univ.biUnion SW
  have hAllPos : ∀ m ∈ AllP, W15Pos m.val := fun m hm => by
    rcases Finset.mem_biUnion.mp hm with ⟨t, _, ht⟩; exact hPos t m ht
  have hAllSc : ∀ m ∈ AllS, W15Scalar m.val := fun m hm => by
    rcases Finset.mem_biUnion.mp hm with ⟨t, _, ht⟩; exact hSc t m ht
  have hAllW2 : ∀ m ∈ AllW, W15W2Only m.val := fun m hm => by
    rcases Finset.mem_biUnion.mp hm with ⟨t, _, ht⟩; exact hW2 t m ht
  have hAllU : AllP ∪ AllS ∪ AllW = Finset.univ := by
    ext m; simp only [Finset.mem_univ, iff_true]
    let t : Fin 8 := ⟨m.val >>> 12, by have := m.2; rw [Nat.shiftRight_eq_div_pow]; omega⟩
    have hmC : m ∈ w15Cube (t.val <<< 12) 4095 := (hTopMem m t).mpr rfl
    rw [← hU t] at hmC
    rcases Finset.mem_union.mp hmC with h1 | h3
    · rcases Finset.mem_union.mp h1 with hP | hS
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hP⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hS⟩))
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, h3⟩)
  refine ⟨fun m => ?_, AllP, AllS, AllW, hAllU, ?_, ?_, ?_, hAllPos, hAllSc, hAllW2, ?_, ?_, ?_⟩
  · have hm : m ∈ AllP ∪ AllS ∪ AllW := hAllU.symm ▸ Finset.mem_univ m
    rcases Finset.mem_union.mp hm with h1 | h3
    · rcases Finset.mem_union.mp h1 with hP | hS
      · exact Or.inl (hAllPos m hP)
      · exact Or.inr (Or.inl (hAllSc m hS))
    · exact Or.inr (Or.inr (hAllW2 m h3))
  · exact Finset.disjoint_left.mpr fun m h1 h2 => (w15Classes_disjoint m.val).1 (hAllPos m h1) (hAllSc m h2)
  · exact Finset.disjoint_left.mpr fun m h1 h2 => (w15Classes_disjoint m.val).2.1 (hAllPos m h1) (hAllW2 m h2)
  · exact Finset.disjoint_left.mpr fun m h1 h2 => (w15Classes_disjoint m.val).2.2 (hAllSc m h1) (hAllW2 m h2)
  · rw [Finset.card_biUnion (fun a _ b _ h => hDisjP (Finset.mem_univ a) (Finset.mem_univ b) h)]
    simp_rw [hCP, hpEq]; decide
  · rw [Finset.card_biUnion (fun a _ b _ h => hDisjS (Finset.mem_univ a) (Finset.mem_univ b) h)]
    simp_rw [hCS, hsEq]; decide
  · rw [Finset.card_biUnion (fun a _ b _ h => hDisjW (Finset.mem_univ a) (Finset.mem_univ b) h)]
    simp_rw [hCW, hwEq]; decide

/-- **HEADLINE THEOREM 1A (`wedge15_census_counts`):**
Complete kernel-checked classification of all `32,768` crossing menus on `C₃ ∨ C₄` (`figure8Inc 3 4`):
exactly `24,770` entail over EVERY field `K`, `7,986` separate at width `1` over `ℚ, ℝ, ℂ`, and
`12` first separate at width `2` (entailing at width `1` over EVERY field `K`, separating at width
`2` over `ℚ, ℝ, ℂ`)! -/
theorem wedge15_census_counts :
    (∃ (S_Entail S_Width1 S_Width2 : Finset (Fin 32768)),
      S_Entail ∪ S_Width1 ∪ S_Width2 = Finset.univ ∧
      Disjoint S_Entail S_Width1 ∧ Disjoint S_Entail S_Width2 ∧ Disjoint S_Width1 S_Width2 ∧
      (∀ m ∈ S_Entail, ∀ (K : Type) [Field K],
        HyperTNEntailsK K (figure8Inc 3 4) (exactPremSet (figure8Inc 3 4) (wedge15Prem m.val))) ∧
      (∀ m ∈ S_Width1, TwinLE ℚ (figure8Inc 3 4) (wedge15Prem m.val) 1 ∧
        TwinLE ℝ (figure8Inc 3 4) (wedge15Prem m.val) 1 ∧
        TwinLE ℂ (figure8Inc 3 4) (wedge15Prem m.val) 1) ∧
      (∀ m ∈ S_Width2,
        (∀ (K : Type) [Field K], ¬ TwinLE K (figure8Inc 3 4) (wedge15Prem m.val) 1) ∧
        TwinLE ℚ (figure8Inc 3 4) (wedge15Prem m.val) 2 ∧
        TwinLE ℝ (figure8Inc 3 4) (wedge15Prem m.val) 2 ∧
        TwinLE ℂ (figure8Inc 3 4) (wedge15Prem m.val) 2) ∧
      S_Entail.card = 24770 ∧ S_Width1.card = 7986 ∧ S_Width2.card = 12) := by
  rcases w15_all32768_partition.2 with ⟨SP, SS, SW, hU, hPS, hPW, hSW, hP, hS, hW, cP, cS, cW⟩
  exact ⟨SP, SS, SW, hU, hPS, hPW, hSW,
    fun m hm K _ => hP m hm K,
    fun m hm => ⟨hS m hm ℚ, hS m hm ℝ, hS m hm ℂ⟩,
    fun m hm => ⟨fun K _ => (hW m hm).1 K, (hW m hm).2 ℚ, (hW m hm).2 ℝ, (hW m hm).2 ℂ⟩,
    cP, cS, cW⟩

/-- **HEADLINE THEOREM 1B (`wedge15_cutoff_two_real`):**
Uniform width-`2` cutoff across all `32,768` crossing menus on `C₃ ∨ C₄` over `ℝ`. -/
theorem wedge15_cutoff_two_real (m : Fin 32768) :
    ¬ HyperTNEntailsK ℝ (figure8Inc 3 4) (exactPremSet (figure8Inc 3 4) (wedge15Prem m.val)) ↔
      TwinLE ℝ (figure8Inc 3 4) (wedge15Prem m.val) 2 := by
  constructor
  · intro hNot
    rcases w15_all32768_partition.1 m with hP | hS | hW
    · exact absurd (hP ℝ) hNot
    · exact TwinLE.mono_dim (by omega) (hS ℝ)
    · exact hW.2 ℝ
  · exact TwinLE.not_hyperTNEntailsK

/-- **HEADLINE THEOREM 1C (`wedge15_cutoff_two_complex`):**
Uniform width-`2` cutoff across all `32,768` crossing menus on `C₃ ∨ C₄` over `ℂ`. -/
theorem wedge15_cutoff_two_complex (m : Fin 32768) :
    ¬ HyperTNEntailsK ℂ (figure8Inc 3 4) (exactPremSet (figure8Inc 3 4) (wedge15Prem m.val)) ↔
      TwinLE ℂ (figure8Inc 3 4) (wedge15Prem m.val) 2 := by
  constructor
  · intro hNot
    rcases w15_all32768_partition.1 m with hP | hS | hW
    · exact absurd (hP ℂ) hNot
    · exact TwinLE.mono_dim (by omega) (hS ℂ)
    · exact hW.2 ℂ
  · exact TwinLE.not_hyperTNEntailsK

/-- **HEADLINE THEOREM 1D (`wedge15_sharp_two`):**
Sharpness of cutoff `2` on the `15`-scope crossing grid on `C₃ ∨ C₄`: all 3 non-scalar orbit
representatives `16486`, `16588`, and `20582` entail at width `1` over EVERY field `K` yet separate
at width `2` over `ℚ`, `ℝ`, and `ℂ`. -/
theorem wedge15_sharp_two :
    ∀ m ∈ ({16486, 16588, 20582} : Finset Nat),
      (∀ (K : Type) [Field K], ¬ TwinLE K (figure8Inc 3 4) (wedge15Prem m) 1) ∧
      TwinLE ℚ (figure8Inc 3 4) (wedge15Prem m) 2 ∧
      TwinLE ℝ (figure8Inc 3 4) (wedge15Prem m) 2 ∧
      TwinLE ℂ (figure8Inc 3 4) (wedge15Prem m) 2 := by
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · rcases w15W2Menu_props (i := 0) (by omega) with ⟨hNo1, hYes2⟩
    exact ⟨fun K _ => w15NotTwinLE_of_w6 (hNo1 K),
      w15TwinLE_of_w6 (hYes2 ℚ (by norm_num)),
      w15TwinLE_of_w6 (hYes2 ℝ (by norm_num)),
      w15TwinLE_of_w6 (hYes2 ℂ (by norm_num))⟩
  · rcases w15W2Menu_props (i := 3) (by omega) with ⟨hNo1, hYes2⟩
    exact ⟨fun K _ => w15NotTwinLE_of_w6 (hNo1 K),
      w15TwinLE_of_w6 (hYes2 ℚ (by norm_num)),
      w15TwinLE_of_w6 (hYes2 ℝ (by norm_num)),
      w15TwinLE_of_w6 (hYes2 ℂ (by norm_num))⟩
  · rcases w15W2Menu_props (i := 8) (by omega) with ⟨hNo1, hYes2⟩
    exact ⟨fun K _ => w15NotTwinLE_of_w6 (hNo1 K),
      w15TwinLE_of_w6 (hYes2 ℚ (by norm_num)),
      w15TwinLE_of_w6 (hYes2 ℝ (by norm_num)),
      w15TwinLE_of_w6 (hYes2 ℂ (by norm_num))⟩

/-! ### Part 2D — 9-Scope Unanchored `C₃ ∨ C₄` Family (`512` Submenus: `419` Width-1 + `93` Width-2) -/

/-- Premise family on `w6Inc` for a 9-bit submenu `z < 512` of the 9-scope unanchored menu. -/
def w9Prem6 (z : Nat) : Finset (Finset (Fin 6)) :=
  (Finset.univ.filter (fun j : Fin 9 => z.testBit j.val)).image
    (fun j => maskToFinset6 (w9ScopeMask j.val))

/-- Premise family on `figure8Inc 3 4` for a 9-bit submenu `z < 512`. -/
def wedge9Prem (z : Nat) : Finset (Finset (Fig8Site 3 4)) :=
  (w9Prem6 z).image (fun A => A.map w6ToFig8Site.toEmbedding)

lemma w9Prem6_mono {z₁ z₂ : Nat} (hSub : (z₁ &&& z₂) = z₁) :
    w9Prem6 z₁ ⊆ w9Prem6 z₂ := by
  intro A hA
  rcases Finset.mem_image.mp hA with ⟨j, hj, rfl⟩
  have h1 : z₁.testBit j.val = true := (Finset.mem_filter.mp hj).2
  have h2 : z₂.testBit j.val = true := by
    have hEq := congrArg (fun n => n.testBit j.val) hSub
    rw [Nat.testBit_and, h1, Bool.true_and] at hEq; exact hEq
  exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h2⟩, rfl⟩

/-- Explicit integer diagonal width-2 witness separating ALL 9 scopes simultaneously (`8 ≠ 32`). -/
def w9WitAll (world : Bool) (e : Fin 6) (w : Fin 7 → Fin 2) : Int :=
  match e with
  | 0 => if w 0 == 0 && w 2 == 0 && w 3 == w 6 then
           if world then (if w 3 == 0 then 3 else 1) else (if w 3 == 0 then 6 else -2)
         else 0
  | 1 => if w 0 == 0 && w 1 == 0 then 1 else 0
  | 2 => if w 1 == 0 && w 2 == 0 then (if world then 4 else 1) else 0
  | 3 => if w 3 == w 4 then
           if world then (if w 3 == 0 then 2 else -2) else 1
         else 0
  | 4 => if w 4 == w 5 then
           if world then (if w 4 == 0 then 1 else -1) else 2
         else 0
  | 5 => if w 5 == w 6 then 1 else 0

private lemma w9WitAll_valid :
    ((List.finRange 9).all (fun j =>
      w6ScopeMatch2 (w9WitAll false) (w9WitAll true) (w9ScopeMask j.val))) &&
    (w6EvalInt2 (w9WitAll false) 63 0 == 8) &&
    (w6EvalInt2 (w9WitAll true) 63 0 == 32) = true := by decide

private lemma w9WitAll_twinLE {K : Type} [Field K] [CharZero K] (z : Nat) :
    TwinLE K w6Inc (w9Prem6 z) 2 := by
  have hv := w9WitAll_valid
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  have hLocW9 : ∀ (b : Bool) (e : Fin 6) (w₁ w₂ : Fin 7 → Fin 2),
      (∀ l ∈ w6Inc e, w₁ l = w₂ l) → w9WitAll b e w₁ = w9WitAll b e w₂ := by
    intro b e w₁ w₂ h
    fin_cases e
    · simp [w9WitAll, h 0 (by decide), h 2 (by decide), h 3 (by decide), h 6 (by decide)]
    · simp [w9WitAll, h 0 (by decide), h 1 (by decide)]
    · simp [w9WitAll, h 1 (by decide), h 2 (by decide)]
    · simp [w9WitAll, h 3 (by decide), h 4 (by decide)]
    · simp [w9WitAll, h 4 (by decide), h 5 (by decide)]
    · simp [w9WitAll, h 5 (by decide), h 6 (by decide)]
  apply twinLE_two_of_w6Int2 (w9WitAll false) (w9WitAll true) (hLocW9 false) (hLocW9 true)
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨j, _, rfl⟩
    exact ⟨w9ScopeMask j.val, rfl, hv.1.1 j (List.mem_finRange j)⟩
  · rw [hv.1.2, hv.2]; norm_num

def w9CheckW2Cert (c : Nat × List (Nat × Int)) : Bool :=
  let (z, terms) := c
  terms.all (fun p => decide (p.1 < 9) && z.testBit p.1) &&
  (List.finRange 6).all (fun v =>
    let s := terms.foldl (fun acc p =>
      acc + if (w9ScopeMask p.1).testBit v.val then p.2 else 0) (0 : Int)
    s == 1)

def w9CheckW1Cert (c : Nat × Bool × List Int) : Bool :=
  let (z, isSign, vec) := c
  if isSign then
    let tot := (List.finRange 6).foldl (fun acc v => acc + (if w6VecAt vec v != 0 then 1 else 0)) 0
    (tot % 2 == 1) &&
    (List.finRange 9).all (fun j =>
      if z.testBit j.val then
        let sm := w9ScopeMask j.val
        let s := (List.finRange 6).foldl
          (fun acc v => acc + (if sm.testBit v.val && (w6VecAt vec v != 0) then 1 else 0)) 0
        s % 2 == 0
      else true)
  else
    let tot := (List.finRange 6).foldl (fun acc v => acc + w6VecAt vec v) 0
    (tot != 0) &&
    (List.finRange 9).all (fun j =>
      if z.testBit j.val then
        let sm := w9ScopeMask j.val
        let s := (List.finRange 6).foldl
          (fun acc v => acc + (if sm.testBit v.val then w6VecAt vec v else 0)) 0
        s == 0
      else true)

private lemma w9MinW2Certs_valid : w9MinW2Certs.all w9CheckW2Cert = true := by decide
private lemma w9MaxW1Certs_valid : w9MaxW1Certs.all w9CheckW1Cert = true := by decide

private lemma w9_all512_dichotomy :
    allPow2 (fun z =>
      let isW2 := w9MinW2Certs.any (fun c => (z &&& c.1) == c.1)
      let isW1 := w9MaxW1Certs.any (fun c => (z &&& c.1) == z)
      isW2 != isW1) 9 0 = true ∧
    countPow2 (fun z => w9MinW2Certs.any (fun c => (z &&& c.1) == c.1)) 9 0 = 93 ∧
    countPow2 (fun z => w9MaxW1Certs.any (fun c => (z &&& c.1) == z)) 9 0 = 419 := by
  decide

private lemma w9CheckW2Cert_sound {K : Type} [Field K] {c : Nat × List (Nat × Int)}
    (hOk : w9CheckW2Cert c = true) :
    ¬ TwinLE K w6Inc (w9Prem6 c.1) 1 := by
  rcases c with ⟨z, terms⟩
  simp only [w9CheckW2Cert, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hOk
  let coeff (A : Finset (Fin 6)) : Int :=
    terms.foldl (fun acc p => acc + if maskToFinset6 (w9ScopeMask p.1) = A then p.2 else 0) 0
  apply not_twinLE_one_of_intCombo coeff
  intro v
  have hSumEq : ∀ (ts : List (Nat × Int)) (init : Int),
      (∀ p ∈ ts, p.1 < 9 ∧ z.testBit p.1 = true) →
      (∑ A ∈ w9Prem6 z, if v ∈ A then
        ts.foldl (fun acc p => acc + if maskToFinset6 (w9ScopeMask p.1) = A then p.2 else 0) 0
      else 0) + init =
      ts.foldl (fun acc p => acc + if (w9ScopeMask p.1).testBit v.val then p.2 else 0) init := by
    intro ts
    induction ts with
    | nil => intro init _; simp
    | cons p ps ih =>
      intro init hp
      have hFoldShift : ∀ (A : Finset (Fin 6)),
          (p :: ps).foldl (fun acc q => acc + if maskToFinset6 (w9ScopeMask q.1) = A then q.2 else 0) 0 =
          (if maskToFinset6 (w9ScopeMask p.1) = A then p.2 else 0) +
          ps.foldl (fun acc q => acc + if maskToFinset6 (w9ScopeMask q.1) = A then q.2 else 0) 0 := by
        intro A
        have hGen : ∀ (l : List (Nat × Int)) (a b : Int),
            l.foldl (fun acc q => acc + if maskToFinset6 (w9ScopeMask q.1) = A then q.2 else 0) (a + b) =
            a + l.foldl (fun acc q => acc + if maskToFinset6 (w9ScopeMask q.1) = A then q.2 else 0) b := by
          intro l; induction l with
          | nil => intro a b; rfl
          | cons q qs ihq => intro a b; simp only [List.foldl_cons, add_assoc]; exact ihq a _
        simp only [List.foldl_cons, zero_add]
        simpa [add_zero] using hGen ps (if maskToFinset6 (w9ScopeMask p.1) = A then p.2 else 0) 0
      simp_rw [hFoldShift]
      have hSplit : (∑ A ∈ w9Prem6 z, if v ∈ A then
          (if maskToFinset6 (w9ScopeMask p.1) = A then p.2 else 0) +
          ps.foldl (fun acc q => acc + if maskToFinset6 (w9ScopeMask q.1) = A then q.2 else 0) 0 else 0) =
          (∑ A ∈ w9Prem6 z, if v ∈ A then (if maskToFinset6 (w9ScopeMask p.1) = A then p.2 else 0) else 0) +
          (∑ A ∈ w9Prem6 z, if v ∈ A then
            ps.foldl (fun acc q => acc + if maskToFinset6 (w9ScopeMask q.1) = A then q.2 else 0) 0 else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro A _; by_cases hv : v ∈ A <;> simp [hv]
      rw [hSplit]
      have hpMem : maskToFinset6 (w9ScopeMask p.1) ∈ w9Prem6 z := by
        have h1 := hp p List.mem_cons_self
        exact Finset.mem_image.mpr ⟨⟨p.1, h1.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2⟩, rfl⟩
      have hSingle : (∑ A ∈ w9Prem6 z, if v ∈ A then (if maskToFinset6 (w9ScopeMask p.1) = A then p.2 else 0) else 0) =
          if (w9ScopeMask p.1).testBit v.val then p.2 else 0 := by
        rw [Finset.sum_eq_single (maskToFinset6 (w9ScopeMask p.1))]
        · simp [maskToFinset6]
        · intro A _ hne; split_ifs with h1 h2
          · exact absurd h2.symm hne
          · rfl
          · rfl
        · intro hNot; exact absurd hpMem hNot
      rw [hSingle, List.foldl_cons]
      have hIH := ih (init + if (w9ScopeMask p.1).testBit v.val then p.2 else 0)
        (fun q hq => hp q (List.mem_cons_of_mem _ hq))
      linarith
  have h0 := hSumEq terms 0 (fun p hp => hOk.1 p hp)
  rw [add_zero] at h0
  rw [h0]
  exact hOk.2 v (List.mem_finRange v)

private lemma w9CheckW1Cert_sound {K : Type} [Field K] [CharZero K]
    {c : Nat × Bool × List Int} (hOk : w9CheckW1Cert c = true) :
    TwinLE K w6Inc (w9Prem6 c.1) 1 := by
  rcases c with ⟨z, isSign, vec⟩
  unfold w9CheckW1Cert at hOk
  cases isSign
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq,
      List.all_eq_true] at hOk
    apply twinLE_one_of_pow2Vec (w6VecAt vec)
    · intro A hA
      rcases Finset.mem_image.mp hA with ⟨j, hj, rfl⟩
      have hBit : z.testBit j.val = true := (Finset.mem_filter.mp hj).2
      have hJ := hOk.2 j (List.mem_finRange j)
      simp only [hBit, ↓reduceIte, beq_iff_eq] at hJ
      rw [foldl_finRange6_int] at hJ
      have hEq : (∑ v ∈ maskToFinset6 (w9ScopeMask j.val), w6VecAt vec v) =
          ∑ v : Fin 6, if (w9ScopeMask j.val).testBit v.val then w6VecAt vec v else 0 := by
        rw [← Finset.sum_filter]; rfl
      rw [hEq]; exact hJ
    · rw [← foldl_finRange6_int]; exact hOk.1
  · simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hOk
    apply twinLE_one_of_signVec (by norm_num : (2 : K) ≠ 0) (fun v => w6VecAt vec v != 0)
    · intro A hA
      rcases Finset.mem_image.mp hA with ⟨j, hj, rfl⟩
      have hBit : z.testBit j.val = true := (Finset.mem_filter.mp hj).2
      have hJ := hOk.2 j (List.mem_finRange j)
      simp only [hBit, ↓reduceIte, beq_iff_eq] at hJ
      rw [foldl_finRange6_nat] at hJ
      have hEq : (∑ v ∈ maskToFinset6 (w9ScopeMask j.val), if (w6VecAt vec v != 0) then (1 : ℕ) else 0) =
          ∑ v : Fin 6, if ((w9ScopeMask j.val).testBit v.val && (w6VecAt vec v != 0)) then (1 : ℕ) else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ (maskToFinset6 (w9ScopeMask j.val)))]
        · apply Finset.sum_congr rfl; intro v hv
          have hmv : (w9ScopeMask j.val).testBit v.val = true := (Finset.mem_filter.mp hv).2
          simp [hmv]
        · intro v _ hv
          have hmv : (w9ScopeMask j.val).testBit v.val = false := Bool.eq_false_iff.mpr fun ht =>
            hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ht⟩)
          simp [hmv]
      rw [hEq]; simp only [Bool.and_eq_true]; exact hJ
    · rw [← foldl_finRange6_nat]; exact hOk.1

private lemma countPow2_eq_card_filter (p : Nat → Bool) (d : Nat) :
    countPow2 p d 0 = (Finset.univ.filter (fun z : Fin (2 ^ d) => p z.val = true)).card := by
  have hGen : ∀ (k lo : Nat),
      countPow2 p k lo = ((Finset.Ico lo (lo + 2 ^ k)).filter (fun n => p n = true)).card := by
    intro k
    induction k with
    | zero =>
      intro lo
      simp only [countPow2, pow_zero, Nat.Ico_succ_singleton]
      by_cases h : p lo = true <;> simp [h, Finset.filter_singleton]
    | succ k ih =>
      intro lo
      simp only [countPow2]
      rw [ih lo, ih (lo + 2 ^ k)]
      have hSplit : Finset.Ico lo (lo + 2 ^ (k + 1)) =
          Finset.Ico lo (lo + 2 ^ k) ∪ Finset.Ico (lo + 2 ^ k) (lo + 2 ^ k + 2 ^ k) := by
        rw [Nat.pow_succ, mul_two, ← add_assoc]
        exact (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right lo (2 ^ k)) (Nat.le_add_right _ _)).symm
      rw [hSplit, Finset.filter_union, Finset.card_union_of_disjoint]
      exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)
  rw [hGen d 0, zero_add]
  refine Finset.card_bij (fun n hn => ⟨n, (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2⟩)
    (fun n hn => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hn).2⟩)
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun z hz => ⟨z.val, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, z.2⟩,
      (Finset.mem_filter.mp hz).2⟩, rfl⟩)

/-- **HEADLINE THEOREM 1E (`wedge9_unanchored_census`):**
Complete kernel-checked classification of all `512` submenus of the 9-scope unanchored `C₃ ∨ C₄`
family (`18b-wedge-unanchored.md`): EVERY submenu separates at width `≤ 2` over `ℚ, ℝ, ℂ`, with
exactly `419` separating at width `1` and `93` requiring width `2` over both `ℝ` and `ℂ`! -/
theorem wedge9_unanchored_census :
    (∀ z : Fin 512,
      TwinLE ℚ (figure8Inc 3 4) (wedge9Prem z.val) 2 ∧
      TwinLE ℝ (figure8Inc 3 4) (wedge9Prem z.val) 2 ∧
      TwinLE ℂ (figure8Inc 3 4) (wedge9Prem z.val) 2) ∧
    (∃ (S_W1 S_W2 : Finset (Fin 512)),
      S_W1 ∪ S_W2 = Finset.univ ∧ Disjoint S_W1 S_W2 ∧
      (∀ z ∈ S_W1, TwinLE ℚ (figure8Inc 3 4) (wedge9Prem z.val) 1 ∧
        TwinLE ℝ (figure8Inc 3 4) (wedge9Prem z.val) 1 ∧
        TwinLE ℂ (figure8Inc 3 4) (wedge9Prem z.val) 1) ∧
      (∀ z ∈ S_W2, ∀ (K : Type) [Field K], ¬ TwinLE K (figure8Inc 3 4) (wedge9Prem z.val) 1) ∧
      S_W1.card = 419 ∧ S_W2.card = 93) := by
  have hIsoTw : ∀ (K : Type) [Field K] (z d : Nat),
      TwinLE K w6Inc (w9Prem6 z) d → TwinLE K (figure8Inc 3 4) (wedge9Prem z) d := by
    intro K _ z d h
    have hImg : (wedge9Prem z).image (fun A => A.map w6ToFig8Site.symm.toEmbedding) = w9Prem6 z := by
      ext B; simp only [wedge9Prem, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩; convert hA using 1; ext v; simp
      · intro hB; refine ⟨B.map w6ToFig8Site.toEmbedding, ⟨B, hB, rfl⟩, ?_⟩; ext v; simp
    have hIncInv : ∀ e : Fig8Site 3 4,
        (figure8Inc 3 4 e).map w6ToFig8Leg.symm.toEmbedding = w6Inc (w6ToFig8Site.symm e) := by
      intro e; have h1 := w6ToFig8_inc (w6ToFig8Site.symm e)
      rw [w6ToFig8Site.apply_symm_apply] at h1; rw [← h1]; ext l; simp
    exact TwinLE.iso w6ToFig8Site.symm w6ToFig8Leg.symm hIncInv (hImg ▸ h)
  have hIsoNo : ∀ (K : Type) [Field K] (z d : Nat),
      ¬ TwinLE K w6Inc (w9Prem6 z) d → ¬ TwinLE K (figure8Inc 3 4) (wedge9Prem z) d :=
    fun K _ z d h hTw => h (TwinLE.iso w6ToFig8Site w6ToFig8Leg w6ToFig8_inc hTw)
  let pW1 (z : Nat) : Bool := w9MaxW1Certs.any (fun c => (z &&& c.1) == z)
  let pW2 (z : Nat) : Bool := w9MinW2Certs.any (fun c => (z &&& c.1) == c.1)
  let S1 : Finset (Fin 512) := Finset.univ.filter (fun z => pW1 z.val = true)
  let S2 : Finset (Fin 512) := Finset.univ.filter (fun z => pW2 z.val = true)
  have hAllPow2 : ∀ (p : Nat → Bool) (d lo : Nat), allPow2 p d lo = true →
      ∀ k, lo ≤ k → k < lo + 2 ^ d → p k = true := by
    intro p d
    induction d with
    | zero =>
      intro lo h k h1 h2
      have : k = lo := by simp only [pow_zero] at h2; omega
      subst this; exact h
    | succ d ih =>
      intro lo h k h1 h2
      simp only [allPow2, Bool.and_eq_true] at h
      by_cases hlt : k < lo + 2 ^ d
      · exact ih lo h.1 k h1 hlt
      · exact ih (lo + 2 ^ d) h.2 k (by omega) (by rw [Nat.pow_succ] at h2; omega)
  have hDich : ∀ z : Fin 512, pW2 z.val != pW1 z.val := fun z =>
    hAllPow2 _ 9 0 w9_all512_dichotomy.1 z.val (Nat.zero_le _) z.2
  refine ⟨fun z => ⟨hIsoTw ℚ z.val 2 (w9WitAll_twinLE z.val),
      hIsoTw ℝ z.val 2 (w9WitAll_twinLE z.val),
      hIsoTw ℂ z.val 2 (w9WitAll_twinLE z.val)⟩,
    S1, S2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext z; simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have h := hDich z; cases h1 : pW1 z.val <;> cases h2 : pW2 z.val <;> simp [h1, h2] at h ⊢
  · rw [Finset.disjoint_left]; intro z hz1 hz2
    have h1 := (Finset.mem_filter.mp hz1).2
    have h2 := (Finset.mem_filter.mp hz2).2
    have h := hDich z; simp [h1, h2] at h
  · intro z hz
    have h1 := (Finset.mem_filter.mp hz).2
    simp only [pW1, List.any_eq_true, beq_iff_eq] at h1
    rcases h1 with ⟨c, hcMem, hSub⟩
    have hValid := (List.all_eq_true.mp w9MaxW1Certs_valid) c hcMem
    exact ⟨hIsoTw ℚ z.val 1 (TwinLE.mono (w9Prem6_mono hSub) (w9CheckW1Cert_sound hValid)),
           hIsoTw ℝ z.val 1 (TwinLE.mono (w9Prem6_mono hSub) (w9CheckW1Cert_sound hValid)),
           hIsoTw ℂ z.val 1 (TwinLE.mono (w9Prem6_mono hSub) (w9CheckW1Cert_sound hValid))⟩
  · intro z hz K _
    have h2 := (Finset.mem_filter.mp hz).2
    simp only [pW2, List.any_eq_true, beq_iff_eq] at h2
    rcases h2 with ⟨c, hcMem, hSub⟩
    have hValid := (List.all_eq_true.mp w9MinW2Certs_valid) c hcMem
    have hSub' : (c.1 &&& z.val) = c.1 := by rw [Nat.and_comm]; exact hSub
    exact hIsoNo K z.val 1 (fun hTw => w9CheckW2Cert_sound hValid (TwinLE.mono (w9Prem6_mono hSub') hTw))
  · exact (countPow2_eq_card_filter pW1 9).symm.trans w9_all512_dichotomy.2.2
  · exact (countPow2_eq_card_filter pW2 9).symm.trans w9_all512_dichotomy.2.1

end WedgeCensus


/-! ==========================================================================
## Part 3 — Mixed 5-Site `Θ(2,2,2)` With Any Midpoint Singleton → Sharp Cutoff `2`
========================================================================== -/

section MixedThetaMidpoint

/-- Endpoints of `theta222Inc` (`0=L, 1=R, 2=A, 3=B, 4=C`; legs `0=(0,2), 1=(0,3), 2=(0,4), 3=(1,2), 4=(1,3), 5=(1,4)`). -/
def t222Ep1 : Fin 6 → Fin 5
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | 5 => 1

def t222Ep2 : Fin 6 → Fin 5
  | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 2 | 4 => 3 | 5 => 4

lemma theta222_isDegTwo : IsDegTwo theta222Inc t222Ep1 t222Ep2 := by
  intro l; fin_cases l <;> exact ⟨by decide, fun e => by fin_cases e <;> decide⟩

/-- Decode a 5-bit mask into `Finset (Fin 5)`. -/
def maskToFinset5 (m : Nat) : Finset (Fin 5) :=
  Finset.univ.filter (fun v : Fin 5 => m.testBit v.val)

/-- Decode a 6-bit mask into `Finset (Fin 6)`. -/
def maskToFinset6Leg (m : Nat) : Finset (Fin 6) :=
  Finset.univ.filter (fun l : Fin 6 => m.testBit l.val)

/-- Symmetry group `{id, B↔C, L↔R, both}` on `theta222Inc` fixing midpoint `2 (A)`. -/
def t222Sym4Site (s : Nat) : Fin 5 ≃ Fin 5 :=
  match s with
  | 0 => Equiv.refl _
  | 1 =>
    { toFun := fun v => match v with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3
      invFun := fun v => match v with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3
      left_inv := fun v => by fin_cases v <;> rfl
      right_inv := fun v => by fin_cases v <;> rfl }
  | 2 =>
    { toFun := fun v => match v with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 4
      invFun := fun v => match v with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 4
      left_inv := fun v => by fin_cases v <;> rfl
      right_inv := fun v => by fin_cases v <;> rfl }
  | _ =>
    { toFun := fun v => match v with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 4 | 4 => 3
      invFun := fun v => match v with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 4 | 4 => 3
      left_inv := fun v => by fin_cases v <;> rfl
      right_inv := fun v => by fin_cases v <;> rfl }

def t222Sym4Leg (s : Nat) : Fin 6 ≃ Fin 6 :=
  match s with
  | 0 => Equiv.refl _
  | 1 =>
    { toFun := fun l => match l with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 5 | 5 => 4
      invFun := fun l => match l with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 5 | 5 => 4
      left_inv := fun l => by fin_cases l <;> rfl
      right_inv := fun l => by fin_cases l <;> rfl }
  | 2 =>
    { toFun := fun l => match l with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2
      invFun := fun l => match l with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2
      left_inv := fun l => by fin_cases l <;> rfl
      right_inv := fun l => by fin_cases l <;> rfl }
  | _ =>
    { toFun := fun l => match l with | 0 => 3 | 1 => 5 | 2 => 4 | 3 => 0 | 4 => 2 | 5 => 1
      invFun := fun l => match l with | 0 => 3 | 1 => 5 | 2 => 4 | 3 => 0 | 4 => 2 | 5 => 1
      left_inv := fun l => by fin_cases l <;> rfl
      right_inv := fun l => by fin_cases l <;> rfl }

lemma t222Sym4_inc (s : Fin 4) (e : Fin 5) :
    (theta222Inc e).map (t222Sym4Leg s.val).toEmbedding = theta222Inc (t222Sym4Site s.val e) := by
  fin_cases s <;> fin_cases e <;> decide

lemma t222Sym4Site_invol (s : Fin 4) (e : Fin 5) :
    t222Sym4Site s.val (t222Sym4Site s.val e) = e := by
  fin_cases s <;> fin_cases e <;> rfl

/-- Arm swap moving `armSite i` to `armSite 0 = 2`. -/
def t222SwapArm0Site (i : Fin 3) : Fin 5 ≃ Fin 5 :=
  match i with
  | 0 => Equiv.refl _
  | 1 =>
    { toFun := fun v => match v with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4
      invFun := fun v => match v with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4
      left_inv := fun v => by fin_cases v <;> rfl
      right_inv := fun v => by fin_cases v <;> rfl }
  | 2 =>
    { toFun := fun v => match v with | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 3 | 4 => 2
      invFun := fun v => match v with | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 3 | 4 => 2
      left_inv := fun v => by fin_cases v <;> rfl
      right_inv := fun v => by fin_cases v <;> rfl }

def t222SwapArm0Leg (i : Fin 3) : Fin 6 ≃ Fin 6 :=
  match i with
  | 0 => Equiv.refl _
  | 1 =>
    { toFun := fun l => match l with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 5
      invFun := fun l => match l with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 5
      left_inv := fun l => by fin_cases l <;> rfl
      right_inv := fun l => by fin_cases l <;> rfl }
  | 2 =>
    { toFun := fun l => match l with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 5 | 4 => 4 | 5 => 3
      invFun := fun l => match l with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 5 | 4 => 4 | 5 => 3
      left_inv := fun l => by fin_cases l <;> rfl
      right_inv := fun l => by fin_cases l <;> rfl }

lemma t222SwapArm0_inc (i : Fin 3) (e : Fin 5) :
    (theta222Inc e).map (t222SwapArm0Leg i).toEmbedding = theta222Inc (t222SwapArm0Site i e) := by
  fin_cases i <;> fin_cases e <;> decide

/-- Observing midpoint `{2}` forces `T₀ 2 = T₁ 2`, and therefore any matched scope `S` implies
`insert 2 S` also matches! -/
private lemma t222_singleton2_eq {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    {T₀ T₁ : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)}
    (h2 : evalSubTNK theta222Inc T₀ {2} (boundaryLegs theta222Inc {2}) =
      evalSubTNK theta222Inc T₁ {2} (boundaryLegs theta222Inc {2})) :
    T₀ 2 = T₁ 2 := by
  funext x
  have hBdry : boundaryLegs theta222Inc ({2} : Finset (Fin 5)) = theta222Inc 2 := by decide
  have h1 := evalSubTNK_eq_of_eq_sets theta222Inc T₀ T₁ rfl hBdry.symm h2 x
  have hEv : ∀ (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)),
      evalSubTNK theta222Inc T {2} (theta222Inc 2) x = T 2 x := by
    intro T; unfold evalSubTNK
    have hEmp : ({2} : Finset (Fin 5)).biUnion theta222Inc \ theta222Inc 2 = ∅ := by simp
    let w0 : LegAssign Dom (({2} : Finset (Fin 5)).biUnion theta222Inc \ theta222Inc 2) :=
      fun ⟨l, hl⟩ => False.elim (by rw [hEmp] at hl; exact Finset.notMem_empty l hl)
    rw [Finset.sum_eq_single w0]
    · rw [Finset.prod_eq_single (⟨2, Finset.mem_singleton_self 2⟩ : ↥({2} : Finset (Fin 5)))]
      · apply congrArg (T 2); funext ⟨l, hl⟩; simp [hl]
      · intro e _ hne; exfalso; exact hne (Subtype.ext (Finset.mem_singleton.mp e.2))
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro w _ hne; exfalso; apply hne; funext ⟨l, hl⟩
      exact False.elim (by rw [hEmp] at hl; exact Finset.notMem_empty l hl)
    · intro h; exact absurd (Finset.mem_univ _) h
  rwa [hEv T₀, hEv T₁] at h1

private lemma t222_insert2_eq {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    {T₀ T₁ : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)}
    (h2 : T₀ 2 = T₁ 2) {S : Finset (Fin 5)}
    (hS : evalSubTNK theta222Inc T₀ S (boundaryLegs theta222Inc S) =
      evalSubTNK theta222Inc T₁ S (boundaryLegs theta222Inc S)) :
    evalSubTNK theta222Inc T₀ (insert 2 S) (boundaryLegs theta222Inc (insert 2 S)) =
      evalSubTNK theta222Inc T₁ (insert 2 S) (boundaryLegs theta222Inc (insert 2 S)) := by
  apply evalSubTNK_replace_subblock theta222_isDegTwo T₀ T₁ (Finset.subset_insert 2 S) _ hS
  intro e he
  rcases Finset.mem_sdiff.mp he with ⟨heIns, heNotS⟩
  rcases Finset.mem_insert.mp heIns with rfl | heS
  · exact h2
  · exact absurd heS heNotS

/-- Trivial complement lemma: if `{2} ∈ P` and `{0, 1, 3, 4} ∈ P`, then `P` entails over EVERY `K`! -/
private lemma t222_entails_of_complement {K : Type} [Field K] {P : Finset (Finset (Fin 5))}
    (h2 : ({2} : Finset (Fin 5)) ∈ P) (h30 : ({0, 1, 3, 4} : Finset (Fin 5)) ∈ P) :
    HyperTNEntailsK K theta222Inc (exactPremSet theta222Inc P) := by
  rw [hyperTNEntailsK_exactPremSet_iff]
  intro Dom _ _ T₀ T₁ hPrem
  funext x
  have hx : x = emptyLegAssign := by funext ⟨l, hl⟩; exact False.elim (Finset.notMem_empty l hl)
  subst hx
  have hE0 : evalFullTNK theta222Inc T₀ ∅ emptyLegAssign = evalColor T₀ T₁ ∅ := by
    unfold evalColor mixT; simp
  have hE1 : evalFullTNK theta222Inc T₁ ∅ emptyLegAssign = evalColor T₀ T₁ Finset.univ := by
    unfold evalColor mixT; simp
  rw [hE0, hE1]
  have hStep1 := evalColor_flip theta222_isDegTwo (B := (∅ : Finset (Fin 5))) (S := ({2} : Finset (Fin 5)))
    (Or.inl (Finset.disjoint_empty_left _)) (hPrem _ h2)
  have hStep2 := evalColor_flip theta222_isDegTwo (B := symmDiff (∅ : Finset (Fin 5)) {2}) (S := ({0, 1, 3, 4} : Finset (Fin 5)))
    (Or.inl (by decide)) (hPrem _ h30)
  have hAll : symmDiff (symmDiff (∅ : Finset (Fin 5)) {2}) {0, 1, 3, 4} = Finset.univ := by decide
  rw [hAll] at hStep2
  exact hStep1.trans hStep2

/-! ### Part 3A — Universal Inner-Inverse Arm-Collapse Reduction (`Θ(2,2,2)` → `Θ(1,2,2)`) -/

/-- Collapse a scope `S ⊆ Fin 5` on `theta222Inc` to `Finset (Fin 4)` on `theta122Inc` by
dropping midpoint `2 (A)` and shifting `{3, 4} ↦ {2, 3}`. -/
def collapseA (S : Finset (Fin 5)) : Finset (Fin 4) :=
  Finset.univ.filter (fun v : Fin 4 =>
    (match v with
     | 0 => decide ((0 : Fin 5) ∈ S)
     | 1 => decide ((1 : Fin 5) ∈ S)
     | 2 => decide ((3 : Fin 5) ∈ S)
     | 3 => decide ((4 : Fin 5) ∈ S)) = true)

/-- Projected premise family on `TCMultiPortNoGoAndTheta122.theta122Inc` when `{2} ∈ P`. -/
def projA (P : Finset (Finset (Fin 5))) : Finset (Finset (Fin 4)) :=
  (P.erase {2}).image collapseA

private lemma collapseA_proper_conn {S : Finset (Fin 5)}
    (hProp : S ≠ Finset.univ) (hConn : IsFactorConn theta222Inc S)
    (hNe2 : S ≠ {2}) (hNe30 : S ≠ {0, 1, 3, 4}) :
    collapseA S ≠ Finset.univ ∧ IsFactorConn TCMultiPortNoGoAndTheta122.theta122Inc (collapseA S) := by
  constructor
  · intro hU
    have h0 : (0 : Fin 5) ∈ S := by
      have := Finset.ext_iff.mp hU 0; simp [collapseA] at this; exact this
    have h1 : (1 : Fin 5) ∈ S := by
      have := Finset.ext_iff.mp hU 1; simp [collapseA] at this; exact this
    have h3 : (3 : Fin 5) ∈ S := by
      have := Finset.ext_iff.mp hU 2; simp [collapseA] at this; exact this
    have h4 : (4 : Fin 5) ∈ S := by
      have := Finset.ext_iff.mp hU 3; simp [collapseA] at this; exact this
    by_cases h2 : (2 : Fin 5) ∈ S
    · apply hProp; ext e; fin_cases e <;> simp [h0, h1, h2, h3, h4]
    · apply hNe30; ext e; fin_cases e <;> simp [h0, h1, h2, h3, h4]
  · -- Every vertex in `collapseA S` has a non-`2` preimage in `S`; a path in `S` passing through `2`
    -- can only enter/leave `2` via `{0, 1}`, which are directly adjacent in `theta122Inc`!
    let lift4 : Fin 4 → Fin 5 | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4
    have hMemLift : ∀ v : Fin 4, v ∈ collapseA S ↔ lift4 v ∈ S := by
      intro v; fin_cases v <;> simp [collapseA, lift4]
    have hNE : (collapseA S).Nonempty := by
      rcases hConn.1 with ⟨a, ha⟩
      by_cases ha2 : a = 2
      · subst ha2
        have hExists : ∃ b ∈ S, b ≠ 2 := by
          by_contra hNo; push Not at hNo; apply hNe2
          ext x; simp only [Finset.mem_singleton]
          exact ⟨fun hx => hNo x hx, fun hx => hx ▸ ha⟩
        rcases hExists with ⟨b, hb, hb2⟩
        fin_cases b
        · exact ⟨0, (hMemLift 0).mpr hb⟩
        · exact ⟨1, (hMemLift 1).mpr hb⟩
        · exact absurd rfl hb2
        · exact ⟨2, (hMemLift 2).mpr hb⟩
        · exact ⟨3, (hMemLift 3).mpr hb⟩
      · fin_cases a
        · exact ⟨0, (hMemLift 0).mpr ha⟩
        · exact ⟨1, (hMemLift 1).mpr ha⟩
        · exact absurd rfl ha2
        · exact ⟨2, (hMemLift 2).mpr ha⟩
        · exact ⟨3, (hMemLift 3).mpr ha⟩
    refine ⟨hNE, fun u hu v hv => ?_⟩
    have hp := hConn.2 (lift4 u) ((hMemLift u).mp hu) (lift4 v) ((hMemLift v).mp hv)
    have hPathConv : ∀ (x : Fin 5),
        Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ FactorAdj theta222Inc a b)
          (lift4 u) x →
        (∀ w : Fin 4, x = lift4 w →
          Relation.ReflTransGen (fun a b => a ∈ collapseA S ∧
            b ∈ collapseA S ∧ FactorAdj TCMultiPortNoGoAndTheta122.theta122Inc a b) u w) ∧
        (x = 2 → ∃ w : Fin 4, (w = 0 ∨ w = 1) ∧ w ∈ collapseA S ∧
          Relation.ReflTransGen (fun a b => a ∈ collapseA S ∧
            b ∈ collapseA S ∧ FactorAdj TCMultiPortNoGoAndTheta122.theta122Inc a b) u w) := by
      intro x hpx
      induction hpx with
      | refl =>
        refine ⟨fun w hw => ?_, fun h2 => by fin_cases u <;> simp [lift4] at h2⟩
        have : w = u := by fin_cases u <;> fin_cases w <;> simp [lift4] at hw ⊢
        subst this; exact .refl
      | @tail a b _ hab ih =>
        rcases hab with ⟨haA, hbA, l, hl⟩
        have hla := (Finset.mem_inter.mp hl).1
        have hlb := (Finset.mem_inter.mp hl).2
        have hAdj01 : FactorAdj TCMultiPortNoGoAndTheta122.theta122Inc 0 1 := ⟨0, by decide⟩
        have hAdj10 : FactorAdj TCMultiPortNoGoAndTheta122.theta122Inc 1 0 := ⟨0, by decide⟩
        have hAdjLift : ∀ (w₁ w₂ : Fin 4), FactorAdj theta222Inc (lift4 w₁) (lift4 w₂) →
            FactorAdj TCMultiPortNoGoAndTheta122.theta122Inc w₁ w₂ := by
          intro w₁ w₂ ⟨l', hl'⟩
          have h1 := (Finset.mem_inter.mp hl').1
          have h2 := (Finset.mem_inter.mp hl').2
          fin_cases w₁ <;> fin_cases w₂ <;> fin_cases l' <;>
            (first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
                   | exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩
                   | (simp [lift4, theta222Inc] at h1 h2))
        constructor
        · intro w hw
          by_cases ha2 : a = 2
          · rcases ih.2 ha2 with ⟨w₀, hw₀01, hw₀Mem, hReach0⟩
            have hw01 : w = 0 ∨ w = 1 := by
              subst ha2; subst hw
              fin_cases w <;> fin_cases l <;> simp [lift4, theta222Inc] at hla hlb ⊢
            have hwMem : w ∈ collapseA S := (hMemLift w).mpr (hw ▸ hbA)
            rcases hw₀01 with rfl | rfl <;> rcases hw01 with rfl | rfl
            · exact hReach0
            · exact hReach0.tail ⟨hw₀Mem, hwMem, hAdj01⟩
            · exact hReach0.tail ⟨hw₀Mem, hwMem, hAdj10⟩
            · exact hReach0
          · have haLift : ∃ w₀ : Fin 4, a = lift4 w₀ := by
              fin_cases a
              · exact ⟨0, rfl⟩
              · exact ⟨1, rfl⟩
              · exact absurd rfl ha2
              · exact ⟨2, rfl⟩
              · exact ⟨3, rfl⟩
            rcases haLift with ⟨w₀, rfl⟩
            exact (ih.1 w₀ rfl).tail ⟨(hMemLift w₀).mpr haA, (hMemLift w).mpr (hw ▸ hbA),
              hAdjLift w₀ w (hw ▸ ⟨l, hl⟩)⟩
        · intro hb2
          by_cases ha2 : a = 2
          · exact ih.2 ha2
          · have ha01 : a = 0 ∨ a = 1 := by
              subst hb2
              fin_cases a <;> fin_cases l <;> (first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl ha2 | simp [theta222Inc] at hla hlb)
            rcases ha01 with rfl | rfl
            · exact ⟨0, Or.inl rfl, (hMemLift 0).mpr haA, ih.1 0 rfl⟩
            · exact ⟨1, Or.inr rfl, (hMemLift 1).mpr haA, ih.1 1 rfl⟩
    exact (hPathConv (lift4 v) hp).1 v rfl

private def t222L0 {Dom : Fin 6 → Type} (a₀ : Dom 0) (a₁ : Dom 1) (a₂ : Dom 2) :
    LegAssign Dom (theta222Inc 0) := fun l =>
  match l with
  | ⟨0, _⟩ => a₀ | ⟨1, _⟩ => a₁ | ⟨2, _⟩ => a₂
  | ⟨3, h⟩ => absurd h (by decide) | ⟨4, h⟩ => absurd h (by decide) | ⟨5, h⟩ => absurd h (by decide)

private def t222L1 {Dom : Fin 6 → Type} (c₀ : Dom 3) (c₁ : Dom 4) (c₂ : Dom 5) :
    LegAssign Dom (theta222Inc 1) := fun l =>
  match l with
  | ⟨0, h⟩ => absurd h (by decide) | ⟨1, h⟩ => absurd h (by decide) | ⟨2, h⟩ => absurd h (by decide)
  | ⟨3, _⟩ => c₀ | ⟨4, _⟩ => c₁ | ⟨5, _⟩ => c₂

private def t222L2 {Dom : Fin 6 → Type} (a₀ : Dom 0) (c₀ : Dom 3) :
    LegAssign Dom (theta222Inc 2) := fun l =>
  match l with
  | ⟨0, _⟩ => a₀ | ⟨3, _⟩ => c₀
  | ⟨1, h⟩ => absurd h (by decide) | ⟨2, h⟩ => absurd h (by decide)
  | ⟨4, h⟩ => absurd h (by decide) | ⟨5, h⟩ => absurd h (by decide)

private def t222L3 {Dom : Fin 6 → Type} (a₁ : Dom 1) (c₁ : Dom 4) :
    LegAssign Dom (theta222Inc 3) := fun l =>
  match l with
  | ⟨1, _⟩ => a₁ | ⟨4, _⟩ => c₁
  | ⟨0, h⟩ => absurd h (by decide) | ⟨2, h⟩ => absurd h (by decide)
  | ⟨3, h⟩ => absurd h (by decide) | ⟨5, h⟩ => absurd h (by decide)

private def t222L4 {Dom : Fin 6 → Type} (a₂ : Dom 2) (c₂ : Dom 5) :
    LegAssign Dom (theta222Inc 4) := fun l =>
  match l with
  | ⟨2, _⟩ => a₂ | ⟨5, _⟩ => c₂
  | ⟨0, h⟩ => absurd h (by decide) | ⟨1, h⟩ => absurd h (by decide)
  | ⟨3, h⟩ => absurd h (by decide) | ⟨4, h⟩ => absurd h (by decide)

private def t122LegMap : Fin 5 → Fin 6
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 5

private def t122LiftA (A : Finset (Fin 4)) : Finset (Fin 5) :=
  (if (0 : Fin 4) ∈ A then {0} else ∅) ∪
  (if (1 : Fin 4) ∈ A then {1} else ∅) ∪
  (if (0 : Fin 4) ∈ A ∨ (1 : Fin 4) ∈ A then {2} else ∅) ∪
  (if (2 : Fin 4) ∈ A then {3} else ∅) ∪
  (if (3 : Fin 4) ∈ A then {4} else ∅)

private lemma mem_t122LiftA (A : Finset (Fin 4)) :
    ((0 : Fin 5) ∈ t122LiftA A ↔ (0 : Fin 4) ∈ A) ∧
    ((1 : Fin 5) ∈ t122LiftA A ↔ (1 : Fin 4) ∈ A) ∧
    ((2 : Fin 5) ∈ t122LiftA A ↔ ((0 : Fin 4) ∈ A ∨ (1 : Fin 4) ∈ A)) ∧
    ((3 : Fin 5) ∈ t122LiftA A ↔ (2 : Fin 4) ∈ A) ∧
    ((4 : Fin 5) ∈ t122LiftA A ↔ (3 : Fin 4) ∈ A) := by
  have hIteMem : ∀ (p : Prop) [Decidable p] (a b : Fin 5),
      a ∈ (if p then ({b} : Finset (Fin 5)) else ∅) ↔ p ∧ a = b := by
    intro p _ a b; by_cases hp : p <;> simp [hp]
  simp only [t122LiftA, Finset.mem_union, hIteMem]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp

private lemma t122_bdry_map (A : Finset (Fin 4)) (k : Fin 5) (hk : k ≠ 0) :
    t122LegMap k ∈ boundaryLegs theta222Inc (t122LiftA A) ↔
      k ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A := by
  have hML := mem_t122LiftA A
  rw [mem_boundaryLegs_iff theta222_isDegTwo, mem_boundaryLegs_iff theta122_isDegTwo]
  fin_cases k
  · exact absurd rfl hk
  · simp only [t122LegMap, t222Ep1, t222Ep2, theta122Ep1, theta122Ep2, hML.1, hML.2.2.2.1]
  · simp only [t122LegMap, t222Ep1, t222Ep2, theta122Ep1, theta122Ep2, hML.1, hML.2.2.2.2]
  · simp only [t122LegMap, t222Ep1, t222Ep2, theta122Ep1, theta122Ep2, hML.2.1, hML.2.2.2.1]
  · simp only [t122LegMap, t222Ep1, t222Ep2, theta122Ep1, theta122Ep2, hML.2.1, hML.2.2.2.2]

private lemma t122_int_map (A : Finset (Fin 4)) (k : Fin 5) (hk : k ≠ 0) :
    k ∈ intLegs TCMultiPortNoGoAndTheta122.theta122Inc A ↔
      t122LegMap k ∈ intLegs theta222Inc (t122LiftA A) := by
  have hML := mem_t122LiftA A
  rw [mem_intLegs_iff theta122_isDegTwo, mem_intLegs_iff theta222_isDegTwo]
  fin_cases k
  · exact absurd rfl hk
  · simp only [t122LegMap, theta122Ep1, theta122Ep2, t222Ep1, t222Ep2, hML.1, hML.2.2.2.1]
  · simp only [t122LegMap, theta122Ep1, theta122Ep2, t222Ep1, t222Ep2, hML.1, hML.2.2.2.2]
  · simp only [t122LegMap, theta122Ep1, theta122Ep2, t222Ep1, t222Ep2, hML.2.1, hML.2.2.2.1]
  · simp only [t122LegMap, theta122Ep1, theta122Ep2, t222Ep1, t222Ep2, hML.2.1, hML.2.2.2.2]

private def t122MkT {K : Type} [Field K] {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (M : Matrix (Dom 0) (Dom 3) K) (J : Matrix (Dom 3) (Dom 0) K)
    (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)) :
    ∀ e : Fin 4, HNTensorK K (fun l => Dom (t122LegMap l)) (TCMultiPortNoGoAndTheta122.theta122Inc e) :=
  fun e y =>
    match e with
    | 0 =>
      let a₀ : Dom 0 := y ⟨0, by decide⟩
      let a₁ : Dom 1 := y ⟨1, by decide⟩
      let a₂ : Dom 2 := y ⟨2, by decide⟩
      ∑ x₀ : Dom 0, ∑ x₃ : Dom 3, T 0 (t222L0 x₀ a₁ a₂) * M x₀ x₃ * J x₃ a₀
    | 1 =>
      let a₀ : Dom 0 := y ⟨0, by decide⟩
      let c₁ : Dom 4 := y ⟨3, by decide⟩
      let c₂ : Dom 5 := y ⟨4, by decide⟩
      ∑ x₃ : Dom 3, M a₀ x₃ * T 1 (t222L1 x₃ c₁ c₂)
    | 2 => T 3 (t222L3 (y ⟨1, by decide⟩) (y ⟨3, by decide⟩))
    | 3 => T 4 (t222L4 (y ⟨2, by decide⟩) (y ⟨4, by decide⟩))

private def t122X_TT {Dom : Fin 6 → Type} {A : Finset (Fin 4)}
    (h0 : (0 : Fin 4) ∈ A) (h1 : (1 : Fin 4) ∈ A)
    (x : LegAssign (fun l => Dom (t122LegMap l)) (boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A)) :
    LegAssign Dom (boundaryLegs theta222Inc (t122LiftA A)) := fun l =>
  match l with
  | ⟨0, hl⟩ => False.elim (by
      have hML := mem_t122LiftA A
      rw [mem_boundaryLegs_iff theta222_isDegTwo] at hl
      simp only [t222Ep1, t222Ep2, hML.1, hML.2.2.1, h0] at hl; tauto)
  | ⟨1, hl⟩ => x ⟨1, (t122_bdry_map A 1 (by decide)).mp hl⟩
  | ⟨2, hl⟩ => x ⟨2, (t122_bdry_map A 2 (by decide)).mp hl⟩
  | ⟨3, hl⟩ => False.elim (by
      have hML := mem_t122LiftA A
      rw [mem_boundaryLegs_iff theta222_isDegTwo] at hl
      simp only [t222Ep1, t222Ep2, hML.2.1, hML.2.2.1, h0, h1] at hl; tauto)
  | ⟨4, hl⟩ => x ⟨3, (t122_bdry_map A 3 (by decide)).mp hl⟩
  | ⟨5, hl⟩ => x ⟨4, (t122_bdry_map A 4 (by decide)).mp hl⟩

private def t122X_TF {Dom : Fin 6 → Type} {A : Finset (Fin 4)}
    (h0 : (0 : Fin 4) ∈ A)
    (x : LegAssign (fun l => Dom (t122LegMap l)) (boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A))
    (x₃ : Dom 3) :
    LegAssign Dom (boundaryLegs theta222Inc (t122LiftA A)) := fun l =>
  match l with
  | ⟨0, hl⟩ => False.elim (by
      have hML := mem_t122LiftA A
      rw [mem_boundaryLegs_iff theta222_isDegTwo] at hl
      simp only [t222Ep1, t222Ep2, hML.1, hML.2.2.1, h0] at hl; tauto)
  | ⟨1, hl⟩ => x ⟨1, (t122_bdry_map A 1 (by decide)).mp hl⟩
  | ⟨2, hl⟩ => x ⟨2, (t122_bdry_map A 2 (by decide)).mp hl⟩
  | ⟨3, _⟩ => x₃
  | ⟨4, hl⟩ => x ⟨3, (t122_bdry_map A 3 (by decide)).mp hl⟩
  | ⟨5, hl⟩ => x ⟨4, (t122_bdry_map A 4 (by decide)).mp hl⟩

private def t122X_FT {Dom : Fin 6 → Type} {A : Finset (Fin 4)}
    (h0 : (0 : Fin 4) ∉ A) (h1 : (1 : Fin 4) ∈ A)
    (x : LegAssign (fun l => Dom (t122LegMap l)) (boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A)) :
    LegAssign Dom (boundaryLegs theta222Inc (t122LiftA A)) := fun l =>
  match l with
  | ⟨0, _⟩ => x ⟨0, by rw [mem_boundaryLegs_iff theta122_isDegTwo]; exact Or.inr ⟨h0, h1⟩⟩
  | ⟨1, hl⟩ => x ⟨1, (t122_bdry_map A 1 (by decide)).mp hl⟩
  | ⟨2, hl⟩ => x ⟨2, (t122_bdry_map A 2 (by decide)).mp hl⟩
  | ⟨3, hl⟩ => False.elim (by
      have hML := mem_t122LiftA A
      rw [mem_boundaryLegs_iff theta222_isDegTwo] at hl
      simp only [t222Ep1, t222Ep2, hML.2.1, hML.2.2.1, h1] at hl; tauto)
  | ⟨4, hl⟩ => x ⟨3, (t122_bdry_map A 3 (by decide)).mp hl⟩
  | ⟨5, hl⟩ => x ⟨4, (t122_bdry_map A 4 (by decide)).mp hl⟩

private def t122X_FF {Dom : Fin 6 → Type} {A : Finset (Fin 4)}
    (h0 : (0 : Fin 4) ∉ A) (h1 : (1 : Fin 4) ∉ A)
    (x : LegAssign (fun l => Dom (t122LegMap l)) (boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A)) :
    LegAssign Dom (boundaryLegs theta222Inc (t122LiftA A)) := fun l =>
  match l with
  | ⟨0, hl⟩ => False.elim (by
      have hML := mem_t122LiftA A
      rw [mem_boundaryLegs_iff theta222_isDegTwo] at hl
      simp only [t222Ep1, t222Ep2, hML.1, hML.2.2.1, h0, h1] at hl; tauto)
  | ⟨1, hl⟩ => x ⟨1, (t122_bdry_map A 1 (by decide)).mp hl⟩
  | ⟨2, hl⟩ => x ⟨2, (t122_bdry_map A 2 (by decide)).mp hl⟩
  | ⟨3, hl⟩ => False.elim (by
      have hML := mem_t122LiftA A
      rw [mem_boundaryLegs_iff theta222_isDegTwo] at hl
      simp only [t222Ep1, t222Ep2, hML.2.1, hML.2.2.1, h0, h1] at hl; tauto)
  | ⟨4, hl⟩ => x ⟨3, (t122_bdry_map A 3 (by decide)).mp hl⟩
  | ⟨5, hl⟩ => x ⟨4, (t122_bdry_map A 4 (by decide)).mp hl⟩

private lemma t122_eval_TT {K : Type} [Field K] {Dom : Fin 6 → Type}
    [∀ l, Fintype (Dom l)]
    (M : Matrix (Dom 0) (Dom 3) K) (J : Matrix (Dom 3) (Dom 0) K)
    (hMJM : M * J * M = M)
    (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e))
    (hT2M : ∀ a₀ c₀, T 2 (t222L2 a₀ c₀) = M a₀ c₀)
    (A : Finset (Fin 4)) (h0 : (0 : Fin 4) ∈ A) (h1 : (1 : Fin 4) ∈ A)
    (x : LegAssign (fun l => Dom (t122LegMap l)) (boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A)) :
    evalSubTNK TCMultiPortNoGoAndTheta122.theta122Inc (t122MkT M J T) A
      (boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A) x =
    evalSubTNK theta222Inc T (t122LiftA A) (boundaryLegs theta222Inc (t122LiftA A))
      (t122X_TT h0 h1 x) := by
  have hML := mem_t122LiftA A
  let Dom' : Fin 5 → Type := fun l => Dom (t122LegMap l)
  let int122 := intLegs TCMultiPortNoGoAndTheta122.theta122Inc A
  let int222 := intLegs theta222Inc (t122LiftA A)
  let intRest := int122.erase 0
  have h0In : (0 : Fin 5) ∈ int122 := by rw [mem_intLegs_iff theta122_isDegTwo]; exact ⟨h0, h1⟩
  have h0In2 : (0 : Fin 6) ∈ int222 := by
    rw [mem_intLegs_iff theta222_isDegTwo]; exact ⟨hML.1.mpr h0, hML.2.2.1.mpr (Or.inl h0)⟩
  have h3In2 : (3 : Fin 6) ∈ int222 := by
    rw [mem_intLegs_iff theta222_isDegTwo]; exact ⟨hML.2.1.mpr h1, hML.2.2.1.mpr (Or.inr h1)⟩
  let legVal (wR : LegAssign Dom' intRest) (k : Fin 5) (hk0 : k ≠ 0)
      (hMem : k ∈ A.biUnion TCMultiPortNoGoAndTheta122.theta122Inc) : Dom' k :=
    if hB : k ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A then x ⟨k, hB⟩
    else wR ⟨k, Finset.mem_erase.mpr ⟨hk0, Finset.mem_sdiff.mpr ⟨hMem, hB⟩⟩⟩
  let restProd (wR : LegAssign Dom' intRest) : K :=
    (if h2 : (2 : Fin 4) ∈ A then
      T 3 (t222L3 (legVal wR 1 (by decide) (Finset.mem_biUnion.mpr ⟨2, h2, by decide⟩))
                  (legVal wR 3 (by decide) (Finset.mem_biUnion.mpr ⟨2, h2, by decide⟩)))
    else 1) *
    (if h3 : (3 : Fin 4) ∈ A then
      T 4 (t222L4 (legVal wR 2 (by decide) (Finset.mem_biUnion.mpr ⟨3, h3, by decide⟩))
                  (legVal wR 4 (by decide) (Finset.mem_biUnion.mpr ⟨3, h3, by decide⟩)))
    else 1)
  let eW122 : (LegAssign Dom' intRest × Dom 0) ≃ LegAssign Dom' int122 :=
    { toFun := fun ⟨wR, a₀⟩ l =>
        if h : l.val = 0 then h ▸ a₀ else wR ⟨l.val, Finset.mem_erase.mpr ⟨h, l.2⟩⟩
      invFun := fun w => (fun l => w ⟨l.val, (Finset.mem_erase.mp l.2).2⟩, w ⟨0, h0In⟩)
      left_inv := fun ⟨wR, a₀⟩ => Prod.ext
        (funext fun ⟨l, hl⟩ => by simp [(Finset.mem_erase.mp hl).1]) (by simp)
      right_inv := fun w => by
        funext ⟨l, hl⟩
        by_cases h : l = 0
        · subst h; simp
        · simp [h] }
  have h0NotRest : (0 : Fin 5) ∉ intRest := Finset.notMem_erase 0 int122
  have hRestSub : ∀ {k : Fin 5}, k ∈ intRest → k ∈ int122 := fun h => (Finset.mem_erase.mp h).2
  let eW222 : (LegAssign Dom' intRest × (Dom 0 × Dom 3)) ≃ LegAssign Dom int222 :=
    { toFun := fun ⟨wR, x₀, x₃⟩ l =>
        match l with
        | ⟨0, _⟩ => x₀ | ⟨3, _⟩ => x₃
        | ⟨1, hl⟩ => wR ⟨1, Finset.mem_erase.mpr ⟨by decide, (t122_int_map A 1 (by decide)).mpr hl⟩⟩
        | ⟨2, hl⟩ => wR ⟨2, Finset.mem_erase.mpr ⟨by decide, (t122_int_map A 2 (by decide)).mpr hl⟩⟩
        | ⟨4, hl⟩ => wR ⟨3, Finset.mem_erase.mpr ⟨by decide, (t122_int_map A 3 (by decide)).mpr hl⟩⟩
        | ⟨5, hl⟩ => wR ⟨4, Finset.mem_erase.mpr ⟨by decide, (t122_int_map A 4 (by decide)).mpr hl⟩⟩
      invFun := fun w =>
        (fun l =>
          if h1 : l.val = 1 then h1 ▸ w ⟨1, (t122_int_map A 1 (by decide)).mp (hRestSub (h1 ▸ l.2))⟩
          else if h2 : l.val = 2 then h2 ▸ w ⟨2, (t122_int_map A 2 (by decide)).mp (hRestSub (h2 ▸ l.2))⟩
          else if h3 : l.val = 3 then h3 ▸ w ⟨4, (t122_int_map A 3 (by decide)).mp (hRestSub (h3 ▸ l.2))⟩
          else if h4 : l.val = 4 then h4 ▸ w ⟨5, (t122_int_map A 4 (by decide)).mp (hRestSub (h4 ▸ l.2))⟩
          else absurd (show (0 : Fin 5) ∈ intRest by
            have h0 : l.val = 0 := by
              rcases l with ⟨k, _⟩
              fin_cases k
              · rfl
              · exact absurd rfl h1
              · exact absurd rfl h2
              · exact absurd rfl h3
              · exact absurd rfl h4
            exact h0 ▸ l.2) h0NotRest,
         (w ⟨0, h0In2⟩, w ⟨3, h3In2⟩))
      left_inv := fun ⟨wR, x₀, x₃⟩ => Prod.ext
        (funext fun ⟨l, hl⟩ => by fin_cases l; exact absurd hl h0NotRest; all_goals simp) rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> simp }
  change (∑ w : LegAssign Dom' int122, _) = ∑ w : LegAssign Dom int222, _
  rw [← Equiv.sum_comp eW122, Fintype.sum_prod_type, ← Equiv.sum_comp eW222, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro wR _
  rw [Fintype.sum_prod_type]
  have hProd122 : ∀ a₀ : Dom 0,
      (∏ e : ↥A, t122MkT M J T e.val (fun l =>
        if hb : l.val ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A then x ⟨l.val, hb⟩
        else eW122 (wR, a₀) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, hb⟩⟩)) =
      (∑ x₀ : Dom 0, ∑ x₃ : Dom 3,
        T 0 (t222L0 x₀ (legVal wR 1 (by decide) (Finset.mem_biUnion.mpr ⟨0, h0, by decide⟩))
                       (legVal wR 2 (by decide) (Finset.mem_biUnion.mpr ⟨0, h0, by decide⟩))) *
        M x₀ x₃ * J x₃ a₀) *
      (∑ y₃ : Dom 3, M a₀ y₃ *
        T 1 (t222L1 y₃ (legVal wR 3 (by decide) (Finset.mem_biUnion.mpr ⟨1, h1, by decide⟩))
                       (legVal wR 4 (by decide) (Finset.mem_biUnion.mpr ⟨1, h1, by decide⟩)))) *
      restProd wR := by
    intro a₀
    rw [prod_subtype_eq_prod_dite, Fin.prod_univ_four]
    have h0NB : (0 : Fin 5) ∉ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A :=
      (Finset.mem_sdiff.mp h0In).2
    have h10 : (1 : Fin 5) ≠ 0 := by decide
    have h20 : (2 : Fin 5) ≠ 0 := by decide
    have h30 : (3 : Fin 5) ≠ 0 := by decide
    have h40 : (4 : Fin 5) ≠ 0 := by decide
    simp only [h0, h1, ↓reduceDIte, t122MkT, h0NB, eW122, Equiv.coe_fn_mk, restProd, legVal,
      h10, h20, h30, h40]
    by_cases h2A : (2 : Fin 4) ∈ A <;> by_cases h3A : (3 : Fin 4) ∈ A
    · simp only [h2A, h3A, ↓reduceDIte]; ring
    · simp only [h2A, h3A, ↓reduceDIte, mul_one]
    · simp only [h2A, h3A, ↓reduceDIte, one_mul, mul_one]
    · simp only [h2A, h3A, ↓reduceDIte, mul_one]
  have hProd222 : ∀ (x₀ : Dom 0) (y₃ : Dom 3),
      (∏ e : ↥(t122LiftA A), T e.val (fun l =>
        if hb : l.val ∈ boundaryLegs theta222Inc (t122LiftA A) then t122X_TT h0 h1 x ⟨l.val, hb⟩
        else eW222 (wR, x₀, y₃) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, hb⟩⟩)) =
      T 0 (t222L0 x₀ (legVal wR 1 (by decide) (Finset.mem_biUnion.mpr ⟨0, h0, by decide⟩))
                     (legVal wR 2 (by decide) (Finset.mem_biUnion.mpr ⟨0, h0, by decide⟩))) *
      M x₀ y₃ *
      T 1 (t222L1 y₃ (legVal wR 3 (by decide) (Finset.mem_biUnion.mpr ⟨1, h1, by decide⟩))
                     (legVal wR 4 (by decide) (Finset.mem_biUnion.mpr ⟨1, h1, by decide⟩))) *
      restProd wR := by
    intro x₀ y₃
    rw [prod_subtype_eq_prod_dite, Fin.prod_univ_five]
    have h0L : (0 : Fin 5) ∈ t122LiftA A := hML.1.mpr h0
    have h1L : (1 : Fin 5) ∈ t122LiftA A := hML.2.1.mpr h1
    have h2L : (2 : Fin 5) ∈ t122LiftA A := hML.2.2.1.mpr (Or.inl h0)
    have h0NB2 : (0 : Fin 6) ∉ boundaryLegs theta222Inc (t122LiftA A) := (Finset.mem_sdiff.mp h0In2).2
    have h3NB2 : (3 : Fin 6) ∉ boundaryLegs theta222Inc (t122LiftA A) := (Finset.mem_sdiff.mp h3In2).2
    have hArg0 : (fun l : ↥(theta222Inc 0) =>
        if hb : l.val ∈ boundaryLegs theta222Inc (t122LiftA A) then t122X_TT h0 h1 x ⟨l.val, hb⟩
        else eW222 (wR, x₀, y₃) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨0, h0L, l.2⟩, hb⟩⟩) =
        t222L0 x₀ (legVal wR 1 (by decide) (Finset.mem_biUnion.mpr ⟨0, h0, by decide⟩))
                  (legVal wR 2 (by decide) (Finset.mem_biUnion.mpr ⟨0, h0, by decide⟩)) := by
      funext l
      match l with
      | ⟨0, _⟩ => simp only [h0NB2, ↓reduceDIte]; rfl
      | ⟨1, _⟩ =>
        dsimp only [t222L0, legVal]
        by_cases hb : (1 : Fin 5) ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A
        · have hb2 : (1 : Fin 6) ∈ boundaryLegs theta222Inc (t122LiftA A) := (t122_bdry_map A 1 (by decide)).mpr hb
          simp only [hb2, hb, ↓reduceDIte]; rfl
        · have hnb : (1 : Fin 6) ∉ boundaryLegs theta222Inc (t122LiftA A) := fun h => hb ((t122_bdry_map A 1 (by decide)).mp h)
          simp only [hnb, hb, ↓reduceDIte]; rfl
      | ⟨2, _⟩ =>
        dsimp only [t222L0, legVal]
        by_cases hb : (2 : Fin 5) ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A
        · have hb2 : (2 : Fin 6) ∈ boundaryLegs theta222Inc (t122LiftA A) := (t122_bdry_map A 2 (by decide)).mpr hb
          simp only [hb2, hb, ↓reduceDIte]; rfl
        · have hnb : (2 : Fin 6) ∉ boundaryLegs theta222Inc (t122LiftA A) := fun h => hb ((t122_bdry_map A 2 (by decide)).mp h)
          simp only [hnb, hb, ↓reduceDIte]; rfl
      | ⟨3, hl⟩ => exact absurd hl (by decide)
      | ⟨4, hl⟩ => exact absurd hl (by decide)
      | ⟨5, hl⟩ => exact absurd hl (by decide)
    have hArg1 : (fun l : ↥(theta222Inc 1) =>
        if hb : l.val ∈ boundaryLegs theta222Inc (t122LiftA A) then t122X_TT h0 h1 x ⟨l.val, hb⟩
        else eW222 (wR, x₀, y₃) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨1, h1L, l.2⟩, hb⟩⟩) =
        t222L1 y₃ (legVal wR 3 (by decide) (Finset.mem_biUnion.mpr ⟨1, h1, by decide⟩))
                  (legVal wR 4 (by decide) (Finset.mem_biUnion.mpr ⟨1, h1, by decide⟩)) := by
      funext l
      match l with
      | ⟨0, hl⟩ => exact absurd hl (by decide)
      | ⟨1, hl⟩ => exact absurd hl (by decide)
      | ⟨2, hl⟩ => exact absurd hl (by decide)
      | ⟨3, _⟩ => simp only [h3NB2, ↓reduceDIte]; rfl
      | ⟨4, _⟩ =>
        dsimp only [t222L1, legVal]
        by_cases hb : (3 : Fin 5) ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A
        · have hb2 : (4 : Fin 6) ∈ boundaryLegs theta222Inc (t122LiftA A) := (t122_bdry_map A 3 (by decide)).mpr hb
          simp only [hb2, hb, ↓reduceDIte]; rfl
        · have hnb : (4 : Fin 6) ∉ boundaryLegs theta222Inc (t122LiftA A) := fun h => hb ((t122_bdry_map A 3 (by decide)).mp h)
          simp only [hnb, hb, ↓reduceDIte]; rfl
      | ⟨5, _⟩ =>
        dsimp only [t222L1, legVal]
        by_cases hb : (4 : Fin 5) ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A
        · have hb2 : (5 : Fin 6) ∈ boundaryLegs theta222Inc (t122LiftA A) := (t122_bdry_map A 4 (by decide)).mpr hb
          simp only [hb2, hb, ↓reduceDIte]; rfl
        · have hnb : (5 : Fin 6) ∉ boundaryLegs theta222Inc (t122LiftA A) := fun h => hb ((t122_bdry_map A 4 (by decide)).mp h)
          simp only [hnb, hb, ↓reduceDIte]; rfl
    have hArg2 : (fun l : ↥(theta222Inc 2) =>
        if hb : l.val ∈ boundaryLegs theta222Inc (t122LiftA A) then t122X_TT h0 h1 x ⟨l.val, hb⟩
        else eW222 (wR, x₀, y₃) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨2, h2L, l.2⟩, hb⟩⟩) =
        t222L2 x₀ y₃ := by
      funext l
      match l with
      | ⟨0, _⟩ => simp only [h0NB2, ↓reduceDIte]; rfl
      | ⟨1, hl⟩ => exact absurd hl (by decide)
      | ⟨2, hl⟩ => exact absurd hl (by decide)
      | ⟨3, _⟩ => simp only [h3NB2, ↓reduceDIte]; rfl
      | ⟨4, hl⟩ => exact absurd hl (by decide)
      | ⟨5, hl⟩ => exact absurd hl (by decide)
    have hF3 : (if h3 : (3 : Fin 5) ∈ t122LiftA A then
        T 3 (fun l => if hb : l.val ∈ boundaryLegs theta222Inc (t122LiftA A) then t122X_TT h0 h1 x ⟨l.val, hb⟩
          else eW222 (wR, x₀, y₃) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨3, h3, l.2⟩, hb⟩⟩) else 1) =
        if h2 : (2 : Fin 4) ∈ A then
          T 3 (t222L3 (legVal wR 1 (by decide) (Finset.mem_biUnion.mpr ⟨2, h2, by decide⟩))
                      (legVal wR 3 (by decide) (Finset.mem_biUnion.mpr ⟨2, h2, by decide⟩)))
        else 1 := by
      by_cases h2 : (2 : Fin 4) ∈ A
      · have h3 : (3 : Fin 5) ∈ t122LiftA A := hML.2.2.2.1.mpr h2
        simp only [h2, h3, ↓reduceDIte]; apply congrArg (T 3); funext l
        match l with
        | ⟨0, hl⟩ => exact absurd hl (by decide)
        | ⟨1, _⟩ =>
          dsimp only [t222L3, legVal]
          by_cases hb : (1 : Fin 5) ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A
          · have hb2 : (1 : Fin 6) ∈ boundaryLegs theta222Inc (t122LiftA A) := (t122_bdry_map A 1 (by decide)).mpr hb
            simp only [hb2, hb, ↓reduceDIte]; rfl
          · have hnb : (1 : Fin 6) ∉ boundaryLegs theta222Inc (t122LiftA A) := fun h => hb ((t122_bdry_map A 1 (by decide)).mp h)
            simp only [hnb, hb, ↓reduceDIte]; rfl
        | ⟨2, hl⟩ => exact absurd hl (by decide)
        | ⟨3, hl⟩ => exact absurd hl (by decide)
        | ⟨4, _⟩ =>
          dsimp only [t222L3, legVal]
          by_cases hb : (3 : Fin 5) ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A
          · have hb2 : (4 : Fin 6) ∈ boundaryLegs theta222Inc (t122LiftA A) := (t122_bdry_map A 3 (by decide)).mpr hb
            simp only [hb2, hb, ↓reduceDIte]; rfl
          · have hnb : (4 : Fin 6) ∉ boundaryLegs theta222Inc (t122LiftA A) := fun h => hb ((t122_bdry_map A 3 (by decide)).mp h)
            simp only [hnb, hb, ↓reduceDIte]; rfl
        | ⟨5, hl⟩ => exact absurd hl (by decide)
      · have h3 : (3 : Fin 5) ∉ t122LiftA A := fun h => h2 (hML.2.2.2.1.mp h)
        simp only [h2, h3, ↓reduceDIte]
    have hF4 : (if h4 : (4 : Fin 5) ∈ t122LiftA A then
        T 4 (fun l => if hb : l.val ∈ boundaryLegs theta222Inc (t122LiftA A) then t122X_TT h0 h1 x ⟨l.val, hb⟩
          else eW222 (wR, x₀, y₃) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨4, h4, l.2⟩, hb⟩⟩) else 1) =
        if h3 : (3 : Fin 4) ∈ A then
          T 4 (t222L4 (legVal wR 2 (by decide) (Finset.mem_biUnion.mpr ⟨3, h3, by decide⟩))
                      (legVal wR 4 (by decide) (Finset.mem_biUnion.mpr ⟨3, h3, by decide⟩)))
        else 1 := by
      by_cases h3 : (3 : Fin 4) ∈ A
      · have h4 : (4 : Fin 5) ∈ t122LiftA A := hML.2.2.2.2.mpr h3
        simp only [h3, h4, ↓reduceDIte]; apply congrArg (T 4); funext l
        match l with
        | ⟨0, hl⟩ => exact absurd hl (by decide)
        | ⟨1, hl⟩ => exact absurd hl (by decide)
        | ⟨2, _⟩ =>
          dsimp only [t222L4, legVal]
          by_cases hb : (2 : Fin 5) ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A
          · have hb2 : (2 : Fin 6) ∈ boundaryLegs theta222Inc (t122LiftA A) := (t122_bdry_map A 2 (by decide)).mpr hb
            simp only [hb2, hb, ↓reduceDIte]; rfl
          · have hnb : (2 : Fin 6) ∉ boundaryLegs theta222Inc (t122LiftA A) := fun h => hb ((t122_bdry_map A 2 (by decide)).mp h)
            simp only [hnb, hb, ↓reduceDIte]; rfl
        | ⟨3, hl⟩ => exact absurd hl (by decide)
        | ⟨4, hl⟩ => exact absurd hl (by decide)
        | ⟨5, _⟩ =>
          dsimp only [t222L4, legVal]
          by_cases hb : (4 : Fin 5) ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A
          · have hb2 : (5 : Fin 6) ∈ boundaryLegs theta222Inc (t122LiftA A) := (t122_bdry_map A 4 (by decide)).mpr hb
            simp only [hb2, hb, ↓reduceDIte]; rfl
          · have hnb : (5 : Fin 6) ∉ boundaryLegs theta222Inc (t122LiftA A) := fun h => hb ((t122_bdry_map A 4 (by decide)).mp h)
            simp only [hnb, hb, ↓reduceDIte]; rfl
      · have h4 : (4 : Fin 5) ∉ t122LiftA A := fun h => h3 (hML.2.2.2.2.mp h)
        simp only [h3, h4, ↓reduceDIte]
    simp only [h0L, h1L, h2L, ↓reduceDIte, hArg0, hArg1, hArg2, hT2M, hF3, hF4, restProd]
    ring
  have hLsum : (∑ a₀ : Dom 0, ∏ e : ↥A, t122MkT M J T e.val (fun l =>
      if hb : l.val ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A then x ⟨l.val, hb⟩
      else eW122 (wR, a₀) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, hb⟩⟩)) =
      ∑ a₀ : Dom 0,
        (∑ x₀ : Dom 0, ∑ x₃ : Dom 3,
          T 0 (t222L0 x₀ (legVal wR 1 (by decide) (Finset.mem_biUnion.mpr ⟨0, h0, by decide⟩))
                         (legVal wR 2 (by decide) (Finset.mem_biUnion.mpr ⟨0, h0, by decide⟩))) *
          M x₀ x₃ * J x₃ a₀) *
        (∑ y₃ : Dom 3, M a₀ y₃ *
          T 1 (t222L1 y₃ (legVal wR 3 (by decide) (Finset.mem_biUnion.mpr ⟨1, h1, by decide⟩))
                         (legVal wR 4 (by decide) (Finset.mem_biUnion.mpr ⟨1, h1, by decide⟩)))) *
        restProd wR := Finset.sum_congr rfl fun a₀ _ => hProd122 a₀
  have hRsum : (∑ x₀ : Dom 0, ∑ y₃ : Dom 3, ∏ e : ↥(t122LiftA A), T e.val (fun l =>
      if hb : l.val ∈ boundaryLegs theta222Inc (t122LiftA A) then t122X_TT h0 h1 x ⟨l.val, hb⟩
      else eW222 (wR, x₀, y₃) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, hb⟩⟩)) =
      ∑ x₀ : Dom 0, ∑ y₃ : Dom 3,
        T 0 (t222L0 x₀ (legVal wR 1 (by decide) (Finset.mem_biUnion.mpr ⟨0, h0, by decide⟩))
                       (legVal wR 2 (by decide) (Finset.mem_biUnion.mpr ⟨0, h0, by decide⟩))) *
        M x₀ y₃ *
        T 1 (t222L1 y₃ (legVal wR 3 (by decide) (Finset.mem_biUnion.mpr ⟨1, h1, by decide⟩))
                       (legVal wR 4 (by decide) (Finset.mem_biUnion.mpr ⟨1, h1, by decide⟩))) *
        restProd wR := Finset.sum_congr rfl fun x₀ _ => Finset.sum_congr rfl fun y₃ _ => hProd222 x₀ y₃
  have hCollapse : ∀ (L : Dom 0 → K) (R : Dom 3 → K) (c : K),
      (∑ a₀ : Dom 0, (∑ x₀ : Dom 0, ∑ x₃ : Dom 3, L x₀ * M x₀ x₃ * J x₃ a₀) *
        (∑ y₃ : Dom 3, M a₀ y₃ * R y₃) * c) =
      ∑ x₀ : Dom 0, ∑ y₃ : Dom 3, L x₀ * M x₀ y₃ * R y₃ * c := by
    intro L R c
    have hStep : ∀ a₀ : Dom 0,
        (∑ x₀ : Dom 0, ∑ x₃ : Dom 3, L x₀ * M x₀ x₃ * J x₃ a₀) *
          (∑ y₃ : Dom 3, M a₀ y₃ * R y₃) * c =
        ∑ x₀ : Dom 0, ∑ y₃ : Dom 3, ∑ x₃ : Dom 3,
          L x₀ * (M x₀ x₃ * J x₃ a₀ * M a₀ y₃) * R y₃ * c := by
      intro a₀
      simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x₀ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y₃ _
      apply Finset.sum_congr rfl; intro x₃ _; ring
    simp_rw [hStep]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x₀ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y₃ _
    have hMJM_xy : (∑ a₀ : Dom 0, ∑ x₃ : Dom 3, M x₀ x₃ * J x₃ a₀ * M a₀ y₃) = M x₀ y₃ := by
      have h := congrFun (congrFun hMJM x₀) y₃
      simp only [Matrix.mul_apply, Finset.sum_mul] at h
      exact h
    calc (∑ a₀ : Dom 0, ∑ x₃ : Dom 3, L x₀ * (M x₀ x₃ * J x₃ a₀ * M a₀ y₃) * R y₃ * c)
        = L x₀ * (∑ a₀ : Dom 0, ∑ x₃ : Dom 3, M x₀ x₃ * J x₃ a₀ * M a₀ y₃) * R y₃ * c := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
      _ = L x₀ * M x₀ y₃ * R y₃ * c := by rw [hMJM_xy]
  exact (hLsum.trans (hCollapse _ _ _)).trans hRsum.symm

private lemma t122_eval_TF {K : Type} [Field K] {Dom : Fin 6 → Type}
    [∀ l, Fintype (Dom l)]
    (M : Matrix (Dom 0) (Dom 3) K) (J : Matrix (Dom 3) (Dom 0) K)
    (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e))
    (hT2M : ∀ a₀ c₀, T 2 (t222L2 a₀ c₀) = M a₀ c₀)
    (A : Finset (Fin 4)) (h0 : (0 : Fin 4) ∈ A) (h1 : (1 : Fin 4) ∉ A)
    (h0B : (0 : Fin 5) ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A)
    (x : LegAssign (fun l => Dom (t122LegMap l)) (boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A)) :
    evalSubTNK TCMultiPortNoGoAndTheta122.theta122Inc (t122MkT M J T) A
      (boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A) x =
    ∑ x₃ : Dom 3, J x₃ (x ⟨0, h0B⟩) *
      evalSubTNK theta222Inc T (t122LiftA A) (boundaryLegs theta222Inc (t122LiftA A))
        (t122X_TF h0 x x₃) := by
  have hML := mem_t122LiftA A
  let Dom' : Fin 5 → Type := fun l => Dom (t122LegMap l)
  let int122 := intLegs TCMultiPortNoGoAndTheta122.theta122Inc A
  let int222 := intLegs theta222Inc (t122LiftA A)
  have h0NotInt : (0 : Fin 5) ∉ int122 := by rw [mem_intLegs_iff theta122_isDegTwo]; exact fun h => h1 h.2
  have h0In2 : (0 : Fin 6) ∈ int222 := by
    rw [mem_intLegs_iff theta222_isDegTwo]; exact ⟨hML.1.mpr h0, hML.2.2.1.mpr (Or.inl h0)⟩
  have h3NotIn2 : (3 : Fin 6) ∉ int222 := by
    rw [mem_intLegs_iff theta222_isDegTwo]; exact fun h => h1 (hML.2.1.mp h.1)
  have h3B2 : (3 : Fin 6) ∈ boundaryLegs theta222Inc (t122LiftA A) := by
    rw [mem_boundaryLegs_iff theta222_isDegTwo]
    exact Or.inr ⟨fun h => h1 (hML.2.1.mp h), hML.2.2.1.mpr (Or.inl h0)⟩
  have h0NB2 : (0 : Fin 6) ∉ boundaryLegs theta222Inc (t122LiftA A) := (Finset.mem_sdiff.mp h0In2).2
  let legVal (w : LegAssign Dom' int122) (k : Fin 5)
      (hMem : k ∈ A.biUnion TCMultiPortNoGoAndTheta122.theta122Inc) : Dom' k :=
    if hB : k ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A then x ⟨k, hB⟩
    else w ⟨k, Finset.mem_sdiff.mpr ⟨hMem, hB⟩⟩
  let restProd (w : LegAssign Dom' int122) : K :=
    (if h2 : (2 : Fin 4) ∈ A then
      T 3 (t222L3 (legVal w 1 (Finset.mem_biUnion.mpr ⟨2, h2, by decide⟩))
                  (legVal w 3 (Finset.mem_biUnion.mpr ⟨2, h2, by decide⟩)))
    else 1) *
    (if h3 : (3 : Fin 4) ∈ A then
      T 4 (t222L4 (legVal w 2 (Finset.mem_biUnion.mpr ⟨3, h3, by decide⟩))
                  (legVal w 4 (Finset.mem_biUnion.mpr ⟨3, h3, by decide⟩)))
    else 1)
  let eW222 : (LegAssign Dom' int122 × Dom 0) ≃ LegAssign Dom int222 :=
    { toFun := fun ⟨w, x₀⟩ l =>
        match l with
        | ⟨0, _⟩ => x₀
        | ⟨3, hl⟩ => absurd hl h3NotIn2
        | ⟨1, hl⟩ => w ⟨1, (t122_int_map A 1 (by decide)).mpr hl⟩
        | ⟨2, hl⟩ => w ⟨2, (t122_int_map A 2 (by decide)).mpr hl⟩
        | ⟨4, hl⟩ => w ⟨3, (t122_int_map A 3 (by decide)).mpr hl⟩
        | ⟨5, hl⟩ => w ⟨4, (t122_int_map A 4 (by decide)).mpr hl⟩
      invFun := fun w =>
        (fun l => match l with
          | ⟨0, hl⟩ => absurd hl h0NotInt
          | ⟨1, hl⟩ => w ⟨1, (t122_int_map A 1 (by decide)).mp hl⟩
          | ⟨2, hl⟩ => w ⟨2, (t122_int_map A 2 (by decide)).mp hl⟩
          | ⟨3, hl⟩ => w ⟨4, (t122_int_map A 3 (by decide)).mp hl⟩
          | ⟨4, hl⟩ => w ⟨5, (t122_int_map A 4 (by decide)).mp hl⟩,
         w ⟨0, h0In2⟩)
      left_inv := fun ⟨w, x₀⟩ => Prod.ext
        (funext fun ⟨l, hl⟩ => by fin_cases l; exact absurd hl h0NotInt; all_goals rfl) rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l; rfl; rfl; rfl; exact absurd hl h3NotIn2; rfl; rfl }
  change (∑ w : LegAssign Dom' int122, _) = ∑ x₃ : Dom 3, J x₃ (x ⟨0, h0B⟩) * (∑ w : LegAssign Dom int222, _)
  simp_rw [← Equiv.sum_comp eW222, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro w _
  have hL : (∏ e : ↥A, t122MkT M J T e.val (fun l =>
      if hb : l.val ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A then x ⟨l.val, hb⟩
      else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, hb⟩⟩)) =
      (∑ x₀ : Dom 0, ∑ x₃ : Dom 3,
        T 0 (t222L0 x₀ (legVal w 1 (Finset.mem_biUnion.mpr ⟨0, h0, by decide⟩))
                       (legVal w 2 (Finset.mem_biUnion.mpr ⟨0, h0, by decide⟩))) *
        M x₀ x₃ * J x₃ (x ⟨0, h0B⟩)) * restProd w := by
    rw [prod_subtype_eq_prod_dite, Fin.prod_univ_four]
    simp only [h0, h1, ↓reduceDIte, t122MkT, h0B, restProd, legVal]
    by_cases h2A : (2 : Fin 4) ∈ A <;> by_cases h3A : (3 : Fin 4) ∈ A
    · simp only [h2A, h3A, ↓reduceDIte]; ring
    · simp only [h2A, h3A, ↓reduceDIte, mul_one]
    · simp only [h2A, h3A, ↓reduceDIte, one_mul, mul_one]
    · simp only [h2A, h3A, ↓reduceDIte, mul_one]
  have hR : ∀ (x₃ : Dom 3) (x₀ : Dom 0),
      (∏ e : ↥(t122LiftA A), T e.val (fun l =>
        if hb : l.val ∈ boundaryLegs theta222Inc (t122LiftA A) then t122X_TF h0 x x₃ ⟨l.val, hb⟩
        else eW222 (w, x₀) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, hb⟩⟩)) =
      T 0 (t222L0 x₀ (legVal w 1 (Finset.mem_biUnion.mpr ⟨0, h0, by decide⟩))
                     (legVal w 2 (Finset.mem_biUnion.mpr ⟨0, h0, by decide⟩))) *
      M x₀ x₃ * restProd w := by
    intro x₃ x₀
    rw [prod_subtype_eq_prod_dite, Fin.prod_univ_five]
    have h0L : (0 : Fin 5) ∈ t122LiftA A := hML.1.mpr h0
    have h1L : (1 : Fin 5) ∉ t122LiftA A := fun h => h1 (hML.2.1.mp h)
    have h2L : (2 : Fin 5) ∈ t122LiftA A := hML.2.2.1.mpr (Or.inl h0)
    have hArg0 : (fun l : ↥(theta222Inc 0) =>
        if hb : l.val ∈ boundaryLegs theta222Inc (t122LiftA A) then t122X_TF h0 x x₃ ⟨l.val, hb⟩
        else eW222 (w, x₀) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨0, h0L, l.2⟩, hb⟩⟩) =
        t222L0 x₀ (legVal w 1 (Finset.mem_biUnion.mpr ⟨0, h0, by decide⟩))
                  (legVal w 2 (Finset.mem_biUnion.mpr ⟨0, h0, by decide⟩)) := by
      funext l
      match l with
      | ⟨0, _⟩ => simp only [h0NB2, ↓reduceDIte]; rfl
      | ⟨1, _⟩ =>
        dsimp only [t222L0, legVal]
        by_cases hb : (1 : Fin 5) ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A
        · have hb2 : (1 : Fin 6) ∈ boundaryLegs theta222Inc (t122LiftA A) := (t122_bdry_map A 1 (by decide)).mpr hb
          simp only [hb2, hb, ↓reduceDIte]; rfl
        · have hnb : (1 : Fin 6) ∉ boundaryLegs theta222Inc (t122LiftA A) := fun h => hb ((t122_bdry_map A 1 (by decide)).mp h)
          simp only [hnb, hb, ↓reduceDIte]; rfl
      | ⟨2, _⟩ =>
        dsimp only [t222L0, legVal]
        by_cases hb : (2 : Fin 5) ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A
        · have hb2 : (2 : Fin 6) ∈ boundaryLegs theta222Inc (t122LiftA A) := (t122_bdry_map A 2 (by decide)).mpr hb
          simp only [hb2, hb, ↓reduceDIte]; rfl
        · have hnb : (2 : Fin 6) ∉ boundaryLegs theta222Inc (t122LiftA A) := fun h => hb ((t122_bdry_map A 2 (by decide)).mp h)
          simp only [hnb, hb, ↓reduceDIte]; rfl
      | ⟨3, hl⟩ => exact absurd hl (by decide)
      | ⟨4, hl⟩ => exact absurd hl (by decide)
      | ⟨5, hl⟩ => exact absurd hl (by decide)
    have hArg2 : (fun l : ↥(theta222Inc 2) =>
        if hb : l.val ∈ boundaryLegs theta222Inc (t122LiftA A) then t122X_TF h0 x x₃ ⟨l.val, hb⟩
        else eW222 (w, x₀) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨2, h2L, l.2⟩, hb⟩⟩) =
        t222L2 x₀ x₃ := by
      funext l
      match l with
      | ⟨0, _⟩ => simp only [h0NB2, ↓reduceDIte]; rfl
      | ⟨1, hl⟩ => exact absurd hl (by decide)
      | ⟨2, hl⟩ => exact absurd hl (by decide)
      | ⟨3, _⟩ => simp only [h3B2, ↓reduceDIte]; rfl
      | ⟨4, hl⟩ => exact absurd hl (by decide)
      | ⟨5, hl⟩ => exact absurd hl (by decide)
    have hF3 : (if h3 : (3 : Fin 5) ∈ t122LiftA A then
        T 3 (fun l => if hb : l.val ∈ boundaryLegs theta222Inc (t122LiftA A) then t122X_TF h0 x x₃ ⟨l.val, hb⟩
          else eW222 (w, x₀) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨3, h3, l.2⟩, hb⟩⟩) else 1) =
        if h2 : (2 : Fin 4) ∈ A then
          T 3 (t222L3 (legVal w 1 (Finset.mem_biUnion.mpr ⟨2, h2, by decide⟩))
                      (legVal w 3 (Finset.mem_biUnion.mpr ⟨2, h2, by decide⟩))) else 1 := by
      by_cases h2 : (2 : Fin 4) ∈ A
      · have h3 : (3 : Fin 5) ∈ t122LiftA A := hML.2.2.2.1.mpr h2
        simp only [h2, h3, ↓reduceDIte]; apply congrArg (T 3); funext l
        match l with
        | ⟨0, hl⟩ => exact absurd hl (by decide)
        | ⟨1, _⟩ =>
          dsimp only [t222L3, legVal]
          by_cases hb : (1 : Fin 5) ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A
          · have hb2 : (1 : Fin 6) ∈ boundaryLegs theta222Inc (t122LiftA A) := (t122_bdry_map A 1 (by decide)).mpr hb
            simp only [hb2, hb, ↓reduceDIte]; rfl
          · have hnb : (1 : Fin 6) ∉ boundaryLegs theta222Inc (t122LiftA A) := fun h => hb ((t122_bdry_map A 1 (by decide)).mp h)
            simp only [hnb, hb, ↓reduceDIte]; rfl
        | ⟨2, hl⟩ => exact absurd hl (by decide)
        | ⟨3, hl⟩ => exact absurd hl (by decide)
        | ⟨4, _⟩ =>
          dsimp only [t222L3, legVal]
          by_cases hb : (3 : Fin 5) ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A
          · have hb2 : (4 : Fin 6) ∈ boundaryLegs theta222Inc (t122LiftA A) := (t122_bdry_map A 3 (by decide)).mpr hb
            simp only [hb2, hb, ↓reduceDIte]; rfl
          · have hnb : (4 : Fin 6) ∉ boundaryLegs theta222Inc (t122LiftA A) := fun h => hb ((t122_bdry_map A 3 (by decide)).mp h)
            simp only [hnb, hb, ↓reduceDIte]; rfl
        | ⟨5, hl⟩ => exact absurd hl (by decide)
      · have h3 : (3 : Fin 5) ∉ t122LiftA A := fun h => h2 (hML.2.2.2.1.mp h)
        simp only [h2, h3, ↓reduceDIte]
    have hF4 : (if h4 : (4 : Fin 5) ∈ t122LiftA A then
        T 4 (fun l => if hb : l.val ∈ boundaryLegs theta222Inc (t122LiftA A) then t122X_TF h0 x x₃ ⟨l.val, hb⟩
          else eW222 (w, x₀) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨4, h4, l.2⟩, hb⟩⟩) else 1) =
        if h3 : (3 : Fin 4) ∈ A then
          T 4 (t222L4 (legVal w 2 (Finset.mem_biUnion.mpr ⟨3, h3, by decide⟩))
                      (legVal w 4 (Finset.mem_biUnion.mpr ⟨3, h3, by decide⟩))) else 1 := by
      by_cases h3 : (3 : Fin 4) ∈ A
      · have h4 : (4 : Fin 5) ∈ t122LiftA A := hML.2.2.2.2.mpr h3
        simp only [h3, h4, ↓reduceDIte]; apply congrArg (T 4); funext l
        match l with
        | ⟨0, hl⟩ => exact absurd hl (by decide)
        | ⟨1, hl⟩ => exact absurd hl (by decide)
        | ⟨2, _⟩ =>
          dsimp only [t222L4, legVal]
          by_cases hb : (2 : Fin 5) ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A
          · have hb2 : (2 : Fin 6) ∈ boundaryLegs theta222Inc (t122LiftA A) := (t122_bdry_map A 2 (by decide)).mpr hb
            simp only [hb2, hb, ↓reduceDIte]; rfl
          · have hnb : (2 : Fin 6) ∉ boundaryLegs theta222Inc (t122LiftA A) := fun h => hb ((t122_bdry_map A 2 (by decide)).mp h)
            simp only [hnb, hb, ↓reduceDIte]; rfl
        | ⟨3, hl⟩ => exact absurd hl (by decide)
        | ⟨4, hl⟩ => exact absurd hl (by decide)
        | ⟨5, _⟩ =>
          dsimp only [t222L4, legVal]
          by_cases hb : (4 : Fin 5) ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A
          · have hb2 : (5 : Fin 6) ∈ boundaryLegs theta222Inc (t122LiftA A) := (t122_bdry_map A 4 (by decide)).mpr hb
            simp only [hb2, hb, ↓reduceDIte]; rfl
          · have hnb : (5 : Fin 6) ∉ boundaryLegs theta222Inc (t122LiftA A) := fun h => hb ((t122_bdry_map A 4 (by decide)).mp h)
            simp only [hnb, hb, ↓reduceDIte]; rfl
      · have h4 : (4 : Fin 5) ∉ t122LiftA A := fun h => h3 (hML.2.2.2.2.mp h)
        simp only [h3, h4, ↓reduceDIte]
    simp only [h0L, h1L, h2L, ↓reduceDIte, hArg0, hArg2, hT2M, hF3, hF4, restProd]
    ring
  refine hL.trans ?_
  rw [Finset.sum_mul]
  trans (∑ x₀ : Dom 0, ∑ x₃ : Dom 3,
      T 0 (t222L0 x₀ (legVal w 1 (Finset.mem_biUnion.mpr ⟨0, h0, by decide⟩))
                     (legVal w 2 (Finset.mem_biUnion.mpr ⟨0, h0, by decide⟩))) *
      M x₀ x₃ * J x₃ (x ⟨0, h0B⟩) * restProd w)
  · apply Finset.sum_congr rfl; intro x₀ _; rw [Finset.sum_mul]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x₃ _
    apply Finset.sum_congr rfl; intro x₀ _
    exact (show T 0 (t222L0 x₀ (legVal w 1 (Finset.mem_biUnion.mpr ⟨0, h0, by decide⟩))
                               (legVal w 2 (Finset.mem_biUnion.mpr ⟨0, h0, by decide⟩))) *
        M x₀ x₃ * J x₃ (x ⟨0, h0B⟩) * restProd w =
        J x₃ (x ⟨0, h0B⟩) *
        (T 0 (t222L0 x₀ (legVal w 1 (Finset.mem_biUnion.mpr ⟨0, h0, by decide⟩))
                        (legVal w 2 (Finset.mem_biUnion.mpr ⟨0, h0, by decide⟩))) *
         M x₀ x₃ * restProd w) by ring).trans (congrArg (J x₃ (x ⟨0, h0B⟩) * ·) (hR x₃ x₀).symm)

private lemma t122_eval_FT {K : Type} [Field K] {Dom : Fin 6 → Type}
    [∀ l, Fintype (Dom l)]
    (M : Matrix (Dom 0) (Dom 3) K) (J : Matrix (Dom 3) (Dom 0) K)
    (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e))
    (hT2M : ∀ a₀ c₀, T 2 (t222L2 a₀ c₀) = M a₀ c₀)
    (A : Finset (Fin 4)) (h0 : (0 : Fin 4) ∉ A) (h1 : (1 : Fin 4) ∈ A)
    (x : LegAssign (fun l => Dom (t122LegMap l)) (boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A)) :
    evalSubTNK TCMultiPortNoGoAndTheta122.theta122Inc (t122MkT M J T) A
      (boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A) x =
    evalSubTNK theta222Inc T (t122LiftA A) (boundaryLegs theta222Inc (t122LiftA A))
      (t122X_FT h0 h1 x) := by
  have hML := mem_t122LiftA A
  let Dom' : Fin 5 → Type := fun l => Dom (t122LegMap l)
  let int122 := intLegs TCMultiPortNoGoAndTheta122.theta122Inc A
  let int222 := intLegs theta222Inc (t122LiftA A)
  have h0NotInt : (0 : Fin 5) ∉ int122 := by rw [mem_intLegs_iff theta122_isDegTwo]; exact fun h => h0 h.1
  have h3In2 : (3 : Fin 6) ∈ int222 := by
    rw [mem_intLegs_iff theta222_isDegTwo]; exact ⟨hML.2.1.mpr h1, hML.2.2.1.mpr (Or.inr h1)⟩
  have h0NotIn2 : (0 : Fin 6) ∉ int222 := by
    rw [mem_intLegs_iff theta222_isDegTwo]; exact fun h => h0 (hML.1.mp h.1)
  have h0B : (0 : Fin 5) ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A := by
    rw [mem_boundaryLegs_iff theta122_isDegTwo]; exact Or.inr ⟨h0, h1⟩
  have h0B2 : (0 : Fin 6) ∈ boundaryLegs theta222Inc (t122LiftA A) := by
    rw [mem_boundaryLegs_iff theta222_isDegTwo]
    exact Or.inr ⟨fun h => h0 (hML.1.mp h), hML.2.2.1.mpr (Or.inr h1)⟩
  have h3NB2 : (3 : Fin 6) ∉ boundaryLegs theta222Inc (t122LiftA A) := (Finset.mem_sdiff.mp h3In2).2
  let legVal (w : LegAssign Dom' int122) (k : Fin 5)
      (hMem : k ∈ A.biUnion TCMultiPortNoGoAndTheta122.theta122Inc) : Dom' k :=
    if hB : k ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A then x ⟨k, hB⟩
    else w ⟨k, Finset.mem_sdiff.mpr ⟨hMem, hB⟩⟩
  let restProd (w : LegAssign Dom' int122) : K :=
    (if h2 : (2 : Fin 4) ∈ A then
      T 3 (t222L3 (legVal w 1 (Finset.mem_biUnion.mpr ⟨2, h2, by decide⟩))
                  (legVal w 3 (Finset.mem_biUnion.mpr ⟨2, h2, by decide⟩)))
    else 1) *
    (if h3 : (3 : Fin 4) ∈ A then
      T 4 (t222L4 (legVal w 2 (Finset.mem_biUnion.mpr ⟨3, h3, by decide⟩))
                  (legVal w 4 (Finset.mem_biUnion.mpr ⟨3, h3, by decide⟩)))
    else 1)
  let eW222 : (LegAssign Dom' int122 × Dom 3) ≃ LegAssign Dom int222 :=
    { toFun := fun ⟨w, x₃⟩ l =>
        match l with
        | ⟨0, hl⟩ => absurd hl h0NotIn2
        | ⟨3, _⟩ => x₃
        | ⟨1, hl⟩ => w ⟨1, (t122_int_map A 1 (by decide)).mpr hl⟩
        | ⟨2, hl⟩ => w ⟨2, (t122_int_map A 2 (by decide)).mpr hl⟩
        | ⟨4, hl⟩ => w ⟨3, (t122_int_map A 3 (by decide)).mpr hl⟩
        | ⟨5, hl⟩ => w ⟨4, (t122_int_map A 4 (by decide)).mpr hl⟩
      invFun := fun w =>
        (fun l => match l with
          | ⟨0, hl⟩ => absurd hl h0NotInt
          | ⟨1, hl⟩ => w ⟨1, (t122_int_map A 1 (by decide)).mp hl⟩
          | ⟨2, hl⟩ => w ⟨2, (t122_int_map A 2 (by decide)).mp hl⟩
          | ⟨3, hl⟩ => w ⟨4, (t122_int_map A 3 (by decide)).mp hl⟩
          | ⟨4, hl⟩ => w ⟨5, (t122_int_map A 4 (by decide)).mp hl⟩,
         w ⟨3, h3In2⟩)
      left_inv := fun ⟨w, x₃⟩ => Prod.ext
        (funext fun ⟨l, hl⟩ => by fin_cases l; exact absurd hl h0NotInt; all_goals rfl) rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l; exact absurd hl h0NotIn2; all_goals rfl }
  change (∑ w : LegAssign Dom' int122, _) = ∑ w : LegAssign Dom int222, _
  rw [← Equiv.sum_comp eW222, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro w _
  have hL : (∏ e : ↥A, t122MkT M J T e.val (fun l =>
      if hb : l.val ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A then x ⟨l.val, hb⟩
      else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, hb⟩⟩)) =
      (∑ x₃ : Dom 3, M (x ⟨0, h0B⟩) x₃ *
        T 1 (t222L1 x₃ (legVal w 3 (Finset.mem_biUnion.mpr ⟨1, h1, by decide⟩))
                       (legVal w 4 (Finset.mem_biUnion.mpr ⟨1, h1, by decide⟩)))) *
      restProd w := by
    rw [prod_subtype_eq_prod_dite, Fin.prod_univ_four]
    simp only [h0, h1, ↓reduceDIte, t122MkT, h0B, restProd, legVal]
    by_cases h2A : (2 : Fin 4) ∈ A <;> by_cases h3A : (3 : Fin 4) ∈ A
    · simp only [h2A, h3A, ↓reduceDIte]; ring
    · simp only [h2A, h3A, ↓reduceDIte, one_mul, mul_one]
    · simp only [h2A, h3A, ↓reduceDIte, one_mul, mul_one]
    · simp only [h2A, h3A, ↓reduceDIte, one_mul, mul_one]
  have hR : ∀ x₃ : Dom 3,
      (∏ e : ↥(t122LiftA A), T e.val (fun l =>
        if hb : l.val ∈ boundaryLegs theta222Inc (t122LiftA A) then t122X_FT h0 h1 x ⟨l.val, hb⟩
        else eW222 (w, x₃) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, hb⟩⟩)) =
      M (x ⟨0, h0B⟩) x₃ *
      T 1 (t222L1 x₃ (legVal w 3 (Finset.mem_biUnion.mpr ⟨1, h1, by decide⟩))
                     (legVal w 4 (Finset.mem_biUnion.mpr ⟨1, h1, by decide⟩))) *
      restProd w := by
    intro x₃
    rw [prod_subtype_eq_prod_dite, Fin.prod_univ_five]
    have h0L : (0 : Fin 5) ∉ t122LiftA A := fun h => h0 (hML.1.mp h)
    have h1L : (1 : Fin 5) ∈ t122LiftA A := hML.2.1.mpr h1
    have h2L : (2 : Fin 5) ∈ t122LiftA A := hML.2.2.1.mpr (Or.inr h1)
    have hArg1 : (fun l : ↥(theta222Inc 1) =>
        if hb : l.val ∈ boundaryLegs theta222Inc (t122LiftA A) then t122X_FT h0 h1 x ⟨l.val, hb⟩
        else eW222 (w, x₃) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨1, h1L, l.2⟩, hb⟩⟩) =
        t222L1 x₃ (legVal w 3 (Finset.mem_biUnion.mpr ⟨1, h1, by decide⟩))
                  (legVal w 4 (Finset.mem_biUnion.mpr ⟨1, h1, by decide⟩)) := by
      funext l
      match l with
      | ⟨0, hl⟩ => exact absurd hl (by decide)
      | ⟨1, hl⟩ => exact absurd hl (by decide)
      | ⟨2, hl⟩ => exact absurd hl (by decide)
      | ⟨3, _⟩ => simp only [h3NB2, ↓reduceDIte]; rfl
      | ⟨4, _⟩ =>
        dsimp only [t222L1, legVal]
        by_cases hb : (3 : Fin 5) ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A
        · have hb2 : (4 : Fin 6) ∈ boundaryLegs theta222Inc (t122LiftA A) := (t122_bdry_map A 3 (by decide)).mpr hb
          simp only [hb2, hb, ↓reduceDIte]; rfl
        · have hnb : (4 : Fin 6) ∉ boundaryLegs theta222Inc (t122LiftA A) := fun h => hb ((t122_bdry_map A 3 (by decide)).mp h)
          simp only [hnb, hb, ↓reduceDIte]; rfl
      | ⟨5, _⟩ =>
        dsimp only [t222L1, legVal]
        by_cases hb : (4 : Fin 5) ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A
        · have hb2 : (5 : Fin 6) ∈ boundaryLegs theta222Inc (t122LiftA A) := (t122_bdry_map A 4 (by decide)).mpr hb
          simp only [hb2, hb, ↓reduceDIte]; rfl
        · have hnb : (5 : Fin 6) ∉ boundaryLegs theta222Inc (t122LiftA A) := fun h => hb ((t122_bdry_map A 4 (by decide)).mp h)
          simp only [hnb, hb, ↓reduceDIte]; rfl
    have hArg2 : (fun l : ↥(theta222Inc 2) =>
        if hb : l.val ∈ boundaryLegs theta222Inc (t122LiftA A) then t122X_FT h0 h1 x ⟨l.val, hb⟩
        else eW222 (w, x₃) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨2, h2L, l.2⟩, hb⟩⟩) =
        t222L2 (x ⟨0, h0B⟩) x₃ := by
      funext l
      match l with
      | ⟨0, _⟩ => simp only [h0B2, ↓reduceDIte]; rfl
      | ⟨1, hl⟩ => exact absurd hl (by decide)
      | ⟨2, hl⟩ => exact absurd hl (by decide)
      | ⟨3, _⟩ => simp only [h3NB2, ↓reduceDIte]; rfl
      | ⟨4, hl⟩ => exact absurd hl (by decide)
      | ⟨5, hl⟩ => exact absurd hl (by decide)
    have hF3 : (if h3 : (3 : Fin 5) ∈ t122LiftA A then
        T 3 (fun l => if hb : l.val ∈ boundaryLegs theta222Inc (t122LiftA A) then t122X_FT h0 h1 x ⟨l.val, hb⟩
          else eW222 (w, x₃) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨3, h3, l.2⟩, hb⟩⟩) else 1) =
        if h2 : (2 : Fin 4) ∈ A then
          T 3 (t222L3 (legVal w 1 (Finset.mem_biUnion.mpr ⟨2, h2, by decide⟩))
                      (legVal w 3 (Finset.mem_biUnion.mpr ⟨2, h2, by decide⟩))) else 1 := by
      by_cases h2 : (2 : Fin 4) ∈ A
      · have h3 : (3 : Fin 5) ∈ t122LiftA A := hML.2.2.2.1.mpr h2
        simp only [h2, h3, ↓reduceDIte]; apply congrArg (T 3); funext l
        match l with
        | ⟨0, hl⟩ => exact absurd hl (by decide)
        | ⟨1, _⟩ =>
          dsimp only [t222L3, legVal]
          by_cases hb : (1 : Fin 5) ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A
          · have hb2 : (1 : Fin 6) ∈ boundaryLegs theta222Inc (t122LiftA A) := (t122_bdry_map A 1 (by decide)).mpr hb
            simp only [hb2, hb, ↓reduceDIte]; rfl
          · have hnb : (1 : Fin 6) ∉ boundaryLegs theta222Inc (t122LiftA A) := fun h => hb ((t122_bdry_map A 1 (by decide)).mp h)
            simp only [hnb, hb, ↓reduceDIte]; rfl
        | ⟨2, hl⟩ => exact absurd hl (by decide)
        | ⟨3, hl⟩ => exact absurd hl (by decide)
        | ⟨4, _⟩ =>
          dsimp only [t222L3, legVal]
          by_cases hb : (3 : Fin 5) ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A
          · have hb2 : (4 : Fin 6) ∈ boundaryLegs theta222Inc (t122LiftA A) := (t122_bdry_map A 3 (by decide)).mpr hb
            simp only [hb2, hb, ↓reduceDIte]; rfl
          · have hnb : (4 : Fin 6) ∉ boundaryLegs theta222Inc (t122LiftA A) := fun h => hb ((t122_bdry_map A 3 (by decide)).mp h)
            simp only [hnb, hb, ↓reduceDIte]; rfl
        | ⟨5, hl⟩ => exact absurd hl (by decide)
      · have h3 : (3 : Fin 5) ∉ t122LiftA A := fun h => h2 (hML.2.2.2.1.mp h)
        simp only [h2, h3, ↓reduceDIte]
    have hF4 : (if h4 : (4 : Fin 5) ∈ t122LiftA A then
        T 4 (fun l => if hb : l.val ∈ boundaryLegs theta222Inc (t122LiftA A) then t122X_FT h0 h1 x ⟨l.val, hb⟩
          else eW222 (w, x₃) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨4, h4, l.2⟩, hb⟩⟩) else 1) =
        if h3 : (3 : Fin 4) ∈ A then
          T 4 (t222L4 (legVal w 2 (Finset.mem_biUnion.mpr ⟨3, h3, by decide⟩))
                      (legVal w 4 (Finset.mem_biUnion.mpr ⟨3, h3, by decide⟩))) else 1 := by
      by_cases h3 : (3 : Fin 4) ∈ A
      · have h4 : (4 : Fin 5) ∈ t122LiftA A := hML.2.2.2.2.mpr h3
        simp only [h3, h4, ↓reduceDIte]; apply congrArg (T 4); funext l
        match l with
        | ⟨0, hl⟩ => exact absurd hl (by decide)
        | ⟨1, hl⟩ => exact absurd hl (by decide)
        | ⟨2, _⟩ =>
          dsimp only [t222L4, legVal]
          by_cases hb : (2 : Fin 5) ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A
          · have hb2 : (2 : Fin 6) ∈ boundaryLegs theta222Inc (t122LiftA A) := (t122_bdry_map A 2 (by decide)).mpr hb
            simp only [hb2, hb, ↓reduceDIte]; rfl
          · have hnb : (2 : Fin 6) ∉ boundaryLegs theta222Inc (t122LiftA A) := fun h => hb ((t122_bdry_map A 2 (by decide)).mp h)
            simp only [hnb, hb, ↓reduceDIte]; rfl
        | ⟨3, hl⟩ => exact absurd hl (by decide)
        | ⟨4, hl⟩ => exact absurd hl (by decide)
        | ⟨5, _⟩ =>
          dsimp only [t222L4, legVal]
          by_cases hb : (4 : Fin 5) ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A
          · have hb2 : (5 : Fin 6) ∈ boundaryLegs theta222Inc (t122LiftA A) := (t122_bdry_map A 4 (by decide)).mpr hb
            simp only [hb2, hb, ↓reduceDIte]; rfl
          · have hnb : (5 : Fin 6) ∉ boundaryLegs theta222Inc (t122LiftA A) := fun h => hb ((t122_bdry_map A 4 (by decide)).mp h)
            simp only [hnb, hb, ↓reduceDIte]; rfl
      · have h4 : (4 : Fin 5) ∉ t122LiftA A := fun h => h3 (hML.2.2.2.2.mp h)
        simp only [h3, h4, ↓reduceDIte]
    simp only [h0L, h1L, h2L, ↓reduceDIte, hArg1, hArg2, hF3, hF4, restProd]
    have h2Eq : T 2 (t222L2 (x ⟨0, h0B⟩) x₃) = M (x ⟨0, h0B⟩) x₃ := hT2M (x ⟨0, h0B⟩) x₃
    have hMul : ∀ a b c d : K, (((1 * a) * b) * c) * d = b * a * (c * d) := fun _ _ _ _ => by ring
    exact (hMul _ _ _ _).trans (congrArg (fun z => z * _ * _) h2Eq)
  refine hL.trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x₃ _ => (hR x₃).symm

private lemma t122_eval_FF {K : Type} [Field K] {Dom : Fin 6 → Type}
    [∀ l, Fintype (Dom l)]
    (M : Matrix (Dom 0) (Dom 3) K) (J : Matrix (Dom 3) (Dom 0) K)
    (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e))
    (A : Finset (Fin 4)) (h0 : (0 : Fin 4) ∉ A) (h1 : (1 : Fin 4) ∉ A)
    (x : LegAssign (fun l => Dom (t122LegMap l)) (boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A)) :
    evalSubTNK TCMultiPortNoGoAndTheta122.theta122Inc (t122MkT M J T) A
      (boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A) x =
    evalSubTNK theta222Inc T (t122LiftA A) (boundaryLegs theta222Inc (t122LiftA A))
      (t122X_FF h0 h1 x) := by
  have hML := mem_t122LiftA A
  let Dom' : Fin 5 → Type := fun l => Dom (t122LegMap l)
  let int122 := intLegs TCMultiPortNoGoAndTheta122.theta122Inc A
  let int222 := intLegs theta222Inc (t122LiftA A)
  have hEmp1 : int122 = ∅ := by
    ext k; rw [mem_intLegs_iff theta122_isDegTwo]
    fin_cases k <;> simp [theta122Ep1, theta122Ep2, h0, h1]
  have hEmp2 : int222 = ∅ := by
    ext l; rw [mem_intLegs_iff theta222_isDegTwo]
    fin_cases l <;> simp [t222Ep1, t222Ep2, hML.1, hML.2.1, hML.2.2.1, hML.2.2.2.1, hML.2.2.2.2, h0, h1]
  let w1 : LegAssign Dom' int122 := fun ⟨l, hl⟩ => False.elim (by rw [hEmp1] at hl; exact Finset.notMem_empty l hl)
  let w2 : LegAssign Dom int222 := fun ⟨l, hl⟩ => False.elim (by rw [hEmp2] at hl; exact Finset.notMem_empty l hl)
  change (∑ w : LegAssign Dom' int122, _) = ∑ w : LegAssign Dom int222, _
  rw [Finset.sum_eq_single w1 _ (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single w2 _ (fun h => absurd (Finset.mem_univ _) h)]
  · rw [prod_subtype_eq_prod_dite, Fin.prod_univ_four,
        prod_subtype_eq_prod_dite, Fin.prod_univ_five]
    have h0L : (0 : Fin 5) ∉ t122LiftA A := fun h => h0 (hML.1.mp h)
    have h1L : (1 : Fin 5) ∉ t122LiftA A := fun h => h1 (hML.2.1.mp h)
    have h2L : (2 : Fin 5) ∉ t122LiftA A := fun h => (hML.2.2.1.mp h).elim h0 h1
    simp only [h0, h1, h0L, h1L, h2L, ↓reduceDIte, one_mul]
    congr 1
    · by_cases h2 : (2 : Fin 4) ∈ A
      · have h3 : (3 : Fin 5) ∈ t122LiftA A := hML.2.2.2.1.mpr h2
        have hb1 : (1 : Fin 5) ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A := by
          rw [mem_boundaryLegs_iff theta122_isDegTwo]; exact Or.inr ⟨h0, h2⟩
        have hb3 : (3 : Fin 5) ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A := by
          rw [mem_boundaryLegs_iff theta122_isDegTwo]; exact Or.inr ⟨h1, h2⟩
        have hb1' : (1 : Fin 6) ∈ boundaryLegs theta222Inc (t122LiftA A) := (t122_bdry_map A 1 (by decide)).mpr hb1
        have hb3' : (4 : Fin 6) ∈ boundaryLegs theta222Inc (t122LiftA A) := (t122_bdry_map A 3 (by decide)).mpr hb3
        simp only [h2, h3, ↓reduceDIte, t122MkT, hb1, hb3]
        apply congrArg (T 3); funext l
        match l with
        | ⟨0, hl⟩ => exact absurd hl (by decide)
        | ⟨1, _⟩ => simp only [hb1', ↓reduceDIte]; rfl
        | ⟨2, hl⟩ => exact absurd hl (by decide)
        | ⟨3, hl⟩ => exact absurd hl (by decide)
        | ⟨4, _⟩ => simp only [hb3', ↓reduceDIte]; rfl
        | ⟨5, hl⟩ => exact absurd hl (by decide)
      · have h3 : (3 : Fin 5) ∉ t122LiftA A := fun h => h2 (hML.2.2.2.1.mp h)
        simp only [h2, h3, ↓reduceDIte]
    · by_cases h3 : (3 : Fin 4) ∈ A
      · have h4 : (4 : Fin 5) ∈ t122LiftA A := hML.2.2.2.2.mpr h3
        have hb2 : (2 : Fin 5) ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A := by
          rw [mem_boundaryLegs_iff theta122_isDegTwo]; exact Or.inr ⟨h0, h3⟩
        have hb4 : (4 : Fin 5) ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A := by
          rw [mem_boundaryLegs_iff theta122_isDegTwo]; exact Or.inr ⟨h1, h3⟩
        have hb2' : (2 : Fin 6) ∈ boundaryLegs theta222Inc (t122LiftA A) := (t122_bdry_map A 2 (by decide)).mpr hb2
        have hb4' : (5 : Fin 6) ∈ boundaryLegs theta222Inc (t122LiftA A) := (t122_bdry_map A 4 (by decide)).mpr hb4
        simp only [h3, h4, ↓reduceDIte, t122MkT, hb2, hb4]
        apply congrArg (T 4); funext l
        match l with
        | ⟨0, hl⟩ => exact absurd hl (by decide)
        | ⟨1, hl⟩ => exact absurd hl (by decide)
        | ⟨2, _⟩ => simp only [hb2', ↓reduceDIte]; rfl
        | ⟨3, hl⟩ => exact absurd hl (by decide)
        | ⟨4, hl⟩ => exact absurd hl (by decide)
        | ⟨5, _⟩ => simp only [hb4', ↓reduceDIte]; rfl
      · have h4 : (4 : Fin 5) ∉ t122LiftA A := fun h => h3 (hML.2.2.2.2.mp h)
        simp only [h3, h4, ↓reduceDIte]
  · intro w _ hne; exfalso; apply hne; funext ⟨l, hl⟩; rw [hEmp2] at hl; exact False.elim (Finset.notMem_empty l hl)
  · intro w _ hne; exfalso; apply hne; funext ⟨l, hl⟩; rw [hEmp1] at hl; exact False.elim (Finset.notMem_empty l hl)

/-- **Universal Inner-Inverse Arm-Collapse Theorem (`theta222_entails_of_theta122`):**
Over EVERY field `K`, if `{2} ∈ P` and `projA P` entails on `Θ(1,2,2)`, then `P` entails on
`Θ(2,2,2)` (with ZERO nonsingularity or dimension assumptions, using one inner inverse `M * J * M = M`)! -/
theorem theta222_entails_of_theta122 {K : Type} [Field K] {P : Finset (Finset (Fin 5))}
    (hConn : ∀ S ∈ P, IsFactorConn theta222Inc S)
    (h2 : ({2} : Finset (Fin 5)) ∈ P)
    (hEnt122 : HyperTNEntailsK K TCMultiPortNoGoAndTheta122.theta122Inc
      (exactPremSet TCMultiPortNoGoAndTheta122.theta122Inc (projA P))) :
    HyperTNEntailsK K theta222Inc (exactPremSet theta222Inc P) := by
  rw [hyperTNEntailsK_exactPremSet_iff] at hEnt122 ⊢
  intro Dom _ _ T₀ T₁ hPrem
  have hMidEq : T₀ 2 = T₁ 2 := t222_singleton2_eq (hPrem _ h2)
  let M : Matrix (Dom 0) (Dom 3) K := Matrix.of fun a₀ c₀ => T₀ 2 (t222L2 a₀ c₀)
  obtain ⟨J, hMJM⟩ := exists_generalized_inverse_field M
  have hT0M : ∀ a₀ c₀, T₀ 2 (t222L2 a₀ c₀) = M a₀ c₀ := fun _ _ => rfl
  have hT1M : ∀ a₀ c₀, T₁ 2 (t222L2 a₀ c₀) = M a₀ c₀ := fun a₀ c₀ => by rw [← hMidEq]; rfl
  have hEvalEq : ∀ (A : Finset (Fin 4)),
      evalSubTNK theta222Inc T₀ (t122LiftA A) (boundaryLegs theta222Inc (t122LiftA A)) =
        evalSubTNK theta222Inc T₁ (t122LiftA A) (boundaryLegs theta222Inc (t122LiftA A)) →
      evalSubTNK TCMultiPortNoGoAndTheta122.theta122Inc (t122MkT M J T₀) A
        (boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A) =
      evalSubTNK TCMultiPortNoGoAndTheta122.theta122Inc (t122MkT M J T₁) A
        (boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A) := by
    intro A hEq222
    funext x
    by_cases h0 : (0 : Fin 4) ∈ A
    · by_cases h1 : (1 : Fin 4) ∈ A
      · rw [t122_eval_TT M J hMJM T₀ hT0M A h0 h1 x, t122_eval_TT M J hMJM T₁ hT1M A h0 h1 x]
        exact congrFun hEq222 _
      · have h0B : (0 : Fin 5) ∈ boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A := by
          rw [mem_boundaryLegs_iff theta122_isDegTwo]; exact Or.inl ⟨h0, h1⟩
        rw [t122_eval_TF M J T₀ hT0M A h0 h1 h0B x, t122_eval_TF M J T₁ hT1M A h0 h1 h0B x]
        apply Finset.sum_congr rfl; intro x₃ _; rw [congrFun hEq222 _]
    · by_cases h1 : (1 : Fin 4) ∈ A
      · rw [t122_eval_FT M J T₀ hT0M A h0 h1 x, t122_eval_FT M J T₁ hT1M A h0 h1 x]
        exact congrFun hEq222 _
      · rw [t122_eval_FF M J T₀ A h0 h1 x, t122_eval_FF M J T₁ A h0 h1 x]
        exact congrFun hEq222 _
  have hPrem122 : ∀ A ∈ projA P,
      evalSubTNK TCMultiPortNoGoAndTheta122.theta122Inc (t122MkT M J T₀) A
        (boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A) =
      evalSubTNK TCMultiPortNoGoAndTheta122.theta122Inc (t122MkT M J T₁) A
        (boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc A) := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨S, hSErase, rfl⟩
    have hSP : S ∈ P := Finset.mem_of_mem_erase hSErase
    have hEqS := hPrem S hSP
    apply hEvalEq (collapseA S)
    by_cases h01 : (0 : Fin 5) ∈ S ∨ (1 : Fin 5) ∈ S
    · have hLiftEq : t122LiftA (collapseA S) = insert 2 S := by
        have hML := mem_t122LiftA (collapseA S)
        ext v; fin_cases v
        · change (0 : Fin 5) ∈ _ ↔ (0 : Fin 5) ∈ _; exact hML.1.trans (by simp [collapseA])
        · change (1 : Fin 5) ∈ _ ↔ (1 : Fin 5) ∈ _; exact hML.2.1.trans (by simp [collapseA])
        · change (2 : Fin 5) ∈ _ ↔ (2 : Fin 5) ∈ _; exact hML.2.2.1.trans (by simp [collapseA, h01])
        · change (3 : Fin 5) ∈ _ ↔ (3 : Fin 5) ∈ _; exact hML.2.2.2.1.trans (by simp [collapseA])
        · change (4 : Fin 5) ∈ _ ↔ (4 : Fin 5) ∈ _; exact hML.2.2.2.2.trans (by simp [collapseA])
      rw [hLiftEq]
      exact t222_insert2_eq hMidEq hEqS
    · push Not at h01
      have hNot2 : (2 : Fin 5) ∉ S := by
        intro h2S
        have hSing : S = {2} := by
          ext e; simp only [Finset.mem_singleton]
          constructor
          · intro he
            have hp := (hConn S hSP).2 2 h2S e he
            clear he
            induction hp with
            | refl => rfl
            | @tail a b _ hab ih =>
              subst ih
              rcases hab with ⟨_, hbS, l, hl⟩
              have hl1 := (Finset.mem_inter.mp hl).1
              have hl2 := (Finset.mem_inter.mp hl).2
              fin_cases b
              · exact absurd hbS h01.1
              · exact absurd hbS h01.2
              · rfl
              · exfalso; fin_cases l <;> simp [theta222Inc] at hl1 hl2
              · exfalso; fin_cases l <;> simp [theta222Inc] at hl1 hl2
          · rintro rfl; exact h2S
        exact (Finset.mem_erase.mp hSErase).1 hSing
      have hLiftEq : t122LiftA (collapseA S) = S := by
        have hML := mem_t122LiftA (collapseA S)
        ext v; fin_cases v
        · change (0 : Fin 5) ∈ _ ↔ (0 : Fin 5) ∈ _; exact hML.1.trans (by simp [collapseA])
        · change (1 : Fin 5) ∈ _ ↔ (1 : Fin 5) ∈ _; exact hML.2.1.trans (by simp [collapseA])
        · change (2 : Fin 5) ∈ _ ↔ (2 : Fin 5) ∈ _; exact hML.2.2.1.trans (by simp [collapseA, h01.1, h01.2, hNot2])
        · change (3 : Fin 5) ∈ _ ↔ (3 : Fin 5) ∈ _; exact hML.2.2.2.1.trans (by simp [collapseA])
        · change (4 : Fin 5) ∈ _ ↔ (4 : Fin 5) ∈ _; exact hML.2.2.2.2.trans (by simp [collapseA])
      rwa [hLiftEq]
  have hFull122 := hEnt122 (fun l => Dom (t122LegMap l)) (t122MkT M J T₀) (t122MkT M J T₁) hPrem122
  funext x
  have hx : x = emptyLegAssign := by funext ⟨l, hl⟩; exact False.elim (Finset.notMem_empty l hl)
  subst hx
  have hLiftUniv : t122LiftA (Finset.univ : Finset (Fin 4)) = Finset.univ := by
    have hML := mem_t122LiftA Finset.univ
    ext v; fin_cases v
    · simp [hML.1]
    · simp [hML.2.1]
    · simp [hML.2.2.1]
    · simp [hML.2.2.2.1]
    · simp [hML.2.2.2.2]
  have hB122U : boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc (Finset.univ : Finset (Fin 4)) = ∅ :=
    boundaryLegs_univ _
  have hB222U : boundaryLegs theta222Inc (t122LiftA (Finset.univ : Finset (Fin 4))) = ∅ := by
    rw [hLiftUniv, boundaryLegs_univ]
  have hFullEq : ∀ (T : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)),
      (∀ a₀ c₀, T 2 (t222L2 a₀ c₀) = M a₀ c₀) →
      evalFullTNK TCMultiPortNoGoAndTheta122.theta122Inc (t122MkT M J T) ∅ emptyLegAssign =
        evalFullTNK theta222Inc T ∅ emptyLegAssign := by
    intro T hTM
    unfold evalFullTNK
    rw [evalSubTNK_congr_set TCMultiPortNoGoAndTheta122.theta122Inc (t122MkT M J T) rfl hB122U.symm,
        t122_eval_TT M J hMJM T hTM Finset.univ (Finset.mem_univ 0) (Finset.mem_univ 1),
        evalSubTNK_congr_set theta222Inc T hLiftUniv hB222U]
    congr 1; funext ⟨l, hl⟩; exact False.elim (Finset.notMem_empty l hl)
  rw [← hFullEq T₀ hT0M, ← hFullEq T₁ hT1M]
  exact congrFun hFull122 emptyLegAssign

end MixedThetaMidpoint


section MixedThetaMidpointCutoff

/-! ### Part 3B — 3 Extra Inner-Inverse Proofs & 8 Rational Negative Orbit Witnesses -/

/-- Endpoint tables for `theta222Inc` (`nV = 5`, edges `0..5`). -/
def t222Ep1N (e : Nat) : Nat := if e < 3 then 0 else 1
def t222Ep2N (e : Nat) : Nat := 2 + (e % 3)

def t222DupSlotB (blk side : Nat) (copy1 : Bool) (v e : Nat) : Bool :=
  if blk.testBit v then
    let bdry := blk.testBit (t222Ep1N e) != blk.testBit (t222Ep2N e)
    let inBSide := side.testBit e && bdry
    if copy1 then !inBSide else inBSide
  else false

def t222CheckDupOcc (allowed : List Nat) (blk side u : Nat) : Bool :=
  let u0 := u &&& 31
  let u1 := u >>> 5
  let s := u0 ||| u1
  ((u1 &&& blk) == u1) &&
  ((u0 &&& u1) == 0) &&
  (allowed.any (fun a => a == s)) &&
  (List.finRange 6).all (fun e =>
    let a := t222Ep1N e.val
    let b := t222Ep2N e.val
    if s.testBit a && s.testBit b then
      t222DupSlotB blk side (u1.testBit a) a e.val ==
        t222DupSlotB blk side (u1.testBit b) b e.val
    else true)

def t222CheckDupPath (allowed : List Nat) (blk side : Nat) : Nat → Nat → List Nat → Bool
  | cur, target, [] => cur == target
  | cur, target, u :: rest =>
    t222CheckDupOcc allowed blk side u &&
    (((cur &&& u) == 0) || ((cur &&& u) == u)) &&
    t222CheckDupPath allowed blk side (cur ^^^ u) target rest

private lemma t222_extra3_valid :
    t222CheckDupPath [4, 29, 14, 7, 11] 7 16 0 (31 ||| (7 <<< 5)) [200, 128, 7, 4, 73, 224, 29] = true ∧
    t222CheckDupPath [4, 21, 22, 15, 19] 15 4 0 (31 ||| (15 <<< 5)) [480, 128, 22, 4, 50, 176, 15] = true ∧
    t222CheckDupPath [13, 14, 15, 19] 15 4 0 (31 ||| (15 <<< 5)) [448, 13, 50] = true := by
  decide

private lemma maskToFinset5_xor (a b : Nat) :
    maskToFinset5 (a ^^^ b) = symmDiff (maskToFinset5 a) (maskToFinset5 b) := by
  ext v
  simp only [maskToFinset5, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_symmDiff, Nat.testBit_xor]
  cases a.testBit v.val <;> cases b.testBit v.val <;> decide

private lemma maskToFinset5_and_eq_zero {a b : Nat} (h : (a &&& b) = 0) :
    Disjoint (maskToFinset5 a) (maskToFinset5 b) := by
  rw [Finset.disjoint_left]; intro v ha hb
  have h1 := (Finset.mem_filter.mp ha).2
  have h2 := (Finset.mem_filter.mp hb).2
  have h0 := congrArg (fun n => n.testBit v.val) h
  rw [Nat.testBit_and, h1, h2, Nat.zero_testBit] at h0; cases h0

private lemma maskToFinset5_and_eq_right {a b : Nat} (h : (a &&& b) = b) :
    maskToFinset5 b ⊆ maskToFinset5 a := by
  intro v hv
  have h2 := (Finset.mem_filter.mp hv).2
  have hEq := congrArg (fun n => n.testBit v.val) h
  rw [Nat.testBit_and, h2, Bool.and_true] at hEq
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hEq⟩

private lemma maskToFinset5_or (a b : Nat) :
    maskToFinset5 (a ||| b) = maskToFinset5 a ∪ maskToFinset5 b := by
  ext v; simp only [maskToFinset5, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Nat.testBit_or, Bool.or_eq_true]

private lemma t222DupSlotB_eq (blk side : Nat) (copy1 : Bool) (v : Fin 5) (e : Fin 6) :
    t222DupSlotB blk side copy1 v.val e.val =
      dupSlot theta222Inc (maskToFinset5 blk) (maskToFinset6Leg side) copy1 v e := by
  have hEp1 : t222Ep1N e.val = (t222Ep1 e).val := by fin_cases e <;> rfl
  have hEp2 : t222Ep2N e.val = (t222Ep2 e).val := by fin_cases e <;> rfl
  have hMemV : v ∈ maskToFinset5 blk ↔ blk.testBit v.val = true := by simp [maskToFinset5]
  have hMemBdry : e ∈ boundaryLegs theta222Inc (maskToFinset5 blk) ↔
      (blk.testBit (t222Ep1N e.val) != blk.testBit (t222Ep2N e.val)) = true := by
    rw [mem_boundaryLegs_iff theta222_isDegTwo, hEp1, hEp2]
    simp only [maskToFinset5, Finset.mem_filter, Finset.mem_univ, true_and]
    cases blk.testBit (t222Ep1 e).val <;> cases blk.testBit (t222Ep2 e).val <;> decide
  have hMemSide : e ∈ maskToFinset6Leg side ∩ boundaryLegs theta222Inc (maskToFinset5 blk) ↔
      (side.testBit e.val && (blk.testBit (t222Ep1N e.val) != blk.testBit (t222Ep2N e.val))) = true := by
    rw [Finset.mem_inter, hMemBdry, Bool.and_eq_true]; simp [maskToFinset6Leg]
  unfold t222DupSlotB dupSlot
  by_cases hv : blk.testBit v.val = true
  · have hv' : v ∈ maskToFinset5 blk := hMemV.mpr hv
    simp only [hv, hv', ↓reduceIte]
    cases copy1 <;>
      (by_cases hs : (side.testBit e.val && (blk.testBit (t222Ep1N e.val) != blk.testBit (t222Ep2N e.val))) = true
       · simp [hs, hMemSide.mpr hs]
       · have hns : e ∉ maskToFinset6Leg side ∩ boundaryLegs theta222Inc (maskToFinset5 blk) := fun h => hs (hMemSide.mp h)
         simp [hs, hns])
  · have hv' : v ∉ maskToFinset5 blk := fun h => hv (hMemV.mp h)
    simp only [hv, hv', Bool.false_eq_true, ↓reduceIte]

private lemma t222CheckDupPath_entails {K : Type} [Field K]
    {allowed : List Nat} {blk side : Nat} {path : List Nat}
    (hBlkIn : blk ∈ allowed)
    (hOk : t222CheckDupPath allowed blk side 0 (31 ||| (blk <<< 5)) path = true) :
    let P : Finset (Finset (Fin 5)) := (allowed.map maskToFinset5).toFinset
    HyperTNEntailsK K theta222Inc (exactPremSet theta222Inc P) := by
  intro P
  rw [hyperTNEntailsK_exactPremSet_iff]
  intro Dom _ _ T₀ T₁ hPrem
  funext x
  have hx : x = emptyLegAssign := by funext ⟨l, hl⟩; exact False.elim (Finset.notMem_empty l hl)
  subst hx
  have h0E : evalFullTNK theta222Inc T₀ ∅ emptyLegAssign = evalColor T₀ T₁ ∅ := by
    unfold evalColor mixT; simp
  have h1E : evalFullTNK theta222Inc T₁ ∅ emptyLegAssign = evalColor T₀ T₁ Finset.univ := by
    unfold evalColor mixT; simp
  have hm0 : maskToFinset5 0 = ∅ := by decide
  have hm31 : maskToFinset5 31 = Finset.univ := by decide
  rw [h0E, h1E, ← hm0, ← hm31]
  have hBlkP : maskToFinset5 blk ∈ P := List.mem_toFinset.mpr (List.mem_map.mpr ⟨blk, hBlkIn, rfl⟩)
  have hBlkEq : evalSubTNK theta222Inc (mixT T₀ T₁ (maskToFinset5 0)) (maskToFinset5 blk)
      (boundaryLegs theta222Inc (maskToFinset5 blk)) =
      evalSubTNK theta222Inc (mixT T₀ T₁ (maskToFinset5 31)) (maskToFinset5 blk)
      (boundaryLegs theta222Inc (maskToFinset5 blk)) := by
    rw [hm0, hm31]
    have h0 : mixT T₀ T₁ (∅ : Finset (Fin 5)) = T₀ := by funext e; simp [mixT]
    have h1 : mixT T₀ T₁ (Finset.univ : Finset (Fin 5)) = T₁ := by funext e; simp [mixT]
    rw [h0, h1]; exact hPrem _ hBlkP
  have hSplit : ∀ cur u : Nat,
      ((cur ^^^ u) &&& 31 = (cur &&& 31) ^^^ (u &&& 31)) ∧
      ((cur ^^^ u) >>> 5 = (cur >>> 5) ^^^ (u >>> 5)) := by
    intro cur u; constructor
    · apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and, Nat.testBit_xor]
      cases cur.testBit k <;> cases u.testBit k <;> cases (31 : Nat).testBit k <;> decide
    · apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_shiftRight, Nat.testBit_xor]
  have hAnd0 : ∀ {cur u : Nat}, (cur &&& u) = 0 →
      ((cur &&& 31) &&& (u &&& 31)) = 0 ∧ ((cur >>> 5) &&& (u >>> 5)) = 0 := by
    intro cur u h; constructor
    · apply Nat.eq_of_testBit_eq; intro k
      have hk := congrArg (fun n => n.testBit k) h
      simp only [Nat.testBit_and, Nat.zero_testBit] at hk ⊢
      cases h1 : cur.testBit k <;> cases h2 : u.testBit k <;> simp [h1, h2] at hk ⊢
    · apply Nat.eq_of_testBit_eq; intro k
      have hk := congrArg (fun n => n.testBit (5 + k)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit] at hk ⊢; exact hk
  have hAndR : ∀ {cur u : Nat}, (cur &&& u) = u →
      ((cur &&& 31) &&& (u &&& 31)) = (u &&& 31) ∧ ((cur >>> 5) &&& (u >>> 5)) = (u >>> 5) := by
    intro cur u h; constructor
    · apply Nat.eq_of_testBit_eq; intro k
      have hk := congrArg (fun n => n.testBit k) h
      simp only [Nat.testBit_and] at hk ⊢
      cases h1 : cur.testBit k <;> cases h2 : u.testBit k <;> cases (31 : Nat).testBit k <;>
        simp [h1, h2] at hk ⊢
    · apply Nat.eq_of_testBit_eq; intro k
      have hk := congrArg (fun n => n.testBit (5 + k)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftRight] at hk ⊢; exact hk
  have hWalk : ∀ (cur target : Nat) (steps : List Nat),
      t222CheckDupPath allowed blk side cur target steps = true →
      Relation.ReflTransGen
        (fun p q : Finset (Fin 5) × Finset (Fin 5) =>
          ∃ S ∈ P, ∃ U₀ U₁ : Finset (Fin 5),
            ValidDupOcc theta222Inc t222Ep1 t222Ep2 (maskToFinset5 blk) (maskToFinset6Leg side) S U₀ U₁ ∧
            ((Disjoint p.1 U₀ ∧ Disjoint p.2 U₁) ∨ (U₀ ⊆ p.1 ∧ U₁ ⊆ p.2)) ∧
            q = (symmDiff p.1 U₀, symmDiff p.2 U₁))
        (maskToFinset5 (cur &&& 31), maskToFinset5 (cur >>> 5))
        (maskToFinset5 (target &&& 31), maskToFinset5 (target >>> 5)) := by
    intro cur target steps
    induction steps generalizing cur with
    | nil => intro h; simp only [t222CheckDupPath, beq_iff_eq] at h; subst h; exact .refl
    | cons u rest ih =>
      intro h; simp only [t222CheckDupPath, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      have hOccB := h.1.1
      unfold t222CheckDupOcc at hOccB
      simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.all_eq_true] at hOccB
      rcases hOccB with ⟨⟨⟨hU1Blk, hDisj⟩, ⟨a, haIn, haEq⟩⟩, hEdges⟩
      have hMemP : maskToFinset5 ((u &&& 31) ||| (u >>> 5)) ∈ P :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, haIn, congrArg maskToFinset5 haEq⟩)
      have hOcc : ValidDupOcc theta222Inc t222Ep1 t222Ep2 (maskToFinset5 blk) (maskToFinset6Leg side)
          (maskToFinset5 ((u &&& 31) ||| (u >>> 5))) (maskToFinset5 (u &&& 31)) (maskToFinset5 (u >>> 5)) := by
        refine ⟨maskToFinset5_and_eq_right (Nat.and_comm _ _ ▸ hU1Blk),
          maskToFinset5_and_eq_zero hDisj, (maskToFinset5_or _ _).symm, fun e h1 h2 => ?_⟩
        have he := hEdges e (List.mem_finRange e)
        have hEp1 : t222Ep1N e.val = (t222Ep1 e).val := by fin_cases e <;> rfl
        have hEp2 : t222Ep2N e.val = (t222Ep2 e).val := by fin_cases e <;> rfl
        have h1b : (((u &&& 31) ||| (u >>> 5)).testBit (t222Ep1N e.val)) = true := by
          rw [hEp1]; exact (Finset.mem_filter.mp h1).2
        have h2b : (((u &&& 31) ||| (u >>> 5)).testBit (t222Ep2N e.val)) = true := by
          rw [hEp2]; exact (Finset.mem_filter.mp h2).2
        simp only [h1b, h2b, and_self, ↓reduceIte, beq_iff_eq] at he
        have hd1 : decide (t222Ep1 e ∈ maskToFinset5 (u >>> 5)) = (u >>> 5).testBit (t222Ep1N e.val) := by
          rw [hEp1]; simp [maskToFinset5]
        have hd2 : decide (t222Ep2 e ∈ maskToFinset5 (u >>> 5)) = (u >>> 5).testBit (t222Ep2N e.val) := by
          rw [hEp2]; simp [maskToFinset5]
        rw [hd1, hd2, ← t222DupSlotB_eq, ← t222DupSlotB_eq, ← hEp1, ← hEp2]; exact he
      have hMono :
          (Disjoint (maskToFinset5 (cur &&& 31)) (maskToFinset5 (u &&& 31)) ∧
           Disjoint (maskToFinset5 (cur >>> 5)) (maskToFinset5 (u >>> 5))) ∨
          (maskToFinset5 (u &&& 31) ⊆ maskToFinset5 (cur &&& 31) ∧
           maskToFinset5 (u >>> 5) ⊆ maskToFinset5 (cur >>> 5)) := by
        rcases h.1.2 with h0 | hm
        · rcases hAnd0 h0 with ⟨a, b⟩; exact Or.inl ⟨maskToFinset5_and_eq_zero a, maskToFinset5_and_eq_zero b⟩
        · rcases hAndR hm with ⟨a, b⟩; exact Or.inr ⟨maskToFinset5_and_eq_right a, maskToFinset5_and_eq_right b⟩
      have hNext : (maskToFinset5 ((cur ^^^ u) &&& 31), maskToFinset5 ((cur ^^^ u) >>> 5)) =
          (symmDiff (maskToFinset5 (cur &&& 31)) (maskToFinset5 (u &&& 31)),
           symmDiff (maskToFinset5 (cur >>> 5)) (maskToFinset5 (u >>> 5))) := by
        rcases hSplit cur u with ⟨a, b⟩; rw [a, b, maskToFinset5_xor, maskToFinset5_xor]
      exact Relation.ReflTransGen.head ⟨_, hMemP, _, _, hOcc, hMono, hNext⟩ (ih (cur ^^^ u) h.2)
  have hP := hWalk 0 (31 ||| (blk <<< 5)) path hOk
  have h0lo : maskToFinset5 (0 &&& 31) = maskToFinset5 0 := rfl
  have h0hi : maskToFinset5 (0 >>> 5) = maskToFinset5 0 ∩ maskToFinset5 blk := by
    change maskToFinset5 0 = _; rw [hm0, Finset.empty_inter]
  have h31lo : maskToFinset5 ((31 ||| (blk <<< 5)) &&& 31) = maskToFinset5 31 := by
    ext v; have hv : v.val < 5 := v.2
    simp only [maskToFinset5, Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
    have h31 : (31 : Nat).testBit v.val = true := by fin_cases v <;> decide
    have hge : ¬ (5 ≤ v.val) := by omega
    simp [h31, hge]
  have h31hi : maskToFinset5 ((31 ||| (blk <<< 5)) >>> 5) = maskToFinset5 31 ∩ maskToFinset5 blk := by
    rw [hm31, Finset.univ_inter]
    ext v; simp only [maskToFinset5, Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
    have h310 : (31 : Nat).testBit (5 + v.val) = false :=
      testBit_eq_false_of_lt_two_pow (x := 31) (n := 5) (by decide) (by omega)
    have hle : 5 ≤ 5 + v.val := by omega
    have hsub : 5 + v.val - 5 = v.val := by omega
    simp [h310, hle, hsub]
  rw [h0lo, h0hi, h31lo, h31hi] at hP
  exact evalColor_eq_of_dupPath theta222_isDegTwo hPrem hBlkEq hP

/-- Uniform `Fin 2` integer evaluator on `theta222Inc` (`6` edges → `64` wire assignments). -/
def t222BdryMask (sMask : Nat) : Nat :=
  (List.finRange 6).foldl (fun acc e =>
    if sMask.testBit (t222Ep1N e.val) != sMask.testBit (t222Ep2N e.val) then
      acc ||| (1 <<< e.val) else acc) 0

def t222ActMask (sMask : Nat) : Nat :=
  (List.finRange 6).foldl (fun acc e =>
    if sMask.testBit (t222Ep1N e.val) || sMask.testBit (t222Ep2N e.val) then
      acc ||| (1 <<< e.val) else acc) 0

def t222EvalInt2 (f : Fin 5 → (Fin 6 → Fin 2) → Int) (sMask xMask : Nat) : Int :=
  let act := t222ActMask sMask
  let bdry := t222BdryMask sMask
  sumPow2 (fun w =>
    if (w &&& bdry) == (xMask &&& bdry) && ((w &&& (63 ^^^ act)) == 0) then
      (List.finRange 5).foldl (fun p v =>
        if sMask.testBit v.val then p * f v (fun l => bitAt2 w l.val) else p) (1 : Int)
    else 0) 6 0

def t222ScopeMatch2 (f₀ f₁ : Fin 5 → (Fin 6 → Fin 2) → Int) (sMask : Nat) : Bool :=
  let bdry := t222BdryMask sMask
  allPow2 (fun x =>
    if (x &&& (63 ^^^ bdry)) == 0 then
      t222EvalInt2 f₀ sMask x == t222EvalInt2 f₁ sMask x
    else true) 6 0

private lemma t222EvalInt2_eq_evalSubTNK {K : Type} [Field K]
    (f : Fin 5 → (Fin 6 → Fin 2) → Int)
    (hLoc : ∀ (e : Fin 5) (w₁ w₂ : Fin 6 → Fin 2),
      (∀ l ∈ theta222Inc e, w₁ l = w₂ l) → f e w₁ = f e w₂)
    (sMask : Nat) (x : LegAssign (fun _ : Fin 6 => Fin 2) (boundaryLegs theta222Inc (maskToFinset5 sMask))) :
    let T : ∀ e : Fin 5, HNTensorK K (fun _ : Fin 6 => Fin 2) (theta222Inc e) :=
      fun e y => (f e (fun l => if h : l ∈ theta222Inc e then y ⟨l, h⟩ else 0) : K)
    let xMask : Nat := ∑ l : ↥(boundaryLegs theta222Inc (maskToFinset5 sMask)),
      if (x l).val = 1 then 1 <<< l.val.val else 0
    evalSubTNK theta222Inc T (maskToFinset5 sMask) (boundaryLegs theta222Inc (maskToFinset5 sMask)) x =
      (t222EvalInt2 f sMask xMask : K) := by
  intro T xMask
  have hBdryBit : ∀ l : Fin 6, (t222BdryMask sMask).testBit l.val = true ↔
      l ∈ boundaryLegs theta222Inc (maskToFinset5 sMask) := by
    intro l; rw [mem_boundaryLegs_iff theta222_isDegTwo]
    simp only [maskToFinset5, Finset.mem_filter, Finset.mem_univ, true_and]
    have hFold : ∀ (xs : List (Fin 6)) (acc : Nat),
        (xs.foldl (fun a e =>
          if sMask.testBit (t222Ep1N e.val) != sMask.testBit (t222Ep2N e.val) then
            a ||| (1 <<< e.val) else a) acc).testBit l.val = true ↔
        acc.testBit l.val = true ∨
          (l ∈ xs ∧ (sMask.testBit (t222Ep1N l.val) != sMask.testBit (t222Ep2N l.val)) = true) := by
      intro xs; induction xs with
      | nil => intro acc; simp
      | cons e es ih =>
        intro acc; simp only [List.foldl_cons, List.mem_cons]; rw [ih]
        by_cases he : (sMask.testBit (t222Ep1N e.val) != sMask.testBit (t222Ep2N e.val)) = true
        · simp only [he, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true]
          have hSh : (1 <<< e.val).testBit l.val = true ↔ l = e := by
            rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm, Fin.ext_iff]
          rw [hSh]; constructor
          · rintro ((h1 | rfl) | ⟨hk, h2⟩); exact Or.inl h1; exact Or.inr ⟨Or.inl rfl, he⟩; exact Or.inr ⟨Or.inr hk, h2⟩
          · rintro (h1 | ⟨rfl | hk, h2⟩); exact Or.inl (Or.inl h1); exact Or.inl (Or.inr rfl); exact Or.inr ⟨hk, h2⟩
        · simp only [he]; constructor
          · rintro (h1 | ⟨hk, h2⟩); exact Or.inl h1; exact Or.inr ⟨Or.inr hk, h2⟩
          · rintro (h1 | ⟨rfl | hk, h2⟩); exact Or.inl h1; exact absurd h2 he; exact Or.inr ⟨hk, h2⟩
    unfold t222BdryMask; rw [hFold (List.finRange 6) 0]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_finRange, true_and]
    have h1 : t222Ep1N l.val = (t222Ep1 l).val := by fin_cases l <;> rfl
    have h2 : t222Ep2N l.val = (t222Ep2 l).val := by fin_cases l <;> rfl
    rw [h1, h2]
    cases sMask.testBit (t222Ep1 l).val <;> cases sMask.testBit (t222Ep2 l).val <;> decide
  have hActBit : ∀ l : Fin 6, (t222ActMask sMask).testBit l.val = true ↔
      l ∈ (maskToFinset5 sMask).biUnion theta222Inc := by
    intro l; rw [mem_biUnion_iff theta222_isDegTwo]
    simp only [maskToFinset5, Finset.mem_filter, Finset.mem_univ, true_and]
    have hFold : ∀ (xs : List (Fin 6)) (acc : Nat),
        (xs.foldl (fun a e =>
          if sMask.testBit (t222Ep1N e.val) || sMask.testBit (t222Ep2N e.val) then
            a ||| (1 <<< e.val) else a) acc).testBit l.val = true ↔
        acc.testBit l.val = true ∨
          (l ∈ xs ∧ (sMask.testBit (t222Ep1N l.val) || sMask.testBit (t222Ep2N l.val)) = true) := by
      intro xs; induction xs with
      | nil => intro acc; simp
      | cons e es ih =>
        intro acc; simp only [List.foldl_cons, List.mem_cons]; rw [ih]
        by_cases he : (sMask.testBit (t222Ep1N e.val) || sMask.testBit (t222Ep2N e.val)) = true
        · simp only [he, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true]
          have hSh : (1 <<< e.val).testBit l.val = true ↔ l = e := by
            rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm, Fin.ext_iff]
          rw [hSh]; constructor
          · rintro ((h1 | rfl) | ⟨hk, h2⟩); exact Or.inl h1; exact Or.inr ⟨Or.inl rfl, (Bool.or_eq_true _ _).mp he⟩; exact Or.inr ⟨Or.inr hk, h2⟩
          · rintro (h1 | ⟨rfl | hk, h2⟩); exact Or.inl (Or.inl h1); exact Or.inl (Or.inr rfl); exact Or.inr ⟨hk, h2⟩
        · simp only [he]; constructor
          · rintro (h1 | ⟨hk, h2⟩); exact Or.inl h1; exact Or.inr ⟨Or.inr hk, h2⟩
          · rintro (h1 | ⟨rfl | hk, h2⟩); exact Or.inl h1; exact absurd h2 he; exact Or.inr ⟨hk, h2⟩
    unfold t222ActMask; rw [hFold (List.finRange 6) 0]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_finRange, true_and]
    have h1 : t222Ep1N l.val = (t222Ep1 l).val := by fin_cases l <;> rfl
    have h2 : t222Ep2N l.val = (t222Ep2 l).val := by fin_cases l <;> rfl
    rw [h1, h2, Bool.or_eq_true]
  have hFold5Prod : ∀ (g : Fin 5 → Int),
      (List.finRange 5).foldl (fun acc v => acc * g v) (1 : Int) = ∏ v : Fin 5, g v := by
    intro g; simp [List.finRange, Fin.prod_univ_five]
  let B := boundaryLegs theta222Inc (maskToFinset5 sMask)
  let A := (maskToFinset5 sMask).biUnion theta222Inc
  let W := A \ B
  let fullBits (w : LegAssign (fun _ : Fin 6 => Fin 2) W) (l : Fin 6) : Fin 2 :=
    if hB : l ∈ B then x ⟨l, hB⟩
    else if hA : l ∈ A then w ⟨l, Finset.mem_sdiff.mpr ⟨hA, hB⟩⟩
    else 0
  let encBits (b : Fin 6 → Fin 2) : Nat :=
    ∑ l : Fin 6, if (b l).val = 1 then 1 <<< l.val else 0
  have hEncLt : ∀ b : Fin 6 → Fin 2, encBits b < 64 := by
    intro b
    have hLe : encBits b ≤ ∑ l : Fin 6, 1 <<< l.val :=
      Finset.sum_le_sum fun l _ => by
        split_ifs
        · exact le_rfl
        · exact Nat.zero_le _
    have hVal : (∑ l : Fin 6, 1 <<< l.val) = 63 := by decide
    omega
  have hBitEnc : ∀ (b : Fin 6 → Fin 2) (l : Fin 6), bitAt2 (encBits b) l.val = b l := by
    intro b l
    have h6 : ∀ (c0 c1 c2 c3 c4 c5 : Bool) (k : Fin 6),
        ((if c0 then 1 else 0) + (if c1 then 2 else 0) + (if c2 then 4 else 0) +
         (if c3 then 8 else 0) + (if c4 then 16 else 0) + (if c5 then 32 else 0)).testBit k.val =
        match k with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 := by decide
    have hTest : (encBits b).testBit l.val = decide ((b l).val = 1) := by
      unfold encBits
      have hRhs : (match l with
          | 0 => decide ((b 0).val = 1) | 1 => decide ((b 1).val = 1)
          | 2 => decide ((b 2).val = 1) | 3 => decide ((b 3).val = 1)
          | 4 => decide ((b 4).val = 1) | 5 => decide ((b 5).val = 1)) = decide ((b l).val = 1) := by
        fin_cases l <;> rfl
      have hInst := h6 (decide ((b 0).val = 1)) (decide ((b 1).val = 1)) (decide ((b 2).val = 1))
        (decide ((b 3).val = 1)) (decide ((b 4).val = 1)) (decide ((b 5).val = 1)) l
      have hInst' := hInst.trans hRhs
      simp only [decide_eq_true_eq] at hInst'
      rw [Fin.sum_univ_six]
      exact hInst'
    unfold bitAt2; rw [hTest]
    have hbl := (b l).2
    cases hEq : (b l).val with
    | zero => simp [Fin.ext_iff, hEq]
    | succ n =>
      have hn : n = 0 := by omega
      subst hn; simp [Fin.ext_iff, hEq]
  have hXBit : ∀ (l : Fin 6) (hl : l ∈ B),
      xMask.testBit l.val = decide ((x ⟨l, hl⟩).val = 1) := by
    intro l hl
    have hEq : xMask = encBits (fun k => if h : k ∈ B then x ⟨k, h⟩ else 0) := by
      unfold xMask encBits
      rw [← Finset.sum_subset (Finset.subset_univ B)]
      · refine Finset.sum_bij (fun (k : ↥B) _ => k.val) (fun k _ => k.2)
          (fun _ _ _ _ h => Subtype.ext h) (fun k hk => ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩)
          (fun k _ => by simp)
      · intro k _ hk; simp [hk]
    rw [hEq]
    have hb := hBitEnc (fun k => if h : k ∈ B then x ⟨k, h⟩ else 0) l
    simp only [hl, ↓reduceDIte, bitAt2] at hb
    cases ht : (encBits (fun k => if h : k ∈ B then x ⟨k, h⟩ else 0)).testBit l.val
    · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hb; rw [← hb]; rfl
    · simp only [ht, ↓reduceIte] at hb; rw [← hb]; rfl
  have hRwFold : t222EvalInt2 f sMask xMask =
      ∑ w : Fin 64,
        if ((w.val &&& t222BdryMask sMask) == (xMask &&& t222BdryMask sMask) &&
            ((w.val &&& (63 ^^^ t222ActMask sMask)) == 0)) then
          ∏ v : Fin 5, if sMask.testBit v.val then f v (fun l => bitAt2 w.val l.val) else 1
        else 0 := by
    unfold t222EvalInt2
    rw [sumPow2_eq_sum_fin _ 6]
    apply Finset.sum_congr rfl; intro w _
    by_cases hc : ((w.val &&& t222BdryMask sMask) == (xMask &&& t222BdryMask sMask) &&
        ((w.val &&& (63 ^^^ t222ActMask sMask)) == 0)) = true
    · simp only [hc, ↓reduceIte]; rw [← hFold5Prod]
      have hP5 : ∀ (ys : List (Fin 5)) (p0 : Int),
          ys.foldl (fun p v => if sMask.testBit v.val then p * f v (fun l => bitAt2 w.val l.val) else p) p0 =
          ys.foldl (fun p v => p * if sMask.testBit v.val then f v (fun l => bitAt2 w.val l.val) else 1) p0 := by
        intro ys; induction ys with
        | nil => intro p0; rfl
        | cons y ys' ihy =>
          intro p0; simp only [List.foldl_cons]
          by_cases hy : sMask.testBit y.val = true <;> simp [hy, ihy]
      exact hP5 _ 1
    · simp [hc]
  rw [hRwFold]
  let valid64 : Finset (Fin 64) := Finset.univ.filter (fun w : Fin 64 =>
    ((w.val &&& t222BdryMask sMask) == (xMask &&& t222BdryMask sMask) &&
     ((w.val &&& (63 ^^^ t222ActMask sMask)) == 0)) = true)
  rw [← Finset.sum_filter, Int.cast_sum]
  let to64 (w : LegAssign (fun _ : Fin 6 => Fin 2) W) : Fin 64 := ⟨encBits (fullBits w), hEncLt _⟩
  have hBdryLt : t222BdryMask sMask < 64 := by
    have hSub : ∀ (xs : List (Fin 6)) (acc : Nat), acc < 64 →
        xs.foldl (fun a e =>
          if sMask.testBit (t222Ep1N e.val) != sMask.testBit (t222Ep2N e.val) then
            a ||| (1 <<< e.val) else a) acc < 64 := by
      intro xs; induction xs with
      | nil => intro acc h; exact h
      | cons e es ih =>
        intro acc h; simp only [List.foldl_cons]; apply ih
        split_ifs
        · exact Nat.or_lt_two_pow (n := 6) h (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) e.2)
        · exact h
    exact hSub _ 0 (by omega)
  have hTo64Mem : ∀ w, to64 w ∈ valid64 := by
    intro w
    simp only [valid64, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq]
    constructor
    · apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and]
      by_cases hk : k < 6
      · let l : Fin 6 := ⟨k, hk⟩
        by_cases hB : l ∈ B
        · have hbm := (hBdryBit l).mpr hB
          have h1 : bitAt2 (encBits (fullBits w)) l.val = x ⟨l, hB⟩ := by
            rw [hBitEnc]; simp only [fullBits, hB, ↓reduceDIte]
          unfold bitAt2 at h1
          have h2 := hXBit l hB
          change ((encBits (fullBits w)).testBit l.val && (t222BdryMask sMask).testBit l.val) =
            (xMask.testBit l.val && (t222BdryMask sMask).testBit l.val)
          rw [hbm, Bool.and_true, Bool.and_true, h2]
          cases ht : (encBits (fullBits w)).testBit l.val
          · simp only [ht, Bool.false_eq_true, ↓reduceIte] at h1; rw [← h1]; rfl
          · simp only [ht, ↓reduceIte] at h1; rw [← h1]; rfl
        · have hbm : (t222BdryMask sMask).testBit l.val = false :=
            Bool.eq_false_iff.mpr fun ht => hB ((hBdryBit l).mp ht)
          change ((encBits (fullBits w)).testBit l.val && (t222BdryMask sMask).testBit l.val) =
            (xMask.testBit l.val && (t222BdryMask sMask).testBit l.val)
          rw [hbm, Bool.and_false, Bool.and_false]
      · have hbm : (t222BdryMask sMask).testBit k = false :=
          testBit_eq_false_of_lt_two_pow (n := 6) hBdryLt (by omega)
        simp [hbm]
    · apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      by_cases hk : k < 6
      · let l : Fin 6 := ⟨k, hk⟩
        have h63All : ∀ j : Fin 6, (63 : Nat).testBit j.val = true := by decide
        have h63 : (63 : Nat).testBit l.val = true := h63All l
        by_cases hA : l ∈ A
        · have ham := (hActBit l).mpr hA
          change ((encBits (fullBits w)).testBit l.val && ((63 : Nat).testBit l.val ^^ (t222ActMask sMask).testBit l.val)) = false
          rw [h63, ham]; simp
        · have hB : l ∉ B := fun hb => hA (boundaryLegs_subset_biUnion theta222Inc _ hb)
          have h1 : bitAt2 (encBits (fullBits w)) l.val = 0 := by
            rw [hBitEnc]; simp only [fullBits, hB, hA, ↓reduceDIte]
          unfold bitAt2 at h1
          have ht0 : (encBits (fullBits w)).testBit l.val = false := by
            cases ht : (encBits (fullBits w)).testBit l.val
            · rfl
            · simp only [ht, ↓reduceIte] at h1; exact absurd h1 (by decide)
          change ((encBits (fullBits w)).testBit l.val && _) = false; rw [ht0]; rfl
      · have hEnc0 : (encBits (fullBits w)).testBit k = false :=
          testBit_eq_false_of_lt_two_pow (n := 6) (hEncLt _) (by omega)
        rw [hEnc0]; rfl
  let from64 (w : ↥valid64) : LegAssign (fun _ : Fin 6 => Fin 2) W := fun l => bitAt2 w.val.val l.val.val
  let eValid : LegAssign (fun _ : Fin 6 => Fin 2) W ≃ ↥valid64 :=
    { toFun := fun w => ⟨to64 w, hTo64Mem w⟩
      invFun := from64
      left_inv := fun w => by
        funext ⟨l, hl⟩; dsimp only [from64, to64]; rw [hBitEnc]
        simp [fullBits, (Finset.mem_sdiff.mp hl).1, (Finset.mem_sdiff.mp hl).2]
      right_inv := fun ⟨⟨n, hn⟩, hMem⟩ => by
        apply Subtype.ext; apply Fin.ext; dsimp only [to64, from64]
        apply Nat.eq_of_testBit_eq; intro k
        by_cases hk : k < 6
        · let l : Fin 6 := ⟨k, hk⟩
          have h1 := hBitEnc (fullBits (fun j : ↥W => bitAt2 n j.val.val)) l
          have hMem' := Finset.mem_filter.mp hMem
          simp only [Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq] at hMem'
          have hVal : fullBits (fun j : ↥W => bitAt2 n j.val.val) l = bitAt2 n l.val := by
            by_cases hB : l ∈ B
            · simp only [fullBits, hB, ↓reduceDIte]
              have hbm := (hBdryBit l).mpr hB
              have hEq := congrArg (fun z => z.testBit l.val) hMem'.1
              simp only [Nat.testBit_and, hbm, Bool.and_true] at hEq
              rw [bitAt2, hEq, hXBit l hB]
              have hx2 := (x ⟨l, hB⟩).2
              cases hxv : (x ⟨l, hB⟩).val with
              | zero => simp [Fin.ext_iff, hxv]
              | succ m =>
                have hm0 : m = 0 := by omega
                subst hm0; simp [Fin.ext_iff, hxv]
            · by_cases hA : l ∈ A
              · simp [fullBits, hB, hA]
              · simp only [fullBits, hB, hA, ↓reduceDIte]
                have ham : (t222ActMask sMask).testBit l.val = false :=
                  Bool.eq_false_iff.mpr fun ht => hA ((hActBit l).mp ht)
                have h63All : ∀ j : Fin 6, (63 : Nat).testBit j.val = true := by decide
                have h63 : (63 : Nat).testBit l.val = true := h63All l
                have hEq := congrArg (fun z => z.testBit l.val) hMem'.2
                simp only [Nat.testBit_and, Nat.testBit_xor, h63, ham, Bool.xor_false,
                  Bool.and_true, Nat.zero_testBit] at hEq
                simp [bitAt2, hEq]
          rw [hVal] at h1
          have hBitEq : ∀ a b i, bitAt2 a i = bitAt2 b i → a.testBit i = b.testBit i := by
            intro a b i h; unfold bitAt2 at h
            cases h1' : a.testBit i <;> cases h2' : b.testBit i <;>
              first | rfl | (rw [h1', h2'] at h; exact absurd h (by decide))
          exact hBitEq _ _ _ h1
        · have h1 : (encBits (fullBits (fun j : ↥W => bitAt2 n j.val.val))).testBit k = false :=
            testBit_eq_false_of_lt_two_pow (n := 6) (hEncLt _) (by omega)
          have h2 : n.testBit k = false := testBit_eq_false_of_lt_two_pow (n := 6) hn (by omega)
          rw [h1, h2] }
  rw [← Finset.sum_coe_sort valid64, ← Equiv.sum_comp eValid]
  unfold evalSubTNK
  apply Finset.sum_congr rfl; intro w _
  dsimp only [eValid, Equiv.coe_fn_mk, to64]
  rw [Int.cast_prod, prod_subtype_eq_prod_dite]
  apply Finset.prod_congr rfl; intro v _
  by_cases hv : v ∈ maskToFinset5 sMask
  · have hmv := (Finset.mem_filter.mp hv).2
    simp only [hv, hmv, ↓reduceDIte, ↓reduceIte, T]; congr 1
    apply hLoc v; intro l hl; rw [hBitEnc]
    by_cases hB : l ∈ B
    · simp only [hl, hB, ↓reduceDIte, fullBits, B]
    · have hA : l ∈ A := Finset.mem_biUnion.mpr ⟨v, hv, hl⟩
      simp only [hl, hB, hA, ↓reduceDIte, fullBits, B, A]
  · have hmv : sMask.testBit v.val = false := Bool.eq_false_iff.mpr fun ht =>
      hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ht⟩)
    simp [hv, hmv]

private lemma twinLE_two_of_t222Int2 {K : Type} [Field K]
    (f₀ f₁ : Fin 5 → (Fin 6 → Fin 2) → Int)
    (hLoc₀ : ∀ e w₁ w₂, (∀ l ∈ theta222Inc e, w₁ l = w₂ l) → f₀ e w₁ = f₀ e w₂)
    (hLoc₁ : ∀ e w₁ w₂, (∀ l ∈ theta222Inc e, w₁ l = w₂ l) → f₁ e w₁ = f₁ e w₂)
    (P : Finset (Finset (Fin 5)))
    (hMatch : ∀ A ∈ P, ∃ sMask, A = maskToFinset5 sMask ∧ t222ScopeMatch2 f₀ f₁ sMask = true)
    (hSep : ((t222EvalInt2 f₀ 31 0 : Int) : K) ≠ ((t222EvalInt2 f₁ 31 0 : Int) : K)) :
    TwinLE K theta222Inc P 2 := by
  let T₀ : ∀ e : Fin 5, HNTensorK K (fun _ : Fin 6 => Fin 2) (theta222Inc e) :=
    fun e y => (f₀ e (fun l => if h : l ∈ theta222Inc e then y ⟨l, h⟩ else 0) : K)
  let T₁ : ∀ e : Fin 5, HNTensorK K (fun _ : Fin 6 => Fin 2) (theta222Inc e) :=
    fun e y => (f₁ e (fun l => if h : l ∈ theta222Inc e then y ⟨l, h⟩ else 0) : K)
  refine ⟨fun _ => Fin 2, fun _ => inferInstance, fun _ => inferInstance, fun _ => by simp,
    T₀, T₁, ?_, ?_⟩
  · intro A hA; rcases hMatch A hA with ⟨sMask, rfl, hOk⟩; funext x
    rw [t222EvalInt2_eq_evalSubTNK (K := K) f₀ hLoc₀ sMask x,
        t222EvalInt2_eq_evalSubTNK (K := K) f₁ hLoc₁ sMask x]
    let xMask : Nat := ∑ l : ↥(boundaryLegs theta222Inc (maskToFinset5 sMask)),
      if (x l).val = 1 then 1 <<< l.val.val else 0
    have hxLt : xMask < 64 := by
      have h1 : xMask ≤ ∑ l : Fin 6, 1 <<< l.val := by
        unfold xMask
        calc (∑ l : ↥(boundaryLegs theta222Inc (maskToFinset5 sMask)),
                if (x l).val = 1 then 1 <<< l.val.val else 0)
            ≤ ∑ l : ↥(boundaryLegs theta222Inc (maskToFinset5 sMask)), (1 <<< l.val.val) :=
              Finset.sum_le_sum fun l _ => by
                split_ifs
                · exact le_rfl
                · exact Nat.zero_le _
          _ = ∑ l ∈ boundaryLegs theta222Inc (maskToFinset5 sMask), (1 <<< l.val) :=
              Finset.sum_coe_sort _ (fun l : Fin 6 => 1 <<< l.val)
          _ ≤ ∑ l : Fin 6, (1 <<< l.val) := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have h2 : (∑ l : Fin 6, 1 <<< l.val) = 63 := by decide
      omega
    have hxZero : (xMask &&& (63 ^^^ t222BdryMask sMask)) = 0 := by
      have hZeroL : ∀ l : Fin 6,
          (xMask.testBit l.val && ((63 : Nat).testBit l.val ^^ (t222BdryMask sMask).testBit l.val)) = false := by
        intro l
        have h63 : (63 : Nat).testBit l.val = true := by fin_cases l <;> decide
        by_cases hB : l ∈ boundaryLegs theta222Inc (maskToFinset5 sMask)
        · have hbm : (t222BdryMask sMask).testBit l.val = true := by
            have hFold : ∀ (xs : List (Fin 6)) (acc : Nat),
                (xs.foldl (fun a e =>
                  if sMask.testBit (t222Ep1N e.val) != sMask.testBit (t222Ep2N e.val) then
                    a ||| (1 <<< e.val) else a) acc).testBit l.val = true ↔
                acc.testBit l.val = true ∨
                  (l ∈ xs ∧ (sMask.testBit (t222Ep1N l.val) != sMask.testBit (t222Ep2N l.val)) = true) := by
              intro xs; induction xs with
              | nil => intro acc; simp
              | cons e es ih =>
                intro acc; simp only [List.foldl_cons, List.mem_cons]; rw [ih]
                by_cases he : (sMask.testBit (t222Ep1N e.val) != sMask.testBit (t222Ep2N e.val)) = true
                · simp only [he, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true]
                  have hSh : (1 <<< e.val).testBit l.val = true ↔ l = e := by
                    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm, Fin.ext_iff]
                  rw [hSh]; constructor
                  · rintro ((h1 | rfl) | ⟨hk, h2⟩); exact Or.inl h1; exact Or.inr ⟨Or.inl rfl, he⟩; exact Or.inr ⟨Or.inr hk, h2⟩
                  · rintro (h1 | ⟨rfl | hk, h2⟩); exact Or.inl (Or.inl h1); exact Or.inl (Or.inr rfl); exact Or.inr ⟨hk, h2⟩
                · simp only [he]; constructor
                  · rintro (h1 | ⟨hk, h2⟩); exact Or.inl h1; exact Or.inr ⟨Or.inr hk, h2⟩
                  · rintro (h1 | ⟨rfl | hk, h2⟩); exact Or.inl h1; exact absurd h2 he; exact Or.inr ⟨hk, h2⟩
            unfold t222BdryMask; rw [hFold (List.finRange 6) 0]; right
            refine ⟨List.mem_finRange l, ?_⟩
            rw [mem_boundaryLegs_iff theta222_isDegTwo] at hB
            simp only [maskToFinset5, Finset.mem_filter, Finset.mem_univ, true_and] at hB
            have h1 : t222Ep1N l.val = (t222Ep1 l).val := by fin_cases l <;> rfl
            have h2 : t222Ep2N l.val = (t222Ep2 l).val := by fin_cases l <;> rfl
            rw [h1, h2]; rcases hB with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]
          rw [h63, hbm]; simp
        · have hx0 : xMask.testBit l.val = false := by
            let c : Fin 6 → Bool := fun j =>
              if hj : j ∈ boundaryLegs theta222Inc (maskToFinset5 sMask) then decide ((x ⟨j, hj⟩).val = 1) else false
            have hEq : xMask = ∑ j : Fin 6, if c j then 1 <<< j.val else 0 := by
              unfold xMask
              rw [← Finset.sum_subset (Finset.subset_univ (boundaryLegs theta222Inc (maskToFinset5 sMask)))]
              · refine Finset.sum_bij (fun (j : ↥(boundaryLegs theta222Inc (maskToFinset5 sMask))) _ => j.val)
                  (fun j _ => j.2) (fun _ _ _ _ h => Subtype.ext h)
                  (fun j hj => ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)
                  (fun j _ => by simp [c, j.2])
              · intro j _ hj; simp [c, hj]
            have hSum6 : (∑ j : Fin 6, if c j then 1 <<< j.val else 0) =
                (if c 0 then 1 else 0) + (if c 1 then 2 else 0) + (if c 2 then 4 else 0) +
                (if c 3 then 8 else 0) + (if c 4 then 16 else 0) + (if c 5 then 32 else 0) := by
              rw [Fin.sum_univ_six]; rfl
            have h6 : ∀ (c0 c1 c2 c3 c4 c5 : Bool) (j : Fin 6),
                ((if c0 then 1 else 0) + (if c1 then 2 else 0) + (if c2 then 4 else 0) +
                 (if c3 then 8 else 0) + (if c4 then 16 else 0) + (if c5 then 32 else 0)).testBit j.val =
                match j with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 := by decide
            have hRes := h6 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) l
            have hGoal : ((if c 0 then 1 else 0) + (if c 1 then 2 else 0) + (if c 2 then 4 else 0) +
                (if c 3 then 8 else 0) + (if c 4 then 16 else 0) + (if c 5 then 32 else 0)).testBit l.val = c l := by
              rw [hRes]; fin_cases l <;> rfl
            rw [hEq, hSum6, hGoal]; simp [c, hB]
          rw [hx0]; rfl
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      by_cases hk : k < 6
      · exact hZeroL ⟨k, hk⟩
      · have hx0 : xMask.testBit k = false := testBit_eq_false_of_lt_two_pow (n := 6) hxLt (by omega)
        rw [hx0]; rfl
    unfold t222ScopeMatch2 at hOk
    have hAll := allPow2_sound_local _ 6 0 hOk xMask (Nat.zero_le _) hxLt
    simp only [hxZero, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hAll
    rw [hAll]
  · intro hEq
    have hx := congrFun hEq emptyLegAssign
    unfold evalFullTNK at hx
    have h31 : maskToFinset5 31 = Finset.univ := by decide
    have hB31 : boundaryLegs theta222Inc (maskToFinset5 31) = ∅ := by rw [h31, boundaryLegs_univ]
    have hEv : ∀ (f : Fin 5 → (Fin 6 → Fin 2) → Int)
        (hL : ∀ e w₁ w₂, (∀ l ∈ theta222Inc e, w₁ l = w₂ l) → f e w₁ = f e w₂),
        evalSubTNK (Dom := fun _ : Fin 6 => Fin 2) theta222Inc
          (fun e y => (f e (fun l => if h : l ∈ theta222Inc e then y ⟨l, h⟩ else 0) : K))
          Finset.univ ∅ emptyLegAssign = ((t222EvalInt2 f 31 0 : Int) : K) := by
      intro f hL
      rw [evalSubTNK_congr_set theta222Inc _ h31.symm hB31.symm]
      let x0 : LegAssign (fun _ : Fin 6 => Fin 2) (boundaryLegs theta222Inc (maskToFinset5 31)) :=
        castLeg hB31.symm emptyLegAssign
      have hz := t222EvalInt2_eq_evalSubTNK (K := K) f hL 31 x0
      have h0s : (∑ l : ↥(boundaryLegs theta222Inc (maskToFinset5 31)),
          if (x0 l).val = 1 then 1 <<< l.val.val else 0) = 0 := by
        apply Finset.sum_eq_zero; intro ⟨l, hl⟩ _; rw [hB31] at hl; exact False.elim (Finset.notMem_empty l hl)
      simpa only [h0s] using hz
    rw [hEv f₀ hLoc₀, hEv f₁ hLoc₁] at hx
    exact hSep hx

/-- Helper to pack a `Θ(2,2,2)` width-2 integer twin from `(l0, l1, r0, r1, M1_world1, M2_world1)`
with arm `0 (A)` always `I_2` (`M0 = I_2`) and world-0 midpoints always `I_2`. -/
def mkT222Int2 (l0 l1 r0 r1 m1 m2 : List Int) (world : Bool) (e : Fin 5) (w : Fin 6 → Fin 2) : Int :=
  match e with
  | 0 => (if world then l1 else l0).getD ((w 0).val + 2 * (w 1).val + 4 * (w 2).val) 0
  | 1 => (if world then r1 else r0).getD ((w 3).val + 2 * (w 4).val + 4 * (w 5).val) 0
  | 2 => if w 0 == w 3 then 1 else 0
  | 3 => if world then m1.getD (2 * (w 1).val + (w 4).val) 0 else if w 1 == w 4 then 1 else 0
  | 4 => if world then m2.getD (2 * (w 2).val + (w 5).val) 0 else if w 2 == w 5 then 1 else 0

private lemma mkT222Int2_loc (l0 l1 r0 r1 m1 m2 : List Int) (world : Bool) :
    ∀ (e : Fin 5) (w₁ w₂ : Fin 6 → Fin 2),
      (∀ l ∈ theta222Inc e, w₁ l = w₂ l) →
      mkT222Int2 l0 l1 r0 r1 m1 m2 world e w₁ = mkT222Int2 l0 l1 r0 r1 m1 m2 world e w₂ := by
  intro e w₁ w₂ h
  fin_cases e
  · simp [mkT222Int2, h 0 (by decide), h 1 (by decide), h 2 (by decide)]
  · simp [mkT222Int2, h 3 (by decide), h 4 (by decide), h 5 (by decide)]
  · simp [mkT222Int2, h 0 (by decide), h 3 (by decide)]
  · simp [mkT222Int2, h 1 (by decide), h 4 (by decide)]
  · simp [mkT222Int2, h 2 (by decide), h 5 (by decide)]

/-- The 4 width-2 integer twins covering the non-`ℤ₂` midpoint-observed maximal negative orbits:
- `648705` (`ℤ₃` companion, targets `6 vs -3`)
- `16123393` (`ℤ₃` companion, targets `6 vs -3`)
- `10510433` (integer twin, targets `-2 vs 2`)
- `2647553` (integer twin, targets `-2 vs 2`). -/
def t222Wit648705 := mkT222Int2
  [2, -1, -1, -1, -1, -1, -1, 2] [-1, -1, -1, 2, -1, 2, 2, -1]
  [0, -1, -1, -1, -1, -1, -1, 0] [-1, 0, 0, 1, 0, 1, 1, 1]
  [0, -1, 1, -1] [0, -1, 1, -1]

def t222Wit16123393 := mkT222Int2
  [2, -1, -1, -1, -1, -1, -1, 2] [-1, -1, -1, 2, -1, 2, 2, -1]
  [0, -1, -1, -1, -1, -1, -1, 0] [1, 1, 1, 0, 1, 0, 0, -1]
  [0, -1, 1, -1] [0, -1, 1, -1]

def t222Wit10510433 := mkT222Int2
  [-1, -1, 1, -1, 1, 0, 0, -1] [1, -1, 1, 1, 0, -1, -1, 0]
  [-2, 3, 1, 2, 0, -3, 3, 0] [-1, -2, -2, 3, -3, 0, 0, -3]
  [0, 1, -1, 0] [0, 1, 1, 0]

def t222Wit2647553 := mkT222Int2
  [-1, -1, 1, -1, 1, 0, 0, -1] [1, -1, 1, 1, 0, 1, 1, 0]
  [0, 0, 0, 0, -1, -1, -1, 1] [0, 0, 0, 0, 1, -1, -1, -1]
  [0, 1, -1, 0] [1, 0, 0, -1]

private lemma t222Wit4_valid :
    (([4, 25, 29, 10, 14, 18, 22, 7].all (t222ScopeMatch2 (t222Wit648705 false) (t222Wit648705 true))) &&
      (t222EvalInt2 (t222Wit648705 false) 31 0 == 6) && (t222EvalInt2 (t222Wit648705 true) 31 0 == -3)) &&
    (([4, 25, 29, 26, 30, 11, 15, 19, 23].all (t222ScopeMatch2 (t222Wit16123393 false) (t222Wit16123393 true))) &&
      (t222EvalInt2 (t222Wit16123393 false) 31 0 == 6) && (t222EvalInt2 (t222Wit16123393 true) 31 0 == -3)) &&
    (([4, 9, 13, 10, 14, 15, 23].all (t222ScopeMatch2 (t222Wit10510433 false) (t222Wit10510433 true))) &&
      (t222EvalInt2 (t222Wit10510433 false) 31 0 == -2) && (t222EvalInt2 (t222Wit10510433 true) 31 0 == 2)) &&
    (([4, 25, 29, 10, 14, 7, 15].all (t222ScopeMatch2 (t222Wit2647553 false) (t222Wit2647553 true))) &&
      (t222EvalInt2 (t222Wit2647553 false) 31 0 == -2) && (t222EvalInt2 (t222Wit2647553 true) 31 0 == 2)) = true := by
  decide

/-- The 8 negative orbit representatives encoded as `(pm13, allow26, allow28)` in `scopeMask13` bits. -/
def midNeg8 : List (Nat × Bool × Bool) :=
  [ (2157, false, false), -- 0: 2047 (Z2 [0,1,0,0,0])
    (695,  true,  false), -- 1: 3700859 (Z2 [0,0,0,0,1])
    (6996, true,  false), -- 2: 4163459 (Z2 [1,1,0,0,1])
    (3969, true,  true),  -- 3: 15853081 (Z2 [0,1,0,1,1])
    (2448, false, false), -- 4: 648705 (Z3 twin)
    (7680, true,  true),  -- 5: 16123393 (Z3 twin)
    (1696, false, false), -- 6: 10510433 (W2 twin)
    (2704, false, false)  -- 7: 2647553 (W2 twin)
  ]

/-- Action of `t222Sym4Site s` on 4-bit `theta122` scope masks and 13-bit `scopeMask13` menus. -/
def sym4M4 (s m4 : Nat) : Nat :=
  let L := m4 &&& 1; let R := (m4 >>> 1) &&& 1
  let B := (m4 >>> 2) &&& 1; let C := (m4 >>> 3) &&& 1
  let (B', C') := if s == 1 || s == 3 then (C, B) else (B, C)
  let (L', R') := if s == 2 || s == 3 then (R, L) else (L, R)
  L' ||| (R' <<< 1) ||| (B' <<< 2) ||| (C' <<< 3)

def sym4Idx13 (s j : Nat) : Nat :=
  let m4 := sym4M4 s (scopeMask13 j)
  match m4 with
  | 1 => 0 | 2 => 1 | 4 => 2 | 8 => 3 | 3 => 4 | 5 => 5 | 9 => 6
  | 6 => 7 | 10 => 8 | 7 => 9 | 11 => 10 | 13 => 11 | 14 => 12 | _ => 0

def sym4Pm13 (s pm : Nat) : Nat :=
  (List.finRange 13).foldl (fun acc j =>
    if pm.testBit j.val then acc ||| (1 <<< sym4Idx13 s j.val) else acc) 0

/-- Check whether `(pm, h26, h28)` is covered by one of the 8 negative orbit reps under `s < 4`. -/
def midNegCovered (pm : Nat) (h26 h28 : Bool) : Bool :=
  midNeg8.any (fun r =>
    (List.finRange 4).any (fun s =>
      let p := sym4Pm13 s.val r.1
      let b26 := if s.val == 1 || s.val == 3 then r.2.2 else r.2.1
      let b28 := if s.val == 1 || s.val == 3 then r.2.1 else r.2.2
      ((pm &&& p) == pm) && (!h26 || b26) && (!h28 || b28)))

def midSpecial6 : List Nat := [4656, 2704, 5200, 3344, 1696, 1856]

/-- Exact 0.001-second kernel check of all 41 non-special `sepMasksLit` and all `6 × 15 = 90`
proper subsets of the 6 special masks! -/
private lemma midNeg_covers_sepMasksLit :
    sepMasksLit.all (fun sm =>
      if midSpecial6.any (fun x => x == sm) then
        -- Every proper subset of `sm` is covered even with full `h26, h28`!
        let bits := (List.finRange 13).filter (fun j => sm.testBit j.val)
        (List.finRange 15).all (fun k =>
          let sub := (List.finRange bits.length).foldl (fun acc idx =>
            if k.val.testBit idx.val then acc ||| (1 <<< (bits.get idx).val) else acc) 0
          midNegCovered sub (sub.testBit 9) (sub.testBit 10))
      else
        midNegCovered sm (sm.testBit 9) (sm.testBit 10)) = true := by
  decide

/-- Helper: every one of the 8 negative orbit reps has `TwinLE ℚ theta222Inc P 2` whenever
`{2} ∈ P`, `{0,1,3,4} ∉ P`, `premMask13 (exactPremSet _ (projA P)) ⊆ rep.pm13`, and
`(h26 → rep.allow26) ∧ (h28 → rep.allow28)`! -/
private lemma midNegRep_twinLE_rat {P : Finset (Finset (Fin 5))}
    (hProp : ∀ S ∈ P, S ≠ Finset.univ)
    (hConn : ∀ S ∈ P, IsFactorConn theta222Inc S)
    (hNo30 : ({0, 1, 3, 4} : Finset (Fin 5)) ∉ P)
    {ri : Fin 8}
    (hSub : (premMask13 (exactPremSet TCMultiPortNoGoAndTheta122.theta122Inc (projA P)) &&&
      (midNeg8.get ⟨ri.val, ri.2⟩).1) =
      premMask13 (exactPremSet TCMultiPortNoGoAndTheta122.theta122Inc (projA P)))
    (h26 : ({0, 1, 3} : Finset (Fin 5)) ∈ P → (midNeg8.get ⟨ri.val, ri.2⟩).2.1 = true)
    (h28 : ({0, 1, 4} : Finset (Fin 5)) ∈ P → (midNeg8.get ⟨ri.val, ri.2⟩).2.2 = true) :
    TwinLE ℚ theta222Inc P 2 := by
  -- Helper: any `S ∈ P` has `S = {2}` OR `collapseA S` is a bit of `rep.pm13`!
  have hMemRep : ∀ S ∈ P, S = {2} ∨
      ∃ j < 13, scopeMask13 j = fin4Mask (collapseA S) ∧
        (midNeg8.get ⟨ri.val, ri.2⟩).1.testBit j = true := by
    intro S hSP
    by_cases hS2 : S = {2}
    · exact Or.inl hS2
    · right
      have hNe30 : S ≠ {0, 1, 3, 4} := fun h => hNo30 (h ▸ hSP)
      rcases collapseA_proper_conn (hProp S hSP) (hConn S hSP) hS2 hNe30 with ⟨hCP, hCC⟩
      rcases theta122_properConn_mem_scopeMask13 hCP hCC with ⟨j, hj, hmj⟩
      have hInProj : collapseA S ∈ projA P :=
        Finset.mem_image.mpr ⟨S, Finset.mem_erase.mpr ⟨hS2, hSP⟩, rfl⟩
      have hInPrem : (collapseA S, boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc (collapseA S)) ∈
          exactPremSet TCMultiPortNoGoAndTheta122.theta122Inc (projA P) :=
        Finset.mem_image.mpr ⟨collapseA S, hInProj, rfl⟩
      have hBitP : (premMask13 (exactPremSet TCMultiPortNoGoAndTheta122.theta122Inc (projA P))).testBit j = true :=
        (testBit_premMask13 _ hj).mpr ⟨_, hInPrem, hmj.symm⟩
      have hBitR : (midNeg8.get ⟨ri.val, ri.2⟩).1.testBit j = true := by
        have hEq := congrArg (fun n => n.testBit j) hSub
        rw [Nat.testBit_and, hBitP, Bool.true_and] at hEq; exact hEq
      exact ⟨j, hj, hmj, hBitR⟩
  -- For any sign vector `b : Fin 5 → Bool` with `b 2 = false`, check via `twinLE_one_of_signVec`!
  have hSignHelper : ∀ (b : Fin 5 → Bool), b 2 = false →
      (∑ e : Fin 5, if b e then (1 : ℕ) else 0) % 2 = 1 →
      (∀ j : Fin 13, (midNeg8.get ⟨ri.val, ri.2⟩).1.testBit j.val = true →
        (∑ e ∈ maskToFinset5 (
          (if (scopeMask13 j.val).testBit 0 then 1 else 0) +
          (if (scopeMask13 j.val).testBit 1 then 2 else 0) +
          (if (scopeMask13 j.val).testBit 2 then 8 else 0) +
          (if (scopeMask13 j.val).testBit 3 then 16 else 0)),
          if b e then (1 : ℕ) else 0) % 2 = 0) →
      TwinLE ℚ theta222Inc P 2 := by
    intro b hb2 hFull hAllJ
    apply TwinLE.mono_dim (d₁ := 1) (by omega)
    apply twinLE_one_of_signVec (K := ℚ) (by norm_num) b _ hFull
    intro S hSP
    rcases hMemRep S hSP with rfl | ⟨j, hj, hmj, hBitR⟩
    · simp [Finset.filter_singleton, hb2]
    · have hSumS : (∑ e ∈ S, if b e then (1 : ℕ) else 0) =
          ∑ e ∈ maskToFinset5 (
            (if (scopeMask13 j).testBit 0 then 1 else 0) +
            (if (scopeMask13 j).testBit 1 then 2 else 0) +
            (if (scopeMask13 j).testBit 2 then 8 else 0) +
            (if (scopeMask13 j).testBit 3 then 16 else 0)), if b e then (1 : ℕ) else 0 := by
        have hEqSet : S.erase 2 = maskToFinset5 (
            (if (scopeMask13 j).testBit 0 then 1 else 0) +
            (if (scopeMask13 j).testBit 1 then 2 else 0) +
            (if (scopeMask13 j).testBit 2 then 8 else 0) +
            (if (scopeMask13 j).testBit 3 then 16 else 0)) := by
          have hBit4 : ∀ v : Fin 4, (scopeMask13 j).testBit v.val = true ↔
              (match v with | 0 => (0 : Fin 5) ∈ S | 1 => (1 : Fin 5) ∈ S | 2 => (3 : Fin 5) ∈ S | 3 => (4 : Fin 5) ∈ S) := by
            intro v; rw [hmj]
            have h := fin4Mask_bit (collapseA S) v
            rw [TCMultiPortNoGoAndTheta122.shr_and_one_eq_testBit] at h
            rw [h, decide_eq_true_eq]; fin_cases v <;> simp [collapseA]
          ext e
          simp only [Finset.mem_erase, maskToFinset5, Finset.mem_filter, Finset.mem_univ, true_and]
          have h4b : ∀ (c0 c1 c2 c3 : Bool) (u : Fin 5),
              ((if c0 then 1 else 0) + (if c1 then 2 else 0) + (if c2 then 8 else 0) +
               (if c3 then 16 else 0)).testBit u.val =
              match u with | 0 => c0 | 1 => c1 | 2 => false | 3 => c2 | 4 => c3 := by decide
          rw [h4b]
          fin_cases e
          · simpa using (hBit4 0).symm
          · simpa using (hBit4 1).symm
          · simp
          · simpa using (hBit4 2).symm
          · simpa using (hBit4 3).symm
        rw [← hEqSet]
        by_cases h2S : (2 : Fin 5) ∈ S
        · rw [← Finset.add_sum_erase S _ h2S]; simp [hb2]
        · rw [Finset.erase_eq_of_notMem h2S]
      rw [hSumS]; exact hAllJ ⟨j, hj⟩ hBitR
  -- Helper for width-2 integer twins:
  have hW2Helper : ∀ (f₀ f₁ : Fin 5 → (Fin 6 → Fin 2) → Int)
      (hL₀ : ∀ e w₁ w₂, (∀ l ∈ theta222Inc e, w₁ l = w₂ l) → f₀ e w₁ = f₀ e w₂)
      (hL₁ : ∀ e w₁ w₂, (∀ l ∈ theta222Inc e, w₁ l = w₂ l) → f₁ e w₁ = f₁ e w₂)
      (allowedMasks : List Nat),
      (∀ s ∈ allowedMasks, t222ScopeMatch2 f₀ f₁ s = true) →
      (t222EvalInt2 f₀ 31 0 ≠ t222EvalInt2 f₁ 31 0) →
      (4 ∈ allowedMasks) →
      (∀ j : Fin 13, (midNeg8.get ⟨ri.val, ri.2⟩).1.testBit j.val = true →
        let mBase := (if (scopeMask13 j.val).testBit 0 then 1 else 0) +
                     (if (scopeMask13 j.val).testBit 1 then 2 else 0) +
                     (if (scopeMask13 j.val).testBit 2 then 8 else 0) +
                     (if (scopeMask13 j.val).testBit 3 then 16 else 0)
        (mBase + 4 ∈ allowedMasks) ∧
        (((mBase != 3 && mBase != 11 && mBase != 19) ||
          (mBase == 11 && (midNeg8.get ⟨ri.val, ri.2⟩).2.1) ||
          (mBase == 19 && (midNeg8.get ⟨ri.val, ri.2⟩).2.2)) → mBase ∈ allowedMasks)) →
      TwinLE ℚ theta222Inc P 2 := by
    intro f₀ f₁ hL₀ hL₁ allowedMasks hAllOk hNeT h4In hAllowJ
    apply twinLE_two_of_t222Int2 f₀ f₁ hL₀ hL₁ P _ (Int.cast_injective.ne hNeT)
    intro S hSP
    rcases hMemRep S hSP with rfl | ⟨j, hj, hmj, hBitR⟩
    · exact ⟨4, by decide, hAllOk 4 h4In⟩
    · let mBase := (if (scopeMask13 j).testBit 0 then 1 else 0) +
                   (if (scopeMask13 j).testBit 1 then 2 else 0) +
                   (if (scopeMask13 j).testBit 2 then 8 else 0) +
                   (if (scopeMask13 j).testBit 3 then 16 else 0)
      have hSErase : S.erase 2 = maskToFinset5 mBase := by
        have hBit4 : ∀ v : Fin 4, (scopeMask13 j).testBit v.val = true ↔
            (match v with | 0 => (0 : Fin 5) ∈ S | 1 => (1 : Fin 5) ∈ S | 2 => (3 : Fin 5) ∈ S | 3 => (4 : Fin 5) ∈ S) := by
          intro v; rw [hmj]
          have h := fin4Mask_bit (collapseA S) v
          rw [TCMultiPortNoGoAndTheta122.shr_and_one_eq_testBit] at h
          rw [h, decide_eq_true_eq]; fin_cases v <;> simp [collapseA]
        ext e; simp only [Finset.mem_erase, maskToFinset5, Finset.mem_filter, Finset.mem_univ, true_and, mBase]
        have h4b : ∀ (c0 c1 c2 c3 : Bool) (u : Fin 5),
            ((if c0 then 1 else 0) + (if c1 then 2 else 0) + (if c2 then 8 else 0) +
             (if c3 then 16 else 0)).testBit u.val =
            match u with | 0 => c0 | 1 => c1 | 2 => false | 3 => c2 | 4 => c3 := by decide
        rw [h4b]; fin_cases e
        · simpa using (hBit4 0).symm
        · simpa using (hBit4 1).symm
        · simp
        · simpa using (hBit4 2).symm
        · simpa using (hBit4 3).symm
      rcases hAllowJ ⟨j, hj⟩ hBitR with ⟨hPlus4, hBaseOk⟩
      by_cases h2S : (2 : Fin 5) ∈ S
      · have hSEq : S = maskToFinset5 (mBase + 4) := by
          have hIns : S = insert 2 (S.erase 2) := (Finset.insert_erase h2S).symm
          rw [hIns, hSErase]
          ext e; simp only [Finset.mem_insert, maskToFinset5, Finset.mem_filter, Finset.mem_univ, true_and, mBase]
          have h4p : ∀ (c0 c1 c2 c3 : Bool) (u : Fin 5),
              ((if c0 then 1 else 0) + (if c1 then 2 else 0) + (if c2 then 8 else 0) +
               (if c3 then 16 else 0) + 4).testBit u.val =
              match u with | 0 => c0 | 1 => c1 | 2 => true | 3 => c2 | 4 => c3 := by decide
          have h4b : ∀ (c0 c1 c2 c3 : Bool) (u : Fin 5),
              ((if c0 then 1 else 0) + (if c1 then 2 else 0) + (if c2 then 8 else 0) +
               (if c3 then 16 else 0)).testBit u.val =
              match u with | 0 => c0 | 1 => c1 | 2 => false | 3 => c2 | 4 => c3 := by decide
          rw [h4p, h4b]; fin_cases e <;> simp
        exact ⟨mBase + 4, hSEq, hAllOk _ hPlus4⟩
      · have hSEq : S = maskToFinset5 mBase := by rw [← hSErase, Finset.erase_eq_of_notMem h2S]
        have hNot3 : mBase ≠ 3 := by
          intro h3; rw [h3] at hSEq
          have hS01 : S = {0, 1} := hSEq.trans (by decide)
          -- `{0, 1}` is disconnected in `theta222Inc`!
          have hC := hConn S hSP; rw [hS01] at hC
          have hp := hC.2 0 (by decide) 1 (by decide)
          have hStay : ∀ a : Fin 5, Relation.ReflTransGen
              (fun x y => x ∈ ({0, 1} : Finset (Fin 5)) ∧ y ∈ ({0, 1} : Finset (Fin 5)) ∧ FactorAdj theta222Inc x y) 0 a → a = 0 := by
            intro a h; induction h with
            | refl => rfl
            | @tail x y _ hxy ih =>
              subst ih; rcases hxy with ⟨_, hy, l, hl⟩
              have h1 := (Finset.mem_inter.mp hl).1; have h2 := (Finset.mem_inter.mp hl).2
              rcases Finset.mem_insert.mp hy with rfl | hy1
              · rfl
              · rw [Finset.mem_singleton.mp hy1] at h2; exfalso; fin_cases l <;> simp [theta222Inc] at h1 h2
          exact absurd (hStay 1 hp) (by decide)
        have hCond : ((mBase != 3 && mBase != 11 && mBase != 19) ||
            (mBase == 11 && (midNeg8.get ⟨ri.val, ri.2⟩).2.1) ||
            (mBase == 19 && (midNeg8.get ⟨ri.val, ri.2⟩).2.2)) = true := by
          by_cases h11 : mBase = 11
          · have hS26 : S = {0, 1, 3} := hSEq.trans (h11 ▸ by decide)
            have ha := h26 (hS26 ▸ hSP); rw [h11, ha]; simp
          · by_cases h19 : mBase = 19
            · have hS28 : S = {0, 1, 4} := hSEq.trans (h19 ▸ by decide)
              have ha := h28 (hS28 ▸ hSP); rw [h19, ha]; simp
            · simp [hNot3, h11, h19]
        exact ⟨mBase, hSEq, hAllOk _ (hBaseOk hCond)⟩
  have hw4 := t222Wit4_valid
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hw4
  fin_cases ri
  · -- 0: 2047 (sign [0,1,0,0,0])
    exact hSignHelper (fun e => e == 1) rfl (by decide) (by decide)
  · -- 1: 3700859 (sign [0,0,0,0,1])
    exact hSignHelper (fun e => e == 4) rfl (by decide) (by decide)
  · -- 2: 4163459 (sign [1,1,0,0,1])
    exact hSignHelper (fun e => e == 0 || e == 1 || e == 4) rfl (by decide) (by decide)
  · -- 3: 15853081 (sign [0,1,0,1,1])
    exact hSignHelper (fun e => e == 1 || e == 3 || e == 4) rfl (by decide) (by decide)
  · -- 4: 648705 (Z3 twin)
    exact hW2Helper (t222Wit648705 false) (t222Wit648705 true)
      (mkT222Int2_loc _ _ _ _ _ _ false) (mkT222Int2_loc _ _ _ _ _ _ true)
      [4, 25, 29, 10, 14, 18, 22, 7] hw4.1.1.1.1.1 (by rw [hw4.1.1.1.1.2, hw4.1.1.1.2]; decide) (by decide) (by decide)
  · -- 5: 16123393 (Z3 twin)
    exact hW2Helper (t222Wit16123393 false) (t222Wit16123393 true)
      (mkT222Int2_loc _ _ _ _ _ _ false) (mkT222Int2_loc _ _ _ _ _ _ true)
      [4, 25, 29, 26, 30, 11, 15, 19, 23] hw4.1.1.2.1.1 (by rw [hw4.1.1.2.1.2, hw4.1.1.2.2]; decide) (by decide) (by decide)
  · -- 6: 10510433 (W2 twin)
    exact hW2Helper (t222Wit10510433 false) (t222Wit10510433 true)
      (mkT222Int2_loc _ _ _ _ _ _ false) (mkT222Int2_loc _ _ _ _ _ _ true)
      [4, 9, 13, 10, 14, 15, 23] hw4.1.2.1.1 (by rw [hw4.1.2.1.2, hw4.1.2.2]; decide) (by decide) (by decide)
  · -- 7: 2647553 (W2 twin)
    exact hW2Helper (t222Wit2647553 false) (t222Wit2647553 true)
      (mkT222Int2_loc _ _ _ _ _ _ false) (mkT222Int2_loc _ _ _ _ _ _ true)
      [4, 25, 29, 10, 14, 7, 15] hw4.2.1.1 (by rw [hw4.2.1.2, hw4.2.2]; decide) (by decide) (by decide)

/-- Symmetry action of `t222Sym4Site s` on `premMask13 (exactPremSet _ (projA P))`. -/
private lemma projA_sym4_premMask13 (s : Fin 4) (P : Finset (Finset (Fin 5))) :
    let Ps := P.image (fun A => A.map (t222Sym4Site s.val).toEmbedding)
    premMask13 (exactPremSet TCMultiPortNoGoAndTheta122.theta122Inc (projA Ps)) =
      sym4Pm13 s.val (premMask13 (exactPremSet TCMultiPortNoGoAndTheta122.theta122Inc (projA P))) := by
  intro Ps
  have hIdxInvol : ∀ (t : Fin 4) (j : Fin 13), sym4Idx13 t.val (sym4Idx13 t.val j.val) = j.val := by decide
  have hIdxLt : ∀ (t : Fin 4) (j : Fin 13), sym4Idx13 t.val j.val < 13 := by decide
  have hSymPmBit : ∀ (pm : Nat) (k : Fin 13),
      (sym4Pm13 s.val pm).testBit k.val = pm.testBit (sym4Idx13 s.val k.val) := by
    intro pm k
    have hFold : ∀ (xs : List (Fin 13)) (acc : Nat),
        (xs.foldl (fun a j => if pm.testBit j.val then a ||| (1 <<< sym4Idx13 s.val j.val) else a) acc).testBit k.val = true ↔
        acc.testBit k.val = true ∨ (∃ j ∈ xs, pm.testBit j.val = true ∧ sym4Idx13 s.val j.val = k.val) := by
      intro xs; induction xs with
      | nil => intro acc; simp
      | cons j js ih =>
        intro acc; simp only [List.foldl_cons, List.mem_cons]; rw [ih]
        by_cases hj : pm.testBit j.val = true
        · simp only [hj, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true]
          have hSh : (1 <<< sym4Idx13 s.val j.val).testBit k.val = true ↔ sym4Idx13 s.val j.val = k.val := by
            rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
          rw [hSh]; constructor
          · rintro ((h1 | h2) | ⟨i, hi, hp, he⟩)
            · exact Or.inl h1
            · exact Or.inr ⟨j, Or.inl rfl, hj, h2⟩
            · exact Or.inr ⟨i, Or.inr hi, hp, he⟩
          · rintro (h1 | ⟨i, rfl | hi, hp, he⟩)
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr he)
            · exact Or.inr ⟨i, hi, hp, he⟩
        · simp only [hj]; constructor
          · rintro (h1 | ⟨i, hi, hp, he⟩); exact Or.inl h1; exact Or.inr ⟨i, Or.inr hi, hp, he⟩
          · rintro (h1 | ⟨i, rfl | hi, hp, he⟩); exact Or.inl h1; exact absurd hp hj; exact Or.inr ⟨i, hi, hp, he⟩
    have hIff := hFold (List.finRange 13) 0
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_finRange, true_and] at hIff
    have hEx : (∃ j : Fin 13, pm.testBit j.val = true ∧ sym4Idx13 s.val j.val = k.val) ↔
        pm.testBit (sym4Idx13 s.val k.val) = true := by
      constructor
      · rintro ⟨j, hj, hEq⟩
        have hInv := hIdxInvol s j; rw [hEq] at hInv; rw [hInv]; exact hj
      · intro hk
        exact ⟨⟨sym4Idx13 s.val k.val, hIdxLt s k⟩, hk, hIdxInvol s k⟩
    rw [hEx] at hIff
    change (sym4Pm13 s.val pm).testBit k.val = true ↔ _ at hIff
    cases ha : (sym4Pm13 s.val pm).testBit k.val <;> cases hb : pm.testBit (sym4Idx13 s.val k.val) <;>
      simp [ha, hb] at hIff ⊢
  have hSymPmLt : ∀ pm, sym4Pm13 s.val pm < 8192 := by
    intro pm
    have hF : ∀ (xs : List (Fin 13)) (acc : Nat), acc < 8192 →
        xs.foldl (fun a j => if pm.testBit j.val then a ||| (1 <<< sym4Idx13 s.val j.val) else a) acc < 8192 := by
      intro xs; induction xs with
      | nil => intro acc h; exact h
      | cons j js ih =>
        intro acc h; simp only [List.foldl_cons]; apply ih
        split_ifs
        · exact Nat.or_lt_two_pow (n := 13) h (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) (hIdxLt s j))
        · exact h
    exact hF _ 0 (by omega)
  have hColSym : ∀ A : Finset (Fin 5),
      fin4Mask (collapseA (A.map (t222Sym4Site s.val).toEmbedding)) = sym4M4 s.val (fin4Mask (collapseA A)) := by
    intro A
    have h5 : ∀ (t : Fin 4) (b0 b1 b2 b3 b4 : Bool),
        let S := Finset.univ.filter (fun v : Fin 5 => (match v with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4) = true)
        fin4Mask (collapseA (S.map (t222Sym4Site t.val).toEmbedding)) = sym4M4 t.val (fin4Mask (collapseA S)) := by
      decide
    have hEqA : A = Finset.univ.filter (fun v : Fin 5 =>
        (match v with
         | 0 => decide ((0 : Fin 5) ∈ A) | 1 => decide ((1 : Fin 5) ∈ A) | 2 => decide ((2 : Fin 5) ∈ A)
         | 3 => decide ((3 : Fin 5) ∈ A) | 4 => decide ((4 : Fin 5) ∈ A)) = true) := by
      ext v; fin_cases v <;> simp
    rw [hEqA]; exact h5 s _ _ _ _ _
  have hScopeSym : ∀ (t : Fin 4) (j : Fin 13), scopeMask13 (sym4Idx13 t.val j.val) = sym4M4 t.val (scopeMask13 j.val) := by
    decide
  have hM4Invol : ∀ (t : Fin 4) (m : Fin 16), sym4M4 t.val (sym4M4 t.val m.val) = m.val := by decide
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 13
  · let j : Fin 13 := ⟨k, hk⟩
    change (premMask13 _).testBit j.val = (sym4Pm13 s.val _).testBit j.val
    rw [hSymPmBit]
    have hL := testBit_premMask13 (exactPremSet TCMultiPortNoGoAndTheta122.theta122Inc (projA Ps)) j.2
    have hR := testBit_premMask13 (exactPremSet TCMultiPortNoGoAndTheta122.theta122Inc (projA P)) (hIdxLt s j)
    have hIff : (premMask13 (exactPremSet TCMultiPortNoGoAndTheta122.theta122Inc (projA Ps))).testBit j.val = true ↔
        (premMask13 (exactPremSet TCMultiPortNoGoAndTheta122.theta122Inc (projA P))).testBit (sym4Idx13 s.val j.val) = true := by
      rw [hL, hR]
      simp only [exactPremSet, projA, Finset.mem_image, Finset.mem_erase, Ps]
      constructor
      · rintro ⟨_, ⟨_, ⟨_, ⟨hNe2, ⟨S, hSP, rfl⟩⟩, rfl⟩, rfl⟩, hMask⟩
        have hSNe2 : S ≠ {2} := by
          intro h; subst h; apply hNe2; ext v; fin_cases s <;> fin_cases v <;> decide
        refine ⟨(collapseA S, boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc (collapseA S)),
          ⟨collapseA S, ⟨S, ⟨hSNe2, hSP⟩, rfl⟩, rfl⟩, ?_⟩
        dsimp only at hMask ⊢
        rw [hColSym] at hMask
        rw [hScopeSym s j, ← hMask]
        have hLt16 : fin4Mask (collapseA S) < 16 := by unfold fin4Mask; split_ifs <;> omega
        exact (hM4Invol s ⟨fin4Mask (collapseA S), hLt16⟩).symm
      · rintro ⟨_, ⟨_, ⟨S, ⟨hSNe2, hSP⟩, rfl⟩, rfl⟩, hMask⟩
        have hSNe2' : S.map (t222Sym4Site s.val).toEmbedding ≠ {2} := by
          intro h; apply hSNe2; ext v
          have h2 : t222Sym4Site s.val v ∈ ({2} : Finset (Fin 5)) ↔ v ∈ S := by
            rw [← h, Finset.mem_map]
            exact ⟨fun ⟨u, hu, heq⟩ => (t222Sym4Site s.val).injective heq ▸ hu, fun hv => ⟨v, hv, rfl⟩⟩
          rw [← h2]; fin_cases s <;> fin_cases v <;> decide
        refine ⟨(collapseA (S.map (t222Sym4Site s.val).toEmbedding), _),
          ⟨collapseA _, ⟨_, ⟨hSNe2', ⟨S, hSP, rfl⟩⟩, rfl⟩, rfl⟩, ?_⟩
        dsimp only at hMask ⊢
        rw [hColSym, hMask, hScopeSym s j]
        have hLt16 : scopeMask13 j.val < 16 := by have := j.2; interval_cases j.val <;> decide
        exact hM4Invol s ⟨scopeMask13 j.val, hLt16⟩
    cases ha : (premMask13 _).testBit j.val <;> cases hb : (premMask13 _).testBit (sym4Idx13 s.val j.val) <;>
      simp [ha, hb] at hIff ⊢
  · have h1 : (premMask13 (exactPremSet TCMultiPortNoGoAndTheta122.theta122Inc (projA Ps))).testBit k = false :=
      testBit_eq_false_of_lt_two_pow (n := 13) (premMask13_lt _) (by omega)
    have h2 : (sym4Pm13 s.val (premMask13 (exactPremSet TCMultiPortNoGoAndTheta122.theta122Inc (projA P)))).testBit k = false :=
      testBit_eq_false_of_lt_two_pow (n := 13) (hSymPmLt _) (by omega)
    rw [h1, h2]

/-- Soundness of `midNegCovered` → `TwinLE ℚ theta222Inc P 2`! -/
private lemma midNegCovered_sound {P : Finset (Finset (Fin 5))}
    (hProp : ∀ S ∈ P, S ≠ Finset.univ)
    (hConn : ∀ S ∈ P, IsFactorConn theta222Inc S)
    (hNo30 : ({0, 1, 3, 4} : Finset (Fin 5)) ∉ P)
    (hCov : midNegCovered (premMask13 (exactPremSet TCMultiPortNoGoAndTheta122.theta122Inc (projA P)))
      (decide (({0, 1, 3} : Finset (Fin 5)) ∈ P)) (decide (({0, 1, 4} : Finset (Fin 5)) ∈ P)) = true) :
    TwinLE ℚ theta222Inc P 2 := by
  unfold midNegCovered at hCov
  rw [List.any_eq_true] at hCov
  rcases hCov with ⟨r, hrMem, hsAny⟩
  rw [List.any_eq_true] at hsAny
  rcases hsAny with ⟨s, _, hsOk⟩
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at hsOk
  -- Locate `ri : Fin 8` with `midNeg8.get ri = r`
  have hIdxEx : ∃ ri : Fin 8, midNeg8.get ⟨ri.val, ri.2⟩ = r := by
    simp only [midNeg8, List.mem_cons, List.not_mem_nil, or_false] at hrMem
    rcases hrMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩
  rcases hIdxEx with ⟨ri, rfl⟩
  let Ps := P.image (fun A => A.map (t222Sym4Site s.val).toEmbedding)
  have hIsoConn : ∀ A ∈ Ps, IsFactorConn theta222Inc A := by
    intro A hA; rcases Finset.mem_image.mp hA with ⟨S, hSP, rfl⟩
    rcases hConn S hSP with ⟨⟨u, hu⟩, hPath⟩
    refine ⟨⟨t222Sym4Site s.val u, Finset.mem_map.mpr ⟨u, hu, rfl⟩⟩, fun a ha b hb => ?_⟩
    rcases Finset.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨b₀, hb₀, rfl⟩
    have hp := hPath a₀ ha₀ b₀ hb₀
    clear hb₀ hb
    induction hp with
    | refl => exact .refl
    | @tail x y _ hxy ih =>
      rcases hxy with ⟨hxS, hyS, l, hl⟩
      refine ih.tail ⟨Finset.mem_map.mpr ⟨x, hxS, rfl⟩, Finset.mem_map.mpr ⟨y, hyS, rfl⟩,
        t222Sym4Leg s.val l, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · simp only [Equiv.coe_toEmbedding]; rw [← t222Sym4_inc s x]; exact Finset.mem_map.mpr ⟨l, (Finset.mem_inter.mp hl).1, rfl⟩
      · simp only [Equiv.coe_toEmbedding]; rw [← t222Sym4_inc s y]; exact Finset.mem_map.mpr ⟨l, (Finset.mem_inter.mp hl).2, rfl⟩
  have hIsoProp : ∀ A ∈ Ps, A ≠ Finset.univ := by
    intro A hA hU; rcases Finset.mem_image.mp hA with ⟨S, hSP, rfl⟩
    apply hProp S hSP; ext v
    have hv := Finset.ext_iff.mp hU (t222Sym4Site s.val v)
    simp only [Finset.mem_map, Finset.mem_univ, iff_true, Equiv.coe_toEmbedding] at hv ⊢
    rcases hv with ⟨u, hu, hEq⟩
    exact (t222Sym4Site s.val).injective hEq ▸ hu
  have hIsoNo30 : ({0, 1, 3, 4} : Finset (Fin 5)) ∉ Ps := by
    intro h30; rcases Finset.mem_image.mp h30 with ⟨S, hSP, hEq⟩
    apply hNo30
    have hSEq : S = {0, 1, 3, 4} := by
      ext v
      have hv := Finset.ext_iff.mp hEq (t222Sym4Site s.val v)
      simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hv
      have hL : (∃ a ∈ S, t222Sym4Site s.val a = t222Sym4Site s.val v) ↔ v ∈ S :=
        ⟨fun ⟨a, ha, he⟩ => (t222Sym4Site s.val).injective he ▸ ha, fun hv => ⟨v, hv, rfl⟩⟩
      rw [hL] at hv; rw [hv]; fin_cases s <;> fin_cases v <;> decide
    exact hSEq ▸ hSP
  have hSubPs : (premMask13 (exactPremSet TCMultiPortNoGoAndTheta122.theta122Inc (projA Ps)) &&&
      (midNeg8.get ⟨ri.val, ri.2⟩).1) =
      premMask13 (exactPremSet TCMultiPortNoGoAndTheta122.theta122Inc (projA Ps)) := by
    rw [projA_sym4_premMask13]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and]
    by_cases hk : k < 13
    · have hIdxLt : ∀ j : Fin 13, sym4Idx13 s.val j.val < 13 := by
        intro j
        have h : ∀ (t : Fin 4) (i : Fin 13), sym4Idx13 t.val i.val < 13 := by decide
        exact h s j
      have hBitS : ∀ (pm : Nat) (j : Fin 13),
          (sym4Pm13 s.val pm).testBit j.val = pm.testBit (sym4Idx13 s.val j.val) := by
        intro pm j
        -- Use same fold lemma as above:
        have hFold : ∀ (xs : List (Fin 13)) (acc : Nat),
            (xs.foldl (fun a i => if pm.testBit i.val then a ||| (1 <<< sym4Idx13 s.val i.val) else a) acc).testBit j.val = true ↔
            acc.testBit j.val = true ∨ (∃ i ∈ xs, pm.testBit i.val = true ∧ sym4Idx13 s.val i.val = j.val) := by
          intro xs; induction xs with
          | nil => intro acc; simp
          | cons i is ih =>
            intro acc; simp only [List.foldl_cons, List.mem_cons]; rw [ih]
            by_cases hi : pm.testBit i.val = true
            · simp only [hi, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true]
              have hSh : (1 <<< sym4Idx13 s.val i.val).testBit j.val = true ↔ sym4Idx13 s.val i.val = j.val := by
                rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
              rw [hSh]; constructor
              · rintro ((h1 | h2) | ⟨q, hq, hp, he⟩); exact Or.inl h1; exact Or.inr ⟨i, Or.inl rfl, hi, h2⟩; exact Or.inr ⟨q, Or.inr hq, hp, he⟩
              · rintro (h1 | ⟨q, rfl | hq, hp, he⟩); exact Or.inl (Or.inl h1); exact Or.inl (Or.inr he); exact Or.inr ⟨q, hq, hp, he⟩
            · simp only [hi]; constructor
              · rintro (h1 | ⟨q, hq, hp, he⟩); exact Or.inl h1; exact Or.inr ⟨q, Or.inr hq, hp, he⟩
              · rintro (h1 | ⟨q, rfl | hq, hp, he⟩); exact Or.inl h1; exact absurd hp hi; exact Or.inr ⟨q, hq, hp, he⟩
        have hIdxInvol : ∀ (t : Fin 4) (i : Fin 13), sym4Idx13 t.val (sym4Idx13 t.val i.val) = i.val := by decide
        have hIff := hFold (List.finRange 13) 0
        simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_finRange, true_and] at hIff
        have hEx : (∃ i : Fin 13, pm.testBit i.val = true ∧ sym4Idx13 s.val i.val = j.val) ↔
            pm.testBit (sym4Idx13 s.val j.val) = true :=
          ⟨fun ⟨i, hi, he⟩ => by have hinv := hIdxInvol s i; rw [he] at hinv; rwa [hinv],
           fun hj => ⟨⟨sym4Idx13 s.val j.val, hIdxLt j⟩, hj, hIdxInvol s j⟩⟩
        rw [hEx] at hIff
        change (sym4Pm13 s.val pm).testBit j.val = true ↔ _ at hIff
        cases ha : (sym4Pm13 s.val pm).testBit j.val <;> cases hb : pm.testBit (sym4Idx13 s.val j.val) <;> simp [ha, hb] at hIff ⊢
      have hIdxInvol : sym4Idx13 s.val (sym4Idx13 s.val k) = k := by
        have h : ∀ (t : Fin 4) (i : Fin 13), sym4Idx13 t.val (sym4Idx13 t.val i.val) = i.val := by decide
        exact h s ⟨k, hk⟩
      have hAnd := congrArg (fun n => n.testBit (sym4Idx13 s.val k)) hsOk.1.1
      rw [Nat.testBit_and] at hAnd
      have hB1 := hBitS (premMask13 (exactPremSet TCMultiPortNoGoAndTheta122.theta122Inc (projA P))) ⟨k, hk⟩
      have hB2 := hBitS (midNeg8.get ⟨ri.val, ri.2⟩).1 ⟨sym4Idx13 s.val k, hIdxLt ⟨k, hk⟩⟩
      rw [hIdxInvol] at hB2
      rw [hB2] at hAnd
      change ((sym4Pm13 s.val _).testBit (⟨k, hk⟩ : Fin 13).val && _) = (sym4Pm13 s.val _).testBit (⟨k, hk⟩ : Fin 13).val
      rw [hB1]; exact hAnd
    · have hLt : sym4Pm13 s.val (premMask13 (exactPremSet TCMultiPortNoGoAndTheta122.theta122Inc (projA P))) < 8192 := by
        have hIdxLt : ∀ (t : Fin 4) (j : Fin 13), sym4Idx13 t.val j.val < 13 := by decide
        have hF : ∀ (xs : List (Fin 13)) (acc : Nat), acc < 8192 →
            xs.foldl (fun a j => if (premMask13 (exactPremSet TCMultiPortNoGoAndTheta122.theta122Inc (projA P))).testBit j.val then a ||| (1 <<< sym4Idx13 s.val j.val) else a) acc < 8192 := by
          intro xs; induction xs with
          | nil => intro acc h; exact h
          | cons j js ih =>
            intro acc h; simp only [List.foldl_cons]; apply ih
            split_ifs
            · exact Nat.or_lt_two_pow (n := 13) h (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) (hIdxLt s j))
            · exact h
        exact hF _ 0 (by omega)
      rw [testBit_eq_false_of_lt_two_pow (n := 13) hLt (by omega)]; simp
  have h26Ps : ({0, 1, 3} : Finset (Fin 5)) ∈ Ps →
      (midNeg8.get ⟨ri.val, ri.2⟩).2.1 = true := by
    intro hMem
    rcases Finset.mem_image.mp hMem with ⟨S, hSP, hEq⟩
    have hMapBack : ∀ (T : Finset (Fin 5)), S.map (t222Sym4Site s.val).toEmbedding = T →
        S = T.map (t222Sym4Site s.val).toEmbedding := by
      intro T hT; ext v
      have hv := Finset.ext_iff.mp hT (t222Sym4Site s.val v)
      simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hv ⊢
      have hL : (∃ a ∈ S, t222Sym4Site s.val a = t222Sym4Site s.val v) ↔ v ∈ S :=
        ⟨fun ⟨a, ha, he⟩ => (t222Sym4Site s.val).injective he ▸ ha, fun hv => ⟨v, hv, rfl⟩⟩
      rw [hL] at hv; rw [hv]
      exact ⟨fun h => ⟨t222Sym4Site s.val v, h, t222Sym4Site_invol s v⟩,
             fun ⟨a, ha, he⟩ => by have := congrArg (t222Sym4Site s.val) he; rw [t222Sym4Site_invol] at this; exact this ▸ ha⟩
    have hSEq := hMapBack {0, 1, 3} hEq
    fin_cases s
    · have hS : S = {0, 1, 3} := hSEq.trans (by decide)
      rcases hsOk.1.2 with hNo | hYes; exact absurd (hS ▸ hSP) hNo; exact hYes
    · have hS : S = {0, 1, 4} := hSEq.trans (by decide)
      rcases hsOk.2 with hNo | hYes; exact absurd (hS ▸ hSP) hNo; exact hYes
    · have hS : S = {0, 1, 3} := hSEq.trans (by decide)
      rcases hsOk.1.2 with hNo | hYes; exact absurd (hS ▸ hSP) hNo; exact hYes
    · have hS : S = {0, 1, 4} := hSEq.trans (by decide)
      rcases hsOk.2 with hNo | hYes; exact absurd (hS ▸ hSP) hNo; exact hYes
  have h28Ps : ({0, 1, 4} : Finset (Fin 5)) ∈ Ps →
      (midNeg8.get ⟨ri.val, ri.2⟩).2.2 = true := by
    intro hMem
    rcases Finset.mem_image.mp hMem with ⟨S, hSP, hEq⟩
    have hMapBack : ∀ (T : Finset (Fin 5)), S.map (t222Sym4Site s.val).toEmbedding = T →
        S = T.map (t222Sym4Site s.val).toEmbedding := by
      intro T hT; ext v
      have hv := Finset.ext_iff.mp hT (t222Sym4Site s.val v)
      simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hv ⊢
      have hL : (∃ a ∈ S, t222Sym4Site s.val a = t222Sym4Site s.val v) ↔ v ∈ S :=
        ⟨fun ⟨a, ha, he⟩ => (t222Sym4Site s.val).injective he ▸ ha, fun hv => ⟨v, hv, rfl⟩⟩
      rw [hL] at hv; rw [hv]
      exact ⟨fun h => ⟨t222Sym4Site s.val v, h, t222Sym4Site_invol s v⟩,
             fun ⟨a, ha, he⟩ => by have := congrArg (t222Sym4Site s.val) he; rw [t222Sym4Site_invol] at this; exact this ▸ ha⟩
    have hSEq := hMapBack {0, 1, 4} hEq
    fin_cases s
    · have hS : S = {0, 1, 4} := hSEq.trans (by decide)
      rcases hsOk.2 with hNo | hYes; exact absurd (hS ▸ hSP) hNo; exact hYes
    · have hS : S = {0, 1, 3} := hSEq.trans (by decide)
      rcases hsOk.1.2 with hNo | hYes; exact absurd (hS ▸ hSP) hNo; exact hYes
    · have hS : S = {0, 1, 4} := hSEq.trans (by decide)
      rcases hsOk.2 with hNo | hYes; exact absurd (hS ▸ hSP) hNo; exact hYes
    · have hS : S = {0, 1, 3} := hSEq.trans (by decide)
      rcases hsOk.1.2 with hNo | hYes; exact absurd (hS ▸ hSP) hNo; exact hYes
  have hTwPs := midNegRep_twinLE_rat hIsoProp hIsoConn hIsoNo30 (ri := ri) hSubPs h26Ps h28Ps
  exact TwinLE.iso (t222Sym4Site s.val) (t222Sym4Leg s.val) (t222Sym4_inc s) hTwPs

/-- Helper: when `P` contains `{2}` and `pm13` has bits of one of the 3 canonical extra positive
patterns (plus the required uncontracted mixed scope `{0,1,3}` or `{0,1,4}`), `P` entails over
EVERY field `K`! -/
private lemma midExtra_entails_canon {K : Type} [Field K] {P : Finset (Finset (Fin 5))}
    (h2 : ({2} : Finset (Fin 5)) ∈ P)
    (hCase :
      ((premMask13 (exactPremSet TCMultiPortNoGoAndTheta122.theta122Inc (projA P)) &&& 2704) = 2704 ∧
        ({0, 1, 3} : Finset (Fin 5)) ∈ P) ∨
      ((premMask13 (exactPremSet TCMultiPortNoGoAndTheta122.theta122Inc (projA P)) &&& 1856) = 1856 ∧
        ({0, 1, 4} : Finset (Fin 5)) ∈ P) ∨
      ((premMask13 (exactPremSet TCMultiPortNoGoAndTheta122.theta122Inc (projA P)) &&& 1696) = 1696 ∧
        ({0, 1, 4} : Finset (Fin 5)) ∈ P)) :
    HyperTNEntailsK K theta222Inc (exactPremSet theta222Inc P) := by
  -- Extract that whenever `pm13.testBit j = true`, some `S ∈ P` has `insert 2 S = maskToFinset5 mWith2`!
  have hHasWith2 : ∀ (j : Fin 13) (mBase : Nat),
      scopeMask13 j.val = fin4Mask (collapseA (maskToFinset5 mBase)) →
      (2 : Fin 5) ∉ maskToFinset5 mBase →
      (premMask13 (exactPremSet TCMultiPortNoGoAndTheta122.theta122Inc (projA P))).testBit j.val = true →
      ∀ (Dom : Fin 6 → Type) [∀ l, Fintype (Dom l)]
        (T₀ T₁ : ∀ e : Fin 5, HNTensorK K Dom (theta222Inc e)),
        (∀ A ∈ P, evalSubTNK theta222Inc T₀ A (boundaryLegs theta222Inc A) =
          evalSubTNK theta222Inc T₁ A (boundaryLegs theta222Inc A)) →
        evalSubTNK theta222Inc T₀ (insert 2 (maskToFinset5 mBase))
          (boundaryLegs theta222Inc (insert 2 (maskToFinset5 mBase))) =
        evalSubTNK theta222Inc T₁ (insert 2 (maskToFinset5 mBase))
          (boundaryLegs theta222Inc (insert 2 (maskToFinset5 mBase))) := by
    intro j mBase hSc _ hBit Dom _ T₀ T₁ hPrem
    rcases (testBit_premMask13 _ j.2).mp hBit with ⟨p, hpMem, hpMask⟩
    rcases Finset.mem_image.mp hpMem with ⟨A, hAProj, rfl⟩
    rcases Finset.mem_image.mp hAProj with ⟨S, hSEr, rfl⟩
    have hSP : S ∈ P := Finset.mem_of_mem_erase hSEr
    have hColEq : collapseA S = collapseA (maskToFinset5 mBase) :=
      fin4Mask_injective (hpMask.trans hSc)
    have hInsEq : insert 2 S = insert 2 (maskToFinset5 mBase) := by
      ext v
      have hCol := fun w : Fin 4 => Finset.ext_iff.mp hColEq w
      fin_cases v
      · simpa [collapseA] using hCol 0
      · simpa [collapseA] using hCol 1
      · simp
      · simpa [collapseA] using hCol 2
      · simpa [collapseA] using hCol 3
    rw [← hInsEq]
    exact t222_insert2_eq (t222_singleton2_eq (hPrem _ h2)) (hPrem S hSP)
  have hBitOfAnd : ∀ {x y : Nat} (j : Fin 13), (x &&& y) = y → y.testBit j.val = true → x.testBit j.val = true := by
    intro x y j hEq hy
    have h := congrArg (fun n => n.testBit j.val) hEq
    rw [Nat.testBit_and, hy, Bool.and_true] at h; exact h
  rw [hyperTNEntailsK_exactPremSet_iff]
  intro Dom _ _ T₀ T₁ hPrem
  rcases hCase with ⟨h2704, h26⟩ | ⟨h1856, h28⟩ | ⟨h1696, h28⟩
  · -- Proof 1: [4, 29, 14, 7, 11] (bits of 2704: 4(3), 7(6), 9(7), 11(13))
    have hEnt := (hyperTNEntailsK_exactPremSet_iff K theta222Inc _).mp
      (t222CheckDupPath_entails (K := K) (allowed := [4, 29, 14, 7, 11]) (blk := 7) (side := 16)
        (by decide) t222_extra3_valid.1) Dom T₀ T₁
    apply hEnt; intro A hA
    simp only [List.mem_toFinset, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with ⟨m, rfl | rfl | rfl | rfl | rfl, rfl⟩
    · exact show _ from (show maskToFinset5 4 = {2} by decide) ▸ hPrem _ h2
    · exact (show maskToFinset5 29 = insert 2 (maskToFinset5 25) by decide) ▸
        hHasWith2 11 25 (by decide) (by decide) (hBitOfAnd 11 h2704 (by decide)) Dom T₀ T₁ hPrem
    · exact (show maskToFinset5 14 = insert 2 (maskToFinset5 10) by decide) ▸
        hHasWith2 7 10 (by decide) (by decide) (hBitOfAnd 7 h2704 (by decide)) Dom T₀ T₁ hPrem
    · exact (show maskToFinset5 7 = insert 2 (maskToFinset5 3) by decide) ▸
        hHasWith2 4 3 (by decide) (by decide) (hBitOfAnd 4 h2704 (by decide)) Dom T₀ T₁ hPrem
    · exact (show maskToFinset5 11 = {0, 1, 3} by decide) ▸ hPrem _ h26
  · -- Proof 2: [4, 21, 22, 15, 19] (bits of 1856: 6(9), 8(10), 9(7), 10(11))
    have hEnt := (hyperTNEntailsK_exactPremSet_iff K theta222Inc _).mp
      (t222CheckDupPath_entails (K := K) (allowed := [4, 21, 22, 15, 19]) (blk := 15) (side := 4)
        (by decide) t222_extra3_valid.2.1) Dom T₀ T₁
    apply hEnt; intro A hA
    simp only [List.mem_toFinset, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with ⟨m, rfl | rfl | rfl | rfl | rfl, rfl⟩
    · exact (show maskToFinset5 4 = {2} by decide) ▸ hPrem _ h2
    · exact (show maskToFinset5 21 = insert 2 (maskToFinset5 17) by decide) ▸
        hHasWith2 6 17 (by decide) (by decide) (hBitOfAnd 6 h1856 (by decide)) Dom T₀ T₁ hPrem
    · exact (show maskToFinset5 22 = insert 2 (maskToFinset5 18) by decide) ▸
        hHasWith2 8 18 (by decide) (by decide) (hBitOfAnd 8 h1856 (by decide)) Dom T₀ T₁ hPrem
    · exact (show maskToFinset5 15 = insert 2 (maskToFinset5 11) by decide) ▸
        hHasWith2 9 11 (by decide) (by decide) (hBitOfAnd 9 h1856 (by decide)) Dom T₀ T₁ hPrem
    · exact (show maskToFinset5 19 = {0, 1, 4} by decide) ▸ hPrem _ h28
  · -- Proof 3: [13, 14, 15, 19] (bits of 1696: 5(5), 7(6), 9(7), 10(11))
    have hEnt := (hyperTNEntailsK_exactPremSet_iff K theta222Inc _).mp
      (t222CheckDupPath_entails (K := K) (allowed := [13, 14, 15, 19]) (blk := 15) (side := 4)
        (by decide) t222_extra3_valid.2.2) Dom T₀ T₁
    apply hEnt; intro A hA
    simp only [List.mem_toFinset, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with ⟨m, rfl | rfl | rfl | rfl, rfl⟩
    · exact (show maskToFinset5 13 = insert 2 (maskToFinset5 9) by decide) ▸
        hHasWith2 5 9 (by decide) (by decide) (hBitOfAnd 5 h1696 (by decide)) Dom T₀ T₁ hPrem
    · exact (show maskToFinset5 14 = insert 2 (maskToFinset5 10) by decide) ▸
        hHasWith2 7 10 (by decide) (by decide) (hBitOfAnd 7 h1696 (by decide)) Dom T₀ T₁ hPrem
    · exact (show maskToFinset5 15 = insert 2 (maskToFinset5 11) by decide) ▸
        hHasWith2 9 11 (by decide) (by decide) (hBitOfAnd 9 h1696 (by decide)) Dom T₀ T₁ hPrem
    · exact (show maskToFinset5 19 = {0, 1, 4} by decide) ▸ hPrem _ h28

/-- Core dichotomy assuming midpoint `{2}` (`armSite 0`) is observed:
EVERY proper connected premise family `P` on `theta222Inc` with `{2} ∈ P` EITHER entails over
`ℚ`, `ℝ`, AND `ℂ`, OR admits a width-`≤ 2` rational separating twin (`TwinLE ℚ theta222Inc P 2`)! -/
private theorem mixedTheta222_withMid0_dichotomy
    {P : Finset (Finset (Fin 5))}
    (hProp : ∀ S ∈ P, S ≠ Finset.univ)
    (hConn : ∀ S ∈ P, IsFactorConn theta222Inc S)
    (h2 : ({2} : Finset (Fin 5)) ∈ P) :
    (HyperTNEntailsK ℚ theta222Inc (exactPremSet theta222Inc P) ∧
     HyperTNEntailsK ℝ theta222Inc (exactPremSet theta222Inc P) ∧
     HyperTNEntailsK ℂ theta222Inc (exactPremSet theta222Inc P)) ∨
    TwinLE ℚ theta222Inc P 2 := by
  by_cases h30 : ({0, 1, 3, 4} : Finset (Fin 5)) ∈ P
  · exact Or.inl ⟨t222_entails_of_complement h2 h30, t222_entails_of_complement h2 h30,
      t222_entails_of_complement h2 h30⟩
  · let Prem122 := exactPremSet TCMultiPortNoGoAndTheta122.theta122Inc (projA P)
    let pm := premMask13 Prem122
    have hPremBdry : ∀ p ∈ Prem122, IsExactBoundary TCMultiPortNoGoAndTheta122.theta122Inc p.1 p.2 := by
      intro p hp; rcases Finset.mem_image.mp hp with ⟨A, _, rfl⟩
      intro l; simp [boundaryLegs, Finset.mem_biUnion]
    rcases theta122_census_complete (premMask13_lt Prem122) with ⟨inc', hSub, hEnt⟩ | ⟨c, hcMem, hcSub⟩
    · -- Case A: `projA P` entails on `Θ(1,2,2)` over `ℝ` and `ℂ` (and hence `ℚ`)!
      have hEntR122 : HyperTNEntailsK ℝ TCMultiPortNoGoAndTheta122.theta122Inc Prem122 := by
        rcases isEntailMask_eq_true hEnt with hSw | hSl
        · exact switch_entails_of_isSwitchEntailing (K := ℝ) Prem122 hPremBdry hSub hSw
        · exact theta122_slicedCycle_entails Prem122 hPremBdry hSub hSl
      have hEntC122 : HyperTNEntailsK ℂ TCMultiPortNoGoAndTheta122.theta122Inc Prem122 := by
        rcases isEntailMask_eq_true hEnt with hSw | hSl
        · exact switch_entails_of_isSwitchEntailing (K := ℂ) Prem122 hPremBdry hSub hSw
        · have hConn122 : ∀ p ∈ Prem122, IsFactorConn TCMultiPortNoGoAndTheta122.theta122Inc p.1 := by
            intro p hp; rcases Finset.mem_image.mp hp with ⟨A, hA, rfl⟩
            rcases Finset.mem_image.mp hA with ⟨S, hSEr, rfl⟩
            have hSP := Finset.mem_of_mem_erase hSEr
            exact (collapseA_proper_conn (hProp S hSP) (hConn S hSP)
              (Finset.mem_erase.mp hSEr).1 (fun h => h30 (h ▸ hSP))).2
          exact (theta122_real_iff_complex Prem122 hConn122 hPremBdry).mp
            (theta122_slicedCycle_entails Prem122 hPremBdry hSub hSl)
      have hEntQ122 : HyperTNEntailsK ℚ TCMultiPortNoGoAndTheta122.theta122Inc Prem122 :=
        hyperTNEntailsK_of_ringHom (Rat.castHom ℝ) hEntR122
      exact Or.inl ⟨theta222_entails_of_theta122 hConn h2 hEntQ122,
        theta222_entails_of_theta122 hConn h2 hEntR122,
        theta222_entails_of_theta122 hConn h2 hEntC122⟩
    · -- Case B/C: `pm ⊆ sm` for some `sm ∈ sepMasksLit`!
      have hSmMem : c.allowedMask ∈ sepMasksLit :=
        sepMasksLit_eq ▸ List.mem_map.mpr ⟨c, hcMem, rfl⟩
      have hSmCheck := (List.all_eq_true.mp midNeg_covers_sepMasksLit) c.allowedMask hSmMem
      -- Helper: `midNegCovered` is downward-closed!
      have hDownCov : ∀ {x y : Nat} {a1 b1 a2 b2 : Bool},
          (x &&& y) = x → (a1 = true → a2 = true) → (b1 = true → b2 = true) →
          midNegCovered y a2 b2 = true → midNegCovered x a1 b1 = true := by
        intro x y a1 b1 a2 b2 hxy ha hb hCov
        unfold midNegCovered at hCov ⊢
        rw [List.any_eq_true] at hCov ⊢
        rcases hCov with ⟨r, hr, hs⟩
        refine ⟨r, hr, ?_⟩
        rw [List.any_eq_true] at hs ⊢
        rcases hs with ⟨s, hsIn, hOk⟩
        refine ⟨s, hsIn, ?_⟩
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hOk ⊢
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · calc (x &&& sym4Pm13 s.val r.1) = ((x &&& y) &&& sym4Pm13 s.val r.1) := by rw [hxy]
            _ = (x &&& (y &&& sym4Pm13 s.val r.1)) := Nat.and_assoc _ _ _
            _ = (x &&& y) := by rw [hOk.1.1]
            _ = x := hxy
        · cases ha1 : a1
          · exact Or.inl rfl
          · rcases hOk.1.2 with hf | ht
            · exact absurd (ha ha1) (by rw [hf]; decide)
            · exact Or.inr ht
        · cases hb1 : b1
          · exact Or.inl rfl
          · rcases hOk.2 with hf | ht
            · exact absurd (hb hb1) (by rw [hf]; decide)
            · exact Or.inr ht
      -- Note: `{0,1,3} ∈ P → pm.testBit 9 = true` and `{0,1,4} ∈ P → pm.testBit 10 = true`!
      have h26Bit : ({0, 1, 3} : Finset (Fin 5)) ∈ P → pm.testBit 9 = true := by
        intro hMem
        have hIn : (collapseA {0, 1, 3}, boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc (collapseA {0, 1, 3})) ∈ Prem122 :=
          Finset.mem_image.mpr ⟨collapseA {0, 1, 3}, Finset.mem_image.mpr
            ⟨{0, 1, 3}, Finset.mem_erase.mpr ⟨by decide, hMem⟩, rfl⟩, rfl⟩
        exact (testBit_premMask13 Prem122 (by omega)).mpr ⟨_, hIn, by decide⟩
      have h28Bit : ({0, 1, 4} : Finset (Fin 5)) ∈ P → pm.testBit 10 = true := by
        intro hMem
        have hIn : (collapseA {0, 1, 4}, boundaryLegs TCMultiPortNoGoAndTheta122.theta122Inc (collapseA {0, 1, 4})) ∈ Prem122 :=
          Finset.mem_image.mpr ⟨collapseA {0, 1, 4}, Finset.mem_image.mpr
            ⟨{0, 1, 4}, Finset.mem_erase.mpr ⟨by decide, hMem⟩, rfl⟩, rfl⟩
        exact (testBit_premMask13 Prem122 (by omega)).mpr ⟨_, hIn, by decide⟩
      -- Helper to transport `midExtra_entails_canon` across `t222Sym4 s`:
      have hSymExtra : ∀ (s : Fin 4),
          let Ps := P.image (fun A => A.map (t222Sym4Site s.val).toEmbedding)
          (∀ (K : Type) [Field K], HyperTNEntailsK K theta222Inc (exactPremSet theta222Inc Ps)) →
          (HyperTNEntailsK ℚ theta222Inc (exactPremSet theta222Inc P) ∧
           HyperTNEntailsK ℝ theta222Inc (exactPremSet theta222Inc P) ∧
           HyperTNEntailsK ℂ theta222Inc (exactPremSet theta222Inc P)) := by
        intro s Ps hEntPs
        have hBack : ∀ (K : Type) [Field K], HyperTNEntailsK K theta222Inc (exactPremSet theta222Inc P) := by
          intro K _
          have hImg : Ps.image (fun A => A.map (t222Sym4Site s.val).toEmbedding) = P := by
            ext B; simp only [Ps, Finset.mem_image]
            constructor
            · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
              convert hA using 1; ext v; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
              exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ => (t222Sym4Site_invol s a ▸ h) ▸ ha,
                     fun hv => ⟨t222Sym4Site s.val v, ⟨v, hv, rfl⟩, t222Sym4Site_invol s v⟩⟩
            · intro hB
              refine ⟨B.map (t222Sym4Site s.val).toEmbedding, ⟨B, hB, rfl⟩, ?_⟩
              ext v; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
              exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ => (t222Sym4Site_invol s a ▸ h) ▸ ha,
                     fun hv => ⟨t222Sym4Site s.val v, ⟨v, hv, rfl⟩, t222Sym4Site_invol s v⟩⟩
          rw [← hImg]
          exact hyperTNEntailsK_iso (t222Sym4Site s.val) (t222Sym4Leg s.val) (t222Sym4_inc s) (hEntPs K)
        exact ⟨hBack ℚ, hBack ℝ, hBack ℂ⟩
      have h2Sym : ∀ s : Fin 4, ({2} : Finset (Fin 5)) ∈ P.image (fun A => A.map (t222Sym4Site s.val).toEmbedding) := by
        intro s; exact Finset.mem_image.mpr ⟨{2}, h2, by fin_cases s <;> decide⟩
      by_cases hSpec : midSpecial6.any (fun x => x == c.allowedMask) = true
      · simp only [hSpec, ↓reduceIte] at hSmCheck
        by_cases hEqSm : pm = c.allowedMask
        · -- `pm` equals one of the 6 special masks!
          simp only [midSpecial6, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false,
            beq_iff_eq] at hSpec
          rcases hSpec with ⟨_, rfl | rfl | rfl | rfl | rfl | rfl, hSmEq⟩
          · -- 4656: if {0,1,3} ∈ P → sym s=2 gives 2704 + {0,1,3}; else covered by midNegCovered!
            rw [← hSmEq] at hEqSm
            by_cases h26 : ({0, 1, 3} : Finset (Fin 5)) ∈ P
            · left; apply hSymExtra 2; intro K _; apply midExtra_entails_canon (h2Sym 2); left
              refine ⟨by rw [projA_sym4_premMask13, show premMask13 _ = pm from rfl, hEqSm]; decide,
                      Finset.mem_image.mpr ⟨{0, 1, 3}, h26, by decide⟩⟩
            · right; apply midNegCovered_sound hProp hConn h30
              have hNot28 : ({0, 1, 4} : Finset (Fin 5)) ∉ P := fun h => by
                have hb := h28Bit h; rw [hEqSm] at hb; exact absurd hb (by decide)
              rw [show premMask13 _ = pm from rfl, hEqSm]; simp only [h26, hNot28, decide_false]; decide
          · -- 2704: if {0,1,3} ∈ P → direct canon 2704 + {0,1,3}; else covered!
            rw [← hSmEq] at hEqSm
            by_cases h26 : ({0, 1, 3} : Finset (Fin 5)) ∈ P
            · left
              exact ⟨midExtra_entails_canon h2 (Or.inl ⟨by rw [show premMask13 _ = pm from rfl, hEqSm]; decide, h26⟩),
                     midExtra_entails_canon h2 (Or.inl ⟨by rw [show premMask13 _ = pm from rfl, hEqSm]; decide, h26⟩),
                     midExtra_entails_canon h2 (Or.inl ⟨by rw [show premMask13 _ = pm from rfl, hEqSm]; decide, h26⟩)⟩
            · right; apply midNegCovered_sound hProp hConn h30
              have hNot28 : ({0, 1, 4} : Finset (Fin 5)) ∉ P := fun h => by
                have hb := h28Bit h; rw [hEqSm] at hb; exact absurd hb (by decide)
              rw [show premMask13 _ = pm from rfl, hEqSm]; simp only [h26, hNot28, decide_false]; decide
          · -- 5200: if {0,1,4} ∈ P → sym s=3 gives 2704 + {0,1,3}; else covered!
            rw [← hSmEq] at hEqSm
            by_cases h28 : ({0, 1, 4} : Finset (Fin 5)) ∈ P
            · left; apply hSymExtra 3; intro K _; apply midExtra_entails_canon (h2Sym 3); left
              refine ⟨by rw [projA_sym4_premMask13, show premMask13 _ = pm from rfl, hEqSm]; decide,
                      Finset.mem_image.mpr ⟨{0, 1, 4}, h28, by decide⟩⟩
            · right; apply midNegCovered_sound hProp hConn h30
              have hNot26 : ({0, 1, 3} : Finset (Fin 5)) ∉ P := fun h => by
                have hb := h26Bit h; rw [hEqSm] at hb; exact absurd hb (by decide)
              rw [show premMask13 _ = pm from rfl, hEqSm]; simp only [hNot26, h28, decide_false]; decide
          · -- 3344: if {0,1,4} ∈ P → sym s=1 gives 2704 + {0,1,3}; else covered!
            rw [← hSmEq] at hEqSm
            by_cases h28 : ({0, 1, 4} : Finset (Fin 5)) ∈ P
            · left; apply hSymExtra 1; intro K _; apply midExtra_entails_canon (h2Sym 1); left
              refine ⟨by rw [projA_sym4_premMask13, show premMask13 _ = pm from rfl, hEqSm]; decide,
                      Finset.mem_image.mpr ⟨{0, 1, 4}, h28, by decide⟩⟩
            · right; apply midNegCovered_sound hProp hConn h30
              have hNot26 : ({0, 1, 3} : Finset (Fin 5)) ∉ P := fun h => by
                have hb := h26Bit h; rw [hEqSm] at hb; exact absurd hb (by decide)
              rw [show premMask13 _ = pm from rfl, hEqSm]; simp only [hNot26, h28, decide_false]; decide
          · -- 1696: if {0,1,4} ∈ P → direct canon 1696+{0,1,4}; else if {0,1,3} ∈ P → sym s=1 gives 1856+{0,1,4}; else covered!
            rw [← hSmEq] at hEqSm
            by_cases h28 : ({0, 1, 4} : Finset (Fin 5)) ∈ P
            · left
              exact ⟨midExtra_entails_canon h2 (Or.inr (Or.inr ⟨by rw [show premMask13 _ = pm from rfl, hEqSm]; decide, h28⟩)),
                     midExtra_entails_canon h2 (Or.inr (Or.inr ⟨by rw [show premMask13 _ = pm from rfl, hEqSm]; decide, h28⟩)),
                     midExtra_entails_canon h2 (Or.inr (Or.inr ⟨by rw [show premMask13 _ = pm from rfl, hEqSm]; decide, h28⟩))⟩
            · by_cases h26 : ({0, 1, 3} : Finset (Fin 5)) ∈ P
              · left; apply hSymExtra 1; intro K _; apply midExtra_entails_canon (h2Sym 1); right; left
                refine ⟨by rw [projA_sym4_premMask13, show premMask13 _ = pm from rfl, hEqSm]; decide,
                        Finset.mem_image.mpr ⟨{0, 1, 3}, h26, by decide⟩⟩
              · right; apply midNegCovered_sound hProp hConn h30
                rw [show premMask13 _ = pm from rfl, hEqSm]; simp only [h26, h28, decide_false]; decide
          · -- 1856: if {0,1,4} ∈ P → direct canon 1856+{0,1,4}; else if {0,1,3} ∈ P → sym s=1 gives 1696+{0,1,4}; else covered!
            rw [← hSmEq] at hEqSm
            by_cases h28 : ({0, 1, 4} : Finset (Fin 5)) ∈ P
            · left
              exact ⟨midExtra_entails_canon h2 (Or.inr (Or.inl ⟨by rw [show premMask13 _ = pm from rfl, hEqSm]; decide, h28⟩)),
                     midExtra_entails_canon h2 (Or.inr (Or.inl ⟨by rw [show premMask13 _ = pm from rfl, hEqSm]; decide, h28⟩)),
                     midExtra_entails_canon h2 (Or.inr (Or.inl ⟨by rw [show premMask13 _ = pm from rfl, hEqSm]; decide, h28⟩))⟩
            · by_cases h26 : ({0, 1, 3} : Finset (Fin 5)) ∈ P
              · left; apply hSymExtra 1; intro K _; apply midExtra_entails_canon (h2Sym 1); right; right
                refine ⟨by rw [projA_sym4_premMask13, show premMask13 _ = pm from rfl, hEqSm]; decide,
                        Finset.mem_image.mpr ⟨{0, 1, 3}, h26, by decide⟩⟩
              · right; apply midNegCovered_sound hProp hConn h30
                rw [show premMask13 _ = pm from rfl, hEqSm]; simp only [h26, h28, decide_false]; decide
        · -- `pm` is a PROPER subset of `c.allowedMask` (one of the 6 special 4-bit masks)!
          right; apply midNegCovered_sound hProp hConn h30
          -- Since `pm ⊊ sm` and `sm` has 4 bits, `pm` equals one of the 15 proper submasks of `sm`!
          have hSubCovered : ∀ sm ∈ midSpecial6,
              (pm &&& sm) = pm → pm ≠ sm →
              midNegCovered pm (pm.testBit 9) (pm.testBit 10) = true := by
            have hBitIte : ∀ (p b k : Nat),
                (if p.testBit b then 1 <<< b else 0).testBit k = (p.testBit k && (1 <<< b).testBit k) := by
              intro p b k
              by_cases hbk : b = k
              · subst hbk
                rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_self]
                cases p.testBit b <;> simp
              · have h0 : (1 <<< b).testBit k = false := by
                  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; simp [hbk]
                cases p.testBit b <;> simp [h0]
            have hFourBits : ∀ (b0 b1 b2 b3 : Nat),
                let sm := (1 <<< b0) ||| (1 <<< b1) ||| (1 <<< b2) ||| (1 <<< b3)
                (pm &&& sm) = pm → pm ≠ sm →
                (∀ (c0 c1 c2 c3 : Bool), (c0 && c1 && c2 && c3) = false →
                  let x := (if c0 then 1 <<< b0 else 0) ||| (if c1 then 1 <<< b1 else 0) |||
                           (if c2 then 1 <<< b2 else 0) ||| (if c3 then 1 <<< b3 else 0)
                  midNegCovered x (x.testBit 9) (x.testBit 10) = true) →
                midNegCovered pm (pm.testBit 9) (pm.testBit 10) = true := by
              intro b0 b1 b2 b3 sm hAnd hNe h15
              let c0 := pm.testBit b0; let c1 := pm.testBit b1
              let c2 := pm.testBit b2; let c3 := pm.testBit b3
              let x := (if c0 then 1 <<< b0 else 0) ||| (if c1 then 1 <<< b1 else 0) |||
                       (if c2 then 1 <<< b2 else 0) ||| (if c3 then 1 <<< b3 else 0)
              have hPmEq : pm = x := by
                apply Nat.eq_of_testBit_eq; intro k
                have hA := congrArg (fun n => n.testBit k) hAnd
                rw [Nat.testBit_and] at hA
                rw [← hA]
                simp only [x, sm, c0, c1, c2, c3, Nat.testBit_or, hBitIte]
                cases pm.testBit k <;> simp
              have hNotAll : (c0 && c1 && c2 && c3) = false := by
                by_contra hT
                have hAll : c0 = true ∧ c1 = true ∧ c2 = true ∧ c3 = true := by
                  cases hc0 : c0 <;> cases hc1 : c1 <;> cases hc2 : c2 <;> cases hc3 : c3 <;>
                    simp [hc0, hc1, hc2, hc3] at hT ⊢
                have hxSm : x = sm := by simp [x, sm, hAll.1, hAll.2.1, hAll.2.2.1, hAll.2.2.2]
                exact hNe (hPmEq.trans hxSm)
              rw [hPmEq]; exact h15 c0 c1 c2 c3 hNotAll
            intro sm hsm hAnd hNe
            simp only [midSpecial6, List.mem_cons, List.not_mem_nil, or_false] at hsm
            rcases hsm with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hFourBits 4 5 9 12 hAnd hNe (by decide)
            · exact hFourBits 4 7 9 11 hAnd hNe (by decide)
            · exact hFourBits 4 6 10 12 hAnd hNe (by decide)
            · exact hFourBits 4 8 10 11 hAnd hNe (by decide)
            · exact hFourBits 5 7 9 10 hAnd hNe (by decide)
            · exact hFourBits 6 8 9 10 hAnd hNe (by decide)
          simp only [List.any_eq_true, beq_iff_eq] at hSpec
          rcases hSpec with ⟨sm, hsmMem, rfl⟩
          exact hDownCov (Nat.and_self pm) (fun h => h26Bit (of_decide_eq_true h))
            (fun h => h28Bit (of_decide_eq_true h)) (hSubCovered c.allowedMask hsmMem hcSub hEqSm)
      · -- Non-special `sm`: directly covered by `hSmCheck` + downward closure!
        simp only [hSpec, Bool.false_eq_true, ↓reduceIte] at hSmCheck
        right; apply midNegCovered_sound hProp hConn h30
        exact hDownCov hcSub
          (fun h => by
            have hb := h26Bit (of_decide_eq_true h)
            have hEq := congrArg (fun n => n.testBit 9) hcSub
            rw [Nat.testBit_and, hb, Bool.true_and] at hEq; exact hEq)
          (fun h => by
            have hb := h28Bit (of_decide_eq_true h)
            have hEq := congrArg (fun n => n.testBit 10) hcSub
            rw [Nat.testBit_and, hb, Bool.true_and] at hEq; exact hEq)
          hSmCheck

/-- **HEADLINE THEOREM 2A (`mixedTheta222_withMidpoint_cutoff_two`):**
On mixed 5-site `Θ(2,2,2)` (`theta222Inc`), for **EVERY** proper connected premise family `P`
observing **ANY** midpoint singleton (`∃ i : Fin 3, {armSite i} ∈ P`), every failing menu separates
at width `≤ 2` over `ℚ` (and hence over BOTH `ℝ` and `ℂ`), giving exact uniform cutoff `2` over
`ℚ`, `ℝ`, and `ℂ`! -/
theorem mixedTheta222_withMidpoint_cutoff_two
    {P : Finset (Finset (Fin 5))}
    (hProp : ∀ S ∈ P, S ≠ Finset.univ)
    (hConn : ∀ S ∈ P, IsFactorConn theta222Inc S)
    (hMid : ∃ i : Fin 3, ({armSite i} : Finset (Fin 5)) ∈ P) :
    (¬ HyperTNEntailsK ℚ theta222Inc (exactPremSet theta222Inc P) ↔ TwinLE ℚ theta222Inc P 2) ∧
    (¬ HyperTNEntailsK ℝ theta222Inc (exactPremSet theta222Inc P) ↔ TwinLE ℝ theta222Inc P 2) ∧
    (¬ HyperTNEntailsK ℂ theta222Inc (exactPremSet theta222Inc P) ↔ TwinLE ℂ theta222Inc P 2) := by
  rcases hMid with ⟨i, hiMem⟩
  let Pi := P.image (fun A => A.map (t222SwapArm0Site i).toEmbedding)
  have hSwapInvol : ∀ v : Fin 5, t222SwapArm0Site i (t222SwapArm0Site i v) = v := by
    intro v; fin_cases i <;> fin_cases v <;> rfl
  have hPropI : ∀ S ∈ Pi, S ≠ Finset.univ := by
    intro S hS hU; rcases Finset.mem_image.mp hS with ⟨A, hAP, rfl⟩
    apply hProp A hAP; ext v
    have hv := Finset.ext_iff.mp hU (t222SwapArm0Site i v)
    simp only [Finset.mem_map, Finset.mem_univ, iff_true, Equiv.coe_toEmbedding] at hv ⊢
    rcases hv with ⟨u, hu, he⟩; exact (t222SwapArm0Site i).injective he ▸ hu
  have hConnI : ∀ S ∈ Pi, IsFactorConn theta222Inc S := by
    intro S hS; rcases Finset.mem_image.mp hS with ⟨A, hAP, rfl⟩
    rcases hConn A hAP with ⟨⟨u, hu⟩, hPath⟩
    refine ⟨⟨t222SwapArm0Site i u, Finset.mem_map.mpr ⟨u, hu, rfl⟩⟩, fun a ha b hb => ?_⟩
    rcases Finset.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨b₀, hb₀, rfl⟩
    have hp := hPath a₀ ha₀ b₀ hb₀
    clear hb₀ hb
    induction hp with
    | refl => exact .refl
    | @tail x y _ hxy ih =>
      rcases hxy with ⟨hxA, hyA, l, hl⟩
      refine ih.tail ⟨Finset.mem_map.mpr ⟨x, hxA, rfl⟩, Finset.mem_map.mpr ⟨y, hyA, rfl⟩,
        t222SwapArm0Leg i l, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · simp only [Equiv.coe_toEmbedding]; rw [← t222SwapArm0_inc i x]; exact Finset.mem_map.mpr ⟨l, (Finset.mem_inter.mp hl).1, rfl⟩
      · simp only [Equiv.coe_toEmbedding]; rw [← t222SwapArm0_inc i y]; exact Finset.mem_map.mpr ⟨l, (Finset.mem_inter.mp hl).2, rfl⟩
  have h2I : ({2} : Finset (Fin 5)) ∈ Pi :=
    Finset.mem_image.mpr ⟨{armSite i}, hiMem, by fin_cases i <;> decide⟩
  have hImgBack : Pi.image (fun A => A.map (t222SwapArm0Site i).toEmbedding) = P := by
    ext B; simp only [Pi, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      convert hA using 1; ext v; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ => (hSwapInvol a ▸ h) ▸ ha,
             fun hv => ⟨t222SwapArm0Site i v, ⟨v, hv, rfl⟩, hSwapInvol v⟩⟩
    · intro hB
      refine ⟨B.map (t222SwapArm0Site i).toEmbedding, ⟨B, hB, rfl⟩, ?_⟩
      ext v; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ => (hSwapInvol a ▸ h) ▸ ha,
             fun hv => ⟨t222SwapArm0Site i v, ⟨v, hv, rfl⟩, hSwapInvol v⟩⟩
  rcases mixedTheta222_withMid0_dichotomy hPropI hConnI h2I with ⟨hEQ, hER, hEC⟩ | hTwQ
  · have hQ : HyperTNEntailsK ℚ theta222Inc (exactPremSet theta222Inc P) :=
      hImgBack ▸ hyperTNEntailsK_iso (t222SwapArm0Site i) (t222SwapArm0Leg i) (t222SwapArm0_inc i) hEQ
    have hR : HyperTNEntailsK ℝ theta222Inc (exactPremSet theta222Inc P) :=
      hImgBack ▸ hyperTNEntailsK_iso (t222SwapArm0Site i) (t222SwapArm0Leg i) (t222SwapArm0_inc i) hER
    have hC : HyperTNEntailsK ℂ theta222Inc (exactPremSet theta222Inc P) :=
      hImgBack ▸ hyperTNEntailsK_iso (t222SwapArm0Site i) (t222SwapArm0Leg i) (t222SwapArm0_inc i) hEC
    exact ⟨⟨fun h => absurd hQ h, fun h => absurd hQ h.not_hyperTNEntailsK⟩,
           ⟨fun h => absurd hR h, fun h => absurd hR h.not_hyperTNEntailsK⟩,
           ⟨fun h => absurd hC h, fun h => absurd hC h.not_hyperTNEntailsK⟩⟩
  · have hQ : TwinLE ℚ theta222Inc P 2 :=
      TwinLE.iso (t222SwapArm0Site i) (t222SwapArm0Leg i) (t222SwapArm0_inc i) hTwQ
    have hR : TwinLE ℝ theta222Inc P 2 := TwinLE.map_ringHom (Rat.castHom ℝ) hQ
    have hC : TwinLE ℂ theta222Inc P 2 := TwinLE.map_ringHom (Rat.castHom ℂ) hQ
    exact ⟨⟨fun _ => hQ, TwinLE.not_hyperTNEntailsK⟩,
           ⟨fun _ => hR, TwinLE.not_hyperTNEntailsK⟩,
           ⟨fun _ => hC, TwinLE.not_hyperTNEntailsK⟩⟩

/-- **SHARPNESS COROLLARY (`mixedTheta222_withMidpoint_sharp_two`):**
The width-`2` cutoff on midpoint-observed `Θ(2,2,2)` is SHARP: menu `10510433`
(`{A}, {L,B}, {L,A,B}, {R,B}, {R,A,B}, {L,R,A,B}, {L,R,A,C}`) is proper, connected, observes
midpoint `{A}`, entails at width `1` over EVERY field `K`, yet separates at width `2` over `ℚ, ℝ, ℂ`! -/
theorem mixedTheta222_withMidpoint_sharp_two :
    let P : Finset (Finset (Fin 5)) :=
      {maskToFinset5 4, maskToFinset5 9, maskToFinset5 13, maskToFinset5 10,
       maskToFinset5 14, maskToFinset5 15, maskToFinset5 23}
    ({armSite 0} : Finset (Fin 5)) ∈ P ∧
    (∀ (K : Type) [Field K], ¬ TwinLE K theta222Inc P 1) ∧
    TwinLE ℚ theta222Inc P 2 ∧ TwinLE ℝ theta222Inc P 2 ∧ TwinLE ℂ theta222Inc P 2 := by
  intro P
  have hTwQ : TwinLE ℚ theta222Inc P 2 := by
    have hw := t222Wit4_valid
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
    apply twinLE_two_of_t222Int2 (t222Wit10510433 false) (t222Wit10510433 true)
      (mkT222Int2_loc _ _ _ _ _ _ false) (mkT222Int2_loc _ _ _ _ _ _ true) P
    · intro A hA
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨4, rfl, hw.1.2.1.1 4 (by decide)⟩
      · exact ⟨9, rfl, hw.1.2.1.1 9 (by decide)⟩
      · exact ⟨13, rfl, hw.1.2.1.1 13 (by decide)⟩
      · exact ⟨10, rfl, hw.1.2.1.1 10 (by decide)⟩
      · exact ⟨14, rfl, hw.1.2.1.1 14 (by decide)⟩
      · exact ⟨15, rfl, hw.1.2.1.1 15 (by decide)⟩
      · exact ⟨23, rfl, hw.1.2.1.1 23 (by decide)⟩
    · rw [hw.1.2.1.2, hw.1.2.2]; norm_num
  refine ⟨by decide, fun K _ => ?_, hTwQ,
    TwinLE.map_ringHom (Rat.castHom ℝ) hTwQ, TwinLE.map_ringHom (Rat.castHom ℂ) hTwQ⟩
  let c : Finset (Fin 5) → ℤ := fun A =>
    if A = maskToFinset5 4 then 1
    else if A = maskToFinset5 9 then 1
    else if A = maskToFinset5 10 then 1
    else if A = maskToFinset5 23 then 1
    else if A = maskToFinset5 15 then -1
    else 0
  exact not_twinLE_one_of_intCombo c (by decide)

end MixedThetaMidpointCutoff

/-! ==========================================================================
## Part 4 — Explicit Width-4 Witness on No-Midpoint Mixed `Θ(2,2,2)` (`27313152`)
========================================================================== -/

section MixedThetaWidth4

/-- The 6-scope no-midpoint menu `27313152` on `theta222Inc` (`{L,A,B,C}, {R,A,B}, {R,C},
{L,R,A,B}, {L,R,A,C}, {L,R,B,C}`). -/
def width4LatinPrem : Finset (Finset (Fin 5)) :=
  {maskToFinset5 29, maskToFinset5 14, maskToFinset5 18,
   maskToFinset5 15, maskToFinset5 23, maskToFinset5 27}

/-- Integer hub tensors for the width-4 Latin witness `27313152` on `Fin 4`. -/
def w4L (world : Bool) (a b c : Fin 4) : Int :=
  let c' := if world then (c.val + 2) % 4 else c.val
  thetaW4L0.getD (a.val + 4 * b.val + 16 * c') 0

def w4R (world : Bool) (a b c : Fin 4) : Int :=
  if a == b && (a.val + c.val) % 4 == (if world then 3 else 0) then 1 else 0

/-- Exact permutation-collapsed verification of all 6 scopes and full targets `4 ≠ -4`! -/
private lemma w4Latin_collapsed_valid :
    -- Scope 29 = {L,A,B,C}
    ((List.finRange 4).all fun c0 => (List.finRange 4).all fun c1 => (List.finRange 4).all fun c2 =>
      w4L false c0 c1 c2 == w4L true (c0 + 1) (c1 + 1) (c2 + 1)) &&
    -- Scope 14 = {R,A,B}
    ((List.finRange 4).all fun a0 => (List.finRange 4).all fun a1 => (List.finRange 4).all fun c2 =>
      w4R false a0 a1 c2 == w4R true (a0 + 3) (a1 + 3) c2) &&
    -- Scope 18 = {R,C}
    ((List.finRange 4).all fun c0 => (List.finRange 4).all fun c1 => (List.finRange 4).all fun a2 =>
      w4R false c0 c1 a2 == w4R true c0 c1 (a2 + 3)) &&
    -- Scope 15 = {L,R,A,B}
    ((List.finRange 4).all fun a2 => (List.finRange 4).all fun c2 =>
      ((List.finRange 4).foldl (fun acc a0 => (List.finRange 4).foldl (fun acc' a1 =>
        acc' + w4L false a0 a1 a2 * w4R false a0 a1 c2) acc) (0 : Int)) ==
      ((List.finRange 4).foldl (fun acc a0 => (List.finRange 4).foldl (fun acc' a1 =>
        acc' + w4L true a0 a1 a2 * w4R true (a0 + 3) (a1 + 3) c2) acc) (0 : Int))) &&
    -- Scope 23 = {L,R,A,C}
    ((List.finRange 4).all fun a1 => (List.finRange 4).all fun c1 =>
      ((List.finRange 4).foldl (fun acc a0 => (List.finRange 4).foldl (fun acc' a2 =>
        acc' + w4L false a0 a1 a2 * w4R false a0 c1 a2) acc) (0 : Int)) ==
      ((List.finRange 4).foldl (fun acc a0 => (List.finRange 4).foldl (fun acc' a2 =>
        acc' + w4L true a0 a1 a2 * w4R true (a0 + 3) c1 (a2 + 3)) acc) (0 : Int))) &&
    -- Scope 27 = {L,R,B,C}
    ((List.finRange 4).all fun a0 => (List.finRange 4).all fun c0 =>
      ((List.finRange 4).foldl (fun acc a1 => (List.finRange 4).foldl (fun acc' a2 =>
        acc' + w4L false a0 a1 a2 * w4R false c0 a1 a2) acc) (0 : Int)) ==
      ((List.finRange 4).foldl (fun acc a1 => (List.finRange 4).foldl (fun acc' a2 =>
        acc' + w4L true a0 a1 a2 * w4R true c0 (a1 + 3) (a2 + 3)) acc) (0 : Int))) &&
    -- Full target 31: 4 vs -4
    (((List.finRange 4).foldl (fun acc a0 => (List.finRange 4).foldl (fun acc' a1 =>
        (List.finRange 4).foldl (fun acc'' a2 =>
          acc'' + w4L false a0 a1 a2 * w4R false a0 a1 a2) acc') acc) (0 : Int)) == 4) &&
    (((List.finRange 4).foldl (fun acc a0 => (List.finRange 4).foldl (fun acc' a1 =>
        (List.finRange 4).foldl (fun acc'' a2 =>
          acc'' + w4L true a0 a1 a2 * w4R true (a0 + 3) (a1 + 3) (a2 + 3)) acc') acc) (0 : Int)) == -4) = true := by
  decide

private lemma foldl_finRange4_int (f : Fin 4 → Int) (init : Int) :
    (List.finRange 4).foldl (fun acc x => acc + f x) init = init + ∑ x : Fin 4, f x := by
  simp [List.finRange, Fin.sum_univ_four]; ring

private def w4T {K : Type} [Field K] (world : Bool) :
    ∀ e : Fin 5, HNTensorK K (fun _ : Fin 6 => Fin 4) (theta222Inc e) := fun e y =>
  match e with
  | 0 => (w4L world (y ⟨0, by decide⟩) (y ⟨1, by decide⟩) (y ⟨2, by decide⟩) : K)
  | 1 => (w4R world (y ⟨3, by decide⟩) (y ⟨4, by decide⟩) (y ⟨5, by decide⟩) : K)
  | 2 => if (if world then y ⟨0, by decide⟩ + 3 else y ⟨0, by decide⟩) = y ⟨3, by decide⟩ then 1 else 0
  | 3 => if (if world then y ⟨1, by decide⟩ + 3 else y ⟨1, by decide⟩) = y ⟨4, by decide⟩ then 1 else 0
  | 4 => if (if world then y ⟨2, by decide⟩ + 3 else y ⟨2, by decide⟩) = y ⟨5, by decide⟩ then 1 else 0

private lemma w4_add31 : ∀ a c : Fin 4, (a + 3 = c) ↔ (a = c + 1) := by decide

private lemma w4_eval_29 {K : Type} [Field K] (b : Bool)
    (x : LegAssign (fun _ : Fin 6 => Fin 4) (boundaryLegs theta222Inc (maskToFinset5 29))) :
    evalSubTNK theta222Inc (w4T b) (maskToFinset5 29) (boundaryLegs theta222Inc (maskToFinset5 29)) x =
    (w4L b (if b then x ⟨3, by decide⟩ + 1 else x ⟨3, by decide⟩)
           (if b then x ⟨4, by decide⟩ + 1 else x ⟨4, by decide⟩)
           (if b then x ⟨5, by decide⟩ + 1 else x ⟨5, by decide⟩) : K) := by
  let eW : (Fin 4 × Fin 4 × Fin 4) ≃
      LegAssign (fun _ : Fin 6 => Fin 4)
        ((maskToFinset5 29).biUnion theta222Inc \ boundaryLegs theta222Inc (maskToFinset5 29)) :=
    { toFun := fun ⟨a0, a1, a2⟩ l => match l with
        | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2
        | ⟨3, h⟩ => absurd h (by decide) | ⟨4, h⟩ => absurd h (by decide) | ⟨5, h⟩ => absurd h (by decide)
      invFun := fun w => (w ⟨0, by decide⟩, w ⟨1, by decide⟩, w ⟨2, by decide⟩)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  have hm0 : (0 : Fin 5) ∈ maskToFinset5 29 := by decide
  have hm1 : (1 : Fin 5) ∉ maskToFinset5 29 := by decide
  have hm2 : (2 : Fin 5) ∈ maskToFinset5 29 := by decide
  have hm3 : (3 : Fin 5) ∈ maskToFinset5 29 := by decide
  have hm4 : (4 : Fin 5) ∈ maskToFinset5 29 := by decide
  have hb0 : (0 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 29) := by decide
  have hb1 : (1 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 29) := by decide
  have hb2 : (2 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 29) := by decide
  have hb3 : (3 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 29) := by decide
  have hb4 : (4 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 29) := by decide
  have hb5 : (5 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 29) := by decide
  unfold evalSubTNK; rw [← Equiv.sum_comp eW]
  let p0 : Fin 4 × Fin 4 × Fin 4 :=
    (if b then x ⟨3, by decide⟩ + 1 else x ⟨3, by decide⟩,
     if b then x ⟨4, by decide⟩ + 1 else x ⟨4, by decide⟩,
     if b then x ⟨5, by decide⟩ + 1 else x ⟨5, by decide⟩)
  rw [Finset.sum_eq_single p0]
  · rw [prod_subtype_eq_prod_dite, Fin.prod_univ_five]
    simp only [hm0, hm1, hm2, hm3, hm4, ↓reduceDIte, mul_one]
    cases b
    · simp [w4T, p0, eW, hb0, hb1, hb2, hb3, hb4, hb5]
    · simp [w4T, p0, eW, hb0, hb1, hb2, hb3, hb4, hb5, w4_add31]
  · intro ⟨a0, a1, a2⟩ _ hne
    rw [prod_subtype_eq_prod_dite, Fin.prod_univ_five]
    simp only [hm0, hm1, hm2, hm3, hm4, ↓reduceDIte, mul_one]
    cases b
    · simp only [w4T, eW, Equiv.coe_fn_mk, hb0, hb1, hb2, hb3, hb4, hb5, ↓reduceDIte,
        Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : a0 = x ⟨3, by decide⟩
      · by_cases h1 : a1 = x ⟨4, by decide⟩
        · have h2 : a2 ≠ x ⟨5, by decide⟩ := fun h2 => hne (by simp [p0, h0, h1, h2])
          simp [h2]
        · simp [h1]
      · simp [h0]
    · simp only [w4T, eW, Equiv.coe_fn_mk, hb0, hb1, hb2, hb3, hb4, hb5, ↓reduceDIte,
        ↓reduceIte, w4_add31]
      by_cases h0 : a0 = x ⟨3, by decide⟩ + 1
      · by_cases h1 : a1 = x ⟨4, by decide⟩ + 1
        · have h2 : a2 ≠ x ⟨5, by decide⟩ + 1 := fun h2 => hne (by simp [p0, h0, h1, h2])
          simp [h2]
        · simp [h1]
      · simp [h0]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma w4_eval_14 {K : Type} [Field K] (b : Bool)
    (x : LegAssign (fun _ : Fin 6 => Fin 4) (boundaryLegs theta222Inc (maskToFinset5 14))) :
    evalSubTNK theta222Inc (w4T b) (maskToFinset5 14) (boundaryLegs theta222Inc (maskToFinset5 14)) x =
    (w4R b (if b then x ⟨0, by decide⟩ + 3 else x ⟨0, by decide⟩)
           (if b then x ⟨1, by decide⟩ + 3 else x ⟨1, by decide⟩)
           (x ⟨5, by decide⟩) : K) := by
  let eW : (Fin 4 × Fin 4) ≃
      LegAssign (fun _ : Fin 6 => Fin 4)
        ((maskToFinset5 14).biUnion theta222Inc \ boundaryLegs theta222Inc (maskToFinset5 14)) :=
    { toFun := fun ⟨c0, c1⟩ l => match l with
        | ⟨3, _⟩ => c0 | ⟨4, _⟩ => c1
        | ⟨0, h⟩ => absurd h (by decide) | ⟨1, h⟩ => absurd h (by decide)
        | ⟨2, h⟩ => absurd h (by decide) | ⟨5, h⟩ => absurd h (by decide)
      invFun := fun w => (w ⟨3, by decide⟩, w ⟨4, by decide⟩)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  have hm0 : (0 : Fin 5) ∉ maskToFinset5 14 := by decide
  have hm1 : (1 : Fin 5) ∈ maskToFinset5 14 := by decide
  have hm2 : (2 : Fin 5) ∈ maskToFinset5 14 := by decide
  have hm3 : (3 : Fin 5) ∈ maskToFinset5 14 := by decide
  have hm4 : (4 : Fin 5) ∉ maskToFinset5 14 := by decide
  have hb0 : (0 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 14) := by decide
  have hb1 : (1 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 14) := by decide
  have hb3 : (3 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 14) := by decide
  have hb4 : (4 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 14) := by decide
  have hb5 : (5 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 14) := by decide
  unfold evalSubTNK; rw [← Equiv.sum_comp eW]
  let p0 : Fin 4 × Fin 4 :=
    (if b then x ⟨0, by decide⟩ + 3 else x ⟨0, by decide⟩,
     if b then x ⟨1, by decide⟩ + 3 else x ⟨1, by decide⟩)
  rw [Finset.sum_eq_single p0]
  · rw [prod_subtype_eq_prod_dite, Fin.prod_univ_five]
    simp only [hm0, hm1, hm2, hm3, hm4, ↓reduceDIte, one_mul, mul_one]
    simp [w4T, p0, eW, hb0, hb1, hb3, hb4, hb5]
  · intro ⟨c0, c1⟩ _ hne
    rw [prod_subtype_eq_prod_dite, Fin.prod_univ_five]
    simp only [hm0, hm1, hm2, hm3, hm4, ↓reduceDIte, one_mul, mul_one,
      w4T, eW, Equiv.coe_fn_mk, hb0, hb1, hb3, hb4, hb5]
    by_cases h0 : (if b then x ⟨0, by decide⟩ + 3 else x ⟨0, by decide⟩) = c0
    · have h1 : (if b then x ⟨1, by decide⟩ + 3 else x ⟨1, by decide⟩) ≠ c1 :=
        fun h1 => hne (Prod.ext h0.symm h1.symm)
      simp [h1]
    · simp [h0]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma w4_eval_18 {K : Type} [Field K] (b : Bool)
    (x : LegAssign (fun _ : Fin 6 => Fin 4) (boundaryLegs theta222Inc (maskToFinset5 18))) :
    evalSubTNK theta222Inc (w4T b) (maskToFinset5 18) (boundaryLegs theta222Inc (maskToFinset5 18)) x =
    (w4R b (x ⟨3, by decide⟩) (x ⟨4, by decide⟩)
           (if b then x ⟨2, by decide⟩ + 3 else x ⟨2, by decide⟩) : K) := by
  let eW : Fin 4 ≃
      LegAssign (fun _ : Fin 6 => Fin 4)
        ((maskToFinset5 18).biUnion theta222Inc \ boundaryLegs theta222Inc (maskToFinset5 18)) :=
    { toFun := fun c2 l => match l with
        | ⟨5, _⟩ => c2
        | ⟨0, h⟩ => absurd h (by decide) | ⟨1, h⟩ => absurd h (by decide)
        | ⟨2, h⟩ => absurd h (by decide) | ⟨3, h⟩ => absurd h (by decide) | ⟨4, h⟩ => absurd h (by decide)
      invFun := fun w => w ⟨5, by decide⟩
      left_inv := fun _ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  have hm0 : (0 : Fin 5) ∉ maskToFinset5 18 := by decide
  have hm1 : (1 : Fin 5) ∈ maskToFinset5 18 := by decide
  have hm2 : (2 : Fin 5) ∉ maskToFinset5 18 := by decide
  have hm3 : (3 : Fin 5) ∉ maskToFinset5 18 := by decide
  have hm4 : (4 : Fin 5) ∈ maskToFinset5 18 := by decide
  have hb2 : (2 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 18) := by decide
  have hb3 : (3 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 18) := by decide
  have hb4 : (4 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 18) := by decide
  have hb5 : (5 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 18) := by decide
  unfold evalSubTNK; rw [← Equiv.sum_comp eW]
  rw [Finset.sum_eq_single (if b then x ⟨2, by decide⟩ + 3 else x ⟨2, by decide⟩)]
  · rw [prod_subtype_eq_prod_dite, Fin.prod_univ_five]
    simp only [hm0, hm1, hm2, hm3, hm4, ↓reduceDIte, one_mul, mul_one]
    simp [w4T, eW, hb2, hb3, hb4, hb5]
  · intro c2 _ hne
    rw [prod_subtype_eq_prod_dite, Fin.prod_univ_five]
    simp only [hm0, hm1, hm2, hm3, hm4, ↓reduceDIte, one_mul, mul_one,
      w4T, eW, Equiv.coe_fn_mk, hb2, hb3, hb4, hb5]
    simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma w4_eval_15 {K : Type} [Field K] (b : Bool)
    (x : LegAssign (fun _ : Fin 6 => Fin 4) (boundaryLegs theta222Inc (maskToFinset5 15))) :
    evalSubTNK theta222Inc (w4T b) (maskToFinset5 15) (boundaryLegs theta222Inc (maskToFinset5 15)) x =
    ((∑ a0 : Fin 4, ∑ a1 : Fin 4,
      w4L b a0 a1 (x ⟨2, by decide⟩) *
      w4R b (if b then a0 + 3 else a0) (if b then a1 + 3 else a1) (x ⟨5, by decide⟩) : Int) : K) := by
  let eW : ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) ≃
      LegAssign (fun _ : Fin 6 => Fin 4)
        ((maskToFinset5 15).biUnion theta222Inc \ boundaryLegs theta222Inc (maskToFinset5 15)) :=
    { toFun := fun ⟨⟨a0, a1⟩, c0, c1⟩ l => match l with
        | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨3, _⟩ => c0 | ⟨4, _⟩ => c1
        | ⟨2, h⟩ => absurd h (by decide) | ⟨5, h⟩ => absurd h (by decide)
      invFun := fun w => ((w ⟨0, by decide⟩, w ⟨1, by decide⟩), (w ⟨3, by decide⟩, w ⟨4, by decide⟩))
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  have hm0 : (0 : Fin 5) ∈ maskToFinset5 15 := by decide
  have hm1 : (1 : Fin 5) ∈ maskToFinset5 15 := by decide
  have hm2 : (2 : Fin 5) ∈ maskToFinset5 15 := by decide
  have hm3 : (3 : Fin 5) ∈ maskToFinset5 15 := by decide
  have hm4 : (4 : Fin 5) ∉ maskToFinset5 15 := by decide
  have hb0 : (0 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 15) := by decide
  have hb1 : (1 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 15) := by decide
  have hb2 : (2 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 15) := by decide
  have hb3 : (3 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 15) := by decide
  have hb4 : (4 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 15) := by decide
  have hb5 : (5 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 15) := by decide
  unfold evalSubTNK; rw [← Equiv.sum_comp eW, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _
  rw [Finset.sum_eq_single (if b then a0 + 3 else a0, if b then a1 + 3 else a1)]
  · rw [prod_subtype_eq_prod_dite, Fin.prod_univ_five]
    simp only [hm0, hm1, hm2, hm3, hm4, ↓reduceDIte, mul_one]
    simp [w4T, eW, hb0, hb1, hb2, hb3, hb4, hb5]
  · intro ⟨c0, c1⟩ _ hne
    rw [prod_subtype_eq_prod_dite, Fin.prod_univ_five]
    simp only [hm0, hm1, hm2, hm3, hm4, ↓reduceDIte, mul_one,
      w4T, eW, Equiv.coe_fn_mk, hb0, hb1, hb2, hb3, hb4, hb5]
    by_cases h0 : (if b then a0 + 3 else a0) = c0
    · have h1 : (if b then a1 + 3 else a1) ≠ c1 := fun h1 => hne (Prod.ext h0.symm h1.symm)
      simp [h1]
    · simp [h0]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma w4_eval_23 {K : Type} [Field K] (b : Bool)
    (x : LegAssign (fun _ : Fin 6 => Fin 4) (boundaryLegs theta222Inc (maskToFinset5 23))) :
    evalSubTNK theta222Inc (w4T b) (maskToFinset5 23) (boundaryLegs theta222Inc (maskToFinset5 23)) x =
    ((∑ a0 : Fin 4, ∑ a2 : Fin 4,
      w4L b a0 (x ⟨1, by decide⟩) a2 *
      w4R b (if b then a0 + 3 else a0) (x ⟨4, by decide⟩) (if b then a2 + 3 else a2) : Int) : K) := by
  let eW : ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) ≃
      LegAssign (fun _ : Fin 6 => Fin 4)
        ((maskToFinset5 23).biUnion theta222Inc \ boundaryLegs theta222Inc (maskToFinset5 23)) :=
    { toFun := fun ⟨⟨a0, a2⟩, c0, c2⟩ l => match l with
        | ⟨0, _⟩ => a0 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => c0 | ⟨5, _⟩ => c2
        | ⟨1, h⟩ => absurd h (by decide) | ⟨4, h⟩ => absurd h (by decide)
      invFun := fun w => ((w ⟨0, by decide⟩, w ⟨2, by decide⟩), (w ⟨3, by decide⟩, w ⟨5, by decide⟩))
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  have hm0 : (0 : Fin 5) ∈ maskToFinset5 23 := by decide
  have hm1 : (1 : Fin 5) ∈ maskToFinset5 23 := by decide
  have hm2 : (2 : Fin 5) ∈ maskToFinset5 23 := by decide
  have hm3 : (3 : Fin 5) ∉ maskToFinset5 23 := by decide
  have hm4 : (4 : Fin 5) ∈ maskToFinset5 23 := by decide
  have hb0 : (0 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 23) := by decide
  have hb1 : (1 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 23) := by decide
  have hb2 : (2 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 23) := by decide
  have hb3 : (3 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 23) := by decide
  have hb4 : (4 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 23) := by decide
  have hb5 : (5 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 23) := by decide
  unfold evalSubTNK; rw [← Equiv.sum_comp eW, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a2 _
  rw [Finset.sum_eq_single (if b then a0 + 3 else a0, if b then a2 + 3 else a2)]
  · rw [prod_subtype_eq_prod_dite, Fin.prod_univ_five]
    simp only [hm0, hm1, hm2, hm3, hm4, ↓reduceDIte, mul_one]
    simp [w4T, eW, hb0, hb1, hb2, hb3, hb4, hb5]
  · intro ⟨c0, c2⟩ _ hne
    rw [prod_subtype_eq_prod_dite, Fin.prod_univ_five]
    simp only [hm0, hm1, hm2, hm3, hm4, ↓reduceDIte, mul_one,
      w4T, eW, Equiv.coe_fn_mk, hb0, hb1, hb2, hb3, hb4, hb5]
    by_cases h0 : (if b then a0 + 3 else a0) = c0
    · have h2 : (if b then a2 + 3 else a2) ≠ c2 := fun h2 => hne (Prod.ext h0.symm h2.symm)
      simp [h2]
    · simp [h0]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma w4_eval_27 {K : Type} [Field K] (b : Bool)
    (x : LegAssign (fun _ : Fin 6 => Fin 4) (boundaryLegs theta222Inc (maskToFinset5 27))) :
    evalSubTNK theta222Inc (w4T b) (maskToFinset5 27) (boundaryLegs theta222Inc (maskToFinset5 27)) x =
    ((∑ a1 : Fin 4, ∑ a2 : Fin 4,
      w4L b (x ⟨0, by decide⟩) a1 a2 *
      w4R b (x ⟨3, by decide⟩) (if b then a1 + 3 else a1) (if b then a2 + 3 else a2) : Int) : K) := by
  let eW : ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) ≃
      LegAssign (fun _ : Fin 6 => Fin 4)
        ((maskToFinset5 27).biUnion theta222Inc \ boundaryLegs theta222Inc (maskToFinset5 27)) :=
    { toFun := fun ⟨⟨a1, a2⟩, c1, c2⟩ l => match l with
        | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨4, _⟩ => c1 | ⟨5, _⟩ => c2
        | ⟨0, h⟩ => absurd h (by decide) | ⟨3, h⟩ => absurd h (by decide)
      invFun := fun w => ((w ⟨1, by decide⟩, w ⟨2, by decide⟩), (w ⟨4, by decide⟩, w ⟨5, by decide⟩))
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> first | rfl | exact absurd hl (by decide) }
  have hm0 : (0 : Fin 5) ∈ maskToFinset5 27 := by decide
  have hm1 : (1 : Fin 5) ∈ maskToFinset5 27 := by decide
  have hm2 : (2 : Fin 5) ∉ maskToFinset5 27 := by decide
  have hm3 : (3 : Fin 5) ∈ maskToFinset5 27 := by decide
  have hm4 : (4 : Fin 5) ∈ maskToFinset5 27 := by decide
  have hb0 : (0 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 27) := by decide
  have hb1 : (1 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 27) := by decide
  have hb2 : (2 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 27) := by decide
  have hb3 : (3 : Fin 6) ∈ boundaryLegs theta222Inc (maskToFinset5 27) := by decide
  have hb4 : (4 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 27) := by decide
  have hb5 : (5 : Fin 6) ∉ boundaryLegs theta222Inc (maskToFinset5 27) := by decide
  unfold evalSubTNK; rw [← Equiv.sum_comp eW, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _
  rw [Finset.sum_eq_single (if b then a1 + 3 else a1, if b then a2 + 3 else a2)]
  · rw [prod_subtype_eq_prod_dite, Fin.prod_univ_five]
    simp only [hm0, hm1, hm2, hm3, hm4, ↓reduceDIte, mul_one]
    simp [w4T, eW, hb0, hb1, hb2, hb3, hb4, hb5]
  · intro ⟨c1, c2⟩ _ hne
    rw [prod_subtype_eq_prod_dite, Fin.prod_univ_five]
    simp only [hm0, hm1, hm2, hm3, hm4, ↓reduceDIte, mul_one,
      w4T, eW, Equiv.coe_fn_mk, hb0, hb1, hb2, hb3, hb4, hb5]
    by_cases h1 : (if b then a1 + 3 else a1) = c1
    · have h2 : (if b then a2 + 3 else a2) ≠ c2 := fun h2 => hne (Prod.ext h1.symm h2.symm)
      simp [h2]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma w4_eval_full {K : Type} [Field K] (b : Bool) :
    evalFullTNK theta222Inc (w4T b) ∅ emptyLegAssign =
    ((∑ a0 : Fin 4, ∑ a1 : Fin 4, ∑ a2 : Fin 4,
      w4L b a0 a1 a2 * w4R b (if b then a0 + 3 else a0) (if b then a1 + 3 else a1)
        (if b then a2 + 3 else a2) : Int) : K) := by
  let eW : ((Fin 4 × Fin 4 × Fin 4) × (Fin 4 × Fin 4 × Fin 4)) ≃
      LegAssign (fun _ : Fin 6 => Fin 4) ((Finset.univ : Finset (Fin 5)).biUnion theta222Inc \ ∅) :=
    { toFun := fun ⟨⟨a0, a1, a2⟩, c0, c1, c2⟩ l => match l with
        | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => c0 | ⟨4, _⟩ => c1 | ⟨5, _⟩ => c2
      invFun := fun w => ((w ⟨0, by decide⟩, w ⟨1, by decide⟩, w ⟨2, by decide⟩),
        (w ⟨3, by decide⟩, w ⟨4, by decide⟩, w ⟨5, by decide⟩))
      left_inv := fun ⟨⟨_, _, _⟩, _, _, _⟩ => rfl
      right_inv := fun w => by funext ⟨l, _⟩; fin_cases l <;> rfl }
  unfold evalFullTNK evalSubTNK
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl; intro a0 _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a1 _
  apply Finset.sum_congr rfl; intro a2 _
  rw [Finset.sum_eq_single (if b then a0 + 3 else a0, if b then a1 + 3 else a1, if b then a2 + 3 else a2)]
  · rw [prod_subtype_eq_prod_dite, Fin.prod_univ_five]
    simp [w4T, eW]
  · intro ⟨c0, c1, c2⟩ _ hne
    rw [prod_subtype_eq_prod_dite, Fin.prod_univ_five]
    simp only [Finset.mem_univ, ↓reduceDIte, w4T, eW, Equiv.coe_fn_mk, Finset.notMem_empty]
    by_cases h0 : (if b then a0 + 3 else a0) = c0
    · by_cases h1 : (if b then a1 + 3 else a1) = c1
      · have h2 : (if b then a2 + 3 else a2) ≠ c2 :=
          fun h2 => hne (Prod.ext h0.symm (Prod.ext h1.symm h2.symm))
        simp [h2]
      · simp [h1]
    · simp [h0]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **HEADLINE THEOREM 2B (`mixedTheta222_width4_witness`):**
Explicit width-4 integer witness (`18b-mixed-latin.py` / `18b-mixed-exotic.json`, menu `27313152`)
settling non-entailment on its no-midpoint mixed `Θ(2,2,2)` menu over EVERY field `K` with
`(8 : K) ≠ 0` (in particular `ℚ`, `ℝ`, `ℂ`, and every `[CharZero K]`), with exact full targets
`4 ≠ -4`! -/
theorem mixedTheta222_width4_witness {K : Type} [Field K] (h8 : (8 : K) ≠ 0) :
    (∀ S ∈ width4LatinPrem, S ≠ Finset.univ ∧ IsFactorConn theta222Inc S) ∧
    (∀ i : Fin 3, ({armSite i} : Finset (Fin 5)) ∉ width4LatinPrem) ∧
    TwinLE K theta222Inc width4LatinPrem 4 ∧
    ¬ HyperTNEntailsK K theta222Inc (exactPremSet theta222Inc width4LatinPrem) := by
  have hPropConn : ∀ S ∈ width4LatinPrem, S ≠ Finset.univ ∧ IsFactorConn theta222Inc S := by
    intro S hS
    simp only [width4LatinPrem, Finset.mem_insert, Finset.mem_singleton] at hS
    have hConnOf : ∀ (A : Finset (Fin 5)) (root : Fin 5), root ∈ A →
        (∀ v ∈ A, v = root ∨ FactorAdj theta222Inc root v ∨
          ∃ u ∈ A, FactorAdj theta222Inc root u ∧ FactorAdj theta222Inc u v) →
        IsFactorConn theta222Inc A := by
      intro A root hr hReach
      refine ⟨⟨root, hr⟩, fun a ha b hb => ?_⟩
      have hTo : ∀ v ∈ A, Relation.ReflTransGen
          (fun x y => x ∈ A ∧ y ∈ A ∧ FactorAdj theta222Inc x y) root v := by
        intro v hv
        rcases hReach v hv with rfl | h1 | ⟨u, hu, hru, huv⟩
        · exact .refl
        · exact .tail .refl ⟨hr, hv, h1⟩
        · exact .tail (.tail .refl ⟨hr, hu, hru⟩) ⟨hu, hv, huv⟩
      have hSym : ∀ {x y : Fin 5},
          Relation.ReflTransGen (fun u v => u ∈ A ∧ v ∈ A ∧ FactorAdj theta222Inc u v) x y →
          Relation.ReflTransGen (fun u v => u ∈ A ∧ v ∈ A ∧ FactorAdj theta222Inc u v) y x := by
        intro x y hp; induction hp with
        | refl => exact .refl
        | @tail p q _ hpq ih =>
          rcases hpq with ⟨hpA, hqA, l, hl⟩
          exact Relation.ReflTransGen.head ⟨hqA, hpA, l, Finset.inter_comm (theta222Inc p) (theta222Inc q) ▸ hl⟩ ih
      exact (hSym (hTo a ha)).trans (hTo b hb)
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by decide, hConnOf _ 0 (by decide) fun v hv => ?_⟩
      fin_cases v
      · exact Or.inl rfl
      · exact absurd hv (by decide)
      · exact Or.inr (Or.inl ⟨0, by decide⟩)
      · exact Or.inr (Or.inl ⟨1, by decide⟩)
      · exact Or.inr (Or.inl ⟨2, by decide⟩)
    · refine ⟨by decide, hConnOf _ 1 (by decide) fun v hv => ?_⟩
      fin_cases v
      · exact absurd hv (by decide)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨3, by decide⟩)
      · exact Or.inr (Or.inl ⟨4, by decide⟩)
      · exact absurd hv (by decide)
    · refine ⟨by decide, hConnOf _ 1 (by decide) fun v hv => ?_⟩
      fin_cases v
      · exact absurd hv (by decide)
      · exact Or.inl rfl
      · exact absurd hv (by decide)
      · exact absurd hv (by decide)
      · exact Or.inr (Or.inl ⟨5, by decide⟩)
    · refine ⟨by decide, hConnOf _ 0 (by decide) fun v hv => ?_⟩
      fin_cases v
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨2, by decide, ⟨0, by decide⟩, ⟨3, by decide⟩⟩)
      · exact Or.inr (Or.inl ⟨0, by decide⟩)
      · exact Or.inr (Or.inl ⟨1, by decide⟩)
      · exact absurd hv (by decide)
    · refine ⟨by decide, hConnOf _ 0 (by decide) fun v hv => ?_⟩
      fin_cases v
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨2, by decide, ⟨0, by decide⟩, ⟨3, by decide⟩⟩)
      · exact Or.inr (Or.inl ⟨0, by decide⟩)
      · exact absurd hv (by decide)
      · exact Or.inr (Or.inl ⟨2, by decide⟩)
    · refine ⟨by decide, hConnOf _ 0 (by decide) fun v hv => ?_⟩
      fin_cases v
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨3, by decide, ⟨1, by decide⟩, ⟨4, by decide⟩⟩)
      · exact absurd hv (by decide)
      · exact Or.inr (Or.inl ⟨1, by decide⟩)
      · exact Or.inr (Or.inl ⟨2, by decide⟩)
  have hNoMid : ∀ i : Fin 3, ({armSite i} : Finset (Fin 5)) ∉ width4LatinPrem := by
    intro i; fin_cases i <;> decide
  have hv := w4Latin_collapsed_valid
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  have hTwin : TwinLE K theta222Inc width4LatinPrem 4 := by
    refine ⟨fun _ => Fin 4, fun _ => inferInstance, fun _ => inferInstance, fun _ => by simp,
      w4T false, w4T true, ?_, ?_⟩
    · intro A hA
      simp only [width4LatinPrem, Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl
      · funext x
        rw [w4_eval_29 false x, w4_eval_29 true x]
        have hEq := hv.1.1.1.1.1.1.1 (x ⟨3, by decide⟩) (List.mem_finRange _)
          (x ⟨4, by decide⟩) (List.mem_finRange _) (x ⟨5, by decide⟩) (List.mem_finRange _)
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hEq]
      · funext x
        rw [w4_eval_14 false x, w4_eval_14 true x]
        have hEq := hv.1.1.1.1.1.1.2 (x ⟨0, by decide⟩) (List.mem_finRange _)
          (x ⟨1, by decide⟩) (List.mem_finRange _) (x ⟨5, by decide⟩) (List.mem_finRange _)
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [hEq]
      · funext x
        rw [w4_eval_18 false x, w4_eval_18 true x]
        have hEq := hv.1.1.1.1.1.2 (x ⟨3, by decide⟩) (List.mem_finRange _)
          (x ⟨4, by decide⟩) (List.mem_finRange _) (x ⟨2, by decide⟩) (List.mem_finRange _)
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [hEq]
      · funext x
        rw [w4_eval_15 false x, w4_eval_15 true x]; congr 1
        have hEq := hv.1.1.1.1.2 (x ⟨2, by decide⟩) (List.mem_finRange _) (x ⟨5, by decide⟩) (List.mem_finRange _)
        simp_rw [foldl_finRange4_int, zero_add] at hEq
        simpa only [Bool.false_eq_true, ↓reduceIte] using hEq
      · funext x
        rw [w4_eval_23 false x, w4_eval_23 true x]; congr 1
        have hEq := hv.1.1.1.2 (x ⟨1, by decide⟩) (List.mem_finRange _) (x ⟨4, by decide⟩) (List.mem_finRange _)
        simp_rw [foldl_finRange4_int, zero_add] at hEq
        simpa only [Bool.false_eq_true, ↓reduceIte] using hEq
      · funext x
        rw [w4_eval_27 false x, w4_eval_27 true x]; congr 1
        have hEq := hv.1.1.2 (x ⟨0, by decide⟩) (List.mem_finRange _) (x ⟨3, by decide⟩) (List.mem_finRange _)
        simp_rw [foldl_finRange4_int, zero_add] at hEq
        simpa only [Bool.false_eq_true, ↓reduceIte] using hEq
    · intro hEq
      have hx := congrFun hEq emptyLegAssign
      rw [w4_eval_full false, w4_eval_full true] at hx
      have ht0 := hv.1.2; have ht1 := hv.2
      simp_rw [foldl_finRange4_int, zero_add] at ht0 ht1
      simp only [Bool.false_eq_true, ↓reduceIte] at hx
      rw [ht0, ht1] at hx
      have h8Zero : (8 : K) = 0 := by
        calc (8 : K) = (4 : K) - (-4 : K) := by ring
          _ = 0 := sub_eq_zero.mpr (by simpa using hx)
      exact h8 h8Zero
  exact ⟨hPropConn, hNoMid, hTwin, hTwin.not_hyperTNEntailsK⟩

end MixedThetaWidth4

/-! ==========================================================================
## Part 5 — Characteristic-General Pairwise-Intersecting Tag Construction
========================================================================== -/

section IntersectingTags

/-- Per-arm tag space for the Round 18b additive tag construction (`18b-intersecting-tags.md`):
given `m` complete-arm sets `S : Fin m → Finset (Fin n)` and modulus `q`, arm `i` carries a tuple
of `ZMod q` coordinates indexed by `{j : Fin m // i ∈ S j}`! -/
def InterTag {n m : ℕ} (S : Fin m → Finset (Fin n)) (q : ℕ) (i : Fin n) : Type :=
  {j : Fin m // i ∈ S j} → ZMod q

instance instFintypeInterTag {n m : ℕ} (S : Fin m → Finset (Fin n)) (q : ℕ) [NeZero q] (i : Fin n) :
    Fintype (InterTag S q i) :=
  inferInstanceAs (Fintype ({j : Fin m // i ∈ S j} → ZMod q))

instance instDecEqInterTag {n m : ℕ} (S : Fin m → Finset (Fin n)) (q : ℕ) [NeZero q] (i : Fin n) :
    DecidableEq (InterTag S q i) :=
  inferInstanceAs (DecidableEq ({j : Fin m // i ∈ S j} → ZMod q))

/-- Exact per-arm tag dimension: `Fintype.card (InterTag S q i) = q ^ |{j | i ∈ S j}|`. -/
lemma interTag_card {n m : ℕ} (S : Fin m → Finset (Fin n)) (q : ℕ) [NeZero q] (i : Fin n) :
    Fintype.card (InterTag S q i) = q ^ (Finset.univ.filter (fun j : Fin m => i ∈ S j)).card := by
  rw [show Fintype.card (InterTag S q i) = Fintype.card ({j : Fin m // i ∈ S j} → ZMod q) from rfl,
      Fintype.card_fun, ZMod.card, Fintype.card_subtype]

/-- Pack a tuple `z : Fin m → ZMod q` across all arms by placing `z j` on every arm `i ∈ S j`. -/
def packWord {n m : ℕ} (S : Fin m → Finset (Fin n)) (q : ℕ) (z : Fin m → ZMod q) :
    ∀ i : Fin n, InterTag S q i :=
  fun _ j => z j.val

/-- Additive tag basis tensor `u_a` (`18b-intersecting-tags.md`): `1` on every packed word
`packWord S q z` with `∑ j, z j = a`, and `0` elsewhere! -/
noncomputable def addTagTensor (K : Type) [Field K] {n m : ℕ}
    (S : Fin m → Finset (Fin n)) (q : ℕ) (a : ZMod q)
    (τ : ∀ i : Fin n, InterTag S q i) : K :=
  by
    classical
    exact if ∃ z : Fin m → ZMod q, packWord S q z = τ ∧ (∑ j : Fin m, z j) = a then 1 else 0

/-- **Intersection Access Lemma (`packWord_restrict_inj`):**
If `U ⊆ Fin n` intersects every `S j`, then restricting `packWord S q z` to arms `i ∈ U`
uniquely determines the entire tuple `z : Fin m → ZMod q`! -/
lemma packWord_restrict_inj {n m : ℕ} {S : Fin m → Finset (Fin n)} {q : ℕ}
    {U : Finset (Fin n)} (hMeet : ∀ j : Fin m, (U ∩ S j).Nonempty)
    {z₁ z₂ : Fin m → ZMod q}
    (hEq : ∀ i : ↥U, packWord S q z₁ i.val = packWord S q z₂ i.val) :
    z₁ = z₂ := by
  funext j
  rcases hMeet j with ⟨i, hi⟩
  rcases Finset.mem_inter.mp hi with ⟨hiU, hiS⟩
  exact congrFun (hEq ⟨i, hiU⟩) ⟨j, hiS⟩

/-- **Characteristic-General Pairwise-Intersecting Tag Code (`intersectingTags_universalTagCode`):**
Over **ANY** field `K` (including positive characteristic `p`), for any `n ≥ 1`, any `r ≤ q` with
`1 ≤ q` and `(q : K) ≠ 0`, and any nonempty family `masks` of nonempty pairwise-intersecting arm
sets on `Fin n`, the Round 18b additive tag construction builds a `UniversalTagCode K n r masks`
with:
- per-arm tag dimension `q ^ |{U ∈ masks | i ∈ U}|`,
- diagonal, `a`-independent exterior partial traces on every `U ∈ masks`, and
- exact full contraction norm `(q : K) ^ (masks.card - 1) ≠ 0`! -/
theorem intersectingTags_universalTagCode {K : Type} [Field K] {n r q : ℕ}
    (hq1 : 1 ≤ q) (hrq : r ≤ q) (hqK : (q : K) ≠ 0)
    (masks : Finset (Finset (Fin n))) (hMasksNE : masks.Nonempty)
    (hNE : ∀ U ∈ masks, U.Nonempty)
    (hInt : ∀ U ∈ masks, ∀ V ∈ masks, (U ∩ V).Nonempty) :
    ∃ C : UniversalTagCode K n r masks,
      (∀ i : Fin n, Fintype.card (C.Tag i) = q ^ (masks.filter (fun U => i ∈ U)).card) ∧
      (∀ U ∈ masks, ∀ t : Fin r, ∀ α β : LegAssign C.Tag (Finset.univ \ U),
        α ≠ β → tagPartialContract (C.x t) (C.y t) U α β = 0) ∧
      (∀ t : Fin r, fullTagContract (C.x t) (C.y t) = (q : K) ^ (masks.card - 1)) := by
  classical
  have : NeZero q := ⟨by omega⟩
  let m := masks.card
  have hmPos : 1 ≤ m := Finset.one_le_card.mpr hMasksNE
  let eM : Fin m ≃ ↥masks := (Fintype.equivFinOfCardEq (Fintype.card_coe masks)).symm
  let S : Fin m → Finset (Fin n) := fun j => (eM j).val
  have hSInt : ∀ U ∈ masks, ∀ j : Fin m, (U ∩ S j).Nonempty := fun U hU j =>
    hInt U hU (eM j).val (eM j).2
  have hSNE : ∀ j : Fin m, (S j).Nonempty := fun j => hNE (eM j).val (eM j).2
  have hCastInj : ∀ t u : Fin r, (t.val : ZMod q) = (u.val : ZMod q) → t = u := by
    intro t u hEq
    have hv := congrArg ZMod.val hEq
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le t.2 hrq),
        ZMod.val_natCast_of_lt (lt_of_lt_of_le u.2 hrq)] at hv
    exact Fin.ext hv
  let uTensor (t : Fin r) : (∀ i : Fin n, InterTag S q i) → K :=
    addTagTensor K S q (t.val : ZMod q)
  have hDiagAndOff : ∀ U ∈ masks, ∀ (a b : ZMod q) (α β : LegAssign (InterTag S q) (Finset.univ \ U)),
      (a ≠ b → tagPartialContract (addTagTensor K S q a) (addTagTensor K S q b) U α β = 0) ∧
      (α ≠ β → tagPartialContract (addTagTensor K S q a) (addTagTensor K S q b) U α β = 0) := by
    intro U hU a b α β
    constructor <;> intro hNe
    · unfold tagPartialContract
      apply Finset.sum_eq_zero; intro w _
      unfold addTagTensor
      by_cases h1 : ∃ z₁ : Fin m → ZMod q,
          packWord S q z₁ = (fun i => if h : i ∈ U then w ⟨i, h⟩ else α ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) ∧
          (∑ j : Fin m, z₁ j) = a
      · by_cases h2 : ∃ z₂ : Fin m → ZMod q,
            packWord S q z₂ = (fun i => if h : i ∈ U then w ⟨i, h⟩ else β ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) ∧
            (∑ j : Fin m, z₂ j) = b
        · exfalso
          rcases h1 with ⟨z₁, hz₁, hs₁⟩; rcases h2 with ⟨z₂, hz₂, hs₂⟩
          have hzEq : z₁ = z₂ := packWord_restrict_inj (hSInt U hU) fun ⟨i, hi⟩ => by
            have e1 := congrFun hz₁ i; have e2 := congrFun hz₂ i
            simp only [hi, ↓reduceDIte] at e1 e2; exact e1.trans e2.symm
          exact hNe (hs₁.symm.trans (hzEq ▸ hs₂))
        · simp [h1, h2]
      · simp [h1]
    · unfold tagPartialContract
      apply Finset.sum_eq_zero; intro w _
      unfold addTagTensor
      by_cases h1 : ∃ z₁ : Fin m → ZMod q,
          packWord S q z₁ = (fun i => if h : i ∈ U then w ⟨i, h⟩ else α ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) ∧
          (∑ j : Fin m, z₁ j) = a
      · by_cases h2 : ∃ z₂ : Fin m → ZMod q,
            packWord S q z₂ = (fun i => if h : i ∈ U then w ⟨i, h⟩ else β ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) ∧
            (∑ j : Fin m, z₂ j) = b
        · exfalso
          rcases h1 with ⟨z₁, hz₁, _⟩; rcases h2 with ⟨z₂, hz₂, _⟩
          have hzEq : z₁ = z₂ := packWord_restrict_inj (hSInt U hU) fun ⟨i, hi⟩ => by
            have e1 := congrFun hz₁ i; have e2 := congrFun hz₂ i
            simp only [hi, ↓reduceDIte] at e1 e2; exact e1.trans e2.symm
          apply hNe; funext ⟨i, hi⟩
          have hiNotU : i ∉ U := (Finset.mem_sdiff.mp hi).2
          have e1 := congrFun hz₁ i; have e2 := congrFun hz₂ i
          simp only [hiNotU, ↓reduceDIte] at e1 e2
          exact e1.symm.trans ((congrFun (congrArg (packWord S q) hzEq) i).trans e2)
        · simp [h1, h2]
      · simp [h1]
  have hDiagConst : ∀ U ∈ masks, ∀ (a₁ a₂ : ZMod q) (α β : LegAssign (InterTag S q) (Finset.univ \ U)),
      tagPartialContract (addTagTensor K S q a₁) (addTagTensor K S q a₁) U α β =
        tagPartialContract (addTagTensor K S q a₂) (addTagTensor K S q a₂) U α β := by
    intro U hU a₁ a₂ α β
    by_cases hαβ : α = β
    · subst hαβ
      let j₀ : Fin m := eM.symm ⟨U, hU⟩
      have hSj0 : S j₀ = U := by simp [S, j₀]
      -- Shift ONLY coordinate `j₀` by `δ = a₁ - a₂` on every arm `i ∈ U = S j₀`!
      let δ : ZMod q := a₁ - a₂
      let shiftW (s : ZMod q) (w : LegAssign (InterTag S q) U) : LegAssign (InterTag S q) U :=
        fun i j => w i j + if j.val = j₀ then s else 0
      let eW : LegAssign (InterTag S q) U ≃ LegAssign (InterTag S q) U :=
        { toFun := shiftW δ
          invFun := shiftW (-δ)
          left_inv := fun w => by funext i j; dsimp only [shiftW]; split_ifs <;> ring
          right_inv := fun w => by funext i j; dsimp only [shiftW]; split_ifs <;> ring }
      unfold tagPartialContract
      rw [← Equiv.sum_comp eW]
      apply Finset.sum_congr rfl; intro w _
      have hShiftIff :
          (∃ z : Fin m → ZMod q,
            packWord S q z = (fun i => if h : i ∈ U then eW w ⟨i, h⟩ else α ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) ∧
            (∑ j : Fin m, z j) = a₁) ↔
          (∃ z : Fin m → ZMod q,
            packWord S q z = (fun i => if h : i ∈ U then w ⟨i, h⟩ else α ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) ∧
            (∑ j : Fin m, z j) = a₂) := by
        constructor
        · rintro ⟨z, hz, hSum⟩
          refine ⟨fun j => z j - if j = j₀ then δ else 0, ?_, ?_⟩
          · funext i ⟨j, hj⟩
            have hzi := congrFun (congrFun hz i) ⟨j, hj⟩
            by_cases hi : i ∈ U
            · simp only [packWord, hi, ↓reduceDIte] at hzi ⊢
              rw [hzi]; change (w ⟨i, hi⟩ ⟨j, hj⟩ + _) - _ = _; exact add_sub_cancel_right _ _
            · have hjNe : j ≠ j₀ := fun h => hi (hSj0 ▸ (h ▸ hj))
              simp only [packWord, hi, hjNe, ↓reduceDIte, ↓reduceIte, sub_zero] at hzi ⊢
              exact hzi
          · simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hSum]
            dsimp only [δ]; ring
        · rintro ⟨z, hz, hSum⟩
          refine ⟨fun j => z j + if j = j₀ then δ else 0, ?_, ?_⟩
          · funext i ⟨j, hj⟩
            have hzi := congrFun (congrFun hz i) ⟨j, hj⟩
            by_cases hi : i ∈ U
            · simp only [packWord, hi, ↓reduceDIte] at hzi ⊢
              change z j + _ = w ⟨i, hi⟩ ⟨j, hj⟩ + _; rw [hzi]
            · have hjNe : j ≠ j₀ := fun h => hi (hSj0 ▸ (h ▸ hj))
              simp only [packWord, hi, hjNe, ↓reduceDIte, ↓reduceIte, add_zero] at hzi ⊢
              exact hzi
          · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hSum]
            dsimp only [δ]; ring
      by_cases hEx : ∃ z : Fin m → ZMod q,
          packWord S q z = (fun i => if h : i ∈ U then w ⟨i, h⟩ else α ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) ∧
          (∑ j : Fin m, z j) = a₂
      · simp [addTagTensor, hEx, hShiftIff.mpr hEx]
      · have hEx' : ¬ ∃ z : Fin m → ZMod q,
            packWord S q z = (fun i => if h : i ∈ U then eW w ⟨i, h⟩ else α ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) ∧
            (∑ j : Fin m, z j) = a₁ := fun h => hEx (hShiftIff.mp h)
        simp [addTagTensor, hEx, hEx']
    · rw [(hDiagAndOff U hU a₁ a₁ α β).2 hαβ, (hDiagAndOff U hU a₂ a₂ α β).2 hαβ]
  have hFullVal : ∀ (a b : ZMod q),
      fullTagContract (addTagTensor K S q a) (addTagTensor K S q b) =
        if a = b then (q : K) ^ (m - 1) else 0 := by
    intro a b
    have hPackInj : Function.Injective (packWord S q) := fun z₁ z₂ h =>
      packWord_restrict_inj (U := Finset.univ) (fun j => by simpa using hSNE j) (fun i => congrFun h i.val)
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      unfold fullTagContract
      have hTerm : ∀ τ : (∀ i : Fin n, InterTag S q i),
          addTagTensor K S q a τ * addTagTensor K S q a τ =
          if ∃ z : Fin m → ZMod q, packWord S q z = τ ∧ (∑ j : Fin m, z j) = a then (1 : K) else 0 := by
        intro τ; unfold addTagTensor; split_ifs <;> ring
      simp_rw [hTerm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      let S_a : Finset (Fin m → ZMod q) := Finset.univ.filter (fun z => (∑ j : Fin m, z j) = a)
      have hCardEq : (Finset.univ.filter (fun τ : (∀ i : Fin n, InterTag S q i) =>
          ∃ z : Fin m → ZMod q, packWord S q z = τ ∧ (∑ j : Fin m, z j) = a)).card = S_a.card := by
        symm
        refine Finset.card_bij (fun z _ => packWord S q z) ?_ ?_ ?_
        · intro z hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, rfl, (Finset.mem_filter.mp hz).2⟩
        · intro z₁ _ z₂ _ h; exact hPackInj h
        · intro τ hτ
          rcases (Finset.mem_filter.mp hτ).2 with ⟨z, rfl, hs⟩
          exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hs⟩, rfl⟩
      rw [hCardEq]
      -- Bijection `S_a ≃ ({j : Fin m // j ≠ ⟨0, hmPos⟩} → ZMod q)` has card `q ^ (m - 1)`!
      let j₀ : Fin m := ⟨0, hmPos⟩
      let eSa : ↥S_a ≃ ({j : Fin m // j ≠ j₀} → ZMod q) :=
        { toFun := fun z j => z.val j.val
          invFun := fun f =>
            ⟨fun j => if h : j = j₀ then a - ∑ k : {k : Fin m // k ≠ j₀}, f k else f ⟨j, h⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
               rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
               simp only [↓reduceDIte]
               have hErase : (∑ x ∈ Finset.univ.erase j₀,
                   if h : x = j₀ then a - ∑ k : {k : Fin m // k ≠ j₀}, f k else f ⟨x, h⟩) =
                   ∑ k : {k : Fin m // k ≠ j₀}, f k := by
                 rw [← Finset.sum_coe_sort (Finset.univ.erase j₀)]
                 refine Fintype.sum_equiv
                   { toFun := fun x => ⟨x.val, (Finset.mem_erase.mp x.2).1⟩
                     invFun := fun k => ⟨k.val, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ k.val⟩⟩
                     left_inv := fun _ => rfl
                     right_inv := fun _ => rfl } _ _ (fun x => by simp [(Finset.mem_erase.mp x.2).1])
               rw [hErase]; ring⟩⟩
          left_inv := fun ⟨z, hz⟩ => by
            apply Subtype.ext; funext j
            by_cases hj : j = j₀
            · subst hj; simp only [↓reduceDIte]
              have hSum := (Finset.mem_filter.mp hz).2
              rw [← Finset.add_sum_erase Finset.univ z (Finset.mem_univ j₀)] at hSum
              have hEr : (∑ k : {k : Fin m // k ≠ j₀}, z k.val) = ∑ x ∈ Finset.univ.erase j₀, z x := by
                rw [← Finset.sum_coe_sort (Finset.univ.erase j₀)]
                symm
                refine Fintype.sum_equiv
                  { toFun := fun x => ⟨x.val, (Finset.mem_erase.mp x.2).1⟩
                    invFun := fun k => ⟨k.val, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ k.val⟩⟩
                    left_inv := fun _ => rfl
                    right_inv := fun _ => rfl } _ _ (fun _ => rfl)
              rw [hEr, ← hSum]; ring
            · simp [hj]
          right_inv := fun f => by funext ⟨j, hj⟩; simp [hj] }
      have hCardSa : S_a.card = q ^ (m - 1) := by
        rw [← Fintype.card_coe, Fintype.card_congr eSa, Fintype.card_fun, ZMod.card,
            Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
      rw [hCardSa, Nat.cast_pow]
    · simp only [hab, ↓reduceIte]
      unfold fullTagContract addTagTensor
      apply Finset.sum_eq_zero; intro τ _
      by_cases h1 : ∃ z₁ : Fin m → ZMod q, packWord S q z₁ = τ ∧ (∑ j : Fin m, z₁ j) = a
      · by_cases h2 : ∃ z₂ : Fin m → ZMod q, packWord S q z₂ = τ ∧ (∑ j : Fin m, z₂ j) = b
        · exfalso
          rcases h1 with ⟨z₁, hz₁, hs₁⟩; rcases h2 with ⟨z₂, hz₂, hs₂⟩
          have hzEq := hPackInj (hz₁.trans hz₂.symm)
          exact hab (hs₁.symm.trans (hzEq ▸ hs₂))
        · simp [h1, h2]
      · simp [h1]
  refine ⟨{
    Tag := InterTag S q
    instFin := fun _ => inferInstance
    instDec := fun _ => inferInstance
    x := uTensor
    y := uTensor
    offDiag_zero := fun U hU t u htu α β =>
      (hDiagAndOff U hU (t.val : ZMod q) (u.val : ZMod q) α β).1 (fun h => htu (hCastInj t u h))
    diag_const := fun U hU t₁ t₂ α β =>
      hDiagConst U hU (t₁.val : ZMod q) (t₂.val : ZMod q) α β
    full_offDiag_zero := fun t u htu => by
      have h := hFullVal (t.val : ZMod q) (u.val : ZMod q)
      have hne : (t.val : ZMod q) ≠ (u.val : ZMod q) := fun he => htu (hCastInj t u he)
      simpa [uTensor, hne] using h
    full_diag_const := ⟨(q : K) ^ (m - 1), pow_ne_zero _ hqK, fun t => by
      simpa [uTensor] using hFullVal (t.val : ZMod q) (t.val : ZMod q)⟩
  }, ?_, ?_, ?_⟩
  · intro i
    change Fintype.card (InterTag S q i) = _
    rw [interTag_card]
    congr 1
    refine Finset.card_bij (fun j _ => (eM j).val) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨(eM j).2, (Finset.mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ hEq; exact eM.injective (Subtype.ext hEq)
    · intro U hU
      rcases Finset.mem_filter.mp hU with ⟨hUM, hiU⟩
      exact ⟨eM.symm ⟨U, hUM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [S] using hiU⟩,
        by simp⟩
  · intro U hU t α β hNe
    exact (hDiagAndOff U hU (t.val : ZMod q) (t.val : ZMod q) α β).2 hNe
  · intro t
    simpa [uTensor] using hFullVal (t.val : ZMod q) (t.val : ZMod q)

/-- **HEADLINE THEOREM 2C (`intersectingTags_hubSum_realization`):**
Complete Round 18b Hub-Linearization Realization (`18b-intersecting-tags.md`) over **ANY** field `K`
(including positive characteristic `p` whenever `p ∤ q`):
for any `n ≥ 1`, any connected premise family `P` on `thetaMArmInc n` whose complete-arm sets
`mBothHubMasks P` are nonempty and pairwise intersecting, any fixed arm pencils `A`, and any
rank-`r` hub sum `z = ∑_{a < r} L_a ⊗ R_a` annihilating all two-hub boundary differences with
nonzero target difference, choosing any modulus `q ≥ max r 1` with `(q : K) ≠ 0` realizes `z` as
a genuine physical separating twin `(T₀, T₁)` on `thetaMArmInc n` (with arm-`i` tag expansion factor
`q ^ |{U ∈ mBothHubMasks P | i ∈ U}|` when `mBothHubMasks P` is nonempty, or `1` when empty),
establishing `¬ HyperTNEntailsK K (thetaMArmInc n) (exactPremSet (thetaMArmInc n) P)`! -/
theorem intersectingTags_hubSum_realization {K : Type} [Field K] {n r q : ℕ}
    (hn : 1 ≤ n) (hq1 : 1 ≤ q) (hrq : r ≤ q) (hqK : (q : K) ≠ 0)
    {P : Finset (Finset (Fin (n + 2)))}
    (hConn : ∀ S ∈ P, IsFactorConn (thetaMArmInc n) S)
    (hNE : ∀ U ∈ mBothHubMasks P, U.Nonempty)
    (hInt : ∀ U ∈ mBothHubMasks P, ∀ V ∈ mBothHubMasks P, (U ∩ V).Nonempty)
    (A : AllowedArmPencils K n P) (z : AllowedHubTensorProduct A r)
    (hp : ∀ U ∈ mBothHubMasks P, ∀ aO cO, linearBoundaryDiff A z U aO cO = 0)
    (ht : linearTargetDiff A z ≠ 0) :
    (∃ C : UniversalTagCode K n r (mBothHubMasks P),
      ((mBothHubMasks P).Nonempty →
        ∀ i : Fin n, Fintype.card (C.Tag i) = q ^ ((mBothHubMasks P).filter (fun U => i ∈ U)).card) ∧
      ∃ (T₀ T₁ : ∀ e : Fin (n + 2), HNTensorK K (armWireDom A C) (thetaMArmInc n e)),
        (∀ S ∈ P, evalSubTNK (thetaMArmInc n) T₀ S (boundaryLegs (thetaMArmInc n) S) =
          evalSubTNK (thetaMArmInc n) T₁ S (boundaryLegs (thetaMArmInc n) S)) ∧
        evalFullTNK (thetaMArmInc n) T₀ ∅ ≠ evalFullTNK (thetaMArmInc n) T₁ ∅) ∧
    ¬ HyperTNEntailsK K (thetaMArmInc n) (exactPremSet (thetaMArmInc n) P) := by
  by_cases hEmpty : mBothHubMasks P = ∅
  · -- Empty two-hub family: trivial single-arm `Fin r` selector code works over EVERY field `K`!
    let i₀ : Fin n := ⟨0, by omega⟩
    let Tag : Fin n → Type := fun i => if i = i₀ then Fin r else PUnit
    have : ∀ i, Fintype (Tag i) := fun i => by dsimp only [Tag]; split_ifs <;> infer_instance
    have : ∀ i, DecidableEq (Tag i) := fun i => by dsimp only [Tag]; split_ifs <;> infer_instance
    have hTag0 : Tag i₀ = Fin r := by simp [Tag]
    let toR (v : Tag i₀) : Fin r := cast hTag0 v
    let ofR (t : Fin r) : Tag i₀ := cast hTag0.symm t
    let C : UniversalTagCode K n r (mBothHubMasks P) :=
      { Tag := Tag
        instFin := fun _ => inferInstance
        instDec := fun _ => inferInstance
        x := fun t τ => if toR (τ i₀) = t then 1 else 0
        y := fun u τ => if toR (τ i₀) = u then 1 else 0
        offDiag_zero := fun U hU => False.elim (by rw [hEmpty] at hU; exact Finset.notMem_empty U hU)
        diag_const := fun U hU => False.elim (by rw [hEmpty] at hU; exact Finset.notMem_empty U hU)
        full_offDiag_zero := fun t u htu => by
          unfold fullTagContract; apply Finset.sum_eq_zero; intro τ _
          by_cases h : toR (τ i₀) = t <;> simp [h, htu]
        full_diag_const := ⟨1, one_ne_zero, fun t => by
          unfold fullTagContract
          let τ₀ : ∀ i : Fin n, Tag i := fun i =>
            if h : i = i₀ then h ▸ ofR t
            else cast (by simp [Tag, h] : PUnit = Tag i) PUnit.unit
          rw [Finset.sum_eq_single τ₀]
          · simp [τ₀, toR, ofR]
          · intro τ _ hne
            have hNe0 : toR (τ i₀) ≠ t := by
              intro hEq; apply hne; funext i
              by_cases hi : i = i₀
              · subst hi; simp only [τ₀, ↓reduceDIte]
                have hOfTo : ofR (toR (τ i₀)) = τ i₀ := by simp [toR, ofR]
                rw [← hOfTo, hEq]
              · have hSub : Subsingleton (Tag i) := by dsimp only [Tag]; simp only [hi, ↓reduceIte]; infer_instance
                exact Subsingleton.elim _ _
            simp [hNe0]
          · intro h; exact absurd (Finset.mem_univ _) h⟩ }
    rcases thetaMArm_tagCode_lift hConn A z C hp ht with ⟨T₀, T₁, hPrem, hSep⟩
    refine ⟨⟨C, fun hNE' => absurd hEmpty (Finset.nonempty_iff_ne_empty.mp hNE'), T₀, T₁, hPrem, hSep⟩,
      fun hEnt => hSep ((hyperTNEntailsK_exactPremSet_iff K (thetaMArmInc n) P).mp hEnt _ T₀ T₁ hPrem)⟩
  · have hMasksNE : (mBothHubMasks P).Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
    rcases intersectingTags_universalTagCode hq1 hrq hqK (mBothHubMasks P) hMasksNE hNE hInt with
      ⟨C, hCard, _, _⟩
    rcases thetaMArm_tagCode_lift hConn A z C hp ht with ⟨T₀, T₁, hPrem, hSep⟩
    refine ⟨⟨C, fun _ => hCard, T₀, T₁, hPrem, hSep⟩,
      fun hEnt => hSep ((hyperTNEntailsK_exactPremSet_iff K (thetaMArmInc n) P).mp hEnt _ T₀ T₁ hPrem)⟩

end IntersectingTags

end WedgeCensusAndMixedTheta
end R18
end Causality
