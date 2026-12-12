import Causality.TCCycleDichotomyAndNestedMarkov

/-!
# Feedback-Edge Cut Uniform Cutoff, `99aacc86` Buffer Non-Necessity, Multilinear Interpolation Counterexample, & Triangle Marginal Non-Separation (`TCFeedbackCutAndInterpolation`)

Four sharp structural theorems extending Modules #119–#120 on Goal 2B (degree-2 cyclic
decidability), the `k = 5` diamond frontier (`99aacc86`), and Goal 2A (SEM vs.
`CrossScopeDistrictModel` separation):

## Part 1 — General Degree-2 Feedback-Edge Cut Uniform Dimension Cutoff
* `degree2_feedbackCut_uniform_cutoff`: On **ANY** finite degree-2 tensor network
  `(E, L, inc, ep₁, ep₂)` with factor-connected exact-boundary premises `Prem`, if there exists
  a feedback-edge set `F : Finset L` such that (a) no leg in `F` is summed (internal) in any
  premise and (b) deleting `F` leaves a rooted forest on `L \ F`, then any counterexample
  compresses to a real counterexample with **`d l = 1` on every cut leg `l ∈ F`** and
  **`d l ≤ (2 * (Prem.card + 1)) ^ (Fintype.card E)` on every remaining leg `l ∉ F`**!
* `figure8_feedbackCut_cutoff`, `theta_feedbackCut_cutoff`: Concrete instantiations on the
  degree-2 figure-eight (deleting one unsummed edge per lobe) and the degree-2 `Θ`-graph
  (deleting one unsummed edge on two distinct paths).

## Part 2 — Exact `99aacc86` Outside-34-Buffer Non-Necessity Witness
* `f99_ex_hK`, `f99_ex_zero_34buffer_21`, `f99_ex_zero_34buffer_12`: The exact 3-point frame pair
  with `x` on wires `0, 1, 2` and `x + t y` vs `x + t z` (`t = 1, 2, 3`, weights `3, -3, 1`) on
  wires `3, 4` shares the common root `x^{⊗ 5}` and has **zero** anchor-specific 34-buffer
  intersection in **both** directions.
* `f99aacc86_outside_34buffer_still_entails`: Despite escaping both directed 34-buffer spans,
  NO `SplitBoxTwin` on `99aacc86` exists with this frame pair (endpoint equality is still forced
  for every sink!).

## Part 3 — Exact 2-Node Multilinear Interpolation Counterexample & Jointly-Affine Sufficiency
* `twoNode_multilinear_interp_breaks_input`: On binary `A → B` with inputs `{P(A), P(B)}` and
  target `P(B | do(A))`, the two positive SEMs `(3/4; 1/4, 3/4)` and `(3/4; 7/16, 11/16)` agree
  on both inputs (`P(B=1) = 5/8`) and differ on the target (`1/4 ≠ 7/16`), yet per-district
  linear interpolation with the uniform model gives `Δ P_t(B=1) = t(1 - t)/16 ≠ 0` for EVERY
  `t ∈ (0, 1)`.
* `jointly_affine_interp_preserves`: Contrast — when inputs and target are jointly affine in the
  interpolated coordinates, interpolation preserves input agreement and scales the target gap by `t`.

## Part 4 — Pure Bidirected Triangle Ordinary-Marginal Non-Separation
* `triangle_marginal_PGIdentifiable_iff_contains`: On the binary bidirected triangle
  `0 ↔ 1 ↔ 2 ↔ 0` with arbitrary ordinary-marginal inputs `𝒟` and nonempty target `Y`,
  `PGIdentifiableOn triGraph triDom 𝒟 Y ∅ ↔ ∃ X ∈ 𝒟, Y ⊆ X` (proved via the exact rational
  `ε = 1/64` spanning-tree SEM perturbation `P_ε(z) = (1/8)(1 + (1/64) ∏_{i ∈ Y} sgn(z_i))`).
* `triangle_marginal_no_crossScope_separation`: Consequently, despite Module #120's SEM
  non-density (`triangle_crossScope_not_in_sem_closure`), ordinary marginals on the pure
  bidirected triangle CANNOT separate `PGIdentifiable` from `CrossScopeDistrictModel`-identifiability!
-/

namespace Causality.TCFeedbackCutAndInterpolation

open Causality.TCGeneralTNGenInv
open Causality.TCDegree2Realification
open Causality.TCK10K12Resolution
open Causality.TCAffRelLiftAndDiamondSpan
open Causality.TCForestDecidabilityAndBlockTransfer
open Causality.TCCycleDichotomyAndNestedMarkov
open Causality.PartialScope
open Causality.TransferCalculus
open scoped BigOperators

/-! ==========================================================================
## Part 1 — General Degree-2 Feedback-Edge Cut Uniform Dimension Cutoff
========================================================================== -/

section FeedbackEdgeCut

/-- A leg subset `F : Finset L` is unsummed by premise `(A, O)` if every leg of `F` touching `A`
remains open in `O` (i.e., `F` contains no internal/contracted leg of `(A, O)`). -/
def IsUnsummedCut {E L : Type} [DecidableEq L] (inc : E → Finset L)
    (Prem : Finset (Finset E × Finset L)) (F : Finset L) : Prop :=
  ∀ p ∈ Prem, ∀ l ∈ F, l ∈ p.1.biUnion inc → l ∈ p.2

/-- Reduced leg type after deleting the feedback-edge cut `F`. -/
abbrev CutLeg (L : Type) (F : Finset L) := { l : L // l ∉ F }

/-- Reduced incidence map after deleting `F`. -/
def cutInc {E L : Type} [DecidableEq L] (inc : E → Finset L) (F : Finset L) (e : E) :
    Finset (CutLeg L F) :=
  (inc e \ F).attach.map
    ⟨fun (x : ↥(inc e \ F)) => (⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩ : CutLeg L F),
     fun _ _ h => Subtype.ext (congrArg (fun z : CutLeg L F => z.1) h)⟩

lemma mem_cutInc_iff {E L : Type} [DecidableEq L] (inc : E → Finset L) (F : Finset L)
    (e : E) (l' : CutLeg L F) :
    l' ∈ cutInc inc F e ↔ l'.1 ∈ inc e := by
  unfold cutInc
  simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨a, ha, hEq⟩
    have ha' : a = l'.1 := congrArg (fun z : CutLeg L F => z.1) hEq
    exact ha' ▸ (Finset.mem_sdiff.mp ha).1
  · intro hmem
    exact ⟨l'.1, Finset.mem_sdiff.mpr ⟨hmem, l'.2⟩, Subtype.ext rfl⟩

lemma mem_cutInc_biUnion_iff {E L : Type} [DecidableEq L] (inc : E → Finset L) (F : Finset L)
    (A : Finset E) (l' : CutLeg L F) :
    l' ∈ A.biUnion (cutInc inc F) ↔ l'.1 ∈ A.biUnion inc := by
  simp only [Finset.mem_biUnion, mem_cutInc_iff]

/-- Map a leg subset `O : Finset L` to `Finset (CutLeg L F)` by dropping elements of `F`. -/
def cutLegs {L : Type} [DecidableEq L] (F : Finset L) (O : Finset L) : Finset (CutLeg L F) :=
  (O \ F).attach.map
    ⟨fun (x : ↥(O \ F)) => (⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩ : CutLeg L F),
     fun _ _ h => Subtype.ext (congrArg (fun z : CutLeg L F => z.1) h)⟩

lemma mem_cutLegs_iff {L : Type} [DecidableEq L] (F : Finset L) (O : Finset L) (l' : CutLeg L F) :
    l' ∈ cutLegs F O ↔ l'.1 ∈ O := by
  unfold cutLegs
  simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨a, ha, hEq⟩
    have ha' : a = l'.1 := congrArg (fun z : CutLeg L F => z.1) hEq
    exact ha' ▸ (Finset.mem_sdiff.mp ha).1
  · intro hmem
    exact ⟨l'.1, Finset.mem_sdiff.mpr ⟨hmem, l'.2⟩, Subtype.ext rfl⟩

/-- Deleting `F` preserves degree-2 structure on `CutLeg L F`. -/
lemma cutInc_isDegTwo {E L : Type} [DecidableEq L] {inc : E → Finset L} {ep₁ ep₂ : L → E}
    (hDeg : IsDegTwo inc ep₁ ep₂) (F : Finset L) :
    IsDegTwo (cutInc inc F) (fun l' => ep₁ l'.1) (fun l' => ep₂ l'.1) := by
  intro l'
  refine ⟨(hDeg l'.1).1, fun e => ?_⟩
  rw [mem_cutInc_iff]
  exact (hDeg l'.1).2 e

/-- Deleting `F` preserves exact-boundary conditions on `CutLeg L F`. -/
lemma cutInc_isExactBoundary {E L : Type} [DecidableEq L] {inc : E → Finset L} (F : Finset L)
    {A : Finset E} {O : Finset L} (hBnd : IsExactBoundary inc A O) :
    IsExactBoundary (cutInc inc F) A (cutLegs F O) := by
  intro l'
  rw [mem_cutLegs_iff, mem_cutInc_biUnion_iff]
  simpa only [mem_cutInc_iff] using hBnd l'.1

/-- In a degree-2 network with exact-boundary premises, an unsummed cut leg `l ∈ F` can NEVER have
both endpoints inside `A`; consequently deleting `F` preserves factor-connectivity of `A`! -/
lemma cutInc_isFactorConn {E L : Type} [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {ep₁ ep₂ : L → E} (hDeg : IsDegTwo inc ep₁ ep₂)
    {F : Finset L} {A : Finset E} {O : Finset L}
    (hBnd : IsExactBoundary inc A O)
    (hUnsum : ∀ l ∈ F, l ∈ A.biUnion inc → l ∈ O)
    (hConn : IsFactorConn inc A) :
    IsFactorConn (cutInc inc F) A := by
  refine ⟨hConn.1, fun a ha b hb => ?_⟩
  have hpath := hConn.2 a ha b hb
  clear hb
  induction hpath with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y _ hxy ih =>
    by_cases hxyEq : x = y
    · exact hxyEq ▸ ih
    · rcases hxy with ⟨hxA, hyA, ⟨l, hl⟩⟩
      have hlx : l ∈ inc x := (Finset.mem_inter.mp hl).1
      have hly : l ∈ inc y := (Finset.mem_inter.mp hl).2
      have hlNotF : l ∉ F := by
        intro hlF
        have hlU : l ∈ A.biUnion inc := Finset.mem_biUnion.mpr ⟨x, hxA, hlx⟩
        have hlO : l ∈ O := hUnsum l hlF hlU
        rcases ((hBnd l).mp hlO).2 with ⟨e, heNotA, hle⟩
        have hxEp := ((hDeg l).2 x).mp hlx
        have hyEp := ((hDeg l).2 y).mp hly
        have heEp := ((hDeg l).2 e).mp hle
        rcases hxEp with rfl | rfl <;> rcases hyEp with h1 | h2
        · exact hxyEq h1.symm
        · rcases heEp with rfl | rfl
          · exact heNotA hxA
          · exact heNotA (h2 ▸ hyA)
        · rcases heEp with rfl | rfl
          · exact heNotA (h1 ▸ hyA)
          · exact heNotA hxA
        · exact hxyEq h2.symm
      exact Relation.ReflTransGen.tail ih ⟨hxA, hyA,
        ⟨⟨l, hlNotF⟩, Finset.mem_inter.mpr ⟨(mem_cutInc_iff inc F x ⟨l, hlNotF⟩).mpr hlx,
          (mem_cutInc_iff inc F y ⟨l, hlNotF⟩).mpr hly⟩⟩⟩

open Classical in
/-- **HEADLINE THEOREM 1A (`degree2_feedbackCut_uniform_cutoff`):**
On **ANY** finite degree-2 tensor network `(E, L, inc, ep₁, ep₂)` with factor-connected
exact-boundary premises `Prem`, suppose `F : Finset L` is a feedback-edge cut that is
unsummed in every premise (`IsUnsummedCut inc Prem F`) and whose deletion leaves a rooted forest
(`IsRootedForest (fun l' : CutLeg L F => ep₁ l'.1) (fun l' => ep₂ l'.1)`).
If `¬ HyperTNEntails inc Prem`, then there exists a real counterexample `(d, T₁, T₂)` with:
* `d l = 1` for every cut leg `l ∈ F`, and
* `d l ≤ (2 * (Prem.card + 1)) ^ (Fintype.card E)` for every remaining leg `l ∉ F`! -/
theorem degree2_feedbackCut_uniform_cutoff {E L : Type} [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (ep₁ ep₂ : L → E)
    (hDeg : IsDegTwo inc ep₁ ep₂)
    (Prem : Finset (Finset E × Finset L))
    (hBnd : ∀ p ∈ Prem, IsExactBoundary inc p.1 p.2)
    (hConn : ∀ p ∈ Prem, IsFactorConn inc p.1)
    (F : Finset L)
    (hUnsum : IsUnsummedCut inc Prem F)
    (hForest : IsRootedForest (fun l' : CutLeg L F => ep₁ l'.1) (fun l' : CutLeg L F => ep₂ l'.1))
    (hNotEnt : ¬ HyperTNEntails inc Prem) :
    ∃ (d : L → ℕ) (T₁ T₂ : ∀ e : E, HNTensor (fun l => Fin (d l)) (inc e)),
      (∀ l ∈ F, d l = 1) ∧
      (∀ l : L, l ∉ F → d l ≤ (2 * (Prem.card + 1)) ^ (Fintype.card E)) ∧
      (∀ p ∈ Prem, evalSubTN inc T₁ p.1 p.2 = evalSubTN inc T₂ p.1 p.2) ∧
      evalFullTN inc T₁ ∅ ≠ evalFullTN inc T₂ ∅ := by
  -- Step 1: Extract an arbitrary finite-dimensional counterexample
  unfold HyperTNEntails at hNotEnt
  push Not at hNotEnt
  rcases hNotEnt with ⟨Dom₀, hFin₀, hDec₀, T₁₀, T₂₀, hPrem₀, hNeq₀⟩
  -- Step 2: Expand `evalFullTN` over the cut legs `F_used := F ∩ Finset.univ.biUnion inc`
  let allU : Finset L := Finset.univ.biUnion inc
  let Fused : Finset L := F ∩ allU
  let Rused : Finset L := allU \ F
  have hPart : allU \ ∅ = Fused ∪ Rused := by
    ext l; simp only [Finset.sdiff_empty, Finset.mem_union, Fused, Rused, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hF : l ∈ F <;> simp [hF]
  have hDisjFR : Disjoint Fused Rused := by
    rw [Finset.disjoint_left]; intro l h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  -- Full-network slice at a fixed assignment `α : LegAssign Dom₀ Fused`
  let sliceT (α : LegAssign Dom₀ Fused) (T : ∀ e : E, HNTensor Dom₀ (inc e)) :
      ∀ e : E, HNTensor (fun l' : CutLeg L F => Dom₀ l'.1) (cutInc inc F e) :=
    fun e y' => T e (fun l =>
      if hF : l.1 ∈ F then
        α ⟨l.1, Finset.mem_inter.mpr ⟨hF, Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, l.2⟩⟩⟩
      else
        y' ⟨⟨l.1, hF⟩, (mem_cutInc_iff inc F e ⟨l.1, hF⟩).mpr l.2⟩)
  -- Express `evalFullTN inc T ∅` as `∑ α : LegAssign Dom₀ Fused, evalFullTN (cutInc inc F) (sliceT α T) ∅`!
  have hFullSlice : ∀ (T : ∀ e : E, HNTensor Dom₀ (inc e)),
      evalFullTN inc T ∅ (fun l => nomatch l.2) =
        ∑ α : LegAssign Dom₀ Fused,
          evalFullTN (cutInc inc F) (sliceT α T) ∅ (fun l => nomatch l.2) := by
    intro T
    unfold evalFullTN evalSubTN
    let eAll : LegAssign Dom₀ (allU \ ∅) ≃
        LegAssign Dom₀ Fused × LegAssign (fun l' : CutLeg L F => Dom₀ l'.1)
          ((Finset.univ.biUnion (cutInc inc F)) \ ∅) :=
      { toFun := fun w =>
          (fun l => w ⟨l.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp l.2).2, Finset.notMem_empty _⟩⟩,
           fun l' => w ⟨l'.1.1, Finset.mem_sdiff.mpr
             ⟨(mem_cutInc_biUnion_iff inc F Finset.univ l'.1).mp (Finset.mem_sdiff.mp l'.2).1,
              Finset.notMem_empty _⟩⟩)
        invFun := fun p l =>
          if hF : l.1 ∈ F then
            p.1 ⟨l.1, Finset.mem_inter.mpr ⟨hF, (Finset.mem_sdiff.mp l.2).1⟩⟩
          else
            p.2 ⟨⟨l.1, hF⟩, Finset.mem_sdiff.mpr
              ⟨(mem_cutInc_biUnion_iff inc F Finset.univ ⟨l.1, hF⟩).mpr (Finset.mem_sdiff.mp l.2).1,
               Finset.notMem_empty _⟩⟩
        left_inv := fun w => by
          funext l
          by_cases hF : l.1 ∈ F <;> simp [hF]
        right_inv := fun ⟨α, β⟩ => by
          ext l
          · have hF : l.1 ∈ F := (Finset.mem_inter.mp l.2).1
            simp [hF]
          · have hF : l.1.1 ∉ F := l.1.2
            simp [hF] }
    rw [← Equiv.sum_comp eAll.symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro α _
    apply Finset.sum_congr rfl; intro β _
    apply Finset.prod_congr rfl; intro e _
    dsimp only [sliceT]
    apply congrArg (T e.1); funext l
    by_cases hF : l.1 ∈ F <;> simp [hF, eAll]
  -- Pick a separating slice `α* : LegAssign Dom₀ Fused`!
  have hExistsSlice : ∃ α : LegAssign Dom₀ Fused,
      evalFullTN (cutInc inc F) (sliceT α T₁₀) ∅ ≠ evalFullTN (cutInc inc F) (sliceT α T₂₀) ∅ := by
    by_contra hall
    push Not at hall
    apply hNeq₀
    funext x₀
    have hx : x₀ = (fun l => nomatch l.2) := by funext l; exact nomatch l.2
    rw [hx, hFullSlice T₁₀, hFullSlice T₂₀]
    exact Finset.sum_congr rfl (fun α _ => congrFun (hall α) _)
  rcases hExistsSlice with ⟨αStar, hSliceNeq⟩
  -- Step 3: Verify that EVERY sliced premise `(A, cutLegs F O)` holds on `(sliceT αStar T₁₀, sliceT αStar T₂₀)`!
  let Prem' : Finset (Finset E × Finset (CutLeg L F)) := Prem.image (fun p => (p.1, cutLegs F p.2))
  have hSliceEval : ∀ (T : ∀ e : E, HNTensor Dom₀ (inc e)) (A : Finset E) (O : Finset L)
      (hOsub : ∀ l ∈ O, l ∈ allU)
      (hUnsumAO : ∀ l ∈ F, l ∈ A.biUnion inc → l ∈ O)
      (x' : LegAssign (fun l' : CutLeg L F => Dom₀ l'.1) (cutLegs F O)),
      evalSubTN (cutInc inc F) (sliceT αStar T) A (cutLegs F O) x' =
        evalSubTN inc T A O (fun l =>
          if hF : l.1 ∈ F then αStar ⟨l.1, Finset.mem_inter.mpr ⟨hF, hOsub l.1 l.2⟩⟩
          else x' ⟨⟨l.1, hF⟩, (mem_cutLegs_iff F O ⟨l.1, hF⟩).mpr l.2⟩) := by
    intro T A O hOsub hUnsumAO x'
    unfold evalSubTN
    -- Every summed leg `l ∈ (A.biUnion inc) \ O` satisfies `l ∉ F`!
    have hSumNotF : ∀ l ∈ (A.biUnion inc) \ O, l ∉ F := fun l hl hF =>
      (Finset.mem_sdiff.mp hl).2 (hUnsumAO l hF (Finset.mem_sdiff.mp hl).1)
    let eW : LegAssign (fun l' : CutLeg L F => Dom₀ l'.1) ((A.biUnion (cutInc inc F)) \ cutLegs F O) ≃
        LegAssign Dom₀ ((A.biUnion inc) \ O) :=
      { toFun := fun w l =>
          w ⟨⟨l.1, hSumNotF l.1 l.2⟩, Finset.mem_sdiff.mpr
            ⟨(mem_cutInc_biUnion_iff inc F A ⟨l.1, hSumNotF l.1 l.2⟩).mpr (Finset.mem_sdiff.mp l.2).1,
             fun h => (Finset.mem_sdiff.mp l.2).2 ((mem_cutLegs_iff F O _).mp h)⟩⟩
        invFun := fun w l' =>
          w ⟨l'.1.1, Finset.mem_sdiff.mpr
            ⟨(mem_cutInc_biUnion_iff inc F A l'.1).mp (Finset.mem_sdiff.mp l'.2).1,
             fun h => (Finset.mem_sdiff.mp l'.2).2 ((mem_cutLegs_iff F O l'.1).mpr h)⟩⟩
        left_inv := fun w => by funext l'; rfl
        right_inv := fun w => by funext l; rfl }
    rw [← Equiv.sum_comp eW.symm]
    apply Finset.sum_congr rfl; intro w _
    apply Finset.prod_congr rfl; intro e _
    dsimp only [sliceT]
    apply congrArg (T e.1); funext l
    by_cases hF : l.1 ∈ F
    · have hlO : l.1 ∈ O := hUnsumAO l.1 hF (Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩)
      simp [hF, hlO]
    · by_cases hlO : l.1 ∈ O
      · have hlO' : (⟨l.1, hF⟩ : CutLeg L F) ∈ cutLegs F O := (mem_cutLegs_iff F O _).mpr hlO
        simp [hF, hlO, hlO']
      · have hlO' : (⟨l.1, hF⟩ : CutLeg L F) ∉ cutLegs F O := fun h => hlO ((mem_cutLegs_iff F O _).mp h)
        simp [hF, hlO, hlO', eW]
  -- Step 4: Apply `degree2_forest_uniform_cutoff` on `(E, CutLeg L F, cutInc inc F, Prem')`!
  have hNotEnt' : ¬ HyperTNEntails (cutInc inc F) Prem' := by
    intro hEnt'
    apply hSliceNeq
    apply hEnt' (fun l' : CutLeg L F => Dom₀ l'.1) (sliceT αStar T₁₀) (sliceT αStar T₂₀)
    intro p' hp'
    rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
    funext x'
    have hOsub : ∀ l ∈ p.2, l ∈ allU := fun l hl => by
      have h1 := ((hBnd p hp l).mp hl).1
      rcases Finset.mem_biUnion.mp h1 with ⟨e, _, hle⟩
      exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, hle⟩
    rw [hSliceEval T₁₀ p.1 p.2 hOsub (hUnsum p hp) x',
        hSliceEval T₂₀ p.1 p.2 hOsub (hUnsum p hp) x']
    exact congrFun (hPrem₀ p hp) _
  have hBnd' : ∀ p' ∈ Prem', IsExactBoundary (cutInc inc F) p'.1 p'.2 := by
    intro p' hp'
    rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
    exact cutInc_isExactBoundary F (hBnd p hp)
  have hConn' : ∀ p' ∈ Prem', IsFactorConn (cutInc inc F) p'.1 := by
    intro p' hp'
    rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
    exact cutInc_isFactorConn hDeg (hBnd p hp) (hUnsum p hp) (hConn p hp)
  rcases degree2_forest_uniform_cutoff (cutInc inc F)
      (fun l' : CutLeg L F => ep₁ l'.1) (fun l' : CutLeg L F => ep₂ l'.1)
      (cutInc_isDegTwo hDeg F) hForest Prem' hBnd' hConn' hNotEnt' with
    ⟨d', T₁', T₂', hd'_bd, hPrem', hNeq'⟩
  -- Step 5: Lift `(d', T₁', T₂')` back to `L` with `d l = 1` for `l ∈ F` and `d l = d' ⟨l, h⟩` for `l ∉ F`!
  let d : L → ℕ := fun l => if h : l ∈ F then 1 else d' ⟨l, h⟩
  let castOff : ∀ {l : L} (h : l ∉ F), Fin (d l) → Fin (d' ⟨l, h⟩) := fun {l} h i =>
    ⟨i.1, by have hi := i.2; dsimp only [d] at hi; simp only [h, ↓reduceDIte] at hi; exact hi⟩
  let castOffInv : ∀ {l : L} (h : l ∉ F), Fin (d' ⟨l, h⟩) → Fin (d l) := fun {l} h i =>
    ⟨i.1, by dsimp only [d]; simp only [h, ↓reduceDIte]; exact i.2⟩
  let liftT (T' : ∀ e : E, HNTensor (fun l' : CutLeg L F => Fin (d' l')) (cutInc inc F e)) :
      ∀ e : E, HNTensor (fun l => Fin (d l)) (inc e) :=
    fun e y => T' e (fun l' => castOff l'.1.2 (y ⟨l'.1.1, (mem_cutInc_iff inc F e l'.1).mp l'.2⟩))
  -- Exact evaluation transport for lifted tensors on ANY `(A, O)` whose cut legs are either open or `Fin 1`!
  have hLiftEval : ∀ (T' : ∀ e : E, HNTensor (fun l' : CutLeg L F => Fin (d' l')) (cutInc inc F e))
      (A : Finset E) (O : Finset L) (x : LegAssign (fun l => Fin (d l)) O),
      evalSubTN inc (liftT T') A O x =
        evalSubTN (cutInc inc F) T' A (cutLegs F O)
          (fun l' => castOff l'.1.2 (x ⟨l'.1.1, (mem_cutLegs_iff F O l'.1).mp l'.2⟩)) := by
    intro T' A O x
    unfold evalSubTN
    let eW : LegAssign (fun l => Fin (d l)) ((A.biUnion inc) \ O) ≃
        LegAssign (fun l' : CutLeg L F => Fin (d' l')) ((A.biUnion (cutInc inc F)) \ cutLegs F O) :=
      { toFun := fun w l' =>
          castOff l'.1.2 (w ⟨l'.1.1, Finset.mem_sdiff.mpr
            ⟨(mem_cutInc_biUnion_iff inc F A l'.1).mp (Finset.mem_sdiff.mp l'.2).1,
             fun h => (Finset.mem_sdiff.mp l'.2).2 ((mem_cutLegs_iff F O l'.1).mpr h)⟩⟩)
        invFun := fun w' l =>
          if hF : l.1 ∈ F then ⟨0, by dsimp only [d]; simp [hF]⟩
          else castOffInv hF (w' ⟨⟨l.1, hF⟩, Finset.mem_sdiff.mpr
            ⟨(mem_cutInc_biUnion_iff inc F A ⟨l.1, hF⟩).mpr (Finset.mem_sdiff.mp l.2).1,
             fun h => (Finset.mem_sdiff.mp l.2).2 ((mem_cutLegs_iff F O _).mp h)⟩⟩)
        left_inv := fun w => by
          funext l
          by_cases hF : l.1 ∈ F
          · simp only [hF, ↓reduceDIte]
            apply Fin.ext
            change 0 = (w l).1
            have hlt : (w l).1 < d l.1 := (w l).2
            dsimp only [d] at hlt
            simp only [hF, ↓reduceDIte] at hlt
            omega
          · simp only [hF, ↓reduceDIte]; apply Fin.ext; rfl
        right_inv := fun w' => by
          funext l'
          have hF : l'.1.1 ∉ F := l'.1.2
          simp only [hF, ↓reduceDIte]; apply Fin.ext; rfl }
    rw [← Equiv.sum_comp eW.symm]
    apply Finset.sum_congr rfl; intro w' _
    apply Finset.prod_congr rfl; intro e _
    dsimp only [liftT]
    apply congrArg (T' e.1); funext l'
    have hF : l'.1.1 ∉ F := l'.1.2
    by_cases hlO : l'.1.1 ∈ O
    · have hlO' : l'.1 ∈ cutLegs F O := (mem_cutLegs_iff F O l'.1).mpr hlO
      simp [hlO, hlO']
    · have hlO' : l'.1 ∉ cutLegs F O := fun h => hlO ((mem_cutLegs_iff F O l'.1).mp h)
      simp only [hlO, hlO', ↓reduceDIte, eW, Equiv.coe_fn_symm_mk, hF]
      apply Fin.ext; rfl
  refine ⟨d, liftT T₁', liftT T₂', ?_, ?_, ?_, ?_⟩
  · intro l hl; dsimp only [d]; simp [hl]
  · intro l hl
    dsimp only [d]; simp only [hl, ↓reduceDIte]
    have hCardLe : Prem'.card ≤ Prem.card := Finset.card_image_le
    have h1 := hd'_bd ⟨l, hl⟩
    have h2 : (2 * (Prem'.card + 1)) ^ Fintype.card E ≤ (2 * (Prem.card + 1)) ^ Fintype.card E :=
      Nat.pow_le_pow_left (by omega) _
    exact le_trans h1 h2
  · intro p hp
    funext x
    rw [hLiftEval T₁' p.1 p.2 x, hLiftEval T₂' p.1 p.2 x]
    exact congrFun (hPrem' (p.1, cutLegs F p.2) (Finset.mem_image_of_mem _ hp)) _
  · intro hEq
    apply hNeq'
    funext x₀'
    have hAt := congrFun hEq (fun l => nomatch l.2)
    unfold evalFullTN at hAt ⊢
    rw [hLiftEval T₁' Finset.univ ∅ _, hLiftEval T₂' Finset.univ ∅ _] at hAt
    have hCutEmpty : cutLegs F ∅ = ∅ := by ext l'; simp [mem_cutLegs_iff]
    have hCon : ∀ (T' : ∀ e : E, HNTensor (fun l' : CutLeg L F => Fin (d' l')) (cutInc inc F e)),
        evalSubTN (cutInc inc F) T' Finset.univ (cutLegs F ∅)
          (fun l' => castOff l'.1.2 ((fun l : ↥(∅ : Finset L) => nomatch l.2) ⟨l'.1.1, (mem_cutLegs_iff F ∅ l'.1).mp l'.2⟩)) =
        evalSubTN (cutInc inc F) T' Finset.univ ∅ x₀' := by
      intro T'
      unfold evalSubTN
      have hSdiff : Finset.univ.biUnion (cutInc inc F) \ cutLegs F ∅ =
          Finset.univ.biUnion (cutInc inc F) \ ∅ := by rw [hCutEmpty]
      let eEq : LegAssign (fun l' : CutLeg L F => Fin (d' l')) (Finset.univ.biUnion (cutInc inc F) \ cutLegs F ∅) ≃
          LegAssign (fun l' : CutLeg L F => Fin (d' l')) (Finset.univ.biUnion (cutInc inc F) \ ∅) :=
        { toFun := fun w l => w ⟨l.1, by rw [hSdiff]; exact l.2⟩
          invFun := fun w l => w ⟨l.1, by rw [← hSdiff]; exact l.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp eEq.symm]
      apply Finset.sum_congr rfl; intro w _
      apply Finset.prod_congr rfl; intro e _
      apply congrArg (T' e.1); funext l
      have h1 : l.1 ∉ cutLegs F ∅ := by rw [hCutEmpty]; exact Finset.notMem_empty _
      simp [h1, eEq]
    rw [hCon T₁', hCon T₂'] at hAt
    exact hAt

/-- Concrete degree-2 figure-eight (5 factors: center `0`, left lobe `1, 2`, right lobe `3, 4`;
6 edges: `0=(0,1), 1=(1,2), 2=(2,0), 3=(0,3), 4=(3,4), 5=(4,0)`). -/
def fig8Ep₁ : Fin 6 → Fin 5
  | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3 | 4 => 4 | 5 => 0

def fig8Ep₂ : Fin 6 → Fin 5
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 3 | 5 => 4

def fig8Inc (e : Fin 5) : Finset (Fin 6) :=
  Finset.univ.filter (fun l => fig8Ep₁ l = e ∨ fig8Ep₂ l = e)

/-- **COROLLARY 1B (`figure8_feedbackCut_cutoff`):**
On the degree-2 figure-eight, whenever one leg in each lobe (`{2, 5}`) is unsummed by every
factor-connected exact-boundary premise, any counterexample compresses to dimension `1` on
`{2, 5}` and dimension `≤ (2 * (Prem.card + 1)) ^ 5` on all remaining legs! -/
theorem figure8_feedbackCut_cutoff (Prem : Finset (Finset (Fin 5) × Finset (Fin 6)))
    (hBnd : ∀ p ∈ Prem, IsExactBoundary fig8Inc p.1 p.2)
    (hConn : ∀ p ∈ Prem, IsFactorConn fig8Inc p.1)
    (hUnsum : IsUnsummedCut fig8Inc Prem ({2, 5} : Finset (Fin 6)))
    (hNotEnt : ¬ HyperTNEntails fig8Inc Prem) :
    ∃ (d : Fin 6 → ℕ) (T₁ T₂ : ∀ e : Fin 5, HNTensor (fun l => Fin (d l)) (fig8Inc e)),
      d 2 = 1 ∧ d 5 = 1 ∧
      (∀ l : Fin 6, d l ≤ (2 * (Prem.card + 1)) ^ 5) ∧
      (∀ p ∈ Prem, evalSubTN fig8Inc T₁ p.1 p.2 = evalSubTN fig8Inc T₂ p.1 p.2) ∧
      evalFullTN fig8Inc T₁ ∅ ≠ evalFullTN fig8Inc T₂ ∅ := by
  have hDeg : IsDegTwo fig8Inc fig8Ep₁ fig8Ep₂ := by
    intro l
    refine ⟨by fin_cases l <;> decide, fun e => ?_⟩
    simp only [fig8Inc, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.elim (fun h1 => Or.inl h1.symm) (fun h2 => Or.inr h2.symm),
           fun h => h.elim (fun h1 => Or.inl h1.symm) (fun h2 => Or.inr h2.symm)⟩
  have hForest : IsRootedForest
      (fun l' : CutLeg (Fin 6) {2, 5} => fig8Ep₁ l'.1)
      (fun l' : CutLeg (Fin 6) {2, 5} => fig8Ep₂ l'.1) := by
    refine ⟨fun a b hab => ?_, fun e => match e with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 0, fun l' => ?_⟩
    · rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
      apply Subtype.ext
      fin_cases a <;> fin_cases b <;> first
        | exact absurd ha (by decide) | exact absurd hb (by decide)
        | rfl | exact absurd hab (by dsimp only [fig8Ep₁]; decide)
    · rcases l' with ⟨l, hl⟩
      fin_cases l <;> first | exact absurd hl (by decide) | (dsimp only [fig8Ep₁, fig8Ep₂]; decide)
  rcases degree2_feedbackCut_uniform_cutoff fig8Inc fig8Ep₁ fig8Ep₂ hDeg Prem hBnd hConn {2, 5}
      hUnsum hForest hNotEnt with ⟨d, T₁, T₂, hF1, hRbd, hP, hN⟩
  refine ⟨d, T₁, T₂, hF1 2 (by decide), hF1 5 (by decide), fun l => ?_, hP, hN⟩
  by_cases hl : l ∈ ({2, 5} : Finset (Fin 6))
  · rw [hF1 l hl]
    have hpos : 1 ≤ 2 * (Prem.card + 1) := by omega
    exact Nat.one_le_pow 5 _ hpos
  · simpa [Fintype.card_fin] using hRbd l hl

/-- Concrete degree-2 `Θ`-graph (5 factors: hubs `0, 1` and three path midpoints `2, 3, 4`;
6 edges: path 1 `0=(0,2), 1=(2,1)`, path 2 `2=(0,3), 3=(3,1)`, path 3 `4=(0,4), 5=(4,1)`). -/
def thetaEp₁ : Fin 6 → Fin 5
  | 0 => 2 | 1 => 1 | 2 => 3 | 3 => 1 | 4 => 4 | 5 => 1

def thetaEp₂ : Fin 6 → Fin 5
  | 0 => 0 | 1 => 2 | 2 => 0 | 3 => 3 | 4 => 0 | 5 => 4

def thetaInc (e : Fin 5) : Finset (Fin 6) :=
  Finset.univ.filter (fun l => thetaEp₁ l = e ∨ thetaEp₂ l = e)

/-- **COROLLARY 1C (`theta_feedbackCut_cutoff`):**
On the degree-2 `Θ`-graph, whenever one edge on each of two distinct paths (`{3, 5}`) is
unsummed by every factor-connected exact-boundary premise, any counterexample compresses to
dimension `1` on `{3, 5}` and dimension `≤ (2 * (Prem.card + 1)) ^ 5` on all remaining legs! -/
theorem theta_feedbackCut_cutoff (Prem : Finset (Finset (Fin 5) × Finset (Fin 6)))
    (hBnd : ∀ p ∈ Prem, IsExactBoundary thetaInc p.1 p.2)
    (hConn : ∀ p ∈ Prem, IsFactorConn thetaInc p.1)
    (hUnsum : IsUnsummedCut thetaInc Prem ({3, 5} : Finset (Fin 6)))
    (hNotEnt : ¬ HyperTNEntails thetaInc Prem) :
    ∃ (d : Fin 6 → ℕ) (T₁ T₂ : ∀ e : Fin 5, HNTensor (fun l => Fin (d l)) (thetaInc e)),
      d 3 = 1 ∧ d 5 = 1 ∧
      (∀ l : Fin 6, d l ≤ (2 * (Prem.card + 1)) ^ 5) ∧
      (∀ p ∈ Prem, evalSubTN thetaInc T₁ p.1 p.2 = evalSubTN thetaInc T₂ p.1 p.2) ∧
      evalFullTN thetaInc T₁ ∅ ≠ evalFullTN thetaInc T₂ ∅ := by
  have hDeg : IsDegTwo thetaInc thetaEp₁ thetaEp₂ := by
    intro l
    refine ⟨by fin_cases l <;> decide, fun e => ?_⟩
    simp only [thetaInc, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.elim (fun h1 => Or.inl h1.symm) (fun h2 => Or.inr h2.symm),
           fun h => h.elim (fun h1 => Or.inl h1.symm) (fun h2 => Or.inr h2.symm)⟩
  have hForest : IsRootedForest
      (fun l' : CutLeg (Fin 6) {3, 5} => thetaEp₁ l'.1)
      (fun l' : CutLeg (Fin 6) {3, 5} => thetaEp₂ l'.1) := by
    refine ⟨fun a b hab => ?_, fun e => match e with | 0 => 2 | 2 => 1 | 3 => 1 | 4 => 1 | 1 => 0, fun l' => ?_⟩
    · rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
      apply Subtype.ext
      fin_cases a <;> fin_cases b <;> first
        | exact absurd ha (by decide) | exact absurd hb (by decide)
        | rfl | exact absurd hab (by dsimp only [thetaEp₁]; decide)
    · rcases l' with ⟨l, hl⟩
      fin_cases l <;> first | exact absurd hl (by decide) | (dsimp only [thetaEp₁, thetaEp₂]; decide)
  rcases degree2_feedbackCut_uniform_cutoff thetaInc thetaEp₁ thetaEp₂ hDeg Prem hBnd hConn {3, 5}
      hUnsum hForest hNotEnt with ⟨d, T₁, T₂, hF1, hRbd, hP, hN⟩
  refine ⟨d, T₁, T₂, hF1 3 (by decide), hF1 5 (by decide), fun l => ?_, hP, hN⟩
  by_cases hl : l ∈ ({3, 5} : Finset (Fin 6))
  · rw [hF1 l hl]
    exact Nat.one_le_pow 5 _ (by omega)
  · simpa [Fintype.card_fin] using hRbd l hl

end FeedbackEdgeCut

/-! ==========================================================================
## Part 2 — Exact `99aacc86` Outside-34-Buffer Non-Necessity Witness
========================================================================== -/

section Outside34Buffer

/-- Weights `(3, -3, 1)` on `Fin 3` giving `3(x+y)^⊗2 - 3(x+2y)^⊗2 + (x+3y)^⊗2 = x^⊗2`. -/
def f99ExW : Fin 3 → ℝ
  | 0 => 3
  | 1 => -3
  | 2 => 1

/-- Model-1 frame in `ℝ³`: wires `0, 1, 2` use `e₀`; wires `3, 4` use `e₀ + (a + 1) e₁`. -/
def f99ExB₁ (i : Fin 5) (a : Fin 3) (y : Fin 3) : ℝ :=
  if i.val < 3 then
    if y = 0 then 1 else 0
  else
    match y with
    | 0 => 1
    | 1 => (a.val : ℝ) + 1
    | 2 => 0

/-- Model-2 frame in `ℝ³`: wires `0, 1, 2` use `e₀`; wires `3, 4` use `e₀ + (b + 1) e₂`. -/
def f99ExB₂ (i : Fin 5) (b : Fin 3) (y : Fin 3) : ℝ :=
  if i.val < 3 then
    if y = 0 then 1 else 0
  else
    match y with
    | 0 => 1
    | 1 => 0
    | 2 => (b.val : ℝ) + 1

/-- Common root check: both `(f99ExW, f99ExB₁)` and `(f99ExW, f99ExB₂)` realize `e₀^{⊗ 5}`! -/
theorem f99_ex_hK (y : Fin 5 → Fin 3) :
    (∑ a : Fin 3, f99ExW a * ∏ i : Fin 5, f99ExB₁ i a (y i)) =
      (∏ i : Fin 5, if y i = 0 then (1 : ℝ) else 0) ∧
    (∑ b : Fin 3, f99ExW b * ∏ i : Fin 5, f99ExB₂ i b (y i)) =
      (∏ i : Fin 5, if y i = 0 then (1 : ℝ) else 0) := by
  have h012 : ∀ (i : Fin 5), i.val < 3 → ∀ a, f99ExB₁ i a (y i) = (if y i = 0 then 1 else 0) ∧
      f99ExB₂ i a (y i) = (if y i = 0 then 1 else 0) := by
    intro i hi a; simp [f99ExB₁, f99ExB₂, hi]
  have h34_1 : (∑ a : Fin 3, f99ExW a * (f99ExB₁ 3 a (y 3) * f99ExB₁ 4 a (y 4))) =
      (if y 3 = 0 then (1 : ℝ) else 0) * (if y 4 = 0 then (1 : ℝ) else 0) := by
    rw [Fin.sum_univ_three]
    generalize h3 : y 3 = y3; generalize h4 : y 4 = y4
    fin_cases y3 <;> fin_cases y4 <;> simp [f99ExW, f99ExB₁] <;> ring
  have h34_2 : (∑ b : Fin 3, f99ExW b * (f99ExB₂ 3 b (y 3) * f99ExB₂ 4 b (y 4))) =
      (if y 3 = 0 then (1 : ℝ) else 0) * (if y 4 = 0 then (1 : ℝ) else 0) := by
    rw [Fin.sum_univ_three]
    generalize h3 : y 3 = y3; generalize h4 : y 4 = y4
    fin_cases y3 <;> fin_cases y4 <;> simp [f99ExW, f99ExB₂] <;> ring
  constructor
  · have hfac : ∀ a : Fin 3,
        f99ExW a * ∏ i : Fin 5, f99ExB₁ i a (y i) =
          ((if y 0 = 0 then (1 : ℝ) else 0) * (if y 1 = 0 then 1 else 0) * (if y 2 = 0 then 1 else 0)) *
            (f99ExW a * (f99ExB₁ 3 a (y 3) * f99ExB₁ 4 a (y 4))) := by
      intro a
      rw [Fin.prod_univ_five]
      simp only [(h012 0 (by omega) a).1, (h012 1 (by omega) a).1, (h012 2 (by omega) a).1]; ring
    simp_rw [hfac, ← Finset.mul_sum, h34_1, Fin.prod_univ_five]; ring
  · have hfac : ∀ b : Fin 3,
        f99ExW b * ∏ i : Fin 5, f99ExB₂ i b (y i) =
          ((if y 0 = 0 then (1 : ℝ) else 0) * (if y 1 = 0 then 1 else 0) * (if y 2 = 0 then 1 else 0)) *
            (f99ExW b * (f99ExB₂ 3 b (y 3) * f99ExB₂ 4 b (y 4))) := by
      intro b
      rw [Fin.prod_univ_five]
      simp only [(h012 0 (by omega) b).2, (h012 1 (by omega) b).2, (h012 2 (by omega) b).2]; ring
    simp_rw [hfac, ← Finset.mul_sum, h34_2, Fin.prod_univ_five]; ring

/-- Every anchor-specific 34-buffer intersection `A₃₄ ∩ (b₃ ⊗ V₄ + V₃ ⊗ b₄)` is `{0}`! -/
theorem f99_ex_zero_34buffer_21 (b : Fin 3) (c : Fin 3 → ℝ) (v4 v3 : Fin 3 → ℝ)
    (hEq : ∀ y3 y4 : Fin 3,
      (∑ a : Fin 3, c a * (f99ExB₁ 3 a y3 * f99ExB₁ 4 a y4)) =
      f99ExB₂ 3 b y3 * v4 y4 + v3 y3 * f99ExB₂ 4 b y4) :
    ∀ a : Fin 3, c a = 0 := by
  have hb : (b.val : ℝ) + 1 ≠ 0 := by positivity
  have h11 := hEq 1 1
  have h10 := hEq 1 0
  have h12 := hEq 1 2
  have h22 := hEq 2 2
  have h20 := hEq 2 0
  have h02 := hEq 0 2
  have h00 := hEq 0 0
  simp only [Fin.sum_univ_three, f99ExB₁, f99ExB₂] at h11 h10 h12 h22 h20 h02 h00
  norm_num at h11 h10 h12 h22 h20 h02 h00
  have hv31 : v3 1 = 0 := h12.resolve_right hb
  have hv32_add_v42 : v3 2 + v4 2 = 0 := by
    have : ((b.val : ℝ) + 1) * (v3 2 + v4 2) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hb
  have hv30_add_v40 : v3 0 + v4 0 = 0 := by
    have : ((b.val : ℝ) + 1) * (v3 0 + v4 0) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hb
  -- Vandermonde on `1, 2, 3`: `c 0 + c 1 + c 2 = 0`, `c 0 + 2 c 1 + 3 c 2 = 0`, `c 0 + 4 c 1 + 9 c 2 = 0`!
  have hs0 : c 0 + c 1 + c 2 = 0 := by linarith
  have hs1 : c 0 + 2 * c 1 + 3 * c 2 = 0 := by linarith
  have hs2 : c 0 + 4 * c 1 + 9 * c 2 = 0 := by linarith
  have hc0 : c 0 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  have hc2 : c 2 = 0 := by linarith
  intro a; match a with | 0 => exact hc0 | 1 => exact hc1 | 2 => exact hc2

/-- Symmetrically, every reverse anchor-specific 34-buffer intersection `B₃₄ ∩ (a₃ ⊗ V₄ + V₃ ⊗ a₄)` is `{0}`! -/
theorem f99_ex_zero_34buffer_12 (a : Fin 3) (c : Fin 3 → ℝ) (v4 v3 : Fin 3 → ℝ)
    (hEq : ∀ y3 y4 : Fin 3,
      (∑ b : Fin 3, c b * (f99ExB₂ 3 b y3 * f99ExB₂ 4 b y4)) =
      f99ExB₁ 3 a y3 * v4 y4 + v3 y3 * f99ExB₁ 4 a y4) :
    ∀ b : Fin 3, c b = 0 := by
  have ha : (a.val : ℝ) + 1 ≠ 0 := by positivity
  have h22 := hEq 2 2
  have h20 := hEq 2 0
  have h21 := hEq 2 1
  have h11 := hEq 1 1
  have h10 := hEq 1 0
  have h01 := hEq 0 1
  have h00 := hEq 0 0
  simp only [Fin.sum_univ_three, f99ExB₁, f99ExB₂] at h22 h20 h21 h11 h10 h01 h00
  norm_num at h22 h20 h21 h11 h10 h01 h00
  have hv32 : v3 2 = 0 := h21.resolve_right ha
  have hv31_add_v41 : v3 1 + v4 1 = 0 := by
    have : ((a.val : ℝ) + 1) * (v3 1 + v4 1) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left ha
  have hv30_add_v40 : v3 0 + v4 0 = 0 := by
    have : ((a.val : ℝ) + 1) * (v3 0 + v4 0) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left ha
  have hs0 : c 0 + c 1 + c 2 = 0 := by linarith
  have hs1 : c 0 + 2 * c 1 + 3 * c 2 = 0 := by linarith
  have hs2 : c 0 + 4 * c 1 + 9 * c 2 = 0 := by linarith
  have hc0 : c 0 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  have hc2 : c 2 = 0 := by linarith
  intro b; match b with | 0 => exact hc0 | 1 => exact hc1 | 2 => exact hc2

/-- **HEADLINE THEOREM 2 (`f99aacc86_outside_34buffer_still_entails`):**
Although `(f99ExW, f99ExB₁)` and `(f99ExW, f99ExB₂)` share the common root `e₀^{⊗ 5}` and have
**zero** anchor-specific 34-buffer intersection in **both** directions, NO `SplitBoxTwin` on
`99aacc86` exists with this frame pair (for arbitrary sinks `W₁, W₂`)! -/
theorem f99aacc86_outside_34buffer_still_entails
    (tw : SplitBoxTwin 5 F5_99aacc86)
    (hA₁ : tw.A₁ = Fin 3) (hA₂ : tw.A₂ = Fin 3) (hI : ∀ i : Fin 5, tw.I i = Fin 3)
    (hB₁ : ∀ i a y, tw.B₁Core i a y = f99ExB₁ i (cast hA₁ a) (cast (hI i) y))
    (hB₂ : ∀ i b y, tw.B₂Core i b y = f99ExB₂ i (cast hA₂ b) (cast (hI i) y)) :
    False := by
  -- Wires 0 and 1 are identical (`e₀`) across both models, so `CoreSpanLe₂₁ tw 0 ∧ CoreSpanLe₂₁ tw 1`!
  apply (f99aacc86_no_both_nested_01 tw).1
  refine ⟨?_, ?_⟩
  · intro b
    refine ⟨fun a => if cast hA₁ a = 0 then 1 else 0, fun y => ?_⟩
    rw [hB₂ 0 b y]
    let a0 : tw.A₁ := cast hA₁.symm 0
    rw [Finset.sum_eq_single a0]
    · have ha0 : cast hA₁ a0 = 0 := by simp [a0]
      have h03 : (0 : Fin 5).val < 3 := by decide
      simp only [ha0, ↓reduceIte, one_mul, hB₁ 0 a0 y, f99ExB₁, f99ExB₂, h03]
    · intro a _ hne
      have hne' : cast hA₁ a ≠ 0 := fun h => hne (by
        have := congrArg (cast hA₁.symm) h
        simpa [a0] using this)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ a0) h
  · intro b
    refine ⟨fun a => if cast hA₁ a = 0 then 1 else 0, fun y => ?_⟩
    rw [hB₂ 1 b y]
    let a0 : tw.A₁ := cast hA₁.symm 0
    rw [Finset.sum_eq_single a0]
    · have ha0 : cast hA₁ a0 = 0 := by simp [a0]
      have h13 : (1 : Fin 5).val < 3 := by decide
      simp only [ha0, ↓reduceIte, one_mul, hB₁ 1 a0 y, f99ExB₁, f99ExB₂, h13]
    · intro a _ hne
      have hne' : cast hA₁ a ≠ 0 := fun h => hne (by
        have := congrArg (cast hA₁.symm) h
        simpa [a0] using this)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ a0) h

end Outside34Buffer

/-! ==========================================================================
## Part 3 — Exact 2-Node Multilinear Kernel-Interpolation Counterexample
========================================================================== -/

section MultilinearInterpolation

/-- Helper: rewrite a sum over `Finset.univ.filter P` as a subtype sum over `{x // P x}`. -/
lemma sum_filter_eq_sum_subtype {α : Type} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (f : α → ℝ) :
    (∑ x ∈ Finset.univ.filter P, f x) = ∑ x : { x : α // P x }, f x.1 := by
  rw [← Finset.sum_coe_sort (Finset.univ.filter P)]
  let e : { x : α // P x } ≃ { x : α // x ∈ Finset.univ.filter P } :=
    { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
      invFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Equiv.sum_comp e (fun x => f x.1)).symm

/-- Two-node Markovian DAG `0 → 1` (`A → B`, no latents). -/
def twoNodeGraph : SemiMarkovianGraph (Fin 2) Empty where
  dir u v := u = 0 ∧ v = 1
  decDir := inferInstance
  uChild₁ u := Empty.elim u
  uChild₂ u := Empty.elim u
  uChild_ne u := Empty.elim u
  acyclic v h := by
    cases h with
    | single h => rcases h with ⟨rfl, h1⟩; exact absurd h1 (by decide)
    | tail h1 h2 =>
      rcases h2 with ⟨rfl, hne⟩
      cases h1 with
      | single h => rcases h with ⟨h0, h1⟩; exact absurd h1 (by decide)
      | tail _ h => rcases h with ⟨_, h1⟩; exact absurd h1 (by decide)

/-- Binary domain on `Fin 2`. -/
abbrev twoNodeDom : ObsDomain (Fin 2) where
  Dom _ := Bool
  fin _ := inferInstance
  dec _ := inferInstance
  nonempty _ := inferInstance

/-- Positive binary SEM on `A → B` parameterized by `p = P(A=1)` and `q₀ = P(B=1|A=0), q₁ = P(B=1|A=1)`. -/
def mkTwoNodeModel (p q₀ q₁ : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hq0_0 : 0 < q₀) (hq0_1 : q₀ < 1)
    (hq1_0 : 0 < q₁) (hq1_1 : q₁ < 1) : CausalModel twoNodeGraph twoNodeDom where
  DomU _ := PUnit
  finU _ := inferInstance
  decU _ := inferInstance
  nonemptyU _ := inferInstance
  pU _ _ := 1
  pU_nonneg _ _ := by norm_num
  pU_sum_one _ := by simp
  pV v obs _ :=
    match v with
    | 0 => if obs 0 then p else 1 - p
    | 1 => if obs 0 then (if obs 1 then q₁ else 1 - q₁) else (if obs 1 then q₀ else 1 - q₀)
  pV_nonneg v obs _ := by
    fin_cases v
    · dsimp only; split_ifs <;> linarith
    · dsimp only; split_ifs <;> linarith
  pV_sum_one v obs _ := by
    fin_cases v
    · rw [Fintype.sum_bool]; simp [Function.update]
    · rw [Fintype.sum_bool]; simp [Function.update]; split_ifs <;> ring
  pV_local v obs₁ obs₂ _ _ hself hpa _ := by
    match v with
    | 0 => dsimp only; rw [hself]
    | 1 =>
      have h0 : obs₁ 0 = obs₂ 0 := hpa 0 ⟨rfl, rfl⟩
      dsimp only; rw [hself, h0]

lemma mkTwoNodeModel_Pobs (p q₀ q₁ : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hq0_0 : 0 < q₀) (hq0_1 : q₀ < 1)
    (hq1_0 : 0 < q₁) (hq1_1 : q₁ < 1) (a b : Bool) :
    (mkTwoNodeModel p q₀ q₁ hp0 hp1 hq0_0 hq0_1 hq1_0 hq1_1).Pobs
      (fun v => if v = 0 then a else b) =
      (if a then p else 1 - p) * (if a then (if b then q₁ else 1 - q₁) else (if b then q₀ else 1 - q₀)) := by
  unfold CausalModel.Pobs CausalModel.Q
  rw [Finset.sum_eq_single (fun u : Empty => Empty.elim u)]
  · simp [mkTwoNodeModel, Fin.prod_univ_two]
  · intro x _ hne; exact absurd (funext fun u => Empty.elim u) hne
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mkTwoNodeModel_isPositive (p q₀ q₁ : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hq0_0 : 0 < q₀) (hq0_1 : q₀ < 1)
    (hq1_0 : 0 < q₁) (hq1_1 : q₁ < 1) :
    (mkTwoNodeModel p q₀ q₁ hp0 hp1 hq0_0 hq0_1 hq1_0 hq1_1).IsPositive := by
  intro obs
  have hEq : obs = (fun v => if v = 0 then obs 0 else obs 1) := by
    funext v; fin_cases v <;> simp
  rw [hEq, mkTwoNodeModel_Pobs]
  cases obs 0 <;> cases obs 1 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> nlinarith

lemma mkTwoNodeModel_PB1 (p q₀ q₁ : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hq0_0 : 0 < q₀) (hq0_1 : q₀ < 1)
    (hq1_0 : 0 < q₁) (hq1_1 : q₁ < 1) (obs : ObsAssign twoNodeDom) (h1 : obs 1 = true) :
    (mkTwoNodeModel p q₀ q₁ hp0 hp1 hq0_0 hq0_1 hq1_0 hq1_1).QXY {1} ∅ obs =
      (1 - p) * q₀ + p * q₁ := by
  unfold CausalModel.QXY
  let e : Bool ≃ { obs' : ObsAssign twoNodeDom // AgreeOn ({1} ∪ ∅) obs' obs } :=
    { toFun := fun a => ⟨fun v => if v = 0 then a else true, fun v hv => by
        have hv1 : v = 1 := by simpa using hv
        subst hv1; simp [h1]⟩
      invFun := fun o => o.1 0
      left_inv := fun a => by simp
      right_inv := fun o => by
        apply Subtype.ext; funext v; fin_cases v
        · simp
        · have hv1 : o.1 1 = obs 1 := o.2 1 (by simp)
          simp [hv1, h1] }
  rw [sum_filter_eq_sum_subtype, ← Equiv.sum_comp e, Fintype.sum_bool]
  have hQ : ∀ a : Bool, (mkTwoNodeModel p q₀ q₁ hp0 hp1 hq0_0 hq0_1 hq1_0 hq1_1).Q (Finset.univ \ ∅)
      (fun v => if v = 0 then a else true) =
      (mkTwoNodeModel p q₀ q₁ hp0 hp1 hq0_0 hq0_1 hq1_0 hq1_1).Pobs (fun v => if v = 0 then a else true) := by
    intro a; unfold CausalModel.Pobs; simp
  dsimp only [e, Equiv.coe_fn_mk]
  rw [hQ true, hQ false, mkTwoNodeModel_Pobs, mkTwoNodeModel_Pobs]
  simp only [↓reduceIte, Bool.false_eq_true]; ring

/-- **HEADLINE THEOREM 3A (`twoNode_multilinear_interp_breaks_input`):**
On binary `A → B` with inputs `{P(A), P(B)}` and target `P(B | do(A))`:
1. Models `(3/4; 1/4, 3/4)` and `(3/4; 7/16, 11/16)` are positive binary SEMs agreeing on BOTH
   `P(A)` (`3/4`) and `P(B)` (`5/8`) while disagreeing on `P(B=1 | do(A=0))` (`1/4 ≠ 7/16`).
2. Under per-district linear interpolation toward the uniform model with fraction `t ∈ (0, 1)`,
   the interpolated models are positive binary SEMs whose input marginal gap is identically
   `Δ P_t(B=1) = t * (1 - t) / 16 ≠ 0` — breaking input agreement at **every** `0 < t < 1`! -/
theorem twoNode_multilinear_interp_breaks_input (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ (M₁ M₂ : CausalModel twoNodeGraph twoNodeDom)
      (M₁t M₂t : CausalModel twoNodeGraph twoNodeDom),
      M₁.IsPositive ∧ M₂.IsPositive ∧ M₁t.IsPositive ∧ M₂t.IsPositive ∧
      -- Endpoints agree on P(B=1) = 5/8 and differ on P(B=1 | do(A=0)):
      (M₁.QXY {1} ∅ (fun _ => true) = 5 / 8 ∧ M₂.QXY {1} ∅ (fun _ => true) = 5 / 8) ∧
      (M₁.QXY {1} {0} (fun v => if v = 0 then false else true) = 1 / 4 ∧
       M₂.QXY {1} {0} (fun v => if v = 0 then false else true) = 7 / 16) ∧
      -- Interpolated models have exact nonzero marginal gap `t * (1 - t) / 16`:
      M₂t.QXY {1} ∅ (fun _ => true) - M₁t.QXY {1} ∅ (fun _ => true) = t * (1 - t) / 16 ∧
      M₂t.QXY {1} ∅ (fun _ => true) ≠ M₁t.QXY {1} ∅ (fun _ => true) := by
  let p_t : ℝ := (1 - t) * (1 / 2) + t * (3 / 4)
  let q0_1t : ℝ := (1 - t) * (1 / 2) + t * (1 / 4)
  let q1_1t : ℝ := (1 - t) * (1 / 2) + t * (3 / 4)
  let q0_2t : ℝ := (1 - t) * (1 / 2) + t * (7 / 16)
  let q1_2t : ℝ := (1 - t) * (1 / 2) + t * (11 / 16)
  let M₁ := mkTwoNodeModel (3 / 4) (1 / 4) (3 / 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let M₂ := mkTwoNodeModel (3 / 4) (7 / 16) (11 / 16) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let M₁t := mkTwoNodeModel p_t q0_1t q1_1t (by dsimp [p_t]; linarith) (by dsimp [p_t]; linarith)
    (by dsimp [q0_1t]; linarith) (by dsimp [q0_1t]; linarith)
    (by dsimp [q1_1t]; linarith) (by dsimp [q1_1t]; linarith)
  let M₂t := mkTwoNodeModel p_t q0_2t q1_2t (by dsimp [p_t]; linarith) (by dsimp [p_t]; linarith)
    (by dsimp [q0_2t]; linarith) (by dsimp [q0_2t]; linarith)
    (by dsimp [q1_2t]; linarith) (by dsimp [q1_2t]; linarith)
  have hdo : ∀ (p q₀ q₁ : ℝ) hp0 hp1 hq00 hq01 hq10 hq11,
      (mkTwoNodeModel p q₀ q₁ hp0 hp1 hq00 hq01 hq10 hq11).QXY {1} {0}
        (fun v => if v = 0 then false else true) = q₀ := by
    intro p q₀ q₁ hp0 hp1 hq00 hq01 hq10 hq11
    unfold CausalModel.QXY
    have h1 : Finset.univ.filter (fun obs' : ObsAssign twoNodeDom =>
        AgreeOn ({1} ∪ {0}) obs' (fun v => if v = 0 then false else true)) =
        {fun v => if v = 0 then false else true} := by
      ext obs'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; funext v; fin_cases v
        · exact h 0 (by simp)
        · exact h 1 (by simp)
      · rintro rfl v _; rfl
    rw [h1, Finset.sum_singleton]
    unfold CausalModel.Q
    rw [Finset.sum_eq_single (fun u : Empty => Empty.elim u)]
    · have hS : (Finset.univ \ ({0} : Finset (Fin 2))) = {1} := by decide
      rw [hS]; simp [mkTwoNodeModel]
    · intro x _ hne; exact absurd (funext fun u => Empty.elim u) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  have hM1B : M₁.QXY {1} ∅ (fun _ => true) = 5 / 8 := by
    rw [mkTwoNodeModel_PB1 _ _ _ _ _ _ _ _ _ _ rfl]; norm_num
  have hM2B : M₂.QXY {1} ∅ (fun _ => true) = 5 / 8 := by
    rw [mkTwoNodeModel_PB1 _ _ _ _ _ _ _ _ _ _ rfl]; norm_num
  have hGap : M₂t.QXY {1} ∅ (fun _ => true) - M₁t.QXY {1} ∅ (fun _ => true) = t * (1 - t) / 16 := by
    rw [mkTwoNodeModel_PB1 _ _ _ _ _ _ _ _ _ _ rfl, mkTwoNodeModel_PB1 _ _ _ _ _ _ _ _ _ _ rfl]
    dsimp only [p_t, q0_1t, q1_1t, q0_2t, q1_2t]; ring
  have hNeq : M₂t.QXY {1} ∅ (fun _ => true) ≠ M₁t.QXY {1} ∅ (fun _ => true) := by
    intro hEq
    have h0 : t * (1 - t) / 16 = 0 := by rw [← hGap, hEq, sub_self]
    have hpos : 0 < t * (1 - t) / 16 := by positivity
    linarith
  exact ⟨M₁, M₂, M₁t, M₂t,
    mkTwoNodeModel_isPositive _ _ _ _ _ _ _ _ _,
    mkTwoNodeModel_isPositive _ _ _ _ _ _ _ _ _,
    mkTwoNodeModel_isPositive _ _ _ _ _ _ _ _ _,
    mkTwoNodeModel_isPositive _ _ _ _ _ _ _ _ _,
    ⟨hM1B, hM2B⟩, ⟨hdo _ _ _ _ _ _ _ _ _, hdo _ _ _ _ _ _ _ _ _⟩, hGap, hNeq⟩

/-- **HEADLINE THEOREM 3B (`jointly_affine_interp_preserves`):**
Contrast: whenever inputs `Φ` and target `Ψ` are jointly affine in the interpolated coordinate
space, linear interpolation with ANY base model `x₀` preserves input agreement and scales the
target gap by `t`! -/
theorem jointly_affine_interp_preserves {α β γ : Type} [AddCommGroup α] [Module ℝ α]
    [AddCommGroup β] [Module ℝ β] [AddCommGroup γ] [Module ℝ γ]
    (Φ : α →ₗ[ℝ] β) (bΦ : β) (Ψ : α →ₗ[ℝ] γ) (bΨ : γ)
    (x₀ x₁ x₂ : α) (t : ℝ) (ht : t ≠ 0)
    (hAgree : Φ x₁ + bΦ = Φ x₂ + bΦ) (hDiff : Ψ x₁ + bΨ ≠ Ψ x₂ + bΨ) :
    let x₁t := (1 - t) • x₀ + t • x₁
    let x₂t := (1 - t) • x₀ + t • x₂
    (Φ x₁t + bΦ = Φ x₂t + bΦ) ∧ (Ψ x₁t + bΨ ≠ Ψ x₂t + bΨ) := by
  intro x₁t x₂t
  have hΦ : Φ x₁ = Φ x₂ := add_right_cancel hAgree
  have hΨ : Ψ x₁ ≠ Ψ x₂ := fun h => hDiff (by rw [h])
  constructor
  · dsimp only [x₁t, x₂t]
    rw [map_add, map_add, map_smul, map_smul, map_smul, hΦ]
  · intro hEq
    apply hΨ
    dsimp only [x₁t, x₂t] at hEq
    have h1 := add_right_cancel hEq
    rw [map_add, map_add, map_smul, map_smul, map_smul] at h1
    have h2 : t • Ψ x₁ = t • Ψ x₂ := add_left_cancel h1
    have h3 : t • (Ψ x₁ - Ψ x₂) = 0 := by rw [smul_sub, h2, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_left ht)

end MultilinearInterpolation

/-! ==========================================================================
## Part 4 — Pure Bidirected Triangle Ordinary-Marginal Non-Separation
========================================================================== -/

section TriangleMarginalNonSeparation

/-- Boolean parity sign `{false ↦ -1, true ↦ +1}`. -/
def bSign (b : Bool) : ℝ := if b then 1 else -1

lemma bSign_mul_self (b : Bool) : bSign b * bSign b = 1 := by
  cases b <;> simp [bSign]

/-- Uniform positive binary SEM on `triGraph` (`Pobs ≡ 1/8`). -/
noncomputable def triUnifSEM : CausalModel triGraph triDom where
  DomU _ := PUnit
  finU _ := inferInstance
  decU _ := inferInstance
  nonemptyU _ := inferInstance
  pU _ _ := 1
  pU_nonneg _ _ := by norm_num
  pU_sum_one _ := by simp
  pV _ _ _ := 1 / 2
  pV_nonneg _ _ _ := by norm_num
  pV_sum_one _ _ _ := by rw [Fintype.sum_bool]; norm_num
  pV_local _ _ _ _ _ _ _ _ := rfl

lemma triUnifSEM_Pobs (obs : ObsAssign triDom) : triUnifSEM.Pobs obs = 1 / 8 := by
  unfold CausalModel.Pobs CausalModel.Q
  change (∑ lat : (Fin 3 → PUnit), (∏ v : Fin 3, (1 / 2 : ℝ)) * (∏ u : Fin 3, (1 : ℝ))) = 1 / 8
  rw [Fintype.sum_unique]
  norm_num

lemma triUnifSEM_isPositive : triUnifSEM.IsPositive := fun obs => by
  rw [triUnifSEM_Pobs]; norm_num

/-- Per-vertex mechanism formulas for `triEpsSEM` given 3-bit membership `(d0, d1, d2) : Bool³`. -/
noncomputable def triEpsPV0 (d0 d1 d2 : Bool) (b0 l0 l2 : Bool) : ℝ :=
  match d0, d1, d2 with
  | true, false, false => (1 + (1 / 64) * bSign b0) / 2
  | true, true,  false => (1 + (1 / 8) * bSign l0 * bSign b0) / 2
  | true, false, true  => (1 + (1 / 8) * bSign l2 * bSign b0) / 2
  | true, true,  true  => (1 + (1 / 4) * bSign l0 * bSign b0) / 2
  | _,    _,     _     => 1 / 2

noncomputable def triEpsPV1 (d0 d1 d2 : Bool) (b1 l0 l1 : Bool) : ℝ :=
  match d0, d1, d2 with
  | false, true, false => (1 + (1 / 64) * bSign b1) / 2
  | true,  true, false => (1 + (1 / 8) * bSign l0 * bSign b1) / 2
  | false, true, true  => (1 + (1 / 8) * bSign l1 * bSign b1) / 2
  | true,  true, true  => (1 + (1 / 4) * bSign l0 * bSign l1 * bSign b1) / 2
  | _,     _,    _     => 1 / 2

noncomputable def triEpsPV2 (d0 d1 d2 : Bool) (b2 l1 l2 : Bool) : ℝ :=
  match d0, d1, d2 with
  | false, false, true => (1 + (1 / 64) * bSign b2) / 2
  | false, true,  true => (1 + (1 / 8) * bSign l1 * bSign b2) / 2
  | true,  false, true => (1 + (1 / 8) * bSign l2 * bSign b2) / 2
  | true,  true,  true => (1 + (1 / 4) * bSign l1 * bSign b2) / 2
  | _,     _,     _    => 1 / 2

/-- Explicit positive binary SEM on `triGraph` realizing the exact rational spanning-tree
perturbation `Pobs(z) = (1/8) * (1 + (1/64) * ∏_{i ∈ Y} bSign (z i))` for ANY nonempty
`Y : Finset (Fin 3)` (dispatched directly on the 3-bit membership tuple `(0 ∈ Y, 1 ∈ Y, 2 ∈ Y)`!). -/
noncomputable def triEpsSEM (Y : Finset (Fin 3)) : CausalModel triGraph triDom where
  DomU _ := Bool
  finU _ := inferInstance
  decU _ := inferInstance
  nonemptyU _ := inferInstance
  pU _ _ := 1 / 2
  pU_nonneg _ _ := by norm_num
  pU_sum_one _ := by rw [Fintype.sum_bool]; norm_num
  pV v obs lat :=
    let d0 := decide ((0 : Fin 3) ∈ Y)
    let d1 := decide ((1 : Fin 3) ∈ Y)
    let d2 := decide ((2 : Fin 3) ∈ Y)
    match v with
    | 0 => triEpsPV0 d0 d1 d2 (obs 0) (lat 0) (lat 2)
    | 1 => triEpsPV1 d0 d1 d2 (obs 1) (lat 0) (lat 1)
    | 2 => triEpsPV2 d0 d1 d2 (obs 2) (lat 1) (lat 2)
  pV_nonneg v obs lat := by
    generalize h0 : decide ((0 : Fin 3) ∈ Y) = d0
    generalize h1 : decide ((1 : Fin 3) ∈ Y) = d1
    generalize h2 : decide ((2 : Fin 3) ∈ Y) = d2
    have hB : ∀ b : Bool, -1 ≤ bSign b ∧ bSign b ≤ 1 := fun b => by cases b <;> norm_num [bSign]
    have hP2 : ∀ a b : Bool, -1 ≤ bSign a * bSign b ∧ bSign a * bSign b ≤ 1 := fun a b => by
      cases a <;> cases b <;> norm_num [bSign]
    have hP3 : ∀ a b c : Bool, -1 ≤ bSign a * bSign b * bSign c ∧ bSign a * bSign b * bSign c ≤ 1 :=
      fun a b c => by cases a <;> cases b <;> cases c <;> norm_num [bSign]
    match v with
    | 0 => cases d0 <;> cases d1 <;> cases d2 <;> dsimp only [triEpsPV0] <;>
        linarith [(hB (obs 0)).1, (hP2 (lat 0) (obs 0)).1, (hP2 (lat 2) (obs 0)).1]
    | 1 => cases d0 <;> cases d1 <;> cases d2 <;> dsimp only [triEpsPV1] <;>
        linarith [(hB (obs 1)).1, (hP2 (lat 0) (obs 1)).1, (hP2 (lat 1) (obs 1)).1,
          (hP3 (lat 0) (lat 1) (obs 1)).1]
    | 2 => cases d0 <;> cases d1 <;> cases d2 <;> dsimp only [triEpsPV2] <;>
        linarith [(hB (obs 2)).1, (hP2 (lat 1) (obs 2)).1, (hP2 (lat 2) (obs 2)).1]
  pV_sum_one v obs lat := by
    rw [Fintype.sum_bool]
    generalize h0 : decide ((0 : Fin 3) ∈ Y) = d0
    generalize h1 : decide ((1 : Fin 3) ∈ Y) = d1
    generalize h2 : decide ((2 : Fin 3) ∈ Y) = d2
    match v with
    | 0 => cases d0 <;> cases d1 <;> cases d2 <;> simp [triEpsPV0, Function.update, bSign] <;> ring
    | 1 => cases d0 <;> cases d1 <;> cases d2 <;> simp [triEpsPV1, Function.update, bSign] <;> ring
    | 2 => cases d0 <;> cases d1 <;> cases d2 <;> simp [triEpsPV2, Function.update, bSign] <;> ring
  pV_local v obs₁ obs₂ lat₁ lat₂ hself _ hlat := by
    generalize h0 : decide ((0 : Fin 3) ∈ Y) = d0
    generalize h1 : decide ((1 : Fin 3) ∈ Y) = d1
    generalize h2 : decide ((2 : Fin 3) ∈ Y) = d2
    match v with
    | 0 =>
      have hl0 : lat₁ 0 = lat₂ 0 := hlat 0 (Or.inl rfl)
      have hl2 : lat₁ 2 = lat₂ 2 := hlat 2 (Or.inr rfl)
      cases d0 <;> cases d1 <;> cases d2 <;> simp [triEpsPV0, hself, hl0, hl2]
    | 1 =>
      have hl0 : lat₁ 0 = lat₂ 0 := hlat 0 (Or.inr rfl)
      have hl1 : lat₁ 1 = lat₂ 1 := hlat 1 (Or.inl rfl)
      cases d0 <;> cases d1 <;> cases d2 <;> simp [triEpsPV1, hself, hl0, hl1]
    | 2 =>
      have hl1 : lat₁ 1 = lat₂ 1 := hlat 1 (Or.inr rfl)
      have hl2 : lat₁ 2 = lat₂ 2 := hlat 2 (Or.inl rfl)
      cases d0 <;> cases d1 <;> cases d2 <;> simp [triEpsPV2, hself, hl1, hl2]

/-- Helper: closed-form sum of `triEpsSEM`'s 8 latent terms given concrete `(d0, d1, d2) : Bool³`. -/
private lemma triEps_latSum (d0 d1 d2 : Bool) (b0 b1 b2 : Bool)
    (hNe : d0 = true ∨ d1 = true ∨ d2 = true) :
    (∑ l0 : Bool, ∑ l1 : Bool, ∑ l2 : Bool,
      (triEpsPV0 d0 d1 d2 b0 l0 l2 *
       triEpsPV1 d0 d1 d2 b1 l0 l1 *
       triEpsPV2 d0 d1 d2 b2 l1 l2) * ((1 / 2 : ℝ) * (1 / 2) * (1 / 2))) =
    (1 / 8) * (1 + (1 / 64) *
      ((if d0 then bSign b0 else 1) * (if d1 then bSign b1 else 1) * (if d2 then bSign b2 else 1))) := by
  cases d0 <;> cases d1 <;> cases d2
  · simp at hNe
  all_goals
    simp only [Fintype.sum_bool, triEpsPV0, triEpsPV1, triEpsPV2, ↓reduceIte, Bool.false_eq_true, bSign]
    cases b0 <;> cases b1 <;> cases b2 <;> norm_num

/-- Exact joint distribution of `triEpsSEM Y`: for every nonempty `Y : Finset (Fin 3)` and every
assignment `obs : Fin 3 → Bool`,
`Pobs(obs) = (1/8) * (1 + (1/64) * ∏_{i ∈ Y} bSign (obs i))`! -/
theorem triEpsSEM_Pobs (Y : Finset (Fin 3)) (hY : Y.Nonempty) (obs : ObsAssign triDom) :
    (triEpsSEM Y).Pobs obs = (1 / 8) * (1 + (1 / 64) * ∏ i ∈ Y, bSign (obs i)) := by
  let eLat : (Bool × Bool × Bool) ≃ (∀ u : Fin 3, (triEpsSEM Y).DomU u) :=
    { toFun := fun p u => match u with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
      invFun := fun l => (l 0, l 1, l 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun l => by funext u; fin_cases u <;> rfl }
  unfold CausalModel.Pobs CausalModel.Q
  rw [← Equiv.sum_comp eLat, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fin.prod_univ_three]
  have hNe : decide ((0 : Fin 3) ∈ Y) = true ∨ decide ((1 : Fin 3) ∈ Y) = true ∨ decide ((2 : Fin 3) ∈ Y) = true := by
    rcases hY with ⟨v, hv⟩
    match v with
    | 0 => exact Or.inl (decide_eq_true hv)
    | 1 => exact Or.inr (Or.inl (decide_eq_true hv))
    | 2 => exact Or.inr (Or.inr (decide_eq_true hv))
  have hProd : (∏ i ∈ Y, bSign (obs i)) =
      (if decide ((0 : Fin 3) ∈ Y) then bSign (obs 0) else 1) *
      (if decide ((1 : Fin 3) ∈ Y) then bSign (obs 1) else 1) *
      (if decide ((2 : Fin 3) ∈ Y) then bSign (obs 2) else 1) := by
    calc (∏ i ∈ Y, bSign (obs i))
        = ∏ i : Fin 3, (if i ∈ Y then bSign (obs i) else 1) := by
          rw [Finset.prod_ite_mem, Finset.univ_inter]
      _ = _ := by rw [Fin.prod_univ_three]; simp only [decide_eq_true_eq]
  rw [hProd]
  exact triEps_latSum (decide ((0 : Fin 3) ∈ Y)) (decide ((1 : Fin 3) ∈ Y)) (decide ((2 : Fin 3) ∈ Y))
    (obs 0) (obs 1) (obs 2) hNe

lemma triEpsSEM_isPositive (Y : Finset (Fin 3)) (hY : Y.Nonempty) : (triEpsSEM Y).IsPositive := by
  intro obs
  rw [triEpsSEM_Pobs Y hY obs]
  have hP : -1 ≤ ∏ i ∈ Y, bSign (obs i) := by
    have hAbs : ∀ S : Finset (Fin 3), -1 ≤ (∏ i ∈ S, bSign (obs i)) ∧ (∏ i ∈ S, bSign (obs i)) ≤ 1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => norm_num
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have hba : bSign (obs a) = 1 ∨ bSign (obs a) = -1 := by
          cases obs a <;> simp [bSign]
        rcases hba with h | h <;> rw [h] <;> constructor <;> linarith
    exact (hAbs Y).1
  linarith

/-- Because `triGraph` has no directed edges, intervening on `Z` does not change `QXY X Z`:
it is simply the ordinary marginal of `Pobs` over `X`! -/
lemma triGraph_QXY_eq_marginal (M : CausalModel triGraph triDom) (X Z : Finset (Fin 3))
    (hDisj : Disjoint X Z) (obs : ObsAssign triDom) :
    M.QXY X Z obs =
      ∑ obs' ∈ Finset.univ.filter (fun obs' : ObsAssign triDom => AgreeOn X obs' obs), M.Pobs obs' := by
  -- Step 1: On `triGraph` (no directed edges), `Q (univ \ Z) obs'` depends only on `obs'` inside `univ \ Z`,
  -- and summing `M.Pobs` over `Z` equals `M.Q (univ \ Z)`!
  -- Actually `QXY X Z obs = ∑_{obs' : AgreeOn (X ∪ Z) obs' obs} M.Q (univ \ Z) obs'`,
  -- and `∑_{obs'' : AgreeOn (univ \ Z) obs'' obs'} M.Pobs obs'' = M.Q (univ \ Z) obs'`!
  have hQ_marg : ∀ obs' : ObsAssign triDom,
      M.Q (Finset.univ \ Z) obs' =
        ∑ obs'' ∈ Finset.univ.filter (fun obs'' : ObsAssign triDom => AgreeOn (Finset.univ \ Z) obs'' obs'),
          M.Pobs obs'' := by
    intro obs'
    unfold CausalModel.Pobs CausalModel.Q
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro lat _
    rw [← Finset.sum_mul]
    congr 1
    -- For fixed `lat`, `pV v obs'' lat` depends ONLY on `obs'' v` (since `triGraph` has no directed edges)!
    have hIndep : ∀ (v : Fin 3) (o₁ o₂ : ObsAssign triDom), o₁ v = o₂ v → M.pV v o₁ lat = M.pV v o₂ lat :=
      fun v o₁ o₂ h => M.pV_local v o₁ o₂ lat lat h (fun _ hdir => False.elim hdir) (fun _ _ => rfl)
    -- Factor `∏ v : Fin 3, M.pV v obs'' lat = (∏ v ∈ univ \ Z, M.pV v obs' lat) * (∏ v ∈ Z, M.pV v obs'' lat)`
    have hProd : ∀ obs'' ∈ Finset.univ.filter (fun obs'' : ObsAssign triDom => AgreeOn (Finset.univ \ Z) obs'' obs'),
        (∏ v : Fin 3, M.pV v obs'' lat) =
          (∏ v ∈ Finset.univ \ Z, M.pV v obs' lat) * (∏ v ∈ Z, M.pV v obs'' lat) := by
      intro obs'' hmem
      have hAg : AgreeOn (Finset.univ \ Z) obs'' obs' := (Finset.mem_filter.mp hmem).2
      rw [← Finset.prod_sdiff (Finset.subset_univ Z)]
      congr 1
      apply Finset.prod_congr rfl; intro v hv
      exact hIndep v obs'' obs' (hAg v hv)
    rw [Finset.sum_congr rfl hProd, ← Finset.mul_sum]
    -- Show `∑_{obs'' : AgreeOn (univ \ Z) obs'' obs'} ∏ v ∈ Z, M.pV v obs'' lat = 1`!
    let eZ : (∀ v : Z, Bool) ≃ { obs'' : ObsAssign triDom // AgreeOn (Finset.univ \ Z) obs'' obs' } :=
      { toFun := fun f => ⟨fun v => if hv : v ∈ Z then f ⟨v, hv⟩ else obs' v,
          fun v hv => by have hnv : v ∉ Z := (Finset.mem_sdiff.mp hv).2; simp [hnv]⟩
        invFun := fun o v => o.1 v.1
        left_inv := fun f => by funext v; simp [v.2]
        right_inv := fun o => by
          apply Subtype.ext; funext v
          by_cases hv : v ∈ Z
          · simp [hv]
          · simp [hv, o.2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)] }
    have hSum1 : (∑ obs'' ∈ Finset.univ.filter (fun obs'' : ObsAssign triDom => AgreeOn (Finset.univ \ Z) obs'' obs'),
        ∏ v ∈ Z, M.pV v obs'' lat) = 1 := by
      rw [sum_filter_eq_sum_subtype, ← Equiv.sum_comp eZ]
      have hRew : (∑ f : (∀ v : Z, Bool), ∏ v ∈ Z, M.pV v (eZ f).1 lat) =
          ∑ f : (∀ v : Z, Bool), ∏ v : Z, M.pV v.1 (Function.update obs' v.1 (f v)) lat := by
        apply Finset.sum_congr rfl; intro f _
        rw [← Finset.prod_coe_sort Z]
        apply Finset.prod_congr rfl; intro v _
        exact hIndep v.1 (eZ f).1 (Function.update obs' v.1 (f v)) (by simp [eZ, v.2])
      rw [hRew, ← Fintype.prod_sum (fun (v : Z) (b : Bool) => M.pV v.1 (Function.update obs' v.1 b) lat)]
      apply Finset.prod_eq_one; intro v _
      exact M.pV_sum_one v.1 obs' lat
    rw [hSum1, mul_one]
  unfold CausalModel.QXY
  simp_rw [hQ_marg]
  -- Now collapse the double sum: `obs'` varies on `univ \ (X ∪ Z)`, `obs''` varies on `Z`!
  let eBi : ({ obs' : ObsAssign triDom // AgreeOn (X ∪ Z) obs' obs } ×
      { obs'' : ObsAssign triDom // AgreeOn (Finset.univ \ Z) obs'' obs }) ≃
      { o : ObsAssign triDom // AgreeOn X o obs } :=
    { toFun := fun p => ⟨fun v => if v ∈ Z then p.2.1 v else p.1.1 v, fun v hv => by
        have hnv : v ∉ Z := Finset.disjoint_left.mp hDisj hv
        simp [hnv, p.1.2 v (Finset.mem_union_left Z hv)]⟩
      invFun := fun o =>
        (⟨fun v => if v ∈ Z then obs v else o.1 v, fun v hv => by
            rcases Finset.mem_union.mp hv with hvX | hvZ
            · have hnv : v ∉ Z := Finset.disjoint_left.mp hDisj hvX
              simp [hnv, o.2 v hvX]
            · simp [hvZ]⟩,
         ⟨fun v => if v ∈ Z then o.1 v else obs v, fun v hv => by
            have hnv : v ∉ Z := (Finset.mem_sdiff.mp hv).2; simp [hnv]⟩)
      left_inv := fun ⟨⟨o1, h1⟩, ⟨o2, h2⟩⟩ => by
        ext v
        · by_cases hv : v ∈ Z
          · simp [hv, h1 v (Finset.mem_union_right X hv)]
          · simp [hv]
        · by_cases hv : v ∈ Z
          · simp [hv]
          · simp [hv, h2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)]
      right_inv := fun ⟨o, ho⟩ => by
        apply Subtype.ext; funext v; by_cases hv : v ∈ Z <;> simp [hv] }
  rw [sum_filter_eq_sum_subtype, sum_filter_eq_sum_subtype, ← Equiv.sum_comp eBi, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro o1 _
  rw [sum_filter_eq_sum_subtype]
  let eIn : { o2 : ObsAssign triDom // AgreeOn (Finset.univ \ Z) o2 obs } ≃
      { o2 : ObsAssign triDom // AgreeOn (Finset.univ \ Z) o2 o1.1 } :=
    { toFun := fun o2 => ⟨fun v => if v ∈ Z then o2.1 v else o1.1 v,
        fun v hv => by
          have hnv : v ∉ Z := (Finset.mem_sdiff.mp hv).2; simp [hnv]⟩
      invFun := fun o2 => ⟨fun v => if v ∈ Z then o2.1 v else obs v, fun v hv => by
        have hnv : v ∉ Z := (Finset.mem_sdiff.mp hv).2; simp [hnv]⟩
      left_inv := fun o2 => by
        apply Subtype.ext; funext v
        by_cases hv : v ∈ Z
        · simp [hv]
        · simp [hv, o2.2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)]
      right_inv := fun o2 => by
        apply Subtype.ext; funext v
        by_cases hv : v ∈ Z
        · simp [hv]
        · simp [hv, o2.2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)] }
  rw [← Equiv.sum_comp eIn]
  apply Finset.sum_congr rfl; intro o2 _; rfl

/-- On any subset `X` with `¬ Y ⊆ X`, `triEpsSEM Y` and `triUnifSEM` have the EXACT SAME marginal
on `X`, while they DIFFER on `Y`! -/
theorem triEpsSEM_marginals (Y : Finset (Fin 3)) (hY : Y.Nonempty) :
    (∀ X : Finset (Fin 3), ¬ Y ⊆ X → ∀ (Z : Finset (Fin 3)), Disjoint X Z →
      ∀ obs : ObsAssign triDom, (triEpsSEM Y).QXY X Z obs = triUnifSEM.QXY X Z obs) ∧
    (triEpsSEM Y).QXY Y ∅ (fun _ => true) ≠ triUnifSEM.QXY Y ∅ (fun _ => true) := by
  constructor
  · intro X hnotSub Z hDisj obs
    rw [triGraph_QXY_eq_marginal _ X Z hDisj obs, triGraph_QXY_eq_marginal _ X Z hDisj obs]
    simp_rw [triEpsSEM_Pobs Y hY, triUnifSEM_Pobs]
    -- Need to prove: `∑_{obs' : AgreeOn X obs' obs} ∏_{i ∈ Y} bSign (obs' i) = 0`!
    rcases Finset.not_subset.mp hnotSub with ⟨v₀, hv₀Y, hv₀nX⟩
    have hFlipZero : (∑ obs' ∈ Finset.univ.filter (fun obs' : ObsAssign triDom => AgreeOn X obs' obs),
        ∏ i ∈ Y, bSign (obs' i)) = 0 := by
      let flip (o : ObsAssign triDom) : ObsAssign triDom := Function.update o v₀ (!(o v₀))
      have hInv : ∀ o, flip (flip o) = o := fun o => by
        funext v; by_cases hv : v = v₀
        · subst hv; simp [flip]
        · simp [flip, hv]
      have hMem : ∀ o, o ∈ Finset.univ.filter (fun o => AgreeOn X o obs) →
          flip o ∈ Finset.univ.filter (fun o => AgreeOn X o obs) := by
        intro o ho
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
        have hne : v ≠ v₀ := fun h => hv₀nX (h ▸ hv)
        simp [flip, hne, (Finset.mem_filter.mp ho).2 v hv]
      have hNeg : ∀ o, (∏ i ∈ Y, bSign (flip o i)) = -(∏ i ∈ Y, bSign (o i)) := by
        intro o
        rw [← Finset.mul_prod_erase Y _ hv₀Y, ← Finset.mul_prod_erase Y _ hv₀Y]
        have hRest : (∏ i ∈ Y.erase v₀, bSign (flip o i)) = ∏ i ∈ Y.erase v₀, bSign (o i) :=
          Finset.prod_congr rfl (fun i hi => by
            have hne : i ≠ v₀ := (Finset.mem_erase.mp hi).1
            simp [flip, hne])
        have hV0 : bSign (flip o v₀) = -bSign (o v₀) := by
          simp only [flip, Function.update_self]; cases o v₀ <;> norm_num [bSign]
        rw [hRest, hV0]; ring
      let S := Finset.univ.filter (fun o : ObsAssign triDom => AgreeOn X o obs)
      have hSumFlip : (∑ o ∈ S, ∏ i ∈ Y, bSign (flip o i)) = ∑ o ∈ S, ∏ i ∈ Y, bSign (o i) :=
        Finset.sum_bij (fun o _ => flip o) hMem (fun a _ b _ h => by rw [← hInv a, ← hInv b, h])
          (fun b hb => ⟨flip b, hMem b hb, hInv b⟩) (fun _ _ => rfl)
      have hSumNeg : (∑ o ∈ S, ∏ i ∈ Y, bSign (flip o i)) = -(∑ o ∈ S, ∏ i ∈ Y, bSign (o i)) := by
        simp_rw [hNeg, Finset.sum_neg_distrib]
      linarith
    have hRew : (∑ obs' ∈ Finset.univ.filter (fun obs' : ObsAssign triDom => AgreeOn X obs' obs),
        ((1 / 8 : ℝ) * (1 + (1 / 64) * ∏ i ∈ Y, bSign (obs' i)))) =
      (∑ obs' ∈ Finset.univ.filter (fun obs' : ObsAssign triDom => AgreeOn X obs' obs), (1 / 8 : ℝ)) +
        (1 / 512) * ∑ obs' ∈ Finset.univ.filter (fun obs' : ObsAssign triDom => AgreeOn X obs' obs),
          ∏ i ∈ Y, bSign (obs' i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro obs' _; ring
    rw [hRew, hFlipZero, mul_zero, add_zero]
  · rw [triGraph_QXY_eq_marginal _ Y ∅ (Finset.disjoint_empty_right Y),
        triGraph_QXY_eq_marginal _ Y ∅ (Finset.disjoint_empty_right Y)]
    simp_rw [triEpsSEM_Pobs Y hY, triUnifSEM_Pobs]
    intro hEq
    -- Every `obs'` agreeing with `fun _ => true` on `Y` has `∏_{i ∈ Y} bSign (obs' i) = 1`!
    let S := Finset.univ.filter (fun o : ObsAssign triDom => AgreeOn Y o (fun _ => true))
    have h1 : (∑ o ∈ S, ((1 / 8 : ℝ) * (1 + (1 / 64) * ∏ i ∈ Y, bSign (o i)))) =
        (S.card : ℝ) * ((1 / 8) * (1 + 1 / 64)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl; intro o ho
      have hP1 : (∏ i ∈ Y, bSign (o i)) = 1 := by
        apply Finset.prod_eq_one; intro i hi
        rw [(Finset.mem_filter.mp ho).2 i hi]; norm_num [bSign]
      rw [hP1, mul_one]
    have h2 : (∑ _o ∈ S, (1 / 8 : ℝ)) = (S.card : ℝ) * (1 / 8) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2] at hEq
    have hCardPos : (0 : ℝ) < (S.card : ℝ) := by
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨fun _ => true,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩⟩)
    nlinarith

/-- Cross-scope district-model identifiability on `(triGraph, triDom)` for ordinary-marginal
inputs `𝒟` and target `Y` (where every query is the marginal of `q Finset.univ`). -/
def CrossScopeMarginalID (𝒟 : Finset (Finset (Fin 3) × Finset (Fin 3))) (Y : Finset (Fin 3)) : Prop :=
  ∀ M₁ M₂ : CrossScopeDistrictModel triGraph triDom,
    (∀ p ∈ 𝒟, ∀ obs, sumOverSet (Finset.univ \ p.1) (M₁.q Finset.univ) obs =
      sumOverSet (Finset.univ \ p.1) (M₂.q Finset.univ) obs) →
    ∀ obs, sumOverSet (Finset.univ \ Y) (M₁.q Finset.univ) obs =
      sumOverSet (Finset.univ \ Y) (M₂.q Finset.univ) obs

/-- Marginalizing `f` over `univ \ X` determines its marginal over `univ \ Y` whenever `Y ⊆ X`! -/
lemma sumOverSet_sub_of_subset {V : Type} [Fintype V] [DecidableEq V] {D : ObsDomain V}
    {X Y : Finset V} (hYX : Y ⊆ X) (f₁ f₂ : ObsAssign D → ℝ)
    (hEq : ∀ obs, sumOverSet (Finset.univ \ X) f₁ obs = sumOverSet (Finset.univ \ X) f₂ obs) :
    ∀ obs, sumOverSet (Finset.univ \ Y) f₁ obs = sumOverSet (Finset.univ \ Y) f₂ obs := by
  intro obs
  -- Partition `AgreeOn Y o obs` by the restriction of `o` to `X \ Y`!
  have hDecomp : ∀ (f : ObsAssign D → ℝ),
      sumOverSet (Finset.univ \ Y) f obs =
        ∑ g : (∀ v : (X \ Y : Finset V), D.Dom v),
          sumOverSet (Finset.univ \ X) f
            (fun v => if hv : v ∈ X \ Y then g ⟨v, hv⟩ else obs v) := by
    intro f
    unfold sumOverSet
    have hUU : ∀ (S : Finset V), Finset.univ \ (Finset.univ \ S) = S := fun S => by
      ext v; simp
    simp_rw [hUU]
    let e : (Σ g : (∀ v : (X \ Y : Finset V), D.Dom v),
        { o : ObsAssign D // AgreeOn X o (fun v => if hv : v ∈ X \ Y then g ⟨v, hv⟩ else obs v) }) ≃
        { o : ObsAssign D // AgreeOn Y o obs } :=
      { toFun := fun p => ⟨p.2.1, fun v hv => by
          have hvX : v ∈ X := hYX hv
          have hvNot : v ∉ X \ Y := fun h => (Finset.mem_sdiff.mp h).2 hv
          simpa [hvNot] using p.2.2 v hvX⟩
        invFun := fun o => ⟨fun v => o.1 v.1, ⟨o.1, fun v hv => by
          by_cases hvY : v ∈ Y
          · have hvNot : v ∉ X \ Y := fun h => (Finset.mem_sdiff.mp h).2 hvY
            simp [hvNot, o.2 v hvY]
          · have hvXY : v ∈ X \ Y := Finset.mem_sdiff.mpr ⟨hv, hvY⟩
            simp [hvXY]⟩⟩
        left_inv := fun ⟨g, ⟨o, ho⟩⟩ => by
          ext v
          · have hvX : v.1 ∈ X := (Finset.mem_sdiff.mp v.2).1
            simpa [v.2] using ho v.1 hvX
          · rfl
        right_inv := fun ⟨o, _⟩ => rfl }
    rw [sum_filter_eq_sum_subtype, ← Equiv.sum_comp e, Fintype.sum_sigma]
    apply Finset.sum_congr rfl; intro g _
    rw [sum_filter_eq_sum_subtype]; rfl
  rw [hDecomp f₁, hDecomp f₂]
  exact Finset.sum_congr rfl (fun g _ => hEq _)

/-- **HEADLINE THEOREM 4A (`triangle_marginal_PGIdentifiable_iff_contains`):**
On the binary bidirected triangle `0 ↔ 1 ↔ 2 ↔ 0` with ANY family of valid inputs `𝒟`
(disjoint `p.1, p.2`) and ANY nonempty target `Y`, fixed-binary `PGIdentifiableOn` holds
**IF AND ONLY IF** some input observes a superset of `Y` (`∃ p ∈ 𝒟, Y ⊆ p.1`)! -/
theorem triangle_marginal_PGIdentifiable_iff_contains
    (𝒟 : Finset (Finset (Fin 3) × Finset (Fin 3)))
    (hValid : ∀ p ∈ 𝒟, Disjoint p.1 p.2)
    (Y : Finset (Fin 3)) (hY : Y.Nonempty) :
    PGIdentifiableOn triGraph triDom 𝒟 Y ∅ ↔ ∃ p ∈ 𝒟, Y ⊆ p.1 := by
  constructor
  · intro hID
    by_contra hNone
    push Not at hNone
    have hM := triEpsSEM_marginals Y hY
    have hEqTarget := hID (triEpsSEM Y) triUnifSEM (triEpsSEM_isPositive Y hY) triUnifSEM_isPositive
      (fun p hp obs => hM.1 p.1 (hNone p hp) p.2 (hValid p hp) obs)
      (fun _ => true)
    exact hM.2 hEqTarget
  · rintro ⟨⟨X, Z⟩, hXZ, hYX⟩ M₁ M₂ _ _ hAgree obs
    rw [triGraph_QXY_eq_marginal M₁ Y ∅ (Finset.disjoint_empty_right Y) obs,
        triGraph_QXY_eq_marginal M₂ Y ∅ (Finset.disjoint_empty_right Y) obs]
    have hXEq : ∀ o, sumOverSet (Finset.univ \ X) M₁.Pobs o = sumOverSet (Finset.univ \ X) M₂.Pobs o := by
      intro o
      unfold sumOverSet
      have hUU : Finset.univ \ (Finset.univ \ X) = X := by ext v; simp
      rw [hUU, ← triGraph_QXY_eq_marginal M₁ X Z (hValid (X, Z) hXZ) o,
          ← triGraph_QXY_eq_marginal M₂ X Z (hValid (X, Z) hXZ) o]
      exact hAgree (X, Z) hXZ o
    have hYEq := sumOverSet_sub_of_subset hYX M₁.Pobs M₂.Pobs hXEq obs
    unfold sumOverSet at hYEq
    have hUUY : Finset.univ \ (Finset.univ \ Y) = Y := by ext v; simp
    rwa [hUUY] at hYEq

/-- **HEADLINE THEOREM 4B (`triangle_marginal_no_crossScope_separation`):**
Despite Module #120's SEM non-density (`triangle_crossScope_not_in_sem_closure`), on the binary
bidirected triangle `0 ↔ 1 ↔ 2 ↔ 0`, ordinary-marginal identifiability over positive SEMs
(`PGIdentifiableOn`) and over `CrossScopeDistrictModel`s (`CrossScopeMarginalID`) **COINCIDE
IDENTICALLY** for every input family `𝒟` and every nonempty target `Y`! -/
theorem triangle_marginal_no_crossScope_separation
    (𝒟 : Finset (Finset (Fin 3) × Finset (Fin 3)))
    (hValid : ∀ p ∈ 𝒟, Disjoint p.1 p.2)
    (Y : Finset (Fin 3)) (hY : Y.Nonempty) :
    PGIdentifiableOn triGraph triDom 𝒟 Y ∅ ↔ CrossScopeMarginalID 𝒟 Y := by
  rw [triangle_marginal_PGIdentifiable_iff_contains 𝒟 hValid Y hY]
  constructor
  · rintro ⟨⟨X, Z⟩, hXZ, hYX⟩ M₁ M₂ hAgree obs
    exact sumOverSet_sub_of_subset hYX (M₁.q Finset.univ) (M₂.q Finset.univ)
      (fun o => hAgree (X, Z) hXZ o) obs
  · intro hCS
    by_contra hNone
    push Not at hNone
    -- Every positive SEM on `triGraph` induces a `CrossScopeDistrictModel` via `q P := sumOverSet (univ \ P) M.Pobs`!
    let mkCS (M : CausalModel triGraph triDom) (hPos : M.IsPositive) :
        CrossScopeDistrictModel triGraph triDom :=
      { q := fun P obs => sumOverSet (Finset.univ \ P) M.Pobs obs
        pos := fun P obs => by
          unfold sumOverSet
          refine Finset.sum_pos (fun o _ => hPos o)
            ⟨obs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩⟩
        districtFactor := fun P obs => by
          by_cases hPE : P = ∅
          · subst hPE
            have hC : triGraph.ccomps ∅ = ∅ := by
              ext K; simp [SemiMarkovianGraph.ccomps]
            rw [hC, Finset.prod_empty]
            unfold sumOverSet
            have hUU : Finset.univ \ (Finset.univ \ (∅ : Finset (Fin 3))) = ∅ := by decide
            rw [hUU]
            have hFilt : Finset.univ.filter (fun o : ObsAssign triDom => AgreeOn ∅ o obs) = Finset.univ := by
              ext o; simp [AgreeOn]
            rw [hFilt]
            unfold CausalModel.Pobs CausalModel.Q
            rw [Finset.sum_comm]
            have hIn : ∀ lat : (∀ u : Fin 3, M.DomU u),
                (∑ o : ObsAssign triDom, (∏ v : Fin 3, M.pV v o lat) * (∏ u : Fin 3, M.pU u (lat u))) =
                  ∏ u : Fin 3, M.pU u (lat u) := by
              intro lat
              rw [← Finset.sum_mul]
              have hP1 : (∑ o : ObsAssign triDom, ∏ v : Fin 3, M.pV v o lat) = 1 := by
                have hIndep : ∀ (v : Fin 3) (o₁ o₂ : ObsAssign triDom), o₁ v = o₂ v → M.pV v o₁ lat = M.pV v o₂ lat :=
                  fun v o₁ o₂ h => M.pV_local v o₁ o₂ lat lat h (fun _ hdir => False.elim hdir) (fun _ _ => rfl)
                have hRew : (∑ o : ObsAssign triDom, ∏ v : Fin 3, M.pV v o lat) =
                    ∑ o : (∀ v : Fin 3, Bool), ∏ v : Fin 3, M.pV v (Function.update obs v (o v)) lat :=
                  Finset.sum_congr rfl (fun o _ => Finset.prod_congr rfl (fun v _ => hIndep v o _ (by simp)))
                rw [hRew, ← Fintype.prod_sum (fun (v : Fin 3) (b : Bool) => M.pV v (Function.update obs v b) lat)]
                exact Finset.prod_eq_one (fun v _ => M.pV_sum_one v obs lat)
              rw [hP1, one_mul]
            rw [Finset.sum_congr rfl (fun lat _ => hIn lat),
                ← Fintype.prod_sum (fun (u : Fin 3) (x : M.DomU u) => M.pU u x)]
            exact Finset.prod_eq_one (fun u _ => M.pU_sum_one u)
          · -- Nonempty `P`: on the complete bidirected clique `triGraph`, `triGraph.ccomps P = {P}`!
            rcases Finset.nonempty_iff_ne_empty.mpr hPE with ⟨v₀, hv₀⟩
            have hComp : ∀ v ∈ P, triGraph.ccompOf P v = P := by
              intro v hv
              ext w
              constructor
              · intro h; exact triGraph.ccompOf_subset P v h
              · intro hw
                refine (triGraph.mem_ccompOf_iff).mpr ⟨hv, ?_⟩
                by_cases hvw : v = w
                · subst hvw; exact Relation.ReflTransGen.refl
                · refine Relation.ReflTransGen.single ⟨hv, hw, ?_⟩
                  fin_cases v <;> fin_cases w <;> first
                    | exact absurd rfl hvw
                    | exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩ | exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
                    | exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩ | exact ⟨1, Or.inr ⟨rfl, rfl⟩⟩
                    | exact ⟨2, Or.inl ⟨rfl, rfl⟩⟩ | exact ⟨2, Or.inr ⟨rfl, rfl⟩⟩
            have hC : triGraph.ccomps P = {P} := by
              ext K
              simp only [SemiMarkovianGraph.ccomps, Finset.mem_image, Finset.mem_singleton]
              exact ⟨fun ⟨v, hv, hK⟩ => by rw [← hK, hComp v hv], fun hK => ⟨v₀, hv₀, by rw [hComp v₀ hv₀, hK]⟩⟩
            rw [hC, Finset.prod_singleton]
        ancMarginal := fun {P A} hAP _ obs => by
          unfold sumOverSet
          have hUU : ∀ S : Finset (Fin 3), Finset.univ \ (Finset.univ \ S) = S := fun S => by ext v; simp
          simp_rw [hUU]
          let e : ({ o' : ObsAssign triDom // AgreeOn (Finset.univ \ (P \ A)) o' obs } ×
              { o'' : ObsAssign triDom // AgreeOn P o'' obs }) ≃
              { o : ObsAssign triDom // AgreeOn A o obs } :=
            { toFun := fun p => ⟨fun v => if v ∈ P \ A then p.1.1 v else if v ∈ P then obs v else p.2.1 v, fun v hv => by
                have hvP : v ∈ P := hAP hv
                have hvNot : v ∉ P \ A := fun h => (Finset.mem_sdiff.mp h).2 hv
                simp [hvP, hvNot]⟩
              invFun := fun o =>
                (⟨fun v => if v ∈ P \ A then o.1 v else obs v, fun v hv => by
                    have hvNot : v ∉ P \ A := (Finset.mem_sdiff.mp hv).2; simp [hvNot]⟩,
                 ⟨fun v => if v ∈ P then obs v else o.1 v, fun v hv => by simp [hv]⟩)
              left_inv := fun ⟨⟨o1, h1⟩, ⟨o2, h2⟩⟩ => by
                ext v
                · by_cases hv : v ∈ P \ A
                  · simp [hv]
                  · simp [hv, h1 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)]
                · by_cases hvP : v ∈ P
                  · simp [hvP, h2 v hvP]
                  · have hvNot : v ∉ P \ A := fun h => hvP (Finset.mem_sdiff.mp h).1
                    simp [hvP, hvNot]
              right_inv := fun ⟨o, ho⟩ => by
                apply Subtype.ext; funext v
                by_cases hvPA : v ∈ P \ A
                · simp [hvPA]
                · by_cases hvP : v ∈ P
                  · have hvA : v ∈ A := by
                      by_contra hna; exact hvPA (Finset.mem_sdiff.mpr ⟨hvP, hna⟩)
                    simp [hvPA, hvP, ho v hvA]
                  · simp [hvPA, hvP] }
          rw [sum_filter_eq_sum_subtype, sum_filter_eq_sum_subtype, ← Equiv.sum_comp e, Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro o1 _
          rw [sum_filter_eq_sum_subtype]
          let eIn : { o2 : ObsAssign triDom // AgreeOn P o2 obs } ≃
              { o2 : ObsAssign triDom // AgreeOn P o2 o1.1 } :=
            { toFun := fun o2 => ⟨fun v => if v ∈ P \ A then o1.1 v else if v ∈ P then obs v else o2.1 v,
                fun v hvP => by
                  by_cases hvPA : v ∈ P \ A
                  · simp [hvPA]
                  · have h1 := o1.2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvPA⟩)
                    simp [hvPA, hvP, h1]⟩
              invFun := fun o2 => ⟨fun v => if v ∈ P then obs v else o2.1 v, fun v hv => by simp [hv]⟩
              left_inv := fun o2 => by
                apply Subtype.ext; funext v
                by_cases hvP : v ∈ P
                · simp [hvP, o2.2 v hvP]
                · have hvPA : v ∉ P \ A := fun h => hvP (Finset.mem_sdiff.mp h).1
                  simp [hvP, hvPA]
              right_inv := fun o2 => by
                apply Subtype.ext; funext v
                by_cases hvPA : v ∈ P \ A
                · simp [hvPA, o2.2 v (Finset.mem_sdiff.mp hvPA).1]
                · by_cases hvP : v ∈ P
                  · have h1 := o1.2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvPA⟩)
                    simp [hvPA, hvP, ← h1, o2.2 v hvP]
                  · simp [hvPA, hvP] }
          rw [← Equiv.sum_comp eIn]
          apply Finset.sum_congr rfl; intro o2 _; rfl }
    have hM := triEpsSEM_marginals Y hY
    have hqUniv : ∀ (M : CausalModel triGraph triDom) (hPos : M.IsPositive) (o : ObsAssign triDom),
        (mkCS M hPos).q Finset.univ o = M.Pobs o := by
      intro M hPos o
      dsimp only [mkCS]
      unfold sumOverSet
      have h1 : Finset.univ \ (Finset.univ \ (Finset.univ : Finset (Fin 3))) = Finset.univ := by decide
      rw [h1]
      have hFilt : Finset.univ.filter (fun o' : ObsAssign triDom => AgreeOn Finset.univ o' o) = {o} := by
        ext o'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => funext (fun v => h v (Finset.mem_univ v)), fun h v _ => h ▸ rfl⟩
      rw [hFilt, Finset.sum_singleton]
    have hEq := hCS (mkCS (triEpsSEM Y) (triEpsSEM_isPositive Y hY)) (mkCS triUnifSEM triUnifSEM_isPositive)
      (fun p hp obs => by
        unfold sumOverSet
        have hUU : Finset.univ \ (Finset.univ \ p.1) = p.1 := by ext v; simp
        rw [hUU]
        simp_rw [hqUniv]
        rw [← triGraph_QXY_eq_marginal (triEpsSEM Y) p.1 p.2 (hValid p hp) obs,
            ← triGraph_QXY_eq_marginal triUnifSEM p.1 p.2 (hValid p hp) obs]
        exact hM.1 p.1 (hNone p hp) p.2 (hValid p hp) obs)
      (fun _ => true)
    apply hM.2
    rw [triGraph_QXY_eq_marginal _ Y ∅ (Finset.disjoint_empty_right Y),
        triGraph_QXY_eq_marginal _ Y ∅ (Finset.disjoint_empty_right Y)]
    unfold sumOverSet at hEq
    have hUUY : Finset.univ \ (Finset.univ \ Y) = Y := by ext v; simp
    rw [hUUY] at hEq
    simpa only [hqUniv] using hEq

end TriangleMarginalNonSeparation

end Causality.TCFeedbackCutAndInterpolation
