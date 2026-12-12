import Causality.TCADMGSigmaOneComplete

/-!
# Full `σ_c = 2` Completeness of the Transfer Calculus on ALL Semi-Markovian ADMGs

Proves **full multi-input `σ_c = 2` completeness** and **`σ_c = 2` impossibility** for the
Transfer Calculus `TC` on **every** finite semi-Markovian ADMG `G` (of arbitrary size, directed
topology, and bidirected structure) with **any** two disjoint full c-components `S₁, S₂`
(of arbitrary cardinalities `|S₁|, |S₂| ≥ 1`), establishing `σ_c = 2` as the **exact sharp
completeness boundary of `TC` on all semi-Markovian ADMGs** (complemented by `σ_c = 3`
incompleteness on `G5` / `G5_conf`).

## Headline Theorems
1. **`admg_singleInput_sigmaOne_extract`** (Pure Single-Input ADMG `σ_c = 1` Normal Form):
   For any semi-Markovian ADMG `G`, any full c-component `S`, any single input `(X_E, P_E)`
   (`X_E ⊆ P_E`), and any target `(X_T, P_T)` (`X_T ⊆ P_T`, `S ⊆ A := G.ancIn P_T X_T`):
   if `PGIdentifiable G (insert (X_E, univ \ P_E) (outsideCfactors S)) X_T (univ \ P_T)`, then
   there exists a latent-closed block `B` (`S ⊆ B ⊆ A`, `NoCrossLatent G B (A \ B)`) such that
   `TCDerivable G {(X_E, univ \ P_E)} (openIdx G X_T A B) B` — derived from `{E}` **alone**
   (zero use of `outsideCfactors S`!), via `TCADMGSigmaOneComplete` + `TCSigmaTwoImpossible.r4_redundant`.
2. **`admg_sigma_two_complete_all`** (Full `σ_c = 2` Completeness on ALL Semi-Markovian ADMGs):
   For every finite semi-Markovian ADMG `G`, any two disjoint full c-components `S₁, S₂`,
   any disjoint input family `𝒟` deriving `outsideCfactors (S₁ ∪ S₂)`, and any target `(X_T, P_T)`
   (`X_T ⊆ P_T`) respecting `S₁` and `S₂` (`Sᵢ ⊆ G.ancIn P_T X_T ∨ Disjoint (G.ancIn P_T X_T) Sᵢ`):
   `PGIdentifiable G 𝒟 X_T (Finset.univ \ P_T) ↔ TCDerivable G 𝒟 X_T P_T`.
3. **`admg_sigma_two_impossible`** (Exact `σ_c = 2` Impossibility on ALL Semi-Markovian ADMGs):
   If `𝒟` derives `outsideCfactors (S₁ ∪ S₂)`, and BOTH `𝒟 ∪ outsideCfactors S₁` and
   `𝒟 ∪ outsideCfactors S₂` derive `(X_T, P_T)`, then `𝒟` already derives `(X_T, P_T)`.
4. **`admg_sigma_two_complete_fullCComps`** (Full-C-Component-Only `σ_c = 2` Completeness):
   When every full c-component `C` of `G` satisfies `C ⊆ G.ancIn P_T X_T ∨ Disjoint (G.ancIn P_T X_T) C`
   (e.g., whenever `G.ancIn P_T X_T = univ`), `𝒟` only needs to derive `Q[C]` for full c-components
   `C` outside `{S₁, S₂}` (no proper sub-c-factors needed!).
5. **`dag_sigma_two_complete_all`** (Full `σ = 2` Completeness on ALL Markovian DAGs):
   For every finite Markovian DAG `G`, any vertices `u, w : V`, any disjoint input family `𝒟`
   deriving every CPT `Q[{z}]` (`z ≠ u, z ≠ w`), and any target `(X_T, P_T)` (`X_T ⊆ P_T`):
   `PGIdentifiable G 𝒟 X_T (Finset.univ \ P_T) ↔ TCDerivable G 𝒟 X_T P_T`.
-/

open scoped BigOperators

namespace Causality
namespace TCADMGSigmaTwo

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness
open TCSupport TCSigmaOneDisjunction TCSingleInputSigmaOne TCBoundaryTheorem
open TCSigmaTwoImpossible TCADMGDisjunction TCADMGExplicitization TCADMGSigmaOneComplete

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-! ### Part 1: Pure Single-Input ADMG `σ_c = 1` Extraction (Zero Outside C-Factors) -/

section SingleInputExtract

/-- **Strengthened Core Syntactic Projection (`singleReachSet_G_ex_DAG_to_TCDerivable_single`):**
Every `(X', P') ∈ SingleReachSet (G_ex_DAG G S) (liftX S) (liftX X_E) (liftP P_E)` projects to
`TCDerivable G {(X_E, univ \ P_E)} X_V P_V` using ONLY the single input `{(X_E, univ \ P_E)}`
(replacing `TCDerivable.r4` with `TCSigmaTwoImpossible.r4_redundant`)! -/
lemma singleReachSet_G_ex_DAG_to_TCDerivable_single {G : SemiMarkovianGraph V U} {S : Finset V}
    (hNoLat : NoCrossLatent G S (Finset.univ \ S))
    {X_E P_E : Finset V} (hXE : X_E ⊆ P_E) (hSE : S ⊆ P_E)
    {X_star P_star : Finset (VStar G S)}
    (hreach : SingleReachSet (G_ex_DAG G S) (liftX G S S)
      (liftX G S X_E) (liftP G S P_E) X_star P_star) :
    let X_V := downV G S X_star
    let P_V := downV G S P_star
    X_star = liftX G S X_V ∧ P_star = liftP G S P_V ∧ X_V ⊆ P_V ∧ S ⊆ P_V ∧
    TCDerivable G {(X_E, Finset.univ \ P_E)} X_V P_V := by
  induction hreach with
  | base =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [downV_liftX]
    · rw [downV_liftP]
    · rw [downV_liftX, downV_liftP]; exact hXE
    · rw [downV_liftP]; exact hSE
    · rw [downV_liftX, downV_liftP]
      have hdisj : Disjoint X_E (Finset.univ \ P_E) :=
        Finset.disjoint_right.mpr (fun w hw hwX => (Finset.mem_sdiff.mp hw).2 (hXE hwX))
      have h0 := TCDerivable.input (G := G)
        (𝒟 := ({(X_E, Finset.univ \ P_E)} : Finset (Finset V × Finset V)))
        (Finset.mem_singleton_self _) hdisj
      simpa [compl_compl''] using h0
  | @r1_canon X₁ P₁ X₂ _ hX₂X₁ hSanc ih =>
    rcases ih with ⟨hX1_eq, hP1_eq, hX1P1, hSP1, hder1⟩
    set X1V := downV G S X₁
    set P1V := downV G S P₁
    set X2V := downV G S X₂
    have hX2_eq : X₂ = liftX G S X2V := by
      ext z; cases z with
      | inl v => simp [X2V, mem_downV, mem_liftX_inl]
      | inr u =>
        simp only [not_mem_liftX_inr, iff_false]
        intro h; exact not_mem_liftX_inr (hX1_eq ▸ hX₂X₁ h)
    have hX2X1V : X2V ⊆ X1V := fun v hv => mem_downV.mpr (hX₂X₁ (mem_downV.mp hv))
    have hX2P1V : X2V ⊆ P1V := hX2X1V.trans hX1P1
    have hP2_eq : (G_ex_DAG G S).ancIn P₁ X₂ = liftP G S (G.ancIn P1V X2V) := by
      rw [hP1_eq, hX2_eq]; exact ancIn_G_ex_DAG_lift hX2P1V
    have hP2V_eq : downV G S ((G_ex_DAG G S).ancIn P₁ X₂) = G.ancIn P1V X2V := by
      rw [hP2_eq, downV_liftP]
    refine ⟨hX2_eq, ?_, ?_, ?_, ?_⟩
    · rw [hP2V_eq, hP2_eq]
    · rw [hP2V_eq]; exact G.subset_ancIn hX2P1V
    · rw [hP2V_eq]; intro s hs
      exact mem_liftP_inl.mp (hP2_eq ▸ hSanc (mem_liftX_inl.mpr hs))
    · rw [hP2V_eq]
      exact TCDerivable.canon_down hX2P1V (TCDerivable.r1 hX1P1 hX2X1V hder1)
  | @r4_step X₁ P₁ _ ih =>
    rcases ih with ⟨hX1_eq, hP1_eq, hX1P1, hSP1, hder1⟩
    set X1V := downV G S X₁
    set P1V := downV G S P₁
    set B_star := r4CompSet (G_ex_DAG G S) X₁ P₁ (liftX G S S)
    set BV := downV G S B_star
    have hBV_sub : BV ⊆ P1V := fun v hv =>
      mem_downV.mpr (r4CompSet_subset (mem_downV.mp hv))
    have hS_sub_BV : S ⊆ BV := fun s hs =>
      mem_downV.mpr (subset_r4CompSet (fun x hx => by
        rcases Finset.mem_map.mp hx with ⟨t, ht, rfl⟩
        exact hP1_eq.symm ▸ mem_liftP_inl.mpr (hSP1 ht)) (mem_liftX_inl.mpr hs))
    have hB_eq : B_star = liftP G S BV := by
      ext z; cases z with
      | inl v => simp [BV, mem_downV, mem_liftP_inl]
      | inr u =>
        rw [mem_liftP_inr]
        have huNotX1 : Sum.inr u ∉ X₁ := by rw [hX1_eq]; exact not_mem_liftX_inr
        constructor
        · intro huB
          obtain ⟨_, s, hsS, hpath⟩ := mem_r4CompSet_iff.mp huB
          rcases Relation.ReflTransGen.cases_tail hpath with h | ⟨c, hsc, hcu⟩
          · rcases Finset.mem_map.mp hsS with ⟨t, _, ht⟩
            rw [← ht] at h; cases h
          · have hcB : c ∈ B_star := mem_r4CompSet_iff.mpr ⟨by
              rcases hcu with h1 | h2; exact h1.1; exact h2.2.1, s, hsS, hsc⟩
            rcases hcu with ⟨_, _, _, hdir⟩ | ⟨_, _, _, hdir⟩
            · cases c <;> cases hdir
            · cases c with
              | inr _ => cases hdir
              | inl c' =>
                have hcBV : c' ∈ BV := mem_downV.mpr hcB
                rcases hdir with h1 | h2
                · exact Or.inl (h1 ▸ hcBV)
                · exact Or.inr (h2 ▸ hcBV)
        · rintro (h1 | h2)
          · have hcB : Sum.inl (G.uChild₁ u.val) ∈ B_star := mem_downV.mp h1
            obtain ⟨hcP1, s, hsS, hsc⟩ := mem_r4CompSet_iff.mp hcB
            have huP1 : Sum.inr u ∈ P₁ := hP1_eq.symm ▸ mem_liftP_inr.mpr (Or.inl (hBV_sub h1))
            exact mem_r4CompSet_iff.mpr ⟨huP1, s, hsS,
              Relation.ReflTransGen.tail hsc (Or.inr ⟨huP1, hcP1, huNotX1, Or.inl rfl⟩)⟩
          · have hcB : Sum.inl (G.uChild₂ u.val) ∈ B_star := mem_downV.mp h2
            obtain ⟨hcP1, s, hsS, hsc⟩ := mem_r4CompSet_iff.mp hcB
            have huP1 : Sum.inr u ∈ P₁ := hP1_eq.symm ▸ mem_liftP_inr.mpr (Or.inr (hBV_sub h2))
            exact mem_r4CompSet_iff.mpr ⟨huP1, s, hsS,
              Relation.ReflTransGen.tail hsc (Or.inr ⟨huP1, hcP1, huNotX1, Or.inr rfl⟩)⟩
    have hX2_eq : X₁ ∩ B_star = liftX G S (downV G S (X₁ ∩ B_star)) := by
      ext z; cases z with
      | inl v => simp [mem_downV, mem_liftX_inl]
      | inr u => simp [not_mem_liftX_inr, hX1_eq]
    have hX2V_eq : downV G S (X₁ ∩ B_star) = X1V ∩ BV := by
      ext v; simp [mem_downV, X1V, BV]
    have hcross :
        (∀ a ∈ P1V \ BV, ∀ b ∈ BV, G.dir b a → b ∈ X1V) ∧
        (∀ a ∈ BV, ∀ b ∈ P1V \ BV, G.dir b a → b ∈ X1V) := by
      constructor
      · intro a ha b hb hdir
        by_contra hbNotX
        have haP : Sum.inl a ∈ P₁ := hP1_eq.symm ▸ mem_liftP_inl.mpr (Finset.mem_sdiff.mp ha).1
        have hbB : Sum.inl b ∈ B_star := mem_downV.mp hb
        obtain ⟨hbP, s, hsS, hsb⟩ := mem_r4CompSet_iff.mp hbB
        have hbNotX' : Sum.inl b ∉ X₁ := fun h => hbNotX (mem_downV.mpr h)
        have haB : Sum.inl a ∈ B_star := mem_r4CompSet_iff.mpr ⟨haP, s, hsS,
          Relation.ReflTransGen.tail hsb (Or.inl ⟨hbP, haP, hbNotX', hdir⟩)⟩
        exact (Finset.mem_sdiff.mp ha).2 (mem_downV.mpr haB)
      · intro a ha b hb hdir
        by_contra hbNotX
        have hbP : Sum.inl b ∈ P₁ := hP1_eq.symm ▸ mem_liftP_inl.mpr (Finset.mem_sdiff.mp hb).1
        have haB : Sum.inl a ∈ B_star := mem_downV.mp ha
        obtain ⟨haP, s, hsS, hsa⟩ := mem_r4CompSet_iff.mp haB
        have hbNotX' : Sum.inl b ∉ X₁ := fun h => hbNotX (mem_downV.mpr h)
        have hbB : Sum.inl b ∈ B_star := mem_r4CompSet_iff.mpr ⟨hbP, s, hsS,
          Relation.ReflTransGen.tail hsa (Or.inr ⟨hbP, haP, hbNotX', hdir⟩)⟩
        exact (Finset.mem_sdiff.mp hb).2 (mem_downV.mpr hbB)
    have hlat : NoCrossLatent G (P1V \ BV) BV := by
      rintro u ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩
      rcases u_in_or_out hNoLat u with hin | houtU
      · have haS : a ∈ S := by rcases hua with h1 | h2; exact h1 ▸ hin.1; exact h2 ▸ hin.2
        exact (Finset.mem_sdiff.mp ha).2 (hS_sub_BV haS)
      · let uOut : UOut G S := ⟨u, houtU⟩
        have huB : Sum.inr uOut ∈ B_star := hB_eq.symm ▸ mem_liftP_inr.mpr (by
          rcases hub with h1 | h2; exact Or.inl (h1 ▸ hb); exact Or.inr (h2 ▸ hb))
        obtain ⟨huP1, s, hsS, hsu⟩ := mem_r4CompSet_iff.mp huB
        have haP1 : Sum.inl a ∈ P₁ := hP1_eq.symm ▸ mem_liftP_inl.mpr (Finset.mem_sdiff.mp ha).1
        have huNotX1 : Sum.inr uOut ∉ X₁ := hX1_eq.symm ▸ not_mem_liftX_inr
        have haB : Sum.inl a ∈ B_star := mem_r4CompSet_iff.mpr ⟨haP1, s, hsS,
          Relation.ReflTransGen.tail hsu (Or.inl ⟨huP1, haP1, huNotX1, hua⟩)⟩
        exact (Finset.mem_sdiff.mp ha).2 (mem_downV.mpr haB)
    -- Apply `r4_redundant` on `G` — ZERO outside c-factors needed!
    have hderB : TCDerivable G {(X_E, Finset.univ \ P_E)} (X1V ∩ BV) BV := by
      set S₁' := P1V \ BV
      have hU : S₁' ∪ BV = P1V := Finset.sdiff_union_of_subset hBV_sub
      have hdisj : Disjoint S₁' BV := Finset.sdiff_disjoint
      rw [← hU] at hder1
      have h4 := TCSigmaTwoImpossible.r4_redundant hdisj hlat hcross.1 hcross.2 hder1
      have ho2 : openIdx G X1V (S₁' ∪ BV) BV = X1V ∩ BV := by
        rw [hU]; ext w
        simp only [openIdx, paSet, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_sdiff]
        constructor
        · rintro ⟨hwB, hwX | ⟨y, ⟨hyP, hyB⟩, hdir⟩⟩
          · exact ⟨hwX, hwB⟩
          · exact ⟨hcross.1 y (Finset.mem_sdiff.mpr ⟨hyP, hyB⟩) w hwB hdir, hwB⟩
        · rintro ⟨hwX, hwB⟩; exact ⟨hwB, Or.inl hwX⟩
      rwa [ho2] at h4
    refine ⟨hX2_eq, hB_eq, ?_, hS_sub_BV, ?_⟩
    · rw [hX2V_eq]; exact Finset.inter_subset_right
    · rw [hX2V_eq]; exact hderB

/-- Extract a latent-closed block `B ⊆ P_T` containing `S` derived from `{(X_E, univ \ P_E)}` alone
from any `SingleDerivesSet` witness on `G_ex_DAG G S`. -/
lemma SingleDerivesSet_G_ex_DAG_to_block_single {G : SemiMarkovianGraph V U} {S : Finset V}
    (hNoLat : NoCrossLatent G S (Finset.univ \ S))
    {X_E P_E X_T P_T : Finset V} (hXE : X_E ⊆ P_E) (hSE : S ⊆ P_E)
    (hder : SingleDerivesSet (G_ex_DAG G S) (liftX G S S)
      (liftX G S X_E) (liftP G S P_E) (liftX G S X_T) (liftP G S P_T)) :
    ∃ B : Finset V, S ⊆ B ∧ B ⊆ P_T ∧ NoCrossLatent G B (P_T \ B) ∧
      TCDerivable G {(X_E, Finset.univ \ P_E)} (openIdx G X_T P_T B) B := by
  obtain ⟨X_star, P_star, hreach, hP_sub, hopen_sub⟩ := hder
  obtain ⟨hX_eq, hP_eq, hXVP, hSPV, hderV⟩ :=
    singleReachSet_G_ex_DAG_to_TCDerivable_single hNoLat hXE hSE hreach
  set XV := downV G S X_star
  set PV := downV G S P_star
  have hPV_sub_PT : PV ⊆ P_T := fun v hv =>
    mem_liftP_inl.mp (hP_sub (hP_eq.symm ▸ mem_liftP_inl.mpr hv))
  have hopenV : openIdx G X_T P_T PV ⊆ XV := by
    intro v hv
    obtain ⟨hvPV, hvU⟩ := Finset.mem_inter.mp hv
    rcases Finset.mem_union.mp hvU with hvX | hvPa
    · have hv_open : Sum.inl v ∈ openIdx (G_ex_DAG G S) (liftX G S X_T) (liftP G S P_T) P_star :=
        Finset.mem_inter.mpr ⟨hP_eq.symm ▸ mem_liftP_inl.mpr hvPV,
          Finset.mem_union_left _ (mem_liftX_inl.mpr hvX)⟩
      exact mem_downV.mpr (hopen_sub hv_open)
    · obtain ⟨y, hySdiff, hvy⟩ := (Finset.mem_filter.mp hvPa).2
      obtain ⟨hyPT, hyNotPV⟩ := Finset.mem_sdiff.mp hySdiff
      have hyNotP : Sum.inl y ∉ P_star := fun h => hyNotPV (mem_downV.mpr h)
      have hv_open : Sum.inl v ∈ openIdx (G_ex_DAG G S) (liftX G S X_T) (liftP G S P_T) P_star := by
        refine Finset.mem_inter.mpr ⟨hP_eq.symm ▸ mem_liftP_inl.mpr hvPV, Finset.mem_union_right _ ?_⟩
        simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
        exact ⟨Sum.inl y, ⟨mem_liftP_inl.mpr hyPT, hyNotP⟩, hvy⟩
      exact mem_downV.mpr (hopen_sub hv_open)
  have hlat : NoCrossLatent G PV (P_T \ PV) := by
    rintro u ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩
    rcases u_in_or_out hNoLat u with hin | houtU
    · have hbS : b ∈ S := by rcases hub with h1 | h2; exact h1 ▸ hin.1; exact h2 ▸ hin.2
      exact (Finset.mem_sdiff.mp hb).2 (hSPV hbS)
    · let uOut : UOut G S := ⟨u, houtU⟩
      have huP : Sum.inr uOut ∈ P_star := hP_eq.symm ▸ mem_liftP_inr.mpr (by
        rcases hua with h1 | h2; exact Or.inl (h1 ▸ ha); exact Or.inr (h2 ▸ ha))
      have hbPT : Sum.inl b ∈ liftP G S P_T := mem_liftP_inl.mpr (Finset.mem_sdiff.mp hb).1
      have hbNotP : Sum.inl b ∉ P_star := fun h => (Finset.mem_sdiff.mp hb).2 (mem_downV.mpr h)
      have hu_open : Sum.inr uOut ∈ openIdx (G_ex_DAG G S) (liftX G S X_T) (liftP G S P_T) P_star := by
        refine Finset.mem_inter.mpr ⟨huP, Finset.mem_union_right _ ?_⟩
        simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
        exact ⟨Sum.inl b, ⟨hbPT, hbNotP⟩, hub⟩
      exact not_mem_liftX_inr (hX_eq ▸ hopen_sub hu_open)
  exact ⟨PV, hSPV, hPV_sub_PT, hlat, TCDerivable.r1 hXVP hopenV hderV⟩

private lemma tcDerivable_disjoint_of_cptInputs' {G : SemiMarkovianGraph V U} {S : Finset V}
    (hU_in : ∀ u : U, G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S)
    {𝒟 : Finset (Finset V × Finset V)} (hcpt : cptInputs S ⊆ 𝒟)
    {A : Finset V} (hdisj : Disjoint A S) (X : Finset V) :
    TCDerivable G 𝒟 (X ∩ A) A := by
  induction A using Finset.induction_on generalizing X with
  | empty =>
    rw [Finset.inter_empty]; exact TCDerivable.empty ∅
  | @insert w A hwA ih =>
    have hwNotS : w ∉ S := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self w A)
    have hdisjA : Disjoint A S := Disjoint.mono_left (Finset.subset_insert w A) hdisj
    have hnoLat : NoCrossLatent G {w} A := by
      rintro u ⟨⟨a, ha, hua⟩, _⟩
      have haw : a = w := Finset.mem_singleton.mp ha
      have haS : a ∈ S := by rcases hua with h | h; exact h ▸ (hU_in u).1; exact h ▸ (hU_in u).2
      exact hwNotS (haw ▸ haS)
    have hdisj_wA : Disjoint ({w} : Finset V) A := Finset.disjoint_singleton_left.mpr hwA
    have h1 : ({w} : Finset V) ∪ ∅ ∪ A = insert w A := by simp
    have hAtom : TCDerivable G 𝒟 {w} {w} := by
      have h0 := TCDerivable.input (G := G) (𝒟 := 𝒟) (hcpt (mem_cptInputs hwNotS)) Finset.disjoint_sdiff
      simpa [compl_compl''] using h0
    have hW : TCDerivable G 𝒟 (openIdx G (X ∩ insert w A) (insert w A) {w}) {w} :=
      TCDerivable.r1 Finset.Subset.rfl Finset.inter_subset_left hAtom
    have hA : TCDerivable G 𝒟 (openIdx G (X ∩ insert w A) (insert w A) A) A := by
      have h := ih hdisjA (openIdx G (X ∩ insert w A) (insert w A) A)
      have hsub : openIdx G (X ∩ insert w A) (insert w A) A ⊆ A := Finset.inter_subset_left
      rwa [Finset.inter_eq_left.mpr hsub] at h
    have h0 : TCDerivable G 𝒟 (openIdx G (X ∩ insert w A) (insert w A) ∅) ∅ := by
      have : openIdx G (X ∩ insert w A) (insert w A) ∅ = ∅ := by simp [openIdx]
      rw [this]; exact TCDerivable.empty ∅
    rw [← h1]
    refine TCDerivable.r3 (Finset.disjoint_empty_right _) hdisj_wA (Finset.disjoint_empty_left _)
      (fun _ ⟨_, ⟨_, h, _⟩⟩ => absurd h (Finset.notMem_empty _)) hnoLat
      (fun _ ⟨⟨_, h, _⟩, _⟩ => absurd h (Finset.notMem_empty _)) ?_ ?_ ?_
    · rw [h1, Finset.union_empty]; exact hW
    · rw [h1, Finset.empty_union]; exact hA
    · rw [h1]; exact h0

private lemma PGIdentifiable_ccomp_r4CompSet_input' {G : SemiMarkovianGraph V U} {S : Finset V}
    (hU_in : ∀ u : U, G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S)
    {X_E P_E X_T P_T : Finset V} (hXE : X_E ⊆ P_E) (hSE : S ⊆ P_E)
    (hid : PGIdentifiable G (insert (X_E, Finset.univ \ P_E) (cptInputs S)) X_T (Finset.univ \ P_T)) :
    let P_r := r4CompSet G X_E P_E S
    let X_r := X_E ∩ P_r
    PGIdentifiable G (insert (X_r, Finset.univ \ P_r) (cptInputs S)) X_T (Finset.univ \ P_T) := by
  intro P_r X_r
  set 𝒟_r := insert (X_r, Finset.univ \ P_r) (cptInputs S)
  have hPr_sub : P_r ⊆ P_E := r4CompSet_subset
  have hSPr : S ⊆ P_r := subset_r4CompSet hSE
  have hdisj : Disjoint P_r (P_E \ P_r) := Finset.disjoint_sdiff
  have hdisjS : Disjoint (P_E \ P_r) S :=
    Finset.disjoint_left.mpr (fun w hw hwS => (Finset.mem_sdiff.mp hw).2 (hSPr hwS))
  have hnoLat : NoCrossLatent G P_r (P_E \ P_r) := by
    rintro u ⟨_, ⟨b, hb, hub⟩⟩
    have hbS : b ∈ S := by rcases hub with h | h; exact h ▸ (hU_in u).1; exact h ▸ (hU_in u).2
    exact (Finset.mem_sdiff.mp hb).2 (hSPr hbS)
  have hcross := r4CompSet_cross_open G (X := X_E) (P := P_E) (S_star := S)
  have hopen_Pr : openIdx G X_E P_E P_r = X_r := by
    ext w; simp only [openIdx, paSet, X_r, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨hwP, hwX | ⟨y, ⟨hyP, hyNot⟩, hdir⟩⟩
      · exact ⟨hwX, hwP⟩
      · exact ⟨hcross.1 y (Finset.mem_sdiff.mpr ⟨hyP, hyNot⟩) w hwP hdir, hwP⟩
    · rintro ⟨hwX, hwP⟩; exact ⟨hwP, Or.inl hwX⟩
  have hder_E : TCDerivable G 𝒟_r X_E P_E := by
    have h1 : P_r ∪ ∅ ∪ (P_E \ P_r) = P_E := by
      rw [Finset.union_empty, Finset.union_sdiff_of_subset hPr_sub]
    have hIn_r : TCDerivable G 𝒟_r X_r P_r := by
      have hdisj_Xr : Disjoint X_r (Finset.univ \ P_r) :=
        Finset.disjoint_right.mpr (fun w hw hwX => (Finset.mem_sdiff.mp hw).2 (Finset.mem_inter.mp hwX).2)
      have h0 := TCDerivable.input (G := G) (𝒟 := 𝒟_r) (Finset.mem_insert_self _ _) hdisj_Xr
      simpa [compl_compl''] using h0
    have hRest : TCDerivable G 𝒟_r (openIdx G X_E P_E (P_E \ P_r)) (P_E \ P_r) := by
      have h := tcDerivable_disjoint_of_cptInputs' (𝒟 := 𝒟_r) hU_in
        (Finset.subset_insert (X_r, Finset.univ \ P_r) (cptInputs S)) hdisjS
        (openIdx G X_E P_E (P_E \ P_r))
      have hsub : openIdx G X_E P_E (P_E \ P_r) ⊆ P_E \ P_r := Finset.inter_subset_left
      rwa [Finset.inter_eq_left.mpr hsub] at h
    have h0 : TCDerivable G 𝒟_r (openIdx G X_E P_E ∅) ∅ := by
      have : openIdx G X_E P_E ∅ = ∅ := by simp [openIdx]
      rw [this]; exact TCDerivable.empty ∅
    rw [← h1]
    refine TCDerivable.r3 (Finset.disjoint_empty_right _) hdisj (Finset.disjoint_empty_left _)
      (fun _ ⟨_, ⟨_, h, _⟩⟩ => absurd h (Finset.notMem_empty _)) hnoLat
      (fun _ ⟨⟨_, h, _⟩, _⟩ => absurd h (Finset.notMem_empty _)) ?_ ?_ ?_
    · rw [h1, Finset.union_empty, hopen_Pr]; exact hIn_r
    · rw [h1, Finset.empty_union]; exact hRest
    · rw [h1]; exact h0
  intro D M₁ M₂ h₁ h₂ heq obs
  refine hid D M₁ M₂ h₁ h₂ (fun q hq o => ?_) obs
  rcases Finset.mem_insert.mp hq with rfl | hqC
  · exact TCDerivable.sound hder_E D M₁ M₂ h₁ h₂ heq o
  · exact heq q (Finset.mem_insert_of_mem hqC) o

private lemma PGIdentifiable_ccomp_r4CompSet_target' {G : SemiMarkovianGraph V U} {S : Finset V}
    (hU_in : ∀ u : U, G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S)
    {X_E P_E X_T P_T : Finset V} (hXT : X_T ⊆ P_T) (hST : S ⊆ P_T)
    (hid : PGIdentifiable G (insert (X_E, Finset.univ \ P_E) (cptInputs S)) X_T (Finset.univ \ P_T)) :
    let P_r := r4CompSet G X_T P_T S
    let X_r := X_T ∩ P_r
    PGIdentifiable G (insert (X_E, Finset.univ \ P_E) (cptInputs S)) X_r (Finset.univ \ P_r) := by
  intro P_r X_r
  set 𝒟_T := insert (X_T, Finset.univ \ P_T) (cptInputs S)
  have hPr_sub : P_r ⊆ P_T := r4CompSet_subset
  have hSPr : S ⊆ P_r := subset_r4CompSet hST
  have hdisj : Disjoint (P_T \ P_r) P_r := Finset.sdiff_disjoint
  have hnoLat : NoCrossLatent G (P_T \ P_r) P_r := by
    rintro u ⟨⟨a, ha, hua⟩, _⟩
    have haS : a ∈ S := by rcases hua with h | h; exact h ▸ (hU_in u).1; exact h ▸ (hU_in u).2
    exact (Finset.mem_sdiff.mp ha).2 (hSPr haS)
  have hcross := r4CompSet_cross_open G (X := X_T) (P := P_T) (S_star := S)
  have hopen_Pr : openIdx G X_T P_T P_r = X_r := by
    ext w; simp only [openIdx, paSet, X_r, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨hwP, hwX | ⟨y, ⟨hyP, hyNot⟩, hdir⟩⟩
      · exact ⟨hwX, hwP⟩
      · exact ⟨hcross.1 y (Finset.mem_sdiff.mpr ⟨hyP, hyNot⟩) w hwP hdir, hwP⟩
    · rintro ⟨hwX, hwP⟩; exact ⟨hwP, Or.inl hwX⟩
  have hder_r : TCDerivable G 𝒟_T X_r P_r := by
    have hU : (P_T \ P_r) ∪ P_r = P_T := Finset.sdiff_union_of_subset hPr_sub
    have hIn_T : TCDerivable G 𝒟_T X_T ((P_T \ P_r) ∪ P_r) := by
      rw [hU]
      have hdisj_XT : Disjoint X_T (Finset.univ \ P_T) :=
        Finset.disjoint_right.mpr (fun w hw hwX => (Finset.mem_sdiff.mp hw).2 (hXT hwX))
      have h0 := TCDerivable.input (G := G) (𝒟 := 𝒟_T) (Finset.mem_insert_self _ _) hdisj_XT
      simpa [compl_compl''] using h0
    have h4 := TCSigmaTwoImpossible.r4_redundant hdisj hnoLat hcross.1 hcross.2 hIn_T
    rwa [hU, hopen_Pr] at h4
  intro D M₁ M₂ h₁ h₂ heq obs
  refine TCDerivable.sound hder_r D M₁ M₂ h₁ h₂ (fun q hq o => ?_) obs
  rcases Finset.mem_insert.mp hq with rfl | hqC
  · exact hid D M₁ M₂ h₁ h₂ heq o
  · exact heq q (Finset.mem_insert_of_mem hqC) o

private lemma isSingleCComp_G_ex' {G : SemiMarkovianGraph V U} {S : Finset V}
    (hS : G.IsSingleCComp S) (hNoLat : NoCrossLatent G S (Finset.univ \ S)) :
    (G_ex G S).IsSingleCComp (liftX G S S) := by
  constructor
  · obtain ⟨s₀, hs₀⟩ := hS.1
    exact ⟨Sum.inl s₀, mem_liftX_inl.mpr hs₀⟩
  · intro a ha b hb
    rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
    rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
    refine (G_ex G S).mem_ccompOf_iff.mpr ⟨mem_liftX_inl.mpr ha', ?_⟩
    have hpath := (G.mem_ccompOf_iff.mp (hS.2 a' ha' b' hb')).2
    have hlift : ∀ z, Relation.ReflTransGen (G.biAdjIn S) a' z →
        Relation.ReflTransGen ((G_ex G S).biAdjIn (liftX G S S)) (Sum.inl a') (Sum.inl z) := by
      intro z hp; induction hp with
      | refl => exact Relation.ReflTransGen.refl
      | @tail c d _ hcd ih =>
        rcases hcd with ⟨hcS, hdS, u, hu⟩
        have huIn : G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S := by
          rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1 ▸ hcS, h2 ▸ hdS⟩
          · exact ⟨h1 ▸ hdS, h2 ▸ hcS⟩
        refine Relation.ReflTransGen.tail ih ⟨mem_liftX_inl.mpr hcS, mem_liftX_inl.mpr hdS, ⟨u, huIn⟩, ?_⟩
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨congrArg Sum.inl h1, congrArg Sum.inl h2⟩
        · right; exact ⟨congrArg Sum.inl h1, congrArg Sum.inl h2⟩
    exact hlift b' hpath

/-- **HEADLINE THEOREM 1 — Pure Single-Input ADMG `σ_c = 1` Normal Form (`admg_singleInput_sigmaOne_extract`):**
Whenever a single input `E = (X_E, univ \ P_E)` together with `outsideCfactors S` identifies a
target `(X_T, P_T)` with `S ⊆ A := G.ancIn P_T X_T`, there exists a latent-closed block `B`
(`S ⊆ B ⊆ A`, `NoCrossLatent G B (A \ B)`) such that `(openIdx G X_T A B, B)` is `TCDerivable`
from **`{E}` ALONE** (with ZERO use of `outsideCfactors S`)! -/
theorem admg_singleInput_sigmaOne_extract (G : SemiMarkovianGraph V U) {S : Finset V}
    (hS : G.IsSingleCComp S) (hNoLat : NoCrossLatent G S (Finset.univ \ S))
    {X_E P_E X_T P_T : Finset V} (hXE : X_E ⊆ P_E) (hXT : X_T ⊆ P_T)
    (hSD : S ⊆ G.ancIn P_T X_T)
    (hid : PGIdentifiable G (insert (X_E, Finset.univ \ P_E) (outsideCfactors S)) X_T (Finset.univ \ P_T)) :
    ∃ B : Finset V, S ⊆ B ∧ B ⊆ G.ancIn P_T X_T ∧
      NoCrossLatent G B (G.ancIn P_T X_T \ B) ∧
      TCDerivable G {(X_E, Finset.univ \ P_E)} (openIdx G X_T (G.ancIn P_T X_T) B) B := by
  by_cases hSE_anc : S ⊆ G.ancIn P_E X_E
  · have hid_ex := PGIdentifiable_G_ex_of_G hNoLat hXE hXT hid
    set G1 := G_ex G S
    set S1 := liftX G S S
    set XE1 := liftX G S X_E
    set PE1 := liftP G S P_E
    set XT1 := liftX G S X_T
    set PT1 := liftP G S P_T
    have hS1 : G1.IsSingleCComp S1 := isSingleCComp_G_ex' hS hNoLat
    have hU1_in : ∀ u : UIn G S, G1.uChild₁ u ∈ S1 ∧ G1.uChild₂ u ∈ S1 := fun u =>
      ⟨mem_liftX_inl.mpr u.2.1, mem_liftX_inl.mpr u.2.2⟩
    have hXE1 : XE1 ⊆ PE1 := liftX_subset_liftP hXE
    have hXT1 : XT1 ⊆ PT1 := liftX_subset_liftP hXT
    have hSE : S ⊆ P_E := hSE_anc.trans (G.ancIn_subset _ _)
    have hSA_E1 : S1 ⊆ G1.ancIn PE1 XE1 := by
      have h1 : G1.ancIn PE1 XE1 = (G_ex_DAG G S).ancIn PE1 XE1 := rfl
      rw [h1, ancIn_G_ex_DAG_lift hXE]
      exact liftX_subset_liftP hSE_anc
    have hSA_T1 : S1 ⊆ G1.ancIn PT1 XT1 := by
      have h1 : G1.ancIn PT1 XT1 = (G_ex_DAG G S).ancIn PT1 XT1 := rfl
      rw [h1, ancIn_G_ex_DAG_lift hXT]
      exact liftX_subset_liftP hSD
    set PE_c := G1.ancIn PE1 XE1
    set PT_c := G1.ancIn PT1 XT1
    have hXEc : XE1 ⊆ PE_c := G1.subset_ancIn hXE1
    have hXTc : XT1 ⊆ PT_c := G1.subset_ancIn hXT1
    have hcanE1 : G1.ancIn PE_c XE1 = PE_c := PGIDHorizon.ancIn_ancIn G1 PE1 XE1
    have hcanT1 : G1.ancIn PT_c XT1 = PT_c := PGIDHorizon.ancIn_ancIn G1 PT1 XT1
    have hid1 : PGIdentifiable G1 (insert (XE1, Finset.univ \ PE_c) (cptInputs S1))
        XT1 (Finset.univ \ PT_c) := by
      intro D M₁ M₂ h₁ h₂ heq obs
      have hE0 : ∀ o, M₁.QXY XE1 (Finset.univ \ PE1) o = M₂.QXY XE1 (Finset.univ \ PE1) o := by
        intro o
        rw [TCCompleteness.QXY_canon M₁ hXE1 o, TCCompleteness.QXY_canon M₂ hXE1 o]
        exact heq (XE1, Finset.univ \ PE_c) (Finset.mem_insert_self _ _) o
      have hT0 := hid_ex D M₁ M₂ h₁ h₂ (fun q hq o => by
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hE0 o
        · exact heq q (Finset.mem_insert_of_mem hq) o) obs
      rwa [TCCompleteness.QXY_canon M₁ hXT1 obs, TCCompleteness.QXY_canon M₂ hXT1 obs] at hT0
    set PE_r := r4CompSet G1 XE1 PE_c S1
    set XE_r := XE1 ∩ PE_r
    set PT_r := r4CompSet G1 XT1 PT_c S1
    set XT_r := XT1 ∩ PT_r
    have hSE2 : S1 ⊆ PE_r := subset_r4CompSet hSA_E1
    have hST2 : S1 ⊆ PT_r := subset_r4CompSet hSA_T1
    have hXE2 : XE_r ⊆ PE_r := Finset.inter_subset_right
    have hXT2 : XT_r ⊆ PT_r := Finset.inter_subset_right
    have hcanE2 : G1.ancIn PE_r XE_r = PE_r := ancIn_r4CompSet_eq G1 hcanE1
    have hcanT2 : G1.ancIn PT_r XT_r = PT_r := ancIn_r4CompSet_eq G1 hcanT1
    have hr4E2 : r4CompSet G1 XE_r PE_r S1 = PE_r := r4CompSet_idem G1
    have hid2 : PGIdentifiable G1 (insert (XE_r, Finset.univ \ PE_r) (cptInputs S1))
        XT_r (Finset.univ \ PT_r) :=
      PGIdentifiable_ccomp_r4CompSet_target' hU1_in hXTc hSA_T1
        (PGIdentifiable_ccomp_r4CompSet_input' hU1_in hXEc hSA_E1 hid1)
    have hSD_r : SingleDerivesSet G1 S1 XE_r PE_r XT_r PT_r := by
      by_contra hnotSD
      rcases boundary_obstruction_dichotomy_set G1 hXE2 hXT2 hSE2 hST2
          hcanE2 hcanT2 hr4E2 hnotSD with hO1 | hO2 | hO3 | hO4
      · exact refute_O1_or_O2_ccomp hS1 hU1_in hSE2 hST2 hcanT2 (Or.inl hO1) hid2
      · exact refute_O1_or_O2_ccomp hS1 hU1_in hSE2 hST2 hcanT2 (Or.inr hO2) hid2
      · set B2 := r4CompSet G1 (XE_r ∩ PT_r) (PE_r ∩ PT_r) S1
        by_cases h1 : ∃ w ∈ B2 \ XE_r, w ∈ XT_r
        · exact refute_O1_or_O2_ccomp hS1 hU1_in hSE2 hST2 hcanT2 (Or.inl h1) hid2
        · by_cases h2 : ∃ w ∈ B2 \ XE_r, ∃ u ∈ PT_r \ PE_r, G1.dir w u
          · exact refute_O1_or_O2_ccomp hS1 hU1_in hSE2 hST2 hcanT2 (Or.inr h2) hid2
          · push Not at h1 h2
            obtain ⟨q, hq, b, hbB, hqb⟩ := hO3
            obtain ⟨hqWE, hqPT⟩ := Finset.mem_sdiff.mp hq
            obtain ⟨hqPE, hqXE⟩ := Finset.mem_sdiff.mp hqWE
            exact refute_O3_ccomp hS1 hU1_in hSE2 hST2 hcanT2 h1 h2 hqPE hqXE hqPT hbB hqb hid2
      · obtain ⟨X', P', hX'P', hP'PE, hX'eq, hBP', _, _, hcanB, _, hWB_sub_WT, _, hno_WE_to_B,
          _, hA_ne, hdisj_PT_A, hchild_out, hconn_A⟩ := hO4
        exact refute_O4_ccomp hS1 hU1_in hSE2 hST2 hcanT2 hX'P' hP'PE hX'eq hBP' hcanB hWB_sub_WT
          hno_WE_to_B hA_ne hdisj_PT_A hchild_out hconn_A hid2
    obtain ⟨X', P', hreach_r, hP'sub, hopen_r⟩ := hSD_r
    have hreach_full : SingleReachSet G1 S1 XE1 PE1 X' P' := by
      have hbase_r : SingleReachSet G1 S1 XE1 PE1 XE_r PE_r :=
        SingleReachSet.r4_step (SingleReachSet.r1_canon SingleReachSet.base Finset.Subset.rfl hSA_E1)
      have htrans : ∀ A B, SingleReachSet G1 S1 XE_r PE_r A B → SingleReachSet G1 S1 XE1 PE1 A B := by
        intro A B hr; induction hr with
        | base => exact hbase_r
        | r1_canon _ hsub hS' ih => exact SingleReachSet.r1_canon ih hsub hS'
        | r4_step _ ih => exact SingleReachSet.r4_step ih
      exact htrans X' P' hreach_r
    have hP'PTc : P' ⊆ PT_c := hP'sub.trans r4CompSet_subset
    have hopen_c : openIdx G1 XT1 PT_c P' ⊆ X' := by
      intro w hw
      obtain ⟨hwP', hwU⟩ := Finset.mem_inter.mp hw
      rcases Finset.mem_union.mp hwU with hwX | hwPa
      · exact hopen_r (Finset.mem_inter.mpr ⟨hwP', Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨hwX, hP'sub hwP'⟩)⟩)
      · obtain ⟨y, hySdiff, hwy⟩ := (Finset.mem_filter.mp hwPa).2
        obtain ⟨hyPTc, hyNotP'⟩ := Finset.mem_sdiff.mp hySdiff
        by_cases hyPTr : y ∈ PT_r
        · refine hopen_r (Finset.mem_inter.mpr ⟨hwP', Finset.mem_union_right _ ?_⟩)
          simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
          exact ⟨y, ⟨hyPTr, hyNotP'⟩, hwy⟩
        · have hwXT1 : w ∈ XT1 := (r4CompSet_cross_open G1).1 y
            (Finset.mem_sdiff.mpr ⟨hyPTc, hyPTr⟩) w (hP'sub hwP') hwy
          exact hopen_r (Finset.mem_inter.mpr ⟨hwP', Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨hwXT1, hP'sub hwP'⟩)⟩)
    have hreach_dag : SingleReachSet (G_ex_DAG G S) S1 XE1 PE1 X' P' := by
      have htr : ∀ A B, SingleReachSet G1 S1 XE1 PE1 A B →
          SingleReachSet (G_ex_DAG G S) S1 XE1 PE1 A B := by
        intro A B hr; induction hr with
        | base => exact SingleReachSet.base
        | r1_canon _ hsub hS' ih => exact SingleReachSet.r1_canon ih hsub hS'
        | r4_step _ ih => exact SingleReachSet.r4_step ih
      exact htr X' P' hreach_full
    have hPTc_eq : PT_c = liftP G S (G.ancIn P_T X_T) := by
      have h1 : PT_c = (G_ex_DAG G S).ancIn PT1 XT1 := rfl
      rw [h1, ancIn_G_ex_DAG_lift hXT]
    have hSD_dag : SingleDerivesSet (G_ex_DAG G S) S1 XE1 PE1 XT1 (liftP G S (G.ancIn P_T X_T)) := by
      rw [← hPTc_eq]
      exact ⟨X', P', hreach_dag, hP'PTc, hopen_c⟩
    exact SingleDerivesSet_G_ex_DAG_to_block_single hNoLat hXE hSE hSD_dag
  · exfalso
    set P_Ec := G.ancIn P_E X_E
    set 𝒟_c := insert (X_E, Finset.univ \ P_Ec) (outsideCfactors S)
    have hid_c : PGIdentifiable G 𝒟_c X_T (Finset.univ \ P_T) := by
      intro D M₁ M₂ h₁ h₂ heq obs
      refine hid D M₁ M₂ h₁ h₂ (fun q hq o => ?_) obs
      rcases Finset.mem_insert.mp hq with rfl | hqO
      · rw [TCCompleteness.QXY_canon M₁ hXE o, TCCompleteness.QXY_canon M₂ hXE o]
        exact heq (X_E, Finset.univ \ P_Ec) (Finset.mem_insert_self _ _) o
      · exact heq q (Finset.mem_insert_of_mem hqO) o
    have hout_c : ∀ q ∈ outsideCfactors S, PGIdentifiable G 𝒟_c q.1 q.2 :=
      fun q hq _ _ _ _ _ heq obs => heq q (Finset.mem_insert_of_mem hq) obs
    obtain ⟨p, hp, hSp, _⟩ := (admg_sigma_one_disjunction_semantic hS hNoLat hout_c hXT hSD).mp hid_c
    rcases Finset.mem_insert.mp hp with rfl | hpO
    · rw [compl_compl''] at hSp
      exact hSE_anc hSp
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hpO
      rw [compl_compl''] at hSp
      have hAsub : A ⊆ Finset.univ \ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
      obtain ⟨s₀, hs₀⟩ := hS.1
      exact (Finset.mem_sdiff.mp (hAsub (hSp hs₀))).2 hs₀

/-- **Multi-Input ADMG `σ_c = 1` Pure Extraction (`admg_sigmaOne_extract_from_family`):**
If `𝒟 ∪ outsideCfactors S` identifies `(X_T, P_T)` with `S ⊆ A := G.ancIn P_T X_T`, then
there exists a SINGLE premise `p ∈ 𝒟` and a latent-closed block `B` (`S ⊆ B ⊆ A`,
`NoCrossLatent G B (A \ B)`) such that `(openIdx G X_T A B, B)` is `TCDerivable` from **`𝒟`**
(in fact from `{p}` alone — never using `outsideCfactors S`)! -/
theorem admg_sigmaOne_extract_from_family (G : SemiMarkovianGraph V U) {S : Finset V}
    (hS : G.IsSingleCComp S) (hNoLat : NoCrossLatent G S (Finset.univ \ S))
    {𝒟 : Finset (Finset V × Finset V)} (hDisj : ∀ p ∈ 𝒟, Disjoint p.1 p.2)
    {X_T P_T : Finset V} (hXT : X_T ⊆ P_T) (hSD : S ⊆ G.ancIn P_T X_T)
    (hid : PGIdentifiable G (𝒟 ∪ outsideCfactors S) X_T (Finset.univ \ P_T)) :
    ∃ B : Finset V, S ⊆ B ∧ B ⊆ G.ancIn P_T X_T ∧
      NoCrossLatent G B (G.ancIn P_T X_T \ B) ∧
      TCDerivable G 𝒟 (openIdx G X_T (G.ancIn P_T X_T) B) B := by
  have hout_sem : ∀ q ∈ outsideCfactors S, PGIdentifiable G (𝒟 ∪ outsideCfactors S) q.1 q.2 :=
    fun q hq _ _ _ _ _ heq obs => heq q (Finset.mem_union_right _ hq) obs
  obtain ⟨p, hpU, hSp, hid_p⟩ :=
    (admg_sigma_one_disjunction_semantic hS hNoLat hout_sem hXT hSD).mp hid
  have hpD : p ∈ 𝒟 := by
    rcases Finset.mem_union.mp hpU with hp | hpO
    · exact hp
    · exfalso
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hpO
      rw [compl_compl''] at hSp
      have hCsub : C ⊆ Finset.univ \ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
      obtain ⟨s₀, hs₀⟩ := hS.1
      exact (Finset.mem_sdiff.mp (hCsub (hSp hs₀))).2 hs₀
  rcases p with ⟨X_E, Y_E⟩
  have hXE : X_E ⊆ Finset.univ \ Y_E := fun w hw =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp (hDisj _ hpD) hw⟩
  have hYE : Y_E = Finset.univ \ (Finset.univ \ Y_E) := (compl_compl'' Y_E).symm
  rw [hYE] at hid_p
  obtain ⟨B, hSB, hBA, hlat, hder⟩ :=
    admg_singleInput_sigmaOne_extract G hS hNoLat hXE hXT hSD hid_p
  rw [← hYE] at hder
  exact ⟨B, hSB, hBA, hlat, TCDerivable.mono (Finset.singleton_subset_iff.mpr hpD) hder⟩

end SingleInputExtract

/-! ### Part 2: ADMG Two-Block + Outside-C-Factors Synthesis -/

section TwoBlockSynthesis

variable {G : SemiMarkovianGraph V U}

/-- A connected c-component `S ⊆ A` cannot straddle a `NoCrossLatent` cut `(B, A \ B)`. -/
lemma singleCComp_subset_or_disjoint_of_noCrossLatent {S B A : Finset V}
    (hS : G.IsSingleCComp S) (hSA : S ⊆ A) (hBA : B ⊆ A)
    (hlat : NoCrossLatent G B (A \ B)) :
    S ⊆ B ∨ Disjoint S B := by
  obtain ⟨s₀, hs₀⟩ := hS.1
  by_cases hs₀B : s₀ ∈ B
  · left
    intro s hs
    have hpath := (G.mem_ccompOf_iff.mp (hS.2 s₀ hs₀ s hs)).2
    have hlift : ∀ z, Relation.ReflTransGen (G.biAdjIn S) s₀ z → z ∈ B := by
      intro z hp; induction hp with
      | refl => exact hs₀B
      | @tail a b _ hab ih =>
        rcases hab with ⟨_, hbS, u, hu⟩
        by_contra hbNot
        have hua : G.uHasChild u a := hu.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
        have hub : G.uHasChild u b := hu.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
        exact hlat u ⟨⟨a, ih, hua⟩, ⟨b, Finset.mem_sdiff.mpr ⟨hSA hbS, hbNot⟩, hub⟩⟩
    exact hlift s hpath
  · right
    refine Finset.disjoint_left.mpr (fun s hs hsB => ?_)
    have hpath := (G.mem_ccompOf_iff.mp (hS.2 s hs s₀ hs₀)).2
    have hlift : ∀ z, Relation.ReflTransGen (G.biAdjIn S) s z → z ∈ B := by
      intro z hp; induction hp with
      | refl => exact hsB
      | @tail a b _ hab ih =>
        rcases hab with ⟨_, hbS, u, hu⟩
        by_contra hbNot
        have hua : G.uHasChild u a := hu.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
        have hub : G.uHasChild u b := hu.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
        exact hlat u ⟨⟨a, ih, hua⟩, ⟨b, Finset.mem_sdiff.mpr ⟨hSA hbS, hbNot⟩, hub⟩⟩
    exact hs₀B (hlift s₀ hpath)

/-- `openIdx` composes along nested blocks `B ⊆ C ⊆ A`. -/
lemma openIdx_nested {X A C B : Finset V} (hBC : B ⊆ C) (hCA : C ⊆ A) :
    openIdx G (openIdx G X A C) C B = openIdx G X A B := by
  ext w
  simp only [openIdx, paSet, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_sdiff]
  constructor
  · rintro ⟨hwB, ⟨_, hwX | ⟨y, ⟨hyA, hyNotC⟩, hdir⟩⟩ | ⟨y, ⟨hyC, hyNotB⟩, hdir⟩⟩
    · exact ⟨hwB, Or.inl hwX⟩
    · exact ⟨hwB, Or.inr ⟨y, ⟨hyA, fun hyB => hyNotC (hBC hyB)⟩, hdir⟩⟩
    · exact ⟨hwB, Or.inr ⟨y, ⟨hCA hyC, hyNotB⟩, hdir⟩⟩
  · rintro ⟨hwB, hwX | ⟨y, ⟨hyA, hyNotB⟩, hdir⟩⟩
    · exact ⟨hwB, Or.inl ⟨hBC hwB, Or.inl hwX⟩⟩
    · by_cases hyC : y ∈ C
      · exact ⟨hwB, Or.inr ⟨y, ⟨hyC, hyNotB⟩, hdir⟩⟩
      · exact ⟨hwB, Or.inl ⟨hBC hwB, Or.inr ⟨y, ⟨hyA, hyC⟩, hdir⟩⟩⟩

/-- Symmetric `NoCrossLatent`. -/
private lemma noCrossLatent_symm {P Q : Finset V} (h : NoCrossLatent G P Q) :
    NoCrossLatent G Q P :=
  fun u ⟨h1, h2⟩ => h u ⟨h2, h1⟩

/-- Monotonicity of `NoCrossLatent`. -/
private lemma noCrossLatent_mono {P₁ P₂ Q₁ Q₂ : Finset V}
    (hP : P₁ ⊆ P₂) (hQ : Q₁ ⊆ Q₂) (h : NoCrossLatent G P₂ Q₂) :
    NoCrossLatent G P₁ Q₁ :=
  fun u ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩ => h u ⟨⟨a, hP ha, hua⟩, ⟨b, hQ hb, hub⟩⟩

/-- Two-block disjoint `R3` combination (with `Mid = ∅`) on an arbitrary ADMG. -/
lemma tcDerivable_of_two_disjoint_blocks {𝒟 : Finset (Finset V × Finset V)}
    {X A B : Finset V} (hBA : B ⊆ A) (hlat : NoCrossLatent G B (A \ B))
    (hB : TCDerivable G 𝒟 (openIdx G X A B) B)
    (hC : TCDerivable G 𝒟 (openIdx G X A (A \ B)) (A \ B)) :
    TCDerivable G 𝒟 X A := by
  have h1 : B ∪ ∅ ∪ (A \ B) = A := by
    rw [Finset.union_empty, Finset.union_sdiff_of_subset hBA]
  have h0 : TCDerivable G 𝒟 (openIdx G X A ∅) ∅ := by
    have : openIdx G X A ∅ = ∅ := by simp [openIdx]
    rw [this]; exact TCDerivable.empty ∅
  rw [← h1]
  refine TCDerivable.r3 (Finset.disjoint_empty_right _) Finset.disjoint_sdiff
    (Finset.disjoint_empty_left _)
    (fun _ ⟨_, ⟨_, h, _⟩⟩ => absurd h (Finset.notMem_empty _))
    hlat
    (fun _ ⟨⟨_, h, _⟩, _⟩ => absurd h (Finset.notMem_empty _)) ?_ ?_ ?_
  · rw [h1, Finset.union_empty]; exact hB
  · rw [h1, Finset.empty_union]; exact hC
  · rw [h1]; exact h0

/-- **Core ADMG Two-Block + Outside-C-Factors Synthesis (`tcDerivable_of_two_latentClosed_blocks`):**
Given two latent-closed blocks `B₁, B₂ ⊆ A` covering disjoint full c-components `S₁, S₂ ⊆ A`,
if every latent-closed `Q ⊆ A` disjoint from `S₁ ∪ S₂` has `(openIdx G X A Q, Q)` derivable
from `𝒟`, then `(X, A)` is derivable from `𝒟` (via at most two applications of `R3`)! -/
theorem tcDerivable_of_two_latentClosed_blocks {𝒟 : Finset (Finset V × Finset V)}
    {S₁ S₂ X A B₁ B₂ : Finset V}
    (hS₁ : G.IsSingleCComp S₁) (hS₂ : G.IsSingleCComp S₂)
    (hS₁B₁ : S₁ ⊆ B₁) (hB₁A : B₁ ⊆ A) (hlat₁ : NoCrossLatent G B₁ (A \ B₁))
    (hS₂B₂ : S₂ ⊆ B₂) (hB₂A : B₂ ⊆ A) (hlat₂ : NoCrossLatent G B₂ (A \ B₂))
    (hB₁ : TCDerivable G 𝒟 (openIdx G X A B₁) B₁)
    (hB₂ : TCDerivable G 𝒟 (openIdx G X A B₂) B₂)
    (hOut : ∀ Q : Finset V, Q ⊆ A → Disjoint Q (S₁ ∪ S₂) →
      NoCrossLatent G Q (A \ Q) → TCDerivable G 𝒟 (openIdx G X A Q) Q) :
    TCDerivable G 𝒟 X A := by
  have hS₁A : S₁ ⊆ A := hS₁B₁.trans hB₁A
  have hS₂A : S₂ ⊆ A := hS₂B₂.trans hB₂A
  rcases singleCComp_subset_or_disjoint_of_noCrossLatent hS₂ hS₂A hB₁A hlat₁ with hS₂B₁ | hDisj_S₂B₁
  · -- Case 1: `S₂ ⊆ B₁`, so `A \ B₁` is disjoint from `S₁ ∪ S₂`!
    have hdisj : Disjoint (A \ B₁) (S₁ ∪ S₂) := by
      refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
      · exact Finset.disjoint_left.mpr (fun w hw hwS => (Finset.mem_sdiff.mp hw).2 (hS₁B₁ hwS))
      · exact Finset.disjoint_left.mpr (fun w hw hwS => (Finset.mem_sdiff.mp hw).2 (hS₂B₁ hwS))
    have hlatC : NoCrossLatent G (A \ B₁) (A \ (A \ B₁)) := by
      have heq : A \ (A \ B₁) = B₁ := by
        ext w; simp only [Finset.mem_sdiff]; exact ⟨fun ⟨_, h⟩ => by tauto, fun h => ⟨hB₁A h, fun h2 => h2.2 h⟩⟩
      rw [heq]; exact noCrossLatent_symm hlat₁
    exact tcDerivable_of_two_disjoint_blocks hB₁A hlat₁ hB₁ (hOut (A \ B₁) Finset.sdiff_subset hdisj hlatC)
  · rcases singleCComp_subset_or_disjoint_of_noCrossLatent hS₁ hS₁A hB₂A hlat₂ with hS₁B₂ | hDisj_S₁B₂
    · -- Case 2: `S₁ ⊆ B₂`, symmetric!
      have hdisj : Disjoint (A \ B₂) (S₁ ∪ S₂) := by
        refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
        · exact Finset.disjoint_left.mpr (fun w hw hwS => (Finset.mem_sdiff.mp hw).2 (hS₁B₂ hwS))
        · exact Finset.disjoint_left.mpr (fun w hw hwS => (Finset.mem_sdiff.mp hw).2 (hS₂B₂ hwS))
      have hlatC : NoCrossLatent G (A \ B₂) (A \ (A \ B₂)) := by
        have heq : A \ (A \ B₂) = B₂ := by
          ext w; simp only [Finset.mem_sdiff]; exact ⟨fun ⟨_, h⟩ => by tauto, fun h => ⟨hB₂A h, fun h2 => h2.2 h⟩⟩
        rw [heq]; exact noCrossLatent_symm hlat₂
      exact tcDerivable_of_two_disjoint_blocks hB₂A hlat₂ hB₂ (hOut (A \ B₂) Finset.sdiff_subset hdisj hlatC)
    · -- Case 3: `Disjoint S₂ B₁` and `Disjoint S₁ B₂`!
      -- Apply `R3` to `(B₁ \ B₂, B₁ ∩ B₂, B₂ \ B₁)` to obtain `B₁ ∪ B₂`, then combine with `A \ (B₁ ∪ B₂)`.
      set P₁₀ := B₁ \ B₂
      set P₁₁ := B₁ ∩ B₂
      set P₀₁ := B₂ \ B₁
      set U₁₂ := B₁ ∪ B₂
      have hU₁₂A : U₁₂ ⊆ A := Finset.union_subset hB₁A hB₂A
      have h10_11 : P₁₀ ∪ P₁₁ = B₁ := by
        ext w; simp only [P₁₀, P₁₁, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
      have h11_01 : P₁₁ ∪ P₀₁ = B₂ := by
        ext w; simp only [P₁₁, P₀₁, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have h10_11_01 : P₁₀ ∪ P₁₁ ∪ P₀₁ = U₁₂ := by
        rw [h10_11]; ext w; simp only [U₁₂, P₀₁, Finset.mem_union, Finset.mem_sdiff]; tauto
      have hd1 : Disjoint P₁₀ P₁₁ :=
        Finset.disjoint_left.mpr (fun w h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2)
      have hd2 : Disjoint P₁₀ P₀₁ :=
        Finset.disjoint_left.mpr (fun w h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1)
      have hd3 : Disjoint P₁₁ P₀₁ :=
        Finset.disjoint_left.mpr (fun w h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1)
      have hl1 : NoCrossLatent G P₁₀ P₁₁ :=
        noCrossLatent_mono (fun w hw => Finset.mem_sdiff.mpr ⟨hB₁A (Finset.mem_sdiff.mp hw).1, (Finset.mem_sdiff.mp hw).2⟩)
          Finset.inter_subset_right (noCrossLatent_symm hlat₂)
      have hl2 : NoCrossLatent G P₁₀ P₀₁ :=
        noCrossLatent_mono Finset.sdiff_subset
          (fun w hw => Finset.mem_sdiff.mpr ⟨hB₂A (Finset.mem_sdiff.mp hw).1, (Finset.mem_sdiff.mp hw).2⟩) hlat₁
      have hl3 : NoCrossLatent G P₁₁ P₀₁ :=
        noCrossLatent_mono Finset.inter_subset_left
          (fun w hw => Finset.mem_sdiff.mpr ⟨hB₂A (Finset.mem_sdiff.mp hw).1, (Finset.mem_sdiff.mp hw).2⟩) hlat₁
      have hP₁₁_disj : Disjoint P₁₁ (S₁ ∪ S₂) := by
        refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
        · exact Disjoint.mono_left Finset.inter_subset_right hDisj_S₁B₂.symm
        · exact Disjoint.mono_left Finset.inter_subset_left hDisj_S₂B₁.symm
      have hP₁₁_lat : NoCrossLatent G P₁₁ (A \ P₁₁) := by
        rintro u ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩
        obtain ⟨ha1, ha2⟩ := Finset.mem_inter.mp ha
        obtain ⟨hbA, hbNot⟩ := Finset.mem_sdiff.mp hb
        by_cases hb1 : b ∈ B₁
        · have hbNot2 : b ∉ B₂ := fun hb2 => hbNot (Finset.mem_inter.mpr ⟨hb1, hb2⟩)
          exact hlat₂ u ⟨⟨a, ha2, hua⟩, ⟨b, Finset.mem_sdiff.mpr ⟨hbA, hbNot2⟩, hub⟩⟩
        · exact hlat₁ u ⟨⟨a, ha1, hua⟩, ⟨b, Finset.mem_sdiff.mpr ⟨hbA, hb1⟩, hub⟩⟩
      have hP₁₁_der : TCDerivable G 𝒟 (openIdx G X A P₁₁) P₁₁ :=
        hOut P₁₁ (Finset.inter_subset_left.trans hB₁A) hP₁₁_disj hP₁₁_lat
      have hU₁₂_der : TCDerivable G 𝒟 (openIdx G X A U₁₂) U₁₂ := by
        rw [← h10_11_01]
        refine TCDerivable.r3 hd1 hd2 hd3 hl1 hl2 hl3 ?_ ?_ ?_
        · rw [h10_11_01, h10_11, openIdx_nested Finset.subset_union_left hU₁₂A]; exact hB₁
        · rw [h10_11_01, h11_01, openIdx_nested Finset.subset_union_right hU₁₂A]; exact hB₂
        · rw [h10_11_01, openIdx_nested (Finset.inter_subset_left.trans Finset.subset_union_left) hU₁₂A]
          exact hP₁₁_der
      have hU₁₂_lat : NoCrossLatent G U₁₂ (A \ U₁₂) := by
        rintro u ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩
        obtain ⟨hbA, hbNot⟩ := Finset.mem_sdiff.mp hb
        have hb1 : b ∉ B₁ := fun h => hbNot (Finset.mem_union_left _ h)
        have hb2 : b ∉ B₂ := fun h => hbNot (Finset.mem_union_right _ h)
        rcases Finset.mem_union.mp ha with ha1 | ha2
        · exact hlat₁ u ⟨⟨a, ha1, hua⟩, ⟨b, Finset.mem_sdiff.mpr ⟨hbA, hb1⟩, hub⟩⟩
        · exact hlat₂ u ⟨⟨a, ha2, hua⟩, ⟨b, Finset.mem_sdiff.mpr ⟨hbA, hb2⟩, hub⟩⟩
      have hRem_disj : Disjoint (A \ U₁₂) (S₁ ∪ S₂) := by
        refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
        · exact Finset.disjoint_left.mpr (fun w hw hwS =>
            (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left _ (hS₁B₁ hwS)))
        · exact Finset.disjoint_left.mpr (fun w hw hwS =>
            (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right _ (hS₂B₂ hwS)))
      have hRem_lat : NoCrossLatent G (A \ U₁₂) (A \ (A \ U₁₂)) := by
        have heq : A \ (A \ U₁₂) = U₁₂ := by
          ext w; simp only [Finset.mem_sdiff]
          exact ⟨fun ⟨_, h⟩ => by tauto, fun h => ⟨hU₁₂A h, fun h2 => h2.2 h⟩⟩
        rw [heq]; exact noCrossLatent_symm hU₁₂_lat
      exact tcDerivable_of_two_disjoint_blocks hU₁₂A hU₁₂_lat hU₁₂_der
        (hOut (A \ U₁₂) Finset.sdiff_subset hRem_disj hRem_lat)

end TwoBlockSynthesis

/-! ### Part 3: Headline `σ_c = 2` Completeness & Impossibility Theorems on ALL ADMGs -/

section MainTheorems

/-- Helper: general `σ_c = 2` completeness core parameterized by `hOut` (any latent-closed
subset `Q ⊆ A` disjoint from `S₁ ∪ S₂` has `(openIdx G X_T A Q, Q)` TC-derivable from `𝒟`). -/
theorem admg_sigma_two_complete_core (G : SemiMarkovianGraph V U) {S₁ S₂ : Finset V}
    (hS₁ : G.IsSingleCComp S₁) (hNoLat₁ : NoCrossLatent G S₁ (Finset.univ \ S₁))
    (hS₂ : G.IsSingleCComp S₂) (hNoLat₂ : NoCrossLatent G S₂ (Finset.univ \ S₂))
    {𝒟 : Finset (Finset V × Finset V)} (hDisj : ∀ p ∈ 𝒟, Disjoint p.1 p.2)
    {X_T P_T : Finset V} (hXT : X_T ⊆ P_T)
    (hS₁_cov : S₁ ⊆ G.ancIn P_T X_T ∨ Disjoint (G.ancIn P_T X_T) S₁)
    (hS₂_cov : S₂ ⊆ G.ancIn P_T X_T ∨ Disjoint (G.ancIn P_T X_T) S₂)
    (hOut : ∀ Q : Finset V, Q ⊆ G.ancIn P_T X_T → Disjoint Q (S₁ ∪ S₂) →
      NoCrossLatent G Q (G.ancIn P_T X_T \ Q) →
      TCDerivable G 𝒟 (openIdx G X_T (G.ancIn P_T X_T) Q) Q)
    (hid : PGIdentifiable G 𝒟 X_T (Finset.univ \ P_T)) :
    TCDerivable G 𝒟 X_T P_T := by
  set A := G.ancIn P_T X_T
  suffices hA : TCDerivable G 𝒟 X_T A from TCDerivable.canon_up hXT hA
  have hhid_mono : ∀ (E : Finset (Finset V × Finset V)),
      PGIdentifiable G (𝒟 ∪ E) X_T (Finset.univ \ P_T) := by
    intro E D M₁ M₂ h₁ h₂ heq obs
    exact hid D M₁ M₂ h₁ h₂ (fun p hp o => heq p (Finset.mem_union_left E hp) o) obs
  rcases hS₁_cov with hS₁A | hDisj₁
  · rcases hS₂_cov with hS₂A | hDisj₂
    · -- Both `S₁ ⊆ A` and `S₂ ⊆ A`: extract `B₁` and `B₂` purely from `𝒟`, then combine!
      obtain ⟨B₁, hS₁B₁, hB₁A, hlat₁, hB₁⟩ :=
        admg_sigmaOne_extract_from_family G hS₁ hNoLat₁ hDisj hXT hS₁A
          (hhid_mono (outsideCfactors S₁))
      obtain ⟨B₂, hS₂B₂, hB₂A, hlat₂, hB₂⟩ :=
        admg_sigmaOne_extract_from_family G hS₂ hNoLat₂ hDisj hXT hS₂A
          (hhid_mono (outsideCfactors S₂))
      exact tcDerivable_of_two_latentClosed_blocks hS₁ hS₂ hS₁B₁ hB₁A hlat₁ hS₂B₂ hB₂A hlat₂
        hB₁ hB₂ hOut
    · -- `S₁ ⊆ A` and `Disjoint A S₂`: extract `B₁`, then combine with `A \ B₁`!
      obtain ⟨B₁, hS₁B₁, hB₁A, hlat₁, hB₁⟩ :=
        admg_sigmaOne_extract_from_family G hS₁ hNoLat₁ hDisj hXT hS₁A
          (hhid_mono (outsideCfactors S₁))
      have hdisj : Disjoint (A \ B₁) (S₁ ∪ S₂) := by
        refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
        · exact Finset.disjoint_left.mpr (fun w hw hwS => (Finset.mem_sdiff.mp hw).2 (hS₁B₁ hwS))
        · exact Disjoint.mono_left Finset.sdiff_subset hDisj₂
      have hlatC : NoCrossLatent G (A \ B₁) (A \ (A \ B₁)) := by
        have heq : A \ (A \ B₁) = B₁ := by
          ext w; simp only [Finset.mem_sdiff]
          exact ⟨fun ⟨_, h⟩ => by tauto, fun h => ⟨hB₁A h, fun h2 => h2.2 h⟩⟩
        rw [heq]; exact noCrossLatent_symm hlat₁
      exact tcDerivable_of_two_disjoint_blocks hB₁A hlat₁ hB₁
        (hOut (A \ B₁) Finset.sdiff_subset hdisj hlatC)
  · rcases hS₂_cov with hS₂A | hDisj₂
    · -- `Disjoint A S₁` and `S₂ ⊆ A`: symmetric!
      obtain ⟨B₂, hS₂B₂, hB₂A, hlat₂, hB₂⟩ :=
        admg_sigmaOne_extract_from_family G hS₂ hNoLat₂ hDisj hXT hS₂A
          (hhid_mono (outsideCfactors S₂))
      have hdisj : Disjoint (A \ B₂) (S₁ ∪ S₂) := by
        refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
        · exact Disjoint.mono_left Finset.sdiff_subset hDisj₁
        · exact Finset.disjoint_left.mpr (fun w hw hwS => (Finset.mem_sdiff.mp hw).2 (hS₂B₂ hwS))
      have hlatC : NoCrossLatent G (A \ B₂) (A \ (A \ B₂)) := by
        have heq : A \ (A \ B₂) = B₂ := by
          ext w; simp only [Finset.mem_sdiff]
          exact ⟨fun ⟨_, h⟩ => by tauto, fun h => ⟨hB₂A h, fun h2 => h2.2 h⟩⟩
        rw [heq]; exact noCrossLatent_symm hlat₂
      exact tcDerivable_of_two_disjoint_blocks hB₂A hlat₂ hB₂
        (hOut (A \ B₂) Finset.sdiff_subset hdisj hlatC)
    · -- Both `Disjoint A S₁` and `Disjoint A S₂`: `A` itself is disjoint from `S₁ ∪ S₂`!
      have hdisj : Disjoint A (S₁ ∪ S₂) := Finset.disjoint_union_right.mpr ⟨hDisj₁, hDisj₂⟩
      have hlatA : NoCrossLatent G A (A \ A) := by
        rw [Finset.sdiff_self]; exact fun _ ⟨_, ⟨_, h, _⟩⟩ => absurd h (Finset.notMem_empty _)
      have hopenA : openIdx G X_T A A = X_T := by
        ext w; simp only [openIdx, paSet, Finset.sdiff_self, Finset.notMem_empty, false_and,
          exists_false, Finset.filter_false, Finset.union_empty, Finset.mem_inter]
        exact ⟨fun h => h.2, fun h => ⟨G.subset_ancIn hXT h, h⟩⟩
      have hder := hOut A Finset.Subset.rfl hdisj hlatA
      rwa [hopenA] at hder

/-- **HEADLINE THEOREM 2 — Full `σ_c = 2` Completeness on ALL Semi-Markovian ADMGs:**
For EVERY finite semi-Markovian ADMG `G` (of arbitrary size and bidirected structure), ANY two
full c-components `S₁, S₂` (`|S₁|, |S₂| ≥ 1`), ANY disjoint input family `𝒟` deriving all
outside c-factors `outsideCfactors (S₁ ∪ S₂)`, and ANY target `(X_T, P_T)` (`X_T ⊆ P_T`)
respecting `S₁` and `S₂` (`Sᵢ ⊆ G.ancIn P_T X_T ∨ Disjoint (G.ancIn P_T X_T) Sᵢ`):
`PGIdentifiable G 𝒟 X_T (Finset.univ \ P_T) ↔ TCDerivable G 𝒟 X_T P_T`! -/
theorem admg_sigma_two_complete_all (G : SemiMarkovianGraph V U) {S₁ S₂ : Finset V}
    (hS₁ : G.IsSingleCComp S₁) (hNoLat₁ : NoCrossLatent G S₁ (Finset.univ \ S₁))
    (hS₂ : G.IsSingleCComp S₂) (hNoLat₂ : NoCrossLatent G S₂ (Finset.univ \ S₂))
    {𝒟 : Finset (Finset V × Finset V)} (hDisj : ∀ p ∈ 𝒟, Disjoint p.1 p.2)
    (hout : ∀ q ∈ outsideCfactors (S₁ ∪ S₂), TCDerivable G 𝒟 q.1 (Finset.univ \ q.2))
    {X_T P_T : Finset V} (hXT : X_T ⊆ P_T)
    (hS₁_cov : S₁ ⊆ G.ancIn P_T X_T ∨ Disjoint (G.ancIn P_T X_T) S₁)
    (hS₂_cov : S₂ ⊆ G.ancIn P_T X_T ∨ Disjoint (G.ancIn P_T X_T) S₂) :
    PGIdentifiable G 𝒟 X_T (Finset.univ \ P_T) ↔ TCDerivable G 𝒟 X_T P_T := by
  constructor
  · intro hid
    refine admg_sigma_two_complete_core G hS₁ hNoLat₁ hS₂ hNoLat₂ hDisj hXT hS₁_cov hS₂_cov
      (fun Q _ hdisjQ _ => ?_) hid
    have hder := tcDerivable_of_disjoint_S hout (X := openIdx G X_T (G.ancIn P_T X_T) Q) hdisjQ
    rwa [Finset.inter_eq_left.mpr (openIdx_subset X_T (G.ancIn P_T X_T) Q)] at hder
  · intro hd; exact TCDerivable.sound hd

/-- **HEADLINE THEOREM 3 — Syntactic `σ_c = 2` Impossibility on ALL Semi-Markovian ADMGs:**
If `𝒟` is a disjoint input family deriving `outsideCfactors (S₁ ∪ S₂)`, and adding
`outsideCfactors S₁` makes `(X_T, P_T)` TC-derivable AND adding `outsideCfactors S₂` makes
`(X_T, P_T)` TC-derivable, then `(X_T, P_T)` is ALREADY TC-derivable from `𝒟` alone! -/
theorem admg_sigma_two_impossible (G : SemiMarkovianGraph V U) {S₁ S₂ : Finset V}
    (hS₁ : G.IsSingleCComp S₁) (hNoLat₁ : NoCrossLatent G S₁ (Finset.univ \ S₁))
    (hS₂ : G.IsSingleCComp S₂) (hNoLat₂ : NoCrossLatent G S₂ (Finset.univ \ S₂))
    {𝒟 : Finset (Finset V × Finset V)} (hDisj : ∀ p ∈ 𝒟, Disjoint p.1 p.2)
    (hout : ∀ q ∈ outsideCfactors (S₁ ∪ S₂), TCDerivable G 𝒟 q.1 (Finset.univ \ q.2))
    {X_T P_T : Finset V} (hXT : X_T ⊆ P_T)
    (hS₁_cov : S₁ ⊆ G.ancIn P_T X_T ∨ Disjoint (G.ancIn P_T X_T) S₁)
    (hS₂_cov : S₂ ⊆ G.ancIn P_T X_T ∨ Disjoint (G.ancIn P_T X_T) S₂)
    (hadd₁ : TCDerivable G (𝒟 ∪ outsideCfactors S₁) X_T P_T)
    (hadd₂ : TCDerivable G (𝒟 ∪ outsideCfactors S₂) X_T P_T) :
    TCDerivable G 𝒟 X_T P_T := by
  set A := G.ancIn P_T X_T
  suffices hA : TCDerivable G 𝒟 X_T A from TCDerivable.canon_up hXT hA
  have hOut : ∀ Q : Finset V, Q ⊆ A → Disjoint Q (S₁ ∪ S₂) →
      NoCrossLatent G Q (A \ Q) → TCDerivable G 𝒟 (openIdx G X_T A Q) Q := by
    intro Q _ hdisjQ _
    have hder := tcDerivable_of_disjoint_S hout (X := openIdx G X_T A Q) hdisjQ
    rwa [Finset.inter_eq_left.mpr (openIdx_subset X_T A Q)] at hder
  rcases hS₁_cov with hS₁A | hDisj₁
  · rcases hS₂_cov with hS₂A | hDisj₂
    · obtain ⟨B₁, hS₁B₁, hB₁A, hlat₁, hB₁⟩ :=
        admg_sigmaOne_extract_from_family G hS₁ hNoLat₁ hDisj hXT hS₁A (TCDerivable.sound hadd₁)
      obtain ⟨B₂, hS₂B₂, hB₂A, hlat₂, hB₂⟩ :=
        admg_sigmaOne_extract_from_family G hS₂ hNoLat₂ hDisj hXT hS₂A (TCDerivable.sound hadd₂)
      exact tcDerivable_of_two_latentClosed_blocks hS₁ hS₂ hS₁B₁ hB₁A hlat₁ hS₂B₂ hB₂A hlat₂
        hB₁ hB₂ hOut
    · obtain ⟨B₁, hS₁B₁, hB₁A, hlat₁, hB₁⟩ :=
        admg_sigmaOne_extract_from_family G hS₁ hNoLat₁ hDisj hXT hS₁A (TCDerivable.sound hadd₁)
      have hdisj : Disjoint (A \ B₁) (S₁ ∪ S₂) := by
        refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
        · exact Finset.disjoint_left.mpr (fun w hw hwS => (Finset.mem_sdiff.mp hw).2 (hS₁B₁ hwS))
        · exact Disjoint.mono_left Finset.sdiff_subset hDisj₂
      have hlatC : NoCrossLatent G (A \ B₁) (A \ (A \ B₁)) := by
        have heq : A \ (A \ B₁) = B₁ := by
          ext w; simp only [Finset.mem_sdiff]
          exact ⟨fun ⟨_, h⟩ => by tauto, fun h => ⟨hB₁A h, fun h2 => h2.2 h⟩⟩
        rw [heq]; exact noCrossLatent_symm hlat₁
      exact tcDerivable_of_two_disjoint_blocks hB₁A hlat₁ hB₁
        (hOut (A \ B₁) Finset.sdiff_subset hdisj hlatC)
  · rcases hS₂_cov with hS₂A | hDisj₂
    · obtain ⟨B₂, hS₂B₂, hB₂A, hlat₂, hB₂⟩ :=
        admg_sigmaOne_extract_from_family G hS₂ hNoLat₂ hDisj hXT hS₂A (TCDerivable.sound hadd₂)
      have hdisj : Disjoint (A \ B₂) (S₁ ∪ S₂) := by
        refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
        · exact Disjoint.mono_left Finset.sdiff_subset hDisj₁
        · exact Finset.disjoint_left.mpr (fun w hw hwS => (Finset.mem_sdiff.mp hw).2 (hS₂B₂ hwS))
      have hlatC : NoCrossLatent G (A \ B₂) (A \ (A \ B₂)) := by
        have heq : A \ (A \ B₂) = B₂ := by
          ext w; simp only [Finset.mem_sdiff]
          exact ⟨fun ⟨_, h⟩ => by tauto, fun h => ⟨hB₂A h, fun h2 => h2.2 h⟩⟩
        rw [heq]; exact noCrossLatent_symm hlat₂
      exact tcDerivable_of_two_disjoint_blocks hB₂A hlat₂ hB₂
        (hOut (A \ B₂) Finset.sdiff_subset hdisj hlatC)
    · have hdisj : Disjoint A (S₁ ∪ S₂) := Finset.disjoint_union_right.mpr ⟨hDisj₁, hDisj₂⟩
      have hlatA : NoCrossLatent G A (A \ A) := by
        rw [Finset.sdiff_self]; exact fun _ ⟨_, ⟨_, h, _⟩⟩ => absurd h (Finset.notMem_empty _)
      have hopenA : openIdx G X_T A A = X_T := by
        ext w; simp only [openIdx, paSet, Finset.sdiff_self, Finset.notMem_empty, false_and,
          exists_false, Finset.filter_false, Finset.union_empty, Finset.mem_inter]
        exact ⟨fun h => h.2, fun h => ⟨G.subset_ancIn hXT h, h⟩⟩
      have hder := hOut A Finset.Subset.rfl hdisj hlatA
      rwa [hopenA] at hder

/-- Helper: every full c-component `G.ccompOf univ v` is a single c-component with `NoCrossLatent`
to its complement. -/
private lemma ccompOf_univ_full (G : SemiMarkovianGraph V U) (v : V) :
    G.IsSingleCComp (G.ccompOf Finset.univ v) ∧
    NoCrossLatent G (G.ccompOf Finset.univ v) (Finset.univ \ G.ccompOf Finset.univ v) := by
  set C := G.ccompOf Finset.univ v
  have hvC : v ∈ C := G.mem_ccompOf_self (Finset.mem_univ v)
  have hlat : NoCrossLatent G C (Finset.univ \ C) := by
    rintro u ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩
    have hbNot : b ∉ C := (Finset.mem_sdiff.mp hb).2
    have hab : G.biAdjIn Finset.univ a b := by
      refine ⟨Finset.mem_univ a, Finset.mem_univ b, u, ?_⟩
      rcases hua with h1 | h1 <;> rcases hub with h2 | h2
      · exfalso; exact hbNot (h2.symm ▸ h1 ▸ ha)
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exfalso; exact hbNot (h2.symm ▸ h1 ▸ ha)
    have hpath := (G.mem_ccompOf_iff.mp ha).2
    exact hbNot (G.mem_ccompOf_iff.mpr ⟨Finset.mem_univ v, Relation.ReflTransGen.tail hpath hab⟩)
  refine ⟨⟨⟨v, hvC⟩, fun a ha b hb => ?_⟩, hlat⟩
  have hpa := (G.mem_ccompOf_iff.mp ha).2
  have hpb := (G.mem_ccompOf_iff.mp hb).2
  have hpath := (G.biAdjIn_reflTransGen_symm hpa).trans hpb
  have hlift : ∀ z, Relation.ReflTransGen (G.biAdjIn Finset.univ) a z →
      Relation.ReflTransGen (G.biAdjIn C) a z := by
    intro z hp; induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | @tail c d hac hcd ih =>
      have hcC : c ∈ C := G.mem_ccompOf_iff.mpr ⟨Finset.mem_univ v, hpa.trans hac⟩
      have hdC : d ∈ C := G.mem_ccompOf_iff.mpr ⟨Finset.mem_univ v, hpa.trans (Relation.ReflTransGen.tail hac hcd)⟩
      exact Relation.ReflTransGen.tail ih ⟨hcC, hdC, hcd.2.2⟩
  exact G.mem_ccompOf_iff.mpr ⟨ha, hlift b hpath⟩

/-- **HEADLINE THEOREM 4 — Full-C-Component-Only `σ_c = 2` Completeness (`admg_sigma_two_complete_fullCComps`):**
When every full c-component `C = G.ccompOf univ v` satisfies `C ⊆ A ∨ Disjoint A C` (for instance,
whenever `A := G.ancIn P_T X_T = univ`), `𝒟` ONLY needs to derive `Q[C]` for full c-components `C`
outside `{S₁, S₂}` (NO proper sub-c-factors required)! -/
theorem admg_sigma_two_complete_fullCComps (G : SemiMarkovianGraph V U) {S₁ S₂ : Finset V}
    (hS₁ : G.IsSingleCComp S₁) (hNoLat₁ : NoCrossLatent G S₁ (Finset.univ \ S₁))
    (hS₂ : G.IsSingleCComp S₂) (hNoLat₂ : NoCrossLatent G S₂ (Finset.univ \ S₂))
    {𝒟 : Finset (Finset V × Finset V)} (hDisj : ∀ p ∈ 𝒟, Disjoint p.1 p.2)
    (hFull : ∀ v : V, Disjoint (G.ccompOf Finset.univ v) S₁ →
      Disjoint (G.ccompOf Finset.univ v) S₂ →
      TCDerivable G 𝒟 (G.ccompOf Finset.univ v) (G.ccompOf Finset.univ v))
    {X_T P_T : Finset V} (hXT : X_T ⊆ P_T)
    (hAllCov : ∀ v : V, G.ccompOf Finset.univ v ⊆ G.ancIn P_T X_T ∨
      Disjoint (G.ancIn P_T X_T) (G.ccompOf Finset.univ v)) :
    PGIdentifiable G 𝒟 X_T (Finset.univ \ P_T) ↔ TCDerivable G 𝒟 X_T P_T := by
  set A := G.ancIn P_T X_T
  have hS_eq : ∀ S : Finset V, G.IsSingleCComp S → NoCrossLatent G S (Finset.univ \ S) →
      ∃ v : V, S = G.ccompOf Finset.univ v := by
    intro S hS hNL
    obtain ⟨s₀, hs₀⟩ := hS.1
    refine ⟨s₀, Finset.Subset.antisymm ?_ ?_⟩
    · intro x hx
      have hp := (G.mem_ccompOf_iff.mp (hS.2 s₀ hs₀ x hx)).2
      have hlift : ∀ z, Relation.ReflTransGen (G.biAdjIn S) s₀ z →
          Relation.ReflTransGen (G.biAdjIn Finset.univ) s₀ z := by
        intro z h; induction h with
        | refl => exact Relation.ReflTransGen.refl
        | @tail a b _ hab ih => exact Relation.ReflTransGen.tail ih ⟨Finset.mem_univ _, Finset.mem_univ _, hab.2.2⟩
      exact G.mem_ccompOf_iff.mpr ⟨Finset.mem_univ _, hlift x hp⟩
    · intro x hx
      have hp := (G.mem_ccompOf_iff.mp hx).2
      have hlift : ∀ z, Relation.ReflTransGen (G.biAdjIn Finset.univ) s₀ z → z ∈ S := by
        intro z h; induction h with
        | refl => exact hs₀
        | @tail a b _ hab ih =>
          rcases hab with ⟨_, _, u, hu⟩
          by_contra hbNot
          have hua : G.uHasChild u a := hu.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
          have hub : G.uHasChild u b := hu.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
          exact hNL u ⟨⟨a, ih, hua⟩, ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbNot⟩, hub⟩⟩
      exact hlift x hp
  obtain ⟨v₁, hv₁⟩ := hS_eq S₁ hS₁ hNoLat₁
  obtain ⟨v₂, hv₂⟩ := hS_eq S₂ hS₂ hNoLat₂
  have hS₁_cov : S₁ ⊆ A ∨ Disjoint A S₁ := hv₁ ▸ hAllCov v₁
  have hS₂_cov : S₂ ⊆ A ∨ Disjoint A S₂ := hv₂ ▸ hAllCov v₂
  constructor
  · intro hid
    refine admg_sigma_two_complete_core G hS₁ hNoLat₁ hS₂ hNoLat₂ hDisj hXT hS₁_cov hS₂_cov ?_ hid
    -- Derive `(openIdx G X_T A Q, Q)` by strong induction on `Q.card` using full c-components!
    suffices hQ_full : ∀ n : ℕ, ∀ Q : Finset V, Q.card = n → Q ⊆ A →
        Disjoint Q (S₁ ∪ S₂) → NoCrossLatent G Q (A \ Q) → TCDerivable G 𝒟 Q Q by
      intro Q hQA hdisjQ hlatQ
      exact TCDerivable.r1 Finset.Subset.rfl (openIdx_subset X_T A Q) (hQ_full Q.card Q rfl hQA hdisjQ hlatQ)
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro Q hn hQA hdisjQ hlatQ
      by_cases hemp : Q.Nonempty
      · obtain ⟨v, hvQ⟩ := hemp
        set C := G.ccompOf Finset.univ v
        obtain ⟨hC_cc, hC_lat⟩ := ccompOf_univ_full G v
        have hvC : v ∈ C := G.mem_ccompOf_self (Finset.mem_univ v)
        have hCA : C ⊆ A := (hAllCov v).resolve_right (fun hD =>
          Finset.disjoint_left.mp hD (hQA hvQ) hvC)
        have hCQ : C ⊆ Q := (singleCComp_subset_or_disjoint_of_noCrossLatent hC_cc hCA hQA hlatQ).resolve_right
          (fun hD => Finset.disjoint_left.mp hD hvC hvQ)
        have hC_disj1 : Disjoint C S₁ :=
          Disjoint.mono_left hCQ (Finset.disjoint_union_right.mp hdisjQ).1
        have hC_disj2 : Disjoint C S₂ :=
          Disjoint.mono_left hCQ (Finset.disjoint_union_right.mp hdisjQ).2
        have hC_der : TCDerivable G 𝒟 C C := hFull v hC_disj1 hC_disj2
        set R := Q \ C
        have hR_lt : R.card < n := by
          have h1 : R ⊂ Q := Finset.sdiff_ssubset hCQ ⟨v, hvC⟩
          exact hn ▸ Finset.card_lt_card h1
        have hRA : R ⊆ A := Finset.sdiff_subset.trans hQA
        have hR_disj : Disjoint R (S₁ ∪ S₂) := Disjoint.mono_left Finset.sdiff_subset hdisjQ
        have hR_lat : NoCrossLatent G R (A \ R) := by
          rintro u ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩
          obtain ⟨haQ, haNotC⟩ := Finset.mem_sdiff.mp ha
          obtain ⟨hbA, hbNotR⟩ := Finset.mem_sdiff.mp hb
          by_cases hbQ : b ∈ Q
          · have hbC : b ∈ C := by
              by_contra hbNotC; exact hbNotR (Finset.mem_sdiff.mpr ⟨hbQ, hbNotC⟩)
            exact hC_lat u ⟨⟨b, hbC, hub⟩, ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, haNotC⟩, hua⟩⟩
          · exact hlatQ u ⟨⟨a, haQ, hua⟩, ⟨b, Finset.mem_sdiff.mpr ⟨hbA, hbQ⟩, hub⟩⟩
        have hR_der : TCDerivable G 𝒟 R R := ih R.card hR_lt R rfl hRA hR_disj hR_lat
        have hCR_lat : NoCrossLatent G C R :=
          noCrossLatent_mono Finset.Subset.rfl
            (fun w hw => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hw).2⟩) hC_lat
        refine tcDerivable_of_two_disjoint_blocks hCQ hCR_lat ?_ ?_
        · exact TCDerivable.r1 Finset.Subset.rfl (openIdx_subset Q Q C) hC_der
        · exact TCDerivable.r1 Finset.Subset.rfl (openIdx_subset Q Q R) hR_der
      · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]; exact TCDerivable.empty ∅
  · intro hd; exact TCDerivable.sound hd

/-- **HEADLINE THEOREM 5 — Full `σ = 2` Completeness on ALL Markovian DAGs (`dag_sigma_two_complete_all`):**
For EVERY finite Markovian DAG `G`, ANY two vertices `u, w : V`, ANY disjoint input family `𝒟`
deriving every CPT `Q[{z}]` (`z ≠ u`, `z ≠ w`), and ANY target `(X_T, P_T)` (`X_T ⊆ P_T`):
`PGIdentifiable G 𝒟 X_T (Finset.univ \ P_T) ↔ TCDerivable G 𝒟 X_T P_T`! -/
theorem dag_sigma_two_complete_all (G : SemiMarkovianGraph V U) [IsEmpty U] (u w : V)
    {𝒟 : Finset (Finset V × Finset V)} (hDisj : ∀ p ∈ 𝒟, Disjoint p.1 p.2)
    (hcpt : ∀ z : V, z ≠ u → z ≠ w → TCDerivable G 𝒟 {z} {z})
    {X_T P_T : Finset V} (hXT : X_T ⊆ P_T) :
    PGIdentifiable G 𝒟 X_T (Finset.univ \ P_T) ↔ TCDerivable G 𝒟 X_T P_T := by
  have hSingle : ∀ v : V, G.IsSingleCComp {v} := fun v =>
    ⟨⟨v, Finset.mem_singleton_self v⟩, fun a ha b hb => by
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
      exact G.mem_ccompOf_self (Finset.mem_singleton_self v)⟩
  have hNoLat : ∀ P Q : Finset V, NoCrossLatent G P Q := fun _ _ x => isEmptyElim x
  have hcc_eq : ∀ v : V, G.ccompOf Finset.univ v = {v} := by
    intro v; ext x; rw [G.mem_ccompOf_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hp⟩
      cases hp using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | @head a b hab _ _ => exact isEmptyElim hab.2.2.choose
    · rintro rfl; exact ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  refine admg_sigma_two_complete_fullCComps G (hSingle u) (hNoLat _ _) (hSingle w) (hNoLat _ _)
    hDisj (fun z hzu hzw => ?_) hXT (fun z => ?_)
  · rw [hcc_eq z] at hzu hzw ⊢
    exact hcpt z (fun e => Finset.disjoint_left.mp hzu (Finset.mem_singleton_self z) (e ▸ Finset.mem_singleton_self u))
      (fun e => Finset.disjoint_left.mp hzw (Finset.mem_singleton_self z) (e ▸ Finset.mem_singleton_self w))
  · rw [hcc_eq z]
    by_cases hz : z ∈ G.ancIn P_T X_T
    · exact Or.inl (Finset.singleton_subset_iff.mpr hz)
    · exact Or.inr (Finset.disjoint_singleton_right.mpr hz)

end MainTheorems

end TCADMGSigmaTwo
end Causality
