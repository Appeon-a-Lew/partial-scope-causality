import Causality.TCSigmaOneDisjunction

/-!
# R4 Redundancy (All ADMGs), σ = 1 Normal Form, and Impossibility of σ = 2 on All DAGs

This module proves three structural theorems about the transfer calculus `TC`:

1. **`r4_redundant`** (any semi-Markovian ADMG `G`):
   Every application of `TCDerivable.r4` is redundant — `[S₂]` is already derivable from
   `(X, S₁ ∪ S₂)` alone using only `canon_down`, `r2`, and `canon_up` (without `[S₁]`).

2. **`sigma_one_normal_form`** (any Markovian DAG `G`, any vertex `v`):
   For a single input `p` together with all non-`v` CPTs `cptInputs {v}`, a target `(X, P)`
   with `X ⊆ P` is TC-derivable iff either `v ∉ G.ancIn P X` (so it is derivable from
   `cptInputs {v}` alone) or there exists an atom `(X_B, P_B)` derivable from `{p}` **alone**
   with `v ∈ P_B ⊆ G.ancIn P X` and `openIdx G X (G.ancIn P X) P_B ⊆ X_B`.
   (Equivalently: every `HG`/`R3`/`R4` use of `cptInputs {v}` commutes past `R1`/`R2`/`canon`
   and collapses to a single final `HG` step.)

3. **`sigma_two_impossible_DAG`** (any Markovian DAG `G`):
   If `𝒟` avoids `(X, P)` (`¬ TCDerivable G 𝒟 X P`), every CPT outside `{u, w}` (`u ≠ w`) is
   TC-derivable from `𝒟`, and adding either `Q[{u}]` or `Q[{w}]` makes `(X, P)` TC-derivable
   (in particular, for every **T-maximal** TC-closed set `C` avoiding `T`), then a contradiction
   arises! Hence **`σ = |Miss(C)| ≠ 2`** for EVERY T-maximal TC-closed `C` avoiding `T` on
   EVERY Markovian DAG `G`.
-/

open scoped BigOperators

namespace Causality
namespace TCSigmaTwoImpossible

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness
open TCSupport MultiInputSingleCComp TCSigmaOneDisjunction

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-! ### Part 1: Stripping junk elements `X \ P` and R4 Redundancy on ALL ADMGs -/

section R4Redundant

variable {G : SemiMarkovianGraph V U}

lemma ancIn_mono_left {S₁ S₂ X : Finset V} (h : S₁ ⊆ S₂) : G.ancIn S₁ X ⊆ G.ancIn S₂ X := by
  intro w hw
  rcases G.mem_ancIn_iff.mp hw with ⟨y, hy, hwS1, hpath⟩
  have hlift : ∀ a b, Relation.ReflTransGen (G.dirIn S₁) a b → Relation.ReflTransGen (G.dirIn S₂) a b := by
    intro a b hp
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | @tail c d _ hcd ih => exact Relation.ReflTransGen.tail ih ⟨h hcd.1, h hcd.2.1, hcd.2.2⟩
  exact G.mem_ancIn_iff.mpr ⟨y, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1, h (Finset.mem_inter.mp hy).2⟩,
    h hwS1, hlift w y hpath⟩

lemma openIdx_inter_self (X P T : Finset V) (hTP : T ⊆ P) :
    openIdx G (X ∩ P) P T = openIdx G X P T := by
  ext w
  simp only [openIdx, Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨hwT, ⟨hwX, _⟩ | hpa⟩
    · exact ⟨hwT, Or.inl hwX⟩
    · exact ⟨hwT, Or.inr hpa⟩
  · rintro ⟨hwT, hwX | hpa⟩
    · exact ⟨hwT, Or.inl ⟨hwX, hTP hwT⟩⟩
    · exact ⟨hwT, Or.inr hpa⟩

lemma openIdx_subset (X P T : Finset V) : openIdx G X P T ⊆ T :=
  Finset.inter_subset_left

/-- Any TC-derivable atom `(X, P)` remains TC-derivable after restricting `X` to `X ∩ P`. -/
theorem tcDerivable_inter_P {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V}
    (h : TCDerivable G 𝒟 X P) : TCDerivable G 𝒟 (X ∩ P) P := by
  induction h with
  | @input p hp hdisj =>
    have hsub : p.1 ⊆ Finset.univ \ p.2 := fun w hw =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisj hw⟩
    rw [Finset.inter_eq_left.mpr hsub]
    exact TCDerivable.input hp hdisj
  | empty P =>
    simp only [Finset.empty_inter]
    exact TCDerivable.empty P
  | canon_down hXP hd _ =>
    rw [Finset.inter_eq_left.mpr (G.subset_ancIn hXP)]
    exact TCDerivable.canon_down hXP hd
  | canon_up hXP hd _ =>
    rw [Finset.inter_eq_left.mpr hXP]
    exact TCDerivable.canon_up hXP hd
  | r1 hXP hX'X hd _ =>
    rw [Finset.inter_eq_left.mpr (hX'X.trans hXP)]
    exact TCDerivable.r1 hXP hX'X hd
  | r2 C hXP hanc hd _ =>
    rw [Finset.inter_eq_left.mpr (PGIDHorizon.subset_latProjBlock G _ _)]
    exact TCDerivable.r2 C hXP hanc hd
  | @r4 X S₁ S₂ hdisj hlat h12 h21 hP h1 _ _ =>
    rw [Finset.inter_eq_left.mpr (openIdx_subset (G := G) X (S₁ ∪ S₂) S₂)]
    exact TCDerivable.r4 hdisj hlat h12 h21 hP h1
  | @r3 A Mid L X hAM hAL hML lAM lAL lML h1 h2 h3 _ _ _ =>
    have hsub1 : A ∪ Mid ⊆ A ∪ Mid ∪ L := Finset.subset_union_left
    have hsub2 : Mid ∪ L ⊆ A ∪ Mid ∪ L := by
      intro w hw; rcases Finset.mem_union.mp hw with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
      · exact Finset.mem_union_right _ h
    have hsub3 : Mid ⊆ A ∪ Mid ∪ L := fun w hw =>
      Finset.mem_union_left _ (Finset.mem_union_right _ hw)
    rw [← openIdx_inter_self X _ _ hsub1] at h1
    rw [← openIdx_inter_self X _ _ hsub2] at h2
    rw [← openIdx_inter_self X _ _ hsub3] at h3
    exact TCDerivable.r3 hAM hAL hML lAM lAL lML h1 h2 h3
  | @hg ι _ _ S X 𝒥 hP hmoves hpath _ =>
    refine TCDerivable.hg (X ∩ Finset.univ.biUnion S) 𝒥 hP (fun J hJ => ?_) hpath
    have hsub : J.biUnion S ⊆ Finset.univ.biUnion S :=
      Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J)
    rw [openIdx_inter_self X _ _ hsub]
    exact hmoves J hJ

/-- Under a pure-product split `S₁ ⊔ S₂`, `openIdx G X (S₁ ∪ S₂) S₂ = X ∩ S₂`. -/
lemma openIdx_eq_inter_of_pure_split {X S₁ S₂ : Finset V} (_hdisj : Disjoint S₁ S₂)
    (h12 : ∀ v ∈ S₁, ∀ w ∈ S₂, G.dir w v → w ∈ X) :
    openIdx G X (S₁ ∪ S₂) S₂ = X ∩ S₂ := by
  ext w
  simp only [openIdx, paSet, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_sdiff]
  constructor
  · rintro ⟨hw2, hwX | ⟨v, ⟨hv12, hv2⟩, hdir⟩⟩
    · exact ⟨hwX, hw2⟩
    · have hv1 : v ∈ S₁ := hv12.resolve_right hv2
      exact ⟨h12 v hv1 w hw2 hdir, hw2⟩
  · rintro ⟨hwX, hw2⟩
    exact ⟨hw2, Or.inl hwX⟩

/-- In a pure-product split `(S₁, S₂)`, a `reachVia G (P' \ X)` path whose endpoint lies in
`S₁ ∪ S₂` stays on the same side of the split. -/
lemma reachVia_same_side_of_pure_split {X S₁ S₂ P' : Finset V}
    (_hdisj : Disjoint S₁ S₂) (hP' : P' ⊆ S₁ ∪ S₂)
    (h12 : ∀ v ∈ S₁, ∀ w ∈ S₂, G.dir w v → w ∈ X)
    (h21 : ∀ v ∈ S₂, ∀ w ∈ S₁, G.dir w v → w ∈ X)
    {a b : V} (h : PartialScope.reachVia G (P' \ X) a b) (hb : b ∈ S₁ ∪ S₂) :
    (a ∈ S₁ → b ∈ S₁) ∧ (a ∈ S₂ → b ∈ S₂) := by
  induction h with
  | refl => exact ⟨id, id⟩
  | @tail c d h_ac hcd ih =>
    rcases hcd with ⟨hcW, hdir⟩
    have hcP : c ∈ S₁ ∪ S₂ := hP' (Finset.mem_sdiff.mp hcW).1
    have hcX : c ∉ X := (Finset.mem_sdiff.mp hcW).2
    have ih' := ih hcP
    constructor
    · intro ha1
      have hc1 : c ∈ S₁ := ih'.1 ha1
      rcases Finset.mem_union.mp hb with hd1 | hd2
      · exact hd1
      · exact absurd (h21 d hd2 c hc1 hdir) hcX
    · intro ha2
      have hc2 : c ∈ S₂ := ih'.2 ha2
      rcases Finset.mem_union.mp hb with hd1 | hd2
      · exact absurd (h12 d hd1 c hc2 hdir) hcX
      · exact hd2

/-- **R4 Redundancy (All Semi-Markovian ADMGs):**
If `S₁ ⊔ S₂` is a latent-closed pure-product split of `(X, S₁ ∪ S₂)`, then
`(openIdx G X (S₁ ∪ S₂) S₂, S₂)` is derivable from `(X, S₁ ∪ S₂)` **alone** via
`canon_down` + `r2` + `canon_up` (never needing `[S₁]`!). -/
theorem r4_redundant {𝒟 : Finset (Finset V × Finset V)} {X S₁ S₂ : Finset V}
    (hdisj : Disjoint S₁ S₂) (hlat : NoCrossLatent G S₁ S₂)
    (h12 : ∀ v ∈ S₁, ∀ w ∈ S₂, G.dir w v → w ∈ X)
    (h21 : ∀ v ∈ S₂, ∀ w ∈ S₁, G.dir w v → w ∈ X)
    (hP : TCDerivable G 𝒟 X (S₁ ∪ S₂)) :
    TCDerivable G 𝒟 (openIdx G X (S₁ ∪ S₂) S₂) S₂ := by
  classical
  have hP0 := tcDerivable_inter_P hP
  set X₀ := X ∩ (S₁ ∪ S₂)
  have hX₀_sub : X₀ ⊆ S₁ ∪ S₂ := Finset.inter_subset_right
  have h12' : ∀ v ∈ S₁, ∀ w ∈ S₂, G.dir w v → w ∈ X₀ := fun v hv w hw hd =>
    Finset.mem_inter.mpr ⟨h12 v hv w hw hd, Finset.mem_union_right _ hw⟩
  have h21' : ∀ v ∈ S₂, ∀ w ∈ S₁, G.dir w v → w ∈ X₀ := fun v hv w hw hd =>
    Finset.mem_inter.mpr ⟨h21 v hv w hw hd, Finset.mem_union_left _ hw⟩
  set P' := G.ancIn (S₁ ∪ S₂) X₀
  have hP'_sub : P' ⊆ S₁ ∪ S₂ := G.ancIn_subset _ _
  have hX₀P' : X₀ ⊆ P' := G.subset_ancIn hX₀_sub
  have hancP' : G.ancIn P' X₀ = P' := PGIDHorizon.ancIn_ancIn G (S₁ ∪ S₂) X₀
  have hd_can : TCDerivable G 𝒟 X₀ P' := TCDerivable.canon_down hX₀_sub hP0
  -- Apply `r2` to `(X₀, P')` with seed `C := X₀ ∩ S₂`
  set W := P' \ X₀
  set C := X₀ ∩ S₂
  have hd_r2 := TCDerivable.r2 C hX₀P' hancP' hd_can
  -- Step 1: Show `latProjCCompOfSet G W X₀ C = C` (no `latProjBi G W` crosses between `X₀ ∩ S₁` and `X₀ ∩ S₂`)
  have hno_bi : ∀ a ∈ C, ∀ b ∈ X₀, PartialScope.latProjBi G W a b → b ∈ C := by
    intro a ha b hb hbi
    have ha2 : a ∈ S₂ := (Finset.mem_inter.mp ha).2
    have hb12 : b ∈ S₁ ∪ S₂ := hX₀_sub hb
    have hb2 : b ∈ S₂ := by
      rcases hbi with ⟨_, ⟨w, hwW, hwa, hwb⟩ | ⟨u, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩
      · have hw12 : w ∈ S₁ ∪ S₂ := hP'_sub (Finset.mem_sdiff.mp hwW).1
        rcases Finset.mem_union.mp hw12 with hw1 | hw2
        · have ha1 := (reachVia_same_side_of_pure_split hdisj hP'_sub h12' h21' hwa
            (Finset.mem_union_right _ ha2)).1 hw1
          exact absurd ha1 (Finset.disjoint_right.mp hdisj ha2)
        · exact (reachVia_same_side_of_pure_split hdisj hP'_sub h12' h21' hwb hb12).2 hw2
      · -- `u` has children `c₁, c₂` with `reachVia G W c₁ a` and `reachVia G W c₂ b`
        have hc1_mem : G.uChild₁ u ∈ S₂ := by
          rcases Relation.ReflTransGen.cases_head h1 with heq | ⟨r, hr, _⟩
          · exact heq ▸ ha2
          · rcases Finset.mem_union.mp (hP'_sub (Finset.mem_sdiff.mp hr.1).1) with h' | h'
            · have ha1 := (reachVia_same_side_of_pure_split hdisj hP'_sub h12' h21' h1
                (Finset.mem_union_right _ ha2)).1 h'
              exact absurd ha1 (Finset.disjoint_right.mp hdisj ha2)
            · exact h'
        rcases Relation.ReflTransGen.cases_head h2 with heq | ⟨r, hr, _⟩
        · rcases Finset.mem_union.mp hb12 with hb1 | hb2
          · exfalso
            exact hlat u ⟨⟨G.uChild₂ u, heq ▸ hb1, Or.inr rfl⟩, ⟨G.uChild₁ u, hc1_mem, Or.inl rfl⟩⟩
          · exact hb2
        · rcases Finset.mem_union.mp (hP'_sub (Finset.mem_sdiff.mp hr.1).1) with h' | h'
          · exfalso
            exact hlat u ⟨⟨G.uChild₂ u, h', Or.inr rfl⟩, ⟨G.uChild₁ u, hc1_mem, Or.inl rfl⟩⟩
          · exact (reachVia_same_side_of_pure_split hdisj hP'_sub h12' h21' h2 hb12).2 h'
      · have hc2_mem : G.uChild₂ u ∈ S₂ := by
          rcases Relation.ReflTransGen.cases_head h1 with heq | ⟨r, hr, _⟩
          · exact heq ▸ ha2
          · rcases Finset.mem_union.mp (hP'_sub (Finset.mem_sdiff.mp hr.1).1) with h' | h'
            · have ha1 := (reachVia_same_side_of_pure_split hdisj hP'_sub h12' h21' h1
                (Finset.mem_union_right _ ha2)).1 h'
              exact absurd ha1 (Finset.disjoint_right.mp hdisj ha2)
            · exact h'
        rcases Relation.ReflTransGen.cases_head h2 with heq | ⟨r, hr, _⟩
        · rcases Finset.mem_union.mp hb12 with hb1 | hb2
          · exfalso
            exact hlat u ⟨⟨G.uChild₁ u, heq ▸ hb1, Or.inl rfl⟩, ⟨G.uChild₂ u, hc2_mem, Or.inr rfl⟩⟩
          · exact hb2
        · rcases Finset.mem_union.mp (hP'_sub (Finset.mem_sdiff.mp hr.1).1) with h' | h'
          · exfalso
            exact hlat u ⟨⟨G.uChild₁ u, h', Or.inl rfl⟩, ⟨G.uChild₂ u, hc2_mem, Or.inr rfl⟩⟩
          · exact (reachVia_same_side_of_pure_split hdisj hP'_sub h12' h21' h2 hb12).2 h'
    exact Finset.mem_inter.mpr ⟨hb, hb2⟩
  have hK_eq : PGIDHorizon.latProjCCompOfSet G W X₀ C = C := by
    apply Finset.Subset.antisymm
    · -- Show `latProjCCompStep G W X₀` preserves `⊆ C`
      have hstep : ∀ A, A ⊆ C → PGIDHorizon.latProjCCompStep G W X₀ A ⊆ C := by
        intro A hA y hy
        simp only [PGIDHorizon.latProjCCompStep, Finset.mem_union, Finset.mem_filter] at hy
        rcases hy with hyA | ⟨hyX, a, haA, hbi⟩
        · exact hA hyA
        · exact hno_bi a (hA haA) y hyX ((PGIDHorizon.latProjBiB_eq_true_iff G W a y).mp hbi)
      have hiter : ∀ k, (PGIDHorizon.latProjCCompStep G W X₀)^[k] (C ∩ X₀) ⊆ C := by
        intro k
        induction k with
        | zero => exact Finset.inter_subset_left
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact hstep _ ih
      exact hiter (Fintype.card V)
    · -- `C ⊆ latProjCCompOfSet G W X₀ C`
      have hsub : C ⊆ C ∩ X₀ := fun w hw => Finset.mem_inter.mpr ⟨hw, (Finset.mem_inter.mp hw).1⟩
      have hinc : ∀ k, C ∩ X₀ ⊆ (PGIDHorizon.latProjCCompStep G W X₀)^[k] (C ∩ X₀) := by
        intro k
        induction k with
        | zero => exact Finset.Subset.rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact ih.trans (PGIDHorizon.subset_latProjCCompStep G W X₀ _)
      exact hsub.trans (hinc (Fintype.card V))
  -- Step 2: Show `latProjBlock G W C = G.ancIn S₂ C`
  have hB_eq : PartialScope.latProjBlock G W C = G.ancIn S₂ C := by
    apply Finset.Subset.antisymm
    · intro w hw
      have hw_ancB : w ∈ G.ancIn (PartialScope.latProjBlock G W C) C := by
        rwa [PGIDHorizon.ancIn_latProjBlock_eq_self]
      have hB_sub_S2 : PartialScope.latProjBlock G W C ⊆ S₂ := by
        intro z hz
        simp only [PartialScope.latProjBlock, Finset.mem_union, Finset.mem_filter] at hz
        rcases hz with hzC | ⟨hzW, c, hcC, hzc⟩
        · exact (Finset.mem_inter.mp hzC).2
        · rcases Finset.mem_union.mp (hP'_sub (Finset.mem_sdiff.mp hzW).1) with hz1 | hz2
          · have hc1 := (reachVia_same_side_of_pure_split hdisj hP'_sub h12' h21' hzc
              (Finset.mem_union_right _ (Finset.mem_inter.mp hcC).2)).1 hz1
            exact absurd hc1 (Finset.disjoint_right.mp hdisj (Finset.mem_inter.mp hcC).2)
          · exact hz2
      exact ancIn_mono_left hB_sub_S2 hw_ancB
    · intro w hw
      by_cases hwC : w ∈ C
      · exact PGIDHorizon.subset_latProjBlock G W C hwC
      · -- `w ∈ G.ancIn S₂ C \ C`, so there is a path in `S₂` from `w` to `C`
        rcases G.mem_ancIn_iff.mp hw with ⟨c, hc, _, hpath⟩
        have hcC : c ∈ C := (Finset.mem_inter.mp hc).1
        -- Follow the path to its first hit in `X₀`: every vertex along the way is in `S₂ ∩ P'`, hence `C`!
        have hlift : ∀ a, Relation.ReflTransGen (G.dirIn S₂) a c →
            a ∈ S₂ → a ∈ PartialScope.latProjBlock G W C := by
          intro a hp
          refine Relation.ReflTransGen.head_induction_on hp
            (fun _ => PGIDHorizon.subset_latProjBlock G W C hcC) ?_
          intro p q hpq hqc ih hp2
          by_cases hpX : p ∈ X₀
          · exact PGIDHorizon.subset_latProjBlock G W C (Finset.mem_inter.mpr ⟨hpX, hp2⟩)
          · have hqB : q ∈ PartialScope.latProjBlock G W C := ih hpq.2.1
            have hpP' : p ∈ P' := by
              have hqP' : q ∈ P' := by
                simp only [PartialScope.latProjBlock, Finset.mem_union, Finset.mem_filter] at hqB
                rcases hqB with hqC | ⟨hqW, _⟩
                · exact hX₀P' (Finset.mem_inter.mp hqC).1
                · exact (Finset.mem_sdiff.mp hqW).1
              exact G.ancIn_closed (Finset.mem_union_right _ hp2) hqP' hpq.2.2
            have hpW : p ∈ W := Finset.mem_sdiff.mpr ⟨hpP', hpX⟩
            simp only [PartialScope.latProjBlock, Finset.mem_union, Finset.mem_filter] at hqB ⊢
            rcases hqB with hqC | ⟨_, c', hc'C, hqc'⟩
            · exact Or.inr ⟨hpW, q, hqC, Relation.ReflTransGen.single ⟨hpW, hpq.2.2⟩⟩
            · exact Or.inr ⟨hpW, c', hc'C, Relation.ReflTransGen.head ⟨hpW, hpq.2.2⟩ hqc'⟩
        exact hlift w hpath (G.ancIn_subset _ _ hw)
  rw [hK_eq, hB_eq] at hd_r2
  have hC_eq : C = openIdx G X (S₁ ∪ S₂) S₂ := by
    rw [openIdx_eq_inter_of_pure_split hdisj h12]
    ext w; simp only [C, X₀, Finset.mem_inter, Finset.mem_union]; tauto
  rw [hC_eq] at hd_r2
  exact TCDerivable.canon_up (openIdx_subset X (S₁ ∪ S₂) S₂) hd_r2

end R4Redundant

/-! ### Part 2: Exact σ = 1 Normal Form on ALL Markovian DAGs -/

section NormalForm

variable {G : SemiMarkovianGraph V U}

/-- Shrink a `{p}`-derivable block `(X_B, P_B)` covering `openIdx G X A P_B` onto any ancestral
subset `A' ⊆ A` (with `X' ⊆ A' ∩ X` and `A' = G.ancIn A X'`). -/
lemma shrink_block_to_anc {𝒟 : Finset (Finset V × Finset V)} {X A X' A' X_B P_B : Finset V}
    (hA'_sub : A' ⊆ A) (hA'_anc : G.ancIn A X' = A') (hX'X : X' ⊆ X)
    (hB_der : TCDerivable G 𝒟 X_B P_B) (hXB_sub : X_B ⊆ P_B) (hPB_sub : P_B ⊆ A)
    (hopen : openIdx G X A P_B ⊆ X_B) :
    ∃ X_B' P_B', TCDerivable G 𝒟 X_B' P_B' ∧ X_B' ⊆ P_B' ∧
      P_B' = P_B ∩ A' ∧ openIdx G X' A' P_B' ⊆ X_B' := by
  set X_B' := X_B ∩ A'
  set P_B' := G.ancIn P_B X_B'
  have hXB'_sub : X_B' ⊆ X_B := Finset.inter_subset_left
  have hder' : TCDerivable G 𝒟 X_B' P_B' :=
    TCDerivable.canon_down (hXB'_sub.trans hXB_sub) (TCDerivable.r1 hXB_sub hXB'_sub hB_der)
  have hPB'_eq : P_B' = P_B ∩ A' := by
    apply Finset.Subset.antisymm
    · intro w hw
      refine Finset.mem_inter.mpr ⟨G.ancIn_subset _ _ hw, ?_⟩
      -- `A' = G.ancIn A X'` is ancestral in `A`, and `P_B ⊆ A`, `X_B' ⊆ A'`
      rcases G.mem_ancIn_iff.mp hw with ⟨y, hy, _, hpath⟩
      have hyA' : y ∈ A' := (Finset.mem_inter.mp (Finset.mem_inter.mp hy).1).2
      have hlift : ∀ a, Relation.ReflTransGen (G.dirIn P_B) a y → a ∈ A' := by
        intro a hp
        refine Relation.ReflTransGen.head_induction_on hp hyA' ?_
        intro p q hpq _ ih
        rw [← hA'_anc] at ih ⊢
        exact G.ancIn_closed (hPB_sub hpq.1) ih hpq.2.2
      exact hlift w hpath
    · intro w hw
      obtain ⟨hwPB, hwA'⟩ := Finset.mem_inter.mp hw
      rw [← hA'_anc] at hwA'
      rcases G.mem_ancIn_iff.mp hwA' with ⟨x, hx, _, hpath⟩
      have hxX' : x ∈ X' := (Finset.mem_inter.mp hx).1
      -- Follow the path from `w` to `x` inside `A` until leaving `P_B` or reaching `x`
      have hreach : ∀ a, Relation.ReflTransGen (G.dirIn A) a x → a ∈ P_B → a ∈ G.ancIn P_B X_B' := by
        intro a hp
        refine Relation.ReflTransGen.head_induction_on hp ?_ ?_
        · intro hxPB
          have hxXB : x ∈ X_B := hopen (Finset.mem_inter.mpr ⟨hxPB, Finset.mem_union_left _ (hX'X hxX')⟩)
          have hxA' : x ∈ A' := hA'_anc ▸ G.inter_subset_ancIn A X' hx
          exact G.subset_ancIn (hXB'_sub.trans hXB_sub) (Finset.mem_inter.mpr ⟨hxXB, hxA'⟩)
        · intro p q hpq hqx ih hpPB
          by_cases hqPB : q ∈ P_B
          · exact G.ancIn_closed hpPB (ih hqPB) hpq.2.2
          · have hpXB : p ∈ X_B := by
              apply hopen
              refine Finset.mem_inter.mpr ⟨hpPB, Finset.mem_union_right _ ?_⟩
              simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
              exact ⟨q, ⟨hpq.2.1, hqPB⟩, hpq.2.2⟩
            have hpA' : p ∈ A' := by
              rw [← hA'_anc]
              exact G.mem_ancIn_iff.mpr ⟨x, hx, hpq.1, Relation.ReflTransGen.head hpq hqx⟩
            exact G.subset_ancIn (hXB'_sub.trans hXB_sub) (Finset.mem_inter.mpr ⟨hpXB, hpA'⟩)
      exact hreach w hpath hwPB
  refine ⟨X_B', P_B', hder', G.subset_ancIn (hXB'_sub.trans hXB_sub), hPB'_eq, ?_⟩
  intro w hw
  rw [hPB'_eq] at hw
  simp only [openIdx, paSet, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_sdiff] at hw
  obtain ⟨⟨hwPB, hwA'⟩, hwX' | ⟨u, ⟨huA', huNot⟩, hdir⟩⟩ := hw
  · refine Finset.mem_inter.mpr ⟨hopen ?_, hwA'⟩
    exact Finset.mem_inter.mpr ⟨hwPB, Finset.mem_union_left _ (hX'X hwX')⟩
  · have huNotPB : u ∉ P_B := fun huPB => huNot ⟨huPB, huA'⟩
    refine Finset.mem_inter.mpr ⟨hopen ?_, hwA'⟩
    refine Finset.mem_inter.mpr ⟨hwPB, Finset.mem_union_right _ ?_⟩
    simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    exact ⟨u, ⟨hA'_sub huA', huNotPB⟩, hdir⟩

/-- **Exact σ = 1 Normal Form (All Markovian DAGs):**
From `{p} ∪ cptInputs {v}`, an atom `(X, P)` is TC-derivable iff either `v ∉ G.ancIn P (X ∩ P)`
or there is a block `(X_B, P_B)` derivable from `{p}` **alone** with `X_B ⊆ P_B`,
`v ∈ P_B ⊆ G.ancIn P (X ∩ P)`, and `openIdx G (X ∩ P) (G.ancIn P (X ∩ P)) P_B ⊆ X_B`. -/
theorem sigma_one_normal_form_mp [IsEmpty U] (v : V) (p : Finset V × Finset V) {X P : Finset V}
    (hd : TCDerivable G (insert p (cptInputs ({v} : Finset V))) X P) :
    v ∉ G.ancIn P (X ∩ P) ∨
    ∃ X_B P_B : Finset V, TCDerivable G ({p} : Finset _) X_B P_B ∧ X_B ⊆ P_B ∧
      v ∈ P_B ∧ P_B ⊆ G.ancIn P (X ∩ P) ∧
      openIdx G (X ∩ P) (G.ancIn P (X ∩ P)) P_B ⊆ X_B := by
  classical
  induction hd with
  | @input q hq hdisj =>
    rcases Finset.mem_insert.mp hq with rfl | hq
    · have hsub : q.1 ⊆ Finset.univ \ q.2 := fun w hw =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisj hw⟩
      rw [Finset.inter_eq_left.mpr hsub]
      by_cases hv : v ∈ G.ancIn (Finset.univ \ q.2) q.1
      · right
        refine ⟨q.1, G.ancIn (Finset.univ \ q.2) q.1,
          TCDerivable.canon_down hsub (TCDerivable.input (Finset.mem_singleton_self q) hdisj),
          G.subset_ancIn hsub, hv, Finset.Subset.rfl, ?_⟩
        intro w hw
        simp [openIdx, paSet] at hw
        exact hw.2
      · exact Or.inl hv
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
      have hwv : w ≠ v := by simpa using (Finset.mem_sdiff.mp hw).2
      left
      intro hv
      have hv_sub := G.ancIn_subset (Finset.univ \ (Finset.univ \ ({w} : Finset V))) _ hv
      have hvw : v = w := by simpa using hv_sub
      exact hwv hvw.symm
  | empty P =>
    left
    have hemp : G.ancIn P (∅ ∩ P) = ∅ := by
      apply Finset.Subset.antisymm _ (Finset.empty_subset _)
      intro w hw
      rcases G.mem_ancIn_iff.mp hw with ⟨y, hy, _, _⟩
      simp at hy
    rw [hemp]; simp
  | @canon_down X P hXP _ ih =>
    have h1 : X ∩ G.ancIn P X = X := Finset.inter_eq_left.mpr (G.subset_ancIn hXP)
    have h2 : X ∩ P = X := Finset.inter_eq_left.mpr hXP
    rw [h1, PGIDHorizon.ancIn_ancIn]
    rwa [h2] at ih
  | @canon_up X P hXP _ ih =>
    have h1 : X ∩ G.ancIn P X = X := Finset.inter_eq_left.mpr (G.subset_ancIn hXP)
    have h2 : X ∩ P = X := Finset.inter_eq_left.mpr hXP
    rw [h2]
    rwa [h1, PGIDHorizon.ancIn_ancIn] at ih
  | @r1 X P X' hXP hX'X _ ih =>
    have h2 : X ∩ P = X := Finset.inter_eq_left.mpr hXP
    have h2' : X' ∩ P = X' := Finset.inter_eq_left.mpr (hX'X.trans hXP)
    rw [h2] at ih
    rw [h2']
    by_cases hv : v ∈ G.ancIn P X'
    · have hvA : v ∈ G.ancIn P X := G.ancIn_mono_right P hX'X hv
      rcases ih with hnot | ⟨X_B, P_B, hder, hXBPB, hvPB, hPBA, hopen⟩
      · exact absurd hvA hnot
      · right
        have hA'sub : G.ancIn P X' ⊆ G.ancIn P X := G.ancIn_mono_right P hX'X
        have hA'anc : G.ancIn (G.ancIn P X) X' = G.ancIn P X' := by
          apply Finset.Subset.antisymm
          · exact ancIn_mono_left (G.ancIn_subset P X)
          · intro w hw
            rcases G.mem_ancIn_iff.mp hw with ⟨y, hy, _, hpath⟩
            have hyX : y ∈ X := hX'X (Finset.mem_inter.mp hy).1
            have hlift : ∀ a, Relation.ReflTransGen (G.dirIn P) a y →
                a ∈ G.ancIn P X ∧ Relation.ReflTransGen (G.dirIn (G.ancIn P X)) a y := by
              intro a hp
              refine Relation.ReflTransGen.head_induction_on hp ?_ ?_
              · exact ⟨G.subset_ancIn hXP hyX, Relation.ReflTransGen.refl⟩
              · intro a' b' hab _ ih'
                have ha' : a' ∈ G.ancIn P X := G.ancIn_closed hab.1 ih'.1 hab.2.2
                exact ⟨ha', Relation.ReflTransGen.head ⟨ha', ih'.1, hab.2.2⟩ ih'.2⟩
            obtain ⟨hwA, hpath'⟩ := hlift w hpath
            exact G.mem_ancIn_iff.mpr ⟨y, Finset.mem_inter.mpr
              ⟨(Finset.mem_inter.mp hy).1, G.subset_ancIn hXP hyX⟩, hwA, hpath'⟩
        obtain ⟨X_B', P_B', hder', hsub', hPB'eq, hopen'⟩ :=
          shrink_block_to_anc hA'sub hA'anc hX'X hder hXBPB hPBA hopen
        exact ⟨X_B', P_B', hder', hsub', hPB'eq ▸ Finset.mem_inter.mpr ⟨hvPB, hv⟩,
          hPB'eq ▸ Finset.inter_subset_right, hopen'⟩
    · exact Or.inl hv
  | @r2 X P C hXP hanc _ ih =>
    set W := P \ X
    set K := PGIDHorizon.latProjCCompOfSet G W X C
    set B := PartialScope.latProjBlock G W K
    have hKB : K ⊆ B := PGIDHorizon.subset_latProjBlock G W K
    have hK_sub_X : K ⊆ X := by
      have hstep : ∀ A, A ⊆ X → PGIDHorizon.latProjCCompStep G W X A ⊆ X := by
        intro A hA y hy
        simp only [PGIDHorizon.latProjCCompStep, Finset.mem_union, Finset.mem_filter] at hy
        rcases hy with hyA | ⟨hyX, _⟩
        · exact hA hyA
        · exact hyX
      have hiter : ∀ k, (PGIDHorizon.latProjCCompStep G W X)^[k] (C ∩ X) ⊆ X := by
        intro k
        induction k with
        | zero => exact Finset.inter_subset_right
        | succ k ihk => rw [Function.iterate_succ_apply']; exact hstep _ ihk
      exact hiter (Fintype.card V)
    have hB_sub_P : B ⊆ P := by
      intro w hw
      simp only [B, PartialScope.latProjBlock, Finset.mem_union, Finset.mem_filter] at hw
      rcases hw with hwK | ⟨hwW, _⟩
      · exact hXP (hK_sub_X hwK)
      · exact (Finset.mem_sdiff.mp hwW).1
    have hancB : G.ancIn B (K ∩ B) = B := by
      rw [Finset.inter_eq_left.mpr hKB]
      exact PGIDHorizon.ancIn_latProjBlock_eq_self G W K
    rw [Finset.inter_eq_left.mpr hKB, PGIDHorizon.ancIn_latProjBlock_eq_self]
    rw [Finset.inter_eq_left.mpr hXP, hanc] at ih
    by_cases hvB : v ∈ B
    · have hvP : v ∈ P := hB_sub_P hvB
      rcases ih with hnot | ⟨X_B, P_B, hder, hXBPB, hvPB, hPBP, hopen⟩
      · exact absurd hvP hnot
      · right
        -- Split `P_B` into `S₁ := P_B \ B` and `S₂ := P_B ∩ B`, and apply `r4_redundant`!
        set S₁ := P_B \ B
        set S₂ := P_B ∩ B
        have hS12_disj : Disjoint S₁ S₂ := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          exact (Finset.mem_sdiff.mp hw1).2 (Finset.mem_inter.mp hw2).2
        have hS12_union : S₁ ∪ S₂ = P_B := Finset.sdiff_union_inter P_B B
        have hS12_lat : NoCrossLatent G S₁ S₂ := fun u => isEmptyElim u
        -- No edge from `S₁` into `S₂` starts outside `X_B`
        have h21 : ∀ b ∈ S₂, ∀ a ∈ S₁, G.dir a b → a ∈ X_B := by
          intro b hb a ha hdir
          have haPB : a ∈ P_B := (Finset.mem_sdiff.mp ha).1
          have haNotB : a ∉ B := (Finset.mem_sdiff.mp ha).2
          have hbB : b ∈ B := (Finset.mem_inter.mp hb).2
          by_cases haX : a ∈ X
          · exact hopen (Finset.mem_inter.mpr ⟨haPB, Finset.mem_union_left _ haX⟩)
          · exfalso
            have haW : a ∈ W := Finset.mem_sdiff.mpr ⟨hPBP haPB, haX⟩
            apply haNotB
            simp only [B, PartialScope.latProjBlock, Finset.mem_union, Finset.mem_filter] at hbB ⊢
            rcases hbB with hbK | ⟨_, c, hcK, hbc⟩
            · exact Or.inr ⟨haW, b, hbK, Relation.ReflTransGen.single ⟨haW, hdir⟩⟩
            · exact Or.inr ⟨haW, c, hcK, Relation.ReflTransGen.head ⟨haW, hdir⟩ hbc⟩
        -- No edge from `S₂` into `S₁` starts outside `X_B`
        have h12 : ∀ b ∈ S₁, ∀ a ∈ S₂, G.dir a b → a ∈ X_B := by
          intro b hb a ha hdir
          have haPB : a ∈ P_B := (Finset.mem_inter.mp ha).1
          have haB : a ∈ B := (Finset.mem_inter.mp ha).2
          have hbPB : b ∈ P_B := (Finset.mem_sdiff.mp hb).1
          have hbNotB : b ∉ B := (Finset.mem_sdiff.mp hb).2
          by_cases haX : a ∈ X
          · exact hopen (Finset.mem_inter.mpr ⟨haPB, Finset.mem_union_left _ haX⟩)
          · exfalso
            have haW : a ∈ W := Finset.mem_sdiff.mpr ⟨hPBP haPB, haX⟩
            -- `a ∈ W ∩ B`, so `∃ c₁ ∈ K, reachVia G W a c₁`
            have hc1 : ∃ c₁ ∈ K, PartialScope.reachVia G W a c₁ := by
              simp only [B, PartialScope.latProjBlock, Finset.mem_union, Finset.mem_filter] at haB
              rcases haB with haK | ⟨_, c₁, hc₁, hac₁⟩
              · exact absurd (hK_sub_X haK) haX
              · exact ⟨c₁, hc₁, hac₁⟩
            obtain ⟨c₁, hc₁K, hac₁⟩ := hc1
            -- `b ∈ P = G.ancIn P X`, so `∃ c₂ ∈ X, reachVia G W b c₂`
            have hbP : b ∈ G.ancIn P X := hanc.symm ▸ hPBP hbPB
            rcases G.mem_ancIn_iff.mp hbP with ⟨x_end, hx_end, _, hpath⟩
            have hfirst : ∀ z, Relation.ReflTransGen (G.dirIn P) z x_end →
                ∃ c₂ ∈ X, PartialScope.reachVia G W z c₂ := by
              intro z hp
              refine Relation.ReflTransGen.head_induction_on hp
                ⟨x_end, (Finset.mem_inter.mp hx_end).1, Relation.ReflTransGen.refl⟩ ?_
              intro p' q' hpq _ ihz
              by_cases hp'X : p' ∈ X
              · exact ⟨p', hp'X, Relation.ReflTransGen.refl⟩
              · obtain ⟨c₂, hc₂X, hqc₂⟩ := ihz
                exact ⟨c₂, hc₂X, Relation.ReflTransGen.head
                  ⟨Finset.mem_sdiff.mpr ⟨hpq.1, hp'X⟩, hpq.2.2⟩ hqc₂⟩
            obtain ⟨c₂, hc₂X, hbc₂⟩ := hfirst b hpath
            -- `c₂` cannot be in `K`, otherwise `b ∈ B`!
            have hc₂NotK : c₂ ∉ K := by
              intro hc₂K
              apply hbNotB
              by_cases hbX : b ∈ X
              · rcases Relation.ReflTransGen.cases_head hbc₂ with rfl | ⟨_, hr, _⟩
                · exact hKB hc₂K
                · exact absurd hbX (Finset.mem_sdiff.mp hr.1).2
              · have hbW : b ∈ W := Finset.mem_sdiff.mpr ⟨hPBP hbPB, hbX⟩
                simp only [B, PartialScope.latProjBlock, Finset.mem_union, Finset.mem_filter]
                exact Or.inr ⟨hbW, c₂, hc₂K, hbc₂⟩
            have hne : c₁ ≠ c₂ := fun e => hc₂NotK (e ▸ hc₁K)
            have hbi : PartialScope.latProjBi G W c₁ c₂ :=
              ⟨hne, Or.inl ⟨a, haW, hac₁, Relation.ReflTransGen.head ⟨haW, hdir⟩ hbc₂⟩⟩
            -- `K = latProjCCompOfSet G W X C` is closed under `latProjBi G W`!
            have hfix : PGIDHorizon.latProjCCompStep G W X K = K := by
              -- `latProjCCompStep` stabilizes after `card V` iterations
              have hinc : ∀ A, A ⊆ PGIDHorizon.latProjCCompStep G W X A :=
                PGIDHorizon.subset_latProjCCompStep G W X
              have hmono : ∀ ⦃A₁ A₂⦄, A₁ ⊆ A₂ →
                  PGIDHorizon.latProjCCompStep G W X A₁ ⊆ PGIDHorizon.latProjCCompStep G W X A₂ := by
                intro A₁ A₂ hsub y hy
                simp only [PGIDHorizon.latProjCCompStep, Finset.mem_union, Finset.mem_filter] at hy ⊢
                rcases hy with hy | ⟨hyX, z, hz, hb⟩
                · exact Or.inl (hsub hy)
                · exact Or.inr ⟨hyX, z, hsub hz, hb⟩
              -- Direct stabilization proof by cardinality
              by_contra hneq
              have hlt : ∀ k ≤ Fintype.card V,
                  ((PGIDHorizon.latProjCCompStep G W X)^[k] (C ∩ X)).card <
                  ((PGIDHorizon.latProjCCompStep G W X)^[k + 1] (C ∩ X)).card := by
                intro k hk
                apply Finset.card_lt_card
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨by rw [Function.iterate_succ_apply']; exact hinc _, ?_⟩
                intro heq
                apply hneq
                have hiter : ∀ m, (PGIDHorizon.latProjCCompStep G W X)^[k + m] (C ∩ X) =
                    (PGIDHorizon.latProjCCompStep G W X)^[k] (C ∩ X) := by
                  intro m; induction m with
                  | zero => simp
                  | succ m ihm =>
                    rw [← Nat.add_assoc, Function.iterate_succ_apply', ihm]
                    rw [Function.iterate_succ_apply'] at heq
                    exact heq.symm
                have hc : Fintype.card V = k + (Fintype.card V - k) := (Nat.add_sub_cancel' hk).symm
                change PGIDHorizon.latProjCCompStep G W X
                  ((PGIDHorizon.latProjCCompStep G W X)^[Fintype.card V] (C ∩ X)) =
                  (PGIDHorizon.latProjCCompStep G W X)^[Fintype.card V] (C ∩ X)
                rw [hc, hiter]
                rw [Function.iterate_succ_apply'] at heq
                exact heq.symm
              have hgrow : ∀ k ≤ Fintype.card V + 1,
                  k ≤ ((PGIDHorizon.latProjCCompStep G W X)^[k] (C ∩ X)).card := by
                intro k hk; induction k with
                | zero => exact Nat.zero_le _
                | succ k ihk =>
                  have := ihk (by omega)
                  have := hlt k (by omega)
                  omega
              have h1 := hgrow (Fintype.card V + 1) le_rfl
              have h2 := Finset.card_le_univ ((PGIDHorizon.latProjCCompStep G W X)^[Fintype.card V + 1] (C ∩ X))
              omega
            have hc₂K : c₂ ∈ K := by
              rw [← hfix]
              simp only [PGIDHorizon.latProjCCompStep, Finset.mem_union, Finset.mem_filter]
              exact Or.inr ⟨hc₂X, c₁, hc₁K, (PGIDHorizon.latProjBiB_eq_true_iff G W c₁ c₂).mpr hbi⟩
            exact hc₂NotK hc₂K
        have hd_S2 : TCDerivable G ({p} : Finset _) (openIdx G X_B (S₁ ∪ S₂) S₂) S₂ :=
          r4_redundant hS12_disj hS12_lat h12 h21 (hS12_union.symm ▸ hder)
        rw [openIdx_eq_inter_of_pure_split hS12_disj h12] at hd_S2
        refine ⟨X_B ∩ S₂, S₂, hd_S2, Finset.inter_subset_right,
          Finset.mem_inter.mpr ⟨hvPB, hvB⟩, Finset.inter_subset_right, ?_⟩
        intro w hw
        simp only [openIdx, paSet, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_sdiff] at hw
        obtain ⟨hwS2, hwK | ⟨u, ⟨huB, huNotS2⟩, hdir⟩⟩ := hw
        · refine Finset.mem_inter.mpr ⟨hopen ?_, hwS2⟩
          exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwS2).1, Finset.mem_union_left _ (hK_sub_X hwK)⟩
        · have huNotPB : u ∉ P_B := fun huPB => huNotS2 (Finset.mem_inter.mpr ⟨huPB, huB⟩)
          refine Finset.mem_inter.mpr ⟨hopen ?_, hwS2⟩
          refine Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwS2).1, Finset.mem_union_right _ ?_⟩
          simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
          exact ⟨u, ⟨hB_sub_P huB, huNotPB⟩, hdir⟩
    · exact Or.inl hvB
  | @r4 X S₁ S₂ hdisj hlat h12 h21 _ _ ihP _ =>
    set P := S₁ ∪ S₂
    set X₂ := openIdx G X P S₂
    have hX₂_eq : X₂ = X ∩ S₂ := openIdx_eq_inter_of_pure_split hdisj h12
    have hX₂_sub : X₂ ⊆ S₂ := openIdx_subset X P S₂
    rw [Finset.inter_eq_left.mpr hX₂_sub]
    by_cases hv : v ∈ G.ancIn S₂ X₂
    · have hA2_sub : G.ancIn S₂ X₂ ⊆ G.ancIn P (X ∩ P) := by
        have h1 : G.ancIn S₂ X₂ ⊆ G.ancIn P X₂ := ancIn_mono_left Finset.subset_union_right
        have h2 : X₂ ⊆ X ∩ P := by
          rw [hX₂_eq]; intro w hw
          exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
            Finset.mem_union_right _ (Finset.mem_inter.mp hw).2⟩
        exact h1.trans (G.ancIn_mono_right P h2)
      rcases ihP with hnot | ⟨X_B, P_B, hder, hXBPB, hvPB, hPBA, hopen⟩
      · exact absurd (hA2_sub hv) hnot
      · right
        set Q₁ := P_B \ S₂
        set Q₂ := P_B ∩ S₂
        have hQ_disj : Disjoint Q₁ Q₂ := by
          rw [Finset.disjoint_left]; intro w h1 h2
          exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
        have hQ_union : Q₁ ∪ Q₂ = P_B := Finset.sdiff_union_inter P_B S₂
        have hPB_P : P_B ⊆ P := hPBA.trans (G.ancIn_subset _ _)
        have hQ12 : ∀ b ∈ Q₁, ∀ a ∈ Q₂, G.dir a b → a ∈ X_B := by
          intro b hb a ha hdir
          have hb1 : b ∈ S₁ := by
            rcases Finset.mem_union.mp (hPB_P (Finset.mem_sdiff.mp hb).1) with h | h
            · exact h
            · exact absurd h (Finset.mem_sdiff.mp hb).2
          have haX : a ∈ X := h12 b hb1 a (Finset.mem_inter.mp ha).2 hdir
          exact hopen (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha).1,
            Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨haX, Finset.mem_union_right _ (Finset.mem_inter.mp ha).2⟩)⟩)
        have hQ21 : ∀ b ∈ Q₂, ∀ a ∈ Q₁, G.dir a b → a ∈ X_B := by
          intro b hb a ha hdir
          have ha1 : a ∈ S₁ := by
            rcases Finset.mem_union.mp (hPB_P (Finset.mem_sdiff.mp ha).1) with h | h
            · exact h
            · exact absurd h (Finset.mem_sdiff.mp ha).2
          have haX : a ∈ X := h21 b (Finset.mem_inter.mp hb).2 a ha1 hdir
          exact hopen (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp ha).1,
            Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨haX, Finset.mem_union_left _ ha1⟩)⟩)
        have hd_Q2 : TCDerivable G ({p} : Finset _) (openIdx G X_B (Q₁ ∪ Q₂) Q₂) Q₂ :=
          r4_redundant hQ_disj (fun u => isEmptyElim u) hQ12 hQ21 (hQ_union.symm ▸ hder)
        rw [openIdx_eq_inter_of_pure_split hQ_disj hQ12] at hd_Q2
        set A₂ := G.ancIn S₂ X₂
        set X_B' := (X_B ∩ Q₂) ∩ A₂
        set P_B' := G.ancIn Q₂ X_B'
        have hXB'_sub_Q2 : X_B' ⊆ Q₂ := Finset.inter_subset_left.trans Finset.inter_subset_right
        have hder' : TCDerivable G ({p} : Finset _) X_B' P_B' :=
          TCDerivable.canon_down hXB'_sub_Q2
            (TCDerivable.r1 Finset.inter_subset_right Finset.inter_subset_left hd_Q2)
        have hPB'_eq : P_B' = Q₂ ∩ A₂ := by
          apply Finset.Subset.antisymm
          · intro w hw
            refine Finset.mem_inter.mpr ⟨G.ancIn_subset _ _ hw, ?_⟩
            rcases G.mem_ancIn_iff.mp hw with ⟨y, hy, _, hpath⟩
            have hyA2 : y ∈ A₂ := (Finset.mem_inter.mp (Finset.mem_inter.mp hy).1).2
            have hlift : ∀ a, Relation.ReflTransGen (G.dirIn Q₂) a y → a ∈ A₂ := by
              intro a hp
              refine Relation.ReflTransGen.head_induction_on hp hyA2 ?_
              intro p' q' hpq _ ih'
              exact G.ancIn_closed (Finset.mem_inter.mp hpq.1).2 ih' hpq.2.2
            exact hlift w hpath
          · intro w hw
            obtain ⟨hwQ2, hwA2⟩ := Finset.mem_inter.mp hw
            rcases G.mem_ancIn_iff.mp hwA2 with ⟨x, hx, _, hpath⟩
            have hxX2 : x ∈ X₂ := (Finset.mem_inter.mp hx).1
            have hreach : ∀ a, Relation.ReflTransGen (G.dirIn S₂) a x → a ∈ Q₂ → a ∈ P_B' := by
              intro a hp
              refine Relation.ReflTransGen.head_induction_on hp ?_ ?_
              · intro hxQ2
                have hxXB : x ∈ X_B := by
                  apply hopen
                  rw [hX₂_eq] at hxX2
                  obtain ⟨hxX, hxS2⟩ := Finset.mem_inter.mp hxX2
                  exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxQ2).1,
                    Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxX, Finset.mem_union_right _ hxS2⟩)⟩
                have hxA2 : x ∈ A₂ := G.inter_subset_ancIn S₂ X₂ hx
                exact G.subset_ancIn hXB'_sub_Q2
                  (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hxXB, hxQ2⟩, hxA2⟩)
              · intro p' q' hpq hqx iha hp'Q2
                by_cases hq'Q2 : q' ∈ Q₂
                · exact G.ancIn_closed hp'Q2 (iha hq'Q2) hpq.2.2
                · have hp'A2 : p' ∈ A₂ := G.mem_ancIn_iff.mpr
                    ⟨x, hx, hpq.1, Relation.ReflTransGen.head hpq hqx⟩
                  have hq'A2 : q' ∈ A₂ := G.mem_ancIn_iff.mpr ⟨x, hx, hpq.2.1, hqx⟩
                  have hq'NotPB : q' ∉ P_B := fun h => hq'Q2 (Finset.mem_inter.mpr ⟨h, hpq.2.1⟩)
                  have hp'XB : p' ∈ X_B := by
                    apply hopen
                    refine Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hp'Q2).1, Finset.mem_union_right _ ?_⟩
                    simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
                    exact ⟨q', ⟨hA2_sub hq'A2, hq'NotPB⟩, hpq.2.2⟩
                  exact G.subset_ancIn hXB'_sub_Q2
                    (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hp'XB, hp'Q2⟩, hp'A2⟩)
            exact hreach w hpath hwQ2
        refine ⟨X_B', P_B', hder', G.subset_ancIn hXB'_sub_Q2,
          hPB'_eq ▸ Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvPB, G.ancIn_subset _ _ hv⟩, hv⟩,
          hPB'_eq ▸ Finset.inter_subset_right, ?_⟩
        intro w hw
        rw [hPB'_eq] at hw
        simp only [openIdx, paSet, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_sdiff] at hw
        obtain ⟨⟨hwQ2, hwA2⟩, hwX2 | ⟨u, ⟨huA2, huNot⟩, hdir⟩⟩ := hw
        · refine Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hopen ?_, hwQ2⟩, hwA2⟩
          rw [hX₂_eq] at hwX2
          obtain ⟨hwX, hwS2⟩ := Finset.mem_inter.mp hwX2
          exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwQ2).1,
            Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwX, Finset.mem_union_right _ hwS2⟩)⟩
        · have huNotPB : u ∉ P_B := fun huPB =>
            huNot ⟨Finset.mem_inter.mpr ⟨huPB, G.ancIn_subset _ _ huA2⟩, huA2⟩
          refine Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hopen ?_, hwQ2⟩, hwA2⟩
          refine Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwQ2).1, Finset.mem_union_right _ ?_⟩
          simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
          exact ⟨u, ⟨hA2_sub huA2, huNotPB⟩, hdir⟩
    · exact Or.inl hv
  | @r3 A Mid L X hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
    set P := A ∪ Mid ∪ L
    set A_P := G.ancIn P (X ∩ P)
    by_cases hv : v ∈ A_P
    · have hvP : v ∈ P := G.ancIn_subset _ _ hv
      -- Helper: given a subset `T₀ ⊆ P` with `v ∈ T₀` and `ih` on `(openIdx G X P T₀, T₀)`
      have from_sub : ∀ T₀ : Finset V, T₀ ⊆ P → v ∈ T₀ →
          (v ∉ G.ancIn T₀ (openIdx G X P T₀ ∩ T₀) ∨
            ∃ X_B P_B : Finset V, TCDerivable G ({p} : Finset _) X_B P_B ∧ X_B ⊆ P_B ∧
              v ∈ P_B ∧ P_B ⊆ G.ancIn T₀ (openIdx G X P T₀ ∩ T₀) ∧
              openIdx G (openIdx G X P T₀ ∩ T₀) (G.ancIn T₀ (openIdx G X P T₀ ∩ T₀)) P_B ⊆ X_B) →
          ∃ X_B P_B : Finset V, TCDerivable G ({p} : Finset _) X_B P_B ∧ X_B ⊆ P_B ∧
            v ∈ P_B ∧ P_B ⊆ A_P ∧ openIdx G (X ∩ P) A_P P_B ⊆ X_B := by
        intro T₀ hT₀P hvT₀ ihT
        rw [Finset.inter_eq_left.mpr (openIdx_subset X P T₀)] at ihT
        set O₀ := openIdx G X P T₀
        set A₀ := G.ancIn T₀ O₀
        -- Show every `u ∈ T₀ ∩ A_P` belongs to `A₀`!
        have hT0A_sub : ∀ u, u ∈ T₀ → u ∈ A_P → u ∈ A₀ := by
          intro u huT0 huAP
          rcases G.mem_ancIn_iff.mp huAP with ⟨x, hx, _, hpath⟩
          have hxXP : x ∈ X ∩ P := (Finset.mem_inter.mp hx).1
          have hreach : ∀ a, Relation.ReflTransGen (G.dirIn P) a x → a ∈ T₀ → a ∈ A₀ := by
            intro a hp
            refine Relation.ReflTransGen.head_induction_on hp ?_ ?_
            · intro hxT0
              exact G.subset_ancIn (openIdx_subset X P T₀)
                (Finset.mem_inter.mpr ⟨hxT0, Finset.mem_union_left _ (Finset.mem_inter.mp hxXP).1⟩)
            · intro p' q' hpq _ iha hp'T0
              by_cases hq'T0 : q' ∈ T₀
              · exact G.ancIn_closed hp'T0 (iha hq'T0) hpq.2.2
              · have hp'O0 : p' ∈ O₀ := by
                  refine Finset.mem_inter.mpr ⟨hp'T0, Finset.mem_union_right _ ?_⟩
                  simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
                  exact ⟨q', ⟨hpq.2.1, hq'T0⟩, hpq.2.2⟩
                exact G.subset_ancIn (openIdx_subset X P T₀) hp'O0
          exact hreach u hpath huT0
        have hvA0 : v ∈ A₀ := hT0A_sub v hvT₀ hv
        rcases ihT with hnot | ⟨X_B, P_B, hder, hXBPB, hvPB, hPBA0, hopen⟩
        · exact absurd hvA0 hnot
        · set X_B' := X_B ∩ A_P
          set P_B' := G.ancIn P_B X_B'
          have hder' : TCDerivable G ({p} : Finset _) X_B' P_B' :=
            TCDerivable.canon_down (Finset.inter_subset_left.trans hXBPB)
              (TCDerivable.r1 hXBPB Finset.inter_subset_left hder)
          have hPB_T0 : P_B ⊆ T₀ := hPBA0.trans (G.ancIn_subset _ _)
          have hPB_P : P_B ⊆ P := hPB_T0.trans hT₀P
          have hPB'_eq : P_B' = P_B ∩ A_P := by
            apply Finset.Subset.antisymm
            · intro w hw
              refine Finset.mem_inter.mpr ⟨G.ancIn_subset _ _ hw, ?_⟩
              rcases G.mem_ancIn_iff.mp hw with ⟨y, hy, _, hpath⟩
              have hyAP : y ∈ A_P := (Finset.mem_inter.mp (Finset.mem_inter.mp hy).1).2
              have hlift : ∀ a, Relation.ReflTransGen (G.dirIn P_B) a y → a ∈ A_P := by
                intro a hp
                refine Relation.ReflTransGen.head_induction_on hp hyAP ?_
                intro p' q' hpq _ ih'
                exact G.ancIn_closed (hPB_P hpq.1) ih' hpq.2.2
              exact hlift w hpath
            · intro w hw
              obtain ⟨hwPB, hwAP⟩ := Finset.mem_inter.mp hw
              rcases G.mem_ancIn_iff.mp hwAP with ⟨x, hx, _, hpath⟩
              have hxXP : x ∈ X ∩ P := (Finset.mem_inter.mp hx).1
              have hreach : ∀ a, Relation.ReflTransGen (G.dirIn P) a x → a ∈ P_B → a ∈ P_B' := by
                intro a hp
                refine Relation.ReflTransGen.head_induction_on hp ?_ ?_
                · intro hxPB
                  have hxO0 : x ∈ O₀ := Finset.mem_inter.mpr
                    ⟨hPB_T0 hxPB, Finset.mem_union_left _ (Finset.mem_inter.mp hxXP).1⟩
                  have hxXB : x ∈ X_B := hopen (Finset.mem_inter.mpr ⟨hxPB, Finset.mem_union_left _ hxO0⟩)
                  have hxAP : x ∈ A_P := G.inter_subset_ancIn P (X ∩ P) hx
                  exact G.subset_ancIn (Finset.inter_subset_left.trans hXBPB)
                    (Finset.mem_inter.mpr ⟨hxXB, hxAP⟩)
                · intro p' q' hpq hqx iha hp'PB
                  by_cases hq'PB : q' ∈ P_B
                  · exact G.ancIn_closed hp'PB (iha hq'PB) hpq.2.2
                  · have hp'AP : p' ∈ A_P := G.mem_ancIn_iff.mpr
                      ⟨x, hx, hpq.1, Relation.ReflTransGen.head hpq hqx⟩
                    have hq'AP : q' ∈ A_P := G.mem_ancIn_iff.mpr ⟨x, hx, hpq.2.1, hqx⟩
                    have hp'XB : p' ∈ X_B := by
                      apply hopen
                      by_cases hq'T0 : q' ∈ T₀
                      · refine Finset.mem_inter.mpr ⟨hp'PB, Finset.mem_union_right _ ?_⟩
                        simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and,
                          Finset.mem_sdiff]
                        exact ⟨q', ⟨hT0A_sub q' hq'T0 hq'AP, hq'PB⟩, hpq.2.2⟩
                      · have hp'O0 : p' ∈ O₀ := by
                          refine Finset.mem_inter.mpr ⟨hPB_T0 hp'PB, Finset.mem_union_right _ ?_⟩
                          simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and,
                            Finset.mem_sdiff]
                          exact ⟨q', ⟨hpq.2.1, hq'T0⟩, hpq.2.2⟩
                        exact Finset.mem_inter.mpr ⟨hp'PB, Finset.mem_union_left _ hp'O0⟩
                    exact G.subset_ancIn (Finset.inter_subset_left.trans hXBPB)
                      (Finset.mem_inter.mpr ⟨hp'XB, hp'AP⟩)
              exact hreach w hpath hwPB
          refine ⟨X_B', P_B', hder', G.subset_ancIn (Finset.inter_subset_left.trans hXBPB),
            hPB'_eq ▸ Finset.mem_inter.mpr ⟨hvPB, hv⟩,
            hPB'_eq ▸ Finset.inter_subset_right, ?_⟩
          intro w hw
          rw [hPB'_eq] at hw
          simp only [openIdx, paSet, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_sdiff] at hw
          obtain ⟨⟨hwPB, hwAP⟩, ⟨hwX, _⟩ | ⟨u, ⟨huAP, huNot⟩, hdir⟩⟩ := hw
          · refine Finset.mem_inter.mpr ⟨hopen ?_, hwAP⟩
            exact Finset.mem_inter.mpr ⟨hwPB, Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨hPB_T0 hwPB, Finset.mem_union_left _ hwX⟩)⟩
          · have huNotPB : u ∉ P_B := fun huPB => huNot ⟨huPB, huAP⟩
            refine Finset.mem_inter.mpr ⟨hopen ?_, hwAP⟩
            by_cases huT0 : u ∈ T₀
            · refine Finset.mem_inter.mpr ⟨hwPB, Finset.mem_union_right _ ?_⟩
              simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
              exact ⟨u, ⟨hT0A_sub u huT0 huAP, huNotPB⟩, hdir⟩
            · refine Finset.mem_inter.mpr ⟨hwPB, Finset.mem_union_left _
                (Finset.mem_inter.mpr ⟨hPB_T0 hwPB, Finset.mem_union_right _ ?_⟩)⟩
              simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
              exact ⟨u, ⟨G.ancIn_subset _ _ huAP, huT0⟩, hdir⟩
      right
      rcases Finset.mem_union.mp hvP with hvAM | hvL
      · exact from_sub (A ∪ Mid) Finset.subset_union_left hvAM ih1
      · exact from_sub (Mid ∪ L) (fun w hw => by
          rcases Finset.mem_union.mp hw with h | h
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
          · exact Finset.mem_union_right _ h) (Finset.mem_union_right _ hvL) ih2
    · exact Or.inl hv
  | @hg ι _ _ S X 𝒥 hP _ hpath ih =>
    set P := Finset.univ.biUnion S
    set A_P := G.ancIn P (X ∩ P)
    by_cases hv : v ∈ A_P
    · have hvP : v ∈ P := G.ancIn_subset _ _ hv
      obtain ⟨i₀, _, hvi₀⟩ := Finset.mem_biUnion.mp hvP
      obtain ⟨J₀, hJ₀, hi₀J₀⟩ := exists_move_mem_of_flip_path hpath (i₀ := i₀) (by decide)
      set T₀ := J₀.biUnion S
      have hT₀P : T₀ ⊆ P := Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J₀)
      have hvT₀ : v ∈ T₀ := Finset.mem_biUnion.mpr ⟨i₀, hi₀J₀, hvi₀⟩
      have ihT := ih J₀ hJ₀
      rw [Finset.inter_eq_left.mpr (openIdx_subset X P T₀)] at ihT
      set O₀ := openIdx G X P T₀
      set A₀ := G.ancIn T₀ O₀
      have hT0A_sub : ∀ u, u ∈ T₀ → u ∈ A_P → u ∈ A₀ := by
        intro u huT0 huAP
        rcases G.mem_ancIn_iff.mp huAP with ⟨x, hx, _, hpath'⟩
        have hxXP : x ∈ X ∩ P := (Finset.mem_inter.mp hx).1
        have hreach : ∀ a, Relation.ReflTransGen (G.dirIn P) a x → a ∈ T₀ → a ∈ A₀ := by
          intro a hp
          refine Relation.ReflTransGen.head_induction_on hp ?_ ?_
          · intro hxT0
            exact G.subset_ancIn (openIdx_subset X P T₀)
              (Finset.mem_inter.mpr ⟨hxT0, Finset.mem_union_left _ (Finset.mem_inter.mp hxXP).1⟩)
          · intro p' q' hpq _ iha hp'T0
            by_cases hq'T0 : q' ∈ T₀
            · exact G.ancIn_closed hp'T0 (iha hq'T0) hpq.2.2
            · have hp'O0 : p' ∈ O₀ := by
                refine Finset.mem_inter.mpr ⟨hp'T0, Finset.mem_union_right _ ?_⟩
                simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
                exact ⟨q', ⟨hpq.2.1, hq'T0⟩, hpq.2.2⟩
              exact G.subset_ancIn (openIdx_subset X P T₀) hp'O0
        exact hreach u hpath' huT0
      have hvA0 : v ∈ A₀ := hT0A_sub v hvT₀ hv
      rcases ihT with hnot | ⟨X_B, P_B, hder, hXBPB, hvPB, hPBA0, hopen⟩
      · exact absurd hvA0 hnot
      · right
        set X_B' := X_B ∩ A_P
        set P_B' := G.ancIn P_B X_B'
        have hder' : TCDerivable G ({p} : Finset _) X_B' P_B' :=
          TCDerivable.canon_down (Finset.inter_subset_left.trans hXBPB)
            (TCDerivable.r1 hXBPB Finset.inter_subset_left hder)
        have hPB_T0 : P_B ⊆ T₀ := hPBA0.trans (G.ancIn_subset _ _)
        have hPB_P : P_B ⊆ P := hPB_T0.trans hT₀P
        have hPB'_eq : P_B' = P_B ∩ A_P := by
          apply Finset.Subset.antisymm
          · intro w hw
            refine Finset.mem_inter.mpr ⟨G.ancIn_subset _ _ hw, ?_⟩
            rcases G.mem_ancIn_iff.mp hw with ⟨y, hy, _, hpath'⟩
            have hyAP : y ∈ A_P := (Finset.mem_inter.mp (Finset.mem_inter.mp hy).1).2
            have hlift : ∀ a, Relation.ReflTransGen (G.dirIn P_B) a y → a ∈ A_P := by
              intro a hp
              refine Relation.ReflTransGen.head_induction_on hp hyAP ?_
              intro p' q' hpq _ ih'
              exact G.ancIn_closed (hPB_P hpq.1) ih' hpq.2.2
            exact hlift w hpath'
          · intro w hw
            obtain ⟨hwPB, hwAP⟩ := Finset.mem_inter.mp hw
            rcases G.mem_ancIn_iff.mp hwAP with ⟨x, hx, _, hpath'⟩
            have hxXP : x ∈ X ∩ P := (Finset.mem_inter.mp hx).1
            have hreach : ∀ a, Relation.ReflTransGen (G.dirIn P) a x → a ∈ P_B → a ∈ P_B' := by
              intro a hp
              refine Relation.ReflTransGen.head_induction_on hp ?_ ?_
              · intro hxPB
                have hxO0 : x ∈ O₀ := Finset.mem_inter.mpr
                  ⟨hPB_T0 hxPB, Finset.mem_union_left _ (Finset.mem_inter.mp hxXP).1⟩
                have hxXB : x ∈ X_B := hopen (Finset.mem_inter.mpr ⟨hxPB, Finset.mem_union_left _ hxO0⟩)
                have hxAP : x ∈ A_P := G.inter_subset_ancIn P (X ∩ P) hx
                exact G.subset_ancIn (Finset.inter_subset_left.trans hXBPB)
                  (Finset.mem_inter.mpr ⟨hxXB, hxAP⟩)
              · intro p' q' hpq hqx iha hp'PB
                by_cases hq'PB : q' ∈ P_B
                · exact G.ancIn_closed hp'PB (iha hq'PB) hpq.2.2
                · have hp'AP : p' ∈ A_P := G.mem_ancIn_iff.mpr
                    ⟨x, hx, hpq.1, Relation.ReflTransGen.head hpq hqx⟩
                  have hq'AP : q' ∈ A_P := G.mem_ancIn_iff.mpr ⟨x, hx, hpq.2.1, hqx⟩
                  have hp'XB : p' ∈ X_B := by
                    apply hopen
                    by_cases hq'T0 : q' ∈ T₀
                    · refine Finset.mem_inter.mpr ⟨hp'PB, Finset.mem_union_right _ ?_⟩
                      simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and,
                        Finset.mem_sdiff]
                      exact ⟨q', ⟨hT0A_sub q' hq'T0 hq'AP, hq'PB⟩, hpq.2.2⟩
                    · have hp'O0 : p' ∈ O₀ := by
                        refine Finset.mem_inter.mpr ⟨hPB_T0 hp'PB, Finset.mem_union_right _ ?_⟩
                        simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and,
                          Finset.mem_sdiff]
                        exact ⟨q', ⟨hpq.2.1, hq'T0⟩, hpq.2.2⟩
                      exact Finset.mem_inter.mpr ⟨hp'PB, Finset.mem_union_left _ hp'O0⟩
                  exact G.subset_ancIn (Finset.inter_subset_left.trans hXBPB)
                    (Finset.mem_inter.mpr ⟨hp'XB, hp'AP⟩)
            exact hreach w hpath' hwPB
        refine ⟨X_B', P_B', hder', G.subset_ancIn (Finset.inter_subset_left.trans hXBPB),
          hPB'_eq ▸ Finset.mem_inter.mpr ⟨hvPB, hv⟩,
          hPB'_eq ▸ Finset.inter_subset_right, ?_⟩
        intro w hw
        rw [hPB'_eq] at hw
        simp only [openIdx, paSet, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_sdiff] at hw
        obtain ⟨⟨hwPB, hwAP⟩, ⟨hwX, _⟩ | ⟨u, ⟨huAP, huNot⟩, hdir⟩⟩ := hw
        · refine Finset.mem_inter.mpr ⟨hopen ?_, hwAP⟩
          exact Finset.mem_inter.mpr ⟨hwPB, Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨hPB_T0 hwPB, Finset.mem_union_left _ hwX⟩)⟩
        · have huNotPB : u ∉ P_B := fun huPB => huNot ⟨huPB, huAP⟩
          refine Finset.mem_inter.mpr ⟨hopen ?_, hwAP⟩
          by_cases huT0 : u ∈ T₀
          · refine Finset.mem_inter.mpr ⟨hwPB, Finset.mem_union_right _ ?_⟩
            simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
            exact ⟨u, ⟨hT0A_sub u huT0 huAP, huNotPB⟩, hdir⟩
          · refine Finset.mem_inter.mpr ⟨hwPB, Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨hPB_T0 hwPB, Finset.mem_union_right _ ?_⟩)⟩
            simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
            exact ⟨u, ⟨G.ancIn_subset _ _ huAP, huT0⟩, hdir⟩
    · exact Or.inl hv

end NormalForm

/-! ### Part 3: Impossibility of σ = 2 on ALL Markovian DAGs -/

section SigmaTwoImpossible

variable {G : SemiMarkovianGraph V U}

/-- Helper: given a set `A : Finset V`, a subset `S_u ⊆ A` with `u ∈ S_u`, `S_w ⊆ A` with `w ∈ S_w`,
and TC-derivations in `𝒟` of `[S_u]`, `[S_w]`, and every singleton `{z}` for `z ∈ A \ {u, w}`,
then `(X, A)` is TC-derivable in `𝒟` via a short HG flip path! -/
theorem tcDerivable_of_two_blocks_and_singletons [IsEmpty U] {𝒟 : Finset (Finset V × Finset V)}
    {X A S_u S_w : Finset V} {u w : V}
    (huSu : u ∈ S_u) (hSuA : S_u ⊆ A) (hwSw : w ∈ S_w) (hSwA : S_w ⊆ A)
    (hSu : TCDerivable G 𝒟 (openIdx G X A S_u) S_u)
    (hSw : TCDerivable G 𝒟 (openIdx G X A S_w) S_w)
    (hsing : ∀ z ∈ A, z ≠ u → z ≠ w → TCDerivable G 𝒟 {z} {z}) :
    TCDerivable G 𝒟 X A := by
  classical
  -- Partition `A` into singleton blocks `{a}` for `a : {a // a ∈ A}`
  let ι := {a : V // a ∈ A}
  let blk : ι → Finset V := fun i => {i.val}
  have hP : BlockPartition G blk :=
    { disj := fun i j hij => by
        rw [Finset.disjoint_singleton]
        exact fun h => hij (Subtype.ext h)
      noLat := fun _ _ _ u' => isEmptyElim u' }
  have hunion : Finset.univ.biUnion blk = A := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, blk, Finset.mem_singleton]
    exact ⟨fun ⟨a, h⟩ => h ▸ a.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  let idxOf : Finset V → Finset ι := fun T => Finset.univ.filter (fun i : ι => i.val ∈ T)
  have hbiU : ∀ T, T ⊆ A → (idxOf T).biUnion blk = T := by
    intro T hTA
    ext x
    simp only [idxOf, blk, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact ⟨fun ⟨i, hi, hx⟩ => hx ▸ hi, fun hx => ⟨⟨x, hTA hx⟩, hx, rfl⟩⟩
  -- Every singleton `{z}` (`z ∈ A \ {u, w}`) has derivable block quantity
  have hsing_blk : ∀ i : ι, i.val ≠ u → i.val ≠ w →
      TCDerivable G 𝒟 (openIdx G X A (({i} : Finset ι).biUnion blk)) (({i} : Finset ι).biUnion blk) := by
    intro i hiu hiw
    have heq : ({i} : Finset ι).biUnion blk = {i.val} := by simp [blk]
    rw [heq]
    exact TCDerivable.r1 Finset.Subset.rfl (openIdx_subset X A {i.val}) (hsing i.val i.2 hiu hiw)
  -- Helper: flip any set `R : Finset ι` of singletons from `b` to `!b` one by one
  have flip_singletons : ∀ (𝒥 : Finset (Finset ι)) (R : Finset ι) (σ : ι → Bool) (b : Bool),
      (∀ i ∈ R, {i} ∈ 𝒥) → (∀ i ∈ R, σ i = b) →
      Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) σ (fun j => if j ∈ R then !b else σ j) := by
    intro 𝒥 R
    induction R using Finset.induction_on with
    | empty =>
      intro σ b _ _
      have : (fun j => if j ∈ (∅ : Finset ι) then !b else σ j) = σ := by funext j; simp
      rw [this]
    | @insert a R ha ih =>
      intro σ b hR hσ
      have h1 := ih σ b (fun i hi => hR i (Finset.mem_insert_of_mem hi))
        (fun i hi => hσ i (Finset.mem_insert_of_mem hi))
      set σ₁ : ι → Bool := fun j => if j ∈ R then !b else σ j
      have hstep : FlipStep (· ∈ 𝒥) σ₁ (fun j => if j ∈ insert a R then !b else σ j) := by
        refine ⟨{a}, b, hR a (Finset.mem_insert_self a R), ?_, ?_⟩
        · intro j hj
          rw [Finset.mem_singleton.mp hj]
          simp [σ₁, ha, hσ a (Finset.mem_insert_self a R)]
        · funext j
          unfold flipOn
          by_cases hja : j = a
          · subst hja; simp [σ₁, ha, hσ j (Finset.mem_insert_self j R)]
          · simp [σ₁, hja]
      exact Relation.ReflTransGen.tail h1 hstep
  -- Build move set `𝒥` consisting of `idxOf S_u`, `idxOf S_w`, and all singletons `{i}` (`i.val ∉ {u, w}`)
  let singleMoves : Finset (Finset ι) :=
    (Finset.univ.filter (fun i : ι => i.val ≠ u ∧ i.val ≠ w)).image (fun i => {i})
  let 𝒥 : Finset (Finset ι) := insert (idxOf S_u) (insert (idxOf S_w) singleMoves)
  have hmoves : ∀ J ∈ 𝒥, TCDerivable G 𝒟 (openIdx G X (Finset.univ.biUnion blk) (J.biUnion blk))
      (J.biUnion blk) := by
    intro J hJ
    rw [hunion]
    rcases Finset.mem_insert.mp hJ with rfl | hJ
    · rw [hbiU S_u hSuA]; exact hSu
    · rcases Finset.mem_insert.mp hJ with rfl | hJ
      · rw [hbiU S_w hSwA]; exact hSw
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hJ
        obtain ⟨hiu, hiw⟩ := (Finset.mem_filter.mp hi).2
        exact hsing_blk i hiu hiw
  have hsing_mem : ∀ i : ι, i.val ≠ u → i.val ≠ w → {i} ∈ 𝒥 := by
    intro i hiu hiw
    apply Finset.mem_insert_of_mem; apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiu, hiw⟩, rfl⟩
  -- Build the flip path from `fun _ => false` to `fun _ => true`!
  have hpath : Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true) := by
    by_cases hwSu : w ∈ S_u
    · -- Case 1: `w ∈ S_u`. Flip `idxOf S_u`, then flip all singletons outside `idxOf S_u`!
      set Ju := idxOf S_u
      have h1 : FlipStep (· ∈ 𝒥) (fun _ => false) (flipOn (fun _ => false) Ju) :=
        ⟨Ju, false, Finset.mem_insert_self _ _, fun _ _ => rfl, rfl⟩
      set R := Finset.univ \ Ju
      have hR_in : ∀ i ∈ R, {i} ∈ 𝒥 := by
        intro i hi
        have hiNot : i.val ∉ S_u := by
          have := (Finset.mem_sdiff.mp hi).2
          simpa [Ju, idxOf] using this
        exact hsing_mem i (fun e => hiNot (e ▸ huSu)) (fun e => hiNot (e ▸ hwSu))
      have hR_false : ∀ i ∈ R, flipOn (fun _ => false) Ju i = false := by
        intro i hi
        have := (Finset.mem_sdiff.mp hi).2
        simp [flipOn, this]
      have h2 := flip_singletons 𝒥 R (flipOn (fun _ => false) Ju) false hR_in hR_false
      have hend : (fun j => if j ∈ R then !false else flipOn (fun _ => false) Ju j) = fun _ => true := by
        funext j
        by_cases hj : j ∈ Ju
        · simp [R, flipOn, hj]
        · simp [R, hj]
      rw [hend] at h2
      exact Relation.ReflTransGen.head h1 h2
    · by_cases huSw : u ∈ S_w
      · -- Case 2: `u ∈ S_w`. Symmetric: flip `idxOf S_w`, then remaining singletons!
        set Jw := idxOf S_w
        have h1 : FlipStep (· ∈ 𝒥) (fun _ => false) (flipOn (fun _ => false) Jw) :=
          ⟨Jw, false, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), fun _ _ => rfl, rfl⟩
        set R := Finset.univ \ Jw
        have hR_in : ∀ i ∈ R, {i} ∈ 𝒥 := by
          intro i hi
          have hiNot : i.val ∉ S_w := by
            have := (Finset.mem_sdiff.mp hi).2
            simpa [Jw, idxOf] using this
          exact hsing_mem i (fun e => hiNot (e ▸ huSw)) (fun e => hiNot (e ▸ hwSw))
        have hR_false : ∀ i ∈ R, flipOn (fun _ => false) Jw i = false := by
          intro i hi
          have := (Finset.mem_sdiff.mp hi).2
          simp [flipOn, this]
        have h2 := flip_singletons 𝒥 R (flipOn (fun _ => false) Jw) false hR_in hR_false
        have hend : (fun j => if j ∈ R then !false else flipOn (fun _ => false) Jw j) = fun _ => true := by
          funext j
          by_cases hj : j ∈ Jw
          · simp [R, flipOn, hj]
          · simp [R, hj]
        rw [hend] at h2
        exact Relation.ReflTransGen.head h1 h2
      · -- Case 3: `w ∉ S_u` and `u ∉ S_w`!
        -- Step 1: flip `Ju = idxOf S_u` (`0 → 1`)
        set Ju := idxOf S_u
        set Jw := idxOf S_w
        have h1 : FlipStep (· ∈ 𝒥) (fun _ => false) (flipOn (fun _ => false) Ju) :=
          ⟨Ju, false, Finset.mem_insert_self _ _, fun _ _ => rfl, rfl⟩
        -- Step 2: flip overlap `Ju ∩ Jw` back (`1 → 0`, all singletons since `u, w ∉ S_u ∩ S_w`)
        set Ov := Ju ∩ Jw
        have hOv_in : ∀ i ∈ Ov, {i} ∈ 𝒥 := by
          intro i hi
          obtain ⟨hiu, hiw⟩ := Finset.mem_inter.mp hi
          have hiu' : i.val ∈ S_u := (Finset.mem_filter.mp hiu).2
          have hiw' : i.val ∈ S_w := (Finset.mem_filter.mp hiw).2
          exact hsing_mem i (fun e => huSw (e ▸ hiw')) (fun e => hwSu (e ▸ hiu'))
        have hOv_true : ∀ i ∈ Ov, flipOn (fun _ => false) Ju i = true := by
          intro i hi
          simp [flipOn, (Finset.mem_inter.mp hi).1]
        have h2 := flip_singletons 𝒥 Ov (flipOn (fun _ => false) Ju) true hOv_in hOv_true
        set σ₂ : ι → Bool := fun j => if j ∈ Ov then !true else flipOn (fun _ => false) Ju j
        -- Step 3: flip `Jw` (`0 → 1`, valid since every `j ∈ Jw` has `σ₂ j = false`)
        have hJw_false : ∀ j ∈ Jw, σ₂ j = false := by
          intro j hjw
          by_cases hju : j ∈ Ju
          · have : j ∈ Ov := Finset.mem_inter.mpr ⟨hju, hjw⟩
            simp [σ₂, this]
          · have : j ∉ Ov := fun h => hju (Finset.mem_inter.mp h).1
            simp [σ₂, this, flipOn, hju]
        have h3 : FlipStep (· ∈ 𝒥) σ₂ (flipOn σ₂ Jw) :=
          ⟨Jw, false, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hJw_false, rfl⟩
        -- Step 4: flip remaining `R := univ \ (Ju ∪ Jw)` (`0 → 1`)
        set R := Finset.univ \ (Ju ∪ Jw)
        have hR_in : ∀ i ∈ R, {i} ∈ 𝒥 := by
          intro i hi
          have hnot : i ∉ Ju ∪ Jw := (Finset.mem_sdiff.mp hi).2
          have hiNotU : i.val ∉ S_u := fun h => hnot (Finset.mem_union_left _ (by simp [Ju, idxOf, h]))
          have hiNotW : i.val ∉ S_w := fun h => hnot (Finset.mem_union_right _ (by simp [Jw, idxOf, h]))
          exact hsing_mem i (fun e => hiNotU (e ▸ huSu)) (fun e => hiNotW (e ▸ hwSw))
        have hR_false : ∀ i ∈ R, flipOn σ₂ Jw i = false := by
          intro i hi
          have hnot : i ∉ Ju ∪ Jw := (Finset.mem_sdiff.mp hi).2
          have hiu : i ∉ Ju := fun h => hnot (Finset.mem_union_left _ h)
          have hiw : i ∉ Jw := fun h => hnot (Finset.mem_union_right _ h)
          have hiov : i ∉ Ov := fun h => hiu (Finset.mem_inter.mp h).1
          simp [flipOn, hiw, σ₂, hiov, hiu]
        have h4 := flip_singletons 𝒥 R (flipOn σ₂ Jw) false hR_in hR_false
        have hend : (fun j => if j ∈ R then !false else flipOn σ₂ Jw j) = fun _ => true := by
          funext j
          by_cases hjw : j ∈ Jw
          · have hjR : j ∉ R := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ hjw)
            simp [hjR, flipOn, hjw, hJw_false j hjw]
          · by_cases hju : j ∈ Ju
            · have hjR : j ∉ R := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hju)
              have hjov : j ∉ Ov := fun h => hjw (Finset.mem_inter.mp h).2
              simp [hjR, flipOn, hjw, σ₂, hjov, hju]
            · have hjR : j ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hju, hjw]⟩
              simp [hjR]
        rw [hend] at h4
        exact Relation.ReflTransGen.head h1 (h2.trans (Relation.ReflTransGen.head h3 h4))
  rw [← hunion]
  exact TCDerivable.hg X 𝒥 hP hmoves hpath

/-- If `(X, P)` is derivable from `cptInputs {a}` alone on a Markovian DAG, then `a ∉ G.ancIn P (X ∩ P)`. -/
lemma not_mem_ancIn_of_cptInputs [IsEmpty U] (a : V) {X P : Finset V}
    (hd : TCDerivable G (cptInputs ({a} : Finset V)) X P) :
    a ∉ G.ancIn P (X ∩ P) := by
  classical
  induction hd with
  | @input q hq _ =>
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hq
    have hza : z ≠ a := by simpa using (Finset.mem_sdiff.mp hz).2
    intro ha
    have h1 := G.ancIn_subset (Finset.univ \ (Finset.univ \ ({z} : Finset V))) _ ha
    have haz : a = z := by simpa using h1
    exact hza haz.symm
  | empty P =>
    intro ha
    rcases G.mem_ancIn_iff.mp ha with ⟨y, hy, _, _⟩
    simp at hy
  | canon_down hXP _ ih =>
    rw [Finset.inter_eq_left.mpr (G.subset_ancIn hXP), PGIDHorizon.ancIn_ancIn]
    rwa [Finset.inter_eq_left.mpr hXP] at ih
  | canon_up hXP _ ih =>
    rw [Finset.inter_eq_left.mpr hXP]
    rwa [Finset.inter_eq_left.mpr (G.subset_ancIn hXP), PGIDHorizon.ancIn_ancIn] at ih
  | r1 hXP hX'X _ ih =>
    rw [Finset.inter_eq_left.mpr (hX'X.trans hXP)]
    rw [Finset.inter_eq_left.mpr hXP] at ih
    exact fun ha => ih (G.ancIn_mono_right _ hX'X ha)
  | @r2 X P C hXP hanc _ ih =>
    set W := P \ X
    set K := PGIDHorizon.latProjCCompOfSet G W X C
    set B := PartialScope.latProjBlock G W K
    have hK_sub_X : K ⊆ X := by
      have hstep : ∀ A, A ⊆ X → PGIDHorizon.latProjCCompStep G W X A ⊆ X := by
        intro A hA y hy
        simp only [PGIDHorizon.latProjCCompStep, Finset.mem_union, Finset.mem_filter] at hy
        rcases hy with hyA | ⟨hyX, _⟩
        · exact hA hyA
        · exact hyX
      have hiter : ∀ k, (PGIDHorizon.latProjCCompStep G W X)^[k] (C ∩ X) ⊆ X := by
        intro k; induction k with
        | zero => exact Finset.inter_subset_right
        | succ k ihk => rw [Function.iterate_succ_apply']; exact hstep _ ihk
      exact hiter (Fintype.card V)
    have hB_sub_P : B ⊆ P := by
      intro z hz
      simp only [B, PartialScope.latProjBlock, Finset.mem_union, Finset.mem_filter] at hz
      rcases hz with hzK | ⟨hzW, _⟩
      · exact hXP (hK_sub_X hzK)
      · exact (Finset.mem_sdiff.mp hzW).1
    rw [Finset.inter_eq_left.mpr (PGIDHorizon.subset_latProjBlock G W K),
      PGIDHorizon.ancIn_latProjBlock_eq_self]
    rw [Finset.inter_eq_left.mpr hXP, hanc] at ih
    exact fun ha => ih (hB_sub_P ha)
  | @r4 X S₁ S₂ hdisj _ h12 _ _ _ ihP _ =>
    intro ha
    apply ihP
    have hX2_eq : openIdx G X (S₁ ∪ S₂) S₂ = X ∩ S₂ := openIdx_eq_inter_of_pure_split hdisj h12
    rw [Finset.inter_eq_left.mpr (openIdx_subset X (S₁ ∪ S₂) S₂)] at ha
    have h1 : G.ancIn S₂ (openIdx G X (S₁ ∪ S₂) S₂) ⊆ G.ancIn (S₁ ∪ S₂) (openIdx G X (S₁ ∪ S₂) S₂) :=
      ancIn_mono_left Finset.subset_union_right
    have h2 : openIdx G X (S₁ ∪ S₂) S₂ ⊆ X ∩ (S₁ ∪ S₂) := by
      rw [hX2_eq]; intro z hz
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,
        Finset.mem_union_right _ (Finset.mem_inter.mp hz).2⟩
    exact G.ancIn_mono_right (S₁ ∪ S₂) h2 (h1 ha)
  | @r3 A Mid L X _ _ _ _ _ _ _ _ _ ih1 ih2 _ =>
    intro ha
    set P := A ∪ Mid ∪ L
    have haP : a ∈ P := G.ancIn_subset _ _ ha
    have hsub_anc : ∀ T₀ ⊆ P, a ∈ T₀ → a ∈ G.ancIn T₀ (openIdx G X P T₀ ∩ T₀) := by
      intro T₀ hT0 haT0
      rw [Finset.inter_eq_left.mpr (openIdx_subset X P T₀)]
      rcases G.mem_ancIn_iff.mp ha with ⟨x, hx, _, hpath⟩
      have hxXP : x ∈ X ∩ P := (Finset.mem_inter.mp hx).1
      have hreach : ∀ z, Relation.ReflTransGen (G.dirIn P) z x → z ∈ T₀ →
          z ∈ G.ancIn T₀ (openIdx G X P T₀) := by
        intro z hp
        refine Relation.ReflTransGen.head_induction_on hp ?_ ?_
        · intro hxT0
          exact G.subset_ancIn (openIdx_subset X P T₀)
            (Finset.mem_inter.mpr ⟨hxT0, Finset.mem_union_left _ (Finset.mem_inter.mp hxXP).1⟩)
        · intro p' q' hpq _ ihz hp'T0
          by_cases hq'T0 : q' ∈ T₀
          · exact G.ancIn_closed hp'T0 (ihz hq'T0) hpq.2.2
          · refine G.subset_ancIn (openIdx_subset X P T₀)
              (Finset.mem_inter.mpr ⟨hp'T0, Finset.mem_union_right _ ?_⟩)
            simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
            exact ⟨q', ⟨hpq.2.1, hq'T0⟩, hpq.2.2⟩
      exact hreach a hpath haT0
    rcases Finset.mem_union.mp haP with haAM | haL
    · exact ih1 (hsub_anc (A ∪ Mid) Finset.subset_union_left haAM)
    · exact ih2 (hsub_anc (Mid ∪ L) (fun z hz => by
        rcases Finset.mem_union.mp hz with h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
        · exact Finset.mem_union_right _ h) (Finset.mem_union_right _ haL))
  | @hg ι _ _ S X 𝒥 _ _ hpath ih =>
    intro ha
    set P := Finset.univ.biUnion S
    have haP : a ∈ P := G.ancIn_subset _ _ ha
    obtain ⟨i₀, _, hai₀⟩ := Finset.mem_biUnion.mp haP
    obtain ⟨J₀, hJ₀, hi₀J₀⟩ := exists_move_mem_of_flip_path hpath (i₀ := i₀) (by decide)
    set T₀ := J₀.biUnion S
    have haT0 : a ∈ T₀ := Finset.mem_biUnion.mpr ⟨i₀, hi₀J₀, hai₀⟩
    apply ih J₀ hJ₀
    rw [Finset.inter_eq_left.mpr (openIdx_subset X P T₀)]
    rcases G.mem_ancIn_iff.mp ha with ⟨x, hx, _, hpath'⟩
    have hxXP : x ∈ X ∩ P := (Finset.mem_inter.mp hx).1
    have hreach : ∀ z, Relation.ReflTransGen (G.dirIn P) z x → z ∈ T₀ →
        z ∈ G.ancIn T₀ (openIdx G X P T₀) := by
      intro z hp
      refine Relation.ReflTransGen.head_induction_on hp ?_ ?_
      · intro hxT0
        exact G.subset_ancIn (openIdx_subset X P T₀)
          (Finset.mem_inter.mpr ⟨hxT0, Finset.mem_union_left _ (Finset.mem_inter.mp hxXP).1⟩)
      · intro p' q' hpq _ ihz hp'T0
        by_cases hq'T0 : q' ∈ T₀
        · exact G.ancIn_closed hp'T0 (ihz hq'T0) hpq.2.2
        · refine G.subset_ancIn (openIdx_subset X P T₀)
            (Finset.mem_inter.mpr ⟨hp'T0, Finset.mem_union_right _ ?_⟩)
          simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
          exact ⟨q', ⟨hpq.2.1, hq'T0⟩, hpq.2.2⟩
    exact hreach a hpath' haT0

/-- If every `z ∈ A` has its CPT `Q[{z}]` derivable in `𝒟`, then `(X, A)` is derivable in `𝒟`. -/
lemma tcDerivable_of_all_cpts_in [IsEmpty U] {𝒟 : Finset (Finset V × Finset V)} {X A : Finset V}
    (hcpt : ∀ z ∈ A, TCDerivable G 𝒟 {z} {z}) : TCDerivable G 𝒟 X A := by
  classical
  let ι := {z : V // z ∈ A}
  let blk : ι → Finset V := fun i => {i.val}
  have hP : BlockPartition G blk :=
    { disj := fun i j hij => by rw [Finset.disjoint_singleton]; exact fun h => hij (Subtype.ext h)
      noLat := fun _ _ _ u' => isEmptyElim u' }
  have hunion : Finset.univ.biUnion blk = A := by
    ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, blk, Finset.mem_singleton]
    exact ⟨fun ⟨a, h⟩ => h ▸ a.2, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
  let 𝒥 : Finset (Finset ι) := Finset.univ.image (fun i => {i})
  have hmoves : ∀ J ∈ 𝒥, TCDerivable G 𝒟 (openIdx G X (Finset.univ.biUnion blk) (J.biUnion blk))
      (J.biUnion blk) := by
    intro J hJ
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hJ
    have hbi : ({i} : Finset ι).biUnion blk = {i.val} := by simp [blk]
    rw [hunion, hbi]
    exact TCDerivable.r1 Finset.Subset.rfl (openIdx_subset X A {i.val}) (hcpt i.val i.2)
  have hstep : ∀ R : Finset ι,
      Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun j => if j ∈ R then true else false) := by
    intro R
    induction R using Finset.induction_on with
    | empty =>
      have : (fun j : ι => if j ∈ (∅ : Finset ι) then true else false) = fun _ => false := by
        funext j; simp
      rw [this]
    | @insert a R ha ih =>
      refine Relation.ReflTransGen.tail ih ⟨{a}, false, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩,
        fun j hj => by rw [Finset.mem_singleton.mp hj]; simp [ha], ?_⟩
      funext j; unfold flipOn
      by_cases hja : j = a
      · subst hja; simp [ha]
      · simp [hja]
  have hpath : Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true) := by
    have h := hstep Finset.univ
    have heq : (fun j : ι => if j ∈ (Finset.univ : Finset ι) then true else false) = fun _ => true := by
      funext j; simp
    rwa [heq] at h
  rw [← hunion]
  exact TCDerivable.hg X 𝒥 hP hmoves hpath

/-- **Impossibility of σ = 2 on ALL Markovian DAGs!**
Suppose on a Markovian DAG `G`, `𝒟` derives every CPT outside `{u, w}` (`u ≠ w`), and adding
`Q[{u}]` makes `(X, P)` TC-derivable, AND adding `Q[{w}]` makes `(X, P)` TC-derivable
(which holds for every T-maximal TC-closed set `C` avoiding `(X, P)` with `Miss(C) = {u, w}`).
Then `(X, P)` is ALREADY TC-derivable from `𝒟` alone!
Therefore **no T-maximal non-derivable pair `(C, T)` on ANY Markovian DAG can ever have `σ = 2`**. -/
theorem sigma_two_impossible_DAG [IsEmpty U] {𝒟 : Finset (Finset V × Finset V)}
    {X P : Finset V} (hXP : X ⊆ P) {u w : V} (huw : u ≠ w)
    (hcpt : ∀ z, z ≠ u → z ≠ w → TCDerivable G 𝒟 {z} {z})
    (hadd_u : TCDerivable G (insert ({u}, Finset.univ \ {u}) 𝒟) X P)
    (hadd_w : TCDerivable G (insert ({w}, Finset.univ \ {w}) 𝒟) X P) :
    TCDerivable G 𝒟 X P := by
  classical
  set A := G.ancIn P X
  -- It suffices to derive `(X, A)` and apply `canon_up hXP`.
  suffices hA : TCDerivable G 𝒟 X A from TCDerivable.canon_up hXP hA
  have extract : ∀ a b : V, a ≠ b →
      (∀ z, z ≠ a → z ≠ b → TCDerivable G 𝒟 {z} {z}) →
      TCDerivable G (insert ({b}, Finset.univ \ {b}) 𝒟) X P →
      a ∉ A ∨ ∃ S_a : Finset V, a ∈ S_a ∧ S_a ⊆ A ∧ TCDerivable G 𝒟 (openIdx G X A S_a) S_a := by
    intro a b hab hcpt' hadd
    have hcpt_a : ∀ z, z ≠ a → TCDerivable G (insert ({b}, Finset.univ \ {b}) 𝒟) {z} {z} := by
      intro z hza
      by_cases hzb : z = b
      · subst hzb
        have h0 := TCDerivable.input (G := G) (𝒟 := insert ({z}, Finset.univ \ {z}) 𝒟)
          (Finset.mem_insert_self _ _) (by simp)
        simpa [compl_compl'] using h0
      · exact TCDerivable.mono (Finset.subset_insert _ _) (hcpt' z hza hzb)
    rcases (sigma_one_disjunction_TC a hcpt_a).mp hadd with h0 | ⟨p, hp, h1⟩
    · left
      have := not_mem_ancIn_of_cptInputs a h0
      rwa [Finset.inter_eq_left.mpr hXP] at this
    · rcases Finset.mem_insert.mp hp with rfl | hpD
      · left
        have hmem : ({b}, Finset.univ \ {b}) ∈ cptInputs ({a} : Finset V) :=
          mem_cptInputs (by simp [hab.symm])
        rw [Finset.insert_eq_of_mem hmem] at h1
        have := not_mem_ancIn_of_cptInputs a h1
        rwa [Finset.inter_eq_left.mpr hXP] at this
      · rcases sigma_one_normal_form_mp a p h1 with hnot | ⟨X_B, P_B, hderB, hXBPB, haPB, hPBA, hopen⟩
        · left; rwa [Finset.inter_eq_left.mpr hXP] at hnot
        · right
          rw [Finset.inter_eq_left.mpr hXP] at hPBA hopen
          have hderD : TCDerivable G 𝒟 X_B P_B :=
            TCDerivable.mono (Finset.singleton_subset_iff.mpr hpD) hderB
          exact ⟨P_B, haPB, hPBA, TCDerivable.r1 hXBPB hopen hderD⟩
  rcases extract u w huw hcpt hadd_w with huA | ⟨S_u, huSu, hSuA, hSu⟩
  · rcases extract w u huw.symm (fun z h1 h2 => hcpt z h2 h1) hadd_u with hwA | ⟨S_w, hwSw, hSwA, hSw⟩
    · exact tcDerivable_of_all_cpts_in (fun z hz =>
        hcpt z (fun e => huA (e ▸ hz)) (fun e => hwA (e ▸ hz)))
    · exact tcDerivable_of_two_blocks_and_singletons hwSw hSwA hwSw hSwA hSw hSw
        (fun z hz hzw _ => hcpt z (fun e => huA (e ▸ hz)) hzw)
  · rcases extract w u huw.symm (fun z h1 h2 => hcpt z h2 h1) hadd_u with hwA | ⟨S_w, hwSw, hSwA, hSw⟩
    · exact tcDerivable_of_two_blocks_and_singletons huSu hSuA huSu hSuA hSu hSu
        (fun z hz hzu _ => hcpt z hzu (fun e => hwA (e ▸ hz)))
    · exact tcDerivable_of_two_blocks_and_singletons huSu hSuA hwSw hSwA hSu hSw
        (fun z hz hzu hzw => hcpt z hzu hzw)

end SigmaTwoImpossible

end TCSigmaTwoImpossible
end Causality
