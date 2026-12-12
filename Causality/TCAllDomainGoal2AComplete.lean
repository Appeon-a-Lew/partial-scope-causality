import Causality.TCGoal2AClosureAndSingletonSep
import Causality.SpanningTree

/-!
# Complete All-Domain Closure of Goal 2A (`TCAllDomainGoal2AComplete`, Module #133)

Unconditional formalization of the complete all-finite-domain equivalence across **ALL** finite
semi-Markovian ADMGs `G : SemiMarkovianGraph V U`, **ALL** finite families `𝒟` of disjoint partial
interventional premises, and **ALL** disjoint partial interventional targets `(X_T, Y_T)`:

  `PGIdentifiable G 𝒟 X_T Y_T ↔ CrossScopeIdentifiable G 𝒟 X_T Y_T ↔ GeneralTNGenInvIdentifies G 𝒟 X_T Y_T`

together with the non-singleton observed-domain version (`∀ v, 2 ≤ Fintype.card (D.Dom v)`), and
the concrete 4-vertex mixed-graph latent-anchor SEM witness of Section 5.

## Structure
- **Section 0**: Direct unconditional soundness of `GeneralTNGenInvDerivable` on parent-local
  `CrossScopeDistrictModel`s (covering ALL finite domains including singletons).
- **Section 1**: Finite District-Guard Shrinking & Extraction Engine (`shrinkStep`, `stabilize`,
  `stabilize_reports_eq_inter`, `stabilize_retained_sequent`, `stabilize_stationary`,
  `districtGuardPrem`, `districtGuard_cs_to_tnTwin`, `districtGuard_entails_implies_generalTNGenInv`).
- **Section 2**: Elementary Sign/Channel Calculus, Bidirected Spanning-Tree District Factor
  Realization (`treeLabel_expect_eq_fullFactor`), and Old Character Parity Sums.
- **Section 3**: Clean-Fork Components, Vertex/Latent Anchors
  (`projected_component_has_vertex_or_latent_anchor`), Forward Routing, and Pointwise Rejection
  Gadget Cancellation (`xorRoute_zero_at_each_report`).
- **Section 4**: Full Strictly Positive SEM Construction, Top-Degree Target Separation
  (`districtGuard_topCoeff_eq_pos_mul`, `not_hyperTNEntails_districtGuard_implies_not_PG`), and
  Headline Equivalences (`allDomain_gapA_of_districtGuard`, `allDomain_gapB_of_districtGuard`,
  `allDomain_goal2A_complete`, `allDomain_goal2A_nonSingleton`).
- **Section 5**: Concrete 4-Vertex Mixed-Graph Latent-Anchor Witness (`r, c, d, b`, `t = 1/16`,
  `θ = 1, 2`, exact gap `1/1024`).
-/

namespace Causality
namespace TCAllDomainGoal2AComplete

open CausalModel GeneralizedQ PartialScope TCCompleteness
  TCGeneralTNGenInv TCCycleDichotomyAndNestedMarkov
  TCGluingAndDepolarizingLift TCPartialDepolAndDoubleTriangle
  TCGoal2AClosureAndSingletonSep
open TransferCalculus hiding paSet

set_option linter.unusedSectionVars false

/-! ### Section 0: Direct Soundness of `GeneralTNGenInvDerivable` on `CrossScopeDistrictModel` -/

section CrossScopeSoundness

open scoped BigOperators Classical

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- Cross-scope sequent evaluation `∑_{P \ X} M.q P`. -/
noncomputable def csSeq {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) (X P : Finset V) (obs : ObsAssign D) : ℝ :=
  sumOverSet (P \ X) (M.q P) obs

private lemma csQuery_eq_csSeq {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) (X Y : Finset V) (obs : ObsAssign D) :
    csQuery M X Y obs = csSeq M X (Finset.univ \ Y) obs := rfl

private lemma cs_q_empty {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) (obs : ObsAssign D) :
    M.q ∅ obs = 1 := by
  rw [M.districtFactor ∅ obs]
  have hc : G.ccomps ∅ = ∅ := by simp [SemiMarkovianGraph.ccomps]
  rw [hc, Finset.prod_empty]

private lemma cs_q_union_of_noCrossLatent {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) {P₁ P₂ : Finset V}
    (hDisj : Disjoint P₁ P₂) (hNoLat : NoCrossLatent G P₁ P₂) (obs : ObsAssign D) :
    M.q (P₁ ∪ P₂) obs = M.q P₁ obs * M.q P₂ obs := by
  have hstay : ∀ {S T : Finset V}, Disjoint S T → NoCrossLatent G S T →
      ∀ x ∈ S, G.ccompOf (S ∪ T) x = G.ccompOf S x := by
    intro S T _ hNL x hx
    ext y
    rw [G.mem_ccompOf_iff, G.mem_ccompOf_iff]
    constructor
    · rintro ⟨_, hp⟩
      have hsub : ∀ z, Relation.ReflTransGen (G.biAdjIn (S ∪ T)) x z →
          z ∈ S ∧ Relation.ReflTransGen (G.biAdjIn S) x z := by
        intro z hxz
        induction hxz with
        | refl => exact ⟨hx, Relation.ReflTransGen.refl⟩
        | @tail a b _ hab ih =>
          have hbS : b ∈ S := by
            rcases Finset.mem_union.mp hab.2.1 with h | h
            · exact h
            · rcases hab.2.2 with ⟨u, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
              · exact absurd ⟨⟨a, ih.1, Or.inl h1⟩, ⟨b, h, Or.inr h2⟩⟩ (hNL u)
              · exact absurd ⟨⟨a, ih.1, Or.inr h2⟩, ⟨b, h, Or.inl h1⟩⟩ (hNL u)
          exact ⟨hbS, Relation.ReflTransGen.tail ih.2 ⟨ih.1, hbS, hab.2.2⟩⟩
      exact ⟨hx, (hsub y hp).2⟩
    · rintro ⟨_, hp⟩
      exact ⟨Finset.mem_union_left _ hx,
        Relation.ReflTransGen.mono (fun a b hab =>
          ⟨Finset.mem_union_left _ hab.1, Finset.mem_union_left _ hab.2.1, hab.2.2⟩) _ _ hp⟩
  have hcc_union : G.ccomps (P₁ ∪ P₂) = G.ccomps P₁ ∪ G.ccomps P₂ := by
    ext K
    simp only [Finset.mem_union, SemiMarkovianGraph.ccomps, Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rcases hv with hv1 | hv2
      · left; exact ⟨v, hv1, (hstay hDisj hNoLat v hv1).symm⟩
      · right
        have hEq := hstay hDisj.symm hNoLat.symm v hv2
        rw [Finset.union_comm] at hEq
        exact ⟨v, hv2, hEq.symm⟩
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact ⟨v, Or.inl hv, hstay hDisj hNoLat v hv⟩
      · have hEq := hstay hDisj.symm hNoLat.symm v hv
        rw [Finset.union_comm] at hEq
        exact ⟨v, Or.inr hv, hEq⟩
  have hcc_disj : Disjoint (G.ccomps P₁) (G.ccomps P₂) := by
    rw [Finset.disjoint_left]; intro K hK1 hK2
    rcases Finset.mem_image.mp hK1 with ⟨v, hv1, rfl⟩
    rcases Finset.mem_image.mp hK2 with ⟨w, hw2, heq⟩
    have hv2 : v ∈ P₂ := G.ccompOf_subset P₂ w (heq.symm ▸ G.mem_ccompOf_self hv1)
    exact Finset.disjoint_left.mp hDisj hv1 hv2
  rw [M.districtFactor (P₁ ∪ P₂) obs, hcc_union, Finset.prod_union hcc_disj,
      ← M.districtFactor P₁ obs, ← M.districtFactor P₂ obs]

private lemma cs_q_biUnion_factor {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) {E : Type} [DecidableEq E]
    (A : Finset E) (F : E → Finset V)
    (hDisj : ∀ e₁ e₂ : E, e₁ ≠ e₂ → Disjoint (F e₁) (F e₂))
    (hNoLat : ∀ e₁ e₂ : E, e₁ ≠ e₂ → NoCrossLatent G (F e₁) (F e₂))
    (obs : ObsAssign D) :
    M.q (A.biUnion F) obs = ∏ e ∈ A, M.q (F e) obs := by
  induction A using Finset.induction_on with
  | empty => simp [cs_q_empty]
  | @insert e A' he ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert he]
    have hd : Disjoint (F e) (A'.biUnion F) := Finset.disjoint_right.mpr fun v hv hve => by
      rcases Finset.mem_biUnion.mp hv with ⟨e', he', hve'⟩
      exact Finset.disjoint_left.mp (hDisj e e' (fun h => he (h ▸ he'))) hve hve'
    have hl : NoCrossLatent G (F e) (A'.biUnion F) := by
      rintro u ⟨h1, w, hw, huw⟩
      rcases Finset.mem_biUnion.mp hw with ⟨e', he', hwe'⟩
      exact hNoLat e e' (fun h => he (h ▸ he')) u ⟨h1, w, hwe', huw⟩
    rw [cs_q_union_of_noCrossLatent M hd hl, ih]

private lemma csSeq_empty {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) (P : Finset V) (obs : ObsAssign D) :
    csSeq M ∅ P obs = 1 := by
  unfold csSeq
  rw [Finset.sdiff_empty]
  have hAnc : G.ancIn P ∅ = ∅ := by
    apply Finset.Subset.antisymm _ (Finset.empty_subset _)
    intro v hv
    rcases G.mem_ancIn_iff.mp hv with ⟨y, hy, _, _⟩
    exact False.elim (Finset.notMem_empty y (Finset.mem_inter.mp hy).1)
  have hM := M.ancMarginal (Finset.empty_subset P) hAnc obs
  rw [Finset.sdiff_empty] at hM
  rw [hM, cs_q_empty]

private lemma csSeq_canon {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) {X P : Finset V} (hXP : X ⊆ P) (obs : ObsAssign D) :
    csSeq M X P obs = csSeq M X (G.ancIn P X) obs := by
  unfold csSeq
  set H := G.ancIn P X
  have hHP : H ⊆ P := G.ancIn_subset P X
  have hXH : X ⊆ H := G.subset_ancIn hXP
  have hAncH : G.ancIn P H = H := by
    apply Finset.Subset.antisymm _ (G.subset_ancIn hHP)
    intro u hu
    rcases G.mem_ancIn_iff.mp hu with ⟨w, hw, huP, h1⟩
    rcases G.mem_ancIn_iff.mp (Finset.mem_inter.mp hw).1 with ⟨z, hz, _, h2⟩
    exact G.mem_ancIn_iff.mpr ⟨z, hz, huP, h1.trans h2⟩
  have hSplit : P \ X = (H \ X) ∪ (P \ H) := by
    ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hvP, hvX⟩
      by_cases hvH : v ∈ H
      · exact Or.inl ⟨hvH, hvX⟩
      · exact Or.inr ⟨hvP, hvH⟩
    · rintro (⟨hvH, hvX⟩ | ⟨hvP, hvH⟩)
      · exact ⟨hHP hvH, hvX⟩
      · exact ⟨hvP, fun hvX => hvH (hXH hvX)⟩
  have hDisj : Disjoint (H \ X) (P \ H) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  rw [hSplit, sumOverSet_union_disjoint hDisj]
  exact sumOverSet_congr (fun o _ => M.ancMarginal hHP hAncH o)

private lemma csSeq_r1 {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) {X P X' : Finset V}
    (hXP : X ⊆ P) (hX'X : X' ⊆ X) (obs : ObsAssign D) :
    csSeq M X' P obs = sumOverSet (X \ X') (csSeq M X P) obs := by
  unfold csSeq
  have hSplit : P \ X' = (X \ X') ∪ (P \ X) := by
    ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hvP, hvX'⟩
      by_cases hvX : v ∈ X
      · exact Or.inl ⟨hvX, hvX'⟩
      · exact Or.inr ⟨hvP, hvX⟩
    · rintro (⟨hvX, hvX'⟩ | ⟨hvP, hvX⟩)
      · exact ⟨hXP hvX, hvX'⟩
      · exact ⟨hvP, fun hvX' => hvX (hX'X hvX')⟩
  have hDisj : Disjoint (X \ X') (P \ X) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  rw [hSplit, sumOverSet_union_disjoint hDisj]

private lemma latProjCCompOfSet_idem (G : SemiMarkovianGraph V U) (W H C : Finset V) :
    PGIDHorizon.latProjCCompOfSet G W H (PGIDHorizon.latProjCCompOfSet G W H C) =
      PGIDHorizon.latProjCCompOfSet G W H C := by
  apply Finset.Subset.antisymm
  · intro y hy
    rcases (PGIDHorizon.mem_latProjCCompOfSet_iff G).mp hy with ⟨z, hz, hzy⟩
    rcases (PGIDHorizon.mem_latProjCCompOfSet_iff G).mp (Finset.mem_inter.mp hz).1 with ⟨x, hx, hxz⟩
    exact (PGIDHorizon.mem_latProjCCompOfSet_iff G).mpr ⟨x, hx, hxz.trans hzy⟩
  · exact PGIDHorizon.subset_latProjCCompOfSet G (PGIDHorizon.latProjCCompOfSet_subset G W H C)

private lemma csSeq_r4_eq {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {M₁ M₂ : CrossScopeDistrictModel G D} (hLoc₁ : IsParentLocal M₁) (hLoc₂ : IsParentLocal M₂)
    {X S₁ S₂ : Finset V} (hDisj : Disjoint S₁ S₂) (hNoLat : NoCrossLatent G S₁ S₂)
    (h12 : ∀ v ∈ S₁, ∀ w ∈ S₂, G.dir w v → w ∈ X)
    (h21 : ∀ v ∈ S₂, ∀ w ∈ S₁, G.dir w v → w ∈ X)
    (hT : ∀ obs, csSeq M₁ X (S₁ ∪ S₂) obs = csSeq M₂ X (S₁ ∪ S₂) obs)
    (h1 : ∀ obs, csSeq M₁ (openIdx G X (S₁ ∪ S₂) S₁) S₁ obs =
        csSeq M₂ (openIdx G X (S₁ ∪ S₂) S₁) S₁ obs)
    (obs : ObsAssign D) :
    csSeq M₁ (openIdx G X (S₁ ∪ S₂) S₂) S₂ obs =
      csSeq M₂ (openIdx G X (S₁ ∪ S₂) S₂) S₂ obs := by
  set A₁ := openIdx G X (S₁ ∪ S₂) S₁
  set A₂ := openIdx G X (S₁ ∪ S₂) S₂
  have hA1 : A₁ ⊆ S₁ := Finset.inter_subset_left
  have hA2 : A₂ ⊆ S₂ := Finset.inter_subset_left
  have hA1_eq : A₁ = S₁ ∩ X := by
    ext v; simp only [A₁, openIdx, Finset.mem_inter, Finset.mem_union, TransferCalculus.paSet,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨hv1, hvX | ⟨w, ⟨hwU, hwNot1⟩, hvw⟩⟩
      · exact ⟨hv1, hvX⟩
      · have hw2 : w ∈ S₂ := hwU.resolve_left hwNot1
        exact ⟨hv1, h21 w hw2 v hv1 hvw⟩
    · rintro ⟨hv1, hvX⟩; exact ⟨hv1, Or.inl hvX⟩
  have hA2_eq : A₂ = S₂ ∩ X := by
    ext v; simp only [A₂, openIdx, Finset.mem_inter, Finset.mem_union, TransferCalculus.paSet,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨hv2, hvX | ⟨w, ⟨hwU, hwNot2⟩, hvw⟩⟩
      · exact ⟨hv2, hvX⟩
      · have hw1 : w ∈ S₁ := hwU.resolve_right hwNot2
        exact ⟨hv2, h12 w hw1 v hv2 hvw⟩
    · rintro ⟨hv2, hvX⟩; exact ⟨hv2, Or.inl hvX⟩
  have hSdiff : (S₁ ∪ S₂) \ (A₁ ∪ A₂) = (S₁ ∪ S₂) \ X := by
    rw [hA1_eq, hA2_eq]; ext v; simp; tauto
  have hDir12 : ∀ v ∈ S₁ \ A₁, ∀ w ∈ S₂, ¬ G.dir v w := by
    intro v hv w hw hdir
    obtain ⟨hv1, hvNot⟩ := Finset.mem_sdiff.mp hv
    exact hvNot (hA1_eq.symm ▸ Finset.mem_inter.mpr ⟨hv1, h21 w hw v hv1 hdir⟩)
  have hDir21 : ∀ v ∈ S₂ \ A₂, ∀ w ∈ S₁, ¬ G.dir v w := by
    intro v hv w hw hdir
    obtain ⟨hv2, hvNot⟩ := Finset.mem_sdiff.mp hv
    exact hvNot (hA2_eq.symm ▸ Finset.mem_inter.mpr ⟨hv2, h12 w hw v hv2 hdir⟩)
  have hMul1 := csQuery_block_mul' M₁ hLoc₁ hA1 hA2 hDisj hNoLat hDir12 hDir21 obs
  have hMul2 := csQuery_block_mul' M₂ hLoc₂ hA1 hA2 hDisj hNoLat hDir12 hDir21 obs
  rw [hSdiff] at hMul1 hMul2
  have hEq : csSeq M₁ A₁ S₁ obs * csSeq M₁ A₂ S₂ obs = csSeq M₂ A₁ S₁ obs * csSeq M₂ A₂ S₂ obs := by
    unfold csSeq
    rw [← hMul1, ← hMul2]
    exact hT obs
  rw [h1 obs] at hEq
  have hpos : 0 < csSeq M₂ A₁ S₁ obs := sumOverSet_pos (M₂.pos S₁) obs
  exact mul_left_cancel₀ (ne_of_gt hpos) hEq

private lemma csSeq_hg_transfer {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {M₁ M₂ : CrossScopeDistrictModel G D} (hLoc₁ : IsParentLocal M₁) (hLoc₂ : IsParentLocal M₂)
    {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Finset V}
    (hP : BlockPartition G S) (X : Finset V) {ok : Finset ι → Prop}
    (hok : ∀ J, ok J → ∀ obs,
      csSeq M₁ (openIdx G X (Finset.univ.biUnion S) (J.biUnion S)) (J.biUnion S) obs =
      csSeq M₂ (openIdx G X (Finset.univ.biUnion S) (J.biUnion S)) (J.biUnion S) obs)
    {σ τ : ι → Bool} (hr : Relation.ReflTransGen (FlipStep ok) σ τ) (obs : ObsAssign D) :
    sumOverSet (Finset.univ.biUnion S \ X)
      (fun o => ∏ i, if σ i then M₂.q (S i) o else M₁.q (S i) o) obs =
    sumOverSet (Finset.univ.biUnion S \ X)
      (fun o => ∏ i, if τ i then M₂.q (S i) o else M₁.q (S i) o) obs := by
  let hyb : (ι → Bool) → ObsAssign D → ℝ := fun ρ o =>
    sumOverSet (Finset.univ.biUnion S \ X)
      (fun o' => ∏ i, if ρ i then M₂.q (S i) o' else M₁.q (S i) o') o
  show hyb σ obs = hyb τ obs
  induction hr with
  | refl => rfl
  | @tail ρ ρ' _ hstep ih =>
    rw [ih]
    obtain ⟨J, b, hJ, hρ, rfl⟩ := hstep
    set Dset := Finset.univ.biUnion S
    set SJ := J.biUnion S
    set O := openIdx G X Dset SJ
    let Mb : Bool → CrossScopeDistrictModel G D := fun c => if c then M₂ else M₁
    let Gc : ObsAssign D → ℝ := fun o =>
      ∏ i ∈ Jᶜ, if ρ i then M₂.q (S i) o else M₁.q (S i) o
    have hSplit : ∀ (μ : ι → Bool), (∀ i ∈ Jᶜ, μ i = ρ i) → ∀ c : Bool, (∀ i ∈ J, μ i = c) →
        ∀ o, (∏ i, if μ i then M₂.q (S i) o else M₁.q (S i) o) = (Mb c).q SJ o * Gc o := by
      intro μ hμc c hμ o
      rw [← Finset.prod_mul_prod_compl J]
      congr 1
      · rw [cs_q_biUnion_factor (Mb c) J S hP.disj hP.noLat]
        apply Finset.prod_congr rfl; intro i hi
        rw [hμ i hi]; cases c <;> rfl
      · apply Finset.prod_congr rfl; intro i hi; rw [hμc i hi]
    have hflipc : ∀ i ∈ Jᶜ, flipOn ρ J i = ρ i := fun i hi => by
      simp [flipOn, Finset.mem_compl.mp hi]
    have hflipJ : ∀ i ∈ J, flipOn ρ J i = !b := fun i hi => by
      simp [flipOn, hi, hρ i hi]
    have e1 := hSplit ρ (fun _ _ => rfl) b hρ
    have e2 := hSplit (flipOn ρ J) hflipc (!b) hflipJ
    dsimp only [hyb]
    simp_rw [sumOverSet_eq_sumOver, e1, e2]
    apply sumOver_block_swap (Z₁ := SJ \ O)
    · intro v hv
      obtain ⟨hvSJ, hvO⟩ := Finset.mem_sdiff.mp hv
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvSJ
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hvi⟩
      · intro hvX; exact hvO (Finset.mem_inter.mpr ⟨hvSJ, Finset.mem_union_left _ hvX⟩)
    · intro o o' hagr
      apply Finset.prod_congr rfl; intro i hi
      have hiJ : i ∉ J := Finset.mem_compl.mp hi
      have hSi : ∀ v ∈ S i, v ∈ Dset \ SJ := by
        intro v hv
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩, ?_⟩
        intro hvSJ
        obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hvSJ
        exact Finset.disjoint_left.mp (hP.disj i j (fun h => hiJ (h ▸ hj))) hv hvj
      have hag : AgreeOn (S i ∪ paSet G (S i)) o o' := by
        intro v hv
        apply hagr v
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvZ => ?_⟩
        obtain ⟨hvSJ, hvO⟩ := Finset.mem_sdiff.mp hvZ
        rcases Finset.mem_union.mp hv with hvS | hpa
        · exact (Finset.mem_sdiff.mp (hSi v hvS)).2 hvSJ
        · obtain ⟨_, w, hwS, hvw⟩ := Finset.mem_filter.mp hpa
          apply hvO
          refine Finset.mem_inter.mpr ⟨hvSJ, Finset.mem_union_right _ ?_⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, w, hSi w hwS, hvw⟩
      rw [hLoc₁ (S i) o o' hag, hLoc₂ (S i) o o' hag]
    · intro o
      rw [← sumOverSet_eq_sumOver, ← sumOverSet_eq_sumOver]
      cases b
      · exact hok J hJ o
      · exact (hok J hJ o).symm

private lemma csSeq_hg {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {M₁ M₂ : CrossScopeDistrictModel G D} (hLoc₁ : IsParentLocal M₁) (hLoc₂ : IsParentLocal M₂)
    {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Finset V}
    (hP : BlockPartition G S) (X : Finset V) {ok : Finset ι → Prop}
    (hok : ∀ J, ok J → ∀ obs,
      csSeq M₁ (openIdx G X (Finset.univ.biUnion S) (J.biUnion S)) (J.biUnion S) obs =
      csSeq M₂ (openIdx G X (Finset.univ.biUnion S) (J.biUnion S)) (J.biUnion S) obs)
    (hr : Relation.ReflTransGen (FlipStep ok) (fun _ => false) (fun _ => true))
    (obs : ObsAssign D) :
    csSeq M₁ X (Finset.univ.biUnion S) obs = csSeq M₂ X (Finset.univ.biUnion S) obs := by
  have h := csSeq_hg_transfer hLoc₁ hLoc₂ hP X hok hr obs
  have hL : sumOverSet (Finset.univ.biUnion S \ X)
      (fun o => ∏ i, if (fun _ : ι => false) i then M₂.q (S i) o else M₁.q (S i) o) obs =
      csSeq M₁ X (Finset.univ.biUnion S) obs := by
    unfold csSeq
    exact sumOverSet_congr (fun o _ => by
      simp only [Bool.false_eq_true, ite_false]
      rw [← cs_q_biUnion_factor M₁ Finset.univ S hP.disj hP.noLat])
  have hR : sumOverSet (Finset.univ.biUnion S \ X)
      (fun o => ∏ i, if (fun _ : ι => true) i then M₂.q (S i) o else M₁.q (S i) o) obs =
      csSeq M₂ X (Finset.univ.biUnion S) obs := by
    unfold csSeq
    exact sumOverSet_congr (fun o _ => by
      simp only [ite_true]
      rw [← cs_q_biUnion_factor M₂ Finset.univ S hP.disj hP.noLat])
  rwa [hL, hR] at h

private lemma csSeq_r3 {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {M₁ M₂ : CrossScopeDistrictModel G D} (hLoc₁ : IsParentLocal M₁) (hLoc₂ : IsParentLocal M₂)
    {A Mid L X : Finset V}
    (hAM : Disjoint A Mid) (hAL : Disjoint A L) (hML : Disjoint Mid L)
    (lAM : NoCrossLatent G A Mid) (lAL : NoCrossLatent G A L) (lML : NoCrossLatent G Mid L)
    (h1 : ∀ obs, csSeq M₁ (openIdx G X (A ∪ Mid ∪ L) (A ∪ Mid)) (A ∪ Mid) obs =
      csSeq M₂ (openIdx G X (A ∪ Mid ∪ L) (A ∪ Mid)) (A ∪ Mid) obs)
    (h2 : ∀ obs, csSeq M₁ (openIdx G X (A ∪ Mid ∪ L) (Mid ∪ L)) (Mid ∪ L) obs =
      csSeq M₂ (openIdx G X (A ∪ Mid ∪ L) (Mid ∪ L)) (Mid ∪ L) obs)
    (h3 : ∀ obs, csSeq M₁ (openIdx G X (A ∪ Mid ∪ L) Mid) Mid obs =
      csSeq M₂ (openIdx G X (A ∪ Mid ∪ L) Mid) Mid obs)
    (obs : ObsAssign D) :
    csSeq M₁ X (A ∪ Mid ∪ L) obs = csSeq M₂ X (A ∪ Mid ∪ L) obs := by
  let S : Fin 3 → Finset V := ![A, Mid, L]
  have hP : BlockPartition G S :=
    { disj := fun i j hij => by
        fin_cases i <;> fin_cases j
        all_goals first
          | exact absurd rfl hij
          | exact hAM | exact hAL | exact hML | exact hAM.symm | exact hAL.symm | exact hML.symm
      noLat := fun i j hij => by
        fin_cases i <;> fin_cases j
        all_goals first
          | exact absurd rfl hij
          | exact lAM | exact lAL | exact lML | exact lAM.symm | exact lAL.symm | exact lML.symm }
  have hUniv : Finset.univ.biUnion S = A ∪ Mid ∪ L := by
    ext v; simp [S, Fin.exists_fin_succ]
  have h12 : ({1, 2} : Finset (Fin 3)).biUnion S = Mid ∪ L := by ext v; simp [S]
  have h1s : ({1} : Finset (Fin 3)).biUnion S = Mid := by ext v; simp [S]
  have h01 : ({0, 1} : Finset (Fin 3)).biUnion S = A ∪ Mid := by ext v; simp [S]
  let ok : Finset (Fin 3) → Prop := fun J => J = {1, 2} ∨ J = {1} ∨ J = {0, 1}
  have hr : Relation.ReflTransGen (FlipStep ok) (fun _ => false) (fun _ => true) := by
    have s1 : FlipStep ok (fun _ => false) (flipOn (fun _ => false) {1, 2}) :=
      ⟨{1, 2}, false, Or.inl rfl, fun _ _ => rfl, rfl⟩
    have s2 : FlipStep ok (flipOn (fun _ => false) {1, 2})
        (flipOn (flipOn (fun _ => false) {1, 2}) {1}) :=
      ⟨{1}, true, Or.inr (Or.inl rfl), fun i hi => by
        rw [Finset.mem_singleton.mp hi]; simp [flipOn], rfl⟩
    have s3 : FlipStep ok (flipOn (flipOn (fun _ => false) {1, 2}) {1}) (fun _ => true) :=
      ⟨{0, 1}, false, Or.inr (Or.inr rfl),
        fun i hi => by
          fin_cases i
          · simp [flipOn]
          · simp [flipOn]
          · simp at hi,
        funext fun i => by fin_cases i <;> simp [flipOn]⟩
    exact Relation.ReflTransGen.tail
      (Relation.ReflTransGen.tail (Relation.ReflTransGen.single s1) s2) s3
  rw [← hUniv]
  refine csSeq_hg hLoc₁ hLoc₂ hP X ?_ hr obs
  intro J hJ o
  rcases hJ with rfl | rfl | rfl
  · rw [hUniv, h12]; exact h2 o
  · rw [hUniv, h1s]; exact h3 o
  · rw [hUniv, h01]; exact h1 o

private noncomputable def patchSub {D : ObsDomain V} (S : Finset V) (x : ∀ v : S, D.Dom v.val)
    (obs : ObsAssign D) : ObsAssign D :=
  fun v => if h : v ∈ S then x ⟨v, h⟩ else obs v

private noncomputable def patchLegSet {L : Type} [DecidableEq L] {D : ObsDomain V}
    (S : Finset L) (I : L → Finset V)
    (x : LegAssign (fun l => ∀ v : I l, D.Dom v.val) S) (obs : ObsAssign D) : ObsAssign D :=
  fun v =>
    if h : ∃ l : S, v ∈ I l.val then
      x (Classical.choose h) ⟨v, Classical.choose_spec h⟩
    else obs v

private lemma patchLegSet_mem {L : Type} [DecidableEq L] {D : ObsDomain V}
    {S : Finset L} {I : L → Finset V}
    (hdisj : ∀ l₁ l₂ : L, l₁ ≠ l₂ → Disjoint (I l₁) (I l₂))
    (x : LegAssign (fun l => ∀ v : I l, D.Dom v.val) S) (obs : ObsAssign D)
    {l : L} (hl : l ∈ S) {v : V} (hv : v ∈ I l) :
    patchLegSet S I x obs v = x ⟨l, hl⟩ ⟨v, hv⟩ := by
  unfold patchLegSet
  have hex : ∃ l' : S, v ∈ I l'.val := ⟨⟨l, hl⟩, hv⟩
  rw [dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  have heq : Classical.choose hex = ⟨l, hl⟩ := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj _ _ (fun h => hne (Subtype.ext h))) hspec hv
  have hval : ∀ (l₁ l₂ : S) (h1 : v ∈ I l₁.val) (h2 : v ∈ I l₂.val),
      l₁ = l₂ → x l₁ ⟨v, h1⟩ = x l₂ ⟨v, h2⟩ := fun l₁ l₂ h1 h2 h => by subst h; rfl
  exact hval _ _ _ _ heq

private lemma patchLegSet_notMem {L : Type} [DecidableEq L] {D : ObsDomain V}
    {S : Finset L} {I : L → Finset V}
    (x : LegAssign (fun l => ∀ v : I l, D.Dom v.val) S) (obs : ObsAssign D)
    {v : V} (hv : v ∉ S.biUnion I) :
    patchLegSet S I x obs v = obs v := by
  unfold patchLegSet
  have hno : ¬ ∃ l' : S, v ∈ I l'.val := by
    rintro ⟨l', hl'⟩; exact hv (Finset.mem_biUnion.mpr ⟨l'.val, l'.2, hl'⟩)
  rw [dite_eq_right hno]

private lemma cs_q_dep_inter {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) (hLoc : IsParentLocal M)
    {F S Msum : Finset V}
    (hdep : (F ∪ TransferCalculus.paSet G F) ∩ Msum ⊆ S)
    {o₁ o₂ : ObsAssign D}
    (hag : ∀ v ∈ S ∪ (Finset.univ \ Msum), o₁ v = o₂ v) :
    M.q F o₁ = M.q F o₂ := by
  apply hLoc F o₁ o₂
  intro v hv
  by_cases hvM : v ∈ Msum
  · have hv' : v ∈ F ∪ TransferCalculus.paSet G F := hv
    exact hag v (Finset.mem_union_left _ (hdep (Finset.mem_inter.mpr ⟨hv', hvM⟩)))
  · exact hag v (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvM⟩))

private lemma csSeq_eq_sum_patchSub {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) (X P : Finset V) (obs : ObsAssign D) :
    csSeq M X P obs =
      ∑ x : (∀ v : (P \ X : Finset V), D.Dom v.val), M.q P (patchSub (P \ X) x obs) := by
  unfold csSeq sumOverSet
  refine Finset.sum_bij (fun o' _ v => o' v.val)
    (fun _ _ => Finset.mem_univ _)
    (fun o₁ ho₁ o₂ ho₂ heq => by
      funext v
      by_cases hv : v ∈ P \ X
      · exact congrFun heq ⟨v, hv⟩
      · have h1 := (Finset.mem_filter.mp ho₁).2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
        have h2 := (Finset.mem_filter.mp ho₂).2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
        exact h1.trans h2.symm)
    (fun x _ => ⟨patchSub (P \ X) x obs,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => by
        have hnot : v ∉ P \ X := (Finset.mem_sdiff.mp hv).2
        simp [patchSub, hnot]⟩,
      funext fun v => by simp [patchSub, v.2]⟩)
    (fun o' ho' => by
      congr 1; funext v
      by_cases hv : v ∈ P \ X
      · simp [patchSub, hv]
      · simp only [patchSub, hv, ↓reduceDIte]
        exact (Finset.mem_filter.mp ho').2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩))

private lemma csSeq_tnHyperGenInv {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {M₁ M₂ : CrossScopeDistrictModel G D} (hLoc₁ : IsParentLocal M₁) (hLoc₂ : IsParentLocal M₂)
    {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {X_T P_T : Finset V}
    (F : E → Finset V) (I : L → Finset V) (inc : E → Finset L)
    (Prem : Finset (Finset E × Finset L))
    (hX_sub : X_T ⊆ P_T)
    (hFp : Finset.univ.biUnion F = P_T)
    (hFdisj : ∀ e₁ e₂ : E, e₁ ≠ e₂ → Disjoint (F e₁) (F e₂))
    (hFlat : ∀ e₁ e₂ : E, e₁ ≠ e₂ → NoCrossLatent G (F e₁) (F e₂))
    (hIp : Finset.univ.biUnion I = P_T \ X_T)
    (hIdisj : ∀ l₁ l₂ : L, l₁ ≠ l₂ → Disjoint (I l₁) (I l₂))
    (hL_cov : Finset.univ.biUnion inc = Finset.univ)
    (hdep : ∀ e : E, (F e ∪ TransferCalculus.paSet G (F e)) ∩ (P_T \ X_T) ⊆ (inc e).biUnion I)
    (hP_Isub : ∀ p ∈ Prem, ((p.1.biUnion inc) \ p.2).biUnion I ⊆ p.1.biUnion F)
    (hP_eq : ∀ p ∈ Prem, ∀ obs,
      csSeq M₁ (p.1.biUnion F \ ((p.1.biUnion inc) \ p.2).biUnion I) (p.1.biUnion F) obs =
      csSeq M₂ (p.1.biUnion F \ ((p.1.biUnion inc) \ p.2).biUnion I) (p.1.biUnion F) obs)
    (hEnt : HyperTNEntails inc Prem)
    (obs : ObsAssign D) :
    csSeq M₁ X_T P_T obs = csSeq M₂ X_T P_T obs := by
  let _ := D.fin; let _ := D.dec
  let LegDom : L → Type := fun l => ∀ v : I l, D.Dom v.val
  let T : CrossScopeDistrictModel G D → ∀ e : E, HNTensor LegDom (inc e) :=
    fun M' e x => M'.q (F e) (patchLegSet (inc e) I x obs)
  have hI_sub_M : ∀ l : L, I l ⊆ P_T \ X_T := fun l =>
    hIp ▸ Finset.subset_biUnion_of_mem I (Finset.mem_univ l)
  have hSub_eval : ∀ (M' : CrossScopeDistrictModel G D) (hLoc' : IsParentLocal M')
      (A : Finset E) (O : Finset L)
      (hIsub : ((A.biUnion inc) \ O).biUnion I ⊆ A.biUnion F) (x : LegAssign LegDom O),
      csSeq M' (A.biUnion F \ ((A.biUnion inc) \ O).biUnion I) (A.biUnion F)
        (patchLegSet O I x obs) =
      evalSubTN inc (T M') A O x := by
    intro M' hLoc' A O hIsub x
    set WA : Finset L := (A.biUnion inc) \ O
    set o0 : ObsAssign D := patchLegSet O I x obs
    rw [csSeq_eq_sum_patchSub]
    have hset : A.biUnion F \ (A.biUnion F \ WA.biUnion I) = WA.biUnion I :=
      Finset.sdiff_sdiff_eq_self hIsub
    let eCast : (∀ v : WA.biUnion I, D.Dom v.val) ≃
        (∀ v : (A.biUnion F \ (A.biUnion F \ WA.biUnion I) : Finset V), D.Dom v.val) :=
      { toFun := fun y v => y ⟨v.val, (Finset.ext_iff.mp hset v.val).mp v.2⟩
        invFun := fun y v => y ⟨v.val, (Finset.ext_iff.mp hset v.val).mpr v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eSplit : LegAssign LegDom WA ≃ (∀ v : WA.biUnion I, D.Dom v.val) :=
      { toFun := fun y v =>
          let hex : ∃ l : WA, v.val ∈ I l.val := by
            rcases Finset.mem_biUnion.mp v.2 with ⟨l, hl, hvl⟩; exact ⟨⟨l, hl⟩, hvl⟩
          y (Classical.choose hex) ⟨v.val, Classical.choose_spec hex⟩
        invFun := fun y l v => y ⟨v.val, Finset.mem_biUnion.mpr ⟨l.val, l.2, v.2⟩⟩
        left_inv := fun y => by
          funext l v; dsimp only
          have hex : ∃ l' : WA, v.val ∈ I l'.val := ⟨l, v.2⟩
          have hspec := Classical.choose_spec hex
          have heq : Classical.choose hex = l := by
            by_contra hne
            exact Finset.disjoint_left.mp (hIdisj _ _ (fun h => hne (Subtype.ext h))) hspec v.2
          have hval : ∀ (l₁ l₂ : WA) (h1 : v.val ∈ I l₁.val) (h2 : v.val ∈ I l₂.val),
              l₁ = l₂ → y l₁ ⟨v.val, h1⟩ = y l₂ ⟨v.val, h2⟩ := fun l₁ l₂ h1 h2 h => by subst h; rfl
          exact hval _ _ _ _ heq
        right_inv := fun y => by funext v; rfl }
    rw [← Equiv.sum_comp (eSplit.trans eCast)]
    unfold evalSubTN
    apply Finset.sum_congr rfl; intro w _
    have hPatch : patchSub (A.biUnion F \ (A.biUnion F \ WA.biUnion I)) ((eSplit.trans eCast) w) o0 =
        patchLegSet WA I w o0 := by
      funext v
      by_cases hv : v ∈ WA.biUnion I
      · rcases Finset.mem_biUnion.mp hv with ⟨l, hl, hvl⟩
        have hv' : v ∈ A.biUnion F \ (A.biUnion F \ WA.biUnion I) := hset.symm ▸ hv
        simp only [patchSub, hv', ↓reduceDIte, Equiv.trans_apply, eCast, eSplit]
        rw [patchLegSet_mem hIdisj w o0 hl hvl]
        have hex : ∃ l' : WA, v ∈ I l'.val := ⟨⟨l, hl⟩, hvl⟩
        have hspec := Classical.choose_spec hex
        have heq : Classical.choose hex = ⟨l, hl⟩ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hIdisj _ _ (fun h => hne (Subtype.ext h))) hspec hvl
        have hval : ∀ (l₁ l₂ : WA) (h1 : v ∈ I l₁.val) (h2 : v ∈ I l₂.val),
            l₁ = l₂ → w l₁ ⟨v, h1⟩ = w l₂ ⟨v, h2⟩ := fun l₁ l₂ h1 h2 h => by subst h; rfl
        exact hval _ _ _ _ heq
      · have hv' : v ∉ A.biUnion F \ (A.biUnion F \ WA.biUnion I) := fun h => hv (hset ▸ h)
        simp only [patchSub, hv', ↓reduceDIte]
        rw [patchLegSet_notMem w o0 hv]
    rw [hPatch, cs_q_biUnion_factor M' A F hFdisj hFlat, ← Finset.prod_coe_sort]
    apply Finset.prod_congr rfl; intro e _
    dsimp only [T]
    apply cs_q_dep_inter M' hLoc' (hdep e.val)
    intro v hv
    rcases Finset.mem_union.mp hv with hvInc | hvOut
    · rcases Finset.mem_biUnion.mp hvInc with ⟨l, hlInc, hvl⟩
      have hlA : l ∈ A.biUnion inc := Finset.mem_biUnion.mpr ⟨e.val, e.2, hlInc⟩
      by_cases hlO : l ∈ O
      · have hvNotWA : v ∉ WA.biUnion I := fun h => by
          rcases Finset.mem_biUnion.mp h with ⟨l', hl'WA, hvl'⟩
          have hne : l' ≠ l := fun h => (Finset.mem_sdiff.mp hl'WA).2 (h ▸ hlO)
          exact Finset.disjoint_left.mp (hIdisj l' l hne) hvl' hvl
        rw [patchLegSet_notMem w o0 hvNotWA]
        dsimp only [o0]
        rw [patchLegSet_mem hIdisj x obs hlO hvl, patchLegSet_mem hIdisj _ obs hlInc hvl]
        simp [hlO]
      · have hlWA : l ∈ WA := Finset.mem_sdiff.mpr ⟨hlA, hlO⟩
        rw [patchLegSet_mem hIdisj w o0 hlWA hvl, patchLegSet_mem hIdisj _ obs hlInc hvl]
        simp [hlO]
    · have hvNotM : v ∉ P_T \ X_T := (Finset.mem_sdiff.mp hvOut).2
      have hnotWA : v ∉ WA.biUnion I := fun h => by
        rcases Finset.mem_biUnion.mp h with ⟨l, _, hvl⟩; exact hvNotM (hI_sub_M l hvl)
      have hnotO : v ∉ O.biUnion I := fun h => by
        rcases Finset.mem_biUnion.mp h with ⟨l, _, hvl⟩; exact hvNotM (hI_sub_M l hvl)
      have hnotInc : v ∉ (inc e.val).biUnion I := fun h => by
        rcases Finset.mem_biUnion.mp h with ⟨l, _, hvl⟩; exact hvNotM (hI_sub_M l hvl)
      rw [patchLegSet_notMem w o0 hnotWA]
      dsimp only [o0]
      rw [patchLegSet_notMem x obs hnotO, patchLegSet_notMem _ obs hnotInc]
  have hPrem : ∀ p ∈ Prem, evalSubTN inc (T M₁) p.1 p.2 = evalSubTN inc (T M₂) p.1 p.2 := by
    intro p hp; funext x
    rw [← hSub_eval M₁ hLoc₁ p.1 p.2 (hP_Isub p hp) x,
        ← hSub_eval M₂ hLoc₂ p.1 p.2 (hP_Isub p hp) x]
    exact hP_eq p hp _
  have hFull_Isub : ((Finset.univ.biUnion inc) \ ∅).biUnion I ⊆ Finset.univ.biUnion F := by
    rw [Finset.sdiff_empty, hL_cov, hIp, hFp]; exact Finset.sdiff_subset
  have hFull_X : Finset.univ.biUnion F \ ((Finset.univ.biUnion inc) \ ∅).biUnion I = X_T := by
    rw [Finset.sdiff_empty, hL_cov, hIp, hFp]; exact Finset.sdiff_sdiff_eq_self hX_sub
  have hPat0 : patchLegSet (∅ : Finset L) I emptyLegAssign obs = obs := by
    funext v; exact patchLegSet_notMem emptyLegAssign obs (by simp)
  have hT1 := hSub_eval M₁ hLoc₁ Finset.univ ∅ hFull_Isub emptyLegAssign
  have hT2 := hSub_eval M₂ hLoc₂ Finset.univ ∅ hFull_Isub emptyLegAssign
  rw [hFull_X, hFp, hPat0] at hT1 hT2
  rw [hT1, hT2]
  exact congrFun (hEnt LegDom (T M₁) (T M₂) hPrem) emptyLegAssign

/-- **Direct Unconditional Soundness of `GeneralTNGenInvDerivable` on Parent-Local
`CrossScopeDistrictModel`s** (valid over ALL finite domains including singletons!). -/
theorem GeneralTNGenInvDerivable.sound_crossScope
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V}
    (h : GeneralTNGenInvDerivable G 𝒟 X P) :
    ∀ (D : ObsDomain V) (M₁ M₂ : CrossScopeDistrictModel G D),
      IsParentLocal M₁ → IsParentLocal M₂ →
      (∀ p ∈ 𝒟, ∀ obs, csQuery M₁ p.1 p.2 obs = csQuery M₂ p.1 p.2 obs) →
      ∀ obs, csSeq M₁ X P obs = csSeq M₂ X P obs := by
  induction h with
  | @input p hp _ =>
    intro D M₁ M₂ _ _ heq obs
    exact heq p hp obs
  | empty P =>
    intro D M₁ M₂ _ _ _ obs
    rw [csSeq_empty, csSeq_empty]
  | @canon_down X P hXP _ ih =>
    intro D M₁ M₂ hLoc₁ hLoc₂ heq obs
    rw [← csSeq_canon M₁ hXP, ← csSeq_canon M₂ hXP]
    exact ih D M₁ M₂ hLoc₁ hLoc₂ heq obs
  | @canon_up X P hXP _ ih =>
    intro D M₁ M₂ hLoc₁ hLoc₂ heq obs
    rw [csSeq_canon M₁ hXP, csSeq_canon M₂ hXP]
    exact ih D M₁ M₂ hLoc₁ hLoc₂ heq obs
  | @r1 X P X' hXP hX'X _ ih =>
    intro D M₁ M₂ hLoc₁ hLoc₂ heq obs
    rw [csSeq_r1 M₁ hXP hX'X, csSeq_r1 M₂ hXP hX'X]
    exact sumOverSet_congr (fun o _ => ih D M₁ M₂ hLoc₁ hLoc₂ heq o)
  | @r2 X P C hXP hAnc _ ih =>
    intro D M₁ M₂ hLoc₁ hLoc₂ heq obs
    exact crossScope_r2_eq hLoc₁ hLoc₂ hXP hAnc
      (latProjCCompOfSet_idem G (P \ X) X C) (ih D M₁ M₂ hLoc₁ hLoc₂ heq) obs
  | @r4 X S₁ S₂ hDisj hNoLat h12 h21 _ _ ihT ih1 =>
    intro D M₁ M₂ hLoc₁ hLoc₂ heq obs
    exact csSeq_r4_eq hLoc₁ hLoc₂ hDisj hNoLat h12 h21
      (ihT D M₁ M₂ hLoc₁ hLoc₂ heq) (ih1 D M₁ M₂ hLoc₁ hLoc₂ heq) obs
  | @r3 A Mid L X hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
    intro D M₁ M₂ hLoc₁ hLoc₂ heq obs
    exact csSeq_r3 hLoc₁ hLoc₂ hAM hAL hML lAM lAL lML
      (ih1 D M₁ M₂ hLoc₁ hLoc₂ heq) (ih2 D M₁ M₂ hLoc₁ hLoc₂ heq)
      (ih3 D M₁ M₂ hLoc₁ hLoc₂ heq) obs
  | @hg ι _ _ S X 𝒥 hP _ hr ih =>
    intro D M₁ M₂ hLoc₁ hLoc₂ heq obs
    exact csSeq_hg hLoc₁ hLoc₂ hP X (fun J hJ o => ih J hJ D M₁ M₂ hLoc₁ hLoc₂ heq o) hr obs
  | tnHyperGenInv F I inc Prem hX hFp hFd hFl hIp hId hLc hdep hPI _ hProof ih =>
    intro D M₁ M₂ hLoc₁ hLoc₂ heq obs
    exact csSeq_tnHyperGenInv hLoc₁ hLoc₂ F I inc Prem hX hFp hFd hFl hIp hId hLc hdep hPI
      (fun p hp o => ih p hp D M₁ M₂ hLoc₁ hLoc₂ heq o) hProof.sound obs

/-- `GeneralTNGenInvIdentifies` implies `CrossScopeIdentifiable` unconditionally over ALL finite
observed domains (including singleton domains!). -/
theorem GeneralTNGenInvIdentifies_implies_CrossScopeIdentifiable
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    (h : GeneralTNGenInvIdentifies G 𝒟 X Y) :
    CrossScopeIdentifiable G 𝒟 X Y :=
  fun D M₁ M₂ hLoc₁ hLoc₂ heq obs =>
    GeneralTNGenInvDerivable.sound_crossScope h D M₁ M₂ hLoc₁ hLoc₂ heq obs

end CrossScopeSoundness

/-! ### Section 1: Finite District-Guard Shrinking & Extraction Engine -/

section DistrictGuardEngine

open scoped BigOperators Classical

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- Target random set `P_T = V \ Y_T`. -/
def dgP_T (Y_T : Finset V) : Finset V := Finset.univ \ Y_T

/-- Canonical target scope `T = An_{V \ Y_T}(X_T)`. -/
def dgT (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V) : Finset V :=
  G.ancIn (dgP_T Y_T) X_T

/-- Target hidden vertices `H = T \ X_T`. -/
def dgH (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V) : Finset V :=
  dgT G X_T Y_T \ X_T

/-- Target ancestral envelope `W = An_V(T)`. -/
def dgW (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V) : Finset V :=
  G.ancIn Finset.univ (dgT G X_T Y_T)

lemma dgT_sub_dgW (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V) :
    dgT G X_T Y_T ⊆ dgW G X_T Y_T :=
  G.subset_ancIn (Finset.subset_univ _)

lemma dgH_sub_dgT (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V) :
    dgH G X_T Y_T ⊆ dgT G X_T Y_T :=
  Finset.sdiff_subset

lemma dgW_ancestral {G : SemiMarkovianGraph V U} {X_T Y_T : Finset V} {x y : V}
    (hy : y ∈ dgW G X_T Y_T) (hdir : G.dir x y) : x ∈ dgW G X_T Y_T :=
  G.ancIn_closed (Finset.mem_univ x) hy hdir

lemma dgH_exists_child_in_dgT {G : SemiMarkovianGraph V U} {X_T Y_T : Finset V}
    {h : V} (hh : h ∈ dgH G X_T Y_T) :
    ∃ c ∈ dgT G X_T Y_T, G.dir h c := by
  obtain ⟨hhT, hhNotX⟩ := Finset.mem_sdiff.mp hh
  rcases G.mem_ancIn_iff.mp hhT with ⟨x, hx, _, hpath⟩
  have hxX : x ∈ X_T := (Finset.mem_inter.mp hx).1
  rcases Relation.ReflTransGen.cases_head hpath with rfl | ⟨c, hhc, hcx⟩
  · exact absurd hxX hhNotX
  · exact ⟨c, G.mem_ancIn_iff.mpr ⟨x, hx, hhc.2.1, hcx⟩, hhc.2.2⟩

/-- Target district sites `E = G.ccomps T`. -/
abbrev DgE (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V) : Type :=
  { S : Finset V // S ∈ G.ccomps (dgT G X_T Y_T) }

/-- Target hidden legs `L = H = T \ X_T`. -/
abbrev DgL (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V) : Type :=
  { h : V // h ∈ dgH G X_T Y_T }

/-- Factor vertex block of a target district site. -/
def dgF {G : SemiMarkovianGraph V U} {X_T Y_T : Finset V} (e : DgE G X_T Y_T) : Finset V := e.1

/-- Singleton vertex set of a target hidden leg. -/
def dgI {G : SemiMarkovianGraph V U} {X_T Y_T : Finset V} (l : DgL G X_T Y_T) : Finset V := {l.1}

/-- Hypergraph incidence `I(S) = H ∩ (S ∪ pa(S))` on `(DgE, DgL)`. -/
def dgInc (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V)
    (e : DgE G X_T Y_T) : Finset (DgL G X_T Y_T) :=
  Finset.univ.filter (fun l => l.1 ∈ dgF e ∪ TransferCalculus.paSet G (dgF e))

/-- Open legs of a site union `A_E` when reporting `C`: `I(A_E) \ (A \ C)`. -/
def dgOpen (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V)
    (A_E : Finset (DgE G X_T Y_T)) (C : Finset V) : Finset (DgL G X_T Y_T) :=
  (A_E.biUnion (dgInc G X_T Y_T)).filter (fun l => l.1 ∉ A_E.biUnion dgF \ C)

lemma dgF_biUnion_univ (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V) :
    Finset.univ.biUnion (dgF (G := G) (X_T := X_T) (Y_T := Y_T)) = dgT G X_T Y_T := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, dgF]
  constructor
  · rintro ⟨⟨S, hS⟩, hvS⟩
    rcases Finset.mem_image.mp hS with ⟨x, _, rfl⟩
    exact G.ccompOf_subset _ x hvS
  · intro hvT
    exact ⟨⟨G.ccompOf (dgT G X_T Y_T) v, Finset.mem_image.mpr ⟨v, hvT, rfl⟩⟩,
      G.mem_ccompOf_self hvT⟩

lemma dgF_pairwise_disjoint (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V)
    (e₁ e₂ : DgE G X_T Y_T) (hne : e₁ ≠ e₂) :
    Disjoint (dgF e₁) (dgF e₂) := by
  rcases Finset.mem_image.mp e₁.2 with ⟨x₁, _, hx₁⟩
  rcases Finset.mem_image.mp e₂.2 with ⟨x₂, _, hx₂⟩
  rcases G.ccompOf_disjoint_or_eq (dgT G X_T Y_T) x₁ x₂ with hEq | hDisj
  · exact absurd (Subtype.ext (hx₁.symm.trans (hEq.trans hx₂))) hne
  · rwa [hx₁, hx₂] at hDisj

lemma dgF_pairwise_noCrossLatent (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V)
    (e₁ e₂ : DgE G X_T Y_T) (hne : e₁ ≠ e₂) :
    NoCrossLatent G (dgF e₁) (dgF e₂) := by
  rintro u ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩
  have hDisj := dgF_pairwise_disjoint G X_T Y_T e₁ e₂ hne
  have hbT : b ∈ dgT G X_T Y_T := by
    rcases Finset.mem_image.mp e₂.2 with ⟨x₂, _, hx₂⟩
    exact G.ccompOf_subset _ x₂ (hx₂ ▸ hb)
  have hbNot1 : b ∈ dgT G X_T Y_T \ dgF e₁ :=
    Finset.mem_sdiff.mpr ⟨hbT, fun h => Finset.disjoint_left.mp hDisj h hb⟩
  have hne_ab : a ≠ b := fun h => Finset.disjoint_left.mp hDisj ha (h ▸ hb)
  rcases hua with h1 | h1 <;> rcases hub with h2 | h2
  · exact hne_ab (h1.symm.trans h2)
  · exact G.ccomp_no_cross_confounder e₁.2 ha hbNot1 (Or.inl ⟨h1, h2⟩)
  · exact G.ccomp_no_cross_confounder e₁.2 ha hbNot1 (Or.inr ⟨h2, h1⟩)
  · exact hne_ab (h1.symm.trans h2)

lemma dgF_isSingleCComp {G : SemiMarkovianGraph V U} {X_T Y_T : Finset V}
    (e : DgE G X_T Y_T) : G.IsSingleCComp (dgF e) := by
  rcases Finset.mem_image.mp e.2 with ⟨x, hx, hxEq⟩
  dsimp only [dgF]
  rw [← hxEq]
  exact G.ccompOf_isSingleCComp hx

lemma dgI_biUnion_univ (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V) :
    Finset.univ.biUnion (dgI (G := G) (X_T := X_T) (Y_T := Y_T)) = dgH G X_T Y_T := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, dgI, Finset.mem_singleton]
  exact ⟨fun ⟨l, hl⟩ => hl ▸ l.2, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩

lemma dgI_pairwise_disjoint (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V)
    (l₁ l₂ : DgL G X_T Y_T) (hne : l₁ ≠ l₂) :
    Disjoint (dgI l₁) (dgI l₂) := by
  simp only [dgI, Finset.disjoint_singleton]
  exact fun h => hne (Subtype.ext h)

lemma dgInc_biUnion_univ (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V) :
    Finset.univ.biUnion (dgInc G X_T Y_T) = Finset.univ := by
  ext l
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, dgInc, Finset.mem_filter]
  have hlT : l.1 ∈ dgT G X_T Y_T := dgH_sub_dgT G X_T Y_T l.2
  refine ⟨⟨G.ccompOf (dgT G X_T Y_T) l.1, Finset.mem_image.mpr ⟨l.1, hlT, rfl⟩⟩, ?_⟩
  exact Finset.mem_union_left _ (G.mem_ccompOf_self hlT)

lemma dgInc_dep (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V) (e : DgE G X_T Y_T) :
    (dgF e ∪ TransferCalculus.paSet G (dgF e)) ∩ dgH G X_T Y_T ⊆
      (dgInc G X_T Y_T e).biUnion dgI := by
  intro v hv
  obtain ⟨hvFP, hvH⟩ := Finset.mem_inter.mp hv
  refine Finset.mem_biUnion.mpr ⟨⟨v, hvH⟩, ?_, Finset.mem_singleton_self v⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvFP⟩

/-- Character-parity survival test for a site subset `A_E` in an original input `p = (O, Y)`. -/
def DgSurvives (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V)
    (p : Finset V × Finset V) (A_E : Finset (DgE G X_T Y_T)) : Prop :=
  let T := dgT G X_T Y_T
  let H := dgH G X_T Y_T
  let W := dgW G X_T Y_T
  let Q := W \ p.2
  let J₀ := p.1 ∩ W
  let A := A_E.biUnion dgF
  A_E.Nonempty ∧
  A ⊆ Q ∧
  (∀ w ∈ H ∩ (Q \ J₀), ∀ c ∈ T, G.dir w c → (w ∈ A ↔ c ∈ A)) ∧
  (∀ w ∈ (Q \ J₀) \ H, w ∉ A ∧ ∀ c ∈ A, ¬ G.dir w c)

lemma dgSurvives_A_nonempty {G : SemiMarkovianGraph V U} {X_T Y_T : Finset V}
    {p : Finset V × Finset V} {A_E : Finset (DgE G X_T Y_T)}
    (hS : DgSurvives G X_T Y_T p A_E) : (A_E.biUnion dgF).Nonempty := by
  rcases hS.1 with ⟨e, he⟩
  rcases (dgF_isSingleCComp e).1 with ⟨v, hv⟩
  exact ⟨v, Finset.mem_biUnion.mpr ⟨e, he, hv⟩⟩

lemma dgSurvives_A_sub_T {G : SemiMarkovianGraph V U} {X_T Y_T : Finset V}
    (A_E : Finset (DgE G X_T Y_T)) :
    A_E.biUnion dgF ⊆ dgT G X_T Y_T := by
  intro v hv
  rw [← dgF_biUnion_univ G X_T Y_T]
  rcases Finset.mem_biUnion.mp hv with ⟨e, _, hve⟩
  exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, hve⟩

lemma dgSurvives_no_hidden_parent {G : SemiMarkovianGraph V U} {X_T Y_T : Finset V}
    {p : Finset V × Finset V} {A_E : Finset (DgE G X_T Y_T)}
    (hS : DgSurvives G X_T Y_T p A_E)
    {w c : V} (hw : w ∈ (dgW G X_T Y_T \ p.2) \ (p.1 ∩ dgW G X_T Y_T))
    (hc : c ∈ A_E.biUnion dgF) (hdir : G.dir w c) :
    w ∈ A_E.biUnion dgF := by
  by_cases hwH : w ∈ dgH G X_T Y_T
  · exact (hS.2.2.1 w (Finset.mem_inter.mpr ⟨hwH, hw⟩) c (dgSurvives_A_sub_T A_E hc) hdir).mpr hc
  · exact absurd hdir ((hS.2.2.2 w (Finset.mem_sdiff.mpr ⟨hw, hwH⟩)).2 c hc)

lemma dgSurvives_sdiff_sub_H {G : SemiMarkovianGraph V U} {X_T Y_T : Finset V}
    {p : Finset V × Finset V} {A_E : Finset (DgE G X_T Y_T)}
    (hS : DgSurvives G X_T Y_T p A_E) :
    A_E.biUnion dgF \ (A_E.biUnion dgF ∩ (p.1 ∩ dgW G X_T Y_T)) ⊆ dgH G X_T Y_T := by
  intro v hv
  obtain ⟨hvA, hvNotC⟩ := Finset.mem_sdiff.mp hv
  have hvNotJ : v ∉ p.1 ∩ dgW G X_T Y_T := fun h => hvNotC (Finset.mem_inter.mpr ⟨hvA, h⟩)
  have hvQJ : v ∈ (dgW G X_T Y_T \ p.2) \ (p.1 ∩ dgW G X_T Y_T) :=
    Finset.mem_sdiff.mpr ⟨hS.2.1 hvA, hvNotJ⟩
  by_contra hvNotH
  exact (hS.2.2.2 v (Finset.mem_sdiff.mpr ⟨hvQJ, hvNotH⟩)).1 hvA

/-- Every selected vertex `v ∈ A` reaches `C = A ∩ J₀` along a directed path whose non-final
vertices all lie in `A \ C`. -/
lemma dgSurvives_reach_C_via_selected {G : SemiMarkovianGraph V U} {X_T Y_T : Finset V}
    {p : Finset V × Finset V} {A_E : Finset (DgE G X_T Y_T)}
    (hS : DgSurvives G X_T Y_T p A_E) :
    let A := A_E.biUnion dgF
    let C := A ∩ (p.1 ∩ dgW G X_T Y_T)
    ∀ v ∈ A, ∃ c ∈ C, reachVia G (A \ C) v c := by
  intro A C
  rcases G.exists_topo_list Finset.univ with ⟨L, _, hLmem, hLord⟩
  have hInd : ∀ n : ℕ, ∀ v ∈ A, L.length - L.idxOf v ≤ n → ∃ c ∈ C, reachVia G (A \ C) v c := by
    intro n
    induction n with
    | zero =>
      intro v hvA hle
      have hvL : v ∈ L := (hLmem v).mpr (Finset.mem_univ v)
      have hlt : L.idxOf v < L.length := List.idxOf_lt_length_iff.mpr hvL
      omega
    | succ n ih =>
      intro v hvA hle
      by_cases hvC : v ∈ C
      · exact ⟨v, hvC, Relation.ReflTransGen.refl⟩
      · have hvH : v ∈ dgH G X_T Y_T :=
          dgSurvives_sdiff_sub_H hS (Finset.mem_sdiff.mpr ⟨hvA, hvC⟩)
        rcases dgH_exists_child_in_dgT hvH with ⟨w, hwT, hvw⟩
        have hvNotJ : v ∉ p.1 ∩ dgW G X_T Y_T := fun h => hvC (Finset.mem_inter.mpr ⟨hvA, h⟩)
        have hvQJ : v ∈ (dgW G X_T Y_T \ p.2) \ (p.1 ∩ dgW G X_T Y_T) :=
          Finset.mem_sdiff.mpr ⟨hS.2.1 hvA, hvNotJ⟩
        have hwA : w ∈ A :=
          (hS.2.2.1 v (Finset.mem_inter.mpr ⟨hvH, hvQJ⟩) w hwT hvw).mp hvA
        have hvL : v ∈ L := (hLmem v).mpr (Finset.mem_univ v)
        have hwL : w ∈ L := (hLmem w).mpr (Finset.mem_univ w)
        have hvIdx : L.idxOf v < L.length := List.idxOf_lt_length_iff.mpr hvL
        have hwIdx : L.idxOf w < L.length := List.idxOf_lt_length_iff.mpr hwL
        have hlt : L.idxOf v < L.idxOf w := by
          have hget_v : L[L.idxOf v]'hvIdx = v := List.getElem_idxOf hvIdx
          have hget_w : L[L.idxOf w]'hwIdx = w := List.getElem_idxOf hwIdx
          exact hLord (L.idxOf v) (L.idxOf w) hvIdx hwIdx (by rwa [hget_v, hget_w])
        rcases ih w hwA (by omega) with ⟨c, hcC, hwc⟩
        exact ⟨c, hcC, Relation.ReflTransGen.head ⟨Finset.mem_sdiff.mpr ⟨hvA, hvC⟩, hvw⟩ hwc⟩
  intro v hvA
  exact hInd L.length v hvA (Nat.sub_le _ _)

lemma dgSurvives_A_sub_K0 {G : SemiMarkovianGraph V U} {X_T Y_T : Finset V}
    {p : Finset V × Finset V} {A_E : Finset (DgE G X_T Y_T)}
    (hS : DgSurvives G X_T Y_T p A_E) :
    A_E.biUnion dgF ⊆ G.ancIn (dgW G X_T Y_T \ p.2) (p.1 ∩ dgW G X_T Y_T) := by
  set Q := dgW G X_T Y_T \ p.2
  set J₀ := p.1 ∩ dgW G X_T Y_T
  set A := A_E.biUnion dgF
  set C := A ∩ J₀
  intro v hvA
  rcases dgSurvives_reach_C_via_selected hS v hvA with ⟨c, hcC, hvc⟩
  have hcA : c ∈ A := (Finset.mem_inter.mp hcC).1
  have hcJ : c ∈ J₀ := (Finset.mem_inter.mp hcC).2
  have hpath : Relation.ReflTransGen (G.dirIn Q) v c := by
    refine Relation.ReflTransGen.head_induction_on hvc Relation.ReflTransGen.refl ?_
    intro x y ⟨hxAC, hxy⟩ hyc ih
    have hxQ : x ∈ Q := hS.2.1 (Finset.mem_sdiff.mp hxAC).1
    have hyQ : y ∈ Q := by
      rcases Relation.ReflTransGen.cases_head hyc with rfl | ⟨_, ⟨hyAC, _⟩, _⟩
      · exact hS.2.1 hcA
      · exact hS.2.1 (Finset.mem_sdiff.mp hyAC).1
    exact Relation.ReflTransGen.head ⟨hxQ, hyQ, hxy⟩ ih
  exact G.mem_ancIn_iff.mpr ⟨c, Finset.mem_inter.mpr ⟨hcJ, hS.2.1 hcA⟩, hS.2.1 hvA, hpath⟩

lemma dgSurvives_C_nonempty {G : SemiMarkovianGraph V U} {X_T Y_T : Finset V}
    {p : Finset V × Finset V} {A_E : Finset (DgE G X_T Y_T)}
    (hS : DgSurvives G X_T Y_T p A_E) :
    (A_E.biUnion dgF ∩ (p.1 ∩ dgW G X_T Y_T)).Nonempty := by
  rcases dgSurvives_A_nonempty hS with ⟨v, hv⟩
  rcases dgSurvives_reach_C_via_selected hS v hv with ⟨c, hcC, _⟩
  exact ⟨c, hcC⟩

lemma dgOpen_internal_eq {G : SemiMarkovianGraph V U} {X_T Y_T : Finset V}
    {p : Finset V × Finset V} {A_E : Finset (DgE G X_T Y_T)}
    (hS : DgSurvives G X_T Y_T p A_E) :
    let A := A_E.biUnion dgF
    let C := A ∩ (p.1 ∩ dgW G X_T Y_T)
    ((A_E.biUnion (dgInc G X_T Y_T)) \ dgOpen G X_T Y_T A_E C).biUnion dgI = A \ C := by
  intro A C
  ext v
  constructor
  · intro hv
    rcases Finset.mem_biUnion.mp hv with ⟨l, hl, hvl⟩
    have hEq : v = l.1 := Finset.mem_singleton.mp hvl
    subst hEq
    obtain ⟨hlA, hlNotO⟩ := Finset.mem_sdiff.mp hl
    by_contra hNotAC
    exact hlNotO (Finset.mem_filter.mpr ⟨hlA, hNotAC⟩)
  · intro hvAC
    have hvH : v ∈ dgH G X_T Y_T := dgSurvives_sdiff_sub_H hS hvAC
    have hvA : v ∈ A := (Finset.mem_sdiff.mp hvAC).1
    rcases Finset.mem_biUnion.mp hvA with ⟨e, heA, hve⟩
    refine Finset.mem_biUnion.mpr ⟨⟨v, hvH⟩, Finset.mem_sdiff.mpr ⟨?_, fun hO => (Finset.mem_filter.mp hO).2 hvAC⟩,
      Finset.mem_singleton_self v⟩
    exact Finset.mem_biUnion.mpr ⟨e, heA, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.mem_union_left _ hve⟩⟩

/-! #### Decreasing `(J, K)` Stabilization Loop -/

/-- One step of the district-guard shrinking operation keeping `C` fixed:
`D = latProjCCompOfSet G (K \ J) J C`, `L = latProjBlock G (K \ J) D`,
`K' = G.ancIn L C`, `J' = D ∩ K'`. -/
noncomputable def shrinkStep (G : SemiMarkovianGraph V U) (C : Finset V)
    (JK : Finset V × Finset V) : Finset V × Finset V :=
  let J := JK.1
  let K := JK.2
  let D := PGIDHorizon.latProjCCompOfSet G (K \ J) J C
  let L := latProjBlock G (K \ J) D
  let K' := G.ancIn L C
  let J' := D ∩ K'
  (J', K')

/-- Iterate `shrinkStep G C` until stabilization (`|V| + 1` steps suffice). -/
noncomputable def stabilize (G : SemiMarkovianGraph V U) (C J₀ K₀ : Finset V) :
    Finset V × Finset V :=
  (shrinkStep G C)^[Fintype.card V + 1] (J₀, K₀)

/-- Loop invariant preserved by `shrinkStep`. -/
structure ShrinkInv (G : SemiMarkovianGraph V U) (Q J₀ A C J K : Finset V) : Prop where
  A_sub_K : A ⊆ K
  K_sub_Q : K ⊆ Q
  J_eq_inter : J = J₀ ∩ K
  anc_eq : G.ancIn K J = K

private lemma shrinkInv_init {G : SemiMarkovianGraph V U} {X_T Y_T : Finset V}
    {p : Finset V × Finset V} (hpDisj : Disjoint p.1 p.2)
    {A_E : Finset (DgE G X_T Y_T)} (hS : DgSurvives G X_T Y_T p A_E) :
    let W := dgW G X_T Y_T
    let Q := W \ p.2
    let J₀ := p.1 ∩ W
    let K₀ := G.ancIn Q J₀
    let A := A_E.biUnion dgF
    let C := A ∩ J₀
    ShrinkInv G Q J₀ A C J₀ K₀ := by
  intro W Q J₀ K₀ A C
  have hJ₀Q : J₀ ⊆ Q := fun v hv =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hv).2,
      Finset.disjoint_left.mp hpDisj (Finset.mem_inter.mp hv).1⟩
  refine ⟨dgSurvives_A_sub_K0 hS, G.ancIn_subset Q J₀, ?_, PGIDHorizon.ancIn_ancIn G Q J₀⟩
  exact (Finset.inter_eq_left.mpr (G.subset_ancIn hJ₀Q)).symm

private lemma shrinkStep_preserves {G : SemiMarkovianGraph V U} {X_T Y_T : Finset V}
    {p : Finset V × Finset V} {A_E : Finset (DgE G X_T Y_T)}
    (hS : DgSurvives G X_T Y_T p A_E)
    {J K : Finset V}
    (hInv : ShrinkInv G (dgW G X_T Y_T \ p.2) (p.1 ∩ dgW G X_T Y_T)
      (A_E.biUnion dgF) (A_E.biUnion dgF ∩ (p.1 ∩ dgW G X_T Y_T)) J K) :
    let W := dgW G X_T Y_T
    let Q := W \ p.2
    let J₀ := p.1 ∩ W
    let A := A_E.biUnion dgF
    let C := A ∩ J₀
    let JK' := shrinkStep G C (J, K)
    ShrinkInv G Q J₀ A C JK'.1 JK'.2 ∧ JK'.2 ⊆ K := by
  intro W Q J₀ A C JK'
  set D := PGIDHorizon.latProjCCompOfSet G (K \ J) J C
  set L := latProjBlock G (K \ J) D
  set K' := G.ancIn L C
  set J' := D ∩ K'
  have hJK : J ⊆ K := hInv.J_eq_inter ▸ Finset.inter_subset_right
  have hC_sub_A : C ⊆ A := Finset.inter_subset_left
  have hC_sub_J : C ⊆ J := by
    rw [hInv.J_eq_inter]
    exact Finset.subset_inter Finset.inter_subset_right (hC_sub_A.trans hInv.A_sub_K)
  have hC_sub_D : C ⊆ D := PGIDHorizon.subset_latProjCCompOfSet G hC_sub_J
  have hD_sub_J : D ⊆ J := PGIDHorizon.latProjCCompOfSet_subset G (K \ J) J C
  have hL_sub_K : L ⊆ K := by
    intro v hv
    simp only [L, latProjBlock, Finset.mem_union, Finset.mem_filter] at hv
    rcases hv with hvD | ⟨hvKJ, _⟩
    · exact hJK (hD_sub_J hvD)
    · exact (Finset.mem_sdiff.mp hvKJ).1
  have hL_inter_J : L ∩ J = D := by
    ext v
    simp only [L, latProjBlock, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨hvD | ⟨⟨_, hvNotJ⟩, _⟩, hvJ⟩
      · exact hvD
      · exact absurd hvJ hvNotJ
    · intro hvD; exact ⟨Or.inl hvD, hD_sub_J hvD⟩
  have hAC_sub_KJ : A \ C ⊆ K \ J := by
    intro v hv
    obtain ⟨hvA, hvNotC⟩ := Finset.mem_sdiff.mp hv
    refine Finset.mem_sdiff.mpr ⟨hInv.A_sub_K hvA, fun hvJ => hvNotC ?_⟩
    exact Finset.mem_inter.mpr ⟨hvA, (Finset.mem_inter.mp (hInv.J_eq_inter ▸ hvJ)).1⟩
  have hA_sub_L : A ⊆ L := by
    intro v hvA
    by_cases hvC : v ∈ C
    · exact PGIDHorizon.subset_latProjBlock G (K \ J) D (hC_sub_D hvC)
    · rcases dgSurvives_reach_C_via_selected hS v hvA with ⟨c, hcC, hvc⟩
      simp only [L, latProjBlock, Finset.mem_union, Finset.mem_filter]
      right
      refine ⟨hAC_sub_KJ (Finset.mem_sdiff.mpr ⟨hvA, hvC⟩), c, hC_sub_D hcC,
        PGIDHorizon.reachVia_mono G hAC_sub_KJ hvc⟩
  have hK'_sub_L : K' ⊆ L := G.ancIn_subset L C
  have hK'_sub_K : K' ⊆ K := hK'_sub_L.trans hL_sub_K
  have hA_sub_K' : A ⊆ K' := by
    intro v hvA
    rcases dgSurvives_reach_C_via_selected hS v hvA with ⟨c, hcC, hvc⟩
    have hpath : Relation.ReflTransGen (G.dirIn L) v c := by
      refine Relation.ReflTransGen.head_induction_on hvc Relation.ReflTransGen.refl ?_
      intro x y ⟨hxAC, hxy⟩ hyc ih
      have hxL : x ∈ L := hA_sub_L (Finset.mem_sdiff.mp hxAC).1
      have hyL : y ∈ L := by
        rcases Relation.ReflTransGen.cases_head hyc with rfl | ⟨_, ⟨hyAC, _⟩, _⟩
        · exact hA_sub_L (hC_sub_A hcC)
        · exact hA_sub_L (Finset.mem_sdiff.mp hyAC).1
      exact Relation.ReflTransGen.head ⟨hxL, hyL, hxy⟩ ih
    exact G.mem_ancIn_iff.mpr ⟨c, Finset.mem_inter.mpr ⟨hcC, hA_sub_L (hC_sub_A hcC)⟩,
      hA_sub_L hvA, hpath⟩
  have hJ'_eq : J' = J₀ ∩ K' := by
    ext v
    simp only [J', Finset.mem_inter]
    constructor
    · rintro ⟨hvD, hvK'⟩
      have hvJ : v ∈ J := hD_sub_J hvD
      exact ⟨(Finset.mem_inter.mp (hInv.J_eq_inter ▸ hvJ)).1, hvK'⟩
    · rintro ⟨hvJ₀, hvK'⟩
      have hvJ : v ∈ J := hInv.J_eq_inter.symm ▸ Finset.mem_inter.mpr ⟨hvJ₀, hK'_sub_K hvK'⟩
      exact ⟨hL_inter_J ▸ Finset.mem_inter.mpr ⟨hK'_sub_L hvK', hvJ⟩, hvK'⟩
  have hC_sub_J' : C ⊆ J' := Finset.subset_inter hC_sub_D (hC_sub_A.trans hA_sub_K')
  have hAnc' : G.ancIn K' J' = K' := by
    apply Finset.Subset.antisymm (G.ancIn_subset K' J')
    calc K' = G.ancIn K' C := (PGIDHorizon.ancIn_ancIn G L C).symm
      _ ⊆ G.ancIn K' J' := G.ancIn_mono_right K' hC_sub_J'
  exact ⟨⟨hA_sub_K', hK'_sub_K.trans hInv.K_sub_Q, hJ'_eq, hAnc'⟩, hK'_sub_K⟩

private lemma iter_fixpoint_of_inv {α : Type} [Fintype α]
    (f : Finset α × Finset α → Finset α × Finset α)
    (P : Finset α → Finset α → Prop) (J₀ K₀ : Finset α)
    (h0 : P J₀ K₀)
    (hstep : ∀ q, P q.1 q.2 → P (f q).1 (f q).2 ∧ (f q).2 ⊆ q.2)
    (hJdet : ∀ q₁ q₂ : Finset α × Finset α, P q₁.1 q₁.2 → P q₂.1 q₂.2 → q₁.2 = q₂.2 → q₁.1 = q₂.1) :
    let JK := f^[Fintype.card α + 1] (J₀, K₀)
    P JK.1 JK.2 ∧ f JK = JK := by
  have hStepInv : ∀ k : ℕ,
      P (f^[k] (J₀, K₀)).1 (f^[k] (J₀, K₀)).2 ∧
      (f^[k + 1] (J₀, K₀)).2 ⊆ (f^[k] (J₀, K₀)).2 := by
    intro k
    induction k with
    | zero => exact ⟨h0, (hstep (J₀, K₀) h0).2⟩
    | succ k ih =>
      have h1 := (hstep (f^[k] (J₀, K₀)) ih.1).1
      have h2 := (hstep (f (f^[k] (J₀, K₀))) h1).2
      rw [Function.iterate_succ_apply']
      refine ⟨h1, ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact h2
  have hFix_of_eq : ∀ k : ℕ, (f^[k + 1] (J₀, K₀)).2 = (f^[k] (J₀, K₀)).2 →
      f (f^[k] (J₀, K₀)) = f^[k] (J₀, K₀) := by
    intro k hEq
    have hInv_k := (hStepInv k).1
    have hInv_k1 := (hStepInv (k + 1)).1
    rw [Function.iterate_succ_apply'] at hEq hInv_k1
    ext1
    · exact hJdet _ _ hInv_k1 hInv_k hEq
    · exact hEq
  have hexFix : ∃ k ≤ Fintype.card α, f (f^[k] (J₀, K₀)) = f^[k] (J₀, K₀) := by
    by_contra hno
    push Not at hno
    have hStrict : ∀ k ≤ Fintype.card α,
        (f^[k + 1] (J₀, K₀)).2.card + 1 ≤ (f^[k] (J₀, K₀)).2.card := by
      intro k hk
      have hSub := (hStepInv k).2
      have hNe : (f^[k + 1] (J₀, K₀)).2 ≠ (f^[k] (J₀, K₀)).2 :=
        fun h => hno k hk (hFix_of_eq k h)
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSub, hNe⟩)
    have hDrop : ∀ k ≤ Fintype.card α + 1,
        (f^[k] (J₀, K₀)).2.card + k ≤ K₀.card := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : k ≤ Fintype.card α := Nat.le_of_succ_le_succ hk
        have h1 := ih (Nat.le_succ_of_le hk')
        have h2 := hStrict k hk'
        omega
    have hEnd := hDrop (Fintype.card α + 1) le_rfl
    have hCard : K₀.card ≤ Fintype.card α := Finset.card_le_univ K₀
    omega
  rcases hexFix with ⟨k, hk, hfix⟩
  have hIter : ∀ m : ℕ, f^[k + m] (J₀, K₀) = f^[k] (J₀, K₀) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, hfix]
  have hm : Fintype.card α + 1 = k + (Fintype.card α + 1 - k) := (Nat.add_sub_cancel' (by omega)).symm
  dsimp only
  rw [hm, hIter]
  exact ⟨(hStepInv k).1, hfix⟩

private lemma stabilize_inv_and_fixpoint {G : SemiMarkovianGraph V U} {X_T Y_T : Finset V}
    {p : Finset V × Finset V} (hpDisj : Disjoint p.1 p.2)
    {A_E : Finset (DgE G X_T Y_T)} (hS : DgSurvives G X_T Y_T p A_E) :
    let W := dgW G X_T Y_T
    let Q := W \ p.2
    let J₀ := p.1 ∩ W
    let K₀ := G.ancIn Q J₀
    let A := A_E.biUnion dgF
    let C := A ∩ J₀
    let JK := stabilize G C J₀ K₀
    ShrinkInv G Q J₀ A C JK.1 JK.2 ∧ shrinkStep G C JK = JK := by
  intro W Q J₀ K₀ A C
  exact iter_fixpoint_of_inv (shrinkStep G C) (ShrinkInv G Q J₀ A C) J₀ K₀
    (shrinkInv_init hpDisj hS)
    (fun q hq => shrinkStep_preserves hS hq)
    (fun q₁ q₂ h1 h2 hEq => by rw [h1.J_eq_inter, h2.J_eq_inter, hEq])

/-- **Headline 1a**: At stabilization, `J_∞ = K_∞ ∩ O` (no original report ever becomes a hidden
intermediate in a retained path!). -/
theorem stabilize_reports_eq_inter {G : SemiMarkovianGraph V U} {X_T Y_T : Finset V}
    {p : Finset V × Finset V} (hpDisj : Disjoint p.1 p.2)
    {A_E : Finset (DgE G X_T Y_T)} (hS : DgSurvives G X_T Y_T p A_E) :
    let W := dgW G X_T Y_T
    let J₀ := p.1 ∩ W
    let K₀ := G.ancIn (W \ p.2) J₀
    let C := A_E.biUnion dgF ∩ J₀
    let JK := stabilize G C J₀ K₀
    JK.1 = JK.2 ∩ p.1 := by
  intro W J₀ K₀ C JK
  have hInv := (stabilize_inv_and_fixpoint hpDisj hS).1
  rw [hInv.J_eq_inter]
  ext v; simp only [Finset.mem_inter]
  constructor
  · rintro ⟨⟨hvO, _⟩, hvK⟩; exact ⟨hvK, hvO⟩
  · rintro ⟨hvK, hvO⟩; exact ⟨⟨hvO, (Finset.mem_sdiff.mp (hInv.K_sub_Q hvK)).1⟩, hvK⟩

private lemma ancIn_sdiff_W_eq {G : SemiMarkovianGraph V U} {X_T Y_T : Finset V}
    {Y J₀ : Finset V} (hJ₀W : J₀ ⊆ dgW G X_T Y_T) :
    G.ancIn (Finset.univ \ Y) J₀ = G.ancIn (dgW G X_T Y_T \ Y) J₀ := by
  apply Finset.Subset.antisymm
  · intro v hv
    rcases G.mem_ancIn_iff.mp hv with ⟨y, hy, _, hpath⟩
    have hyJ : y ∈ J₀ := (Finset.mem_inter.mp hy).1
    have hyY : y ∈ Finset.univ \ Y := (Finset.mem_inter.mp hy).2
    have hstay : ∀ a, Relation.ReflTransGen (G.dirIn (Finset.univ \ Y)) a y →
        a ∈ dgW G X_T Y_T \ Y ∧ Relation.ReflTransGen (G.dirIn (dgW G X_T Y_T \ Y)) a y := by
      intro a hp
      refine Relation.ReflTransGen.head_induction_on hp ?_ ?_
      · exact ⟨Finset.mem_sdiff.mpr ⟨hJ₀W hyJ, (Finset.mem_sdiff.mp hyY).2⟩, Relation.ReflTransGen.refl⟩
      · intro a b hab _ ih
        have haW : a ∈ dgW G X_T Y_T := dgW_ancestral (Finset.mem_sdiff.mp ih.1).1 hab.2.2
        have haWY : a ∈ dgW G X_T Y_T \ Y := Finset.mem_sdiff.mpr ⟨haW, (Finset.mem_sdiff.mp hab.1).2⟩
        exact ⟨haWY, Relation.ReflTransGen.head ⟨haWY, ih.1, hab.2.2⟩ ih.2⟩
    rcases hstay v hpath with ⟨hvWY, hpath'⟩
    exact G.mem_ancIn_iff.mpr ⟨y, Finset.mem_inter.mpr ⟨hyJ,
      Finset.mem_sdiff.mpr ⟨hJ₀W hyJ, (Finset.mem_sdiff.mp hyY).2⟩⟩, hvWY, hpath'⟩
  · intro v hv
    rcases G.mem_ancIn_iff.mp hv with ⟨y, hy, hvWY, hpath⟩
    have hsub : dgW G X_T Y_T \ Y ⊆ Finset.univ \ Y :=
      Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl
    exact G.mem_ancIn_iff.mpr ⟨y, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1,
      hsub (Finset.mem_inter.mp hy).2⟩, hsub hvWY,
      Relation.ReflTransGen.mono (fun _ _ h => G.dirIn_mono hsub h) _ _ hpath⟩

private lemma shrinkStep_derivable {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X_T Y_T : Finset V} {p : Finset V × Finset V} (hp : p ∈ 𝒟) (hpDisj : Disjoint p.1 p.2)
    {A_E : Finset (DgE G X_T Y_T)} (hS : DgSurvives G X_T Y_T p A_E) (k : ℕ) :
    let W := dgW G X_T Y_T
    let J₀ := p.1 ∩ W
    let K₀ := G.ancIn (W \ p.2) J₀
    let C := A_E.biUnion dgF ∩ J₀
    let JK := (shrinkStep G C)^[k] (J₀, K₀)
    GeneralTNGenInvDerivable G 𝒟 JK.1 JK.2 := by
  intro W J₀ K₀ C
  let Q := W \ p.2
  let A := A_E.biUnion dgF
  have hInvAll : ∀ m : ℕ,
      ShrinkInv G Q J₀ A C ((shrinkStep G C)^[m] (J₀, K₀)).1
        ((shrinkStep G C)^[m] (J₀, K₀)).2 := by
    intro m
    induction m with
    | zero => exact shrinkInv_init hpDisj hS
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact (shrinkStep_preserves hS ih).1
  induction k with
  | zero =>
    dsimp only [Function.iterate_zero, id_eq]
    have hIn : GeneralTNGenInvDerivable G 𝒟 p.1 (Finset.univ \ p.2) :=
      GeneralTNGenInvDerivable.input hp hpDisj
    have hpSub : p.1 ⊆ Finset.univ \ p.2 := fun v hv =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_left.mp hpDisj hv⟩
    have hR1 : GeneralTNGenInvDerivable G 𝒟 J₀ (Finset.univ \ p.2) :=
      GeneralTNGenInvDerivable.r1 hpSub Finset.inter_subset_left hIn
    have hJ₀Sub : J₀ ⊆ Finset.univ \ p.2 := Finset.inter_subset_left.trans hpSub
    have hCD := GeneralTNGenInvDerivable.canon_down hJ₀Sub hR1
    rwa [ancIn_sdiff_W_eq Finset.inter_subset_right] at hCD
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set JK := (shrinkStep G C)^[k] (J₀, K₀)
    have hInv := hInvAll k
    set D := PGIDHorizon.latProjCCompOfSet G (JK.2 \ JK.1) JK.1 C
    set L := latProjBlock G (JK.2 \ JK.1) D
    set K' := G.ancIn L C
    set J' := D ∩ K'
    have hJK : JK.1 ⊆ JK.2 := hInv.J_eq_inter ▸ Finset.inter_subset_right
    have hR2 : GeneralTNGenInvDerivable G 𝒟 D L :=
      GeneralTNGenInvDerivable.r2 C hJK hInv.anc_eq ih
    have hDL : D ⊆ L := PGIDHorizon.subset_latProjBlock G (JK.2 \ JK.1) D
    have hR1 : GeneralTNGenInvDerivable G 𝒟 J' L :=
      GeneralTNGenInvDerivable.r1 hDL Finset.inter_subset_left hR2
    have hJ'L : J' ⊆ L := Finset.inter_subset_left.trans hDL
    have hCD : GeneralTNGenInvDerivable G 𝒟 J' (G.ancIn L J') :=
      GeneralTNGenInvDerivable.canon_down hJ'L hR1
    have hC_sub_J : C ⊆ JK.1 := by
      rw [hInv.J_eq_inter]
      exact Finset.subset_inter Finset.inter_subset_right (Finset.inter_subset_left.trans hInv.A_sub_K)
    have hC_sub_J' : C ⊆ J' := by
      have hInv' := hInvAll (k + 1)
      rw [Function.iterate_succ_apply'] at hInv'
      exact Finset.subset_inter (PGIDHorizon.subset_latProjCCompOfSet G hC_sub_J)
        (Finset.inter_subset_left.trans hInv'.A_sub_K)
    have hAncEq : G.ancIn L J' = K' := by
      apply Finset.Subset.antisymm
      · intro v hv
        rcases G.mem_ancIn_iff.mp hv with ⟨y, hy, hvL, hp1⟩
        have hyK' : y ∈ K' := (Finset.mem_inter.mp (Finset.mem_inter.mp hy).1).2
        rcases G.mem_ancIn_iff.mp hyK' with ⟨c, hc, _, hp2⟩
        exact G.mem_ancIn_iff.mpr ⟨c, hc, hvL, hp1.trans hp2⟩
      · exact G.ancIn_mono_right L hC_sub_J'
    rwa [hAncEq] at hCD

/-- **Headline 1b**: Whenever stabilization returns `K_∞ = A`, the exact sequent `(C, A)` is
derivable in `GeneralTNGenInvDerivable`. -/
theorem stabilize_retained_sequent {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X_T Y_T : Finset V} {p : Finset V × Finset V} (hp : p ∈ 𝒟) (hpDisj : Disjoint p.1 p.2)
    {A_E : Finset (DgE G X_T Y_T)} (hS : DgSurvives G X_T Y_T p A_E)
    (hRet : (stabilize G (A_E.biUnion dgF ∩ (p.1 ∩ dgW G X_T Y_T))
      (p.1 ∩ dgW G X_T Y_T) (G.ancIn (dgW G X_T Y_T \ p.2) (p.1 ∩ dgW G X_T Y_T))).2 =
      A_E.biUnion dgF) :
    GeneralTNGenInvDerivable G 𝒟 (A_E.biUnion dgF ∩ (p.1 ∩ dgW G X_T Y_T)) (A_E.biUnion dgF) := by
  have hDer := shrinkStep_derivable (𝒟 := 𝒟) hp hpDisj hS (Fintype.card V + 1)
  have hInv := (stabilize_inv_and_fixpoint hpDisj hS).1
  have hJ : (stabilize G (A_E.biUnion dgF ∩ (p.1 ∩ dgW G X_T Y_T))
      (p.1 ∩ dgW G X_T Y_T) (G.ancIn (dgW G X_T Y_T \ p.2) (p.1 ∩ dgW G X_T Y_T))).1 =
      A_E.biUnion dgF ∩ (p.1 ∩ dgW G X_T Y_T) := by
    rw [hInv.J_eq_inter, hRet, Finset.inter_comm]
  change GeneralTNGenInvDerivable G 𝒟
    (stabilize G (A_E.biUnion dgF ∩ (p.1 ∩ dgW G X_T Y_T))
      (p.1 ∩ dgW G X_T Y_T) (G.ancIn (dgW G X_T Y_T \ p.2) (p.1 ∩ dgW G X_T Y_T))).1
    (stabilize G (A_E.biUnion dgF ∩ (p.1 ∩ dgW G X_T Y_T))
      (p.1 ∩ dgW G X_T Y_T) (G.ancIn (dgW G X_T Y_T \ p.2) (p.1 ∩ dgW G X_T Y_T))).2 at hDer
  rwa [hJ, hRet] at hDer

/-- **Headline 1c**: At stabilization with `K_∞ ≠ A`, we have `A ⊂ K_∞`, `K_∞ = An_{K_∞}(C)`,
every projected district on `J_∞` meets `C`, and `U = J_∞ \ C` is nonempty! -/
theorem stabilize_stationary {G : SemiMarkovianGraph V U} {X_T Y_T : Finset V}
    {p : Finset V × Finset V} (hpDisj : Disjoint p.1 p.2)
    {A_E : Finset (DgE G X_T Y_T)} (hS : DgSurvives G X_T Y_T p A_E)
    (hRej : (stabilize G (A_E.biUnion dgF ∩ (p.1 ∩ dgW G X_T Y_T))
      (p.1 ∩ dgW G X_T Y_T) (G.ancIn (dgW G X_T Y_T \ p.2) (p.1 ∩ dgW G X_T Y_T))).2 ≠
      A_E.biUnion dgF) :
    let W := dgW G X_T Y_T
    let J₀ := p.1 ∩ W
    let K₀ := G.ancIn (W \ p.2) J₀
    let A := A_E.biUnion dgF
    let C := A ∩ J₀
    let J := (stabilize G C J₀ K₀).1
    let K := (stabilize G C J₀ K₀).2
    A ⊂ K ∧
    G.ancIn K C = K ∧
    PGIDHorizon.latProjCCompOfSet G (K \ J) J C = J ∧
    (J \ C).Nonempty := by
  intro W J₀ K₀ A C J K
  obtain ⟨hInv, hFix⟩ := stabilize_inv_and_fixpoint hpDisj hS
  have hJEq : J = J₀ ∩ K := hInv.J_eq_inter
  have hAssub : A ⊂ K := Finset.ssubset_iff_subset_ne.mpr ⟨hInv.A_sub_K, hRej.symm⟩
  set D := PGIDHorizon.latProjCCompOfSet G (K \ J) J C
  set L := latProjBlock G (K \ J) D
  have hK_eq : G.ancIn L C = K := congrArg Prod.snd hFix
  have hJ_eq : D ∩ K = J := by
    have h1 := congrArg Prod.fst hFix
    dsimp only [shrinkStep] at h1
    rwa [hK_eq] at h1
  have hJK : J ⊆ K := hJEq ▸ Finset.inter_subset_right
  have hD_sub_J : D ⊆ J := PGIDHorizon.latProjCCompOfSet_subset G (K \ J) J C
  have hL_sub_K : L ⊆ K := by
    intro v hv
    simp only [L, latProjBlock, Finset.mem_union, Finset.mem_filter] at hv
    rcases hv with hvD | ⟨hvKJ, _⟩
    · exact hJK (hD_sub_J hvD)
    · exact (Finset.mem_sdiff.mp hvKJ).1
  have hL_eq_K : L = K := Finset.Subset.antisymm hL_sub_K (hK_eq ▸ G.ancIn_subset L C)
  have hAncK : G.ancIn K C = K := hL_eq_K ▸ hK_eq
  have hD_eq_J : D = J := Finset.Subset.antisymm hD_sub_J (hJ_eq ▸ Finset.inter_subset_left)
  -- Show `(J \ C).Nonempty`: take `x ∈ K \ A`, walk along `K` to `C ⊆ A`; last vertex outside `A` is in `J \ C`!
  have hUne : (J \ C).Nonempty := by
    rcases Finset.exists_of_ssubset hAssub with ⟨x, hxK, hxNotA⟩
    have hxAnc : x ∈ G.ancIn K C := hAncK.symm ▸ hxK
    rcases G.mem_ancIn_iff.mp hxAnc with ⟨c, hc, _, hpath⟩
    have hcA : c ∈ A := (Finset.mem_inter.mp (Finset.mem_inter.mp hc).1).1
    have hexLast : ∀ a, Relation.ReflTransGen (G.dirIn K) a c → a ∉ A →
        ∃ u ∈ K \ A, ∃ v ∈ A, G.dir u v := by
      intro a hp haNotA
      refine Relation.ReflTransGen.head_induction_on hp (fun h => absurd hcA h) ?_ haNotA
      intro p' q hpq _ ih hp'NotA
      by_cases hqA : q ∈ A
      · exact ⟨p', Finset.mem_sdiff.mpr ⟨hpq.1, hp'NotA⟩, q, hqA, hpq.2.2⟩
      · exact ih hqA
    rcases hexLast x hpath hxNotA with ⟨u, huKA, v, hvA, huv⟩
    obtain ⟨huK, huNotA⟩ := Finset.mem_sdiff.mp huKA
    have huJ₀ : u ∈ J₀ := by
      by_contra huNotJ₀
      have huQJ : u ∈ (W \ p.2) \ J₀ := Finset.mem_sdiff.mpr ⟨hInv.K_sub_Q huK, huNotJ₀⟩
      exact huNotA (dgSurvives_no_hidden_parent hS huQJ hvA huv)
    have huJ : u ∈ J := hJEq.symm ▸ Finset.mem_inter.mpr ⟨huJ₀, huK⟩
    exact ⟨u, Finset.mem_sdiff.mpr ⟨huJ, fun huC => huNotA (Finset.mem_inter.mp huC).1⟩⟩
  exact ⟨hAssub, hAncK, hD_eq_J, hUne⟩

/-- The finite district-guard open-tensor premise list `districtGuardPrem G 𝒟 X_T Y_T`. -/
noncomputable def districtGuardPrem (G : SemiMarkovianGraph V U)
    (𝒟 : Finset (Finset V × Finset V)) (X_T Y_T : Finset V) :
    Finset (Finset (DgE G X_T Y_T) × Finset (DgL G X_T Y_T)) :=
  (𝒟.product Finset.univ).filter (fun pa =>
    DgSurvives G X_T Y_T pa.1 pa.2 ∧
    (stabilize G (pa.2.biUnion dgF ∩ (pa.1.1 ∩ dgW G X_T Y_T))
      (pa.1.1 ∩ dgW G X_T Y_T) (G.ancIn (dgW G X_T Y_T \ pa.1.2) (pa.1.1 ∩ dgW G X_T Y_T))).2 =
      pa.2.biUnion dgF)
  |>.image (fun pa => (pa.2, dgOpen G X_T Y_T pa.2 (pa.2.biUnion dgF ∩ (pa.1.1 ∩ dgW G X_T Y_T))))

/-- **Headline 1d**: If `HyperTNEntails` holds for `districtGuardPrem`, then
`GeneralTNGenInvIdentifies G 𝒟 X_T Y_T` holds! -/
theorem districtGuard_entails_implies_generalTNGenInv
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X_T Y_T : Finset V} (hD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hXY : Disjoint X_T Y_T)
    (hEnt : HyperTNEntails (dgInc G X_T Y_T) (districtGuardPrem G 𝒟 X_T Y_T)) :
    GeneralTNGenInvIdentifies G 𝒟 X_T Y_T := by
  by_cases hXempty : X_T = ∅
  · subst hXempty; exact GeneralTNGenInvDerivable.empty _
  · have hXP : X_T ⊆ dgP_T Y_T := fun v hv =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_left.mp hXY hv⟩
    have hXT : X_T ⊆ dgT G X_T Y_T := G.subset_ancIn hXP
    refine GeneralTNGenInvDerivable.canon_up hXP ?_
    refine GeneralTNGenInvDerivable.tnHyperGenInv
      (dgF (G := G) (X_T := X_T) (Y_T := Y_T))
      (dgI (G := G) (X_T := X_T) (Y_T := Y_T))
      (dgInc G X_T Y_T)
      (districtGuardPrem G 𝒟 X_T Y_T)
      hXT
      (dgF_biUnion_univ G X_T Y_T)
      (dgF_pairwise_disjoint G X_T Y_T)
      (dgF_pairwise_noCrossLatent G X_T Y_T)
      (dgI_biUnion_univ G X_T Y_T)
      (dgI_pairwise_disjoint G X_T Y_T)
      (dgInc_biUnion_univ G X_T Y_T)
      (dgInc_dep G X_T Y_T)
      ?_ ?_ (GenInvTNProof.ofSignedAlg hEnt)
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨⟨p, A_E⟩, hmem, rfl⟩
      rcases Finset.mem_filter.mp hmem with ⟨_, hS, _⟩
      dsimp only
      rw [dgOpen_internal_eq hS]
      exact Finset.sdiff_subset
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨⟨p, A_E⟩, hmem, rfl⟩
      rcases Finset.mem_filter.mp hmem with ⟨hProd, hS, hRet⟩
      have hp : p ∈ 𝒟 := (Finset.mem_product.mp hProd).1
      dsimp only
      rw [dgOpen_internal_eq hS, Finset.sdiff_sdiff_eq_self Finset.inter_subset_left]
      exact stabilize_retained_sequent hp (hD p hp) hS hRet

/-- **Headline 1e**: Any parent-local `CrossScopeDistrictModel` twin agreeing on `𝒟` and separating
`(X_T, Y_T)` yields a real open-tensor twin for `districtGuardPrem` separating the full contraction
(hence `¬ HyperTNEntails`). -/
theorem districtGuard_cs_to_tnTwin
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X_T Y_T : Finset V} (hD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hXY : Disjoint X_T Y_T)
    {D : ObsDomain V} {M₁ M₂ : CrossScopeDistrictModel G D}
    (hLoc₁ : IsParentLocal M₁) (hLoc₂ : IsParentLocal M₂)
    (hAgree : ∀ p ∈ 𝒟, ∀ obs, csQuery M₁ p.1 p.2 obs = csQuery M₂ p.1 p.2 obs)
    {obs₀ : ObsAssign D} (hSep : csQuery M₁ X_T Y_T obs₀ ≠ csQuery M₂ X_T Y_T obs₀) :
    ¬ HyperTNEntails (dgInc G X_T Y_T) (districtGuardPrem G 𝒟 X_T Y_T) := by
  intro hEnt
  have hGen := districtGuard_entails_implies_generalTNGenInv hD hXY hEnt
  exact hSep (GeneralTNGenInvIdentifies_implies_CrossScopeIdentifiable hGen
    D M₁ M₂ hLoc₁ hLoc₂ hAgree obs₀)

end DistrictGuardEngine

/-! ### Section 2: Sign/Channel Calculus, Spanning-Tree District Realization & Old Parity Characters -/

section TreeRealizationAndCharacters

open scoped BigOperators Classical

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- Boolean sign character `true ↦ 1`, `false ↦ -1`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma sgn_true : sgn true = 1 := rfl
@[simp] lemma sgn_false : sgn false = -1 := rfl

lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> norm_num [sgn]

lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by
  cases b <;> norm_num [sgn]

lemma sum_sgn : ∑ b : Bool, sgn b = 0 := by
  rw [Fintype.sum_bool]; norm_num [sgn]

lemma avg_sgn_pow (n : ℕ) (hn : n = 0 ∨ n = 1 ∨ n = 2) :
    (∑ b : Bool, ((1 : ℝ) / 2) * sgn b ^ n) = if n = 1 then 0 else 1 := by
  rcases hn with rfl | rfl | rfl <;> rw [Fintype.sum_bool] <;> norm_num [sgn]

/-- Positive binary symmetric channel with correlation `1/2`: `P(b | a) = (1 + sgn a * sgn b / 2) / 2`. -/
noncomputable def binChan (a b : Bool) : ℝ :=
  ((1 : ℝ) + sgn a * sgn b / 2) / 2

lemma binChan_ge_quarter (a b : Bool) : (1 : ℝ) / 4 ≤ binChan a b := by
  cases a <;> cases b <;> norm_num [binChan, sgn]

lemma binChan_pos (a b : Bool) : 0 < binChan a b :=
  lt_of_lt_of_le (by norm_num) (binChan_ge_quarter a b)

lemma binChan_sum_one (a : Bool) : ∑ b : Bool, binChan a b = 1 := by
  cases a <;> rw [Fintype.sum_bool] <;> norm_num [binChan, sgn]

lemma sum_binChan_affine (a : Bool) (α β : ℝ) :
    ∑ b : Bool, binChan a b * (α + β * sgn b) = α + ((1 : ℝ) / 2) * β * sgn a := by
  cases a <;> rw [Fintype.sum_bool] <;> simp only [binChan, sgn_true, sgn_false] <;> ring

/-- Recursive relay-channel row at vertex `v` along intermediate relay list `mids`. -/
noncomputable def wireRowAt (srcBit : Bool) : List V → V → (V → Bool) → ℝ
  | [], _, _ => (1 : ℝ) / 2
  | v₀ :: rest, v, s =>
      if v = v₀ then binChan srcBit (s v₀)
      else wireRowAt (s v₀) rest v s

/-- Final bit delivered by a relay chain `mids` starting at `srcBit`. -/
def wireEndBit : Bool → List V → (V → Bool) → Bool
  | srcBit, [], _ => srcBit
  | _, v₀ :: rest, s => wireEndBit (s v₀) rest s

lemma wireRowAt_ge_quarter (srcBit : Bool) (mids : List V) (v : V) (s : V → Bool) :
    (1 : ℝ) / 4 ≤ wireRowAt srcBit mids v s := by
  induction mids generalizing srcBit with
  | nil => dsimp only [wireRowAt]; norm_num
  | cons v₀ rest ih =>
    dsimp only [wireRowAt]
    split_ifs
    · exact binChan_ge_quarter _ _
    · exact ih (s v₀)

lemma wireRowAt_notMem (srcBit : Bool) {mids : List V} {v : V} (hv : v ∉ mids) (s : V → Bool) :
    wireRowAt srcBit mids v s = (1 : ℝ) / 2 := by
  induction mids generalizing srcBit with
  | nil => rfl
  | cons v₀ rest ih =>
    have hne : v ≠ v₀ := fun h => hv (h ▸ List.mem_cons_self)
    have hnr : v ∉ rest := fun h => hv (List.mem_cons_of_mem v₀ h)
    dsimp only [wireRowAt]
    rw [ite_eq_right hne]
    exact ih (s v₀) hnr

lemma wireRowAt_sum_one (srcBit : Bool) {mids : List V} (hnd : mids.Nodup) (v : V) (s : V → Bool) :
    ∑ x : Bool, wireRowAt srcBit mids v (Function.update s v x) = 1 := by
  induction mids generalizing srcBit with
  | nil =>
    dsimp only [wireRowAt]; rw [Fintype.sum_bool]; norm_num
  | cons v₀ rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨_, hnd_rest⟩
    dsimp only [wireRowAt]
    by_cases hv : v = v₀
    · subst hv
      simp only [ite_true, Function.update_self]
      exact binChan_sum_one srcBit
    · simp_rw [ite_eq_right hv, Function.update_of_ne (Ne.symm hv)]
      exact ih (s v₀) hnd_rest

lemma wireRowAt_indep_src {a b : Bool} {mids : List V} {v : V} (h : mids.head? ≠ some v)
    (s : V → Bool) :
    wireRowAt a mids v s = wireRowAt b mids v s := by
  cases mids with
  | nil => rfl
  | cons v₀ rest =>
    have hne : v ≠ v₀ := fun heq => h (by simp [heq])
    dsimp only [wireRowAt]
    rw [ite_eq_right hne, ite_eq_right hne]

/-! #### Coordinate-Separated Summation Combinator `sumOn` -/

/-- Sum a function of `(∀ v : V, α v)` over coordinates in `Z : Finset V`, fixing `V \ Z` to `base`. -/
noncomputable def sumOn {α : V → Type} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    (Z : Finset V) (f : (∀ v : V, α v) → ℝ) (base : ∀ v : V, α v) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : ∀ v : V, α v => ∀ v ∈ Finset.univ \ Z, x v = base v), f x

lemma sumOn_empty {α : V → Type} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    (f : (∀ v : V, α v) → ℝ) (base : ∀ v : V, α v) :
    sumOn ∅ f base = f base := by
  unfold sumOn
  have hF : Finset.univ.filter (fun x : ∀ v : V, α v => ∀ v ∈ Finset.univ \ (∅ : Finset V), x v = base v) =
      {base} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.sdiff_empty,
      Finset.mem_singleton]
    exact ⟨fun h => funext fun v => h v trivial, fun h v _ => h ▸ rfl⟩
  rw [hF, Finset.sum_singleton]

lemma sumOn_insert {α : V → Type} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    {Z : Finset V} {w : V} (hw : w ∉ Z)
    (f : (∀ v : V, α v) → ℝ) (base : ∀ v : V, α v) :
    sumOn (insert w Z) f base = ∑ a : α w, sumOn Z f (Function.update base w a) := by
  unfold sumOn
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨x w, x⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hx ⊢
    intro v hv
    by_cases hvw : v = w
    · subst hvw; simp
    · rw [Function.update_of_ne hvw]
      exact hx v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by
        simp [Finset.mem_insert, hvw, (Finset.mem_sdiff.mp hv).2]⟩)
  · intro x₁ _ x₂ _ h; exact congrArg Sigma.snd h
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp
    refine ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩, ?_⟩
    · have hvw : v ≠ w := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ Finset.mem_insert_self w Z)
      have hvZ : v ∉ Z := fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_insert_of_mem h)
      have h1 := hp v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvZ⟩)
      rwa [Function.update_of_ne hvw] at h1
    · have hw1 := hp w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩)
      rw [Function.update_self] at hw1
      exact Sigma.ext hw1 (heq_of_eq rfl)

lemma sumOn_congr {α : V → Type} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    {Z : Finset V} {f g : (∀ v : V, α v) → ℝ} {base : ∀ v : V, α v}
    (h : ∀ x, (∀ v ∈ Finset.univ \ Z, x v = base v) → f x = g x) :
    sumOn Z f base = sumOn Z g base := by
  unfold sumOn
  exact Finset.sum_congr rfl (fun x hx => h x (Finset.mem_filter.mp hx).2)

lemma sumOn_mul_const_left {α : V → Type} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    {Z : Finset V} {f g : (∀ v : V, α v) → ℝ} {base : ∀ v : V, α v}
    (hf : ∀ x, (∀ v ∈ Finset.univ \ Z, x v = base v) → f x = f base) :
    sumOn Z (fun x => f x * g x) base = f base * sumOn Z g base := by
  unfold sumOn
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun x hx => by dsimp only; rw [hf x (Finset.mem_filter.mp hx).2])

lemma sumOn_const_mul {α : V → Type} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    (Z : Finset V) (c : ℝ) (g : (∀ v : V, α v) → ℝ) (base : ∀ v : V, α v) :
    sumOn Z (fun x => c * g x) base = c * sumOn Z g base :=
  sumOn_mul_const_left (f := fun _ => c) (fun _ _ => rfl)

lemma sumOn_mul_const_right {α : V → Type} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    {Z : Finset V} {f g : (∀ v : V, α v) → ℝ} {base : ∀ v : V, α v}
    (hg : ∀ x, (∀ v ∈ Finset.univ \ Z, x v = base v) → g x = g base) :
    sumOn Z (fun x => f x * g x) base = sumOn Z f base * g base := by
  unfold sumOn
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun x hx => by dsimp only; rw [hg x (Finset.mem_filter.mp hx).2])

lemma sumOn_const {α : V → Type} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    (Z : Finset V) (c : ℝ) (base : ∀ v : V, α v) :
    sumOn Z (fun _ => c) base = ((∏ v ∈ Z, Fintype.card (α v) : ℕ) : ℝ) * c := by
  induction Z using Finset.induction_on generalizing base with
  | empty => simp [sumOn_empty]
  | @insert w s hws ih =>
    rw [sumOn_insert hws, Finset.prod_insert hws, Nat.cast_mul]
    simp_rw [ih]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

lemma sumOn_union_disjoint {α : V → Type} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    {Z₁ Z₂ : Finset V} (hDisj : Disjoint Z₁ Z₂)
    (f : (∀ v : V, α v) → ℝ) (base : ∀ v : V, α v) :
    sumOn (Z₁ ∪ Z₂) f base = sumOn Z₁ (sumOn Z₂ f) base := by
  induction Z₁ using Finset.induction_on generalizing base with
  | empty => simp [sumOn_empty]
  | @insert w s hws ih =>
    have hw2 : w ∉ Z₂ := Finset.disjoint_left.mp hDisj (Finset.mem_insert_self w s)
    have hDisj' : Disjoint s Z₂ := Disjoint.mono_left (Finset.subset_insert w s) hDisj
    rw [Finset.insert_union, sumOn_insert (by simp [hws, hw2]), sumOn_insert hws]
    exact Finset.sum_congr rfl (fun a _ => ih hDisj' (Function.update base w a))

lemma sumOn_prod_coord {α : V → Type} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    (Z : Finset V) (g : ∀ v : V, α v → ℝ) (base : ∀ v : V, α v) :
    sumOn Z (fun x => ∏ v : V, g v (x v)) base =
      (∏ v ∈ Zᶜ, g v (base v)) * (∏ v ∈ Z, ∑ a : α v, g v a) := by
  induction Z using Finset.induction_on generalizing base with
  | empty => rw [sumOn_empty, Finset.compl_empty, Finset.prod_empty, mul_one]
  | @insert w s hws ih =>
    rw [sumOn_insert hws]
    simp_rw [ih]
    have hSplit : ∀ a : α w, (∏ v ∈ sᶜ, g v (Function.update base w a v)) =
        g w a * ∏ v ∈ (insert w s)ᶜ, g v (base v) := by
      intro a
      have hwS : w ∈ sᶜ := Finset.mem_compl.mpr hws
      rw [← Finset.mul_prod_erase sᶜ _ hwS, Function.update_self]
      congr 1
      have hEr : sᶜ.erase w = (insert w s)ᶜ := by
        ext v; simp [Finset.mem_erase, Finset.mem_compl]
      rw [hEr]
      refine Finset.prod_congr rfl (fun v hv => ?_)
      have hvw : v ≠ w := fun h => (Finset.mem_compl.mp hv) (h ▸ Finset.mem_insert_self w s)
      rw [Function.update_of_ne hvw]
    simp_rw [hSplit]
    rw [Finset.prod_insert hws, Finset.sum_mul, Finset.mul_sum]
    have hRearr : (∑ a : α w, g w a * (∏ v ∈ (insert w s)ᶜ, g v (base v)) *
          ∏ v ∈ s, ∑ y : α v, g v y) =
        ∑ a : α w, (∏ v ∈ (insert w s)ᶜ, g v (base v)) * (g w a * ∏ v ∈ s, ∑ y : α v, g v y) :=
      Finset.sum_congr rfl (fun a _ => by ring)
    rw [hRearr, ← Finset.mul_sum, ← Finset.sum_mul]

lemma sumOn_fun_prod {ι : Type} [Fintype ι] [DecidableEq ι]
    (Z : Finset V) (g : ι → (V → Bool) → ℝ) (base : V → ι → Bool) :
    sumOn Z (fun b : V → ι → Bool => ∏ i : ι, g i (fun v => b v i)) base =
      ∏ i : ι, sumOn Z (g i) (fun v => base v i) := by
  induction Z using Finset.induction_on generalizing base with
  | empty =>
    rw [sumOn_empty]
    exact Finset.prod_congr rfl (fun i _ => (sumOn_empty _ _).symm)
  | @insert w s hws ih =>
    rw [sumOn_insert hws]
    have hstep : ∀ x : ι → Bool,
        sumOn s (fun b : V → ι → Bool => ∏ i : ι, g i (fun v => b v i)) (Function.update base w x) =
        ∏ i : ι, sumOn s (g i) (Function.update (fun v => base v i) w (x i)) := by
      intro x
      rw [ih (Function.update base w x)]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      congr 1; funext v
      by_cases hvw : v = w
      · subst hvw; simp
      · simp [Function.update_of_ne hvw]
    simp_rw [hstep]
    rw [← Fintype.prod_sum (fun (i : ι) (b : Bool) =>
      sumOn s (g i) (Function.update (fun v => base v i) w b))]
    exact Finset.prod_congr rfl (fun i _ => (sumOn_insert (α := fun _ => Bool) hws (g i) (fun v => base v i)).symm)

lemma sumOn_dep_fun_prod {ι : Type} [Fintype ι] [DecidableEq ι]
    {γ : ι → Type} [∀ i, Fintype (γ i)] [∀ i, DecidableEq (γ i)]
    (Z : Finset V) (g : ∀ i : ι, (V → γ i → Bool) → ℝ) (base : V → ∀ i : ι, γ i → Bool) :
    sumOn Z (fun b : V → ∀ i : ι, γ i → Bool => ∏ i : ι, g i (fun v => b v i)) base =
      ∏ i : ι, sumOn Z (g i) (fun v => base v i) := by
  induction Z using Finset.induction_on generalizing base with
  | empty =>
    rw [sumOn_empty]
    exact Finset.prod_congr rfl (fun i _ => (sumOn_empty _ _).symm)
  | @insert w s hws ih =>
    rw [sumOn_insert hws]
    have hstep : ∀ x : ∀ i : ι, γ i → Bool,
        sumOn s (fun b : V → ∀ i : ι, γ i → Bool => ∏ i : ι, g i (fun v => b v i))
          (Function.update base w x) =
        ∏ i : ι, sumOn s (g i) (Function.update (fun v => base v i) w (x i)) := by
      intro x
      rw [ih (Function.update base w x)]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      congr 1; funext v
      by_cases hvw : v = w
      · subst hvw; simp
      · simp [Function.update_of_ne hvw]
    simp_rw [hstep]
    rw [← Fintype.prod_sum (fun (i : ι) (b : γ i → Bool) =>
      sumOn s (g i) (Function.update (fun v => base v i) w b))]
    exact Finset.prod_congr rfl (fun i _ => (sumOn_insert (α := fun _ => γ i → Bool) hws (g i) (fun v => base v i)).symm)

/-- Collapsing a single relay wire chain `mids ⊆ Z ⊆ Q` in one induction! -/
lemma sumOn_wireRowAt {Z Q : Finset V} (hZQ : Z ⊆ Q) (srcBit : Bool) (mids : List V)
    (hnd : mids.Nodup) (hsub : ∀ v ∈ mids, v ∈ Z) (α β : ℝ) (base : V → Bool) :
    sumOn Z (fun s : V → Bool =>
      (∏ v ∈ Q, wireRowAt srcBit mids v s) * (α + β * sgn (wireEndBit srcBit mids s))) base =
    ((1 : ℝ) / 2) ^ (Q \ Z).card * (α + ((1 : ℝ) / 2) ^ mids.length * β * sgn srcBit) := by
  induction mids generalizing Z Q srcBit base with
  | nil =>
    have hConst : ∀ s : V → Bool,
        (∏ v ∈ Q, wireRowAt srcBit [] v s) * (α + β * sgn (wireEndBit srcBit [] s)) =
        ((1 : ℝ) / 2) ^ Q.card * (α + β * sgn srcBit) := by
      intro s
      have hp : (∏ v ∈ Q, wireRowAt srcBit [] v s) = ((1 : ℝ) / 2) ^ Q.card := by
        simp [wireRowAt]
      rw [hp]; rfl
    rw [sumOn_congr (fun s _ => hConst s), sumOn_const]
    have hcardZ : (∏ _v ∈ Z, Fintype.card Bool) = 2 ^ Z.card := by simp
    rw [hcardZ, Nat.cast_pow, Nat.cast_ofNat]
    have hsplit : Q.card = Z.card + (Q \ Z).card := by
      have hU : Q = Z ∪ (Q \ Z) := (Finset.union_sdiff_of_subset hZQ).symm
      have hD : Disjoint Z (Q \ Z) := Finset.disjoint_sdiff
      conv_lhs => rw [hU]
      exact Finset.card_union_of_disjoint hD
    rw [hsplit, pow_add]
    have hcan : (2 : ℝ) ^ Z.card * ((1 : ℝ) / 2) ^ Z.card = 1 := by
      rw [← mul_pow]; norm_num
    simp only [List.length_nil, pow_zero, one_mul]
    calc (2 : ℝ) ^ Z.card * (((1 : ℝ) / 2) ^ Z.card * ((1 : ℝ) / 2) ^ (Q \ Z).card * (α + β * sgn srcBit))
        = ((2 : ℝ) ^ Z.card * ((1 : ℝ) / 2) ^ Z.card) * (((1 : ℝ) / 2) ^ (Q \ Z).card * (α + β * sgn srcBit)) := by ring
      _ = ((1 : ℝ) / 2) ^ (Q \ Z).card * (α + β * sgn srcBit) := by rw [hcan, one_mul]
  | cons v₀ rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hv₀NotRest, hnd_rest⟩
    have hv₀Z : v₀ ∈ Z := hsub v₀ List.mem_cons_self
    have hv₀Q : v₀ ∈ Q := hZQ hv₀Z
    have hZeq : Z = insert v₀ (Z.erase v₀) := (Finset.insert_erase hv₀Z).symm
    have hZ'Q' : Z.erase v₀ ⊆ Q.erase v₀ := Finset.erase_subset_erase v₀ hZQ
    have hsub' : ∀ v ∈ rest, v ∈ Z.erase v₀ := fun v hv =>
      Finset.mem_erase.mpr ⟨fun h => hv₀NotRest (h ▸ hv), hsub v (List.mem_cons_of_mem v₀ hv)⟩
    have hSdiff : (Q.erase v₀) \ (Z.erase v₀) = Q \ Z := by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hne, hvQ⟩, hnot⟩; exact ⟨hvQ, fun hvZ => hnot ⟨hne, hvZ⟩⟩
      · rintro ⟨hvQ, hvNotZ⟩; exact ⟨⟨fun h => hvNotZ (h ▸ hv₀Z), hvQ⟩, fun h => hvNotZ h.2⟩
    conv_lhs => rw [hZeq, sumOn_insert (Finset.notMem_erase v₀ Z)]
    have hStep : ∀ x : Bool,
        sumOn (Z.erase v₀) (fun s : V → Bool =>
          (∏ v ∈ Q, wireRowAt srcBit (v₀ :: rest) v s) *
          (α + β * sgn (wireEndBit srcBit (v₀ :: rest) s))) (Function.update base v₀ x) =
        binChan srcBit x * (((1 : ℝ) / 2) ^ (Q \ Z).card *
          (α + ((1 : ℝ) / 2) ^ rest.length * β * sgn x)) := by
      intro x
      have hCongr : ∀ s : V → Bool,
          (∀ v ∈ Finset.univ \ Z.erase v₀, s v = Function.update base v₀ x v) →
          (∏ v ∈ Q, wireRowAt srcBit (v₀ :: rest) v s) *
            (α + β * sgn (wireEndBit srcBit (v₀ :: rest) s)) =
          binChan srcBit x * ((∏ v ∈ Q.erase v₀, wireRowAt x rest v s) *
            (α + β * sgn (wireEndBit x rest s))) := by
        intro s hs
        have hsv₀ : s v₀ = x := by
          have h1 := hs v₀ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₀, Finset.notMem_erase v₀ Z⟩)
          rwa [Function.update_self] at h1
        rw [← Finset.mul_prod_erase Q _ hv₀Q]
        have hHead : wireRowAt srcBit (v₀ :: rest) v₀ s = binChan srcBit x := by
          dsimp only [wireRowAt]; rw [ite_eq_left rfl, hsv₀]
        have hTail : (∏ v ∈ Q.erase v₀, wireRowAt srcBit (v₀ :: rest) v s) =
            ∏ v ∈ Q.erase v₀, wireRowAt x rest v s := by
          refine Finset.prod_congr rfl (fun v hv => ?_)
          have hne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
          dsimp only [wireRowAt]; rw [ite_eq_right hne, hsv₀]
        have hEnd : wireEndBit srcBit (v₀ :: rest) s = wireEndBit x rest s := by
          dsimp only [wireEndBit]; rw [hsv₀]
        rw [hHead, hTail, hEnd, mul_assoc]
      rw [sumOn_congr hCongr, sumOn_mul_const_left (fun _ _ => rfl),
          ih hZ'Q' x hnd_rest hsub' (Function.update base v₀ x), hSdiff]
    simp_rw [hStep]
    have hSum : (∑ x : Bool, binChan srcBit x * (((1 : ℝ) / 2) ^ (Q \ Z).card *
          (α + ((1 : ℝ) / 2) ^ rest.length * β * sgn x))) =
        ((1 : ℝ) / 2) ^ (Q \ Z).card *
          ∑ x : Bool, binChan srcBit x * (α + (((1 : ℝ) / 2) ^ rest.length * β) * sgn x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    rw [hSum, sum_binChan_affine]
    simp only [List.length_cons, pow_succ]
    ring

/-- Collapsing a finite set `W_d` of independent incoming relay wires into a single mark factor! -/
lemma sum_wires_mark {W : Type} [Fintype W] [DecidableEq W]
    {Z Q : Finset V} (hZQ : Z ⊆ Q)
    (srcBit : W → Bool) (mids : W → List V)
    (hnd : ∀ w : W, (mids w).Nodup) (hsub : ∀ w : W, ∀ v ∈ mids w, v ∈ Z)
    (S : Finset W) (α β : ℝ) (base : V → W → Bool) :
    sumOn Z (fun s : V → W → Bool =>
      (∏ w ∈ S, ∏ v ∈ Q, wireRowAt (srcBit w) (mids w) v (fun v => s v w)) *
      (α + β * ∏ w ∈ S, sgn (wireEndBit (srcBit w) (mids w) (fun v => s v w)))) base =
    ((∏ _w ∈ Sᶜ, (2 : ℝ) ^ Z.card) * (((1 : ℝ) / 2) ^ (Q \ Z).card) ^ S.card) *
      (α + β * (∏ w ∈ S, ((1 : ℝ) / 2) ^ (mids w).length) * (∏ w ∈ S, sgn (srcBit w))) := by
  -- Use `Finset.induction_on S` by factoring each wire `w` via `sumOn_fun_prod`!
  -- Actually, expand `α + β * ∏ w ∈ S, ...` into TWO terms and apply `sumOn_fun_prod` directly!
  have hSplit : ∀ s : V → W → Bool,
      (∏ w ∈ S, ∏ v ∈ Q, wireRowAt (srcBit w) (mids w) v (fun v => s v w)) *
      (α + β * ∏ w ∈ S, sgn (wireEndBit (srcBit w) (mids w) (fun v => s v w))) =
      α * (∏ w : W, if w ∈ S then ∏ v ∈ Q, wireRowAt (srcBit w) (mids w) v (fun v => s v w) else 1) +
      β * (∏ w : W, if w ∈ S then
        (∏ v ∈ Q, wireRowAt (srcBit w) (mids w) v (fun v => s v w)) *
          sgn (wireEndBit (srcBit w) (mids w) (fun v => s v w))
        else 1) := by
    intro s
    have h1 : (∏ w : W, if w ∈ S then ∏ v ∈ Q, wireRowAt (srcBit w) (mids w) v (fun v => s v w) else 1) =
        ∏ w ∈ S, ∏ v ∈ Q, wireRowAt (srcBit w) (mids w) v (fun v => s v w) := by
      rw [Finset.prod_ite_mem Finset.univ S, Finset.univ_inter]
    have h2 : (∏ w : W, if w ∈ S then
          (∏ v ∈ Q, wireRowAt (srcBit w) (mids w) v (fun v => s v w)) *
            sgn (wireEndBit (srcBit w) (mids w) (fun v => s v w))
          else 1) =
        (∏ w ∈ S, ∏ v ∈ Q, wireRowAt (srcBit w) (mids w) v (fun v => s v w)) *
        (∏ w ∈ S, sgn (wireEndBit (srcBit w) (mids w) (fun v => s v w))) := by
      rw [Finset.prod_ite_mem Finset.univ S, Finset.univ_inter, Finset.prod_mul_distrib]
    rw [h1, h2]; ring
  rw [sumOn_congr (fun s _ => hSplit s)]
  unfold sumOn
  rw [Finset.sum_add_distrib]
  change sumOn Z (fun s : V → W → Bool =>
      α * ∏ w : W, if w ∈ S then ∏ v ∈ Q, wireRowAt (srcBit w) (mids w) v (fun v => s v w) else 1) base +
    sumOn Z (fun s : V → W → Bool =>
      β * ∏ w : W, if w ∈ S then
        (∏ v ∈ Q, wireRowAt (srcBit w) (mids w) v (fun v => s v w)) *
          sgn (wireEndBit (srcBit w) (mids w) (fun v => s v w))
        else 1) base = _
  rw [sumOn_mul_const_left (fun _ _ => rfl), sumOn_mul_const_left (fun _ _ => rfl),
      sumOn_fun_prod Z (fun w sw => if w ∈ S then ∏ v ∈ Q, wireRowAt (srcBit w) (mids w) v sw else 1) base,
      sumOn_fun_prod Z (fun w sw => if w ∈ S then
        (∏ v ∈ Q, wireRowAt (srcBit w) (mids w) v sw) * sgn (wireEndBit (srcBit w) (mids w) sw) else 1) base]
  have hTerm1 : (∏ w : W, sumOn Z (fun s : V → Bool =>
        if w ∈ S then ∏ v ∈ Q, wireRowAt (srcBit w) (mids w) v s else 1) (fun v => base v w)) =
      (∏ _w ∈ Sᶜ, (2 : ℝ) ^ Z.card) * (((1 : ℝ) / 2) ^ (Q \ Z).card) ^ S.card := by
    rw [← Finset.prod_mul_prod_compl S, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl (fun w hw => ?_)
      have hnot : w ∉ S := Finset.mem_compl.mp hw
      rw [sumOn_congr (fun s _ => ite_eq_right hnot), sumOn_const]
      simp
    · have hEach : ∀ w ∈ S,
          sumOn Z (fun s : V → Bool =>
            if w ∈ S then ∏ v ∈ Q, wireRowAt (srcBit w) (mids w) v s else 1) (fun v => base v w) =
          ((1 : ℝ) / 2) ^ (Q \ Z).card := by
        intro w hw
        have hW := sumOn_wireRowAt hZQ (srcBit w) (mids w) (hnd w) (hsub w) 1 0 (fun v => base v w)
        have hEq : ∀ s : V → Bool, (∀ v ∈ Finset.univ \ Z, s v = base v w) →
            (if w ∈ S then ∏ v ∈ Q, wireRowAt (srcBit w) (mids w) v s else 1) =
            (∏ v ∈ Q, wireRowAt (srcBit w) (mids w) v s) * (1 + 0 * sgn (wireEndBit (srcBit w) (mids w) s)) := by
          intro s _; rw [ite_eq_left hw]; ring
        rw [sumOn_congr hEq, hW]; ring
      rw [Finset.prod_congr rfl hEach, Finset.prod_const]
  have hTerm2 : (∏ w : W, sumOn Z (fun s : V → Bool =>
        if w ∈ S then (∏ v ∈ Q, wireRowAt (srcBit w) (mids w) v s) *
          sgn (wireEndBit (srcBit w) (mids w) s) else 1) (fun v => base v w)) =
      (∏ _w ∈ Sᶜ, (2 : ℝ) ^ Z.card) * (((1 : ℝ) / 2) ^ (Q \ Z).card) ^ S.card *
        ((∏ w ∈ S, ((1 : ℝ) / 2) ^ (mids w).length) * (∏ w ∈ S, sgn (srcBit w))) := by
    rw [← Finset.prod_mul_prod_compl S]
    have hCompl : (∏ w ∈ Sᶜ, sumOn Z (fun s : V → Bool =>
          if w ∈ S then (∏ v ∈ Q, wireRowAt (srcBit w) (mids w) v s) *
            sgn (wireEndBit (srcBit w) (mids w) s) else 1) (fun v => base v w)) =
        ∏ _w ∈ Sᶜ, (2 : ℝ) ^ Z.card := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have hnot : w ∉ S := Finset.mem_compl.mp hw
      rw [sumOn_congr (fun s _ => ite_eq_right hnot), sumOn_const]; simp
    have hIn : (∏ w ∈ S, sumOn Z (fun s : V → Bool =>
          if w ∈ S then (∏ v ∈ Q, wireRowAt (srcBit w) (mids w) v s) *
            sgn (wireEndBit (srcBit w) (mids w) s) else 1) (fun v => base v w)) =
        (((1 : ℝ) / 2) ^ (Q \ Z).card) ^ S.card *
          ((∏ w ∈ S, ((1 : ℝ) / 2) ^ (mids w).length) * (∏ w ∈ S, sgn (srcBit w))) := by
      have hEach : ∀ w ∈ S,
          sumOn Z (fun s : V → Bool =>
            if w ∈ S then (∏ v ∈ Q, wireRowAt (srcBit w) (mids w) v s) *
              sgn (wireEndBit (srcBit w) (mids w) s) else 1) (fun v => base v w) =
          ((1 : ℝ) / 2) ^ (Q \ Z).card * (((1 : ℝ) / 2) ^ (mids w).length * sgn (srcBit w)) := by
        intro w hw
        have hW := sumOn_wireRowAt hZQ (srcBit w) (mids w) (hnd w) (hsub w) 0 1 (fun v => base v w)
        have hEq : ∀ s : V → Bool, (∀ v ∈ Finset.univ \ Z, s v = base v w) →
            (if w ∈ S then (∏ v ∈ Q, wireRowAt (srcBit w) (mids w) v s) *
              sgn (wireEndBit (srcBit w) (mids w) s) else 1) =
            (∏ v ∈ Q, wireRowAt (srcBit w) (mids w) v s) * (0 + 1 * sgn (wireEndBit (srcBit w) (mids w) s)) := by
          intro s _; rw [ite_eq_left hw]; ring
        rw [sumOn_congr hEq, hW]; ring
      rw [Finset.prod_congr rfl hEach, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.prod_mul_distrib]
    rw [hCompl, hIn]; ring
  rw [hTerm1, hTerm2]; ring

/-- 3-factor product observation domain `(P v × S₁ × S₂)` at each vertex `v : V`. -/
abbrev prod3ObsDom (P : V → Type) [∀ v, Fintype (P v)] [∀ v, DecidableEq (P v)]
    [∀ v, Nonempty (P v)]
    (S₁ S₂ : Type) [Fintype S₁] [DecidableEq S₁] [Nonempty S₁]
    [Fintype S₂] [DecidableEq S₂] [Nonempty S₂] : ObsDomain V where
  Dom v := P v × S₁ × S₂
  fin _ := inferInstance
  dec _ := inferInstance
  nonempty _ := inferInstance

lemma sumOverSet_prod3_factor
    {P : V → Type} [∀ v, Fintype (P v)] [∀ v, DecidableEq (P v)] [∀ v, Nonempty (P v)]
    {S₁ S₂ : Type} [Fintype S₁] [DecidableEq S₁] [Nonempty S₁]
    [Fintype S₂] [DecidableEq S₂] [Nonempty S₂]
    (Z : Finset V)
    (f₀ : (∀ v, P v) → ℝ) (f₁ : (V → S₁) → ℝ) (f₂ : (V → S₂) → ℝ)
    (obs : ObsAssign (prod3ObsDom P S₁ S₂)) :
    sumOverSet Z (fun o : ObsAssign (prod3ObsDom P S₁ S₂) =>
      f₀ (fun v => (o v).1) * f₁ (fun v => (o v).2.1) * f₂ (fun v => (o v).2.2)) obs =
    sumOn Z f₀ (fun v => (obs v).1) *
    sumOn Z f₁ (fun v => (obs v).2.1) *
    sumOn Z f₂ (fun v => (obs v).2.2) := by
  induction Z using Finset.induction_on generalizing obs with
  | empty => rw [sumOverSet_empty, sumOn_empty, sumOn_empty, sumOn_empty]
  | @insert w s hws ih =>
    rw [sumOverSet_insert hws]
    have hUpd : ∀ (x : P w × S₁ × S₂),
        sumOverSet s (fun o : ObsAssign (prod3ObsDom P S₁ S₂) =>
          f₀ (fun v => (o v).1) * f₁ (fun v => (o v).2.1) * f₂ (fun v => (o v).2.2))
          (Function.update obs w x) =
        sumOn s f₀ (Function.update (fun v => (obs v).1) w x.1) *
        sumOn s f₁ (Function.update (fun v => (obs v).2.1) w x.2.1) *
        sumOn s f₂ (Function.update (fun v => (obs v).2.2) w x.2.2) := by
      intro x
      rw [ih (Function.update obs w x)]
      have h0 : (fun v => ((Function.update obs w x) v).1) = Function.update (fun v => (obs v).1) w x.1 := by
        funext v; by_cases h : v = w
        · subst h; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne h, Function.update_of_ne h]
      have h1 : (fun v => ((Function.update obs w x) v).2.1) = Function.update (fun v => (obs v).2.1) w x.2.1 := by
        funext v; by_cases h : v = w
        · subst h; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne h, Function.update_of_ne h]
      have h2 : (fun v => ((Function.update obs w x) v).2.2) = Function.update (fun v => (obs v).2.2) w x.2.2 := by
        funext v; by_cases h : v = w
        · subst h; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne h, Function.update_of_ne h]
      rw [h0, h1, h2]
    change ∑ x : P w × S₁ × S₂, _ = _
    simp_rw [hUpd]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [sumOn_insert hws, sumOn_insert hws, sumOn_insert hws]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    congr 1
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-! #### Bidirected Spanning-Tree District Factor Realization (Section 2) -/

/-- Payload alphabet at vertex `v`: `LegDom ⟨v, h⟩` if `v ∈ H`, else `PUnit`. -/
def PayDom (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V)
    (LegDom : DgL G X_T Y_T → Type) (v : V) : Type :=
  if h : v ∈ dgH G X_T Y_T then LegDom ⟨v, h⟩ else PUnit

noncomputable instance instFintypePayDom {G : SemiMarkovianGraph V U} {X_T Y_T : Finset V}
    {LegDom : DgL G X_T Y_T → Type} [∀ l, Fintype (LegDom l)] (v : V) :
    Fintype (PayDom G X_T Y_T LegDom v) := by
  unfold PayDom; split_ifs <;> infer_instance

noncomputable instance instDecidableEqPayDom {G : SemiMarkovianGraph V U} {X_T Y_T : Finset V}
    {LegDom : DgL G X_T Y_T → Type} [∀ l, DecidableEq (LegDom l)] (v : V) :
    DecidableEq (PayDom G X_T Y_T LegDom v) := by
  unfold PayDom; split_ifs <;> infer_instance

instance instNonemptyPayDom {G : SemiMarkovianGraph V U} {X_T Y_T : Finset V}
    {LegDom : DgL G X_T Y_T → Type} [∀ l, Nonempty (LegDom l)] (v : V) :
    Nonempty (PayDom G X_T Y_T LegDom v) := by
  unfold PayDom; split_ifs <;> infer_instance

/-- Cardinality of `PayDom` as a real number. -/
noncomputable def payCard (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V)
    (LegDom : DgL G X_T Y_T → Type) [∀ l, Fintype (LegDom l)] (v : V) : ℝ :=
  if h : v ∈ dgH G X_T Y_T then (Fintype.card (LegDom ⟨v, h⟩) : ℝ) else 1

lemma payCard_eq_card (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V)
    (LegDom : DgL G X_T Y_T → Type) [∀ l, Fintype (LegDom l)] (v : V) :
    (Fintype.card (PayDom G X_T Y_T LegDom v) : ℝ) = payCard G X_T Y_T LegDom v := by
  unfold payCard
  by_cases hv : v ∈ dgH G X_T Y_T
  · rw [dite_eq_left hv]
    exact congrArg Nat.cast (Fintype.card_congr (Equiv.cast (by dsimp only [PayDom]; rw [dite_eq_left hv])))
  · rw [dite_eq_right hv]
    have h1 : Fintype.card (PayDom G X_T Y_T LegDom v) = Fintype.card PUnit :=
      Fintype.card_congr (Equiv.cast (by dsimp only [PayDom]; rw [dite_eq_right hv]))
    rw [h1, Fintype.card_punit]; norm_num

/-- Project payload assignment to a hidden leg `l : DgL`. -/
def projPay (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V)
    {LegDom : DgL G X_T Y_T → Type}
    (l : DgL G X_T Y_T) (pay : ∀ w : V, PayDom G X_T Y_T LegDom w) : LegDom l :=
  cast (by dsimp only [PayDom]; rw [dite_eq_left l.2]) (pay l.1)

/-- Actual leg tuple on `dgInc e` read from payload assignment `pay`. -/
def actualLeg (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V)
    {LegDom : DgL G X_T Y_T → Type}
    (e : DgE G X_T Y_T) (pay : ∀ w : V, PayDom G X_T Y_T LegDom w) :
    LegAssign LegDom (dgInc G X_T Y_T e) :=
  fun l => projPay G X_T Y_T l.1 pay

/-- Chosen bidirected spanning tree `T_S ⊆ G.uIn S` of each target district `S = dgF e`. -/
noncomputable def dgTreeE (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V)
    (e : DgE G X_T Y_T) : Finset U :=
  Classical.choose (G.exists_minimal_connected (G.isConnectedBy_uIn_of_isSingleCComp (dgF_isSingleCComp e)))

lemma dgTreeE_sub_uIn (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V) (e : DgE G X_T Y_T) :
    dgTreeE G X_T Y_T e ⊆ G.uIn (dgF e) :=
  (Classical.choose_spec (G.exists_minimal_connected
    (G.isConnectedBy_uIn_of_isSingleCComp (dgF_isSingleCComp e)))).1

lemma dgTreeE_connected (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V) (e : DgE G X_T Y_T) :
    G.IsConnectedBy (dgTreeE G X_T Y_T e) (dgF e) :=
  (Classical.choose_spec (G.exists_minimal_connected
    (G.isConnectedBy_uIn_of_isSingleCComp (dgF_isSingleCComp e)))).2.1

/-- Distinguished representative vertex `v_e ∈ dgF e` carrying the tensor entry `F_e i`. -/
noncomputable def dgRepV (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V)
    (e : DgE G X_T Y_T) : V :=
  Classical.choose (dgF_isSingleCComp e).1

lemma dgRepV_mem (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V) (e : DgE G X_T Y_T) :
    dgRepV G X_T Y_T e ∈ dgF e :=
  Classical.choose_spec (dgF_isSingleCComp e).1

/-- Local site function `L_v^j` of Section 2 at vertex `v ∈ dgF e`. -/
noncomputable def localSiteF (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V)
    {LegDom : DgL G X_T Y_T → Type} [∀ l, Fintype (LegDom l)] [∀ l, DecidableEq (LegDom l)]
    (e : DgE G X_T Y_T) (F_e : HNTensor LegDom (dgInc G X_T Y_T e))
    (v : V) (pay : ∀ w : V, PayDom G X_T Y_T LegDom w)
    (y : U → LegAssign LegDom (dgInc G X_T Y_T e) → Bool) : ℝ :=
  ∑ i : LegAssign LegDom (dgInc G X_T Y_T e),
    (∏ u ∈ (dgTreeE G X_T Y_T e).filter (fun u => G.uHasChild u v), sgn (y u i)) *
    (if ∀ l : dgInc G X_T Y_T e, (l.1.1 = v ∨ G.dir l.1.1 v) → projPay G X_T Y_T l.1 pay = i l
     then (1 : ℝ) else 0) *
    (if v = dgRepV G X_T Y_T e then F_e i else 1)

lemma localSiteF_local (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V)
    {LegDom : DgL G X_T Y_T → Type} [∀ l, Fintype (LegDom l)] [∀ l, DecidableEq (LegDom l)]
    (e : DgE G X_T Y_T) (F_e : HNTensor LegDom (dgInc G X_T Y_T e)) (v : V)
    {pay₁ pay₂ : ∀ w : V, PayDom G X_T Y_T LegDom w}
    {y₁ y₂ : U → LegAssign LegDom (dgInc G X_T Y_T e) → Bool}
    (hv : pay₁ v = pay₂ v) (hpa : ∀ w, G.dir w v → pay₁ w = pay₂ w)
    (hlat : ∀ u, G.uHasChild u v → y₁ u = y₂ u) :
    localSiteF G X_T Y_T e F_e v pay₁ y₁ = localSiteF G X_T Y_T e F_e v pay₂ y₂ := by
  unfold localSiteF
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine congrArg (· * _) (congrArg₂ (· * ·) ?_ ?_)
  · refine Finset.prod_congr rfl (fun u hu => ?_)
    rw [hlat u (Finset.mem_filter.mp hu).2]
  · have hIff : (∀ l : dgInc G X_T Y_T e, (l.1.1 = v ∨ G.dir l.1.1 v) → projPay G X_T Y_T l.1 pay₁ = i l) ↔
        (∀ l : dgInc G X_T Y_T e, (l.1.1 = v ∨ G.dir l.1.1 v) → projPay G X_T Y_T l.1 pay₂ = i l) := by
      constructor <;> intro h l hlv
      · have hEq : projPay G X_T Y_T l.1 pay₁ = projPay G X_T Y_T l.1 pay₂ := by
          unfold projPay
          rcases hlv with heq | hdir
          · cases heq; rw [hv]
          · rw [hpa l.1.1 hdir]
        exact hEq.symm.trans (h l hlv)
      · have hEq : projPay G X_T Y_T l.1 pay₁ = projPay G X_T Y_T l.1 pay₂ := by
          unfold projPay
          rcases hlv with heq | hdir
          · cases heq; rw [hv]
          · rw [hpa l.1.1 hdir]
        exact hEq.trans (h l hlv)
    by_cases hp : ∀ l : dgInc G X_T Y_T e, (l.1.1 = v ∨ G.dir l.1.1 v) → projPay G X_T Y_T l.1 pay₁ = i l
    · rw [ite_eq_left hp, ite_eq_left (hIff.mp hp)]
    · rw [ite_eq_right hp, ite_eq_right (fun h => hp (hIff.mpr h))]

set_option maxHeartbeats 600000 in
/-- **Headline 2 (`treeLabel_expect_eq_fullFactor`)**: Independent fair signs on the bidirected
spanning tree `dgTreeE e` of a target district `S = dgF e` force every partial selection
`∅ ≠ A_S ⊊ S` or mismatched label tuple to integrate to `0`, and every full selection `A_S = S`
to evaluate to `F_e` at the actual payload! -/
theorem treeLabel_expect_eq_fullFactor
    (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V)
    {LegDom : DgL G X_T Y_T → Type} [∀ l, Fintype (LegDom l)] [∀ l, DecidableEq (LegDom l)]
    (e : DgE G X_T Y_T) (F_e : HNTensor LegDom (dgInc G X_T Y_T e))
    (A_S : Finset V) (hA_S : A_S ⊆ dgF e)
    (pay : ∀ w : V, PayDom G X_T Y_T LegDom w) :
    (∑ y : U → LegAssign LegDom (dgInc G X_T Y_T e) → Bool,
      (∏ _u : U, ∏ _i : LegAssign LegDom (dgInc G X_T Y_T e), ((1 : ℝ) / 2)) *
      ∏ v ∈ A_S, localSiteF G X_T Y_T e F_e v pay y) =
    if A_S = ∅ then 1
    else if A_S = dgF e then F_e (actualLeg G X_T Y_T e pay)
    else 0 := by
  set I_e := LegAssign LegDom (dgInc G X_T Y_T e)
  set T_e := dgTreeE G X_T Y_T e
  -- Helper: uniform average of `1` over `y : U → I_e → Bool` is `1`.
  have hAvgOne : (∑ _y : U → I_e → Bool,
      ∏ _u : U, ∏ _i : I_e, ((1 : ℝ) / 2)) = 1 := by
    rw [← Fintype.prod_sum (fun (_u : U) (_f : I_e → Bool) => ∏ _i : I_e, ((1 : ℝ) / 2))]
    refine Finset.prod_eq_one (fun _ _ => ?_)
    rw [← Fintype.prod_sum (fun (_i : I_e) (_b : Bool) => ((1 : ℝ) / 2))]
    refine Finset.prod_eq_one (fun _ _ => by rw [Fintype.sum_bool]; norm_num)
  by_cases hEmp : A_S = ∅
  · subst hEmp
    simp only [Finset.prod_empty, mul_one, ite_true]
    exact hAvgOne
  rw [ite_eq_right hEmp]
  -- Expand `∏ v ∈ A_S, localSiteF ...` via `Fintype.prod_sum`!
  let coeff (v : ↥A_S) (i : I_e) : ℝ :=
    (if ∀ l : dgInc G X_T Y_T e, (l.1.1 = v.1 ∨ G.dir l.1.1 v.1) → projPay G X_T Y_T l.1 pay = i l
     then (1 : ℝ) else 0) *
    (if v.1 = dgRepV G X_T Y_T e then F_e i else 1)
  let signFac (y : U → I_e → Bool) (v : ↥A_S) (i : I_e) : ℝ :=
    ∏ u ∈ T_e.filter (fun u => G.uHasChild u v.1), sgn (y u i)
  have hExpand : ∀ y : U → I_e → Bool,
      (∏ v ∈ A_S, localSiteF G X_T Y_T e F_e v pay y) =
      ∑ f : ↥A_S → I_e, (∏ v : ↥A_S, coeff v (f v)) * (∏ v : ↥A_S, signFac y v (f v)) := by
    intro y
    rw [← Finset.prod_coe_sort A_S]
    unfold localSiteF
    have hDist : (∏ v : ↥A_S, ∑ i : I_e, signFac y v i * coeff v i) =
        ∑ f : ↥A_S → I_e, ∏ v : ↥A_S, (signFac y v (f v) * coeff v (f v)) :=
      Fintype.prod_sum (fun (v : ↥A_S) (i : I_e) => signFac y v i * coeff v i)
    have hRe : (∏ v : ↥A_S, ∑ i : I_e,
          (∏ u ∈ T_e.filter (fun u => G.uHasChild u v.1), sgn (y u i)) *
          (if ∀ l : dgInc G X_T Y_T e, (l.1.1 = v.1 ∨ G.dir l.1.1 v.1) → projPay G X_T Y_T l.1 pay = i l
           then (1 : ℝ) else 0) *
          (if v.1 = dgRepV G X_T Y_T e then F_e i else 1)) =
        ∏ v : ↥A_S, ∑ i : I_e, signFac y v i * coeff v i := by
      refine Finset.prod_congr rfl (fun v _ => Finset.sum_congr rfl (fun i _ => by
        dsimp only [signFac, coeff]; ring))
    rw [hRe, hDist]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    rw [Finset.prod_mul_distrib, mul_comm]
  simp_rw [hExpand, Finset.mul_sum]
  rw [Finset.sum_comm]
  -- Evaluate the inner `y`-average for each `f : ↥A_S → I_e`!
  let exp (f : ↥A_S → I_e) (u : U) (i : I_e) : ℕ :=
    if u ∈ T_e then
      (if h1 : G.uChild₁ u ∈ A_S then (if f ⟨G.uChild₁ u, h1⟩ = i then 1 else 0) else 0) +
      (if h2 : G.uChild₂ u ∈ A_S then (if f ⟨G.uChild₂ u, h2⟩ = i then 1 else 0) else 0)
    else 0
  have hSignProd : ∀ (f : ↥A_S → I_e) (y : U → I_e → Bool),
      (∏ v : ↥A_S, signFac y v (f v)) =
      ∏ u : U, ∏ i : I_e, sgn (y u i) ^ exp f u i := by
    intro f y
    have h1 : ∀ v : ↥A_S, signFac y v (f v) =
        ∏ u : U, ∏ i : I_e, if u ∈ T_e ∧ G.uHasChild u v.1 ∧ f v = i then sgn (y u i) else 1 := by
      intro v
      dsimp only [signFac]
      have hIn : ∀ u : U, (∏ i : I_e, if u ∈ T_e ∧ G.uHasChild u v.1 ∧ f v = i then sgn (y u i) else 1) =
          if u ∈ T_e.filter (fun u => G.uHasChild u v.1) then sgn (y u (f v)) else 1 := by
        intro u
        by_cases hu : u ∈ T_e.filter (fun u => G.uHasChild u v.1)
        · obtain ⟨huT, huV⟩ := Finset.mem_filter.mp hu
          rw [ite_eq_left hu]
          rw [Finset.prod_eq_single (f v)]
          · rw [ite_eq_left ⟨huT, huV, rfl⟩]
          · intro i _ hne; rw [ite_eq_right (fun h => hne h.2.2.symm)]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right hu]
          refine Finset.prod_eq_one (fun i _ => ite_eq_right (fun h =>
            hu (Finset.mem_filter.mpr ⟨h.1, h.2.1⟩)))
      simp_rw [hIn]
      rw [Finset.prod_ite_mem Finset.univ, Finset.univ_inter]
    simp_rw [h1]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl (fun u _ => ?_)
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    by_cases huT : u ∈ T_e
    · dsimp only [exp]; rw [ite_eq_left huT]
      have hTwo : ∀ v : ↥A_S,
          (if u ∈ T_e ∧ G.uHasChild u v.1 ∧ f v = i then sgn (y u i) else 1) =
          (if v.1 = G.uChild₁ u ∧ f v = i then sgn (y u i) else 1) *
          (if v.1 = G.uChild₂ u ∧ f v = i then sgn (y u i) else 1) := by
        intro v
        by_cases hv1 : v.1 = G.uChild₁ u
        · have hv2 : v.1 ≠ G.uChild₂ u := hv1 ▸ G.uChild_ne u
          have hR2 : (if v.1 = G.uChild₂ u ∧ f v = i then sgn (y u i) else 1) = 1 :=
            ite_eq_right (fun h => hv2 h.1)
          rw [hR2, mul_one]
          by_cases hfi : f v = i
          · rw [ite_eq_left ⟨huT, Or.inl hv1.symm, hfi⟩, ite_eq_left ⟨hv1, hfi⟩]
          · rw [ite_eq_right (fun h => hfi h.2.2), ite_eq_right (fun h => hfi h.2)]
        · by_cases hv2 : v.1 = G.uChild₂ u
          · have hR1 : (if v.1 = G.uChild₁ u ∧ f v = i then sgn (y u i) else 1) = 1 :=
              ite_eq_right (fun h => hv1 h.1)
            rw [hR1, one_mul]
            by_cases hfi : f v = i
            · rw [ite_eq_left ⟨huT, Or.inr hv2.symm, hfi⟩, ite_eq_left ⟨hv2, hfi⟩]
            · rw [ite_eq_right (fun h => hfi h.2.2), ite_eq_right (fun h => hfi h.2)]
          · have hno : ¬ G.uHasChild u v.1 := by
              rintro (h | h)
              · exact hv1 h.symm
              · exact hv2 h.symm
            rw [ite_eq_right (fun h => hno h.2.1), ite_eq_right (fun h => hv1 h.1),
                ite_eq_right (fun h => hv2 h.1), mul_one]
      simp_rw [hTwo, Finset.prod_mul_distrib, pow_add]
      congr 1
      · by_cases h1 : G.uChild₁ u ∈ A_S
        · rw [dite_eq_left h1, Finset.prod_eq_single ⟨G.uChild₁ u, h1⟩]
          · by_cases hfi : f ⟨G.uChild₁ u, h1⟩ = i
            · rw [ite_eq_left ⟨rfl, hfi⟩, ite_eq_left hfi, pow_one]
            · rw [ite_eq_right (fun h => hfi h.2), ite_eq_right hfi, pow_zero]
          · intro v _ hne; exact ite_eq_right (fun h => hne (Subtype.ext h.1))
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [dite_eq_right h1, pow_zero]
          exact Finset.prod_eq_one (fun v _ => ite_eq_right (fun (h : v.1 = G.uChild₁ u ∧ f v = i) => h1 (h.1 ▸ v.2)))
      · by_cases h2 : G.uChild₂ u ∈ A_S
        · rw [dite_eq_left h2, Finset.prod_eq_single ⟨G.uChild₂ u, h2⟩]
          · by_cases hfi : f ⟨G.uChild₂ u, h2⟩ = i
            · rw [ite_eq_left ⟨rfl, hfi⟩, ite_eq_left hfi, pow_one]
            · rw [ite_eq_right (fun h => hfi h.2), ite_eq_right hfi, pow_zero]
          · intro v _ hne; exact ite_eq_right (fun h => hne (Subtype.ext h.1))
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [dite_eq_right h2, pow_zero]
          exact Finset.prod_eq_one (fun v _ => ite_eq_right (fun (h : v.1 = G.uChild₂ u ∧ f v = i) => h2 (h.1 ▸ v.2)))
    · dsimp only [exp]; rw [ite_eq_right huT, pow_zero]
      exact Finset.prod_eq_one (fun v _ => ite_eq_right (fun h => huT h.1))
  have hAvgF : ∀ f : ↥A_S → I_e,
      (∑ y : U → I_e → Bool, (∏ _u : U, ∏ _i : I_e, ((1 : ℝ) / 2)) *
        ((∏ v : ↥A_S, coeff v (f v)) * (∏ v : ↥A_S, signFac y v (f v)))) =
      (∏ v : ↥A_S, coeff v (f v)) *
        (if ∀ u : U, ∀ i : I_e, exp f u i ≠ 1 then 1 else 0) := by
    intro f
    have hPull : ∀ y : U → I_e → Bool,
        (∏ _u : U, ∏ _i : I_e, ((1 : ℝ) / 2)) *
          ((∏ v : ↥A_S, coeff v (f v)) * (∏ v : ↥A_S, signFac y v (f v))) =
        (∏ v : ↥A_S, coeff v (f v)) *
          ∏ u : U, ∏ i : I_e, (((1 : ℝ) / 2) * sgn (y u i) ^ exp f u i) := by
      intro y
      rw [hSignProd f y]
      have hIn : ∀ u : U, (∏ _i : I_e, ((1 : ℝ) / 2)) * (∏ i : I_e, sgn (y u i) ^ exp f u i) =
          ∏ i : I_e, (((1 : ℝ) / 2) * sgn (y u i) ^ exp f u i) := fun u =>
        (Finset.prod_mul_distrib).symm
      have hOut : (∏ _u : U, ∏ _i : I_e, ((1 : ℝ) / 2)) * (∏ u : U, ∏ i : I_e, sgn (y u i) ^ exp f u i) =
          ∏ u : U, ∏ i : I_e, (((1 : ℝ) / 2) * sgn (y u i) ^ exp f u i) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl (fun u _ => hIn u)
      calc (∏ _u : U, ∏ _i : I_e, ((1 : ℝ) / 2)) *
            ((∏ v : ↥A_S, coeff v (f v)) * (∏ u : U, ∏ i : I_e, sgn (y u i) ^ exp f u i))
          = (∏ v : ↥A_S, coeff v (f v)) *
            ((∏ _u : U, ∏ _i : I_e, ((1 : ℝ) / 2)) * (∏ u : U, ∏ i : I_e, sgn (y u i) ^ exp f u i)) := by ring
        _ = (∏ v : ↥A_S, coeff v (f v)) *
            ∏ u : U, ∏ i : I_e, (((1 : ℝ) / 2) * sgn (y u i) ^ exp f u i) := by rw [hOut]
    simp_rw [hPull, ← Finset.mul_sum]
    refine congrArg ((∏ v : ↥A_S, coeff v (f v)) * ·) ?_
    rw [← Fintype.prod_sum (fun (u : U) (g : I_e → Bool) =>
      ∏ i : I_e, (((1 : ℝ) / 2) * sgn (g i) ^ exp f u i))]
    have hIn : ∀ u : U, (∑ g : I_e → Bool, ∏ i : I_e, (((1 : ℝ) / 2) * sgn (g i) ^ exp f u i)) =
        ∏ i : I_e, if exp f u i = 1 then (0 : ℝ) else 1 := by
      intro u
      rw [← Fintype.prod_sum (fun (i : I_e) (b : Bool) => ((1 : ℝ) / 2) * sgn b ^ exp f u i)]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      apply avg_sgn_pow
      dsimp only [exp]
      split_ifs <;> omega
    simp_rw [hIn]
    by_cases hall : ∀ u : U, ∀ i : I_e, exp f u i ≠ 1
    · rw [ite_eq_left hall]
      exact Finset.prod_eq_one (fun u _ => Finset.prod_eq_one (fun i _ => ite_eq_right (hall u i)))
    · rw [ite_eq_right hall]
      push Not at hall
      rcases hall with ⟨u₀, i₀, h1⟩
      exact Finset.prod_eq_zero (Finset.mem_univ u₀)
        (Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_left h1))
  rw [Finset.sum_congr rfl (fun f _ => hAvgF f)]
  -- Now split on `A_S = dgF e` vs `A_S ⊊ dgF e`!
  by_cases hFull : A_S = dgF e
  · rw [ite_eq_left hFull]
    -- Show `∀ u i, exp f u i ≠ 1` iff `f` is constant!
    have hConst_iff : ∀ f : ↥A_S → I_e,
        (∀ u : U, ∀ i : I_e, exp f u i ≠ 1) ↔ (∀ v₁ v₂ : ↥A_S, f v₁ = f v₂) := by
      intro f
      constructor
      · intro hno v₁ v₂
        have hconn := dgTreeE_connected G X_T Y_T e v₁.1 (hA_S v₁.2) v₂.1 (hA_S v₂.2)
        have hInd : ∀ x, Relation.ReflTransGen (G.edgeAdj T_e (dgF e)) v₁.1 x →
            ∀ hx : x ∈ A_S, f v₁ = f ⟨x, hx⟩ := by
          intro x hp
          induction hp with
          | refl => intro hx; rfl
          | @tail a b _ hab ih =>
            intro hb
            rcases hab with ⟨haF, hbF, u, huT, hconn_u⟩
            have haA : a ∈ A_S := hFull.symm ▸ haF
            have hStep : f ⟨a, haA⟩ = f ⟨b, hb⟩ := by
              by_contra hne
              rcases hconn_u with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · have h1 := hno u (f ⟨G.uChild₁ u, haA⟩)
                dsimp only [exp] at h1
                rw [ite_eq_left huT, dite_eq_left haA, dite_eq_left hb,
                    ite_eq_left rfl, ite_eq_right (Ne.symm hne)] at h1
                omega
              · have h1 := hno u (f ⟨G.uChild₂ u, haA⟩)
                dsimp only [exp] at h1
                rw [ite_eq_left huT, dite_eq_left hb, dite_eq_left haA,
                    ite_eq_right (Ne.symm hne), ite_eq_left rfl] at h1
                omega
            exact (ih haA).trans hStep
        exact hInd v₂.1 hconn v₂.2
      · intro hconst u i
        dsimp only [exp]
        by_cases huT : u ∈ T_e
        · have huIn := Finset.mem_filter.mp (dgTreeE_sub_uIn G X_T Y_T e huT)
          have h1 : G.uChild₁ u ∈ A_S := hFull.symm ▸ huIn.2.1
          have h2 : G.uChild₂ u ∈ A_S := hFull.symm ▸ huIn.2.2
          rw [ite_eq_left huT, dite_eq_left h1, dite_eq_left h2,
              hconst ⟨G.uChild₁ u, h1⟩ ⟨G.uChild₂ u, h2⟩]
          by_cases hfi : f ⟨G.uChild₂ u, h2⟩ = i
          · rw [ite_eq_left hfi]; omega
          · rw [ite_eq_right hfi]; omega
        · rw [ite_eq_right huT]; omega
    -- Only the constant function `f₀ := fun _ => actualLeg G X_T Y_T e pay` survives!
    let f₀ : ↥A_S → I_e := fun _ => actualLeg G X_T Y_T e pay
    rw [Finset.sum_eq_single f₀]
    · rw [ite_eq_left ((hConst_iff f₀).mpr (fun _ _ => rfl)), mul_one]
      have hInd1 : ∀ v : ↥A_S, coeff v (f₀ v) = if v.1 = dgRepV G X_T Y_T e then F_e (actualLeg G X_T Y_T e pay) else 1 := by
        intro v; dsimp only [coeff, f₀]
        have htriv : ∀ l : dgInc G X_T Y_T e, (l.1.1 = v.1 ∨ G.dir l.1.1 v.1) →
            projPay G X_T Y_T l.1 pay = actualLeg G X_T Y_T e pay l := fun _ _ => rfl
        rw [ite_eq_left htriv, one_mul]
      simp_rw [hInd1]
      have hRepA : dgRepV G X_T Y_T e ∈ A_S := hFull.symm ▸ dgRepV_mem G X_T Y_T e
      rw [Finset.prod_eq_single ⟨dgRepV G X_T Y_T e, hRepA⟩]
      · exact ite_eq_left rfl
      · intro v _ hne; exact ite_eq_right (fun h => hne (Subtype.ext h))
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro f _ hne
      by_cases hC : ∀ u : U, ∀ i : I_e, exp f u i ≠ 1
      · rw [ite_eq_left hC, mul_one]
        have hconst := (hConst_iff f).mp hC
        have hRepA : dgRepV G X_T Y_T e ∈ A_S := hFull.symm ▸ dgRepV_mem G X_T Y_T e
        set i₀ := f ⟨dgRepV G X_T Y_T e, hRepA⟩
        have hne_i : i₀ ≠ actualLeg G X_T Y_T e pay := by
          intro hEq; apply hne; funext v
          exact (hconst v ⟨dgRepV G X_T Y_T e, hRepA⟩).trans hEq
        have hexL : ∃ l : dgInc G X_T Y_T e, projPay G X_T Y_T l.1 pay ≠ i₀ l := by
          by_contra hall; push Not at hall
          exact hne_i (funext fun l => (hall l).symm)
        rcases hexL with ⟨l, hlne⟩
        have hlMem : l.1.1 ∈ dgF e ∪ TransferCalculus.paSet G (dgF e) := (Finset.mem_filter.mp l.2).2
        have hexV : ∃ v : ↥A_S, l.1.1 = v.1 ∨ G.dir l.1.1 v.1 := by
          rcases Finset.mem_union.mp hlMem with hvF | hpa
          · exact ⟨⟨l.1.1, hFull.symm ▸ hvF⟩, Or.inl rfl⟩
          · rcases (Finset.mem_filter.mp hpa).2 with ⟨v, hvF, hdir⟩
            exact ⟨⟨v, hFull.symm ▸ hvF⟩, Or.inr hdir⟩
        rcases hexV with ⟨v, hv⟩
        refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
        dsimp only [coeff]
        rw [hconst v ⟨dgRepV G X_T Y_T e, hRepA⟩]
        rw [ite_eq_right (fun h => hlne (h l hv)), zero_mul]
      · rw [ite_eq_right hC, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hFull]
    -- `A_S` is nonempty and strictly contained in `dgF e`: find a cut edge `u ∈ T_e`!
    rcases Finset.nonempty_iff_ne_empty.mpr hEmp with ⟨x₀, hx₀⟩
    have hExOut : ∃ y₀ ∈ dgF e, y₀ ∉ A_S := by
      by_contra hall; push Not at hall
      exact hFull (Finset.Subset.antisymm hA_S hall)
    rcases hExOut with ⟨y₀, hy₀F, hy₀NotA⟩
    have hconn := dgTreeE_connected G X_T Y_T e x₀ (hA_S hx₀) y₀ hy₀F
    have hCut : ∃ u ∈ T_e, (G.uChild₁ u ∈ A_S ∧ G.uChild₂ u ∉ A_S) ∨
        (G.uChild₁ u ∉ A_S ∧ G.uChild₂ u ∈ A_S) := by
      have hWalk : ∀ z, Relation.ReflTransGen (G.edgeAdj T_e (dgF e)) x₀ z → z ∉ A_S →
          ∃ u ∈ T_e, (G.uChild₁ u ∈ A_S ∧ G.uChild₂ u ∉ A_S) ∨
            (G.uChild₁ u ∉ A_S ∧ G.uChild₂ u ∈ A_S) := by
        intro z hp
        induction hp with
        | refl => intro hnot; exact absurd hx₀ hnot
        | @tail a b _ hab ih =>
          intro hbNot
          by_cases haA : a ∈ A_S
          · rcases hab with ⟨_, _, u, huT, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact ⟨u, huT, Or.inl ⟨haA, hbNot⟩⟩
            · exact ⟨u, huT, Or.inr ⟨hbNot, haA⟩⟩
          · exact ih haA
      exact hWalk y₀ hconn hy₀NotA
    rcases hCut with ⟨u₀, hu₀T, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · refine Finset.sum_eq_zero (fun f _ => ?_)
      have hNotAll : ¬ ∀ u : U, ∀ i : I_e, exp f u i ≠ 1 := by
        intro hall
        have hEq := hall u₀ (f ⟨G.uChild₁ u₀, h1⟩)
        dsimp only [exp] at hEq
        rw [ite_eq_left hu₀T, dite_eq_left h1, dite_eq_right h2, ite_eq_left rfl] at hEq
        omega
      rw [ite_eq_right hNotAll, mul_zero]
    · refine Finset.sum_eq_zero (fun f _ => ?_)
      have hNotAll : ¬ ∀ u : U, ∀ i : I_e, exp f u i ≠ 1 := by
        intro hall
        have hEq := hall u₀ (f ⟨G.uChild₂ u₀, h2⟩)
        dsimp only [exp] at hEq
        rw [ite_eq_left hu₀T, dite_eq_right h1, dite_eq_left h2, ite_eq_left rfl] at hEq
        omega
      rw [ite_eq_right hNotAll, mul_zero]

/-! #### Old Character Parity Signs (for arbitrary Semi-Markovian ADMGs) -/

/-- Old character sign at vertex `u : V` using `b : V → V → Bool` (one fair bit per `(u, c)`). -/
noncomputable def oldChar (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V)
    (u : V) (b : V → V → Bool) : ℝ :=
  (if u ∈ dgH G X_T Y_T then
    ∏ c ∈ (dgT G X_T Y_T).filter (G.dir u), sgn (b u c)
   else sgn (b u u)) *
  (∏ p ∈ (dgW G X_T Y_T).filter (fun p => G.dir p u), sgn (b p u))

lemma oldChar_local (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V) (u : V)
    {b₁ b₂ : V → V → Bool} (hu : b₁ u = b₂ u) (hpa : ∀ p, G.dir p u → b₁ p = b₂ p) :
    oldChar G X_T Y_T u b₁ = oldChar G X_T Y_T u b₂ := by
  unfold oldChar
  congr 1
  · rw [hu]
  · refine Finset.prod_congr rfl (fun p hp => ?_)
    rw [hpa p (Finset.mem_filter.mp hp).2]

lemma oldChar_sum_zero (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V)
    (u : V) (b : V → V → Bool) :
    ∑ s : V → Bool, oldChar G X_T Y_T u (Function.update b u s) = 0 := by
  dsimp only [oldChar]
  have hPa : ∀ s : V → Bool,
      (∏ p ∈ (dgW G X_T Y_T).filter (fun p => G.dir p u), sgn (Function.update b u s p u)) =
      ∏ p ∈ (dgW G X_T Y_T).filter (fun p => G.dir p u), sgn (b p u) := by
    intro s; refine Finset.prod_congr rfl (fun p hp => ?_)
    have hne : p ≠ u := fun h => G.acyclic u (Relation.TransGen.single (h ▸ (Finset.mem_filter.mp hp).2))
    rw [Function.update_of_ne hne]
  simp_rw [hPa, Function.update_self, ← Finset.sum_mul]
  suffices h0 : (∑ s : V → Bool,
      if u ∈ dgH G X_T Y_T then ∏ c ∈ (dgT G X_T Y_T).filter (G.dir u), sgn (s c)
      else sgn (s u)) = 0 by
    rw [h0, zero_mul]
  by_cases huH : u ∈ dgH G X_T Y_T
  · simp_rw [ite_eq_left huH]
    rcases dgH_exists_child_in_dgT huH with ⟨c₀, hc₀T, huc₀⟩
    have hc₀Mem : c₀ ∈ (dgT G X_T Y_T).filter (G.dir u) := Finset.mem_filter.mpr ⟨hc₀T, huc₀⟩
    have hProd : ∀ s : V → Bool,
        (∏ c ∈ (dgT G X_T Y_T).filter (G.dir u), sgn (s c)) =
        ∏ c : V, if c ∈ (dgT G X_T Y_T).filter (G.dir u) then sgn (s c) else 1 := fun s => by
      symm; simpa [Finset.univ_inter] using Finset.prod_ite_mem Finset.univ ((dgT G X_T Y_T).filter (G.dir u)) (fun c => sgn (s c))
    simp_rw [hProd]
    rw [← Fintype.prod_sum (fun (c : V) (x : Bool) =>
      if c ∈ (dgT G X_T Y_T).filter (G.dir u) then sgn x else 1)]
    refine Finset.prod_eq_zero (Finset.mem_univ c₀) ?_
    simp_rw [ite_eq_left hc₀Mem]; exact sum_sgn
  · simp_rw [ite_eq_right huH]
    have hProd : ∀ s : V → Bool, sgn (s u) = ∏ c : V, if c = u then sgn (s c) else 1 := fun s => by simp
    simp_rw [hProd]
    rw [← Fintype.prod_sum (fun (c : V) (x : Bool) => if c = u then sgn x else 1)]
    refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
    simp only [ite_true]; exact sum_sgn

lemma sumOldChar_zero_of_not_parity (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V)
    {p : Finset V × Finset V} {A : Finset V}
    (hNotParity : ¬ ((∀ w ∈ dgH G X_T Y_T ∩ ((dgW G X_T Y_T \ p.2) \ (p.1 ∩ dgW G X_T Y_T)),
        ∀ c ∈ dgT G X_T Y_T, G.dir w c → (w ∈ A ↔ c ∈ A)) ∧
      (∀ w ∈ ((dgW G X_T Y_T \ p.2) \ (p.1 ∩ dgW G X_T Y_T)) \ dgH G X_T Y_T,
        w ∉ A ∧ ∀ c ∈ A, ¬ G.dir w c)))
    (base : V → V → Bool) :
    let W := dgW G X_T Y_T
    let J := p.1 ∩ W
    let Q := W \ p.2
    sumOn (Q \ J) (fun b : V → V → Bool =>
      (∏ _u ∈ Q \ A, ((2 : ℝ) ^ Fintype.card V)⁻¹) *
      (∏ u ∈ A, ((2 : ℝ) ^ Fintype.card V)⁻¹ * oldChar G X_T Y_T u b)) base = 0 := by
  dsimp only
  set T := dgT G X_T Y_T
  set H := dgH G X_T Y_T
  set W := dgW G X_T Y_T
  set J := p.1 ∩ W
  set Q := W \ p.2
  let ownCond (w c : V) : Prop := w ∈ A ∧ ((w ∈ H ∧ c ∈ T ∧ G.dir w c) ∨ (w ∉ H ∧ c = w))
  let parCond (w c : V) : Prop := c ∈ A ∧ w ∈ W ∧ G.dir w c
  let exp (w c : V) : ℕ := (if ownCond w c then 1 else 0) + (if parCond w c then 1 else 0)
  have hFactor : ∀ b : V → V → Bool,
      (∏ u ∈ A, oldChar G X_T Y_T u b) = ∏ w : V, ∏ c : V, sgn (b w c) ^ exp w c := by
    intro b
    unfold oldChar
    rw [Finset.prod_mul_distrib]
    have h1 : (∏ u ∈ A, if u ∈ H then ∏ c ∈ T.filter (G.dir u), sgn (b u c) else sgn (b u u)) =
        ∏ w : V, ∏ c : V, sgn (b w c) ^ (if ownCond w c then 1 else 0) := by
      have hSub : ∀ u ∈ A,
          (if u ∈ H then ∏ c ∈ T.filter (G.dir u), sgn (b u c) else sgn (b u u)) =
          ∏ c : V, sgn (b u c) ^ (if ownCond u c then 1 else 0) := by
        intro u huA
        by_cases huH : u ∈ H
        · rw [ite_eq_left huH]
          have hE : ∀ c : V, sgn (b u c) ^ (if ownCond u c then 1 else 0) =
              if c ∈ T.filter (G.dir u) then sgn (b u c) else 1 := by
            intro c
            by_cases hc : c ∈ T.filter (G.dir u)
            · rw [ite_eq_left ⟨huA, Or.inl ⟨huH, (Finset.mem_filter.mp hc).1, (Finset.mem_filter.mp hc).2⟩⟩,
                  ite_eq_left hc, pow_one]
            · have hnot : ¬ ownCond u c := by
                rintro ⟨_, ⟨_, hcT, huc⟩ | ⟨hnh, _⟩⟩
                · exact hc (Finset.mem_filter.mpr ⟨hcT, huc⟩)
                · exact hnh huH
              rw [ite_eq_right hnot, ite_eq_right hc, pow_zero]
          simp_rw [hE]
          rw [Finset.prod_ite_mem Finset.univ, Finset.univ_inter]
        · rw [ite_eq_right huH]
          have hE : ∀ c : V, sgn (b u c) ^ (if ownCond u c then 1 else 0) =
              if c = u then sgn (b u c) else 1 := by
            intro c
            by_cases hcu : c = u
            · subst hcu
              rw [ite_eq_left ⟨huA, Or.inr ⟨huH, rfl⟩⟩, ite_eq_left rfl, pow_one]
            · have hnot : ¬ ownCond u c := by
                rintro ⟨_, ⟨hh, _⟩ | ⟨_, hEq⟩⟩
                · exact huH hh
                · exact hcu hEq
              rw [ite_eq_right hnot, ite_eq_right hcu, pow_zero]
          simp_rw [hE]; simp
      rw [Finset.prod_congr rfl hSub]
      symm
      rw [← Finset.prod_subset (Finset.subset_univ A)]
      intro w _ hwNotA
      exact Finset.prod_eq_one (fun c _ => by rw [ite_eq_right (fun h => hwNotA h.1), pow_zero])
    have h2 : (∏ u ∈ A, ∏ p' ∈ W.filter (fun p' => G.dir p' u), sgn (b p' u)) =
        ∏ w : V, ∏ c : V, sgn (b w c) ^ (if parCond w c then 1 else 0) := by
      have hSub : ∀ c : V,
          (if c ∈ A then ∏ w ∈ W.filter (fun p' => G.dir p' c), sgn (b w c) else 1) =
          ∏ w : V, sgn (b w c) ^ (if parCond w c then 1 else 0) := by
        intro c
        by_cases hcA : c ∈ A
        · rw [ite_eq_left hcA]
          have hE : ∀ w : V, sgn (b w c) ^ (if parCond w c then 1 else 0) =
              if w ∈ W.filter (fun p' => G.dir p' c) then sgn (b w c) else 1 := by
            intro w
            by_cases hw : w ∈ W.filter (fun p' => G.dir p' c)
            · rw [ite_eq_left ⟨hcA, (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩,
                  ite_eq_left hw, pow_one]
            · rw [ite_eq_right (fun ⟨_, hwW, hwc⟩ => hw (Finset.mem_filter.mpr ⟨hwW, hwc⟩)),
                  ite_eq_right hw, pow_zero]
          simp_rw [hE]
          rw [Finset.prod_ite_mem Finset.univ, Finset.univ_inter]
        · rw [ite_eq_right hcA]
          symm
          exact Finset.prod_eq_one (fun w _ => by rw [ite_eq_right (fun h => hcA h.1), pow_zero])
      rw [Finset.prod_comm]
      simp_rw [← hSub]
      rw [Finset.prod_ite_mem Finset.univ, Finset.univ_inter]
    rw [h1, h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun w _ => ?_)
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun c _ => (pow_add _ _ _).symm)
  have hConstSplit : ∀ b : V → V → Bool,
      (∏ _u ∈ Q \ A, ((2 : ℝ) ^ Fintype.card V)⁻¹) *
        (∏ u ∈ A, ((2 : ℝ) ^ Fintype.card V)⁻¹ * oldChar G X_T Y_T u b) =
      ((∏ _u ∈ Q \ A, ((2 : ℝ) ^ Fintype.card V)⁻¹) *
        (∏ _u ∈ A, ((2 : ℝ) ^ Fintype.card V)⁻¹)) *
        (∏ w : V, ∏ c : V, sgn (b w c) ^ exp w c) := by
    intro b; rw [Finset.prod_mul_distrib, hFactor b]; ring
  rw [sumOn_congr (fun b _ => hConstSplit b), sumOn_mul_const_left (fun _ _ => rfl),
      sumOn_prod_coord (Q \ J) (fun w s => ∏ c : V, sgn (s c) ^ exp w c) base]
  have hExOdd : ∃ w₀ ∈ Q \ J, ∃ c₀ : V, exp w₀ c₀ = 1 := by
    by_contra hAll; push Not at hAll
    apply hNotParity
    refine ⟨?_, ?_⟩
    · intro w hw c hcT hwc
      obtain ⟨hwH, hwQJ⟩ := Finset.mem_inter.mp hw
      have hwW : w ∈ W := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hwQJ).1).1
      have hne := hAll w hwQJ c
      dsimp only [exp] at hne
      have h1 : ownCond w c ↔ w ∈ A := ⟨fun h => h.1, fun hwA => ⟨hwA, Or.inl ⟨hwH, hcT, hwc⟩⟩⟩
      have h2 : parCond w c ↔ c ∈ A := ⟨fun h => h.1, fun hcA => ⟨hcA, hwW, hwc⟩⟩
      by_cases hwA : w ∈ A <;> by_cases hcA : c ∈ A
      · exact ⟨fun _ => hcA, fun _ => hwA⟩
      · exfalso; apply hne
        rw [ite_eq_left (h1.mpr hwA), ite_eq_right (fun h => hcA (h2.mp h))]
      · exfalso; apply hne
        rw [ite_eq_right (fun h => hwA (h1.mp h)), ite_eq_left (h2.mpr hcA)]
      · exact ⟨fun h => absurd h hwA, fun h => absurd h hcA⟩
    · intro w hw
      obtain ⟨hwQJ, hwNotH⟩ := Finset.mem_sdiff.mp hw
      have hwW : w ∈ W := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hwQJ).1).1
      refine ⟨?_, ?_⟩
      · intro hwA
        have hne := hAll w hwQJ w
        have hnotpar : ¬ parCond w w := fun h => G.acyclic w (Relation.TransGen.single h.2.2)
        dsimp only [exp] at hne
        rw [ite_eq_left ⟨hwA, Or.inr ⟨hwNotH, rfl⟩⟩, ite_eq_right hnotpar] at hne
        exact hne rfl
      · intro c hcA hwc
        have hne := hAll w hwQJ c
        have hcw : c ≠ w := fun h => G.acyclic w (Relation.TransGen.single (h ▸ hwc))
        have hnotown : ¬ ownCond w c := by
          rintro ⟨_, ⟨hh, _⟩ | ⟨_, hEq⟩⟩
          · exact hwNotH hh
          · exact hcw hEq
        dsimp only [exp] at hne
        rw [ite_eq_right hnotown, ite_eq_left ⟨hcA, hwW, hwc⟩] at hne
        exact hne rfl
  rcases hExOdd with ⟨w₀, hw₀, c₀, hexp1⟩
  suffices hZero : (∏ w ∈ Q \ J, ∑ s : V → Bool, ∏ c : V, sgn (s c) ^ exp w c) = 0 by
    rw [hZero, mul_zero, mul_zero]
  refine Finset.prod_eq_zero hw₀ ?_
  rw [← Fintype.prod_sum (fun (c : V) (x : Bool) => sgn x ^ exp w₀ c)]
  refine Finset.prod_eq_zero (Finset.mem_univ c₀) ?_
  simp_rw [hexp1, pow_one]; exact sum_sgn

lemma sumOldChar_target_pos (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V) :
    0 < sumOn (dgH G X_T Y_T)
      (fun b : V → V → Bool =>
        (∏ _u ∈ dgT G X_T Y_T \ dgT G X_T Y_T, ((2 : ℝ) ^ Fintype.card V)⁻¹) *
        (∏ u ∈ dgT G X_T Y_T, ((2 : ℝ) ^ Fintype.card V)⁻¹ * oldChar G X_T Y_T u b))
      (fun _ _ => true) := by
  set T := dgT G X_T Y_T
  set H := dgH G X_T Y_T
  set W := dgW G X_T Y_T
  have hConst : ∀ b : V → V → Bool, (∀ v ∈ Finset.univ \ H, b v = fun _ => true) →
      (∏ u ∈ T, oldChar G X_T Y_T u b) = 1 := by
    intro b hb
    unfold oldChar
    rw [Finset.prod_mul_distrib]
    have h1 : (∏ u ∈ T, if u ∈ H then ∏ c ∈ T.filter (G.dir u), sgn (b u c) else sgn (b u u)) =
        ∏ u ∈ H, ∏ c ∈ T.filter (G.dir u), sgn (b u c) := by
      rw [← Finset.prod_subset (dgH_sub_dgT G X_T Y_T)]
      · exact Finset.prod_congr rfl (fun u hu => ite_eq_left hu)
      · intro u _ huNotH
        rw [ite_eq_right huNotH, hb u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huNotH⟩)]; rfl
    have h2 : (∏ u ∈ T, ∏ p ∈ W.filter (fun p => G.dir p u), sgn (b p u)) =
        ∏ u ∈ T, ∏ p ∈ H.filter (fun p => G.dir p u), sgn (b p u) := by
      refine Finset.prod_congr rfl (fun u _ => ?_)
      have hSub : H.filter (fun p => G.dir p u) ⊆ W.filter (fun p => G.dir p u) :=
        Finset.filter_subset_filter _ ((dgH_sub_dgT G X_T Y_T).trans (dgT_sub_dgW G X_T Y_T))
      symm; refine Finset.prod_subset hSub (fun p hp hpNotH => ?_)
      have hpNH : p ∉ H := fun hh => hpNotH (Finset.mem_filter.mpr ⟨hh, (Finset.mem_filter.mp hp).2⟩)
      rw [hb p (Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hpNH⟩)]; rfl
    rw [h1, h2]
    have hSwap : (∏ u ∈ T, ∏ p ∈ H.filter (fun p => G.dir p u), sgn (b p u)) =
        ∏ p ∈ H, ∏ u ∈ T.filter (G.dir p), sgn (b p u) := by
      have hL : ∀ u ∈ T, (∏ p ∈ H.filter (fun p => G.dir p u), sgn (b p u)) =
          ∏ p ∈ H, if G.dir p u then sgn (b p u) else 1 := fun u _ => by rw [Finset.prod_filter]
      have hR : ∀ p ∈ H, (∏ u ∈ T.filter (G.dir p), sgn (b p u)) =
          ∏ u ∈ T, if G.dir p u then sgn (b p u) else 1 := fun p _ => by rw [Finset.prod_filter]
      rw [Finset.prod_congr rfl hL, Finset.prod_comm, Finset.prod_congr rfl hR]
    rw [hSwap, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun p _ => by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one (fun u _ => sgn_mul_self _))
  have hSimpl : ∀ b : V → V → Bool, (∀ v ∈ Finset.univ \ H, b v = fun _ => true) →
      (∏ _u ∈ T \ T, ((2 : ℝ) ^ Fintype.card V)⁻¹) *
        (∏ u ∈ T, ((2 : ℝ) ^ Fintype.card V)⁻¹ * oldChar G X_T Y_T u b) =
      ∏ _u ∈ T, ((2 : ℝ) ^ Fintype.card V)⁻¹ := by
    intro b hb
    rw [Finset.sdiff_self, Finset.prod_empty, one_mul, Finset.prod_mul_distrib, hConst b hb, mul_one]
  rw [sumOn_congr hSimpl, sumOn_const]
  refine mul_pos (Nat.cast_pos.mpr (Finset.prod_pos (fun _ _ => Fintype.card_pos))) ?_
  exact Finset.prod_pos (fun _ _ => inv_pos.mpr (pow_pos (by norm_num) _))

end TreeRealizationAndCharacters

/-! ### Section 3A: Clean-Fork Components, Anchors, Forward Routing & Algebraic Cancellation -/

section CleanForkAndRouting

open scoped BigOperators Classical

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- Directed edge chain `x → mids[0] → ... → mids[k-1] → y` in `G`. -/
def PathEdges (G : SemiMarkovianGraph V U) : V → List V → V → Prop
  | x, [], y => G.dir x y
  | x, v :: vs, y => G.dir x v ∧ PathEdges G v vs y

lemma PathEdges_transGen {G : SemiMarkovianGraph V U} {x y : V} {mids : List V}
    (h : PathEdges G x mids y) : Relation.TransGen G.dir x y := by
  induction mids generalizing x with
  | nil => exact Relation.TransGen.single h
  | cons v vs ih => exact Relation.TransGen.head h.1 (ih h.2)

lemma PathEdges_notMem_left {G : SemiMarkovianGraph V U} {x y : V} {mids : List V}
    (h : PathEdges G x mids y) : x ∉ mids := by
  have hAux : ∀ (a : V) (l : List V), PathEdges G a l y → ∀ z ∈ l, Relation.TransGen G.dir a z := by
    intro a l
    induction l generalizing a with
    | nil => intro _ z hz; simp at hz
    | cons v vs ih =>
      intro hl z hz
      rcases List.mem_cons.mp hz with rfl | hvs
      · exact Relation.TransGen.single hl.1
      · exact Relation.TransGen.head hl.1 (ih v hl.2 z hvs)
  intro hx
  exact G.acyclic x (hAux x mids h x hx)

lemma PathEdges_notMem_right {G : SemiMarkovianGraph V U} {x y : V} {mids : List V}
    (h : PathEdges G x mids y) : y ∉ mids := by
  induction mids generalizing x with
  | nil => simp
  | cons v vs ih =>
    intro hy
    rcases List.mem_cons.mp hy with rfl | hvs
    · exact G.acyclic y (PathEdges_transGen h.2)
    · exact ih h.2 hvs

lemma PathEdges_nodup {G : SemiMarkovianGraph V U} {x y : V} {mids : List V}
    (h : PathEdges G x mids y) : mids.Nodup := by
  induction mids generalizing x with
  | nil => exact List.nodup_nil
  | cons v vs ih =>
    exact List.nodup_cons.mpr ⟨PathEdges_notMem_left h.2, ih h.2⟩

lemma PathEdges_wireRowAt_local {G : SemiMarkovianGraph V U} {x y : V} {mids : List V}
    (h : PathEdges G x mids y) (v : V) {a₁ a₂ : Bool} {s₁ s₂ : V → Bool}
    (ha : mids.head? = some v → a₁ = a₂)
    (hv : s₁ v = s₂ v) (hpa : ∀ p, G.dir p v → s₁ p = s₂ p) :
    wireRowAt a₁ mids v s₁ = wireRowAt a₂ mids v s₂ := by
  induction mids generalizing x a₁ a₂ with
  | nil => rfl
  | cons v₀ rest ih =>
    dsimp only [wireRowAt]
    by_cases hv₀ : v = v₀
    · subst hv₀
      rw [ite_eq_left rfl, ite_eq_left rfl, ha rfl, hv]
    · rw [ite_eq_right hv₀, ite_eq_right hv₀]
      apply ih h.2
      · intro hhead
        cases rest with
        | nil => simp at hhead
        | cons r rs =>
          have hvr : v = r := (Option.some.inj hhead).symm
          subst hvr
          exact hpa v₀ h.2.1

lemma PathEdges_wireEndBit_local {G : SemiMarkovianGraph V U} {x y : V} {mids : List V}
    (h : PathEdges G x mids y) {a₁ a₂ : Bool} {s₁ s₂ : V → Bool}
    (ha : mids = [] → a₁ = a₂) (hpa : ∀ p, G.dir p y → s₁ p = s₂ p) :
    wireEndBit a₁ mids s₁ = wireEndBit a₂ mids s₂ := by
  induction mids generalizing x a₁ a₂ with
  | nil => exact ha rfl
  | cons v₀ rest ih =>
    dsimp only [wireEndBit]
    apply ih h.2
    intro hnil; subst hnil; exact hpa v₀ h.2

/-- Latent-sourced directed chain from confounder `u : U` to `y : V` through `mids : List V`. -/
def LatPathEdges (G : SemiMarkovianGraph V U) (u : U) : List V → V → Prop
  | [], y => G.uHasChild u y
  | v₀ :: rest, y => G.uHasChild u v₀ ∧ PathEdges G v₀ rest y

lemma LatPathEdges_nodup {G : SemiMarkovianGraph V U} {u : U} {mids : List V} {y : V}
    (h : LatPathEdges G u mids y) : mids.Nodup := by
  cases mids with
  | nil => exact List.nodup_nil
  | cons v₀ rest => exact List.nodup_cons.mpr ⟨PathEdges_notMem_left h.2, PathEdges_nodup h.2⟩

lemma LatPathEdges_wireRowAt_local {G : SemiMarkovianGraph V U} {u : U} {mids : List V} {y : V}
    (h : LatPathEdges G u mids y) (v : V) {a₁ a₂ : Bool} {s₁ s₂ : V → Bool}
    (ha : G.uHasChild u v → a₁ = a₂)
    (hv : s₁ v = s₂ v) (hpa : ∀ p, G.dir p v → s₁ p = s₂ p) :
    wireRowAt a₁ mids v s₁ = wireRowAt a₂ mids v s₂ := by
  cases mids with
  | nil => rfl
  | cons v₀ rest =>
    dsimp only [wireRowAt]
    by_cases hv₀ : v = v₀
    · subst hv₀
      rw [ite_eq_left rfl, ite_eq_left rfl, ha h.1, hv]
    · rw [ite_eq_right hv₀, ite_eq_right hv₀]
      apply PathEdges_wireRowAt_local h.2 v
      · intro hhead
        cases rest with
        | nil => simp at hhead
        | cons r rs =>
          have hvr : v = r := (Option.some.inj hhead).symm
          subst hvr
          exact hpa v₀ h.2.1
      · exact hv
      · exact hpa

lemma LatPathEdges_wireEndBit_local {G : SemiMarkovianGraph V U} {u : U} {mids : List V} {y : V}
    (h : LatPathEdges G u mids y) {a₁ a₂ : Bool} {s₁ s₂ : V → Bool}
    (ha : G.uHasChild u y → a₁ = a₂) (hpa : ∀ p, G.dir p y → s₁ p = s₂ p) :
    wireEndBit a₁ mids s₁ = wireEndBit a₂ mids s₂ := by
  cases mids with
  | nil => exact ha h
  | cons v₀ rest =>
    dsimp only [wireEndBit]
    apply PathEdges_wireEndBit_local h.2
    · intro hnil; subst hnil; exact hpa v₀ h.2
    · exact hpa

lemma reachVia_exists_pathEdges {G : SemiMarkovianGraph V U} {W : Finset V} {x y : V}
    (h : reachVia G W x y) (hne : x ≠ y) :
    ∃ mids : List V, (∀ v ∈ mids, v ∈ W) ∧ PathEdges G x mids y := by
  refine Relation.ReflTransGen.head_induction_on h (fun hne' => absurd rfl hne') ?_ hne
  intro p q ⟨_, hpq⟩ hqy ih _
  by_cases hq : q = y
  · subst hq; exact ⟨[], fun _ h => by simp at h, hpq⟩
  · rcases ih hq with ⟨mids, hmW, hmP⟩
    have hqW : q ∈ W := by
      rcases Relation.ReflTransGen.cases_head hqy with rfl | ⟨_, ⟨h1, _⟩, _⟩
      · exact absurd rfl hq
      · exact h1
    refine ⟨q :: mids, fun v hv => ?_, hpq, hmP⟩
    rcases List.mem_cons.mp hv with rfl | hvm
    · exact hqW
    · exact hmW v hvm

lemma reachVia_exists_latPathEdges {G : SemiMarkovianGraph V U} {W : Finset V} {u : U} {x y : V}
    (hux : G.uHasChild u x) (h : reachVia G W x y) :
    ∃ mids : List V, (∀ v ∈ mids, v ∈ W) ∧ LatPathEdges G u mids y := by
  by_cases hxy : x = y
  · subst hxy; exact ⟨[], fun _ hv => by simp at hv, hux⟩
  · rcases reachVia_exists_pathEdges h hxy with ⟨rest, hrW, hrP⟩
    have hxW : x ∈ W := by
      rcases Relation.ReflTransGen.cases_head h with rfl | ⟨_, ⟨h1, _⟩, _⟩
      · exact absurd rfl hxy
      · exact h1
    refine ⟨x :: rest, fun v hv => ?_, hux, hrP⟩
    rcases List.mem_cons.mp hv with rfl | hvr
    · exact hxW
    · exact hrW v hvr

lemma reachVia_split_last_in {G : SemiMarkovianGraph V U} {N A : Finset V} {x y : V}
    (h : reachVia G N x y) (_hyNotA : y ∉ A) :
    reachVia G (N \ A) x y ∨
      ∃ a ∈ N ∩ A, ∃ z : V, G.dir a z ∧ reachVia G (N \ A) z y := by
  refine Relation.ReflTransGen.head_induction_on h (Or.inl Relation.ReflTransGen.refl) ?_
  intro p q ⟨hpN, hpq⟩ _ ih
  rcases ih with hClean | hAnc
  · by_cases hpA : p ∈ A
    · exact Or.inr ⟨p, Finset.mem_inter.mpr ⟨hpN, hpA⟩, q, hpq, hClean⟩
    · exact Or.inl (Relation.ReflTransGen.head ⟨Finset.mem_sdiff.mpr ⟨hpN, hpA⟩, hpq⟩ hClean)
  · exact Or.inr hAnc

lemma reachVia_no_entry_into_A {G : SemiMarkovianGraph V U} {N A : Finset V} {x y : V}
    (h : reachVia G N x y) (hxNotA : x ∉ A)
    (hNoPar : ∀ p ∈ N \ A, ∀ v ∈ A, ¬ G.dir p v) :
    y ∉ A ∧ reachVia G (N \ A) x y := by
  refine Relation.ReflTransGen.head_induction_on h (fun hx => ⟨hx, Relation.ReflTransGen.refl⟩) ?_ hxNotA
  intro p q ⟨hpN, hpq⟩ _ ih hpNotA
  have hpNA : p ∈ N \ A := Finset.mem_sdiff.mpr ⟨hpN, hpNotA⟩
  have hqNotA : q ∉ A := fun hqA => hNoPar p hpNA q hqA hpq
  rcases ih hqNotA with ⟨hyNotA, hClean⟩
  exact ⟨hyNotA, Relation.ReflTransGen.head ⟨hpNA, hpq⟩ hClean⟩

/-! #### Clean-Fork Graph & Connected Components on `U_rej` -/

/-- Clean-fork undirected adjacency on `U_rej`: two unselected reports `a ≠ b` joined by a
fork witness (`w ∈ N \ A` or latent `u : U`) whose delivery arms stay in `N \ A`. -/
def cleanForkAdj (G : SemiMarkovianGraph V U) (N A U_rej : Finset V) (a b : V) : Prop :=
  a ∈ U_rej ∧ b ∈ U_rej ∧ a ≠ b ∧
  ((∃ w ∈ N \ A, reachVia G (N \ A) w a ∧ reachVia G (N \ A) w b) ∨
   (∃ u : U,
     (reachVia G (N \ A) (G.uChild₁ u) a ∧ reachVia G (N \ A) (G.uChild₂ u) b) ∨
     (reachVia G (N \ A) (G.uChild₂ u) a ∧ reachVia G (N \ A) (G.uChild₁ u) b)))

lemma cleanForkAdj_symm {G : SemiMarkovianGraph V U} {N A U_rej : Finset V} {a b : V}
    (h : cleanForkAdj G N A U_rej a b) : cleanForkAdj G N A U_rej b a := by
  rcases h with ⟨ha, hb, hne, ⟨w, hw, hwa, hwb⟩ | ⟨u, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩
  · exact ⟨hb, ha, hne.symm, Or.inl ⟨w, hw, hwb, hwa⟩⟩
  · exact ⟨hb, ha, hne.symm, Or.inr ⟨u, Or.inr ⟨h2, h1⟩⟩⟩
  · exact ⟨hb, ha, hne.symm, Or.inr ⟨u, Or.inl ⟨h2, h1⟩⟩⟩

lemma cleanForkAdj_reflTransGen_symm {G : SemiMarkovianGraph V U} {N A U_rej : Finset V} {a b : V}
    (h : Relation.ReflTransGen (cleanForkAdj G N A U_rej) a b) :
    Relation.ReflTransGen (cleanForkAdj G N A U_rej) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y _ hxy ih => exact Relation.ReflTransGen.head (cleanForkAdj_symm hxy) ih

/-- Connected component of `v` in the clean-fork graph on `U_rej`. -/
noncomputable def cleanForkCompOf (G : SemiMarkovianGraph V U) (N A U_rej : Finset V) (v : V) :
    Finset V :=
  U_rej.filter (fun w => v ∈ U_rej ∧ Relation.ReflTransGen (cleanForkAdj G N A U_rej) v w)

/-- The finite set of all clean-fork connected components of `U_rej`. -/
noncomputable def cleanForkComps (G : SemiMarkovianGraph V U) (N A U_rej : Finset V) :
    Finset (Finset V) :=
  U_rej.image (cleanForkCompOf G N A U_rej)

lemma mem_cleanForkCompOf_self {G : SemiMarkovianGraph V U} {N A U_rej : Finset V}
    {v : V} (hv : v ∈ U_rej) : v ∈ cleanForkCompOf G N A U_rej v :=
  Finset.mem_filter.mpr ⟨hv, hv, Relation.ReflTransGen.refl⟩

lemma cleanForkCompOf_subset {G : SemiMarkovianGraph V U} {N A U_rej : Finset V} (v : V) :
    cleanForkCompOf G N A U_rej v ⊆ U_rej :=
  Finset.filter_subset _ U_rej

lemma cleanForkCompOf_eq_of_mem {G : SemiMarkovianGraph V U} {N A U_rej : Finset V}
    {x y : V} (hy : y ∈ cleanForkCompOf G N A U_rej x) :
    cleanForkCompOf G N A U_rej y = cleanForkCompOf G N A U_rej x := by
  obtain ⟨hyU, hxU, hxy⟩ := Finset.mem_filter.mp hy
  ext z; simp only [cleanForkCompOf, Finset.mem_filter]
  exact ⟨fun ⟨hzU, _, hyz⟩ => ⟨hzU, hxU, hxy.trans hyz⟩,
         fun ⟨hzU, _, hxz⟩ => ⟨hzU, hyU, (cleanForkAdj_reflTransGen_symm hxy).trans hxz⟩⟩

lemma cleanForkCompOf_disjoint_or_eq (G : SemiMarkovianGraph V U) (N A U_rej : Finset V) (x y : V) :
    cleanForkCompOf G N A U_rej x = cleanForkCompOf G N A U_rej y ∨
    Disjoint (cleanForkCompOf G N A U_rej x) (cleanForkCompOf G N A U_rej y) := by
  by_cases h : ∃ z, z ∈ cleanForkCompOf G N A U_rej x ∧ z ∈ cleanForkCompOf G N A U_rej y
  · rcases h with ⟨z, hzx, hzy⟩
    left; rw [← cleanForkCompOf_eq_of_mem hzx, cleanForkCompOf_eq_of_mem hzy]
  · right; rw [Finset.disjoint_left]; intro z hzx hzy; exact h ⟨z, hzx, hzy⟩

lemma cleanForkComps_biUnion (G : SemiMarkovianGraph V U) (N A U_rej : Finset V) :
    (cleanForkComps G N A U_rej).biUnion id = U_rej := by
  ext v; simp only [Finset.mem_biUnion, id_eq, cleanForkComps, Finset.mem_image]
  constructor
  · rintro ⟨κ, ⟨x, _, rfl⟩, hv⟩; exact cleanForkCompOf_subset x hv
  · intro hv; exact ⟨cleanForkCompOf G N A U_rej v, ⟨v, hv, rfl⟩, mem_cleanForkCompOf_self hv⟩

lemma cleanForkComps_pairwise_disjoint (G : SemiMarkovianGraph V U) (N A U_rej : Finset V)
    {κ₁ κ₂ : Finset V} (h1 : κ₁ ∈ cleanForkComps G N A U_rej)
    (h2 : κ₂ ∈ cleanForkComps G N A U_rej) (hne : κ₁ ≠ κ₂) : Disjoint κ₁ κ₂ := by
  rcases Finset.mem_image.mp h1 with ⟨x₁, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨x₂, _, rfl⟩
  rcases cleanForkCompOf_disjoint_or_eq G N A U_rej x₁ x₂ with hEq | hDisj
  · exact absurd hEq hne
  · exact hDisj

/-- **Headline 3a (`projected_component_has_vertex_or_latent_anchor`)**: Every connected component
`κ` of the clean-fork graph on `U_rej = J \ C` has either a selected hidden vertex anchor
`a* ∈ A \ C` with a clean delivery path to `d ∈ κ`, or an actual bidirected latent anchor
`u : U` with one endpoint `a* ∈ A` and a clean delivery path from the other endpoint to `d ∈ κ`! -/
theorem projected_component_has_vertex_or_latent_anchor
    {G : SemiMarkovianGraph V U} {X_T Y_T : Finset V}
    {p : Finset V × Finset V} (hpDisj : Disjoint p.1 p.2)
    {A_E : Finset (DgE G X_T Y_T)} (hS : DgSurvives G X_T Y_T p A_E)
    (hRej : (stabilize G (A_E.biUnion dgF ∩ (p.1 ∩ dgW G X_T Y_T))
      (p.1 ∩ dgW G X_T Y_T) (G.ancIn (dgW G X_T Y_T \ p.2) (p.1 ∩ dgW G X_T Y_T))).2 ≠
      A_E.biUnion dgF)
    {κ : Finset V}
    (hκ : κ ∈ cleanForkComps G
      ((stabilize G (A_E.biUnion dgF ∩ (p.1 ∩ dgW G X_T Y_T))
        (p.1 ∩ dgW G X_T Y_T) (G.ancIn (dgW G X_T Y_T \ p.2) (p.1 ∩ dgW G X_T Y_T))).2 \
       (stabilize G (A_E.biUnion dgF ∩ (p.1 ∩ dgW G X_T Y_T))
        (p.1 ∩ dgW G X_T Y_T) (G.ancIn (dgW G X_T Y_T \ p.2) (p.1 ∩ dgW G X_T Y_T))).1)
      (A_E.biUnion dgF)
      ((stabilize G (A_E.biUnion dgF ∩ (p.1 ∩ dgW G X_T Y_T))
        (p.1 ∩ dgW G X_T Y_T) (G.ancIn (dgW G X_T Y_T \ p.2) (p.1 ∩ dgW G X_T Y_T))).1 \
       (A_E.biUnion dgF ∩ (p.1 ∩ dgW G X_T Y_T)))) :
    let W := dgW G X_T Y_T
    let J₀ := p.1 ∩ W
    let K₀ := G.ancIn (W \ p.2) J₀
    let A := A_E.biUnion dgF
    let C := A ∩ J₀
    let JK := stabilize G C J₀ K₀
    let N := JK.2 \ JK.1
    (∃ a ∈ A \ C, ∃ d ∈ κ, ∃ mids : List V, (∀ v ∈ mids, v ∈ N \ A) ∧ PathEdges G a mids d) ∨
    (∃ u : U, ∃ a ∈ A, ∃ d ∈ κ, ∃ mids : List V, (∀ v ∈ mids, v ∈ N \ A) ∧
      G.uHasChild u a ∧ LatPathEdges G u mids d) := by
  intro W J₀ K₀ A C JK N
  set J := JK.1
  set K := JK.2
  set U_rej := J \ C
  obtain ⟨hInv, _⟩ := stabilize_inv_and_fixpoint hpDisj hS
  have hJEq : J = J₀ ∩ K := hInv.J_eq_inter
  obtain ⟨_, _, hProjAll, _⟩ := stabilize_stationary hpDisj hS hRej
  rcases Finset.mem_image.mp hκ with ⟨d₀, hd₀U, rfl⟩
  set κ := cleanForkCompOf G N A U_rej d₀
  have hd₀κ : d₀ ∈ κ := mem_cleanForkCompOf_self hd₀U
  have hd₀J : d₀ ∈ J := (Finset.mem_sdiff.mp hd₀U).1
  have hd₀Proj : d₀ ∈ PGIDHorizon.latProjCCompOfSet G N J C := hProjAll.symm ▸ hd₀J
  rcases (PGIDHorizon.mem_latProjCCompOfSet_iff G).mp hd₀Proj with ⟨c₀, hc₀, hc₀d₀⟩
  have hc₀C : c₀ ∈ C := (Finset.mem_inter.mp hc₀).1
  have hc₀Notκ : c₀ ∉ κ := fun h => (Finset.mem_sdiff.mp (cleanForkCompOf_subset d₀ h)).2 hc₀C
  -- Walk from `d₀ ∈ κ` to `c₀ ∉ κ` along `latProjBiIn G N J` to find an exiting edge `(d, e)`!
  have hd₀c₀ : Relation.ReflTransGen (PGIDHorizon.latProjBiIn G N J) d₀ c₀ :=
    PGIDHorizon.latProjBiIn_reflTransGen_symm G hc₀d₀
  have hExit : ∃ d ∈ κ, ∃ e ∈ J \ κ, PGIDHorizon.latProjBiIn G N J d e := by
    have hWalk : ∀ z, Relation.ReflTransGen (PGIDHorizon.latProjBiIn G N J) d₀ z → z ∉ κ →
        ∃ d ∈ κ, ∃ e ∈ J \ κ, PGIDHorizon.latProjBiIn G N J d e := by
      intro z hp
      induction hp with
      | refl => intro hnot; exact absurd hd₀κ hnot
      | @tail x y _ hxy ih =>
        intro hyNot
        by_cases hxκ : x ∈ κ
        · exact ⟨x, hxκ, y, Finset.mem_sdiff.mpr ⟨hxy.2.1, hyNot⟩, hxy⟩
        · exact ih hxκ
    exact hWalk c₀ hd₀c₀ hc₀Notκ
  rcases hExit with ⟨d, hdκ, e, heJκ, _, _, hBi⟩
  have hdU : d ∈ U_rej := cleanForkCompOf_subset d₀ hdκ
  have hdNotA : d ∉ A := fun hdA =>
    (Finset.mem_sdiff.mp hdU).2 (Finset.mem_inter.mpr ⟨hdA, (Finset.mem_inter.mp (hJEq ▸ (Finset.mem_sdiff.mp hdU).1)).1⟩)
  have heJ : e ∈ J := (Finset.mem_sdiff.mp heJκ).1
  have heNotκ : e ∉ κ := (Finset.mem_sdiff.mp heJκ).2
  -- Key no-unselected-hidden-parent property on `N \ A`:
  have hNoPar : ∀ q ∈ N \ A, ∀ v ∈ A, ¬ G.dir q v := by
    intro q hq v hv hdir
    obtain ⟨hqN, hqNotA⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hqK, hqNotJ⟩ := Finset.mem_sdiff.mp hqN
    have hqNotJ' : q ∉ J := hqNotJ
    have hqNotJ₀ : q ∉ J₀ := fun h => hqNotJ' (hJEq.symm ▸ Finset.mem_inter.mpr ⟨h, hqK⟩)
    exact hqNotA (dgSurvives_no_hidden_parent hS (Finset.mem_sdiff.mpr ⟨hInv.K_sub_Q hqK, hqNotJ₀⟩) hv hdir)
  -- Helper turning a vertex anchor `a ∈ N ∩ A, G.dir a z, reachVia G (N \ A) z d` into Left!
  have hVertexCase : ∀ (a : V), a ∈ N ∩ A → ∀ z : V, G.dir a z → reachVia G (N \ A) z d →
      ∃ a' ∈ A \ C, ∃ d' ∈ κ, ∃ mids : List V, (∀ v ∈ mids, v ∈ N \ A) ∧ PathEdges G a' mids d' := by
    intro a ha z haz hzd
    obtain ⟨haN, haA⟩ := Finset.mem_inter.mp ha
    have haNotJ : a ∉ J := (Finset.mem_sdiff.mp haN).2
    have haNotC : a ∉ C := fun haC =>
      haNotJ (hJEq.symm ▸ Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp haC).2, (Finset.mem_sdiff.mp haN).1⟩)
    have haAC : a ∈ A \ C := Finset.mem_sdiff.mpr ⟨haA, haNotC⟩
    by_cases hzdEq : z = d
    · subst hzdEq
      exact ⟨a, haAC, z, hdκ, [], fun _ h => by simp at h, haz⟩
    · rcases reachVia_exists_pathEdges hzd hzdEq with ⟨rest, hrNA, hrP⟩
      have hzNA : z ∈ N \ A := by
        rcases Relation.ReflTransGen.cases_head hzd with rfl | ⟨_, ⟨h1, _⟩, _⟩
        · exact absurd rfl hzdEq
        · exact h1
      refine ⟨a, haAC, d, hdκ, z :: rest, fun v hv => ?_, haz, hrP⟩
      rcases List.mem_cons.mp hv with rfl | hvr
      · exact hzNA
      · exact hrNA v hvr
  -- Helper showing a clean-fork edge `(d, e)` contradicts `e ∉ κ`:
  have hContraClean : cleanForkAdj G N A U_rej d e → False := by
    intro hadj
    obtain ⟨_, hd₀U', hd₀d⟩ := Finset.mem_filter.mp hdκ
    exact heNotκ (Finset.mem_filter.mpr ⟨hadj.2.1, hd₀U', Relation.ReflTransGen.tail hd₀d hadj⟩)
  -- Unpack `hBi : latProjBi G N d e`:
  rcases hBi with ⟨hde, ⟨w, hwN, hwd, hwe⟩ | ⟨u, hlat⟩⟩
  · -- Case A: Hidden fork witness `w ∈ N`
    rcases reachVia_split_last_in hwd hdNotA with hCleanD | ⟨a, ha, z, haz, hzd⟩
    · -- `reachVia G (N \ A) w d`: note `w ∉ A` (since `w ≠ d` as `w ∈ N`, `d ∈ J`)
      have hwNotA : w ∉ A := by
        have hwd_ne : w ≠ d := fun h => (Finset.mem_sdiff.mp hwN).2 (h ▸ (Finset.mem_sdiff.mp hdU).1)
        rcases Relation.ReflTransGen.cases_head hCleanD with rfl | ⟨_, ⟨h1, _⟩, _⟩
        · exact absurd rfl hwd_ne
        · exact (Finset.mem_sdiff.mp h1).2
      rcases reachVia_no_entry_into_A hwe hwNotA hNoPar with ⟨heNotA, hCleanE⟩
      have heU : e ∈ U_rej := Finset.mem_sdiff.mpr ⟨heJ, fun heC => heNotA (Finset.mem_inter.mp heC).1⟩
      exact False.elim (hContraClean ⟨hdU, heU, hde,
        Or.inl ⟨w, Finset.mem_sdiff.mpr ⟨hwN, hwNotA⟩, hCleanD, hCleanE⟩⟩)
    · exact Or.inl (hVertexCase a ha z haz hzd)
  · -- Case B: Bidirected latent witness `u : U`
    have hLatArm : ∀ (x₁ x₂ : V), G.uHasChild u x₁ → G.uHasChild u x₂ →
        ((G.uChild₁ u = x₁ ∧ G.uChild₂ u = x₂) ∨ (G.uChild₂ u = x₁ ∧ G.uChild₁ u = x₂)) →
        reachVia G N x₁ d → reachVia G N x₂ e →
        (∃ a ∈ A \ C, ∃ d' ∈ κ, ∃ mids : List V, (∀ v ∈ mids, v ∈ N \ A) ∧ PathEdges G a mids d') ∨
        (∃ u' : U, ∃ a ∈ A, ∃ d' ∈ κ, ∃ mids : List V, (∀ v ∈ mids, v ∈ N \ A) ∧
          G.uHasChild u' a ∧ LatPathEdges G u' mids d') := by
      intro x₁ x₂ hux₁ hux₂ hpair hx₁d hx₂e
      rcases reachVia_split_last_in hx₁d hdNotA with hClean1 | ⟨a, ha, z, haz, hzd⟩
      · by_cases hx₂A : x₂ ∈ A
        · rcases reachVia_exists_latPathEdges hux₁ hClean1 with ⟨mids, hmNA, hmL⟩
          exact Or.inr ⟨u, x₂, hx₂A, d, hdκ, mids, hmNA, hux₂, hmL⟩
        · rcases reachVia_no_entry_into_A hx₂e hx₂A hNoPar with ⟨heNotA, hClean2⟩
          have heU : e ∈ U_rej := Finset.mem_sdiff.mpr ⟨heJ, fun heC => heNotA (Finset.mem_inter.mp heC).1⟩
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact False.elim (hContraClean ⟨hdU, heU, hde, Or.inr ⟨u, Or.inl ⟨h1.symm ▸ hClean1, h2.symm ▸ hClean2⟩⟩⟩)
          · exact False.elim (hContraClean ⟨hdU, heU, hde, Or.inr ⟨u, Or.inr ⟨h1.symm ▸ hClean1, h2.symm ▸ hClean2⟩⟩⟩)
      · exact Or.inl (hVertexCase a ha z haz hzd)
    rcases hlat with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hLatArm (G.uChild₁ u) (G.uChild₂ u) (Or.inl rfl) (Or.inr rfl) (Or.inl ⟨rfl, rfl⟩) h1 h2
    · exact hLatArm (G.uChild₂ u) (G.uChild₁ u) (Or.inr rfl) (Or.inl rfl) (Or.inr ⟨rfl, rfl⟩) h1 h2

/-- Forward routing from any unselected report `d ∈ U_rej = J \ C`: either a clean hidden-tail
directed path to another unselected report `t ∈ U_rej`, or a direct arrow `G.dir d t` to a
selected child `t ∈ A`! -/
lemma forwardRoute_from_U
    {G : SemiMarkovianGraph V U} {X_T Y_T : Finset V}
    {p : Finset V × Finset V} (hpDisj : Disjoint p.1 p.2)
    {A_E : Finset (DgE G X_T Y_T)} (hS : DgSurvives G X_T Y_T p A_E)
    (hRej : (stabilize G (A_E.biUnion dgF ∩ (p.1 ∩ dgW G X_T Y_T))
      (p.1 ∩ dgW G X_T Y_T) (G.ancIn (dgW G X_T Y_T \ p.2) (p.1 ∩ dgW G X_T Y_T))).2 ≠
      A_E.biUnion dgF)
    {d : V}
    (hd : d ∈ (stabilize G (A_E.biUnion dgF ∩ (p.1 ∩ dgW G X_T Y_T))
        (p.1 ∩ dgW G X_T Y_T) (G.ancIn (dgW G X_T Y_T \ p.2) (p.1 ∩ dgW G X_T Y_T))).1 \
       (A_E.biUnion dgF ∩ (p.1 ∩ dgW G X_T Y_T))) :
    let W := dgW G X_T Y_T
    let J₀ := p.1 ∩ W
    let K₀ := G.ancIn (W \ p.2) J₀
    let A := A_E.biUnion dgF
    let C := A ∩ J₀
    let JK := stabilize G C J₀ K₀
    let N := JK.2 \ JK.1
    let U_rej := JK.1 \ C
    (∃ t ∈ U_rej, ∃ mids : List V, (∀ v ∈ mids, v ∈ N \ A) ∧ PathEdges G d mids t) ∨
    (∃ t ∈ A, G.dir d t) := by
  intro W J₀ K₀ A C JK N U_rej
  set J := JK.1
  set K := JK.2
  obtain ⟨hInv, _⟩ := stabilize_inv_and_fixpoint hpDisj hS
  have hJEq : J = J₀ ∩ K := hInv.J_eq_inter
  obtain ⟨_, hAncK, _, _⟩ := stabilize_stationary hpDisj hS hRej
  have hJK : J ⊆ K := hJEq ▸ Finset.inter_subset_right
  have hdJ : d ∈ J := (Finset.mem_sdiff.mp hd).1
  have hdNotA : d ∉ A := fun hdA =>
    (Finset.mem_sdiff.mp hd).2 (Finset.mem_inter.mpr ⟨hdA, (Finset.mem_inter.mp (hJEq ▸ hdJ)).1⟩)
  have hdAnc : d ∈ G.ancIn K C := hAncK.symm ▸ hJK hdJ
  rcases G.mem_ancIn_iff.mp hdAnc with ⟨c, hc, _, hpath⟩
  have hcA : c ∈ A := (Finset.mem_inter.mp (Finset.mem_inter.mp hc).1).1
  rcases Relation.ReflTransGen.cases_head hpath with rfl | ⟨z, hdz, hzc⟩
  · exact absurd hcA hdNotA
  · by_cases hzA : z ∈ A
    · exact Or.inr ⟨z, hzA, hdz.2.2⟩
    · by_cases hzU : z ∈ U_rej
      · exact Or.inl ⟨z, hzU, [], fun _ h => by simp at h, hdz.2.2⟩
      · -- `z ∈ K`, `z ∉ A`, `z ∉ U_rej`, hence `z ∈ N \ A`! Walk to the FIRST hit in `U_rej ∪ A`!
        have hzNA : z ∈ N \ A := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hdz.2.1, fun hzJ => hzU ?_⟩, hzA⟩
          exact Finset.mem_sdiff.mpr ⟨hzJ, fun hzC => hzA (Finset.mem_inter.mp hzC).1⟩
        have hFirst : ∀ x, Relation.ReflTransGen (G.dirIn K) x c → x ∈ N \ A →
            ∃ t ∈ U_rej ∪ A, ∃ mids : List V, (∀ v ∈ mids, v ∈ N \ A) ∧ PathEdges G x mids t := by
          intro x hp
          refine Relation.ReflTransGen.head_induction_on hp
            (fun hxNA => absurd hcA (Finset.mem_sdiff.mp hxNA).2) ?_
          intro a b hab _ ih haNA
          by_cases hbUA : b ∈ U_rej ∪ A
          · exact ⟨b, hbUA, [], fun _ h => by simp at h, hab.2.2⟩
          · have hbNA : b ∈ N \ A := by
              have hbNotU : b ∉ U_rej := fun h => hbUA (Finset.mem_union_left _ h)
              have hbNotA : b ∉ A := fun h => hbUA (Finset.mem_union_right _ h)
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hab.2.1, fun hbJ => hbNotU ?_⟩, hbNotA⟩
              exact Finset.mem_sdiff.mpr ⟨hbJ, fun hbC => hbNotA (Finset.mem_inter.mp hbC).1⟩
            rcases ih hbNA with ⟨t, htUA, rest, hrNA, hrP⟩
            refine ⟨t, htUA, b :: rest, fun v hv => ?_, hab.2.2, hrP⟩
            rcases List.mem_cons.mp hv with rfl | hvr
            · exact hbNA
            · exact hrNA v hvr
        rcases hFirst z hzc hzNA with ⟨t, htUA, rest, hrNA, hrP⟩
        -- Show `t ∉ A` (last vertex before `t` lies in `N \ A` and cannot enter `A`!):
        have hNoPar : ∀ q ∈ N \ A, ∀ v ∈ A, ¬ G.dir q v := by
          intro q hq v hv hdir
          obtain ⟨hqN, hqNotA⟩ := Finset.mem_sdiff.mp hq
          obtain ⟨hqK, hqNotJ⟩ := Finset.mem_sdiff.mp hqN
          have hqNotJ₀ : q ∉ J₀ := fun h => hqNotJ (hInv.J_eq_inter.symm ▸ Finset.mem_inter.mpr ⟨h, hqK⟩)
          exact hqNotA (dgSurvives_no_hidden_parent hS (Finset.mem_sdiff.mpr ⟨hInv.K_sub_Q hqK, hqNotJ₀⟩) hv hdir)
        have htNotA : t ∉ A := by
          have hStep : ∀ (a : V) (l : List V), a ∈ N \ A → (∀ v ∈ l, v ∈ N \ A) → PathEdges G a l t → t ∉ A := by
            intro a l
            induction l generalizing a with
            | nil => intro haNA _ hat htA; exact hNoPar a haNA t htA hat
            | cons v vs ih =>
              intro _ hlNA hlP
              exact ih v (hlNA v List.mem_cons_self) (fun w hw => hlNA w (List.mem_cons_of_mem v hw)) hlP.2
          exact hStep z rest hzNA hrNA hrP
        have htU : t ∈ U_rej := (Finset.mem_union.mp htUA).resolve_right htNotA
        refine Or.inl ⟨t, htU, z :: rest, fun v hv => ?_, hdz.2.2, hrP⟩
        rcases List.mem_cons.mp hv with rfl | hvr
        · exact hzNA
        · exact hrNA v hvr

/-! #### Abstract Algebraic Cancellation Theorems (Section 3) -/

/-- Averaging independent fair signs `y_e` on a connected graph `(κ, edges)` kills every strict
nonempty subset `∅ ≠ S ⊊ κ` and leaves `1 + ∏ d ∈ κ, α d`! -/
lemma connected_sign_avg {ι E : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]
    (κ : Finset ι) (hκ : κ.Nonempty) (edges : Finset E) (ep₁ ep₂ : E → ι)
    (hmem : ∀ e ∈ edges, ep₁ e ∈ κ ∧ ep₂ e ∈ κ ∧ ep₁ e ≠ ep₂ e)
    (hconn : ∀ a ∈ κ, ∀ b ∈ κ, Relation.ReflTransGen
      (fun x y => x ∈ κ ∧ y ∈ κ ∧ ∃ e ∈ edges, (ep₁ e = x ∧ ep₂ e = y) ∨ (ep₁ e = y ∧ ep₂ e = x)) a b)
    (α : ι → ℝ) :
    (∑ y : ↥edges → Bool, (∏ _e : ↥edges, ((1 : ℝ) / 2)) *
      ∏ d ∈ κ, (1 + α d * ∏ e : ↥edges, if ep₁ e.1 = d ∨ ep₂ e.1 = d then sgn (y e) else 1)) =
    1 + ∏ d ∈ κ, α d := by
  -- Expand `∏ d ∈ κ, (1 + ...)` via `Finset.prod_add`!
  have hExp : ∀ y : ↥edges → Bool,
      (∏ d ∈ κ, (1 + α d * ∏ e : ↥edges, if ep₁ e.1 = d ∨ ep₂ e.1 = d then sgn (y e) else 1)) =
      ∑ S ∈ κ.powerset, (∏ d ∈ S, α d) *
        ∏ e : ↥edges, sgn (y e) ^ ((if ep₁ e.1 ∈ S then 1 else 0) + (if ep₂ e.1 ∈ S then 1 else 0)) := by
    intro y
    have hSwapAdd : ∀ d ∈ κ,
        (1 + α d * ∏ e : ↥edges, if ep₁ e.1 = d ∨ ep₂ e.1 = d then sgn (y e) else 1) =
        (α d * ∏ e : ↥edges, if ep₁ e.1 = d ∨ ep₂ e.1 = d then sgn (y e) else 1) + 1 :=
      fun _ _ => add_comm _ _
    rw [Finset.prod_congr rfl hSwapAdd, Finset.prod_add]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    have h1 : (∏ _d ∈ κ \ S, (1 : ℝ)) = 1 := Finset.prod_const_one
    rw [h1, mul_one, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl (fun e _ => ?_)
    have hne : ep₁ e.1 ≠ ep₂ e.1 := (hmem e.1 e.2).2.2
    have hTwo : ∀ d ∈ S,
        (if ep₁ e.1 = d ∨ ep₂ e.1 = d then sgn (y e) else 1) =
        (if d = ep₁ e.1 then sgn (y e) else 1) * (if d = ep₂ e.1 then sgn (y e) else 1) := by
      intro d _
      by_cases h1 : d = ep₁ e.1
      · subst h1
        rw [ite_eq_left (Or.inl rfl), ite_eq_left rfl, ite_eq_right hne, mul_one]
      · by_cases h2 : d = ep₂ e.1
        · subst h2
          rw [ite_eq_left (Or.inr rfl), ite_eq_right h1, ite_eq_left rfl, one_mul]
        · have hno : ¬ (ep₁ e.1 = d ∨ ep₂ e.1 = d) := by
            rintro (h | h)
            · exact h1 h.symm
            · exact h2 h.symm
          rw [ite_eq_right hno, ite_eq_right h1, ite_eq_right h2, mul_one]
    rw [Finset.prod_congr rfl hTwo, Finset.prod_mul_distrib, pow_add]
    congr 1
    · by_cases h1 : ep₁ e.1 ∈ S
      · rw [ite_eq_left h1, pow_one, Finset.prod_eq_single (ep₁ e.1)]
        · exact ite_eq_left rfl
        · intro d _ hdne; exact ite_eq_right hdne
        · intro h; exact absurd h1 h
      · rw [ite_eq_right h1, pow_zero]
        exact Finset.prod_eq_one (fun d hd => ite_eq_right (fun (h : d = ep₁ e.1) => h1 (h ▸ hd)))
    · by_cases h2 : ep₂ e.1 ∈ S
      · rw [ite_eq_left h2, pow_one, Finset.prod_eq_single (ep₂ e.1)]
        · exact ite_eq_left rfl
        · intro d _ hdne; exact ite_eq_right hdne
        · intro h; exact absurd h2 h
      · rw [ite_eq_right h2, pow_zero]
        exact Finset.prod_eq_one (fun d hd => ite_eq_right (fun (h : d = ep₂ e.1) => h2 (h ▸ hd)))
  simp_rw [hExp, Finset.mul_sum]
  rw [Finset.sum_comm]
  -- Evaluate each subset `S ∈ κ.powerset`:
  have hTerm : ∀ S ∈ κ.powerset,
      (∑ y : ↥edges → Bool, (∏ _e : ↥edges, ((1 : ℝ) / 2)) *
        ((∏ d ∈ S, α d) * ∏ e : ↥edges,
          sgn (y e) ^ ((if ep₁ e.1 ∈ S then 1 else 0) + (if ep₂ e.1 ∈ S then 1 else 0)))) =
      if S = ∅ ∨ S = κ then ∏ d ∈ S, α d else 0 := by
    intro S hS
    have hSκ : S ⊆ κ := Finset.mem_powerset.mp hS
    have hPull : ∀ y : ↥edges → Bool,
        (∏ _e : ↥edges, ((1 : ℝ) / 2)) *
          ((∏ d ∈ S, α d) * ∏ e : ↥edges,
            sgn (y e) ^ ((if ep₁ e.1 ∈ S then 1 else 0) + (if ep₂ e.1 ∈ S then 1 else 0))) =
        (∏ d ∈ S, α d) * ∏ e : ↥edges,
          (((1 : ℝ) / 2) * sgn (y e) ^ ((if ep₁ e.1 ∈ S then 1 else 0) + (if ep₂ e.1 ∈ S then 1 else 0))) := by
      intro y; rw [Finset.prod_mul_distrib]; ring
    simp_rw [hPull, ← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun (e : ↥edges) (b : Bool) =>
      ((1 : ℝ) / 2) * sgn b ^ ((if ep₁ e.1 ∈ S then 1 else 0) + (if ep₂ e.1 ∈ S then 1 else 0)))]
    have hIn : ∀ e : ↥edges,
        (∑ b : Bool, ((1 : ℝ) / 2) *
          sgn b ^ ((if ep₁ e.1 ∈ S then 1 else 0) + (if ep₂ e.1 ∈ S then 1 else 0))) =
        if (ep₁ e.1 ∈ S) ↔ (ep₂ e.1 ∈ S) then 1 else 0 := by
      intro e
      by_cases h1 : ep₁ e.1 ∈ S <;> by_cases h2 : ep₂ e.1 ∈ S
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨fun _ => h2, fun _ => h1⟩,
            avg_sgn_pow 2 (Or.inr (Or.inr rfl))]; norm_num
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 (h.mp h1)),
            avg_sgn_pow 1 (Or.inr (Or.inl rfl))]; norm_num
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (fun h => h1 (h.mpr h2)),
            avg_sgn_pow 1 (Or.inr (Or.inl rfl))]; norm_num
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left ⟨fun h => absurd h h1, fun h => absurd h h2⟩,
            avg_sgn_pow 0 (Or.inl rfl)]; norm_num
    simp_rw [hIn]
    by_cases hEnd : S = ∅ ∨ S = κ
    · rw [ite_eq_left hEnd]
      have hOne : (∏ e : ↥edges, if (ep₁ e.1 ∈ S) ↔ (ep₂ e.1 ∈ S) then (1 : ℝ) else 0) = 1 := by
        refine Finset.prod_eq_one (fun e _ => ite_eq_left ?_)
        rcases hEnd with rfl | rfl
        · simp
        · exact ⟨fun _ => (hmem e.1 e.2).2.1, fun _ => (hmem e.1 e.2).1⟩
      rw [hOne, mul_one]
    · rw [ite_eq_right hEnd]
      push Not at hEnd
      rcases hEnd.1 with ⟨x₀, hx₀S⟩
      have hExOut : ∃ y₀ ∈ κ, y₀ ∉ S := by
        by_contra hall; push Not at hall
        exact hEnd.2 (Finset.Subset.antisymm hSκ hall)
      rcases hExOut with ⟨y₀, hy₀κ, hy₀NotS⟩
      have hCut : ∃ e : ↥edges, ¬ ((ep₁ e.1 ∈ S) ↔ (ep₂ e.1 ∈ S)) := by
        have hWalk : ∀ z, Relation.ReflTransGen
            (fun x y => x ∈ κ ∧ y ∈ κ ∧ ∃ e ∈ edges, (ep₁ e = x ∧ ep₂ e = y) ∨ (ep₁ e = y ∧ ep₂ e = x))
            x₀ z → z ∉ S → ∃ e : ↥edges, ¬ ((ep₁ e.1 ∈ S) ↔ (ep₂ e.1 ∈ S)) := by
          intro z hp
          induction hp with
          | refl => intro hnot; exact absurd hx₀S hnot
          | @tail a b _ hab ih =>
            intro hbNot
            by_cases haS : a ∈ S
            · rcases hab with ⟨_, _, e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · exact ⟨⟨e, he⟩, fun h => hbNot (h.mp haS)⟩
              · exact ⟨⟨e, he⟩, fun h => hbNot (h.mpr haS)⟩
            · exact ih haS
        exact hWalk y₀ (hconn x₀ (hSκ hx₀S) y₀ hy₀κ) hy₀NotS
      rcases hCut with ⟨e₀, he₀⟩
      have hZero : (∏ e : ↥edges, if (ep₁ e.1 ∈ S) ↔ (ep₂ e.1 ∈ S) then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ e₀) (ite_eq_right he₀)
      rw [hZero, mul_zero]
  rw [Finset.sum_congr rfl hTerm]
  have hκNe : (∅ : Finset ι) ≠ κ := (Finset.nonempty_iff_ne_empty.mp hκ).symm
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hFilt : κ.powerset.filter (fun S => S = ∅ ∨ S = κ) = {∅, κ} := by
    ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro (rfl | rfl)
      · exact ⟨Finset.empty_subset κ, Or.inl rfl⟩
      · exact ⟨Finset.Subset.rfl, Or.inr rfl⟩
  rw [hFilt, Finset.sum_pair hκNe, Finset.prod_empty]

/-- **Headline 3b (`xorRoute_zero_at_each_report`)**: With terminal selected-child gates
`∏ d ∈ U_term, 1_{m_d = true}` and component signs `∏ κ, σ κ = -1`, the XOR-routed component
product vanishes **identically at every reported assignment `m : V → Bool`**! -/
theorem xorRoute_zero_at_each_report
    {U_rej : Finset V} {Comps : Finset (Finset V)}
    (hPart : Comps.biUnion id = U_rej)
    (hDisj : ∀ κ₁ ∈ Comps, ∀ κ₂ ∈ Comps, κ₁ ≠ κ₂ → Disjoint κ₁ κ₂)
    (σ : Finset V → ℝ)
    (hσSign : ∀ κ ∈ Comps, σ κ = 1 ∨ σ κ = -1)
    (hσProd : ∏ κ ∈ Comps, σ κ = -1)
    (isTerm : V → Prop) (routeTo : V → V)
    (hRouteMem : ∀ d ∈ U_rej, ¬ isTerm d → routeTo d ∈ U_rej)
    (m : V → Bool) :
    (∏ d ∈ U_rej.filter isTerm, if m d = true then (1 : ℝ) else 0) *
    (∏ κ ∈ Comps, (1 + σ κ * ∏ d ∈ κ,
      (sgn (m d) * ∏ p ∈ U_rej.filter (fun p => ¬ isTerm p ∧ routeTo p = d), sgn (m p)))) = 0 := by
  by_cases hAllPos : ∀ d ∈ U_rej.filter isTerm, m d = true
  · -- All terminal gates are `true`: show the second product vanishes!
    suffices hZero : (∏ κ ∈ Comps, (1 + σ κ * ∏ d ∈ κ,
        (sgn (m d) * ∏ p ∈ U_rej.filter (fun p => ¬ isTerm p ∧ routeTo p = d), sgn (m p)))) = 0 by
      rw [hZero, mul_zero]
    set Pval : Finset V → ℝ := fun κ =>
      ∏ d ∈ κ, (sgn (m d) * ∏ p ∈ U_rej.filter (fun p => ¬ isTerm p ∧ routeTo p = d), sgn (m p))
    have hPvalSign : ∀ κ ∈ Comps, Pval κ = 1 ∨ Pval κ = -1 := by
      have hProdSign : ∀ (s : Finset V) (f : V → ℝ), (∀ x ∈ s, f x = 1 ∨ f x = -1) →
          (∏ x ∈ s, f x) = 1 ∨ (∏ x ∈ s, f x) = -1 := by
        intro s f hf
        induction s using Finset.induction_on with
        | empty => exact Or.inl rfl
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          rcases hf a (Finset.mem_insert_self a s) with h1 | h1 <;>
          rcases ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)) with h2 | h2 <;>
          rw [h1, h2] <;> norm_num
      intro κ _
      refine hProdSign κ _ (fun d _ => ?_)
      have h1 : sgn (m d) = 1 ∨ sgn (m d) = -1 := by cases m d <;> simp [sgn]
      have h2 : (∏ p ∈ U_rej.filter (fun p => ¬ isTerm p ∧ routeTo p = d), sgn (m p)) = 1 ∨
          (∏ p ∈ U_rej.filter (fun p => ¬ isTerm p ∧ routeTo p = d), sgn (m p)) = -1 :=
        hProdSign _ _ (fun p _ => by cases m p <;> simp [sgn])
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> norm_num
    have hPvalProd : ∏ κ ∈ Comps, Pval κ = 1 := by
      have hPW : (Comps : Set (Finset V)).PairwiseDisjoint id := fun κ₁ h1 κ₂ h2 hne =>
        hDisj κ₁ h1 κ₂ h2 hne
      have hU : (∏ κ ∈ Comps, Pval κ) =
          ∏ d ∈ U_rej, (sgn (m d) * ∏ p ∈ U_rej.filter (fun p => ¬ isTerm p ∧ routeTo p = d), sgn (m p)) := by
        dsimp only [Pval]
        have hBi := Finset.prod_biUnion (s := Comps) (t := id)
          (f := fun d => sgn (m d) * ∏ p ∈ U_rej.filter (fun p => ¬ isTerm p ∧ routeTo p = d), sgn (m p)) hPW
        rw [hPart] at hBi
        exact hBi.symm
      rw [hU, Finset.prod_mul_distrib]
      -- Collapse the double product over `d ∈ U_rej` and routed `p` into `∏ p ∈ U_rej.filter (¬ isTerm ·), sgn (m p)`!
      have hFiber : (∏ d ∈ U_rej, ∏ p ∈ U_rej.filter (fun p => ¬ isTerm p ∧ routeTo p = d), sgn (m p)) =
          ∏ p ∈ U_rej.filter (fun p => ¬ isTerm p), sgn (m p) := by
        rw [← Finset.prod_fiberwise_of_maps_to (s := U_rej.filter (fun p => ¬ isTerm p))
          (t := U_rej) (g := routeTo)
          (fun p hp => hRouteMem p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2)]
        refine Finset.prod_congr rfl (fun d _ => Finset.prod_congr ?_ (fun _ _ => rfl))
        ext p; simp [Finset.mem_filter, and_assoc]
      rw [hFiber]
      rw [← Finset.prod_filter_mul_prod_filter_not U_rej isTerm (fun d => sgn (m d))]
      have hTermOne : (∏ d ∈ U_rej.filter isTerm, sgn (m d)) = 1 :=
        Finset.prod_eq_one (fun d hd => by rw [hAllPos d hd, sgn_true])
      rw [hTermOne, one_mul, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one (fun p _ => sgn_mul_self (m p))
    by_contra hNe
    have hEqAll : ∀ κ ∈ Comps, Pval κ = σ κ := by
      intro κ hκ
      have hFacNe : 1 + σ κ * Pval κ ≠ 0 := fun h0 => hNe (Finset.prod_eq_zero hκ h0)
      rcases hσSign κ hκ with h1 | h1 <;> rcases hPvalSign κ hκ with h2 | h2
      · rw [h1, h2]
      · exfalso; apply hFacNe; rw [h1, h2]; norm_num
      · exfalso; apply hFacNe; rw [h1, h2]; norm_num
      · rw [h1, h2]
    have hProdEq : ∏ κ ∈ Comps, Pval κ = ∏ κ ∈ Comps, σ κ := Finset.prod_congr rfl hEqAll
    rw [hPvalProd, hσProd] at hProdEq
    norm_num at hProdEq
  · push Not at hAllPos
    rcases hAllPos with ⟨d₀, hd₀, hm₀⟩
    have hF0 : (∏ d ∈ U_rej.filter isTerm, if m d = true then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero hd₀ (ite_eq_right hm₀)
    rw [hF0, zero_mul]

end CleanForkAndRouting

/-! ### Section 3B: Rejection Gadget Construction, Pointwise Cancellation & Target Positivity -/

section RejectionGadget

open scoped BigOperators Classical

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- Finite type of surviving but rejected `(premise, site-subset)` pairs. -/
abbrev RejPair (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V))
    (X_T Y_T : Finset V) : Type :=
  { pa : (Finset V × Finset V) × Finset (DgE G X_T Y_T) //
    pa.1 ∈ 𝒟 ∧ Disjoint pa.1.1 pa.1.2 ∧ DgSurvives G X_T Y_T pa.1 pa.2 ∧
    (stabilize G (pa.2.biUnion dgF ∩ (pa.1.1 ∩ dgW G X_T Y_T))
      (pa.1.1 ∩ dgW G X_T Y_T) (G.ancIn (dgW G X_T Y_T \ pa.1.2) (pa.1.1 ∩ dgW G X_T Y_T))).2 ≠
      pa.2.biUnion dgF }

noncomputable instance instFintypeRejPair {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V} :
    Fintype (RejPair G 𝒟 X_T Y_T) :=
  Fintype.ofEquiv
    ↥((𝒟.product (Finset.univ : Finset (Finset (DgE G X_T Y_T)))).filter (fun pa =>
      Disjoint pa.1.1 pa.1.2 ∧ DgSurvives G X_T Y_T pa.1 pa.2 ∧
      (stabilize G (pa.2.biUnion dgF ∩ (pa.1.1 ∩ dgW G X_T Y_T))
        (pa.1.1 ∩ dgW G X_T Y_T) (G.ancIn (dgW G X_T Y_T \ pa.1.2) (pa.1.1 ∩ dgW G X_T Y_T))).2 ≠
        pa.2.biUnion dgF))
    { toFun := fun x =>
        ⟨x.1, (Finset.mem_product.mp (Finset.mem_filter.mp x.2).1).1,
          (Finset.mem_filter.mp x.2).2⟩
      invFun := fun x =>
        ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨x.2.1, Finset.mem_univ _⟩, x.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Witness for a clean-fork edge connecting `a` and `b` via unselected hidden paths in `N \ A`. -/
inductive ForkWitness (G : SemiMarkovianGraph V U) (N A : Finset V) (a b : V) : Type where
  | vertex (w : V) (hw : w ∈ N \ A) (mids₁ mids₂ : List V)
      (h1 : ∀ v ∈ mids₁, v ∈ N \ A) (h2 : ∀ v ∈ mids₂, v ∈ N \ A)
      (hp1 : PathEdges G w mids₁ a) (hp2 : PathEdges G w mids₂ b)
  | latent (u : U) (mids₁ mids₂ : List V)
      (h1 : ∀ v ∈ mids₁, v ∈ N \ A) (h2 : ∀ v ∈ mids₂, v ∈ N \ A)
      (hp1 : LatPathEdges G u mids₁ a) (hp2 : LatPathEdges G u mids₂ b)

/-- Anchor witness for a clean-fork connected component `κ`. -/
inductive AnchorWitness (G : SemiMarkovianGraph V U) (N A C κ : Finset V) : Type where
  | vertex (a : V) (ha : a ∈ A \ C) (d : V) (hd : d ∈ κ) (mids : List V)
      (hm : ∀ v ∈ mids, v ∈ N \ A) (hp : PathEdges G a mids d)
  | latent (u : U) (a : V) (ha : a ∈ A) (d : V) (hd : d ∈ κ) (mids : List V)
      (hm : ∀ v ∈ mids, v ∈ N \ A) (hua : G.uHasChild u a) (hp : LatPathEdges G u mids d)

/-- Forward routing witness from an unselected report `d ∈ U_rej`. -/
inductive RouteWitness (G : SemiMarkovianGraph V U) (N A U_rej : Finset V) (d : V) : Type where
  | routed (t : V) (ht : t ∈ U_rej) (mids : List V)
      (hm : ∀ v ∈ mids, v ∈ N \ A) (hp : PathEdges G d mids t)
  | gate (t : V) (ht : t ∈ A) (hdir : G.dir d t)

section FixedRej

variable {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}

def gQ (g : RejPair G 𝒟 X_T Y_T) : Finset V := dgW G X_T Y_T \ g.1.1.2
def gJ0 (g : RejPair G 𝒟 X_T Y_T) : Finset V := g.1.1.1 ∩ dgW G X_T Y_T
def gK0 (g : RejPair G 𝒟 X_T Y_T) : Finset V := G.ancIn (gQ g) (gJ0 g)
def gA (g : RejPair G 𝒟 X_T Y_T) : Finset V := g.1.2.biUnion dgF
def gC (g : RejPair G 𝒟 X_T Y_T) : Finset V := gA g ∩ gJ0 g
noncomputable def gJ (g : RejPair G 𝒟 X_T Y_T) : Finset V := (stabilize G (gC g) (gJ0 g) (gK0 g)).1
noncomputable def gK (g : RejPair G 𝒟 X_T Y_T) : Finset V := (stabilize G (gC g) (gJ0 g) (gK0 g)).2
noncomputable def gN (g : RejPair G 𝒟 X_T Y_T) : Finset V := gK g \ gJ g
noncomputable def gU (g : RejPair G 𝒟 X_T Y_T) : Finset V := gJ g \ gC g
noncomputable def gComps (g : RejPair G 𝒟 X_T Y_T) : Finset (Finset V) :=
  cleanForkComps G (gN g) (gA g) (gU g)

abbrev GComp (g : RejPair G 𝒟 X_T Y_T) : Type := ↥(gComps g)

private noncomputable def ordV (V : Type) [Fintype V] : V ≃ Fin (Fintype.card V) :=
  Fintype.equivFin V

noncomputable def gEdges (g : RejPair G 𝒟 X_T Y_T) : Finset (V × V) :=
  Finset.univ.filter (fun ab : V × V =>
    (ordV V ab.1).1 < (ordV V ab.2).1 ∧ cleanForkAdj G (gN g) (gA g) (gU g) ab.1 ab.2)

abbrev GEdge (g : RejPair G 𝒟 X_T Y_T) : Type := ↥(gEdges g)

private lemma gInv (g : RejPair G 𝒟 X_T Y_T) :
    ShrinkInv G (gQ g) (gJ0 g) (gA g) (gC g) (gJ g) (gK g) :=
  (stabilize_inv_and_fixpoint g.2.2.1 g.2.2.2.1).1

private lemma gU_nonempty (g : RejPair G 𝒟 X_T Y_T) : (gU g).Nonempty :=
  (stabilize_stationary g.2.2.1 g.2.2.2.1 g.2.2.2.2).2.2.2

private lemma gNA_sub_QJ (g : RejPair G 𝒟 X_T Y_T) : gN g \ gA g ⊆ gQ g \ gJ0 g := by
  intro v hv
  obtain ⟨hvN, _⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨hvK, hvNotJ⟩ := Finset.mem_sdiff.mp hvN
  have hInv := gInv g
  exact Finset.mem_sdiff.mpr ⟨hInv.K_sub_Q hvK,
    fun hvJ0 => hvNotJ (hInv.J_eq_inter.symm ▸ Finset.mem_inter.mpr ⟨hvJ0, hvK⟩)⟩

private lemma gAC_sub_QJ (g : RejPair G 𝒟 X_T Y_T) : gA g \ gC g ⊆ gQ g \ gJ0 g := by
  intro v hv
  obtain ⟨hvA, hvNotC⟩ := Finset.mem_sdiff.mp hv
  exact Finset.mem_sdiff.mpr ⟨g.2.2.2.1.2.1 hvA, fun hvJ0 => hvNotC (Finset.mem_inter.mpr ⟨hvA, hvJ0⟩)⟩

private lemma gU_sub_J0 (g : RejPair G 𝒟 X_T Y_T) : gU g ⊆ gJ0 g := by
  intro v hv
  exact (Finset.mem_inter.mp ((gInv g).J_eq_inter ▸ (Finset.mem_sdiff.mp hv).1)).1

private lemma gU_sub_Q_sdiff_A (g : RejPair G 𝒟 X_T Y_T) : gU g ⊆ gQ g \ gA g := by
  intro v hv
  obtain ⟨hvJ, hvNotC⟩ := Finset.mem_sdiff.mp hv
  have hInv := gInv g
  have hvJ0 : v ∈ gJ0 g := (Finset.mem_inter.mp (hInv.J_eq_inter ▸ hvJ)).1
  have hvK : v ∈ gK g := (Finset.mem_inter.mp (hInv.J_eq_inter ▸ hvJ)).2
  exact Finset.mem_sdiff.mpr ⟨hInv.K_sub_Q hvK, fun hvA => hvNotC (Finset.mem_inter.mpr ⟨hvA, hvJ0⟩)⟩

private lemma gJ0_sub_Q (g : RejPair G 𝒟 X_T Y_T) : gJ0 g ⊆ gQ g := fun _v hv =>
  Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hv).2,
    Finset.disjoint_left.mp g.2.2.1 (Finset.mem_inter.mp hv).1⟩

private lemma gA_sub_T (g : RejPair G 𝒟 X_T Y_T) : gA g ⊆ dgT G X_T Y_T :=
  dgSurvives_A_sub_T g.1.2

private lemma gAC_sub_H (g : RejPair G 𝒟 X_T Y_T) : gA g \ gC g ⊆ dgH G X_T Y_T :=
  dgSurvives_sdiff_sub_H g.2.2.2.1

/-- Nonempty fork witness for any clean-fork edge `e : GEdge g`. -/
noncomputable def gForkW (g : RejPair G 𝒟 X_T Y_T) (e : GEdge g) :
    ForkWitness G (gN g) (gA g) e.1.1 e.1.2 := by
  have hadj : cleanForkAdj G (gN g) (gA g) (gU g) e.1.1 e.1.2 := (Finset.mem_filter.mp e.2).2.2
  have hne : Nonempty (ForkWitness G (gN g) (gA g) e.1.1 e.1.2) := by
    rcases hadj with ⟨haU, hbU, _, ⟨w, hw, hwa, hwb⟩ | ⟨u, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩
    · have hwa_ne : w ≠ e.1.1 := fun h =>
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2 (h ▸ (Finset.mem_sdiff.mp haU).1)
      have hwb_ne : w ≠ e.1.2 := fun h =>
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2 (h ▸ (Finset.mem_sdiff.mp hbU).1)
      rcases reachVia_exists_pathEdges hwa hwa_ne with ⟨m1, hm1, hp1⟩
      rcases reachVia_exists_pathEdges hwb hwb_ne with ⟨m2, hm2, hp2⟩
      exact ⟨ForkWitness.vertex w hw m1 m2 hm1 hm2 hp1 hp2⟩
    · rcases reachVia_exists_latPathEdges (Or.inl rfl) h1 with ⟨m1, hm1, hp1⟩
      rcases reachVia_exists_latPathEdges (Or.inr rfl) h2 with ⟨m2, hm2, hp2⟩
      exact ⟨ForkWitness.latent u m1 m2 hm1 hm2 hp1 hp2⟩
    · rcases reachVia_exists_latPathEdges (Or.inr rfl) h1 with ⟨m1, hm1, hp1⟩
      rcases reachVia_exists_latPathEdges (Or.inl rfl) h2 with ⟨m2, hm2, hp2⟩
      exact ⟨ForkWitness.latent u m1 m2 hm1 hm2 hp1 hp2⟩
  exact Classical.choice hne

/-- Nonempty anchor witness for any clean-fork component `κ : GComp g`. -/
noncomputable def gAncW (g : RejPair G 𝒟 X_T Y_T) (κ : GComp g) :
    AnchorWitness G (gN g) (gA g) (gC g) κ.1 := by
  have hEx := projected_component_has_vertex_or_latent_anchor g.2.2.1 g.2.2.2.1 g.2.2.2.2 κ.2
  have hne : Nonempty (AnchorWitness G (gN g) (gA g) (gC g) κ.1) := by
    rcases hEx with ⟨a, ha, d, hd, mids, hm, hp⟩ | ⟨u, a, ha, d, hd, mids, hm, hua, hp⟩
    · exact ⟨AnchorWitness.vertex a ha d hd mids hm hp⟩
    · exact ⟨AnchorWitness.latent u a ha d hd mids hm hua hp⟩
  exact Classical.choice hne

/-- Nonempty forward routing witness for any unselected report `d : ↥(gU g)`. -/
noncomputable def gRouteW (g : RejPair G 𝒟 X_T Y_T) (d : ↥(gU g)) :
    RouteWitness G (gN g) (gA g) (gU g) d.1 := by
  have hEx := forwardRoute_from_U g.2.2.1 g.2.2.2.1 g.2.2.2.2 d.2
  have hne : Nonempty (RouteWitness G (gN g) (gA g) (gU g) d.1) := by
    rcases hEx with ⟨t, ht, mids, hm, hp⟩ | ⟨t, ht, hdir⟩
    · exact ⟨RouteWitness.routed t ht mids hm hp⟩
    · exact ⟨RouteWitness.gate t ht hdir⟩
  exact Classical.choice hne

/-- Whether `d ∈ gU g` routes directly to a terminal gate at a selected child. -/
def gIsTerm (g : RejPair G 𝒟 X_T Y_T) (d : V) : Prop :=
  if h : d ∈ gU g then
    match gRouteW g ⟨d, h⟩ with
    | .gate _ _ _ => True
    | .routed _ _ _ _ _ => False
  else False

/-- Target vertex of a routed or terminal `d ∈ gU g`. -/
noncomputable def gRouteDest (g : RejPair G 𝒟 X_T Y_T) (d : V) : V :=
  if h : d ∈ gU g then
    match gRouteW g ⟨d, h⟩ with
    | .routed t _ _ _ _ => t
    | .gate t _ _ => t
  else d

/-- Active wires in gadget `g`: two arms per clean-fork edge, one anchor wire per component,
and one routed-mark wire per non-terminal `d ∈ gU g`. -/
abbrev GWire (g : RejPair G 𝒟 X_T Y_T) : Type :=
  (GEdge g × Bool) ⊕ GComp g ⊕ ↥((gU g).filter (fun d => ¬ gIsTerm g d))

noncomputable instance instFintypeGWire (g : RejPair G 𝒟 X_T Y_T) : Fintype (GWire g) :=
  inferInstance

noncomputable instance instDecEqGWire (g : RejPair G 𝒟 X_T Y_T) : DecidableEq (GWire g) :=
  inferInstance

noncomputable instance instFintypeGWireFun (g : RejPair G 𝒟 X_T Y_T) : Fintype (GWire g → Bool) :=
  Pi.instFintype

noncomputable instance instDecEqGWireFun (g : RejPair G 𝒟 X_T Y_T) : DecidableEq (GWire g → Bool) :=
  Fintype.decidablePiFintype

/-- Destination report `∈ gU g` of wire `w : GWire g`. -/
noncomputable def gWireDest (g : RejPair G 𝒟 X_T Y_T) : GWire g → V
  | .inl (e, false) => e.1.1
  | .inl (e, true) => e.1.2
  | .inr (.inl κ) =>
      match gAncW g κ with
      | .vertex _ _ d _ _ _ _ => d
      | .latent _ _ _ d _ _ _ _ _ => d
  | .inr (.inr d) => gRouteDest g d.1

lemma gWireDest_mem_gU (g : RejPair G 𝒟 X_T Y_T) (w : GWire g) : gWireDest g w ∈ gU g := by
  rcases w with ⟨e, b⟩ | κ | d
  · have hadj := (Finset.mem_filter.mp e.2).2.2
    cases b
    · exact hadj.1
    · exact hadj.2.1
  · dsimp only [gWireDest]
    rcases Finset.mem_image.mp κ.2 with ⟨x, _, hxEq⟩
    cases h : gAncW g κ with
    | vertex _ _ d hd _ _ _ => exact cleanForkCompOf_subset x (hxEq.symm ▸ hd)
    | latent _ _ _ d hd _ _ _ _ => exact cleanForkCompOf_subset x (hxEq.symm ▸ hd)
  · dsimp only [gWireDest, gRouteDest]
    obtain ⟨hdU, hdNot⟩ := Finset.mem_filter.mp d.2
    rw [dite_eq_left hdU]
    cases h : gRouteW g ⟨d.1, hdU⟩ with
    | routed t ht _ _ _ => exact ht
    | gate _ _ _ =>
      exfalso; apply hdNot; unfold gIsTerm; rw [dite_eq_left hdU, h]; trivial

/-- Intermediate unselected hidden relay vertices `⊆ gN g \ gA g` of wire `w : GWire g`. -/
noncomputable def gWireMids (g : RejPair G 𝒟 X_T Y_T) : GWire g → List V
  | .inl (e, false) =>
      match gForkW g e with
      | .vertex _ _ m₁ _ _ _ _ _ => m₁
      | .latent _ m₁ _ _ _ _ _ => m₁
  | .inl (e, true) =>
      match gForkW g e with
      | .vertex _ _ _ m₂ _ _ _ _ => m₂
      | .latent _ _ m₂ _ _ _ _ => m₂
  | .inr (.inl κ) =>
      match gAncW g κ with
      | .vertex _ _ _ _ mids _ _ => mids
      | .latent _ _ _ _ _ mids _ _ _ => mids
  | .inr (.inr d) =>
      match gRouteW g ⟨d.1, (Finset.mem_filter.mp d.2).1⟩ with
      | .routed _ _ mids _ _ => mids
      | .gate _ _ _ => []

lemma gWireMids_sub_NA (g : RejPair G 𝒟 X_T Y_T) (w : GWire g) :
    ∀ v ∈ gWireMids g w, v ∈ gN g \ gA g := by
  rcases w with ⟨e, b⟩ | κ | d
  · cases b <;> dsimp only [gWireMids] <;> cases gForkW g e with
    | vertex _ _ _ _ h1 h2 _ _ => first | exact h1 | exact h2
    | latent _ _ _ h1 h2 _ _ => first | exact h1 | exact h2
  · dsimp only [gWireMids]; cases gAncW g κ with
    | vertex _ _ _ _ _ hm _ => exact hm
    | latent _ _ _ _ _ _ hm _ _ => exact hm
  · dsimp only [gWireMids]; cases gRouteW g ⟨d.1, (Finset.mem_filter.mp d.2).1⟩ with
    | routed _ _ _ hm _ => exact hm
    | gate _ _ _ => intro _ h; simp at h

lemma gWireMids_nodup (g : RejPair G 𝒟 X_T Y_T) (w : GWire g) : (gWireMids g w).Nodup := by
  rcases w with ⟨e, b⟩ | κ | d
  · cases b <;> dsimp only [gWireMids] <;> cases gForkW g e with
    | vertex _ _ _ _ _ _ hp1 hp2 => first | exact PathEdges_nodup hp1 | exact PathEdges_nodup hp2
    | latent _ _ _ _ _ hp1 hp2 => first | exact LatPathEdges_nodup hp1 | exact LatPathEdges_nodup hp2
  · dsimp only [gWireMids]; cases gAncW g κ with
    | vertex _ _ _ _ _ _ hp => exact PathEdges_nodup hp
    | latent _ _ _ _ _ _ _ _ hp => exact LatPathEdges_nodup hp
  · dsimp only [gWireMids]; cases gRouteW g ⟨d.1, (Finset.mem_filter.mp d.2).1⟩ with
    | routed _ _ _ _ hp => exact PathEdges_nodup hp
    | gate _ _ _ => exact List.nodup_nil

/-- Incoming wires to report `d : V`. -/
noncomputable def gWiresTo (g : RejPair G 𝒟 X_T Y_T) (d : V) : Finset (GWire g) :=
  Finset.univ.filter (fun w => gWireDest g w = d)

/-- Correlation factor `ρ_d > 0` at report `d ∈ gU g`. -/
noncomputable def gRho (g : RejPair G 𝒟 X_T Y_T) (d : V) : ℝ :=
  ((1 : ℝ) / 2) * ∏ w ∈ gWiresTo g d, ((1 : ℝ) / 2) ^ (gWireMids g w).length

lemma gRho_pos (g : RejPair G 𝒟 X_T Y_T) (d : V) : 0 < gRho g d :=
  mul_pos (by norm_num) (Finset.prod_pos (fun _ _ => pow_pos (by norm_num) _))

/-- Component correlation constant `c_κ = ∏_{d ∈ κ} ρ_d > 0`. -/
noncomputable def gCompC (g : RejPair G 𝒟 X_T Y_T) (κ : GComp g) : ℝ :=
  ∏ d ∈ κ.1, gRho g d

lemma gCompC_pos (g : RejPair G 𝒟 X_T Y_T) (κ : GComp g) : 0 < gCompC g κ :=
  Finset.prod_pos (fun d _ => gRho_pos g d)

/-- Canonical distinguished component `κ₀ : GComp g` (nonempty since `gU g` is nonempty). -/
noncomputable def gFirstComp (g : RejPair G 𝒟 X_T Y_T) : GComp g :=
  let d₀ := Classical.choose (gU_nonempty g)
  have hd₀ : d₀ ∈ gU g := Classical.choose_spec (gU_nonempty g)
  ⟨cleanForkCompOf G (gN g) (gA g) (gU g) d₀, Finset.mem_image.mpr ⟨d₀, hd₀, rfl⟩⟩

/-- Component anchor sign `σ_κ ∈ {-1, 1}` with `∏ κ, σ_κ = -1`. -/
noncomputable def gSigma (g : RejPair G 𝒟 X_T Y_T) (κ : GComp g) : ℝ :=
  if κ = gFirstComp g then -1 else 1

lemma gSigma_sign (g : RejPair G 𝒟 X_T Y_T) (κ : GComp g) :
    gSigma g κ = 1 ∨ gSigma g κ = -1 := by
  unfold gSigma; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

lemma gSigma_prod (g : RejPair G 𝒟 X_T Y_T) :
    ∏ κ : GComp g, gSigma g κ = -1 := by
  rw [Finset.prod_eq_single (gFirstComp g)]
  · exact ite_eq_left rfl
  · intro κ _ hne; exact ite_eq_right hne
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Pre-split observation coordinates for gadget `g` at every vertex `v : V`:
`(mark, fork-source, vertex-anchor, wire-relays)`. -/
abbrev GadObs (g : RejPair G 𝒟 X_T Y_T) : Type :=
  Bool × (GEdge g → Bool) × (GComp g → Bool) × (GWire g → Bool)

/-- Pre-split latent coordinates for gadget `g` at every confounder `u : U`:
`(latent-fork-source, latent-anchor)`. -/
abbrev GadLat (g : RejPair G 𝒟 X_T Y_T) : Type :=
  (GEdge g → Bool) × (GComp g → Bool)

noncomputable instance instFintypeGadObs (g : RejPair G 𝒟 X_T Y_T) : Fintype (GadObs g) :=
  inferInstance

noncomputable instance instDecEqGadObs (g : RejPair G 𝒟 X_T Y_T) : DecidableEq (GadObs g) :=
  inferInstance

noncomputable instance instFintypeGadLat (g : RejPair G 𝒟 X_T Y_T) : Fintype (GadLat g) :=
  inferInstance

noncomputable instance instDecEqGadLat (g : RejPair G 𝒟 X_T Y_T) : DecidableEq (GadLat g) :=
  inferInstance

/-- Source bit of clean-fork edge `e : GEdge g`. -/
noncomputable def gForkSrcBit (g : RejPair G 𝒟 X_T Y_T) (e : GEdge g)
    (s_fk : V → GEdge g → Bool) (l_fk : U → GEdge g → Bool) : Bool :=
  match gForkW g e with
  | .vertex w _ _ _ _ _ _ _ => s_fk w e
  | .latent u _ _ _ _ _ _ => l_fk u e

/-- Source bit of component anchor `κ : GComp g`. -/
noncomputable def gAncSrcBit (g : RejPair G 𝒟 X_T Y_T) (κ : GComp g)
    (s_va : V → GComp g → Bool) (l_va : U → GComp g → Bool) : Bool :=
  match gAncW g κ with
  | .vertex a _ _ _ _ _ _ => s_va a κ
  | .latent u _ _ _ _ _ _ _ _ => l_va u κ

/-- Selected vertex `∈ gA g` hosting the anchor multiplier of `κ : GComp g`. -/
noncomputable def gAncVert (g : RejPair G 𝒟 X_T Y_T) (κ : GComp g) : V :=
  match gAncW g κ with
  | .vertex a _ _ _ _ _ _ => a
  | .latent _ a _ _ _ _ _ _ _ => a

lemma gAncVert_mem_A (g : RejPair G 𝒟 X_T Y_T) (κ : GComp g) : gAncVert g κ ∈ gA g := by
  dsimp only [gAncVert]
  cases gAncW g κ with
  | vertex _ ha _ _ _ _ _ => exact (Finset.mem_sdiff.mp ha).1
  | latent _ _ ha _ _ _ _ _ _ => exact ha

/-- Source bit of wire `w : GWire g`. -/
noncomputable def gWireSrcBit (g : RejPair G 𝒟 X_T Y_T) (w : GWire g)
    (s_mk : V → Bool) (s_fk : V → GEdge g → Bool) (s_va : V → GComp g → Bool)
    (l_fk : U → GEdge g → Bool) (l_va : U → GComp g → Bool) : Bool :=
  match w with
  | .inl (e, _) => gForkSrcBit g e s_fk l_fk
  | .inr (.inl κ) => gAncSrcBit g κ s_va l_va
  | .inr (.inr d) => s_mk d.1

/-- Mark baseline row at vertex `v : V` for gadget `g`. -/
noncomputable def gMarkRow (g : RejPair G 𝒟 X_T Y_T) (v : V)
    (s_mk : V → Bool) (s_fk : V → GEdge g → Bool) (s_va : V → GComp g → Bool)
    (s_wr : V → GWire g → Bool)
    (l_fk : U → GEdge g → Bool) (l_va : U → GComp g → Bool) : ℝ :=
  if v ∈ gU g then
    ((1 : ℝ) + ((1 : ℝ) / 2) * sgn (s_mk v) *
      ∏ w ∈ gWiresTo g v, sgn (wireEndBit
        (gWireSrcBit g w s_mk s_fk s_va l_fk l_va) (gWireMids g w) (fun z => s_wr z w))) / 2
  else (1 : ℝ) / 2

lemma gMarkRow_ge_quarter (g : RejPair G 𝒟 X_T Y_T) (v : V)
    (s_mk : V → Bool) (s_fk : V → GEdge g → Bool) (s_va : V → GComp g → Bool)
    (s_wr : V → GWire g → Bool) (l_fk : U → GEdge g → Bool) (l_va : U → GComp g → Bool) :
    (1 : ℝ) / 4 ≤ gMarkRow g v s_mk s_fk s_va s_wr l_fk l_va := by
  unfold gMarkRow
  split_ifs
  · have hSign : ∀ (S : Finset (GWire g)) (f : GWire g → Bool),
        (∏ w ∈ S, sgn (f w)) = 1 ∨ (∏ w ∈ S, sgn (f w)) = -1 := by
      intro S f
      induction S using Finset.induction_on with
      | empty => exact Or.inl rfl
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        rcases ih with h | h <;> cases f a <;> rw [h] <;> simp [sgn]
    rcases hSign (gWiresTo g v) _ with h | h <;> cases s_mk v <;> rw [h] <;> norm_num [sgn]
  · norm_num

lemma gMarkRow_sum_one (g : RejPair G 𝒟 X_T Y_T) (v : V)
    (s_mk : V → Bool) (s_fk : V → GEdge g → Bool) (s_va : V → GComp g → Bool)
    (s_wr : V → GWire g → Bool) (l_fk : U → GEdge g → Bool) (l_va : U → GComp g → Bool) :
    ∑ x : Bool, gMarkRow g v (Function.update s_mk v x) s_fk s_va s_wr l_fk l_va = 1 := by
  unfold gMarkRow
  by_cases hv : v ∈ gU g
  · simp_rw [ite_eq_left hv]
    -- Show `gWireSrcBit g w (update s_mk v x) ...` does NOT depend on `x` for `w ∈ gWiresTo g v`!
    have hIndep : ∀ x : Bool, ∀ w ∈ gWiresTo g v,
        gWireSrcBit g w (Function.update s_mk v x) s_fk s_va l_fk l_va =
        gWireSrcBit g w s_mk s_fk s_va l_fk l_va := by
      intro x w hw
      rcases w with ⟨e, _⟩ | κ | d
      · rfl
      · rfl
      · dsimp only [gWireSrcBit]
        obtain ⟨hdU, hdNot⟩ := Finset.mem_filter.mp d.2
        have hdest : gRouteDest g d.1 = v := (Finset.mem_filter.mp hw).2
        have hne : d.1 ≠ v := by
          dsimp only [gRouteDest] at hdest
          rw [dite_eq_left hdU] at hdest
          cases h : gRouteW g ⟨d.1, hdU⟩ with
          | routed t _ mids _ hp =>
            rw [h] at hdest; dsimp only at hdest; subst hdest
            have htr : Relation.TransGen G.dir d.1 t := PathEdges_transGen hp
            exact fun hEq => G.acyclic d.1 (hEq ▸ htr)
          | gate _ _ _ =>
            exfalso; apply hdNot; unfold gIsTerm; rw [dite_eq_left hdU, h]; trivial
        exact Function.update_of_ne hne x s_mk
    have hProd : ∀ x : Bool,
        (∏ w ∈ gWiresTo g v, sgn (wireEndBit
          (gWireSrcBit g w (Function.update s_mk v x) s_fk s_va l_fk l_va)
          (gWireMids g w) (fun z => s_wr z w))) =
        ∏ w ∈ gWiresTo g v, sgn (wireEndBit
          (gWireSrcBit g w s_mk s_fk s_va l_fk l_va) (gWireMids g w) (fun z => s_wr z w)) := fun x =>
      Finset.prod_congr rfl (fun w hw => by rw [hIndep x w hw])
    simp_rw [hProd, Function.update_self]
    rw [Fintype.sum_bool]; simp only [sgn_true, sgn_false]; ring
  · simp_rw [ite_eq_right hv]; rw [Fintype.sum_bool]; norm_num

/-- Complete baseline factor of gadget `g` at vertex `v : V`. -/
noncomputable def gadBaseRow (g : RejPair G 𝒟 X_T Y_T) (v : V)
    (s : V → GadObs g) (l : U → GadLat g) : ℝ :=
  gMarkRow g v (fun z => (s z).1) (fun z => (s z).2.1) (fun z => (s z).2.2.1)
    (fun z => (s z).2.2.2) (fun u => (l u).1) (fun u => (l u).2) *
  (∏ _e : GEdge g, ((1 : ℝ) / 2)) *
  (∏ _κ : GComp g, ((1 : ℝ) / 2)) *
  (∏ w : GWire g, wireRowAt
    (gWireSrcBit g w (fun z => (s z).1) (fun z => (s z).2.1) (fun z => (s z).2.2.1)
      (fun u => (l u).1) (fun u => (l u).2))
    (gWireMids g w) v (fun z => (s z).2.2.2 w))

/-- Uniform reset factor `(Fintype.card (GadObs g) : ℝ)⁻¹` of gadget `g`. -/
noncomputable def gadUnif (g : RejPair G 𝒟 X_T Y_T) : ℝ :=
  ((1 : ℝ) / 2) * (∏ _e : GEdge g, ((1 : ℝ) / 2)) *
    (∏ _κ : GComp g, ((1 : ℝ) / 2)) * (∏ _w : GWire g, ((1 : ℝ) / 2))

lemma gadUnif_pos (g : RejPair G 𝒟 X_T Y_T) : 0 < gadUnif g :=
  mul_pos (mul_pos (mul_pos (by norm_num) (Finset.prod_pos (fun _ _ => by norm_num)))
    (Finset.prod_pos (fun _ _ => by norm_num))) (Finset.prod_pos (fun _ _ => by norm_num))

/-- Perturbation multiplier `g_v` of gadget `g` at vertex `v : V` (anchor multipliers + terminal gates). -/
noncomputable def gadMult (g : RejPair G 𝒟 X_T Y_T) (v : V)
    (s : V → GadObs g) (l : U → GadLat g) : ℝ :=
  (∏ κ ∈ Finset.univ.filter (fun κ : GComp g => gAncVert g κ = v),
    (1 + gSigma g κ * sgn (gAncSrcBit g κ (fun z => (s z).2.2.1) (fun u => (l u).2)) / gCompC g κ)) *
  (∏ d ∈ (gU g).filter (fun d => gIsTerm g d ∧ gRouteDest g d = v),
    if (s d).1 = true then (1 : ℝ) else 0)

lemma gadBaseRow_pos (g : RejPair G 𝒟 X_T Y_T) (v : V) (s : V → GadObs g) (l : U → GadLat g) :
    0 < gadBaseRow g v s l := by
  unfold gadBaseRow
  refine mul_pos (mul_pos (mul_pos ?_ ?_) ?_) ?_
  · exact lt_of_lt_of_le (by norm_num) (gMarkRow_ge_quarter g v _ _ _ _ _ _)
  · exact Finset.prod_pos (fun _ _ => by norm_num)
  · exact Finset.prod_pos (fun _ _ => by norm_num)
  · exact Finset.prod_pos (fun w _ => lt_of_lt_of_le (by norm_num) (wireRowAt_ge_quarter _ _ _ _))

lemma gadBaseRow_local (g : RejPair G 𝒟 X_T Y_T) (v : V)
    {s₁ s₂ : V → GadObs g} {l₁ l₂ : U → GadLat g}
    (hv : s₁ v = s₂ v) (hpa : ∀ p, G.dir p v → s₁ p = s₂ p)
    (hlat : ∀ u, G.uHasChild u v → l₁ u = l₂ u) :
    gadBaseRow g v s₁ l₁ = gadBaseRow g v s₂ l₂ := by
  unfold gadBaseRow
  congr 1; congr 1; congr 1
  · -- `gMarkRow` locality at `v`:
    unfold gMarkRow
    by_cases hvU : v ∈ gU g
    · rw [ite_eq_left hvU, ite_eq_left hvU]
      dsimp only
      rw [hv]
      congr 2; congr 1
      refine Finset.prod_congr rfl (fun w hw => ?_)
      congr 1
      have hdest : gWireDest g w = v := (Finset.mem_filter.mp hw).2
      rcases w with ⟨e, b⟩ | κ | d
      · cases b
        · dsimp only [gWireDest] at hdest
          dsimp only [gWireMids, gWireSrcBit, gForkSrcBit]
          cases hF : gForkW g e with
          | vertex src _ m₁ _ _ _ hp1 _ =>
            dsimp only
            rw [hdest] at hp1
            refine PathEdges_wireEndBit_local hp1 (fun hnil => ?_) (fun p hp => by rw [hpa p hp])
            rw [hnil] at hp1; rw [hpa src hp1]
          | latent u m₁ _ _ _ hp1 _ =>
            dsimp only
            rw [hdest] at hp1
            refine LatPathEdges_wireEndBit_local hp1 (fun hu => by rw [hlat u hu])
              (fun p hp => by rw [hpa p hp])
        · dsimp only [gWireDest] at hdest
          dsimp only [gWireMids, gWireSrcBit, gForkSrcBit]
          cases hF : gForkW g e with
          | vertex src _ _ m₂ _ _ _ hp2 =>
            dsimp only
            rw [hdest] at hp2
            refine PathEdges_wireEndBit_local hp2 (fun hnil => ?_) (fun p hp => by rw [hpa p hp])
            rw [hnil] at hp2; rw [hpa src hp2]
          | latent u _ m₂ _ _ _ hp2 =>
            dsimp only
            rw [hdest] at hp2
            refine LatPathEdges_wireEndBit_local hp2 (fun hu => by rw [hlat u hu])
              (fun p hp => by rw [hpa p hp])
      · dsimp only [gWireDest] at hdest
        dsimp only [gWireMids, gWireSrcBit, gAncSrcBit]
        cases hA : gAncW g κ with
        | vertex a _ d _ mids _ hp =>
          rw [hA] at hdest; dsimp only at hdest ⊢; rw [hdest] at hp
          refine PathEdges_wireEndBit_local hp (fun hnil => ?_) (fun p hp' => by rw [hpa p hp'])
          rw [hnil] at hp; rw [hpa a hp]
        | latent u _ _ d _ mids _ _ hp =>
          rw [hA] at hdest; dsimp only at hdest ⊢; rw [hdest] at hp
          refine LatPathEdges_wireEndBit_local hp (fun hu => by rw [hlat u hu])
            (fun p hp' => by rw [hpa p hp'])
      · obtain ⟨hdU, hdNot⟩ := Finset.mem_filter.mp d.2
        dsimp only [gWireDest, gRouteDest] at hdest
        rw [dite_eq_left hdU] at hdest
        dsimp only [gWireMids, gWireSrcBit]
        cases hR : gRouteW g ⟨d.1, hdU⟩ with
        | routed t _ mids _ hp =>
          rw [hR] at hdest; dsimp only at hdest ⊢; rw [hdest] at hp
          refine PathEdges_wireEndBit_local hp (fun hnil => ?_) (fun p hp' => by rw [hpa p hp'])
          rw [hnil] at hp; rw [hpa d.1 hp]
        | gate _ _ _ =>
          exfalso; apply hdNot; unfold gIsTerm; rw [dite_eq_left hdU, hR]; trivial
    · rw [ite_eq_right hvU, ite_eq_right hvU]
  · -- `wireRowAt` locality at `v`:
    refine Finset.prod_congr rfl (fun w _ => ?_)
    rcases w with ⟨e, b⟩ | κ | d
    · cases b
      · dsimp only [gWireMids, gWireSrcBit, gForkSrcBit]
        cases gForkW g e with
        | vertex src _ m₁ _ _ _ hp1 _ =>
          dsimp only
          refine PathEdges_wireRowAt_local hp1 v (fun hhead => ?_) (by rw [hv])
            (fun p hp => by rw [hpa p hp])
          cases m₁ with
          | nil => simp at hhead
          | cons r rs =>
            have hvr : v = r := (Option.some.inj hhead).symm
            subst hvr; rw [hpa src hp1.1]
        | latent u m₁ _ _ _ hp1 _ =>
          dsimp only
          refine LatPathEdges_wireRowAt_local hp1 v (fun hu => by rw [hlat u hu])
            (by rw [hv]) (fun p hp => by rw [hpa p hp])
      · dsimp only [gWireMids, gWireSrcBit, gForkSrcBit]
        cases gForkW g e with
        | vertex src _ _ m₂ _ _ _ hp2 =>
          dsimp only
          refine PathEdges_wireRowAt_local hp2 v (fun hhead => ?_) (by rw [hv])
            (fun p hp => by rw [hpa p hp])
          cases m₂ with
          | nil => simp at hhead
          | cons r rs =>
            have hvr : v = r := (Option.some.inj hhead).symm
            subst hvr; rw [hpa src hp2.1]
        | latent u _ m₂ _ _ _ hp2 =>
          dsimp only
          refine LatPathEdges_wireRowAt_local hp2 v (fun hu => by rw [hlat u hu])
            (by rw [hv]) (fun p hp => by rw [hpa p hp])
    · dsimp only [gWireMids, gWireSrcBit, gAncSrcBit]
      cases gAncW g κ with
      | vertex a _ d _ mids _ hp =>
        dsimp only
        refine PathEdges_wireRowAt_local hp v (fun hhead => ?_) (by rw [hv])
          (fun p hp' => by rw [hpa p hp'])
        cases mids with
        | nil => simp at hhead
        | cons r rs =>
          have hvr : v = r := (Option.some.inj hhead).symm
          subst hvr; rw [hpa a hp.1]
      | latent u _ _ d _ mids _ _ hp =>
        dsimp only
        refine LatPathEdges_wireRowAt_local hp v (fun hu => by rw [hlat u hu])
          (by rw [hv]) (fun p hp' => by rw [hpa p hp'])
    · obtain ⟨hdU, _⟩ := Finset.mem_filter.mp d.2
      dsimp only [gWireMids, gWireSrcBit]
      cases hR : gRouteW g ⟨d.1, hdU⟩ with
      | routed t _ mids _ hp =>
        dsimp only
        refine PathEdges_wireRowAt_local hp v (fun hhead => ?_) (by rw [hv])
          (fun p hp' => by rw [hpa p hp'])
        cases mids with
        | nil => simp at hhead
        | cons r rs =>
          have hvr : v = r := (Option.some.inj hhead).symm
          subst hvr; rw [hpa d.1 hp.1]
      | gate _ _ _ => dsimp only; rfl

lemma gadMult_local (g : RejPair G 𝒟 X_T Y_T) (v : V)
    {s₁ s₂ : V → GadObs g} {l₁ l₂ : U → GadLat g}
    (hv : s₁ v = s₂ v) (hpa : ∀ p, G.dir p v → s₁ p = s₂ p)
    (hlat : ∀ u, G.uHasChild u v → l₁ u = l₂ u) :
    gadMult g v s₁ l₁ = gadMult g v s₂ l₂ := by
  unfold gadMult
  congr 1
  · refine Finset.prod_congr rfl (fun κ hκ => ?_)
    have heq : gAncVert g κ = v := (Finset.mem_filter.mp hκ).2
    dsimp only [gAncVert] at heq
    dsimp only [gAncSrcBit]
    cases hA : gAncW g κ with
    | vertex a _ _ _ _ _ _ =>
      rw [hA] at heq; dsimp only at heq ⊢; subst heq; rw [hv]
    | latent u a _ _ _ _ _ hua _ =>
      rw [hA] at heq; dsimp only at heq ⊢; subst heq; rw [hlat u hua]
  · refine Finset.prod_congr rfl (fun d hd => ?_)
    obtain ⟨hdU, hdTerm, hdest⟩ := Finset.mem_filter.mp hd
    dsimp only [gRouteDest] at hdest
    rw [dite_eq_left hdU] at hdest
    cases hR : gRouteW g ⟨d, hdU⟩ with
    | gate t _ hdir =>
      rw [hR] at hdest; dsimp only at hdest; subst hdest; rw [hpa d hdir]
    | routed _ _ _ _ _ =>
      exfalso; unfold gIsTerm at hdTerm; rw [dite_eq_left hdU, hR] at hdTerm; exact hdTerm

lemma gadBaseRow_sum_one (g : RejPair G 𝒟 X_T Y_T) (v : V)
    (s : V → GadObs g) (l : U → GadLat g) :
    ∑ x : GadObs g, gadBaseRow g v (Function.update s v x) l = 1 := by
  -- Note: `wireRowAt` for `w` at `v` depends on `x` ONLY through `x.2.2.2 w` (since `srcBit` is
  -- at a strict `G.dir`-parent `≠ v` or a latent!), and `gMarkRow` at `v` depends on `x` ONLY
  -- through `x.1` (since `wireEndBit` is at a strict `G.dir`-parent `≠ v` or a latent!)!
  have hWireIndep : ∀ (x : GadObs g) (w : GWire g),
      wireRowAt
        (gWireSrcBit g w (fun z => (Function.update s v x z).1)
          (fun z => (Function.update s v x z).2.1) (fun z => (Function.update s v x z).2.2.1)
          (fun u => (l u).1) (fun u => (l u).2))
        (gWireMids g w) v (fun z => (Function.update s v x z).2.2.2 w) =
      wireRowAt
        (gWireSrcBit g w (fun z => (s z).1) (fun z => (s z).2.1) (fun z => (s z).2.2.1)
          (fun u => (l u).1) (fun u => (l u).2))
        (gWireMids g w) v (Function.update (fun z => (s z).2.2.2 w) v (x.2.2.2 w)) := by
    intro x w
    have hUpd : (fun z => (Function.update s v x z).2.2.2 w) =
        Function.update (fun z => (s z).2.2.2 w) v (x.2.2.2 w) := by
      funext z; by_cases h : z = v <;> simp [h]
    rw [hUpd]
    by_cases hhead : (gWireMids g w).head? = some v
    · congr 1
      rcases w with ⟨e, b⟩ | κ | d
      · cases b
        · dsimp only [gWireMids, gWireSrcBit, gForkSrcBit] at hhead ⊢
          cases hF : gForkW g e with
          | vertex src _ m₁ _ _ _ hp1 _ =>
            rw [hF] at hhead; dsimp only at hhead ⊢
            cases m₁ with
            | nil => simp at hhead
            | cons r rs =>
              have hvr : v = r := (Option.some.inj hhead).symm
              subst hvr
              have hne : src ≠ v := fun h => G.acyclic v (Relation.TransGen.single (h ▸ hp1.1))
              rw [Function.update_of_ne hne]
          | latent _ _ _ _ _ _ _ => rfl
        · dsimp only [gWireMids, gWireSrcBit, gForkSrcBit] at hhead ⊢
          cases hF : gForkW g e with
          | vertex src _ _ m₂ _ _ _ hp2 =>
            rw [hF] at hhead; dsimp only at hhead ⊢
            cases m₂ with
            | nil => simp at hhead
            | cons r rs =>
              have hvr : v = r := (Option.some.inj hhead).symm
              subst hvr
              have hne : src ≠ v := fun h => G.acyclic v (Relation.TransGen.single (h ▸ hp2.1))
              rw [Function.update_of_ne hne]
          | latent _ _ _ _ _ _ _ => rfl
      · dsimp only [gWireMids, gWireSrcBit, gAncSrcBit] at hhead ⊢
        cases hA : gAncW g κ with
        | vertex a _ _ _ mids _ hp =>
          rw [hA] at hhead; dsimp only at hhead ⊢
          cases mids with
          | nil => simp at hhead
          | cons r rs =>
            have hvr : v = r := (Option.some.inj hhead).symm
            subst hvr
            have hne : a ≠ v := fun h => G.acyclic v (Relation.TransGen.single (h ▸ hp.1))
            rw [Function.update_of_ne hne]
        | latent _ _ _ _ _ _ _ _ _ => rfl
      · obtain ⟨hdU, _⟩ := Finset.mem_filter.mp d.2
        dsimp only [gWireMids, gWireSrcBit] at hhead ⊢
        cases hR : gRouteW g ⟨d.1, hdU⟩ with
        | routed _ _ mids _ hp =>
          rw [hR] at hhead; dsimp only at hhead ⊢
          cases mids with
          | nil => simp at hhead
          | cons r rs =>
            have hvr : v = r := (Option.some.inj hhead).symm
            subst hvr
            have hne : d.1 ≠ v := fun h => G.acyclic v (Relation.TransGen.single (h ▸ hp.1))
            rw [Function.update_of_ne hne]
        | gate _ _ _ => rw [hR] at hhead; dsimp only at hhead; simp at hhead
    · exact wireRowAt_indep_src hhead _
  have hMarkIndep : ∀ x : GadObs g,
      gMarkRow g v (fun z => (Function.update s v x z).1)
        (fun z => (Function.update s v x z).2.1) (fun z => (Function.update s v x z).2.2.1)
        (fun z => (Function.update s v x z).2.2.2) (fun u => (l u).1) (fun u => (l u).2) =
      gMarkRow g v (Function.update (fun z => (s z).1) v x.1)
        (fun z => (s z).2.1) (fun z => (s z).2.2.1) (fun z => (s z).2.2.2)
        (fun u => (l u).1) (fun u => (l u).2) := by
    intro x
    let s' : V → GadObs g := Function.update s v (x.1, (s v).2.1, (s v).2.2.1, (s v).2.2.2)
    have hEq1 : gMarkRow g v (fun z => (Function.update s v x z).1)
        (fun z => (Function.update s v x z).2.1) (fun z => (Function.update s v x z).2.2.1)
        (fun z => (Function.update s v x z).2.2.2) (fun u => (l u).1) (fun u => (l u).2) =
        gMarkRow g v (fun z => (s' z).1) (fun z => (s' z).2.1) (fun z => (s' z).2.2.1)
        (fun z => (s' z).2.2.2) (fun u => (l u).1) (fun u => (l u).2) := by
      unfold gMarkRow
      by_cases hvU : v ∈ gU g
      · rw [ite_eq_left hvU, ite_eq_left hvU]
        dsimp only
        have hs1 : (Function.update s v x v).1 = (s' v).1 := by simp [s']
        rw [hs1]; congr 2; congr 1
        refine Finset.prod_congr rfl (fun w hw => ?_)
        congr 1
        have hdest : gWireDest g w = v := (Finset.mem_filter.mp hw).2
        have hpa : ∀ p, G.dir p v → Function.update s v x p = s' p := fun p hp => by
          have hne : p ≠ v := fun h => G.acyclic v (Relation.TransGen.single (h ▸ hp))
          simp [s', Function.update_of_ne hne]
        rcases w with ⟨e, b⟩ | κ | d
        · cases b
          · dsimp only [gWireDest] at hdest
            dsimp only [gWireMids, gWireSrcBit, gForkSrcBit]
            cases hF : gForkW g e with
            | vertex src _ m₁ _ _ _ hp1 _ =>
              dsimp only
              rw [hdest] at hp1
              refine PathEdges_wireEndBit_local hp1 (fun hnil => ?_) (fun p hp => by rw [hpa p hp])
              rw [hnil] at hp1; rw [hpa src hp1]
            | latent u m₁ _ _ _ hp1 _ =>
              dsimp only
              rw [hdest] at hp1
              exact LatPathEdges_wireEndBit_local hp1 (fun _ => rfl) (fun p hp => by rw [hpa p hp])
          · dsimp only [gWireDest] at hdest
            dsimp only [gWireMids, gWireSrcBit, gForkSrcBit]
            cases hF : gForkW g e with
            | vertex src _ _ m₂ _ _ _ hp2 =>
              dsimp only
              rw [hdest] at hp2
              refine PathEdges_wireEndBit_local hp2 (fun hnil => ?_) (fun p hp => by rw [hpa p hp])
              rw [hnil] at hp2; rw [hpa src hp2]
            | latent u _ m₂ _ _ _ hp2 =>
              dsimp only
              rw [hdest] at hp2
              exact LatPathEdges_wireEndBit_local hp2 (fun _ => rfl) (fun p hp => by rw [hpa p hp])
        · dsimp only [gWireDest] at hdest
          dsimp only [gWireMids, gWireSrcBit, gAncSrcBit]
          cases hA : gAncW g κ with
          | vertex a _ d _ mids _ hp =>
            rw [hA] at hdest; dsimp only at hdest ⊢; rw [hdest] at hp
            refine PathEdges_wireEndBit_local hp (fun hnil => ?_) (fun p hp' => by rw [hpa p hp'])
            rw [hnil] at hp; rw [hpa a hp]
          | latent u _ _ d _ mids _ _ hp =>
            rw [hA] at hdest; dsimp only at hdest ⊢; rw [hdest] at hp
            exact LatPathEdges_wireEndBit_local hp (fun _ => rfl) (fun p hp' => by rw [hpa p hp'])
        · obtain ⟨hdU, hdNot⟩ := Finset.mem_filter.mp d.2
          dsimp only [gWireDest, gRouteDest] at hdest
          rw [dite_eq_left hdU] at hdest
          dsimp only [gWireMids, gWireSrcBit]
          cases hR : gRouteW g ⟨d.1, hdU⟩ with
          | routed t _ mids _ hp =>
            rw [hR] at hdest; dsimp only at hdest ⊢; rw [hdest] at hp
            refine PathEdges_wireEndBit_local hp (fun hnil => ?_) (fun p hp' => by rw [hpa p hp'])
            rw [hnil] at hp; rw [hpa d.1 hp]
          | gate _ _ _ =>
            exfalso; apply hdNot; unfold gIsTerm; rw [dite_eq_left hdU, hR]; trivial
      · rw [ite_eq_right hvU, ite_eq_right hvU]
    rw [hEq1]
    have hm : (fun z => (s' z).1) = Function.update (fun z => (s z).1) v x.1 := by
      funext z; by_cases h : z = v <;> simp [s', h]
    have hfk : (fun z => (s' z).2.1) = fun z => (s z).2.1 := by
      funext z; by_cases h : z = v <;> simp [s', h]
    have hva : (fun z => (s' z).2.2.1) = fun z => (s z).2.2.1 := by
      funext z; by_cases h : z = v <;> simp [s', h]
    have hwr : (fun z => (s' z).2.2.2) = fun z => (s z).2.2.2 := by
      funext z; by_cases h : z = v <;> simp [s', h]
    rw [hm, hfk, hva, hwr]
  have hSumWr : (∑ f : GWire g → Bool, ∏ w : GWire g,
      wireRowAt (gWireSrcBit g w (fun z => (s z).1) (fun z => (s z).2.1) (fun z => (s z).2.2.1)
        (fun u => (l u).1) (fun u => (l u).2)) (gWireMids g w) v
        (Function.update (fun z => (s z).2.2.2 w) v (f w))) = 1 := by
    rw [← Fintype.prod_sum (fun (w : GWire g) (b : Bool) =>
      wireRowAt (gWireSrcBit g w (fun z => (s z).1) (fun z => (s z).2.1) (fun z => (s z).2.2.1)
        (fun u => (l u).1) (fun u => (l u).2)) (gWireMids g w) v
        (Function.update (fun z => (s z).2.2.2 w) v b))]
    exact Finset.prod_eq_one (fun w _ => wireRowAt_sum_one _ (gWireMids_nodup g w) v _)
  have hSumVa : (∑ _ : GComp g → Bool, ∏ _κ : GComp g, ((1 : ℝ) / 2)) = 1 := by
    rw [← Fintype.prod_sum (fun (_κ : GComp g) (_ : Bool) => ((1 : ℝ) / 2))]
    exact Finset.prod_eq_one (fun _ _ => by rw [Fintype.sum_bool]; norm_num)
  have hSumFk : (∑ _ : GEdge g → Bool, ∏ _e : GEdge g, ((1 : ℝ) / 2)) = 1 := by
    rw [← Fintype.prod_sum (fun (_e : GEdge g) (_ : Bool) => ((1 : ℝ) / 2))]
    exact Finset.prod_eq_one (fun _ _ => by rw [Fintype.sum_bool]; norm_num)
  unfold gadBaseRow
  simp_rw [hMarkIndep, hWireIndep]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hS1 : ∀ m : Bool,
      (∑ wr : GWire g → Bool,
        gMarkRow g v (Function.update (fun z => (s z).1) v m)
          (fun z => (s z).2.1) (fun z => (s z).2.2.1) (fun z => (s z).2.2.2)
          (fun u => (l u).1) (fun u => (l u).2) *
        (∏ _e : GEdge g, ((1 : ℝ) / 2)) * (∏ _κ : GComp g, ((1 : ℝ) / 2)) *
        ∏ w : GWire g, wireRowAt
          (gWireSrcBit g w (fun z => (s z).1) (fun z => (s z).2.1) (fun z => (s z).2.2.1)
            (fun u => (l u).1) (fun u => (l u).2)) (gWireMids g w) v
          (Function.update (fun z => (s z).2.2.2 w) v (wr w))) =
      gMarkRow g v (Function.update (fun z => (s z).1) v m)
        (fun z => (s z).2.1) (fun z => (s z).2.2.1) (fun z => (s z).2.2.2)
        (fun u => (l u).1) (fun u => (l u).2) *
      (∏ _e : GEdge g, ((1 : ℝ) / 2)) * (∏ _κ : GComp g, ((1 : ℝ) / 2)) := by
    intro _; rw [← Finset.mul_sum, hSumWr, mul_one]
  simp_rw [hS1]
  have hS2 : ∀ m : Bool,
      (∑ _va : GComp g → Bool,
        gMarkRow g v (Function.update (fun z => (s z).1) v m)
          (fun z => (s z).2.1) (fun z => (s z).2.2.1) (fun z => (s z).2.2.2)
          (fun u => (l u).1) (fun u => (l u).2) *
        (∏ _e : GEdge g, ((1 : ℝ) / 2)) * (∏ _κ : GComp g, ((1 : ℝ) / 2))) =
      gMarkRow g v (Function.update (fun z => (s z).1) v m)
        (fun z => (s z).2.1) (fun z => (s z).2.2.1) (fun z => (s z).2.2.2)
        (fun u => (l u).1) (fun u => (l u).2) * (∏ _e : GEdge g, ((1 : ℝ) / 2)) := by
    intro _; rw [← Finset.mul_sum, hSumVa, mul_one]
  simp_rw [hS2]
  have hS3 : ∀ (m : Bool),
      (∑ _fk : GEdge g → Bool,
        gMarkRow g v (Function.update (fun z => (s z).1) v m)
          (fun z => (s z).2.1) (fun z => (s z).2.2.1) (fun z => (s z).2.2.2)
          (fun u => (l u).1) (fun u => (l u).2) * (∏ _e : GEdge g, ((1 : ℝ) / 2))) =
      gMarkRow g v (Function.update (fun z => (s z).1) v m)
        (fun z => (s z).2.1) (fun z => (s z).2.2.1) (fun z => (s z).2.2.2)
        (fun u => (l u).1) (fun u => (l u).2) := by
    intro _; rw [← Finset.mul_sum, hSumFk, mul_one]
  simp_rw [hS3]
  exact gMarkRow_sum_one g v _ _ _ _ _ _

/-- Single-gadget contribution to a monomial `(Q, J, A)`. -/
noncomputable def gadFactor (g : RejPair G 𝒟 X_T Y_T) (Q J A : Finset V)
    (base : V → GadObs g) : ℝ :=
  sumOn (Q \ J) (fun s : V → GadObs g =>
    ∑ l : U → GadLat g,
      (∏ _u : U, (∏ _e : GEdge g, ((1 : ℝ) / 2)) * (∏ _κ : GComp g, ((1 : ℝ) / 2))) *
      (∏ v ∈ Q \ A, gadBaseRow g v s l) *
      (∏ v ∈ A, gadUnif g * gadMult g v s l)) base

/-- Helper: splitting `sumOn Z` over a 4-tuple function `V → α × β × γ × δ`. -/
private lemma sumOn_prod4 {α β γ δ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    (Z : Finset V) (f : (V → α) → (V → β) → (V → γ) → (V → δ) → ℝ)
    (base : V → α × β × γ × δ) :
    sumOn Z (fun s : V → α × β × γ × δ =>
      f (fun v => (s v).1) (fun v => (s v).2.1) (fun v => (s v).2.2.1) (fun v => (s v).2.2.2)) base =
    sumOn Z (fun s₁ => sumOn Z (fun s₂ => sumOn Z (fun s₃ => sumOn Z (fun s₄ =>
      f s₁ s₂ s₃ s₄) (fun v => (base v).2.2.2)) (fun v => (base v).2.2.1)) (fun v => (base v).2.1))
      (fun v => (base v).1) := by
  induction Z using Finset.induction_on generalizing base with
  | empty => simp only [sumOn_empty]
  | @insert w s hws ih =>
    rw [sumOn_insert hws]
    have hUpd : ∀ x : α × β × γ × δ,
        sumOn s (fun t : V → α × β × γ × δ =>
          f (fun v => (t v).1) (fun v => (t v).2.1) (fun v => (t v).2.2.1) (fun v => (t v).2.2.2))
          (Function.update base w x) =
        sumOn s (fun s₁ => sumOn s (fun s₂ => sumOn s (fun s₃ => sumOn s (fun s₄ =>
          f s₁ s₂ s₃ s₄)
          (Function.update (fun v => (base v).2.2.2) w x.2.2.2))
          (Function.update (fun v => (base v).2.2.1) w x.2.2.1))
          (Function.update (fun v => (base v).2.1) w x.2.1))
          (Function.update (fun v => (base v).1) w x.1) := by
      intro x
      rw [ih (Function.update base w x)]
      have h1 : (fun v => (Function.update base w x v).1) = Function.update (fun v => (base v).1) w x.1 := by
        funext v; by_cases h : v = w <;> simp [h]
      have h2 : (fun v => (Function.update base w x v).2.1) = Function.update (fun v => (base v).2.1) w x.2.1 := by
        funext v; by_cases h : v = w <;> simp [h]
      have h3 : (fun v => (Function.update base w x v).2.2.1) = Function.update (fun v => (base v).2.2.1) w x.2.2.1 := by
        funext v; by_cases h : v = w <;> simp [h]
      have h4 : (fun v => (Function.update base w x v).2.2.2) = Function.update (fun v => (base v).2.2.2) w x.2.2.2 := by
        funext v; by_cases h : v = w <;> simp [h]
      rw [h1, h2, h3, h4]
    simp_rw [hUpd]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [sumOn_insert hws]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    -- Pull `∑ b, ∑ c, ∑ d` inside `sumOn s` via linearity!
    have hLin : ∀ {γ' : Type} [Fintype γ'] (g : γ' → (V → α) → ℝ) (b₀ : V → α),
        (∑ y : γ', sumOn s (g y) b₀) = sumOn s (fun t => ∑ y : γ', g y t) b₀ := by
      intro γ' _ g b₀; unfold sumOn; rw [Finset.sum_comm]
    simp_rw [hLin]
    refine sumOn_congr (fun s₁ _ => ?_)
    rw [sumOn_insert hws]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    have hLin2 : ∀ {γ' : Type} [Fintype γ'] (g : γ' → (V → β) → ℝ) (b₀ : V → β),
        (∑ y : γ', sumOn s (g y) b₀) = sumOn s (fun t => ∑ y : γ', g y t) b₀ := by
      intro γ' _ g b₀; unfold sumOn; rw [Finset.sum_comm]
    simp_rw [hLin2]
    refine sumOn_congr (fun s₂ _ => ?_)
    rw [sumOn_insert hws]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    have hLin3 : ∀ {γ' : Type} [Fintype γ'] (g : γ' → (V → γ) → ℝ) (b₀ : V → γ),
        (∑ y : γ', sumOn s (g y) b₀) = sumOn s (fun t => ∑ y : γ', g y t) b₀ := by
      intro γ' _ g b₀; unfold sumOn; rw [Finset.sum_comm]
    rw [hLin3]
    refine sumOn_congr (fun s₃ _ => ?_)
    rw [sumOn_insert hws]

/-- Unifying vertex-sourced (`v ∈ Z`) and latent-sourced (`u : U`) fair bit averaging! -/
private lemma sum_fair_choice_prod {ι : Type} [Fintype ι] [DecidableEq ι]
    {Z Q : Finset V} (hZQ : Z ⊆ Q)
    (src : ι → Sum { v : V // v ∈ Z } U)
    (F : (ι → Bool) → ℝ) (base : V → ι → Bool) :
    (∑ l : U → ι → Bool, (∏ _u : U, ∏ _i : ι, ((1 : ℝ) / 2)) *
      sumOn Z (fun s : V → ι → Bool =>
        (∏ _v ∈ Q, ∏ _i : ι, ((1 : ℝ) / 2)) *
        F (fun i => match src i with | .inl v => s v.1 i | .inr u => l u i)) base) =
    (((1 : ℝ) / 2) ^ (Q \ Z).card) ^ Fintype.card ι *
      ∑ y : ι → Bool, (∏ _i : ι, ((1 : ℝ) / 2)) * F y := by
  -- Express `F y = ∑ y₀ : ι → Bool, (∏ i, if y i = y₀ i then 1 else 0) * F y₀`!
  have hDelta : ∀ y : ι → Bool,
      F y = ∑ y₀ : ι → Bool, (∏ i : ι, if y i = y₀ i then (1 : ℝ) else 0) * F y₀ := by
    intro y
    rw [Finset.sum_eq_single y]
    · simp
    · intro y₀ _ hne
      have hex : ∃ i : ι, y i ≠ y₀ i := by
        by_contra hall; push Not at hall; exact hne (funext hall).symm
      rcases hex with ⟨i, hi⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hOneCoord : ∀ (i : ι) (b₀ : Bool) (bV : V → Bool),
      (∑ l : U → Bool, (∏ _u : U, ((1 : ℝ) / 2)) *
        sumOn Z (fun s : V → Bool =>
          (∏ _v ∈ Q, ((1 : ℝ) / 2)) *
          (if (match src i with | .inl v => s v.1 | .inr u => l u) = b₀ then (1 : ℝ) else 0)) bV) =
      ((1 : ℝ) / 2) ^ (Q \ Z).card * ((1 : ℝ) / 2) := by
    intro i b₀ bV
    have hCardQ : Q.card = Z.card + (Q \ Z).card := by
      have hU : Q = Z ∪ (Q \ Z) := (Finset.union_sdiff_of_subset hZQ).symm
      conv_lhs => rw [hU]
      exact Finset.card_union_of_disjoint Finset.disjoint_sdiff
    have hCanZ : (2 : ℝ) ^ Z.card * ((1 : ℝ) / 2) ^ Z.card = 1 := by
      rw [← mul_pow]; norm_num
    have hAvgU : (∑ _l : U → Bool, ∏ _u : U, ((1 : ℝ) / 2)) = 1 := by
      rw [← Fintype.prod_sum (fun (_u : U) (_ : Bool) => ((1 : ℝ) / 2))]
      exact Finset.prod_eq_one (fun _ _ => by rw [Fintype.sum_bool]; norm_num)
    cases hsrc : src i with
    | inl v =>
      rcases v with ⟨v₀, hv₀⟩
      dsimp only
      have hPullU : (∑ _l : U → Bool, (∏ _u : U, ((1 : ℝ) / 2)) *
            sumOn Z (fun s : V → Bool =>
              (∏ _v ∈ Q, ((1 : ℝ) / 2)) * (if s v₀ = b₀ then (1 : ℝ) else 0)) bV) =
          (∑ _l : U → Bool, ∏ _u : U, ((1 : ℝ) / 2)) *
            sumOn Z (fun s : V → Bool =>
              (∏ _v ∈ Q, ((1 : ℝ) / 2)) * (if s v₀ = b₀ then (1 : ℝ) else 0)) bV :=
        (Finset.sum_mul Finset.univ (fun _ : U → Bool => ∏ _u : U, ((1 : ℝ) / 2)) _).symm
      rw [hPullU, hAvgU, one_mul]
      have hZeq : Z = insert v₀ (Z.erase v₀) := (Finset.insert_erase hv₀).symm
      conv_lhs => rw [hZeq, sumOn_insert (Finset.notMem_erase v₀ Z)]
      have hIn : ∀ b : Bool,
          sumOn (Z.erase v₀) (fun s : V → Bool =>
            (∏ _v ∈ Q, ((1 : ℝ) / 2)) * (if s v₀ = b₀ then (1 : ℝ) else 0))
            (Function.update bV v₀ b) =
          ((2 : ℝ) ^ (Z.card - 1)) * (((1 : ℝ) / 2) ^ Q.card * (if b = b₀ then (1 : ℝ) else 0)) := by
        intro b
        have hC : ∀ s : V → Bool,
            (∀ z ∈ Finset.univ \ Z.erase v₀, s z = Function.update bV v₀ b z) →
            (∏ _v ∈ Q, ((1 : ℝ) / 2)) * (if s v₀ = b₀ then (1 : ℝ) else 0) =
            ((1 : ℝ) / 2) ^ Q.card * (if b = b₀ then (1 : ℝ) else 0) := by
          intro s hs
          have hsv : s v₀ = b := by
            have h1 := hs v₀ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₀, Finset.notMem_erase v₀ Z⟩)
            rwa [Function.update_self] at h1
          rw [Finset.prod_const, hsv]
        rw [sumOn_congr hC, sumOn_const]
        have hP : (∏ _v ∈ Z.erase v₀, Fintype.card Bool) = 2 ^ (Z.card - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem hv₀]; simp
        rw [hP, Nat.cast_pow, Nat.cast_ofNat]
      simp_rw [hIn, ← Finset.mul_sum]
      have hSumB : (∑ b : Bool, if b = b₀ then (1 : ℝ) else 0) = 1 := by
        cases b₀ <;> simp
      rw [hSumB, mul_one, hCardQ, pow_add]
      have hZpos : 1 ≤ Z.card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
      have hZsp : (2 : ℝ) ^ (Z.card - 1) * ((1 : ℝ) / 2) ^ Z.card = (1 : ℝ) / 2 := by
        have h1 : Z.card = (Z.card - 1) + 1 := (Nat.sub_add_cancel hZpos).symm
        conv_lhs => rw [h1, pow_add, pow_one]
        have h2 : (2 : ℝ) ^ (Z.card - 1) * ((1 : ℝ) / 2) ^ (Z.card - 1) = 1 := by
          rw [← mul_pow]; norm_num
        calc (2 : ℝ) ^ (Z.card - 1) * (((1 : ℝ) / 2) ^ (Z.card - 1) * ((1 : ℝ) / 2))
            = ((2 : ℝ) ^ (Z.card - 1) * ((1 : ℝ) / 2) ^ (Z.card - 1)) * ((1 : ℝ) / 2) := by ring
          _ = (1 : ℝ) / 2 := by rw [h2, one_mul]
      calc (2 : ℝ) ^ (Z.card - 1) * (((1 : ℝ) / 2) ^ Z.card * ((1 : ℝ) / 2) ^ (Q \ Z).card)
          = ((2 : ℝ) ^ (Z.card - 1) * ((1 : ℝ) / 2) ^ Z.card) * ((1 : ℝ) / 2) ^ (Q \ Z).card := by ring
        _ = ((1 : ℝ) / 2) ^ (Q \ Z).card * ((1 : ℝ) / 2) := by rw [hZsp]; ring
    | inr u =>
      dsimp only
      have hS : ∀ l : U → Bool,
          sumOn Z (fun _s : V → Bool =>
            (∏ _v ∈ Q, ((1 : ℝ) / 2)) * (if l u = b₀ then (1 : ℝ) else 0)) bV =
          ((1 : ℝ) / 2) ^ (Q \ Z).card * (if l u = b₀ then (1 : ℝ) else 0) := by
        intro l
        rw [sumOn_const, Finset.prod_const, Finset.prod_const, hCardQ, pow_add]
        simp only [Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
        calc (2 : ℝ) ^ Z.card * (((1 : ℝ) / 2) ^ Z.card * ((1 : ℝ) / 2) ^ (Q \ Z).card *
              (if l u = b₀ then (1 : ℝ) else 0))
            = ((2 : ℝ) ^ Z.card * ((1 : ℝ) / 2) ^ Z.card) *
              (((1 : ℝ) / 2) ^ (Q \ Z).card * (if l u = b₀ then (1 : ℝ) else 0)) := by ring
          _ = ((1 : ℝ) / 2) ^ (Q \ Z).card * (if l u = b₀ then (1 : ℝ) else 0) := by rw [hCanZ, one_mul]
      simp_rw [hS]
      have hPull : ∀ l : U → Bool,
          (∏ _u : U, ((1 : ℝ) / 2)) * (((1 : ℝ) / 2) ^ (Q \ Z).card * (if l u = b₀ then (1 : ℝ) else 0)) =
          ((1 : ℝ) / 2) ^ (Q \ Z).card *
            ∏ u' : U, ((1 : ℝ) / 2) * (if u' = u then (if l u' = b₀ then (1 : ℝ) else 0) else 1) := by
        intro l
        have hP1 : (∏ u' : U, if u' = u then (if l u' = b₀ then (1 : ℝ) else 0) else 1) =
            if l u = b₀ then (1 : ℝ) else 0 := by
          rw [Finset.prod_eq_single u]
          · exact ite_eq_left rfl
          · intro u' _ hne; exact ite_eq_right hne
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [Finset.prod_mul_distrib, hP1]; ring
      simp_rw [hPull, ← Finset.mul_sum]
      congr 1
      rw [← Fintype.prod_sum (fun (u' : U) (b : Bool) =>
        ((1 : ℝ) / 2) * (if u' = u then (if b = b₀ then (1 : ℝ) else 0) else 1))]
      rw [Finset.prod_eq_single u]
      · simp only [ite_true]
        rw [← Finset.mul_sum]
        have hB : (∑ b : Bool, if b = b₀ then (1 : ℝ) else 0) = 1 := by
          cases b₀ <;> simp
        rw [hB, mul_one]
      · intro u' _ hne
        simp_rw [ite_eq_right hne, mul_one]; rw [Fintype.sum_bool]; norm_num
      · intro h; exact absurd (Finset.mem_univ _) h
  -- Now apply `hDelta` and factor across `i : ι`!
  have hStep1 : ∀ (l : U → ι → Bool) (s : V → ι → Bool),
      (∏ _v ∈ Q, ∏ _i : ι, ((1 : ℝ) / 2)) *
        F (fun i => match src i with | .inl v => s v.1 i | .inr u => l u i) =
      ∑ y₀ : ι → Bool, F y₀ *
        ∏ i : ι, ((∏ _v ∈ Q, ((1 : ℝ) / 2)) *
          (if (match src i with | .inl v => s v.1 i | .inr u => l u i) = y₀ i then (1 : ℝ) else 0)) := by
    intro l s
    conv_lhs => rw [hDelta]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y₀ _ => ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_comm]
    ring
  simp_rw [hStep1]
  have hSwapS : ∀ (l : U → ι → Bool),
      sumOn Z (fun s : V → ι → Bool =>
        ∑ y₀ : ι → Bool, F y₀ *
          ∏ i : ι, ((∏ _v ∈ Q, ((1 : ℝ) / 2)) *
            (if (match src i with | .inl v => s v.1 i | .inr u => l u i) = y₀ i then (1 : ℝ) else 0))) base =
      ∑ y₀ : ι → Bool, F y₀ *
        ∏ i : ι, sumOn Z (fun s : V → Bool =>
          (∏ _v ∈ Q, ((1 : ℝ) / 2)) *
            (if (match src i with | .inl v => s v.1 | .inr u => l u i) = y₀ i then (1 : ℝ) else 0))
          (fun v => base v i) := by
    intro l
    have hL : sumOn Z (fun s : V → ι → Bool => ∑ y₀ : ι → Bool, F y₀ *
        ∏ i : ι, ((∏ _v ∈ Q, ((1 : ℝ) / 2)) *
          (if (match src i with | .inl v => s v.1 i | .inr u => l u i) = y₀ i then (1 : ℝ) else 0))) base =
        ∑ y₀ : ι → Bool, sumOn Z (fun s : V → ι → Bool => F y₀ *
          ∏ i : ι, ((∏ _v ∈ Q, ((1 : ℝ) / 2)) *
            (if (match src i with | .inl v => s v.1 i | .inr u => l u i) = y₀ i then (1 : ℝ) else 0))) base := by
      unfold sumOn; rw [Finset.sum_comm]
    rw [hL]
    refine Finset.sum_congr rfl (fun y₀ _ => ?_)
    rw [sumOn_mul_const_left (fun _ _ => rfl),
        sumOn_fun_prod Z (fun i si => (∏ _v ∈ Q, ((1 : ℝ) / 2)) *
          (if (match src i with | .inl v => si v.1 | .inr u => l u i) = y₀ i then (1 : ℝ) else 0)) base]
  simp_rw [hSwapS, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y₀ _ => ?_)
  have hPullL : ∀ l : U → ι → Bool,
      (∏ _u : U, ∏ _i : ι, ((1 : ℝ) / 2)) *
        (F y₀ * ∏ i : ι, sumOn Z (fun s : V → Bool =>
          (∏ _v ∈ Q, ((1 : ℝ) / 2)) *
            (if (match src i with | .inl v => s v.1 | .inr u => l u i) = y₀ i then (1 : ℝ) else 0))
          (fun v => base v i)) =
      F y₀ * ∏ i : ι, ((∏ _u : U, ((1 : ℝ) / 2)) * sumOn Z (fun s : V → Bool =>
        (∏ _v ∈ Q, ((1 : ℝ) / 2)) *
          (if (match src i with | .inl v => s v.1 | .inr u => l u i) = y₀ i then (1 : ℝ) else 0))
        (fun v => base v i)) := by
    intro l
    rw [Finset.prod_mul_distrib, Finset.prod_comm]; ring
  simp_rw [hPullL, ← Finset.mul_sum]
  let eUL : (U → ι → Bool) ≃ (ι → U → Bool) := Equiv.piComm (fun _ _ => Bool)
  have hEqE := Fintype.sum_equiv eUL
    (fun l : U → ι → Bool =>
      ∏ i : ι, ((∏ _u : U, ((1 : ℝ) / 2)) * sumOn Z (fun s : V → Bool =>
        (∏ _v ∈ Q, ((1 : ℝ) / 2)) *
          (if (match src i with | .inl v => s v.1 | .inr u => l u i) = y₀ i then (1 : ℝ) else 0))
        (fun v => base v i)))
    (fun l' : ι → U → Bool =>
      ∏ i : ι, ((∏ _u : U, ((1 : ℝ) / 2)) * sumOn Z (fun s : V → Bool =>
        (∏ _v ∈ Q, ((1 : ℝ) / 2)) *
          (if (match src i with | .inl v => s v.1 | .inr u => l' i u) = y₀ i then (1 : ℝ) else 0))
        (fun v => base v i)))
    (fun _ => rfl)
  rw [hEqE]
  rw [← Fintype.prod_sum (fun (i : ι) (li : U → Bool) =>
    (∏ _u : U, ((1 : ℝ) / 2)) * sumOn Z (fun s : V → Bool =>
      (∏ _v ∈ Q, ((1 : ℝ) / 2)) *
        (if (match src i with | .inl v => s v.1 | .inr u => li u) = y₀ i then (1 : ℝ) else 0))
      (fun v => base v i))]
  simp_rw [hOneCoord, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  ring

/-- Helper: collapsing `∏ v ∈ S, gadMult g v s l` when `gA g ⊆ S`. -/
private lemma prod_gadMult_eq (g : RejPair G 𝒟 X_T Y_T) {S : Finset V} (hAS : gA g ⊆ S)
    (s : V → GadObs g) (l : U → GadLat g) :
    (∏ v ∈ S, gadMult g v s l) =
    (∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ (fun z => (s z).2.2.1) (fun u => (l u).2)) / gCompC g κ)) *
    (∏ d ∈ (gU g).filter (gIsTerm g), if (s d).1 = true then (1 : ℝ) else 0) := by
  unfold gadMult
  rw [Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := S) (g := gAncVert g)
      (fun κ _ => hAS (gAncVert_mem_A g κ))]
  · rw [← Finset.prod_fiberwise_of_maps_to (s := (gU g).filter (gIsTerm g)) (t := S) (g := gRouteDest g)
      (fun d hd => by
        obtain ⟨hdU, hdTerm⟩ := Finset.mem_filter.mp hd
        dsimp only [gRouteDest]
        rw [dite_eq_left hdU]
        cases hR : gRouteW g ⟨d, hdU⟩ with
        | gate t ht _ => exact hAS ht
        | routed _ _ _ _ _ =>
          exfalso; unfold gIsTerm at hdTerm; rw [dite_eq_left hdU, hR] at hdTerm; exact hdTerm)]
    refine Finset.prod_congr rfl (fun v _ => Finset.prod_congr ?_ (fun _ _ => rfl))
    ext d; simp [Finset.mem_filter, and_assoc]

/-- Step 1 of `gadFactor_zero_self`: collapsing all relay wire chains `s_wr` into `gRho g d`. -/
private lemma gadFactor_wire_step (g : RejPair G 𝒟 X_T Y_T)
    (s_mk : V → Bool) (s_fk : V → GEdge g → Bool) (s_va : V → GComp g → Bool)
    (l_fk : U → GEdge g → Bool) (l_va : U → GComp g → Bool)
    (baseWr : V → GWire g → Bool) :
    let Q := gQ g
    let Z := Q \ gJ0 g
    sumOn Z (fun s_wr : V → GWire g → Bool =>
      (∏ w : GWire g, ∏ v ∈ Q, wireRowAt
        (gWireSrcBit g w s_mk s_fk s_va l_fk l_va) (gWireMids g w) v (fun z => s_wr z w)) *
      (∏ d ∈ gU g,
        ((1 : ℝ) + ((1 : ℝ) / 2) * sgn (s_mk d) *
          ∏ w ∈ gWiresTo g d, sgn (wireEndBit
            (gWireSrcBit g w s_mk s_fk s_va l_fk l_va) (gWireMids g w) (fun z => s_wr z w))) / 2))
      baseWr =
    (((1 : ℝ) / 2) ^ (Q \ Z).card) ^ Fintype.card (GWire g) *
      ∏ d ∈ gU g,
        ((1 : ℝ) + gRho g d * sgn (s_mk d) *
          ∏ w ∈ gWiresTo g d, sgn (gWireSrcBit g w s_mk s_fk s_va l_fk l_va)) / 2 := by
  intro Q Z
  have hZQ : Z ⊆ Q := Finset.sdiff_subset
  let ePart : GWire g ≃ Σ d : ↥(gU g), ↥(gWiresTo g d.1) :=
    { toFun := fun w => ⟨⟨gWireDest g w, gWireDest_mem_gU g w⟩, ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, rfl⟩⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨d, w⟩ => by
        rcases d with ⟨dv, hdv⟩
        rcases w with ⟨wv, hwv⟩
        have hd : gWireDest g wv = dv := (Finset.mem_filter.mp hwv).2
        refine Sigma.ext (Subtype.ext hd) ?_
        subst hd; rfl }
  let eFun : (GWire g → Bool) ≃ (∀ d : ↥(gU g), ↥(gWiresTo g d.1) → Bool) :=
    { toFun := fun f d w => f w.1
      invFun := fun f w => f ⟨gWireDest g w, gWireDest_mem_gU g w⟩
        ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, rfl⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun f => by
        funext d w
        have hd : gWireDest g w.1 = d.1 := (Finset.mem_filter.mp w.2).2
        have hSub : (⟨gWireDest g w.1, gWireDest_mem_gU g w.1⟩ : ↥(gU g)) = d := Subtype.ext hd
        have hApp : ∀ (d₁ d₂ : ↥(gU g)) (w₁ : ↥(gWiresTo g d₁.1)) (w₂ : ↥(gWiresTo g d₂.1)),
            d₁ = d₂ → w₁.1 = w₂.1 → f d₁ w₁ = f d₂ w₂ := by
          intro d₁ d₂ w₁ w₂ h1 h2; subst h1; cases Subtype.ext h2; rfl
        exact hApp _ _ _ _ hSub rfl }
  have hTrans : ∀ (S : Finset V) (b0 : V → GWire g → Bool)
      (f : (V → ∀ d : ↥(gU g), ↥(gWiresTo g d.1) → Bool) → ℝ),
      sumOn S (fun s_wr : V → GWire g → Bool => f (fun v => eFun (s_wr v))) b0 =
      sumOn S f (fun v => eFun (b0 v)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro b0 f; simp [sumOn_empty]
    | @insert x s' hxs ih =>
      intro b0 f
      rw [sumOn_insert hxs, sumOn_insert hxs]
      refine Fintype.sum_equiv eFun _ _ (fun a => ?_)
      have hEq := ih (Function.update b0 x a) f
      have h2 : (fun v => eFun (Function.update b0 x a v)) =
          Function.update (fun v => eFun (b0 v)) x (eFun a) := by
        funext v; by_cases h : v = x <;> simp [h]
      rwa [h2] at hEq
  have hRewrProd : ∀ s_wr : V → GWire g → Bool,
      (∏ w : GWire g, ∏ v ∈ Q, wireRowAt
        (gWireSrcBit g w s_mk s_fk s_va l_fk l_va) (gWireMids g w) v (fun z => s_wr z w)) *
      (∏ d ∈ gU g,
        ((1 : ℝ) + ((1 : ℝ) / 2) * sgn (s_mk d) *
          ∏ w ∈ gWiresTo g d, sgn (wireEndBit
            (gWireSrcBit g w s_mk s_fk s_va l_fk l_va) (gWireMids g w) (fun z => s_wr z w))) / 2) =
      ∏ d : ↥(gU g),
        ((∏ w : ↥(gWiresTo g d.1), ∏ v ∈ Q, wireRowAt
          (gWireSrcBit g w.1 s_mk s_fk s_va l_fk l_va) (gWireMids g w.1) v (fun z => eFun (s_wr z) d w)) *
         (((1 : ℝ) / 2) + (((1 : ℝ) / 4) * sgn (s_mk d.1)) *
          ∏ w : ↥(gWiresTo g d.1), sgn (wireEndBit
            (gWireSrcBit g w.1 s_mk s_fk s_va l_fk l_va) (gWireMids g w.1) (fun z => eFun (s_wr z) d w)))) := by
    intro s_wr
    have hWsplit : (∏ w : GWire g, ∏ v ∈ Q, wireRowAt
          (gWireSrcBit g w s_mk s_fk s_va l_fk l_va) (gWireMids g w) v (fun z => s_wr z w)) =
        ∏ d : ↥(gU g), ∏ w : ↥(gWiresTo g d.1), ∏ v ∈ Q, wireRowAt
          (gWireSrcBit g w.1 s_mk s_fk s_va l_fk l_va) (gWireMids g w.1) v (fun z => eFun (s_wr z) d w) := by
      refine (Fintype.prod_equiv ePart
        (fun w => ∏ v ∈ Q, wireRowAt (gWireSrcBit g w s_mk s_fk s_va l_fk l_va) (gWireMids g w) v (fun z => s_wr z w))
        (fun p => ∏ v ∈ Q, wireRowAt (gWireSrcBit g p.2.1 s_mk s_fk s_va l_fk l_va) (gWireMids g p.2.1) v (fun z => eFun (s_wr z) p.1 p.2))
        (fun _ => rfl)).trans (Fintype.prod_sigma _)
    rw [← Finset.prod_coe_sort (gU g), hWsplit, Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl (fun d _ => ?_)
    rw [← Finset.prod_coe_sort (gWiresTo g d.1)]
    simp only [eFun, Equiv.coe_fn_mk]
    ring
  rw [sumOn_congr (fun s_wr _ => hRewrProd s_wr),
      hTrans Z baseWr (fun s' => ∏ d : ↥(gU g),
        (∏ w : ↥(gWiresTo g d.1), ∏ v ∈ Q, wireRowAt
          (gWireSrcBit g w.1 s_mk s_fk s_va l_fk l_va) (gWireMids g w.1) v (fun z => s' z d w)) *
        (((1 : ℝ) / 2) + (((1 : ℝ) / 4) * sgn (s_mk d.1)) *
          ∏ w : ↥(gWiresTo g d.1), sgn (wireEndBit
            (gWireSrcBit g w.1 s_mk s_fk s_va l_fk l_va) (gWireMids g w.1) (fun z => s' z d w)))),
      sumOn_dep_fun_prod Z (fun (d : ↥(gU g)) (sd : V → ↥(gWiresTo g d.1) → Bool) =>
        (∏ w : ↥(gWiresTo g d.1), ∏ v ∈ Q, wireRowAt
          (gWireSrcBit g w.1 s_mk s_fk s_va l_fk l_va) (gWireMids g w.1) v (fun z => sd z w)) *
        (((1 : ℝ) / 2) + (((1 : ℝ) / 4) * sgn (s_mk d.1)) *
          ∏ w : ↥(gWiresTo g d.1), sgn (wireEndBit
            (gWireSrcBit g w.1 s_mk s_fk s_va l_fk l_va) (gWireMids g w.1) (fun z => sd z w))))
        (fun v => eFun (baseWr v))]
  have hEachD : ∀ d : ↥(gU g),
      sumOn Z (fun sd : V → ↥(gWiresTo g d.1) → Bool =>
        (∏ w : ↥(gWiresTo g d.1), ∏ v ∈ Q, wireRowAt
          (gWireSrcBit g w.1 s_mk s_fk s_va l_fk l_va) (gWireMids g w.1) v (fun z => sd z w)) *
        (((1 : ℝ) / 2) + (((1 : ℝ) / 4) * sgn (s_mk d.1)) *
          ∏ w : ↥(gWiresTo g d.1), sgn (wireEndBit
            (gWireSrcBit g w.1 s_mk s_fk s_va l_fk l_va) (gWireMids g w.1) (fun z => sd z w))))
        (fun v => eFun (baseWr v) d) =
      (((1 : ℝ) / 2) ^ (Q \ Z).card) ^ (gWiresTo g d.1).card *
        (((1 : ℝ) + gRho g d.1 * sgn (s_mk d.1) *
          ∏ w ∈ gWiresTo g d.1, sgn (gWireSrcBit g w s_mk s_fk s_va l_fk l_va)) / 2) := by
    intro d
    have hM := sum_wires_mark hZQ
      (fun w : ↥(gWiresTo g d.1) => gWireSrcBit g w.1 s_mk s_fk s_va l_fk l_va)
      (fun w : ↥(gWiresTo g d.1) => gWireMids g w.1)
      (fun w => gWireMids_nodup g w.1)
      (fun w v hv => gNA_sub_QJ g (gWireMids_sub_NA g w.1 v hv))
      Finset.univ ((1 : ℝ) / 2) (((1 : ℝ) / 4) * sgn (s_mk d.1)) (fun v => eFun (baseWr v) d)
    simp only [Finset.compl_univ, Finset.prod_empty, one_mul, Finset.card_univ, Fintype.card_coe] at hM
    rw [hM]
    congr 1
    unfold gRho
    rw [← Finset.prod_coe_sort (gWiresTo g d.1), ← Finset.prod_coe_sort (gWiresTo g d.1)]
    ring
  simp_rw [hEachD, Finset.prod_mul_distrib, ← Finset.prod_coe_sort (gU g)]
  congr 1
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  have h1 := Fintype.card_congr ePart
  rw [Fintype.card_sigma] at h1
  rw [h1]
  exact Finset.sum_congr rfl (fun d _ => (Fintype.card_coe (gWiresTo g d.1)).symm)

/-- Step 2 of `gadFactor_zero_self`: averaging all clean-fork edge signs `(l_fk, s_fk)` via
`sum_fair_choice_prod` and `connected_sign_avg`. -/
private lemma gadFactor_fork_step (g : RejPair G 𝒟 X_T Y_T)
    (s_mk : V → Bool) (s_va : V → GComp g → Bool) (l_va : U → GComp g → Bool)
    (baseFk : V → GEdge g → Bool) :
    let Q := gQ g
    let Z := Q \ gJ0 g
    let Pval : GComp g → ℝ := fun κ =>
      ∏ d ∈ κ.1, (sgn (s_mk d) *
        ∏ p ∈ (gU g).filter (fun p => ¬ gIsTerm g p ∧ gRouteDest g p = d), sgn (s_mk p))
    (∑ l_fk : U → GEdge g → Bool, (∏ _u : U, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
      sumOn Z (fun s_fk =>
        (∏ _v ∈ Q, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
        ∏ d ∈ gU g,
          ((1 : ℝ) + gRho g d * sgn (s_mk d) *
            ∏ w ∈ gWiresTo g d, sgn (gWireSrcBit g w s_mk s_fk s_va l_fk l_va)) / 2)
        baseFk) =
    (((1 : ℝ) / 2) ^ (Q \ Z).card) ^ Fintype.card (GEdge g) *
    ((1 : ℝ) / 2) ^ (gU g).card *
    ∏ κ : GComp g, (1 + gCompC g κ * sgn (gAncSrcBit g κ s_va l_va) * Pval κ) := by
  intro Q Z Pval
  have hZQ : Z ⊆ Q := Finset.sdiff_subset
  let fkSrc : GEdge g → Sum { v : V // v ∈ Z } U := fun e =>
    match gForkW g e with
    | .vertex w hw _ _ _ _ _ _ => Sum.inl ⟨w, gNA_sub_QJ g hw⟩
    | .latent u _ _ _ _ _ _ => Sum.inr u
  let F_edge (y : GEdge g → Bool) : ℝ :=
    ∏ d ∈ gU g,
      ((1 : ℝ) + gRho g d * sgn (s_mk d) *
        (∏ e : GEdge g, if e.1.1 = d ∨ e.1.2 = d then sgn (y e) else 1) *
        (∏ κ : GComp g, if gWireDest g (.inr (.inl κ)) = d then sgn (gAncSrcBit g κ s_va l_va) else 1) *
        (∏ p ∈ (gU g).filter (fun p => ¬ gIsTerm g p ∧ gRouteDest g p = d), sgn (s_mk p))) / 2
  have hFmatch : ∀ (l_fk : U → GEdge g → Bool) (s_fk : V → GEdge g → Bool),
      (∏ d ∈ gU g,
        ((1 : ℝ) + gRho g d * sgn (s_mk d) *
          ∏ w ∈ gWiresTo g d, sgn (gWireSrcBit g w s_mk s_fk s_va l_fk l_va)) / 2) =
      F_edge (fun e => match fkSrc e with | .inl v => s_fk v.1 e | .inr u => l_fk u e) := by
    intro l_fk s_fk
    refine Finset.prod_congr rfl (fun d _ => ?_)
    congr 1; congr 1
    have hW3 : (∏ w ∈ gWiresTo g d, sgn (gWireSrcBit g w s_mk s_fk s_va l_fk l_va)) =
        (∏ e : GEdge g, if e.1.1 = d ∨ e.1.2 = d then
          sgn (match fkSrc e with | .inl v => s_fk v.1 e | .inr u => l_fk u e) else 1) *
        (∏ κ : GComp g, if gWireDest g (.inr (.inl κ)) = d then sgn (gAncSrcBit g κ s_va l_va) else 1) *
        (∏ p ∈ (gU g).filter (fun p => ¬ gIsTerm g p ∧ gRouteDest g p = d), sgn (s_mk p)) := by
      rw [gWiresTo, Finset.prod_filter, Fintype.prod_sum_type, Fintype.prod_sum_type, ← mul_assoc]
      congr 1
      · congr 1
        rw [← Finset.univ_product_univ, Finset.prod_product]
        refine Finset.prod_congr rfl (fun e _ => ?_)
        rw [Fintype.prod_bool]
        have hne : e.1.1 ≠ e.1.2 := (Finset.mem_filter.mp e.2).2.2.2.2.1
        have hSrcEq : gForkSrcBit g e s_fk l_fk =
            (match fkSrc e with | .inl v => s_fk v.1 e | .inr u => l_fk u e) := by
          dsimp only [gForkSrcBit, fkSrc]; cases gForkW g e <;> rfl
        dsimp only [gWireDest, gWireSrcBit]
        rw [hSrcEq]
        by_cases h1 : e.1.1 = d
        · have h2 : e.1.2 ≠ d := fun h => hne (h1.trans h.symm)
          simp [h1, h2]
        · by_cases h2 : e.1.2 = d <;> simp [h1, h2]
      · rw [← Finset.prod_filter]
        refine Finset.prod_bij
          (fun q _ => q.1)
          (fun q hq => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp q.2).1,
            (Finset.mem_filter.mp q.2).2, (Finset.mem_filter.mp hq).2⟩)
          (fun q₁ _ q₂ _ h => Subtype.ext h)
          (fun p hp => ⟨⟨p, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2⟩, rfl⟩)
          (fun _ _ => rfl)
    rw [hW3]; ring
  simp_rw [hFmatch]
  rw [sum_fair_choice_prod hZQ fkSrc F_edge baseFk, mul_assoc]
  congr 1
  have hEdgeComp : ∀ e : GEdge g,
      cleanForkCompOf G (gN g) (gA g) (gU g) e.1.1 = cleanForkCompOf G (gN g) (gA g) (gU g) e.1.2 := by
    intro e
    have hadj := (Finset.mem_filter.mp e.2).2.2
    exact (cleanForkCompOf_eq_of_mem (Finset.mem_filter.mpr
      ⟨hadj.2.1, hadj.1, Relation.ReflTransGen.single hadj⟩)).symm
  let edgeComp (e : GEdge g) : GComp g :=
    ⟨cleanForkCompOf G (gN g) (gA g) (gU g) e.1.1,
      Finset.mem_image.mpr ⟨e.1.1, (Finset.mem_filter.mp e.2).2.2.1, rfl⟩⟩
  let compEdges (κ : GComp g) : Finset (GEdge g) := Finset.univ.filter (fun e => edgeComp e = κ)
  let eE : GEdge g ≃ Σ κ : GComp g, ↥(compEdges κ) :=
    { toFun := fun e => ⟨edgeComp e, ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨κ, e⟩ => by
        rcases e with ⟨ev, hev⟩
        have he : edgeComp ev = κ := (Finset.mem_filter.mp hev).2
        refine Sigma.ext he ?_
        subst he; rfl }
  let eYE : (GEdge g → Bool) ≃ (∀ κ : GComp g, ↥(compEdges κ) → Bool) :=
    { toFun := fun y κ e => y e.1
      invFun := fun y e => y (edgeComp e) ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun y => by
        funext κ e
        have he : edgeComp e.1 = κ := (Finset.mem_filter.mp e.2).2
        have hApp : ∀ (κ₁ κ₂ : GComp g) (e₁ : ↥(compEdges κ₁)) (e₂ : ↥(compEdges κ₂)),
            κ₁ = κ₂ → e₁.1 = e₂.1 → y κ₁ e₁ = y κ₂ e₂ := by
          intro κ₁ κ₂ e₁ e₂ h1 h2; subst h1; cases Subtype.ext h2; rfl
        exact hApp _ _ _ _ he rfl }
  have hF_split : ∀ y : GEdge g → Bool,
      F_edge y = ((1 : ℝ) / 2) ^ (gU g).card *
        ∏ κ : GComp g, ∏ d ∈ κ.1,
          (1 + (gRho g d * sgn (s_mk d) *
            (if gWireDest g (.inr (.inl κ)) = d then sgn (gAncSrcBit g κ s_va l_va) else 1) *
            (∏ p ∈ (gU g).filter (fun p => ¬ gIsTerm g p ∧ gRouteDest g p = d), sgn (s_mk p))) *
            ∏ e : ↥(compEdges κ), if e.1.1.1 = d ∨ e.1.1.2 = d then sgn (eYE y κ e) else 1) := by
    intro y
    dsimp only [F_edge]
    have hDiv : (∏ d ∈ gU g, ((1 : ℝ) + gRho g d * sgn (s_mk d) *
          (∏ e : GEdge g, if e.1.1 = d ∨ e.1.2 = d then sgn (y e) else 1) *
          (∏ κ : GComp g, if gWireDest g (.inr (.inl κ)) = d then sgn (gAncSrcBit g κ s_va l_va) else 1) *
          (∏ p ∈ (gU g).filter (fun p => ¬ gIsTerm g p ∧ gRouteDest g p = d), sgn (s_mk p))) / 2) =
        ((1 : ℝ) / 2) ^ (gU g).card *
        ∏ d ∈ gU g, (1 + gRho g d * sgn (s_mk d) *
          (∏ e : GEdge g, if e.1.1 = d ∨ e.1.2 = d then sgn (y e) else 1) *
          (∏ κ : GComp g, if gWireDest g (.inr (.inl κ)) = d then sgn (gAncSrcBit g κ s_va l_va) else 1) *
          (∏ p ∈ (gU g).filter (fun p => ¬ gIsTerm g p ∧ gRouteDest g p = d), sgn (s_mk p))) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun d _ => by ring)
    rw [hDiv]; congr 1
    have hPW : (gComps g : Set (Finset V)).PairwiseDisjoint id := fun κ₁ h1 κ₂ h2 hne =>
      cleanForkComps_pairwise_disjoint G (gN g) (gA g) (gU g) h1 h2 hne
    have hEqU : gU g = (gComps g).biUnion id :=
      (cleanForkComps_biUnion G (gN g) (gA g) (gU g)).symm
    conv_lhs => arg 1; rw [hEqU]
    rw [Finset.prod_biUnion hPW, ← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl (fun κ _ => Finset.prod_congr rfl (fun d hdκ => ?_))
    have hAncOnly : (∏ κ' : GComp g, if gWireDest g (.inr (.inl κ')) = d then sgn (gAncSrcBit g κ' s_va l_va) else 1) =
        if gWireDest g (.inr (.inl κ)) = d then sgn (gAncSrcBit g κ s_va l_va) else 1 := by
      rw [Finset.prod_eq_single κ]
      · intro κ' _ hne
        refine ite_eq_right (fun hEq => ?_)
        have hdκ' : d ∈ κ'.1 := by
          rw [← hEq]; dsimp only [gWireDest]; cases gAncW g κ' with
          | vertex _ _ _ hd' _ _ _ => exact hd'
          | latent _ _ _ _ hd' _ _ _ _ => exact hd'
        exact Finset.disjoint_left.mp
          (cleanForkComps_pairwise_disjoint G (gN g) (gA g) (gU g) κ.2 κ'.2 (fun h => hne (Subtype.ext h.symm)))
          hdκ hdκ'
      · intro h; exact absurd (Finset.mem_univ _) h
    have hEdgeOnly : (∏ e : GEdge g, if e.1.1 = d ∨ e.1.2 = d then sgn (y e) else 1) =
        ∏ e : ↥(compEdges κ), if e.1.1.1 = d ∨ e.1.1.2 = d then sgn (eYE y κ e) else 1 := by
      rw [← Finset.prod_subset (Finset.subset_univ (compEdges κ))]
      · exact (Finset.prod_coe_sort (compEdges κ) _).symm
      · intro e _ heNot
        refine ite_eq_right (fun hor => heNot (Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩))
        apply Subtype.ext
        rcases Finset.mem_image.mp κ.2 with ⟨x, _, hxEq⟩
        have hdEq : cleanForkCompOf G (gN g) (gA g) (gU g) d = κ.1 := by
          rw [← hxEq] at hdκ ⊢; exact cleanForkCompOf_eq_of_mem hdκ
        rcases hor with rfl | rfl
        · exact hdEq
        · exact (hEdgeComp e).trans hdEq
    rw [hAncOnly, hEdgeOnly]; ring
  simp_rw [hF_split]
  have hPull : ∀ y : GEdge g → Bool,
      (∏ _e : GEdge g, ((1 : ℝ) / 2)) *
        (((1 : ℝ) / 2) ^ (gU g).card *
          ∏ κ : GComp g, ∏ d ∈ κ.1,
            (1 + (gRho g d * sgn (s_mk d) *
              (if gWireDest g (.inr (.inl κ)) = d then sgn (gAncSrcBit g κ s_va l_va) else 1) *
              (∏ p ∈ (gU g).filter (fun p => ¬ gIsTerm g p ∧ gRouteDest g p = d), sgn (s_mk p))) *
              ∏ e : ↥(compEdges κ), if e.1.1.1 = d ∨ e.1.1.2 = d then sgn (eYE y κ e) else 1)) =
      ((1 : ℝ) / 2) ^ (gU g).card *
        ∏ κ : GComp g, ((∏ _e : ↥(compEdges κ), ((1 : ℝ) / 2)) *
          ∏ d ∈ κ.1,
            (1 + (gRho g d * sgn (s_mk d) *
              (if gWireDest g (.inr (.inl κ)) = d then sgn (gAncSrcBit g κ s_va l_va) else 1) *
              (∏ p ∈ (gU g).filter (fun p => ¬ gIsTerm g p ∧ gRouteDest g p = d), sgn (s_mk p))) *
              ∏ e : ↥(compEdges κ), if e.1.1.1 = d ∨ e.1.1.2 = d then sgn (eYE y κ e) else 1)) := by
    intro y
    rw [Finset.prod_mul_distrib]
    have hHalf : (∏ _e : GEdge g, ((1 : ℝ) / 2)) =
        ∏ κ : GComp g, ∏ _e : ↥(compEdges κ), ((1 : ℝ) / 2) := by
      rw [Fintype.prod_equiv eE _ (fun _ => ((1 : ℝ) / 2)) (fun _ => rfl), Fintype.prod_sigma]
    rw [hHalf]; ring
  simp_rw [hPull, ← Finset.mul_sum]
  congr 1
  rw [Fintype.sum_equiv eYE _ (fun y' : ∀ κ : GComp g, ↥(compEdges κ) → Bool =>
    ∏ κ : GComp g, ((∏ _e : ↥(compEdges κ), ((1 : ℝ) / 2)) *
      ∏ d ∈ κ.1,
        (1 + (gRho g d * sgn (s_mk d) *
          (if gWireDest g (.inr (.inl κ)) = d then sgn (gAncSrcBit g κ s_va l_va) else 1) *
          (∏ p ∈ (gU g).filter (fun p => ¬ gIsTerm g p ∧ gRouteDest g p = d), sgn (s_mk p))) *
          ∏ e : ↥(compEdges κ), if e.1.1.1 = d ∨ e.1.1.2 = d then sgn (y' κ e) else 1))) (fun _ => rfl)]
  rw [← Fintype.prod_sum (fun (κ : GComp g) (yκ : ↥(compEdges κ) → Bool) =>
    (∏ _e : ↥(compEdges κ), ((1 : ℝ) / 2)) *
      ∏ d ∈ κ.1,
        (1 + (gRho g d * sgn (s_mk d) *
          (if gWireDest g (.inr (.inl κ)) = d then sgn (gAncSrcBit g κ s_va l_va) else 1) *
          (∏ p ∈ (gU g).filter (fun p => ¬ gIsTerm g p ∧ gRouteDest g p = d), sgn (s_mk p))) *
          ∏ e : ↥(compEdges κ), if e.1.1.1 = d ∨ e.1.1.2 = d then sgn (yκ e) else 1))]
  refine Finset.prod_congr rfl (fun κ _ => ?_)
  rcases Finset.mem_image.mp κ.2 with ⟨x₀, hx₀U, hx₀Eq⟩
  have hκNe : κ.1.Nonempty := ⟨x₀, hx₀Eq ▸ mem_cleanForkCompOf_self hx₀U⟩
  have hMemE : ∀ e ∈ compEdges κ, e.1.1 ∈ κ.1 ∧ e.1.2 ∈ κ.1 ∧ e.1.1 ≠ e.1.2 := by
    intro e he
    have hEc : (edgeComp e).1 = κ.1 := congrArg Subtype.val (Finset.mem_filter.mp he).2
    have hadj := (Finset.mem_filter.mp e.2).2.2
    refine ⟨hEc ▸ mem_cleanForkCompOf_self hadj.1, ?_, hadj.2.2.1⟩
    rw [← hEc]; dsimp only [edgeComp]; rw [hEdgeComp e]; exact mem_cleanForkCompOf_self hadj.2.1
  have hConnE : ∀ a ∈ κ.1, ∀ b ∈ κ.1, Relation.ReflTransGen
      (fun x y => x ∈ κ.1 ∧ y ∈ κ.1 ∧ ∃ e ∈ compEdges κ,
        (e.1.1 = x ∧ e.1.2 = y) ∨ (e.1.1 = y ∧ e.1.2 = x)) a b := by
    intro a ha b hb
    have hxa : Relation.ReflTransGen (cleanForkAdj G (gN g) (gA g) (gU g)) x₀ a :=
      (Finset.mem_filter.mp (hx₀Eq.symm ▸ ha)).2.2
    have hxb : Relation.ReflTransGen (cleanForkAdj G (gN g) (gA g) (gU g)) x₀ b :=
      (Finset.mem_filter.mp (hx₀Eq.symm ▸ hb)).2.2
    have hab : Relation.ReflTransGen (cleanForkAdj G (gN g) (gA g) (gU g)) a b :=
      (cleanForkAdj_reflTransGen_symm hxa).trans hxb
    have hLift : ∀ z, Relation.ReflTransGen (cleanForkAdj G (gN g) (gA g) (gU g)) a z →
        z ∈ κ.1 ∧ Relation.ReflTransGen
          (fun x y => x ∈ κ.1 ∧ y ∈ κ.1 ∧ ∃ e ∈ compEdges κ,
            (e.1.1 = x ∧ e.1.2 = y) ∨ (e.1.1 = y ∧ e.1.2 = x)) a z := by
      intro z hp
      induction hp with
      | refl => exact ⟨ha, Relation.ReflTransGen.refl⟩
      | @tail p q _ hpq ih =>
        have hqκ : q ∈ κ.1 := by
          rw [← hx₀Eq] at ih ⊢
          exact Finset.mem_filter.mpr ⟨hpq.2.1, hx₀U,
            Relation.ReflTransGen.tail (Finset.mem_filter.mp ih.1).2.2 hpq⟩
        refine ⟨hqκ, Relation.ReflTransGen.tail ih.2 ⟨ih.1, hqκ, ?_⟩⟩
        have hne_ord : (ordV V p).1 ≠ (ordV V q).1 := fun h =>
          hpq.2.2.1 ((ordV V).injective (Fin.ext h))
        rcases Nat.lt_or_gt_of_ne hne_ord with hlt | hgt
        · let e : GEdge g := ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hpq⟩⟩
          have heC : e ∈ compEdges κ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (by
            rw [← hx₀Eq]; exact cleanForkCompOf_eq_of_mem (hx₀Eq.symm ▸ ih.1))⟩
          exact ⟨e, heC, Or.inl ⟨rfl, rfl⟩⟩
        · let e : GEdge g := ⟨(q, p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, cleanForkAdj_symm hpq⟩⟩
          have heC : e ∈ compEdges κ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (by
            rw [← hx₀Eq]; exact cleanForkCompOf_eq_of_mem (hx₀Eq.symm ▸ hqκ))⟩
          exact ⟨e, heC, Or.inr ⟨rfl, rfl⟩⟩
    exact (hLift b hab).2
  rw [connected_sign_avg κ.1 hκNe (compEdges κ) (fun e => e.1.1) (fun e => e.1.2) hMemE hConnE]
  congr 1
  simp only [Finset.prod_mul_distrib]
  have hOneAnc : (∏ d ∈ κ.1, if gWireDest g (.inr (.inl κ)) = d then sgn (gAncSrcBit g κ s_va l_va) else 1) =
      sgn (gAncSrcBit g κ s_va l_va) := by
    have hdMem : gWireDest g (.inr (.inl κ)) ∈ κ.1 := by
      dsimp only [gWireDest]; cases gAncW g κ with
      | vertex _ _ _ hd _ _ _ => exact hd
      | latent _ _ _ _ hd _ _ _ _ => exact hd
    rw [Finset.prod_eq_single (gWireDest g (.inr (.inl κ)))]
    · exact ite_eq_left rfl
    · intro d _ hne; exact ite_eq_right hne.symm
    · intro h; exact absurd hdMem h
  rw [hOneAnc]; dsimp only [gCompC, Pval]; rw [Finset.prod_mul_distrib]; ring

/-- Step 3 of `gadFactor_zero_self`: averaging all anchor signs `(l_va, s_va)` against their
component multipliers! -/
private lemma gadFactor_anchor_step (g : RejPair G 𝒟 X_T Y_T)
    (Pval : GComp g → ℝ) (baseVa : V → GComp g → Bool) :
    let Q := gQ g
    let Z := Q \ gJ0 g
    (∑ l_va : U → GComp g → Bool, (∏ _u : U, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
      sumOn Z (fun s_va =>
        (∏ _v ∈ Q, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
        ((∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ s_va l_va) / gCompC g κ)) *
         (∏ κ : GComp g, (1 + gCompC g κ * sgn (gAncSrcBit g κ s_va l_va) * Pval κ))))
        baseVa) =
    (((1 : ℝ) / 2) ^ (Q \ Z).card) ^ Fintype.card (GComp g) *
      ∏ κ : GComp g, (1 + gSigma g κ * Pval κ) := by
  intro Q Z
  have hZQ : Z ⊆ Q := Finset.sdiff_subset
  let vaSrc : GComp g → Sum { v : V // v ∈ Z } U := fun κ =>
    match gAncW g κ with
    | .vertex a ha _ _ _ _ _ => Sum.inl ⟨a, gAC_sub_QJ g ha⟩
    | .latent u _ _ _ _ _ _ _ _ => Sum.inr u
  have hRe : ∀ l_va : U → GComp g → Bool,
      sumOn Z (fun s_va =>
        (∏ _v ∈ Q, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
        ((∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ s_va l_va) / gCompC g κ)) *
         (∏ κ : GComp g, (1 + gCompC g κ * sgn (gAncSrcBit g κ s_va l_va) * Pval κ)))) baseVa =
      sumOn Z (fun s_va : V → GComp g → Bool =>
        (∏ _v ∈ Q, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
        ∏ κ : GComp g,
          (((1 : ℝ) + gSigma g κ * sgn (match vaSrc κ with | .inl v => s_va v.1 κ | .inr u => l_va u κ) / gCompC g κ) *
           ((1 : ℝ) + gCompC g κ * sgn (match vaSrc κ with | .inl v => s_va v.1 κ | .inr u => l_va u κ) * Pval κ))) baseVa := by
    intro l_va
    refine sumOn_congr (fun s_va _ => ?_)
    have hEq : ∀ κ : GComp g, gAncSrcBit g κ s_va l_va =
        (match vaSrc κ with | .inl v => s_va v.1 κ | .inr u => l_va u κ) := by
      intro κ; dsimp only [gAncSrcBit, vaSrc]; cases gAncW g κ <;> rfl
    simp_rw [hEq, Finset.prod_mul_distrib]
  simp_rw [hRe]
  rw [sum_fair_choice_prod hZQ vaSrc (fun y : GComp g → Bool =>
    ∏ κ : GComp g, ((1 + gSigma g κ * sgn (y κ) / gCompC g κ) * (1 + gCompC g κ * sgn (y κ) * Pval κ))) baseVa]
  congr 1
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (κ : GComp g) (b : Bool) =>
    ((1 : ℝ) / 2) * ((1 + gSigma g κ * sgn b / gCompC g κ) * (1 + gCompC g κ * sgn b * Pval κ)))]
  refine Finset.prod_congr rfl (fun κ _ => ?_)
  have : gCompC g κ ≠ 0 := ne_of_gt (gCompC_pos g κ)
  rw [Fintype.sum_bool]; simp only [sgn_true, sgn_false]
  field_simp; ring

set_option maxHeartbeats 600000 in
/-- **Headline 3c (`gadFactor_zero_self`)**: On its own rejected `(premise, A)` pair, gadget `g`
kills the monomial **identically to 0 at every reported assignment `base`**! -/
theorem gadFactor_zero_self (g : RejPair G 𝒟 X_T Y_T) (base : V → GadObs g) :
    gadFactor g (gQ g) (gJ0 g) (gA g) base = 0 := by
  set Q := gQ g
  set J₀ := gJ0 g
  set A := gA g
  set Z := Q \ J₀
  have hAQ : A ⊆ Q := g.2.2.2.1.2.1
  have hUQA : gU g ⊆ Q \ A := gU_sub_Q_sdiff_A g
  unfold gadFactor
  have hRewr : ∀ s : V → GadObs g,
      (∑ l : U → GadLat g,
        (∏ _u : U, (∏ _e : GEdge g, ((1 : ℝ) / 2)) * (∏ _κ : GComp g, ((1 : ℝ) / 2))) *
        (∏ v ∈ Q \ A, gadBaseRow g v s l) *
        (∏ v ∈ A, gadUnif g * gadMult g v s l)) =
      ∑ l_fk : U → GEdge g → Bool, ∑ l_va : U → GComp g → Bool,
        (∏ _u : U, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
        (∏ _u : U, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
        (∏ _v ∈ Q, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
        (∏ _v ∈ Q, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
        (∏ _v ∈ (Q \ A) \ gU g, ((1 : ℝ) / 2)) *
        (∏ _v ∈ A, ((1 : ℝ) / 2)) *
        (∏ d ∈ (gU g).filter (gIsTerm g), if (s d).1 = true then (1 : ℝ) else 0) *
        (∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ (fun z => (s z).2.2.1) l_va) / gCompC g κ)) *
        ((∏ w : GWire g, ∏ v ∈ Q, wireRowAt
          (gWireSrcBit g w (fun z => (s z).1) (fun z => (s z).2.1) (fun z => (s z).2.2.1) l_fk l_va)
          (gWireMids g w) v (fun z => (s z).2.2.2 w)) *
         (∏ d ∈ gU g,
          ((1 : ℝ) + ((1 : ℝ) / 2) * sgn (s d).1 *
            ∏ w ∈ gWiresTo g d, sgn (wireEndBit
              (gWireSrcBit g w (fun z => (s z).1) (fun z => (s z).2.1) (fun z => (s z).2.2.1) l_fk l_va)
              (gWireMids g w) (fun z => (s z).2.2.2 w))) / 2)) := by
    intro s
    let eL : (U → GadLat g) ≃ (U → GEdge g → Bool) × (U → GComp g → Bool) :=
      { toFun := fun l => (fun u => (l u).1, fun u => (l u).2)
        invFun := fun p u => (p.1 u, p.2 u)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hSumL := Fintype.sum_equiv eL
      (fun l : U → GadLat g =>
        (∏ _u : U, (∏ _e : GEdge g, ((1 : ℝ) / 2)) * (∏ _κ : GComp g, ((1 : ℝ) / 2))) *
        (∏ v ∈ Q \ A, gadBaseRow g v s l) *
        (∏ v ∈ A, gadUnif g * gadMult g v s l))
      (fun p =>
        (∏ _u : U, (∏ _e : GEdge g, ((1 : ℝ) / 2)) * (∏ _κ : GComp g, ((1 : ℝ) / 2))) *
        (∏ v ∈ Q \ A, gadBaseRow g v s (eL.symm p)) *
        (∏ v ∈ A, gadUnif g * gadMult g v s (eL.symm p)))
      (fun _ => rfl)
    rw [hSumL]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun l_fk _ => Finset.sum_congr rfl (fun l_va _ => ?_))
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, prod_gadMult_eq g Finset.Subset.rfl]
    have hQA_disj : Disjoint (Q \ A) A := Finset.sdiff_disjoint
    have hQA_union : (Q \ A) ∪ A = Q := Finset.sdiff_union_of_subset hAQ
    have hBase : (∏ v ∈ Q \ A, gadBaseRow g v s (eL.symm (l_fk, l_va))) =
        (∏ v ∈ Q \ A, gMarkRow g v (fun z => (s z).1) (fun z => (s z).2.1) (fun z => (s z).2.2.1)
          (fun z => (s z).2.2.2) l_fk l_va) *
        (∏ _v ∈ Q \ A, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
        (∏ _v ∈ Q \ A, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
        (∏ v ∈ Q \ A, ∏ w : GWire g, wireRowAt
          (gWireSrcBit g w (fun z => (s z).1) (fun z => (s z).2.1) (fun z => (s z).2.2.1) l_fk l_va)
          (gWireMids g w) v (fun z => (s z).2.2.2 w)) := by
      unfold gadBaseRow; simp only [Finset.prod_mul_distrib]; rfl
    have hUnif : (∏ _v ∈ A, gadUnif g) =
        (∏ _v ∈ A, ((1 : ℝ) / 2)) *
        (∏ _v ∈ A, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
        (∏ _v ∈ A, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
        (∏ v ∈ A, ∏ w : GWire g, wireRowAt
          (gWireSrcBit g w (fun z => (s z).1) (fun z => (s z).2.1) (fun z => (s z).2.2.1) l_fk l_va)
          (gWireMids g w) v (fun z => (s z).2.2.2 w)) := by
      unfold gadUnif
      simp only [Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl (fun v hvA => Finset.prod_congr rfl (fun w _ => ?_))
      have hvNotM : v ∉ gWireMids g w := fun h => (Finset.mem_sdiff.mp (gWireMids_sub_NA g w v h)).2 hvA
      exact (wireRowAt_notMem _ hvNotM _).symm
    have hMarkSplit : (∏ v ∈ Q \ A, gMarkRow g v (fun z => (s z).1) (fun z => (s z).2.1)
          (fun z => (s z).2.2.1) (fun z => (s z).2.2.2) l_fk l_va) =
        (∏ _v ∈ (Q \ A) \ gU g, ((1 : ℝ) / 2)) *
        (∏ d ∈ gU g,
          ((1 : ℝ) + ((1 : ℝ) / 2) * sgn (s d).1 *
            ∏ w ∈ gWiresTo g d, sgn (wireEndBit
              (gWireSrcBit g w (fun z => (s z).1) (fun z => (s z).2.1) (fun z => (s z).2.2.1) l_fk l_va)
              (gWireMids g w) (fun z => (s z).2.2.2 w))) / 2) := by
      have hU_eq : Q \ A = ((Q \ A) \ gU g) ∪ gU g := (Finset.sdiff_union_of_subset hUQA).symm
      conv_lhs => rw [hU_eq, Finset.prod_union Finset.sdiff_disjoint]
      congr 1
      · refine Finset.prod_congr rfl (fun v hv => ?_)
        unfold gMarkRow; exact ite_eq_right (Finset.mem_sdiff.mp hv).2
      · refine Finset.prod_congr rfl (fun d hd => ?_)
        unfold gMarkRow; exact ite_eq_left hd
    have hCombFk : (∏ _v ∈ Q \ A, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
        (∏ _v ∈ A, ∏ _e : GEdge g, ((1 : ℝ) / 2)) = ∏ _v ∈ Q, ∏ _e : GEdge g, ((1 : ℝ) / 2) := by
      rw [← Finset.prod_union hQA_disj, hQA_union]
    have hCombVa : (∏ _v ∈ Q \ A, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
        (∏ _v ∈ A, ∏ _κ : GComp g, ((1 : ℝ) / 2)) = ∏ _v ∈ Q, ∏ _κ : GComp g, ((1 : ℝ) / 2) := by
      rw [← Finset.prod_union hQA_disj, hQA_union]
    have hCombWr : (∏ v ∈ Q \ A, ∏ w : GWire g, wireRowAt
          (gWireSrcBit g w (fun z => (s z).1) (fun z => (s z).2.1) (fun z => (s z).2.2.1) l_fk l_va)
          (gWireMids g w) v (fun z => (s z).2.2.2 w)) *
        (∏ v ∈ A, ∏ w : GWire g, wireRowAt
          (gWireSrcBit g w (fun z => (s z).1) (fun z => (s z).2.1) (fun z => (s z).2.2.1) l_fk l_va)
          (gWireMids g w) v (fun z => (s z).2.2.2 w)) =
        ∏ w : GWire g, ∏ v ∈ Q, wireRowAt
          (gWireSrcBit g w (fun z => (s z).1) (fun z => (s z).2.1) (fun z => (s z).2.2.1) l_fk l_va)
          (gWireMids g w) v (fun z => (s z).2.2.2 w) := by
      rw [← Finset.prod_union hQA_disj, hQA_union, Finset.prod_comm]
    rw [hBase, hUnif, hMarkSplit]
    simp only [eL, Equiv.coe_fn_symm_mk]
    calc _ = (∏ _u : U, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
            (∏ _u : U, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
            ((∏ _v ∈ Q \ A, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
              (∏ _v ∈ A, ∏ _e : GEdge g, ((1 : ℝ) / 2))) *
            ((∏ _v ∈ Q \ A, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
              (∏ _v ∈ A, ∏ _κ : GComp g, ((1 : ℝ) / 2))) *
            (∏ _v ∈ (Q \ A) \ gU g, ((1 : ℝ) / 2)) *
            (∏ _v ∈ A, ((1 : ℝ) / 2)) *
            (∏ d ∈ (gU g).filter (gIsTerm g), if (s d).1 = true then (1 : ℝ) else 0) *
            (∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ (fun z => (s z).2.2.1) l_va) / gCompC g κ)) *
            (((∏ v ∈ Q \ A, ∏ w : GWire g, wireRowAt
                (gWireSrcBit g w (fun z => (s z).1) (fun z => (s z).2.1) (fun z => (s z).2.2.1) l_fk l_va)
                (gWireMids g w) v (fun z => (s z).2.2.2 w)) *
              (∏ v ∈ A, ∏ w : GWire g, wireRowAt
                (gWireSrcBit g w (fun z => (s z).1) (fun z => (s z).2.1) (fun z => (s z).2.2.1) l_fk l_va)
                (gWireMids g w) v (fun z => (s z).2.2.2 w))) *
             (∏ d ∈ gU g,
              ((1 : ℝ) + ((1 : ℝ) / 2) * sgn (s d).1 *
                ∏ w ∈ gWiresTo g d, sgn (wireEndBit
                  (gWireSrcBit g w (fun z => (s z).1) (fun z => (s z).2.1) (fun z => (s z).2.2.1) l_fk l_va)
                  (gWireMids g w) (fun z => (s z).2.2.2 w))) / 2)) := by ring
      _ = _ := by rw [hCombFk, hCombVa, hCombWr]
  rw [sumOn_congr (fun s _ => hRewr s)]
  rw [sumOn_prod4 Z (fun (s_mk : V → Bool) (s_fk : V → GEdge g → Bool)
    (s_va : V → GComp g → Bool) (s_wr : V → GWire g → Bool) =>
    ∑ l_fk : U → GEdge g → Bool, ∑ l_va : U → GComp g → Bool,
      (∏ _u : U, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
      (∏ _u : U, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
      (∏ _v ∈ Q, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
      (∏ _v ∈ Q, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
      (∏ _v ∈ (Q \ A) \ gU g, ((1 : ℝ) / 2)) *
      (∏ _v ∈ A, ((1 : ℝ) / 2)) *
      (∏ d ∈ (gU g).filter (gIsTerm g), if s_mk d = true then (1 : ℝ) else 0) *
      (∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ s_va l_va) / gCompC g κ)) *
      ((∏ w : GWire g, ∏ v ∈ Q, wireRowAt
        (gWireSrcBit g w s_mk s_fk s_va l_fk l_va) (gWireMids g w) v (fun z => s_wr z w)) *
       (∏ d ∈ gU g,
        ((1 : ℝ) + ((1 : ℝ) / 2) * sgn (s_mk d) *
          ∏ w ∈ gWiresTo g d, sgn (wireEndBit
            (gWireSrcBit g w s_mk s_fk s_va l_fk l_va) (gWireMids g w) (fun z => s_wr z w))) / 2))) base]
  suffices hZeroMk : ∀ s_mk : V → Bool,
      sumOn Z (fun s_fk : V → GEdge g → Bool => sumOn Z (fun s_va : V → GComp g → Bool =>
        sumOn Z (fun s_wr : V → GWire g → Bool =>
        ∑ l_fk : U → GEdge g → Bool, ∑ l_va : U → GComp g → Bool,
          (∏ _u : U, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
          (∏ _u : U, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
          (∏ _v ∈ Q, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
          (∏ _v ∈ Q, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
          (∏ _v ∈ (Q \ A) \ gU g, ((1 : ℝ) / 2)) *
          (∏ _v ∈ A, ((1 : ℝ) / 2)) *
          (∏ d ∈ (gU g).filter (gIsTerm g), if s_mk d = true then (1 : ℝ) else 0) *
          (∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ s_va l_va) / gCompC g κ)) *
          ((∏ w : GWire g, ∏ v ∈ Q, wireRowAt
            (gWireSrcBit g w s_mk s_fk s_va l_fk l_va) (gWireMids g w) v (fun z => s_wr z w)) *
           (∏ d ∈ gU g,
            ((1 : ℝ) + ((1 : ℝ) / 2) * sgn (s_mk d) *
              ∏ w ∈ gWiresTo g d, sgn (wireEndBit
                (gWireSrcBit g w s_mk s_fk s_va l_fk l_va) (gWireMids g w) (fun z => s_wr z w))) / 2)))
        (fun v => (base v).2.2.2)) (fun v => (base v).2.2.1)) (fun v => (base v).2.1) = 0 by
    rw [sumOn_congr (fun s_mk _ => hZeroMk s_mk), sumOn_const, mul_zero]
  intro s_mk
  -- Apply Step 1 (`gadFactor_wire_step`):
  have hSwapWr : ∀ (s_fk : V → GEdge g → Bool) (s_va : V → GComp g → Bool),
      sumOn Z (fun s_wr : V → GWire g → Bool =>
        ∑ l_fk : U → GEdge g → Bool, ∑ l_va : U → GComp g → Bool,
          (∏ _u : U, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
          (∏ _u : U, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
          (∏ _v ∈ Q, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
          (∏ _v ∈ Q, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
          (∏ _v ∈ (Q \ A) \ gU g, ((1 : ℝ) / 2)) *
          (∏ _v ∈ A, ((1 : ℝ) / 2)) *
          (∏ d ∈ (gU g).filter (gIsTerm g), if s_mk d = true then (1 : ℝ) else 0) *
          (∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ s_va l_va) / gCompC g κ)) *
          ((∏ w : GWire g, ∏ v ∈ Q, wireRowAt
            (gWireSrcBit g w s_mk s_fk s_va l_fk l_va) (gWireMids g w) v (fun z => s_wr z w)) *
           (∏ d ∈ gU g,
            ((1 : ℝ) + ((1 : ℝ) / 2) * sgn (s_mk d) *
              ∏ w ∈ gWiresTo g d, sgn (wireEndBit
                (gWireSrcBit g w s_mk s_fk s_va l_fk l_va) (gWireMids g w) (fun z => s_wr z w))) / 2)))
        (fun v => (base v).2.2.2) =
      (((1 : ℝ) / 2) ^ (Q \ Z).card) ^ Fintype.card (GWire g) *
      (∏ _v ∈ (Q \ A) \ gU g, ((1 : ℝ) / 2)) *
      (∏ _v ∈ A, ((1 : ℝ) / 2)) *
      (∏ d ∈ (gU g).filter (gIsTerm g), if s_mk d = true then (1 : ℝ) else 0) *
      (∑ l_va : U → GComp g → Bool, (∏ _u : U, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
        (∏ _v ∈ Q, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
        (∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ s_va l_va) / gCompC g κ)) *
        (∑ l_fk : U → GEdge g → Bool, (∏ _u : U, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
          (∏ _v ∈ Q, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
          ∏ d ∈ gU g,
            ((1 : ℝ) + gRho g d * sgn (s_mk d) *
              ∏ w ∈ gWiresTo g d, sgn (gWireSrcBit g w s_mk s_fk s_va l_fk l_va)) / 2)) := by
    intro s_fk s_va
    have hL1 : ∀ (γ' : Type) [Fintype γ'] (f : γ' → (V → GWire g → Bool) → ℝ),
        sumOn Z (fun s_wr => ∑ y : γ', f y s_wr) (fun v => (base v).2.2.2) =
        ∑ y : γ', sumOn Z (f y) (fun v => (base v).2.2.2) := by
      intro γ' _ f; unfold sumOn; rw [Finset.sum_comm]
    rw [hL1]; simp_rw [hL1]
    have hStep1 := fun l_fk l_va => gadFactor_wire_step g s_mk s_fk s_va l_fk l_va (fun v => (base v).2.2.2)
    refine (Finset.sum_congr rfl fun l_fk _ => Finset.sum_congr rfl fun l_va _ =>
      (sumOn_const_mul Z _ _ _).trans (congrArg (_ * ·) (hStep1 l_fk l_va))).trans ?_
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l_va _ => Finset.sum_congr rfl (fun l_fk _ => by ring))
  simp_rw [hSwapWr]
  -- Swap `s_fk` inside `∑ l_va` and apply Step 2 (`gadFactor_fork_step`) and Step 3 (`gadFactor_anchor_step`)!
  let Pval : GComp g → ℝ := fun κ =>
    ∏ d ∈ κ.1, (sgn (s_mk d) *
      ∏ p ∈ (gU g).filter (fun p => ¬ gIsTerm g p ∧ gRouteDest g p = d), sgn (s_mk p))
  have hSwapOut :
      sumOn Z (fun s_fk => sumOn Z (fun s_va =>
        (((1 : ℝ) / 2) ^ (Q \ Z).card) ^ Fintype.card (GWire g) *
        (∏ _v ∈ (Q \ A) \ gU g, ((1 : ℝ) / 2)) *
        (∏ _v ∈ A, ((1 : ℝ) / 2)) *
        (∏ d ∈ (gU g).filter (gIsTerm g), if s_mk d = true then (1 : ℝ) else 0) *
        (∑ l_va : U → GComp g → Bool, (∏ _u : U, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
          (∏ _v ∈ Q, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
          (∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ s_va l_va) / gCompC g κ)) *
          (∑ l_fk : U → GEdge g → Bool, (∏ _u : U, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
            (∏ _v ∈ Q, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
            ∏ d ∈ gU g,
              ((1 : ℝ) + gRho g d * sgn (s_mk d) *
                ∏ w ∈ gWiresTo g d, sgn (gWireSrcBit g w s_mk s_fk s_va l_fk l_va)) / 2)))
        (fun v => (base v).2.2.1)) (fun v => (base v).2.1) =
      (((1 : ℝ) / 2) ^ (Q \ Z).card) ^ Fintype.card (GWire g) *
      (∏ _v ∈ (Q \ A) \ gU g, ((1 : ℝ) / 2)) *
      (∏ _v ∈ A, ((1 : ℝ) / 2)) *
      (∏ d ∈ (gU g).filter (gIsTerm g), if s_mk d = true then (1 : ℝ) else 0) *
      ((((1 : ℝ) / 2) ^ (Q \ Z).card) ^ Fintype.card (GEdge g) * ((1 : ℝ) / 2) ^ (gU g).card *
       ((((1 : ℝ) / 2) ^ (Q \ Z).card) ^ Fintype.card (GComp g) *
        ∏ κ : GComp g, (1 + gSigma g κ * Pval κ))) := by
    simp_rw [sumOn_const_mul]
    congr 1
    have hInSwap :
        sumOn Z (fun s_fk => sumOn Z (fun s_va =>
          ∑ l_va : U → GComp g → Bool, (∏ _u : U, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
            (∏ _v ∈ Q, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
            (∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ s_va l_va) / gCompC g κ)) *
            (∑ l_fk : U → GEdge g → Bool, (∏ _u : U, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
              (∏ _v ∈ Q, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
              ∏ d ∈ gU g,
                ((1 : ℝ) + gRho g d * sgn (s_mk d) *
                  ∏ w ∈ gWiresTo g d, sgn (gWireSrcBit g w s_mk s_fk s_va l_fk l_va)) / 2))
          (fun v => (base v).2.2.1)) (fun v => (base v).2.1) =
        ∑ l_va : U → GComp g → Bool, (∏ _u : U, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
          sumOn Z (fun s_va =>
            (∏ _v ∈ Q, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
            ((∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ s_va l_va) / gCompC g κ)) *
             (∑ l_fk : U → GEdge g → Bool, (∏ _u : U, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
               sumOn Z (fun s_fk =>
                 (∏ _v ∈ Q, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
                 ∏ d ∈ gU g,
                   ((1 : ℝ) + gRho g d * sgn (s_mk d) *
                     ∏ w ∈ gWiresTo g d, sgn (gWireSrcBit g w s_mk s_fk s_va l_fk l_va)) / 2)
                 (fun v => (base v).2.1))))
            (fun v => (base v).2.2.1) := by
      unfold sumOn; rw [Finset.sum_comm]
      have h1 : ∀ s_va : V → GComp g → Bool,
          (∑ s_fk ∈ Finset.univ.filter (fun x : V → GEdge g → Bool => ∀ v ∈ Finset.univ \ Z, x v = (base v).2.1),
            ∑ l_va : U → GComp g → Bool, (∏ _u : U, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
              (∏ _v ∈ Q, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
              (∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ s_va l_va) / gCompC g κ)) *
              (∑ l_fk : U → GEdge g → Bool, (∏ _u : U, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
                (∏ _v ∈ Q, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
                ∏ d ∈ gU g,
                  ((1 : ℝ) + gRho g d * sgn (s_mk d) *
                    ∏ w ∈ gWiresTo g d, sgn (gWireSrcBit g w s_mk s_fk s_va l_fk l_va)) / 2)) =
          ∑ l_va : U → GComp g → Bool, (∏ _u : U, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
            ((∏ _v ∈ Q, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
            ((∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ s_va l_va) / gCompC g κ)) *
             (∑ l_fk : U → GEdge g → Bool, (∏ _u : U, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
               ∑ s_fk ∈ Finset.univ.filter (fun x : V → GEdge g → Bool => ∀ v ∈ Finset.univ \ Z, x v = (base v).2.1),
                 (∏ _v ∈ Q, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
                 ∏ d ∈ gU g,
                   ((1 : ℝ) + gRho g d * sgn (s_mk d) *
                     ∏ w ∈ gWiresTo g d, sgn (gWireSrcBit g w s_mk s_fk s_va l_fk l_va)) / 2))) := by
        intro s_va
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun l_va _ => ?_)
        have hL : (∑ s_fk ∈ Finset.univ.filter (fun x : V → GEdge g → Bool => ∀ v ∈ Finset.univ \ Z, x v = (base v).2.1),
            (∏ _u : U, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
              (∏ _v ∈ Q, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
              (∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ s_va l_va) / gCompC g κ)) *
              (∑ l_fk : U → GEdge g → Bool, (∏ _u : U, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
                (∏ _v ∈ Q, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
                ∏ d ∈ gU g,
                  ((1 : ℝ) + gRho g d * sgn (s_mk d) *
                    ∏ w ∈ gWiresTo g d, sgn (gWireSrcBit g w s_mk s_fk s_va l_fk l_va)) / 2)) =
            (∏ _u : U, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
              ((∏ _v ∈ Q, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
              ((∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ s_va l_va) / gCompC g κ)) *
                ∑ s_fk ∈ Finset.univ.filter (fun x : V → GEdge g → Bool => ∀ v ∈ Finset.univ \ Z, x v = (base v).2.1),
                  ∑ l_fk : U → GEdge g → Bool, (∏ _u : U, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
                    ((∏ _v ∈ Q, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
                    ∏ d ∈ gU g,
                      ((1 : ℝ) + gRho g d * sgn (s_mk d) *
                        ∏ w ∈ gWiresTo g d, sgn (gWireSrcBit g w s_mk s_fk s_va l_fk l_va)) / 2))) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun s_fk _ => ?_)
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun l_fk _ => by ring)
        rw [hL]
        refine congrArg (fun x => (∏ _u : U, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
          ((∏ _v ∈ Q, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
          ((∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ s_va l_va) / gCompC g κ)) * x))) ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun l_fk _ => (Finset.mul_sum _ _ _).symm)
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun l_va _ => by rw [← Finset.mul_sum])
    rw [hInSwap]
    have hStep2 := fun s_va l_va => gadFactor_fork_step g s_mk s_va l_va (fun v => (base v).2.1)
    have hAfterStep2 :
        (∑ l_va : U → GComp g → Bool, (∏ _u : U, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
          sumOn Z (fun s_va =>
            (∏ _v ∈ Q, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
            ((∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ s_va l_va) / gCompC g κ)) *
             (∑ l_fk : U → GEdge g → Bool, (∏ _u : U, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
               sumOn Z (fun s_fk =>
                 (∏ _v ∈ Q, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
                 ∏ d ∈ gU g,
                   ((1 : ℝ) + gRho g d * sgn (s_mk d) *
                     ∏ w ∈ gWiresTo g d, sgn (gWireSrcBit g w s_mk s_fk s_va l_fk l_va)) / 2)
                 (fun v => (base v).2.1))))
            (fun v => (base v).2.2.1)) =
        (∑ l_va : U → GComp g → Bool, (∏ _u : U, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
          sumOn Z (fun s_va =>
            (∏ _v ∈ Q, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
            ((∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ s_va l_va) / gCompC g κ)) *
             ((((1 : ℝ) / 2) ^ (Q \ Z).card) ^ Fintype.card (GEdge g) * ((1 : ℝ) / 2) ^ (gU g).card *
              ∏ κ : GComp g, (1 + gCompC g κ * sgn (gAncSrcBit g κ s_va l_va) * Pval κ))))
            (fun v => (base v).2.2.1)) :=
      Finset.sum_congr rfl fun l_va _ =>
        congrArg _ (sumOn_congr fun s_va _ => congrArg _ (congrArg _ (hStep2 s_va l_va)))
    rw [hAfterStep2]
    have hPullC : ∀ l_va : U → GComp g → Bool,
        (∏ _u : U, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
          sumOn Z (fun s_va =>
            (∏ _v ∈ Q, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
            ((∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ s_va l_va) / gCompC g κ)) *
             ((((1 : ℝ) / 2) ^ (Q \ Z).card) ^ Fintype.card (GEdge g) * ((1 : ℝ) / 2) ^ (gU g).card *
              ∏ κ : GComp g, (1 + gCompC g κ * sgn (gAncSrcBit g κ s_va l_va) * Pval κ))))
            (fun v => (base v).2.2.1) =
        (((1 : ℝ) / 2) ^ (Q \ Z).card) ^ Fintype.card (GEdge g) * ((1 : ℝ) / 2) ^ (gU g).card *
        ((∏ _u : U, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
          sumOn Z (fun s_va =>
            (∏ _v ∈ Q, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
            ((∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ s_va l_va) / gCompC g κ)) *
             (∏ κ : GComp g, (1 + gCompC g κ * sgn (gAncSrcBit g κ s_va l_va) * Pval κ))))
            (fun v => (base v).2.2.1)) := by
      intro l_va
      have hIn : sumOn Z (fun s_va =>
            (∏ _v ∈ Q, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
            ((∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ s_va l_va) / gCompC g κ)) *
             ((((1 : ℝ) / 2) ^ (Q \ Z).card) ^ Fintype.card (GEdge g) * ((1 : ℝ) / 2) ^ (gU g).card *
              ∏ κ : GComp g, (1 + gCompC g κ * sgn (gAncSrcBit g κ s_va l_va) * Pval κ))))
            (fun v => (base v).2.2.1) =
          (((1 : ℝ) / 2) ^ (Q \ Z).card) ^ Fintype.card (GEdge g) * ((1 : ℝ) / 2) ^ (gU g).card *
          sumOn Z (fun s_va =>
            (∏ _v ∈ Q, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
            ((∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ s_va l_va) / gCompC g κ)) *
             (∏ κ : GComp g, (1 + gCompC g κ * sgn (gAncSrcBit g κ s_va l_va) * Pval κ))))
            (fun v => (base v).2.2.1) := by
        rw [← sumOn_const_mul]
        exact sumOn_congr (fun _ _ => by ring)
      rw [hIn]; ring
    simp_rw [hPullC]
    rw [← Finset.mul_sum]
    exact congrArg (HMul.hMul _) (gadFactor_anchor_step g Pval (fun v => (base v).2.2.1))
  rw [hSwapOut]
  -- Step 4: Apply `xorRoute_zero_at_each_report`!
  have hKill : (∏ d ∈ (gU g).filter (gIsTerm g), if s_mk d = true then (1 : ℝ) else 0) *
      (∏ κ : GComp g, (1 + gSigma g κ * Pval κ)) = 0 := by
    let σ' : Finset V → ℝ := fun S => if h : S ∈ gComps g then gSigma g ⟨S, h⟩ else 1
    have hProdEq : (∏ κ : GComp g, (1 + gSigma g κ * Pval κ)) =
        ∏ κ ∈ gComps g, (1 + σ' κ * ∏ d ∈ κ,
          (sgn (s_mk d) * ∏ p ∈ (gU g).filter (fun p => ¬ gIsTerm g p ∧ gRouteDest g p = d), sgn (s_mk p))) := by
      rw [← Finset.prod_coe_sort (gComps g)]
      refine Finset.prod_congr rfl (fun κ _ => ?_)
      dsimp only [σ', Pval]; rw [dite_eq_left κ.2]
    rw [hProdEq]
    refine xorRoute_zero_at_each_report
      (cleanForkComps_biUnion G (gN g) (gA g) (gU g))
      (fun κ₁ h1 κ₂ h2 hne => cleanForkComps_pairwise_disjoint G (gN g) (gA g) (gU g) h1 h2 hne)
      σ'
      (fun κ hκ => by
        have hκ' : κ ∈ gComps g := hκ
        dsimp only [σ']; rw [dite_eq_left hκ']; exact gSigma_sign g ⟨κ, hκ'⟩)
      (by
        change ∏ κ ∈ gComps g, σ' κ = -1
        rw [← Finset.prod_coe_sort (gComps g)]
        have h1 : (∏ κ : GComp g, σ' κ.1) = ∏ κ : GComp g, gSigma g κ :=
          Finset.prod_congr rfl (fun κ _ => by dsimp only [σ']; exact dite_eq_left κ.2)
        rw [h1, gSigma_prod])
      (gIsTerm g) (gRouteDest g)
      (fun d hdU hdNot => by
        dsimp only [gRouteDest]; rw [dite_eq_left hdU]
        cases hR : gRouteW g ⟨d, hdU⟩ with
        | routed t ht _ _ _ => exact ht
        | gate _ _ _ => exfalso; apply hdNot; unfold gIsTerm; rw [dite_eq_left hdU, hR]; trivial)
      s_mk
  calc _ = (((1 : ℝ) / 2) ^ (Q \ Z).card) ^ Fintype.card (GWire g) *
          (∏ _v ∈ (Q \ A) \ gU g, ((1 : ℝ) / 2)) *
          (∏ _v ∈ A, ((1 : ℝ) / 2)) *
          (((1 : ℝ) / 2) ^ (Q \ Z).card) ^ Fintype.card (GEdge g) *
          ((1 : ℝ) / 2) ^ (gU g).card *
          (((1 : ℝ) / 2) ^ (Q \ Z).card) ^ Fintype.card (GComp g) *
          ((∏ d ∈ (gU g).filter (gIsTerm g), if s_mk d = true then (1 : ℝ) else 0) *
            (∏ κ : GComp g, (1 + gSigma g κ * Pval κ))) := by ring
    _ = 0 := by rw [hKill, mul_zero]

/-- **Headline 3d (`gadFactor_target_pos`)**: At the full canonical target (`Q = A = T`, `J = X_T`,
`Z = H`, all fixed bits `true`), every rejection gadget `g` contributes a strictly positive factor! -/
theorem gadFactor_target_pos (g : RejPair G 𝒟 X_T Y_T) :
    0 < gadFactor g (dgT G X_T Y_T) X_T (dgT G X_T Y_T)
      (fun _ => (true, fun _ => true, fun _ => true, fun _ => true)) := by
  set T := dgT G X_T Y_T
  set H := dgH G X_T Y_T
  have hHT : H ⊆ T := dgH_sub_dgT G X_T Y_T
  unfold gadFactor
  have hRewr : ∀ s : V → GadObs g,
      (∑ l : U → GadLat g,
        (∏ _u : U, (∏ _e : GEdge g, ((1 : ℝ) / 2)) * (∏ _κ : GComp g, ((1 : ℝ) / 2))) *
        (∏ v ∈ T \ T, gadBaseRow g v s l) *
        (∏ v ∈ T, gadUnif g * gadMult g v s l)) =
      (∏ _v ∈ T, ((1 : ℝ) / 2)) *
      (∏ _v ∈ T, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
      (∏ _v ∈ T, ∏ _w : GWire g, ((1 : ℝ) / 2)) *
      (∏ d ∈ (gU g).filter (gIsTerm g), if (s d).1 = true then (1 : ℝ) else 0) *
      (∑ l_va : U → GComp g → Bool, (∏ _u : U, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
        (∏ _v ∈ T, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
        ∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ (fun z => (s z).2.2.1) l_va) / gCompC g κ)) := by
    intro s
    have hEachL : ∀ l : U → GadLat g,
        ((∏ _u : U, (∏ _e : GEdge g, ((1 : ℝ) / 2)) * (∏ _κ : GComp g, ((1 : ℝ) / 2))) *
          (∏ v ∈ T \ T, gadBaseRow g v s l) *
          (∏ v ∈ T, gadUnif g * gadMult g v s l)) =
        (∏ _u : U, (∏ _e : GEdge g, ((1 : ℝ) / 2)) * (∏ _κ : GComp g, ((1 : ℝ) / 2))) *
        ((∏ _v ∈ T, gadUnif g) *
          ((∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ (fun z => (s z).2.2.1) (fun u => (l u).2)) / gCompC g κ)) *
           (∏ d ∈ (gU g).filter (gIsTerm g), if (s d).1 = true then (1 : ℝ) else 0))) := by
      intro l
      rw [Finset.sdiff_self, Finset.prod_empty, mul_one]
      refine congrArg (_ * ·) ?_
      rw [Finset.prod_mul_distrib, prod_gadMult_eq g (gA_sub_T g)]
    simp_rw [hEachL]
    let eL : (U → GadLat g) ≃ (U → GEdge g → Bool) × (U → GComp g → Bool) :=
      { toFun := fun l => (fun u => (l u).1, fun u => (l u).2)
        invFun := fun p u => (p.1 u, p.2 u)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hSumL := Fintype.sum_equiv eL
      (fun l : U → GadLat g =>
        (∏ _u : U, (∏ _e : GEdge g, ((1 : ℝ) / 2)) * (∏ _κ : GComp g, ((1 : ℝ) / 2))) *
        ((∏ _v ∈ T, gadUnif g) *
          ((∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ (fun z => (s z).2.2.1) (fun u => (l u).2)) / gCompC g κ)) *
           (∏ d ∈ (gU g).filter (gIsTerm g), if (s d).1 = true then (1 : ℝ) else 0))))
      (fun p =>
        (∏ _u : U, (∏ _e : GEdge g, ((1 : ℝ) / 2)) * (∏ _κ : GComp g, ((1 : ℝ) / 2))) *
        ((∏ _v ∈ T, gadUnif g) *
          ((∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ (fun z => (s z).2.2.1) p.2) / gCompC g κ)) *
           (∏ d ∈ (gU g).filter (gIsTerm g), if (s d).1 = true then (1 : ℝ) else 0))))
      (fun _ => rfl)
    rw [hSumL]
    rw [Fintype.sum_prod_type]
    have hAvgFk : (∑ _l_fk : U → GEdge g → Bool, ∏ _u : U, ∏ _e : GEdge g, ((1 : ℝ) / 2)) = 1 := by
      rw [← Fintype.prod_sum (fun (_u : U) (_ : GEdge g → Bool) => ∏ _e : GEdge g, ((1 : ℝ) / 2))]
      refine Finset.prod_eq_one (fun _ _ => ?_)
      rw [← Fintype.prod_sum (fun (_e : GEdge g) (_ : Bool) => ((1 : ℝ) / 2))]
      exact Finset.prod_eq_one (fun _ _ => by rw [Fintype.sum_bool]; norm_num)
    have hPull : ∀ l_va : U → GComp g → Bool,
        (∏ _u : U, (∏ _e : GEdge g, ((1 : ℝ) / 2)) * (∏ _κ : GComp g, ((1 : ℝ) / 2))) *
        ((∏ _v ∈ T, gadUnif g) *
          ((∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ (fun z => (s z).2.2.1) l_va) / gCompC g κ)) *
           (∏ d ∈ (gU g).filter (gIsTerm g), if (s d).1 = true then (1 : ℝ) else 0))) =
        (∏ _u : U, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
        ((∏ _v ∈ T, ((1 : ℝ) / 2)) *
         (∏ _v ∈ T, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
         (∏ _v ∈ T, ∏ _w : GWire g, ((1 : ℝ) / 2)) *
         (∏ d ∈ (gU g).filter (gIsTerm g), if (s d).1 = true then (1 : ℝ) else 0) *
         ((∏ _u : U, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
          (∏ _v ∈ T, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
          ∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ (fun z => (s z).2.2.1) l_va) / gCompC g κ))) := by
      intro _
      unfold gadUnif
      simp only [Finset.prod_mul_distrib]
      ring
    simp_rw [hPull]
    have hInL :
        (∑ l_va : U → GComp g → Bool,
          (∏ _u : U, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
          ((∏ _v ∈ T, ((1 : ℝ) / 2)) *
           (∏ _v ∈ T, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
           (∏ _v ∈ T, ∏ _w : GWire g, ((1 : ℝ) / 2)) *
           (∏ d ∈ (gU g).filter (gIsTerm g), if (s d).1 = true then (1 : ℝ) else 0) *
           ((∏ _u : U, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
            (∏ _v ∈ T, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
            ∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ (fun z => (s z).2.2.1) l_va) / gCompC g κ)))) =
        (∏ _u : U, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
        ((∏ _v ∈ T, ((1 : ℝ) / 2)) *
         (∏ _v ∈ T, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
         (∏ _v ∈ T, ∏ _w : GWire g, ((1 : ℝ) / 2)) *
         (∏ d ∈ (gU g).filter (gIsTerm g), if (s d).1 = true then (1 : ℝ) else 0) *
         (∑ l_va : U → GComp g → Bool,
           (∏ _u : U, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
           (∏ _v ∈ T, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
           ∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ (fun z => (s z).2.2.1) l_va) / gCompC g κ))) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    simp_rw [hInL]
    rw [← Finset.sum_mul, hAvgFk, one_mul]
  rw [sumOn_congr (fun s _ => hRewr s)]
  have hHeq : T \ X_T = H := rfl
  rw [hHeq]
  rw [sumOn_prod4 H (fun (s_mk : V → Bool) (_s_fk : V → GEdge g → Bool)
    (s_va : V → GComp g → Bool) (_s_wr : V → GWire g → Bool) =>
    (∏ _v ∈ T, ((1 : ℝ) / 2)) *
    (∏ _v ∈ T, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
    (∏ _v ∈ T, ∏ _w : GWire g, ((1 : ℝ) / 2)) *
    (∏ d ∈ (gU g).filter (gIsTerm g), if s_mk d = true then (1 : ℝ) else 0) *
    (∑ l_va : U → GComp g → Bool, (∏ _u : U, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
      (∏ _v ∈ T, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
      ∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ s_va l_va) / gCompC g κ)))
    (fun _ => (true, fun _ => true, fun _ => true, fun _ => true))]
  -- Evaluate the `(s_va, l_va)` average using `sum_fair_choice_prod` (every vertex anchor is in `A \ C ⊆ H`)!
  let vaSrcH : GComp g → Sum { v : V // v ∈ H } U := fun κ =>
    match gAncW g κ with
    | .vertex a ha _ _ _ _ _ => Sum.inl ⟨a, gAC_sub_H g ha⟩
    | .latent u _ _ _ _ _ _ _ _ => Sum.inr u
  have hVaPos :
      sumOn H (fun s_va : V → GComp g → Bool =>
        ∑ l_va : U → GComp g → Bool, (∏ _u : U, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
          (∏ _v ∈ T, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
          ∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ s_va l_va) / gCompC g κ))
        (fun _ _ => true) =
      (((1 : ℝ) / 2) ^ (T \ H).card) ^ Fintype.card (GComp g) := by
    have hSwap :
        sumOn H (fun s_va : V → GComp g → Bool =>
          ∑ l_va : U → GComp g → Bool, (∏ _u : U, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
            (∏ _v ∈ T, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
            ∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ s_va l_va) / gCompC g κ))
          (fun _ _ => true) =
        ∑ l_va : U → GComp g → Bool, (∏ _u : U, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
          sumOn H (fun s_va : V → GComp g → Bool =>
            (∏ _v ∈ T, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
            ∏ κ : GComp g, ((1 : ℝ) + gSigma g κ * sgn (match vaSrcH κ with
              | .inl v => s_va v.1 κ | .inr u => l_va u κ) / gCompC g κ))
            (fun _ _ => true) := by
      unfold sumOn; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun l_va _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s_va _ => ?_)
      have hEq : ∀ κ : GComp g, gAncSrcBit g κ s_va l_va =
          (match vaSrcH κ with | .inl v => s_va v.1 κ | .inr u => l_va u κ) := by
        intro κ; dsimp only [gAncSrcBit, vaSrcH]; cases gAncW g κ <;> rfl
      simp_rw [hEq]; ring
    rw [hSwap, sum_fair_choice_prod hHT vaSrcH
      (fun y : GComp g → Bool => ∏ κ : GComp g, (1 + gSigma g κ * sgn (y κ) / gCompC g κ))
      (fun _ _ => true)]
    have hAvgOne : (∑ y : GComp g → Bool, (∏ _κ : GComp g, ((1 : ℝ) / 2)) *
        ∏ κ : GComp g, (1 + gSigma g κ * sgn (y κ) / gCompC g κ)) = 1 := by
      simp_rw [← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun (κ : GComp g) (b : Bool) =>
        ((1 : ℝ) / 2) * (1 + gSigma g κ * sgn b / gCompC g κ))]
      refine Finset.prod_eq_one (fun κ _ => ?_)
      rw [Fintype.sum_bool]; simp only [sgn_true, sgn_false]; ring
    rw [hAvgOne, mul_one]
  -- Pull constants and evaluate `s_wr`, `s_va`, `s_fk`, and `s_mk` sums!
  simp_rw [sumOn_const]
  have hIn : ∀ s_mk : V → Bool,
      sumOn H (fun s_va : V → GComp g → Bool =>
          ((∏ _v ∈ H, Fintype.card (GWire g → Bool) : ℕ) : ℝ) *
            ((∏ _v ∈ T, ((1 : ℝ) / 2)) *
             (∏ _v ∈ T, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
             (∏ _v ∈ T, ∏ _w : GWire g, ((1 : ℝ) / 2)) *
             (∏ d ∈ (gU g).filter (gIsTerm g), if s_mk d = true then (1 : ℝ) else 0) *
             (∑ l_va : U → GComp g → Bool, (∏ _u : U, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
               (∏ _v ∈ T, ∏ _κ : GComp g, ((1 : ℝ) / 2)) *
               ∏ κ : GComp g, (1 + gSigma g κ * sgn (gAncSrcBit g κ s_va l_va) / gCompC g κ))))
          (fun _ _ => true) =
        (((∏ _v ∈ H, Fintype.card (GWire g → Bool) : ℕ) : ℝ) *
          ((∏ _v ∈ T, ((1 : ℝ) / 2)) *
           (∏ _v ∈ T, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
           (∏ _v ∈ T, ∏ _w : GWire g, ((1 : ℝ) / 2)) *
           (∏ d ∈ (gU g).filter (gIsTerm g), if s_mk d = true then (1 : ℝ) else 0))) *
        (((1 : ℝ) / 2) ^ (T \ H).card) ^ Fintype.card (GComp g) := by
    intro s_mk
    rw [← hVaPos, ← sumOn_const_mul]
    refine sumOn_congr (fun _ _ => by ring)
  simp_rw [hIn]
  -- Evaluate the `s_mk` sum on `H`!
  have hMkPos : 0 < sumOn H (fun s_mk : V → Bool =>
      ∏ d ∈ (gU g).filter (gIsTerm g), if s_mk d = true then (1 : ℝ) else 0) (fun _ => true) := by
    have hRe : ∀ s_mk : V → Bool,
        (∏ d ∈ (gU g).filter (gIsTerm g), if s_mk d = true then (1 : ℝ) else 0) =
        ∏ v : V, if v ∈ (gU g).filter (gIsTerm g) then (if s_mk v = true then (1 : ℝ) else 0) else 1 := by
      intro s_mk; symm
      simpa [Finset.univ_inter] using
        Finset.prod_ite_mem Finset.univ ((gU g).filter (gIsTerm g)) (fun v => if s_mk v = true then (1 : ℝ) else 0)
    rw [sumOn_congr (fun s _ => hRe s),
      sumOn_prod_coord H (g := fun v b => if v ∈ (gU g).filter (gIsTerm g) then (if b = true then (1 : ℝ) else 0) else 1)]
    refine mul_pos (Finset.prod_pos (fun v _ => by rw [ite_eq_left rfl]; split_ifs <;> norm_num))
      (Finset.prod_pos (fun v _ => ?_))
    by_cases hv : v ∈ (gU g).filter (gIsTerm g)
    · simp_rw [ite_eq_left hv]; rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right Bool.false_ne_true]; norm_num
    · simp_rw [ite_eq_right hv]; rw [Fintype.sum_bool]; norm_num
  have hFactor : sumOn H (fun s_mk : V → Bool =>
      ((∏ _v ∈ H, Fintype.card (GEdge g → Bool) : ℕ) : ℝ) *
      (((∏ _v ∈ H, Fintype.card (GWire g → Bool) : ℕ) : ℝ) *
        ((∏ _v ∈ T, ((1 : ℝ) / 2)) *
         (∏ _v ∈ T, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
         (∏ _v ∈ T, ∏ _w : GWire g, ((1 : ℝ) / 2)) *
         (∏ d ∈ (gU g).filter (gIsTerm g), if s_mk d = true then (1 : ℝ) else 0)) *
        (((1 : ℝ) / 2) ^ (T \ H).card) ^ Fintype.card (GComp g))) (fun _ => true) =
      (((∏ _v ∈ H, Fintype.card (GEdge g → Bool) : ℕ) : ℝ) *
       ((∏ _v ∈ H, Fintype.card (GWire g → Bool) : ℕ) : ℝ) *
       (∏ _v ∈ T, ((1 : ℝ) / 2)) *
       (∏ _v ∈ T, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
       (∏ _v ∈ T, ∏ _w : GWire g, ((1 : ℝ) / 2)) *
       (((1 : ℝ) / 2) ^ (T \ H).card) ^ Fintype.card (GComp g)) *
      sumOn H (fun s_mk : V → Bool =>
        ∏ d ∈ (gU g).filter (gIsTerm g), if s_mk d = true then (1 : ℝ) else 0) (fun _ => true) := by
    rw [← sumOn_const_mul]
    refine sumOn_congr (fun _ _ => by ring)
  rw [hFactor]
  refine mul_pos ?_ hMkPos
  refine mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ?_ ?_) ?_) ?_) ?_) ?_
  · exact Nat.cast_pos.mpr (Finset.prod_pos (fun _ _ => Fintype.card_pos))
  · exact Nat.cast_pos.mpr (Finset.prod_pos (fun _ _ => Fintype.card_pos))
  · exact Finset.prod_pos (fun _ _ => by norm_num)
  · exact Finset.prod_pos (fun _ _ => Finset.prod_pos (fun _ _ => by norm_num))
  · exact Finset.prod_pos (fun _ _ => Finset.prod_pos (fun _ _ => by norm_num))
  · exact pow_pos (pow_pos (by norm_num) _) _

end FixedRej

end RejectionGadget

/-! ### Section 4: Positive SEM Construction, Top-Degree Separation & Landmark Equivalences -/

section FullPositiveSEMAndEquivalences

open scoped BigOperators Classical

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- General `sumOn` factorization for a dependent family of types `α : ι → Type`. -/
private lemma sumOn_pi_prod {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (Z : Finset V) (g : ∀ i : ι, (V → α i) → ℝ) (base : V → ∀ i : ι, α i) :
    sumOn Z (fun b : V → ∀ i : ι, α i => ∏ i : ι, g i (fun v => b v i)) base =
      ∏ i : ι, sumOn Z (g i) (fun v => base v i) := by
  induction Z using Finset.induction_on generalizing base with
  | empty =>
    rw [sumOn_empty]
    exact Finset.prod_congr rfl (fun i _ => (sumOn_empty _ _).symm)
  | @insert w s hws ih =>
    rw [sumOn_insert hws]
    have hstep : ∀ x : ∀ i : ι, α i,
        sumOn s (fun b : V → ∀ i : ι, α i => ∏ i : ι, g i (fun v => b v i))
          (Function.update base w x) =
        ∏ i : ι, sumOn s (g i) (Function.update (fun v => base v i) w (x i)) := by
      intro x
      rw [ih (Function.update base w x)]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      congr 1; funext v
      by_cases hvw : v = w
      · subst hvw; simp
      · simp [Function.update_of_ne hvw]
    simp_rw [hstep]
    rw [← Fintype.prod_sum (fun (i : ι) (b : α i) =>
      sumOn s (g i) (Function.update (fun v => base v i) w b))]
    exact Finset.prod_congr rfl (fun i _ => (sumOn_insert (α := fun _ => α i) hws (g i) (fun v => base v i)).symm)

/-- Outside the ancestral envelope `dgW`, uniform independent CPTs pull out of `QXY`! -/
private lemma QXY_outside_dgW_factor {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel G D) {X_T Y_T O Y : Finset V} (hOY : Disjoint O Y)
    (hOut : ∀ v : V, v ∉ dgW G X_T Y_T → ∀ o l, M.pV v o l = (Fintype.card (D.Dom v) : ℝ)⁻¹)
    (obs : ObsAssign D) :
    let W := dgW G X_T Y_T
    M.QXY O Y obs =
      (∏ v ∈ O \ W, (Fintype.card (D.Dom v) : ℝ)⁻¹) *
      sumOverSet ((W \ Y) \ (O ∩ W)) (M.Q (W \ Y)) obs := by
  intro W
  let _ := M.finU; let _ := M.nonemptyU
  have hQSplit : ∀ o : ObsAssign D,
      M.Q (Finset.univ \ Y) o =
        (∏ v ∈ (Finset.univ \ Y) \ W, (Fintype.card (D.Dom v) : ℝ)⁻¹) * M.Q (W \ Y) o := by
    intro o
    unfold CausalModel.Q
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun lat _ => ?_)
    have hU : Finset.univ \ Y = ((Finset.univ \ Y) \ W) ∪ (W \ Y) := by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases hvW : v ∈ W <;> simp [hvW]
    have hD : Disjoint ((Finset.univ \ Y) \ W) (W \ Y) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    conv_lhs => rw [hU, Finset.prod_union hD]
    have hConst : (∏ v ∈ (Finset.univ \ Y) \ W, M.pV v o lat) =
        ∏ v ∈ (Finset.univ \ Y) \ W, (Fintype.card (D.Dom v) : ℝ)⁻¹ :=
      Finset.prod_congr rfl (fun v hv => hOut v (Finset.mem_sdiff.mp hv).2 o lat)
    rw [hConst]; ring
  rw [M.QXY_eq_sumOver, ← sumOverSet_eq_sumOver]
  rw [sumOverSet_congr (fun o _ => hQSplit o), sumOverSet_mul_const_left (fun _ _ => rfl)]
  have hZSplit : Finset.univ \ (O ∪ Y) =
      ((Finset.univ \ (O ∪ Y)) \ W) ∪ ((W \ Y) \ (O ∩ W)) := by
    ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_inter]
    by_cases hvW : v ∈ W <;> by_cases hvO : v ∈ O <;> by_cases hvY : v ∈ Y <;> simp [hvW, hvO, hvY]
  have hZDisj : Disjoint ((Finset.univ \ (O ∪ Y)) \ W) ((W \ Y) \ (O ∩ W)) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).1
  rw [hZSplit, sumOverSet_union_disjoint hZDisj]
  -- `sumOverSet ((W \ Y) \ (O ∩ W)) (M.Q (W \ Y))` does NOT depend on coordinates outside `W`!
  have hIndepOut : ∀ o', AgreeOn (Finset.univ \ ((Finset.univ \ (O ∪ Y)) \ W)) o' obs →
      sumOverSet ((W \ Y) \ (O ∩ W)) (M.Q (W \ Y)) o' =
      sumOverSet ((W \ Y) \ (O ∩ W)) (M.Q (W \ Y)) obs := by
    intro o' ho'
    refine sumOverSet_local (T := W) (fun a b hab => ?_) (fun v hv => ?_)
    · apply M.Q_depends_on_set_and_pa
      · intro v hv; exact hab v (Finset.mem_sdiff.mp hv).1
      · intro v hv w hw; exact hab w (dgW_ancestral (Finset.mem_sdiff.mp hv).1 hw)
    · apply ho' v
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp hv).1⟩
  rw [sumOverSet_congr hIndepOut, sumOverSet_const]
  have hOutPart : (Finset.univ \ Y) \ W = (O \ W) ∪ ((Finset.univ \ (O ∪ Y)) \ W) := by
    ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨hvY, hvW⟩
      by_cases hvO : v ∈ O
      · exact Or.inl ⟨hvO, hvW⟩
      · exact Or.inr ⟨by simp [hvO, hvY], hvW⟩
    · rintro (⟨hvO, hvW⟩ | ⟨hvOY, hvW⟩)
      · exact ⟨Finset.disjoint_left.mp hOY hvO, hvW⟩
      · simp only [not_or] at hvOY; exact ⟨hvOY.2, hvW⟩
  have hOutDisj : Disjoint (O \ W) ((Finset.univ \ (O ∪ Y)) \ W) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2
      (Finset.mem_union_left _ (Finset.mem_sdiff.mp h1).1)
  rw [hOutPart, Finset.prod_union hOutDisj, Nat.cast_prod]
  have hCancel : (∏ v ∈ (Finset.univ \ (O ∪ Y)) \ W, (Fintype.card (D.Dom v) : ℝ)⁻¹) *
      (∏ v ∈ (Finset.univ \ (O ∪ Y)) \ W, (Fintype.card (D.Dom v) : ℝ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun v _ => inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  calc (∏ v ∈ O \ W, (Fintype.card (D.Dom v) : ℝ)⁻¹) *
        (∏ v ∈ (Finset.univ \ (O ∪ Y)) \ W, (Fintype.card (D.Dom v) : ℝ)⁻¹) *
        ((∏ v ∈ (Finset.univ \ (O ∪ Y)) \ W, (Fintype.card (D.Dom v) : ℝ)) *
          sumOverSet ((W \ Y) \ (O ∩ W)) (M.Q (W \ Y)) obs)
      = (∏ v ∈ O \ W, (Fintype.card (D.Dom v) : ℝ)⁻¹) *
        ((∏ v ∈ (Finset.univ \ (O ∪ Y)) \ W, (Fintype.card (D.Dom v) : ℝ)⁻¹) *
          (∏ v ∈ (Finset.univ \ (O ∪ Y)) \ W, (Fintype.card (D.Dom v) : ℝ))) *
        sumOverSet ((W \ Y) \ (O ∩ W)) (M.Q (W \ Y)) obs := by ring
    _ = (∏ v ∈ O \ W, (Fintype.card (D.Dom v) : ℝ)⁻¹) *
        sumOverSet ((W \ Y) \ (O ∩ W)) (M.Q (W \ Y)) obs := by rw [hCancel, mul_one]

section FullModelBuild

variable (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V)) (X_T Y_T : Finset V)
variable {LegDom : DgL G X_T Y_T → Type} [∀ l, Fintype (LegDom l)] [∀ l, DecidableEq (LegDom l)]
  [∀ l, Nonempty (LegDom l)]

/-- Tree-sign latent slice at each confounder `u : U`. -/
abbrev DgTreeLat (G : SemiMarkovianGraph V U) (X_T Y_T : Finset V)
    (LegDom : DgL G X_T Y_T → Type) : Type :=
  ∀ e : DgE G X_T Y_T, LegAssign LegDom (dgInc G X_T Y_T e) → Bool

/-- Full latent alphabet at each confounder `u : U`. -/
abbrev DgLatU (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V))
    (X_T Y_T : Finset V) (LegDom : DgL G X_T Y_T → Type) : Type :=
  DgTreeLat G X_T Y_T LegDom × (∀ g : RejPair G 𝒟 X_T Y_T, GadLat g)

noncomputable instance instFintypeAllGadObs {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V} :
    Fintype (∀ g : RejPair G 𝒟 X_T Y_T, GadObs g) :=
  Pi.instFintype

noncomputable instance instDecEqAllGadObs {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V} :
    DecidableEq (∀ g : RejPair G 𝒟 X_T Y_T, GadObs g) :=
  Fintype.decidablePiFintype

noncomputable instance instFintypeAllGadLat {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V} :
    Fintype (∀ g : RejPair G 𝒟 X_T Y_T, GadLat g) :=
  Pi.instFintype

noncomputable instance instDecEqAllGadLat {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V} :
    DecidableEq (∀ g : RejPair G 𝒟 X_T Y_T, GadLat g) :=
  Fintype.decidablePiFintype

/-- Full observed domain for the positive SEM countermodel. -/
noncomputable abbrev dgObsDom : ObsDomain V :=
  prod3ObsDom (PayDom G X_T Y_T LegDom) (V → Bool) (∀ g : RejPair G 𝒟 X_T Y_T, GadObs g)

/-- Uniform latent prior mass at each confounder `u : U`. -/
noncomputable def dgPU_const : ℝ :=
  (∏ e : DgE G X_T Y_T, ∏ _i : LegAssign LegDom (dgInc G X_T Y_T e), ((1 : ℝ) / 2)) *
  (∏ g : RejPair G 𝒟 X_T Y_T, (∏ _e : GEdge g, ((1 : ℝ) / 2)) * (∏ _κ : GComp g, ((1 : ℝ) / 2)))

lemma dgPU_const_pos : 0 < dgPU_const G 𝒟 X_T Y_T (LegDom := LegDom) := by
  unfold dgPU_const
  exact mul_pos
    (Finset.prod_pos (fun _ _ => Finset.prod_pos (fun _ _ => by norm_num)))
    (Finset.prod_pos (fun _ _ => mul_pos
      (Finset.prod_pos (fun _ _ => by norm_num))
      (Finset.prod_pos (fun _ _ => by norm_num))))

lemma dgPU_sum_one :
    ∑ _x : DgLatU G 𝒟 X_T Y_T LegDom, dgPU_const G 𝒟 X_T Y_T (LegDom := LegDom) = 1 := by
  unfold dgPU_const
  rw [Fintype.sum_prod_type]
  have hSplit : (∑ _x : DgTreeLat G X_T Y_T LegDom, ∑ _y : ∀ g : RejPair G 𝒟 X_T Y_T, GadLat g,
      (∏ e : DgE G X_T Y_T, ∏ _i : LegAssign LegDom (dgInc G X_T Y_T e), ((1 : ℝ) / 2)) *
      (∏ g : RejPair G 𝒟 X_T Y_T, (∏ _e : GEdge g, ((1 : ℝ) / 2)) * (∏ _κ : GComp g, ((1 : ℝ) / 2)))) =
      (∑ _x : DgTreeLat G X_T Y_T LegDom,
        ∏ e : DgE G X_T Y_T, ∏ _i : LegAssign LegDom (dgInc G X_T Y_T e), ((1 : ℝ) / 2)) *
      (∑ _y : ∀ g : RejPair G 𝒟 X_T Y_T, GadLat g,
        ∏ g : RejPair G 𝒟 X_T Y_T, (∏ _e : GEdge g, ((1 : ℝ) / 2)) * (∏ _κ : GComp g, ((1 : ℝ) / 2))) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)
  rw [hSplit]
  have h1 : (∑ _x : DgTreeLat G X_T Y_T LegDom,
      ∏ e : DgE G X_T Y_T, ∏ _i : LegAssign LegDom (dgInc G X_T Y_T e), ((1 : ℝ) / 2)) = 1 := by
    rw [← Fintype.prod_sum (fun (e : DgE G X_T Y_T) (_ : LegAssign LegDom (dgInc G X_T Y_T e) → Bool) =>
      ∏ _i : LegAssign LegDom (dgInc G X_T Y_T e), ((1 : ℝ) / 2))]
    refine Finset.prod_eq_one (fun e _ => ?_)
    rw [← Fintype.prod_sum (fun (_i : LegAssign LegDom (dgInc G X_T Y_T e)) (_ : Bool) => ((1 : ℝ) / 2))]
    exact Finset.prod_eq_one (fun _ _ => by rw [Fintype.sum_bool]; norm_num)
  have h2 : (∑ _x : ∀ g : RejPair G 𝒟 X_T Y_T, GadLat g,
      ∏ g : RejPair G 𝒟 X_T Y_T, (∏ _e : GEdge g, ((1 : ℝ) / 2)) * (∏ _κ : GComp g, ((1 : ℝ) / 2))) = 1 := by
    rw [← Fintype.prod_sum (fun (g : RejPair G 𝒟 X_T Y_T) (_ : GadLat g) =>
      (∏ _e : GEdge g, ((1 : ℝ) / 2)) * (∏ _κ : GComp g, ((1 : ℝ) / 2)))]
    refine Finset.prod_eq_one (fun g _ => ?_)
    rw [Fintype.sum_prod_type]
    have hSp : (∑ _a : GEdge g → Bool, ∑ _b : GComp g → Bool,
        (∏ _e : GEdge g, ((1 : ℝ) / 2)) * (∏ _κ : GComp g, ((1 : ℝ) / 2))) =
        (∑ _a : GEdge g → Bool, ∏ _e : GEdge g, ((1 : ℝ) / 2)) *
        (∑ _b : GComp g → Bool, ∏ _κ : GComp g, ((1 : ℝ) / 2)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)
    rw [hSp]
    have ha : (∑ _ : GEdge g → Bool, ∏ _e : GEdge g, ((1 : ℝ) / 2)) = 1 := by
      rw [← Fintype.prod_sum (fun (_e : GEdge g) (_ : Bool) => ((1 : ℝ) / 2))]
      exact Finset.prod_eq_one (fun _ _ => by rw [Fintype.sum_bool]; norm_num)
    have hb : (∑ _ : GComp g → Bool, ∏ _κ : GComp g, ((1 : ℝ) / 2)) = 1 := by
      rw [← Fintype.prod_sum (fun (_κ : GComp g) (_ : Bool) => ((1 : ℝ) / 2))]
      exact Finset.prod_eq_one (fun _ _ => by rw [Fintype.sum_bool]; norm_num)
    rw [ha, hb, mul_one]
  rw [h1, h2, mul_one]

/-- Target district site containing `v ∈ dgT G X_T Y_T`. -/
def dgSiteOf {v : V} (hv : v ∈ dgT G X_T Y_T) : DgE G X_T Y_T :=
  ⟨G.ccompOf (dgT G X_T Y_T) v, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩

lemma dgSiteOf_eq_of_mem {e : DgE G X_T Y_T} {v : V} (hv : v ∈ dgF e) :
    dgSiteOf G X_T Y_T (dgSurvives_A_sub_T {e} (by simpa using hv)) = e := by
  apply Subtype.ext
  rcases Finset.mem_image.mp e.2 with ⟨x, _, hxEq⟩
  dsimp only [dgSiteOf, dgF] at hv ⊢
  rw [← hxEq] at hv ⊢
  exact G.ccompOf_eq_of_mem hv

/-- Full baseline CPT `b_v` at vertex `v : V`. -/
noncomputable def dgBase (v : V) (o : ObsAssign (dgObsDom G 𝒟 X_T Y_T (LegDom := LegDom)))
    (l : U → DgLatU G 𝒟 X_T Y_T LegDom) : ℝ :=
  (payCard G X_T Y_T LegDom v)⁻¹ *
  ((2 : ℝ) ^ Fintype.card V)⁻¹ *
  ∏ g : RejPair G 𝒟 X_T Y_T, gadBaseRow g v (fun z => (o z).2.2 g) (fun u => (l u).2 g)

/-- Full perturbation term `p_v^F` at vertex `v : V` (zero outside `dgT`). -/
noncomputable def dgPert (F : ∀ e : DgE G X_T Y_T, HNTensor LegDom (dgInc G X_T Y_T e))
    (v : V) (o : ObsAssign (dgObsDom G 𝒟 X_T Y_T (LegDom := LegDom)))
    (l : U → DgLatU G 𝒟 X_T Y_T LegDom) : ℝ :=
  if hv : v ∈ dgT G X_T Y_T then
    (payCard G X_T Y_T LegDom v)⁻¹ *
    ((2 : ℝ) ^ Fintype.card V)⁻¹ *
    oldChar G X_T Y_T v (fun z => (o z).2.1) *
    localSiteF G X_T Y_T (dgSiteOf G X_T Y_T hv) (F (dgSiteOf G X_T Y_T hv)) v
      (fun z => (o z).1) (fun u => (l u).1 (dgSiteOf G X_T Y_T hv)) *
    ∏ g : RejPair G 𝒟 X_T Y_T, gadUnif g * gadMult g v (fun z => (o z).2.2 g) (fun u => (l u).2 g)
  else 0

lemma dgBase_pos (v : V) (o : ObsAssign (dgObsDom G 𝒟 X_T Y_T (LegDom := LegDom)))
    (l : U → DgLatU G 𝒟 X_T Y_T LegDom) :
    0 < dgBase G 𝒟 X_T Y_T v o l := by
  unfold dgBase
  refine mul_pos (mul_pos ?_ ?_) (Finset.prod_pos (fun g _ => gadBaseRow_pos g v _ _))
  · rw [← payCard_eq_card]; exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  · exact inv_pos.mpr (pow_pos (by norm_num) _)

lemma dgBase_outside_dgW {v : V} (hv : v ∉ dgW G X_T Y_T)
    (o : ObsAssign (dgObsDom G 𝒟 X_T Y_T (LegDom := LegDom)))
    (l : U → DgLatU G 𝒟 X_T Y_T LegDom) :
    dgBase G 𝒟 X_T Y_T v o l = (Fintype.card ((dgObsDom G 𝒟 X_T Y_T (LegDom := LegDom)).Dom v) : ℝ)⁻¹ := by
  have hGadOut : ∀ g : RejPair G 𝒟 X_T Y_T,
      gadBaseRow g v (fun z => (o z).2.2 g) (fun u => (l u).2 g) = gadUnif g := by
    intro g
    unfold gadBaseRow gadUnif
    have hvNotU : v ∉ gU g := fun h => hv (Finset.mem_inter.mp (gU_sub_J0 g h)).2
    have hM : gMarkRow g v
        (fun z => ((o z).2.2 g).1) (fun z => ((o z).2.2 g).2.1)
        (fun z => ((o z).2.2 g).2.2.1) (fun z => ((o z).2.2 g).2.2.2)
        (fun u => ((l u).2 g).1) (fun u => ((l u).2 g).2) = (1 : ℝ) / 2 := by
      unfold gMarkRow; exact ite_eq_right hvNotU
    have hW : ∀ w : GWire g, wireRowAt
        (gWireSrcBit g w (fun z => ((o z).2.2 g).1) (fun z => ((o z).2.2 g).2.1)
          (fun z => ((o z).2.2 g).2.2.1) (fun u => ((l u).2 g).1) (fun u => ((l u).2 g).2))
        (gWireMids g w) v (fun z => ((o z).2.2 g).2.2.2 w) = (1 : ℝ) / 2 := fun w =>
      wireRowAt_notMem _ (fun hm => hv (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (gNA_sub_QJ g (gWireMids_sub_NA g w v hm))).1).1) _
    rw [hM]; congr 1
    exact Finset.prod_congr rfl (fun w _ => hW w)
  have hGadCard : ∀ g : RejPair G 𝒟 X_T Y_T, gadUnif g = (Fintype.card (GadObs g) : ℝ)⁻¹ := by
    intro g; unfold gadUnif
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hcan : ∀ n : ℕ, ((1 : ℝ) / 2) ^ n * (2 : ℝ) ^ n = 1 := fun n => by
      rw [← mul_pow]; norm_num
    apply eq_inv_of_mul_eq_one_left
    calc ((1 : ℝ) / 2 * ((1 : ℝ) / 2) ^ Fintype.card (GEdge g) *
            ((1 : ℝ) / 2) ^ Fintype.card (GComp g) *
            ((1 : ℝ) / 2) ^ Fintype.card (GWire g)) *
          (2 * (2 ^ Fintype.card (GEdge g) * (2 ^ Fintype.card (GComp g) * 2 ^ Fintype.card (GWire g))))
        = ((1 : ℝ) / 2 * 2) *
          (((1 : ℝ) / 2) ^ Fintype.card (GEdge g) * (2 : ℝ) ^ Fintype.card (GEdge g)) *
          (((1 : ℝ) / 2) ^ Fintype.card (GComp g) * (2 : ℝ) ^ Fintype.card (GComp g)) *
          (((1 : ℝ) / 2) ^ Fintype.card (GWire g) * (2 : ℝ) ^ Fintype.card (GWire g)) := by ring
      _ = 1 := by rw [hcan, hcan, hcan]; norm_num
  unfold dgBase
  simp_rw [hGadOut, hGadCard]
  rw [← payCard_eq_card]
  change (Fintype.card (PayDom G X_T Y_T LegDom v) : ℝ)⁻¹ * ((2 : ℝ) ^ Fintype.card V)⁻¹ *
      (∏ g : RejPair G 𝒟 X_T Y_T, (Fintype.card (GadObs g) : ℝ)⁻¹) =
    (Fintype.card (PayDom G X_T Y_T LegDom v × (V → Bool) × (∀ g : RejPair G 𝒟 X_T Y_T, GadObs g)) : ℝ)⁻¹
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_pi,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod,
    mul_inv, mul_inv, Finset.prod_inv_distrib]
  ring

lemma dgBase_sum_one (v : V) (o : ObsAssign (dgObsDom G 𝒟 X_T Y_T (LegDom := LegDom)))
    (l : U → DgLatU G 𝒟 X_T Y_T LegDom) :
    ∑ val : (dgObsDom G 𝒟 X_T Y_T (LegDom := LegDom)).Dom v,
      dgBase G 𝒟 X_T Y_T v (Function.update o v val) l = 1 := by
  change ∑ val : PayDom G X_T Y_T LegDom v × (V → Bool) × (∀ g : RejPair G 𝒟 X_T Y_T, GadObs g),
    (payCard G X_T Y_T LegDom v)⁻¹ * ((2 : ℝ) ^ Fintype.card V)⁻¹ *
    ∏ g : RejPair G 𝒟 X_T Y_T,
      gadBaseRow g v (fun z => (Function.update o v val z).2.2 g) (fun u => (l u).2 g) = 1
  have hUpd : ∀ (val : PayDom G X_T Y_T LegDom v × (V → Bool) × (∀ g : RejPair G 𝒟 X_T Y_T, GadObs g))
      (g : RejPair G 𝒟 X_T Y_T),
      (fun z => (Function.update o v val z).2.2 g) =
      Function.update (fun z => (o z).2.2 g) v (val.2.2 g) := by
    intro val g; funext z; by_cases h : z = v
    · subst h; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne h]
  simp_rw [hUpd]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum]
  have hGad1 : (∑ f : ∀ g : RejPair G 𝒟 X_T Y_T, GadObs g,
      ∏ g : RejPair G 𝒟 X_T Y_T, gadBaseRow g v (Function.update (fun z => (o z).2.2 g) v (f g))
        (fun u => (l u).2 g)) = 1 := by
    rw [← Fintype.prod_sum (fun (g : RejPair G 𝒟 X_T Y_T) (x : GadObs g) =>
      gadBaseRow g v (Function.update (fun z => (o z).2.2 g) v x) (fun u => (l u).2 g))]
    exact Finset.prod_eq_one (fun g _ => gadBaseRow_sum_one g v _ _)
  simp_rw [hGad1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_fun, Fintype.card_bool, ← payCard_eq_card]
  have h1 : (Fintype.card (PayDom G X_T Y_T LegDom v) : ℝ)⁻¹ *
      (Fintype.card (PayDom G X_T Y_T LegDom v) : ℝ) = 1 :=
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have h2 : ((2 : ℝ) ^ Fintype.card V)⁻¹ * ((2 ^ Fintype.card V : ℕ) : ℝ) = 1 := by
    push_cast
    exact inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))
  calc (Fintype.card (PayDom G X_T Y_T LegDom v) : ℝ)⁻¹ * ((2 : ℝ) ^ Fintype.card V)⁻¹ *
        ((Fintype.card (PayDom G X_T Y_T LegDom v) : ℝ) * ((2 ^ Fintype.card V : ℕ) : ℝ))
      = ((Fintype.card (PayDom G X_T Y_T LegDom v) : ℝ)⁻¹ *
          (Fintype.card (PayDom G X_T Y_T LegDom v) : ℝ)) *
        (((2 : ℝ) ^ Fintype.card V)⁻¹ * ((2 ^ Fintype.card V : ℕ) : ℝ)) := by ring
    _ = 1 := by rw [h1, h2, mul_one]

lemma dgPert_sum_zero (F : ∀ e : DgE G X_T Y_T, HNTensor LegDom (dgInc G X_T Y_T e))
    (v : V) (o : ObsAssign (dgObsDom G 𝒟 X_T Y_T (LegDom := LegDom)))
    (l : U → DgLatU G 𝒟 X_T Y_T LegDom) :
    ∑ val : (dgObsDom G 𝒟 X_T Y_T (LegDom := LegDom)).Dom v,
      dgPert G 𝒟 X_T Y_T F v (Function.update o v val) l = 0 := by
  unfold dgPert
  by_cases hv : v ∈ dgT G X_T Y_T
  · simp_rw [dite_eq_left hv]
    change ∑ val : PayDom G X_T Y_T LegDom v × (V → Bool) × (∀ g : RejPair G 𝒟 X_T Y_T, GadObs g), _ = 0
    have hUpd : ∀ val : PayDom G X_T Y_T LegDom v × (V → Bool) × (∀ g : RejPair G 𝒟 X_T Y_T, GadObs g),
        (payCard G X_T Y_T LegDom v)⁻¹ * ((2 : ℝ) ^ Fintype.card V)⁻¹ *
          oldChar G X_T Y_T v (fun z => (Function.update o v val z).2.1) *
          localSiteF G X_T Y_T (dgSiteOf G X_T Y_T hv) (F (dgSiteOf G X_T Y_T hv)) v
            (fun z => (Function.update o v val z).1) (fun u => (l u).1 (dgSiteOf G X_T Y_T hv)) *
          (∏ g : RejPair G 𝒟 X_T Y_T, gadUnif g * gadMult g v
            (fun z => (Function.update o v val z).2.2 g) (fun u => (l u).2 g)) =
        oldChar G X_T Y_T v (Function.update (fun z => (o z).2.1) v val.2.1) *
        ((payCard G X_T Y_T LegDom v)⁻¹ * ((2 : ℝ) ^ Fintype.card V)⁻¹ *
          localSiteF G X_T Y_T (dgSiteOf G X_T Y_T hv) (F (dgSiteOf G X_T Y_T hv)) v
            (Function.update (fun z => (o z).1) v val.1) (fun u => (l u).1 (dgSiteOf G X_T Y_T hv)) *
          (∏ g : RejPair G 𝒟 X_T Y_T, gadUnif g * gadMult g v
            (Function.update (fun z => (o z).2.2 g) v (val.2.2 g)) (fun u => (l u).2 g))) := by
      intro val
      have h1 : (fun z => (Function.update o v val z).1) = Function.update (fun z => (o z).1) v val.1 := by
        funext z; by_cases h : z = v
        · subst h; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne h, Function.update_of_ne h]
      have h2 : (fun z => (Function.update o v val z).2.1) = Function.update (fun z => (o z).2.1) v val.2.1 := by
        funext z; by_cases h : z = v
        · subst h; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne h, Function.update_of_ne h]
      have h3 : ∀ g : RejPair G 𝒟 X_T Y_T,
          (fun z => (Function.update o v val z).2.2 g) = Function.update (fun z => (o z).2.2 g) v (val.2.2 g) := by
        intro g; funext z; by_cases h : z = v
        · subst h; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne h, Function.update_of_ne h]
      rw [h1, h2]; simp_rw [h3]; ring
    simp_rw [hUpd]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero (fun p _ => ?_)
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, oldChar_sum_zero, zero_mul]
  · simp_rw [dite_eq_right hv]; simp

/-- Full strictly positive `CausalModel` constructed from real tensor family `F` and parameter `t`. -/
noncomputable def dgModel (F : ∀ e : DgE G X_T Y_T, HNTensor LegDom (dgInc G X_T Y_T e)) (t : ℝ)
    (hNonneg : ∀ v o l, 0 ≤ dgBase G 𝒟 X_T Y_T v o l + t * dgPert G 𝒟 X_T Y_T F v o l) :
    CausalModel G (dgObsDom G 𝒟 X_T Y_T (LegDom := LegDom)) where
  DomU _ := DgLatU G 𝒟 X_T Y_T LegDom
  finU _ := inferInstance
  decU _ := inferInstance
  nonemptyU _ := inferInstance
  pU _ _ := dgPU_const G 𝒟 X_T Y_T (LegDom := LegDom)
  pU_nonneg _ _ := le_of_lt (dgPU_const_pos G 𝒟 X_T Y_T)
  pU_sum_one _ := dgPU_sum_one G 𝒟 X_T Y_T
  pV v o l := dgBase G 𝒟 X_T Y_T v o l + t * dgPert G 𝒟 X_T Y_T F v o l
  pV_nonneg := hNonneg
  pV_local v o₁ o₂ l₁ l₂ hv hpa hlat := by
    have hB : dgBase G 𝒟 X_T Y_T v o₁ l₁ = dgBase G 𝒟 X_T Y_T v o₂ l₂ := by
      unfold dgBase
      refine congrArg (((payCard G X_T Y_T LegDom v)⁻¹ * ((2 : ℝ) ^ Fintype.card V)⁻¹) * ·) ?_
      refine Finset.prod_congr rfl (fun g _ => ?_)
      exact gadBaseRow_local g v (congrArg (fun x => x.2.2 g) hv)
        (fun p hp => congrArg (fun x => x.2.2 g) (hpa p hp))
        (fun u hu => congrArg (fun x => x.2 g) (hlat u hu))
    have hP : dgPert G 𝒟 X_T Y_T F v o₁ l₁ = dgPert G 𝒟 X_T Y_T F v o₂ l₂ := by
      unfold dgPert
      by_cases hvT : v ∈ dgT G X_T Y_T
      · rw [dite_eq_left hvT, dite_eq_left hvT]
        have h1 : oldChar G X_T Y_T v (fun z => (o₁ z).2.1) = oldChar G X_T Y_T v (fun z => (o₂ z).2.1) :=
          oldChar_local G X_T Y_T v (congrArg (fun x => x.2.1) hv)
            (fun p hp => congrArg (fun x => x.2.1) (hpa p hp))
        have h2 : localSiteF G X_T Y_T (dgSiteOf G X_T Y_T hvT) (F (dgSiteOf G X_T Y_T hvT)) v
            (fun z => (o₁ z).1) (fun u => (l₁ u).1 (dgSiteOf G X_T Y_T hvT)) =
            localSiteF G X_T Y_T (dgSiteOf G X_T Y_T hvT) (F (dgSiteOf G X_T Y_T hvT)) v
              (fun z => (o₂ z).1) (fun u => (l₂ u).1 (dgSiteOf G X_T Y_T hvT)) :=
          localSiteF_local G X_T Y_T (dgSiteOf G X_T Y_T hvT) (F (dgSiteOf G X_T Y_T hvT)) v
            (congrArg Prod.fst hv) (fun w hw => congrArg Prod.fst (hpa w hw))
            (fun u hu => congrArg (fun x => x.1 (dgSiteOf G X_T Y_T hvT)) (hlat u hu))
        have h3 : (∏ g : RejPair G 𝒟 X_T Y_T, gadUnif g * gadMult g v (fun z => (o₁ z).2.2 g) (fun u => (l₁ u).2 g)) =
            ∏ g : RejPair G 𝒟 X_T Y_T, gadUnif g * gadMult g v (fun z => (o₂ z).2.2 g) (fun u => (l₂ u).2 g) :=
          Finset.prod_congr rfl (fun g _ => congrArg (gadUnif g * ·)
            (gadMult_local g v (congrArg (fun x => x.2.2 g) hv)
              (fun p hp => congrArg (fun x => x.2.2 g) (hpa p hp))
              (fun u hu => congrArg (fun x => x.2 g) (hlat u hu))))
        rw [h1, h2, h3]
      · rw [dite_eq_right hvT, dite_eq_right hvT]
    rw [hB, hP]
  pV_sum_one v o l := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, dgBase_sum_one, dgPert_sum_zero, mul_zero, add_zero]

/-- Payload + spanning-tree latent factor for a monomial `(Q, J, A)`. -/
noncomputable def dgPayTreeFactor
    (F : ∀ e : DgE G X_T Y_T, HNTensor LegDom (dgInc G X_T Y_T e))
    (Q J A : Finset V) (basePay : ∀ v : V, PayDom G X_T Y_T LegDom v) : ℝ :=
  sumOn (Q \ J) (fun pay =>
    ∑ l₁ : U → DgTreeLat G X_T Y_T LegDom,
      (∏ _u : U, ∏ e : DgE G X_T Y_T, ∏ _i : LegAssign LegDom (dgInc G X_T Y_T e), ((1 : ℝ) / 2)) *
      (∏ v ∈ Q \ A, (payCard G X_T Y_T LegDom v)⁻¹) *
      (∏ v ∈ A, (payCard G X_T Y_T LegDom v)⁻¹ *
        if hv : v ∈ dgT G X_T Y_T then
          localSiteF G X_T Y_T (dgSiteOf G X_T Y_T hv) (F (dgSiteOf G X_T Y_T hv)) v
            pay (fun u => l₁ u (dgSiteOf G X_T Y_T hv))
        else 0)) basePay

/-- Old character sign factor for a monomial `(Q, J, A)`. -/
noncomputable def dgOldCharFactor (Q J A : Finset V) (baseB : V → V → Bool) : ℝ :=
  sumOn (Q \ J) (fun b : V → V → Bool =>
    (∏ _v ∈ Q \ A, ((2 : ℝ) ^ Fintype.card V)⁻¹) *
    (∏ v ∈ A, ((2 : ℝ) ^ Fintype.card V)⁻¹ * oldChar G X_T Y_T v b)) baseB

/-- Monomial coefficient `dgTerm` for `(Q, J, A)` factoring into the 3 independent coordinate systems! -/
noncomputable def dgTerm
    (F : ∀ e : DgE G X_T Y_T, HNTensor LegDom (dgInc G X_T Y_T e))
    (Q J A : Finset V) (obs : ObsAssign (dgObsDom G 𝒟 X_T Y_T (LegDom := LegDom))) : ℝ :=
  dgPayTreeFactor G X_T Y_T F Q J A (fun v => (obs v).1) *
  dgOldCharFactor G X_T Y_T Q J A (fun v => (obs v).2.1) *
  ∏ g : RejPair G 𝒟 X_T Y_T, gadFactor g Q J A (fun v => (obs v).2.2 g)

/-- Exact polynomial expansion of `sumOverSet (Q \ J) ((dgModel F t).Q Q) obs` in powers of `t`! -/
lemma dgModel_Q_expand
    (F : ∀ e : DgE G X_T Y_T, HNTensor LegDom (dgInc G X_T Y_T e)) (t : ℝ)
    (hNonneg : ∀ v o l, 0 ≤ dgBase G 𝒟 X_T Y_T v o l + t * dgPert G 𝒟 X_T Y_T F v o l)
    (Q J : Finset V) (obs : ObsAssign (dgObsDom G 𝒟 X_T Y_T (LegDom := LegDom))) :
    sumOverSet (Q \ J) ((dgModel G 𝒟 X_T Y_T F t hNonneg).Q Q) obs =
      ∑ A ∈ (Q ∩ dgT G X_T Y_T).powerset, t ^ A.card * dgTerm G 𝒟 X_T Y_T F Q J A obs := by
  set T := dgT G X_T Y_T
  -- Step 1: Expand `M.Q Q o` into `∑ A ∈ (Q ∩ T).powerset, t ^ A.card * ...`!
  have hExpandQ : ∀ o : ObsAssign (dgObsDom G 𝒟 X_T Y_T (LegDom := LegDom)),
      (dgModel G 𝒟 X_T Y_T F t hNonneg).Q Q o =
      ∑ A ∈ (Q ∩ T).powerset, t ^ A.card *
        ((∑ l₁ : U → DgTreeLat G X_T Y_T LegDom,
            (∏ _u : U, ∏ e : DgE G X_T Y_T, ∏ _i : LegAssign LegDom (dgInc G X_T Y_T e), ((1 : ℝ) / 2)) *
            (∏ v ∈ Q \ A, (payCard G X_T Y_T LegDom v)⁻¹) *
            (∏ v ∈ A, (payCard G X_T Y_T LegDom v)⁻¹ *
              if hv : v ∈ T then
                localSiteF G X_T Y_T (dgSiteOf G X_T Y_T hv) (F (dgSiteOf G X_T Y_T hv)) v
                  (fun z => (o z).1) (fun u => l₁ u (dgSiteOf G X_T Y_T hv))
              else 0)) *
         ((∏ _v ∈ Q \ A, ((2 : ℝ) ^ Fintype.card V)⁻¹) *
          (∏ v ∈ A, ((2 : ℝ) ^ Fintype.card V)⁻¹ * oldChar G X_T Y_T v (fun z => (o z).2.1))) *
         (∏ g : RejPair G 𝒟 X_T Y_T,
           ∑ lg : U → GadLat g,
             (∏ _u : U, (∏ _e : GEdge g, ((1 : ℝ) / 2)) * (∏ _κ : GComp g, ((1 : ℝ) / 2))) *
             (∏ v ∈ Q \ A, gadBaseRow g v (fun z => (o z).2.2 g) lg) *
             (∏ v ∈ A, gadUnif g * gadMult g v (fun z => (o z).2.2 g) lg))) := by
    intro o
    unfold CausalModel.Q dgModel
    dsimp only
    -- Split `Q = (Q ∩ T) ∪ (Q \ T)` and expand `∏ v ∈ Q ∩ T, (dgBase + t * dgPert)`!
    have hQsplit : Q = (Q \ T) ∪ (Q ∩ T) := by
      ext v; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hQdisj : Disjoint (Q \ T) (Q ∩ T) := by
      rw [Finset.disjoint_left]; intro v h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    have hEachLat : ∀ lat : U → DgLatU G 𝒟 X_T Y_T LegDom,
        (∏ v ∈ Q, (dgBase G 𝒟 X_T Y_T v o lat + t * dgPert G 𝒟 X_T Y_T F v o lat)) *
          (∏ _u : U, dgPU_const G 𝒟 X_T Y_T (LegDom := LegDom)) =
        ∑ A ∈ (Q ∩ T).powerset, t ^ A.card *
          ((∏ _u : U, dgPU_const G 𝒟 X_T Y_T (LegDom := LegDom)) *
           (∏ v ∈ Q \ A, dgBase G 𝒟 X_T Y_T v o lat) *
           (∏ v ∈ A, dgPert G 𝒟 X_T Y_T F v o lat)) := by
      intro lat
      conv_lhs => rw [hQsplit, Finset.prod_union hQdisj]
      have hOutT : (∏ v ∈ Q \ T, (dgBase G 𝒟 X_T Y_T v o lat + t * dgPert G 𝒟 X_T Y_T F v o lat)) =
          ∏ v ∈ Q \ T, dgBase G 𝒟 X_T Y_T v o lat := by
        refine Finset.prod_congr rfl (fun v hv => ?_)
        have hvNotT : v ∉ T := (Finset.mem_sdiff.mp hv).2
        unfold dgPert; rw [dite_eq_right hvNotT, mul_zero, add_zero]
      have hAddC : (∏ v ∈ Q ∩ T, (dgBase G 𝒟 X_T Y_T v o lat + t * dgPert G 𝒟 X_T Y_T F v o lat)) =
          ∏ v ∈ Q ∩ T, (t * dgPert G 𝒟 X_T Y_T F v o lat + dgBase G 𝒟 X_T Y_T v o lat) :=
        Finset.prod_congr rfl (fun _ _ => add_comm _ _)
      rw [hOutT, hAddC, Finset.prod_add, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun A hA => ?_)
      have hAQT : A ⊆ Q ∩ T := Finset.mem_powerset.mp hA
      have hComb : (Q \ T) ∪ ((Q ∩ T) \ A) = Q \ A := by
        ext v; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        constructor
        · rintro (⟨hvQ, hvNotT⟩ | ⟨⟨hvQ, _⟩, hvNotA⟩)
          · exact ⟨hvQ, fun hvA => hvNotT (Finset.mem_inter.mp (hAQT hvA)).2⟩
          · exact ⟨hvQ, hvNotA⟩
        · rintro ⟨hvQ, hvNotA⟩
          by_cases hvT : v ∈ T
          · exact Or.inr ⟨⟨hvQ, hvT⟩, hvNotA⟩
          · exact Or.inl ⟨hvQ, hvT⟩
      have hDisj' : Disjoint (Q \ T) ((Q ∩ T) \ A) :=
        Disjoint.mono_right Finset.sdiff_subset hQdisj
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      calc (∏ v ∈ Q \ T, dgBase G 𝒟 X_T Y_T v o lat) *
            ((t ^ A.card * ∏ v ∈ A, dgPert G 𝒟 X_T Y_T F v o lat) *
              ∏ v ∈ (Q ∩ T) \ A, dgBase G 𝒟 X_T Y_T v o lat) *
            (∏ _u : U, dgPU_const G 𝒟 X_T Y_T (LegDom := LegDom))
          = t ^ A.card * ((∏ _u : U, dgPU_const G 𝒟 X_T Y_T (LegDom := LegDom)) *
            ((∏ v ∈ Q \ T, dgBase G 𝒟 X_T Y_T v o lat) *
              ∏ v ∈ (Q ∩ T) \ A, dgBase G 𝒟 X_T Y_T v o lat) *
            (∏ v ∈ A, dgPert G 𝒟 X_T Y_T F v o lat)) := by ring
        _ = t ^ A.card * ((∏ _u : U, dgPU_const G 𝒟 X_T Y_T (LegDom := LegDom)) *
            (∏ v ∈ Q \ A, dgBase G 𝒟 X_T Y_T v o lat) *
            (∏ v ∈ A, dgPert G 𝒟 X_T Y_T F v o lat)) := by
              rw [← Finset.prod_union hDisj', hComb]
    simp_rw [hEachLat]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun A hA => ?_)
    rw [← Finset.mul_sum]
    congr 1
    -- Split `lat : U → DgLatU` into `(l₁, l₂)` and factor `l₂` across `g : RejPair`!
    let eLat : (U → DgLatU G 𝒟 X_T Y_T LegDom) ≃
        (U → DgTreeLat G X_T Y_T LegDom) × (∀ g : RejPair G 𝒟 X_T Y_T, U → GadLat g) :=
      { toFun := fun l => (fun u => (l u).1, fun g u => (l u).2 g)
        invFun := fun p u => (p.1 u, fun g => p.2 g u)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hSumLat := Fintype.sum_equiv eLat
      (fun lat : U → DgLatU G 𝒟 X_T Y_T LegDom =>
        (∏ _u : U, dgPU_const G 𝒟 X_T Y_T (LegDom := LegDom)) *
        (∏ v ∈ Q \ A, dgBase G 𝒟 X_T Y_T v o lat) *
        (∏ v ∈ A, dgPert G 𝒟 X_T Y_T F v o lat))
      (fun p =>
        ((∏ _u : U, ∏ e : DgE G X_T Y_T, ∏ _i : LegAssign LegDom (dgInc G X_T Y_T e), ((1 : ℝ) / 2)) *
         (∏ v ∈ Q \ A, (payCard G X_T Y_T LegDom v)⁻¹) *
         (∏ v ∈ A, (payCard G X_T Y_T LegDom v)⁻¹ *
           if hv : v ∈ T then
             localSiteF G X_T Y_T (dgSiteOf G X_T Y_T hv) (F (dgSiteOf G X_T Y_T hv)) v
               (fun z => (o z).1) (fun u => p.1 u (dgSiteOf G X_T Y_T hv))
           else 0)) *
        ((∏ _v ∈ Q \ A, ((2 : ℝ) ^ Fintype.card V)⁻¹) *
         (∏ v ∈ A, ((2 : ℝ) ^ Fintype.card V)⁻¹ * oldChar G X_T Y_T v (fun z => (o z).2.1))) *
        (∏ g : RejPair G 𝒟 X_T Y_T,
          (∏ _u : U, (∏ _e : GEdge g, ((1 : ℝ) / 2)) * (∏ _κ : GComp g, ((1 : ℝ) / 2))) *
          (∏ v ∈ Q \ A, gadBaseRow g v (fun z => (o z).2.2 g) (p.2 g)) *
          (∏ v ∈ A, gadUnif g * gadMult g v (fun z => (o z).2.2 g) (p.2 g))))
      (fun lat => by
        have hAT : A ⊆ T := (Finset.mem_powerset.mp hA).trans Finset.inter_subset_right
        have hP : (∏ v ∈ A, dgPert G 𝒟 X_T Y_T F v o lat) =
            (∏ v ∈ A, (payCard G X_T Y_T LegDom v)⁻¹ *
              if hv : v ∈ T then
                localSiteF G X_T Y_T (dgSiteOf G X_T Y_T hv) (F (dgSiteOf G X_T Y_T hv)) v
                  (fun z => (o z).1) (fun u => (lat u).1 (dgSiteOf G X_T Y_T hv))
              else 0) *
            (∏ v ∈ A, ((2 : ℝ) ^ Fintype.card V)⁻¹ * oldChar G X_T Y_T v (fun z => (o z).2.1)) *
            (∏ g : RejPair G 𝒟 X_T Y_T, ∏ v ∈ A,
              gadUnif g * gadMult g v (fun z => (o z).2.2 g) (fun u => (lat u).2 g)) := by
          have hEach : ∀ v ∈ A, dgPert G 𝒟 X_T Y_T F v o lat =
              ((payCard G X_T Y_T LegDom v)⁻¹ *
                if hv : v ∈ T then
                  localSiteF G X_T Y_T (dgSiteOf G X_T Y_T hv) (F (dgSiteOf G X_T Y_T hv)) v
                    (fun z => (o z).1) (fun u => (lat u).1 (dgSiteOf G X_T Y_T hv))
                else 0) *
              (((2 : ℝ) ^ Fintype.card V)⁻¹ * oldChar G X_T Y_T v (fun z => (o z).2.1)) *
              (∏ g : RejPair G 𝒟 X_T Y_T, gadUnif g * gadMult g v (fun z => (o z).2.2 g) (fun u => (lat u).2 g)) := by
            intro v hvA
            have hvT : v ∈ T := hAT hvA
            unfold dgPert; rw [dite_eq_left hvT, dite_eq_left hvT]; ring
          rw [Finset.prod_congr rfl hEach, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_comm]
        have hB : (∏ v ∈ Q \ A, dgBase G 𝒟 X_T Y_T v o lat) =
            (∏ v ∈ Q \ A, (payCard G X_T Y_T LegDom v)⁻¹) *
            (∏ _v ∈ Q \ A, ((2 : ℝ) ^ Fintype.card V)⁻¹) *
            (∏ g : RejPair G 𝒟 X_T Y_T, ∏ v ∈ Q \ A,
              gadBaseRow g v (fun z => (o z).2.2 g) (fun u => (lat u).2 g)) := by
          unfold dgBase
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_comm]
        have hU : (∏ _u : U, dgPU_const G 𝒟 X_T Y_T (LegDom := LegDom)) =
            (∏ _u : U, ∏ e : DgE G X_T Y_T, ∏ _i : LegAssign LegDom (dgInc G X_T Y_T e), ((1 : ℝ) / 2)) *
            (∏ g : RejPair G 𝒟 X_T Y_T, ∏ _u : U,
              (∏ _e : GEdge g, ((1 : ℝ) / 2)) * (∏ _κ : GComp g, ((1 : ℝ) / 2))) := by
          unfold dgPU_const; rw [Finset.prod_mul_distrib]
          exact congrArg (_ * ·) Finset.prod_comm
        rw [hP, hB, hU]
        simp only [eLat, Equiv.coe_fn_mk, Finset.prod_mul_distrib]; ring)
    rw [hSumLat]
    rw [Fintype.sum_prod_type]
    have hSplitP : (∑ l₁ : U → DgTreeLat G X_T Y_T LegDom,
        ∑ l₂ : ∀ g : RejPair G 𝒟 X_T Y_T, U → GadLat g,
          ((∏ _u : U, ∏ e : DgE G X_T Y_T, ∏ _i : LegAssign LegDom (dgInc G X_T Y_T e), ((1 : ℝ) / 2)) *
           (∏ v ∈ Q \ A, (payCard G X_T Y_T LegDom v)⁻¹) *
           (∏ v ∈ A, (payCard G X_T Y_T LegDom v)⁻¹ *
             if hv : v ∈ T then
               localSiteF G X_T Y_T (dgSiteOf G X_T Y_T hv) (F (dgSiteOf G X_T Y_T hv)) v
                 (fun z => (o z).1) (fun u => l₁ u (dgSiteOf G X_T Y_T hv))
             else 0)) *
          ((∏ _v ∈ Q \ A, ((2 : ℝ) ^ Fintype.card V)⁻¹) *
           (∏ v ∈ A, ((2 : ℝ) ^ Fintype.card V)⁻¹ * oldChar G X_T Y_T v (fun z => (o z).2.1))) *
          (∏ g : RejPair G 𝒟 X_T Y_T,
            (∏ _u : U, (∏ _e : GEdge g, ((1 : ℝ) / 2)) * (∏ _κ : GComp g, ((1 : ℝ) / 2))) *
            (∏ v ∈ Q \ A, gadBaseRow g v (fun z => (o z).2.2 g) (l₂ g)) *
            (∏ v ∈ A, gadUnif g * gadMult g v (fun z => (o z).2.2 g) (l₂ g)))) =
        (∑ l₁ : U → DgTreeLat G X_T Y_T LegDom,
          (∏ _u : U, ∏ e : DgE G X_T Y_T, ∏ _i : LegAssign LegDom (dgInc G X_T Y_T e), ((1 : ℝ) / 2)) *
          (∏ v ∈ Q \ A, (payCard G X_T Y_T LegDom v)⁻¹) *
          (∏ v ∈ A, (payCard G X_T Y_T LegDom v)⁻¹ *
            if hv : v ∈ T then
              localSiteF G X_T Y_T (dgSiteOf G X_T Y_T hv) (F (dgSiteOf G X_T Y_T hv)) v
                (fun z => (o z).1) (fun u => l₁ u (dgSiteOf G X_T Y_T hv))
            else 0)) *
        ((∏ _v ∈ Q \ A, ((2 : ℝ) ^ Fintype.card V)⁻¹) *
         (∏ v ∈ A, ((2 : ℝ) ^ Fintype.card V)⁻¹ * oldChar G X_T Y_T v (fun z => (o z).2.1))) *
        (∑ l₂ : ∀ g : RejPair G 𝒟 X_T Y_T, U → GadLat g,
          ∏ g : RejPair G 𝒟 X_T Y_T,
            (∏ _u : U, (∏ _e : GEdge g, ((1 : ℝ) / 2)) * (∏ _κ : GComp g, ((1 : ℝ) / 2))) *
            (∏ v ∈ Q \ A, gadBaseRow g v (fun z => (o z).2.2 g) (l₂ g)) *
            (∏ v ∈ A, gadUnif g * gadMult g v (fun z => (o z).2.2 g) (l₂ g))) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun l₁ _ => ?_)
      rw [Finset.mul_sum]
    rw [hSplitP,
        ← Fintype.prod_sum (fun (g : RejPair G 𝒟 X_T Y_T) (lg : U → GadLat g) =>
          (∏ _u : U, (∏ _e : GEdge g, ((1 : ℝ) / 2)) * (∏ _κ : GComp g, ((1 : ℝ) / 2))) *
          (∏ v ∈ Q \ A, gadBaseRow g v (fun z => (o z).2.2 g) lg) *
          (∏ v ∈ A, gadUnif g * gadMult g v (fun z => (o z).2.2 g) lg))]
  rw [sumOverSet_congr (fun o _ => hExpandQ o)]
  -- Swap `sumOverSet (Q \ J)` and `∑ A ∈ (Q ∩ T).powerset`!
  have hSwap : sumOverSet (Q \ J) (fun o : ObsAssign (dgObsDom G 𝒟 X_T Y_T (LegDom := LegDom)) =>
      ∑ A ∈ (Q ∩ T).powerset, t ^ A.card *
      ((∑ l₁ : U → DgTreeLat G X_T Y_T LegDom,
          (∏ _u : U, ∏ e : DgE G X_T Y_T, ∏ _i : LegAssign LegDom (dgInc G X_T Y_T e), ((1 : ℝ) / 2)) *
          (∏ v ∈ Q \ A, (payCard G X_T Y_T LegDom v)⁻¹) *
          (∏ v ∈ A, (payCard G X_T Y_T LegDom v)⁻¹ *
            if hv : v ∈ T then
              localSiteF G X_T Y_T (dgSiteOf G X_T Y_T hv) (F (dgSiteOf G X_T Y_T hv)) v
                (fun z => (o z).1) (fun u => l₁ u (dgSiteOf G X_T Y_T hv))
            else 0)) *
       ((∏ _v ∈ Q \ A, ((2 : ℝ) ^ Fintype.card V)⁻¹) *
        (∏ v ∈ A, ((2 : ℝ) ^ Fintype.card V)⁻¹ * oldChar G X_T Y_T v (fun z => (o z).2.1))) *
       (∏ g : RejPair G 𝒟 X_T Y_T,
         ∑ lg : U → GadLat g,
           (∏ _u : U, (∏ _e : GEdge g, ((1 : ℝ) / 2)) * (∏ _κ : GComp g, ((1 : ℝ) / 2))) *
           (∏ v ∈ Q \ A, gadBaseRow g v (fun z => (o z).2.2 g) lg) *
           (∏ v ∈ A, gadUnif g * gadMult g v (fun z => (o z).2.2 g) lg)))) obs =
      ∑ A ∈ (Q ∩ T).powerset, t ^ A.card *
        sumOverSet (Q \ J) (fun o : ObsAssign (dgObsDom G 𝒟 X_T Y_T (LegDom := LegDom)) =>
          (∑ l₁ : U → DgTreeLat G X_T Y_T LegDom,
            (∏ _u : U, ∏ e : DgE G X_T Y_T, ∏ _i : LegAssign LegDom (dgInc G X_T Y_T e), ((1 : ℝ) / 2)) *
            (∏ v ∈ Q \ A, (payCard G X_T Y_T LegDom v)⁻¹) *
            (∏ v ∈ A, (payCard G X_T Y_T LegDom v)⁻¹ *
              if hv : v ∈ T then
                localSiteF G X_T Y_T (dgSiteOf G X_T Y_T hv) (F (dgSiteOf G X_T Y_T hv)) v
                  (fun z => (o z).1) (fun u => l₁ u (dgSiteOf G X_T Y_T hv))
              else 0)) *
          ((∏ _v ∈ Q \ A, ((2 : ℝ) ^ Fintype.card V)⁻¹) *
           (∏ v ∈ A, ((2 : ℝ) ^ Fintype.card V)⁻¹ * oldChar G X_T Y_T v (fun z => (o z).2.1))) *
          (∏ g : RejPair G 𝒟 X_T Y_T,
            ∑ lg : U → GadLat g,
              (∏ _u : U, (∏ _e : GEdge g, ((1 : ℝ) / 2)) * (∏ _κ : GComp g, ((1 : ℝ) / 2))) *
              (∏ v ∈ Q \ A, gadBaseRow g v (fun z => (o z).2.2 g) lg) *
              (∏ v ∈ A, gadUnif g * gadMult g v (fun z => (o z).2.2 g) lg))) obs := by
    unfold sumOverSet; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun A _ => by rw [← Finset.mul_sum])
  rw [hSwap]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  congr 1
  rw [sumOverSet_prod3_factor (Q \ J)
    (f₀ := fun pay => ∑ l₁ : U → DgTreeLat G X_T Y_T LegDom,
      (∏ _u : U, ∏ e : DgE G X_T Y_T, ∏ _i : LegAssign LegDom (dgInc G X_T Y_T e), ((1 : ℝ) / 2)) *
      (∏ v ∈ Q \ A, (payCard G X_T Y_T LegDom v)⁻¹) *
      (∏ v ∈ A, (payCard G X_T Y_T LegDom v)⁻¹ *
        if hv : v ∈ T then
          localSiteF G X_T Y_T (dgSiteOf G X_T Y_T hv) (F (dgSiteOf G X_T Y_T hv)) v
            pay (fun u => l₁ u (dgSiteOf G X_T Y_T hv))
        else 0))
    (f₁ := fun b => (∏ _v ∈ Q \ A, ((2 : ℝ) ^ Fintype.card V)⁻¹) *
      (∏ v ∈ A, ((2 : ℝ) ^ Fintype.card V)⁻¹ * oldChar G X_T Y_T v b))
    (f₂ := fun s : V → (∀ g : RejPair G 𝒟 X_T Y_T, GadObs g) => ∏ g : RejPair G 𝒟 X_T Y_T,
      ∑ lg : U → GadLat g,
        (∏ _u : U, (∏ _e : GEdge g, ((1 : ℝ) / 2)) * (∏ _κ : GComp g, ((1 : ℝ) / 2))) *
        (∏ v ∈ Q \ A, gadBaseRow g v (fun z => s z g) lg) *
        (∏ v ∈ A, gadUnif g * gadMult g v (fun z => s z g) lg))]
  unfold dgTerm dgPayTreeFactor dgOldCharFactor gadFactor
  rw [sumOn_pi_prod (Q \ J) (fun g s =>
    ∑ lg : U → GadLat g,
      (∏ _u : U, (∏ _e : GEdge g, ((1 : ℝ) / 2)) * (∏ _κ : GComp g, ((1 : ℝ) / 2))) *
      (∏ v ∈ Q \ A, gadBaseRow g v s lg) *
      (∏ v ∈ A, gadUnif g * gadMult g v s lg)) (fun v => (obs v).2.2)]

/-- Evaluating the tree-latent average inside `dgPayTreeFactor` via `treeLabel_expect_eq_fullFactor`! -/
lemma dgPayTreeFactor_eval_lat
    (F : ∀ e : DgE G X_T Y_T, HNTensor LegDom (dgInc G X_T Y_T e))
    {Q J A : Finset V} (hAQ : A ⊆ Q) (hAT : A ⊆ dgT G X_T Y_T)
    (basePay : ∀ v : V, PayDom G X_T Y_T LegDom v) :
    dgPayTreeFactor G X_T Y_T F Q J A basePay =
      (∏ v ∈ Q, (payCard G X_T Y_T LegDom v)⁻¹) *
      sumOn (Q \ J) (fun pay =>
        ∏ e : DgE G X_T Y_T,
          if A ∩ dgF e = ∅ then 1
          else if A ∩ dgF e = dgF e then F e (actualLeg G X_T Y_T e pay)
          else 0) basePay := by
  unfold dgPayTreeFactor
  have hQcomb : (∏ v ∈ Q \ A, (payCard G X_T Y_T LegDom v)⁻¹) *
      (∏ v ∈ A, (payCard G X_T Y_T LegDom v)⁻¹) = ∏ v ∈ Q, (payCard G X_T Y_T LegDom v)⁻¹ := by
    rw [← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hAQ]
  have hPartA : A = Finset.univ.biUnion (fun e : DgE G X_T Y_T => A ∩ dgF e) := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    constructor
    · intro hvA
      have hvT := hAT hvA
      rw [← dgF_biUnion_univ G X_T Y_T] at hvT
      rcases Finset.mem_biUnion.mp hvT with ⟨e, _, hve⟩
      exact ⟨e, hvA, hve⟩
    · rintro ⟨_, hvA, _⟩; exact hvA
  have hPW : ((Finset.univ : Finset (DgE G X_T Y_T)) : Set (DgE G X_T Y_T)).PairwiseDisjoint (fun e => A ∩ dgF e) := by
    intro e₁ _ e₂ _ hne
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
      (dgF_pairwise_disjoint G X_T Y_T e₁ e₂ hne)
  have hInner : ∀ pay : ∀ v : V, PayDom G X_T Y_T LegDom v,
      (∑ l₁ : U → DgTreeLat G X_T Y_T LegDom,
        (∏ _u : U, ∏ e : DgE G X_T Y_T, ∏ _i : LegAssign LegDom (dgInc G X_T Y_T e), ((1 : ℝ) / 2)) *
        (∏ v ∈ Q \ A, (payCard G X_T Y_T LegDom v)⁻¹) *
        (∏ v ∈ A, (payCard G X_T Y_T LegDom v)⁻¹ *
          if hv : v ∈ dgT G X_T Y_T then
            localSiteF G X_T Y_T (dgSiteOf G X_T Y_T hv) (F (dgSiteOf G X_T Y_T hv)) v
              pay (fun u => l₁ u (dgSiteOf G X_T Y_T hv))
          else 0)) =
      (∏ v ∈ Q, (payCard G X_T Y_T LegDom v)⁻¹) *
      ∏ e : DgE G X_T Y_T,
        if A ∩ dgF e = ∅ then 1
        else if A ∩ dgF e = dgF e then F e (actualLeg G X_T Y_T e pay)
        else 0 := by
    intro pay
    let eComm : (U → DgTreeLat G X_T Y_T LegDom) ≃
        (∀ e : DgE G X_T Y_T, U → LegAssign LegDom (dgInc G X_T Y_T e) → Bool) :=
      Equiv.piComm (fun (_ : U) (e : DgE G X_T Y_T) => LegAssign LegDom (dgInc G X_T Y_T e) → Bool)
    have hSiteProd : ∀ l₁ : U → DgTreeLat G X_T Y_T LegDom,
        (∏ v ∈ A, if hv : v ∈ dgT G X_T Y_T then
            localSiteF G X_T Y_T (dgSiteOf G X_T Y_T hv) (F (dgSiteOf G X_T Y_T hv)) v
              pay (fun u => l₁ u (dgSiteOf G X_T Y_T hv))
          else 0) =
        ∏ e : DgE G X_T Y_T, ∏ v ∈ A ∩ dgF e,
          localSiteF G X_T Y_T e (F e) v pay (eComm l₁ e) := by
      intro l₁
      conv_lhs => rw [hPartA, Finset.prod_biUnion hPW]
      refine Finset.prod_congr rfl (fun e _ => Finset.prod_congr rfl (fun v hv => ?_))
      have hvT : v ∈ dgT G X_T Y_T := hAT (Finset.mem_inter.mp hv).1
      rw [dite_eq_left hvT]
      have hSite : dgSiteOf G X_T Y_T hvT = e := dgSiteOf_eq_of_mem G X_T Y_T (Finset.mem_inter.mp hv).2
      have hApp : ∀ (e₁ e₂ : DgE G X_T Y_T), e₁ = e₂ →
          localSiteF G X_T Y_T e₁ (F e₁) v pay (fun u => l₁ u e₁) =
          localSiteF G X_T Y_T e₂ (F e₂) v pay (eComm l₁ e₂) := fun e₁ e₂ h => by subst h; rfl
      exact hApp _ _ hSite
    have hPull : ∀ l₁ : U → DgTreeLat G X_T Y_T LegDom,
        (∏ _u : U, ∏ e : DgE G X_T Y_T, ∏ _i : LegAssign LegDom (dgInc G X_T Y_T e), ((1 : ℝ) / 2)) *
        (∏ v ∈ Q \ A, (payCard G X_T Y_T LegDom v)⁻¹) *
        (∏ v ∈ A, (payCard G X_T Y_T LegDom v)⁻¹ *
          if hv : v ∈ dgT G X_T Y_T then
            localSiteF G X_T Y_T (dgSiteOf G X_T Y_T hv) (F (dgSiteOf G X_T Y_T hv)) v
              pay (fun u => l₁ u (dgSiteOf G X_T Y_T hv))
          else 0) =
        (∏ v ∈ Q, (payCard G X_T Y_T LegDom v)⁻¹) *
        ∏ e : DgE G X_T Y_T,
          ((∏ _u : U, ∏ _i : LegAssign LegDom (dgInc G X_T Y_T e), ((1 : ℝ) / 2)) *
           ∏ v ∈ A ∩ dgF e, localSiteF G X_T Y_T e (F e) v pay (eComm l₁ e)) := by
      intro l₁
      rw [Finset.prod_mul_distrib, hSiteProd l₁, Finset.prod_mul_distrib]
      have hSw : (∏ _u : U, ∏ e : DgE G X_T Y_T, ∏ _i : LegAssign LegDom (dgInc G X_T Y_T e), ((1 : ℝ) / 2)) =
          ∏ e : DgE G X_T Y_T, ∏ _u : U, ∏ _i : LegAssign LegDom (dgInc G X_T Y_T e), ((1 : ℝ) / 2) :=
        Finset.prod_comm
      rw [hSw]
      calc _ = ((∏ v ∈ Q \ A, (payCard G X_T Y_T LegDom v)⁻¹) * (∏ v ∈ A, (payCard G X_T Y_T LegDom v)⁻¹)) *
              ((∏ e : DgE G X_T Y_T, ∏ _u : U, ∏ _i : LegAssign LegDom (dgInc G X_T Y_T e), ((1 : ℝ) / 2)) *
               ∏ e : DgE G X_T Y_T, ∏ v ∈ A ∩ dgF e, localSiteF G X_T Y_T e (F e) v pay (eComm l₁ e)) := by ring
        _ = _ := by rw [hQcomb]
    simp_rw [hPull, ← Finset.mul_sum]
    refine congrArg ((∏ v ∈ Q, (payCard G X_T Y_T LegDom v)⁻¹) * ·) ?_
    rw [Fintype.sum_equiv eComm _ (fun y : ∀ e : DgE G X_T Y_T, U → LegAssign LegDom (dgInc G X_T Y_T e) → Bool =>
      ∏ e : DgE G X_T Y_T, ((∏ _u : U, ∏ _i : LegAssign LegDom (dgInc G X_T Y_T e), ((1 : ℝ) / 2)) *
        ∏ v ∈ A ∩ dgF e, localSiteF G X_T Y_T e (F e) v pay (y e))) (fun _ => rfl)]
    rw [← Fintype.prod_sum (fun (e : DgE G X_T Y_T) (ye : U → LegAssign LegDom (dgInc G X_T Y_T e) → Bool) =>
      (∏ _u : U, ∏ _i : LegAssign LegDom (dgInc G X_T Y_T e), ((1 : ℝ) / 2)) *
        ∏ v ∈ A ∩ dgF e, localSiteF G X_T Y_T e (F e) v pay ye)]
    refine Finset.prod_congr rfl (fun e _ => ?_)
    exact treeLabel_expect_eq_fullFactor G X_T Y_T e (F e) (A ∩ dgF e) Finset.inter_subset_right pay
  rw [sumOn_congr (fun pay _ => hInner pay), sumOn_mul_const_left (fun _ _ => rfl)]

/-- For a surviving site union `A = A_E.biUnion dgF` on premise `p = (O, Y)`, `dgPayTreeFactor`
equals a model-independent constant times `evalSubTN` on `(A_E, dgOpen A_E C)`! -/
lemma dgPayTreeFactor_survives_eq
    (F : ∀ e : DgE G X_T Y_T, HNTensor LegDom (dgInc G X_T Y_T e))
    {p : Finset V × Finset V} {A_E : Finset (DgE G X_T Y_T)}
    (hS : DgSurvives G X_T Y_T p A_E)
    (basePay : ∀ v : V, PayDom G X_T Y_T LegDom v) :
    let W := dgW G X_T Y_T
    let Q := W \ p.2
    let J := p.1 ∩ W
    let A := A_E.biUnion dgF
    let C := A ∩ J
    let O := dgOpen G X_T Y_T A_E C
    dgPayTreeFactor G X_T Y_T F Q J A basePay =
      (∏ v ∈ Q, (payCard G X_T Y_T LegDom v)⁻¹) *
      ((∏ v ∈ (Q \ J) \ (A \ C), Fintype.card (PayDom G X_T Y_T LegDom v) : ℕ) : ℝ) *
      evalSubTN (dgInc G X_T Y_T) F A_E O (fun l => projPay G X_T Y_T l.1 basePay) := by
  intro W Q J A C O
  rw [dgPayTreeFactor_eval_lat G X_T Y_T F hS.2.1 (dgSurvives_A_sub_T A_E) basePay]
  -- Simplify the product over `e : DgE` to `∏ e ∈ A_E, F e (actualLeg e pay)`:
  have hProdAE : ∀ pay : ∀ v : V, PayDom G X_T Y_T LegDom v,
      (∏ e : DgE G X_T Y_T,
        if A ∩ dgF e = ∅ then 1
        else if A ∩ dgF e = dgF e then F e (actualLeg G X_T Y_T e pay)
        else 0) =
      ∏ e ∈ A_E, F e (actualLeg G X_T Y_T e pay) := by
    intro pay
    have hEach : ∀ e : DgE G X_T Y_T,
        (if A ∩ dgF e = ∅ then (1 : ℝ)
         else if A ∩ dgF e = dgF e then F e (actualLeg G X_T Y_T e pay)
         else 0) =
        if e ∈ A_E then F e (actualLeg G X_T Y_T e pay) else 1 := by
      intro e
      by_cases he : e ∈ A_E
      · have hInter : A ∩ dgF e = dgF e :=
          Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem dgF he)
        have hNe : A ∩ dgF e ≠ ∅ := by
          rw [hInter]; exact Finset.nonempty_iff_ne_empty.mp (dgF_isSingleCComp e).1
        rw [ite_eq_right hNe, ite_eq_left hInter, ite_eq_left he]
      · have hInter : A ∩ dgF e = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro v hv
          obtain ⟨hvA, hve⟩ := Finset.mem_inter.mp hv
          rcases Finset.mem_biUnion.mp hvA with ⟨e', he', hve'⟩
          exact Finset.disjoint_left.mp (dgF_pairwise_disjoint G X_T Y_T e' e (fun h => he (h ▸ he'))) hve' hve
        rw [ite_eq_left hInter, ite_eq_right he]
    simp_rw [hEach]
    rw [Finset.prod_ite_mem Finset.univ A_E, Finset.univ_inter]
  rw [sumOn_congr (fun pay _ => hProdAE pay)]
  -- Split `Q \ J = ((Q \ J) \ (A \ C)) ∪ (A \ C)` (disjoint)!
  have hAC_sub_QJ : A \ C ⊆ Q \ J := by
    intro v hv
    obtain ⟨hvA, hvNotC⟩ := Finset.mem_sdiff.mp hv
    exact Finset.mem_sdiff.mpr ⟨hS.2.1 hvA, fun hvJ => hvNotC (Finset.mem_inter.mpr ⟨hvA, hvJ⟩)⟩
  have hSplit : Q \ J = ((Q \ J) \ (A \ C)) ∪ (A \ C) := (Finset.sdiff_union_of_subset hAC_sub_QJ).symm
  conv_lhs => rw [hSplit, sumOn_union_disjoint Finset.sdiff_disjoint]
  -- Evaluate the inner `sumOn (A \ C)` for ANY `pay'` agreeing with `basePay` outside `(Q \ J) \ (A \ C)`!
  have hInnerEval : ∀ pay' : ∀ v : V, PayDom G X_T Y_T LegDom v,
      (∀ v ∈ Finset.univ \ ((Q \ J) \ (A \ C)), pay' v = basePay v) →
      sumOn (A \ C) (fun pay => ∏ e ∈ A_E, F e (actualLeg G X_T Y_T e pay)) pay' =
      evalSubTN (dgInc G X_T Y_T) F A_E O (fun l => projPay G X_T Y_T l.1 basePay) := by
    intro pay' hpay'
    unfold sumOn evalSubTN
    set WA : Finset (DgL G X_T Y_T) := (A_E.biUnion (dgInc G X_T Y_T)) \ O
    have hWA_mem : ∀ l : DgL G X_T Y_T, l ∈ WA ↔ l.1 ∈ A \ C := by
      intro l
      have h1 := dgOpen_internal_eq hS
      constructor
      · intro hl
        have hv : l.1 ∈ WA.biUnion dgI := Finset.mem_biUnion.mpr ⟨l, hl, Finset.mem_singleton_self l.1⟩
        exact h1 ▸ hv
      · intro hv
        have hv' : l.1 ∈ WA.biUnion dgI := h1.symm ▸ hv
        rcases Finset.mem_biUnion.mp hv' with ⟨l', hl', hEq⟩
        have hll : l' = l := Subtype.ext (Finset.mem_singleton.mp hEq).symm
        exact hll ▸ hl'
    refine Finset.sum_bij
      (fun pay _ l => projPay G X_T Y_T l.1 pay)
      (fun _ _ => Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ hEq => by
        funext v
        by_cases hv : v ∈ A \ C
        · have hvH : v ∈ dgH G X_T Y_T := dgSurvives_sdiff_sub_H hS hv
          let l : DgL G X_T Y_T := ⟨v, hvH⟩
          have hl : l ∈ WA := (hWA_mem l).mpr hv
          have h1 := congrFun hEq ⟨l, hl⟩
          dsimp only [projPay] at h1
          exact eq_of_heq ((cast_heq (by dsimp only [PayDom]; rw [dite_eq_left hvH]) (p₁ v)).symm.trans
            ((heq_of_eq h1).trans (cast_heq (by dsimp only [PayDom]; rw [dite_eq_left hvH]) (p₂ v))))
        · exact ((Finset.mem_filter.mp hp₁).2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)).trans
            ((Finset.mem_filter.mp hp₂).2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)).symm)
      (fun w _ => by
        let p : ∀ v : V, PayDom G X_T Y_T LegDom v := fun v =>
          if hv : v ∈ A \ C then
            cast (show LegDom ⟨v, dgSurvives_sdiff_sub_H hS hv⟩ = PayDom G X_T Y_T LegDom v by
                dsimp only [PayDom]; rw [dite_eq_left (dgSurvives_sdiff_sub_H hS hv)])
              (w ⟨⟨v, dgSurvives_sdiff_sub_H hS hv⟩, (hWA_mem ⟨v, dgSurvives_sdiff_sub_H hS hv⟩).mpr hv⟩)
          else pay' v
        refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩, ?_⟩
        · dsimp only [p]; exact dite_eq_right (Finset.mem_sdiff.mp hv).2
        · funext l
          have hlAC : l.1.1 ∈ A \ C := (hWA_mem l.1).mp l.2
          dsimp only [projPay, p]
          rw [dite_eq_left hlAC, cast_cast, cast_eq])
      (fun pay hpay => by
        rw [← Finset.prod_coe_sort A_E]
        refine Finset.prod_congr rfl (fun e _ => ?_)
        congr 1; funext l
        by_cases hlO : l.1 ∈ O
        · rw [dite_eq_left hlO]
          have hlNotAC : l.1.1 ∉ A \ C := fun h => (Finset.mem_filter.mp hlO).2 h
          have hlNotOut : l.1.1 ∉ (Q \ J) \ (A \ C) := by
            intro hmem
            have hlQJ : l.1.1 ∈ Q \ J := (Finset.mem_sdiff.mp hmem).1
            have hlFP : l.1.1 ∈ dgF e.1 ∪ TransferCalculus.paSet G (dgF e.1) := (Finset.mem_filter.mp l.2).2
            have hlA : l.1.1 ∈ A := by
              rcases Finset.mem_union.mp hlFP with hF | hPa
              · exact Finset.mem_biUnion.mpr ⟨e.1, e.2, hF⟩
              · rcases (Finset.mem_filter.mp hPa).2 with ⟨c, hcF, hdir⟩
                exact dgSurvives_no_hidden_parent hS hlQJ (Finset.mem_biUnion.mpr ⟨e.1, e.2, hcF⟩) hdir
            exact hlNotAC (Finset.mem_sdiff.mpr ⟨hlA, fun hC => (Finset.mem_sdiff.mp hlQJ).2 (Finset.mem_inter.mp hC).2⟩)
          have h1 : pay l.1.1 = pay' l.1.1 :=
            (Finset.mem_filter.mp hpay).2 l.1.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hlNotAC⟩)
          have h2 : pay' l.1.1 = basePay l.1.1 :=
            hpay' l.1.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hlNotOut⟩)
          dsimp only [actualLeg, projPay]
          rw [h1, h2]
        · rw [dite_eq_right hlO]; rfl)
  rw [sumOn_congr hInnerEval, sumOn_const]; ring

/-- At the full target `(T, X_T, T)`, `dgPayTreeFactor` equals `(∏ v ∈ T, (payCard v)⁻¹) * evalFullTN`! -/
lemma dgPayTreeFactor_target_eq
    (F : ∀ e : DgE G X_T Y_T, HNTensor LegDom (dgInc G X_T Y_T e))
    (basePay : ∀ v : V, PayDom G X_T Y_T LegDom v) :
    dgPayTreeFactor G X_T Y_T F (dgT G X_T Y_T) X_T (dgT G X_T Y_T) basePay =
      (∏ v ∈ dgT G X_T Y_T, (payCard G X_T Y_T LegDom v)⁻¹) *
      evalFullTN (dgInc G X_T Y_T) F ∅ emptyLegAssign := by
  rw [dgPayTreeFactor_eval_lat G X_T Y_T F Finset.Subset.rfl Finset.Subset.rfl basePay]
  congr 1
  have hEach : ∀ (pay : ∀ v : V, PayDom G X_T Y_T LegDom v) (e : DgE G X_T Y_T),
      (if dgT G X_T Y_T ∩ dgF e = ∅ then (1 : ℝ)
       else if dgT G X_T Y_T ∩ dgF e = dgF e then F e (actualLeg G X_T Y_T e pay)
       else 0) = F e (actualLeg G X_T Y_T e pay) := by
    intro pay e
    have hInter : dgT G X_T Y_T ∩ dgF e = dgF e :=
      Finset.inter_eq_right.mpr (dgSurvives_A_sub_T {e} |> fun h => by simpa using h)
    have hNe : dgT G X_T Y_T ∩ dgF e ≠ ∅ := by
      rw [hInter]; exact Finset.nonempty_iff_ne_empty.mp (dgF_isSingleCComp e).1
    rw [ite_eq_right hNe, ite_eq_left hInter]
  simp_rw [hEach]
  unfold sumOn evalFullTN evalSubTN
  have hFullW : Finset.univ.biUnion (dgInc G X_T Y_T) \ (∅ : Finset (DgL G X_T Y_T)) = Finset.univ := by
    rw [Finset.sdiff_empty, dgInc_biUnion_univ]
  refine Finset.sum_bij
    (fun pay _ l => projPay G X_T Y_T l.1 pay)
    (fun _ _ => Finset.mem_univ _)
    (fun p₁ hp₁ p₂ hp₂ hEq => by
      funext v
      by_cases hv : v ∈ dgH G X_T Y_T
      · let l : DgL G X_T Y_T := ⟨v, hv⟩
        have hl : l ∈ Finset.univ.biUnion (dgInc G X_T Y_T) \ ∅ := hFullW ▸ Finset.mem_univ l
        have h1 := congrFun hEq ⟨l, hl⟩
        dsimp only [projPay] at h1
        exact eq_of_heq ((cast_heq (by dsimp only [PayDom]; rw [dite_eq_left hv]) (p₁ v)).symm.trans
          ((heq_of_eq h1).trans (cast_heq (by dsimp only [PayDom]; rw [dite_eq_left hv]) (p₂ v))))
      · exact ((Finset.mem_filter.mp hp₁).2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)).trans
          ((Finset.mem_filter.mp hp₂).2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)).symm)
    (fun w _ => by
      let p : ∀ v : V, PayDom G X_T Y_T LegDom v := fun v =>
        if hv : v ∈ dgH G X_T Y_T then
          let lv : DgL G X_T Y_T := ⟨v, hv⟩
          cast (show LegDom lv = PayDom G X_T Y_T LegDom v by
              dsimp only [PayDom]; rw [dite_eq_left hv])
            (w ⟨lv, hFullW ▸ Finset.mem_univ lv⟩)
        else basePay v
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩, ?_⟩
      · dsimp only [p]; exact dite_eq_right (Finset.mem_sdiff.mp hv).2
      · funext l
        dsimp only [projPay, p]
        rw [dite_eq_left l.1.2, cast_cast, cast_eq])
    (fun pay _ => by
      rw [← Finset.prod_coe_sort Finset.univ]
      refine Finset.prod_congr rfl (fun e _ => ?_)
      congr 1)

/-- **Headline 4a (`districtGuard_topCoeff_eq_pos_mul`)**: The top-degree (`|T|`) coefficient
of the target difference polynomial at `obs*` is a strictly positive scalar times the full
tensor contraction difference `evalFullTN T₁ ∅ - evalFullTN T₂ ∅`! -/
theorem districtGuard_topCoeff_eq_pos_mul
    (T₁ T₂ : ∀ e : DgE G X_T Y_T, HNTensor LegDom (dgInc G X_T Y_T e)) :
    let obsStar : ObsAssign (dgObsDom G 𝒟 X_T Y_T (LegDom := LegDom)) :=
      fun v => (Classical.arbitrary (PayDom G X_T Y_T LegDom v), fun _ => true,
        fun _ => (true, fun _ => true, fun _ => true, fun _ => true))
    ∃ C_pos : ℝ, 0 < C_pos ∧
      dgTerm G 𝒟 X_T Y_T T₁ (dgT G X_T Y_T) X_T (dgT G X_T Y_T) obsStar -
      dgTerm G 𝒟 X_T Y_T T₂ (dgT G X_T Y_T) X_T (dgT G X_T Y_T) obsStar =
      C_pos * (evalFullTN (dgInc G X_T Y_T) T₁ ∅ emptyLegAssign -
               evalFullTN (dgInc G X_T Y_T) T₂ ∅ emptyLegAssign) := by
  intro obsStar
  set T := dgT G X_T Y_T
  let C_pos : ℝ :=
    (∏ v ∈ T, (payCard G X_T Y_T LegDom v)⁻¹) *
    dgOldCharFactor G X_T Y_T T X_T T (fun _ _ => true) *
    ∏ g : RejPair G 𝒟 X_T Y_T, gadFactor g T X_T T
      (fun _ => (true, fun _ => true, fun _ => true, fun _ => true))
  refine ⟨C_pos, ?_, ?_⟩
  · refine mul_pos (mul_pos ?_ ?_) ?_
    · refine Finset.prod_pos (fun v _ => ?_)
      rw [← payCard_eq_card]; exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    · exact sumOldChar_target_pos G X_T Y_T
    · exact Finset.prod_pos (fun g _ => gadFactor_target_pos g)
  · unfold dgTerm
    rw [dgPayTreeFactor_target_eq G X_T Y_T T₁, dgPayTreeFactor_target_eq G X_T Y_T T₂]
    dsimp only [C_pos, obsStar]
    ring

end FullModelBuild

/-- Non-singleton all-finite-domain SEM identifiability (`∀ v, 2 ≤ |D.Dom v|`). -/
def PGIdentifiableNonSingleton (G : SemiMarkovianGraph V U)
    (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V) : Prop :=
  ∀ (D : ObsDomain V), (∀ v : V, 2 ≤ Fintype.card (D.Dom v)) → PGIdentifiableOn G D 𝒟 X Y

/-- Non-singleton all-finite-domain cross-scope identifiability (`∀ v, 2 ≤ |D.Dom v|`). -/
def CrossScopeIdentifiableNonSingleton (G : SemiMarkovianGraph V U)
    (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V) : Prop :=
  ∀ (D : ObsDomain V), (∀ v : V, 2 ≤ Fintype.card (D.Dom v)) → CrossScopeIdentifiableOn G D 𝒟 X Y

/-- Monomial-level premise agreement for `dgTerm` when `T₁, T₂` agree on `districtGuardPrem`. -/
private lemma dgTerm_premise_agree
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X_T Y_T : Finset V} (hD : ∀ p ∈ 𝒟, Disjoint p.1 p.2)
    {LegDom : DgL G X_T Y_T → Type} [∀ l, Fintype (LegDom l)] [∀ l, DecidableEq (LegDom l)]
    [∀ l, Nonempty (LegDom l)]
    (T₁ T₂ : ∀ e : DgE G X_T Y_T, HNTensor LegDom (dgInc G X_T Y_T e))
    (hPrem : ∀ q ∈ districtGuardPrem G 𝒟 X_T Y_T,
      evalSubTN (dgInc G X_T Y_T) T₁ q.1 q.2 = evalSubTN (dgInc G X_T Y_T) T₂ q.1 q.2)
    {p : Finset V × Finset V} (hp : p ∈ 𝒟)
    {A : Finset V} (hA : A ∈ ((dgW G X_T Y_T \ p.2) ∩ dgT G X_T Y_T).powerset)
    (obs : ObsAssign (dgObsDom G 𝒟 X_T Y_T (LegDom := LegDom))) :
    dgTerm G 𝒟 X_T Y_T T₁ (dgW G X_T Y_T \ p.2) (p.1 ∩ dgW G X_T Y_T) A obs =
      dgTerm G 𝒟 X_T Y_T T₂ (dgW G X_T Y_T \ p.2) (p.1 ∩ dgW G X_T Y_T) A obs := by
  set W := dgW G X_T Y_T
  set T := dgT G X_T Y_T
  have hAQT : A ⊆ (W \ p.2) ∩ T := Finset.mem_powerset.mp hA
  have hAQ : A ⊆ W \ p.2 := hAQT.trans Finset.inter_subset_left
  have hAT : A ⊆ T := hAQT.trans Finset.inter_subset_right
  by_cases hWhole : ∀ e : DgE G X_T Y_T, A ∩ dgF e = ∅ ∨ A ∩ dgF e = dgF e
  · let A_E : Finset (DgE G X_T Y_T) := Finset.univ.filter (fun e => A ∩ dgF e = dgF e)
    have hA_eq : A = A_E.biUnion dgF := by
      ext v; simp only [A_E, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hvA
        have hvT : v ∈ dgT G X_T Y_T := hAT hvA
        rw [← dgF_biUnion_univ G X_T Y_T] at hvT
        rcases Finset.mem_biUnion.mp hvT with ⟨e, _, hve⟩
        refine ⟨e, ?_, hve⟩
        rcases hWhole e with hEmp | hFull
        · exfalso; exact Finset.notMem_empty v (hEmp ▸ Finset.mem_inter.mpr ⟨hvA, hve⟩)
        · exact hFull
      · rintro ⟨e, hEq, hve⟩
        exact (Finset.mem_inter.mp (hEq.symm ▸ hve)).1
    by_cases hAEne : A_E.Nonempty
    · by_cases hParity : (∀ w ∈ dgH G X_T Y_T ∩ ((W \ p.2) \ (p.1 ∩ W)),
          ∀ c ∈ T, G.dir w c → (w ∈ A ↔ c ∈ A)) ∧
        (∀ w ∈ ((W \ p.2) \ (p.1 ∩ W)) \ dgH G X_T Y_T, w ∉ A ∧ ∀ c ∈ A, ¬ G.dir w c)
      · have hS : DgSurvives G X_T Y_T p A_E := by
          refine ⟨hAEne, hA_eq ▸ hAQ, ?_, ?_⟩
          · rw [← hA_eq]; exact hParity.1
          · rw [← hA_eq]; exact hParity.2
        by_cases hRet : (stabilize G (A_E.biUnion dgF ∩ (p.1 ∩ W)) (p.1 ∩ W)
            (G.ancIn (W \ p.2) (p.1 ∩ W))).2 = A_E.biUnion dgF
        · have hMemPrem : (A_E, dgOpen G X_T Y_T A_E (A_E.biUnion dgF ∩ (p.1 ∩ W))) ∈
              districtGuardPrem G 𝒟 X_T Y_T :=
            Finset.mem_image.mpr ⟨(p, A_E), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hp, Finset.mem_univ A_E⟩, hS, hRet⟩, rfl⟩
          unfold dgTerm
          rw [hA_eq, dgPayTreeFactor_survives_eq G X_T Y_T T₁ hS,
              dgPayTreeFactor_survives_eq G X_T Y_T T₂ hS, hPrem _ hMemPrem]
        · let g₀ : RejPair G 𝒟 X_T Y_T := ⟨(p, A_E), hp, hD p hp, hS, hRet⟩
          have hZero : (∏ g : RejPair G 𝒟 X_T Y_T, gadFactor g (W \ p.2) (p.1 ∩ W) A
              (fun v => (obs v).2.2 g)) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ g₀) ?_
            rw [hA_eq]; exact gadFactor_zero_self g₀ _
          unfold dgTerm; rw [hZero, mul_zero, mul_zero]
      · have hZero : dgOldCharFactor G X_T Y_T (W \ p.2) (p.1 ∩ W) A (fun v => (obs v).2.1) = 0 :=
          sumOldChar_zero_of_not_parity G X_T Y_T hParity (fun v => (obs v).2.1)
        unfold dgTerm; rw [hZero, mul_zero, zero_mul, mul_zero, zero_mul]
    · have hAEemp : A_E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAEne
      have hAemp : A = ∅ := by rw [hA_eq, hAEemp, Finset.biUnion_empty]
      subst hAemp
      unfold dgTerm
      rw [dgPayTreeFactor_eval_lat G X_T Y_T T₁ hAQ hAT,
          dgPayTreeFactor_eval_lat G X_T Y_T T₂ hAQ hAT]
      simp only [Finset.empty_inter, ite_true]
  · push Not at hWhole
    rcases hWhole with ⟨e₀, he₀Ne, he₀NotFull⟩
    have hZero : ∀ F : ∀ e : DgE G X_T Y_T, HNTensor LegDom (dgInc G X_T Y_T e),
        dgPayTreeFactor G X_T Y_T F (W \ p.2) (p.1 ∩ W) A (fun v => (obs v).1) = 0 := by
      intro F
      rw [dgPayTreeFactor_eval_lat G X_T Y_T F hAQ hAT]
      have hP0 : ∀ pay, (∏ e : DgE G X_T Y_T,
          if A ∩ dgF e = ∅ then (1 : ℝ)
          else if A ∩ dgF e = dgF e then F e (actualLeg G X_T Y_T e pay) else 0) = 0 := fun pay =>
        Finset.prod_eq_zero (Finset.mem_univ e₀)
          (by rw [ite_eq_right (Finset.nonempty_iff_ne_empty.mp he₀Ne), ite_eq_right he₀NotFull])
      rw [sumOn_congr (fun pay _ => hP0 pay), sumOn_const, mul_zero, mul_zero]
    unfold dgTerm; rw [hZero T₁, hZero T₂, zero_mul, zero_mul]

/-- **Headline 4b (`not_hyperTNEntails_districtGuard_implies_not_PG_nonSingleton`)**:
Any real open-tensor twin separating `districtGuardPrem` yields strictly positive `CausalModel`
twins on a finite observed domain with `∀ v, 2 ≤ |Dom v|` agreeing on ALL original premises
`p ∈ 𝒟` and separating `(X_T, Y_T)`! -/
theorem not_hyperTNEntails_districtGuard_implies_not_PG_nonSingleton
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X_T Y_T : Finset V} (hD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hXY : Disjoint X_T Y_T)
    (hXne : X_T.Nonempty)
    (hNotEnt : ¬ HyperTNEntails (dgInc G X_T Y_T) (districtGuardPrem G 𝒟 X_T Y_T)) :
    ¬ PGIdentifiableNonSingleton G 𝒟 X_T Y_T := by
  unfold HyperTNEntails at hNotEnt
  push Not at hNotEnt
  rcases hNotEnt with ⟨LegDom, hFinL, hDecL, T₁, T₂, hPrem, hDiffFun⟩
  let _ : ∀ l, Fintype (LegDom l) := hFinL
  let _ : ∀ l, DecidableEq (LegDom l) := hDecL
  have hDiff : evalFullTN (dgInc G X_T Y_T) T₁ ∅ emptyLegAssign ≠
      evalFullTN (dgInc G X_T Y_T) T₂ ∅ emptyLegAssign := by
    intro hEq; apply hDiffFun; funext x
    have hx : x = emptyLegAssign := funext (fun l => False.elim (Finset.notMem_empty l.1 l.2))
    rw [hx, hEq]
  -- Every leg alphabet must be nonempty, else both full contractions are 0!
  have hNonemptyL : ∀ l : DgL G X_T Y_T, Nonempty (LegDom l) := by
    intro l
    by_contra hEmp
    rw [not_nonempty_iff] at hEmp
    have hlMem : l ∈ Finset.univ.biUnion (dgInc G X_T Y_T) \ ∅ := by
      rw [Finset.sdiff_empty, dgInc_biUnion_univ]; exact Finset.mem_univ l
    have hEmpty : IsEmpty (LegAssign LegDom (Finset.univ.biUnion (dgInc G X_T Y_T) \ ∅)) :=
      ⟨fun w => IsEmpty.false (w ⟨l, hlMem⟩)⟩
    have h0 : ∀ F : ∀ e : DgE G X_T Y_T, HNTensor LegDom (dgInc G X_T Y_T e),
        evalFullTN (dgInc G X_T Y_T) F ∅ emptyLegAssign = 0 := fun F => by
      unfold evalFullTN evalSubTN
      exact Finset.sum_eq_zero (fun w _ => False.elim (hEmpty.false w))
    exact hDiff ((h0 T₁).trans (h0 T₂).symm)
  let _ : ∀ l, Nonempty (LegDom l) := hNonemptyL
  -- Choose `tMax > 0` such that `dgBase + t * dgPert > 0` for all `0 < t < tMax`, `T₁`, `T₂`!
  set D := dgObsDom G 𝒟 X_T Y_T (LegDom := LegDom)
  set T := dgT G X_T Y_T
  set W := dgW G X_T Y_T
  let idxType := V × ObsAssign D × (U → DgLatU G 𝒟 X_T Y_T LegDom)
  have : Nonempty V := let ⟨x, _⟩ := hXne; ⟨x⟩
  have hIdxNe : (Finset.univ : Finset idxType).Nonempty :=
    ⟨(Classical.arbitrary V, fun v => Classical.arbitrary (D.Dom v),
      fun _ => (fun _ _ => true, fun _ => (fun _ => true, fun _ => true))),
     Finset.mem_univ _⟩
  let epsMin : ℝ := (Finset.univ : Finset idxType).inf' hIdxNe
    (fun p => dgBase G 𝒟 X_T Y_T p.1 p.2.1 p.2.2)
  have hEpsPos : 0 < epsMin := by
    rw [Finset.lt_inf'_iff]
    intro p _; exact dgBase_pos G 𝒟 X_T Y_T p.1 p.2.1 p.2.2
  let mMax : ℝ := (Finset.univ : Finset idxType).sup' hIdxNe
    (fun p => max |dgPert G 𝒟 X_T Y_T T₁ p.1 p.2.1 p.2.2| |dgPert G 𝒟 X_T Y_T T₂ p.1 p.2.1 p.2.2|)
  have hMnonneg : 0 ≤ mMax := by
    rcases hIdxNe with ⟨p₀, hp₀⟩
    exact le_trans (le_max_of_le_left (abs_nonneg _))
      (Finset.le_sup' (f := fun p : idxType =>
        max |dgPert G 𝒟 X_T Y_T T₁ p.1 p.2.1 p.2.2| |dgPert G 𝒟 X_T Y_T T₂ p.1 p.2.1 p.2.2|) hp₀)
  let tMax : ℝ := epsMin / (mMax + 1)
  have htMaxPos : 0 < tMax := div_pos hEpsPos (by linarith)
  have hPosOf : ∀ t : ℝ, 0 < t → t < tMax →
      (∀ v o l, 0 < dgBase G 𝒟 X_T Y_T v o l + t * dgPert G 𝒟 X_T Y_T T₁ v o l) ∧
      (∀ v o l, 0 < dgBase G 𝒟 X_T Y_T v o l + t * dgPert G 𝒟 X_T Y_T T₂ v o l) := by
    intro t ht0 htlt
    have htM : t * mMax < epsMin := by
      have h1 : t * (mMax + 1) < epsMin := (lt_div_iff₀ (by linarith : (0 : ℝ) < mMax + 1)).mp htlt
      linarith
    constructor <;> intro v o l
    · have hB : epsMin ≤ dgBase G 𝒟 X_T Y_T v o l :=
        Finset.inf'_le (f := fun p : idxType => dgBase G 𝒟 X_T Y_T p.1 p.2.1 p.2.2)
          (Finset.mem_univ (v, o, l))
      have hP : |dgPert G 𝒟 X_T Y_T T₁ v o l| ≤ mMax :=
        le_trans (le_max_left _ _) (Finset.le_sup'
          (f := fun p : idxType => max |dgPert G 𝒟 X_T Y_T T₁ p.1 p.2.1 p.2.2| |dgPert G 𝒟 X_T Y_T T₂ p.1 p.2.1 p.2.2|)
          (Finset.mem_univ (v, o, l)))
      have hLb : -(t * mMax) ≤ t * dgPert G 𝒟 X_T Y_T T₁ v o l := by
        have h1 : -mMax ≤ dgPert G 𝒟 X_T Y_T T₁ v o l := (abs_le.mp hP).1
        nlinarith
      linarith
    · have hB : epsMin ≤ dgBase G 𝒟 X_T Y_T v o l :=
        Finset.inf'_le (f := fun p : idxType => dgBase G 𝒟 X_T Y_T p.1 p.2.1 p.2.2)
          (Finset.mem_univ (v, o, l))
      have hP : |dgPert G 𝒟 X_T Y_T T₂ v o l| ≤ mMax :=
        le_trans (le_max_right _ _) (Finset.le_sup'
          (f := fun p : idxType => max |dgPert G 𝒟 X_T Y_T T₁ p.1 p.2.1 p.2.2| |dgPert G 𝒟 X_T Y_T T₂ p.1 p.2.1 p.2.2|)
          (Finset.mem_univ (v, o, l)))
      have hLb : -(t * mMax) ≤ t * dgPert G 𝒟 X_T Y_T T₂ v o l := by
        have h1 : -mMax ≤ dgPert G 𝒟 X_T Y_T T₂ v o l := (abs_le.mp hP).1
        nlinarith
      linarith
  -- Build the target difference polynomial at `obsStar`!
  let obsStar : ObsAssign D := fun v =>
    (Classical.arbitrary (PayDom G X_T Y_T LegDom v), fun _ => true,
      fun _ => (true, fun _ => true, fun _ => true, fun _ => true))
  let poly : Polynomial ℝ :=
    ∑ A ∈ T.powerset,
      Polynomial.C (dgTerm G 𝒟 X_T Y_T T₁ T X_T A obsStar -
        dgTerm G 𝒟 X_T Y_T T₂ T X_T A obsStar) * Polynomial.X ^ A.card
  have hsum_coeff : ∀ (s : Finset (Finset V)) (g : Finset V → Polynomial ℝ) (n : ℕ),
      (∑ A ∈ s, g A).coeff n = ∑ A ∈ s, (g A).coeff n := by
    intro s g n
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
  have hsum_eval : ∀ (s : Finset (Finset V)) (g : Finset V → Polynomial ℝ) (x : ℝ),
      (∑ A ∈ s, g A).eval x = ∑ A ∈ s, (g A).eval x := by
    intro s g x
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]
  have hPolyNe : poly ≠ 0 := by
    intro h0
    have hc0 : poly.coeff T.card = 0 := by rw [h0]; simp
    have hcVal : poly.coeff T.card =
        dgTerm G 𝒟 X_T Y_T T₁ T X_T T obsStar - dgTerm G 𝒟 X_T Y_T T₂ T X_T T obsStar := by
      dsimp only [poly]
      rw [hsum_coeff, Finset.sum_eq_single T]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
      · intro A hA hne
        have hAT : A ⊆ T := Finset.mem_powerset.mp hA
        have hcne : A.card ≠ T.card := fun h => hne (Finset.eq_of_subset_of_card_le hAT (le_of_eq h.symm))
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hcne.symm, mul_zero]
      · intro hnot; exact absurd (Finset.mem_powerset_self T) hnot
    rcases districtGuard_topCoeff_eq_pos_mul G 𝒟 X_T Y_T T₁ T₂ with ⟨C_pos, hCpos, hTop⟩
    rw [hcVal, hTop] at hc0
    exact mul_ne_zero (ne_of_gt hCpos) (sub_ne_zero.mpr hDiff) hc0
  -- Choose `k ∈ range (poly.roots.toFinset.card + 1)` with `t := tMax / (k + 2)` not a root of `poly`!
  let cand (k : ℕ) : ℝ := tMax / ((k : ℝ) + 2)
  have hCandInj : Function.Injective cand := by
    intro a b hEq
    dsimp only [cand] at hEq
    have ha : (0 : ℝ) < (a : ℝ) + 2 := by positivity
    have hb : (0 : ℝ) < (b : ℝ) + 2 := by positivity
    have h1 : tMax * ((b : ℝ) + 2) = tMax * ((a : ℝ) + 2) := by
      have := (div_eq_div_iff (ne_of_gt ha) (ne_of_gt hb)).mp hEq
      exact this
    have h2 : (b : ℝ) + 2 = (a : ℝ) + 2 := mul_left_cancel₀ (ne_of_gt htMaxPos) h1
    have h3 : (a : ℝ) = (b : ℝ) := by linarith
    exact Nat.cast_injective h3
  have hCardLt : poly.roots.toFinset.card <
      ((Finset.range (poly.roots.toFinset.card + 1)).image cand).card := by
    rw [Finset.card_image_of_injective _ hCandInj, Finset.card_range]
    omega
  have hExNotRoot : ∃ t ∈ (Finset.range (poly.roots.toFinset.card + 1)).image cand,
      t ∉ poly.roots.toFinset := by
    by_contra hAll
    push Not at hAll
    have hSub : (Finset.range (poly.roots.toFinset.card + 1)).image cand ⊆ poly.roots.toFinset :=
      fun x hx => hAll x hx
    exact not_lt_of_ge (Finset.card_le_card hSub) hCardLt
  rcases hExNotRoot with ⟨t, htImg, htNotRoot⟩
  rcases Finset.mem_image.mp htImg with ⟨k, _, rfl⟩
  have ht0 : 0 < cand k := div_pos htMaxPos (by positivity)
  have htlt : cand k < tMax := by
    dsimp only [cand]
    exact div_lt_self htMaxPos (by have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith)
  have hEvalNe : poly.eval (cand k) ≠ 0 := by
    intro h0; apply htNotRoot
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPolyNe]
    exact h0
  rcases hPosOf (cand k) ht0 htlt with ⟨hPos1, hPos2⟩
  let M₁ := dgModel G 𝒟 X_T Y_T T₁ (cand k) (fun v o l => le_of_lt (hPos1 v o l))
  let M₂ := dgModel G 𝒟 X_T Y_T T₂ (cand k) (fun v o l => le_of_lt (hPos2 v o l))
  have hMpos1 : M₁.IsPositive :=
    isPositive_of_pos (fun _ _ => dgPU_const_pos G 𝒟 X_T Y_T) hPos1
  have hMpos2 : M₂.IsPositive :=
    isPositive_of_pos (fun _ _ => dgPU_const_pos G 𝒟 X_T Y_T) hPos2
  -- Show `M₁` and `M₂` agree on EVERY original premise `p ∈ 𝒟`!
  have hPremAgree : ∀ p ∈ 𝒟, ∀ obs : ObsAssign D, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs := by
    intro p hp obs
    have hOut1 : ∀ v : V, v ∉ W → ∀ o l, M₁.pV v o l = (Fintype.card (D.Dom v) : ℝ)⁻¹ := by
      intro v hv o l
      have hvNotT : v ∉ T := fun ht => hv (dgT_sub_dgW G X_T Y_T ht)
      show dgBase G 𝒟 X_T Y_T v o l + cand k * dgPert G 𝒟 X_T Y_T T₁ v o l = _
      unfold dgPert; rw [dite_eq_right hvNotT, mul_zero, add_zero]
      exact dgBase_outside_dgW G 𝒟 X_T Y_T hv o l
    have hOut2 : ∀ v : V, v ∉ W → ∀ o l, M₂.pV v o l = (Fintype.card (D.Dom v) : ℝ)⁻¹ := by
      intro v hv o l
      have hvNotT : v ∉ T := fun ht => hv (dgT_sub_dgW G X_T Y_T ht)
      show dgBase G 𝒟 X_T Y_T v o l + cand k * dgPert G 𝒟 X_T Y_T T₂ v o l = _
      unfold dgPert; rw [dite_eq_right hvNotT, mul_zero, add_zero]
      exact dgBase_outside_dgW G 𝒟 X_T Y_T hv o l
    rw [QXY_outside_dgW_factor M₁ (hD p hp) hOut1 obs,
        QXY_outside_dgW_factor M₂ (hD p hp) hOut2 obs]
    refine congrArg ((∏ v ∈ p.1 \ W, (Fintype.card (D.Dom v) : ℝ)⁻¹) * ·) ?_
    rw [dgModel_Q_expand G 𝒟 X_T Y_T T₁ (cand k) _ (W \ p.2) (p.1 ∩ W) obs,
        dgModel_Q_expand G 𝒟 X_T Y_T T₂ (cand k) _ (W \ p.2) (p.1 ∩ W) obs]
    refine Finset.sum_congr rfl (fun A hA =>
      congrArg (cand k ^ A.card * ·) (dgTerm_premise_agree hD T₁ T₂ hPrem hp hA obs))
  -- Show `M₁.QXY X_T Y_T obsStar ≠ M₂.QXY X_T Y_T obsStar`!
  have hTgtEq : M₁.QXY X_T Y_T obsStar - M₂.QXY X_T Y_T obsStar = poly.eval (cand k) := by
    have hM1 : M₁.QXY X_T Y_T obsStar = sumOverSet (T \ X_T) (M₁.Q T) obsStar := by
      rw [M₁.QXY_eq_sumOver_anc hXY obsStar, ← sumOverSet_eq_sumOver]; rfl
    have hM2 : M₂.QXY X_T Y_T obsStar = sumOverSet (T \ X_T) (M₂.Q T) obsStar := by
      rw [M₂.QXY_eq_sumOver_anc hXY obsStar, ← sumOverSet_eq_sumOver]; rfl
    rw [hM1, hM2,
        dgModel_Q_expand G 𝒟 X_T Y_T T₁ (cand k) _ T X_T obsStar,
        dgModel_Q_expand G 𝒟 X_T Y_T T₂ (cand k) _ T X_T obsStar,
        Finset.inter_self, ← Finset.sum_sub_distrib]
    dsimp only [poly]
    rw [hsum_eval]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  have hSep : M₁.QXY X_T Y_T obsStar ≠ M₂.QXY X_T Y_T obsStar :=
    sub_ne_zero.mp (hTgtEq.symm ▸ hEvalNe)
  -- Verify `∀ v : V, 2 ≤ Fintype.card (D.Dom v)`!
  have hCard2 : ∀ v : V, 2 ≤ Fintype.card (D.Dom v) := by
    intro v
    have h1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    have hPow : 2 ≤ 2 ^ Fintype.card V := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ Fintype.card V := Nat.pow_le_pow_right (by norm_num) h1
    change 2 ≤ Fintype.card (PayDom G X_T Y_T LegDom v × (V → Bool) × (∀ g : RejPair G 𝒟 X_T Y_T, GadObs g))
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool]
    have hP : 1 ≤ Fintype.card (PayDom G X_T Y_T LegDom v) := Fintype.card_pos
    have hG : 1 ≤ Fintype.card (∀ g : RejPair G 𝒟 X_T Y_T, GadObs g) := Fintype.card_pos
    calc 2 ≤ 2 ^ Fintype.card V := hPow
      _ = 1 * (2 ^ Fintype.card V * 1) := by ring
      _ ≤ Fintype.card (PayDom G X_T Y_T LegDom v) *
          (2 ^ Fintype.card V * Fintype.card (∀ g : RejPair G 𝒟 X_T Y_T, GadObs g)) :=
        Nat.mul_le_mul hP (Nat.mul_le_mul le_rfl hG)
  intro hId
  exact hSep (hId D hCard2 M₁ M₂ hMpos1 hMpos2 hPremAgree obsStar)

/-- **Headline 4c (`not_hyperTNEntails_districtGuard_implies_not_PG`)**: Non-entailment of
`districtGuardPrem` implies `¬ PGIdentifiable G 𝒟 X_T Y_T`! -/
theorem not_hyperTNEntails_districtGuard_implies_not_PG
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X_T Y_T : Finset V} (hD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hXY : Disjoint X_T Y_T)
    (hXne : X_T.Nonempty)
    (hNotEnt : ¬ HyperTNEntails (dgInc G X_T Y_T) (districtGuardPrem G 𝒟 X_T Y_T)) :
    ¬ PGIdentifiable G 𝒟 X_T Y_T := fun hPG =>
  not_hyperTNEntails_districtGuard_implies_not_PG_nonSingleton hD hXY hXne hNotEnt
    (fun D _ => hPG D)

/-! #### Headline 5: Complete All-Domain Closure of Goal 2A (Gap A + Gap B + Non-Singleton) -/

/-- **LANDMARK THEOREM 1 (`allDomain_gapA_of_districtGuard`)**:
All-domain Gap A closes unconditionally on **ALL** finite semi-Markovian ADMGs and **ALL**
disjoint partial interventional queries! -/
theorem allDomain_gapA_of_districtGuard
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X_T Y_T : Finset V} (hD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hXY : Disjoint X_T Y_T) :
    PGIdentifiable G 𝒟 X_T Y_T ↔ CrossScopeIdentifiable G 𝒟 X_T Y_T := by
  constructor
  · intro hPG
    by_cases hXne : X_T.Nonempty
    · have hEnt : HyperTNEntails (dgInc G X_T Y_T) (districtGuardPrem G 𝒟 X_T Y_T) := by
        by_contra hNotEnt
        exact not_hyperTNEntails_districtGuard_implies_not_PG hD hXY hXne hNotEnt hPG
      exact GeneralTNGenInvIdentifies_implies_CrossScopeIdentifiable
        (districtGuard_entails_implies_generalTNGenInv hD hXY hEnt)
    · have hXemp : X_T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hXne
      subst hXemp
      exact GeneralTNGenInvIdentifies_implies_CrossScopeIdentifiable
        (GeneralTNGenInvDerivable.empty _)
  · exact CrossScopeIdentifiable.imp_PGIdentifiable

/-- **LANDMARK THEOREM 2 (`allDomain_gapB_of_districtGuard`)**:
All-domain Gap B closes unconditionally on **ALL** finite semi-Markovian ADMGs and **ALL**
disjoint partial interventional queries! -/
theorem allDomain_gapB_of_districtGuard
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X_T Y_T : Finset V} (hD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hXY : Disjoint X_T Y_T) :
    CrossScopeIdentifiable G 𝒟 X_T Y_T ↔ GeneralTNGenInvIdentifies G 𝒟 X_T Y_T := by
  constructor
  · intro hCS
    by_cases hXne : X_T.Nonempty
    · have hEnt : HyperTNEntails (dgInc G X_T Y_T) (districtGuardPrem G 𝒟 X_T Y_T) := by
        by_contra hNotEnt
        exact not_hyperTNEntails_districtGuard_implies_not_PG hD hXY hXne hNotEnt
          hCS.imp_PGIdentifiable
      exact districtGuard_entails_implies_generalTNGenInv hD hXY hEnt
    · have hXemp : X_T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hXne
      subst hXemp
      exact GeneralTNGenInvDerivable.empty _
  · exact GeneralTNGenInvIdentifies_implies_CrossScopeIdentifiable

/-- **LANDMARK THEOREM 3 (`allDomain_goal2A_complete`)**:
Full unconditional three-way equivalence `PGIdentifiable ↔ CrossScopeIdentifiable ↔ GeneralTNGenInvIdentifies`
across ALL finite semi-Markovian ADMGs and ALL disjoint partial interventional queries! -/
theorem allDomain_goal2A_complete
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X_T Y_T : Finset V} (hD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hXY : Disjoint X_T Y_T) :
    (PGIdentifiable G 𝒟 X_T Y_T ↔ CrossScopeIdentifiable G 𝒟 X_T Y_T) ∧
    (CrossScopeIdentifiable G 𝒟 X_T Y_T ↔ GeneralTNGenInvIdentifies G 𝒟 X_T Y_T) :=
  ⟨allDomain_gapA_of_districtGuard hD hXY, allDomain_gapB_of_districtGuard hD hXY⟩

/-- **LANDMARK THEOREM 4 (`allDomain_goal2A_nonSingleton`)**:
The complete equivalence also holds when quantifiers restrict to non-singleton observed alphabets
(`∀ v, 2 ≤ Fintype.card (D.Dom v)`), and coincides with unrestricted all-domain identifiability! -/
theorem allDomain_goal2A_nonSingleton
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X_T Y_T : Finset V} (hD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hXY : Disjoint X_T Y_T) :
    (PGIdentifiableNonSingleton G 𝒟 X_T Y_T ↔ CrossScopeIdentifiableNonSingleton G 𝒟 X_T Y_T) ∧
    (CrossScopeIdentifiableNonSingleton G 𝒟 X_T Y_T ↔ GeneralTNGenInvIdentifies G 𝒟 X_T Y_T) ∧
    (PGIdentifiableNonSingleton G 𝒟 X_T Y_T ↔ PGIdentifiable G 𝒟 X_T Y_T) := by
  have hPGns_to_Gen : PGIdentifiableNonSingleton G 𝒟 X_T Y_T → GeneralTNGenInvIdentifies G 𝒟 X_T Y_T := by
    intro hPGns
    by_cases hXne : X_T.Nonempty
    · have hEnt : HyperTNEntails (dgInc G X_T Y_T) (districtGuardPrem G 𝒟 X_T Y_T) := by
        by_contra hNotEnt
        exact not_hyperTNEntails_districtGuard_implies_not_PG_nonSingleton hD hXY hXne hNotEnt hPGns
      exact districtGuard_entails_implies_generalTNGenInv hD hXY hEnt
    · have hXemp : X_T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hXne
      subst hXemp
      exact GeneralTNGenInvDerivable.empty _
  have hGen_to_CSns : GeneralTNGenInvIdentifies G 𝒟 X_T Y_T → CrossScopeIdentifiableNonSingleton G 𝒟 X_T Y_T :=
    fun hGen D _ => GeneralTNGenInvIdentifies_implies_CrossScopeIdentifiable hGen D
  have hCSns_to_PGns : CrossScopeIdentifiableNonSingleton G 𝒟 X_T Y_T → PGIdentifiableNonSingleton G 𝒟 X_T Y_T :=
    fun hCSns D hCard => (hCSns D hCard).imp_PGIdentifiableOn
  have hPG_to_PGns : PGIdentifiable G 𝒟 X_T Y_T → PGIdentifiableNonSingleton G 𝒟 X_T Y_T :=
    fun hPG D _ => hPG D
  have hPGns_to_PG : PGIdentifiableNonSingleton G 𝒟 X_T Y_T → PGIdentifiable G 𝒟 X_T Y_T :=
    fun hPGns => (GeneralTNGenInvIdentifies_implies_CrossScopeIdentifiable (hPGns_to_Gen hPGns)).imp_PGIdentifiable
  exact ⟨⟨fun h => hGen_to_CSns (hPGns_to_Gen h), hCSns_to_PGns⟩,
         ⟨fun h => hPGns_to_Gen (hCSns_to_PGns h), hGen_to_CSns⟩,
         ⟨hPGns_to_PG, hPG_to_PGns⟩⟩

end FullPositiveSEMAndEquivalences


/-! ### Section 5: Concrete 4-Vertex Mixed-Graph Latent-Anchor Witness -/

section ConcreteWitness5

open scoped BigOperators

/-- 4-vertex mixed graph of Section 5: vertices `0 = r, 1 = c, 2 = d, 3 = b`,
arrows `d → b → c` (`2 → 3 → 1`), confounders `0 = z (r ↔ c)`, `1 = x (r ↔ d)`, `2 = y (d ↔ b)`. -/
def witness5Graph : SemiMarkovianGraph (Fin 4) (Fin 3) where
  dir a b := (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 1)
  decDir a b := inferInstance
  uChild₁ u := match u with | 0 => 0 | 1 => 0 | 2 => 2
  uChild₂ u := match u with | 0 => 1 | 1 => 2 | 2 => 3
  uChild_ne u := by fin_cases u <;> decide
  acyclic v h := by
    have hVal : ∀ a b : Fin 4, Relation.TransGen (fun x y : Fin 4 => (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 1)) a b →
        (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 1) := by
      intro a b hab
      induction hab with
      | single h =>
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | @tail x y _ hxy ih =>
        rcases ih with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hxy with ⟨h, _⟩ | ⟨_, rfl⟩
          · exact absurd h (by decide)
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
        · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
    rcases hVal v v h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at h2 <;> exact absurd h2 (by decide)

/-- Binary observed alphabet `Bool` on all 4 vertices. -/
abbrev witness5Dom : ObsDomain (Fin 4) where
  Dom _ := Bool
  fin _ := inferInstance
  dec _ := inferInstance
  nonempty _ := inferInstance

/-- Explicit CPT entries `(1 + v * μ_v) / 2` for `θ ∈ {1, 2}` and `t = 1/16`. -/
noncomputable def witness5PV (θ : ℝ) (v : Fin 4) (o : ObsAssign witness5Dom) (l : Fin 3 → Bool) : ℝ :=
  match v with
  | 0 => ((1 : ℝ) + sgn (o 0) * ((1 / 16 : ℝ) * θ * sgn (l 0) * (1 - 4 * sgn (l 1)))) / 2
  | 1 => ((1 : ℝ) + sgn (o 1) * ((1 / 16 : ℝ) * sgn (l 0) * (if o 3 = true then (1 : ℝ) else 0))) / 2
  | 2 => ((1 : ℝ) + sgn (o 2) * (sgn (l 1) * sgn (l 2) / 2)) / 2
  | 3 => ((1 : ℝ) + sgn (o 3) * (sgn (o 2) * sgn (l 2) / 2)) / 2

lemma witness5PV_pos (θ : ℝ) (hθ : θ = 1 ∨ θ = 2) (v : Fin 4)
    (o : ObsAssign witness5Dom) (l : Fin 3 → Bool) :
    0 < witness5PV θ v o l := by
  fin_cases v
  · dsimp only [witness5PV]
    rcases hθ with rfl | rfl <;>
    cases o 0 <;> cases l 0 <;> cases l 1 <;> norm_num [sgn]
  · dsimp only [witness5PV]
    cases o 1 <;> cases l 0 <;> cases o 3 <;> norm_num [sgn]
  · dsimp only [witness5PV]
    cases o 2 <;> cases l 1 <;> cases l 2 <;> norm_num [sgn]
  · dsimp only [witness5PV]
    cases o 3 <;> cases o 2 <;> cases l 2 <;> norm_num [sgn]

/-- The explicit strictly positive `CausalModel` for parameter `θ ∈ {1, 2}`. -/
noncomputable def witness5Model (θ : ℝ) (hθ : θ = 1 ∨ θ = 2) :
    CausalModel witness5Graph witness5Dom where
  DomU _ := Bool
  finU _ := inferInstance
  decU _ := inferInstance
  nonemptyU _ := inferInstance
  pU _ _ := (1 : ℝ) / 2
  pU_nonneg _ _ := by norm_num
  pU_sum_one _ := by rw [Fintype.sum_bool]; norm_num
  pV := witness5PV θ
  pV_nonneg v o l := le_of_lt (witness5PV_pos θ hθ v o l)
  pV_local v o₁ o₂ l₁ l₂ hv hpa hlat := by
    fin_cases v
    · dsimp only [witness5PV]
      have hv0 : o₁ 0 = o₂ 0 := hv
      have hl0 : l₁ 0 = l₂ 0 := hlat 0 (Or.inl rfl)
      have hl1 : l₁ 1 = l₂ 1 := hlat 1 (Or.inl rfl)
      rw [hv0, hl0, hl1]
    · dsimp only [witness5PV]
      have hv1 : o₁ 1 = o₂ 1 := hv
      have hb : o₁ 3 = o₂ 3 := hpa 3 (Or.inr ⟨rfl, rfl⟩)
      have hl0 : l₁ 0 = l₂ 0 := hlat 0 (Or.inr rfl)
      rw [hv1, hb, hl0]
    · dsimp only [witness5PV]
      have hv2 : o₁ 2 = o₂ 2 := hv
      have hl1 : l₁ 1 = l₂ 1 := hlat 1 (Or.inr rfl)
      have hl2 : l₁ 2 = l₂ 2 := hlat 2 (Or.inl rfl)
      rw [hv2, hl1, hl2]
    · dsimp only [witness5PV]
      have hv3 : o₁ 3 = o₂ 3 := hv
      have hd : o₁ 2 = o₂ 2 := hpa 2 (Or.inl ⟨rfl, rfl⟩)
      have hl2 : l₁ 2 = l₂ 2 := hlat 2 (Or.inr rfl)
      rw [hv3, hd, hl2]
  pV_sum_one v o l := by
    fin_cases v
    · change ∑ val : Bool, witness5PV θ 0 (Function.update o 0 val) l = 1
      dsimp only [witness5PV]
      rw [Fintype.sum_bool]; simp only [Function.update_self, sgn_true, sgn_false]; ring
    · change ∑ val : Bool, witness5PV θ 1 (Function.update o 1 val) l = 1
      dsimp only [witness5PV]
      have h31 : (3 : Fin 4) ≠ 1 := by decide
      rw [Fintype.sum_bool]
      simp only [Function.update_self, Function.update_of_ne h31, sgn_true, sgn_false]; ring
    · change ∑ val : Bool, witness5PV θ 2 (Function.update o 2 val) l = 1
      dsimp only [witness5PV]
      rw [Fintype.sum_bool]; simp only [Function.update_self, sgn_true, sgn_false]; ring
    · change ∑ val : Bool, witness5PV θ 3 (Function.update o 3 val) l = 1
      dsimp only [witness5PV]
      have h23 : (2 : Fin 4) ≠ 3 := by decide
      rw [Fintype.sum_bool]
      simp only [Function.update_self, Function.update_of_ne h23, sgn_true, sgn_false]; ring

private def mkLat3 (z x y : Bool) : Fin 3 → Bool
  | 0 => z
  | 1 => x
  | 2 => y

private lemma sum_fin3_bool (f : (Fin 3 → Bool) → ℝ) :
    (∑ l : Fin 3 → Bool, f l) = ∑ z : Bool, ∑ x : Bool, ∑ y : Bool, f (mkLat3 z x y) := by
  let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun l => (l 0, l 1, l 2)
      invFun := fun p => mkLat3 p.1 p.2.1 p.2.2
      left_inv := fun l => funext fun i => by fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  rw [Fintype.sum_equiv e _ (fun p => f (mkLat3 p.1 p.2.1 p.2.2)) (fun l => by
    congr 1; funext i; fin_cases i <;> rfl)]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]

/-- Both Section 5 mixed-graph models are strictly positive. -/
theorem witness5_isPositive :
    (witness5Model 1 (Or.inl rfl)).IsPositive ∧ (witness5Model 2 (Or.inr rfl)).IsPositive :=
  ⟨isPositive_of_pos (fun _ _ => by dsimp only [witness5Model]; norm_num) (witness5PV_pos 1 (Or.inl rfl)),
   isPositive_of_pos (fun _ _ => by dsimp only [witness5Model]; norm_num) (witness5PV_pos 2 (Or.inr rfl))⟩

/-- Exact observational formula: every one of the 16 cells of `P(r, c, d, b)` equals `1 / 16`
for both `θ = 1` and `θ = 2`! -/
theorem witness5_Pobs_eq (θ : ℝ) (hθ : θ = 1 ∨ θ = 2) (obs : ObsAssign witness5Dom) :
    (witness5Model θ hθ).Pobs obs = (1 : ℝ) / 16 := by
  unfold CausalModel.Pobs CausalModel.Q witness5Model
  dsimp only
  rw [sum_fin3_bool]
  simp only [Fin.prod_univ_four, Fin.prod_univ_three, witness5PV, mkLat3]
  have hY : ∀ (x : Bool),
      (∑ y : Bool,
        (((1 : ℝ) + sgn (obs 2) * (sgn x * sgn y / 2)) / 2) *
        (((1 : ℝ) + sgn (obs 3) * (sgn (obs 2) * sgn y / 2)) / 2) * ((1 : ℝ) / 2)) =
      ((1 : ℝ) + sgn (obs 3) * sgn x / 4) / 4 := by
    intro x; rw [Fintype.sum_bool]
    cases obs 2 <;> simp only [sgn_true, sgn_false] <;> ring
  have hZ : ∀ (x : Bool),
      (∑ z : Bool,
        (((1 : ℝ) + sgn (obs 0) * ((1 / 16 : ℝ) * θ * sgn z * (1 - 4 * sgn x))) / 2) *
        (((1 : ℝ) + sgn (obs 1) * ((1 / 16 : ℝ) * sgn z * (if obs 3 = true then (1 : ℝ) else 0))) / 2) *
        ((1 : ℝ) / 2)) =
      ((1 : ℝ) + (1 / 256 : ℝ) * θ * sgn (obs 0) * sgn (obs 1) * (1 - 4 * sgn x) *
        (if obs 3 = true then (1 : ℝ) else 0)) / 4 := by
    intro x; rw [Fintype.sum_bool]; simp only [sgn_true, sgn_false]; ring
  have hRe : ∀ z x y : Bool,
      ((((1 : ℝ) + sgn (obs 0) * ((1 / 16 : ℝ) * θ * sgn z * (1 - 4 * sgn x))) / 2) *
       (((1 : ℝ) + sgn (obs 1) * ((1 / 16 : ℝ) * sgn z * (if obs 3 = true then (1 : ℝ) else 0))) / 2) *
       (((1 : ℝ) + sgn (obs 2) * (sgn x * sgn y / 2)) / 2) *
       (((1 : ℝ) + sgn (obs 3) * (sgn (obs 2) * sgn y / 2)) / 2)) *
      ((1 : ℝ) / 2 * ((1 : ℝ) / 2) * ((1 : ℝ) / 2)) =
      ((1 : ℝ) / 2) *
      ((((1 : ℝ) + sgn (obs 0) * ((1 / 16 : ℝ) * θ * sgn z * (1 - 4 * sgn x))) / 2) *
       (((1 : ℝ) + sgn (obs 1) * ((1 / 16 : ℝ) * sgn z * (if obs 3 = true then (1 : ℝ) else 0))) / 2) *
       ((1 : ℝ) / 2)) *
      ((((1 : ℝ) + sgn (obs 2) * (sgn x * sgn y / 2)) / 2) *
       (((1 : ℝ) + sgn (obs 3) * (sgn (obs 2) * sgn y / 2)) / 2) *
       ((1 : ℝ) / 2)) := fun _ _ _ => by ring
  simp_rw [hRe]
  rw [Finset.sum_comm]
  have hStep : ∀ x : Bool,
      (∑ z : Bool, ∑ y : Bool,
        ((1 : ℝ) / 2) *
        ((((1 : ℝ) + sgn (obs 0) * ((1 / 16 : ℝ) * θ * sgn z * (1 - 4 * sgn x))) / 2) *
         (((1 : ℝ) + sgn (obs 1) * ((1 / 16 : ℝ) * sgn z * (if obs 3 = true then (1 : ℝ) else 0))) / 2) *
         ((1 : ℝ) / 2)) *
        ((((1 : ℝ) + sgn (obs 2) * (sgn x * sgn y / 2)) / 2) *
         (((1 : ℝ) + sgn (obs 3) * (sgn (obs 2) * sgn y / 2)) / 2) *
         ((1 : ℝ) / 2))) =
      ((1 : ℝ) / 2) *
      (((1 : ℝ) + (1 / 256 : ℝ) * θ * sgn (obs 0) * sgn (obs 1) * (1 - 4 * sgn x) *
        (if obs 3 = true then (1 : ℝ) else 0)) / 4) *
      (((1 : ℝ) + sgn (obs 3) * sgn x / 4) / 4) := by
    intro x
    simp_rw [← Finset.mul_sum, hY x, ← Finset.sum_mul, ← Finset.mul_sum, hZ x]
  simp_rw [hStep]
  rw [Fintype.sum_bool]
  cases obs 3
  · simp only [sgn_true, sgn_false, Bool.false_eq_true, ite_false]; ring
  · simp only [sgn_true, sgn_false, ite_true]; ring

/-- All 16 observational residuals `P(r, c, d, b)` vanish identically! -/
theorem witness5_obs_agree (obs : ObsAssign witness5Dom) :
    (witness5Model 1 (Or.inl rfl)).Pobs obs = (witness5Model 2 (Or.inr rfl)).Pobs obs := by
  rw [witness5_Pobs_eq 1 (Or.inl rfl), witness5_Pobs_eq 2 (Or.inr rfl)]

/-- Exact split-intervention formula: all 8 entries `P(c | do(r, b))` equal `1 / 2`! -/
theorem witness5_split_eq (θ : ℝ) (hθ : θ = 1 ∨ θ = 2) (obs : ObsAssign witness5Dom) :
    (witness5Model θ hθ).QXY {1} {0, 3} obs = (1 : ℝ) / 2 := by
  rw [(witness5Model θ hθ).QXY_eq_sumOver, ← sumOverSet_eq_sumOver]
  have hS1 : (Finset.univ : Finset (Fin 4)) \ ({1} ∪ {0, 3}) = insert 2 ∅ := by decide
  have hS2 : (Finset.univ : Finset (Fin 4)) \ {0, 3} = {1, 2} := by decide
  rw [hS1, hS2, sumOverSet_insert (by decide : (2 : Fin 4) ∉ (∅ : Finset (Fin 4)))]
  simp_rw [sumOverSet_empty]
  unfold CausalModel.Q witness5Model
  dsimp only
  simp_rw [sum_fin3_bool]
  have h12 : ({1, 2} : Finset (Fin 4)) = insert 1 {2} := rfl
  have h1ne2 : (1 : Fin 4) ∉ ({2} : Finset (Fin 4)) := by decide
  have h12_ne : (1 : Fin 4) ≠ 2 := by decide
  have h32_ne : (3 : Fin 4) ≠ 2 := by decide
  have hProd12 : ∀ (d z x y : Bool),
      (∏ v ∈ ({1, 2} : Finset (Fin 4)), witness5PV θ v (Function.update obs 2 d) (mkLat3 z x y)) *
        (∏ _u : Fin 3, ((1 : ℝ) / 2)) =
      (((1 : ℝ) + sgn (obs 1) * ((1 / 16 : ℝ) * sgn z * (if obs 3 = true then (1 : ℝ) else 0))) / 2) *
      (((1 : ℝ) + sgn d * (sgn x * sgn y / 2)) / 2) * ((1 : ℝ) / 8) := by
    intro d z x y
    rw [h12, Finset.prod_insert h1ne2, Finset.prod_singleton, Fin.prod_univ_three]
    simp only [witness5PV, mkLat3, Function.update_of_ne h12_ne, Function.update_of_ne h32_ne,
      Function.update_self]
    ring
  simp_rw [hProd12]
  rw [Fintype.sum_bool]
  simp only [Fintype.sum_bool, sgn_true, sgn_false]
  ring

/-- All 8 split-intervention entries `P(c | do(r, b))` agree between `θ = 1` and `θ = 2`! -/
theorem witness5_split_agree (obs : ObsAssign witness5Dom) :
    (witness5Model 1 (Or.inl rfl)).QXY {1} {0, 3} obs =
      (witness5Model 2 (Or.inr rfl)).QXY {1} {0, 3} obs := by
  rw [witness5_split_eq 1 (Or.inl rfl), witness5_split_eq 2 (Or.inr rfl)]

/-- Exact target query formula at `(r = +, c = +, b = +)`:
`P(r = +, c = + | do(b = +)) = (1 + θ / 256) / 4`. -/
theorem witness5_target_eq (θ : ℝ) (hθ : θ = 1 ∨ θ = 2) :
    (witness5Model θ hθ).QXY {0, 1} {3} (fun _ => true) = (1 + θ / 256) / 4 := by
  rw [(witness5Model θ hθ).QXY_eq_sumOver, ← sumOverSet_eq_sumOver]
  have hS1 : (Finset.univ : Finset (Fin 4)) \ ({0, 1} ∪ {3}) = insert 2 ∅ := by decide
  have hS2 : (Finset.univ : Finset (Fin 4)) \ {3} = {0, 1, 2} := by decide
  rw [hS1, hS2, sumOverSet_insert (by decide : (2 : Fin 4) ∉ (∅ : Finset (Fin 4)))]
  simp_rw [sumOverSet_empty]
  unfold CausalModel.Q witness5Model
  dsimp only
  simp_rw [sum_fin3_bool]
  have h012 : ({0, 1, 2} : Finset (Fin 4)) = insert 0 (insert 1 {2}) := rfl
  have h0n : (0 : Fin 4) ∉ insert (1 : Fin 4) ({2} : Finset (Fin 4)) := by decide
  have h1n : (1 : Fin 4) ∉ ({2} : Finset (Fin 4)) := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h32 : (3 : Fin 4) ≠ 2 := by decide
  have hProd012 : ∀ (d z x y : Bool),
      (∏ v ∈ ({0, 1, 2} : Finset (Fin 4)),
        witness5PV θ v (Function.update (fun _ : Fin 4 => true) 2 d) (mkLat3 z x y)) *
        (∏ _u : Fin 3, ((1 : ℝ) / 2)) =
      (((1 : ℝ) + (1 / 16 : ℝ) * θ * sgn z * (1 - 4 * sgn x)) / 2) *
      (((1 : ℝ) + (1 / 16 : ℝ) * sgn z) / 2) *
      (((1 : ℝ) + sgn d * (sgn x * sgn y / 2)) / 2) * ((1 : ℝ) / 8) := by
    intro d z x y
    rw [h012, Finset.prod_insert h0n, Finset.prod_insert h1n, Finset.prod_singleton, Fin.prod_univ_three]
    simp only [witness5PV, mkLat3, Function.update_of_ne h02, Function.update_of_ne h12,
      Function.update_of_ne h32, Function.update_self, sgn_true, ite_true, one_mul, mul_one]
    ring
  simp_rw [hProd012]
  rw [Fintype.sum_bool]
  simp only [Fintype.sum_bool, sgn_true, sgn_false]
  ring

/-- **Headline 6 (`witness5_target_vals`)**: Exact target separation on the Section 5 mixed-graph
latent-anchor witness: `257 / 1024` vs `129 / 512`, exact gap `1 / 1024`! -/
theorem witness5_target_vals :
    (witness5Model 1 (Or.inl rfl)).QXY {0, 1} {3} (fun _ => true) = 257 / 1024 ∧
    (witness5Model 2 (Or.inr rfl)).QXY {0, 1} {3} (fun _ => true) = 129 / 512 ∧
    (witness5Model 2 (Or.inr rfl)).QXY {0, 1} {3} (fun _ => true) -
      (witness5Model 1 (Or.inl rfl)).QXY {0, 1} {3} (fun _ => true) = 1 / 1024 ∧
    (witness5Model 1 (Or.inl rfl)).QXY {0, 1} {3} (fun _ => true) ≠
      (witness5Model 2 (Or.inr rfl)).QXY {0, 1} {3} (fun _ => true) := by
  rw [witness5_target_eq 1 (Or.inl rfl), witness5_target_eq 2 (Or.inr rfl)]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end ConcreteWitness5

end TCAllDomainGoal2AComplete
end Causality
