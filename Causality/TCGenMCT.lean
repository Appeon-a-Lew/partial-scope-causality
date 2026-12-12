import Causality.TCMCTIncompleteness

/-!
# General-$n$ Block Matrix-Chain Trace Rule (`Gen-MCT`) & `σ = 5` (`Known = ∅`) All-Models Witness

Generalizes the 3-node Matrix-Chain Trace Rule (`TCMCTIncompleteness.mct_PGIdentifiable`) to
**arbitrary disjoint vertex blocks** `(L, M, R)` and an optional conditioned parameter set `S ⊆ W`
on **any** finite Markovian DAG `G : SemiMarkovianGraph V Empty`!

## Main Results
1. **`genMCT_PGIdentifiable` (General-$n$ Block-Chain MCT Soundness):**
   For ANY finite Markovian DAG `G`, ANY target `(X_T, P_T)` (`X_T ⊆ P_T`), ANY pairwise disjoint
   blocks `L, M, R ⊆ P_T` (`M ⊆ P_T \ X_T`, `W := P_T \ (L ∪ M ∪ R)`), and ANY conditioned set
   `S ⊆ W` satisfying:
   - no edges between `L` and `R`, no edges `M → L`, `R → M`, `M → W`, or `(W \ S) → M`,
   - `Disjoint b v_L` where `b := L ∩ pa(M)` and `v_L := L ∩ (pa(W) ∪ X_T)`,
   - **Disjoint External Parents:** `Disjoint (a_L \ S_fix) (a_R \ S_fix)` where
     `a_L := pa(L) \ L`, `a_R := pa(R) \ (M ∪ R)`, and `S_fix := S ∪ (univ \ P_T)`,
   the 4 partial-scope premises:
   - `Y := (v_L ∪ c, univ \ (L ∪ M))` (`M_L M_C`),
   - `X := (v_R, univ \ (M ∪ R))` (`M_C M_R`),
   - `Z := (v_L ∪ v_R, univ \ (L ∪ M ∪ R))` (`M_L M_C M_R`),
   - `K := (X_T ∪ b ∪ S, (univ \ P_T) ∪ M)` (`M_Lᵀ V M_Rᵀ`),
   **uniquely identify `Q(X_T, univ \ P_T)` over ALL finite domains** — with ZERO positivity and
   ZERO rank assumptions (reusing `mct_trace_eq` directly)!

2. **`g18_5_target_PGIdentifiable` (Second 5-Node All-Models MCT Witness, `σ = 5`, `Known = ∅`):**
   On `G18_5` (`0→1, 0→3, 1→2, 2→4, 3→4`, i.e., `A→B, A→D, B→C, C→E, D→E`), the 4 premises
   `S4_18 = {P_{ADE}(C), P_{ABD}(E), P_{AD}(E), P_C(B, E)}` uniquely identify `P(E) = Q({4}, ∅)`
   over all finite domains even with `Known = ∅` (`σ = 5`)!
-/

open scoped BigOperators Classical Matrix

namespace Causality
namespace TCGenMCT

open CausalModel GeneralizedQ PartialScope TCMCTIncompleteness

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma markov_Q_eq {G : SemiMarkovianGraph V Empty} {D : ObsDomain V}
    (M : CausalModel G D) (P : Finset V) (o : ObsAssign D) :
    M.Q P o = ∏ v ∈ P, M.pV v o (fun u => isEmptyElim u) := by
  unfold CausalModel.Q
  rw [Fintype.sum_unique]
  have hdef : (default : ∀ u : Empty, M.DomU u) = fun u => isEmptyElim u :=
    funext (fun u => isEmptyElim u)
  rw [hdef]
  have hpu : (∏ u : Empty, M.pU u (isEmptyElim u)) = 1 := Finset.prod_empty
  rw [hpu, mul_one]

/-- External parents of `A` outside `B` in `G`. -/
def extPa (G : SemiMarkovianGraph V Empty) (A B : Finset V) : Finset V :=
  Finset.univ.filter (fun p => p ∉ B ∧ ∃ u ∈ A, G.dir p u)

/-- Vertices in `A` that have a directed child in `B`. -/
def interTo (G : SemiMarkovianGraph V Empty) (A B : Finset V) : Finset V :=
  A.filter (fun u => ∃ w ∈ B, G.dir u w)

/-- Split `ObsAssign D` along any subset `A : Finset V` into `(A → Dom) × ((univ \ A) → Dom)`. -/
private def splitSub {D : ObsDomain V} (A : Finset V) :
    ObsAssign D ≃ ((∀ v : A, D.Dom v.val) × (∀ v : (Finset.univ \ A : Finset V), D.Dom v.val)) where
  toFun o := (fun v => o v.val, fun v => o v.val)
  invFun p w :=
    if hw : w ∈ A then p.1 ⟨w, hw⟩
    else p.2 ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩⟩
  left_inv o := by funext w; by_cases hw : w ∈ A <;> simp [hw]
  right_inv := fun ⟨p1, p2⟩ => by
    ext v
    · simp [v.2]
    · have hv : v.val ∉ A := (Finset.mem_sdiff.mp v.2).2; simp [hv]

/-- Patch `o` on a subset `A` with `x : ∀ v : A, D.Dom v.val`. -/
private def patchOn {D : ObsDomain V} (A : Finset V) (x : ∀ v : A, D.Dom v.val)
    (o : ObsAssign D) : ObsAssign D :=
  fun w => if hw : w ∈ A then x ⟨w, hw⟩ else o w

private lemma patchOn_mem {D : ObsDomain V} {A : Finset V} (x : ∀ v : A, D.Dom v.val)
    (o : ObsAssign D) {w : V} (hw : w ∈ A) :
    patchOn A x o w = x ⟨w, hw⟩ := by simp [patchOn, hw]

private lemma patchOn_notMem {D : ObsDomain V} {A : Finset V} (x : ∀ v : A, D.Dom v.val)
    (o : ObsAssign D) {w : V} (hw : w ∉ A) :
    patchOn A x o w = o w := by simp [patchOn, hw]

/-- Exact sum-over-complement formula for Markovian `QXY`: summing `AgreeOn U o' obs` is summing
over `x : ∀ v : (univ \ U), D.Dom v.val` of `patchOn (univ \ U) x obs`! -/
private lemma markov_QXY_sum_patch {G : SemiMarkovianGraph V Empty} {D : ObsDomain V}
    (M : CausalModel G D) (X Y : Finset V) (obs : ObsAssign D) :
    M.QXY X Y obs =
      ∑ x : ∀ v : (Finset.univ \ (X ∪ Y) : Finset V), D.Dom v.val,
        ∏ v ∈ Finset.univ \ Y, M.pV v (patchOn (Finset.univ \ (X ∪ Y)) x obs) (fun u => isEmptyElim u) := by
  set U := X ∪ Y
  set Comp := Finset.univ \ U
  unfold CausalModel.QXY
  rw [Finset.sum_filter, ← Equiv.sum_comp (splitSub Comp).symm, Fintype.sum_prod_type_right]
  have hcomp_iff : ∀ w, w ∉ Comp ↔ w ∈ U := by
    intro w; simp [Comp]
  let oOut0 : ∀ v : (Finset.univ \ Comp : Finset V), D.Dom v.val := fun v => obs v.val
  rw [Finset.sum_eq_single oOut0]
  · apply Finset.sum_congr rfl; intro x _
    have heq : (splitSub Comp).symm (x, oOut0) = patchOn Comp x obs := by
      funext w; by_cases hw : w ∈ Comp <;> simp [splitSub, patchOn, oOut0, hw]
    have hag : AgreeOn U (patchOn Comp x obs) obs := by
      intro w hw; exact patchOn_notMem x obs ((hcomp_iff w).mpr hw)
    rw [heq, if_pos hag, markov_Q_eq]
  · intro oOut _ hne
    apply Finset.sum_eq_zero; intro x _
    have hnot : ¬ AgreeOn U ((splitSub Comp).symm (x, oOut)) obs := by
      intro hag; apply hne; funext ⟨w, hw⟩
      have hwNotC : w ∉ Comp := (Finset.mem_sdiff.mp hw).2
      have hwU : w ∈ U := (hcomp_iff w).mp hwNotC
      have := hag w hwU
      simpa [splitSub, oOut0, hwNotC] using this
    rw [if_neg hnot]
  · intro h; exact absurd (Finset.mem_univ oOut0) h

/-- Combine two disjoint subset assignments into a union assignment. -/
private def splitDisjUnion {D : ObsDomain V} {A B : Finset V} (hAB : Disjoint A B) :
    (∀ v : (A ∪ B : Finset V), D.Dom v.val) ≃
      ((∀ v : A, D.Dom v.val) × (∀ v : B, D.Dom v.val)) where
  toFun f := (fun v => f ⟨v.val, Finset.mem_union_left B v.2⟩,
              fun v => f ⟨v.val, Finset.mem_union_right A v.2⟩)
  invFun p v :=
    if hv : v.val ∈ A then p.1 ⟨v.val, hv⟩
    else p.2 ⟨v.val, (Finset.mem_union.mp v.2).resolve_left hv⟩
  left_inv f := by
    funext ⟨w, hw⟩; by_cases hA : w ∈ A <;> simp [hA]
  right_inv := fun ⟨p1, p2⟩ => by
    ext v
    · simp [v.2]
    · have hv : v.val ∉ A := Finset.disjoint_right.mp hAB v.2; simp [hv]

private lemma patchOn_union {D : ObsDomain V} {A B : Finset V} (hAB : Disjoint A B)
    (xA : ∀ v : A, D.Dom v.val) (xB : ∀ v : B, D.Dom v.val) (o : ObsAssign D) :
    patchOn (A ∪ B) ((splitDisjUnion hAB).symm (xA, xB)) o =
      patchOn A xA (patchOn B xB o) := by
  funext w
  by_cases hwA : w ∈ A
  · have hwU : w ∈ A ∪ B := Finset.mem_union_left B hwA
    simp [patchOn, splitDisjUnion, hwA, hwU]
  · by_cases hwB : w ∈ B
    · have hwU : w ∈ A ∪ B := Finset.mem_union_right A hwB
      simp [patchOn, splitDisjUnion, hwA, hwB, hwU]
    · have hwU : w ∉ A ∪ B := by simp [hwA, hwB]
      simp [patchOn, hwA, hwB, hwU]

private def equivSubEq (D : ObsDomain V) {A B : Finset V} (hAB : A = B) :
    (∀ v : A, D.Dom v.val) ≃ (∀ v : B, D.Dom v.val) where
  toFun f v := f ⟨v.val, hAB.symm ▸ v.2⟩
  invFun g v := g ⟨v.val, hAB ▸ v.2⟩
  left_inv _ := funext fun ⟨_, _⟩ => rfl
  right_inv _ := funext fun ⟨_, _⟩ => rfl

private lemma patchOn_equivSubEq {D : ObsDomain V} {A B : Finset V} (hAB : A = B)
    (x : ∀ v : B, D.Dom v.val) (o : ObsAssign D) :
    patchOn A ((equivSubEq D hAB).symm x) o = patchOn B x o := by
  subst hAB; funext w; by_cases hw : w ∈ A <;> simp [patchOn, equivSubEq, hw]

/-- **General-$n$ Block Matrix-Chain Trace Rule (`genMCT_PGIdentifiable`):**
For ANY finite Markovian DAG `G`, ANY target `(X_T, P_T)` (`X_T ⊆ P_T`), ANY pairwise disjoint
blocks `L, M, R ⊆ P_T` (`M ⊆ P_T \ X_T`, `W := P_T \ (L ∪ M ∪ R)`), and ANY conditioned set
`S ⊆ W` satisfying the structural separation & disjoint-external-parent conditions, the 4 premises
`Y, X, Z, K` uniquely identify `Q(X_T, univ \ P_T)` over ALL finite domains (zero positivity,
zero rank assumptions)! -/
theorem genMCT_PGIdentifiable
    {G : SemiMarkovianGraph V Empty}
    {𝒟 : Finset (Finset V × Finset V)} {X_T P_T L M R S : Finset V}
    (hX_sub : X_T ⊆ P_T)
    (hL_sub : L ⊆ P_T) (hM_sub : M ⊆ P_T) (hR_sub : R ⊆ P_T)
    (hLM : Disjoint L M) (hLR : Disjoint L R) (hMR : Disjoint M R)
    (hM_notX : Disjoint M X_T)
    (hS_sub : S ⊆ P_T \ (L ∪ M ∪ R))
    (hno_LR : ∀ u ∈ L, ∀ w ∈ R, ¬ G.dir u w)
    (hno_RL : ∀ u ∈ R, ∀ w ∈ L, ¬ G.dir u w)
    (hno_ML : ∀ u ∈ M, ∀ w ∈ L, ¬ G.dir u w)
    (hno_RM : ∀ u ∈ R, ∀ w ∈ M, ¬ G.dir u w)
    (hno_MW : ∀ u ∈ M, ∀ w ∈ P_T \ (L ∪ M ∪ R), ¬ G.dir u w)
    (hno_WM : ∀ p ∈ (P_T \ (L ∪ M ∪ R)) \ S, ∀ u ∈ M, ¬ G.dir p u)
    (hb_disj_vL : Disjoint (interTo G L M) (interTo G L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)))
    (hdisj_extPa : Disjoint
      (extPa G L L \ (S ∪ (Finset.univ \ P_T)))
      (extPa G R (M ∪ R) \ (S ∪ (Finset.univ \ P_T))))
    (hY_in : ((interTo G L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪ interTo G M R,
              Finset.univ \ (L ∪ M)) ∈ 𝒟)
    (hX_in : (interTo G R (P_T \ (L ∪ M ∪ R)) ∪ (R ∩ X_T),
              Finset.univ \ (M ∪ R)) ∈ 𝒟)
    (hZ_in : ((interTo G L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪
              (interTo G R (P_T \ (L ∪ M ∪ R)) ∪ (R ∩ X_T)),
              Finset.univ \ (L ∪ M ∪ R)) ∈ 𝒟)
    (hK_in : (X_T ∪ interTo G L M ∪ S, (Finset.univ \ P_T) ∪ M) ∈ 𝒟) :
    PGIdentifiable G 𝒟 X_T (Finset.univ \ P_T) := by
  intro D M₁ M₂ _ _ heq obs
  set W := P_T \ (L ∪ M ∪ R)
  set S_fix := S ∪ (Finset.univ \ P_T)
  set U_T := X_T ∪ (Finset.univ \ P_T)
  set b := interTo G L M
  set c := interTo G M R
  set vL := interTo G L W ∪ (L ∩ X_T)
  set vR := interTo G R W ∪ (R ∩ X_T)
  set aL := extPa G L L \ S_fix
  set aR := extPa G R (M ∪ R) \ S_fix
  set Lint := L \ (b ∪ vL)
  set Mint := M \ c
  set Rint := R \ vR
  set IdxA := aL ∪ vL
  set IdxD := aR ∪ vR
  set RestW := (W \ S) ∪ vL ∪ vR
  -- Basic inclusions & disjointness:
  have hW_sub_PT : W ⊆ P_T := Finset.sdiff_subset
  have hWL : Disjoint W L := Finset.disjoint_left.mpr (fun x hx hxL => (Finset.mem_sdiff.mp hx).2 (by simp [hxL]))
  have hWM : Disjoint W M := Finset.disjoint_left.mpr (fun x hx hxM => (Finset.mem_sdiff.mp hx).2 (by simp [hxM]))
  have hWR : Disjoint W R := Finset.disjoint_left.mpr (fun x hx hxR => (Finset.mem_sdiff.mp hx).2 (by simp [hxR]))
  have hb_sub_L : b ⊆ L := Finset.filter_subset _ _
  have hc_sub_M : c ⊆ M := Finset.filter_subset _ _
  have hvL_sub_L : vL ⊆ L := Finset.union_subset (Finset.filter_subset _ _) Finset.inter_subset_left
  have hvR_sub_R : vR ⊆ R := Finset.union_subset (Finset.filter_subset _ _) Finset.inter_subset_left
  have hLint_sub_L : Lint ⊆ L := Finset.sdiff_subset
  have hMint_sub_M : Mint ⊆ M := Finset.sdiff_subset
  have hRint_sub_R : Rint ⊆ R := Finset.sdiff_subset
  have haL_sub_WS : aL ⊆ W \ S := by
    intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hp1, hpNotSfix⟩
    rcases Finset.mem_filter.mp hp1 with ⟨_, hpNotL, u, huL, hpu⟩
    have hpNotS : p ∉ S := fun h => hpNotSfix (Finset.mem_union_left _ h)
    have hpPT : p ∈ P_T := by
      by_contra h; exact hpNotSfix (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩))
    have hpNotM : p ∉ M := fun h => hno_ML p h u huL hpu
    have hpNotR : p ∉ R := fun h => hno_RL p h u huL hpu
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hpPT, by simp [hpNotL, hpNotM, hpNotR]⟩, hpNotS⟩
  have haR_sub_WS : aR ⊆ W \ S := by
    intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hp1, hpNotSfix⟩
    rcases Finset.mem_filter.mp hp1 with ⟨_, hpNotMR, u, huR, hpu⟩
    have hpNotS : p ∉ S := fun h => hpNotSfix (Finset.mem_union_left _ h)
    have hpPT : p ∈ P_T := by
      by_contra h; exact hpNotSfix (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩))
    have hpNotM : p ∉ M := fun h => hpNotMR (Finset.mem_union_left _ h)
    have hpNotR : p ∉ R := fun h => hpNotMR (Finset.mem_union_right _ h)
    have hpNotL : p ∉ L := fun h => hno_LR p h u huR hpu
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hpPT, by simp [hpNotL, hpNotM, hpNotR]⟩, hpNotS⟩
  have hIdxA_sub_RestW : IdxA ⊆ RestW :=
    Finset.union_subset (haL_sub_WS.trans (Finset.subset_union_left.trans Finset.subset_union_left))
      (Finset.subset_union_right.trans Finset.subset_union_left)
  have hIdxD_sub_RestW : IdxD ⊆ RestW :=
    Finset.union_subset (haR_sub_WS.trans (Finset.subset_union_left.trans Finset.subset_union_left))
      Finset.subset_union_right
  have hIdxA_disj_IdxD : Disjoint IdxA IdxD := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hdisj_extPa, ?_⟩,
      Finset.disjoint_union_right.mpr ⟨?_, hLR.mono hvL_sub_L hvR_sub_R⟩⟩
    · exact hWR.mono (haL_sub_WS.trans Finset.sdiff_subset) hvR_sub_R
    · exact hWL.symm.mono hvL_sub_L (haR_sub_WS.trans Finset.sdiff_subset)
  have hRestW_disj_Sfix : Disjoint RestW S_fix := by
    refine Finset.disjoint_left.mpr (fun w hw hwS => ?_)
    rcases Finset.mem_union.mp hwS with hwS' | hwNotPT
    · rcases Finset.mem_union.mp hw with hw1 | hwR
      · rcases Finset.mem_union.mp hw1 with hwWS | hwL
        · exact (Finset.mem_sdiff.mp hwWS).2 hwS'
        · exact Finset.disjoint_left.mp hWL (hS_sub hwS') (hvL_sub_L hwL)
      · exact Finset.disjoint_left.mp hWR (hS_sub hwS') (hvR_sub_R hwR)
    · have hwPT : w ∈ P_T := by
        rcases Finset.mem_union.mp hw with hw1 | hwR
        · rcases Finset.mem_union.mp hw1 with hwWS | hwL
          · exact hW_sub_PT (Finset.mem_sdiff.mp hwWS).1
          · exact hL_sub (hvL_sub_L hwL)
        · exact hR_sub (hvR_sub_R hwR)
      exact (Finset.mem_sdiff.mp hwNotPT).2 hwPT
  have hRestW_disj_b : Disjoint RestW b := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, hb_disj_vL.symm⟩,
      hLR.symm.mono hvR_sub_R hb_sub_L⟩
    exact hWL.mono Finset.sdiff_subset hb_sub_L
  have hRestW_disj_M : Disjoint RestW M :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hWM.mono Finset.sdiff_subset le_rfl,
      hLM.mono hvL_sub_L le_rfl⟩, hMR.symm.mono hvR_sub_R le_rfl⟩
  have hRestW_disj_Lint : Disjoint RestW Lint := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hWL.mono Finset.sdiff_subset hLint_sub_L,
      Finset.disjoint_left.mpr (fun w hw hwL => (Finset.mem_sdiff.mp hwL).2 (Finset.mem_union_right _ hw))⟩,
      hLR.symm.mono hvR_sub_R hLint_sub_L⟩
  have hRestW_disj_Rint : Disjoint RestW Rint := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hWR.mono Finset.sdiff_subset hRint_sub_R,
      hLR.mono hvL_sub_L hRint_sub_R⟩,
      Finset.disjoint_left.mpr (fun w hw hwR => (Finset.mem_sdiff.mp hwR).2 hw)⟩
  -- Key locality properties of blocks `L`, `M`, `R`, `W`:
  have hL_dep : ∀ (M' : CausalModel G D) (o₁ o₂ : ObsAssign D),
      AgreeOn (IdxA ∪ b ∪ Lint ∪ S_fix) o₁ o₂ →
      ∏ v ∈ L, M'.pV v o₁ (fun u => isEmptyElim u) = ∏ v ∈ L, M'.pV v o₂ (fun u => isEmptyElim u) := by
    intro M' o₁ o₂ hag
    apply Finset.prod_congr rfl; intro v hvL
    have hv_in : v ∈ IdxA ∪ b ∪ Lint ∪ S_fix := by
      by_cases h1 : v ∈ b ∪ vL
      · rcases Finset.mem_union.mp h1 with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h1))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h2)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvL, h1⟩))
    refine M'.pV_local v o₁ o₂ _ _ (hag v hv_in) (fun p hpv => hag p ?_) (fun u => isEmptyElim u)
    by_cases hpL : p ∈ L
    · by_cases h1 : p ∈ b ∪ vL
      · rcases Finset.mem_union.mp h1 with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h1))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h2)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hpL, h1⟩))
    · by_cases hpS : p ∈ S_fix
      · exact Finset.mem_union_right _ hpS
      · have hpa : p ∈ aL := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpL, v, hvL, hpv⟩, hpS⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hpa)))
  have hM_dep : ∀ (M' : CausalModel G D) (o₁ o₂ : ObsAssign D),
      AgreeOn (b ∪ c ∪ Mint ∪ S_fix) o₁ o₂ →
      ∏ v ∈ M, M'.pV v o₁ (fun u => isEmptyElim u) = ∏ v ∈ M, M'.pV v o₂ (fun u => isEmptyElim u) := by
    intro M' o₁ o₂ hag
    apply Finset.prod_congr rfl; intro v hvM
    have hv_in : v ∈ b ∪ c ∪ Mint ∪ S_fix := by
      by_cases hc' : v ∈ c
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hc'))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvM, hc'⟩))
    refine M'.pV_local v o₁ o₂ _ _ (hag v hv_in) (fun p hpv => hag p ?_) (fun u => isEmptyElim u)
    by_cases hpM : p ∈ M
    · by_cases hc' : p ∈ c
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hc'))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hpM, hc'⟩))
    · by_cases hpL : p ∈ L
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hpL, v, hvM, hpv⟩)))
      · apply Finset.mem_union_right
        by_cases hpPT : p ∈ P_T
        · have hpNotR : p ∉ R := fun h => hno_RM p h v hvM hpv
          have hpW : p ∈ W := Finset.mem_sdiff.mpr ⟨hpPT, by simp [hpL, hpM, hpNotR]⟩
          by_cases hpS : p ∈ S
          · exact Finset.mem_union_left _ hpS
          · exact absurd hpv (hno_WM p (Finset.mem_sdiff.mpr ⟨hpW, hpS⟩) v hvM)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpPT⟩)
  have hR_dep : ∀ (M' : CausalModel G D) (o₁ o₂ : ObsAssign D),
      AgreeOn (c ∪ IdxD ∪ Rint ∪ S_fix) o₁ o₂ →
      ∏ v ∈ R, M'.pV v o₁ (fun u => isEmptyElim u) = ∏ v ∈ R, M'.pV v o₂ (fun u => isEmptyElim u) := by
    intro M' o₁ o₂ hag
    apply Finset.prod_congr rfl; intro v hvR
    have hv_in : v ∈ c ∪ IdxD ∪ Rint ∪ S_fix := by
      by_cases hv' : v ∈ vR
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ hv')))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvR, hv'⟩))
    refine M'.pV_local v o₁ o₂ _ _ (hag v hv_in) (fun p hpv => hag p ?_) (fun u => isEmptyElim u)
    by_cases hpR : p ∈ R
    · by_cases hv' : p ∈ vR
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ hv')))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hpR, hv'⟩))
    · by_cases hpM : p ∈ M
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hpM, v, hvR, hpv⟩)))
      · by_cases hpS : p ∈ S_fix
        · exact Finset.mem_union_right _ hpS
        · have hpa : p ∈ aR := Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hpM, hpR], v, hvR, hpv⟩, hpS⟩
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hpa)))
  have hW_dep : ∀ (M' : CausalModel G D) (o₁ o₂ : ObsAssign D),
      AgreeOn (RestW ∪ S_fix) o₁ o₂ →
      ∏ w ∈ W, M'.pV w o₁ (fun u => isEmptyElim u) = ∏ w ∈ W, M'.pV w o₂ (fun u => isEmptyElim u) := by
    intro M' o₁ o₂ hag
    apply Finset.prod_congr rfl; intro w hwW
    have hw_in : w ∈ RestW ∪ S_fix := by
      by_cases hwS : w ∈ S
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hwS)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hwW, hwS⟩)))
    refine M'.pV_local w o₁ o₂ _ _ (hag w hw_in) (fun p hpw => hag p ?_) (fun u => isEmptyElim u)
    by_cases hpPT : p ∈ P_T
    · by_cases hpL : p ∈ L
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpL, w, hwW, hpw⟩))))
      · by_cases hpM : p ∈ M
        · exact absurd hpw (hno_MW p hpM w hwW)
        · by_cases hpR : p ∈ R
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpR, w, hwW, hpw⟩)))
          · have hpW : p ∈ W := Finset.mem_sdiff.mpr ⟨hpPT, by simp [hpL, hpM, hpR]⟩
            by_cases hpS : p ∈ S
            · exact Finset.mem_union_right _ (Finset.mem_union_left _ hpS)
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hpW, hpS⟩)))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpPT⟩))
  -- Now prove that for EVERY assignment `oS : ∀ s : (S \ U_T : Finset V), D.Dom s.val`, the inner
  -- slice over `(S \ U_T)` fixed to `oS` matches between `M₁` and `M₂` via `mct_trace_eq`!
  have hslice_eq : ∀ (oS : ∀ s : (S \ U_T : Finset V), D.Dom s.val),
      let baseObs : ObsAssign D := patchOn (S \ U_T) oS obs
      let I_A := ∀ v : IdxA, D.Dom v.val
      let I_B := ∀ v : b, D.Dom v.val
      let I_C := ∀ v : c, D.Dom v.val
      let I_D := ∀ v : IdxD, D.Dom v.val
      (∑ xb : I_B, ∑ xc : I_C, ∑ rw : ∀ v : RestW, D.Dom v.val,
        ∑ xl : ∀ v : Lint, D.Dom v.val, ∑ xm : ∀ v : Mint, D.Dom v.val, ∑ xr : ∀ v : Rint, D.Dom v.val,
          if AgreeOn U_T (patchOn RestW rw baseObs) obs then
            ∏ v ∈ P_T, M₁.pV v (patchOn Rint xr (patchOn Mint xm (patchOn Lint xl
              (patchOn RestW rw (patchOn c xc (patchOn b xb baseObs)))))) (fun u => isEmptyElim u)
          else 0) =
      (∑ xb : I_B, ∑ xc : I_C, ∑ rw : ∀ v : RestW, D.Dom v.val,
        ∑ xl : ∀ v : Lint, D.Dom v.val, ∑ xm : ∀ v : Mint, D.Dom v.val, ∑ xr : ∀ v : Rint, D.Dom v.val,
          if AgreeOn U_T (patchOn RestW rw baseObs) obs then
            ∏ v ∈ P_T, M₂.pV v (patchOn Rint xr (patchOn Mint xm (patchOn Lint xl
              (patchOn RestW rw (patchOn c xc (patchOn b xb baseObs)))))) (fun u => isEmptyElim u)
          else 0) := by
    intro oS baseObs I_A I_B I_C I_D
    -- Define the 4 matrices for any model `M'` at this fixed `baseObs`:
    let MB : CausalModel G D → Matrix I_A I_B ℝ := fun M' a xb =>
      ∑ xl : ∀ v : Lint, D.Dom v.val,
        ∏ v ∈ L, M'.pV v (patchOn Lint xl (patchOn b xb (patchOn IdxA a baseObs))) (fun u => isEmptyElim u)
    let MC : CausalModel G D → Matrix I_B I_C ℝ := fun M' xb xc =>
      ∑ xm : ∀ v : Mint, D.Dom v.val,
        ∏ v ∈ M, M'.pV v (patchOn Mint xm (patchOn c xc (patchOn b xb baseObs))) (fun u => isEmptyElim u)
    let MD : CausalModel G D → Matrix I_C I_D ℝ := fun M' xc xd =>
      ∑ xr : ∀ v : Rint, D.Dom v.val,
        ∏ v ∈ R, M'.pV v (patchOn Rint xr (patchOn IdxD xd (patchOn c xc baseObs))) (fun u => isEmptyElim u)
    let aOf : (∀ v : RestW, D.Dom v.val) → I_A := fun rw v => rw ⟨v.val, hIdxA_sub_RestW v.2⟩
    let dOf : (∀ v : RestW, D.Dom v.val) → I_D := fun rw v => rw ⟨v.val, hIdxD_sub_RestW v.2⟩
    let Vmat : CausalModel G D → Matrix I_A I_D ℝ := fun M' a xd =>
      ∑ rw : ∀ v : RestW, D.Dom v.val,
        (if aOf rw = a ∧ dOf rw = xd ∧ AgreeOn U_T (patchOn RestW rw baseObs) obs then (1 : ℝ) else 0) *
        ∏ w ∈ W, M'.pV w (patchOn RestW rw baseObs) (fun u => isEmptyElim u)
    -- Helper: `L, M, R, W` partition `P_T`!
    have hPT_part : ∀ (M' : CausalModel G D) (o : ObsAssign D),
        ∏ v ∈ P_T, M'.pV v o (fun u => isEmptyElim u) =
        (∏ v ∈ L, M'.pV v o (fun u => isEmptyElim u)) *
        (∏ v ∈ M, M'.pV v o (fun u => isEmptyElim u)) *
        (∏ v ∈ R, M'.pV v o (fun u => isEmptyElim u)) *
        (∏ w ∈ W, M'.pV w o (fun u => isEmptyElim u)) := by
      intro M' o
      have hU : L ∪ M ∪ R ∪ W = P_T := by
        ext v; simp only [W, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (((h | h) | h) | ⟨h, _⟩); exact hL_sub h; exact hM_sub h; exact hR_sub h; exact h
        · intro hv; by_cases h1 : v ∈ L ∪ M ∪ R
          · rcases Finset.mem_union.mp h1 with h2 | h3
            · rcases Finset.mem_union.mp h2 with hL | hM
              · exact Or.inl (Or.inl (Or.inl hL))
              · exact Or.inl (Or.inl (Or.inr hM))
            · exact Or.inl (Or.inr h3)
          · exact Or.inr ⟨hv, by simpa only [Finset.mem_union] using h1⟩
      rw [← hU, Finset.prod_union (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hWL.symm, hWM.symm⟩, hWR.symm⟩),
        Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hLR, hMR⟩), Finset.prod_union hLM]
    -- Verify the 4 matrix equations `hY`, `hX`, `hZ`, `hK`:
    -- 1. `hY : MB M₁ * MC M₁ = MB M₂ * MC M₂`
    have hY_eq : ∀ (M' : CausalModel G D) (a : I_A) (xc : I_C),
        (MB M' * MC M') a xc =
        M'.QXY (vL ∪ c) (Finset.univ \ (L ∪ M)) (patchOn c xc (patchOn IdxA a baseObs)) := by
      intro M' a xc
      rw [markov_QXY_sum_patch]
      have hP_Y : Finset.univ \ (Finset.univ \ (L ∪ M)) = L ∪ M := by ext v; simp
      have hComp_Y : Finset.univ \ ((vL ∪ c) ∪ (Finset.univ \ (L ∪ M))) = b ∪ (Lint ∪ Mint) := by
        ext v; simp only [Lint, Mint, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          not_or, not_and_or, not_not]
        constructor
        · rintro ⟨⟨hvL', hvc'⟩, hLM'⟩
          rcases hLM' with hvL_ | hvM_
          · by_cases hvb : v ∈ b
            · exact Or.inl hvb
            · exact Or.inr (Or.inl ⟨hvL_, by simp [hvb, hvL']⟩)
          · exact Or.inr (Or.inr ⟨hvM_, hvc'⟩)
        · rintro (hvb | ⟨hvL_, hnot⟩ | ⟨hvM_, hvc'⟩)
          · exact ⟨⟨Finset.disjoint_left.mp hb_disj_vL hvb,
              fun h => Finset.disjoint_left.mp hLM (hb_sub_L hvb) (hc_sub_M h)⟩, Or.inl (hb_sub_L hvb)⟩
          · exact ⟨⟨hnot.2,
              fun h => Finset.disjoint_left.mp hLM hvL_ (hc_sub_M h)⟩, Or.inl hvL_⟩
          · exact ⟨⟨fun h => Finset.disjoint_left.mp hLM (hvL_sub_L h) hvM_, hvc'⟩, Or.inr hvM_⟩
      have hd1 : Disjoint Lint Mint := hLM.mono hLint_sub_L hMint_sub_M
      have hd2 : Disjoint b (Lint ∪ Mint) := Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_left.mpr (fun w hw hwL => (Finset.mem_sdiff.mp hwL).2 (Finset.mem_union_left _ hw)),
         hLM.mono hb_sub_L hMint_sub_M⟩
      have hrew : (∑ x : ∀ v : (Finset.univ \ ((vL ∪ c) ∪ (Finset.univ \ (L ∪ M))) : Finset V), D.Dom v.val,
            ∏ v ∈ Finset.univ \ (Finset.univ \ (L ∪ M)),
              M'.pV v (patchOn _ x (patchOn c xc (patchOn IdxA a baseObs))) (fun u => isEmptyElim u)) =
          ∑ xb : I_B, ∑ xl : ∀ v : Lint, D.Dom v.val, ∑ xm : ∀ v : Mint, D.Dom v.val,
            (∏ v ∈ L, M'.pV v (patchOn Lint xl (patchOn b xb (patchOn IdxA a baseObs))) (fun u => isEmptyElim u)) *
            (∏ v ∈ M, M'.pV v (patchOn Mint xm (patchOn c xc (patchOn b xb baseObs))) (fun u => isEmptyElim u)) := by
        let eAll := ((equivSubEq D hComp_Y).trans (splitDisjUnion hd2)).trans
          (Equiv.prodCongr (Equiv.refl _) (splitDisjUnion hd1))
        rw [← Equiv.sum_comp eAll.symm, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro xb _
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro xl _
        apply Finset.sum_congr rfl; intro xm _
        rw [hP_Y, Finset.prod_union hLM]
        have hoFull : patchOn (Finset.univ \ ((vL ∪ c) ∪ (Finset.univ \ (L ∪ M))))
            (eAll.symm (xb, xl, xm)) (patchOn c xc (patchOn IdxA a baseObs)) =
            patchOn b xb (patchOn Lint xl (patchOn Mint xm (patchOn c xc (patchOn IdxA a baseObs)))) := by
          dsimp only [eAll]
          simp only [Equiv.symm_trans, Equiv.trans_apply, Equiv.prodCongr_symm,
            Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply]
          rw [patchOn_equivSubEq hComp_Y, patchOn_union hd2, patchOn_union hd1]
        congr 1
        · apply hL_dep; intro w hw; rw [hoFull]
          have hwNotM : w ∉ M := by
            rcases Finset.mem_union.mp hw with hw1 | hwS
            · rcases Finset.mem_union.mp hw1 with hw2 | hwLint
              · rcases Finset.mem_union.mp hw2 with hwA | hwb
                · exact Finset.disjoint_left.mp hRestW_disj_M (hIdxA_sub_RestW hwA)
                · exact Finset.disjoint_left.mp hLM (hb_sub_L hwb)
              · exact Finset.disjoint_left.mp hLM (hLint_sub_L hwLint)
            · rcases Finset.mem_union.mp hwS with hwS' | hwNotPT
              · exact Finset.disjoint_left.mp hWM (hS_sub hwS')
              · exact fun h => (Finset.mem_sdiff.mp hwNotPT).2 (hM_sub h)
          have hwNotMint : w ∉ Mint := fun h => hwNotM (hMint_sub_M h)
          have hwNotc : w ∉ c := fun h => hwNotM (hc_sub_M h)
          by_cases hwb : w ∈ b
          · have hwNotLint : w ∉ Lint := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hwb)
            simp [patchOn, hwb, hwNotLint]
          · by_cases hwL : w ∈ Lint
            · simp [patchOn, hwb, hwL]
            · simp [patchOn, hwb, hwL, hwNotMint, hwNotc]
        · apply hM_dep; intro w hw; rw [hoFull]
          have hwNotLint : w ∉ Lint := by
            rcases Finset.mem_union.mp hw with hw1 | hwS
            · rcases Finset.mem_union.mp hw1 with hw2 | hwMint
              · rcases Finset.mem_union.mp hw2 with hwb | hwc
                · exact fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hwb)
                · exact fun h => Finset.disjoint_left.mp hLM.symm (hc_sub_M hwc) (hLint_sub_L h)
              · exact fun h => Finset.disjoint_left.mp hLM.symm (hMint_sub_M hwMint) (hLint_sub_L h)
            · rcases Finset.mem_union.mp hwS with hwS' | hwNotPT
              · exact fun h => Finset.disjoint_left.mp hWL (hS_sub hwS') (hLint_sub_L h)
              · exact fun h => (Finset.mem_sdiff.mp hwNotPT).2 (hL_sub (hLint_sub_L h))
          have hwNotIdxA : w ∉ IdxA := by
            rcases Finset.mem_union.mp hw with hw1 | hwS
            · rcases Finset.mem_union.mp hw1 with hw2 | hwMint
              · rcases Finset.mem_union.mp hw2 with hwb | hwc
                · exact fun h => Finset.disjoint_left.mp hRestW_disj_b (hIdxA_sub_RestW h) hwb
                · exact fun h => Finset.disjoint_left.mp hRestW_disj_M (hIdxA_sub_RestW h) (hc_sub_M hwc)
              · exact fun h => Finset.disjoint_left.mp hRestW_disj_M (hIdxA_sub_RestW h) (hMint_sub_M hwMint)
            · exact fun h => Finset.disjoint_left.mp hRestW_disj_Sfix (hIdxA_sub_RestW h) hwS
          by_cases hwb : w ∈ b
          · have hwNotM : w ∉ M := Finset.disjoint_left.mp hLM (hb_sub_L hwb)
            have hwNotMint : w ∉ Mint := fun h => hwNotM (hMint_sub_M h)
            have hwNotc : w ∉ c := fun h => hwNotM (hc_sub_M h)
            simp [patchOn, hwb, hwNotMint, hwNotc]
          · by_cases hwMint : w ∈ Mint
            · simp [patchOn, hwb, hwNotLint, hwMint]
            · by_cases hwc : w ∈ c
              · simp [patchOn, hwb, hwNotLint, hwMint, hwc]
              · simp [patchOn, hwb, hwNotLint, hwMint, hwc, hwNotIdxA]
      rw [hrew]
      simp only [Matrix.mul_apply, MB, MC]
      apply Finset.sum_congr rfl; intro xb _
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro xl _
      rw [Finset.mul_sum]
    have hY : MB M₁ * MC M₁ = MB M₂ * MC M₂ := by
      ext a xc; rw [hY_eq M₁ a xc, hY_eq M₂ a xc]; exact heq _ hY_in _
    -- 2. `hX : MC M₁ * MD M₁ = MC M₂ * MD M₂`
    have hX_eq : ∀ (M' : CausalModel G D) (xb : I_B) (xd : I_D),
        (MC M' * MD M') xb xd =
        M'.QXY vR (Finset.univ \ (M ∪ R)) (patchOn IdxD xd (patchOn b xb baseObs)) := by
      intro M' xb xd
      rw [markov_QXY_sum_patch]
      have hP_X : Finset.univ \ (Finset.univ \ (M ∪ R)) = M ∪ R := by ext v; simp
      have hComp_X : Finset.univ \ (vR ∪ (Finset.univ \ (M ∪ R))) = c ∪ (Mint ∪ Rint) := by
        ext v; simp only [Mint, Rint, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          not_or, not_and_or, not_not]
        constructor
        · rintro ⟨hvR', hMR'⟩
          rcases hMR' with hvM | hvR_
          · by_cases hvc : v ∈ c
            · exact Or.inl hvc
            · exact Or.inr (Or.inl ⟨hvM, hvc⟩)
          · exact Or.inr (Or.inr ⟨hvR_, hvR'⟩)
        · rintro (hvc | ⟨hvM, hvc⟩ | ⟨hvR_, hvR'⟩)
          · exact ⟨fun h => Finset.disjoint_left.mp hMR (hc_sub_M hvc) (hvR_sub_R h), Or.inl (hc_sub_M hvc)⟩
          · exact ⟨fun h => Finset.disjoint_left.mp hMR hvM (hvR_sub_R h), Or.inl hvM⟩
          · exact ⟨hvR', Or.inr hvR_⟩
      have hd1 : Disjoint Mint Rint := hMR.mono hMint_sub_M hRint_sub_R
      have hd2 : Disjoint c (Mint ∪ Rint) := Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_left.mpr (fun w hw hwM => (Finset.mem_sdiff.mp hwM).2 hw),
         hMR.mono hc_sub_M hRint_sub_R⟩
      have hrew : (∑ x : ∀ v : (Finset.univ \ (vR ∪ (Finset.univ \ (M ∪ R))) : Finset V), D.Dom v.val,
            ∏ v ∈ Finset.univ \ (Finset.univ \ (M ∪ R)),
              M'.pV v (patchOn _ x (patchOn IdxD xd (patchOn b xb baseObs))) (fun u => isEmptyElim u)) =
          ∑ xc : I_C, ∑ xm : ∀ v : Mint, D.Dom v.val, ∑ xr : ∀ v : Rint, D.Dom v.val,
            (∏ v ∈ M, M'.pV v (patchOn Mint xm (patchOn c xc (patchOn b xb baseObs))) (fun u => isEmptyElim u)) *
            (∏ v ∈ R, M'.pV v (patchOn Rint xr (patchOn IdxD xd (patchOn c xc baseObs))) (fun u => isEmptyElim u)) := by
        let eAll := ((equivSubEq D hComp_X).trans (splitDisjUnion hd2)).trans
          (Equiv.prodCongr (Equiv.refl _) (splitDisjUnion hd1))
        rw [← Equiv.sum_comp eAll.symm, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro xc _
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro xm _
        apply Finset.sum_congr rfl; intro xr _
        rw [hP_X, Finset.prod_union hMR]
        have hoFull : patchOn (Finset.univ \ (vR ∪ (Finset.univ \ (M ∪ R))))
            (eAll.symm (xc, xm, xr)) (patchOn IdxD xd (patchOn b xb baseObs)) =
            patchOn c xc (patchOn Mint xm (patchOn Rint xr (patchOn IdxD xd (patchOn b xb baseObs)))) := by
          dsimp only [eAll]
          simp only [Equiv.symm_trans, Equiv.trans_apply, Equiv.prodCongr_symm,
            Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply]
          rw [patchOn_equivSubEq hComp_X, patchOn_union hd2, patchOn_union hd1]
        congr 1
        · apply hM_dep; intro w hw; rw [hoFull]
          have hwNotRint : w ∉ Rint := by
            rcases Finset.mem_union.mp hw with hw1 | hwS
            · rcases Finset.mem_union.mp hw1 with hw2 | hwMint
              · rcases Finset.mem_union.mp hw2 with hwb | hwc
                · exact fun h => Finset.disjoint_left.mp hLR (hb_sub_L hwb) (hRint_sub_R h)
                · exact fun h => Finset.disjoint_left.mp hMR (hc_sub_M hwc) (hRint_sub_R h)
              · exact fun h => Finset.disjoint_left.mp hMR (hMint_sub_M hwMint) (hRint_sub_R h)
            · rcases Finset.mem_union.mp hwS with hwS' | hwNotPT
              · exact fun h => Finset.disjoint_left.mp hWR (hS_sub hwS') (hRint_sub_R h)
              · exact fun h => (Finset.mem_sdiff.mp hwNotPT).2 (hR_sub (hRint_sub_R h))
          have hwNotIdxD : w ∉ IdxD := by
            rcases Finset.mem_union.mp hw with hw1 | hwS
            · rcases Finset.mem_union.mp hw1 with hw2 | hwMint
              · rcases Finset.mem_union.mp hw2 with hwb | hwc
                · exact fun h => Finset.disjoint_left.mp hRestW_disj_b (hIdxD_sub_RestW h) hwb
                · exact fun h => Finset.disjoint_left.mp hRestW_disj_M (hIdxD_sub_RestW h) (hc_sub_M hwc)
              · exact fun h => Finset.disjoint_left.mp hRestW_disj_M (hIdxD_sub_RestW h) (hMint_sub_M hwMint)
            · exact fun h => Finset.disjoint_left.mp hRestW_disj_Sfix (hIdxD_sub_RestW h) hwS
          by_cases hwc : w ∈ c
          · have hwNotMint : w ∉ Mint := fun h => (Finset.mem_sdiff.mp h).2 hwc
            simp [patchOn, hwc, hwNotMint]
          · by_cases hwMint : w ∈ Mint
            · simp [patchOn, hwc, hwMint]
            · simp [patchOn, hwc, hwMint, hwNotRint, hwNotIdxD]
        · apply hR_dep; intro w hw; rw [hoFull]
          have hwNotMint : w ∉ Mint := by
            rcases Finset.mem_union.mp hw with hw1 | hwS
            · rcases Finset.mem_union.mp hw1 with hw2 | hwRint
              · rcases Finset.mem_union.mp hw2 with hwc | hwD
                · exact fun h => (Finset.mem_sdiff.mp h).2 hwc
                · exact fun h => Finset.disjoint_left.mp hRestW_disj_M (hIdxD_sub_RestW hwD) (hMint_sub_M h)
              · exact fun h => Finset.disjoint_left.mp hMR (hMint_sub_M h) (hRint_sub_R hwRint)
            · rcases Finset.mem_union.mp hwS with hwS' | hwNotPT
              · exact fun h => Finset.disjoint_left.mp hWM (hS_sub hwS') (hMint_sub_M h)
              · exact fun h => (Finset.mem_sdiff.mp hwNotPT).2 (hM_sub (hMint_sub_M h))
          have hwNotb : w ∉ b := by
            rcases Finset.mem_union.mp hw with hw1 | hwS
            · rcases Finset.mem_union.mp hw1 with hw2 | hwRint
              · rcases Finset.mem_union.mp hw2 with hwc | hwD
                · exact fun h => Finset.disjoint_left.mp hLM (hb_sub_L h) (hc_sub_M hwc)
                · exact fun h => Finset.disjoint_left.mp hRestW_disj_b (hIdxD_sub_RestW hwD) h
              · exact fun h => Finset.disjoint_left.mp hLR (hb_sub_L h) (hRint_sub_R hwRint)
            · rcases Finset.mem_union.mp hwS with hwS' | hwNotPT
              · exact fun h => Finset.disjoint_left.mp hWL (hS_sub hwS') (hb_sub_L h)
              · exact fun h => (Finset.mem_sdiff.mp hwNotPT).2 (hL_sub (hb_sub_L h))
          by_cases hwc : w ∈ c
          · have hwNotRint : w ∉ Rint := fun h => Finset.disjoint_left.mp hMR (hc_sub_M hwc) (hRint_sub_R h)
            have hwNotD : w ∉ IdxD := fun h => Finset.disjoint_left.mp hRestW_disj_M (hIdxD_sub_RestW h) (hc_sub_M hwc)
            simp [patchOn, hwc, hwNotRint, hwNotD]
          · by_cases hwRint : w ∈ Rint
            · simp [patchOn, hwc, hwNotMint, hwRint]
            · by_cases hwD : w ∈ IdxD
              · simp [patchOn, hwc, hwNotMint, hwRint, hwD]
              · simp [patchOn, hwc, hwNotMint, hwRint, hwD, hwNotb]
      rw [hrew]
      simp only [Matrix.mul_apply, MC, MD]
      apply Finset.sum_congr rfl; intro xc _
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro xm _
      rw [Finset.mul_sum]
    have hX : MC M₁ * MD M₁ = MC M₂ * MD M₂ := by
      ext xb xd; rw [hX_eq M₁ xb xd, hX_eq M₂ xb xd]; exact heq _ hX_in _
    -- 3. `hZ : MB M₁ * MC M₁ * MD M₁ = MB M₂ * MC M₂ * MD M₂`
    have hZ_eq : ∀ (M' : CausalModel G D) (a : I_A) (xd : I_D),
        (MB M' * MC M' * MD M') a xd =
        M'.QXY (vL ∪ vR) (Finset.univ \ (L ∪ M ∪ R)) (patchOn IdxD xd (patchOn IdxA a baseObs)) := by
      intro M' a xd
      rw [markov_QXY_sum_patch]
      have hP_Z : Finset.univ \ (Finset.univ \ (L ∪ M ∪ R)) = L ∪ M ∪ R := by ext v; simp
      have hComp_Z : Finset.univ \ ((vL ∪ vR) ∪ (Finset.univ \ (L ∪ M ∪ R))) =
          (b ∪ c) ∪ (Lint ∪ (Mint ∪ Rint)) := by
        ext v; simp only [Lint, Mint, Rint, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          not_or, not_and_or, not_not]
        constructor
        · rintro ⟨⟨hvL', hvR'⟩, hLMR⟩
          rcases hLMR with (hvL_ | hvM_) | hvR_
          · by_cases hvb : v ∈ b
            · exact Or.inl (Or.inl hvb)
            · exact Or.inr (Or.inl ⟨hvL_, by simp [hvb, hvL']⟩)
          · by_cases hvc : v ∈ c
            · exact Or.inl (Or.inr hvc)
            · exact Or.inr (Or.inr (Or.inl ⟨hvM_, hvc⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨hvR_, hvR'⟩))
        · rintro ((hvb | hvc) | (⟨hvL_, hnot⟩ | ⟨hvM_, hvc⟩ | ⟨hvR_, hvR'⟩))
          · exact ⟨⟨Finset.disjoint_left.mp hb_disj_vL hvb,
              fun h => Finset.disjoint_left.mp hLR (hb_sub_L hvb) (hvR_sub_R h)⟩, Or.inl (Or.inl (hb_sub_L hvb))⟩
          · exact ⟨⟨fun h => Finset.disjoint_left.mp hLM (hvL_sub_L h) (hc_sub_M hvc),
              fun h => Finset.disjoint_left.mp hMR (hc_sub_M hvc) (hvR_sub_R h)⟩, Or.inl (Or.inr (hc_sub_M hvc))⟩
          · exact ⟨⟨hnot.2,
              fun h => Finset.disjoint_left.mp hLR hvL_ (hvR_sub_R h)⟩, Or.inl (Or.inl hvL_)⟩
          · exact ⟨⟨fun h => Finset.disjoint_left.mp hLM (hvL_sub_L h) hvM_,
              fun h => Finset.disjoint_left.mp hMR hvM_ (hvR_sub_R h)⟩, Or.inl (Or.inr hvM_)⟩
          · exact ⟨⟨fun h => Finset.disjoint_left.mp hLR (hvL_sub_L h) hvR_, hvR'⟩, Or.inr hvR_⟩
      have hd_bc : Disjoint b c := hLM.mono hb_sub_L hc_sub_M
      have hd_MR : Disjoint Mint Rint := hMR.mono hMint_sub_M hRint_sub_R
      have hd_LMR : Disjoint Lint (Mint ∪ Rint) := Finset.disjoint_union_right.mpr
        ⟨hLM.mono hLint_sub_L hMint_sub_M, hLR.mono hLint_sub_L hRint_sub_R⟩
      have hd_top : Disjoint (b ∪ c) (Lint ∪ (Mint ∪ Rint)) := by
        refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, Finset.disjoint_union_right.mpr ⟨?_, ?_⟩⟩,
          Finset.disjoint_union_right.mpr ⟨?_, Finset.disjoint_union_right.mpr ⟨?_, ?_⟩⟩⟩
        · exact Finset.disjoint_left.mpr (fun w hw hwL => (Finset.mem_sdiff.mp hwL).2 (Finset.mem_union_left _ hw))
        · exact hLM.mono hb_sub_L hMint_sub_M
        · exact hLR.mono hb_sub_L hRint_sub_R
        · exact hLM.symm.mono hc_sub_M hLint_sub_L
        · exact Finset.disjoint_left.mpr (fun w hw hwM => (Finset.mem_sdiff.mp hwM).2 hw)
        · exact hMR.mono hc_sub_M hRint_sub_R
      have hrew : (∑ x : ∀ v : (Finset.univ \ ((vL ∪ vR) ∪ (Finset.univ \ (L ∪ M ∪ R))) : Finset V), D.Dom v.val,
            ∏ v ∈ Finset.univ \ (Finset.univ \ (L ∪ M ∪ R)),
              M'.pV v (patchOn _ x (patchOn IdxD xd (patchOn IdxA a baseObs))) (fun u => isEmptyElim u)) =
          ∑ xb : I_B, ∑ xc : I_C, ∑ xl : ∀ v : Lint, D.Dom v.val, ∑ xm : ∀ v : Mint, D.Dom v.val,
            ∑ xr : ∀ v : Rint, D.Dom v.val,
              (∏ v ∈ L, M'.pV v (patchOn Lint xl (patchOn b xb (patchOn IdxA a baseObs))) (fun u => isEmptyElim u)) *
              (∏ v ∈ M, M'.pV v (patchOn Mint xm (patchOn c xc (patchOn b xb baseObs))) (fun u => isEmptyElim u)) *
              (∏ v ∈ R, M'.pV v (patchOn Rint xr (patchOn IdxD xd (patchOn c xc baseObs))) (fun u => isEmptyElim u)) := by
        let eAll := ((equivSubEq D hComp_Z).trans (splitDisjUnion hd_top)).trans
          (Equiv.prodCongr (splitDisjUnion hd_bc)
            ((splitDisjUnion hd_LMR).trans (Equiv.prodCongr (Equiv.refl _) (splitDisjUnion hd_MR))))
        rw [← Equiv.sum_comp eAll.symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro xb _
        apply Finset.sum_congr rfl; intro xc _
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro xl _
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro xm _
        apply Finset.sum_congr rfl; intro xr _
        rw [hP_Z, Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hLR, hMR⟩), Finset.prod_union hLM]
        have hoFull : patchOn (Finset.univ \ ((vL ∪ vR) ∪ (Finset.univ \ (L ∪ M ∪ R))))
            (eAll.symm ((xb, xc), (xl, xm, xr))) (patchOn IdxD xd (patchOn IdxA a baseObs)) =
            patchOn b xb (patchOn c xc (patchOn Lint xl (patchOn Mint xm
              (patchOn Rint xr (patchOn IdxD xd (patchOn IdxA a baseObs)))))) := by
          dsimp only [eAll]
          simp only [Equiv.symm_trans, Equiv.trans_apply, Equiv.prodCongr_symm,
            Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply]
          rw [patchOn_equivSubEq hComp_Z, patchOn_union hd_top, patchOn_union hd_bc,
            patchOn_union hd_LMR, patchOn_union hd_MR]
        congr 1; congr 1
        · apply hL_dep; intro w hw; rw [hoFull]
          have hwNotMR : w ∉ M ∧ w ∉ R := by
            rcases Finset.mem_union.mp hw with hw1 | hwS
            · rcases Finset.mem_union.mp hw1 with hw2 | hwLint
              · rcases Finset.mem_union.mp hw2 with hwA | hwb
                · exact ⟨Finset.disjoint_left.mp hRestW_disj_M (hIdxA_sub_RestW hwA),
                    fun h => by
                      rcases Finset.mem_union.mp hwA with ha | hv
                      · exact Finset.disjoint_left.mp hWR (Finset.mem_sdiff.mp (haL_sub_WS ha)).1 h
                      · exact Finset.disjoint_left.mp hLR (hvL_sub_L hv) h⟩
                · exact ⟨Finset.disjoint_left.mp hLM (hb_sub_L hwb), Finset.disjoint_left.mp hLR (hb_sub_L hwb)⟩
              · exact ⟨Finset.disjoint_left.mp hLM (hLint_sub_L hwLint), Finset.disjoint_left.mp hLR (hLint_sub_L hwLint)⟩
            · rcases Finset.mem_union.mp hwS with hwS' | hwNotPT
              · exact ⟨Finset.disjoint_left.mp hWM (hS_sub hwS'), Finset.disjoint_left.mp hWR (hS_sub hwS')⟩
              · exact ⟨fun h => (Finset.mem_sdiff.mp hwNotPT).2 (hM_sub h), fun h => (Finset.mem_sdiff.mp hwNotPT).2 (hR_sub h)⟩
          have hwNotIdxD : w ∉ IdxD := by
            rcases Finset.mem_union.mp hw with hw1 | hwS
            · rcases Finset.mem_union.mp hw1 with hw2 | hwLint
              · rcases Finset.mem_union.mp hw2 with hwA | hwb
                · exact Finset.disjoint_left.mp hIdxA_disj_IdxD hwA
                · exact fun h => Finset.disjoint_left.mp hRestW_disj_b (hIdxD_sub_RestW h) hwb
              · exact fun h => Finset.disjoint_left.mp hRestW_disj_Lint (hIdxD_sub_RestW h) hwLint
            · exact fun h => Finset.disjoint_left.mp hRestW_disj_Sfix (hIdxD_sub_RestW h) hwS
          have hwNotc : w ∉ c := fun h => hwNotMR.1 (hc_sub_M h)
          have hwNotMint : w ∉ Mint := fun h => hwNotMR.1 (hMint_sub_M h)
          have hwNotRint : w ∉ Rint := fun h => hwNotMR.2 (hRint_sub_R h)
          by_cases hwb : w ∈ b
          · have hwNotLint : w ∉ Lint := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hwb)
            simp [patchOn, hwb, hwNotLint]
          · by_cases hwL : w ∈ Lint
            · simp [patchOn, hwb, hwL, hwNotc]
            · simp [patchOn, hwb, hwL, hwNotc, hwNotMint, hwNotRint, hwNotIdxD]
        · apply hM_dep; intro w hw; rw [hoFull]
          have hwNotLint : w ∉ Lint := by
            rcases Finset.mem_union.mp hw with hw1 | hwS
            · rcases Finset.mem_union.mp hw1 with hw2 | hwMint
              · rcases Finset.mem_union.mp hw2 with hwb | hwc
                · exact fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hwb)
                · exact fun h => Finset.disjoint_left.mp hLM (hLint_sub_L h) (hc_sub_M hwc)
              · exact fun h => Finset.disjoint_left.mp hLM (hLint_sub_L h) (hMint_sub_M hwMint)
            · rcases Finset.mem_union.mp hwS with hwS' | hwNotPT
              · exact fun h => Finset.disjoint_left.mp hWL (hS_sub hwS') (hLint_sub_L h)
              · exact fun h => (Finset.mem_sdiff.mp hwNotPT).2 (hL_sub (hLint_sub_L h))
          have hwNotRint : w ∉ Rint := by
            rcases Finset.mem_union.mp hw with hw1 | hwS
            · rcases Finset.mem_union.mp hw1 with hw2 | hwMint
              · rcases Finset.mem_union.mp hw2 with hwb | hwc
                · exact fun h => Finset.disjoint_left.mp hLR (hb_sub_L hwb) (hRint_sub_R h)
                · exact fun h => Finset.disjoint_left.mp hMR (hc_sub_M hwc) (hRint_sub_R h)
              · exact fun h => Finset.disjoint_left.mp hMR (hMint_sub_M hwMint) (hRint_sub_R h)
            · rcases Finset.mem_union.mp hwS with hwS' | hwNotPT
              · exact fun h => Finset.disjoint_left.mp hWR (hS_sub hwS') (hRint_sub_R h)
              · exact fun h => (Finset.mem_sdiff.mp hwNotPT).2 (hR_sub (hRint_sub_R h))
          have hwNotRestW : w ∉ RestW := by
            rcases Finset.mem_union.mp hw with hw1 | hwS
            · rcases Finset.mem_union.mp hw1 with hw2 | hwMint
              · rcases Finset.mem_union.mp hw2 with hwb | hwc
                · exact Finset.disjoint_right.mp hRestW_disj_b hwb
                · exact Finset.disjoint_right.mp hRestW_disj_M (hc_sub_M hwc)
              · exact Finset.disjoint_right.mp hRestW_disj_M (hMint_sub_M hwMint)
            · exact Finset.disjoint_right.mp hRestW_disj_Sfix hwS
          have hwNotIdxD : w ∉ IdxD := fun h => hwNotRestW (hIdxD_sub_RestW h)
          have hwNotIdxA : w ∉ IdxA := fun h => hwNotRestW (hIdxA_sub_RestW h)
          by_cases hwb : w ∈ b
          · have hwNotM : w ∉ M := Finset.disjoint_left.mp hLM (hb_sub_L hwb)
            have hwNotMint : w ∉ Mint := fun h => hwNotM (hMint_sub_M h)
            have hwNotc : w ∉ c := fun h => hwNotM (hc_sub_M h)
            simp [patchOn, hwb, hwNotMint, hwNotc]
          · by_cases hwc : w ∈ c
            · have hwNotMint : w ∉ Mint := fun h => (Finset.mem_sdiff.mp h).2 hwc
              simp [patchOn, hwb, hwc, hwNotMint]
            · by_cases hwMint : w ∈ Mint
              · simp [patchOn, hwb, hwc, hwNotLint, hwMint]
              · simp [patchOn, hwb, hwc, hwNotLint, hwMint, hwNotRint, hwNotIdxD, hwNotIdxA]
        · apply hR_dep; intro w hw; rw [hoFull]
          have hwNotL : w ∉ L := by
            rcases Finset.mem_union.mp hw with hw1 | hwS
            · rcases Finset.mem_union.mp hw1 with hw2 | hwRint
              · rcases Finset.mem_union.mp hw2 with hwc | hwD
                · exact Finset.disjoint_right.mp hLM (hc_sub_M hwc)
                · rcases Finset.mem_union.mp hwD with ha | hv
                  · exact Finset.disjoint_left.mp hWL (Finset.mem_sdiff.mp (haR_sub_WS ha)).1
                  · exact Finset.disjoint_right.mp hLR (hvR_sub_R hv)
              · exact Finset.disjoint_right.mp hLR (hRint_sub_R hwRint)
            · rcases Finset.mem_union.mp hwS with hwS' | hwNotPT
              · exact Finset.disjoint_left.mp hWL (hS_sub hwS')
              · exact fun h => (Finset.mem_sdiff.mp hwNotPT).2 (hL_sub h)
          have hwNotMint : w ∉ Mint := by
            rcases Finset.mem_union.mp hw with hw1 | hwS
            · rcases Finset.mem_union.mp hw1 with hw2 | hwRint
              · rcases Finset.mem_union.mp hw2 with hwc | hwD
                · exact fun h => (Finset.mem_sdiff.mp h).2 hwc
                · exact fun h => Finset.disjoint_left.mp hRestW_disj_M (hIdxD_sub_RestW hwD) (hMint_sub_M h)
              · exact fun h => Finset.disjoint_left.mp hMR (hMint_sub_M h) (hRint_sub_R hwRint)
            · rcases Finset.mem_union.mp hwS with hwS' | hwNotPT
              · exact fun h => Finset.disjoint_left.mp hWM (hS_sub hwS') (hMint_sub_M h)
              · exact fun h => (Finset.mem_sdiff.mp hwNotPT).2 (hM_sub (hMint_sub_M h))
          have hwNotIdxA : w ∉ IdxA := by
            rcases Finset.mem_union.mp hw with hw1 | hwS
            · rcases Finset.mem_union.mp hw1 with hw2 | hwRint
              · rcases Finset.mem_union.mp hw2 with hwc | hwD
                · exact fun h => Finset.disjoint_left.mp hRestW_disj_M (hIdxA_sub_RestW h) (hc_sub_M hwc)
                · exact Finset.disjoint_right.mp hIdxA_disj_IdxD hwD
              · exact fun h => Finset.disjoint_left.mp hRestW_disj_Rint (hIdxA_sub_RestW h) hwRint
            · exact fun h => Finset.disjoint_left.mp hRestW_disj_Sfix (hIdxA_sub_RestW h) hwS
          have hwNotb : w ∉ b := fun h => hwNotL (hb_sub_L h)
          have hwNotLint : w ∉ Lint := fun h => hwNotL (hLint_sub_L h)
          by_cases hwc : w ∈ c
          · have hwNotRint : w ∉ Rint := fun h => Finset.disjoint_left.mp hMR (hc_sub_M hwc) (hRint_sub_R h)
            have hwNotD : w ∉ IdxD := fun h => Finset.disjoint_left.mp hRestW_disj_M (hIdxD_sub_RestW h) (hc_sub_M hwc)
            simp [patchOn, hwNotb, hwc, hwNotRint, hwNotD]
          · by_cases hwRint : w ∈ Rint
            · simp [patchOn, hwNotb, hwc, hwNotLint, hwNotMint, hwRint]
            · by_cases hwD : w ∈ IdxD
              · simp [patchOn, hwNotb, hwc, hwNotLint, hwNotMint, hwRint, hwD]
              · simp [patchOn, hwNotb, hwc, hwNotLint, hwNotMint, hwRint, hwD, hwNotIdxA]
      rw [hrew]
      simp only [Matrix.mul_apply]
      simp only [MB, MC, MD]
      trans (∑ xc : I_C, ∑ xb : I_B,
          (∑ xl : ∀ v : Lint, D.Dom v.val, ∏ v ∈ L, M'.pV v (patchOn Lint xl (patchOn b xb (patchOn IdxA a baseObs))) (fun u => isEmptyElim u)) *
          (∑ xm : ∀ v : Mint, D.Dom v.val, ∏ v ∈ M, M'.pV v (patchOn Mint xm (patchOn c xc (patchOn b xb baseObs))) (fun u => isEmptyElim u)) *
          (∑ xr : ∀ v : Rint, D.Dom v.val, ∏ v ∈ R, M'.pV v (patchOn Rint xr (patchOn IdxD xd (patchOn c xc baseObs))) (fun u => isEmptyElim u)))
      · apply Finset.sum_congr rfl; intro xc _; rw [Finset.sum_mul]
      · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro xb _
        apply Finset.sum_congr rfl; intro xc _
        rw [Finset.sum_mul, Finset.sum_mul]; apply Finset.sum_congr rfl; intro xl _
        have h1 : (∏ v ∈ L, M'.pV v (patchOn Lint xl (patchOn b xb (patchOn IdxA a baseObs))) (fun u => isEmptyElim u)) *
            (∑ xm : ∀ v : Mint, D.Dom v.val, ∏ v ∈ M, M'.pV v (patchOn Mint xm (patchOn c xc (patchOn b xb baseObs))) (fun u => isEmptyElim u)) =
            ∑ xm : ∀ v : Mint, D.Dom v.val,
              (∏ v ∈ L, M'.pV v (patchOn Lint xl (patchOn b xb (patchOn IdxA a baseObs))) (fun u => isEmptyElim u)) *
              (∏ v ∈ M, M'.pV v (patchOn Mint xm (patchOn c xc (patchOn b xb baseObs))) (fun u => isEmptyElim u)) :=
          Finset.mul_sum _ _ _
        rw [h1, Finset.sum_mul]; apply Finset.sum_congr rfl; intro xm _
        rw [Finset.mul_sum]
    have hZ : MB M₁ * MC M₁ * MD M₁ = MB M₂ * MC M₂ * MD M₂ := by
      ext a xd; rw [hZ_eq M₁ a xd, hZ_eq M₂ a xd]; exact heq _ hZ_in _
    -- 4. `hK : (MB M₁)ᵀ * Vmat M₁ * (MD M₁)ᵀ = (MB M₂)ᵀ * Vmat M₂ * (MD M₂)ᵀ`
    have hK_eq : ∀ (M' : CausalModel G D) (xb : I_B) (xc : I_C),
        ((MB M')ᵀ * Vmat M' * (MD M')ᵀ) xb xc =
        M'.QXY (X_T ∪ b ∪ S) ((Finset.univ \ P_T) ∪ M) (patchOn c xc (patchOn b xb baseObs)) := by
      intro M' xb xc
      -- Expand LHS first!
      have hLHS : ((MB M')ᵀ * Vmat M' * (MD M')ᵀ) xb xc =
          ∑ rw : ∀ v : RestW, D.Dom v.val,
            if AgreeOn U_T (patchOn RestW rw baseObs) obs then
              (∏ w ∈ W, M'.pV w (patchOn RestW rw baseObs) (fun u => isEmptyElim u)) *
              MB M' (aOf rw) xb * MD M' xc (dOf rw)
            else 0 := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        simp only [Vmat]
        trans (∑ xd : I_D, ∑ a : I_A, ∑ rw : ∀ v : RestW, D.Dom v.val,
            (if aOf rw = a ∧ dOf rw = xd ∧ AgreeOn U_T (patchOn RestW rw baseObs) obs then (1 : ℝ) else 0) *
            (∏ w ∈ W, M'.pV w (patchOn RestW rw baseObs) (fun u => isEmptyElim u)) *
            MB M' a xb * MD M' xc xd)
        · apply Finset.sum_congr rfl; intro xd _; rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro a _
          have hdist : ∀ (c1 c2 : ℝ) (g : (∀ v : RestW, D.Dom v.val) → ℝ),
              c1 * (∑ rw, g rw) * c2 = ∑ rw, g rw * c1 * c2 := by
            intro c1 c2 g; rw [Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro rw _; ring
          exact hdist (MB M' a xb) (MD M' xc xd) _
        · rw [Finset.sum_comm]
          -- Swap `∑ rw` outside `∑ xd` and `∑ a`!
          have hswap : ∀ (f : I_D → I_A → (∀ v : RestW, D.Dom v.val) → ℝ),
              (∑ a : I_A, ∑ xd : I_D, ∑ rw : ∀ v : RestW, D.Dom v.val, f xd a rw) =
              ∑ rw : ∀ v : RestW, D.Dom v.val, ∑ a : I_A, ∑ xd : I_D, f xd a rw := by
            intro f
            trans (∑ a : I_A, ∑ rw : ∀ v : RestW, D.Dom v.val, ∑ xd : I_D, f xd a rw)
            · apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_comm]
            · rw [Finset.sum_comm]
          rw [hswap]
          apply Finset.sum_congr rfl; intro rw _
          rw [Finset.sum_eq_single (aOf rw)]
          · rw [Finset.sum_eq_single (dOf rw)]
            · by_cases hag : AgreeOn U_T (patchOn RestW rw baseObs) obs <;> simp [hag]
            · intro xd _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro a _ hne; exact Finset.sum_eq_zero (fun xd _ => by simp [hne.symm])
          · intro h; exact absurd (Finset.mem_univ _) h
      rw [hLHS]
      -- Now evaluate RHS via `splitSub` on `P_K`!
      set oBC := patchOn c xc (patchOn b xb baseObs)
      have hPK : Finset.univ \ ((Finset.univ \ P_T) ∪ M) = L ∪ R ∪ W := by
        ext v; simp only [W, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or, not_not]
        constructor
        · rintro ⟨hvPT, hvNotM⟩
          by_cases hvL : v ∈ L
          · exact Or.inl (Or.inl hvL)
          · by_cases hvR : v ∈ R
            · exact Or.inl (Or.inr hvR)
            · exact Or.inr ⟨hvPT, by simp [hvL, hvNotM, hvR]⟩
        · rintro ((hvL | hvR) | ⟨hvPT, hnot⟩)
          · exact ⟨hL_sub hvL, Finset.disjoint_left.mp hLM hvL⟩
          · exact ⟨hR_sub hvR, Finset.disjoint_right.mp hMR hvR⟩
          · exact ⟨hvPT, hnot.1.2⟩
      have hUK : (X_T ∪ b ∪ S) ∪ ((Finset.univ \ P_T) ∪ M) = U_T ∪ S_fix ∪ b ∪ M := by
        ext v; simp only [U_T, S_fix, Finset.mem_union]; tauto
      have hRest_part : Finset.univ \ (S_fix ∪ b ∪ M) = RestW ∪ (Lint ∪ Rint) := by
        ext v; simp only [RestW, Lint, Rint, W, S_fix, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_union, not_or, not_not]
        constructor
        · rintro ⟨⟨⟨hvNotS, hvPT⟩, hvNotb⟩, hvNotM⟩
          by_cases hvL : v ∈ L
          · by_cases hvvL : v ∈ vL
            · exact Or.inl (Or.inl (Or.inr hvvL))
            · exact Or.inr (Or.inl ⟨hvL, by simp [hvNotb, hvvL]⟩)
          · by_cases hvR : v ∈ R
            · by_cases hvvR : v ∈ vR
              · exact Or.inl (Or.inr hvvR)
              · exact Or.inr (Or.inr ⟨hvR, hvvR⟩)
            · exact Or.inl (Or.inl (Or.inl ⟨⟨hvPT, by simp [hvL, hvNotM, hvR]⟩, hvNotS⟩))
        · rintro (((⟨⟨hvPT, hnot⟩, hvNotS⟩ | hvvL) | hvvR) | (⟨hvL, hnot⟩ | ⟨hvR, hvvR⟩))
          · exact ⟨⟨⟨hvNotS, hvPT⟩, fun h => hnot.1.1 (hb_sub_L h)⟩, hnot.1.2⟩
          · exact ⟨⟨⟨fun h => Finset.disjoint_left.mp hWL (hS_sub h) (hvL_sub_L hvvL), hL_sub (hvL_sub_L hvvL)⟩,
              Finset.disjoint_right.mp hb_disj_vL hvvL⟩, Finset.disjoint_left.mp hLM (hvL_sub_L hvvL)⟩
          · exact ⟨⟨⟨fun h => Finset.disjoint_left.mp hWR (hS_sub h) (hvR_sub_R hvvR), hR_sub (hvR_sub_R hvvR)⟩,
              fun h => Finset.disjoint_left.mp hLR (hb_sub_L h) (hvR_sub_R hvvR)⟩, Finset.disjoint_right.mp hMR (hvR_sub_R hvvR)⟩
          · exact ⟨⟨⟨fun h => Finset.disjoint_left.mp hWL (hS_sub h) hvL, hL_sub hvL⟩,
              hnot.1⟩, Finset.disjoint_left.mp hLM hvL⟩
          · exact ⟨⟨⟨fun h => Finset.disjoint_left.mp hWR (hS_sub h) hvR, hR_sub hvR⟩,
              fun h => Finset.disjoint_left.mp hLR (hb_sub_L h) hvR⟩, Finset.disjoint_right.mp hMR hvR⟩
      -- Split `QXY` over `S_fix ∪ b ∪ M` (fixed to `oBC`!) vs `RestW ⊔ Lint ⊔ Rint`!
      set FixK := S_fix ∪ b ∪ M
      set FreeK := Finset.univ \ FixK
      have hd_LRint : Disjoint Lint Rint := hLR.mono hLint_sub_L hRint_sub_R
      have hd_WLR : Disjoint RestW (Lint ∪ Rint) := Finset.disjoint_union_right.mpr ⟨hRestW_disj_Lint, hRestW_disj_Rint⟩
      let eFree := ((equivSubEq D hRest_part).trans (splitDisjUnion hd_WLR)).trans
        (Equiv.prodCongr (Equiv.refl _) (splitDisjUnion hd_LRint))
      unfold CausalModel.QXY
      rw [hPK, hUK, Finset.sum_filter, ← Equiv.sum_comp (splitSub FreeK).symm, Fintype.sum_prod_type_right]
      let oFix0 : ∀ v : (Finset.univ \ FreeK : Finset V), D.Dom v.val := fun v => oBC v.val
      have hFree_iff : ∀ w, w ∉ FreeK ↔ w ∈ FixK := fun w => by simp [FreeK]
      rw [Finset.sum_eq_single oFix0]
      · rw [← Equiv.sum_comp eFree.symm, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro rw _
        rw [Fintype.sum_prod_type]
        have hstep : ∀ (xl : ∀ v : Lint, D.Dom v.val) (xr : ∀ v : Rint, D.Dom v.val),
            (if AgreeOn (U_T ∪ FixK) ((splitSub FreeK).symm (eFree.symm (rw, xl, xr), oFix0)) oBC then
              M'.Q (L ∪ R ∪ W) ((splitSub FreeK).symm (eFree.symm (rw, xl, xr), oFix0))
             else 0) =
            if AgreeOn U_T (patchOn RestW rw baseObs) obs then
              (∏ w ∈ W, M'.pV w (patchOn RestW rw baseObs) (fun u => isEmptyElim u)) *
              (∏ v ∈ L, M'.pV v (patchOn Lint xl (patchOn b xb (patchOn IdxA (aOf rw) baseObs))) (fun u => isEmptyElim u)) *
              (∏ v ∈ R, M'.pV v (patchOn Rint xr (patchOn IdxD (dOf rw) (patchOn c xc baseObs))) (fun u => isEmptyElim u))
            else 0 := by
          intro xl xr
          let oK := (splitSub FreeK).symm (eFree.symm (rw, xl, xr), oFix0)
          have hoK : oK = patchOn RestW rw (patchOn Lint xl (patchOn Rint xr oBC)) := by
            have h1 : oK = patchOn FreeK (eFree.symm (rw, xl, xr)) oBC := by
              funext w; by_cases hw : w ∈ FreeK <;> simp [oK, splitSub, patchOn, oFix0, hw]
            rw [h1]
            dsimp only [eFree]
            simp only [Equiv.symm_trans, Equiv.trans_apply, Equiv.prodCongr_symm,
              Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply]
            rw [patchOn_equivSubEq hRest_part, patchOn_union hd_WLR, patchOn_union hd_LRint]
          have hAg_iff : AgreeOn (U_T ∪ FixK) oK oBC ↔ AgreeOn U_T (patchOn RestW rw baseObs) obs := by
            have hoBC_UT : ∀ w ∈ U_T, oBC w = obs w := by
              intro w hw
              have hwNotc : w ∉ c := by
                rcases Finset.mem_union.mp hw with hwX | hwNotPT
                · exact fun h => Finset.disjoint_left.mp hM_notX (hc_sub_M h) hwX
                · exact fun h => (Finset.mem_sdiff.mp hwNotPT).2 (hM_sub (hc_sub_M h))
              have hwNotb : w ∉ b := by
                rcases Finset.mem_union.mp hw with hwX | hwNotPT
                · exact fun h => Finset.disjoint_left.mp hb_disj_vL h
                    (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hb_sub_L h, hwX⟩))
                · exact fun h => (Finset.mem_sdiff.mp hwNotPT).2 (hL_sub (hb_sub_L h))
              have hwNotS : w ∉ S \ U_T := fun h => (Finset.mem_sdiff.mp h).2 hw
              simp [oBC, baseObs, patchOn, hwNotc, hwNotb, hwNotS]
            have hUT_notLRint : ∀ w ∈ U_T, w ∉ Lint ∧ w ∉ Rint := by
              intro w hw; rcases Finset.mem_union.mp hw with hwX | hwNotPT
              · exact ⟨fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _
                  (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hLint_sub_L h, hwX⟩))),
                  fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _
                    (Finset.mem_inter.mpr ⟨hRint_sub_R h, hwX⟩))⟩
              · exact ⟨fun h => (Finset.mem_sdiff.mp hwNotPT).2 (hL_sub (hLint_sub_L h)),
                  fun h => (Finset.mem_sdiff.mp hwNotPT).2 (hR_sub (hRint_sub_R h))⟩
            constructor
            · intro h w hw
              have h1 := h w (Finset.mem_union_left _ hw)
              rw [hoK, hoBC_UT w hw] at h1
              by_cases hwR : w ∈ RestW
              · simpa [patchOn, hwR] using h1
              · have hwNotS : w ∉ S \ U_T := fun hs => (Finset.mem_sdiff.mp hs).2 hw
                simp [baseObs, patchOn, hwR, hwNotS]
            · intro h w hw
              rcases Finset.mem_union.mp hw with hwU | hwF
              · rw [hoK, hoBC_UT w hwU]
                have hnot := hUT_notLRint w hwU
                by_cases hwR : w ∈ RestW
                · have := h w hwU; simpa [patchOn, hwR] using this
                · simp [patchOn, hwR, hnot.1, hnot.2, hoBC_UT w hwU]
              · have hwNotFree : w ∉ FreeK := (hFree_iff w).mpr hwF
                simp [oK, splitSub, oFix0, hwNotFree]
          change (if AgreeOn (U_T ∪ FixK) oK oBC then M'.Q (L ∪ R ∪ W) oK else 0) = _
          simp only [hAg_iff]
          by_cases hag : AgreeOn U_T (patchOn RestW rw baseObs) obs
          · rw [if_pos hag, if_pos hag, markov_Q_eq,
              Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hWL.symm, hWR.symm⟩),
              Finset.prod_union hLR]
            have hW_eq : ∏ w ∈ W, M'.pV w oK (fun u => isEmptyElim u) =
                ∏ w ∈ W, M'.pV w (patchOn RestW rw baseObs) (fun u => isEmptyElim u) := by
              apply hW_dep; intro w hw; rw [hoK]
              by_cases hwR : w ∈ RestW
              · simp [patchOn, hwR]
              · have hwS : w ∈ S_fix := (Finset.mem_union.mp hw).resolve_left hwR
                have hwNotLint : w ∉ Lint := fun h => by
                  rcases Finset.mem_union.mp hwS with hs | hnot
                  · exact Finset.disjoint_left.mp hWL (hS_sub hs) (hLint_sub_L h)
                  · exact (Finset.mem_sdiff.mp hnot).2 (hL_sub (hLint_sub_L h))
                have hwNotRint : w ∉ Rint := fun h => by
                  rcases Finset.mem_union.mp hwS with hs | hnot
                  · exact Finset.disjoint_left.mp hWR (hS_sub hs) (hRint_sub_R h)
                  · exact (Finset.mem_sdiff.mp hnot).2 (hR_sub (hRint_sub_R h))
                have hwNotc : w ∉ c := fun h => by
                  rcases Finset.mem_union.mp hwS with hs | hnot
                  · exact Finset.disjoint_left.mp hWM (hS_sub hs) (hc_sub_M h)
                  · exact (Finset.mem_sdiff.mp hnot).2 (hM_sub (hc_sub_M h))
                have hwNotb : w ∉ b := fun h => by
                  rcases Finset.mem_union.mp hwS with hs | hnot
                  · exact Finset.disjoint_left.mp hWL (hS_sub hs) (hb_sub_L h)
                  · exact (Finset.mem_sdiff.mp hnot).2 (hL_sub (hb_sub_L h))
                simp [oBC, patchOn, hwR, hwNotLint, hwNotRint, hwNotc, hwNotb]
            have hL_eq : ∏ v ∈ L, M'.pV v oK (fun u => isEmptyElim u) =
                ∏ v ∈ L, M'.pV v (patchOn Lint xl (patchOn b xb (patchOn IdxA (aOf rw) baseObs))) (fun u => isEmptyElim u) := by
              apply hL_dep; intro w hw; rw [hoK]
              have hwNotRint : w ∉ Rint := by
                rcases Finset.mem_union.mp hw with hw1 | hwS
                · rcases Finset.mem_union.mp hw1 with hw2 | hwLint
                  · rcases Finset.mem_union.mp hw2 with hwA | hwb
                    · exact Finset.disjoint_left.mp hRestW_disj_Rint (hIdxA_sub_RestW hwA)
                    · exact fun h => Finset.disjoint_left.mp hLR (hb_sub_L hwb) (hRint_sub_R h)
                  · exact fun h => Finset.disjoint_left.mp hLR (hLint_sub_L hwLint) (hRint_sub_R h)
                · rcases Finset.mem_union.mp hwS with hs | hnot
                  · exact fun h => Finset.disjoint_left.mp hWR (hS_sub hs) (hRint_sub_R h)
                  · exact fun h => (Finset.mem_sdiff.mp hnot).2 (hR_sub (hRint_sub_R h))
              have hwNotc : w ∉ c := by
                rcases Finset.mem_union.mp hw with hw1 | hwS
                · rcases Finset.mem_union.mp hw1 with hw2 | hwLint
                  · rcases Finset.mem_union.mp hw2 with hwA | hwb
                    · exact fun h => Finset.disjoint_left.mp hRestW_disj_M (hIdxA_sub_RestW hwA) (hc_sub_M h)
                    · exact fun h => Finset.disjoint_left.mp hLM (hb_sub_L hwb) (hc_sub_M h)
                  · exact fun h => Finset.disjoint_left.mp hLM (hLint_sub_L hwLint) (hc_sub_M h)
                · rcases Finset.mem_union.mp hwS with hs | hnot
                  · exact fun h => Finset.disjoint_left.mp hWM (hS_sub hs) (hc_sub_M h)
                  · exact fun h => (Finset.mem_sdiff.mp hnot).2 (hM_sub (hc_sub_M h))
              by_cases hwA : w ∈ IdxA
              · have hwR : w ∈ RestW := hIdxA_sub_RestW hwA
                have hwNotLint : w ∉ Lint := Finset.disjoint_left.mp hRestW_disj_Lint hwR
                have hwNotb : w ∉ b := Finset.disjoint_left.mp hRestW_disj_b hwR
                simp [patchOn, hwA, hwR, hwNotLint, hwNotb, aOf]
              · have hwNotR : w ∉ RestW := by
                  rcases Finset.mem_union.mp hw with hw1 | hwS
                  · rcases Finset.mem_union.mp hw1 with hw2 | hwLint
                    · rcases Finset.mem_union.mp hw2 with hwA' | hwb
                      · exact absurd hwA' hwA
                      · exact Finset.disjoint_right.mp hRestW_disj_b hwb
                    · exact Finset.disjoint_right.mp hRestW_disj_Lint hwLint
                  · exact Finset.disjoint_right.mp hRestW_disj_Sfix hwS
                by_cases hwLint : w ∈ Lint
                · simp [patchOn, hwNotR, hwLint]
                · by_cases hwb : w ∈ b
                  · simp [oBC, patchOn, hwNotR, hwLint, hwNotRint, hwNotc, hwb]
                  · simp [oBC, patchOn, hwNotR, hwLint, hwNotRint, hwNotc, hwb, hwA]
            have hR_eq : ∏ v ∈ R, M'.pV v oK (fun u => isEmptyElim u) =
                ∏ v ∈ R, M'.pV v (patchOn Rint xr (patchOn IdxD (dOf rw) (patchOn c xc baseObs))) (fun u => isEmptyElim u) := by
              apply hR_dep; intro w hw; rw [hoK]
              have hwNotLint : w ∉ Lint := by
                rcases Finset.mem_union.mp hw with hw1 | hwS
                · rcases Finset.mem_union.mp hw1 with hw2 | hwRint
                  · rcases Finset.mem_union.mp hw2 with hwc | hwD
                    · exact fun h => Finset.disjoint_left.mp hLM (hLint_sub_L h) (hc_sub_M hwc)
                    · exact Finset.disjoint_left.mp hRestW_disj_Lint (hIdxD_sub_RestW hwD)
                  · exact fun h => Finset.disjoint_left.mp hLR (hLint_sub_L h) (hRint_sub_R hwRint)
                · rcases Finset.mem_union.mp hwS with hs | hnot
                  · exact fun h => Finset.disjoint_left.mp hWL (hS_sub hs) (hLint_sub_L h)
                  · exact fun h => (Finset.mem_sdiff.mp hnot).2 (hL_sub (hLint_sub_L h))
              have hwNotb : w ∉ b := by
                rcases Finset.mem_union.mp hw with hw1 | hwS
                · rcases Finset.mem_union.mp hw1 with hw2 | hwRint
                  · rcases Finset.mem_union.mp hw2 with hwc | hwD
                    · exact fun h => Finset.disjoint_left.mp hLM (hb_sub_L h) (hc_sub_M hwc)
                    · exact Finset.disjoint_left.mp hRestW_disj_b (hIdxD_sub_RestW hwD)
                  · exact fun h => Finset.disjoint_left.mp hLR (hb_sub_L h) (hRint_sub_R hwRint)
                · rcases Finset.mem_union.mp hwS with hs | hnot
                  · exact fun h => Finset.disjoint_left.mp hWL (hS_sub hs) (hb_sub_L h)
                  · exact fun h => (Finset.mem_sdiff.mp hnot).2 (hL_sub (hb_sub_L h))
              by_cases hwD : w ∈ IdxD
              · have hwR : w ∈ RestW := hIdxD_sub_RestW hwD
                have hwNotRint : w ∉ Rint := Finset.disjoint_left.mp hRestW_disj_Rint hwR
                simp [patchOn, hwD, hwR, hwNotRint, dOf]
              · have hwNotR : w ∉ RestW := by
                  rcases Finset.mem_union.mp hw with hw1 | hwS
                  · rcases Finset.mem_union.mp hw1 with hw2 | hwRint
                    · rcases Finset.mem_union.mp hw2 with hwc | hwD'
                      · exact Finset.disjoint_right.mp hRestW_disj_M (hc_sub_M hwc)
                      · exact absurd hwD' hwD
                    · exact Finset.disjoint_right.mp hRestW_disj_Rint hwRint
                  · exact Finset.disjoint_right.mp hRestW_disj_Sfix hwS
                by_cases hwRint : w ∈ Rint
                · simp [patchOn, hwNotR, hwNotLint, hwRint]
                · by_cases hwc : w ∈ c
                  · simp [oBC, patchOn, hwNotR, hwNotLint, hwRint, hwD, hwc]
                  · simp [oBC, patchOn, hwNotR, hwNotLint, hwRint, hwD, hwc, hwNotb]
            rw [hW_eq, hL_eq, hR_eq]; ring
          · rw [if_neg hag, if_neg hag]
        have hUX_eq : U_T ∪ S_fix ∪ b ∪ M = U_T ∪ FixK := by
          simp only [FixK, Finset.union_assoc]
        rw [hUX_eq]
        simp_rw [hstep]
        by_cases hag : AgreeOn U_T (patchOn RestW rw baseObs) obs
        · simp only [hag, ↓reduceIte, MB, MD]
          set cW := ∏ w ∈ W, M'.pV w (patchOn RestW rw baseObs) (fun u => isEmptyElim u)
          set fL := fun xl : ∀ v : Lint, D.Dom v.val =>
            ∏ v ∈ L, M'.pV v (patchOn Lint xl (patchOn b xb (patchOn IdxA (aOf rw) baseObs))) (fun u => isEmptyElim u)
          set fR := fun xr : ∀ v : Rint, D.Dom v.val =>
            ∏ v ∈ R, M'.pV v (patchOn Rint xr (patchOn IdxD (dOf rw) (patchOn c xc baseObs))) (fun u => isEmptyElim u)
          calc cW * (∑ xl, fL xl) * (∑ xr, fR xr)
              = (∑ xl, cW * fL xl) * (∑ xr, fR xr) := by rw [Finset.mul_sum Finset.univ fL cW]
            _ = ∑ xl, (cW * fL xl) * (∑ xr, fR xr) := by rw [Finset.sum_mul]
            _ = ∑ xl, ∑ xr, cW * fL xl * fR xr := Finset.sum_congr rfl (fun xl _ => Finset.mul_sum _ _ _)
        · simp [hag]
      · intro oFix _ hne
        apply Finset.sum_eq_zero; intro x _
        have hnot : ¬ AgreeOn (U_T ∪ S_fix ∪ b ∪ M) ((splitSub FreeK).symm (x, oFix)) oBC := by
          intro hag; apply hne; funext ⟨w, hw⟩
          have hwNotF : w ∉ FreeK := (Finset.mem_sdiff.mp hw).2
          have hwFix : w ∈ FixK := (hFree_iff w).mp hwNotF
          have hwIn : w ∈ U_T ∪ S_fix ∪ b ∪ M := by
            rcases Finset.mem_union.mp hwFix with h1 | hM
            · rcases Finset.mem_union.mp h1 with hS | hb
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hS))
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ hb)
            · exact Finset.mem_union_right _ hM
          have := hag w hwIn
          simpa [splitSub, oFix0, hwNotF] using this
        rw [if_neg hnot]
      · intro h; exact absurd (Finset.mem_univ oFix0) h
    have hK : (MB M₁)ᵀ * Vmat M₁ * (MD M₁)ᵀ = (MB M₂)ᵀ * Vmat M₂ * (MD M₂)ᵀ := by
      ext xb xc; rw [hK_eq M₁ xb xc, hK_eq M₂ xb xc]; exact heq _ hK_in _
    -- Apply `mct_trace_eq`!
    have hTr := mct_trace_eq (MB M₁) (MB M₂) (MC M₁) (MC M₂) (MD M₁) (MD M₂) (Vmat M₁) (Vmat M₂) hY hX hZ hK
    -- Show each side of `hslice_eq` equals `((MB M')ᵀ * Vmat M' * (MD M')ᵀ * (MC M')ᵀ).trace`!
    have hslice_tr : ∀ (M' : CausalModel G D),
        (∑ xb : I_B, ∑ xc : I_C, ∑ rw : ∀ v : RestW, D.Dom v.val,
          ∑ xl : ∀ v : Lint, D.Dom v.val, ∑ xm : ∀ v : Mint, D.Dom v.val, ∑ xr : ∀ v : Rint, D.Dom v.val,
            if AgreeOn U_T (patchOn RestW rw baseObs) obs then
              ∏ v ∈ P_T, M'.pV v (patchOn Rint xr (patchOn Mint xm (patchOn Lint xl
                (patchOn RestW rw (patchOn c xc (patchOn b xb baseObs)))))) (fun u => isEmptyElim u)
            else 0) =
        ((MB M')ᵀ * Vmat M' * (MD M')ᵀ * (MC M')ᵀ).trace := by
      intro M'
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      apply Finset.sum_congr rfl; intro xb _
      apply Finset.sum_congr rfl; intro xc _
      -- Expand `((MB M')ᵀ * Vmat M' * (MD M')ᵀ) xb xc * MC M' xb xc`!
      have hK_exp : ((MB M')ᵀ * Vmat M' * (MD M')ᵀ) xb xc =
          ∑ rw : ∀ v : RestW, D.Dom v.val,
            if AgreeOn U_T (patchOn RestW rw baseObs) obs then
              (∏ w ∈ W, M'.pV w (patchOn RestW rw baseObs) (fun u => isEmptyElim u)) *
              MB M' (aOf rw) xb * MD M' xc (dOf rw)
            else 0 := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        simp only [Vmat]
        trans (∑ xd : I_D, ∑ a : I_A, ∑ rw : ∀ v : RestW, D.Dom v.val,
            (if aOf rw = a ∧ dOf rw = xd ∧ AgreeOn U_T (patchOn RestW rw baseObs) obs then (1 : ℝ) else 0) *
            (∏ w ∈ W, M'.pV w (patchOn RestW rw baseObs) (fun u => isEmptyElim u)) *
            MB M' a xb * MD M' xc xd)
        · apply Finset.sum_congr rfl; intro xd _; rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro a _
          have hdist : ∀ (c1 c2 : ℝ) (g : (∀ v : RestW, D.Dom v.val) → ℝ),
              c1 * (∑ rw, g rw) * c2 = ∑ rw, g rw * c1 * c2 := by
            intro c1 c2 g; rw [Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro rw _; ring
          exact hdist (MB M' a xb) (MD M' xc xd) _
        · rw [Finset.sum_comm]
          trans (∑ a : I_A, ∑ rw : ∀ v : RestW, D.Dom v.val, ∑ xd : I_D,
              (if aOf rw = a ∧ dOf rw = xd ∧ AgreeOn U_T (patchOn RestW rw baseObs) obs then (1 : ℝ) else 0) *
              (∏ w ∈ W, M'.pV w (patchOn RestW rw baseObs) (fun u => isEmptyElim u)) *
              MB M' a xb * MD M' xc xd)
          · apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_comm]
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro rw _
            rw [Finset.sum_eq_single (aOf rw)]
            · rw [Finset.sum_eq_single (dOf rw)]
              · by_cases hag : AgreeOn U_T (patchOn RestW rw baseObs) obs <;> simp [hag]
              · intro xd _ hne; simp [hne.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro a _ hne; exact Finset.sum_eq_zero (fun xd _ => by simp [hne.symm])
            · intro h; exact absurd (Finset.mem_univ _) h
      have hK_rw : (∑ j : I_D, (∑ j_1 : I_A, MB M' j_1 xb * Vmat M' j_1 j) * MD M' xc j) =
          ((MB M')ᵀ * Vmat M' * (MD M')ᵀ) xb xc := by
        simp [Matrix.mul_apply, Matrix.transpose_apply]
      rw [hK_rw, hK_exp, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro rw _
      by_cases hag : AgreeOn U_T (patchOn RestW rw baseObs) obs
      · simp only [hag, ↓reduceIte, MB, MC, MD]
        have hmul3 : (∏ w ∈ W, M'.pV w (patchOn RestW rw baseObs) (fun u => isEmptyElim u)) *
            (∑ xl : ∀ v : Lint, D.Dom v.val, ∏ v ∈ L, M'.pV v (patchOn Lint xl (patchOn b xb (patchOn IdxA (aOf rw) baseObs))) (fun u => isEmptyElim u)) *
            (∑ xr : ∀ v : Rint, D.Dom v.val, ∏ v ∈ R, M'.pV v (patchOn Rint xr (patchOn IdxD (dOf rw) (patchOn c xc baseObs))) (fun u => isEmptyElim u)) *
            (∑ xm : ∀ v : Mint, D.Dom v.val, ∏ v ∈ M, M'.pV v (patchOn Mint xm (patchOn c xc (patchOn b xb baseObs))) (fun u => isEmptyElim u)) =
            ∑ xl : ∀ v : Lint, D.Dom v.val, ∑ xm : ∀ v : Mint, D.Dom v.val, ∑ xr : ∀ v : Rint, D.Dom v.val,
              (∏ w ∈ W, M'.pV w (patchOn RestW rw baseObs) (fun u => isEmptyElim u)) *
              (∏ v ∈ L, M'.pV v (patchOn Lint xl (patchOn b xb (patchOn IdxA (aOf rw) baseObs))) (fun u => isEmptyElim u)) *
              (∏ v ∈ R, M'.pV v (patchOn Rint xr (patchOn IdxD (dOf rw) (patchOn c xc baseObs))) (fun u => isEmptyElim u)) *
              (∏ v ∈ M, M'.pV v (patchOn Mint xm (patchOn c xc (patchOn b xb baseObs))) (fun u => isEmptyElim u)) := by
          set cW := ∏ w ∈ W, M'.pV w (patchOn RestW rw baseObs) (fun u => isEmptyElim u)
          set fL := fun xl : ∀ v : Lint, D.Dom v.val =>
            ∏ v ∈ L, M'.pV v (patchOn Lint xl (patchOn b xb (patchOn IdxA (aOf rw) baseObs))) (fun u => isEmptyElim u)
          set fR := fun xr : ∀ v : Rint, D.Dom v.val =>
            ∏ v ∈ R, M'.pV v (patchOn Rint xr (patchOn IdxD (dOf rw) (patchOn c xc baseObs))) (fun u => isEmptyElim u)
          set fM := fun xm : ∀ v : Mint, D.Dom v.val =>
            ∏ v ∈ M, M'.pV v (patchOn Mint xm (patchOn c xc (patchOn b xb baseObs))) (fun u => isEmptyElim u)
          calc cW * (∑ xl, fL xl) * (∑ xr, fR xr) * (∑ xm, fM xm)
              = (∑ xl, cW * fL xl) * (∑ xr, fR xr) * (∑ xm, fM xm) := by rw [Finset.mul_sum Finset.univ fL cW]
            _ = ∑ xl, (cW * fL xl) * (∑ xr, fR xr) * (∑ xm, fM xm) := by rw [Finset.sum_mul, Finset.sum_mul]
            _ = ∑ xl, ∑ xm, ∑ xr, cW * fL xl * fR xr * fM xm := by
                  apply Finset.sum_congr rfl; intro xl _
                  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro xm _
                  rw [Finset.mul_sum, Finset.sum_mul]
        rw [hmul3]
        apply Finset.sum_congr rfl; intro xl _
        apply Finset.sum_congr rfl; intro xm _
        apply Finset.sum_congr rfl; intro xr _
        let oAll := patchOn Rint xr (patchOn Mint xm (patchOn Lint xl
          (patchOn RestW rw (patchOn c xc (patchOn b xb baseObs)))))
        rw [hPT_part M' oAll]
        have hW_e : ∏ w ∈ W, M'.pV w oAll (fun u => isEmptyElim u) =
            ∏ w ∈ W, M'.pV w (patchOn RestW rw baseObs) (fun u => isEmptyElim u) := by
          apply hW_dep; intro w hw; dsimp only [oAll]
          have hwNotRint : w ∉ Rint := by
            rcases Finset.mem_union.mp hw with hR | hS
            · exact Finset.disjoint_left.mp hRestW_disj_Rint hR
            · rcases Finset.mem_union.mp hS with hs | hnot
              · exact fun h => Finset.disjoint_left.mp hWR (hS_sub hs) (hRint_sub_R h)
              · exact fun h => (Finset.mem_sdiff.mp hnot).2 (hR_sub (hRint_sub_R h))
          have hwNotMint : w ∉ Mint := by
            rcases Finset.mem_union.mp hw with hR | hS
            · exact fun h => Finset.disjoint_left.mp hRestW_disj_M hR (hMint_sub_M h)
            · rcases Finset.mem_union.mp hS with hs | hnot
              · exact fun h => Finset.disjoint_left.mp hWM (hS_sub hs) (hMint_sub_M h)
              · exact fun h => (Finset.mem_sdiff.mp hnot).2 (hM_sub (hMint_sub_M h))
          have hwNotLint : w ∉ Lint := by
            rcases Finset.mem_union.mp hw with hR | hS
            · exact Finset.disjoint_left.mp hRestW_disj_Lint hR
            · rcases Finset.mem_union.mp hS with hs | hnot
              · exact fun h => Finset.disjoint_left.mp hWL (hS_sub hs) (hLint_sub_L h)
              · exact fun h => (Finset.mem_sdiff.mp hnot).2 (hL_sub (hLint_sub_L h))
          have hwNotc : w ∉ c := by
            rcases Finset.mem_union.mp hw with hR | hS
            · exact fun h => Finset.disjoint_left.mp hRestW_disj_M hR (hc_sub_M h)
            · rcases Finset.mem_union.mp hS with hs | hnot
              · exact fun h => Finset.disjoint_left.mp hWM (hS_sub hs) (hc_sub_M h)
              · exact fun h => (Finset.mem_sdiff.mp hnot).2 (hM_sub (hc_sub_M h))
          have hwNotb : w ∉ b := by
            rcases Finset.mem_union.mp hw with hR | hS
            · exact Finset.disjoint_left.mp hRestW_disj_b hR
            · rcases Finset.mem_union.mp hS with hs | hnot
              · exact fun h => Finset.disjoint_left.mp hWL (hS_sub hs) (hb_sub_L h)
              · exact fun h => (Finset.mem_sdiff.mp hnot).2 (hL_sub (hb_sub_L h))
          by_cases hR : w ∈ RestW <;> simp [patchOn, hwNotRint, hwNotMint, hwNotLint, hR, hwNotc, hwNotb]
        have hL_e : ∏ v ∈ L, M'.pV v oAll (fun u => isEmptyElim u) =
            ∏ v ∈ L, M'.pV v (patchOn Lint xl (patchOn b xb (patchOn IdxA (aOf rw) baseObs))) (fun u => isEmptyElim u) := by
          apply hL_dep; intro w hw; dsimp only [oAll]
          have hwNotRint : w ∉ Rint := by
            rcases Finset.mem_union.mp hw with hw1 | hwS
            · rcases Finset.mem_union.mp hw1 with hw2 | hwLint
              · rcases Finset.mem_union.mp hw2 with hwA | hwb
                · exact Finset.disjoint_left.mp hRestW_disj_Rint (hIdxA_sub_RestW hwA)
                · exact fun h => Finset.disjoint_left.mp hLR (hb_sub_L hwb) (hRint_sub_R h)
              · exact fun h => Finset.disjoint_left.mp hLR (hLint_sub_L hwLint) (hRint_sub_R h)
            · rcases Finset.mem_union.mp hwS with hs | hnot
              · exact fun h => Finset.disjoint_left.mp hWR (hS_sub hs) (hRint_sub_R h)
              · exact fun h => (Finset.mem_sdiff.mp hnot).2 (hR_sub (hRint_sub_R h))
          have hwNotM : w ∉ M := by
            rcases Finset.mem_union.mp hw with hw1 | hwS
            · rcases Finset.mem_union.mp hw1 with hw2 | hwLint
              · rcases Finset.mem_union.mp hw2 with hwA | hwb
                · exact Finset.disjoint_left.mp hRestW_disj_M (hIdxA_sub_RestW hwA)
                · exact Finset.disjoint_left.mp hLM (hb_sub_L hwb)
              · exact Finset.disjoint_left.mp hLM (hLint_sub_L hwLint)
            · rcases Finset.mem_union.mp hwS with hs | hnot
              · exact Finset.disjoint_left.mp hWM (hS_sub hs)
              · exact fun h => (Finset.mem_sdiff.mp hnot).2 (hM_sub h)
          have hwNotMint : w ∉ Mint := fun h => hwNotM (hMint_sub_M h)
          have hwNotc : w ∉ c := fun h => hwNotM (hc_sub_M h)
          by_cases hwL : w ∈ Lint
          · simp [patchOn, hwNotRint, hwNotMint, hwL]
          · by_cases hwA : w ∈ IdxA
            · have hwR : w ∈ RestW := hIdxA_sub_RestW hwA
              have hwb : w ∉ b := Finset.disjoint_left.mp hRestW_disj_b hwR
              simp [patchOn, hwNotRint, hwNotMint, hwL, hwR, hwb, hwA, aOf]
            · have hwNotR : w ∉ RestW := by
                rcases Finset.mem_union.mp hw with hw1 | hwS
                · rcases Finset.mem_union.mp hw1 with hw2 | hwLint
                  · rcases Finset.mem_union.mp hw2 with hwA' | hwb
                    · exact absurd hwA' hwA
                    · exact Finset.disjoint_right.mp hRestW_disj_b hwb
                  · exact Finset.disjoint_right.mp hRestW_disj_Lint hwLint
                · exact Finset.disjoint_right.mp hRestW_disj_Sfix hwS
              simp [patchOn, hwNotRint, hwNotMint, hwL, hwNotR, hwNotc, hwA]
        have hM_e : ∏ v ∈ M, M'.pV v oAll (fun u => isEmptyElim u) =
            ∏ v ∈ M, M'.pV v (patchOn Mint xm (patchOn c xc (patchOn b xb baseObs))) (fun u => isEmptyElim u) := by
          apply hM_dep; intro w hw; dsimp only [oAll]
          have hwNotRint : w ∉ Rint := by
            rcases Finset.mem_union.mp hw with hw1 | hwS
            · rcases Finset.mem_union.mp hw1 with hw2 | hwMint
              · rcases Finset.mem_union.mp hw2 with hwb | hwc
                · exact fun h => Finset.disjoint_left.mp hLR (hb_sub_L hwb) (hRint_sub_R h)
                · exact fun h => Finset.disjoint_left.mp hMR (hc_sub_M hwc) (hRint_sub_R h)
              · exact fun h => Finset.disjoint_left.mp hMR (hMint_sub_M hwMint) (hRint_sub_R h)
            · rcases Finset.mem_union.mp hwS with hs | hnot
              · exact fun h => Finset.disjoint_left.mp hWR (hS_sub hs) (hRint_sub_R h)
              · exact fun h => (Finset.mem_sdiff.mp hnot).2 (hR_sub (hRint_sub_R h))
          have hwNotLint : w ∉ Lint := by
            rcases Finset.mem_union.mp hw with hw1 | hwS
            · rcases Finset.mem_union.mp hw1 with hw2 | hwMint
              · rcases Finset.mem_union.mp hw2 with hwb | hwc
                · exact fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hwb)
                · exact fun h => Finset.disjoint_left.mp hLM (hLint_sub_L h) (hc_sub_M hwc)
              · exact fun h => Finset.disjoint_left.mp hLM (hLint_sub_L h) (hMint_sub_M hwMint)
            · rcases Finset.mem_union.mp hwS with hs | hnot
              · exact fun h => Finset.disjoint_left.mp hWL (hS_sub hs) (hLint_sub_L h)
              · exact fun h => (Finset.mem_sdiff.mp hnot).2 (hL_sub (hLint_sub_L h))
          have hwNotRestW : w ∉ RestW := by
            rcases Finset.mem_union.mp hw with hw1 | hwS
            · rcases Finset.mem_union.mp hw1 with hw2 | hwMint
              · rcases Finset.mem_union.mp hw2 with hwb | hwc
                · exact Finset.disjoint_right.mp hRestW_disj_b hwb
                · exact Finset.disjoint_right.mp hRestW_disj_M (hc_sub_M hwc)
              · exact Finset.disjoint_right.mp hRestW_disj_M (hMint_sub_M hwMint)
            · exact Finset.disjoint_right.mp hRestW_disj_Sfix hwS
          simp [patchOn, hwNotRint, hwNotLint, hwNotRestW]
        have hR_e : ∏ v ∈ R, M'.pV v oAll (fun u => isEmptyElim u) =
            ∏ v ∈ R, M'.pV v (patchOn Rint xr (patchOn IdxD (dOf rw) (patchOn c xc baseObs))) (fun u => isEmptyElim u) := by
          apply hR_dep; intro w hw; dsimp only [oAll]
          have hwNotLint : w ∉ Lint := by
            rcases Finset.mem_union.mp hw with hw1 | hwS
            · rcases Finset.mem_union.mp hw1 with hw2 | hwRint
              · rcases Finset.mem_union.mp hw2 with hwc | hwD
                · exact fun h => Finset.disjoint_left.mp hLM (hLint_sub_L h) (hc_sub_M hwc)
                · exact Finset.disjoint_left.mp hRestW_disj_Lint (hIdxD_sub_RestW hwD)
              · exact fun h => Finset.disjoint_left.mp hLR (hLint_sub_L h) (hRint_sub_R hwRint)
            · rcases Finset.mem_union.mp hwS with hs | hnot
              · exact fun h => Finset.disjoint_left.mp hWL (hS_sub hs) (hLint_sub_L h)
              · exact fun h => (Finset.mem_sdiff.mp hnot).2 (hL_sub (hLint_sub_L h))
          have hwNotMint : w ∉ Mint := by
            rcases Finset.mem_union.mp hw with hw1 | hwS
            · rcases Finset.mem_union.mp hw1 with hw2 | hwRint
              · rcases Finset.mem_union.mp hw2 with hwc | hwD
                · exact fun h => (Finset.mem_sdiff.mp h).2 hwc
                · exact fun h => Finset.disjoint_left.mp hRestW_disj_M (hIdxD_sub_RestW hwD) (hMint_sub_M h)
              · exact fun h => Finset.disjoint_left.mp hMR (hMint_sub_M h) (hRint_sub_R hwRint)
            · rcases Finset.mem_union.mp hwS with hs | hnot
              · exact fun h => Finset.disjoint_left.mp hWM (hS_sub hs) (hMint_sub_M h)
              · exact fun h => (Finset.mem_sdiff.mp hnot).2 (hM_sub (hMint_sub_M h))
          have hwNotb : w ∉ b := by
            rcases Finset.mem_union.mp hw with hw1 | hwS
            · rcases Finset.mem_union.mp hw1 with hw2 | hwRint
              · rcases Finset.mem_union.mp hw2 with hwc | hwD
                · exact fun h => Finset.disjoint_left.mp hLM (hb_sub_L h) (hc_sub_M hwc)
                · exact fun h => Finset.disjoint_left.mp hRestW_disj_b (hIdxD_sub_RestW hwD) h
              · exact fun h => Finset.disjoint_left.mp hLR (hb_sub_L h) (hRint_sub_R hwRint)
            · rcases Finset.mem_union.mp hwS with hs | hnot
              · exact fun h => Finset.disjoint_left.mp hWL (hS_sub hs) (hb_sub_L h)
              · exact fun h => (Finset.mem_sdiff.mp hnot).2 (hL_sub (hb_sub_L h))
          by_cases hwRint : w ∈ Rint
          · simp [patchOn, hwRint]
          · by_cases hwD : w ∈ IdxD
            · have hwR : w ∈ RestW := hIdxD_sub_RestW hwD
              simp [patchOn, hwRint, hwNotMint, hwNotLint, hwR, hwD, dOf]
            · have hwNotR : w ∉ RestW := by
                rcases Finset.mem_union.mp hw with hw1 | hwS
                · rcases Finset.mem_union.mp hw1 with hw2 | hwRint'
                  · rcases Finset.mem_union.mp hw2 with hwc | hwD'
                    · exact Finset.disjoint_right.mp hRestW_disj_M (hc_sub_M hwc)
                    · exact absurd hwD' hwD
                  · exact Finset.disjoint_right.mp hRestW_disj_Rint hwRint'
                · exact Finset.disjoint_right.mp hRestW_disj_Sfix hwS
              simp [patchOn, hwRint, hwNotMint, hwNotLint, hwNotR, hwD, hwNotb]
        rw [hW_e, hL_e, hM_e, hR_e]; ring
      · simp [hag]
    rw [hslice_tr M₁, hslice_tr M₂, hTr]
  -- Finally, sum `hslice_eq` over `oS : ∀ s : (S \ U_T : Finset V), D.Dom s.val` to get `QXY X_T (univ \ P_T) obs`!
  have hT_decomp : ∀ (M' : CausalModel G D),
      M'.QXY X_T (Finset.univ \ P_T) obs =
      ∑ oS : ∀ s : (S \ U_T : Finset V), D.Dom s.val,
        ∑ xb : ∀ v : b, D.Dom v.val, ∑ xc : ∀ v : c, D.Dom v.val,
        ∑ rw : ∀ v : RestW, D.Dom v.val, ∑ xl : ∀ v : Lint, D.Dom v.val,
        ∑ xm : ∀ v : Mint, D.Dom v.val, ∑ xr : ∀ v : Rint, D.Dom v.val,
          if AgreeOn U_T (patchOn RestW rw (patchOn (S \ U_T) oS obs)) obs then
            ∏ v ∈ P_T, M'.pV v (patchOn Rint xr (patchOn Mint xm (patchOn Lint xl
              (patchOn RestW rw (patchOn c xc (patchOn b xb (patchOn (S \ U_T) oS obs))))))) (fun u => isEmptyElim u)
          else 0 := by
    intro M'
    -- Split `ObsAssign D` along `FreeT := (S \ U_T) ∪ (b ∪ (c ∪ (RestW ∪ (Lint ∪ (Mint ∪ Rint)))))`!
    set FreeT := (S \ U_T) ∪ (b ∪ (c ∪ (RestW ∪ (Lint ∪ (Mint ∪ Rint)))))
    have hFreeT_compl : Finset.univ \ FreeT = (S ∩ U_T) ∪ (Finset.univ \ P_T) := by
      ext v; simp only [FreeT, RestW, Lint, Mint, Rint, W, Finset.mem_sdiff, Finset.mem_univ,
        true_and, Finset.mem_union, Finset.mem_inter, not_or, not_and_or, not_not]
      constructor
      · rintro ⟨hSnot, hbnot, hcnot, ⟨⟨hWSnot, hvLnot⟩, hvRnot⟩, hLnot, hMnot, hRnot⟩
        by_cases hvPT : v ∈ P_T
        · left
          by_cases hvS : v ∈ S
          · exact ⟨hvS, hSnot.resolve_left (fun h => h hvS)⟩
          · exfalso
            by_cases hvL : v ∈ L
            · rcases hLnot.resolve_left (fun h => h hvL) with hvb | hvvL
              · exact hbnot hvb
              · exact hvLnot hvvL
            · by_cases hvM : v ∈ M
              · exact hcnot (hMnot.resolve_left (fun h => h hvM))
              · by_cases hvR : v ∈ R
                · exact hvRnot (hRnot.resolve_left (fun h => h hvR))
                · rcases hWSnot with hWnot | hvS'
                  · rcases hWnot with hPTnot | hLMR
                    · exact hPTnot hvPT
                    · rcases hLMR with (h | h) | h
                      · exact hvL h
                      · exact hvM h
                      · exact hvR h
                  · exact hvS hvS'
        · exact Or.inr hvPT
      · rintro (⟨hvS, hvU⟩ | hvNotPT)
        · have hvW : v ∈ W := hS_sub hvS
          have hvNotL : v ∉ L := Finset.disjoint_left.mp hWL hvW
          have hvNotM : v ∉ M := Finset.disjoint_left.mp hWM hvW
          have hvNotR : v ∉ R := Finset.disjoint_left.mp hWR hvW
          exact ⟨Or.inr hvU, fun h => hvNotL (hb_sub_L h), fun h => hvNotM (hc_sub_M h),
            ⟨⟨Or.inr hvS, fun h => hvNotL (hvL_sub_L h)⟩, fun h => hvNotR (hvR_sub_R h)⟩,
            Or.inl hvNotL, Or.inl hvNotM, Or.inl hvNotR⟩
        · exact ⟨Or.inl (fun h => hvNotPT (hW_sub_PT (hS_sub h))),
            fun h => hvNotPT (hL_sub (hb_sub_L h)), fun h => hvNotPT (hM_sub (hc_sub_M h)),
            ⟨⟨Or.inl (Or.inl hvNotPT), fun h => hvNotPT (hL_sub (hvL_sub_L h))⟩,
             fun h => hvNotPT (hR_sub (hvR_sub_R h))⟩,
            Or.inl (fun h => hvNotPT (hL_sub h)), Or.inl (fun h => hvNotPT (hM_sub h)),
            Or.inl (fun h => hvNotPT (hR_sub h))⟩
    have hFixT_sub_UT : Finset.univ \ FreeT ⊆ U_T := by
      rw [hFreeT_compl]
      exact Finset.union_subset Finset.inter_subset_right Finset.subset_union_right
    have hd_MR : Disjoint Mint Rint := hMR.mono hMint_sub_M hRint_sub_R
    have hd_LMR : Disjoint Lint (Mint ∪ Rint) := Finset.disjoint_union_right.mpr
      ⟨hLM.mono hLint_sub_L hMint_sub_M, hLR.mono hLint_sub_L hRint_sub_R⟩
    have hd_W : Disjoint RestW (Lint ∪ (Mint ∪ Rint)) := Finset.disjoint_union_right.mpr
      ⟨hRestW_disj_Lint, Finset.disjoint_union_right.mpr
        ⟨hRestW_disj_M.mono le_rfl hMint_sub_M, hRestW_disj_Rint⟩⟩
    have hd_c : Disjoint c (RestW ∪ (Lint ∪ (Mint ∪ Rint))) := Finset.disjoint_union_right.mpr
      ⟨hRestW_disj_M.symm.mono hc_sub_M le_rfl, Finset.disjoint_union_right.mpr
        ⟨hLM.symm.mono hc_sub_M hLint_sub_L, Finset.disjoint_union_right.mpr
          ⟨Finset.disjoint_left.mpr (fun w hw hwM => (Finset.mem_sdiff.mp hwM).2 hw),
           hMR.mono hc_sub_M hRint_sub_R⟩⟩⟩
    have hd_b : Disjoint b (c ∪ (RestW ∪ (Lint ∪ (Mint ∪ Rint)))) := Finset.disjoint_union_right.mpr
      ⟨hLM.mono hb_sub_L hc_sub_M, Finset.disjoint_union_right.mpr
        ⟨hRestW_disj_b.symm, Finset.disjoint_union_right.mpr
          ⟨Finset.disjoint_left.mpr (fun w hw hwL => (Finset.mem_sdiff.mp hwL).2 (Finset.mem_union_left _ hw)),
           Finset.disjoint_union_right.mpr ⟨hLM.mono hb_sub_L hMint_sub_M, hLR.mono hb_sub_L hRint_sub_R⟩⟩⟩⟩
    have hd_S : Disjoint (S \ U_T) (b ∪ (c ∪ (RestW ∪ (Lint ∪ (Mint ∪ Rint))))) := by
      refine Finset.disjoint_left.mpr (fun w hwS hwR => ?_)
      have hwS' : w ∈ S_fix := Finset.mem_union_left _ (Finset.mem_sdiff.mp hwS).1
      have hwW : w ∈ W := hS_sub (Finset.mem_sdiff.mp hwS).1
      rcases Finset.mem_union.mp hwR with hb | h1
      · exact Finset.disjoint_left.mp hWL hwW (hb_sub_L hb)
      · rcases Finset.mem_union.mp h1 with hc | h2
        · exact Finset.disjoint_left.mp hWM hwW (hc_sub_M hc)
        · rcases Finset.mem_union.mp h2 with hRW | h3
          · exact Finset.disjoint_left.mp hRestW_disj_Sfix hRW hwS'
          · rcases Finset.mem_union.mp h3 with hL | h4
            · exact Finset.disjoint_left.mp hWL hwW (hLint_sub_L hL)
            · rcases Finset.mem_union.mp h4 with hM | hR
              · exact Finset.disjoint_left.mp hWM hwW (hMint_sub_M hM)
              · exact Finset.disjoint_left.mp hWR hwW (hRint_sub_R hR)
    let eFreeT : (∀ v : FreeT, D.Dom v.val) ≃
        ((∀ v : (S \ U_T : Finset V), D.Dom v.val) ×
         (∀ v : b, D.Dom v.val) × (∀ v : c, D.Dom v.val) ×
         (∀ v : RestW, D.Dom v.val) × (∀ v : Lint, D.Dom v.val) ×
         (∀ v : Mint, D.Dom v.val) × (∀ v : Rint, D.Dom v.val)) :=
      (splitDisjUnion hd_S).trans (Equiv.prodCongr (Equiv.refl _)
        ((splitDisjUnion hd_b).trans (Equiv.prodCongr (Equiv.refl _)
          ((splitDisjUnion hd_c).trans (Equiv.prodCongr (Equiv.refl _)
            ((splitDisjUnion hd_W).trans (Equiv.prodCongr (Equiv.refl _)
              ((splitDisjUnion hd_LMR).trans (Equiv.prodCongr (Equiv.refl _)
                (splitDisjUnion hd_MR))))))))))
    unfold CausalModel.QXY
    have hP_T_eq : Finset.univ \ (Finset.univ \ P_T) = P_T := by ext v; simp
    rw [hP_T_eq, Finset.sum_filter, ← Equiv.sum_comp (splitSub FreeT).symm, Fintype.sum_prod_type_right]
    let oFix0 : ∀ v : (Finset.univ \ FreeT : Finset V), D.Dom v.val := fun v => obs v.val
    rw [Finset.sum_eq_single oFix0]
    · rw [← Equiv.sum_comp eFreeT.symm]
      simp only [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro oS _
      apply Finset.sum_congr rfl; intro xb _
      apply Finset.sum_congr rfl; intro xc _
      apply Finset.sum_congr rfl; intro rw _
      apply Finset.sum_congr rfl; intro xl _
      apply Finset.sum_congr rfl; intro xm _
      apply Finset.sum_congr rfl; intro xr _
      let oAll := (splitSub FreeT).symm (eFreeT.symm (oS, xb, xc, rw, xl, xm, xr), oFix0)
      let oPat := patchOn Rint xr (patchOn Mint xm (patchOn Lint xl
        (patchOn RestW rw (patchOn c xc (patchOn b xb (patchOn (S \ U_T) oS obs))))))
      have hoAll_eq : oAll = oPat := by
        have h1 : oAll = patchOn FreeT (eFreeT.symm (oS, xb, xc, rw, xl, xm, xr)) obs := by
          funext w; by_cases hw : w ∈ FreeT <;> simp [oAll, splitSub, patchOn, oFix0, hw]
        rw [h1]
        dsimp only [eFreeT]
        simp only [Equiv.symm_trans, Equiv.trans_apply, Equiv.prodCongr_symm,
          Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply]
        rw [patchOn_union hd_S, patchOn_union hd_b, patchOn_union hd_c, patchOn_union hd_W,
          patchOn_union hd_LMR, patchOn_union hd_MR]
        -- Reorder disjoint patches (all 7 sets are pairwise disjoint!):
        funext w
        have hdisj7 : ∀ (A B : Finset V) (xA : ∀ v : A, D.Dom v.val) (xB : ∀ v : B, D.Dom v.val) o,
            Disjoint A B → patchOn A xA (patchOn B xB o) w = patchOn B xB (patchOn A xA o) w := by
          intro A B xA xB o hAB
          by_cases hA : w ∈ A
          · have hB : w ∉ B := Finset.disjoint_left.mp hAB hA
            simp [patchOn, hA, hB]
          · simp [patchOn, hA]
        -- Direct case split on membership in the 7 disjoint sets!
        by_cases h1 : w ∈ Rint
        · have hNot : w ∉ S \ U_T ∧ w ∉ b ∧ w ∉ c ∧ w ∉ RestW ∧ w ∉ Lint ∧ w ∉ Mint :=
            ⟨fun h => Finset.disjoint_left.mp hWR (hS_sub (Finset.mem_sdiff.mp h).1) (hRint_sub_R h1),
             fun h => Finset.disjoint_left.mp hLR (hb_sub_L h) (hRint_sub_R h1),
             fun h => Finset.disjoint_left.mp hMR (hc_sub_M h) (hRint_sub_R h1),
             Finset.disjoint_right.mp hRestW_disj_Rint h1,
             fun h => Finset.disjoint_left.mp hLR (hLint_sub_L h) (hRint_sub_R h1),
             fun h => Finset.disjoint_left.mp hMR (hMint_sub_M h) (hRint_sub_R h1)⟩
          simp [oPat, patchOn, h1, hNot.1, hNot.2.1, hNot.2.2.1, hNot.2.2.2.1, hNot.2.2.2.2.1, hNot.2.2.2.2.2]
        · by_cases h2 : w ∈ Mint
          · have hNot : w ∉ S \ U_T ∧ w ∉ b ∧ w ∉ c ∧ w ∉ RestW ∧ w ∉ Lint :=
              ⟨fun h => Finset.disjoint_left.mp hWM (hS_sub (Finset.mem_sdiff.mp h).1) (hMint_sub_M h2),
               fun h => Finset.disjoint_left.mp hLM (hb_sub_L h) (hMint_sub_M h2),
               fun h => (Finset.mem_sdiff.mp h2).2 h,
               fun h => Finset.disjoint_left.mp hRestW_disj_M h (hMint_sub_M h2),
               fun h => Finset.disjoint_left.mp hLM (hLint_sub_L h) (hMint_sub_M h2)⟩
            simp [oPat, patchOn, h1, h2, hNot.1, hNot.2.1, hNot.2.2.1, hNot.2.2.2.1, hNot.2.2.2.2]
          · by_cases h3 : w ∈ Lint
            · have hNot : w ∉ S \ U_T ∧ w ∉ b ∧ w ∉ c ∧ w ∉ RestW :=
                ⟨fun h => Finset.disjoint_left.mp hWL (hS_sub (Finset.mem_sdiff.mp h).1) (hLint_sub_L h3),
                 fun h => (Finset.mem_sdiff.mp h3).2 (Finset.mem_union_left _ h),
                 fun h => Finset.disjoint_left.mp hLM (hLint_sub_L h3) (hc_sub_M h),
                 Finset.disjoint_right.mp hRestW_disj_Lint h3⟩
              simp [oPat, patchOn, h1, h2, h3, hNot.1, hNot.2.1, hNot.2.2.1, hNot.2.2.2]
            · by_cases h4 : w ∈ RestW
              · have hNot : w ∉ S \ U_T ∧ w ∉ b ∧ w ∉ c :=
                  ⟨fun h => Finset.disjoint_left.mp hRestW_disj_Sfix h4 (Finset.mem_union_left _ (Finset.mem_sdiff.mp h).1),
                   Finset.disjoint_left.mp hRestW_disj_b h4,
                   fun h => Finset.disjoint_left.mp hRestW_disj_M h4 (hc_sub_M h)⟩
                simp [oPat, patchOn, h1, h2, h3, h4, hNot.1, hNot.2.1, hNot.2.2]
              · by_cases h5 : w ∈ c
                · have hNot : w ∉ S \ U_T ∧ w ∉ b :=
                    ⟨fun h => Finset.disjoint_left.mp hWM (hS_sub (Finset.mem_sdiff.mp h).1) (hc_sub_M h5),
                     fun h => Finset.disjoint_left.mp hLM (hb_sub_L h) (hc_sub_M h5)⟩
                  simp [oPat, patchOn, h1, h2, h3, h4, h5, hNot.1, hNot.2]
                · by_cases h6 : w ∈ b
                  · have hNot : w ∉ S \ U_T :=
                      fun h => Finset.disjoint_left.mp hWL (hS_sub (Finset.mem_sdiff.mp h).1) (hb_sub_L h6)
                    simp [oPat, patchOn, h1, h2, h3, h4, h5, h6, hNot]
                  · simp [oPat, patchOn, h1, h2, h3, h4, h5, h6]
      have hAg_T : AgreeOn U_T oPat obs ↔ AgreeOn U_T (patchOn RestW rw (patchOn (S \ U_T) oS obs)) obs := by
        have hUT_not : ∀ w ∈ U_T, w ∉ Rint ∧ w ∉ Mint ∧ w ∉ Lint ∧ w ∉ c ∧ w ∉ b := by
          intro w hw
          rcases Finset.mem_union.mp hw with hwX | hwNotPT
          · exact ⟨fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hRint_sub_R h, hwX⟩)),
              fun h => Finset.disjoint_left.mp hM_notX (hMint_sub_M h) hwX,
              fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hLint_sub_L h, hwX⟩))),
              fun h => Finset.disjoint_left.mp hM_notX (hc_sub_M h) hwX,
              fun h => Finset.disjoint_left.mp hb_disj_vL h (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hb_sub_L h, hwX⟩))⟩
          · exact ⟨fun h => (Finset.mem_sdiff.mp hwNotPT).2 (hR_sub (hRint_sub_R h)),
              fun h => (Finset.mem_sdiff.mp hwNotPT).2 (hM_sub (hMint_sub_M h)),
              fun h => (Finset.mem_sdiff.mp hwNotPT).2 (hL_sub (hLint_sub_L h)),
              fun h => (Finset.mem_sdiff.mp hwNotPT).2 (hM_sub (hc_sub_M h)),
              fun h => (Finset.mem_sdiff.mp hwNotPT).2 (hL_sub (hb_sub_L h))⟩
        constructor <;> intro h w hw <;> have hn := hUT_not w hw <;>
          simpa [oPat, patchOn, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2] using h w hw
      change (if AgreeOn U_T oAll obs then M'.Q P_T oAll else 0) = _
      rw [hoAll_eq]
      simp only [hAg_T, markov_Q_eq]
      rfl
    · intro oFix _ hne
      apply Finset.sum_eq_zero; intro x _
      have hnot : ¬ AgreeOn U_T ((splitSub FreeT).symm (x, oFix)) obs := by
        intro hag; apply hne; funext ⟨w, hw⟩
        have hwNotF : w ∉ FreeT := (Finset.mem_sdiff.mp hw).2
        have hwU : w ∈ U_T := hFixT_sub_UT hw
        have := hag w hwU
        simpa [splitSub, oFix0, hwNotF] using this
      rw [if_neg hnot]
    · intro h; exact absurd (Finset.mem_univ oFix0) h
  rw [hT_decomp M₁, hT_decomp M₂]
  exact Finset.sum_congr rfl (fun oS _ => hslice_eq oS)

/-! ### Part 2: Second 5-Node All-Models `Gen-MCT` Witness (`[18]`, `σ = 5`, `Known = ∅`) -/

section Witness18

private def g18_5Dir (a b : Fin 5) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 4) ∨ (a = 3 ∧ b = 4)

private instance : DecidableRel g18_5Dir := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- 5-node, 5-edge Markovian DAG `G18_5`: `0→1, 0→3, 1→2, 2→4, 3→4` (`A→B, A→D, B→C, C→E, D→E`). -/
def G18_5 : SemiMarkovianGraph (Fin 5) Empty where
  dir := g18_5Dir
  decDir := inferInstance
  acyclic := by
    have hlt : ∀ u v : Fin 5, g18_5Dir u v → u.val < v.val := by
      rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
    have htr : ∀ u v : Fin 5, Relation.TransGen g18_5Dir u v → u.val < v.val := by
      intro u v h; induction h with
      | single h' => exact hlt _ _ h'
      | tail _ h' ih => exact lt_trans ih (hlt _ _ h')
    intro v hv; exact lt_irrefl _ (htr v v hv)
  uChild₁ u := isEmptyElim u
  uChild₂ u := isEmptyElim u
  uChild_ne u := isEmptyElim u

/-- The 4 partial-scope premises `S4_18 = {P_{ADE}(C), P_{ABD}(E), P_{AD}(E), P_C(B, E)}` on `G18_5`
(with `Known = ∅`, i.e., `σ = 5`!). -/
def S4_18 : Finset (Finset (Fin 5) × Finset (Fin 5)) :=
  { ({2}, {0, 3, 4}), ({4}, {0, 1, 3}), ({4}, {0, 3}), ({1, 4}, {2}) }

/-- **Second 5-Node All-Models `Gen-MCT` Witness (`g18_5_target_PGIdentifiable`):**
On `G18_5` (`A→B, A→D, B→C, C→E, D→E`), the 4 premises `S4_18` uniquely identify `P(E) = Q({4}, ∅)`
over ALL finite domains — even with `Known = ∅` (`σ = 5`)! -/
theorem g18_5_target_PGIdentifiable : PGIdentifiable G18_5 S4_18 {4} ∅ := by
  have hcompl : (Finset.univ \ (Finset.univ : Finset (Fin 5))) = ∅ := by decide
  rw [← hcompl]
  refine genMCT_PGIdentifiable (L := {1}) (M := {2}) (R := {4}) (S := ∅)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end Witness18

end TCGenMCT
end Causality

