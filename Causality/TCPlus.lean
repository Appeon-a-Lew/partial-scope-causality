import Causality.TCCompleteness
import Causality.TCMCTIncompleteness
import Causality.TCGenMCT

/-!
# Extended Transfer Calculus `TCPlus := TC + ADMG Gen-MCT`

Generalizes the Block Matrix-Chain Trace Rule (`TCGenMCT.genMCT_PGIdentifiable`) from Markovian DAGs
to **arbitrary finite semi-Markovian ADMGs** `G : SemiMarkovianGraph V U` (allowing arbitrary hidden
confounders inside each of the four blocks `L, M, R, W`), and defines the extended inductive calculus
`TCPlusDerivable := TC + ADMG Gen-MCT`!

## Main Results
1. **`admgGenMCT_PGIdentifiable` (General-$n$ Semi-Markovian ADMG Block-Chain MCT):**
   For ANY finite semi-Markovian ADMG `G : SemiMarkovianGraph V U`, ANY target `(X_T, P_T)`,
   ANY pairwise disjoint, pairwise `NoCrossLatent` blocks `L, M, R, W := P_T \ (L ∪ M ∪ R)`
   (bidirected confounders inside `L`, `M`, `R`, or `W` are unrestricted!), and ANY `S ⊆ W`
   satisfying the structural separation and disjoint-external-parent conditions, the 4 premises
   `Y, X, Z, K` uniquely identify `Q(X_T, univ \ P_T)` over ALL finite domains.
2. **`TCPlusDerivable` & `TCPlusIdentifies`:**
   Inductive closure of `R1, R2, R4, R3, HG` **and** `ADMG Gen-MCT`, with full soundness
   (`TCPlusDerivable.sound`, `TCPlusIdentifies.sound`) and monotonicity (`TCDerivable.toTCPlus`).
3. **Strict Separation & Confounded ADMG Witness:**
   - `g5_target_TCPlusIdentifies` (`[14]` derivable in `TCPlus`).
   - `g18_5_target_TCPlusIdentifies` (`[18]`, `σ = 5, Known = ∅`, derivable in `TCPlus`).
   - `tcPlus_strictly_stronger_than_tc`: `TCPlus` is **strictly stronger** than `TC`.
   - `g5_conf_target_TCPlusIdentifies` & `g5_conf_target_PGIdentifiable`: `ADMG Gen-MCT` identifies
     `P(E)` on the **confounded 5-node ADMG** `G5_conf` (`A→B, A→D, B→C, C→D, D→E` **plus `A ↔ E`**)!
-/

open scoped BigOperators Classical Matrix

namespace Causality
namespace TCPlus

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness TCMCTIncompleteness

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-! ### Part 1: Semi-Markovian ADMG Block Matrix-Chain Trace Rule (`admgGenMCT_PGIdentifiable`) -/

/-- External directed parents of `A` outside `B` in an arbitrary semi-Markovian ADMG `G`. -/
def extPaU (G : SemiMarkovianGraph V U) (A B : Finset V) : Finset V :=
  Finset.univ.filter (fun p => p ∉ B ∧ ∃ u ∈ A, G.dir p u)

/-- Vertices in `A` that have a directed child in `B` in an arbitrary semi-Markovian ADMG `G`. -/
def interToU (G : SemiMarkovianGraph V U) (A B : Finset V) : Finset V :=
  A.filter (fun u => ∃ w ∈ B, G.dir u w)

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

private def patchOn {D : ObsDomain V} (A : Finset V) (x : ∀ v : A, D.Dom v.val)
    (o : ObsAssign D) : ObsAssign D :=
  fun w => if hw : w ∈ A then x ⟨w, hw⟩ else o w

private lemma patchOn_notMem {D : ObsDomain V} {A : Finset V} (x : ∀ v : A, D.Dom v.val)
    (o : ObsAssign D) {w : V} (hw : w ∉ A) :
    patchOn A x o w = o w := by simp [patchOn, hw]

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

private lemma admg_QXY_sum_patch {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel G D) (X Y : Finset V) (obs : ObsAssign D) :
    M.QXY X Y obs =
      ∑ x : ∀ v : (Finset.univ \ (X ∪ Y) : Finset V), D.Dom v.val,
        M.Q (Finset.univ \ Y) (patchOn (Finset.univ \ (X ∪ Y)) x obs) := by
  set Uset := X ∪ Y
  set Comp := Finset.univ \ Uset
  unfold CausalModel.QXY
  rw [Finset.sum_filter, ← Equiv.sum_comp (splitSub Comp).symm, Fintype.sum_prod_type_right]
  have hcomp_iff : ∀ w, w ∉ Comp ↔ w ∈ Uset := fun w => by simp [Comp]
  let oOut0 : ∀ v : (Finset.univ \ Comp : Finset V), D.Dom v.val := fun v => obs v.val
  rw [Finset.sum_eq_single oOut0]
  · apply Finset.sum_congr rfl; intro x _
    have heq : (splitSub Comp).symm (x, oOut0) = patchOn Comp x obs := by
      funext w; by_cases hw : w ∈ Comp <;> simp [splitSub, patchOn, oOut0, hw]
    have hag : AgreeOn Uset (patchOn Comp x obs) obs := by
      intro w hw; exact patchOn_notMem x obs ((hcomp_iff w).mpr hw)
    rw [heq, ite_eq_left_iff.mpr (fun h => absurd hag h)]
  · intro oOut _ hne
    apply Finset.sum_eq_zero; intro x _
    have hnot : ¬ AgreeOn Uset ((splitSub Comp).symm (x, oOut)) obs := by
      intro hag; apply hne; funext ⟨w, hw⟩
      have hwNotC : w ∉ Comp := (Finset.mem_sdiff.mp hw).2
      have hwU : w ∈ Uset := (hcomp_iff w).mp hwNotC
      have := hag w hwU
      simpa [splitSub, oOut0, hwNotC] using this
    exact ite_eq_right_iff.mpr (fun h => absurd h hnot)
  · intro h; exact absurd (Finset.mem_univ oOut0) h

private lemma noCrossLatent_union_left {G : SemiMarkovianGraph V U} {A B C : Finset V}
    (hAC : NoCrossLatent G A C) (hBC : NoCrossLatent G B C) :
    NoCrossLatent G (A ∪ B) C := by
  rintro u ⟨⟨a, ha, hua⟩, hc⟩
  rcases Finset.mem_union.mp ha with haA | haB
  · exact hAC u ⟨⟨a, haA, hua⟩, hc⟩
  · exact hBC u ⟨⟨a, haB, hua⟩, hc⟩

set_option maxHeartbeats 600000 in
/-- **General-$n$ Semi-Markovian ADMG Block Matrix-Chain Trace Rule (`admgGenMCT_PGIdentifiable`):**
Works on ANY finite semi-Markovian ADMG `G : SemiMarkovianGraph V U` whenever the 4 blocks
`L, M, R, W := P_T \ (L ∪ M ∪ R)` have no cross-block bidirected confounders (confounders *inside*
`L`, `M`, `R`, or `W` are unrestricted!), with zero positivity and zero rank assumptions! -/
theorem admgGenMCT_PGIdentifiable
    {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X_T P_T L M R S : Finset V}
    (hX_sub : X_T ⊆ P_T)
    (hL_sub : L ⊆ P_T) (hM_sub : M ⊆ P_T) (hR_sub : R ⊆ P_T)
    (hLM : Disjoint L M) (hLR : Disjoint L R) (hMR : Disjoint M R)
    (hlatLM : NoCrossLatent G L M) (hlatLR : NoCrossLatent G L R) (hlatMR : NoCrossLatent G M R)
    (hlatWL : NoCrossLatent G (P_T \ (L ∪ M ∪ R)) L)
    (hlatWM : NoCrossLatent G (P_T \ (L ∪ M ∪ R)) M)
    (hlatWR : NoCrossLatent G (P_T \ (L ∪ M ∪ R)) R)
    (hS_sub : S ⊆ P_T \ (L ∪ M ∪ R))
    (hM_notX : Disjoint M X_T)
    (hno_LR : ∀ u ∈ L, ∀ w ∈ R, ¬ G.dir u w)
    (hno_RL : ∀ u ∈ R, ∀ w ∈ L, ¬ G.dir u w)
    (hno_ML : ∀ u ∈ M, ∀ w ∈ L, ¬ G.dir u w)
    (hno_RM : ∀ u ∈ R, ∀ w ∈ M, ¬ G.dir u w)
    (hno_MW : ∀ u ∈ M, ∀ w ∈ P_T \ (L ∪ M ∪ R), ¬ G.dir u w)
    (hno_WM : ∀ p ∈ (P_T \ (L ∪ M ∪ R)) \ S, ∀ u ∈ M, ¬ G.dir p u)
    (hb_disj_vL : Disjoint (interToU G L M) (interToU G L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)))
    (hdisj_extPa : Disjoint (extPaU G L L \ (S ∪ (Finset.univ \ P_T)))
                            (extPaU G R (M ∪ R) \ (S ∪ (Finset.univ \ P_T))))
    (hY_id : PGIdentifiable G 𝒟
      ((interToU G L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪ interToU G M R) (Finset.univ \ (L ∪ M)))
    (hX_id : PGIdentifiable G 𝒟
      (interToU G R (P_T \ (L ∪ M ∪ R)) ∪ (R ∩ X_T)) (Finset.univ \ (M ∪ R)))
    (hZ_id : PGIdentifiable G 𝒟
      ((interToU G L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪ (interToU G R (P_T \ (L ∪ M ∪ R)) ∪ (R ∩ X_T)))
      (Finset.univ \ (L ∪ M ∪ R)))
    (hK_id : PGIdentifiable G 𝒟
      (X_T ∪ interToU G L M ∪ S) (Finset.univ \ (P_T \ M))) :
    PGIdentifiable G 𝒟 X_T (Finset.univ \ P_T) := by
  intro D M₁ M₂ hpos₁ hpos₂ heq obs
  set W : Finset V := P_T \ (L ∪ M ∪ R)
  set S_fix : Finset V := S ∪ (Finset.univ \ P_T)
  set U_T : Finset V := X_T ∪ (Finset.univ \ P_T)
  set b : Finset V := interToU G L M
  set c : Finset V := interToU G M R
  set vL : Finset V := interToU G L W ∪ (L ∩ X_T)
  set vR : Finset V := interToU G R W ∪ (R ∩ X_T)
  set aL : Finset V := extPaU G L L \ S_fix
  set aR : Finset V := extPaU G R (M ∪ R) \ S_fix
  set Lint : Finset V := L \ (b ∪ vL)
  set Mint : Finset V := M \ c
  set Rint : Finset V := R \ vR
  set IdxA : Finset V := aL ∪ vL
  set IdxD : Finset V := aR ∪ vR
  set RestW : Finset V := (W \ S) ∪ vL ∪ vR
  -- Basic subset & disjointness lemmas
  have hW_sub_PT : W ⊆ P_T := Finset.sdiff_subset
  have hWL : Disjoint W L := Finset.disjoint_left.mpr fun v hv hvL =>
    (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hvL))
  have hWM : Disjoint W M := Finset.disjoint_left.mpr fun v hv hvM =>
    (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hvM))
  have hWR : Disjoint W R := Finset.disjoint_left.mpr fun v hv hvR =>
    (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ hvR)
  have hb_sub_L : b ⊆ L := Finset.filter_subset _ _
  have hc_sub_M : c ⊆ M := Finset.filter_subset _ _
  have hvL_sub_L : vL ⊆ L := Finset.union_subset (Finset.filter_subset _ _) Finset.inter_subset_left
  have hvR_sub_R : vR ⊆ R := Finset.union_subset (Finset.filter_subset _ _) Finset.inter_subset_left
  have hLint_sub_L : Lint ⊆ L := Finset.sdiff_subset
  have hMint_sub_M : Mint ⊆ M := Finset.sdiff_subset
  have hRint_sub_R : Rint ⊆ R := Finset.sdiff_subset
  have haL_sub_WS : aL ⊆ W \ S := by
    intro p hp
    obtain ⟨hpE, hpNotS⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨_, hpNotL, u, huL, hpu⟩ := Finset.mem_filter.mp hpE
    have hpPT : p ∈ P_T := by
      by_contra h; exact hpNotS (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩))
    have hpNotM : p ∉ M := fun h => hno_ML p h u huL hpu
    have hpNotR : p ∉ R := fun h => hno_RL p h u huL hpu
    have hpW : p ∈ W := Finset.mem_sdiff.mpr ⟨hpPT, by simp [hpNotL, hpNotM, hpNotR]⟩
    exact Finset.mem_sdiff.mpr ⟨hpW, fun h => hpNotS (Finset.mem_union_left _ h)⟩
  have haR_sub_WS : aR ⊆ W \ S := by
    intro p hp
    obtain ⟨hpE, hpNotS⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨_, hpNotMR, u, huR, hpu⟩ := Finset.mem_filter.mp hpE
    have hpPT : p ∈ P_T := by
      by_contra h; exact hpNotS (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩))
    have hpNotL : p ∉ L := fun h => hno_LR p h u huR hpu
    have hpNotM : p ∉ M := fun h => hpNotMR (Finset.mem_union_left _ h)
    have hpNotR : p ∉ R := fun h => hpNotMR (Finset.mem_union_right _ h)
    have hpW : p ∈ W := Finset.mem_sdiff.mpr ⟨hpPT, by simp [hpNotL, hpNotM, hpNotR]⟩
    exact Finset.mem_sdiff.mpr ⟨hpW, fun h => hpNotS (Finset.mem_union_left _ h)⟩
  have hIdxA_sub_RestW : IdxA ⊆ RestW :=
    Finset.union_subset (haL_sub_WS.trans (Finset.subset_union_left.trans Finset.subset_union_left))
      (Finset.subset_union_right.trans Finset.subset_union_left)
  have hIdxD_sub_RestW : IdxD ⊆ RestW :=
    Finset.union_subset (haR_sub_WS.trans (Finset.subset_union_left.trans Finset.subset_union_left))
      Finset.subset_union_right
  have hIdxA_disj_IdxD : Disjoint IdxA IdxD := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hdisj_extPa, ?_⟩,
      Finset.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
    · exact hWR.mono (haL_sub_WS.trans Finset.sdiff_subset) hvR_sub_R
    · exact hWL.symm.mono hvL_sub_L (haR_sub_WS.trans Finset.sdiff_subset)
    · exact hLR.mono hvL_sub_L hvR_sub_R
  have hRestW_disj_Sfix : Disjoint RestW S_fix := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
    · refine Finset.disjoint_union_right.mpr ⟨Finset.sdiff_disjoint, ?_⟩
      exact Finset.disjoint_left.mpr fun v hv hv' => (Finset.mem_sdiff.mp hv').2 (hW_sub_PT (Finset.mem_sdiff.mp hv).1)
    · refine Finset.disjoint_union_right.mpr ⟨hWL.symm.mono hvL_sub_L hS_sub, ?_⟩
      exact Finset.disjoint_left.mpr fun v hv hv' => (Finset.mem_sdiff.mp hv').2 (hL_sub (hvL_sub_L hv))
    · refine Finset.disjoint_union_right.mpr ⟨hWR.symm.mono hvR_sub_R hS_sub, ?_⟩
      exact Finset.disjoint_left.mpr fun v hv hv' => (Finset.mem_sdiff.mp hv').2 (hR_sub (hvR_sub_R hv))
  have hRestW_disj_b : Disjoint RestW b :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨hWL.mono Finset.sdiff_subset hb_sub_L, hb_disj_vL.symm⟩, hLR.symm.mono hvR_sub_R hb_sub_L⟩
  have hRestW_disj_M : Disjoint RestW M :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨hWM.mono Finset.sdiff_subset le_rfl, hLM.mono hvL_sub_L le_rfl⟩, hMR.symm.mono hvR_sub_R le_rfl⟩
  have hRestW_disj_Lint : Disjoint RestW Lint :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨hWL.mono Finset.sdiff_subset hLint_sub_L,
       Finset.disjoint_left.mpr fun v hv hvL => (Finset.mem_sdiff.mp hvL).2 (Finset.mem_union_right _ hv)⟩,
      hLR.symm.mono hvR_sub_R hLint_sub_L⟩
  have hRestW_disj_Rint : Disjoint RestW Rint :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨hWR.mono Finset.sdiff_subset hRint_sub_R, hLR.mono hvL_sub_L hRint_sub_R⟩,
      Finset.disjoint_left.mpr fun v hv hvR => (Finset.mem_sdiff.mp hvR).2 hv⟩
  -- Block c-factor locality via `Q_dep` (works for ARBITRARY semi-Markovian ADMGs!)
  have hL_dep : ∀ (M' : CausalModel G D) (o₁ o₂ : ObsAssign D),
      AgreeOn (IdxA ∪ b ∪ Lint ∪ S_fix) o₁ o₂ → M'.Q L o₁ = M'.Q L o₂ := by
    intro M' o₁ o₂ hag
    apply Q_dep M' L o₁ o₂
    intro w hw; apply hag w
    rcases Finset.mem_union.mp hw with hwL | hpa
    · by_cases hb' : w ∈ b
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hb'))
      · by_cases hv' : w ∈ vL
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hv')))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwL, by simp [hb', hv']⟩))
    · obtain ⟨_, v, hvL, hwv⟩ := Finset.mem_filter.mp hpa
      by_cases hwL : w ∈ L
      · by_cases hb' : w ∈ b
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hb'))
        · by_cases hv' : w ∈ vL
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hv')))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwL, by simp [hb', hv']⟩))
      · by_cases hwS : w ∈ S_fix
        · exact Finset.mem_union_right _ hwS
        · have hpa' : w ∈ aL := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwL, v, hvL, hwv⟩, hwS⟩
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hpa')))
  have hM_dep : ∀ (M' : CausalModel G D) (o₁ o₂ : ObsAssign D),
      AgreeOn (b ∪ c ∪ Mint ∪ S_fix) o₁ o₂ → M'.Q M o₁ = M'.Q M o₂ := by
    intro M' o₁ o₂ hag
    apply Q_dep M' M o₁ o₂
    intro w hw; apply hag w
    rcases Finset.mem_union.mp hw with hwM | hpa
    · by_cases hc' : w ∈ c
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hc'))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwM, hc'⟩))
    · obtain ⟨_, v, hvM, hwv⟩ := Finset.mem_filter.mp hpa
      by_cases hwM : w ∈ M
      · by_cases hc' : w ∈ c
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hc'))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwM, hc'⟩))
      · by_cases hwL : w ∈ L
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hwL, v, hvM, hwv⟩)))
        · apply Finset.mem_union_right
          by_cases hwPT : w ∈ P_T
          · have hwNotR : w ∉ R := fun h => hno_RM w h v hvM hwv
            have hwW : w ∈ W := Finset.mem_sdiff.mpr ⟨hwPT, by simp [hwL, hwM, hwNotR]⟩
            by_cases hwS : w ∈ S
            · exact Finset.mem_union_left _ hwS
            · exact absurd hwv (hno_WM w (Finset.mem_sdiff.mpr ⟨hwW, hwS⟩) v hvM)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwPT⟩)
  have hR_dep : ∀ (M' : CausalModel G D) (o₁ o₂ : ObsAssign D),
      AgreeOn (c ∪ IdxD ∪ Rint ∪ S_fix) o₁ o₂ → M'.Q R o₁ = M'.Q R o₂ := by
    intro M' o₁ o₂ hag
    apply Q_dep M' R o₁ o₂
    intro w hw; apply hag w
    rcases Finset.mem_union.mp hw with hwR | hpa
    · by_cases hv' : w ∈ vR
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ hv')))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwR, hv'⟩))
    · obtain ⟨_, v, hvR, hwv⟩ := Finset.mem_filter.mp hpa
      by_cases hwR : w ∈ R
      · by_cases hv' : w ∈ vR
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ hv')))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwR, hv'⟩))
      · by_cases hwM : w ∈ M
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hwM, v, hvR, hwv⟩)))
        · by_cases hwS : w ∈ S_fix
          · exact Finset.mem_union_right _ hwS
          · have hpa' : w ∈ aR := Finset.mem_sdiff.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hwM, hwR], v, hvR, hwv⟩, hwS⟩
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hpa')))
  have hW_dep : ∀ (M' : CausalModel G D) (o₁ o₂ : ObsAssign D),
      AgreeOn (RestW ∪ S_fix) o₁ o₂ → M'.Q W o₁ = M'.Q W o₂ := by
    intro M' o₁ o₂ hag
    apply Q_dep M' W o₁ o₂
    intro p hp; apply hag p
    rcases Finset.mem_union.mp hp with hpW | hpa
    · by_cases hpS : p ∈ S
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hpS)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hpW, hpS⟩)))
    · obtain ⟨_, w, hwW, hpw⟩ := Finset.mem_filter.mp hpa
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
  -- C-component Q-factorizations (via `Q_union_of_no_cross_confounder`)!
  have hQ_LM : ∀ (M' : CausalModel G D) o, M'.Q (L ∪ M) o = M'.Q L o * M'.Q M o :=
    fun M' o => M'.Q_union_of_no_cross_confounder hLM hlatLM o
  have hQ_MR : ∀ (M' : CausalModel G D) o, M'.Q (M ∪ R) o = M'.Q M o * M'.Q R o :=
    fun M' o => M'.Q_union_of_no_cross_confounder hMR hlatMR o
  have hQ_LMR : ∀ (M' : CausalModel G D) o, M'.Q (L ∪ M ∪ R) o = M'.Q L o * M'.Q M o * M'.Q R o := by
    intro M' o
    rw [M'.Q_union_of_no_cross_confounder (Finset.disjoint_union_left.mpr ⟨hLR, hMR⟩)
      (noCrossLatent_union_left hlatLR hlatMR) o, hQ_LM]
  have hQ_LRW : ∀ (M' : CausalModel G D) o, M'.Q (L ∪ R ∪ W) o = M'.Q L o * M'.Q R o * M'.Q W o := by
    intro M' o
    rw [M'.Q_union_of_no_cross_confounder (Finset.disjoint_union_left.mpr ⟨hWL.symm, hWR.symm⟩)
      (noCrossLatent_union_left hlatWL.symm hlatWR.symm) o,
      M'.Q_union_of_no_cross_confounder hLR hlatLR o]
  have hQ_PT : ∀ (M' : CausalModel G D) o,
      M'.Q P_T o = M'.Q L o * M'.Q M o * M'.Q R o * M'.Q W o := by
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
    rw [← hU, M'.Q_union_of_no_cross_confounder
      (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hWL.symm, hWM.symm⟩, hWR.symm⟩)
      (noCrossLatent_union_left (noCrossLatent_union_left hlatWL.symm hlatWM.symm) hlatWR.symm) o,
      hQ_LMR]
  -- Semantic equalities from the 4 `PGIdentifiable` hypotheses
  have hY_sem : ∀ o, M₁.QXY (vL ∪ c) (Finset.univ \ (L ∪ M)) o = M₂.QXY (vL ∪ c) (Finset.univ \ (L ∪ M)) o :=
    hY_id D M₁ M₂ hpos₁ hpos₂ heq
  have hX_sem : ∀ o, M₁.QXY vR (Finset.univ \ (M ∪ R)) o = M₂.QXY vR (Finset.univ \ (M ∪ R)) o :=
    hX_id D M₁ M₂ hpos₁ hpos₂ heq
  have hZ_sem : ∀ o, M₁.QXY (vL ∪ vR) (Finset.univ \ (L ∪ M ∪ R)) o = M₂.QXY (vL ∪ vR) (Finset.univ \ (L ∪ M ∪ R)) o :=
    hZ_id D M₁ M₂ hpos₁ hpos₂ heq
  have hK_set_eq : Finset.univ \ (P_T \ M) = (Finset.univ \ P_T) ∪ M := by
    ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_and_or, not_not]
  have hK_sem : ∀ o, M₁.QXY (X_T ∪ b ∪ S) ((Finset.univ \ P_T) ∪ M) o =
      M₂.QXY (X_T ∪ b ∪ S) ((Finset.univ \ P_T) ∪ M) o := by
    intro o; rw [← hK_set_eq]; exact hK_id D M₁ M₂ hpos₁ hpos₂ heq o
  -- Now prove each `(S \ U_T)`-slice matches between `M₁` and `M₂` via `mct_trace_eq`!
  have hslice_eq : ∀ (oS : ∀ s : (S \ U_T : Finset V), D.Dom s.val),
      let baseObs : ObsAssign D := patchOn (S \ U_T) oS obs
      let I_B := ∀ v : b, D.Dom v.val
      let I_C := ∀ v : c, D.Dom v.val
      (∑ xb : I_B, ∑ xc : I_C, ∑ rw : ∀ v : RestW, D.Dom v.val,
        ∑ xl : ∀ v : Lint, D.Dom v.val, ∑ xm : ∀ v : Mint, D.Dom v.val, ∑ xr : ∀ v : Rint, D.Dom v.val,
          if AgreeOn U_T (patchOn RestW rw baseObs) obs then
            M₁.Q P_T (patchOn Rint xr (patchOn Mint xm (patchOn Lint xl
              (patchOn RestW rw (patchOn c xc (patchOn b xb baseObs))))))
          else 0) =
      (∑ xb : I_B, ∑ xc : I_C, ∑ rw : ∀ v : RestW, D.Dom v.val,
        ∑ xl : ∀ v : Lint, D.Dom v.val, ∑ xm : ∀ v : Mint, D.Dom v.val, ∑ xr : ∀ v : Rint, D.Dom v.val,
          if AgreeOn U_T (patchOn RestW rw baseObs) obs then
            M₂.Q P_T (patchOn Rint xr (patchOn Mint xm (patchOn Lint xl
              (patchOn RestW rw (patchOn c xc (patchOn b xb baseObs))))))
          else 0) := by
    intro oS baseObs I_B I_C
    let I_A := ∀ v : IdxA, D.Dom v.val
    let I_D := ∀ v : IdxD, D.Dom v.val
    let MB : CausalModel G D → Matrix I_A I_B ℝ := fun M' a xb =>
      ∑ xl : ∀ v : Lint, D.Dom v.val, M'.Q L (patchOn Lint xl (patchOn b xb (patchOn IdxA a baseObs)))
    let MC : CausalModel G D → Matrix I_B I_C ℝ := fun M' xb xc =>
      ∑ xm : ∀ v : Mint, D.Dom v.val, M'.Q M (patchOn Mint xm (patchOn c xc (patchOn b xb baseObs)))
    let MD : CausalModel G D → Matrix I_C I_D ℝ := fun M' xc xd =>
      ∑ xr : ∀ v : Rint, D.Dom v.val, M'.Q R (patchOn Rint xr (patchOn IdxD xd (patchOn c xc baseObs)))
    let aOf : (∀ v : RestW, D.Dom v.val) → I_A := fun rw v => rw ⟨v.val, hIdxA_sub_RestW v.2⟩
    let dOf : (∀ v : RestW, D.Dom v.val) → I_D := fun rw v => rw ⟨v.val, hIdxD_sub_RestW v.2⟩
    let Vmat : CausalModel G D → Matrix I_A I_D ℝ := fun M' a xd =>
      ∑ rw : ∀ v : RestW, D.Dom v.val,
        (if aOf rw = a ∧ dOf rw = xd ∧ AgreeOn U_T (patchOn RestW rw baseObs) obs then (1 : ℝ) else 0) *
        M'.Q W (patchOn RestW rw baseObs)
    -- 1. `hY : MB M₁ * MC M₁ = MB M₂ * MC M₂`
    have hY_eq : ∀ (M' : CausalModel G D) (a : I_A) (xc : I_C),
        (MB M' * MC M') a xc =
        M'.QXY (vL ∪ c) (Finset.univ \ (L ∪ M)) (patchOn c xc (patchOn IdxA a baseObs)) := by
      intro M' a xc
      rw [admg_QXY_sum_patch]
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
          · exact ⟨⟨hnot.2, fun h => Finset.disjoint_left.mp hLM hvL_ (hc_sub_M h)⟩, Or.inl hvL_⟩
          · exact ⟨⟨fun h => Finset.disjoint_left.mp hLM (hvL_sub_L h) hvM_, hvc'⟩, Or.inr hvM_⟩
      have hd1 : Disjoint Lint Mint := hLM.mono hLint_sub_L hMint_sub_M
      have hd2 : Disjoint b (Lint ∪ Mint) := Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_left.mpr (fun w hw hwL => (Finset.mem_sdiff.mp hwL).2 (Finset.mem_union_left _ hw)),
         hLM.mono hb_sub_L hMint_sub_M⟩
      have hrew : (∑ x : ∀ v : (Finset.univ \ ((vL ∪ c) ∪ (Finset.univ \ (L ∪ M))) : Finset V), D.Dom v.val,
            M'.Q (Finset.univ \ (Finset.univ \ (L ∪ M)))
              (patchOn _ x (patchOn c xc (patchOn IdxA a baseObs)))) =
          ∑ xb : I_B, ∑ xl : ∀ v : Lint, D.Dom v.val, ∑ xm : ∀ v : Mint, D.Dom v.val,
            M'.Q L (patchOn Lint xl (patchOn b xb (patchOn IdxA a baseObs))) *
            M'.Q M (patchOn Mint xm (patchOn c xc (patchOn b xb baseObs))) := by
        let eAll := ((equivSubEq D hComp_Y).trans (splitDisjUnion hd2)).trans
          (Equiv.prodCongr (Equiv.refl _) (splitDisjUnion hd1))
        rw [← Equiv.sum_comp eAll.symm, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro xb _
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro xl _
        apply Finset.sum_congr rfl; intro xm _
        rw [hP_Y, hQ_LM]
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
      simp only [Matrix.mul_apply]
      simp only [MB, MC]
      apply Finset.sum_congr rfl; intro xb _
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro xl _
      rw [Finset.mul_sum]
    have hY : MB M₁ * MC M₁ = MB M₂ * MC M₂ := by
      ext a xc; rw [hY_eq M₁ a xc, hY_eq M₂ a xc]; exact hY_sem _
    -- 2. `hX : MC M₁ * MD M₁ = MC M₂ * MD M₂`
    have hX_eq : ∀ (M' : CausalModel G D) (xb : I_B) (xd : I_D),
        (MC M' * MD M') xb xd =
        M'.QXY vR (Finset.univ \ (M ∪ R)) (patchOn IdxD xd (patchOn b xb baseObs)) := by
      intro M' xb xd
      rw [admg_QXY_sum_patch]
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
            M'.Q (Finset.univ \ (Finset.univ \ (M ∪ R)))
              (patchOn _ x (patchOn IdxD xd (patchOn b xb baseObs)))) =
          ∑ xc : I_C, ∑ xm : ∀ v : Mint, D.Dom v.val, ∑ xr : ∀ v : Rint, D.Dom v.val,
            M'.Q M (patchOn Mint xm (patchOn c xc (patchOn b xb baseObs))) *
            M'.Q R (patchOn Rint xr (patchOn IdxD xd (patchOn c xc baseObs))) := by
        let eAll := ((equivSubEq D hComp_X).trans (splitDisjUnion hd2)).trans
          (Equiv.prodCongr (Equiv.refl _) (splitDisjUnion hd1))
        rw [← Equiv.sum_comp eAll.symm, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro xc _
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro xm _
        apply Finset.sum_congr rfl; intro xr _
        rw [hP_X, hQ_MR]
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
      simp only [Matrix.mul_apply]
      simp only [MC, MD]
      apply Finset.sum_congr rfl; intro xc _
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro xm _
      rw [Finset.mul_sum]
    have hX : MC M₁ * MD M₁ = MC M₂ * MD M₂ := by
      ext xb xd; rw [hX_eq M₁ xb xd, hX_eq M₂ xb xd]; exact hX_sem _
    -- 3. `hZ : MB M₁ * MC M₁ * MD M₁ = MB M₂ * MC M₂ * MD M₂`
    have hZ_eq : ∀ (M' : CausalModel G D) (a : I_A) (xd : I_D),
        (MB M' * MC M' * MD M') a xd =
        M'.QXY (vL ∪ vR) (Finset.univ \ (L ∪ M ∪ R)) (patchOn IdxD xd (patchOn IdxA a baseObs)) := by
      intro M' a xd
      rw [admg_QXY_sum_patch]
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
          · exact ⟨⟨hnot.2, fun h => Finset.disjoint_left.mp hLR hvL_ (hvR_sub_R h)⟩, Or.inl (Or.inl hvL_)⟩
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
            M'.Q (Finset.univ \ (Finset.univ \ (L ∪ M ∪ R)))
              (patchOn _ x (patchOn IdxD xd (patchOn IdxA a baseObs)))) =
          ∑ xb : I_B, ∑ xc : I_C, ∑ xl : ∀ v : Lint, D.Dom v.val, ∑ xm : ∀ v : Mint, D.Dom v.val,
            ∑ xr : ∀ v : Rint, D.Dom v.val,
              M'.Q L (patchOn Lint xl (patchOn b xb (patchOn IdxA a baseObs))) *
              M'.Q M (patchOn Mint xm (patchOn c xc (patchOn b xb baseObs))) *
              M'.Q R (patchOn Rint xr (patchOn IdxD xd (patchOn c xc baseObs))) := by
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
        rw [hP_Z, hQ_LMR]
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
          (∑ xl : ∀ v : Lint, D.Dom v.val, M'.Q L (patchOn Lint xl (patchOn b xb (patchOn IdxA a baseObs)))) *
          (∑ xm : ∀ v : Mint, D.Dom v.val, M'.Q M (patchOn Mint xm (patchOn c xc (patchOn b xb baseObs)))) *
          (∑ xr : ∀ v : Rint, D.Dom v.val, M'.Q R (patchOn Rint xr (patchOn IdxD xd (patchOn c xc baseObs)))))
      · apply Finset.sum_congr rfl; intro xc _; rw [Finset.sum_mul]
      · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro xb _
        apply Finset.sum_congr rfl; intro xc _
        rw [Finset.sum_mul, Finset.sum_mul]; apply Finset.sum_congr rfl; intro xl _
        have h1 : M'.Q L (patchOn Lint xl (patchOn b xb (patchOn IdxA a baseObs))) *
            (∑ xm : ∀ v : Mint, D.Dom v.val, M'.Q M (patchOn Mint xm (patchOn c xc (patchOn b xb baseObs)))) =
            ∑ xm : ∀ v : Mint, D.Dom v.val,
              M'.Q L (patchOn Lint xl (patchOn b xb (patchOn IdxA a baseObs))) *
              M'.Q M (patchOn Mint xm (patchOn c xc (patchOn b xb baseObs))) :=
          Finset.mul_sum _ _ _
        rw [h1, Finset.sum_mul]; apply Finset.sum_congr rfl; intro xm _
        rw [Finset.mul_sum]
    have hZ : MB M₁ * MC M₁ * MD M₁ = MB M₂ * MC M₂ * MD M₂ := by
      ext a xd; rw [hZ_eq M₁ a xd, hZ_eq M₂ a xd]; exact hZ_sem _
    -- 4. `hK : (MB M₁)ᵀ * Vmat M₁ * (MD M₁)ᵀ = (MB M₂)ᵀ * Vmat M₂ * (MD M₂)ᵀ`
    have hK_exp : ∀ (M' : CausalModel G D) (xb : I_B) (xc : I_C),
        ((MB M')ᵀ * Vmat M' * (MD M')ᵀ) xb xc =
        ∑ rw : ∀ v : RestW, D.Dom v.val,
          if AgreeOn U_T (patchOn RestW rw baseObs) obs then
            M'.Q W (patchOn RestW rw baseObs) * MB M' (aOf rw) xb * MD M' xc (dOf rw)
          else 0 := by
      intro M' xb xc
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      simp only [Vmat]
      trans (∑ xd : I_D, ∑ a : I_A, ∑ rw : ∀ v : RestW, D.Dom v.val,
          (if aOf rw = a ∧ dOf rw = xd ∧ AgreeOn U_T (patchOn RestW rw baseObs) obs then (1 : ℝ) else 0) *
          M'.Q W (patchOn RestW rw baseObs) * MB M' a xb * MD M' xc xd)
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
            M'.Q W (patchOn RestW rw baseObs) * MB M' a xb * MD M' xc xd)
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
    have hK_eq : ∀ (M' : CausalModel G D) (xb : I_B) (xc : I_C),
        ((MB M')ᵀ * Vmat M' * (MD M')ᵀ) xb xc =
        M'.QXY (X_T ∪ b ∪ S) ((Finset.univ \ P_T) ∪ M) (patchOn c xc (patchOn b xb baseObs)) := by
      intro M' xb xc
      rw [hK_exp M' xb xc]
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
              M'.Q W (patchOn RestW rw baseObs) *
              M'.Q L (patchOn Lint xl (patchOn b xb (patchOn IdxA (aOf rw) baseObs))) *
              M'.Q R (patchOn Rint xr (patchOn IdxD (dOf rw) (patchOn c xc baseObs)))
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
          · simp only [hag, ↓reduceIte, hQ_LRW]
            have hW_eq : M'.Q W oK = M'.Q W (patchOn RestW rw baseObs) := by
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
            have hL_eq : M'.Q L oK = M'.Q L (patchOn Lint xl (patchOn b xb (patchOn IdxA (aOf rw) baseObs))) := by
              apply hL_dep; intro w hw; rw [hoK]
              by_cases hwA : w ∈ IdxA
              · have hwR : w ∈ RestW := hIdxA_sub_RestW hwA
                have hwNotL : w ∉ Lint := Finset.disjoint_left.mp hRestW_disj_Lint hwR
                have hwNotb : w ∉ b := Finset.disjoint_left.mp hRestW_disj_b hwR
                simp [patchOn, hwR, hwNotL, hwNotb, hwA, aOf]
              · have hwNotR : w ∉ RestW := by
                  rcases Finset.mem_union.mp hw with hw1 | hwS
                  · rcases Finset.mem_union.mp hw1 with hw2 | hwLint
                    · rcases Finset.mem_union.mp hw2 with hwA' | hwb
                      · exact absurd hwA' hwA
                      · exact Finset.disjoint_right.mp hRestW_disj_b hwb
                    · exact Finset.disjoint_right.mp hRestW_disj_Lint hwLint
                  · exact Finset.disjoint_right.mp hRestW_disj_Sfix hwS
                have hwNotRint : w ∉ Rint := by
                  rcases Finset.mem_union.mp hw with hw1 | hwS
                  · rcases Finset.mem_union.mp hw1 with hw2 | hwLint
                    · rcases Finset.mem_union.mp hw2 with hwA' | hwb
                      · exact absurd hwA' hwA
                      · exact fun h => Finset.disjoint_left.mp hLR (hb_sub_L hwb) (hRint_sub_R h)
                    · exact fun h => Finset.disjoint_left.mp hLR (hLint_sub_L hwLint) (hRint_sub_R h)
                  · rcases Finset.mem_union.mp hwS with hs | hnot
                    · exact fun h => Finset.disjoint_left.mp hWR (hS_sub hs) (hRint_sub_R h)
                    · exact fun h => (Finset.mem_sdiff.mp hnot).2 (hR_sub (hRint_sub_R h))
                have hwNotc : w ∉ c := by
                  rcases Finset.mem_union.mp hw with hw1 | hwS
                  · rcases Finset.mem_union.mp hw1 with hw2 | hwLint
                    · rcases Finset.mem_union.mp hw2 with hwA' | hwb
                      · exact absurd hwA' hwA
                      · exact fun h => Finset.disjoint_left.mp hLM (hb_sub_L hwb) (hc_sub_M h)
                    · exact fun h => Finset.disjoint_left.mp hLM (hLint_sub_L hwLint) (hc_sub_M h)
                  · rcases Finset.mem_union.mp hwS with hs | hnot
                    · exact fun h => Finset.disjoint_left.mp hWM (hS_sub hs) (hc_sub_M h)
                    · exact fun h => (Finset.mem_sdiff.mp hnot).2 (hM_sub (hc_sub_M h))
                by_cases hwL : w ∈ Lint
                · simp [patchOn, hwNotR, hwL]
                · simp [oBC, patchOn, hwNotR, hwL, hwNotRint, hwNotc, hwA]
            have hR_eq : M'.Q R oK = M'.Q R (patchOn Rint xr (patchOn IdxD (dOf rw) (patchOn c xc baseObs))) := by
              apply hR_dep; intro w hw; rw [hoK]
              by_cases hwD : w ∈ IdxD
              · have hwR : w ∈ RestW := hIdxD_sub_RestW hwD
                have hwNotRint : w ∉ Rint := Finset.disjoint_left.mp hRestW_disj_Rint hwR
                simp [patchOn, hwR, hwNotRint, hwD, dOf]
              · have hwNotR : w ∉ RestW := by
                  rcases Finset.mem_union.mp hw with hw1 | hwS
                  · rcases Finset.mem_union.mp hw1 with hw2 | hwRint
                    · rcases Finset.mem_union.mp hw2 with hwc | hwD'
                      · exact Finset.disjoint_right.mp hRestW_disj_M (hc_sub_M hwc)
                      · exact absurd hwD' hwD
                    · exact Finset.disjoint_right.mp hRestW_disj_Rint hwRint
                  · exact Finset.disjoint_right.mp hRestW_disj_Sfix hwS
                have hwNotLint : w ∉ Lint := by
                  rcases Finset.mem_union.mp hw with hw1 | hwS
                  · rcases Finset.mem_union.mp hw1 with hw2 | hwRint
                    · rcases Finset.mem_union.mp hw2 with hwc | hwD'
                      · exact fun h => Finset.disjoint_left.mp hLM (hLint_sub_L h) (hc_sub_M hwc)
                      · exact absurd hwD' hwD
                    · exact fun h => Finset.disjoint_left.mp hLR (hLint_sub_L h) (hRint_sub_R hwRint)
                  · rcases Finset.mem_union.mp hwS with hs | hnot
                    · exact fun h => Finset.disjoint_left.mp hWL (hS_sub hs) (hLint_sub_L h)
                    · exact fun h => (Finset.mem_sdiff.mp hnot).2 (hL_sub (hLint_sub_L h))
                have hwNotb : w ∉ b := by
                  rcases Finset.mem_union.mp hw with hw1 | hwS
                  · rcases Finset.mem_union.mp hw1 with hw2 | hwRint
                    · rcases Finset.mem_union.mp hw2 with hwc | hwD'
                      · exact fun h => Finset.disjoint_left.mp hLM (hb_sub_L h) (hc_sub_M hwc)
                      · exact absurd hwD' hwD
                    · exact fun h => Finset.disjoint_left.mp hLR (hb_sub_L h) (hRint_sub_R hwRint)
                  · rcases Finset.mem_union.mp hwS with hs | hnot
                    · exact fun h => Finset.disjoint_left.mp hWL (hS_sub hs) (hb_sub_L h)
                    · exact fun h => (Finset.mem_sdiff.mp hnot).2 (hL_sub (hb_sub_L h))
                by_cases hwRint : w ∈ Rint
                · simp [patchOn, hwNotR, hwNotLint, hwRint]
                · by_cases hwc : w ∈ c
                  · simp [oBC, patchOn, hwNotR, hwNotLint, hwRint, hwD, hwc]
                  · simp [oBC, patchOn, hwNotR, hwNotLint, hwRint, hwD, hwc, hwNotb]
            rw [hW_eq, hL_eq, hR_eq]; ring
          · simp only [hag, ↓reduceIte]
        have hUX_eq : U_T ∪ S_fix ∪ b ∪ M = U_T ∪ FixK := by
          simp only [FixK, Finset.union_assoc]
        rw [hUX_eq]
        simp_rw [hstep]
        by_cases hag : AgreeOn U_T (patchOn RestW rw baseObs) obs
        · simp only [hag, ↓reduceIte, MB, MD]
          set cW := M'.Q W (patchOn RestW rw baseObs)
          set fL := fun xl : ∀ v : Lint, D.Dom v.val =>
            M'.Q L (patchOn Lint xl (patchOn b xb (patchOn IdxA (aOf rw) baseObs)))
          set fR := fun xr : ∀ v : Rint, D.Dom v.val =>
            M'.Q R (patchOn Rint xr (patchOn IdxD (dOf rw) (patchOn c xc baseObs)))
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
        exact ite_eq_right_iff.mpr (fun h => absurd h hnot)
      · intro h; exact absurd (Finset.mem_univ oFix0) h
    have hK : (MB M₁)ᵀ * Vmat M₁ * (MD M₁)ᵀ = (MB M₂)ᵀ * Vmat M₂ * (MD M₂)ᵀ := by
      ext xb xc; rw [hK_eq M₁ xb xc, hK_eq M₂ xb xc]; exact hK_sem _
    have hTr := mct_trace_eq (MB M₁) (MB M₂) (MC M₁) (MC M₂) (MD M₁) (MD M₂) (Vmat M₁) (Vmat M₂) hY hX hZ hK
    have hslice_tr : ∀ (M' : CausalModel G D),
        (∑ xb : I_B, ∑ xc : I_C, ∑ rw : ∀ v : RestW, D.Dom v.val,
          ∑ xl : ∀ v : Lint, D.Dom v.val, ∑ xm : ∀ v : Mint, D.Dom v.val, ∑ xr : ∀ v : Rint, D.Dom v.val,
            if AgreeOn U_T (patchOn RestW rw baseObs) obs then
              M'.Q P_T (patchOn Rint xr (patchOn Mint xm (patchOn Lint xl
                (patchOn RestW rw (patchOn c xc (patchOn b xb baseObs))))))
            else 0) =
        ((MB M')ᵀ * Vmat M' * (MD M')ᵀ * (MC M')ᵀ).trace := by
      intro M'
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      apply Finset.sum_congr rfl; intro xb _
      apply Finset.sum_congr rfl; intro xc _
      have hK_rw : (∑ j : I_D, (∑ j_1 : I_A, MB M' j_1 xb * Vmat M' j_1 j) * MD M' xc j) =
          ((MB M')ᵀ * Vmat M' * (MD M')ᵀ) xb xc := by
        simp [Matrix.mul_apply, Matrix.transpose_apply]
      rw [hK_rw, hK_exp M' xb xc, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro rw _
      by_cases hag : AgreeOn U_T (patchOn RestW rw baseObs) obs
      · simp only [hag, ↓reduceIte, MB, MC, MD]
        have hmul3 : M'.Q W (patchOn RestW rw baseObs) *
            (∑ xl : ∀ v : Lint, D.Dom v.val, M'.Q L (patchOn Lint xl (patchOn b xb (patchOn IdxA (aOf rw) baseObs)))) *
            (∑ xr : ∀ v : Rint, D.Dom v.val, M'.Q R (patchOn Rint xr (patchOn IdxD (dOf rw) (patchOn c xc baseObs)))) *
            (∑ xm : ∀ v : Mint, D.Dom v.val, M'.Q M (patchOn Mint xm (patchOn c xc (patchOn b xb baseObs)))) =
            ∑ xl : ∀ v : Lint, D.Dom v.val, ∑ xm : ∀ v : Mint, D.Dom v.val, ∑ xr : ∀ v : Rint, D.Dom v.val,
              M'.Q W (patchOn RestW rw baseObs) *
              M'.Q L (patchOn Lint xl (patchOn b xb (patchOn IdxA (aOf rw) baseObs))) *
              M'.Q R (patchOn Rint xr (patchOn IdxD (dOf rw) (patchOn c xc baseObs))) *
              M'.Q M (patchOn Mint xm (patchOn c xc (patchOn b xb baseObs))) := by
          set cW := M'.Q W (patchOn RestW rw baseObs)
          set fL := fun xl : ∀ v : Lint, D.Dom v.val =>
            M'.Q L (patchOn Lint xl (patchOn b xb (patchOn IdxA (aOf rw) baseObs)))
          set fR := fun xr : ∀ v : Rint, D.Dom v.val =>
            M'.Q R (patchOn Rint xr (patchOn IdxD (dOf rw) (patchOn c xc baseObs)))
          set fM := fun xm : ∀ v : Mint, D.Dom v.val =>
            M'.Q M (patchOn Mint xm (patchOn c xc (patchOn b xb baseObs)))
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
        rw [hQ_PT M' oAll]
        have hW_e : M'.Q W oAll = M'.Q W (patchOn RestW rw baseObs) := by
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
        have hL_e : M'.Q L oAll = M'.Q L (patchOn Lint xl (patchOn b xb (patchOn IdxA (aOf rw) baseObs))) := by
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
        have hM_e : M'.Q M oAll = M'.Q M (patchOn Mint xm (patchOn c xc (patchOn b xb baseObs))) := by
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
        have hR_e : M'.Q R oAll = M'.Q R (patchOn Rint xr (patchOn IdxD (dOf rw) (patchOn c xc baseObs))) := by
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
  -- Sum `hslice_eq` over `oS : ∀ s : (S \ U_T : Finset V), D.Dom s.val`
  have hT_decomp : ∀ (M' : CausalModel G D),
      M'.QXY X_T (Finset.univ \ P_T) obs =
      ∑ oS : ∀ s : (S \ U_T : Finset V), D.Dom s.val,
        ∑ xb : ∀ v : b, D.Dom v.val, ∑ xc : ∀ v : c, D.Dom v.val,
        ∑ rw : ∀ v : RestW, D.Dom v.val, ∑ xl : ∀ v : Lint, D.Dom v.val,
        ∑ xm : ∀ v : Mint, D.Dom v.val, ∑ xr : ∀ v : Rint, D.Dom v.val,
          if AgreeOn U_T (patchOn RestW rw (patchOn (S \ U_T) oS obs)) obs then
            M'.Q P_T (patchOn Rint xr (patchOn Mint xm (patchOn Lint xl
              (patchOn RestW rw (patchOn c xc (patchOn b xb (patchOn (S \ U_T) oS obs)))))))
          else 0 := by
    intro M'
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
        funext w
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
      simp only [hAg_T]
      rfl
    · intro oFix _ hne
      apply Finset.sum_eq_zero; intro x _
      have hnot : ¬ AgreeOn U_T ((splitSub FreeT).symm (x, oFix)) obs := by
        intro hag; apply hne; funext ⟨w, hw⟩
        have hwNotF : w ∉ FreeT := (Finset.mem_sdiff.mp hw).2
        have hwU : w ∈ U_T := hFixT_sub_UT hw
        have := hag w hwU
        simpa [splitSub, oFix0, hwNotF] using this
      exact ite_eq_right_iff.mpr (fun h => absurd h hnot)
    · intro h; exact absurd (Finset.mem_univ oFix0) h
  rw [hT_decomp M₁, hT_decomp M₂]
  exact Finset.sum_congr rfl (fun oS _ => hslice_eq oS)

/-! ### Part 2: Extended Inductive Calculus `TCPlus := TC + ADMG Gen-MCT` -/

/-- **Extended Transfer Calculus `TCPlus` (`TC + ADMG Gen-MCT`):**
Inductive closure of all rules of `TC` (`R1, R2, R4, R3, HG`) plus the semi-Markovian ADMG
Block Matrix-Chain Trace Rule (`genMCT`), on arbitrary finite semi-Markovian ADMGs `G`. -/
inductive TCPlusDerivable (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V)) :
    Finset V → Finset V → Prop
  | input {p : Finset V × Finset V} : p ∈ 𝒟 → Disjoint p.1 p.2 →
      TCPlusDerivable G 𝒟 p.1 (Finset.univ \ p.2)
  | empty (P : Finset V) : TCPlusDerivable G 𝒟 ∅ P
  | canon_down {X P : Finset V} : X ⊆ P → TCPlusDerivable G 𝒟 X P →
      TCPlusDerivable G 𝒟 X (G.ancIn P X)
  | canon_up {X P : Finset V} : X ⊆ P → TCPlusDerivable G 𝒟 X (G.ancIn P X) →
      TCPlusDerivable G 𝒟 X P
  | r1 {X P X' : Finset V} : X ⊆ P → X' ⊆ X → TCPlusDerivable G 𝒟 X P → TCPlusDerivable G 𝒟 X' P
  | r2 {X P : Finset V} (C : Finset V) : X ⊆ P → G.ancIn P X = P → TCPlusDerivable G 𝒟 X P →
      TCPlusDerivable G 𝒟 (PGIDHorizon.latProjCCompOfSet G (P \ X) X C)
        (latProjBlock G (P \ X) (PGIDHorizon.latProjCCompOfSet G (P \ X) X C))
  | r4 {X S₁ S₂ : Finset V} : Disjoint S₁ S₂ → NoCrossLatent G S₁ S₂ →
      (∀ v ∈ S₁, ∀ w ∈ S₂, G.dir w v → w ∈ X) → (∀ v ∈ S₂, ∀ w ∈ S₁, G.dir w v → w ∈ X) →
      TCPlusDerivable G 𝒟 X (S₁ ∪ S₂) →
      TCPlusDerivable G 𝒟 (openIdx G X (S₁ ∪ S₂) S₁) S₁ →
      TCPlusDerivable G 𝒟 (openIdx G X (S₁ ∪ S₂) S₂) S₂
  | r3 {A Mid L X : Finset V} : Disjoint A Mid → Disjoint A L → Disjoint Mid L →
      NoCrossLatent G A Mid → NoCrossLatent G A L → NoCrossLatent G Mid L →
      TCPlusDerivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (A ∪ Mid)) (A ∪ Mid) →
      TCPlusDerivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (Mid ∪ L)) (Mid ∪ L) →
      TCPlusDerivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) Mid) Mid →
      TCPlusDerivable G 𝒟 X (A ∪ Mid ∪ L)
  | hg {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Finset V} (X : Finset V)
      (𝒥 : Finset (Finset ι)) : BlockPartition G S →
      (∀ J ∈ 𝒥, TCPlusDerivable G 𝒟 (openIdx G X (Finset.univ.biUnion S) (J.biUnion S))
        (J.biUnion S)) →
      Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true) →
      TCPlusDerivable G 𝒟 X (Finset.univ.biUnion S)
  /-- **ADMG Gen-MCT** (Block Matrix-Chain Trace Rule on arbitrary semi-Markovian ADMGs). -/
  | genMCT {X_T P_T L M R S : Finset V} :
      X_T ⊆ P_T → L ⊆ P_T → M ⊆ P_T → R ⊆ P_T →
      Disjoint L M → Disjoint L R → Disjoint M R →
      NoCrossLatent G L M → NoCrossLatent G L R → NoCrossLatent G M R →
      NoCrossLatent G (P_T \ (L ∪ M ∪ R)) L →
      NoCrossLatent G (P_T \ (L ∪ M ∪ R)) M →
      NoCrossLatent G (P_T \ (L ∪ M ∪ R)) R →
      S ⊆ P_T \ (L ∪ M ∪ R) → Disjoint M X_T →
      (∀ u ∈ L, ∀ w ∈ R, ¬ G.dir u w) → (∀ u ∈ R, ∀ w ∈ L, ¬ G.dir u w) →
      (∀ u ∈ M, ∀ w ∈ L, ¬ G.dir u w) → (∀ u ∈ R, ∀ w ∈ M, ¬ G.dir u w) →
      (∀ u ∈ M, ∀ w ∈ P_T \ (L ∪ M ∪ R), ¬ G.dir u w) →
      (∀ p ∈ (P_T \ (L ∪ M ∪ R)) \ S, ∀ u ∈ M, ¬ G.dir p u) →
      Disjoint (interToU G L M) (interToU G L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) →
      Disjoint (extPaU G L L \ (S ∪ (Finset.univ \ P_T)))
               (extPaU G R (M ∪ R) \ (S ∪ (Finset.univ \ P_T))) →
      TCPlusDerivable G 𝒟 ((interToU G L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪ interToU G M R) (L ∪ M) →
      TCPlusDerivable G 𝒟 (interToU G R (P_T \ (L ∪ M ∪ R)) ∪ (R ∩ X_T)) (M ∪ R) →
      TCPlusDerivable G 𝒟
        ((interToU G L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪ (interToU G R (P_T \ (L ∪ M ∪ R)) ∪ (R ∩ X_T)))
        (L ∪ M ∪ R) →
      TCPlusDerivable G 𝒟 (X_T ∪ interToU G L M ∪ S) (P_T \ M) →
      TCPlusDerivable G 𝒟 X_T P_T

/-- A target `P_Y(X)` is **TCPlus-identifiable** if its atom `(X, V \ Y)` is `TCPlus`-derivable. -/
def TCPlusIdentifies (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V))
    (X Y : Finset V) : Prop :=
  TCPlusDerivable G 𝒟 X (Finset.univ \ Y)

/-- **Soundness of `TCPlus` (all semi-Markovian ADMGs, all finite domains):**
Every `TCPlus`-derivable atom `(X, P)` is p-g-identifiable! -/
theorem TCPlusDerivable.sound {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X P : Finset V} (h : TCPlusDerivable G 𝒟 X P) : PGIdentifiable G 𝒟 X (Finset.univ \ P) := by
  induction h with
  | @input p hp _ =>
    intro Dom M₁ M₂ _ _ heq obs
    rw [compl_compl']
    exact heq p hp obs
  | empty P =>
    intro Dom M₁ M₂ _ _ _ obs
    rw [QXY_empty_eq_one, QXY_empty_eq_one]
  | @canon_down X P hXP _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    rw [← QXY_canon M₁ hXP, ← QXY_canon M₂ hXP]
    exact ih Dom M₁ M₂ h₁ h₂ heq obs
  | @canon_up X P hXP _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    rw [QXY_canon M₁ hXP, QXY_canon M₂ hXP]
    exact ih Dom M₁ M₂ h₁ h₂ heq obs
  | @r1 X P X' hXP hX'X _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    rw [QXY_canon M₁ (hX'X.trans hXP), QXY_canon M₂ (hX'X.trans hXP),
      PGIDHorizon.QXY_subset_sdiff_anc M₁ hXP hX'X, PGIDHorizon.QXY_subset_sdiff_anc M₂ hXP hX'X]
    exact sumOver_congr (fun o _ => ih Dom M₁ M₂ h₁ h₂ heq o)
  | @r2 X P C hXP hanc _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    exact PGIDHorizon.QXY_latProj_ccompOfSet_eq_of_QXY_eq (C := C) h₁ h₂ hXP hanc
      (ih Dom M₁ M₂ h₁ h₂ heq) obs
  | @r4 X S₁ S₂ hdisj hlat h12 h21 _ _ ihT ih1 =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    have eT := ihT Dom M₁ M₂ h₁ h₂ heq obs
    have e1 := ih1 Dom M₁ M₂ h₁ h₂ heq obs
    rw [QXY_eq_block_mul_block M₁ hdisj hlat h12 h21,
      QXY_eq_block_mul_block M₂ hdisj hlat h12 h21] at eT
    have hpos : 0 < blockQ M₁ X (S₁ ∪ S₂) S₁ obs := M₁.QXY_pos_of_isPositive h₁ _ _ obs
    have e1' : blockQ M₁ X (S₁ ∪ S₂) S₁ obs = blockQ M₂ X (S₁ ∪ S₂) S₁ obs := e1
    show blockQ M₁ X (S₁ ∪ S₂) S₂ obs = blockQ M₂ X (S₁ ∪ S₂) S₂ obs
    rw [← e1'] at eT
    exact mul_left_cancel₀ (ne_of_gt hpos) eT
  | @r3 A Mid L X hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
    exact r3_PGIdentifiable 𝒟 hAM hAL hML lAM lAL lML ih1 ih2 ih3
  | @hg ι _ _ S X 𝒥 hP _ hr ih =>
    exact hg_PGIdentifiable hP 𝒟 X 𝒥 ih hr
  | @genMCT X_T P_T L M R S hX hL hM hR hLM hLR hMR lLM lLR lMR lWL lWM lWR
      hS hMX hnoLR hnoRL hnoML hnoRM hnoMW hnoWM hbvL hdisjP _ _ _ _ ihY ihX ihZ ihK =>
    exact admgGenMCT_PGIdentifiable hX hL hM hR hLM hLR hMR lLM lLR lMR lWL lWM lWR
      hS hMX hnoLR hnoRL hnoML hnoRM hnoMW hnoWM hbvL hdisjP ihY ihX ihZ ihK

/-- **Soundness of `TCPlusIdentifies` for general targets `P_Y(X)`.** -/
theorem TCPlusIdentifies.sound {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X Y : Finset V} (h : TCPlusIdentifies G 𝒟 X Y) : PGIdentifiable G 𝒟 X Y := by
  have := TCPlusDerivable.sound h
  rwa [compl_compl'] at this

/-- Every `TC`-derivable atom is `TCPlus`-derivable. -/
theorem TCDerivable.toTCPlus {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X P : Finset V} (h : TCDerivable G 𝒟 X P) : TCPlusDerivable G 𝒟 X P := by
  induction h with
  | input hp hd => exact TCPlusDerivable.input hp hd
  | empty P => exact TCPlusDerivable.empty P
  | canon_down hXP _ ih => exact TCPlusDerivable.canon_down hXP ih
  | canon_up hXP _ ih => exact TCPlusDerivable.canon_up hXP ih
  | r1 hXP hX'X _ ih => exact TCPlusDerivable.r1 hXP hX'X ih
  | r2 C hXP hanc _ ih => exact TCPlusDerivable.r2 C hXP hanc ih
  | r4 hd hl h12 h21 _ _ ihT ih1 => exact TCPlusDerivable.r4 hd hl h12 h21 ihT ih1
  | r3 hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
    exact TCPlusDerivable.r3 hAM hAL hML lAM lAL lML ih1 ih2 ih3
  | hg X 𝒥 hP _ hr ih => exact TCPlusDerivable.hg X 𝒥 hP ih hr

/-- Every `TC`-identifiable target is `TCPlus`-identifiable. -/
theorem TCIdentifies.toTCPlus {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X Y : Finset V} (h : TCIdentifies G 𝒟 X Y) : TCPlusIdentifies G 𝒟 X Y :=
  TCDerivable.toTCPlus h

/-- `TCPlus`-derivability is monotone in the input family `𝒟`. -/
theorem TCPlusDerivable.mono {G : SemiMarkovianGraph V U} {𝒟 𝒟' : Finset (Finset V × Finset V)}
    (hsub : 𝒟 ⊆ 𝒟') {X P : Finset V} (h : TCPlusDerivable G 𝒟 X P) : TCPlusDerivable G 𝒟' X P := by
  induction h with
  | input hp hd => exact TCPlusDerivable.input (hsub hp) hd
  | empty P => exact TCPlusDerivable.empty P
  | canon_down hXP _ ih => exact TCPlusDerivable.canon_down hXP ih
  | canon_up hXP _ ih => exact TCPlusDerivable.canon_up hXP ih
  | r1 hXP hX'X _ ih => exact TCPlusDerivable.r1 hXP hX'X ih
  | r2 C hXP hanc _ ih => exact TCPlusDerivable.r2 C hXP hanc ih
  | r4 hd hl h12 h21 _ _ ihT ih1 => exact TCPlusDerivable.r4 hd hl h12 h21 ihT ih1
  | r3 hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
    exact TCPlusDerivable.r3 hAM hAL hML lAM lAL lML ih1 ih2 ih3
  | hg X 𝒥 hP _ hr ih => exact TCPlusDerivable.hg X 𝒥 hP ih hr
  | genMCT hX hL hM hR hLM hLR hMR lLM lLR lMR lWL lWM lWR
      hS hMX hnoLR hnoRL hnoML hnoRM hnoMW hnoWM hbvL hdisjP _ _ _ _ ihY ihX ihZ ihK =>
    exact TCPlusDerivable.genMCT hX hL hM hR hLM hLR hMR lLM lLR lMR lWL lWM lWR
      hS hMX hnoLR hnoRL hnoML hnoRM hnoMW hnoWM hbvL hdisjP ihY ihX ihZ ihK

/-! ### Part 3: Strict Separation (`TCPlus ⊃ TC`) & Confounded 5-Node ADMG Witness -/

/-- Witness 1 (`[14]`): `G5`, `S4`, `T = P(E)` is `TCPlus`-identifiable (via `canon_down` + `genMCT`). -/
theorem g5_target_TCPlusIdentifies : TCPlusIdentifies G5 S4 {4} ∅ := by
  unfold TCPlusIdentifies
  have hU : (Finset.univ \ (∅ : Finset (Fin 5))) = Finset.univ := by decide
  rw [hU]
  have hY_in : TCPlusDerivable G5 S4 ({2} : Finset (Fin 5)) ({1, 2} : Finset (Fin 5)) := by
    have h := TCPlusDerivable.input (G := G5) (𝒟 := S4) (p := ({2}, {0, 3, 4})) (by decide) (by decide)
    convert h using 1; decide
  have hX_in : TCPlusDerivable G5 S4 ({3} : Finset (Fin 5)) ({2, 3} : Finset (Fin 5)) := by
    have h := TCPlusDerivable.input (G := G5) (𝒟 := S4) (p := ({3}, {0, 1, 4})) (by decide) (by decide)
    convert h using 1; decide
  have hZ_in : TCPlusDerivable G5 S4 ({3} : Finset (Fin 5)) ({1, 2, 3} : Finset (Fin 5)) := by
    have h := TCPlusDerivable.input (G := G5) (𝒟 := S4) (p := ({3}, {0, 4})) (by decide) (by decide)
    convert h using 1; decide
  have hK_in : TCPlusDerivable G5 S4 ({1, 4} : Finset (Fin 5)) ({0, 1, 3, 4} : Finset (Fin 5)) := by
    have h := TCPlusDerivable.input (G := G5) (𝒟 := S4) (p := ({1, 4}, {2})) (by decide) (by decide)
    convert h using 1; decide
  refine TCPlusDerivable.genMCT (L := {1}) (M := {2}) (R := {3}) (S := ∅)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (fun u => isEmptyElim u) (fun u => isEmptyElim u) (fun u => isEmptyElim u)
    (fun u => isEmptyElim u) (fun u => isEmptyElim u) (fun u => isEmptyElim u)
    (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) ?_ ?_ ?_ ?_
  · convert hY_in using 1 <;> decide
  · convert hX_in using 1 <;> decide
  · convert hZ_in using 1 <;> decide
  · convert hK_in using 1 <;> decide

/-- Witness 2 (`[18]`, `σ = 5, Known = ∅`): `G18_5`, `S4_18`, `T = P(E)` is `TCPlus`-identifiable. -/
theorem g18_5_target_TCPlusIdentifies : TCPlusIdentifies TCGenMCT.G18_5 TCGenMCT.S4_18 {4} ∅ := by
  unfold TCPlusIdentifies
  have hU : (Finset.univ \ (∅ : Finset (Fin 5))) = Finset.univ := by decide
  rw [hU]
  have hY_in : TCPlusDerivable TCGenMCT.G18_5 TCGenMCT.S4_18 ({2} : Finset (Fin 5)) ({1, 2} : Finset (Fin 5)) := by
    have h := TCPlusDerivable.input (G := TCGenMCT.G18_5) (𝒟 := TCGenMCT.S4_18)
      (p := ({2}, {0, 3, 4})) (by decide) (by decide)
    convert h using 1; decide
  have hX_in : TCPlusDerivable TCGenMCT.G18_5 TCGenMCT.S4_18 ({4} : Finset (Fin 5)) ({2, 4} : Finset (Fin 5)) := by
    have h := TCPlusDerivable.input (G := TCGenMCT.G18_5) (𝒟 := TCGenMCT.S4_18)
      (p := ({4}, {0, 1, 3})) (by decide) (by decide)
    convert h using 1; decide
  have hZ_in : TCPlusDerivable TCGenMCT.G18_5 TCGenMCT.S4_18 ({4} : Finset (Fin 5)) ({1, 2, 4} : Finset (Fin 5)) := by
    have h := TCPlusDerivable.input (G := TCGenMCT.G18_5) (𝒟 := TCGenMCT.S4_18)
      (p := ({4}, {0, 3})) (by decide) (by decide)
    convert h using 1; decide
  have hK_in : TCPlusDerivable TCGenMCT.G18_5 TCGenMCT.S4_18 ({1, 4} : Finset (Fin 5)) ({0, 1, 3, 4} : Finset (Fin 5)) := by
    have h := TCPlusDerivable.input (G := TCGenMCT.G18_5) (𝒟 := TCGenMCT.S4_18)
      (p := ({1, 4}, {2})) (by decide) (by decide)
    convert h using 1; decide
  refine TCPlusDerivable.genMCT (L := {1}) (M := {2}) (R := {4}) (S := ∅)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (fun u => isEmptyElim u) (fun u => isEmptyElim u) (fun u => isEmptyElim u)
    (fun u => isEmptyElim u) (fun u => isEmptyElim u) (fun u => isEmptyElim u)
    (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) ?_ ?_ ?_ ?_
  · convert hY_in using 1 <;> decide
  · convert hX_in using 1 <;> decide
  · convert hZ_in using 1 <;> decide
  · convert hK_in using 1 <;> decide

/-- **Strict Separation Theorem (`tcPlus_strictly_stronger_than_tc`):**
`TCPlus := TC + ADMG Gen-MCT` is strictly stronger than `TC` (even on purely Markovian DAGs)! -/
theorem tcPlus_strictly_stronger_than_tc :
    ∃ (V U : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype U) (_ : DecidableEq U)
      (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V),
      TCPlusIdentifies G 𝒟 X Y ∧ ¬ TCIdentifies G 𝒟 X Y :=
  ⟨Fin 5, Empty, inferInstance, inferInstance, inferInstance, inferInstance,
    G5, S4, {4}, ∅, g5_target_TCPlusIdentifies, g5_target_not_TCIdentifies⟩

/-- **Confounded 5-Node Semi-Markovian ADMG (`G5_conf`):**
Same directed edges as `G5` (`A→B, A→D, B→C, C→D, D→E`) **plus a hidden confounder `A ↔ E`**
connecting the root `0` (`A`) and the target `4` (`E`) inside block `W = {0, 4}`! -/
def G5_conf : SemiMarkovianGraph (Fin 5) Unit where
  dir := G5.dir
  decDir := G5.decDir
  acyclic := G5.acyclic
  uChild₁ _ := 0
  uChild₂ _ := 4
  uChild_ne _ := by decide

/-- **Confounded ADMG `TCPlus` Witness (`g5_conf_target_TCPlusIdentifies`):**
Even with the hidden confounder `A ↔ E`, the 4 premises `S4` derive `P(E)` in `TCPlus`! -/
theorem g5_conf_target_TCPlusIdentifies : TCPlusIdentifies G5_conf S4 {4} ∅ := by
  unfold TCPlusIdentifies
  have hU : (Finset.univ \ (∅ : Finset (Fin 5))) = Finset.univ := by decide
  rw [hU]
  have hY_in : TCPlusDerivable G5_conf S4 ({2} : Finset (Fin 5)) ({1, 2} : Finset (Fin 5)) := by
    have h := TCPlusDerivable.input (G := G5_conf) (𝒟 := S4) (p := ({2}, {0, 3, 4})) (by decide) (by decide)
    convert h using 1; decide
  have hX_in : TCPlusDerivable G5_conf S4 ({3} : Finset (Fin 5)) ({2, 3} : Finset (Fin 5)) := by
    have h := TCPlusDerivable.input (G := G5_conf) (𝒟 := S4) (p := ({3}, {0, 1, 4})) (by decide) (by decide)
    convert h using 1; decide
  have hZ_in : TCPlusDerivable G5_conf S4 ({3} : Finset (Fin 5)) ({1, 2, 3} : Finset (Fin 5)) := by
    have h := TCPlusDerivable.input (G := G5_conf) (𝒟 := S4) (p := ({3}, {0, 4})) (by decide) (by decide)
    convert h using 1; decide
  have hK_in : TCPlusDerivable G5_conf S4 ({1, 4} : Finset (Fin 5)) ({0, 1, 3, 4} : Finset (Fin 5)) := by
    have h := TCPlusDerivable.input (G := G5_conf) (𝒟 := S4) (p := ({1, 4}, {2})) (by decide) (by decide)
    convert h using 1; decide
  have hnoLat1 : NoCrossLatent G5_conf {1} {2} := by
    rintro ⟨⟩ ⟨⟨a, ha, hua⟩, _⟩
    simp only [Finset.mem_singleton] at ha; subst ha
    simp only [SemiMarkovianGraph.uHasChild, G5_conf] at hua; exact absurd hua (by decide)
  have hnoLat2 : NoCrossLatent G5_conf {1} {3} := by
    rintro ⟨⟩ ⟨⟨a, ha, hua⟩, _⟩
    simp only [Finset.mem_singleton] at ha; subst ha
    simp only [SemiMarkovianGraph.uHasChild, G5_conf] at hua; exact absurd hua (by decide)
  have hnoLat3 : NoCrossLatent G5_conf {2} {3} := by
    rintro ⟨⟩ ⟨⟨a, ha, hua⟩, _⟩
    simp only [Finset.mem_singleton] at ha; subst ha
    simp only [SemiMarkovianGraph.uHasChild, G5_conf] at hua; exact absurd hua (by decide)
  have hnoLat4 : NoCrossLatent G5_conf (Finset.univ \ ({1} ∪ {2} ∪ {3})) {1} := by
    rintro ⟨⟩ ⟨_, ⟨b, hb, hub⟩⟩
    simp only [Finset.mem_singleton] at hb; subst hb
    simp only [SemiMarkovianGraph.uHasChild, G5_conf] at hub; exact absurd hub (by decide)
  have hnoLat5 : NoCrossLatent G5_conf (Finset.univ \ ({1} ∪ {2} ∪ {3})) {2} := by
    rintro ⟨⟩ ⟨_, ⟨b, hb, hub⟩⟩
    simp only [Finset.mem_singleton] at hb; subst hb
    simp only [SemiMarkovianGraph.uHasChild, G5_conf] at hub; exact absurd hub (by decide)
  have hnoLat6 : NoCrossLatent G5_conf (Finset.univ \ ({1} ∪ {2} ∪ {3})) {3} := by
    rintro ⟨⟩ ⟨_, ⟨b, hb, hub⟩⟩
    simp only [Finset.mem_singleton] at hb; subst hb
    simp only [SemiMarkovianGraph.uHasChild, G5_conf] at hub; exact absurd hub (by decide)
  refine TCPlusDerivable.genMCT (L := {1}) (M := {2}) (R := {3}) (S := ∅)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    hnoLat1 hnoLat2 hnoLat3 hnoLat4 hnoLat5 hnoLat6
    (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) ?_ ?_ ?_ ?_
  · convert hY_in using 1 <;> decide
  · convert hX_in using 1 <;> decide
  · convert hZ_in using 1 <;> decide
  · convert hK_in using 1 <;> decide

/-- **Confounded ADMG All-Models Identifiability (`g5_conf_target_PGIdentifiable`):**
`P(E)` is all-models identifiable from `S4` on `G5_conf` even with hidden confounder `A ↔ E`! -/
theorem g5_conf_target_PGIdentifiable : PGIdentifiable G5_conf S4 {4} ∅ :=
  TCPlusIdentifies.sound g5_conf_target_TCPlusIdentifies

end TCPlus
end Causality
