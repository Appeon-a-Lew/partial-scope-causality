import Causality.TCADMGCCompSpan

/-!
# Full `σ_c = 1` Completeness of the Transfer Calculus on ALL Semi-Markovian ADMGs

Proves full multi-input `σ_c = 1` completeness on **every** finite semi-Markovian ADMG `G`
(of arbitrary size, topology, and bidirected structure) with **any** full c-component `S`
(of arbitrary size `|S| ≥ 1`):

## Headline Theorems
1. **`admg_singleInput_sigmaOne_complete`**:
   For every semi-Markovian ADMG `G`, every full c-component `S` (`G.IsSingleCComp S`,
   `NoCrossLatent G S (univ \ S)`), every single input `(X_E, P_E)` (`X_E ⊆ P_E`), and every
   target `(X_T, P_T)` (`X_T ⊆ P_T`, `S ⊆ G.ancIn P_T X_T`):
   `PGIdentifiable G (insert (X_E, univ \ P_E) (outsideCfactors S)) X_T (univ \ P_T) →`
   `TCDerivable G (insert (X_E, univ \ P_E) (outsideCfactors S)) X_T P_T`.
2. **`admg_sigma_one_complete_all`**:
   For every semi-Markovian ADMG `G`, every full c-component `S`, every disjoint input family `𝒟`
   deriving all outside c-factors `outsideCfactors S`, and every target `(X_T, P_T)` (`X_T ⊆ P_T`)
   with `S ⊆ G.ancIn P_T X_T ∨ Disjoint (G.ancIn P_T X_T) S`:
   `PGIdentifiable G 𝒟 X_T (univ \ P_T) ↔ TCDerivable G 𝒟 X_T P_T`.

## Proof Architecture
1. **Multi-input disjunction** (`TCADMGDisjunction`): reduces full multi-input `σ_c = 1` to
   single-input `insert (X_E, univ \ P_E) (outsideCfactors S)` and eliminates partial `S`-coverage
   (`¬ S ⊆ G.ancIn P_E X_E`) in 10 lines via `admg_sigma_one_disjunction_semantic`.
2. **External-latent explicitization** (`TCADMGExplicitization`): lifts `PGIdentifiable` from `G`
   to `G_ex G S` (Markovian outside `S* := liftX G S S`) and projects `SingleDerivesSet` on
   `G_ex_DAG G S` back to `TCDerivable` on `G`.
3. **Set-seeded `r4CompSet` normalization & `(O1)–(O4)` dichotomy** (`boundary_obstruction_dichotomy_set`):
   exact generalization of `TCBoundaryTheorem.boundary_obstruction_dichotomy_orig` from `{v}` to `S*`.
4. **C-component Walsh span + universal clamping walk** (`TCADMGCCompSpan` + `TCWalkEngine` +
   `TCSigmaOneCompleteAllDAGs`): initializes `WalkInv` / `WalkInvMulti` at `Touched₀ := S*` and
   refutes `(O1)`, `(O2)`, `(O3)` (`b ∈ S*` via `refute_O3_in_S`, `b ∉ S*` via `refute_O3_of_walk`),
   and `(O4)` (via `refute_O4_general`).
-/

open scoped BigOperators

namespace Causality
namespace TCADMGSigmaOneComplete

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness
open TCSupport TCSigmaOneDisjunction TCSingleInputSigmaOne TCBoundaryTheorem
open TCPolyEvalSpan TCTreeClamping TCWalkEngine TCSigmaOneCompleteAllDAGs
open TCADMGDisjunction TCADMGExplicitization TCADMGCCompSpan
open GenericID GenericID.Criterion GenericID.Realisability

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-! ### Part 1: Set-Seeded `r4CompSet` Lemmas & Boundary Obstruction Dichotomy -/

section SetDichotomy

variable (G : SemiMarkovianGraph V U)

lemma r4CompSet_cross_open {X P S_star : Finset V} :
    let R := r4CompSet G X P S_star
    (∀ a ∈ P \ R, ∀ b ∈ R, G.dir b a → b ∈ X) ∧
    (∀ a ∈ R, ∀ b ∈ P \ R, G.dir b a → b ∈ X) := by
  classical
  intro R
  constructor
  · intro a ha b hb hdir
    by_contra hbX
    obtain ⟨haP, haNotR⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨hbP, s, hsS, hsb⟩ := mem_r4CompSet_iff.mp hb
    exact haNotR (mem_r4CompSet_iff.mpr ⟨haP, s, hsS,
      Relation.ReflTransGen.tail hsb (Or.inl ⟨hbP, haP, hbX, hdir⟩)⟩)
  · intro a ha b hb hdir
    by_contra hbX
    obtain ⟨hbP, hbNotR⟩ := Finset.mem_sdiff.mp hb
    obtain ⟨haP, s, hsS, hsa⟩ := mem_r4CompSet_iff.mp ha
    exact hbNotR (mem_r4CompSet_iff.mpr ⟨hbP, s, hsS,
      Relation.ReflTransGen.tail hsa (Or.inr ⟨hbP, haP, hbX, hdir⟩)⟩)

lemma ancIn_r4CompSet_eq {X P S_star : Finset V} (hcan : G.ancIn P X = P) :
    G.ancIn (r4CompSet G X P S_star) (X ∩ r4CompSet G X P S_star) = r4CompSet G X P S_star := by
  classical
  set R := r4CompSet G X P S_star
  have hRP : R ⊆ P := r4CompSet_subset
  apply Finset.Subset.antisymm (G.ancIn_subset _ _)
  intro w hwR
  have hwAnc : w ∈ G.ancIn P X := hcan.symm ▸ hRP hwR
  rcases G.mem_ancIn_iff.mp hwAnc with ⟨x, hx, _, hpath⟩
  have hxX : x ∈ X := (Finset.mem_inter.mp hx).1
  have hreach : ∀ a, Relation.ReflTransGen (G.dirIn P) a x → a ∈ R → a ∈ G.ancIn R (X ∩ R) := by
    intro a hp
    refine Relation.ReflTransGen.head_induction_on hp ?_ ?_
    · intro hxR
      exact G.subset_ancIn Finset.inter_subset_right (Finset.mem_inter.mpr ⟨hxX, hxR⟩)
    · intro p q hpq _ ih hpR
      by_cases hpX : p ∈ X
      · exact G.subset_ancIn Finset.inter_subset_right (Finset.mem_inter.mpr ⟨hpX, hpR⟩)
      · obtain ⟨_, s, hsS, hsp⟩ := mem_r4CompSet_iff.mp hpR
        have hsq : Relation.ReflTransGen (r4Adj G X P) s q :=
          Relation.ReflTransGen.tail hsp (Or.inl ⟨hpq.1, hpq.2.1, hpX, hpq.2.2⟩)
        have hqR : q ∈ R := mem_r4CompSet_iff.mpr ⟨hpq.2.1, s, hsS, hsq⟩
        exact G.ancIn_closed hpR (ih hqR) hpq.2.2
  exact hreach w hpath hwR

lemma r4CompSet_idem {X P S_star : Finset V} :
    r4CompSet G (X ∩ r4CompSet G X P S_star) (r4CompSet G X P S_star) S_star =
      r4CompSet G X P S_star := by
  classical
  set R := r4CompSet G X P S_star
  apply Finset.Subset.antisymm r4CompSet_subset
  intro w hwR
  obtain ⟨_, s, hsS, hsw⟩ := mem_r4CompSet_iff.mp hwR
  refine mem_r4CompSet_iff.mpr ⟨hwR, s, hsS, ?_⟩
  have hlift : ∀ a, Relation.ReflTransGen (r4Adj G X P) s a → a ∈ R →
      Relation.ReflTransGen (r4Adj G (X ∩ R) R) s a := by
    intro a hp; induction hp with
    | refl => intro _; exact Relation.ReflTransGen.refl
    | @tail c d hsc hcd ih =>
      intro hdR
      have hcR : c ∈ R := mem_r4CompSet_iff.mpr ⟨by rcases hcd with h | h; exact h.1; exact h.2.1,
        s, hsS, hsc⟩
      have hstep : r4Adj G (X ∩ R) R c d := by
        rcases hcd with ⟨_, _, hcNot, hdir⟩ | ⟨_, _, hdNot, hdir⟩
        · exact Or.inl ⟨hcR, hdR, fun h => hcNot (Finset.mem_inter.mp h).1, hdir⟩
        · exact Or.inr ⟨hdR, hcR, fun h => hdNot (Finset.mem_inter.mp h).1, hdir⟩
      exact Relation.ReflTransGen.tail (ih hcR) hstep
  exact hlift w hsw hwR

lemma singleReachSet_safeR1_r4 {S_star X_E P_E X P X_B : Finset V}
    (hreach : SingleReachSet G S_star X_E P_E X P) (hXP : X ⊆ P) (hXB : X_B ⊆ X)
    (hSanc : S_star ⊆ G.ancIn P X_B) :
    let P₁ := G.ancIn P X_B
    let X₁ := X ∩ P₁
    let P₂ := r4CompSet G X₁ P₁ S_star
    let X₂ := X₁ ∩ P₂
    SingleReachSet G S_star X_E P_E X₂ P₂ := by
  intro P₁ X₁ P₂ X₂
  have h1 : SingleReachSet G S_star X_E P_E X₁ P₁ := by
    have hX1X : X₁ ⊆ X := Finset.inter_subset_left
    have hanc : G.ancIn P X₁ = P₁ := by
      apply Finset.Subset.antisymm
      · intro w hw
        rcases G.mem_ancIn_iff.mp hw with ⟨y, hy, _, hpath⟩
        have hyP1 : y ∈ P₁ := (Finset.mem_inter.mp (Finset.mem_inter.mp hy).1).2
        have hlift : ∀ a, Relation.ReflTransGen (G.dirIn P) a y → a ∈ P₁ := by
          intro a hp
          refine Relation.ReflTransGen.head_induction_on hp hyP1 ?_
          intro p q hpq _ ih
          exact G.ancIn_closed hpq.1 ih hpq.2.2
        exact hlift w hpath
      · exact G.ancIn_mono_right P (fun w hw =>
          Finset.mem_inter.mpr ⟨hXB hw, G.subset_ancIn (hXB.trans hXP) hw⟩)
    rw [← hanc]
    exact SingleReachSet.r1_canon hreach hX1X (hanc ▸ hSanc)
  exact SingleReachSet.r4_step h1

/-- **Set-Seeded Boundary Obstruction Dichotomy (`boundary_obstruction_dichotomy_set`):**
Exact generalization of `TCBoundaryTheorem.boundary_obstruction_dichotomy_orig` from `{v}` to
any nonempty seed set `S_star`! -/
theorem boundary_obstruction_dichotomy_set {S_star X_E P_E X_T P_T : Finset V}
    (hXE : X_E ⊆ P_E) (hXT : X_T ⊆ P_T)
    (hSE : S_star ⊆ P_E) (hST : S_star ⊆ P_T)
    (hcanE : G.ancIn P_E X_E = P_E) (hcanT : G.ancIn P_T X_T = P_T)
    (hr4E : r4CompSet G X_E P_E S_star = P_E)
    (hnot : ¬ SingleDerivesSet G S_star X_E P_E X_T P_T) :
    let B := r4CompSet G (X_E ∩ P_T) (P_E ∩ P_T) S_star
    let W_B := B \ X_E
    let X_B := B ∩ X_E
    (∃ w ∈ W_B, w ∈ X_T) ∨
    (∃ w ∈ W_B, ∃ u ∈ P_T \ P_E, G.dir w u) ∨
    (∃ q ∈ (P_E \ X_E) \ P_T, ∃ b ∈ B, G.dir q b) ∨
    (∃ X' P' : Finset V,
      X' ⊆ P' ∧
      P' ⊆ P_E ∧
      X' = X_E ∩ P' ∧
      B ⊆ P' ∧
      G.ancIn P' X_B = P' ∧
      r4CompSet G X' P' S_star = P' ∧
      G.ancIn B X_B = B ∧
      B ⊆ P_T ∧
      W_B ⊆ P_T \ X_T ∧
      (∀ w ∈ W_B, ∀ u ∈ P_T, G.dir w u → u ∈ B) ∧
      (∀ b ∈ B, ∀ q ∈ P_E \ X_E, G.dir q b → q ∈ B) ∧
      let P_out := P' \ B
      let X_out := X' \ B
      let K := X_out ∩ paSet G B
      let A_ent := P_out.filter (fun a => ∃ w ∈ W_B, G.dir w a)
      P_out.Nonempty ∧
      A_ent.Nonempty ∧
      Disjoint P_T A_ent ∧
      (∀ u ∈ P_out \ K, ∃ c ∈ P_out, G.dir u c) ∧
      (∀ u ∈ P_out, ∃ a ∈ A_ent, Relation.ReflTransGen (r4Adj G X_out P_out) u a)) := by
  classical
  intro B W_B X_B
  by_cases hO1 : ∃ w ∈ W_B, w ∈ X_T
  · exact Or.inl hO1
  by_cases hO2 : ∃ w ∈ W_B, ∃ u ∈ P_T \ P_E, G.dir w u
  · exact Or.inr (Or.inl hO2)
  by_cases hO3 : ∃ q ∈ (P_E \ X_E) \ P_T, ∃ b ∈ B, G.dir q b
  · exact Or.inr (Or.inr (Or.inl hO3))
  right; right; right
  push Not at hO1 hO2 hO3
  have hSB : S_star ⊆ B := subset_r4CompSet (Finset.subset_inter hSE hST)
  have hB_sub_PE : B ⊆ P_E := r4CompSet_subset.trans Finset.inter_subset_left
  have hB_sub_PT : B ⊆ P_T := r4CompSet_subset.trans Finset.inter_subset_right
  have hWB_sub_WT : W_B ⊆ P_T \ X_T := fun w hw =>
    Finset.mem_sdiff.mpr ⟨hB_sub_PT (Finset.mem_sdiff.mp hw).1, hO1 w hw⟩
  have hch_WB : ∀ w ∈ W_B, ∀ u ∈ P_T, G.dir w u → u ∈ B := by
    intro w hw u huPT hdir
    have hwB : w ∈ B := (Finset.mem_sdiff.mp hw).1
    have hwXE : w ∉ X_E := (Finset.mem_sdiff.mp hw).2
    have huPE : u ∈ P_E := by
      by_contra huNot
      exact hO2 w hw u (Finset.mem_sdiff.mpr ⟨huPT, huNot⟩) hdir
    obtain ⟨_, s, hsS, hsw⟩ := mem_r4CompSet_iff.mp hwB
    have hsu : Relation.ReflTransGen (r4Adj G (X_E ∩ P_T) (P_E ∩ P_T)) s u :=
      Relation.ReflTransGen.tail hsw (Or.inl ⟨Finset.mem_inter.mpr ⟨hB_sub_PE hwB, hB_sub_PT hwB⟩,
        Finset.mem_inter.mpr ⟨huPE, huPT⟩, fun h => hwXE (Finset.mem_inter.mp h).1, hdir⟩)
    exact mem_r4CompSet_iff.mpr ⟨Finset.mem_inter.mpr ⟨huPE, huPT⟩, s, hsS, hsu⟩
  have hno_WE_to_B : ∀ b ∈ B, ∀ q ∈ P_E \ X_E, G.dir q b → q ∈ B := by
    intro b hbB q hq hdir
    obtain ⟨hqPE, hqNotXE⟩ := Finset.mem_sdiff.mp hq
    have hqPT : q ∈ P_T := by
      by_contra hqNotPT
      exact hO3 q (Finset.mem_sdiff.mpr ⟨hq, hqNotPT⟩) b hbB hdir
    obtain ⟨_, s, hsS, hsb⟩ := mem_r4CompSet_iff.mp hbB
    have hsq : Relation.ReflTransGen (r4Adj G (X_E ∩ P_T) (P_E ∩ P_T)) s q :=
      Relation.ReflTransGen.tail hsb (Or.inr ⟨Finset.mem_inter.mpr ⟨hqPE, hqPT⟩,
        Finset.mem_inter.mpr ⟨hB_sub_PE hbB, hB_sub_PT hbB⟩,
        fun h => hqNotXE (Finset.mem_inter.mp h).1, hdir⟩)
    exact mem_r4CompSet_iff.mpr ⟨Finset.mem_inter.mpr ⟨hqPE, hqPT⟩, s, hsS, hsq⟩
  have hcanB : G.ancIn B X_B = B := by
    apply Finset.Subset.antisymm (G.ancIn_subset _ _)
    intro b hbB
    have hbAncT : b ∈ G.ancIn P_T X_T := hcanT.symm ▸ hB_sub_PT hbB
    rcases G.mem_ancIn_iff.mp hbAncT with ⟨x, hx, _, hpath⟩
    have hxXT : x ∈ X_T := (Finset.mem_inter.mp hx).1
    have hreach : ∀ a, Relation.ReflTransGen (G.dirIn P_T) a x → a ∈ B → a ∈ G.ancIn B X_B := by
      intro a hp
      refine Relation.ReflTransGen.head_induction_on hp ?_ ?_
      · intro hxB
        have hxXE : x ∈ X_E := by
          by_contra hxNot
          exact hO1 x (Finset.mem_sdiff.mpr ⟨hxB, hxNot⟩) hxXT
        exact G.subset_ancIn Finset.inter_subset_left (Finset.mem_inter.mpr ⟨hxB, hxXE⟩)
      · intro p q hpq _ ih hpB
        by_cases hpXE : p ∈ X_E
        · exact G.subset_ancIn Finset.inter_subset_left (Finset.mem_inter.mpr ⟨hpB, hpXE⟩)
        · have hqB : q ∈ B := hch_WB p (Finset.mem_sdiff.mpr ⟨hpB, hpXE⟩) q hpq.2.1 hpq.2.2
          exact G.ancIn_closed hpB (ih hqB) hpq.2.2
    exact hreach b hpath hbB
  have hopenB : openIdx G X_T P_T B ⊆ X_B := by
    intro w hw
    simp only [openIdx, paSet, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_sdiff] at hw
    obtain ⟨hwB, hwXT | ⟨u, ⟨huPT, huNotB⟩, hdir⟩⟩ := hw
    · refine Finset.mem_inter.mpr ⟨hwB, ?_⟩
      by_contra hwNot; exact hO1 w (Finset.mem_sdiff.mpr ⟨hwB, hwNot⟩) hwXT
    · refine Finset.mem_inter.mpr ⟨hwB, ?_⟩
      by_contra hwNot; exact huNotB (hch_WB w (Finset.mem_sdiff.mpr ⟨hwB, hwNot⟩) u huPT hdir)
  -- Step-1 fixed point `(X', P')` by strong induction on `P'.card`!
  have hex_min : ∃ X' P' : Finset V,
      SingleReachSet G S_star X_E P_E X' P' ∧ X' ⊆ P' ∧ P' ⊆ P_E ∧ X' = X_E ∩ P' ∧
      B ⊆ P' ∧ G.ancIn P' X' = P' ∧ r4CompSet G X' P' S_star = P' ∧
      G.ancIn P' X_B = P' := by
    have haux : ∀ n : ℕ, ∀ X' P' : Finset V, P'.card = n →
        SingleReachSet G S_star X_E P_E X' P' → X' ⊆ P' → P' ⊆ P_E → X' = X_E ∩ P' →
        B ⊆ P' → G.ancIn P' X' = P' → r4CompSet G X' P' S_star = P' →
        ∃ X'' P'' : Finset V,
          SingleReachSet G S_star X_E P_E X'' P'' ∧ X'' ⊆ P'' ∧ P'' ⊆ P_E ∧ X'' = X_E ∩ P'' ∧
          B ⊆ P'' ∧ G.ancIn P'' X'' = P'' ∧ r4CompSet G X'' P'' S_star = P'' ∧
          G.ancIn P'' X_B = P'' := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro X' P' hn hreach hX'P' hP'PE hX'eq hBP' hcan' hr4'
        by_cases hfix : G.ancIn P' X_B = P'
        · exact ⟨X', P', hreach, hX'P', hP'PE, hX'eq, hBP', hcan', hr4', hfix⟩
        · set P₁ := G.ancIn P' X_B
          set X₁ := X' ∩ P₁
          set P₂ := r4CompSet G X₁ P₁ S_star
          set X₂ := X₁ ∩ P₂
          have hXB_X' : X_B ⊆ X' := by
            rw [hX'eq]; intro w hw
            exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).2, hBP' (Finset.mem_inter.mp hw).1⟩
          have hB_P1 : B ⊆ P₁ := by
            intro w hw
            have h1 : w ∈ G.ancIn B X_B := hcanB.symm ▸ hw
            rcases G.mem_ancIn_iff.mp h1 with ⟨y, hy, _, hpath⟩
            have hlift : ∀ a b, Relation.ReflTransGen (G.dirIn B) a b →
                Relation.ReflTransGen (G.dirIn P') a b := by
              intro a b hp; induction hp with
              | refl => exact Relation.ReflTransGen.refl
              | @tail c d _ hcd ihp => exact Relation.ReflTransGen.tail ihp ⟨hBP' hcd.1, hBP' hcd.2.1, hcd.2.2⟩
            exact G.mem_ancIn_iff.mpr ⟨y, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1,
              hBP' (Finset.mem_inter.mp hy).2⟩, hBP' hw, hlift w y hpath⟩
          have hSP1 : S_star ⊆ P₁ := hSB.trans hB_P1
          have hB_P2 : B ⊆ P₂ := by
            intro w hw
            obtain ⟨_, s, hsS, hsw⟩ := mem_r4CompSet_iff.mp hw
            refine mem_r4CompSet_iff.mpr ⟨hB_P1 hw, s, hsS, ?_⟩
            have hlift : ∀ a, Relation.ReflTransGen (r4Adj G (X_E ∩ P_T) (P_E ∩ P_T)) s a →
                a ∈ B → Relation.ReflTransGen (r4Adj G X₁ P₁) s a := by
              intro a hp; induction hp with
              | refl => intro _; exact Relation.ReflTransGen.refl
              | @tail c d hsc hcd ihp =>
                intro hdB
                have hcB : c ∈ B := mem_r4CompSet_iff.mpr ⟨by
                  rcases hcd with h | h; exact h.1; exact h.2.1, s, hsS, hsc⟩
                have hstep : r4Adj G X₁ P₁ c d := by
                  rcases hcd with ⟨_, _, hcNot, hdir⟩ | ⟨_, _, hdNot, hdir⟩
                  · exact Or.inl ⟨hB_P1 hcB, hB_P1 hdB, fun h => hcNot (Finset.mem_inter.mpr
                      ⟨(Finset.mem_inter.mp (hX'eq ▸ (Finset.mem_inter.mp h).1)).1, hB_sub_PT hcB⟩), hdir⟩
                  · exact Or.inr ⟨hB_P1 hdB, hB_P1 hcB, fun h => hdNot (Finset.mem_inter.mpr
                      ⟨(Finset.mem_inter.mp (hX'eq ▸ (Finset.mem_inter.mp h).1)).1, hB_sub_PT hdB⟩), hdir⟩
                exact Relation.ReflTransGen.tail (ihp hcB) hstep
            exact hlift w hsw hw
          have hP2_sub_P1 : P₂ ⊆ P₁ := r4CompSet_subset
          have hP1_sub_P' : P₁ ⊆ P' := G.ancIn_subset _ _
          have hP2_lt : P₂.card < n := by
            rw [← hn]
            have h1 : P₂.card ≤ P₁.card := Finset.card_le_card hP2_sub_P1
            have h2 : P₁.card < P'.card := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨hP1_sub_P', hfix⟩)
            omega
          have hreach2 : SingleReachSet G S_star X_E P_E X₂ P₂ :=
            singleReachSet_safeR1_r4 G hreach hX'P' hXB_X' hSP1
          have hX2_eq : X₂ = X_E ∩ P₂ := by
            ext w; simp only [X₂, X₁, Finset.mem_inter]
            constructor
            · rintro ⟨⟨hwX', _⟩, hwP2⟩
              exact ⟨(Finset.mem_inter.mp (hX'eq ▸ hwX')).1, hwP2⟩
            · rintro ⟨hwXE, hwP2⟩
              exact ⟨⟨hX'eq.symm ▸ Finset.mem_inter.mpr ⟨hwXE, hP1_sub_P' (hP2_sub_P1 hwP2)⟩,
                hP2_sub_P1 hwP2⟩, hwP2⟩
          have hcan2 : G.ancIn P₂ X₂ = P₂ := by
            apply Finset.Subset.antisymm (G.ancIn_subset _ _)
            intro w hwP2
            have hwP1 : w ∈ G.ancIn P' X_B := hP2_sub_P1 hwP2
            rcases G.mem_ancIn_iff.mp hwP1 with ⟨x, hx, _, hpath⟩
            have hxXB : x ∈ X_B := (Finset.mem_inter.mp hx).1
            have hreachX2 : ∀ a, Relation.ReflTransGen (G.dirIn P') a x → a ∈ P₂ → a ∈ G.ancIn P₂ X₂ := by
              intro a hp
              refine Relation.ReflTransGen.head_induction_on hp ?_ ?_
              · intro hxP2
                have hxX2 : x ∈ X₂ := hX2_eq.symm ▸ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxXB).2, hxP2⟩
                exact G.subset_ancIn Finset.inter_subset_right hxX2
              · intro p q hpq hqx ihp hpP2
                by_cases hpX2 : p ∈ X₂
                · exact G.subset_ancIn Finset.inter_subset_right hpX2
                · have hqP1 : q ∈ P₁ := G.mem_ancIn_iff.mpr ⟨x, hx, hpq.2.1, hqx⟩
                  have hpNotX1 : p ∉ X₁ := fun h => hpX2 (Finset.mem_inter.mpr ⟨h, hpP2⟩)
                  obtain ⟨_, s, hsS, hsp⟩ := mem_r4CompSet_iff.mp hpP2
                  have hsq : Relation.ReflTransGen (r4Adj G X₁ P₁) s q :=
                    Relation.ReflTransGen.tail hsp (Or.inl ⟨hP2_sub_P1 hpP2, hqP1, hpNotX1, hpq.2.2⟩)
                  have hqP2 : q ∈ P₂ := mem_r4CompSet_iff.mpr ⟨hqP1, s, hsS, hsq⟩
                  exact G.ancIn_closed hpP2 (ihp hqP2) hpq.2.2
            exact hreachX2 w hpath hwP2
          have hr4_2 : r4CompSet G X₂ P₂ S_star = P₂ := r4CompSet_idem G
          exact ih P₂.card hP2_lt X₂ P₂ rfl hreach2 Finset.inter_subset_right
            (hP2_sub_P1.trans (hP1_sub_P'.trans hP'PE)) hX2_eq hB_P2 hcan2 hr4_2
    exact haux P_E.card X_E P_E rfl SingleReachSet.base hXE Finset.Subset.rfl
      (Finset.inter_eq_left.mpr hXE).symm hB_sub_PE hcanE hr4E
  obtain ⟨X', P', hreach, hX'P', hP'PE, hX'eq, hBP', hcan', hr4', hancXB⟩ := hex_min
  set P_out := P' \ B
  set X_out := X' \ B
  set K := X_out ∩ paSet G B
  set A_ent := P_out.filter (fun a => ∃ w ∈ W_B, G.dir w a)
  have hPout_ne : P_out.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hPB : P' = B := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp) hBP'
    apply hnot
    refine ⟨X', P', hreach, hPB ▸ hB_sub_PT, ?_⟩
    rw [hPB]
    have hX'XB : X' = X_B := by rw [hX'eq, hPB, Finset.inter_comm]
    rw [hX'XB]; exact hopenB
  have hdisj_PT_A : Disjoint P_T A_ent := by
    rw [Finset.disjoint_left]; intro a haPT haA
    obtain ⟨haOut, w, hwWB, hwa⟩ := Finset.mem_filter.mp haA
    exact (Finset.mem_sdiff.mp haOut).2 (hch_WB w hwWB a haPT hwa)
  have hchild_out : ∀ u ∈ P_out \ K, ∃ c ∈ P_out, G.dir u c := by
    intro u hu
    obtain ⟨huOut, huNotK⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨huP', huNotB⟩ := Finset.mem_sdiff.mp huOut
    have huAnc : u ∈ G.ancIn P' X_B := hancXB.symm ▸ huP'
    rcases G.mem_ancIn_iff.mp huAnc with ⟨x, hx, _, hpath⟩
    rcases Relation.ReflTransGen.cases_head hpath with rfl | ⟨c, huc, _⟩
    · exact absurd (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1 huNotB
    · have hcNotB : c ∉ B := by
        intro hcB
        by_cases huX' : u ∈ X'
        · exact huNotK (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨huX', huNotB⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hcB, huc.2.2⟩⟩)
        · have huNotXE : u ∉ X_E := fun h => huX' (hX'eq.symm ▸ Finset.mem_inter.mpr ⟨h, huP'⟩)
          exact huNotB (hno_WE_to_B c hcB u (Finset.mem_sdiff.mpr ⟨hP'PE huP', huNotXE⟩) huc.2.2)
      exact ⟨c, Finset.mem_sdiff.mpr ⟨huc.2.1, hcNotB⟩, huc.2.2⟩
  have hconn_A : ∀ u ∈ P_out, ∃ a ∈ A_ent, Relation.ReflTransGen (r4Adj G X_out P_out) u a := by
    intro u huOut
    obtain ⟨huP', huNotB⟩ := Finset.mem_sdiff.mp huOut
    obtain ⟨_, s, hsS, hsu⟩ := mem_r4CompSet_iff.mp (hr4'.symm ▸ huP')
    have hsB : s ∈ B := hSB hsS
    have hwalk : ∀ z, Relation.ReflTransGen (r4Adj G X' P') s z → z ∉ B →
        ∃ a ∈ A_ent, Relation.ReflTransGen (r4Adj G X_out P_out) z a := by
      intro z hp; induction hp with
      | refl => intro h; exact absurd hsB h
      | @tail c d hsc hcd ihp =>
        intro hdNotB
        have hdP' : d ∈ P' := by rcases hcd with h | h; exact h.2.1; exact h.1
        have hdOut : d ∈ P_out := Finset.mem_sdiff.mpr ⟨hdP', hdNotB⟩
        by_cases hcB : c ∈ B
        · rcases hcd with ⟨hcP', _, hcNotX', hdir⟩ | ⟨_, _, hdNotX', hdir⟩
          · have hcNotXE : c ∉ X_E := fun h => hcNotX' (hX'eq.symm ▸ Finset.mem_inter.mpr ⟨h, hcP'⟩)
            have hcWB : c ∈ W_B := Finset.mem_sdiff.mpr ⟨hcB, hcNotXE⟩
            exact ⟨d, Finset.mem_filter.mpr ⟨hdOut, c, hcWB, hdir⟩, Relation.ReflTransGen.refl⟩
          · exfalso
            have hdNotXE : d ∉ X_E := fun h => hdNotX' (hX'eq.symm ▸ Finset.mem_inter.mpr ⟨h, hdP'⟩)
            exact hdNotB (hno_WE_to_B c hcB d (Finset.mem_sdiff.mpr ⟨hP'PE hdP', hdNotXE⟩) hdir)
        · obtain ⟨a, haA, hca⟩ := ihp hcB
          have hcP' : c ∈ P' := by rcases hcd with h | h; exact h.1; exact h.2.1
          have hcOut : c ∈ P_out := Finset.mem_sdiff.mpr ⟨hcP', hcB⟩
          have hstep : r4Adj G X_out P_out d c := by
            rcases hcd with ⟨_, _, hcNotX', hdir⟩ | ⟨_, _, hdNotX', hdir⟩
            · exact Or.inr ⟨hcOut, hdOut, fun h => hcNotX' (Finset.mem_sdiff.mp h).1, hdir⟩
            · exact Or.inl ⟨hdOut, hcOut, fun h => hdNotX' (Finset.mem_sdiff.mp h).1, hdir⟩
          exact ⟨a, haA, Relation.ReflTransGen.head hstep hca⟩
    exact hwalk u hsu huNotB
  have hA_ne : A_ent.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hPout_ne
    obtain ⟨a, haA, _⟩ := hconn_A u₀ hu₀
    exact ⟨a, haA⟩
  exact ⟨X', P', hX'P', hP'PE, hX'eq, hBP', hancXB, hr4', hcanB, hB_sub_PT, hWB_sub_WT,
    hch_WB, hno_WE_to_B, hPout_ne, hA_ne, hdisj_PT_A, hchild_out, hconn_A⟩

end SetDichotomy

/-! ### Part 2: C-Component Walk Initialization, Covering & Refutations of (O1)–(O4) -/

section CCompWalk

variable {G : SemiMarkovianGraph V U}

/-- Set-seeded covering lemma for `WalkInv` when `Front = ∅` and `S ⊆ Touched`. -/
lemma WalkInv.covers_all_set {sz : V → ℕ} {hsz : ∀ w, 2 ≤ sz w}
    {s₀ : V} {S X_E P_E X_T P_T B qIgnore SExtra : Finset V}
    {fExtra : V → ObsAssign (finDom sz hsz) → ℝ} {Done Touched : Finset V}
    (hB : B = r4CompSet G (X_E ∩ P_T) (P_E ∩ P_T) S)
    (hST : S ⊆ Touched)
    (hInv : WalkInv G hsz s₀ X_E P_E X_T P_T B qIgnore SExtra fExtra Done ∅ Touched) :
    Done = B \ X_E ∧ Touched = B := by
  have hstep : ∀ w ∈ B, w ∈ Touched ∧ (w ∈ B \ X_E → w ∈ Done) := by
    intro w hwB
    obtain ⟨_, s, hsS, hpath⟩ := mem_r4CompSet_iff.mp (hB ▸ hwB)
    have hind : ∀ z, Relation.ReflTransGen (r4Adj G (X_E ∩ P_T) (P_E ∩ P_T)) s z →
        z ∈ B → z ∈ Touched ∧ (z ∈ B \ X_E → z ∈ Done) := by
      intro z hp; induction hp with
      | refl =>
        intro _
        exact ⟨hST hsS, fun hsW => by simpa using hInv.touched_cov s (hST hsS) hsW⟩
      | @tail a b hsa hab ih =>
        intro hbB
        have haB : a ∈ B := hB.symm ▸ mem_r4CompSet_iff.mpr
          ⟨by rcases hab with h | h; exact h.1; exact h.2.1, s, hsS, hsa⟩
        obtain ⟨haT, haD⟩ := ih haB
        rcases hab with ⟨_, _, haNot, hdir⟩ | ⟨_, _, hbNot, hdir⟩
        · have haW : a ∈ B \ X_E := Finset.mem_sdiff.mpr ⟨haB, fun h => haNot
            (Finset.mem_inter.mpr ⟨h, (Finset.mem_inter.mp (r4CompSet_subset (hB ▸ haB))).2⟩)⟩
          obtain ⟨hbT, hbW⟩ := hInv.cov_ch a (haD haW) b hbB hdir
          exact ⟨hbT, fun h => by simpa using hbW h⟩
        · have hbW : b ∈ B \ X_E := Finset.mem_sdiff.mpr ⟨hbB, fun h => hbNot
            (Finset.mem_inter.mpr ⟨h, (Finset.mem_inter.mp (r4CompSet_subset (hB ▸ hbB))).2⟩)⟩
          have hbD : b ∈ Done := by simpa using hInv.cov_pa a haT b hbW hdir
          exact ⟨hInv.done_sub_T hbD, fun _ => hbD⟩
    exact hind w hpath hwB
  exact ⟨Finset.Subset.antisymm hInv.done_sub (fun w hw => (hstep w (Finset.mem_sdiff.mp hw).1).2 hw),
    Finset.Subset.antisymm hInv.touched_sub (fun w hw => (hstep w hw).1)⟩

/-- Set-seeded covering lemma for `WalkInvMulti` when `Front = ∅` and `S ⊆ Touched`. -/
lemma WalkInvMulti.covers_all_set {sz : V → ℕ} {hsz : ∀ w, 2 ≤ sz w}
    {s₀ : V} {S X_E P_E X_T P_T B A_ent Done Touched SExtra : Finset V}
    {fEnt : V → Bool → ObsAssign (finDom sz hsz) → ℝ}
    (hB : B = r4CompSet G (X_E ∩ P_T) (P_E ∩ P_T) S)
    (hST : S ⊆ Touched)
    (hA_cov : ∀ a ∈ A_ent, ∃ w ∈ B \ X_E, G.dir w a)
    (hInv : WalkInvMulti G hsz s₀ X_E P_E X_T P_T B A_ent fEnt Done ∅ Touched SExtra) :
    Done = B \ X_E ∧ Touched = B ∧ SExtra = A_ent := by
  have h12 : Done = B \ X_E ∧ Touched = B := by
    have hstep : ∀ w ∈ B, w ∈ Touched ∧ (w ∈ B \ X_E → w ∈ Done) := by
      intro w hwB
      obtain ⟨_, s, hsS, hpath⟩ := mem_r4CompSet_iff.mp (hB ▸ hwB)
      have hind : ∀ z, Relation.ReflTransGen (r4Adj G (X_E ∩ P_T) (P_E ∩ P_T)) s z →
          z ∈ B → z ∈ Touched ∧ (z ∈ B \ X_E → z ∈ Done) := by
        intro z hp; induction hp with
        | refl =>
          intro _
          exact ⟨hST hsS, fun hsW => by simpa using hInv.touched_cov s (hST hsS) hsW⟩
        | @tail a b hsa hab ih =>
          intro hbB
          have haB : a ∈ B := hB.symm ▸ mem_r4CompSet_iff.mpr
            ⟨by rcases hab with h | h; exact h.1; exact h.2.1, s, hsS, hsa⟩
          obtain ⟨haT, haD⟩ := ih haB
          rcases hab with ⟨_, _, haNot, hdir⟩ | ⟨_, _, hbNot, hdir⟩
          · have haW : a ∈ B \ X_E := Finset.mem_sdiff.mpr ⟨haB, fun h => haNot
              (Finset.mem_inter.mpr ⟨h, (Finset.mem_inter.mp (r4CompSet_subset (hB ▸ haB))).2⟩)⟩
            obtain ⟨hbT, hbW⟩ := hInv.cov_ch a (haD haW) b hbB hdir
            exact ⟨hbT, fun h => by simpa using hbW h⟩
          · have hbW : b ∈ B \ X_E := Finset.mem_sdiff.mpr ⟨hbB, fun h => hbNot
              (Finset.mem_inter.mpr ⟨h, (Finset.mem_inter.mp (r4CompSet_subset (hB ▸ hbB))).2⟩)⟩
            have hbD : b ∈ Done := by simpa using hInv.cov_pa a haT b hbW hdir
            exact ⟨hInv.done_sub_T hbD, fun _ => hbD⟩
      exact hind w hpath hwB
    exact ⟨Finset.Subset.antisymm hInv.done_sub (fun w hw => (hstep w (Finset.mem_sdiff.mp hw).1).2 hw),
      Finset.Subset.antisymm hInv.touched_sub (fun w hw => (hstep w hw).1)⟩
  refine ⟨h12.1, h12.2, Finset.Subset.antisymm hInv.sExtra_sub (fun a ha => ?_)⟩
  obtain ⟨w, hwW, hwa⟩ := hA_cov a ha
  exact hInv.sExtra_cov a ha ⟨w, h12.1.symm ▸ hwW, hwa⟩

/-- **C-Component Walk Initialization (`init_walk_ccomp`):**
Initializes `WalkInv` at `Done = ∅, Touched = S` directly from `evalNet_span_of_PGIdentifiable_ccomp`! -/
theorem init_walk_ccomp {sz : V → ℕ} {hsz : ∀ w, 2 ≤ sz w}
    {S : Finset V} (hS : G.IsSingleCComp S) (hU_in : ∀ u : U, G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S)
    {s₀ : V} (hs₀ : s₀ ∈ S) {X_E P_E X_T P_T B qIgnore : Finset V}
    (hSE : S ⊆ P_E) (hST : S ⊆ P_T) (hSB : S ⊆ B)
    (hid : PGIdentifiable G (insert (X_E, Finset.univ \ P_E) (cptInputs S))
      X_T (Finset.univ \ P_T)) :
    let Front₀ : Finset V := (S \ X_E) ∪ (B \ X_E).filter (fun p => ∃ s ∈ S, G.dir p s)
    WalkInv G hsz s₀ X_E P_E X_T P_T B qIgnore ∅ (fun _ _ => 0) ∅ Front₀ S := by
  classical
  intro Front₀
  refine
    { done_sub := Finset.empty_subset _
      front_sub := by
        intro z hz
        rcases Finset.mem_union.mp hz with h1 | h2
        · exact Finset.mem_sdiff.mpr ⟨hSB (Finset.mem_sdiff.mp h1).1, (Finset.mem_sdiff.mp h1).2⟩
        · exact (Finset.mem_filter.mp h2).1
      disj_DF := Finset.disjoint_empty_left _
      touched_sub := hSB
      v_mem_T := hs₀
      done_sub_T := Finset.empty_subset _
      v_cov := fun hs₀W => Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨hs₀, (Finset.mem_sdiff.mp hs₀W).2⟩))
      touched_cov := fun w hw hwW => Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨hw, (Finset.mem_sdiff.mp hwW).2⟩))
      cov_pa := fun c hc p hp hpc => Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hp, c, hc, hpc⟩))
      cov_ch := fun _ hu => absurd hu (Finset.notMem_empty _)
      front_link := fun z hz => by
        rcases Finset.mem_union.mp hz with h1 | h2
        · left; exact (Finset.mem_sdiff.mp h1).1
        · right; exact (Finset.mem_filter.mp h2).2
      span := fun fBase => ?_ }
  obtain ⟨α, hα⟩ := evalNet_span_of_PGIdentifiable_ccomp hS hU_in hsz fBase hSE hST hid
  refine ⟨α, fun k => ?_⟩
  let δ : V → ObsAssign (finDom sz hsz) → ℝ := walkFactor G hsz ∅ Front₀ qIgnore k
  have hTLoc : ∀ s ∈ S, TLoc G s (δ s) := by
    intro s _
    constructor
    · intro o₁ o₂ hs hpa
      unfold δ walkFactor selfMask paMask
      congr 1
      · by_cases hsF : s ∈ Front₀ <;> simp [hsF, hs]
      · apply Finset.prod_congr rfl; intro p hp
        have hps : G.dir p s := (Finset.mem_filter.mp hp).2
        simp only [hpa p hps]
    · intro o
      unfold δ walkFactor
      have hpa_const : ∀ x : Fin (sz s),
          paMask G hsz Front₀ qIgnore k s (Function.update o s x) = paMask G hsz Front₀ qIgnore k s o := by
        intro x; unfold paMask
        apply Finset.prod_congr rfl; intro p hp
        have hps : G.dir p s := (Finset.mem_filter.mp hp).2
        have hne : p ≠ s := fun e => G.acyclic s (Relation.TransGen.single (e ▸ hps))
        simp [Function.update_of_ne hne]
      simp_rw [hpa_const, ← Finset.sum_mul]
      apply mul_eq_zero_of_left
      unfold selfMask
      by_cases hsF : s ∈ Front₀
      · simp only [hsF, ↓reduceDIte, Function.update_self]
        let a := probeOf s (k ⟨s, hsF⟩)
        let b := lastOf hsz s
        have hab : a ≠ b := probeOf_ne_lastOf hsz s _
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), if_pos rfl]
        have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
        rw [← Finset.add_sum_erase _ _ hb_mem, if_neg hab.symm, if_pos rfl]
        have hrest : ∑ x ∈ (Finset.univ.erase a).erase b,
            (if x = a then (1 : ℝ) else if x = b then -1 else 0) = 0 := by
          apply Finset.sum_eq_zero; intro x hx
          have hxb : x ≠ b := Finset.ne_of_mem_erase hx
          have hxa : x ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
          rw [if_neg hxa, if_neg hxb]
        rw [hrest]; ring
      · simp only [hsF, ↓reduceDIte, Finset.notMem_empty, ↓reduceIte, Function.update_self]
        let a := zeroOf hsz s
        let b := lastOf hsz s
        have hab : a ≠ b := zeroOf_ne_lastOf hsz s
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), if_pos rfl]
        have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
        rw [← Finset.add_sum_erase _ _ hb_mem, if_neg hab.symm, if_pos rfl]
        have hrest : ∑ x ∈ (Finset.univ.erase a).erase b,
            (if x = a then (1 : ℝ) else if x = b then -1 else 0) = 0 := by
          apply Finset.sum_eq_zero; intro x hx
          have hxb : x ≠ b := Finset.ne_of_mem_erase hx
          have hxa : x ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
          rw [if_neg hxa, if_neg hxb]
        rw [hrest]; ring
  have hcomb : combTable G hsz ∅ Front₀ S qIgnore ∅ (fun _ _ => 0) fBase.val k =
      (fun w o => if w ∈ S then δ w o else fBase.val w o) := by
    funext w o; simp [combTable, δ]
  rw [hcomb]
  exact hα δ hTLoc

/-- Initialize `WalkInvMulti` at `Done = ∅, Touched = S, SExtra = ∅` from `init_walk_ccomp`! -/
theorem init_walk_multi_ccomp {sz : V → ℕ} {hsz : ∀ w, 2 ≤ sz w}
    {S : Finset V} (hS : G.IsSingleCComp S) (hU_in : ∀ u : U, G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S)
    {s₀ : V} (hs₀ : s₀ ∈ S) {X_E P_E X_T P_T B A_ent : Finset V}
    (fEnt : V → Bool → ObsAssign (finDom sz hsz) → ℝ)
    (hSE : S ⊆ P_E) (hST : S ⊆ P_T) (hSB : S ⊆ B)
    (hid : PGIdentifiable G (insert (X_E, Finset.univ \ P_E) (cptInputs S))
      X_T (Finset.univ \ P_T)) :
    let Front₀ : Finset V := (S \ X_E) ∪ (B \ X_E).filter (fun p => ∃ s ∈ S, G.dir p s)
    WalkInvMulti G hsz s₀ X_E P_E X_T P_T B A_ent fEnt ∅ Front₀ S ∅ := by
  classical
  intro Front₀
  have h0 := init_walk_ccomp (sz := sz) (hsz := hsz) (qIgnore := ∅) hS hU_in hs₀ hSE hST hSB hid
  refine ⟨h0.done_sub, h0.front_sub, h0.disj_DF, h0.touched_sub, h0.v_mem_T, h0.done_sub_T,
    h0.v_cov, h0.touched_cov, h0.cov_pa, h0.cov_ch, h0.front_link,
    Finset.empty_subset _, by rintro a _ ⟨w, hw, _⟩; exact absurd hw (Finset.notMem_empty w),
    fun fBase => ?_⟩
  obtain ⟨α, hα⟩ := h0.span fBase
  refine ⟨α, fun k z => ?_⟩
  have hfeq : fExtraOf hsz fEnt ∅ z = (fun _ _ => 0) := by
    funext w o; simp [fExtraOf]
  rw [hfeq]; exact hα k

/-- Set-seeded multi-entry walk driver calling `TCWalkEngine.step_walk_multi`. -/
theorem walk_multi_to_full_set {sz : V → ℕ} {hsz : ∀ w, 2 ≤ sz w}
    {s₀ : V} {S X_E P_E X_T P_T B A_ent : Finset V}
    {fEnt : V → Bool → ObsAssign (finDom sz hsz) → ℝ}
    (hB : B = r4CompSet G (X_E ∩ P_T) (P_E ∩ P_T) S)
    (hBPE : B ⊆ P_E) (hBPT : B ⊆ P_T) (hancB : G.ancIn B (B ∩ X_E) = B)
    (hWB_disj_XT : ∀ w ∈ B \ X_E, w ∉ X_T)
    (hsz_W : ∀ u ∈ B \ X_E,
      Fintype.card (RowAssign (finDom sz hsz) (X_E ∪ (Finset.univ \ P_E))) + 2 ≤ sz u)
    (hdisjBA : Disjoint B A_ent)
    (hA_cov : ∀ a ∈ A_ent, ∃ w ∈ B \ X_E, G.dir w a)
    (hfEnt_local : ∀ a ∈ A_ent, ∀ b, ∀ o₁ o₂ : ObsAssign (finDom sz hsz),
      o₁ a = o₂ a → (∀ p, G.dir p a → p ∉ B → o₁ p = o₂ p) → fEnt a b o₁ = fEnt a b o₂)
    (hfEnt_sum : ∀ a ∈ A_ent, ∀ b, ∀ o : ObsAssign (finDom sz hsz),
      ∑ x : Fin (sz a), fEnt a b (Function.update o a x) = 1)
    {Done₀ Front₀ Touched₀ SExtra₀ : Finset V}
    (hST₀ : S ⊆ Touched₀)
    (hInv₀ : WalkInvMulti G hsz s₀ X_E P_E X_T P_T B A_ent fEnt Done₀ Front₀ Touched₀ SExtra₀) :
    WalkInvMulti G hsz s₀ X_E P_E X_T P_T B A_ent fEnt (B \ X_E) ∅ B A_ent := by
  suffices h : ∀ n : ℕ, ∀ Done Front Touched SExtra,
      ((B \ X_E) \ Done).card ≤ n →
      S ⊆ Touched →
      WalkInvMulti G hsz s₀ X_E P_E X_T P_T B A_ent fEnt Done Front Touched SExtra →
      WalkInvMulti G hsz s₀ X_E P_E X_T P_T B A_ent fEnt (B \ X_E) ∅ B A_ent from
    h ((B \ X_E) \ Done₀).card Done₀ Front₀ Touched₀ SExtra₀ le_rfl hST₀ hInv₀
  intro n
  induction n with
  | zero =>
    intro Done Front Touched SExtra hcard hST hInv
    have hFempty : Front = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u huF
      have huW : u ∈ B \ X_E := hInv.front_sub huF
      have huNotD : u ∉ Done := Finset.disjoint_right.mp hInv.disj_DF huF
      have hpos : 0 < ((B \ X_E) \ Done).card := Finset.card_pos.mpr ⟨u, Finset.mem_sdiff.mpr ⟨huW, huNotD⟩⟩
      omega
    subst hFempty
    obtain ⟨hD, hT, hS⟩ := WalkInvMulti.covers_all_set hB hST hA_cov hInv
    rwa [hD, hT, hS] at hInv
  | succ n ih =>
    intro Done Front Touched SExtra hcard hST hInv
    by_cases hFne : Front.Nonempty
    · obtain ⟨u, huF⟩ := hFne
      have huW : u ∈ B \ X_E := hInv.front_sub huF
      have huNotD : u ∉ Done := Finset.disjoint_right.mp hInv.disj_DF huF
      have hInv' := step_walk_multi hBPE hBPT hancB hInv huF (hWB_disj_XT u huW)
        (hsz_W u huW) hdisjBA hfEnt_local hfEnt_sum
      have hST' : S ⊆ nextTouched G B Touched u := hST.trans Finset.subset_union_left
      have hlt : ((B \ X_E) \ nextDone Done u).card < ((B \ X_E) \ Done).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun w hw => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw).1,
            fun hd => (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem hd)⟩, fun heq => ?_⟩
        have h1 : u ∈ (B \ X_E) \ Done := Finset.mem_sdiff.mpr ⟨huW, huNotD⟩
        rw [← heq] at h1
        exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_insert_self u Done)
      exact ih _ _ _ _ (by omega) hST' hInv'
    · have hFempty : Front = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFne
      subst hFempty
      obtain ⟨hD, hT, hS⟩ := WalkInvMulti.covers_all_set hB hST hA_cov hInv
      rwa [hD, hT, hS] at hInv

/-- **C-Component Refutation of `(O1) ∨ (O2)` (`refute_O1_or_O2_ccomp`):** -/
theorem refute_O1_or_O2_ccomp {S : Finset V}
    (hS : G.IsSingleCComp S) (hU_in : ∀ u : U, G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S)
    {X_E P_E X_T P_T : Finset V}
    (hSE : S ⊆ P_E) (hST : S ⊆ P_T) (hcanT : G.ancIn P_T X_T = P_T)
    (hO12 : let B := r4CompSet G (X_E ∩ P_T) (P_E ∩ P_T) S
      let W_B := B \ X_E
      (∃ w ∈ W_B, w ∈ X_T) ∨ (∃ w ∈ W_B, ∃ u ∈ P_T \ P_E, G.dir w u)) :
    ¬ PGIdentifiable G (insert (X_E, Finset.univ \ P_E) (cptInputs S))
      X_T (Finset.univ \ P_T) := by
  classical
  intro hid
  obtain ⟨s₀, hs₀⟩ := hS.1
  set B := r4CompSet G (X_E ∩ P_T) (P_E ∩ P_T) S
  set W_B := B \ X_E
  have hSB : S ⊆ B := subset_r4CompSet (Finset.subset_inter hSE hST)
  have hBPE : B ⊆ P_E := r4CompSet_subset.trans Finset.inter_subset_left
  have hBPT : B ⊆ P_T := r4CompSet_subset.trans Finset.inter_subset_right
  let sz : V → ℕ := fun w => if w ∈ W_B then 2 ^ Fintype.card V + 3 else 2
  have hsz : ∀ w, 2 ≤ sz w := fun w => by
    dsimp only [sz]; split_ifs
    · exact Nat.le_trans (by norm_num : 2 ≤ 3) (Nat.le_add_left 3 _)
    · exact le_rfl
  have hsz_W : ∀ u ∈ W_B,
      Fintype.card (RowAssign (finDom sz hsz) (X_E ∪ (Finset.univ \ P_E))) + 3 ≤ sz u := by
    intro u hu
    rw [card_rowAssign_finDom]
    have hprod : ∏ w ∈ X_E ∪ (Finset.univ \ P_E), sz w = 2 ^ (X_E ∪ (Finset.univ \ P_E)).card := by
      have h2 : ∀ w ∈ X_E ∪ (Finset.univ \ P_E), sz w = 2 := by
        intro w hw
        have hwNotW : w ∉ W_B := fun hwW => by
          rcases Finset.mem_union.mp hw with h1 | h2
          · exact (Finset.mem_sdiff.mp hwW).2 h1
          · exact (Finset.mem_sdiff.mp h2).2 (hBPE (Finset.mem_sdiff.mp hwW).1)
        simp [sz, hwNotW]
      rw [Finset.prod_congr rfl h2, Finset.prod_const]
    rw [hprod]
    have hle : 2 ^ (X_E ∪ (Finset.univ \ P_E)).card ≤ 2 ^ Fintype.card V :=
      Nat.pow_le_pow_right (by norm_num) (Finset.card_le_univ _)
    simp only [sz, hu, ↓reduceIte]; omega
  let Inv : Finset V → Finset V → Finset V → Prop := fun Done _ Touched =>
    S ⊆ Touched ∧ ∀ w ∈ Done, w ∉ X_T ∧ ∀ u₀ ∈ P_T \ P_E, ¬ G.dir w u₀
  let Stop : Finset V → Finset V → Finset V → Prop := fun _ Front _ =>
    ∃ u ∈ Front, u ∈ X_T ∨ ∃ u₀ ∈ P_T \ P_E, G.dir u u₀
  have hInv₀ := init_walk_ccomp (sz := sz) (hsz := hsz) (qIgnore := ∅) (B := B)
    hS hU_in hs₀ hSE hST hSB hid
  obtain ⟨Done', Front', Touched', hInv', hAux', hEnd⟩ :=
    walk_to_stop_or_full hBPE hBPT (Finset.disjoint_empty_right _)
      (fun u hu => by have := hsz_W u hu; omega) (Finset.disjoint_empty_right _)
      (by intro _ _ _ h; cases h) Inv Stop
      (by
        intro Done Front Touched hInv hAux hNotStop hFne
        obtain ⟨u, huF⟩ := hFne
        have huGood : ¬ (u ∈ X_T ∨ ∃ u₀ ∈ P_T \ P_E, G.dir u u₀) :=
          fun h => hNotStop ⟨u, huF, h⟩
        push Not at huGood
        obtain ⟨huXT, huNoExit⟩ := huGood
        have huW : u ∈ W_B := hInv.front_sub huF
        have huB : u ∈ B := (Finset.mem_sdiff.mp huW).1
        have huXE : u ∉ X_E := (Finset.mem_sdiff.mp huW).2
        have huPT : u ∈ P_T := hBPT huB
        obtain ⟨c₀, hc₀PT, huc₀⟩ := exists_child_of_mem_ancIn_not_mem G (hcanT.symm ▸ huPT) huXT
        have hc₀PE : c₀ ∈ P_E := by
          by_contra hc₀Not
          exact huNoExit c₀ (Finset.mem_sdiff.mpr ⟨hc₀PT, hc₀Not⟩) huc₀
        have hc₀B : c₀ ∈ B := by
          obtain ⟨_, s, hsS, hsu⟩ := mem_r4CompSet_iff.mp huB
          have hsc₀ : Relation.ReflTransGen (r4Adj G (X_E ∩ P_T) (P_E ∩ P_T)) s c₀ :=
            Relation.ReflTransGen.tail hsu (Or.inl ⟨Finset.mem_inter.mpr ⟨hBPE huB, huPT⟩,
              Finset.mem_inter.mpr ⟨hc₀PE, hc₀PT⟩, fun h => huXE (Finset.mem_inter.mp h).1, huc₀⟩)
          exact mem_r4CompSet_iff.mpr ⟨Finset.mem_inter.mpr ⟨hc₀PE, hc₀PT⟩, s, hsS, hsc₀⟩
        refine ⟨u, huF, huXT, ⟨c₀, hc₀B, huc₀⟩, hAux.1.trans Finset.subset_union_left, fun w hw => ?_⟩
        rcases Finset.mem_insert.mp hw with rfl | hd
        · exact ⟨huXT, huNoExit⟩
        · exact hAux.2 w hd)
      hInv₀ ⟨Finset.Subset.rfl, by intro _ h; cases h⟩
  rcases hEnd with ⟨u, huF, huXT | ⟨u₀, hu₀, huu₀⟩⟩ | hFempty
  · exact refute_O1_at_u hBPE hBPT hcanT hInv' huF huXT (hsz_W u (hInv'.front_sub huF))
  · exact refute_O2_at_u hBPE hBPT hcanT hInv' huF (by
      by_contra huXT
      exact refute_O1_at_u hBPE hBPT hcanT hInv' huF huXT (hsz_W u (hInv'.front_sub huF)))
      (Finset.mem_sdiff.mp hu₀).1 (Finset.mem_sdiff.mp hu₀).2 huu₀
      (by have := hsz_W u (hInv'.front_sub huF); omega)
  · subst hFempty
    obtain ⟨hDone, _⟩ := WalkInv.covers_all_set rfl hAux'.1 hInv'
    rcases hO12 with ⟨w, hwW, hwXT⟩ | ⟨w, hwW, u₀, hu₀, hwu₀⟩
    · exact (hAux'.2 w (hDone.symm ▸ hwW)).1 hwXT
    · exact (hAux'.2 w (hDone.symm ▸ hwW)).2 u₀ hu₀ hwu₀

/-- **C-Component Refutation of `(O3)` (`refute_O3_ccomp`):** -/
theorem refute_O3_ccomp {S : Finset V}
    (hS : G.IsSingleCComp S) (hU_in : ∀ u : U, G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S)
    {q b : V} {X_E P_E X_T P_T : Finset V}
    (hSE : S ⊆ P_E) (hST : S ⊆ P_T) (hcanT : G.ancIn P_T X_T = P_T)
    (hnoO1 : ∀ w ∈ r4CompSet G (X_E ∩ P_T) (P_E ∩ P_T) S \ X_E, w ∉ X_T)
    (hnoO2 : ∀ w ∈ r4CompSet G (X_E ∩ P_T) (P_E ∩ P_T) S \ X_E, ∀ u ∈ P_T \ P_E, ¬ G.dir w u)
    (hqPE : q ∈ P_E) (hqXE : q ∉ X_E) (hqPT : q ∉ P_T)
    (hbB : b ∈ r4CompSet G (X_E ∩ P_T) (P_E ∩ P_T) S) (hqb : G.dir q b) :
    ¬ PGIdentifiable G (insert (X_E, Finset.univ \ P_E) (cptInputs S))
      X_T (Finset.univ \ P_T) := by
  classical
  intro hid
  by_cases hbS : b ∈ S
  · exact refute_O3_in_S hS hU_in hSE hST hcanT hqPE hqXE hqPT hbS hqb hid
  · obtain ⟨s₀, hs₀⟩ := hS.1
    set B := r4CompSet G (X_E ∩ P_T) (P_E ∩ P_T) S
    set W_B := B \ X_E
    have hSB : S ⊆ B := subset_r4CompSet (Finset.subset_inter hSE hST)
    have hBPE : B ⊆ P_E := r4CompSet_subset.trans Finset.inter_subset_left
    have hBPT : B ⊆ P_T := r4CompSet_subset.trans Finset.inter_subset_right
    have hqNotB : q ∉ B := fun h => hqPT (hBPT h)
    refine refute_O3_of_walk (v := s₀) hBPE hBPT hcanT hnoO1 hqPE hqXE hqPT hbB hqb (fun sz hsz hsz_W => ?_)
    have hqDisjW : Disjoint W_B ({q} : Finset V) :=
      Finset.disjoint_singleton_right.mpr (fun h => hqNotB (Finset.mem_sdiff.mp h).1)
    let Inv : Finset V → Finset V → Finset V → Prop := fun _ _ Touched => S ⊆ Touched ∧ b ∉ Touched
    let Stop : Finset V → Finset V → Finset V → Prop := fun _ Front Touched =>
      b ∉ Touched ∧ ∃ u ∈ Front, b = u ∨ G.dir u b
    have hInv₀ := init_walk_ccomp (sz := sz) (hsz := hsz) (qIgnore := {q}) (B := B)
      hS hU_in hs₀ hSE hST hSB hid
    obtain ⟨Done', Front', Touched', hInv', hAux', hEnd⟩ :=
      walk_to_stop_or_full hBPE hBPT hqDisjW hsz_W (Finset.disjoint_empty_right _)
        (by intro _ _ _ h; cases h) Inv Stop
        (by
          intro Done Front Touched hInv hAux hNotStop hFne
          obtain ⟨u, huF⟩ := hFne
          have huW : u ∈ W_B := hInv.front_sub huF
          have huB : u ∈ B := (Finset.mem_sdiff.mp huW).1
          have huXE : u ∉ X_E := (Finset.mem_sdiff.mp huW).2
          have huXT : u ∉ X_T := hnoO1 u huW
          obtain ⟨c₀, hc₀PT, huc₀⟩ := exists_child_of_mem_ancIn_not_mem G (hcanT.symm ▸ hBPT huB) huXT
          have hc₀PE : c₀ ∈ P_E := by
            by_contra hc₀Not
            exact hnoO2 u huW c₀ (Finset.mem_sdiff.mpr ⟨hc₀PT, hc₀Not⟩) huc₀
          have hc₀B : c₀ ∈ B := by
            obtain ⟨_, s, hsS, hsu⟩ := mem_r4CompSet_iff.mp huB
            have hsc₀ : Relation.ReflTransGen (r4Adj G (X_E ∩ P_T) (P_E ∩ P_T)) s c₀ :=
              Relation.ReflTransGen.tail hsu (Or.inl ⟨Finset.mem_inter.mpr ⟨hBPE huB, hBPT huB⟩,
                Finset.mem_inter.mpr ⟨hc₀PE, hc₀PT⟩, fun h => huXE (Finset.mem_inter.mp h).1, huc₀⟩)
            exact mem_r4CompSet_iff.mpr ⟨Finset.mem_inter.mpr ⟨hc₀PE, hc₀PT⟩, s, hsS, hsc₀⟩
          have hbNotNew : ¬ (b = u ∨ G.dir u b) := fun h => hNotStop ⟨hAux.2, u, huF, h⟩
          refine ⟨u, huF, huXT, ⟨c₀, hc₀B, huc₀⟩, hAux.1.trans Finset.subset_union_left, ?_⟩
          intro hbT'
          rcases Finset.mem_union.mp hbT' with hbT | hbL
          · exact hAux.2 hbT
          · rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hbL).1 with h1 | h2
            · exact hbNotNew (Or.inl (Finset.mem_singleton.mp h1))
            · exact hbNotNew (Or.inr (Finset.mem_filter.mp h2).2))
        hInv₀ ⟨Finset.Subset.rfl, hbS⟩
    rcases hEnd with ⟨_, u, huF, hbu_cases⟩ | hFempty
    · exact ⟨Done', Front', Touched', hInv', hAux'.2, u, huF, hbu_cases⟩
    · subst hFempty
      obtain ⟨_, hT⟩ := WalkInv.covers_all_set rfl hAux'.1 hInv'
      exact absurd (hT.symm ▸ hbB) hAux'.2

/-- **C-Component Refutation of `(O4)` (`refute_O4_ccomp`):** -/
theorem refute_O4_ccomp {S : Finset V}
    (hS : G.IsSingleCComp S) (hU_in : ∀ u : U, G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S)
    {X_E P_E X_T P_T X' P' : Finset V}
    (hSE : S ⊆ P_E) (hST : S ⊆ P_T) (hcanT : G.ancIn P_T X_T = P_T)
    (hX'P' : X' ⊆ P') (hP'PE : P' ⊆ P_E) (hX'eq : X' = X_E ∩ P')
    (hBP' : r4CompSet G (X_E ∩ P_T) (P_E ∩ P_T) S ⊆ P')
    (hcanB : G.ancIn (r4CompSet G (X_E ∩ P_T) (P_E ∩ P_T) S)
      (r4CompSet G (X_E ∩ P_T) (P_E ∩ P_T) S ∩ X_E) = r4CompSet G (X_E ∩ P_T) (P_E ∩ P_T) S)
    (hWB_sub_WT : r4CompSet G (X_E ∩ P_T) (P_E ∩ P_T) S \ X_E ⊆ P_T \ X_T)
    (hno_WE_to_B : ∀ b ∈ r4CompSet G (X_E ∩ P_T) (P_E ∩ P_T) S, ∀ q ∈ P_E \ X_E,
      G.dir q b → q ∈ r4CompSet G (X_E ∩ P_T) (P_E ∩ P_T) S)
    (hA_ne : ((P' \ r4CompSet G (X_E ∩ P_T) (P_E ∩ P_T) S).filter
      (fun a => ∃ w ∈ r4CompSet G (X_E ∩ P_T) (P_E ∩ P_T) S \ X_E, G.dir w a)).Nonempty)
    (hdisj_PT_A : Disjoint P_T ((P' \ r4CompSet G (X_E ∩ P_T) (P_E ∩ P_T) S).filter
      (fun a => ∃ w ∈ r4CompSet G (X_E ∩ P_T) (P_E ∩ P_T) S \ X_E, G.dir w a)))
    (hchild_out : ∀ u ∈ (P' \ r4CompSet G (X_E ∩ P_T) (P_E ∩ P_T) S) \
      ((X' \ r4CompSet G (X_E ∩ P_T) (P_E ∩ P_T) S) ∩
        paSet G (r4CompSet G (X_E ∩ P_T) (P_E ∩ P_T) S)),
      ∃ c ∈ P' \ r4CompSet G (X_E ∩ P_T) (P_E ∩ P_T) S, G.dir u c)
    (hconn_A : ∀ u ∈ P' \ r4CompSet G (X_E ∩ P_T) (P_E ∩ P_T) S,
      ∃ a ∈ (P' \ r4CompSet G (X_E ∩ P_T) (P_E ∩ P_T) S).filter
        (fun a => ∃ w ∈ r4CompSet G (X_E ∩ P_T) (P_E ∩ P_T) S \ X_E, G.dir w a),
      Relation.ReflTransGen (r4Adj G (X' \ r4CompSet G (X_E ∩ P_T) (P_E ∩ P_T) S)
        (P' \ r4CompSet G (X_E ∩ P_T) (P_E ∩ P_T) S)) u a) :
    ¬ PGIdentifiable G (insert (X_E, Finset.univ \ P_E) (cptInputs S))
      X_T (Finset.univ \ P_T) := by
  classical
  intro hid
  obtain ⟨s₀, hs₀⟩ := hS.1
  set B := r4CompSet G (X_E ∩ P_T) (P_E ∩ P_T) S
  set A_ent := (P' \ B).filter (fun a => ∃ w ∈ B \ X_E, G.dir w a)
  have hSB : S ⊆ B := subset_r4CompSet (Finset.subset_inter hSE hST)
  have hBPE : B ⊆ P_E := r4CompSet_subset.trans Finset.inter_subset_left
  have hBPT : B ⊆ P_T := r4CompSet_subset.trans Finset.inter_subset_right
  have hWB_disj_XT : ∀ w ∈ B \ X_E, w ∉ X_T := fun w hw => (Finset.mem_sdiff.mp (hWB_sub_WT hw)).2
  have hdisjBA : Disjoint B A_ent :=
    Finset.disjoint_right.mpr (fun a ha => (Finset.mem_sdiff.mp (Finset.filter_subset _ _ ha)).2)
  have hA_cov : ∀ a ∈ A_ent, ∃ w ∈ B \ X_E, G.dir w a := fun a ha => (Finset.mem_filter.mp ha).2
  exact refute_O4_general (v := s₀) hBPE hBPT hcanT hX'P' hP'PE hX'eq hBP' hcanB hWB_sub_WT
    hno_WE_to_B hA_ne hdisj_PT_A hchild_out hconn_A (fun sz hsz hsz_W fEnt hfEnt_local hfEnt_sum =>
      walk_multi_to_full_set rfl hBPE hBPT hcanB hWB_disj_XT hsz_W hdisjBA hA_cov hfEnt_local
        hfEnt_sum Finset.Subset.rfl
        (init_walk_multi_ccomp (sz := sz) (hsz := hsz) (B := B) (A_ent := A_ent)
          hS hU_in hs₀ fEnt hSE hST hSB hid))

end CCompWalk

/-! ### Part 3: `r4CompSet` Normalization on `G_ex` & Headline Theorems -/

section MainTheorems

/-- Helper: when all latents of `G` lie inside `S`, every `(X, A)` with `Disjoint A S`
is `TCDerivable` from `cptInputs S`! -/
private lemma tcDerivable_disjoint_of_cptInputs {G : SemiMarkovianGraph V U} {S : Finset V}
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

/-- Input `r4CompSet` reduction for `PGIdentifiable` when all latents lie inside `S`. -/
private lemma PGIdentifiable_ccomp_r4CompSet_input {G : SemiMarkovianGraph V U} {S : Finset V}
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
      have h := tcDerivable_disjoint_of_cptInputs (𝒟 := 𝒟_r) hU_in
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

/-- Target `r4CompSet` reduction for `PGIdentifiable` when all latents lie inside `S`. -/
private lemma PGIdentifiable_ccomp_r4CompSet_target {G : SemiMarkovianGraph V U} {S : Finset V}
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
  have hdisjS : Disjoint (P_T \ P_r) S :=
    Finset.disjoint_left.mpr (fun w hw hwS => (Finset.mem_sdiff.mp hw).2 (hSPr hwS))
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
    have hRest : TCDerivable G 𝒟_T (openIdx G X_T ((P_T \ P_r) ∪ P_r) (P_T \ P_r)) (P_T \ P_r) := by
      have h := tcDerivable_disjoint_of_cptInputs (𝒟 := 𝒟_T) hU_in
        (Finset.subset_insert (X_T, Finset.univ \ P_T) (cptInputs S)) hdisjS
        (openIdx G X_T ((P_T \ P_r) ∪ P_r) (P_T \ P_r))
      have hsub : openIdx G X_T ((P_T \ P_r) ∪ P_r) (P_T \ P_r) ⊆ P_T \ P_r := Finset.inter_subset_left
      rwa [Finset.inter_eq_left.mpr hsub] at h
    have h4 := TCDerivable.r4 hdisj hnoLat hcross.1 hcross.2 hIn_T hRest
    rwa [hU, hopen_Pr] at h4
  intro D M₁ M₂ h₁ h₂ heq obs
  refine TCDerivable.sound hder_r D M₁ M₂ h₁ h₂ (fun q hq o => ?_) obs
  rcases Finset.mem_insert.mp hq with rfl | hqC
  · exact hid D M₁ M₂ h₁ h₂ heq o
  · exact heq q (Finset.mem_insert_of_mem hqC) o

/-- `G_ex G S` preserves `IsSingleCComp` on `liftX G S S`. -/
private lemma isSingleCComp_G_ex {G : SemiMarkovianGraph V U} {S : Finset V}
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

/-- **HEADLINE THEOREM 1 — Single-Input `σ_c = 1` Completeness on ALL Semi-Markovian ADMGs:**
For EVERY semi-Markovian ADMG `G`, EVERY full c-component `S` of arbitrary size `|S| ≥ 1`,
EVERY single input `(X_E, P_E)` (`X_E ⊆ P_E`), and EVERY target `(X_T, P_T)` (`X_T ⊆ P_T`,
`S ⊆ G.ancIn P_T X_T`), identifiability from `E` plus outside c-factors implies `TCDerivable`! -/
theorem admg_singleInput_sigmaOne_complete (G : SemiMarkovianGraph V U) {S : Finset V}
    (hS : G.IsSingleCComp S) (hNoLat : NoCrossLatent G S (Finset.univ \ S))
    {X_E P_E X_T P_T : Finset V} (hXE : X_E ⊆ P_E) (hXT : X_T ⊆ P_T)
    (hSD : S ⊆ G.ancIn P_T X_T)
    (hid : PGIdentifiable G (insert (X_E, Finset.univ \ P_E) (outsideCfactors S)) X_T (Finset.univ \ P_T)) :
    TCDerivable G (insert (X_E, Finset.univ \ P_E) (outsideCfactors S)) X_T P_T := by
  by_cases hSE_anc : S ⊆ G.ancIn P_E X_E
  · -- Full `S`-coverage: explicitize external latents (`G_ex G S`), normalize, and apply `(O1)–(O4)`!
    have hid_ex := PGIdentifiable_G_ex_of_G hNoLat hXE hXT hid
    set G1 := G_ex G S
    set S1 := liftX G S S
    set XE1 := liftX G S X_E
    set PE1 := liftP G S P_E
    set XT1 := liftX G S X_T
    set PT1 := liftP G S P_T
    have hS1 : G1.IsSingleCComp S1 := isSingleCComp_G_ex hS hNoLat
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
    -- Step 1: Canonicalize on `G1`!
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
    -- Step 2: `r4CompSet`-reduce on `G1`!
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
      PGIdentifiable_ccomp_r4CompSet_target hU1_in hXTc hSA_T1
        (PGIdentifiable_ccomp_r4CompSet_input hU1_in hXEc hSA_E1 hid1)
    -- Step 3: Deduce `SingleDerivesSet G1 S1 XE_r PE_r XT_r PT_r` by refuting (O1)–(O4)!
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
    -- Step 4: Lift `SingleDerivesSet G1 S1 XE_r PE_r XT_r PT_r` to `G_ex_DAG G S` and project back to `G`!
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
    have hder_c := SingleDerivesSet_G_ex_DAG_to_TCDerivable_G hNoLat hXE hSE hSD_dag
    exact TCDerivable.canon_up hXT hder_c
  · -- Partial/zero `S`-coverage (`¬ S ⊆ G.ancIn P_E X_E`): instant contradiction via `admg_sigma_one_disjunction_semantic`!
    exfalso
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

/-- **HEADLINE THEOREM 2 — Full Multi-Input `σ_c = 1` Completeness on ALL Semi-Markovian ADMGs:**
For EVERY finite semi-Markovian ADMG `G` (of arbitrary size and bidirected structure), EVERY
full c-component `S` (`|S| ≥ 1`), EVERY disjoint input family `𝒟` deriving all outside c-factors
`outsideCfactors S`, and EVERY target `(X_T, P_T)` (`X_T ⊆ P_T`) with
`S ⊆ G.ancIn P_T X_T ∨ Disjoint (G.ancIn P_T X_T) S`:
`PGIdentifiable G 𝒟 X_T (Finset.univ \ P_T) ↔ TCDerivable G 𝒟 X_T P_T`! -/
theorem admg_sigma_one_complete_all (G : SemiMarkovianGraph V U) {S : Finset V}
    (hS : G.IsSingleCComp S) (hNoLat : NoCrossLatent G S (Finset.univ \ S))
    {𝒟 : Finset (Finset V × Finset V)} (hDisj : ∀ p ∈ 𝒟, Disjoint p.1 p.2)
    (hout : ∀ q ∈ outsideCfactors S, TCDerivable G 𝒟 q.1 (Finset.univ \ q.2))
    {X_T P_T : Finset V} (hXT : X_T ⊆ P_T)
    (hS_cov : S ⊆ G.ancIn P_T X_T ∨ Disjoint (G.ancIn P_T X_T) S) :
    PGIdentifiable G 𝒟 X_T (Finset.univ \ P_T) ↔ TCDerivable G 𝒟 X_T P_T := by
  constructor
  · intro hid
    rcases hS_cov with hSD | hdisjS
    · have hout_sem : ∀ q ∈ outsideCfactors S, PGIdentifiable G 𝒟 q.1 q.2 := by
        intro q hq
        have h := TCDerivable.sound (hout q hq)
        simpa [compl_compl''] using h
      obtain ⟨p, hp, _, hid_p⟩ := (admg_sigma_one_disjunction_semantic hS hNoLat hout_sem hXT hSD).mp hid
      rcases p with ⟨X_E, Y_E⟩
      have hXE : X_E ⊆ Finset.univ \ Y_E := fun w hw =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp (hDisj _ hp) hw⟩
      have hYE : Y_E = Finset.univ \ (Finset.univ \ Y_E) := (compl_compl'' Y_E).symm
      rw [hYE] at hid_p
      have hder_p := admg_singleInput_sigmaOne_complete G hS hNoLat hXE hXT hSD hid_p
      rw [← hYE] at hder_p
      exact (admg_sigma_one_disjunction_TC hS hout hXT hSD).mpr ⟨(X_E, Y_E), hp, hder_p⟩
    · have hder_c := tcDerivable_of_disjoint_S hout (X := X_T) hdisjS
      rw [Finset.inter_eq_left.mpr (G.subset_ancIn hXT)] at hder_c
      exact TCDerivable.canon_up hXT hder_c
  · intro hd; exact TCDerivable.sound hd

end MainTheorems

end TCADMGSigmaOneComplete
end Causality
